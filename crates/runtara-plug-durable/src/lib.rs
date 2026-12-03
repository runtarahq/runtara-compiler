// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! The durable plug: every effect's outcome is recorded in a store the first time, and taken
//! from the store after.
//!
//! A program that suspends, or stops for any reason, is run again from its start over the
//! same store. Each effect that already has an outcome is not called again; the program
//! reaches the point it stopped at with the same values and carries on.
//!
//! - An error is recorded as a value is, so a call that failed is not made again.
//! - A group's outcome is recorded when its body ends, and its body is skipped after.
//! - "Not yet" records nothing and suspends the program.
//!
//! The plug needs two things of its host, [`Store::get`] and [`Store::put`]. An embedder's
//! own plug may wrap this one: it is an ordinary [`Hook`].

use std::collections::HashSet;

use runtara_lisp_rt::hook::{
    After, Before, GroupEnter, GroupOutcome, Hook, Outcome, Place, Settled,
};

/// Where outcomes are kept: a map from a key to bytes that outlives a run.
pub trait Store {
    fn get(&mut self, key: &[u8]) -> Option<Vec<u8>>;
    fn put(&mut self, key: &[u8], value: &[u8]);
}

/// The durable plug over a store.
pub struct Durable<S> {
    store: S,
    /// Effect sites whose outcomes "before effect" took from the store: "after effect" does not
    /// record them again. Tracked as a set so overlapping `waves_ahead` calls do not overwrite
    /// earlier entries.
    replayed: HashSet<(u32, Vec<u32>)>,
}

/// The key of a place: `e` for an effect site or `g` for a group, its id, and its path.
/// Text, so a store can be read by eye: `e/3`, `g/1/0/2`.
pub fn key(kind: char, place: Place<'_>) -> Vec<u8> {
    let mut key = format!("{kind}/{}", place.id);
    for entry in place.path {
        key.push_str(&format!("/{entry}"));
    }
    key.into_bytes()
}

const VALUE: u8 = b'v';
const ERROR: u8 = b'e';

fn record(tag: u8, bytes: &[u8]) -> Vec<u8> {
    let mut record = Vec::with_capacity(bytes.len() + 1);
    record.push(tag);
    record.extend_from_slice(bytes);
    record
}

/// A record's tag and bytes. A record that is empty or has another tag is not one of ours
/// and counts as absent.
fn read(record: &[u8]) -> Option<(u8, &[u8])> {
    match record.split_first() {
        Some((tag @ (&VALUE | &ERROR), bytes)) => Some((*tag, bytes)),
        _ => None,
    }
}

impl<S: Store> Durable<S> {
    pub fn new(store: S) -> Self {
        Self {
            store,
            replayed: HashSet::new(),
        }
    }

    /// The store, for a plug that wraps this one.
    pub fn store(&mut self) -> &mut S {
        &mut self.store
    }
}

impl<S: Store> Hook for Durable<S> {
    fn before_effect(&mut self, site: Place<'_>, _expiry: Option<i64>, _: &[u8]) -> Before {
        let place_key = (site.id, site.path.to_vec());
        self.replayed.remove(&place_key);
        let stored = self.store.get(&key('e', site));
        match stored.as_deref().and_then(read) {
            Some((tag, bytes)) => {
                self.replayed.insert(place_key);
                Before::Use(if tag == VALUE {
                    Outcome::Value(bytes.to_vec())
                } else {
                    Outcome::Error(bytes.to_vec())
                })
            }
            None => Before::Run,
        }
    }

    fn after_effect(&mut self, site: Place<'_>, settled: Settled<'_>) -> After {
        let replayed = self.replayed.remove(&(site.id, site.path.to_vec()));
        match settled {
            Settled::Outcome(outcome) => {
                if !replayed {
                    let record = match outcome {
                        Outcome::Value(bytes) => record(VALUE, bytes),
                        Outcome::Error(bytes) => record(ERROR, bytes),
                    };
                    self.store.put(&key('e', site), &record);
                }
                After::Continue(outcome.clone())
            }
            Settled::NotYet { .. } => After::Suspend,
        }
    }

    fn group_enter(&mut self, group: Place<'_>) -> GroupEnter {
        let stored = self.store.get(&key('g', group));
        match stored.as_deref().and_then(read) {
            Some((VALUE, bytes)) => GroupEnter::Skip(GroupOutcome::Value(bytes.to_vec())),
            Some((_, bytes)) => GroupEnter::Skip(GroupOutcome::Error(bytes.to_vec())),
            None => GroupEnter::Run,
        }
    }

    fn group_exit(&mut self, group: Place<'_>, outcome: &GroupOutcome) {
        let record = match outcome {
            GroupOutcome::Value(bytes) => record(VALUE, bytes),
            GroupOutcome::Error(bytes) => record(ERROR, bytes),
        };
        self.store.put(&key('g', group), &record);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[derive(Default)]
    struct Memory {
        records: BTreeMap<Vec<u8>, Vec<u8>>,
        puts: usize,
    }

    impl Store for Memory {
        fn get(&mut self, key: &[u8]) -> Option<Vec<u8>> {
            self.records.get(key).cloned()
        }

        fn put(&mut self, key: &[u8], value: &[u8]) {
            self.puts += 1;
            self.records.insert(key.to_vec(), value.to_vec());
        }
    }

    const SITE: Place<'static> = Place {
        id: 3,
        path: &[0, 2],
    };

    #[test]
    fn a_key_names_the_kind_the_id_and_the_path() {
        assert_eq!(key('e', SITE), b"e/3/0/2");
        assert_eq!(key('g', Place { id: 1, path: &[] }), b"g/1");
    }

    #[test]
    fn an_outcome_is_recorded_once_and_replayed_after() {
        let mut plug = Durable::new(Memory::default());
        assert_eq!(plug.before_effect(SITE, None, b"{}"), Before::Run);
        let value = Outcome::Value(b"1".to_vec());
        assert_eq!(
            plug.after_effect(SITE, Settled::Outcome(&value)),
            After::Continue(value.clone())
        );
        // On the next run the store answers, and nothing is written again.
        assert_eq!(
            plug.before_effect(SITE, None, b"{}"),
            Before::Use(value.clone())
        );
        assert_eq!(
            plug.after_effect(SITE, Settled::Outcome(&value)),
            After::Continue(value)
        );
        assert_eq!(plug.store().puts, 1);
        // Another pass through the same site is another record.
        let other = Place { id: 3, path: &[1] };
        assert_eq!(plug.before_effect(other, None, b"{}"), Before::Run);
    }

    #[test]
    fn an_error_is_recorded_like_a_value() {
        let mut plug = Durable::new(Memory::default());
        let error = Outcome::Error(b"{\"code\":\"GONE\"}".to_vec());
        plug.before_effect(SITE, None, b"{}");
        plug.after_effect(SITE, Settled::Outcome(&error));
        assert_eq!(plug.before_effect(SITE, None, b"{}"), Before::Use(error));
    }

    #[test]
    fn not_yet_suspends_and_records_nothing() {
        let mut plug = Durable::new(Memory::default());
        plug.before_effect(SITE, None, b"{}");
        assert_eq!(
            plug.after_effect(SITE, Settled::NotYet { wake: b"timer" }),
            After::Suspend
        );
        assert_eq!(plug.store().puts, 0);
        assert_eq!(plug.before_effect(SITE, None, b"{}"), Before::Run);
    }

    #[test]
    fn a_group_that_ended_is_skipped_with_its_outcome() {
        let mut plug = Durable::new(Memory::default());
        let group = Place { id: 9, path: &[] };
        assert_eq!(plug.group_enter(group), GroupEnter::Run);
        plug.group_exit(group, &GroupOutcome::Value(b"[1,2]".to_vec()));
        assert_eq!(
            plug.group_enter(group),
            GroupEnter::Skip(GroupOutcome::Value(b"[1,2]".to_vec()))
        );
        // A group and an effect site with the same id do not share a record.
        assert_eq!(plug.before_effect(group, None, b"{}"), Before::Run);
        let failed = Place { id: 10, path: &[] };
        plug.group_exit(failed, &GroupOutcome::Error(b"boom".to_vec()));
        assert_eq!(
            plug.group_enter(failed),
            GroupEnter::Skip(GroupOutcome::Error(b"boom".to_vec()))
        );
    }

    #[test]
    fn a_record_that_is_not_the_plug_s_counts_as_absent() {
        let mut plug = Durable::new(Memory::default());
        plug.store().put(b"e/3/0/2", b"");
        assert_eq!(plug.before_effect(SITE, None, b"{}"), Before::Run);
        plug.store().put(b"e/3/0/2", b"?x");
        assert_eq!(plug.before_effect(SITE, None, b"{}"), Before::Run);
    }
}
