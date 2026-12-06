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
//!
//! Records are kept under durability keys (`runtara_durable_keys`), built from the place
//! and the program's tables: a group's under its step's frame path, `each-order~3.charge`,
//! and an effect site's under the frame path where it is, with its site, `charge_e7`.

use std::collections::HashSet;

use runtara_durable_keys as keys;
use runtara_lisp_rt::hook::{
    After, Before, GroupEnter, GroupOutcome, Hook, Outcome, Place, Settled,
};
use runtara_lisp_rt::tables::{self, Tables};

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

/// The program's tables, as the keys read them.
struct View<'a>(&'a Tables);

impl keys::Tables for View<'_> {
    fn group(&self, id: u32) -> Option<keys::Group<'_>> {
        self.0.groups.get(id as usize).map(|group| keys::Group {
            step_id: &group.step_id,
            parent: group.parent,
            path: &group.path,
        })
    }

    fn site_group(&self, site: u32) -> Option<Option<u32>> {
        self.0.sites.get(site as usize).map(|site| site.group)
    }
}

/// The key a group's outcome is recorded under, in the running program: its step's frame
/// path, such as `each-order~3.charge`.
///
/// # Panics
///
/// Where the program's tables do not describe the place. The compiler writes tables that
/// describe every place it calls the hook with.
pub fn group_key(group: Place<'_>) -> Vec<u8> {
    tables::with(|tables| keys::group_key(group.id, group.path, &View(tables), None))
        .unwrap_or_else(|e| panic!("group {}: {e}", group.id))
        .to_string()
        .into_bytes()
}

/// The key an effect site's outcome is recorded under, in the running program: the frame
/// path where it is and its site, such as `each-order~3.charge_e7`.
///
/// # Panics
///
/// As [`group_key`].
pub fn site_key(site: Place<'_>) -> Vec<u8> {
    tables::with(|tables| keys::site_key(site.id, site.path, &View(tables)))
        .unwrap_or_else(|e| panic!("site {}: {e}", site.id))
        .to_string()
        .into_bytes()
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
        let stored = self.store.get(&site_key(site));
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
                    self.store.put(&site_key(site), &record);
                }
                After::Continue(outcome.clone())
            }
            Settled::NotYet { .. } => After::Suspend,
        }
    }

    fn group_enter(&mut self, group: Place<'_>) -> GroupEnter {
        let stored = self.store.get(&group_key(group));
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
        self.store.put(&group_key(group), &record);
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

    /// A site in step `charge`, inside a loop step whose passes each run parallel bodies.
    const SITE: Place<'static> = Place {
        id: 3,
        path: &[0, 2],
    };

    /// The plug with the tables of a program: step `each-order` around step `charge`, and
    /// steps `save` and `notify` at the root. Sites 0 to 2 are outside every step, and site
    /// 3 is `charge`'s.
    fn plug() -> Durable<Memory> {
        let group = |step_id: &str, parent, path: Vec<Option<u32>>| tables::Group {
            step_id: step_id.to_string(),
            kind: "Call".to_string(),
            name: None,
            path,
            parent,
            named: true,
            continuation_of: None,
        };
        let site = |group| tables::Site {
            effect: "store/get-order".to_string(),
            group,
            required: Vec::new(),
        };
        tables::set(Tables {
            sites: vec![site(None), site(None), site(None), site(Some(1))],
            groups: vec![
                group("each-order", None, vec![]),
                group("charge", Some(0), vec![Some(0), Some(0)]),
                group("save", None, vec![]),
                group("notify", None, vec![]),
            ],
            carried: None,
        });
        Durable::new(Memory::default())
    }

    #[test]
    fn a_key_names_the_steps_around_the_place_and_their_passes() {
        let _ = plug();
        assert_eq!(site_key(SITE), b"each-order~0~2.charge_e3");
        assert_eq!(
            group_key(Place {
                id: 1,
                path: &[4, 1]
            }),
            b"each-order~4~1.charge"
        );
        assert_eq!(group_key(Place { id: 0, path: &[] }), b"each-order");
        assert_eq!(site_key(Place { id: 2, path: &[] }), b"_e2");
    }

    #[test]
    fn an_outcome_is_recorded_once_and_replayed_after() {
        let mut plug = plug();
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
        let other = Place {
            id: 3,
            path: &[1, 0],
        };
        assert_eq!(plug.before_effect(other, None, b"{}"), Before::Run);
    }

    #[test]
    fn an_error_is_recorded_like_a_value() {
        let mut plug = plug();
        let error = Outcome::Error(b"{\"code\":\"GONE\"}".to_vec());
        plug.before_effect(SITE, None, b"{}");
        plug.after_effect(SITE, Settled::Outcome(&error));
        assert_eq!(plug.before_effect(SITE, None, b"{}"), Before::Use(error));
    }

    #[test]
    fn not_yet_suspends_and_records_nothing() {
        let mut plug = plug();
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
        let mut plug = plug();
        let group = Place { id: 2, path: &[] };
        assert_eq!(plug.group_enter(group), GroupEnter::Run);
        plug.group_exit(group, &GroupOutcome::Value(b"[1,2]".to_vec()));
        assert_eq!(
            plug.group_enter(group),
            GroupEnter::Skip(GroupOutcome::Value(b"[1,2]".to_vec()))
        );
        // A group and an effect site with the same id do not share a record.
        assert_eq!(plug.before_effect(group, None, b"{}"), Before::Run);
        let failed = Place { id: 3, path: &[] };
        plug.group_exit(failed, &GroupOutcome::Error(b"boom".to_vec()));
        assert_eq!(
            plug.group_enter(failed),
            GroupEnter::Skip(GroupOutcome::Error(b"boom".to_vec()))
        );
    }

    #[test]
    fn a_record_that_is_not_the_plug_s_counts_as_absent() {
        let mut plug = plug();
        plug.store().put(b"each-order~0~2.charge_e3", b"");
        assert_eq!(plug.before_effect(SITE, None, b"{}"), Before::Run);
        plug.store().put(b"each-order~0~2.charge_e3", b"?x");
        assert_eq!(plug.before_effect(SITE, None, b"{}"), Before::Run);
    }
}
