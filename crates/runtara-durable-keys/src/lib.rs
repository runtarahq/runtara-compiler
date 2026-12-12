// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Durability keys: the names a run's durable records are stored under.
//!
//! A key says which step left a record, on which pass of each loop around it, and which of
//! the step's records it is. This crate is the one place keys are built and read. It has no
//! dependencies, so a store, a server and a runtime module can all use it.
//!
//! # The grammar
//!
//! ```text
//! key     = [path] ["_" record]        ; at least one of the two
//! path    = frame *("." frame)          ; outermost step first
//! frame   = step-id *("~" pass)         ; a step, and the pass it is on, per loop level
//! pass    = 1*DIGIT
//! record  = kind [1*DIGIT]              ; which record of the frame's step
//! kind    = 1*2(%x61-7A)                ; one or two lowercase letters
//! step-id = 1*64 ( %x61-7A / %x30-39 / "-" )
//! ```
//!
//! A number is written without leading zeros, so each record has one key. The characters
//! are `a-z`, `0-9`, `-`, `.`, `~` and `_`: RFC 3986's unreserved set, lowercase. A key
//! never needs percent-encoding, in a URL, a header, a file name or a log.
//!
//! Examples:
//!
//! | Record | Key |
//! |---|---|
//! | Step `charge`'s result, at the root | `charge` |
//! | Its retry attempt 2 | `charge_a2` |
//! | Step `charge` in pass 3 of loop `each-order` | `each-order~3.charge` |
//! | Effect site 7 of step `charge` on that pass | `each-order~3.charge_e7` |
//! | Effect site 4, outside any step | `_e4` |
//! | A child workflow's step `send`, run in place by step `notify` | `notify.send` |
//!
//! The record kinds are [`Kind`]'s table.
//!
//! # From a place to a key
//!
//! The compiler gives every step a group, and every effect call a site. A hook is called
//! with a place: a group's or a site's id, and a path with one entry for each loop,
//! mapping form and parallel form around it, outermost first. The program's tables say,
//! for each group, its step ID, the group around it (`parent`), and for each entry of its
//! path the group whose form counts that entry. They say, for each site, the innermost
//! group around it. [`group_key`] and [`site_key`] read them through [`Tables`].
//!
//! - The frames are the steps around the place, outermost first, from the parent chain.
//! - Each entry of the path is a pass of the step that counts it, in the order met.
//! - An entry past the end of the innermost group's own path is counted by that group:
//!   a site on pass 3 of its step's loop is `step~3_e7`.
//! - An entry no step counts is left out. Only a parallel form outside every step makes
//!   one. Each of its bodies runs once and holds steps of its own, so their IDs tell them
//!   apart.
//! - A group's own result has no record. A site's outcome is the record `e<site>`.
//!
//! A key names steps by ID. The only numbers in it are passes and the effect site, so the
//! same step at the same place has the same keys in a new version of the workflow.
//!
//! # Prefix ranges
//!
//! Everything a step leaves is under its frame path, and the separators never occur in a
//! step ID. So a byte prefix ending in a separator never matches a sibling such as
//! `each-order-2`:
//!
//! - [`own_records`]: the step's records, `X_`;
//! - [`inside`]: everything inside the step, `X.` and `X~`;
//! - [`pass`]: everything inside one pass, `X~3.`, `X~3~` and `X~3_`.

use std::fmt;
use std::str::FromStr;

/// The longest step ID, in characters.
pub const MAX_STEP_ID_LEN: usize = 64;

/// Why a text is not a step ID.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StepIdError {
    Empty,
    /// Longer than [`MAX_STEP_ID_LEN`]: how long it is, in characters.
    TooLong(usize),
    /// A character outside `a-z`, `0-9` and `-`, and its byte offset.
    Character {
        at: usize,
        found: char,
    },
}

impl fmt::Display for StepIdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => write!(f, "a step ID is empty"),
            Self::TooLong(len) => write!(
                f,
                "a step ID has {len} characters, more than {MAX_STEP_ID_LEN}"
            ),
            Self::Character { found, .. } => write!(
                f,
                "a step ID holds `{found}`: only lowercase letters, digits and `-` are allowed"
            ),
        }
    }
}

impl std::error::Error for StepIdError {}

/// Why a key could not be read or built.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KeyError {
    /// The text is not a key. Says why.
    Syntax(String),
    /// A frame's step ID breaks the rule.
    StepId(StepIdError),
    /// The tables do not describe the place. Says how.
    Tables(String),
}

impl fmt::Display for KeyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Syntax(why) => write!(f, "not a durability key: {why}"),
            Self::StepId(error) => write!(f, "{error}"),
            Self::Tables(why) => write!(f, "the tables do not describe the place: {why}"),
        }
    }
}

impl std::error::Error for KeyError {}

impl From<StepIdError> for KeyError {
    fn from(error: StepIdError) -> Self {
        Self::StepId(error)
    }
}

fn allowed(c: char) -> bool {
    c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-'
}

/// Check a step ID: `a-z`, `0-9` and `-`, 1 to [`MAX_STEP_ID_LEN`] characters.
pub fn validate_step_id(id: &str) -> Result<(), StepIdError> {
    if id.is_empty() {
        return Err(StepIdError::Empty);
    }
    if let Some((at, found)) = id.char_indices().find(|(_, c)| !allowed(*c)) {
        return Err(StepIdError::Character { at, found });
    }
    if id.len() > MAX_STEP_ID_LEN {
        return Err(StepIdError::TooLong(id.len()));
    }
    Ok(())
}

/// A name made into a step ID: lowercased, each run of other characters made one `-`, a
/// `-` at either end dropped, and cut to [`MAX_STEP_ID_LEN`]. `valid?` becomes `valid` and
/// `order_total` becomes `order-total`. `None` when nothing is left.
pub fn normalize_step_id(name: &str) -> Option<String> {
    let mut id = String::with_capacity(name.len());
    let mut run = false;
    for c in name.chars().map(|c| c.to_ascii_lowercase()) {
        if allowed(c) {
            id.push(c);
            run = false;
        } else if !run {
            id.push('-');
            run = true;
        }
    }
    let id = cut(id.trim_matches('-'), MAX_STEP_ID_LEN);
    (!id.is_empty()).then(|| id.to_string())
}

/// `id` cut to at most `len` bytes, with no `-` left at its end. `id` is ASCII.
fn cut(id: &str, len: usize) -> &str {
    id[..id.len().min(len)].trim_end_matches('-')
}

/// The `n`th step ID made from `base`: `base-n`, with `base` cut so the whole stays within
/// [`MAX_STEP_ID_LEN`]. For a synthetic ID (`call-1`) and a second step that asks for an ID
/// already taken (`order-2`). `base` is a step ID.
pub fn numbered_step_id(base: &str, n: usize) -> String {
    let suffix = format!("-{n}");
    let base = cut(base, MAX_STEP_ID_LEN.saturating_sub(suffix.len()));
    format!("{base}{suffix}")
}

/// Whether a record carries a number.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Number {
    Never,
    Optional,
    Always,
}

macro_rules! kinds {
    ($($(#[$doc:meta])* $variant:ident = $letters:literal, $number:ident;)*) => {
        /// The kinds of record a step leaves beside its result. This is the only list:
        /// a new kind takes letters no other kind has.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub enum Kind {
            $($(#[$doc])* $variant,)*
        }

        impl Kind {
            /// Every kind.
            pub const ALL: &'static [Kind] = &[$(Kind::$variant),*];

            /// The letters the kind is written with.
            pub const fn letters(self) -> &'static str {
                match self {
                    $(Kind::$variant => $letters,)*
                }
            }

            /// Whether its records carry a number.
            pub const fn number(self) -> Number {
                match self {
                    $(Kind::$variant => Number::$number,)*
                }
            }
        }
    };
}

kinds! {
    /// `e<site>`: an effect's outcome at a site.
    Effect = "e", Always;
    /// `a<n>`: retry attempt `n`'s result.
    Attempt = "a", Always;
    /// `z<n>`: the durable sleep before retry `n`.
    RetrySleep = "z", Always;
    /// `r<n>`: retry record `n`.
    Retry = "r", Always;
    /// `d`: a composite step's deadline row.
    Deadline = "d", Never;
    /// `w`, `w<n>`: a wait, and a wait for instance `n`.
    Wait = "w", Optional;
    /// `s`: a state write.
    State = "s", Never;
    /// `l`: a delay.
    Delay = "l", Never;
    /// `t<n>`: an AI agent's turn slot `n`.
    Turn = "t", Always;
    /// `p<n>`: an AI agent's model response for turn `n`.
    Response = "p", Always;
    /// `m`: an AI agent's memory summary.
    Memory = "m", Never;
}

impl Kind {
    /// The kind written with `letters`.
    pub fn from_letters(letters: &str) -> Option<Kind> {
        Kind::ALL.iter().copied().find(|k| k.letters() == letters)
    }
}

/// Which record of a step a key names, beside its result.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Record {
    kind: Kind,
    number: Option<u32>,
}

impl Record {
    /// A record of `kind`, with a number where the kind has one.
    pub fn new(kind: Kind, number: Option<u32>) -> Result<Self, KeyError> {
        match (kind.number(), number) {
            (Number::Never, Some(_)) => Err(KeyError::Syntax(format!(
                "a `{}` record has no number",
                kind.letters()
            ))),
            (Number::Always, None) => Err(KeyError::Syntax(format!(
                "a `{}` record has a number",
                kind.letters()
            ))),
            _ => Ok(Self { kind, number }),
        }
    }

    /// An effect's outcome at `site`.
    pub fn effect(site: u32) -> Self {
        Self {
            kind: Kind::Effect,
            number: Some(site),
        }
    }

    pub fn kind(self) -> Kind {
        self.kind
    }

    pub fn number(self) -> Option<u32> {
        self.number
    }
}

impl fmt::Display for Record {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.kind.letters())?;
        match self.number {
            Some(n) => write!(f, "{n}"),
            None => Ok(()),
        }
    }
}

/// A step, and the pass it is on for each loop level it counts.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Frame {
    step_id: String,
    passes: Vec<u32>,
}

impl Frame {
    pub fn new(step_id: impl Into<String>, passes: Vec<u32>) -> Result<Self, KeyError> {
        let step_id = step_id.into();
        validate_step_id(&step_id)?;
        Ok(Self { step_id, passes })
    }

    pub fn step_id(&self) -> &str {
        &self.step_id
    }

    pub fn passes(&self) -> &[u32] {
        &self.passes
    }
}

impl fmt::Display for Frame {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.step_id)?;
        for pass in &self.passes {
            write!(f, "~{pass}")?;
        }
        Ok(())
    }
}

/// A durability key. Its text is [`fmt::Display`]'s; [`parse`] reads it back.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Key {
    frames: Vec<Frame>,
    record: Option<Record>,
}

impl Key {
    /// A key of `frames`, outermost first, and `record`. At least one of the two.
    pub fn new(frames: Vec<Frame>, record: Option<Record>) -> Result<Self, KeyError> {
        if frames.is_empty() && record.is_none() {
            return Err(KeyError::Syntax(
                "a key has a frame or a record".to_string(),
            ));
        }
        Ok(Self { frames, record })
    }

    pub fn frames(&self) -> &[Frame] {
        &self.frames
    }

    pub fn record(&self) -> Option<Record> {
        self.record
    }

    /// The key without its record: the frames, as text. Empty for a record outside every
    /// step.
    pub fn frame_path(&self) -> String {
        let mut path = String::new();
        for (i, frame) in self.frames.iter().enumerate() {
            if i > 0 {
                path.push('.');
            }
            path.push_str(&frame.to_string());
        }
        path
    }
}

impl fmt::Display for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.frame_path())?;
        match self.record {
            Some(record) => write!(f, "_{record}"),
            None => Ok(()),
        }
    }
}

impl FromStr for Key {
    type Err = KeyError;

    fn from_str(text: &str) -> Result<Self, KeyError> {
        parse(text)
    }
}

/// A number as a key writes it: digits, with no leading zero unless it is `0`.
fn number(text: &str, what: &str) -> Result<u32, KeyError> {
    let canonical = !text.is_empty()
        && text.bytes().all(|b| b.is_ascii_digit())
        && (text == "0" || !text.starts_with('0'));
    canonical
        .then(|| text.parse().ok())
        .flatten()
        .ok_or_else(|| KeyError::Syntax(format!("`{text}` is not a {what}")))
}

/// Read a key from its text.
pub fn parse(text: &str) -> Result<Key, KeyError> {
    let (path, record) = match text.split_once('_') {
        Some((path, record)) => (path, Some(record)),
        None => (text, None),
    };
    let mut frames = Vec::new();
    if !path.is_empty() {
        for frame in path.split('.') {
            let mut parts = frame.split('~');
            let step_id = parts.next().unwrap_or_default();
            let passes = parts
                .map(|pass| number(pass, "pass"))
                .collect::<Result<_, _>>()?;
            frames.push(Frame::new(step_id, passes)?);
        }
    }
    let record = match record {
        Some(record) => {
            let letters = record.bytes().take_while(u8::is_ascii_lowercase).count();
            let kind = Kind::from_letters(&record[..letters]).ok_or_else(|| {
                KeyError::Syntax(format!("`{record}` is not a record of a known kind"))
            })?;
            let digits = &record[letters..];
            let n = if digits.is_empty() {
                None
            } else {
                Some(number(digits, "record number")?)
            };
            Some(Record::new(kind, n)?)
        }
        None => None,
    };
    Key::new(frames, record)
}

/// What [`group_key`] and [`site_key`] need to know of a group.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Group<'a> {
    pub step_id: &'a str,
    /// The group this one is directly inside.
    pub parent: Option<u32>,
    /// For each entry of the group's path, outermost first, the group whose form counts it.
    /// `None` where no group is around that form.
    pub path: &'a [Option<u32>],
}

/// What [`site_key`] needs to know of an effect site.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Site {
    /// The innermost group around the site, or `None` outside every group.
    pub group: Option<u32>,
    /// The site's 0-based ordinal within `group` (independent of sites in other groups).
    pub ordinal: u32,
}

/// A program's site and group tables, as far as keys go.
pub trait Tables {
    /// The group with this id.
    fn group(&self, id: u32) -> Option<Group<'_>>;
    /// The site with this id, or `None` for no such site.
    fn site(&self, site: u32) -> Option<Site>;
}

/// The frames at a place inside `innermost` (or outside every group), with `path`.
fn frames(
    innermost: Option<u32>,
    path: &[u32],
    tables: &impl Tables,
) -> Result<Vec<Frame>, KeyError> {
    let mut chain: Vec<(u32, Group<'_>)> = Vec::new();
    let mut at = innermost;
    while let Some(id) = at {
        let group = tables
            .group(id)
            .ok_or_else(|| KeyError::Tables(format!("there is no group {id}")))?;
        if chain.iter().any(|(seen, _)| *seen == id) {
            return Err(KeyError::Tables(format!("group {id} is inside itself")));
        }
        at = group.parent;
        chain.push((id, group));
    }
    chain.reverse();
    let owners = chain.last().map_or(&[][..], |(_, group)| group.path);
    if path.len() < owners.len() {
        return Err(KeyError::Tables(format!(
            "a path of {} entries, where the group's has {}",
            path.len(),
            owners.len()
        )));
    }
    let mut frames = chain
        .iter()
        .map(|(_, group)| Frame::new(group.step_id, Vec::new()))
        .collect::<Result<Vec<_>, _>>()?;
    for (i, entry) in path.iter().enumerate() {
        // A group's own path is counted by the groups around it. Past its end, the entries
        // are the innermost group's own forms'.
        let (owner, around) = match owners.get(i) {
            Some(owner) => (*owner, &chain[..chain.len() - 1]),
            None => (innermost, &chain[..]),
        };
        let Some(owner) = owner else {
            continue;
        };
        let frame = around
            .iter()
            .position(|(id, _)| *id == owner)
            .ok_or_else(|| {
                KeyError::Tables(format!("entry {i} is counted by group {owner}, not around"))
            })?;
        frames[frame].passes.push(*entry);
    }
    Ok(frames)
}

/// The key of a group at `path`: its step's result, or `record` of that step.
pub fn group_key(
    group: u32,
    path: &[u32],
    tables: &impl Tables,
    record: Option<Record>,
) -> Result<Key, KeyError> {
    Key::new(frames(Some(group), path, tables)?, record)
}

/// The key of an effect site's outcome at `path`.
pub fn site_key(site: u32, path: &[u32], tables: &impl Tables) -> Result<Key, KeyError> {
    let info = tables
        .site(site)
        .ok_or_else(|| KeyError::Tables(format!("there is no site {site}")))?;
    Key::new(
        frames(info.group, path, tables)?,
        Some(Record::effect(info.ordinal)),
    )
}

/// A range of keys: every key that starts with the prefix.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Prefix(String);

impl Prefix {
    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub fn contains(&self, key: &str) -> bool {
        key.starts_with(&self.0)
    }

    /// The first text past the range, in byte order: the prefix with its last byte, a
    /// separator, made the next one. For a range scan, `[as_str, end)`.
    pub fn end(&self) -> String {
        let mut end = self.0.clone();
        let last = end.pop().expect("a prefix ends in a separator");
        end.push(char::from(last as u8 + 1));
        end
    }
}

impl fmt::Display for Prefix {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// The records of the step at frame path `path`, beside its result: `X_`.
pub fn own_records(path: &str) -> Prefix {
    Prefix(format!("{path}_"))
}

/// Everything inside the step at frame path `path`, on every pass: `X.` and `X~`.
pub fn inside(path: &str) -> [Prefix; 2] {
    [Prefix(format!("{path}.")), Prefix(format!("{path}~"))]
}

/// Everything inside pass `pass` of the step at frame path `path`: `X~3.`, `X~3~` and
/// `X~3_`.
pub fn pass(path: &str, pass: u32) -> [Prefix; 3] {
    let at = format!("{path}~{pass}");
    [
        Prefix(format!("{at}.")),
        Prefix(format!("{at}~")),
        Prefix(format!("{at}_")),
    ]
}

#[cfg(test)]
mod tests;
