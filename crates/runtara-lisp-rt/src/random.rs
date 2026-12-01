// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Random values derived from a recorded one: `wf/rand`, `wf/rand-int` and
//! `wf/random-uuid`.
//!
//! The recorded value is 128 bits written as 32 hexadecimal digits. Deriving
//! from it is pure, so a replay gives the same values.

use crate::error::OpError;
use crate::value::{RValue, as_i64};

fn bits(vals: &[RValue], op: &'static str) -> Result<(u64, u64), OpError> {
    let raw = match vals.first() {
        Some(RValue::Str(s)) if s.len() == 32 && s.is_ascii() => Some(&**s),
        _ => None,
    };
    let parsed = raw.and_then(|s| {
        Some((
            u64::from_str_radix(&s[..16], 16).ok()?,
            u64::from_str_radix(&s[16..], 16).ok()?,
        ))
    });
    parsed.ok_or(OpError::TypeError {
        op,
        expected: "a recorded random value",
        got: vals.first().map_or("nil", RValue::type_name),
    })
}

/// `(wf/rand)`: a double in `[0, 1)`.
pub fn rand_double(vals: &[RValue]) -> Result<RValue, OpError> {
    let (hi, _) = bits(vals, "wf/rand")?;
    // 53 random bits scaled into [0, 1).
    Ok(RValue::Double(
        (hi >> 11) as f64 * (1.0 / (1u64 << 53) as f64),
    ))
}

/// `(wf/rand-int n)`: an integer in `[0, n)`.
pub fn rand_int(vals: &[RValue]) -> Result<RValue, OpError> {
    let (hi, _) = bits(vals, "wf/rand-int")?;
    let n = vals.get(1).and_then(as_i64).ok_or(OpError::TypeError {
        op: "wf/rand-int",
        expected: "an integer bound",
        got: vals.get(1).map_or("nil", RValue::type_name),
    })?;
    if n <= 0 {
        return Err(OpError::Invalid {
            op: "wf/rand-int",
            message: format!("bound must be positive, got {n}"),
        });
    }
    // Lemire's multiply-shift: bias at most n / 2^64.
    Ok(RValue::Long(((u128::from(hi) * n as u128) >> 64) as i64))
}

/// `(wf/random-uuid)`: a version 4 UUID.
pub fn random_uuid(vals: &[RValue]) -> Result<RValue, OpError> {
    let (hi, lo) = bits(vals, "wf/random-uuid")?;
    let hi = (hi & 0xffff_ffff_ffff_0fff) | 0x0000_0000_0000_4000; // version 4
    let lo = (lo & 0x3fff_ffff_ffff_ffff) | 0x8000_0000_0000_0000; // RFC 4122 variant
    Ok(RValue::Str(
        format!(
            "{:08x}-{:04x}-{:04x}-{:04x}-{:012x}",
            hi >> 32,
            (hi >> 16) & 0xffff,
            hi & 0xffff,
            lo >> 48,
            lo & 0xffff_ffff_ffff
        )
        .into(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(text: &str) -> RValue {
        RValue::Str(text.to_string().into())
    }

    #[test]
    fn derivations_are_deterministic_and_in_range() {
        let zero = s("00000000000000000000000000000000");
        let ones = s("ffffffffffffffffffffffffffffffff");
        assert_val!(
            rand_double(std::slice::from_ref(&zero)).unwrap(),
            RValue::Double(0.0)
        );
        let RValue::Double(top) = rand_double(std::slice::from_ref(&ones)).unwrap() else {
            panic!("not a double");
        };
        assert!(top < 1.0);
        assert_val!(
            rand_int(&[zero.clone(), RValue::Long(10)]).unwrap(),
            RValue::Long(0)
        );
        assert_val!(
            rand_int(&[ones.clone(), RValue::Long(10)]).unwrap(),
            RValue::Long(9)
        );
        assert!(rand_int(&[ones.clone(), RValue::Long(0)]).is_err());
        assert!(rand_int(&[ones.clone(), RValue::Double(10.0)]).is_err());
        assert!(rand_int(std::slice::from_ref(&ones)).is_err());
        assert_val!(
            random_uuid(&[zero]).unwrap(),
            s("00000000-0000-4000-8000-000000000000")
        );
        assert_val!(
            random_uuid(&[ones]).unwrap(),
            s("ffffffff-ffff-4fff-bfff-ffffffffffff")
        );
    }

    #[test]
    fn a_value_that_was_not_recorded_is_refused() {
        assert!(rand_double(&[s("xyz")]).is_err());
        assert!(rand_double(&[]).is_err());
        assert!(rand_double(&[RValue::Long(1)]).is_err());
        // 32 bytes, but not 32 hexadecimal digits.
        assert!(rand_double(&[s("zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz")]).is_err());
        assert!(rand_double(&[s("ééééééééééééééée")]).is_err());
    }
}
