"""Tests for relic v0.1.1: exact multiplicative FTAP (0 log cancellation), strict BF vertices, resolvent overflow, C14 v3."""
from __future__ import annotations

from fractions import Fraction
import math
import unittest

import numpy as np

import relic_lenses as rl
from relic_lenses.relic_cross_field_cert import (
    bellman_ford_potential,
    certify_fx_log_ftap,
    certify_sheaf_resolvent_gap,
)
from relic_lenses.certificates import (
    certify_signed_memory_fragility_with_vk,
    verify_relic_receipt_integrity,
)


class TestRelicV011Hardening(unittest.TestCase):
    def test_version_is_0_1_1(self) -> None:
        self.assertEqual(rl.__version__, "0.1.6")

    def test_fx_ftap_exact_multiplicative_catches_2_minus_54_arbitrage(self) -> None:
        # Astra / Critic B4-11 attack: product = (2^54 + 1) / 2^54 > 1 (genuine arbitrage cycle!)
        r_arb = certify_fx_log_ftap(2, [(0, 1), (1, 0)], [Fraction((1 << 54) + 1, 1 << 54), Fraction(1, 1)])
        self.assertEqual(r_arb["no_arbitrage"], 0.0)
        self.assertFalse(r_arb["exact_arbitrage_free"])

        # Exact arbitrage-free cycle (product == 1)
        r_ok = certify_fx_log_ftap(2, [(0, 1), (1, 0)], [Fraction(3, 2), Fraction(2, 3)])
        self.assertEqual(r_ok["no_arbitrage"], 1.0)
        self.assertTrue(r_ok["exact_arbitrage_free"])
        self.assertEqual(r_ok["exact_max_pricing_violation"], "0")

    def test_bellman_ford_rejects_float_and_bool_vertices(self) -> None:
        with self.assertRaises(ValueError):
            bellman_ford_potential(2, [(0.9, 1.9)], [1])  # type: ignore[list-item]
        with self.assertRaises(ValueError):
            bellman_ford_potential(2, [(False, True)], [1])  # type: ignore[list-item]

    def test_sheaf_resolvent_gap_rejects_nan_and_handles_1e200_without_overflow(self) -> None:
        d0 = np.array([[-1.0, 1.0]])
        with self.assertRaises(ValueError):
            certify_sheaf_resolvent_gap(d0, np.array([float("nan"), 1.0]), 1.0, 1.0)
        res_big = certify_sheaf_resolvent_gap(d0, np.array([1e200, -1e200]), 1.0, 1.0)
        self.assertFalse(math.isnan(res_big["gap_direct"]))
        self.assertFalse(math.isinf(res_big["gap_direct"]))
        self.assertFalse(math.isnan(res_big["phi_f_opt"]))
        self.assertGreater(Fraction(res_big["gap_direct_exact"]), Fraction(0, 1))

    def test_semantic_c14_v3_receipt_metadata(self) -> None:
        r = certify_signed_memory_fragility_with_vk(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
        ta = r["theorem_applicability"]
        self.assertEqual(ta["schema_version"], "open-library-semantic-c14/v3")
        self.assertIn("interpretation_tier", ta)
        self.assertIn("formal_constants", ta)
        self.assertIn("required_interpretation_obligations", ta)
        verify_relic_receipt_integrity(r)


if __name__ == "__main__":
    unittest.main()
