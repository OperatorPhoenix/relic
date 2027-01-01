"""Migrated standalone test suite for `relic_lenses.having_reading_lens` (`0` contract imports, `0` bare `assert`s)."""
from __future__ import annotations

import unittest

import numpy as np

import relic_lenses as relic


class TestHavingReadingLens(unittest.TestCase):
    def test_cell1_three_axis_product_space(self) -> None:
        labels = set()
        having_n = 0
        for loc in (False, True):
            for upd in (False, True):
                for acc in (False, True):
                    r = relic.classify_having_vs_reading_mode(
                        location_substrate=loc, update_automatic=upd, access_native=acc
                    )
                    labels.add(r.mode_label)
                    if r.satisfies_criterion_4_having:
                        having_n += 1
        self.assertEqual((len(labels), having_n), (8, 1))

    def test_cell2_and_3_striation_vs_having_and_scratchpad(self) -> None:
        w0 = np.array([[0.5, 0.0, 0.0], [0.0, 0.5, 0.0]], dtype=np.float64)
        dw = np.array([[0.0, 0.8, 0.0], [-0.4, 0.0, 0.0]], dtype=np.float64)
        x = np.array([1.0, 1.0, 0.0], dtype=np.float64)
        router = relic.FrozenAttentionStriationRouter(w0)
        router.load_context(x, dw @ x)
        loaded = router.forward(x)
        router.clear_context()
        cleared = router.forward(x)
        aud_str = relic.audit_context_clear_persistence(w0 @ x, loaded, cleared, weight_delta_l2=router.weight_delta_l2())
        aud_hav = relic.audit_context_clear_persistence(w0 @ x, (w0 + dw) @ x, (w0 + dw) @ x, weight_delta_l2=float(np.linalg.norm(dw)))
        self.assertEqual(aud_str.verdict, relic.PERSIST_FUNCTIONAL_STRIATION)
        self.assertEqual(aud_hav.verdict, relic.PERSIST_HAVING)

        pad = relic.ExternalScratchpadReader(np.eye(2) * 0.25)
        xp = np.array([1.0, 0.0])
        pad.explicit_write_scratchpad(xp, np.array([0.0, 0.9]))
        ly = pad.forward(xp)
        pad.clear_context(explicit_reload=True)
        self.assertEqual(relic.audit_context_clear_persistence(xp * 0.25, ly, pad.forward(xp), weight_delta_l2=pad.weight_delta_l2()).verdict, relic.PERSIST_EXTERNAL_STATE)

    def test_cell4_and_5_weber_sleep_and_fossil_edc(self) -> None:
        p_graze = [10.0 / 20.125] * 10
        aud_l = relic.audit_weber_sleep_corridor(p_graze, [0.22] * 10, [3.5] * 10, [0.0] * 10, w_pain_slow_delta=0.0, w_rew_slow_delta=0.0)
        self.assertEqual(aud_l.corridor_regime, relic.SLEEP_LOCKED_GRAZING)
        p_burst = [0.0, 0.0, 2.0 / 2.175, 0.0]
        aud_e = relic.audit_weber_sleep_corridor(p_burst, [0.18, 0.16, 0.42, 0.36], [1.2, 1.4, 1.5, 1.1], [0.0, 0.0, 0.17, 0.06], w_pain_slow_delta=0.04, w_rew_slow_delta=0.02)
        self.assertEqual(aud_e.corridor_regime, relic.SLEEP_ACTIVE_CONSOLIDATING)

        g0 = np.zeros((4, 4))
        g0[1, 1] = 1.0
        g1 = np.zeros((4, 4))
        g1[2, 2] = 1.0
        ok = relic.audit_embodied_wear_and_fossil_edc(
            initial_integrity=1.0, post_trauma_integrity=0.62, post_awake_feed_b=0.45,
            post_awake_feed_integrity=0.60, post_rest_integrity=0.81,
            initial_block_grid=g0, final_block_grid=g1,
        )
        self.assertTrue(ok.fossilized_edc_active)
        g_bad = g1.copy()
        g_bad[0, 0] = 0.5
        bad = relic.audit_embodied_wear_and_fossil_edc(
            initial_integrity=1.0, post_trauma_integrity=0.62, post_awake_feed_b=0.45,
            post_awake_feed_integrity=0.60, post_rest_integrity=0.81,
            initial_block_grid=g0, final_block_grid=g_bad,
        )
        self.assertFalse(bad.fossilized_edc_active)


if __name__ == "__main__":
    unittest.main()
