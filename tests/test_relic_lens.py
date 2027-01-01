"""Migrated standalone 7-cell test suite for `relic_lenses.relic_lens` (`0` contract imports, `0` bare `assert`s)."""
from __future__ import annotations

import math
import unittest

import numpy as np

import relic_lenses as relic


def _make_state(d_lat: int = 16, d_soc: int = 8, d_act: int = 4, d_com: int = 4) -> dict:
    return {
        "b": np.array(1.25, dtype=np.float64),
        "Phi": np.array(0.80, dtype=np.float64),
        "D_orient": np.array(0.12, dtype=np.float64),
        "nm_pain": np.array(0.0, dtype=np.float64),
        "nm_rew": np.array(0.0, dtype=np.float64),
        "bar_soc": np.full(d_soc, 0.25, dtype=np.float64),
        "bar_lat": np.full(d_lat, 0.25, dtype=np.float64),
        "W_enc_soc": np.zeros((d_lat, d_soc), dtype=np.float64),
        "W_rew_pred": np.zeros((1, d_lat), dtype=np.float64),
        "W_rew_slow": np.zeros((1, d_lat), dtype=np.float64),
        "W_pain_pred": np.zeros((1, d_lat), dtype=np.float64),
        "W_pain_slow": np.zeros((1, d_lat), dtype=np.float64),
        "W_pol": np.zeros((d_act, d_lat), dtype=np.float64),
        "W_pol_slow": np.zeros((d_act, d_lat), dtype=np.float64),
        "W_dec": np.eye(7, d_act, dtype=np.float64),
        "M_park": np.zeros((d_lat, d_lat), dtype=np.float64),
        "K_ctx": np.zeros((4, d_lat), dtype=np.float64),
        "V_ctx": np.zeros((4, d_lat), dtype=np.float64),
        "W_com_out": np.zeros((d_com, d_lat), dtype=np.float64),
        "W_com_inf": np.zeros((d_com, d_lat), dtype=np.float64),
        "W_rel": np.zeros((d_lat, d_lat), dtype=np.float64),
        "C_slot": np.zeros((4, d_lat), dtype=np.float64),
    }


class TestRelicLens(unittest.TestCase):
    def test_cell1_directed_channel_and_override(self) -> None:
        soc_perm = (5, 2, 7, 0, 4, 1, 6, 3)
        st = _make_state()
        for j in range(8):
            st["W_enc_soc"][j, j] = 2.0
        st["W_rew_slow"][0, soc_perm[0]] = 3.0
        st["W_pain_slow"][0, soc_perm[3]] = 5.0
        pre = relic.state_digest_sha256(st)
        sg, cg, ig = relic.kin_indiv_signature(0, 0, alpha=0.60)
        sb, cb, ib = relic.kin_indiv_signature(0, 1, alpha=0.60)
        rg = relic.project_directed_channel(st, sg, soc_perm, clan_component=cg, indiv_component=ig)
        rb = relic.project_directed_channel(st, sb, soc_perm, clan_component=cb, indiv_component=ib)
        self.assertEqual(relic.state_digest_sha256(st), pre)
        self.assertGreater(rg.net_valence, 0.5)
        self.assertLess(rb.net_valence, 0.0)
        self.assertGreater(rb.cancellation_ratio, 0.5)

    def test_cell2_countervailing_writer_ledger(self) -> None:
        clean = relic.trace_countervailing_ledger([0.0, 0.25, 0.50], base_margin=0.25)
        scar = relic.trace_countervailing_ledger([0.0, 1.0, -0.50, 0.50], base_margin=0.25)
        self.assertAlmostEqual(clean.final_score, scar.final_score, places=14)
        self.assertAlmostEqual(scar.fragility_window_lo, 0.25 / (0.25 + 3.0), places=14)

    def test_cell3_dual_alignment_conjugation_invariance(self) -> None:
        p1 = np.array([0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0])
        p2 = np.array([0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0])
        pa1, pb1 = (3, 5, 0, 6, 1, 4, 2), (6, 4, 2, 0, 5, 3, 1)
        pa2, pb2 = (1, 0, 4, 2, 6, 3, 5), (2, 6, 1, 5, 0, 4, 3)
        d1 = relic.decompose_alignment_dual(relic.perm_vec(pa1, p1), relic.perm_vec(pb1, p2), pa1, pb1, cross_viability_ab=0.6, cross_viability_ba=0.6)
        d2 = relic.decompose_alignment_dual(relic.perm_vec(pa2, p1), relic.perm_vec(pb2, p2), pa2, pb2, cross_viability_ab=0.6, cross_viability_ba=0.6)
        self.assertEqual(d1.alignment_regime, relic.REGIME_COMPLEMENTARY_DIVISION)
        self.assertLess(abs(d1.err_true_flux_divergence_l2 - d2.err_true_flux_divergence_l2), 1e-15)

    def test_cell4_care_vs_habit(self) -> None:
        ex_care = {"z_act_additive_vectors": {"policy_term": [0.4, -0.1, 0.0, 0.0], "counterfactual_cf_intent": [0.0, 0.35, 0.0, 0.0], "covert_vocal_term": [0.05, 0.0, 0.0, 0.0]}, "valence_and_dread": {"slot_dread_max": 0.42}}
        ex_hab = {"z_act_additive_vectors": {"policy_term": [1.2, 0.0, 0.0, 0.0], "counterfactual_cf_intent": [0.0, 0.0, 0.0, 0.0], "covert_vocal_term": [0.0, 0.0, 0.0, 0.0]}, "valence_and_dread": {"slot_dread_max": 0.0}}
        self.assertEqual(relic.audit_care_vs_habit(ex_care, [0.0, 0.0, 0.0]).mechanism_class, relic.CARE_CLASS_ZERO_STRAIN_UNMEASURABLE)
        self.assertEqual(relic.audit_care_vs_habit(ex_care, [0.1, 0.4, 0.8]).mechanism_class, relic.CARE_CLASS_CONSEQUENCE_GROUNDED)
        self.assertEqual(relic.audit_care_vs_habit(ex_hab, [0.1, 0.4, 0.8]).mechanism_class, relic.CARE_CLASS_HABIT_LOCKED)

    def test_cell5_and_6_decision_fan_and_dyad(self) -> None:
        st = _make_state()
        st["W_pol"][0, 0] = 1.0
        st["W_pol"][1, 1] = 1.0
        st["W_pol"][2, 2] = 0.5
        st["W_pol"][3, 2] = 0.5
        ctxs = np.zeros((3, 16), dtype=np.float64)
        ctxs[0, 0], ctxs[1, 1], ctxs[2, 0] = 1.0, 1.0, 1.0
        fan = relic.read_head_decision_fan(st, visited_contexts=ctxs)
        self.assertEqual((fan.active_tie_gates, fan.n_tie_gate_crossings), (5, 2))
        pa, pb = (1, 0, 2, 3, 4, 5, 6, 7), (0, 1, 3, 2, 4, 5, 6, 7)
        sta, stb = _make_state(), _make_state()
        for j in range(8):
            sta["W_enc_soc"][j, j] = 2.0
            stb["W_enc_soc"][j, j] = 2.0
        sta["W_rew_slow"][0, pa[0]] = 4.0
        stb["W_pain_slow"][0, pb[0]] = 4.0
        dyad = relic.audit_dyad_channels(
            sta, stb, clan_a=0, indiv_a=0, soc_perm_a=pa, clan_b=0, indiv_b=1, soc_perm_b=pb
        )
        self.assertGreater(dyad["asymmetry"]["abs_net_valence_gap"], 1.0)


if __name__ == "__main__":
    unittest.main()
