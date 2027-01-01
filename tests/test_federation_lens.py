"""Migrated standalone test suite for `relic_lenses.federation_lens` (`0` contract imports, `0` bare `assert`s)."""
from __future__ import annotations

import unittest

import numpy as np

import relic_lenses as relic


class TestFederationLens(unittest.TestCase):
    def test_cell1_fd1_vs_vf_and_cycle(self) -> None:
        gt = [1.0, -0.5, 0.25]
        ids = ["A", "B", "C"]
        g = relic.audit_belief_sheaf(ids, [gt, gt, gt], ground_truth=gt)
        self.assertEqual(g.epistemic_regime, relic.FED_REGIME_GROUNDED_COHERENT)
        wrong = [-1.0, 0.5, -0.25]
        ch = relic.audit_belief_sheaf(ids, [wrong, wrong, wrong], ground_truth=gt)
        self.assertEqual(ch.epistemic_regime, relic.FED_REGIME_COLLECTIVE_HALLUCINATION)
        sb = relic.audit_belief_sheaf(ids, [gt, gt, gt], ground_truth=gt, visibility_masks=[[1, 1, 0]] * 3)
        self.assertEqual(sb.epistemic_regime, relic.FED_REGIME_SHARED_BLIND_SPOT)
        cyc = relic.audit_belief_sheaf(ids, [[0.0]] * 3, edges=[(0, 1), (1, 2), (2, 0)], edge_cochains=[[1.0]] * 3)
        self.assertEqual(cyc.epistemic_regime, relic.FED_REGIME_INCOHERENT_OR_CAPTURED)
        self.assertAlmostEqual(cyc.harmonic_energy, 3.0, places=12)

    def test_cell2_third_chart_rescue(self) -> None:
        gt = [0.5, 1.0, 2.0, -1.5]
        beliefs = [[0.5, 1.0, 0.0, 0.0], [0.5, 0.0, 2.0, 0.0], [0.5, 0.0, 0.0, -1.5]]
        resc = relic.audit_third_chart_rescue(["A", "B", "C"], beliefs, [[1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1]], gt)
        self.assertTrue(resc["strict_third_chart_coverage_rescue"] and resc["strict_third_chart_accuracy_rescue"])
        red = relic.audit_third_chart_rescue(["A", "B", "C"], beliefs, [[1, 1, 0, 0], [1, 0, 1, 0], [1, 1, 0, 0]], gt)
        self.assertFalse(red["strict_third_chart_coverage_rescue"])

    def test_cell3_and_4_transitions_and_governance(self) -> None:
        self.assertEqual(relic.audit_conditioned_collective_transition(y_11=1.0, y_10=0.0, y_01=0.0, y_00=0.0).transition_class, relic.TRANS_GENUINE_CONDITIONED)
        self.assertEqual(relic.audit_conditioned_collective_transition(y_11=2.0, y_10=1.0, y_01=1.0, y_00=0.0).transition_class, relic.TRANS_ADDITIVE_ONLY)
        s_e = relic.classify_member_governance_signal(stock_b=0.25, u_lat_norm=0.20, net_valence=0.08, slot_dread_max=0.0)
        s_d = relic.classify_member_governance_signal(stock_b=0.25, u_lat_norm=0.20, net_valence=0.01, slot_dread_max=0.10)
        s_s = relic.classify_member_governance_signal(stock_b=0.003, u_lat_norm=0.20, net_valence=0.08, slot_dread_max=0.0)
        s_v = relic.classify_member_governance_signal(stock_b=0.25, u_lat_norm=0.0, net_valence=0.0, slot_dread_max=0.0)
        self.assertEqual(relic.audit_governance_from_members({"A": s_e, "B": s_e, "C": s_e}, quorum=2)["canonical_decision"], relic.DECISION_ENACT)
        self.assertEqual(relic.audit_governance_from_members({"A": s_e, "B": s_e, "C": s_d}, quorum=2)["canonical_decision"], relic.DECISION_BLOCK_DISSENT)
        self.assertEqual(relic.audit_governance_from_members({"A": s_e, "B": s_e, "C": s_s}, quorum=2)["canonical_decision"], relic.DECISION_DEFER_SILENCE)
        self.assertEqual(relic.audit_governance_from_members({"A": s_e, "B": s_e, "C": s_v}, quorum=2)["canonical_decision"], relic.DECISION_HALT_VACANCY)


if __name__ == "__main__":
    unittest.main()
