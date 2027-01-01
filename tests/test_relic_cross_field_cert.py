"""Migrated standalone 6-cell test suite for `relic_lenses.relic_cross_field_cert` (`0` bare `assert`s)."""
from __future__ import annotations

import itertools
import math
import unittest

import numpy as np

import relic_lenses as relic


class TestRelicCrossFieldCert(unittest.TestCase):
    def test_cell1_federation_sheaf(self) -> None:
        edges = [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4), (4, 5), (5, 3)]
        delta0 = relic.build_sheaf_coboundary(
            6, edges, [1] * 6, [1] * 7, [np.array([[1.0]]) for _ in edges], [np.array([[1.0]]) for _ in edges]
        )
        omega = np.array([1.0, 1.0, 3.0, 1.0, -2.0, -2.0, -2.0], dtype=np.float64)
        self.assertLess(abs(float(np.mean(omega))), 1e-15)
        hodge = relic.certify_sheaf_hodge(delta0, omega)
        self.assertEqual((hodge.dim_h0, hodge.dim_h1), (1, 2))
        self.assertAlmostEqual(hodge.harmonic_energy, 24.0, places=12)
        self.assertLess(hodge.pythagorean_err, 1e-12)

        cut = relic.certify_cutset_suppression(delta0, omega, [0, 4])
        self.assertEqual(cut["dim_h1_obs"], 0.0)
        self.assertEqual(cut["observed_residual_sq"], 0.0)
        self.assertTrue(cut["hobs0_satisfied"])
        self.assertEqual(cut["certificate_status"], "exact")
        self.assertIsNotNone(cut["amplification_lower_bound"])
        self.assertLessEqual(cut["amplification_lower_bound"], cut["full_hidden_residual_sq"])

        # Two-triangle hobs0 refusal on BOTH public Hodge entrypoints at 1.0, 1e-3, 1e-4
        edges_2t = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
        d0_2t = relic.build_sheaf_coboundary(5, edges_2t, [1] * 5, [1] * 6, [np.ones((1, 1))] * 6, [np.ones((1, 1))] * 6)
        for scale in (1.0, 1e-3, 1e-4):
            w_2t = np.array([scale] * 6, dtype=np.float64)
            c_lens = relic.certify_cutset_suppression(d0_2t, w_2t, [0])
            self.assertFalse(c_lens["hobs0_satisfied"])
            self.assertIsNone(c_lens["amplification_lower_bound"])
            self.assertEqual(c_lens["certificate_status"], "bounded_incomplete")
            c_vk = relic.certify_sheaf_cutset_with_vk(d0_2t, w_2t, [0])
            self.assertFalse(c_vk["holds"])
            self.assertIsNone(c_vk["summary"]["amplification_lower_bound"])
            self.assertEqual(c_vk["certificate_status"], "bounded_incomplete")
        with self.assertRaises(ValueError):
            relic.certify_strain_ceiling(18.0, 1.0)
        with self.assertRaises(ValueError):
            relic.certify_strain_ceiling(18.0, 1.5)
        with self.assertRaises(ValueError):
            relic.certify_signed_memory_fragility(1.0, 0.0, 2.0)
        with self.assertRaises(ValueError):
            relic.check_weighted_scalar_obstruction([1.0, 2.0, 3.0], {"endorse": 1.0, "abstention": 0.0, "dissent": -1.0, "unheardSilence": -2.0, "vacancy": -3.0}, quorum=1)

        het_d0 = relic.build_sheaf_coboundary(
            3, [(0, 1), (1, 2), (2, 0)], [2, 2, 2], [1, 1, 1],
            [np.array([[1.0, 0.5]]), np.array([[0.7, -0.4]]), np.array([[0.3, 1.1]])],
            [np.array([[0.8, -0.2]]), np.array([[1.2, 0.3]]), np.array([[-0.5, 0.9]])],
        )
        rg = relic.certify_sheaf_resolvent_gap(het_d0, np.array([1.2, -0.8, 2.0, 0.4, -1.5, 1.1]), alpha=1.0, beta=2.5)
        self.assertGreater(rg["gap_direct"], 0.0)
        self.assertLess(rg["spectral_err"], 1e-12)

        all_sigs = (relic.SIGNAL_ENDORSE, relic.SIGNAL_DISSENT, relic.SIGNAL_ABSTENTION, relic.SIGNAL_UNHEARD_SILENCE, relic.SIGNAL_VACANCY)
        for prof in itertools.product(all_sigs, repeat=5):
            dec = relic.canonical_governance_rule(prof, quorum=3)
            if relic.SIGNAL_VACANCY in prof:
                self.assertEqual(dec, relic.DECISION_HALT_VACANCY)
            elif relic.SIGNAL_UNHEARD_SILENCE in prof:
                self.assertEqual(dec, relic.DECISION_DEFER_SILENCE)
            elif relic.SIGNAL_DISSENT in prof:
                self.assertEqual(dec, relic.DECISION_BLOCK_DISSENT)
            elif prof.count(relic.SIGNAL_ENDORSE) >= 3:
                self.assertEqual(dec, relic.DECISION_ENACT)
            else:
                self.assertEqual(dec, relic.DECISION_NO_QUORUM)

        sm = {relic.SIGNAL_ENDORSE: 1.0, relic.SIGNAL_ABSTENTION: 0.0, relic.SIGNAL_DISSENT: -1.0, relic.SIGNAL_UNHEARD_SILENCE: -2.0, relic.SIGNAL_VACANCY: -3.0}
        self.assertTrue(relic.check_weighted_scalar_obstruction([1.0, 2.0, 5.0, 100.0, 1e6], sm, quorum=3)["refuted"])

    def test_cell2_edc_hysteresis(self) -> None:
        alias = relic.certify_quiescent_aliasing_unmasking(0.20, 0.20, 2.60, 2.60, 1.0, 0.5, 0.5, 0.25, 40)
        self.assertLess(alias["static_gap"], 1e-15)
        self.assertLess(alias["max_formula_err"], 1e-14)
        self.assertGreater(alias["final_separation"], 1.199)

        phi_hill = lambda b: (b * b) / (b * b + 0.16)
        v_exp = lambda b: 2.0 * (math.exp(1.5 * (1.0 - b)) - 1.0)
        rel = relic.certify_double_lockin_bailout_relapse(phi_hill, v_exp, 0.8, 2.2, 1.0, 0.04, 0.4, 0.35, 3.0, 0.65, 0.95)
        self.assertLess(rel["gap_res"], 1e-14)
        self.assertGreater(rel["eta_insolvency_margin"], 0.0)
        self.assertLessEqual(rel["observed_relapse_step"], rel["horizon_upper_bound"])

    def test_cell3_catch_boundary(self) -> None:
        f = [6.0, 4.0, -3.5, -4.0]
        b3 = relic.certify_three_boundary_silent_proxy(1.0, 0.5, 2.5, 1.0, 2.0, 0.5, f, 1.0 / sum(abs(x) for x in f))
        self.assertTrue(0.0 < b3["r_T"] < b3["r_D"] < b3["r_E"])
        self.assertAlmostEqual(b3["r_D"], b3["r_kappa"], places=14)
        phase = relic.certify_evaluability_phase_diagram([3.0, 1.0, 0.0], [-2.0, 2.5, 1.5], [1.5, 0.5, 0.0])
        self.assertTrue(0.0 < phase["rho_star"] < phase["rho_p"])
        self.assertLess(phase["gap_residual"], 1e-14)
        self.assertAlmostEqual(relic.certify_strain_ceiling(18.0, 0.40), 30.0, places=14)

    def test_cell4_provenance_trust(self) -> None:
        s_clean = relic.certify_signed_memory_fragility(10.0, 0.0, 0.0)
        s_opp = relic.certify_signed_memory_fragility(10.0, 20.0, 20.0)
        self.assertAlmostEqual(s_clean["c_eff"], s_opp["c_eff"], places=15)
        self.assertAlmostEqual(s_opp["flip_radius"], 0.2, places=15)
        q_opt = relic.certify_qif_bayes_vulnerability([0.25, 0.20, 0.15, 0.20, 0.10, 0.10], ["a", "a", "a", "d", "d", "d"])
        q_over = relic.certify_qif_bayes_vulnerability([0.25, 0.20, 0.15, 0.20, 0.10, 0.10], ["a1", "a2", "a2", "d1", "d2", "d2"])
        self.assertLess(q_opt["bayes_vulnerability_V1"], q_over["bayes_vulnerability_V1"])

    def test_cell5_endogenous_lockin(self) -> None:
        dp_r = relic.solve_adaptive_probe_dp(np.eye(5, dtype=np.int64))
        dp_p = relic.solve_adaptive_probe_dp(np.triu(np.ones((5, 5), dtype=np.int64)))
        self.assertEqual((dp_r["opt_depth"], dp_r["opt_total_queries"]), (4, 14))
        self.assertEqual((dp_p["opt_depth"], dp_p["opt_total_queries"]), (3, 12))
        cor = relic.certify_pre_insolvency_capture_corridor(1.2, 1.8, 0.40, 1.0, 1.5, 1.0, 1.0, [1.0, 0.0], [-0.6, 0.8], 0.52)
        self.assertTrue(0.0 < cor["b_star"] < 0.52 < cor["b_cap"] < 1.0)
        self.assertLess(cor["probe_reality_dot"], 0.0)

    def test_cell6_cost_holonomy(self) -> None:
        gap = relic.certify_hodge_vs_johnson_gap(2, [(0, 1), (0, 1), (1, 0)], [-1.0, 5.0, 1.0])
        self.assertEqual(gap["cbb_holds"], 1.0)
        self.assertAlmostEqual(gap["pythagorean_gap"], 12.0, places=12)
        fx_ok = relic.certify_fx_log_ftap(3, [(0, 1), (1, 2), (2, 0)], [1.20, 0.80, 0.98])
        fx_arb = relic.certify_fx_log_ftap(3, [(0, 1), (1, 2), (2, 0)], [1.20, 0.90, 1.00])
        self.assertEqual(fx_ok["no_arbitrage"], 1.0)
        self.assertEqual(fx_arb["no_arbitrage"], 0.0)


if __name__ == "__main__":
    unittest.main()
