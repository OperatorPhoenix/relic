"""Core test suite for `relic-lenses` Resumption Equivalence, Bound Soundness, Predicate Relevance & Semantic `C14` v2."""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import json
import unittest

import relic_lenses as relic
from relic_lenses.cli import main as cli_main, run_self_check


class TestRelicLensesCertificatesAndC14v2(unittest.TestCase):
    def test_01_all_8_unconditional_certificates(self) -> None:
        certs = relic.run_all_certificates()
        self.assertEqual(len(certs), 8)
        for name, bundle in certs.items():
            v = relic.verify_relic_receipt_integrity(bundle)
            self.assertTrue(v["verified"], name)
            self.assertTrue(bundle["holds"], name)
            self.assertEqual(bundle["certificate_status"], "exact", name)
            self.assertEqual(bundle["theorem_applicability"]["applicability_status"], "unconditionally_applicable", name)

    def test_02_exact_sheaf_hobs0_refusal_at_tiny_scale(self) -> None:
        edges_2t = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
        d0 = [[0] * 5 for _ in range(6)]
        for idx, (u, v) in enumerate(edges_2t):
            d0[idx][v] = 1
            d0[idx][u] = -1
        for om in (1.0, 1e-3, 1e-4):
            c = relic.certify_sheaf_cutset_with_vk(d0, [om] * 6, [0])
            self.assertTrue(relic.verify_relic_receipt_integrity(c)["verified"])
            self.assertFalse(c["holds"])
            self.assertEqual(c["certificate_status"], "bounded_incomplete")
            self.assertEqual(c["analytical_bound_status"], "unavailable_hypothesis_failed")
            self.assertIsNone(c["summary"]["amplification_lower_bound"])
            self.assertEqual(c["theorem_applicability"]["applicability_status"], "refuted")
            self.assertIn("hobs0", c["theorem_applicability"]["falsified_hypotheses"])
            cl = relic.certify_cutset_suppression(d0, [om] * 6, [0])
            self.assertFalse(cl["hobs0_satisfied"])
            self.assertIsNone(cl["amplification_lower_bound"])
            self.assertEqual(cl["certificate_status"], "bounded_incomplete")

    def test_03_semantic_c14_v2_four_states_on_strain_ceiling(self) -> None:
        # 1. Unconditionally applicable
        c_u = relic.certify_strain_ceiling_with_vk(40, Fraction(2, 5), 18, c_self_care=24, c_other_care=16, c_self_ctrl=18, c_other_ctrl=22)
        self.assertTrue(c_u["holds"] and c_u["certificate_status"] == "exact")
        self.assertEqual(c_u["theorem_applicability"]["applicability_status"], "unconditionally_applicable")
        self.assertTrue(relic.verify_relic_receipt_integrity(c_u)["verified"])

        # 2. Conditionally applicable (assumed conservation -> conditional, holds=False, conditional_holds=True!)
        c_c = relic.certify_strain_ceiling_with_vk(40, Fraction(2, 5), 18, assume_conservation=True)
        self.assertFalse(c_c["holds"])
        self.assertTrue(c_c["conditional_holds"])
        self.assertEqual(c_c["certificate_status"], "conditional")
        self.assertEqual(c_c["theorem_applicability"]["applicability_status"], "conditionally_applicable")
        self.assertFalse(c_c["theorem_applicability"]["all_hypotheses_satisfied"])
        self.assertGreaterEqual(c_c["theorem_applicability"]["provenance_counts"]["assumed"], 1)
        self.assertTrue(relic.verify_relic_receipt_integrity(c_c)["verified"])

        # 3. Unresolved (allocations omitted without assumption -> bounded_incomplete, holds=False)
        c_r = relic.certify_strain_ceiling_with_vk(40, Fraction(2, 5), 18, assume_conservation=False)
        self.assertFalse(c_r["holds"] or c_r["conditional_holds"])
        self.assertEqual(c_r["certificate_status"], "bounded_incomplete")
        self.assertEqual(c_r["theorem_applicability"]["applicability_status"], "unresolved")
        self.assertTrue(relic.verify_relic_receipt_integrity(c_r)["verified"])

        # 4. Refuted (L=25 <= L*=30 -> hload falsified!)
        c_f = relic.certify_strain_ceiling_with_vk(25, Fraction(2, 5), 18, c_self_care=15, c_other_care=10, c_self_ctrl=15, c_other_ctrl=10)
        self.assertFalse(c_f["holds"])
        self.assertEqual(c_f["theorem_applicability"]["applicability_status"], "refuted")
        self.assertIn("hload", c_f["theorem_applicability"]["falsified_hypotheses"])
        self.assertTrue(relic.verify_relic_receipt_integrity(c_f)["verified"])

    def test_04_negative_hypothesis_refusals_other_families(self) -> None:
        # Governance q=1 violates hq2
        cg = relic.certify_governance_nonscalar_with_vk([1, 2, 3, 4], {"endorse": 1, "abstention": 0, "dissent": -1, "unheardSilence": -0.5, "vacancy": -2}, quorum=1)
        self.assertFalse(cg["holds"])
        self.assertIn("hq2", cg["theorem_applicability"]["falsified_hypotheses"])
        self.assertTrue(relic.verify_relic_receipt_integrity(cg)["verified"])

        # Quiescent aliasing with non-aliased initial costs violates halias
        ca = relic.certify_quiescent_aliasing_with_vk(0, 0, 1, 0, 1, 1, 1, Fraction(1, 4), 5)
        self.assertFalse(ca["holds"])
        self.assertIn("halias", ca["theorem_applicability"]["falsified_hypotheses"])
        self.assertTrue(relic.verify_relic_receipt_integrity(ca)["verified"])

        # Signed memory eps outside fragility window violates hε_lo
        cf = relic.certify_signed_memory_fragility_with_vk(10, 20, Fraction(1, 10))
        self.assertFalse(cf["holds"])
        self.assertIn("hε_lo", cf["theorem_applicability"]["falsified_hypotheses"])
        self.assertTrue(relic.verify_relic_receipt_integrity(cf)["verified"])

        # Asymmetric scar lam_pain >= lam_rew violates hlam
        cs = relic.certify_asymmetric_scar_inversion_with_vk(Fraction(1, 10), Fraction(1, 2), Fraction(2, 1), 1, 5)
        self.assertFalse(cs["holds"])
        self.assertIn("hlam", cs["theorem_applicability"]["falsified_hypotheses"])
        self.assertTrue(relic.verify_relic_receipt_integrity(cs)["verified"])

    def test_05_resumption_equivalence_and_tamper_refusals(self) -> None:
        series = [0.0, 1.0, -0.5, 0.5, 0.9, 0.2, 0.5]
        fresh = relic.audit_relic_trajectory_resumable(series, base_margin=0.25)
        ckpt = relic.audit_relic_trajectory_resumable(series, base_margin=0.25, stop_after_steps=2)
        self.assertEqual(ckpt["status"], "CHECKPOINT")
        resumed = relic.audit_relic_trajectory_resumable(series, base_margin=0.25, resume=ckpt)
        self.assertEqual(fresh, resumed)

        # Mutated input trajectory refused fail-closed
        mut = list(series)
        mut[3] += 1e-12
        with self.assertRaises(ValueError):
            relic.audit_relic_trajectory_resumable(mut, base_margin=0.25, resume=ckpt)

        # Forged checkpoint accumulator refused fail-closed
        forged = copy.deepcopy(ckpt)
        forged["pos_writer_sum"] = 999.0
        with self.assertRaises(ValueError):
            relic.audit_relic_trajectory_resumable(series, base_margin=0.25, resume=forged)

        # Non-finite input refused fail-closed
        with self.assertRaises(ValueError):
            relic.audit_relic_trajectory_resumable([0.0, float("nan")], base_margin=0.25)

        # Exact dyadic counterexamples (fresh, resumed, and parity with trace_countervailing_ledger)
        for seq in (
            [0.0, 1.0, 2.0 ** -54],
            [0.0, float(2 ** 54), 1.0],
            [-1e308, 1e308, -1e308],
            [0.0, 2.0 ** -600, 2.0 ** -1074],
        ):
            f_res = relic.audit_relic_trajectory_resumable(seq, base_margin=1.0)
            p_res = relic.audit_relic_trajectory_resumable(seq, base_margin=1.0, stop_after=1)
            r_res = relic.audit_relic_trajectory_resumable(seq, base_margin=1.0, resume=p_res["checkpoint"])
            led = relic.trace_countervailing_ledger(seq, base_margin=1.0)
            self.assertEqual(f_res, r_res)
            self.assertEqual(f_res["certificate_status"], "exact")
            self.assertEqual(f_res["exact_reconstruct_err_exact"], "0")
            self.assertEqual(f_res["exact_reconstruct_err"], 0.0)
            self.assertEqual(f_res["net_delta_exact"], led.net_delta_exact)
            self.assertEqual(f_res["pos_writer_sum_exact"], led.cumulative_facilitation_exact)
            self.assertEqual(f_res["neg_writer_sum_exact"], led.cumulative_inhibition_exact)
            if seq == [-1e308, 1e308, -1e308]:
                self.assertEqual(f_res["net_delta"], 0.0)
                self.assertTrue(f_res["float64_writer_sum_overflow"])
                self.assertIsNone(f_res["pos_writer_sum"])
                self.assertTrue(led.float64_writer_sum_overflow)
                self.assertEqual(led.net_delta, 0.0)

        # Exact subnormal Bellman-Ford negative cycle detection on BOTH lenses
        bf_sub_ok, _ = relic.bellman_ford_potential(2, [(0, 1), (1, 0)], [0.0, -(2.0 ** -600)])
        self.assertFalse(bf_sub_ok)
        sap_sub = relic.audit_cost_cycle_decomposition(2, [(0, 1, 0.0), (1, 0, -(2.0 ** -600))])
        self.assertTrue(sap_sub.has_negative_cycle)

    def test_06_semantic_c14_v2_receipt_tamper_refusals(self) -> None:
        c_cond = relic.certify_strain_ceiling_with_vk(40, Fraction(2, 5), 18, assume_conservation=True)
        # 1. Re-hashed inflation of conditional receipt to holds=True / exact MUST fail closed!
        t1 = copy.deepcopy(c_cond["receipt"])
        t1["holds"] = True
        t1["certificate_status"] = "exact"
        t1["incompleteness_reasons"] = []
        t1["truncation_reasons"] = []
        b1 = {k: v for k, v in t1.items() if k != "receipt_sha256"}
        t1["receipt_sha256"] = hashlib.sha256(json.dumps(b1, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
        with self.assertRaises(relic.RelicRefusal):
            relic.verify_relic_receipt_integrity(t1)

        # 2. Missing evidence_ref on inherited hypothesis MUST fail closed!
        c_align = relic.run_all_certificates()["dual_alignment_conjugation"]
        t2 = copy.deepcopy(c_align["receipt"])
        t2["theorem_applicability"]["hypotheses"][-1]["evidence_ref"] = None
        b2 = {k: v for k, v in t2.items() if k != "receipt_sha256"}
        t2["receipt_sha256"] = hashlib.sha256(json.dumps(b2, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
        with self.assertRaises(relic.RelicRefusal):
            relic.verify_relic_receipt_integrity(t2)

        # 3. Outer summary drift MUST fail closed!
        t3 = copy.deepcopy(c_align)
        t3["summary"]["inner_diff"] = "99/1"
        with self.assertRaises(relic.RelicRefusal):
            relic.verify_relic_receipt_integrity(t3)

    def test_07_cli_commands(self) -> None:
        self.assertTrue(run_self_check()["all_pass"])
        self.assertEqual(cli_main(["self-check"]), 0)
        self.assertEqual(cli_main(["inspect"]), 0)
        self.assertEqual(cli_main(["boundary"]), 0)
        self.assertEqual(cli_main(["boundary", "RELIC-B01"]), 0)


if __name__ == "__main__":
    unittest.main()
