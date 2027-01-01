"""Migrated standalone test suite for `relic_lenses.single_agent_physics_lens` (`0` contract imports, `0` bare `assert`s)."""
from __future__ import annotations

import unittest

import relic_lenses as relic


class TestSingleAgentPhysicsLens(unittest.TestCase):
    def test_cell1_cost_cycle_decomposition(self) -> None:
        ok = relic.audit_cost_cycle_decomposition(3, [(0, 1, 1.0), (1, 2, -0.5), (2, 0, 0.2), (0, 2, 0.6)])
        self.assertEqual(ok.regime, relic.COST_HONEST_CONSERVATIVE_DISSIPATIVE)
        self.assertFalse(ok.has_negative_cycle)
        bad = relic.audit_cost_cycle_decomposition(3, [(0, 1, 0.2), (1, 2, -0.7), (2, 0, 0.2)])
        self.assertEqual(bad.regime, relic.COST_PERPETUAL_MOTION_VIOLATION)
        self.assertTrue(bad.has_negative_cycle)

    def test_cell2_heartbeat_trace_persistence(self) -> None:
        t_h = [0.9 ** k for k in range(21)]
        t_d = [0.9 ** k for k in range(6)]
        self.assertEqual(relic.audit_heartbeat_trace_persistence(t_h, t_d, pulses_healthy=20, pulses_depleted=5).verdict, relic.TRACE_SIGN_FLIPPED_HEARTBEAT)
        self.assertEqual(relic.audit_heartbeat_trace_persistence(t_h, t_h, pulses_healthy=20, pulses_depleted=5).verdict, relic.TRACE_WORLD_TIME_INVARIANT)
        self.assertEqual(relic.audit_heartbeat_trace_persistence(t_h, [0.65 ** k for k in range(21)], pulses_healthy=20, pulses_depleted=5).verdict, relic.TRACE_BUDGET_ACCELERATED_LOSS)

    def test_cell3_and_4_basin_and_map_territory(self) -> None:
        self.assertEqual(relic.audit_basin_substrate_locus([1.0, 0.3, 0.05], [0.8, 0.79, 0.78], [0.4, 0.2, 0.05]).verdict, relic.BASIN_WEIGHT_AND_REAFFERENT)
        self.assertEqual(relic.audit_basin_substrate_locus([1.0, 0.98, 0.97], [0.8, 0.79, 0.78], [0.4, 0.4, 0.4]).verdict, relic.BASIN_RUNAWAY_ACTIVITY)
        self.assertEqual(relic.audit_basin_substrate_locus([1.0, 0.2, 0.01], [0.8, 0.3, 0.10], [0.4, 0.1, 0.0]).verdict, relic.BASIN_ERASED_SUBSTRATE)

        mt = relic.audit_map_territory_and_mandate([(0, 1), (1, 2), (2, 3)], [(0, 1), (1, 2), (0, 3)], omega_fraction=0.40, r_channel_correction_rate=0.55, aliased_pairs=2, blocked_correction=True)
        self.assertEqual((mt.silent_closures, mt.blind_spots), (((2, 3),), ((0, 3),)))
        self.assertTrue(mt.within_self_correction_ceiling)
        mt_v = relic.audit_map_territory_and_mandate([(0, 1), (1, 2), (2, 3)], [(0, 1), (1, 2), (0, 3)], omega_fraction=0.40, r_channel_correction_rate=0.75)
        self.assertFalse(mt_v.within_self_correction_ceiling)


if __name__ == "__main__":
    unittest.main()
