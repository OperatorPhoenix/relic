import Relic.TwoTimescaleEDCHysteresis.WearAndTerrain
import Relic.TwoTimescaleEDCHysteresis.EscapeRouteHysteresis
import Relic.TwoTimescaleEDCHysteresis.BudgetFlipAndTrap
import Relic.TwoTimescaleEDCHysteresis.RationalCubicAndDoubleLockIn

/-!
# Two-Timescale EDC Sedimentation, Escape-Route Atrophy, Monotone Wear & Exact `R → Ω` Budget-Depletion Hysteresis

Barrel module re-exporting all four submodules of `TwoTimescaleEDCHysteresis`:
1. `WearAndTerrain`: coupled fast-agent / slow-EDC-terrain dynamics, monotone wear scar,
   quiescent forgetting-is-not-repair, additive cost-aliasing break, and sedimentation closed forms.
2. `EscapeRouteHysteresis`: affine escape margin, switch-differential atrophy, irreversible wear
   hysteresis, co-option blocking, Lipschitz restorative overshoot, and bridges to
   `DecisionTopologyBifurcation` and `ControlFlipLaw`.
3. `BudgetFlipAndTrap`: general monotone-potential `R → Ω` flip-point, 3-way regime partition,
   comparative statics, absorbing `Ω` trap, geometric fizzle convergence, and closed-loop trap.
4. `RationalCubicAndDoubleLockIn`: `canonical rational-potential` rational cubic specialization and coupled
   wear × budget Double Lock-In & Dual-Axis Restoration Necessity.
-/
