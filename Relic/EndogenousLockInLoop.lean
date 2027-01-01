import Relic.EndogenousLockInLoop.PipelineProbeComplexity
import Relic.EndogenousLockInLoop.BudgetGatedCatchSurface
import Relic.EndogenousLockInLoop.MasterClosedLoopEscape

/-!
# Endogenous Lock-In Loop (`Fusion 2`: `T1 × T5 × T2`) & Black-Box `Ω`-Probe Complexity

Thin barrel re-exporting all three submodules of `Relic.EndogenousLockInLoop`:
- `PipelineProbeComplexity`: factored `EvalPipeline`, passive black-box indistinguishability, and 5-`Ω` probe separation;
- `BudgetGatedCatchSurface`: endogenous `T1 × T5` drive gating, wear-induced `Ω_e` lockout, and `(b*, b_cap)` catch-surface corridor;
- `MasterClosedLoopEscape`: unified `T1 × T5 × T2` closed-loop lock-in, Triple-Axis escape necessity, and non-vacuity witness.
-/
