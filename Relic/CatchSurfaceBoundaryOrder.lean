import Relic.CatchSurfaceBoundaryOrder.BoundaryOrdering
import Relic.CatchSurfaceBoundaryOrder.CatchSurfaceRerouting
import Relic.CatchSurfaceBoundaryOrder.StrainDiscriminator

/-!
# Catch-Surface Proxy Rerouting, Strict Three-Boundary Ordering (`Truth < Decision < Evaluator`), and Care-vs-Control Autonomous-Divergence Strain Discriminator

Thin barrel re-exporting all three submodules of `Relic.CatchSurfaceBoundaryOrder`:
1. `BoundaryOrdering`: compact-interval first-crossing calculus, strict `r_T < r_D < r_E`
   three-boundary ordering, quantitative Lipschitz silent-proxy width, affine saturation, and
   `ControlFlipLaw` (`C100`) certified-no-flip silent-failure bridge.
2. `CatchSurfaceRerouting`: infinitesimal / Fréchet / `L`-smooth catch-surface rerouting,
   Basin-to-Mesa flip threshold `ρ*` and proxy ceiling `ρ_p`, proxy monoculture conic lock-in vs.
   poly-evidence rescue, and `F_seen` contraction invisible escape.
3. `StrainDiscriminator`: Care-First vs. Control-First/Steel unique minimizers, zero-strain
   pooling, strict autonomous-divergence separation, threshold-delayed Steel blindness vs.
   supra-threshold slope-flip separation, and authority-ceiling strain-landing separation.
-/
