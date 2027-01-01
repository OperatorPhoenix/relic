# relic

**Exact-rational diagnostics, Lean 4 proofs, and a five-book framework for auditing agency, hidden memory fragility, and institutional blind spots.**

Does an AI model, person, or organization carry a learned change across resets ("having"), or does it only route around temporary context ("reading")? `relic` supplies exact-rational Python diagnostics (`relic-lenses`), machine-checked Lean 4 theorems (`Relic`), and the five-book RELIC canon to answer that question. It catches hidden instability when opposing experiences cancel in a summary score, separates permanent structural wear from fading memory during quiet periods, and exposes reporting boundaries that conceal amplified disagreement behind calm local dashboards.

> API signatures, certificate schemas, boundary IDs, and Lean 4 theorem anchors are documented in [REFERENCE.md](REFERENCE.md).

## Why Net Scores and Single Snapshots Mislead

Headline trust scores, single-turn behavioral checks, and local consistency audits collapse very different internal states onto identical numbers:

| What looks identical on the surface | Hidden structural reality | What `relic` proves and certifies |
| :--- | :--- | :--- |
| Clean baseline (`0.5`) vs. repaired opposed channel (`0.5 + 5 - 5 = 0.5`) | Total internal load is **`21×` larger** (`10.5` vs. `0.5`); flip radius shrinks from `1` to `1/21` | A `50%` shock leaves the clean channel positive (`+0.25`) and flips the opposed channel to **`-4.75`** |
| Frozen prompt routing vs. permanent substrate learning (while loaded) | Context routing matches permanent weight change with `0.0` output difference | Clearing context drops frozen routing back to `0.0` shift while learned substrate changes persist |
| Statically tied wear-plus-memory costs, or balanced threat/reward weights | Evaluative memory fades during rest; structural wear stays fixed; slower-decaying threat overtakes reward | Quiet time unmasks hidden wear monotonically and flips balanced repaired channels negative |
| Three-member loop with `0` disagreement on every monitored link | Suppressing one reporting edge pushes squared tension from `3` to **`9` (`3×` amplification)** | Exact rational linear algebra certifies the `3×` bound, and refuses if any residual leaks outside the suppressed boundary |

## Quickstart

```bash
pip install relic-lenses
```

```python
from fractions import Fraction
import relic_lenses as relic

# 1. Clean (1/2) vs. opposed repaired (1/2 + 5 - 5) channel -> exact 21x flip-radius collapse
frag = relic.certify_signed_memory_fragility_with_vk(
    base=Fraction(1, 2), c_opp=Fraction(5, 1), eps=Fraction(1, 2),
)
# 2. Balanced repaired channel when threat decays slower than reward -> flips negative at rest
scar = relic.certify_asymmetric_scar_inversion_with_vk(
    dt=Fraction(1, 10), lam_rew=Fraction(2, 1), lam_pain=Fraction(1, 2),
    w0=Fraction(1, 1), n_steps=5,
)
# 3. Frustrated 3-member loop with edge 2 suppressed -> exact 3x hidden disagreement amplification
d0 = [[-1, 1, 0], [0, -1, 1], [1, 0, -1]]
sheaf = relic.certify_sheaf_cutset_with_vk(d0, [1, 1, 1], [2])

print("21x opposed flip radius:", frag["summary"]["flip_radius_opposed"])
print("5-step scar excess:", scar["summary"]["pain_minus_rew"])
print("3-cycle hidden tension:", sheaf["summary"]["full_hidden_residual_sq"], "holds:", sheaf["holds"])
```

## What the Proofs Cover and Leave Open

Every diagnostic law in this package is proved in Lean 4 with zero `sorry` and checked at runtime in exact rational arithmetic. That covers signed-memory fragility, quiescent wear unmasking, asymmetric scar inversion, silent-proxy failure ordering, Care-First vs. Control-First load ceilings, sheaf cutset amplification, five-signal council non-scalarizability, and multiplicative arbitrage checks. Whenever a required precondition is missing, assumed, or violated (for example, when residual leaks outside a suppressed reporting boundary), the certifier withholds an unconditional pass.

On the Reading-vs.-Having split, any binary yes/no classifier merges distinct persistence modes across substrate storage, automatic updating, and native access. Under black-box testing without inspecting weights, telling external scratchpads apart from permanent substrate modification requires reload ablation.

The bundled portable demonstrations verify every mathematical mechanism offline from synthetic constructions. Historical developmental cohorts discussed in the five books are archived research records, not public benchmark datasets.

No theorem in `relic` proves subjective experience, sentience, or moral obligation. Ethical and governance recommendations across Books 3 and 4 rely on stated conditional value premises, and precautionary moral status for frozen inference models and intermediate training checkpoints remains an open question. See [REFERENCE.md](REFERENCE.md) for formal boundary IDs and exact Lean theorem anchors.

## Where These Failure Modes Recur

Opposing channels canceling into fragile margins, cyclic disagreement hiding behind calm local views, and passive readability failing to imply causal control recur across neural-network interpretability, discrete financial clearing, and multi-agent operational oversight. Working out their shared geometry in one place lets safety engineers, economists, and organizational stewards spot these failure modes early.

| Resource | Link |
| :--- | :--- |
| Companion Manuscript (`P10`) | *Relational Agency, Signed-Memory Fragility, Sheaf Cutset Opacity, and Formal Interpretation Boundaries* in [open-library](https://github.com/OperatorPhoenix/open-library) |
| Upstream Foundations | [verification-kernel](https://github.com/OperatorPhoenix/verification-kernel) · [economic-networks](https://github.com/OperatorPhoenix/economic-networks) |
| Adjacent Repositories | [theia-communities](https://github.com/OperatorPhoenix/theia-communities) · [theia-swarms](https://github.com/OperatorPhoenix/theia-swarms) · [atlas-whitebox](https://github.com/OperatorPhoenix/atlas-whitebox) |
| Technical Specification & License | [REFERENCE.md](REFERENCE.md) · `MITNC-1.1` (`LicenseRef-MITNC-1.1`, `LICENSE`); citation in `CITATION.cff` |
