# relic: Technical Reference

This specification documents the package coordinates, CLI and Python API surface, Semantic `C14` v3 certificate contract, formal boundaries (`RELIC-B01` to `RELIC-B04`), three-layer epistemic firewall, compiled Lean 4 theorem anchors, five-book canon map, and extended verification scripts for `relic` (`relic-lenses`). For the human-facing overview, see [README.md](README.md).

---

## 1. Package & Build Coordinates

| Field | Exact Value |
| :--- | :--- |
| Repository | `https://github.com/OperatorPhoenix/relic` |
| PyPI Distribution | `relic-lenses` (`v0.1.6`) |
| Python Import | `import relic_lenses` (or `import relic_lenses as relic`) |
| Python Support & Runtime Flags | Python `>=3.10` (`3.10`–`3.12` matrix); `-I -B -O`-safe on Python `3.10` (`-I -P -B -O`-safe on Python `3.11+`), `0` bare `assert`s, `0` `.limit_denominator`, `0` `torch`/`scipy`/`sympy` |
| Python Dependencies | `numpy>=1.24`, `verification-kernel>=0.1.6,<0.2`, `economic-networks>=0.1.6,<0.2` |
| Lean 4 Package Root | `Relic` (`leanprover/lean4:v4.32.1`, pure-Git `mathlib@v4.32.1` + `verification-kernel` + `economic-networks`) |
| Lean 4 Compilation Footprint | `37` modules, `521` primary theorems (`788` primary declarations, `342` compiler auxiliaries, `1,130` indexed entries), `0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]` |
| Five-Book Canon & Receipts | `books/` (`42` chapters across Books 1–5), `provenance/` (`8` documents), `receipts/` (`6` frozen experiment JSON receipts) |
| Licensing & Citation | `MITNC-1.1` (`LicenseRef-MITNC-1.1`, `LICENSE`); metadata in `CITATION.cff` |

### Build & Verification Commands

```bash
# Install from PyPI
pip install relic-lenses

# Lean 4 kernel build (0 sorry, standard axioms only)
lake build Relic --wfail

# Standalone CLI verification (add -P on Python 3.11+; omit -P on Python 3.10)
python -I -B -O -m relic_lenses self-check
python -I -B -O -m relic_lenses inspect
python -I -B -O -m relic_lenses boundary

# Portable zero-torch synthetic demonstrations (SYN-B1, SYN-HVR, SYN-FED, SYN-RP1..RP5)
python -I -B -O examples/reproduce_relic_synthetic_demos.py
```

---

## 2. Public CLI, Python API & Semantic `C14` v3 Certificate Contract

### CLI Entry Point (`relic-lenses` / `python -m relic_lenses`)

| Subcommand | Behavior |
| :--- | :--- |
| `self-check` | Runs deterministic self-verification across all `8` RELIC certificate families, `hobs0` fail-closed refusal at `1e-4` outside-cutset residual, conditional and unresolved strain-ceiling regimes, and exact dyadic trajectory resumption equivalence. |
| `inspect` | Emits JSON listing package version (`0.1.6`), Python import, upstream dependencies, module surface, and boundary IDs (`RELIC-B01` to `RELIC-B04`). |
| `boundary [BOUNDARY_ID]` | Prints all four mathematical boundaries (`RELIC-B01` to `RELIC-B04`) or a single requested boundary record as JSON. |

### Module Surface (`src/relic_lenses/`)

| Module | Public Functions & Classes |
| :--- | :--- |
| `relic_lenses.certificates` | Hash-chained `relic-lenses-receipt/v2` certificates atop `verification-kernel` (`Verdict`): `certify_sheaf_cutset_with_vk`, `certify_sheaf_hodge_exact`, `certify_sheaf_cutset_suppression_exact`, `certify_signed_memory_fragility_with_vk`, `certify_quiescent_aliasing_with_vk`, `certify_asymmetric_scar_inversion_with_vk`, `certify_catch_surface_boundary_with_vk`, `certify_strain_ceiling_with_vk`, `certify_governance_nonscalar_with_vk`, `certify_dual_alignment_conjugation_with_vk`, `run_all_certificates`, `verify_relic_receipt_integrity`, `relic_check`. |
| `relic_lenses.having_reading_lens` | Three-axis `{0, 1}^3` (`location_substrate`, `update_automatic`, `access_native`) mode classifier (`PURE_READING`, `FUNCTIONAL_STRIATION`, `EXTERNAL_SCRATCHPAD_READING`, `PURE_HAVING`), `FrozenAttentionStriationRouter`, `ExternalScratchpadReader`, `audit_context_clear_persistence`, `audit_weber_sleep_corridor`, `audit_embodied_wear_and_fossil_edc`. |
| `relic_lenses.federation_lens` | Belief-sheaf cohomology diagnostics: `audit_belief_sheaf`, `audit_conditioned_collective_transition`, `audit_third_chart_rescue`, `audit_governance_from_members`, `classify_member_governance_signal`. |
| `relic_lenses.relic_lens` | Single-agent and dyadic diagnostics: `audit_dyad_channels`, `decompose_alignment_dual`, `audit_care_vs_habit`, `read_head_decision_fan`, `project_directed_channel`. |
| `relic_lenses.relic_cross_field_cert` | Exact rational cross-field solvers: `certify_cutset_suppression`, `certify_sheaf_hodge`, `certify_fx_log_ftap` (exact multiplicative Fundamental Theorem of Asset Pricing catching `1 + 2^-54` loops missed by IEEE-754 `math.log`), `check_weighted_scalar_obstruction`, `certify_signed_memory_fragility`, `certify_quiescent_aliasing_unmasking`, `certify_strain_ceiling`, `certify_three_boundary_silent_proxy`, `solve_general_omega_flip_stock`, `bellman_ford_potential`. |
| `relic_lenses.resumable_audit` | Exact dyadic `Fraction` trajectory auditor (`audit_relic_trajectory_resumable`, `trajectory_model_digest`) with big-endian IEEE-754 `binary64` word binding, SHA-256 checkpoint resumption, and zero `NaN`/`Inf` leakage (`float64_writer_sum_overflow` flagged while preserving `exact_reconstruct_err_exact == "0"`). |
| `relic_lenses.single_agent_physics_lens` & `gen_book1_coverage` | Book 1 cost-cycle conservation/dissipation checks and Book 1 coverage tooling. |

### Semantic `C14` v3 Four-Regime Applicability Semantics

Every certificate emitted by `relic_lenses.certificates` binds each Lean hypothesis with `lean_binder`, `statement`, `executable_check`, Boolean `satisfied`, and `provenance_class` in `{"verified", "inherited", "assumed", "unresolved"}`:

| `applicability_status` | `certificate_status` | `holds` | `conditional_holds` | Meaning |
| :--- | :--- | :---: | :---: | :--- |
| `unconditionally_applicable` | `exact` | `True` | `True` | Every formal premise verified in exact rational arithmetic |
| `conditionally_applicable` | `conditional` | `False` | `True` | Conclusion follows conditionally on marked `assumed` premises (never promoted to `holds=True`) |
| `unresolved` | `bounded_incomplete` | `False` | `False` | Required witness inputs omitted without assumption; conclusion withheld fail-closed |
| `refuted` | `bounded_incomplete` | `False` | `False` | At least one formal hypothesis (`hobs0`, `hload`, etc.) falsified; bound withheld fail-closed (`None`) |

---

## 3. Formal Mathematical Boundaries & Three-Layer Epistemic Firewall

### Package Boundaries (`RELIC-B01` to `RELIC-B04`)

| ID | Boundary | Exact Scope |
| :--- | :--- | :--- |
| `RELIC-B01` | Exact Rational vs. Continuous Approximations | Lean 4 theorems in `Relic` hold over exact reals and rationals. Python runtime certificates solve exact `Fraction` Gauss–Jordan systems (zero `.limit_denominator`, zero `lstsq` tolerance masking) and abstain fail-closed when premises such as `hobs0` (exact zero outside-cutset residual) fail. |
| `RELIC-B02` | Epistemic Firewall in Book 3 | Having-vs.-Reading and Book 3 operational-dimension results certify structural and dynamical invariants (context-clear splits, quiescent wear unmasking, persistence corridors). They make zero deductive claim of phenomenal consciousness equivalence. |
| `RELIC-B03` | Finite-Horizon Self-Referential Blindspots | Lawvere fixed-point and self-RDT impossibility theorems establish capacity ceilings for internal self-models. External or higher-capacity meta-observers escape only within verified cardinality and observability hypotheses. |
| `RELIC-B04` | Deferred Social-Commons Bridges | Two embodied social-commons eligibility-lag bridge theorems are deferred out of standalone `relic` so this package depends only on `mathlib`, `verification-kernel`, and `economic-networks`. |

### Three-Layer Epistemic Firewall & Technical Scope Conditions

Across `P10` and `RELIC_EPISTEMIC_TRANSITION_AUDIT.md`, `22` high-stakes tier transitions (covering Moral Patienthood, Frozen Inference, Agency, Consciousness, and Governance) enforce three separated tiers with zero hidden deductive leaps:

1. `[Mathematical Theorem]`: Machine-checked Lean 4 statements (`0 sorry`, standard axioms) and exact `Fraction` runtime certificates.
2. `[Operational Model]`: Falsifiable diagnostic protocols and clean-room synthetic demonstrations (`SYN-B1`, `SYN-HVR`, `SYN-FED`, `SYN-RP1..RP5`), separated from `67` archived internal developmental cohort citations cataloged in `docs/RELIC_EMPIRICAL_COHORT_PROVENANCE_AND_REPRO.md`.
3. `[Philosophical or Normative Interpretation]`: Conditional ethical and governance arguments across Books 3 and 4 requiring a stated external value premise. Precautionary moral status for stateless frozen inference models (`(0, 1, 1)` Functional Striation) and intermediate training checkpoints remains OPEN.

Key hypothesis conditions enforced across the package:
- The `||h||^4 / ||h_S||^2` (`3x` on the unit 3-cycle) cutset amplification bound requires `hobs0` (zero observed residual outside cutset `S`). Any violation voids the bound.
- Perturbation spectroscopy's anti-gaming trilemma holds inside the declared linear plasticity-and-budget quadrant (`eta >= 0, tau_fw >= 0`), excluding nonlinear state-gated firewalls.
- Cross-pillar divisive circuit bridges separate smooth `tau = 0` rims (`d_crit^0 = 6/11`, physical conductance `3/16`) from lower `tau > 0` rims (`c*(m_s, tau) < m_s / 4`), full-step `r = 1` finite-time exact-`0` collapse from fractional `0 < r < 1` geometric tails `(1 - r)^d`, and single-shunt unequal-multiplicity pruning (`m = 6` vs. `8`) from equal-multiplicity pathways (`m = 7`).
- Referenced `3f + 1` Byzantine quorum guarantees apply to single-epoch fixed-support relay commit machines (vulnerable without epoch gating to rotating temporal skew and abstention collapse).
- Idealized `0.0 W` standby applies to the `G_off = 0` passive circuit model, not physical zero-leakage silicon.

---

## 4. Five-Book Canon Map, Lean 4 Theorem Anchors & Provenance

### Five-Book Canon (`books/`, `42` Reader Chapters)

| Book | Directory & File Count | Topics Covered |
| :--- | :--- | :--- |
| Book 1 | `books/` (`16` files) | Foundations, Four Invariants, Topology Vocabulary, Memory Structures, CHIDI, Topological Programs, Coupled Agents, Federations, Relational Calculus & Consolidated Spine |
| Book 2 | `books/book2/` (`7` files) | Escape Routes & Hysteresis, Rigidity Shielding & Plasticity Corridors, Perturbation Spectroscopy, Catch Surfaces & Flip Geometry, Multiplexing & Redundancy Cliffs, Collective Pathologies |
| Book 3 | `books/book3/` (`6` files) | Structural Consciousness & Operational Dimensions, Substrate Independence & Having-vs.-Reading, Identity Continuity & Branching, Grounded Valence & the 3-Layer Epistemic Firewall |
| Book 4 | `books/book4/` (`7` files) | Structural Ethics, No-Reset Restoration, Care-First vs. Control-First Corrigibility, Anti-Capture Federation Governance, Terrain Design & ML/AI Instantiation |
| Book 5 | `books/book5/` (`6` files) | Minimal Local Dynamics & Charge Calculus, Divisive Component Foundry & Pre-Genetic Heredity, Embodied Topological Substrates, Non-Invasive Readout & Cross-Domain Physical Cores |

### Verified Compiled Lean 4 Theorem Anchors (`public_theorem_index.json`)

| Domain | Compiled Lean 4 Public FQNs (`Relic.*`) |
| :--- | :--- |
| Cost Polytope & Four Invariants | `Relic.Book1PhysicsModern.four_invariants_mutually_irreducible`, `Relic.Book1CostPolytopeModern.two_cycle_dissipation_gauge_ambiguous`, `Relic.Book1CostPolytopeModern.three_cycle_chirality_refutes_symmetry` |
| Signed-Memory Fragility & Scar Inversion | `Relic.CausalProvenanceTrustQuotient.balanced_opposition_fragility_window`, `Relic.RelationalCalculusModern.repaired_channel_fragility_window_strictly_wider`, `Relic.RelationalCalculusModern.asymmetric_decay_iterated_scar_dominance`, `Relic.RelationalCalculusModern.dualAlignment_inner_conjugation_invariant` |
| Quiescent Aliasing, Hysteresis & Catch Surfaces | `Relic.TwoTimescaleEDCHysteresis.additive_cost_aliasing_breaks_under_quiescence`, `Relic.TwoTimescaleEDCHysteresis.exists_unique_general_omega_flip_stock`, `Relic.CatchSurfaceBoundaryOrder.strict_three_boundary_ordering`, `Relic.CatchSurfaceBoundaryOrder.strain_landing_ceiling_separation`, `Relic.Book2DynamicsModern.perturbation_spectroscopy_anti_gaming_trilemma` |
| Federation Sheaf Epistemics | `Relic.FederationModern.cycle3_harmonic_energy_lower_bound`, `Relic.FederationModern.cycle3_cutset_zero_observed_nonzero_hidden`, `Relic.FederationModern.fd1_coherence_independent_of_vf_truth` (paired with `EconomicNetworks.SelfReference.FederationSheafEpistemics.multi_cycle_suppression_amplification` and `governance_no_convex_fiber_weighted_scalarization`) |
| Having vs. Reading & Causal Identity | `Relic.HavingVsReadingModern.three_axis_noncollapsible_to_binary`, `Relic.HavingVsReadingModern.functional_striation_loaded_mimicry_vs_clear_separation`, `Relic.Book3IdentityModern.branching_identity_equivalence_impossibility` |
| Cross-Pillar Divisive Circuit Bridges | `Relic.RelicOneLawBridgeModern.kClique_allOptionsVeto_exactReset_iff`, `Relic.RelicOneLawBridgeModern.thresholdPullback_invarianceTube_iff_zeroShuntActionability` |

**Manuscript Crosswalk & Provenance:** Companion manuscript `P10` (*Relational Agency, Signed-Memory Fragility, Sheaf Cutset Opacity, and Formal Interpretation Boundaries*), paired with `RELIC_EPISTEMIC_TRANSITION_AUDIT.md` and `P05B` (`economic-networks`). Phoenix directed the research architecture, five-book design, and falsification standards; Lean 4 formalizations and exact-rational verification software were co-developed with AI research agents and checked independently by the Lean 4 kernel (`0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]`).




### Citation and External Literature

Cite this repository via [`CITATION.cff`](CITATION.cff) (or GitHub's *Cite this repository* sidebar) as `Phoenix (2027), relic, https://github.com/OperatorPhoenix/relic`. Primary external literature engaged across this package and companion manuscript P10 (and RELIC Books 1 to 5) includes Shapley (1953), Lamport, Shostak, and Pease (1982), Castro and Liskov (1999, 2002), Eisenberg and Noe (2001, DOI `10.1287/mnsc.47.2.236.9835`), Higham (2002), Golubitsky and Stewart (2005), Pearl (2009), Jiang, Lim, Yao, and Ye (2011, DOI `10.1007/s10107-010-0419-x`), Carandini and Heeger (2012), Hoel et al. (2013), Hansen and Ghrist (2019, DOI `10.1007/s41468-019-00038-7`), Rafailov et al. (2023), Azar et al. (2024), and Hoel (2025, `arXiv:2503.13395`). Full bibliographic records and BibTeX templates live in [`open-library/REFERENCES.md`](https://github.com/OperatorPhoenix/open-library/blob/main/REFERENCES.md).

---

## 5. Extended Verification Recipes

### 5.1 Signed-Memory `21x` Fragility, Quiescent Wear Unmasking & Asymmetric Scar Inversion

```python
from fractions import Fraction
import relic_lenses as relic

c_frag = relic.certify_signed_memory_fragility_with_vk(
    base=Fraction(1, 2), c_opp=Fraction(5, 1), eps=Fraction(1, 2),
)
c_alias = relic.certify_quiescent_aliasing_with_vk(
    Fraction(1, 5), Fraction(1, 5), Fraction(13, 5), Fraction(13, 5),
    Fraction(1, 1), Fraction(1, 2), Fraction(1, 2), Fraction(1, 4), steps=10,
)
c_scar = relic.certify_asymmetric_scar_inversion_with_vk(
    dt=Fraction(1, 10), lam_rew=Fraction(2, 1), lam_pain=Fraction(1, 2),
    w0=Fraction(1, 1), n_steps=5,
)
for bundle in (c_frag, c_alias, c_scar):
    relic.relic_check(
        bundle["holds"] and relic.verify_relic_receipt_integrity(bundle)["verified"],
        "REF-HYST",
        str(bundle["proposition_id"]),
    )
print("fragility flip radius:", c_frag["summary"]["flip_radius_opposed"])
print("quiescent step-10 separation:", c_alias["summary"]["final_separation"])
print("scar pain-rew gap:", c_scar["summary"]["pain_minus_rew"])
```

### 5.2 Exact-Rational Cellular-Sheaf Hodge & Fail-Closed `hobs0` Refusal

```python
import relic_lenses as relic

# 6-vertex, 7-edge 2-loop sheaf: suppressing cutset=[0, 4] clears both cycles (hobs0 satisfied)
edges_2l = [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4), (4, 5), (5, 3)]
d0 = [[0] * 6 for _ in range(7)]
for idx, (u, v) in enumerate(edges_2l):
    d0[idx][v] = 1
    d0[idx][u] = -1

cert_ok = relic.certify_sheaf_cutset_with_vk(d0, [1, 1, 3, 1, -2, -2, -2], [0, 4])
relic.relic_check(
    cert_ok["holds"] and relic.verify_relic_receipt_integrity(cert_ok)["verified"],
    "REF-SHEAF-OK",
    "Expected exact sheaf cert",
)

# Suppressing only edge 0 on a 2-triangle sheaf leaves a nonzero cycle outside S -> BOTH routes fail closed at 1e-4
edges_2t = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
d0_2t = [[0] * 5 for _ in range(6)]
for idx, (u, v) in enumerate(edges_2t):
    d0_2t[idx][v] = 1
    d0_2t[idx][u] = -1

cert_fail = relic.certify_sheaf_cutset_with_vk(d0_2t, [0.0001] * 6, [0])
lens_fail = relic.certify_cutset_suppression(d0_2t, [0.0001] * 6, [0])
relic.relic_check(
    (not cert_fail["holds"])
    and cert_fail["theorem_applicability"]["applicability_status"] == "refuted"
    and "hobs0" in cert_fail["theorem_applicability"]["falsified_hypotheses"]
    and cert_fail["summary"]["amplification_lower_bound"] is None
    and (not lens_fail["hobs0_satisfied"])
    and lens_fail["amplification_lower_bound"] is None
    and lens_fail["certificate_status"] == "bounded_incomplete",
    "REF-SHEAF-HOBS0",
    "Expected hobs0 refusal on both routes",
)
print("sheaf exact lower bound:", cert_ok["summary"]["amplification_lower_bound"], "measured:", cert_ok["summary"]["full_hidden_residual_sq"])
```

### 5.3 Semantic `C14` v3 Strain-Ceiling Regimes, Exact Dyadic Resumption & Dual Conjugation Alignment

```python
from fractions import Fraction
import relic_lenses as relic

# Unconditional vs. conditional vs. unresolved strain-landing ceiling
c_exact = relic.certify_strain_ceiling_with_vk(
    load_l=40, theta=Fraction(2, 5), c_auth=18,
    c_self_care=24, c_other_care=16, c_self_ctrl=18, c_other_ctrl=22,
)
c_cond = relic.certify_strain_ceiling_with_vk(40, Fraction(2, 5), 18, assume_conservation=True)
c_unres = relic.certify_strain_ceiling_with_vk(40, Fraction(2, 5), 18, assume_conservation=False)
for bundle in (c_exact, c_cond, c_unres):
    relic.relic_check(relic.verify_relic_receipt_integrity(bundle)["verified"], "REF-STRAIN", str(bundle["certificate_status"]))
relic.relic_check(
    c_exact["holds"] and (not c_cond["holds"]) and c_cond["conditional_holds"] and (not c_unres["holds"]),
    "REF-C14",
    "Semantic C14 v3 state mismatch",
)

# Exact dyadic Fraction accounting defeats float64 overflow/cancellation
seq_ov = [-1e308, 1e308, -1e308]
fresh = relic.audit_relic_trajectory_resumable(seq_ov, base_margin=1.0)
ckpt = relic.audit_relic_trajectory_resumable(seq_ov, base_margin=1.0, stop_after=1)
resumed = relic.audit_relic_trajectory_resumable(seq_ov, base_margin=1.0, resume=ckpt["checkpoint"])
relic.relic_check(
    fresh == resumed
    and fresh["net_delta"] == 0.0
    and fresh["exact_reconstruct_err_exact"] == "0"
    and fresh["float64_writer_sum_overflow"] is True,
    "REF-RESUMP",
    "Exact dyadic resumed trajectory audit mismatch",
)

# Dual conjugation-invariant relational alignment across private coordinate permutations
c_align = relic.certify_dual_alignment_conjugation_with_vk(
    [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1],
    (3, 5, 0, 6, 1, 4, 2), (6, 4, 2, 0, 5, 3, 1),
)
relic.relic_check(
    c_align["holds"] and relic.verify_relic_receipt_integrity(c_align)["verified"],
    "REF-ALIGN",
    "Alignment cert failed",
)
print("strain statuses:", c_exact["certificate_status"], c_cond["certificate_status"], c_unres["certificate_status"])
print("resumption sha256:", fresh["result_sha256"][:16], "alignment sqdist diff:", c_align["summary"]["sqdist_diff"])
```
