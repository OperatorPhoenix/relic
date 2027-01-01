import Relic.CausalProvenanceTrustQuotient.SignedMemoryAndLineage
import Relic.CausalProvenanceTrustQuotient.DynamicalTrustSignature
import Relic.CausalProvenanceTrustQuotient.QIFOptimalityAndUniqueness

/-!
# Causal Provenance, 3-Way Separation, Lineage-Relative Rollback & Privacy-Bounded Trust Quotients

Barrel module re-exporting all three submodules of `CausalProvenanceTrustQuotient`:
1. `SignedMemoryAndLineage`: countervailing signed memory (`B1.C5`) wired into `ControlFlipLaw`,
   lineage-relative rollback and replacement-race obstruction, and the 3-way separation theorem.
2. `DynamicalTrustSignature`: dynamical Myhill–Nerode Trust Signatures on `DeterministicSystem`
   and static `TrustSig R` quotients with Blackwell post-processing and fiber dominance.
3. `QIFOptimalityAndUniqueness`: universal QIF `g`-vulnerability privacy optimality, exact strict
   Bayes-vulnerability uniqueness, scope-widening privacy loss, and 3-axis reliance necessity.
-/
