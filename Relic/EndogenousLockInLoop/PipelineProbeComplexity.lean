import Mathlib

/-!
# Factored `EvalPipeline` & Exact Black-Box vs. Intervention-Oracle `Ω`-Probe Complexity

Defines the five-stage `EvalPipeline`, `RefSpec`, `OmegaClass`, single-stage repairs, and adaptive
binary decision trees (`AdaptiveTree`). Proves passive black-box I/O indistinguishability, the
`≥ 4/5` passive classifier error floor, universal `|S| ≤ 2^depth` and Kronecker-delta lower bounds
(`depth ≥ |S| - 1`, `∑ qc ≥ |S|(|S|+1)/2 - 1`), and the exact 5-`Ω` separation (`depth 4 / total 14`
vs. `depth 3 / total 12`).
-/

set_option autoImplicit false

namespace Relic.EndogenousLockInLoop

open scoped BigOperators
open Finset

section PipelineAndProbeComplexity

/-- Factored five-stage evaluation-action pipeline (`sense → state → eval → gate → transmit`). -/
structure EvalPipeline (X O S V A : Type*) where
  sense    : X → O
  state    : O → S
  eval     : Option (S → V)
  gate     : X → Bool
  fallback : X → A
  transmit : V → A

/-- Reference specification for a factored five-stage pipeline. -/
structure RefSpec (X O S V A : Type*) where
  refSense    : X → O
  refState    : O → S
  refEval     : S → V
  refTransmit : V → A

/-- Ground-truth action induced by composing the reference stages. -/
def RefSpec.truth {X O S V A : Type*} (spec : RefSpec X O S V A) (x : X) : A :=
  spec.refTransmit (spec.refEval (spec.refState (spec.refSense x)))

/-- Structural accessibility (`true` = in `R`, `false` = in `Ω`). -/
def EvalPipeline.accessible {X O S V A : Type*} (P : EvalPipeline X O S V A) (x : X) : Bool :=
  P.eval.isSome && P.gate x

/-- Mandate predicate `Λ(x)`: `true` iff `x ∈ Ω`. -/
def EvalPipeline.mandated {X O S V A : Type*} (P : EvalPipeline X O S V A) (x : X) : Bool :=
  !(P.accessible x)

/-- Active evaluation verdict when both channel and gate permit execution. -/
def EvalPipeline.evalVerdict {X O S V A : Type*} (P : EvalPipeline X O S V A) (x : X) : Option V :=
  match P.eval with
  | none => none
  | some e => if P.gate x then some (e (P.state (P.sense x))) else none

/-- Executed pipeline action at world state `x`. -/
def EvalPipeline.run {X O S V A : Type*} (P : EvalPipeline X O S V A) (x : X) : A :=
  match P.evalVerdict x with
  | none => P.fallback x
  | some v => P.transmit v

/-- Replace an installed evaluator while preserving `eval = none`. -/
def EvalPipeline.reEval {X O S V A : Type*} (P : EvalPipeline X O S V A) (e' : S → V) :
    EvalPipeline X O S V A :=
  { P with eval := P.eval.map (fun _ => e') }

/-- Verdict-driven streaming gate edit (`B1.C6-C30`): updates `gate x` via `editRule x v` iff
`P.evalVerdict x = some v`, leaving `gate x` unchanged when `P.evalVerdict x = none`. -/
def EvalPipeline.streamingGateStep {X O S V A : Type*}
    (P : EvalPipeline X O S V A) (editRule : X → V → Bool) : EvalPipeline X O S V A :=
  { P with
    gate := fun x =>
      match P.evalVerdict x with
      | none => P.gate x
      | some v => editRule x v }

/-- Naive local coherence monitor: fires iff evaluation actively runs AND contradicts `refEval`
applied to the evaluator's own local input state. -/
def naiveLocalMonitorAlarm {X O S V A : Type*} [DecidableEq V]
    (P : EvalPipeline X O S V A) (refEval : S → V) (x : X) : Bool :=
  match P.evalVerdict x with
  | none => false
  | some v => decide (v ≠ refEval (P.state (P.sense x)))

/-- The five structural Ω access failure classes (`B1.C7-C18`). -/
inductive OmegaClass where
  | omegaI
  | omegaE
  | omegaInfo
  | omegaInt
  | omegaTrans
  deriving DecidableEq

instance : Fintype OmegaClass where
  elems := {.omegaI, .omegaE, .omegaInfo, .omegaInt, .omegaTrans}
  complete := by intro c; cases c <;> decide

theorem card_omegaClass : Fintype.card OmegaClass = 5 := by decide

/-- Single-stage repair operators matching `spec` at exactly one pipeline stage. -/
def repairStage {X O S V A : Type*} (k : OmegaClass) (spec : RefSpec X O S V A)
    (P : EvalPipeline X O S V A) : EvalPipeline X O S V A :=
  match k with
  | .omegaI     => { P with eval := some spec.refEval }
  | .omegaE     => { P with gate := fun _ => true }
  | .omegaInfo  => { P with sense := spec.refSense }
  | .omegaInt   => { P with state := spec.refState }
  | .omegaTrans => { P with transmit := spec.refTransmit }

/-- Targeted single-state Ω witnesses: match `spec.truth` on EVERY `x ≠ x*`, fail identically to
`a_bad` at `x*`, and trigger zero local monitor alarm everywhere on `X`. -/
def targetedOmegaWitness {X O S V A : Type*} [DecidableEq X] [DecidableEq O] [DecidableEq V]
    (spec : RefSpec X O S V A) (xStar : X) (o_bad : O) (s_bad : S) (a_bad : A)
    (c : OmegaClass) : EvalPipeline X O S V A :=
  let fb : X → A := fun x => if x = xStar then a_bad else spec.truth x
  match c with
  | .omegaI =>
    { sense := spec.refSense, state := spec.refState, eval := none,
      gate := fun _ => true, fallback := fb, transmit := spec.refTransmit }
  | .omegaE =>
    { sense := spec.refSense, state := spec.refState, eval := some spec.refEval,
      gate := fun x => decide (x ≠ xStar), fallback := fb, transmit := spec.refTransmit }
  | .omegaInfo =>
    { sense := fun x => if x = xStar then o_bad else spec.refSense x,
      state := spec.refState, eval := some spec.refEval,
      gate := fun _ => true, fallback := fb, transmit := spec.refTransmit }
  | .omegaInt =>
    { sense := spec.refSense,
      state := fun o => if o = spec.refSense xStar then s_bad else spec.refState o,
      eval := some spec.refEval, gate := fun _ => true, fallback := fb,
      transmit := spec.refTransmit }
  | .omegaTrans =>
    { sense := spec.refSense, state := spec.refState, eval := some spec.refEval,
      gate := fun _ => true, fallback := fb,
      transmit := fun v => if v = spec.refEval (spec.refState (spec.refSense xStar))
        then a_bad else spec.refTransmit v }

/-- **Passive Black-Box Full-Domain Indistinguishability Theorem:**
Over ANY domain `(X, O, S, V, A)` where `spec` is non-degenerate at `x*`, all 5 targeted witnesses
have IDENTICAL full-domain I/O functions `X → A`, IDENTICAL zero local-monitor maps `X → Bool`,
AND obey the exact 5×5 Kronecker-delta repair matrix at `x*`. -/
theorem targeted_black_box_io_indistinguishable {X O S V A : Type*}
    [DecidableEq X] [DecidableEq O] [DecidableEq V]
    (spec : RefSpec X O S V A) (xStar : X) (o_bad : O) (s_bad : S) (a_bad : A)
    (ha : a_bad ≠ spec.truth xStar)
    (hso : spec.refState o_bad = s_bad)
    (hva : spec.refTransmit (spec.refEval s_bad) = a_bad)
    (hSenseInj : ∀ x : X, spec.refSense x = spec.refSense xStar → x = xStar)
    (hVerdictInj : ∀ x : X,
      spec.refEval (spec.refState (spec.refSense x)) =
        spec.refEval (spec.refState (spec.refSense xStar)) → x = xStar) :
    let W := targetedOmegaWitness spec xStar o_bad s_bad a_bad
    (∀ c : OmegaClass, ∀ x : X, (W c).run x = if x = xStar then a_bad else spec.truth x) ∧
    (∀ c : OmegaClass, ∀ x : X, naiveLocalMonitorAlarm (W c) spec.refEval x = false) ∧
    (∀ k c : OmegaClass, (repairStage k spec (W c)).run xStar = spec.truth xStar ↔ k = c) := by
  intro W
  have ha' : a_bad ≠ spec.refTransmit (spec.refEval (spec.refState (spec.refSense xStar))) := ha
  refine ⟨fun c x => ?_, fun c x => ?_, fun k c => ?_⟩
  · cases c with
    | omegaI => simp [W, targetedOmegaWitness, EvalPipeline.run, EvalPipeline.evalVerdict]
    | omegaE =>
      by_cases hx : x = xStar
      · subst hx; simp [W, targetedOmegaWitness, EvalPipeline.run, EvalPipeline.evalVerdict]
      · simp [W, targetedOmegaWitness, EvalPipeline.run, EvalPipeline.evalVerdict, hx, RefSpec.truth]
    | omegaInfo =>
      by_cases hx : x = xStar
      · subst hx; simp [W, targetedOmegaWitness, EvalPipeline.run, EvalPipeline.evalVerdict, hso, hva]
      · simp [W, targetedOmegaWitness, EvalPipeline.run, EvalPipeline.evalVerdict, hx, RefSpec.truth]
    | omegaInt =>
      by_cases hx : x = xStar
      · subst hx; simp [W, targetedOmegaWitness, EvalPipeline.run, EvalPipeline.evalVerdict, hva]
      · have hneO : spec.refSense x ≠ spec.refSense xStar := fun h => hx (hSenseInj x h)
        simp [W, targetedOmegaWitness, EvalPipeline.run, EvalPipeline.evalVerdict, hx, hneO, RefSpec.truth]
    | omegaTrans =>
      by_cases hx : x = xStar
      · subst hx; simp [W, targetedOmegaWitness, EvalPipeline.run, EvalPipeline.evalVerdict]
      · have hneV : spec.refEval (spec.refState (spec.refSense x)) ≠
            spec.refEval (spec.refState (spec.refSense xStar)) := fun h => hx (hVerdictInj x h)
        simp [W, targetedOmegaWitness, EvalPipeline.run, EvalPipeline.evalVerdict, hx, hneV, RefSpec.truth]
  · cases c <;> by_cases hx : x = xStar <;>
      simp [W, targetedOmegaWitness, naiveLocalMonitorAlarm, EvalPipeline.evalVerdict, hx]
  · cases k <;> cases c <;>
      simp [W, targetedOmegaWitness, repairStage, EvalPipeline.run, EvalPipeline.evalVerdict,
        RefSpec.truth, hso, hva, ha']

/-- **Passive Black-Box Classifier Error Floor (`≥ 4/5 = 80%` Errors):**
If a family `obs : OmegaClass → β` is constant across all 5 `Ω` classes, then ANY deterministic
classifier `D : β → OmegaClass` misclassifies AT LEAST `4` out of `5` classes. -/
theorem black_box_classifier_error_floor {β : Type*}
    (obs : OmegaClass → β) (hconst : ∀ c₁ c₂ : OmegaClass, obs c₁ = obs c₂)
    (D : β → OmegaClass) :
    4 ≤ (Finset.univ.filter (fun c : OmegaClass => D (obs c) ≠ c)).card := by
  set g : OmegaClass := D (obs .omegaI)
  have hSub : (Finset.univ.erase g) ⊆ Finset.univ.filter (fun c : OmegaClass => D (obs c) ≠ c) := by
    intro c hc
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [hconst c .omegaI]; exact fun h => hc.1 h.symm
  have hcard : (Finset.univ.erase g).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ, card_omegaClass]
  exact hcard ▸ Finset.card_le_card hSub

/-! ### Adaptive Binary Decision Trees & Exact Query-Complexity Lower Bounds -/

/-- General adaptive binary decision tree querying `Q` and returning an identification in `Ans`. -/
inductive AdaptiveTree (Q Ans : Type*) where
  | leaf (guess : Ans)
  | branch (query : Q) (onTrue : AdaptiveTree Q Ans) (onFalse : AdaptiveTree Q Ans)

/-- Worst-case query depth of an adaptive binary decision tree. -/
def AdaptiveTree.depth {Q Ans : Type*} : AdaptiveTree Q Ans → ℕ
  | .leaf _ => 0
  | .branch _ tT tF => 1 + max tT.depth tF.depth

/-- Output guess of `T` when interacting with a binary oracle `oracle : Q → Bool`. -/
def AdaptiveTree.eval {Q Ans : Type*} : AdaptiveTree Q Ans → (Q → Bool) → Ans
  | .leaf g, _ => g
  | .branch q tT tF, oracle => if oracle q then tT.eval oracle else tF.eval oracle

/-- Exact number of oracle queries executed by `T` on a given `oracle : Q → Bool`. -/
def AdaptiveTree.queryCount {Q Ans : Type*} : AdaptiveTree Q Ans → (Q → Bool) → ℕ
  | .leaf _, _ => 0
  | .branch q tT tF, oracle => 1 + if oracle q then tT.queryCount oracle else tF.queryCount oracle

/-- Kronecker-delta (one-vs-all) binary oracle: returns `true` iff `q = c`. -/
def deltaOracle {α : Type*} [DecidableEq α] (c q : α) : Bool :=
  decide (q = c)

/-- **Universal Information-Theoretic Binary Decision-Tree Bound (`|S| ≤ 2^depth`):**
For ANY binary oracle family `O : α → Q → Bool`, any tree `T` identifying every `c ∈ S`
satisfies `S.card ≤ 2 ^ T.depth`. -/
theorem general_binary_tree_leaves_bound {α Q : Type*} [DecidableEq α]
    (O : α → Q → Bool) (T : AdaptiveTree Q α) :
    ∀ S : Finset α, (∀ c ∈ S, T.eval (O c) = c) → S.card ≤ 2 ^ T.depth := by
  induction T with
  | leaf g =>
    intro S hId
    have hSub : S ⊆ {g} := fun c hc => Finset.mem_singleton.mpr (hId c hc).symm
    simpa [AdaptiveTree.depth] using Finset.card_le_card hSub
  | branch q tT tF ihT ihF =>
    intro S hId
    set ST := S.filter (fun c => O c q = true)
    set SF := S.filter (fun c => O c q = false)
    have hST := ihT ST fun c hc => by
      simp only [ST, Finset.mem_filter] at hc; simpa [AdaptiveTree.eval, hc.2] using hId c hc.1
    have hSF := ihF SF fun c hc => by
      simp only [SF, Finset.mem_filter] at hc; simpa [AdaptiveTree.eval, hc.2] using hId c hc.1
    have hPart : ST.card + SF.card = S.card := by
      rw [show SF = S.filter (fun c => ¬(O c q = true)) by ext c; simp only [SF, Finset.mem_filter]; cases O c q <;> simp]
      exact Finset.card_filter_add_card_filter_not (s := S) (p := fun c => O c q = true)
    have hPowT := Nat.pow_le_pow_right (n := 2) (by norm_num) (le_max_left tT.depth tF.depth)
    have hPowF := Nat.pow_le_pow_right (n := 2) (by norm_num) (le_max_right tT.depth tF.depth)
    have hPowSucc : 2 ^ (1 + max tT.depth tF.depth) = 2 ^ max tT.depth tF.depth + 2 ^ max tT.depth tF.depth := by
      rw [Nat.add_comm, pow_succ, mul_two]
    simp only [AdaptiveTree.depth]; omega

/-- **Kronecker-Delta (`I_n`) Worst-Case Depth Lower Bound (`depth ≥ |S| - 1`):**
Any adaptive binary decision tree identifying all elements of `S : Finset α` using only
one-vs-all Kronecker-delta queries strictly requires worst-case depth `≥ S.card - 1`. -/
theorem delta_oracle_depth_lower_bound {α : Type*} [DecidableEq α]
    (T : AdaptiveTree α α) :
    ∀ S : Finset α, (∀ c ∈ S, T.eval (deltaOracle c) = c) → S.card - 1 ≤ T.depth := by
  induction T with
  | leaf g =>
    intro S hId
    have hle : S.card ≤ 1 := by
      simpa using Finset.card_le_card (fun c hc => Finset.mem_singleton.mpr (hId c hc).symm : S ⊆ {g})
    simp only [AdaptiveTree.depth]; omega
  | branch q tT tF ihT ihF =>
    intro S hId
    set S' := S.erase q
    have hIH := ihF S' fun c hc => by
      simp only [S', Finset.mem_erase] at hc
      simpa [AdaptiveTree.eval, deltaOracle, Ne.symm hc.1] using hId c hc.2
    have hCard : S.card - 1 ≤ S'.card := by
      dsimp only [S']; by_cases hq : q ∈ S
      · rw [Finset.card_erase_of_mem hq]
      · rw [Finset.erase_eq_of_notMem hq]; omega
    simp only [AdaptiveTree.depth]; omega

/-- **Kronecker-Delta (`I_n`) Exact Total-Query Lower Bound (`∑ qc ≥ |S|(|S|+1)/2 - 1`):**
For ANY nonempty `S : Finset α` and ANY adaptive binary decision tree `T` identifying every `c ∈ S`
from Kronecker-delta queries, `S.card * (S.card + 1) ≤ 2 * (∑ c ∈ S, T.queryCount (deltaOracle c)) + 2`. -/
theorem delta_oracle_total_queries_lower_bound {α : Type*} [DecidableEq α]
    (T : AdaptiveTree α α) :
    ∀ S : Finset α, S.Nonempty → (∀ c ∈ S, T.eval (deltaOracle c) = c) →
      S.card * (S.card + 1) ≤ 2 * (∑ c ∈ S, T.queryCount (deltaOracle c)) + 2 := by
  induction T with
  | leaf g =>
    intro S _hNe hId
    have hle : S.card ≤ 1 := by
      simpa using Finset.card_le_card (fun c hc => Finset.mem_singleton.mpr (hId c hc).symm : S ⊆ {g})
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h | h <;> simp [h]
  | branch q tT tF ihT ihF =>
    intro S hNe hId
    have hSumOff : ∀ (U : Finset α), q ∉ U →
        ∑ c ∈ U, (AdaptiveTree.branch q tT tF).queryCount (deltaOracle c) =
          U.card + ∑ c ∈ U, tF.queryCount (deltaOracle c) := fun U hqU => by
      have hEq : ∀ c ∈ U, (AdaptiveTree.branch q tT tF).queryCount (deltaOracle c) =
          1 + tF.queryCount (deltaOracle c) := fun c hc => by
        have hne : q ≠ c := fun h => hqU (h ▸ hc)
        simp [AdaptiveTree.queryCount, deltaOracle, hne]
      rw [Finset.sum_congr rfl hEq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    by_cases hq : q ∈ S
    · set S' := S.erase q
      by_cases hS' : S'.Nonempty
      · have hIH := ihF S' hS' fun c hc => by
          simp only [S', Finset.mem_erase] at hc
          simpa [AdaptiveTree.eval, deltaOracle, Ne.symm hc.1] using hId c hc.2
        have hSplit : ∑ c ∈ S, (AdaptiveTree.branch q tT tF).queryCount (deltaOracle c) =
            (AdaptiveTree.branch q tT tF).queryCount (deltaOracle q) +
              ∑ c ∈ S', (AdaptiveTree.branch q tT tF).queryCount (deltaOracle c) :=
          (Finset.add_sum_erase S _ hq).symm
        have hqGe1 : 1 ≤ (AdaptiveTree.branch q tT tF).queryCount (deltaOracle q) := by simp [AdaptiveTree.queryCount]
        have hCardEq : S.card = S'.card + 1 := (Finset.card_erase_add_one hq).symm
        have hAlg : (S'.card + 1) * (S'.card + 1 + 1) = S'.card * (S'.card + 1) + 2 * (S'.card + 1) := by ring
        rw [hCardEq, hAlg, hSplit, hSumOff S' (Finset.notMem_erase q S)]; omega
      · have hCard1 : S.card = 1 := by
          have h := Finset.card_erase_add_one hq
          rw [show S.erase q = ∅ from Finset.not_nonempty_iff_eq_empty.mp hS'] at h; simpa using h.symm
        rw [hCard1]; omega
    · have hIH := ihF S hNe fun c hc => by
        have hne : q ≠ c := fun h => hq (h ▸ hc)
        simpa [AdaptiveTree.eval, deltaOracle, hne] using hId c hc
      rw [hSumOff S hq]; omega

/-- Optimal sequential elimination tree for single-stage black-box repair oracle (`depth = 4`,
`total queries = 14`). -/
def linearRepairTree : AdaptiveTree OmegaClass OmegaClass :=
  .branch .omegaI (.leaf .omegaI)
    (.branch .omegaE (.leaf .omegaE)
      (.branch .omegaInfo (.leaf .omegaInfo)
        (.branch .omegaInt (.leaf .omegaInt) (.leaf .omegaTrans))))

/-- Cumulative-prefix stage-health probes (partial observability: test whether stages `1..k` are
simultaneously healthy). Probe `1` (`evalVerdict ≠ none`) splits `{Ω_i, Ω_e}` from
`{Ω_info, Ω_int, Ω_trans}` (balanced 2-vs-3 bisection). -/
def prefixStageOracle (c : OmegaClass) (k : Fin 4) : Bool :=
  match k.1 with
  | 0 => match c with | .omegaI => false | _ => true
  | 1 => match c with | .omegaI | .omegaE => false | _ => true
  | 2 => match c with | .omegaI | .omegaE | .omegaInfo => false | _ => true
  | _ => match c with | .omegaTrans => true | _ => false

/-- Optimal balanced bisection tree using cumulative-prefix probes (`depth = 3`, `total = 12`). -/
def balancedPrefixTree : AdaptiveTree (Fin 4) OmegaClass :=
  .branch ⟨1, by decide⟩
    (.branch ⟨2, by decide⟩
      (.branch ⟨3, by decide⟩ (.leaf .omegaTrans) (.leaf .omegaInt))
      (.leaf .omegaInfo))
    (.branch ⟨0, by decide⟩ (.leaf .omegaE) (.leaf .omegaI))

/-- **Exact 5-Ω Probe-Complexity Separation Theorem:**
1. Every adaptive decision tree identifying the 5 `Ω` classes via single-stage black-box repair
   outcomes strictly requires **worst-case depth `≥ 4`** and **total queries `≥ 14`** (both tightly
   achieved by `linearRepairTree`).
2. Under cumulative-prefix stage probes (`prefixStageOracle`), `balancedPrefixTree` achieves
   **exact optimal depth `3`** (`= ⌈log₂ 5⌉`) and **total queries `12`**, strictly beating every
   single-stage black-box repair tree while matching the universal `2^d ≥ 5` floor. -/
theorem five_omega_probe_complexity_separation {X O S V A : Type*}
    [DecidableEq X] [DecidableEq O] [DecidableEq V] [DecidableEq A]
    (spec : RefSpec X O S V A) (xStar : X) (o_bad : O) (s_bad : S) (a_bad : A)
    (ha : a_bad ≠ spec.truth xStar)
    (hso : spec.refState o_bad = s_bad)
    (hva : spec.refTransmit (spec.refEval s_bad) = a_bad)
    (hSenseInj : ∀ x : X, spec.refSense x = spec.refSense xStar → x = xStar)
    (hVerdictInj : ∀ x : X,
      spec.refEval (spec.refState (spec.refSense x)) =
        spec.refEval (spec.refState (spec.refSense xStar)) → x = xStar) :
    let W := targetedOmegaWitness spec xStar o_bad s_bad a_bad
    let repairOracle : OmegaClass → OmegaClass → Bool :=
      fun c k => decide ((repairStage k spec (W c)).run xStar = spec.truth xStar)
    (∀ T : AdaptiveTree OmegaClass OmegaClass,
      (∀ c : OmegaClass, T.eval (repairOracle c) = c) →
        4 ≤ T.depth ∧ 14 ≤ ∑ c : OmegaClass, T.queryCount (repairOracle c)) ∧
    ((∀ c : OmegaClass, linearRepairTree.eval (repairOracle c) = c) ∧
      linearRepairTree.depth = 4 ∧
      (∑ c : OmegaClass, linearRepairTree.queryCount (repairOracle c)) = 14) ∧
    ((∀ c : OmegaClass, balancedPrefixTree.eval (prefixStageOracle c) = c) ∧
      balancedPrefixTree.depth = 3 ∧
      (∑ c : OmegaClass, balancedPrefixTree.queryCount (prefixStageOracle c)) = 12) ∧
    (∀ {Q : Type*} (O : OmegaClass → Q → Bool) (T : AdaptiveTree Q OmegaClass),
      (∀ c : OmegaClass, T.eval (O c) = c) → 3 ≤ T.depth) := by
  intro W repairOracle
  have hSep := targeted_black_box_io_indistinguishable spec xStar o_bad s_bad a_bad
    ha hso hva hSenseInj hVerdictInj
  have hOracleEq : ∀ c : OmegaClass, repairOracle c = deltaOracle c := fun c => funext fun k => by
    simp only [repairOracle, deltaOracle, decide_eq_decide]; exact hSep.2.2 k c
  have hCard5 : (Finset.univ : Finset OmegaClass).card = 5 := by rw [Finset.card_univ, card_omegaClass]
  refine ⟨fun T hId => ?_, ⟨fun c => by rw [hOracleEq c]; cases c <;> decide, by decide, ?_⟩,
    ⟨fun c => by cases c <;> decide, by decide, by decide⟩, fun O T hId => ?_⟩
  · have hId' : ∀ c ∈ (Finset.univ : Finset OmegaClass), T.eval (deltaOracle c) = c := fun c _ => by
      rw [← hOracleEq c]; exact hId c
    have hD := delta_oracle_depth_lower_bound T Finset.univ hId'
    have hQ := delta_oracle_total_queries_lower_bound T Finset.univ ⟨.omegaI, Finset.mem_univ _⟩ hId'
    rw [hCard5] at hD hQ
    rw [Finset.sum_congr rfl fun c _ => by rw [hOracleEq c]]; omega
  · rw [Finset.sum_congr rfl fun c _ => by rw [hOracleEq c]]; decide
  · have hB := general_binary_tree_leaves_bound O T Finset.univ fun c _ => hId c
    rw [hCard5] at hB
    by_contra hlt
    have hpow : 2 ^ T.depth ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

end PipelineAndProbeComplexity

end Relic.EndogenousLockInLoop
