import Mathlib

/-!
# RELIC 2.0 — Cross-Bridge Layer-A Dynamics Laws (`RelicOneLawBridgeModern`)

Machine-checked (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, pure
`import Mathlib` standalone module, `NO DATA` general-law extent) formalization of four
cross-bridge Layer-A dynamical laws uniting positive-cone divisive microcircuits, backward
threshold-preimage invariance tubes, sequential covert deliberation, and restorative harbor exit
across **RELIC 2.0 Books 1–5 (`v2.2`)**:

1. **Section 1 — Symbolic-`K` Rejection-Clique Saddle-Node Reset Law:**
   - `kClique_allOptionsVeto_exactReset_iff`: proves over symbolic `K ≥ 2` and the
     positive-cone quadratic divisive latch `F(D⁰, z) = (g m_s z^2) / (g_L + g (D⁰ + m_s z^2))`
     (`4 g_L < g m_s`, `D_crit⁰ := m_s / 4 - g_L / g`) that `1 .. K - 1` active options
     (`0 ≤ m ≤ K - 2` active peers per active node) retain a real positive saddle-node fixed point
     in `[1/2, 1)` with `[1/2, 1)` forward-invariant while full `K / K` exhaustion (`m = K - 1`
     active peers) forces strict contraction `F((K - 1) d_peer, z) < z` for all `z > 0` and
     finite-step post-shrinkage collapse to exact `0` **if and only if**
     `(K - 2) d_peer ≤ D_crit⁰ < (K - 1) d_peer`.
   - `kClique_canonical_straddle_and_coupled_discriminant`: certifies canonical
     `g = 11/32, g_L = 1/2, m_s = 8 ⟹ D_crit⁰ = 6/11`, verifies the straddle window at active-peer
     reference floor `z_ref = 3/10` (`d_peer = sh * z_ref^2`) for both `K = 4, sh = 3` and
     `K = 3, sh = 5`, and characterizes the fully coupled symmetric quadratic fixed-point threshold
     `m_load ≤ (g m_s / g_L) D_crit⁰ = 3`.

2. **Section 2 — Backward Threshold-Pullback Invariance Tube ↔ Zero Shunt Actionability:**
   - `thresholdPullback_invarianceTube_iff_zeroShuntActionability`: proves that for positive drive
     `E > 0`, baseline denominator `a > 0`, downstream shunt weight `d_H > 0`, soft-threshold floor
     `τ ≥ 0`, and decision threshold `θ > 0` (`ρ := θ + τ < 1`), the downstream shunt coordinate
     always exerts strictly positive causal output sensitivity (`E / a - E / (a + d_H) > 0`), yet
     zero bounded intervention `z_H ∈ [0, 1]` can bring output below threshold (`0%` actionability)
     **if and only if** the backward threshold preimage inside `[0, 1]` equals the entire unit
     interval `[0, 1]` (`tightness = 0`), **if and only if** `d_H ≤ E / ρ - a` (equivalently
     `d_H ≤ E (1 - ρ) / ρ - a_leak` under positive-cone self-denominator `a = a_leak + E`).

3. **Section 3 — Depth-`L` Nested-Trap Macro-Punishment Veto vs. Monotone Step-Progress Relief:**
   - `depthL_nestedTrap_macroPunishment_veto_vs_monotoneStepRelief`: over chained trap depths
     `{0, 1, ..., L}` (`0` = escaped free space, `exit : d ↦ d - 1`) with critic retention
     `α ≥ 0` and veto threshold `θ_veto ∈ (0, ℓ₀]`, proves that macro-state-only punishment
     (`d_next > 0 ⟹ ℓ₀`) drives action-contingent `exit` dread across `θ_veto` after the very first
     step `L → L - 1 ≥ 1` for every `L ≥ 2` (permanently halting escape at `L - 1 ≥ 1`), whereas
     monotone step-progress relief (`Δd < 0 ⟹ 0`, while still punishing non-progressing trap moves
     `d_next ≥ d` with `ℓ₀ > 0`) keeps `exit` dread identically `0` and reaches `0` in `L` steps
     for every `L : ℕ`.

4. **Section 4 — Self-Shuttered Restorative Harbor Lock-In vs. Internal Dawn-Arousal Exit Shunt:**
   - `selfShutteredHarbor_permanentLock_iff_missingInternalExitShunt`: for a supercritical
     restorative shelter latch (`4 g_L < g m_s`) whose active state `[1/2, 1)` shutters external
     sensory wake-shunts (`z ≥ 1/2 ⟹ shutterExt z u_ext = 0`), proves permanent `[1/2, 1)` harbor
     lock-in across all `t : ℕ` under arbitrary non-negative replenishment `u_energy t ≥ 0`
     **if and only if** unshuttered internal shunt `D_int⁰ ≤ m_s / 4 - g_L / g`, whereas an
     internal Dawn-Arousal shunt `D_int⁰ > m_s / 4 - g_L / g` is both necessary and sufficient for
     strict pre-shrinkage contraction on `(0, ∞)` and forces finite-step post-shrinkage collapse to
     exact `0` for every `τ > 0` and arbitrary external input `u_ext : ℕ → ℝ`.
-/

namespace Relic.RelicOneLawBridgeModern

set_option autoImplicit false

/-! ## Shared Positive-Cone Divisive Primitives & Finite-Step Contraction Helpers -/

section DivisivePrimitives

/-- Quiet-rest soft-threshold shrinkage operator on `ℝ`: shifts magnitudes exceeding `tau` toward
zero by `tau` and maps `[-tau, tau]` to exact `0`. -/
noncomputable def shrinkThreshold (tau y : ℝ) : ℝ :=
  if tau < y then y - tau else if y < -tau then y + tau else 0

/-- Pre-shrinkage positive-cone quadratic divisive self-latch map
`F(d₀, z) = (g * m_s * z^2) / (g_L + g * (d₀ + m_s * z^2))`. -/
noncomputable def quadDivisiveTarget (g gL ms d0 z : ℝ) : ℝ :=
  (g * ms * z ^ 2) / (gL + g * (d0 + ms * z ^ 2))

/-- Post-shrinkage positive-cone quadratic divisive self-latch step
`shrinkThreshold tau (quadDivisiveTarget g gL ms d0 z)`. -/
noncomputable def quadDivisiveStep (g gL tau ms d0 z : ℝ) : ℝ :=
  shrinkThreshold tau (quadDivisiveTarget g gL ms d0 z)

/-- Universal saddle-node critical pure-denominator shunt discriminant `D_crit⁰ = m_s / 4 - g_L / g`. -/
noncomputable def saddleNodeCritShunt (g gL ms : ℝ) : ℝ :=
  ms / 4 - gL / g

lemma shrinkThreshold_nonneg {tau y : ℝ} (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    0 ≤ shrinkThreshold tau y := by
  unfold shrinkThreshold
  split_ifs with h1 h2
  · linarith
  · linarith
  · exact le_rfl

lemma le_shrinkThreshold_iff {tau theta y : ℝ} (htau : 0 ≤ tau) (htheta : 0 < theta) :
    theta ≤ shrinkThreshold tau y ↔ theta + tau ≤ y := by
  unfold shrinkThreshold
  split_ifs with h1 h2
  · constructor <;> intro h <;> linarith
  · constructor <;> (intro h; exfalso; linarith)
  · constructor <;> (intro h; exfalso; linarith)

lemma shrinkThreshold_lt_iff {tau theta y : ℝ} (htau : 0 ≤ tau) (htheta : 0 < theta) :
    shrinkThreshold tau y < theta ↔ y < theta + tau := by
  rw [← not_le, le_shrinkThreshold_iff htau htheta, not_le]

lemma shrinkThreshold_le_max_sub {tau y z : ℝ} (htau : 0 < tau) (hy0 : 0 ≤ y) (hyz : y ≤ z) :
    shrinkThreshold tau y ≤ max 0 (z - tau) := by
  unfold shrinkThreshold
  split_ifs with h1 h2
  · exact le_trans (by linarith) (le_max_right 0 (z - tau))
  · exfalso; linarith
  · exact le_max_left 0 (z - tau)

lemma seq_eq_zero_after_floor {tau : ℝ} (htau : 0 < tau) (x : ℕ → ℝ)
    (hx_nn : ∀ t : ℕ, 0 ≤ x t)
    (hx_step : ∀ t : ℕ, x (t + 1) ≤ max 0 (x t - tau)) :
    ∀ t ≥ Nat.floor (x 0 / tau) + 1, x t = 0 := by
  have hbound : ∀ t : ℕ, x t ≤ max 0 (x 0 - (t : ℝ) * tau) := by
    intro t
    induction t with
    | zero =>
      simp [max_eq_right (hx_nn 0)]
    | succ k ih =>
      refine le_trans (hx_step k) (max_le (le_max_left _ _) ?_)
      rcases le_max_iff.mp ih with h0 | hlin
      · exact le_trans (by linarith) (le_max_left 0 (x 0 - ((k + 1 : ℕ) : ℝ) * tau))
      · refine le_trans ?_ (le_max_right 0 (x 0 - ((k + 1 : ℕ) : ℝ) * tau))
        push_cast
        linarith
  intro t ht
  have hT_gt : x 0 / tau < ((Nat.floor (x 0 / tau) + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have ht_ge : ((Nat.floor (x 0 / tau) + 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have hlt : x 0 < (t : ℝ) * tau := (div_lt_iff₀ htau).mp (lt_of_lt_of_le hT_gt ht_ge)
  have hmax0 : max 0 (x 0 - (t : ℝ) * tau) = 0 := max_eq_left (by linarith)
  have hle0 : x t ≤ 0 := by
    have hb := hbound t
    rwa [hmax0] at hb
  linarith [hx_nn t]

lemma quadDivisiveTarget_denom_pos {g gL ms d0 : ℝ}
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms) (hd0 : 0 ≤ d0) (z : ℝ) :
    0 < gL + g * (d0 + ms * z ^ 2) := by
  have hsq : 0 ≤ z ^ 2 := sq_nonneg z
  have hmsz : 0 ≤ ms * z ^ 2 := mul_nonneg hms.le hsq
  have hgd : 0 ≤ g * (d0 + ms * z ^ 2) := mul_nonneg hg.le (add_nonneg hd0 hmsz)
  linarith

lemma quadDivisiveTarget_nonneg {g gL ms d0 : ℝ}
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms) (hd0 : 0 ≤ d0) (z : ℝ) :
    0 ≤ quadDivisiveTarget g gL ms d0 z := by
  unfold quadDivisiveTarget
  exact div_nonneg (mul_nonneg (mul_pos hg hms).le (sq_nonneg z))
    (quadDivisiveTarget_denom_pos hg hgL hms hd0 z).le

lemma quadDivisiveTarget_gap_identity {g gL ms d0 z : ℝ} (hg : 0 < g) :
    z * (gL + g * (d0 + ms * z ^ 2)) - g * ms * z ^ 2 =
      z * (g * ms * (z - 1 / 2) ^ 2 + g * (d0 - saddleNodeCritShunt g gL ms)) := by
  unfold saddleNodeCritShunt
  have hg_div : g * (gL / g) = gL := mul_div_cancel₀ gL hg.ne'
  calc
    z * (gL + g * (d0 + ms * z ^ 2)) - g * ms * z ^ 2
        = z * (g * ms * (z - 1 / 2) ^ 2 + (g * d0 - g * (ms / 4) + gL)) := by ring
    _ = z * (g * ms * (z - 1 / 2) ^ 2 + (g * d0 - g * (ms / 4) + g * (gL / g))) := by rw [hg_div]
    _ = z * (g * ms * (z - 1 / 2) ^ 2 + g * (d0 - (ms / 4 - gL / g))) := by ring

lemma quadDivisiveTarget_fixedPoint_and_invariance_of_le_crit
    {g gL ms d0 : ℝ} (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms) (hd0 : 0 ≤ d0)
    (hle : d0 ≤ saddleNodeCritShunt g gL ms) :
    (∃ zStar ∈ Set.Ico (1 / 2 : ℝ) 1, quadDivisiveTarget g gL ms d0 zStar = zStar) ∧
    (∀ z ∈ Set.Ico (1 / 2 : ℝ) 1, quadDivisiveTarget g gL ms d0 z ∈ Set.Ico (1 / 2 : ℝ) 1) := by
  have hgm : 0 < g * ms := mul_pos hg hms
  have hg_div : g * (gL / g) = gL := mul_div_cancel₀ gL hg.ne'
  have h4le : 4 * (gL + g * d0) ≤ g * ms := by
    unfold saddleNodeCritShunt at hle
    have hmul := mul_le_mul_of_nonneg_left hle hg.le
    linarith
  refine ⟨?_, ?_⟩
  · let rad : ℝ := 1 - 4 * (gL + g * d0) / (g * ms)
    have hrad_nn : 0 ≤ rad := by
      dsimp only [rad]
      have hdiv_le : 4 * (gL + g * d0) / (g * ms) ≤ 1 := (div_le_one hgm).mpr h4le
      linarith
    have hrad_lt1 : rad < 1 := by
      dsimp only [rad]
      have hc_pos : 0 < 4 * (gL + g * d0) := by nlinarith
      have hdiv_pos : 0 < 4 * (gL + g * d0) / (g * ms) := div_pos hc_pos hgm
      linarith
    let disc : ℝ := Real.sqrt rad
    have hdisc_nn : 0 ≤ disc := Real.sqrt_nonneg rad
    have hdisc_sq : disc ^ 2 = rad := Real.sq_sqrt hrad_nn
    have hdisc_lt1 : disc < 1 := by nlinarith
    let zStar : ℝ := (1 + disc) / 2
    refine ⟨zStar, ⟨by dsimp only [zStar]; linarith, by dsimp only [zStar]; linarith⟩, ?_⟩
    unfold quadDivisiveTarget
    have hden := quadDivisiveTarget_denom_pos hg hgL hms hd0 zStar
    rw [div_eq_iff hden.ne']
    have hsq_z : zStar ^ 2 - zStar = (disc ^ 2 - 1) / 4 := by
      dsimp only [zStar]
      ring
    have hrad_eq : disc ^ 2 - 1 = -(4 * (gL + g * d0) / (g * ms)) := by
      rw [hdisc_sq]
      dsimp only [rad]
      ring
    have hprod : g * ms * (zStar ^ 2 - zStar) = -(gL + g * d0) := by
      rw [hsq_z, hrad_eq]
      field_simp [hgm.ne']
    have hmul_z := congrArg (fun t => zStar * t) hprod
    linarith
  · rintro z ⟨hz_lo, _hz_hi⟩
    unfold quadDivisiveTarget
    have hden := quadDivisiveTarget_denom_pos hg hgL hms hd0 z
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hden]
      have hsq : (1 : ℝ) / 4 ≤ z ^ 2 := by nlinarith
      have hgms : g * ms / 4 ≤ g * ms * z ^ 2 := by nlinarith
      linarith
    · rw [div_lt_one hden]
      have hgd0 : 0 ≤ g * d0 := mul_nonneg hg.le hd0
      linarith

lemma quadDivisiveTarget_lt_self_of_crit_lt
    {g gL ms d0 z : ℝ} (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms) (hd0 : 0 ≤ d0)
    (hgt : saddleNodeCritShunt g gL ms < d0) (hz : 0 < z) :
    quadDivisiveTarget g gL ms d0 z < z := by
  unfold quadDivisiveTarget
  have hden := quadDivisiveTarget_denom_pos hg hgL hms hd0 z
  rw [div_lt_iff₀ hden]
  have hgap := quadDivisiveTarget_gap_identity (g := g) (gL := gL) (ms := ms) (d0 := d0) (z := z) hg
  have h1 : 0 ≤ g * ms * (z - 1 / 2) ^ 2 := mul_nonneg (mul_pos hg hms).le (sq_nonneg _)
  have h2 : 0 < g * (d0 - saddleNodeCritShunt g gL ms) := mul_pos hg (sub_pos.mpr hgt)
  have hpos : 0 < z * (g * ms * (z - 1 / 2) ^ 2 + g * (d0 - saddleNodeCritShunt g gL ms)) :=
    mul_pos hz (by linarith)
  linarith

end DivisivePrimitives

/-! ## Section 1: Symbolic-`K` Rejection-Clique Saddle-Node Reset Law -/

section KCliqueResetLaw

/-- **Symbolic-`K` All-Options Veto Rejection-Clique Reset Law (Book 1 Ch 6 / Book 3 Ch 1 & Ch 4):**
For any repertoire size `K ≥ 2`, supercritical positive-cone quadratic latch parameters
`g, g_L, m_s > 0` (`4 g_L < g m_s`), soft-threshold floor `tau > 0`, and homogeneous per-peer
denominator shunt load `dPeer > 0`, let `dCrit := saddleNodeCritShunt g gL ms = m_s / 4 - g_L / g`.
Then the following two conditions are equivalent (`↔`):
1. **(`1 .. K - 1` Retention + `K / K` Automatic Reset):**
   - For every active-peer count `m ≤ K - 2` (`1 .. K - 1` simultaneously active rejection nodes),
     `quadDivisiveTarget g gL ms (m * dPeer)` possesses a real positive saddle-node fixed point in
     `[1/2, 1)` and maps `[1/2, 1)` into itself;
   - At full `K / K` exhaustion (`m = K - 1` active peers acting on every node),
     `quadDivisiveTarget g gL ms ((K - 1) * dPeer) z < z` strictly for every `z > 0`, and iterating
     `quadDivisiveStep g gL tau ms ((K - 1) * dPeer)` from any `z0 ∈ [0, 1)` reaches exact `0` in
     finite steps `T : ℕ` (and remains `0` for all `t ≥ T`).
2. **(Exact Saddle-Node Discriminant Straddle Window):**
   `((K - 2 : ℕ) : ℝ) * dPeer ≤ dCrit ∧ dCrit < ((K - 1 : ℕ) : ℝ) * dPeer`. -/
theorem kClique_allOptionsVeto_exactReset_iff
    (K : ℕ) (hK : 2 ≤ K) (g gL tau ms dPeer : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau) (hms : 0 < ms) (hd : 0 < dPeer)
    (hsuper : 4 * gL < g * ms) :
    let dCrit : ℝ := saddleNodeCritShunt g gL ms
    ((∀ m : ℕ, m ≤ K - 2 →
        (∃ zStar ∈ Set.Ico (1 / 2 : ℝ) 1,
          quadDivisiveTarget g gL ms ((m : ℝ) * dPeer) zStar = zStar) ∧
        (∀ z ∈ Set.Ico (1 / 2 : ℝ) 1,
          quadDivisiveTarget g gL ms ((m : ℝ) * dPeer) z ∈ Set.Ico (1 / 2 : ℝ) 1)) ∧
      (∀ z : ℝ, 0 < z →
        quadDivisiveTarget g gL ms (((K - 1 : ℕ) : ℝ) * dPeer) z < z) ∧
      (∀ z0 ∈ Set.Ico (0 : ℝ) 1,
        ∃ T : ℕ, ∀ t ≥ T,
          (quadDivisiveStep g gL tau ms (((K - 1 : ℕ) : ℝ) * dPeer))^[t] z0 = 0)) ↔
    (((K - 2 : ℕ) : ℝ) * dPeer ≤ dCrit ∧ dCrit < ((K - 1 : ℕ) : ℝ) * dPeer) := by
  let _ := hK
  let _ := hsuper
  intro dCrit
  constructor
  · rintro ⟨hret, hlt_full, _hfin⟩
    refine ⟨?_, ?_⟩
    · rcases (hret (K - 2) le_rfl).1 with ⟨zStar, ⟨hz_lo, _hz_hi⟩, hfp⟩
      have hz_pos : 0 < zStar := by linarith
      have hd_sub : 0 ≤ ((K - 2 : ℕ) : ℝ) * dPeer := mul_nonneg (Nat.cast_nonneg _) hd.le
      have hden := quadDivisiveTarget_denom_pos hg hgL hms hd_sub zStar
      unfold quadDivisiveTarget at hfp
      have hmul : g * ms * zStar ^ 2 =
          zStar * (gL + g * (((K - 2 : ℕ) : ℝ) * dPeer + ms * zStar ^ 2)) :=
        (div_eq_iff hden.ne').mp hfp
      have hgap := quadDivisiveTarget_gap_identity
        (g := g) (gL := gL) (ms := ms) (d0 := ((K - 2 : ℕ) : ℝ) * dPeer) (z := zStar) hg
      have hzero : zStar * (g * ms * (zStar - 1 / 2) ^ 2 +
          g * (((K - 2 : ℕ) : ℝ) * dPeer - dCrit)) = 0 := by
        dsimp only [dCrit]
        linarith
      rcases mul_eq_zero.mp hzero with hz0 | hinner
      · exfalso; linarith
      · have hsq_nn : 0 ≤ g * ms * (zStar - 1 / 2) ^ 2 :=
          mul_nonneg (mul_pos hg hms).le (sq_nonneg _)
        have hg_nonpos : g * (((K - 2 : ℕ) : ℝ) * dPeer - dCrit) ≤ 0 := by linarith
        by_contra hnot
        have hpos : 0 < g * (((K - 2 : ℕ) : ℝ) * dPeer - dCrit) :=
          mul_pos hg (sub_pos.mpr (lt_of_not_ge hnot))
        linarith
    · have hhalf := hlt_full (1 / 2) (by norm_num)
      have hd_full : 0 ≤ ((K - 1 : ℕ) : ℝ) * dPeer := mul_nonneg (Nat.cast_nonneg _) hd.le
      have hden := quadDivisiveTarget_denom_pos hg hgL hms hd_full (1 / 2)
      unfold quadDivisiveTarget at hhalf
      have hmul : g * ms * (1 / 2 : ℝ) ^ 2 <
          (1 / 2 : ℝ) * (gL + g * (((K - 1 : ℕ) : ℝ) * dPeer + ms * (1 / 2 : ℝ) ^ 2)) :=
        (div_lt_iff₀ hden).mp hhalf
      have hgap := quadDivisiveTarget_gap_identity
        (g := g) (gL := gL) (ms := ms) (d0 := ((K - 1 : ℕ) : ℝ) * dPeer) (z := (1 / 2 : ℝ)) hg
      have hpos : 0 < (1 / 2 : ℝ) * (g * ms * ((1 / 2 : ℝ) - 1 / 2) ^ 2 +
          g * (((K - 1 : ℕ) : ℝ) * dPeer - dCrit)) := by
        dsimp only [dCrit]
        linarith
      have hg_pos : 0 < g * (((K - 1 : ℕ) : ℝ) * dPeer - dCrit) := by nlinarith
      by_contra hnot
      have hnonpos : g * (((K - 1 : ℕ) : ℝ) * dPeer - dCrit) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr (le_of_not_gt hnot))
      linarith
  · rintro ⟨hlo, hhi⟩
    have hd_full : 0 ≤ ((K - 1 : ℕ) : ℝ) * dPeer := mul_nonneg (Nat.cast_nonneg _) hd.le
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      have hm_cast : (m : ℝ) ≤ ((K - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hm
      have hd_m : 0 ≤ (m : ℝ) * dPeer := mul_nonneg (Nat.cast_nonneg _) hd.le
      have hle_m : (m : ℝ) * dPeer ≤ dCrit :=
        le_trans (mul_le_mul_of_nonneg_right hm_cast hd.le) hlo
      exact quadDivisiveTarget_fixedPoint_and_invariance_of_le_crit hg hgL hms hd_m hle_m
    · intro z hz
      exact quadDivisiveTarget_lt_self_of_crit_lt hg hgL hms hd_full hhi hz
    · rintro z0 ⟨hz0_nn, _hz0_lt1⟩
      let f : ℝ → ℝ := quadDivisiveStep g gL tau ms (((K - 1 : ℕ) : ℝ) * dPeer)
      have hf_nn : ∀ z : ℝ, 0 ≤ f z := fun z =>
        shrinkThreshold_nonneg htau.le (quadDivisiveTarget_nonneg hg hgL hms hd_full z)
      have hf_step : ∀ z : ℝ, 0 ≤ z → f z ≤ max 0 (z - tau) := by
        intro z hz
        have htarget_le : quadDivisiveTarget g gL ms (((K - 1 : ℕ) : ℝ) * dPeer) z ≤ z := by
          rcases eq_or_lt_of_le hz with rfl | hz_pos
          · simp [quadDivisiveTarget]
          · exact (quadDivisiveTarget_lt_self_of_crit_lt hg hgL hms hd_full hhi hz_pos).le
        exact shrinkThreshold_le_max_sub htau
          (quadDivisiveTarget_nonneg hg hgL hms hd_full z) htarget_le
      let x : ℕ → ℝ := fun t => f^[t] z0
      have hx_nn : ∀ t : ℕ, 0 ≤ x t := by
        intro t
        induction t with
        | zero => exact hz0_nn
        | succ k _ih =>
          dsimp only [x]
          rw [Function.iterate_succ_apply']
          exact hf_nn _
      have hx_step : ∀ t : ℕ, x (t + 1) ≤ max 0 (x t - tau) := by
        intro t
        dsimp only [x]
        rw [Function.iterate_succ_apply']
        exact hf_step (f^[t] z0) (hx_nn t)
      exact ⟨Nat.floor (z0 / tau) + 1, seq_eq_zero_after_floor htau x hx_nn hx_step⟩

/-- **Canonical `6/11` Saddle-Node Straddle (`K = 4, sh = 3` & `K = 3, sh = 5`) and Coupled
Symmetric Quadratic Discriminant:**
At canonical One-Law constants `(g, g_L, m_s) = (11/32, 1/2, 8)`:
1. `saddleNodeCritShunt (11/32) (1/2) 8 = 6/11`;
2. Evaluated at active-peer floor `zRef = 3/10`, quadratic peer load `sh * zRef^2` straddles
   `6/11` between `K - 2` and `K - 1` active peers for both `K = 4, sh = 3` (`27/50 ≤ 6/11 < 81/100`)
   and `K = 3, sh = 5` (`9/20 ≤ 6/11 < 9/10`);
3. For the fully coupled symmetric quadratic clique `(g * m_s * z^2) / (g_L + g * (m_s + mLoad) * z^2) = z`
   (`mLoad ≥ 0`), a positive symmetric fixed point `zStar > 0` exists if and only if
   `mLoad ≤ (g * m_s / g_L) * dCrit = 3`. -/
theorem kClique_canonical_straddle_and_coupled_discriminant
    (g gL ms : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (hms : ms = 8) :
    let dCrit : ℝ := saddleNodeCritShunt g gL ms
    let zRef : ℝ := 3 / 10
    dCrit = 6 / 11 ∧
    (((4 - 2 : ℕ) : ℝ) * (3 * zRef ^ 2) ≤ dCrit ∧ dCrit < ((4 - 1 : ℕ) : ℝ) * (3 * zRef ^ 2)) ∧
    (((3 - 2 : ℕ) : ℝ) * (5 * zRef ^ 2) ≤ dCrit ∧ dCrit < ((3 - 1 : ℕ) : ℝ) * (5 * zRef ^ 2)) ∧
    (∀ mLoad : ℝ, 0 ≤ mLoad →
      ((∃ zStar : ℝ, 0 < zStar ∧
          (g * ms * zStar ^ 2) / (gL + g * (ms + mLoad) * zStar ^ 2) = zStar) ↔
        mLoad ≤ (g * ms / gL) * dCrit)) ∧
    (g * ms / gL) * dCrit = 3 := by
  subst hg hgL hms
  dsimp only [saddleNodeCritShunt]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  intro mLoad hmLoad
  have hcap : ((11 : ℝ) / 32 * 8 / (1 / 2)) * (8 / 4 - (1 / 2) / (11 / 32)) = 3 := by norm_num
  rw [hcap]
  have h8m : 0 < 8 + mLoad := by linarith
  constructor
  · rintro ⟨zStar, hz, hfp⟩
    have hden : 0 < (1 : ℝ) / 2 + 11 / 32 * (8 + mLoad) * zStar ^ 2 := by
      have hsq : 0 ≤ zStar ^ 2 := sq_nonneg zStar
      nlinarith
    have hmul : (11 : ℝ) / 32 * 8 * zStar ^ 2 =
        zStar * (1 / 2 + 11 / 32 * (8 + mLoad) * zStar ^ 2) := (div_eq_iff hden.ne').mp hfp
    have hpoly : 11 * (8 + mLoad) * zStar ^ 2 - 88 * zStar + 16 = 0 := by
      have h32 := congrArg (fun t => (32 : ℝ) * t) hmul
      have hsimp : (32 : ℝ) * (11 / 32 * 8 * zStar ^ 2) = 88 * zStar ^ 2 := by ring
      have hsimp2 : (32 : ℝ) * (zStar * (1 / 2 + 11 / 32 * (8 + mLoad) * zStar ^ 2)) =
          16 * zStar + 11 * (8 + mLoad) * zStar ^ 3 := by ring
      rw [hsimp, hsimp2] at h32
      have hfac : zStar * (11 * (8 + mLoad) * zStar ^ 2 - 88 * zStar + 16) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hz0 | hq
      · exfalso; linarith
      · exact hq
    have hcomp : (8 + mLoad) * (11 * (8 + mLoad) * zStar ^ 2 - 88 * zStar + 16) =
        11 * ((8 + mLoad) * zStar - 4) ^ 2 + 16 * (mLoad - 3) := by ring
    rw [hpoly, mul_zero] at hcomp
    have hsq_nn : 0 ≤ 11 * ((8 + mLoad) * zStar - 4) ^ 2 := by positivity
    linarith
  · intro hm_le
    let rad : ℝ := 16 * (3 - mLoad) / 11
    have hrad_nn : 0 ≤ rad := by
      dsimp only [rad]
      linarith
    let r : ℝ := Real.sqrt rad
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg rad
    have hr_sq : r ^ 2 = rad := Real.sq_sqrt hrad_nn
    let zStar : ℝ := (4 + r) / (8 + mLoad)
    have hz_pos : 0 < zStar := div_pos (by linarith) h8m
    refine ⟨zStar, hz_pos, ?_⟩
    have hden : 0 < (1 : ℝ) / 2 + 11 / 32 * (8 + mLoad) * zStar ^ 2 := by
      have hsq : 0 ≤ zStar ^ 2 := sq_nonneg zStar
      nlinarith
    rw [div_eq_iff hden.ne']
    have hmul_8m : (8 + mLoad) * zStar = 4 + r := mul_div_cancel₀ (4 + r) h8m.ne'
    have hcomp : (8 + mLoad) * (11 * (8 + mLoad) * zStar ^ 2 - 88 * zStar + 16) =
        11 * ((8 + mLoad) * zStar - 4) ^ 2 + 16 * (mLoad - 3) := by ring
    have hrhs_zero : 11 * ((8 + mLoad) * zStar - 4) ^ 2 + 16 * (mLoad - 3) = 0 := by
      rw [hmul_8m]
      have hsub : (4 + r - 4) ^ 2 = r ^ 2 := by ring
      rw [hsub, hr_sq]
      dsimp only [rad]
      ring
    rw [hrhs_zero] at hcomp
    have hpoly : 11 * (8 + mLoad) * zStar ^ 2 - 88 * zStar + 16 = 0 := by
      rcases mul_eq_zero.mp hcomp with hbad | hq
      · exfalso; linarith
      · exact hq
    have hmul_z := congrArg (fun t => -(zStar / 32) * t) hpoly
    linarith

end KCliqueResetLaw

/-! ## Section 2: Backward Threshold-Pullback Invariance Tube ↔ Zero Shunt Actionability -/

section ThresholdPullbackVsActionability

/-- **Backward Threshold-Pullback `[0, 1]` Invariance Tube ↔ Zero Shunt Actionability
(Book 1 Ch 7 / Book 2 Ch 3 / Book 3 Ch 1 & Ch 4 / Book 4 Ch 3):**
For positive excitatory numerator drive `E > 0`, baseline denominator `a > 0`, downstream pure-shunt
weight `dH > 0`, soft-threshold floor `tau ≥ 0`, and decision threshold `theta > 0` with
`rho := theta + tau < 1`:
1. **Strictly Positive Causal Transmission (`Δy > 0`):** Varying `zH` from `0` to `1` strictly
   attenuates the divisive ratio (`0 < E / a - E / (a + dH)`), confirming nonzero causal wiring;
2. **Post-Shrinkage Zero Actionability ↔ Full `[0, 1]` Backward Invariance Tube:** No bounded
   shunt intervention `zH ∈ [0, 1]` can bring `shrinkThreshold tau (E / (a + dH * zH))` below
   `theta` if and only if the backward threshold preimage inside `[0, 1]` equals all of `[0, 1]`
   (`tightness = 0`);
3. **Closed-Form Sub-Leverage Equivalence:** The backward threshold preimage equals `[0, 1]` if and
   only if `dH ≤ E / rho - a`;
4. **Raw-Ratio Pullback Equivalence & Positive-Cone Self-Denominator Form:** The raw ratio
   `E / (a + dH * zH)` likewise obeys `(¬ ∃ zH ∈ [0, 1], E / (a + dH * zH) < rho) ↔
   {zH ∈ [0, 1] | rho ≤ E / (a + dH * zH)} = [0, 1]`, and when `a = aLeak + E` (where positive-cone
   drive `E` also contributes `E` to the denominator), `E / rho - a = E * (1 - rho) / rho - aLeak`. -/
theorem thresholdPullback_invarianceTube_iff_zeroShuntActionability
    (E a dH tau theta : ℝ)
    (hE : 0 < E) (ha : 0 < a) (hdH : 0 < dH) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (hrho1 : theta + tau < 1) :
    let rho : ℝ := theta + tau
    let resp : ℝ → ℝ := fun zH => E / (a + dH * zH)
    let stepOut : ℝ → ℝ := fun zH => shrinkThreshold tau (resp zH)
    (0 < resp 0 - resp 1) ∧
    ((¬ ∃ zH ∈ Set.Icc (0 : ℝ) 1, stepOut zH < theta) ↔
      {zH ∈ Set.Icc (0 : ℝ) 1 | theta ≤ stepOut zH} = Set.Icc (0 : ℝ) 1) ∧
    (({zH ∈ Set.Icc (0 : ℝ) 1 | theta ≤ stepOut zH} = Set.Icc (0 : ℝ) 1) ↔
      dH ≤ E / rho - a) ∧
    ((¬ ∃ zH ∈ Set.Icc (0 : ℝ) 1, resp zH < rho) ↔
      {zH ∈ Set.Icc (0 : ℝ) 1 | rho ≤ resp zH} = Set.Icc (0 : ℝ) 1) ∧
    (∀ aLeak : ℝ, a = aLeak + E → E / rho - a = E * (1 - rho) / rho - aLeak) := by
  let _ := hrho1
  intro rho resp stepOut
  have hrho_pos : 0 < rho := by dsimp only [rho]; linarith
  have hadH : 0 < a + dH := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [resp]
    rw [mul_zero, add_zero, mul_one, sub_pos]
    exact div_lt_div_of_pos_left hE ha (by linarith)
  · constructor
    · intro hno
      ext zH
      simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
      intro hzH
      by_contra hnot
      exact hno ⟨zH, hzH, lt_of_not_ge hnot⟩
    · intro heq ⟨zH, hzH, hlt⟩
      have hmem : zH ∈ {z ∈ Set.Icc (0 : ℝ) 1 | theta ≤ stepOut z} := by
        rw [heq]
        exact hzH
      exact not_le_of_gt hlt hmem.2
  · constructor
    · intro heq
      have h1_mem : (1 : ℝ) ∈ {zH ∈ Set.Icc (0 : ℝ) 1 | theta ≤ stepOut zH} := by
        rw [heq]
        exact ⟨zero_le_one, le_rfl⟩
      have hle : rho ≤ resp 1 := (le_shrinkThreshold_iff htau htheta).mp h1_mem.2
      dsimp only [resp] at hle
      rw [mul_one] at hle
      have hmul : rho * (a + dH) ≤ E := (le_div_iff₀ hadH).mp hle
      have hdiv : a + dH ≤ E / rho := (le_div_iff₀' hrho_pos).mpr hmul
      linarith
    · intro hd_le
      ext zH
      simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
      rintro ⟨hz0, hz1⟩
      rw [le_shrinkThreshold_iff htau htheta]
      dsimp only [resp]
      have hden : 0 < a + dH * zH := by nlinarith
      rw [le_div_iff₀ hden]
      have hden_le : a + dH * zH ≤ a + dH := by nlinarith
      have had_le : a + dH ≤ E / rho := by linarith
      have hmul_max : rho * (a + dH) ≤ E := (le_div_iff₀' hrho_pos).mp had_le
      have hmul_z : rho * (a + dH * zH) ≤ rho * (a + dH) :=
        mul_le_mul_of_nonneg_left hden_le hrho_pos.le
      exact le_trans hmul_z hmul_max
  · constructor
    · intro hno
      ext zH
      simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
      intro hzH
      by_contra hnot
      exact hno ⟨zH, hzH, lt_of_not_ge hnot⟩
    · intro heq ⟨zH, hzH, hlt⟩
      have hmem : zH ∈ {z ∈ Set.Icc (0 : ℝ) 1 | rho ≤ resp z} := by
        rw [heq]
        exact hzH
      exact not_le_of_gt hlt hmem.2
  · intro aLeak ha_eq
    rw [ha_eq]
    field_simp [hrho_pos.ne']
    ring

end ThresholdPullbackVsActionability

/-! ## Section 3: Depth-`L` Nested-Trap Macro-Punishment Veto vs. Monotone Step-Progress Relief -/

section NestedTrapEscapeLaw

/-- Macro-state-only trap punishment: charges `l0 > 0` whenever destination depth `dNext ≥ 1`
remains inside the trap, ignoring whether `dNext < dPrev` moved closer to free space `0`. -/
def macroTrapLoss (l0 : ℝ) (_dPrev dNext : ℕ) : ℝ :=
  if 0 < dNext then l0 else 0

/-- Monotone step-progress relief loss: charges `l0 > 0` on non-progressing trap transitions
(`0 < dNext` and `¬ (dNext < dPrev)`), while granting `0` loss on strictly progress-making exit
steps (`dNext < dPrev`). -/
def stepProgressReliefLoss (l0 : ℝ) (dPrev dNext : ℕ) : ℝ :=
  if 0 < dNext ∧ ¬ (dNext < dPrev) then l0 else 0

/-- Closed-loop action-contingent dread-vetoed escape step on `(depth, exitDread) : ℕ × ℝ`:
while inside the trap (`0 < depth`) and unvetoed (`exitDread < thetaVeto`), `exit` decrements
`depth ↦ depth - 1` and updates `exitDread ↦ alpha * exitDread + loss depth (depth - 1)`;
once escaped (`depth = 0`) or vetoed (`thetaVeto ≤ exitDread`), `exit` halts. -/
noncomputable def vetoedExitStep (thetaVeto alpha : ℝ) (loss : ℕ → ℕ → ℝ) (st : ℕ × ℝ) : ℕ × ℝ :=
  if 0 < st.1 ∧ st.2 < thetaVeto then
    (st.1 - 1, alpha * st.2 + loss st.1 (st.1 - 1))
  else
    st

/-- **Depth-`L` Nested-Trap Macro-Punishment Escape Veto vs. Monotone Step-Progress Relief
(Book 2 Ch 1 & Ch 4 / Book 3 Ch 4):**
For trap punishment `l0 > 0`, covert-veto threshold `thetaVeto ∈ (0, l0]`, and arbitrary critic
retention `alpha ≥ 0`:
1. **Macro-Punishment Nested-Trap Veto (`∀ L ≥ 2`):** Starting from `(L, 0)` at any nested depth
   `L ≥ 2`, the first `exit` step `L → L - 1 ≥ 1` incurs `l0 ≥ thetaVeto`, latching covert veto on
   `exit` and permanently halting the trajectory inside the trap at depth `L - 1 ≥ 1` for ALL
   `t ≥ 1`;
2. **Non-Vacuous Trap Punishment Under Relief:** `stepProgressReliefLoss l0` still charges full
   punishment `l0 > 0` on every lingering or deeper trap transition (`0 < dNext` and `d ≤ dNext`);
3. **Universal `L`-Step Escape Under Monotone Step-Progress Relief (`∀ L : ℕ`):** Starting from
   `(L, 0)`, `(vetoedExitStep thetaVeto alpha (stepProgressReliefLoss l0))^[t] (L, 0) = (L - t, 0)`
   for all `t ≤ L`, maintaining exact `0` exit dread throughout and reaching escaped free space
   `(0, 0)` at `t = L` (and remaining at `(0, 0)` for all `t ≥ L`). -/
theorem depthL_nestedTrap_macroPunishment_veto_vs_monotoneStepRelief
    (l0 thetaVeto alpha : ℝ)
    (hl0 : 0 < l0) (htheta0 : 0 < thetaVeto) (hthetaLe : thetaVeto ≤ l0) (halpha : 0 ≤ alpha) :
    let stepMacro : ℕ × ℝ → ℕ × ℝ := vetoedExitStep thetaVeto alpha (macroTrapLoss l0)
    let stepRelief : ℕ × ℝ → ℕ × ℝ := vetoedExitStep thetaVeto alpha (stepProgressReliefLoss l0)
    (∀ L : ℕ, 2 ≤ L → ∀ t : ℕ, 1 ≤ t →
      (stepMacro^[t] (L, 0)).1 = L - 1 ∧
      1 ≤ (stepMacro^[t] (L, 0)).1 ∧
      thetaVeto ≤ (stepMacro^[t] (L, 0)).2) ∧
    (∀ d dNext : ℕ, 0 < dNext → d ≤ dNext → stepProgressReliefLoss l0 d dNext = l0) ∧
    (∀ L : ℕ,
      (∀ t ≤ L, stepRelief^[t] (L, 0) = (L - t, 0)) ∧
      (∀ t ≥ L, stepRelief^[t] (L, 0) = (0, 0))) := by
  let _ := hl0
  let _ := halpha
  intro stepMacro stepRelief
  refine ⟨?_, ?_, ?_⟩
  · intro L hL t ht
    induction t with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hL_pos : 0 < L := by omega
        have hLm1_pos : 0 < L - 1 := by omega
        have hstep1 : stepMacro^[0 + 1] (L, 0) = (L - 1, l0) := by
          simp only [zero_add, Function.iterate_one, stepMacro, vetoedExitStep, macroTrapLoss]
          rw [if_pos ⟨hL_pos, htheta0⟩, if_pos hLm1_pos]
          ext
          · rfl
          · dsimp only; ring
        rw [hstep1]
        exact ⟨rfl, by omega, hthetaLe⟩
      · rcases ih hk_pos with ⟨hd_eq, hd_ge1, hv_ge⟩
        rw [Function.iterate_succ_apply']
        dsimp only [stepMacro, vetoedExitStep]
        have hnot : ¬ (0 < (stepMacro^[k] (L, 0)).1 ∧ (stepMacro^[k] (L, 0)).2 < thetaVeto) := by
          rintro ⟨_, hlt⟩
          linarith
        rw [if_neg hnot]
        exact ⟨hd_eq, hd_ge1, hv_ge⟩
  · intro d dNext hdNext hle
    unfold stepProgressReliefLoss
    rw [if_pos ⟨hdNext, not_lt.mpr hle⟩]
  · intro L
    have hle_L : ∀ t ≤ L, stepRelief^[t] (L, 0) = (L - t, 0) := by
      intro t ht
      induction t with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < L := Nat.lt_of_succ_le ht
        have hprev := ih (Nat.le_of_lt hk_lt)
        rw [Function.iterate_succ_apply', hprev]
        dsimp only [stepRelief, vetoedExitStep, stepProgressReliefLoss]
        have hsub_pos : 0 < L - k := by omega
        rw [if_pos ⟨hsub_pos, htheta0⟩]
        have hlt_step : L - k - 1 < L - k := by omega
        have hnot_cond : ¬ (0 < L - k - 1 ∧ ¬ (L - k - 1 < L - k)) := by
          rintro ⟨_, hnot_lt⟩
          exact hnot_lt hlt_step
        rw [if_neg hnot_cond]
        ext
        · dsimp only; omega
        · dsimp only; ring
    have hpost : ∀ m : ℕ, stepRelief^[L + m] (L, 0) = (0, 0) := by
      have hbase : stepRelief^[L] (L, 0) = (0, 0) := by
        simpa using hle_L L le_rfl
      intro m
      induction m with
      | zero => simpa using hbase
      | succ k ih =>
        have hidx : L + (k + 1) = (L + k) + 1 := by omega
        rw [hidx, Function.iterate_succ_apply', ih]
        dsimp only [stepRelief, vetoedExitStep]
        rw [if_neg (by simp)]
    refine ⟨hle_L, ?_⟩
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hpost m

end NestedTrapEscapeLaw

/-! ## Section 4: Self-Shuttered Restorative Harbor Lock-In vs. Internal Dawn-Arousal Exit -/

section SelfShutteredHarborLaw

/-- Pre-shrinkage restorative shelter-latch update under direct non-negative energy replenishment
`uEnergy ≥ 0`, unshuttered internal arousal shunt `dInt ≥ 0`, and state-gated external sensory
wake-shunt `shutterExt z uExt` (which vanishes whenever the shelter latch is active in `[1/2, 1)`). -/
noncomputable def selfShutteredHarborTarget
    (g gL ms dInt : ℝ) (shutterExt : ℝ → ℝ → ℝ) (uEnergy uExt z : ℝ) : ℝ :=
  (uEnergy + g * ms * z ^ 2) / (gL + uEnergy + g * (dInt + shutterExt z uExt + ms * z ^ 2))

/-- Discrete-time restorative harbor trajectory under replenishment schedule `uEnergy : ℕ → ℝ`
and external sensory schedule `uExt : ℕ → ℝ`. -/
noncomputable def selfShutteredHarborTraj
    (g gL ms dInt : ℝ) (shutterExt : ℝ → ℝ → ℝ) (uEnergy uExt : ℕ → ℝ) (z0 : ℝ) : ℕ → ℝ
  | 0 => z0
  | k + 1 =>
      selfShutteredHarborTarget g gL ms dInt shutterExt
        (uEnergy k) (uExt k) (selfShutteredHarborTraj g gL ms dInt shutterExt uEnergy uExt z0 k)

/-- Post-shrinkage Dawn-Arousal exit step (`uEnergy = 0`) under soft-threshold floor `tau > 0`. -/
noncomputable def dawnArousalExitStep
    (g gL tau ms dInt : ℝ) (shutterExt : ℝ → ℝ → ℝ) (uExt z : ℝ) : ℝ :=
  shrinkThreshold tau (selfShutteredHarborTarget g gL ms dInt shutterExt 0 uExt z)

/-- Discrete-time Dawn-Arousal exit trajectory under external sensory schedule `uExt : ℕ → ℝ`. -/
noncomputable def dawnArousalExitTraj
    (g gL tau ms dInt : ℝ) (shutterExt : ℝ → ℝ → ℝ) (uExt : ℕ → ℝ) (z0 : ℝ) : ℕ → ℝ
  | 0 => z0
  | k + 1 =>
      dawnArousalExitStep g gL tau ms dInt shutterExt
        (uExt k) (dawnArousalExitTraj g gL tau ms dInt shutterExt uExt z0 k)

/-- **Self-Shuttered Restorative Harbor Permanent Lock-In vs. Internal Dawn-Arousal Exit Shunt
(Book 1 Ch 5 / Book 4 Ch 2 / Book 5 Ch 3):**
For any supercritical restorative shelter latch (`4 g_L < g m_s`, `g, g_L, tau, m_s > 0`,
`dInt ≥ 0`) whose active basin `[1/2, 1)` shutters external sensory wake-shunt input
(`∀ z u, 0 ≤ shutterExt z u` and `∀ z u, 1/2 ≤ z → shutterExt z u = 0`), let
`dCrit := saddleNodeCritShunt g gL ms = m_s / 4 - g_L / g`:
1. **Permanent Harbor Lock-In Dichotomy (`↔`):** Every trajectory starting in `[1/2, 1)` remains
   permanently trapped inside `[1/2, 1)` for ALL `t : ℕ` across ALL non-negative energy
   replenishment schedules `uEnergy t ≥ 0` and ALL external sensory schedules `uExt` **if and only
   if** `dInt ≤ dCrit`;
2. **Global Contraction Threshold (`↔`):** At `uEnergy = 0`, the shelter target strictly contracts
   `selfShutteredHarborTarget ... 0 0 z < z` for every `z > 0` **if and only if** `dCrit < dInt`;
3. **Finite-Step Dawn-Arousal Exit (`dCrit < dInt`):** Whenever `dCrit < dInt`, for EVERY external
   sensory schedule `uExt : ℕ → ℝ` and EVERY initial latch state `z0 ∈ [0, 1)`,
   `dawnArousalExitTraj g gL tau ms dInt shutterExt uExt z0` reaches exact `0` in finite steps
   `T : ℕ` (and remains `0` for all `t ≥ T`). -/
theorem selfShutteredHarbor_permanentLock_iff_missingInternalExitShunt
    (g gL tau ms dInt : ℝ) (shutterExt : ℝ → ℝ → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau) (hms : 0 < ms)
    (hdInt : 0 ≤ dInt) (hsuper : 4 * gL < g * ms)
    (hExtNonneg : ∀ z u, 0 ≤ shutterExt z u)
    (hShutter : ∀ z u, 1 / 2 ≤ z → shutterExt z u = 0) :
    let dCrit : ℝ := saddleNodeCritShunt g gL ms
    ((∀ (uEnergy uExt : ℕ → ℝ) (z0 : ℝ),
        (∀ t : ℕ, 0 ≤ uEnergy t) → z0 ∈ Set.Ico (1 / 2 : ℝ) 1 →
        ∀ t : ℕ,
          selfShutteredHarborTraj g gL ms dInt shutterExt uEnergy uExt z0 t ∈
            Set.Ico (1 / 2 : ℝ) 1) ↔
      dInt ≤ dCrit) ∧
    ((∀ z : ℝ, 0 < z → selfShutteredHarborTarget g gL ms dInt shutterExt 0 0 z < z) ↔
      dCrit < dInt) ∧
    (dCrit < dInt →
      ∀ (uExt : ℕ → ℝ) (z0 : ℝ), z0 ∈ Set.Ico (0 : ℝ) 1 →
        ∃ T : ℕ, ∀ t ≥ T,
          dawnArousalExitTraj g gL tau ms dInt shutterExt uExt z0 t = 0) := by
  let _ := hsuper
  intro dCrit
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hlock
      have h1 : selfShutteredHarborTraj g gL ms dInt shutterExt (fun _ => 0) (fun _ => 0) (1 / 2) 1 ∈
          Set.Ico (1 / 2 : ℝ) 1 :=
        hlock (fun _ => 0) (fun _ => 0) (1 / 2) (fun _ => le_rfl) ⟨le_rfl, by norm_num⟩ 1
      have hle_half : (1 / 2 : ℝ) ≤
          selfShutteredHarborTarget g gL ms dInt shutterExt 0 0 (1 / 2) := h1.1
      unfold selfShutteredHarborTarget at hle_half
      rw [hShutter (1 / 2) 0 le_rfl, zero_add, add_zero gL, add_zero dInt] at hle_half
      have hden := quadDivisiveTarget_denom_pos hg hgL hms hdInt (1 / 2)
      have hmul : (1 / 2 : ℝ) * (gL + g * (dInt + ms * (1 / 2 : ℝ) ^ 2)) ≤
          g * ms * (1 / 2 : ℝ) ^ 2 := (le_div_iff₀ hden).mp hle_half
      have hgap := quadDivisiveTarget_gap_identity
        (g := g) (gL := gL) (ms := ms) (d0 := dInt) (z := (1 / 2 : ℝ)) hg
      have hnonpos : (1 / 2 : ℝ) * (g * ms * ((1 / 2 : ℝ) - 1 / 2) ^ 2 +
          g * (dInt - dCrit)) ≤ 0 := by
        dsimp only [dCrit]
        linarith
      by_contra hnot
      have hpos : 0 < g * (dInt - dCrit) := mul_pos hg (sub_pos.mpr (lt_of_not_ge hnot))
      nlinarith
    · intro hd_le uEnergy uExt z0 hu z0_mem t
      induction t with
      | zero => exact z0_mem
      | succ k ih =>
        rcases ih with ⟨hz_lo, hz_hi⟩
        simp only [selfShutteredHarborTraj, selfShutteredHarborTarget]
        rw [hShutter _ _ hz_lo, add_zero]
        have hu_nn : 0 ≤ uEnergy k := hu k
        have hden0 := quadDivisiveTarget_denom_pos hg hgL hms hdInt
          (selfShutteredHarborTraj g gL ms dInt shutterExt uEnergy uExt z0 k)
        have hden_u : 0 < gL + uEnergy k + g * (dInt + ms *
            (selfShutteredHarborTraj g gL ms dInt shutterExt uEnergy uExt z0 k) ^ 2) := by
          linarith
        have hbase_mem := (quadDivisiveTarget_fixedPoint_and_invariance_of_le_crit
          hg hgL hms hdInt hd_le).2 _ ⟨hz_lo, hz_hi⟩
        unfold quadDivisiveTarget at hbase_mem
        refine ⟨?_, ?_⟩
        · have hmon : (g * ms *
              (selfShutteredHarborTraj g gL ms dInt shutterExt uEnergy uExt z0 k) ^ 2) /
              (gL + g * (dInt + ms *
                (selfShutteredHarborTraj g gL ms dInt shutterExt uEnergy uExt z0 k) ^ 2)) ≤
              (uEnergy k + g * ms *
                (selfShutteredHarborTraj g gL ms dInt shutterExt uEnergy uExt z0 k) ^ 2) /
              (gL + uEnergy k + g * (dInt + ms *
                (selfShutteredHarborTraj g gL ms dInt shutterExt uEnergy uExt z0 k) ^ 2)) := by
            rw [div_le_div_iff₀ hden0 hden_u]
            have hgd : 0 ≤ g * dInt := mul_nonneg hg.le hdInt
            nlinarith
          exact le_trans hbase_mem.1 hmon
        · rw [div_lt_one hden_u]
          have hgd : 0 ≤ g * dInt := mul_nonneg hg.le hdInt
          linarith
  · constructor
    · intro hlt_all
      have hhalf := hlt_all (1 / 2) (by norm_num)
      unfold selfShutteredHarborTarget at hhalf
      rw [hShutter (1 / 2) 0 le_rfl, zero_add, add_zero gL, add_zero dInt] at hhalf
      have hden := quadDivisiveTarget_denom_pos hg hgL hms hdInt (1 / 2)
      have hmul : g * ms * (1 / 2 : ℝ) ^ 2 <
          (1 / 2 : ℝ) * (gL + g * (dInt + ms * (1 / 2 : ℝ) ^ 2)) := (div_lt_iff₀ hden).mp hhalf
      have hgap := quadDivisiveTarget_gap_identity
        (g := g) (gL := gL) (ms := ms) (d0 := dInt) (z := (1 / 2 : ℝ)) hg
      by_contra hnot
      have hnonpos : g * (dInt - dCrit) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr (le_of_not_gt hnot))
      dsimp only [dCrit] at hnonpos
      nlinarith
    · intro hgt z hz
      unfold selfShutteredHarborTarget
      have hd_tot : 0 ≤ dInt + shutterExt z 0 := add_nonneg hdInt (hExtNonneg z 0)
      have hgt_tot : dCrit < dInt + shutterExt z 0 := lt_of_lt_of_le hgt (by linarith [hExtNonneg z 0])
      have hlt := quadDivisiveTarget_lt_self_of_crit_lt hg hgL hms hd_tot hgt_tot hz
      unfold quadDivisiveTarget at hlt
      simpa using hlt
  · intro hgt uExt z0 ⟨hz0_nn, _hz0_lt1⟩
    let x : ℕ → ℝ := dawnArousalExitTraj g gL tau ms dInt shutterExt uExt z0
    have hx_nn : ∀ t : ℕ, 0 ≤ x t := by
      intro t
      induction t with
      | zero => exact hz0_nn
      | succ k _ih =>
        dsimp only [x, dawnArousalExitTraj, dawnArousalExitStep, selfShutteredHarborTarget]
        have hd_tot : 0 ≤ dInt + shutterExt (x k) (uExt k) :=
          add_nonneg hdInt (hExtNonneg (x k) (uExt k))
        have hden := quadDivisiveTarget_denom_pos hg hgL hms hd_tot (x k)
        have hy_nn : 0 ≤ (0 + g * ms * (x k) ^ 2) /
            (gL + 0 + g * (dInt + shutterExt (x k) (uExt k) + ms * (x k) ^ 2)) := by
          simpa using div_nonneg (mul_nonneg (mul_pos hg hms).le (sq_nonneg (x k))) hden.le
        exact shrinkThreshold_nonneg htau.le hy_nn
    have hx_step : ∀ t : ℕ, x (t + 1) ≤ max 0 (x t - tau) := by
      intro t
      dsimp only [x, dawnArousalExitTraj, dawnArousalExitStep]
      have hd_tot : 0 ≤ dInt + shutterExt (x t) (uExt t) :=
        add_nonneg hdInt (hExtNonneg (x t) (uExt t))
      have hgt_tot : dCrit < dInt + shutterExt (x t) (uExt t) :=
        lt_of_lt_of_le hgt (by linarith [hExtNonneg (x t) (uExt t)])
      have hy_eq : selfShutteredHarborTarget g gL ms dInt shutterExt 0 (uExt t) (x t) =
          quadDivisiveTarget g gL ms (dInt + shutterExt (x t) (uExt t)) (x t) := by
        unfold selfShutteredHarborTarget quadDivisiveTarget
        ring
      rw [hy_eq]
      have hy_nn := quadDivisiveTarget_nonneg hg hgL hms hd_tot (x t)
      have hy_le : quadDivisiveTarget g gL ms (dInt + shutterExt (x t) (uExt t)) (x t) ≤ x t := by
        rcases eq_or_lt_of_le (hx_nn t) with h0 | hpos
        · rw [← h0]
          simp [quadDivisiveTarget]
        · exact (quadDivisiveTarget_lt_self_of_crit_lt hg hgL hms hd_tot hgt_tot hpos).le
      exact shrinkThreshold_le_max_sub htau hy_nn hy_le
    exact ⟨Nat.floor (z0 / tau) + 1, seq_eq_zero_after_floor htau x hx_nn hx_step⟩

end SelfShutteredHarborLaw

end Relic.RelicOneLawBridgeModern
