# `RELIC 2.0` — Chapter 0: Book 1 Single-Agent Physics Floor (Four Invariants, CHIDI & Topological Programs)

> **Provenance:** Initial Phase 5 beachhead modernizing selected flagship laws from RELIC 1.0 Book 1 Chapters 2, 6, and 7 (`B1.C2`, `B1.C6`, `B1.C7`) and settling `RELIC205 §7` (`R2L-001`, `R2L-002`, `R2L-004`). Full claim-by-claim Book 1 coverage is tracked automatically in editorial-lineage archive (maintained outside public reader chapters).
>
> **Verification Anchors:**
> - **Lean 4 (`0 sorry`, 3 standard axioms):** `Relic.Book1PhysicsModern` (`9` theorems, `#print axioms` verified)
> - **Read-Only Instrument (`-B -O`, `6/6` PASS, strict observer isolation):** `relic_lenses.single_agent_physics_lens` + `relic_lenses` single-agent checks
> - **Live Experimental Receipt (`5.69s`, `0` edits, atop `4aac022f`):** archived internal Phase-5 Book 1 cohort (`B1-1..B1-4`; independently demonstrated synthetically in `SYN-B1`) · editorial-lineage archive (maintained outside public reader chapters)

---

## §1. Four Invariants & Conservative–Dissipative Cost Geometry (`B1.C1–C2`, `CONFIRMED`)

1. **Mutual Irreducibility (`four_invariants_mutually_irreducible`, `B1C2-C03`):**
   No coordinate of `(V, C, M, S) ∈ Bool^4` is determined by the other three (four constructive omission witnesses, zero axioms).
2. **Conservative–Dissipative Cycle Law (`conservative_dissipative_cycle_sum_eq_diss`, `negative_cycle_refutes_nonneg_dissipative_potential`, `B1C2-C30..C33`):**
   On any finite closed cycle of length `n + 1`, if every edge cost decomposes as `C(e) = D_diss(e) - ΔΦ_C(e)` with `D_diss(e) ≥ 0`, then `Φ_C` telescopes identically to `0` around the loop and `∑ C(e) = ∑ D_diss(e) ≥ 0`; conversely, any strictly negative closed cycle refutes every conservative–dissipative potential.
3. **Live Accounting Catch on `EmbodiedCommonsWorld` (`B1-5`):**
   - Empty configuration-closed 4-turn and square-walk loops yield `∑ C(e) = 0.0` (`HONEST_CONSERVATIVE_DISSIPATIVE`).
   - Turning in place beside a static wall block with `weather_loss_scale = 0` yields `∑ C(e) = -0.25` (`-0.0625/turn`) — our Bellman-Ford certifier immediately flagged `PERPETUAL_MOTION_VIOLATION`, exposing the exact unaccounted external warmth source (`B1C2-C31`), which returns to `HONEST_CONSERVATIVE_DISSIPATIVE` (`∑ C(e) = +0.50`, `min_d_diss = 0.125`) once `weather_loss_scale = 1/4` balances ambient dissipation.

---

## §2. Modern CHIDI: Heartbeat vs. World-Time Trace & D/F Two-Timescale Reconciliation (`B1.C6`, `R2L-001`, `R2L-002`)

1. **Substrate-Clock Resolution of `R2L-001` (`heartbeat_depleted_trace_persists_longer`, Live `B1-1`):**
   - **Heartbeat-paced substrates (`0 < ρ < 1` decay per pulse):** Proved formally in Lean 4 that fewer pulses (`n_low < n_high`) retain a strictly larger trace `(1 - ρ)^{n_high} < (1 - ρ)^{n_low}` in world time (`SIGN_FLIPPED` vs. `B1C6-C14`).
   - **Continuous-ODE `MindSpec` (`B1-1` live receipt):** On `4aac022f` across 40 quiescent ticks (`b = 0.2268` healthy vs. `b = 0.0` depleted), synaptic weights (`W_enc_soc`, `W_rew_pred`) decay strictly in **world time** (`0.28585` vs `0.28586`, `WORLD_TIME_DECAY_INVARIANT`), while fast `S_mem_1` trace loses slightly faster when depleted (`0.06485` vs `0.05097`, `RELIC1_BUDGET_ACCELERATED_LOSS`). Both regimes are now cleanly scoped by substrate clock architecture!
2. **Two-Timescale D/F Reconciliation & `STRESS-1` Resolved Live (`two_timescale_df_slow_outlasts_fast`, Live `B1-2`):**
   - Proved formally that `F`-consolidated slow memory (`0 < lam_slow < lam_fast < 1`) strictly outlasts fast `D`-traversal practice for all `t ≥ 1`.
   - **Live verification on Carbon's `4aac022f` (`weber_sleep_calibration=True`):** On the exact 4-era `STRESS-1` protocol (`540` ticks), baseline uncalibrated remained sleep-locked (`max_s_gate = 0.0`, `w_pain_slow = 0.0`), whereas `weber_sleep_calibration=True` crossed `max_b = 0.3103`, fired **`max_s_gate = 0.30829 > 0`**, distilled **`W_pain_slow` live from `0.0686 → 0.2301 → 0.3706 → 0.4148`** (`pain_slow = 0.22024`), and held a genuine consolidated negative scar (`net_valence: -0.0280 → -0.0695`) across Era 3 → Era 4!

---

## §3. Modern Topological Programs: Basin Locus, Mandate Ceiling & `SA2` Dread Excision (`B1.C7`, `R2L-004`)

1. **Basins Live in Weights & Re-Afference, Not Bare Contractive Activity (`bare_contractive_activity_no_nonzero_basin`, `weight_backed_attractor_supports_distinct_basins`, Live `B1-3`):**
   - Any contractive bare latent map (`|x| ≤ L|x|`, `L < 1`) has unique fixed point `x = 0`; distinct nonzero basins require stored weight/re-afferent inputs (`u₁ ≠ u₂`).
   - **Live `B1-3`:** Over 30 zero-input quiescent ticks, bare `S_mem_0` collapsed (`1.4618 → 0.1312`, retention `0.0897`), while weight basins persisted (`1.6487 → 0.9398`, retention `0.5700`), `K_ctx` persisted (`2.8907 → 1.1122`, retention `0.3847`), and `r_com` decayed (`2.0000 → 0.4070`) → **`WEIGHT_AND_REAFFERENT_BASINS`**.
2. **Mandate `Λ` Self-Correction Ceiling, Silent Closure & Live `SA2` Excision (`mandate_partition_self_correction_ceiling`, `two_part_aliasing_and_silent_closure`, Live `B1-4`):**
   - Over any finite state space `Fin n` with mandate exclusion `Ω = {i | Λ i = true}`, any R-channel correction blocked on `Ω` obeys `|corr| + |Ω| ≤ n` and `|corr| / n ≤ 1 - |Ω| / n` (`B1C7-C17`). Representational aliasing + blocked correction guarantees strictly positive error (`B1C7-C21`), and map-open / territory-closed edges witness silent closure (`B1C7-C29`).
   - **Live `B1-4` (`chart_probe.py` `C40` + `signed_counterfactual_veto=True`):**
     - `C40` tracked developmental chart emergence from `0` active charts at birth (`discrepancy = 3`) → Juvenile `3` charts (`discrepancy = 5`) → Adult `4` charts (`discrepancy = 4`, `betti_budget_holds = true`, `hazard_node2_dread = 1.0` vs `safe_node0_dread = 0.0547`, **`sa2_excision_disconnects_hazard_path = true`**, `0` box violations).
     - On `RC-3b` zero-somatic wince, Carbon's `signed_counterfactual_veto=True` + `weber_sleep_calibration=True` lifted `w_pain_slow_norm` from `0.0 → 0.59067`, `slot_dread_max` from `0.0495 → 0.07243`, and **`counterfactual_share` from `0.0000 → 0.06272` (`6.27%`)** — lifting counterfactual motor steering strictly off zero while still sitting below the `10%` `CARE_FIRST_CONSEQUENCE_GROUNDED` bar (`PASSIVE_DREAD_HABIT_STEERED`, `habit_share = 0.937`).

---

## §4. Scope Boundary
This chapter covers the flagship single-agent physics laws of `B1.C2` (cost-cycle accounting & irreducibility), `B1.C6` (heartbeat vs. world-time trace & D/F consolidation), and `B1.C7` (basin locus, `1 - ω` ceiling & `SA2` excision). Complete claim-by-claim dispositions across all `326` native Book 1 claims live in editorial-lineage archive (maintained outside public reader chapters) and the dedicated chapter-pair canon files (`00a_*`, `00b_*`, etc.).
