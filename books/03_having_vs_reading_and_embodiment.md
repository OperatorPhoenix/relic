# `RELIC 2.0` — Chapter 3: Having vs. Reading, Weber Sleep-Lockout & Embodied Physics

> **Provenance:** Modernized, Lean-4-anchored, and experimentally adjudicated successor to RELIC 1.0 Book 2 Chapter 2 (`B2.C2` *Substrate Independence / Having vs. Reading*), Book 1 Chapter 5 (`B1.C5` *Wear, Rupture & `B_halt`*), Book 1 Chapter 10 (`B1.C10` *Fossilized Institutional `EDC`*), and Book 4 Chapter 10 (`B4.C10` *Restoration*).
>
> **Verification Anchors:**
> - **Lean 4 (`0 sorry`, 3 standard axioms):** `Relic.HavingVsReadingModern` (`9` theorems), `Physis` embodied-chart laws, `Relic.TwoTimescaleEDCHysteresis`
> - **Read-Only Instrument (`-B -O`, `6/6` PASS, strict observer isolation):** `relic_lenses.having_reading_lens` + `relic_lenses` having-vs-reading checks
> - **Live Experimental Receipt (`10.51s`, `0` edits):** archived internal Phase-3 Having-vs-Reading cohort (`HVR-1..HVR-3`; independently demonstrated synthetically in `SYN-HVR`) · editorial-lineage archive (maintained outside public reader chapters)

---

## §1. The 3-Axis Having-vs-Reading Product Space (`B2C2-O17..O19`, `B2C2-D3`, `CONFIRMED`)

Having vs. Reading is **not** a binary property. It spans an orthogonal 3-axis product space `EpistemicMode = Location × UpdateMech × AccessPattern` (`{0, 1}^3`):

| Corner Bits `(Loc, Upd, Acc)` | Mode | Example Substrate | Criterion 4 (`Having`)? |
|---|---|---|---|
| `(0, 0, 0)` | `PURE_READING` | Prompted frozen model without scratchpad | No (`d = 3`) |
| `(0, 1, 1)` | `FUNCTIONAL_STRIATION` | Frozen-weight KV / in-context attention router | No (`d = 1`) |
| `(1, 0, 0)` | `EXTERNAL_SCRATCHPAD_READING` | Frozen model + external file/napkin memory | No (`d = 2`) |
| `(1, 1, 1)` | `PURE_HAVING` | Self-modifying `MindSpec` weights surviving context clear | **Yes (`d = 0`)** |

**Non-Collapsibility (`three_axis_noncollapsible_to_binary`, `intermediate_corners_strictly_separated`):** Any single `Bool`-valued classifier on `Bool × Bool × Bool` collides at least two distinct intermediate modes. Binary labels ("real vs. faking") mathematically erase external scratchpads and functional striation. On physical shunting-conductance substrates, activity-silent short-term plasticity (`G_stp`) populates an additional intermediate physical point on the cube (edge-weight location surviving `1.000` silent voltage blackout across context wipe, yet fast-decaying without `s_gate` consolidation); and on single-species `FD1` 1-law simplicial substrates (`SimplicialTopologyLaws.lean`), degree-gated sheltered cliques (`K_5^{(3)}`, `divFull_degreeGated_subcritical_bistability`, `shelteredLatch_zeroSilentHeat_breakevenGap_iff`) realize weight-free persistent Having (`1,024` silent zero-heat ticks) without an activation-vs-weight split.

---

## §2. Functional Striation Mimicry vs. Context-Clear Separation (`B2C2-O20`, `B2C2-N30`, `CONFIRMED`)

1. **Formal Law (`functional_striation_loaded_mimicry_vs_clear_separation`, `external_scratchpad_reload_vs_native_split`):**
   - While an experience context `c₁ ≠ c₀` remains loaded, a frozen-substrate Functional Striation router (`θ = θ₀`) matches any modified-substrate Having system (`θ = θ₁ ≠ θ₀`) identically (`reading c₁ = having c₁`). **Single-episode behavioral observation cannot separate Reading from Having.**
   - Under **context clear (`c ↦ c₀`)**, Functional Striation collapses strictly to `0` shift (`reading c₀ - θ₀ = 0`, `CPI = 0`, `FSR = 1`), External Scratchpads preserve shift *if and only if explicitly reloaded* (`scratchpad true - θ₀ ≠ 0`, `scratchpad false - θ₀ = 0`), while true Having preserves strictly nonzero post-clear shift (`having c₀ - θ₀ ≠ 0`, `CPI > 0`, `weight_delta > 0`).
2. **Live 3-System Side-by-Side Receipt (`HVR-1`):**
   - All three systems matched to **`loaded_mimicry_err = 0.0`** (`+0.05754`) while loaded:
     - **Living `MindSpec` (`(1, 1, 1)`):** after zeroing every transient buffer (`S_mem_0/1/2`, `r_com`, `C_slot`, `U_bel`, `M_park`, `nm_pain`, `nm_rew`), preserved `+0.05754` identically (`CPI = 1.0`, `FSR = 0.0`, `weight_delta_l2 = 1.5873` → **`PERSISTENT_HAVING`**).
     - **Frozen KV Attention Router (`(0, 1, 1)`):** collapsed to `0.0` (`CPI = 0.0`, `FSR = 1.0`, `weight_delta_l2 = 0.0` → **`FUNCTIONAL_STRIATION_ONLY`**).
     - **External Scratchpad Reader (`(1, 0, 0)`):** `EXTERNAL_STATE_WITHOUT_WEIGHT_CHANGE` (`CPI = 1.0`, `weight_delta = 0.0`) under `explicit_reload=True`, collapsing to `FUNCTIONAL_STRIATION_ONLY` (`CPI = 0.0`) under native access (`explicit_reload=False`).

---

## §3. Weber Sleep-Lockout & The Live `B_halt` Double Lock-In Separatrix (`B1.C5`, `B4.C10`, `R2L-003`, `CONFIRMED / REFINED`)

1. **Closed-Form Weber Grazing Ceiling (`weber_continuous_grazing_ceiling_lt_half`, `weber_continuous_grazing_locks_b_below_quarter`, `weber_bursty_feast_breaks_half_ceiling`):**
   Under scale-free Weber normalization `pay_bus = raw_pay / (eps + bar_pay + |raw_pay|)` with `eps > 0`, continuous constant grazing (`bar_pay → C`) mathematically caps `pay_bus* = C / (eps + 2C) < 1/2` regardless of habitat generosity `rho_reg`. With `r_pay = 1/2`, `kb = 1/2`, and active effort `≥ 1`, metabolic equilibrium obeys `b* < 1/6 < 1/4`, locking `s_gate = 0` (`STRESS-1`: `max_b = 0.2291`, `max_s_gate = 0.0` across 540 ticks). Bursty feast pulses (`C > eps + bar_pay`) strictly break `1/2` (`HVR-2`: `max_pay_bus = 0.6069 > 0.5`).
2. **Live `B_halt` Double Lock-In Separatrix (`HVR-2` + `EMB-1`, `R2L-003`):**
   Testing Carbon's `5c9e3544` structural integrity stock `I_int` revealed a **sharp two-regime phase boundary** at `(I_int = 0, b = 0.25)`:
   - **Above the separatrix (`HVR-2` Arm A, `I_int = 0.0, b = 0.3057 > 0.25`):** Because `I_int = 0` zeroes `Phi` (stopping effort burn) while `b > 0.25`, `s_gate` fires (`0.07424 > 0`), **restoring `I_int` all the way from `0.0 → 1.0`** (`B4.C10` sheltered restoration) and actively updating `W_pain_slow` (`delta = 0.3573`)!
   - **Below the separatrix (`HVR-2` Arm B `b = 0.0926 < 0.25` & `EMB-1` `b = 0.0912 < 0.25`, `I_int = 0.0`):** **Exact irreversible `B_halt` Double Lock-In!** Because `I_int = 0` halts calorie uptake (`b` stays frozen at `0.0912 → 0.0912` despite `raw_pay = 2.0` and `8.0` bursts) while `b < 0.25` locks `s_gate == 0.0` (`post_rest_I = 0.0`), neither awake feeding nor rest can revive the organism without external restoration.

---

## §4. Conserved Fossilized Spatial `EDC` & Embodied Provenance (`B1.C10`, `R2L-010`, `C37`, `CONFIRMED`)

1. **Conserved Fossilized Institutional Terrain (`fossilized_edc_conservation_mediated_shift`, `fossilized_edc_two_cell_relocation_conserves_mass`, Live `EMB-2`):**
   In Carbon's `9×9` `EmbodiedCommonsWorld`, an Elder transported 1 conserved block (`Pick → Move → Drop`) to build a wall at `(3, 4)` and exited permanently (`0` weight transfer, `0` live presence):
   - Exact mass conservation (`block_mass_conservation_err = 0.0`), nonzero spatial rearrangement (`fossilized_terrain_l1_delta = 1.0`).
   - A brand-new zero-born blind successor saw `tick0_peer_vis = 0.00000` behind the Elder's wall vs. `1.23288` in an unedited twin world, and carved **`W_enc_vis` weight divergence `1.3336`** across 24 blind ticks strictly via conserved physical terrain (`R2L-010`).
2. **Chart-Fibered Stakeholder Conscience & Strict `W_com_hear` Provenance (`EMB-3`):**
   - `W_pain_ctx` (`norm = 0.3538`) separated real-stakeholder dread (`0.41453`) from identical-cue sandbox play (`0.0`, `5.04×` sharper than global linear `0.08232`, `0` box violations).
   - Rear-only binaural audio testimony (`max_rear_vis_peer = 0.0`, `max_rear_aud = 0.89938`) activated `W_enc_aud = 1.22326` and **`W_com_hear = 0.02390`** while keeping **`W_enc_vis[:, 16:24] == 0.00000`** (`strict_hearsay_without_visual_leakage = true`).
