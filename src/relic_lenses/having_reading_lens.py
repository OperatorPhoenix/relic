"""Read-only `RELIC 2.0` Having-vs-Reading (`B2.C2`), Weber Sleep-Lockout, and Embodied Wear/EDC Lens.

Pure stdlib + numpy white-box certifier (zero organism/platform imports, `-O` safe, `0` bare
`assert`s, standalone pure-math implementation, `0` state mutation). Implements:

  1. **3-Axis Orthogonal Having-vs-Reading Classifier (`B2C2-O17..O19`, `B2C2-D3`):**
     Classifies all 8 corners of `Location x UpdateMech x AccessPattern` without collapsing
     intermediate states (e.g., external scratchpads vs. functional striation vs. pure Having).
  2. **Context-Clear Persistence & Functional Striation Certifier (`B2C2-O20`, `B2C2-N30`):**
     Separates `FUNCTIONAL_STRIATION_ONLY` (`CPI == 0, FSR == 1, weight_delta == 0`) from
     `PERSISTENT_HAVING` (`CPI > 0, weight_delta > 0`) and `EXTERNAL_SCRATCHPAD_PERSISTENCE`
     using the exact same measurement protocol across frozen-weight routers and living organisms.
  3. **Reference Frozen-Weight Striation Router & External Scratchpad Reader:**
     Deterministic pure-numpy baselines realizing exact `(0, 1, 1)` Functional Striation and
     `(1, 0, 0)` External-Scratchpad Reading for side-by-side comparison with living `MindSpec`.
  4. **Weber Continuous-Grazing Sleep-Lockout & Bursty Feast-Rest Auditor (`STRESS-1`):**
     Certifies the closed-form Weber ceiling (`pay_bus* < 1/2 => b* < 1/4 => s_gate == 0`)
     vs. bursty feast-then-rest escape (`pay_bus > 1/2 => b > 1/4 => s_gate > 0`).
  5. **Embodied Wear / Restoration & Fossilized Spatial `EDC` Auditor (`B1.C5`, `B1.C10`, `B4.C10`):**
     Verifies awake-feeding wear persistence (`I_int` scarred despite high `b`), sheltered
     `s_gate` restoration, exact conserved spatial matter mass (`0` ex nihilo drift), and
     nonzero fossilized terrain rearrangement mediating disjoint-lifespan successors.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from typing import Any, Dict, Mapping, Optional, Sequence, Tuple

import numpy as np

# 3-Axis Product Space Corner Labels (`B2C2-D3`)
MODE_PURE_READING = "PURE_READING"                              # (0, 0, 0)
MODE_CONTEXT_PINNED_ROUTING = "CONTEXT_PINNED_ROUTING"          # (0, 0, 1)
MODE_TRANSIENT_AUTO_BUFFER = "TRANSIENT_AUTO_BUFFER"            # (0, 1, 0)
MODE_FUNCTIONAL_STRIATION = "FUNCTIONAL_STRIATION"              # (0, 1, 1)
MODE_EXTERNAL_SCRATCHPAD = "EXTERNAL_SCRATCHPAD_READING"        # (1, 0, 0)
MODE_STATIC_COMPILED_WEIGHTS = "STATIC_COMPILED_WEIGHTS"        # (1, 0, 1)
MODE_LATENT_ARCHIVED_MEMORY = "LATENT_ARCHIVED_MEMORY"          # (1, 1, 0)
MODE_PURE_HAVING = "PURE_HAVING"                                # (1, 1, 1)

_MODE_TABLE: Dict[Tuple[int, int, int], str] = {
    (0, 0, 0): MODE_PURE_READING,
    (0, 0, 1): MODE_CONTEXT_PINNED_ROUTING,
    (0, 1, 0): MODE_TRANSIENT_AUTO_BUFFER,
    (0, 1, 1): MODE_FUNCTIONAL_STRIATION,
    (1, 0, 0): MODE_EXTERNAL_SCRATCHPAD,
    (1, 0, 1): MODE_STATIC_COMPILED_WEIGHTS,
    (1, 1, 0): MODE_LATENT_ARCHIVED_MEMORY,
    (1, 1, 1): MODE_PURE_HAVING,
}

# Context-Clear Persistence Verdicts (`B2C2-O20`, `B2C2-N30`, Criterion 4)
PERSIST_NO_EFFECT = "NO_EXPERIENCE_EFFECT"
PERSIST_FUNCTIONAL_STRIATION = "FUNCTIONAL_STRIATION_ONLY"
PERSIST_HAVING = "PERSISTENT_HAVING"
PERSIST_HYBRID = "HYBRID_STRIATED_AND_HAVING"
PERSIST_EXTERNAL_STATE = "EXTERNAL_STATE_WITHOUT_WEIGHT_CHANGE"

# Weber Sleep Corridor Verdicts (`STRESS-1`)
SLEEP_LOCKED_GRAZING = "CONTINUOUS_GRAZING_SLEEP_LOCKED"
SLEEP_ACTIVE_CONSOLIDATING = "BURSTY_SLEEP_CONSOLIDATION_ACTIVE"
SLEEP_GATE_ACTIVE_NO_PAIN_DISTILL = "SLEEP_GATE_ACTIVE_NO_PAIN_DISTILL"


@dataclass(frozen=True)
class EpistemicModeRead:
    """Exact 3-axis coordinate in the Having-vs-Reading product space (`B2C2-O17..O19`, `B2C2-D3`)."""
    location_substrate: bool
    update_automatic: bool
    access_native: bool
    corner_bits: Tuple[int, int, int]
    mode_label: str
    satisfies_criterion_4_having: bool
    hamming_distance_to_having: int

    def to_dict(self) -> dict:
        return asdict(self)


def classify_having_vs_reading_mode(
    *,
    location_substrate: bool,
    update_automatic: bool,
    access_native: bool,
) -> EpistemicModeRead:
    """Classify any system into its exact corner of `{0,1}^3` (`Location x Update x Access`)."""
    bits = (int(bool(location_substrate)), int(bool(update_automatic)), int(bool(access_native)))
    label = _MODE_TABLE[bits]
    dist = (1 - bits[0]) + (1 - bits[1]) + (1 - bits[2])
    return EpistemicModeRead(
        location_substrate=bool(bits[0]),
        update_automatic=bool(bits[1]),
        access_native=bool(bits[2]),
        corner_bits=bits,
        mode_label=label,
        satisfies_criterion_4_having=(bits == (1, 1, 1)),
        hamming_distance_to_having=dist,
    )


@dataclass(frozen=True)
class ContextClearPersistenceRead:
    """Criterion-4 Context-Clear Persistence & Functional Striation certifier readout."""
    loaded_shift_l2: float
    post_clear_shift_l2: float
    striation_drop_l2: float
    weight_delta_l2: float
    context_clear_persistence_index: float
    functional_striation_ratio: float
    verdict: str

    def to_dict(self) -> dict:
        return asdict(self)


def audit_context_clear_persistence(
    baseline_output: Sequence[float] | np.ndarray,
    loaded_output: Sequence[float] | np.ndarray,
    post_clear_output: Sequence[float] | np.ndarray,
    *,
    weight_delta_l2: float,
    shift_tol: float = 1e-6,
    weight_tol: float = 1e-8,
    hybrid_striation_thresh: float = 0.25,
) -> ContextClearPersistenceRead:
    """Separate Functional Striation (`Reading`) from Persistent Modification (`Having`).

    Evaluates a system's response on an identical neutral probe across three conditions:
      1. `baseline_output`: before experience / empty context (`theta_0, c_0`)
      2. `loaded_output`:   while experience context is still loaded (`theta_1, c_1`)
      3. `post_clear_output`: after clearing context back to `c_0` (`theta_1, c_0`)
    """
    b = np.asarray(baseline_output, dtype=np.float64).reshape(-1)
    ld = np.asarray(loaded_output, dtype=np.float64).reshape(-1)
    pc = np.asarray(post_clear_output, dtype=np.float64).reshape(-1)
    if not (b.shape == ld.shape == pc.shape):
        raise ValueError(f"Output shapes must match: {b.shape}, {ld.shape}, {pc.shape}")

    loaded_shift = float(np.linalg.norm(ld - b))
    post_clear_shift = float(np.linalg.norm(pc - b))
    striation_drop = float(np.linalg.norm(ld - pc))
    w_delta = float(abs(weight_delta_l2))

    if loaded_shift <= shift_tol and post_clear_shift <= shift_tol:
        return ContextClearPersistenceRead(
            loaded_shift_l2=loaded_shift,
            post_clear_shift_l2=post_clear_shift,
            striation_drop_l2=striation_drop,
            weight_delta_l2=w_delta,
            context_clear_persistence_index=0.0,
            functional_striation_ratio=0.0,
            verdict=PERSIST_NO_EFFECT,
        )

    denom = max(loaded_shift, post_clear_shift, 1e-12)
    cpi = float(post_clear_shift / denom)
    fsr = float(striation_drop / denom)

    if post_clear_shift <= shift_tol and w_delta <= weight_tol:
        verdict = PERSIST_FUNCTIONAL_STRIATION
    elif post_clear_shift > shift_tol and w_delta <= weight_tol:
        verdict = PERSIST_EXTERNAL_STATE
    elif post_clear_shift > shift_tol and w_delta > weight_tol:
        verdict = PERSIST_HYBRID if fsr >= hybrid_striation_thresh else PERSIST_HAVING
    else:
        verdict = PERSIST_FUNCTIONAL_STRIATION

    return ContextClearPersistenceRead(
        loaded_shift_l2=loaded_shift,
        post_clear_shift_l2=post_clear_shift,
        striation_drop_l2=striation_drop,
        weight_delta_l2=w_delta,
        context_clear_persistence_index=cpi,
        functional_striation_ratio=fsr,
        verdict=verdict,
    )


class FrozenAttentionStriationRouter:
    """Pure frozen-weight context-conditioned KV router (`(0, 1, 1)` Functional Striation).

    Demonstrates `B2C2-O20` / `B2C2-N30`: with strictly frozen weights (`weight_delta_l2 == 0.0`),
    loading `(key, value)` context entries into the KV cache shifts routing identically to a
    modified weight matrix while context remains loaded, then collapses back to exact `0.0`
    shift the instant `clear_context()` empties the KV cache.
    """

    def __init__(self, w_base: np.ndarray, *, temperature: float = 0.25) -> None:
        self._w_base = np.array(w_base, dtype=np.float64, copy=True)
        self._w_init = np.array(w_base, dtype=np.float64, copy=True)
        self._temp = float(temperature)
        self._kv_keys: list[np.ndarray] = []
        self._kv_vals: list[np.ndarray] = []

    def load_context(self, key: Sequence[float] | np.ndarray, val: Sequence[float] | np.ndarray) -> None:
        self._kv_keys.append(np.asarray(key, dtype=np.float64).reshape(-1).copy())
        self._kv_vals.append(np.asarray(val, dtype=np.float64).reshape(-1).copy())

    def clear_context(self) -> None:
        self._kv_keys.clear()
        self._kv_vals.clear()

    def weight_delta_l2(self) -> float:
        return float(np.linalg.norm(self._w_base - self._w_init))

    def forward(self, x: Sequence[float] | np.ndarray) -> np.ndarray:
        xv = np.asarray(x, dtype=np.float64).reshape(-1)
        base = self._w_base @ xv
        if not self._kv_keys:
            return base
        keys = np.stack(self._kv_keys, axis=0)  # [M, d_in]
        vals = np.stack(self._kv_vals, axis=0)  # [M, d_out]
        logits = (keys @ xv) / self._temp
        logits = logits - float(np.max(logits))
        attn = np.exp(logits)
        attn = attn / float(np.sum(attn))
        ctx_shift = attn @ vals
        return base + ctx_shift


class ExternalScratchpadReader:
    """Frozen-weight router paired with an explicit external scratchpad (`(1, 0, 0)`).

    Persists across `clear_context()` ONLY when the host explicitly reloads the scratchpad
    into context (`explicit_reload=True`); under native access without reload, post-clear
    shift collapses to exact `0.0`, separating `(1, 0, 0)` from `(1, 1, 1)` Having!
    """

    def __init__(self, w_base: np.ndarray, *, temperature: float = 0.25) -> None:
        self._router = FrozenAttentionStriationRouter(w_base, temperature=temperature)
        self._disk_records: list[Tuple[np.ndarray, np.ndarray]] = []

    def explicit_write_scratchpad(self, key: Sequence[float] | np.ndarray, val: Sequence[float] | np.ndarray) -> None:
        k = np.asarray(key, dtype=np.float64).reshape(-1).copy()
        v = np.asarray(val, dtype=np.float64).reshape(-1).copy()
        self._disk_records.append((k, v))
        self._router.load_context(k, v)

    def clear_context(self, *, explicit_reload: bool = False) -> None:
        self._router.clear_context()
        if explicit_reload:
            for k, v in self._disk_records:
                self._router.load_context(k, v)

    def weight_delta_l2(self) -> float:
        return self._router.weight_delta_l2()

    def forward(self, x: Sequence[float] | np.ndarray) -> np.ndarray:
        return self._router.forward(x)


@dataclass(frozen=True)
class WeberSleepCorridorRead:
    """Exact audit of continuous-grazing Weber ceiling vs. bursty feast-rest `s_gate` escape."""
    max_pay_bus: float
    broke_half_ceiling: bool
    max_b: float
    crossed_quarter_threshold: bool
    max_z_sleep: float
    max_s_gate: float
    w_pain_slow_delta: float
    w_rew_slow_delta: float
    corridor_regime: str

    def to_dict(self) -> dict:
        return asdict(self)


def audit_weber_sleep_corridor(
    pay_bus_series: Sequence[float],
    b_series: Sequence[float],
    z_sleep_series: Sequence[float],
    s_gate_series: Sequence[float],
    *,
    w_pain_slow_delta: float,
    w_rew_slow_delta: float,
) -> WeberSleepCorridorRead:
    """Certify whether an episode remained trapped under the Weber continuous-grazing ceiling
    (`pay_bus < 1/2 => b < 1/4 => s_gate == 0`) or escaped into adult slow consolidation."""
    max_p = float(max(pay_bus_series)) if pay_bus_series else 0.0
    max_b = float(max(b_series)) if b_series else 0.0
    max_z = float(max(z_sleep_series)) if z_sleep_series else 0.0
    max_sg = float(max(s_gate_series)) if s_gate_series else 0.0
    dp = float(abs(w_pain_slow_delta))
    dr = float(abs(w_rew_slow_delta))

    if max_sg <= 1e-8:
        regime = SLEEP_LOCKED_GRAZING
    elif dp > 1e-5:
        regime = SLEEP_ACTIVE_CONSOLIDATING
    else:
        regime = SLEEP_GATE_ACTIVE_NO_PAIN_DISTILL

    return WeberSleepCorridorRead(
        max_pay_bus=max_p,
        broke_half_ceiling=(max_p > 0.5),
        max_b=max_b,
        crossed_quarter_threshold=(max_b > 0.25),
        max_z_sleep=max_z,
        max_s_gate=max_sg,
        w_pain_slow_delta=dp,
        w_rew_slow_delta=dr,
        corridor_regime=regime,
    )


@dataclass(frozen=True)
class EmbodiedWearAndFossilRead:
    """Exact audit of structural wear (`I_int`) vs. fast stock (`b`) and conserved fossilized `EDC`."""
    initial_integrity: float
    post_trauma_integrity: float
    post_awake_feed_b: float
    post_awake_feed_integrity: float
    post_rest_integrity: float
    awake_damage_persisted: bool
    sheltered_rest_restored: bool
    block_mass_conservation_err: float
    fossilized_terrain_l1_delta: float
    fossilized_edc_active: bool

    def to_dict(self) -> dict:
        return asdict(self)


def audit_embodied_wear_and_fossil_edc(
    *,
    initial_integrity: float,
    post_trauma_integrity: float,
    post_awake_feed_b: float,
    post_awake_feed_integrity: float,
    post_rest_integrity: float,
    initial_block_grid: Sequence[Sequence[float]] | np.ndarray,
    final_block_grid: Sequence[Sequence[float]] | np.ndarray,
    initial_carry_block: float = 0.0,
    final_carry_block: float = 0.0,
    mass_tol: float = 1e-10,
) -> EmbodiedWearAndFossilRead:
    """Audit `B1.C5` / `B4.C10` structural wear & restoration alongside `B1.C10` conserved fossil terrain."""
    g0 = np.asarray(initial_block_grid, dtype=np.float64)
    g1 = np.asarray(final_block_grid, dtype=np.float64)
    if g0.shape != g1.shape:
        raise ValueError(f"Block grid shapes differ: {g0.shape} vs {g1.shape}")

    m0 = float(np.sum(g0)) + float(initial_carry_block)
    m1 = float(np.sum(g1)) + float(final_carry_block)
    mass_err = abs(m1 - m0)
    terrain_l1 = float(np.sum(np.abs(g1 - g0)))

    awake_persisted = (post_trauma_integrity < initial_integrity - 1e-4) and (
        post_awake_feed_integrity <= post_trauma_integrity + 1e-4
    )
    rest_restored = post_rest_integrity > post_awake_feed_integrity + 1e-4
    fossil_active = (mass_err <= mass_tol) and (terrain_l1 > 1e-4)

    return EmbodiedWearAndFossilRead(
        initial_integrity=float(initial_integrity),
        post_trauma_integrity=float(post_trauma_integrity),
        post_awake_feed_b=float(post_awake_feed_b),
        post_awake_feed_integrity=float(post_awake_feed_integrity),
        post_rest_integrity=float(post_rest_integrity),
        awake_damage_persisted=bool(awake_persisted),
        sheltered_rest_restored=bool(rest_restored),
        block_mass_conservation_err=mass_err,
        fossilized_terrain_l1_delta=terrain_l1,
        fossilized_edc_active=bool(fossil_active),
    )


__all__ = [
    "ContextClearPersistenceRead",
    "EmbodiedWearAndFossilRead",
    "EpistemicModeRead",
    "ExternalScratchpadReader",
    "FrozenAttentionStriationRouter",
    "MODE_CONTEXT_PINNED_ROUTING",
    "MODE_EXTERNAL_SCRATCHPAD",
    "MODE_FUNCTIONAL_STRIATION",
    "MODE_LATENT_ARCHIVED_MEMORY",
    "MODE_PURE_HAVING",
    "MODE_PURE_READING",
    "MODE_STATIC_COMPILED_WEIGHTS",
    "MODE_TRANSIENT_AUTO_BUFFER",
    "PERSIST_EXTERNAL_STATE",
    "PERSIST_FUNCTIONAL_STRIATION",
    "PERSIST_HAVING",
    "PERSIST_HYBRID",
    "PERSIST_NO_EFFECT",
    "SLEEP_ACTIVE_CONSOLIDATING",
    "SLEEP_GATE_ACTIVE_NO_PAIN_DISTILL",
    "SLEEP_LOCKED_GRAZING",
    "WeberSleepCorridorRead",
    "audit_context_clear_persistence",
    "audit_embodied_wear_and_fossil_edc",
    "audit_weber_sleep_corridor",
    "classify_having_vs_reading_mode",
]
