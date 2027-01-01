# RELIC 2.0 — Book 5, Chapter 1: Minimal Local Dynamics, Charge Calculus, and Graph-Geometric Differentiation

> **Status:** RELIC 2.0 Modernized Canon (`v2.3`, Book 5, Constructive Systems Physics).
> **Upstream Dependencies:** [Book 1 Unified Spec v2.3](../BOOK1_UNIFIED_SPEC.md) (`Ch 1–5`), [Book 2 Unified Spec v2.3](../book2/BOOK2_UNIFIED_SPEC.md) (`Ch 2, Ch 5`), [Book 5 Unified Spec v2.3](BOOK5_UNIFIED_SPEC.md), `Arche / Theia {SimplicialTopologyLaws, ChargeCalculusLaws, CurvatureRevisionLaws, BalancedInhibitionLaws, MemoryRigidityLaws, OneLawSteeringFoundations, OneLawSteeringFoundationsPart2, OneLawSteeringFoundationsPart11, OneLawSteeringFoundationsPart12, OneLawPlinkoResultantAndPositiveCone}`, `arche-dynamics` / `theia-dynamics` verification suite (`Checks 1–5`).

---

## 1.1 Uniform Label-Free Computation Without External Controllers

Conventional digital computers, feedback controllers, and artificial neural networks partition reality into disjoint subsystems: passive state (addressable memory, plant variables, static weights) is read, written, and reset (`memset(0)`) by an external controller or optimizer across discrete episodes. Physical and biological computation—analog and logic networks, autocatalytic reaction webs, developing neural tissue, and multi-agent coalitions—operates without a separate memory bus, an external instruction pointer, or a native state reset.

A **one-law system** models computation directly in that uniform regime: every scalar coordinate evolves under **the exact same local, label-free update equation** across an unbroken trajectory. Functional subsystems—persistent memory cores, self-clearing transmission wires, reversible relational links, and error-correcting loops—arise strictly as dynamical regimes of the state vector and interaction hypergraph.

**Why Triadic ($2$-Simplex) Local Incidence Is Minimal:** Pairwise directed edges ($i \to j$) propagate linear sums—and while a pairwise positive cycle can pin a static all-ones state under clipping—**three-way local products ($z_j z_k \to i$)** are the minimal distinct-member interaction that multiplies two other coordinates at a receiver. That single symmetric product simultaneously realizes bilinear gating, bias-free reversible correlation storage, self-sustaining paired cores, and context-switched signal transfer without assigning fixed algebraic roles to variables.

---

## 1.2 Six Coordinates and One Product Rule: Minimal Acquired Inference

To establish the smallest physical substrate capable of acquiring two independent relationships from experience, composing them across an unobserved link, and reversing its conclusion without resetting state, consider six scalar coordinates $z_0, \dots, z_5 \in [-1, 1]$ initialized to $z(0) = 0$:
- Three **exposed boundary ports** ($A, B, C$, relaxation rate $r_i = 1$) receiving external signals $u_i \in \{-1, 0, +1\}$;
- Three **sheltered interior coordinates** ($H_1, H_2, H_3$, relaxation rate $r_i = 1/32$, external drive $u_i \equiv 0$).

Connect them by three unordered, unweighted triples:

$$E \;=\; \bigl\{\,\{A, B, H_1\},\; \{B, C, H_2\},\; \{A, C, H_3\}\,\bigr\}.$$

At every discrete step, each coordinate sums the products of the other two members in every incident triple, multiplies by gain $g = 1/2$, adds external input $u_i$, clips to $[-1, 1]$, relaxes at rate $r_i$, and quantizes to the nearest multiple of $1/4096$ with ties to even ($Q_{4096}$, eliminating hidden floating-point tail storage):

$$\mathrm{target}_i \;=\; \mathrm{clip}_{[-1,\,1]}\!\Biggl(u_i + g \sum_{\{i,j,k\} \in E} z_j z_k\Biggr), \qquad z_i' \;=\; Q_{4096}\!\bigl(z_i + r_i(\mathrm{target}_i - z_i)\bigr).$$

No rule distinguishes writing from reading or reversal:
- **Paired contact (write):** Driving $(A, B)$ with agreeing signs ($u_A = u_B = \pm 1$) produces $z_A z_B = +1$, nudging $H_1$ upward; opposing signs nudge $H_1$ downward.
- **Single-port query (two-hop read):** Pulsing only $A$ activates $(z_A, H_1)$, whose product $z_A H_1$ drives $B$ on the next step; on the following step, $(z_B, H_2)$ drives $C$.

### 1.2.1 Exact Two-Hop Composition, Zero-Reset Reversal, and Quantization Standstill

Alternating random-carrier paired contacts on $(A, B)$ and $(B, C)$ across `24` rounds (`96` steps) followed by `12` silent steps—**never driving $A$ and $C$ together**—settles the sheltered coordinates to $(H_1, H_2, H_3) = (+336,\, +337,\, 0)$ in units of $1/4096$, with all exposed ports at exact $0$ and the direct shortcut $H_3$ identically $0$ (the `arche-dynamics` / `theia-dynamics` verification suite, Check 1):

| Step | Event | Port $A$ ($1/4096$) | Port $B$ ($1/4096$) | Port $C$ ($1/4096$) | Shortcut $H_3$ |
|---:|---|---:|---:|---:|---:|
| `0` | Quiet rest before query | `0` | `0` | `0` | `0` |
| `1` | Single pulse at $A$ ($u_A = +1$) | `+4096` | `0` | `0` | `0` |
| `2` | First hop ($A \cdot H_1 \to B$) | `0` | `+163` | `0` | `0` |
| `3` | Second hop ($B \cdot H_2 \to C$, + echo to $A$) | `+6` | `0` | **`+6`** | `0` |

Continuing directly from $(+336, +337, 0)$ with **zero state reset** while reversing the $A\text{–}B$ relation ($s_{AB} \mapsto -1$) drives the interior to $(-327, +350, 0)$; the identical $+4096$ pulse at $A$ now produces **`-158`** at $B$ and **`-6`** at $C$.

Because passive relaxation ($r = 1/32$) carries no self-sustaining triangles, two-hop readability separates cleanly from stored sign persistence during extended silence: $C$ drops from `+6` (`+0` extra silent steps) to the `+4` threshold at `+6` steps, falls below threshold to `+3` at `+10` steps, and quantizes to `0` by `+40` steps while $H_1 = +95$ remains positive. By `+200` extra silent steps, $H_1$ locks permanently at **`+16/4096`** because `16 / 32 = 0.5` rounds to `0` under ties-to-even quantization (`dyadicRoundEven_standstill_threshold` in `SimplicialTopologyLaws.lean`). Extending silent multi-hop readability indefinitely requires either triangle overlap (§1.5) or supercritical consolidation (Chapter 3).

---

## 1.3 Two Immediate Mathematical Walls

Even at `3..6` variables, exhaustive enumeration and parity algebra expose two foundational structural walls (bridging directly to [Book 1 Unified Spec v2.3](../BOOK1_UNIFIED_SPEC.md), `Ch 1`):

### 1.3.1 Coordinate Cost of Role Blindness & Environmental Regularity Concealing Defects

Testing all `2,393` unweighted triple subsets over `3, 4, 5` variables (and up to `3` triples at `6` variables, with `3` exposed ports) across all `4` relation sign pairs and both endpoint orientations (`8` trials per mediating port; `24` trials across all $3! = 6$ port permutations; the `arche-dynamics` / `theia-dynamics` verification suite, Check 1):

| Total Variables ($N$) | Graphs Tested | Passes Fixed Middle `1` (`8/8`) | Supports `1` Mediator (`8/24`) | Supports `2` of `3` (`16/24`) | Supports All `3` (`24/24`) |
|---:|---:|---:|---:|---:|---:|
| `3` | `2` | `0` | `0` | `0` | `0` |
| `4` | `16` | `0` | `0` | `0` | `0` |
| `5` | `1,024` | `16` | `24` (`8` per port) | **`12`** (`6` 3-triple + `6` 4-triple) | **`0`** |
| `6` | `1,351` | `42` (`78` periodic) | `72` (`180` periodic) | `18` | **`6` (`24/24`, both schedules)** |

Two sharp constructive laws emerge:
1. **Role-Blindness Coordinate Floor:** Five coordinates (`2` sheltered variables) support at most `2` of `3` mediators (`12` graphs multiplexing one slow variable across two port pairs), with **`0` graphs supporting all `3`**. Full three-port role interchangeability (`24/24`) strictly requires the sixth coordinate $H_3$—even when $H_3 \equiv 0$ throughout a given history where $B$ mediates. Uniform fast ($r = 1$) or uniform slow ($r = 1/8$) controls score `0`.
2. **Regularity Hides Defects; Role Generality Filters Them Out:** Under a strictly periodic carrier `(-1)^{r+p}`, `78` six-variable graphs pass fixed-middle `1`, whereas randomized carrier tapes cut survivors to `42`. All **`36` extra periodic survivors** harbor a rest-violating `{port, mem_1, mem_2}` triple coupling an active memory (`~336/4096`) to an unaddressed memory executing a bounded walk (`|z_4| <= 12/4096` under periodic cancellation, hiding its `0.492 < 0.5`-unit silent leak inside rounding). Demanding complete role interchangeability (`24/24`) eliminates every `{port, mem_1, mem_2}` defect under *both* schedules (`6` survivors), because role permutation forces *both* memories in any parasitic triple to carry `~336`-unit correlations on one permutation, creating a `~13.8`-unit leak (`27×` above rounding).

### 1.3.2 The Simplicial Order Wall (Simultaneous Higher-Order Parity)

When all three ports are driven simultaneously under balanced parity $u_C = s \cdot u_A u_B$ ($s \in \{\pm 1\}$) and later cued simultaneously with $(u_A, u_B)$, the six-variable triadic network scores **`0` passes across `1,024` histories**:
- **Sub-Order Balanced Cancellation (`balancedParity_suborder_zero_sum`, `balancedParity_fullOrder_exact_nonzero`):** Across all $2^k$ parity-constrained sign assignments, every nonempty proper subset $1 \le |S| \le k$ has identically zero product sum, whereas only the full $(k+1)$-port product sums to $s \cdot 2^k \neq 0$.
- **Readout Parity Obstruction:** At quiet rest, simultaneous two-port cueing through triadic interactions drives $C$ by $g(u_B H_2 + u_A H_3)$, an **odd** function of $(u_A, u_B)$ that cannot match the **even** parity target $s \cdot u_A u_B$ for any stored interior state. Adding a single `4`-way hyperedge $\{A, B, C, K_{ABC}\}$ supplies the even bilinear readout $g\,u_A u_B K_{ABC}$ and passes all `4/4` parity corners on both polarities.

### 1.3.3 The `k = 1 → 2 → 3` Interaction-Order Spine & The `27/16` Cubic Non-Latching Wall

Once divisive normalization ($y_i = (u_i + g S_i)/(g_L + |u_i| + g D_i)$, Chapter 2) replaces hard clipping, monomial interaction order $k \in \{1, 2, 3\}$ ceases to be an interchangeable degree parameter and splits into three algebraically non-interchangeable physical roles (`OneLawSteeringFoundations.lean`, `OneLawSteeringFoundationsPart2.lean`, `OneLawPlinkoResultantAndPositiveCone.lean`):

1. **`k = 1` (Linear Transport & The Linear No-Free-Lunch Wall):** Controls the dark-origin Jacobian $J(0)$ (`theia_blockTriangular_macroSheet_order1Nilpotency`), yet obeys **`r5_linear_two_hop_shunt_flux_no_free_lunch`**: across any linear relay, upstream denominator shunting *always* requires strictly larger shunt flux than head-on downstream shunting ($X_{\mathrm{up}} = \frac{\mathrm{den}_r}{g_L} X_{\mathrm{down}} > X_{\mathrm{down}}$). Linear chains also compress delay-line contrast (`3.11× -> 1.07×`), erase `m = 8` memory early under reciprocal reader back-load ($6/11 \approx 0.5455$, `r1_read_disturb_phase_boundary_and_quadratic_expansion`), and fail asynchronous clear handshakes (`r15_leaky_brake_skew_leakage_strict_excess`).
2. **`k = 2` (Quadratic Bistable Memory, Supralinear Upstream Flanking & Even-Order Rebound):** Crosses the saddle-node threshold $m > 4 g_L / g = 64/11 \approx 5.818$ (`r0_single_node_k2_exact_saddle_node_roots`, `r0_threshold_three_regimes_reflex_latch_held`) to store dark-persistent latches on $[1/2, 1)$; unlocks **2-hop upstream steering amplification** (`r5_quadratic_two_hop_upstream_amplification_iff`, `r18_quadratic_shortcut_superlinear_rehabilitation_advantage`, shrinking illegal 1-hop edits $\Delta m = 18 \to 7 \le 8$ with `0.0` off-context collateral); expands non-destructive memory readout from $6/11$ to $\sqrt{6/11} \approx 0.7385$ (`r1_read_disturb_phase_boundary_and_quadratic_expansion`); and sharpens delay-line contrast (`3.11× -> 24.14×`, `r6_delay_line_strict_order_preservation`)—while introducing the **Even-Order Rebound Trap** (`r0_even_order_rebound_trap`: slamming an over-negative erase pulse $u = -4$ drives $z_1 = -0.4057 < -z_-$ where $(-0.4057)^2 > 0$ *re-ignites* the positive latch back to `+0.7611`).
3. **`k = 3` (Cubic Non-Latching Wall Turned Into Bystander-Zero Selectivity):** Because $\max_{z > 0} z^2(1 - z) = 4/27$ at $z = 2/3$ (vs. $1/4$ for $k = 2$, an exact $27/16$ factor), **`r0_single_node_k3_cubic_wall_no_latch_le8`** (`r0_canonical_k3_le8_strict_contraction`) proves self-latching requires $g m \ge \frac{27}{4}(g_L + g d_0)$, i.e., $m \ge \frac{108}{11} \approx 9.818 > 8$ at canonical $(11/32, 1/2)$—so **zero single-edge $k = 3, m \le 8$ self-loops can ever parasitically self-latch**. That exact single-node impossibility wall is why `Order-3` interactions are uniquely required at systems scale for self-clearing context-switched policy actions (`r2_context_switch_policy_reversal_and_rest_rule`), bystander-rejecting committed credit (`plinko_order3CommittedCredit_vs_order2BystanderFalseLatch`, `r4_order3_credit_contrast_squaring`, `r34_order3_quadratic_eligibility_selective_tag_window`), runner-up-silencing deliberation stages (Chapter 3), zero-distractor content-addressable attention, dual-rail `Rule-110` universality, and 2-tick self-latched `Horn-SAT` clause ignition (`r51_order3_horn_clause_two_tick_self_latch_full_rail_ignition`; Chapter 2 §2.6). Across ecological and epidemiological networks (`OneLawSteeringFoundationsPart11.lean`, `OneLawSteeringFoundationsPart12.lean`), the same `k = 1 → 2 → 3` split separates `k = 1` transcritical zero-critical-mass contagion (`r47_order1_dyadic_contagion_transcritical_threshold_iff`) and rare-prey Holling Type-II hazard from `k = 2, 3` simplicial critical-mass backward bifurcations (`r47_simplicial_order2_backward_bifurcation_bistability_and_critical_mass`, `r47_simplicial_single_patient_zero_one_tick_global_extinction`) and Holling Type-III prey-refuge keystone permanence (`r49_one_law_exact_holling_type2_type3_functional_response_isomorphism`, `r49_holling_type2_vs_type3_low_density_prey_refuge_dichotomy`; Chapter 5 §5.3).

---

## 1.4 `GF(2)` Port-Sign Charge Calculus, Dead Subspaces, and the Exact Rest Rule

To construct larger bias-free interaction graphs systematically, assign each coordinate $v$ a **port-sign charge** $\mathrm{ch}(v) \subseteq \{0, \dots, N_{\text{exp}}-1\}$—the set of boundary ports whose sign flip negates $v$—with character $\chi_\sigma(v) = \prod_{p \in \mathrm{ch}(v)} \sigma_p$: singleton $\{a\}$ for boundary port $x_a$, pair $\{a, b\}$ for relational link $H_{ab}$, triple $\{a, b, c\}$ for conjunction $K_{abc}$, and $\emptyset$ for neutral energy/arousal scalars $G, I$ (`ChargeCalculusLaws.lean`, `SimplicialTopologyLaws.lean`).

### 1.4.1 Binary Charge Matroid Equivariance

- **Theorem (`chargeParity_equivariance_iff`, `portSignGauge_hyperedgeProduct_equivariance`):** A multiplicative hyperedge $e$ satisfies exact port-sign gauge equivariance $F(\chi_\sigma \odot z,\; \sigma \odot u) = \chi_\sigma \odot F(z, u)$ for all $\sigma \in \{\pm 1\}^{N_{\text{exp}}}$ **if and only if** the XOR of member charges vanishes:

$$\bigoplus_{v \in e} \mathrm{ch}(v) \;=\; \emptyset \pmod 2.$$

Minimal nonempty zero-sum hyperedges are the **circuits of the binary charge matroid**. Over exposed ports $\{x_a\}$ and pair links $\{H_{ab}\}$ up to order `4` (excluding single-activity rest leaks), **exactly four minimal circuit families** exist (`25` total rows at $N_{\text{exp}} = 4$; `65` at $N_{\text{exp}} = 5$; Check 2):

| Circuit Family | Hyperedge Members | Charge XOR | Dynamical Function |
|---|---|---|---|
| **Hopping** | $\{x_a,\, x_b,\, H_{ab}\}$ | $\{a\} \oplus \{b\} \oplus \{a,b\} = \emptyset$ | Writes $x_a x_b \to H_{ab}$ and hops $x_a H_{ab} \to x_b$ |
| **Memory Plaquette** | $\{H_{ab},\, H_{bc},\, H_{ca}\}$ | $\{a,b\} \oplus \{b,c\} \oplus \{c,a\} = \emptyset$ | Consolidates consistent triangles & revises contradictions in silence |
| **Silent Two-Hop Relay** | $\{x_a,\, H_{ab},\, H_{bc},\, x_c\}$ | Pairwise cancellation | Composes $H_{ab} H_{bc}$ across an unexcited middle port in one step |
| **Memory 4-Cycle** | $\{H_{ab},\, H_{bc},\, H_{cd},\, H_{da}\}$ | Pairwise cancellation | Higher-loop relational consistency coupling |
| **Conjunction** *(with triple store)* | $\{x_a,\, x_b,\, x_c,\, K_{abc}\}$ | $\{a\} \oplus \{b\} \oplus \{c\} \oplus \{a,b,c\} = \emptyset$ | Acquires & evaluates simultaneous 3-way parity (§1.3.2) |

### 1.4.2 Dead by Symmetry (Curie / Elitzur Obstruction) and Reachability Traps

- **Theorem (`oneLawStep_evenOverlapFlip_equivariance`, `oneLaw_deadBySymmetry_zeroBirth`, `equivariantFlow_invariantBirth_oddCoordinates_vanish`, `neverDrivenInternalPin_z2Gauge_wakeupObstruction`):** If an undriven coordinate set $S$ ($u_i \equiv 0$ on $S$) meets every hyperedge $e \in E$ in an **even** number of members ($|e \cap S| \equiv 0 \pmod 2$), then starting from $z(0) = 0$, every $i \in S$ stays **identically $0$ forever** under all external input histories.
  - *Undriven boundary pins:* Leaving sensory pin $p$ undriven permanently freezes every internal coordinate odd in $p$ (`0` violations across `3,264` odd keys on a `30`-pin substrate).
  - *Matter-free interior vertices:* Links $H_{0v}, H_{1v}$ to an undriven hidden vertex $v$ coupled solely by $\{H_{01}, H_{0v}, H_{1v}\}$ meet every hyperedge evenly and can **never** wake from zero birth.
  - *Non-symmetry factor-reachability trap & Knaster–Tarski `Horn-SAT` duality:* Even without an even-overlap symmetry set, if every hyperedge incident to an interior memory subset $M$ contains at least two factors in $M$ (e.g., $\{\{x_0, x_2, H_{01}, H_{12}\}, \{x_0, x_1, H_{12}, H_{02}\}, \{H_{01}, H_{12}, H_{02}\}\}$ in Check 2), $M(t) \equiv 0$ forever from $z(0) = 0$. Waking interior structure requires iterative factor-reachability closure — formalized both as a structural pre-flight sanitizer (Chapter 3 §3.5.2) and as a general **clockless positive-cone Knaster–Tarski monotone `Horn-SAT` solver** (`r51_horn_model_async_zero_false_positive_soundness_all_time`, `r51_horn_iter_converges_in_N_steps_to_least_horn_model`, `r51_horn_sat_goal_conflict_decision_iff_on_minimal_model` in `OneLawSteeringFoundationsPart12.lean`, where unprovable cyclic clauses remain trapped at exact `0.0` across all asynchronous schedules while provable definite Horn consequences converge in $\le N$ steps to the unique least model; Chapter 2 §2.6.3).

### 1.4.3 The Exact Rest Rule

- **Theorem (`oneLaw_restRule_exactRest`, `pure_highOrder_simplicial_zero_on_singleActive`):** Partition coordinates into activity variables $X$ and memory variables $M$. If every hyperedge containing a member of $X$ contains **at least two** members of $X$, then $(X = 0,\; M = M_0)$ holds $X' = 0$ instantaneously under $u = 0$ for **every** stored memory state $M_0$. Conversely, any hyperedge with exactly one activity member injects stored memory directly into boundary output during silence. Furthermore, supporting persistent bistable pair-triangle memory without exposed-layer Schur instability strictly forces a **two-tier sheltered interior** (`oneLayerPairTriangle_bistability_implies_exposedSchurInstability`, `shelteredLatch_zeroSilentHeat_breakevenGap_iff`).

---

## 1.5 Graph Geometry, Functional Multiplexing, and the Degree-Rigidity Law

Fixing the local equation completely—even with uniform rate $r_i = 1$ and unit weights $w_e = 1$—changing **only the graph topology** separates permanent memory from self-clearing transmission wires, produces overlapping-role vulnerability laws, and sets exact upper bounds on lifelong revisability.

### 1.5.1 Topology-Only Differentiation (`11` Coordinates, `6` Triples) and Capacity Plateaus

Under $z_i' = \mathrm{clip}_{[-1,1]}(u_i + g \sum_{\{i,j,k\} \in E} z_j z_k)$ at uniform $g = 0.75$ and $r_i = 1$ (the `arche-dynamics` / `theia-dynamics` verification suite, Check 3), the minimal `6`-triple graph

$$E_{11,6} \;=\; \bigl\{\,\{0,1,2\},\; \{0,1,8\},\; \{1,5,6\},\; \{2,6,10\},\; \{3,4,10\},\; \{6,7,9\}\,\bigr\}$$

separates two distinct computational devices purely by triangle overlap:
- **Isolated Single Triple = Self-Clearing Wire ($g < 1$):** Triple $\{6, 7, 9\}$ transmits a brief pulse on pin `7` as $0.75 \cdot X \cdot z_6$ at pin `9` and clears echoes geometrically ($0.75^t \to 0$) with no reset mechanism.
- **Shared-Chord Triangle Pair = Persistent Latch ($2 g^2 > 1$):** Triples $\{0,1,2\}$ and $\{0,1,8\}$ share chord $\{0, 1\}$. Across the bifurcation window $1/\sqrt{2} < g < 1$ ($2 g^2 = 1.125 > 1$), aligned wings clip to $\pm 1$ and sustain memory across $1{,}024+$ silent steps (`256/256` trials under $\pm 0.001$ continuous noise; `recoilGeometry_bifurcation_iff`).

Presenting episode $A$ on $(0, 1)$, waiting `64` silent steps, and presenting episode $B$ on $(3, 4)$ locks spine coordinate `6` to $(s_0 s_1)(s_3 s_4)$ across all `16/16` sign combinations while leaving $A$-only, $B$-only, and reversed $B \to A$ at `0`, with every single triple load-bearing (`6/6` deletions fail).

In continuous `4,096`-step streams over `96`-coordinate uniform random graphs (`512`-graph census), retained states compound new pathways **`2.38×`** faster than they obstruct them (`186` enabled vs. `78` blocked), yet **simultaneous capacity** plateaus at `3.4–4.5` active paths despite `12.31` cumulative turnover. Static modular partitioning raises turnover (`11.47 -> 17.36`) while *lowering* simultaneous capacity (`1.47–2.69`), whereas **dynamic congested-hub budding**—sprouting bypasses around traffic-saturated hubs—nearly doubles simultaneous capacity (`7.64 ± 0.66` vs. `4.07 ± 0.64`, `1.88×`).

### 1.5.2 Functional Multiplexing: Support Undercutting and Second-Order Synthetic Lethality

In self-assembled hypergraphs, a single physical coordinate simultaneously serves distinct algebraic roles (`paired core`, `peripheral support`, `transfer factor`, `port`) across overlapping units (Check 4; generalized dynamically in [Book 2 Ch 5](../book2/Ch05_Multiplexing_Masking_and_Redundancy_Cliffs.md)):
1. **Selective Support Undercutting of Calcified Cores (`Shared Site 3`):** Even with all edge weights equal to `1.0`, triadic peripheral support pins Unit `1`'s core against $\pm 1$ saturation so **`5/5` direct `0.9` opposing shocks rebound `100%`**. Yet omitting Unit `0`'s incoming terms at shared `Site 3` on launch step `1` softens `Site 3` by only `25%` (`-1.00 -> -0.75`) and starves Unit `1` to `0` while Unit `0` survives; post-settlement, severing `Site 3` drops Unit `1`'s loop drive to $0.5625 < 1$ and collapses Unit `1` completely without touching its core directly.
2. **First-Order Saturation Masking & Second-Order Synthetic Lethality (`Shared Site 8`):** When Unit `0` (*transfer factor*) and Unit `1` (*paired core*) each deliver $-1.5$ into `Site 8` (clipping to $-1.0$), omitting *either* unit's incoming terms alone alters **`0` of `11` coordinates across all `64` steps** (`max_diff = 0.0`), while omitting **both** collapses both units to `0` (`second-order contrast = 1.0`). Across `139` dual-passing overlapping pairs, **`35` (`25.2%`)** exhibit complete single-omission masking—failing solely under joint removal.

### 1.5.3 Silent Majority Revision, Non-Inverting Arousal, and Local Degree-Rigidity

Returning to the two-rate charge-table substrate under divisive normalization ($g = 11/32, g_L = 1/2, r_{\text{act}} = 1, r_{\text{mem}} = 1/32$):
- **Silent Plaquette Majority Revision (`CurvatureRevisionLaws.lean`):** Above the degree-gated threshold $k g / g_L > 4$ ($k = n - 2 \ge 6$), triangles $\{H_{ab}, H_{bc}, H_{ca}\}$ form a silent soft majority-logic decoder (`plaquetteField_independent_of_ownLink`, `flippedConfig_plaquetteField_majorityCount`, `flippedConfig_fieldSign_iff_minorityBroken`, `consistentConfig_plaquetteField`): minority errors revert to the consistent sign, majority relabelings complete cleanly, and exact `50/50` ties erase the contradicted port's links to `0`.
- **Self-Terminating Recall via Non-Inverting Arousal (`BalancedInhibitionLaws.lean`):** Pairing an energy-arousal gate $G$ ($\mathrm{Ar} = \sum_a x_a^2 \ge 0$) with an inhibitory familiarity twin $I$ ($|F_s| \le F_a$) enforces a strictly non-negative recall gate (`energyArousal_gateDifference_identity`, `energyArousal_gateNeverInverts`, `twinGatedHop_netSignedInput`):

  $$G - I \;=\; \frac{g\,\mathrm{Ar}\,\bigl(g_L + g(F_a - F_s)\bigr)}{\bigl(g_L + g(\mathrm{Ar} + F_a)\bigr)\bigl(g_L + g F_a\bigr)} \;\ge\; 0,$$

  preventing anti-phase reverberation cycles and clearing small activity cubically ($O(\|x\|^2)$) back to exact `0` within `15–18` steps.
- **Local Degree-Rigidity (`MemoryRigidityLaws.lean`, Check 5; cf. [Book 2 Ch 2](../book2/Ch02_Rigidity_Shielding_and_Plasticity_Corridors.md), `§2.2`):** Complete graphs $K_n$ freeze across three exact thresholds as local triangle degree $k = n - 2$ climbs—$n = 16$ (**episodic duty-cycle freeze** held by `1`-step inter-scene snapback, `max_w = 1.7040 < 1.7087`, tunneling at step `1,286` under unbroken clamp), $n = 17$ (**unconditional infinite-clamp coupled freeze** at $H_{01}^* = +0.5258$ via $F_s < F_a$ gate throttling and bulk stiffening `0.8912 -> 0.9019`), and $n \ge 18$ (**1D uncoupled ceiling freeze** where $w_{\text{crit}} \ge 2.0548 > 2$; `collectiveRelabel_noRestoringFixedPoint`, `collectiveRelabel_restoringFixedPoint`, `noveltyWriteGate_lt_inverseDegree`). Conversely, bounded-degree circulant rings $C_n(1..6)$ ($k \in \{10..5\}$) consolidate identically to `[0.7881..0.6574]` and remain revisable at constant amplitude `4` across $n = 32 \to 512$—establishing bounded local degree as a universal physical law of lifelong adaptability.

---

## Chapter 1 Summary & Theorem Anchors

| Constructive Principle | Formal Lean 4 Backing (`0 sorry`) |
| :--- | :--- |
| Simplicial Order Wall & ties-to-even quantization standstill | `balancedParity_suborder_zero_sum`, `balancedParity_fullOrder_exact_nonzero`, `dyadicRoundEven_standstill_threshold` |
| `k = 1 → 2 → 3` Interaction-Order Spine & `27/16` Cubic Non-Latching Wall | `r5_linear_two_hop_shunt_flux_no_free_lunch`, `r5_quadratic_two_hop_upstream_amplification_iff`, `r0_even_order_rebound_trap`, `r0_single_node_k3_cubic_wall_no_latch_le8`, `plinko_order3CommittedCredit_vs_order2BystanderFalseLatch`, `r47_simplicial_order2_backward_bifurcation_bistability_and_critical_mass`, `r49_one_law_exact_holling_type2_type3_functional_response_isomorphism`, `r51_order3_horn_clause_two_tick_self_latch_full_rail_ignition` |
| `GF(2)` port-sign charge matroid, Curie/Elitzur dead subspaces, Horn reachability & Exact Rest Rule | `chargeParity_equivariance_iff`, `oneLaw_deadBySymmetry_zeroBirth`, `r51_horn_model_async_zero_false_positive_soundness_all_time`, `r51_horn_iter_converges_in_N_steps_to_least_horn_model`, `oneLaw_restRule_exactRest`, `oneLayerPairTriangle_bistability_implies_exposedSchurInstability` |
| Topology-only latch bifurcation & sheltered interior separation | `recoilGeometry_bifurcation_iff`, `shelteredLatch_zeroSilentHeat_breakevenGap_iff`, `divFull_degreeGated_subcritical_bistability` |
| Silent plaquette majority revision & non-inverting `(G, I)` termination | `plaquetteField_independent_of_ownLink`, `flippedConfig_fieldSign_iff_minorityBroken`, `energyArousal_gateDifference_identity`, `energyArousal_gateNeverInverts` |
| Local degree-rigidity freeze thresholds (`K_16..18` vs. `C_n(1..6)`) | `collectiveRelabel_noRestoringFixedPoint`, `collectiveRelabel_restoringFixedPoint`, `noveltyWriteGate_lt_inverseDegree` |
