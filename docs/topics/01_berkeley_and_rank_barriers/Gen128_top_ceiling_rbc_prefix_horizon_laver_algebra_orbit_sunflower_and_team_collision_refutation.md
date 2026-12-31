# Wave 45 Gen-128 — Prefix-Horizon Algebra & Exact Orbit-Sunflower Law on `A_s^*` (`LW-392`, `v2.23.0-gen128`)

**Campaign:** Campaign 4 Round 1 on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`, `No-Berkeley` Call #2 Countable-Ordinal Prefix-Horizon & Orbit-Sunflower Throat).
**Setup:** `TwoMaps` fork `(h, d, e)` at `δ`, `TwinSeries` `s ∈ KW(h, h)^ω`, Ketonen-rank sequence `β_k = kRank_h(s(k))`, `StrictMonoGpair` prefix sequence `ξ_k = sBetaVal(p_low, β, k)`, and Cantor-block countable ordinal set `A_s^* = {γ_k : k < ω} ∈ [τ_0]^ω` where `γ_k = cantorBlock(M, ξ, k)`. Every `q ∈ E_τ(δ) = {q : V_τ ≺ V_τ | crit(q) < δ}` fixes `ω^V` pointwise, so any hit `q(γ_k) = γ_m` forces `q(M) = M`, `m = k`, `q(ξ_k) = ξ_k`, and `∀ j ≤ k, q(γ_j) = γ_j`; moreover `twoMaps_no_rank_seq_fixing` yields `¬ ∀ k < ω, q(β_k) = β_k`.

---

## 1. Downward-Closed Finite Horizon & Exact Orbit `Δ`-System (Sunflower) Law

### Theorem 1.1 (Orbit-Fix Reduction — `t1_orbit_fix_iff_step_fix`)
For every `q : V_τ ≺ V_τ`, `m < ω`, and ordinal `x`:
$$q^{m+1}(x) = x \iff q(x) = x.$$
- *Proof:* `(←)` is immediate by induction on `m`. `(→)` uses ordinal monotonicity `x ≤ q(x) ≤ q^m(q(x)) = q^{m+1}(x) = x` and antisymmetry.

### Theorem 1.2 (Downward-Closed Finite Horizon — `t1_downward_closed_and_horizon`)
For every `q ∈ E_τ(δ)` with survival horizon `N(q) < ω` (`∀ j < N(q), q(γ_j) = γ_j` and `q(γ_{N(q)}) ≠ γ_{N(q)}`):
1. `A_s^* ∩ q(A_s^*)` is downward-closed in `A_s^*`: if `γ_k ∈ q(A_s^*)` and `j ≤ k`, then `q(γ_j) = γ_j`.
2. For all `k < ω`: `γ_k ∈ q(A_s^*) ⟺ k < N(q)`.

### Theorem 1.3 (Exact Orbit Sunflower Law — `t1_exact_orbit_sunflower`)
For all `0 ≤ r_1 < r_2 < ω` (writing `r_2 = r_1 + (d + 1)`):
$$q^{r_1}(A_s^*) \cap q^{r_2}(A_s^*) \;=\; A_s^* \cap q(A_s^*) \;=\; \{\gamma_j : j < N(q)\}.$$
- *Proof:* If `q^{r_1}(γ_{m_1}) = q^{r_1}(q^{d+1}(γ_{m_2}))`, injectivity of `q^{r_1}` gives `γ_{m_1} = q^{d+1}(γ_{m_2})`. The hit rigidity forces `m_2 = m_1`, and Theorem 1.1 gives `q(γ_{m_1}) = γ_{m_1}`, hence `m_1 < N(q)` and `x = γ_{m_1}`. The converse follows immediately from `q(γ_j) = γ_j` for `j < N(q)`.
- Consequently, the petals `T_r(q) := q^r(A_s^*) \ {γ_j : j < N(q)}` (`r < ω`) are **pairwise disjoint**.

---

## 2. Ultra-Metric Composition & Laver Left-Application Horizon Algebra

### Theorem 2.1 (Composition Min-Law — `t1_comp_fix_iff`, `t1_comp_horizon_min`)
For any `q_1, q_2 ∈ E_τ(δ)` with horizons `N_1 = N(q_1)` and `N_2 = N(q_2)`:
- `(q_2 ∘ q_1)(x) = x ⟺ (q_1(x) = x ∧ q_2(x) = x)` (since `x ≤ q_1(x) ≤ q_2(q_1(x)) = x` forces `q_1(x) = x` and hence `q_2(x) = x`).
- `N(q_2 ∘ q_1) = min(N_1, N_2)`.

### Theorem 2.2 (Laver Left-Application Horizon Algebra — `t1_laver_left_app_agreement`, `t1_laver_strict_drop_invariance`, `t1_laver_shifted_fix_when_N1_lt_N2`)
From the Laver identity `q_1(q_2(x)) = (q_1 · q_2)(q_1(x))`:
1. **Common-prefix agreement:** For all `j < min(N_1, N_2)`, `(q_1 · q_2)(γ_j) = γ_j`.
2. **Exact strict-drop invariance (`N_2 < N_1`):** Since `q_1(γ_{N_2}) = γ_{N_2}` and `q_2(γ_{N_2}) ≠ γ_{N_2}`, injectivity of `q_1` gives `q_1(q_2(γ_{N_2})) ≠ q_1(γ_{N_2}) = γ_{N_2}`, so `(q_1 · q_2)(γ_{N_2}) ≠ γ_{N_2}`. Hence **`N(q_1 · q_2) = N(q_2)`**.
3. **Shifted fixed point (`N_1 < N_2`):** Since `q_2(γ_{N_1}) = γ_{N_1}`, `(q_1 · q_2)(q_1(γ_{N_1})) = q_1(γ_{N_1}) > γ_{N_1}`.

---

## 3. Pure-`ZF` Refutation of `TeamOrbitCollisionCountableOrd(δ)`

### Theorem 3.1 (`t1_refute_team_orbit_collision`)
For any finite team `⟨(q_i, N_i) : i < d⟩` of embeddings in `E_τ(δ)` with horizons `N_i = N(q_i)`, let `B := max_{i < d} N_i`. By Theorem 1.3 and strict monotonicity of `⟨γ_k : k < ω⟩`:
$$\forall x \in \bigcup_{i < d} \bigcup_{0 \le r_1 < r_2 < \omega} \bigl(q_i^{r_1}(A_s^*) \cap q_i^{r_2}(A_s^*)\bigr),\qquad x < \gamma_B.$$
Therefore `TeamOrbitCollisionCountableOrd(δ)` (claiming unbounded collision ordinals `≥ γ_b` for all `b < ω` across a finite team's forward orbits) is **refuted unconditionally in pure `ZF`**.

---

## 4. Verification Ledger (`Wave45Gen128Cores.lean`, Lean 4.36.0)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen128RoleACores.olean Gen128RoleACores.lean` | `COMPILE_EXIT=0` |
| `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen128RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`CoreM`, `Wave45Gen128.*`) | `map1: checked=84, bad=0`, `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

To avoid any `propext` / `Quot.sound` leakage from stdlib `Nat.min` / `Nat.max` / `List.mem_map_of_mem`, the file defines pure structural helpers `t1_natMin`, `t1_natMax`, `t1_nat_diff_of_lt`, `t1_nat_lt_or_ge`, `t1_nat_le_total`, and `t1_teamMaxHorizon`, achieving `84/84` declarations with strictly `[]` axioms. Temporary `Gen128RoleACores.olean` is removed after verification per instructions.

### Abstraction Boundary
- `Wave45Gen128Cores.lean` formalizes the pure polymorphic iteration, horizon, sunflower, composition, Laver left-application, and finite-team refutation theorems over an arbitrary `Ord : Type` with zero imports and strictly `[]` axioms.
- Constructing the Call #1 `TwoMaps` fork `(h, d, e)`, `TwinSeries`, `StrictMonoGpair`, `cantorBlock`, proving `Elementary.crit_gt_omega`, hit rigidity `q(γ_m) = γ_k ⇒ m = k ∧ ∀ j ≤ k, q(γ_j) = γ_j`, `twoMaps_no_rank_seq_fixing`, and the Laver identity `q_1(q_2(x)) = (q_1 · q_2)(q_1(x))` remain external to this standalone zero-import Lean kernel file.
