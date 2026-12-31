# Wave 45 Gen-129 — Infinite Composition-Semigroup Horizon Ceiling & Laver Left-Application Critical-Point Ejection (`LW-395`, `v2.24.0-gen129`)

**Campaign:** Campaign 4 Round 2 on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`, `No-Berkeley` Call #2 prefix-coded set `A_s^* = {γ_k : k < ω} ∈ [τ_0]^ω` with `γ_k > h > δ`).
**Builds on:** `Wave 45 Gen-128` (`LW-392`..`LW-394`: finite-horizon downward closure, Exact Orbit Sunflower Law, composition min-law, Laver left-application agreement, and finite-team refutation of `TeamOrbitCollisionCountableOrd(δ)`).

---

## 1. Infinite Composition-Semigroup Horizon Ceiling & Refutation of `FiniteTeamSemigroupCountableOrd(δ)`

Let `F = [(q_0, N_0), ..., (q_{d-1}, N_{d-1})]` be any finite generator team in `E_τ(δ)` with horizons `N_i = N(q_i)`, and let `B := max_{i < d} N_i = t1_teamMaxHorizon F`. Define the nonempty word evaluator:
$$\mathrm{evalWord}(q_0, []) := q_0, \qquad \mathrm{evalWord}(q_0, q :: qs) := q \circ \mathrm{evalWord}(q_0, qs).$$

### Theorem 1.1 (Multi-Step Word Fixed-Point Collapse — `t1_word_fix_iff_all_fix`)
If `q_0` and every `q ∈ qs` satisfy `∀ x, x ≤ q(x)` under an antisymmetric order `≤`:
$$\mathrm{evalWord}(q_0, qs)(x) = x \iff \bigl(q_0(x) = x \;\wedge\; \forall q \in qs,\; q(x) = x\bigr).$$
- *Proof:* By structural induction on `qs`. For `q :: qs`, letting `y := evalWord(q_0, qs)(x)`, monotonicity yields `x ≤ y ≤ q(y) = x`, so antisymmetry forces `y = x` and hence `q(x) = x`; applying the induction hypothesis to `y = x` yields `q_0(x) = x` and `∀ q' ∈ qs, q'(x) = x`. The converse is immediate.

### Theorem 1.2 (Semigroup Horizon Ceiling — `t1_semigroup_word_collision_bounded`, `t1_refute_finite_team_semigroup_countable_ord`)
For **every** nonempty composition word `w = evalWord(p_0.1, fsts(ps)) ∈ ⟨F⟩_∘` (`p_0 ∈ F`, `∀ p ∈ ps, p ∈ F`) and **every** distinct forward-orbit pair `0 ≤ r_1 < r_2 < ω`:
- If `x ∈ w^{r_1}(A_s^*) ∩ w^{r_2}(A_s^*)`, writing `r_2 = r_1 + (d + 1)`, injectivity of `w^{r_1}` gives `γ_{m_1} = w^{d+1}(γ_{m_2})`.
- Hit rigidity gives `m_2 = m_1`, and `t1_orbit_fix_iff_step_fix` gives `w(γ_{m_1}) = γ_{m_1}`.
- By Theorem 1.1, `p_0.1(γ_{m_1}) = γ_{m_1}`, so `m_1 < p_0.2 ≤ B` and `x = γ_{m_1} < γ_B`.

Therefore **no** word in the entire infinite composition semigroup `⟨F⟩_∘` can produce a forward-orbit collision `≥ γ_B`, unconditionally refuting `FiniteTeamSemigroupCountableOrd(δ)` in pure `ZF`.

---

## 2. Offensive Probe: Laver Left-Application Jumps vs. Critical-Point Ejection Out of `E_τ(δ)`

To attempt to jump the horizon `N(q_1 · q_2)` strictly above `max(N(q_1), N(q_2))` using Laver left-application (`∀ x, q_1(q_2(x)) = (q_1 · q_2)(q_1(x))`), one looks for a preimage `α` with `q_1(α) = γ_k` and `q_2(α) = α`:

### Lemma 2.1 (Jump Mechanism — `t1_laver_jump_mechanism`)
If `q_1(α) = γ_k` and `q_2(α) = α`, then `(q_1 · q_2)(γ_k) = (q_1 · q_2)(q_1(α)) = q_1(q_2(α)) = q_1(α) = γ_k`.

### Theorem 2.2 (`δ`-Fixing Preimage Floor — `t1_laver_preimage_above_delta_when_delta_fixed`)
Whenever `q_1(δ) = δ` (automatic at `δ = λ_min` by `LW-241`/`LW-316`), `q_1` is order-preserving, `δ < γ_k`, and `q_1(α) = γ_k`:
- If `α ≤ δ`, then `γ_k = q_1(α) ≤ q_1(δ) = δ < γ_k`, contradiction.
- Hence **`δ < α`**: no `q_2 ∈ E_τ(δ)` can fix `α` merely by having `α < crit(q_2) < δ`.

### Theorem 2.3 (Critical-Point Ejection Out of `E_τ(δ)` — `t1_laver_crit_ejection_above_delta`)
Even when `δ < q_1(δ)` permits a sub-`δ` preimage `α < δ` with `q_1(α) = γ_k` (`δ < γ_k`), if `q_2` fixes `α` via `α < crit(q_2)` and `crit(q_1 · q_2) = q_1(crit(q_2))`, strict monotonicity of `q_1` forces:
$$\delta \;<\; \gamma_k \;=\; q_1(\alpha) \;<\; q_1(\mathrm{crit}(q_2)) \;=\; \mathrm{crit}(q_1 \cdot q_2).$$
Hence **`¬ (crit(q_1 · q_2) < δ)`**: `q_1 · q_2` is **strictly ejected out of `E_τ(δ)`**.

---

## 3. Verification Ledger (`Wave45Gen129Cores.lean`, Lean 4.36.0)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen129RoleACores.olean Gen129RoleACores.lean` | `COMPILE_EXIT=0` |
| `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen129RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`CoreM`, `Wave45Gen129.*`) | `map1: checked=75, bad=0`, `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

Temporary `Gen129RoleACores.olean` is removed after verification per instructions.

### Abstraction Boundary
- `Wave45Gen129Cores.lean` formalizes the pure polymorphic word-evaluation, fixed-point collapse, infinite composition-semigroup ceiling, and Laver preimage-floor / critical-point ejection theorems over an arbitrary `Ord : Type` with zero imports and strictly `[]` axioms.
- Constructing the Call #1 `TwoMaps` fork, `A_s^* = {γ_k : k < ω}`, proving hit rigidity `w^{d+1}(γ_m) = γ_k ⇒ m = k`, `q_1(δ) = δ` at `δ = λ_min`, and the Laver identity / critical-point formula `crit(q_1 · q_2) = q_1(crit(q_2))` remain external to this standalone zero-import Lean kernel file.
