# Wave 46 Gen-132 — Role A (`LW-404`, `v2.27.0-gen132`)

**Campaign 4 Phase 2 Round 2 · Top-Ceiling C (`ZF + rBC(λ) + DC_ω`)**
**Lean Module:** `lean/standalone_cores/Wave46Gen132Cores.lean` (`namespace Wave46Gen132`, standalone zero imports, `341` lines, `14,102` B)
**Verification:** `lean -DwarningAsError=true` exit `0`, `leanchecker` exit `0`, `Lean.collectAxioms` `map1: checked=38, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`, `NO_FORBIDDEN_TOKENS`

## 1. Main Theorems Proved (`t1_*`)

### 1.1 `ω`-Iterate Range-Core `Core_ω(q_0)` Horizon Lock (`t1_laver_iter_on_range`, `t1_core_hit_nonfix_all_Lr`, `t1_core_hit_locks_monogenic_horizon`)
- Define `L_0 := q_0`, `L_{r+1} := q_0 · L_r`, and `Core_ω(q_0) := ⋂_{r<ω} ran(q_0^r)` (`t1_inCoreOmega`).
- By induction on `r` using the elementary left-application law `(q_0 · e)(q_0(u)) = q_0(e(u))`:
  `L_r(q_0^r(x)) = q_0^r(q_0(x))`.
- If `q_0(y) ≠ y` and `y ∈ Core_ω(q_0)` (with `q_0` injective), then for every `r < ω`, picking `x_r` with `q_0^r(x_r) = y`, the assumption `L_r(y) = y` yields `q_0^r(q_0(x_r)) = q_0^r(x_r)`, so `q_0(x_r) = x_r` and hence `q_0(y) = q_0^r(q_0(x_r)) = y`, contradiction.
- Therefore **a single tail hit** `γ_{k_*} ∈ Core_ω(q_0)` with `q_0(γ_{k_*}) ≠ γ_{k_*}` forces `∀ r < ω, L_r(γ_{k_*}) ≠ γ_{k_*}` and locks every monogenic Laver survival horizon at `N(L_r) ≤ k_*`.

### 1.2 Infinite Composition-Semigroup Horizon Lock (`t1_core_hit_strictly_moves_all_words`, `t1_core_hit_locks_all_word_horizons`)
- Because elementary embeddings on ordinals are non-decreasing (`x ≤ L_r(x)`), `L_r(y) ≠ y` upgrades to strict movement `y < L_r(y)` for every `r < ω`.
- By induction on word length (`t1_evalLaverWord`), **every nonempty finite composition word** `w ∈ ⟨{L_r : r < ω}⟩_∘` over the entire infinite generator family satisfies `y < w(y)`, hence `w(γ_{k_*}) ≠ γ_{k_*}` and `N(w) ≤ k_*`.

### 1.3 Unbounded Monogenic Tower Forces Total Tail `Core_ω(q_0)`-Evacuation (`t1_horizon_gt_evacuates_stage`, `t1_unbounded_monogenic_evacuates_core_omega`)
- For any tail coordinate `k` with `q_0(γ_k) ≠ γ_k`, if `N(L_r) > k`, then `γ_k ∉ ran(q_0^r)`.
- Contrapositively, if `∀ M : Nat, ∃ r : Nat, M < N(L_r)` (`sup_{r<ω} N(L_r) = ω`), then **every** tail coordinate `k ≥ N(q_0)` evacuates `Core_ω(q_0)` at some finite stage `r(k) < ω`, so `γ_k ∉ Core_ω(q_0)` for all `k ≥ N(q_0)`.

### 1.4 Pointwise Non-Uniform Bounded Sub-`λ_min` Definability Pure-`ZF` Refutation (`t1_bounded_def_support_refutation`, `t1_no_uniform_sub_lambda_def_bound`, `t1_unbounded_def_support_sequence`)
- Assume a cofinal critical-point tower `κ_r = crit(L_r)` below `λ_min` (`∀ η < λ_min, ∃ R, η < κ_R`), the elementary-definability invariance interface `DefSupport(x, η)` (no uniform Skolem function, no `DC_ω`), and the finite-survival-horizon barrier `∀ r, ∃ K, L_r(γ_K) ≠ γ_K`.
- Any single uniform bound `η_* < λ_min` with `∀ k, DefSupport(γ_k, η_*)` immediately contradicts `∃ K, L_R(γ_K) ≠ γ_K` once `κ_R > η_*`.
- Assuming upward monotonicity of `DefSupport` in its bound and pointwise supports `η_k < λ_min`, the sequence `⟨η_k : k < ω⟩` must be **cofinal** in `λ_min`.

### 1.5 4-Family Counterexample Filter (`I_0(λ)` Escape)
- Under `I_0(λ)` with `j : L(V_{λ+1}) ≺ L(V_{λ+1})`, the critical sequence `κ_0 < κ_1 < ... ↗ λ` is cofinal in `λ`.
- A countable sequence `⟨γ_k : k < ω⟩` definable in `L(V_{λ+1})` can carry **non-uniform** supports `η_k < λ` with `sup_k η_k = λ` (`η_k ↗ λ` cofinal), so no single uniform bound `η_* < λ` exists. Thus `I_0(λ)` escapes `t1_bounded_def_support_refutation`.
- In contrast, on any putative `ZF + rBC(λ_min)` branch where all `γ_k` are pointwise definable from parameters inside a single `V_{η_*} ∪ {λ_min, δ}` (`η_* < λ_min`), zero `DC` is required to derive `False`.

## 2. Abstraction Boundary & Unverified Hypotheses

- **Kernel-verified in Lean 4 (`[]`):** All algebraic/order/combinatorial deductions above over an abstract type `Ord`, relations `lt`/`le`, left-application operator `app`, embeddings `q0`, `L_r`, and predicate `DefSupport`.
- **External `ZF` / set-theoretic inputs (not formalized in this standalone file):**
  1. Existence of `app` satisfying `(q_0 · e)(q_0(u)) = q_0(e(u))` on elementary embeddings `V_τ ≺ V_τ`.
  2. Elementary-definability invariance: `crit(q) > η ∧ q(λ_min) = λ_min ∧ q(δ) = δ ∧ DefSupport(x, η) ⇒ q(x) = x`.
  3. The finite-survival-horizon barrier (`twoMaps_no_rank_seq_fixing`) for each `L_r ∈ E_τ(λ_min)`.
  4. Cofinality of `κ_r = crit(L_r)` below `λ_min` (and the `I_0(λ)` consistency contrast, as well as `ZFC` / `-2`-shifted `M_0` model facts).
