# 65th Adversarial Audit Report (`LW-405` · Wave 46 Gen-132 · Role B)

- **Campaign / Wave:** Campaign 4 Phase 2 Round 2 — Top-Ceiling C (`ZF + rBC(λ) + DC_ω`) at `VerifyProtoBerkeley` Call #2's `A_s^* = {γ_k : k < ω}`
- **Module:** `lean/standalone_cores/Wave46Gen132Cores.lean` (`482` lines, `namespace Wave46Gen132`, zero imports, all `t2_`-prefixed)
- **Verification:** `lean -DwarningAsError=true` → `COMPILE OK`; `Lean.collectAxioms` (`env.constants.map₁` & `map₂`) → `AUDIT map1=165 map2=0 total=165 bad=0`; `leanchecker Gen132RoleBCores` → `LEANCHECKER OK`

---

## Audit Target 1 — Refuting the Cofinal Pointwise Sub-`λ_min` Support Over-Claim (`η_k ↗ λ_min`)

- **Prosecuted Over-Claim:** *"Because bounded non-uniform sub-`λ_min` definability (`∃ η_* < λ_min, ∀ k, γ_k ∈ Def(V_τ, V_{η_*} ∪ {λ_min})`) refutes via `twoMaps_no_rank_seq_fixing`, pointwise sub-`λ_min` definability (`∀ k, ∃ η_k < λ_min, γ_k ∈ Def(V_τ, V_{η_k} ∪ {λ_min})` with `η_k ↗ λ_min`) must also contradict `twoMaps_no_rank_seq_fixing` via the monogenic Laver tower `L_r`."*
- **Verdict:** **FALSE (refuted constructively).** Pointwise cofinal support `η_k < κ_{k+1} ↗ λ_min` is 100% consistent with every individual `L_r` having strictly finite survival horizon `N(L_r) = r < ω`.
- **Constructive Countermodel (`t2_Dom = Nat × Nat`, lexicographic `ω²`):**
  - Strictly increasing sequence `γ_k := t2_gamma k = (k, 0)` (`t2_gamma_strictMono`).
  - Base generator `q_0 := t2_q0 = (a, b) ↦ (a + 1, b)` (`t2_shift 0`), strictly monotone (`t2_q0_strictMono`), with `q_0^r(a, b) = (a + r, b)` (`t2_q0_iter_eq`).
  - Critical-point shift family `t2_shift r (a, b) := (if a < r then a else a + 1, b)`, strictly monotone for every `r` (`t2_shift_strictMono`).
  - Binary Laver application on indices `t2_appNat s r := t2_shiftNat s r`, left-strictly monotone (`t2_appNat_left_strictMono`), satisfying exact conjugation `t2_shiftNat (t2_appNat s r) (t2_shiftNat s a) = t2_shiftNat s (t2_shiftNat r a)` for all `s ≤ r` (`t2_shiftNat_conj_of_le`), yielding:
    - `L_{r+1}(q_0(x)) = q_0(L_r(x))` (`t2_shift_q0_conj`),
    - `L_r(q_0^r(x)) = q_0^r(q_0(x))` (`t2_tower_monogenic_conj`).
- **Exact Target 1 Witnesses:**
  1. **Finite Horizon `N(L_r) = r`:** `∀ k < r, L_r(γ_k) = γ_k` (`t2_shift_fixes_below`) and `∀ k ≥ r, γ_k < L_r(γ_k)` (`t2_shift_moves_at_or_above`).
  2. **Stage-by-Stage Stabilization (`η_k < κ_{k+1} ↗ λ_min`):** `∀ r > k, L_r(γ_k) = γ_k` (`t2_gamma_fixed_from_next`).
  3. **`Core_ω(q_0)`-Evacuation:** `∀ k, γ_k ∈ ran(q_0^k) \ ran(q_0^{k+1})` (`t2_gamma_in_ran_q0_iter`, `t2_gamma_not_in_ran_q0_iter_succ`).
  4. **Unbounded Supremum:** `sup_{r < ω} N(L_r) = ∞` (`t2_tower_horizon_unbounded`).

- **Sharpness Note on `s > r`:** In `t2_shiftNat_conj_of_le`, Case `r ≤ a = s - 1` fails when `s > r` because `s` is a finite successor ordinal (`(s - 1) + 1 = s`) in `Nat`, not a limit ordinal like `crit(j_s)`. Restricting to `s ≤ r` (in particular `s = 0` for `q_0` and the entire monogenic tower `L_r`) gives the exact identity globally on all `x : t2_Dom`.

---

## Audit Target 2 — `⟨q_0⟩_∘` vs. `⟨q_0⟩_{(∘, ·)}` Separation & Pointwise Finite-Horizon Persistence

- **Syntax & Literal Semantics:**
  - `t2_LCExpr` (`gen | comp e1 e2 | laver e1 e2`), evaluated by `t2_eval e (a, b) = (t2_evalNat e a, b)` with `t2_eval (comp e1 e2) x = t2_eval e1 (t2_eval e2 x)` (`t2_eval_comp_eq`).
  - Exact horizon `t2_horizon`: `0` on `gen`, `t2_min (t2_horizon e1) (t2_horizon e2)` on `comp`, and `t2_evalNat e1 (t2_horizon e2)` on `laver` (using custom `propext`-free `t2_min`).
  - Every `t2_eval e` is inflationary (`t2_evalNat_le_self`) and strictly monotone (`t2_eval_strictMono`).
- **Three-Way Separation (`t2_gen132_roleB_master_synthesis`):**
  1. **Pure-Composition Ceiling (`⟨q_0⟩_∘`):** `t2_noLaver e = true → t2_horizon e = 0` (`t2_noLaver_horizon_zero`) — consistent with `LW-396` (`Gen-129`), `sup_{w ∈ ⟨q_0⟩_∘} N(w) = 0`.
  2. **1-Generator `(∘, ·)` Unboundedness (`⟨q_0⟩_{(∘, ·)}`):** The tower `t2_L 0 = gen`, `t2_L (r+1) = laver gen (t2_L r)` satisfies `t2_horizon (t2_L r) = r` (`t2_L_horizon`) and `t2_eval (t2_L r) x = t2_shift r x` (`t2_L_eval_eq_shift`), proving `∀ M, ∃ e : t2_LCExpr, M ≤ t2_horizon e` (`t2_LC_horizon_unbounded`).
  3. **Pointwise Finite-Horizon Persistence:** For every single term `e : t2_LCExpr`, `t2_horizon e < ω` is strictly finite and exact (`t2_pointwise_finite_horizon_persistence`): `∀ k < N, eval e γ_k = γ_k` and `∀ k ≥ N, γ_k < eval e γ_k`. Closing a single generator under `(∘, ·)` lifts the *supremum* from `0` to `∞` without producing any single term of horizon `∞`.
