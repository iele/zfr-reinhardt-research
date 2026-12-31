# Wave 37 Gen-96 — Track 2 (`LW-297`, `v1.91.0-gen96`)

**Mode:** Fast-Track Zero-Axiom Mode (`极速攻坚模式`) + Backward Contradiction Targeting (`反向反证已知纯ZF定理制造矛盾`)  
**Lean 4 File:** `/working_dir/c_e6d1bf82ed4540cd/Gen96Track2Cores.lean`  
**Namespace:** `Wave37Gen96` (zero imports, zero axioms, all types/helpers/theorems `t2_`-prefixed)

---

## 1. Off-Spine Critical-Point Interleaving via `u_k = (ℓ_2^{(1)})^k(ℓ_2)`

Inside Track 2 (`ZF + (V_{λ+3} ≺ V_{λ+3})` / `M_2`), flat pairing `Γ_flat ∈ V_{λ+3}` closes the left-distributive shelf `A_{ℓ_2}` with `g_1 = ℓ_2 ⋆ ℓ_2 = ℓ_2^{(1)}` and `u_k = (g_1)^k(ℓ_2)` (`k ≥ 1`). Using `(g_1)^k(κ_0) = κ_0`, `(g_1)^k(κ_{m+1}) = κ_{m+1+k}`, `ℓ_2(κ_n) = κ_{n+1}`, and elementarity `u_k((g_1)^k(α)) = (g_1)^k(ℓ_2(α))`:
- **(a) Exact Spine Action:** `u_k(κ_0) = κ_{k+1}`, and for every `n = m + 1 + k ≥ k + 1`, `u_k(κ_n) = κ_{n+1}`.
- **(b) Strict Interleaving Bounds:** Strict monotonicity of `u_k` applied to `κ_0 < κ_m < κ_{k+1}` (`1 ≤ m ≤ k`) forces **`κ_{k+1} < u_k(κ_m) < κ_{k+2}`**.
- **(c) Off-Spine Exclusion:** Since `K = {κ_j : j < ω}` is strictly increasing and has no element strictly between `κ_{k+1}` and `κ_{k+2}`, every `μ_{k,m} = u_k(κ_m)` (`1 ≤ m ≤ k`) satisfies **`μ_{k,m} ∉ K`**, while `μ_{k,m} = crit(u_k ⋆ ℓ_2^{(m)})` is still a critical point of an internal embedding of `V_{λ+2}`.

---

## 2. Signed-Cocycle Cancellation (`k - (k + 1) = -1`) on `u_k(K)`

- `u_k(K) ⊈ K` for every `k = c + 1 ≥ 1` (witnessed by `u_k(κ_1) ∈ u_k(K) \ K`), explaining why `[K]_fin` lives in `P(λ)` rather than `P(K)`.
- Exact decomposition: `u_k(K) \ K = {u_k(κ_1), ..., u_k(κ_k)}` (size `k`), `K \ u_k(K) = {κ_0, ..., κ_k}` (size `k + 1`), total `|u_k(K) Δ K| = k + (k + 1) = 2k + 1 < ω`.
- In cyclic modular arithmetic on `Fin (d + 2)` (`q = d + 2 ≥ 2`, zero `Nat.mod`), `k` applications of `t2_modSucc d` followed by `k + 1` applications of `t2_modPred d` cancel identically to **`t2_modPred d`** (`Δ_K(u_k(K)) = -1 mod q`).

---

## 3. Lean 4 Theorem Map (`Gen96Track2Cores.lean`)

- **Types & Helpers:** `t2_ShelfSys`, `t2_not_le_imp_gt`, `t2_kappa_eq_or_lt`, `t2_modSucc`, `t2_modPred`, `t2_iter`, `t2_not_lt_imp_ge`, `t2_iter_succ_inner`.
- **8 Public Theorems:**
  1. `t2_lw297_uk_kappa_zero` — `u_k(κ_0) = κ_{k+1}`.
  2. `t2_lw297_uk_kappa_spine` — `u_k(κ_{m+1+k}) = κ_{m+1+k+1}`.
  3. `t2_lw297_interleaving_bounds` — `κ_{k+1} < u_k(κ_m) < κ_{k+2}` for `1 ≤ m ≤ k`.
  4. `t2_lw297_off_spine_not_in_K` — `u_k(κ_m) ≠ κ_j` for all `j : Nat` (`1 ≤ m ≤ k`).
  5. `t2_lw297_uk_K_not_subset_K` — `u_{c+1}(K) ⊈ K`.
  6. `t2_lw297_sym_diff_card` — `k + (k + 1) = (k + k) + 1`.
  7. `t2_lw297_mod_succ_pred_cancel` — two-sided inverse cancellation on `Fin (d + 2)`.
  8. `t2_lw297_cocycle_shift_minus_one` — `k` steps of `t2_modSucc d` + `k + 1` steps of `t2_modPred d` = `t2_modPred d`.

---

## 4. Verification Summary

- **Compiler:** `/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o Gen96Track2Cores.olean Gen96Track2Cores.lean` -> **exit 0 (`LEAN COMPILE OK`)**
- **Axiom Audit (`Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂`):** **`AUDIT map1=52 map2=0 total=52 bad=0`** (`[]` axioms on every declaration in `Wave37Gen96`)
- **Kernel Checker:** `leanchecker Gen96Track2Cores` -> **exit 0 (`LEANCHECKER OK`)**
- **Hygiene:** Zero imports, zero `structure`, zero `omega`/`by_cases`/`Classical`/`funext`/`propext`/`Nat.mod`/`#print axioms`, zero `rw` on `Iff`, zero multi-constructor wildcard matches.
