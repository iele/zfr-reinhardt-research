# Wave 37 Gen-93 — Track 2 (`LW-288` [130th Original Module Milestone!], `v1.88.0-gen93`)

**Mode:** Fast-Track Zero-Axiom Mode (`极速攻坚模式`) + Backward Contradiction Targeting (`反向反证已知纯ZF定理制造矛盾`)  
**Lean 4 File:** `/working_dir/c_e6d1bf82ed4540cd/Gen93Track2Cores.lean`  
**Namespace:** `Wave37Gen93` (zero imports, zero axioms, all types/helpers/theorems `t2_`-prefixed)

---

## 1. Zero-`DC` Definable Club-Containment (`Club(λ) ∩ B_λ ⊆ U_K`)

Let `C ⊆ λ` be any `W_u`-definable closed unbounded (`Club`) subset of `λ` with `u ∈ V_{κ_{d₀}}`, so `ℓ_2^{(d)}(C) = C` for all `d ≥ d₀`.

**4-Line Constructive Proof (`∀ d ≥ d₀, κ_d ∈ C`):**
1. For any `d ≥ d₀` and `β < κ_d`, let `γ_β^* := min {γ ∈ C : β < γ < λ}` (uniquely `0`-definable from `(C, β)`).
2. Since `ℓ_2^{(d)}(C) = C` and `β < κ_d = crit(ℓ_2^{(d)})` implies `ℓ_2^{(d)}(β) = β`, elementarity yields `ℓ_2^{(d)}(γ_β^*) = γ_β^*`.
3. Since `ℓ_2^{(d)}(γ) > γ` for every `γ ∈ [κ_d, λ)`, `κ_d ≤ γ_β^*` yields a contradiction (`False`), so `β < γ_β^* < κ_d` (`C ∩ κ_d` is unbounded below `κ_d`).
4. Since `C` is closed below `λ` and `ω < κ_d < λ` is a limit ordinal, `κ_d ∈ C` for every `d ≥ d₀` (`C ∈ U_K`).

---

## 2. Choiceless `Θ`-Inaccessibility of `κ_d` & Mahlo-Like `W_u`-Stationarity in `M_2`

For every `d : Nat`, `κ_d = crit(ℓ_2^{(d)})` satisfies (in pure `ZF`, zero `AC`, zero `DC`):
- **(a) Uncountable Limit:** `ω < κ_d`.
- **(b) Choiceless `Θ`-Inaccessibility:** For any `X ∈ V_{κ_d}` and `f : X → κ_d` in `V`, `ℓ_2^{(d)} ↾ V_{κ_d} = id` and `∀ x ∈ X, ℓ_2^{(d)}(f(x)) = f(x)` force `ℓ_2^{(d)}(f) = f`, hence `ℓ_2^{(d)}(sup f(X)) = sup f(X)`. Because `ℓ_2^{(d)}(κ_d) > κ_d`, we have `sup f(X) ≠ κ_d`, so `sup f(X) < κ_d` (thus `κ_d ∈ Reg^V` and no surjection `X ↠ κ_d` exists, giving `Θ(V_δ) ≤ κ_d < λ` for all `δ < κ_d`).
- **Mahlo-Like `W_u`-Stationarity:** Combining Part 1 and Part 2, every `W_u`-definable club `C ⊆ λ` contains `{κ_d : d ≥ d₀}` consisting of uncountable choicelessly `Θ`-inaccessible regulars (`Reg^V ∩ ThetaInacc^V ∩ λ` hits every `V_λ`-definable club cofinally in zero `DC` inside `M_2`).

---

## 3. Lean 4 Theorem Map (`Gen93Track2Cores.lean`)

- **Types & Helpers:** `t2_ClubSys`, `t2_ThetaSys`, `t2_natMax`, `t2_not_le_imp_le`, `t2_natMax_le_left`, `t2_natMax_le_right`.
- **8 Public Theorems:**
  1. `t2_lw288_min_above_fixed` — `ℓ_2^{(d)}(minAbove C β) = minAbove C β` for `d ≥ d₀`, `β < κ_d`.
  2. `t2_lw288_club_unbounded_below_kappa` — `C ∩ κ_d` is unbounded below `κ_d` for all `d ≥ d₀`.
  3. `t2_lw288_club_contains_kappa_tail` — `Club(λ) ∩ B_λ ⊆ U_K`: `∃ d₀, ∀ d ≥ d₀, κ_d ∈ C`.
  4. `t2_lw288_fun_fixed_by_ell` — `ℓ_2^{(d)}(f) = f` and `ℓ_2^{(d)}(sup f(X)) = sup f(X)` for `X ∈ V_{κ_d}`, `f : X → κ_d`.
  5. `t2_lw288_theta_inacc_sup_lt_kappa` — `ω < κ_d` and `sup f(X) < κ_d` for all `X ∈ V_{κ_d}`, `f : X → κ_d`.
  6. `t2_lw288_no_surj_onto_kappa` — no surjection `f : X ↠ κ_d` for `X ∈ V_{κ_d}` (`Θ(V_δ) ≤ κ_d`).
  7. `t2_lw288_mahlo_reg_hits_club_tail` — every `W_u`-definable club contains `{κ_d : d ≥ d₀} ⊆ Reg^V ∩ ThetaInacc^V`.
  8. `t2_lw288_mahlo_stationarity_cofinal` — cofinal Mahlo-like hit above any `β < λ` for every `W_u`-definable club `C ⊆ λ`.

---

## 4. Verification Summary

- **Compiler:** `/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o Gen93Track2Cores.olean Gen93Track2Cores.lean` -> **exit 0 (`LEAN COMPILE OK`)**
- **Axiom Audit (`Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂`):** **`AUDIT map1=55 map2=0 total=55 bad=0`** (`[]` axioms on every declaration in `Wave37Gen93`)
- **Kernel Checker:** `leanchecker Gen93Track2Cores` -> **exit 0 (`LEANCHECKER OK`)**
- **Hygiene:** Zero imports, zero `structure`, zero `omega`/`by_cases`/`Classical`/`funext`/`propext`/`#print axioms`, zero `rw` on `Iff`, zero multi-constructor wildcard matches.
