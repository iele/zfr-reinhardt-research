# Wave 37 Gen-94 — Track 1 (`LW-290`, `v1.89.0-gen94`, 290th Live Structural Lemma Milestone)

**Mode:** Fast-Track Zero-Axiom (`[]`) + Backward Contradiction Targeting  
**Standalone Lean File:** `/working_dir/c_6705a5668959e9be/Gen94Track1Cores.lean`  
**Toolchain:** Lean `4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`)  
**Namespace:** `Wave37Gen94` (zero imports, zero `structure`, zero `Classical`/`propext`/`funext`/`omega`/`by_cases`)

## Mathematical Results (`LW-290`)

### 1. 4-Line Zero-`DC` Fodor Pressing-Down Theorem on `B_λ`

- **`t1_fodor_constant_tail`:** Let `κ : Nat → Nat` be strictly increasing, `S : Nat → Bool` satisfy `∀ d ≥ d₀, S (κ d) = true`, and `f : Nat → Nat` be regressive on `S` (`∀ α, S α = true → f α < α`) and Laver-stabilized from `d₀` (`∀ d ≥ d₀, ∀ ξ < κ d, f (κ d) = ξ → f (κ (d + 1)) = ξ`). Setting `ξ_* := f (κ d₀)`, we have `ξ_* < κ d₀`, and by induction on `d ≥ d₀`, `ξ_* < κ d₀ ≤ κ k`, so `f (κ k) = ξ_* → f (κ (k + 1)) = ξ_*`. Thus `f` is identically constant `= ξ_*` on `{κ d : d ≥ d₀}`.
- **`t1_fodor_uk_fiber`:** Immediate corollary: `U_K κ (fun α => Bool.and (S α) (t1_eqBool (f α) ξ_*))`.

### 2. Anti-Solovay Partition Collapse on `B_λ` & Expulsion of `f_step` from `OD(V_λ)`

- **`t1_uk_not_two_disjoint`:** Two pointwise-disjoint predicates `A, B` cannot both lie in `U_K κ` (witnessed at `d := d₁ + d₂`).
- **`t1_anti_solovay_collapse`:** For any pairwise-disjoint partition `part : Nat → Nat → Bool` with a Laver-stabilized regressive selector `idxOf` from `d₀` (`part (idxOf (κ d)) (κ d) = true` and `idxOf (κ d) < κ d`), `ξ_* := idxOf (κ d₀) < κ d₀` is the **unique** index with `U_K κ (part ξ_*)`, and `∀ ξ ≠ ξ_*, ¬ U_K κ (part ξ)`.
- **`t1_fstep_regressive` & `t1_fstep_injective`:** For strictly increasing `κ`, the critical predecessor map `f_step(κ_{d+1}) = κ_d` is strictly regressive (`κ d < κ (d + 1)`) and injective (`κ d₁ = κ d₂ → d₁ = d₂`).
- **`t1_fstep_not_od_vlambda`:** If any Laver-stabilized map `f` from `d₁ := d₀ + 1` agreed with `f_step(κ_{d+1}) = κ_d` for all `d ≥ d₀`, then `f` is constant `= κ d₀` on `{κ d : d ≥ d₁}`, forcing `κ (d₀ + 1) = f (κ (d₀ + 2)) = κ d₀`, contradicting `κ d₀ < κ (d₀ + 1)`. Hence `f_step ∉ OD(V_λ)`.
- **`t1_no_od_strict_regressive_on_tail`:** General sharp expulsion: no Laver-stabilized map `f` on `S` (positive from `d₀`) can be both regressive on `S` and injective on `{κ d : d ≥ d₀}`.

## Public `t1_`-Prefixed Theorems (8 Total)

| # | Theorem Name | Statement Summary |
|---|--------------|-------------------|
| 1 | `Wave37Gen94.t1_fodor_constant_tail` | `∃ ξ_* < κ d₀, ∀ d ≥ d₀, f (κ d) = ξ_*` |
| 2 | `Wave37Gen94.t1_fodor_uk_fiber` | `∃ ξ_* < κ d₀, U_K κ (λ α => S α && eqBool (f α) ξ_*)` |
| 3 | `Wave37Gen94.t1_uk_not_two_disjoint` | Pointwise-disjoint `A, B` cannot both lie in `U_K κ` |
| 4 | `Wave37Gen94.t1_anti_solovay_collapse` | Unique `ξ_* < κ d₀` with `U_K κ (part ξ_*)`; `¬ U_K κ (part ξ)` for all `ξ ≠ ξ_*` |
| 5 | `Wave37Gen94.t1_fstep_regressive` | `∀ d, κ d < κ (d + 1)` |
| 6 | `Wave37Gen94.t1_fstep_injective` | `∀ d₁ d₂, κ d₁ = κ d₂ → d₁ = d₂` |
| 7 | `Wave37Gen94.t1_fstep_not_od_vlambda` | Stabilized `f` agreeing with `f_step(κ_{d+1}) = κ_d` derives `False` |
| 8 | `Wave37Gen94.t1_no_od_strict_regressive_on_tail` | No stabilized regressive map is injective on `{κ d : d ≥ d₀}` |

## Verification Summary

- `lean -DwarningAsError=true Gen94Track1Cores.lean`: **exit `0`**, zero warnings, zero errors.
- `lean -DwarningAsError=true -o Gen94Track1Cores.olean Gen94Track1Cores.lean`: **exit `0`**.
- `leanchecker Gen94Track1Cores`: **exit `0`** (`LEANCHECKER_EXIT=0`).
- `Lean.collectAxioms` audit across both `env.constants.map₁` and `env.constants.map₂`:
  - `map₁: checked=19, bad=0`
  - `map₂: checked=0, bad=0`
  - `TOTAL: checked=19, bad=0` (axiom list `[]` on every declaration).
- Forbidden-token grep (`structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`, `Nat.mod`, `Nat.mul_add`, `Nat.add_mul`, `Nat.right_distrib`, `Nat.le_step`, `import`, `#print axioms`): **0 code matches** (1 mention only inside a comment).

## Scope / Abstraction Boundary

`Gen94Track1Cores.lean` formalizes the combinatorial/algebraic ZF core deductions in standalone Lean `4.36.0` over `κ : Nat → Nat` and `Bool`-valued predicates without importing Mathlib or constructing the full cumulative hierarchy `V_λ` or Woodin-style elementary embeddings `j_{(d)}`. It constructively verifies (axiom list `[]`, zero `DC`/`AC`/`UF(ω)`) every deduction from the Laver-stabilization and regressiveness hypotheses.
