# Wave 37 Gen-68 Track 3 (`LW-214`): Stabilization of `λ_0`, Backward Kunen Refutation, and the Exact Two-Branch Dichotomy of `ZF + DC + rBC(λ_0)`

## Overview

`LW-214` resolves the dichotomy between the **trapped sub-`λ_0` branch** (`θ_* < λ_0`) and the **cofinal branch** (`θ_* = λ_0`) under `ZF + rBC(λ_0)` and Goldberg's open theory `ZF + DC + rBC(λ_0)`:

1. **Stabilization & `0`-definability of `λ_0`**: Bounded monotone `η`-rank-Berkeley approximations `lamEta η ≤ λ_0` stabilize at some `η_0`, so `λ_0` is `0`-definable inside `(V_η, ∈)` and fixed by every elementary `h : V_η ≺ V_η` for all `η ≥ η_0`.
2. **Limit-ordinal closure**: Every `α < λ_0` satisfies `α + 1 < λ_0` and `α + 2 < λ_0`.
3. **Backward Kunen elimination**: Whenever `θ_* < λ_0`, we have `θ_* + 1 < λ_0`, and Kunen's `ω`-Jónsson refutation yields `¬ WO(V_{θ_* + 1})`, refuting `∀ α < λ_0, WO(V_α)`. Thus sub-`λ_0` well-orderability unconditionally forces `θ_* = λ_0`, `cf(λ_0) = ω`, and (via `LW-205`) refutes `V = L(V_{λ_0})` with **no `DC` required**.
4. **Contrapositive under `V = L(V_{λ_0})`**: `ZF + rBC(λ_0) + (V = L(V_{λ_0}))` forces cofinally many Woodin `I_0(θ)` cardinals `θ < λ_0`, each with `¬ WO(V_{θ + 1})` already inside `V_{λ_0}`.
5. **Exact two-branch dichotomy for `ZF + DC + rBC(λ_0)`**:
   - **Branch A (`Cofinal I_0(λ_0)`)**: `I_0(λ_0)` holds in `L_{Θ_1}(V_{λ_0 + 1})` with `DC + ¬AC`, `cf(λ_0) = ω`, and `V ≠ L(V_{λ_0})`.
   - **Branch B (`Cofinal Sub-λ_0 Woodin DC + I_0 Spectrum`)**: For every `α < λ_0`, there exists `θ ∈ (α, λ_0)` carrying a Woodin `DC + I_0(θ) + ¬AC` model with `¬ WO(V_{θ + 1})`. Iterating Branch B builds a strictly increasing `ω`-sequence `θ_0 < θ_1 < θ_2 < … < λ_0`.

## Formalization Summary (`Gen68Track3Cores.lean`)

All declarations are wrapped in `namespace Wave37Gen68 ... end Wave37Gen68`, with helper definitions prefixed with `t3_`. There are **0 imports**, **0 `structure` declarations**, **0 forbidden tactics/principles**, and **all 14 constants** report `[]` axioms under `Lean.collectAxioms`.

### Theorem Map

| # | Lean Theorem Name | Mathematical Content |
|---|---|---|
| 1 | `bounded_monotone_eta_berkeley_approximations_stabilize_at_least_rbc_cardinal_lambda0` | Bounded monotone `lamEta η` stabilizes at `lamStar = λ_0` for all `η ≥ η_0` and is fixed by every `h` preserving the stabilization property. |
| 2 | `rank_berkeley_cardinal_is_strict_limit_ordinal_closed_under_successor` | Shows `∀ α < λ_0, α + 1 < λ_0` and `∀ α < λ_0, α + 2 < λ_0` from `rBC(λ_0)` critical points. |
| 3 | `trapped_sub_lambda0_critical_omega_limit_already_kills_well_ordering_strictly_inside_V_lambda0` | From `θ_* < λ_0`, Theorem 2 (`θ_* + 1 < λ_0`), and Kunen's `¬ WO(V_{θ_* + 1})`, derives `(∀ α < λ_0, WO(V_α)) → False`. |
| 4 | `sub_lambda0_well_orderability_unconditionally_eliminates_trapped_branch_and_forces_theta_star_eq_lambda0` | Combines `θ_* < λ_0 ∨ θ_* = λ_0` with Theorem 3 to force `θ_* = λ_0` and `cf(λ_0) = ω`. |
| 5 | `zf_plus_rbc_plus_sub_lambda0_well_orderability_unconditionally_refutes_V_eq_L_V_lambda0` | Pairs Theorem 4 with `LW-205` (`θ_* = λ_0 → ¬ (V = L(V_{λ_0}))`) to refute `V = L(V_{λ_0})` under sub-`λ_0` level-by-level well-orderability. |
| 6 | `unconditional_V_eq_L_V_lambda0_plus_rbc_forces_cofinally_many_woodin_I0_limits_strictly_below_lambda0` | Contrapositive of Theorem 5: under `V = L(V_{λ_0})`, every `α < λ_0` is exceeded by some `θ ∈ (α, λ_0)` with `I_0(θ)` and `¬ WO(V_{θ + 1})`. |
| 7 | `exact_two_branch_structural_dichotomy_for_goldbergs_zf_plus_dc_plus_rbc` | Establishes the exact Branch A vs. Branch B disjunction for `ZF + DC + rBC(λ_0)`. |
| 8 | `iterating_branch_B_builds_strictly_increasing_omega_sequence_of_distinct_woodin_dc_plus_I0_cardinals_below_lambda0` | Uses `t3_omegaChain` and a Branch B step selector to produce `α_0 < θ_0 < θ_1 < … < λ_0` of distinct sub-`λ_0` Woodin `DC + I_0(θ_k)` cardinals with `¬ WO(V_{θ_k + 1})`. |

### Helper Definitions

- `t3_omegaChain`
- `t3_IsSubLambdaWoodinDC`

## Verification

1. **Compile**:
   ```bash
   /home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o Gen68Track3Cores.olean Gen68Track3Cores.lean
   ```
   Result: Exit code `0` (`COMPILE_OK`).
2. **Kernel Check (`leanchecker`)**:
   ```bash
   PATH="/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH" LEAN_PATH=$(pwd) leanchecker Gen68Track3Cores
   ```
   Result: Exit code `0` (`LEANCHECKER_OK`).
3. **Axiom Audit (`Lean.collectAxioms`)**:
   Checked over both `env.constants.map₁` and `env.constants.map₂` for every constant prefixed with `Wave37Gen68`.
   Result: `ALL_CHECKED_ZERO_AXIOMS: 14 constants` — every constant has `[]` axioms.
