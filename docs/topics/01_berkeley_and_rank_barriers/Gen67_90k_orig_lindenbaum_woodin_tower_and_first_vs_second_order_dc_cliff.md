# Wave 37 Gen-67 Track 3 (`LW-211`): Proper-Class Lindenbaum–Woodin Tower, Critical-Stage `ZF_2 + (< μ_n)-DC_2`, and the First-Order-`DC` vs. Second-Order-`¬DC_2` Cliff at `(V_{θ_*}, ∈)`

## Overview

`LW-211` extends `LW-208` (`ZF + DC + rBC(λ_0)` constructs a transitive set model `(L_{Θ_1}(V_{θ_* + 1}), ∈, j_L)` of `ZF + DC + I_0(θ_*) + ¬AC`) in two directions:

1. **Upward (above `Θ_1`)**: Iterating `η ↦ Θ(V_{η + 2})` yields a strictly increasing proper-class tower `Θ^{(0)} < Θ^{(1)} < …` of heights carrying transitive set models of `ZF + DC + I_0(θ_η) + ¬AC`.
2. **Downward (below `θ_*` and across the `V_{θ_*}` / `V_{θ_* + 1}` boundary)**:
   - Every critical stage `(V_{μ_n}, ∈)` satisfies full second-order `DC_2` under `DC` (and `(< μ_n)-DC_2` under `λ_0-DC`);
   - The Tarski–Vaught elementary union `(V_{θ_*}, ∈) = ⋃_n (V_{μ_n}, ∈)` preserves the entire **first-order** `ZF + DC` schema;
   - **Second-order** `DC_2` fails cataclysmically at `(V_{θ_*}, ∈)` on the explicit stepping relation `t3_stepRel` induced by `⟨μ_n : n < ω⟩`;
   - Moving just one rank higher into `M_* = L_{Θ_1}(V_{θ_* + 1})` absorbs the cofinal stepping chain into `V_{θ_* + 1} \ V_{θ_*} ⊆ M_*` and restores `DC`;
   - Backward contradiction refutes `WO(V_{θ_* + 1})` and `WO(V_{λ_0 + 1})` in `V` via Kunen's `ω`-Jónsson argument.

## Formalization Summary (`Gen67Track3Cores.lean`)

All declarations live in `namespace Wave37Gen67 ... end Wave37Gen67`, with helper definitions and lemmas prefixed with `t3_`. There are **0 imports**, **0 `structure` declarations**, **0 forbidden tactics/principles**, and **all 25 constants** report `[]` axioms under `Lean.collectAxioms`.

### Theorem Map

| # | Lean Theorem Name | Mathematical Content |
|---|---|---|
| 1 | `lindenbaum_theta_of_rank_plus_two_strictly_exceeds_ordinal_and_generates_strictly_increasing_tower` | From the surjection `V_{η + 2} ↠ η + 1` and Lindenbaum's non-surjection at `Θ(V_{η + 2})`, proves `η < Θ(V_{η + 2})` and strict monotonicity of `t3_thetaTower θ0 step`. |
| 2 | `zf_plus_dc_plus_rbc_generates_unbounded_tower_of_transitive_woodin_dc_plus_I0_set_models` | For every ordinal threshold `η_min`, produces `Θ_η > η_min`, `θ_η ≤ λ_0`, and a transitive set model `M_η` of `DC + I_0(θ_η) + ¬AC`. |
| 3 | `dc_in_V_transfers_full_second_order_dc2_into_every_critical_zf2_grothendieck_stage_V_mu_n` | For any arbitrary second-order serial relation `R` on `V_{μ_n}`, `ω-DC` plus critical-point `ω`-bounding yields an `ω`-chain of rank `< β < μ_n`, hence inside `V_{μ_n}`. |
| 4 | `lambda0_dc_transfers_full_second_order_sub_mu_n_dc2_into_every_critical_stage_V_mu_n` | Generalizes Theorem 3 from `Nat` to any index type `Idx` representing `γ < μ_n`, proving full second-order `(< μ_n)-DC_2` at every critical stage `V_{μ_n}` under `λ_0-DC`. |
| 5 | `tarski_vaught_elementary_union_preserves_entire_first_order_zf_plus_dc_schema_at_limit_stage_V_theta_star` | Uses elementary equivalence `sat_Vts φ ↔ sat_Vmu0 φ` to transfer the entire first-order `ZF + DC` schema from `(V_{μ_0}, ∈)` to `(V_{θ_*}, ∈)`. |
| 6 | `second_order_dc2_fails_cataclysmically_at_limit_stage_V_theta_star_via_laver_tower_stepping_relation` | Defines `t3_stepRel lt rk μ x y := ∃ n, rk x < μ n ∧ ¬ (rk y < μ n)`. Proves: (a) seriality on `V_{θ_*}`; (b) by constructive induction on `k` (no `omega`), every `t3_stepRel`-chain satisfies `¬ (rk (f (k + 1)) < μ k)`; (c) hence no such chain has bounded rank below `θ_*` and none exists in `V_{θ_*}`. |
| 7 | `woodin_set_model_M_star_absorbs_cofinal_stepping_chain_and_restores_dc_one_rank_above_V_theta_star` | Combines Theorem 6's refutation inside `V_{θ_*}` with internal `DC` inside `M_* = L_{Θ_1}(V_{θ_* + 1})` to produce a stepping chain `f ∈ M_* \ V_{θ_*}`. |
| 8 | `backward_contradiction_zf_plus_dc_plus_rbc_refutes_well_ordering_of_V_theta_star_plus_1` | Shows via Kunen's `ω`-Jónsson argument at `j_P : θ_* → θ_*` (omitting `δ = crit(j_P)`) that `WO(V_{θ_* + 1})` is false in `V`, and therefore `WO(V_{λ_0 + 1})` is false in `V`. |

### Helper Definitions and Lemmas

- `t3_SurjBelow`, `t3_thetaTower`, `t3_IsOmegaJonsson`, `t3_InternalOmegaDC`, `t3_stepRel`
- `t3_natLeOrLt`, `t3_monoLe`, `t3_notLtMono`, `t3_ltMonoUp`

## Verification

1. **Compile**:
   ```bash
   /home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o Gen67Track3Cores.olean Gen67Track3Cores.lean
   ```
   Result: Exit code `0` (`COMPILE_OK`).
2. **Kernel Check (`leanchecker`)**:
   ```bash
   PATH="/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH" LEAN_PATH=$(pwd) leanchecker Gen67Track3Cores
   ```
   Result: Exit code `0` (`LEANCHECKER_OK`).
3. **Axiom Audit (`Lean.collectAxioms`)**:
   Checked over both `env.constants.map₁` and `env.constants.map₂` for every constant prefixed with `Wave37Gen67`.
   Result: `ALL_CHECKED_ZERO_AXIOMS: 25 constants` — every constant has `[]` axioms.
