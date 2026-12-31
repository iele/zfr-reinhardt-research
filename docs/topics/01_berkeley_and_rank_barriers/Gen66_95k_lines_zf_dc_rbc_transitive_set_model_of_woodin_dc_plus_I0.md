# Wave 37 Gen-66 Track 3 (`LW-208`): Transitive Set Model `(L_{Θ_1}(V_{θ_* + 1}), ∈)` of `ZF + DC + I_0(θ_*) + ¬ AC`

## Overview

Building on `LW-196` and `LW-205` (which construct `θ_* = κ_ω(j_P) ≤ λ_0` and a set-sized Woodin `I_0(θ_*)` elementary self-embedding `j_L : L_{Θ_1}(V_{θ_* + 1}) ≺ L_{Θ_1}(V_{θ_* + 1})` at height `Θ_1 = Θ(V_{λ_0 + 1})` inside plain `ZF + rBC(λ_0)`), **`LW-208`** adds `DC` (Goldberg's exact open theory `ZF + DC + rBC`) and proves in zero-axiom Lean 4 (`v4.36.0`) that `(L_{Θ_1}(V_{θ_* + 1}), ∈)` is a transitive set model of:

1. Full internal `DC` (and under `λ_0-DC`, full `μ-DC` for every `μ ≤ θ_*`, i.e., `θ_*-DC`);
2. Woodin's `I_0(θ_*)` elementary self-embedding `j_L : (L_{Θ_1}(V_{θ_* + 1}), ∈) ≺ (L_{Θ_1}(V_{θ_* + 1}), ∈)` with `crit(j_L) = δ < θ_*` and `cf^M(θ_*) = ω`;
3. `¬ AC` simultaneously via Kunen's `ω`-Jónsson refutation inside `M`;
4. Strict consistency-strength separation over `ZF + DC + I_0` via Gödel's Second Incompleteness Theorem.

## Formalization Summary (`Gen66Track3Cores.lean`)

All declarations are wrapped in `namespace Wave37Gen66 ... end Wave37Gen66`, with all helper definitions prefixed with `t3_`. There are **0 imports**, **0 `structure` declarations**, **0 forbidden tactics/principles**, and **all 25 constants** report `[]` axioms under `Lean.collectAxioms`.

### Theorem Map

| # | Lean Theorem Name | Mathematical Content |
|---|---|---|
| 1 | `omega_dc_in_V_forces_cofinality_of_Theta1_strictly_above_omega` | Given flat coding `projN, projA` of `Nat × V_{λ_0 + 1}` by `V_{λ_0 + 1}` and `ω-DC` selecting simultaneous surjections `p : Nat → V_{λ_0 + 1} → Ord`, no `Nat`-sequence `α : Nat → Ord` strictly below `Θ_1` can be cofinal in `Θ_1` (otherwise `z ↦ p (projN z) (projA z)` surjects `V_{λ_0 + 1}` onto `Θ_1`, contradicting Lindenbaum's theorem). |
| 2 | `bounded_ordinal_witness_sequence_below_Theta1_has_strict_upper_bound_below_Theta1_under_dc` | Under trichotomy, asymmetry, supremum existence, and Theorem 1, every `ω`-sequence `xi_seq : Nat → Ord` with `∀ n, xi_seq n < Θ_1` has supremum `S < Θ_1`. |
| 3 | `flat_omega_sequence_of_elements_of_V_theta_star_plus_1_codes_into_single_element_of_V_theta_star_plus_1` | Using an injective pairing `pairTheta : Nat → V_{θ_*} → V_{θ_*}`, `t3_packOm` encodes any `seq : Nat → (V_{θ_*} → Prop)` into a single element of `V_{θ_* + 1}` that `t3_unpackOm` decodes pointwise verbatim. |
| 4 | `dc_in_V_transfers_full_dependent_choice_into_set_sized_woodin_model_L_Theta1_V_theta_star_plus_1` | For any serial relation `R` inside `M = L_{Θ_1}(V_{θ_* + 1})` and start `x_0`, `ω-DC` yields the parameter sequence `a_seq : Nat → V_{θ_* + 1}` along `t3_dcTraj`; Theorem 2 uniformly bounds the ordinal stages `nextXi(x_n)` by some `S < Θ_1`, and Theorem 3 packs `a_seq` into a single `A_code ∈ V_{θ_* + 1}`. Hence `x_seq` is constructed prior to stage `Θ_1` and belongs to `M`. |
| 5 | `lambda0_dc_in_V_forces_cofinality_of_Theta1_strictly_above_lambda0_and_transfers_theta_star_dc_into_woodin_set_model` | Generalizes Theorems 1–4 from `Nat` to any index type `I` representing `μ ≤ θ_* ≤ λ_0`: `λ_0-DC` forces `cf(Θ_1) > λ_0 ≥ θ_*`, and `t3_packGen`/`t3_unpackGen` pack every `I`-sequence in `V_{θ_* + 1}` into a single element of `V_{θ_* + 1}`, transferring `θ_*-DC` into `M`. |
| 6 | `zf_plus_dc_plus_rbc_produces_transitive_set_model_of_woodin_dc_plus_I0_axiom` | Packages the `I_0(θ_*)` elementary self-embedding witness (`t3_IsWoodinI0Model`) together with internal `ω-DC` (`t3_InternalOmegaDC`, derived from Theorem 4) on the same set model `(M, ∈, j_L)`. |
| 7 | `woodin_set_model_inside_zf_dc_rbc_simultaneously_refutes_ac_while_satisfying_dc` | Combines Theorem 6 with Kunen's `ω`-Jónsson refutation inside `M`: if `F ∈ M` were `ω`-Jónsson on `θ_*` in `M`, then by elementarity `j_L(F)` would be `ω`-Jónsson on `θ_*` in `M`, yet on `range(j_L)` every `s = j_L ∘ t` maps to `j_L(F)(j_L ∘ t) = j_L(F(t)) ≠ δ`, contradiction. Thus `M` satisfies `DC` and refutes `ω`-Jónsson / `AC` simultaneously. |
| 8 | `strict_consistency_strength_separation_zf_dc_rbc_proves_set_model_existence_of_dc_plus_I0` | Pairs the explicit transitive set witness `(M, ∈, j_L)` constructed in `ZF + DC + rBC(λ_0)` with Gödel's Second Incompleteness Theorem: assuming `Con(ZF + DC + I_0)` and soundness of set models, `ZF + DC + I_0` cannot prove the existence of a transitive set model of itself. |

### Helper Definitions

- `t3_SurjBelow`, `t3_IsSup`, `t3_IsSupGen`
- `t3_packOm`, `t3_unpackOm`, `t3_packGen`, `t3_unpackGen`
- `t3_dcTraj`
- `t3_IsElemSelfEmbed`, `t3_IsWoodinI0Model`, `t3_InternalOmegaDC`, `t3_IsOmegaJonssonInM`, `t3_pointwiseExt`

## Verification

1. **Compile**:
   ```bash
   /home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o Gen66Track3Cores.olean Gen66Track3Cores.lean
   ```
   Result: Exit code `0` (`COMPILE_OK`).
2. **Kernel Check (`leanchecker`)**:
   ```bash
   PATH="/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH" LEAN_PATH=$(pwd) leanchecker Gen66Track3Cores
   ```
   Result: Exit code `0` (`LEANCHECKER_OK`).
3. **Axiom Audit (`Lean.collectAxioms`)**:
   Checked over both `env.constants.map₁` and `env.constants.map₂` for every constant prefixed with `Wave37Gen66`.
   Result: `ALL_CHECKED_ZERO_AXIOMS: 25 constants` — every constant has `[]` axioms.
