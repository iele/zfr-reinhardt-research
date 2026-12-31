# LW-158 (50th Generation Jubilee): Blass–Mostowski `SVC(S)` Zero-Choice Factorization & Backward Collisions

- **Module:** `Gen50Track1Cores.lean` (`namespace Wave37Gen50`)
- **Toolchain:** Lean `v4.36.0`, zero imports, `-DwarningAsError=true`, `leanchecker`, `Lean.collectAxioms` = `[]` for all constants.

## Formalized Results (8 Zero-Axiom Theorems)
1. **`svc_surjection_extracts_unique_least_ordinal_and_nonempty_seed_profile`**: Every `x : X` under `π : S → α → X` has a unique least ordinal `ξ₀ : α` with a nonempty seed profile `A_π(x, ξ₀)`.
2. **`svc_factorizes_into_ordinal_times_powerset_seed_injection_zero_choice`**: Zero-Choice Blass–Mostowski factorization `X ↪ α × P(S)`.
3. **`svc_plus_linear_order_on_powerset_seed_implies_global_set_op`**: `SVC(S) + LO(P(S)) ⟹ Set-OP` via lexicographic product `lexProd lt ltP`.
4. **`svc_plus_kwp1_on_powerset_seed_implies_global_set_kwp1`**: `SVC(S) + KWP₁(P(S)) ⟹ Set-KWP₁` via `encodeSvcKwp1` into `Sum α δ0 → Bool`.
5. **`pointwise_fixed_seed_fixes_every_subset_in_powerset_zero_choice`**: Pointwise-fixed seed `S` under elementary `j` fixes every `T ⊆ S` extensionally.
6. **`proto_berkeley_kills_svc_with_linearly_ordered_powerset_seed`**: `Proto-Berkeley(δ) + SVC(S) + LO(P(S)) ⊢ False`.
7. **`zf_rbc_plus_svc_kwp1_seed_kills_lambda0_hartogs_sets`**: `ZF + rBC(λ₀) + SVC(S) + KWP₁(P(S))` kills every set with `ℵ(Y) = ℵ(P(Y)) = λ₀`.
8. **`zfr_omega_catch_up_builds_j_fixed_rank_ceiling_strictly_above_any_svc_seed`**: Under `ZFR`, `η := sup_n j^n(η₀)` with `η₀ > max(λ, β_S)` yields a `j`-fixed rank ceiling `j(η) = η` strictly above both `λ` and any `SVC` seed rank `β_S`.
