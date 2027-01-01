# Gen-183 (`LW-557`): Pure-`ZF` `j`-Fixed Ultrafilter Parity-Split & Regressive Pressing-Down Cliff

- **Wave / Phase**: Wave 73 Gen-183 (Phase D, Track XI SEAL)
- **Lean 4 Module**: `lean/first_order_zf/ReinhardtCofinalClubAndUltrapowerObstruction.lean` (`882` lines, 25th `first_order_zf/` module)
- **Kernel Verification**: `lean -DwarningAsError=true` PASS; `leanchecker --fresh` PASS; `13/13` `Bk.ModelsZFAxioms.*` lifted theorems strictly within `[propext, Classical.choice, Quot.sound]`, zero `AC`/`DC`/`WO`/`sorry`.

## Core Proved Pure-`ZF` Results (`⊢ False`)
1. **`j`-Fixed Filter & Parity-Split Ultrafilter Refutations (`no_j_fixed_filter_with_disjoint_j_image`, `no_j_fixed_proper_filter_with_disjoint_j_image`, `no_j_fixed_ultrafilter_with_parity_split`, `no_j_fixed_filter_deciding_parity_band`)**: Using first-order `elemEmb_app_diff`, no `j`-fixed proper filter/ultrafilter `U ∈ V_{λ+2}` on `λ` missing bounded subsets of `κ` can coexist with a parity-alternating band `E ⊆ λ` (`E ∩ j(E) = ∅`, `E ∪ j(E) ⊇ [κ, λ)`).
2. **`j`-Fixed Regressive Pressing-Down Constancy & Dichotomy (`j_fixed_regressive_constant_on_natIter`, `no_j_fixed_regressive_injective_on_crit_seq`, `j_fixed_fun_value_in_crit_interval_strict_step`, `no_j_fixed_fun_value_in_crit_interval_const_on_step`, `j_fixed_fun_dichotomy_at_crit`)**: Any `j`-fixed `f : λ → λ` regressive at `κ` (`f(κ) ∈ κ`) is strictly constant on `{j^n(κ)}` (refuting injectivity/variation), whereas if `κ ⊆ f(κ)` then `f(j^n(κ))` ascends strictly inside `[κ, λ)`.
3. **No `j`-Fixed Closure Point in `[κ, λ)` (`no_j_fixed_subset_lam_with_min_in_crit_interval`, `no_j_fixed_bounded_nonempty_subset_of_crit_interval`, `no_j_fixed_operator_unique_fixed_point_in_crit_interval`, `no_j_fixed_operator_unique_closure_point_in_crit_interval`)**: Refutes any `j`-fixed operator `g : λ → λ` having a unique fixed or closure point `δ ∈ [κ, λ)`.
