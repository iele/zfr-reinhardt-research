# LW-161: Pure-`ZF` Backward Collisions Refuting Tarski's Square Law, `PP`, `DCB`, and `ℵ(X) = ℵ*(X)`

- **Module:** `Gen51Track1Cores.lean` (`namespace Wave37Gen51`)
- **Toolchain:** Lean `v4.36.0`, zero imports, `-DwarningAsError=true`, `leanchecker`, `Lean.collectAxioms` = `[]` for every constant.

## Formalized Results (8 Zero-Axiom Theorems)
1. **`tarski_all_inl_slice_contradicts_hartogs_ceiling`**: Deterministic `extractInl` shows no slice `α ↦ F (inl x0) (inr α)` can avoid `Sum.inr` without violating Hartogs.
2. **`tarski_least_inr_hit_injects_X_into_hartogs_square_zero_choice`**: Zero-Choice extraction of least `α*(x)` hitting `inr β*(x)` injects `X` strictly into `Θ × Θ`.
3. **`tarski_square_injection_on_non_well_orderable_set_gives_false`**: Any non-well-orderable `X` (`¬(X ↪ Θ × Θ)`) refutes `(X ⊕ Θ)² ↪ X ⊕ Θ`.
4. **`dcb_and_pp_both_force_successor_injection_into_powerset_zero_choice`**: Explicit surjections `P ⊕ Θ ↠ P` and `P ↠ P ⊕ Θ` force `Θ ↪ P` under either `DCB` or `PP`.
5. **`powerset_with_extra_point_splits_into_two_copies_zero_choice`**: Explicit pure-`ZF` bijection `(Option γ → Bool) ≃ (γ → Bool) × Bool`.
6. **`measurable_successor_kills_both_pp_and_dcb_and_forces_hartogs_lt_lindenbaum`**: Refutes `PP`/`DCB` at measurable successor `Θ = γ⁺` and yields strict `ℵ(P) < ℵ*(P)`.
7. **`strict_linear_order_induces_ac_fin_on_nonempty_lists`**: Constructive `OP ⟹ AC_{fin}` via `listMin` on nonempty lists.
8. **`mu_complete_ultrafilter_blocks_bounded_subset_coding_into_small_ordinals`**: `γ'`-complete non-principal `U` on `μ` blocks any `U`-decided injection `μ → (γ' → Bool)`.
