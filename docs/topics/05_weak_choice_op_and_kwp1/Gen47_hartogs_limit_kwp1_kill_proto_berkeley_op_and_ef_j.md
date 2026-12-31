# LW-149: Pure-`ZF` Hartogs-Limit `¬KWP₁` Circuit, `Proto-Berkeley ⊢ ¬OP` Top-Triple Parity Kill, and `EF(j)` Non-Linearizability

- **Module:** `Gen47Track1Cores.lean` (`namespace Wave37Gen47`)
- **Toolchain:** Lean `v4.36.0`, zero imports, `-DwarningAsError=true`, `leanchecker`, `Lean.collectAxioms` = `[]` for all 11 constants.
- **Source Reference:** `docs/topics/05_weak_choice_op_and_kwp1/totally_reinhardt_vs_op_and_kwp1.md` (Theorems 1, 2(3), and 3(1)).

## Formalized Circuits (8 Zero-Axiom Theorems)

### Circuit A — Pure-`ZF` Hartogs-Limit `¬KWP₁` Kill (Theorem 3(1))
1. **`kwp1_first_occurrence_columns_inject_into_powerset_X`**: Distinct coordinates in `firstOcc lt f` (`∀ η < ξ, ∃ x, f x η ≠ f x ξ`) induce distinct columns in `P(X)`.
2. **`kwp1_first_occurrence_restriction_preserves_injectivity`**: By least-witness well-foundedness on `(γ, lt)`, the least disagreement coordinate `ξ₀` between `f x` and `f y` automatically lies in `firstOcc lt f`, so restricting `f` to `firstOcc lt f` preserves injectivity in pure `ZF` (`γ(X) < ℵ(P(X))`).
3. **`hartogs_eq_powerset_limit_of_measurables_kills_set_kwp1`**: If `X ↪ P(γ)` compresses below `θ`, every `μ < θ` injects into `X` (`θ ≤ ℵ(X)`), and every `γ' < θ` admits `μ ∈ (γ', θ)` with `¬(μ ↪ P(γ'))`, then `False` (kills Set-`KWP₁` unconditionally for such `X`).
4. **`mu_complete_nonprincipal_ultrafilter_blocks_mu_into_P_gamma_prime`**: Direct `T₈` stabilization proof — any `γ'`-complete ultrafilter `U` on `μ` whose large sets contain at least two distinct elements refutes any `U`-decided injection `h : μ → (γ' → Bool)`.

### Circuit B — `Proto-Berkeley ⊢ ¬AC₂ ⊢ ¬OP ⊢ ¬KWP₁` (Theorem 1 / Goldberg Remark 2.4)
5. **`unique_top_element_of_transitive_closure_fixed_by_elementary_map`**: The unique `mem`-maximal element `z` of a transitive closure `M` is fixed by every maximality-preserving map `j : M → M`.
6. **`proto_berkeley_fixed_even_parity_selector_contradiction`**: Any even-parity selector `C` flipping under single-element deletion `del` and fixed by `j` with `j S = del S` yields `(C S ↔ ¬ C S) → False`.
7. **`strict_linear_order_induces_ac2_pair_selector`**: Pure-`ZF` `OP ⟹ AC₂` derivation — `pickMin lt u v` defines a symmetric, unique selector on every unordered 2-element subset `{u, v}` (`u ≠ v`).

### Circuit C — `EF(j)` Laver Self-Iterate Non-Linearizability (Theorem 2(3))
8. **`ef_j_laver_iterates_forbid_linear_order_and_kwp1`**: No strict linear order on `E`-classes (and hence no `KWP₁` injection via `LW-146` `lexLt`) can belong to `EF(j) = ⋃_{n < ω} Fix(j n)` when each self-iterate `j n` admits a period-2 parity cycle `(A n, B n)` modulo `E`.
