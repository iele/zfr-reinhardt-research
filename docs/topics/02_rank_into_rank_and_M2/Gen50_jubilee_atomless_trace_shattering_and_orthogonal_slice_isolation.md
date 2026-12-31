# Wave 37 Gen-50 (`LW-159` — 50th Generation Jubilee!)

## Scope
Pure-`ZF` constructive Lean `v4.36.0` formalization (`Gen50Track2Cores.lean`, `namespace Wave37Gen50`, zero imports, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `sorry`, strictly `[]` zero axioms).

## Formalized Results (`LW-159`)
1. **`common_trace_ultrafilter_on_agreement_algebra`:** On $\mathcal{A}(\ell_1, \ell_2)$, $U_{\ell_1, a}$ and $U_{\ell_2, a}$ agree identically and yield the common trace ultrafilter $W_a$.
2. **`pointwise_difference_character_absorbed_outside_common_trace_preserved_inside`:** $\partial_{\ell_1, \ell_2}(A \cap X)$ is annihilated at $a$ outside $W_a$ and preserves $\partial_{\ell_1, \ell_2}(X)$ at $a$ inside $W_a$.
3. **`divergent_slice_witness_shatters_every_large_agreed_set`:** Any witness $X_0$ separating $U_{\ell_1, a}$ and $U_{\ell_2, a}$ forces both $A \cap X_0 \neq \emptyset$ and $A \cap X_0^c \neq \emptyset$ for every $A \in W_a$.
4. **`common_trace_ultrafilter_has_no_principal_or_atomic_generator_when_slices_diverge`:** Divergence $U_{\ell_1, a} \neq U_{\ell_2, a}$ rules out every atomic/principal generator $A^* \in W_a$.
5. **`two_divergent_slices_yield_disjoint_isolating_pair`:** $(X_0, X_0^c)$ is a disjoint isolating pair strictly outside $\mathcal{A}(\ell_1, \ell_2)$.
6. **`inductive_orthogonal_isolation_of_new_distinct_ultrafilter`:** Refines $m$ pairwise-disjoint isolating sets into $m+1$ pairwise-disjoint isolating sets for a new distinct ultrafilter $U_m$.
7. **`any_finite_family_of_distinct_nonrange_slices_admits_disjoint_isolating_sets`:** Pure `Nat` induction (zero `DC`, zero `Classical`) gives $n$ pairwise-disjoint isolating sets for any $n$ pairwise-separated slices.
8. **`every_orthogonal_isolating_piece_shatters_all_common_trace_sets`:** For $n \ge 2$, every isolating piece $E_r$ shatters every common trace set $A$ belonging to all $U_s$ ($s < n$).
