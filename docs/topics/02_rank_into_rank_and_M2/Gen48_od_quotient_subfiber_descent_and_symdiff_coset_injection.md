# Wave 37 Gen-48 (`LW-153`): $\sim_{\mathrm{OD}}$ Quotient Descent & Coset Injection $\mathcal{A}(\ell_1, \ell_2) \hookrightarrow \Delta(\ell_1, \ell_2)$

## Scope
Pure-`ZF` constructive Lean `v4.36.0` formalization (`Gen48Track2Cores.lean`, `namespace Wave37Gen48`, zero imports, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `sorry`, strictly `[]` zero axioms).

## Formalized Results (`LW-153`)
1. **`od_indiscernibility_is_equivalence_preserving_all_OD_invariants`:** $\sim_{\mathrm{OD}}$ is reflexive, symmetric, and transitive, and forces identical action on every uniquely $(P_0, \alpha, b)$-definable element of $V_{\lambda+3}$.
2. **`ordinal_jump_disjoint_subfibers_saturate_and_descend_to_od_quotient`:** Every ordinal-jump subfiber $F_n \subseteq \mathcal{F}_3(k_0)$ is $\sim_{\mathrm{OD}}$-saturated and stays pairwise disjoint in $\mathcal{F}_3(k_0)/{\sim_{\mathrm{OD}}}$.
3. **`base_fiber_F3_i2_and_subfibers_mapped_identically_by_od_equivalent_lifts`:** When $k_0 = i_2$ is $0$-definable from $P_0$, $\ell_1 \sim_{\mathrm{OD}} \ell_2$ fixes the image of both $\mathcal{F}_3(i_2)$ and every subfiber $F_n$.
4. **`disagreement_zone_forbids_any_unique_OD_P0_V2_element_selection`:** No uniquely $(P_0, \alpha, b)$-definable element lies in $\Delta(\ell_1, \ell_2)$ when $\ell_1 \sim_{\mathrm{OD}} \ell_2$.
5. **`od_well_order_on_V3_forces_od_exhaustion_and_collapses_indiscernible_lifts`:** Any $\mathrm{OD}(P_0, V_{\lambda+2})$ well-ordering enumeration of $V_{\lambda+3}$ collapses every $\sim_{\mathrm{OD}}$-class to a singleton (and independently collides with Kunen's theorem `T₄` inside $M_2$).
6. **`disagreement_zone_closed_under_complement_and_bijective_ops`:** $\Delta(\ell_1, \ell_2)$ is closed under any lift-preserved involution.
7. **`disagreement_zone_invariant_under_symdiff_translation_by_agreed_sets`:** $\Delta(\ell_1, \ell_2)$ is a union of nontrivial cosets of $(\mathcal{A}(\ell_1, \ell_2), \triangle)$.
8. **`nonempty_disagreement_zone_at_least_as_large_as_agreement_algebra`:** Any single witness $X_0 \in \Delta(\ell_1, \ell_2)$ yields a pure-`ZF` injection $A \mapsto X_0 \triangle A$ from $\mathcal{A}(\ell_1, \ell_2)$ into $\Delta(\ell_1, \ell_2)$.
