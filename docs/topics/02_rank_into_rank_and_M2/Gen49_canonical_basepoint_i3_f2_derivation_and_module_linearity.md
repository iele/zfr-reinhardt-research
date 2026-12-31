# Wave 37 Gen-49 (`LW-156`): Canonical Basepoint $i_3 \in \mathcal{F}_3(i_2)$ & $\mathbb{F}_2$-Derivation Cocycle $\Phi_{i_3}$

## Scope
Pure-`ZF` constructive Lean `v4.36.0` formalization (`Gen49Track2Cores.lean`, `namespace Wave37Gen49`, zero imports, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `sorry`, strictly `[]` zero axioms).

## Formalized Results (`LW-156`)
1. **`symdiff_difference_is_F2_linear_with_kernel_agreement_algebra`:** $\partial_{\ell_1, \ell_2}(X) = \ell_1(X) \triangle \ell_2(X)$ is $\mathbb{F}_2$-linear with kernel $\mathcal{A}(\ell_1, \ell_2)$.
2. **`symdiff_difference_image_strictly_disjoint_from_k0_range`:** $\partial_{\ell_1, \ell_2}(X) \subseteq V_{\lambda+2} \setminus k_0[V_{\lambda+2}]$ unconditionally.
3. **`symdiff_difference_satisfies_1_cocycle_triangle_law`:** $\partial_{\ell_1, \ell_3}(X) = \partial_{\ell_1, \ell_2}(X) \triangle \partial_{\ell_2, \ell_3}(X)$.
4. **`symdiff_difference_satisfies_twisted_intersection_leibniz_law`:** $\partial_{\ell_1, \ell_2}(X \cap Y) = (\partial_{\ell_1, \ell_2}(X) \cap \ell_1(Y)) \triangle (\ell_2(X) \cap \partial_{\ell_1, \ell_2}(Y))$.
5. **`canonical_basepoint_i3_embeds_base_fiber_injectively_annihilating_V2`:** $\Phi_{i_3}(\ell) = \partial_{i_3, \ell}$ embeds $\mathcal{F}_3(i_2)$ injectively, sends $i_3$ to $\emptyset$, and annihilates all embedded $V_{\lambda+2}$-elements.
6. **`od_equivalent_to_i3_annihilates_laver_algebra_and_intertwines_i3star`:** Under $\ell^+(P_0) = i_3^+(P_0)$, $\Phi_{i_3}(\ell)$ vanishes on $\langle i_2 \rangle_{\mathrm{LD}}$ and intertwines $i_3$ with $i_3^*$.
7. **`twisted_leibniz_on_agreed_multiplier_absorbs_derivation`:** $\partial_{\ell_1, \ell_2}(A \cap X) = \ell_1(A) \cap \partial_{\ell_1, \ell_2}(X)$ for every $A \in \mathcal{A}(\ell_1, \ell_2)$ ($\mathcal{A}(\ell_1, \ell_2)$-module linearity).
8. **`module_linearity_over_agreed_partition_localizes_disagreement`:** Disagreement on a partitioned $X = (S_1 \cap X) \triangle (S_2 \cap X)$ forces disagreement on at least one piece.
