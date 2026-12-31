# Wave 37 Gen-47 (`LW-150` — 150th Live Structural Weapon Milestone!)

## Scope
Pure-`ZF` constructive Lean `v4.36.0` formalization (`Gen47Track2Cores.lean`, `namespace Wave37Gen47`, zero imports, `set_option genInjectivity false` on `inductive LDTerm`, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `sorry`, strictly `[]` zero axioms).

## Formalized Results (`LW-150`)
1. **`laver_application_disagreement_on_i2_forces_P0_divergence`:** Because $i_2 = i \upharpoonright V_{\lambda+2} \in V_{\lambda+3}$ is uniquely definable from $P_0$ alone, $\ell_1(i_2) \neq \ell_2(i_2)$ immediately forces $\ell_1^+(P_0) \neq \ell_2^+(P_0)$.
2. **`laver_application_on_i2_agrees_on_k0_range_concentrates_outside`:** $\ell_1(i_2)$ and $\ell_2(i_2)$ agree identically on $k_0[V_{\lambda+2}]$; equality reduces strictly to non-range coordinates $a \notin k_0[V_{\lambda+2}]$.
3. **`same_P0_image_makes_agreement_algebra_bi_invariant_under_i3` & `agreement_algebra_bi_invariant_under_all_iterates_of_i3`:** When $\ell_1^+(P_0) = \ell_2^+(P_0)$ makes $i_3^* = \ell_1^+(i_3) = \ell_2^+(i_3)$ injective, $\ell_1(X) = \ell_2(X) \iff \ell_1(i_3^n(X)) = \ell_2(i_3^n(X))$ for all $n < \omega$.
4. **`same_P0_image_forces_agreement_on_entire_laver_algebra_of_i2`:** Structural induction on `LDTerm` shows $\ell_1$ and $\ell_2$ agree on the entire Laver algebra $\langle i_2 \rangle_{\mathrm{LD}} \subseteq V_{\lambda+3}$.
5. **`agreement_algebra_closed_under_boolean_and_binary_ops`:** $\mathcal{A}(\ell_1, \ell_2)$ contains all embedded $V_{\lambda+2}$-elements and is closed under every parameter-free unary/binary operation preserved by both lifts.
6. **`od_P0_V2_exhaustion_injects_fiber_lifts_into_P0_and_ordinal_actions`:** If $V_{\lambda+3}^{M_2} = \mathrm{OD}^{M_2}(P_0, V_{\lambda+2}) \cap V_{\lambda+3}$, then $\ell_1^+(P_0) = \ell_2^+(P_0)$ and $\ell_1^+ \upharpoonright \mathrm{Ord} = \ell_2^+ \upharpoonright \mathrm{Ord}$ force $\ell_1 = \ell_2$ on all of $V_{\lambda+3}$.
7. **`distinct_P0_and_ordinal_indiscernible_lifts_force_non_OD_P0_V2_subset`:** Any separating witness $X^*$ under $\ell_1^+(P_0) = \ell_2^+(P_0)$ and $\ell_1^+ \upharpoonright \mathrm{Ord} = \ell_2^+ \upharpoonright \mathrm{Ord}$ has its entire forward orbit $\{i_3^n(X^*) : n < \omega\}$ strictly outside $\mathrm{OD}^{M_2}(P_0, V_{\lambda+2})$.
8. **`lw150_master_m2_fiber_pair_trilemma`:** Combines the $\mathrm{OD}(P_0, V_{\lambda+2})$ divergence rule, full $\langle i_2 \rangle_{\mathrm{LD}}$ agreement, and forward-$i_3$-orbit escape from $\mathrm{OD}^{M_2}(P_0, V_{\lambda+2})$.
