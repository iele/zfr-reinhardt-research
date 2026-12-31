# Wave 37 Gen-46 (`LW-147`): Derived $V_{\lambda+3}$-Extender Slices & $\mathrm{OD}(P_0, V_{\lambda+2})$ Divergence

## Scope
Pure-`ZF` constructive Lean `v4.36.0` formalization (`Gen46Track2Cores.lean`, `namespace Wave37Gen46`, strictly `[]` zero axioms, zero imports, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `sorry`).

## Core Findings (`LW-147`)
1. **$k_0$-Range Principal Degeneracy (`range_point_derived_slice_is_principal_independent_of_lift`):** For every $a = k_0(x) \in k_0[V_{\lambda+2}]$, the derived slice $U_{\ell, k_0(x)} = \{X \subseteq V_{\lambda+2} : k_0(x) \in \ell(X)\}$ coincides with the principal ultrafilter at $x$, independent of $\ell \in \mathcal{F}_3(k_0)$.
2. **Non-Range Slice Determination (`fiber_lifts_eq_iff_nonrange_ultrafilter_slices_eq`):** With decidable range membership, $\ell_1 = \ell_2$ on $V_{\lambda+3}$ iff $U_{\ell_1, a} = U_{\ell_2, a}$ for every non-range coordinate $a \in V_{\lambda+2} \setminus k_0[V_{\lambda+2}]$.
3. **Uniform Lower-Rank Trace Coincidence (`nonrange_slices_agree_on_lower_rank_sets`):** All lifts agree on every embedded lower-rank element $Y \in V_{\lambda+2}$; any separating set $X$ must lie in $V_{\lambda+3} \setminus V_{\lambda+2}$.
4. **Boolean Ultrafilter Laws & Rudin–Keisler Projection (`nonrange_derived_slice_is_ultrafilter_avoiding_k0_range`, `rudin_keisler_pushforward_of_derived_slice`):** Every non-range slice is a Boolean ultrafilter avoiding $k_0[V_{\lambda+2}]$ and satisfies $f^{-1}[X] \in U_{\ell, a} \iff X \in U_{\ell, \ell(f)(a)}$.
5. **Lower-Rank Seed-Hull Confinement (`lower_rank_hull_preserves_slice_agreement`):** Slice agreement at seed $a_0$ propagates automatically along every $g \in V_{\lambda+2}$ with $\ell_1(g) = \ell_2(g)$.
6. **Impossibility of Lower-Rank Isolation & Pairwise-Disjoint Partial Surjection (`no_lower_rank_family_isolates_distinct_lifts`, `disjoint_seed_isolating_family_injects_fiber_into_quotient_of_V2`):** No $V_{\lambda+2}$-element isolates distinct fiber lifts; any pairwise-disjoint family of nonempty subsets $\{X_\ell\}$ of $V_{\lambda+2}$ yields a partial surjection from $V_{\lambda+2}$ onto the indexed fiber.
7. **$\mathrm{OD}(P_0, V_{\lambda+2})$ Dichotomy (`od_P0_V2_disagreement_forces_generator_or_ordinal_divergence`):** If $\ell_1, \ell_2 \in \mathcal{F}_3(k_0)$ disagree on even one $(P_0, \alpha, b)$-definable subset $X \subseteq V_{\lambda+2}$ ($b \in V_{\lambda+2}$), then $\neg(\ell_1^+(P_0) = \ell_2^+(P_0) \land \ell_1^+(\alpha) = \ell_2^+(\alpha))$, forcing either generator divergence or Woodin ordinal divergence $\alpha^*(\ell_1^+, \ell_2^+)$.

## Remaining Distance on Wall 2
- To collapse $\mathcal{F}_3(k_0)$ against $T_1$/$T_8$ without extra hypotheses, one still needs either (a) a pure-`ZF` construction of a pairwise-disjoint isolating family in $V_{\lambda+2}$ (or a single-seed generation proof with $g \in V_{\lambda+2}$), or (b) a proof that some $\mathrm{OD}(P_0, V_{\lambda+2})$ subset separates $\ell_1, \ell_2$ while $\ell_1^+(P_0) = \ell_2^+(P_0)$ and $\ell_1^+ \upharpoonright \mathrm{Ord} = \ell_2^+ \upharpoonright \mathrm{Ord}$.
