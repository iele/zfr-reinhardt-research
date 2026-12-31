# Wave 37 Gen-56 Track 3 (`LW-178`): Master Universal Definable Injective Family Reflection & Skolem-Hull Compression Law in Plain `ZF + rBC(λ₀)` (Zero `DC`)

## Context & Significance
In `LW-169` ($\kappa^2$), `LW-172` ($\kappa^\omega$), and `LW-175` ($\varepsilon_{\kappa+1}$), exact rigidity laws for $P \subseteq \theta$ on the choiceless supercompact measure $\mathcal{U}_{h, \theta}$ relied on explicit arithmetic normal forms (modulo-$\kappa$ division, base-$\kappa$ polynomials, and hereditary Cantor normal form trees).

`LW-178` **eliminates normal forms entirely**. Using a 6-line $\Sigma_1$-elementarity preimage reflection argument, it proves that for **every** 0-definable injective ordinal family $F(\mu, \alpha)$—including Veblen $\varphi_\mu(\alpha)$, $\varepsilon_{\mu+\alpha}$, Hartogs $\aleph(V_{\mu+4\alpha})$, and Lindenbaum $\Theta(V_{\mu+4\alpha})$ (where no arithmetic normal form exists)—membership in $h[\theta]$ and in $\mathcal{U}_{h,\theta}$-generic $P$ is completely locked to the first gap $\delta_1(P) < \kappa$.

All proofs remain strictly inside plain **`ZF + rBC(λ₀)`** (zero `AC`, zero `DC`, zero `SR`, zero `TR`, zero `ZFR`). Note that `ZF + DC + rBC(λ)` and `ZFR + λ-DC` remain **OPEN** in the literature.

---

## Core Mechanism: 6-Line $\Sigma_1$-Preimage Reflection
Let $F : \mathrm{Ord} \to \mathrm{Ord} \to \mathrm{Ord}$ commute with $h$ ($h(F(\mu, \alpha)) = F(h(\mu), h(\alpha))$), map `< κ` below $\theta$, be injective in its second argument on `< h(κ)`, and satisfy $\Sigma_1$-preimage elementarity:
$$(\exists a < h(\kappa),\; h(\xi) = F(h(\kappa), a)) \implies (\exists a_0 < \kappa,\; \xi = F(\kappa, a_0)).$$
Then for every $\alpha < h(\kappa)$:
- **($\Leftarrow$)** If $\alpha < \kappa$, then $h(\alpha) = \alpha$ and $F(\kappa, \alpha) < \theta$, so $h(F(\kappa, \alpha)) = F(h(\kappa), \alpha) \in h[\theta]$.
- **($\Rightarrow$)** If $F(h(\kappa), \alpha) = h(\xi)$ for some $\xi < \theta$, elementarity produces $a_0 < \kappa$ with $\xi = F(\kappa, a_0)$. Applying $h$ (using $h(a_0) = a_0$) gives $F(h(\kappa), \alpha) = F(h(\kappa), a_0)$, and injectivity yields $\alpha = a_0 < \kappa$.

---

## Verified Theorems (`Gen56Track3Cores.lean`, `namespace Wave37Gen56`)

1. **`definable_injective_family_hits_pointwise_image_iff_index_below_crit_zero_dc`**
   Master equivalence: $\forall \alpha < h(\kappa),\; F(h(\kappa), \alpha) \in h[\theta] \iff \alpha < \kappa$.
2. **`definable_injective_family_omits_tail_band_and_hits_diagonal_value_F_crit_crit_zero_dc`**
   Complete omission of the shifted tail band $\{F(h(\kappa), \alpha) : \kappa \le \alpha < h(\kappa)\}$ from $h[\theta]$, while the diagonal value $F(h(\kappa), h(\kappa)) = h(F(\kappa, \kappa))$ belongs to $h[\theta]$.
3. **`supercompact_measure_locks_every_definable_injective_family_to_first_gap_zero_dc`**
   By elementarity of $h$, $\mathcal{U}_{h,\theta}$ concentrates on $P \subseteq \theta$ with $\delta < \kappa$ such that for all $\alpha < \kappa$:
   - $P(\alpha) \iff \alpha < \delta$,
   - $P(F(\kappa, \alpha)) \iff \alpha < \delta$,
   - $P(F(\kappa, \alpha)) \iff P(\alpha)$,
   - $\neg P(F(\kappa, \delta))$ and $P(F(\kappa, \kappa))$.
4. **`strictly_increasing_hartogs_and_lindenbaum_stage_sequences_are_locked_to_first_gap_zero_dc`**
   Shows constructively (via trichotomy + irreflexivity) that strict monotonicity implies injectivity, and locks both the Hartogs stage sequence $H(\mu, \alpha) = \aleph(V_{\mu+4\alpha})$ and the Lindenbaum stage sequence $L(\mu, \alpha) = \Theta(V_{\mu+4\alpha})$ below $\lambda_0$ to the **same** first gap $\delta < \kappa$ on a single $\mathcal{U}_{h,\lambda_0}$-measure-one set.
5. **`multivariable_skolem_tuple_family_hits_pointwise_image_iff_all_args_below_crit_zero_dc`**
   Lifts Theorem 1 to arbitrary finite parameter lists `as : List Ord` of arity `L : List Unit` for any 0-definable term $G(\mu, as)$:
   $$G(h(\kappa), as) \in h[\theta] \iff \mathrm{allLt}\; \kappa\; as.$$
   Uses the helper lemma `t3_mapList_fix_of_allLt` (induction on `as`).
6. **`countable_family_of_skolem_functions_simultaneously_truncated_to_small_hull_on_measure_one_zero_dc`**
   By countable completeness of $\mathcal{U}_{h,\theta}$ ($\omega < \kappa$), intersects the measure-one sets across all `(n : Nat)` and arities `(L : List Unit)` into a single $\mathcal{U}_{h,\theta}$-measure-one family $\mathcal{M}_{\mathrm{Hull}}$ governed by a single unique $\delta_1(P) < \kappa$:
   $$\forall n, as,\; \mathrm{allLt}\; \kappa\; as \implies \big(P(G_n(\kappa, as)) \iff \mathrm{allLt}\; \delta_1(P)\; as\big).$$
7. **`definable_skolem_hull_intersection_with_P_collapses_onto_hull_of_delta_zero_dc`**
   Proves both:
   - Cross-term collision consistency: if $G_{n_1}(\kappa, as_1) = G_{n_2}(\kappa, as_2)$ with both tuples `< κ`, then $\mathrm{allLt}\; \delta\; as_1 \iff \mathrm{allLt}\; \delta\; as_2$.
   - **Exact Skolem-Hull Compression Identity**:
     $$P \cap \mathrm{Hull}_\kappa(\kappa) = \mathrm{Hull}_\kappa(\delta_1(P)).$$
8. **`backward_collision_no_two_injective_definable_sequences_can_disagree_on_P_membership_zero_dc`**
   On $\mathcal{U}_{h,\lambda_0}$-measure one, any two locked definable strictly increasing sequences $F_1, F_2$ satisfy $\forall \alpha < \kappa,\; P(F_1(\kappa, \alpha)) \leftrightarrow P(F_2(\kappa, \alpha))$, refuting any $\mathcal{U}_{h,\lambda_0}$-measure-one separating family.

---

## Verification Summary (Lean 4 `v4.36.0`)
- File: `/working_dir/c_c0308a404c94f697/Gen56Track3Cores.lean`
- Compiled with `-DwarningAsError=true`: `LEAN_EXIT=0`
- `Lean.collectAxioms` audit (both `env.constants.map₁` and `env.constants.map₂`): `TOTAL_DECLS=45`, `NON_EMPTY_AXIOMS=0`, `AXIOMS_EXIT=0`
- `leanchecker Gen56Track3Cores` (no `--fresh`): `LEANCHECKER_EXIT=0`
- Zero imports, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `#print axioms` inside `.lean`, `t3_` prefix on all helper definitions.
