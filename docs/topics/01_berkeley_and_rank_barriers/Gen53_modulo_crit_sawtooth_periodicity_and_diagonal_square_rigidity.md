# Wave 37 Gen-53 — Track 3 (`LW-169`) Research Note

**Scope:** Strictly plain `ZF + rBC(λ₀)` (zero `AC`, `DC`, `SR`, `TR`, `ZFR`).
**Lean Module:** `Gen53Track3Cores.lean` (`namespace Wave37Gen53`, Lean `v4.36.0`, zero imports, zero `structure`, zero `inductive`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `Nat.add_left_cancel`, zero `Nat.sub_add_cancel`, zero `sorry`, zero `#print axioms`).
**Literature Calibration:** `ZF + DC + rBC(λ)` and `ZFR + λ-DC` remain **OPEN** in the literature.

## Key Result: Modulo-$\kappa$ Sawtooth & Diagonal Cartesian Square Rigidity

For any $h$-fixed ordinal $\theta > \kappa = \operatorname{crit}(h)$ and any block index $\beta < \kappa$, the pointwise image $h[\theta]$ inside the $h(\kappa)$-block $[h(\kappa)\cdot \beta,\, h(\kappa)\cdot (\beta+1))$ hits **exactly** the initial $\kappa$-prefix $[h(\kappa)\cdot\beta,\, h(\kappa)\cdot\beta + \kappa)$ and omits **every** ordinal in $[h(\kappa)\cdot\beta + \kappa,\, h(\kappa)\cdot(\beta+1))$.

Combining elementarity of $h$, true $V$-$\kappa$-completeness, and $X$-diagonal normality of $\mathcal{U}_{h,\theta}$ (`LW-160`) forces $\mathcal{U}_{h,\theta}$ to concentrate on subsets $P \subseteq \theta$ satisfying the **Diagonal Cartesian Square Sawtooth Law**:
$$\exists \delta < \kappa,\quad (P \cap \kappa = \delta) \;\land\; \forall \beta < \delta,\; \forall \gamma < \kappa,\; \bigl(\mathrm{blk}(\kappa, \beta, \gamma) \in P \iff \gamma < \delta\bigr).$$
In particular, $P \cap (\delta_1(P) \times \kappa) = \delta_1(P) \times \delta_1(P)$, every pair of active block slices $\beta_1, \beta_2 < \delta_1(P)$ is identical ($P_{\beta_1} = P_{\beta_2} = \delta_1(P)$), and no $\mathcal{U}_{h,\theta}$-measure-one family can force any two active blocks to differ.

## Summary of Verified Theorems (8/8 Pure `ZF`, Zero Axioms)

1. **`pointwise_image_in_each_crit_block_below_crit_hits_exact_initial_kappa_prefix_zero_dc`** — For every $\beta < \kappa$, $\mathrm{blk}(h(\kappa),\beta,\alpha) \in h[\theta]$ for $\alpha < \kappa$ and $\mathrm{blk}(h(\kappa),\beta,\gamma) \notin h[\theta]$ for $\kappa \le \gamma < h(\kappa)$.
2. **`second_gap_block_of_pointwise_image_is_uniquely_h_crit_plus_crit_to_double_h_crit_zero_dc`** — At $\beta = 1$, the unique second omitted block above $h(\kappa)$ is $[h(\kappa)+\kappa,\, h(\kappa)+h(\kappa))$, ending at $h(\kappa)+h(\kappa) = h(\kappa+\kappa) \in h[\theta]$.
3. **`supercompact_measure_concentrates_on_second_block_matching_first_gap_length_zero_dc`** — $\mathcal{U}_{h,\theta}$ concentrates on subsets whose hit-length in $[\kappa, \kappa+\kappa)$ matches $\delta_1(P)$ with $\kappa + \kappa \in P$.
4. **`single_block_sawtooth_law_holds_on_measure_one_for_every_fixed_beta_below_crit_zero_dc`** — $\mathcal{M}_\beta \in \mathcal{U}_{h,\theta}$ for every fixed $\beta < \kappa$.
5. **`uniform_bounded_sawtooth_periodicity_across_all_blocks_below_gamma_prime_zero_dc`** — $\kappa$-completeness aligns all $\beta < \gamma'$ ($\gamma' < \kappa$) to a single ordinal $\delta_1(P)$.
6. **`diagonal_square_sawtooth_rigidity_on_kappa_squared_zero_dc`** — $X$-diagonal normality yields the exact Cartesian square $\delta_1(P) \times \delta_1(P)$ inside $\kappa \times \kappa$ on $\mathcal{U}_{h,\theta}$-measure one.
7. **`zero_difference_between_any_two_active_blocks_on_measure_one_zero_dc`** — Any two active slices $\beta_1, \beta_2 < \delta_1(P)$ coincide pointwise on $\kappa$.
8. **`backward_collision_against_block_differentiating_family_on_P_theta_zero_dc`** — Refutes every $\mathcal{U}_{h,\theta}$-measure-one family forcing any two active blocks to differ at some coordinate $\gamma < \kappa$.
