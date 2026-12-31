# Wave 37 Gen-51 — Track 3 (`LW-163`) Research Note

**Scope:** Strictly plain `ZF + rBC(λ₀)` (zero `AC`, `DC`, `SR`, `TR`, `ZFR`).
**Lean Module:** `Gen51Track3Cores.lean` (`namespace Wave37Gen51`, Lean `v4.36.0`, zero imports, zero `structure`, zero `inductive`, zero `omega`, zero `by_cases`, zero `Classical`, zero `Nat.add_left_cancel`, zero `sorry`).
**Literature Calibration:** `ZF + DC + rBC(λ)` and `ZFR + λ-DC` remain **OPEN** in the literature.

## Summary of Verified Theorems (8/8 Pure `ZF`, Zero Axioms)

1. **`pointwise_image_inter_target_eq_sub_pointwise_image_zero_dc`**
   For $X \subseteq Y$, elementarity of membership yields $h[Y] \cap h(X) = h[X]$.
2. **`supercompact_tower_restriction_projection_coherence_zero_dc`**
   Exact restriction-projection coherence $(r_{Y,X})_*(\mathcal{U}_{h,Y}) = \mathcal{U}_{h,X}$ for $r_{Y,X}(Q) = Q \cap X$, plus functorial transitivity across $X \subseteq Y \subseteq Z$.
3. **`first_gap_of_pointwise_image_h_theta_is_exactly_crit_zero_dc`**
   For any $h$-fixed ordinal $\theta > \kappa = \operatorname{crit}(h)$, $\kappa$ is the unique first omitted ordinal (`isFirstGap`) of $h[\theta]$.
4. **`supercompact_measure_concentrates_on_measurable_first_gap_subsets_zero_dc`**
   $\mathcal{U}_{h,\theta}$ concentrates on subsets $P \subsetneq \theta$ with a first gap $\delta_P$ satisfying any $h$-reflected property (e.g., $\delta_P \in M_{\mathrm{diag}} \cap \lambda_0$).
5. **`first_gap_pushforward_of_supercompact_measure_recovers_crit_ultrafilter_zero_dc`**
   Exact pushforward recovery: $(\pi_{\mathrm{gap}})_*(\mathcal{U}_{h,\theta}) = U_h$ for every $A \subseteq \theta$.
6. **`every_supercompact_measure_one_family_has_two_distinct_subsets_via_gaps_zero_dc`**
   Every measure-one family $\mathcal{M} \in \mathcal{U}_{h,\theta}$ realizes unboundedly many first gaps below $\kappa$, hence contains two distinct subsets $P_1 \neq P_2$ with $\delta_{P_1} < \delta_{P_2} < \kappa$.
7. **`supercompact_measure_one_family_cannot_inject_into_P_gamma_prime_zero_dc`**
   Combining (6) with $\kappa$-completeness of $\mathcal{U}_{h,\theta}$ blocks every injection from any measure-one family $\mathcal{M} \in \mathcal{U}_{h,\theta}$ into $\mathcal{P}(\gamma')$ ($\gamma' < \kappa$).
8. **`pointwise_image_gap_at_crit_omits_entire_critical_interval_kappa_to_h_kappa_zero_dc`**
   Every ordinal $\nu \in [\kappa, h(\kappa))$ is omitted from $h[\theta]$, forcing $\mathcal{U}_{h,\theta}$ to concentrate on subsets omitting a full contiguous block of length $\ge \kappa$.
