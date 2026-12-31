# Wave 37 Gen-52 — Track 3 (`LW-166`) Research Note

**Scope:** Strictly plain `ZF + rBC(λ₀)` (zero `AC`, `DC`, `SR`, `TR`, `ZFR`).
**Lean Module:** `Gen52Track3Cores.lean` (`namespace Wave37Gen52`, Lean `v4.36.0`, zero imports, zero `structure`, zero `inductive`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `Nat.add_left_cancel`, zero `Nat.sub_add_cancel`, zero `sorry`).
**Literature Calibration:** `ZF + DC + rBC(λ)` and `ZFR + λ-DC` remain **OPEN** in the literature.

## Key Discovery: $\delta_2(P) = \kappa$ and the Choiceless Menas/Magidor Initial-Segment Law

For any $h$-fixed ordinal $\theta > \kappa = \operatorname{crit}(h)$, the pointwise image $h[\theta]$ satisfies:
- $\xi < \kappa \implies h(\xi) = \xi \in h[\theta]$,
- $\kappa \le \nu < h(\kappa) \implies \nu \notin h[\theta]$ (`LW-163` Theorem 8),
- $h(\kappa) \in h[\theta]$ (witnessed by $\xi = \kappa < \theta$) and $h(\kappa) < h(\theta) = \theta$.

Hence the unique first contiguous omitted block of $h[\theta]$ is **literally $[\kappa, h(\kappa))$** (`t3_isGapBlock lt le θ h[θ] κ (h κ)`).

Pushing $\mathcal{U}_{h,\theta}$ forward along $(\delta_1, \delta_2)$ yields a true $V$-$\kappa$-complete Boolean ultrafilter $U_h^{(2)}$ on $\theta \times \theta$ with:
- **First marginal:** $\{(\delta_1, \delta_2) : A(\delta_1)\} \in U_h^{(2)} \iff \kappa \in h(A)$ (recovers `LW-154`'s critical normal measure $U_h$ on $\kappa$),
- **Second marginal:** $\{(\delta_1, \delta_2) : B(\delta_2)\} \in U_h^{(2)} \iff h(\kappa) \in h(B) \iff \kappa \in B$ (**principal ultrafilter at $\kappa$**!).

Consequently, for $\mathcal{U}_{h,\theta}$-almost every $P \subseteq \theta$:
$$\delta_1(P) < \delta_2(P) = \kappa, \qquad \kappa \in P, \qquad P \cap \kappa = \delta_1(P) \in \kappa!$$
This establishes the classic **Menas/Magidor normal supercompactness initial-segment law** on the **full** powerset $\mathcal{P}(\theta)$ in plain `ZF + rBC(λ₀)` with **zero `AC` and zero `DC`**.

## Summary of Verified Theorems (8/8 Pure `ZF`, Zero Axioms)

1. **`first_omitted_gap_block_of_pointwise_image_h_theta_is_uniquely_crit_to_h_crit_zero_dc`** — Unique first contiguous omitted block of $h[\theta]$ is $(\kappa, h(\kappa))$.
2. **`supercompact_measure_concentrates_on_strict_gap_block_subsets_with_both_endpoints_measurable_zero_dc`** — $\mathcal{U}_{h,\theta}$ concentrates on subsets with a gap block $[\delta_1, \delta_2)$ where both endpoints satisfy any $h$-invariant property held by $\kappa$ (e.g., $\operatorname{Meas}^V$, $M_{\mathrm{diag}}^V$).
3. **`two_dimensional_gap_block_pushforward_is_crit_complete_ultrafilter_above_diagonal_zero_dc`** — $U_h^{(2)}(R) \iff (\kappa, h(\kappa)) \in h(R)$ is a true $V$-$\kappa$-complete Boolean ultrafilter on $\theta \times \theta$ strictly above the diagonal.
4. **`two_dimensional_gap_pushforward_projects_to_U_h_on_first_and_principal_at_crit_on_second_zero_dc`** — Exact marginal laws: first marginal = $U_h$, second marginal = principal ultrafilter at $\kappa$.
5. **`supercompact_measure_concentrates_on_subsets_omitting_tail_up_to_fixed_crit_zero_dc`** — $\mathcal{U}_{h,\theta}$ concentrates on $\{P \subseteq \theta : \exists \delta < \kappa,\, \mathrm{isGapBlock}(\theta, P, \delta, \kappa)\}$.
6. **`intersection_with_crit_is_strict_ordinal_initial_segment_on_measure_one_zero_dc`** — Every such $P$ satisfies $\kappa \in P$ and $P \cap \kappa = \delta \in \kappa$ (strict ordinal initial segment).
7. **`downward_reflection_makes_crit_choicelessly_below_lambda0_supercompact_zero_dc`** — $\operatorname{otp}(\operatorname{SC}^V \cap \lambda_0) = \lambda_0$ in plain `ZF + rBC(λ₀)` (zero `DC`).
8. **`backward_collision_choiceless_menas_partition_on_P_theta_into_small_pieces_refuted_zero_dc`** — Refutes every small ($< \kappa$) partition of $S_\kappa = \{P \subseteq \theta : P \cap \kappa \in \kappa \land \kappa \in P\}$ into pieces with bounded trace suprema $\beta_\xi < \kappa$.
