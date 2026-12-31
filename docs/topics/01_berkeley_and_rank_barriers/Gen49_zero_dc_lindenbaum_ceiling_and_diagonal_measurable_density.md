# Wave 37 Gen-49 — Track 3 (`LW-157`) Research Note

**Scope:** Strictly plain `ZF + rBC(λ₀)` (zero `AC`, `DC`, `SR`, `TR`, `ZFR`).
**Lean Module:** `Gen49Track3Cores.lean` (`namespace Wave37Gen49`, Lean `v4.36.0`, zero imports, zero `structure`, zero `inductive`, zero `omega`, zero `by_cases`, zero `Classical`, zero `Nat.add_left_cancel`, zero `sorry`).
**Literature Calibration:** `ZF + DC + rBC(λ)` and `ZFR + λ-DC` remain **OPEN** in the literature.

## 1. Summary of Verified Theorems (8/8 Pure `ZF`, Zero Axioms)

1. **`rank_fixed_prewellorderings_have_fixed_order_types_zero_dc`**
   Any prewellordering $R$ fixed by $h$ ($h(R) = R$) has an $h$-fixed order-type ($h(\operatorname{otp}(R)) = \operatorname{otp}(h(R)) = \operatorname{otp}(R)$).
2. **`rank_berkeley_bounds_all_prewellorderings_of_V_alpha_below_crit_zero_dc`**
   Under Schlutzenberg's rank-fixing clause $h \upharpoonright V_{\alpha+4} = \mathrm{id}$, every prewellordering $R \in \operatorname{PWO}(V_\alpha) \subseteq V_{\alpha+4}$ is automatically fixed by $h$. By downward truncation, no prewellordering of $V_\alpha$ has order-type $\ge \kappa = \operatorname{crit}(h)$, bounding $\Theta(V_\alpha) \le \kappa < \lambda_0$.
3. **`theta_lambda0_equals_lambda0_in_plain_zf_rbc_zero_dc`**
   In plain `ZF + rBC(λ₀)` (zero `DC`), no $V_\alpha$ ($\alpha < \lambda_0$) admits a prewellordering of order-type $\ge \lambda_0$ (hence no surjection $V_\alpha \twoheadrightarrow \lambda_0$), and $\theta_{\lambda_0} = \sup_{\alpha < \lambda_0} \Theta(V_\alpha) = \lambda_0$.
4. **`rank_berkeley_forbids_any_fixed_sub_lambda0_domain_covering_crits_zero_dc`**
   For any (possibly non-well-orderable) $h$-fixed set $S \subseteq V_\alpha$ ($\alpha < \lambda_0$) and any $h$-fixed map $F : S \to \lambda_0$, $F[S] \subseteq \operatorname{Fix}(h)$, so $F$ misses $\kappa = \operatorname{crit}(h)$.
5. **`critical_point_reflects_own_property_to_unbounded_below_crit_zero_dc`**
   For any property $P$ held by $\kappa = \operatorname{crit}(h)$ and reflected downward by $h$, $\kappa$ is an unbounded limit of $\{\mu < \kappa : P(\mu)\}$.
6. **`rbc_crit_belongs_to_all_transfinite_measurable_derivatives_up_to_crit_zero_dc`**
   By ordinal well-founded induction on $\xi \le \kappa$ (zero `DC`), $\kappa = \operatorname{crit}(h) \in M_\xi$ for every $\xi \le \kappa$ in the transfinite Mahlo-measurable derivative tower.
7. **`every_rbc_crit_lies_in_diagonal_mahlo_measurable_class_zero_dc`**
   At $\xi = \kappa$, every `rBC(λ₀)` critical point belongs to $M_{\mathrm{diag}}(\mu) :\iff \forall \xi < \mu,\, M_\xi(\mu)$ and is itself an unbounded limit of $M_{\mathrm{diag}}$ below $\kappa$.
8. **`diagonal_mahlo_measurable_class_has_full_order_type_lambda0_zero_dc`**
   Applying the `LW-154` enumeration collision to $M_{\mathrm{diag}}$ proves $\operatorname{otp}(M_{\mathrm{diag}} \cap \lambda_0) = \lambda_0$ in plain `ZF + rBC(λ₀)` (zero `DC`).
