# Wave 37 Gen-48 — Track 3 (`LW-154`) Research Note

**Scope:** Strictly plain `ZF + rBC(λ₀)` (zero `AC`, `DC`, `SR`, `TR`, `ZFR`).
**Lean Module:** `Gen48Track3Cores.lean` (`namespace Wave37Gen48`, Lean `v4.36.0`, zero imports, zero `structure`, zero `inductive`, zero `omega`, zero `by_cases`, zero `Classical`, zero `Nat.add_left_cancel`, zero `sorry`).
**Literature Calibration:** `ZF + DC + rBC(λ)` and `ZFR + λ-DC` remain **OPEN** in the literature.

## 1. Summary of Verified Theorems (8/8 Pure `ZF`, Zero Axioms)

1. **`crit_derived_ultrafilter_boolean_and_unbounded_zero_dc`**
   For the derived critical ultrafilter $U_h(A) :\iff \kappa \in h(A)$ on $\kappa = \operatorname{crit}(h) < \lambda_0$, $U_h$ is closed under binary intersections, decides $A$ vs. $\kappa \setminus A$, and every $A \in U_h$ is unbounded in $\kappa$ (hence contains at least two distinct ordinals $\alpha_1 < \alpha_2 < \kappa$).
2. **`crit_derived_ultrafilter_is_true_V_kappa_complete_zero_dc`**
   Every `< κ`-indexed family $Z : \gamma' \to \mathcal{P}(\kappa)$ in $V$ ($\gamma' < \kappa$) lies in $V_{\kappa+2} \subseteq V_{\lambda_0}$; elementarity gives $I = \bigcap_{\xi < \gamma'} Z(\xi) \in U_h$ (**true $V$-$\kappa$-completeness**, zero `DC`).
3. **`rbc_stage_is_limit_of_true_V_measurable_cardinals_zero_dc`**
   Under plain `ZF + rBC(λ₀)` (zero `DC`), $\lambda_0$ is unconditionally a limit of true $V$-measurable cardinals.
4. **`rbc_measurable_crit_blocks_kappa_into_P_gamma_prime_zero_dc`**
   For any $\gamma' < \kappa$ and any map $g : \kappa \to (\gamma' \to \mathrm{Bool})$, the $U_h$-truth profile stabilizes $g$ on a set $I \in U_h$ containing two distinct ordinals $\alpha_1 < \alpha_2 < \kappa$, refuting every injection $\kappa \hookrightarrow \mathcal{P}(\gamma')$.
5. **`rbc_forces_hartogs_of_powerset_below_lambda0_zero_dc`**
   Zero-`DC` strong-limit Hartogs floor below $\lambda_0$: neither $\lambda_0$ nor $V_{\lambda_0}$ injects into $\mathcal{P}(\gamma')$ for any $\gamma' < \lambda_0$.
6. **`zf_rbc_kills_kwp1_on_every_set_with_hartogs_powerset_eq_lambda0_zero_dc`**
   Cross-track `LW-149` + `LW-154` fusion: any set $Y$ with $\aleph(Y) = \aleph(\mathcal{P}(Y)) = \lambda_0$ admits no `KWP₁` injection $Y \hookrightarrow \mathcal{P}(\gamma)$ for any ordinal $\gamma$.
7. **`rbc_proves_arbitrary_finite_increasing_measurable_chains_zero_dc`**
   Pure `Nat` induction (zero `DC`) yields strictly increasing length-$n$ chains $\alpha < \kappa_0 < \dots < \kappa_n < \lambda_0$ of true $V$-measurable cardinals for every finite $n : \mathrm{Nat}$.
8. **`measurable_enumeration_below_lambda0_has_full_order_type_lambda0_zero_dc`**
   If $\operatorname{Meas}^V \cap \lambda_0$ had order-type $\eta < \lambda_0$ via the unique 0-definable order-isomorphism $e : \eta \xrightarrow{\sim} \operatorname{Meas}^V \cap \lambda_0$, choosing `rBC(λ₀)` cutoff $\alpha = \eta$ gives $h$ with $\eta < \kappa = \operatorname{crit}(h) < \lambda_0$ fixing $e$ and every $\xi < \eta$. Since $\kappa \in \operatorname{Meas}^V \cap \lambda_0$, $\kappa = e(\xi)$ for some $\xi < \eta < \kappa$, yielding $h(\kappa) = h(e(\xi)) = h(e)(h(\xi)) = e(\xi) = \kappa$, contradicting $\kappa < h(\kappa)$. Thus $\operatorname{otp}(\operatorname{Meas}^V \cap \lambda_0) = \lambda_0$ in plain `ZF + rBC(λ₀)` (zero `DC`).
