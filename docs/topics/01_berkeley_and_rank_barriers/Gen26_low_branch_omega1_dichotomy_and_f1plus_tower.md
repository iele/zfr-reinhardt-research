# Wave 37 Gen-26 (Track 3 / `LW-88`): Zero-`DC` `\omega_1`-Completeness Dichotomy on `\theta_{\mathrm{top}}(W) \in (0, \kappa_0(d_1))` & Higher-Height Pushforward `f_1^+(\beta) := \mu_\lambda^{(1)}(\beta)`

## 1. Zero-`DC` `\omega_1`-Completeness Dichotomy on the Surviving Low Regime `(0, \kappa_0(d_1))`

Following Gen-25's complete annihilation of the high branch $[e_1(\lambda(d_1)), \lambda]$ (`LW-85`), every Subcase B1 witness and every 2-step persistent Branch-1 witness satisfies $\eta_* := \theta_{\mathrm{top}}(W) < \kappa_0(d_1)$:

1. **Positivity (`theta_top_pos`):** Since $f_1^{-1}[0] = \emptyset \notin W$, $0 < \theta_{\mathrm{top}}(W) < \kappa_0(d_1)$ holds unconditionally.
2. **Principal-Successor Case (`successor_theta_top_principal_fiber`, `successor_fiber_fixed_constructive`):**
   If $\eta_* = \xi_* + 1$, then $f_1^{-1}[\xi_* + 1] \setminus f_1^{-1}[\xi_*] = f_1^{-1}[\{\xi_*\}] \in W$, so $(f_1)_*(W)$ is **principal** at a single critical point $\xi_* < \kappa_0(d_1)$ ($m_1^{(n)}(\beta) = \xi_*$ for $W$-almost all $\beta < \Gamma_1$), and every $g \in \mathcal{R}_{K_1}^{(1)}(\Gamma_1)$ fixing $W$ fixes $\xi_*$.
3. **Uncountable-Cofinality Limit Case (`limit_theta_top_uncountable_cof`):**
   If $\eta_* = \delta_* < \kappa_0(d_1)$ is a limit ordinal, pure-`ZF` $\omega_1$-completeness of $W \in \mathcal{W}_{\Gamma_1}^{(K_1)}$ rules out any cofinal $\omega$-sequence $\eta_k < \delta_*$ (as $f_1^{-1}[\delta_*] = \bigcup_{k<\omega} f_1^{-1}[\eta_k] \in W$ would force $f_1^{-1}[\eta_k] \in W$ for some $k$, violating minimality of $\delta_*$). Thus $\operatorname{cf}(\delta_*) > \omega$ in pure `ZF`, and $(f_1)_*(W)$ restricts to a uniform $\omega_1$-complete non-principal ultrafilter on $\delta_* < \kappa_0(d_1)$.

## 2. Higher-Height Critical-Point Function `f_1^+(\beta) := \mu_\lambda^{(1)}(\beta)`

Auditing [`cross_height_semigroup_and_least_rbc_cofinality.md`](cross_height_semigroup_and_least_rbc_cofinality.md) line 65 confirms the strict hierarchy
$$\kappa_0(d_1) < \mu_\lambda^{(1)}(\Gamma_1) < c^*_1 < \kappa_1(d_1) = d_1(\kappa_0(d_1)) = e_1(\kappa_0(d_1)).$$
Because each $\Sigma_{20}$-closed stage $\theta_\xi^{(n)} > \lambda$, every $\beta \in (\nu, \Gamma_1)$ satisfies $G_1^{(n)}(\beta) + \omega \cdot \lambda < \theta_{\omega^2 \cdot ((1 \oplus \beta) + 2) + 1}^{(n)} < G_1^{(n)}(\beta + 1) < \delta_1 < K_1$, making $f_1^+(\beta) := \mu_\lambda^{(1)}(\beta)$ $\Sigma_2$-definable in $(V_{K_1}, \in)$ from $(\lambda, h, \nu, 1, \Gamma_1)$ and fixed by both $d_1$ and $r$:

- **Ordered Dual Upper Bound (`f1_le_f1plus_theta_top`, `fixed_uf_theta_top_f1plus_lt_crit`):** Since $f_1(\beta) < f_1^+(\beta)$ on $(\nu, \Gamma_1)$ and $g \upharpoonright V_{G_1^{(n)}(\beta) + \omega\cdot\lambda}$ competes in $f_1^+(\beta)$ on $\operatorname{Fix}_{\Gamma_1}(g) \cap (\nu, \Gamma_1)$, every $g \in \mathcal{R}_{K_1}^{(1)}(\Gamma_1)$ fixing uniform $W$ forces $\theta_{\mathrm{top}}^{f_1}(W) \le \theta_{\mathrm{top}}^{f_1^+}(W) < \operatorname{crit}(g)$ (in particular $< \kappa_0(d_1)$ across Subcase B1 and 2-step persistent Branch 1).
- **Non-Normal Seed Pushforward on $U_{e_1}$ (`ue1_theta_top_f1plus_eq_kappa0`):** Since $\kappa_0(d_1) < e_1(f_1^+)(\Gamma_1) = \mu_\lambda^{(1)}(\Gamma_1) < e_1(\kappa_0(d_1))$, $\theta_{\mathrm{top}}^{f_1^+}(U_{e_1}) = \kappa_0(d_1)$ while $(f_1^+)_*(U_{e_1})$ is a non-normal $\kappa_0(d_1)$-complete ultrafilter on $\kappa_0(d_1)$ with seed $\mu_\lambda^{(1)}(\Gamma_1) > \kappa_0(d_1)$.

## 3. Lean 4 Kernel Verification

All 7 theorems in `Wave37Gen26.Track3` ([`Wave37Gen26Cores.lean`](../../../lean/standalone_cores/Wave37Gen26Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
