# Wave 37 Gen-28 (Track 3 / `LW-94`): Cofinal Sub-`\kappa_0(d_1)` Sliced Critical-Point Spectrum `f_{1, >\alpha}` (`\alpha < \kappa_0(d_1)`) & Local Critical-Point Limit Theorem

## 1. Pure-`ZF` Default-Top Sliced Critical-Point Family `\langle f_{1, >\alpha} : \alpha < \kappa_0(d_1) \rangle`

For every $\alpha < \kappa_0(d_1) = \operatorname{crit}(d_1) < \operatorname{crit}(r)$, define $f_{1, >\alpha} : (\nu, \Gamma_1) \to \lambda + 1$ inside $(V_{K_1}, \in)$ by
$$f_{1, >\alpha}(\beta) := \min\big\{\operatorname{crit}(t) : t \in \mathcal{R}_{G_1^{(n)}(\beta)}^{(1)}(\beta) \;\land\; \alpha < \operatorname{crit}(t) < \lambda\big\}$$
when nonempty, and default value $\lambda$ otherwise. Because $\alpha < \kappa_0(d_1) < \operatorname{crit}(r)$, both $d_1$ and $r$ fix $\alpha$ and fix $f_{1, >\alpha}$:

1. **Universal Strict Lower Bound (`sliced_lower_bound`):**
   At every $\beta \in (\nu, \Gamma_1)$, $f_{1, >\alpha}(\beta) > \alpha$ (including default $\lambda > \kappa_0(d_1) > \alpha$), so $f_{1, >\alpha}^{-1}[\alpha + 1] = \emptyset \notin W$, forcing $\alpha + 1 \le \theta_{\mathrm{top}}^{f_{1, >\alpha}}(W)$ and $\alpha < \theta_{\mathrm{top}}^{f_{1, >\alpha}}(W)$.
2. **Subcase B1 & 2-Step Persistent Branch-1 Sandwich (`subcaseB1_sliced_sandwich`, `persistent_branch1_sliced_sandwich`):**
   - On Subcase B1 ($d_1(W) = W \implies \operatorname{Fix}_{\Gamma_1}(d_1) \in W$), $d_1 \upharpoonright V_{G_1^{(n)}(\beta)}$ competes with $\operatorname{crit}(d_1) = \kappa_0(d_1) > \alpha$, forcing $\alpha < \theta_{\mathrm{top}}^{f_{1, >\alpha}}(W) < \kappa_0(d_1)$ for every $\alpha < \kappa_0(d_1)$.
   - On 2-step persistent Branch 1 ($r$ fixes $W, d_1(W), d_1^2(W)$), $r \upharpoonright V_{G_1^{(n)}(\beta)}$ competes with $\operatorname{crit}(r) > \kappa_0(d_1) > \alpha$ (`LW-85` high-branch kill), and $d_1(\alpha) = \alpha$ preserves `LW-82`'s 2-step $d_1$-catapult, again forcing $\alpha < \theta_{\mathrm{top}}^{f_{1, >\alpha}}(W) < \kappa_0(d_1)$ for every $\alpha < \kappa_0(d_1)$.

## 2. `\kappa_0(d_1)` as a Limit of Local `(1_{n,1})`-Critical Points & Pushforward Divergence

- **Cofinal Spectrum & Local Critical Limit (`kappa0_eq_sup_sliced_spectrum`, `sliced_gives_local_crit_in_interval`):**
  Whenever Subcase B1 or 2-step persistent Branch 1 occurs, $\sup_{\alpha < \kappa_0(d_1)} \theta_{\mathrm{top}}^{f_{1, >\alpha}}(W) = \kappa_0(d_1)$ and every interval $(\alpha, \kappa_0(d_1))$ contains local $(1_{n,1})$-critical points $f_{1, >\alpha}(\beta)$.
- **Pushforward Contrast vs. $U_{e_1}$ (`sliced_pushforward_ne_f1_pushforward`, `ue1_sliced_pushforward_eq_f1`):**
  At $U_{e_1}$, $(f_{1, >\alpha})_*(U_{e_1}) = (f_1)_*(U_{e_1}) = U_{d_1, \kappa_1}$ is constant across all $\alpha < \kappa_0(d_1)$, whereas on $W$ with $\theta_{\mathrm{top}}^{f_1}(W) \le \alpha$, $(f_{1, >\alpha})_*(W) \neq (f_1)_*(W)$ separates into cofinally many distinct pushforwards below $\kappa_0(d_1)$.

## 3. Lean 4 Kernel Verification

All 7 theorems in `Wave37Gen28.Track3` ([`Wave37Gen28Cores.lean`](../../../lean/standalone_cores/Wave37Gen28Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
