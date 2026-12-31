# Wave 37 Gen-25 (Track 3 / `LW-85`): Complete Annihilation of the High Branch `e_1(\lambda(d_1)) \le \theta_{\mathrm{top}}(W) \le \lambda` via the `n_g(W) = 0` Clock Lemma

## 1. Zero-`DC` Proof That `g(W) = W \implies \theta_{\mathrm{top}}(W) < \operatorname{crit}(g)`

In Wave 37 Gen-23 and Gen-24 (`LW-79`, `LW-82`), covariance of $\theta_{\mathrm{top}}(W) := \min\{\eta \le \lambda : f_1^{-1}[\eta] \in W\}$ and the 2-step $d_1$-catapult wiped out $[\kappa_0(d_1), e_1(\lambda(d_1)))$ for 2-step persistent Branch 1 (and Subcase B1), leaving two candidate regimes: the low branch $\theta_{\mathrm{top}}(W) < \kappa_0(d_1)$ and the high branch $e_1(\lambda(d_1)) \le \theta_{\mathrm{top}}(W) \le \lambda$.

Combining [`cross_height_rank_hull_analysis.md`](cross_height_rank_hull_analysis.md) Theorems 1(2) and 2(1) with [`cross_height_semigroup_and_least_rbc_cofinality.md`](cross_height_semigroup_and_least_rbc_cofinality.md) §3 **completely annihilates the high branch** in strictly plain `ZF + rBC(λ_min)`:

1. **Clock-Zero Equivalence (`fixed_uf_implies_ng_eq_zero`):**
   For every $g \in \mathcal{R}_{K_1}^{(1)}(\Gamma_1)$, $\Gamma_1 = \bigcup_{m<\omega} \operatorname{Fix}_{\Gamma_1}(g_{(m)})$, and $\omega_1$-completeness of $W \in \mathcal{W}_{\Gamma_1}^{(K_1)}$ (proved in pure `ZF` via $g_k := \max(0, g - k)$ in $\omega^{\Gamma_1}/W$) yields a finite clock $n_g(W) := \min\{m < \omega : \operatorname{Fix}_{\Gamma_1}(g_{(m)}) \in W\} < \omega$. If $g(W) = W$ and $n_g(W) = k + 1 > 0$, then $\operatorname{Fix}_{\Gamma_1}(g_{(k)}) \notin W$ pushes via $g$ to $\operatorname{Fix}_{\Gamma_1}(g_{(k+1)}) \notin g(W) = W$, contradiction. Thus $g(W) = W \implies n_g(W) = 0 \implies \operatorname{Fix}_{\Gamma_1}(g) \in W$.

2. **Competing Restriction Below `\operatorname{crit}(g)` (`fix_mem_implies_s_lt_crit_mem`, `fixed_uf_theta_top_lt_crit`):**
   Every uniform $W \in \mathcal{W}_{\Gamma_1}^{(K_1)}$ (`LW-70`) satisfies $(\nu, \Gamma_1) \in W$. For every $\beta \in \operatorname{Fix}_{\Gamma_1}(g) \cap (\nu, \Gamma_1)$, $G_1^{(n)}(\beta) + 5 < \delta_1 < K_1$ and $\mu_1^{\mathrm{lim}} = \max(\nu, 1 + \omega) = \nu$, so $g \upharpoonright V_{G_1^{(n)}(\beta)}$ competes in $f_1(\beta) = m_1^{(n)}(\beta)$, giving $f_1(\beta) \le \operatorname{crit}(g)$. Since $g(f_1(\beta)) = f_1(\beta) \neq \operatorname{crit}(g)$, $f_1(\beta) < \operatorname{crit}(g)$ holds on $\operatorname{Fix}_{\Gamma_1}(g) \cap (\nu, \Gamma_1) \in W$, forcing $f_1^{-1}[\operatorname{crit}(g)] \in W$, $\theta_{\mathrm{top}}(W) \le \operatorname{crit}(g)$, and hence $\theta_{\mathrm{top}}(W) < \operatorname{crit}(g)$ unconditionally.

## 2. Verification for Both `g = d_1` and `g = r`

Both $d_1 \upharpoonright V_{K_1}$ and $r := e_1(s \upharpoonright V_{K_1}) \upharpoonright V_{K_1}$ belong to $\mathcal{R}_{K_1}^{(1)}(\Gamma_1)$ (as $s$ and $e_1$ fix $(\lambda, h, \nu, 1)$, $e_1(s) \upharpoonright (\Gamma_1+1) = d_1^+(s) \upharpoonright (\Gamma_1+1)$ fixes $\Gamma_1$, and $\operatorname{crit}(r) = d_1(c^*_1) < \lambda(d_1) \le \lambda$):

- **All $r$-Fixed Uniform Ultrafilters (`high_branch_annihilated_for_r_fixed`, `subcaseA_fixed_low_band_dichotomy`):** Every $r$-fixed uniform $W$ (both Subcase A and Subcase B1) satisfies $\theta_{\mathrm{top}}(W) < \operatorname{crit}(r) \le e_1(\lambda(d_1))$, **100% eliminating the high branch $[e_1(\lambda(d_1)), \lambda]$**.
- **Subcase B1 & 2-Step Persistent Branch 1 (`subcaseB1_theta_top_lt_kappa0`, `persistent_branch1_forces_theta_top_lt_kappa0`):** Every Subcase B1 witness and every 2-step persistent Branch-1 witness satisfies **$\theta_{\mathrm{top}}(W) < \kappa_0(d_1)$ unconditionally** (wiping out all of $[\kappa_0(d_1), \lambda]$ with zero remaining disjunction).

## 3. Lean 4 Kernel Verification

All 7 theorems in `Wave37Gen25.Track3` ([`Wave37Gen25Cores.lean`](../../../lean/standalone_cores/Wave37Gen25Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
