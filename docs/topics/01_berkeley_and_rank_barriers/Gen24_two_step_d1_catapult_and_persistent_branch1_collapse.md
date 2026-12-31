# Wave 37 Gen-24 (Track 3 / `LW-82`): Two-Step `d_1`-Catapult into `r`'s Forbidden Band `[\operatorname{crit}(r), e_1(\lambda(d_1)))` & Persistent Branch-1 Collapse

## 1. Two-Step `d_1`-Catapult Eliminating `[\kappa_0(d_1), \operatorname{crit}(r))`

In Wave 37 Gen-23 (`LW-79`), covariance $\theta_{\mathrm{top}}(g(W)) = g(\theta_{\mathrm{top}}(W))$ for $\theta_{\mathrm{top}}(W) := \min\{\eta \le \lambda : f_1^{-1}[\eta] \in W\}$ excluded $r$'s zero-fixity forbidden band $[\operatorname{crit}(r), e_1(\lambda(d_1)))$ on every $r$-fixed uniform $W \in \mathcal{F}_{\gamma_{2,\infty}}$. Recall the verified plain-`ZF + rBC(λ_min)` hierarchy at $\beta = 1$ (`LW-24`(2)(c)):
$$\kappa_0(d_1) < c^*_1 = \operatorname{crit}(s) < \kappa_1(d_1) = d_1(\kappa_0(d_1)) < d_1(c^*_1) = e_1(c^*_1) = \operatorname{crit}(r) < \kappa_2(d_1) = d_1^2(\kappa_0(d_1)) < d_1^2(c^*_1) < \lambda(d_1) \le e_1(\lambda(d_1)).$$

Splitting any $W \in \mathcal{F}_{\gamma_{2,\infty}}$ with $\theta_{\mathrm{top}}(W) \in [\kappa_0(d_1), \operatorname{crit}(r))$ at $c^*_1$ yields an unconditional 2-step catapult into $r$'s forbidden band:

1. **Case I (`catapult_case1_into_forbidden_band`, `catapult_kills_r_fixity_case1`):**
   If $c^*_1 \le \theta_{\mathrm{top}}(W) < \operatorname{crit}(r) = d_1(c^*_1)$, one application of $d_1$ puts
   $$\operatorname{crit}(r) = d_1(c^*_1) \;\le\; d_1(\theta_{\mathrm{top}}(W)) = \theta_{\mathrm{top}}(d_1(W)) \;<\; d_1(\operatorname{crit}(r)) = d_1^2(c^*_1) < \lambda(d_1) \le e_1(\lambda(d_1)),$$
   forcing $r(\theta_{\mathrm{top}}(d_1(W))) \neq \theta_{\mathrm{top}}(d_1(W))$, hence $r(d_1(W)) \neq d_1(W)$ and $d_1(\gamma_{2,\infty}) < \tilde{d}_1(\gamma_{2,\infty})$ (**Branch 1 broken in 1 step**).

2. **Case II (`catapult_case2_into_case1`, `two_step_d1_catapult_into_forbidden_band`, `catapult_kills_r_fixity_case2`):**
   If $\kappa_0(d_1) \le \theta_{\mathrm{top}}(W) < c^*_1$, one application of $d_1$ puts $c^*_1 < \kappa_1(d_1) \le \theta_{\mathrm{top}}(d_1(W)) < d_1(c^*_1) = \operatorname{crit}(r)$ (reducing directly to Case I), and a second application lands $\theta_{\mathrm{top}}(d_1^2(W))$ strictly inside $[\operatorname{crit}(r), e_1(\lambda(d_1)))$, forcing $r(d_1^2(W)) \neq d_1^2(W)$ (**Branch 1 broken in 2 steps**).

3. **Persistent Branch-1 Collapse (`persistent_branch1_collapses_theta_top_to_extremes`):**
   Whenever $W, d_1(W), d_1^2(W)$ are all $r$-fixed, the **entire interval $[\kappa_0(d_1), e_1(\lambda(d_1)))$ is wiped out** for $\theta_{\mathrm{top}}(W)$, collapsing $\theta_{\mathrm{top}}(W)$ to the same two extreme regimes as Subcase B1:
   $$\theta_{\mathrm{top}}(W) < \kappa_0(d_1) \quad\lor\quad e_1(\lambda(d_1)) \le \theta_{\mathrm{top}}(W) \le \lambda.$$

## 2. Exact Value `\theta_{\mathrm{top}}(U_{e_1}) = \kappa_0(d_1)`

By [`cross_height_rank_hull_analysis.md`](cross_height_rank_hull_analysis.md) Theorem 1(1), $(f_1)_*(U_{e_1}) = U_{d_1, \kappa_1}$ is a normal $\kappa_1$-complete non-principal ultrafilter on $\kappa_1 = \kappa_0(d_1)$, proving $\theta_{\mathrm{top}}(U_{e_1}) = \kappa_0(d_1)$ (`ue1_theta_top_eq_kappa0`).

## 3. Lean 4 Kernel Verification

All 7 theorems in `Wave37Gen24.Track3` ([`Wave37Gen24Cores.lean`](../../../lean/standalone_cores/Wave37Gen24Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
