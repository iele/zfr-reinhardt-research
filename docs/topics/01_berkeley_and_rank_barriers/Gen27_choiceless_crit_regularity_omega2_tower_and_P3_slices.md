# Wave 37 Gen-27 (Track 3 / `LW-91`): Pure-`ZF` Regularity of `\operatorname{crit}(g)`, Transfinite `\omega^2`-Tower Strict Principal-Successor Jump, & `P3(a)–(b)` Critical-Tail Slice Obstructions

## 1. Pure-`ZF` Regularity of `\operatorname{crit}(g)` & the Bounded `\omega^2`-Tower `f_1^{(\zeta)}(\beta)`

1. **Zero-`AC` Regularity of $\kappa = \operatorname{crit}(g)$ (`crit_regular_choiceless`):**
   For any $g : V_\eta \prec_{\Sigma_2} V_\eta$ ($\eta > \kappa + \omega$) with $\operatorname{crit}(g) = \kappa$ and any $\delta < \kappa$, every map $c : \delta \to \kappa$ lies in $V_{\kappa+\omega}$ and satisfies $g(c) = c$, preventing $\sup \operatorname{ran}(c) = \kappa$. Thus $\operatorname{cf}(\operatorname{crit}(g)) = \operatorname{crit}(g) > \omega^2$ in pure `ZF`.
2. **Transfinite $\omega^2$-Tower & Strict Principal-Successor Jump (`f_tower_mono_theta_top`, `f_sup_lt_crit_by_regularity`, `principal_successor_forces_strict_tower_jump`, `omega_principal_chain_jumps_past_sup`):**
   Between $G_1^{(n)}(\beta)$ and $G_1^{(n)}(\beta + 1) < \delta_1 < K_1$, the $\omega^2$ stages $H_{1,\zeta}(\beta) := \theta_{\omega^2 \cdot ((1 \oplus \beta) + 2) + \zeta}^{(n)}$ define $f_1^{(\zeta)}(\beta) < f_1^{(\zeta+1)}(\beta)$ ($\zeta < \omega^2$) fixed by all $g \in \mathcal{R}_{K_1}^{(1)}(\Gamma_1)$, with $F_{\sup}(\beta) := \sup_{\zeta<\omega^2} f_1^{(\zeta)}(\beta) < \operatorname{crit}(g)$ on $\operatorname{Fix}_{\Gamma_1}(g) \cap (\nu, \Gamma_1)$ by regularity of $\operatorname{crit}(g)$, yielding
   $$\theta_{\mathrm{top}}^{(0)}(W) \le \theta_{\mathrm{top}}^{(1)}(W) \le \cdots \le \theta_{\mathrm{top}}^{(\zeta)}(W) \le \cdots \le \theta_{\mathrm{top}}^{F_{\sup}}(W) < \operatorname{crit}(g)$$
   ($< \kappa_0(d_1)$ on Subcase B1 and 2-step persistent Branch 1). Every principal-successor stage $\theta_{\mathrm{top}}^{(\zeta)}(W) = \xi_\zeta + 1$ forces strict jump $\theta_{\mathrm{top}}^{(\zeta+1)}(W) > \xi_\zeta + 1$, and an $\omega$-long principal chain forces $\theta_{\mathrm{top}}^{(\omega)}(W) > \sup_{k<\omega} \theta_{\mathrm{top}}^{(k)}(W)$ via `LW-88` (`\operatorname{cf} > \omega` at limit values).

## 2. Audit of `Gen-4 TARGET BRIDGE LEMMA` Tail Slices (`audits/cross_height_hull_ruling.md` P3(a)–(b))

- **`p3a_tail_slice_never_d0_fixed`:** For every $\eta \in \operatorname{Fix}_\lambda(d_0)$ (including $\eta = \lambda(d_0)$), $\mu_{1,>\eta}^0(\Gamma) = \min\operatorname{crit}[Z_{\mathrm{ext},>\eta}^+(\Gamma)]$ moves strictly under $d_0$ ($\mu_{1,>\eta}^0(\Gamma) < d_0(\mu_{1,>\eta}^0(\Gamma)) = \mu_{1,>\eta}^0(L)$), proving $d_0(Z_{\mathrm{ext},>\eta}^+(\Gamma)) \neq Z_{\mathrm{ext},>\eta}^+(\Gamma)$ unconditionally.
- **`p3b_no_d0_fixed_slice_when_lamd0_eq_lam`:** Any nonempty $d_0$-fixed $Y \subseteq Z_{\mathrm{ext}}^+(\Gamma)$ forces $\lambda(d_0) < \min\operatorname{crit}[Y] < \lambda$, ruling out all such $Y$ whenever $\lambda(d_0) = \lambda$.

## 3. Lean 4 Kernel Verification

All 7 theorems in `Wave37Gen27.Track3` ([`Wave37Gen27Cores.lean`](../../../lean/standalone_cores/Wave37Gen27Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
