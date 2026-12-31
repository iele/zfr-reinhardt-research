# Wave 37 Gen-25 (Track 2 / `LW-84`): Tarski–Vaught `H_\Theta` Coherence Shield, Hull-Ceiling Elimination of Case-B Cofinal Blowup, & Case-A `\xi_{\mathrm{div}}` Ascent in `M_2`

## 1. Tarski–Vaught Term Absoluteness on `H_\Theta`

Following Gen-24's calibration (`LW-81`: $\ell_\gamma \upharpoonright L_{\gamma_*}(V_{\lambda+3}) = \ell_{h^*, \gamma_*}$ is constant below $\gamma_* \ge \gamma_\infty^*$), define the parameter-free $V_{\lambda+3}$-definable ordinal hull in $L_{\Theta_3}(V_{\lambda+3})$:
$$H_\Theta := \mathrm{Hull}^{L_{\Theta_3}(V_{\lambda+3})}\big(V_{\lambda+3} \cup \{V_{\lambda+3}\}\big) \cap \Theta_3.$$

- **Pointwise Constancy on $H_\Theta$ (`hull_ordinal_ell_constant`, `divergence_above_gamma_star_and_outside_hull`):**
  For every $\gamma \in C_{\mathrm{elem}}$ ($L_\gamma(V_{\lambda+3}) \prec L_{\Theta_3}(V_{\lambda+3})$) and every $\xi = t^{L_{\Theta_3}}(x, V_{\lambda+3}) \in H_\Theta$ ($x \in V_{\lambda+3}$), elementarity places $\xi \in L_\gamma(V_{\lambda+3})$ with $\xi = t^{L_\gamma}(x, V_{\lambda+3})$. Because $\ell_\gamma \upharpoonright V_{\lambda+3} = (h^*)^+$,
  $$\ell_\gamma(\xi) = t^{L_\gamma}\big((h^*)^+(x),\, V_{\lambda+3}\big) = t^{L_{\Theta_3}}\big((h^*)^+(x),\, V_{\lambda+3}\big)$$
  is **strictly independent of $\gamma$**. Hence on any unbounded $I \subseteq_{\mathrm{unb}} I_{\mathrm{full}}(h^*)$, the least divergence ordinal $\xi_{\mathrm{div}}(I)$ satisfies both $\xi_{\mathrm{div}}(I) \ge \gamma_*$ and $\xi_{\mathrm{div}}(I) \notin H_\Theta$.

## 2. Hull-Ceiling Theorem & Iterative Case-A Ascent

1. **Hull-Ceiling Theorem (`hull_ceiling_kills_case_B`, `unbounded_hull_kills_case_B_globally`):**
   Whenever a hull ordinal $\zeta \in H_\Theta$ bounds $\xi_0 < \zeta$, constancy $\ell_\gamma(\zeta) \equiv \zeta_* < \Theta_3$ plus strict monotonicity of $\ell_\gamma$ forces $\ell_\gamma(\xi_0) < \zeta_* < \Theta_3$ across all $\gamma \in I$, eliminating Case-B cofinal blowup $\lim_{\gamma \to \Theta_3} \ell_\gamma(\xi_0) = \Theta_3$.
2. **Case-A Iterative Ascent (`case_A_strictly_raises_xi_div`, `hull_boundedness_dichotomy`):**
   Whenever $\gamma \mapsto \ell_\gamma(\xi_{\mathrm{div}}(I))$ is bounded below some $\Xi < \Theta_3$ on an unbounded subset of $I$, $\Theta_3$-regularity pigeonhole stabilizes $\ell_\gamma(\xi_{\mathrm{div}}(I))$ on an unbounded $I' \subseteq_{\mathrm{unb}} I$ and strictly raises $\xi_{\mathrm{div}}(I') > \xi_{\mathrm{div}}(I)$. Note that because $\gamma_0 := \min C_{\mathrm{elem}} < \gamma_1^* \le \gamma_* < \Theta_3$ satisfies $L_{\gamma_0}(V_{\lambda+3}) \prec L_{\Theta_3}(V_{\lambda+3})$, every $\zeta \in H_\Theta$ already lies below $\gamma_0 < \gamma_*$, isolating why ordinals $\xi \ge \gamma_*$ escape $H_\Theta$-ceilings and framing the Gen-26 check on $M_2$'s extended hull $X_{M_2}$ and Gen-5 twisted self-application rigidity.

## 3. Lean 4 Kernel Verification

All 7 theorems in `Wave37Gen25.Track2` ([`Wave37Gen25Cores.lean`](../../../lean/standalone_cores/Wave37Gen25Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
