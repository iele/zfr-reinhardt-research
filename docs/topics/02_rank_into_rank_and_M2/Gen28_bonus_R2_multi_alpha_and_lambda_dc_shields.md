# Wave 37 Gen-28 (Track 2 / `LW-93`): Bonus R-2 `G`-Dependence & Multi-`\alpha` Simultaneous Fixity, Iterated Twin Section `r_2 \notin \{k_0, h_2^*\}`, & `M_2 + \lambda\text{-DC}` Regime I Shields

## 1. Resolution of Bonus R-2 `G`-Dependence & Multi-`\alpha` Simultaneous Fixity (`LW-23`)

1. **`G`-Dependence of $C^*_{R_\alpha} := h^{-1}[k_0^+(R_\alpha)]$ (`independent_Cstar_allows_at_most_one_alpha`, `dependent_Cstar_separates_R_alpha`):**
   If $C^*$ were independent of $G = R_\alpha$, $\operatorname{otp}(C^*) = \alpha$ could trigger for at most one ordinal $\alpha$. Because $C^*_{R_\alpha} := h^{-1}[k_0^+(R_\alpha)] \in V_{\lambda+3}$ genuinely depends on $R_\alpha$, distinct $\alpha_1 \neq \alpha_2$ satisfying Bonus R-2 automatically yield distinct pullbacks $C^*_{R_{\alpha_1}} \neq C^*_{R_{\alpha_2}}$.
2. **Simultaneous Pointwise Fixity (`bonus_R2_multi_alpha_simultaneous_fix`):**
   Whenever a single lift $\ell = \ell_{h^*, \gamma}$ satisfies Bonus R-2 across a family $S \subseteq \mathrm{Fix}(J'_{k_0}) \cap \theta_{\lambda+3}$, Prosecutor P2(1) forces $S \subseteq \mathrm{Fix}(\ell)$ pointwise (whereas choosing one $h^*$ simultaneously across all $\alpha \in \mathrm{Fix}(J'_{k_0}) \cap \theta_{\lambda+3}$ requires fixing $\tilde{W} \supseteq \{\gamma_{\#(R_\alpha)} : \alpha \in S\}$, colliding with the $\Theta_B < \theta_{\lambda+2} < \theta_{\lambda+3}$ Stone-density budget when $|S| = \theta_{\lambda+3}$).

## 2. `M_2 + \lambda\text{-DC}` Regime I Calibrated Shields (`M2_lambda_dc_regimeI_obstructions.md`)

- **`iterated_twin_section_ne_k0_h2`:** In Theorem B-2(2), $(h_2^*)^+(r_2) = k_0^+(h_1^*)$ differs from both $(h_2^*)^+(k_0)$ and $(h_2^*)^+(h_2^*) = k_0^+(k_0)$, proving $r_2 \notin \{k_0, h_2^*\}$.
- **`pushforward_collapse_below_theta2`, `almost_ua_rank_climbing_compatible`, & `lambda_dc_branch_strictly_below_theta3`:** Machine-checks single-code pushforward constancy $f_*(\mu_{h_\alpha}) = f_*(\mu_{k_0})$ below $\theta_{\lambda+2}$, injective Ketonen-rank climbing evading slice-wise `AlmostUA` bounds $|U_\xi(\zeta_0)| < \lambda$, and why $\lambda\text{-DC}$ branch extraction ($\le \lambda < \Theta_3$) cannot span the height $\Theta_3$ of $T^*(h^*)$.

## 3. Lean 4 Kernel Verification

All 7 theorems in `Wave37Gen28.Track2` ([`Wave37Gen28Cores.lean`](../../../lean/standalone_cores/Wave37Gen28Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
