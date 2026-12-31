# Wave 37 Gen-31 (Track 2 / `LW-102`): Paired `(G_S, B)` Rank-`λ+3` Pullback Up to `μ < θ_{λ+2}`, Stone-Density Pruning, & Second-Order Cliff Cores

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen31Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Paired `(G_S, B)` Rank-`λ+3` Pullback Beyond `λ` Up to `μ < θ_{λ+2}` (Without `h(u) = k₀(u)`)

Testing whether rank-$\lambda+3$ coding can reach $\mu < \theta_{\lambda+2}$ without same-fiber agreement $h(u) = k_0(u)$ on $V_{\lambda+2}$:
1. **Exact Fiber-Equivariance Algebra (`paired_GS_B_fiber_pullback` & `paired_GS_B_rep_independent`):**
   Given a PWO $B \in V_{\lambda+2}$ of length $\mu < \theta_{\lambda+2}$ and any $\mu$-sequence $\langle R_\xi \in \mathrm{PWO}(V_{\lambda+2}) : \xi < \mu \rangle$ coded into the single rank-$\lambda+3$ set
   $$G_S := \{(u, y) \in \operatorname{dom}(B) \times V_{\lambda+2} : y \in R_{|u|_B}\} \in V_{\lambda+3},$$
   placing the **paired** condition $(G_S, B) \in \operatorname{ran}(h^+)$ into $\mathcal{S}^*(s)$ and shifting by $J'_{k_0}$ yields $h^+(C_S^*) = k_0^+(G_S)$ **and** $h(B) = k_0(B)$. For every $\xi \in \operatorname{Fix}(J'_{k_0}) \cap \mu$ and any representative $u \in \operatorname{dom}(B)$ with $|u|_B = \xi$:
   - $|h(u)|_{k_0(B)} = |h(u)|_{h(B)} = h(|u|_B) = h(\xi) = J'_{k_0}(\xi) = \xi$ (since $\mu < \Theta_B$ puts $\xi \in L_{\Theta_B}(V_{\lambda+1}, B)$ where $j_{h, C}^{(2)}$ agrees with $J'_{k_0}$);
   - Because $G_S$ is constant on each $B$-rank fiber, elementarity of $k_0^+$ implies $(k_0^+(G_S))_w = k_0^+(R_\xi)$ for every $w$ with $|w|_{k_0(B)} = \xi$;
   - Hence $h^+((C_S^*)_u) = (h^+(C_S^*))_{h(u)} = (k_0^+(G_S))_{h(u)} = k_0^+(R_\xi)$ **with zero requirement that $h(u) = k_0(u)$**, and injectivity of $h^+$ ensures $(C_S^*)_u$ is independent of the choice of representative $u$.
2. **Exact Dual Remaining Walls (`no_B_in_V2_reaches_theta2`):**
   - **Choice wall ($\lambda < \mu < \theta_{\lambda+2}$):** `M_2 + λ-DC` yields $\mathsf{AC}_\lambda$ (not $\mathsf{AC}_\mu$ for $\mu > \lambda$), and Moschovakis Coding Lemma is unavailable in $L(V_{\lambda+3})$ without $\mathrm{AD}^{L(V_{\lambda+3})}$.
   - **Rank-$\lambda+2$ PWO ceiling ($\mu = \theta_{\lambda+2}$):** Even under $\mathsf{AC}_{<\theta_{\lambda+2}}$, by definition of $\theta_{\lambda+2} := \Theta(V_{\lambda+1})^{\mathcal{L}_3}$ **no** $B \in V_{\lambda+2}$ satisfies $\operatorname{otp}(B) = \theta_{\lambda+2}$, leaving $[\theta_{\lambda+2}, \theta_{\lambda+3})$ beyond single-$B$ indexing.

## 2. Pure-`ZF` Stone-Density Pruning & Second-Order Cliff Cores (`M2_theta3_stone_density_pruning.md`, `M2_second_order_cliff_and_sharp_lifting.md`)

1. **Min-Crit Ascent, Self-Exclusion Witness Separation, & Proper `W`-Growth (`min_crit_ascent_excludes_fixed_crit`, `self_exclusion_witness_ne_k`, `W_proper_growth_from_self_exclusion`):**
   Along the Stone-pruning sequence $X_{\xi+1}$, $k \in X_{\xi+1} \implies \beta_\xi < \operatorname{crit}(k)$ (forcing $\beta_{\xi+1} > \beta_\xi$ and $\xi^* \le \lambda$); self-exclusion $k \notin J'_k(P)$ forces every witness $k' \in J'_k(P)(s_0)$ to satisfy $k' \neq k$, and at $P = S_{W, \gamma_\infty^*}$ forces proper growth $J'_k(W) \neq W$.
2. **Unbounded Sharp Lower Bound & `D_diag` Dichotomy (`otp_W_not_lt_theta2`, `alpha_D_diag_dichotomy`):**
   Unbounded sharp budgets $\alpha < \Theta_R < \operatorname{otp}(W)$ for all $\alpha < \theta_{\lambda+2}$ prove $\neg(\operatorname{otp}(W) < \theta_{\lambda+2})$; and $\gamma \le \kappa$ combined with $D_{\mathrm{diag}} \in \mu_k \iff \gamma = \kappa$ yields the exact dichotomy $\gamma < \kappa \iff D_{\mathrm{diag}} \notin \mu_k$.
