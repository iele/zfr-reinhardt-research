# Wave 37 Gen-30 (Track 2 / `LW-99`): Simultaneous Multi-`α` Bonus R-2 Under `M₂ + λ-DC` & Branching-Section Stratification

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen30Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Simultaneous Multi-`α` Bonus R-2 Under `M₂ + λ-DC` (`\implies \mathsf{AC}_\lambda`) Across `|S| ≤ λ` Slices

Resolving the Gen-29 bounded-slice selection question inside **`M₂ + λ-DC`**:
1. **Selection + Single-`G_S` Rank-`λ+3` Coding (`single_G_S_pulls_back_all_lambda_slices`):**
   Because $\lambda\text{-DC} \implies \mathsf{AC}_\lambda$ (`M2_lambda_dc_regimeI_obstructions.md` Prop 1), for **any** slice $S = \{\alpha_\xi : \xi < \lambda\} \subseteq \operatorname{Fix}(J'_{k_0}) \cap \theta_{\lambda+3}$ of cardinality $|S| \le \lambda$, $\mathsf{AC}_\lambda$ chooses a uniform sequence $\langle R_\xi \in \mathrm{PWO}(V_{\lambda+2}) : \xi < \lambda \rangle$ with $\operatorname{otp}(R_\xi) = \alpha_\xi$. This $\lambda$-sequence codes into a **single** set
   $$G_S := \{(\xi, x) : \xi < \lambda \land x \in R_\xi\} \in V_{\lambda+3}$$
   ($\operatorname{rk}(G_S) \le \lambda + 2 < \lambda + 3$). Placing $G_S \in \operatorname{ran}(h^+)$ inside $\mathcal{S}^*(s)$ (as in `M2_disjoint_image_and_twin_section.md` Thm 3(1), line 78) and shifting by $J'_{k_0}$ yields a single pullback $h^+(C_S^*) = k_0^+(G_S)$. Because every $h \in \mathcal{F}_3(s_0)$ agrees with $k_0$ on $V_{\lambda+1}$ ($h^+(\xi) = s_0(\xi) = k_0^+(\xi)$ for all $\xi < \lambda$), this single pullback yields
   $$h^+\big((C_S^*)_\xi\big) = k_0^+\big((G_S)_\xi\big) = k_0^+(R_\xi) \qquad (\forall \xi < \lambda)$$
   **simultaneously with zero coding barrier in $V_{\lambda+3}$**.
2. **Simultaneous Pointwise Fixity & Cardinality Ceiling (`lambda_dc_multi_alpha_simultaneous_fix`, `slice_size_lambda_strictly_below_theta3`):**
   Applying `P2(1)` ($J_1(\ell(x)) = \ell(x) \implies \ell(x) = x$) to $\ell(\operatorname{otp}((C_S^*)_\xi)) = J_0(\alpha_\xi)$ forces $\ell(\alpha_\xi) = \alpha_\xi$ **simultaneously for every $\xi < \lambda$**. The exact remaining ceiling under `M₂ + λ-DC` is purely cardinal: $\lambda < \theta_{\lambda+2} < \theta_{\lambda+3}$, so $\mathsf{AC}_\lambda$ cannot extend simultaneous selection across all $\theta_{\lambda+3}$ fixed points.

## 2. Pure-`ZF` Branching-Section & `W₀`-Collapse Cores (`M2_branching_sections_and_W0_collapse.md`)

1. **Exact Pullback Cancellation (`pullback_cancellation_exact`, Thm 1(1)):**
   Agreement $J'_k \upharpoonright \mu = j_{s_0, B}^{\mathrm{prop}} \upharpoonright \mu$ together with $e_W[\mu] \subseteq W \subseteq X_{M_2} \subseteq \operatorname{Fix}(J'_k)$ forces $J'_k(e_W)(j_{s_0, B}^{\mathrm{prop}}(\alpha)) = e_W(\alpha)$ for all $\alpha < \mu$.
2. **Single-Ordinal `δ`-Drop, Universal `δ_min` Movement, & Gapless `ρ_P` Stratification (`single_ordinal_delta_drop`, `delta_min_never_fixed`, `gapless_rho_P_stratification`, Thm 2(2)–(4)):**
   In pure `ZF` (zero `DC`), $\delta(k_2) < \sigma(k_2) \le \delta(k_1) < \sigma(k_1)$ gives strict drop $\delta(k_2) < \delta(k_1)$ and disjointness of $[\eta_W, \sigma(k_2))$ from $[\delta(k_1), \sigma(k_1))$; well-foundedness forbids any $k' \in U_{P, A_0}(s_0)$ from fixing $\delta_{\min}$; and any $\delta$-minimal $k_1 \in P_{\ge \alpha}(s_0)$ achieves $\rho_P(k_1) = \alpha$ with zero gaps.
3. **Regime-I Section-Preserver Equivariance (`regimeI_section_preserver_equivariance`, Thm 4(2)(d)):**
   For any $k \in \mathcal{C}_{G_P}(s_0)$ satisfying $k^+(k_t) = k_{s_0}^+(k_t)$, the agreement subalgebra $\operatorname{Eq}(k, k_{s_0})$ is closed under $k_t$.
