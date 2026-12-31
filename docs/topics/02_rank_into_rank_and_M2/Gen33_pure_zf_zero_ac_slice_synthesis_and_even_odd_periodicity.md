# Wave 37 Gen-33 (Track 2 / `LW-108`): Pure-`ZF` Zero-`AC` Synthesis (`LW-102` + `LW-105`) Eliminating `λ-DC` & `AC_μ` on Bounded Slices, Plus Even/Odd Periodicity Cores

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen33Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Pure-`ZF` Zero-`AC` Synthesis of `LW-102` + `LW-105` Inside Choiceless `M₂`

Fusing paired fiber pullback (`LW-102`) with single-$R_*$ rank-$0$-merge truncation (`LW-105`) inside **pure choiceless `ZF` $M_2$ (zero `λ-DC`, zero `AC`)**:
1. **Upgrade I — Eliminating `λ-DC` Completely on Bounded $|S| \le \lambda$ Slices (`upgrade1_pure_zf_slice_pullback`, `upgrade1_simultaneous_fixity`):**
   For **any** bounded slice $S \subseteq \operatorname{Fix}(J'_{k_0}) \cap [\omega, \beta_*)$ ($S \in M_2$, $\beta_* < \theta_{\lambda+3}$, $\mu := \operatorname{otp}(S) \le \lambda$), choosing **one** existential witness $R_* \in \mathrm{PWO}(V_{\lambda+2})$ of length $\ge \beta_*$ (finite logic in pure `ZF`, zero `λ-DC`!) defines
   $$G_S := \big\{(\xi, y) : \xi < \mu \land y \in R_*^{\langle \alpha_\xi \rangle}\big\} \in V_{\lambda+3}$$
   canonically via the unique increasing enumeration $\xi \mapsto \alpha_\xi$ of $S$. Placing the **single** sharp condition $\gamma_{\#(G_S)} \in W_b$ and $G_S \in \operatorname{ran}(h^+)$ into $\mathcal{S}^*(s)$ pulls back every $k_0^+(R_*^{\langle \alpha_\xi \rangle})$ via $h^+(\xi) = s_0(\xi) = k_0^+(\xi)$ ($\xi < \mu \le \lambda$) and fixes **every** $\alpha_\xi \in S$ simultaneously under $\ell_{h^*, \gamma}$ — **upgrading Gen-30's `LW-99` from `M₂ + λ-DC` to pure choiceless `ZF` $M_2$**.
2. **Upgrade II — Eliminating `AC_μ` Beyond `λ` Up to $\tilde{\mu} < \theta_{\lambda+2}$ (`upgrade2_paired_truncation_pullback`, `upgrade2_wall_remains_below_theta2_theta3`):**
   For **any** bounded slice $S \subseteq \operatorname{Fix}(J'_{k_0}) \cap [\omega, \beta_*)$ ($\beta_* < \theta_{\lambda+3}$) of order type $\mu < \theta_{\lambda+2}$ whose indices embed via $\xi \mapsto \delta_\xi \in \operatorname{Fix}(J'_{k_0}) \cap \tilde{\mu}$ ($\tilde{\mu} < \theta_{\lambda+2}$), choosing **one** $R_* \in \mathrm{PWO}(V_{\lambda+2})$ ($\operatorname{otp}(R_*) \ge \beta_*$) and **one** $B \in \mathrm{PWO}(V_{\lambda+2})$ ($\operatorname{otp}(B) = \tilde{\mu}$) defines $G_S \in V_{\lambda+3}$ in **pure `ZF` (zero `AC_μ`)**, and paired pullback $(G_S, B) \in \operatorname{ran}(h^+)$ simultaneously pulls back every $k_0^+(R_*^{\langle \alpha_\xi \rangle})$ without $h(u) = k_0(u)$. This strips away Choice completely and isolates the **true pure-`ZF` dual cardinal ceiling**: $\tilde{\mu} < \theta_{\lambda+2}$ and $\beta_* < \theta_{\lambda+3}$.

## 2. Even-Rank Tower & Schlutzenberg Periodicity Cores

1. **Even-Rank $\mathcal{L}_\omega \models \neg\mathsf{DC}_\omega$ & Strict Shift Descent $N_1 \subsetneq N$ (`even_rank_omega_no_dc_omega`, `even_rank_shift_descent_strict`, `even_rank_L_vlambda2_tower.md`):**
   $\mathsf{DC}_\omega$ in $\mathcal{L}_\omega$ extracts an internal branch $k : V_{\lambda+\omega} \prec V_{\lambda+\omega}$ contradicting Suzuki on $\mathrm{Ult}_0(\mathcal{L}_\omega, E_k)$, and $k_2 \in N \setminus N_1$ witnesses strict shift descent $N_1 \subsetneq N$.
2. **Irreflexivity Exclusion $j \notin \tilde{U}$ & Collection Collapse of Q18 (`fn15_j_not_in_Utilde_from_mu`, `collection_collapses_Q18`, `vlambda3_periodicity_and_schlutzenberg_models.md`):**
   Irreflexivity of $\sqsubset$ refutes $\mu_j \in \tilde{U}$ (hence $j \notin \tilde{U}$) at even $\eta$, and $\mathcal{H}_{\varepsilon+2} \models \mathsf{Collection}$ upgrades every $j \in \mathcal{E}_1(V_{\varepsilon+2})$ to full elementarity via Gaifman.
