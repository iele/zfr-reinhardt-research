# Wave 37 Gen-9 (Track 2): Canonical Power-Set Injection `\Psi : \mathcal{T}^*(s_0, k_0) \hookrightarrow \mathcal{P}(J'_{k_0}(\mu))^{\mathcal{L}_3}`, Pure-`ZF` Linear Order `<_{\mathcal{T}^*}`, & Weak Dedekind-Infinitude at `\mu = \theta_{\lambda+2}`

## 1. Scope & Provenance
- **Target Theory:** Pure `ZF` (zero `AC`, zero `DC_\omega`, zero `WO(V_\lambda)`) inside $M_2 = \mathcal{L}_3[i \upharpoonright V_{\lambda+4}^{\mathcal{L}_3}]$ ($\mathcal{L}_3 = L(V_{\lambda+3})$) under Regime I.
- **Lean 4 Verification:** All 8 algebraic cores (`psi_injective`, `lex_irrefl`, `lex_trans`, `lex_trichotomous_ext`, `twin_section_strict_linear_order`, `subset_absoluteness_via_surjection`, `cofinal_range_no_max`, `weak_dedekind_infinite_via_cofinal_zeta0`) verified in [`Wave37Gen9Cores.lean`](../../../lean/standalone_cores/Wave37Gen9Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**; 6/8 strictly zero axioms).

---

## 2. Theorem G9-1 — Explicit Power-Set Injection `\Psi` & Pure-`ZF` Strict Linear Order `<_{\mathcal{T}^*}`

**Theorem G9-1 (Pure `ZF` in $M_2$, Regime I).**
*Let $\mu := \operatorname{otp}(W) < \Theta_3$, so $\operatorname{otp}(J'_{k_0}(W)) = J'_{k_0}(\mu) < \Theta_3$ with canonical order-isomorphism $e_{J'_{k_0}(W)} : J'_{k_0}(\mu) \xrightarrow{\sim} J'_{k_0}(W)$. Define $\Psi : \mathcal{T}^*(s_0, k_0) \to \mathcal{P}(J'_{k_0}(\mu))$ by $\Psi(h^*) := e_{J'_{k_0}(W)}^{-1}[W_{C_{h^*}^*}]$. Then:*
1. *(Explicit Pure-`ZF` Power-Set Injection & $\mathcal{L}_3$-Codomain Absoluteness):* $\Psi$ is injective (`Wave37Gen9Cores.psi_injective`, 0 axioms), and since $\mathcal{P}(\alpha)^{M_2} = \mathcal{P}(\alpha)^{\mathcal{L}_3}$ for every $\alpha < \Theta_3$ (via $V_{\lambda+3} \twoheadrightarrow \alpha$ in $\mathcal{L}_3$ and $V_{\lambda+4}^{M_2} = V_{\lambda+4}^{\mathcal{L}_3}$, `subset_absoluteness_via_surjection`),
   $$\Psi : \mathcal{T}^*(s_0, k_0) \;\hookrightarrow\; \mathcal{P}\big(J'_{k_0}(\mu)\big)^{\mathcal{L}_3},$$
   with $J'_{k_0}(\mu) < \theta_{\lambda+3}$ across Door I-a ($\theta_{\lambda+2} \le \mu < \theta_{\lambda+3}$) and **$\mathcal{T}^*(s_0, k_0) \hookrightarrow \mathcal{P}(\theta_{\lambda+2})^{\mathcal{L}_3}$** at the Door I-a floor $\mu = \theta_{\lambda+2}$. Moreover, on the $\mathcal{L}_3$-internal pruned core $\mathcal{T}_{\mathcal{L}_3}(s_0, k_0) \in \mathcal{L}_3$ (`LW-39`), $\mathcal{A}_\mu^* := \Psi_{\mathrm{int}}[\mathcal{T}_{\mathcal{L}_3}(s_0, k_0)] \in \mathcal{L}_3$ is an $\mathcal{L}_3$-internal $\subseteq$-antichain in $\mathcal{P}(J'_{k_0}(\mu))^{\mathcal{L}_3}$.
2. *(Parameter-Definable Strict Linear Order):* Pulling back the lexicographic strict linear order $X <_{\mathrm{lex}} Y :\iff \min(X \triangle Y) \in Y$ on $\mathcal{P}(J'_{k_0}(\mu))$ along $\Psi$ endows $\mathcal{T}^*(s_0, k_0) \subseteq \mathcal{F}_3(s_0) \subseteq V_{\lambda+3}$ with an **explicit parameter-definable strict linear order $<_{\mathcal{T}^*}$** in pure `ZF` (`twin_section_strict_linear_order`).

---

## 3. Theorem G9-2 — Weak Dedekind-Infinitude & Dual Hartogs Bound at `\mu = \theta_{\lambda+2}`

**Theorem G9-2 (Pure `ZF` in $M_2$, Regime I).**
*At the Door I-a floor $\mu = \operatorname{otp}(W) = \theta_{\lambda+2}$ (where $\theta_{\lambda+2} < \Theta_2^{(\emptyset)} \le \Theta_2^{(C_{h^*}^*)}$ for every $h^* \in \mathcal{T}^*(s_0, k_0) \setminus \{k_0\}$, requiring no auxiliary $R_\alpha$):*
1. *(Canonical Cofinal Disagreement Surjection):* The single parameter-definable pure-`ZF` map
   $$\zeta_0 : \mathcal{T}^*(s_0, k_0) \setminus \{k_0\} \longrightarrow \theta_{\lambda+2}, \qquad \zeta_0(h^*) := \min\big\{\zeta < \theta_{\lambda+2} : j_{h^*, C_{h^*}^*}^{(2)}(\zeta) \neq J'_{k_0}(\zeta)\big\},$$
   is total on $\mathcal{T}^*(s_0, k_0) \setminus \{k_0\}$, and by `LW-33` Theorem G8-2 its range $Z_0 := \operatorname{ran}(\zeta_0) \subseteq \theta_{\lambda+2}$ is **cofinal in $\theta_{\lambda+2}$** (`cofinal_range_no_max`, $\operatorname{otp}(Z_0) \ge \operatorname{cf}^{M_2}(\theta_{\lambda+2}) \ge \omega$).
2. *(Weak Dedekind-Infinitude & Dual Hartogs Bound):* Consequently, in pure `ZF` (zero `AC`, zero `DC_\omega`), $\mathcal{T}^*(s_0, k_0)$ is **weakly Dedekind-infinite** with dual Hartogs number $\aleph^*(\mathcal{T}^*(s_0, k_0)) > \operatorname{otp}(Z_0) \ge \operatorname{cf}^{M_2}(\theta_{\lambda+2}) \ge \omega$ (strictly strengthening `LW-33` Theorem G8-1's non-finiteness), and $\mathcal{P}(\mathcal{T}^*(s_0, k_0))$ is **Dedekind-infinite** via the explicit fiber injection $\alpha \mapsto \zeta_0^{-1}[\{e_{Z_0}(\alpha)\}]$ ($\alpha < \operatorname{otp}(Z_0)$, `weak_dedekind_infinite_via_cofinal_zeta0`, 0 axioms).
   *(Remaining obstruction: upgrading weak Dedekind-infinitude to full Dedekind-infinitude $\omega \hookrightarrow \mathcal{T}^*(s_0, k_0)$ without `DC_\omega` requires a well-order or canonical fiber section on $\mathcal{T}^*(s_0, k_0)$.)*
