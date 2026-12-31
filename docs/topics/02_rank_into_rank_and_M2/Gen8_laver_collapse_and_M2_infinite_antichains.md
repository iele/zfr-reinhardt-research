# Wave 37 Gen-8 (Tracks 1 & 2): 1-Generator Laver Algebra Collapse `p_n = (k^+)^n(k) = k_n`, `ZFC + I_0` Calibration of `k_0 = \mathrm{id}`, Pure-`ZF` Infinitude of `\mathcal{T}^*(s_0, k_0)`, & Door I-a Floor Cofinality

## 1. Scope & Provenance
- **Target Theories:**
  - **Track 1 (`LW-32`):** Pure `ZF` (zero `AC`, zero `DC`, zero `DC_E`) over $W = L(E)[k]$ and $W = L(E)[P_0]$ ($E = V_{\lambda+2}^W$, $\lambda$ even infinite) under bare $\Sigma_1\text{-}V_{\lambda+3}$.
  - **Track 2 (`LW-33`):** Pure `ZF` (zero `AC`, zero `DC_\omega`) inside $M_2 = \mathcal{L}_3[i \upharpoonright V_{\lambda+4}]$ ($\mathcal{L}_3 = L(V_{\lambda+3})$) under Regime I and Stone-isolation.
- **Lean 4 Verification:** All 18 Track 1 & Track 2 algebraic cores verified in [`Wave37Gen8Cores.lean`](../../../lean/standalone_cores/Wave37Gen8Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` exit `0`; all 12 Track 1 theorems strictly zero axioms).

---

## 2. Track 1 — Full 1-Generator LD Laver Algebra `\mathcal{LD}_1` Collapse & `k_0 = \mathrm{id}` Calibration (`LW-32`)

### Theorem 8.1B-1 & 8.1B-2 (1-Generator LD Action Identity, Power-Squaring Collapse, & Word Reflection)
*Work in pure `ZF` (zero `AC`, zero `DC`, zero `DC_E`) for even infinite $\lambda$, $E := V_{\lambda+2}^W$, and $W = L(E)[k]$ ($k \in \mathcal{E}_0(E)$), with nontrivial internal $k^+ : V_{\lambda+3}^W \prec_{\Sigma_1} V_{\lambda+3}^W$ satisfying $k^+(k) = k \star k$. Define the left-iterated power sequence $p_0 := k,\, p_{n+1} := k \star p_n$ and the iterated squaring sequence $k_0 := k,\, k_{n+1} := k_n \star k_n$. Then:*
1. *(Universal 1-Generator LD Action Identity):* For **every** 1-variable $(\star)$-word $w$,
   $$k^+\big(\operatorname{eval}(w, k)\big) \;=\; \operatorname{eval}(w, k \star k) \;=\; k \star \operatorname{eval}(w, k) \qquad (\text{`Wave37Gen8Cores.kplus_eval_eq_star_k_eval`}).$$
2. *(Exact Power-Squaring Collapse & Laver Degree-2 Identity):* For **every** $n < \omega$,
   $$p_n \;=\; (k^+)^n(k) \;=\; k_n \qquad (\text{`leftPow_eq_iter_kplus`, `leftPow_eq_sqSeq`}),$$
   reproducing at $n = 2$ Laver's identity **$k \star (k \star k) = (k \star k) \star (k \star k)$** (`laver_identity_deg2`). Along $\langle p_n : n < \omega \rangle$, $\operatorname{crit}(p_n) = \kappa_n(k)$ is strictly increasing and strictly aperiodic (`power_crits_strictly_increasing`).
3. *(General 1-Variable LD Word Reflection):* For **every** $m < \omega$ and **every** 1-variable $(\star)$-word $w$ satisfying $\operatorname{eval}(w, k) = (k^+)^m(k) = p_m$ (i.e., every word in the $\mathcal{LD}_1$-equivalence class of $w_m$), one-step $\Sigma_1$-reflection along $(k^+)^m$ yields $h \in \mathcal{E}_0(E)$ solving $\operatorname{eval}(w, h) = k$ (`sigma1_reflect_ld_word_solution`).
   *(Caution: Left-associated powers $k^{[1]} = k,\, k^{[n+1]} = k^{[n]} \star k$ diverge from $p_{n-1}$ at $n = 3$, where $\operatorname{crit}((k \star k) \star k) = \kappa_0 < \kappa_2 = \operatorname{crit}(p_2)$.)*

### Exact Calibration of Direct `k_0([f]_{\mu_k}) := k^+(f)(s)` Evaluation & `k_0 = \mathrm{id}`
- For any $A \in E = V_{\lambda+2}^W$ in $W = L(E)[P_0]$ with internal $k^+ : V_{\lambda+3}^W \prec_{\Sigma_1} V_{\lambda+3}^W$, every PWO $R \in M_A = L(V_{\lambda+1}^W, A)$ of $V_{\lambda+1}^W$ flat-codes into $E$, and every $f : \mathcal{E}(V_\lambda^W) \to E$ lies in $V_{\lambda+3}^W$. Hence $k_0([f]_{\mu_k}) := k^+(f)(s)$ defines an elementary factor map $\mathrm{Ult}_0(L_{\Theta^{M_A}}(V_{\lambda+1}^W, A), \mu_k) \to L_{\Theta^{M_{k(A)}}}(V_{\lambda+1}^W, k(A))$ directly inside $V_{\lambda+3}^W$ (zero outer ultrapower, zero `DC_E`).
- **`DEAD-BY-ZFC-MODEL` Ruling on $\Theta_0$-Continuity Refutations of $k_0 = \mathrm{id}$:** Under `ZFC + I_0(\lambda)`, taking $j = j_\mu : L(V_{\lambda+1}) \prec L(V_{\lambda+1})$ to be the ultrapower embedding by an $I_0$-derived ultrafilter $\mu$ on $\mathcal{E}(V_\lambda)$ satisfies **$k_0 = \mathrm{id}$ literally** across all of $L(V_{\lambda+1})$ (fixing $\Theta_0$ and preserving $\kappa_0$-continuity). Thus without $\mu_k \in L(E)$, $k_0 = \mathrm{id}$ cannot be refuted by $\Theta^{M_A}$-continuity or boundedness alone.

---

## 3. Track 2 — Pure-`ZF` Infinitude of `\mathcal{T}^*(s_0, k_0)` & Door I-a Floor Cofinality (`LW-33`)

### Theorem G8-1 (Pure-`ZF` Infinitude of $\mathcal{T}^*(s_0, k_0)$ & Arbitrarily Large Finite Twin-Section Antichains)
*Assume Regime I in $M_2$ (pure `ZF`, zero `AC`, zero `DC_\omega`). Fix $s_0 \in D_P$ and $k_0 := k_{s_0}$.*
1. *(Zero-Choice Finite-Intersection Step Extension):* For any finite tuple $h_1^*, \dots, h_n^* \in \mathcal{T}^*(s_0, k_0) \setminus \{k_0\}$ ($n < \omega$), injectivity of $h \mapsto \mu_h$ (`P2(2)`) yields $A_i \in \mu_{k_0} \setminus \mu_{h_i^*}$ ($A_i \subseteq \mathcal{E}_0 \subseteq V_{\lambda+1}$, hence $A_i \in V_{\lambda+2}$) whose intersection $A_* := \bigcap_{i=1}^n A_i \in V_{\lambda+2}$ lies in $\mu_{k_0} \setminus \bigcup_{i=1}^n \mu_{h_i^*}$ (`finite_inter_separates`, 0 axioms). Feeding $G := G_P$ and $A_0 := A_*$ into `LW-23`(3)(d) yields $h_{n+1}^* \in \mathcal{T}^*(s_0, k_0) \setminus \{k_0, h_1^*, \dots, h_n^*\}$ (`twin_section_step_extends`, 0 axioms).
2. *(Arbitrarily Large Finite Antichains & Infinitude):* For every $N < \omega$, there exist $N$ pairwise distinct twin sections $h_1^*, \dots, h_N^* \in \mathcal{T}^*(s_0, k_0) \setminus \{k_0\}$ whose defining sets $\{W, W_{C_1^*}, \dots, W_{C_N^*}\}$ form an $(N+1)$-element inclusion antichain (`twin_section_finite_antichain`). Neither $\mathcal{T}^*(s_0, k_0)$ nor $\{W_{C^*} : h^* \in \mathcal{T}^*(s_0, k_0)\}$ can be covered by any finite set in pure `ZF` (`twin_section_not_finite`).
   *(Note: $(h_2^*)^+(k_1) = k_0^+(k_1)$ holds automatically via $C_2^* \upharpoonright k_0(D_P) = G_P \upharpoonright k_0(D_P)$, so Theorem G8-1 bypasses `LW-30`'s $r_2 = h_1^*$ branch directly via finite filter intersections; upgrading infinitude to Dedekind-infinitude $\omega \hookrightarrow \mathcal{T}^*(s_0, k_0)$ without `DC_\omega` remains open.)*

### Theorem G8-2 (Exact $\Theta_B$-Supremum & Cofinal $\kappa$-Complete $M_2$-Ultrafilters Below $\theta_{\lambda+2}$)
*In $M_2$ (pure `ZF`, zero `AC`, zero `DC_\omega`):*
1. For every $B \in V_{\lambda+2}$, $\Theta_B := \Theta(V_{\lambda+1})^{L(V_{\lambda+1}, B)} < \theta_{\lambda+2}$, and by flat coding of PWOs of $V_{\lambda+1}$ into $V_{\lambda+2}$ plus well-foundedness absoluteness,
   $$\sup_{B \in V_{\lambda+2}} \Theta_B \;=\; \Theta(V_{\lambda+1})^{L(V_{\lambda+2})} \;=\; \Theta(V_{\lambda+1})^{\mathcal{L}_3} \;=\; \theta_{\lambda+2}.$$
2. Under Stone-isolation ($U_{P, A_0}(s_0) = \{k_0\}$, e.g. Regime I), at the Door I-a floor $\mu = \operatorname{otp}(W) = \theta_{\lambda+2}$, for **every** $\beta < \theta_{\lambda+2}$ there exists a limit ordinal $\zeta_0 \in (\beta, \theta_{\lambda+2})$ with $\operatorname{cf}^{M_2}(\zeta_0) = \operatorname{cf}^{\mathcal{L}_3}(\zeta_0) \ge \kappa$ carrying a genuine $\kappa$-complete nonprincipal cofinal $M_2$-ultrafilter ($\tilde{U}_{2A}$ or $\tilde{U}_{2B}$) (`unbounded_cofinal_ultrafilters_below_mu`, 0 axioms).
