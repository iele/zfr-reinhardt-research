# Wave 37 Gen-6: Sharp `DC_E` Preimage Suzuki Kill of `\Sigma_2\text{-}V_{\lambda+3}`, `\Sigma_1` `\star`-Square-Root Descent, & `M_2` Twin-Section Antichain / EM-Agreement Hulls

## 1. Scope & Provenance
- **Target Theories:**
  1. $W = L(E)[P_0] \models \mathrm{ZF}$ ($E = V_{\lambda+2}^W, P_0 \in H_{\lambda+3}^W$) at the $\Sigma_1 / \Sigma_2\text{-}V_{\lambda+3}$ boundary (upgrading Wave 9-B Thm 3.1 and Wave 12 Thm R2-1).
  2. $M_2 = \mathcal{L}_3[i \upharpoonright V_{\lambda+4}]$ and bare $\mathrm{ZF} + (V_{\lambda+3} \prec V_{\lambda+3})$ in **100% pure `ZF`** (zero `AC`, zero `DC_\omega`, zero `WO(V_\lambda)`, upgrading `LW-12` & `LW-23`).
- **Lean 4 Verification:** All 10 abstract cores verified in [`Wave37Gen6Cores.lean`](../../../lean/standalone_cores/Wave37Gen6Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` exit `0`, 9/10 theorems **zero axioms**, 1/10 standard metatheory only).

---

## 2. Part I — `L(E)[P_0]` Constructibility Cliff (`LW-26`)

### Theorem 1A-1 (Sharp `DC_E` Preimage Suzuki Refutation of `\Sigma_2\text{-}V_{\lambda+3}` in `L(E)[P_0]`)
*Work in pure `ZF` (no `AC`, no global `DC`). Let $\lambda$ be an even infinite ordinal and let $W = L(E)[P_0] \models \mathrm{ZF} + \mathrm{DC}_E$, where $E := V_{\lambda+2}^W$, $P_0 \in H_{\lambda+3}^W$, and $\mathrm{DC}_E$ denotes length-$\omega$ Dependent Choices strictly on $E$. Then $W$ admits **no** nontrivial internal $k^+ \in W$ with $k^+ : V_{\lambda+3}^W \prec_{\Sigma_2} V_{\lambda+3}^W$.*

*Proof.*
1. Code $P_0 \in H_{\lambda+3}^W$ via a surjection $\sigma : E \twoheadrightarrow \mathrm{tc}(\{P_0\})$ and Quine–Rosser flat pairing into $Q_0 \in V_{\lambda+3}^W$ so $W = L(E)[Q_0] = L(E \cup \{E, Q_0\})$. By $\Sigma_1$-elementarity, $k^+$ fixes $E, V_{\lambda+1}^W, V_\lambda^W, \lambda$ with $\operatorname{crit}(k^+) < \lambda$. Put $Q_1 := k^+(Q_0)$.
2. Define $\Psi^*(Q, E) \equiv \exists h, P \in V_{\lambda+3}^W\,[(1)^* \land (2)^* \land (3)^* \land (4)^* \land (5) \land \mathrm{Fix}(h, E, V_{\lambda+1}^W, \lambda) \land h^+(P) = Q]$, where $Y = h^+(X)$ is Goldberg–Schlutzenberg's (*JEMS* 2024, Lem. 4.7(3) / Def. 4.8) $\Delta_0(E, h)$ formula, $(1)^*$–$(4)^*$ rewrite every comprehension term $\{e \in E : \dots\}$ explicitly via $\forall Z \in V_{\lambda+3}^W\,(\forall e \in E\,(e \in Z \leftrightarrow \dots) \to \dots)$ and include $\mathrm{Func}(g) \to \mathrm{Func}(h^+(g))$, so $(1)^*$–$(4)^*$ are literally $\Pi_1$ over $V_{\lambda+3}^W$. Thus $\Psi^*(Q, E)$ is strictly $\Sigma_2$.
3. Witnessed at $Q_1$ by $(k^+ \upharpoonright E, Q_0)$, $\Sigma_2$-elementarity reflects $\Psi^*$ to $Q_0$, yielding $h, P \in V_{\lambda+3}^W$ with $h^+(P) = Q_0$.
4. Form $U_h^* := \{A \in V_{\lambda+3}^W : s_h^* \in h^+(A)\} \in W$. If $\mathrm{Ult}(W, U_h^*)$ were ill-founded, Wave 9-B Core 4 (pure `ZF`, zero choice) extracts from any minimalless $F \subseteq \gamma^E$ an $E$-indexed subfamily $F_0 = \{f_a : a \in E\}$ still lacking a $U_h^*$-minimal element. One application of `DC_E` + countable completeness $(2)^*$ produces an infinite strictly descending ordinal sequence (`Wave37Gen6Cores.dc_E_refutes_minimalless_family`), contradiction.
5. Zero-`AC_E` Łoś via $(3)^*$–$(4)^*$ and $\mathrm{OD}^W(u, E, Q_0)$ strata gives $W$-definable nontrivial $j_{U_h^*} : W \prec M_h^* \subseteq W$ with $Q_0 = h^+(P) = j_{U_h^*}(P) \in M_h^*$, forcing $W = L(E)[Q_0] \subseteq M_h^* \subseteq W$, contradicting Suzuki's Theorem. $\blacksquare$

### Theorem 1B-1 (Depth-1 `\Sigma_1`-Reflected `\star`-Square-Root Descent in `L(E)[k]`)
*In pure `ZF` for even infinite $\lambda$, if $W = L(E)[k]$ ($E = V_{\lambda+2}^W, k \in \mathcal{E}_0(E)$) admits nontrivial internal $k^+ : V_{\lambda+3}^W \prec_{\Sigma_1} V_{\lambda+3}^W$ with $k^+(k) = k \star k$, then reflecting the $\Sigma_1(E, \mathrm{Sat}_E, Q)$ formula $\exists h \in V_{\lambda+3}^W\,(h \in \mathcal{E}_0(E) \land h(\lambda) = \lambda \land \exists \alpha \in \lambda\,(h(\alpha) > \alpha) \land h \star h = Q)$ from $k \star k$ to $k$ yields $h_1 \in \mathcal{E}_0(E)$ with $h_1 \star h_1 = k$ and $\operatorname{crit}(h_1) < h_1(\operatorname{crit}(h_1)) = \operatorname{crit}(k)$ (`Wave37Gen6Cores.sigma1_star_sqrt_drops_crit`).*

### Exact Quantifier Obstructions Isolated
- **Pure-`ZF` (`\neg\mathrm{DC}_E`) `\Pi_2 \to \Sigma_3` Wall:** In $V_{\lambda+2}$-preserving $M^\dagger = L(E_0(\lambda))[k]$, $\operatorname{cf}(\Theta) = \omega$ refutes $\mathrm{AC}_\omega(E)$ and hence refutes $\mathrm{DC}_E$. Replacing countable completeness by true well-foundedness preservation $\mathrm{WFPres}(h) \equiv \forall {\prec} \in V_{\lambda+3}^W\,(\mathrm{WF}(\prec) \to \mathrm{WF}(h^+(\prec)))$ turns $\Pi_1 \to \Pi_1$ under $\forall {\prec}$ into **$\Pi_2$**, raising $\exists h, P$ back to **$\Sigma_3$**.
- **Bare `\Sigma_1\text{-}V_{\lambda+3}` `\Pi_1`-Hardness Wall:** By Cantor's theorem, no single existential witness $u \in V_{\lambda+3}^W = \mathcal{P}^W(E)$ can bundle universal quantification over $\mathcal{P}^W(E)$, leaving $(1)^*$–$(4)^*$ $\Pi_1$-hard over $V_{\lambda+3}^W$.

---

## 3. Part II — `M_2` Door I-a EM-Hull Squeeze, Twin-Section Antichain, & Finite Diamond-Rank (`LW-27`)

### Theorem G6-1 (Pure-`ZF` `\operatorname{cf}^{\mathcal{L}_3}(\Theta_2^{(G)}) = \omega`, EM-Agreement Hull, & Door I-a Exclusion Set)
1. For every $G \in V_{\lambda+3}$ in $M_2$, $(X_G^{(2)})^\# \in V_{\lambda+3}^{\mathcal{L}_3}$ deterministically computes $t_n^{(2)}(G) := \sup(\{t^{M_G^{(2)}}(a, G, \iota_0^{(2)}(G), \dots, \iota_{n-1}^{(2)}(G)) : a \in V_{\lambda+2}\} \cap \Theta_2^{(G)}) < \Theta_2^{(G)}$ inside $L_{\eta_G^{(2)}}(V_{\lambda+2}, G) \subseteq L_{\gamma_0}(V_{\lambda+3})$, proving **$\operatorname{cf}^{\mathcal{L}_3}(\Theta_2^{(G)}) = \operatorname{cf}^{M_2}(\Theta_2^{(G)}) = \omega$** (zero `AC_\omega`).
2. *(Strictly `M_0`-escaping):* For any $s_0 \in D_P$, $k_0 \in P(s_0)$, $G \in \operatorname{Fix}(J'_{k_0}) \cap V_{\lambda+3}$, and any $V_{\lambda+1}$-indexed family $\mathcal{B}^* = \{B_x : x \in V_{\lambda+1}\} \subseteq V_{\lambda+2}$ flat-coded as $B^* \in V_{\lambda+2}$, the `LW-23`(3) witness $h^* \in (\mathcal{F}_3(s_0) \setminus \{k_0\}) \cap \mathcal{S}_T(s_0)$ with $h^*(B^*) = k_0(B^*)$ satisfies
   $$j_{h^*, G}^{(2)} \upharpoonright \mathcal{H}_G^{(2)}(\mathcal{B}^*) = J'_{k_0} \upharpoonright \mathcal{H}_G^{(2)}(\mathcal{B}^*) \qquad \Big(\mathcal{H}_G^{(2)}(\mathcal{B}^*) := \mathrm{Hull}^{L_{\eta_G^{(2)}}(V_{\lambda+2}, G)}\big(V_{\lambda+1} \cup \mathcal{B}^* \cup \{V_{\lambda+2}, G\} \cup \{\iota_n^{(2)}(G)\}_{n<\omega}\big)\Big),$$
   fixing every $t_n^{(2)}(G)$ and forcing the Case-2 / Door I-a least disagreement $\zeta_0$ to satisfy $\zeta_0 \notin \mathrm{cl}_{<\kappa}^{\mathcal{L}_3}(\mathcal{H}_G^{(2)}(\mathcal{B}^*) \cap \Theta_2^{(G)})$. Because $\omega \times V_{\lambda+1} \times \omega \hookrightarrow V_{\lambda+1}$, $\operatorname{otp}(\mathcal{H}_G^{(2)}(\mathcal{B}^*) \cap \Theta_2^{(G)}) < \theta_{\lambda+2}$ always, so Door I-a ($\theta_{\lambda+2} \le \operatorname{otp}(W) < \theta_{\lambda+3}$) survives cleanly.

### Theorem G6-2 (Regime I Twin-Section Antichain Law & Symmetric-Difference Escape)
Under Regime I in $M_2$, for any two twin-section generators $h_1^*, h_2^* \in \mathcal{T}^*(s_0, k_0)$ with defining sets $W_i := W_{C_i^*} = \operatorname{Fix}(\ell_{h_i^*, \gamma}) \cap J'_{k_0}(W)$:
1. **$W_1 \subseteq W_2 \iff h_1^* = h_2^*$** (`Wave37Gen6Cores.twin_section_antichain`, zero axioms);
2. Whenever $h_1^* \neq h_2^*$, there exists $\beta \in W_1 \setminus W_2$ such that $\ell_{h_1^*, \gamma}(\beta) = \beta < \ell_{h_2^*, \gamma}(\beta)$ and **$\ell_{h_2^*, \gamma}(\beta) \notin J'_{k_0}(W)$** (hence $\ell_{h_2^*, \gamma}(\beta) \notin W_1 \cup W_2 \cup W$ and $(\ell_{h_2^*} \circ \ell_{h_1^*})(\beta) \notin \operatorname{Fix}(J'_{k_1}) \cup J'_{k_0}(W)$, `Wave37Gen6Cores.twin_section_diff_leaves_JW`);
3. For any $\mu < \theta_{\lambda+2}$, choosing $h_1^*, h_2^*$ via $B := R_\mu$ forces $e_W[\mu] \subseteq W_1 \cap W_2 \cap W$ while $S_{W_1 \cap W_2, \gamma_\infty^*}(s_0) \supseteq \{h_1^*, h_2^*\}$.

### Theorem G6-3 (Finite-Level `V_{\lambda+3}` Diamond-Rank Ladder)
In pure $\mathrm{ZF} + (V_{\lambda+3} \prec V_{\lambda+3})$, for every $n \ge 1$, iterating $C^*_{n, \alpha+1} := C^*_{n, \alpha} \cap h^*_{\mathcal{F}_n}(C^*_{n, \alpha})$ from $C^*_{n, 0} := D_n$ halts at $\alpha_n^* \le \lambda$, satisfying $C^*_\alpha \subseteq C^*_{n+1, \alpha} \subseteq C^*_{n, \alpha}$, $\eta^*(s) \le \eta^*_{n+1}(s) \le \eta^*_n(s) \le \operatorname{crit}(s)$, and $\forall k \in \mathcal{F}_n(s_0)\,(k(\eta_n^*)(s_0) < \eta_n^*(s_0))$ (`Wave37Gen6Cores.finite_diamond_rank_antitone`, zero axioms).
