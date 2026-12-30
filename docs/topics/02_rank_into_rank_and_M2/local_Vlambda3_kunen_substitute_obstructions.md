# Clean-Sheet Search for the Local Root (`ZF + (V_{λ+m} ≺ V_{λ+m}) ⊢ ⊥`, `m = 3, 4, ω`)

> **OVERALL VERDICT: `ALL 3 CANDIDATES KILLED — NO VIABLE LOCAL KUNEN SUBSTITUTE FOUND`**
> Every candidate was invented from first principles strictly outside `BANNED-01..87` and Final Kill-Shot Strike B, specified with explicit mathematical definitions and proof attempts toward `⊥`, and then ruthlessly audited across all four lethal checks (`I_0`/`M_0` survival, hidden Choice leak, blacklist/prior-wall reducibility, and step-by-step stress test). All three died on concrete, verified mathematical obstructions.

---

## 0. Blacklist & Prior-Wall Clearance Receipt
- Audited [`DEAD_AND_DONE_BLACKLIST.md`](../../DEAD_AND_DONE_BLACKLIST.md) (`BANNED-01..87`), [`DISTILLED_CORE.md`](../../DISTILLED_CORE.md) (Cores 1–5), and [`strike_B_lambda_dc_M2_regimeI_decapitation.md`](../final_killshot/strike_B_lambda_dc_M2_regimeI_decapitation.md).
- **Structural Boundary Criterion (Meta-Check 1):** Let $N = L(V_{\lambda+1}) \models \mathrm{ZF} + \lambda\text{-DC}$ under `ZFC + I_0(\lambda)` and $M_0 = N[j \upharpoonright V_{\lambda+2}]$. Any parameter-free (or $V_{\lambda+2}$-parametric) object $F \in V_{\lambda+3}$ whose definition is absolute from $V_{\lambda+3}^N$ to $V_{\lambda+3}^{M_0}$ already exists with $j(F) \in V_{\lambda+3}^N \subseteq V_{\lambda+3}^{M_0}$ alongside $j[V_{\lambda+2}^N] \in V_{\lambda+3}^{M_0}$, and hence cannot yield `⊥` via evaluation on $j[V_{\lambda+2}]$ alone. All three candidates target genuinely higher-rank or fiber-level structures beyond `M_0`, Ketonen-rank conservation, `C_2^*` collapse, and `AlmostUA`.

---

## 1. Candidate 1 — Pure-`ZF` Non-Well-Orderable Ulam Matrix on $\mathrm{PWO}(Y)$ & Derived-Ultrafilter / Discontinuity Squeeze

### 1.1 Explicit Mathematical Definition & Proof Attempt
For any set $Y$, let $\mathrm{PWO}(Y) \subseteq \mathcal{P}(Y \times Y)$ be the set of all prewellorderings of $Y$, with order type $\|\preceq\| < \Theta(Y)$ and rank map $\mathrm{rk}_\preceq : Y \twoheadrightarrow \|\preceq\|$. Define the **Choice-Free Ulam Matrix** indexed by $Y \times \Theta(Y)$:
$$U_{y, \beta} := \big\{\preceq \in \mathrm{PWO}(Y) : \mathrm{rk}_\preceq(y) = \beta\big\} \subseteq \mathrm{PWO}(Y) \qquad (y \in Y,\ \beta < \Theta(Y)).$$

**Verified Pure-`ZF` Lemma 1.1 (Choiceless Non-Well-Orderable Ulam Theorem).** *In pure `ZF` (zero `AC`/`DC`), for every set $Y$, every ordinal $\gamma \le \Theta(Y)$, and every $Y$-complete proper ultrafilter $\mathcal{U}$ on $\mathrm{PWO}(Y)$ (meaning $\bigcup_{y \in Y} A_y \in \mathcal{U} \implies \exists y \in Y\,(A_y \in \mathcal{U})$):*
$$\big(\forall \beta < \gamma,\ \{\preceq \in \mathrm{PWO}(Y) : \|\preceq\| > \beta\} \in \mathcal{U}\big) \implies Y \twoheadrightarrow \gamma.$$
*In particular, no $Y$-complete ultrafilter on $\mathrm{PWO}(Y)$ is $\Theta(Y)$-unbounded.*

*Proof.* For each $\beta < \gamma$, $\{\preceq : \|\preceq\| > \beta\} = \bigcup_{y \in Y} U_{y, \beta} \in \mathcal{U}$, so by $Y$-completeness $X_\beta := \{y \in Y : U_{y, \beta} \in \mathcal{U}\}$ is a nonempty subset of $Y$. For $\beta_1 \neq \beta_2 < \gamma$ and any $y \in Y$, $U_{y, \beta_1} \cap U_{y, \beta_2} = \emptyset$ (single-valuedness of $\mathrm{rk}_\preceq(y)$), so $X_{\beta_1} \cap X_{\beta_2} = \emptyset$. Setting $f(y) := \beta$ for $y \in X_\beta$ (and $0$ outside $\bigcup_{\beta<\gamma} X_\beta$) defines a surjection $Y \twoheadrightarrow \gamma$ without Choice. $\square$

**Attempted Proof of `⊥` from $j : V_{\lambda+3} \prec V_{\lambda+3}$ / $V_{\lambda+4} \prec V_{\lambda+4}$:**
Take $Y \in \{V_\lambda, V_{\lambda+1}, V_{\lambda+2}\}$ (so $\mathrm{PWO}(Y) \subseteq V_{\lambda+1}, V_{\lambda+2}, V_{\lambda+3}$ and $\tilde{j}(\|\preceq\|) := \|j(\preceq)\|$ acts strictly increasingly on $\Theta(Y)$).
- *(Route 1A):* Form a derived ultrafilter $\mathcal{U}_{\preceq^*} := \{A \subseteq \mathrm{PWO}(Y) : \preceq^* \in j(A)\}$ for a seed $\preceq^* \in \mathrm{PWO}(Y)$ at a discontinuity $\gamma \le \Theta(Y)$ of $\tilde{j}$, and apply Lemma 1.1 to force $Y \twoheadrightarrow \Theta(Y)$, contradiction.
- *(Route 1B):* Without ultrafilters, for $\beta \in \Theta(Y) \setminus \operatorname{ran}(\tilde{j})$ (e.g. $\beta = \kappa_0$), note that every $\preceq$ with $\|\preceq\| > \beta$ forces the entire rank-$\beta$ layer $\{y \in Y : \mathrm{rk}_{j(\preceq)}(y) = \beta\}$ inside $Y \setminus j[Y]$; try to crowd $\Theta(Y)$-many layers into $Y \setminus j[Y]$.

### 1.2 Ruthless Assassin Audit
- **Check 1 (`I_0`/`M_0` Survival):** Route 1B runs verbatim in $L(V_{\lambda+1}) \models I_0(\lambda)$ for $Y = V_{\lambda+1}$: the map $x \mapsto \{\kappa_0\} \cup j(x)$ injects $V_{\lambda+1}$ into $V_{\lambda+1} \setminus j[V_{\lambda+1}]$ in pure `ZF`, so $Y \setminus j[Y]$ already has full cardinality $|Y|$ and trivially accommodates $\Theta(Y)$-many disjoint layers. The same injection works for $Y = V_{\lambda+2}$.
- **Check 2 (Hidden Choice Leak):** Lemma 1.1 itself has zero Choice leaks; however, weakening $\mathcal{U}$ from a $Y$-complete ultrafilter to a $Y$-complete ideal breaks pairwise disjointness of $X_\beta$ (different $\beta_1 \neq \beta_2$ can share the same $y \in Y$ with $U_{y, \beta_1}, U_{y, \beta_2} \notin \mathcal{I}$).
- **Check 3 (Blacklist Reducibility):** Fresh object (not in `BANNED-01..87`), though its fatal obstruction mirrors the completeness wall of `BANNED-74` Thm 1.1 and `BANNED-87` Thm 1.3.
- **Check 4 (Step-by-Step Stress Test — Exact Completeness-vs.-Unboundedness Dilemma):**
  For any derived ultrafilter $\mathcal{U}_{\preceq^*}$ on $\mathrm{PWO}(Y)$:
  1. Given $\vec{A} = \langle A_y : y \in Y \rangle$ with $\bigcup_{y \in Y} A_y \in \mathcal{U}_{\preceq^*}$, elementarity yields $\preceq^* \in \bigcup_{z \in j(Y)} (j(\vec{A}))_z$. Extracting $y \in Y$ with $\preceq^* \in j(A_y)$ requires $z \in j[Y]$. Thus $\mathcal{U}_{\preceq^*}$ is $Y$-complete **only if** $j[Y] = j(Y)$ (forcing $\mathrm{rk}(Y) < \kappa_0$), in which case $\tilde{j} \upharpoonright \Theta(Y) = \mathrm{id}$ has zero discontinuities and no $\Theta(Y)$-unbounded seed exists.
  2. Conversely, for $Y \in \{V_\lambda, V_{\lambda+1}, V_{\lambda+2}\}$, $j[Y] \subsetneq j(Y)$ kills $Y$-completeness of $\mathcal{U}_{\preceq^*}$ (for $\vec{A} = \langle U_{y, \beta} \rangle$, the witness $z$ with $\mathrm{rk}_{\preceq^*}(z) = \tilde{j}(\beta)$ escapes $j[Y]$). Moreover, any seed $\preceq^* \in \mathrm{PWO}(Y)$ has $\|\preceq^*\| < \Theta(Y) = \sup \tilde{j}[\Theta(Y)]$, so $\mathcal{U}_{\preceq^*}$ is never $\Theta(Y)$-unbounded; and at any discontinuity $\gamma < \Theta(Y)$, the conclusion $Y \twoheadrightarrow \gamma$ of Lemma 1.1 already holds vacuously!

- **VERDICT ON CANDIDATE 1:** **`KILLED`** *(Exact Completeness-vs.-Unboundedness Dilemma + `I_0(\lambda)` calibration of Route 1B).*

---

## 2. Candidate 2 — The $P_{\kappa_0}$-Stone Space $(\mathcal{F}_3(s_0), \tau_{\mathrm{St}})$, Choquet Game $\mathcal{G}_{\mathrm{Ch}}(\mathcal{F}_3(s_0))$, and Baire-Category Clash at $V_{\lambda+4} \prec V_{\lambda+4}$

### 2.1 Explicit Mathematical Definition & Proof Attempt
Assume `ZF + (V_{λ+4} ≺ V_{λ+4})` witnessed by $i : V_{\lambda+4} \prec V_{\lambda+4}$, $s_0 := i \upharpoonright V_\lambda$, $\kappa_0 := \operatorname{crit}(s_0)$. Consider the same-fiber space
$$\mathcal{F}_3(s_0) := \big\{k \in \mathcal{E}^{\mathrm{nt}}(V_{\lambda+2}) : k \upharpoonright V_\lambda = s_0 \land k^+ \in \mathcal{E}(V_{\lambda+3})\big\} \in V_{\lambda+4},$$
equipped with the exact-agreement Stone topology $\tau_{\mathrm{St}}$ generated by basic clopen sets
$$U_B(h) := \big\{k \in \mathcal{F}_3(s_0) : k(B) = h(B)\big\} \qquad (h \in \mathcal{F}_3(s_0),\ B \in V_{\lambda+2}).$$

**Verified Pure-`ZF` Lemma 2.1 ($\tau_{\mathrm{St}}$ is a Hausdorff $P_{\kappa_0}$-space).** *In pure `ZF`, for every $\gamma < \kappa_0$ and every $\gamma$-sequence $\langle U_{B_\xi}(h_\xi) : \xi < \gamma \rangle$ with $h^* \in \bigcap_{\xi < \gamma} U_{B_\xi}(h_\xi)$, flat-coding $B^* := \bigoplus_{\xi < \gamma} B_\xi \in V_{\lambda+2}$ yields $\bigcap_{\xi < \gamma} U_{B_\xi}(h_\xi) = U_{B^*}(h^*)$, which is basic clopen (since every $k \in \mathcal{F}_3(s_0)$ fixes $\gamma$ pointwise).* $\square$

Define the length-$\omega$ **Choquet Game $\mathcal{G}_{\mathrm{Ch}}(\mathcal{F}_3(s_0))$**: at round $n$, Player I plays a nonempty basic clopen $U_{B_n}(h_n) \subseteq U_{C_{n-1}}(g_{n-1})$, Player II responds with a nonempty basic clopen $U_{C_n}(g_n) \subseteq U_{B_n}(h_n)$, and Player II wins iff $\bigcap_{n < \omega} U_{C_n}(g_n) \neq \emptyset$.

**Attempted Proof of `⊥`:**
1. By Core 2(3), $\operatorname{int}_{\tau_{\mathrm{St}}}(\mathcal{L}_{4,1}(s_0)) = \emptyset$. Decompose $\mathcal{F}_3(s_0)$ into $\mathcal{L}_{4,1}(s_0)$ plus the countable family of $\Sigma_1$-lifting failure classes $N_\varphi := \{h \in \mathcal{F}_3(s_0) : h^{++} \text{ fails }\Sigma_1\text{-elem on }\varphi\}$ ($\varphi \in \Sigma_1$), attempting to prove $\mathcal{F}_3(s_0)$ is meager (or Player I wins $\mathcal{G}_{\mathrm{Ch}}$).
2. Simultaneously exploit the $P_{\kappa_0}$-space structure (Lemma 2.1) and $i : V_{\lambda+4} \prec V_{\lambda+4}$ to force $\bigcap_{n<\omega} U_{C_n}(g_n) \neq \emptyset$ (Baire / Player II wins $\mathcal{G}_{\mathrm{Ch}}$), deriving `⊥`.

### 2.2 Ruthless Assassin Audit
- **Check 1 (`I_0`/`M_0` Survival):** **PASSES Check 1!** In both $L(V_{\lambda+1})$ and $M_0 = L(V_{\lambda+1})[j \upharpoonright V_{\lambda+2}]$, $\mathcal{F}_3(s_0) = \emptyset$, so this candidate genuinely escapes `I_0(\lambda)` and `M_0`.
- **Check 2 (Hidden Choice Leak):** Pure `ZF` suffices to state $\mathcal{G}_{\mathrm{Ch}}$ and Lemma 2.1, though extracting a play from a non-single-valued winning quasi-strategy for Player II would require `DC_\omega`.
- **Check 3 (Blacklist Reducibility):** $(\mathcal{F}_3(s_0), \tau_{\mathrm{St}})$ and $\mathcal{G}_{\mathrm{Ch}}$ are genuinely new outside `BANNED-25, 52, 61`, **but** Step 2 collapses directly into `BANNED-49`(4) (*countable amalgamation from finite compatibility*, `hzyhhzy/stronger-ranks/150–154, 158`)!
- **Check 4 (Step-by-Step Stress Test — Two-Sided Deadlock):**
  1. **Death of Step 1 (No Countable Nowhere-Dense Cover):** For the universal $\Sigma_1$-formula $\varphi_{\mathrm{univ}}$ over $V_{\lambda+4}$, $N_{\varphi_{\mathrm{univ}}} = \mathcal{F}_3(s_0) \setminus \mathcal{L}_{4,1}(s_0)$ is **dense** in $(\mathcal{F}_3(s_0), \tau_{\mathrm{St}})$ (by Core 2(3), every $U_B(k_0)$ meets $\mathcal{F}_3(s_0) \setminus \mathcal{L}_{4,1}(s_0)$), NOT nowhere dense! Stratifying by Ketonen rank $\rho_\sqsubset(s_0, h)$ fails doubly: $\operatorname{ran}(\rho_\sqsubset)$ is uncountable ($\le \Theta_3$) AND by Strike B Thm B-1, $\mathcal{F}_{\min}(s_0)$ is dense around every $k_0 \in P(s_0) \cap \mathcal{F}_{\min}(s_0)$. Moreover, points $h \in \mathcal{F}_3(s_0) \setminus \mathcal{L}_{4,1}(s_0)$ are not even prevented from being Stone-isolated (Core 2(3)'s reflection needs $h^{++} \in \mathcal{E}_1(V_{\lambda+4})$).
  2. **Death of Step 2 (Countable-Intersection Obstruction):** Setting $C^* := \bigoplus_{n<\omega} C_n \in V_{\lambda+2}$ and $D^* := \bigoplus_{n<\omega} g_n(C_n) \in V_{\lambda+2}$, we have $\bigcap_{n<\omega} U_{C_n}(g_n) = \{h \in \mathcal{F}_3(s_0) : h(C^*) = D^*\}$. Knowing $\forall m < \omega\,\exists h_m \in \mathcal{F}_3(s_0)\,\forall n \le m\,(h_m(C_n) = D_n)$ is mere finite compatibility; $P_{\kappa_0}$-additivity only makes *nonempty* countable intersections open and never forces nonemptiness (cf. Core 2(2)'s $\bigcap_n \mathcal{F}_n(s^*) = \emptyset$, and in `ZFC + I_1(\lambda)` the descending clopen chain $\{s \in \mathcal{E}^{\mathrm{nt}}(V_\lambda) : s \upharpoonright V_{\kappa_n} = \mathrm{id}\}$ has empty intersection).

- **VERDICT ON CANDIDATE 2:** **`KILLED`** *(Dense universal $\Sigma_1$-failure class kills Step 1; finite-to-countable amalgamation `BANNED-49`(4) kills Step 2).*

---

## 3. Candidate 3 — Binary Same-Fiber Applied Iteration Tree $\mathcal{T}_{\mathrm{bin}}(k_0, h^*)$ on $V_{\lambda+3}$, Common-$V_{\lambda+1}$ Branch Limits $\mathcal{M}_x$, & Zipper/Comparison Clash

### 3.1 Explicit Mathematical Definition & Proof Attempt
Assume `ZF + (V_{λ+4} ≺_{Σ_1} V_{λ+4})` (pure `ZF`, zero `DC`). By Core 2(3) and Core 3(2), fix $s_0 \in E_3$ and two distinct same-fiber embeddings $k_0, h^* \in \mathcal{F}_3(s_0)$ together with $A \subseteq \mathcal{E}_0$ ($A \in V_{\lambda+2}$) such that $s_0 \in k_0(A) \setminus h^*(A)$. Set $e^{(0)} := k_0^+ : V_{\lambda+3} \prec V_{\lambda+3}$ and $e^{(1)} := (h^*)^+ : V_{\lambda+3} \prec V_{\lambda+3}$.

Define the **Binary Same-Fiber Applied Iteration Tree** $\mathcal{T}_{\mathrm{bin}}(k_0, h^*)$ indexed by $\sigma \in 2^{<\omega}$ by finite recursion in pure `ZF`:
- At $\emptyset$: $(e_\emptyset^{(0)}, e_\emptyset^{(1)}) := (e^{(0)}, e^{(1)})$.
- Given $(e_\sigma^{(0)}, e_\sigma^{(1)}) \in (\mathcal{E}^{\mathrm{nt}}(V_{\lambda+3}))^2$, set the edge embedding $\pi_{\sigma, \sigma^\frown\langle b \rangle} := e_\sigma^{(b)} : V_{\lambda+3} \prec V_{\lambda+3}$ ($b \in \{0, 1\}$), and push both generators forward via applied extension:
  $$e_{\sigma^\frown\langle b \rangle}^{(c)} := \big(e_\sigma^{(b)}\big)^+\big(e_\sigma^{(c)} \upharpoonright V_{\lambda+2}\big)^+ \qquad (b, c \in \{0, 1\}).$$
By induction on $|\sigma|$ and Left-Distributivity, $\pi_{\emptyset, \sigma} = e^{(b_0)} \circ \cdots \circ e^{(b_{n-1})}$ and $e_\sigma^{(c)} = \pi_{\emptyset, \sigma}^+(e^{(c)})$ with $\operatorname{crit}(e_\sigma^{(c)}) = \kappa_{|\sigma|}$. For every infinite branch $x \in 2^\omega$, let $\mathcal{M}_x$ be the direct limit along $x$ with canonical embedding $i_x : V_{\lambda+3} \prec \mathcal{M}_x$.

**Verified Pure-`ZF` Lemma 3.1 (Common-$V_{\lambda+1}$ Limit & Exact Real-Coding Across $2^\omega$ Branches).** *In pure `ZF`:*
1. *For every $x \in 2^\omega$, the direct-limit system restricted to $V_{\lambda+1}$ is independent of $x$ (transition maps $s_n^+$), so $V_{\lambda+1}^{\mathcal{M}_x} = V_{\lambda+1}^{\mathcal{M}_\omega(s_0)}$ and $i_x \upharpoonright V_{\lambda+1} = i_{0,\omega}^{(s_0)} \upharpoonright V_{\lambda+1}$ are identical across all $x \in 2^\omega$.*
2. *Setting $z_n := i_{n+1, \omega}^{(s_0)}(s_n) \in V_{\lambda+1}^{\mathcal{M}_\omega(s_0)}$ (where $s_n = (s_0^+)^n(s_0)$, $\operatorname{crit}(z_n) = \kappa_n$), every $x \in 2^\omega$ satisfies*
   $$\forall n < \omega\,\big(z_n \in i_x(A) \iff x(n) = 0\big),$$
   *so $\{i_x(A) : x \in 2^\omega\}$ gives $2^\omega$-many pairwise distinct subsets of $V_{\lambda+1}^{\mathcal{M}_\omega(s_0)}$ inside the $V_{\lambda+2}$-layers of $\{\mathcal{M}_x : x \in 2^\omega\}$.*

*Proof.* At stage $n$, $A_n = \pi_{\emptyset, x \upharpoonright n}(A)$ and $s_n = \pi_{\emptyset, x \upharpoonright n}(s_0)$. Since $s_0 \in e^{(0)}(A) \setminus e^{(1)}(A)$, elementarity of $\pi_{\emptyset, x \upharpoonright n}$ gives $s_n \in e_{x \upharpoonright n}^{(x(n))}(A_n) \iff x(n) = 0$. Pushing forward by $i_{n+1,\omega}^x$ (which agrees with $i_{n+1,\omega}^{(s_0)}$ on $V_{\lambda+1}$) yields $z_n \in i_x(A) \iff x(n) = 0$. $\square$

**Attempted Proof of `⊥`:**
Try to derive `⊥` from $\mathcal{T}_{\mathrm{bin}}(k_0, h^*)$ via: *(Route 3A)* finding a non-periodic branch $x \in 2^\omega$ with ill-founded $\mathcal{M}_x$ (or ill-founded $\mathcal{N}_x = \lim(\mathcal{L}_3, J'_x)$ in Regimes II–III); or *(Route 3B)* a Martin–Steel Zipper / co-iteration comparison clash between two distinct cofinal well-founded branches $\mathcal{M}_x \neq \mathcal{M}_y$ agreeing on $V_{\lambda+1}^{\mathcal{M}_\omega(s_0)}$.

### 3.2 Ruthless Assassin Audit
- **Check 1 (`I_0`/`M_0` Survival & `ZFC` Calibration):** While same-fiber $k_0 \neq h^*$ in $\mathcal{F}_3(s_0)$ fails in $M_0$, the **entire binary applied-tree phenomenon** calibrates directly in `ZFC` at $o(\kappa) = 2$ (two distinct normal measures $U_0 \neq U_1$ on a measurable cardinal $\kappa$ give $2^\omega$-many well-founded applied direct limits $\mathcal{M}_x$ coding $x \in 2^\omega$ via $\kappa_n^x \in i_x(A) \iff x(n) = 0$), and the **common-submodel / branch-independent-seed** variant calibrates in `ZFC` via two distinct $(\kappa+2)$-extenders $E_0 \neq E_1$ sharing a normal measure $W$ on $\kappa$!
- **Check 2 (Hidden Choice Leak):** Zero Choice leaks in Lemma 3.1.
- **Check 3 (Blacklist Reducibility):** Branching same-fiber applied trees were untested, **but** Route 3A collapses straight into `BANNED-78` Thm 3.1 (well-foundedness of multi-generator applied towers) and Route 3B collapses into `BANNED-78` Thm 2.1 + `BANNED-31` (failure of internal comparison).
- **Check 4 (Step-by-Step Stress Test):**
  1. **Death of Route 3A (Unconditional Pure-`ZF` Well-Foundedness):** On $V_{\lambda+3}$, every $e_\sigma^{(b)}$ fixes $\lambda, \lambda+1, \lambda+2$, so any infinite $\in$-descending chain in $\mathcal{M}_x$ drops into $V_\lambda^{\mathcal{M}_x} = V_\lambda^{\mathcal{M}_\omega(s_0)}$ within 3 steps, which is unconditionally well-founded in pure `ZF` (standard minimal-$\alpha_0$ pullback along $s_0(s_n) = s_{n+1}$). Even lifted to $\mathcal{L}_3 = L(V_{\lambda+3})$ (Regimes II–III) or $L_\gamma(V_{\lambda+3})$ (all regimes), let $S(x)(n) := x(n+1)$ be the left shift; then $e_{x \upharpoonright n}^{(b_n)} = (e^{(b_0)})^+(e_{S(x) \upharpoonright (n-1)}^{(b_n)})$ for all $n \ge 1$. If $\alpha^*$ is minimal such that *some* $x \in 2^\omega$ has an infinite descending ordinal chain in $\mathcal{N}_x$ starting at $\alpha^*$, pulling the existence of $\alpha_1 < J'_{e^{(b_0)}}(\alpha^*)$ back across $J'_{e^{(b_0)}}$ (which fixes $S(x) \in 2^\omega \subseteq V_{\kappa_0}$ pointwise!) yields a descending chain in $\mathcal{N}_{S(x)}$ starting at $\alpha'_1 < \alpha^*$, contradiction! Thus ALL $2^\omega$ branches are unconditionally well-founded in pure `ZF`.
  2. **Death of Route 3B (Zero Zipper / Comparison Clash):** Each $\mathcal{M}_x$ has $V_{\lambda+2}^{\mathcal{M}_x} \subsetneq \mathcal{P}(V_{\lambda+1}^{\mathcal{M}_\omega(s_0)})^V$ (since $V_{\lambda+1}^{\mathcal{M}_\omega(s_0)} \subsetneq V_{\lambda+1}^V$, `BANNED-25`). Having $2^\omega$-many transitive models sharing $V_{\lambda+1}^{\mathcal{M}_\omega(s_0)}$ with different subsets $i_x(A)$ in their $V_{\lambda+2}$-layers produces no cardinality clash ($2^\omega \subseteq V_{\kappa_0}$), no Woodin/Zipper clash ($\lambda = \sup \kappa_n$ is fixed and singular, not an increasing-length extender tree), and no co-iteration clash (disagreement sits on subsets of $V_{\lambda+1}^{\mathcal{M}_\omega(s_0)}$, not indexed extenders, sealed by `BANNED-78` Thm 2.1).

- **VERDICT ON CANDIDATE 3:** **`KILLED`** *(5-line pure-`ZF` shift-minimality well-foundedness kill + `ZFC` $o(\kappa)=2$ / shared-normal-measure extender calibration).*

---

## 4. Summary Table & Unifying Structural Diagnosis

| Candidate | Paradigm | Bonus Pure-`ZF` Theorem Verified | Verdict | Exact Kill Mechanism |
| :--- | :--- | :--- | :---: | :--- |
| **1. Non-WO Ulam Matrix on $\mathrm{PWO}(Y)$** | Choice-Free Combinatorial Matrix | Lemma 1.1: No $Y$-complete $\Theta(Y)$-unbounded UF on $\mathrm{PWO}(Y)$ (pure `ZF`, 5 lines) | **`KILLED`** | Completeness-vs.-Unboundedness Dilemma ($Y$-completeness $\iff j[Y]=j(Y) \implies \tilde{j}\upharpoonright\Theta(Y)=\mathrm{id}$); Route 1B calibrates in $L(V_{\lambda+1}) \models I_0(\lambda)$. |
| **2. Choquet Game on $(\mathcal{F}_3(s_0), \tau_{\mathrm{St}})$** | $P_{\kappa_0}$-Space Baire Category / Games | Lemma 2.1: $(\mathcal{F}_3(s_0), \tau_{\mathrm{St}})$ is a Hausdorff $P_{\kappa_0}$-space (pure `ZF`) | **`KILLED`** | Dense universal $\Sigma_1$-failure class $N_{\varphi_{\mathrm{univ}}} = \mathcal{F}_3(s_0)\setminus\mathcal{L}_{4,1}(s_0)$ kills meagerness; countable intersection reduces to `BANNED-49`(4). |
| **3. Binary Same-Fiber Applied Tree $\mathcal{T}_{\mathrm{bin}}(k_0, h^*)$** | Branching Iteration Trees / Zipper | Lemma 3.1: $2^\omega$ common-$V_{\lambda+1}$ well-founded limits coding $2^\omega$ via $z_n \in i_x(A)$ | **`KILLED`** | Unconditional pure-`ZF` shift-minimality well-foundedness (`BANNED-78` Thm 3.1); zero Zipper/comparison clash; calibrates in `ZFC` at $o(\kappa)=2$ / shared-normal extenders. |

**Unifying Diagnosis:** Across all three completely distinct paradigms, no viable local pure-`ZF` Kunen substitute was found. Local combinatorial matrices on $V_{\lambda+1}/V_{\lambda+2}$ hit the **$j[Y] \subsetneq j(Y)$ Completeness Wall**; genuinely post-`M_0` same-fiber topological spaces hit the **Dense-Complement vs. Finite-to-Countable Amalgamation Deadlock**; and genuinely post-`M_0` same-fiber branching applied trees hit **Unconditional Shift-Minimality Well-Foundedness** and direct **`ZFC` Extender Calibration**.
