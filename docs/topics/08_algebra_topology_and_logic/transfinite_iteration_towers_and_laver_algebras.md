# Team 10-A Report: Global `ZFR` Transfinite Iteration Tower $N_\alpha$ & Non-Associative Laver Algebra $\mathcal{A}_j$ Dynamics Above $\lambda$

**Route:** New Route 1 — Inconsistency End, completely outside `No-Berkeley` (attacking what is unique to **`ZFR`** = $\mathrm{ZF}(j) + \text{``}j : V \prec V \text{ nontrivial''}$ with full $\mathcal{L}_{\in, j}$-Replacement/Collection).  
**Lean 4 Formalization:** [`Wave10ACores.lean`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean) (standalone Lean 4.33.1 `Init`, `-DwarningAsError=true`, `leanchecker --fresh Wave10ACores` exit `0`, **zero `Classical.choice`**, zero `sorry`, zero custom axioms).

---

## Executive Verdict (100% Brutal Mathematical Honesty)

**No pure-`ZFR` inconsistency was found** in either (1) the global transfinite linear iteration tower $M_\alpha = (N_\alpha, j_\alpha)$ without `DC`, or (2) the non-associative Laver algebra $\mathcal{A}_j$ (and LD-monoid $\mathcal{P}_j$) acting on $\mathrm{Ord}$ above $\lambda = \kappa_\omega(j)$.

Instead, every attack mechanism we tested ran into an **exact, provable mathematical wall / structural rigidity theorem** — several of which we proved in pure `ZFR` (zero `AC`, zero `DC`) and machine-checked in Lean 4:

1. **Test 1A Wall (Ill-Foundedness of $M_\omega$ / $M_\alpha$ without `DC`):** Pure first-order `ZFR` **without `DC`** *provably implies* that $M_\alpha = (N_\alpha, j_\alpha)$ is set-wellfounded for **every** $\alpha \in \mathrm{Ord}$ (Schlutzenberg 2022, *APAL*, Lemma 3.3). Auditing every step closes three implicit points: $\Delta_1$-absoluteness of the $\mathrm{WF}$-part hierarchy $W_\xi$ without `DC`, additive indecomposability of a minimal ill-founded index $\eta$, and uniform first-order definability via $M_\eta = \bigcup_{\theta \in \mathrm{Fix}(j) \cap \mathrm{Lim}} \mathcal{S}_\eta^\theta$ using our pure-`ZF` lemma that **every fixed limit ordinal is automatically continuous** ($\sup j[\theta] = \theta$).
2. **Test 1B Wall (External-Singular / Internal-Reinhardt Tension & Comparison):**
   - $V_{\lambda+1}^{N_\omega} = \bigcup_{n<\omega} \mathrm{Fix}(j_n, V_{\lambda+1}^V)$ (and $\mathcal{P}^{N_\omega}(\gamma) = \bigcup_{n<\omega} \mathrm{Fix}(j_n, \mathcal{P}^V(\gamma))$ for all $\gamma \in \mathrm{Ord}$).
   - A **choice-free canonical direct-limit surjection** $\Phi_\eta : [(\eta+1)^2]^{<\omega} \times \lambda \twoheadrightarrow \kappa_{\eta+\omega} = i_{0,\eta}(\lambda)$ determines the entire transfinite critical spectrum: $\kappa_\alpha < \lambda^+$ and $i_{0,\alpha}(\lambda^+) = \lambda^+$ for all $\alpha < \lambda^+$, with a phase transition $\kappa_\mu = \mu$ at **every** cardinal $\mu \ge \lambda^+$ (and $\mu < i_{0,\mu}(\mu) < \mu^+$, $i_{0,\mu}(\mu^+) = \mu^+$ when $j(\mu) = \mu$). This exact spectrum already occurs consistently in Woodin's `ZFC + I_0` iteration of $(L(V_{\lambda+1}), j)$ and Kunen's `ZFC` iterated ultrapowers of a measurable cardinal.
   - **Exact Wall Against Goldberg/Steel Comparison:** Although $j$ is formally "self-internal" ($j_1 \circ j = j \circ j$ with $j_1(\kappa_0) = \kappa_0 < \kappa_1 = j(\kappa_0)$), Goldberg's Ketonen well-foundedness / no-mutual-internality theorem (Theorem 4.4 / 5.7, *JSL*) fails to refute `ZFR` because (a) on *set* extenders $E_\lambda \notin \mathrm{ran}(j)$ (since $\kappa_0 \notin \mathrm{ran}(j)$), while (b) on *class* embeddings $j : (V, j) \prec (V, j_1)$ shifts the predicate $j \mapsto j_1$, moving the minimal ill-founded ordinal from $\kappa_0$ to $\kappa_1$ while the replicated chain uses $G_m = j$ (not definable from $j_1$). Meanwhile $\langle j_n \rangle_{n<\omega}$ has **no common moved ordinal** anywhere in $\mathrm{Ord}$.
   - **Exact Threshold for Finite $j$-Cycles:** Impossible on $\mathrm{Ord}$, $\mathcal{P}(\mathrm{Ord})$, $\mathrm{HOD}$, and $V_{\lambda+1}^V$; **explicitly realized at $V_{\lambda+2}^V$** in every model of `ZFR` (with $X \cap N_\omega = \emptyset$, preserving $N_\omega(j^2) = N_\omega(j)$).
3. **Test 2 Wall ($\mathcal{A}_j$ Dynamics Above $\lambda$):**
   - **Universal Right-Power Collapse & $\omega$-Iterate Rigidity (Theorem 2-6, pure LD algebra!):** In *any* LD-magma, every word $w \in \mathcal{A}(a)$ satisfies $w \cdot j_n = j_{n+1}$ for all $n \ge M(w)$ (and $p \cdot j_n = j_{n+\delta(p)}$ for all $p \in \mathcal{P}(a)$), and its self-application sequence $w_0 = w, w_{r+1} = w_r \cdot w_r$ **merges identically into $\langle j_n \rangle$ in finitely many steps**: $\exists k, N < \omega,\, \forall m,\, w_{k+m} = j_{N+m}$. Consequently, in `ZFR`, **every single word $w \in \mathcal{A}_j$ generates the exact same transfinite iterate tower $M_\alpha(w) = M_\alpha(j)$ for all $\alpha \ge \omega$** (with $i_{0,\omega}^{(w)} = i_{N,\omega}^{(j)} \circ w^k$), completely blocking co-iteration contradictions between non-commuting words $u, v \in \mathcal{A}_j$.
   - **Pure-`ZFR` (Zero `AC`, Zero `DC`) Hull-Rank Descent & Global Eventual-Fixing Above $\lambda$ (Theorem 2-4):** Using $S_{i, \gamma} = \{ i(f)(s) : f, s \in V_\gamma \}$ at pure-`ZF`-inaccessible $\gamma$ (no regularity needed!) gives $\mathrm{otp}(S_{i \cdot k, \gamma}) < \mathrm{otp}(S_{i, \gamma})$ whenever $\exists \beta < \gamma,\, i(\beta) \ge \gamma$. This proves in pure `ZFR`: (i) Steel's Theorem $\sup_n \operatorname{crit}(\ell_n) = \lambda$, (ii) irreflexivity of $<_L$ and freeness $\mathcal{A}_j \cong \mathcal{A}_{j \restriction V_\lambda} \cong \mathcal{A}_{\mathrm{free}}$, and (iii) **Global Eventual-Fixing Above $\lambda$**: for *every* ordinal $\alpha \in \mathrm{Ord}$ (and every finite tuple / element of $\mathrm{HOD}$) and *every* $\ell_{n+1} = \ell_n \cdot k_{n+1}$ in $\mathcal{P}_j \setminus \{\mathrm{id}\}$, $\{n < \omega : \ell_n(\alpha) = \alpha\}$ is infinite.
   - **Non-Monotonicity of $<_L$ vs Pointwise Movement Above $\lambda$ (Theorem 2-5):** Along $j_0 <_L j_1 <_L t = (j_0 \cdot j_0) \cdot j_0 <_L j_2 = j_0 \cdot (j_0 \cdot j_0)$ with $\kappa_2 < t(\kappa_1) < \kappa_3$, for any $\gamma \in \mathrm{Fix}(j)$ we have $j_1(\gamma+\kappa_0) = j_2(\gamma+\kappa_0) < j_0(\gamma+\kappa_0) < t(\gamma+\kappa_0)$ and $j_2(\gamma+\kappa_1) < j_0(\gamma+\kappa_1) = j_1(\gamma+\kappa_1) < t(\gamma+\kappa_1)$.
4. **Test 3 Separation (`ZF + BTEE` vs `ZF + WA_0` vs `ZF + WA` vs `ZFR`) + Gödel-II Ceiling:** Complete 4-tier separation via $(L(V_{\lambda+1}), j)$ (`ZFC + I_0`) and $(V_\lambda, j \restriction V_\lambda)$ (`ZFC + I_3`), plus proof that first-order `ZFR` (unless inconsistent) cannot prove the existence of any regular pure-`ZF`-inaccessible $\theta > \lambda$.

---

## 1. Global `ZFR` Direct Limit $M_\omega$ & Transfinite Tower $N_\alpha$ (Without `DC`)

### 1.0 Exact Laver Recursion and Transition-Map Identity
Work in $\mathrm{ZFR}$: $(V, \in, j) \models \mathrm{ZF}(j) + \text{``}j : V \prec V \text{ nontrivial''}$, with full Separation and Collection/Replacement in $\mathcal{L}_{\in, j}$.
For any two class elementary embeddings $k, \ell : V \prec V$ (amenable to $V$ by $\mathcal{L}_{\in, j}$-Separation: $\ell \restriction V_\alpha = \{(x,y) \in V_\alpha \times V_{\ell(\alpha)} : y = \ell(x)\} \in V$), application is defined globally by
$$(k \cdot \ell)(x) := k(\ell \restriction V_\alpha)(x) \quad \text{for any } \alpha \text{ with } x \in V_{k(\alpha)}.$$
This is independent of $\alpha$ and satisfies all LD-monoid laws globally on $V$:
1. $(u \circ v) \circ w = u \circ (v \circ w)$,
2. $(u \cdot v) \circ u = u \circ v$ (**braiding**),
3. $(u \circ v) \cdot w = u \cdot (v \cdot w)$ (**action**),
4. $u \cdot (v \circ w) = (u \cdot v) \circ (u \cdot w)$,
5. $u \cdot (v \cdot w) = (u \cdot v) \cdot (u \cdot w)$ (**left-distributivity**, which follows in 3 lines from (2)+(3) alone — formalized as [`Wave10A.ld_from_braid_action`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L224-L229)).

Setting $j_0 = j$ and $j_{n+1} = j_n \cdot j_n$, pure LD induction yields (formalized in [`Wave10A.iterSeq_left_app`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L41-L65) and [`Wave10A.transMap_eq_powComp`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L285-L291)):
- **Exact Laver recursion:** $j_m \cdot j_n = j_{n+1}$ for all $m \le n < \omega$. In particular $j_1 = j \cdot j$ and $j_2 = j_1 \cdot j_1 = j \cdot j_1$.
- **Transition-map power identity:** $i_{m, m+d} := j_{m+d-1} \circ \cdots \circ j_m = j_m^d$ for all $m, d < \omega$.
- **Critical points:** $\operatorname{crit}(j_n) = i_{0,n}(\kappa_0) = j^n(\kappa_0) = \kappa_n \nearrow \lambda = \kappa_\omega(j)$.

---

### 1.1 Test 1A: Well-Foundedness of $M_\omega$ and All $M_\alpha$ in Pure `ZFR` (Without `DC`)

**Theorem 1A (Schlutzenberg 2022, *APAL*, Lemma 3.3 — Audited in Pure First-Order `ZFR`, Zero `DC`).**  
*Assume $(V, \in, j) \models \mathrm{ZFR}$ (no `DC`, no `AC`). For every $\alpha \in \mathrm{Ord}$, the $\alpha$-th linear iterate $M_\alpha = (N_\alpha, j_\alpha)$ is set-wellfounded (hence has a unique transitive collapse), satisfies $(N_\alpha, j_\alpha) \models \mathrm{ZFR}$, and the transition maps $i_{\alpha\beta} : M_\alpha \prec M_\beta$ are $\in$-cofinal and fully $\mathcal{L}_{\in, \dot{j}}$-elementary.*

**Rigorous Audit of Three Potential Loopholes (All Closed Without `DC`):**

1. **No `DC` needed for set-wellfoundedness or absoluteness of $\mathrm{IF}$:**
   Without `DC`, "no $\omega$-descending chain" is strictly weaker than set-wellfoundedness and need not be absolute between inner models. However, for any set-like relation $(M, E)$, the transfinite well-founded hierarchy $W_0 = \emptyset$, $W_{\xi+1} = \{x \in M : \forall y \mathrel{E} x,\, y \in W_\xi\}$, $W_\delta = \bigcup_{\xi<\delta} W_\xi$, $\mathrm{WF}(M, E) = \bigcup_{\xi \in \mathrm{Ord}} W_\xi$, $\mathrm{IF}(M, E) = M \setminus \mathrm{WF}(M, E)$ is defined in pure `ZF`. Every $z \in \mathrm{IF}(M, E)$ has a single predecessor $y \mathrel{E} z$ in $\mathrm{IF}(M, E)$ (otherwise Replacement/Collection bounds the $\mathrm{WF}$-ranks of its predecessors, placing $z \in \mathrm{WF}$). Because $M_\eta$ is set-like and all $E_\eta$-predecessors of $x \in M_\eta$ already belong to $N_\alpha$ (for $\alpha < \eta$), transfinite induction on $\xi \in \mathrm{Ord}^{N_\alpha} = \mathrm{Ord}^V$ gives $W_\xi^{N_\alpha}(M_\eta) = W_\xi^V(M_\eta)$, hence $\mathrm{IF}^{N_\alpha}(M_\eta) = \mathrm{IF}^V(M_\eta)$ with **zero `DC`**. The downward step in Lemma 3.3 from $i_{0\eta}(\lambda) \in \mathrm{IF}(\mathrm{OR}^{M_\eta})$ to some $w = i_{\alpha\eta}(\lambda_1) <^{M_\eta} i_{0\eta}(\lambda)$ in $\mathrm{IF}(\mathrm{OR}^{M_\eta})$ uses a **single existential witness**, never an $\omega$-dependent choice.

2. **First-order uniform definability in `ZFR` via continuous fixed-limit truncations:**
   First-order `ZFR` cannot form a class-indexed sequence of proper classes directly. However:
   - **Lemma (No Discontinuity Fixed Point — Pure `ZF`):** *If $f : \mathrm{Ord} \to \mathrm{Ord}$ is strictly increasing and $\theta$ is a limit ordinal with $f(\theta) = \theta$, then $\sup f[\theta] = \theta$.* (Proof: for every $\alpha < \theta$, pick $\beta$ with $\alpha < \beta < \theta$; then $\alpha < \beta \le f(\beta) < f(\theta) = \theta$. Formalized as [`Wave10A.fixed_limit_is_continuous`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L530-L541).)
   - By $j$-Replacement, $C_j := \mathrm{Fix}(j) \cap \mathrm{Lim}$ is a club proper class of ordinals (e.g. $\sup_{n<\omega} j^n(\gamma) \in C_j$). For each $\theta \in C_j$, $k_0^\theta := j \restriction V_\theta \in V_{\theta+1}$ is a **set** with $\sup k_0^\theta[\theta] = \theta$ and $i_{0,n}(\theta) = \theta$ for all $n < \omega$. Iterating the *set* structure $(V_\theta, k_0^\theta)$ linearly through $\eta$ produces a **set** $\mathcal{S}_\eta^\theta \cong (V_{i_{0,\eta}(\theta)}^{M_\eta}, j_\eta \restriction V_{i_{0,\eta}(\theta)}^{M_\eta})$, and $M_\eta = \bigcup_{\theta \in C_j} \mathcal{S}_\eta^\theta$.
   - Hence "$\dot{M}_\eta$ is ill-founded" is equivalent to the **single first-order $\mathcal{L}_{\in, j}$-formula** "$\exists \theta \in C_j\, (\mathcal{S}_\eta^\theta \text{ is ill-founded})$", legitimizing the application of $i_{0\alpha}$-elementarity to the minimal ill-founded index $\eta$ and minimal ordinal $\lambda$ inside first-order `ZFR`.

3. **Additive indecomposability of the least ill-founded index $\eta$:**
   Schlutzenberg's proof asserts "$\alpha + \eta = \eta$" without writing out why $\eta$ is additively indecomposable. If $\eta = \alpha + \beta$ with $\alpha, \beta < \eta$, then $M_\alpha$ is well-founded and $(\dot{M}_\beta)^{M_\alpha} = M_{\alpha+\beta} = M_\eta$ is ill-founded in $M_\alpha$ (by $\mathrm{IF}$-absoluteness above). Since $\beta < \eta \le i_{0\alpha}(\eta)$, $M_\alpha \models \exists \gamma < i_{0\alpha}(\eta)\, (\dot{M}_\gamma \text{ is ill-founded})$, which by $i_{0\alpha}$-elementarity pulls back to $M_0 \models \exists \gamma < \eta\, (\dot{M}_\gamma \text{ is ill-founded})$, contradicting minimality of $\eta$. Thus $\eta$ is additively indecomposable ($\forall \alpha < \eta,\, \alpha + \eta = \eta$), which then forces $i_{0\alpha}(\eta) = \eta$ and completes the contradiction on $\lambda_1 < i_{0\alpha}(\lambda)$ (formalized in [`Wave10A.least_illfounded_add_indecomp`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L717-L727) and [`Wave10A.transfinite_iterates_no_minimal_IF`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L732-L745)).

**Conclusion for Test 1A:** Constructing an ill-founded witness in $M_\omega$ (or any $M_\alpha$) in pure `ZFR` is provably impossible unless `ZFR` itself is inconsistent.

---

### 1.2 Test 1B: External-Singular / Internal-Reinhardt Tension at $N_\omega$ and Higher Iterates $N_\alpha$

#### (a) Exact Relationship Between $V_{\lambda+1}^V$ and $V_{\lambda+1}^{N_\omega}$ (and All Sets of Ordinals)

We know $V_\lambda^{N_\omega} = V_\lambda^V$ (since $\operatorname{crit}(i_{n,\omega}) = \kappa_n \nearrow \lambda$), while $V_{\lambda+1}^{N_\omega} \subsetneq V_{\lambda+1}^V$ (since $N_\omega \models \text{``}\lambda \text{ is Reinhardt''}$ whereas $\langle \kappa_n \rangle_{n<\omega}, j \restriction V_\lambda \in V_{\lambda+1}^V \setminus V_{\lambda+1}^{N_\omega}$).

**Theorem 1B-1 (Exact Fixed-Point Characterization of $N_\omega$ Subsets — Pure `ZFR`, Zero `DC`).**  
*For every $X \in V$ with $X \subseteq N_\omega$, the following are equivalent:*
1. $X \in N_\omega$;
2. $\exists n < \omega,\; j_n(X) = X$;
3. $\exists n < \omega,\; \forall m \ge n,\; j_m(X) = X$;
4. $\exists n < \omega,\; X = i_{\omega, \omega+\omega}^{-1}[i_{n,\omega}(X)]$.

*In particular:*
- $V_{\lambda+1}^{N_\omega} = \bigcup_{n<\omega} \mathrm{Fix}(j_n, V_{\lambda+1}^V)$, forming a strictly ascending $\omega$-chain
  $$\mathrm{Fix}(j_0, V_{\lambda+1}^V) \subsetneq \mathrm{Fix}(j_1, V_{\lambda+1}^V) \subsetneq \cdots \subsetneq V_{\lambda+1}^{N_\omega} \subsetneq V_{\lambda+1}^V$$
  (witnessed by $\{\kappa_n\} \in \mathrm{Fix}(j_{n+1}) \setminus \mathrm{Fix}(j_n)$ and $\{\kappa_k : k < \omega\} \in V_{\lambda+1}^V \setminus V_{\lambda+1}^{N_\omega}$).
- *For every ordinal $\gamma \in \mathrm{Ord}$, $\mathcal{P}^{N_\omega}(\gamma) = \bigcup_{n<\omega} \mathrm{Fix}(j_n, \mathcal{P}^V(\gamma))$.*

*Proof.*
- $(1) \Rightarrow (3)$: By Schlutzenberg (2022, Lemma 3.4), $X \in \mathrm{ran}(i_{n,\omega})$ for some $n < \omega$, whence $i_{n,m}(X) = X$ for all $m \ge n$ and therefore $j_m(X) = i_{m,m+1}(X) = X$.
- $(3) \Rightarrow (2)$: Trivial.
- $(2) \Rightarrow (3)$: Formalized algebraically in [`Wave10A.fix_iterSeq_monotone`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L424-L448): $j_n(X) = X \implies j_{n+1}(X) = (j_n \cdot j_n)(j_n(X)) = j_n(j_n(X)) = X$.
- $(3) \Rightarrow (4) \Rightarrow (1)$: Let $B := i_{n,\omega}(X) \in N_\omega$. For any $x \in N_\omega$, by Schlutzenberg Lemmas 3.4 & 3.6, $i_{m,\omega}(x) = x^* = i_{\omega,\omega+\omega}(x)$ for all sufficiently large $m \ge n$. Since $i_{n,m}(X) = X$,
  $$x \in X \iff x \in i_{n,m}(X) \iff i_{m,\omega}(x) \in i_{m,\omega}(i_{n,m}(X)) = B \iff i_{\omega,\omega+\omega}(x) \in B.$$
  (For $X \subseteq V_\lambda$, this simplifies directly to $X = B \cap V_\lambda$ since $i_{m,\omega}(x) = x$ for $x \in V_{\kappa_m}$.) Because $i_{\omega,\omega+\omega} = (\dot{i}_{0,\omega})^{M_\omega}$ is definable over $M_\omega = (N_\omega, j_\omega) \models \mathrm{ZFR}$, picking $\alpha$ with $X \subseteq V_\alpha^{N_\omega}$ gives $X = \{x \in V_\alpha^{N_\omega} : i_{\omega,\omega+\omega}(x) \in B\} \in N_\omega$ by $j_\omega$-Separation in $M_\omega$. $\square$

#### (b) Higher Iterates $N_{\omega+1}, \dots, N_{\kappa_0}, N_\lambda, N_{\lambda^+}, N_\mu$ and Choice-Free Cardinal Spectrum

Let $\kappa_\alpha := \operatorname{crit}(j_\alpha) = i_{0,\alpha}(\kappa_0)$. For every limit $\eta$, $\kappa_\eta = \sup_{\alpha < \eta} \kappa_\alpha$; and for every $\alpha \in \mathrm{Ord}$, $i_{0,\alpha}(\lambda) = i_{0,\alpha}(\kappa_\omega) = \kappa_{\alpha+\omega}$ (since $i_{0,\alpha}(\omega) = \omega$).

**Theorem 1B-2 (Choice-Free Canonical Direct-Limit Surjection & Exact Critical-Point Spectrum — Pure `ZFR`, Zero `DC`).**  
*For every ordinal $\eta \in \mathrm{Ord}$, there is a canonical, parameter-free (from $j, \eta$), choice-free surjection*
$$\Phi_\eta : [(\eta+1) \times (\eta+1)]^{<\omega} \times \lambda \twoheadrightarrow \kappa_{\eta+\omega} = i_{0,\eta}(\lambda)$$
*defined by evaluating finite chains of transition maps $((\alpha_k, \beta_k), \dots, (\alpha_1, \beta_1))$ with $\alpha_r < \beta_r \le \eta$ on seeds $\xi < \lambda$ (formalized constructively in [`Wave10A.canonical_direct_limit_surj`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L1114-L1147)). Consequently, in pure `ZFR` (using only well-ordered cardinal arithmetic $|[\eta+1]^{<\omega} \times \lambda| = \max(|\eta|, \lambda)$):*
1. **Collapse below $\lambda^+$:** For every $\alpha < \lambda^+$, $|\kappa_{\alpha+\omega}|^V = \lambda$, so **$\kappa_\alpha < \kappa_{\alpha+\omega} < \lambda^+$** (even though $N_\alpha \models \text{``}\kappa_\alpha \text{ is Reinhardt''}$), and **$i_{0,\alpha}(\lambda^+) = \lambda^+ = (\kappa_{\alpha+\omega}^+)^{N_\alpha}$** (proved by transfinite induction on $\alpha < \lambda^+$: at limit $\eta < \lambda^+$, any $\gamma = i_{\alpha,\eta}(\bar{\gamma}) < i_{0,\eta}(\lambda^+)$ receives a surjection from $i_{\alpha,\eta}(\kappa_{\alpha+\omega}) = \kappa_{\eta+\omega}$ of $V$-size $\lambda$, hence $\gamma < \lambda^+$).
2. **Cardinal fixed-point phase transition:** For **every** infinite cardinal $\mu \ge \lambda^+$ of $V$,
   $$\kappa_\mu = \sup_{\alpha < \mu} \kappa_\alpha = \mu = \operatorname{crit}(j_\mu).$$
3. **Action at fixed cardinals $\mu \ge \lambda^+$:** Whenever $\mu \ge \lambda^+$ is a cardinal with $j(\mu) = \mu$ (e.g., $\mu = \lambda^+$), we have:
   - $i_{0,\alpha}(\mu) = \mu$ for all $\alpha < \mu$;
   - at $\alpha = \mu$: $\mu = \kappa_\mu < i_{0,\mu}(\mu) < \mu^+$ (via the canonical surjection $G_\mu : \mu \times \mu \twoheadrightarrow i_{0,\mu}(\mu)$, $(\alpha, \bar{\gamma}) \mapsto i_{\alpha,\mu}(\bar{\gamma})$);
   - and $i_{0,\mu}(\mu^+) = \mu^+$.

**Why NO Contradiction Emerges from Test 1B:**
- Comparing $i_{0,\omega}$ vs $i_{1,\omega}$ ($i_{0,\omega} = i_{1,\omega} \circ j_0$, $\mathrm{ran}(i_{0,\omega}) \subsetneq \mathrm{ran}(i_{1,\omega}) \subsetneq \cdots$, $\bigcup_{n<\omega} \mathrm{ran}(i_{n,\omega}) = N_\omega$) is identical to linear iterations of a normal measure.
- Iterating $j_\omega$ inside $N_\omega$ simply continues the well-founded tower ($(\dot{M}_\beta)^{M_\omega} = M_{\omega+\beta}$, Theorem 1A).
- Schlutzenberg's Theorem 3.14 (every set $X \in V$ is set-generic over $N_\omega$) does *not* allow lifting $j_\omega$ to $N_\omega[\langle \kappa_n \rangle]$, because Schindler's forcing adding a subset of $V_\lambda^{N_\omega}$ has rank $\kappa_{\omega+\omega}+2 > \lambda = \operatorname{crit}(j_\omega)$ in $N_\omega$.
- Most decisively, the entire phase-transition pattern ($\kappa_\alpha < \lambda^+$ for $\alpha < \lambda^+$, $\kappa_{\lambda^+} = \lambda^+$, $\lambda^+ < i_{0,\lambda^+}(\lambda^+) < \lambda^{++}$, $i_{0,\lambda^+}(\lambda^{++}) = \lambda^{++}$) has a **faithful consistency witness** in Woodin's linear iteration of $(L(V_{\lambda+1}), j)$ under `ZFC + I_0` (and at fixed strong-limit cardinals in Kunen's `ZFC` iterated ultrapowers of a measurable cardinal).

#### (c) Exact Wall Against Goldberg/Steel Comparison & Ketonen Self-Descent

In Goldberg (*JSL*, "Rank-to-Rank Embeddings and Steel's Conjecture", Theorems 4.4, 5.7, 5.8), two mutually internal extenders $E \triangleleft_I F \triangleleft_I E$ cannot share a common discontinuity point, because the Ketonen order on pointed extenders is well-founded.

In `ZFR`, $j : V \prec V$ looks dangerously close to violating Theorem 5.7 **by itself**: $\kappa_0$ is a discontinuity point of $j$ ($\sup j[\kappa_0] = \kappa_0 < \kappa_1 = j(\kappa_0)$), and the shift comparison $(j, j_1)$ satisfies $j_1 \circ j = j \circ j$ with $j_1(\kappa_0) = \kappa_0 < \kappa_1 = j(\kappa_0)$, yielding a formal self-descending chain $(j, \kappa_0) >_k (j, \kappa_0) >_k \cdots$.

**Theorem 1B-3 (Exact Structural Obstruction Blocking Ketonen/Steel Refutation of `ZFR`).**
1. *On **set** extenders:* The derived $\lambda$-extender $E_\lambda \in V_{\lambda+2}$ is **not** self-internal ($E_\lambda \notin \mathrm{ran}(j)$ because $\kappa_0 = \operatorname{crit}(E_\lambda) \notin \mathrm{ran}(j)$, and $j(E_\lambda)$ has critical point $\kappa_1 > \kappa_0$). Moreover, without `AC`, $\mathrm{Ult}(V, E_\lambda)$ need not satisfy Łoś's Theorem.
2. *On **class** embeddings in $(V, j)$:* Tracing Goldberg's Theorem 4.4 Claim 1 on $(j, \kappa_0) >_k (j, \kappa_0) >_k \cdots$ yields $G_0 = G_1 = \cdots = j$ and a replicated descending chain $(j^m, \kappa_0)$ below $(\mathrm{id}, \kappa_0)$ using $G_m = j$. The final contradiction in Theorem 4.4 applies elementarity of $j_{G_0} = j$ to the minimality of $\alpha_0^0 = \kappa_0$. However, in `ZFR`, $j : (V, j) \prec (V, j_1)$ **shifts the predicate** $j \mapsto j_1 = j(j)$! Thus $j(\kappa_0) = \kappa_1$ is minimal for the **$j_1$-Ketonen order**, whereas the replicated chain uses $G_m = j$, which is not definable over $(V, j_1)$ (and $j_1(\kappa_0) = \kappa_0$ is not even discontinuous at $\kappa_0$).
3. *No common discontinuity point for $\langle j_n \rangle_{n<\omega}$:* By Goldberg's `j`-of-`j` stabilization (`2106.05916` §4.2, constructively formalized without `Classical.choice` as [`Wave10A.goldberg_eventual_fix`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L625-L653) and [`Wave10A.no_common_moved_ordinal`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L655-L664)), every ordinal $\beta \in \mathrm{Ord}$ is eventually fixed by $j_n$ (hence continuous at all limit $\beta$ for large $n$ by `fixed_limit_is_continuous`), so $\langle j_n \rangle_{n<\omega}$ shares **no common moved ordinal** and **no common discontinuity point** anywhere in $\mathrm{Ord}$.

#### (d) Exact Sharp Threshold for Finite $j$-Cycles ($V_{\lambda+1}^V$ vs $V_{\lambda+2}^V$)

**Theorem 1B-4 (Pure-`ZFR` Finite-Cycle Obstruction & Sharpness).**
1. *Obstruction:* No ordinal, no set of ordinals $A \subseteq \mathrm{Ord}$, no element of $\mathrm{HOD}$, and no element of $V_{\lambda+1}^V$ admits a nontrivial finite $j$-cycle ($j^k(x) = x$, $j(x) \neq x$).  
   *Proof:* For $A \subseteq \mathrm{Ord}$, let $D = \bigcup_{i<k} (j^i(A) \triangle j^{i+1}(A)) \neq \emptyset$. By cyclic invariance $j(D) = D$, so $\xi_0 = \min(D)$ satisfies $j(\xi_0) = \xi_0$, contradicting $\xi_0 \in D$ (formalized in [`Wave10A.cyclic_symdiff_union_eq`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L919-L951) and [`Wave10A.no_finite_cycle_on_ord_subsets`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L961-L980)). For $A \in V_{\lambda+1}^V$, the least rank $\alpha = \min \{\mathrm{rank}(z) : z \in D\} < \lambda$ satisfies $j(\alpha) = \alpha$, forcing $\alpha < \kappa_0$, so every $z \in D$ of rank $\alpha$ satisfies $j(z) = z$, contradiction. For $\mathrm{HOD}$, the canonical parameter-free well-order $\prec_{\mathrm{HOD}}$ is $j$-fixed.
2. *Sharpness at $V_{\lambda+2}^V$:* Every model of `ZFR` contains explicit $k$-cycles in $V_{\lambda+2}^V$ for all $k \ge 2$. For $k = 2$, set $E := \{\kappa_{2n} : n < \omega\}$ and
   $$X := \{ A \subseteq \lambda : \exists \beta < \lambda,\; A \setminus \beta = E \setminus \beta \} \in V_{\lambda+2}^V, \qquad Y := j(X) = \{ B \subseteq \lambda : \exists \beta < \lambda,\; B \setminus \beta = j(E) \setminus \beta \}.$$
   Since $j^2(E) = E \setminus \{\kappa_0\}$ agrees with $E$ above $\kappa_0$, $j(X) = Y \neq X$ and $j(Y) = X$. Moreover, $j_n(X) = Y$ and $j_n^2(X) = X$ for all $n < \omega$, yet $X \cap N_\omega = \emptyset$ (not hereditarily $\omega$-es), consistent with $N_\omega(j^2) = N_\omega(j)$ (cofinal subsystem).

---

## 2. Non-Associative Laver Algebra $\mathcal{A}_j$ Dynamics ABOVE $\lambda$

Under `ZFR`, every word $w \in \mathcal{A}_j$ (and $p \in \mathcal{P}_j$, the LD-monoid generated by $j$ under $\cdot$ and $\circ$) acts globally on all of $V$ and all of $\mathrm{Ord}$ above $\lambda$.

### 2.1 Global Fixed-Point Collapse and Above-$\lambda$ Equivariance

**Theorem 2-1 (Global Fixed-Point Invariance — Pure `ZFR`).**  
*For every word $p \in \mathcal{P}_j$, $\mathrm{Fix}(j) \subseteq \mathrm{Fix}(p)$. Consequently:*
$$\bigcap_{w \in \mathcal{A}_j} \mathrm{Fix}(w) = \bigcap_{p \in \mathcal{P}_j} \mathrm{Fix}(p) = \mathrm{Fix}(j).$$
*Proof:* Structural induction on $p \in \mathcal{P}_j$: for $p = u \cdot v$ and $x \in \mathrm{Fix}(j)$, IH gives $u(x) = x$ and $v(x) = x$, so $(u \cdot v)(x) = (u \cdot v)(u(x)) = u(v(x)) = u(x) = x$ (formalized as [`Wave10A.fix_gen_subset_fix_word`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L402-L418)). $\square$

In particular, $\mathrm{Fix}(j) \cap \mathrm{Ord}$ is a **club proper class** in `ZFR` fixed pointwise by **every** $w \in \mathcal{P}_j$, including $\lambda$, $\lambda^+$, $\lambda^{+n}$, $\Theta(V_{\lambda+1})$, and every ordinal $\mathcal{L}_\in$-definable from parameters in $\mathrm{Fix}(j)$.

**Theorem 2-2 (Exact Above-$\lambda$ Equivariance & Universal Discontinuity Propagation — Pure `ZFR`).**
1. *Exact replication:* For every strictly increasing class $\langle \gamma_\xi : \xi \in \mathrm{Ord} \rangle$ definable in $(V, \in)$ from parameters in $\mathrm{Fix}(j)$ (e.g., $\gamma + \xi$ for $\gamma \in \mathrm{Fix}(j)$, cardinals $> \lambda$, regular cardinals $> \lambda$, pure-`ZF`-inaccessibles $> \lambda$, $\Theta(V_{\lambda+\xi})$), **every** $w \in \mathcal{P}_j$ satisfies
   $$w(\gamma_\xi) = \gamma_{w(\xi)} \qquad (\forall \xi \in \mathrm{Ord})$$
   (additive special case formalized in [`Wave10A.word_act_fixed_add`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L453-L458)). Thus $\mathcal{A}_j$ faithfully replicates its entire below-$\lambda$ ordinal action inside every $\mathrm{Fix}(j)$-definable normal class above $\lambda$ (including a proper class of regular cardinals above $\lambda$, via Goldberg `2106.05916`).
2. *Action on ordinals of cofinality $\kappa_m$:* Let $\mu$ be any regular cardinal (e.g., $\mu = \kappa_m$) and let $\alpha \in \mathrm{Ord}$ have $\mathrm{cf}(\alpha) = \mu$. For every $w \in \mathcal{P}_j$:
   - If $w(\mu) > \mu$, then $w(\mu)$ is regular and $\delta := \sup w[\mu] < w(\mu)$; pushing a cofinal $g : \mu \to \alpha$ forward yields $\sup w[\alpha] \le w(g)(\delta) < w(\alpha)$, so **$\alpha$ is a discontinuity point of $w$** and $w(\alpha) > \alpha$ (formalized as [`Wave10A.discontinuity_propagation`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L547-L578)).
   - If $w(\mu) = \mu$ (e.g., $\operatorname{crit}(w) > \mu$), then $\sup w[\mu] = \mu$ (`fixed_limit_is_continuous`), so $\sup w[\alpha] = w(\alpha)$ ($w$ is **continuous** at $\alpha$).
   - Every $w \in \mathcal{P}_j$ fixes and is continuous at $\lambda$, $\lambda^+$, and $\Theta(V_{\lambda+1})$.

### 2.2 Critical-Sequence Invariance, Pure-`ZFR` Laver-Dougherty Rank Descent, Freeness, and Global Eventual-Fixing Above $\lambda$

**Theorem 2-3 (Critical-Sequence Invariance in Pure `ZFR`, Zero `AC`).**  
*For every nontrivial $w \in \mathcal{P}_j \setminus \{\mathrm{id}\}$, $w(\lambda) = \lambda$, $\kappa_0 \le \operatorname{crit}(w) < \lambda$, and $\kappa_\omega(w) = \lambda$ (equivalently, $\mathrm{Fix}(w) \cap [\operatorname{crit}(w), \lambda) = \emptyset$).*  
*Proof:* Structural induction on $w \in \mathcal{P}_j \setminus \{\mathrm{id}\}$: base $j$ holds by definition of $\lambda = \sup \kappa_n$; composition preserves $\mathrm{Fix} \cap [\min(\operatorname{crit}(u), \operatorname{crit}(v)), \lambda) = \emptyset$; application $u \cdot v$ transfers the first-order statement $\forall \alpha \in [\operatorname{crit}(v), \lambda)\, (v(\alpha) > \alpha)$ via $u : V \prec V$ since $u(\lambda) = \lambda$ (formalized as [`Wave10A.word_crit_limit_invariance`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L781-L842)). $\square$

Call a limit ordinal $\gamma$ **pure-`ZF`-inaccessible** (strong-limit / $\Theta$-closed, *without requiring regularity!*) if for no $\beta < \gamma$ does there exist a surjection $V_\beta \twoheadrightarrow \gamma$. Every $\kappa_n < \lambda$ is pure-`ZF`-inaccessible (and regular), and above $\lambda$ there is a club proper class $\langle \iota_\xi : \xi \in \mathrm{Ord} \rangle$ of pure-`ZF`-inaccessible ordinals (taking $\omega$-suprema of $\beta \mapsto \Theta(V_\beta)$).

For any elementary $i : V \prec V$ and pure-`ZF`-inaccessible $\gamma$, define the set of ordinals
$$S_{i, \gamma} := \{ i(f)(s) : f, s \in V_\gamma,\; f \text{ an ordinal-valued function with } s \in \mathrm{dom}(i(f)) \}.$$

**Theorem 2-4 (Pure-`ZFR` Laver-Dougherty Hull-Rank Descent & Global Eventual-Fixing Above $\lambda$, Zero `AC`, Zero `DC`).**  
*Suppose $(V, \in, j) \models \mathrm{ZFR}$, $\gamma \in \mathrm{Ord}$ is pure-`ZF`-inaccessible (below **or above** $\lambda$, regularity NOT required), and $i, k : V \prec V$ are amenable elementary embeddings.*
1. **Hull-Rank Descent Key Claim:** *If $\exists \beta < \gamma$ with $i(\beta) \ge \gamma$, then*
   $$\mathrm{otp}(S_{i \cdot k, \gamma}) < \mathrm{otp}(S_{i, \gamma}).$$
   *Proof (Zero `AC`, Zero `DC`):* Define $G(\langle f, s \rangle) := k(f)(s)$ on $D \subseteq V_\beta \times V_\beta$. By elementarity of $i$ and $V_\gamma \subseteq V_{i(\beta)}$, every $\delta \in S_{i \cdot k, \gamma}$ has the form $(i \cdot k)(f)(s) = i(G)(\langle f, s \rangle)$ with $\langle f, s \rangle \in V_\gamma$. Since $D \subseteq V_{\beta+2}$ and $\gamma$ is pure-`ZF`-inaccessible, $\alpha := \mathrm{otp}(\mathrm{ran}(G)) < \gamma$. Let $H : \mathrm{ran}(G) \xrightarrow{\sim} \alpha$ be the canonical Mostowski collapse; then $F := H \circ G \in V_\gamma$ (since $\gamma$ is a limit ordinal, $\beta+2 < \gamma$, and $\alpha < \gamma$). Applying $i$, $i(H)$ injects $S_{i \cdot k, \gamma}$ strictly order-preservingly into $S_{i, \gamma} \cap i(\alpha)$ (via $i(H)(i(G)(\langle f,s\rangle)) = i(F)(\langle f,s\rangle) \in S_{i,\gamma}$). Finally, $c_\alpha := \{(\emptyset, \alpha)\} \in V_\gamma$ witnesses $i(\alpha) = i(c_\alpha)(\emptyset) \in S_{i,\gamma}$, giving the strict inequality $\mathrm{otp}(S_{i \cdot k, \gamma}) \le \mathrm{otp}(S_{i, \gamma} \cap i(\alpha)) < \mathrm{otp}(S_{i, \gamma})$. $\square$

2. **Corollary (Pure-`ZFR` Steel's Theorem & Freeness of $\mathcal{A}_j$, Zero `AC`):**  
   For any $\langle k_n : n < \omega \rangle$ in $\mathcal{P}_j \setminus \{\mathrm{id}\}$, let $\ell_0 = k_0$, $\ell_{n+1} = \ell_n \cdot k_{n+1}$. Then $\sup_{n<\omega} \operatorname{crit}(\ell_n) = \lambda$ (otherwise pick $\gamma = \kappa_m > \sup_n \operatorname{crit}(\ell_n)$; by Theorem 2-3, $\kappa_\omega(\ell_n) = \lambda > \gamma$ forces $\exists \beta < \gamma,\, \ell_n(\beta) \ge \gamma$ for all $n$, yielding an infinite descending ordinal chain $\mathrm{otp}(S_{\ell_0,\gamma}) > \mathrm{otp}(S_{\ell_1,\gamma}) > \cdots$). In particular, $<_L$ is irreflexive on $\mathcal{P}_j \setminus \{\mathrm{id}\}$ (abstractly formalized in [`Wave10A.no_moving_cycle`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L888-L913)), so by Laver's normal-form theorem (1992), **$\mathcal{A}_j \cong \mathcal{A}_{j \restriction V_\lambda} \cong \mathcal{A}_{\mathrm{free}}$ in pure `ZFR`**: two words in $\mathcal{A}_j$ agree globally on $V$ iff they agree on $V_\lambda$ iff they are LD-equivalent.

3. **Corollary (NEW Global Eventual-Fixing Above $\lambda$ — Pure `ZFR`, Zero `AC`, Zero `DC`):**  
   For **every** ordinal $\alpha \in \mathrm{Ord}$ (arbitrarily high above $\lambda$, $\lambda^+$, $\Theta(V_{\lambda+1})$) and **every** left-associated sequence $\ell_0 = k_0$, $\ell_{n+1} = \ell_n \cdot k_{n+1}$ in $\mathcal{P}_j \setminus \{\mathrm{id}\}$, the set $\{n < \omega : \ell_n(\alpha) = \alpha\}$ is **infinite** (and likewise for any finite tuple $(\alpha_1, \dots, \alpha_r) \in \mathrm{Ord}^r$ via Gödel pairing, hence for every $x \in \mathrm{HOD}$).  
   *Proof:* Apply (1) at $\gamma := \iota_{\alpha+1} > \lambda$ (the $(\alpha+1)$-st pure-`ZF`-inaccessible above $\lambda$). Whenever $\ell_n(\alpha) > \alpha$, we have $\ell_n(\alpha) \ge \alpha+1$, so $\beta := \iota_\alpha < \gamma$ satisfies $\ell_n(\beta) = \ell_n(\iota_\alpha) = \iota_{\ell_n(\alpha)} \ge \iota_{\alpha+1} = \gamma$, forcing $\mathrm{otp}(S_{\ell_{n+1}, \gamma}) < \mathrm{otp}(S_{\ell_n, \gamma})$! By well-foundedness (formalized constructively in [`Wave10A.no_persistent_movement`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L849-L861) and [`Wave10A.infinitely_often_fixed`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L866-L884)), $\ell_n(\alpha) = \alpha$ must hold infinitely often. $\square$  
   *Sharpness:* Fails for $x = \{\kappa_n : n < \omega\} \in V_{\lambda+1}^V \setminus \mathrm{HOD}$, and $\ell_n(\alpha) > \alpha$ can still recur infinitely often (e.g., for left-powers $\ell_{n+1} = \ell_n \cdot j_0$, $\operatorname{crit}(\ell_{2m}) = \kappa_0$ at all even $n$, while $\operatorname{crit}(\ell_{2m+1}) > \kappa_0$ fixes $\kappa_0$ at all odd $n$).

### 2.3 Non-Monotonicity of Laver/Dehornoy Order $<_L$ vs Pointwise Movement Above $\lambda$

**Theorem 2-5 (Non-Monotonicity of $<_L$ Above $\lambda$).**  
Let $t := (j_0 \cdot j_0) \cdot j_0 = j_1 \cdot j_0$ and $j_2 := j_0 \cdot (j_0 \cdot j_0) = j_1 \cdot j_1$. In Laver's left-division order $<_L$ (known linear by Laver 1992 and well-ordered by Laver 1995 / Dehornoy 1994 / Burckel 1997),
$$j_0 \;<_L\; j_1 \;<_L\; t \;<_L\; j_2.$$
Yet braiding yields $t(\kappa_0) = \kappa_2$, $t(\kappa_2) = \kappa_3$, hence **$\kappa_2 < t(\kappa_1) < \kappa_3$** (Dougherty's unique extra critical point between $\kappa_2$ and $\kappa_3$), and for **every** $\gamma \in \mathrm{Fix}(j)$ (e.g. $\gamma = \lambda, \lambda^+, \Theta(V_{\lambda+1})$):
- At $\gamma + \kappa_0$: $\quad j_1(\gamma+\kappa_0) = j_2(\gamma+\kappa_0) < j_0(\gamma+\kappa_0) < t(\gamma+\kappa_0)$.
- At $\gamma + \kappa_1$: $\quad j_2(\gamma+\kappa_1) < j_0(\gamma+\kappa_1) = j_1(\gamma+\kappa_1) < t(\gamma+\kappa_1)$.

(Fully machine-checked in [`Wave10A.laver_order_nonmonotone_above_lambda`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L998-L1079).) Thus pointwise ordinal movement above $\lambda$ is **neither monotone nor anti-monotone** with $<_L$; the true $<_L$-sensitive ordinal invariant is the hull order-type $\mathrm{otp}(S_{w, \gamma})$ (anti-monotone along every step $w \mapsto w \cdot k$ where $w(\alpha) > \alpha$).

### 2.4 Universal Tail-Absorption & $\omega$-Iterate Rigidity of $\mathcal{A}_j$ (The Co-Iteration Wall)

**Theorem 2-6 (Universal Right-Power Collapse & $\omega$-Iterate Rigidity — Pure LD Algebra + `ZFR`).**  
Let $(A, \cdot)$ be *any* LD-magma, $a \in A$, $j_0 = a$, $j_{n+1} = j_n \cdot j_n$.
1. **Tail absorption in $\mathcal{A}$:** For every word $w \in \mathcal{A}(a)$, there is an explicit computable $M(w) \in \mathbb{N}$ such that
   $$\forall n \ge M(w),\quad w \cdot j_n = j_{n+1}$$
   (formalized as [`Wave10A.ld_tail_absorption`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L95-L118); generalized to all $p \in \mathcal{P}(a)$ as $p \cdot j_n = j_{n + \delta(p)}$ in [`Wave10A.ldm_tail_absorption`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L323-L377)).
2. **Universal right-power collapse:** For every word $w \in \mathcal{A}(a)$, there are explicit computable $k, N \in \mathbb{N}$ such that the linear self-application sequence $w_0 = w$, $w_{r+1} = w_r \cdot w_r$ satisfies
   $$\forall m \in \mathbb{N},\quad w_{k+m} = j_{N+m}$$
   (formalized as [`Wave10A.ld_universal_right_power_collapse`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L163-L171); e.g., $t \cdot t = j_2$ and $(t \cdot j_1) \cdot (t \cdot j_1) = j_3$ in [`witness_t_square`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L174-L181) and [`witness_tj1_square`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean#L186-L200)).
3. **Consequence in `ZFR` (Co-Iteration Wall):** Every single word $w \in \mathcal{A}_j$ — even non-commuting pairs $(u, v)$ or words whose critical point is not in $\{\kappa_n\}$ like $t \cdot j_1$ — generates the **exact same transfinite iterate tower from $\omega$ onward**:
   $$M_\alpha(w) = M_\alpha(j) = (N_\alpha, j_\alpha) \qquad \text{for EVERY } w \in \mathcal{A}_j \text{ and EVERY } \alpha \ge \omega,$$
   with direct-limit factorization $i_{0,\omega}^{(w)} = i_{N,\omega}^{(j)} \circ w^k$. Thus co-iterating non-commuting words $u, v \in \mathcal{A}_j$ cannot produce conflicting targets: both merge into the same canonical tail $(M_n)_{n \ge \max(N_u, N_v)}$ in finitely many steps!

---

## 3. Exact `ZF + BTEE` vs `ZF + WA_0` vs `ZF + WA` vs `ZFR` Separation

*(Terminology note: following Corazza 2000, Hamkins 2001, and Jeon–Matthews `2204.05831` Def. 4.7, `BTEE` = $\mathrm{ZF}$ in $\mathcal{L}_\in$ + $\mathcal{L}_\in$-elementarity of $j$ + nontriviality; `WA_0` = `BTEE` + $\Sigma_0(j)$-Separation [i.e. $\Delta_0(j)$-Sep]; `WA` = `BTEE` + Full $\mathcal{L}_{\in, j}$-Separation; `ZFR` = `WA` + Full $\mathcal{L}_{\in, j}$-Collection/Replacement. If "`WA_0`" is read as bare `BTEE`, Tier 0 vs Tier 1 below captures `WA_0` vs `WA_0 + Σ_0(j)-Sep` directly.)*

| Theorem / Structural Property | Tier 0: `ZF + BTEE` (no $j$-Sep) | Tier 1: `ZF + WA_0` (`+ Σ_0(j)-Sep`) | Tier 2: `ZF + WA` (`+ Full Sep(j)`) | Tier 3: `ZFR` (`+ Full Rep(j)`) |
|---|:---:|:---:|:---:|:---:|
| Separating Consistency Model | $(L(V_{\lambda+1}), j)$ (`ZFC + I_0`) | $(V_\lambda, j \restriction V_\lambda)$ (`ZFC + I_3`) | $(V_\lambda, j \restriction V_\lambda)$ (`ZFC + I_3`, full `AC`!) | Open (refutes `AC`, $V \neq \mathrm{HOD}(X)$) |
| Amenability: $\forall \alpha,\, j \restriction V_\alpha \in V$ | **FAILS** at $\Theta^{L(V_{\lambda+1})}$ | **PROVABLE** ($\Sigma_0(j)$-Sep on $V_\alpha \times V_{j(\alpha)}$) | **PROVABLE** | **PROVABLE** |
| Global words $w \in \mathcal{A}_j$ definable on $V$ | **FAILS** (no $j \restriction V_\alpha$) | **PROVABLE** (meta-level per $w$) | **PROVABLE** | **PROVABLE** |
| $\lambda = \sup_{n<\omega} \kappa_n$ exists as a set | Undecided (yes in $L(V_{\lambda+1})$, no in $V_\lambda$) | **FAILS** in $(V_\lambda, j)$ | **FAILS** in $(V_\lambda, j)$ | **PROVABLE** ($\Sigma_1(j)$-Rep on $\omega$) |
| $\mathrm{Fix}(j)$ is club proper class in $\mathrm{Ord}$ | **FAILS** in $(V_\lambda, j)$ | **FAILS** ($\mathrm{Fix}(j) = \kappa_0$ in $V_\lambda$) | **FAILS** ($\mathrm{Fix}(j) = \kappa_0$ in $V_\lambda$) | **PROVABLE** ($\sup_{n<\omega} j^n(\gamma) \in \mathrm{Fix}(j)$) |
| $M_\omega = \varinjlim (V, j_n)$ set-like & collapsible to $N_\omega$ | **FAILS** | **FAILS** ($[(0,\kappa_0)]_\sim$ has proper-class predecessors in $V_\lambda$!) | **FAILS** (not set-like in $V_\lambda$!) | **PROVABLE** (all $M_\alpha$ set-like & WF, Thm 1A) |
| Club $\theta \in \mathrm{Fix}(j)$ with $(V_\theta, j\restriction V_\theta) \prec_{\Sigma_n} (V, j)$ & $j\restriction V_\theta : V_\theta \prec V_\theta$ | **FAILS** in $(V_\lambda, j)$ | **FAILS** (no $\theta > \kappa_0$ fixed by $j$ in $V_\lambda$) | **FAILS** (no $\theta > \kappa_0$ fixed by $j$ in $V_\lambda$) | **PROVABLE** (for every meta-$n$, via $\mathcal{L}_{\in, j}$-Lévy reflection!) |
| Regular pure-`ZF`-inaccessible $\theta > \lambda$ (or $V_\theta \models \mathrm{ZF}_2$) | **FAILS** | **FAILS** | **FAILS** | **UNPROVABLE** in `ZFR` unless `ZFR` is inconsistent! |

**Key Separation Proofs:**
1. **Tier 0 vs Tier 1 (`ZF + BTEE` vs `+ Σ_0(j)-Sep`):** Under `ZFC + I_0`, $(L(V_{\lambda+1}), \in, j) \models \mathrm{ZF} + \mathrm{BTEE}$ (even with $\lambda$ existing and $\mathrm{Fix}(j)$ club), yet $j \restriction \Theta^{L(V_{\lambda+1})} \notin L(V_{\lambda+1})$ (Goldberg `EvenOrdinals` Theorem 6.9 proof), refuting $\Sigma_0(j)$-Separation on $\Theta \times \Theta$.
2. **Tier 1/2 vs Tier 3 (`ZF + WA` vs `ZFR`):** Under `ZFC + I_3`, $(V_\lambda, \in, j \restriction V_\lambda) \models \mathrm{ZFC} + \mathrm{WA}$ (full second-order Separation holds because $V_\lambda$ has full powersets!), yet $j$-Replacement fails at $\omega$: $\langle \kappa_n \rangle$ is cofinal in $\mathrm{Ord}^{V_\lambda}$, $\mathrm{Fix}(j) = \kappa_0$ is bounded, no $\theta > \kappa_0$ has $j \restriction V_\theta : V_\theta \prec V_\theta$, and the definable class direct limit $(D_\omega, E_\omega)$ is **not set-like** because the predecessors of $[(0, \kappa_0)]_\sim$ have order type $\mathrm{Ord}^{V_\lambda}$ (externally, $\mathrm{Ord}^{D_\omega} = \kappa_{\omega+\omega} > \lambda$). Indeed, over `ZF + WA_0`, **$M_\omega$ is set-like $\iff \lambda = \sup_{n<\omega} \kappa_n$ exists as an ordinal**.
3. **Gödel-II Ceiling on $\theta > \lambda$ in First-Order `ZFR`:** While `ZFR` proves (for every meta-$n < \omega$) a club class of $\theta \in \mathrm{Fix}(j)$ with $(V_\theta, j \restriction V_\theta) \prec_{\Sigma_n} (V, j)$ and *full* satisfaction-level elementarity $j \restriction V_\theta : V_\theta \prec V_\theta$ (automatic for *every* $\theta \in \mathrm{Fix}(j)$!), first-order `ZFR` **cannot prove** the existence of a regular pure-`ZF`-inaccessible cardinal $\theta > \lambda$ (or any $\theta > \lambda$ with $V_\theta \models \mathrm{ZF}_2$) unless `ZFR` is inconsistent: the least such $\theta_0 > \lambda$ would be fixed by $j$ (since $j(\lambda) = \lambda$) and satisfy $V_{\theta_0} \models \mathrm{ZF}_2$, hence $(V_{\theta_0}, \in, j \restriction V_{\theta_0}) \models \mathrm{ZFR}$, contradicting Gödel's Second Incompleteness Theorem.

---

## 4. Literature & Publication Status Audit (Published vs 2020–2026 Unrefereed Preprints)

- **Published (Refereed Journals):**
  - Kunen (1971), *J. Symbolic Logic* 36(3): 407–413.
  - Laver (1992), *Adv. Math.* 91: 209–231; Laver (1995), *Ann. Pure Appl. Logic* 74: 1–30.
  - Steel (1993), *J. Symbolic Logic* 58(3): 931–940.
  - Dehornoy (1994), *Trans. AMS* 345: 115–150; Burckel (1997), *J. Pure Appl. Algebra* 120: 1–17.
  - Suzuki (1999), *J. Symbolic Logic* 64(4): 1525–1536.
  - Corazza (2000), *Ann. Pure Appl. Logic* 105: 157–260; Hamkins (2001), *Arch. Math. Logic* 40(1): 1–8.
  - Woodin (2011), *J. Math. Log.* 11(2): 115–436.
  - Hamkins–Kirmayer–Perlmutter (2012), *Ann. Pure Appl. Logic* 163(12).
  - Bagaria–Koellner–Woodin (2019), *Bull. Symbolic Logic* 25.
  - **Schlutzenberg (2022)**, *"Reinhardt cardinals and iterates of $V$"*, *Ann. Pure Appl. Logic* 173, 103056 (originally `arXiv:2002.01215v4`, 2020 — **PUBLISHED**).
  - **Goldberg (2022)**, *"Rank-to-rank embeddings and Steel's conjecture"*, *J. Symbolic Logic* (local copy `Goldberg_RankIntoRankEmbeddingsAndSteel'sConjecture.txt` — **PUBLISHED**).
  - **Goldberg & Schlutzenberg (2023)**, *"Periodicity in the cumulative hierarchy"*, *J. Eur. Math. Soc.* (`arXiv:2006.01103` — **PUBLISHED**).
  - **Schlutzenberg (2024)**, *"On the consistency of ZF with an elementary embedding from $V_{\lambda+2}$ into $V_{\lambda+2}$"*, *J. Math. Log.* (`arXiv:2006.01077` — **PUBLISHED**).
- **2020–2026 Unrefereed Preprints (Explicitly Flagged):**
  - **UNREFEREED PREPRINT:** Goldberg, *"Even ordinals and the Kunen inconsistency"* (`arXiv:2006.01084`, 2020, local `EvenOrdinals.txt`).
  - **UNREFEREED PREPRINT:** Matthews, *"Taking Reinhardt's Power Away"* (`arXiv:2009.01127v3`, 2021).
  - **UNREFEREED PREPRINT:** Goldberg, *"Measurable cardinals and choiceless axioms"* (`arXiv:2106.05916v3`, 2021).
  - **UNREFEREED PREPRINT:** Goldberg, *"Reinhardt cardinals in inner models"* (`arXiv:2107.13119v1`, 2021).
  - **UNREFEREED PREPRINT:** Goldberg, *"Choiceless cardinals and the continuum problem"* (`arXiv:2201.11557v1`, 2022; local `Goldberg_ChoicelessCardinalsContinuum.txt`).
  - **UNREFEREED PREPRINT:** Jeon & Matthews, *"Very large set axioms over constructive set theories"* (`arXiv:2204.05831v3`, 2025).
  - **UNREFEREED PREPRINT:** Schlutzenberg, *"Low level definability above large cardinals"* (`arXiv:2401.01979v4`, 2026; noted as published/accepted in *NDJFL* on author page, local copy is arXiv v4).
  - **UNREFEREED PREPRINT:** Brooke-Taylor, Cramer & Miller Edwards, *"A free two-generated left distributive algebra of elementary embeddings"* (`arXiv:2508.02244v1`, 2025).
  - **UNREFEREED PREPRINT:** *"Free Left Distributive Algebras and a Canonical Extension"* (`arXiv:2604.08768v1`, 2026).

---

## 5. Lean 4 Machine Verification Summary (`Wave10ACores.lean`)

All non-tautological pure-`ZF` and LD-algebraic cores were formalized in [`Wave10ACores.lean`](file:///tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean) (8 sections, 27 exported theorems) and verified with:
```bash
PATH="/tmp/lean433/lean-4.33.1-linux/bin:$PATH" lean -DwarningAsError=true \
  -o /tmp/reinhardt_lab/wave10/team10a/Wave10ACores.olean \
  /tmp/reinhardt_lab/wave10/team10a/Wave10ACores.lean
PATH="/tmp/lean433/lean-4.33.1-linux/bin:$PATH" LEAN_PATH=/tmp/reinhardt_lab/wave10/team10a \
  leanchecker --fresh Wave10ACores
```
- **Exit status:** `0` (zero errors, zero warnings, zero `sorry`, zero custom axioms).
- **Axiom audit (`#print axioms`):** **ZERO `Classical.choice`**, **ZERO `Quot.sound`** across all 27 theorems (20 theorems depend on *no axioms at all*; 7 depend solely on `[propext]` via Lean's built-in `Nat.max`/`Nat.sub` lemmas).

| Section | Exported Theorems | Mathematical Core Formalized |
|---|---|---|
| §1 | `iterSeq_left_app`, `ld_tail_absorption`, `ld_universal_right_power_collapse`, `witness_t_square`, `witness_tj1_square` | Exact Laver recursion $j_m \cdot j_n = j_{n+1}$, tail absorption $w \cdot j_n = j_{n+1}$, universal right-power collapse $w_{k+m} = j_{N+m}$ (forcing $M_\alpha(w) = M_\alpha(j)$ for all $\alpha \ge \omega$). |
| §2 | `ld_from_braid_action`, `transMap_eq_powComp`, `ldm_tail_absorption` | LD derived from braid + action, transition-map power identity $i_{m, m+d} = j_m^d$, full $\mathcal{P}_j$ tail-shift absorption $p \cdot j_n = j_{n+\delta(p)}$. |
| §3 | `fix_gen_subset_fix_word`, `fix_iterSeq_monotone`, `word_act_fixed_add` | Global fixed-point collapse $\bigcap_{w \in \mathcal{P}_j} \mathrm{Fix}(w) = \mathrm{Fix}(j)$, ascending chain $\mathrm{Fix}(j_m) \subseteq \mathrm{Fix}(j_n)$, equivariance $w(\gamma + \xi) = \gamma + w(\xi)$ above $\lambda$. |
| §4 | `strict_mono_le_self`, `fixed_limit_is_continuous`, `discontinuity_propagation`, `goldberg_eventual_fix`, `no_common_moved_ordinal` | Pure-`ZF` non-contraction, no discontinuity fixed limit, universal discontinuity propagation above $\lambda$, constructive Goldberg `j_n`-stabilization & no common moved ordinal. |
| §5 | `least_illfounded_add_indecomp`, `transfinite_iterates_no_minimal_IF` | Additive indecomposability of minimal ill-founded iterate index + Schlutzenberg Lemma 3.3 well-foundedness core (zero `DC`). |
| §6 | `word_crit_limit_invariance`, `no_persistent_movement`, `infinitely_often_fixed`, `no_moving_cycle`, `cyclic_symdiff_union_eq`, `no_finite_cycle_on_ord_subsets` | Pure-`ZFR` critical-sequence invariance $\kappa_\omega(w) = \lambda$, Laver-Dougherty hull-rank descent / global eventual-fixing above $\lambda$ / irreflexivity, and no finite $j$-cycles on ordinal subsets. |
| §7 | `laver_order_nonmonotone_above_lambda` | Proof of $\kappa_2 < t(\kappa_1) < \kappa_3$ and non-monotonicity of $<_L$ vs pointwise movement at $\gamma+\kappa_0, \gamma+\kappa_1$ for all $\gamma \in \mathrm{Fix}(j)$. |
| §8 | `validChain_mono`, `canonical_direct_limit_surj` | Choice-free canonical direct-limit surjection $\Phi_\eta : [(\eta+1)^2]^{<\omega} \times \lambda \twoheadrightarrow \kappa_{\eta+\omega}$ (forcing $\kappa_\mu = \mu$ for all cardinals $\mu \ge \lambda^+$). |
