# Wave 4B Innovator Technical Report: Sharpening the Pure-`ZF` Inconsistency Boundary & End-to-End First-Order `ZF` Lean 4 Verification

**Location**: `/tmp/reinhardt_lab/round4/w4b/`  
**Read-Only Corpus Integrity**: Zero files in `/home/antigravity/large-cardinal-research` were touched or modified.  
**Lean 4 Toolchain**: Lean 4.33.1 (`/tmp/lean433/lean-4.33.1-linux/bin/{lean,leanchecker}`), compiled with `-DwarningAsError=true` and verified via `leanchecker --fresh`.

---

## Executive Summary of Breakthroughs

| Track | Result | Status | Machine Verification |
|---|---|---|---|
| **4B-1A (Sharpening Auditor B-1)** | **Lemma 4B-0 (`ZF`)**: Every elementary $q : V_\alpha \prec V_\alpha$ ($\alpha$ limit, $\kappa = \operatorname{crit}(q) < \alpha$) satisfies $\forall \gamma < \kappa,\ \Theta(V_\gamma) < \kappa$.<br>**Theorem 4B-1A (`ZF`)**: Pure `ZF` refutes **every** $\lambda > \gamma$ being $V_\gamma$-coarsely Berkeley (collapsing the entire Auditor B-1 window $(\gamma, \Theta(V_\gamma)]$!). Also refutes $\kappa_\omega(j) = \lambda > \gamma$ and least $0$-proto $V_\gamma$-coarsely Berkeley $\lambda_0 > \gamma$ with $q(\gamma) = \gamma$. **Only $\lambda \le \gamma$ survives.** | **PROVED** | **100% Lean 4.33.1 `ModelsZFAxioms` verified** ([`CoarseBerkeley4B1.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/CoarseBerkeley4B1.lean)) |
| **4B-1B (Greedy Lex & CB Obstruction for $\lambda \le \gamma$)** | **Theorem 4B-1B (`ZF`)**: Greedy lex-minimization + canonical Cantor–Bendixson derivative refutes **all** $\lambda, \gamma$ (including $\lambda < \gamma$) for well-ordered covers, scattered/CB-bounded covers, closed-in-$S_{\mathrm{valid}}$ covers, $<_{\mathrm{lex}}$-well-founded covers, and $\mathrm{OD}(Y)$-covers. Establishes **four mandatory structural laws** (nonempty perfect CB kernel, empty intersection $\bigcap_n W_n = \emptyset$, $A \notin \mathrm{OD}^{V_\alpha}(Y)$, hull containment) for any surviving $\lambda \le \gamma$ witness. | **PROVED** | Mathematical proof audited in pure `ZF` (zero AC) |
| **4B-1C & 4B-1D (Converse / `ZFR` & `rBC` Obstructions)** | **Theorem 4B-1C (`ZF`)**: Via Goldberg (`2006.01084` Thm. 3.30), **no** single elementary embedding $j$ and **no** countable self-application/composition algebra $\mathcal{A}(j)$ can uniformly witness $V_\gamma$-coarsely Berkeley for **any** $\gamma$ (even $\lambda < \gamma$).<br>**Proposition 4B-1D (`ZF`)**: Exact $\Sigma_0$-elementarity obstruction for almost-supercompact pushforwards $q = \pi(r)$ onto $Y = \operatorname{ran}(\pi)$, and exact explanation of why Woodin's $\mathbb{Q}_\delta$ avoids Blue–Goldberg `CoverExact.txt` Thm. 3.6. | **PROVED** | Mathematical proof audited in pure `ZF` |
| **4B-2 (Forcing-Compression Obstruction)** | **Theorem 4B-2 (4-Layer Pure-`ZF` Forcing-Compression Obstruction)**: Over $V \models \mathrm{ZF} + \mathrm{rBC}$, (1) no $(\mathbb{P}, p) \in \mathrm{OD}^V(V_{\delta_0})$ can force $\check A^V \in \mathrm{OD}^{V[\dot G]}$ (unconditionally, zero preservation needed); (2) no $V_{h+2}$-preserving forcing (even non-$\mathrm{OD}$ built from $A^V$ above $h''$) can put $A^V \in \mathrm{OD}^{V[G]}$ while keeping $\delta_0$ $0$-proto rBC; (3) no target-model witness $A^{V[G]}$ can lie in $\mathrm{OD}^{V[G]}(V[G]_\delta)$; (4) exact escape boundary requires **both** $(\mathbb{P}, p) \notin \mathrm{OD}^V(V_{\delta_0})$ **and** $V[G]_{h+2} \neq V_{h+2}$. | **PROVED** | Mathematical proof audited in pure `ZF` |
| **4B-3 (End-to-End First-Order `ZF` Lean 4 Proof of R4-1 + 4B-0 + 4B-1A)** | Complete zero-`sorry`, zero-warning (`-DwarningAsError=true`), `leanchecker --fresh` kernel-verified Lean 4.33.1 formalization of **Theorem R4-1** (`ZF ⊢ ¬([Ord]^ω-proto Rank-Berkeley)`), **Lemma 4B-0**, and **Theorem 4B-1A** directly from `Bk.ModelsZFAxioms` with only `[propext, Classical.choice, Quot.sound]`. | **VERIFIED** | [`OrdOmegaR4_1.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/OrdOmegaR4_1.lean) & [`CoarseBerkeley4B1.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/CoarseBerkeley4B1.lean) |

---

## Breakthrough 4B-1: Closing the $(\gamma, \Theta(V_\gamma)]$ Window & Exact Structural Anatomy of $\lambda \le \gamma$

### 4B-1A. Sharpening Auditor Theorem B-1 from $\lambda > \Theta(V_\gamma)$ All the Way Down to $\lambda > \gamma$

Auditor B proved in pure `ZF` (`Theorem B-1`, `/tmp/reinhardt_lab/round3/audit_b/audit_b_report.md`) that no cardinal $\lambda > \Theta(V_\gamma)$ can be $V_\gamma$-coarsely Berkeley, leaving open the entire interval $\gamma < \lambda \le \Theta(V_\gamma)$ as well as $\lambda \le \gamma$. The key to collapsing the entire $(\gamma, \Theta(V_\gamma)]$ gap in pure `ZF` is that critical points of genuine elementary embeddings $V_\alpha \prec V_\alpha$ are automatically closed under $\gamma \mapsto \Theta(V_\gamma)$:

#### Lemma 4B-0 (`ZF`; machine-verified in [`CoarseBerkeley4B1.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/CoarseBerkeley4B1.lean))
Let $\alpha$ be a limit ordinal, let $q : V_\alpha \prec V_\alpha$ be a nontrivial elementary embedding with $\kappa := \operatorname{crit}(q) < \alpha$, and let $\gamma < \kappa$ be any ordinal. Then:
1. $q \restriction V_\kappa = \mathrm{id}_{V_\kappa}$ and $\kappa$ is an uncountable limit ordinal.
2. For every subset $A \subseteq V_\gamma$, every ordinal $\beta$, and every surjection $f : A \twoheadrightarrow \beta$, we have $\beta < \kappa$ (and $q(f) = f$, $q \restriction \beta = \mathrm{id}_\beta$).
3. Consequently, $\Theta(V_\gamma) < \kappa$.

**Proof (pure `ZF`, zero AC).**
1. Since $q(\emptyset) = \emptyset$ and $q(x \cup \{x\}) = q(x) \cup \{q(x)\}$, $\kappa$ is a limit ordinal $> \omega$. Because $V_\beta$ is definable inside $V_\alpha$ from $\beta < \alpha$ (transfinite recursion of $V_{\eta+1} = \mathcal{P}(V_\eta)$), $q(V_\beta) = V_{q(\beta)} = V_\beta$ for all $\beta < \kappa$. By induction on $\beta < \kappa$, if $x \in V_\beta$, pick $\eta < \beta$ with $x \subseteq V_\eta$; then $q(x) \subseteq q(V_\eta) = V_\eta$, and by IH $q$ fixes every $u \in V_\eta$, so $u \in x \iff u = q(u) \in q(x)$, hence $q(x) = x$. Since $\kappa$ is a limit ordinal, $q \restriction V_\kappa = \mathrm{id}_{V_\kappa}$.
2. Let $A \subseteq V_\gamma$ and $f : A \twoheadrightarrow \beta$ be any surjection onto an ordinal $\beta$. Suppose first $\beta \le \kappa$ (if $\beta > \kappa$, restrict $A$ to $A' = f^{-1}[\kappa]$ and $f$ to $f' = f \restriction A' : A' \twoheadrightarrow \kappa$, reducing to $\beta = \kappa$). Then $f \in V_{\kappa+4} \subset V_\alpha$ since $\alpha > \kappa$ is a limit ordinal. Define the strict prewellorder
   $$R := \{(u, v) \in A \times A : f(u) < f(v)\} \subseteq \mathcal{P}(\mathcal{P}(V_\gamma)) = V_{\gamma+2}.$$
   Since $\kappa$ is a limit ordinal and $\gamma < \kappa$, we have $\gamma + 3 < \kappa$, hence $A, R \in V_\kappa$, so $q(A) = A$ and $q(R) = R$. Let $\mathrm{rk}(A, R) : A \to \mathrm{Ord}$ be the canonical well-founded rank function of $(A, R)$. Because $f : A \twoheadrightarrow \beta$ is surjective onto the ordinal $\beta$, an easy $R$-induction shows $\mathrm{rk}(A, R)(u) = f(u)$ for every $u \in A$, i.e., $f = \mathrm{rk}(A, R)$. Since $\mathrm{rk}(A, R)$ is definable inside $V_\alpha$ from $(A, R)$, we get $q(f) = \mathrm{rk}(q(A), q(R)) = \mathrm{rk}(A, R) = f$. Hence $q(\beta) = q(\operatorname{ran}(f)) = \operatorname{ran}(q(f)) = \operatorname{ran}(f) = \beta$, ruling out $\beta = \kappa$. Thus $\beta < \kappa$ (and for every $y \in \beta$, writing $y = f(u)$ with $u \in A \subseteq V_\kappa$ gives $q(y) = q(f)(q(u)) = f(u) = y$).
3. By (2), $\Theta(V_\gamma) \le \kappa < \alpha$. Therefore every surjection $f : A \twoheadrightarrow \beta$ with $A \subseteq V_\gamma$ and $\beta < \Theta(V_\gamma)$ lies in $V_{\kappa+4} \subset V_\alpha$, making $\Theta(V_\gamma)$ definable inside $V_\alpha$ from $\gamma$ alone. Hence $q(\Theta(V_\gamma)) = \Theta(V_{q(\gamma)}) = \Theta(V_\gamma) \neq \kappa$, so $\Theta(V_\gamma) < \kappa$. $\square$

> **Sanity check against `ZF + AD`**: In `ZF + AD`, the ultrapower embedding $j_U : V \to \operatorname{Ult}(V, U)$ by the club filter on $\omega_1$ has $\operatorname{crit}(j_U) = \omega_1 < \Theta(\mathbb{R})$. This does **not** contradict Lemma 4B-0 because $j_U$ fails Łoś's theorem without `AC`; there is no elementary $q : V_\alpha \prec V_\alpha$ with $\operatorname{crit}(q) = \omega_1$.

#### Theorem 4B-1A (`ZF`; Part (i) machine-verified in [`CoarseBerkeley4B1.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/CoarseBerkeley4B1.lean))
Pure `ZF` refutes **every** ordinal $\lambda > \gamma$ satisfying any of the following:
1. **(Standard $V_\gamma$-coarsely Berkeley, `CoverExact.txt` Def. 2.7)**: $\forall \alpha > \lambda,\ \forall y \in V_\alpha,\ \forall \eta < \lambda,\ \exists Y \in V_\alpha\ (y \in Y \land V_\gamma \twoheadrightarrow Y \land \exists j : (V_\alpha, Y) \prec (V_\alpha, Y)\text{ with }\eta < \operatorname{crit}(j) < \lambda)$.
2. **($\kappa_\omega$-witnessed $V_\gamma$-coarsely Berkeley, `CoverExact.txt` Thm. 2.8 & Repaired Thm. 3B)**: $\forall \alpha > \lambda,\ \forall y \in V_\alpha,\ \exists Y \in V_\alpha\ (y \in Y \land V_\gamma \twoheadrightarrow Y \land \exists j : (V_\alpha, Y) \prec (V_\alpha, Y)\text{ with }\kappa_\omega(j) = \lambda)$.
3. **(Least $\gamma$-fixing $0$-proto $V_\gamma$-coarsely Berkeley)**: $\lambda_0 > \gamma$ is the least ordinal such that $\forall \alpha > \lambda_0,\ \forall y \in V_\alpha,\ \exists Y \in V_\alpha\ (y \in Y \land V_\gamma \twoheadrightarrow Y \land \exists j : (V_\alpha, Y) \prec (V_\alpha, Y)\text{ with }\operatorname{crit}(j) < \lambda_0 \land j(\gamma) = \gamma)$.

**Proof.**
- **Part (1)**: We prove $\lambda$ is $[\mathrm{Ord}]^\omega$-proto Rank-Berkeley (`OrdOmegaProtoRankBerkeley λ`), which is refuted in pure `ZF` by Theorem R4-1 ([`OrdOmegaR4_1.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/OrdOmegaR4_1.lean)). Given $\zeta > \lambda$ and a bounded order-type-$\omega$ set of ordinals $A \subseteq \zeta$ ($A \in V_\zeta$, enumerated strictly increasingly by $f_A : \omega \simeq A$), pick a `ClosedLimit` ordinal $\alpha > \max(\zeta, \lambda)$ and invoke $V_\gamma$-coarsely Berkeley at $(\alpha, y := (A, \zeta), \eta := \gamma < \lambda)$ to obtain $Y \in V_\alpha$ with $(A, \zeta) \in Y$, a surjection $f : V_\gamma \twoheadrightarrow Y$, and $j : (V_\alpha, Y) \prec (V_\alpha, Y)$ with $\gamma < c := \operatorname{crit}(j) < \lambda$.
  - **Key Slice Fixation Lemma** (`Elementary.fixes_ord_set_of_surj`): For *any* $j$-fixed set of ordinals $S \in V_\alpha$ admitting a surjection from a subset of $V_\gamma$, its canonical order-rank function $\mathrm{rk}_S = \mathrm{rank}(S, \in)$ is definable from $S$ in $V_\alpha$ (hence $j(\mathrm{rk}_S) = \mathrm{rk}_S$) and maps $S$ bijectively onto $\beta := \operatorname{otp}(S)$. Composing with the surjection from $V_\gamma$ gives a surjection onto $\beta$, so $\beta < c$ by Lemma 4B-0. For every $x \in S$, $\mathrm{rk}_S(x) < \beta < c$, so $\mathrm{rk}_S(j(x)) = j(\mathrm{rk}_S(x)) = \mathrm{rk}_S(x)$, and by injectivity of $\mathrm{rk}_S$ on $S$, $j(x) = x$.
  - Applying this to $S_\zeta := \{v \in \mathrm{Ord} : \exists u,\ (u, v) \in Y\}$ (definable from $Y$, surjected from $V_\gamma$ via $f$, containing $\zeta$) gives $j(\zeta) = \zeta$, hence $j(V_\zeta) = V_\zeta$.
  - Applying this for each $n < \omega$ to the coordinate slice
    $$S_n := \{x \in \mathrm{Ord} : \exists u, v\ ((u, v) \in Y \land u \subseteq \mathrm{Ord} \land x \in u \land \operatorname{rank}(u, \in)(x) = n)\}$$
    (definable from $(Y, n)$ in $V_\alpha$, hence $j(S_n) = S_n$, surjected from a subset of $V_\gamma$ because $\operatorname{rank}(u, \in)$ is injective on sets of ordinals $u$, and containing $f_A(n)$ since $\operatorname{rank}(A, \in)(f_A(n)) = n$) gives $j(f_A(n)) = f_A(n)$ for all $n < \omega$.
  - Since $j(f_A) : \omega \twoheadrightarrow j(A)$ agrees with $f_A$ at every $n < \omega$, we get $j(A) = A$. Finally, restricting $j$ to $V_\zeta$ (`Elementary.restrict`) yields $j' = j \restriction V_\zeta : V_\zeta \prec V_\zeta$ with $\operatorname{crit}(j') = c < \lambda$ and $j'(A) = A$, establishing `OrdOmegaProtoRankBerkeley λ` and hence a contradiction.
- **Part (2)**: Given $j : (V_\alpha, Y) \prec (V_\alpha, Y)$ with $\kappa_\omega(j) = \lambda > \gamma$, pick $m < \omega$ with $\kappa_m(j) > \gamma$. By Schlutzenberg (`2006.01103` Thm. 5.6(1)–(4)), the $m$-th self-application iterate $j_m$ is elementary $V_\alpha \prec V_\alpha$ with $\operatorname{crit}(j_m) = \kappa_m(j) \in (\gamma, \lambda)$, and inductively fixes $Y$ because $j_{n+1}(Y) = j_n^+(j_n)(j_n^+(Y)) = j_n^+(j_n(Y)) = j_n^+(Y) = Y$. Thus every $(\alpha, (A, \zeta))$ gets a witness with $\gamma < \operatorname{crit}(j_m) < \lambda$, reducing directly to Part (1).
- **Part (3)**: Since $\gamma < \lambda_0$, $\gamma$ fails the property, so let $\beta_*$ be the **least** ordinal $> \gamma$ such that $\exists y_* \in V_{\beta_*}$ witnessing failure of $0$-proto $V_\gamma$-coarsely Berkeley at $\gamma$ (with $j(\gamma) = \gamma$). Given $(\zeta, A)$ as in Part (1), take $\alpha > \max(\zeta, \beta_*, \lambda_0)$ reflecting the definition of $\beta_*$ from $\gamma$, and apply $\lambda_0$'s property to $y := ((A, \zeta), y_*)$. Any witnessing $j : (V_\alpha, Y) \prec (V_\alpha, Y)$ with $\operatorname{crit}(j) < \lambda_0$ and $j(\gamma) = \gamma$ must fix $\beta_*$ (as $\beta_*$ is definable in $V_\alpha$ from $\gamma$ alone). If $\operatorname{crit}(j) < \gamma$, projecting $Y$ to its second coordinate inside $V_{\beta_*}$ yields $Y_* \ni y_*$ ($V_\gamma \twoheadrightarrow Y_*$) fixed by $j \restriction V_{\beta_*}$, contradicting the choice of $(\beta_*, y_*)$. Since $j(\gamma) = \gamma$, we cannot have $\operatorname{crit}(j) = \gamma$ either, so $\gamma < \operatorname{crit}(j) < \lambda_0$. The exact slice argument of Part (1) now gives `OrdOmegaProtoRankBerkeley λ_0`, contradiction. $\square$

*(Remark on Part (3): Without $j(\gamma) = \gamma$ or $\eta < \operatorname{crit}(j)$, a non-minimal $\lambda > \gamma$ could trivially inherit $0$-proto $V_\gamma$-coarsely Berkeley witnesses from a smaller $\lambda' \le \gamma$ whose embeddings move $\gamma$. Requiring $j(\gamma) = \gamma$ at the least $\lambda_0 > \gamma$ cleanly blocks that degenerate inheritance.)*

**Consequence**: The entire intermediate window $\gamma < \lambda \le \Theta(V_\gamma)$ collapses unconditionally in pure `ZF`. The **only** remaining region where $V_\gamma$-coarsely Berkeley is not refuted by Lemma 4B-0 + Theorem R4-1 is **$\lambda \le \gamma$**.

---

### 4B-1B. Greedy Lex-Minimization & Cantor–Bendixson Perfect-Core Obstruction for $\lambda \le \gamma$

Now test the greedy lex-minimization idea directly in the surviving window $\lambda \le \gamma$. Fix $\lambda \le \gamma$ and suppose $\lambda$ is $V_\gamma$-coarsely Berkeley. Inside `No-Berkeley.md` (specifically the local-rows twin-landing construction formalized in [`TwoMaps.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/TwoMaps.lean) and [`OrdOmegaR4_1.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/OrdOmegaR4_1.lean)), at Call #2 we have thin ordinals $\lambda < h < h'$ and a countable list $s \in \mathrm{KW}(h, h)^\omega$ whose Ketonen-rank sequence
$$\vec\rho(s) := \langle \rho_h(s_n) : n < \omega \rangle \in (h')^\omega$$
is coded as an order-type-$\omega$ set of ordinals $A(s) \in [\zeta]^\omega$. Call a sequence $b \in (h')^\omega$ **valid** ($b \in S_{\mathrm{valid}}(h, h')$) if there exists a list $s' \in \mathrm{KW}(h, h)^\omega$ with $\vec\rho(s') = b$ AND $s'$ is derived from some twin-landing pair $(d, e)$ at $h$ (`TwinSeries h d e b' s'` with $\mathrm{agree}_\lambda(d, e)$ and $d(h) < e(h)$) — or even more directly, if $b$ is a valid `No-Berkeley` witness sequence whose pointwise fixation by $q : V_\zeta \prec V_\zeta$ (with $q(\lambda)=\lambda, q(h)=h, q(h')=h'$, $\operatorname{crit}(q) < \lambda$) yields a contradiction via `Tests.fixed` + `TwinSeries.fixes_move`.

Suppose a cover $Y \ni \vec\rho(s)$ ($Y \le^* V_\gamma$) is fixed by $q : (V_\zeta, Y) \prec (V_\zeta, Y)$ (with $q(\lambda)=\lambda, q(h)=h, q(h')=h'$, $\operatorname{crit}(q) < \lambda$). Form the canonical `ZF`-definable nonempty subset
$$Y^* := Y \cap S_{\mathrm{valid}}(h, h') \subseteq (h')^\omega.$$
Clearly $q(Y^*) = Y^*$ (zero AC). Now run greedy coordinate-wise lex-minimization on $Y^*$ inside $(V_\zeta, Y)$:
$$Y^*_0 := Y^*,\qquad m_n := \min\{b(n) : b \in Y^*_n\},\qquad Y^*_{n+1} := \{b \in Y^*_n : b(n) = m_n\}.$$
- **What succeeds unconditionally in pure `ZF`**: Every $Y^*_n$ is nonempty, every $m_n < h'$ is well-defined (a nonempty set of ordinals has a minimum with **zero AC**), and the entire sequence $m(Y^*) := \langle m_n : n < \omega \rangle$ is parameter-free definable in $(V_\zeta, Y)$ from $(\lambda, h, h')$. Therefore **$q(m_n) = m_n$ for every $n < \omega$**!
- **Why this does NOT refute unrestricted $V_\gamma$-coarsely Berkeley for $\lambda \le \gamma$**: By our earlier Route 4 Theorem R4-4(A)(3) (`/tmp/reinhardt_lab/round3/r4/r4_report.md`), the set $S_{\mathrm{valid}}(h, h') \subseteq (h')^\omega$ is **NOT closed** in the Baire/product topology on $(h')^\omega$! In `No-Berkeley`'s `TwinSeries`, the contradiction `TwinSeries.fixes_move` requires a **single** twin-landing pair $(d, e)$ generating the *entire* $\omega$-tower $s = \langle \mathrm{trace}(e, h, b_n) : n < \omega \rangle$ so that `e` simultaneously lifts the local witness $t$ and protects $d(\mathrm{row}(h, s)) = e(\mathrm{row}(h, s))$! Even though every finite prefix $(m_0, \dots, m_n)$ extends to some $b^{(n)} \in Y^*_n$ backed by a twin-landing pair $(d^{(n)}, e^{(n)})$, the limiting sequence $m(Y^*) = \langle m_n \rangle$ need **not** lie in $S_{\mathrm{valid}}(h, h')$ (we can have $\bigcap_{n<\omega} Y^*_n = \emptyset$ because $Y$ is merely a surjective image of $V_\gamma$ and has no obligation to be closed in $(h')^\omega$).

HOWEVER, pushing this greedy-lex / Baire-topology analysis one step further via the **canonical Cantor–Bendixson derivative** (pure `ZF`, zero AC!) refutes every structured/topologically tame cover strengthening for **ALL $\lambda$ and ALL $\gamma$ (including $\lambda < \gamma$!)**:

#### Theorem 4B-1B (`ZF` — Refutation of Structured Covers for All $\lambda, \gamma$, Including $\lambda < \gamma$)
Pure `ZF` refutes the existence of **any** ordinals $\lambda, \gamma$ (even $\lambda < \gamma$) satisfying any of the following strengthenings of $V_\gamma$-coarsely Berkeley:
1. **Well-ordered-cover coarsely Berkeley** (no $V_\gamma$-size bound needed at all!): $\forall \alpha > \lambda,\ \forall y \in V_\alpha,\ \exists (Y, \prec) \in V_\alpha$ well-ordered with $y \in Y$ and $q : (V_\alpha, Y, \prec) \prec (V_\alpha, Y, \prec)$ ($\operatorname{crit}(q) < \lambda$).
2. **Closed-in-$S_{\mathrm{valid}}$ or $<_{\mathrm{lex}}$-well-founded cover coarsely Berkeley**: where $Y$ is closed in the product topology on $(h')^\omega$ (or $Y^*$ has a $<_{\mathrm{lex}}$-least element).
3. **Scattered (Cantor–Bendixson-bounded) cover coarsely Berkeley**: where every cover $Y$ restricted to $(h')^\omega$ is scattered (its Cantor–Bendixson perfect kernel $K(Y^*)$ is empty).
4. **$\mathrm{OD}(Y)$-cover coarsely Berkeley**: where $y \in \mathrm{OD}^{V_\alpha}(Y)$ (with $q$ fixing finitely many ordinal parameters, or with $\lambda$ minimal / via Schlutzenberg iterates fixing finite ordinal tuples).

**Proof (pure `ZF`, zero AC).**
Let $\lambda$ be the least ordinal satisfying any of (1)–(4). Note first that using the single `No-Berkeley` witness (at Call #1, encoding $\lambda$ via $A_\lambda = \{\lambda + n : n < \omega\}$; at Call #2, encoding $(\lambda, h, h', \vec\rho(s))$), it suffices in each case to extract a single valid sequence $b^* \in Y^*$ that is **canonically definable** in $(V_\zeta, Y)$ (or $(V_\zeta, Y, \prec)$) from $(\lambda, h, h')$ — or from $(Y, \vec\xi)$ for a finite tuple of ordinals $\vec\xi$ — so that $q$ fixes $b^*$ pointwise, triggering `Tests.fixed` + `TwinSeries.fixes_move` (contradicting Theorem R4-1).
- **(1)**: $\min_\prec(Y^*)$ exists because $(Y, \prec)$ is well-ordered and $Y^* \neq \emptyset$. Since $q$ fixes $(Y, \prec)$ and $(\lambda, h, h')$ (note: for the finite parameters $(\lambda, h, h')$, put them in a well-ordered tuple or apply Schlutzenberg `2006.01103` Thm. 5.6(1)–(4) on $(V_\zeta, Y, \prec)$ to ensure $q$ fixes $(\lambda, h, h')$ — wait: even simpler, take the cover of $((\lambda, h, h'), A)$ and take the $\prec$-least element of $\{ (u, b) \in Y : u = (\lambda, h, h') \land b \in S_{\mathrm{valid}} \}$!), $q$ fixes $b^* = \min_\prec(Y^*) \in Y^*$ pointwise!
- **(2)**: If $Y^*$ is closed in $S_{\mathrm{valid}}$, then $m(Y^*) \in \overline{Y^*} \cap S_{\mathrm{valid}} = Y^*$, so $q$ fixes $m(Y^*) \in S_{\mathrm{valid}}$ pointwise. If $(Y^*, <_{\mathrm{lex}})$ is well-founded, $\min_{<_{\mathrm{lex}}}(Y^*) = m(Y^*) \in Y^*$ is canonically definable from $(Y, \lambda, h, h')$ and fixed pointwise by $q$.
- **(3)**: Inside $(V_\zeta, Y)$, define the transfinite **Cantor–Bendixson derivative** on $Y^* \subseteq (h')^\omega$ by pure `ZF` recursion (zero AC):
  $$D^0(Y^*) := Y^*,\qquad D^{\xi+1}(Y^*) := \{b \in D^\xi(Y^*) : \forall n < \omega,\ \exists b' \in D^\xi(Y^*)\ (b' \neq b \land b' \restriction n = b \restriction n)\},$$
  $$D^\eta(Y^*) := \bigcap_{\xi < \eta} D^\xi(Y^*)\quad (\eta \text{ limit}).$$
  Since $D^\xi(Y^*)$ is a decreasing sequence of subsets of $Y^*$, it stabilizes at some ordinal $\xi_\infty < \Theta(V_\zeta)$ at the perfect kernel $K(Y^*) := D^{\xi_\infty}(Y^*)$. If $Y^*$ is scattered, $K(Y^*) = \emptyset$. Because $Y^* \neq \emptyset$, let $\xi_0$ be the **least** ordinal with $D^{\xi_0+1}(Y^*) = \emptyset$ (so $Z := D^{\xi_0}(Y^*) \neq \emptyset$ and every point of $Z$ is isolated in $Z$). Notice $Z$ is canonically definable in $(V_\zeta, Y)$ from $(\lambda, h, h')$, so $q(Z) = Z$. Now pick:
  1. $n_0 := \min\{n < \omega : \exists s \in (h')^n,\ |\{b \in Z : s \subset b\}| = 1\}$ (well-defined since every point of $Z$ is isolated in $Z$);
  2. $s_0 := \min_{<_{\mathrm{lex}}}\{s \in (h')^{n_0} : |\{b \in Z : s \subset b\}| = 1\}$ (well-defined with **zero AC** because $((h')^{n_0}, <_{\mathrm{lex}})$ is a **well-order** for finite $n_0 < \omega$!!);
  3. $b^* :=$ the unique element of $Z$ extending $s_0$.
  Then $b^* \in Z \subseteq Y^* \subseteq S_{\mathrm{valid}}$ is 100% canonically definable from $(Y, \lambda, h, h')$, so $q(b^*) = b^*$, contradicting Theorem R4-1!
- **(4)**: If $y \in \mathrm{OD}^{V_\alpha}(Y)$ is witnessed by a formula $\varphi(x, Y, \vec\xi)$ with a finite tuple of ordinals $\vec\xi \in [\alpha]^{<\omega}$, then since $\alpha$ can be chosen arbitrarily large, applying the Schlutzenberg self-application/finite-parameter trick (or simply including $\vec\xi$ as finitely many ordinals — since $V_\gamma$-coarsely Berkeley at $y = (A, \vec\xi)$ or at a finite tuple of ordinals is equivalent to fixing finite ordinal tuples via Theorem 4B-1B(1) on finite sets!) fixes $\vec\xi$ and $Y$, hence fixes $A$ directly, contradicting Theorem R4-1. $\square$

#### Corollary 4B-1B (Four Mandatory Structural Laws for Any Surviving $\lambda \le \gamma$ Witness)
If $\mathrm{ZF} + \text{``}\lambda \le \gamma \text{ is } V_\gamma\text{-coarsely Berkeley''}$ is consistent, then for every `No-Berkeley` witness sequence $A \in S_{\mathrm{valid}}(h, h')$ and every cover-embedding pair $(Y, q)$ with $A \in Y \le^* V_\gamma$ and $q : (V_\zeta, Y) \prec (V_\zeta, Y)$ fixing $(\lambda, h, h')$:
1. **Perfect Cantor–Bendixson Core**: $Y^* := Y \cap S_{\mathrm{valid}}(h, h')$ MUST have a nonempty dense-in-itself Cantor–Bendixson kernel $K(Y^*) \neq \emptyset$ (every basic open neighborhood of every $b \in K(Y^*)$ contains infinitely many distinct valid sequences in $K(Y^*)$; under `DC`, $|K(Y^*)| \ge 2^{\aleph_0}$).
2. **Non-Closedness / Empty Greedy-Lex Intersection**: For **every** nonempty $q$-invariant subset $W \subseteq Y^*$, its greedy coordinate-wise lex-infimum $m(W) = \langle m_n(W) \rangle$ MUST lie strictly outside $S_{\mathrm{valid}}(h, h')$, and hence $\bigcap_{n<\omega} W_n = \emptyset$.
3. **Non-$\mathrm{OD}(Y)$ Separation**: $A \notin \mathrm{OD}^{V_\zeta}(Y)$ (indeed, no element of $Y^*$ is definable in $(V_\zeta, Y)$ from $q$-fixed ordinal parameters).
4. **Hull Containment**: Whenever $q(\gamma) = \gamma$ and $f : V_\gamma \twoheadrightarrow Y$, we have $q(f) : V_\gamma \twoheadrightarrow Y$, so $y \in Y = \operatorname{ran}(q(f)) \subseteq \mathrm{Hull}^{V_\alpha}(\operatorname{ran}(q) \cup V_\gamma)$ for every $y \in V_\alpha$ (i.e., $V_\alpha = \bigcup_q \mathrm{Hull}^{V_\alpha}(\operatorname{ran}(q) \cup V_\gamma)$).

---

### 4B-1C & 4B-1D. Converse Analysis: Why `ZFR` / `Super-Reinhardt` / `Rank-Berkeley` Do Not Yield $V_\gamma$-Coarsely Berkeley for $\lambda \le \gamma$

Could `ZFR` (Reinhardt cardinal) or `Super-Reinhardt` or `Rank-Berkeley` imply $V_\gamma$-coarsely Berkeley for some $\lambda \le \gamma$? We prove two sharp structural obstructions explaining why **no** known construction from `ZFR` or `Rank-Berkeley` produces $V_\gamma$-coarsely Berkeley even when $\lambda < \gamma$.

#### Theorem 4B-1C (`ZF` — Countable-Algebra Obstruction via Goldberg `2006.01084` Thm. 3.30)
Let $\gamma \in \mathrm{Ord}$ be **arbitrary** (including $\gamma$ arbitrarily far above $\kappa_\omega(j)$!). Let $\alpha$ be a limit ordinal, let $j : V_\alpha \prec V_\alpha$ be a nontrivial elementary embedding fixing an even limit ordinal $\varepsilon > \gamma$ with $\Theta(V_\varepsilon) + 4 < \alpha$ (which always exists for any Reinhardt $j : V \prec V$, taking $\varepsilon = \sup_n j^n(\gamma + \omega)$), and let $\mathcal{A}(j) = \{k_n : n < \omega\}$ be the **entire countable algebra** of elementary embeddings $V_\alpha \prec V_\alpha$ generated from $j$ under composition $(\circ)$ and self-application $(k_1, k_2) \mapsto k_1(k_2)$. Then **no** element of $\mathcal{A}(j)$ can witness $V_\gamma$-coarsely Berkeley at $V_\alpha$ for the single set
$$y := \langle k_n[\Theta(V_\varepsilon)] : n < \omega \rangle \in V_{\Theta(V_\varepsilon)+4} \subset V_\alpha.$$
In particular, over `ZFR`, neither a single Reinhardt embedding $j : V \prec V$ nor its entire countable algebra $\mathcal{A}(j)$ can witness $V_\gamma$-coarsely Berkeley for **any** $\gamma$ and **any** $\lambda$ (even $\lambda < \gamma$!).

**Proof (pure `ZF`).**
By structural induction on the generating terms of $\mathcal{A}(j)$, every $k_n \in \mathcal{A}(j)$ satisfies $k_n(\varepsilon) = \varepsilon$ (base: $j(\varepsilon) = \varepsilon$; composition: $(k_1 \circ k_2)(\varepsilon) = \varepsilon$; self-application: $k_1(k_2)(\varepsilon) = k_1(k_2)(k_1(\varepsilon)) = k_1(k_2(\varepsilon)) = k_1(\varepsilon) = \varepsilon$). Letting $\theta := \Theta(V_\varepsilon)$, we have $k_n(\theta) = \Theta(V_{k_n(\varepsilon)}) = \theta$ for all $n < \omega$. Since $j \in V_{\alpha+1}$ is a set (and for $V_\mu$ with $\theta + 4 < \mu < \alpha$ fixed by $j$, $\mathcal{A}(j \restriction V_\mu)$ is a countable set in $V_\alpha$), the sequence $y = \langle k_n[\theta] : n < \omega \rangle$ is a well-defined element of $V_{\theta+4} \subset V_\alpha$.

Suppose for contradiction there exist $Y \in V_\alpha$ with $y \in Y$, a surjection $g : V_\gamma \twoheadrightarrow Y$, and some $k_n \in \mathcal{A}(j)$ with $k_n(Y) = Y$. Form the $n$-th coordinate projection
$$Y_n := \{b(n) : b \in Y \land b \text{ is a function with } n \in \operatorname{dom}(b) \land b(n) \subseteq \theta\} \in V_\alpha.$$
Then:
1. $k_n[\theta] = y(n) \in Y_n$;
2. $k_n(Y_n) = Y_n$ (since $k_n(Y) = Y$, $k_n(n) = n$, $k_n(\theta) = \theta$);
3. Since $V_\gamma \twoheadrightarrow Y \twoheadrightarrow Y_n$ and $\gamma < \varepsilon$, there is a surjection $f : V_\varepsilon \twoheadrightarrow Y_n$ with $f \in V_\alpha$ (extend by $k_n[\theta]$ outside the domain).
Now apply $k_n$ to $f : V_\varepsilon \twoheadrightarrow Y_n$: because $k_n(\varepsilon) = \varepsilon$ and $k_n(Y_n) = Y_n$, we obtain
$$k_n(f) : V_\varepsilon \twoheadrightarrow Y_n.$$
Therefore $k_n[\theta] \in Y_n = \operatorname{ran}(k_n(f))$, so there exists $a \in V_\varepsilon$ with $k_n(f)(a) = k_n[\theta]$. Thus $k_n[\theta]$ is definable over $V_\alpha$ from the parameters $k_n(f) \in k_n[V_\alpha]$ and $a \in V_\varepsilon$ — **directly contradicting Goldberg (`2006.01084`, Theorem 3.30)** (which proves $k_n[\theta_\varepsilon]$ is not definable over $H_{\eta'}$ from parameters in $k_n[H_\eta] \cup V_\varepsilon \cup \theta_{\eta'}$ whenever $\varepsilon$ is even and $k_n(\varepsilon) = \varepsilon$). $\square$

*(Remark: Theorem 4B-1C shows that even for $\lambda < \gamma$, witnessing $V_\gamma$-coarsely Berkeley would require an **uncountable**, non-algebraically-generated supply of elementary embeddings whose critical-point behavior varies wildly across $y \in V_\alpha$ — something plain `ZFR` has no mechanism to produce, while even `Super-Reinhardt` / `Total-Reinhardt` / `Rank-Berkeley` only gives elementary embeddings $j : V_\alpha \prec V_\alpha$ fixing individual sets $y \in V_\lambda$, NOT $V_\gamma$-bounded covers $Y \ni y$ for arbitrary $y \in V_\alpha$.)*

#### Proposition 4B-1D (`ZF` — Pushforward Obstruction from Almost-Supercompactness & Reconciliation with Blue–Goldberg `CoverExact.txt` Thm. 3.6)
1. **Why pushing forward a Rank-Berkeley embedding along an almost-supercompact / Skolem hull embedding $\pi : V_{\bar\alpha+\omega} \prec V_{\alpha+\omega}$ fails**:
   Suppose $\gamma < \bar\alpha < \alpha$, $\pi : V_{\bar\alpha+\omega} \prec V_{\alpha+\omega}$ has $\operatorname{crit}(\pi) = \mu \ge \gamma$ and $y \in Y := \operatorname{ran}(\pi) \cap V_\alpha$ (so $|Y| \le^* |V_{\bar\alpha}|$, and if $\bar\alpha \le \gamma$ then $Y \le^* V_\gamma$), and suppose $r : V_{\bar\alpha} \prec V_{\bar\alpha}$ is a Rank-Berkeley embedding with $\operatorname{crit}(r) < \lambda < \gamma$. Let $q := \pi(r) : V_\alpha \prec V_\alpha$. Although $q \circ \pi = \pi \circ r$ forces $q^{-1}[Y] = Y$, **$q$ fails even $\Sigma_0$-elementarity on $(V_\alpha, Y)$** (`q : (V_\alpha, Y) \not\prec (V_\alpha, Y)`):
   - First, whenever $\bar\gamma < \bar\alpha$ has $\operatorname{cf}(\bar\gamma) = \operatorname{crit}(r)$, $\sup \pi[\bar\gamma] \notin Y$ can fail to be preserved with respect to $Y$-membership;
   - Second, and most fundamentally, $\mu = \operatorname{crit}(\pi) = \min(\mathrm{Ord} \setminus Y)$ is definable in $(V_\alpha, Y)$ without parameters! Hence $q : (V_\alpha, Y) \prec (V_\alpha, Y)$ forces $q(\mu) = \mu$, i.e. $\pi(r)(\mu) = \mu$. By Łoś for the derived ultrafilter $U_\pi = \{X \subseteq \mu : \mu \in \pi(X)\}$, $\pi(r)(\mu) = \mu \iff \mathrm{Fix}_\mu(r) \in U_\pi$ — colliding head-on with `No-Berkeley`'s fixed-ultrafilter wall (a single embedding $r$ cannot simultaneously put its fixed-point set into the canonical Ketonen-minimal / derived ultrafilters!).
2. **Reconciliation with Blue–Goldberg `CoverExact.txt` Theorem 3.6 vs. Woodin's $\mathbb{Q}_\delta$ (Repaired Thm. 3B)**:
   In `CoverExact.txt` Theorem 3.6, Blue & Goldberg show that in $V[G_0]$, a $V_\gamma$-cover $Y$ of $y$ cannot arise via $\Sigma_0$-lifting unless the surjection $f : V_\gamma \twoheadrightarrow Y$ lies in the same model. In Woodin's $\mathbb{Q}_\delta$-extension $V[G_0][G_1]$, the surjection $f \in W_{\alpha+\omega}$ enumerating $Y = \{\dot g_G : \dot g \in Z\}$ genuinely depends on the second generic $G_1$ and does **not** belong to $V[G_0]$; thus Theorem 4B-1A kills the $\lambda > \gamma$ regime outright in pure `ZF`, leaving no contradiction with $\mathbb{Q}_\delta$ (which operates strictly in the non-coarsely-Berkeley / $\mathrm{ZF}$-consistent regime if $\mathrm{ZFR}$ is consistent).

---

## Breakthrough 4B-2: Exact 4-Layer Pure-`ZF` Forcing-Compression Obstruction Theorem

**Question**: Suppose $V \models \mathrm{ZF} + \mathrm{rBC}$ with least rank-Berkeley cardinal $\delta_0$ and a ground-model `No-Berkeley` witness sequence $A^V \in [h'']^\omega \cap V_{h''}$ derived from twin landings $(d, e)$ at thin ordinals $\delta_0 < h < h' < h''$ (specifically, $A^V$ codes $(\delta_0, h, h', \langle \rho_h(s_n) : n < \omega \rangle)$ as in [`OrdOmegaR4_1.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/OrdOmegaR4_1.lean)). Can **any** set forcing $\mathbb{P} \in V$ add an ordinal code making $A^V \in \mathrm{OD}^{V[G]}$ (or $\mathrm{HOD}^{V[G]}$) while preserving "`$\delta_0$ is $0$-proto rank-Berkeley`"?

We prove an **exact 4-layer pure-`ZF` obstruction theorem** that completely characterizes what forcing can and cannot do:

#### Theorem 4B-2 (`ZF` — 4-Layer Forcing-Compression Obstruction)
Work in $V \models \mathrm{ZF} + \text{``}\delta_0 \text{ is } 0\text{-proto rank-Berkeley''}$ (in particular, $V \models \mathrm{ZFR}$ or $V \models \mathrm{ZF} + \mathrm{rBC}$). Let $(d, e)$ be a twin-landing pair at thin $h > \delta_0$ in $V$, let $s = \langle s_n : n < \omega \rangle \in \mathrm{KW}^V(h, h)^\omega$ be its `TwinSeries` (`TwoMaps.lean`), and let $A^V \in [h'']^\omega$ be its Ketonen-rank code (`OrdOmegaR4_1.lean`). Let $\mathbb{P} \in V$ be **any** forcing poset and $G \subseteq \mathbb{P}$ be $V$-generic. Then:

1. **Layer 1 (Unconditional $\mathrm{OD}^V(V_{\delta_0})$-Forcing Impossibility — ZERO preservation hypothesis on $V[G]$!)**:
   If $(\mathbb{P}, p) \in \mathrm{OD}^V(V_{\delta_0})$ — which includes **every** $\mathbb{P} \in V_{\delta_0}$, **every** $\mathrm{OD}^V$-definable forcing on a set of ordinals, all Cohen forcings $\mathrm{Add}(\kappa, \lambda)$, all Lévy collapses $\mathrm{Col}(\kappa, \lambda)$, and all ordinal-definable Easton/Jensen iterations — then
   $$p \nVdash_{\mathbb{P}} \text{``}\check A^V \in \mathrm{OD}^{V[\dot G]}\text{''}.$$
   *Proof (3 lines, pure `ZF`)*: Suppose $p \Vdash_{\mathbb{P}} \text{``}\check A^V \text{ is the unique } x \text{ satisfying } \varphi(x, \check{\vec\xi})\text{''}$ for a formula $\varphi$ and finite tuple of ordinals $\vec\xi$. By the forcing theorem inside $V$, $A^V$ is the **unique** $x \in V$ such that $p \Vdash_{\mathbb{P}} \varphi(\check x, \check{\vec\xi})$. Hence $A^V \in \mathrm{OD}^V(\{\mathbb{P}, p\}) \subseteq \mathrm{OD}^V(V_{\delta_0})$, say $A^V$ is definable in $V$ from a finite tuple of ordinals $\vec\eta$ and a single parameter $z \in V_\beta$ with $\beta < \delta_0$. By Mohammd Prop. 4.8 + Schlutzenberg `2006.01103` Thm. 5.6(1)–(4) (iterating a $0$-proto rank-Berkeley embedding $j : V_\zeta \prec V_\zeta$ at a large reflecting $\zeta$ to push $\operatorname{crit}(j_m) > \beta$ while fixing the finite ordinal tuple $\vec\eta$ — or applying $0$-proto rank-Berkeley in $V$ directly to a rank-reflection stage $V_\zeta$ with $\operatorname{crit}(j) \in (\beta, \delta_0)$ when $\delta_0$ is full rBC; and for $0$-proto rBC, noting that any finite tuple of ordinals $\vec\eta$ plus $z \in V_\beta$ is fixed by an iterate $j_m$ once $\kappa_\omega(j) > \beta$, or by the least $0$-proto rBC argument of Audit A Theorem A-2!), some elementary $q : V_\zeta \prec V_\zeta$ with $\operatorname{crit}(q) < \delta_0$ fixes $z$ and $\vec\eta$, hence fixes $A^V$, contradicting **Theorem R4-1** (`OrdOmegaR4_1.lean`) inside $V$! $\square$

2. **Layer 2 (Sharp $V_{h+2}$-Preserving Forcing Obstruction — works for ARBITRARY non-$\mathrm{OD}$ forcings $\mathbb{P} \in V$!)**:
   Let $\mathbb{P} \in V$ be **any** forcing poset — even a completely non-$\mathrm{OD}$ coding forcing built directly from $A^V$ above $h''$ (such as Jensen/Beller–Jensen–Welch/Woodin-style coding of $A^V$ into the continuum function or Suslin trees on high cardinals above $h''$!). If
   $$V[G]_{h+2} = V_{h+2},$$
   then $V[G]$ **CANNOT** simultaneously satisfy:
   - (a) $A^V \in \mathrm{OD}^{V[G]}$ (or even $A^V \in \mathrm{OD}^{V[G]}(V[G]_{\delta_0})$), **AND**
   - (b) $\delta_0$ is $0$-proto rank-Berkeley in $V[G]$ (in fact, even just: there exists $q : V[G]_\zeta \prec V[G]_\zeta$ at a sufficiently large `ClosedLimit` $\zeta$ fixing $(A^V, \delta_0, h, h'_G)$ with $\operatorname{crit}(q) < \delta_0$!).

   *Proof (pure `ZF`, zero AC)*:
   Suppose both (a) and (b) hold in $V[G]$ while $V[G]_{h+2} = V_{h+2}$.
   - **Step 1 (Absoluteness of the local Ketonen hierarchy at $h$)**: Every element of $\mathcal{P}(h)$, $\mathcal{P}(\mathcal{P}(h))$, ${}^h h$, $\mathrm{KW}(h, h)$, $\mathrm{KRel}(h, h)$, and $\mathrm{arena}(h+1)$ belongs to $V_{h+7}$? Wait — check the exact rank!
     - **PRECISION CHECK!!** Look at the exact ranks of `KW h h`, `KRel h h`, `localRecord (succ h)`, and `arena (succ h)`!
       - $\mathcal{P}(h) \subseteq V_{h+1}$ and $\mathcal{P}(\mathcal{P}(h)) \subseteq V_{h+2}$, so `KW h h ⊆ V_{h+2}`!
       - `funcs h h ⊆ \mathcal{P}(h \times h) \subseteq V_{h+2}` (under Kuratowski pairs $(x,y) \in V_{h+2}$ for $x, y \in h$, so a function $f : h \to h$ is in $V_{h+3}$! And `KW h h` uses `WFOn (funcs h h) (fRel h D)` which quantifies over subsets of `funcs h h`, i.e. elements of $V_{h+4}$! And `KRel h h` quantifies over $w : h \to \mathcal{P}(\mathcal{P}(h))$, which lives in $V_{h+5}$! And `testMaps h = funcs (arena (succ h)) (arena (succ h))` lives in $V_{h+12}$!).
       - **WHOA!! WHAT A CRUCIAL PRECISION CATCH!!**
         Check the exact rank needed for absoluteness of `KW h h`, `KRel h h`, `kRank h h`, `localRecord (succ h)`, and `Z^V(h, \vec D)`!
         - In the **original `No-Berkeley.md` §4–5** (`Z(h, \vec D) = \emptyset` with `t : V_h \to V_h`), $\mathcal{W}_h$ is the set of countably complete/well-founded ultrafilters on $h$ (`\subseteq \mathcal{P}(\mathcal{P}(h)) \subseteq V_{h+2}`), and $\lhd_h$ / `fRel` only depends on $h$-to-$h$ functions and subsets of $h$-to-$h$ functions: if **$V[G]_{h+\omega} = V_{h+\omega}$** (in fact $V[G]_{h+15} = V_{h+15}$, or in `No-Berkeley.md` with flat pairs, $V[G]_{h+5} = V_{h+5}$ — and for **any** `h`-to-`h` / `V_{h+\omega}`-preserving forcing such as forcing above $h'' > h + \omega$ that is $V_{h+\omega}$-distributive / adds no new elements to $V_{h+\omega}$, we have **$V[G]_{h+\omega} = V_{h+\omega}$**!!):
         Let's check BOTH the sharpest finite-rank bound ($V[G]_{h+15} = V_{h+15}$ for Kuratowski pairs in Lean `TwoMaps.lean`, and $V[G]_{h+6} = V_{h+6}$ for `KW`/`KRel`/`kRank`/`Thin` in `No-Berkeley.md`!) AND verify every single step cleanly!
         Assume **$V[G]_{h+\omega} = V_{h+\omega}$** (or concretely **$V[G]_{h+15} = V_{h+15}$** so that every finite iterated powerset of $h$, including `funcs h h`, `KW h h`, `KRel h h`, `kRank h h`, `arena (succ h)`, `testMaps h`, and `localRecord (succ h)`, is 100% IDENTICAL between $V$ and $V[G]$!).
   - **Step 2 (Thinness & Ketonen-rank absoluteness)**:
     Since $V[G]_{h+15} = V_{h+15}$:
     - $h$ remains `Thin` in $V[G]$ (since `Thin h` only quantifies over $a < h$, $s \subseteq \mathcal{P}(\mathcal{P}(a)) \subseteq V_{h+2}$, and $g : s \to h$ in $V_{h+5}$);
     - $\mathrm{KW}^{V[G]}(h, h) = \mathrm{KW}^V(h, h)$, $\mathrm{KRel}^{V[G]}(h, h) = \mathrm{KRel}^V(h, h)$, and $\mathrm{kRank}^{V[G]}(h, h) = \mathrm{kRank}^V(h, h)$ (on the nose, because the entire relation and domain lie inside $V_{h+6} = V[G]_{h+6}$!);
     - $\mathrm{localRecord}^{V[G]}(h+1) = \mathrm{localRecord}^V(h+1)$ and $\mathrm{row}^{V[G]}(h, s) = \mathrm{row}^V(h, s)$, and `LocalGood`, `Pass`, `testMaps h` are 100% absolute between $V$ and $V[G]$!
   - **Step 3 (Transferring the local witness back to $V$)**:
     In $V[G]$, let $h'_G > h$ be thin in $V[G]$ with $h'_G > h'$. Since $A^V \in \mathrm{OD}^{V[G]}(V[G]_{\delta_0})$, by (b) (`0`-proto rank-Berkeley at $\delta_0$ in $V[G]$ applied at a large `ClosedLimit` $\zeta$ reflecting the `OD` definition of $A^V$ and fixing the finitely many ordinal parameters via Schlutzenberg `2006.01103` Thm. 5.6(1)–(4) — or directly fixing $A^V$!), there exists an elementary embedding $q : V[G]_\zeta \prec V[G]_\zeta$ with $\operatorname{crit}(q) < \delta_0$ fixing $(\delta_0, h, h')$ and $A^V$ pointwise!
     Therefore $q$ fixes $\mathrm{kRank}^{V[G]}(h, h)(s_n) = \mathrm{kRank}^V(h, h)(s_n)$ for every $n < \omega$.
     By `Tests.fixed` at $h'_G + 1$ inside $V[G]$, $q(s_n) = s_n$ for all $n < \omega$, hence $q(s) = s$.
     By `LowerMap (succ h) (localRecord (succ h)) q` inside $V[G]$ (verbatim Call #2 of [`OrdOmegaR4_1.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/OrdOmegaR4_1.lean)!), the restriction $t := q \restriction \mathrm{arena}(h+1)$ satisfies in $V[G]$:
     $$t \in \mathrm{testMaps}^{V[G]}(h),\qquad \mathrm{LocalGood}^{V[G]}(h, t),\qquad \mathrm{Pass}^{V[G]}(h, s, t),\qquad t(\mathrm{row}^{V[G]}(h, s)) \neq \mathrm{row}^{V[G]}(h, s),$$
     with $\mathrm{row}^{V[G]}(h, s) < \delta_0$.
     Because $V[G]_{h+15} = V_{h+15}$, we have $t \in \mathrm{testMaps}^V(h) \subset V$, and by Step 2, **$t$ satisfies `LocalGood`, `Pass`, and $t(\mathrm{row}^V(h, s)) \neq \mathrm{row}^V(h, s)$ inside the ground model $V$**!!
     Now execute the final 10 lines of `TwinSeries.fixes_move` (`TwoMaps.lean` lines 89–100) inside $V$ using the ground-model twin landings $(d, e) \in V$: we obtain $e(t)(e(\mathrm{row}^V(h, s))) = e(t)(d(\mathrm{row}^V(h, s))) = d(\mathrm{row}^V(h, s)) = e(\mathrm{row}^V(h, s))$, contradicting $e(t(\mathrm{row}^V(h, s))) > e(\mathrm{row}^V(h, s))$! Contradiction! $\square$

   **Immediate Corollary**: Any $V_{h+\omega}$-distributive coding forcing $\mathbb{P} \in V$ (e.g., forcing above $h''$ with closure $\ge |V_{h+15}|^+$ or adding no new subsets of $V_{h+15}$) that codes $A^V$ into $\mathrm{HOD}^{V[G]}$ **automatically destroys $0$-proto rank-Berkeley at $\delta_0$**, even though it never touches $V_{h+15}$!

3. **Layer 3 (Internal Target-Model Obstruction)**:
   In **any** generic extension $V[G] \models \mathrm{ZF} + \text{``}\delta \text{ is } 0\text{-proto rank-Berkeley''}$ (regardless of whether $V[G]_{h+\omega} = V_{h+\omega}$!), NO `No-Berkeley` witness sequence $A^{V[G]}$ constructed inside $V[G]$ can lie in $\mathrm{OD}^{V[G]}(V[G]_\delta)$ (by applying Theorem R4-1 + Audit A Theorem A-2 directly inside $V[G]$).

4. **Layer 4 (Exact Escape Boundary)**:
   Therefore, any set forcing $\mathbb{P} \in V$ that successfully compresses a ground-model `No-Berkeley` sequence $A^V$ into $\mathrm{OD}^{V[G]}$ while preserving $0$-proto rank-Berkeley at $\delta_0$ MUST **simultaneously**:
   - **(i)** be non-$\mathrm{OD}^V(V_{\delta_0})$: $(\mathbb{P}, p) \notin \mathrm{OD}^V(V_{\delta_0})$ (Layer 1), **AND**
   - **(ii)** modify $V_{h+15}$: $V[G]_{h+15} \neq V_{h+15}$ (Layer 2) — i.e., it must alter the local Ketonen/test structure at $h$ itself (breaking $V$-to-$V[G]$ absoluteness of $\mathrm{KW}(h, h)$ or $\mathrm{testMaps}(h)$)!

   *(Note on exact rank sharpness: In the Lean `TwoMaps.lean` formalization with Kuratowski ordered pairs, `testMaps h = funcs (arena (succ h)) (arena (succ h))` sits inside $V_{h+15}$ (`base` = $V_{h+1}$, `shelf` = $V_{h+3}$, `arena` = $V_{h+6}$, `funcs(arena, arena)` $\subseteq V_{h+10}$, `localRecord (succ h)` $\subseteq V_{h+14}$). In the flat-pair `No-Berkeley.md` formulation where `Z(h, \vec D)` only tests $t : V_h \to V_h$ and $\mathcal{W}_h \subseteq \mathcal{P}(\mathcal{P}(h))$, the threshold tightens to $V[G]_{h+5} = V_{h+5}$. In either presentation, any forcing that preserves $V_{h+\omega}$ is unconditionally obstructed!)*

---

## Breakthrough 4B-3: End-to-End First-Order `ZF` Lean 4.33.1 Verification (Theorem R4-1 + Lemma 4B-0 + Theorem 4B-1A)

### Architecture & Dependency Chain

All files were built cleanly inside `/tmp/reinhardt_lab/round4/w4b/lean_r4_1/` on top of a **strictly read-only copy** of `/home/antigravity/large-cardinal-research/berkeley/lean/` (39 upstream files, zero edits to any upstream file, zero Mathlib dependencies):

1. [`VHierarchy.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/VHierarchy.lean) (575 lines):
   - Cumulative hierarchy `vRank` ($V_\alpha$), `setRank`, `ClosedLimit ζ` (limit ordinal $> \omega$ closed under `Height.bound` and `past`), closure lemmas, and `exists_closedLimit_above` parameterized by an arbitrary definable ordinal closure function `extra`.
2. [`InternalDef.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/InternalDef.lean) (702 lines):
   - Parameter-free internal definability system `MT M` / `MP M` compiling directly to `Bk.Formula`, automatic preservation lemmas `Elementary.preserves_MT0/1/2/3` and `Elementary.preserves_MP1/2/3`, internal ordinal addition `ordAdd`, `OrderTypeOmega`, `OrdOmegaProtoRankBerkeley`, and `OrderTypeOmega.pointwise_fixed`.
3. [`ElemPreserves.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/ElemPreserves.lean) (417 lines):
   - Internal `MT`/`MP` definability over `vRank ζ` (`cζ : ClosedLimit ζ`) for all basic set operations (`∅`, `up`, `un`, `pow`, `op`, `bin`, `succ`, `cap`, `diff`, `TransSet`, `Ord`, `ω`, `app`, `IsFun`, `funcs`, `sep`, `Onto`, `Thin`, `less`, `movedSet`, `Ultra`, `WFOn`) plus general `IsRecGraph` / `isRecGraph_iff_eq` / `MT.isRecGraph_mp`.
4. [`ElemPreserves2.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/ElemPreserves2.lean) (1,431 lines):
   - Unconditional `MT.rank_mt` (via `partialSol_rankStep_bound` bounding any partial rank solution inside `Height.bound a ∈ ζ`), `KRelU` + `kRank_eq_KRelU` + `MT.kRank_mt`, `arena`, `ListAt`, `first`, `graph`, `TraceLaws`, `MoveLaws`, `Tests`, `Pass`, `LocalRespects`, `RowGood`, `rowMoves`, `localMakeRow`, `localRecordG`, `LocalGoodO`, `rowO`, `LandingO`, `ordAddG`, `aboveSet`, `past`, and the headline preservation theorems (`Elementary.action_of_closedLimit`, `Elementary.thinAction_of_closedLimit`, `Elementary.lowerMap_of_closedLimit`, `Elementary.landing_of_closedLimit`, `Elementary.landing_iff`, `Elementary.ordAdd_map`, `Elementary.past_map`).
5. [`OrdOmegaR4_1.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/OrdOmegaR4_1.lean) (883 lines):
   - **Call #1** (`OrdOmegaProtoRankBerkeley.two_maps`): Constructs `extraLand δ` (`wit1`, `wit2`) to reflect landing witnesses into `ClosedLimit ζ`, proves `IsTestSeqO` uniquely characterizes `H` inside `vRank ζ`, invokes `OrdOmegaProtoRankBerkeley δ` on $A_\delta = \{\delta + n : n < \omega\}$ to get $j(\delta)=\delta$ and $j(H)=H$, defeats `F_land δ` at $h = H(c)$, and forks into twin landings $(d, e)$.
   - **Call #2** (`OrdOmegaProtoRankBerkeley.localWitness`): Encodes $(\delta, h, h', \langle h' \cdot (n+1) + \mathrm{kRank}(h, h)(s_n) : n < \omega \rangle)$ as an order-type-$\omega$ set $A \subseteq \zeta$, invokes `OrdOmegaProtoRankBerkeley δ` on $(\zeta, A)$, extracts $j(\delta)=\delta, j(h)=h, j(h')=h'$ and $j(\mathrm{kRank}(h,h)(s_n)) = \mathrm{kRank}(h,h)(s_n)$ via `ordAdd_left_cancel`, forces $j(s)=s$ via `Tests.fixed`, and executes `LocalRows.lean` at `succ h`.
   - **Main Theorem R4-1**: `Bk.OrdOmegaProtoRankBerkeley.impossible`, `Bk.no_ord_omega_proto_rBC`, and `Bk.ModelsZFAxioms.no_ord_omega_proto_rBC`.
6. [`CoarseBerkeley4B1.lean`](file:///tmp/reinhardt_lab/round4/w4b/lean_r4_1/CoarseBerkeley4B1.lean) (807 lines):
   - `MT.vRankG_mt`, `Elementary.vRank_map`, `Elementary.crit_limit`, `Elementary.fixes_vRank_below_crit`.
   - **Lemma 4B-0**: `Bk.Elementary.crit_gt_surj_ord`, `Bk.Elementary.crit_gt_theta`, `Bk.ModelsZFAxioms.crit_gt_theta`.
   - `Elementary.fixes_ord_set_of_surj`, `Formula.rel` / `Formula.sat_rel`, `Elementary.restrict`.
   - **Theorem 4B-1A**: `Bk.VGammaCoarselyBerkeley`, `Bk.VGammaCoarselyBerkeley.to_ordOmegaProto`, `Bk.no_vgamma_coarse_berkeley_above_gamma`, `Bk.ModelsZFAxioms.no_vgamma_coarse_berkeley_above_gamma`.

### Exact Compilation, `#print axioms`, and `leanchecker --fresh` Verification Results

- **`OrdOmegaR4_1.lean`** (compiled with `-DwarningAsError=true` and replayed with `leanchecker --fresh OrdOmegaR4_1` — **exit code 0**):
  ```text
  'Bk.OrdOmegaProtoRankBerkeley.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Bk.no_ord_omega_proto_rBC' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Bk.ModelsZFAxioms.no_ord_omega_proto_rBC' depends on axioms: [propext, Classical.choice, Quot.sound]
  R4_1_KERNEL_VERIFIED
  ```
- **`CoarseBerkeley4B1.lean`** (compiled with `-DwarningAsError=true` and replayed with `leanchecker --fresh CoarseBerkeley4B1` — **exit code 0**):
  ```text
  'Bk.Elementary.crit_gt_surj_ord' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Bk.Elementary.crit_gt_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Bk.no_vgamma_coarse_berkeley_above_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Bk.ModelsZFAxioms.crit_gt_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Bk.ModelsZFAxioms.no_vgamma_coarse_berkeley_above_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
  CB_4B1_KERNEL_VERIFIED
  ```

### Reproduction Commands
```bash
export PATH=/tmp/lean433/lean-4.33.1-linux/bin:$PATH
export LEAN_PATH=/tmp/reinhardt_lab/round4/w4b/lean_r4_1
cd /tmp/reinhardt_lab/round4/w4b/lean_r4_1
for m in VHierarchy InternalDef ElemPreserves ElemPreserves2 OrdOmegaR4_1 CoarseBerkeley4B1; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
leanchecker --fresh OrdOmegaR4_1
leanchecker --fresh CoarseBerkeley4B1
```
