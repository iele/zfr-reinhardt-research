# Wave 9-B Ruthless Adversarial Audit Report

**Audited Artifacts**:
- [`/tmp/reinhardt_lab/wave9/team9b/report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md)
- [`/tmp/reinhardt_lab/wave9/team9b/Wave9BCores.lean`](file:///tmp/reinhardt_lab/wave9/team9b/Wave9BCores.lean)

**Auditor**: Wave 9 Ruthless Adversarial Auditor for Team 9-B  
**Independent Lean 4.33.1 Verification**: Fresh copy compiled in `/tmp/audit_9b_lean` with `-DwarningAsError=true`, kernel-verified with `leanchecker --fresh Wave9BCores`, and `#print axioms` audited across **all 56 `theorem` declarations** (34 main theorems + 22 helper lemmas).

---

## Executive Verdict Summary

**Headline Mathematical Verdict**: Team 9-B's flagship **Theorem 3.1** (Pure-`ZF` $\Pi_3$-constructibility reflection kill of $\Sigma_3$-$V_{\lambda+3}$ and $V_{\lambda+3} \prec V_{\lambda+3}$ in every $W = L(V_{\lambda+2}^W)[P_0]$) and **Corollary 3.2** (Universal non-constructibility of $V_{\lambda+3}$ for even/limit $\lambda$) **SURVIVE THE BLOWTORCH** — including the two prime suspects (zero-`AC` Łoś for $\mathrm{Ult}(W, U^*)$ via $R \subseteq E \times E$ and $u^* \in E$, and `DC`-free well-foundedness via Core 4 + $\Sigma_1$-reflection)!

**HOWEVER**, our ruthless line-by-line audit caught **one genuine statement-level flaw** (missing internal quantifier $k^+ \in W$ in Theorem 3.1, refuted externally by $I_0$), **two theorem/definition gaps** (missing even/limit $\lambda$ hypothesis in Theorem 2.1; false implication from minimal sharp-closure to $\mathrm{cf}(\Theta)=\omega$ in the definition of $E_0(\lambda)$), **two genuinely unfaithful/defective Lean formalizations** (Core 1C begs the question via a vacuous `evalJ_part`; Core 3C assumes an overly strong `hM_comp`), **one notable Lean omission** (Step 5's $R \subseteq E \times E$ Łoś proof for $\mathrm{Ult}(W, U^*)$ is NOT formalized in Core 6), and **five verified literature/citation errors** caught directly against the primary texts.

| Target | Mathematical Verdict | Lean Formalization Verdict | Key Finding / Required Repair |
|---|---|---|---|
| **Theorem 3.1 Statement** | **REPAIR NEEDED** (easy 1-clause fix) | — | Missing **$k^+ \in W$** (i.e., $W \models \neg(\Sigma_3\text{-}V_{\lambda+3})$). External reading is literally FALSE: under $I_0(\lambda)$, $W = L(V_{\lambda+1}) = L(E)[\emptyset]$ has external $j \restriction V_{\lambda+3}^W : V_{\lambda+3}^W \prec V_{\lambda+3}^W$. |
| **Thm 3.1 Step 1** ($H_{\lambda+3}^W \to V_{\lambda+3}^W$) | **SOLID** | *(prose only)* | Valid under both predicate $L(E)[P_0]$ and set $L(E, P_0)$ conventions; $P_0$ is the unique $\in$-maximal element of $\mathrm{tc}(\{P_0\})$. |
| **Thm 3.1 Step 2** (Core 4 $E$-Skolem Hull) | **SOLID** *(minor note)* | **GENUINE SUBSTANTIAL** (Crown Jewel) | Parallel quantification over all $(\varphi, \vec{c}, e) \in \omega \times H_n^{<\omega} \times E$ with `O.minOf` eliminates `AC`/`DC` cleanly. Note: `strata(e, α)` with $\alpha < \beta$ assumes $\beta$ closed under Gödel pairing on $\omega \times \beta^{<\omega}$. |
| **Thm 3.1 Step 3** (Core 5 $\Sigma_2$/$\Pi_3$ Complexity) | **SOLID** *(minor note)* | **GENUINE SUBSTANTIAL** | All clauses strictly $\Delta_0$ (with $\mathrm{Func}(\iota)$ included) except $\mathrm{WF}(E, R_\in)$ which is strictly $\Pi_1$; inclusion guards `hP_guard`, `hX_guard` verified essential and airtight. |
| **Thm 3.1 Step 4** (Core 8 Fixpoints, $\mathrm{crit}<\lambda$, Limit of $V_{\lambda+2}$-Crits) | **SOLID** *(2 fill-ins)* | **GENUINE SUBSTANTIAL** (8A–C) / **FAITHFUL CORE** (8D) | Works for all infinite $\lambda$ (rank function on $\mathrm{tc}(\{x\})$ lies in $E$). Core 8D's $\Sigma_1$-complexity of `IsV2Crit` requires quantifying over the flat-coded Tarski satisfaction predicate $S = \mathrm{Sat}_E \in V_{\lambda+3}^W$ (omitted in prose, valid once added). |
| **Thm 3.1 Step 5** (Cores 6 & 7: $U^*$, $g_y$, Łoś, `DC`-free WF) | **SOLID** *(2 fill-ins)* | **GENUINE SUBSTANTIAL** (6B, 6D, 7A) / **FAITHFUL CORE** (6A, 6C, 7B) — **Łoś OMITTED!** | **NO HIDDEN $\mathrm{AC}_E$!** $k^+(g_y)(s^*) = y$ holds for all infinite $\lambda$; Łoś via $R \subseteq E \times E \in V_{\lambda+3}^W \leadsto u^* \in E \leadsto g_{u^*}$ + least ordinal is **100% pure-`ZF` valid**; `DC`-free WF via Scott's trick + $\mathrm{rank}$ + Core 4 + $\Sigma_1$-reflection is **100% valid**. **Gap**: Step 5's Łoś proof is NOT formalized in Core 6. |
| **Thm 3.1 Steps 6–7** (Core 9: Suzuki + $\Pi_3$ Kill) | **SOLID** *(1-word fix)* | **GENUINE SUBSTANTIAL** (9A) / **THIN WRAPPERS** (9B, 9C) | Must include **$\in$-cofinal** in $\mathrm{Bad}(q)$ to invoke Gaifman's Fact 2.3 (`2006.01103` line 409). Core 9B (2 lines) & 9C (3 lines) are top-level assembly wrappers. |
| **Corollary 3.2** (Core 10: Universal Non-Constructibility) | **SOLID** *(minor note)* | **FAITHFUL CORE** (10A) / **THIN WRAPPER** (10B) | Goldberg–Schlutzenberg *JEMS* 2024 Lemma 4.7(3) genuinely works for $\Sigma_0$-elementary $\ell : V_{\lambda+3} \to V_{\lambda+3}$ (hence $\Sigma_3$-$V_{\lambda+3}$) for all even $\lambda$; $L(V_{\lambda+3}^W)$ and any $M \supseteq V_{\lambda+3}^W$ inherit $k^+ \in M$. |
| **Theorem 2.1** (Core 1: $V_{\lambda+1}$-Ultrapower Factorization) | **CAVEAT / REPAIR NEEDED** | **FAITHFUL CORE** (1A) / **THIN WRAPPER** (1B) / **BROKEN & UNFAITHFUL** (1C) | **Missing hypothesis**: requires $\lambda$ limit (or even with $(j \restriction V_\lambda)^+ = j \restriction V_{\lambda+1}$), otherwise neither $j(g_A)(s_j) = A$ nor $j \restriction V_{\lambda+1} \in L(E)$ (weak amenability) holds! Lean Core 1C begs the question via vacuous `evalJ_part` and fails to put the witness in the hull $H$. |
| **Theorem 2.2** (Core 2: Properness Necessity Wall) | **SOLID** | **GENUINE SUBSTANTIAL** (`orbitCode_decode`) / **FAITHFUL CORE** (2B, 2C) | Completely airtight. Honest catch that Schlutzenberg's Thm. 4.2 does not lift to $L(E_0(\lambda))[k]$ is accurate. |
| **Theorem 2.3** (Core 3: $\mathrm{DC}_\lambda$ Transfer & $\mathrm{cof}(\Theta) \le \lambda$ Barrier) | **SOLID** *(def. error in prose on $E_0(\lambda)$)* | **GENUINE SUBSTANTIAL** (3A, 3B, 3D) / **UNFAITHFUL INTERFACE** (3C) | Core 3A (`WellFounded.fix`) and Core 3D (`cof_theta_le_lambda_refutes_ac_gamma`) are rock-solid. **Lean flaw in Core 3C**: `hM_comp` assumes arbitrary $V$-sequences $c : \lambda \to \alpha$ stay in $M^\dagger$ (false for $\alpha \ge \Theta_E$). **Prose flaw (`report.md` L76)**: minimal sharp-closure forces $V = \mathrm{HOD}_{V_{\lambda+1}}$, which forces $\Theta$ **regular**, NOT $\mathrm{cf}(\Theta)=\omega$! |
| **Literature & Citations** | **REPAIR NEEDED** (5 errors) | — | Misquoted Schlutzenberg Thm. 8.2 (`ZFC+I_0` vs `ZF+I_0`), garbled Dimonte's "weakly proper", conflated Dimonte *BUMI* 2018 / RIMS 2018 / *APAL* 2012, omitted $\in$-cofinal in Gaifman Fact 2.3, overstated Problem 8(b) framing. |

---

## 1. Blowtorch Audit of Main Kill Theorem 3.1 (`pi3_constructibility_reflection_kills_L_E_P`)

### 1.1 CRITICAL STATEMENT-LEVEL BUG: Missing Internal Hypothesis `$k^+ \in W$` (`REPAIR NEEDED`)

In [`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L137-L139), Theorem 3.1 is stated as:
> *Let $\lambda$ be any infinite ordinal, let $W \models \mathrm{ZF}$ be a transitive model (or $W = V$) with $E := V_{\lambda+2}^W$, and suppose $W = L(E)[P_0]$ for some parameter $P_0 \in H_{\lambda+3}^W$. Then there is **NO** nontrivial $\Sigma_3$-elementary embedding $k^+ : V_{\lambda+3}^W \prec_{\Sigma_3} V_{\lambda+3}^W$.*

**Counterexample to the literal external wording**: Assume $\mathrm{ZFC} + I_0(\lambda)$ witnessed by $j : L(V_{\lambda+1}) \prec L(V_{\lambda+1})$ with $\mathrm{crit}(j) < \lambda$. Set $W := L(V_{\lambda+1})$, $E := V_{\lambda+2}^W = E^0_0$, and $P_0 := \emptyset \in H_{\lambda+3}^W$. Then $W \models \mathrm{ZF}$ is a transitive model with $W = L(E)[\emptyset]$, yet $k^+ := j \restriction V_{\lambda+3}^W$ **is** a nontrivial fully elementary (hence $\Sigma_3$-elementary) embedding $V_{\lambda+3}^W \prec V_{\lambda+3}^W$ living in $V \setminus W$!

**Where the proof breaks externally**: Step 5 ([`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L201-L202)) asserts $s^* = \mathrm{code}(k^+ \restriction V_{\lambda+1}^W) \in E = V_{\lambda+2}^W$ and $U^* := \{A \in V_{\lambda+3}^W : s^* \in k^+(A)\} \in W$. Neither holds if $k^+ \notin W$ (in fact, for $I_0$, $U^* \notin L(V_{\lambda+1})$).

**Exact Repair**: State explicitly: *"Then $W$ contains **NO** nontrivial $k^+ \in W$ with $k^+ : V_{\lambda+3}^W \prec_{\Sigma_3} V_{\lambda+3}^W$ (i.e., $W \models \neg(\Sigma_3\text{-}V_{\lambda+3})$)."* Notice that Corollary 3.2 is **NOT** affected by this bug: in Corollary 3.2, $k^+ \in W$ and odd-rank definability (Lemma 4.7(3)) forces $k^+ = \mathrm{canonExt}(k) \in M$ whenever $V_{\lambda+3}^W \subseteq M := L(V_{\lambda+2}^W)[Q_0]$.

---

### 1.2 Step 1: Parameter Reduction $P_0 \in H_{\lambda+3}^W \leadsto Q_0 \in V_{\lambda+3}^W$ (`SOLID`)

- **Definition check**: Team 9-B explicitly defines $H_{\lambda+3}^W := \{x \in W : \exists \text{ surjection } \sigma : E \twoheadrightarrow \mathrm{tc}(\{x\}) \text{ in } W\}$ ([`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L144)). (Good practice, since $\lambda+3$ is not a cardinal; in standard notation this is $H(V_{\lambda+2}^+)^W$.)
- **Flat pairing for all infinite $\lambda$**: Verified! For every infinite ordinal $\lambda$, $\omega \subseteq V_\lambda^W$, so the shift $s : V_\lambda^W \xrightarrow{\sim} V_\lambda^W \setminus \{0\}$ ($n \mapsto n+1$ on $\omega$, identity elsewhere) gives a $\Delta_0$-definable bijection $2 \times V_{\lambda+1}^W \leftrightarrow V_{\lambda+1}^W$ ($a \mapsto s[a]$ vs $s[a] \cup \{0\}$), hence a $\Delta_0$-definable flat pairing on $E = V_{\lambda+2}^W = \mathcal{P}^W(V_{\lambda+1}^W)$ in parameters $(V_\lambda^W, V_{\lambda+1}^W)$. Similarly, for limit $\alpha \ge \omega$, Kuratowski pairs give $\omega \times V_\alpha \hookrightarrow V_\alpha \implies 2 \times V_\alpha \leftrightarrow V_\alpha$, and induction using $s$ extends flat pairing to $V_{\lambda+1}^W$ for every infinite $\lambda$ (limit or successor).
- **Recovery of $P_0$**: Pulling back $(\in, =)$ along $\sigma : E \twoheadrightarrow \mathrm{tc}(\{P_0\})$ and coding into $Q_0 \in \mathcal{P}^W(E) = V_{\lambda+3}^W$ allows Mostowski collapse in pure `ZF` to recover $\mathrm{tc}(\{P_0\})$, and $P_0$ is the **unique $\in$-maximal element** of $\mathrm{tc}(\{P_0\})$ (since every $z \in \mathrm{tc}(P_0)$ lies in some element of $\mathrm{tc}(\{P_0\})$, whereas $P_0$ belongs to none by Foundation). Thus $P_0 \in L(E)[Q_0]$ and $Q_0 \in W = L(E)[P_0]$, giving $W = L(E)[P_0] = L(E)[Q_0] = L(E \cup \{E, Q_0\})$ under **both** predicate-$L(E)[P_0]$ and transitive-closure-$L(E, P_0)$ conventions. Zero `AC`/`DC`.

---

### 1.3 Step 2: Pure-`ZF` $E$-Skolem Hull & Condensation — Core 4 (`SOLID`, minor expositional notes)

- **Zero-choice check**: **PASSED WITH FLYING COLORS.** Unlike a naive argument that would pick a single $e' \in E$ attaining the global minimal ordinal witness (which requires $\mathrm{AC}$ on $E$), Team 9-B's Core 4 ([`Wave9BCores.lean`](file:///tmp/reinhardt_lab/wave9/team9b/Wave9BCores.lean#L580-L890)) quantifies **in parallel over ALL triples $(\varphi, \vec{c}, e) \in \omega \times H_n^{<\omega} \times E$** simultaneously, adding `strata e α_min` (using `O.minOf` on the well-ordered stratum for that specific $e$) whenever a witness exists in `strata e`.
- **Tarski–Vaught & Surjection**: If $L_\beta \models \exists y\,\varphi(\vec{a}, y)$ with $\vec{a} \in H_N$, existential elimination inside the proof picks any $(e, \alpha)$ with $\mathrm{strata}(e, \alpha) = y$ (zero choice), and stage $N+1$ contains the code `mkTag true (pair φ (pair cs e))` whose value satisfies $\varphi(\vec{a}, w)$. Flat coding packages `(n, x)` into a single partial surjection `evalInf : (z : E) → domInf z → H`, which in `ZF` (which has classical LEM) extends to a total surjection $\sigma : E \twoheadrightarrow H$ sending $z \notin \mathrm{domInf}$ to $\emptyset \in E \subseteq H$.
- **Condensation via finite fragment $T_0$**: Valid! A single finite conjunction $T_0$ of Basic Set Theory (`BST`) + finitely many instances of Separation/Replacement ensuring absoluteness of the Gödel/Jensen $L_\xi(A)$ recursion + $\forall x\,\exists \alpha\,(x \in L_\alpha(c_E \cup \{c_E, c_P\}))$ ensures every transitive $(M, \in, E, P) \models T_0$ satisfies $M = L_{\mathrm{Ord}^M}(E \cup \{E, P\})$ (Devlin, *Constructibility*, Ch. II; Kunen). Moreover, $E \cup \{E, P, X\}$ is genuinely transitive (since $P, X \in V_{\lambda+3}^W = \mathcal{P}^W(E)$ and $E$ is transitive), so Mostowski collapse fixes $E, P, X$ pointwise.
- **Minor expositional notes**:
  1. Line 153 writes $\mathrm{OD}^{L_\beta}(e, E, P) = \{\mathrm{strata}(e, \alpha) : \alpha < \beta\}$. Strictly, $\omega \times \beta^{<\omega}$ has order type $\beta$ only if $\beta$ is closed under Gödel pairing on finite ordinal tuples (easy to arrange via Reflection, or simply index by the canonical well-order $O$ of $\omega \times \beta^{<\omega}$, as done in Lean Core 4).
  2. Line 150 mentions $\gamma > \lambda + 3$, which is actually unnecessary for Step 3: any $\gamma$ with $X \in M = L_\gamma(E \cup \{E, P\})$ already implies $X \in L(E)[P]$.

---

### 1.4 Step 3: Exact $\Sigma_2$/$\Pi_3$ Quantifier Complexity — Core 5 (`SOLID`, minor note)

Checking every single clause of $\Phi(X, P, E)$ ([`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L171-L191)):
1. **$\mathrm{Cong}(R_\in, R_=)$**: $R_=$ is an equivalence relation on $E$, $R_\in$ respects $R_=$, and $(E/R_=, R_\in/R_=)$ is extensional. Every quantifier is bounded by $E \in V_{\lambda+3}^W$: **strictly $\Delta_0$**.
   - *Minor expositional note*: Because $\iota \in V_{\lambda+3}^W$ is a subset of $E$ coding a function $E \to E$, one must explicitly include the $\Delta_0$ functionality clause $\mathrm{Func}(\iota) \equiv \forall y \in E\,\exists! u \in E\,\mathrm{pair}_E(y, u) \in \iota$ and rewrite $\iota(y) \mathrel{R_\in} c_E$ as $\forall u \in E\,(\mathrm{pair}_E(y, u) \in \iota \to u \mathrel{R_\in} c_E)$ (still strictly $\Delta_0$).
2. **$\mathrm{Rec}(R_\in, R_=, \iota, c_E, c_P, c_X, E, P, X)$**: Clauses (E1), (E2), (E3) (valid because $E$ is transitive so $z \in y \in E \implies z \in E$), (P), and (X) — **with the essential inclusion guards** $\forall u \in E\,(u \mathrel{R_\in} c_P \to u \mathrel{R_\in} c_E)$ and $\forall u \in E\,(u \mathrel{R_\in} c_X \to u \mathrel{R_\in} c_E)$ — have all quantifiers bounded by $E$: **strictly $\Delta_0$**. Core 5C constructively proves via `wfE.induction` that the collapse recovers $E, P, X$ identically.
3. **$T_0^{(E, R_\in, R_=)}(c_E, c_P)$**: Relativization of a single fixed finite sentence $T_0$ to $(E, R_\in, R_=)$ has only quantifiers bounded by $E$: **strictly $\Delta_0$**.
4. **$\mathrm{WF}(E, R_\in)$**: Quantifies $\forall S \in V_{\lambda+3}^W\,[\Delta_0(S, E, R_\in)]$. Since $V_{\lambda+3}^W = \mathcal{P}^W(E)$, $S$ ranges over all subsets of $E$ in $W$: **strictly $\Pi_1$** over $V_{\lambda+3}^W$, with zero `DC`! Core 5A–B prove pullback and quotient well-foundedness transfer cleanly.
5. **Quantifier count**: Putting $\exists (R_\in, R_=, \iota) \in V_{\lambda+3}^W\,\exists (c_E, c_P, c_X) \in E$ outside $\forall S \in V_{\lambda+3}^W$ yields an exact $\exists\forall\Delta_0$ formula (**strictly $\Sigma_2$**), and $\theta(P, E) \equiv \forall X \in V_{\lambda+3}^W\,\Phi(X, P, E)$ is **strictly $\Pi_3$**. **100% airtight.**

---

### 1.5 Step 4: Fixpoints, $\mathrm{crit}(k^+) < \lambda$, and Limit of $V_{\lambda+2}$-Crits — Core 8 (`SOLID`, 2 fill-ins)

- **$k^+(E) = E$, $k^+(V_{\lambda+1}^W) = V_{\lambda+1}^W$, $k^+(V_\lambda^W) = V_\lambda^W$, $k^+(\lambda) = \lambda$**: Verified! $E$ is uniquely $\Pi_1$-defined over $V_{\lambda+3}^W$ by $\forall x\,(x \subseteq y)$, hence fixed by $\Sigma_1$-elementarity; $V_{\lambda+1}^W, V_\lambda^W, \lambda$ are then $\Delta_0$-definable in $E$, hence fixed by $\Sigma_0$-elementarity.
- **Rank preservation for ALL infinite $\lambda$ (limit or successor)**: For any $x \in V_\lambda^W$, the rank function $f : \mathrm{tc}(\{x\}) \to \lambda$ has pairs $(y, \xi)$ of rank $\le \lambda + 1$, so $f \in E = V_{\lambda+2}^W$. Hence "$\mathrm{rank}(x) = \alpha$" is $\Delta_0$ in parameter $E$ and preserved by $k^+$ even for successor $\lambda$. Core 8A–C then force $\mathrm{crit}(k^+) < \lambda$ in pure `ZF` (which also makes Theorem 3.1 vacuously true for $\lambda = \omega$).
- **Expositional fill-in for Core 8D (`IsV2Crit` is $\Sigma_1$ over $V_{\lambda+3}^W$)**: Team 9-B asserts without proof ([`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L198)) that `∃ β, γ < β < α ∧ IsV2Crit(β)` is $\Sigma_1$ over $V_{\lambda+3}^W$. We verified this IS true, but requires a non-trivial step: first, $k = k^+ \restriction E$ is fully elementary $E \prec E$ because satisfaction in $(E, \in)$ is $\Delta_0$ in parameter $E$; second, to assert full elementarity "$j : E \prec E$" as a **single** $\Sigma_1$ formula over $V_{\lambda+3}^W$, one existentially quantifies over **both** $j \in V_{\lambda+3}^W$ **and** the flat-coded Tarski satisfaction predicate $S = \mathrm{Sat}_E \in V_{\lambda+3}^W$, noting that Tarski's inductive clauses characterizing $S$ on $(E, \in)$ are $\Delta_0$ in parameter $E$ and uniquely determine $S = \mathrm{Sat}_E$.

---

### 1.6 Step 5: Ultrapower $j_{U^*}$, Łoś Without $\mathrm{AC}_E$, and `DC`-Free Well-Foundedness — Cores 6 & 7 (`MATHEMATICALLY SOLID`, Lean Omission)

This was our **#1 blowtorch target**. Every single mathematical check PASSED:

1. **BLOWTORCH CHECK #1 ($k^+(g_y)(s^*) = y$ & Agreement on $V_{\lambda+3}^W$) — `SOLID`**:
   - Unlike Core 1 (which uses seed $j \restriction V_\lambda$ and needs $\lambda$ even/limit), Core 6 uses the higher seed $s^* := \mathrm{code}(k^+ \restriction V_{\lambda+1}^W) \in \mathcal{P}^W(V_{\lambda+1}^W) = E = V_{\lambda+2}^W$ (valid for **every** infinite $\lambda$, even or odd!).
   - For each $y \in E = \mathcal{P}^W(V_{\lambda+1}^W)$, $g_y(e) := e^{-1}[y] \in E$ (for $e \in E$ coding a total function $V_{\lambda+1}^W \to V_{\lambda+1}^W$, else $\emptyset$) has a flat-coded graph $G_y \in V_{\lambda+3}^W$ defined by a strictly $\Delta_0$ formula in parameters $(V_{\lambda+1}^W, E, y)$.
   - Applying $\Sigma_0$-elementarity of $k^+$ and evaluating at $e = s^*$ yields $x \in k^+(g_y)(s^*) \iff k^+(x) \in k^+(y) \iff x \in y$, so $k^+(g_y)(s^*) = y$ for EVERY $y \in E$.
   - The map $y \mapsto [g_y]_{U^*}$ is a bijection $E \simeq E^E / {\sim_{U^*}}$ (Core 6B) AND preserves $\in$ (since $\{e : g_{y_1}(e) \in g_{y_2}(e)\} \in U^* \iff k^+(g_{y_1})(s^*) \in k^+(g_{y_2})(s^*) \iff y_1 \in y_2$), and matches all $\in^*$-elements of $[c_E]_{U^*}$. Since $E$ is transitive, Mostowski collapse sends $[g_y]_{U^*} \mapsto y$, $j_{U^*}(E) = E$, and $j_{U^*}(X) = k^+(X)$ for ALL $X \in V_{\lambda+3}^W$ (in particular $j_{U^*}(Q_0) = k^+(Q_0)$).

2. **BLOWTORCH CHECK #2 (`DC`-Free Well-Foundedness of $\mathrm{Ult}(W, U^*)$) — `SOLID` (minor fill-in)**:
   - First, $\mathrm{Ult}(W, U^*)$ is set-like in pure `ZF` (if $[g]_{U^*} \in^* [f]_{U^*}$, modifying $g$ off $\{e : g(e) \in f(e)\}$ gives a representative in the set $\prod_{e \in E}(f(e) \cup \{\emptyset\})$).
   - *Fill-in skipped in prose*: If a nonempty set $S \subseteq \mathrm{Ult}(W, U^*)$ has no $\in^*$-minimal element, take $\widetilde{F} := \bigcup S$ (union of Scott's-trick equivalence classes — zero `AC`!) and $F := \{e \mapsto \mathrm{rank}(f(e)) : f \in \widetilde{F}\} \subseteq \gamma^E$ (Replacement — zero `AC`/`DC`!). Then $F \neq \emptyset$ satisfies $\forall f \in F\,\exists g \in F\,(\{e \in E : g(e) < f(e)\} \in U^*)$.
   - Take $L_\beta(E \cup \{E, Q_0\})$ containing $E, Q_0, U^*, F, \gamma$ AND $V_{\lambda+3}^W$ (exists by Replacement in $W$, ensuring every slice $\{e : g(e) < f(e)\}$ lies in $L_\beta$). Core 4 extracts an $E$-surjected sub-family $F_0 = F \cap H = \{f_a : a \in E\}$ still satisfying $\forall a \in E\,\exists b \in E\,(\{e : f_b(e) < f_a(e)\} \in U^*)$.
   - The strict relation $(a, e) \prec (b, e') \iff f_a(e) < f_b(e')$ coded in $V_{\lambda+3}^W$ is `ZF`-well-founded ($\Pi_1$), hence $k^+(\prec)$ is `ZF`-well-founded by $\Sigma_1$-elementarity of $k^+$.
   - Since $k^+ \in W$, the nonempty set $D' := \{(k^+(a), s^*) : a \in E\}$ lies in $V_{\lambda+3}^W$; and for each $a \in E$, picking $b \in E$ with $A_{b,a} = \{e : f_b(e) < f_a(e)\} \in U^*$, $\Sigma_0$-elementarity of $k^+$ on the $\Delta_0$ definition of $A_{b,a}$ from $\prec$ yields $(k^+(b), s^*) \mathrel{k^+(\prec)} (k^+(a), s^*)$, refuting well-foundedness of $k^+(\prec)$! **Completely airtight, zero `DC`.**

3. **BLOWTORCH CHECK #3 (Łoś's Theorem for $\mathrm{Ult}(W, U^*)$ WITHOUT $\mathrm{AC}_E$ or `DC`) — `SOLID`! (GENIUS PROOF, BUT OMITTED FROM LEAN!)**:
   - We actively tried to kill [`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L207-L209) for hidden $\mathrm{AC}_E$ — and it **100% WITHSTOOD THE ATTACK**:
     - Because $W = L(E \cup \{E, Q_0\})$ and $E$ has flat coding (`E^{<\omega} \simeq E`), there is a single class surjection $\mathrm{Strat} : E \times \mathrm{Ord} \twoheadrightarrow W$ definable in $W$ from $(E, Q_0)$ (stratifying $L_\alpha(E \cup \{E, Q_0\})$ — note: prose should write $\mathrm{Strat}(u, \xi)$ rather than $\mathrm{OD}^W(u, E, Q_0)$ to avoid any Tarski undefinability-of-truth ambiguity).
     - For a fixed formula $\varphi$ and $A = \{e \in E : W \models \exists y\,\varphi(y, \vec{f}(e))\} \in U^*$, define by Separation in $W$:
       $$R := \{\mathrm{pair}_E(e, u) \in E : \exists \xi \in \mathrm{Ord}\; W \models \varphi(\mathrm{Strat}(u, \xi), \vec{f}(e))\} \in V_{\lambda+3}^W.$$
     - Then $\mathrm{dom}(R) = A$ is a **$\Delta_0$** statement over $V_{\lambda+3}^W$ (every quantifier bounded by $E$), so $\Sigma_0$-elementarity of $k^+$ yields $s^* \in k^+(A) = \mathrm{dom}(k^+(R))$, giving a **SINGLE** $u^* \in E$ with $\mathrm{pair}_E(s^*, u^*) \in k^+(R)$ (ordinary existential instantiation — **ZERO $\mathrm{AC}_E$!**).
     - Since $k^+(g_{u^*})(s^*) = u^*$, $\Sigma_0$-elementarity on the $\Delta_0$ definition of $B := \{e \in E : \mathrm{pair}_E(e, g_{u^*}(e)) \in R\} \in V_{\lambda+3}^W$ gives $s^* \in k^+(B)$, i.e., $B \in U^*$.
     - Finally, for every $e \in B$, defining $h(e) := \mathrm{Strat}(g_{u^*}(e), \xi_{\min}(e))$ via the **least ordinal** $\xi_{\min}(e)$ (and $\emptyset$ outside $B$) yields a single set function $h : E \to W$ in $W$ by pure `ZF` Replacement!
   - **Lean Omission Caught**: This crucial Łoś proof for $\mathrm{Ult}(W, U^*)$ (Step 5 item 3) is **NOT formalized in Core 6** of `Wave9BCores.lean` (Core 1C attempts a different, defective Łoś proof for $j : L(E) \prec L(E)$). Adding a 15-line `los_existential_no_AC_E` theorem to Core 6 would completely close this formalization gap.

---

### 1.7 Steps 6 & 7: Suzuki / Gaifman + $\Pi_3$-Reflection Kill — Core 9 (`SOLID`, 1-word precision fix)

- **Collapse target**: Since $W \models V = L(E \cup \{E, Q_0\})$, Łoś gives $M^* \models V = L(E \cup \{E, k^+(Q_0)\})$. Since $M^*$ is transitive and contains $\mathrm{Ord}^W$ (as $\alpha \le j_{U^*}(\alpha)$), absoluteness of $L_\alpha$ gives $M^* = L(E)[k^+(Q_0)] \subseteq W$.
- **Suzuki application**: If $Q_0 \in M^* = L(E)[k^+(Q_0)]$, then $W = L(E)[Q_0] \subseteq M^* \subseteq W$, forcing $M^* = W$, so $j_{U^*} : W \prec W$ is a nontrivial $W$-definable (from $(E, U^*)$) elementary embedding, contradicting Suzuki (1999 *JSL*).
- **1-word precision fix in `report.md` line 218**: Team 9-B defines $\mathrm{Bad}(q)$ as "`φ(q, ·, ·)` defines a nontrivial $\Sigma_1$-elementary map $j_q : W \to W$" and invokes Gaifman's Fact 2.3 (*JEMS* 2024, [`2006.01103.txt`](file:///tmp/reinhardt_lab/wave2_hist/2006.01103.txt#L409-L410)). Fact 2.3 requires $j_q : W \to W$ to be **$\Sigma_1$-elementary AND $\in$-cofinal**! Add "$\in$-cofinal" to $\mathrm{Bad}(q)$ ($j_{U^*}$ is trivially $\in$-cofinal since $\alpha \le j_{U^*}(\alpha)$ for all $\alpha$).
- **$\Pi_3$-reflection kill**: Under $k^+ : V_{\lambda+3}^W \prec_{\Sigma_3} V_{\lambda+3}^W$, $\Pi_3$ truth of $\theta(Q_0, E) \equiv \forall X \in V_{\lambda+3}^W\,(X \in L(E)[Q_0])$ pushes forward to $\theta(k^+(Q_0), E)$, instantiating at $X = Q_0 \in V_{\lambda+3}^W$ to give $Q_0 \in L(E)[k^+(Q_0)]$, contradiction! **100% solid.**
- **$\Sigma_1 / \Sigma_2 / \Sigma_3$ boundary honesty**: Team 9-B's Section 3.2 explanation of why $\Sigma_1$- and $\Sigma_2$-$V_{\lambda+3}$ are NOT killed by Theorem 3.1 (and what pure-`ZF` consequences $\Sigma_1$-$V_{\lambda+3}$ still forces via Core 9B & Core 8D) is accurate and well-calibrated.

---

## 2. Blowtorch Audit of Corollary 3.2 (`universal_non_constructibility_of_V_lam_plus_3`, Core 10)

**Verdict**: **`SOLID`** (with one minor precision note for successor even $\lambda$).

- **Cross-check against Goldberg–Schlutzenberg (*JEMS* 2024, [`2006.01103.txt`](file:///tmp/reinhardt_lab/wave2_hist/2006.01103.txt#L936-L980))**:
  - **Lemma 4.7(3)** states: for **even** $\eta$ and $j \in \mathcal{E}_0(V_{\eta+2})$ with $j(V_{\eta+1}) = V_{\eta+1}$, if $\ell : V_{\eta+3} \to V_{\eta+3}$ is ANY **$\Sigma_0$-elementary** extension of $j$, then $\ell(V_{\eta+2}) = V_{\eta+2}$ and $\ell = \widetilde{i}_{\mu_j}$, explicitly given by $x \in \ell(X) \iff j \restriction V_\eta \in j(\{e \in \mathcal{E}(V_\eta) : f_x(e) \in X\})$ for all $x \in V_{\eta+2}$ and $X \in V_{\eta+3}$.
  - Does this work for **$\Sigma_3$-$V_{\lambda+3}$** (not just full $V_{\lambda+3} \prec V_{\lambda+3}$)? **YES!** It only requires $\Sigma_0$-elementarity on $V_{\lambda+3}$ plus $k^+(V_{\lambda+1}) = V_{\lambda+1}$ (automatic from $\Sigma_1$-$V_{\lambda+3}$).
- **Inheritance by $L(V_{\lambda+3}^W)$ and by $M = L(V_{\lambda+2}^W)[Q_0]$**:
  - Since $k = k^+ \restriction V_{\lambda+2}^W \in V_{\lambda+3}^W$ and $\mathrm{canonExt}(k)$ is definable over the set $V_{\lambda+3}^W$ from $k$, we get $k^+ \in L_1(V_{\lambda+3}^W) \subseteq L(V_{\lambda+3}^W)$, and $V_{\lambda+3}^{L(V_{\lambda+3}^W)} = V_{\lambda+3}^W$. Since first-order satisfaction in the set-structure $(V_{\lambda+3}^W, \in)$ is absolute between transitive models of `ZF`, $L(V_{\lambda+3}^W)$ genuinely inherits $\Sigma_3$-$V_{\lambda+3}$ (and full $V_{\lambda+3} \prec V_{\lambda+3}$).
  - Likewise, if $V_{\lambda+3}^W \subseteq L(V_{\lambda+2}^W)[P_0]$ for any $P_0 \in H_{\lambda+3}^W$, reducing $P_0 \leadsto Q_0 \in V_{\lambda+3}^W$ forces $L(V_{\lambda+2}^W)[Q_0] = L(V_{\lambda+2}^W)[P_0]$ (since $P_0 \in L(E)[Q_0]$ and $Q_0 \in V_{\lambda+3}^W \subseteq L(E)[P_0]$), so $M := L(E)[Q_0]$ has $V_{\lambda+3}^M = V_{\lambda+3}^W$, inherits $k^+ = \mathrm{canonExt}(k) \in M$, satisfies $M \models \Sigma_3\text{-}V_{\lambda+3}$, and contradicts Theorem 3.1!
- *Minor note*: For successor even $\lambda = \lambda_0 + 2n$ ($n \ge 1$), the canonical extension $e^+$ in $f_x(e) = (e^+)^{-1}[x]$ is the recursive ultrapower extension of *JEMS* 2024 Def. 4.8 on $\mathcal{E}_1(V_\lambda)$ (not the limit-ordinal union $\bigcup_{\alpha < \lambda} e(x \cap V_\alpha)$).

---

## 3. Blowtorch Audit of Theorems 2.1, 2.2, 2.3 (Cores 1, 2, 3)

### 3.1 Theorem 2.1 (Core 1 — Universal $V_{\lambda+1}$-Ultrapower Factorization): `CAVEAT / REPAIR NEEDED`

1. **Mathematical Missing Hypothesis**: [`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L90) states Theorem 2.1 for arbitrary $\lambda$ with $j(\lambda) = \lambda$, **omitting the hypothesis that $\lambda$ is a limit (or even) ordinal**!
   - If $\lambda$ is an **odd** ordinal, $e \in \mathcal{E}(V_\lambda)$ has NO canonical extension $e^+ : V_{\lambda+1} \to V_{\lambda+1}$, and $j \restriction V_{\lambda+1}$ is NOT determined by $s_j = j \restriction V_\lambda$ and may not lie in $L(E)$ — breaking BOTH Part 1 ($j(g_A)(s_j) = A$) and Part 2 (weak amenability: $\{a \in V_{\lambda+1} : \langle j(a), s_j \rangle \in j(Y)\} \in E$ crucially requires $j \restriction V_{\lambda+1} = (s_j)^+ \in L(E)$!).
   - **Repair**: Add "$\lambda$ is a limit ordinal (or even ordinal with $j \restriction V_{\lambda+1} = (j \restriction V_\lambda)^+$)" to Theorem 2.1, and rewrite $j(a)$ as $(s_j)^+(a)$ in Part 2. With that hypothesis, Parts 1–3 are mathematically 100% solid.
2. **Severe Lean Formalization Defect in Core 1B & Core 1C**:
   - `weak_amenability_of_mu_j` ([`Wave9BCores.lean`](file:///tmp/reinhardt_lab/wave9/team9b/Wave9BCores.lean#L201-L208)) is a 1-line rewrite (`funext a; exact propext (hCodeJ a s_j).symm`) that never mentions `ext s_j = j1` or membership in $E$.
   - `weak_amenability_and_no_choice_tv_hull` ([`Wave9BCores.lean`](file:///tmp/reinhardt_lab/wave9/team9b/Wave9BCores.lean#L217-L251)) is **unfaithful / begs the question**:
     - The parameter `evalJ_part` on lines 229–231 takes `(_h : ∀ e, D e → U)` (literally unused!) and returns `∃ w : U, φ w (evalJ f s_j)`, which is **identical** to the hypothesis `hWitness` on line 233!
     - The constructed `h` on lines 242–244 evaluates on `evalJ (gOf A hA) e` and `evalJ f e` (already on the post-$j$ side!), rather than constructing a pre-$j$ function `h₀ : Emb1 → U` and showing `φ (evalJ h₀ s_j) (evalJ f s_j)` (which is what witnesses membership in the hull $H = \{j(h_0)(s_j)\}$).
   - **Exact Lean Repair**: Define `h₀` on the pre-$j$ domain `D₀ e := ∃ α, φ (OD_decode (gOf A hA e) α) (f e)` using `O.minOf`, assume `j`-elementarity transfers `∀ e, D₀ e → φ (h₀ e) (f e)` to `D_j s_j → φ (evalJ h₀ s_j) (evalJ f s_j)`, and conclude `∃ h₀ : Emb1 → U, φ (evalJ h₀ s_j) (evalJ f s_j)`.

### 3.2 Theorem 2.2 (Core 2 — Properness Necessity Wall): `SOLID`

- **Mathematics**: 100% solid. In $L(E)[k]$, $B_A = \{\langle n, x \rangle_{\mathrm{QR}} : n < \omega, x \in k^n(A)\} \in V_{\lambda+2}^{L(E)[k]}$; if $B_A \in E \subseteq L(E)$ then $\langle k^n(A) : n < \omega \rangle \in L(E)$ by $\Delta_0$-decoding + Replacement. Hence $V_{\lambda+2}^{L(E)[k]} = E$ forces Dimonte-properness.
- **Honest gap audit**: Team 9-B's finding that Schlutzenberg's *JML* 2024/2025 Theorem 4.2 does NOT automatically lift to proper $j : L(E_0(\lambda)) \prec L(E_0(\lambda))$ (because $L(E_0(\lambda)) \not\models V = \mathrm{HOD}_{V_{\lambda+1}}$) is accurate and valuable.

### 3.3 Theorem 2.3 (Core 3 — $\mathrm{DC}_\lambda$ Transfer & $\mathrm{cof}(\Theta) \le \lambda$ Barrier): `SOLID` (with 1 Prose Definitional Error + 1 Lean Interface Defect)

- **Mathematics (Parts 1–4)**: All four mathematical theorems are **100% SOLID**:
  - Part 1 ($\mathrm{DC}_\lambda(X) \implies \mathrm{DC}_\lambda(X \times \alpha)$ in pure `ZF`) and Part 2 (surjective image) are exact.
  - Part 3 (transfer under $Z^\lambda \cap V \subseteq M^\dagger$): $V \models \mathrm{DC}_\lambda(Z) + Z^\lambda \cap V \subseteq M^\dagger \implies M^\dagger \models \mathrm{DC}_\lambda(Z)$, then apply Parts 1–2 *inside* $M^\dagger$. For single-generator $L(V_{\lambda+1}, X)[k]$, $Z = V_{\lambda+1}$ is $\lambda$-closed in $V$ automatically.
  - Part 4 (`cof_theta_le_lambda_refutes_ac_gamma`): **100% airtight!** Whenever $\gamma = \mathrm{cf}^{M^\dagger}(\Theta) \le \lambda$ (e.g., $\gamma = \omega$), $\mathrm{AC}_\gamma$ for surjections $V_{\lambda+1} \twoheadrightarrow \alpha_i$ would glue via flat pairing into a surjection $V_{\lambda+1} \twoheadrightarrow \Theta$, contradiction. And if $V_{\lambda+2}^{M^\dagger} = E_0(\lambda)$, then $\Theta^{M^\dagger} = \Theta^{L(E_0(\lambda))}$ still has cofinality $\omega$ in $M^\dagger$, killing $\mathrm{AC}_\omega$, $\mathrm{DC}$, and $\mathrm{DC}_\lambda$ in every $V_{\lambda+2}$-preserving $L(E_0(\lambda))[k]$!
- **Definitional Error Caught in [`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L76)**:
  - Team 9-B characterizes $E_0(\lambda)$ as *"a transitive $E \subseteq V_{\lambda+2}$ containing $V_{\lambda+1}$, equal to $V_{\lambda+2}^{L(E)}$, closed under sharps of every $A \in E$, and minimal with these closure properties (so $\mathrm{cf}^{L(E_0(\lambda))}(\Theta^{L(E_0(\lambda))}) = \omega$)."*
  - **This implication is FALSE!** The minimal transitive $E = V_{\lambda+2}^{L(E)} \supseteq V_{\lambda+1}$ closed under $A \mapsto A^\#$ is built inductively by $E_{\alpha+1} = V_{\lambda+2}^{L(\{A^\# : A \in E_\alpha\}, V_{\lambda+1})}$, so **every** stage (including the least fixed point $E_\delta$) satisfies $L(E_\delta) \models V = \mathrm{HOD}_{V_{\lambda+1}}$! And in **any** model of $\mathrm{ZF} + V = \mathrm{HOD}_{V_{\lambda+1}}$, **$\Theta$ is REGULAR** (for each $\alpha < \Theta$, pick the least $\beta_\alpha$ such that some $a \in V_{\lambda+1}$ defines a surjection $V_{\lambda+1} \twoheadrightarrow \alpha$ from $(\beta_\alpha, a)$, and glue across all $a \in V_{\lambda+1}$ via flat pairing to get a canonical parameter-free surjection $F_\alpha : V_{\lambda+1} \twoheadrightarrow \alpha$ — zero choice!).
  - **Why Woodin's $E_0(\lambda)$ actually has $\mathrm{cf}(\Theta) = \omega$**: Because it is the $V_{\lambda+1}$-analogue of Solovay's minimal model of $\mathrm{AD}_{\mathbb{R}}$, where $L(E_0(\lambda)) \models \neg(V = \mathrm{HOD}_{V_{\lambda+1}})$ and $\Theta = \theta_\omega = \sup_{n < \omega} \theta_n$ is the $\omega$-th limit of the Solovay sequence (requiring $\forall A \in E_0(\lambda)\,\exists B \in E_0(\lambda)\,(\Theta^{L(A, V_{\lambda+1})} < \Theta^{L(B, V_{\lambda+1})})$ with no $V_{\lambda+1}$-definable cofinal witnesses, NOT merely minimal sharp-closure).
- **Lean Interface Flaw in Core 3C (`dc_transfer_from_lambda_closed_E`, [`Wave9BCores.lean`](file:///tmp/reinhardt_lab/wave9/team9b/Wave9BCores.lean#L484-L507))**:
  - Hypothesis `hM_comp` (lines 490–491) assumes `∀ (g : Seq O E lam) (c : Seq O O2.Carrier lam), InM_E g → InM_Y (fun ξ => π (g ξ, c ξ))` for **arbitrary** $V$-sequences `c : λ → α`! That implicitly assumes $\alpha^\lambda \cap V \subseteq M^\dagger$, which is **FALSE** in general when $\alpha \ge \Theta_E$.
  - **Repair**: Only require `InM_Y (fun ξ => π (reconSeq ... g ξ))` (since `reconCoord` is defined by transfinite recursion inside $M^\dagger$ from `R, π, g ∈ M†`), or equivalently first deduce `M† ⊨ DC_λ(E)` from `hDC_V + hE_closed` and then apply `dc_product_ord_no_choice` and `dc_surjective_image` inside $M^\dagger$.

---

## 4. Literature & Citation Cross-Check Audit (5 Discrepancies Found)

Every citation was verified directly against `/tmp/reinhardt_lab/wave2_hist/`, `/tmp/reinhardt_lab/wave2_audit_a/`, and `/tmp/reinhardt_lab/wave7/`:

1. **Schlutzenberg (*JML* 2024/2025, `2006.01077v4`) Theorem 8.2 Misquoted (`REPAIR NEEDED`)**:
   - [`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L60) writes: `Thms. 2.3, 4.2, 7.2, 8.1, 8.2 (Con(ZFC+I_0) ⇔ Con(ZF + V_{λ+2} ≺ V_{λ+2})), 8.4, 8.5`.
   - **Primary text check** ([`2006.01077.txt`](file:///tmp/reinhardt_lab/wave2_hist/2006.01077.txt#L2582-L2680), [`#L2726-L2728`](file:///tmp/reinhardt_lab/wave2_hist/2006.01077.txt#L2726-L2728)):
     - **Theorem 8.2** proves equiconsistency of **`ZF + I_0`** (NOT `ZFC + I_0`!) with `ZF + Ent(V_{λ+2}) ≠ ∅`. Schlutzenberg's **Question 1** explicitly states that whether `ZF + Ent(V_{λ+2}) ≠ ∅` without $\lambda$-DC is equiconsistent with `ZFC + I_0` is **OPEN**!
     - **`ZFC + I_0`** equiconsistency is **Theorem 8.5**, which requires **`ZF + λ-DC + Ent(V_{λ+2}) ≠ ∅`**.
     - Also `8.1` is **Corollary 8.1**, not Theorem 8.1. (Same conflation appears in Section 4 row `$I_0(\lambda)$`.)
2. **Dimonte's Definition of "Weakly Proper" Garbled (`REPAIR NEEDED`)**:
   - [`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L73) writes: *"weakly proper if $j$ is the restriction of a lift of an elementary embedding of $L(E)$ (equivalently $j \restriction V_{\lambda+1}$ extends to $L(E)$)"*.
   - **Primary text check** ([`1707.02613.txt`](file:///tmp/reinhardt_lab/wave2_hist/1707.02613.txt#L939-L940) Def. 5.13; [`Dimonte_RIMS_2018.txt`](file:///tmp/reinhardt_lab/wave7/Dimonte_RIMS_2018.txt#L400-L407) p. 18): Every $j : L(E) \prec L(E)$ trivially extends $j \restriction V_{\lambda+1}$ to $L(E)$! **Weakly proper** actually means **$j = j_U$ is an ultrapower embedding** via its derived ultrafilter $U$ (equivalently, the top factor $k_U = \mathrm{id}$).
3. **Dimonte Paper Conflations (`CAVEAT`)**:
   - [`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L56) cites Dimonte's *BUMI* 2018 survey (`arXiv:1707.02613`, 66 pp.) as "(p. 28 of RIMS/BUMI survey)", conflating it with Dimonte's separate 31-slide RIMS 2018 Beamer deck ([`Dimonte_RIMS_2018.txt`](file:///tmp/reinhardt_lab/wave7/Dimonte_RIMS_2018.txt#L646-L656), slide 28/31).
   - [`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L108) mentions "$2^\lambda$ non-proper embeddings at partially non-proper ordinals" while only citing Dimonte 2011 (*AML* 50, totally non-proper ordinals); the partially non-proper $2^\lambda$ theorem is **Dimonte 2012 (*APAL* 163, 1309–1321)**.
4. **Goldberg–Schlutzenberg (*JEMS* 2024, `2006.01103`) Fact 2.3 (`CAVEAT`)**:
   - [`report.md`](file:///tmp/reinhardt_lab/wave9/team9b/report.md#L218) omits **"$\in$-cofinal"** when stating Gaifman's Fact 2.3 ([`2006.01103.txt`](file:///tmp/reinhardt_lab/wave2_hist/2006.01103.txt#L409-L410)).
   - Lemma 4.7(3) ([`2006.01103.txt`](file:///tmp/reinhardt_lab/wave2_hist/2006.01103.txt#L936-L980)), Fact 2.1, Lemma 4.1, Lemma 4.4, Theorem 1.1: **VERIFIED ACCURATE**.
5. **Goldberg `EvenOrdinals` (`arXiv:2006.01084v3`, [`EvenOrdinals.txt`](file:///tmp/reinhardt_lab/wave2_audit_a/EvenOrdinals.txt)) & Problem 8(b) ([`cheese_problems.txt`](file:///tmp/reinhardt_lab/wave7/cheese_problems.txt#L37-L39))**:
   - `EvenOrdinals.txt` (March 19, 2026 v3) Theorem 3.31, Theorem 6.2, Corollary 6.11, Theorem 6.8, Theorem 6.19, Theorem 6.20: **ALL VERIFIED ACCURATE** against v3! (Note: in the older draft `wave2_hist/2006.01084.txt`, 3.31 was a different corollary, confirming Team 9-B correctly cited v3.)
   - `cheese_problems.txt` Problem 8(b) asks under AC + Woodin's $E_0(\lambda)$ whether *any* inner model of $\mathrm{DC}_\lambda$ containing $V_{\lambda+1}$ has $V_{\lambda+3} \prec V_{\lambda+3}$; it does **not** explicitly name $M^\dagger = L(E_0(\lambda))[j \restriction E_0(\lambda)]$ (slight framing overstatement on lines 10 & 80; properly qualified in Section 4).

---

## 5. Independent Lean 4.33.1 Verification & Faithfulness Classification

### 5.1 Build, Kernel Check, and Axiom Audit

Executed from a fresh isolated copy in `/tmp/audit_9b_lean`:
1. `/tmp/lean433/lean-4.33.1-linux/bin/lean -DwarningAsError=true -o /tmp/audit_9b_lean/Wave9BCores.olean /tmp/audit_9b_lean/Wave9BCores.lean` → **Exit `0`**, zero errors, zero warnings.
2. `PATH="/tmp/lean433/lean-4.33.1-linux/bin:$PATH" LEAN_PATH=/tmp/audit_9b_lean leanchecker --fresh Wave9BCores` → **Exit `0`** (`LEANCHECKER_OK`).
3. `#print axioms` audited across **all 56 `theorem` declarations** (Team 9-B's "34 verified theorems" counts the 34 headline theorems in Section 5.2; there are 22 additional helper lemmas):
   - **`Classical.choice`**: **0 occurrences** across all 56 theorems.
   - **`sorryAx` / custom axioms**: **0 occurrences** across all 56 theorems.
   - Only `[]`, `[propext]`, `[Quot.sound]`, and `[propext, Quot.sound]` appear; every single one of Team 9-B's 34 table rows matches our independent `#print axioms` output verbatim.
   - `OrdModel.minOf` is strictly confined to well-ordered `OrdModel` carriers (never applied to `E`, `V1`, `M`, `X`, or `Param`), faithfully representing pure `ZF` definite description of the least ordinal without `AC`.

### 5.2 Ruthless Classification of All 10 Cores (34 Main Theorems)

Categories: **(A) Genuine Substantial Proof**, **(B) Faithful Abstract Core**, **(C) Thin Wrapper / Begging the Question / Unfaithful**.

| Core | Theorem(s) | Class | Brutal Justification |
|---|---|---|---|
| **Infra** | `OrdModel.wf_ind`, `OrdModel.no_counterexample`, `OrdModel.zf_wf` | **(A)** | Clean constructive well-founded induction/minimization infrastructure. |
| **Core 1** | `canonical_preimage_hits_all_E` | **(B)** | Faithful 5-line extensionality proof of $j(g_A)(s_j)=A$ from `hSeed` & `hElem`. |
| **Core 1** | `weak_amenability_of_mu_j` | **(C)** | **Thin wrapper**: 1-line `propext (hCodeJ a s_j).symm`; ignores `ext s_j = j1` and never proves membership in $E$. |
| **Core 1** | `weak_amenability_and_no_choice_tv_hull` | **(C)** | **BROKEN / BEGGING THE QUESTION**: `evalJ_part` ignores `_h` and concludes `∃ w, φ w (evalJ f s_j)`, identical to hypothesis `hWitness`, without putting `w` in the hull $H$! |
| **Core 2** | `orbitCode_decode` | **(A)** | Genuine constructive flat-pair coding/decoding of $\langle k^n(A) : n < \omega \rangle$. |
| **Core 2** | `non_proper_adds_new_V_lam_plus_2_subset`, `V_lam_plus_2_preservation_forces_proper` | **(B)** | Faithful abstract cores composing `orbitCode_decode` with $L(E)[k]$ comprehension. |
| **Core 3** | `dc_product_ord_no_choice` (+ `reconCoord`, `reconSeq_restrict`), `dc_surjective_image`, `cof_theta_le_lambda_refutes_ac_gamma` | **(A)** | **Genuine substantial proofs!** Real `WellFounded.fix` transfinite recursion + `O.wf_ind` prefix coherence (3A), full surjective transfer (3B), and completely self-contained $\mathrm{AC}_\gamma$ refutation (3D). |
| **Core 3** | `dc_transfer_from_lambda_closed_E` | **(C)** | **Unfaithful interface hypothesis**: `hM_comp` assumes arbitrary $V$-sequences `c : λ → α` stay in $M^\dagger$ (false for $\alpha \ge \Theta_E$), rather than only `reconCoord(g)`. |
| **Core 4** | `canonical_wellorder_skolem_closure_surjection` (+ 11 helpers) | **(A)** | **Crown jewel of the file!** Full $\omega$-stage zero-choice $E$-Skolem hull with parallel `E`-quantification, `O.minOf`, stage lifting, `list_in_some_stage`, partial surjection `E ⇀ H`, and full Tarski–Vaught closure. |
| **Core 5** | `pullback_congruence_wf`, `quotient_wf_from_Rmem_wf`, `quotient_wellFounded_from_Rmem`, `coded_congruence_collapse_recovers_P` | **(A)** | **Genuine substantial proofs!** Constructive `Quot.lift` + `Acc` induction for quotient WF, and `wfE.induction` proving exact Mostowski recovery of $E, P, X$ genuinely using `hP_guard` and `hX_guard`. |
| **Core 6** | `psi_bijection_E_Ult`, `ultrapower_wf_from_sigma1_reflection_no_DC` | **(A)** | Genuine substantial proofs: explicit two-sided quotient bijection `E ≃ E^E/~_{U^*}` via `Quot.lift`/`Quot.sound`, and `DC`-free well-foundedness contradiction via `family_ord_rel_zfwf` + `D'`. |
| **Core 6** | `kFun_g_at_seed`, `ultrapower_agrees_with_k_plus_on_V_lam_plus_3` | **(B)** | Faithful abstract cores (3-line extensionality & 2-line rewrite). *(Note: Step 5's Łoś existential step via $R \subseteq E \times E$ is **omitted** from Core 6!)* |
| **Core 7** | `order_preserving_nondecreasing` | **(A)** | Genuine constructive `O.wf_ind` proof of $\alpha \le f(\alpha)$. |
| **Core 7** | `theta3_fixed_by_j_U_star` | **(B)** | Faithful 3-line antisymmetry pinch. |
| **Core 8** | `rank_extensionality_upward`, `critical_point_below_limit_lambda`, `extract_critical_point` | **(A)** | Genuine substantial proofs: `O.wf_ind` rank induction inside $V_\lambda$, 3-step upward extensionality, and constructive `O.minOf` critical-point extraction. |
| **Core 8** | `k_plus_crit_is_limit_of_V2_crits`, `min_crit_strictly_below_k_plus_crit` | **(B)** | Faithful abstract cores for $\Sigma_1$-reflection of `IsV2Crit`. |
| **Core 9** | `suzuki_definable_embedding_impossible` | **(A)** | Genuine zero-choice formalization of Suzuki (1999) via `IsMinBadCrit` and `O.minOf`. |
| **Core 9** | `sigma1_V_lam_plus_3_forces_proper_inner_model_descent`, `pi3_constructibility_reflection_kills_L_E_P` | **(C)** | **Thin assembly wrappers** (2 lines and 3 lines): package the inner-model collapse / `M^* = W` bridge into `hUltLift` and $\Pi_3$-reflection into `hPi3Reflect`. (Backed mathematically by Cores 4–8 & 9A, but should not be misrepresented as standalone end-to-end formalizations.) |
| **Core 10** | `odd_rank_canonical_extension_unique_and_definable` | **(B)** | Faithful abstract core proving $k^+ = \mathrm{canonExt}(k)$ and uniqueness. |
| **Core 10** | `universal_non_constructibility_of_V_lam_plus_3` | **(C)** | **Thin assembly wrapper** (5 lines) composing Core 10A with Core 9C via `hUltLift_canon`. |

**Tally across the 34 headline theorems**: **19 Genuine Substantial Proofs (A)**, **9 Faithful Abstract Cores (B)**, **6 Thin / Unfaithful / Defective Theorems (C)** (of which **2** — Core 1C and Core 3C — have genuine logical/interface flaws needing repair, while Core 1B, 9B, 9C, 10B are thin wrappers).

---

## 6. Prioritized Repair Checklist

1. **[MUST FIX — Math Statement]** Add **$k^+ \in W$** (i.e., $W \models \neg(\Sigma_3\text{-}V_{\lambda+3})$) to Theorem 3.1 so it is not externally refuted by $I_0$ on $W = L(V_{\lambda+1}) = L(E)[\emptyset]$.
2. **[MUST FIX — Math Statement]** Add **$\lambda$ is a limit (or even) ordinal** to Theorem 2.1 (and write $(s_j)^+(a)$ in Part 2).
3. **[MUST FIX — Math Definition]** Fix the description of Woodin's $E_0(\lambda)$ (`report.md` line 76): minimal sharp-closure alone forces $V = \mathrm{HOD}_{V_{\lambda+1}}$ and regular $\Theta$; $\mathrm{cf}(\Theta) = \omega$ comes from the $\mathrm{AD}_{\mathbb{R}}$-analogue failure of $V = \mathrm{HOD}_{V_{\lambda+1}}$ at Solovay length $\omega$.
4. **[MUST FIX — Literature Citations]** Fix all 5 citation errors: Schlutzenberg Thm. 8.2 (`ZF + I_0`, not `ZFC + I_0`; `ZFC + I_0` is Thm. 8.5 with $\lambda$-DC; Cor. 8.1), Dimonte's definition of "weakly proper" ($j = j_U$, ultrapower embedding), Dimonte *BUMI* 2018 vs RIMS 2018 vs *APAL* 2012, Gaifman Fact 2.3's **$\in$-cofinal** clause, and Goldberg Problem 8(b) framing.
5. **[MUST FIX — Lean Formalization]** Repair Core 1C (`weak_amenability_and_no_choice_tv_hull`) so it constructs a pre-$j$ function `h₀` and puts the witness in the hull `H`; weaken Core 3C's `hM_comp` to only require closure under `reconCoord`; and add the missing ~15-line Core 6 theorem formalizing Step 5's pure-`ZF` Łoś existential step via $R \subseteq E \times E$ and $u^* \in E$.
6. **[NICE TO ADD — Prose Precision]** Explicitly note: $\mathrm{Func}(\iota)$ in Step 3, Tarski satisfaction predicate $S = \mathrm{Sat}_E \in V_{\lambda+3}^W$ in Core 8D, Scott's-trick $\bigcup S$ + $\mathrm{rank}$ reduction in Step 5 item 4, and definable $\mathrm{Strat}(u, \xi)$ instead of $\mathrm{OD}^W$ in Step 5 item 3.
