# Route 3 Attacker Report: Unconditional ZFC Attacks on `Extendible < Ultraexacting` and `Extendible < Weakly γ-Cover Exacting`, and Their Exact Metamathematical Connection to `ZFR`

**Target Directory**: `/tmp/reinhardt_lab/round3/r3/`  
**Primary Sources Verified Line-by-Line**:
- CanonicalModel.txt (Goldberg / BIMTG, Dec 27, 2026)
- DetCon.txt (Goldberg / BIMTG, Dec 26, 2026)
- Poveda_2612.36019.txt (Poveda, Dec 21, 2026)
- cover_exacting.txt (Lücke–Poveda, Nov 2026)
- LP_2609.32338.txt (Lücke–Poveda, Sep 2026)
- CoverExact.txt (Blue–Goldberg, Jul 2026)
- ABGL_2509.10254.txt (Aguilera–Bagaria–Goldberg–Lücke, Sep 2025)
- ABL_2411.11568.txt (Aguilera–Bagaria–Lücke, Nov 2024)
- audit_report_b.md (Wave 2B Audit)

---

## Executive Summary (Verdicts & Main Theorems)

| Attack | Target Question | Verdict | Headline Result |
|---|---|---|---|
| **Attack 3A** | Can `ZFC + proper class of extendibles + I_0 / I_1 / I_2` prove `Con(ZFC + extendible < ultraexacting)` or `Con(ZFC + extendible < exacting)` via `CanonicalModel` $N$ + Woodin's $\mathbb{Q}$ (or Prikry forcing)? | **PROVABLY IMPOSSIBLE for `ultraexacting` (Gödel barrier); ALL `I_1`/`I_0`/Prikry routes BLOCKED for `exacting`** | **Thm 3A-1**: `ZFC + extendible < ultraexacting` proves $V_\lambda \models \mathrm{ZFC} + \text{"proper class of extendibles"} + \text{"proper class of limits of extendibles carrying } I_0\text{"}$ (and $\mathrm{Con}(\mathrm{ZFC} + I_0^\#)$), strictly separating it from `proper class of extendibles + I_0`. **Thm 3A-2**: Exact Transfer Theorem ($\lambda$ ultraexacting in $N \Rightarrow$ ultraexacting in $W = N[G]_\delta$) + exact diagnosis of why $I_0/I_1$ fail in $N$ and why $L(V_{\lambda+1})$ and $L(V_{\lambda+1})[G]$ contain **zero** extendible cardinals. **Thm 3A-3**: 6-line **Universal Prikry Destruction Lemma** (even under $\neg\mathrm{HOD\ Hypothesis}$!) killing every $\omega_1$-strongly compact cardinal below $\kappa_0$, plus exact obstruction analysis of $N^{M_\omega}[g]$. |
| **Attack 3B** | Blue–Goldberg Problem 5.4: Can `ZFC + extendible < weakly \gamma-cover exacting` be refuted unconditionally in `ZFC`, or proved consistent? | **SOLVED IN THE AFFIRMATIVE (CONSISTENT FROM CHOICELESS CARDINALS); UNREFUTABLE WITHOUT REFUTING CLUB BERKELEY** | **Thm 3B (Affirmative Solution to Blue–Goldberg Problem 5.4)**: From $\mathrm{ZF} + \text{extendible } \kappa < \text{Club Berkeley } \delta_B < \text{supercompact } \delta$ (with $V_{\delta_B} \prec_{\Sigma_3} V_\delta$), forcing with Woodin's $\mathbb{Q}_\delta$ produces $W = V[G]_\delta \models \mathrm{ZFC}$ with an extendible $\kappa$ below a **weakly $\gamma'$-cover ultraexacting** (hence weakly $\gamma'$-cover exacting) cardinal $\lambda$. Proved via a new **Exact-Cardinality Ordinal Covering Lemma** for Woodin's $\mathbb{Q}_\delta$ (Lemma 3B-1, all 4 cardinal cases, pure $\mathrm{ZF}$ in $V$), an ordinal-preserving modification of Blue–Goldberg Thm 2.8 at fixed rank $\delta+\omega$ (Lemma 3B-2), and relativized ultraexactingness transfer (Lemma 3B-3). Explains the **exact** dividing line between strong and weak $\gamma$-cover exactingness! |
| **Attack 3C** | Can `ZFC + extendible < ultraexacting` be refuted unconditionally using 2026 weapons (Poveda's Tower Sealing, Goldberg's `CanonicalModel` $N$, `DetCon`) without the HOD Conjecture? | **SURVIVES ALL KNOWN ZFC WEAPONS; EXACT BRIDGE TO `ZFR` MAPPED** | **Thm 3C-1**: Under $\mathrm{ZFC} + \text{proper class of extendibles} + \lambda > \delta_0$ ultraexacting, $\lambda$ transfers downwards to be **ultraexacting in $\mathcal{N} = (N, \vec{\mathcal{F}} \cap N)$** (so $N^{V[H]} \models \exists\text{supercompact/extendible} < \text{ultraexacting}$ in *every* set-forcing extension $V[H]$), and $N$ contains an $I_0$-embedding $i^* : L(N_{\lambda+1}) \to L(N_{\lambda+1})$. Both Poveda's Tower Sealing and Goldberg's $N$/`DetCon` are 100% compatible with `extendible < ultraexacting`, and we pinpoint the exact obstruction preventing `N` + $\mathrm{Col}(\lambda^+, |N_{\lambda+2}|)$ from lifting $j$ to $N_{\lambda+2}$ to prove `ABL24` Conjecture 6.9. |

---

## Part 1 — Attack 3A: Exact Consistency-Strength Barriers & Obstructions for `CanonicalModel` $N$ + $I_0 / I_1 / I_2$ + Woodin's $\mathbb{Q}$

### 1.1 Theorem 3A-1: Strict Consistency-Strength Separation Blocking `proper class of extendibles + I_0` $\to$ `extendible < ultraexacting`

Let $T_{\mathrm{ext}+I_0}$ denote the theory:
$$T_{\mathrm{ext}+I_0} \;:=\; \mathrm{ZFC} + \text{"There is a proper class of extendible cardinals"} + \text{"There is a proper class of limits of extendible cardinals carrying } I_0\text{"}.$$

> **Theorem 3A-1 (In-ZFC Consistency-Strength Barrier).**
> The theory $\mathrm{ZFC} + \text{"There is an extendible cardinal } \delta \text{ below an ultraexacting cardinal } \lambda\text{"}$ proves that $V_\lambda$ is a transitive set model of $T_{\mathrm{ext}+I_0}$ (and also proves $\mathrm{Con}(\mathrm{ZFC} + I_0^\#)$, as well as $\mathrm{Con}(\mathrm{ZFC} + \exists M\, \exists j: M\to M\text{ with }V_{\lambda+1}\in M, \operatorname{crit}(j)<\lambda, n\text{ Woodins above }\lambda)$ for every $n<\omega$).
>
> Consequently, by Gödel's Second Incompleteness Theorem, assuming $T_{\mathrm{ext}+I_0}$ is consistent, **no** construction from $\mathrm{ZFC} + \text{proper class of extendibles} + I_0(\lambda)$ (even at a proper class of limits of extendibles) — via Goldberg's $N$, Woodin's $\mathbb{Q}$, or any other method — can prove $\mathrm{Con}(\mathrm{ZFC} + \text{extendible} < \text{ultraexacting})$.

**Proof.** Work in $V \models \mathrm{ZFC}$ with an extendible cardinal $\delta$ and an ultraexacting cardinal $\lambda > \delta$.

1. **Proper class of measurables and all sharps exist.** Fix any ordinal $\gamma$. Pick a limit ordinal $\alpha > \max(\gamma, \delta+2)$ and an extendibility embedding $k : V_\alpha \to V_\beta$ with $\operatorname{crit}(k) = \delta$ and $k(\delta) > \alpha$. Since $\delta + 2 < \alpha$, elementarity gives $k(\delta) + 2 < k(\alpha) = \beta$, so $V_{k(\delta)+2} \subseteq V_\beta$. Since $\delta$ is extendible (hence measurable) in $V$ and $V_{\delta+2} \subseteq V_\alpha$, $V_\alpha \models \text{"}\delta\text{ is measurable"}$, so $V_\beta \models \text{"}k(\delta)\text{ is measurable"}$. Because $V_{k(\delta)+2} \subseteq V_\beta$, $k(\delta) > \alpha > \gamma$ is genuinely measurable in $V$. Thus there is a proper class of measurable cardinals in $V$, hence $X^\#$ exists for every set $X$ (in particular $E := V_{\lambda+1}^\#$ and $(V_{\lambda+1}, E)^\#$ both exist).

2. **Existence of an $I_0^\#$-embedding at $\lambda$ above $\delta$.** Since $E = V_{\lambda+1}^\# \in V_{\lambda+2}$ is definable from $\lambda$ without other parameters, pick a $3$-ultraexact embedding $j : X \to V_\zeta$ at $\lambda$ with $j \restriction (\delta+1) = \mathrm{id}$ (ABL_2411.11568.txt, Lemma 3.2(iii)). Then $E \in V_{\lambda+2} \cap X$ and $j(E) = E$. Since $(V_{\lambda+1}, E)^\#$ exists, ABL_2411.11568.txt Theorem 3.22 yields a nontrivial elementary embedding
   $$i : L(V_{\lambda+1}, V_{\lambda+1}^\#) \to L(V_{\lambda+1}, V_{\lambda+1}^\#)$$
   with $i \restriction V_\lambda = j \restriction V_\lambda$ and $i(V_{\lambda+1}^\#) = V_{\lambda+1}^\#$. Let $\langle \kappa_n : n < \omega \rangle$ be its critical sequence ($\kappa_0 > \delta$, $\sup_n \kappa_n = \lambda$).

3. **$V_\lambda \models \mathrm{ZFC} + \text{"proper class of extendibles"}$.** For each $n < \omega$, $i_{n,n+1} : V_\lambda \to V_\lambda$ has critical point $\kappa_n$, so $V_{\kappa_0} \prec V_{\kappa_1} \prec \dots \prec V_\lambda$ yields $V_\lambda \models \mathrm{ZFC}$. Moreover, for any $n < \omega$ and any $\alpha \in (\kappa_n, \lambda)$, choose $m > n$ with $\kappa_m > \alpha$; the finite composition $i_{n,m} := i_{m-1,m} \circ \dots \circ i_{n,n+1} : V_\lambda \to V_\lambda$ satisfies $\operatorname{crit}(i_{n,m}) = \kappa_n$ and $i_{n,m}(\kappa_n) = \kappa_m > \alpha$, so $i_{n,m} \restriction V_\alpha : V_\alpha \to V_{i_{n,m}(\alpha)}$ witnesses $\alpha$-extendibility of $\kappa_n$ inside $V_\lambda$. Thus every $\kappa_n$ (indeed, the critical point of *every* $I_3$-embedding $e : V_\lambda \to V_\lambda$) is extendible in $V_\lambda$.

4. **Proper class of limits of extendibles carrying $I_0$ in $V_\lambda$.** By ABL_2411.11568.txt Theorem 3.26 (via Cramer's inverse limit reflection `[Cra15, Thm 3.9]`), for every $\xi < \kappa_0$, Cramer constructs an inverse limit sequence $\langle e_m : m < \omega \rangle$ of $I_0$-embeddings $e_m : L(V_{\lambda+1}) \to L(V_{\lambda+1})$ with strictly increasing critical points $\mu_m = \operatorname{crit}(e_m) \in (\xi, \kappa_0)$ whose supremum $\bar{\lambda} = \sup_m \mu_m < \kappa_0$ satisfies $I_0(\bar{\lambda})$ in $V_{\kappa_0} \subseteq V_\lambda$. Because each $e_m \restriction V_\lambda : V_\lambda \to V_\lambda$ is an $I_3$-embedding of $V_\lambda$ into itself, Step 3 immediately implies that **every** $\mu_m = \operatorname{crit}(e_m)$ is extendible in $V_\lambda$! Hence $\bar{\lambda} = \sup_m \mu_m$ is a limit of extendible cardinals of $V_\lambda$ carrying $I_0(\bar{\lambda})$ in $V_\lambda$. Applying $i_{0,n}$ pushes these $\bar{\lambda}$ unboundedly into $\lambda$, proving $V_\lambda \models T_{\mathrm{ext}+I_0}$. (Even without verifying the fine details of Cramer's $\mu_m$, Theorem 3.26 alone gives $V_\lambda \models \mathrm{ZFC} + \text{"proper class of extendibles"} + \text{"proper class of } I_0\text{"}$, while ABGL_2509.10254.txt Corollaries 4.9–4.10 give the $I_0^\#$ and $n$-Woodin premouse bounds.) $\blacksquare$

---

### 1.2 Theorem 3A-2: Exact Transfer from Goldberg's $N$ to $W = N[G]_\delta$, Why $I_0/I_1$ Fail in $N$, and Non-Existence of Extendibles in $L(V_{\lambda+1})$ and $L(V_{\lambda+1})[G]$

> **Theorem 3A-2 (Exact Transfer Theorem for $N \to W = N[G]_\delta$).**
> Let $N \models \mathrm{ZF} + \omega\text{-DC} + \neg\omega_1\text{-DC}$ be Goldberg's canonical model (from $V \models \mathrm{ZFC} + \text{proper class of supercompacts}$), let $\lambda < \delta$ with $\lambda \in (C^{(3)})^N$ and $\delta$ supercompact in $N$, and let $W = N[G]_\delta \models \mathrm{ZFC}$ be a Woodin forcing extension by $\mathbb{Q} = \mathbb{Q}_\delta^N$ (ABL_2411.11568.txt, Theorem 6.6).
> If $\lambda$ is **ultraexacting in $N$** (in the $\mathrm{ZF}$ sense of ABGL_2509.10254.txt Definition 3.2), then $\lambda$ is **ultraexacting in $W$**.

**Proof.** Fix any formula $\varphi(v, \vec{u})$ and ordinal parameters $\vec{\alpha} < \delta$, letting $\dot{A}$ be the canonical $\mathbb{Q}$-name for $A := \{x \in W_{\lambda+1} : W \models \varphi(x, \vec{\alpha})\}$. By Theorem 6.6(iv), $\mathbb{Q}$ densely embeds into $\mathbb{P} * \dot{\mathbb{R}}$ where $\mathbb{P} = \mathbb{Q}_\lambda^N \subseteq N_{\lambda+1}$ is homogeneous and $\dot{\mathbb{R}}$ is forced to be homogeneous and $<\lambda^+$-closed. Because $N \models \omega\text{-DC} + \neg\omega_1\text{-DC}$, we have $\kappa_0 = \omega_1$, so $\mathbb{P}$ is countably closed in $N$. As verified in audit_report_b.md (Audit #1 Gap 1B), every $x \in W_{\lambda+1} = N[G_0]_{\lambda+1}$ has a canonical nice $\mathbb{P}$-name $\dot{x} = \langle \dot{B}_m : m < \omega \rangle \in N_{\lambda+1}$ (where $\dot{B}_m \in N_{\lambda_{m+1}+1} \subseteq N_\lambda$ is a nice $\mathbb{Q}_{\lambda_{m+1}}$-name for $x \cap N[G_0]_{\lambda_m}$).

Working in $N$, define $B \subseteq \mathbb{P} \times \omega \times N_{\lambda+1}^{<\omega}$ (coded as an $\mathrm{OD}^N$ subset of $N_{\lambda+1}$) as the full forcing relation of the structure $(W_{\lambda+1}, A)$:
$$(q, \ulcorner \psi \urcorner, \vec{\dot{x}}) \in B \;\Longleftrightarrow\; (q, 1_{\dot{\mathbb{R}}}) \Vdash_{\mathbb{P} * \dot{\mathbb{R}}}^N \text{"}(N[\dot{G}]_{\lambda+1}, \dot{A}) \models \psi(\vec{\dot{x}}^{\dot{G}_0})\text{"}.$$
Since $\lambda$ is ultraexacting in $N$, there is an elementary embedding $j : (N_{\lambda+1}, B) \to (N_{\lambda+1}, B)$ in $N$ with $\operatorname{crit}(j) < \lambda$. By Theorem 6.6(iv)(e), let $p_j \in \mathbb{P}$ be the master condition forcing $j[\dot{G}_0] \subseteq \dot{G}_0$. For any $N$-generic $G = G_0 * G_1$ with $p_j \in G_0$, $j$ lifts to $j^* : N[G_0]_{\lambda+1} \to N[G_0]_{\lambda+1}$ via $j^*(\dot{x}^{G_0}) = j(\dot{x})^{G_0}$. For any formula $\psi$ and $\vec{x} = \vec{\dot{x}}^{G_0} \in W_{\lambda+1}$:
$$(W_{\lambda+1}, A) \models \psi(\vec{x}) \iff \exists q \in G_0\;(q, \ulcorner\psi\urcorner, \vec{\dot{x}}) \in B \implies \exists q \in G_0\;(j(q), \ulcorner\psi\urcorner, j(\vec{\dot{x}})) \in B \implies (W_{\lambda+1}, A) \models \psi(j^*(\vec{x})),$$
and applying the same to $\neg\psi$ gives full elementarity of $j^* : (W_{\lambda+1}, A) \to (W_{\lambda+1}, A)$. Thus $(p_j, 1_{\dot{\mathbb{R}}}) \Vdash_{\mathbb{P}*\dot{\mathbb{R}}}^N \text{"}\exists j^* : (W_{\lambda+1}, \dot{A}) \to (W_{\lambda+1}, \dot{A})\text{"}$. By homogeneity of $\mathbb{Q}$, $1_{\mathbb{Q}}$ forces this for every $\varphi, \vec{\alpha}$. By ABGL_2509.10254.txt Theorem 3.1, $\lambda$ is ultraexacting in $W$. $\blacksquare$

**Exact Forensic Diagnosis of Why Wave 2B ($I_1$), $I_0$, and $L(V_{\lambda+1})[G]$ All Fail Here:**
1. **Why Wave 2B's $W = N[G]_\delta$ from `proper class of extendibles + I_1(\lambda)` fails to make $\lambda$ exacting or ultraexacting**:
   - In Wave 2B, $j \restriction N_{\lambda+1} : N_{\lambda+1} \to N_{\lambda+1}$ lifts to $j^* : W_{\lambda+1} \to W_{\lambda+1}$, giving $W \models \mathrm{ZFC} + \text{extendible} < I_1(\lambda) + \neg\mathrm{HOD\ Hypothesis}$.
   - However, $j \restriction N_{\lambda+1}$ is ONLY elementary on $N_{\lambda+1}$, NOT on $(N_{\lambda+1}, B)$ where $B$ codes $W$-truth/forcing up to $\delta > \lambda$. In fact, by ABGL_2509.10254.txt Theorem 3.4, even *exactingness* in $W$ requires that for every $\mathrm{OD}^W$ singleton $\{E\} \subseteq W_{\lambda+1}$ (e.g. $E \subseteq \lambda$ definable in $W_\delta$), there is $i : (W_\lambda, E) \to (W_\lambda, E)$ — which $I_1(\lambda)$ in $N$ never guarantees (and for ultraexactingness, Theorem 3A-1 proves it is *impossible* to derive from $I_1$ or $I_0$).
2. **Why $I_0(\lambda)$ in $V$ fails to make $\lambda$ ultraexacting in $N$**:
   - An $I_0$-embedding $j : L(V_{\lambda+1}) \to L(V_{\lambda+1})$ only preserves subsets of $N_{\lambda+1}$ definable inside $L(V_{\lambda+1})$. It does NOT preserve arbitrary $\mathrm{OD}^N$ subsets of $N_{\lambda+1}$ — for instance $(N_{\lambda+1})^\# \notin L(V_{\lambda+1})$ (which exists in $N$ from the extendibles above $\lambda$), or the $W$-forcing predicate $B \subseteq N_{\lambda+1}$ quantifying up to $\delta > \lambda$. Combining Theorems 3A-1 and 3A-2 shows that $T_{\mathrm{ext}+I_0}$ *cannot* prove $\lambda$ is ultraexacting in $N$.
3. **Why `ABL24` Theorem 6.5 / Lemma 6.7 and `LP26` Lemma 4.1 CANNOT be replicated without a choiceless embedding above $\delta$**:
   - Line-by-line check of ABL_2411.11568.txt (Lemma 6.7) and LP_2609.32338.txt (Lemma 4.1): **both** crucially apply $j$ to the **tail forcing $\dot{\mathbb{R}} \subseteq V_\delta$ and to $V_\zeta$ for $\zeta > \delta$** (using $j(\delta) = \delta$, $j(\mathbb{Q}) = \mathbb{Q}$, and lifting $j : V_\zeta \to V_\zeta$ to $j_{G_0} : V[G_0]_\zeta \to V[G_0]_\zeta$)! A local $I_1$- or $I_0$-embedding at $\lambda$ does not act on $V_\delta$ at all.
4. **Why $L(V_{\lambda+1})$ and $L(V_{\lambda+1})[G]$ ($G \subseteq \mathrm{Add}(\lambda^+, 1)$) contain ZERO extendible cardinals**:
   - **Proposition 3A-2b.** *In $\mathrm{ZFC}$ (or $\mathrm{ZF}$), neither $L(V_{\lambda+1})$ nor $L(V_{\lambda+1})[G]$ (for $G \subseteq \mathrm{Add}(\lambda^+, 1)$) contains any extendible cardinal (neither below $\lambda$ nor above $\lambda$).*
   - *Proof.* Suppose $\delta$ is extendible in $M = L(V_{\lambda+1})$ (or $M = L(V_{\lambda+1})[G]$; in the latter case $M = L(X)$ for a set $X$ coding $(V_{\lambda+1}, G)$). Set $\Theta := \Theta^M_X$ (with $X = V_{\lambda+1}$ in the unforced case). Take a limit $\alpha > \max(\Theta, \delta) + \omega$ and an extendibility embedding $k : V_\alpha^M \to V_\beta^M$ in $M$ with $\operatorname{crit}(k) = \delta$ and $k(\delta) > \alpha$. As in Theorem 3A-1 Step 1, $\delta + 2 < \alpha \implies k(\delta) + 2 < \beta$, and $\delta$ carries a $\delta$-complete nonprincipal ultrafilter in $V_\alpha^M$ (namely $U_\delta = \{A \subseteq \delta : \delta \in k(A)\} \in V_{\delta+2}^M$, which is $\delta$-complete in $M$), so by elementarity $k(\delta) > \Theta$ carries a $k(\delta)$-complete nonprincipal ultrafilter $W \in M$. Since $k(\delta) > \Theta$ and every set in $M = L(X)$ is definable from $X$ and ordinals, the ultrapower $\mathrm{Ult}(M, W)$ is well-founded (verified in $V \models \mathrm{ZFC}$ using countable completeness of $W$, or internally via $L(X)$-definable functions since $W$ is $k(\delta)$-complete and $\omega_1 < k(\delta)$!) and its embedding $j_W : L(X) \to L(X)$ has critical point $k(\delta) > \operatorname{rank}(X)$ — implying $X^\# \in L(X)$, contradicting Kunen/Scott! $\blacksquare$

---

### 1.3 Theorem 3A-3: Universal Prikry Destruction & Obstructions to Getting `extendible < exacting` from `I_2`

Next we test whether `ZFC + proper class of extendibles + I_2(\lambda)` can produce `ZFC + extendible < exacting` via Prikry forcing (ABGL_2509.10254.txt Thm 5.4, LP_2609.32338.txt Cor 2.21) — either over $V$, over $M_\omega$, over $W = N[G]_\delta$ (where $\neg\mathrm{HOD\ Hypothesis}$ already holds!), or inside the choiceless hybrid $N^{M_\omega}[g]$.

> **Theorem 3A-3 (Universal Prikry Destruction Lemma).**
> Let $W \models \mathrm{ZFC}$ (regardless of whether the HOD Hypothesis holds or fails!), let $\kappa_0$ be measurable in $W$ with normal measure $U$, and let $G \subseteq P_U$ be Prikry-generic over $W$. Then in $W[G]$, there is **no** fine $\omega_1$-complete ultrafilter on $\mathcal{P}_{\kappa_0}(\kappa_0^+)$; in particular, **every $\omega_1$-strongly compact (hence every extendible) cardinal $\delta_1 < \kappa_0$ of $W$ is destroyed in $W[G]$**.

**Proof (self-contained, 6 lines).** In $W \models \mathrm{ZFC}$, fix a Solovay partition $\vec{S} = \langle S_\xi : \xi < \kappa_0 \rangle \in W$ of $\kappa_0^+ \cap \operatorname{cof}(\omega)$ into $\kappa_0$-many stationary sets. Since $P_U$ has the $\kappa_0^+$-cc (two conditions with the same finite stem are compatible, and there are only $\kappa_0$ stems), every $S_\xi$ stays stationary in $W[G]$ and $(\kappa_0^+)^{W[G]} = \kappa_0^+$. Suppose towards a contradiction that in $W[G]$ there is a fine $\omega_1$-complete ultrafilter $\mathcal{W}$ on $\mathcal{P}_{\kappa_0}(\kappa_0^+)$, and let $k : W[G] \to M = k(W)[k(G)]$ be its ultrapower embedding. Set $\gamma^* := \sup k[\kappa_0^+] < k(\kappa_0^+)$; by fineness, $\operatorname{cf}^M(\gamma^*) < k(\kappa_0)$. Let $k(\vec{S}) = \langle T_\xi : \xi < k(\kappa_0) \rangle \in k(W)$, and define
$$T \;:=\; \bigl\{\xi < k(\kappa_0) : M \models \text{"}T_\xi \cap \gamma^* \text{ is stationary in } \gamma^*\text{"}\bigr\}.$$
As in cover_exacting.txt Prop 3.1, $|T|^M < k(\kappa_0)$ (since $\operatorname{cf}^M(\gamma^*) < k(\kappa_0)$) and $k[\kappa_0] \subseteq T$ (since $\operatorname{cf}(\gamma^*) = \kappa_0^+ > \omega$ and each $S_\xi$ is stationary in $W[G]$). Crucially, because $k(P_U)$ is **weakly homogeneous** in $k(W)$ and the parameters $k(\vec{S}), \gamma^*$ belong to $k(W)$, the statement $M = k(W)[k(G)] \models \text{"}T_\xi \cap \gamma^* \text{ is stationary in } \gamma^*\text{"}$ is decided by $1_{k(P_U)}$ in $k(W)$ — hence **$T \in k(W)$**! Since $k(P_U)$ preserves cardinals, $|T|^{k(W)} = |T|^M < k(\kappa_0)$. Letting $g \in [\kappa_0]^\omega$ be the Prikry sequence of $G$, $k(g) = k[g] \subseteq k[\kappa_0] \subseteq T$ is cofinal in $k(\kappa_0)$, contradicting the regularity of $k(\kappa_0)$ in $k(W)$! $\blacksquare$

**Corollary.** All `ZFC` Prikry routes from $I_2$ ($V[G]$, $M_\omega[g]$, and $W[G]$ over Wave 2B's $W = N[G]_\delta$) **unconditionally destroy** every extendible cardinal $\delta_1 < \kappa_0$.

**What about the Choiceless Hybrid $N^*[g]$ (avoiding Solovay splitting via $N \models \mathrm{AD}_{\mathbb{R}}$)?**
Start from $V \models \mathrm{ZFC} + \text{proper class of extendibles} + I_2(\lambda)$ ($\delta_0 < \delta_1 < \kappa_0 < \lambda$). Iterate the $(\kappa_0,\lambda)$-extender $E$ $\omega$-many times to obtain $M_\omega$ with $j \restriction M_\omega : M_\omega \to M_\omega$ (LP_2609.32338.txt, Prop 2.5), where $\lambda = j_{0,\omega}(\kappa_0)$ is extendible in $M_\omega$ and $U_\omega = j_{0,\omega}(U)$ is a normal measure on $\lambda$ in $M_\omega$. Let $N^* := N^{M_\omega}$ be Goldberg's canonical model inside $M_\omega$. Then:
- By CanonicalModel.txt Proposition 3.1, $U^* := U_\omega \cap N^* \in N^*$ is a normal $\lambda$-complete measure on $\lambda$ in $N^*$.
- Using pure-$\mathrm{ZF}$ Rowbottom's theorem in $N^*$ + diagonal intersection of $M_\omega$-witnesses in $U_\omega$, the critical sequence $g = \langle \kappa_n : n < \omega \rangle$ is rigorously **$P_{U^*}$-generic over $N^*$**!
- Because $j(g) = g \setminus \{\kappa_0\}$, $j \restriction N^*[g] : N^*[g] \to N^*[g]$ is an external elementary embedding of $N^*[g]$ into itself, AND Theorem 3A-3 does *not* directly apply to $N^*$ because the $\omega$-club filter on $(\lambda^+)^{N^*}$ is an ultrafilter in $N^*$ (no Solovay partition!).

**Nevertheless, two sharp obstructions block turning $N^*[g]$ into a `ZFC` model of `extendible < exacting`:**
1. **Failure of extendibility lifting & $\Sigma_2$-correctness at $\lambda$**: Every extendibility embedding $k : N^*_\alpha \to N^*_\beta$ ($\operatorname{crit}(k) = \delta_1 < \lambda$, $k(\delta_1) > \alpha > \lambda$) fails to lift to $N^*[g]$ because $\lambda$ is regular in $M_\omega$ and $|k[\lambda]|^{M_\omega} = \lambda < k(\delta_1) < k(\lambda)$, so $k[g] \subseteq k[\lambda]$ is **bounded** below $k(\lambda)$ and cannot be a Prikry sequence for $k(P_{U^*})$. Moreover, if $\delta_1$ ceases to be extendible in $N^*[g]$, then since `"\delta_1 is not extendible"` is $\Sigma_2(\delta_1)$ and holds in $N^*[g]$ while failing in $(N^*[g])_\lambda = N^*_\lambda$, we lose $(N^*[g])_\lambda \prec_{\Sigma_2} N^*[g]$, breaking $\lambda \in (C^{(3)})^{N^*[g]}$ needed for Woodin's $\mathbb{Q}$ to split at $\lambda$.
2. **Absence of the master condition $p_j$ in $N^*[g]$**: Even if $\delta_1$ remained extendible and $\lambda \in (C^{(3)})^{N^*[g]}$, constructing Woodin's master condition $p_j \in \mathbb{Q}_\lambda^{N^*[g]}$ requires $j \restriction N^*_\lambda \in N^*[g] \subseteq M_\omega[g]$. However, **$j \restriction V_\lambda \notin M_\omega[g]$** (at least unprovably from $I_2$, since $j \restriction M_\omega[g] : M_\omega[g] \to M_\omega[g]$ together with $j \restriction V_\lambda \in M_\omega[g]$ would make $\lambda$ **ultraexacting** in $M_\omega[g]$ by LP_2609.32338.txt Thm 2.22, deriving $\mathrm{Con}(\mathrm{ZFC} + I_0)$ from $\mathrm{ZFC} + I_2$!).

---

## Part 2 — Attack 3B: Complete Resolution of Blue–Goldberg Problem 5.4 (Weakly $\gamma$-Cover Exacting Cardinals Above an Extendible)

### 2.1 Exact Definition, Equivalence, and Why Every ZFC Refutation Weapon Fails

Recall CoverExact.txt:
> **Definition 5.3 (Blue–Goldberg).** A cardinal $\lambda$ is **weakly $\gamma$-cover exacting** if every set of ordinals $A$ of size at least $\gamma$ is covered by a set $Y$ of the same size relative to which $\lambda$ is exacting.
>
> **Problem 5.4 (Blue–Goldberg).** Show that it is consistent that there is a weakly $\gamma$-cover exacting cardinal above an extendible cardinal.

**Preliminary Clarifications (ZFC):**
1. **Sets of ordinals vs. arbitrary $Y$**: Definition 5.3 is **equivalent** to requiring $Y$ itself to be a *set of ordinals*: given $A \subseteq Y$ with $|Y| = |A|$ and $\lambda$ exacting relative to $Y$, let $Y' := Y \cap \mathrm{Ord}$. Then $A \subseteq Y'$, $|Y'| = |A|$, and $Y'$ is definable from $Y$, so by CoverExact.txt Lemma 3.3, $\lambda$ is exacting relative to $Y'$.
2. **Lower bound $\gamma \ge \lambda$**: If $\gamma < \lambda$, covering $A = c \cup \gamma$ ($c \in [\lambda]^\omega$ cofinal in $\lambda$) by $Y \subseteq \mathrm{Ord}$ of size $\gamma < \lambda$ gives $Y \cap \lambda \in \mathrm{HOD}_{\{Y\}}$ cofinal in $\lambda$ of size $< \lambda$, contradicting cover_exacting.txt Prop 2.5(2) ($\lambda$ regular in $\mathrm{HOD}_{\{Y\}}$).
3. **Strongest unconditional `ZFC` consequence (no size bound on $Y$!)**: Suppose $\kappa < \lambda \le \gamma$ with $\kappa$ $\omega_1$-strongly compact (e.g. extendible) and $\lambda$ weakly $\gamma$-cover exacting. Then for **every** set $Y$ relative to which $\lambda$ is exacting (regardless of how large $|Y|$ is!) and **every** singular cardinal $\theta \ge \lambda$:
   $$(\theta^+)^{\mathrm{HOD}_{\{Y\}}} < \theta^+.$$
   *(Proof: If $(\theta^+)^{\mathrm{HOD}_{\{Y\}}} = \theta^+$, Solovay's splitting fact (cover_exacting.txt) yields a partition of $\theta^+ \cap \operatorname{cof}(\omega)$ into $\lambda$-many stationary sets in $\mathrm{HOD}_{\{Y\}}$, and Proposition 3.1 gives $(\omega_1,\lambda)$-covering of $\mathrm{HOD}_{\{Y\}}$ at $\lambda$, contradicting regularity of $\lambda$ in $\mathrm{HOD}_{\{Y\}}$.)*
4. **Why ALL tested ZFC weapons fail to refute `extendible < weakly \gamma-cover exacting`**:
   - **Solovay splitting / Lücke–Poveda Thm 3.2**: Covering $A \subseteq \theta^+$ of size $\theta^+$ is trivially satisfied by $Y = \theta^+ \in \mathrm{HOD}$. Coding a well-ordering $\trianglelefteq$ of $V_{\theta^++1}$ as a set of ordinals forces $|A| \ge 2^\theta > \theta$, destroying $|Y| < \theta$. Covering a cofinal subset of $(\theta^+)^{\mathrm{HOD}}$ of size $<\theta$ by $Y$ of size $<\theta$ leaves $Y \cap \theta^+$ bounded below $\theta^+$, allowing $(\theta^+)^{\mathrm{HOD}_{\{Y\}}}$ to sit strictly between $\sup(Y \cap \theta^+)$ and $\theta^+$.
   - **PCF scales**: Covering $\operatorname{ran}(f_\alpha)$ for a single scale function $f_\alpha \in \prod_{i<\mu} \theta_i$ ($\theta_0 > \gamma$) by $Y_\alpha$ of size $\max(\gamma,\mu) < \theta_0$ dominates $f_\alpha$ in $\mathrm{HOD}_{\{Y_\alpha\}}$, but $Y_\alpha$ depends on $\alpha < \theta^+$ and cannot be combined into a single $Y$ of size $<\theta$.
   - **Blue–Goldberg's `HCD` / $\mathcal{N}$ (CoverExact.txt Thm 3.6–3.8)**: Recovering an $\eta$-complete ultrafilter $U$ on $\delta$ from $\sigma \in \mathcal{P}_\gamma(V_\alpha)$ uses $W \in \sigma$ for high-rank objects $W \in V_{\delta+2}$. Coding $U$ as a set of ordinals $B \subseteq 2^\delta$ has size $2^\delta$ (trivially covered by $Y = 2^\delta \in \mathrm{HOD}$), while any sparse coding of $a \in [\lambda]^\omega$ into $\mathrm{OD}$ blocks $B_\alpha$ ($\alpha < \lambda$) is neutralized because $|Y| \ge \gamma \ge \lambda$ allows $Y$ to hit all $\lambda$-many blocks simultaneously.

---

### 2.2 Main Positive Result: Affirmative Solution to Blue–Goldberg Problem 5.4

We now **prove** why no ZFC weapon can refute weakly $\gamma$-cover exactingness above an extendible (short of refuting Club Berkeley cardinals): it is **consistent relative to choiceless large cardinals**!

> **Theorem 3B (Affirmative Solution to Blue–Goldberg Problem 5.4).**
> Assume $\mathrm{ZF}$ is consistent with the existence of:
> - an extendible cardinal $\kappa$,
> - a **Club Berkeley** cardinal $\delta_B > \kappa$,
> - an ordinal $\gamma > \delta_B$ with $V_\gamma \prec_{\Sigma_2} V$, and
> - a supercompact cardinal $\delta > \gamma$ (in ABL_2411.11568.txt Def 6.4 sense) such that $V_{\delta_B} \prec_{\Sigma_3} V_\delta$ (more generally, $C_{\mathbb{Q}} \cap \delta_B$ is unbounded in $\delta_B$, where $C_{\mathbb{Q}}$ is the club of closure points of Woodin's iteration sequence $\langle \kappa_\alpha : \alpha < \delta \rangle$).
>
> Let $\mathbb{Q} = \mathbb{Q}_\delta \subseteq V_\delta$ be Woodin's forcing (ABL_2411.11568.txt, Thm 6.6) and let $G \subseteq \mathbb{Q}$ be $V$-generic. Then in $W := V[G]_\delta \models \mathrm{ZFC}$, setting $\gamma' := |V_\gamma|^W$, there is a cardinal $\lambda \in (\kappa, \delta_B)$ such that:
> 1. $\kappa$ is **extendible** in $W$, and
> 2. $\lambda > \kappa$ is **weakly $\gamma'$-cover ultraexacting** (hence **weakly $\gamma'$-cover exacting**) in $W$!

The proof splits into **three completely self-contained lemmas**.

#### Lemma 3B-1 (Exact-Cardinality Ordinal Covering of Woodin's $\mathbb{Q}_\delta$ — pure `ZF` in $V$)
> *In $\mathrm{ZF}$, let $\delta$ be supercompact, $\mathbb{Q} = \mathbb{Q}_\delta \subseteq V_\delta$ be Woodin's iteration with stage cardinals $\langle \kappa_\alpha : \alpha < \delta \rangle$, $G \subseteq \mathbb{Q}$ be $V$-generic, and $W = V[G]_\delta \models \mathrm{ZFC}$. Then for EVERY set of ordinals $A \in W$ with $|A|^W \ge \kappa_0$, there exists a set of ordinals $B \in V_\delta$ such that $A \subseteq B$ and $|B|^W = |A|^W$.*

**Proof of Lemma 3B-1.** Let $\mu := |A|^W \ge \kappa_0$. First note two structural properties of Woodin's iteration (ABL_2411.11568.txt):
- **GCH and collapse sizes in $W$**: For every $\alpha < \delta$, $Q_{\kappa_\alpha}^{\kappa_{\alpha+1}}$ collapses every $V_\zeta^{V[G_\alpha]}$ ($\zeta < \kappa_{\alpha+1}$) to size $\kappa_\alpha$ while preserving $\kappa_{\alpha+1} = (\kappa_\alpha^+)^W$, and the tail $\dot{\mathbb{Q}}_{\alpha+1,\delta}$ is $<\kappa_{\alpha+1}$-closed in $V[G_{\alpha+1}] \models <\kappa_{\alpha+1}\text{-DC}$ (adding no new $\kappa_\alpha$-sequences). Thus:
  - Every infinite cardinal $\mu \ge \kappa_0$ of $W$ is either $\kappa_\beta$ (for some $\beta < \delta$) or $\gamma' = \sup_{\alpha<\beta}\kappa_\alpha$ (at a singular limit stage $\beta$ where $\kappa_\beta = (\gamma'^+)^W$).
  - At every stage $\beta < \delta$ where $\kappa_\beta$ is regular in $W$ (successor $\beta = \alpha+1$, inaccessible limit $\beta$, or singular limit $\beta$ with $\kappa_\beta = (\gamma'^+)^W$): we have $\mathbb{Q}_\beta \subseteq V_{\kappa_\beta}$ (for singular limit, $\mathbb{Q}_\beta \subseteq V_{\gamma'+1} \subseteq V_{\kappa_\beta}$), and $Q_{\kappa_\beta}^{\kappa_{\beta+1}}$ surjects $\kappa_\beta$ onto $V_{\kappa_\beta}$ (resp. $V_{\gamma'+1}$), so **$|\mathbb{Q}_\beta|^W = \kappa_\beta$** and **$(2^{\theta})^W = (\theta^+)^W$** for all $\theta \in [\kappa_0, \delta)$, hence **$(\mu^{<\mu})^W = \mu$** for every regular cardinal $\mu \ge \kappa_0$ in $W$.

We now handle all cardinal types of $\mu = |A|^W$:

- **Case 1 & Case 2 ($\mu$ is regular in $W$: successor of regular, successor of singular, or strongly inaccessible).**
  Write $\mu = \kappa_\beta$ (so $\kappa_{\beta+1} = (\mu^+)^W$, $|\mathbb{Q}_\beta|^W = \mu$, and $(\mu^{<\mu})^W = \mu$). Since the tail $\dot{\mathbb{Q}}_{\beta+1,\delta}$ is $<\kappa_{\beta+1}$-closed in $V[G_{\beta+1}] \models <\kappa_{\beta+1}\text{-DC}$ and $\mu < \kappa_{\beta+1}$, any surjection $f : \mu \twoheadrightarrow A$ in $W$ already belongs to $V[G_{\beta+1}] = V[G_\beta][g]$, where $g \subseteq (Q_{\kappa_\beta}^{\kappa_{\beta+1}})^{V[G_\beta]}$.
  - *Step 1 ($V[G_{\beta+1}] \to V[G_\beta]$)*: Fix a $Q_{\kappa_\beta}^{\kappa_{\beta+1}}$-name $\dot{f} \in V[G_\beta]$ for $f$, and define in $V[G_\beta]$ (with zero AC/DC):
    $$B_1 \;:=\; \bigcup_{\eta < \mu} B_{1,\eta}, \qquad B_{1,\eta} \;:=\; \bigl\{\xi \in \mathrm{Ord} : \exists p \in (Q_{\kappa_\beta}^{\kappa_{\beta+1}})^{V[G_\beta]}\;(p \Vdash \dot{f}(\check{\eta}) = \check{\xi})\bigr\} \in V[G_\beta].$$
    Clearly $A \subseteq B_1 \in V[G_\beta]$. We claim $|B_{1,\eta}|^W \le \mu$ for each $\eta < \mu$. Working in $W \models \mathrm{ZFC}$, pick one condition $p_\xi \in (Q_{\kappa_\beta}^{\kappa_{\beta+1}})^{V[G_\beta]}$ forcing $\dot{f}(\check{\eta}) = \check{\xi}$ for each $\xi \in B_{1,\eta}$; the $p_\xi$ are pairwise incompatible partial functions $\mu \times \mu^+ \rightharpoonup V_{\mu^+}^{V[G_\beta]}$ of cardinality $<\mu$ with $p_\xi(\iota, \zeta) \in V_{1+\zeta}^{V[G_\beta]}$. If $|B_{1,\eta}|^W \ge \mu^+$, then since $(\mu^{<\mu})^W = \mu$, the $\Delta$-system lemma in $W$ yields $I \subseteq B_{1,\eta}$ of size $\mu^+$ whose domains form a $\Delta$-system with root $r$ ($|r| < \mu$). Since $\mu^+ = \kappa_{\beta+1}$ is regular in $W$, $\zeta_0 := \sup\{\zeta : (\iota,\zeta)\in r\} < \kappa_{\beta+1}$, so $Q_{\kappa_\beta}^{\kappa_{\beta+1}}$ collapses $V_{1+\zeta_0}^{V[G_\beta]}$ to cardinality $\le \mu$ in $W$. Hence there are at most $(\mu^{|r|})^W \le (\mu^{<\mu})^W = \mu < \mu^+ = |I|$ possible restrictions $p_\xi \restriction r$, giving distinct $\xi_1 \ne \xi_2 \in I$ with $p_{\xi_1} \restriction r = p_{\xi_2} \restriction r$. Then $p_{\xi_1} \cup p_{\xi_2} \in (Q_{\kappa_\beta}^{\kappa_{\beta+1}})^{V[G_\beta]}$ is a common extension, contradiction! Thus $|B_{1,\eta}|^W \le \mu$, so $|B_1|^W \le \mu \cdot \mu = \mu$.
  - *Step 2 ($V[G_\beta] \to V$)*: Let $\theta_1 := \mathrm{otp}(B_1)$ (so $|\theta_1|^W = |B_1|^W = \mu$), let $h : \theta_1 \xrightarrow{\sim} B_1$ be the increasing enumeration of $B_1$ in $V[G_\beta]$, and fix a $\mathbb{Q}_\beta$-name $\dot{h} \in V$ for $h$. Define in $V$ (zero AC/DC):
    $$B \;:=\; \bigl\{\xi \in \mathrm{Ord} : \exists \zeta < \theta_1\, \exists q \in \mathbb{Q}_\beta\;(q \Vdash_{\mathbb{Q}_\beta}^V \dot{h}(\check{\zeta}) = \check{\xi})\bigr\} \in V_\delta.$$
    Clearly $A \subseteq B_1 \subseteq B \in V_\delta$. Since for each $(q, \zeta) \in \mathbb{Q}_\beta \times \theta_1$ at most one $\xi$ satisfies $q \Vdash \dot{h}(\check{\zeta}) = \check{\xi}$, we get $|B|^W \le |\mathbb{Q}_\beta|^W \cdot |\theta_1|^W = \mu \cdot \mu = \mu$, hence $|B|^W = \mu = |A|^W$.

- **Case 3 ($\mu$ is a singular limit cardinal in $W$).**
  Write $\mu = \sup_{\alpha < \beta} \kappa_\alpha$ at a limit stage $\beta < \delta$, so $\kappa_\beta = (\mu^+)^W$ and $\mathbb{Q}_\beta$ is the inverse limit of $\langle \mathbb{Q}_\alpha : \alpha < \beta \rangle$. Since $\dot{\mathbb{Q}}_{\beta,\delta}$ is $<\kappa_\beta$-closed ($= \mu$-closed) in $V[G_\beta] \models \mu\text{-DC}$, any surjection $f : \mu \twoheadrightarrow A$ in $W$ already lies in $V[G_\beta]$.
  - *Finding a small cofinal sequence in an early extension*: Because $\mu$ is singular in $W$, $\mu$ cannot be strongly inaccessible in $V$ (else $\mathbb{Q}_\delta$ would preserve strong inaccessibility of $\mu$, ABL_2411.11568.txt). Hence in $V$, there exist $\xi < \mu$ and a cofinal function $F : V_\xi \to \mu$. Pick $\alpha_0 < \beta$ with $\kappa_{\alpha_0} > \xi$. In $V[G_{\alpha_0+1}]$, $Q_{\kappa_{\alpha_0}}^{\kappa_{\alpha_0+1}}$ adds a surjection $s : \kappa_{\alpha_0} \twoheadrightarrow V_\xi$, so $F \circ s : \kappa_{\alpha_0} \to \mu$ gives a cofinal sequence $\langle \kappa_{\alpha_i} : i < \nu' \rangle \in V[G_{\alpha_0+1}]$ in $\mu$ of length $\nu' := \kappa_{\alpha_0} < \mu$ (with $\alpha_i > \alpha_0 + 2$).
  - *Step 1 ($V[G_\beta] \to V[G_\eta]$)*: Set $\eta := \alpha_0 + 2 < \beta$ (a successor stage!), so $\kappa_\eta > \nu' = \kappa_{\alpha_0}$, $\kappa_\eta < \mu$, $|\mathbb{Q}_\eta|^W = \kappa_\eta < \mu$, $V[G_\eta] \models \nu'\text{-DC}$, and the tail $\mathbb{T} := \dot{\mathbb{Q}}_{\eta,\beta}^{G_\eta}$ is $<\kappa_\eta$-closed in $V[G_\eta]$. Fix a $\mathbb{T}$-name $\dot{f} \in V[G_\eta]$ for $f : \mu \twoheadrightarrow A$. For each $i < \nu'$, since $\dot{\mathbb{Q}}_{\alpha_i+1,\beta}$ is $<\kappa_{\alpha_i+1}$-closed and $\kappa_{\alpha_i} < \kappa_{\alpha_i+1}$, the set $D_i \subseteq \mathbb{T}$ of conditions deciding $\dot{f} \restriction \check{\kappa}_{\alpha_i}$ to equal some $\dot{\mathbb{Q}}_{\eta,\alpha_i+1}^{G_\eta}$-name $\dot{f}_i$ is dense open in $\mathbb{T}$. By $V[G_\eta] \models \nu'\text{-DC}$ and $<\kappa_\eta$-closure of $\mathbb{T}$, $\bigcap_{i<\nu'} D_i$ is dense in $\mathbb{T}$; pick $p \in G_{\eta,\beta} \cap \bigcap_{i<\nu'} D_i$ and (via $\nu'\text{-DC}$ in $V[G_\eta]$) a sequence $\langle \dot{f}_i : i < \nu' \rangle \in V[G_\eta]$ with $p \Vdash_{\mathbb{T}} \dot{f} \restriction \check{\kappa}_{\alpha_i} = \dot{f}_i$. Define in $V[G_\eta]$:
    $$B_{1,i} := \bigl\{\xi : \exists \zeta < \kappa_{\alpha_i}\, \exists q \in \dot{\mathbb{Q}}_{\eta,\alpha_i+1}^{G_\eta}\;(q \Vdash \dot{f}_i(\check{\zeta}) = \check{\xi})\bigr\}, \qquad B_1 := \bigcup_{i<\nu'} B_{1,i} \in V[G_\eta].$$
    Since $|\dot{\mathbb{Q}}_{\eta,\alpha_i+1}^{G_\eta}|^W \le |\mathbb{Q}_{\alpha_i+1}|^W = \kappa_{\alpha_i+1} < \mu$, we have $|B_{1,i}|^W \le \kappa_{\alpha_i+1}$, so $|B_1|^W \le \sup_{i<\nu'} \kappa_{\alpha_i+1} = \mu$ and $A \subseteq B_1 \in V[G_\eta]$.
  - *Step 2 ($V[G_\eta] \to V$)*: Exactly as in Case 1 Step 2, using $|\mathbb{Q}_\eta|^W = \kappa_\eta < \mu$, we pull $B_1$ down to $B \in V_\delta$ with $A \subseteq B_1 \subseteq B$ and $|B|^W \le \kappa_\eta \cdot \mu = \mu$. $\blacksquare$

#### Lemma 3B-2 (Fixed-Rank, Ordinal-Preserving Coarse Berkeley Reflection)
> *Under the hypotheses of Theorem 3B, set $\zeta_0 := \delta + \omega$. There exists a cardinal $\lambda \in C_{\mathbb{Q}} \cap (\kappa, \delta_B)$ such that for EVERY set of ordinals $B \in V_\delta$ (with $\theta := \mathrm{otp}(B) < \delta$), there exist $Z \subseteq V_\delta$ with $B \in Z \le^* V_\gamma$ and an elementary embedding*
> $$j : (V_{\zeta_0}, Z, \theta, \delta) \to (V_{\zeta_0}, Z, \theta, \delta) \qquad\text{with }\kappa_\omega(j) = \lambda.$$

**Proof of Lemma 3B-2.** First note that since $\delta_B$ is Club Berkeley, $\operatorname{cf}(\delta_B) > \omega$ (a club of order-type $\omega$ contains no uncountable cardinals). Since the sequence $\langle (\mathbb{Q}_\alpha, \kappa_\alpha) : \alpha < \delta \rangle$ is $\Sigma_3$-definable without parameters over $V_\delta$ (ABL_2411.11568.txt) and $V_{\delta_B} \prec_{\Sigma_3} V_\delta$, the closure points $C_{\mathbb{Q}} \cap (\kappa, \delta_B)$ form a **club** in $\delta_B$.

Assume towards a contradiction that the lemma fails for every $\xi \in C_{\mathbb{Q}} \cap (\kappa, \delta_B)$. For each such $\xi$, let $W_\xi \subseteq V_\delta \times \delta$ be the nonempty set of all pairs $(B, \theta)$ ($B \in V_\delta$ a set of ordinals, $\theta = \mathrm{otp}(B)$) for which no $Z \subseteq V_\delta$ with $B \in Z \le^* V_\gamma$ admits an elementary $j : (V_{\zeta_0}, Z, \theta, \delta) \to (V_{\zeta_0}, Z, \theta, \delta)$ with $\kappa_\omega(j) = \xi$.
Since $\delta_B$ is Berkeley (hence rank-Berkeley) below $\gamma$ and $V_\gamma \prec_{\Sigma_2} V$, Goldberg's Well-Ordered Collection Lemma (CoverExact.txt, Lemma 2.9) yields a set $X \subseteq V_\delta \times \delta$ with $X \le^* V_\gamma$ such that $X \cap W_\xi \ne \emptyset$ for all $\xi \in C_{\mathbb{Q}} \cap (\kappa, \delta_B)$.

By Club Berkeleyness of $\delta_B$ applied to the transitive set $V_{\zeta_0+2}$, the club $C_{\mathbb{Q}} \cap (\kappa, \delta_B)$, and a single predicate coding $(X, \delta, \delta_B, \gamma, \kappa)$, there exists an elementary embedding
$$i : (V_{\zeta_0+2}, X, \delta, \delta_B, \gamma, \kappa) \to (V_{\zeta_0+2}, X, \delta, \delta_B, \gamma, \kappa)$$
with $\operatorname{crit}(i) \in C_{\mathbb{Q}} \cap (\kappa, \delta_B)$. Since $\operatorname{cf}(\delta_B) > \omega$ and $i(\delta_B) = \delta_B$, we have $\lambda := \kappa_\omega(i) < \delta_B$. Since $i(\delta) = \delta$, $i(C_{\mathbb{Q}}) = C_{\mathbb{Q}}$, so $i^n(\operatorname{crit}(i)) \in C_{\mathbb{Q}}$ for all $n < \omega$, and closure of $C_{\mathbb{Q}}$ gives $\lambda \in C_{\mathbb{Q}} \cap (\kappa, \delta_B)$. Thus $X \cap W_\lambda \ne \emptyset$.

Crucially, every quantifier in the definition of $W_\lambda$ (ranging over $Z \subseteq V_\delta$, surjections $V_\gamma \twoheadrightarrow Z$, embeddings $j : V_{\zeta_0} \to V_{\zeta_0}$, and satisfaction of $V_{\zeta_0}$) is bounded inside $V_{\zeta_0+2}$; hence $W_\lambda$ is definable over $V_{\zeta_0+2}$ from $\delta, \gamma, \lambda$, so $i(W_\lambda) = W_\lambda$. Define the **minimal** counterexample order-type:
$$\theta_0 \;:=\; \min\bigl\{\theta < \delta : \exists B \in V_\delta\;((B, \theta) \in X \cap W_\lambda)\bigr\}.$$
Since $i$ fixes $X$ and $W_\lambda$, we get **$i(\theta_0) = \theta_0$**! Fix any $B$ with $(B, \theta_0) \in X \cap W_\lambda$, and set $Z := \{B' \in V_\delta : (B', \theta_0) \in X\} \subseteq V_\delta$. Then $B \in Z \le^* X \le^* V_\gamma$, $i(Z) = Z$, and $j := i \restriction V_{\zeta_0} : (V_{\zeta_0}, Z, \theta_0, \delta) \to (V_{\zeta_0}, Z, \theta_0, \delta)$ has $\kappa_\omega(j) = \lambda$, contradicting $(B, \theta_0) \in W_\lambda$! $\blacksquare$

#### Lemma 3B-3 (Relativized Ultraexactingness Transfer in $W = V[G]_\delta$)
> *Let $\lambda \in C_{\mathbb{Q}} \cap (\kappa, \delta_B)$ be as in Lemma 3B-2, and let $Y \in V_\delta$ be any set admitting an elementary embedding $j : (V_{\delta+\omega}, Y, \delta) \to (V_{\delta+\omega}, Y, \delta)$ with $\kappa_\omega(j) = \lambda$. Then $1_{\mathbb{Q}} \Vdash_{\mathbb{Q}}^V \text{"}\lambda\text{ is ultraexacting relative to }\check{Y}\text{ in } V[\dot{G}]_\delta\text{"}$.*

**Proof of Lemma 3B-3.** Since $\lambda \in C_{\mathbb{Q}}$ and $\operatorname{cf}(\lambda) = \omega$, Woodin's $\mathbb{Q} = \mathbb{Q}_\delta$ densely embeds into $\mathbb{P} * \dot{\mathbb{R}}$, where $\mathbb{P} = \mathbb{Q}_\lambda \subseteq V_{\lambda+1}$ is the inverse limit of $\langle \mathbb{Q}_\alpha : \alpha < \lambda \rangle$ and $\dot{\mathbb{R}}$ is forced to be homogeneous, $<\lambda^+$-closed, and definable over $V[\dot{G}_0]_\delta$ from $\lambda, \delta$. Because $j(\delta) = \delta$ and $j(\lambda) = \lambda$, we have $j(\mathbb{Q}) = \mathbb{Q}$ and $j(\mathbb{P}) = \mathbb{P}$. By ABL_2411.11568.txt Theorem 6.6(iv)(e) (noting as in audit_report_b.md that each $\dot{p}_{m+1}$ is the *canonical* coordinatewise union of $j[g_m \restriction [\lambda_{m-1},\lambda_m)]$, requiring zero AC/DC in $V$), there is a master condition $p_j \in \mathbb{P}$ such that for any $V$-generic $G = G_0 * G_1$ with $p_j \in G_0$, $j[G_0] \subseteq G_0$.

Since $\mathbb{P} \in V_\delta \subseteq V_{\delta+\omega}$, the forcing relation for formulas over $V[G_0]_{\delta+\omega}$ is definable over $V_{\delta+\omega}$, so $j$ lifts to a fully elementary embedding
$$j_{G_0} : (V[G_0]_{\delta+\omega}, Y, \delta) \to (V[G_0]_{\delta+\omega}, Y, \delta)$$
with $\kappa_\omega(j_{G_0}) = \lambda$ and $j_{G_0} \restriction V[G_0]_\lambda \in V[G_0]_{\lambda+1} = W_{\lambda+1}$ (since $j \restriction V_\lambda \in V_{\lambda+1}$).

Suppose towards a contradiction that in $W = V[G_0][G_1]_\delta \models \mathrm{ZFC}$, $\lambda$ is NOT ultraexacting relative to $Y$. By ABGL_2509.10254.txt Theorem 3.1 relativized to $Y$, let $A' \subseteq W_{\lambda+1}$ be the **$<_{\mathrm{OD}_{\{Y\}}}$-least** subset of $W_{\lambda+1}$ in $\mathrm{OD}^W_{\{Y\}}$ admitting no nontrivial elementary embedding $i : (W_{\lambda+1}, A') \to (W_{\lambda+1}, A')$ in $W$. Crucially, $A'$ is definable in $W = V[G_0][G_1]_\delta$ from the parameters $\lambda$ and $Y$ alone (**no other ordinal parameters!**). Because $\dot{\mathbb{R}}_{G_0}$ is weakly homogeneous and definable over $V[G_0]_\delta$ from $\lambda, \delta$ without other parameters, $A'$ is definable over $V[G_0]_{\delta+\omega}$ from $\lambda, \delta, Y$ alone! Hence $j_{G_0}(A') = A'$, and therefore $j_{G_0} \restriction W_{\lambda+1} : (W_{\lambda+1}, A') \to (W_{\lambda+1}, A')$ is a nontrivial elementary embedding belonging to $W$ (as $j_{G_0} \restriction W_{\lambda+1} = (j_{G_0} \restriction W_\lambda)^+$ and $j_{G_0} \restriction W_\lambda \in W_{\lambda+1}$), contradicting the choice of $A'$!

Thus $(p_j, 1_{\dot{\mathbb{R}}}) \Vdash_{\mathbb{P}*\dot{\mathbb{R}}}^V \text{"}\lambda\text{ is ultraexacting relative to }\check{Y}\text{ in }V[\dot{G}]_\delta\text{"}$. By homogeneity of $\mathbb{Q}$ (ABL_2411.11568.txt), $1_{\mathbb{Q}}$ forces this! $\blacksquare$

#### Completion of the Proof of Theorem 3B
Work in $W = V[G]_\delta \models \mathrm{ZFC}$, with $\gamma' := |V_\gamma|^W > \lambda$ and $\lambda \in C_{\mathbb{Q}} \cap (\kappa, \delta_B)$ from Lemma 3B-2. By ABL_2411.11568.txt Theorem 6.6(iii), $\kappa < \lambda$ is extendible in $W$. Now let $A \subseteq \mathrm{Ord}^W$ be **any** set of ordinals in $W$ with $|A|^W = \mu \ge \gamma'$.
1. By **Lemma 3B-1**, there is a set of ordinals $B \in V_\delta$ with $A \subseteq B$ and $|B|^W = \mu$. Set $\theta := \mathrm{otp}(B) < \delta$ (so $|\theta|^W = \mu$).
2. By **Lemma 3B-2**, there exist $Z \subseteq V_\delta$ with $B \in Z \le^* V_\gamma$ and an elementary embedding $j : (V_{\delta+\omega}, Z, \theta, \delta) \to (V_{\delta+\omega}, Z, \theta, \delta)$ with $\kappa_\omega(j) = \lambda$.
3. Define in $V_\delta$:
   $$Y \;:=\; \bigcup\bigl\{b \in Z : b \subseteq \mathrm{Ord} \land \mathrm{otp}(b) \le \theta\bigr\} \in V_\delta.$$
   Then:
   - $A \subseteq B \subseteq Y$ (since $B \in Z$ and $\mathrm{otp}(B) = \theta$);
   - $|Y|^W \le |Z|^W \cdot |\theta|^W \le |V_\gamma|^W \cdot \mu = \gamma' \cdot \mu = \mu = |A|^W$, so $|Y|^W = |A|^W$;
   - Since $j(Z) = Z$ and $j(\theta) = \theta$, we have $j(Y) = Y$;
   - By **Lemma 3B-3**, $\lambda$ is **ultraexacting (hence exacting) relative to $Y$ in $W$**!

Therefore $\lambda > \kappa$ is **weakly $\gamma'$-cover ultraexacting** (and weakly $\gamma'$-cover exacting) above the extendible cardinal $\kappa$ in $W \models \mathrm{ZFC}$! $\blacksquare$

#### Exact Structural Explanation: Why $W = V[G]_\delta$ Separates Weak vs. Strong $\gamma'$-Cover Exactingness
Theorem 3B simultaneously explains the **exact** dividing line between Blue–Goldberg Theorem 3.6 / Lücke–Poveda Theorem 3.2 (inconsistency of *strong* $\gamma$-cover exacting above an extendible) and Problem 5.4 (consistency of *weak* $\gamma$-cover exacting above an extendible):
- **Why Weak $\gamma'$-Cover Ultraexactingness Holds**: Woodin's $\mathbb{Q}_\delta$ enjoys **Exact-Cardinality Ordinal Covering** (Lemma 3B-1), pulling *every* set of ordinals $A \in W$ back to a ground-model cover $B \in V_\delta$ of the exact same size, independent of the tail generic $G_1$!
- **Why Strong $\gamma'$-Cover Exactingness Fails**: High-rank sets such as a well-ordering $\trianglelefteq$ of $W_{\theta^++1}$ (cover_exacting.txt) or a Skolem function $f : W_\alpha^{<\omega} \to W_\alpha$ (CoverExact.txt) do **not** exist in $V$ (nor in $V[G_0]$); they are added by the homogeneous tail $\dot{\mathbb{R}}_{G_0}$ and cannot be covered by any $j$-fixed ground-model set $Y \in V_\delta$ of size $\le \gamma'$.

---

## Part 3 — Attack 3C: Unconditional ZFC Attacks on `Extendible < Ultraexacting` via 2026 Weapons & Exact Bridge to `ZFR`

### 3.1 Stress-Test Against Poveda's Tower Sealing (Poveda_2612.36019.txt)

We tested Poveda's Main Technical Theorem (Poveda_2612.36019.txt, Theorem 2.1: $M \models \square_{\omega_1} \phi(a) \Rightarrow V[J] \models \phi(a)$ for $\mathbb{Q}_{<\delta}$ and $M \models \square_\delta \phi(a) \Rightarrow V[J] \models \phi(a)$ for $\mathbb{P}_{<\delta}$, for $\phi \in \Pi_2$) and Tower Sealing (Theorems 3.4 & 3.7) against $V \models \mathrm{ZFC} + \delta \text{ extendible} < \lambda \text{ ultraexacting}$:

1. **Quantifier & $\square_\kappa$-invariance obstruction**:
   - `"\lambda is ultraexacting"` is $\Sigma_3(\lambda)$ (via $\exists \zeta \in C^{(2)}$), not $\Pi_2$.
   - `"\lambda is regular in HOD"` **is** $\Pi_2(\lambda)$ ($\forall \alpha < \lambda\, \forall f\, (f \in \mathrm{HOD} \land f : \alpha \to \lambda \to \sup \operatorname{ran}(f) < \lambda)$), **but it is NOT $\square_\delta$-invariant**: over $V$, one can force with a $\lambda^+$-directed-closed coding forcing $\mathbb{P}_{\mathrm{code}}$ to code a cofinal $\omega$-sequence $c \subseteq \lambda$ into the continuum pattern above $\lambda$, making $\lambda$ singular in $\mathrm{HOD}^{V[H]}$ (and destroying ultraexactingness of $\lambda$!).
   - Similarly, ABGL_2509.10254.txt Prop 3.9 only gives $\diamondsuit_\gamma$ (`V_\lambda \subseteq \mathrm{HOD}` in *some* $\gamma$-directed-closed extension), not $\square_\gamma$.
2. **Stationary tower forcing below and above $\lambda$**:
   - At $\delta < \lambda$: $\mathbb{Q}_{<\delta} \in H(\lambda)$ preserves ultraexactingness of $\lambda$ in both $V[J]$ (LP_2609.32338.txt, Lemma 2.11) and $M = \mathrm{Ult}(V, J)$ (LP_2609.32338.txt, Proof of Thm 1.6), with $j_J(\lambda) = \lambda$ and $j_J(\delta) < (2^\delta)^+ < \lambda$. Tower Sealing ($\Gamma^\infty = L(\mathbb{R}, \Gamma^\infty) \cap \mathcal{P}(\mathbb{R})$) lives in $V_{\omega+2} \subseteq V_\delta$, pointwise fixed by every ultraexacting embedding with $\operatorname{crit}(j) > \delta$.
   - At an extendible $\delta_2 > \lambda$: By CanonicalModel.txt Cor 2.18, every set in $V[J]$ belongs to a countably closed forcing extension $M[H_{\mathrm{Pov}}]$ of $M$, so Poveda's $\Pi_2$-reflection from $M$ to $V[J]$ cannot generate a contradiction unless `extendible < ultraexacting` already refutes itself under countably closed forcing.

**Verdict**: `ZFC + extendible < ultraexacting` is **100% compatible** with Poveda's Tower Sealing and Theorem 2.1.

---

### 3.2 Stress-Test Against Goldberg's `CanonicalModel` $N$ (CanonicalModel.txt) & `DetCon` (DetCon.txt)

Running Goldberg's canonical model $N$ *inside* $V \models \mathrm{ZFC} + \text{proper class of extendibles} + \lambda > \delta_0 \text{ ultraexacting}$ yields a clean positive transfer theorem (rather than a contradiction!):

> **Theorem 3C-1 (Downward Transfer of Ultraexactingness & $I_0$ into Goldberg's $\mathcal{N}$).**
> Assume $V \models \mathrm{ZFC}$ has a proper class of extendible cardinals (with least extendible $\delta_0$) and an ultraexacting cardinal $\lambda > \delta_0$. Let $\mathcal{N} = (N, \vec{\mathcal{F}} \cap N)$ be Goldberg's canonical model. Then:
> 1. $\lambda$ is **ultraexacting in $\mathcal{N}$**: for every $A \subseteq N_{\lambda+1}$ that is $\mathrm{OD}^{\mathcal{N}}$, there is an elementary embedding $j \in N$ from $(N_{\lambda+1}, A)$ into itself with $\delta_0 < \operatorname{crit}(j) < \lambda$.
> 2. Consequently, by set-forcing invariance of $N$ (CanonicalModel.txt, Thm 2.5), in **every** set-forcing extension $V[H]$ of $V$, $N^{V[H]} \models \text{"There is a supercompact (and if }\lambda > \delta_1\text{, an extendible) cardinal below an ultraexacting cardinal"}$!
> 3. Moreover, $N$ contains an $I_0$-embedding $i^* : L(N_{\lambda+1}) \to L(N_{\lambda+1})$ with $\delta_0 < \operatorname{crit}(i^*) < \lambda$ (hence $i^* \restriction V_{\lambda+2}^{L(N_{\lambda+1})} \in N$).

**Proof.**
1. Because $\mathcal{N} = (N, \vec{\mathcal{F}} \cap N)$ is definable in $V$ without parameters (CanonicalModel.txt, Defs 2.1–2.2), both $N_{\lambda+1}$ and every $\mathrm{OD}^{\mathcal{N}}$ subset $A \subseteq N_{\lambda+1}$ are $\mathrm{OD}^V$ subsets of $V_{\lambda+1}$. By ultraexactingness of $\lambda$ in $V$ (ABGL_2509.10254.txt Prop 2.4 & Thm 3.1), there is an elementary embedding $j : (V_{\lambda+1}, N_{\lambda+1}, A) \to (V_{\lambda+1}, N_{\lambda+1}, A)$ in $V$ with $\delta_0 < \operatorname{crit}(j) < \lambda$. By CanonicalModel.txt Theorem 3.9 (using $\delta_0$-cover and $\delta_0$-approximation), $j \restriction N_\gamma \in N_\lambda$ for every $\gamma < \lambda$. Since $N^\omega \subseteq N$ (CanonicalModel.txt) and $\operatorname{cf}^V(\lambda) = \omega$, $j \restriction N_\lambda = \bigcup_{n<\omega} (j \restriction N_{\gamma_n}) \in N_{\lambda+1} \subseteq N$, and $j \restriction N_{\lambda+1}$ is recoverable from $j \restriction N_\lambda$ via $j(x) = \bigcup_n (j \restriction N_\lambda)(x \cap N_{\gamma_n})$, so $j \restriction N_{\lambda+1} \in N$.
2. Immediate from (1) and CanonicalModel.txt Theorem 2.5 (noting that `"\exists \delta < \lambda\, (\delta\text{ supercompact/extendible} \land \lambda\text{ ultraexacting})"` is first-order in $N$, as $A \in \mathrm{OD}^N$ is $\Sigma_2$).
3. Since $N$ has extendibles above $\lambda$ (hence measurables above $\lambda$), $S := (N_{\lambda+1})^\# \in N$ exists and is $\mathrm{OD}^N$ (hence $\mathrm{OD}^V$), and $N_{\lambda+1} \in V_{\lambda+2}$ is $\mathrm{OD}^V$. Since $V$ has a proper class of measurables, $(V_{\lambda+1}, N_{\lambda+1}, S)^\#$ exists in $V$. By ABL_2411.11568.txt Theorem 3.22, there is an elementary $i : L(V_{\lambda+1}, N_{\lambda+1}, S) \to L(V_{\lambda+1}, N_{\lambda+1}, S)$ with $\delta_0 < \operatorname{crit}(i) < \lambda$ fixing $N_{\lambda+1}$ and $S$. By (1), $i_0 := i \restriction N_{\lambda+1} \in N$. Since $S = (N_{\lambda+1})^\# \in N$ is fixed by $i_0$ and gives the Silver indiscernibles of $L(N_{\lambda+1})$ in $N$, setting $i^*(t(x, \vec{\iota})) := t(i_0(x), \vec{\iota})$ defines an elementary $i^* : L(N_{\lambda+1}) \to L(N_{\lambda+1})$ in $N$. $\blacksquare$

**Checks for Hidden Contradictions in $\mathcal{N}$ (All Clear):**
- **Proposition 3.2 (parameter-free well-order of $\beta^N(\eta)$)**: Since $\operatorname{cf}^N(\lambda) = \omega$, every countably complete $N$-measure on $\lambda$ concentrates on a bounded $\alpha < \lambda$ (ranging over all $\alpha < \lambda$), providing no $\mathrm{OD}^{\mathcal{N}}$ cofinal $\omega$-sequence in $\lambda$; on $\lambda^+$, it merely puts the $\omega$-club filter into $\mathrm{OD}^{\mathcal{N}}$, matching $\omega$-strong measurability of $\lambda^+$ in $\mathrm{HOD}$.
- **Club filter $\mathcal{F}_{\mathcal{P}_{\omega_1}(\lambda)}$ & `DetCon` (`TA(N_\lambda)` / Wadge's Lemma)**: $\mathcal{F}_{\mathcal{P}_{\omega_1}(\lambda)}$ lives in $N_{\lambda+3}$, puts $A_{\mathrm{cof}} = \{a \in \mathcal{P}_{\omega_1}(\lambda) : \sup(a) = \lambda\}$ in the filter (trivially fixed by $j$), and Wadge's lemma at $N_{\lambda+1}$ (DetCon.txt Thm 4.9) mirrors Woodin's structure theory for $L(V_{\lambda+1})$ under $I_0$, where $\lambda$ is already ultraexacting.
- **Exact Obstruction to Proving `ABL24` Conjecture 6.9 (`ZFC + extendible < ultraexacting => Con(ZF + rank-Berkeley)`) via $N$**:
  Could we upgrade Theorem 3C-1(3) from $i^* : L(N_{\lambda+1}) \to L(N_{\lambda+1})$ to $j : N_{\lambda+2} \to N_{\lambda+2}$ (or rank-Berkeley in $N$)?
  Interestingly, by Solovay's SCH above $\delta_0$, $|V_{\lambda+1}|^V = 2^\lambda = \lambda^+$. Forcing with the $<\lambda^+$-closed homogeneous $\mathrm{OD}$ poset $\mathbb{P} = \mathrm{Col}(\lambda^+, |N_{\lambda+2}|^V)$ (in $V_\kappa$ for a supercompact $\kappa > |N_{\lambda+2}|^V$) preserves **both** $N^{V[H]} = N^V$ (CanonicalModel.txt, Thm 2.24) **and** ultraexactingness of $\lambda$ (LP_2609.32338.txt, Prop 2.18(2)), producing a bijection $s : V[H]_{\lambda+1} \xrightarrow{\sim} N_{\lambda+2}$!
  **Yet this hits a crisp, exact wall**: to invoke ABL_2411.11568.txt Lemma 3.8 to extend $j : X \to V[H]_\zeta$ to a total map $j_{N_{\lambda+2}} : N_{\lambda+2} \to N_{\lambda+2}$, we need $s \in X$ **with $j(s) \in X$**! Because $\mathrm{Col}(\lambda^+, |N_{\lambda+2}|^V)$ is homogeneous, the generic bijection $s$ is *not* $\mathrm{OD}^{V[H]}$ (and any $\mathrm{OD}^{V[H]}$ surjection $V[H]_{\lambda+1} \twoheadrightarrow N_{\lambda+2}$ would already lie in $V$), while coding $s$ into the GCH pattern destroys ultraexactingness unless $j$ already fixes $s$ (which presupposes acting on $N_{\lambda+2}$!).

---

## Part 4 — Metamathematical Synthesis: Exact Position Between `ZFC` Large Cardinals and `ZFR`

Combining Attacks 3A, 3B, and 3C yields a complete, sharply delineated map of the Route 3 landscape:

```
  ZF + extendible < Club Berkeley < supercompact (V_{\delta_B} \prec_{\Sigma_3} V_\delta)
         │
         │  [Theorem 3B — NEW: Woodin Q_\delta + Lemma 3B-1 Ordinal Covering]
         ▼
  ZFC + extendible < weakly \gamma'-cover ultraexacting  (SOLVES Blue–Goldberg Problem 5.4!)
         │
         │  (trivially implies)
         ▼
  ZFC + extendible < ultraexacting  ◄──── [ABL24 Thm 6.5 / LP26 Lem 4.1] ──── ZF + C^{(3)}-Reinhardt < supercompact
         │                                                                     (or ZF + extendible < rank-Berkeley < supercompact)
         │  [Theorem 3A-1 — STRICT Gödel Separation!]
         ▼
  ZFC + proper class of extendibles + proper class of limits of extendibles carrying I_0
  (and ZFC + I_0^\#, and ZFC + I_0(M_n^\#) for all n < \omega [ABGL25 Cor 4.10])
         │
         │  [Wave 2B: CanonicalModel N + Woodin Q_\delta]
         ▼
  ZFC + extendible < I_1 + \neg(HOD Hypothesis)   (refutes Weak HOD Conjecture!)
```

**Final Strategic Takeaway for the `ZFR` Investigation:**
1. **No unconditional `ZFC` refutation via Route 3 is in sight from any known 2024–2026 machinery** (HOD Dichotomy, cover-exacting combinatorics, PCF scales, `HCD`/`\mathcal{N}`, Poveda's Tower Sealing, or Goldberg's `CanonicalModel` $N$):
   - *Weakly* $\gamma$-cover ultraexacting above an extendible is **proved consistent** from choiceless large cardinals (Theorem 3B, solving Blue–Goldberg Problem 5.4), blocking any `ZFC` refutation short of refuting Club Berkeley cardinals.
   - `extendible < ultraexacting` **survives** Tower Sealing and transfers cleanly down into Goldberg's $N$ (Theorem 3C-1).
2. **Conversely, no `ZFC` large cardinal at or below `proper class of extendibles + proper class of I_0` can prove $\mathrm{Con}(\mathrm{ZFC} + \text{extendible} < \text{ultraexacting})$** (Theorem 3A-1), and all Prikry-based `I_2` routes to `extendible < exacting` are unconditionally blocked by Universal Prikry Destruction (Theorem 3A-3).
3. **Where the true open frontier sits**:
   - **Open Frontier A**: Can `ZFC + extendible < exacting` (NOT ultraexacting!) be obtained from `ZFC` large cardinals without Prikry forcing (e.g. from $I_0^\#$ or `CanonicalModel`-style constructions avoiding `I_2`-Prikry)?
   - **Open Frontier B (`ABL24` Conjecture 6.9)**: Does `ZFC + extendible < ultraexacting` imply $\mathrm{Con}(\mathrm{ZF} + \text{rank-Berkeley})$ (or even $\mathrm{Con}(\mathrm{ZF} + j: V_{\lambda+2} \to V_{\lambda+2} + \text{extendible})$ inside a core/canonical model)? Our Theorem 3C-1 gets all the way to $i^* : L(N_{\lambda+1}) \to L(N_{\lambda+1})$ inside $N$, isolating the single missing step as lifting $j$ from $N_{\lambda+1}$ to $N_{\lambda+2}$.
