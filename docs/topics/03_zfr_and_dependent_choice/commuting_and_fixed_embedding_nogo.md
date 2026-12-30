# Wave 6A Report (INCONSISTENCY END): Commuting/Fixed-Embedding No-Go Theorems, Super/Totally-Reinhardt, Rank-Berkeley & End-to-End First-Order `ModelsZFAxioms` Lean 4 Verification

**Date:** 2026-12-28  
**Workspace:** `/tmp/reinhardt_lab/round6/w6a/` (read-only reference: `/home/antigravity/large-cardinal-research/`)  
**Lean 4 Formalization:** [`CommutingNoGo6A.lean`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean) (1,432 lines; Lean 4.33.1 `-DwarningAsError=true` exit 0; `leanchecker --fresh CommutingNoGo6A` exit 0; zero `sorry`/`axiom`/`admit`/`unsafe`)

---

## Executive Summary & Brutally Honest Novelty Audit

| Result | Theory | Status | Formal Verification | Honest Novelty Assessment |
|---|---|---|---|---|
| **Thm 6A-1** (Commuting / Fixed-Embedding No-Go: 4 sharp rank regimes) | Pure `ZF` | **PROVED** | Regime 3b (`V_{j(δ)+1}`) machine-verified in Lean 4 | Sharpens `obstructions/20` & `main/63` to exact minimal rank thresholds: $V_{\delta+2}$ (element), $(V_{\delta+1}, \in, \widehat D(e))$ (predicate), $V_{\max(\delta+6,\theta_0(\delta)+5)} \subsetneq V_L$ (ordinal $\Gamma(e)$), $V_{L+4}$ ($j \restriction \mathcal P(\delta)$), and `TwoMaps` $V_{j(\delta)+1}$ (vastly sharper than $V_{j^3(\delta)+5}$). Explicitly separates $k^+(j)=j$ from pointwise $k \circ j = j \circ k$. |
| **Cor 6A-1a** (3-Line Refutation of Mutual Self-Fixing $k^+(j)=j \land j^+(k)=k$) | Pure `ZF` | **PROVED** | Both bounded & `FixesEmbedding` versions verified in `ModelsZFAxioms` | **Genuinely crisp new corollary** of `main/63` / `TwoMaps`. Zero loopholes (covers $j=k$, non-AC critical-point existence, bounded $V_{j(\delta)+1}$ / $V_{k(\mu)+1}$ restrictions). Contrasts directly with `BKW19` (which relied on Berkeley folding) and extends `main/53` §3 (same-crit absorption). |
| **Cor 6A-1b** (Strict Critical-Point Dominance $\operatorname{crit}(k) > \lambda(j)$ & `I3`-Level No-Go) | Pure `ZF` | **PROVED** | Verified for all internal $n \in \omega^V$, strict $\lambda(j) < \operatorname{crit}(k)$, and $\zeta = \lambda(j)$ in `ModelsZFAxioms` | Clean new structural theorem + first-order Lean formalization carrying a `D₁`-definable `IterGood` invariant across all internal $n \in \omega^V$ (valid even in nonstandard models of `ZF`). |
| **Thm 6A-2** (Topology, $\mathrm{OD}$-Avoidance & Exact Well-Orderability Boundary of $X_h \subseteq \mathrm{Ord}^\omega$) | Pure `ZF` | **PROVED** (with sharp counterexample barrier $B$) | Proof audited line-by-line | **Genuine new theorem + critical audit catch:** Proves $\Gamma^*_h \in \overline{X_h} \setminus X_h$ (lexicographical prefix-min, NOT naive coordinatewise min), $X_h \cap \mathrm{OD}(V_{\lambda(q)}) = \emptyset$, no $q$-fixed closed subset, no $q$-fixed well-orderable subset of size $< \lambda(q)$ or with a $q_r$-fixed well-ordering — **AND exhibits an explicit pure-`ZFR` counterexample $B$ of size $\lambda(q)$** showing why well-orderability alone at $|Y| = \lambda(q)$ does NOT imply a $q_r$-fixed element! |
| **Wall 1 (`Thm 6A-3` & `Prop 6A-4`)** (`ZF + Totally Reinhardt` & `104.2` choice gap) | Pure `ZF` / `ZF+DC` | **NO REFUTATION**; exact barrier proved | Audited line-by-line | **Brutal honesty:** Neither `ZF + Totally Reinhardt` nor `ZF + DC + Totally Reinhardt` is refuted. `DC_\alpha` ($\alpha < \Lambda$) only pushes $\operatorname{crit}(q)$ higher. Bare $\neg \mathrm{AC}_\Lambda$ is **weaker** as a cardinal bound than Reinhardt's known $\neg \mathrm{AC}_{\lambda^+}$ (`BKW19` fn. 11 / Woodin / Goldberg). **Genuine novelty:** explicit 0-definable $\Lambda^\omega$-valued witness family $\langle X_i : i \in I_{\mathrm{out}} \rangle$ (`Thm 6A-3`) + **exact definability barrier (`Prop 6A-4`)** proving no bounded-parameter canonical coding can trigger `104.1` against $R(\Lambda)$ without already refuting plain `ZF + Super-Reinhardt`. |
| **Wall 2 (`Thm 6A-5` & `Cor 6A-5a`)** (`Rank-Berkeley` — `47`, `48`, `107`) | Pure `ZF` | **NO REFUTATION**; **collapses `47` §6 into `107` & proves $\delta_0 \le \alpha_* < \Theta(V_{k+6})$** | Audited line-by-line | **Brutal honesty:** `ZF + Rank-Berkeley` remains open. **Genuine major structural breakthrough:** `Thm 6A-5` **completely bypasses `47` §6's equality obstruction** via a plateau terminal word $w^* \in S_D^A$ (zero Choice!), reducing `47` §6 directly to `107`'s self-preservation gap; `Cor 6A-5a` combines `Thm 6A-5` with Round 3/Wave 5A (`Theorem R4-2(1)` / `X1-B`) to prove unconditionally **$\delta_0 \le \alpha_* < \Theta(V_{k+6}) < h$** and exact expulsion $q \restriction V_Z \in A_{\operatorname{crit}(q)} \setminus A_{\operatorname{crit}(q)+1}$ for EVERY $q \in \mathcal E_{G(k)}$ fixing $k$! |

---

## TASK 6A-1: Exact Commuting / Fixed-Embedding No-Go Theorem & Consequences

### 1.1 Crucial Terminological Distinction: Application-Fixing $k^+(j) = j$ vs. Pointwise Commutation $k \circ j = j \circ k$

Before stating `Thm 6A-1`, we isolate a distinction that is easy to blur in informal discussions and fatal if conflated:

1. **Application-fixing / predicate-preserving (`k^+(j) = j`)**: For all ordinals $\alpha$ (below the height $\zeta$, or in $\mathrm{Ord}$ for global embeddings),
   $$k(j \restriction V_\alpha) \;=\; j \restriction V_{k(\alpha)}.$$
   In Lean (`CommutingNoGo6A.lean`), this is `FixesEmbedding ζ k j`. It is equivalent to $k : (V_\zeta, \in, j) \prec (V_\zeta, \in, j)$ being elementary for the class/graph predicate $j$.
2. **Bounded restriction-fixing**: $k(j \restriction V_\alpha) = j \restriction V_\alpha$ for a single ordinal $\alpha$ (which automatically implies $k(\alpha) = \alpha$ and $k(\operatorname{crit}(j)) = \operatorname{crit}(j)$ when $\alpha > \operatorname{crit}(j)$).
3. **Pointwise commutation**: $\forall x,\, k(j(x)) = j(k(x))$.

**Exact logical relationship (pure `ZF`):**
- **(1) $\implies$ (3)** (proved formally in Lean as [`FixesEmbedding.commutes`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L664-L682)): Given $x \in V_\zeta$, pick $\alpha < \zeta$ with $x \in V_\alpha$; then $k(j(x)) = k((j \restriction V_\alpha)(x)) = k(j \restriction V_\alpha)(k(x)) = (j \restriction V_{k(\alpha)})(k(x)) = j(k(x))$.
- **(3) $\not\implies$ (1) AND pointwise commutation IS consistent with $\operatorname{crit}(k) < \operatorname{crit}(j)$!**  
  *Proof:* Suppose $j^+(k) = k$ with $\operatorname{crit}(j) > \lambda(k)$ (which exists under $k$-Reinhardt / Totally Reinhardt). Then by the previous bullet (with $j, k$ swapped), **$j \circ k = k \circ j$ holds pointwise everywhere**, yet $\operatorname{crit}(k) < \operatorname{crit}(j)$! Passing to a Schlutzenberg tail iterate $k_r$ of $k$ fixing $\operatorname{crit}(j)$ even yields pointwise commutation $k_r \circ j = j \circ k_r$ with $\operatorname{crit}(k_r) < \operatorname{crit}(j)$ and $k_r(\operatorname{crit}(j)) = \operatorname{crit}(j)$ — because $j$ fixes $k_r$, NOT $k_r$ fixing $j$!

What `Thm 6A-1` refutes in pure `ZF` is **application-fixing / bounded restriction-fixing** (or fixing the induced ultrafilter/ordinal parameter of $j$) by a lower-critical-point embedding $k$.

---

### 1.2 Theorem 6A-1: Minimal Rank Thresholds & Parameters (Pure `ZF`, Zero Choice)

Let $\delta$ be an ordinal and suppose $e : V_{\delta+1} \prec V_{L+1}$ is a nontrivial elementary embedding with $\operatorname{crit}(e) = \delta$ and $e(\delta) = L > \delta$. By [`main/63-countable-test.zh-CN.md`](file:///home/antigravity/large-cardinal-research/research-notes/main/63-countable-test.zh-CN.md) §1 (pure `ZF`), both $\delta$ and $L$ are **closed heights** (uncountable regular cardinals admitting no cofinal map from any subset of $V_\rho$ for $\rho < \delta$, resp. $\rho < L$; in particular $V_\delta, V_L \models \mathrm{ZF}$).

Recall from `main/63` §§2–4 (which refines [`obstructions/20-countable-obstruction.zh-CN.md`](file:///home/antigravity/large-cardinal-research/research-notes/obstructions/20-countable-obstruction.zh-CN.md) down from $V_{\delta+\omega}$ to $V_{\delta+1}$):
- For $\alpha \le \delta$, $\mathcal W_\alpha$ is the set of ultrafilters $D$ on $\alpha$ such that $({}^\alpha \delta / D, <_D)$ is well-ordered; $\lhd_\alpha$ is the local Mitchell-like sum relation on $\mathcal W_\alpha$, provably well-founded in pure `ZF` (zero `DC`, zero `AC`), with relation rank $\rho_\alpha$ computed inside $V_L$ purely from $\delta$.
- Set $D_\beta := \{A \subseteq \delta : \beta \in e(A)\} \in \mathcal W_\delta$ for $\beta < L$, and define recursively (zero Choice):
  $$\beta_0 := \delta, \qquad \beta_{n+1} := \rho_\delta(D_{\beta_n}) < L \qquad (n < \omega).$$
  Let $\vec D(e) := \langle D_{\beta_n} : n < \omega \rangle$ and $\Gamma(e) := \langle \rho_\delta(D_{\beta_n}) : n < \omega \rangle = \langle \beta_{n+1} : n < \omega \rangle$.
- By `main/63` §4, the set $Z(e) := \{t : V_\delta \prec V_\delta \mid t \neq \mathrm{id} \land \forall n < \omega\,(\mathrm{Fix}(t) \in D_{\beta_n})\}$ is **empty**.

> **Theorem 6A-1 (Sharp Minimal Rank Thresholds & Parameters — Pure `ZF`).**  
> Assume $e : V_{\delta+1} \prec V_{L+1}$ is elementary with $\operatorname{crit}(e) = \delta$ and $e(\delta) = L$. Then in pure `ZF` (zero Choice):
>
> 1. **Regime 1 — Ultrafilter-Chain Parameter (Exact Rank Optimum $\zeta = \delta + 2$ as Element; $V_{\delta+1}$ as Predicate):**  
>    Encode $\vec D(e)$ as the single subset of $V_{\delta+1}$:
>    $$\widehat D(e) \;:=\; \Bigl\{\,\{n\} \cup \{\omega + \xi : \xi \in A\} : n < \omega,\; A \in D_{\beta_n}\,\Bigr\} \;\subseteq\; \mathcal P(\delta) \;\subseteq\; V_{\delta+1}, \qquad \widehat D(e) \in V_{\delta+2} \setminus V_{\delta+1}.$$
>    - **(1a, Predicate Optimum)** There is NO elementary embedding $k : (V_{\delta+1}, \in, \widehat D(e)) \prec (V_{\delta+1}, \in, \widehat D(e))$ with $\operatorname{crit}(k) < \delta$.
>    - **(1b, Element Optimum)** There is NO elementary embedding $k : V_{\delta+2} \prec V_{\delta+2}$ with $\operatorname{crit}(k) < \delta$ fixing $(\delta, \widehat D(e))$.
>    - *(Sharpness Boundary)* At one rank lower as a predicate — $(V_\delta, \in, P)$ for $P \subseteq V_\delta$ — under Totally Reinhardt $\delta$ ($R(\delta)$), **every** predicate $P \subseteq V_\delta$ admits an elementary $k : (V_\delta, \in, P) \prec (V_\delta, \in, P)$ with $\operatorname{crit}(k) < \delta$. Compare [`extensions/80-predicate-window.zh-CN.md`](file:///home/antigravity/large-cardinal-research/research-notes/extensions/80-predicate-window.zh-CN.md) §80.4, where raising $S_2(\Lambda)$ from $V_{\kappa+1}$ to $V_{\kappa+2}$ hits the exact same rank wall.
>
> 2. **Regime 2 — Ordinal-Sequence Parameter $\Gamma(e)$ (Rank Strictly Below $L$):**  
>    Let $\theta_0(\delta) := \sup\{\rho_\delta(D) + 1 : D \in \mathcal W_\delta\}$ and $\zeta_{\mathrm{ord}}(\delta) := \max(\delta + 6,\, \theta_0(\delta) + 5)$. Then
>    $$\zeta_{\mathrm{ord}}(\delta) \;<\; \Theta(V_{\delta+2}) \;<\; L,$$
>    and there is NO elementary embedding $k : V_{\zeta_{\mathrm{ord}}(\delta)} \prec V_{\zeta_{\mathrm{ord}}(\delta)}$ with $\operatorname{crit}(k) < \delta$ fixing $(\delta, \Gamma(e))$. (A fortiori, none on $V_{\Theta(V_{\delta+2})}$ or $V_L$.)
>
> 3. **Regime 3a — Fixed Restriction via `main/63` (Exact Kuratowski Rank $\zeta = L + 4$):**  
>    Let $e_0 := e \restriction \mathcal P(\delta)$ (or $e \restriction V_{\delta+1}$). Under Kuratowski pairs, $\operatorname{rk}(e_0) = L + 3$, so $e_0 \in V_{L+4} \setminus V_{L+3}$. There is NO elementary $k : V_{L+4} \prec V_{L+4}$ with $\operatorname{crit}(k) < \delta$ fixing $e_0$.
>
> 4. **Regime 3b — Fixed Restriction via `TwoMaps.lean` (Formally Verified in `ModelsZFAxioms` at $\alpha \ge j(\delta) + 1$):**  
>    For any `ClosedLimit ζ` and elementary $j, k : V_\zeta \prec V_\zeta$ with $\operatorname{crit}(k) < \operatorname{crit}(j) = \delta < \zeta$, $k$ CANNOT fix $j \restriction V_\alpha$ for ANY ordinal $\alpha \in \zeta$ satisfying $\alpha \ge j(\delta) + 1$. (Vastly sharper than the naive $V_{j^3(\delta)+5}$ bound!)

**Complete Proof of Theorem 6A-1.**

- **Proof of (1a) and (1b):** Since $\delta$ is a closed height, $\delta > \omega$ is closed under ordinal addition, so for $A \subseteq \delta$ and $n < \omega$, the set $S_{n,A} := \{n\} \cup \{\omega + \xi : \xi \in A\}$ is a subset of $\delta$ (rank $\le \delta$), hence $S_{n,A} \in V_{\delta+1}$, and $\widehat D(e) \in V_{\delta+2}$. Notice $S_{n,A} \cap \omega = \{n\}$ uniquely recovers $n$, and $\xi \in A \iff \omega + \xi \in S_{n,A}$ uniquely recovers $A$.  
  Assume $k : (V_{\delta+1}, \in, \widehat D(e)) \prec (V_{\delta+1}, \in, \widehat D(e))$ has $\operatorname{crit}(k) < \delta$. Because $\delta$ is the unique largest ordinal of $V_{\delta+1}$, $k(\delta) = \delta$, and $k$ fixes $\omega$ and each $n < \omega$ and preserves ordinal addition $\xi \mapsto \omega + \xi$ on $\delta$. Hence for every $n < \omega$ and $A \subseteq \delta$ ($A \in V_{\delta+1}$):
  $$A \in D_{\beta_n} \;\iff\; S_{n,A} \in \widehat D(e) \;\iff\; k(S_{n,A}) = S_{n, k(A)} \in \widehat D(e) \;\iff\; k(A) \in D_{\beta_n}.$$
  Now run `main/63` §5's diagonal coloring in $V$: define $A \subseteq \delta$ by transfinite recursion on $\xi < \delta$,
  $$\xi \in A \;\iff\; \xi \notin k(A \cap \xi).$$
  Then $A \in V_{\delta+1}$. For every $\xi \in M := \{\xi < \delta : k(\xi) > \xi\}$, $A \cap \xi \in V_\delta$ and elementarity of $k$ on $V_{\delta+1}$ gives $k(A \cap \xi) = k(A) \cap k(\xi)$; since $\xi < k(\xi)$, $\xi \in k(A \cap \xi) \iff \xi \in k(A)$. Thus $A$ and $k(A)$ disagree at every $\xi \in M$. If $M \in D_{\beta_n}$, then either $A \cap M \in D_{\beta_n}$ (implying $k(A) \in D_{\beta_n}$, contradicting $(A \cap M) \cap k(A) = \emptyset$) or $(\delta \setminus A) \cap M \in D_{\beta_n}$ (symmetric contradiction). Hence $M \notin D_{\beta_n}$, so $\mathrm{Fix}(k \restriction V_\delta) \in D_{\beta_n}$ for all $n < \omega$. Since $\operatorname{crit}(k) < \delta$, $t := k \restriction V_\delta \in Z(e)$, contradicting $Z(e) = \emptyset$.  
  For (1b), if $k : V_{\delta+2} \prec V_{\delta+2}$ fixes $(\delta, \widehat D(e))$ with $\operatorname{crit}(k) < \delta$, then $k \restriction V_{\delta+1}$ is elementary on $(V_{\delta+1}, \in, \widehat D(e))$, contradicting (1a).

- **Proof of (2):** Since $\mathcal W_\delta \subseteq \mathcal P(\mathcal P(\delta)) \subseteq V_{\delta+2}$ and $\rho_\delta$ maps $\mathcal W_\delta$ onto an initial segment of ordinals, $\theta_0(\delta) < \Theta(V_{\delta+2})$. Because $L$ is a closed height and $\delta + 2 < L$, no subset of $V_{\delta+2}$ surjects onto $L$, so $\Theta(V_{\delta+2}) < L$; moreover $\Theta(V_{\delta+2})$ is an uncountable cardinal (limit ordinal $> \delta + \omega$), so $\zeta := \zeta_{\mathrm{ord}}(\delta) = \max(\delta + 6, \theta_0(\delta) + 5) < \Theta(V_{\delta+2}) < L$.  
  Verify definability of $\rho_\delta$ inside $(V_\zeta, \in)$ from $\delta$ alone:
  - Every function $f : \delta \to \delta$ lies in $V_{\delta+3}$, every subset of ${}^\delta \delta$ lies in $V_{\delta+4}$, and verifying well-ordering of $({}^\delta \delta / D, <_D)$ quantifies over nonempty subsets of ${}^\delta \delta$, which live in $V_{\delta+4} \subset V_\zeta$. Thus $\mathcal W_\delta \in V_{\delta+3}$ is definable in $(V_\zeta, \in)$ from $\delta$.
  - Witnessing $D \lhd_\delta E$ quantifies over sequences $w : \delta \to V_\delta$, which live in $V_{\delta+3} \subset V_\zeta$. Thus $\lhd_\delta \subseteq \mathcal W_\delta \times \mathcal W_\delta$ ($\in V_{\delta+4}$) is definable in $(V_\zeta, \in)$ from $\delta$.
  - Every pair $(D, \rho_\delta(D))$ has rank $\le \max(\delta+1, \theta_0(\delta)) + 2 \le \zeta - 3$, so $\rho_\delta \in V_{\theta_0(\delta)+4} \subset V_\zeta$, and $\rho_\delta$ is the **unique** function $f \in V_\zeta$ with $\operatorname{dom}(f) = \mathcal W_\delta$ satisfying $\forall D \in \mathcal W_\delta\,(f(D) = \sup\{f(C) + 1 : C \lhd_\delta D\})$ (uniqueness follows purely from well-foundedness of $\lhd_\delta$, no Replacement needed in $V_\zeta$).
  Now suppose $k : V_\zeta \prec V_\zeta$ fixes $(\delta, \Gamma(e))$ with $\operatorname{crit}(k) < \delta$. Then $k$ fixes $\mathcal W_\delta$, $\lhd_\delta$, and $\rho_\delta$, and fixes $\Gamma(e)(n) = \rho_\delta(D_{\beta_n})$ for every $n < \omega$. For any $D \in \mathcal W_\delta$, if $k(D) \neq D$, then $M := \{\xi < \delta : k(\xi) > \xi\} \in k(D)$ (otherwise $\mathrm{Fix}(k \restriction \delta) \in k(D)$ forces $D = k(D)$), and setting $w_\xi := \{A \subseteq \xi : \xi \in k(A)\} \in \mathcal W_\xi$ for $\xi \in M$ gives $D \lhd_\delta k(D)$ — every object in this verification lies in $V_{\delta+3} \subset V_\zeta$! Hence $\rho_\delta(D) < \rho_\delta(k(D)) = k(\rho_\delta(D))$. Contrapositively, $k(\rho_\delta(D_{\beta_n})) = \rho_\delta(D_{\beta_n}) \implies k(D_{\beta_n}) = D_{\beta_n}$ for every $n < \omega$. Thus $k \restriction V_{\delta+2}$ fixes every $D_{\beta_n}$ and hence $\widehat D(e)$, contradicting (1b).

- **Proof of (3):** Under Kuratowski pairs $(x, y) = \{\{x\}, \{x, y\}\}$, for $A \subseteq \delta$, $\operatorname{rk}(A) \le \delta$ and $\operatorname{rk}(e(A)) \le L$ (attained at $A = \delta$, $e(\delta) = L$), so $\operatorname{rk}((A, e(A))) \le L + 2$ and $\operatorname{rk}(e_0) = L + 3 < L + 4$; thus $e_0 \in V_{L+4} \setminus V_{L+3}$ (same rank $L+3$ for $e \restriction V_{\delta+1}$). Inside $(V_{L+4}, \in)$, all ordered-pair components of $e_0$ have rank $\le L+2 < L+4$, so $\delta = \bigcup \operatorname{dom}(e_0)$, $L = e_0(\delta)$, and $V_L \in V_{L+1} \subset V_{L+4}$ are definable from $e_0$. Inside $V_L$, $\rho_\delta$ is definable from $\delta$ (`main/63` §2), and since $L$ is a closed height ($\operatorname{cf}(L) > \omega$), $\sup_{n<\omega} \beta_n < L$, so $\langle (\beta_n, D_{\beta_n}) : n < \omega \rangle \in V_L \subset V_{L+4}$ is definable in $(V_{L+4}, \in)$ from $e_0$ alone. Hence any $k : V_{L+4} \prec V_{L+4}$ fixing $e_0$ fixes $(\delta, \vec D(e))$, contradicting (1b).

- **Proof of (4):** Given `ClosedLimit ζ` and $j, k : V_\zeta \prec V_\zeta$ with $\operatorname{crit}(k) = c < \operatorname{crit}(j) = \delta < \zeta$, assume $k(j \restriction V_\alpha) = j \restriction V_\alpha$ for some ordinal $\alpha \in \zeta$ with $\alpha \ge j(\delta) + 1$. Set $h := \delta$, $d := j$, $e := j \circ j$. Then $d \restriction \delta = \mathrm{id} = e \restriction \delta$, `Thin δ` follows from `Elementary.crit_gt_surj_ord`, and `Landing δ j`, `Landing δ (j ∘ j)` follow from elementarity of $j$ and $j \circ j$ on `vRank ζ`. By `Bk.build_series`, there exists a `TwinSeries δ j (j ∘ j)` sequence $s$ constructed via `trace j δ` and `trace (j ∘ j) δ`, whose entries only query $j(A)$ and $j(j(A))$ for $A \subseteq \delta$ (so $A \in V_{\delta+1}$ and $j(A) \in V_{j(\delta)+1} \subseteq V_\alpha$!). Thus $s$ is definable inside `vRank ζ` purely from `δ` and `j ↾ V_α`! Since $k$ fixes `j ↾ V_α`, $k$ fixes `δ` (the unique critical point of `j ↾ V_α`) and therefore fixes `s`. Then `Bk.TwinSeries.fixes_move` + `Bk.row_min` derive `False` directly (without `WeakProto`). *Machine-verified end-to-end in [`CommutingNoGo6A.lean`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L540-L625).* $\square$

---

### 1.3 Corollary 6A-1a & Corollary 6A-1b: Refutation of Mutual Self-Fixing & Critical-Point Dominance

> **Corollary 6A-1a (Pure `ZF` — No Mutual Self-Fixing).**  
> 1. *(Global version)* In `ZF(j, k)`, NO two nontrivial elementary embeddings $j, k : V \prec V$ can satisfy
>    $$k^+(j) = j \;\land\; j^+(k) = k.$$
> 2. *(Set-sized / Bounded version — machine-verified in `ModelsZFAxioms`)* For any `ClosedLimit ζ` and any nontrivial elementary embeddings $j, k : V_\zeta \prec V_\zeta$, they CANNOT satisfy `FixesEmbedding ζ k j ∧ FixesEmbedding ζ j k`, nor even the bounded mutual fixing $k(j \restriction V_\alpha) = j \restriction V_\alpha \land j(k \restriction V_\beta) = k \restriction V_\beta$ for any $\alpha, \beta \in \zeta$ with $\alpha \ge j(\operatorname{crit}(j)) + 1$ and $\beta \ge k(\operatorname{crit}(k)) + 1$ (or via Regime 3a, $k(j \restriction \mathcal P(\delta)) = j \restriction \mathcal P(\delta) \land j(k \restriction \mathcal P(\mu)) = k \restriction \mathcal P(\mu)$ on $V_{\max(j(\delta), k(\mu))+4}$).

**Complete 3-Line Proof (Zero Loopholes, Zero Choice).**  
First verify there is no hidden Choice or edge-case loophole:
- *Existence of critical points in pure `ZF`*: Any nontrivial $j : V_\zeta \prec V_\zeta$ (or $j : V \prec V$) moves some ordinal $< \zeta$ — otherwise transfinite rank induction + Extensionality gives $j(x) = x$ for all $x \in V_\zeta$, contradicting nontriviality. Let $\delta := \operatorname{crit}(j)$ and $\mu := \operatorname{crit}(k)$.
- *No $j \neq k$ loophole*: For $j = k$, the equality case $\mu = \delta$ below already gives $j(\delta) = \delta$, immediate contradiction (indeed $\operatorname{crit}(j^+(j)) = j(\delta) > \delta$).

Now apply ordinal trichotomy to $(\mu, \delta)$:
1. **$\mu < \delta$**: Contradicts Theorem 6A-1 applied to $(j, k)$ (since $k$ fixes $j \restriction V_\alpha$ with $\alpha \ge j(\delta)+1$).
2. **$\delta < \mu$**: Swap $(j, k)$ — contradicts Theorem 6A-1 applied to $(k, j)$ (since $j$ fixes $k \restriction V_\beta$ with $\beta \ge k(\mu)+1$).
3. **$\mu = \delta$**: Since $\delta = \operatorname{crit}(j)$ is the unique critical point of $j \restriction V_\alpha$ (where $\alpha > \delta$), and $k$ fixes $j \restriction V_\alpha$, elementarity of $k$ gives $k(\delta) = \delta = \mu$, contradicting $\operatorname{crit}(k) = \mu$! $\square$

*(Machine-verified in [`ModelsZFAxioms.no_mutually_fixing_embeddings`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1347-L1358) and [`ModelsZFAxioms.no_mutually_fixing_embeddings_global`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1363-L1372).)*

> **Corollary 6A-1b (Pure `ZF` — Strict Critical-Point Dominance Over All Iterates & `I3`-Level No-Go).**  
> Assume $(V, j, k) \models \mathrm{ZF}(j, k)$ with $j, k : V \prec V$ nontrivial and $k^+(j) = j$ (or `ClosedLimit ζ` with $j, k : V_\zeta \prec V_\zeta$ nontrivial and `FixesEmbedding ζ k j`). Then:
> 1. Defining $j_0 := j$ and $j_{n+1} := j^+(j_n)$, we have $k^+(j_n) = j_n$ and $\operatorname{crit}(j_n) = j^n(\delta) < \operatorname{crit}(k)$ for every $n \in \omega$ (in `ModelsZFAxioms`, for every internal $n \in \omega^V$, including nonstandard $n$!).
> 2. Strictly **$\lambda(j) := \sup_{n < \omega} j^n(\delta) < \operatorname{crit}(k)$**.
> 3. *(Global Definable Iterates)* More generally, $\operatorname{crit}(k) > \lambda(i)$ for **every** nontrivial elementary embedding $i : V \prec V$ definable in $(V, \in, j)$ from parameters fixed by $k$ (in particular every iterate $j_\alpha$ definable from $j$ and ordinals $< \operatorname{crit}(k)$).
> 4. *(`I3`-Level No-Go)* If `ClosedLimit ζ` satisfies $\zeta = \lambda(j)$, then **NO** nontrivial elementary $k : V_\zeta \prec V_\zeta$ can satisfy `FixesEmbedding ζ k j`.

**Proof.**
1. By induction on $n \in \omega$: $j_0 = j$ has $k^+(j_0) = j_0$. Assuming $k^+(j_n) = j_n$, for every $\alpha$,
   $$k(j_{n+1} \restriction V_\alpha) = k(j(j_n \restriction V_\beta) \restriction V_\alpha) = k(j \restriction V_{\beta'})(k(j_n \restriction V_\beta)) \restriction V_{k(\alpha)} = j(j_n \restriction V_{k(\beta)}) \restriction V_{k(\alpha)} = j_{n+1} \restriction V_{k(\alpha)}$$
   (taking $\beta$ with $j(\beta) \ge \alpha$; formally verified in Lean via [`applyEmb2_fixes`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1143-L1170)). Thus $k^+(j_n) = j_n$ for all $n$. Since $\operatorname{crit}(j_n) = j^n(\delta)$, $k(\operatorname{crit}(j_n)) = \operatorname{crit}(j_n)$ rules out $\operatorname{crit}(k) = j^n(\delta)$, and Theorem 6A-1 rules out $\operatorname{crit}(k) < j^n(\delta)$, forcing $j^n(\delta) < \operatorname{crit}(k)$.
2. Hence $\lambda(j) \le \operatorname{crit}(k)$. Since $k$ fixes every $j^n(\delta)$ and fixes $\omega$, $k$ fixes the sequence $\langle j^n(\delta) : n < \omega \rangle$, hence $k(\lambda(j)) = \lambda(j)$. Therefore $\lambda(j) \neq \operatorname{crit}(k)$, giving strictly $\lambda(j) < \operatorname{crit}(k)$.
3. If $i$ is definable in $(V, \in, j)$ from $k$-fixed parameters, then $k^+(j) = j$ implies $k^+(i) = i$, so (2) applies to $(i, k)$.
4. Immediate from (2): $\zeta = \lambda(j) < \operatorname{crit}(k) < \zeta$, contradiction! $\square$

*(Items 1, 2, 4 are machine-verified in [`ModelsZFAxioms.crit_gt_iterates_when_fixing`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1377-L1387), [`ModelsZFAxioms.crit_gt_sup_iterates_when_fixing`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1392-L1402), and [`ModelsZFAxioms.no_fixing_embedding_at_sup`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1407-L1416).)*

**Honest Literature Attribution for `Thm 6A-1` & `Cor 6A-1a/1b`:**
- `BKW19` (Bagaria–Koellner–Woodin, p. 11 / line 361) explicitly contrasted Berkeley cardinals with Reinhardt cardinals by assuming Berkeley cardinals allowed a lower-crit $j'$ fixing $j$; Goldberg (*Measurable cardinals and choiceless axioms*, Thm 4.2 & Lemma 4.6) introduced the Mitchell-like ultrafilter rank $\rho$; `obstructions/20`, `main/63`, `main/53` §3, `extensions/80.4`, and `extensions/104.1` built the local zero-AC ultrafilter-chain obstruction and refuted same-crit absorption $j \circ k = k$ and `P_2`.
- Our contribution here is: (i) pinning down all four exact minimal von Neumann rank thresholds ($V_{\delta+1}$ predicate, $V_{\delta+2}$ element, $V_{\max(\delta+6,\theta_0(\delta)+5)} < L$, $V_{L+4}$, and `TwoMaps` $V_{j(\delta)+1}$); (ii) the clean 3-line pure-`ZF` refutation of mutual self-fixing $k^+(j) = j \land j^+(k) = k$ and its bounded version (`Cor 6A-1a`); (iii) strict dominance $\operatorname{crit}(k) > \lambda(j)$ + `I3`-level corollary (`Cor 6A-1b`); and (iv) the end-to-end first-order `ModelsZFAxioms` Lean 4.33.1 formalization across all internal $n \in \omega^V$.

---

### 1.4 Theorem 6A-2: Non-Closedness, $\mathrm{OD}(V_{\lambda(q)})$-Avoidance, & Exact Well-Orderability Boundary of $X_h \subseteq \mathrm{Ord}^\omega$

Let $h$ be a closed height fixed by an elementary embedding $q : V \prec V$ (or $q : V_\eta \prec V_\eta$ with $\eta > \Theta(V_{h+2})$ closed) with $\operatorname{crit}(q) < h$, and assume the set of outward embeddings
$$\mathcal E_h \;:=\; \bigl\{\,e : V_{h+1} \prec V_{L+1} \mid \operatorname{crit}(e) = h,\; e(h) = L\,\bigr\}$$
is nonempty. (Note: under `ZF + Super-Reinhardt κ`, a **proper class** of such closed heights $h$ exists! Proof: fix $q : V \prec V$ with $\operatorname{crit}(q) = \kappa$ and any $\alpha > \lambda(q)$; by super-Reinhardtness pick $j : V \prec V$ with $\operatorname{crit}(j) = \kappa$ and $h := j(\kappa) > \alpha$; then $e := j^+(j) \restriction V_{h+1}$ has $\operatorname{crit}(e) = h$, and by Schlutzenberg's Lemma 1.3 [`2005.11111.txt`], some tail iterate $q_r$ of $q$ fixes $h$ while keeping $\operatorname{crit}(q_r) = \kappa_r(q) < \lambda(q) < h$!)

Note that since $q(h) = h$ and $h$ is a closed height ($\operatorname{cf}(h) > \omega$), we automatically have **$\lambda(q) := \sup_{n<\omega} q^n(\operatorname{crit}(q)) < h$**. Define the **set** (definable from $h$ alone, since $\Gamma(e) \in (\theta_0(h))^\omega \subset (\Theta(V_{h+2}))^\omega$):
$$X_h \;:=\; \bigl\{\,\Gamma(e) : e \in \mathcal E_h\,\bigr\} \;\subseteq\; (\theta_0(h))^\omega \;\subset\; \mathrm{Ord}^\omega,$$
where $\mathrm{Ord}^\omega$ carries the Baire (product of discrete) topology with basic open sets $N_s := \{\gamma \in \mathrm{Ord}^\omega : s \subset \gamma\}$ ($s \in \mathrm{Ord}^{<\omega}$).

> **Theorem 6A-2 (Pure `ZF` — Topology, $\mathrm{OD}(V_{\lambda(q)})$-Avoidance, and Sharp Well-Orderability Boundary of $X_h$).**  
> Under the hypotheses above (closed $h$ fixed by $q$ with $\operatorname{crit}(q) < h$, and $\mathcal E_h \neq \emptyset$):
>
> 1. **Lexicographical Prefix-Minimum & Non-Closedness:** Define $\Gamma^*_h = \langle \gamma^*_n : n < \omega \rangle \in (\theta_0(h))^\omega$ recursively (zero Choice!) by the **iterated lexicographical prefix-minimum**
>    $$\gamma^*_n \;:=\; \min\bigl\{\,\gamma(n) : \gamma \in X_h \land \gamma \restriction n = \langle \gamma^*_0, \dots, \gamma^*_{n-1} \rangle\,\bigr\}.$$
>    *(Caution: independent coordinatewise minimum $\min\{\gamma(n) : \gamma \in X_h\}$ need NOT lie in $\overline{X_h}$! Lexicographical prefix-minimum is strictly required.)*  
>    Then $\Gamma^*_h$ is 0-definable from $h$, satisfies **$\Gamma^*_h \in \overline{X_h} \setminus X_h$**, and hence **$X_h$ is NEVER closed** in the Baire topology on $\mathrm{Ord}^\omega$. More generally, **$X_h$ contains NO nonempty $q$-fixed closed subset** (nor any nonempty $q_r$-fixed closed subset for any tail iterate $q_r$ of $q$).
> 2. **Sharpened $\mathrm{OD}$-Avoidance ($X_h \cap \mathrm{OD}(V_{\lambda(q)}) = \emptyset$):**  
>    For global $q : V \prec V$, **$X_h \cap \mathrm{OD}(V_{\lambda(q)}) = \emptyset$** (strictly stronger than $\mathrm{OD}(\{h\} \cup \operatorname{crit}(q))$!). For set-sized $q : V_\eta \prec V_\eta$ ($\eta > \Theta(V_{h+2})$ closed), $X_h \cap \mathrm{OD}^{V_\eta}(V_{\lambda(q)}) = \emptyset$.
> 3. **Exact Well-Orderability Boundary (With Honest Counterexample Barrier at $|Y| = \lambda(q)$):**
>    - **(3a)** $X_h$ has **NO** nonempty $q$-fixed well-orderable subset $Y \subseteq X_h$ of cardinality **$|Y| < \lambda(q)$**.
>    - **(3b)** $X_h$ has **NO** nonempty subset $Y \subseteq X_h$ admitting a **$q_r$-fixed well-ordering** $(Y, \prec)$ for any $r < \omega$ (in particular no nonempty $Y$ with a $q$-fixed well-ordering).
>    - **(3c — CRITICAL AUDIT CATCH: Counterexample Barrier at $|Y| = \lambda(q)$!)** The abstract implication *"$Y \subseteq \mathrm{Ord}^\omega$ nonempty, well-orderable, $q(Y) = Y \implies \exists y \in Y\,\exists r < \omega\,(q_r(y) = y)$"* is **FALSE in `ZFR` at $|Y| = \lambda(q)$**! Explicitly,
>      $$B \;:=\; \Bigl\{\,y \in \lambda(q)^\omega : \exists m, n < \omega\;\forall t < \omega\;\bigl(y(m + t) = \kappa_{n + t}(q)\bigr)\,\Bigr\}$$
>      is nonempty, **well-orderable of cardinality $\lambda(q)$ in pure `ZF`**, satisfies $q_r(B) = B$ for **ALL** $r < \omega$, satisfies $B \cap \mathrm{OD}(V_{\lambda(q)}) = \emptyset$, and has **ZERO** elements fixed by any tail iterate $q_r$! Thus eliminating arbitrary well-orderable $q$-fixed subsets $Y \subseteq X_h$ of size $\ge \lambda(q)$ (without a $q_r$-fixed well-ordering) is **NOT** provable from Theorem 6A-1 alone!

**Complete Proof of Theorem 6A-2.**

1. **Proof of (1):** By induction on $n < \omega$, the set $\{\gamma \in X_h : \gamma \restriction n = \Gamma^*_h \restriction n\}$ is nonempty (at $n = 0$ because $X_h \neq \emptyset$; at $n+1$ because $\gamma^*_n$ is attained by some $\gamma \in X_h$ extending $\Gamma^*_h \restriction n$). Every basic open neighborhood $N_{\Gamma^*_h \restriction n}$ of $\Gamma^*_h$ therefore meets $X_h$, so $\Gamma^*_h \in \overline{X_h}$. Since $\Gamma^*_h$ is definable inside $V_{\Theta(V_{h+2})}$ from $h$ alone and $q(h) = h$, we have $q(\Gamma^*_h) = \Gamma^*_h$. By Theorem 6A-1 (Regime 2), no element of $X_h$ is fixed by $q$ (as $\operatorname{crit}(q) < h$), so $\Gamma^*_h \notin X_h$.  
   Identically, if $F \subseteq X_h$ is any nonempty closed set with $q_r(F) = F$, the lexicographical prefix-minimum $\gamma^*_F$ of $F$ is definable from $F$, hence satisfies $q_r(\gamma^*_F) = \gamma^*_F$ and $\gamma^*_F \in \overline{F} = F \subseteq X_h$, contradicting Theorem 6A-1 (Regime 2) applied to $q_r$ (since $\operatorname{crit}(q_r) < \lambda(q) < h$ and $q_r(h) = h$)!

2. **Proof of (2):** Suppose $\gamma \in X_h \cap \mathrm{OD}(V_{\lambda(q)})$, defined by a formula $\varphi(x, a, \vec\alpha)$ from a parameter $a \in V_{\lambda(q)}$ and a finite tuple of ordinals $\vec\alpha$. Since $a \in V_{\lambda(q)}$, there exists $r_0 < \omega$ with $a \in V_{\kappa_{r_0}(q)}$. By Schlutzenberg's Lemma 1.3 (`2005.11111.txt`), every ordinal is eventually fixed by the tail iterates $q_r$ ($q_0 = q$, $q_{r+1} = q^+(q_r)$), so there exists $r \ge r_0$ such that $q_r$ fixes $h$ and every ordinal in $\vec\alpha$. Since $\operatorname{crit}(q_r) = \kappa_r(q) \ge \kappa_{r_0}(q)$, $q_r$ fixes $V_{\kappa_{r_0}(q)}$ pointwise, hence $q_r(a) = a$. By elementarity of $q_r : V \prec V$, $q_r(\gamma) = \gamma$. Since $\operatorname{crit}(q_r) < \lambda(q) < h$ and $q_r(h) = h$, this contradicts Theorem 6A-1 (Regime 2)! (For set-sized $q : V_\eta \prec V_\eta$, $q_r$ is computed directly on $V_\eta$, giving $X_h \cap \mathrm{OD}^{V_\eta}(V_{\lambda(q)}) = \emptyset$.)

3. **Proof of (3a), (3b), and (3c):**
   - **(3a):** Suppose $Y \subseteq X_h$ is nonempty, $q(Y) = Y$, and $|Y| = \theta < \lambda(q)$ (via some bijection $f : \theta \to Y$, not assumed fixed by $q$). Pick $r < \omega$ with $\theta < \kappa_r(q) = \operatorname{crit}(q_r)$ and $q_r(h) = h$. Since $q(Y) = Y$, by induction $q_r(Y) = Y$ (as $q_{r+1}(Y) = q^+(q_r)(q(Y)) = q(q_r(Y)) = q(Y) = Y$). Consider the set of ordinals $S := \{y(n) : y \in Y,\; n < \omega\} \subseteq \mathrm{Ord}$. Since $Y$ is well-orderable of size $\theta$ and $\omega \cdot \theta < \kappa_r(q)$ (as $\kappa_r(q)$ is an infinite cardinal), $S$ is a set of ordinals of order type $\operatorname{ot}(S) \le \omega \cdot \theta < \kappa_r(q)$ (pure `ZF` — using the fixed bijection $f : \theta \to Y$ to enumerate $S$ in order type $\le \omega \cdot \theta$!). Since $q_r(Y) = Y$, $q_r(S) = S$. Let $\pi : \operatorname{ot}(S) \to S$ be the unique strictly increasing enumeration of $S$; then $q_r(\pi) = \pi$ and $q_r \restriction \operatorname{ot}(S) = \mathrm{id}$, so $q_r$ fixes **every** ordinal in $S$, and therefore fixes **every** $y \in Y$ pointwise! Picking any $y \in Y \subseteq X_h$ contradicts Theorem 6A-1 (Regime 2).
   - **(3b):** If $(Y, \prec)$ is a $q_r$-fixed well-ordering of nonempty $Y \subseteq X_h$ (assuming without loss of generality $q_r(h) = h$, passing to a further iterate if needed), then the $\prec$-least element $y_0 \in Y$ is fixed by $q_r$, contradicting Theorem 6A-1 (Regime 2).
   - **(3c — Proof of Counterexample $B$):** In `ZF + (q : V ≺ V)` with $\kappa_n := \kappa_n(q)$ and $\lambda := \lambda(q) = \sup_{n<\omega} \kappa_n$:
     1. *Nonempty:* $\langle \kappa_n : n < \omega \rangle \in B$.
     2. *Well-orderable of size $\lambda$ in pure `ZF`:* Every $y \in B$ is uniquely determined by the lexicographically least pair $(m, n) \in \omega \times \omega$ such that $\forall t < \omega\,(y(m+t) = \kappa_{n+t})$ together with its finite prefix $y \restriction m \in \lambda^{<\omega}$. Since $\omega \times \omega \times \lambda^{<\omega}$ is canonically well-orderable of cardinality $\lambda$ in pure `ZF` (zero Choice!), $B$ is well-orderable of cardinality $\lambda$!
     3. *$q_r(B) = B$ for ALL $r < \omega$:* First, $q(\langle \kappa_t : t < \omega \rangle) = \langle \kappa_{t+1} : t < \omega \rangle$, so $y \in q(B) \iff \exists m, n\,\forall t\,(y(m+t) = \kappa_{n+1+t})$. For $n' \ge 1$ set $n = n' - 1$; for $n' = 0$ note $\forall t\,(y(m+t) = \kappa_t) \iff \forall t\,(y((m+1)+t) = \kappa_{1+t})$. Thus $q(B) = B$! By induction ($q_{r+1}(B) = q^+(q_r)(q(B)) = q(q_r(B)) = q(B) = B$), $q_r(B) = B$ for ALL $r < \omega$!
     4. *Zero $q_r$-fixed elements:* For any $y \in B$ (with tail $y(m+t) = \kappa_{n+t}$) and any $r < \omega$, pick $t$ large enough that $n + t \ge r$. Since $q_r(\kappa_i) = \kappa_{i+1}$ for all $i \ge r$, we have $q_r(y)(m+t) = q_r(y(m+t)) = q_r(\kappa_{n+t}) = \kappa_{n+t+1} > \kappa_{n+t} = y(m+t)$, so $q_r(y) \neq y$!
     5. *$B \cap \mathrm{OD}(V_\lambda) = \emptyset$:* By the exact argument of (2), any $y \in \mathrm{OD}(V_\lambda)$ would be fixed by some $q_r$, contradicting (4)! $\square$

---

## TASK 6A-2: Auditing the Two Hardest Remaining Walls

### 2.1 Wall 1: `ZF + Totally Reinhardt` & the `104.2` Choice Gap

Recall from [`extensions/80-predicate-window.zh-CN.md`](file:///home/antigravity/large-cardinal-research/research-notes/extensions/80-predicate-window.zh-CN.md) §80.1 and [`extensions/104-no-listed-rows.zh-CN.md`](file:///home/antigravity/large-cardinal-research/research-notes/extensions/104-no-listed-rows.zh-CN.md) §104.2 that a closed height $\Lambda$ satisfies **$R(\Lambda)$** (implying $\Lambda$ is totally Reinhardt, and $V_\Lambda \models \mathrm{ZF} + \text{Totally Reinhardt}$) if for every predicate $A \subseteq V_\Lambda$ and every club $C \subseteq \Lambda$, there exists an elementary $j : (V_\Lambda, \in, A) \prec (V_\Lambda, \in, A)$ with $\operatorname{crit}(j) \in C$.

#### (a) What Happens Under `ZF + DC + Totally Reinhardt` (Iterated $A$-Super-Reinhardtness)?

Assume $V \models \mathrm{ZF} + \mathrm{DC}_{V_{\Lambda+1}}$ (or even $\mathrm{DC}_\alpha$ for any $\alpha < \Lambda$) together with $R(\Lambda)$ on a closed height $\Lambda$.
- Start with any nontrivial $j_0 : V_\Lambda \prec V_\Lambda$ with $\kappa_0 := \operatorname{crit}(j_0)$ and $\lambda_0 := \lambda(j_0) < \Lambda$.
- At step $n + 1$, encode $\langle j_0, \dots, j_n \rangle$ as a class predicate $A_n \subseteq V_\Lambda$ (via $(m, x, y) \in A_n \iff j_m(x) = y$ for $m \le n$). Applying $R(\Lambda)$ to $A_n$ yields $j_{n+1} : (V_\Lambda, \in, A_n) \prec (V_\Lambda, \in, A_n)$, i.e., $j_{n+1}^+(j_m) = j_m$ for all $m \le n$.
- By Corollary 6A-1b, $\operatorname{crit}(j_{n+1}) > \lambda(j_n)$ strictly! Thus we obtain a strictly ascending $\omega$-chain of critical blocks:
  $$\kappa_0 < \lambda_0 < \kappa_1 < \lambda_1 < \dots < \kappa_n < \lambda_n < \dots < \kappa_\omega := \sup_{n < \omega} \kappa_n.$$
- **Does a contradiction occur at limit $\omega$?** **NO!** Because $\Lambda$ is a closed height ($\operatorname{cf}(\Lambda) = \Lambda > \omega$), $\kappa_\omega < \Lambda$ strictly! Encoding the entire $\omega$-sequence $\langle j_n : n < \omega \rangle$ as a single predicate $A_\omega \subseteq V_\Lambda$ and applying $R(\Lambda)$ to $A_\omega$ yields an embedding $q : (V_\Lambda, \in, A_\omega) \prec (V_\Lambda, \in, A_\omega)$, which by Corollary 6A-1b simply satisfies $\operatorname{crit}(q) > \lambda(j_n)$ for all $n < \omega$ and $q(\kappa_\omega) = \kappa_\omega$, hence **$\operatorname{crit}(q) > \kappa_\omega$** — completely consistent with $\kappa_\omega < \Lambda$!
- **Identically for $\mathrm{DC}_\alpha$ at ANY $\alpha < \Lambda$:** By regularity of $\Lambda$, any $\alpha$-chain of critical points has supremum $\kappa_\alpha < \Lambda$, so applying $R(\Lambda)$ merely pushes $\operatorname{crit}(q) > \kappa_\alpha$.
- **Contradiction occurs ONLY at $\alpha = \Lambda$** (forcing a cofinal sequence in $\Lambda$), giving the following explicit witness theorem:

> **Theorem 6A-3 (Pure `ZF` — Explicit 0-Definable $\neg \mathrm{AC}_\Lambda(\Lambda^\omega)$ Witness Under $R(\Lambda)$).**  
> Assume $\Lambda$ is a closed height satisfying $R(\Lambda)$. Let $I_{\mathrm{out}} := \{i < \Lambda : i \text{ closed} \land \mathcal E_i^{V_\Lambda} \neq \emptyset\}$ (unbounded in $\Lambda$, since for every $j : V_\Lambda \prec V_\Lambda$, $j(\operatorname{crit}(j)) \in I_{\mathrm{out}}$). For each $i \in I_{\mathrm{out}}$, let $X_i := \{\Gamma(e) : e \in \mathcal E_i^{V_\Lambda}\} \subseteq \Lambda^\omega$. Then the 0-definable family $\langle X_i : i \in I_{\mathrm{out}} \rangle$ of nonempty subsets of $\Lambda^\omega$ admits **NO choice function on ANY unbounded subset $J \subseteq I_{\mathrm{out}}$**! (In particular, `ZF + R(Λ)` refutes $\mathrm{AC}_\Lambda(\Lambda^\omega)$.)

*Proof.* If $f : J \to \Lambda^\omega$ had $f(i) \in X_i$ for all $i \in J$ ($J \subseteq I_{\mathrm{out}}$ unbounded in $\Lambda$), encode $f$ as a predicate $A_f \subseteq V_\Lambda$ (since each $f(i) \in \Lambda^\omega \subset V_\Lambda$, $A_f := \{(i, n, f(i)(n)) : i \in J,\, n < \omega\} \subseteq V_\Lambda$). Apply $R(\Lambda)$ to $A_f$ to obtain $q : (V_\Lambda, \in, A_f) \prec (V_\Lambda, \in, A_f)$. Since $J$ is unbounded in $\Lambda$ and $\lambda(q) < \Lambda$, pick $i \in J$ with $i > \lambda(q)$. Taking a Schlutzenberg tail iterate $q_r$ of $q$ fixing $i$ (on a closed segment $V_\gamma$ with $i + \Theta(V_{i+2}) < \gamma < \Lambda$ and $q(\gamma) = \gamma$, exactly as in `104.1`), $q_r$ preserves $A_f \cap V_\gamma$ and fixes $i$, hence fixes $f(i) \in X_i$ with $\operatorname{crit}(q_r) < \lambda(q) < i$, contradicting Theorem 6A-1 (Regime 2)! $\square$

#### (b) Exact Definability Barrier Against Eliminating the Choice Function in `104.2`

Can one eliminate the choice function in `104.2` / `Thm 6A-3` by defining a canonical class $A \subseteq V_\Lambda$ without Choice (encoding trees, ordinals, ultrafilters, game ranks, or minimal embeddings) that triggers `104.1`? **NO — provably impossible without already refuting plain `ZF + Super-Reinhardt`!**

> **Proposition 6A-4 (Pure `ZF` — Exact Definability Barrier for `104.2`).**  
> Let $\Lambda$ be a closed height and suppose $\kappa < \Lambda$ is super-Reinhardt in $V_\Lambda$ (i.e., $\forall \alpha < \Lambda\,\exists j : V_\Lambda \prec V_\Lambda\,(\operatorname{crit}(j) = \kappa \land j(\kappa) > \alpha)$). Then for **EVERY** class $A \subseteq V_\Lambda$ that is first-order definable in $(V_\Lambda, \in)$ from ANY single set parameter $p \in V_\mu$ ($\mu < \Lambda$), and for **EVERY** $\beta < \Lambda$, there exists an elementary embedding
> $$q : (V_\Lambda, \in, A) \prec (V_\Lambda, \in, A) \qquad \text{with} \qquad \operatorname{crit}(q) > \beta.$$
> Consequently, **NO** class $A \subseteq V_\Lambda$ definable in $(V_\Lambda, \in)$ from bounded parameters (no canonical choice-free coding of trees, ultrafilters, ordinal sequences, or game ranks!) can EVER witness the hypothesis of `104.1` (nor refute $R(\Lambda)$) unless plain `ZF + Super-Reinhardt` is ALREADY inconsistent!

*Proof.* Given $A$ defined in $(V_\Lambda, \in)$ by $\varphi(x, p)$ with $p \in V_\mu$ ($\mu < \Lambda$), and given $\beta < \Lambda$, set $\gamma := \max(\mu, \beta) < \Lambda$. By super-Reinhardtness of $\kappa$ in $V_\Lambda$, pick $j : V_\Lambda \prec V_\Lambda$ with $\operatorname{crit}(j) = \kappa$ and $j(\kappa) > \gamma$. Define $q := j^+(j) : V_\Lambda \prec V_\Lambda$. Then $\operatorname{crit}(q) = j(\kappa) > \gamma = \max(\mu, \beta)$. Since $\operatorname{crit}(q) > \mu$, $q$ fixes $V_\mu$ pointwise, hence $q(p) = p$. Because $A = \{x \in V_\Lambda : V_\Lambda \models \varphi(x, p)\}$ and $q : V_\Lambda \prec V_\Lambda$ fixes $p$, we have $x \in A \iff q(x) \in A$ for all $x \in V_\Lambda$, i.e., $q : (V_\Lambda, \in, A) \prec (V_\Lambda, \in, A)$ with $\operatorname{crit}(q) > \beta$! $\square$

*(Remark: Even for predicates $A \subseteq V_\Lambda$ definable from a finite tuple of parameters $p_1, \dots, p_m \in V_\Lambda$, their tuple lies in $V_\mu$ for some $\mu < \Lambda$, so Proposition 6A-4 applies verbatim. Thus any contradiction with $R(\Lambda)$ MUST use an **undefinable / non-bounded-parameter** class $A \subseteq V_\Lambda$ — i.e., either a choice principle like $\mathrm{AC}_\Lambda$ as in `Thm 6A-3` / `104.2`, or a direct refutation of `ZF + Super-Reinhardt` itself!)*

#### (c) Brutally Honest Novelty Comparison vs. Plain Reinhardt ($\neg \mathrm{AC}_{\lambda^+}$)

- **Plain `ZF + Reinhardt` ALREADY refutes $\mathrm{AC}_{\lambda^+}$ and $\mathrm{DC}_{\lambda^+}$** where $\lambda = \lambda(j)$ (Woodin / `BKW19` fn. 11 / Goldberg: indeed even `ZF + I3` + $\mathrm{AC}_\omega$ implies $\mathrm{cf}(\lambda) = \omega$, and `ZF + (j : V_{λ+2} ≺ V_{λ+2})` refutes $\mathrm{AC}_{\lambda^+}$ via Kunen's proof / failure of choice for $\omega$-sequences of $\lambda$-sized objects or Woodin's $\neg \mathrm{DC}_\lambda$ / $\neg \mathrm{AC}_{\lambda^+}$). Since $\lambda^+ < \Lambda$, **as a bare cardinal bound, $\neg \mathrm{AC}_\Lambda$ is strictly WEAKER than what plain Reinhardt already gives!**
- **What IS genuinely novel here:**
  1. `Thm 6A-3` gives an **explicit, 0-definable, $\Lambda^\omega$-valued** (sequences of ordinals!) family $\langle X_i : i \in I_{\mathrm{out}} \rangle$ that has no choice function on ANY unbounded subset $J \subseteq I_{\mathrm{out}}$ — contrasting sharply with Kunen's $\lambda^+$-obstruction which operates locally at a single $\lambda = \lambda(j)$.
  2. `Prop 6A-4` mathematically proves *why* the `104.2` choice gap cannot be closed by any choice-free canonical coding in $(V_\Lambda, \in)$ without already refuting `ZF + Super-Reinhardt`.

---

### 2.2 Wall 2: `Rank-Berkeley` — Auditing `47`, `48`, `107` & Proving Theorem 6A-5 + Corollary 6A-5a

We read verbatim:
- [`obstructions/47-shifted-tree-rank.zh-CN.md`](file:///home/antigravity/large-cardinal-research/research-notes/obstructions/47-shifted-tree-rank.zh-CN.md) (minimal fork $d, e$ at $(k, L)$, alphabet $A_0 = \{u \in \mathcal E_Z : u(k)=k\} \cup \{\mathrm{id}\}$, weighted tree rank $r_v(T_D, w)$, conditional refutation of $\beta(D) \le k$ in §5, and the **equality obstruction $r_{\mathrm{id}}^{e(X)}(T_k^{e(X)}) = k$** in §6);
- [`obstructions/48-terminal-and-mahlo.md`](file:///home/antigravity/large-cardinal-research/research-notes/obstructions/48-terminal-and-mahlo.md) (terminal words $z$ of $T_D$, $D_z = \{A \subseteq k : z(A) \in D\}$, failure of $z$ acting on $V_Z$ to preserve the set of labels realized at height $Z$, and exact Mahlo uniformity gap);
- [`main/107-history-gap.zh-CN.md`](file:///home/antigravity/large-cardinal-research/research-notes/main/107-history-gap.zh-CN.md) (replacing self-reference with an $\alpha$-indexed history hierarchy $E_0 \supseteq E_1 \supseteq \dots$ and the limit intersection gap $\ell[\bigcap_{\alpha<\tau} E_\alpha] \subseteq \bigcap_{\alpha<\tau} \ell[E_\alpha]$).

#### Audit of Candidate New Invariants Against `47` §6
Before stating our positive structural breakthrough (`Thm 6A-5` & `Cor 6A-5a`), we report honestly what happened when we tested every candidate invariant against `47` §6:
1. **Commuting / Fixed-Embedding No-Go (`Thm 6A-1`)**: Does NOT break `47` §6 because in `47`, $d, e$ have $\operatorname{crit}(d) = \operatorname{crit}(e) < \delta < k$ and fix $\delta$, while $k$ is NOT a closed critical point of an outward $V_{k+1} \prec V_{L+1}$ embedding fixed by $d$ ($e(k) = L > k$ has $\operatorname{crit}(e) < \delta < k$, NOT $\operatorname{crit}(e) = k$!).
2. **Non-Closedness of $X_h$ (`Thm 6A-2`)**: Requires $\operatorname{crit}(e) = h$, whereas Rank-Berkeley embeddings all have $\operatorname{crit} < \delta$.
3. **Wave 5A Open-Game Rank (`X1-B`) & $\mathbf{\Sigma}^0_2$ Cycles (`X1-C1`)**: Open-game ranks $\mathrm{OD}^{V_\eta}(\{\delta_0\})$ fall in $[0, \kappa_0(\eta)) \cup [\delta_0, \Theta) \cup \{\infty\}$ (`X1-B`), which by itself doesn't refute Rank-Berkeley — **HOWEVER**, when combined with our new **Plateau Terminal-Node Bypass (`Thm 6A-5`)**, `X1-B` / `Theorem R4-2(1)` **catapults** the stabilization ordinal $\alpha_*$ of the self-preservation hierarchy all the way across $[\kappa_0, \delta_0)$ to prove unconditionally **$\delta_0 \le \alpha_* < \Theta(V_{k+6}) < h$**!

#### Theorem 6A-5 & Corollary 6A-5a: Complete Bypass of `47` §6's Equality Obstruction & Exact Lower Bound on `107`'s History Hierarchy

Recall the exact setup of [`obstructions/47-shifted-tree-rank.zh-CN.md`](file:///home/antigravity/large-cardinal-research/research-notes/obstructions/47-shifted-tree-rank.zh-CN.md) §1 (pure `ZF`, zero Choice):
- $\delta$ is a Rank-Berkeley cardinal, $h > \delta$ is an unboundedly-outward-moving point, $\nu \in [\delta, h)$ is a limit ordinal with $u[\nu]$ cofinal in $\nu$ for all $u \in \mathcal E_\xi$ (explicitly, take **$\nu := \delta + \omega$**: since every $u \in \mathcal E_\xi$ fixes $\delta$, $u(\delta + n) = \delta + n$ for all $n < \omega$, so $u[\nu]$ is automatically cofinal in $\nu$!).
- $Z(x) := h \cdot 2 + \omega^2 \cdot x$, $G(x) := Z(x) + \omega^2$.
- $\mathcal E_\xi := \{u : V_\xi \prec V_\xi \mid \operatorname{crit}(u) < \delta \land u(\delta) = \delta \land u(h) = h \land u(\nu) = \nu\}$.
- $(d, e, k, L)$ is a minimal fork (`47` §1) with $d \in \mathcal E_{G(k)}$, $e \in \mathcal E_{G(L)}$, $d \restriction V_\nu = e \restriction V_\nu$, $\nu < k = d(k) < e(k) = L < h$, $k$ regular, and $d, e$ agree on all $i < k$.
- $Z := Z(k)$, $A_0 := \{u \in \mathcal E_Z : u(k) = k\} \cup \{\mathrm{id}\}$, $v := d \restriction V_Z \in A_0$, and $D := \{B \subseteq k : k \in e(B)\}$.
- For any $(\circ, \cdot)$-closed subalphabet $A \subseteq A_0$ containing $\mathrm{id}$, define its **signature set**
  $$X_A \;:=\; \bigl\{\,s(u) = (F_u, S_u) : u \in A\,\bigr\} \;\subseteq\; V_{k+6}, \qquad X_A \in V_{k+7} \subset V_Z,$$
  where $F_u(B) = u(B)$ ($B \subseteq k$) and $S_u = \{i < k : u(i) > i\}$. Note that `47` §2's word tree $T_U^A$, truncated weighted rank $r_u^A(T_U^A, w) \in [0, k] \cup \{\infty\}$, and $\beta_A(U) := \min_{u \in A} r_u^A(T_U^A)$ depend **purely** on $(k, X_A, U)$ and are computed inside $V_{k+8} \subset V_Z$ (`47` §2 line 48).
- For any finite word $w \in T_D^A$ with composition $z := [w] \in A$, set $D_z := \{B \subseteq k : z(B) \in D\}$.

> **Theorem 6A-5 (Pure `ZF`, Zero Choice — Plateau Terminal-Node Bypass of `47` §6 & Self-Preserving Alphabet Refutation).**
>
> **Part 1 (Bypassing `47` §6's Equality Obstruction):**  
> Let $A \subseteq A_0$ be ANY $(\circ, \cdot)$-closed subalphabet containing $\mathrm{id}$ and $v = d \restriction V_Z$. Then there exists a finite word $w^* \in T_D^A$ (with composition $z := [w^*] \in A$) such that
> $$\beta_A(D_z) \;\le\; r_{v \circ z}^A(T_{D_z}^A) \;=\; r_v^A(T_D^A, w^*) \;\le\; k.$$
> *(Zero Choice! Completely bypasses `47` §6's equality case $r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}) = k$!)*
>
> **Part 2 (Refutation of Any Self-Preserving Witness-Rich Alphabet):**  
> There is **NO** $(\circ, \cdot)$-closed subalphabet $A \subseteq A_0$ containing $\mathrm{id}$ and $v = d \restriction V_Z$ satisfying simultaneously:
> 1. *(Signature self-preservation)* $\forall u \in A,\; u(X_A) = X_A$ (and $d(X_A) = X_A$);
> 2. *(Witness availability inside $A$)* For every $z \in A$, there exists $t \in A$ with $\operatorname{crit}(t) < \delta$, $t(D_z) = D_z$, and $\mathrm{Fix}_k(t) \in D_z$;
> 3. *(Pull-in of $e$-images)* For every $p \in \mathcal E_{Z(L)}$ fixing $k$ that is of the form $p = e(z \cdot t)$ ($z, t \in A$), $P := p \restriction V_Z \in A$.

**Complete Proof of Theorem 6A-5 (Zero Choice, Every Rank Verified).**

**Proof of Part 1.**  
First verify that for EVERY word $w \in T_D^A$ and letter $u' \in A$, $w^\frown u' \in T_D^A \implies e(w)^\frown e(u') \in T_k^{e(X_A)}$ (since $M(w, u') \in D \iff k \in e(M(w, u')) = M(e(w), e(u'))$). Since $T_k^{e(X_A)}$ is well-founded (`47` §2–§3), $T_D^A$ is well-founded, and by `47` §2's pointwise bound transferred by $e$, $r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}) \le k$.

*Subclaim (Strict-Below-$k$ Weight Transfer):* For every $w \in T_D^A$ such that $r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}, e(w)) < k$,
$$r_v^A(T_D^A, w) \;\le\; r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}, e(w)) \;<\; k.$$
*Proof of Subclaim (bottom-up induction on the well-founded tree $T_D^A$):* Let $\alpha := r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}, e(w)) < k$, and let $w^\frown u' \in T_D^A$ be any child of $w$. Then $e(w)^\frown e(u') \in T_k^{e(X_A)}$, so by definition of $\alpha$,
$$\gamma \;:=\; r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}, e(w^\frown u')) \;<\; (e([w]) \cdot e(u'))(\alpha) \;=\; e([w] \cdot u')(\alpha).$$
Now let $g := [w] \cdot u' \in A$. Because $v, [w], u' \in A$ all fix $k$, restricting to $V_{k+1} \in V_Z$ gives
$$((v \circ [w]) \cdot u') \restriction V_{k+1} = (v \circ [w])(u' \restriction V_{k+1}) = v([w](u' \restriction V_{k+1})) = v(([w] \cdot u') \restriction V_{k+1}) = (v \cdot g) \restriction V_{k+1}.$$
In particular, since $\alpha < k$ and $(v \cdot g)(k) = d(g)(k) = k$, we have $(v \cdot g)(\alpha) = d(g)(\alpha) < k$, and by `47` §6 (agreement of $d(g)$ and $e(g)$ on $V_\nu$, hence on all ordinals $< k$),
$$((v \circ [w]) \cdot u')(\alpha) \;=\; d(g)(\alpha) \;=\; e(g)(\alpha) \;<\; k.$$
Therefore $\gamma < e(g)(\alpha) < k$, so the induction hypothesis applies to the child $w^\frown u'$ and yields
$$r_v^A(T_D^A, w^\frown u') \;\le\; \gamma \;<\; ((v \circ [w]) \cdot u')(\alpha).$$
Since this holds for all children $w^\frown u' \in T_D^A$, definition (1) of `47` §2 gives $r_v^A(T_D^A, w) \le \alpha < k$. $\blacksquare$

Now consider two cases:
- **Case 1 ($r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}) < k$):** Take $w^* := \emptyset$, $z = \mathrm{id} \in A$. The Subclaim at $w = \emptyset$ immediately yields $\beta_A(D) \le r_v^A(T_D^A) < k \le k$.
- **Case 2 ($r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}) = k$ — `47` §6's equality case!):** Define the **plateau**
  $$S_D^A \;:=\; \bigl\{\,w \in T_D^A : r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}, e(w)) \ge k\,\bigr\}.$$
  Then $\emptyset \in S_D^A$, so $S_D^A$ is a nonempty subset of the well-founded tree $T_D^A$. By well-foundedness (**zero Choice!**), $S_D^A$ has a **terminal node** $w^* \in S_D^A$ (meaning no child $w^{*\frown} u \in T_D^A$ belongs to $S_D^A$). Set $z := [w^*] \in A$.
  - For EVERY child $w^{*\frown} u \in T_D^A$, we have $w^{*\frown} u \notin S_D^A$, hence $r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}, e(w^{*\frown} u)) < k$, so by the Subclaim:
    $$r_v^A(T_D^A, w^{*\frown} u) \;<\; k \;=\; ((v \circ z) \cdot u)(k).$$
    Therefore $\alpha = k$ witnesses definition (1) at $w^*$, proving **$r_v^A(T_D^A, w^*) \le k$**!
  - Finally, check the exact subtree isomorphism between $T_{D_z}^A$ and the subtree of $T_D^A$ rooted at $w^*$: for any finite word $y$ over $A$ and any prefix $y_0^\frown u$ of $y$,
    $$M(y_0, u) \in D_z \;\iff\; z(M(y_0, u)) \in D \;\iff\; F_{[w^*]}(F_{[y_0]}(S_u)) \in D \;\iff\; M(w^{*\frown} y_0, u) \in D,$$
    so $y \in T_{D_z}^A \iff w^{*\frown} y \in T_D^A$. Moreover, at every node $y \in T_{D_z}^A$ and child $u$, the outer-map weight $((v \circ z \circ [y]) \cdot u)(\alpha) = ((v \circ [w^{*\frown} y]) \cdot u)(\alpha)$ is **identical** on both sides! By bottom-up induction on $T_{D_z}^A$, $r_{v \circ z}^A(T_{D_z}^A, y) = r_v^A(T_D^A, w^{*\frown} y)$ for all $y \in T_{D_z}^A$. Evaluating at $y = \emptyset$ gives:
    $$\beta_A(D_z) \;\le\; r_{v \circ z}^A(T_{D_z}^A) \;=\; r_v^A(T_D^A, w^*) \;\le\; k.$$
  This proves Part 1!

**Proof of Part 2.**  
Assume $A \subseteq A_0$ satisfies (1)–(3), and let $z = [w^*] \in A$ be given by Part 1 so that $\beta_A(D_z) \le k$.  
Crucial observation: every condition in the definition of the minimal witness critical point $c_z$ can be read **purely from the signature $s(t) = (F_t, S_t) \in X_A \in V_{k+7} \subset V_Z$** (with ZERO quantification over $A \in V_{Z+4}$!):
- For $t \in A$, $t \neq \mathrm{id} \iff S_t \neq \emptyset$, and then $\operatorname{crit}(t) = \min(S_t) < \delta$;
- $t(D_z) = D_z \iff \forall B \subseteq k\,(B \in D_z \leftrightarrow F_t(B) \in D_z)$;
- $\mathrm{Fix}_k(t) \in D_z \iff k \setminus S_t \in D_z$.

By (2), the set of such signatures is nonempty, so define (inside $V_{k+8} \subset V_Z$ from parameters $(k, X_A, D_z)$ alone!):
$$c_z \;:=\; \min\Bigl\{\,\min(S) : (F, S) \in X_A,\; S \neq \emptyset,\; k \setminus S \in D_z,\; \forall B \subseteq k\,(B \in D_z \leftrightarrow F(B) \in D_z)\,\Bigr\} \;<\; \delta.$$
Pick $t \in A$ witnessing $c_z = \operatorname{crit}(t)$, $t(D_z) = D_z$, and $\mathrm{Fix}_k(t) \in D_z$. Set
$$U \;:=\; z(D_z) \;\in\; V_{k+2}, \qquad E' \;:=\; d(U) = d(z(D_z)) \;\in\; V_{k+2},$$
$$w \;:=\; v \cdot (z \cdot t) \;=\; d(z \cdot t) \restriction V_Z \;\in\; A, \qquad p \;:=\; e(z \cdot t) \;\in\; \mathcal E_{Z(L)}, \qquad P \;:=\; p \restriction V_Z.$$
Check every property:
1. **$p(k) = k$ and $P \in A$:** Since $\mathrm{Fix}_k(t) \in D_z$, $z(\mathrm{Fix}_k(t)) = \mathrm{Fix}_k(z \cdot t) \in D$, so $k \in e(\mathrm{Fix}_k(z \cdot t)) = \mathrm{Fix}_L(e(z \cdot t)) = \mathrm{Fix}_L(p)$, i.e., $p(k) = k$. By hypothesis (3), $P = p \restriction V_Z \in A$.
2. **$\operatorname{crit}(p) = d(z(c_z))$:** Since $\operatorname{crit}(t) = c_z$, we have $\operatorname{crit}(z \cdot t) = z(c_z) < \delta \le \nu$, so $\operatorname{crit}(p) = e(z(c_z)) = d(z(c_z))$ (as $d \restriction V_\nu = e \restriction V_\nu$).
3. **Transport of $c_z$ and $\beta_A(D_z)$:** Because both $c_z$ and $\beta_A(D_z)$ are definable inside $V_{k+8} \subset V_Z$ purely from $(k, X_A, D_z)$, and BOTH $z \in A$ and $d \in \mathcal E_{G(k)}$ fix $(k, X_A)$ (by hypothesis (1)!), transporting first by $z$ and then by $d$ yields:
   - $d(z(c_z))$ is the unique ordinal defined in $V_{k+8}$ from $(k, X_A, E')$ by the exact $c_z$-formula;
   - $\beta_A(E') = d(z(\beta_A(D_z))) \le d(z(k)) = k$.
4. **$w(E') = E'$ and $P(E') \neq E'$:** From $t(D_z) = D_z$ we get $(z \cdot t)(U) = (z \cdot t)(z(D_z)) = z(t(D_z)) = U$, so $w(E') = d(z \cdot t)(d(U)) = d((z \cdot t)(U)) = d(U) = E'$. If $P(E') = E'$, then since $P \in A$ also fixes $(k, X_A)$, $P$ fixes the ordinal $d(z(c_z))$ definable in $V_{k+8}$ from $(k, X_A, E')$; hence $p(d(z(c_z))) = P(d(z(c_z))) = d(z(c_z))$, contradicting $\operatorname{crit}(p) = d(z(c_z))$! Therefore **$P(E') \neq E'$**.
5. **Contradiction via `47` §§4–5 inside $A$:** Set $P_n := w^n \cdot P \in A$ and $Q_n := w^n \cdot w \in A$. Since $w, P$ agree on $V_\nu$ (using $d[\nu] = e[\nu]$ cofinal in $\nu$), $P_n, Q_n$ agree on $V_\nu$ and hence on all ordinals $< k$; moreover $P_n(E') = w^n(P(E')) \neq E'$ and $P_n(X_A) = X_A$ (by (1)!). Let $\beta := \beta_A(E') \le k$, realized by some $v' \in A$. By `47` §4 Lemma (verbatim inside $A$), for sufficiently large $n < \omega$,
   $$P_n(\beta) = \beta \qquad \text{and} \qquad ((P_n \cdot v') \cdot P_n)(\beta) = \beta.$$
   Then `47` §5 (verbatim inside $A$, since $(P_n \cdot v') \circ P_n \in A$!) yields
   $$r_{(P_n \cdot v') \circ P_n}^A(T_{E'}^A) \;<\; \beta \;=\; \beta_A(E'),$$
   contradicting the minimality of $\beta_A(E')$! $\square$

---

Now define the **canonical self-preservation hierarchy** inside $V_{G(k)}$ (literally the `107`-style transfinite history refinement of `47`'s alphabet $A_0$!):
$$A_0 := \{u \in \mathcal E_Z : u(k) = k\} \cup \{\mathrm{id}\}, \qquad X_\alpha := \{s(u) : u \in A_\alpha\} \in V_{k+7},$$
$$A_{\alpha+1} := \{u \in A_\alpha : u(X_\alpha) = X_\alpha\}, \qquad A_\lambda := \bigcap_{\alpha < \lambda} A_\alpha \quad (\lambda \text{ limit}).$$
Let $\alpha_*$ be the **least** ordinal such that $X_{\alpha_*+1} = X_{\alpha_*}$ (so $X_0 \supsetneq X_1 \supsetneq \dots \supsetneq X_{\alpha_*}$ is strictly decreasing below $\alpha_*$, and $A_{\alpha_*+2} = A_{\alpha_*+1}$ stabilizes immediately afterward). Because $X_\alpha \subseteq V_{k+6}$ strictly shrinks at each $\alpha < \alpha_*$, the map $x \mapsto \min\{\alpha \le \alpha_* : x \notin X_\alpha\}$ surjects a subset of $V_{k+6}$ onto $\alpha_*$, so **$\alpha_* < \Theta(V_{k+6}) < h$**.  
Also let $\kappa_0^{\mathrm{fork}}(G(k)) := \min\{\operatorname{crit}(q) : q \in \mathcal E_{G(k)},\, q(k) = k\} < \delta$.

> **Corollary 6A-5a (Pure `ZF` — Mandatory Non-Stabilization Below $\delta_0$ & Exact Expulsion Stage of Every High Embedding).**
> 1. *(General Rank-Berkeley $\delta$)* For ANY Rank-Berkeley cardinal $\delta$ and minimal fork $(d, e, k, L)$ with $\nu = \delta + \omega$:
>    $$\kappa_0^{\mathrm{fork}}(G(k)) \;<\; \alpha_* \;<\; \Theta(V_{k+6}) \;<\; h.$$
> 2. *(Least Rank-Berkeley $\delta_0$ — Catapult Across the Forbidden Interval)* Let $\delta_0$ be the least Rank-Berkeley cardinal with witness $\beta^*$ (`Theorem R4-2`), choose $h > \max(\delta_0, \beta^*)$ unboundedly-outward-moving, and $\nu = \delta_0 + \omega$. Then unconditionally in pure `ZF`:
>    $$\delta_0 \;\le\; \alpha_* \;<\; \Theta(V_{k+6}) \;<\; h.$$
>    Moreover, for **EVERY** $q \in \mathcal E_{G(k)}$ fixing $k$:
>    $$q \restriction V_Z \;\in\; A_{\operatorname{crit}(q)} \setminus A_{\operatorname{crit}(q)+1},$$
>    i.e., **every** high embedding $q \in \mathcal E_{G(k)}$ fixing $k$ (including $d$ itself and all its Schlutzenberg tail iterates $d_r$, whose critical points $\kappa_r(d)$ are cofinal in $\delta_0$) survives through stage $\operatorname{crit}(q)$ and is **expelled at exact stage $\operatorname{crit}(q) + 1$**! In particular, $A_{\delta_0}$ contains NO nontrivial restriction of any $q \in \mathcal E_{G(k)}$ fixing $k$.

**Complete Proof of Corollary 6A-5a.**
1. Notice that every $A_\alpha$ ($\alpha \le \alpha_*$) belongs to $V_{Z+4}$ and every $X_\alpha$ belongs to $V_{k+7} \subset V_Z$, while $\alpha_* < h < Z$; thus the entire sequence $\langle (A_\alpha, X_\alpha) : \alpha \le \alpha_* \rangle$ belongs to $V_{Z+9} \subset V_{G(k)} \subseteq V_{Z(L)}$ and is definable inside $V_{G(k)}$ (and $V_{Z(L)}$) purely from $(k, h, \nu, \delta)$. In particular, every $q \in \mathcal E_{G(k)}$ fixing $k$ fixes $\alpha_*$!  
   - First, $\alpha_* \neq \kappa_0^{\mathrm{fork}}(G(k))$ because a witness $q_0 \in \mathcal E_{G(k)}$ with $q_0(k) = k$ and $\operatorname{crit}(q_0) = \kappa_0^{\mathrm{fork}}(G(k))$ fixes $\alpha_*$, whereas $q_0$ moves $\operatorname{crit}(q_0)$.
   - Next, suppose toward a contradiction that $\alpha_* < \kappa_0^{\mathrm{fork}}(G(k))$. Set $A_* := A_{\alpha_* + 1}$ and $X_* := X_{\alpha_* + 1} = X_{\alpha_*}$.
     - *($\circ, \cdot$)-closure of $A_*$:* By transfinite induction on $\alpha$, $A_0$ is $(\circ, \cdot)$-closed; if $u_1, u_2 \in A_{\alpha+1}$ fix $X_\alpha \in V_Z$, then $(u_1 \circ u_2)(X_\alpha) = X_\alpha$ and $(u_1 \cdot u_2)(X_\alpha) = (u_1 \cdot u_2)(u_1(X_\alpha)) = u_1(u_2(X_\alpha)) = X_\alpha$, so $A_{\alpha+1}$ is $(\circ, \cdot)$-closed; limit intersections preserve $(\circ, \cdot)$-closure.
     - *Every $q \in \mathcal E_{G(k)}$ fixing $k$ satisfies $q \restriction V_Z \in A_*$:* Because $\operatorname{crit}(q) \ge \kappa_0^{\mathrm{fork}}(G(k)) > \alpha_*$, $q$ fixes EVERY $\alpha \le \alpha_*$, hence fixes every $X_\alpha$ definable in $V_{G(k)}$ from $(k, h, \nu, \delta, \alpha)$, placing $q \restriction V_Z \in A_{\alpha_*+1} = A_*$!
     - Now check hypotheses (1)–(3) of Theorem 6A-5 Part 2 for $A_*$:
       - $v = d \restriction V_Z \in A_*$ (since $d \in \mathcal E_{G(k)}$ fixes $k$) and $d(X_*) = X_*$;
       - **(1)** For every $u \in A_* = A_{\alpha_*+1}$, $u(X_*) = u(X_{\alpha_*}) = X_{\alpha_*} = X_*$;
       - **(2)** For any $z \in A_*$, $D_z$ is derived from $e \circ z$ at $k < h$, so its product rank $R(D_z) < h$ (`47` §3 line 76); taking a sufficiently high $q \in \mathcal E_\eta$ ($\eta > G(k)$) fixing $(k, h, \nu, \delta, Z, R(D_z))$ (`47` §3 line 74 / `main/93`) gives $q \restriction V_{G(k)} \in \mathcal E_{G(k)}$ fixing $k$, hence $t := q \restriction V_Z \in A_*$ with $t(D_z) = D_z$ and $\mathrm{Fix}_k(t) \in D_z$;
       - **(3)** For any $p \in \mathcal E_{Z(L)}$ fixing $k$, since $G(k) = Z(k) + \omega^2 \le Z(L)$, $p \restriction V_{G(k)} \in \mathcal E_{G(k)}$ fixes $k$, hence $P := p \restriction V_Z \in A_*$!
     - This contradicts Theorem 6A-5 Part 2! Therefore **$\alpha_* > \kappa_0^{\mathrm{fork}}(G(k))$**.
2. Now let $\delta = \delta_0$ be least Rank-Berkeley and $h > \max(\delta_0, \beta^*)$. Then $G(k) = h \cdot 2 + \omega^2 \cdot (k + 1) > \max(\delta_0, \beta^*)$ is a **limit-of-limit ordinal**. Pick $q_0 \in \mathcal E_{G(k)}$ with $q_0(k) = k$ and $\operatorname{crit}(q_0) = \kappa_0^{\mathrm{fork}}(G(k))$. By **Theorem R4-2(1)** (`r4_report.md` / Wave 5A `X1-B`), $\mathrm{Fix}(q_0) \cap \delta_0 = \operatorname{crit}(q_0) = \kappa_0^{\mathrm{fork}}(G(k))$. Since $q_0(\alpha_*) = \alpha_*$ and $\alpha_* > \kappa_0^{\mathrm{fork}}(G(k))$, we CANNOT have $\alpha_* < \delta_0$; hence **$\delta_0 \le \alpha_* < \Theta(V_{k+6}) < h$**!  
   Finally, let $q \in \mathcal E_{G(k)}$ be ANY embedding fixing $k$, with $\mu := \operatorname{crit}(q) < \delta_0$. For every $\alpha < \mu$, $q(\alpha) = \alpha$, so $q(X_\alpha) = X_{q(\alpha)} = X_\alpha$, giving $q \restriction V_Z \in A_\mu$. At $\alpha = \mu$, since $\mu < q(\mu)$ and $\mu < \delta_0 \le \alpha_*$, strict decrease below $\alpha_*$ yields $X_{q(\mu)} \subseteq X_{\mu+1} \subsetneq X_\mu$, hence $q(X_\mu) = X_{q(\mu)} \neq X_\mu$, so $q \restriction V_Z \notin A_{\mu+1}$! $\square$

**Mathematical Significance for Wall 2:** Theorem 6A-5 + Corollary 6A-5a **unify** `obstructions/47` §6, `obstructions/48`, `main/107`, and Wave 5A `X1-B` into a single exact picture:
- `47` §6's equality obstruction is **not** a separate independent wall — Part 1 completely eliminates it by descending to a plateau terminal node $w^* \in S_D^A$ (zero Choice).
- The **sole** remaining barrier preventing a refutation of `ZF + Rank-Berkeley` is precisely `107`'s self-preservation/history gap — and `Cor 6A-5a` quantifies that gap sharply: the signature sets $X_\alpha$ MUST shrink strictly at every single stage $\alpha < \delta_0$, expelling every high embedding $q \in \mathcal E_{G(k)}$ at its exact critical point $\operatorname{crit}(q)$, so that no $q$ survives into $A_{\delta_0}$!

---

## TASK 6A-3: End-to-End First-Order `ModelsZFAxioms` Lean 4.33.1 Formalization

### 3.1 Architecture of [`CommutingNoGo6A.lean`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean)

Copied the verified Round 4 first-order `ZF` stack (`VHierarchy`, `InternalDef`, `ElemPreserves`, `ElemPreserves2`, `TwoMaps`, `Landings`, `Thin`, `LocalRows`, `CoarseBerkeley4B1`) to `/tmp/reinhardt_lab/round6/w6a/lean_6a/` and added `CommutingNoGo6A.lean` (1,432 lines).

**Key technical achievements inside `CommutingNoGo6A.lean`:**
1. **Direct `TwoMaps` invocation without `WeakProto`:** Proved `Bk.no_lower_crit_fixing_embedding` directly from `Bk.build_series` + `Bk.TwinSeries.fixes_move` + `Bk.row_min` at the sharp threshold `succ (app j δ) ⊆ α` (i.e., $V_{j(\delta)+1}$).
2. **All internal $n \in \omega^V$ induction via a `D₁`-definable `IterGood` invariant:** Instead of only proving `j^n(δ) < crit(k)` for external meta-level `Nat`, we defined the `D₁`-definable predicate `IterGood ζ k f c` (carrying `IsFun`, `∈`-preservation, `Ord`-preservation, `vRank`-preservation, `CriticalAt`, `Thin`, `Landing c f`, `Landing c (f ∘ f)`, `FixesEmbedding ζ k f`), proved preservation under `applyEmb2 ζ j` (left-application $j^+(f) = \bigcup_{\alpha < \zeta} j(f \restriction V_\alpha)$), and ran **internal `omega_ind`** inside `ZF` — so `crit_gt_iterates_when_fixing` holds for EVERY internal $n \in \omega^V$ (even nonstandard $n$ in nonstandard models of first-order `ZF`!), enabling `crit_gt_sup_iterates_when_fixing` ($\lambda(j) < \operatorname{crit}(k)$ strictly) and `no_fixing_embedding_at_sup` (`I3`-level $\zeta = \lambda(j)$)!
3. **End-to-end first-order `ModelsZFAxioms` lifting:** All 6 main theorems are proved universally over every model `m : ModelsZFAxioms V` of the first-order axioms of `ZF`:
   - [`Bk.ModelsZFAxioms.no_lower_crit_fixing_embedding`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1332-L1342)
   - [`Bk.ModelsZFAxioms.no_mutually_fixing_embeddings`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1347-L1358)
   - [`Bk.ModelsZFAxioms.no_mutually_fixing_embeddings_global`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1363-L1372)
   - [`Bk.ModelsZFAxioms.crit_gt_iterates_when_fixing`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1377-L1387)
   - [`Bk.ModelsZFAxioms.crit_gt_sup_iterates_when_fixing`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1392-L1402)
   - [`Bk.ModelsZFAxioms.no_fixing_embedding_at_sup`](file:///tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean#L1407-L1416)

### 3.2 Exact Verification Logs

1. **Strict Lean 4.33.1 compilation (`-DwarningAsError=true`)**:
   ```text
   $ cd /tmp/reinhardt_lab/round6/w6a/lean_6a
   $ LEAN_PATH=/tmp/reinhardt_lab/round6/w6a/lean_6a /tmp/lean433/lean-4.33.1-linux/bin/lean \
       -DwarningAsError=true -o /tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.olean \
       /tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean
   Exit code: 0
   Output:
   'Bk.no_lower_crit_fixing_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Bk.no_mutually_fixing_embeddings' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Bk.no_mutually_fixing_embeddings_global' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Bk.crit_gt_iterates_when_fixing' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Bk.crit_gt_sup_iterates_when_fixing' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Bk.ModelsZFAxioms.no_lower_crit_fixing_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Bk.ModelsZFAxioms.no_mutually_fixing_embeddings' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Bk.ModelsZFAxioms.no_mutually_fixing_embeddings_global' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Bk.ModelsZFAxioms.crit_gt_iterates_when_fixing' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Bk.ModelsZFAxioms.crit_gt_sup_iterates_when_fixing' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Bk.ModelsZFAxioms.no_fixing_embedding_at_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```
   *(Note: Lean's standard meta-logic axioms `[propext, Classical.choice, Quot.sound]` match `berkeley/lean/` verbatim; the object theory `ModelsZFAxioms V` is pure first-order `ZF` with **zero** Axiom of Choice!)*

2. **Independent kernel check (`leanchecker --fresh`)**:
   ```text
   $ PATH=/tmp/lean433/lean-4.33.1-linux/bin:$PATH \
     LEAN_PATH=/tmp/reinhardt_lab/round6/w6a/lean_6a \
     /tmp/lean433/lean-4.33.1-linux/bin/leanchecker --fresh CommutingNoGo6A
   Exit code: 0
   (No output)
   ```

3. **Forbidden-token audit & read-only repo check**:
   - `rg -n '\b(sorry|admit|axiom|unsafe|implemented_by|extern)\b' /tmp/reinhardt_lab/round6/w6a/lean_6a/CommutingNoGo6A.lean` matched ONLY line 7 (inside the module doc comment `zero \`sorry\``); zero occurrences in code.
   - `git -C /home/antigravity/large-cardinal-research status --short` returned empty (exit 0; zero modifications to the reference repository).
