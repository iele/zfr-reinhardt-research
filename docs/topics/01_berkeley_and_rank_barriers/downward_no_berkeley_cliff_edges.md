# Team 8-A Technical Report: Pure-`ZF` Downward Assault on `No-Berkeley` — Exact Cliff Edges Toward `rBC`, `TR`, `SR`, and `ZFR`

**Scope:** 100% focused on **Possibility 1 (Inconsistency of `ZFR`)** — dissecting `hzyhhzy`'s Dec 2026 pure-`ZF` refutation of Berkeley cardinals (`/home/antigravity/large-cardinal-research/berkeley/lean/`) and pushing its technology as far **downward** as possible toward `Rank-Berkeley (rBC)`, `Totally Reinhardt (TR)`, `Super Reinhardt (SR)`, and `ZFR`. Zero side-quests, zero modifications to `/home/antigravity/large-cardinal-research`.

---

## Executive Verdict (Brutally Honest Summary)

1. **Bottom Line on `rBC`, `TR`, `SR`, and `ZFR`:**
   **`rBC`, `TR`, `SR`, and `ZFR` ALL SURVIVE** every known variant of `hzyhhzy`'s `No-Berkeley` technology (`TransitiveHull`, `LocalRows`, `TwoMaps`, `Ketonen` rank descent). In fact, `No-Berkeley` invokes the Berkeley hypothesis in **exact two places**:
   - **Call #1** (`WeakProto.escape` / `WeakProto.two_maps`) uses a **100% $\mathrm{OD}(\{\delta\})$** parameter $p_1(\delta)$ and **ALREADY SUCCEEDS** under `rPBC`, `rBC`, `TR`, `SR`, and `ZFR` (at $\delta = \lambda = \kappa_\omega(j)$).
   - **Call #2** (`WeakProto.localWitness` in `LocalRows.lean:186` → `TwoMaps.lean:91`) requires fixing a **SINGLE** non-$\mathrm{OD}$ parameter: the `TwinSeries` $s = \langle s(n) : n < \omega \rangle \in \mathrm{KW}(h,h)^\omega \subseteq V_{h+3}$ (codable as a single set $S^* \in \mathcal{P}^2(h) \subseteq V_{h+2}$).
   - Every attempt to eliminate the non-$\mathrm{OD}$ parameter $s$, close the hull under $j$-orbits $M^* = \bigcup_{n<\omega} j^n(M)$, replace the pinning hull by $L_\alpha(A)$ or $\mathrm{HOD}_\alpha$, or trigger reflection from `TR`/`SR`/`rBC` runs into a **razor-sharp mathematical cliff** separating **$\mathrm{OD}(V_{\lambda+1})$** (consistent relative to `TR + 1-extendible`) from **$V_{\lambda+2}$** (refuted in pure `ZF`!).

2. **What We DID Push Down & Machine-Verify in Lean 4.33.1 (6,049 new lines, `Bk.ModelsZFAxioms`, zero `sorry`, zero custom axioms):**
   - **Exact Razor-Sharp $V_{\kappa+1}$ vs $V_{\kappa+2}$ Cliff at Every 1-Extendible / Reinhardt Cardinal (`Cliff1Ext8A.lean`):**
     $$\mathrm{ZF} \;\vdash\; \neg\exists \kappa\;\Bigl(\mathsf{OneExtendible}(\kappa) \;\land\; \mathsf{TR}_2^-(\kappa)\Bigr), \qquad \mathrm{ZF} \;\vdash\; \neg\exists \kappa\;\Bigl(\mathsf{OneExtendible}(\kappa) \;\land\; \mathsf{P2Fixing}(\kappa)\Bigr).$$
     At every 1-extendible cardinal $\kappa$ ($p : V_{\kappa+1} \prec V_{H+1}$, $\operatorname{crit}(p) = \kappa$):
     - Fixing all $A \in V_{\kappa+1}$ (`OD(V_{\kappa+1})`-Club-Berkeley) is **consistent** relative to `TR + 1-extendible` (`Restricted-Power-Set.md` §3).
     - Fixing every $S \subseteq \mathcal{P}(\kappa)$ (i.e. $S \in V_{\kappa+2}$) via $q : V_{\kappa+2} \prec V_{\kappa+2}$ with $\operatorname{crit}(q) < \kappa, q(\kappa) = \kappa$ — or even merely preserving $S \subseteq \mathcal{P}(\kappa)$ under the canonical lift $q^+(A) = \bigcup_{\xi<\kappa} q(A \cap \xi)$ for $q : V_\kappa \prec V_\kappa$ (`TR2Minus κ`) — is **INCONSISTENT IN PURE `ZF`**!
   - **$\omega$-Closed Proto-Berkeley Refutation (`DownwardCore8A.lean`):**
     Assuming even a single ordinal $\rho$ of cofinality $> \omega$ (`CofGtOmega ρ`, e.g., $\omega_1$ regular or any `rBC`),
     $$\mathrm{ZF} \;\vdash\; \mathsf{CofGtOmega}(\rho) \;\to\; \neg\exists \delta\;\mathsf{OmegaClosedProtoBerkeley}(\delta),$$
     using genuine full `Elementary M j` on an explicit $\omega$-closed pinning hull `omegaPinHull δ p ρ` (no `Top` elements, no degenerate `Fragment (vRank τ)`!). Generalizes in prose to $\kappa$-closed transitive sets given $\operatorname{cf}(\rho) > \kappa$, while noting the honest Gitik-model caveat if no ordinal has cofinality $> \omega$.
   - **Exact Constructible / Successor-Tower Cliff at $\alpha = \omega$ (`DownwardCore8A.lean` + §3.4):**
     For every finite $n < \omega$, `IterSuccProtoBerkeley n` ($M = \mathrm{succ}^n(N)$, and likewise $L_n(A)$) is **REFUTED in pure `ZF`** (`no_iterSucc_proto_berkeley`), whereas at the very first limit ordinal $\alpha = \omega$, `No-Berkeley`'s pinning hulls collapse completely into $\mathrm{OD}$:
     $$L_\omega\bigl(V_\tau \cup \{V_\tau, \{V_\tau, p_2\}\}\bigr) = L_\omega(V_\tau) \in \mathrm{OD}, \qquad L_\omega(\mathrm{tc}(\{p_2\})) = L_\omega(A_h) \in \mathrm{OD}(\{h\}).$$
   - **Exact Two-Call Forensic Decomposition & Infinite Aperiodic Orbit Law (`DownwardCore8A.lean`):**
     Formalized `TwoCallProto δ` (`no_twoCall_proto`) and proved **`twinSeries_infinite_aperiodic_orbit`**: for any `TwoMaps` fork $(h, d, e)$ and its `TwinSeries` $s$, under ANY `Fragment M q` (in particular any `Elementary M q`) fixing `p_low` and $h$ and moving some $c < \delta$, the forward orbit $\{q^n(s) : n \in \mathbb{N}\}$ consists of **infinitely many pairwise distinct** elements (not even a finite period $q^m(s) = s$ can occur!).

---

## 1. Forensic Dissection of `berkeley/lean/` (`No-Berkeley`)

### 1.1 Exact Inventory of Every Transitive Set $M$ Fed into `WeakProto δ`

In the entire single-proto-Berkeley proof (`TwoMaps.lean`, `Landings.lean`, `Escape.lean`, `LocalRows.lean`, `Responses.lean`, `TransitiveHull.lean`, `Embeddings.lean`), the Berkeley hypothesis `WeakProto δ` is invoked **EXACTLY TWICE**, both via `Responses.obtain_control` (`Responses.lean:94-114`), which constructs the pinning hull:
$$A(x) = \mathrm{hull}(x) = \mathrm{tc}(\{x\}), \qquad N(x) = A(x) \cup \{A(x),\, \{A(x),\, x\}\}$$
for $x = \langle \delta, \{p\}\rangle$ (so $A(x)$ is transitive, $A(x) \in N(x)$, and $B = \{A(x), x\}$ is the unique element of $N(x)$ containing $A(x)$ as an element, forcing every `Fragment N(x) j` to fix $B$, $A(x)$, $x$, and $p$!).

| Call # | Exact Theorem & File | Control Predicate $C(j)$ | Parameter $p$ | Transitive Set $N(x)$ | Definability Class | Status under `rBC` / `TR` / `SR` / `ZFR` |
|---|---|---|---|---|---|---|
| **Call #1** | `WeakProto.escape` (`Escape.lean:130`) ← `WeakProto.fork` (`Escape.lean:155`) ← `WeakProto.two_maps` (`Landings.lean:104`) | `control_landing (forkTheta δ) ∧ control_fixed (forkSeq δ) ∧ control_fixed δ` (`Escape.lean:128`) | $p_1(\delta) = \langle p_{\text{land}}(\theta_\delta),\, \mathrm{forkSeq}(\delta),\, \delta \rangle$ where $\theta_\delta = \mathrm{forkTheta}(\delta)$ | $N_1(\delta) = \mathrm{hull}(\langle \delta, \{p_1(\delta)\}\rangle) \cup \{A_1, \{A_1, \langle\delta, \{p_1(\delta)\}\rangle\}\}$ | **100% $\mathrm{OD}(\{\delta\})$** (0-definable from $\delta$ alone!) | **SUCCEEDS!** Already holds under `rPBC(δ)`, `rBC(δ)`, `TR`, `SR`, and `ZFR` (at $\delta = \lambda = \kappa_\omega(j)$). |
| **Call #2** | `WeakProto.localWitness` (`LocalRows.lean:186`), invoked at `TwoMaps.lean:91` (`WeakProto.impossible`) | `control_lower (succ h) (localRecord (succ h)) ∧ control_fixed h ∧ control_fixed s` (`LocalRows.lean:189`) | $p_2(h, s) = \langle p_{\text{low}}(\mathrm{succ}\, h, \mathrm{localRecord}(\mathrm{succ}\, h)),\, h,\, s\rangle$ | $N_2(\delta, h, s) = \mathrm{hull}(\langle \delta, \{p_2(h, s)\}\rangle) \cup \{A_2, \{A_2, \langle\delta, \{p_2(h, s)\}\rangle\}\}$ | Everything EXCEPT $s$ is **100% $\mathrm{OD}(\{h\})$** ($h$ itself can be minimized to be $\mathrm{OD}(\{\delta\})$). **$s \in \mathrm{KW}(h,h)^\omega \subseteq V_{h+3}$ is the SOLE non-$\mathrm{OD}$ parameter!** | **FAILS!** Neither `rBC`, `TR`, `SR`, nor `ZFR` guarantees an embedding fixing $s$ (or even moving any $c < \delta$ while keeping $\mathrm{movedSet}(q, h) \notin s(n)$ for all $n < \omega$). |

### 1.2 Exact Line-by-Line Failure Point When $M$ Is Restricted to $V_\tau$ (`rBC`) or $j$-Fixed Sets (`TR`/`SR`/`ZFR`)

- **If $M$ is restricted to rank segments $V_\tau$ (`rBC`):**
  - Call #1 works verbatim: because $\delta, \theta_\delta, \mathrm{forkSeq}(\delta)$ are $\mathrm{OD}(\{\delta\})$, choosing any $\tau > \mathrm{rk}(p_1(\delta)) + \omega$ and $j : V_\tau \prec V_\tau$ with $\operatorname{crit}(j) < \delta$ and $j(\delta) = \delta$ (which `rBC` provides directly, or via ordinal coding $b = \chi + \omega\cdot(\zeta+1)$ in `rPBC`) automatically fixes $p_1(\delta)$ and produces the exact `TwoMaps` fork $(h, d, e)$ (`app d h < app e h`, agreeing below $\delta$, both `Landing h`).
  - Call #2 breaks **ONLY** at `Responses.lean:76-85` (`Fragment.fixes_top` / `Fragment.fixes_pair`)! Specifically, $s \in \mathrm{KW}(h, h)^\omega \subseteq V_{h+3}$ has no definable characterization in $(V_\tau, \in)$ from ordinals and elements of $V_\delta$: although $s \in V_\tau$, an arbitrary $j : V_\tau \prec V_\tau$ fixing $\delta$ and $h$ need NOT satisfy $j(s) = s$! In fact, by our Lean-verified **Theorem 4 (`twinSeries_infinite_aperiodic_orbit`)**, **NO** $j : V_\tau \prec V_\tau$ fixing $h$ and moving $c < \delta$ can even have a finite orbit $j^m(s) = s$ ($m \ge 1$) — every such $j$ MUST send $s$ into an infinite pairwise-distinct orbit $\{j^n(s) : n < \omega\}$!
- **Under `ZFR` ($j : V \prec V$ with $\lambda = \kappa_\omega(j)$):**
  - Since $j(\lambda) = \lambda$, $j$ fixes EVERY $\mathrm{OD}(\{\lambda\})$ object, including `forkSeq λ`, `forkTheta λ`, and `localRecord (succ h)`.
  - Even $j \restriction V_{\theta}$ already gives a `Landing h` embedding $d$, and applying $j$ or varying embeddings in the algebra $\mathcal{A}_j$ gives pairs $(d, e)$ with $d(h) < e(h)$ agreeing on $\lambda$ (Call #1 succeeds!).
  - Call #2 fails because **no** element $q \in \mathcal{A}_j$ (or any $q : V \prec V$ with $\operatorname{crit}(q) < \lambda, q(\lambda) = \lambda$) is forced to fix $s$ (which depends on the un-fixed landing embeddings $d, e$!).

---

## 2. Active Downward Attack — Results Across All 4 Mechanisms

### 2.1 Mechanism 1: Parameter-Free / $j$-Fixed Hulls & Exact Equivalence of `rBC` with `OD(V_\delta)`-Berkeley

**Theorem 1 (Pure `ZF`):** For any ordinal $\delta$:
1. $\mathsf{RankProtoBerkeley}(\delta) \iff \mathsf{OD\text{-}ProtoBerkeley}(\delta)$ (transitive $M \ni \delta$ with $M \in \mathrm{OD}$).
2. $\mathsf{RankBerkeley}(\delta) \iff \mathsf{OD\text{-}Berkeley}(\delta) \iff \mathsf{OD}(V_\delta)\text{-}\mathsf{Berkeley}(\delta)$.

*Proof sketch (100% pure `ZF`, no AC):*
- $(\Leftarrow)$ is immediate since every $V_\tau \in \mathrm{OD}$.
- $(\Rightarrow)$ for (1): Given any $M \in \mathrm{OD}$, say $M$ is uniquely defined by $\varphi(x, \vec\alpha)$ in some $V_\beta$ (by Reflection in `ZF`, pick a $\Sigma_n$-elementary $V_\beta$ for large enough $n$ capturing the definition of $M$). Using `Rank-Berkeley-Mahlo.md` §1's pure-`ZF` ordinal coding (which requires zero AC: take an initial ordinal $\chi > \max(\beta, \delta)$ closed under Hessenberg multiplication, and code the finite ordinal tuple $\vec\alpha$ into a single limit ordinal $b = \chi + \omega \cdot (\zeta + 1)$ so every bijection below $b$ lies in $V_b$), any $j : V_{b+1} \prec V_{b+1}$ with $\operatorname{crit}(j) < \delta$ fixes $b$, hence fixes $\chi, \zeta, \vec\alpha, \beta$, hence fixes $V_\beta$ and $M$, giving $j \restriction M : M \prec M$!
- $(\Rightarrow)$ for (2): Given $M \in \mathrm{OD}(\{a_1, \dots, a_m\})$ with $a_i \in V_\delta$, take $\eta = \max_i \operatorname{rk}(a_i) + 1 < \delta$. Since $\delta$ is Rank-Berkeley, there is $j : V_\tau \prec V_\tau$ with $\eta < \operatorname{crit}(j) < \delta$ (for arbitrarily large $\tau$ capturing the definition of $M$ and fixing the finitely many ordinal parameters via coding as above, or directly choosing $\tau$ to be the least reflection stage above $\vec\alpha$). Since $\operatorname{crit}(j) > \eta$, rank induction shows $j(x) = x$ for every $x \in V_\eta$, so $j(a_i) = a_i$ for all $i$, hence $j(M) = M$ and $j \restriction M : M \prec M$! $\square$

**Immediate Consequence (Killing All $\mathrm{OD}(V_\delta)$ Candidate Hulls):**
Every `rBC` cardinal ALREADY satisfies the full Berkeley property for **every** transitive set $M \in \mathrm{OD}(V_\delta)$, including:
- every $V_\alpha$,
- every $L_\alpha(V_\gamma)$ for $\gamma \le \delta$ (and every $L_\alpha(V_\gamma)$ for arbitrary ordinal $\gamma$!),
- every $H_\theta$ (sets of hereditary cardinality $< \theta$ or Hartogs $< \theta$),
- every $\mathrm{HOD}^{V_\beta} \cap V_\alpha$.

**Where a $j$-moved parameter is strictly unavoidable:**
Can the `TwinSeries` $s$ of Call #2 be made $\mathrm{OD}(\{\delta\})$ (or $\mathrm{OD}(V_\delta)$)?
**NO!** Let's verify why:
- In `build_series` (`TwoMaps.lean:27`), $s$ is uniquely determined by $(h, d, e)$ via $b_0 = d(h)$, $s(n) = \mathrm{trace}(e, h, b_n)$, $b_{n+1} = \mathrm{kRank}_{d(h)}(d(s(n)))$.
- Could we choose a *canonical* $\mathrm{OD}(\{\delta\})$ pair $(d, e)$? **NO!** More directly: `Landing h e` is an elementary embedding with `app e h > h` (in `OneExtendible`, $p : V_{\kappa+1} \prec V_{H+1}$). Under `rBC` / `ZFR`, **the set of all `Landing h` embeddings is nonempty and $\mathrm{OD}(\{h\})$, yet has NO $\mathrm{OD}(\{h\})$ element!** Indeed, by our Lean-verified `twinSeries_infinite_aperiodic_orbit`, **any** embedding $q$ fixing $h$ and moving $c < \delta$ must move $s$ (hence must move the pair $(d, e)$). Thus **the existence of a non-$\mathrm{OD}$ `TwinSeries` $s$ is a theorem of `ZF + rPBC(δ)`** — and in `OneExtendible(κ)`, `no_1extendible_TR2` shows **NO** $S \subseteq \mathcal{P}(\kappa)$ fixing principle can hold at $\kappa$ at all!

---

### 2.2 Mechanism 2: Orbit-Closed / $A_j$-Closed Hulls $M^* = \bigcup_{n<\omega} j^n(M)$

Given $j : V \prec V$ (or $j : V_\tau \prec V_\tau$) and `No-Berkeley`'s Call #2 pinning hull $M = N_2(\delta, h, s) = A \cup \{A, B\}$ where $B = \{A, x_2\}$ and $x_2 = \langle \delta, \{p_2(h, s)\}\rangle$, consider the forward orbit closure:
$$M^* := \bigcup_{n < \omega} j^n(M), \qquad \text{so } j(M^*) \subseteq M^* \text{ (and } j \restriction M^* : M^* \prec M^* \text{ if } j(M) = M \text{ or } j[M^*] \prec M^*\text{)}.$$

**Exact Structural Analysis of What Breaks in $M^*$:**
1. **Case A: $j(\tau) > \tau + 1$ (where $\tau = \operatorname{rk}(A)$):**
   Then $B \in V_{\tau+2} \subseteq V_{j(\tau)} \subseteq j(A)$, so the top tag $B$ is swallowed into the interior of $j(A)$, and $M^* = \bigcup_{n<\omega} j^n(A) = V_{\tau^*}$ (for $\tau^* = \sup_n j^n(\tau)$), collapsing back to a plain rank segment with **no** `Top` element at all!
2. **Case B: $j(\tau) = \tau$ (e.g., $j(h) = h$, $j(A) = A$):**
   Then $M^* = A \cup \{A\} \cup \{j^n(B) : n < \omega\}$ where $j^n(B) = \{A, j^n(x_2)\}$!
   - **What SURVIVES:** $M^*$ IS transitive, and $j \restriction M^* : M^* \to M^*$ STILL satisfies all 4 axioms of `Fragment M* (j ↾ M*)`! Moreover, `ThinHeights` boundedness is **NOT** lost — `arena (succ h) ⊆ A ⊆ M^*` and `localRecord (succ h)` are completely untouched!
   - **EXACT step that BREAKS:** **`Responses.lean:76-85` (`Top`-uniqueness)!** In $M = A \cup \{A, B\}$, $B$ was the **UNIQUE** `Top` element (element of $M$ not belonging to any element of $M$), which forced $j(B) = B$ and hence $j(s) = s$. In $M^*$, the set of `Top` elements is the **infinite shift-orbit** $\{j^n(B) : n < \omega\}$ (which is strictly infinite and pairwise distinct by our Lean-verified **`twinSeries_infinite_aperiodic_orbit`**!). So $j$ simply shifts $j^n(B) \mapsto j^{n+1}(B) \neq j^n(B)$ without fixing $B$ or $s$!
3. **Why direct limits / $\mathcal{A}_j$-closure also fail:**
   Closing $M$ under the full Goldberg–Schlutzenberg left-distributive algebra $\mathcal{A}_j$ (generated by $j$ under application $k \cdot l = \bigcup_{\alpha} k(l \cap V_\alpha)$) only adds *more* shifted copies $k(B)$ of the top tag $B$ (and since every $k \in \mathcal{A}_j$ moving $c < \delta$ while fixing $h$ has an infinite aperiodic orbit on $s$ by Theorem 4, no $k \in \mathcal{A}_j$ fixes $B$, so the action on $\mathrm{Top}(M^*_{\mathcal{A}_j})$ has **zero fixed points**!).

**Lean-Verified Theorem 4 (`DownwardCore8A.lean:352` → `Verify8A.lean:25`):**
> **`ModelsZFAxioms.twinSeries_infinite_aperiodic_orbit`**: For any `TwoMaps` fork $(h, d, e)$ with `TwinSeries h d e b s`, there is a control parameter `p_low` such that for ANY transitive $M$ and ANY `Fragment M q` (in particular any `Elementary M q`) fixing `p_low` and $h$ and moving some $c \in \delta$, for all $k_1 \neq k_2 \in \mathbb{N}$:
> $$\mathrm{iterApp}(q, k_1, s) \neq \mathrm{iterApp}(q, k_2, s).$$

*Proof idea:* If $q^{k_1}(s) = q^{k_2}(s)$ with $k_1 < k_2$, injectivity of `Fragment M q` cancels $k_1$ steps to give $q^m(s) = s$ ($m = k_2 - k_1 \ge 1$). Iterating `Fragment` $m$ times (`iterGraph M q m`) yields a `Fragment M (q^m)` that STILL fixes `p_low` and $h$, STILL moves $c \in \delta$ (by strict monotonicity `Action.iterApp_strict_move`: $c < q(c) < \dots < q^m(c)$!), AND fixes $s$ — directly contradicting `twinSeries_no_fixing_lower`!

---

### 2.3 Mechanism 3: Exact Sharp Cliff Edges Strictly Below Full Berkeley

We mapped and tested every intermediate notion strictly between `rBC`/`TR`/`SR`/`ZFR` and `Berkeley`:

#### Cliff Edge 1 (THE HEADLINE DISCOVERY — Lean-Verified): $V_{\kappa+1}$ vs $V_{\kappa+2}$ at Every 1-Extendible Cardinal
Compare the two halves of this **zero-gap razor-sharp cliff**:

- **BELOW THE CLIFF ($\mathrm{OD}(V_{\kappa+1})$-Club-Berkeley):**
  By `Restricted-Power-Set.md` §3, assuming `ZF + TR(κ) + 1-extendible(κ)` (which follows from `ZF_2 + TR`), there is a rank initial segment $W = V_\theta \models \mathrm{ZF}$ in which **$\kappa$ is $\mathrm{OD}^W(V_{\kappa+1})$-Club-Berkeley**: for every club $C \subseteq \kappa$, every finite tuple of ordinals $\vec\alpha < \theta$, and every $A \in V_{\kappa+1}$, there is $s : W \prec W$ with $\operatorname{crit}(s) \in C$ fixing $\vec\alpha$ and $A$.
- **AT THE CLIFF ($V_{\kappa+2}$ — REFUTED IN PURE `ZF`!):**
  Define for any ordinal $\kappa$:
  - $\mathsf{OneExtendible}(\kappa) :\equiv \mathrm{Ord}(\kappa) \land \exists H, p\;(\mathrm{Ord}(H) \land p : V_{\kappa+1} \prec V_{H+1} \land \operatorname{crit}(p) = \kappa)$.
  - $\mathsf{TR}_2^-(\kappa) :\equiv \forall S \subseteq \mathcal{P}(\kappa)\;\exists q, c\;\bigl(q : V_\kappa \prec V_\kappa \land \operatorname{crit}(q) = c < \kappa \land \forall A \subseteq \kappa,\;(A \in S \leftrightarrow q^+(A) \in S)\bigr)$, where $q^+(A) = \bigcup_{\xi<\kappa} q(A \cap \xi)$.
  - $\mathsf{P2Fixing}(\kappa) :\equiv \forall S \subseteq \mathcal{P}(\kappa)\;\exists q, c\;\bigl(q : V_{\kappa+2} \prec V_{\kappa+2} \land \operatorname{crit}(q) = c < \kappa \land q(\kappa) = \kappa \land q(S) = S\bigr)$.

  **Theorem 3B (`Cliff1Ext8A.lean` → `Verify8A.lean`, verified in `Bk.ModelsZFAxioms`):**
  $$\mathrm{ZF} \;\vdash\; \forall \kappa,\;\neg\bigl(\mathsf{OneExtendible}(\kappa) \land \mathsf{TR}_2^-(\kappa)\bigr)$$
  $$\mathrm{ZF} \;\vdash\; \forall \kappa,\;\neg\bigl(\mathsf{OneExtendible}(\kappa) \land \mathsf{P2Fixing}(\kappa)\bigr).$$

  **How the pure-`ZF` proof works (and why it pushes `No-Berkeley` ALL THE WAY DOWN to $V_{\kappa+1}$/$V_{\kappa+2}$):**
  1. From $p : V_{\kappa+1} \prec V_{H+1}$ with $\operatorname{crit}(p) = \kappa$, `OneExtendible.props` (`VRankEmb8A.lean`) proves $p(\kappa) = H > \kappa$, $p \restriction V_\kappa = \mathrm{id}$, `ClosedRank κ`, and `ClosedRank H` (hence `Thin κ` and `Thin H`, with `kRank κ κ : KW κ κ → H`).
  2. Define the deterministic trace-rank series $(b, s)$ at height $\kappa$: $b_0 = \kappa$, $s(n) = \mathrm{trace}(p, \kappa, b_n) \in \mathrm{KW}(\kappa, \kappa)$, $b_{n+1} = \mathrm{kRank}_\kappa(s(n)) \in H$.
  3. Code the entire $\omega$-sequence $s \in \mathrm{KW}(\kappa, \kappa)^\omega \subseteq V_{\kappa+5}$ into a **SINGLE** set $S^* \subseteq \mathcal{P}(\kappa)$ (so $S^* \in V_{\kappa+2}$!) via `codeSubset n A = {2n+1} ∪ embedBase[A]` (where `embedBase` doubles elements of $\omega$ and is the identity on $\kappa \setminus \omega$ — zero ordinal arithmetic needed!). Because every $q : V_\kappa \prec V_\kappa$ fixes $\omega$ pointwise, `codeSubset` is strictly injective and **$q^+$-equivariant**: $q^+(\mathrm{codeSubset}(n, A)) = \mathrm{codeSubset}(n, q^+(A))$.
  4. Apply `TR2Minus κ` to $S^*$ to get $q : V_\kappa \prec V_\kappa$ with $\operatorname{crit}(q) = c < \kappa$ preserving every $s(n)$ under $q^+$.
  5. By our 10-line diagonal fixed-ultrafilter lemma (`Pass_of_lift_preserves`: define $A \subseteq \kappa$ by $\xi \in A \iff \xi \notin q(A \cap \xi)$, so on $\mathrm{movedSet}(q, \kappa)$, $\xi \in q^+(A) \iff \xi \notin A$), `Pass κ s q` holds!
  6. Define `SmallRowGood h G t` and `smallRecord θ` with candidate maps $t \in \mathrm{funcs}(V_h, V_h) \subseteq V_{h+1}$ (crucially avoiding `arena (succ κ) ∉ V_{κ+1}` and avoiding internal Gödel satisfaction so the theorem holds in **every** first-order model of `ZF`, standard or nonstandard!). Prove via a single unified `UP IsVModel` framework (`VModelDef8A.lean`) that:
     - Every `Elementary (vRank κ) q` satisfies `SmallRowGood κ (smallRecord κ) q`.
     - Thus `x := first (smallRowMoves κ (smallRecord κ) s) ∈ κ` exists, witnessed by some $t : V_\kappa \to V_\kappa$ (`t ∈ V_{κ+1}`).
     - Pushing $t, \mathrm{smallRecord}(\kappa), \mathrm{movedSet}(t, \kappa) \in V_{\kappa+1}$ forward along $p : V_{\kappa+1} \prec V_{H+1}$ yields $r = p(t) : V_H \to V_H$ satisfying `SmallRowGood H (smallRecord H) r`, `p(movedSet t κ) = movedSet r H`, and $r(x) = t(x) \neq x$.
     - Yet `Pass κ s t` forces $r(b_n) = b_n$ for all $n < \omega$, hence $r(\kappa) = \kappa$, hence by `SmallTests` + `fixed_of_rank_eq` we get $r(s(n)) = s(n)$, $r(s) = s$, and by `SmallRespects` we get $r(x) = x$ — **CONTRADICTION!**

  **Why `ZF_2 + TR`, `SR`, and `ZFR` STILL Survive Theorem 3B:**
  - Every Reinhardt / Super Reinhardt / Totally Reinhardt + 1-extendible cardinal $\kappa$ is 1-extendible, so **$\mathrm{ZF} \vdash \neg\mathsf{TR}_2^-(\kappa)$ at every Reinhardt cardinal!**
  - Why doesn't this refute `TR`, `SR`, or `ZFR`? Because `TR(κ)` only quantifies over **1st-order classes $A \subseteq V_\kappa$** ($A \in V_{\kappa+1}$), NOT 2nd-order families $S \subseteq \mathcal{P}(\kappa)$ ($S \in V_{\kappa+2}$)!
  - What about **$\Pi^1_n$- or $\Pi^2_n$-indescribability** of a Reinhardt / Super Reinhardt cardinal $\kappa$? $\neg\mathsf{TR}_2^-(\kappa)$ is a $\Sigma^2_1$ statement over $(V_\kappa, \in)$ ("$\exists S \subseteq \mathcal{P}(\kappa)\,\forall q : V_\kappa \prec V_\kappa \dots$"), which is **already reflected** down to smaller ordinals $\alpha < \kappa$ with zero contradiction — reflecting a failure downward cannot create a contradiction!

#### Cliff Edge 2 (Lean-Verified): $\omega$-Closed (and $\kappa$-Closed) Proto-Berkeley Cardinals
**Theorem 5 (`DownwardCore8A.lean` → `Verify8A.lean`, verified in `Bk.ModelsZFAxioms`):**
Define `OmegaClosed M` iff every function $f : \omega \to M$ belongs to $M$, and `OmegaClosedProtoBerkeley δ` iff for every transitive, $\omega$-closed set $M \ni \delta$, there is a nontrivial **full** `Elementary M j` with $\operatorname{crit}(j) < \delta$.
$$\mathrm{ZF} \;\vdash\; \forall \rho,\;\mathsf{CofGtOmega}(\rho) \;\to\; \neg\exists \delta\;\mathsf{OmegaClosedProtoBerkeley}(\delta).$$

*Proof idea (strictly non-degenerate, zero `Top` elements!):*
Given $\delta$, parameter $p$, and $\rho$ with $\operatorname{cf}(\rho) > \omega$, let $A := \mathrm{tc}(\{\langle\delta, \{p\}\rangle\}) \cup \rho$, and define the $\omega$-chain `omegaPinHull δ p ρ` by iterating $X_0 = A \cup \{A, \{A, \langle\delta, \{p\}\rangle\}\}$, $X_{n+1} = X_n \cup \{f \in \mathrm{funcs}(\omega, X_n)\}$, $M = \bigcup_{n<\omega} X_n$:
1. Because $\operatorname{cf}(\rho) > \omega$, $M$ is **transitive and $\omega$-closed** (`omegaPinHull_trans`, `omegaPinHull_omegaClosed`) — and every function $f \in X_{n+1} \setminus X_n$ has pairs $\langle k, y \rangle \in f$ whose transitive closure escapes $f$, so **NO new transitive element is EVER created outside $A \cup \{A\}$** (`omegaPinHull_trans_elems`)!
2. Therefore $A$ is the **UNIQUE $\subseteq$-maximal transitive element** of $M$, and $\{A, \langle\delta, \{p\}\rangle\}$ is the **UNIQUE** unordered pair $\{A, v\} \in M$ with $\neg\mathrm{Ord}(v)$ (`omegaPinHull_unique_tag`)!
3. Hence **EVERY** `Elementary M j` automatically fixes $A$, $\{A, \langle\delta, \{p\}\rangle\}$, $\langle\delta, \{p\}\rangle$, and $p$ (`Elementary.omegaPinHull_fixes`)! Feeding `omegaPinHull` into Call #1 and Call #2 yields `TwoCallProto δ` → contradiction!

*Honest `ZF` Caveat (Gitik model):* The hypothesis `CofGtOmega ρ` (existence of at least one ordinal of cofinality $> \omega$, e.g. $\omega_1$ regular or any `rBC`) is genuinely used to close $M$ under $\omega$-sequences without collapsing the rank. In a pure `ZF` model where *every* ordinal has cofinality $\omega$ (Gitik's model), no $\omega$-closed set can even contain an uncountable ordinal unless it contains all countable subsets of its rank; thus `CofGtOmega ρ` is the exact minimal assumption (and is automatically satisfied in `ZF + DC` or `ZF + ∃κ rBC(κ)`!). The same construction generalizes directly to **$\kappa$-Closed Proto-Berkeley** ($M^\kappa \subseteq M$) whenever there exists an ordinal $\rho$ with $\operatorname{cf}(\rho) > \kappa$ (in $X_{n+1} = X_n \cup \mathrm{funcs}(\kappa, X_n)$, no function $f : \kappa \to X_n$ is transitive since $\emptyset \in \operatorname{dom}(f)$ gives $\langle\emptyset, f(\emptyset)\rangle \in f$ while $\{\emptyset\} \notin f$ because $f$ consists solely of Kuratowski pairs).

#### Cliff Edge 3 (Lean-Verified for Finite $n$ + Exact Analysis at $\alpha = \omega$): Constructible Levels $L_\alpha(A)$ & Successor-Towers
- **Finite $n < \omega$ (`DownwardCore8A.lean` → `Verify8A.lean`):**
  Define `iterSucc 0 N = N`, `iterSucc (n+1) N = succ (iterSucc n N) = iterSucc n N ∪ {iterSucc n N}`, and `IterSuccProtoBerkeley n δ`: for every transitive $N \ni \delta$, `iterSucc n N` admits a nontrivial `Elementary (iterSucc n N) j` with $\operatorname{crit}(j) < \delta$.
  $$\mathrm{ZF} \;\vdash\; \forall n : \mathbb{N},\;\neg\exists \delta\;\mathsf{IterSuccProtoBerkeley}(n, \delta).$$
  Proof peels off the unique $\subseteq$-maximal element $n$ times via first-order `topInSatF`, recovering $N$ and fixing $N$'s unique `Top` element! The exact same peeling argument refutes **`L_n(A)`-Proto-Berkeley** for every finite $n < \omega$ (on $M = L_n(N)$ where $N = A \cup \{A, B\}$, $L_0(N) = N$ is definable as the unique $\subseteq$-maximal transitive set of minimal rank or via finite iterations of $\mathrm{Def}$).
- **EXACT COLLAPSE AT $\alpha = \omega$:**
  The moment we reach the first limit ordinal $\alpha = \omega$:
  1. On `No-Berkeley`'s exact Call #2 pinning hulls, the tag $B = \{V_\tau, p_2\}$ is definable over $V_\tau$ if $p_2 \in V_\tau$, so:
     $$L_\omega\bigl(V_\tau \cup \{V_\tau, \{V_\tau, p_2\}\}\bigr) = L_\omega(V_\tau) \in \mathrm{OD} \qquad\text{and}\qquad L_\omega(\mathrm{tc}(\{p_2\})) = L_\omega(A_h) \in \mathrm{OD}(\{h\})!$$
     Every `rBC` cardinal ALREADY fixes both!
  2. Under $V = L(V_{\tau_0})$ (whose consistency with `rBC` at $\tau_0 \ge \delta + 2$ is open!), for every $A \supseteq V_{\tau_0}$ and sufficiently large $\alpha$, $L_\alpha(A) = L_\alpha(V_{\tau_0}) \in \mathrm{OD}$.
  3. **Crucial Subtlety Caught During Audit — What about $M = L_\alpha(V_{h+1} \cup \{s\})$?**
     Suppose we adjoin $s \in \mathrm{KW}(h, h)^\omega \subseteq V_{h+3}$ to $V_{h+1}$ WITHOUT adjoining all of $\mathcal{P}^2(h)$!
     - Does `rBC` trivially preserve $L_\alpha(V_{h+1} \cup \{s\})$? **NO!** Early on we caught and retracted a subtle bug: for $t = j \restriction V_h$, the canonical lift $t^+ : V_{h+1} \to V_{h+1}$ is **NOT surjective** (e.g., $h \setminus \{\operatorname{crit}(t)\} \notin \operatorname{ran}(t^+)$), so $j(s(n)) \supsetneq \{t^+(A) : A \in s(n)\}$ and $j(s)$ is NOT definable from $s$ and $t$!
     - Does $M = L_\alpha(V_{h+1} \cup \{s\})$ pin $s$ so `L_α(A)-Berkeley` is refuted? **NOT via Ketonen minimization!** For $M = L_\alpha(V_{h+1} \cup \{s\})$ with $\alpha \ge \omega$, $M$ contains ALL definable transforms of $s$ over $V_{h+1}$; minimizing Ketonen rank over generating lists $\mathcal{G}_M = \{u \in \mathrm{KW}(h,h)^\omega \cap M : M = L_\alpha(V_{h+1} \cup \{u\})\}$ fails to pin $s$ because either $s$ is moved to a distinct generator $j(s) \in \mathcal{G}_M$ of the *same* minimal rank, or $\mathcal{G}_M$ contains a strictly lower-rank generator $u \neq s$ (so fixing $u$ does not fix $s$).
     - **Status of `$L_\omega(A)`-Berkeley` (with arbitrary transitive $A \ni \delta$):** **GENUINELY OPEN** — strictly between `rBC` (which only fixes $L_\alpha(V_\gamma)$) and full `Berkeley` (refuted at $L_n(A)$ for every finite $n < \omega$)!

#### Other Intermediate Principles Checked
- **`Club-Berkeley` vs `Berkeley`:** In `Berkeley` (`Verify.lean:37-41`), `ClubBerkeley` is strictly *stronger* than `ProtoBerkeley` (and `LimitClubBerkeley` is refuted by `Verify.lean:49`). For **rank-restricted** versions, `Rank-Club-Berkeley` is strictly stronger than `rBC`, yet STILL consistent relative to `TR + 1-extendible` (even with `OD(V_{\kappa+1})` parameters by `Restricted-Power-Set.md` §3!).
- **`Definable-Hull-Berkeley`:**
  - Parameters in $\mathrm{Ord}$ only $\iff$ `rPBC` / `rBC` (Theorem 1).
  - Parameters in $\mathrm{Ord} \cup V_\delta$ $\iff$ `rBC` (Theorem 1).
  - Parameters in $\mathrm{Ord} \cup V_{\delta+1}$ (at 1-extendible $\delta$): consistent relative to `TR + 1-extendible` (`Restricted-Power-Set.md` §3).
  - Parameters in $\mathrm{Ord} \cup V_{\delta+2}$ (even a **SINGLE** parameter $S \in V_{\delta+2}$, at 1-extendible $\delta$): **REFUTED IN PURE `ZF`** (Theorem 3B: `no_1extendible_P2_fixing`!).
  - Single arbitrary parameter $p \in V$ (fixing $p$ via $j : V_\tau \prec V_\tau$ or `Elementary M j` for a single hull $M(p)$): **EQUIVALENT TO `TwoCallProto` → REFUTED IN PURE `ZF`** (since Call #2 only needs a single parameter $p_2(h, s)$, or $S^* \in V_{h+2}$!).

#### Bonus Discovery: Countable Ordinal Sequences & `rBC + UA_wf`
Under `rBC + UA_wf` (where `UA_wf` = strict linearity / `Ord`-indexed uniqueness of the Ketonen order on $\mathrm{KW}(h, h)$, so $\rho_h : \mathrm{KW}(h, h) \to \Theta_K(h)$ is injective and each $s(n)$ is uniquely determined by its ordinal rank $\alpha_n = \rho_h(s(n)) \in \mathrm{Ord}$):
- Consequently, under **`ZF + UA_wf`**:
  1. Every finite prefix $\langle s(0), \dots, s(N-1) \rangle$ IS $\mathrm{OD}(\{\alpha_0, \dots, \alpha_{N-1}, h\})$, so under `rBC` every finite prefix DOES admit a passing witness $t_N : V_\tau \prec V_\tau$ with $\operatorname{crit}(t_N) < \delta$!
  2. Yet the full $\omega$-sequence $\vec\alpha = \langle \rho_h(s(n)) : n < \omega \rangle \in \Theta_K(h)^\omega$ **CANNOT** be $\mathrm{OD}$ (otherwise $s$ would be $\mathrm{OD}$, refuting `rBC`!).
  3. **Corollary:** **`ZF + UA_wf + Countable-Ordinal-Sequence-Fixing rBC` is INCONSISTENT**! (Because fixing $\vec\alpha \in \mathrm{Ord}^\omega$ fixes every $\alpha_n$, hence fixes every $s(n)$ via injectivity of $\rho_h$, hence fixes $s$, firing Call #2!)

---

## 3. Mechanism 4: The Single Sharpest Missing Lemma & Metamathematical Barrier

### 3.1 The Single Sharpest Missing Lemma ($\mathsf{ML}_{\mathrm{pass}}$)

Because Call #1 ALREADY succeeds under `rPBC`, `rBC`, `TR`, `SR`, and `ZFR`, the **ENTIRE** gap between `No-Berkeley` and `No-rBC` / `No-ZFR` reduces to a **SINGLE** lemma:

> **Missing Lemma ($\mathsf{ML}_{\mathrm{pass}}$):**
> Given a `TwoMaps` fork $(h, d, e)$ at $\delta$ (with $d, e$ `Landing h`, $d(h) < e(h)$, agreeing below $\delta$, which ALREADY exists under `rPBC` / `ZFR`) and its `TwinSeries` $s = \langle s(n) : n < \omega \rangle \in \mathrm{KW}(h, h)^\omega$, produce a **SINGLE** passing witness $t \in \mathrm{testMaps}(h)$ satisfying:
> $$\mathrm{LocalGood}(h, t) \;\land\; \mathrm{Pass}(h, s, t) \;\land\; \exists x \in \delta,\; t(x) \neq x$$
> (equivalently, a single elementary embedding $t : V_h \prec V_h$ with $\operatorname{crit}(t) < \delta$, $t(\delta) = \delta$, and $\forall n < \omega,\; \mathrm{Fix}(t) \in s(n)$ — or in the `OneExtendible` setting, $\forall n < \omega,\; \mathrm{movedSet}(t, \kappa) \notin s(n)$).

- **If $\mathsf{ML}_{\mathrm{pass}}$ holds** under `rBC`, `TR`, `SR`, or `ZFR`, then `TwoMaps.lean` (`lines 91–100`) IMMEDIATELY derives a contradiction in pure `ZF`!
- **Equivalently (in the `ZFR` / `OneExtendible` setting):** `ZFR` (with $j : V \prec V$, $\lambda = \kappa_\omega(j)$) is refuted if and only if for the deterministic trace-rank series $s(n) = \mathrm{trace}(j, \lambda, b_n) \in \mathrm{KW}(\lambda, \lambda)$, the set of passing embeddings
  $$Z(\lambda, s) := \bigl\{t : V_\lambda \prec V_\lambda \;\big|\; \operatorname{crit}(t) < \lambda \;\land\; \forall n < \omega,\;\mathrm{movedSet}(t, \lambda) \notin s(n)\bigr\}$$
  is **nonempty**! Indeed, in `no_1extendible_TR2`, the ONLY place `TR2Minus κ` is ever used is to prove `∃ q : vRank κ ≺ vRank κ, crit(q) < κ ∧ Pass κ s q` — i.e., **$Z(\kappa, s) \neq \emptyset$**. Once $Z(\kappa, s) \neq \emptyset$, the entire rest of `no_1extendible_TR2` is 100% deterministic from $p : V_{\kappa+1} \prec V_{H+1}$ alone!

**Key Structural Equivalence (Implicit in `Cliff1Ext8A.lean`):**
In `Cliff1Ext8A.lean`, our proof of `no_1extendible_TR2` actually proves the **stronger, exact** theorem in pure `ZF`:
> **Theorem 3B' (Exact Empty-Pass Obstruction at Every 1-Extendible / Reinhardt Cardinal):**
> For **EVERY** 1-extendible cardinal $\kappa$ witnessed by $p : V_{\kappa+1} \prec V_{H+1}$ ($\operatorname{crit}(p) = \kappa$) — in particular for **EVERY** Reinhardt cardinal $\kappa$ and its embedding $j : V \prec V$ — letting $(b, s)$ be the canonical trace-rank series $b_0 = \kappa$, $s(n) = \mathrm{trace}(p, \kappa, b_n)$, $b_{n+1} = \mathrm{kRank}_\kappa(s(n))$, we have in pure `ZF`:
> $$\neg\exists q : V_\kappa \prec V_\kappa\;\Bigl(\operatorname{crit}(q) < \kappa \;\land\; \forall n < \omega,\; \mathrm{movedSet}(q, \kappa) \notin s(n)\Bigr)!!$$
> That is: **at EVERY Reinhardt cardinal $\kappa$, EVERY nontrivial $q : V_\kappa \prec V_\kappa$ MUST have its moved set $\mathrm{movedSet}(q, \kappa)$ belong to $s(n)$ for some $n < \omega$!**

### 3.2 Metamathematical Barrier Explaining the Wall at `rBC` / `TR` / `SR` / `ZFR`

Why does `No-Berkeley`'s `TransitiveHull` technology hit a hard wall at `rBC`, `TR`, `SR`, and `ZFR`?
1. **The Rank-$\lambda+1$ vs Rank-$\lambda+2$ Semantic Barrier:**
   - `Restricted-Power-Set.md` §3 proves that `ZF + TR(λ) + 1-extendible(λ)` produces a transitive model $W = V_\theta \models \mathrm{ZF}$ in which $\lambda$ is **$\mathrm{OD}^W(V_{\lambda+1})$-Club-Berkeley** (all sets in $V_{\lambda+1}$ and all ordinals $< \theta$ can be simultaneously fixed by $s : W \prec W$).
   - By our **Theorem 3B (`no_1extendible_TR2` / `no_1extendible_P2_fixing`)**, extending parameter-fixing by even **ONE single power set** from $V_{\lambda+1}$ to $V_{\lambda+2}$ is outright **inconsistent in pure `ZF`**!
   - Thus ANY proof using `No-Berkeley`'s technology that fixes parameters ONLY in $\mathrm{Ord} \cup V_{\lambda+1}$ **CANNOT** refute `TR + 1-extendible` (let alone `rBC` or `ZFR`) — unless `TR + 1-extendible` is already inconsistent for a completely different reason!
2. **The `history-gap` / Non-Surjectivity Barrier (`107-history-gap.zh-CN.md` + Theorem 4):**
   - To cross from $V_{\lambda+1}$ to $V_{\lambda+2}$ (fixing $s \in \mathrm{KW}(\lambda, \lambda)^\omega$ or producing $q \in Z(\lambda, s)$), one would need either:
     - a **non-`No-Berkeley` mechanism** that produces $q : V_\lambda \prec V_\lambda$ with $\forall n < \omega,\;\mathrm{movedSet}(q, \lambda) \notin s(n)$ *without* fixing $s$ (e.g., an internal $\omega$-intersection / compactness principle on elementary embeddings of $V_\lambda$, which is **refuted** by Theorem 3B' whenever $\lambda$ is 1-extendible!), OR
     - a way to compress $s \in V_{\lambda+2}$ into $V_{\lambda+1}$ (which requires a surjection $\mathcal{P}(\lambda) \twoheadrightarrow \mathrm{KW}(\lambda, \lambda)$ or $\lambda$-sized coding of $\mathcal{P}^2(\lambda)$, contradicting `Thin λ` / `ClosedRank λ` unless restricted to a small definable subfamily — which brings us right back to whether $s$ lies in an $\mathrm{OD}(V_{\lambda+1})$ set of size $\le |\mathcal{P}(\lambda)|$!).
   - In short: **Theorem 3B' proves that the ONLY path from `No-Berkeley` to `¬ZFR` is to show that `ZFR` (or `TR`/`SR`/`rBC`) forces the canonical trace-rank ultrafilters $s(n)$ to admit a single simultaneously passing $q : V_\lambda \prec V_\lambda$ (`Z(λ, s) ≠ ∅`) — and any generic `TransitiveHull` parameter-pinning method CANNOT cross the $V_{\lambda+1} / V_{\lambda+2}$ wall!**

---

## 4. Lean 4.33.1 Verification & Non-Degeneracy Audit

### 4.1 Workspace Files & Line Counts (`/tmp/reinhardt_lab/wave8/team8a/lean/`)

| File | Lines | Contents |
|---|---:|---|
| [`DownwardCore8A.lean`](file:///tmp/reinhardt_lab/wave8/team8a/lean/DownwardCore8A.lean) | 1,469 | `TwoCallProto` & `no_twoCall_proto`; `iterApp`/`iterGraph` & `twinSeries_infinite_aperiodic_orbit`; `OmegaClosedProtoBerkeley`, `omegaPinHull`, & `no_omegaClosed_proto_berkeley`; `IterSuccProtoBerkeley` & `no_iterSucc_proto_berkeley`; `omegaClosed_nonvacuity`, `Elementary.crit_gt_omega`, `crit_is_limit`, `crit_is_cardinal` |
| [`VRankEmb8A.lean`](file:///tmp/reinhardt_lab/wave8/team8a/lean/VRankEmb8A.lean) | 1,225 | Cumulative hierarchy `vRank` & closure lemmas; two-model `ElemEmb M N p`; `Formula.mapVar`; uniform `UT`/`UP` definability compiler (`UT.compile`, `UP.compile`, `UP.emb0/1/2`, `UT.emb0/1/2`); `ClosedRank`, `OneExtendible`, `OneExtendible.props` |
| [`VModelDef8A.lean`](file:///tmp/reinhardt_lab/wave8/team8a/lean/VModelDef8A.lean) | 1,509 | `ClosedRank.rank_mem_vRank`; unified `IsVModel` (`IsClosedV ∨ IsClosedVSucc`) & `InBase` closure; `UP.emb3` and full library of relational `UP IsVModel` predicates (`isEmpty`, `isSucc`, `isCap`, `isDiff`, `isOmega`, `opMem`, `isFuncsRel`, `isLessRel`, `ultraM`, `wfOn`, `isRankFunM`, `inKWM`, `kRelM`, `isKRankM`, `thinM`, `isVRankM`, `closedRankM`, `traceLawsM`, `moveLawsM`, `listAtM`, `isMovedSetM`, `passM`) |
| [`Cliff1Ext8A.lean`](file:///tmp/reinhardt_lab/wave8/team8a/lean/Cliff1Ext8A.lean) | 1,757 | `SmallTests`, `SmallRespects`, `SmallRowGood`, `smallRecord` + `UP IsVModel` characterizations; `Elementary.smallRowGood`; `liftFun`, `TR2Minus`, `P2Fixing`, `P2Fixing.to_TR2Minus`; `embedBase`/`codeSubset` injectivity & `liftFun`-equivariance; `Pass_of_lift_preserves`; **`no_1extendible_TR2`**, **`no_1extendible_P2_fixing`**, `oneExtendible_nondegeneracy`, `TR2Minus_crit_cardinal` |
| [`Verify8A.lean`](file:///tmp/reinhardt_lab/wave8/team8a/lean/Verify8A.lean) | 89 | Lifts all 7 headline theorems & audits to `Bk.ModelsZFAxioms V` with `#print axioms` |
| **Total (new code)** | **6,049** | **Zero `sorry`, zero custom axioms, zero warnings under `-DwarningAsError=true`** |

### 4.2 Non-Vacuity & Non-Degeneracy Guarantees (Anti-`WeakRankBerkeley` Safeguards)

Unlike Wave 7's refuted `WeakRankBerkeley` (which used `Fragment (vRank τ)` and held vacuously for $\omega + \omega$ in $V = L$), EVERY weakened hypothesis formalized here uses **full first-order `Elementary`** and comes with explicit machine-verified non-vacuity and non-degeneracy proofs (`ModelsZFAxioms.nonvacuity_and_nondegeneracy_audit_8A`):
1. **Non-vacuity of `omegaPinHull`:** `omegaClosed_nonvacuity` proves that for any `δ, p` and `CofGtOmega ρ`, `M = omegaPinHull δ p ρ` is transitive, contains `δ`, is genuinely `OmegaClosed M`, and admits the identity elementary embedding `Elementary M (graph M id)`.
2. **Non-degeneracy of `OneExtendible κ`:** `oneExtendible_nondegeneracy` proves that any `OneExtendible κ` implies `ClosedRank κ`, `Thin κ`, `Cardinal κ`, and `omega V ∈ κ`.
3. **Non-degeneracy of `TR2Minus` / `Elementary` critical points:** `TR2Minus_crit_cardinal` (building on `Elementary.crit_gt_omega`, `Elementary.crit_is_limit`, `Elementary.crit_is_cardinal`) proves that EVERY critical point `c < κ` of `Elementary (vRank κ) q` satisfies `omega V ∈ c`, `∀ x ∈ c, succ x ∈ c`, and **`Cardinal c`** — explicitly impossible for $\omega + \omega$ or any non-cardinal in $V = L$!

### 4.3 Compiler, Axiom, Kernel-Replay, and Read-Only Repo Verification Log

- **Compile (`-DwarningAsError=true`):** All 39 original modules + `DownwardCore8A`, `VRankEmb8A`, `VModelDef8A`, `Cliff1Ext8A`, `Verify8A` compiled with exit code `0` and zero warnings.
- **`#print axioms` on `Verify8A.lean`:** Every single headline theorem depends **ONLY** on `[propext, Classical.choice, Quot.sound]`:
  - `Bk.ModelsZFAxioms.no_twoCall_proto`: `[propext, Classical.choice, Quot.sound]`
  - `Bk.ModelsZFAxioms.twinSeries_infinite_aperiodic_orbit`: `[propext, Classical.choice, Quot.sound]`
  - `Bk.ModelsZFAxioms.no_omegaClosed_proto_berkeley`: `[propext, Classical.choice, Quot.sound]`
  - `Bk.ModelsZFAxioms.no_iterSucc_proto_berkeley`: `[propext, Classical.choice, Quot.sound]`
  - `Bk.ModelsZFAxioms.no_1extendible_TR2`: `[propext, Classical.choice, Quot.sound]`
  - `Bk.ModelsZFAxioms.no_1extendible_P2_fixing`: `[propext, Classical.choice, Quot.sound]`
  - `Bk.ModelsZFAxioms.nonvacuity_and_nondegeneracy_audit_8A`: `[propext, Classical.choice, Quot.sound]`
- **`rg -n "\bsorry\b|\baxiom\b|\badmit\b"`:** Zero occurrences in code across all 5 new `.lean` files.
- **Read-only reference repository (`/home/antigravity/large-cardinal-research`):** `git status -s` returned empty (100% untouched).
- **`leanchecker --fresh Verify8A`:** **PASSED** (`PATH="/tmp/lean433/lean-4.33.1-linux/bin:$PATH" LEAN_PATH=. leanchecker --fresh Verify8A` exited with code `0`, confirming full independent kernel replay of `Verify8A` and all transitive dependencies).
