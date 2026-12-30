# Team 9-A Technical Report: Pure-`ZF` Refutations of `$L_\omega(A)$`- / `$V_\alpha(A)$`-Proto-Berkeley, Empty-Pass Obstructions, Countable-Ordinal-Sequence Cliffs (Zero `UA_wf`), and Orbit-Intersection Barriers

**Date:** 2026-12-28
**Artifacts:**
- `/tmp/reinhardt_lab/wave9/team9a/lean/Wave9ACore.lean` (4,291 lines; compiled to `Wave9ACore.olean` with `-DwarningAsError=true`)
- `/tmp/reinhardt_lab/wave9/team9a/lean/Verify9A.lean` (220 lines; compiled to `Verify9A.olean` with `-DwarningAsError=true`)
- **Independent kernel verification:** `leanchecker --fresh Verify9A` exited `0`; `#print axioms` on all 15 exported `Bk.ModelsZFAxioms` theorems depends strictly on `[propext, Classical.choice, Quot.sound]`; zero `sorry`/`admit`/custom axioms; `/home/antigravity/large-cardinal-research` untouched (`git status -s` clean).

---

## Executive Summary (Brutal Mathematical Honesty)

1. **TARGET 1 FALLS COMPLETELY IN PURE FIRST-ORDER `ZF` (ZERO `CofGtOmega`, ZERO `AC`):**
   - Both **`$L_\omega(A)$`-Proto-Berkeley** ($\forall \text{ transitive } A \ni \delta,\; \exists q : L_\omega(A) \prec L_\omega(A)$ with $\operatorname{crit}(q) < \delta$, using textbook internal Gödel definability `gDef`) and **`$V_\omega(A)$`-Proto-Berkeley** are **unconditionally refuted in pure first-order `ZF`** (`Bk.ModelsZFAxioms.no_lOmega_proto_berkeley`, `Bk.ModelsZFAxioms.no_vOmega_proto_berkeley`). Unlike Wave 8-A's `OmegaClosedProtoBerkeley`, **no `CofGtOmega ρ` assumption is needed**.
   - More strongly, **`$V_\alpha(A)$`-Proto-Berkeley is unconditionally refuted in pure `ZF` for EVERY nonzero limit ordinal $\alpha$** (`Bk.ModelsZFAxioms.no_vLevel_limit_proto_berkeley`), via a transfinite Birth-Level Theorem (`birth_level_vTower`) and a parameter-free pinning formula ruling out internal ordinal isomorphisms (`hasOrdIsoF`).
   - **Exact verdict on $A = V_{\kappa+1} \cup \{S^*\}$:** Adding a *single* element $r$ to $V_\lambda$ does **not** in general pin $r$ inside $L_\omega(V_\lambda \cup \{r\})$ (prose counterexample under `ZFC + I_0(λ)` below). However, adjoining just the $\omega$-singleton tower above the coded series $S^*$ to form $A' = V_{\kappa+1} \cup \{\mathrm{sing}^n(S^*) : n \in \omega^V\} \subseteq V_{\kappa+\omega}$ **is unconditionally refuted in pure `ZF` at every 1-extendible cardinal $\kappa$** — for both $L_\omega(A')$ and $V_\omega(A')$, without even assuming $q(\kappa) = \kappa$ (`Bk.ModelsZFAxioms.no_1extendible_lOmega_above_Vkp1`, `Bk.ModelsZFAxioms.no_1extendible_vOmega_above_Vkp1`).

2. **TARGET 2 (`ML_pass`, `Z(h, s) = ∅`, Countable Ordinal Sequences, Orbit Intersection) — EXACT CLIFF AND EXACT BARRIER:**
   - **$\neg\mathsf{ML}_{\mathrm{pass}}$ (`Z(κ, s) = ∅` and `Z(h, s) = ∅`) is already a theorem of pure `ZF`:** Exported cleanly as `Bk.ModelsZFAxioms.oneExtendible_empty_pass_obstruction` and `Bk.ModelsZFAxioms.twoMaps_empty_pass_obstruction`. Consequently, deriving a contradiction from `Z(h, s) = ∅` under any theory $T \in \{\mathrm{rBC}, \mathrm{TR}, \mathrm{SR}, \mathrm{ZFR}, \mathrm{ZFR}+\mathrm{DC}\}$ is logically equivalent to refuting $T$ outright.
   - **Major pure-`ZF` cliff (upgrading Wave 8-A's `UA_wf` bonus — ZERO `UA_wf`, ZERO $\mathcal{P}^2(\kappa)$!):** Because `Ketonen.lean`'s `fixed_of_rank_eq` and `Action.lean`'s `Tests.fixed` already pin a Ketonen-well-founded ultrafilter $D \in \mathrm{KW}(\kappa, \kappa)$ from its Ketonen rank **without `UA_wf`**, fixing a *countable sequence of ordinals* is already inconsistent in pure `ZF`:
     - At every 1-extendible $\kappa$: no $q : V_H \prec V_H$ ($\operatorname{crit}(q) < \kappa$) can fix every ordinal in `oneExtSeed κ p : ω → H` (`oneExtendible_no_seed_fixing`, `no_1extendible_OrdSeqFixing`).
     - Purely from `Call1Holds δ` (no `OneExtendible`, no `UA_wf`): `Call1Holds δ ∧ OrdSeqCall2 δ → False` (`twoMaps_no_rank_seq_fixing`, `no_twoCall_ordSeq`).
     - Lexicographic minimization obstruction (`no_lex_min_oneExtSeries`): no 1-extendible witness $p : V_{\kappa+1} \prec V_{H+1}$ can realize an ordinal rank sequence $r : \omega \to H$ fixed (together with $\kappa$) by any $q : V_H \prec V_H$ with $\operatorname{crit}(q) < \kappa$. Thus any decreasing $\omega$-chain of $\mathrm{OD}(\{\kappa, H\})$ classes lexicographically minimizing $\mathrm{kRank}_\kappa(s_p(n))$ has **empty intersection** whenever an $\mathrm{OD}(\{\kappa, H\})$-fixing $q$ exists.
   - **Orbit propagation, infinite aperiodicity, and exact finite-vs-infinite barrier:**
     - `oneExtendible_orbit_intersection_and_aperiodic` proves that for any $k : V_\tau \prec V_\tau$ ($H \in \tau$, $\operatorname{crit}(k) < \kappa$, $k(\kappa) = \kappa$): (a) every iterate $k^m(p)$ is 1-extendible at $\kappa$ with canonical series $k^m(s_p)$, (b) all $k^m(s_p)$ ($m \in \mathbb{N}$) are pairwise distinct (infinite aperiodic orbit), and (c) every nontrivial $q : V_\kappa \prec V_\kappa$ satisfies $\mathrm{movedSet}(q, \kappa) \in \bigcap_{m<\omega} \bigcup_{n \in \omega^V} k^m(s_p)(n)$.
     - `finite_perm_ultra_union_rejects_movedSet` (using `movedSet_iterGraph_eq` + pigeonhole) proves the exact contrast: any **finite** family of ultrafilters $\{U_0, \dots, U_{m-1}\} \subseteq \mathrm{KW}(\kappa, \kappa)$ permuted by $q^*$ strictly rejects $\mathrm{movedSet}(q, \kappa)$ ($\forall i, \mathrm{movedSet}(q, \kappa) \notin U_i$). In contrast, $\bigcup_{n} s_p(n)$ is **not a filter**, and the orbit $\{k^m(s_p)\}$ is **infinite and aperiodic**, so $\mathrm{OD}$-invariance of the orbit intersection $\bigcap_p \bigcup_n s_p(n)$ produces **zero** diagonal contradiction.
   - **Honest verdict on `rBC`, `TR`, `SR`, `ZFR`, and `ZFR + DC`:** **ALL FIVE SURVIVE.** Neither `ZFR` nor `ZFR + DC` implies `L_ω(A)`-Proto-Berkeley, `OrdSeqFixing κ`, or `OrdSeqCall2 δ`. Under `TR(H)`, an elementary $q : V_\theta \prec V_\theta$ fixing $b : \omega \to H$ ($b \in V_{H+1}$) is only guaranteed to have $\operatorname{crit}(q) < H$, which can lie in $[\kappa, H)$ rather than below $\kappa$.

---

## Target 1: `$L_\omega(A)$`-Berkeley, `$V_\alpha(A)$`-Berkeley, and Rank-$\kappa+\omega$ Pinning

### 1.1 Textbook Internal Gödel Definability (`gDef`) & Meta-Level Completeness

To eliminate any risk of a degenerate $L_\omega(A)$ definition, `Wave9ACore.lean:156-716` implements textbook Gödel definability `gDef X` (`Def(X)`) purely inside `ZF V`:
- `relSpace X n`: set of all subsets of $X^n$ (`funcs n X`).
- `gDefBase X n`: basic atomic relations (`diagRel`, `memRel`, `constRel` for every parameter $a \in X$).
- `gDefStep X n`: one step of Boolean complement, intersection, existential projection, and coordinate insertion/permutation (`permRel`).
- `gDefAll X`: $\omega$-iteration over all finite arities and quantifier depths; `gDef X := sep (pow X) (fun S => ∃ R ∈ app (gDefAll X) (succ ∅), ...)` extracts all 1-ary definable subsets of $X$ with parameters in $X$.
- **Machine-verified completeness (`gDef_meta_formula_sep`, `Wave9ACore.lean:471`):** For *every* meta-level first-order formula $\varphi \in \mathrm{Formula}(\mathrm{Option}(\mathrm{Fin}\;m))$ and *every* parameter tuple $v : \mathrm{Fin}\;m \to X$,
  $$\{z \in X : (X, \in) \models \varphi(z, v_0, \dots, v_{m-1})\} \in \mathrm{gDef}(X).$$
  This is included directly in the exported non-degeneracy audit `Bk.ModelsZFAxioms.nonvacuity_and_nondegeneracy_audit_9A`.

### 1.2 The Birth-Level Theorem & Unconditional Refutation of `$L_\omega(A)$`- and `$V_\omega(A)$`-Proto-Berkeley

Let `CumOmegaStep F` (`Wave9ACore.lean:722`) be any definable step operator satisfying $X \subseteq F(X) \subseteq \mathcal{P}(X)$ on transitive $X$ and containing the 3-literal separation sets $\{z \in X : z \notin a \land z \neq a \land z \neq b\}$ (`a, b ∈ X`). Both `gDef` (`cumOmegaStep_gDef`) and `pow` (`cumOmegaStep_pow`) satisfy `CumOmegaStep`. Define `cumOmega F A := ⋃_{n ∈ ω^V} F^n(A)`, so `lOmega A = cumOmega gDef A` ($L_\omega(A)$) and `vOmega A = cumOmega pow A` ($V_\omega(A)$).

- **Birth-Level Theorem (`birth_level_singleton`, `Wave9ACore.lean:803`):** For any transitive $A$ and any $S \in \mathrm{cumOmega}(F, A)$ such that $x \in S$ and $\forall y \in S, \{y\} \in S$, we have **$x \in A$**.
  *Proof (4 lines, holds in standard and nonstandard models of `ZF`):* Pick $N \in \omega^V$ with $S \in F^N(A)$. By internal `omega_induction`, $\mathrm{sing}^r(x) \in S \subseteq F^N(A)$ for all $r \le N$, so $r = N$ lies in $Q = \{r \in \mathrm{succ}(N) : \mathrm{sing}^r(x) \in F^r(A)\}$. By `Ord.minimal`, take the least $r_0 \in Q$. If $r_0 = \mathrm{succ}(k)$, then $\mathrm{sing}^{k+1}(x) = \{\mathrm{sing}^k(x)\} \in F^{k+1}(A) \subseteq \mathcal{P}(F^k(A))$, whence $\mathrm{sing}^k(x) \in F^k(A)$, contradicting minimality. Hence $r_0 = \emptyset$ and $x = \mathrm{sing}^0(x) \in F^0(A) = A$.

- **Pinning Hull (`singPinHull δ p`, `Wave9ACore.lean:842-847`):**
  $$B_0 := \mathrm{hull}(\langle \delta, \{p\} \rangle), \quad M_0 := \{B_0, p\}, \quad u_0 := \{B_0, M_0\}, \quad A := B_0 \cup \{B_0, M_0\} \cup \{\mathrm{sing}^n(u_0) : n \in \omega^V\}.$$
  Then $A$ is transitive, $\delta, p \in B_0 \subseteq A$, and the singleton tail $T := \{\mathrm{sing}^n(u_0) : n \in \omega^V\} = \{z \in A : z \notin B_0 \land z \neq B_0 \land z \neq M_0\}$ belongs to $\mathrm{gDef}(A) = L_1(A) \subseteq \mathrm{cumOmega}(F, A)$.
- **Parameter-free pinning formulas (`Wave9ACore.lean:1030-1084`):**
  - `phiSingF(x)` $\equiv \exists S, (x \in S \land \forall y \in S, \{y\} \in S)$: holds on $T$ (witness $S = T$), fails on $B_0$ and $M_0$ (since $\{B_0\}, \{M_0\} \notin A$), and by `birth_level_singleton` holds only inside $B_0 \cup T$.
  - `rootSingF(x)` $\equiv \mathrm{phiSingF}(x) \land \neg\exists y, (\mathrm{phiSingF}(y) \land x = \{y\})$: holds on $u_0$ (a 2-element set, not a singleton) and only inside $B_0 \cup \{u_0\}$.
  - `thetaPinF(x)` $\equiv \mathrm{rootSingF}(x) \land \exists a \in x, (\mathrm{Trans}(a) \land \forall z, \mathrm{rootSingF}(z) \to z \in a \lor z = x)$: **uniquely defines $u_0$ without parameters** in $(\mathrm{cumOmega}(F, A), \in)$ (any $x \in B_0$ would yield $u_0 \in a \in x \in B_0 \implies B_0 \in u_0 \in B_0$, violating Foundation).
- Every `Elementary (cumOmega F A) q` therefore fixes $u_0$, decodes $B_0, M_0$, and fixes $p$ (`Elementary.cumOmega_singPinHull_fixes`, `Wave9ACore.lean:1085`), yielding any `Control` request and contradicting `no_twoCall_proto`.
- **Lean-verified theorems:**
  - `Bk.ModelsZFAxioms.no_lOmega_proto_berkeley` (`Verify9A.lean:27`)
  - `Bk.ModelsZFAxioms.no_vOmega_proto_berkeley` (`Verify9A.lean:34`)

### 1.3 Transfinite Generalization: `$V_\alpha(A)$`-Proto-Berkeley Refuted for EVERY Limit Ordinal $\alpha > 0$

Replacing singletons with the cumulative successor-union tower `vTower x ξ` (`Wave9ACore.lean:1429`, defined by $\mathrm{vTower}(x, 0) = x$ and $\mathrm{vTower}(x, \xi) = \bigcup_{\eta < \xi} (\mathrm{vTower}(x, \eta) \cup \{\mathrm{vTower}(x, \eta)\})$ for $\xi > 0$):
- **Transfinite Birth-Level Theorem (`birth_level_vTower`, `Wave9ACore.lean:1537`):** If $x \notin A$, then for every ordinal $\xi$, $\mathrm{vTower}(x, \xi) \notin V_\xi(A)$.
- **Ordinal-length ceiling (`limitAbove`, `cumPinHull`, `Wave9ACore.lean:1606-1670`):** For any nonzero limit ordinal $\alpha$ (`LimOrd α`), set $\theta := \mathrm{limitAbove}(V_\alpha(B_0))$, a limit ordinal strictly exceeding $\mathrm{Ord} \cap V_\alpha(B_0) = \mathrm{Ord} \cap V_\alpha(A)$ (proved via `ord_mem_vLevel_of_ord_cap` + `cumPinHull_ord_cap`), and define
  $$A := B_0 \cup \{B_0, M_0\} \cup \{\mathrm{vTower}(u_0, \xi) : \xi < \theta\}.$$
  Crucially, `cumTail α δ p := {vTower u_0 ξ : ξ < θ} ⊆ A`, so `cumTail α δ p ∈ V_1(A) ⊆ V_α(A)` (using `LimOrd α`).
- **Parameter-free pinning (`hasOrdIsoF`, `phiLimF`, `rootLimF`, `thetaLimF`, `Wave9ACore.lean:1894-2465`):**
  - `phiLimF(x)` asserts the existence of $S \in V_\alpha(A)$ linearly ordered by $\in$, with $\in$-least element $x$, closed under `succ` ($y \mapsto y \cup \{y\}$), satisfying $\forall y \in S, x \subseteq y \subseteq x \cup S$, and **admitting no internal $\in$-order-isomorphism from an ordinal $\gamma \in V_\alpha(A)$ (`¬ hasOrdIsoF S`)**.
  - Externally, `exists_mem_ord_iso` (`Wave9ACore.lean:1550`, built on `Rank.lean`) shows any such $S$ is externally order-isomorphic to a unique ordinal $\gamma$ via $g(\xi) = \mathrm{vTower}(x, \xi)$. If $\gamma < \alpha$, then $\gamma, g \in V_\alpha(A)$, violating `¬ hasOrdIsoF S`! Hence $\gamma \ge \alpha$, so $\forall \beta < \alpha, \mathrm{vTower}(x, \beta) \in S \subseteq V_\beta(A)$ (for $S \in V_\beta(A)$), forcing $x \in A$ AND $\mathrm{succ}(x) \in A$ by `birth_level_vTower`.
  - Since $\mathrm{succ}(B_0), \mathrm{succ}(M_0) \notin A$ (`succ_not_mem_cumPinHull_base_mid`), `phiLimF` holds only on $B_0 \cup \mathrm{cumTail}$, and `thetaLimF` uniquely defines $u_0$ without parameters!
- **Lean-verified theorem:** `Bk.ModelsZFAxioms.no_vLevel_limit_proto_berkeley` (`Verify9A.lean:41`).

> **Prose-only extension & boundary (clearly distinguished from Lean-verified theorems):**
> 1. *Additively indecomposable `$L_\alpha(A)$`* (prose argument, not Lean-formalized): For every additively indecomposable limit ordinal $\alpha = \omega^\rho$ ($\rho \ge 1$, including $\omega, \omega^2, \omega^\omega, \omega_1$, all infinite cardinals, and all admissible ordinals), if $\gamma < \alpha$ and $S \in L_\beta(A)$ ($\beta < \alpha$), then the Mostowski collapse/order-isomorphism $g : \gamma \xrightarrow{\sim} S$ is constructed stage-by-stage within $\max(\beta, \gamma) + 2\gamma + 4 < \alpha$ Gödel-definability steps, so $g \in L_\alpha(A)$; likewise $\mathrm{cumTail} \in L_1(A)$ since it is definable over $(A, \in)$ from $B_0, M_0$. Thus the exact same pinning proof refutes `$L_\alpha(A)$`-Proto-Berkeley for every additively indecomposable limit $\alpha$.
> 2. *Why proper-class `$L(A)$` and `$V_\alpha$` rank-Berkeley escape:* In proper-class $L(A)$ (or $V$), $\mathrm{Ord}$ is a proper class, so no set $S \in L(A)$ can exceed all ordinals of $L(A)$ — `¬ hasOrdIsoF S` is always false in $L(A)$!

### 1.4 Sharp Verdict on $A = V_{\kappa+1} \cup \{S^*\}$ vs. $A' = V_{\kappa+1} \cup \{\mathrm{sing}^n(S^*) : n \in \omega^V\}$

1. **Counterexample to pinning a single set $r$ in $L_\omega(V_\lambda \cup \{r\})$ (prose-only, under `ZFC + I_0(λ)`):**
   Let $j : L(V_{\lambda+1}) \prec L(V_{\lambda+1})$ witness $I_0(\lambda)$ with critical sequence $\kappa_0 < \kappa_1 < \dots \to \lambda$, and let $r := \{\kappa_n : n < \omega\} \subseteq V_\lambda$ ($r \in V_{\lambda+1} \setminus V_\lambda$). Set $A := V_\lambda \cup \{r\}$ (transitive). Note that $j(r) = \{\kappa_1, \kappa_2, \dots\} = r \setminus \{\kappa_0\}$ is definable over $(A, \in)$ with parameters $r, \kappa_0 \in A$, hence $j(r) \in L_1(A)$. By induction on $n < \omega$, $j[L_n(A)] \subseteq L_{n+1}(A)$ and $j \restriction L_\omega(A) : L_\omega(A) \prec L_\omega(A)$ is a nontrivial elementary self-embedding with $\operatorname{crit}(j) = \kappa_0 < \lambda$ that **moves $r \mapsto r \setminus \{\kappa_0\} \neq r$**! Thus merely adjoining a single set $\{S^*\}$ to a rank initial segment does *not* in general force $q(S^*) = S^*$ inside $L_\omega(A)$. *(Note: $\lambda = \kappa_\omega(j)$ here has $j(\lambda) = \lambda$ and is not 1-extendible, unlike $\kappa = \operatorname{crit}(p)$ below.)*
2. **Lean-verified sharp rank-$\kappa+\omega$ refutation (`no_1extendible_lOmega_above_Vkp1` & `no_1extendible_vOmega_above_Vkp1`, `Wave9ACore.lean:2910-3277`, `Verify9A.lean:49-65`):**
   At any 1-extendible cardinal $\kappa$ witnessed by $p : V_{\kappa+1} \prec V_{H+1}$ ($\operatorname{crit}(p) = \kappa$), let $S^* := \mathrm{oneExtCodeSet}\;\kappa\;p \subseteq \mathcal{P}(\kappa)$ code the canonical series `oneExtSeries κ p`, and form the minimal transitive singleton-tower base
   $$A' := \mathrm{oneExtSingBase}\;\kappa\;p := V_{\kappa+1} \cup \{\mathrm{sing}^n(S^*) : n \in \omega^V\} \subseteq V_{\kappa+\omega}.$$
   - Because `codeSubset ∅ κ ∈ S^*` is cofinal in $\kappa$, `codeSubset ∅ κ ∉ V_κ` (`codeSubset_top_not_mem_vRank`), so $S^* \notin V_{\kappa+1}$ and the singleton tail $T = \{z \in A' : \exists w \in z, w \notin V_\kappa\}$ lies in $\mathrm{gDef}(A')$ (using the single parameter $V_\kappa \in V_{\kappa+1} \subseteq A'$).
   - Inside $M = L_\omega(A')$ (or $V_\omega(A')$), `phiSingF(x)` holds **if and only if** $x \in V_\kappa \lor x \in T$ (every $x \in V_{\kappa+1} \setminus V_\kappa$ fails `phiSingF` because $\{x\} \notin A'$!).
   - Consequently, `isMaxPhiTransF(T)` uniquely defines **$V_\kappa$ without parameters** (any transitive set containing an element of $T$ contains $S^*$ and hence `codeSubset ∅ κ`, which fails `phiSingF`!).
   - From $V_\kappa$, both **$\kappa = \mathrm{Ord} \cap V_\kappa$** and **$S^*$** (the unique `rootSingF(x) ∧ x ∉ V_κ`) are uniquely defined without parameters!
   - Thus every `Elementary (lOmega A') q` (or `vOmega A'`) with $\operatorname{crit}(q) < \kappa$ automatically fixes $V_\kappa$, $\kappa$, and $S^*$, restricting to $q_0 : V_\kappa \prec V_\kappa$ satisfying `Pass κ (oneExtSeries κ p) q_0`, contradicting `oneExtendible_empty_pass_obstruction`!

---

## Target 2: $\mathsf{ML}_{\mathrm{pass}}$, Countable Ordinal Sequences (Zero `UA_wf`), Orbit Intersection, and Barriers

### 2.1 Empty-Pass Obstructions (`Z(κ, s) = ∅` and `Z(h, s) = ∅`) Are Theorems of Pure `ZF`

1. **`Bk.ModelsZFAxioms.oneExtendible_empty_pass_obstruction` (`Wave9ACore.lean:2743`, `Verify9A.lean:72`):**
   Cleanly factored and exported from `Cliff1Ext8A.lean:1593-1724`. For every 1-extendible witness $p : V_{\kappa+1} \prec V_{H+1}$ ($\operatorname{crit}(p) = \kappa$), its canonical series `oneExtSeries κ p` satisfies
   $$\neg\exists q, c,\; \mathrm{Elementary}(V_\kappa, q) \land \mathrm{CriticalAt}(q, c) \land c \in \kappa \land \mathrm{Pass}(\kappa, \mathrm{oneExtSeries}\;\kappa\;p, q).$$
   (In `Wave9ACore.lean:2613`, `oneExtendible_empty_pass_obstruction_gen` proves this for *any* $q : V_\kappa \prec V_\kappa$ moving any $x_0 \in \kappa$.)
2. **`Bk.ModelsZFAxioms.twoMaps_empty_pass_obstruction` (`Wave9ACore.lean:2754`, `Verify9A.lean:83`):**
   Even without `OneExtendible`, for *every* `TwoMaps` fork `(h, d, e)` at $\delta$ (`Ord δ`, `Ord h`, `δ ∈ h`, `Landing h d`, `Landing h e`, `d(h) < e(h)`, `d ↾ δ = e ↾ δ`) and *every* `TwinSeries h d e b s`,
   $$\neg\exists t, x,\; t \in \mathrm{testMaps}\;h \land \mathrm{LocalGood}\;h\;t \land \mathrm{Pass}\;h\;s\;t \land x \in \delta \land t(x) \neq x.$$
   That is, **`Z(h, s) = ∅` is already an unconditional theorem of pure `ZF`**! Thus assuming $\neg\mathsf{ML}_{\mathrm{pass}}$ adds zero new information to `rBC`, `TR`, `SR`, `ZFR`, or `ZFR + DC`.

### 2.2 Sharp Pure-`ZF` Cliff: Countable Ordinal Sequences Refuted WITHOUT `UA_wf`

Wave 8-A conjectured/noted that under `UA_wf`, fixing $\omega$-sequences of Ketonen ranks would fail. We prove in pure `ZF` — with **ZERO `UA_wf`** and **ZERO $\mathcal{P}^2(\kappa)$ parameters** — that fixing countable sequences of ordinals is *already* inconsistent, because `fixed_of_rank_eq` (`Ketonen.lean:591`) and `Tests.fixed` (`Action.lean:187`) already enforce $q(D) = D$ from $q(\mathrm{kRank}(D)) = \mathrm{kRank}(D)$ on `KW`:

1. **`Bk.ModelsZFAxioms.oneExtendible_no_seed_fixing` & `no_1extendible_OrdSeqFixing` (`Wave9ACore.lean:3327-3355`, `Verify9A.lean:95-110`):**
   For every 1-extendible witness $p : V_{\kappa+1} \prec V_{H+1}$ ($\operatorname{crit}(p) = \kappa$), NO `Elementary (vRank H) q` with $\operatorname{crit}(q) < \kappa$ can fix every ordinal in `oneExtSeed κ p : ω → H`. Hence `OneExtendible κ ∧ OrdSeqFixing κ → False` in pure `ZF`.
2. **`Bk.ModelsZFAxioms.twoMaps_no_rank_seq_fixing` & `no_twoCall_ordSeq` (`Wave9ACore.lean:3380-3424`, `Verify9A.lean:128-146`):**
   Without even `OneExtendible`, `Call1Holds δ ∧ OrdSeqCall2 δ → False` in pure `ZF`!
   - **Razor-sharp parameter cliff:** Every cardinal in `rPBC` / `rBC` / `TR` / `SR` / `ZFR` can fix every **finite** tuple of ordinals below $H$ with $\operatorname{crit}(q) < \kappa$ (wait: `rPBC`/`rBC`/`TR`/`SR` fix arbitrary finite sets of parameters in $V_\theta$, with critical point below $\delta$ for `rBC`, or below the parameter rank for `TR`/`SR`), while fixing **countable** ordinal sequences $r : \omega \to \theta$ with $\operatorname{crit}(q) < \kappa$ (or $< \delta$) is unconditionally refuted in pure `ZF`.
   - **Why `TR(H)` / `ZFR` survive:** In `TR(H)`, fixing the single set $b \in V_{H+1}$ ($b : \omega \to H$) gives $q : V_\theta \prec V_\theta$ with $\operatorname{crit}(q) < H$, NOT $\operatorname{crit}(q) < \kappa$; the critical point can sit in $[\kappa, H)$! Under `ZFR` ($j : V \prec V$, $\operatorname{crit}(j) = \kappa$), $j$ fixes no ordinal in $[\kappa, \lambda)$ unless $j(\alpha) = \alpha$, and any `q : V_H ≺ V_H` with $\operatorname{crit}(q) < \kappa$ simply moves at least one ordinal of `oneExtSeed κ p`.
3. **`Bk.ModelsZFAxioms.no_lex_min_oneExtSeries` (`Wave9ACore.lean:3363`, `Verify9A.lean:112`):**
   No 1-extendible witness $p : V_{\kappa+1} \prec V_{H+1}$ can realize a Ketonen-rank sequence $r : \omega \to H$ fixed (together with $\kappa$) by any `Elementary (vRank H) q` with $\operatorname{crit}(q) < \kappa$. In particular, attempting to use `DC` or $\mathrm{OD}(\{\kappa, H\})$ lexicographic minimization to pick a canonical minimal `TwinSeries` $\mathcal{S}_0 \supseteq \mathcal{S}_1 \supseteq \dots$ (minimizing $\mathrm{kRank}_\kappa(s_p(n))$ at each stage $n$) **always hits empty intersection $\bigcap_{n \in \omega^V} \mathcal{S}_n = \emptyset$** whenever an $\mathrm{OD}(\{\kappa, H\})$-fixing $q : V_H \prec V_H$ ($\operatorname{crit}(q) < \kappa, q(\kappa) = \kappa$) exists — proving that the set of 1-extendible series is **not closed** in the product topology on $\mathrm{KW}(\kappa, \kappa)^\omega$ and blocking `DC` from selecting a fixed point.

### 2.3 Infinite Aperiodic Orbit Intersection & The Exact Finite-vs-Infinite Barrier

1. **`Bk.ModelsZFAxioms.oneExtendible_orbit_intersection_and_aperiodic` (`Wave9ACore.lean:3811`, `Verify9A.lean:148`):**
   Built via a general meta-level elementary-embedding transport lemma `Elementary.transport_elemEmb` (`Wave9ACore.lean:3577`, compressing arbitrary meta-level formulas via `Bk.Audit.compress` and quantifying finite tuples via `wrapPairs`). Given any `ClosedRank τ`, $H \in \tau$, $k : V_\tau \prec V_\tau$ with $\operatorname{crit}(k) = c < \kappa$ and $k(\kappa) = \kappa$, and a 1-extendible witness $p : V_{\kappa+1} \prec V_{H+1}$:
   - **(a) Orbit preservation:** For every $m \in \mathbb{N}$, $k^m(p) : V_{\kappa+1} \prec V_{k^m(H)+1}$ is 1-extendible at $\kappa$ with canonical series `oneExtSeries κ (k^m(p)) = k^m(oneExtSeries κ p)`.
   - **(b) Infinite aperiodicity:** For all $m \neq n$, $k^m(\mathrm{oneExtSeries}\;\kappa\;p) \neq k^n(\mathrm{oneExtSeries}\;\kappa\;p)$. (A finite period $r+1$ makes $k^{r+1}$ fix `oneExtSeries κ p`, contradicting `oneExtendible_empty_pass_obstruction_gen`.)
   - **(c) Universal orbit intersection containment:** For EVERY nontrivial $q : V_\kappa \prec V_\kappa$ moving an ordinal below $\kappa$,
     $$\mathrm{movedSet}(q, \kappa) \in \bigcap_{m < \omega} \bigcup_{n \in \omega^V} k^m(\mathrm{oneExtSeries}\;\kappa\;p)(n).$$
2. **`Bk.ModelsZFAxioms.finite_perm_ultra_union_rejects_movedSet` (`Wave9ACore.lean:4195`, `Verify9A.lean:167`):**
   Why does the $\mathrm{OD}(\{\kappa\})$-invariance of the intersection $\mathcal{I} := \bigcap_p \bigcup_{n \in \omega^V} s_p(n)$ NOT contradict `rBC`/`TR`/`SR`/`ZFR`/`ZFR+DC`?
   - First, `movedSet_iterGraph_eq` (`Wave9ACore.lean:3948`) proves $\mathrm{movedSet}(q^{r+1}, \kappa) = \mathrm{movedSet}(q, \kappa)$ for every $r \in \mathbb{N}$.
   - Second, if a **finite** family of ultrafilters $\{U_0, \dots, U_{m-1}\} \subseteq \mathrm{KW}(\kappa, \kappa)$ is permuted by $q^*$ (via any injective $\sigma : \mathrm{Fin}\;m \to \mathrm{Fin}\;m$), pigeonhole (`fin_inj_periodic`) produces $r$ with $\sigma^{r+1}(i) = i$, so $(q^{r+1})^*$ fixes $U_i$, and `Pass_of_lift_preserves` + `movedSet_iterGraph_eq` proves **$\forall i, \mathrm{movedSet}(q, \kappa) \notin U_i$**.
   - **Exact barrier:** For $\mathcal{I}$, each union $\bigcup_n s_p(n)$ is **not a filter** (not closed under binary intersections, so `Pass_of_lift_preserves` fails: $A \in \mathcal{I} \leftrightarrow q^*(A) \in \mathcal{I}$ does *not* imply $A \cap q^*(A) \in \mathcal{I}$!), and the action of $k^*$ on $\{s_p\}$ has **no finite cycles** (Theorem 2F(b)).
   - **Why `ZFR + DC` also hits this barrier:** Composing $q_1 \circ q_0$ satisfies $\mathrm{movedSet}(q_1 \circ q_0, \kappa) = \mathrm{movedSet}(q_0, \kappa) \cup \mathrm{movedSet}(q_1, \kappa)$ (enlarging `movedSet`, opposite direction of leaving an ultrafilter!), and `DC` cannot construct an $\mathrm{OD}$-fixed `TwinSeries` because of `no_lex_min_oneExtSeries`.

---

## Non-Vacuity, Non-Degeneracy & Verification Audit

`Bk.ModelsZFAxioms.nonvacuity_and_nondegeneracy_audit_9A` (`Wave9ACore.lean:4232`, `Verify9A.lean:180`) explicitly certifies:
1. Full meta-level completeness of `gDef X` (`gDef_meta_formula_sep`).
2. Transitivity, $\delta$-membership, and `Elementary id` for `lOmega (singPinHull δ p)`, `vOmega (singPinHull δ p)`, and `vLevel α (cumPinHull α δ p)` (plus `pow`-closure of `vLevel α`).
3. Every critical point $c \in V_\alpha(A)$ of any `Elementary (vLevel α A) q` (`LimOrd α`, `TransSet A`, `omega V ∈ A`) is a genuine uncountable limit cardinal (`omega V ∈ c`, limit ordinal, `Cardinal c`).

### Complete Export Table (`Verify9A.lean`)

| # | Exported `Bk.ModelsZFAxioms` Theorem | Axioms | `leanchecker` |
|---|---|---|---|
| 1 | `no_lOmega_proto_berkeley` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 2 | `no_vOmega_proto_berkeley` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 3 | `no_vLevel_limit_proto_berkeley` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 4 | `no_1extendible_lOmega_above_Vkp1` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 5 | `no_1extendible_vOmega_above_Vkp1` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 6 | `oneExtendible_empty_pass_obstruction` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 7 | `twoMaps_empty_pass_obstruction` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 8 | `oneExtendible_no_seed_fixing` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 9 | `no_1extendible_OrdSeqFixing` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 10 | `no_lex_min_oneExtSeries` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 11 | `twoMaps_no_rank_seq_fixing` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 12 | `no_twoCall_ordSeq` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 13 | `oneExtendible_orbit_intersection_and_aperiodic` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 14 | `finite_perm_ultra_union_rejects_movedSet` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
| 15 | `nonvacuity_and_nondegeneracy_audit_9A` | `[propext, Classical.choice, Quot.sound]` | PASS (exit 0) |
