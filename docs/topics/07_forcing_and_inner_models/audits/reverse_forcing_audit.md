# Wave 10 Ruthless Adversarial Audit Report — Team 10-B

**Audited Artifacts (read-only; untouched):**
- `/tmp/reinhardt_lab/wave10/team10b/report.md` (199 lines)
- `/tmp/reinhardt_lab/wave10/team10b/Wave10BCores.lean` (2,950 lines)
- `/tmp/reinhardt_lab/wave10/team10b/check_axioms.lean` (28 lines)

**Independent Verification Sandbox:** `/tmp/audit_10b_lean/` (Lean 4.33.1, `-DwarningAsError=true`, `leanchecker --fresh Wave10BCores`, independent `audit_axioms.lean`).

---

## 0. Executive Verdict Summary

| Audit Target | Verdict | Key Finding |
| :--- | :--- | :--- |
| **Theorem 1 — Schlutzenberg Problem (19)** (`V[G] ⊨ ¬AD` for all `V ⊨ ZF`, infinite `X ∈ V`, `G ⊆ Col(ω, X)`) | **`SOLID`** | All 4 steps (dense equivalence `Col(ω, X) ↪_dense Fn(ω, X) ≅ Fn(ω, X)^2` + Pure-`ZF` Product Lemma without Fullness/AC; repeat-skipping bijection in $W = V[G_0]$; tail-XOR + Kunen diagonalizer without `AC`/`DC`/`AC_ω`; choice-free Oxtoby Banach–Mazur) survive full blowtorch inspection. Honest separation of literal $V[G]$ vs $L(\mathbb{R})^{V[G]}$. Two minor polish caveats only. |
| **Theorem 2 — Symmetric Derived Model $V(\mathbb{R}^*) \models \neg\mathrm{AD}$ at $\lambda = \kappa_\omega(j)$ & Non-Liftability of $j$** | **`SOLID` (with 3 `CAVEAT`s)** | Core mathematical theorem ($\omega_1^{V(\mathbb{R}^*)} = \omega_1^{L(\mathbb{R}^*)} = \lambda$, $\mathrm{cf}^{V(\mathbb{R}^*)}(\omega_1) = \omega$, pure `ZF + AD ⊢ cf(ω_1) > ω`, non-liftability of $j$) is sound. Caveats: (1) omits the pure-`ZF` weak-homogeneity proof that $\mathbb{R}^{V(\mathbb{R}^*)} = \mathbb{R}^*$; (2) parenthetical "(or pulled back by $j^{n+1}$ to $\kappa_0$)" on line 114 is slightly wrong (should pull back $\exists \beta < \kappa_n\,(V_\beta \twoheadrightarrow \kappa_n)$ via $j^n$, or apply $(n+1)$-th iterate $j_{n+1}$ directly); (3) Lean core `ad_implies_omega1_regular_via_code_game` is a thin wrapper skipping game moves. |
| **Attack 2A — Apter–Sargsyan (2004) & Singular Round-Bracket Cliff** | **`SOLID` (with `CAVEAT` / `REPAIR NEEDED` in Lean)** | All mathematical statements in Theorem 3 and Section 3.2.1 are true in pure `ZF`. Minor proof polish: $\beta \mapsto j(\beta)+\kappa_0$ is not injective (restrict to $\beta = \kappa_0 \cdot \xi$), and $\mu \to [\mu]^{<\gamma}_\lambda$ needs the direct fixed-point argument with $j(\lambda) = \lambda$. **Lean mismatch (`REPAIR NEEDED`):** `apter_sargsyan_fixed_point_rowbottom_and_cf` omits `cf(μ) ≠ κ_0` entirely despite its name, docstring, and report table! |
| **Attack 2B — Davis Perfect Set Game & Mycielski–Blass Long-Game Refutation** | **`SOLID` (with minor `CAVEAT`s)** | Pure-`ZF` (zero `DC`/`CC`) Davis dichotomy and refutation of $\mathrm{AD}(\omega_1, \omega)$ and $\mathrm{AD}_{\text{len }\omega_1}(2)$ are sound. Minor expositional caveat: for $\mathrm{AD}_{\text{len }\omega_1}(2)$ (line 151), II must play $y \in \mathrm{WO}_\alpha$ on the $\omega$ moves $\alpha + n$ *after* I's first `1` at $\alpha$. |
| **Attack 2C — Small-Forcing Independence Barrier (`Col(ω, ω_1)` vs `Add(ω, 1)`)** | **`REPAIR NEEDED / BROKEN` (for `Col(ω, ω_1)`)** / **`SOLID` (for `Add(ω, 1)` & `hzyhhzy`)** | **TWO REAL MATHEMATICAL ERRORS on line 16 & line 160:** (1) **FALSE for `ZFR + DC`:** $\mathrm{Col}(\omega, \omega_1^V)$ **destroys `DC` (even `AC_ω`)** whenever $V \models \neg\mathrm{AC}_{\omega_1}$ (4-line proof below: $V[G] \models \mathrm{AC}_\omega \implies V \models \mathrm{AC}_{\omega_1}$ via well-orderability of $\mathrm{Col}(\omega, \omega_1^V)$)! (2) **FAILS in pure `ZF`/`ZFR` if $\omega_1^V$ is singular:** then $(S_{\omega_1^V}^\delta)^V = \emptyset$, so $(S_\omega^\delta)^{V[G]}$ does NOT split! Fix: assume $\mathrm{AC}_{\omega_1}$ for `DC` preservation, and in pure `ZFR`/`rBC` use $\mathrm{Col}(\omega, \rho) \in V_{\kappa_0}$ for the least regular uncountable $\rho < \kappa_0$. (`Add(ω, 1)` is countable so it genuinely lifts `ZFR + DC` and kills `AD`.) |
| **Publication Ledger (`report.md` lines 20–42)** | **`REPAIR NEEDED`** | **4 factual errors:** Three peer-reviewed **published** papers are mislabeled `[UNREFEREED PREPRINT]`: Goldberg `2106.05916` (*APAL* 175(1), 2024, 103323), Schlutzenberg `2002.01215` (*APAL* 173, 2022), and Ikegami–Trang `2304.00449` (*Israel J. Math.*, 2025). Also Schlutzenberg's $V_{\lambda+2}$ *JML* paper is dated 2020 (actually 2024 online first / Vol. 25 No. 2, 2025, 2450013). |
| **Lean 4.33.1 Verification (`Wave10BCores.lean`)** | **`SOLID` (kernel) / `CAVEAT` (audit details)** | Compiles cleanly with `-DwarningAsError=true`; `leanchecker --fresh Wave10BCores` exits `0`; `#print axioms` confirms **0 `Classical.choice`**, **0 `sorryAx`**, **0 custom axioms** across all 25 theorems. Classification: **16 genuine substantial proofs**, **6 faithful abstract cores**, **3 thin/partially unfaithful wrappers** (notably `apter_sargsyan_fixed_point_rowbottom_and_cf` missing `cf(μ) ≠ κ_0`, plus stale `#L...` links across `report.md` and inaccurate "ZERO axioms" comments on lines 65/94). |

---

## 1. Blowtorch Audit of Theorem 1 — Schlutzenberg Problem (19)

**Problem Statement Verified:** Checked `/tmp/reinhardt_lab/wave7/cheese_problems.txt` lines 86–87 verbatim:
> *(19) (Schlutzenberg) Suppose $j : V \to V$ and $\gamma \ge \kappa_\omega(j)$ and $G \subseteq \mathrm{Col}(\omega, V_\gamma)$ is $V$-generic. Does $V[G] \models \mathrm{AD}$?*

Team 10-B proves the literal statement is unconditionally **FALSE** in pure `ZF`: for every $V \models \mathrm{ZF}$, every infinite $X \in V$, and every $V$-generic $G \subseteq \mathrm{Col}(\omega, X)$, $V[G] \models \neg\mathrm{AD}$.

### Step-by-Step Verification

1. **Step 1 — Dense equivalence, even/odd product, and Pure-`ZF` Product Lemma (`SOLID`):**
   - **Dense equivalence (`col_dense_in_fn`):** Fixing a single $x_0 \in X$ (empty set for $X = V_\gamma$; single existential instantiation for arbitrary infinite $X$), $\iota : X^{<\omega} \hookrightarrow \mathrm{Fn}(\omega, X)$ preserves and reflects $\le$ ($\supseteq$) and has dense range (pad any $p \in \mathrm{Fn}(\omega, X)$ up to $\max(\mathrm{dom}(p)) + 1$ with $x_0$). Any dense order-embedding reflecting $\le$ automatically preserves incompatibility ($\perp$): if $q \le \iota(s_1), \iota(s_2)$, pick $\iota(t) \le q$, then $t \le s_1, s_2$. Thus $V[G] = V[\tilde{G}]$ holds under either standard definition of $\mathrm{Col}(\omega, X)$.
   - **Even/odd splitting (`fn_iso_prod_even_odd`):** Partitioning $\omega$ into $2n$ and $2n+1$ gives an exact, choice-free order-isomorphism $\mathrm{Fn}(\omega, X) \cong \mathrm{Fn}(\omega, X) \times \mathrm{Fn}(\omega, X)$.
   - **Pure-`ZF` Product Lemma (no Fullness / no AC):** Verified line by line. For $D = \dot{D}^{G_0} \in V[G_0]$ dense in $\mathbb{P}_1 = \mathrm{Fn}(\omega, X)$ forced by $p_0 \in G_0$, the set $E = \{(q_0, q_1) \mid q_0 \perp p_0 \lor (q_0 \le p_0 \land q_0 \Vdash_{\mathbb{P}_0} \check{q}_1 \in \dot{D})\} \in V$ is dense in $\mathbb{P}_0 \times \mathbb{P}_1$ without Fullness: given $s_0 \le r_0, p_0$, if no $t_0 \le s_0$ and $q_1 \le r_1$ satisfy $t_0 \Vdash^* \check{q}_1 \in \dot{D}$, then $\forall q_1 \le r_1,\, s_0 \Vdash^* \check{q}_1 \notin \dot{D}$. For any $\mathbb{P}_0$-name $\tau$ and $u_0 \le s_0$ forcing $\tau \in \check{\mathbb{P}}_1 \land \tau \le \check{r}_1$, the conditions $v_0 \le u_0$ deciding $\tau = \check{q}_1$ (for some $q_1 \in \mathbb{P}_1$, necessarily $q_1 \le r_1$ by $\Delta_0$-absoluteness) are dense below $u_0$, forcing $\tau \notin \dot{D}$; hence $s_0 \Vdash^* \forall q \in \check{\mathbb{P}}_1\,(q \le \check{r}_1 \to q \notin \dot{D})$, contradiction. Since the Forcing Theorem ($\Vdash^*$ definability + Truth Lemma) holds in pure `ZF` without Fullness, $G_1$ is $V[G_0]$-generic and $V[\tilde{G}] = V[G_0][G_1]$.

2. **Step 2 — Collapsing the second factor to a single Cohen real (`SOLID`):**
   - In $W = V[G_0]$, $g_0 = \bigcup G_0 : \omega \twoheadrightarrow X$ is a total surjection (density of $\{p : n \in \mathrm{dom}(p)\}$ and $\{p : x \in \mathrm{ran}(p)\}$ uses zero AC).
   - **Dedekind-finite edge case checked:** Even if $X$ is Dedekind-finite infinite in $V$, "not finite" is upward absolute to $W$ (any bijection $n \xrightarrow{\sim} X$ in $W$ is a finite subset of $n \times X \subseteq V$, hence lies in $V$).
   - Primitive recursion skipping repeats (`surjection_infinite_to_bijection`) yields an explicit bijection $b : \omega \xrightarrow{\sim} X$ in $W$ (zero AC). Post-composing gives $\mathrm{Fn}(\omega, X) \cong \mathrm{Fn}(\omega, \omega) \hookleftarrow_{\text{dense}} \mathbb{C} = (\omega^{<\omega}, \supseteq)$ in $W$, so $G_1$ induces a $W$-generic Cohen filter $H \subseteq \mathbb{C}$ with $c = \bigcup H \in (\omega^\omega)^{W[c]} \setminus (\omega^\omega)^W$ and $V[G] = W[c]$.

3. **Step 3 — Ground reals $A = (\omega^\omega)^W$ are neither comeager in any cone nor meager in $W[c]$ (`SOLID`):**
   - **Coding meager sets without `AC_ω`:** Verified! If $A \subseteq \bigcup_{n<\omega} N_n$ with $\langle N_n : n < \omega \rangle \in W[c]$ nowhere dense, then $U_n := \omega^\omega \setminus \overline{N_n}$ and $D := \{(n, t) \in \omega \times \omega^{<\omega} \mid [t] \subseteq U_n\}$ are canonically defined from $\langle N_n \rangle$ by Replacement/Separation in $W[c]$ with **zero `AC_ω`**, so $D$ is a single set in $W[c]$ with a single $\mathbb{C}$-name $\dot{D} \in W$.
   - **Non-comeagerness (`baire_category_baire_space`, `xor_involution_refutes_comeager_ground_reals`):** Tail bitwise-XOR $T_c$ fixing coordinates $< |s_0|$ is an involutive homeomorphism preserving $[s_0]$ and mapping $[s_0] \cap A$ into $[s_0] \setminus A$ (if $x, T_c(x) \in A$, then $x \oplus T_c(x) \in A$ agrees with $c$ past $|s_0|$, forcing $c \in A$). Interleaving two meager covers contradicts the pure-`ZF` Baire Category Theorem for $\omega^\omega$. Works for *any* new real $c \notin W$.
   - **Non-meagerness (`cohen_generic_diagonalizer_refutes_meager_ground_reals`):** Extracting $(r, t)$ with $r \supseteq q$, $t \supseteq s {}^\frown \langle 0 \rangle$, and $r \Vdash_{\mathbb{C}} (\check{n}, \check{t}) \in \dot{D}$ quantifies only over check-names $\check{\omega}^{<\omega}$, requiring **zero Fullness/AC**. Primitive recursion inside $W$ along the canonical enumeration of $\omega^{<\omega} \times \omega$ builds $x \in A$ whose hitting sets $E_n = \{r \supseteq p_0 \mid \exists k,\, r \Vdash (\check{n}, \check{x \upharpoonright k}) \in \dot{D}\} \in W$ are dense below $p_0 \in H$. Genericity yields $H \cap E_n \neq \emptyset$ for each $n$ individually (no countable choice needed!), so $x \in A \cap \bigcap_n U_n$, contradiction.

4. **Step 4 — Choice-free Oxtoby Banach–Mazur Theorem (`SOLID`):**
   - Verified lines 953–1776 of `Wave10BCores.lean`. Standard textbook proofs use Zorn's Lemma or `DC` to extract maximal disjoint families; Team 10-B eliminates all choice via greedy recursion (`greedyStage`) along the canonical bijection `Move ≃ Nat`, yielding a canonical tree (`oxtobyNode`) of pairwise disjoint clopen cones dense at every level, plus a genuinely clever computable-`Bool` encoding (`oxtobyCode`, testing codes $c \le \mathrm{encodeList}(t)$ and exploiting $\mathrm{encodeList}(s_2 {}^\frown [c]) \ge c$ for density).
   - Both Player II (`oxtoby_banach_mazur_II_implies_meager`) and Player I (`oxtoby_banach_mazur_I_implies_comeager_in_cone`) directions are completely verified with zero `DC`, zero `CC`, and zero `Classical.choice`. Since `Move ≃ Nat`, $G^{**}(A)$ is equivalent to a Gale–Stewart game on $\omega$, so `AD` fails in $W[c] = V[G]$.

5. **Bonus Corollary 1.1 & Honest Separation (`SOLID`, 2 minor polish caveats):**
   - **Corollary 1.1 (`report.md` line 94):** True for both $\mathrm{Col}(\omega, <V_\lambda)$ and $\mathrm{Col}(\omega, <\lambda)$ for all $\lambda > \omega$ (in fact even $\lambda = \omega$). *Minor polish caveat:* line 94 writes $\mathrm{Col}(\omega, V_\omega) \cong \mathbb{C} \times \mathbb{C}$; strictly speaking, $V_\omega^{<\omega}$ is densely equivalent (not order-isomorphic) to $\mathbb{C} \times \mathbb{C}$, and one doesn't even need the split—factoring off the single coordinate $\alpha = \omega$ ($\mathrm{Col}(\omega, V_\omega) \cong \mathbb{C}$ or $\mathrm{Col}(\omega, \omega) = \mathbb{C}$) directly gives $V[G] = V[G_{\neq \omega}][c]$.
   - **Honest separation of $V[G]$ vs $L(\mathbb{R})^{V[G]}$ (lines 14, 96–97):** Properly emphasized; `ZFC + proper class of Woodins` shows $V[G] \models \neg\mathrm{AD}$ can coexist with $L(\mathbb{R})^{V[G]} \models \mathrm{AD}$. *Tiny technical caveat on line 97:* concluding $(\mathbb{R}^{V[G]})^\#$ from a nontrivial $k^+ \upharpoonright L(\mathbb{R})^{V[G]}$ fixing $\mathbb{R}^{V[G]}$ pointwise is standard under $\mathrm{DC}_{\mathbb{R}}$, whereas in pure `ZF` without $\mathrm{DC}_{\mathbb{R}}$, equivalence between elementary embeddings $L(\mathbb{R}) \prec L(\mathbb{R})$ and the EM-blueprint formulation of $\mathbb{R}^\#$ requires care.

---

## 2. Blowtorch Audit of Theorem 2 — Derived Model $V(\mathbb{R}^*)$ & Non-Liftability of $j$

Let $(V, j) \models \mathrm{ZFR}$, $\lambda = \kappa_\omega(j)$, $\mathbb{P} = \mathrm{Col}(\omega, <V_\lambda) = \prod_{\alpha < \lambda}^{\text{fin}} \mathrm{Col}(\omega, V_\alpha)$, $G \subseteq \mathbb{P}$ $V$-generic, and $\mathbb{R}^* = \bigcup_{\alpha < \lambda} \mathbb{R}^{V[G_\alpha]}$.

### Detailed Findings

1. **$\omega_1^{V(\mathbb{R}^*)} = \omega_1^{L(\mathbb{R}^*)} = \lambda$ in pure `ZFR` (`SOLID`, with 2 expositional `CAVEAT`s):**
   - **Lower bound $\lambda \le \omega_1^{L(\mathbb{R}^*)}$:** Every $\alpha < \lambda$ satisfies $\alpha \subseteq V_\alpha$, so $G_{\alpha+1}$ adds a surjection $\omega \twoheadrightarrow V_\alpha \supseteq \alpha$, coding $\alpha$ by a real in $\mathbb{R}^{V[G_{\alpha+1}]} \subseteq \mathbb{R}^*$. Sound.
   - **`CAVEAT 2.1` (Omitted pure-`ZF` homogeneity proof of $\mathbb{R}^{V(\mathbb{R}^*)} = \mathbb{R}^*$):** Line 114 asserts without proof that if $\lambda$ were countable in $V(\mathbb{R}^*)$, its real code would lie in $V[G_\alpha]$ for some $\alpha < \lambda$. In pure `ZF`, this requires proving $\mathbb{R}^{V(\mathbb{R}^*)} = \mathbb{R}^*$. We independently verified it holds without Choice: any $x \in \mathbb{R}^{V(\mathbb{R}^*)}$ is definable over $V(\mathbb{R}^*)$ from $v \in V$, finitely many $r_1, \dots, r_k \in \mathbb{R}^*$ (all lying in some single $V[G_\alpha]$), and $\mathbb{R}^*$. Factor $\mathbb{P} = \mathbb{P}_\alpha \times \mathbb{P}^{[\alpha, \lambda)}$ via the Pure-`ZF` Product Lemma. Given any $p, q \in \mathbb{P}^{[\alpha, \lambda)}$, their combined support $S \subset [\alpha, \lambda)$ is finite; on each coordinate $\beta \in S$, applying finitely many transpositions on $V_\beta$ (zero Choice!) yields a finite-support automorphism $\pi \in \mathrm{Aut}(\mathbb{P}^{[\alpha, \lambda)})$ with $\pi(p)$ compatible with $q$ and $\pi(\dot{\mathbb{R}}^*) = \dot{\mathbb{R}}^*$ (since $\pi$ fixes $\mathbb{P}_\gamma$ setwise for all $\gamma > \max(S)$). By the pure-`ZF` Homogeneity Lemma, $1_{\mathbb{P}^{[\alpha, \lambda)}}$ decides $x(n) = m$ over $V[G_\alpha]$, so $x \in V[G_\alpha] \cap \mathbb{R} \subseteq \mathbb{R}^*$. Thus the claim is **true**, but the proof omits this essential step.
   - **Upper bound $\omega_1^{V(\mathbb{R}^*)} \le \lambda$ & `CAVEAT 2.2` (Minor indexing/pullback slip on line 114):**
     - If $x \in V[G_\alpha]$ codes $\lambda$, then $\alpha < \kappa_n$ for some $n < \omega$, and since $\kappa_n$ is a limit ordinal, $\mathbb{P}_\alpha \times \omega \in V_{\kappa_n}$. A $\mathbb{P}_\alpha$-name forcing $\dot{f} : \check{\omega} \twoheadrightarrow \check{\lambda}$ yields a surjection $F : \mathbb{P}_\alpha \times \omega \twoheadrightarrow \lambda$ in $V$ (again check-name extraction, zero Fullness/AC).
     - Using $\in$-induction in pure `ZF`, any elementary $k$ with $\mathrm{crit}(k) = \mu$ satisfies $k \upharpoonright V_\mu = \mathrm{id}_{V_\mu}$ (at successor $\beta + 1 < \mu$, $z \in k(x) \subseteq k(V_\beta) = V_\beta \implies k(z) = z \in k(x) \implies z \in x$). Applying `surjection_below_crit_impossible` to the **$(n+1)$-th iterate** $j_{n+1}$ (with $\mathrm{crit}(j_{n+1}) = \kappa_{n+1}$ and $V_{\kappa_n + 2} \in V_{\kappa_{n+1}}$) genuinely gives $\Theta^V(V_{\kappa_n + 2}) \le \kappa_{n+1} < \lambda$.
     - **Minor error on line 114:** Report calls $j_{n+1}$ "the $n$-th iterate $j_{n+1}$" (with $j_0 = j$, $j_{n+1}$ is the $(n+1)$-th iterate) and adds "(or pulled back by $j^{n+1}$ to $\kappa_0$)". You **cannot** pull $\Theta^V(V_{\kappa_n + 2}) \le \kappa_{n+1}$ back by $j^{n+1}$ to $\kappa_0$ because $\kappa_n + 2 \notin \mathrm{ran}(j^{n+1})$. To avoid iterates, one instead notes $\mathbb{P}_\alpha \times \omega \subseteq V_\beta$ for some $\beta < \kappa_n$, so $V \models \exists \beta < \kappa_n\,(V_\beta \twoheadrightarrow \kappa_n)$, and pulls **that** back by **$j^n$** to $\exists \beta < \kappa_0\,(V_\beta \twoheadrightarrow \kappa_0)$, contradicting `surjection_below_crit_impossible` for $j$ itself.

2. **Pure `ZF + AD ⊢ cf(ω_1) > ω` & $V(\mathbb{R}^*) \models \neg\mathrm{AD}$ (`SOLID` mathematically; `CAVEAT 2.3` in Lean):**
   - **Blowtorch check of the 1-move code-picking game:** Completely valid with **ZERO `DC` and ZERO `CC`**! Given $\langle \alpha_n : n < \omega \rangle$ with $\alpha_n < \omega_1$, Player I plays $n \in \omega$ on move 0; Player II plays a real $y \in \omega^\omega$ on odd moves and wins iff $y$ codes a prewellordering of $\omega$ of rank $\ge \alpha_n$. Player I cannot win (for any $n_0 = \tau(\emptyset)$, $\alpha_{n_0} < \omega_1$ guarantees some code $y$ exists, which II can play). By `AD`, II has a winning strategy $\Sigma$, deterministically producing $\langle y_n : n < \omega \rangle$ (playing $n$ then $0,0,\dots$ against $\Sigma$ — zero Choice!) and gluing their canonical surjections $d_n : \omega \twoheadrightarrow \alpha_n$ via `unpair` gives $\omega \twoheadrightarrow \sup_n \alpha_n$.
   - Since `ZFR` includes Replacement for $j$-formulas, $\langle \kappa_n : n < \omega \rangle \in V \subseteq V(\mathbb{R}^*)$ is cofinal in $\lambda = \omega_1^{V(\mathbb{R}^*)}$, giving $\mathrm{cf}^{V(\mathbb{R}^*)}(\omega_1) = \omega$ and hence $V(\mathbb{R}^*) \models \neg\mathrm{AD}$ (and $\neg\mathrm{AC}_\omega(\mathbb{R})$). Honest distinction from $L(\mathbb{R}^*)$ (which need not contain $\langle \kappa_n \rangle$) is accurate.
   - **`CAVEAT 2.3`:** In Lean, `ad_implies_omega1_regular_via_code_game` skips formalizing Gale–Stewart moves/strategies and takes `hDet` already collapsed to `(∃ n0, ∀ y, ¬ isCode (α n0) y) ∨ (∃ σ : Nat → Real, ∀ n, isCode (α n) (σ n))`.

3. **Non-liftability of $j$ (Section 2.3, `SOLID`):**
   - Since $\kappa_0$ becomes countable in $V[G]$ ($\gamma \ge \kappa_0$), $V(\mathbb{R}^*)$, and $L(\mathbb{R}^*)$, any $j^+$ with $\mathrm{crit}(j^+) = \kappa_0$ fixes $\omega$ pointwise and cannot lift a surjection $\omega \twoheadrightarrow \kappa_0$. Airtight.

---

## 3. Blowtorch Audit of Attack 2 — Apter–Sargsyan, Long Games, Small-Forcing Barrier, & Publication Ledger

### 3.1 Apter–Sargsyan (2004) & Singular Round-Bracket Cliff

- **Mathematical content (`SOLID` with minor polish caveats):**
  - Fixed-point case ($j(\mu) = \mu > \kappa_0$, $\gamma < \kappa_0$): For $t \in [j[\mu]]^{<\gamma}$, $s = j^{-1}[t]$ has $\mathrm{otp}(s) < \gamma < \kappa_0$, so its increasing enumeration $e : \mathrm{otp}(s) \xrightarrow{\sim} s$ is fixed on its domain by $j$, proving $j(s) = j[s] = t$ in pure `ZF`. Thus $j(f)''[j[\mu]]^{<\gamma} \subseteq j[\mu]$.
  - **`CAVEAT 3.1a` (Ordinal absorption in $\{j(\beta)+\kappa_0 : \beta < \mu\}$):** On line 137, $j(\beta) + \kappa_0 \notin j[\mu]$ IS true for all $\beta < \mu$ (if $j(\beta) + \kappa_0 = j(\alpha)$, write $\alpha = \beta + \delta$ with $\delta > 0$, then $j(\beta) + \kappa_0 = j(\beta) + j(\delta)$, left-canceling gives $\kappa_0 = j(\delta)$, impossible). However, $\beta \mapsto j(\beta) + \kappa_0$ is **not** injective (e.g., $j(0) + \kappa_0 = j(1) + \kappa_0 = \kappa_0$!). The set $\{j(\beta) + \kappa_0 : \beta < \mu\}$ still has order type $\mu$, as witnessed by the strictly increasing subfamily $\{j(\kappa_0 \cdot \xi) + \kappa_0 : \xi < \mu\}$.
  - **`CAVEAT 3.1b` ($\mu \to [\mu]^{<\gamma}_\lambda$ proof omitted):** On line 134, $\mu \to [\mu]^{<\gamma}_\lambda$ does NOT follow from $\mu \to [\mu]^{<\gamma}_\mu$ (missing a color in $\mu$ could miss a color above $\lambda$). It is nevertheless true by running the same fixed-point argument directly on $f : [\mu]^{<\gamma} \to \lambda$ (using $j(\lambda) = \lambda$ and $\kappa_0 < \lambda$).
  - **Rowbottom-like $\mu \to [\mu]^{<\gamma}_{\kappa_0, <\kappa_0}$ & $\mathrm{cf}(\mu) \neq \kappa_0$ at $j$-fixed $\mu$:** Mathematically **SOLID** (including the counterexample $\mu = \lambda^{+\kappa_0}$ at non-fixed cardinals).
  - **Sharp exponent ceiling at $\kappa_0$ (line 142):** **SOLID** — pulling back $\mu \to [\mu]^{<\kappa_0}_\mu$ requires handling $j([\mu]^{<\kappa_0}) = [\mu]^{<j(\kappa_0)}$, which includes subsets of order type $\kappa_0$ where $j(s) = j[s]$ fails.
  - **Local rank-segment version ($j : V_\beta \prec V_\beta$, limit $\beta > \lambda_j$, line 143):** **SOLID** — limit $\beta$ ensures every $f : [\mu]^{<\gamma} \to \mu$, $H = j[\mu]$, and witnessing bijections for $\mu < \beta$ lie in $V_{\mu+5} \subseteq V_\beta$, preserving absoluteness of cardinals and partition relations.
  - **Singular cardinal refutation of $\delta \to (\delta)^2_2$ (`singular_cardinal_refutes_round_bracket_pair`):** **SOLID** (pure `ZF`, zero axioms in Lean).
- **Lean-vs-Report Mismatch (`REPAIR NEEDED`):**
  - `apter_sargsyan_fixed_point_rowbottom_and_cf` (`Wave10BCores.lean` lines 2323–2333) **NEVER proves `cf(μ) ≠ κ_0`** — its statement only proves the 3-line range bound `(∀ t ∈ [j[μ]]^γ, jf t < κ0) ∧ κ0 < j(κ0)`, directly contradicting its name, docstring (lines 2318–2322), and report table (lines 141, 187).
  - `apter_sargsyan_fixed_point_square_bracket` only formalizes missing 1 color (`κ0`) for a fixed exponent `SubGamma`, not missing $\mu$-many colors (contrary to header comment line 48) or `$<\gamma$`.

### 3.2 Davis Perfect Set Game & Mycielski–Blass Long-Game Refutation

- **Verdict: `SOLID` (with minor expositional/Lean caveats).**
  - Choice-free Davis Perfect Set Game $G^*(A)$: Both Player I (`davis_perfect_set_I_cantor_embed`, producing explicit $2^\omega \hookrightarrow A$) and Player II (`blockedAt_unique` + `davis_perfect_set_II_no_unblocked_in_A`, showing every $x \in A$ is uniquely blocked at some finite play `hist` via `leastNat` on `decodeBits`, zero `DC`/`CC`) are completely sound and genuinely formalized.
  - Mycielski (1964) / Blass (1975) refutation of $\mathrm{AD}(\omega_1, \omega)$ and $\mathrm{AD}_{\text{len }\omega_1}(2)$: Sound in pure `ZF` (a well-ordering of $2^\omega$ well-orders all Gale–Stewart strategies $\omega^\omega$, letting transfinite diagonalization of length $|\mathbb{R}|$ build an undetermined game without AC).
  - **Minor expositional caveat (line 151):** For $\mathrm{AD}_{\text{len }\omega_1}(2)$, the prose "I plays its first `1` at step $\alpha < \omega_1$; II plays a real code $y \in \mathrm{WO}_\alpha$" should specify that II plays $y(n)$ at moves $\alpha + n$ ($n < \omega$) *immediately after* I's first `1` at step $\alpha$ (since II cannot know $\alpha$ before step $\alpha$).
  - **Minor Lean caveats:** File header line 52 refers to a nonexistent `davis_perfect_set_II_countable` (actual theorems: `davis_perfect_set_II_no_unblocked_in_A` + `blockedAt_unique`), and `mycielski_omega1_game_yields_wo_reals` omits the final transfinite diagonalization `WO(2^ω) ⇒ ¬AD`.

### 3.3 Small-Forcing Independence Barrier — **CRITICAL ERRORS CAUGHT (`REPAIR NEEDED / BROKEN`)**

On lines 16 and 160 of `report.md`, Team 10-B claims:
> *Since $\kappa_0 \ge \Theta(\mathbb{R}) > \omega_1$ in pure `ZF` (Core 2.2), $\mathrm{Col}(\omega, \omega_1) \in V_{\kappa_0}$ is a small forcing below $\mathrm{crit}(j)$ — so it **lifts `ZFR`, `ZFR + DC`, `SR`, `TR`, and `rBC`**. Yet in $V[G]$, because $\mathrm{Col}(\omega, \omega_1)$ is well-orderable of size $\omega_1^V$ (hence $\omega_2^V$-cc in pure `ZF`!), for **every** regular cardinal $\delta \ge \omega_2^V$, $(S_\omega^\delta)^{V[G]} = (S_\omega^\delta)^V \sqcup (S_{\omega_1^V}^\delta)^V$ splits into two disjoint stationary sets! ... **$V[G]$ contains NO strong partition cardinals $\delta \ge \omega_2^V$ at all!***

**THIS CONTAINS TWO GENUINE MATHEMATICAL ERRORS:**

1. **BROKEN CLAIM 1 — $\mathrm{Col}(\omega, \omega_1^V)$ DOES NOT PRESERVE `DC` (HENCE DOES NOT LIFT `ZFR + DC`!):**
   - **Counter-Theorem (Pure `ZF`):** *For ANY $V \models \mathrm{ZF}$ and ANY $V$-generic $G \subseteq \mathrm{Col}(\omega, \omega_1^V)$,*
     $$V[G] \models \mathrm{DC} \implies V[G] \models \mathrm{AC}_\omega \implies V \models \mathrm{AC}_{\omega_1}.$$
   - **4-line Proof:** Let $\langle B_\alpha : \alpha < \omega_1^V \rangle \in V$ be an $\omega_1^V$-sequence of nonempty sets. In $V[G]$, $\omega_1^V$ is countable, so $\mathrm{AC}_\omega$ yields a choice function $h \in \prod_{\alpha < \omega_1^V} B_\alpha$ in $V[G]$. Fix a name $\dot{h} \in V$ and $p_0 \in G$ forcing $\forall \alpha < \check{\omega}_1^V\,(\dot{h}(\check{\alpha}) \in \check{B}_\alpha)$. Because $\mathrm{Col}(\omega, \omega_1^V)$ is **well-ordered** in $V$, for each $\alpha < \omega_1^V$ pick the least condition $q_\alpha \le p_0$ deciding $\dot{h}(\check{\alpha}) = \check{x}_\alpha$ for some (necessarily unique) $x_\alpha \in B_\alpha$; then $\alpha \mapsto x_\alpha$ is a choice function in $V$! $\square$
   - Because `ZFR + DC` does NOT imply $\mathrm{AC}_{\omega_1}$ (e.g., a countable-support symmetric extension below $\kappa_0$ preserves `ZFR + DC` while violating $\mathrm{AC}_{\omega_1}$), forcing with $\mathrm{Col}(\omega, \omega_1)$ over a general model of `ZFR + DC` **destroys `DC` (and `AC_ω`)**!
   - **Required Repair:** To preserve `DC` across $\mathrm{Col}(\omega, \omega_1)$, the ground model must satisfy `ZFR + DC + AC_{ω_1}` (e.g., `ZFR + DC_{ω_1}`), so maximal antichains of size $\le \omega_1$ can be mixed into names.

2. **BROKEN CLAIM 2 — $\mathrm{Col}(\omega, \omega_1^V)$ FAILS TO SPLIT $(S_\omega^\delta)^{V[G]}$ IN PURE `ZF`/`ZFR` WHEN $\omega_1^V$ IS SINGULAR:**
   - Pure `ZFR` (without `DC`/`AC_ω`) does NOT prove $\omega_1^V$ is regular (a Feferman–Lévy symmetric submodel below $\kappa_0$ lifts `ZFR` while making $\mathrm{cf}^V(\omega_1^V) = \omega$).
   - If $\omega_1^V$ is singular in $V$, then $(S_{\omega_1^V}^\delta)^V = \{\alpha < \delta : \mathrm{cf}^V(\alpha) = \omega_1^V\} = \emptyset$! Thus $(S_\omega^\delta)^{V[G]}$ does **NOT** split into two disjoint stationary sets!
   - **Clean Repair for pure `ZFR` / `rBC`:** Instead of $\mathrm{Col}(\omega, \omega_1^V)$, force with $\mathrm{Col}(\omega, \rho) \in V_{\kappa_0}$ where $\rho < \kappa_0$ is the **least regular uncountable cardinal** of $V$ (guaranteed to exist $< \kappa_0$ in pure `ZFR` and `rBC` by reflecting "$\kappa_0 < j(\kappa_0)$ is regular uncountable" via elementarity of $j$!). Because $\mathrm{Col}(\omega, \rho)$ is well-orderable of size $\rho$, our pure-`ZF` check confirms it preserves regularity and stationarity at every regular $\delta > \rho$ (for any name $\dot{C}$ of a club in $\delta$, $h(\alpha) := \sup_{q \in \mathbb{P}} \min\{\beta > \alpha : q \Vdash \check{\beta} \in \dot{C}\} < \delta$ defines a ground-model club $D \subseteq \dot{C}$ with zero Choice!), collapses $\rho$ to $\omega$, and splits $(S_\omega^\delta)^{V[G]} = (S_\omega^\delta)^V \sqcup (S_\rho^\delta)^V$ into two disjoint stationary sets for **every** regular uncountable cardinal $\delta$ of $V[G]$, killing **all** strong partition cardinals in $V[G]$ (via Kleinberg's pure-`ZF` theorem that $\delta \to (\delta)^\omega_2 \implies F_\omega(\delta)$ is an ultrafilter).

- **Verified `SOLID` parts of Section 3.3:**
  - `Add(ω, 1) ∈ V_{κ_0}` IS countable, so `AC_ω` (from `DC`) mixes names over countable maximal antichains; thus `Add(ω, 1)` **genuinely lifts `ZFR`, `ZFR + DC`, `SR`, `TR`, and `rBC`** while killing `AD` and all stronger determinacy axioms (Corollary 1.2 & line 161). (Also confirmed: small forcing $\mathbb{P} \in V_\delta$ preserves `rBC` at both limit and successor ranks $V_\alpha$ for $\alpha > \delta$, via coding $\mathbb{P} \times V_{\lambda+n} \hookrightarrow V_{\lambda+n}$.)
  - Compatibility with `hzyhhzy`'s Dec 27, 2026 GitHub note proving `ZF + rBC` yields a proper class of weakly Mahlo cardinals (answering Goldberg `2106.05916` Question 5.2) is **SOLID**.

### 3.4 Publication Ledger Audit (`report.md` lines 20–42) — **`REPAIR NEEDED`**

Four factual citation/publication-status errors were caught:

| Reference in `report.md` | Team 10-B Label | Actual Published Status |
| :--- | :--- | :--- |
| **Goldberg (`arXiv:2106.05916v3`)**, *Measurable cardinals and choiceless axioms* (line 32) | `[UNREFEREED PREPRINT]` | **PEER-REVIEWED / PUBLISHED:** *Annals of Pure and Applied Logic*, Vol. 175, Issue 1 (**2024**), 103323. |
| **Schlutzenberg (`arXiv:2002.01215v4`)**, *Reinhardt cardinals and iterates of $V$* (line 30) | `[UNREFEREED PREPRINT]` | **PEER-REVIEWED / PUBLISHED:** *Annals of Pure and Applied Logic*, Vol. 173 (**2022**). |
| **Ikegami–Trang (`arXiv:2304.00449v1`)**, *Preservation of AD via forcings* (line 34) | `[UNREFEREED PREPRINT]` | **PEER-REVIEWED / PUBLISHED:** *Israel Journal of Mathematics* (**2025**). |
| **Schlutzenberg**, *On the consistency of ZF with an elementary embedding from $V_{\lambda+2}$ into $V_{\lambda+2}$* (line 28) | "Schlutzenberg (2020), *Journal of Mathematical Logic*" | Preprint `2006.01077` was 2020; published online first in *JML* **2024**, Vol. 25, No. 2 (**2025**), Article 2450013. |

(Verified genuinely unrefereed/recent items: `2006.01084` [merged/superseded partly by published *Periodicity in the cumulative hierarchy* with Schlutzenberg], `2501.18958`, `2601.10231`, `2610.19088`, `2611.05140` [Hope Duncan, Gabriel Goldberg, Asaf Karagila, Nov 2026], CHEESE workshop list, lecture/talk slides, and `hzyhhzy` GitHub notes.)

---

## 4. Independent Lean 4.33.1 Verification & Classification of All 25 Core Theorems

### 4.1 Independent Build, Kernel Check & Axiom Audit

Copied `/tmp/reinhardt_lab/wave10/team10b/Wave10BCores.lean` to `/tmp/audit_10b_lean/Wave10BCores.lean` and ran:
1. `PATH="/tmp/lean433/lean-4.33.1-linux/bin:$PATH" lean -DwarningAsError=true -o Wave10BCores.olean Wave10BCores.lean` — **PASS (exit 0, zero warnings)**.
2. `PATH="/tmp/lean433/lean-4.33.1-linux/bin:$PATH" LEAN_PATH=/tmp/audit_10b_lean leanchecker --fresh Wave10BCores` — **PASS (exit 0)**.
3. `rg` scan for `axiom`, `sorry`, `admit`, `Classical`, `unsafe`, `implemented_by`, `extern`, `partial`, `noncomputable` — **0 code hits** (comments only).
4. Independent `audit_axioms.lean` printing `#print axioms` on all 25 theorems — **ZERO `Classical.choice`**, **ZERO `sorryAx`**, **ZERO custom axioms** across all 25 theorems (exact match with Team 10-B's table in `report.md` lines 171–191).

### 4.2 Ruthless Classification of All 25 Core Theorems

- **(a) Genuine Substantial Proofs (16/25):**
  1. `leastNat` (`[propext, Quot.sound]`, L111–114) — Constructive `Nat.find` via kernel `Acc.rec`. *(Comment nit: L65 & L94 inaccurately claim zero `propext`/`Quot.sound`; `omega` adds both.)*
  2. `unpair_pair` (`[propext, Quot.sound]`, L199–234) — Left inverse of Cantor pairing.
  3. `pair_unpair` (`[propext, Quot.sound]`, L236–254) — Right inverse of Cantor pairing.
  4. `encodeList_decodeList` (`[propext, Quot.sound]`, L293–294) — Computable bijection `List Nat ≃ Nat` (one way).
  5. `decodeList_encodeList` (`[propext, Quot.sound]`, L316–317) — Computable bijection `List Nat ≃ Nat` (other way).
  6. `baire_category_baire_space` (`[propext, Quot.sound]`, L577–594) — Pure-`ZF` Baire Category Theorem for $\omega^\omega$.
  7. `xor_involution_refutes_comeager_ground_reals` (`[propext, Quot.sound]`, L776–810) — Complete constructive tail-XOR homeomorphism refutation (avoids even `Classical.em`).
  8. `cohen_generic_diagonalizer_refutes_meager_ground_reals` (`[propext, Quot.sound]`, L916–947) — Complete primitive-recursive Kunen diagonalizer in $W$.
  9. `oxtoby_banach_mazur_II_implies_meager` (`[propext, Quot.sound]`, L1534–1654) — ~700-line choice-free greedy-antichain proof of Oxtoby's Theorem (Player II). Crown jewel of the file.
  10. `oxtoby_banach_mazur_I_implies_comeager_in_cone` (`[propext, Quot.sound]`, L1659–1776) — Full choice-free Oxtoby Player I direction.
  11. `col_dense_in_fn` (`[propext, Quot.sound]`, L1878–1925) — Dense order-embedding `Col(ω, X) ↪ Fn(ω, X)` from a single `x0 : X`.
  12. `fn_iso_prod_even_odd` (`[propext, Quot.sound]`, L1943–1986) — Even/odd order-isomorphism `Fn(ω, X) ≃o Fn(ω, X)^2` (up to `bound` field).
  13. `surjection_infinite_to_bijection` (`[propext, Quot.sound]`, L2043–2132) — Repeat-skipping bijection `ω ≃ X` from surjection `ω ↠ X` (under `[DecidableEq X]`, faithful to classical `ZF` equality).
  14. `davis_perfect_set_I_cantor_embed` (`[propext, Quot.sound]`, L2607–2691) — Explicit injection $2^\omega \hookrightarrow A$ from Player I winning strategy in Davis $G^*(A)$.
  15. `blockedAt_unique` (`[propext, Quot.sound]`, L2721–2781) — Strong-induction uniqueness of blocked real per finite play `hist`.
  16. `davis_perfect_set_II_no_unblocked_in_A` (`[propext, Quot.sound]`, L2790–2849) — Choice-free `leastNat` play-builder refuting unblocked reals in $A$ when II wins $G^*(A)$.

- **(b) Faithful Abstract Cores (6/25):**
  17. `cohen_extension_refutes_BM_determinacy` (`[propext, Quot.sound]`, L1812–1854) — Faithfully combines Cores 1.2–1.4 over `CohenExtSetup` without circularity (minor code duplication of Core 1.3's proof on L1826–1852).
  18. `surjection_below_crit_impossible` (**none**, L2191–2203) — Minimal 3-line core; faithful to the 3-line mathematical argument (elementarity + $j \upharpoonright X = \mathrm{id}_X$ abstracted into `hjf_surj`).
  19. `apter_sargsyan_fixed_point_square_bracket` (**none**, L2264–2272) — Faithfully proves $\kappa_0 \notin j(f)''[j[\mu]]^\gamma$ via `crit_not_in_range`. *Caveat:* formalizes 1 missing color and fixed exponent `SubGamma`, not missing $\mu$-many colors or `$<\gamma$`; $j(s) = j[s]$ is baked into `ApterSargsyanFixedSetup`.
  20. `apter_sargsyan_all_cardinals_above_lambda` (**none**, L2279–2312) — Faithfully formalizes the least-counterexample fixed-point lift (constructively concluding `¬¬ P μ`).
  21. `singular_cardinal_refutes_round_bracket_pair` (**none**, L2345–2405) — Clean, faithful, constructive refutation of $\delta \to (\delta)^2_2$ at every singular $\delta$ (borderline Category (a)).
  22. `mycielski_omega1_game_yields_wo_reals` (**none**, L2862–2948) — Faithfully builds the functional-graph injection and pullback strict linear order on $2^\omega$ into $\omega_1$ from `hDetCodeGame` and `hPS` (omits the final transfinite diagonalization `WO(2^ω) ⇒ ¬AD`).

- **(c) Thin Wrappers / Partially Unfaithful to Name or Docstring (3/25):**
  23. `cone_not_meager` (`[propext, Quot.sound]`, L597–600) — Faithful 3-line corollary of `baire_category_baire_space`.
  24. `ad_implies_omega1_regular_via_code_game` (`[propext, Quot.sound]`, L2158–2180) — Thin wrapper: skips formalizing Gale–Stewart moves/strategies; `hDet` is pre-collapsed to `AC_ω` for `isCode`, followed by 12 lines of `unpair`/`pair` gluing.
  25. `apter_sargsyan_fixed_point_rowbottom_and_cf` (**none**, L2323–2333) — **Thin & unfaithful to name/docstring/report (`REPAIR NEEDED`):** 3-line proof of `(∀ t, jf t < κ0) ∧ κ0 < j(κ0)` only; **completely omits the `cf(μ) ≠ κ_0` part** advertised in its identifier, docstring (L2318–2322), and report table (L141, L187).

### 4.3 Minor Hygiene / Documentation Issues

- **Stale `#L...` line anchors in `report.md`:** Nearly every `Wave10BCores.lean#L...` link in `report.md` is shifted by 10–27 lines (e.g., `col_dense_in_fn` linked as `#L1863-L1911` vs actual `L1878-L1925`; `mycielski_omega1_game_yields_wo_reals` linked as `#L2835-L2911` vs actual `L2862-L2947`).
- **Stale header identifier:** `Wave10BCores.lean` line 52 lists `davis_perfect_set_II_countable`, which does not exist in the file (`davis_perfect_set_II_no_unblocked_in_A` + `blockedAt_unique` are used instead).
- **Inaccurate axiom comments:** `Wave10BCores.lean` lines 65 and 94 claim `(ZERO axioms: no Classical.choice, no propext, no Quot.sound)` for `findRel`/`findFrom`, whereas `leastNat` uses `[propext, Quot.sound]` via `omega` (correctly reported in `report.md` line 173).
- **Dead code:** `unpairAux` (L133) and `listLt` (L320) are defined but unused.

---

## 5. Required Repairs Checklist (Prioritized)

1. **`[CRITICAL]` Repair Section 3.3 / Executive Summary (`report.md` lines 16, 160):**
   - Retract the false claim that $\mathrm{Col}(\omega, \omega_1)$ lifts `ZFR + DC` (either restrict `DC` preservation to ground models with $\mathrm{AC}_{\omega_1}$ / $\mathrm{DC}_{\omega_1}$, or clearly separate `Add(ω, 1)` [lifts `ZFR + DC`] from `Col(ω, ρ)` [lifts `ZFR`, `SR`, `TR`, `rBC`]).
   - In pure `ZFR`/`rBC` without assuming $\omega_1^V$ regular, replace $\mathrm{Col}(\omega, \omega_1)$ with $\mathrm{Col}(\omega, \rho) \in V_{\kappa_0}$ where $\rho < \kappa_0$ is the least regular uncountable cardinal of $V$ (exists by reflecting $\kappa_0 < j(\kappa_0)$).
2. **`[HIGH]` Fix Publication Ledger (`report.md` lines 28–34):** Move Goldberg `2106.05916` (*APAL* 2024), Schlutzenberg `2002.01215` (*APAL* 2022), and Ikegami–Trang `2304.00449` (*Israel J. Math.* 2025) to the peer-reviewed published section, and correct Schlutzenberg's $V_{\lambda+2}$ *JML* publication year from 2020 to 2024/2025.
3. **`[HIGH]` Fix `apter_sargsyan_fixed_point_rowbottom_and_cf` mismatch (`report.md` lines 141, 187; `Wave10BCores.lean` L2323–2333):** Either add the actual `cf(μ) ≠ κ_0` proof to Lean or update the theorem name/report claim to reflect that only the Rowbottom range bound was formalized.
4. **`[MEDIUM]` Patch Theorem 2 exposition (`report.md` line 114):** Add the 3-line pure-`ZF` weak-homogeneity proof of $\mathbb{R}^{V(\mathbb{R}^*)} = \mathbb{R}^*$, fix "$n$-th iterate $j_{n+1}$" $\to$ "$(n+1)$-th iterate $j_{n+1}$", and fix "(or pulled back by $j^{n+1}$ to $\kappa_0$)" $\to$ "(or pull back $\exists \beta < \kappa_n\,(V_\beta \twoheadrightarrow \kappa_n)$ via $j^n$ to $\kappa_0$)".
5. **`[LOW]` Polish notes:** Clarify $\{j(\kappa_0 \cdot \xi) + \kappa_0 : \xi < \mu\}$ for strict monotonicity (line 137), note $j(\lambda)=\lambda$ for $\mu \to [\mu]^{<\gamma}_\lambda$ (line 134), note $\alpha+n$ timing for $\mathrm{AD}_{\text{len }\omega_1}(2)$ (line 151), fix `Col(ω, V_ω) ≅ ℂ` (line 94), and refresh stale `#L...` anchors and Lean docstring nits.
