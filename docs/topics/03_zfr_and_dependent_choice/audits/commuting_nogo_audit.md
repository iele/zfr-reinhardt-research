# Final Ruthless Adversarial Audit Report — Wave 6A

**Date:** 2026-12-28  
**Audited Targets:**
- [`w6a_report.md`](../commuting_and_fixed_embedding_nogo.md)
- [`CommutingNoGo6A.lean`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean) (and its full Lean dependency stack in `/tmp/reinhardt_lab/round6/w6a/lean_6a/`)
- Cross-checked verbatim against read-only notes [`47-shifted-tree-rank.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/obstructions/47-shifted-tree-rank.zh-CN.md), [`48-terminal-and-mahlo.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/obstructions/48-terminal-and-mahlo.md), [`107-history-gap.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/main/107-history-gap.zh-CN.md), [`20-countable-obstruction.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/obstructions/20-countable-obstruction.zh-CN.md), [`63-countable-test.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/main/63-countable-test.zh-CN.md), [`85-unselected-tails.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/main/85-unselected-tails.zh-CN.md), [`93-product-rank.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/main/93-product-rank.zh-CN.md), [`104-no-listed-rows.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/extensions/104-no-listed-rows.zh-CN.md), [`80-predicate-window.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/extensions/80-predicate-window.zh-CN.md), [`low-tag-tree.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/programs/low-tag-tree.zh-CN.md), and prior reports `r4_report.md`, [`x1_report.md`](../../06_combinatorics_and_compactness/games_open_determinacy_and_karp_ranks.md).

**Read-Only Repo Check:** `git -C /home/antigravity/large-cardinal-research status --short` returned empty (exit 0). Zero modifications to the research repository.

---

## Executive Verdict Table

| Item | Verdict | Summary of Findings |
|---|---|---|
| **`CommutingNoGo6A.lean`** (all 12 theorems incl. 6 `ModelsZFAxioms` liftings) | **PASS** | Independently verified via `leanchecker --fresh CommutingNoGo6A` (exit 0) and `#print axioms` on all 12 theorems (`[propext, Classical.choice, Quot.sound]`, zero `sorry`/extra `axiom` across all `lean_6a/*.lean`). **Zero vacuity:** `ClosedLimit ζ` does NOT assume regularity, so `I3` $\lambda(j)$ genuinely satisfies `ClosedLimit λ(j)`; `no_lower_crit_fixing_embedding` sets $h = \delta$, $d = j$, $e = j \circ j$ (no `WeakProto` smuggling), so $j \restriction V_{j(\delta)+1}$ genuinely suffices. |
| **Thm 6A-1** (Regimes 1, 2, 3a, 3b) | **PASS WITH MINOR CAVEAT** | Regimes 1, 3a, 3b are 100% airtight (exact Kuratowski ranks verified). Regime 2 is valid with a minor rank typo on line 88 ($\lhd_\delta \in V_{\delta+5} \setminus V_{\delta+4}$, not $V_{\delta+4}$, still $\in V_\zeta$) and slight compression on line 90. Also line 30 overstates `FixesEmbedding ζ k j` $\Leftrightarrow$ full $\{\in, j\}$-elementarity for *arbitrary* `ClosedLimit ζ` (true for global `ZF(j)`, closed heights, and $\operatorname{cf}(\zeta) = \omega$, but false when $\operatorname{cf}(\zeta) = \operatorname{crit}(k)$). |
| **Cor 6A-1a** (Mutual Self-Fixing Refutation) | **PASS** | 100% airtight and machine-verified in Lean 4 (both bounded and `FixesEmbedding` forms). Minor prose compression in global proof (omitting the 2-line derivation of $k(\delta)=\delta$ and $k(j(\delta)+1)=j(\delta)+1$ from $k^+(j)=j$, which IS proved in Lean as `FixesEmbedding.fixes_bound`). |
| **Cor 6A-1b** (Strict $\lambda(j) < \operatorname{crit}(k)$ & `I3`-Level No-Go) | **PASS** | 100% airtight; internal $n \in \omega^V$, strict supremum, and `I3` ($\zeta = \lambda(j)$) all machine-verified and verified non-vacuous (`ClosedLimit λ(j)` genuinely holds for `I3` in pure `ZF`). Global item (3) holds in `ZF(j, k)` via Collection. |
| **Thm 6A-2** (Topology, $\mathrm{OD}(V_{\lambda(q)})$-Avoidance, Well-Orderability Boundary & Counterexample $B$) | **REPAIR NEEDED** (Part 1 set-sized version & line 168); **PASS** (Part 1 global, Part 2, Part 3a/3b, Counterexample $B$) | **Real bug in Part 1:** Line 143 calls unbounded $\mathcal E_h$ a "set" (it can be a proper class), and line 168 **falsely claims** $\Gamma^*_h$ is definable inside $V_{\Theta(V_{h+2})}$ from $h$ alone. Every $e \in \mathcal E_h$ has $L = e(h) > \Theta(V_{h+2})$ (by Thm 6A-1 Regime 2!), so $V_{\Theta(V_{h+2})}$ contains ZERO members of $\mathcal E_h$ and cannot define $X_h$ or $\Gamma^*_h$; thus a set-sized $q : V_\eta \prec V_\eta$ with only $\eta > \Theta(V_{h+2})$ closed need NOT fix global $X_h$. **Clean repair:** keep global $q : V \prec V$ as-is, and for set-sized $q : V_\eta \prec V_\eta$ use $X_h^{V_\eta}$ assuming $\mathcal E_h^{V_\eta} \neq \emptyset$. Parts 2, 3a, 3b, and Counterexample $B$ are 100% airtight! |
| **Thm 6A-3** (Explicit 0-Definable $\neg \mathrm{AC}_\Lambda(\Lambda^\omega)$ Witness) | **PASS WITH MINOR CAVEAT** | Proof is 100% valid (and properly uses $\mathcal E_i^{V_\Lambda}$). Tiny terminology slip on line 205 calling $\gamma = \sup_n \gamma_n$ a "closed segment $V_\gamma$"; $\operatorname{cf}(\gamma) = \omega$, so $\gamma$ is simply a **limit** ordinal $> \Theta(V_{i+2})$ fixed by $q$ (exactly as in `104.1` line 35), which is all the proof needs. |
| **Prop 6A-4** (Exact Definability Barrier for `104.2`) | **PASS WITH MINOR CAVEAT** | Formal statement ($\exists q : (V_\Lambda, \in, A) \prec (V_\Lambda, \in, A)$ with $\operatorname{crit}(q) > \beta$) is 100% airtight (full $\{\in\}$-elementarity of $q = j^+(j)$ on closed $V_\Lambda$ verified via Lévy reflection clubs). The parenthetical "(nor refute $R(\Lambda)$)" on line 214 is also true for bounded-parameter clubs $C$, via the unstated 3-line fact $V_\kappa \prec V_\Lambda \implies V_{j(\kappa)} \prec V_\Lambda \implies \operatorname{crit}(q) = j(\kappa) \in C$. |
| **Thm 6A-5 Part 1** (Plateau Terminal-Node Bypass of `47` §6) | **PASS** | **Genuinely brilliant and 100% airtight!** Zero Choice, zero `DC`. Verified `47` §2's pointwise bound holds for ANY $(\circ, \cdot)$-closed $A \subseteq A_0$ without assuming $u(X_A)=X_A$; `main/85` yields genuine ZF-well-foundedness; Subclaim weight transfer and exact subtree isomorphism $r_{v\circ z}^A(T_{D_z}^A) = r_v^A(T_D^A, w^*) \le k$ hold verbatim. (Minor rank note: $T_D^A, r_v^A$ live in $V_{k+12} \subset V_{k+\omega} \subset V_Z$, slightly above "$V_{k+8}$".) |
| **Thm 6A-5 Part 2** (Refutation of Self-Preserving Witness-Rich Alphabet) | **REPAIR NEEDED (FATAL PROOF BUG AS WRITTEN; CLEAN 1-LINE REPAIR)** | **CRITICAL BUG (line 67 / 71–72 / 81):** Line 67 falsely claims $t(D_z) = D_z \iff \forall B \subseteq k\,(B \in D_z \leftrightarrow F_t(B) \in D_z)$. **FALSE!** The RHS is automatically implied by $\mathrm{Fix}_k(t) \in D_z$ even when $t(D_z) \neq D_z$ — refuted directly by **`47` §3's own $P$ and $E$** ($\mathrm{Fix}_k(P)=\mathrm{Fix}_k(w)\in E$, yet $P(E)\neq E$!) and by $(q, \{B \subseteq k : \kappa_0 \in q(B)\})$. Thus the witness $t$ picked in line 72 does NOT guarantee $t(D_z) = D_z$, breaking line 81's $w(E') = E'$. Moreover, with only $u(X_A) = X_A$ ($V_{k+1}$-signatures), $t(D_z)=D_z$ cannot be read from $X_A$ nor transported by $z \in \mathcal E_Z$. **EXACT REPAIR:** Replace $X_A \in V_{k+7}$ by the enriched $V_{k+2}$-signature set $\widetilde X_A := \{u \restriction V_{k+2} : u \in A\} \in V_{k+6} \subset V_Z$ (actually LOWER rank!) and test $g(D_z) = D_z$ directly for $g \in \widetilde X_A$. Every step then becomes 100% airtight! |
| **Cor 6A-5a** ($\delta_0 \le \alpha_* < \Theta(V_{k+6}) < h$ & Exact Expulsion) | **REPAIR NEEDED (INHERITS PART 2 BUG + MINOR $h = h_{\min}$ SLIP; COMPLETELY VALID ONCE REPAIRED)** | Inherits Thm 6A-5 Part 2's bug because $A_{\alpha+1}$ only requires $u(X_\alpha) = X_\alpha$ instead of $u(\widetilde X_\alpha) = \widetilde X_\alpha$. Also line 99's "choose $h > \max(\delta_0, \beta^*)$ unboundedly-outward-moving" is sloppy: `low-tag-tree` §1–§2 and `47` §3 strictly require $h = h_{\min}$ (the **least** unboundedly-outward-moving point), NOT an arbitrary one; however, we prove in 3 lines that **$h_{\min} > \max(\delta_0, \beta^*)$ holds automatically**! Replacing $X_\alpha$ by $\widetilde X_\alpha := \{u \restriction V_{k+2} : u \in A_\alpha\}$ and taking $h = h_{\min}$ makes **every conclusion of Cor 6A-5a 100% unconditionally true in pure `ZF`** (with the sharper bound $\delta_0 \le \tilde\alpha_* < \Theta(V_{k+5}) < h$ and exact expulsion $q \restriction V_Z \in A_{\operatorname{crit}(q)} \setminus A_{\operatorname{crit}(q)+1}$). |

---

## Detailed Audit by Section

### 1. Audit of [`CommutingNoGo6A.lean`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean) (Anti-Vacuity, Exact Definitions & Independent Kernel Verification)

#### 1.1 Independent Verification Logs
1. **Kernel verification:**
   ```text
   PATH=/tmp/lean433/lean-4.33.1-linux/bin:$PATH \
   LEAN_PATH=/tmp/reinhardt_lab/round6/w6a/lean_6a \
   /tmp/lean433/lean-4.33.1-linux/bin/leanchecker --fresh CommutingNoGo6A
   Exit code: 0 (LEANCHECKER_OK)
   ```
2. **Axiom audit across all 12 main theorems** (including `Bk.no_fixing_embedding_at_sup`, which was omitted from the 11-line `#print axioms` footer of `CommutingNoGo6A.lean` though its `ModelsZFAxioms` wrapper was checked):
   Every single one of the 12 theorems depends strictly on `[propext, Classical.choice, Quot.sound]`.
3. **Forbidden-token scan across the entire `lean_6a/*.lean` stack:**
   `rg -n '\b(sorry|admit|axiom |unsafe |implemented_by|extern )\b' /tmp/reinhardt_lab/round6/w6a/lean_6a/*.lean` returned ONLY comments (`CoarseBerkeley4B1.lean:6`, `CommutingNoGo6A.lean:7`, `Axioms.lean:225`). Zero `sorry`, zero extra `axiom`, zero `unsafe`.

#### 1.2 Exact Definition & Anti-Vacuity Audit
- [`ModelsZFAxioms`](../../../../lean/upstream_berkeley_base/Axioms.lean#L227-L228): Pure first-order `ZF` (Extensionality, Empty, Pair, Union, Power, Infinity, Foundation, Separation scheme, Replacement scheme) in the language $\{\in\}$, zero Choice.
- [`Elementary`](../../../../lean/upstream_berkeley_base/Embeddings.lean#L53-L55): `IsFun j M M` plus full first-order satisfaction equivalence for all standard finite formulas `Formula ι`.
- [`CriticalAt`](../../../../lean/upstream_berkeley_base/Embeddings.lean#L57-L58): `Ord c ∧ app j c ≠ c ∧ ∀ x, x ∈ c → app j x = x`.
- [`restrictV`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L48-L49) and [`FixesEmbedding`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L65-L66):
  - `restrictV j α := graph (vRank α) (app j)` (literally $j \restriction V_\alpha$).
  - Bounded fixing is literally `app k (restrictV j α) = restrictV j α` — **zero smuggling of `WeakProto`** (the word `WeakProto` appears nowhere in the code).
  - `FixesEmbedding ζ k j := ∀ α, Ord α → α ∈ ζ → app k (restrictV j α) = restrictV j (app k α)` (literally $k^+(j) = j$ on $V_\zeta$).
- **Audit of the $\alpha \ge j(\delta)+1$ mechanism ([`no_lower_crit_fixing_landing_map`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L477-L603)):**
  Our initial red-flag suspicion was how $k$ fixing ONLY $j \restriction V_{j(\delta)+1}$ could determine `trace (j ∘ j) h y`. Line-by-line inspection confirms **zero gap**:
  - The proof sets **`h := δ`** (NOT `j(δ)`!), `d := j`, and `e := compM (vRank ζ) j j` ($j \circ j$).
  - `app d δ = j(δ) ∈ j(j(δ)) = app e δ`, and `d, e` agree on all `x ∈ δ` (both equal `x`).
  - For every $A \subseteq \delta$, $A \in V_{\delta+1} \subseteq V_\alpha$ AND `app d A ⊆ app d δ` (lines 549–555), so `app d A ∈ V_{j(δ)+1} ⊆ V_α`! Thus `app (j ∘ j) A = app f (app f A)` where `f := restrictV j α`, so `s(n) = trace (j ∘ j) δ (b(n)) = dblTrace f δ (b(n))` (lines 537–560)!
  - Every `s(n) ⊆ pow δ` lies in $V_{\delta+2} \subseteq V_{j(\delta)+1} \subseteq V_\alpha$ (lines 526–536), so `app d (app s n) = app f (app s n)` (line 574)!
  - Internal `omega_induction` proves `app k (app b n) = app b n` and `app k (app s n) = app s n` for all `n ∈ omega V`, whence `app k s = s`, and `no_lower_crit_fixing_twinSeries` closes `False` directly via `TwinSeries.fixes_move` + `row_min`. **100% airtight.**
- **Anti-Vacuity of [`ClosedLimit`](../../../../lean/first_order_zf/VHierarchy.lean#L266-L271) at `I3` ($\zeta = \lambda(j)$):**
  ```lean
  structure ClosedLimit (ζ : V) : Prop where
    ord : Ord ζ
    omega_mem : omega V ∈ ζ
    limit : ∀ α, α ∈ ζ → succ α ∈ ζ
    bound_closed : ∀ x, x ∈ vRank ζ → Height.bound x ∈ ζ
    past_closed : ∀ α, α ∈ ζ → past (up α α) ∈ ζ
  ```
  **Crucial check:** `ClosedLimit ζ` does **NOT** require $\operatorname{cf}(\zeta) > \omega$! Let $j : V_\lambda \prec V_\lambda$ be an `I3` embedding in `ZF` with $\kappa_n = j^n(\delta)$ and $\lambda = \sup_{n<\omega} \kappa_n$. Then:
  1. `Ord λ`, `ω ∈ λ`, and `limit` hold immediately.
  2. `bound_closed`: For $x \in V_\lambda$, pick $n < \omega$ with $x \in V_{\kappa_n}$. For any well-founded relation $r$ on $x$, if its rank were $\ge \kappa_n$, restricting to an initial segment $a \subseteq x$ of rank $\kappa_n$ gives $(a, r') \in V_{\kappa_n}$ fixed by $j_n : V_\lambda \prec V_\lambda$ ($\operatorname{crit}(j_n) = \kappa_n$), whose rank function $f : a \to \kappa_n$ lies in $V_{\kappa_n+1} \subset V_\lambda$; applying $j_n$ yields a rank function of $(a, r')$ with range $\kappa_{n+1} \neq \kappa_n$, contradiction. Thus every well-founded rank on $x$ is $< \kappa_n$, so `Height.bound x ≤ κ_n < κ_{n+1} < λ`.
  3. `past_closed`: For $\alpha < \lambda$, pick $n < \omega$ with $\alpha + 1 < \kappa_n$. Since $\kappa_n$ is `Thin`, the least `Thin` ordinal above $\alpha + 1$ satisfies `past {α} ≤ κ_n < λ`.
  Therefore **every `I3` height $\lambda(j)$ genuinely satisfies `ClosedLimit λ(j)`**, and [`ModelsZFAxioms.no_fixing_embedding_at_sup`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L1407-L1416) is **100% non-vacuous**!
- **Internal $n \in \omega^V$ induction (`IterGood`):** Checked [`applyEmb2_eval`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L783-L886), [`applyEmb2_struct`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L889-L985), [`applyEmb2_crit`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L988-L1037), [`applyEmb2_landing_self`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L1040-L1066), [`applyEmb2_landing_comp`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L1069-L1130), [`applyEmb2_fixes`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L1133-L1175), [`crit_gt_iterates_when_fixing`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L1196-L1233), and [`crit_gt_sup_iterates_when_fixing`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L1238-L1310). All steps are rock solid.

**Verdict for `CommutingNoGo6A.lean`: PASS.**

---

### 2. Audit of `Thm 6A-1`, `Cor 6A-1a`, and `Cor 6A-1b`

- **Terminological Caveat (`w6a_report.md` line 30):**
  Line 30 states: *"In Lean (`CommutingNoGo6A.lean`), this is `FixesEmbedding ζ k j`. It is equivalent to $k : (V_\zeta, \in, j) \prec (V_\zeta, \in, j)$ being elementary for the class/graph predicate $j$."*
  - **Audit finding:** While $k : (V_\zeta, \in, A) \prec (V_\zeta, \in, A)$ always implies $\forall \alpha < \zeta,\, k(A \cap V_\alpha) = A \cap V_{k(\alpha)}$, the **converse** holds when (a) $V$ is global `ZF(A)` with Collection, or (b) $\zeta$ is a closed height (no cofinal map from any $V_\alpha$ to $\zeta$), or (c) $\operatorname{cf}(\zeta) = \omega$ (via writing $T_{\exists y\,\varphi} \cap V_\alpha = \bigcup_{n<\omega} X_n$ inside $V_\zeta$ and using $k(\omega) = \omega$). It **fails** for an arbitrary `ClosedLimit ζ` when $\operatorname{cf}(\zeta) = \operatorname{crit}(k) = \kappa$: taking a cofinal sequence $\langle \eta_\xi : \xi < \kappa \rangle$ of $k$-fixed heights below $\zeta$ and $A := \{(\xi, \eta) : \xi < \kappa,\, \eta_\xi \le \eta < \zeta\}$, we have $k(A \cap V_\beta) = A \cap V_{k(\beta)}$ for all $\beta < \zeta$, yet $(V_\zeta, \in, A) \models \forall \xi < \kappa\,\exists \eta\,((\xi, \eta) \in A)$ while $(V_\zeta, \in, A) \not\models \forall \xi < k(\kappa)\,\exists \eta\,((\xi, \eta) \in A)$.
  - **Impact:** None on `CommutingNoGo6A.lean` (which uses `FixesEmbedding` directly) or on `Cor 6A-1b(3)` (stated for global `ZF(j, k)` where Collection holds). Still, line 30 should qualify the equivalence to closed heights / global `ZF(j)` / $\operatorname{cf}(\zeta) = \omega$.
- **Regime 1 (lines 57–62, 77–83):** **PASS.**
  - Exact rank: $\operatorname{rk}(S_{n,A}) \le \delta$ (attained at $A = \delta$), so $\operatorname{rk}(\widehat D(e)) = \delta + 1$, hence $\widehat D(e) \in V_{\delta+2} \setminus V_{\delta+1}$.
  - Inside $(V_{\delta+1}, \in)$: $\delta$ is the unique largest ordinal, $\xi \mapsto \omega + \xi$ on $\delta$ has graphs inside $V_{\delta+1}$, and $V_\delta$ is 0-definable as the unique $W$ satisfying $\forall x\,(x \subseteq W)$, so $k(V_\delta) = V_\delta$ and $k \restriction V_\delta : V_\delta \prec V_\delta$ is elementary. Diagonal coloring and $Z(e) = \emptyset$ close the contradiction cleanly.
- **Regime 2 (lines 64–67, 85–90):** **PASS WITH MINOR CAVEAT.**
  - Strict bound $\zeta_{\mathrm{ord}}(\delta) < \Theta(V_{\delta+2}) < L$: verified! Prewellorders on $V_{\delta+2}$ live in $V_{\delta+5}$ with $\delta + 5 < L$, so closedness of $L$ gives $\Theta(V_{\delta+2}) < L$ strictly; and $\theta_0(\delta) < \Theta(V_{\delta+2})$ since $\mathcal W_\delta \subseteq V_{\delta+2}$.
  - **Minor rank typo (line 88):** Claims `$\lhd_\delta \subseteq \mathcal W_\delta \times \mathcal W_\delta$ ($\in V_{\delta+4}$)`. In fact, each $D \in \mathcal W_\delta$ has $\operatorname{rk}(D) = \delta + 1$, so $(D, E)$ has Kuratowski rank $\delta + 3$, and thus $\lhd_\delta$ has rank $\delta + 4$, meaning **$\lhd_\delta \in V_{\delta+5} \setminus V_{\delta+4}$**. This still lies inside $V_\zeta$ since $\zeta \ge \delta + 6$, so the theorem stands unaffected.
  - Also verified $\rho_\delta \in V_{\theta_0(\delta)+4} \subset V_\zeta$ (whether $\theta_0(\delta)$ is limit or successor, using $\theta_0(\delta) \ge \delta + 1$ from principal ultrafilters $P_\alpha \lhd_\delta D_\delta$), uniqueness of $\rho_\delta$ in $(V_\zeta, \in)$ without Replacement, and line 90's final step (noting that $k(\vec D(e)) = \vec D(e)$ follows from $\vec D(e) \in V_{\delta+5} \subset V_\zeta$ and $k(\omega)=\omega$, or one can directly run the diagonal coloring on each $D_{\beta_n}$ individually).
- **Regime 3a (lines 69–70, 92):** **PASS.**
  - Exact Kuratowski rank: $\operatorname{rk}((A, e(A))) \le L + 2$ (attained at $A = \delta$, $e(\delta) = L$), so $\operatorname{rk}(e_0) = L + 3$, hence $e_0 \in V_{L+4} \setminus V_{L+3}$ (same for $e \restriction V_{\delta+1}$).
  - The rank sequence $\alpha \mapsto V_\alpha$ ($\alpha < L$) is a subset of $V_L$ (since $L$ is limit), hence lies in $V_{L+1} \subset V_{L+4}$, making $V_L$ definable in $(V_{L+4}, \in)$ from $L = e_0(\delta)$. Since $\operatorname{cf}(L) > \omega$, $\langle (\beta_n, D_{\beta_n}) : n < \omega \rangle \in V_L \subset V_{L+4}$. Completely airtight.
- **Regime 3b, Cor 6A-1a, Cor 6A-1b:** **PASS.**
  - Note tiny prose compression in `Cor 6A-1a` global proof (lines 110–113): when assuming only $k^+(j) = j$, one first deduces $k(\delta) = \delta$ (from $k(j \restriction V_{\delta+1}) = j \restriction V_{k(\delta)+1}$) and $k(j(\delta)) = j(\delta)$ (from pointwise commutation) to obtain $k(j \restriction V_{j(\delta)+1}) = j \restriction V_{j(\delta)+1}$. This is already proved in full rigor in Lean ([`FixesEmbedding.fixes_bound`](../../../../lean/first_order_zf/CommutingEmbeddingsNoGo.lean#L685-L725)).

---

### 3. Audit of `Thm 6A-2` & Counterexample $B$

#### 3.1 REAL BUG FOUND in `Thm 6A-2` Part 1 (Set-Sized Case & Line 168) — **REPAIR NEEDED**
Look at `w6a_report.md` lines 142–143 and line 168:
- Line 142–143: *"Let $h$ be a closed height fixed by an elementary embedding $q : V \prec V$ (or $q : V_\eta \prec V_\eta$ with $\eta > \Theta(V_{h+2})$ closed) with $\operatorname{crit}(q) < h$, and assume the **set** of outward embeddings $\mathcal E_h := \{e : V_{h+1} \prec V_{L+1} \mid \operatorname{crit}(e) = h,\, e(h) = L\}$ is nonempty."*
- Line 168: *"Since $\Gamma^*_h$ is definable inside $V_{\Theta(V_{h+2})}$ from $h$ alone and $q(h) = h$, we have $q(\Gamma^*_h) = \Gamma^*_h$."*

**Two concrete errors here:**
1. **$\mathcal E_h$ is NOT in general a set** (under Super-Reinhardt, $L = e(h)$ is unbounded in $\mathrm{Ord}$, making $\mathcal E_h$ a proper class — whereas $X_h \subseteq (\theta_0(h))^\omega$ IS a set by Separation in $V$).
2. **$\Gamma^*_h$ (and $X_h$) are NOT definable inside $V_{\Theta(V_{h+2})}$ from $h$ alone!** By `Thm 6A-1` Regime 2 itself, **every** $e \in \mathcal E_h$ satisfies $L = e(h) > \Theta(V_{h+2})$, so $V_{\Theta(V_{h+2})}$ contains **ZERO** elements of $\mathcal E_h$! Consequently, for a set-sized embedding $q : V_\eta \prec V_\eta$ where we only assume $\eta > \Theta(V_{h+2})$ closed (without requiring $\mathcal E_h \cap V_\eta \neq \emptyset$ and restricting $X_h$ to $X_h^{V_\eta}$), $q$ is **NOT guaranteed** to fix the global $X_h$ or $\Gamma^*_h$!

**Clean Repair:**
- For **global** $q : V \prec V$: $X_h \subseteq (\theta_0(h))^\omega$ is a set definable in $(V, \in)$ from $h$ alone (via Separation), so $q(X_h) = X_h$ and $q(\Gamma^*_h) = \Gamma^*_h$. Delete the false claim that $\Gamma^*_h$ is definable inside $V_{\Theta(V_{h+2})}$.
- For **set-sized** $q : V_\eta \prec V_\eta$: define $X_h^{V_\eta} := \{\Gamma(e) : e \in \mathcal E_h \cap V_\eta\}$ and assume $\mathcal E_h \cap V_\eta \neq \emptyset$ (which automatically requires $\eta > L + 3 > \Theta(V_{h+2})$ for some witnessing $e$). Then $X_h^{V_\eta}$ and $\Gamma^*_h$ are definable inside $(V_\eta, \in)$ from $h$ alone, so $q(\Gamma^*_h) = \Gamma^*_h$.

#### 3.2 Verification of Lexicographical Prefix-Minimum, Part 2, Part 3a/3b, and Counterexample $B$ — **PASS**
- **Lexicographical prefix-minimum $\Gamma^*_h$:** Pure `ZF` (zero Choice), inductive nonemptiness of $\{\gamma \in X_h : \gamma \restriction n = \Gamma^*_h \restriction n\}$ is airtight, giving $\Gamma^*_h \in \overline{X_h} \setminus X_h$. And for any nonempty closed $F \subseteq X_h$ with $q_r(F) = F$, $\gamma^*_F$ IS definable inside $V_{\Theta(V_{h+2})}$ from the set parameter $F$ alone, so the no-$q_r$-fixed-closed-subset claim holds unconditionally even for global $X_h$ and set-sized $q$.
- **Part 2 ($X_h \cap \mathrm{OD}(V_{\lambda(q)}) = \emptyset$):** 100% airtight for BOTH global $q : V \prec V$ and set-sized $q : V_\eta \prec V_\eta$ ($\eta > \Theta(V_{h+2})$ closed, since $\operatorname{cf}(\eta) > \omega$ guarantees every $\alpha < \eta$ is eventually fixed by the tail iterates $q_r$, and we do not need $q_r$ to fix $X_h$).
- **Part 3a & 3b:** 100% airtight. In (3a), using a bijection $f : \theta \to Y$ ($\theta < \kappa_r(q)$) to surject $\theta \times \omega \twoheadrightarrow S$ gives $\operatorname{ot}(S) \le \omega \cdot \theta < \kappa_r(q)$ in pure `ZF` (zero Choice), and $q_r(Y) = Y \implies q_r(S) = S \implies q_r \restriction S = \mathrm{id} \implies \forall y \in Y,\, q_r(y) = y$, contradiction.
- **Part 3c (Counterexample $B$):** Every single property verified in pure `ZF`:
  1. Nonempty ($\langle \kappa_t \rangle \in B$).
  2. Well-orderable of cardinality $\lambda(q)$ in pure `ZF`: the map sending $y \in B$ to $(m_y, n_y, y \restriction m_y)$ (for the lex-least $(m_y, n_y)$ with $\forall t\,(y(m_y+t) = \kappa_{n_y+t})$) injects $B$ into $\omega \times \omega \times \lambda(q)^{<\omega}$, which is canonically well-orderable of size $\lambda(q)$ in pure `ZF`, while $\alpha \mapsto \langle \alpha, \kappa_0, \kappa_1, \dots \rangle$ injects $\lambda(q)$ into $B$.
  3. $q(B) = B$ (handling $n' = 0$ via shifting $(m, 0) \mapsto (m+1, 0)$) and hence $q_r(B) = B$ for ALL $r < \omega$ by induction ($q_{r+1}(B) = q^+(q_r)(q(B)) = q(q_r(B)) = B$).
  4. Zero $q_r$-fixed elements: checked $q_r(\kappa_i) = \kappa_{i+1}$ for all $i \ge r$ by induction on $r$; picking $t$ with $n + t \ge r$ gives $(q_r(y))(m+t) = \kappa_{n+t+1} > \kappa_{n+t} = y(m+t)$.
  5. $B \cap \mathrm{OD}(V_{\lambda(q)}) = \emptyset$.

---

### 4. Audit of Wall 1 (`Thm 6A-3` & `Prop 6A-4`)

- **`Thm 6A-3`:** **PASS WITH MINOR CAVEAT.**
  - Unboundedness of $I_{\mathrm{out}}$ in $\Lambda$: verified ($R(\Lambda)$ on club $(\alpha, \Lambda)$ gives $j$ with $\operatorname{crit}(j) > \alpha$, and $i = j(\operatorname{crit}(j)) \in I_{\mathrm{out}}$ via $e = j(j \restriction V_{\operatorname{crit}(j)+1}) \in V_\Lambda$).
  - Unlike `Thm 6A-2`, `Thm 6A-3` correctly uses $\mathcal E_i^{V_\Lambda}$ and $X_i = \{\Gamma(e) : e \in \mathcal E_i^{V_\Lambda}\}$.
  - **Minor terminology slip (line 205):** Calls $V_\gamma$ a *"closed segment $V_\gamma$ with $i + \Theta(V_{i+2}) < \gamma < \Lambda$ and $q(\gamma) = \gamma$"*. Building $\gamma$ as in `104.1` line 35 ($\gamma_0 = \Theta(V_{i+2}) + 1$, $\gamma_{n+1} = q(\gamma_n) + 1$, $\gamma = \sup_n \gamma_n < \Lambda$) yields a **limit** ordinal of cofinality $\omega$, NOT a closed height! All the proof actually needs is that $\gamma > \Theta(V_{i+2})$ is a limit ordinal fixed by $q$ (so $Q_r$ fixes $i$, $A_f \cap V_\gamma$, $f(i)$, and $\zeta_{\mathrm{ord}}(i) < \Theta(V_{i+2}) < \gamma$, contradicting `Thm 6A-1` Regime 2).
- **`Prop 6A-4`:** **PASS WITH MINOR CAVEAT.**
  - Verified full $\{\in\}$-elementarity of $q := j^+(j)$ on closed height $V_\Lambda$: for any $\Sigma_n$ formula $\varphi$, Lévy reflection in $V_\Lambda \models \mathrm{ZF}$ gives a 0-definable club $C_\varphi \subseteq \Lambda$ of $\alpha$ with $V_\alpha \prec_{\Sigma_n} V_\Lambda$; since $\alpha \in C_\varphi \implies j(\alpha), j^2(\alpha) \in C_\varphi$ and $j \restriction V_\alpha : V_\alpha \prec_{\Sigma_n} V_{j(\alpha)}$ transfers to $j(j \restriction V_\alpha) : V_{j(\alpha)} \prec_{\Sigma_n} V_{j^2(\alpha)}$, $q$ is fully elementary on $V_\Lambda$.
  - With $j(\kappa) > \max(\mu, \beta)$, $\operatorname{crit}(q) = j(\kappa) > \mu$ fixes $V_\mu$ pointwise, hence fixes $p \in V_\mu$, so every $\{\in, A\}$-formula translates to an $\{\in\}$-formula with parameter $p$ and is preserved by $q$.
  - **Minor caveat (line 214):** The parenthetical *"(nor refute $R(\Lambda)$)"* also requires $\operatorname{crit}(q)$ to hit any bounded-parameter-definable club $C \subseteq \Lambda$, not merely $\operatorname{crit}(q) > \beta$. That IS true — because super-Reinhardtness of $\kappa$ in $V_\Lambda$ implies $V_\kappa \prec V_\Lambda$, hence $V_{j(\kappa)} \prec V_\Lambda$, so for any club $C \subseteq \Lambda$ definable from $p \in V_\mu$ ($\mu < j(\kappa)$), $C \cap j(\kappa)$ is unbounded in $j(\kappa)$ and thus $\operatorname{crit}(q) = j(\kappa) \in C$! This 3-line step should be noted explicitly.

---

### 5. Audit of Wall 2 (`Thm 6A-5` & `Cor 6A-5a` — Highest Scrutiny)

#### 5.1 `Thm 6A-5` Part 1 (Plateau Terminal-Node Bypass of `47` §6) — **PASS**
Every single line of Part 1 was checked against [`47-shifted-tree-rank.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/obstructions/47-shifted-tree-rank.zh-CN.md) and [`85-unselected-tails.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/main/85-unselected-tails.zh-CN.md):
1. **Pointwise bound for arbitrary $(\circ, \cdot)$-closed $A \subseteq A_0$:** Verified `47` §2 lines 50–60 do **NOT** require $u(X_A) = X_A$! The proof embeds the subtree of $T_i^{X_A}$ below $(u)$ into $T_i^{u(X_A)}$ directly via $z \mapsto u(z)$, yielding $u(i) \le r_{\mathrm{id}}^{X_A}(T_i^{X_A}, (u)) \le r_{\mathrm{id}}^{u(X_A)}(T_i^{u(X_A)}) \le i < u(i)$, contradiction. Transporting $\forall i < k\,(r_{\mathrm{id}}^{X_A}(T_i^{X_A}) \le i)$ by $e$ gives $r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}) \le k$.
2. **Zero-Choice ZF-well-foundedness:** Checked `main/85` line 35: it proves there is **no nonempty terminal-free subtree** of $T_k^{e(X_A)}$ in pure `ZF` (zero Choice, zero `DC`). Hence $T_D^A$ is ZF-well-founded, so the nonempty plateau $S_D^A := \{w \in T_D^A : r_{\mathrm{id}}^{e(X_A)}(T_k^{e(X_A)}, e(w)) \ge k\}$ (containing $\emptyset$) has a **terminal node $w^* \in S_D^A$** with ZERO Choice.
3. **Subclaim (Strict-Below-$k$ Weight Transfer):** For $g := [w] \cdot u' \in A$ and $\alpha < k$, we verified both domain margins required by `47` §1 line 23: $G(d(g)(\alpha)) \le Z(k)$ (since $d(g)(\alpha) < k$) and $G(e(g)(\alpha)) \le Z(L)$ (since $e(g)(\alpha) < L$), and $d(g) \restriction V_\nu = e(g) \restriction V_\nu$, giving $((v \circ [w]) \cdot u')(\alpha) = d(g)(\alpha) = e(g)(\alpha) < k$. Bottom-up induction on $T_D^A$ is 100% airtight.
4. **Terminal node $w^*$ & subtree isomorphism:** Every child $w^{*\frown} u \in T_D^A$ lies outside $S_D^A$, so the Subclaim gives $r_v^A(T_D^A, w^{*\frown} u) < k = ((v \circ z) \cdot u)(k)$, witnessing $r_v^A(T_D^A, w^*) \le k$. Composition order matches `47` §2 line 58 (`[w^* ⌢ y_0] = z ∘ [y_0]`), so $y \in T_{D_z}^A \iff w^{*\frown} y \in T_D^A$ with identical weights $((v \circ z \circ [y]) \cdot u)(\alpha)$, proving $\beta_A(D_z) \le r_{v \circ z}^A(T_{D_z}^A) = r_v^A(T_D^A, w^*) \le k$.
5. **Minor rank note (line 16 / 78 of second chunk):** $s(u) = (F_u, S_u)$ has exact Kuratowski rank $k + 5$ (so $X_A \subseteq V_{k+6}$, $X_A \in V_{k+7} \subset V_Z$, exact!), while finite words $w \in X_A^{<\omega}$ have rank $k + 8$, $T_U^A \in V_{k+10}$, and the rank function $r_u^A \in V_{k+12} \subset V_{k+\omega} \subset V_Z$ (slightly above "$V_{k+8}$", still well below $V_Z$; `47` §2 line 48 uses $V_{k+\omega\cdot 2}$).

#### 5.2 FATAL PROOF BUG FOUND in `Thm 6A-5` Part 2 — **REPAIR NEEDED**

In `w6a_report.md` (offset lines 67, 71–72, 81), the proof of `Thm 6A-5` Part 2 claims:
> - *"for $t \in A$: $t(D_z) = D_z \iff \forall B \subseteq k\,(B \in D_z \leftrightarrow F_t(B) \in D_z)$;"* (line 67)
> - Defines $c_z := \min\{\min(S) : (F, S) \in X_A,\, S \neq \emptyset,\, k \setminus S \in D_z,\, \forall B \subseteq k\,(B \in D_z \leftrightarrow F(B) \in D_z)\}$ (line 71);
> - *"Pick $t \in A$ witnessing $c_z = \operatorname{crit}(t)$, $t(D_z) = D_z$, and $\mathrm{Fix}_k(t) \in D_z$."* (line 72)
> - *"From $t(D_z) = D_z$ we get $(z \cdot t)(U) = (z \cdot t)(z(D_z)) = z(t(D_z)) = U$, so $w(E') = E'$."* (line 81)

**Why Line 67 is FLAT-OUT FALSE (Two Explicit Counterexamples):**
Whenever $\mathrm{Fix}_k(t) \in D_z$, EVERY subset $B \subseteq k$ satisfies $B \cap \mathrm{Fix}_k(t) = t(B) \cap \mathrm{Fix}_k(t)$ (since $t(\alpha) = \alpha \implies (\alpha \in B \leftrightarrow \alpha \in t(B))$), so **$\forall B \subseteq k\,(B \in D_z \leftrightarrow F_t(B) \in D_z)$ is AUTOMATICALLY IMPLIED by $\mathrm{Fix}_k(t) \in D_z$** — it is 100% redundant and does **NOT** imply $t(D_z) = D_z$! (What equals $t(D_z) = D_z$ is $\mathrm{Fix}_k(t) \in t(D_z)$, NOT $\mathrm{Fix}_k(t) \in D_z$; cf. [`48-terminal-and-mahlo.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/obstructions/48-terminal-and-mahlo.md) line 13: *"A sufficient condition is $\mathrm{Fix}_k(p) \in p(E)$. Membership in $E$ alone does not prove this."*)

1. **Counterexample 1 (inside `47` §3 itself!):** In `47` §3 lines 80–82, $P = e(t) \restriction V_Z \in A_0$ agrees with $w = d(t) \restriction V_Z$ on $V_\nu$ and hence on all ordinals $< k$, so $\mathrm{Fix}_k(P) = \mathrm{Fix}_k(w) \in E$, which forces $\forall B \subseteq k\,(B \in E \leftrightarrow F_P(B) \in E)$ — **YET `47` §3 line 82 proves $P(E) \neq E$!**
2. **Counterexample 2 (elementary):** For any $q \in A_0 \setminus \{\mathrm{id}\}$ with $\kappa_0 := \operatorname{crit}(q) < k$ and $U := \{B \subseteq k : \kappa_0 \in q(B)\}$, we have $\mathrm{Fix}_k(q) \supseteq \kappa_0 \in U$ and $\forall B \subseteq k\,(B \in U \leftrightarrow q(B) \in U)$, **YET $q(U) \neq U$** because $\kappa_0 \in U$ while $q(U)$ is a nonprincipal $\kappa_1$-complete ultrafilter on $\kappa_1$ ($\kappa_0 \notin q(U)$)!

**Consequence:** The minimal witness $t \in A$ picked in line 72 for line 71's formula is NOT guaranteed to satisfy $t(D_z) = D_z$, which breaks line 81's derivation of $w(E') = E'$ and hence `47` §§4–5! Moreover, as stated, Hypothesis (1) of `Thm 6A-5` Part 2 ONLY assumes $u(X_A) = X_A$ where $X_A$ encodes $u \restriction V_{k+1}$ — which does NOT determine $u(D_z)$ for $D_z \in V_{k+2}$; and one cannot simply quantify over $A \in V_{Z+2}$ because $z \in A \subseteq \mathcal E_Z$ only acts on $V_Z$, so $z(A)$ is undefined!

#### 5.3 Exact 1-Line Repair Rescuing `Thm 6A-5` Part 2 AND `Cor 6A-5a`
Replace the $V_{k+1}$-signature set $X_A = \{(F_u, S_u) : u \in A\} \in V_{k+7}$ by the **enriched $V_{k+2}$-signature set**:
$$\widetilde X_A \;:=\; \bigl\{\,u \restriction V_{k+2} : u \in A\,\bigr\} \;\subseteq\; V_{k+5}, \qquad \widetilde X_A \;\in\; V_{k+6} \;\subset\; V_Z.$$
*(Bonus: $\widetilde X_A$ actually has **strictly lower** von Neumann rank $k + 5$ than $X_A$'s rank $k + 6$, because for $x \in V_{k+2}$ we have $\operatorname{rk}(x), \operatorname{rk}(u(x)) \le k + 1$, so $\operatorname{rk}((x, u(x))) \le k + 3$, hence $u \restriction V_{k+2} \in V_{k+5}$!)*

Check that EVERY SINGLE STEP of `Thm 6A-5` Part 2 now goes through with 100% rigor:
1. Hypothesis (1') becomes: $\forall u \in A,\; u(\widetilde X_A) = \widetilde X_A$ (note $d(\widetilde X_A) = v(\widetilde X_A) = \widetilde X_A$ is automatic since $v = d \restriction V_Z \in A$ and $\widetilde X_A \in V_{k+6} \subset V_Z$). Since $X_A$ is definable in $V_Z$ from $(k, \widetilde X_A)$, $u(\widetilde X_A) = \widetilde X_A \implies u(X_A) = X_A$.
2. Because $D_z \in V_{k+2}$, for every $t \in A$ with $g := t \restriction V_{k+2} \in \widetilde X_A$, **$t(D_z) = D_z \iff g(D_z) = D_z$** is now 100% exact!
3. Define inside $V_{k+7} \subset V_Z$ purely from $(k, \widetilde X_A, D_z)$:
   $$\tilde c_z \;:=\; \min\Bigl\{\,\min(\{i < k : g(i) > i\}) : g \in \widetilde X_A,\; (\exists i < k,\, g(i) > i),\; \{i < k : g(i) = i\} \in D_z,\; g(D_z) = D_z\,\Bigr\} \;<\; \delta.$$
4. Picking $t \in A$ with $t \restriction V_{k+2} = g$ attaining $\tilde c_z$ genuinely gives $\operatorname{crit}(t) = \tilde c_z < \delta$, $t(D_z) = D_z$, and $\mathrm{Fix}_k(t) \in D_z$.
5. Transporting $\tilde c_z$ and $\beta_A(D_z)$ (both definable in $V_{k+\omega} \subset V_Z$ from $(k, \widetilde X_A, D_z)$) first by $z \in A$ and then by $v = d \restriction V_Z \in A$ yields $\tilde c_{E'} = d(z(\tilde c_z)) = \operatorname{crit}(p)$ and $\beta_A(E') = d(z(\beta_A(D_z))) \le k$.
6. Now $w(E') = (v \cdot (z \cdot t))(v(z(D_z))) = v(z(t(D_z))) = v(z(D_z)) = E'$ holds **genuinely**, $P(E') = E'$ would force $P(\tilde c_{E'}) = \tilde c_{E'}$ contradicting $\operatorname{crit}(p) = \tilde c_{E'}$, so $P(E') \neq E'$, and `47` §§4–5 inside $A$ yields the airtight contradiction $r_{(P_n \cdot v') \circ P_n}^A(T_{E'}^A) < \beta_A(E')$!

#### 5.4 Audit of `Cor 6A-5a` — **REPAIR NEEDED (Same $\widetilde X_\alpha$ Fix + $h = h_{\min}$ Clarification)**
1. **Inherits Part 2's bug:** `Cor 6A-5a` defines $A_{\alpha+1} := \{u \in A_\alpha : u(X_\alpha) = X_\alpha\}$ using the $V_{k+1}$-signatures $X_\alpha$, which cannot invoke the repaired `Thm 6A-5` Part 2. **Repair:** Define
   $$\widetilde X_\alpha := \{u \restriction V_{k+2} : u \in A_\alpha\} \subseteq V_{k+5}, \qquad A_{\alpha+1} := \{u \in A_\alpha : u(\widetilde X_\alpha) = \widetilde X_\alpha\}, \qquad A_\lambda := \bigcap_{\alpha < \lambda} A_\alpha,$$
   and $\tilde\alpha_* := \min\{\alpha : \widetilde X_{\alpha+1} = \widetilde X_\alpha\} < \Theta(V_{k+5}) < h$.
2. **Minor hypothesis error on offset line 99 ($h > \max(\delta_0, \beta^*)$):**
   Line 99 says *"choose $h > \max(\delta_0, \beta^*)$ unboundedly-outward-moving"*. This is sloppy: [`low-tag-tree.zh-CN.md`](https://github.com/hzyhhzy/large-cardinal-research/blob/main/research-notes/programs/low-tag-tree.zh-CN.md) §§1–2 and `47` §3 line 76 **strictly require $h$ to be the LEAST unboundedly-outward-moving ordinal $h_{\min}$** (otherwise $j \restriction V_h$ need not form a set and $\theta_\xi < h$ fails!).
   **However, $h_{\min} > \max(\delta_0, \beta^*)$ holds AUTOMATICALLY in pure `ZF`!**
   *3-line proof:* Let $x \le \beta^*$ and let $j : V_\Lambda \prec V_\Lambda$ be any eligible embedding ($\Lambda$ a limit cardinal $> \delta_0$, $j(\delta_0) = \delta_0$, $\operatorname{crit}(j) < \delta_0$). If $\Lambda \le \beta^* + \omega$, then $j(x) < \Lambda \le \beta^* + \omega$. If $\Lambda > \beta^* + \omega$, then $\Lambda$ is a limit-of-limit ordinal $> \max(\delta_0, \beta^*)$, so by `Theorem R4-2(1)` (`r4_report.md` line 179), $\beta^* = \sup_{\gamma < \delta_0} \beta_\gamma$ is definable in $V_\Lambda$ from $\delta_0$ alone; hence $j(\beta^*) = \beta^*$ and $j(x) \le \beta^*$. Thus every $x \le \beta^*$ has images bounded by $\beta^* + \omega$, forcing $h_{\min} > \max(\delta_0, \beta^*)$ automatically!
3. **Verification of all remaining steps of `Cor 6A-5a` (with $\widetilde X_\alpha$ and $h = h_{\min}$):**
   - $(\circ, \cdot)$-closure of $A_\alpha$: verified via $(u_1 \cdot u_2)(\widetilde X_\alpha) = (u_1 \cdot u_2)(u_1(\widetilde X_\alpha)) = u_1(u_2(\widetilde X_\alpha)) = \widetilde X_\alpha$.
   - Definability of $\langle (A_\alpha, \widetilde X_\alpha) : \alpha \le \tilde\alpha_* \rangle$ inside $V_{G(k)}$ from $(k, h, \nu, \delta_0)$: verified ($A_\alpha \in V_{Z+2}$, Tarski truth for $V_Z$ lives in $V_{Z+\omega} \subset V_{G(k)}$ since $G(k) = Z + \omega^2$, and $G(k) \le Z(L)$).
   - Verification of hypothesis (2) for $A_* = A_{\tilde\alpha_* + 1}$ under $\tilde\alpha_* < \kappa_0^{\mathrm{fork}}(G(k))$: verified ($[f]_{D_z} \mapsto e(z(f))(k)$ well-orders $P_k/D_z$ with $R(D_z) < \theta_k < h$; high $q \in \mathcal E_\eta$ fixing $(k, h, \nu, \delta_0, Z, R(D_z))$ gives $q(D_z) = D_z$ via `main/93`, $\mathrm{Fix}_k(q) \in D_z$ via diagonal coloring, and $q \restriction V_Z \in A_*$).
   - Catapult via `Theorem R4-2(1)`: $G(k) = h \cdot 2 + \omega^2 \cdot (k+1) > \max(\delta_0, \beta^*)$ is a limit-of-limit ordinal; $q_0 \in \mathcal E_{G(k)}$ witnessing $\kappa_0^{\mathrm{fork}}(G(k))$ fixes $\tilde\alpha_* > \kappa_0^{\mathrm{fork}}(G(k))$ while $\mathrm{Fix}(q_0) \cap \delta_0 = \kappa_0^{\mathrm{fork}}(G(k))$, forcing **$\delta_0 \le \tilde\alpha_* < \Theta(V_{k+5}) < h$**!
   - Exact expulsion: for every $q \in \mathcal E_{G(k)}$ fixing $k$ with $\mu := \operatorname{crit}(q) < \delta_0$, we have $q(\alpha) = \alpha$ for $\alpha < \mu$ (so $q \restriction V_Z \in A_\mu$ by transfinite induction) and $\mu < q(\mu) < q(\delta_0) = \delta_0 \le \tilde\alpha_*$, so $q(\widetilde X_\mu) = \widetilde X_{q(\mu)} \subseteq \widetilde X_{\mu+1} \subsetneq \widetilde X_\mu$, hence **$q \restriction V_Z \in A_{\operatorname{crit}(q)} \setminus A_{\operatorname{crit}(q)+1}$**!

---

## Required Repairs Checklist (Exact Action Items)

1. **`Thm 6A-5` Part 2 & `Cor 6A-5a` (CRITICAL — must fix):**
   - Replace $X_A = \{(F_u, S_u) : u \in A\} \in V_{k+7}$ with $\widetilde X_A := \{u \restriction V_{k+2} : u \in A\} \in V_{k+6} \subset V_Z$ in `Thm 6A-5` Part 2 Hypothesis (1), the definition of $c_z$ (replacing the false clause $\forall B \subseteq k\,(B \in D_z \leftrightarrow F(B) \in D_z)$ with $g(D_z) = D_z$ for $g \in \widetilde X_A$), and `Cor 6A-5a`'s hierarchy $\widetilde X_\alpha$ (sharpening $\Theta(V_{k+6})$ to $\Theta(V_{k+5})$).
   - In `Cor 6A-5a` Part 2, set $h := h_{\min}$ (the *least* unboundedly-outward-moving point of `low-tag-tree` §1) and include the 3-line proof that $h_{\min} > \max(\delta_0, \beta^*)$ automatically.
   - Change the rank margin "$V_{k+8}$" for computing $T_U^A$ and $r_u^A$ to $V_{k+\omega}$ (exact rank $V_{k+12} \subset V_{k+\omega} \subset V_Z$).
2. **`Thm 6A-2` Part 1 (MODERATE — must fix):**
   - Clarify that $\mathcal E_h$ is in general a class (only $X_h \subseteq (\theta_0(h))^\omega$ is a set).
   - Delete the false claim on line 168 that $\Gamma^*_h$ is definable inside $V_{\Theta(V_{h+2})}$.
   - Separate the global case ($q : V \prec V$, $X_h$ definable in $V$ from $h$) from the set-sized case ($q : V_\eta \prec V_\eta$, using $X_h^{V_\eta}$ with $\mathcal E_h^{V_\eta} \neq \emptyset$).
3. **Minor polish items (LOW):**
   - `w6a_report.md` line 30: qualify `FixesEmbedding ζ k j` $\Leftrightarrow$ full $\{\in, j\}$-elementarity to global `ZF(j)` / closed heights / $\operatorname{cf}(\zeta) = \omega$.
   - `Thm 6A-1` Regime 2 line 88: fix rank typo $\lhd_\delta \in V_{\delta+4} \to V_{\delta+5} \setminus V_{\delta+4}$.
   - `Thm 6A-3` line 205: change "closed segment $V_\gamma$" to "limit segment $V_\gamma$".
   - `Prop 6A-4` line 214: add the 3-line $V_\kappa \prec V_\Lambda \implies V_{j(\kappa)} \prec V_\Lambda \implies j(\kappa) \in C$ justification for the parenthetical "(nor refute $R(\Lambda)$)".
