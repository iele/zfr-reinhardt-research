# Wave 8 Ruthless Adversarial Audit Report — Team 8-C

**Auditor:** Wave 8 Adversarial Auditor (Team 8-C)  
**Date:** December 28, 2026  
**Audited Deliverables (strictly read-only):**
- `report.md` (306 lines, 63,361 bytes)
- [`Wave8CCores.lean`](../../../../lean/standalone_cores/SingularSuccessorCores.lean) (853 lines, 18 main theorems + 4 `OrdModel` helper lemmas)

**Read-Only Safety Verified:**
- `git -C /home/antigravity/large-cardinal-research status --short` returned empty (exit 0); zero modifications.
- Zero modifications to any file in `/tmp/reinhardt_lab/wave8/team8c/`.

---

## Executive Verdict & Summary

**Overall Assessment:** Team 8-C produced an **unusually strong, mathematically high-integrity report**. Unlike Wave 7 Blast 7-3 (which had four genuinely broken main theorems), **every single main theorem in Team 8-C's report survived full adversarial blowtorch scrutiny** — including the four most suspicious targets:
- **Theorem 1A-3** (`first_disagreement_pushforward_dichotomy`, pure `ZF`, zero strong-limit hypothesis),
- **Candidate 1/2 Scenario B External Lift & Theorem 1B-1** (Lifting-vs-Internalization Exclusion Principle over $W_0 = L(V_{\lambda+1})$),
- **Theorem 1C-2** ($L(V_{\lambda+2}^W) \not\models \Sigma_1\text{-}V_{\lambda+3}$, killing Woodin's $L(E_0(\lambda))$ in pure `ZF` with zero unrefereed preprints), and
- **Theorem 2C-2** (Vopěnka–Solovay Non-Recoverability for arbitrary set parameters $p, q \in V$, which survives *even for non-well-orderable* $p, q \in V$ via Schlutzenberg `2002.01215` Fact 3.24 and never assumes $j(W) = W$!).

Moreover, **Theorem 1A-2** is actually **strictly stronger than Team 8-C realized**: its cited dependency on unrefereed `EvenOrdinals` Prop. 3.15 is completely removable (ordinary elementarity of $j : V_{\lambda+2} \prec V_{\lambda+2}$ already makes every $\kappa_n = j^n(\kappa_0)$ a $\beth$-fixed point in pure `ZF`).

However, our line-by-line adversarial audit caught **one genuine mathematical bug in a corollary**, **one 1-rank off-by-one bug in a proof**, **one sloppy justification**, **two citation mismatches**, **several minor edge-case/expositional gaps**, and **three thin-wrapper Lean theorems**:
1. **GENUINE BUG — Theorem 2C-2 Corollary 2, Bullet 2 (`report.md` L44 & L282 / offset L72):** Claims unconditionally for arbitrary set parameter $p \in V$ that the iterates form a *"strictly descending chain of `ZFC` inner models $\mathrm{HOD}_{j_n \restriction \mathrm{Ord}}$ such that $\mathrm{HOD}_{j_n \restriction \mathrm{Ord}}$ is never contained in any set-generic extension of $\mathrm{HOD}_{j_{n+1} \restriction \mathrm{Ord}}$."* **FALSE / UNPROVED when $p \notin \mathrm{OD}_{j \restriction \mathrm{Ord}}$:** we only have $\mathrm{HOD}_{j_1 \restriction \mathrm{Ord}} \subseteq \mathrm{HOD}_{j \restriction \mathrm{Ord}}(\{p\})$ (not $\subseteq \mathrm{HOD}_{j \restriction \mathrm{Ord}}$), and $k \restriction \nu \in \mathrm{HOD}_{j \restriction \mathrm{Ord}}(\{p\})$ need not lie in $\mathrm{HOD}_{j \restriction \mathrm{Ord}}$. **Exact Repair:** For arbitrary $p \in V$, $\mathrm{HOD}_{j \restriction \mathrm{Ord}}(\{p\})$ is never contained in any set-generic extension of $\mathrm{HOD}_{j_1 \restriction \mathrm{Ord}}$; the strictly descending chain $\langle \mathrm{HOD}_{j_n \restriction \mathrm{Ord}} \rangle$ requires $p \in \mathrm{OD}_{j \restriction \mathrm{Ord}}$ (e.g., parameter-free definability).
2. **MINOR PROOF BUG (1-character fix) — Theorem 1C-2 Step 1 (`report.md` L180):** Defines $F := \{(\xi, V_\xi^W) : \xi \le \lambda\} \in V_{\lambda+3}^W$ claiming *"rank $\lambda + 2$"*. In fact, the Kuratowski pair $(\lambda, V_\lambda^W)$ has rank $\lambda + 2$, so $F$ has rank **$\lambda + 3$** and **$F \notin V_{\lambda+3}^W$**! **Fix:** Replace $\xi \le \lambda$ with $\xi < \lambda$ ($F_0 \in V_{\lambda+1}^W \subseteq V_{\lambda+3}^W$, rank $\lambda$), then $V_\lambda^W = \bigcup \mathrm{ran}(F_0)$ is $\Pi_1$-definable from $F_0$.
3. **SLOPPY JUSTIFICATION & WRONG CITATION — `CanonicalModel` $N$ Walls 1 & 2 (`report.md` L203–204):**
   - Wall 1 argues $\mathcal{P}(\omega_1)^V$ well-orderable + $\omega_1$ measurable in $N$ $\implies \mathcal{P}(\omega_1)^N \subsetneq \mathcal{P}(\omega_1)^V$ (sloppy: a well-ordering of $\mathcal{P}(\omega_1)^V$ lives in $\mathcal{P}(\mathcal{P}(\omega_1))^V$, not $\mathcal{P}(\omega_1)^V$; the clean witness is a Solovay splitting of $\omega_1$ into two $V$-stationary sets, or a non-determined subset of $\mathbb{R}$ in $V_{\omega+2}^V \setminus V_{\omega+2}^N$).
   - Wall 2 cites `CanonicalModel.txt` `Thm. 2.5/2.7` for $N \models \mathrm{AD}$; the actual theorem is **`Cor. 2.11`** (L192).
4. **WRONG CITATION IN LEDGER TABLE (`report.md` L26):** Attributes *"Schlutzenberg's $M_1$ Collection (Lem. 3.3–3.4)"* to `2002.01215`, where Lemmas 3.3–3.4 (L327, L364) actually concern well-foundedness and stabilization of the iterates $M_\alpha, M_\omega$ (not $M_1 = L(V_{\lambda+1})[j \restriction V_{\lambda+2}]$).
5. **MINOR INTERNAL INCONSISTENCY (`report.md` L27 vs. L128):** L27 lists Theorem 1B-1 as independent of `EvenOrdinals`, whereas L128 cites `EvenOrdinals` Lem. 6.5/6.7 (and L126's product example $\prod_{\alpha<\lambda} \mathrm{Nm}(\lambda^{+\alpha+1})$ implicitly uses $\lambda^{+\alpha+1} < \theta_{\lambda+2}^{W_0}$). Easily resolved since both Łoś for $L(V_{\lambda+1})$ and $\lambda^{+\lambda} < \theta_{\lambda+2}^{L(V_{\lambda+1})}$ are self-contained / in published Woodin (2011).
6. **LEAN FIDELITY:** All 18 theorems compile with `-DwarningAsError=true`, pass `leanchecker --fresh` independently, and use **zero `Classical.choice`, zero `sorry`, zero custom axioms** (17 zero-axiom, 1 with `[propext, Quot.sound]`). By fidelity: **7/18 genuine substantial proofs**, **8/18 faithful abstract cores**, **3/18 thin wrappers** (`lifting_excludes_internalization_via_suzuki`, `odd_rank_definability_blocks_V_lam_plus_3_preservation`, `union_filter_no_cc_atom`), **0/18 unfaithful/broken**.

---

## Master Verdict Scorecard

| Result | Mathematical Verdict | Primary Sources Checked | Lean Core & Fidelity Class |
|---|---|---|---|
| **Thm. 1A-1** (No singularization without collapse) | `SOLID` (minor $\alpha = 0$ / cardinal-pairing polish) | Pure `ZF` | `no_singularization_without_collapse` — **(a) Substantial** |
| **Lem. 1A-0 & Cor.** (Singular-completeness boost + measurable $\lambda^+$ kill) | `SOLID` (minor undefined $\delta_0$ slip) | `2106.05916.txt`, L809–820 | `singular_complete_is_succ_complete`, `measurable_succ_blocks_powerset_inj` — **(a) Substantial** |
| **Thm. 1A-2** (Branch-counting $\kappa_0^\omega$ tree wall) | `SOLID` (**STRONGER than claimed:** `EvenOrdinals` Prop. 3.15 unnecessary!) | `EvenOrdinals.txt`, L534–538 | `branch_counting_tree_obstruction` — **(a) Substantial** |
| **Thm. 1A-3** (First-disagreement pushforward dichotomy) | `SOLID` (minor undefined $\delta_0$ slip) | `2106.05916.txt`, L620–635, L809–820 | `first_disagreement_pushforward_dichotomy` — **(a) Substantial (standout)** |
| **Cand. 1–2 Scenario B Lift** (External Namba & Prikry lift over $W_0 = L(V_{\lambda+1})$) | `SOLID` (specify cardinality-$\nu$-splitting $\mathrm{Nm}(\nu)$; $j_n$ fixes $U$, not necessarily rep $S$) | Pure `ZF` forcing + $I_0(\lambda)$ | `namba_tree_isomorphism_lift` — **(b) Faithful abstract core** |
| **Thm. 1B-1** (Lifting-vs-Internalization Exclusion Principle) | `SOLID` (minor L27 vs. L128 `EvenOrdinals` citation inconsistency) | `EvenOrdinals.txt` | `lifting_excludes_internalization_via_suzuki` — **(c) Thin wrapper (4-line MP)** |
| **Thm. 1B-3** (Total $\omega_1$-closed kill under `AC_{<κ_0}`) | `SOLID` | [`audit_7_3.md`](../../01_berkeley_and_rank_barriers/audits/downward_cliff_audit_01.md#L141-L143) (Thm. M2-6) | `ac_below_crit_forces_cof_at_least_crit` — **(a) Substantial** |
| **Thm. 1C-1** (Iterated-adjunction & $\mathrm{HOD}_{V_{\lambda+1}, P}$ barrier) | `SOLID (CONDITIONAL ON UNREFEREED EvenOrdinals Thm. 3.31)` | `EvenOrdinals.txt` | `hod_surjection_builds_theta_sequence` — **(a) Substantial** |
| **Thm. 1C-2** ($L(V_{\lambda+2}^W) \not\models \Sigma_1\text{-}V_{\lambda+3}$, killing $L(E_0(\lambda))$) | `SOLID WITH MINOR REPAIR` (1-char rank fix in Step 1: $\xi < \lambda$ not $\xi \le \lambda$) | Pure `ZF` (zero preprints!); `Dimonte_RIMS_2018.txt` | `mostowski_collapse_represents_all_V_lam_plus_2` — **(b) Faithful abstract core (Step 2 only)** |
| **Thm. 1C-3 & Cor. 1C-2b** (Odd-rank Periodicity crash over $L(E_0(\lambda))$) | `SOLID` | `EvenOrdinals.txt` (published JEMS) | `odd_rank_definability_blocks_V_lam_plus_3_preservation` — **(c) Thin wrapper (3-line MP)** |
| **`CanonicalModel` $N$ Walls 1–4** | `SOLID CONCLUSION` (sloppy proof in Wall 1; wrong citation `Thm. 2.5/2.7` $\to$ `Cor. 2.11` in Wall 2) | `CanonicalModel.txt`, L837–868 | — |
| **Thm. 2A-1** ($F_{<\omega}(\kappa)$ has no cc atom) | `SOLID (CONDITIONAL ON UNREFEREED AtomicitySplittingReinhardt)` (minor $j(\lambda) = \lambda, j(\kappa) = \kappa$ polish) | `AtomicitySplittingReinhardt.txt`, L168–179, L293–313 | `union_filter_no_cc_atom` — **(c) Thin wrapper (10-line monotonicity)** |
| **Thm. 2A-2** ($F_\omega^{\mathrm{Th}}(\kappa)$ is atomic) | `SOLID (CONDITIONAL ON UNREFEREED AtomicitySplittingReinhardt)` | `AtomicitySplittingReinhardt.txt`, L316–332 | *(no Lean core)* |
| **Cor. 2A-3** (Gap witness & parity preservation) | `SOLID` | `AtomicitySplittingReinhardt.txt` | `omega_atom_gap_witness`, `embedding_preserves_ordinal_parity` — **(b) Faithful abstract cores** |
| **Thm. 2B-1** (Matthews Problem 23 & `ZF + WA_0 + Σ_0(j)-Sep` threshold) | `SOLID` (minor polish: `WA_0 + Σ_0(j)-Sep` $\subsetneq$ `WA`; `crit(j)` must be assumed in bare `WA_0`; spell out $\mathrm{Sat}$-elementarity & $\gamma_0$) | `2106.05916.txt`, L529–530; `cheese_problems.txt` | `wa0_crit_is_regular`, `wa0_least_regular_bound_equals_kappa_omega` — **(b) Faithful abstract cores** |
| **Thm. 2C-1** (Relativized Gaifman–Suzuki) | `SOLID` | Pure `ZF(A)` | `gaifman_suzuki_fixed_class_obstruction` — **(b) Faithful abstract core** |
| **Thm. 2C-2** (Vopěnka–Solovay Non-Recoverability) | **Main Thm `SOLID`!** **Cor. 2 Bullet 2 `BUG` for $p \notin \mathrm{OD}_{j\restriction\mathrm{Ord}}$** | `2002.01215.txt`, L925–956; `cheese_problems.txt` | `vopenka_solovay_non_recoverability` — **(b) Faithful abstract core (Step 8 only)** |

---

## 1. Detailed Line-by-Line Audit of Attack 1

### 1.1 Goldberg Problem 9(d): Theorems 1A-1, 1A-0, 1A-2, 1A-3 (`report.md` L50–104)

#### Theorem 1A-1 (`no_singularization_without_collapse`, L52–60) — **`SOLID`**
- **Core check:** If $M \subseteq V$ provides a single fixed sequence $\vec e = \langle e_\alpha : \alpha < (\lambda^+)^M \rangle \in M \subseteq V$ of surjections $e_\alpha : \lambda \twoheadrightarrow \alpha$, and $(\lambda^+)^M = (\lambda^+)^V = \nu$ is singularized by $f : \gamma \to \nu$ in $V$ ($\gamma < \nu$), then $F(\xi, \eta) := e_{f(e_\gamma(\xi))}(\eta)$ is definable in $V$ from $(\vec e, f, \gamma)$ with **zero choice in $V$** (no choice is needed to select $e_{f(\delta)}$, because $\vec e$ is already a single set in $M \subseteq V$!). Composing with a bijection $\lambda \xrightarrow{\sim} \lambda \times \lambda$ yields $H : \lambda \twoheadrightarrow \nu$ in $V$, and $\beta \mapsto \min H^{-1}[\{\beta\}]$ injects $\nu \hookrightarrow \lambda$ using only well-orderedness of $\lambda$, contradicting $\nu = (\lambda^+)^V$.
- **Consequences (L59–60) verified:** Any outer model $V \supseteq M$ singularizing $(\lambda^+)^M$ constructs $\iota : (\lambda^+)^M \hookrightarrow \lambda$ in $V$, forcing $|(\lambda^+)^M|^V = |\lambda|^V$ (Cantor–Bernstein, pure `ZF`) and transporting $<_{(\lambda^+)^M}$ onto $\mathrm{ran}(\iota) \subseteq \lambda$ to add a well-ordering of $\lambda$ of order type $(\lambda^+)^M$, hence a new subset of $\lambda$ ($V_{\lambda+1}^V \supsetneq V_{\lambda+1}^M$).
- **Two minor expositional polishes:**
  1. For $\alpha = 0$ and $\lambda > 0$, no literal function $\lambda \to \emptyset$ exists; state $e_\alpha : \lambda \to \nu$ covering $\alpha$ (with $e_0 \equiv 0$, exactly as formalized in [`Wave8CCores.lean` L151–152](../../../../lean/standalone_cores/SingularSuccessorCores.lean#L151-L152)) or index over $1 \le \alpha < (\lambda^+)^M$.
  2. L56 invokes *"Gödel pairing $p : \lambda \xrightarrow{\sim} \lambda \times \lambda$"* for an arbitrary infinite ordinal $\lambda$; strictly speaking, Gödel pairing itself maps $\lambda \times \lambda \xrightarrow{\sim} \lambda$ only when $\lambda$ is a $\Gamma$-closed ordinal (e.g., an infinite cardinal), though for any infinite ordinal $\lambda$, $\lambda \cong |\lambda| \cong |\lambda| \times |\lambda| \cong \lambda \times \lambda$ holds in pure `ZF`.

#### Lemma 1A-0 & Corollary (L64–69) — **`SOLID`**
- Both parts (singular completeness boost and nonprincipal $\lambda^+$-complete ultrafilter forbidding $\iota : \nu \hookrightarrow \mathcal{P}(\lambda)$) are 100% pure `ZF`, zero choice.
- Citation verified against `2106.05916.txt` L809–820 (Thm. 3.13) and L620–635 (Thm. 3.3): for every almost supercompact $\lambda \ge \delta_0$ (where $\delta_0$ is the least rank Berkeley cardinal), $\mathrm{cf}(\lambda^+) \ge \lambda$ by Cor. 2.18 (L515), so $\mathcal{F}_\omega(\lambda^+)$ is $\lambda$-complete and has an atom $U$ (necessarily uniform, hence nonprincipal).
- **Minor notation slip:** $\delta_0$ is used throughout §1.1 (L39, L69, L93, L102, L103) for the *least rank Berkeley cardinal* without ever being defined in §1.1 (and collides with $\delta_0$ = first extendible cardinal in L12).

#### Theorem 1A-2 (`branch_counting_tree_obstruction`, L73–86) — **`SOLID` (UNCONDITIONAL — STRONGER THAN CLAIMED!)**
- **Every step verified in pure `ZF` without `DC_λ` or hidden `AC`:**
  1. $(\lambda^+)^M = (\lambda^+)^V = \nu \implies \nu$ regular in $V$ (Thm. 1A-1). (Also verified: `AC_{<λ}` + $\nu$ regular $\implies \mathcal{F}_\omega(\nu)$ is $\lambda$-complete.)
  2. $\kappa_0 = \mathrm{crit}(j)$ is a $\beth$-fixed point in $V$ (a surjection $f : V_\alpha^V \twoheadrightarrow \kappa_0$ for $\alpha < \kappa_0$ lies in $V_\lambda^V$ and gives $\mathrm{ran}(j(f)) = \kappa_0 < j(\kappa_0)$, contradiction). **Key audit improvement:** Because *"$\kappa$ is a $\beth$-fixed point"* is first-order in $V_{\lambda+2}^V$, applying $j : V_{\lambda+2}^V \prec V_{\lambda+2}^V$ inductively proves EVERY $\kappa_n = j^n(\kappa_0)$ is a $\beth$-fixed point in $V$ **WITHOUT EVER USING unrefereed `EvenOrdinals` Prop. 3.15 or Laver iterates $j_n$!** Thus Theorem 1A-2 is **100% unconditional in pure `ZF` (zero unrefereed preprints)**!
  3. Since $M \models \mathrm{ZFC}$, $\theta_n := (2^{\kappa_n})^M < \kappa_{n+1} < \lambda$ and $\iota : \nu \hookrightarrow \mathcal{P}(\lambda)^M$ exists in $M \subseteq V$.
  4. **Weak $\kappa_0$-saturation of $\mathcal{F}_\omega(\nu)$ verified directly in pure `ZF`:** Because $\theta_\lambda^V = \lambda$, $\theta_{\lambda+1}^V = \lambda^+ = \nu$, and $\nu < \theta_{\lambda+2}^V$ (via $\mathrm{ot} : \mathrm{WO}_\lambda \twoheadrightarrow \nu$), we have $\mathcal{P}(\nu)^V \subseteq H_{\lambda+2}^V$ and $j^\star(\nu) = \nu$ (with only $j_0 = j$, again no Laver iterates!). Given a pairwise disjoint sequence $\langle S_\xi : \xi < \kappa_0 \rangle \in H_{\lambda+2}^V$ of $\mathcal{F}_\omega(\nu)$-positive subsets of $S_\omega^\nu$, set $U := \bigcup_{\xi < \kappa_0} S_\xi \in H_{\lambda+2}^V$ and $\langle T_\xi : \xi < j(\kappa_0) \rangle := j^\star(\vec S)$. Since $\nu$ is regular in $V$ and $\mathrm{crit}(j^\star) > \omega$, $C := \mathrm{Fix}(j^\star) \cap \nu$ is $\omega$-club in $\nu$ (zero choice). Picking $\gamma \in T_{\kappa_0} \cap C \subseteq j^\star(U) \cap C$ gives $j^\star(\gamma) = \gamma \in U$, hence $\gamma \in S_\xi$ for some $\xi < \kappa_0$, whence $\gamma \in T_\xi \cap T_{\kappa_0}$, contradiction! Therefore the $M$-well-ordered set $T_n \subseteq (2^{\kappa_n})^M$ has order type $< \kappa_0$.
  5. By $\lambda$-completeness of $\mathcal{F}_\omega(\nu)$ (and $\theta_n < \kappa_{n+1} < \lambda$), $B_n = \bigcup_{t \in T_n} A_{n, t} \in \mathcal{F}_\omega(\nu)$, and by countable completeness $D = \bigcap_{n<\omega} B_n \in \mathcal{F}_\omega(\nu)$ has $\mathrm{ot}(D) = \nu > \kappa_1$.
  6. $\Phi(\gamma)(n) := \mathrm{ot}_{T_n}(\iota(\gamma) \cap \kappa_n)$ injects $D \hookrightarrow \kappa_0^\omega \subseteq V_{\kappa_0+1}^V \subseteq V_{\kappa_0+2}^V$, giving a surjection $V_{\kappa_0+1}^V \twoheadrightarrow \kappa_1$ and contradicting that $\kappa_1$ is a $\beth$-fixed point in $V$.
- Honest caveat on L86 (bare `ZF + V_{λ+2} ≺ V_{λ+2}` without $\mathcal{F}_\omega(\nu)$ $\lambda$-complete remains open) is completely accurate.

#### Theorem 1A-3 (`first_disagreement_pushforward_dichotomy`, L90–103) — **`SOLID`**
- **Every single step verified in pure `ZF`, zero hidden `AC`, zero strong-limit hypothesis:**
  1. Injection $\iota : \nu \hookrightarrow \mathcal{P}(\lambda)^V$ comes from $M \models \mathrm{ZFC}$ via Cantor's theorem $(\lambda^+)^M \le (2^\lambda)^M$ ($\mathcal{P}(\lambda)^M \subseteq \mathcal{P}(\lambda)^V$).
  2. $b_U := \{\xi < \lambda : \{\gamma < \nu : \xi \in \iota(\gamma)\} \in U\}$ is well-defined by `ZF` Separation.
  3. For each $\alpha < \lambda$ and $\xi < \alpha$, $Y_\xi := \{\gamma < \nu : \xi \in \iota(\gamma) \leftrightarrow \xi \in b_U\} \in U$ (ultrafilter property), so by $\lambda$-completeness $X_\alpha = \bigcap_{\xi<\alpha} Y_\xi \in U$.
  4. Since $\iota$ is injective and $U$ is nonprincipal, $\{\gamma : \iota(\gamma) = b_U\}$ has size $\le 1$ and is $U$-null, so $\mathrm{dom}(d) = \{\gamma : \iota(\gamma) \neq b_U\} \in U$.
  5. $W := d_*(U)$ is a $\lambda$-complete ultrafilter on $\lambda$; for every $\alpha < \lambda$, $X_\alpha \cap \mathrm{dom}(d) \subseteq d^{-1}[\lambda \setminus \alpha]$, so $\lambda \setminus \alpha \in W$. Every singleton $\{\xi\}$ is bounded below $\lambda$, hence $W$-null; by $\lambda$-completeness of $W$, every subset of $\lambda$ of cardinality $< \lambda$ is a union of $< \lambda$ singletons, hence $W$-null — so $W$ is genuinely **uniform** (forcing $\lambda$ to be a regular measurable cardinal!).
  6. $U$ cannot be $\lambda^+$-complete by Lemma 1A-0(2). If $U = \mathcal{F}_\omega(\nu) \restriction A$ and $\nu$ is regular (by Thm. 1A-1), then $\mathrm{AC}_\lambda$ would select $\omega$-clubs $\langle C_\xi : \xi < \lambda \rangle$ with $C_\xi \cap A \subseteq Y_\xi$, giving $(\bigcap_{\xi<\lambda} C_\xi) \cap A \in U$ of size $\le 1$, contradiction; hence $\neg\mathrm{AC}_\lambda$.
- Citation to `2106.05916` Thm. 3.13 & Thm. 3.3 verified (holds for *every* almost supercompact $\lambda \ge \delta_0$, even if $\lambda^+$ is singular of cofinality $\lambda$, since $\mathrm{cf}(\lambda^+) \ge \lambda$ by Cor. 2.18).

---

### 1.2 Concrete Symmetric Lifting & Theorem 1B-1 / 1B-3 (`report.md` L107–152)

#### Candidate 1 & Candidate 2 — Scenario B External Lifting (L115–124, L136–138) — **`SOLID` (two minor clarifications)**
- **Critical sanity check on $j \restriction \nu \in W_0$:** Passed 100%! Because $j \restriction V_\lambda \in V_{\lambda+1} \subseteq W_0 = L(V_{\lambda+1})$ and $j(A) = \bigcup_{\alpha<\lambda} (j \restriction V_\lambda)(A \cap V_\alpha)$ for $A \in V_{\lambda+1}$, we have $j \restriction V_{\lambda+1} \in W_0$. Every $\alpha < \nu = (\lambda^+)^{W_0}$ is $\mathrm{ot}(w)$ for some $w \in \mathrm{WO}_\lambda \subseteq V_{\lambda+1}$, so $j(\alpha) = \beta \iff \exists w \in \mathrm{WO}_\lambda\,(\mathrm{ot}(w) = \alpha \land \mathrm{ot}((j \restriction V_{\lambda+1})(w)) = \beta)$ defines $j \restriction \nu \in W_0$ with zero choice. Hence $j[\nu] \in W_0$ with $|j[\nu]|^{W_0} = \nu$ and $j(\nu) = \nu$.
- **Critical sanity check on $\Phi(T) = j[T]$ for $\mathrm{Nm}(\nu)^{W_0}$:**
  - **Clarification required:** This works specifically for **standard cardinality-$\nu$-splitting Namba forcing** $\mathrm{Nm}(\nu)^{W_0}$ (trees $T \subseteq \nu^{<\omega}$ where every node extending $\mathrm{stem}(T)$ has $|\mathrm{succ}_T(t)| = \nu$, equivalently unbounded in $\nu$). Under this standard definition:
    1. $j[T]$ is a tree with stem $j \circ \mathrm{stem}(T)$ and $\mathrm{succ}_{j[T]}(j \circ t) = j[\mathrm{succ}_T(t)]$ of cardinality $\nu$.
    2. $(j[\nu])^{<\omega} \in \mathrm{Nm}(\nu)^{W_0}$, and $\Phi(T) = j[T]$ is a $W_0$-definable order-isomorphism onto $\mathrm{Nm}(\nu)^{W_0} \downarrow (j[\nu])^{<\omega}$ (inverse: $S \mapsto \{j^{-1} \circ u : u \in S\} \in W_0$).
    3. For every $u = \langle j(\alpha_0), \dots, j(\alpha_{m-1}) \rangle \in (j[\nu])^{<\omega}$, $u = j(\langle \alpha_0, \dots, \alpha_{m-1} \rangle)$ (since $m < \omega < \mathrm{crit}(j)$), so $u \in j(T) \iff \langle \alpha_0, \dots, \alpha_{m-1} \rangle \in T \iff u \in j[T]$, giving $j[T] = j(T) \cap (j[\nu])^{<\omega} \le j(T)$!
    4. Therefore $H := \Phi[G]^\uparrow$ is $W_0$-generic, satisfies $j[G] \subseteq H$, and $W_0[H] = W_0[G]$ (since $T \in G \iff \Phi(T) \in H$ and $\Phi \in W_0$), so Silver's lifting criterion (valid in pure `ZF` via the pure-`ZF` Forcing Theorem) yields $j^+ : W_0[G] \prec W_0[G]$.
  - *(Note: For stationary-splitting Namba forcing on arbitrary stationary subsets of $\nu$, a tree splitting into $S_{\kappa_0}^\nu$ would map to $j[S_{\kappa_0}^\nu] \subseteq j[\nu] \cap S_{\kappa_1}^\nu$, which need not remain stationary in $\nu$. Team 8-C should explicitly state that $\mathrm{Nm}(\nu)^{W_0}$ denotes standard size-$\nu$-splitting Namba forcing.)*
- **Critical sanity check on Prikry forcing $\mathbb{P}_U$ (L136–138):**
  - **Minor wording polish (L137):** Passing to a finite iterate $j_n$ fixes the **ultrafilter** $U = \mathcal{F}_\omega(\nu) \restriction S$ (because the set of equivalence classes of atoms has size $< \lambda$), not necessarily the exact representative set $S$ itself (though $j_n(S) \mathbin{\triangle} S \in \mathcal{F}_\omega(\nu)^*$). This does NOT affect the proof: $j(U) = U$ and $j[\nu] \in \mathcal{F}_\omega(\nu) \subseteq U$ still imply $j[A] = j(A) \cap j[\nu] \in U$ for every $A \in U$, and for any $(t, B) \le (\emptyset, j[\nu])$, $j(j^{-1}[B]) \supseteq B \in U \implies j^{-1}[B] \in U$, so $\Phi(s, A) = (j(s), j[A])$ is an exact $W_0$-definable order-isomorphism $\mathbb{P}_U \xrightarrow{\sim} \mathbb{P}_U \downarrow (\emptyset, j[\nu])$ with $\Phi(s, A) \le j(s, A)$, AND $i_{U_j}(S) = j(S)$ still forces $i_{U_j}(U) = \mathcal{F}_\omega(\nu) \restriction j(S) = j(U) = U$.

#### Theorem 1B-1 (`lifting_excludes_internalization_via_suzuki`, L125–130) — **`SOLID`**
- **Every single step verified ruthlessly:**
  1. If $k := j^+ \restriction V_{\lambda+2}^N \in N \subseteq W_0[G]$, then $W_0 = L(V_{\lambda+1}^{W_0})$ is definable in $W_0[G]$ from $V_{\lambda+1}^{W_0} \in W_0[G]$, so $j \restriction V_{\lambda+2}^{W_0} = k \restriction V_{\lambda+2}^{W_0} \in W_0[G]$, hence $U_j = \{A \in V_{\lambda+2}^{W_0} : j[V_\lambda] \in j(A)\} \in W_0[G]$.
  2. Inside $W_0[G]$, $\mathrm{Ult}(W_0, U_j)$ (using functions in $W_0$) satisfies Łoś's Theorem (using the canonical well-orderings of $\mathrm{OD}_{\{x, z\}}^{W_0}$ for $x, z \in V_{\lambda+1}^{W_0}$ to reduce relations $R \subseteq V_{\lambda+1}^{W_0} \times W_0$ to $S \subseteq R$ with $\mathrm{ran}(S) \preceq^* V_{\lambda+1}^{W_0}$ — 100% pure `ZF`, zero choice!), is well-founded (via the external factor embedding $k_{\mathrm{fac}}([f]_{U_j}) = j(f)(j[V_\lambda])$ into $W_0$, which forbids any non-empty $\in^*$-minimalless subset in $W_0[G]$ without needing `DC`!), and is set-like via Scott's trick.
  3. Its Mostowski collapse $M_U$ satisfies $V_{\lambda+1}^{M_U} = V_{\lambda+1}^{W_0}$ (since $k_{\mathrm{fac}}([f_a]_{U_j}) = a$ and $k_{\mathrm{fac}}(V_{\lambda+1}^{M_U}) = V_{\lambda+1}^{W_0}$), hence $M_U = L(V_{\lambda+1}^{M_U}) = W_0$, yielding a $W_0[G]$-definable $i_{U_j} : W_0 \prec W_0$ from parameters $(V_{\lambda+1}^{W_0}, U_j) \in W_0[G]$.
  4. For every $X \in V_{\lambda+2}^{W_0}$ and $a \in V_{\lambda+1}^{W_0}$, $a \in i_{U_j}(X) \iff [f_a]_{U_j} \in^* [c_X]_{U_j} \iff a \in j(X)$, so $i_{U_j} \restriction V_{\lambda+2}^{W_0} = j \restriction V_{\lambda+2}^{W_0}$, and Quine–Rosser coding of $H_{\lambda+2}^{W_0}$ into $V_{\lambda+2}^{W_0}$ gives $i_{U_j} \restriction H_{\lambda+2}^{W_0} = j \restriction H_{\lambda+2}^{W_0}$.
  5. Since $\mathbb{P} \subseteq H_{\lambda+2}^{W_0}$ is definable in $W_0$ from parameters in $H_{\lambda+2}^{W_0}$, $i_{U_j}(\mathbb{P}) = j(\mathbb{P}) = \mathbb{P}$ and $i_{U_j}[G] = j[G] \subseteq H$. Thus $i_{U_j}^+(\tau_G) := i_{U_j}(\tau)_H$ defines a nontrivial elementary embedding $W_0[G] \prec W_0[H] = W_0[G]$ over $W_0[G]$ from $(V_{\lambda+1}^{W_0}, U_j, G, H) \in W_0[G]$, contradicting Suzuki's Theorem!
- **Minor inconsistency to flag:** L27 claims Theorem 1B-1 is independent of `EvenOrdinals`, whereas L128 cites `EvenOrdinals` Lem. 6.5/6.7 (and L126's product example $\prod_{\alpha<\lambda} \mathrm{Nm}((\lambda^{+\alpha+1})^{W_0}) \subseteq H_{\lambda+2}^{W_0}$ uses $(\lambda^{+\alpha+1})^{W_0} < \theta_{\lambda+2}^{W_0}$). In fact, both are already self-contained / proved in published Woodin (*Suitable Extender Models II*, JML 2011), so removing the `EvenOrdinals` citation makes L27 literally true.

#### Candidate 1 Scenario A (L113), Candidate 2 Scenario A (L134–135), & Theorem 1B-3 (L146–149) — **`SOLID`**
- Checked: finite-support product $\prod_{n<\omega} \mathrm{Nm}((\lambda^{+n+1})^V)$ collapses each $(\lambda^{+n+1})^V$ inductively to $|\lambda|^{V[G]}$ (slight polish: say $|\lambda|^{V[G]}$ rather than $\lambda$, since Namba forcing at singular $\lambda$ need not preserve $\lambda$) and adds a Cohen real (any countable finite-support product of nontrivial forcings adds a Cohen real).
- Checked: diagonal Prikry / Magidor / finite-support Prikry products below $\lambda$ have $\le \lambda$ finite stems in $V_\lambda$ with same-stem conditions compatible, hence $\lambda$-centered $\implies (\lambda^+)^V$-cc unconditionally, killed by audited `SOLID` Blast 7-3 Thm. M2-7.
- Checked: Theorem 1B-3 (`ac_below_crit_forces_cof_at_least_crit`) cleanly closes the $\mathrm{cf}^N((\lambda^+)^N) < \kappa_0$ loophole in Blast 7-3 Thm. M2-6 under `AC_{<κ_0}`.

---

### 1.3 Goldberg Problem 8(a)–(b), Theorems 1C-1, 1C-2, 1C-3, and `CanonicalModel` $N$ (`report.md` L155–206)

#### Theorem 1C-1 (`hod_surjection_builds_theta_sequence`, L160–168) — **`SOLID (CONDITIONAL ON UNREFEREED EvenOrdinals Thm. 3.31)`**
- Verified against `EvenOrdinals.txt` L961–1018 (Thm. 3.31 is pure `ZF`; note Goldberg already remarks on L964–968 that this holds for $L(V_{\varepsilon+1})[j]$). Minimal-ordinal selection on $\Psi_P : \mathrm{Ord} \times V_{\lambda+1} \twoheadrightarrow M$ + flat unpairing $V_{\lambda+1} \cong V_{\lambda+1} \times V_{\lambda+1}$ gives $\langle f_\gamma : \gamma < \theta_{\lambda+2}^M \rangle \in M$ with zero choice. Part 2's $\mathrm{cf}^{M_\theta}(\theta) \ge \mathrm{cf}^{M_\theta}(\theta_{\lambda+2}^{M_\theta}) > \lambda$ under $\mathrm{DC}_\lambda$ ($\implies \mathrm{AC}_\lambda$) is also airtight.

#### Theorem 1C-2 (`L(V_{λ+2}^W) ⊭ Σ_1-V_{λ+3}`, L172–186) — **`SOLID WITH MINOR REPAIR (1-char rank typo in Step 1)`**
We audited every single step of this remarkable pure-`ZF` proof (which uses **zero** unrefereed preprints and kills $L(A)$ for every $A \subseteq V_{\lambda+2}$, including Woodin's $L(E_0(\lambda))$!):
- **MINOR BUG CAUGHT IN STEP 1 (L180):** Team 8-C defines $F := \{(\xi, V_\xi^W) : \xi \le \lambda\} \in V_{\lambda+3}^W$ claiming *"rank $\lambda + 2$"*. **Incorrect:** $\mathrm{rank}(V_\lambda^W) = \lambda$, so the Kuratowski pair $(\lambda, V_\lambda^W) = \{\{\lambda\}, \{\lambda, V_\lambda^W\}\}$ has rank $\lambda + 2$, making $\mathrm{rank}(F) = \lambda + 3$, whence **$F \notin V_{\lambda+3}^W$**!
  - **1-character repair:** Define $F_0 := \{(\xi, V_\xi^W) : \xi < \lambda\}$. Every $(\xi, V_\xi^W)$ for $\xi < \lambda$ has rank $\xi + 2 < \lambda$, so $F_0 \subseteq V_\lambda^W$ has rank $\lambda$, hence $F_0 \in V_{\lambda+1}^W \subseteq V_{\lambda+3}^W$. The recursive definition of $F_0$ on $\lambda$ is $\Pi_1$ over $V_{\lambda+3}^W$ (so $k(F_0) = F_0$), and then $V_\lambda^W = \bigcup \mathrm{ran}(F_0)$ is $\Pi_1$-definable from $F_0$, yielding $k(V_\lambda^W) = V_\lambda^W$, $k(V_{\lambda+1}^W) = V_{\lambda+1}^W$, and $k(V_{\lambda+2}^W) = V_{\lambda+2}^W$ cleanly!
- **Step 2 (L181) verified 100%:**
  - $\sigma = k[V_{\lambda+1}^W] \subseteq V_{\lambda+1}^W$ is extensional and well-founded (since $k \restriction V_{\lambda+1}^W$ is an $\in$-isomorphism onto $\sigma$ and $V_{\lambda+1}^W$ is transitive), with Mostowski collapse $\pi_\sigma = (k \restriction V_{\lambda+1}^W)^{-1}$.
  - Both flat pairings $\langle u, v \rangle_{\mathrm{flat}} \in V_{\lambda+1}^W$ and $\langle \tau, z \rangle_{\mathrm{flat}, 2} \in V_{\lambda+2}^W$ are injective and $\Delta_0$-definable.
  - Crucially, for any extensional $\tau \subseteq V_{\lambda+1}^W$, $\mathrm{rank}(\pi_\tau(u)) \le \mathrm{rank}(u) < \lambda + 1$ by $\in$-induction, so the flat-paired Mostowski collapse $\tilde\pi_\tau$ genuinely lies in $V_{\lambda+2}^W \in V_{\lambda+3}^W$! Thus the existential quantifier $\exists f \in V_{\lambda+2}^W\,(f = \tilde\pi_\tau \land z = f[y \cap \tau])$ is **bounded ($\Delta_0$)** over $V_{\lambda+3}^W$ in parameters $(y, V_{\lambda+1}^W, V_{\lambda+2}^W)$, forcing $k(G_y) = G_{k(y)}$ and $k(g_y)(\sigma) = \pi_\sigma[k(y) \cap \sigma] = y$ **without any parity / canonical-extension assumption** (because $\sigma = k[V_{\lambda+1}^W]$ represents elements of $V_{\lambda+2}^W$, only one rank above $V_{\lambda+1}^W$!).
- **Step 3 (L182–184) verified 100% WITHOUT `DC` OR `AC`:**
  - $W = L(V_{\lambda+2}^W)$ admits $V_{\lambda+2}$-Skolem functions $\langle s_x : x \in V_{\lambda+2}^W \rangle$ using the canonical well-order of $\mathrm{OD}_x^W$ (since $(V_{\lambda+2}^W)^{<\omega} \cong V_{\lambda+2}^W$), giving both $V_{\lambda+2}$-Collection and $V_{\lambda+2}$-Löwenheim–Skolem in pure `ZF`.
  - Łoś's Theorem holds for $\mathrm{Ult}(W, U^*)$ via $h = G_y \cap R'$ ($\mathrm{dom}(R')$ and $\mathrm{dom}(G_y \cap R')$ are $\Delta_0$-definable in $V_{\lambda+2}^W \in V_{\lambda+3}^W$).
  - Well-foundedness of $\mathrm{Ult}(W, U^*)$ holds in pure `ZF` without `DC`: "$\mathrm{Ult}(W, U^*)$ is ill-founded" is $\Sigma_1$ in $(V_{\lambda+2}^W, U^*)$, hence reflects to $V_\alpha^W \prec_{\Sigma_4} W$ and to $H \prec V_\alpha^W$ ($V_{\lambda+2}^W \cup \{U^*\} \subseteq H \preceq^* V_{\lambda+2}^W$). Collapsing $H$ to $P$ (coded by well-founded $E \in V_{\lambda+3}^W$ via surjection $p : V_{\lambda+2}^W \twoheadrightarrow P$), pulling back the ill-foundedness witness $\{[f]_{U^*} : f \in B_P\}$ along $j_{U^*}(p)$ needs zero choice (set-likeness of $\in^*$ makes the preimage $S^*$ a set in $W$!). Crucially, $\psi(y) := [g_y]_{U^*}$ is a **bijection** $(V_{\lambda+2}^W, k(E)) \xrightarrow{\sim} (\mathrm{ext}_{\mathrm{Ult}}(j_{U^*}(V_{\lambda+2}^W)), j_{U^*}(E))$ (surjectivity: any $h : V_{\lambda+2}^W \to V_{\lambda+2}^W$ satisfies $[h]_{U^*} = [g_y]_{U^*}$ for $y := k(h)(\sigma) \in V_{\lambda+2}^W$!). Thus $k(E)$ is ill-founded — a $\Sigma_1$ statement over $V_{\lambda+3}^W$ — pulling back to ill-foundedness of $E$, contradiction!
- **Step 4 (L185) verified 100%:** $V_{\lambda+2}^{M^*} = V_{\lambda+2}^W$, $j_{U^*} \restriction V_{\lambda+2}^W = k \restriction V_{\lambda+2}^W \neq \mathrm{id}$ (since nontrivial $k$ fixing $V_{\lambda+2}^W$ cannot be the identity on $V_{\lambda+2}^W$), and $M^* = L(V_{\lambda+2}^{M^*}) = W$, contradicting Suzuki in $W$.

#### Theorem 1C-3, Cor. 1C-2b, & $M^\dagger$ Discussion (L189–199) — **`SOLID`**
- Verified against `EvenOrdinals.txt` L474–524 (published Goldberg–Schlutzenberg Periodicity, Thm. 3.13): since $\lambda + 2$ is even, $\lambda + 3$ is odd, so full $k : V_{\lambda+3}^M \prec V_{\lambda+3}^M$ is definable over $V_{\lambda+3}^M$ from $k[V_{\lambda+2}^M] \in V_{\lambda+3}^M = V_{\lambda+3}^W \subseteq W$, forcing $k \in W$ and contradicting Thm. 1C-2.
- Cor. 1C-2b ($j \restriction E_0(\lambda) \notin L(E_0(\lambda))$) and the $M^\dagger = L(E_0(\lambda))[j \restriction E_0(\lambda)]$ analysis ($M^\dagger$ still satisfies $V_{\lambda+2}$-LS via $\mathrm{OD}_{p_0, x}^{M^\dagger}$, forcing $N^* = L(E_0(\lambda))[k(p_0)] \subsetneq M^\dagger$ with $p_0 \notin N^*$) are completely solid.

#### Verdict on BIMTG's `CanonicalModel` $N$ (L201–206) — **`SOLID CONCLUSION`, TWO MINOR ERRORS IN WALLS 1–2**
1. **Wall 1 (L203) — Sloppy justification:** Asserts *"In $V \models \mathrm{ZFC}$, $\mathcal{P}(\omega_1)^V$ is well-orderable, whereas $\omega_1$ is measurable in $N$ (`CanonicalModel.txt` Prop. 3.12), so $\mathcal{P}(\omega_1)^N \subsetneq \mathcal{P}(\omega_1)^V$."* A well-ordering of $\mathcal{P}(\omega_1)^V$ lies in $\mathcal{P}(\mathcal{P}(\omega_1))^V$, not in $\mathcal{P}(\omega_1)^V$. **Clean proof of $\mathcal{P}(\omega_1)^N \subsetneq \mathcal{P}(\omega_1)^V$:** By Solovay's theorem in $V \models \mathrm{ZFC}$, $\omega_1$ splits into two disjoint $V$-stationary subsets $S_0, S_1 \in \mathcal{P}(\omega_1)^V$, whereas in $N$ the club filter on $\omega_1$ is an ultrafilter (`CanonicalModel.txt` L861 Prop. 3.12), so $S_0, S_1$ cannot both lie in $\mathcal{P}(\omega_1)^N$ (alternatively, $V \models \mathrm{ZFC}$ has a non-determined set of reals in $V_{\omega+2}^V \setminus V_{\omega+2}^N$).
2. **Wall 2 (L204) — Wrong citation:** Cites `CanonicalModel.txt` **`Thm. 2.5/2.7`** for $N \models \mathrm{AD}$. In `CanonicalModel.txt`, Thm. 2.5 is forcing invariance of $\mathrm{Th}(N)$ and Thm. 2.7 is $C_\eta = \mathcal{P}(\eta) \cap N$; $N \models \mathrm{AD}_{\mathbb{R}}$ (hence $\mathrm{AD}$) is **`Cor. 2.11` (L192)**. The refutation of $\mathrm{AC}_{\omega_1}$ / $\mathrm{DC}_{\omega_1}$ / $\mathrm{DC}_\lambda$ via $\mathrm{AD} \implies \mathrm{PSP} \implies \omega_1 \not\hookrightarrow \mathbb{R}$ is 100% airtight.
3. **Walls 3–4 (L205–206):** Accurately honor all Wave 7 `audit_7_3.md` corrections (two extendibles $\delta_0 < \delta < \lambda$, ultraexacting $\lambda$, $N^\omega \subseteq N$ on $\mu_0 < \dots < \mu_\omega$).

---

## 2. Detailed Line-by-Line Audit of Attack 2

### 2.1 `AtomicitySplittingReinhardt` at $\omega$: Theorems 2A-1, 2A-2, Corollary 2A-3 (`report.md` L210–255)

- **Equivalence $F_\omega^{\mathrm{Th}}(\kappa) = \langle \bigcup_{n<\omega} F_n(\kappa) \rangle_{\omega_1}$ and $\lambda^+$-completeness under `DC_λ`:** Verified 100%! Coding $Y^* = \{(\xi, x) : x \in Y_\xi\}$, $\{\lambda\}$, and all truth slices $Z_\varphi = \{\xi < \lambda : (V_{\kappa+1}, Y^*) \models \varphi(\xi)\} \subseteq \lambda$ into a single $W^* \subseteq V_\kappa$ forces $\alpha > \lambda$ automatically for $\alpha \in R_{\mathrm{Th}, W^*}$ and reflects $(V_{\alpha+1}, Y_\xi \cap V_\alpha) \equiv (V_{\kappa+1}, Y_\xi)$ simultaneously for all $\xi < \lambda$.
- **Theorem 2A-1 (`union_filter_no_cc_atom`) — `SOLID (CONDITIONAL ON UNREFEREED AtomicitySplittingReinhardt)`:** Verified against `AtomicitySplittingReinhardt.txt` Thm. 3.6 (L119), Lem. 3.7 (L127), and Thm. 5.5 (L293–313). **Minor expositional polish:** explicitly choose $\theta > \max(\kappa, \xi^*) + 10$ with $V_\theta \prec_{\Sigma_2} V$ (so $j(\lambda) = \lambda$ and hence $\mathrm{crit}(j_m) < \lambda < \kappa$ for all iterates $j_m$), and pick $m$ large enough to fix **both** $\kappa$ and $\xi^*$ (`AtomicitySplittingReinhardt.txt` L171).
- **Theorem 2A-2 ($F_\omega^{\mathrm{Th}}(\kappa)$ is atomic) — `SOLID (CONDITIONAL ON UNREFEREED AtomicitySplittingReinhardt)`:** Every step verified:
  1. $R_{\mathrm{Th}, Y \cap V_\alpha}^\alpha = R_{\mathrm{Th}, Y} \cap \alpha$ for $\alpha \in R_{\mathrm{Th}, Y}$ (by transitivity of $\equiv$), giving $S \setminus \mathrm{Tr}_\omega(S) \in (F_\omega^{\mathrm{Th}}(\kappa))^+$ via well-foundedness of $<_{\mathrm{k}}$ on countably complete filters (Def. 4.1, L181).
  2. Key $\le_{\mathrm{e}}$-reflection lemma: for each metatheoretic $n < \omega$, "$j \restriction V_\kappa \in E_n(V_\kappa)$" is a single first-order sentence $\psi_n$ over $(V_{\kappa+1}, \in, X_j)$; hence for $\alpha \in R_{\mathrm{Th}, X_j} \cap C_j$ with $j(\alpha) > \alpha$, $(j \restriction V_\alpha)^+ : V_{\alpha+1} \prec V_{\alpha+1}$ is fully elementary and satisfies $(j \restriction V_\alpha)^+(Y) = j(Y) \cap V_\alpha$, forcing $\alpha \in R_{\mathrm{Th}, j(Y)}^{j(\alpha)} = j(R_{\mathrm{Th}, Y}^\alpha)$ and hence $F_\omega^{\mathrm{Th}}(\alpha) \subseteq U_\alpha$.
  3. Atomicity follows immediately from Thm. 3.8 (L132), Thm. 3.11 (L146), and Thm. 3.4 (L149) using $\lambda^+$-completeness of $F_\omega^{\mathrm{Th}}(\kappa)$.
- **Corollary 2A-3 (gap witness $B \setminus \mathrm{Fix}(j)$ and strict ordinal parity preservation) — `SOLID`.**

---

### 2.2 Matthews Problem (23): Theorem 2B-1 (`report.md` L241–254) — **`SOLID` (two minor polishes)**

- **Part 1 (`ZF + WA_0 + Σ_0(j)-Sep`, ZERO $j$-Replacement):** Verified completely!
  - Even without $j$-Replacement, once $\lambda = \kappa_\omega(j) \in \mathrm{Ord}$ is a set, $\Sigma_0(j)$-Separation gives $j \restriction V_\alpha = \{(x, y) \in V_\alpha \times V_{j(\alpha)} : j(x) = y\} \in V$ for every ordinal $\alpha$!
  - In particular, $k_0 := j \restriction V_\lambda \in V$ lets ordinary `ZF` recursion build $\langle \kappa_n : n < \omega \rangle \in V$, proving $j(\lambda) = \lambda$ without $j$-Replacement.
  - **Two details worth spelling out explicitly in the proof:**
    1. *Internal elementarity of $k = j \restriction V_\alpha$ (even for nonstandard $\ulcorner\varphi\urcorner \in \mathrm{Fml}^V$):* $\Sigma_0(j)$-Separation guarantees $S = \{m \in \omega^V : j(m) \neq m\} \in V$, forcing $S = \emptyset$ (so $\mathrm{crit}(j) > \omega$ fixes every element of $\omega^V$, standard or nonstandard). Applying the single $\mathcal{L}_\in$-elementarity instance for the set satisfaction predicate $\mathrm{Sat}(V_\alpha, \ulcorner\varphi\urcorner, \vec a)$ then yields $V \models \text{``}j \restriction V_\alpha : V_\alpha \prec V_\alpha\text{''}$.
    2. *Avoiding iteration to get arbitrarily high $\mathrm{crit}(k') < \lambda$:* Let $\alpha_0$ be the least $\alpha \ge \lambda$ with $\exists \gamma < \lambda\,\neg\exists k' : V_\alpha \prec V_\alpha\,(\gamma < \mathrm{crit}(k') < \lambda)$, and let $\gamma_0 < \lambda$ be the least such $\gamma$. Both $\alpha_0$ and $\gamma_0$ are $\mathcal{L}_\in$-definable from $\lambda$, hence fixed by $j$; since $j$ has no fixed points in $\kappa_0, \lambda)$, $\gamma_0 < \kappa_0 = \mathrm{crit}(j \restriction V_{\alpha_0}) < \lambda$, immediately contradicting the definition of $\gamma_0$! Thus $\lambda$ is rank Berkeley, and published [`2106.05916.txt` L529 Thm. 2.20 yields a proper class of regular cardinals.
  - **Terminology polish:** In Corazza's standard nomenclature, `WA` includes *all* $j$-Separation, so Team 8-C's sharp axiomatic threshold is strictly weaker than `WA`, namely **`ZF + WA_0 + Σ_0(j)-Sep`**.
- **Part 2 (bare `ZF + WA_0`):** **Minor caveat:** Bare `ZF + WA_0` (with zero $j$-Separation) does *not* prove that $\mathrm{crit}(j)$ exists (nonstandard cuts of $\omega^V$ can be moved without a least moved ordinal); Part 2 implicitly assumes $\kappa_0 = \mathrm{crit}(j)$ exists (which is explicit in Lean Core `wa0_crit_is_regular`). Given that $\kappa_0 = \mathrm{crit}(j)$ exists, both claims of Part 2 are 100% solid.

---

### 2.3 Schlutzenberg Problem (11): Theorems 2C-1 & 2C-2 (`report.md` L256–286)

#### Theorem 2C-1 (`gaifman_suzuki_fixed_class_obstruction`) — **`SOLID`**
- Relativized Gaifman's Theorem holds in $(V, \in, A) \models \mathrm{ZF}(A)$ whenever $j(A) = A$ (since $j$ is cofinal and $\Sigma_0(A)$-elementary on $(V, \in, A)$); minimizing $\mathrm{crit}(k_q)$ over $\mathrm{Good}(q)$ yields $k_{q^*}(q^*)$ with strictly larger critical point, contradicting minimality. 100% airtight.

#### Theorem 2C-2 (`vopenka_solovay_non_recoverability`) — **MAIN THEOREM `SOLID`! COROLLARY 2 BULLET 2 `BROKEN FOR p ∉ OD_{j↾Ord}`!**

We put a full blowtorch to Theorem 2C-2 expecting failure on arbitrary non-well-orderable set parameters $p, q \in V$ and $j(p) \neq p$. **Every single step (1–8) of the main theorem survived 100% intact:**
1. **Why arbitrary non-well-orderable $r = (p, q) \in V$ works:** Following Schlutzenberg `2002.01215.txt` L843–846, L925–956 (Remark 3.23 & Fact 3.24, Footnotes 12 & 15), $\mathrm{HOD}_A(\{r\})$ denotes sets *hereditarily ordinal definable over $(V, \in, A)$ from the single parameter $r$* (NOT requiring $\mathrm{trcl}(r) \subseteq \mathrm{HOD}_A(\{r\})$, nor even $r \in \mathrm{HOD}_A(\{r\})$!). Therefore $\mathrm{HOD}_A(\{r\}) \models \mathrm{ZFC}$ unconditionally for **every** $r \in V$ (via the canonical well-ordering of $\mathrm{OD}_A(\{r\})$), and the relativized Vopěnka algebra $\mathbb{V}_0 \in M_0 = \mathrm{HOD}_A$ (coding nonempty $\mathrm{OD}_A$ subsets of $V_{\alpha+1}$ where $r \subseteq V_\alpha$) yields $M_0$-generic $G_r^0$ with **$M_0[G_r^0] = \mathrm{HOD}_A(\{r\})$**!
2. **Equality $W = \mathrm{HOD}_A(\{r\}) = \mathrm{HOD}_{j(A)}(\{r\})$:** Since $j(A) = \bigcup_\alpha j(A \cap \alpha)$ is definable over $(V, \in, A)$ from $p$ and $A$ is definable over $(V, \in, j(A))$ from $q$, both `ZFC` inner models have the exact same sets of ordinals, hence are equal. (Uses $(V, \in, j, A) \models \mathrm{ZF}(j, A)$, explicitly assumed in Theorem 2C-2!)
3. **Why $j(p) \neq p, j(q) \neq q$ never causes trouble:** The proof NEVER claims $j(W) = W$! Reflection in $(V, \in, j, A) \models \mathrm{ZF}(j, A)$ yields full elementarity $j : (V, \in, A) \prec (V, \in, j(A))$ (using an $\omega$-interleaving limit $\beta = \sup_n \delta_n$ so that both $\beta \in C_0$ and $j(\beta) \in C_1$), restricting to **$k := j \restriction M_0 : M_0 \prec M_1$** with $\mathrm{crit}(k) = \mathrm{crit}(j) = \kappa_0$.
4. **Cardinal & stationarity alignment:** $\alpha_0 > |\mathbb{V}_0|^{M_0}, |\mathbb{V}_1|^{M_1}, \kappa_\omega(j)$ and $\mu_0 := \sup_{n<\omega} j^n(\alpha_0)$ (a set by $j$-Replacement in `ZFR`) satisfy $k(\mu_0) = \mu_0$, and both $\mathbb{V}_0, \mathbb{V}_1$ are $\mu_0$-cc (in fact $|\mathbb{V}_i|^+$-cc with $|\mathbb{V}_i|^+ \le \mu_0$), so $\nu := (\mu_0^+)^W = (\mu_0^+)^{M_0} = (\mu_0^+)^{M_1}$ satisfies $k(\nu) = \nu$, and $M_1$ is stationary-correct in $W$ at $\nu$.
5. **Club & Solovay kill:** $k \restriction \nu = j \restriction \nu$ codes via Gödel pairing on $\nu$ as a subset of $\nu$ definable over $(V, \in, A)$ from $(p, \nu)$, hence lies in $\mathrm{HOD}_A(\{p\}) \subseteq W$; $\omega$-continuity of $j$ in $V \supseteq W$ makes $k[\nu] \in W$ an $\omega$-club in $\nu$, so its closure $\overline{k[\nu]} \in W$ meets $T_{\kappa_0} \subseteq (S_\omega^\nu)^{M_1} \subseteq (S_\omega^\nu)^W$ inside $k[\nu]$, yielding $\gamma = k(\beta) \in T_\alpha \cap T_{\kappa_0}$ ($\alpha < \kappa_0$), contradiction!

#### GENUINE BUG CAUGHT IN COROLLARY 2, BULLET 2 (`report.md` L44 & offset L72)
- **Erroneous claim (offset L72, under arbitrary set parameter $p \in V$):**
  > *"The iterates form a strictly descending chain of `ZFC` inner models $\mathrm{HOD}_{j_n \restriction \mathrm{Ord}}$ such that $\mathrm{HOD}_{j_n \restriction \mathrm{Ord}}$ is never contained in any set-generic extension of $\mathrm{HOD}_{j_{n+1} \restriction \mathrm{Ord}}$."*
- **Why this fails when $p \notin \mathrm{OD}_{j \restriction \mathrm{Ord}}$:**
  1. When $p \notin \mathrm{OD}_{j \restriction \mathrm{Ord}}$, $j_1 \restriction \mathrm{Ord}$ is definable over $(V, \in, j \restriction \mathrm{Ord})$ from $p$, which gives $\mathrm{HOD}_{j_1 \restriction \mathrm{Ord}} \subseteq \mathrm{HOD}_{j \restriction \mathrm{Ord}}(\{p\})$ — **NOT** $\mathrm{HOD}_{j_1 \restriction \mathrm{Ord}} \subseteq \mathrm{HOD}_{j \restriction \mathrm{Ord}}$! Hence $\langle \mathrm{HOD}_{j_n \restriction \mathrm{Ord}} \rangle$ is **not** proved to be a descending chain at all!
  2. Likewise, assuming $\mathrm{HOD}_{j \restriction \mathrm{Ord}} \subseteq \mathrm{HOD}_{j_1 \restriction \mathrm{Ord}}[G]$ for a set-generic extension $M_1[G]$ fails to run Steps 6–8 when $p \notin \mathrm{OD}_{j \restriction \mathrm{Ord}}$, for two independent reasons: (a) $k \restriction \nu$ is only guaranteed to lie in $\mathrm{HOD}_{j \restriction \mathrm{Ord}}(\{p\})$, not in $\mathrm{HOD}_{j \restriction \mathrm{Ord}}$; (b) without $M_1 \subseteq M_0$, $M_0$ is not sandwiched between $M_1$ and $M_1[G]$, so $(\mu_0^+)^{M_0} = (\mu_0^+)^{M_1}$ is not guaranteed!
- **Exact Repair:**
  - **For arbitrary set parameter $p \in V$:** $\mathrm{HOD}_{j \restriction \mathrm{Ord}}(\{p\})$ is **never** contained in any set-generic extension $\mathrm{HOD}_{j_1 \restriction \mathrm{Ord}}[G]$ (because $M_1 \subseteq M_0(\{p\}) = M_0[G_p^0] \subseteq M_1[G]$ DOES sandwich $M_0[G_p^0]$ so all four models share cardinals $\ge \mu_0$, and puts $k \restriction \nu \in M_1[G]$!).
  - **Under $p \in \mathrm{OD}_{j \restriction \mathrm{Ord}}$ (e.g., parameter-free definability):** $\mathrm{HOD}_{j_0 \restriction \mathrm{Ord}} \supsetneq \mathrm{HOD}_{j_1 \restriction \mathrm{Ord}} \supsetneq \dots$ IS a strictly descending chain with $\mathrm{HOD}_{j_n \restriction \mathrm{Ord}}$ never contained in any set-generic extension of $\mathrm{HOD}_{j_{n+1} \restriction \mathrm{Ord}}$, AND (Bullet 3, verified solid!) $\mathrm{HOD}_{j \restriction \mathrm{Ord}} \models \text{``}\kappa_0 \text{ is measurable''}$.
- *(Note: Corollary 1 [$A \mathbin{\triangle} j(A)$ is a proper class] and Corollary 2 Bullet 1 [$j \restriction \mathrm{Ord}$ is unrecoverable from $j_1 \restriction \mathrm{Ord}$ with any set parameter $q \in V$] are 100% SOLID for arbitrary $p \in V$!)*

---

## 3. Complete Citation Cross-Check Ledger

| Citation in `report.md` | Source File Checked | Audit Status |
|---|---|---|
| `2106.05916` Prop. 2.1, Cor. 2.5, Thm. 2.20, Thm. 3.3, Thm. 3.13, Thm. 4.12, Thm. 4.14 | `2106.05916.txt` L219, L272, L529, L620, L809, L1110, L1147 | **ALL EXACT** |
| `EvenOrdinals` Thm. 3.13, Prop. 3.15, Thm. 3.31, Thm. 4.3, Lem. 6.5, Lem. 6.7 | `EvenOrdinals.txt` L515, L534, L961, L1054, L2079, L2149 | **ALL EXACT** (note L27 vs. L128 internal inconsistency on Thm. 1B-1; Thm. 1A-2 does not actually need Prop. 3.15) |
| `AtomicitySplittingReinhardt` Thm. 3.4, 3.6, Lem. 3.7, Thm. 3.8, 3.11, 5.1, 5.2, 5.5, Lem. 5.7, Thm. 5.8, $C_n = F_n$ | `AtomicitySplittingReinhardt.txt` L112–146, L260–332, L383 | **ALL EXACT** |
| `CanonicalModel` Prop. 3.12 (L203) | `CanonicalModel.txt` | **EXACT** |
| `CanonicalModel` Thm. 2.5/2.7 for $N \models \mathrm{AD}$ (L204) | `CanonicalModel.txt` | **MISMATCH** — should be **`Cor. 2.11` (L192)** |
| `2002.01215` Fact 3.24 (offset L61) | `2002.01215.txt` | **EXACT** |
| `2002.01215` "Schlutzenberg's $M_1$ Collection (Lem. 3.3–3.4)" (L26) | `2002.01215.txt` | **MISMATCH** — `2002.01215` Lem. 3.3–3.4 concern iterates $M_\alpha, M_\omega$, not $M_1$ Collection (`2006.01077`) |
| `cheese_problems.txt` Prob. 8(b), 9(d), 11, 23, 25 | `cheese_problems.txt` L37–39, L49, L61–62, L95, L99–100 | **ALL EXACT** |

---

## 4. Independent Lean 4.33.1 Verification & Fidelity Audit (`Wave8CCores.lean`)

### 4.1 Independent Build, Kernel Check & Axiom Audit
Executed in an isolated temporary directory `/tmp/audit8c_lean_XXXXXX` against `/tmp/lean433/lean-4.33.1-linux/bin/lean`:
- `lean -R "$TMPDIR" -DwarningAsError=true -o "$TMPDIR/Wave8CCores.olean" "$TMPDIR/Wave8CCores.lean"` $\to$ **`LEAN_EXIT=0`** (zero errors, zero warnings).
- `leanchecker --fresh Wave8CCores` $\to$ **`CHECKER_EXIT=0`**.
- `#print axioms` on all 18 main theorems $\to$ **`AXIOMS_EXIT=0`**:
  - **17 theorems:** `does not depend on any axioms` (pure constructive CIC!).
  - **1 theorem (`mostowski_collapse_represents_all_V_lam_plus_2`):** `[propext, Quot.sound]` only.
  - **ZERO `Classical.choice`, ZERO `sorryAx`, ZERO custom axioms.**
- *(Trivial metadata note: `report.md` L80 reports "850 lines"; the file has 853 lines.)*

### 4.2 Theorem-by-Theorem Fidelity Classification

| # | Theorem Name | Report Thm. | Axioms | Class | Audit Assessment |
|---|---|---|---|---|---|
| 1 | `no_singularization_without_collapse` | Thm. 1A-1 | none | **(a) Genuine substantial** | Complete constructive pure-`ZF` proof via `O.minOf` least preimage. |
| 2 | `singular_complete_is_succ_complete` | Lem. 1A-0(1) | none | **(a) Genuine substantial** | Complete constructive double-intersection completeness boost. |
| 3 | `measurable_succ_blocks_powerset_inj` | Lem. 1A-0(2) | none | **(a) Genuine substantial** | Complete constructive proof of $\nu \not\hookrightarrow \mathcal{P}(\lambda)$ from $\lambda^+$-complete ultrafilter. |
| 4 | `branch_counting_tree_obstruction` | Thm. 1A-2 | none | **(a) Genuine substantial** | Complete tree-level pruning ($B_n \in F$, $D = \bigcap_n B_n$) and injective branch coding $\Phi : D \hookrightarrow \kappa_0^\omega$ (abstracts $\kappa_0$-saturation of $T_n$ into `posEmbed`). |
| 5 | `first_disagreement_pushforward_dichotomy` | Thm. 1A-3 | none | **(a) Genuine substantial** | **Standout (127 lines):** constructs $W = d_*(U)$ via `O.minOf`, proves proof-irrelevance uniqueness, ultrafilter, $\lambda$-completeness, uniformity, regularity of $\lambda$, and $\neg\mathrm{SuccComplete}$. |
| 6 | `namba_tree_isomorphism_lift` | Thm. 1B-1 (Pt 1) | none | **(b) Faithful abstract core** | Constructs $H$, verifies upward closure, directedness, genericity (abstracting $\Phi \in W_0$ via `hDensePullback`), Silver's lifting criterion, and $G$-recovery ($W_0[H] = W_0[G]$). |
| 7 | `lifting_excludes_internalization_via_suzuki` | Thm. 1B-1 (Pt 2) | none | **(c) Thin wrapper** | **4-line propositional modus ponens.** All set-theoretic content (ultrapower, Łoś, well-foundedness, $H_{\lambda+2}$-agreement, Suzuki) lives in prose. |
| 8 | `ac_below_crit_forces_cof_at_least_crit` | Thm. 1B-3 | none | **(a) Genuine substantial** | Complete constructive injection $\nu \hookrightarrow \lambda$ from $\gamma < \lambda$ surjections. |
| 9 | `hod_surjection_builds_theta_sequence` | Thm. 1C-1 | none | **(a) Genuine substantial** | Faithfully formalizes the zero-choice minimal-ordinal selection + flat unpairing step building $\langle f_\alpha : \alpha < \theta \rangle$. |
| 10 | `mostowski_collapse_represents_all_V_lam_plus_2` | Thm. 1C-2 | `[propext, Quot.sound]` | **(b) Faithful abstract core** | Faithfully proves Step 2's identity $\pi_\sigma[k(y) \cap \sigma] = y$ and $j_{U^*}(X) = k(X)$; Steps 1, 3 ($\Sigma_1$-well-foundedness, Łoś), and 4 (Suzuki) live in prose. |
| 11 | `odd_rank_definability_blocks_V_lam_plus_3_preservation` | Thm. 1C-3 | none | **(c) Thin wrapper** | **3-line propositional implication chain.** |
| 12 | `union_filter_no_cc_atom` | Thm. 2A-1 | none | **(c) Thin wrapper** | **10-line monotonicity check** (`n ≤ 2*n + 1`); Ketonen-rank + Lemma 3.7 + Goldberg–Hou Thm. 5.5 live in prose. |
| 13 | `omega_atom_gap_witness` | Cor. 2A-3 | none | **(b) Faithful abstract core** | Constructively derives equality decidability from `O.lt_trichot` and proves $B \setminus \mathrm{Fix}(j)$ is simultaneously $F_\omega$-null and $F_n$-positive for all $n$. |
| 14 | `embedding_preserves_ordinal_parity` | Cor. 2A-3 | none | **(b) Faithful abstract core** | Clean algebraic proof of $\mathrm{IsEven}(\alpha) \leftrightarrow \mathrm{IsEven}(j(\alpha))$. |
| 15 | `wa0_crit_is_regular` | Thm. 2B-1 (Pt 1) | none | **(b) Faithful abstract core** | Exact 4-line regularity proof for $\mathrm{crit}(j)$ in `ZF + WA_0`. |
| 16 | `wa0_least_regular_bound_equals_kappa_omega` | Thm. 2B-1 (Pt 2) | none | **(b) Faithful abstract core** | Clean `minOf` + trichotomy proof that the least upper bound of regulars equals $\lambda$. |
| 17 | `gaifman_suzuki_fixed_class_obstruction` | Thm. 2C-1 | none | **(b) Faithful abstract core** | Faithfully formalizes Suzuki's minimal-critical-point contradiction (abstracting relativized Gaifman into `hElemMin`). |
| 18 | `vopenka_solovay_non_recoverability` | Thm. 2C-2 | none | **(b) Faithful abstract core** | Faithfully formalizes Step 8 (Solovay partition + $\omega$-club intersection contradiction); Steps 1–7 (Vopěnka forcing, $\mu_0$-cc stationary-correctness, $k \restriction \nu \in W$) live in prose. |

**Lean Summary:** **7/18** genuine substantial proofs, **8/18** faithful abstract cores, **3/18** thin wrappers, **0/18** unfaithful or question-begging proofs.

---

## 5. Minimal Patch Checklist for Team 8-C

1. **Fix Corollary 2 Bullet 2 of Theorem 2C-2 (`report.md` L44 & offset L72):** Distinguish arbitrary set parameter $p \in V$ ($\mathrm{HOD}_{j \restriction \mathrm{Ord}}(\{p\})$ is never contained in any set-generic extension of $\mathrm{HOD}_{j_1 \restriction \mathrm{Ord}}$) from $p \in \mathrm{OD}_{j \restriction \mathrm{Ord}}$ (where $\langle \mathrm{HOD}_{j_n \restriction \mathrm{Ord}} \rangle$ is indeed a strictly descending chain with non-set-generic containment).
2. **Fix 1-char rank typo in Theorem 1C-2 Step 1 (`report.md` L180):** Change $F = \{(\xi, V_\xi^W) : \xi \le \lambda\}$ to $F_0 = \{(\xi, V_\xi^W) : \xi < \lambda\} \in V_{\lambda+1}^W \subseteq V_{\lambda+3}^W$.
3. **Fix two citation mismatches & one sloppy proof:**
   - `report.md` L204: change `CanonicalModel.txt` `Thm. 2.5/2.7` $\to$ `Cor. 2.11`.
   - `report.md` L203: prove $\mathcal{P}(\omega_1)^N \subsetneq \mathcal{P}(\omega_1)^V$ via Solovay splitting of $\omega_1$ (or a non-determined set of reals in $V_{\omega+2}^V \setminus V_{\omega+2}^N$).
   - `report.md` L26: fix misattribution of *"Schlutzenberg's $M_1$ Collection (Lem. 3.3–3.4)"* to `2002.01215`.
4. **Upgrade Theorem 1A-2 to unconditional pure `ZF`:** Remove the unnecessary dependency on unrefereed `EvenOrdinals` Prop. 3.15 (use elementarity of $j : V_{\lambda+2} \prec V_{\lambda+2}$ directly for $\kappa_n$ being $\beth$-fixed points).
5. **Minor polishes:** Define $\delta_0$ (= least rank Berkeley cardinal) in §1.1; specify cardinality-$\nu$-splitting $\mathrm{Nm}(\nu)^{W_0}$ in §1.2; clarify $j_n$ fixes $U$ (not necessarily rep $S$) on L137; reconcile L27 vs. L128 on `EvenOrdinals` for Thm. 1B-1; note `ZF + WA_0 + Σ_0(j)-Sep` vs. `WA` and assume $\mathrm{crit}(j)$ exists in bare `WA_0` in Thm. 2B-1; specify $V_\theta \prec_{\Sigma_2} V$ and $j(\kappa) = \kappa$ in Thm. 2A-1; handle $\alpha = 0$ and $|\lambda|$-pairing cleanly in Thm. 1A-1.
