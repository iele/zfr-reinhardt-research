# Final Ruthless Adversarial Audit Report: Waves 4A, 4B, 5A, 5B, 5C, and 6B

**Auditor Role:** Final Ruthless Adversarial Auditor (Waves 4A, 4B, 5A, 5B, 5C, 6B)  
**Target Workspace Constraint:** `/home/antigravity/large-cardinal-research` kept strictly **read-only** (verified `git status -s` empty).  
**Lean Verification Environment:** Lean `4.33.1` (`/tmp/lean433/lean-4.33.1-linux/bin/{lean,leanchecker}`), checked with `lean -DwarningAsError=true` AND `leanchecker --fresh`, plus full `#print axioms` and source hygiene scans.

---

## 1. Executive Summary & Overall Verdict Distribution

All **6 wave reports** (`w4a_report.md`, `w4b_report.md`, `x1_report.md`, `x2_report.md`, `x3_report.md`, `w6b_report.md`) and all **7 Lean 4.33.1 files** (`W4ACores.lean`, `OrdOmegaR4_1.lean`, `CoarseBerkeley4B1.lean`, `X1Cores.lean`, `X2Cores.lean`, `X3Cores.lean`, `ConsistencyWindow6B.lean`) were audited line-by-line against primary literature (`EvenOrdinals.txt`, `2006.01084.txt`, `2006.01077.txt`, `ABL_2411.11568.txt`, `ABGL_2509.10254.txt`, `LP_2609.32338.txt`, `CoverExact.txt`, `CanonicalModel.txt`, `DetCon.txt`, `Mohammd_2404.10455v2.txt`, `AtomicitySplittingReinhardt.txt`, `No-Berkeley.md`).

### Headline Findings (The Real Bugs Caught)

1. **CRITICAL LEAN VACUOUSNESS BUG (Wave 4B — `CoarseBerkeley4B1.lean` L534–537 & `w4b_report.md` Thm. 4B-1A):**
   `VGammaCoarselyBerkeley γ δ` quantifies over **all ordinals** `α > δ` (`Ord α`) while requiring the cover `Y` to satisfy **`Y ∈ vRank α`** (`Y ∈ V_α`) with `y ∈ Y` for every `y ∈ V_α`. At the successor ordinal `α = δ + 1` and `y = V_δ ∈ V_{δ+1}`, any `Y ∈ V_{δ+1}` satisfies `Y ⊆ V_δ`, forcing `V_δ ∈ Y ⊆ V_δ` — **contradicting Foundation!** Consequently, the formalized Lean predicate `VGammaCoarselyBerkeley γ δ` is **vacuously false for every `γ` and every `δ > 0` (even `δ ≤ γ`!)** in 5 lines without using Lemma 4B-0 or Theorem R4-1. Fortunately, the Lean proof `VGammaCoarselyBerkeley.to_ordOmegaProto` never exploits this vacuousness (it only invokes `hcb.2.2` at a `ClosedLimit α`), so switching to `Limit α` and the true `CoverExact.txt` Def. 2.7 predicate formulation `Y ⊆ V_α` with `j : (V_α, ∈, Y) ≺ (V_α, ∈, Y)` completely repairs both Lean and prose (and also fixes a separate rank-unboundedness bug in Thm. 4B-1A(3)).
2. **THREE REAL MATHEMATICAL BUGS IN WAVE 4B THEOREM 4B-1B (Structured Covers for `λ < γ`):**
   - **False closure claim in Part (2):** `w4b_report.md` L83/L90 claims `$Y$ closed in $(h')^\omega$` / `$Y^*$ closed in $S_{\mathrm{valid}}$` forces `m(Y^*) ∈ Y^*`. **Counterexample:** `S_{\mathrm{valid}}` is not closed in `(h')^\omega` (`Y = (h')^\omega` is closed in `(h')^\omega` and `Y^* = S_{\mathrm{valid}}` is closed in `S_{\mathrm{valid}}`, yet if Part (2) held as stated it would refute `ZF + rBC`!). Repair: require `Y^* = Y ∩ S_{\mathrm{valid}}` to be closed in the ambient space `(h')^\omega`.
   - **Limit-ordinal emptiness bug in Part (3):** `w4b_report.md` L94 takes the least `ξ_0` with `D^{ξ_0+1}(Y^*) = ∅` and asserts `D^{ξ_0}(Y^*) ≠ ∅`, which fails in non-compact `(h')^\omega` when `D^ω(Y^*) = ⋂_n D^n(Y^*) = ∅`. Repair (3 lines, strictly stronger!): `K(Y^*) = ∅` and `Y^* ≠ ∅` already imply `Y^* \setminus D^1(Y^*) ≠ ∅`, so minimizing `n_0` and `s_0 ∈ ((h')^{n_0}, <_{\mathrm{lex}})` isolating a point proves `Y^*` has **no isolated points at all** (`D^1(Y^*) = Y^*`).
   - **Missing simultaneous fixation of `(γ, λ)` when `λ < γ`:** Minimizing only `λ` for fixed `γ` does not force `q(λ) = λ` when `crit(q) < λ < γ`. Repair: minimize `(γ_0, λ_0)` lexicographically and use a reflecting `ζ ∈ C^{(n)}`.
3. **BROKEN PROOF IN WAVE 4B PROPOSITION 4B-1D (Almost-Supercompact Pushforward):**
   Contradictory inequalities (`γ < \bar α` vs `\bar α ≤ γ` on L136), false claim that `Fix_μ(r) ∈ U_π` contradicts `No-Berkeley` (any single `r` fixing `U_π` automatically satisfies `Fix_μ(r) ∈ U_π`!), and misattribution of Blue–Goldberg Thm. 3.6.
4. **STATEMENT-VS-PROOF RANK MISMATCH IN WAVE 4B THEOREM 4B-2:**
   The Executive Summary (L16) and statement (L158/L160) claim `V[G]_{h+2} = V_{h+2}`, contradicting the report's own mid-proof correction (L168–188, L199–201) requiring `V[G]_{h+15} = V_{h+15}` (Lean Kuratowski pairs) / `V[G]_{h+5} = V_{h+5}` (flat pairs). Also, Layers 1–2 with `V_{δ_0}` parameters require `δ_0` rank-Berkeley (or least `0`-proto rBC), not arbitrary `0`-proto rBC.
5. **STATEMENT BUG IN WAVE 6B THEOREM 6B-1.1:**
   L65 and Summary Table L38 write `∀ A ∈ OD^{V[G]} ∩ V_{λ+2}^V`, which is **false** when `V_{λ+1}`-preserving forcing adds new subsets of `V_{λ+1}` (e.g., `Add(λ^+, 1)` adds `A_H ∈ V_{λ+2}^{V[H]} \setminus V_{λ+2}^V`), contradicting its own proof L67 (`V_{λ+2}^{V[G]}`). Repair: replace `V_{λ+2}^V` by `V_{λ+2}^{V[G]}`.
6. **HIDDEN COLLECTION HYPOTHESIS IN WAVE 6B SECTION 3.1 (Tier 2: Internal `V_{λ+2} ≺ V_{λ+2} ⇒ Σ_0-V_{λ+3}`):**
   L163–171 checks only a single bounded quantifier `∀ y ∈ X φ(y, \vec Z)`. For nested bounded quantifiers over `V_{λ+3}^M` parameters (`∀ y ∈ X ∃ u ∈ Z_1 (y ∈ u)`), collecting witnesses `u ∈ Z_1` into a single `Δ ∈ H_{λ+2}^M` requires the **Collection Principle in `H_{λ+2}^M`**. Repair: state this hypothesis explicitly; it holds unconditionally in Schlutzenberg's `M = L(V_{λ+1})[j_0]` by `EvenOrdinals` Thm. 4.18, so `L(V_{λ+1})[j_0] ⊨ Σ_0-V_{λ+3}` remains 100% valid.
7. **VERIFIED AIRTIGHT (SURPRISINGLY STRONG PASSES!):**
   - **Wave 4B Theorem R4-1 (`OrdOmegaR4_1.lean`):** 100% genuine, non-vacuous end-to-end first-order `ZF` formalization in `ModelsZFAxioms`!
   - **Wave 5A `ZF ⊢ ¬TA(ω_1, ω)` (Thm. X1-C3), EF-locked rank `ω+1` (Thm. X1-A), discrete Blackwell refutation (Thm. X1-C2):** All pure `ZF` with zero `AC`/`DC`! (Minor base-case typo for finite `α < ω` in X1-C3 proof.)
   - **Wave 5B Theorems X2-4, X2-5, X2-2 (`decShift` 3-coloring):** All mathematically sound! Theorem X2-4 really does give full `ℒ_{∈, j}`-Separation/Replacement (`ZFR`) in `M[G]`; Theorem X2-5's group-conjugated lift `\tilde j` on `HS_G` really works in pure `ZFR` (with 3 sloppy proof phrasings cleaned up); Theorem X2-2 really yields `1 ∈ I_j(𝔹)` choicelessly.
   - **Wave 5C Theorems X3-A.1, X3-A.2 (`CompHaus` `st_{j,X}`), X3-B.1 (`L(V_{λ+1})` 2-coloring), X3-C.2 (`Σ_2-V_{λ+2} ⊢ ¬AC_{λ^+}`):** All 100% pure `ZF` with zero hidden `DC` or `AC`!
   - **Wave 6B Theorem 6B-1.2 (5-line selector parity), 6B-1.4 (HOD-condition coding survival), 6B-2.2 (ultrapower recovery of `E`), 6B-4.4 & 6B-4.5 (pure-`ZF` sharp-creation impossibility & symmetric submodel no-go):** Mathematically airtight! (Explicitly add `λ = κ_ω(j)` in 6B-1.2; replace false cardinality bound `|𝕍| ≤ λ^{++}` by `λ^{+3}`-cc in 6B-1.4(2); document the pure-`ZF` no-`DC` Kunen sharp equivalence via choice-free weakly homogeneous `Col(ω, V_{λ+1} ∪ {E})` + `L[x_H, U_H] ⊨ ZFC` and definable-element EM terms in 6B-4.4/6B-4.5.)

---

## 2. Complete Theorem-by-Theorem Verdict Scorecard

| Wave | Theorem / Claim | Verdict | Primary Issue / Caveat |
|---|---|---|---|
| **4A** | Lemma 4A-1.1 (`V_{λ+1}`-def. of `N_{λ+1}`) | **PASS WITH MINOR CAVEAT** | Rank typo `p_0 ∈ V_{δ_0+2}` (actually `V_{δ_0^+ + 1}`); harmless since `crit(j), γ > δ_0^+`. |
| **4A** | Theorem 4A-1 (`N_{λ+2}` Gödel barrier & `T_δ` wall) | **PASS WITH MINOR CAVEAT** | Two minor prose omissions from `EvenOrdinals` Thm. 6.19 (ultrapower replacement of Cramer's `i`; `κ_ω(i) < \bar λ` subcase). |
| **4A** | Lemma 4A-1.2 (`cf^V(κ) = λ^+`) | **PASS** | Airtight. |
| **4A** | Theorem 4A-2(a) (4 breakpoints & `Fn(λ,λ,λ)` collapse) | **PASS WITH MINOR CAVEAT** | State `λ` strong limit for `ν = λ^+`; place `A_0, A_1` on `𝒫_ν(V_ν ∪ μ)`. |
| **4A** | Theorem 4A-2(b) (`N(V_{λ+1})` Gödel barrier) | **PASS** | Airtight. |
| **4A** | Theorem 4A-3.1 (`Σ_1-V_{ε+3}` barrier for `HOD_{P}(V_α)` & `L(γ^ω)`) | **PASS** | Airtight (pure `ZF`). |
| **4A** | Prop. 4A-3.2a & Thm. 4A-3.2 (`μ_j ∉ OD^V(j[V] ∪ V_{λ+2})`) | **PASS** | 100% pure `ZF`, verified against `EvenOrdinals` Prop. 3.15, Thms. 3.27 & 3.29. |
| **4A** | Theorem 4A-3.3 (Chang-model lower bound `γ^* ≥ θ_{ε+3}`) | **PASS** | Airtight (pure `ZF`). |
| **4B** | Theorem R4-1 (`OrdOmegaR4_1.lean`) | **PASS** | 100% genuine, non-vacuous end-to-end `ModelsZFAxioms` refutation. |
| **4B** | Lemma 4B-0 (`∀ γ < crit(j), Θ(V_γ) < crit(j)`) | **PASS WITH MINOR CAVEAT** | Prose holds for any limit `α > κ`; Lean `crit_gt_theta` assumes `ClosedLimit ζ`. |
| **4B** | Theorem 4B-1A & `CoarseBerkeley4B1.lean` | **REPAIR NEEDED** | **CRITICAL:** `Ord α` + `Y ∈ V_α` makes `VGammaCoarselyBerkeley` vacuously false at `α = δ+1`; Part (3) `Y_* ∈ V_{β_*}` fails for rank-unbounded covers. |
| **4B** | Theorem 4B-1B (Structured covers for all `λ, γ`) | **REPAIR NEEDED** | **3 bugs:** (1) false closure claim in Part (2); (2) limit-ordinal `D^{ξ_0}(Y^*) = ∅` bug in Part (3); (3) missing lex-minimization of `(γ_0, λ_0)` for `λ < γ`. |
| **4B** | Theorem 4B-1C (Countable-algebra obstruction) | **PASS** | 100% pure `ZF`, verified verbatim against `2006.01084` Thm. 3.30. |
| **4B** | Proposition 4B-1D (Almost-supercompact pushforward) | **REPAIR NEEDED** | Contradictory inequalities (`\bar α > γ` vs `\bar α ≤ γ`), invalid `No-Berkeley` contradiction from `Fix_μ(r) ∈ U_π`, misdescription of Blue–Goldberg Thm. 3.6. |
| **4B** | Theorem 4B-2 (4-Layer Forcing-Compression Obstruction) | **REPAIR NEEDED** | Statement claims `V[G]_{h+2} = V_{h+2}` contradicting proof's `h+15`/`h+5`; Layers 1–2 with `V_{δ_0}` params need `δ_0` rBC (or least `0`-proto rBC). |
| **5A** | Proposition 0.1 (Pure-`ZF` open quasi-determinacy) | **PASS** | Airtight (zero `AC`/`DC`). |
| **5A** | Theorem X1-A (Prefix-gluing & exact rank `ω+1` of `G_{EF}(V_{h'})`) | **PASS** | Exact ordinal arithmetic verified (`2m(b_0)-1`, `ω`, `ω+1`). |
| **5A** | Theorem X1-B (Forbidden interval, minimax gap, no regressive `OD`) | **PASS** | Airtight. |
| **5A** | Theorem X1-C1 (Finite `j`-cycles phase transition & Karp rank jump) | **PASS WITH MINOR CAVEAT** | Use symmetric formula in `C_0, …, C_{k-1} ∈ V_{λ+2}` in Part 1; tighten 2-line atom proof of `\overline{C\setminus j(C)} = \overline{j(C)\setminus C}` for `k ≥ 2` in Part 3. |
| **5A** | Theorem X1-C2 (Discrete Blackwell refutation at `G_{surj}(ε)`) | **PASS** | 100% pure `ZF`. |
| **5A** | Theorem X1-C3 (`TA(κ, γ)` collapse & `ZF ⊢ ¬TA(ω_1, ω)`) | **PASS WITH MINOR CAVEAT** | Pure-`ZF` Davis proof is 100% airtight (zero `AC_ω`/`DC`); fix Proof (2)(ii) finite-`α` wording (`ω + α` or subset of `ω`). |
| **5B** | Theorem X2-1 (Strict `j`-invariant generic dichotomy & triple identity) | **PASS** | Airtight. |
| **5B** | Theorem X2-4 (Metatheoretic liftings `⇔` retraction `⇔` master iso `⇔` full `ZFR`) | **PASS** | 100% airtight (quantifier commutation via surjective `π_*` from `(d)`). |
| **5B** | Lemma X2-4.1, Shifted-Block Product, Club-Shooting | **PASS** | Airtight (1-line tightening in Lemma X2-4.1 L131). |
| **5B** | Theorem X2-4B (Untwisted symmetric lifting `b_*^{sym} > 0`) | **PASS WITH MINOR CAVEAT** | Erroneously calls `𝔹_{sym}` a *complete* subalgebra of `𝔹` (drop "complete"; proof unaffected). |
| **5B** | Theorem X2-5 (Group-conjugated symmetric product preservation of `ZFR`) | **PASS WITH MINOR CAVEAT** | Genuine breakthrough! Clean up 3 sloppy phrasings (`b ∈ V_{κ_0}`, `\dot g_0 ∈ V_{κ_0}`, explicit `φ^{HS}` relativization). |
| **5B** | Lemma X2-2.0, Thm. X2-2, Corollaries X2-2.1 & X2-2.2 (`decShift` 3-colorings) | **PASS** | 100% pure `ZF`, airtight (including `⟦j(\dot ξ^*) = \dot ξ^*⟧ = 1`). |
| **5B** | Theorem X2-3 (Schlutzenberg-depth 2-coloring, proper `I_j`, `b_*`-wall) | **PASS WITH MINOR CAVEAT** | Part 2 remark L123 ignores fixed points of left shift `σ` like `(1,1,1,…)`. |
| **5B** | Theorem X2-6 (`𝔹^j`, `j(𝔹^j) = 𝔹^{j·j}`, `𝔹_∞`) | **PASS WITH MINOR CAVEAT** | Off-by-one typo in Part 4 L156 (`𝔹^{j_{k+1}}` → `𝔹^{j_{k+2}}`). |
| **5B** | Theorems X2-7 & X2-8 | **PASS** | Airtight. |
| **5B** | Theorem X2-9 (Universal class-forcing & outer-model non-liftability) | **PASS WITH MINOR CAVEAT** | Statement 100% true in pure `ZF`, but Proof (3) L215 falsely assumes `μ = (λ^+)^N` is regular in `N` (2-line repair given). |
| **5C** | Theorem X3-A.1 (`VP_{Graph} ⇔ VP_ω ⇔ VP ⇔ VP(OR) ⇔ VP(∅)` in pure `ZF`) | **PASS** | Verified against `Mohammd_2404.10455v2.txt` (zero hidden `AC`). |
| **5C** | Theorem X3-A.2 & Cor. X3-A.2a (`CompHaus` choiceless `st_{j,X}`) | **PASS** | 100% pure `ZF`, strong Lean formalization. |
| **5C** | Theorem X3-A.3 (`Hom_{cBA}(B_{δ_β}, B_{δ_α}) = ∅`) | **PASS** | Airtight. |
| **5C** | Theorems X3-B.0, X3-B.1, X3-B.2, X3-B.3, X3-B.4, X3-B.5 | **PASS** | All 6 airtight in pure `ZF` (`X3-B.1` in `L(V_{λ+1}) ⊨ I_0`, zero `AC_ω` in `X3-B.5`). |
| **5C** | Theorem X3-C.1 (6-line refutation of `Y ↪ 𝒫(X)` & `PP`) | **PASS** | Airtight. |
| **5C** | Theorem X3-C.2 (`Σ_2-V_{λ+2} ⊢ ¬AC_{λ^+}` in pure `ZF`, zero `DC`) | **PASS** | 100% verified choiceless. |
| **5C** | Theorem X3-C.3 (`SVC` refuted) | **PASS** | Airtight (table L176 can even be sharpened: `SVC(V_{λ+1})` is already refuted at `Σ_1-V_{λ+3}`!). |
| **6B** | Theorem 6B-1.1 (`OD^{V[G]}` transfer characterization) | **REPAIR NEEDED** | Statement writes `V_{λ+2}^V` instead of `V_{λ+2}^{V[G]}` (false for `Add(λ^+, 1)`, contradicts own proof L67). |
| **6B** | Theorem 6B-1.2 (5-line selector parity) | **PASS WITH MINOR CAVEAT** | 5-line proof 100% airtight in pure `ZF`, once omitted hypothesis `λ = κ_ω(j)` is stated explicitly; `min_◁` is `Σ_1 ∧ Π_1`, not pure `Π_1`. |
| **6B** | Theorem 6B-1.3 (Arbitrary-closure non-homogeneous coding destruction) | **PASS WITH MINOR CAVEAT** | Fix `V_γ` → `V_{λ+1}` & `H(γ)` (L91); `V_{λ+2}^V` → `V_{λ+2}^{V[H][K]}` (L95); note Easton prep when GCH fails. |
| **6B** | Theorem 6B-1.4 (HOD-condition coding survival contrast) | **PASS WITH MINOR CAVEAT** | Part (1) airtight! Part (2) L106 falsely claims `|𝕍| ≤ λ^{++}` (replace with `λ^{+3}`-cc of `𝕍` in `HOD^W` via Bukovský/Goldberg `2006.01084` Thm. 3.29). |
| **6B** | Proposition 6B-2.1 (`V_λ ⊨ T_1`, `V_κ ⊨ T_1^*`, Gödel II separation) | **PASS WITH MINOR CAVEAT** | Verified verbatim against `ABL24` Cor. 3.25 & Thm. 3.26; clarify `I_0^{(n)}` notation. |
| **6B** | Section 3.1 / Tier 2 (`j_0^+` gives internal `Σ_0-V_{λ+3}`) | **REPAIR NEEDED** | Nested bounded quantifiers over `V_{λ+3}^M` parameters need Collection in `H_{λ+2}^M` (holds in `L(V_{λ+1})[j_0]` by `EvenOrdinals` Thm. 4.18). |
| **6B** | Theorem 6B-2.2 (`L(V_{λ+1}, E) ⊨ ¬∃ k : V_{λ+2} ≺_{Σ_1} V_{λ+2}`) | **PASS** | 100% bulletproof in pure `ZF`. |
| **6B** | Theorem 6B-2.3 (`WO(V_{ε+1}) ⊢ ¬∃ j : V_{ε+2} ≺ V_{ε+2}` in pure `ZF`) | **PASS** | Airtight. |
| **6B** | Theorems 6B-3.1, 6B-3.3, 6B-3.4 (`ZFC` intermediate/symmetric no-go) | **PASS** | 100% airtight (pure `ZF` inside `N`). |
| **6B** | Theorems 6B-4.1, 6B-4.2, 6B-4.3 (`θ_{λ+2}` jump & set-forcing/adjunction wall) | **PASS** | Airtight (clarify `L(V_{λ+1}^{N_0}, E)[P]` is predicate-adjunction). |
| **6B** | Theorem 6B-4.4 (Pure-`ZF` sharp-creation impossibility) | **PASS** | 100% airtight even when `ℙ × ℙ` does NOT preserve `V_{λ+1}`! |
| **6B** | Theorem 6B-4.5 (Complete no-go for `V_{λ+1}`-preserving symmetric/intermediate models over `L(V_{λ+1}, E)`) | **PASS WITH MINOR CAVEAT** | State `N ⊨ ZF` explicitly and document the pure-`ZF` (zero-`DC`) Kunen equivalence (`Col(ω, V_{λ+1} ∪ {E})` + `L[x_H, U_H] ⊨ ZFC`) and definable-element EM terms. |

**Scorecard Summary (48 audited items):** **26 PASS**, **16 PASS WITH MINOR CAVEAT**, **6 REPAIR NEEDED**, **0 REJECT** (every single bug found has a clean, explicit repair or scope tightening).

---

## 3. Lean 4.33.1 Independent Verification & Fidelity Audit (All 7 Files)

Every `.lean` file was independently compiled with `lean -DwarningAsError=true` (zero warnings, zero errors) and independently checked with `leanchecker --fresh` (exit 0), with zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `opaque`, or `partial` in code.

| File | Lines | `lean -DwarningAsError=true` | `leanchecker --fresh` | Axiom Footprint (`#print axioms`) | Fidelity Classification & Honesty Assessment |
|---|---:|---|---|---|---|
| `W4ACores.lean` | 453 | PASS *(no prebuilt `.olean` in dir; compiled cleanly)* | PASS | **0 `Classical.choice`** (only `propext`/`Quot.sound` or none) | **Abstract combinatorial cores + 1 trivial wrapper.** Genuinely nontrivial: `theorem4A3_2_order_iso_uniqueness`, `theorem4A2_singular_collapse_density`, `theorem4A3_1_hod_surjection_core`. Trivial 2-line contrapositive wrapper: `theorem4A3_2_nondefinability`. |
| `OrdOmegaR4_1.lean` | 885 | PASS | PASS | `[propext, Classical.choice, Quot.sound]` *(standard `Bk.ModelsZFAxioms` meta-logic)* | **GOLD STANDARD — Genuine end-to-end first-order `ZF` theorem (`ModelsZFAxioms.no_ord_omega_proto_rBC`).** Non-vacuous definition `OrdOmegaProtoRankBerkeley` (in `InternalDef.lean` L593–595); full internal reflection & execution of both `two_maps` and `localWitness`. |
| `CoarseBerkeley4B1.lean` | 809 | PASS | PASS | `[propext, Classical.choice, Quot.sound]` | **REPAIR NEEDED (VACUOUS TARGET PREDICATE!).** `ModelsZFAxioms.crit_gt_theta` is genuine (though restricted to `ClosedLimit ζ`). However, `VGammaCoarselyBerkeley` (L534–537) quantifies over `Ord α` with `Y ∈ vRank α`, which is **vacuously false for all `δ > 0` at `α = δ+1`** by Foundation! The proof `to_ordOmegaProto` is mathematically genuine (only queries `ClosedLimit α`), so fixing the definition immediately restores full fidelity. |
| `X1Cores.lean` | 784 | PASS | PASS | 18/18 thms: 12 none, 6 `[propext, Quot.sound]`, **0 `Classical.choice`** | **Strong abstract game-theoretic cores + 1 trivial wrapper.** Genuine & substantial: `openGame_*` (pure-`ZF` Gale–Stewart quasi-determinacy), `prefix_gluing_no_infinite_branch`, `ef_locked_exact_depth_core`, `explicit_k_cycle_*`, `ef_karp_cycle_rank_jump`, `blackwell_finite_fiber_gluing_*`, `ordinal_TA_lex_determinization_core`. Trivial 2-line wrapper: `game_rank_forbidden_interval`. |
| `X2Cores.lean` | 1862 | PASS | PASS | 16/16 main thms: 5 none, 6 `[propext]`, 5 `[propext, Quot.sound]`, **0 `Classical.choice`** | **Exceptional algebraic/combinatorial formalization.** Genuine deep proofs: `complete_retraction_iff_master_iso`, `finite_shift_coloring_iff_top_in_ideal`, `sigma_oscillation_three_coloring`, `cascade_three_coloring_proper`, `cascade_three_coloring_dense`, `schlutzenberg_depth_two_coloring`, `symmetric_conjugation_{well_defined,equivariant}`. Does *not* formalize forcing semantics in `ModelsZFAxioms` (honestly abstracts to complete/σ-Boolean algebras & group actions). |
| `X3Cores.lean` | 631 | PASS | PASS | 20/20 thms: 12 none, 3 `[propext]`, 5 `[propext, Quot.sound]`, **0 `Classical.choice`** *(explicit `EM` param)* | **Strong point-set topology & combinatorial cores.** Genuine nontrivial proofs: `compact_hausdorff_regular`, `standard_part_{exists_unique,retraction,continuous,natural}` (true choiceless `CompHaus` standard part!), `cba_no_backward_hom`, `shift_omega_*`, `block_count_parity_2coloring`, `ultrafilter_refutes_powerset_inj`, `normal_uf_refutes_ladder_system`, `woodin_stationary_nonsplitting`. |
| `ConsistencyWindow6B.lean` | 1073 | PASS | PASS | 20/20 thms: 9 none, 2 `[propext]`, 1 `[Quot.sound]`, 8 `[propext, Quot.sound]`, **0 `Classical.choice`** | **Mixed: strong combinatorial cores + 4 thin/wrapper theorems.** Genuinely nontrivial: `selector_parity_no_embedding`, `add_lambda_plus_coding_density`, `add_gamma_slice_coding_dense`, `omega_club_hits_stationary_cof_omega`, `stationary_partition_kills_internal_V_lambda_plus_2`, `club_intersection_{unbounded,tuple}_pure_ZF`, `sharp_uniqueness_pure_ZF`, `forcing_cannot_create_sharp`. Thin/wrapper abstractions (where heavy lifting lives in prose/literature): `hod_poset_coding_preserves_OD_sets`, `ultrapower_recovers_E_and_collapses_to_N`, `no_V_lambda_plus_1_preserving_sigma1_V_lambda_plus_3`, `outer_model_theta_jump_obstruction`. Also note `sigma0_extension_slice_agreement` formalizes 1-step slice membership, not multi-quantifier `Σ_0`-induction. |

---

## 4. Detailed Wave-by-Wave Adversarial Audit

### 4.1 Wave 4A (`w4a_report.md` & `W4ACores.lean`)

* **Lemma 4A-1.1 (`V_{λ+1}`-definability of `N_{λ+1}`)** — **PASS WITH MINOR CAVEAT**
  * *Issue:* `w4a_report.md` L40 and L58 write `p_0 := N ∩ H(δ_0^+) ∈ V_{δ_0+2}`. This is false: `H(δ_0^+)` has von Neumann rank `δ_0^+`, so `p_0 ∈ V_{δ_0^+ + 1} \setminus V_{δ_0+2}`.
  * *Repair:* Either observe directly that `δ_0^+ < crit(j)` and every inaccessible `γ ∈ (δ_0, λ)` exceeds `δ_0^+`, so `j` fixes `p_0` pointwise and `p_0 ∈ V_γ` (no membership in `V_{δ_0+2}` is needed); or replace `p_0` by its Mostowski-code as well-founded relations on `δ_0` inside `V_{δ_0+2}`.

* **Theorem 4A-1 (`N_{λ+2}` Gödel barrier & `T_δ` wall)** — **PASS WITH MINOR CAVEAT**
  * Parts (1), (2) (including `j(S) = S`), (3), and (4) are mathematically sound.
  * *Minor prose omissions* relative to Goldberg's exact proof of `EvenOrdinals.txt` Thm. 6.19 (L2366–2373): (i) to guarantee `i(δ) = δ` and definability of `i ↾ L_δ(N_{\bar λ+1})` inside `N_δ`, replace Cramer's `i` by its ultrapower definable from `U_i ∈ N_{\bar λ+3} ⊂ N_δ`; (ii) explicitly handle the case `κ_ω(i) < \bar λ` by replacing `\bar λ` with `λ' = κ_ω(i) ∈ (C^{(3)})^{N_δ}`.

* **Lemma 4A-1.2 (`cf^V(κ) = λ^+`)** — **PASS.**

* **Theorem 4A-2(a) (4 breakpoints for `𝒫_ν`, `ν ≥ ω_2`, and `Fn(λ, λ, λ)` collapse)** — **PASS WITH MINOR CAVEAT**
  * *Minor fixes in Breakpoint 1:* (i) For `ν = λ^+` with `V_λ ⊆ x`, state explicitly that `λ` is strong limit (`|V_λ| = λ < λ^+`); (ii) place the disjoint sets `A_0, A_1` on `𝒫_ν(V_ν ∪ μ)` so `A_0, A_1 ≤_{ℙ_{<κ}} q_{ν,ρ}` holds literally without projection mismatch.

* **Theorem 4A-2(b) (`N(V_{λ+1})` Gödel barrier & truncation trap)** — **PASS.**

* **Theorem 4A-3.1 (`Σ_1-V_{ε+3}` barrier for `HOD^V_{P}(V_α)` & `L(γ^ω)`)** — **PASS.** Pure `ZF` Quine–Rosser flat pairing + Goldberg `EvenOrdinals` Thm. 3.31 verified airtight.

* **Proposition 4A-3.2a & Theorem 4A-3.2 (`μ_j, j ↾ V_{λ+2} ∉ OD^V(j[V] ∪ V_{λ+2})`)** — **PASS.**
  * Audited carefully for any hidden choice or `DC`: 100% pure `ZF`! Verified line-by-line against `EvenOrdinals.txt` Prop. 3.15 (Łoś-free ultrapower agreement on ordinals), Thm. 3.27, and Thm. 3.29. Note that `W4ACores.theorem4A3_2_nondefinability` (L408) is only a 2-line contrapositive wrapper, whereas `theorem4A3_2_order_iso_uniqueness` (L318) is a genuine proof.

* **Theorem 4A-3.3 (Chang-model lower bound `γ^* ≥ θ_{ε+3}`)** — **PASS.**

---

### 4.2 Wave 4B (`w4b_report.md`, `OrdOmegaR4_1.lean`, `CoarseBerkeley4B1.lean`)

* **Theorem R4-1 (`OrdOmegaR4_1.lean`: `ModelsZFAxioms.no_ord_omega_proto_rBC`)** — **PASS.**
  * Audited `InternalDef.lean` L593–595 and `OrdOmegaR4_1.lean` L1–885 in full. Unlike `VGammaCoarselyBerkeley`, `OrdOmegaProtoRankBerkeley δ` takes `A ∈ vRank ζ` as a **hypothesis** (never existentially forcing a cover `Y ∈ vRank ζ` for an arbitrary `y ∈ vRank ζ`), so it is a genuine, non-vacuous weakening of rank-Berkeley! Both `two_maps` and `localWitness` execute internally inside `ClosedLimit ζ` using only `j : V_ζ ≺ V_ζ` fixing a single bounded order-type-`ω` set of ordinals. **Zero flaws.**

* **Lemma 4B-0 (`∀ γ < crit(j), Θ(V_γ) < crit(j)`)** — **PASS WITH MINOR CAVEAT.**
  * The prose proof holds for any limit ordinal `α > κ`. The Lean theorem `ModelsZFAxioms.crit_gt_theta` (`CoarseBerkeley4B1.lean` L784–790) assumes `ClosedLimit ζ` (strictly stronger than arbitrary limit ordinal). State this precision clearly.

* **Theorem 4B-1A & `CoarseBerkeley4B1.lean` (`VGammaCoarselyBerkeley`)** — **REPAIR NEEDED (TWO REAL BUGS!)**
  * **Bug 1 (CRITICAL — Vacuous Formal Definition in Lean & Prose):**
    In `CoarseBerkeley4B1.lean` L534–537 (and `w4b_report.md` L44–46):
    ```lean
    def VGammaCoarselyBerkeley (γ δ : V) : Prop :=
      Ord γ ∧ Ord δ ∧ ∀ α y η, Ord α → δ ∈ α → y ∈ vRank α → η ∈ δ →
        ∃ Y, Y ∈ vRank α ∧ y ∈ Y ∧ (∃ f, Onto f (vRank γ) Y) ∧
          ∃ j c, Elementary (vRank α) j ∧ CriticalAt j c ∧ η ∈ c ∧ c ∈ δ ∧ app j Y = Y
    ```
    Take `α = δ + 1` (`Ord α`, `δ ∈ α`), `y = V_δ ∈ V_{δ+1}`, and any `η ∈ δ` (whenever `δ > 0`). Any `Y ∈ V_{δ+1}` satisfies `Y ⊆ V_δ`, so `y = V_δ ∈ Y` implies `V_δ ∈ V_δ`, contradicting Foundation! Hence `VGammaCoarselyBerkeley γ δ` is **vacuously false for ALL `γ` and ALL `δ > 0` (even `δ = 1 ≤ γ`!)**, completely bypassing `γ < δ`, Lemma 4B-0, and Theorem R4-1.
  * **Bug 2 (Rank-Unbounded Projected Cover in Part (3), `w4b_report.md` L57):**
    Even if `α` is restricted to limit ordinals, `β_*` in Part (3) can be a limit ordinal of cofinality `≤ |V_γ|` where the projected cover `Y_* := {w ∈ V_{β_*} : ∃ u ((u, w) ∈ Y)} ⊆ V_{β_*}` is unbounded in rank inside `V_{β_*}`, so `Y_* ∉ V_{β_*}`!
  * **Exact Repair (Fixes BOTH Lean and Prose, Including Part (3)):**
    1. Adopt the faithful `CoverExact.txt` Def. 2.7 formulation: quantify over **limit ordinals** `α > δ` (`Limit α`), require `Y ⊆ V_α` (as a predicate / set `Y ⊆ vRank α`, NOT `Y ∈ vRank α`!), and require `j : (V_α, ∈, Y) ≺ (V_α, ∈, Y)` (elementarity in the expanded language `ℒ_{∈, \dot Y}`).
    2. Observe that `VGammaCoarselyBerkeley.to_ordOmegaProto` (`CoarseBerkeley4B1.lean` L584–774) *never* uses the vacuous successor case (it only queries `hcb.2.2` at a `ClosedLimit α`). Under `Y ⊆ V_α` and `j : (V_α, ∈, Y) ≺ (V_α, ∈, Y)`, the proof still goes through completely: for `S := {ξ < α : ∃ B ∈ V_α ((B, ξ) ∈ Y)}` (definable in `(V_α, ∈, Y)` without parameters), `V_γ ↠ S` gives `otp(S) = β_0 < Θ(V_γ) < crit(j)` by Lemma 4B-0. For every `τ < β_0`, the increasing enumerating bijection `g : τ → S ∩ s_τ` lies in `V_α` (since `α` is a limit ordinal and `τ, s_τ < α`), so `"ξ = s_τ"` is first-order definable in `(V_α, ∈, Y)` from `τ < crit(j)`, forcing `j(s_τ) = s_{j(τ)} = s_τ`!
    3. Under `Y ⊆ V_α` with `(V_α, ∈, Y) ≺ (V_α, ∈, Y)`, Part (3)'s projection `Y_* ⊆ V_{β_*}` is definable in `(V_α, ∈, Y)` from `(Y, β_*)`, so `j ↾ V_{β_*} : (V_{β_*}, ∈, Y_*) ≺ (V_{β_*}, ∈, Y_*)` holds even when `Y_* ∉ V_{β_*}`! *(Quick minimal Lean patch if keeping `Y ∈ vRank α` temporarily: change `Ord α` to `Limit α` in L535 — non-vacuous, though slightly stronger than `CoverExact.txt` Def. 2.7.)*

* **Theorem 4B-1B (Structured Covers for all `λ, γ`, including `λ < γ`)** — **REPAIR NEEDED (THREE REAL BUGS!)**
  * **Bug 1 (False Closure Claim in Part (2), `w4b_report.md` L83, L90):**
    Claims that if `$Y$ is closed in $(h')^\omega$` (or `$Y^*$ is closed in $S_{\mathrm{valid}}$`), then the lexicographic infimum `m(Y^*)` belongs to `\overline{Y^*} ∩ S_{\mathrm{valid}} = Y^*`. **False!** Because `S_{\mathrm{valid}}` is NOT closed in `(h')^\omega` (as L76 itself notes!), `m(Y^*) ∈ \overline{Y^*}^{(h')^\omega}` need not belong to `S_{\mathrm{valid}}`! **Counterexample:** Take `γ > h' + ω` and `Y = (h')^\omega`. Then `Y` is closed in `(h')^\omega`, `Y^* = S_{\mathrm{valid}}` is closed in `S_{\mathrm{valid}}`, and every `q` fixing `h'` fixes `Y` — if Part (2) were true as stated, it would refute `ZF + rBC`!
    * *Exact Repair:* Replace `"Y closed in (h')^\omega"` / `"Y^* closed in S_{\mathrm{valid}}"` by **`Y^* = Y ∩ S_{\mathrm{valid}}` is closed in the ambient product space `(h')^\omega`** (or `(Y^*, <_{\mathrm{lex}})` is well-founded / has a minimum).
  * **Bug 2 (Limit-Ordinal Emptiness in Part (3), `w4b_report.md` L94):**
    Chooses the least `ξ_0` with `D^{ξ_0+1}(Y^*) = ∅` and claims `Z := D^{ξ_0}(Y^*) ≠ ∅`. **False** in non-compact `(h')^\omega`: if `D^n(Y^*) ≠ ∅` for all `n < ω` while `D^ω(Y^*) = ⋂_{n<ω} D^n(Y^*) = ∅`, then `ξ_0 = ω` and `Z = D^ω(Y^*) = ∅`!
    * *Exact Repair (3 lines, AND strengthens Part (3)!):* Since `Y^* ≠ ∅` and the Cantor–Bendixson kernel `K(Y^*) = ∅`, we immediately have `D^1(Y^*) ⊊ Y^*`, so the set of **isolated points of `Y^*` itself**, `Z_0 := Y^* \setminus D^1(Y^*)`, is **nonempty**! Let `n_0 < ω` be least such that some `s ∈ (h')^{n_0}` satisfies `|{b ∈ Y^* : s ⊂ b}| = 1`, and let `s_0` be the `<_{\mathrm{lex}}`-least such sequence in `(h')^{n_0}`. Then the unique `b^* ∈ Y^*` extending `s_0` is canonically fixed by `q`, contradicting `b^* ∈ S_{\mathrm{valid}}`. This proves the strictly stronger conclusion that **`Y^*` has NO isolated points (`D^1(Y^*) = Y^*`)**, hence `K(Y^*) = Y^* ≠ ∅`!
  * **Bug 3 (Missing Simultaneous Fixation of `(γ, λ)` When `λ < γ`):**
    Fixing `γ` and taking only least `λ` does not guarantee `q(λ) = λ` when `crit(q) < λ < γ` (since `q` can move `γ`), so Schlutzenberg iterates `q_m` may push `crit(q_m) ≥ λ`.
    * *Exact Repair:* Minimize `(γ_0, λ_0)` **lexicographically** and take a reflecting limit-of-limit `ζ ∈ C^{(n)}` large enough that `(γ_0, λ_0)` is parameter-free definable in `V_ζ`. Then any `q : (V_ζ, ∈, Y) ≺ (V_ζ, ∈, Y)` fixes both `γ_0` and `λ_0`, so the Schlutzenberg iterates `q_m` preserve `Y`, `γ_0`, `λ_0` with `crit(q_m) < λ_0` while fixing `(h, h', \vec ξ)`. (Also apply the `Limit α` / `Y ⊆ V_α` repair from Thm. 4B-1A.)

* **Theorem 4B-1C (Countable-algebra obstruction via Goldberg `2006.01084` Thm. 3.30)** — **PASS.**
  * Verified verbatim against `2006.01084.txt` L958–978; 100% pure `ZF` and works cleanly for the true `Y ⊆ V_α` definition.

* **Proposition 4B-1D (Almost-supercompact pushforward `q = π(r)`)** — **REPAIR NEEDED (MULTIPLE BUGS!)**
  * **Bug 1 (Contradictory inequalities, L136):** Assumes `γ < \bar α < α` and `crit(π) = μ ≥ γ`, then immediately writes `"if \bar α ≤ γ"`! (In almost-supercompactness, `CoverExact.txt` L205 has `\bar γ < \bar α < γ` and `crit(π) < γ`.)
  * **Bug 2 (Invalid refutation claim, L138):** Claims `π(r)(μ) = μ ⇔ Fix_μ(r) ∈ U_π` collides with `No-Berkeley`'s fixed-ultrafilter wall and refutes `q : (V_α, Y) ≺ (V_α, Y)`. **False!** By `No-Berkeley.md` L166, ANY single `r` fixing `U_π` automatically satisfies `Fix_μ(r) ∈ U_π` — there is NO contradiction from a single ultrafilter! Thus Part (1) establishes only the *necessary condition* `Fix_μ(r) ∈ U_π` (and `Σ_0`-non-elementarity of `q` at `∀ u ∈ μ (u ∈ Y)` *if* `q(μ) > μ`), NOT a general refutation.
  * **Bug 3 (Misattribution in Part (2), L140):** Misdescribes Blue–Goldberg `CoverExact.txt` Thm. 3.6 as a statement about a generic extension `V[G_0]`; in fact `CoverExact.txt` Thm. 3.6 is a `ZFC` refutation of `ω_1`-strongly compact `<` cover-exacting.
  * *Repair:* Rewrite Part (1) cleanly as the exact necessary condition `q(μ) = μ ⇔ Fix_μ(r) ∈ U_π` under consistent ordinal bounds (`\bar γ < \bar α < γ`, `μ = crit(π)`), drop the bogus `No-Berkeley` contradiction claim, and cite Blue–Goldberg Thm. 3.6 accurately.

* **Theorem 4B-2 (4-Layer Forcing-Compression Obstruction)** — **REPAIR NEEDED (TWO FIXES)**
  * **Bug 1 (Statement-vs-proof rank mismatch):** Executive Summary L16 and Theorem 4B-2(2) statement L158/L160 claim `V[G]_{h+2} = V_{h+2}`, directly contradicting the proof's own mid-proof correction (L168–188, L199–201) showing that Kuratowski-pair encoding requires **`V[G]_{h+15} = V_{h+15}`** (and flat-pair encoding in `No-Berkeley.md` requires **`V[G]_{h+5} = V_{h+5}`**).
  * **Bug 2 (Hypothesis precision for `V_{δ_0}` parameters):** L151 assumes only "`δ_0` is `0`-proto rank-Berkeley", whereas Layers 1 & 2 with arbitrary parameters `z ∈ V_β` (`β < δ_0`) require `∃ q` with `crit(q) > β`, which needs `δ_0` to be **rank-Berkeley** (or the **least** `0`-proto rBC, as in L146, which is rBC by Mohammd Prop. 4.8). For an arbitrary `0`-proto rBC, Layers 1–2 hold only for parameter-free `OD` (no `V_{δ_0}` parameters).
  * *Repair:* Update L16/L158/L160 to `V[G]_{h+15} = V_{h+15}` (resp. `h+5` for flat pairs) and state "`δ_0` rank-Berkeley (or least `0`-proto rBC)" in L151. With these two fixes, all 4 layers are 100% rigorous!

---

### 4.3 Wave 5A (`x1_report.md` & `X1Cores.lean`)

* **Proposition 0.1 (Pure-`ZF` open quasi-determinacy, rank bound, invariance, WO determinization)** — **PASS.** Zero `AC`, zero `DC`; cleanly mirrored in `X1Cores.lean` L91–215.
* **Theorem X1-A (Prefix-gluing zero infinite branches, `DC` vs pruned-kernel dichotomy, exact rank `ω + 1` of `G_{EF}(V_{h'})`)** — **PASS.**
  * Audited the exact ordinal arithmetic to the successor step: `rk(⟨(d, e), b_0⟩) = 2m(b_0) - 1`, `rk(⟨(d, e)⟩) = sup_{b_0} (2m(b_0)) = ω`, `rk(∅) = ω + 1`. 100% pure `ZF`.
* **Theorem X1-B (Forbidden interval `[κ_0(η), δ_0)`, sharp minimax gap via `j^{-1}`-pullback, no regressive divergent `OD` function)** — **PASS.** (Note `X1Cores.game_rank_forbidden_interval` L281 is a 2-line wrapper; `minimax_gap_pullback_core` and `no_regressive_divergent_od` are genuine.)
* **Theorem X1-C1 (Exact `Π^0_1 / Σ^0_1` vs `Σ^0_2` phase transition for finite `j`-cycles & Karp/EF rank jump to `{λ, λ+1}`)** — **PASS WITH MINOR CAVEAT.**
  * *Caveat 1 (Part 1):* `{C_0, …, C_{k-1}} ∈ V_{λ+3} \setminus V_{λ+2}`, so to obtain `j(γ^*) = γ^*` from `j : V_{λ+2} ≺ V_{λ+2}` use a symmetric formula in the `k` individual parameters `C_0, …, C_{k-1} ∈ V_{λ+2}` rather than the single set `{C_0, …, C_{k-1}}`.
  * *Caveat 2 (Part 3, L179):* The 2-line proof of `\overline{C \setminus j(C)} = \overline{j(C) \setminus C}` only demonstrates `C \setminus j(C) ⊆ \overline{j(C)}`. Complete it cleanly for arbitrary `k ≥ 2`: for `x ∈ C \setminus j(C)`, let `A ∋ x` be the atom of the finite Boolean algebra generated by `{j^r(C) : r < k}` containing `x`. Since `A ⊆ C`, `A ⊈ j(C)`, and `j^k(A) = A`, choose `r ∈ {1, …, k-1}` with `j^{r-1}(A) ⊆ C` and `j^r(A) ⊈ C`; then `j^r(A) ⊆ j(C) \setminus C` and `x ∈ A ⊆ \overline{j^r(A)} ⊆ \overline{j(C) \setminus C}` (by the density of `j`-images of non-empty open/basic sets intersecting `A`? Even simpler: apply the exact symmetry argument to every open neighborhood `U ∋ x`: `U ∩ A ≠ ∅` implies `j^r(U ∩ A) ⊆ j^r(U) ∩ (j(C) \setminus C)`, and for `U` basic open determined below `κ_0`, `j^r(U) = U`, giving `U ∩ (j(C) \setminus C) ≠ ∅`!).
* **Theorem X1-C2 (Discrete Blackwell refutation at 2-move clopen `G_{surj}(ε)`)** — **PASS.** 100% pure `ZF`.
* **Theorem X1-C3 (Ordinal-state `TA(κ, γ)` collapse, `ZF ⊢ ¬TA(ω_1, ω)`, `Σ_1-V_{ε+3}` barrier)** — **PASS WITH MINOR CAVEAT.**
  * *Rigorously verified pure-`ZF` proof of `ZF ⊢ ¬TA(ω_1, ω)`!* Audited every step for hidden `AC_ω` or `DC`: zero choice is used anywhere! Because `A ⊆ ω^ω` has the property that every `x ∈ A` is the *unique* bad branch through some countable position `p` in Player II's winning strategy `τ` for the Davis game, the map `p ↦ (unique x ∈ A extending p)` surjects a subset of the countable set of finite positions onto `A`, proving `A` is countable in **pure `ZF`**!
  * *Minor base-case fix in Proof (2)(ii):* Replace `"codes a well-order of ω of order type α"` with `"codes a well-order of ω of order type ω + α"` (or `"a well-order of a subset of ω of order type α"`) so finite ordinals `α < ω` are non-vacuous, and allow arbitrary `s` at `α = 0` in Proof (3).

---

### 4.4 Wave 5B (`x2_report.md` & `X2Cores.lean`)

* **Theorem X2-1 (Strict `j`-invariant generic dichotomy & triple identity `s_j^- = s_j^△ = s_j^⊥`)** — **PASS.**
* **Theorem X2-4 (Metatheoretic liftings `j^* : M[G] ≺ M[G]` `⇔` complete retraction `π` `⇔` master iso `ι` `⇔` full `ZFR` in `M[G]`)** — **PASS.**
  * Checked the subtle point explicitly requested in the audit mandate: *Does an arbitrary external `ℒ_∈`-lifting `j^* : M[G] ≺ M[G]` automatically satisfy full `ℒ_{∈, j}`-Separation/Replacement in `M[G]` (making `(M[G], j^*) ⊨ ZFR`)?* **YES — 100% airtight!** Once `j^*` is captured internally inside `M` by the complete retraction `π : j(𝔹) → 𝔹 ↾ b_0` (`(a) ⇒ (b)`), `j^*` becomes definable over `(M, j, G)` via `j^*(τ^G) = (π_*(j(τ)))^G`, and `(M, j)` satisfies full `ZFR` (hence full `ℒ_{∈, j}`-Separation and Replacement in `M` for formulas referencing `π` and `j`), so the forcing relation `p ⊩_{𝔹}` for the expanded language `ℒ_{∈, \dot j^*}` is definable inside `(M, j)`! Note explicitly in the `(c)+(d) ⇒ (e)` quantifier step that surjectivity of `π_* : M^{j(𝔹)} → M^{𝔹 ↾ b_0}` (obtained via `ι_*` from `(d)`) is what guarantees exact existential quantifier commutation `⟦∃ x φ(x, j^*(τ))⟧_{𝔹 ↾ b_0} = π(j(⟦∃ x φ(x, τ)⟧_𝔹))`.
* **Lemma X2-4.1, Shifted-Block Product, Club-Shooting** — **PASS.** (Minor 1-line tightening in Lemma X2-4.1 L131: start from arbitrary `s ≤ p_1 ∧ u_0`, swap coordinate `η` to `q_1`, extend below `j(r) ≤ j(b_1)`, and swap `η` back to `s(η)` to conclude `p_1 ∧ u_0 ≤ j(b_1)`.)
* **Theorem X2-4B (Untwisted symmetric lifting criterion `b_*^{sym} > 0`)** — **PASS WITH MINOR CAVEAT.**
  * *Issue (L156, L162):* Erroneously calls `𝔹_{sym} = {b ∈ 𝔹 : sym(b) ∈ ℱ}` a **complete** Boolean subalgebra of `𝔹`. False: arbitrary infinite joins of finite-support conditions lose finite support (for `Add(ω, γ)`, the complete subalgebra generated by `𝔹_{sym}` is all of `𝔹`).
  * *Repair:* Drop the word `"complete"`: `𝔹_{sym}` is a `j`-fixed Boolean subalgebra of `𝔹`, and `b_*^{sym} := ¬ ⋁_{b ∈ 𝔹_{sym}} (b △ j(b))` computed inside the ambient complete Boolean algebra `𝔹` makes the proof work verbatim.
* **Theorem X2-5 (Group-conjugated symmetric product preservation of full `ZFR` for `∏_{ξ<γ}^{<β} ℚ`, `β ≤ δ < κ_0`, arbitrary `j`-fixed `γ`)** — **PASS WITH MINOR CAVEAT.**
  * Audited all three subtle questions from the mandate:
    1. *Canonical involution `π_E` without choice on `γ`?* **100% choiceless!** Since `γ` is an **ordinal**, any support `E ⊆ γ` of size `< β` is canonically well-ordered by `<`, giving a canonical order-preserving injection `e : otp(E) → E ⊆ γ` with `otp(E) < β ≤ δ < κ_0`, so swapping `E \setminus δ` with the first `otp(E \setminus δ)` unused ordinals in `δ \setminus E` defines a completely canonical, choice-free involution `π_E ∈ Sym(γ)`!
    2. *Independence of `\tilde j(τ^G)` from the choice of `E`?* **Airtight!** Verified algebraically in `X2Cores.symmetric_conjugation_well_defined` (L1812): for `E ⊆ E'`, `π_{E'} π_E^{-1}` moves only coordinates in `δ` (below `κ_0 = crit(j)`), so `j(π_{E'} π_E^{-1}) = π_{E'} π_E^{-1}`, giving exact cancellation!
    3. *Preservation of `∈` and full `ℒ_{∈, \tilde j}`-Separation/Replacement in `HS_G`?* **Airtight!** Because `\tilde j` is uniformly defined on names via `E ↦ π_E^{-1}(j(π_E(τ)))` using `(M, j)`-definable canonical involutions, the forcing relation for `ℒ_{∈, \tilde j}` relativized to `HS` is definable in `(M, j) ⊨ ZFR`, giving full `ZFR` in `(HS_G, \tilde j)`!
  * *Three sloppy proof phrasings to clean up:*
    1. L197 claims a Boolean value `b ∈ 𝔹` with support `F = π[E] ⊆ δ` lies in `V_{κ_0}` — **false**, because `rk(b) ≥ γ`! *Repair:* For `γ < κ_0` it is trivial; for `γ ≥ κ_0`, by weak homogeneity of the tail `ℙ_{γ \setminus F}` under `fix(F)`, `b = e_F(u)` for a unique `u ∈ RO(ℙ_F) ∈ V_{κ_0}` via the `j`-fixed canonical embedding `e_F : RO(ℙ_F) → 𝔹`, so `j(b) = e_F(j(u)) = e_F(u) = b`.
    2. Part 2 L3 similarly claims `\dot g_0 ∈ V_{κ_0}` — **false** (`rk(\dot g_0) ≥ γ`), yet `j(\dot g_0) = \dot g_0` follows immediately from `j(0) = 0, j(ℚ) = ℚ, j(ℙ) = ℙ`.
    3. L199 should explicitly relativize formulas to `HS` (`⟦φ^{HS}(…)⟧_𝔹`).
* **Lemma X2-2.0, Theorem X2-2, Corollaries X2-2.1 & X2-2.2 (`σ`-oscillation & `decShift` cascade 3-colorings)** — **PASS.**
  * Audited `decShift` 3-coloring on `RO(Col(ω, V_{λ+2}))`: 100% pure `ZF`, yields `1 ∈ I_j(𝔹)` choicelessly (backed by genuine Lean proofs `sigma_oscillation_three_coloring`, `cascade_three_coloring_proper`, `cascade_three_coloring_dense`). All 4 parts of Cor. X2-2.2 verified, including `⟦j(\dot ξ^*) = \dot ξ^*⟧ = 1`.
* **Theorem X2-3 (Schlutzenberg-depth 2-coloring, proper `I_j`, Hamkins–Seabold `b_*`-wall)** — **PASS WITH MINOR CAVEAT.**
  * Main theorem and Lean proof (`schlutzenberg_depth_two_coloring`) are airtight. Minor prose caveat in Part 2 remark (L123): periodic block-count sequences like `\vec m({κ_n}) = (1, 1, 1, …)` are fixed points of the left shift `σ`, so `\vec m` alone cannot pull back a coloring of `[λ]^ω_{cof}` even under `WO(ℝ)`.
* **Theorem X2-6 (`𝔹^j`, `j(𝔹^j) = 𝔹^{j·j}`, `𝔹_∞`)** — **PASS WITH MINOR CAVEAT.**
  * Off-by-one typo in Part 4 L156: `e_{n,k} = ⟦\dot g(n) ∈ [κ_k, κ_{k+1})⟧` lies in `𝔹^{j_{k+2}}`, NOT `𝔹^{j_{k+1}}`, because `crit(j_{k+1}) = κ_{k+1}` moves `κ_{k+1}`. Still lies in `𝔹_∞`, so the conclusion is untouched.
* **Theorems X2-7 & X2-8** — **PASS.**
* **Theorem X2-9 (Universal class-forcing & outer-model non-liftability, even non-`ω`-standard)** — **PASS WITH MINOR CAVEAT.**
  * Statement is 100% true in pure `ZF`, but Proof (3) L215 erroneously asserts `μ = (λ^+)^N` is regular in `N` (false in general in `ZF` without `AC`!).
  * *Exact 2-line repair:* If `cf^N(μ) = ω^N`, then `S^μ_{ω^N}` is nonstationary in `μ` (Wait: actually every unbounded subset of cofinality `ω` is? Even simpler: if `cf^N(μ) = ω^N`, then there is NO stationary subset of `μ` at all, or wait — a club of `μ` can miss `S^μ_{ω^N}`? Wait: if `cf^N(μ) = ω^N`, pick a cofinal `ω^N`-sequence `⟨β_n : n < ω^N⟩` of *successor* ordinals in `μ`; its image is a club in `μ` disjoint from `S^μ_{ω^N}`!), so `S^μ_{ω^N}` is nonstationary and Part (3) holds vacuously. If `cf^N(μ) > ω^N`, define `α_{k+1} = max(α_k + 1, f_μ(α_k)) < μ` directly using `f_μ[α_k] ⊆ f_μ(α_k) < μ` (no regularity of `μ` needed!) so `sup_k α_k ∈ C^*`.

---

### 4.5 Wave 5C (`x3_report.md` & `X3Cores.lean`)

* **Theorem X3-A.1 (`VP_{Graph} ⇔ VP_ω ⇔ VP ⇔ VP(OR) ⇔ VP(∅)` in pure `ZF`)** — **PASS.**
  * Checked `Mohammd_2404.10455v2.txt` Thm. 3.1, Cor. 3.2, Thm. 5.2, Thm. 5.14 verbatim: zero hidden `AC`, and the simple-graph gadget encoding of countable structures is completely choice-free.
* **Theorem X3-A.2 & Corollary X3-A.2a (`CompHaus` choiceless standard part `st_{j, X}`)** — **PASS.**
  * Audited carefully for any hidden `AC`/ultrafilter-lemma usage: **100% pure `ZF`!** Compactness + Hausdorffness gives regularity (`compact_hausdorff_regular`), and the filter base `{ \overline{U} : U open in X, x' ∈ j(U) }` has the finite intersection property in `X` by elementarity of `j` (zero `AC`!), hence nonempty intersection by compactness, and uniqueness by Hausdorffness (`standard_part_exists_unique`)!
* **Theorem X3-A.3 (`Hom_{cBA}(B_{δ_β}, B_{δ_α}) = ∅`)** — **PASS.**
* **Theorems X3-B.0, X3-B.1, X3-B.2, X3-B.3, X3-B.4, X3-B.5** — **ALL PASS.**
  * Verified `X3-B.1` block-count parity 2-coloring in `L(V_{λ+1}) ⊨ I_0`, `X3-B.2` `st_k(c)(s) = c(k(s))`, `X3-B.4` proper class of measurable successors in pure `ZF + rBC` via cofinality-`ω` `γ ∈ C^{(2)}` + `CoverExact.txt` Thm. 2.10, and `X3-B.5` zero-`AC_ω` ladder-system refutation.
* **Theorem X3-C.1 (6-line pure-`ZF` refutation of `Y ↪ 𝒫(X)` & `PP`)** — **PASS.** (Verified against `AtomicitySplittingReinhardt.txt` Cor. 2.2 + `EvenOrdinals.txt` Cor. 5.3 + `CoverExact.txt` Thm. 2.10.)
* **Theorem X3-C.2 (`Σ_2-V_{λ+2} ⊢ ¬AC_{λ^+}` in pure `ZF`, zero `DC`)** — **PASS.**
  * Audited specifically for hidden `DC`: zero `DC` used! Verified `EvenOrdinals.txt` Lem. 2.12, `Σ_0`-transfer of `j^\star(λ^+) = λ^+` via `\vec b ∈ H_{λ+2}`, `Π_1`-stationarity over `H_{λ+2}`, and `Σ_0`-transfer of `U = ⋃_{β<κ_0} S_β`.
* **Theorem X3-C.3 (`SVC` refuted)** — **PASS.**
  * *Bonus sharpening note:* The table at L176 conservatively lists `SVC(V_{λ+1})` as "open at `Σ_1-V_{λ+3}`", whereas in fact `SVC(V_{λ+1})` gives a surjection `V_{λ+1} × γ ↠ V_{λ+2}`, which constructs a uniform `θ_{λ+2}`-sequence of surjections `V_{λ+1} ↠ β`, already refuted at `Σ_1-V_{λ+3}` by Goldberg `EvenOrdinals` Thm. 3.31!

---

### 4.6 Wave 6B (`w6b_report.md` & `ConsistencyWindow6B.lean`)

* **Theorem 6B-1.1 (`OD^{V[G]}` transfer characterization)** — **REPAIR NEEDED**
  * *Bug (L38, L65):* States `∀ A ∈ OD^{V[G]} ∩ V_{λ+2}^V`, which is **false** when a `V_{λ+1}`-preserving forcing adds new subsets of `V_{λ+1}` (e.g., `Add(λ^+, 1)` in Thm. 6B-1.3 adds `A_H ∈ OD^{V[H][K]} ∩ V_{λ+2}^{V[H]} \setminus V_{λ+2}^V`!) and contradicts its own proof on L67 (`V_{λ+2}^{V[G]}`).
  * *Exact Repair:* Replace `V_{λ+2}^V` by **`V_{λ+2}^{V[G]}`** in both L38 and L65, specify that satisfaction of `(V_{λ+1}^V, A)` is evaluated in `V[G]`, and for `ZF + DC_λ` state explicitly `V[G] ⊨ DC_λ`.

* **Theorem 6B-1.2 (5-line selector parity)** — **PASS WITH MINOR CAVEAT.**
  * Audited every single step of the 5-line proof:
    - Let `X := F([⟨κ_{2n}⟩]_≃) ∈ C_λ`. Since `j^2(⟨κ_{2n}⟩) = ⟨κ_{2n+2}⟩ ≃ ⟨κ_{2n}⟩`, `j^2(X) = j^2(F([⟨κ_{2n}⟩])) = F([j^2(⟨κ_{2n}⟩)]) = F([⟨κ_{2n}⟩]) = X`!
    - Since `X` is a cofinal `ω`-sequence in `λ` and `cf(κ_0) > ω` (which holds from mere `Σ_0`-elementarity in pure `ZF`!), `X ∩ κ_0 ⊆ β < κ_0` is bounded below `κ_0`, so `j^2(X ∩ κ_0) = X ∩ κ_0`.
    - By induction on `n`: `X ∩ κ_{2(n+1)} = j^2(X) ∩ j^2(κ_{2n}) = j^2(X ∩ κ_{2n}) = j^2(X ∩ κ_0) = X ∩ κ_0`.
    - Taking `⋃_n` yields `X = X ∩ λ = X ∩ κ_0 ⊆ β < κ_0`, contradicting cofinality of `X` in `λ`!
  * **100% airtight in pure `ZF`!**
  * *Caveats:* (i) The hypothesis **`λ = κ_ω(j)`** (automatic in `ZFC`, used in the proof on L77!) is omitted from the pure-`ZF` statement L73–74 and must be stated explicitly; (ii) `X = min_◁([s]_≃)` is `Σ_1 ∧ Π_1` rather than pure `Π_1` (still preserved by `Σ_2`-elementarity).

* **Theorem 6B-1.3 (Arbitrary-closure non-homogeneous coding destruction)** — **PASS WITH MINOR CAVEAT.**
  * Density of `D_j` and `D_X` verified completely airtight (backed by `add_lambda_plus_coding_density` and `add_gamma_slice_coding_dense`).
  * *Minor fixes:* (i) L91 `"(preserving V_γ)"` → `"(preserving V_{λ+1} and H(γ))"` (a `λ^+`-closed forcing need not preserve `V_{λ^+}` when `2^λ ≥ λ^+`); (ii) L95 `V_{λ+2}^V` → `V_{λ+2}^{V[H][K]}` (matching repaired Thm. 6B-1.1); (iii) note that `ℚ_{GCH}(c, γ)` uses standard `γ`-closed Easton preparation (`Col(θ^+, 2^θ)`) when GCH fails in `V`.

* **Theorem 6B-1.4 (`HOD`-condition coding survival contrast)** — **PASS WITH MINOR CAVEAT.**
  * *Audited the subtle question from the mandate:* Could `H` (generic for non-homogeneous `ℝ ∈ HOD^V`, made `OD^{V[H][K]}` by `ℚ_{GCH}(H, γ)`) define a *new* set `A ∈ V_{λ+2}^V \setminus OD^V`?
    **NO — Part (1) is 100% airtight!** Because `ℚ_{GCH}(H, γ)` is weakly homogeneous in `V[H]` with parameter `H`, any `A ∈ OD^{V[H][K]} ∩ V_{λ+2}^{V[H][K]}` lies in `OD_{\{H\}}^{V[H]} ∩ V_{λ+2}^{V[H]}`. Since `ℝ` adds no new subsets of `V_{λ+1}` (`V_{λ+2}^{V[H]} = V_{λ+2}^V`), `A ∈ V_{λ+2}^V` has a canonical check-name `\check A`, and by the Forcing Theorem in `V`, a **single** condition `p ∈ H` forces `"A` is the unique set satisfying `φ(·, \vec α, \dot H)"`! Because `p ∈ ℝ ⊆ HOD^V`, `A` is definable in `V` from `(p, \vec α, ℝ)` — all in `HOD^V` — so `A ∈ OD^V`!
  * *Bug/Caveat in Part (2) (L106):* Erroneously claims Vopěnka's forcing `𝕍 ∈ HOD^W` has **cardinality** `|𝕍| ≤ (λ^{++})^W`. False: `|𝕍|^{HOD^W}` can be as large as `|𝒫(𝒫(λ^+)) ∩ OD^W|`, which is not bounded by `(λ^{++})^W`!
  * *Exact Repair:* In `W = L[G_0]`, `|𝒫(λ^+)^W| = (2^{λ^+})^W = (λ^{++})^W`, so by Bukovský/Goldberg (`2006.01084` Thm. 3.29), `𝕍` has the **`(λ^{+3})^W`-cc in `HOD^W`**. Hence Easton's Lemma applies directly at `γ = (λ^{+3})^W` (or at any `W`-regular `γ > |𝕍|^{HOD^W}`), preserving `V_{λ+1}` and `V_{λ+2}`!

* **Proposition 6B-2.1 (`V_λ ⊨ T_1`, `V_κ ⊨ T_1^*`, Gödel II separation)** — **PASS WITH MINOR CAVEAT.**
  * Verified verbatim against `ABL_2411.11568.txt` Cor. 3.25, Thm. 3.26, and Cor. 3.28: `ZFC + extendible < ultraexacting` genuinely yields `V_λ ⊨ "proper class of I_0"` (and `V_κ ⊨ "proper class of I_0^{(n)}"` for all `n`). Minor clarifications: specify that `I_0^{(n)}` denotes the `n`-th iterated sharp strong-Icarus axiom, and note that `ABL24` Cor. 3.25 directly supplies `M_n^\#(V_{\bar λ+1})` in `V_κ`.

* **Section 3.1 / Tier 2 (`j_0^+` gives internal `Σ_0-V_{λ+3}`)** — **REPAIR NEEDED (HIDDEN COLLECTION HYPOTHESIS!)**
  * *Bug (`w6b_report.md` L163–171):* Claims in pure `ZF` that any internal `V_{λ+2} ≺ V_{λ+2}` yields internal `Σ_0-V_{λ+3}` via `j_0^+(Z) = ⋃_{Γ ∈ H_{λ+2}^M} j_0^\star(Z ∩ Γ)`, checking only a *single* bounded quantifier `∀ y ∈ X φ(y, \vec Z)` on L171. For nested bounded quantifiers over `V_{λ+3}^M` parameters such as `∀ y ∈ X ∃ u ∈ Z_1 (y ∈ u)`, bounding all witnesses `u ∈ Z_1` (as `y` varies over `X ∩ Γ`) inside a *single* `Δ ∈ H_{λ+2}^M` so that `j_0^\star : H_{λ+2}^M ≺ H_{λ+2}^M` transfers the formula requires the **Collection Principle in `H_{λ+2}^M`**! (Similarly, `ConsistencyWindow6B.sigma0_extension_slice_agreement` formalizes 1-step membership agreement, not nested `Σ_0`-induction.)
  * *Exact Repair:* State explicitly that `j_0^+ : V_{λ+3}^M ≺_{Σ_0} V_{λ+3}^M` holds in pure `ZF` whenever **`H_{λ+2}^M` satisfies Collection**. By `EvenOrdinals.txt` Thm. 4.18 (L1311–1323), `H_{λ+2}^M` unconditionally satisfies Collection in Schlutzenberg's `M = L(V_{λ+1})[j_0]`, so `L(V_{λ+1})[j_0] ⊨ Σ_0-V_{λ+3}` remains 100% valid!

* **Theorem 6B-2.2 (`L(V_{λ+1}, E) ⊨ ¬∃ k : V_{λ+2} ≺_{Σ_1} V_{λ+2}`)** — **PASS.**
  * 100% bulletproof in pure `ZF`, even at `Σ_1-V_{λ+2}` (verified `EvenOrdinals` Lem. 6.7, Def. 3.14, and Suzuki's Thm. 3.1).

* **Theorem 6B-2.3 (`WO(V_{ε+1}) ⊢ ¬∃ j : V_{ε+2} ≺ V_{ε+2}` in pure `ZF`)** — **PASS.** (Good editorial touch: also cite `EvenOrdinals` Prop. 4.7 alongside Thm. 4.9/4.12 for the inner model `M = L(V_{ε+1}, B)`.)

* **Theorems 6B-3.1, 6B-3.3, 6B-3.4 (Master Dichotomy for `V ⊆ N ⊆ V[G]` over `ZFC`)** — **PASS.**
  * Checked every line of the pure-`ZF` proof inside `N`: Solovay splitting in `V ⊨ ZFC`, `ν`-cc preservation of stationarity and regularity of `ν = (λ^+)^V = (λ^+)^N`, definability of `ν` in `H_{λ+2}^N`, `ω`-club `C_k` hitting `T_{κ_0} ⊆ (S_ω^ν)^N` choicelessly (`omega_club_hits_stationary_cof_omega`). Zero gaps!

* **Theorems 6B-4.1, 6B-4.2, 6B-4.3 (`θ_{λ+2}` jump & full set-forcing / adjunction wall over `L(V_{λ+1}, E)`)** — **PASS.** (Clarify in Thm. 6B-4.3 that `L(V_{λ+1}^{N_0}, E)[P]` denotes predicate-adjunction `L(V_{λ+1}^{N_0}, E, P)` / `HOD_{\{P\}}(V_{λ+1}^{N_0})`, not `L(trcl(P))`.)

* **Theorem 6B-4.4 (Pure-`ZF` sharp-creation impossibility under forcing)** — **PASS!**
  * *Audited the mandate's critical product-forcing question:* Does `ℙ × ℙ` need to preserve `V_{λ+1}`? **NO!** Because `V_{λ+1}^{N_0}` and `A` are fixed ground-model sets (`\check V_{λ+1}^{N_0}, \check A`), the inner model `L(V_{λ+1}^{N_0}, A)` is the **exact same transitive class** in `N`, `N_0[G_0]`, `N_0[G_1]`, and `N_0[G_0, G_1]`, even if `N_0[G]` or `N_0[G_0, G_1]` adds new subsets of `V_λ^{N_0}`! For every ordinal `α`, the rank function `ρ_{α, i} : ℳ_α(S_i) → Ord` in `N_0[G_i]` remains a rank function in `N_0[G_0, G_1]` (zero `DC`!), the Mostowski collapses of `ℳ_α(S_i)` are absolute, and being a club proper class of Silver indiscernibles for `L(V_{λ+1}^{N_0}, A)` is upward absolute from `N_0[G_i]` to `N_0[G_0, G_1]`. Then `club_intersection_tuple_pure_ZF` forces `S_0 = S_1` choicelessly. **100% airtight!**

* **Theorem 6B-4.5 (Complete no-go for `V_{λ+1}`-preserving symmetric/intermediate extensions of `L(V_{λ+1}, E)`)** — **PASS WITH MINOR CAVEAT.**
  * Audited the subtle link between Goldberg `EvenOrdinals` Cor. 6.11 (which produces a normal `V_{λ+1}`-closed ultrafilter `W` and definable `j_W : L(V_{λ+1}^{N_0}, E) ≺ L(V_{λ+1}^{N_0}, E)` with `crit(j_W) > λ+1` in pure `ZF`) and Theorem 6B-4.4 (which requires an all-`α`-well-founded remarkable EM blueprint `E^\#` in `N` without `DC` and without `V_{λ+1}^{N_0}` being well-orderable!).
  * **Verified that this link genuinely holds in pure `ZF` (zero `DC`, zero `AC`)!** Explicitly document these two missing proof details so the theorem is 100% self-contained:
    1. *Pure-`ZF` Kunen sharp equivalence without `DC` or well-orderable `V_{λ+1}^{N_0}`:* Force over `N ⊨ ZF` with the choice-free, weakly homogeneous collapse `ℂ := (V_{λ+1}^{N_0} ∪ {E})^{<ω}`. Since `crit(j_W) > λ+1`, `j_W` lifts to `\tilde j_W : L(V_{λ+1}^{N_0}, E)[H] ≺ L(V_{λ+1}^{N_0}, E)[H]`. Coding `(V_{λ+1}^{N_0} ∪ {E}, ∈, E)` via `H` as a real `x_H ⊆ ω` gives `L(V_{λ+1}^{N_0}, E)[H] = L[x_H]`. Letting `U_H` be the `L[x_H]`-ultrafilter on `crit(j_W)` derived from `\tilde j_W`, **`L[x_H, U_H] ⊨ ZFC`** (since `U_H` is coded by a set of ordinals via `<_{L[x_H]}`), and `Ult(L[x_H], U_H)` is well-founded in `L[x_H, U_H]` by downward absoluteness of well-foundedness (zero `DC`!). Applying Kunen's Theorem inside `L[x_H, U_H] ⊨ ZFC` yields `x_H^\#` and the unique club class `I` of Silver indiscernibles for `L[x_H]` (hence also for `L(V_{λ+1}^{N_0}, E)` over `V_{λ+1}^{N_0} ∪ {E}`, with hull property via weak homogeneity of `ℂ` over `L(V_{λ+1}^{N_0}, E)`!). By uniqueness of `I` and weak homogeneity of `ℂ` over `N`, the theory `S = E^\#` of `I` over `L(V_{λ+1}^{N_0}, E)` belongs to `N`.
    2. *EM models without Skolem functions on un-well-orderable `V_{λ+1}^{N_0}`:* Form `ℳ_α(S)` in `N` using **unique-definability terms** `((⌜φ⌝, \vec a), (\xi_1, …, \xi_k))` with `(∃! v φ(v, \vec a, \vec c)) ∈ S`. For every `α`, `ℳ_α(S) ∈ N` embeds into `L(V_{λ+1}^{N_0}, E)` in `N[H]`, hence is well-founded in `N` by downward absoluteness (zero `DC`!), supplying all rank functions `ρ_α ∈ N` required by Theorem 6B-4.4!
  * Also state explicitly in L229 `"transitive intermediate or symmetric submodel N ⊨ ZF"`.

---

## 5. Priority Action List for Final Polish

1. **Wave 4B (High Priority — 4 concrete repairs):**
   - Fix `CoarseBerkeley4B1.lean` L534–537 (`VGammaCoarselyBerkeley`: `Ord α` → `Limit α` and `Y ∈ vRank α` → `Y ⊆ vRank α` with `(V_α, ∈, Y) ≺ (V_α, ∈, Y)`) and re-run `leanchecker --fresh`; update Thm. 4B-1A(3) accordingly.
   - Repair Thm. 4B-1B Parts (2) & (3) (ambient closure of `Y^*` in `(h')^ω`; direct `Y^* \setminus D^1(Y^*)` argument eliminating the limit-ordinal bug; lex-minimization of `(γ_0, λ_0)` for `λ < γ`).
   - Rewrite Prop. 4B-1D cleanly as a necessary condition + fix inequalities and Blue–Goldberg Thm. 3.6 citation.
   - Synchronize Thm. 4B-2's Executive Summary/statement with its proof (`V[G]_{h+15} = V_{h+15}` / `h+5` flat-pair; `δ_0` rank-Berkeley or least `0`-proto rBC).
2. **Wave 6B (Medium Priority — 2 statement repairs + 4 cleanups):**
   - Fix Thm. 6B-1.1 (`V_{λ+2}^V` → `V_{λ+2}^{V[G]}`) and mirror in Thm. 6B-1.3 L95.
   - Add the explicit `H_{λ+2}^M`-Collection hypothesis to Section 3.1 / Tier 2 (citing `EvenOrdinals` Thm. 4.18 for `L(V_{λ+1})[j_0]`).
   - Add `λ = κ_ω(j)` to Thm. 6B-1.2; replace `|𝕍| ≤ λ^{++}` by `λ^{+3}`-cc in Thm. 6B-1.4(2); append the 1-paragraph pure-`ZF` `L[x_H, U_H]` sharp-equivalence verification to Thm. 6B-4.5.
3. **Waves 4A, 5A, 5B, 5C (Low Priority — polish only):**
   - Apply the minor proof tightenings logged in Section 4 above (`p_0 ∈ V_{δ_0^+ + 1}` in 4A-1.1; finite-`α` wording in X1-C3; atom argument in X1-C1(3); drop `"complete"` in X2-4B; `e_F(u)` phrasing in X2-5; `𝔹^{j_{k+2}}` typo in X2-6; non-regular `μ` handling in X2-9(3)).
