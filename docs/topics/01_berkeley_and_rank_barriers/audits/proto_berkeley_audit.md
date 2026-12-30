# Wave 9 Ruthless Adversarial Audit Report — Team 9-A

**Audit Date:** 2026-12-28
**Audited Artifacts:**
- `/tmp/reinhardt_lab/wave9/team9a/report.md` (163 lines)
- `/tmp/reinhardt_lab/wave9/team9a/lean/Wave9ACore.lean` (4,291 lines)
- `/tmp/reinhardt_lab/wave9/team9a/lean/Verify9A.lean` (220 lines)

**Overall Verdict:** **ALL 15 LEAN THEOREMS ARE FORMALLY SOUND, NON-DEGENERATE, AND INDEPENDENTLY KERNEL-VERIFIED (`SOLID` / `SOLID WITH CAVEAT`).** Zero Lean proof bugs, zero quantifier inversions, zero hidden `UA_wf`, zero hidden non-ordinal parameter fixing, zero `sorry`/custom axioms. However, **`report.md` contains three prose defects (`REPAIR NEEDED` in prose only)**: (1) a false/unedited claim about `rPBC`/`rBC` fixing arbitrary finite sets of parameters in `V_θ` with a stray `(wait: ...)` note (`report.md:116`), (2) two proof-sketch gaps in the prose-only `ZFC + I_0(λ)` counterexample (`report.md:83` — the counterexample itself is **true**, but the claimed exact shift $j[L_n(A)] \subseteq L_{n+1}(A)$ fails at $n \ge 2$ and the essential reverse inclusion $L_\omega(A) \subseteq L_\omega(j(A))$ is omitted), and (3) stale draft identifier names for `gDef` in `report.md:36-39`.

---

## 1. Itemized Verdict Summary

| # | Target / Claim / Theorem | Verdict | Key Audit Finding |
|---|---|---|---|
| 1 | Repo integrity & clean build (`lean -DwarningAsError=true` + `leanchecker --fresh Verify9A` + `#print axioms`) | **SOLID** | `git status -s` clean; 39/39 base `.lean` and 4/4 Wave 8-A `.lean` files byte-for-byte identical; clean compile from zero 9A `.olean`s passed (13.5s + 1.1s); `leanchecker --fresh Verify9A` exited `0` (2m34s); all 15 theorems depend strictly on `[propext, Classical.choice, Quot.sound]`; zero forbidden tokens. |
| 2 | `oneExtendible_no_seed_fixing` & `no_1extendible_OrdSeqFixing` (ZERO `UA_wf`) | **SOLID** | Correct quantifier order (`∀ H b, ∃ q c`); pure `Elementary (vRank H) q` fixing only ordinals `b(n) ∈ H` (not even `q(κ) = κ` separately, since `b(0) = κ`); `UA_wf` genuinely avoided because `fixed_of_rank_eq` (`Ketonen.lean:591`) only compares `D` with `q(D)` via `moved_KRel`. |
| 3 | `no_lex_min_oneExtSeries` | **SOLID** | Clean corollary of `oneExtendible_no_seed_fixing`; blocks any `OD`/`DC` lexicographic minimization whose rank sequence is fixed alongside `κ` by some `q : V_H ≺ V_H` (`crit(q) < κ`). |
| 4 | `twoMaps_no_rank_seq_fixing` & `no_twoCall_ordSeq` (`Call1Holds δ ∧ OrdSeqCall2 δ → False`, ZERO `UA_wf`) | **SOLID WITH CAVEAT** | Correct quantifier order, zero `UA_wf`, zero fixing of non-ordinal parameters (`s, d, e, b`). **Caveat:** `OrdSeqCall2 δ` requires `Action θ q ∧ LowerMap (succ h) (localRecord (succ h)) q ∧ app q h = h`, meaning `q` must act elementarily enough on `arena θ` (rank $\theta + 5$) and preserve the `OD({h})`-definable table `localRecord (succ h)` (unlike `OrdSeqFixing κ`, which needs only `Elementary (vRank H) q`). |
| 5 | `oneExtendible_empty_pass_obstruction` (`Z(κ, s) = ∅` in pure `ZF`) | **SOLID** | Genuinely holds for **EVERY** `Elementary (vRank κ) q` with `crit(q) < κ` — ZERO extension beyond $V_\kappa$, ZERO fixing of `p, s, b`, ZERO `LowerMap`. Cleanly factored from `Cliff1Ext8A.lean:1593-1724`. |
| 6 | `twoMaps_empty_pass_obstruction` (`Z(h, s) = ∅` in pure `ZF`) | **SOLID WITH CAVEAT** | Genuinely rules out **EVERY** `t ∈ testMaps h` with `LocalGood h t` moving any `x ∈ δ` — ZERO fixing of `d, e, b, s`. **Caveat:** `testMaps h = funcs (arena (succ h)) (arena (succ h))` has domain of rank $h + 6$, so `Z(h, s)` quantifies over `LocalGood` maps on `arena (succ h)` (e.g., restrictions of `LowerMap (succ h) (localRecord (succ h)) q` with `q(h) = h`), NOT arbitrary unextended `Elementary (vRank h) q`. `report.md:103-106` states this accurately; only the Executive Summary shorthand `Z(h, s) = ∅` blurs the domain difference vs `Z(κ, s)`. |
| 7 | `gDef X` (`Def(X)`) Lean implementation & completeness (`gDef_meta_formula_sep`) | **SOLID** *(prose `report.md:36-39`: **REPAIR NEEDED**)* | Lean `gDef X` (`Wave9ACore.lean:93-160`) is **exact textbook internal $\mathrm{Def}^V(X)$** — sound (only atomic `=`, `∈`, parameter `= a`, plus complement, intersection, existential projection) and meta-level complete (`gDef_meta_formula_sep`), never degenerate or $\mathcal{P}(X)$. **Prose defect:** `report.md:36-39` cites stale draft identifiers (`relSpace X n`, `diagRel`, `memRel`, `constRel`, `permRel`, `app (gDefAll X) (succ ∅)`) that do not exist in `Wave9ACore.lean`. |
| 8 | `no_lOmega_proto_berkeley` & `no_vOmega_proto_berkeley` (ZERO `CofGtOmega`) | **SOLID** | `birth_level_singleton` uses internal `omega_induction` + `Ord.minimal` (holds in nonstandard models of `ZF` too); `singPinHull δ p` and `thetaPinF` genuinely pin `p` parameter-free using full `Elementary`; zero `CofGtOmega`. |
| 9 | `no_vLevel_limit_proto_berkeley` (every nonzero limit ordinal $\alpha$) | **SOLID** | Verified across $\alpha = \omega$, $\alpha > \omega$, and arbitrarily large $\mathrm{rk}(A)$! `cumPinHull_ord_cap` + `ord_mem_vLevel_of_ord_cap` keep `Ord ∩ V_α(A) = Ord ∩ V_α(B_0) < cumTheta`; `exists_mem_ord_iso` + `¬ hasOrdIsoF` force $\gamma \ge \alpha$; `hshift` proves `vTower (succ x) β = vTower x (if β ∈ ω then succ β else β)` cleanly for all $\beta < \alpha$; `thetaLimF` pins `u_0` parameter-free. |
| 10 | `no_1extendible_lOmega_above_Vkp1` & `no_1extendible_vOmega_above_Vkp1` | **SOLID** | `codeSubset ∅ κ ∉ vRank κ` forces `S* ∉ V_{κ+1}` and `S*` non-singleton; `singChain S* ∈ gDef A'` from single parameter `V_κ ∈ A'`; `isMaxPhiTransF` pins `V_κ` parameter-free, then `κ` and `S*` without assuming `q(κ) = κ`; restriction `q₀ = q ↾ V_κ` satisfies `Pass κ s q₀`, contradicting `oneExtendible_empty_pass_obstruction`. (Minor docstring note: `Verify9A.lean:52` writes "strictly inside `V_{κ+ω}`" — strictly `A' ⊆ V_{κ+ω}` with $\mathrm{rk}(A') = \kappa + \omega$, so $A' \notin V_{\kappa+\omega}$.) |
| 11 | `oneExtendible_orbit_intersection_and_aperiodic` & `finite_perm_ultra_union_rejects_movedSet` | **SOLID** | `Elementary.transport_elemEmb` (via `Bk.Audit.compress` + `wrapPairs`), `oneExt_step_transport`, infinite aperiodicity, universal orbit intersection containment, `movedSet_iterGraph_eq`, `liftFun_iterGraph_succ`, and `fin_pigeonhole`/`fin_inj_periodic` are all airtight. |
| 12 | `nonvacuity_and_nondegeneracy_audit_9A` | **SOLID** | Certifies `gDef_meta_formula_sep`, transitivity/$\delta$-membership/`Elementary id` for all three hull models, `pow`-closure of `vLevel α`, and that critical points of `Elementary (vLevel α A) q` (`ω ∈ A`) are genuine uncountable limit `Cardinal`s. |
| 13 | Prose-only claim: $L_\alpha(A)$-Proto-Berkeley for additively indecomposable $\alpha = \omega^\rho$ (`report.md:77`) | **SOLID** | Mathematically sound: every ordered pair $\langle \xi, y \rangle \in \gamma \times S$ already lies in $L_{\max(\beta, \gamma)+2}(A)$; successor stages add $+1$ and limit stages add $+1$ via `IsInitialIso` definable from $S, \lambda$, giving $g \in L_{\max(\beta, \gamma) + 2\gamma + 3}(A) \subseteq L_\alpha(A)$ for $\alpha = \omega^\rho$ ($\rho \ge 1$). |
| 14 | Prose-only claim: `ZFC + I_0(λ)` counterexample on $L_\omega(V_\lambda \cup \{r\})$ (`report.md:82-83`) | **REPAIR NEEDED (PROSE PROOF)** | **Counterexample itself is TRUE**, but the proof sketch in `report.md:83` has **two gaps**: (a) exact $+1$ bound $j[L_n(A)] \subseteq L_{n+1}(A)$ fails at $n \ge 2$ (pairs $\langle j(r), j(r) \rangle \notin L_2(A)$; needs a finite linear shift $L_n(j(A)) \subseteq L_{c \cdot n}(A)$); (b) omits the mandatory reverse inclusion $r = j(r) \cup \{\kappa_0\} \in L_1(j(A)) \implies L_\omega(A) \subseteq L_\omega(j(A))$, without which one only gets $L_\omega(A) \prec L_\omega(j(A)) \subseteq L_\omega(A)$, not a self-embedding of $L_\omega(A)$. |
| 15 | Prose claim on finite-tuple fixing under `rPBC`/`rBC`/`TR`/`SR`/`ZFR` (`report.md:116`) | **REPAIR NEEDED (PROSE)** | Contains unedited `(wait: ...)` drafting artifact AND **falsely claims** `rPBC`/`rBC` fix arbitrary finite sets of parameters in $V_\theta$ with $\operatorname{crit}(q) < \delta$ (fixing even one set parameter $s \in V_\theta$ with $\operatorname{crit}(q) < \delta$ is refuted in pure `ZF`!). |

---

## 2. Repository Integrity & Independent Clean Kernel Verification

1. **Upstream repository completely untouched:**
   - `git -C /home/antigravity/large-cardinal-research status -s` returned empty output.
   - `git -C /home/antigravity/large-cardinal-research diff --stat` returned empty output.
   - All **39/39** base `.lean` files in `/tmp/reinhardt_lab/wave9/team9a/lean/` are **byte-for-byte identical** (`cmp -s`) to `/home/antigravity/large-cardinal-research/berkeley/lean/`.
   - All **4/4** Wave 8-A `.lean` files (`DownwardCore8A.lean`, `VRankEmb8A.lean`, `VModelDef8A.lean`, `Cliff1Ext8A.lean`) in `/tmp/reinhardt_lab/wave9/team9a/lean/` are **byte-for-byte identical** (`cmp -s`) to `/tmp/reinhardt_lab/wave8/team8a/lean/`.
2. **Forbidden token audit:**
   - `rg -n '\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|partial)\b'` across `Wave9ACore.lean`, `Verify9A.lean`, and all 4 Wave 8-A files returned **ZERO code matches** (only 3 prose/docstring occurrences).
3. **Independent clean compilation & `leanchecker` replay in `/tmp/audit_9a_lean`:**
   - Copied all 39 canonical base `.lean` files + 4 verified Wave 8-A `.lean` files (with their `.olean`s) and ONLY the `.lean` source files of `Wave9ACore.lean` and `Verify9A.lean` (verified neither `Wave9ACore.olean` nor `Verify9A.olean` existed prior to build).
   - `lean -DwarningAsError=true -o Wave9ACore.olean Wave9ACore.lean`: **PASS** (exit `0`, 13.46s, zero warnings).
   - `lean -DwarningAsError=true -o Verify9A.olean Verify9A.lean`: **PASS** (exit `0`, 1.14s, zero warnings).
   - `#print axioms` on **ALL 15** exported `Bk.ModelsZFAxioms` theorems: every single one printed **strictly** `[propext, Classical.choice, Quot.sound]`.
   - `PATH="/tmp/lean433/lean-4.33.1-linux/bin:$PATH" LEAN_PATH=/tmp/audit_9a_lean leanchecker --fresh Verify9A`: **PASS** (exit `0`, 2m34.4s — full fresh kernel replay of the entire transitive closure).

---

## 3. Detailed Blowtorch Audit of Target 1 (Countable-Ordinal-Sequence Cliffs — ZERO `UA_wf`)

### 3.1 How Team 9-A Eliminated `UA_wf` — Verified 100% Genuine

A natural suspicion is that recovering an ultrafilter $D \in \mathrm{KW}(\kappa, \kappa)$ from its Ketonen rank $\mathrm{kRank}_\kappa(D)$ requires `UA_wf` (linearity of $<_K$, making $\mathrm{kRank}_\kappa$ globally injective). **Team 9-A genuinely does NOT need global injectivity or `UA_wf`.**

Checking upstream `Ketonen.lean:515-598` and `Action.lean:187-194` line by line:
- `movedSet_mem_of_ne` (`Ketonen.lean:543-561`): Given `MoveLaws q h D`, `D ∈ KW h h`, `app q D ∈ KW h h`, if `app q D ≠ D`, then `movedSet q h ∈ app q D` (otherwise the fixed-point set `h \ movedSet q h ∈ app q D`, forcing `A ∈ app q D ↔ app q A ∈ app q D ↔ A ∈ D`, contradicting `app q D ≠ D`).
- `movedSet_KRel` (`Ketonen.lean:515-539`): If `movedSet q h ∈ app q D`, then $D$ is represented as the `app q D`-sum of `trace q x x ∈ KW h x` over `x ∈ movedSet q h`, so `KRel h h D (app q D)` holds in pure `ZF`!
- `fixed_of_rank_eq` (`Ketonen.lean:591-598`): Therefore, `app q D ≠ D → kRank h h D ∈ kRank h h (app q D)`. Contrapositively, if `app q (kRank h h D) = kRank h h D` and `q` preserves `kRank h h`, then `kRank h h (app q D) = kRank h h D`, forcing **`app q D = D` with ZERO `UA_wf`**!

### 3.2 Quantifier Order & Hidden-Parameter Inspection

1. **`OrdSeqFixing κ` (`Wave9ACore.lean:3337-3340`) & `no_1extendible_OrdSeqFixing` (`3345-3355`):**
   ```lean
   def OrdSeqFixing (κ : V) : Prop :=
     ∀ H b, ClosedRank H → κ ∈ H → IsFun b (omega V) H →
       ∃ q c, Elementary (vRank H) q ∧ CriticalAt q c ∧ c ∈ κ ∧
         ∀ n, n ∈ omega V → app q (app b n) = app b n
   ```
   - **Quantifier order:** `∀ H b, ... → ∃ q c, ...` (exact `∀ f : ω → H, ∃ q`, NOT inverted!).
   - **Parameters fixed:** ONLY the ordinals `b(n) ∈ H` ($n \in \omega^V$) pointwise! Not even `q(b) = b`, not even `q(κ) = κ` separately (it is obtained cleanly because `oneExtSeed κ p 0 = κ`), and ZERO non-ordinal parameters (`p, s, smallRecord`).
   - **Proof audit (`oneExtendible_no_seed_fixing_gen`, `Wave9ACore.lean:3285-3324`):**
     - `hfix ∅` gives `app q κ = κ`; `eq.smallRowGood cH` gives `SmallTests κ q` (since `κ ∈ H` and `ClosedRank H` puts `KW κ κ`, `kRank κ κ : KW κ κ → H` inside `V_H`).
     - `hfix (succ n)` fixes `kRank κ κ (s(n))` → `fixed_of_rank_eq` gives `app q (s(n)) = s(n)` → `movedSet_KRel` gives `movedSet q κ ∉ s(n)`.
     - Restricting `q` to `q₀ = q ↾ V_κ` via `eq.restrict_vRank cH hκH hqκ` preserves `movedSet q₀ κ = movedSet q κ` and `q₀(x₀) ≠ x₀`, giving `Pass κ s q₀`, which contradicts `oneExtendible_empty_pass_obstruction_gen`.
   - **Verdict:** **SOLID.** (Also sanity-checked against `ZFR`: if $k : V \prec V$ has $\operatorname{crit}(k) < \kappa$ and $k(\kappa) = \kappa$, $k$ CANNOT fix all ordinals in $[\kappa, H)$ because it moves $\mathcal{P}(\kappa)$ and hence Ketonen ranks in $[\kappa, H)$ — completely consistent!)

2. **`no_lex_min_oneExtSeries` (`Wave9ACore.lean:3363-3374`):**
   - Immediate 4-line reduction to `oneExtendible_no_seed_fixing`: `hb0` gives `b(0) = κ` (fixed by `hqκ`), and `hb_step` + `hreal` give `b(n+1) = r(n)` (fixed by `hqr`).
   - **Verdict:** **SOLID.**

3. **`OrdSeqCall2 δ` (`Wave9ACore.lean:3400-3404`), `twoMaps_no_rank_seq_fixing` (`3380-3396`), & `no_twoCall_ordSeq` (`3408-3424`):**
   ```lean
   def OrdSeqCall2 (δ : V) : Prop :=
     ∀ h θ r, Ord h → Thin h → Ord θ → h ∈ θ → δ ⊆ h → IsFun r (omega V) θ →
       ∃ q c, CriticalAt q c ∧ c ∈ δ ∧
         Action θ q ∧ LowerMap (succ h) (localRecord (succ h)) q ∧
         app q h = h ∧ ∀ n, n ∈ omega V → app q (app r n) = app r n
   ```
   - **Quantifier order:** `∀ h θ r, ... → ∃ q c, ...` (correct).
   - **Non-ordinal parameter check:** Does `OrdSeqCall2 δ` secretly fix a non-ordinal parameter like `s, d, e, b`? **NO.** It replaces `app q s = s` in Wave 8-A's `Call2Holds δ` with `Action θ q` + pointwise fixing of the ordinal sequence `r : ω → θ` (where `θ > h` is obtained from `exists_thin_above oh` so `kRank h h : KW h h → θ`).
   - **Caveat (`SOLID WITH CAVEAT`):** Unlike `OrdSeqFixing κ` (which asks only for `Elementary (vRank H) q`), `OrdSeqCall2 δ` retains `Action θ q ∧ LowerMap (succ h) (localRecord (succ h)) q ∧ app q h = h`. Because `arena θ = P⁵(θ ∪ ω)` has rank $\theta + 5$, `Action θ q` is NOT automatic from `Elementary (vRank θ) q` alone — it requires `q` to act elementarily on `arena θ` (e.g., `Elementary (vRank τ) q` with `ClosedRank τ`, `θ < τ`, `q(θ) = θ`, `q(h) = h`, OR a `Fragment M q` fixing the `OD({h, θ})` control parameters for `Action θ` and `LowerMap (succ h) (localRecord (succ h))`). Still, NO non-ordinal set parameter outside the canonical `OD({h, θ})` definability requirements is fixed, and the theorem genuinely removes `s ∈ P²(h)^ω` and `UA_wf`.

4. **Prose Error in `report.md:116` (`REPAIR NEEDED`):**
   `report.md:116` reads:
   > Every cardinal in `rPBC` / `rBC` / `TR` / `SR` / `ZFR` can fix every **finite** tuple of ordinals below $H$ with $\operatorname{crit}(q) < \kappa$ (wait: `rPBC`/`rBC`/`TR`/`SR` fix arbitrary finite sets of parameters in $V_\theta$, with critical point below $\delta$ for `rBC`, or below the parameter rank for `TR`/`SR`), while fixing **countable** ordinal sequences $r : \omega \to \theta$ with $\operatorname{crit}(q) < \kappa$ (or $< \delta$) is unconditionally refuted in pure `ZF`.
   - First, there is an unedited inline drafting note `(wait: ...)`.
   - Second, the parenthetical claim is **mathematically false** for `rPBC` and `rBC`: neither rank-Proto-Berkeley nor rank-Berkeley guarantees fixing arbitrary finite sets of parameters in $V_\theta$ with $\operatorname{crit}(q) < \delta$! (Fixing even a single set parameter $s \in V_\theta$ with $\operatorname{crit}(q) < \delta$ is ALREADY refuted in pure `ZF` by `no_twoCall_proto` / `no_1extendible_P2_fixing`!) And for `TR`/`SR`, fixing a parameter $a \in V_\theta$ only bounds $\operatorname{crit}(q)$ below $\theta$ (or $\operatorname{rk}(a)$), NOT below $\kappa$ (as `report.md:117` itself immediately points out). This sentence in `report.md:116` must be rewritten cleanly.

---

## 4. Detailed Blowtorch Audit of Target 2 (Empty-Pass Obstructions: `Z(κ, s) = ∅` and `Z(h, s) = ∅`)

1. **`oneExtendible_empty_pass_obstruction` (`Wave9ACore.lean:2645-2749`, `Verify9A.lean:76-83`) — `SOLID`:**
   - Statement:
     ```lean
     ∀ κ H p : V, Ord κ → Ord H →
       ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
       ¬ ∃ q c, Elementary (vRank κ) q ∧ CriticalAt q c ∧ c ∈ κ ∧
         Pass κ (oneExtSeries κ p) q
     ```
   - Checked line by line (`2645-2740`): ZERO hidden hypotheses on `q`! Works for **every** nontrivial `q : V_κ ≺ V_κ` with `crit(q) < κ` (in fact `oneExtendible_empty_pass_obstruction_gen` works for any `q : V_κ ≺ V_κ` moving any `x₀ ∈ κ`).
   - Mechanism verified: If ANY such `q` passes `s = oneExtSeries κ p`, then `smallRowMoves κ (smallRecord κ) s` is nonempty; let `x` be its least element, witnessed by `t ∈ V_{κ+1}` (`SmallRowGood κ (smallRecord κ) t`, `Pass κ s t`, `t(x) ≠ x`). Pushing `t` along `p : V_{κ+1} ≺ V_{H+1}` gives `r = p(t) ∈ V_{H+1}` with `SmallRowGood H (smallRecord H) r`, `p(movedSet t κ) = movedSet r H`, and `r(x) = t(x) ≠ x`. Because `t` passes every `s(n) = trace p κ (b(n))`, `b(n) ∉ movedSet r H`, forcing `r(b(n)) = b(n)` for all `n ∈ ω`. In particular `r(κ) = κ`, so `SmallTests κ r` + `fixed_of_rank_eq` force `r(s(n)) = s(n)` and `r(s) = s`; then `SmallRespects (smallRecord H) κ r` forces `r(x) = x`, contradiction!
   - Therefore, $Z(\kappa, \mathrm{oneExtSeries}(\kappa, p)) = \emptyset$ over ALL nontrivial $q : V_\kappa \prec V_\kappa$ IS genuinely a theorem of pure `ZF`.

2. **`twoMaps_empty_pass_obstruction` (`Wave9ACore.lean:2754-2772`, `Verify9A.lean:88-96`) — `SOLID WITH CAVEAT`:**
   - Statement:
     ```lean
     ∀ δ h d e b s : V, Ord δ → Ord h → δ ∈ h →
       Landing h d → Landing h e → app d h ∈ app e h →
       (∀ z, z ∈ δ → app d z = app e z) → TwinSeries h d e b s →
       ¬ ∃ t x, t ∈ testMaps h ∧ LocalGood h t ∧ Pass h s t ∧ x ∈ δ ∧ app t x ≠ x
     ```
   - Checked line by line (`2754-2772`): Clean 12-line factorization of `TwoMaps.lean:87-100`. Does NOT require `t` to fix `d, e, b, s`!
   - **Caveat:** Look at `testMaps h := funcs (arena (succ h)) (arena (succ h))` (`Landings.lean:18`) and `LocalGood h t := RowGood h (localRecord (succ h)) t` (`LocalRows.lean:36`). Because `arena (succ h)` has rank $h + 6 > h$, an unextended `Elementary (vRank h) q` does NOT belong to `testMaps h`. Instead, `twoMaps_empty_pass_obstruction` rules out every `LocalGood` map `t` on `arena (succ h)` moving an ordinal `< δ` (which includes `q ↾ arena (succ h)` for any `LowerMap (succ h) (localRecord (succ h)) q` with `q(h) = h` and `crit(q) < δ`, or any `Elementary (vRank τ) q` with `ClosedRank τ`, `h < τ`, `q(h) = h`, `crit(q) < δ`). `report.md:103-106` states the exact Lean quantifier faithfully; the Executive Summary (`report.md:19`) should simply keep the domain of `Z(h, s)` explicit so it is not confused with unextended $q : V_h \prec V_h$.

---

## 5. Detailed Blowtorch Audit of Target 3 (`gDef`, `$L_\omega(A)` / `$V_\omega(A)` / `$V_\alpha(A)`-Proto-Berkeley, Rank-$\kappa+\omega$, and Prose-Only Claims)

### 5.1 Internal Gödel Definability `gDef X` (`Wave9ACore.lean:93-716`)
- **Exactness verified:**
  - `gDefBase X` (`110-118`) collects pairs `op k R` ($k \in \omega^V$, $R \subseteq X^k$) for atomic `s(i) = s(j)`, `s(i) ∈ s(j)`, and `s(i) = a` ($a \in X$).
  - `gDefStep X S` (`126-133`) closes under complement `funcs k X \ R`, binary intersection `R₁ ∩ R₂`, and last-coordinate existential projection `{s : k → X | ∃ x ∈ X, s ∪ {⟨k, x⟩} ∈ R}`.
  - `gDefAll X` (`141-142`) is the $\omega^V$-union of `omegaRec (gDefBase X) (gDefStep X)`.
  - `gDef X` (`156-159`) extracts all 1-ary slices `{x ∈ X | {⟨0, x⟩} ∈ R}` for `op 1 R ∈ gDefAll X`.
- **Soundness (non-degeneracy):** Every relation in `gDefBase X` is atomic first-order definable over $(X, \in)$ with at most 1 parameter from $X$, and every step of `gDefStep` preserves first-order definability with finitely many parameters from $X$. Thus `gDef X` is **strictly textbook $\mathrm{Def}^V(X)$** — NEVER secretly $\mathcal{P}(X)$!
- **Completeness:** `gDef_meta_formula_sep` (`471-680`) proves by structural induction on `Formula.size` (using `Formula.mapVar` and `gDefAll_subst_last`) that EVERY meta-level `Formula (Option (Fin m))` with arbitrary parameter tuple `v : Fin m → X` defines a set in `gDef X`.
- **Prose discrepancy (`report.md:35-39`):** `report.md` lists non-existent identifiers `relSpace X n`, `gDefBase X n`, `diagRel`, `memRel`, `constRel`, `gDefStep X n`, `permRel`, and `app (gDefAll X) (succ ∅)` (and gives line range `156-716` instead of `93-716`). These are stale names from an earlier design; the actual Lean implementation is cleaner and doesn't need `permRel`.

### 5.2 `no_lOmega_proto_berkeley` & `no_vOmega_proto_berkeley` (`Wave9ACore.lean:722-1237`)
- `birth_level_singleton` (`803-838`): Checked line by line. Uses internal `omega_induction` and `Ord.minimal` on `succ N` (works in BOTH standard and nonstandard models of `ZF`). If `S ∈ F^N(A)` contains `x` and is closed under `y ↦ {y}`, the least `r₀ ≤ N` with `singIter x r₀ ∈ F^{r₀}(A)` cannot be a successor (since `F^{r+1}(A) ⊆ P(F^r(A))`), so `r₀ = ∅` and `x ∈ A`. **Airtight.**
- `singPinHull δ p` (`842-1201`): Checked edge cases (`p = δ`, `p = ∅`, `δ = ∅`) — in all cases `B₀ = hull(⟨δ, {p}⟩)` satisfies `p ∈ B₀`, `B₀ ∉ B₀`, so `B₀ ≠ p`, `B₀ ≠ M₀ = {B₀, p}`, and `u₀ = {B₀, M₀}` is never a singleton. `singTail_eq_sep3` puts `singTail δ p ∈ F(A) ⊆ cumOmega F A`; `sing_not_mem_hull_base_mid` excludes `{B₀}, {M₀} ∈ A`; `thetaPinF` uniquely defines `u₀` parameter-free via Foundation; decoding recovers `q(B₀) = B₀`, `q(M₀) = M₀`, `q(p) = p` for every `Elementary (cumOmega F A) q` with **ZERO `CofGtOmega`**.
- **Verdict:** **SOLID.**

### 5.3 `no_vLevel_limit_proto_berkeley` for EVERY Nonzero Limit Ordinal $\alpha$ (`Wave9ACore.lean:1243-2493`)
Checked specifically for subtle bugs at $\alpha = \omega$, $\alpha > \omega$, and arbitrarily large $\mathrm{rk}(A)$:
- `birth_level_vTower` (`1537-1546`): By transfinite induction on $\xi < \alpha$, if $x \notin A$, then `vTower x ξ ∉ vLevel ξ A`, **regardless of $\mathrm{rk}(A)$** (because `vLevel 0 A = A`).
- `cumPinHull_ord_cap` (`1728-1750`) + `ord_mem_vLevel_of_ord_cap` (`1388-1401`): Since `singBase δ p` contains `op δ {p}` (not transitive, hence not an ordinal), none of `singBase`, `singMid`, or `vTower u₀ ξ` is an ordinal, so `Ord ∩ cumPinHull α δ p ⊆ singBase δ p`. By induction on $\gamma \le \alpha$, `Ord ∩ vLevel α A ⊆ vLevel α (singBase δ p)`. Thus `cumTheta α δ p = limitAbove (vLevel α (singBase δ p))` strictly exceeds **every** ordinal in `M = vLevel α A`, **even when $\mathrm{rk}(B_0) \gg \alpha$**!
- `hPhi_u0` (`2126-2196`): `cumTail α δ p ∈ vLevel 1 A ⊆ M` has order type `cumTheta > sup(Ord ∩ M)`, so `¬ hasOrdIsoF (cumTail)` holds in `M`.
- `hPhi_mem` (`2198-2367`): For any `x ∈ M` satisfying `phiLimF(x)` via `S ∈ M`, `exists_mem_ord_iso` gives an external isomorphism `g : γ → S` with `g(ξ) = vTower x ξ` (`hg_eq`). If `γ < α`, then `η = max(β, γ) < α` (where `S ∈ vLevel β A`), so `γ ∈ vLevel (succ η) A ⊆ M` and `g ∈ vLevel (succ (succ (succ η))) A ⊆ M` (valid at BOTH $\alpha = \omega$ and $\alpha > \omega$ since `LimOrd α` is closed under `succ`!), contradicting `¬ hasOrdIsoF S`. Thus `α ⊆ γ`.
  - At $\beta < \alpha \le \gamma$, `vTower x β = g(β) ∈ S ⊆ vLevel β A` forces `x ∈ A` by `birth_level_vTower`.
  - Crucially, `hshift` (`2311-2353`) proves `vTower (succ x) ξ = vTower x (if ξ ∈ ω then succ ξ else ξ)` for all `ξ ∈ α` (verified at $\xi = 0$, $\xi = k+1 \in \omega$, $\xi = \omega$, and $\xi > \omega$). Since `β' = if β ∈ ω then succ β else β` still satisfies `β' < α ≤ γ` (both for $\alpha = \omega$ and $\alpha > \omega$!), `vTower (succ x) β = g(β') ∈ vLevel β A`, forcing `succ x ∈ A`!
- `hRoot_u0`, `hRoot_class`, `thetaLimF` (`2369-2465`): Note that `rootLimF(x)` checks `¬ ∃ y ∈ x, phiLimF(y)` ONLY over direct elements of `x` (so elements inside `B₀` satisfying `phiLimF` do NOT break `rootLimF(u₀)`, since `u₀ = {B₀, M₀}` and neither `B₀` nor `M₀` satisfies `phiLimF`!). `thetaLimF` uniquely pins `u₀` parameter-free.
- **Verdict:** **SOLID.** No bug at $\alpha = \omega$, $\alpha > \omega$, or large $\mathrm{rk}(A)$.

### 5.4 `no_1extendible_lOmega_above_Vkp1` & `no_1extendible_vOmega_above_Vkp1` (`Wave9ACore.lean:2839-3278`)
- `codeSubset_top_not_mem_vRank` (`2846-2894`): Because `codeSubset ∅ κ` contains all $\alpha \in \kappa \setminus \omega$ (cofinal in $\kappa$), `codeSubset ∅ κ ∉ vRank κ`, so `S* ∉ V_{κ+1}`.
- `codeSubset ∅ κ ≠ codeSubset (succ ∅) κ ∈ S*` (`2927-2943`) ensures `S*` is not a singleton.
- `singChain S* = {z ∈ A' : ∃ w ∈ z, w ∉ vRank κ} ∈ gDef A'` (`2980-3009`), using only parameter `vRank κ ∈ A'`.
- `hPhi_iff` (`3042-3065`): `phiSingF(x) ↔ x ∈ vRank κ ∨ x ∈ singChain S*`.
- `isMaxPhiTransF` (`2898-2903`, `3067-3124`): Uniquely defines `vRank κ` parameter-free (any transitive `T' ∈ M` intersecting `singChain S*` descends to `S*` and then `codeSubset ∅ κ`, which fails `phiSingF`).
- From `vRank κ`, `ordCapF` pins `κ` (`3126-3155`) and `pinSstarF` pins `S*` (`3157-3184`) — **without assuming `q(κ) = κ`**!
- `hqA_eq` (`3191-3240`) verifies `q(A) = liftFun κ q₀ A` for all $A \subseteq \kappa$, giving `Pass κ s q₀` via `Pass_of_lift_preserves` and contradicting `oneExtendible_empty_pass_obstruction`.
- **Minor wording note:** `Verify9A.lean:52` describes `A'` as "(strictly inside `V_{κ + ω}`)". Strictly speaking, `A' ⊆ V_{κ + ω}` (`report.md:16, 86` is accurate), while $\mathrm{rk}(A') = \kappa + \omega$, so $A' \notin V_{\kappa + \omega}$ and $L_\omega(A'), V_\omega(A') \subseteq V_{\kappa + \omega + \omega}$.
- **Verdict:** **SOLID.**

### 5.5 Audit of Prose-Only Claims in `report.md`

1. **Additively indecomposable $L_\alpha(A)$-Proto-Berkeley (`report.md:77`) — `SOLID`:**
   - Checked independently: for $\alpha = \omega^\rho$ ($\rho \ge 1$), $\beta < \alpha$, $\gamma < \alpha$, and $S \in L_\beta(A)$, set $\eta = \max(\beta, \gamma) < \alpha$.
   - Every $\xi < \gamma$ and $y \in S$ already belong to $L_\eta(A)$, so every Kuratowski pair $\langle \xi, y \rangle$ already lies in $L_{\eta+2}(A)$.
   - Constructing $g_\xi = g \restriction \xi$ inductively: $g_0 = \emptyset \in L_{\eta+2}(A)$; at $\xi + 1$, $g(\xi)$ is the $\in$-least element of $S \setminus \mathrm{ran}(g_\xi)$ and $\langle \xi, g(\xi) \rangle \in L_{\eta+2}(A)$, adding $+1$ stage; at limit $\lambda \le \gamma$, $g_\lambda = \bigcup_{\xi < \lambda} g_\xi$ is definable over $L_{\eta + 2 + 2\lambda}(A)$ from parameters $S, \lambda$ via `IsInitialIso(f, ξ, S)`, adding $+1$ stage.
   - Hence $g = g_\gamma \in L_{\eta + 2 + 2\gamma + 1}(A) \subseteq L_{\max(\beta, \gamma) + 2\gamma + 4}(A) \subseteq L_\alpha(A)$ (since $\alpha = \omega^\rho$ is additively indecomposable). Also `cumTail ∈ L_1(A)`, $L_\alpha(A)$ is closed under `up`, and `Ord ∩ L_α(A) ⊆ Ord ∩ V_α(A) < θ`. Argument holds cleanly.

2. **`ZFC + I_0(λ)` Counterexample on $L_\omega(V_\lambda \cup \{r\})$ (`report.md:82-83`) — `REPAIR NEEDED (PROSE PROOF)`:**
   - **The mathematical claim IS TRUE:** With $j : L(V_{\lambda+1}) \prec L(V_{\lambda+1})$ ($\operatorname{crit}(j) = \kappa_0$, $\lambda = \sup_n \kappa_n$), $r = \{\kappa_n : n < \omega\}$, and $A = V_\lambda \cup \{r\}$, we indeed have $j \restriction L_\omega(A) : L_\omega(A) \prec L_\omega(A)$ with $\operatorname{crit}(j) = \kappa_0 < \lambda$ and $j(r) = r \setminus \{\kappa_0\} \neq r$.
   - **TWO GAPS in Team 9-A's proof sketch (`report.md:83`):**
     1. **False exact $+1$ shift claim:** `report.md:83` states *"By induction on $n < \omega$, $j[L_n(A)] \subseteq L_{n+1}(A)$"*. While $j[A] \subseteq L_1(A)$ and $j[L_1(A)] \subseteq \mathrm{Def}(j(A)) \subseteq L_2(A)$ hold (since $j(A) = V_\lambda \cup \{j(r)\}$ is definable over $L_1(A)$ from $V_\lambda, j(r) \in L_1(A)$), the claim breaks at $n = 2$: $L_1(j(A)) = \mathrm{Def}(j(A))$ is NOT definable over $L_2(A)$ (even Kuratowski pairs $\langle j(r), j(r) \rangle$ lie in $L_3(A) \setminus L_2(A)$, so $j[L_2(A)] \subseteq L_3(A)$ is unproved/false for general $n$). The fix is simple: since $j(A) \in L_2(A)$ and $\omega \in V_\lambda \subseteq A$, internal Tarski satisfaction shows $\mathrm{Def}(B) \in L_{m+O(1)}(A)$ whenever $B \in L_m(A)$, yielding $L_n(j(A)) \subseteq L_{c \cdot n}(A) \subseteq L_\omega(A)$ for a fixed finite constant $c$ (e.g., $c = 9$).
     2. **Missing reverse inclusion $L_\omega(A) \subseteq L_\omega(j(A))$:** By elementarity of $j : L(V_{\lambda+1}) \prec L(V_{\lambda+1})$, $j \restriction L_\omega(A)$ is elementary from $L_\omega(A)$ into $j(L_\omega(A)) = L_\omega(j(A))$. Showing only $j[L_\omega(A)] \subseteq L_\omega(A)$ (i.e., $L_\omega(j(A)) \subseteq L_\omega(A)$) does **NOT** imply $j \restriction L_\omega(A) : L_\omega(A) \prec L_\omega(A)$ unless $L_\omega(j(A)) = L_\omega(A)$! One MUST explicitly note the symmetric reverse direction: $r = j(r) \cup \{\kappa_0\} = \{x \in j(A) : x \in j(r) \lor x = \kappa_0\} \in L_1(j(A))$, whence $A \in L_2(j(A))$ and $L_\omega(A) \subseteq L_\omega(j(A))$, establishing $j(L_\omega(A)) = L_\omega(j(A)) = L_\omega(A)$.

---

## 6. Detailed Blowtorch Audit of Target 4 (Orbit Propagation, Finite Barrier, Non-Vacuity)

1. **`oneExtendible_orbit_intersection_and_aperiodic` (`Wave9ACore.lean:3428-3943`, `Verify9A.lean:153-168`) — `SOLID`:**
   - `Elementary.transport_elemEmb` (`3577-3617`) cleanly compresses arbitrary `Formula ι` via `Bk.Audit.compress` and quantifies finite tuples via `wrapPairs` (`3455-3574`, verified for both `k = 0` and `k + 1`).
   - `oneExt_step_transport` (`3621-3801`) transports `p`, `CriticalAt p κ`, `trace p κ y`, `oneExtSeed κ p`, and `oneExtSeries κ p` along `k : V_τ ≺ V_τ` (`H ∈ τ`, `k(κ) = κ`).
   - Infinite aperiodicity (`3834-3933`) reduces `k^m(s) = k^n(s)` ($m \neq n$) via injectivity of `k` to `k^{r+1}(s) = s`, restricts `k^{r+1}` to `V_κ`, derives `Pass κ s (k^{r+1} ↾ V_κ)`, and contradicts `oneExtendible_empty_pass_obstruction_gen`.
   - Universal orbit intersection containment (`3934-3942`) follows directly from (a) + `oneExtendible_empty_pass_obstruction_gen`.

2. **`finite_perm_ultra_union_rejects_movedSet` (`Wave9ACore.lean:3948-4222`, `Verify9A.lean:171-181`) — `SOLID`:**
   - `movedSet_iterGraph_eq` (`3948-3982`): $\mathrm{movedSet}(q^{r+1}, \kappa) = \mathrm{movedSet}(q, \kappa)$ (clean induction using monotonicity of $q$ on $\kappa$).
   - `liftFun_iterGraph_zero` (`3985-4004`) and `liftFun_iterGraph_succ` (`4006-4099`): functoriality of `liftFun` on iterates $q^k$ (valid even if $q = \mathrm{id}$).
   - `fin_pigeonhole` (`4113-4173`) & `fin_inj_periodic` (`4176-4188`): clean Mathlib-free proof that any injective $\sigma : \mathrm{Fin}\;m \to \mathrm{Fin}\;m$ satisfies $\sigma^{r+1}(i) = i$ for some $r \in \mathbb{N}$.
   - Combines with `Pass_of_lift_preserves` (`Cliff1Ext8A.lean:1437`) to prove $\forall i : \mathrm{Fin}\;m,\; \mathrm{movedSet}(q, \kappa) \notin U_i$.
   - Also verified the prose formula in `report.md:134`: for elementary $q_0, q_1 : V_\kappa \prec V_\kappa$, $\mathrm{movedSet}(q_1 \circ q_0, \kappa) = \mathrm{movedSet}(q_0, \kappa) \cup \mathrm{movedSet}(q_1, \kappa)$ is exact.

3. **`nonvacuity_and_nondegeneracy_audit_9A` (`Wave9ACore.lean:4232-4287`, `Verify9A.lean:185-203`) — `SOLID`:**
   - All 5 conjuncts verified cleanly; `Cardinal c` uses the standard `DownwardCore8A.lean` definition (no surjection from any $a \in c$ onto $c$).

---

## 7. Actionable Prose Repair Checklist for `report.md` (Zero Lean Repairs Required)

No changes are required to `Wave9ACore.lean` or `Verify9A.lean` (all 15 theorems are solid and kernel-verified). Only `report.md` needs three surgical prose fixes:
1. **`report.md:116`:** Delete the stray `(wait: ...)` drafting note and correct the false claim that `rPBC`/`rBC` fix arbitrary finite sets of parameters in $V_\theta$ with $\operatorname{crit}(q) < \delta$.
2. **`report.md:83`:** Replace the unjustified exact shift `$j[L_n(A)] \subseteq L_{n+1}(A)$` with a finite linear shift `$L_n(j(A)) \subseteq L_{c \cdot n}(A) \subseteq L_\omega(A)$`, AND add the essential reverse inclusion `$r = j(r) \cup \{\kappa_0\} \in L_1(j(A)) \implies A \in L_2(j(A)) \implies L_\omega(A) \subseteq L_\omega(j(A))$` so that `$j(L_\omega(A)) = L_\omega(j(A)) = L_\omega(A)$` is actually proved.
3. **`report.md:35-39` (and minor polish on `report.md:19`):** Update the stale `gDef` helper names (`relSpace X n`, `diagRel`, `memRel`, `constRel`, `permRel`, `app (gDefAll X) (succ ∅)`) to match the actual Lean definitions in `Wave9ACore.lean:93-160`, and in `report.md:19` keep the domain of `Z(h, s)` (`testMaps h` + `LocalGood h`) distinct from `Z(κ, s)` (`Elementary (vRank κ)`).
