# Wave 37 Gen-24 (Track 1 / `LW-80`): Block-Span Critical-Point Collapse, Exact `ZFR` Split-Set Calibration for `crit(q) < sup(A)`, & the `1-ext(κ) + TR(κ)` `HOD_{V_{κ+1}}` Bridge

## 1. Resolution of the Gen-23 `crit(q) < sup(A)` Open Gap

In Wave 37 Gen-23 (`LW-77`), prepending $\delta$ as $\min(A')$ in $A' = \{\delta\} \cup \{M \cdot (k+1) + \beta_k : k < \omega\}$ eliminated the external uniform parameter $\delta$ and refuted $\operatorname{crit}(q) < \min(A')$ with $|q[A'] \cap A'| = \aleph_0$, leaving open whether $\operatorname{crit}(q) < \sup(A')$ could also be refuted or is realized inside `ZFR`. Gen-24 settles both halves completely:

1. **Block-Span Critical-Point Collapse (`fix_below_M_and_M_fixes_all_below_M_omega`, `single_hit_moves_below_M_witness`):**
   Every ordinal $\xi < M \cdot \omega = \sup(A')$ admits the Euclidean decomposition $\xi = M \cdot k + r$ ($k \in \omega, r < M$). Once a single Cantor-block hit $q(M \cdot (k+1) + \beta_k) = M \cdot (m+1) + \beta_m$ pins $q(M) = M$, block-addition preservation $q(M \cdot k + r) = q(M) \cdot k + q(r)$ prevents $\operatorname{crit}(q)$ from ever lying in $[M, M \cdot \omega)$. Thus $\operatorname{crit}(q) < \sup(A')$ together with a single Cantor hit automatically collapses $\operatorname{crit}(q) < M$.

2. **Exact `ZFR` Split-Set Calibration Countermodel (`zfr_realizes_interior_crit_infinite_overlap_on_split_set`, `sup_below_least_crit_vacuous`):**
   Suppose $j : V \prec V$ is a Reinhardt embedding (`ZFR`) with $\operatorname{crit}(j) = \kappa_0$. Picking $\delta < h' < \kappa_0 < M$ with $j(M) = M$ (`ClosedLimit M`) and $\beta_k < h' < \kappa_0$ yields $A' = \{\delta\} \cup \{M \cdot (k+1) + \beta_k : k < \omega\}$ such that $j$ fixes **every element of $A'$ pointwise** ($|j[A'] \cap A'| = \aleph_0$) while satisfying
   $$\min(A') = \delta < \operatorname{crit}(j) = \kappa_0 < M < \sup(A').$$
   Conversely, if $\sup(A') \le \kappa_0$ where $\kappa_0$ is the least critical point, then $\operatorname{crit}(q) < \sup(A')$ holds vacuously for no $q$. Hence $\operatorname{crit}(q) < \min(A')$ (`LW-77`) is the exact sharp pure-`ZF` refutation boundary on unary countable sets of ordinals.

## 2. Bridge to Unformalized `1-ext(κ) + TR(κ)` Inner-Model Cliffs

Auditing [`one_extendible_totally_reinhardt_boundaries.md`](../04_second_order_and_tr/one_extendible_totally_reinhardt_boundaries.md) against [`VerifyExtendibleCliff.lean`](../../../lean/extendible_cliff/VerifyExtendibleCliff.lean) shows that `VerifyExtendibleCliff.lean` currently stops at `ModelsZFAxioms.no_1extendible_TR2` and `no_1extendible_P2_fixing`, leaving Theorems 2, 3A, and 3B unformalized in first-order `ZF`:

- **`oneExt_od_cantor_seed_fixes_all` & `oneExt_cantor_seed_not_od`:** Under `1-ext(κ) + S(κ)`, any $\mathrm{OD}_{V_{\kappa+1}}(V_H)$ Cantor-encoded countable seed set $A' = \{\kappa\} \cup \{M \cdot (k+1) + \beta_k : k < \omega\}$ lifts to an elementary $s : V_H \prec V_H$ with $\operatorname{crit}(s) < \kappa$ fixing $A'$ pointwise, forcing $s(M) = M$ and $\forall k,\, s(\beta_k) = \beta_k$ — contradicting `oneExtendible_no_seed_fixing`.
- **`oneExt_V_eq_HOD_refuted_abstract` & `oneExt_strict_gap_bounds`:** Zero-axiom verification of the contradiction skeleton for `1-ext(κ) + TR(κ) + (V = HOD_{V_{κ+1}}) ⊢ ⊥` (in particular `V = L(V_{κ+1})`, Thm 3A) and the strict gap $\Theta(V_\kappa) < K_H \le \sup_n \beta_n < \Theta(V_{\kappa+1})$ (Thm 3B).

## 3. Lean 4 Kernel Verification

All 8 main theorems (14 declarations total) in `Wave37Gen24.Track1` ([`Wave37Gen24Cores.lean`](../../../lean/standalone_cores/Wave37Gen24Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
