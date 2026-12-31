# Wave 47 Gen-137 — Role A (`LW-419`, `v2.32.0-gen137`)

**Campaign 4 Phase 3 Round 3 · Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)` — Greedy Lex-Infimum Filtration of `Forks(h, δ)`)**
**Lean Module:** `lean/standalone_cores/Wave47Gen137Cores.lean` (`namespace Wave47Gen137`, standalone zero imports, `308` lines, `13,806` B)
**Verification:** `lean -DwarningAsError=true` exit `0`, `leanchecker` exit `0`, `Lean.collectAxioms` `map1: checked=26, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`, `NO_FORBIDDEN_TOKENS`

## 1. Main Theorems Proved (`t1_*`)

### 1.1 Coordinatewise Greedy Lex-Infimum Layers & Elementary Fixity (Zero `DC_ω`)
- `t1_GreedyLayer InR rStar n u`: Defined by recursion on `Nat` (`0 ↦ InR u`, `n + 1 ↦ R_n u ∧ u n = rStar n`), with exact prefix equivalences `t1_greedy_layer_mem_inR`, `t1_greedy_layer_prefix`, and `t1_greedy_layer_of_prefix`.
- `t1_greedy_layer_nonempty`: From `∃ u0, InR u0` and attainment at each stage, every finite greedy layer `R_n` is nonempty (`∀ n, ∃ u, t1_GreedyLayer InR rStar n u`), placing `rStar` in the Baire product-topology closure `cl(InR)`.
- `t1_greedy_stem_fixed_all_n`: For any inflationary `q` (`x ≤ act q x`) satisfying slice lower-bound transfer (`(∀ j < n, act q (rStar j) = rStar j) → ∀ v ∈ R_n, act q (rStar n) ≤ v n`), induction on `n` proves `∀ n, act q (rStar n) = rStar n` without surjectivity of `q` and without `DC_ω`.

### 1.2 Empty Intersection, Baire-Closed Refutation & Mandatory Infinite Cantor-Splitting
- `t1_greedy_stem_not_in_R` & `t1_greedy_intersection_empty`: Combining `t1_greedy_stem_fixed_all_n` with `twoMaps_no_rank_seq_fixing` proves `¬ InR rStar` and `⋂_{n<ω} R_n = ∅` unconditionally (zero `CofGtOmega`, zero `OneExtendible`, zero `DC_ω`).
- `t1_baire_closed_fork_space_refutation`: If `InR` (or any nonempty `q_0`-invariant subfamily) is Baire-closed (`(∀ N, ∃ u ∈ InR, ∀ j < N, u j = rStar j) → InR rStar`), then `False`.
- `t1_greedy_prefix_mandatory_strict_splitting`: For every `N : Nat` and every `u ∈ R_N`, there exist a future coordinate `m ≥ N` and a trajectory `v ∈ R_{m+1}` such that `v m < u m` (`v m = rStar m < u m`).
- `t1_greedy_layer_no_singleton`: No greedy layer `R_N` can collapse to a singleton trajectory (`¬ ∃ u_only, ∀ v ∈ R_N, ∀ k, v k = u_only k`).

## 2. Abstraction Boundary & Unverified Hypotheses

- **Kernel-verified in Lean 4 (`[]`):** All greedy-layer recursion, non-emptiness, inductive elementary fixity, empty intersection, Baire-closed refutation, mandatory strict splitting, and no-singleton theorems over abstract `(Ord, lt, le, InR, rStar, act, q0)`.
- **External `ZF` / set-theoretic inputs (not formalized in this standalone file):**
  1. Realization of `InR` as the `OD({h, δ})` set of `TwinSeries` Ketonen-rank trajectories from `Forks(h, δ)`.
  2. Elementary invariance transfer `hTransfer` from `q(R_n) = R_n` whenever `q` fixes `rStar 0, ..., rStar (n - 1)` (and inflationary `x ≤ q(x)` on ordinals).
  3. The `twoMaps_no_rank_seq_fixing` barrier on `InR` and the first-mismatch principle `hFirstNe` (constructive consequence of ordinal equality decidability + well-ordering of `Nat`).
