# Wave 53 Gen-163 (Role C / `LW-499`): Zero-Axiom Lexicographic Prefix-Chain Invariant, Constructive Finite-List Pigeonhole Exclusion, and Cross-Witness `KW`-Splicing Master Kernel

- **Modules:** [`lean/standalone_cores/Wave53Gen163Cores.lean`](../../../lean/standalone_cores/Wave53Gen163Cores.lean) (`Wave53Gen163T3`, `493` lines, `61/61` declarations / `27/27` theorems strictly zero axioms `[]` across `map₁` & `map₂`, `leanchecker` PASS) + [`lean/extendible_cliff/OneExtendibleLexSeedEmptyIntersection.lean`](../../../lean/extendible_cliff/OneExtendibleLexSeedEmptyIntersection.lean) (`1,927` lines, **68-module `leanchecker --fresh` PASS**)

## 1. Zero-Axiom Constructive Kernel (`Wave53Gen163T3`)

`Wave53Gen163T3` verifies all combinatorial invariants of the lexicographic seed tree and `DC_ω` cross-witness splicer with **strictly zero axioms (`[]`)** and **zero wrapper inductives**:

1. **`t3_lex_prefix_chain_invariant`:**
   Proves constructively by induction on `n : Nat` that step-by-step least-seed fiber refinement `Wchain (n + 1) p ↔ Wchain n p ∧ seed p (n + 1) = βstar (n + 1)` preserves level inhabitation `∃ p, Wchain n p` and prefix seed agreement `∀ i ≤ n, seed p i = βstar i`.
2. **`t3_rank_pinning_forces_kw_fix_and_avoid`:**
   From `seed p (i + 1) = kRank (series p i)`, `kRank (s D) = sOrd (kRank D)`, `sOrd (βstar (i + 1)) = βstar (i + 1)`, and `kRank (s D) = kRank D → s D = D` (`Ketonen.fixed_of_rank_eq`), derives `s (series p i) = series p i ∧ ¬ inUltra (series p i) movedQ` for every `p ∈ W_{n+1}` and `i ≤ n`.
3. **`t3_lex_witness_inter_empty`, `t3_no_finite_list_cover`, & `t3_every_witness_diverges_finitely`:**
   Combines single-witness no-global-pass (`∀ p ∈ W_0, ¬ ∀ i, ¬ inUltra (series p i) movedQ`) with constructive maximum divergence horizon `t3_maxDiv div L` over arbitrary `L : List W` to prove:
   - `¬ ∃ p, ∀ n, Wchain n p` (`⋂_n W_n = ∅`),
   - `¬ ∃ p, W0 p ∧ ∀ n, seed p n = βstar n`,
   - `∀ n, ¬ (∀ m ≥ n, ∀ p, Wchain n p → Wchain m p)` (zero finite stabilization), and
   - `∀ L : List W, (∀ n, ∃ p, List.Mem p L ∧ Wchain n p) → False` (no finite witness pool can cover the levels of `Wchain`).
4. **`t3_spliced_kw_seq_fixed_and_passes` & `t3_lw499_lex_tree_and_splicing_master_kernel`:**
   Given any countable selector `pick : Nat → W` (`∀ n, Wchain (n + 1) (pick n)`), proves `u n := series (pick n) n` satisfies `∀ n, s (u n) = u n ∧ ¬ inUltra (u n) movedQ`, synthesized together with empty-intersection, non-stabilization, and finite-cover impossibility.

## 2. First-Order `ZF` Relativization Engineering (`IsInternalPoolM` & `IsLexPairStepM`)

In `OneExtendibleLexSeedEmptyIntersection.lean`, two key design choices eliminate all conditional hypotheses from the end-to-end `ModelsZFAxioms` theorems:
- **Top-Level `ClosedRank` Guards in `IsInternalPoolM` & `IsLexPairStepM`:** Placing `Ord k ∧ Ord h ∧ ClosedRankM M k ∧ ClosedRankM M h ∧ k ∈ h` at the top level makes `isInternalPoolM_iff` and `isLexPairStepM_iff` hold with **identical `M`-independent right-hand sides** across `M = vRank κ`, `M = vRank (succ κ)`, and `M = vRank (succ H₁)`, bridging `qFixedCuts κ q` (`M = vRank κ`) to `ep₁` (`M = vRank (succ κ) → vRank (succ H₁)`) in 4 lines.
- **`omegaRec`-Free One-Step Transition `LexPairStepTarget`:** Rewriting `app (oneExtSeed κ p) (succ n)` on `p ∈ W_n` directly as `app (kRank κ κ) (trace p κ (lexSeed κ H₀ n))` reduces `IsLexPairStepM` to a 4-argument `UP IsVModel` relation (`UP.emb4_vm`) built solely from `IsInternalPoolM`, `IsVRankSucc2M`, `IsKRankM`, and `IsTraceIn`.
