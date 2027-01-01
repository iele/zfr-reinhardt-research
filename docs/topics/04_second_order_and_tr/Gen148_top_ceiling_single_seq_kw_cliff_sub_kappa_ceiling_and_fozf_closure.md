# Wave 49 Gen-148 — Role A Deep-Drill Round 1 (`LW-452`, `v2.43.0-gen148`)

**Campaign 2 Phase 2:** Top-Ceiling A (`ZF + 1-ext(κ) + TR(κ) + μ-DC` vs. `OneExtendibleCliff.lean`) — Downward Single-Sequence `KW(κ, κ)`-Avoidance & `OD({κ, p})-TR_2^-(κ)` Refutation Cliffs (`⊢ False`), Sub-$\kappa$ Finite-Prefix Least-Move Ceiling ($x_0 \le x_1 \le \dots \le x_\infty < \kappa$), & Decreasing Witness-Family Empty-Intersection Dichotomy  
**Lean Module:** `lean/standalone_cores/Wave49Gen148Cores.lean` (`namespace Wave49Gen148T1`, prefix `t1_`, standalone zero imports)

## Verification Summary
- `lean -DwarningAsError=true -o Gen148RoleACores.olean Gen148RoleACores.lean`: `COMPILE_EXIT=0`
- `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen148RoleACores`: `CHECKER_EXIT=0`
- `CoreM` `Lean.collectAxioms` audit (`Wave49Gen148T1` prefix): `map1: checked=21, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`
- Non-comment forbidden-token `grep`: `NO_FORBIDDEN_TOKENS`
- Temporary `Gen148RoleACores.olean` and `_audit_gen148.lean` removed after audit.

## Verified Theorems (`Wave49Gen148T1`)
1. **Downward Single-Sequence `KW(κ, κ)`-Avoidance & `OD({κ, p})-TR_2^-(κ)` Cliffs (`⊢ False`):**
   - `t1_Pass`, `t1_PassPrefix`: full and finite-prefix pass predicates for `s : Nat → SetObj`.
   - `t1_refute_single_seq_small_pass`: `smallRowMoves κ (smallRecord κ) s* = ∅` refutes `SingleSeqSmallPass(κ, p)`.
   - `t1_refute_countable_kw_pass`: refutes `CountableKWPass(κ)` by specializing directly to `s* = oneExtSeries κ p`.
   - `t1_refute_od_tr2_minus`: refutes `OD({κ, p})-TR_2^-(κ)` whenever preserving the single `OD({κ, p})`-coded subset `S*(κ, p)` implies `Pass s* t`.
2. **Sub-$\kappa$ Finite-Prefix Least-Move Ceiling & Empty-Intersection Dichotomy:**
   - `t1_pass_prefix_antitone`, `t1_pass_of_all_prefixes`: `N ≤ N' → PassPrefix N' → PassPrefix N` and `(∀ N, PassPrefix N) → Pass`.
   - `t1_x_mono`: monotonicity $N \le N' \implies x_N \le x_{N'}$ of the least-move sequence $x_N$.
   - `t1_x_sup_strictly_below_kappa`: `cf(κ) > ω` (`hCofGtOmega`) yields $x_\infty := \sup_{N \in \mathbb{N}} x_N < \kappa$.
   - `t1_InW`, `t1_bounded_prefix_witness_nonempty_and_nested`: every bounded prefix-witness family $W_N$ is non-empty and nested decreasing ($W_{N'} \subseteq W_N$ for $N \le N'$).
   - `t1_bounded_prefix_witness_empty_intersection`: proves $\bigcap_{N \in \mathbb{N}} W_N = \emptyset$ (`¬ ∃ t, ∀ N, t1_InW ... N t`).
   - `t1_refute_compact_witness_subalgebra`: refutes (`⊢ False`) any sub-$x_\infty$ countably compact / inverse-limit closed witness subalgebra $F$ hitting every $W_N$.

## Abstraction Boundary
- **Kernel-verified in Lean 4 (`[]` axioms):** All polymorphic refutation, monotonicity, nesting, empty-intersection, and compactness-refutation theorems hold unconditionally over arbitrary `Ord`, `Map`, `SetObj` and predicates satisfying their explicit hypotheses.
- **External `ZF + 1-ext(κ) + TR(κ)` set-theoretic inputs (NOT formalized in Lean):** `no_1extendible_TR2` yielding `smallRowMoves κ (smallRecord κ) (oneExtSeries κ p) = ∅` (`OneExtendibleCliff.lean:1640`); preservation of `S*(κ, p)` implying `Pass (oneExtSeries κ p) t` (`hPresImpliesPass`); existence of finite-prefix witnesses $q_{M_N}$ under `1-ext(κ) + TR(κ)` (`LW-365`, `hXWitness`); minimality of $x_N$ (`hXMin`); and `cf(κ) > ω` (`ClosedRank κ`, `hCofGtOmega`).

## End-to-End First-Order `ZF` Closure (`OneExtendibleSingleSeqCliff.lean`)
Every set-theoretic hypothesis listed above—including **pure-`ZF` zero-choice full regularity of `κ`** (`Bk.oneExtendible_regular`: $\forall a \in \kappa,\, \forall g : a \to \kappa,\, p(g) = g \land \bigcup_{i \in a} g(i) \in \kappa$), `smallRowMoves κ (smallRecord κ) (oneExtSeries κ p) = ∅` (`Bk.oneExtendible_smallRowMoves_empty`), the downward refutations `¬ (OneExtendible κ ∧ CountableKWPass κ)` and `¬ ODpTR2Minus κ p`, strict sub-`κ` ceiling `prefixLeastMoveSup κ p ∈ κ` ($x_\infty < \kappa$), and empty bounded-witness intersection $\bigcap_{N \in \omega^V} \mathcal{W}_N = \emptyset$—is now **100% formalized and `leanchecker --fresh`-verified across every first-order model `m : Bk.ModelsZFAxioms V` of `ZF`** in [`OneExtendibleSingleSeqCliff.lean`](../../../lean/extendible_cliff/OneExtendibleSingleSeqCliff.lean).

