# Wave 53 Gen-163 (Role A / `LW-497`, Campaign 2 Phase 4 Unsealed Frontier): Single-Formula `InternalOneExtWitness` Pool, Parameter-Free Lexicographic Seed Tree, Unconditional Empty-Intersection Branch Theorem (`⋂_n W_n = ∅`), and `ZF + DC_ω` Cross-Witness `s`-Fixed `KW`-Splicing

- **Modules:** [`lean/extendible_cliff/OneExtendibleLexSeedEmptyIntersection.lean`](../../../lean/extendible_cliff/OneExtendibleLexSeedEmptyIntersection.lean) (`1,927` lines, **21st `extendible_cliff/` End-to-End First-Order `ZF` Module & `256th` Total Lean 4 Module**, **68-module `leanchecker --fresh` PASS**, `21/21` public targets clean) + [`lean/standalone_cores/Wave53Gen163Cores.lean`](../../../lean/standalone_cores/Wave53Gen163Cores.lean) (`Wave53Gen163T1`, strictly zero axioms `[]`, `leanchecker` PASS)
- **Research Scope:** Brand-new frontier investigation above `1-ext(κ)` (zero overlap with `v1.0.0` prose notes or `BANNED-01`..`87`), testing whether canonicalizing 1-extendible seeds via a **parameter-free lexicographic-minimum witness tree** eliminates non-`OD` parameter escape when `κ` admits two 1-extendible targets `H₀ < H₁` (`TwoTargetOneExtendible κ`, a fortiori `ArbHighOneExtendible κ` or extendibility).

## 1. Bypassing Tarski Undefinability: `InternalOneExtWitness` & `internalOneExtPool`

In `Bk`, full metatheoretic `ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p` quantifies over `∀ φ : Formula (Fin k)` in `Type` and cannot be passed directly to first-order `ZF` Separation (`96th Audit LW-498`). We isolate the exact finite first-order `DP`-definable bundle required by the Ketonen–`smallRecord` contradiction:

1. **`InternalOneExtWitness κ H₀ p` & `internalOneExtPool κ H₀` (`InternalOneExtWitness_df`, `internalOneExtPool_df`):**
   Packages `p ∈ funcs (vRank (succ κ)) (vRank (succ H₀))`, `app p κ = H₀`, `∀ x ∈ vRank κ, app p x = x`, `∀ y ∈ H₀, trace p κ y ∈ KW κ κ`, and `SmallRowGood` / `movedSet` / `< κ` pushforward along `r := app p t`.
2. **Completeness & Refutation Sufficiency (`elemEmb_imp_internalOneExtWitness`, `internalOneExtWitness_smallRowMoves_empty`, `internalOneExtPool_mem_vRank_of_in`):**
   - Every genuine metatheoretic `ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p` with `CriticalAt p κ` lies in `internalOneExtPool κ H₀ ∈ vRank (succ⁵ H₀) ⊆ vRank H₁`.
   - `InternalOneExtWitness κ H₀ p` **already forces** `smallRowMoves κ (smallRecord κ) (oneExtSeries κ p) = ∅` in pure `ZF` (`ModelsZFAxioms.internalOneExtWitness_smallRowMoves_empty`).

## 2. Parameter-Free Lexicographic Seed Tree & Uniform Single-Map `I_3` Stabilization

From `(κ, H₀)` alone in pure `ZF` (**zero Choice**, **zero subset parameter `A ⊆ V_κ`**), define via `omegaRec` (`lexTree κ H₀`):
$$W_0 := \mathrm{internalOneExtPool}(\kappa, H_0), \quad \beta^*_0 := \kappa, \quad \beta^*_{n+1} := \mathrm{first}\{b_{n+1}(p) : p \in W_n\} \in H_0, \quad W_{n+1} := \{p \in W_n : b_{n+1}(p) = \beta^*_{n+1}\}.$$

- **Key Observation (`IsLexPairStepM`):** Because every `p ∈ W_n` already agrees with `β^*_n` at index `n` (`lexWitnessPool_seed_agree`), the `(n+1)`-st seed `b_{n+1}(p)` on `W_n` equals `(kRank κ κ)(trace p κ β^*_n)` — eliminating `n` and `omegaRec` completely from the one-step transition!
- **`twoTargetOneExtendible_i3_uniform_lexTree_stabilizer`:** Given `(κ, H₀, p₀)` and `(κ, H₁, p₁)` (`H₀ ∈ H₁`) and **one single** `q : V_κ ≺ V_κ` with `crit(q) = c ∈ κ` (`FirstOrderTR0 κ`!), pushing `InternalPoolMapM` and `LexPairStepMapM` along `qFixedCuts κ q` (`selfLiftFixed_lexPool_and_step_hom`) and `p₁` produces **one single finite `N ∈ ω^V`** such that `q_N := selfLiftFixed κ q N` and `s := app p₁ q_N` satisfy:
  1. `∀ n ∈ ω^V, app s (lexWitnessPool κ H₀ n) = lexWitnessPool κ H₀ n ∧ app s (lexSeed κ H₀ n) = lexSeed κ H₀ n`;
  2. For **every** `n ∈ ω^V`, **every** `p ∈ W_{n+1}`, and **every** `i ∈ succ n`, `fixed_of_rank_eq` forces `app s (D_i(p)) = D_i(p)`, and combining `pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa` with `flipSet_symDiff_eq_movedSet_selfLiftFixed` forces `movedSet q_N κ ∉ D_i(p)`!

## 3. Unconditional Empty-Intersection Branch Theorem & `ZF + DC_ω` Cross-Witness `KW`-Splicing

1. **`twoTargetOneExtendible_i3_lexWitnessPool_inter_empty` (`ModelsZFAxioms.twoTargetOneExtendible_i3_lexWitnessPool_inter_empty`, Pure `ZF`, Zero Choice):**
   Under `TwoTargetOneExtendible κ` + `∃ q : V_κ ≺ V_κ (crit < κ)`:
   - Every finite level is inhabited (`∀ n ∈ ω^V, W_n ≠ ∅`),
   - **`⋂_{n ∈ ω^V} W_n = ∅` unconditionally** (`¬ ∃ p, ∀ n ∈ ω^V, p ∈ W_n`),
   - **No metatheoretic 1-extendible witness `p : V_{κ+1} ≺ V_{H₀+1}` can attain `lexSeed κ H₀`**, and
   - **Strict infinite branching**: `∀ n ∈ ω^V, ¬ ∀ m ∈ ω^V, n ∈ m → W_n ⊆ W_m` (no finite level ever stabilizes).
2. **`twoTargetOneExtendible_i3_dcOmega_exists_sFixed_passing_kw_list` (`ModelsZFAxioms.twoTargetOneExtendible_i3_dcOmega_exists_sFixed_passing_kw_list`, `ZF + DC_ω`):**
   Under `DependentChoiceOmega V`, diagonal selection `u_n := D_n(p^{(n)})` (`p^{(n)} ∈ W_{n+1}`) constructs a genuine `ListAt κ u` (`∀ n ∈ ω^V, u_n ∈ KW κ κ`) satisfying **`app s u = u`**, **`Pass κ u q_N`**, `smallRowMoves κ (smallRecord κ) u ≠ ∅`, and **`app q_N (first (smallRowMoves κ (smallRecord κ) u)) = first (smallRowMoves κ (smallRecord κ) u)`** (`firstMove(u) < crit(q_N)`).
