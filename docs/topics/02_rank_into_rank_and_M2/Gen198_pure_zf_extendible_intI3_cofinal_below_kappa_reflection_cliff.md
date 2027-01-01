# Gen-198 (`LW-602`): Pure-`ZF` Cofinal Below-`κ` Reflection of `IntI3` & Double-Critical-Point `V_μ ≺ V_μ` Self-Embeddings via `ChoicelessExtendible κ`

- **Wave / Phase**: Wave 88 Gen-198 (Track XXVI SEAL — Path 3 Below-`κ` Reflection)
- **Lean 4 Module**: `lean/extendible_cliff/ExtendibleIntI3CofinalBelowKappaReflectionCliff.lean` (`979` lines, 39th `extendible_cliff/` module)
- **Kernel Verification**: `lean -DwarningAsError=true` PASS; `leanchecker --fresh` PASS; `8/8` exported theorems (`4` `Bk.*` + `4` `Bk.ModelsZFAxioms.*` lifts) strictly within `[propext, Classical.choice, Quot.sound]`, zero `AC`/`DC`/`WO`/`sorry`.

## Core Proved Pure-`ZF` Results (100% `ESCAPED-ZFC`, Strictly Above `ZFC + I_0(λ)`)
1. `extendible_intI3_reflects_intI3_cofinally_below_kappa`: proves for every `α ∈ κ`, there exists `ξ ∈ κ` (`α ∈ ξ`, `ClosedRank ξ`) admitting an internal elementary self-embedding `IsIntElem (vRank ξ) q₀` (`CriticalAt q₀ c₁`, `c₁ ∈ ξ`).
2. `extendible_intI3_reflects_double_crit_rank_emb_cofinally_below_kappa`: reflects the full double-critical-point `V_μ ≺ V_μ` self-embedding (`c₀ < ξ < γ < μ`, `app e ξ = ξ`) cofinally below `κ` via `IsSelfLiftPoolM` + `isOmegaRegM` reflection.
3. `no_least_intI3_is_extendible` (`⊢ False`) & `no_least_double_crit_rank_emb_base_is_extendible_intI3` (`⊢ False`): refutes `κ` being the least `IntI3` cardinal or least double-critical-point rank-embedding base in pure `ZF`.
