# Gen-189 (`LW-575`): Pure-`ZF` `Extendible(κ) + IsIntElem(V_κ, q)` Double-Critical-Tower & `ketonenSup κ` Rigidity Cliff

- **Wave / Phase**: Wave 79 Gen-189 (Track XVII SEAL — **Deepening #1 Top-of-Hierarchy Target `Extendible(κ) + IsIntElem(V_κ, q)`**)
- **Lean 4 Module**: `lean/extendible_cliff/ExtendibleIntI3DoubleTowerAndKetonenSupCliff.lean` (`1,081` lines, 30th `extendible_cliff/` module)
- **Kernel Verification**: `lean -DwarningAsError=true` PASS; `leanchecker --fresh` PASS; `14/14` audited declarations (`7` core + `7` `Bk.ModelsZFAxioms.*` lifts) strictly within `[propext, Classical.choice, Quot.sound]`, zero `AC`/`DC`/`WO`/`sorry`.

## Core Proved Pure-`ZF` Results (100% `ESCAPED-ZFC`, Strictly Above `ZFC + I_0(λ)`)
1. `oneExtendible_r0_fixes_ketonenSup` & `extendible_intI3_r0_fixes_ketonenSup`: proves unconditionally that `r₀ : V_H ≺ V_H` fixes both `kRank κ κ` and `ketonenSup κ` (`app r₀ (ketonenSup κ) = ketonenSup κ`), and generates **two strictly ascending, disjoint `ω`-towers**:
   - **Lower Tower (`< κ`)**: `iterApp r₀ n c₀ ∈ κ` strictly ascending for all `n : Nat`.
   - **Upper Tower (`∈ (κ, ketonenSup κ)`)**: `κ ∈ iterApp r₀ n γ ∈ ketonenSup κ` strictly ascending for all `n : Nat`.
2. `extendible_intI3_forces_two_disjoint_crit_sup_limits`: defines pure-`ZF` suprema `lam0 := sup_n (iterApp r₀ n c₀)` and `lam1 := sup_n (iterApp r₀ n γ)` via `omegaRec`, proving `lam0 ⊆ κ < lam1 ⊆ ketonenSup κ`, both are limit ordinals fixed by `r₀`, and `r₀` restricts to nontrivial elementary self-embeddings on **both** `V_{lam0}` and `V_{lam1}`.
3. Pure-`ZF` Local Contradictions (`⊢ False`):
   - `no_r0_fixed_ord_in_upper_tower_interval`: `r₀` fixes NO ordinal in `[γ, lam1)` (`⊢ False`).
   - `no_extendible_intI3_with_r0_fixed_param_defining_upper_tower`: no `r₀`-fixed parameter `p ∈ V_H` can uniquely define any ordinal `α ∈ [γ, lam1)` (`⊢ False`).
   - `no_extendible_intI3_with_r0_fixed_nonempty_subset_of_upper_tower_interval` & `no_extendible_intI3_with_finite_upper_tower_orbit`: no nonempty `r₀`-fixed subset `S ∈ V_H` of `[γ, lam1)` can exist (`⊢ False`).
