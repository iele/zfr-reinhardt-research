# Gen-193 (`LW-587`): Pure-`ZF` `Extendible(κ) + IsIntElem(V_κ, q)` `V_{ketonenSup κ} ≺ V_{ketonenSup κ}`, Tail-Normal Ultrafilter `U_γ`, & `r₀`-Fixed Least-Measure Dichotomy Cliff

- **Wave / Phase**: Wave 83 Gen-193 (Track XXI SEAL — **Deepening #1 Top-of-Hierarchy Target `Extendible(κ) + IsIntElem(V_κ, q)`**)
- **Lean 4 Module**: `lean/extendible_cliff/ExtendibleIntI3KetonenSupElemAndTailNormalUltrafilterCliff.lean` (`1,013` lines, 34th `extendible_cliff/` module)
- **Kernel Verification**: `lean -DwarningAsError=true` PASS; `leanchecker --fresh` PASS; `10/10` exported theorems (`5` `Bk.*` + `5` `Bk.ModelsZFAxioms.*` lifts) strictly within `[propext, Classical.choice, Quot.sound]`, zero `AC`/`DC`/`WO`/`sorry`.

## Core Proved Pure-`ZF` Results (100% `ESCAPED-ZFC`, Strictly Above `ZFC + I_0(λ)`)
1. `extendible_intI3_forces_VketonenSup_elem`: proves unconditionally that `r₀` restricts to a nontrivial elementary self-embedding **`V_{ketonenSup κ} ≺ V_{ketonenSup κ}`** fixing `κ` (and `λ₁` when `λ₁ ∈ ketonenSup κ`), with lower critical point `c₀ < κ` and upper critical point `γ ∈ (κ, ketonenSup κ)`.
2. `tailNormalU_is_tail_normal_ultrafilter` & `extendible_intI3_forces_tail_normal_ultrafilter_on_gamma`: constructs `U_γ := sep (pow γ) (fun X => γ ∈ app r₀ X) ∈ V_{λ₁+1}`, proving in pure `ZF` that `U_γ` is a **non-principal ultrafilter on `γ`** satisfying the **Pure-`ZF` Tail-Normality Dichotomy on `(κ, γ)`** (for every regressive `f : γ → γ`, either `{ξ | f ξ ⊆ κ} ∈ U_γ` or `∃ α₀ ∈ (κ, γ), {ξ | f ξ = α₀} ∈ U_γ`).
3. `no_extendible_intI3_with_r0_fixed_ultrafilter_least_measure_in_upper_interval` (`⊢ False`) & `r0_fixed_ultrafilter_on_lam1_dichotomy`: refutes any `r₀`-fixed `U ⊆ P(λ₁)` whose least-measure ordinal `β₀ ∈ λ₁` lies in `[γ, λ₁)` (`⊢ False`), forcing every `r₀`-fixed `U ⊆ P(λ₁)` to either concentrate below `γ` or be completely unbounded in `λ₁`.
