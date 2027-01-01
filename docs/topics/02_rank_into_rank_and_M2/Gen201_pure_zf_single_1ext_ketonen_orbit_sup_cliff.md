# Gen-201 (`LW-611`): Single `1-ext(κ, H, p)` Witness Ketonen-Rank Orbit Supremum `σ_O` Rigidity & No-`r₀`-Fixed Cofinal Sequence Cliff

- **Wave / Phase**: Wave 91 Gen-201 (Track XXIX SEAL — **Dropping Full `ChoicelessExtendible` Down to a Single `1-ext(κ, H, p)` Witness!**)
- **Lean 4 Module**: `lean/extendible_cliff/OneExtendibleTRKetonenOrbitSupCliff.lean` (`937` lines, 42nd `extendible_cliff/` module)
- **Kernel Verification**: `lean -DwarningAsError=true` PASS; `leanchecker --fresh` PASS; `10/10` exported theorems (`5` `Bk.*` + `5` `Bk.ModelsZFAxioms.*` lifts) strictly within `[propext, Classical.choice, Quot.sound]`, zero `AC`/`DC`/`WO`/`ChoicelessExtendible`/`sorry`.

## Core Proved Pure-`ZF` Results (100% `ESCAPED-ZFC`, Single `1-ext(κ, H, p)` Witness Only!)
1. `oneExtendible_intI3_kRank_orbit_shift_and_sup_fixed`: for a single `1-ext(κ, H, p)` witness + `IsIntElem (vRank κ) q`, defines `ρ n := app (kRank κ κ) (app uSeq n)` and `σ_O := un (repl (omega V) ρ)`, proving `Ord σ_O`, `σ_O ⊆ ketonenSup κ`, `σ_O ∈ H`, `app r₀ (ρ n) = ρ (succ n)`, `app r₀ σ_O = σ_O`, and `σ_O` is a limit ordinal.
2. `no_1extendible_intI3_r0_fixed_ord_in_ketonen_orbit_interval` (`⊢ False`): proves `r₀` fixes NO ordinal in `[ρ ∅, σ_O)`.
3. `no_1extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_ketonen_orbit_sup` (`⊢ False`), `no_1extendible_intI3_with_r0_fixed_param_defining_ord_in_ketonen_orbit_interval` (`⊢ False`), & `no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_ketonen_orbit_interval` (`⊢ False`): refutes any `r₀`-fixed cofinal `ω`-sequence in `σ_O`, any `r₀`-fixed parameter defining an ordinal in `[ρ ∅, σ_O)`, and any nonempty `r₀`-fixed subset of `[ρ ∅, σ_O)`.
