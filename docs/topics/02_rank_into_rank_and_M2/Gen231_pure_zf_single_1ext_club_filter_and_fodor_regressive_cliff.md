# Gen-231 (`LW-701`, Wave 121 Front A): Single `1-ext(κ, H, p)` Witness `dSeq`-Ultrafilter, No Stationary Splitting, & Fodor Regressive Function Cliff

- **Wave / Phase**: Wave 121 Front A (`Gen-231`, Track LIX — **3-Front Parallel Top-Down Blitz!**)
- **Lean 4 Module**: `lean/extendible_cliff/OneExtendibleTRClubFilterAndFodorRegressiveCliff.lean` (`555` lines, 72nd `extendible_cliff/` module)
- **Kernel Verification**: `lean -DwarningAsError=true` PASS; `leanchecker --fresh` PASS; `12/12` exported theorems (`6` `Bk.*` + `6` `Bk.ModelsZFAxioms.*` lifts) strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`.

## Core Proved Pure-`ZF` Results
1. `oneExtendible_intI3_r0_fixed_regressive_fn_at_dSeq0_propagates_on_dSeq` & `no_1extendible_intI3_with_r0_fixed_regressive_fn_fixing_base_val_separating_dSeq` (`⊢ False`): regressive propagation on `dSeq` and refutation of any `r₀`-fixed regressive function fixing its base value while separating two elements of `dSeq`.
2. `oneExtendible_intI3_r0_fixed_set_meeting_dSeq_contains_all_dSeq` & `oneExtendible_intI3_r0_fixed_dSeq_filter_intersection`: every `r₀`-fixed set meeting `Im(dSeq)` contains ALL of `Im(dSeq)`, and any two such sets have intersection containing ALL of `Im(dSeq)`.
3. `no_1extendible_intI3_with_r0_fixed_disjoint_sets_both_meeting_dSeq` (`⊢ False`) & `no_1extendible_intI3_with_r0_fixed_bipartition_of_dSeq_both_nonempty` (`⊢ False`): refutes any `r₀`-fixed stationary splitting of `Im(dSeq)`.
