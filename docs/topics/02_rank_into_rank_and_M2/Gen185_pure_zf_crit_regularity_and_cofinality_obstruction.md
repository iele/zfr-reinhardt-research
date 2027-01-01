# Gen-185 (`LW-563`): Pure-`ZF` Critical-Point Regularity & Cofinality Obstruction

- **Wave / Phase**: Wave 75 Gen-185 (Phase E, Track XIII SEAL)
- **Lean 4 Module**: `lean/first_order_zf/CofinalityPreservationAndSingularLimitCliff.lean` (`614` lines, 27th `first_order_zf/` module)
- **Kernel Verification**: `lean -DwarningAsError=true` PASS; `leanchecker --fresh` PASS; `9/9` lifted `Bk.ModelsZFAxioms.*` theorems strictly within `[propext, Classical.choice, Quot.sound]`, zero `AC`/`DC`/`WO`/`sorry`.

## Core Proved Pure-`ZF` Results
1. `crit_no_cofinal_map_from_below` (`⊢ False`) & `crit_no_surjection_from_below` (`⊢ False`): `κ = crit(j)` is regular and a cardinal for all `V_{λ+2}`-internal functions.
2. `j_fixed_fun_below_crit_bounded_below_crit`, `no_j_fixed_map_below_crit_hits_crit_interval` (`⊢ False`), `no_j_fixed_cofinal_map_from_below_crit_to_lam` (`⊢ False`): any `j`-fixed `f : α → λ` (`α < κ`) stays strictly below `κ`.
3. `elemEmb_app_fun_agrees_below_crit` & `no_shifted_fun_from_below_crit_hits_crit` (`⊢ False`).
