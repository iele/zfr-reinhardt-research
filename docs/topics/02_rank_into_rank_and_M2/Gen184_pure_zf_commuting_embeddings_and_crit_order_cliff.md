# Gen-184 (`LW-560`): Pure-`ZF` Commuting Embeddings & Critical-Order Cliff

- **Wave / Phase**: Wave 74 Gen-184 (Phase E, Track XII SEAL)
- **Lean 4 Module**: `lean/first_order_zf/CommutingEmbeddingsAndCritOrderCliff.lean` (`575` lines, 26th `first_order_zf/` module)
- **Kernel Verification**: `lean -DwarningAsError=true` PASS; `leanchecker --fresh` PASS; `10/10` lifted `Bk.ModelsZFAxioms.*` theorems strictly within `[propext, Classical.choice, Quot.sound]`, zero `AC`/`DC`/`WO`/`sorry`.

## Core Proved Pure-`ZF` Results
1. `commuting_emb_fixes_natIter`, `no_commuting_emb_crit_on_crit_tower` (`⊢ False`), and `commuting_emb_preserves_crit_bands`: commuting embeddings `j, k` on `λ` with `κ_j ∈ κ_k` fix every `natIter j κ_j n` under `k`.
2. `j_fixed_emb_crit_fixed_by_j`, `no_j_fixed_emb_with_crit_in_crit_interval` (`⊢ False`), `no_j_fixed_emb_with_higher_or_equal_crit` (`⊢ False`), and `j_fixed_emb_crit_below_j_crit`: any `j`-fixed `k` on `λ` must have `κ_k ∈ κ_j`.
3. `natIter_strict_mono`, `no_periodic_elemEmb_on_crit` (`⊢ False`), and `no_finite_order_elemEmb_on_lam` (`⊢ False`): no nontrivial elementary embedding on `V_{λ+2}` has finite order on `λ`.
