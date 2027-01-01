# Wave 51 Gen-156 (`LW-478`, Role C — Zero-Axiom Prewellorder Rank-Uniqueness & Fixed-`κ` Recovery Kernel): Mostowski-Free Onto Ordinal Map Uniqueness, Amenable Subset Recovery, & Sub-`Θ` Seed-Cover Refutation

- **Release:** `v2.51.0-gen156`
- **Standalone Zero-Axiom Module:** [`lean/standalone_cores/Wave51Gen156Cores.lean`](../../../lean/standalone_cores/Wave51Gen156Cores.lean) (`Wave51Gen156T3`, **166th standalone zero-axiom core**; `lean -DwarningAsError=true` PASS, **100% strictly `[]` zero axioms** across `map₁` & `map₂`, `leanchecker Wave51Gen156Cores` PASS)

## 1. Constructive Zero-Axiom Theorems Formalized in `Wave51Gen156T3`

1. **Mostowski-Free Uniqueness of Onto Ordinal Rank Surjections (`t3_IsOntoOrdMap`, `t3_onto_ord_map_unique`):**
   Proves constructively with zero axioms (`[]`) that any two onto ordinal rank maps `π₁ : Z ↠ [0, γ₁)` and `π₂ : Z ↠ [0, γ₂)` inducing the exact same prewellorder `R(x, y) ↔ π(x) ≤ π(y)` on `Z` satisfy `γ₁ = γ₂` and `∀ x : Z, π₁ x = π₂ x` (standalone twin of `Bk.isOntoOrdMap_unique`).
2. **Amenable Fixed-`κ` Subset Recovery (`t3_amenable_fixed_kappa_recovery`):**
   Proves Boolean trace recovery `r(κ) = κ ∧ r(A) = r(κ) ∩ p(A) ∧ κ ∩ p(A) = A → r(A) = A` (standalone twin of `Bk.oneExtendible_trAmenable_fixed_kappa_recovers_subset`).
3. **Sub-`Θ` Seed-Cover Refutation & Master Synthesis (`t3_sub_theta_seed_cover_false`, `t3_sub_theta_rank_escape_master_kernel`):**
   Bundles onto ordinal rank uniqueness, amenable fixed-`κ` subset recovery, and the strict ordinal ceiling contradiction (`⊢ False`).
