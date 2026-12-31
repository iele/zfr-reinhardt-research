# Wave 37 Gen-62 — Track 2 Research Note (`LW-195`)

**Title:** Iterated Internal Laver Tower `Γ_n^{(ℓ)} := ℓ^n(Γ_{k_0}) ∈ V_{λ+3}` Inside `M_2 = L(V_{λ+3})[P_0]`: Stepwise Intertwining, Strict Critical-Point Climb `κ_n → λ`, Universal `I_1`-Independence Across `ω`, Tower Isotropy Filtration `≡_N`, & First-Divergence Cross-Range Omission  
**Lean 4 Artifact:** `./Gen62Track2Cores.lean` (`namespace Wave37Gen62`, zero imports, zero axioms)  
**Verification:** `lean -DwarningAsError=true` (exit 0), `Lean.collectAxioms` (`TOTAL=24 BAD=0`, all `[]`), `leanchecker Gen62Track2Cores` (exit 0), `HYGIENE=CLEAN`

---

## 1. The Iterated Internal Laver Tower Inside `M_2`

Iterating internal Laver self-application along `Γ_n^{(ℓ)} := ℓ^n(Γ_{k_0}) ∈ V_{λ+3}` produces, for every lift `ℓ ∈ F_3(k_0)`, an infinite sequence of internal embeddings `k_n^{(ℓ)} : V_{λ+2} → V_{λ+2}` satisfying:

- **Stepwise intertwining:** `k_{n+1}^{(ℓ)}(k_0(a)) = k_0(k_n^{(ℓ)}(a))` for all `n < ω`, `a ∈ V_{λ+2}`.
- **Power agreement:** `k_n^{(ℓ)}(k_0^n(a)) = k_0^{n+1}(a)` for all `n < ω`, `a ∈ V_{λ+2}` (completely independent of `ℓ`).
- **Strict critical-point climb:** `k_n^{(ℓ)}` has critical point `κ_n = k_0^n(κ_0)`, so `n ↦ Γ_n^{(ℓ)}` injects `ω` into `V_{λ+3}`.
- **Universal `I_1`-independence:** Across all `n < ω`, every lift agrees on `V_{λ+1}` via `k_0^n(g_0)`.
- **Descending isotropy filtration:** `≡_N` filters `F_3(k_0)` by agreement on `Γ_0, …, Γ_N`, and any first divergence at stage `N + 1` occurs strictly outside `k_0^{N+1}[V_{λ+2}]` and triggers mutual cross-range omission between `ℓ_1` and `ℓ_2`.

---

## 2. Summary of the 8 Pure-`ZF` Zero-Axiom Theorems

All 8 theorems are formalized inside `namespace Wave37Gen62` in `Gen62Track2Cores.lean` using only `t2_`-prefixed helpers:

| # | Theorem | Core Content |
|---|---------|--------------|
| 1 | `stepwise_intertwining_along_internal_laver_orbit_commutes_with_k0` | `k_{n+1}^{(ℓ)}(k_0(a)) = k_0(k_n^{(ℓ)}(a))` for all `n : Nat`, `a : V2`. |
| 2 | `nth_internal_laver_embedding_agrees_with_k0_power_n_plus_1_on_k0_power_n_range` | By `Nat` induction: `k_n^{(ℓ)}(k_0^n(a)) = k_0^{n+1}(a)` for all `n : Nat`, `a : V2`. |
| 3 | `internal_laver_orbit_critical_points_climb_strictly_along_kappa_n_making_orbit_injective` | For all `n1 < n2`, `k_{n2}` fixes `κ_{n1}` while `k_{n1}` moves it, giving `k_{n1} ≠ k_{n2}` and `Γ_{n1}^{(ℓ)} ≠ Γ_{n2}^{(ℓ)}`. |
| 4 | `all_fiber_lifts_induce_identical_I1_restrictions_across_entire_omega_laver_tower` | For all `n : Nat` and `x ∈ V_{λ+1}`, `k_n^{(ℓ_1)}(x) = k_n^{(ℓ_2)}(x)` via `k_0^n(g_0)`. |
| 5 | `laver_tower_isotropy_filtration_is_descending_equivalence_hierarchy_on_F3_k0` | `t2_equivTower Gamma_k0 N` is reflexive, symmetric, transitive, and descending (`≡_{N+1} → ≡_N`). |
| 6 | `first_divergence_stage_on_laver_tower_triggers_mutual_cross_range_omission_and_full_V2_cocycle` | Agreement through stage `N` and divergence at `N + 1` force `Γ_{N+1}^{(ℓ_1)} ∉ ran(ℓ_2)` and `Γ_{N+1}^{(ℓ_2)} ∉ ran(ℓ_1)`. |
| 7 | `first_divergence_on_laver_tower_must_occur_outside_k0_power_N_plus_1_range` | Any witness `u_0` with `k_{N+1}^{(ℓ_1)}(u_0) ≠ k_{N+1}^{(ℓ_2)}(u_0)` lies strictly outside `k_0^{N+1}[V_{λ+2}]`. |
| 8 | `omega_tower_agreement_collapses_entire_iterated_laver_definable_algebra_into_agreed_algebra` | Full `ω`-tower agreement forces every 0-definable `defFrom φ p Γ_n^{(ℓ_1)}` into `A(ℓ_1, ℓ_2)`. |

---

## 3. Verification Log

- **Compile:** `/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o Gen62Track2Cores.olean Gen62Track2Cores.lean` → exit 0, no warnings/errors.
- **Axiom Audit (`map₁` + `map₂`):** `Lean.collectAxioms` over all 24 `Wave37Gen62.*` constants → `TOTAL=24 BAD=0` (every constant reports `[]`).
- **Kernel Check:** `PATH=/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH LEAN_PATH=$(pwd) /home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker Gen62Track2Cores` → exit 0.
- **Hygiene Grep:** `HYGIENE=CLEAN`.
