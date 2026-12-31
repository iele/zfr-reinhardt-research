# Wave 37 Gen-63 — Track 2 Research Note (`LW-198`, 100th Original Zero-Axiom Module Milestone!)

**Title:** Range-vs.-Corona Separation Theorem Inside `M_2 = L(V_{λ+3})[P_0]` (`R_0 ∈ U_{ℓ, κ_0}` vs. `C_0 ∈ U_{ℓ, S_*}`), Strict Incomparability of `R_0` and `ℓ(R_0)`, Universal Non-Commutativity `ℓ_1 ∘ ℓ_2 ≠ ℓ_2 ∘ ℓ_1`, Equal-Power Separation `ℓ_1^m ≠ ℓ_2^m`, & Mutual Cross-Range Omission in `F_3(k_0^m)`  
**Lean 4 Artifact:** `./Gen63Track2Cores.lean` (`namespace Wave37Gen63`, zero imports, zero axioms)  
**Verification:** `lean -DwarningAsError=true` (exit 0), `Lean.collectAxioms` (`TOTAL=18 BAD=0`, all `[]`), `leanchecker Gen63Track2Cores` (exit 0)

---

## 1. Range-vs.-Corona Separation (`R_0 ∈ U_{ℓ, κ_0}` vs. `C_0 ∈ U_{ℓ, S_*}`)

Because `k_0 : V_{λ+2} → V_{λ+2}` is flat-coded by `Γ_{k_0} ∈ V_{λ+3}`, both its pointwise range `R_0 := k_0[V_{λ+2}]` and its non-range corona `C_0 := V_{λ+2} \ R_0` are single elements of `V_{λ+3} = P(V_{λ+2})`.

For **every** fiber lift `ℓ ∈ F_3(k_0)`:
- **Normal measure concentrates inside `R_0`:** `κ_0 ∉ R_0`, yet `k_1^{(ℓ)}(κ_0) = κ_0`, so `κ_0 ∈ k_1^{(ℓ)}[V_{λ+2}] = ℓ(R_0)`, i.e., `R_0 ∈ U_{ℓ, κ_0}`.
- **Master supercompact measure concentrates outside `R_0` on `C_0`:** `S_*` omits `[κ_0, κ_1)` and contains `κ_1`, whereas any `k_1^{(ℓ)}(w)` whose preimage `w` omits `[κ_0, κ_1)` must omit `[κ_0, κ_2)`. Hence `S_* ∉ ℓ(R_0)`, i.e., `C_0 ∈ U_{ℓ, S_*}`.
- **Strict incomparability:** `κ_0 ∈ ℓ(R_0) \ R_0` and `k_0(a_0) ∈ R_0 \ ℓ(R_0)` for every non-range `a_0 ∉ R_0`.

---

## 2. Composite Semigroup Rigidity on `F_3(k_0)`

Applying 4-line pointwise cross-range collision rigidity (`ℓ_1(X) = ℓ_2(Y) → X = Y`) to composites in `F_3(k_0^m)` gives startlingly strong global algebraic laws:

- **Universal non-commutativity:** If `ℓ_1(X_0) ≠ ℓ_2(X_0)`, then `ℓ_1(ℓ_2(X_0)) ≠ ℓ_2(ℓ_1(X_0))` (`ℓ_1 ∘ ℓ_2 ≠ ℓ_2 ∘ ℓ_1`).
- **Distinct squares & all higher powers:** `ℓ_1^{m+1}(X_0) ≠ ℓ_2^{m+1}(X_0)` for every `m : Nat`!
- **Universal innermost-factor uniqueness (right cancellation):** For any `W_1, W_2 ∈ F_3(k_0^m)` and `ℓ_1, ℓ_2 ∈ F_3(k_0)`, `W_1 ∘ ℓ_1 = W_2 ∘ ℓ_2 → ℓ_1 = ℓ_2`.
- **Mutual cross-range omission at every degree:** `ℓ_1^{n+1}(X_0) ∉ ran(ℓ_2^{n+1})` for all `n : Nat`, and `ℓ_1(ℓ_2(X_0)) ∉ ran(ℓ_2 ∘ ℓ_1)`.

---

## 3. Summary of the 8 Pure-`ZF` Zero-Axiom Theorems

All 8 theorems are formalized inside `namespace Wave37Gen63` in `Gen63Track2Cores.lean` using only `t2_`-prefixed helpers:

| # | Theorem | Core Content |
|---|---------|--------------|
| 1 | `critical_point_kappa0_lies_in_corona_C0_yet_belongs_to_ell_R0_for_every_lift` | `κ_0 ∉ R_0` yet `κ_0 ∈ ℓ(R_0)`. |
| 2 | `master_supercompact_seed_S_star_is_strictly_omitted_from_range_of_k1_ell` | 6-line proof that `¬ ∃ w : V2, k_1^{(ℓ)}(w) = S_*`. |
| 3 | `corona_C0_separates_master_supercompact_measure_from_normal_measure_across_all_lifts` | `R_0 ∈ U_{ℓ, κ_0}` while `C_0 ∈ U_{ℓ, S_*}` for every `ℓ ∈ F_3(k_0)`. |
| 4 | `nonrange_image_k0_a0_is_omitted_from_ell_R0_for_every_lift_and_every_nonrange_a0` | `k_0(a_0) ∈ R_0 \ ℓ(R_0)`, proving `R_0` and `ℓ(R_0)` are strictly incomparable under `⊆`. |
| 5 | `composition_of_any_two_fiber_lifts_lies_in_second_power_fiber_F3_k0_squared` | All four composites `ℓ_i ∘ ℓ_j` lie in `F_3(k_0^2)`. |
| 6 | `distinct_lifts_generate_four_cross_range_constrained_composites_in_F3_k0_squared` | `ℓ_1 X_0 ≠ ℓ_2 X_0` implies `ℓ_1^2 X_0 ≠ ℓ_1(ℓ_2 X_0)`, `ℓ_2(ℓ_1 X_0) ≠ ℓ_2^2 X_0`, `ℓ_1^2 X_0 ≠ ℓ_2^2 X_0`, and `ℓ_1(ℓ_2 X_0) ≠ ℓ_2(ℓ_1 X_0)`. |
| 7 | `free_semigroup_word_injectivity_on_fiber_F3_k0_under_composition` | `ℓ_1^{m+1} X_0 ≠ ℓ_2^{m+1} X_0` for all `m : Nat` and right-cancellation `W_1 ∘ ℓ_1 = W_2 ∘ ℓ_2 → ℓ_1 = ℓ_2`. |
| 8 | `mutual_cross_range_omission_of_all_equal_degree_powers_and_commutators_in_F3_k0_power_m` | `ℓ_1^{n+1}(X_0) ∉ ran(ℓ_2^{n+1})` for all `n : Nat`, and `ℓ_1(ℓ_2(X_0)) ∉ ran(ℓ_2 ∘ ℓ_1)`. |

---

## 4. Verification Log

- **Compile:** `/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o Gen63Track2Cores.olean Gen63Track2Cores.lean` → exit 0, no warnings/errors.
- **Axiom Audit (`map₁` + `map₂`):** `Lean.collectAxioms` over all 18 `Wave37Gen63.*` constants → `TOTAL=18 BAD=0` (every constant reports `[]`).
- **Kernel Check:** `PATH=/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH LEAN_PATH=$(pwd) /home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker Gen63Track2Cores` → exit 0.
- **Hygiene Grep:** Zero code occurrences of any forbidden token.
