# Wave 37 Gen-61 — Track 2 Research Note (`LW-192`)

**Title:** Internal Laver Self-Application `ℓ(Γ_{k_0})` Inside `M_2 = L(V_{λ+3})[P_0]`: Intertwining `(ℓ(k_0)) ∘ k_0 = k_0 ∘ k_0`, Universal `I_1`-Restriction Uniqueness, Evaluation Test Sets `H_{y_0}`, Cross-Range Omission, & Definable Subalgebra Collapse  
**Lean 4 Artifact:** `./Gen61Track2Cores.lean` (`namespace Wave37Gen61`, zero imports, zero axioms)  
**Verification:** `lean -DwarningAsError=true` (exit 0), `Lean.collectAxioms` (`TOTAL=11 BAD=0`, all `[]`), `leanchecker Gen61Track2Cores` (exit 0), `HYGIENE=CLEAN`

---

## 1. Internalizing Laver Self-Application Inside `M_2`

Because `k_0 : V_{λ+2} → V_{λ+2}` is flat-coded as a single point `Γ_{k_0} ∈ V_{λ+3} = P(V_{λ+2})`, every fiber lift `ℓ ∈ F_3(k_0)` acts directly on `Γ_{k_0}` to produce a second-step embedding `k_1^{(ℓ)} := ℓ(k_0) : V_{λ+2} → V_{λ+2}` coded by `ℓ(Γ_{k_0}) ∈ V_{λ+3}`.

This immediately yields:
- **Intertwining on `ran(k_0)`:** `k_1^{(ℓ)}(k_0(a)) = k_0(k_0(a))` for every `a ∈ V_{λ+2}`.
- **Critical-point shift:** `k_1^{(ℓ)}(κ_0) = κ_0` and `k_1^{(ℓ)}(κ_1) = k_0(κ_1) > κ_1`, so `k_1^{(ℓ)} ≠ k_0` and `ℓ(Γ_{k_0}) ≠ Γ_{k_0}`.
- **Universal `I_1`-uniqueness:** Because `g_0 := k_0 ↾ V_{λ+1} ∈ V_{λ+2}`, every `ℓ ∈ F_3(k_0)` restricts on `V_{λ+1}` to the exact same map `k_0(g_0)`. Thus `k_1^{(ℓ_1)}` and `k_1^{(ℓ_2)}` can only differ on the non-range corona `V_{λ+2} \ k_0[V_{λ+2}]`.

---

## 2. Summary of the 8 Pure-`ZF` Zero-Axiom Theorems

All 8 theorems are formalized inside `namespace Wave37Gen61` in `Gen61Track2Cores.lean` using only `t2_`-prefixed helpers:

| # | Theorem | Core Content |
|---|---------|--------------|
| 1 | `flat_graph_of_k0_lives_as_single_element_in_V_lambda_plus_3_and_encodes_k0_uniquely` | `boxPlus a b ∈ Γ_{k_0} ↔ b = k_0(a)` for all `a, b ∈ V_{λ+2}`. |
| 2 | `every_fiber_lift_acting_on_Gamma_k0_induces_intertwining_second_step_map_on_ran_k0` | Laver Intertwining Law: `k_1^{(ℓ)}(k_0(a)) = k_0(k_0(a))` for all `a ∈ V_{λ+2}`. |
| 3 | `induced_second_step_embedding_shifts_critical_point_from_kappa0_to_kappa1` | `k_1^{(ℓ)}` fixes `κ_0` and moves `κ_1`, forcing `k_1^{(ℓ)} ≠ k_0` and `ℓ(Γ_{k_0}) ≠ Γ_{k_0}`. |
| 4 | `all_fiber_lifts_induce_the_exact_same_I1_square_embedding_on_V_lambda_plus_1` | Universal `I_1`-restriction agreement: `k_1^{(ℓ_1)}(x) = k_1^{(ℓ_2)}(x)` for all `x ∈ V_{λ+1}`. |
| 5 | `two_lifts_agree_on_Gamma_k0_iff_their_induced_second_step_maps_agree_pointwise_on_V2` | `ℓ_1(Γ_{k_0}) = ℓ_2(Γ_{k_0}) ↔ ∀ u ∈ V_{λ+2}, k_1^{(ℓ_1)}(u) = k_1^{(ℓ_2)}(u)`. |
| 6 | `evaluation_test_sets_H_y0_link_second_step_corona_values_to_agreed_algebra` | `ℓ_1(Γ_{k_0}) = ℓ_2(Γ_{k_0}) → ∀ y_0 ∈ V_{λ+1}, H_{y_0} ∈ A(ℓ_1, ℓ_2)`, and contrapositively disagreement on any `H_{y_0}` forces `ℓ_1(Γ_{k_0}) ≠ ℓ_2(Γ_{k_0})`. |
| 7 | `divergent_second_step_graphs_are_mutually_omitted_from_opposite_lift_ranges_and_blow_up_to_full_V2_cocycle` | Any `u_0` with `k_1^{(ℓ_1)}(u_0) ≠ k_1^{(ℓ_2)}(u_0)` must be non-range, forces `ℓ_1(Γ_{k_0}) ≠ ℓ_2(Γ_{k_0})`, and makes `ℓ_1(Γ_{k_0}) ∉ ran(ℓ_2)` and `ℓ_2(Γ_{k_0}) ∉ ran(ℓ_1)`. |
| 8 | `subalgebra_definable_from_Gamma_k0_and_V2_parameters_collapses_into_agreed_algebra_when_Gamma_k0_agrees` | If `ℓ_1(Γ_{k_0}) = ℓ_2(Γ_{k_0})`, then every 0-definable `defFrom φ p Γ_{k_0}` lies in `A(ℓ_1, ℓ_2)`. |

---

## 3. Verification Log

- **Compile:** `/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o Gen61Track2Cores.olean Gen61Track2Cores.lean` → exit 0, no warnings/errors.
- **Axiom Audit (`map₁` + `map₂`):** `Lean.collectAxioms` over all 11 `Wave37Gen61.*` constants → `TOTAL=11 BAD=0` (every constant reports `[]`).
- **Kernel Check:** `PATH=/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH LEAN_PATH=$(pwd) /home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker Gen61Track2Cores` → exit 0.
- **Hygiene Grep:** `HYGIENE=CLEAN`.
