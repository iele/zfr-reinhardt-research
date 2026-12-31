# Wave 37 Gen-79 — Track 2 (`LW-246`, `v1.74.0-gen79`) Technical Note

## Module Summary
- **File**: `/working_dir/c_717e09858c812d97/Gen79Track2Cores.lean`
- **Namespace**: `Wave37Gen79`
- **Lines**: 747
- **Imports**: 0 (standalone)
- **Toolchain**: Lean `4.36.0` (`x86_64-unknown-linux-gnu`)
- **Axiom Hygiene**: `bad=0` across `env.constants.map₁` (`66372` entries) and `env.constants.map₂` (`0` entries); `222` declarations under `Wave37Gen79.*` all verified `[]` via `Lean.collectAxioms`.
- **Kernel Check**: `leanchecker Gen79Track2Cores` exited `0`.
- **Strict Rules**: `set_option genInjectivity false in` immediately above every `inductive`; no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, `Quot`, `sorry`, or multi-constructor wildcard matches (`| _, _ => ...`).

## Mathematical Architecture & 8 Public `t2_` Theorems

1. **Iterated Flat Sum-Pairing `V_{λ+2} × V_{λ+2} ↪ V_{λ+2}` & Free `ℕ`-Orbits on `LO(V_{λ+2}) ⊆ V_{λ+3}`**
   - **`t2_flat_sum_pairing_Vlambda2`**: Lifts tagged disjoint-sum coding `Bool × V_{λ+1} ↪ V_{λ+1}` (`tagL, tagR` injective with disjoint ranges) to an extensional injection `t2_flatPair : (V_{λ+2} × V_{λ+2}) ↪ V_{λ+2}` (`t2_ExtEq (S (A1, B1)) (S (A2, B2)) → t2_ExtEq A1 A2 ∧ t2_ExtEq B1 B2`), encoding strict linear orders on `V_{λ+2}` as single elements `R̃ ∈ V_{λ+3}`.
   - **`t2_free_nat_action_on_LO_Vlambda2`**: Using the `LW-225` cyclic `(q+1)`-tuple harmonic core `K_∞ ⊆ V_{λ+2}` (`n = m + (q + 1)` via `t2_NatLt_diff`), proves by contradiction against irreflexivity and transitivity that `∀ R ∈ LO(V_{λ+2}), ∀ m < n, ¬ t2_RelEq (ℓ^m(R)) (ℓ^n(R)) ∧ ℓ^m(R) ≠ ℓ^n(R)`.

2. **Constructive Move-to-Top `V_{λ+1} ↪ LO(V_{λ+1})` & Non-Well-Orderability in `M_2`**
   - **`t2_move_to_top_injection`**: Proves constructively (using `t2_DecEq X`) that `a ↦ t2_moveToTopRel R0 a` maps every `a : X` to a valid strict linear order and is injective up to `t2_RelEq`.
   - **`t2_M2_LO_Vlambda1_nonempty_dedekind_inf_non_WO`**: Combines Move-to-Top with `LW-237` (`OP(V_{λ+1})`, `¬WO(V_{λ+1})`, `ω ↪ V_{λ+1}`) to prove in `M_2` that `LO(V_{λ+1})` is simultaneously nonempty, Dedekind-infinite (`t2_M2_omega_inj_LO_Vlambda1 : ω ↪ LO(V_{λ+1})`), and strictly non-well-orderable (`t2_WOData LO_Vlam1 → t2_False`).
   - **`t2_M2_aleph_LO_Vlambda1_ge_aleph_Plam_gt_lamPlus`**: Proves `ℵ(P(λ)) ≤ ℵ(LO(V_{λ+1})) ∧ λ^+ < ℵ(P(λ)) ∧ λ^+ < ℵ(LO(V_{λ+1}))`.

3. **Zero-`DC` Aperiodic Post-`λ` & Post-`λ^+` Orbits Under `(ℓ̂_Ord)^n` on `Θ(V_{λ+1})`**
   - **`t2_lhat_iter_add_fixed`**: Iterates `LW-243` by `Nat.rec` to prove `∀ n, (ℓ̂_Ord)^n(ξ + β) = ξ + ℓ^n(β)` for every `ℓ̂_Ord`-fixed `ξ < Θ(V_{λ+1})` and `β < λ`.
   - **`t2_aperiodic_post_fixed_orbits_and_sup`**: Proves `(ℓ̂_Ord)^n(ξ + κ_0) = ξ + ℓ^n(κ_0) < ξ + λ`, strict monotonicity `∀ m < n, (ℓ̂_Ord)^m(ξ + κ_0) < (ℓ̂_Ord)^n(ξ + κ_0)`, and supremum `sup_n (ℓ̂_Ord)^n(ξ + κ_0) = ξ + λ`.
   - **`t2_no_positive_iterate_fixes_band`**: Proves in zero `DC` that no ordinal in `[ξ + κ_0, ξ + λ)` is fixed by any positive iterate `(ℓ̂_Ord)^{k+1}` (`k : Nat`), explicitly instantiated for both `ξ = λ` and `ξ = λ^+`.

## Verification Commands & Outputs
- Compile: `lean -DwarningAsError=true -o Gen79Track2Cores.olean Gen79Track2Cores.lean` -> exit `0` (no output).
- Audit: `Lean.collectAxioms` over `map₁` & `map₂` -> `AUDIT_SUMMARY: map1_total=66372 map2_total=0 wave37_checked=222 bad=0` -> exit `0`.
- Kernel check: `LEAN_PATH=".:$(lean --print-libdir)" leanchecker Gen79Track2Cores` -> exit `0`.
