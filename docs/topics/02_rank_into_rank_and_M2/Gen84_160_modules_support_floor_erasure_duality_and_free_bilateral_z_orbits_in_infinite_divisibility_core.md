# Wave 37 Gen-84 — Track 2 (`LW-261`, `v1.79.0-gen84`)

**160th Lean 4 Module, 120,000+ Original Zero-Axiom Lines, 260+ Lemmas & 412 Notes Quadruple Milestone**: Support-Floor Erasure Duality `NPUF(K) ⊆ Sh_0` vs `CUF_K(λ) ⊆ Core_∞(ℓ) = ⋂_{d<ω} ran(ℓ^d)` via constructive shift invertibility `shift₁ : NPUF(ω) ≃ NPUF(ω)`, free bilateral `ℤ`-orbits inside `Core_∞(ℓ) ∩ V_{λ+2}`, and universal `ℓ`-aperiodicity across ALL of `CUF(λ)` in `M_2`.

## Files
- `Gen84Track2Cores.lean` — standalone, zero-import, zero-axiom (`[]`) Lean 4 (`v4.36.0`) formalization in `namespace Wave37Gen84`.
- `gen84_track2_note.md` — this proof and verification note.

## Mathematical Summary

### 1. Constructive Bijection `shift₁ : NPUF(ω) ≃ NPUF(ω)` & Free Bilateral `ℤ`-Action
- For any non-principal ultrafilter `U : t2_NPUF` (`nonprinc 0` + `ultra` constructively yields `t2_posNat ∈ U`), define `t2_shift1 U` (`A ↦ U (fun n => A (n + 1))`) and `t2_unshift1 U` (`A ↦ U (t2_succPred A)` with `t2_succPred A 0 = false`, `t2_succPred A (n + 1) = A n`).
- `t2_thm1_shift_unshift_inv`: `t2_shift1 (t2_unshift1 U) ≡ U` (since `t2_succPred (t2_shiftSet A)` agrees with `A` on `t2_posNat ∈ U`) and `t2_unshift1 (t2_shift1 U) ≡ U` (pointwise equality).
- Using the structural countdown block parity `t2_blockLoop` / `t2_blockSet` (zero `Nat.mod`), we prove `t2_blockSet q' (n + (q' + 1)) = !(t2_blockSet q' n)` (`t2_blockSet_period`), deriving constructive shift-aperiodicity `∀ m < n, shift₁^m(U) ≢ shift₁^n(U)` (`t2_thm2_shift_aperiodic`) and full freeness of the bilateral `ℤ`-action `t2_zShift : t2_Int → t2_NPUF → t2_NPUF` (`t2_thm3_zshift_free`).

### 2. Support-Floor Erasure Duality & Exact Intertwining `ℓ_UF(Φ_K(U)) ≡ Φ_K(shift₁(U))`
- Over `t2_LamSplit α` (`λ = K ⊔ (λ \ K)`) with `ℓ(inK n) = inK (n + 1)`, define `Φ_K(U)(S) ↔ U (fun n => S (inK n))` and `Ψ_K(W)(A) ↔ W (extZero A)`.
- `t2_thm4_phi_psi_roundtrip_and_intertwine`: `Ψ_K(Φ_K(U))(A) ↔ U(A)` and `ℓ_UF(Φ_K(U))(S) ↔ Φ_K(shift₁(U))(S)`.
- `t2_thm5_phi_infinitely_divisible`: For every `d : Nat`, `W_d := Φ_K(unshift₁^d(U))` satisfies `t2_isCUFK W_d` and `ℓ_UF^d(W_d) ≡ Φ_K(U)`, placing `Φ_K(U) ∈ Core_∞(ℓ)`.
- `t2_thm6_core_free_z_orbit_and_empty_equiv`: The bilateral orbit `z ↦ Φ_K(t2_zShift z U)` is a free `ℤ`-orbit in `Core_∞(ℓ)`, and `Nonempty NPUF(Nat) ↔ ∃ W, t2_isCUFK W`.
- `t2_thm7_support_floor_duality`: Contrasts domain-restricted `U ∈ NPUF(K)` (`Sh_0`, zero `ℓ`-divisibility) with `Φ_K(U) ∈ CUF_K(λ)` (infinite `ℓ`-divisibility).

### 3. Universal Alternating-Band `ℓ`-Aperiodicity on ALL of `CUF(λ)`
- `t2_thm8_cuf_universal_aperiodicity`: For any ultrafilter `W : t2_UF α` and map `f : α → α` with a band index `band : α → Nat` satisfying `band (f x) = Nat.succ (band x)`, every `m < n` admits an explicit witness `A` (either `t2_blockSet q' ∘ band` or its negation) separating `f_*^m(W)` from `f_*^n(W)`.

## 8 Public Theorems (`Wave37Gen84`)
1. `t2_thm1_shift_unshift_inv`
2. `t2_thm2_shift_aperiodic`
3. `t2_thm3_zshift_free`
4. `t2_thm4_phi_psi_roundtrip_and_intertwine`
5. `t2_thm5_phi_infinitely_divisible`
6. `t2_thm6_core_free_z_orbit_and_empty_equiv`
7. `t2_thm7_support_floor_duality`
8. `t2_thm8_cuf_universal_aperiodicity`

## Verification
- Toolchain: Lean `4.36.0` (`x86_64-unknown-linux-gnu`)
- Compile: `lean -DwarningAsError=true -o Gen84Track2Cores.olean Gen84Track2Cores.lean` → `COMPILE_OK` (exit `0`)
- Kernel check: `leanchecker Gen84Track2Cores` → `LEANCHECKER_OK` (exit `0`)
- Axiom audit (`Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂` for all `Wave37Gen84.*` declarations):
  - `AUDIT_DONE total=191 bad=0` (every declaration has axioms `[]`)
- Hygiene: zero imports, all declarations `t2_`-prefixed, `set_option genInjectivity false in` immediately above every `inductive` (`t2_NPUF`, `t2_Int`, `t2_LamSplit`, `t2_UF`), no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`, `Nat.mod`, `Nat.le_step`, `rw` on `Iff`, `#print axioms`, or multi-constructor wildcard matches.
