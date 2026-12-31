# Wave 37 Gen-89 — Track 1 (`LW-275`, `v1.84.0-gen89`)

## Summary
- **Module**: `Gen89Track1Cores.lean` (`namespace Wave37Gen89`, standalone, zero imports, 433 lines).
- **Milestones**: 275th Live Structural Lemma, 165th Lean 4 Module, 427 Notes Milestone (`LW-275`, `v1.84.0-gen89`).
- **Mode**: Fast-Track Zero-Axiom Mode + Backward Contradiction Targeting.
- **Core Result**:
  1. **Least-Code Moved-Ordinal-Parameter Stripping (`t1_od_least_fixed`, `t1_disjoint_od_of_no_fixed`)**: Even when `OD_p` codes reference arbitrary moved ordinals (`κ_0, κ_1, ...`), for any `j`-fixed parameter `p = (a, [K]_fin)` (`a ∈ V_{κ_0}`), elementarity transfers minimality of the `<_{OD_p}`-least element `x_* ∈ P ∩ OD_p` to `j(x_*)`, forcing `j(x_*) = x_*` and hence `P ∩ OD_p = ∅` whenever `P` is `j`-invariant and fixed-point-free.
  2. **Applications to `A_q^*` (`q = k + 2 ≥ 2`)**: Proves `A_q^* ∩ OD(V_{κ_0} ∪ {[K]_fin}) = ∅` (`t1_aq_disjoint_od_vk0_kfin`) and unconditional zero-`UF(ω)`, zero-`DC` refutations `ZFR + (∃ F ∈ OD(V_{κ_0} ∪ {[K]_fin}), IsACF_q(F, A_q^*)) ⊢ False` (`t1_zfr_no_od_acf_q_aq`) and `ZFR + (∃ L ∈ OD(V_{κ_0} ∪ {[K]_fin}), IsStrictLinOrd(L, A_q^*)) ⊢ False` (`t1_zfr_no_od_op_aq`).
  3. **Sub-Critical Infinite-Column Amplification `P(β) ↪ D_λ^{flip}(j)`**: Models `K_B := C_B ⊔ K` over `t1_ColElem β` for any `β < κ_0` pointwise fixed by `j`, proving `j(K_B) = K_B \ {κ_0}` (`t1_kb_shift`), that `A_2^*(B)` is a `j`-fixed fixed-point-free doubleton swapped by `j` (`t1_a2_kb_flip_doubleton`), and that distinct `B₁, B₂ : β → Bool` have unbounded symmetric difference `K_{B₁} △ K_{B₂}` (`t1_pb_injects_dlambda_flip`).

## 8 Public `t1_`-Prefixed Theorems
1. `t1_od_least_fixed` — `<_{OD_p}`-minimum fixation `j x_* = x_*` under `j`-invariant `OD_p`, `<_{OD_p}`, `P`, and elementarity-transferred minimality.
2. `t1_disjoint_od_of_no_fixed` — general moved-parameter expulsion `P ∩ OD_p = ∅`.
3. `t1_aq_disjoint_od_vk0_kfin` — `A_q^* ∩ OD(V_{κ_0} ∪ {[K]_fin}) = ∅` via `t1_modPred k`.
4. `t1_zfr_no_od_acf_q_aq` — `ZFR + (∃ F ∈ OD(V_{κ_0} ∪ {[K]_fin}), IsACF_q(F, A_q^*)) ⊢ False`.
5. `t1_zfr_no_od_op_aq` — `ZFR + (∃ L ∈ OD(V_{κ_0} ∪ {[K]_fin}), IsStrictLinOrd(L, A_q^*)) ⊢ False`.
6. `t1_kb_shift` — `t1_jKB B x = true ↔ (x ≠ t1_ColElem.kElem 0 ∧ t1_KB B x = true)`.
7. `t1_a2_kb_flip_doubleton` — `t1_jFlip b ≠ b ∧ t1_jFlip (t1_jFlip b) = b`.
8. `t1_pb_injects_dlambda_flip` — for `B₁ ξ₀ ≠ B₂ ξ₀` and every `N : Nat`, `∃ n > N` with `t1_KB B₁ (col ξ₀ n) ≠ t1_KB B₂ (col ξ₀ n)`.

## Verification Outputs
- **Lean toolchain**: `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin`).
- **Compile (`-DwarningAsError=true`)**: `lean -DwarningAsError=true Gen89Track1Cores.lean` → exit `0` (`LEAN_COMPILE_OK`).
- **Olean build**: `lean -DwarningAsError=true -o .audit_build89/Gen89Track1Cores.olean Gen89Track1Cores.lean` → exit `0` (`OLEAN_BUILD_OK`).
- **Kernel checker**: `LEAN_PATH=.audit_build89 leanchecker Gen89Track1Cores` → exit `0` (`LEANCHECKER_OK`).
- **Transitive DFS axiom audit (`map₁` & `map₂`)**: `LEAN_PATH=.audit_build89 lean --run .audit_build89/audit_axioms.lean` → `AUDIT_SUMMARY: total=35 bad=0 nonPrefixed=0`.
- **Forbidden-token grep**: `NO_FORBIDDEN_TOKENS`.
