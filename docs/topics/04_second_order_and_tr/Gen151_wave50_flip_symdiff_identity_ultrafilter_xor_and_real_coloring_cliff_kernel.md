# Wave 50 Gen-151 — Role C (`LW-463`, `v2.46.0-gen151`)
## New Wave 50: Woodin/Solovay Flip-Set `A_q △ q^+(A_q) = movedSet(q)` & `2^ω` Real-Coloring Cliff

- **Source kernel**: `Wave50Gen151Cores.lean` (`namespace Wave50Gen151T3`, standalone zero imports, Lean 4 `v4.36.0`).
- **Role**: Zero-Wrapper Constructive Kernel Verifier on Top-Ceiling A (`ZF + 1-ext(κ) + TR(κ) + μ-DC`).

### Verified Theorems
1. **Exact Set-Level Flip-Set Decomposition**:
   - `t3_fixed_in_Aq_and_lift`: `Fix_κ(q) ⊆ A_q ∩ q^+(A_q)`.
   - `t3_moved_flips_Aq_and_lift`: `x < q(x) → mem x liftAq = !(mem x Aq)`.
   - `t3_symdiff_Aq_lift_iff_moved`: `xor (mem x Aq) (mem x liftAq) = true ↔ lt x (qOrd x)`.
2. **Ultrafilter `XOR` Homomorphism & Real-Coloring Refutations**:
   - `t3_ultra_xor_iff_symdiff`: derived from Boolean union/intersection/complement ultrafilter laws.
   - `t3_single_flip_pair_real_invariance_false` (`⊢ False`) & `t3_real_coloring_tr2_false` (`⊢ False`).
3. **Exact Disagreement Horizon Push on `2^ω`**:
   - `t3_prefix_pass_forces_real_prefix_agreement_and_tail_flip`: exact agreement on `n < N` (Cantor distance `≤ 2^{-N}`) plus forced disagreement at some `n_* ≥ N` (`⊢ False` on all-tail equality).
4. **Master Synthesis**: `t3_lw463_wave50_flip_symdiff_and_real_coloring_cliff_master_kernel`.
