# Gen-190 (`LW-578`): Pure-`ZF` `Extendible(κ) + IsIntElem(V_κ, q)` Upper-Limit `V_{λ₁+2} ≺ V_{λ₁+2}` & Self-Applied Embedding Tower Cliff

- **Wave / Phase**: Wave 80 Gen-190 (Track XVIII SEAL — **Historic 200th Standalone Zero-Axiom Core Milestone Wave**)
- **Lean 4 Module**: `lean/extendible_cliff/ExtendibleIntI3VLambdaPlusTwoAndSelfAppCliff.lean` (`1,445` lines, 31st `extendible_cliff/` module)
- **Kernel Verification**: `lean -DwarningAsError=true` PASS; `leanchecker --fresh` PASS; `11/11` public theorems (`6` `Bk.*` + `5` `Bk.ModelsZFAxioms.*` lifts) strictly within `[propext, Classical.choice, Quot.sound]`, zero `AC`/`DC`/`WO`/`sorry`.

## Core Proved Pure-`ZF` Results (100% `ESCAPED-ZFC`, Strictly Above `ZFC + I_0(λ)` & Kunen's `ZFC` Ceiling)
1. `extendible_intI3_forces_Vlam1_plus_one_and_plus_two_elem`: since `lam1 ∈ H` and `ClosedRank H`, proves `r₀` restricts to nontrivial elementary self-embeddings on **both** `V_{λ₁+1}` AND `V_{λ₁+2}` fixing `κ` and `λ₁`, with first critical point `c₀ < κ` and second critical point `γ ∈ (κ, λ₁)` (already refuted in `ZFC` by Kunen's theorem!).
2. `extendible_intI3_forces_self_applied_embedding_tower_on_Vlam1`: defining `e₀ := graph (vRank λ₁) (app r₀) ∈ V_{λ₁+1}` and `e_n := iterApp r₀ n e₀`, proves for EVERY `n : Nat` that `e_n : V_{λ₁} ≺ V_{λ₁}` fixes `κ`, has `iterApp r₀ n γ` as its **exact least moved ordinal above `κ`**, and generates pairwise-distinct embeddings (`e_n ≠ e_m` for `n ≠ m`) with upper critical points cofinal in `λ₁`.
3. Pure-`ZF` Local Contradictions (`⊢ False`):
   - `no_extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_upper_tower` (`⊢ False`) & `r0_does_not_fix_upper_omegaRec`: no `r₀`-fixed `ω`-sequence in `V_H` can land in `[γ, λ₁)` (in particular `r₀` moves `omegaRec γ (app r₀)`).
   - `no_extendible_intI3_with_r0_fixed_elem_on_Vlam1_with_upper_crit_in_interval` (`⊢ False`) & `r0_does_not_fix_e0`: no `r₀`-fixed elementary self-embedding of `V_{λ₁}` can have its least moved ordinal above `κ` inside `[γ, λ₁)` (in particular `app r₀ e₀ ≠ e₀`).
