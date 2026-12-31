# Wave 37 Gen-86 — Track 2 (`LW-267`, `v1.81.0-gen86`)

**130,000+ Total Lean 4 Lines Milestone**: Exact rank-by-rank Ghost-Core Birth Theorem in `M_2`: zero-`DC`, zero-`AC` complete absence of Ghost Core up to rank `λ + 1` (`Ghost_∞(ℓ) ∩ V_{λ+1} = ∅`, `Core_∞(ℓ ↾ V_{λ+1}) = Fix(ℓ ↾ V_{λ+1})`, explicit valuation bound `v_ℓ(x) ≤ n₀` from minimum disagreement band) vs exact birth at rank `λ + 2` (`CUF_K(λ) ⊆ Ghost_∞(ℓ) ∩ (V_{λ+2} \ V_{λ+1})`), and `M_2` equivariant `KWP_1` ghost-core expulsion.

## Files
- `Gen86Track2Cores.lean` — standalone, zero-import, zero-axiom (`[]`) Lean 4 (`v4.36.0`) formalization in `namespace Wave37Gen86`.
- `gen86_track2_note.md` — this proof and verification note.

## Mathematical Summary

### 1. Zero-`DC` Complete Absence of Ghost Core on `V_λ` and `V_{λ+1}`
- Decompose cumulative rank on `V_λ` via `t2_RankLam`: `belowCrit` (`< κ₀`, fixed by `t2_ellRk`) and `inBand n` (`[κ_n, κ_{n+1})`, shifted by `t2_ellRk` to `inBand (n + 1)`).
- `t2_thm1_vlam_band_not_in_ran_pow`: If `rk z = inBand n₀`, then `z ∉ ran(ℓ_V^{n₀ + 1})` (since `t2_iter t2_ellRk (n₀ + 1)` maps `belowCrit ↦ belowCrit` and `inBand m ↦ inBand (m + (n₀ + 1))`, contradicting `t2_add_succ_ne_right`).
- `t2_thm2_vlam_core_is_fixed`: `Core_∞(ℓ_V) ⊆ {z | rk z = belowCrit} ⊆ Fix(ℓ_V)` and `Ghost_∞(ℓ_V) ∩ V_λ = ∅`.
- `t2_thm3_vlam1_subcrit_agree`: For `x : V_λ → Prop`, every disagreement witness `z` between `x` and `ℓ_P x` lies in some band `inBand n` (since `rk z = belowCrit → ℓ_V z = z → (ℓ_P x z ↔ x z)`).
- `t2_thm4_vlam1_val_bound`: If `x` and `ℓ_P x` have minimum disagreement band `n₀`, then `x ∉ ran(ℓ_P^{n₀ + 1})` (via `t2_minDisagreeBand_unique` and `t2_add_succ_ne_right`).
- `t2_thm5_vlam1_core_is_fixed`: `Core_∞(ℓ_P) = Fix(ℓ_P)` and `Ghost_∞(ℓ_P) ∩ V_{λ+1} = ∅` with zero `DC` and zero `AC`.

### 2. Exact Birth Rank `λ + 2` & Equivariant `KWP_1` Ghost-Core Expulsion
- `t2_thm6_ghost_core_birth_rank_lam2`: Every `x ∈ Ghost_∞(ℓ)` strictly escapes `V_{λ+1}`, and `CUF_K(λ) ⊆ Ghost_∞(ℓ) ∩ (V_{λ+2} \ V_{λ+1})`.
- `t2_thm7_kwp1_equivariant_expulsion`: No `ℓ`-invariant subset `W` admitting an `ℓ`-equivariant injection `c : W ↪ V1` into a ghost-free target `(V1, ℓ1)` (e.g. `V_{λ+1}` or `P(Ord)`) can intersect `Ghost_∞(ℓ2)`.
- `t2_thm8_refute_uf_omega_kwp1`: Head-on refutation `(∃ x, isCUFK x) ∧ (∀ x, isCUFK x → inW x) → False` when `inW` embeds `ℓ`-equivariantly into a ghost-free target.

## 8 Public Theorems (`Wave37Gen86`)
1. `t2_thm1_vlam_band_not_in_ran_pow`
2. `t2_thm2_vlam_core_is_fixed`
3. `t2_thm3_vlam1_subcrit_agree`
4. `t2_thm4_vlam1_val_bound`
5. `t2_thm5_vlam1_core_is_fixed`
6. `t2_thm6_ghost_core_birth_rank_lam2`
7. `t2_thm7_kwp1_equivariant_expulsion`
8. `t2_thm8_refute_uf_omega_kwp1`

## Verification
- Toolchain: Lean `4.36.0` (`x86_64-unknown-linux-gnu`)
- Compile: `lean -DwarningAsError=true -o Gen86Track2Cores.olean Gen86Track2Cores.lean` → `COMPILE_OK` (exit `0`)
- Kernel check: `leanchecker Gen86Track2Cores` → `LEANCHECKER_OK` (exit `0`)
- Axiom audit (`Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂` for all `Wave37Gen86.*` declarations):
  - `AUDIT_DONE total=57 bad=0` (every declaration has axioms `[]`)
- Hygiene: zero imports, all declarations `t2_`-prefixed, `set_option genInjectivity false in` immediately above `inductive t2_RankLam`, no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`, `Nat.mod`, `Nat.le_step`, `rw` on `Iff`, `#print axioms`, or multi-constructor wildcard matches.
