# Wave 37 Gen-59 (`LW-185`) — Track 1 Pure-ZF & Lean 4 Research Note

**Deliverables:**
- Lean 4 core file: `./Gen59Track1Cores.lean` (compiled to `./Gen59Track1Cores.olean`)
- Namespace: `Wave37Gen59` (all helper definitions prefixed with `t1_`)
- Toolchain: Lean `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true`)
- Axiom audit: **23 / 23** `Wave37Gen59.*` constants checked via `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` — **`bad=0` (all `[]`)**
- Kernel check: `leanchecker Gen59Track1Cores` exited `0` (`COMPILE AND LEANCHECKER OK`)

---

## Helper Definitions (`t1_*`)

| Name | Definition | Role |
|---|---|---|
| `t1_le` | `fun α β => ¬ lt β α` | Constructive weak ordinal order induced by strict `lt`. |
| `t1_g` | `fun ξ => γ_fn (rankShift ξ)` | Transfinite 3-step `KWP₁` operator `g(ξ) := γ(V_{λ + 3·ξ})`. |
| `t1_isSup` | `(∀ η, P η → le η S) ∧ (∀ B, (∀ η, P η → le η B) → le S B)` | Supremum predicate without `structure`. |
| `t1_xi_tower` | `0 ↦ lam`, `n + 1 ↦ g (t1_xi_tower g lam n)` | Iterated fixed-point approximation tower `Ξ_n`. |

Private internal lemmas: `t1_strict_mono_nat`, `t1_nat_lt_witness`.

---

## The 8 Verified Pure-`ZF` Zero-Axiom Theorems (`LW-185`)

### 1. `strictly_increasing_ordinal_operator_dominates_identity_by_epsilon_induction_zero_choice`
For any strictly increasing `g : Ord → Ord` on a well-founded `(Ord, lt)`, proves `∀ ξ, t1_le lt ξ (g ξ)` (`¬ lt (g ξ) ξ`) in 2 lines of constructive `lt`-induction — zero `Classical`, zero trichotomy.

### 2. `transfinite_three_step_kwp1_operator_is_strictly_increasing_and_j_equivariant`
Combines `ξ1 < ξ2 → step3 (rankShift ξ1) ≤ rankShift ξ2`, monotonicity of `γ_fn`, `LW-182` (`γ(V_α) < γ(V_{α+3})`), and `j`-equivariance of `rankShift` and `γ_fn` to prove:
- `t1_g` is strictly increasing across all `Ord`,
- `t1_g` is `j`-equivariant (`j (g ξ) = g (j ξ)`),
- `∀ ξ, t1_le lt ξ (g ξ)` via Theorem 1.

### 3. `sub_critical_suprema_of_j_fixed_kwp1_coordinates_are_j_fixed`
Below `crit(j)` (`j μ = μ` and `∀ ξ < μ, j ξ = ξ`), every term `g ξ` (`ξ < μ`) is `j`-fixed, and by elementarity + uniqueness of suprema, `j S_μ = S_μ`.

### 4. `critical_supremum_jump_discontinuity_of_kwp1_operator_above_lambda`
At `κ_0 = crit(j)` (`∀ ξ < κ_0, j ξ = ξ` and `succ κ_0 < j κ_0`), proves the **Critical Supremum Jump Discontinuity**:
- Every generating term `g ξ` (`ξ < κ_0`) is `j`-fixed,
- `S_{κ_0} ≤ g(κ_0) < g(succ κ_0) ≤ j(S_{κ_0})`,
- Hence `S_{κ_0} < j(S_{κ_0})` and `j(S_{κ_0}) ≠ S_{κ_0}`!

### 5. `lambda_supremum_of_kwp1_operator_is_j_fixed_and_coincides_with_omega_critical_tower_sup`
At `λ = sup_{n < ω} κ_n` with `j λ = λ`, shows:
- Upper bounds of `{g ξ : ξ < λ}` coincide with upper bounds of `{g(κ_n) : n : Nat}`,
- `S_λ = sup_{ξ < λ} g(ξ)` coincides with `sup_{n < ω} g(κ_n)` (forcing `cf(S_λ) = ω`),
- `j(S_λ) = S_λ`.

### 6. `every_critical_tower_step_creates_disjoint_j_moved_kwp1_band_below_S_lambda`
Along the critical sequence `κ_seq` (`j κ_n = κ_{n+1}`, `κ_n < κ_{n+1} < λ`), proves that for every `n : Nat`:
- `j(g(κ_n)) = g(κ_{n+1})`,
- `g(κ_n) < g(κ_{n+1})` and `g(κ_n) < S_λ`,
- Each band `I_n = [g(κ_n), g(κ_{n+1}))` is non-empty (`g(κ_n) ∈ I_n`) and pairwise disjoint for `n1 < n2`.

### 7. `iterated_fixed_point_omega_tower_of_kwp1_operator_is_j_fixed`
For `t1_xi_tower g lam` (`Ξ_0 = λ`, `Ξ_{n+1} = g(Ξ_n)`) with `j λ = λ` and `λ < g(λ)`, proves by `Nat` induction that `Ξ_n < Ξ_{n+1}` and `j(Ξ_n) = Ξ_n` for all `n`, and that its supremum `Ξ_*` satisfies `j(Ξ_*) = Ξ_*` and `Ξ_* ≤ g(Ξ_*)`.

### 8. `backward_collision_no_continuous_j_fixed_ceiling_absorbs_critical_jump_at_kappa0`
Collides Theorem 4 (`g(κ_0) < j(S_{κ_0})` and `S_{κ_0} < j(S_{κ_0})`) against either `g(κ_0) = j(S_{κ_0})` or continuity at `κ_0` (`j(S_{κ_0}) = S_{κ_0}`), deriving `False` immediately from irreflexivity.

---

## Verification Summary

- **Compilation:** `lean -DwarningAsError=true -o Gen59Track1Cores.olean Gen59Track1Cores.lean` — exit `0`.
- **Kernel checker:** `leanchecker Gen59Track1Cores` — exit `0` (`COMPILE AND LEANCHECKER OK`).
- **Axiom check:** `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` — `Checked 23 Wave37Gen59 constants; bad=0`.
- **Hygiene:** Zero imports, zero forbidden constructs/tactics in code. Note: identifier `S_λ` was named `S_lam` because `λ` is a reserved keyword in Lean 4.
