# Wave 37 Gen-61 (`LW-191` — 90,000+ Lean Lines Milestone) — Track 1 Pure-ZF & Lean 4 Research Note

**Deliverables:**
- Lean 4 core file: `./Gen61Track1Cores.lean` (compiled to `./Gen61Track1Cores.olean`)
- Namespace: `Wave37Gen61` (all helper definitions prefixed with `t1_`)
- Toolchain: Lean `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true`)
- Axiom audit: **20 / 20** `Wave37Gen61.*` constants checked via `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` — **`bad=0` (all `[]`)**
- Kernel check: `leanchecker Gen61Track1Cores` exited `0` (`COMPILE AND LEANCHECKER OK`)

---

## Helper Definitions (`t1_*`)

| Name | Definition | Role |
|---|---|---|
| `t1_isSup` | `(∀ η, P η → le η S) ∧ (∀ B, (∀ η, P η → le η B) → le S B)` | Supremum predicate without `structure`. |
| `t1_iter` | Structural recursion on `Nat` | `n`-fold iterate of an endomorphism. |

Private internal lemmas:
- `t1_strict_inc_nondec`: 2-line constructive `lt`-induction proving `∀ α, ¬ lt (j α) α` for any strictly increasing `j`.
- `t1_not_lt_trans_lt`: derives `lt a c` from `¬ lt b a` and `lt b c` using trichotomy and transitivity.

---

## The 8 Verified Pure-`ZF` Zero-Axiom Theorems (`LW-191`)

### 1. `strictly_increasing_sequence_at_j_discontinuous_length_forces_strict_jump_of_supremum_zero_choice`
**Master Pure-`ZF` Cofinality Exclusion Engine (Zero `AC`, Zero `DC`, Zero `Classical`):**
Suppose `j` is discontinuous at `μ` (witnessed by `η_* < j(μ)` with `∀ ξ < μ, j(ξ) < η_*`), and `β` is a cofinal sequence of length `μ` into `Θ` whose elementary image `j_β` satisfies `j_β(j ξ) = j(β ξ)`, strict monotonicity on `j(μ)`, and `j_β(η) < j(Θ)`. Then:
1. For every `ξ < μ`, `β(ξ) ≤ j(β ξ) = j_β(j ξ) < j_β(η_*)`.
2. By the supremum property of `Θ`, `¬ (j_β(η_*) < Θ)`.
3. Since `j_β(η_*) < j(Θ)`, trichotomy + transitivity force **`Θ < j(Θ)`**.

### 2. `no_j_fixed_ordinal_admits_strictly_increasing_cofinal_sequence_of_j_discontinuous_length`
Immediate corollary of Theorem 1: if **`j(Θ) = Θ`**, then `Θ < j(Θ)` contradicts irreflexivity (`False`).

### 3. `no_j_fixed_ordinal_has_cofinality_equal_to_critical_point_kappa0_zero_choice`
Instantiates Theorem 2 at `μ = κ_0 = crit(j)` with `η_* = κ_0`. Unconditionally proves in pure `ZFR` (zero `AC`, zero `DC`) that **no `j`-fixed ordinal `Θ` has cofinality `κ_0`**.

### 4. `no_j_fixed_ordinal_has_cofinality_equal_to_any_iterate_critical_point_kappa_n_zero_choice`
Generalizes Theorem 3 to any family of elementary maps `e n` fixing `Θ` with `crit(e n) = κ_n` (such as class Laver powers `j^{[n]}`): `Θ` cannot have cofinality `κ_n` for any `n : Nat`.

### 5. `omega_orbit_closure_produces_unboundedly_many_j_fixed_ordinals_below_any_high_cofinality_j_fixed_cardinal`
When `j(Θ) = Θ` and `cf(Θ) > ω`, the `ω`-orbit closure `S = sup_n j^n(α)` for any `α < Θ` satisfies:
- `∀ n, j^n(α) < Θ`,
- `α ≤ S < Θ`,
- `j(S) = S` (since `j` is non-decreasing, the shifted supremum `sup_n j^{n+1}(α)` agrees with `sup_n j^n(α)`).

### 6. `fix_j_below_high_cofinality_j_fixed_cardinal_is_sub_crit_closed`
**`< κ_0`-Club Structure of `Fix(j) ∩ Θ(V_{λ+k})` Under `ZFR + λ-DC`:**
For any `μ ≤ λ` with `j(μ) = μ` and `cf(Θ) > λ`, any `μ`-sequence of `j`-fixed ordinals below `Θ` has supremum `S < Θ` with `j(S) = S`. Combined with Theorem 5, `Fix(j) ∩ Θ(V_{λ+k})` is `< κ_0`-closed and unbounded below `Θ(V_{λ+k})`, yet by Theorem 3 never closed at strictly increasing `κ_0`-limits.

### 7. `cofinality_of_j_fixed_lindenbaum_cardinal_under_zfr_lambda_dc_is_j_fixed_and_j_continuous_above_lambda`
For `μ_k := cf(Θ_k)` under `ZFR + λ-DC`, combines `λ < μ_k` (`LW-188`), `j`-invariance of cofinality (`j μ_k = μ_k`), and Theorem 2 to record that `μ_k` is strictly above `λ`, `j`-fixed, and a continuity point of `j` (no `η_* < j(μ_k)` bounds `j[μ_k]`).

### 8. `backward_collision_kwp1_coordinate_of_V_lambda_plus_k_cannot_have_crit_cofinality_when_j_fixed`
Instantiates Theorem 3 on any `j`-fixed `KWP₁` coordinate `γ_k = γ(V_{λ+k})`: in pure `ZFR + Set-KWP₁` (zero `DC`), `γ(V_{λ+k})` cannot admit a strictly increasing cofinal `κ_0`-sequence.

---

## Verification Summary

- **Compilation:** `lean -DwarningAsError=true -o Gen61Track1Cores.olean Gen61Track1Cores.lean` — exit `0`.
- **Kernel checker:** `leanchecker Gen61Track1Cores` — exit `0` (`COMPILE AND LEANCHECKER OK`).
- **Axiom check:** `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` — `Checked 20 Wave37Gen61 constants; bad=0`.
- **Hygiene:** Zero imports, zero forbidden constructs/tactics in code.
