# Wave 37 Gen-58 (`LW-182`) — Track 1 Pure-ZF & Lean 4 Research Note

**Deliverables:**
- Lean 4 core file: `./Gen58Track1Cores.lean` (compiled to `./Gen58Track1Cores.olean`)
- Namespace: `Wave37Gen58` (all helper definitions prefixed with `t1_`)
- Toolchain: Lean `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true`)
- Axiom audit: **20 / 20** `Wave37Gen58.*` constants checked via `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` — **`bad=0` (all `[]`)**
- Kernel check: `leanchecker Gen58Track1Cores` exited `0` (`COMPILE AND LEANCHECKER OK`)

---

## Helper Definitions (`t1_*`)

| Name | Definition | Role |
|---|---|---|
| `t1_preimage` | `fun A y => A (π y)` | Preimage embedding `P(Γ) → P(Y)` along `π : Y → Γ`. |
| `t1_iter` | Structural recursion on `Nat` | `n`-fold iterate of an endomorphism. |
| `t1_ext_otp` | `true ↦ otpOf R`, `false ↦ Θ_X` | Extended order-type map on `Bool × P(X × X)` hitting `≤ Θ_X`. |

Private internal lemmas: `t1_russell_lawvere_no_inj`, `t1_surj_double_powerset_no_inj_rel`, `t1_strict_mono_nat`, `t1_nat_lt_witness`.

---

## The 5-Line Constructive Russell–Lawvere Proof of `Θ(Y) ≤ γ(P(P(Y)))`

Given a surjection `π : Y ↠ Γ` and an injection `F : P(P(Y)) ↪ P(Γ)`:
1. Compose to get `G(U) := t1_preimage π (F U) : P(P(Y)) → P(Y)`. By surjectivity of `π`, `G` is pointwise-injective: `(∀ y, G U1 y ↔ G U2 y) → ∀ S, U1 S ↔ U2 S`.
2. Define `Diag(z) := ∃ U, (∀ y, G U y ↔ z y) ∧ ¬ U z`.
3. Set `z0 := G Diag`.
4. Assume `hD : Diag z0`, unpack `⟨U, hEq, hnU⟩`. By injectivity of `G`, `U z0 ↔ Diag z0`, so `U z0` holds, contradicting `hnU`. Thus `hnD : ¬ Diag z0`.
5. Witness `Diag z0` with `U := Diag` itself (`Iff.rfl`, `hnD`), contradicting `hnD`.

This requires **zero** excluded middle, **zero** `propext`, **zero** `funext`, and **zero** Choice.

---

## The 8 Verified Pure-`ZF` Zero-Axiom Theorems (`LW-182`)

### 1. `surjection_preimage_embeds_powerset_into_powerset_zero_choice`
For any surjection `π : Y → Γ`, whenever `ξ0 : Γ` separates `A1` from `A2` (`¬ (A1 ξ0 ↔ A2 ξ0)`), choosing `y0 : Y` with `π y0 = ξ0` gives `¬ (t1_preimage π A1 y0 ↔ t1_preimage π A2 y0)`.

### 2. `double_powerset_cannot_inject_into_powerset_of_surjective_image_zero_choice`
Pure constructive proof that `π : Y ↠ Γ` and an injection `F : P(P(Y)) ↪ P(Γ)` derive `False`, via `t1_surj_double_powerset_no_inj_rel`.

### 3. `lindenbaum_surjection_ceiling_strictly_bounds_double_powerset_kwp1_coord`
Translates Theorem 2 into ordinal form: if `γ < Θ(Y)` implies a surjection `Y ↠ γ` and `F : P(P(Y)) ↪ P(γ)`, then `¬ (γ < Θ(Y))` and by linearity `Θ(Y) ≤ γ`, i.e., **`Θ(Y) ≤ γ(P(P(Y)))`** in pure `ZF` (upgrading `LW-152`'s `ℵ(Y)` lower bound to the strictly larger Lindenbaum surjection number `Θ(Y)`).

### 4. `prewellordering_rank_map_surjects_powerset_of_square_onto_lindenbaum_zero_choice`
Using `otpOf : P(X × X) → Ord` mapping onto `< Θ(X)`, proves that `t1_ext_otp Θ_X otpOf : Bool × P(X × X) → Ord` surjects onto `≤ Θ(X)` (covering `Θ(X)` itself on `false`), yielding **`Θ(X) < Θ(P(X × X))`**.

### 5. `lossless_first_occurrence_bounds_kwp1_coord_strictly_below_hartogs_and_lindenbaum_of_powerset`
From `γ(Z) < ℵ(P(Z))` (`LW-149`) and `ℵ(P(Z)) ≤ Θ(P(Z))`, deduces `ℵ(P(Z)) ≤ Θ(P(Z))` and **`γ(Z) < Θ(P(Z))`**.

### 6. `strict_three_step_kwp1_coordinate_escalation_across_rank_hierarchy`
Chaining `γ(V_α) < Θ(V_{α+1})` (Theorem 5) and `Θ(V_{α+1}) ≤ γ(V_{α+3})` (Theorem 3) gives:
- `∀ α, γ(V_α) < γ(V_{α+3})`,
- `∀ n : Nat, γ(V_{λ+3n}) < γ(V_{λ+3n+3})`,
- Strict monotonicity across all `n1 < n2` via `t1_strict_mono_nat` and `t1_nat_lt_witness` (pure structural induction on `Nat`, no `omega`).

### 7. `every_finite_offset_kwp1_coordinate_above_lambda_is_j_fixed_under_zfr`
Under `ZFR + Set-KWP₁`, `j(λ) = λ` implies `j(step3^n λ) = step3^n λ` by `Nat` induction; combining with `LW-164` (`j(α) = α → j(γ(V_α)) = γ(V_α)`) yields:
- `∀ n : Nat, j(γ(V_{λ+3n})) = γ(V_{λ+3n})`,
- `j(Γ_ω) = Γ_ω` for the cofinality-`ω` supremum `Γ_ω = sup_n γ(V_{λ+3n})`,
- Preservation of strict escalation `γ(V_{λ+3n}) < γ(V_{λ+3n+3})`.

### 8. `backward_collision_no_uniform_bounded_kwp1_coordinate_covers_V_lambda_plus_omega`
Collides the strict escalation ladder (`γ_seq N < γ_seq (N+1)`) and `γ_seq n ≤ γ(V_{λ+ω})` against any uniform bounded coordinate `γ(V_{λ+ω}) ≤ γ_0 ≤ γ_seq N`, yielding `γ_seq N < γ_seq N` and hence `False`.

---

## Verification Summary

- **Compilation:** `lean -DwarningAsError=true -o Gen58Track1Cores.olean Gen58Track1Cores.lean` — exit `0`.
- **Kernel checker:** `leanchecker Gen58Track1Cores` — exit `0` (`COMPILE AND LEANCHECKER OK`).
- **Axiom check:** `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` — `Checked 20 Wave37Gen58 constants; bad=0`.
- **Hygiene:** Zero imports, zero forbidden constructs/tactics in code.
