# LW-146: Escalating Backward Collisions on `KM + TR ⊢ ¬OP` & `rBC ⊢ ¬KWP₁`

- **Module:** `Gen46Track1Cores.lean` (`namespace Wave37Gen46`)
- **Toolchain:** Lean `v4.36.0`, zero imports, `-DwarningAsError=true` (`LEAN_EXIT=0`), `leanchecker` (`LEANCHECKER_EXIT=0`), `Lean.collectAxioms`: **15/15 constants `[]` (`BAD_AXIOMS=0`)**.
- **Target Repo Reference Checked:** `docs/topics/05_weak_choice_op_and_kwp1/totally_reinhardt_vs_op_and_kwp1.md` (111 lines, read read-only; no repo files modified).

## Key Results Proved (Zero-Axiom `[]`)

1. **`crit_orbit_even_odd_shift_laws`**: For any injective `ω`-orbit `κ : Nat → α` with `j (κ n) = κ (n + 1)`, the direct image satisfies `img j (orbitEven κ) = orbitOdd κ` and `img j (orbitOdd κ) = orbitEven κ \ {κ 0}`.
2. **`even_odd_efin_separation_and_seed_absorption`**: `symDiff (orbitEven κ) (dropSeed (κ 0) (orbitEven κ))` is the singleton `{κ 0}` (absorbed by `E_fin`), while `orbitEven κ` and `orbitOdd κ` are disjoint and every `κ n` lies in `symDiff (orbitEven κ) (orbitOdd κ)`.
3. **`zfr_efin_parity_classes_form_exact_period2_cycle`**: Under any `j`-invariant equivalence relation `E` absorbing `{κ 0}` and separating `orbitEven κ` from `orbitOdd κ`, the classes `[A_even]_E` and `[A_odd]_E` form an exact period-2 `j`-cycle (`¬ E A_even A_odd`, `E (img j A_even) A_odd`, `E (img j A_odd) A_even`, `E (img j (img j A_even)) A_even`).
4. **`zfr_forbids_j_invariant_linear_order_on_efin_quotient`**: Head-on backward collision 1 — no `j`-invariant strict linear order exists on `E`-classes once `[A_even]_E` and `[A_odd]_E` form a period-2 `j`-cycle.
5. **`class_reinhardt_kills_global_op_via_efin_period2_cycle`**: Head-on backward collision 2 — a uniform class selector `Φ` assigning to every ordinal `θ` a strict linear order on `P(θ)/E(θ)` cannot be preserved by any class-elementary embedding `j : (V, Φ) ≺ (V, Φ)` with `j(λ) = λ` and a period-2 cycle in `P(λ)/E(λ)` (refutes `Global-OP`).
6. **`pure_zf_lex_strict_linear_order_on_powerset`**: Pure-`ZF` canonical lexicographic order `lexLt` on `γ₀ → Bool` (least witness in symmetric difference) is irreflexive, asymmetric, transitive, and total using only ordinal trichotomy, transitivity, and well-foundedness (zero Choice, zero `propext`).
7. **`zfr_kills_j_invariant_kwp1_for_all_fixed_gamma0`**: Pulling back `lexLt` along any `E`-respecting `j`-invariant injection `f : P(λ) → (γ₀ → Bool)` (for any order-automorphism `j_γ` of `(γ₀, lt)`, even `γ₀ ≫ λ`) yields a `j`-invariant strict linear order on `P(λ)/E`, colliding head-on with the period-2 parity cycle (`False`).
8. **`set_op_escape_requires_crit_above_domain_rank`**: Exact Set-`OP` / Set-`KWP₁` survival boundary under `KM + TR` — if `j` fixes `β` and `crit(j) ≤ β → lam(j) ≤ β` while `lam(j) ≤ β` triggers the period-2 kill inside `V_{λ+2} ⊆ V_{β+2}`, then necessarily `β < crit(j)`.

## Exact Gap Remaining to Set-`OP` & Set-`KWP₁` (Goldberg MO `#512602`)

- **Refuted unconditionally:** `Global-OP` and `Global-KWP₁` under class-elementary Reinhardt (`NBG + TR`); any `j`-invariant (or `EF(j)`) linear order or `KWP₁`-injection on `P(λ)/E_fin(λ)` for any `j`-fixed `γ₀` (even `γ₀ ≫ λ`).
- **Open boundary:** For **set-form** `OP` / `KWP₁` on a fixed set `V_{β+2}`, `KM + TR` only guarantees `∀ R ∃ j (j(R) = R)`, and `set_op_escape_requires_crit_above_domain_rank` forces `crit(j) > β + 2`, pushing the critical parity orbit `{κ_n}` strictly above `V_{β+2}` (whereas `Proto-Berkeley` keeps `crit(j) < δ` while fixing `C ⊆ [δ]^ω`).
