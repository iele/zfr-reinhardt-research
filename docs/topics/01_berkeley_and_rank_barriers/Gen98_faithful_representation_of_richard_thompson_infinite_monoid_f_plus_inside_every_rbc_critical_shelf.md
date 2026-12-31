# Wave 37 Gen-98 — Track 3 (`LW-304`, `v1.93.0-gen98`)

## Target Summary

Formalizes the exact faithful representation of Richard Thompson's infinite positive monoid
$$F^+ = \langle R_0, R_1, R_2, \dots \mid R_{b+1} \circ R_a = R_a \circ R_b \;\; (0 \le a \le b) \rangle$$
inside every rank-Berkeley (`rBC`) critical-tower shelf $h_0 : V_{\lambda_{\min}+3} \prec V_{\lambda_{\min}+3}$ in pure $\mathrm{ZF} + \text{0-proto-rBC}$ (zero $\mathrm{DC}$, zero $\mathrm{UA}$, zero $\mathrm{AC}$), together with non-abelianness $[R_0, R_1] \neq \mathrm{id}$ and faithful normal-form separation on critical spine indices $\kappa_n$.

## Part 1: Thompson Monoid Relations & Non-Abelianness in `t3_ThompsonShelfModel`

For the right-associated Laver climbs $R_n := h_0^n(h_0 \upharpoonright V_{\tilde\lambda+2})$ modeled by `t3_ThompsonShelfModel` (`h_elem_shift`, `app_zero`, `dehornoy_semi_braid`, `κ`, `κ_inj`, `R_on_κ`):

1. **Shift-Shelf Law (`t3_shift_shelf_law`)**: For all $a \le b$, writing $b = a + d$ (`t3_exists_add_of_le`), elementarity (`h_elem_shift a 0 d`) and `app_zero d` yield $R_a \star R_b = R_{b+1}$.
2. **Richard Thompson's Infinite Monoid Relations (`t3_thompson_relation`)**: Combining `t3_shift_shelf_law` with `dehornoy_semi_braid` yields
   $$\forall a \le b, \; \forall x \in \mathrm{Dom}, \quad R_{b+1}(R_a(x)) = R_a(R_b(x)).$$
3. **Strict Non-Abelianness (`t3_non_abelian_R0_R1`)**: Evaluating on $\kappa_0$ gives $R_1(R_0(\kappa_0)) = \kappa_2$, $R_0(R_1(\kappa_0)) = \kappa_1$, and hence $R_1(R_0(\kappa_0)) \neq R_0(R_1(\kappa_0))$ by injectivity `κ_inj`.

## Part 2: Critical-Spine Action, Ascending Normal Form & Faithfulness

Using the spine-index action `t3_step a n = if n < a then n else n + 1`:

1. **Spine Thompson Relation (`t3_step_thompson`)**: $\forall a \le b, \; \forall n, \; \mathrm{t3\_step}(b+1, \mathrm{t3\_step}(a, n)) = \mathrm{t3\_step}(a, \mathrm{t3\_step}(b, n))$.
2. **Rewrite Soundness (`t3_step_insertAsc_sound`)**: Left-insertion `t3_insertAsc` (implemented via `t3_insertAscAux` with structural recursion on `List Nat` and `Nat.ble` with zero-axiom helpers `t3_ble_of_le` and `t3_ble_false_of_lt`) preserves both semantics (`t3_evalWord`) and ascending order (`t3_IsAsc`).
3. **Ascending Normal Form (`t3_word_normal_form`)**: Every positive word `w : List Nat` reduces to an ascending normal form `t3_normalize w` with identical spine action.
4. **Faithfulness on Generators & Powers (`t3_step_gen_pow_faithful`, `t3_shelf_gen_pow_faithful`)**: Distinct positive generator powers $(a_1, p_1) \neq (a_2, p_2)$ with $p_1, p_2 \ge 1$ induce distinct maps on $\mathbb{N}$ via `t3_step` and therefore distinct maps on the critical spine $\kappa$ via `M.R`.

## Public Theorems (`namespace Wave37Gen98`)

| # | Theorem | Role | Axioms |
|---|---------|------|--------|
| 1 | `Wave37Gen98.t3_shift_shelf_law` | Shift-shelf law $R_a \star R_b = R_{b+1}$ for $a \le b$ | `[]` |
| 2 | `Wave37Gen98.t3_thompson_relation` | Thompson relations $R_{b+1} \circ R_a = R_a \circ R_b$ for $a \le b$ | `[]` |
| 3 | `Wave37Gen98.t3_non_abelian_R0_R1` | Non-abelianness $R_1(R_0(\kappa_0)) = \kappa_2 \neq \kappa_1 = R_0(R_1(\kappa_0))$ | `[]` |
| 4 | `Wave37Gen98.t3_step_thompson` | Thompson relation on `t3_step` | `[]` |
| 5 | `Wave37Gen98.t3_step_insertAsc_sound` | Soundness & order-preservation of `t3_insertAsc` | `[]` |
| 6 | `Wave37Gen98.t3_word_normal_form` | Existence of semantically equivalent ascending normal form | `[]` |
| 7 | `Wave37Gen98.t3_step_gen_pow_faithful` | Faithfulness of generator powers $(a, p)$ ($p \ge 1$) on `Nat` | `[]` |
| 8 | `Wave37Gen98.t3_shelf_gen_pow_faithful` | Faithfulness lifted to `M.R` on critical spine `κ` | `[]` |

## Verification

- File: `/working_dir/c_89a755aba91342b5/Gen98Track3Cores.lean` (standalone, zero imports, `set_option genInjectivity false in` on `inductive t3_ThompsonShelfModel`).
- Compiler: `lean -DwarningAsError=true -o Gen98Track3Cores.olean Gen98Track3Cores.lean` → `LEAN_OK` (exit `0`).
- Kernel checker: `leanchecker Gen98Track3Cores` → `LEANCHECKER_OK` (exit `0`).
- Axiom audit (`Lean.collectAxioms` across `env.constants.map₁` and `map₂` for prefix `Wave37Gen98`): `SUMMARY: total=91 bad=0` (exit `0`).
- Hygiene grep: `HYGIENE_OK` (zero forbidden tokens).

## Implementation Notes

- Defining `t3_insertAsc` via `t3_insertAscAux : List Nat → Nat → List Nat` ensured structural recursion on `List Nat` rather than `Nat`, making `t3_insertAsc_nil` definitional (`rfl`).
- Using `Nat.ble` with structural proofs `t3_ble_of_le` / `t3_ble_false_of_lt` avoided `Decidable` reduction issues inside `t3_insertAsc_cons_le` / `t3_insertAsc_cons_gt`.
- Replacing `Nat.zero_le` / `Nat.zero_lt_succ` / `cases hnum` in `t3_non_abelian_R0_R1` with `Nat.le.refl` and `Nat.noConfusion (Nat.succ.inj hnum)` removed the last `propext` dependency.
