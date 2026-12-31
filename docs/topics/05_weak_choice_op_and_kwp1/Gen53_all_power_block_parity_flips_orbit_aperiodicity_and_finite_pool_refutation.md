# LW-167: Simultaneous Kill of All Periodic Iterates `j^m` (`m ≥ 1`), Strict Aperiodicity of Every `LO(P(λ)/E_fin(λ))` & Fixed-Coord `KWP₁`, and Finite `j`-Closed Pool Refutation

- **Module:** `Gen53Track1Cores.lean` (`namespace Wave37Gen53`)
- **Toolchain:** Lean `v4.36.0`, zero imports, `-DwarningAsError=true`, `leanchecker`, `Lean.collectAxioms` = `[]` across both `env.constants.map₁` and `env.constants.map₂`.
- **Prefix Discipline:** All helper defs use `t1_` (`t1_not`, `t1_stepDown`, `t1_run`, `t1_iter`, `t1_blockBit`, `t1_img`, `t1_lexLt`, `t1_le`).

## Formalized Results (8 Zero-Axiom Theorems)
1. **`block_parity_step_machine_flips_after_m_steps`**: Countdown machine `t1_stepDown k` (zero division, zero modulo, zero subtraction, zero `omega`) proves `t1_blockBit k ((k + 1) + n) = t1_not (t1_blockBit k n)` for every `k, n : Nat`.
2. **`every_block_parity_split_is_unbounded_in_both_halves`**: Both `true` and `false` halves of `t1_blockBit k` are unbounded above every threshold `N : Nat` (under structural `t1_le`).
3. **`every_positive_power_j_m_admits_period2_flip_pair_in_quotient`**: For every `m = k + 1 ≥ 1`, `B_true` and `B_false` swap exactly under `j^m` on all indices `≥ m` (modulo the finite initial block `< m`), forming a period-2 flip pair in `P(λ)/E_fin(λ)`.
4. **`no_strict_linear_order_on_quotient_is_invariant_under_any_positive_iterate`**: Kills `j^{k+1}`-invariance of every strict linear order on `Q_λ` for all `k : Nat` simultaneously.
5. **`every_linear_order_on_quotient_generates_aperiodic_infinite_injective_j_orbit`**: Every linear order `R` on `Q_λ` has a strictly injective forward `ω`-orbit `n ↦ j^n(R)` with zero periodic points.
6. **`every_fixed_coord_kwp1_injection_generates_aperiodic_infinite_injective_j_orbit`**: Same strict `ω`-orbit injectivity for every `KWP₁` injection `f : Q_λ → (γ → Bool)` at a `j`-fixed ordinal coordinate `γ`.
7. **`no_ultrafilter_on_omega_makes_ultralimit_invariant_under_any_positive_power_j_m`**: Extends `LW-164` Theorem 5 from `j^1` to ALL `j^{k+1}` simultaneously — no ultrafilter `U` on `ω` deciding `t1_blockBit k` can make the `U`-ultralimit `j^{k+1}`-invariant.
8. **`finite_set_of_candidate_orders_or_kwp1_witnesses_cannot_be_j_closed`**: No finite candidate pool of linear orders or fixed-coordinate `KWP₁` injections can be closed under `j` (kills finite-index and finite-fiber `KWP₂`/`AC_fin` reductions on `Q_λ`).

## Why This Eliminates Finite-Index & `KWP₂` Finite-Selector Escapes
Previously, an adversary could dodge the single period-2 pair `{[A_even], [A_odd]}` by passing to `j²` (or any even power `j^m`). Because `t1_stepDown k` manufactures an independent unbounded flip pair `{[B_{2m}], [B̄_{2m}]}` inside `P(λ)/E_fin(λ)` for **every** `m = k + 1 ≥ 1`, every linear order and every fixed-coordinate `KWP₁` injection has a strictly infinite, pairwise-distinct `j`-orbit. Therefore no finite `j`-closed pool (from `KWP₂` finite multi-selectors or `AC_fin` reductions) and no `Set-BPI` `ω`-ultralimit under any power `j^m` can survive on `P(λ)/E_fin(λ)`.
