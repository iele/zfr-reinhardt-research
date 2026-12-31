# LW-155: Axis 2 (`2-Cycle Orbit-Averaging & Shift-Invariance Barrier`) on Set-`OP` & Set-`BPI`

- **Module:** `Gen49Track1Cores.lean` (`namespace Wave37Gen49`)
- **Toolchain:** Lean `v4.36.0`, zero imports, `-DwarningAsError=true`, `leanchecker`, `Lean.collectAxioms` = `[]` for every constant.
- **Source Reference:** `docs/topics/05_weak_choice_op_and_kwp1/totally_reinhardt_vs_op_and_kwp1.md` (Axis 2).

## Formalized Results (8 Zero-Axiom Theorems)
1. **`ultrafilter_orbit_average_is_strict_linear_order`**: Averaging any sequence of strict linear orders `R n` along a proper Boolean ultrafilter `F` on `Nat` preserves asymmetry, transitivity, totality, and `E`-respectfulness.
2. **`j_pullback_of_averaged_order_shifts_ultrafilter_by_succ`**: Exact `+1`-shift transform law `avgOrder F R (j x) (j y) ↔ avgOrder (shiftUF F) R x y`.
3. **`succ_shift_invariant_ultrafilter_kills_zfr_set_op_via_orbit_average`**: Conditional kill — any `+1`-shift-invariant ultrafilter on `ω` turns a single unfixed linear order into a `j`-invariant one, dying on the period-2 parity cycle.
4. **`no_ultrafilter_on_omega_is_succ_shift_invariant`**: Pure-`ZF` alternating parity kill — no ultrafilter on `ω` is `+1`-shift invariant.
5. **`no_ultrafilter_on_omega_is_k_shift_invariant_for_any_pos_k`**: Block-parity state-machine kill — no ultrafilter on `ω` is `+(k+1)`-shift invariant for ANY `k : Nat` (zero division/modulo/`omega`).
6. **`orbit_truth_sequence_on_period2_pair_alternates_every_step`**: On any period-2 pair `(a, b)` modulo `E`, `R₀(j^{n+1}(a), j^{n+1}(b)) ↔ ¬ R₀(j^n(a), j^n(b))`.
7. **`period_k_averaged_order_still_dies_both_on_omega_and_on_subsampled_orbit`**: Any `j^{k+1}`-fixed strict linear order dies on a period-2 cycle for `j^{k+1}`.
8. **`laver_self_iterate_composition_reduces_to_base_powers`**: Left-composed Laver self-iterates `C_n = j_n ∘ ⋯ ∘ j₀` collapse identically to `j₀^{n+1}`.
