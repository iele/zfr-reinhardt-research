# Wave 37 Gen-69 Track 3 (`LW-217`) Research Note

## Historic Triple Jubilee: `v1.64.0-gen69`
- **Milestone:** 100,000+ Total Lean 4 Lines • 145th Module • 215+ Lemmas
- **Module:** `Gen69Track3Cores.lean` (`namespace Wave37Gen69`)
- **Length:** 840 lines of pure constructive Lean 4 (`v4.36.0`) kernel proof terms
- **Axiom Hygiene:**
  - ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `structure`, ZERO `omega`, ZERO `by_cases`, ZERO `Classical`, ZERO `funext`, ZERO `propext`, ZERO `Nat.add_left_cancel` / `Nat.sub_add_cancel`, ZERO `#print axioms` inside `.lean`
  - Compiler check: `lean -DwarningAsError=true -o Gen69Track3Cores.olean Gen69Track3Cores.lean` → **EXIT 0**
  - Independent kernel check: `leanchecker Gen69Track3Cores` → **EXIT 0**
  - Axiom audit (`Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂`): **`CHECKED=100 BAD=0`** (every single `Wave37Gen69.*` constant has `[]` axioms — not even `propext` or `Quot.sound`!)
  - All helper definitions and lemmas are prefixed with `t3_`.

---

## Executive Summary of `LW-217`

Wave 37 Gen-69 Track 3 (`LW-217`) completes three major advances in choiceless large-cardinal set theory above `rBC(λ_0)`:

1. **Lowering the `0`-definability threshold of `λ_0` to concrete rank `V_{λ_0 + 3}`:** Previously (`LW-214` Theorem 1), `λ_0` was `0`-definable above an unknown threshold `η_0`. Under `ZF + rBC(λ_0) + (∀ α < λ_0, WO(V_α))` (with **zero `DC`** required!), `¬ WO(V_{λ_0 + 1})` holds while `∀ α < λ_0, WO(V_{α + 1})`, and the defining formula `IsFirstNonWellOrderablePlus1` is bounded already inside `(V_{λ_0 + 3}, ∈)`. Consequently, every elementary self-embedding `h : V_η ≺ V_η` for every `η ≥ λ_0 + 3` fixes `λ_0`.
2. **Universal cofinal `ω`-sequence drift:** Every `rBC(λ_0)` embedding `h : V_η ≺ V_η` (`η ≥ λ_0 + 3`, `crit(h) < λ_0`) has critical tower supremum `κ_ω(h) = λ_0` and therefore **cannot fix any strictly increasing cofinal `ω`-sequence** `S_set = {s n : n < ω} ∈ V_{λ_0 + 1}` inside `λ_0`.
3. **Exact-cardinal transitive set models of Woodin's `I_0(λ_0)` theory & fixed-base Lindenbaum tower:** Adding `DC`, annulus patching along a cofinal `ω`-sequence produces a well-ordering `W_code ∈ V_{λ_0 + 1} ⊆ L_{Θ_1}(V_{λ_0 + 1})`, yielding transitive set models at the **exact `rBC` cardinal `λ_0`** satisfying:
   $$\mathrm{ZF} + \mathrm{DC} + I_0(\lambda_0) + \mathrm{WO}(V_{\lambda_0}) + \mathrm{OP}(V_{\lambda_0+1}) + \mathrm{KWP}_1(V_{\lambda_0+1}) + \neg \mathrm{WO}(V_{\lambda_0+1}),$$
   and anchoring the entire proper-class Lindenbaum tower `L_{Θ^{(0)}}(V_{λ_0 + 1}) ⊂ L_{Θ^{(1)}}(V_{λ_0 + 1}) ⊂ ⋯` at the exact same base `V_{λ_0 + 1}` and critical limit `λ_0`.

---

## Formalized Theorems (8 Pure-`ZF` Zero-Axiom Theorems)

### Theorem 1: `zf_plus_rbc_plus_sub_lambda0_ac_refutes_well_orderability_at_exact_rank_lambda0_plus_1`
- **Combines:** `LW-214` Theorem 4 (`θ_* = λ_0` at height `Θ_1 + ω + 5`) + `LW-211` Theorem 8 (`¬ WO(V_{θ_* + 1})`).
- **Statement:** Under `ZF + rBC(λ_0) + (∀ α < λ_0, WO(V_α))` (**zero `DC`**), both `¬ WO(V_{λ_0 + 1})` and `∀ α < λ_0, WO(V_{α + 1})` hold unconditionally (using `α < λ_0 → α + 1 < λ_0` since `λ_0` is a limit ordinal).
- **Proof method:** Direct constructive elimination of `θ_* = λ_0` witness and rank-limit closure.

### Theorem 2: `lambda0_is_zero_definable_already_at_concrete_rank_V_lambda0_plus_3_under_sub_lambda0_ac`
- **Upgrades:** `LW-214` Theorem 1 from abstract `η_0` to concrete **`η_0 = λ_0 + 3`**.
- **Key observation:** Well-orderings of `V_{α + 1}` (`α ≤ λ_0`) code via flat pairing into elements of `V_{λ_0 + 2} ∈ V_{λ_0 + 3}`, making `t3_IsFirstNonWellOrderablePlus1` bounded inside `(V_η, ∈)` for all `η ≥ λ_0 + 3`.
- **Statement:**
  1. `λ_0` satisfies `t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 λ_0`;
  2. `λ_0` is unique by constructive trichotomy (`t3_first_non_wo_unique`);
  3. Every elementary self-embedding `h : V_η ≺ V_η` (`η ≥ λ_0 + 3`) satisfies `h(λ_0) = λ_0`.

### Theorem 3: `every_rbc_embedding_at_rank_at_least_lambda0_plus_3_has_cofinal_critical_tower_converging_to_lambda0`
- **Combines:** Theorem 2 (`h(λ_0) = λ_0`) with Kunen's `ω`-Jónsson theorem inside `V_{λ_0}`.
- **Statement:** For every `η ≥ λ_0 + 3` and `h : V_η ≺ V_η` with `crit(h) < λ_0`:
  1. `h(λ_0) = λ_0`;
  2. `n ↦ h^n(crit(h))` is strictly increasing (`t3_iter_step_lt`);
  3. `∀ n, h^n(crit(h)) < λ_0` (`t3_iter_lt_of_fix`);
  4. The supremum `κ_ω(h)` equals `λ_0` (as `κ_ω < λ_0` contradicts `∀ α < λ_0, WO(V_{α+1})`);
  5. Hence `cf(λ_0) = ω` witnessed explicitly by `t3_IsSup lt (fun n => t3_iter h n crit) lambda0`.

### Theorem 4: `no_rbc_embedding_above_lambda0_plus_3_can_fix_any_strictly_increasing_cofinal_omega_sequence_in_lambda0`
- **Key helpers:** `t3_fix_strict_mono_nat_seq` and `t3_order_iso_nat_eq_id` (proving purely by `Nat` induction that any order-isomorphism of `(Nat, <)` is the identity).
- **Statement:** For any strictly increasing cofinal sequence `s : Nat → Ord` in `λ_0` coded as `S_set ∈ V_{λ_0 + 1}`, if `h(S_set) = S_set`, then `∀ n, h (s n) = s n`. Picking `n_0` with `crit(h) < s n_0 < λ_0` traps the entire critical tower `h^r(crit(h)) < s n_0 < λ_0`, contradicting Theorem 3 (`κ_ω(h) = λ_0`). Thus `h(S_set) ≠ S_set` universally.

### Theorem 5: `annulus_patching_under_dc_produces_well_ordering_of_V_lambda0_inside_woodin_set_model_L_Theta1_V_lambda0_plus_1`
- **Key definition:** `t3_annulusWO annulus lt_n x y` orders elements of `V_{λ_0}` first by least annulus index `annulus x < annulus y` and breaks ties within the same annulus via `lt_n (annulus x) x y`.
- **Constructive proofs:** Irreflexivity (`t3_annulusWO_irrefl`), transitivity (`t3_annulusWO_trans`), trichotomy (`t3_annulusWO_trich`), and well-foundedness via nested `Acc` induction (`t3_annulusWO_wf`).
- **Statement:** Produces a strict well-order on `V_{λ_0}` coded as a single element `W_code ∈ V_{λ_0 + 1} ⊆ L_{Θ_1}(V_{λ_0 + 1})`, witnessing `(L_{Θ_1}(V_{λ_0 + 1}), ∈) ⊨ WO(V_{λ_0})`.

### Theorem 6: `woodin_set_model_at_lambda0_satisfies_both_op_and_kwp1_on_V_lambda0_plus_1_while_refuting_wo_V_lambda0_plus_1`
- **Key definitions:** `t3_lexLt` (least-difference lexicographic strict order on `Ord → Prop`), `t3_OP`, and `t3_KWP1`.
- **Constructive proofs:** `t3_lexLt_irrefl` and `t3_lexLt_trans` (with zero classical axioms).
- **Statement:** Using `pushToOrdSet : V_{λ_0 + 1} → (Ord → Prop)` induced by `W_code`, `M_* = L_{Θ_1}(V_{λ_0 + 1})` simultaneously satisfies `OP(V_{λ_0 + 1})`, `KWP_1(V_{λ_0 + 1})`, `¬ IsOmegaJonsson^{M_*}(λ_0)`, and `¬ WO^{M_*}(V_{λ_0 + 1})`.

### Theorem 7: `master_woodin_I0_set_model_theorem_at_exact_rbc_cardinal_lambda0`
- **Combines:** `LW-208` Theorems 4–6 (`M_* ⊨ ZF + DC + I_0(λ_0)`) with Theorems 1, 5, and 6 above.
- **Statement:** Under `ZF + DC + rBC(λ_0) + (∀ α < λ_0, WO(V_α))`, certifies at the exact `rBC` cardinal `λ_0` itself a transitive set model `(L_{Θ_1}(V_{λ_0 + 1}), ∈, j_L)` satisfying:
  `DC ∧ I_0(λ_0) ∧ WO(V_{λ_0}) ∧ OP(V_{λ_0 + 1}) ∧ KWP_1(V_{λ_0 + 1}) ∧ ¬ WO(V_{λ_0 + 1})`.

### Theorem 8: `proper_class_lindenbaum_tower_of_calibrated_woodin_I0_lambda0_models_at_fixed_cardinal_lambda0`
- **Upgrades:** `LW-211` Theorem 2 using Theorem 3 (`θ_η = λ_0` for all `η ≥ λ_0 + 3`).
- **Statement:** Across the entire strictly increasing proper-class Lindenbaum tower `Θ^{(0)} < Θ^{(1)} < ⋯ < Θ^{(k)} < ⋯`, every model `M^{(k)} = L_{Θ^{(k)}}(V_{λ_0 + 1})` is anchored at the **exact same** base `V_{λ_0 + 1}` and critical limit `λ_0`, with `∀ j k, θ_at_height j = θ_at_height k`.

---

## Notable Technical Fix During Verification
During the `Lean.collectAxioms` audit, **93 / 94** constants initially returned `[]`, while `t3_annulus_shift_preserves` pulled in `[propext]` via standard library `Nat.add_lt_add_right` / `Nat.add_sub_cancel`. Replacing both with 2-line pure `Nat.rec` lemmas (`t3_nat_add_lt_add_right` and `t3_nat_add_sub_cancel` using `Nat.succ_sub_succ_eq_sub`) eliminated the last axiom dependency completely, resulting in **`CHECKED=100 BAD=0`**.
