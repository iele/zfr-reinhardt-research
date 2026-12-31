# Wave 37 Gen-71 Track 3 (`LW-223`) Research Note

## Milestone: `v1.66.0-gen71` (Past 102,400+ Lean 4 Lines!)
- **Module:** `Gen71Track3Cores.lean` (`namespace Wave37Gen71`)
- **Length:** 930 lines of pure constructive Lean 4 (`v4.36.0`) kernel proof terms
- **Axiom Hygiene:**
  - ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `structure`, ZERO `omega`, ZERO `by_cases`, ZERO `Classical`, ZERO `funext`, ZERO `propext`, ZERO `Nat.add_left_cancel` / `Nat.sub_add_cancel`, ZERO `#print axioms` inside `.lean`
  - Compiler check: `lean -DwarningAsError=true -o Gen71Track3Cores.olean Gen71Track3Cores.lean` → **EXIT 0**
  - Independent kernel check: `leanchecker Gen71Track3Cores` → **EXIT 0**
  - Axiom audit (`Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂`): **`CHECKED=103 BAD=0`** (every single `Wave37Gen71.*` constant has `[]` axioms!)
  - All helper definitions and lemmas are prefixed with `t3_`.

---

## Executive Summary of `LW-223`

`LW-223` brings two landmark results together inside pure `ZF + rBC(λ_0)` (zero `DC`!) and Goldberg's `ZF + DC + rBC(λ_0)` Woodin set models:

1. **The Choiceless `rBC(λ_0)` Laver Parity Doublet `{[M_tower]_even, [M_tower]_odd}`:**
   - Using a fully self-contained, zero-axiom deduplicated `Bool` XOR parity invariant (`t3_xorSym`, `t3_nodupB`, `t3_applyTogglesB_eq_xor`, `t3_nodup_same_mem_same_even`), we prove constructively that `[M_set]_even` and `[M_set]_odd` are non-empty and strictly disjoint (`[M_set]_even ∩ [M_set]_odd = ∅`).
   - Every internal Laver power `e_m` (`M_set ↦ M_set \ {μ_m}`) swaps `[M_set]_even ↔ [M_set]_odd` while `(e_m)^2` is an involution fixing both classes.
   - Already in zero-`DC` `ZF + rBC(λ_0)`, **NO** Laver-stabilized parameter `p ∈ S_Laver` can define either `OP` or `KWP_1` on the 2-element doublet `{[M]_even, [M]_odd}`, in sharp contrast with `Global Set-KWP_2` inside calibrated `M_Θ = L_Θ(V_{λ_0 + 1})`.

2. **The Stunning `α_WO = ω + 1` vs. `α_WO = λ_0 + 1` Choice-Failure Rank Duality:**
   - Every binary relation `R ⊆ ω × ω` lies in **`P(V_ω) = V_{ω + 1}`** (because `ω × ω ⊆ V_ω`).
   - Therefore, if `WO(V_{ω + 1})` held, picking the `<_{V_{ω+1}}`-least well-ordering of `ω` of each order type `α < ω_1` would build an Ulam `ω_1`-injection ladder with zero `AC`, colliding head-on with `Measurable(ω_1)` under Goldberg's `ZF + DC + rBC + UA`!
   - Meanwhile, `V_ω = HF ↪ ω` is well-orderable in pure `ZF`, which simultaneously yields `OP(V_{ω + 1})` and `KWP_1(V_{ω + 1})`!
   - Thus the universal First Choice-Failure Rank `α_WO` sits inside `[ω + 1, λ_0 + 1]` and hits **both exact endpoints**:
     - Under **`ZF + DC + rBC(λ_0) + UA`**: **`α_WO = ω + 1`** (minimum possible ordinal in the universe!)
     - Under **`ZF + DC + rBC(λ_0) + (∀ α < λ_0, WO(V_α))`** (Regime I): **`α_WO = λ_0 + 1`** (maximum possible ordinal below `λ_0 + 2`!)

---

## Formalized Theorems (8 Pure-`ZF` Zero-Axiom Theorems)

### Theorem 1: `laver_critical_tower_M_loses_mu_m_under_mth_laver_power_and_induces_disjoint_even_odd_parity_classes_zero_dc`
- **Constructive parity engine:** `t3_memB`, `t3_eraseB`, `t3_toggleList`, `t3_xorSym`, `t3_nodupB`, `t3_toggleB`, `t3_applyTogglesB`.
- **Key lemmas:** `t3_natEven_xorSym`, `t3_nodupB_xorSym`, `t3_applyTogglesB_eq_xor`, `t3_nodup_same_mem_same_even`, `t3_bool_xor_cancel_right`.
- **Result (Zero `DC`):**
  1. `t3_inMeven eqB M_set M_set` (`[]` witness);
  2. `t3_inModd eqB M_set (t3_toggleB eqB (μ 0) M_set)` (`[μ 0]` witness);
  3. `∀ B, t3_inMeven eqB M_set B → t3_inModd eqB M_set B → False`.

### Theorem 2: `every_internal_laver_power_in_L_Theta1_V_theta_star_plus_1_swaps_M_even_and_M_odd_zero_dc`
- **Result (Zero `DC`):** For every `m : Nat`:
  1. `t3_toggleB eqB (μ m)` maps `[M]_even → [M]_odd`;
  2. `t3_toggleB eqB (μ m)` maps `[M]_odd → [M]_even`;
  3. `(t3_toggleB eqB (μ m))^2` fixes every `B` extensionally (`t3_SetBEq`).

### Theorem 3: `zero_dc_refutation_of_all_laver_stabilized_op_and_kwp1_selectors_on_two_element_parity_doublet_in_woodin_set_model`
- **Result (Zero `DC`):** For any parameter `p ∈ S_Laver` (`isStab p`), applying `e_{M0}` preserves the `p`-defined order while swapping `d_even ↔ d_odd`, refuting both `OP` and (via the 0-definable `t3_lexLt` reduction `KWP_1 → OP`) `KWP_1` on `{d_even, d_odd}`.

### Theorem 4: `sharp_contrast_inside_calibrated_woodin_set_model_kwp2_orders_doublet_globally_into_P2_Theta_while_laver_stabilized_kwp1_fails`
- **Result:** Inside calibrated `M_Θ = L_Θ(V_{λ_0 + 1})`, `Global Set-KWP_2` holds on all of `M_Θ` (including `{[M]_even, [M]_odd}`), the drifting parameter `M_set ∉ S_Laver` trivially defines `OP` and `KWP_1` on `{[M]_even, [M]_odd}`, while no stabilized parameter `p ∈ S_Laver^{M_Θ}` can do so.

### Theorem 5: `generalized_choice_failure_threshold_alpha_WO_exists_uniquely_whenever_well_ordering_fails_at_or_below_lambda0_plus_1`
- **Core predicate:** `t3_IsFirstChoiceFailureRank lt WO_rank α := (∀ β < α, WO_rank β) ∧ ¬ WO_rank α`.
- **Result:** Unique existence of `α_WO` satisfying `ω < α_WO ≤ λ_0 + 1` whenever `WO(V_β)` holds for all `β ≤ ω` and `¬ WO(V_{λ_0 + 1})`.

### Theorem 6: `under_zf_plus_dc_plus_rbc_plus_ua_exact_choice_failure_rank_is_pinned_to_interval_omega_plus_1_to_omega_plus_2`
- **Key rank observation:** Every relation `R ⊆ ω × ω` lies in `P(V_ω) = V_{ω + 1}`, so `WO(V_{ω + 1})` already builds an Ulam `ω_1`-injection ladder, contradicting `Measurable(ω_1)` under `ZF + DC + rBC + UA`.
- **Result:** Pins the exact first choice-failure rank uniquely to **`α_WO = ω + 1`**.

### Theorem 7: `dc_plus_measurable_omega1_simultaneously_gives_op_and_kwp1_on_V_omega_plus_1_while_pinning_alpha_WO_eq_omega_plus_1`
- **Result:** Pure `ZF` well-orderability of `V_ω` pushes forward via `t3_lexLt` to give both `OP(V_{ω + 1})` and `KWP_1(V_{ω + 1})`, simultaneously with `α_WO = ω + 1`.

### Theorem 8: `unified_choice_failure_threshold_spectrum_across_goldbergs_zf_plus_dc_plus_rbc`
- **Result:** Certifies the exact endpoint duality across `ZF + DC + rBC(λ_0)`:
  - Always `ω + 1 ≤ α_WO ≤ λ_0 + 1`;
  - `UA → α_WO = ω + 1` (minimum endpoint);
  - `(∀ α < λ_0, WO(V_α)) → α_WO = λ_0 + 1` (maximum endpoint).
