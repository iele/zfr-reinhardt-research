# Wave 37 Gen-71 Track 1 (`LW-221`) — The Laver Parity Doublet (`v1.66.0-gen71`)

> **Milestone: Continuing Past 102,400+ Total Lean 4 Lines · `v1.66.0-gen71`**
>
> All 8 theorems in `Gen71Track1Cores.lean` (`namespace Wave37Gen71`) are proved as pure kernel Lean 4 (`v4.36.0`) terms with **zero imports** and **zero axioms** (`[]`), verified by `-DwarningAsError=true`, `leanchecker`, and a standalone `Lean.collectAxioms` audit over both `env.constants.map₁` and `env.constants.map₂` (`176` constants checked, `bad = 0`).

---

## Summary of Verification Artifacts

| Check | Result |
| --- | --- |
| Source file | `Gen71Track1Cores.lean` (636 lines, 31,730 bytes) |
| Namespace | `Wave37Gen71` (all helpers prefixed with `t1_`) |
| Compiler | `lean -DwarningAsError=true -o Gen71Track1Cores.olean Gen71Track1Cores.lean` → **exit 0** |
| Kernel checker | `LEAN_PATH=$(pwd) leanchecker Gen71Track1Cores` → **exit 0 (`LEANCHECKER OK`)** |
| Axiom audit (`map₁` & `map₂`) | `Checked 176 Wave37Gen71.* constants across map₁ & map₂; bad = 0` |
| Hygiene scan | Zero imports, `sorry`, `admit`, `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, or `#print axioms` in code (mentions appear only in documentation comments). |

---

## The 8 Pure-`ZF` Zero-Axiom Theorems (`LW-221`)

### 1. `single_point_toggle_chain_from_K_splits_into_nonempty_even_and_odd_parity_classes`
- Defines single-point symmetric difference `t1_toggle`, recursive toggle-step reachability `t1_stepsFrom`, and the two parity classes:
  - `t1_inKeven K B := ∃ d : Nat, t1_stepsFrom K (d + d) B`
  - `t1_inKodd K B := ∃ d : Nat, t1_stepsFrom K (d + d + 1) B`
- Proves constructively that `K ∈ [K]_even`, `t1_toggle K γ0 ∈ [K]_odd`, and double-toggle cancellation holds (`t1_toggle_involutive` is also proved constructively given decidable equality on `Ord_lam` and decidability of `B α`).

### 2. `constructive_bool_xor_parity_invariant_proves_even_and_odd_toggle_classes_are_strictly_disjoint`
- Builds a complete, self-contained constructive `Bool`-XOR parity library over `t1_List` (with `set_option genInjectivity false`):
  - `t1_memB`, `t1_dedup`, `t1_NoDup`, `t1_memB_true_iff`, `t1_mem_dedup`, `t1_NoDup_dedup`
  - `t1_parity`, `t1_parity_double`, `t1_parity_odd`
  - `t1_listParityB`, `t1_xorDiff`, `t1_xorDiff_eqB`, `t1_xorDiff_xor`, `t1_xorDiff_listParityB`
- Combines an even chain `L1` and an odd chain `L2` via `t1_chain_symm` and `t1_stepsWithList_append` into an odd-length round-trip `Ltot` from `K` to `K`.
- Evaluating `t1_xorDiff` on the deduplicated list `U := t1_dedup eqB Ltot` yields `false = t1_parity (t1_len Ltot) = true`, proving:
  - `∀ B, t1_inKeven K B → t1_inKodd K B → False` (`[K]_even ∩ [K]_odd = ∅`), and
  - `¬ (∀ B, t1_inKeven K B ↔ t1_inKodd K B)` (strict distinctness in `V_{λ+2}^{L(V_{λ+1})}`).

### 3. `every_laver_power_swaps_even_and_odd_parity_halves_while_fixing_their_union_and_unordered_pair`
- Proves that under every Laver power `ê_m` swapping `[K]_even ↔ [K]_odd`:
  - `t1_inKeven K (e_B m B) ↔ t1_inKodd K B`,
  - `t1_inKodd K (e_B m B) ↔ t1_inKeven K B`, and
  - `ê_m ∘ ê_m` fixes both `[K]_even` and `[K]_odd`.

### 4. `no_parameter_in_persistent_laver_stabilizer_can_linearly_order_the_two_element_parity_doublet`
- 4-line pure kernel refutation: any parameter `p ∈ S_Laver` (`actP M p = p`) defining an `ê_M`-elementary binary relation `lt_p p` that is asymmetric and connected on the swapped doublet `{K_even, K_odd}` yields `False`.

### 5. `no_parameter_in_persistent_laver_stabilizer_can_define_any_kwp1_injection_of_parity_doublet_into_powerset_of_ordinals`
- Outright `False` refutation even against **unbounded** `P(Ord)`-valued `KWP_1` injections:
  - Defines the 0-definable lexicographic order `t1_lexOrd lt (F_p p)`.
  - Proves `t1_lexOrd` is asymmetric using ordinal trichotomy (`hlt_trich`).
  - Because the existential witness `δ` is bound inside the first-order formula `t1_lexOrd`, elementarity of `ê_M` preserves `t1_lexOrd` even when `δ_* ≥ κ_M = crit(e_ord M)`.
  - Applying Theorem 4 immediately yields `False`.

### 6. `second_order_km_plus_tr_eliminates_all_laver_stabilized_class_kwp1_and_op_selectors_on_parity_doublet`
- Instantiates Theorems 4–5 directly for Goldberg's MathOverflow `#512602` (`KM + TR`): no parameter `p ∈ S_Laver^V` (including `L_λ(V_λ)` and `P_tail`) can define a class linear order or class `KWP_1` map on `{[K]_even, [K]_odd}`.

### 7. `drifting_generator_K_itself_trivially_orders_and_kwp1_injects_parity_doublet_pinning_exact_parameter_cliff`
- Sharp contrast at `p = K ∉ S_Laver`: the membership predicate `X ↦ X K` holds on `K_even` and fails on `K_odd` (by Theorem 2), trivially defining both a strict linear order and a `KWP_1` injection `{[K]_even, [K]_odd} ↪ P(1)` inside `M_K = L(V_λ ∪ {K})`.

### 8. `infinite_family_of_shifted_tail_parity_doublets_across_arbitrary_disjoint_omega_sequences_in_lambda`
- Generalizes Theorems 4–5 to any indexed family of `ω`-sequences `B_i` whose parity halves `{[B_i]_even, [B_i]_odd}` are swapped by every Laver power `ê_m`.
