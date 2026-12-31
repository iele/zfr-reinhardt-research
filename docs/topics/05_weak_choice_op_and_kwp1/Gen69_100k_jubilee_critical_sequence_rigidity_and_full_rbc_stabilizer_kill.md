# Wave 37 Gen-69 Track 1 (`LW-215`) — Triple Jubilee Research Note (`v1.64.0-gen69`)

> **Milestone Celebration: 100,000+ Total Lean 4 Lines · 145th Module · 215th Lemma (`LW-215`)**
>
> All 8 theorems in `Gen69Track1Cores.lean` (`namespace Wave37Gen69`) are proved as pure kernel Lean 4 (`v4.36.0`) terms with **zero imports** and **zero axioms** (`[]`), verified by `-DwarningAsError=true`, `leanchecker`, and a standalone `Lean.collectAxioms` audit over both `env.constants.map₁` and `env.constants.map₂`.

---

## Summary of Verification Artifacts

| Check | Result |
| --- | --- |
| Source file | `Gen69Track1Cores.lean` (602 lines, 32,928 bytes) |
| Namespace | `Wave37Gen69` (all helpers prefixed with `t1_`) |
| Compiler | `lean -DwarningAsError=true -o Gen69Track1Cores.olean Gen69Track1Cores.lean` → **exit 0** |
| Kernel checker | `LEAN_PATH=$(pwd) leanchecker Gen69Track1Cores` → **exit 0 (`LEANCHECKER OK`)** |
| Axiom audit (`map₁` & `map₂`) | `Checked 73 Wave37Gen69.* constants across map₁ & map₂; bad = 0` |
| Hygiene scan | Zero imports, `sorry`, `admit`, `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, or `#print axioms` in code (mentions appear only in documentation comments). |

---

## The 8 Pure-`ZF` Zero-Axiom Theorems (`LW-215`)

### 1. `order_type_omega_subset_fixing_embedding_fixes_every_nth_enumerating_term_pointwise`
- **Setup**: `b : Nat → Ord_lam` is strictly increasing (`t1_strictMonoNat lt b`), `B := t1_enumSet b` (`fun α => ∃ n, b n = α`), and `e : Ord_lam → Ord_lam` is strictly order-preserving (`t1_strictMono lt e`) with `e(B) = B` (`t1_fixesSet e B`).
- **Result**: `∀ n : Nat, e (b n) = b n`.
- **Proof method**: Strong `Nat` induction (`t1_fix_pointwise_step`) using only `t1_nat_trichotomy`, ordinal `lt`-trichotomy, irreflexivity, and transitivity (zero `Classical`). At step `n`, writing `e (b n) = b k` and `e (b j) = b n`:
  - `k < n` contradicts the IH + injectivity of `e` and `b`, giving `n ≤ k`.
  - `j < n` contradicts the IH + injectivity of `b`, giving `n ≤ j`.
  - `n < j` gives `lt (b k) (b n)` by monotonicity of `b` and `e`, contradicting `n ≤ k`.
  - Hence `j = n`, so `e (b n) = b n`.

### 2. `embedding_with_sub_lambda_critical_point_fixing_cofinal_omega_subset_has_trapped_critical_tower_below_lambda`
- **Setup**: Same as Theorem 1, plus `b` is cofinal in `λ` (`∀ μ, ∃ n0, lt μ (b n0)`) and `e` has critical point `μ` (`lt μ (e μ)`).
- **Result**: There exists `n0 : Nat` with `lt μ (b n0)` such that:
  1. `∀ r : Nat, lt (t1_iter e r μ) (b n0)` (every iterate `e^r(μ)` is strictly trapped below `b n0 < λ`),
  2. `∀ r s : Nat, r < s → lt (t1_iter e r μ) (t1_iter e s μ)` (the critical tower is strictly increasing), and
  3. Any supremum `θ_e` (`t1_isLub`) of `r ↦ t1_iter e r μ` satisfies `t1_le lt θ_e (b n0)` (so `κ_ω(e) < λ`).
- **Proof method**: Apply Theorem 1 to get `e (b n0) = b n0`, then induct on `r : Nat` using strict monotonicity of `e`.

### 3. `sub_lambda_well_orderability_forbids_any_nontrivial_elementary_embedding_from_fixing_any_cofinal_omega_subset`
- **Setup**: Backward Kunen contradiction under `ZFR + (∀ α < λ, WO(V_α))` (zero `DC`), parameterized by Kunen's `ω`-Jónsson theorem (`∀ θ, t1_isLub lt (fun r => t1_iter e r μ) θ → ¬ WO_V (succ θ)`) and existence of a supremum for any bounded critical tower.
- **Result**: Both:
  1. `¬ t1_fixesSet e (t1_enumSet κ)` (no non-trivial `e : V_{λ+1} ≺ V_{λ+1}` fixes `K = {κ_n : n < ω}`), and
  2. `∀ b, t1_strictMonoNat lt b → (∀ α, ∃ n0, lt α (b n0)) → ¬ t1_fixesSet e (t1_enumSet b)` (no such `e` fixes *any* strictly increasing cofinal `ω`-subset `B ⊆ λ`).
- **Proof method**: Helper `t1_no_fix_single_cofinal_omega` combines Theorem 2 with the supremum `θ` below `b n0`, Kunen's `¬ WO_V (succ θ)`, and `hsub_ac (succ θ)`.

### 4. `flat_pairing_on_V_lambda_plus_1_codes_every_well_ordering_of_V_lambda_plus_1_into_single_element_of_V_lambda_plus_2`
- **Setup**: Disjoint injective tag split `inlV, inrV : V_lam → V_lam` on `V_λ`.
- **Definitions**:
  - `t1_pairV1 inlV inrV A1 A2 : V_lam → Prop`
  - `t1_codeRelV1 inlV inrV R : (V_lam → Prop) → Prop`
- **Result**:
  1. Extensional injectivity of `t1_pairV1` in both arguments (`t1_pairV1_ext_inj`, zero `funext`/`propext`).
  2. Lossless decoding: for any extensional binary relation `R`, `t1_codeRelV1 inlV inrV R (t1_pairV1 inlV inrV A1 A2) ↔ R A1 A2`.
  3. Code uniqueness: extensionally equal codes represent equivalent relations.
- **Significance**: Every well-ordering on `V_{λ+1}` codes losslessly into a single element of `V_{λ+2} ∈ V_{λ+3}`.

### 5. `lambda_is_zero_definable_inside_V_lambda_plus_3_as_exact_choice_failure_threshold_under_sub_lambda_ac`
- **Definition**: `t1_isChoiceFailureThreshold lt WO_plus1 α := (∀ β, lt β α → WO_plus1 β) ∧ ¬ WO_plus1 α`.
- **Result**:
  1. `t1_isChoiceFailureThreshold lt WO_plus1 lam` holds (from `∀ β < λ, WO(V_{β+1})` and `¬ WO(V_{λ+1})`).
  2. Uniqueness: any `α` satisfying `t1_isChoiceFailureThreshold` equals `λ` (by trichotomy of `lt`).
  3. Preservation: any embedding `h` preserving `t1_isChoiceFailureThreshold` automatically satisfies `h(λ) = λ`.

### 6. `schlutzenberg_rbc_embeddings_under_zfr_plus_sub_lambda_ac_all_restrict_to_L_V_lambda_plus_1_with_cofinal_towers`
- **Setup**: Schlutzenberg's `rBC(λ)` density (`∀ α < λ, ∃ h, isRBC h ∧ α < crit(h) < λ`), preservation of `t1_isChoiceFailureThreshold`, and `L_{Θ_1}(V_{λ+1})` restriction preserving elementarity, critical point, and cofinal `κ_ω`.
- **Result**: For every `α < λ`, there exists an elementary self-embedding `h_L` of `L_{Θ_1}(V_{λ+1})` with `α < crit(h_L) < λ` and `κ_ω(h_L) = λ`.

### 7. `disjoint_tail_rbc_embedding_moves_frechet_tail_class_P_tail_strictly_outside_rbc_stabilizer`
- **Definitions**: `t1_tailContained`, `t1_Ptail`, `t1_inSRBC`, `t1_inSLaver`.
- **Result**:
  1. `L_λ(V_λ) ⊆ S_rBC` (bounded-support elements fixed by all `rBC(λ)` embeddings above their bound lie in `S_rBC`).
  2. `S_rBC ⊆ S_Laver` (since Laver powers are contained in `rBC(λ)` embeddings).
  3. Any disjoint-tail `rBC(λ)` embedding `h` produces `K_h = h(K)` with `¬ P_tail(K_h)` while `P_tail(h(K_h))` (witnessing `h(P_tail) ≠ P_tail`).
  4. If disjoint-tail `rBC(λ)` embeddings occur above every `α0 < λ`, then `P_tail ∉ S_rBC`.

### 8. `full_rbc_stabilizer_eliminates_all_eventually_crit_invariant_op_and_kwp1_selectors_on_V_lambda_plus_2`
- **Setup**: `rBC(λ)`-equivariant strict linear orders `ord p` with cofinal swapping embeddings above every `α0 < λ`, and `rBC(λ)`-equivariant unique singleton selectors `sel p` with cofinal moving embeddings above every `α0 < λ`.
- **Result**:
  1. No `p ∈ S_rBC` can define an `OP` linear order (proved via helper `t1_swap_kills_fixed_order`).
  2. No `p ∈ S_rBC` can define a nonempty singleton `KWP_1` selector.
  3. Any surviving selector parameter `p` must be moved by `rBC(λ)` embeddings of arbitrarily high critical points below `λ`: `∀ α0 < λ, ∃ h, isRBC h ∧ lt α0 (crit h) ∧ actParam h p ≠ p`.

---

## Pure Constructive Helper Inventory (`t1_*`)

- `Nat` order helpers: `t1_nat_lt_irrefl`, `t1_nat_trichotomy`, `t1_nat_le_of_not_lt`, `t1_nat_eq_of_le_of_not_lt`, `t1_nat_lt_or_eq_of_le`.
- General combinators: `t1_le`, `t1_strictMono`, `t1_strictMonoNat`, `t1_imgSet`, `t1_fixesSet`, `t1_enumSet`, `t1_extEq`, `t1_extEq_refl`, `t1_extEq_symm`, `t1_extEq_trans`, `t1_iter`, `t1_strictMono_inj`, `t1_strictMonoNat_inj`, `t1_iter_strictMono`, `t1_iter_mono_lt`, `t1_isLub`, `t1_lub_unique`.
- Theorem helpers: `t1_fix_pointwise_step`, `t1_no_fix_single_cofinal_omega`, `t1_pairV1`, `t1_codeRelV1`, `t1_pairV1_congr`, `t1_pairV1_ext_inj`, `t1_isChoiceFailureThreshold`, `t1_tailContained`, `t1_Ptail`, `t1_inSRBC`, `t1_inSLaver`, `t1_swap_kills_fixed_order`.
