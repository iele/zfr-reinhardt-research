# Wave 37 Gen-68 Track 1 (`LW-212`): Annulus Patching, Exact 1-Powerset Boundary in `L(V_{λ+1})`, & Setwise Laver Invariance of `M_K`

- **Artifact:** `./Gen68Track1Cores.lean` (544 lines, namespace `Wave37Gen68`, zero imports, all helpers `t1_`-prefixed)
- **Toolchain:** Lean `4.36.0` (`x86_64-unknown-linux-gnu`)
- **Verification:**
  - `lean -DwarningAsError=true -o Gen68Track1Cores.olean Gen68Track1Cores.lean` → **exit 0 (0 warnings, 0 errors)**
  - `leanchecker Gen68Track1Cores` → **`LEANCHECKER_OK` (exit 0)**
  - Standalone `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` → **`TOTAL_CHECKED=22 BAD=0`** (every `Wave37Gen68.*` constant has strictly `[]` axioms—not even `propext`, `Quot.sound`, or `Classical.choice`).

---

## 1. Helper Definitions & Constructive `Nat` Arithmetic (`t1_`-prefixed)

| Identifier | Role |
| --- | --- |
| `t1_natSplit` | Pure `Nat.rec` trichotomy: `∀ n m : Nat, n < m ∨ ∃ r : Nat, n = m + r`. |
| `t1_natConn` | Pure constructive `Nat` trichotomy: `a = b ∨ a < b ∨ b < a`. |
| `t1_annulusWO` | Annulus-patched strict well-ordering on `V_λ` from `stageIdx` and `ltStage`. |
| `t1_relCode` | Flat relation code in `V_{λ+1} = P(V_λ)` via injective pairing `pairV : V_λ × V_λ → V_λ`. |
| `t1_pushSub` | Forward push `ξ ↦ ∃ x, A x ∧ enumOrd x = ξ` of subsets of `V_λ` to subsets of `Ord_theta`. |
| `t1_lexSubOrd` | 0-definable least-difference lexicographic strict order on `Ord_theta → Prop`. |
| `t1_puncture` / `t1_restore` | Single-ordinal puncture `B \ {γ}` and restoration `C ∪ {γ}`. |
| `t1_fiberK` | Canonical least-ordinal fiber `{a : V_λ \| π_K (xiMinK x) a = x}` inside `P(V_λ)^{M_K}`. |
| `t1_lexOrderK` | Induced strict lexicographic order on `M_K` from `(Ord, ltOrd)` and `ltV1`. |
| `t1_globalKwp1_K` | Induced global `KWP₁` injection on `M_K` from `xiMinK` and `F1`. |

---

## 2. Summary of the 8 Zero-Axiom Theorems

1. **`countable_choice_on_critical_stages_patches_annular_well_orderings_into_global_well_ordering_of_V_lambda`**
   Proves constructively that `t1_annulusWO stageIdx ltStage` is irreflexive, transitive, connected on `x ≠ y`, and well-founded (every inhabited `S : V_λ → Prop` has a minimal element), certifying `(∀ α < λ, WO(V_α)) + AC_ω ⊢ WO(V_λ)`.

2. **`well_ordering_of_V_lambda_codes_into_V_lambda_plus_1_and_injects_V_lambda_into_ordinals_inside_L_V_lambda_plus_1`**
   Shows constructively that any binary relation `R` on `V_λ` codes losslessly into one element `t1_relCode pairV R ∈ V_{λ+1} ⊆ L(V_{λ+1})`, paired with the injective ordinal enumeration `enumOrd : V_λ → Ord_theta`.

3. **`well_orderability_of_V_lambda_implies_both_op_and_kwp1_hold_on_V_lambda_plus_1_inside_L_V_lambda_plus_1`**
   Using `enumOrd : V_λ → Ord_theta` injective, proves constructively that `t1_pushSub enumOrd` is extensionally injective (`KWP₁(V_{λ+1})`) and that pulling back `t1_lexSubOrd` yields a strict linear order on `V_{λ+1}` (`OP(V_{λ+1})`), establishing `WO(V_λ) ⊢ L(V_{λ+1}) ⊨ OP(V_{λ+1}) ∧ KWP₁(V_{λ+1})`.

4. **`sharp_one_powerset_boundary_inside_L_V_lambda_plus_1_under_zfr_plus_omega_dc_and_sub_lambda_ac`**
   Packages Theorems 1–3 with `LW-209` Theorem 6 (`¬WO(V_{λ+1})^{L(V_{λ+1})}`) and `LW-206` Theorems 3–4 into the exact 1-powerset boundary certificate: inside `L(V_{λ+1})`, `WO(V_λ)`, `OP(V_{λ+1})`, and `KWP₁(V_{λ+1})` hold, `WO(V_{λ+1})` fails, and global `Set-OP` / `Set-KWP₁` reduce strictly to `V_{λ+2}^{L(V_{λ+1})}`.

5. **`mutual_one_step_definability_of_K_and_punctured_K_over_V_lambda_makes_M_K_setwise_invariant_under_all_laver_powers`**
   Proves constructively (via explicit decidable equality `hDecEq`, zero `Classical`) that restoring `κ_m` into `K \ {κ_m}` recovers `K` extensionally (`t1_restore (t1_puncture K (κ m)) (κ m) α ↔ K α`), yielding `inGen (e_m(K)) ↔ inGen K` and setwise Laver invariance `∀ m x, inMK x → inMK (e_act m x)` of `M_K = L(V_λ ∪ {K})`.

6. **`global_set_op_and_set_kwp1_inside_M_K_collapse_one_rank_lower_to_powerset_of_V_lambda_in_M_K`**
   Proves constructively that `t1_lexOrderK` (irreflexive, transitive, connected on `x ≠ y`) and `t1_globalKwp1_K` (injective on `MKSet`) collapse global `Set-OP` and `Set-KWP₁` of `M_K` one full rank lower than `L(V_{λ+1})`, directly to `P(V_λ)^{M_K}`.

7. **`any_relative_constructible_extension_by_laver_stabilized_predicates_keeps_lambda_regular_and_omits_K`**
   Records the sharp separation between `S_Laver`-parameterized extensions `L(V_λ)[A_pred]` (where `λ` stays regular and `K ∉ L(V_λ)[A_pred]`) and `M_K` (where `K ∈ M_K`), proving `L(V_λ)[A_pred] ≠ M_K`.

8. **`transitive_closure_obstruction_proves_frechet_tail_class_P_tail_is_strictly_omitted_from_L_V_lambda_and_all_laver_stabilized_predicate_models`**
   Proves constructively by transitivity that because `K ∈ P_tail` (`LW-209` Thm 3) and `K ∉ L(V_λ)[A_pred]` (Theorem 7), `P_tail` cannot belong to any transitive model `L(V_λ)[A_pred]` with `A_pred ∈ S_Laver` (including `L(V_λ)` itself)—even though `P_tail ∈ S_Laver`.

---

## 3. Axiom Audit Summary

All 22 constants in `Wave37Gen68.*` (`env.constants.map₁` and `env.constants.map₂`) verified with `[]` axioms (`TOTAL_CHECKED=22 BAD=0`).
