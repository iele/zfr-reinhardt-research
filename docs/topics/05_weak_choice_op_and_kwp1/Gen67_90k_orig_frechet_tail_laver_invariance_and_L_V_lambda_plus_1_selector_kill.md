# Wave 37 Gen-67 Track 1 (`LW-209`): Internal Laver Powers, `P_tail`, Kunen Refutation, & Elimination of `S_Laver^{L(V_{λ+1})}`-Parameterized `OP`/`KWP₁`

- **Artifact:** `./Gen67Track1Cores.lean` (553 lines, namespace `Wave37Gen67`, zero imports, all helpers `t1_`-prefixed)
- **Toolchain:** Lean `4.36.0` (`x86_64-unknown-linux-gnu`)
- **Verification:**
  - `lean -DwarningAsError=true -o Gen67Track1Cores.olean Gen67Track1Cores.lean` → **exit 0 (0 warnings, 0 errors)**
  - `leanchecker Gen67Track1Cores` → **`LEANCHECKER_OK` (exit 0)**
  - Standalone `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` → **`TOTAL_CHECKED=21 BAD=0`** (every `Wave37Gen67.*` constant has strictly `[]` axioms—not even `propext`, `Quot.sound`, or `Classical.choice`).

---

## 1. Helper Definitions & Constructive Arithmetic (`t1_`-prefixed)

| Identifier | Role |
| --- | --- |
| `t1_natSplit` | Pure `Nat.rec` trichotomy: `∀ n m : Nat, n < m ∨ ∃ r : Nat, n = m + r`. |
| `t1_monoFromSucc` | Pure `Nat.rec` strict monotonicity from successor steps: `lt (κ a) (κ (a + (d + 1)))`. |
| `t1_ltToAddSucc` | Pure `Nat.le.rec` witness: `n < m → ∃ d, m = n + (d + 1)`. |
| `t1_leToAdd` | Pure `Nat.le.rec` witness: `n ≤ m → ∃ d, m = n + d`. |
| `t1_critSet` | Critical sequence set `K = {κ_n : n < ω}` as `Ord_lam → Prop`. |
| `t1_imgSet` | Direct image `e[B] := fun β => ∃ α, B α ∧ e α = β`. |
| `t1_inPtail` | Fréchet-tail class `P_tail := {B ⊆ λ : ∃ bound < λ, ∀ α > bound, B α ↔ α ∈ K}`. |
| `t1_lexSub` | 0-definable strict lexicographic order on subsets of `Ord_lam`. |
| `t1_inSLaver` | Persistent Laver stabilizer `∃ M, ∀ m ≥ M, actL1 m p = p` on `L1Set`. |
| `t1_inSLaverSet` | Persistent Laver stabilizer `∃ M, ∀ m ≥ M, ∀ β, imgSet (e_lam m) B β ↔ B β` on `Ord_lam → Prop`. |
| `t1_isOmegaJonsson` | `ω`-Jónsson property relative to a class `S` of `ω`-sequences. |

---

## 2. Summary of the 8 Zero-Axiom Theorems

1. **`internal_laver_powers_restrict_and_lift_inside_L_V_lambda_plus_1_with_shifted_critical_towers`**
   Verifies constructively that internal Laver powers `actL1 m` preserve canonical `L(V_{λ+1})` representations `π1 ξ A ↦ π1 (e_ord m ξ) (e_base1 m A)`, shift the critical tail `κ_{m+r} ↦ κ_{m+r+1}`, and fix every ordinal below `κ_m`.

2. **`critical_set_K_loses_exactly_kappa_m_under_mth_laver_power_and_never_stabilizes`**
   Using `t1_natSplit` and `t1_monoFromSucc`, proves constructively:
   - `∀ m β, imgSet (e_lam m) (t1_critSet κ) β ↔ (t1_critSet κ β ∧ β ≠ κ m)` (`e_m[K] = K \ {κ_m}`).
   - `∀ m, ¬ (∀ β, imgSet (e_lam m) (t1_critSet κ) β ↔ t1_critSet κ β)` (`K ∉ S_Laver`).

3. **`frechet_tail_class_P_tail_of_critical_sequence_is_fixed_by_every_laver_power_inside_V_lambda_plus_2`**
   Proves constructively that `P_tail` is inhabited (`K ∈ P_tail`) and closed under every Laver power `e_m`: given a tail bound `bound < λ` for `B`, setting `bound' := max(e_m(bound), κ_m)` ensures `imgSet (e_lam m) B β ↔ β ∈ K` for all `β > bound'`.

4. **`no_element_of_frechet_tail_class_P_tail_lies_in_persistent_laver_stabilizer_nor_in_L_V_lambda`**
   Establishes the pure-`ZF` separation `P_tail ∈ S_Laver` yet **`P_tail ∩ S_Laver = ∅`**: for any `B ∈ P_tail` and any `M0`, choosing `m = M0 + M` (with `bound < κ_M`) gives `B (κ_m)` while `κ_m ∉ ran(e_lam m)`, so `imgSet (e_lam m) B` differs from `B` at `κ_m`. Consequently `¬ t1_inSLaverSet e_lam B`.

5. **`zero_definable_lexicographic_linear_order_and_kwp1_hold_on_P_tail_despite_absence_of_definable_choice_element`**
   Proves constructively (taking least-difference and decidability-at-a-point as explicit hypotheses to remain strictly zero-`Classical`) that `t1_lexSub lt` is irreflexive, transitive, and connected on extensionally distinct subsets of `Ord_lam`—contrasting sharply with Theorem 4's absence of any `S_Laver`-stabilized element in `P_tail`.

6. **`kunen_omega_jonsson_inside_L_V_lambda_plus_1_refutes_well_orderability_of_V_lambda_plus_1`**
   Formalizes the constructive Kunen `ω`-Jónsson refutation: if `F : (Nat → Ord_lam) → Ord_lam` commutes with `e_0` on `e_0`-shifted sequences `S_im`, then `F s = e_0 (F t) ≠ κ_0` for all `s ∈ S_im`, refuting `t1_isOmegaJonsson S_im F` and consequently any principle `wo` (such as `WO(V_{λ+1})^{L(V_{λ+1})}`) implying it.

7. **`expanded_laver_stabilizer_inside_L_V_lambda_plus_1_still_kills_all_parameterized_op_and_kwp1_selectors_on_V_lambda_plus_2`**
   Shows constructively that even the expanded stabilizer `S_Laver^{L(V_{λ+1})}` cannot parameterize:
   - a strict linear order `lt_p` on `V2Set` when some `m ≥ M` swaps a distinct pair `(x, y)` (derives `False` from asymmetry and connectedness);
   - an injective ordinal-rank selector `F_p : V2Set → Ord` when some `m ≥ M` moves `x` to a distinct `y` while fixing the rank `e_ord m (F_p p x) = F_p p x` (exhibits `x ≠ y` with `F_p p x = F_p p y`).

8. **`exact_aperiodic_base_subset_necessary_condition_for_set_op_or_set_kwp1_in_L_V_lambda_plus_1`**
   Combines `LW-206` canonical parameters `p = π1 ξ_* A_*` with Theorem 7: if `e_ord` eventually stabilizes on `ξ_*` and `p` cannot belong to `S_Laver^{L(V_{λ+1})}`, then `A_* ∈ V_{λ+1}` **cannot eventually stabilize under `e_base1`**.

---

## 3. Axiom Audit Summary

All 21 constants in `Wave37Gen67.*` (`env.constants.map₁` and `env.constants.map₂`) verified with `[]` axioms (`TOTAL_CHECKED=21 BAD=0`).
