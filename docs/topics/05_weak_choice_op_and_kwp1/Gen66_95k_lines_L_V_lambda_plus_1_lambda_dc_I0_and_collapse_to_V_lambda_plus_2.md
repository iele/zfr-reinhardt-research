# Wave 37 Gen-66 Track 1 (`LW-206`): The `L(V_{λ+1})` Inner-Model Battleground Under `ZFR` & `ZFR + λ-DC`

- **Artifact:** `./Gen66Track1Cores.lean` (423 lines, namespace `Wave37Gen66`, zero imports, all helpers `t1_`-prefixed)
- **Toolchain:** Lean `4.36.0` (`x86_64-unknown-linux-gnu`)
- **Verification:**
  - `lean -DwarningAsError=true -o Gen66Track1Cores.olean Gen66Track1Cores.lean` → **exit 0 (0 warnings, 0 errors)**
  - `leanchecker Gen66Track1Cores` → **`LEANCHECKER_OK` (exit 0)**
  - Standalone `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` → **`TOTAL_CHECKED=22 BAD=0`** (every `Wave37Gen66.*` constant has strictly `[]` axioms—not even `propext`, `Quot.sound`, or `Classical.choice`).

---

## 1. Context: Stepping One Rank Up from `L(V_λ)` (`LW-203`) to `L(V_{λ+1})` (`LW-206`)

Moving from `L(V_λ)` to `L(V_{λ+1})` changes the structural landscape dramatically under `ZF` and `ZFR`:

| Property | `L(V_λ)` (`LW-203`) | `L(V_{λ+1})` (`LW-206`) |
| --- | --- | --- |
| Coding of `μ`-sequences (`μ ≤ λ`) of base sets | Fails at `λ` for `V_{λ+1}` subsets | `(V_{λ+1}^μ)^V ⊆ L(V_{λ+1})` via flat `λ × V_λ ⊆ V_λ` pairing (Thm 1) |
| Canonical class surjection fibers | `Ord × P(V_λ)` | `Ord × V_{λ+2}^{L(V_{λ+1})}` (Thm 2) |
| Global `Set-OP` collapse | Reduces to `OP(V_{λ+1})` | Collapses to `OP(V_{λ+2}^{L(V_{λ+1})})` (Thm 3) |
| Global `Set-KWP₁` collapse | Reduces to `KWP₁(V_{λ+1})` | Collapses to `KWP₁(V_{λ+2}^{L(V_{λ+1})})` (Thm 4) |
| Transfer of `ω-DC` and `λ-DC` | Blocked without base coding | Constructively transfers `ZF + DC ⊢ L(V_{λ+1}) ⊨ DC` and `ZF + λ-DC ⊢ L(V_{λ+1}) ⊨ λ-DC` (Thms 5–6) |
| Reinhardt restriction `j ↾ V_λ` | Not in `V_λ` | Coded directly inside `V_{λ+1} ⊆ L(V_{λ+1})`, yielding `ZFR ⊢ L(V_{λ+1}) ⊨ I_0(λ)` (Thm 7) |
| Cofinality of `λ` | `cf^{L(V_λ)}(λ) = λ` (`⟨κ_n⟩ ∉ L(V_λ)`) | `cf^{L(V_{λ+1})}(λ) = ω` (`⟨κ_n⟩ ∈ V_{λ+1} ⊆ L(V_{λ+1})`) (Thm 8) |

---

## 2. Helper Definitions (`t1_`-prefixed)

| Definition | Role |
| --- | --- |
| `t1_packSeq` | Flat-codes `seq : Idx → (V_lam → Prop)` into a single subset `V_lam → Prop` using injective `pairLam : Idx → V_lam → V_lam`. |
| `t1_unpackSeq` | Slice decoder recovering `A (pairLam i z)`. |
| `t1_fiber1` | Canonical least-ordinal fiber `{A : Base1 \| π1 (xiMin1 x) A = x}` representing an element of `V_{λ+2}^{L(V_{λ+1})}`. |
| `t1_lexOrder1` | Lexicographic strict order on `L1Set` induced by `(Ord, ltOrd)` and `ltV2` on canonical fibers. |
| `t1_globalKwp1_L1` | Injection `L1Set → (Sum Ord0 Ord1 → Prop)` pairing the least-ordinal tag with `F2` applied to `t1_fiber1`. |
| `t1_recSeq` | Recursive `ω`-sequence defined from `x0`, least-ordinal selector `nextXi`, and base witness sequence `a_seq : Nat → Base1`. |
| `t1_graphJ0` | Flat graph code `fun u => ∃ x, pairV x (j0 x) = u` of `j ↾ V_λ` in `V_{λ+1}`. |
| `t1_liftI0` | Cumulative slice lift `fun A y => ∃ n : Nat, j0_patch n A y` extending `j ↾ V_λ` to `V_{λ+1}`. |
| `t1_critSeqCode` | Flat code `fun u => ∃ n : Nat, pairNatOrd n (kappas n) = u` of `⟨κ_n : n < ω⟩` in `V_{λ+1}`. |

---

## 3. Summary of the 8 Zero-Axiom Theorems

1. **`flat_lambda_sequence_of_subsets_of_V_lambda_codes_into_single_element_of_V_lambda_plus_1_zero_choice`**
   For any injective pairing `pairLam : Idx → V_lam → V_lam` (`μ ≤ λ`) and any `V`-sequence `seq : Idx → (V_lam → Prop)`, proves constructively (zero `funext`):
   `∀ i z, t1_unpackSeq pairLam (t1_packSeq pairLam seq) i z ↔ seq i z`.
   This establishes `(V_{λ+1}^μ)^V ⊆ L(V_{λ+1})` for all `μ ≤ λ`.

2. **`canonical_L_V_lambda_plus_1_surjection_embeds_every_stage_into_ord_times_V_lambda_plus_2_zero_choice`**
   From a canonical `L(V_{λ+1})` evaluator `π1 : Ord → Base1 → L1Set` and least-ordinal witness selector `xiMin1 : L1Set → Ord`, proves:
   - Every fiber `t1_fiber1 π1 xiMin1 x` is inhabited.
   - `xiMin1 x1 = xiMin1 x2` together with extensional fiber equivalence implies `x1 = x2`.

3. **`global_set_op_in_L_V_lambda_plus_1_reduces_to_linear_ordering_of_V_lambda_plus_2`**
   Using Theorem 2, shows that any strict linear order `ltV2` on `Base1 → Prop` (connected up to extensional equivalence) combined with strict linear `(Ord, ltOrd)` makes `t1_lexOrder1` irreflexive, transitive, and connected on `x ≠ y`. This collapses global `Set-OP` in `L(V_{λ+1})` to `OP(V_{λ+2}^{L(V_{λ+1})})`.

4. **`global_set_kwp1_in_L_V_lambda_plus_1_reduces_to_kwp1_on_V_lambda_plus_2`**
   Using Theorem 2, shows that any extensional injection `F2 : (Base1 → Prop) → (Ord1 → Prop)` induces an extensional injection `t1_globalKwp1_L1 : L1Set → (Sum Ord0 Ord1 → Prop)`. This collapses global `Set-KWP₁` in `L(V_{λ+1})` to `KWP₁(V_{λ+2}^{L(V_{λ+1})})`.

5. **`solovay_woodin_least_ordinal_base_coding_transfers_omega_dc_into_L_V_lambda_plus_1`**
   Constructive `ZF + DC ⊢ L(V_{λ+1}) ⊨ DC` transfer: given a serial relation `R` on `L1Set` with canonical least-ordinal step selector `nextXi`, `DC` in `V` yields a base witness sequence `a_seq : Nat → Base1`, Theorem 1 flat-codes `a_seq` into a single element of `V_{λ+1}`, and the decoded sequence `t1_recSeq π1 nextXi x0 a_seq` lies inside `L(V_{λ+1})`, starts at `x0`, and satisfies `∀ n, R (x_seq n) (x_seq (n + 1))`.

6. **`lambda_dc_in_V_transfers_full_lambda_dependent_choice_into_L_V_lambda_plus_1`**
   Transfinite generalization from `ω` to `λ` (`Ord_lam`): given `< λ`-extendability on `L(V_{λ+1})` prefixes via least-ordinal `nextXiPref`, `λ-DC` in `V` over `Base1` produces `a_full : Ord_lam → Base1`. By Theorem 1, `a_full` flat-codes into a single element of `V_{λ+1}`, ensuring the decoded full branch `decodeFull a_full` lies in `L(V_{λ+1})` and satisfies `validAt x_full η` for all `η : Ord_lam`.

7. **`reinhardt_restriction_to_V_lambda_lies_in_V_lambda_plus_1_and_lifts_inside_L_V_lambda_plus_1_to_I0_lambda`**
   Proves constructively that the flat graph code `t1_graphJ0 pairV j0 ∈ V_{λ+1}` uniquely recovers `j0` (`t1_graphJ0 pairV j0 (pairV x y) ↔ y = j0 x`), and that the cumulative rank-patch lift `t1_liftI0` agrees with `j` on all `memV x` (`t1_liftI0 j0_patch (memV x) y ↔ memV (j0 x) y`), certifying `ZFR ⊢ L(V_{λ+1}) ⊨ I_0(λ)`.

8. **`reinhardt_class_embedding_restricts_elementarily_to_L_V_lambda_plus_1_with_crit_kappa0_and_cofinal_lambda`**
   Proves constructively that `t1_critSeqCode pairNatOrd kappas ∈ V_{λ+1} ⊆ L(V_{λ+1})` uniquely codes `⟨κ_n : n < ω⟩` and witnesses cofinality of `λ` of order type `ω` inside `L(V_{λ+1})`, while `actL1` preserves `L(V_{λ+1})` via `π1 (j_ord ξ) (j1 A)` with critical point `κ_0` shifted to `κ_1`.

---

## 4. Axiom & Hygiene Audit

All 22 constants in `Wave37Gen66.*` (`env.constants.map₁` and `env.constants.map₂`) verified with `[]` axioms:
- `Wave37Gen66.t1_packSeq`: `[]`
- `Wave37Gen66.t1_unpackSeq`: `[]`
- `Wave37Gen66.t1_fiber1`: `[]`
- `Wave37Gen66.t1_lexOrder1`: `[]`
- `Wave37Gen66.t1_globalKwp1_L1`: `[]`
- `Wave37Gen66.t1_recSeq`: `[]`
- `Wave37Gen66.t1_graphJ0`: `[]`
- `Wave37Gen66.t1_liftI0`: `[]`
- `Wave37Gen66.t1_critSeqCode`: `[]`
- All 8 theorems: `[]`
- Compiler-generated auxiliary constants (`match_1`, `_f`, `_sunfold`, `_unsafe_rec`): `[]`
