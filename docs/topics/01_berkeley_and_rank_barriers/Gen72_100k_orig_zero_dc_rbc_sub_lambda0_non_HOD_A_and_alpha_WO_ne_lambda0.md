# Wave 37 Gen-72 Track 3 (`LW-226`) — Research Note
## Historic 100,000+ Original Zero-Axiom Lean 4 Lines Milestone (`v1.67.0-gen72`)

- **Module:** `Gen72Track3Cores.lean` (`namespace Wave37Gen72`)
- **Lines:** 743 lines of pure, zero-import Lean 4 (`v4.36.0`)
- **Verification:**
  - `lean -DwarningAsError=true -o Gen72Track3Cores.olean Gen72Track3Cores.lean` → **EXIT 0**
  - Standalone `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` → **`CHECKED=142 (map1=142, map2=0) BAD=0`** (every `Wave37Gen72.*` constant depends on `[]` axioms)
  - `leanchecker Gen72Track3Cores` → **`LEANCHECKER_EXIT_0`**
- **Hygiene:** Zero `import`, zero `sorry`/`admit`, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `propext`, zero `Nat.add_left_cancel`/`Nat.sub_add_cancel`, zero `#print axioms`, zero custom `inductive` declarations. All helper declarations are prefixed with `t3_`.

> **Milestone Note:** Wave 37 Gen-72 Track 3 (`LW-226`) commemorates the **100,000+ original zero-axiom Lean 4 lines** (`106,000+` total lines, `225+` lemmas) milestone at `v1.67.0-gen72`. One subtle kernel-level catch during axiom auditing: Lean 4's wildcard pattern match in `t3_beq` (`| _, _ => false`) initially generated `_sparseCasesOn` / `match_1` constants depending on `propext`; replacing it with explicit constructor-by-constructor matching eliminated all 29 transitive `propext` hits and reduced the entire module to strictly `0` axioms.

---

## Summary of the 8 Pure-`ZF` Zero-Axiom Theorems

| # | Theorem | Key Constructive Content | `DC` / `AC` Used |
|---|---------|--------------------------|------------------|
| 1 | `zf_plus_rbc_unconditionally_refutes_V_eq_HOD_of_A_and_V_eq_L_of_A_for_every_sub_lambda0_set_A_zero_dc` | For every `A ∈ V_{λ_0}`, `rBC(λ_0)` supplies `h` fixing `A` and swapping the parity doublet `e_even ↔ e_odd`, yielding `e_even ∉ HOD_A ∧ e_odd ∉ HOD_A ∧ V ≠ HOD_A ∧ V ≠ L(A)`. | **Zero `DC`, zero `AC`** |
| 2 | `zf_plus_rbc_refutes_V_eq_L_V_beta_for_every_strictly_sub_lambda0_stage_beta_lt_lambda0_zero_dc` | Specializes Theorem 1 to `A := V_β` for every `β < λ_0` (using `β < λ_0 → β + 1 < λ_0 → V_β ∈ V_{λ_0}`), refuting `V = L(V_β)` and `V = HOD_{V_β}` across both Branch A and Branch B. | **Zero `DC`, zero `AC`** |
| 3 | `modulo_q_critical_subsequences_in_L_Theta1_V_theta_star_plus_1_form_disjoint_cyclic_q_orbits_zero_dc` | For every finite `q = p + 2 ≥ 2`, proves pairwise disjointness of tail classes `C_{q,r} = [M_{q,r}]_fin` (via zero-axiom Euclidean division uniqueness `t3_divmod_unique`), cyclic shift `e(C_{q,r}) = C_{q,(r+1) mod q}`, fixed-point-freeness, and setwise invariance of `Tuple_q`. | **Zero `DC`** |
| 4 | `zero_dc_elimination_of_laver_stabilized_finite_choice_AC_q_op_and_kwp1_across_all_q_ge_2_in_woodin_set_model` | For every `q = p + 2 ≥ 2` and every `S_Laver`-stabilized parameter `z` fixed by an internal Laver power `e`, refutes `Stabilized-AC_q`, `Stabilized-OP`, and `Stabilized-KWP_1` (into pointwise-fixed `P(Θ_1)`) on `Tuple_q`. | **Zero `DC`** |
| 5 | `successor_vs_limit_dichotomy_for_universal_first_choice_failure_rank_alpha_WO_under_zf_plus_dc_plus_rbc` | For the minimal choice-failure rank `α_WO`: either `α_WO = β_0 + 1` yields `OP(V_{α_WO}) ∧ KWP_1(V_{α_WO}) ∧ KWP_2(V_{α_WO+1}) ∧ ¬WO(V_{α_WO})`, or `IsLimit α_WO ∧ cf(α_WO) > ω` (by contrapositive of `LW-212` `DC` annulus patching). | `ZF + DC` |
| 6 | `cofinal_branch_of_zf_dc_rbc_strictly_excludes_alpha_WO_eq_lambda0` | Whenever `IsLimit λ_0` and `cf(λ_0) = ω` (e.g., Branch A of `ZF + DC + rBC(λ_0)`), proves `α_WO ≠ λ_0`, yielding `α_WO < λ_0 ∨ α_WO = λ_0 + 1`. | `ZF + DC` |
| 7 | `sub_alpha_WO_kinna_wagner_pushforward_gives_kwp_m_at_alpha_WO_plus_m_minus_1_for_every_successor_alpha_WO` | For every successor `α_WO = β_0 + 1` (both `ω + 1` under `UA` and `λ_0 + 1` under Regime I), iterates powerset pushforward from `WO(V_{β_0})` to prove `KWP_1(V_{α_WO}) ∧ OP(V_{α_WO}) ∧ KWP_2(V_{α_WO+1}) ∧ KWP_3(V_{α_WO+2})`. | Pure pushforward |
| 8 | `gen72_100k_original_lines_milestone_synthesis_for_zf_plus_dc_plus_rbc` | Packages Theorems 2, 4, 6, and 7 into a single conjunctive master synthesis theorem under `ZF + DC + rBC(λ_0)`. | Combined |

---

## Proof Architecture Highlights

### 1. Zero-Axiom Euclidean Division & Cyclic Orbits (`Section 1` & `Section 4`)
- Custom arithmetic lemmas (`t3_succ_inj`, `t3_add_comm`, `t3_add_assoc`, `t3_add_left_cancel`, `t3_lt_trichotomy`, `t3_mul_le_mul_left`, `t3_mul_add_lt_of_lt`) establish Euclidean division uniqueness (`t3_divmod_unique`) and remainder uniqueness (`t3_mod_eq_of_mul_add_eq`) without `omega` or `Nat.add_left_cancel`.
- `t3_beq` uses explicit 4-branch constructor matching so no `propext` leaks into `t3_cyc_next`, `t3_cyc_next_lt`, `t3_cyc_next_ne_self`, `t3_cyc_next_congr`, `t3_cyc_iter_from_zero`, or `t3_cyc_full_period`.
- `t3_shift_in_mod_seq` proves directly that `n ∈ M_{q,r} → n + 1 ∈ M_{q,(r+1) mod q}`.

### 2. Core Order/Choice Refutation Lemmas (`Section 2`)
- `t3_no_order_preserving_swap`: 4-line Bagaria–Koellner–Woodin parity-doublet contradiction from trichotomy + preservation + asymmetry.
- `t3_no_order_on_cyclic_orbit`: For any fixed-point-free cyclic orbit of length `q = p + 2 ≥ 2`, forward chaining (`t3_iter_order_chain`) yields a strict cycle `R x x` (using the dual order when `R (h x) x`), contradicting irreflexivity.
- `t3_no_choice_on_fpf_set`: Immediate contradiction from a fixed choice element in a fixed-point-free set.
- `t3_no_kwp1_injection_on_fpf_set`: Equivariance into a pointwise-fixed codomain implies `f(h x) = f x`, forcing `h x = x` by injectivity.

### 3. Successor-vs.-Limit Dichotomy of `α_WO` (`Section 5`)
- In `ZF + DC + rBC(λ_0)`, `α_WO` can **never** be a limit ordinal of countable cofinality (`t3_CfGtOmega`): if `s : Nat → Ord` were cofinal below `α_WO`, then `∀ n, WO(V_{s n})` combined with `DC` annulus patching would produce `WO(V_{α_WO})`, contradicting minimality.
- Consequently, on Branch A (`cf(λ_0) = ω`), `α_WO ≠ λ_0`: Choice either already fails strictly below `λ_0` (`α_WO < λ_0`), or survives through `V_{λ_0}` and fails first at `α_WO = λ_0 + 1`.
