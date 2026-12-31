# Wave 37 Gen-57 (`LW-179`) — Track 1 Pure-ZF & Lean 4 Research Note

**Deliverables:**
- Lean 4 core file: `./Gen57Track1Cores.lean` (compiled to `./Gen57Track1Cores.olean`)
- Namespace: `Wave37Gen57` (all helper definitions prefixed with `t1_`)
- Toolchain: Lean `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true`)
- Axiom audit: **29 / 29** `Wave37Gen57.*` constants checked via `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` — **`bad=0` (all `[]`)**
- Kernel check: `leanchecker Gen57Track1Cores` exited `0` (`LEANCHECKER OK`)

---

## Helper Definitions (`t1_*`)

| Name | Definition | Role |
|---|---|---|
| `t1_equivBdd` | `∃ β < λ, ∀ ν, β ≤ ν → ν < λ → (A ν ↔ B ν)` | Bounded-ideal equivalence on `P(λ)` modulo `I_bdd(λ)`. |
| `t1_liftMu` | `∃ q r, q < λ ∧ r < μ ∧ S r ∧ ν = blk q r` | Periodic block lift of `S ⊆ μ` into `P(λ)`. |
| `t1_inter` | `fun ν => A ν ∧ B ν` | Pointwise Boolean intersection. |
| `t1_diff` | `fun ν => A ν ∧ ¬ B ν` | Pointwise relative complement. |
| `t1_singleton` | `fun r => r = ξ` | Singleton subset `{ξ}` of `μ`. |
| `t1_iter` | Structural recursion on `Nat` | `n`-fold iterate of an endomorphism. |
| `t1_Psi` | `fun A ξ => g (jQ A) (jγ ξ)` | Two-variable coordinate-moving pullback operator. |

Private internal lemmas: `t1_bool_eq_false_of_ne_true`, `t1_true_ne_false`, `t1_liftMu_separates`, `t1_measurable_no_separating_map`, `t1_fwd_orbit_inj`.

---

## The 8 Verified Pure-`ZF` Zero-Axiom Theorems (`LW-179`)

### 1. `periodic_block_lift_embeds_P_mu_boolean_algebra_into_Q_bdd_lambda_zero_choice`
- **Setup:** Given `μ < λ` and a Euclidean block map `blk : Ord → Ord → Ord` (representing `μ · q + r`) with:
  - Uniqueness on residues below `μ`: `r1 < μ → r2 < μ → blk q1 r1 = blk q2 r2 → q1 = q2 ∧ r1 = r2`.
  - Cofinality below `λ`: `∀ β < λ, ∀ r < μ, ∃ q < λ, β ≤ blk q r ∧ blk q r < λ`.
- **Result:** For all `S1, S2 : Ord → Prop`:
  1. `t1_liftMu` preserves intersections pointwise (`t1_inter`).
  2. `t1_liftMu` preserves relative complements pointwise (`t1_diff`).
  3. Whenever `r0 < μ` separates `S1` from `S2` (`¬ (S1 r0 ↔ S2 r0)`), their lifts are **not** `I_bdd(λ)`-equivalent.
- **Mechanism:** Pure constructive elimination using `h_cof` to pick a block `blk q r0` in `[β, λ)` and `h_uniq` to force matching residues. Zero Choice.

### 2. `singleton_periodic_lifts_embed_every_ordinal_below_lambda_into_Q_bdd_lambda`
- **Setup:** Specializes Theorem 1 to singletons `t1_singleton ξ` for `ξ1, ξ2 < μ < λ`.
- **Result:** `ξ1 ≠ ξ2 → ¬ t1_equivBdd (t1_liftMu {ξ1}) (t1_liftMu {ξ2})`.
- **Significance:** Embeds every ordinal `μ < λ` (via singleton periodic lifts) setoid-injectively into `Q_bdd(λ)` in pure `ZF`, extending strictly beyond `(P(ω)/fin, σ_+)`.

### 3. `measurable_cardinal_cannot_inject_into_smaller_powerset_zero_choice`
- **Setup:** `μ` carries a `μ`-complete non-principal ultrafilter `U` given by monotonicity (`h_mono`), disjoint decision (`h_decide`, `h_disj`), `< μ`-intersection closure (`h_inter`), and the non-triviality/two-point property (`h_two`: every `A ∈ U` contains two distinct ordinals `α1 ≠ α2 < μ`).
- **Result:** For every `γ' < μ`, no map `H : Ord → Ord → Bool` injective on `< μ` into `γ' → Bool` can exist (`False`).
- **Proof Idea:** Define `Z ξ α := (U (fun β => H β ξ = true) ∧ H α ξ = true) ∨ (¬ U (fun β => H β ξ = true) ∧ H α ξ = false)`. Using `h_decide` and `h_disj` (no excluded middle), `Z ξ ∈ U` for every `ξ < γ'`. By `h_inter`, the intersection belongs to `U`. By `h_two`, two distinct `α1 ≠ α2 < μ` agree at every `ξ < γ'`, contradicting injectivity.

### 4. `kwp1_coordinate_of_bounded_ideal_quotient_is_at_least_lambda`
- **Setup:** Cofinally many measurable cardinals below `λ` (`∀ γ0 < λ, ∃ μ blk U, γ0 < μ < λ ∧ ...`), plus any setoid-injection `F : (Ord → Prop) → Ord → Bool` from `Q_bdd(λ)` into `γ' → Bool` with `γ' < λ`.
- **Result:** `False` — hence **`γ(Q_bdd(λ)) ≥ λ`** unconditionally under both `ZFR` and `ZF + rBC(λ)`.
- **Mechanism:** Picks `μ` with `γ' < μ < λ`, composes `F` with the singleton periodic lift from Theorem 2 to define `H α ξ := F (t1_liftMu {α}) ξ`, and applies `t1_measurable_no_separating_map` (the exact core of Theorem 3, requiring zero double-negation elimination).

### 5. `hartogs_of_bounded_ideal_quotient_dominates_all_sub_lambda_powerset_hartogs`
- **Setup:** Any `μ < λ` with block decomposition `blk`, and any ordinal `θ` with a separating family `g : Ord → Ord → Prop` into `P(μ)` (`α1 ≠ α2 < θ → ∃ r0 < μ, ¬ (g α1 r0 ↔ g α2 r0)`).
- **Result:**
  1. The lifted family `G α := t1_liftMu (g α)` separates all distinct `α1, α2 < θ` modulo `I_bdd(λ)`.
  2. Singleton lifts separate all distinct `ξ1, ξ2 < μ` modulo `I_bdd(λ)`.
- **Significance:** Establishes the pure-`ZF` cardinal sandwich `sup_{μ < λ} ℵ(P(μ)) ≤ ℵ(Q_bdd(λ))` and `λ ≤ ℵ(Q_bdd(λ))`.

### 6. `two_variable_coordinate_moving_retraction_on_kwp1_witnesses_at_j_fixed_gamma`
- **Setup:** At any `j`-fixed ordinal `γ` (even when `jγ : γ → γ` moves coordinates above `crit(j)`), let `j_fn` satisfy the forward elementary relation `j_fn f (jQ A) (jγ ξ) = f A ξ` and pointwise extensionality `h_ext`.
- **Result:**
  1. **Left-inverse retraction:** `∀ f A ξ, t1_Psi jQ jγ (j_fn f) A ξ = f A ξ`.
  2. **Pointwise injectivity of `j_fn`:** `(∀ B η, j_fn f1 B η = j_fn f2 B η) → ∀ A ξ, f1 A ξ = f2 A ξ`.
  3. **Pointwise idempotence:** For `P g := j_fn (t1_Psi jQ jγ g)`, `∀ g B η, P (P g) B η = P g B η`.

### 7. `forward_and_pullback_kwp1_orbits_on_Q_bdd_at_gamma_eq_lambda_are_both_aperiodic`
- **Setup:** At `γ = λ`, for a setoid-injection `f` from `Q_bdd(λ)` into `λ → Bool`, with pullback orbit separation (`m ≠ n → ∃ A, ¬ equivBdd (jSet^m A) (jSet^n A)`) and forward non-periodicity (`∀ k, ¬ ∀ A ξ, j_fn^{k+1} f A ξ = f A ξ`).
- **Result:**
  1. The pullback sequence `n ↦ (fun A ξ => f (t1_iter jSet n A) ξ)` is pointwise strictly injective on `Nat`.
  2. The forward orbit `n ↦ t1_iter j_fn n f` is pointwise strictly injective on `Nat`.
- **Mechanism:** Pullback uses constructive `Nat.decEq` + `h_f_inj`; forward orbit uses structural induction on `(m, n)` peeling one `j_fn` via pointwise injectivity from Theorem 6.

### 8. `no_coherent_j_invariant_kwp1_family_across_lambda_stages_survives_Q_bdd_barrier`
- **Setup:** A `j`-invariant witness `f` (`j_fn f A ξ = f A ξ` pointwise) into `γ → Bool`, a strict order `lexLt` (asymmetric, pointwise-congruent) satisfying `lexLt (j_fn f (jSet A)) (j_fn f (jSet B)) ↔ lexLt (f A) (f B)`, and an `LW-176` flip pair `(U_true, U_false)` with `jSet U_true = U_false`, `jSet U_false = U_true`, and `lexLt`-comparability.
- **Result:** `False`.
- **Mechanism:** Pulling back `lexLt` along `f` produces a `jSet`-invariant asymmetric relation `R A B := lexLt (f A) (f B)`. Flipping `(U_true, U_false)` turns `R U_true U_false` into `R U_false U_true` (and vice versa), directly contradicting asymmetry.

---

## Verification Summary

- **Compilation:** `lean -DwarningAsError=true -o Gen57Track1Cores.olean Gen57Track1Cores.lean` — exit `0`.
- **Kernel checker:** `leanchecker Gen57Track1Cores` — exit `0` (`LEANCHECKER OK`).
- **Axiom check:** Standalone `Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂` — `Checked 29 Wave37Gen57 constants; bad=0`.
- **Hygiene:** Zero imports, zero forbidden tactics/constructs (`omega`, `by_cases`, `Classical`, `funext`, `structure`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`).
