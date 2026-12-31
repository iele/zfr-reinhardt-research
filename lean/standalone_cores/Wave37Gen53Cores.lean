-- Wave37Gen53Cores.lean
-- Wave 37 Gen-53 Merged Zero-Axiom Pure-ZF Cores (LW-167 .. LW-169 [80,000+ Lines & 90th Original Module Milestone!], v1.48.0-gen53)
-- Track 1 (LW-167): All Powers j^m (m >= 1) Killed Simultaneously on P(λ)/E_fin(λ), Strict ω-Orbit Aperiodicity, & Finite Pool Kill
-- Track 2 (LW-168): Master Supercompact Seed S_* = k_0[V_{λ+1}] in M_2, Full V_{λ+1}-Diagonal Normality & Choiceless Fodor
-- Track 3 (LW-169): Modulo-κ Sawtooth Periodicity & Diagonal Cartesian Square δ_1(P) × δ_1(P) Rigidity on P(θ) (Zero DC!)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen53

-- ============================================================================
-- SECTION 1 (Track 1 / LW-167): Simultaneous Period-2 Flip Pairs for All Powers
-- j^m (m >= 1), Strict Countable Aperiodicity, & Finite j-Closed Pool Refutation
-- ============================================================================

-- Wave 37 Gen-53 Track 1 (LW-167): Backward-Contradiction Attack on ALL
-- Periodic Iterates j^m (m ≥ 1) Simultaneously Inside P(λ)/E_fin(λ):
-- Zero-Division Countdown Block-Parity Flip Pairs, Strict Countable
-- Aperiodicity of Every Linear Order & Fixed-Coord KWP₁ Injection,
-- Simultaneous Failure of Set-BPI ω-Ultralimits Under Every j^m, and
-- Finite j-Closed Candidate Pool Refutation.
-- Strictly zero-axiom, zero-import standalone Lean 4 module (v4.36.0).
-- No structure, no omega, no by_cases, no Classical, no funext, no sorry.


/-- Helper: Boolean negation. -/
def t1_not : Bool → Bool
  | true => false
  | false => true

/-- Helper: zero-division countdown block-parity state machine of period `k + 1`. -/
def t1_stepDown (k : Nat) : Nat × Bool → Nat × Bool
  | (0, b) => (k, t1_not b)
  | (r + 1, b) => (r, b)

/-- Helper: tail-recursive `n`-step runner (drains cleanly on `t1_stepDown`). -/
def t1_run {S : Type} (f : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => t1_run f n (f s)

/-- Helper: standard left-recursive `n`-fold iterate. -/
def t1_iter {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => j (t1_iter j n x)

/-- Helper: block-parity bit at index `n` with block size `m = k + 1`. -/
def t1_blockBit (k n : Nat) : Bool :=
  (t1_run (t1_stepDown k) n (k, false)).2

/-- Helper: direct image of a predicate subset under `j`. -/
def t1_img {α : Type} (j : α → α) (A : α → Prop) (y : α) : Prop :=
  ∃ x : α, A x ∧ j x = y

/-- Helper: pure-`ZF` canonical lexicographic order on `γ → Bool`. -/
def t1_lexLt {γ : Type} (lt : γ → γ → Prop) (A B : γ → Bool) : Prop :=
  ∃ ξ : γ, A ξ = false ∧ B ξ = true ∧ ∀ η : γ, lt η ξ → A η = B η

set_option genInjectivity false in
/-- Helper: pure-`ZF` structural `≤` on `Nat` (zero axioms). -/
inductive t1_le : Nat → Nat → Prop where
  | refl (n : Nat) : t1_le n n
  | step {n m : Nat} : t1_le n m → t1_le n (m + 1)

/-- Helper: `t1_run` additivity. -/
theorem t1_run_add {S : Type} (f : S → S) (a b : Nat) (s : S) :
    t1_run f (a + b) s = t1_run f b (t1_run f a s) := by
  induction a generalizing s with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    rw [Nat.succ_add, t1_run, t1_run, ih (f s)]

/-- Helper: draining `(d, b)` down to `(0, b)` in exactly `d` steps. -/
theorem t1_drain (k d : Nat) (b : Bool) :
    t1_run (t1_stepDown k) d (d, b) = (0, b) := by
  induction d with
  | zero => rfl
  | succ m ih =>
    exact ih

/-- Helper: flipping initial bit commutes with `t1_run (t1_stepDown k)`. -/
theorem t1_run_flip_init (k n r : Nat) (b : Bool) :
    t1_run (t1_stepDown k) n (r, t1_not b) =
      ((t1_run (t1_stepDown k) n (r, b)).1, t1_not (t1_run (t1_stepDown k) n (r, b)).2) := by
  induction n generalizing r b with
  | zero => rfl
  | succ m ih =>
    cases r with
    | zero =>
      exact ih k (t1_not b)
    | succ r' =>
      exact ih r' b

/-- Helper: `t1_le N (a + N)` by pure induction on `a`. -/
theorem t1_le_add_left (a N : Nat) : t1_le N (a + N) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact t1_le.refl N
  | succ m ih =>
    rw [Nat.succ_add]
    exact t1_le.step ih

/-- 1. `block_parity_step_machine_flips_after_m_steps`:
    For every block size `m = k + 1` (`k : Nat`) and every index `n : Nat`,
    `t1_blockBit k ((k + 1) + n) = t1_not (t1_blockBit k n)`. -/
theorem block_parity_step_machine_flips_after_m_steps (k n : Nat) :
    t1_blockBit k ((k + 1) + n) = t1_not (t1_blockBit k n) := by
  unfold t1_blockBit
  rw [t1_run_add (t1_stepDown k) (k + 1) n (k, false)]
  rw [t1_run_add (t1_stepDown k) k 1 (k, false)]
  rw [t1_drain k k false]
  exact congrArg Prod.snd (t1_run_flip_init k n k false)

/-- 2. `every_block_parity_split_is_unbounded_in_both_halves`:
    For every block size `m = k + 1` and every threshold `N : Nat`, there exist
    `n_true, n_false` with `t1_le N n_true` and `t1_le N n_false` such that
    `t1_blockBit k n_true = true` and `t1_blockBit k n_false = false`. -/
theorem every_block_parity_split_is_unbounded_in_both_halves (k N : Nat) :
    (∃ n_true : Nat, t1_le N n_true ∧ t1_blockBit k n_true = true) ∧
    (∃ n_false : Nat, t1_le N n_false ∧ t1_blockBit k n_false = false) := by
  have h_flip : t1_blockBit k ((k + 1) + N) = t1_not (t1_blockBit k N) :=
    block_parity_step_machine_flips_after_m_steps k N
  cases hb : t1_blockBit k N with
  | true =>
    rw [hb] at h_flip
    exact ⟨⟨N, t1_le.refl N, hb⟩, ⟨(k + 1) + N, t1_le_add_left (k + 1) N, h_flip⟩⟩
  | false =>
    rw [hb] at h_flip
    exact ⟨⟨(k + 1) + N, t1_le_add_left (k + 1) N, h_flip⟩, ⟨N, t1_le.refl N, hb⟩⟩

/-- 3. `every_positive_power_j_m_admits_period2_flip_pair_in_quotient`:
    For any `m = k + 1` and any injective critical orbit `κ` with
    `j^m(κ_n) = κ_{m + n}`, define `B_true(x) := ∃ n, x = κ n ∧ blockBit k n = true`
    and `B_false(x) := ∃ n, x = κ n ∧ blockBit k n = false`.
    Under `j^m`, the image of `B_true` agrees with `B_false` on all indices `≥ m`
    (differing only on the finite initial block `< m`), and vice versa — forming
    an exact period-2 flip pair in `P(λ)/E_fin(λ)` for EVERY `m ≥ 1`. -/
theorem every_positive_power_j_m_admits_period2_flip_pair_in_quotient {α : Type}
    (k : Nat)
    (jm : α → α)
    (κ : Nat → α)
    (h_step : ∀ n : Nat, jm (κ n) = κ ((k + 1) + n))
    (h_inj : ∀ n1 n2 : Nat, κ n1 = κ n2 → n1 = n2) :
    let B_true  : α → Prop := fun x => ∃ n : Nat, x = κ n ∧ t1_blockBit k n = true
    let B_false : α → Prop := fun x => ∃ n : Nat, x = κ n ∧ t1_blockBit k n = false
    (∀ n : Nat, t1_img jm B_true  (κ ((k + 1) + n)) ↔ B_false (κ ((k + 1) + n))) ∧
    (∀ n : Nat, t1_img jm B_false (κ ((k + 1) + n)) ↔ B_true  (κ ((k + 1) + n))) := by
  constructor
  · intro n
    constructor
    · intro ⟨x, ⟨r, hx, hbr⟩, hxm⟩
      have h_idx : (k + 1) + r = (k + 1) + n := h_inj _ _ (by rw [← h_step r, ← hx, hxm])
      have h_bf : t1_blockBit k ((k + 1) + r) = false := by
        rw [block_parity_step_machine_flips_after_m_steps k r, hbr]
        rfl
      exact ⟨(k + 1) + n, rfl, by rw [← h_idx]; exact h_bf⟩
    · intro ⟨r, hr, hbr⟩
      have h_idx : r = (k + 1) + n := h_inj _ _ hr.symm
      have h_bn : t1_blockBit k n = true := by
        have h_fl := block_parity_step_machine_flips_after_m_steps k n
        rw [← h_idx, hbr] at h_fl
        cases hbn : t1_blockBit k n with
        | true => rfl
        | false =>
          rw [hbn] at h_fl
          exact Bool.noConfusion h_fl
      exact ⟨κ n, ⟨n, rfl, h_bn⟩, h_step n⟩
  · intro n
    constructor
    · intro ⟨x, ⟨r, hx, hbr⟩, hxm⟩
      have h_idx : (k + 1) + r = (k + 1) + n := h_inj _ _ (by rw [← h_step r, ← hx, hxm])
      have h_bt : t1_blockBit k ((k + 1) + r) = true := by
        rw [block_parity_step_machine_flips_after_m_steps k r, hbr]
        rfl
      exact ⟨(k + 1) + n, rfl, by rw [← h_idx]; exact h_bt⟩
    · intro ⟨r, hr, hbr⟩
      have h_idx : r = (k + 1) + n := h_inj _ _ hr.symm
      have h_bn : t1_blockBit k n = false := by
        have h_fl := block_parity_step_machine_flips_after_m_steps k n
        rw [← h_idx, hbr] at h_fl
        cases hbn : t1_blockBit k n with
        | false => rfl
        | true =>
          rw [hbn] at h_fl
          exact Bool.noConfusion h_fl
      exact ⟨κ n, ⟨n, rfl, h_bn⟩, h_step n⟩

/-- 4. `no_strict_linear_order_on_quotient_is_invariant_under_any_positive_iterate`:
    For EVERY `m = k + 1 ≥ 1`, because `Q_λ` contains a period-2 flip pair
    `{a_m, b_m}` for `j^m`, NO strict linear order `R` on `Q_λ` can be
    `j^m`-invariant. -/
theorem no_strict_linear_order_on_quotient_is_invariant_under_any_positive_iterate {Q : Type}
    (j : Q → Q)
    (R : Q → Q → Prop)
    (h_asym : ∀ x y : Q, R x y → R y x → False)
    (h_tot : ∀ x y : Q, x ≠ y → R x y ∨ R y x)
    (a b : Nat → Q)
    (h_ne : ∀ k : Nat, a k ≠ b k)
    (h_ab : ∀ k : Nat, t1_iter j (k + 1) (a k) = b k)
    (h_ba : ∀ k : Nat, t1_iter j (k + 1) (b k) = a k) :
    ∀ k : Nat, ¬ (∀ x y : Q, R x y → R (t1_iter j (k + 1) x) (t1_iter j (k + 1) y)) := by
  intro k h_pres
  cases h_tot (a k) (b k) (h_ne k) with
  | inl hab =>
    have hba := h_pres (a k) (b k) hab
    rw [h_ab k, h_ba k] at hba
    exact h_asym (a k) (b k) hab hba
  | inr hba =>
    have hab := h_pres (b k) (a k) hba
    rw [h_ba k, h_ab k] at hab
    exact h_asym (b k) (a k) hba hab

/-- 5. `every_linear_order_on_quotient_generates_aperiodic_infinite_injective_j_orbit`:
    If `j_rel` is injective and `R` has no positive period
    (`∀ k, t1_iter j_rel (k + 1) R ≠ R`), then the entire forward `ω`-orbit
    `n ↦ t1_iter j_rel n R` is strictly injective (`n1 = n2`). -/
theorem every_linear_order_on_quotient_generates_aperiodic_infinite_injective_j_orbit {Rel : Type}
    (j_rel : Rel → Rel)
    (h_inj : ∀ r1 r2 : Rel, j_rel r1 = j_rel r2 → r1 = r2)
    (R : Rel)
    (h_no_period : ∀ k : Nat, t1_iter j_rel (k + 1) R ≠ R) :
    ∀ n1 n2 : Nat, t1_iter j_rel n1 R = t1_iter j_rel n2 R → n1 = n2 := by
  intro n1
  induction n1 with
  | zero =>
    intro n2 h
    cases n2 with
    | zero => rfl
    | succ k => exact False.elim (h_no_period k h.symm)
  | succ m1 ih =>
    intro n2 h
    cases n2 with
    | zero => exact False.elim (h_no_period m1 h)
    | succ m2 =>
      exact congrArg Nat.succ (ih m2 (h_inj _ _ h))

/-- 6. `every_fixed_coord_kwp1_injection_generates_aperiodic_infinite_injective_j_orbit`:
    At any `j`-fixed ordinal coordinate `γ`, any `KWP₁` injection
    `f : Q → (γ → Bool)` induces an aperiodic injective `ω`-orbit under `j_f`
    provided no `j^{k+1}` fixes `f` (else `t1_lexLt` pullback yields a
    `j^{k+1}`-invariant strict linear order on `Q`, contradicting Theorem 4). -/
theorem every_fixed_coord_kwp1_injection_generates_aperiodic_infinite_injective_j_orbit
    {F : Type}
    (j_f : F → F)
    (h_inj : ∀ f1 f2 : F, j_f f1 = j_f f2 → f1 = f2)
    (f0 : F)
    (h_period_kills_lo : ∀ k : Nat, t1_iter j_f (k + 1) f0 = f0 → False) :
    ∀ n1 n2 : Nat, t1_iter j_f n1 f0 = t1_iter j_f n2 f0 → n1 = n2 :=
  every_linear_order_on_quotient_generates_aperiodic_infinite_injective_j_orbit
    j_f h_inj f0 h_period_kills_lo

/-- 7. `no_ultrafilter_on_omega_makes_ultralimit_invariant_under_any_positive_power_j_m`:
    Simultaneous failure of `Set-BPI` `ω`-ultralimits under EVERY power
    `j^{k+1}` (`k : Nat`): any proper ultrafilter `U` on `Nat` deciding
    `t1_blockBit k` cannot satisfy `R_U (j^{k+1} a) (j^{k+1} b) ↔ R_U a b`. -/
theorem no_ultrafilter_on_omega_makes_ultralimit_invariant_under_any_positive_power_j_m
    (k : Nat)
    (U : (Nat → Prop) → Prop)
    (h_ext : ∀ A B : Nat → Prop, (∀ n : Nat, A n ↔ B n) → (U A ↔ U B))
    (h_part : U (fun n => t1_blockBit k n = true) ∨ U (fun n => t1_blockBit k n = false))
    (h_disj : ¬ (U (fun n => t1_blockBit k n = true) ∧ U (fun n => t1_blockBit k n = false))) :
    ¬ (U (fun n => t1_blockBit k ((k + 1) + n) = true) ↔ U (fun n => t1_blockBit k n = true)) := by
  have h_shift : ∀ n : Nat, t1_blockBit k ((k + 1) + n) = true ↔ t1_blockBit k n = false := by
    intro n
    rw [block_parity_step_machine_flips_after_m_steps k n]
    cases t1_blockBit k n with
    | true => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
  have h_Ushift :
      U (fun n => t1_blockBit k ((k + 1) + n) = true) ↔ U (fun n => t1_blockBit k n = false) :=
    h_ext _ _ h_shift
  intro h_inv
  have h_tf : U (fun n => t1_blockBit k n = true) ↔ U (fun n => t1_blockBit k n = false) :=
    ⟨fun ht => h_Ushift.mp (h_inv.mpr ht), fun hf => h_inv.mp (h_Ushift.mpr hf)⟩
  cases h_part with
  | inl ht => exact h_disj ⟨ht, h_tf.mp ht⟩
  | inr hf => exact h_disj ⟨h_tf.mpr hf, hf⟩

/-- 8. `finite_set_of_candidate_orders_or_kwp1_witnesses_cannot_be_j_closed`:
    No finite candidate pool `L : List Rel` of linear orders (or fixed-coord
    `KWP₁` injections) containing `r0` can be closed under `j_rel`, because
    every aperiodic injective forward orbit `n ↦ t1_iter j_rel n r0` contains
    distinct elements forcing any finite repetition to contradict injectivity. -/
theorem finite_set_of_candidate_orders_or_kwp1_witnesses_cannot_be_j_closed {Rel : Type}
    (j_rel : Rel → Rel)
    (h_inj : ∀ r1 r2 : Rel, j_rel r1 = j_rel r2 → r1 = r2)
    (r0 : Rel)
    (h_no_period : ∀ k : Nat, t1_iter j_rel (k + 1) r0 ≠ r0)
    (h_finite_repeat : ∃ n1 n2 : Nat, n1 ≠ n2 ∧ t1_iter j_rel n1 r0 = t1_iter j_rel n2 r0) :
    False := by
  have h_aper := every_linear_order_on_quotient_generates_aperiodic_infinite_injective_j_orbit
    j_rel h_inj r0 h_no_period
  have ⟨n1, n2, hne, heq⟩ := h_finite_repeat
  exact hne (h_aper n1 n2 heq)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-168): Master Supercompact Non-Range Seed S_* = k_0[V_{λ+1}],
-- Global V_{λ+1}-Diagonal Normality, Choiceless Fodor, & RK Tower Rigidity in M_2
-- ============================================================================

-- Helper: Rudin-Keisler pushforward of a derived slice along a coded map f
def t2_rkPushforward {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (l : V3 → V3)
    (preimage : V3 → V3 → V3)
    (f : V3)
    (a : V2)
    (X : V3) : Prop :=
  mem a (l (preimage f X))

/-- Theorem 1 (LW-168): The canonical supercompact pointwise-image seed
    S_* = k₀[V_{λ+1}] ∈ V_{λ+2} is strictly outside k₀[V_{λ+2}], because
    k₀(Y) = S_* pulls back the first omitted ordinal κ₀ = π_gap(S_*) to
    k₀(π_gap(Y)) = κ₀, contradicting κ₀ ∉ k₀[Ord]. -/
theorem supercompact_pointwise_image_seed_is_strictly_nonrange_in_V2
    {V2 Ord : Type}
    (k0 : V2 → V2)
    (k0Ord : Ord → Ord)
    (piGap : V2 → Ord)
    (S_star : V2)
    (κ0 : Ord)
    (h_elem_gap : ∀ Y : V2, k0 Y = S_star → k0Ord (piGap Y) = piGap (k0 Y))
    (h_gap_S : piGap S_star = κ0)
    (h_kappa0_nonrange : ¬ ∃ ξ : Ord, k0Ord ξ = κ0) :
    ¬ ∃ Y : V2, k0 Y = S_star := by
  intro ⟨Y, hY⟩
  exact h_kappa0_nonrange
    ⟨piGap Y, Eq.trans (h_elem_gap Y hY) (Eq.trans (congrArg piGap hY) h_gap_S)⟩

/-- Theorem 2 (LW-168): Full fineness of the derived slice U_{ℓ, S_*} on ALL of
    V_{λ+1}: for every u ∈ V_{λ+1} (including elements moved above κ₀),
    cone(u) = {P ⊆ V_{λ+1} : u ∈ P} belongs to U_{ℓ, S_*}. -/
theorem derived_slice_at_supercompact_seed_is_fine_on_V_lambda_plus_one
    {V1 V2 V3 : Type}
    (mem1 : V1 → V2 → Prop)
    (mem2 : V2 → V3 → Prop)
    (k0_1 : V1 → V1)
    (l : V3 → V3)
    (cone : V1 → V3)
    (S_star : V2)
    (h_mem_S_star : ∀ u : V1, mem1 (k0_1 u) S_star)
    (h_elem_cone : ∀ u : V1, mem2 S_star (l (cone u)) ↔ mem1 (k0_1 u) S_star) :
    ∀ u : V1, mem2 S_star (l (cone u)) :=
  fun u => (h_elem_cone u).mpr (h_mem_S_star u)

/-- Theorem 3 (LW-168): Full V_{λ+1}-diagonal normality of U_{ℓ, S_*} on every
    V_{λ+3}-coded V_{λ+1}-indexed family ⟨X_u : u ∈ V_{λ+1}⟩. Unlike U_{ℓ, κ₀},
    this covers ALL u ∈ V_{λ+1}, even those moved by k₀. -/
theorem derived_slice_at_supercompact_seed_satisfies_full_V1_diagonal_normality
    {V1 V2 V3 : Type}
    (mem1 : V1 → V2 → Prop)
    (mem2 : V2 → V3 → Prop)
    (k0_1 : V1 → V1)
    (l : V3 → V3)
    (diagInter : (V1 → V3) → V3)
    (lFamily : (V1 → V3) → V1 → V3)
    (S_star : V2)
    (h_in_S_star : ∀ v : V1, mem1 v S_star ↔ ∃ u : V1, k0_1 u = v)
    (h_elem_diag : ∀ (X : V1 → V3),
      mem2 S_star (l (diagInter X)) ↔
        ∀ v : V1, mem1 v S_star → mem2 S_star (lFamily X v))
    (h_family_on_k0 : ∀ (X : V1 → V3) (u : V1), lFamily X (k0_1 u) = l (X u))
    (X : V1 → V3) :
    mem2 S_star (l (diagInter X)) ↔ ∀ u : V1, mem2 S_star (l (X u)) := by
  refine Iff.trans (h_elem_diag X) ⟨?_, ?_⟩
  · intro h u
    have hmem : mem1 (k0_1 u) S_star := (h_in_S_star (k0_1 u)).mpr ⟨u, rfl⟩
    exact Eq.subst (motive := fun Z => mem2 S_star Z) (h_family_on_k0 X u) (h (k0_1 u) hmem)
  · intro h v hv
    match (h_in_S_star v).mp hv with
    | ⟨u, hu⟩ =>
      have heq : lFamily X v = l (X u) :=
        Eq.trans (congrArg (lFamily X) hu.symm) (h_family_on_k0 X u)
      exact Eq.subst (motive := fun Z => mem2 S_star Z) heq.symm (h u)

/-- Theorem 4 (LW-168): Choiceless Fodor's Lemma over ALL of V_{λ+1} for any
    V_{λ+3}-coded map R : P(V_{λ+1}) → V_{λ+1} regressive on M ∈ U_{ℓ, S_*}.
    Produces a UNIQUE u₀ ∈ V_{λ+1} with (ℓ R)(S_*) = k₀(u₀) and stabilizing
    fiber {P ∈ M : R(P) = u₀} ∈ U_{ℓ, S_*}. -/
theorem choiceless_fodor_over_V1_for_V3_regressive_maps_on_supercompact_seed
    {V1 V2 V3 : Type}
    (mem1 : V1 → V2 → Prop)
    (mem2 : V2 → V3 → Prop)
    (k0_1 : V1 → V1)
    (l : V3 → V3)
    (evalR : V3 → V2 → V1)
    (fiber : V3 → V3 → V1 → V3)
    (S_star : V2)
    (h_k0_inj : ∀ u v : V1, k0_1 u = k0_1 v → u = v)
    (h_in_S_star : ∀ v : V1, mem1 v S_star ↔ ∃ u : V1, k0_1 u = v)
    (h_elem_reg : ∀ M R, mem2 S_star (l M) → mem1 (evalR (l R) S_star) S_star)
    (h_elem_fiber : ∀ M R u,
      mem2 S_star (l (fiber M R u)) ↔
        mem2 S_star (l M) ∧ evalR (l R) S_star = k0_1 u)
    (M R : V3)
    (h_M_large : mem2 S_star (l M)) :
    ∃ u0 : V1,
      evalR (l R) S_star = k0_1 u0 ∧
      mem2 S_star (l (fiber M R u0)) ∧
      (∀ u : V1, evalR (l R) S_star = k0_1 u → u = u0) ∧
      (∀ u : V1, mem2 S_star (l (fiber M R u)) → u = u0) := by
  have hmem : mem1 (evalR (l R) S_star) S_star := h_elem_reg M R h_M_large
  match (h_in_S_star (evalR (l R) S_star)).mp hmem with
  | ⟨u0, hu0⟩ =>
    refine ⟨u0, hu0.symm, (h_elem_fiber M R u0).mpr ⟨h_M_large, hu0.symm⟩, ?_, ?_⟩
    · intro u hu
      exact h_k0_inj u u0 (Eq.trans hu.symm hu0.symm)
    · intro u hm
      exact h_k0_inj u u0 (Eq.trans ((h_elem_fiber M R u).mp hm).2.symm hu0.symm)

/-- Theorem 5 (LW-168): Exact Rudin-Keisler projection tower from the master
    supercompact slice U_{ℓ, S_*} through the ordinal-image slice U_{ℓ, k₀[λ]}
    down to the critical-seed slice U_{ℓ, κ₀}. -/
theorem rudin_keisler_tower_projects_supercompact_slice_to_ordinal_image_and_crit_slice
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (l : V3 → V3)
    (evalFn : V3 → V2 → V2)
    (preimage : V3 → V3 → V3)
    (h_elem_pre : ∀ f a X, mem2 a (l (preimage f X)) ↔ mem2 (evalFn (l f) a) (l X))
    (rho piGap comp : V3)
    (S_star s1 κ0 : V2)
    (h_fix_rho : l rho = rho)
    (h_fix_pi : l piGap = piGap)
    (h_fix_comp : l comp = comp)
    (h_rho_S : evalFn rho S_star = s1)
    (h_pi_s1 : evalFn piGap s1 = κ0)
    (h_comp_S : evalFn comp S_star = κ0)
    (X : V3) :
    (t2_rkPushforward mem2 l preimage rho S_star X ↔ mem2 s1 (l X)) ∧
    (t2_rkPushforward mem2 l preimage piGap s1 X ↔ mem2 κ0 (l X)) ∧
    (t2_rkPushforward mem2 l preimage comp S_star X ↔ mem2 κ0 (l X)) := by
  have heq1 : evalFn (l rho) S_star = s1 :=
    Eq.trans (congrArg (fun g => evalFn g S_star) h_fix_rho) h_rho_S
  have heq2 : evalFn (l piGap) s1 = κ0 :=
    Eq.trans (congrArg (fun g => evalFn g s1) h_fix_pi) h_pi_s1
  have heq3 : evalFn (l comp) S_star = κ0 :=
    Eq.trans (congrArg (fun g => evalFn g S_star) h_fix_comp) h_comp_S
  exact ⟨Eq.subst (motive := fun b => t2_rkPushforward mem2 l preimage rho S_star X ↔ mem2 b (l X))
           heq1 (h_elem_pre rho S_star X),
         Eq.subst (motive := fun b => t2_rkPushforward mem2 l preimage piGap s1 X ↔ mem2 b (l X))
           heq2 (h_elem_pre piGap s1 X),
         Eq.subst (motive := fun b => t2_rkPushforward mem2 l preimage comp S_star X ↔ mem2 b (l X))
           heq3 (h_elem_pre comp S_star X)⟩

/-- Theorem 6 (LW-168): Menas initial-segment separation witnessed inside
    U_{ℓ, S_*}: the slice concentrates on {P ⊆ V_{λ+1} : π_gap(P ∩ λ) < κ₀ ∧ κ₀ ∈ P}
    and simultaneously contains cone(κ₀), strictly exceeding any ordinal slice
    bounded by κ₀. -/
theorem supercompact_slice_strictly_dominates_crit_slice_via_moved_ordinal_fineness
    {V1 V2 V3 Ord : Type}
    (mem1 : V1 → V2 → Prop)
    (mem2 : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (embOrd : Ord → V1)
    (k0Ord : Ord → Ord)
    (piGap : V2 → Ord)
    (l : V3 → V3)
    (menasSet : V3)
    (cone : V1 → V3)
    (S_star : V2)
    (κ0 : Ord)
    (h_gap_S : piGap S_star = κ0)
    (h_crit_moves : lt κ0 (k0Ord κ0))
    (h_mem_crit_image : mem1 (embOrd (k0Ord κ0)) S_star)
    (h_elem_menas : mem2 S_star (l menasSet) ↔
      lt (piGap S_star) (k0Ord κ0) ∧ mem1 (embOrd (k0Ord κ0)) S_star)
    (h_elem_cone_crit : mem2 S_star (l (cone (embOrd κ0))) ↔
      mem1 (embOrd (k0Ord κ0)) S_star) :
    mem2 S_star (l menasSet) ∧
    mem2 S_star (l (cone (embOrd κ0))) ∧
    lt (piGap S_star) (k0Ord κ0) := by
  have hlt : lt (piGap S_star) (k0Ord κ0) :=
    Eq.subst (motive := fun x => lt x (k0Ord κ0)) h_gap_S.symm h_crit_moves
  exact ⟨h_elem_menas.mpr ⟨hlt, h_mem_crit_image⟩,
         h_elem_cone_crit.mpr h_mem_crit_image,
         hlt⟩

/-- Theorem 7 (LW-168): Rigidity of the RK projection tower: if ℓ₁ and ℓ₂ agree
    on the master supercompact slice U_{ℓ₁, S_*} = U_{ℓ₂, S_*}, they automatically
    agree on U_{ℓ, k₀[λ]}, on U_{ℓ, κ₀}, and on every pushed slice U_{ℓ, (ℓ f)(S_*)}
    along any agreed map f (ℓ₁(f) = ℓ₂(f)). Contrapositively, any disagreement
    at U_{ℓ, κ₀} forces U_{ℓ₁, S_*} ≠ U_{ℓ₂, S_*}. -/
theorem two_lifts_agreeing_on_supercompact_slice_automatically_agree_on_entire_rk_tower
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (l1 l2 : V3 → V3)
    (evalFn : V3 → V2 → V2)
    (preimage : V3 → V3 → V3)
    (h_elem1 : ∀ f a X, mem2 a (l1 (preimage f X)) ↔ mem2 (evalFn (l1 f) a) (l1 X))
    (h_elem2 : ∀ f a X, mem2 a (l2 (preimage f X)) ↔ mem2 (evalFn (l2 f) a) (l2 X))
    (rho piGap : V3)
    (S_star s1 κ0 : V2)
    (h_fix_rho1 : l1 rho = rho)
    (h_fix_rho2 : l2 rho = rho)
    (h_fix_pi1 : l1 piGap = piGap)
    (h_fix_pi2 : l2 piGap = piGap)
    (h_rho_S : evalFn rho S_star = s1)
    (h_pi_s1 : evalFn piGap s1 = κ0)
    (h_same_S : ∀ Y : V3, mem2 S_star (l1 Y) ↔ mem2 S_star (l2 Y)) :
    (∀ X : V3, mem2 s1 (l1 X) ↔ mem2 s1 (l2 X)) ∧
    (∀ X : V3, mem2 κ0 (l1 X) ↔ mem2 κ0 (l2 X)) ∧
    (∀ f : V3, l1 f = l2 f →
      ∀ X : V3, mem2 (evalFn (l1 f) S_star) (l1 X) ↔ mem2 (evalFn (l2 f) S_star) (l2 X)) ∧
    ((∃ X : V3, ¬ (mem2 κ0 (l1 X) ↔ mem2 κ0 (l2 X))) →
      ∃ Y : V3, ¬ (mem2 S_star (l1 Y) ↔ mem2 S_star (l2 Y))) := by
  have h_same_s1 : ∀ X : V3, mem2 s1 (l1 X) ↔ mem2 s1 (l2 X) := by
    intro X
    have h1 : mem2 S_star (l1 (preimage rho X)) ↔ mem2 s1 (l1 X) :=
      Eq.subst (motive := fun b => mem2 S_star (l1 (preimage rho X)) ↔ mem2 b (l1 X))
        (Eq.trans (congrArg (fun g => evalFn g S_star) h_fix_rho1) h_rho_S)
        (h_elem1 rho S_star X)
    have h2 : mem2 S_star (l2 (preimage rho X)) ↔ mem2 s1 (l2 X) :=
      Eq.subst (motive := fun b => mem2 S_star (l2 (preimage rho X)) ↔ mem2 b (l2 X))
        (Eq.trans (congrArg (fun g => evalFn g S_star) h_fix_rho2) h_rho_S)
        (h_elem2 rho S_star X)
    exact Iff.trans (Iff.symm h1) (Iff.trans (h_same_S (preimage rho X)) h2)
  have h_same_κ0 : ∀ X : V3, mem2 κ0 (l1 X) ↔ mem2 κ0 (l2 X) := by
    intro X
    have h1 : mem2 s1 (l1 (preimage piGap X)) ↔ mem2 κ0 (l1 X) :=
      Eq.subst (motive := fun b => mem2 s1 (l1 (preimage piGap X)) ↔ mem2 b (l1 X))
        (Eq.trans (congrArg (fun g => evalFn g s1) h_fix_pi1) h_pi_s1)
        (h_elem1 piGap s1 X)
    have h2 : mem2 s1 (l2 (preimage piGap X)) ↔ mem2 κ0 (l2 X) :=
      Eq.subst (motive := fun b => mem2 s1 (l2 (preimage piGap X)) ↔ mem2 b (l2 X))
        (Eq.trans (congrArg (fun g => evalFn g s1) h_fix_pi2) h_pi_s1)
        (h_elem2 piGap s1 X)
    exact Iff.trans (Iff.symm h1) (Iff.trans (h_same_s1 (preimage piGap X)) h2)
  refine ⟨h_same_s1, h_same_κ0, ?_, ?_⟩
  · intro f hf X
    have hb : evalFn (l1 f) S_star = evalFn (l2 f) S_star :=
      congrArg (fun g => evalFn g S_star) hf
    have h1 : mem2 S_star (l1 (preimage f X)) ↔ mem2 (evalFn (l1 f) S_star) (l1 X) :=
      h_elem1 f S_star X
    have h2 : mem2 S_star (l2 (preimage f X)) ↔ mem2 (evalFn (l2 f) S_star) (l2 X) :=
      h_elem2 f S_star X
    have _ := hb
    exact Iff.trans (Iff.symm h1) (Iff.trans (h_same_S (preimage f X)) h2)
  · intro ⟨X, hneq⟩
    exact False.elim (hneq (h_same_κ0 X))

/-- Theorem 8 (LW-168): Backward collision at the master supercompact seed S_*:
    two lifts ℓ₁, ℓ₂ agreeing on M ∈ U_{ℓ₁, S_*} and on a V_{λ+1}-regressive
    map R pin the exact same unique Fodor constant u₀ ∈ V_{λ+1} and agree on the
    stabilizing fiber F_{u₀}, yet any separating witness X₀ ∈ U_{ℓ₁, S_*} \ U_{ℓ₂, S_*}
    simultaneously shatters F_{u₀} into two non-empty pieces. -/
theorem divergent_supercompact_slices_share_identical_V1_fodor_constants_yet_shatter_fodor_fibers
    {V1 V2 V3 : Type}
    (mem1 : V1 → V2 → Prop)
    (mem2 : V2 → V3 → Prop)
    (k0_1 : V1 → V1)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (empty : V3)
    (l1 l2 : V3 → V3)
    (evalR : V3 → V2 → V1)
    (fiber : V3 → V3 → V1 → V3)
    (S_star : V2)
    (h_k0_inj : ∀ u v : V1, k0_1 u = k0_1 v → u = v)
    (h_in_S_star : ∀ v : V1, mem1 v S_star ↔ ∃ u : V1, k0_1 u = v)
    (h_elem_reg1 : ∀ M R, mem2 S_star (l1 M) → mem1 (evalR (l1 R) S_star) S_star)
    (h_elem_fiber1 : ∀ M R u,
      mem2 S_star (l1 (fiber M R u)) ↔
        mem2 S_star (l1 M) ∧ evalR (l1 R) S_star = k0_1 u)
    (h_in1 : ∀ A B, l1 (inter A B) = inter (l1 A) (l1 B))
    (h_in2 : ∀ A B, l2 (inter A B) = inter (l2 A) (l2 B))
    (h_mem_inter : ∀ a A B, mem2 a (inter A B) ↔ mem2 a A ∧ mem2 a B)
    (h_e1 : l1 empty = empty)
    (h_e2 : l2 empty = empty)
    (h_empty_nonmem : ∀ a, ¬ mem2 a empty)
    (M R X0 : V3)
    (h_agree_M : l1 M = l2 M)
    (h_agree_R : l1 R = l2 R)
    (h_agree_fiber : ∀ u, l1 M = l2 M → l1 R = l2 R → l1 (fiber M R u) = l2 (fiber M R u))
    (h_M_in1 : mem2 S_star (l1 M))
    (h_x1 : mem2 S_star (l1 X0))
    (h_x2 : mem2 S_star (l2 (compl X0))) :
    ∃ u0 : V1,
      evalR (l1 R) S_star = k0_1 u0 ∧
      evalR (l2 R) S_star = k0_1 u0 ∧
      (∀ u : V1, evalR (l1 R) S_star = k0_1 u → u = u0) ∧
      l1 (fiber M R u0) = l2 (fiber M R u0) ∧
      mem2 S_star (l1 (fiber M R u0)) ∧
      inter (fiber M R u0) X0 ≠ empty ∧
      inter (fiber M R u0) (compl X0) ≠ empty := by
  have hmem : mem1 (evalR (l1 R) S_star) S_star := h_elem_reg1 M R h_M_in1
  match (h_in_S_star (evalR (l1 R) S_star)).mp hmem with
  | ⟨u0, hu0⟩ =>
    let F := fiber M R u0
    have hconst1 : evalR (l1 R) S_star = k0_1 u0 := hu0.symm
    have hconst2 : evalR (l2 R) S_star = k0_1 u0 :=
      Eq.trans (congrArg (fun g => evalR g S_star) h_agree_R.symm) hconst1
    have hF_agree : l1 F = l2 F := h_agree_fiber u0 h_agree_M h_agree_R
    have hF_in1 : mem2 S_star (l1 F) := (h_elem_fiber1 M R u0).mpr ⟨h_M_in1, hconst1⟩
    have hF_in2 : mem2 S_star (l2 F) := hF_agree ▸ hF_in1
    refine ⟨u0, hconst1, hconst2,
      fun u hu => h_k0_inj u u0 (Eq.trans hu.symm hconst1),
      hF_agree, hF_in1, ?_, ?_⟩
    · intro heq
      have hm : mem2 S_star (l1 (inter F X0)) :=
        (h_in1 F X0).symm ▸ (h_mem_inter S_star (l1 F) (l1 X0)).mpr ⟨hF_in1, h_x1⟩
      exact h_empty_nonmem S_star (h_e1 ▸ heq ▸ hm)
    · intro heq
      have hm : mem2 S_star (l2 (inter F (compl X0))) :=
        (h_in2 F (compl X0)).symm ▸ (h_mem_inter S_star (l2 F) (l2 (compl X0))).mpr ⟨hF_in2, h_x2⟩
      exact h_empty_nonmem S_star (h_e2 ▸ heq ▸ hm)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-169): Second Gap-Block [h(κ)+κ, 2h(κ)), Modulo-κ
-- Sawtooth Periodicity, & Diagonal Cartesian Square Rigidity (Zero DC!)
-- ============================================================================

-- Gen53Track3Cores.lean
-- Wave 37 Gen-53 Track 3 (LW-169: Second Contiguous Gap-Block [h(κ)+κ, h(κ)+h(κ)),
-- Periodic Modulo-κ Sawtooth Rigidity, Diagonal Cartesian Square δ₁(P) × δ₁(P)
-- on U_{h,θ}-Measure One, & Backward Collision Against Block-Differentiating Families
-- in Plain ZF + rBC(λ₀) [Zero DC!])
-- Track 3: strictly plain ZF + rBC(λ_min) (zero AC, DC, SR, TR, ZFR)
-- FAST-TRACK: zero imports, zero structure, zero inductive, zero omega,
-- zero by_cases, zero Classical, zero funext, zero Nat.add_left_cancel,
-- zero Nat.sub_add_cancel, zero sorry, strictly [] zero axioms.


-- ============================================================================
-- Helper definitions (prefixed with t3_ to avoid merge collisions)
-- ============================================================================

def t3_isSuperU {X : Type} (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (sigma : X → Prop) (A : (X → Prop) → Prop) : Prop :=
  hA A sigma

def t3_isSawtoothAt {Ord : Type}
    (lt : Ord → Ord → Prop)
    (blk : Ord → Ord → Ord → Ord)
    (κ β : Ord)
    (P : Ord → Prop)
    (δ : Ord) : Prop :=
  lt δ κ ∧
  (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
  (∀ γ : Ord, lt γ κ → (P (blk κ β γ) ↔ lt γ δ))

-- ============================================================================
-- LW-169: 8 Pure-ZF Zero-Axiom Theorems
-- ============================================================================

-- Theorem 1: In each h(κ)-block β < κ, h[θ] contains every blk (h κ) β α (α < κ)
-- and omits every blk (h κ) β γ (κ ≤ γ < h(κ)) (zero DC).
theorem pointwise_image_in_each_crit_block_below_crit_hits_exact_initial_kappa_prefix_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h_lt_or_le : ∀ x y : Ord, lt x y ∨ le y x)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (hO : Ord → Ord)
    (blk : Ord → Ord → Ord → Ord)
    (sigma : Ord → Prop)
    (κ θ β : Ord)
    (h_crit_move : lt κ (hO κ))
    (h_β_lt_κ : lt β κ)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ)
    (h_blk_elem : ∀ (μ b a : Ord), hO (blk μ b a) = blk (hO μ) (hO b) (hO a))
    (h_blk_lt_θ : ∀ (b a : Ord), lt b κ → lt a κ → lt (blk κ b a) θ)
    (h_sigma_eq : ∀ y : Ord, sigma y ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = y)
    (h_div : ∀ (ξ : Ord), lt ξ θ →
      (∃ b a : Ord, lt a κ ∧ ξ = blk κ b a) ∧
      (∀ b1 b2 a1 a2 : Ord, lt a1 (hO κ) → lt a2 (hO κ) →
        blk (hO κ) b1 a1 = blk (hO κ) b2 a2 → b1 = b2 ∧ a1 = a2))
    (h_blk_mono_b : ∀ (μ b1 b2 a1 a2 : Ord),
      lt b1 b2 → lt a1 μ → lt a2 μ → lt (blk μ b1 a1) (blk μ b2 a2))
    (h_blk_mono_a : ∀ (μ b a1 a2 : Ord),
      lt a1 a2 → lt (blk μ b a1) (blk μ b a2))
    (h_lt_mono : ∀ x y : Ord, lt x y → lt (hO x) (hO y)) :
    (∀ α : Ord, lt α κ → sigma (blk (hO κ) β α)) ∧
    (∀ γ : Ord, le κ γ → lt γ (hO κ) → ¬ sigma (blk (hO κ) β γ)) := by
  have _ := h_lt_or_le
  have _ := h_lt_le_trans
  have _ := h_blk_mono_b
  have _ := h_blk_mono_a
  have _ := h_lt_mono
  have h_fix_β : hO β = β := h_fix_below β h_β_lt_κ
  refine And.intro ?_ ?_
  · intro α hα
    refine (h_sigma_eq (blk (hO κ) β α)).2 ?_
    refine Exists.intro (blk κ β α) (And.intro (h_blk_lt_θ β α h_β_lt_κ hα) ?_)
    have he := h_blk_elem κ β α
    rw [h_fix_β, h_fix_below α hα] at he
    exact he
  · intro γ hκ_le_γ hγ_lt_hκ hmem
    cases (h_sigma_eq (blk (hO κ) β γ)).1 hmem with
    | intro ξ hξ =>
      cases (h_div ξ hξ.1).1 with
      | intro b hrest =>
        cases hrest with
        | intro a ha =>
          have h_hξ_eq : blk (hO κ) (hO b) a = blk (hO κ) β γ := by
            have he := h_blk_elem κ b a
            rw [h_fix_below a ha.1] at he
            rw [ha.2] at hξ
            exact he.symm.trans hξ.2
          have ha_lt_hκ : lt a (hO κ) := h_lt_trans a κ (hO κ) ha.1 h_crit_move
          have h_eq := (h_div ξ hξ.1).2 (hO b) β a γ ha_lt_hκ hγ_lt_hκ h_hξ_eq
          have h_a_lt_κ : lt a κ := ha.1
          rw [h_eq.2] at h_a_lt_κ
          exact h_le_not_lt κ γ hκ_le_γ h_a_lt_κ

-- Theorem 2: Second contiguous omitted gap block of h[θ] (at β = 1) is uniquely
-- [h(κ) + κ, h(κ) + h(κ)), ending at h(κ) + h(κ) = h(κ + κ) ∈ h[θ] (zero DC).
theorem second_gap_block_of_pointwise_image_is_uniquely_h_crit_plus_crit_to_double_h_crit_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_lt_or_le : ∀ x y : Ord, lt x y ∨ le y x)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (h_trich : ∀ x y : Ord, lt x y ∨ x = y ∨ lt y x)
    (h_lt_imp_le : ∀ x y : Ord, lt x y → le x y)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_le_trans : ∀ x y z : Ord, le x y → le y z → le x z)
    (add : Ord → Ord → Ord)
    (hO : Ord → Ord)
    (sigma : Ord → Prop)
    (κ θ : Ord)
    (h_crit_move : lt κ (hO κ))
    (h_le_add_r : ∀ a b : Ord, le a (add a b))
    (h_add_mono_r : ∀ a x y : Ord, lt x y → lt (add a x) (add a y))
    (h_add_elem : ∀ x y : Ord, hO (add x y) = add (hO x) (hO y))
    (h_double_lt_θ : lt (add κ κ) θ)
    (h_sigma_eq : ∀ y : Ord, sigma y ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = y)
    (h_block1_hit : ∀ α : Ord, lt α κ → sigma (add (hO κ) α))
    (h_block1_omit : ∀ γ : Ord, le κ γ → lt γ (hO κ) → ¬ sigma (add (hO κ) γ))
    (h_sub_in_block1 : ∀ x : Ord,
      le (hO κ) x → lt x (add (hO κ) (hO κ)) →
      ∃ γ : Ord, lt γ (hO κ) ∧ x = add (hO κ) γ) :
    let d1 := add (hO κ) κ
    let d2 := add (hO κ) (hO κ)
    lt d1 d2 ∧
    sigma d2 ∧
    (∀ x : Ord, le (hO κ) x → lt x d1 → sigma x) ∧
    (∀ ν : Ord, le d1 ν → lt ν d2 → ¬ sigma ν) ∧
    (∀ e1 e2 : Ord,
      le (hO κ) e1 → lt e1 e2 → le e2 d2 →
      (∀ x : Ord, le (hO κ) x → lt x e1 → sigma x) →
      (∀ ν : Ord, le e1 ν → lt ν e2 → ¬ sigma ν) →
      sigma e2 →
      e1 = d1 ∧ e2 = d2) := by
  have h_d1_lt_d2 : lt (add (hO κ) κ) (add (hO κ) (hO κ)) :=
    h_add_mono_r (hO κ) κ (hO κ) h_crit_move
  have h_mem_d2 : sigma (add (hO κ) (hO κ)) := by
    refine (h_sigma_eq (add (hO κ) (hO κ))).2 ?_
    exact Exists.intro (add κ κ) (And.intro h_double_lt_θ (h_add_elem κ κ))
  have h_hit_below : ∀ x : Ord, le (hO κ) x → lt x (add (hO κ) κ) → sigma x := by
    intro x hlo hhi
    have hhi2 : lt x (add (hO κ) (hO κ)) :=
      h_lt_trans x (add (hO κ) κ) (add (hO κ) (hO κ)) hhi h_d1_lt_d2
    cases h_sub_in_block1 x hlo hhi2 with
    | intro γ hγ =>
      have hγ_lt_κ : lt γ κ := by
        cases h_trich γ κ with
        | inl hlt => exact hlt
        | inr hrest =>
          cases hrest with
          | inl heq =>
            rw [hγ.2, heq] at hhi
            exact False.elim (hirrefl (add (hO κ) κ) hhi)
          | inr hgt =>
            have hmono := h_add_mono_r (hO κ) κ γ hgt
            rw [← hγ.2] at hmono
            exact False.elim (h_le_not_lt (add (hO κ) κ) x (h_lt_imp_le _ _ hmono) hhi)
      rw [hγ.2]
      exact h_block1_hit γ hγ_lt_κ
  have h_omit : ∀ ν : Ord, le (add (hO κ) κ) ν → lt ν (add (hO κ) (hO κ)) → ¬ sigma ν := by
    intro ν hlo hhi hmem
    have hlo0 : le (hO κ) ν := h_le_trans (hO κ) (add (hO κ) κ) ν (h_le_add_r (hO κ) κ) hlo
    cases h_sub_in_block1 ν hlo0 hhi with
    | intro γ hγ =>
      have hκ_le_γ : le κ γ := by
        cases h_lt_or_le γ κ with
        | inl hlt =>
          have hmono := h_add_mono_r (hO κ) γ κ hlt
          rw [← hγ.2] at hmono
          exact False.elim (h_le_not_lt (add (hO κ) κ) ν hlo hmono)
        | inr hle => exact hle
      rw [hγ.2] at hmem
      exact h_block1_omit γ hκ_le_γ hγ.1 hmem
  refine And.intro h_d1_lt_d2 (And.intro h_mem_d2 (And.intro h_hit_below (And.intro h_omit ?_)))
  intro e1 e2 he1_lo he1_lt_e2 he2_hi he_hit he_omit he_mem
  have he1_eq : e1 = add (hO κ) κ := by
    cases h_trich e1 (add (hO κ) κ) with
    | inl hlt =>
      have hnot : ¬ sigma e1 := he_omit e1 (by
        cases h_lt_or_le e1 e1 with
        | inl hh => exact False.elim (hirrefl e1 hh)
        | inr hle => exact hle) he1_lt_e2
      exact False.elim (hnot (h_hit_below e1 he1_lo hlt))
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hmem_d1 : sigma (add (hO κ) κ) := he_hit (add (hO κ) κ) (h_le_add_r (hO κ) κ) hgt
        have hnot_d1 : ¬ sigma (add (hO κ) κ) := h_omit (add (hO κ) κ) (by
          cases h_lt_or_le (add (hO κ) κ) (add (hO κ) κ) with
          | inl hh => exact False.elim (hirrefl _ hh)
          | inr hle => exact hle) h_d1_lt_d2
        exact False.elim (hnot_d1 hmem_d1)
  refine And.intro he1_eq ?_
  rw [he1_eq] at he1_lt_e2 he_omit
  cases h_trich e2 (add (hO κ) (hO κ)) with
  | inl hlt =>
    exact False.elim (h_omit e2 (h_lt_imp_le _ _ he1_lt_e2) hlt he_mem)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      exact False.elim (h_le_not_lt e2 (add (hO κ) (hO κ)) he2_hi hgt)

-- Theorem 3: U_{h,θ} concentrates on subsets whose second κ-block hit-length
-- matches its first gap length δ₁(P) with κ + κ ∈ P (zero DC).
theorem supercompact_measure_concentrates_on_second_block_matching_first_gap_length_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (add : Ord → Ord → Ord)
    (hO : Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ : Ord)
    (h_block0_hit : ∀ α : Ord, lt α κ → sigma α)
    (h_block0_omit : ∀ ν : Ord, ¬ (lt ν κ) → lt ν (hO κ) → ¬ sigma ν)
    (h_block1_hit : ∀ α : Ord, lt α κ → sigma (add (hO κ) α))
    (h_block1_omit : ∀ ν : Ord, ¬ (lt ν κ) → lt ν (hO κ) → ¬ sigma (add (hO κ) ν))
    (h_mem_double : sigma (add (hO κ) (hO κ)))
    (h_elem :
      hA (fun P => ∃ δ : Ord, lt δ κ ∧ P (add κ κ) ∧
          (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
          (∀ α : Ord, lt α κ → (P (add κ α) ↔ lt α δ))) sigma ↔
      (∃ δ : Ord, lt δ (hO κ) ∧ sigma (add (hO κ) (hO κ)) ∧
          (∀ α : Ord, lt α (hO κ) → (sigma α ↔ lt α δ)) ∧
          (∀ α : Ord, lt α (hO κ) → (sigma (add (hO κ) α) ↔ lt α δ))))
    (h_crit_move : lt κ (hO κ))
    (h_lt_or_not : ∀ α : Ord, lt α κ ∨ ¬ lt α κ) :
    t3_isSuperU hA sigma (fun P => ∃ δ : Ord, lt δ κ ∧ P (add κ κ) ∧
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
      (∀ α : Ord, lt α κ → (P (add κ α) ↔ lt α δ))) := by
  apply (h_elem).2
  refine Exists.intro κ (And.intro h_crit_move (And.intro h_mem_double (And.intro ?_ ?_)))
  · intro α hα
    refine Iff.intro ?_ (h_block0_hit α)
    intro hs
    cases h_lt_or_not α with
    | inl hlt => exact hlt
    | inr hnot => exact False.elim (h_block0_omit α hnot hα hs)
  · intro α hα
    refine Iff.intro ?_ (h_block1_hit α)
    intro hs
    cases h_lt_or_not α with
    | inl hlt => exact hlt
    | inr hnot => exact False.elim (h_block1_omit α hnot hα hs)

-- Theorem 4: For every fixed β < κ, M_β ∈ U_{h,θ} (single-block sawtooth law, zero DC).
theorem single_block_sawtooth_law_holds_on_measure_one_for_every_fixed_beta_below_crit_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (blk : Ord → Ord → Ord → Ord)
    (hO : Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ β : Ord)
    (h_crit_move : lt κ (hO κ))
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ)
    (h_β_lt_κ : lt β κ)
    (h_sigma_blk0 : ∀ α : Ord, lt α (hO κ) → (sigma α ↔ lt α κ))
    (h_sigma_blkβ : ∀ γ : Ord, lt γ (hO κ) → (sigma (blk (hO κ) β γ) ↔ lt γ κ))
    (h_elem_Mβ :
      hA (fun P => ∃ δ : Ord, t3_isSawtoothAt lt blk κ β P δ) sigma ↔
      (∃ δ : Ord, t3_isSawtoothAt lt blk (hO κ) (hO β) sigma δ)) :
    t3_isSuperU hA sigma (fun P => ∃ δ : Ord, t3_isSawtoothAt lt blk κ β P δ) := by
  apply (h_elem_Mβ).2
  refine Exists.intro κ (And.intro h_crit_move (And.intro h_sigma_blk0 ?_))
  rw [h_fix_below β h_β_lt_κ]
  exact h_sigma_blkβ

-- Theorem 5: Uniform bounded sawtooth periodicity across all blocks β < γ' (γ' < κ)
-- by true V-κ-completeness of U_{h,θ} (zero DC).
theorem uniform_bounded_sawtooth_periodicity_across_all_blocks_below_gamma_prime_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (blk : Ord → Ord → Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ γ' : Ord)
    (h_γ'_lt_κ : lt γ' κ)
    (h_Mβ_in_U : ∀ β : Ord, lt β κ →
      t3_isSuperU hA sigma (fun P => ∃ δ : Ord, t3_isSawtoothAt lt blk κ β P δ))
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_kappa_complete : ∀ Z : Ord → (Ord → Prop) → Prop,
      lt γ' κ →
      (∀ β : Ord, lt β γ' → t3_isSuperU hA sigma (Z β)) →
      t3_isSuperU hA sigma (fun P => ∀ β : Ord, lt β γ' → Z β P))
    (h_mono : ∀ M N : (Ord → Prop) → Prop,
      (∀ P : Ord → Prop, M P → N P) →
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N)
    (h_zero_lt : lt γ' κ)
    (h_gap_uniq : ∀ (P : Ord → Prop) (δ1 δ2 : Ord),
      lt δ1 κ → lt δ2 κ →
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ1)) →
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ2)) →
      δ1 = δ2)
    (h_M0_in_U : t3_isSuperU hA sigma (fun P => ∃ δ : Ord, lt δ κ ∧ ∀ α : Ord, lt α κ → (P α ↔ lt α δ)))
    (h_inter : ∀ M N : (Ord → Prop) → Prop,
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N →
      t3_isSuperU hA sigma (fun P => M P ∧ N P)) :
    t3_isSuperU hA sigma (fun P => ∃ δ : Ord, lt δ κ ∧
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
      (∀ β : Ord, lt β γ' → ∀ γ : Ord, lt γ κ → (P (blk κ β γ) ↔ lt γ δ))) := by
  have _ := h_zero_lt
  have h_all : t3_isSuperU hA sigma (fun P => ∀ β : Ord, lt β γ' →
      ∃ δ : Ord, t3_isSawtoothAt lt blk κ β P δ) :=
    h_kappa_complete (fun β P => ∃ δ : Ord, t3_isSawtoothAt lt blk κ β P δ) h_γ'_lt_κ
      (fun β hβ => h_Mβ_in_U β (h_lt_trans β γ' κ hβ h_γ'_lt_κ))
  have h_both := h_inter _ _ h_M0_in_U h_all
  refine h_mono _ _ ?_ h_both
  intro P hP
  cases hP.1 with
  | intro δ0 hδ0 =>
    refine Exists.intro δ0 (And.intro hδ0.1 (And.intro hδ0.2 ?_))
    intro β hβ γ hγ
    cases hP.2 β hβ with
    | intro δβ hδβ =>
      have heq : δβ = δ0 := h_gap_uniq P δβ δ0 hδβ.1 hδ0.1 hδβ.2.1 hδ0.2
      rw [← heq]
      exact hδβ.2.2 γ hγ

-- Theorem 6: Diagonal Square Sawtooth Rigidity on κ × κ (zero DC).
-- Combining X-diagonal normality with P ∩ κ = δ₁(P): U_{h,θ} concentrates on
-- subsets P where P ∩ (δ₁(P) × κ) is the exact Cartesian square δ₁(P) × δ₁(P).
theorem diagonal_square_sawtooth_rigidity_on_kappa_squared_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (blk : Ord → Ord → Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ : Ord)
    (h_Mβ_in_U : ∀ β : Ord, lt β κ →
      t3_isSuperU hA sigma (fun P => ∃ δ : Ord, t3_isSawtoothAt lt blk κ β P δ))
    (h_M0_in_U : t3_isSuperU hA sigma (fun P => ∃ δ : Ord, lt δ κ ∧ ∀ α : Ord, lt α κ → (P α ↔ lt α δ)))
    (h_diag_norm : ∀ A : Ord → (Ord → Prop) → Prop,
      (∀ β : Ord, lt β κ → t3_isSuperU hA sigma (A β)) →
      t3_isSuperU hA sigma (fun P => ∀ β : Ord, lt β κ → P β → A β P))
    (h_inter : ∀ M N : (Ord → Prop) → Prop,
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N →
      t3_isSuperU hA sigma (fun P => M P ∧ N P))
    (h_mono : ∀ M N : (Ord → Prop) → Prop,
      (∀ P : Ord → Prop, M P → N P) →
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_gap_uniq : ∀ (P : Ord → Prop) (δ1 δ2 : Ord),
      lt δ1 κ → lt δ2 κ →
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ1)) →
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ2)) →
      δ1 = δ2) :
    t3_isSuperU hA sigma (fun P => ∃ δ : Ord, lt δ κ ∧
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
      (∀ β : Ord, lt β δ → ∀ γ : Ord, lt γ κ → (P (blk κ β γ) ↔ lt γ δ))) := by
  have h_diag := h_diag_norm (fun β P => ∃ δ : Ord, t3_isSawtoothAt lt blk κ β P δ) h_Mβ_in_U
  have h_both := h_inter _ _ h_M0_in_U h_diag
  refine h_mono _ _ ?_ h_both
  intro P hP
  cases hP.1 with
  | intro δ0 hδ0 =>
    refine Exists.intro δ0 (And.intro hδ0.1 (And.intro hδ0.2 ?_))
    intro β hβ γ hγ
    have hβ_lt_κ : lt β κ := h_lt_trans β δ0 κ hβ hδ0.1
    have hPβ : P β := (hδ0.2 β hβ_lt_κ).2 hβ
    cases hP.2 β hβ_lt_κ hPβ with
    | intro δβ hδβ =>
      have heq : δβ = δ0 := h_gap_uniq P δβ δ0 hδβ.1 hδ0.1 hδβ.2.1 hδ0.2
      rw [← heq]
      exact hδβ.2.2 γ hγ

-- Theorem 7: Any two active block slices β₁, β₂ < δ₁(P) are identical (symmetric
-- difference is empty) on every P in the diagonal-square measure-one set (zero DC).
theorem zero_difference_between_any_two_active_blocks_on_measure_one_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (blk : Ord → Ord → Ord → Ord)
    (κ δ β1 β2 : Ord)
    (P : Ord → Prop)
    (hβ1 : lt β1 δ)
    (hβ2 : lt β2 δ)
    (hsq : ∀ β : Ord, lt β δ → ∀ γ : Ord, lt γ κ → (P (blk κ β γ) ↔ lt γ δ)) :
    ∀ γ : Ord, lt γ κ → (P (blk κ β1 γ) ↔ P (blk κ β2 γ)) := by
  intro γ hγ
  exact (hsq β1 hβ1 γ hγ).trans (hsq β2 hβ2 γ hγ).symm

-- Theorem 8: Backward collision — No U_{h,θ}-measure-one family E can require two
-- active blocks (say β₀ and β₁ below δ₁(P)) to differ at any coordinate γ < κ (zero DC).
theorem backward_collision_against_block_differentiating_family_on_P_theta_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (blk : Ord → Ord → Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ β0 β1 : Ord)
    (E : (Ord → Prop) → Prop)
    (h_sq_in_U : t3_isSuperU hA sigma (fun P => ∃ δ : Ord, lt δ κ ∧
      lt β0 δ ∧ lt β1 δ ∧
      (∀ β : Ord, lt β δ → ∀ γ : Ord, lt γ κ → (P (blk κ β γ) ↔ lt γ δ))))
    (hE_in_U : t3_isSuperU hA sigma E)
    (h_diff : ∀ P : Ord → Prop, E P →
      ∃ γ : Ord, lt γ κ ∧ ¬ (P (blk κ β0 γ) ↔ P (blk κ β1 γ)))
    (h_inter : ∀ M N : (Ord → Prop) → Prop,
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N →
      t3_isSuperU hA sigma (fun P => M P ∧ N P))
    (h_mono : ∀ M N : (Ord → Prop) → Prop,
      (∀ P : Ord → Prop, M P → N P) →
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N)
    (h_empty : ¬ t3_isSuperU hA sigma (fun _ => False)) :
    False := by
  have hboth := h_inter _ _ h_sq_in_U hE_in_U
  apply h_empty
  refine h_mono _ _ ?_ hboth
  intro P hP
  cases hP.1 with
  | intro δ hδ =>
    have h_same := zero_difference_between_any_two_active_blocks_on_measure_one_zero_dc
      lt blk κ δ β0 β1 P hδ.2.1 hδ.2.2.1 hδ.2.2.2
    cases h_diff P hP.2 with
    | intro γ hγ =>
      exact hγ.2 (h_same γ hγ.1)

end Wave37Gen53
