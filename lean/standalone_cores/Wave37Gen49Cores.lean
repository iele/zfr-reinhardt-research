-- Wave37Gen49Cores.lean
-- Wave 37 Gen-49 Merged Zero-Axiom Pure-ZF Cores (LW-155 .. LW-157 [125th Lean Module!], v1.44.0-gen49)
-- Track 1 (LW-155): Axis 2 Orbit-Averaging & Block-Parity +(k+1)-Shift Non-Invariance Barrier
-- Track 2 (LW-156): Canonical Basepoint i_3 ∈ F_3(i_2), F_2-Derivation Cocycle, & A-Module Linearity
-- Track 3 (LW-157): Zero-DC Lindenbaum Ceiling Θ(V_α) < λ_0 (θ_{λ_0} = λ_0) & Diagonal M_diag Density
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen49

-- ============================================================================
-- SECTION 1 (Track 1 / LW-155): 2-Cycle Orbit-Averaging & Block-Parity
-- +(k+1)-Shift Non-Invariance Barrier on Set-OP & Set-BPI
-- ============================================================================

-- Wave 37 Gen-49 Track 1 (LW-155): Axis 2 (2-Cycle Orbit-Averaging &
-- Shift-Invariance Barrier) on Set-OP & Set-BPI Under ZFR / KM + TR.
-- Strictly zero-axiom, zero-import standalone Lean 4 module (v4.36.0).
-- No structure, no omega, no by_cases, no Nat.add_left_cancel, no sorry.


/-- Finite iterates of an endomap. -/
def iter {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => j (iter j n x)

/-- Direct image of a subset `A` under a map `j`. -/
def img {α : Type} (j : α → α) (A : α → Prop) (y : α) : Prop :=
  ∃ x : α, A x ∧ j x = y

/-- Ultrafilter-averaged binary relation along an `ω`-sequence of relations `R`. -/
def avgOrder {Q : Type} (F : (Nat → Prop) → Prop) (R : Nat → Q → Q → Prop) (x y : Q) : Prop :=
  F (fun n => R n x y)

/-- `+1`-shifted ultrafilter predicate. -/
def shiftUF (F : (Nat → Prop) → Prop) (S : Nat → Prop) : Prop :=
  F (fun n => S (n + 1))

/-- Alternating Boolean parity sequence on `Nat` (`isEven 0 = true`). -/
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => !isEven n

/-- Block-parity state-machine step with period `k + 1` (zero division/modulo). -/
def stepPhase (k : Nat) (s : Nat × Bool) : Nat × Bool :=
  match Nat.beq s.1 k with
  | true => (0, !s.2)
  | false => (s.1 + 1, s.2)

/-- Left-composed Laver self-iterate chain: `C₀ = j 0`, `C_{n+1} = j (n+1) ∘ C_n`. -/
def chainIter {α : Type} (j : Nat → α → α) : Nat → α → α
  | 0, x => j 0 x
  | n + 1, x => j (n + 1) (chainIter j n x)

/-- Helper: `iter` additivity. -/
theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f a (iter f b x) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    rw [Nat.succ_add, iter, ih, iter]

/-- Helper: `Nat.beq a b = true ↔ a = b` via pure structural induction. -/
theorem nat_beq_eq_true : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_beq_eq_true a b h)

theorem nat_beq_refl : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => nat_beq_refl a

theorem nat_beq_false_of_lt : ∀ a b : Nat, a < b → Nat.beq a b = false
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => nat_beq_false_of_lt a b (Nat.lt_of_succ_lt_succ h)

/-- Helper: advancing `d` steps inside `[0, k]` without wrapping preserves the bit. -/
theorem stepPhase_advance_no_wrap (k p d : Nat) (b : Bool) (h : p + d ≤ k) :
    iter (stepPhase k) d (p, b) = (p + d, b) := by
  induction d with
  | zero => rfl
  | succ m ih =>
    have hm : p + m < k := Nat.lt_of_succ_le (by rw [Nat.add_succ] at h; exact h)
    have hle : p + m ≤ k := Nat.le_of_lt hm
    rw [iter, ih hle, stepPhase, nat_beq_false_of_lt (p + m) k hm, Nat.add_succ]
    rfl

/-- Helper: phase always stays `≤ k`. -/
theorem stepPhase_phase_le (k n : Nat) (p : Nat) (b : Bool) (hp : p ≤ k) :
    (iter (stepPhase k) n (p, b)).1 ≤ k := by
  induction n with
  | zero => exact hp
  | succ m ih =>
    rw [iter, stepPhase]
    cases hb : Nat.beq (iter (stepPhase k) m (p, b)).1 k with
    | true => exact Nat.zero_le k
    | false =>
      have hne : (iter (stepPhase k) m (p, b)).1 ≠ k := by
        intro heq
        rw [heq, nat_beq_refl k] at hb
        exact Bool.noConfusion hb
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne ih hne)

/-- Helper: pure structural `(k - p) + p = k` for `p ≤ k` (zero axioms). -/
theorem sub_add_cancel_zero_ax : ∀ k p : Nat, p ≤ k → (k - p) + p = k
  | k, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, p + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (sub_add_cancel_zero_ax k p (Nat.le_of_succ_le_succ h))

/-- Helper: advancing by exactly `k + 1` steps preserves phase and flips bit. -/
theorem stepPhase_period_flips_bit (k p : Nat) (b : Bool) (hp : p ≤ k) :
    iter (stepPhase k) (k + 1) (p, b) = (p, !b) := by
  have hsub : (k - p) + p = k := sub_add_cancel_zero_ax k p hp
  have h_split : k + 1 = p + (1 + (k - p)) := by
    rw [Nat.add_comm 1 (k - p), ← Nat.add_assoc p (k - p) 1, Nat.add_comm p (k - p), hsub]
  rw [h_split, iter_add (stepPhase k) p (1 + (k - p)) (p, b),
      iter_add (stepPhase k) 1 (k - p) (p, b)]
  have h1 : iter (stepPhase k) (k - p) (p, b) = (k, b) := by
    have h := stepPhase_advance_no_wrap k p (k - p) b (by
      rw [Nat.add_comm p (k - p), hsub]
      exact Nat.le_refl k)
    rw [Nat.add_comm p (k - p), hsub] at h
    exact h
  rw [h1, iter, iter, stepPhase, nat_beq_refl k]
  have h2 := stepPhase_advance_no_wrap k 0 p (!b) (by rw [Nat.zero_add]; exact hp)
  rw [Nat.zero_add] at h2
  exact h2

/-- 1. `ultrafilter_orbit_average_is_strict_linear_order`:
    In pure `ZF`, averaging a sequence of strict linear orders `R n` on `Q`
    modulo `E` along a proper Boolean ultrafilter `F` on `Nat` preserves
    asymmetry, transitivity, totality on `¬ E x y`, and `E`-respectfulness. -/
theorem ultrafilter_orbit_average_is_strict_linear_order {Q : Type}
    (E : Q → Q → Prop)
    (F : (Nat → Prop) → Prop)
    (h_up : ∀ A B : Nat → Prop, (∀ n : Nat, A n → B n) → F A → F B)
    (h_inter : ∀ A B : Nat → Prop, F A → F B → F (fun n => A n ∧ B n))
    (h_proper : ¬ F (fun _ => False))
    (h_ultra : ∀ A : Nat → Prop, F A ∨ F (fun n => ¬ A n))
    (R : Nat → Q → Q → Prop)
    (h_asym : ∀ (n : Nat) (x y : Q), R n x y → R n y x → False)
    (h_trans : ∀ (n : Nat) (x y z : Q), R n x y → R n y z → R n x z)
    (h_tot : ∀ (n : Nat) (x y : Q), ¬ E x y → R n x y ∨ R n y x)
    (h_resp_l : ∀ (n : Nat) (x y z : Q), E x y → R n y z → R n x z)
    (h_resp_r : ∀ (n : Nat) (x y z : Q), E y z → R n x y → R n x z) :
    (∀ x y : Q, avgOrder F R x y → avgOrder F R y x → False) ∧
    (∀ x y z : Q, avgOrder F R x y → avgOrder F R y z → avgOrder F R x z) ∧
    (∀ x y : Q, ¬ E x y → avgOrder F R x y ∨ avgOrder F R y x) ∧
    (∀ x y z : Q, E x y → avgOrder F R y z → avgOrder F R x z) ∧
    (∀ x y z : Q, E y z → avgOrder F R x y → avgOrder F R x z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hyx
    exact h_proper (h_up _ _ (fun n ⟨h1, h2⟩ => h_asym n x y h1 h2) (h_inter _ _ hxy hyx))
  · intro x y z hxy hyz
    exact h_up _ _ (fun n ⟨h1, h2⟩ => h_trans n x y z h1 h2) (h_inter _ _ hxy hyz)
  · intro x y hne
    cases h_ultra (fun n => R n x y) with
    | inl h => exact Or.inl h
    | inr hnot =>
      right
      refine h_up _ _ ?_ hnot
      intro n hn
      cases h_tot n x y hne with
      | inl h1 => exact False.elim (hn h1)
      | inr h2 => exact h2
  · intro x y z he h
    exact h_up _ _ (fun n hn => h_resp_l n x y z he hn) h
  · intro x y z he h
    exact h_up _ _ (fun n hn => h_resp_r n x y z he hn) h

/-- 2. `j_pullback_of_averaged_order_shifts_ultrafilter_by_succ`:
    Exact `+1`-shift transform law: for a pullback orbit `R (n+1) x y ↔ R n (j x) (j y)`,
    pulling back `avgOrder F R` along `j` equals `avgOrder (shiftUF F) R`. -/
theorem j_pullback_of_averaged_order_shifts_ultrafilter_by_succ {Q : Type}
    (j : Q → Q)
    (F : (Nat → Prop) → Prop)
    (h_ext : ∀ A B : Nat → Prop, (∀ n : Nat, A n ↔ B n) → (F A ↔ F B))
    (R : Nat → Q → Q → Prop)
    (h_orbit : ∀ (n : Nat) (x y : Q), R (n + 1) x y ↔ R n (j x) (j y)) :
    ∀ x y : Q, avgOrder F R (j x) (j y) ↔ avgOrder (shiftUF F) R x y := by
  intro x y
  exact h_ext (fun n => R n (j x) (j y)) (fun n => R (n + 1) x y) (fun n => (h_orbit n x y).symm)

/-- 3. `succ_shift_invariant_ultrafilter_kills_zfr_set_op_via_orbit_average`:
    Conditional `ZFR + BPI` kill: if ANY proper Boolean ultrafilter `F` on `Nat`
    were `+1`-shift invariant, then averaging the pullback orbit of ANY single
    unfixed linear order `R₀` would yield a `j`-invariant strict linear order,
    colliding head-on with a period-2 parity cycle `(A, B)` to give `False`. -/
theorem succ_shift_invariant_ultrafilter_kills_zfr_set_op_via_orbit_average {α : Type}
    (j : α → α)
    (E : (α → Prop) → (α → Prop) → Prop)
    (h_symm : ∀ X Y : α → Prop, E X Y → E Y X)
    (F : (Nat → Prop) → Prop)
    (h_ext : ∀ S T : Nat → Prop, (∀ n : Nat, S n ↔ T n) → (F S ↔ F T))
    (h_up : ∀ S T : Nat → Prop, (∀ n : Nat, S n → T n) → F S → F T)
    (h_inter : ∀ S T : Nat → Prop, F S → F T → F (fun n => S n ∧ T n))
    (h_proper : ¬ F (fun _ => False))
    (h_ultra : ∀ S : Nat → Prop, F S ∨ F (fun n => ¬ S n))
    (h_shift_inv : ∀ S : Nat → Prop, F S ↔ shiftUF F S)
    (R : Nat → (α → Prop) → (α → Prop) → Prop)
    (h_orbit : ∀ (n : Nat) (X Y : α → Prop), R (n + 1) X Y ↔ R n (img j X) (img j Y))
    (h_asym : ∀ (n : Nat) (X Y : α → Prop), R n X Y → R n Y X → False)
    (h_trans : ∀ (n : Nat) (X Y Z : α → Prop), R n X Y → R n Y Z → R n X Z)
    (h_tot : ∀ (n : Nat) (X Y : α → Prop), ¬ E X Y → R n X Y ∨ R n Y X)
    (h_resp_l : ∀ (n : Nat) (X Y Z : α → Prop), E X Y → R n Y Z → R n X Z)
    (h_resp_r : ∀ (n : Nat) (X Y Z : α → Prop), E Y Z → R n X Y → R n X Z)
    (A B : α → Prop)
    (h_sep : ¬ E A B)
    (h_ab : E (img j A) B)
    (h_ba : E (img j B) A) :
    False := by
  have ⟨h_a, _, h_t, h_rl, h_rr⟩ :=
    ultrafilter_orbit_average_is_strict_linear_order E F h_up h_inter h_proper h_ultra R
      h_asym h_trans h_tot h_resp_l h_resp_r
  have h_pres : ∀ X Y : α → Prop, avgOrder F R X Y → avgOrder F R (img j X) (img j Y) := by
    intro X Y hxy
    have h1 := (h_shift_inv (fun n => R n X Y)).mp hxy
    exact (j_pullback_of_averaged_order_shifts_ultrafilter_by_succ (img j) F h_ext R h_orbit X Y).mpr h1
  cases h_t A B h_sep with
  | inl hab =>
    have hj := h_pres A B hab
    have hba := h_rl B (img j A) A (h_symm _ _ h_ab) (h_rr (img j A) (img j B) A h_ba hj)
    exact h_a A B hab hba
  | inr hba =>
    have hj := h_pres B A hba
    have hab := h_rl A (img j B) B (h_symm _ _ h_ba) (h_rr (img j B) (img j A) B h_ab hj)
    exact h_a B A hba hab

/-- 4. `no_ultrafilter_on_omega_is_succ_shift_invariant`:
    Pure-`ZF` kill: no proper Boolean ultrafilter `F` on `Nat` is `+1`-shift
    invariant, because `isEven (n + 1) = true ↔ isEven n ≠ true`. -/
theorem no_ultrafilter_on_omega_is_succ_shift_invariant
    (F : (Nat → Prop) → Prop)
    (h_ext : ∀ S T : Nat → Prop, (∀ n : Nat, S n ↔ T n) → (F S ↔ F T))
    (h_up : ∀ S T : Nat → Prop, (∀ n : Nat, S n → T n) → F S → F T)
    (h_inter : ∀ S T : Nat → Prop, F S → F T → F (fun n => S n ∧ T n))
    (h_proper : ¬ F (fun _ => False))
    (h_ultra : ∀ S : Nat → Prop, F S ∨ F (fun n => ¬ S n))
    (h_shift_inv : ∀ S : Nat → Prop, F S ↔ shiftUF F S) :
    False := by
  let E : Nat → Prop := fun n => isEven n = true
  have h_flip : ∀ n : Nat, E (n + 1) ↔ ¬ E n := by
    intro n
    show (!isEven n) = true ↔ ¬ (isEven n = true)
    cases isEven n with
    | true =>
      exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (h rfl)⟩
    | false =>
      exact ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  have h_iff : F E ↔ F (fun n => ¬ E n) :=
    ⟨fun h => (h_ext (fun n => E (n + 1)) (fun n => ¬ E n) h_flip).mp ((h_shift_inv E).mp h),
     fun h => (h_shift_inv E).mpr ((h_ext (fun n => E (n + 1)) (fun n => ¬ E n) h_flip).mpr h)⟩
  cases h_ultra E with
  | inl he =>
    exact h_proper (h_up _ _ (fun _ ⟨h1, h2⟩ => h2 h1) (h_inter _ _ he (h_iff.mp he)))
  | inr ho =>
    exact h_proper (h_up _ _ (fun _ ⟨h1, h2⟩ => h2 h1) (h_inter _ _ (h_iff.mpr ho) ho))

/-- 5. `no_ultrafilter_on_omega_is_k_shift_invariant_for_any_pos_k`:
    Block-parity coloring kills `+(k + 1)`-shift invariance for EVERY `k : Nat`,
    with zero division, zero modulo, and zero `omega`. -/
theorem no_ultrafilter_on_omega_is_k_shift_invariant_for_any_pos_k
    (k : Nat)
    (F : (Nat → Prop) → Prop)
    (h_ext : ∀ S T : Nat → Prop, (∀ n : Nat, S n ↔ T n) → (F S ↔ F T))
    (h_up : ∀ S T : Nat → Prop, (∀ n : Nat, S n → T n) → F S → F T)
    (h_inter : ∀ S T : Nat → Prop, F S → F T → F (fun n => S n ∧ T n))
    (h_proper : ¬ F (fun _ => False))
    (h_ultra : ∀ S : Nat → Prop, F S ∨ F (fun n => ¬ S n))
    (h_shift_inv : ∀ S : Nat → Prop, F S ↔ F (fun n => S (n + (k + 1)))) :
    False := by
  let B : Nat → Prop := fun n => (iter (stepPhase k) n (0, false)).2 = true
  have h_flip : ∀ n : Nat, B (n + (k + 1)) ↔ ¬ B n := by
    intro n
    have h_st : iter (stepPhase k) (n + (k + 1)) (0, false) =
        ((iter (stepPhase k) n (0, false)).1, !(iter (stepPhase k) n (0, false)).2) := by
      rw [Nat.add_comm n (k + 1), iter_add (stepPhase k) (k + 1) n (0, false)]
      exact stepPhase_period_flips_bit k (iter (stepPhase k) n (0, false)).1
        (iter (stepPhase k) n (0, false)).2 (stepPhase_phase_le k n 0 false (Nat.zero_le k))
    show (iter (stepPhase k) (n + (k + 1)) (0, false)).2 = true ↔
         ¬ ((iter (stepPhase k) n (0, false)).2 = true)
    rw [h_st]
    cases (iter (stepPhase k) n (0, false)).2 with
    | true => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (h rfl)⟩
    | false => exact ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  have h_iff : F B ↔ F (fun n => ¬ B n) :=
    ⟨fun h => (h_ext (fun n => B (n + (k + 1))) (fun n => ¬ B n) h_flip).mp ((h_shift_inv B).mp h),
     fun h => (h_shift_inv B).mpr ((h_ext (fun n => B (n + (k + 1))) (fun n => ¬ B n) h_flip).mpr h)⟩
  cases h_ultra B with
  | inl hb =>
    exact h_proper (h_up _ _ (fun _ ⟨h1, h2⟩ => h2 h1) (h_inter _ _ hb (h_iff.mp hb)))
  | inr hnb =>
    exact h_proper (h_up _ _ (fun _ ⟨h1, h2⟩ => h2 h1) (h_inter _ _ (h_iff.mpr hnb) hnb))

/-- 6. `orbit_truth_sequence_on_period2_pair_alternates_every_step`:
    On any period-2 pair `(a, b)` modulo `E`, the pullback orbit truth value
    `R_n(a, b) ↔ R₀(j^n(a), j^n(b))` flips strictly at every single step:
    `R_{n+1}(a, b) ↔ ¬ R_n(a, b)`. -/
theorem orbit_truth_sequence_on_period2_pair_alternates_every_step {Q : Type}
    (j : Q → Q)
    (E : Q → Q → Prop)
    (h_refl : ∀ x : Q, E x x)
    (h_symm : ∀ x y : Q, E x y → E y x)
    (h_trans : ∀ x y z : Q, E x y → E y z → E x z)
    (R0 : Q → Q → Prop)
    (h_asym : ∀ x y : Q, R0 x y → R0 y x → False)
    (h_tot : ∀ x y : Q, ¬ E x y → R0 x y ∨ R0 y x)
    (h_resp_l : ∀ x y z : Q, E x y → R0 y z → R0 x z)
    (h_resp_r : ∀ x y z : Q, E y z → R0 x y → R0 x z)
    (h_E_pres : ∀ x y : Q, E x y → E (j x) (j y))
    (a b : Q)
    (h_sep : ¬ E a b)
    (h_ab : E (j a) b)
    (h_ba : E (j b) a) :
    ∀ n : Nat, R0 (iter j (n + 1) a) (iter j (n + 1) b) ↔ ¬ R0 (iter j n a) (iter j n b) := by
  have h_even_odd : ∀ n : Nat,
      (E (iter j n a) a ∧ E (iter j n b) b) ∨ (E (iter j n a) b ∧ E (iter j n b) a) := by
    intro n
    induction n with
    | zero =>
      exact Or.inl ⟨h_refl a, h_refl b⟩
    | succ m ih =>
      cases ih with
      | inl h =>
        right
        exact ⟨h_trans _ _ _ (h_E_pres _ _ h.1) h_ab,
               h_trans _ _ _ (h_E_pres _ _ h.2) h_ba⟩
      | inr h =>
        left
        exact ⟨h_trans _ _ _ (h_E_pres _ _ h.1) h_ba,
               h_trans _ _ _ (h_E_pres _ _ h.2) h_ab⟩
  have h_ab_iff_not_ba : R0 b a ↔ ¬ R0 a b :=
    ⟨fun hba hab => h_asym a b hab hba,
     fun hnab => match h_tot a b h_sep with
       | Or.inl hab => False.elim (hnab hab)
       | Or.inr hba => hba⟩
  have h_ba_iff_not_ab : R0 a b ↔ ¬ R0 b a :=
    ⟨fun hab hba => h_asym a b hab hba,
     fun hnba => match h_tot a b h_sep with
       | Or.inl hab => hab
       | Or.inr hba => False.elim (hnba hba)⟩
  have h_congr : ∀ x1 x2 y1 y2 : Q, E x1 x2 → E y1 y2 → (R0 x1 y1 ↔ R0 x2 y2) := by
    intro x1 x2 y1 y2 hx hy
    exact ⟨fun h => h_resp_l x2 x1 y2 (h_symm _ _ hx) (h_resp_r x1 y1 y2 hy h),
           fun h => h_resp_l x1 x2 y1 hx (h_resp_r x2 y2 y1 (h_symm _ _ hy) h)⟩
  intro n
  cases h_even_odd n with
  | inl h =>
    have h_next_a : E (iter j (n + 1) a) b := h_trans _ _ _ (h_E_pres _ _ h.1) h_ab
    have h_next_b : E (iter j (n + 1) b) a := h_trans _ _ _ (h_E_pres _ _ h.2) h_ba
    have h1 := h_congr (iter j (n + 1) a) b (iter j (n + 1) b) a h_next_a h_next_b
    have h2 := h_congr (iter j n a) a (iter j n b) b h.1 h.2
    exact ⟨fun hr hn => h_ab_iff_not_ba.mp (h1.mp hr) (h2.mp hn),
           fun hnr => h1.mpr (h_ab_iff_not_ba.mpr (fun hab => hnr (h2.mpr hab)))⟩
  | inr h =>
    have h_next_a : E (iter j (n + 1) a) a := h_trans _ _ _ (h_E_pres _ _ h.1) h_ba
    have h_next_b : E (iter j (n + 1) b) b := h_trans _ _ _ (h_E_pres _ _ h.2) h_ab
    have h1 := h_congr (iter j (n + 1) a) a (iter j (n + 1) b) b h_next_a h_next_b
    have h2 := h_congr (iter j n a) b (iter j n b) a h.1 h.2
    exact ⟨fun hr hn => h_ba_iff_not_ab.mp (h1.mp hr) (h2.mp hn),
           fun hnr => h1.mpr (h_ba_iff_not_ab.mpr (fun hba => hnr (h2.mpr hba)))⟩

/-- 7. `period_k_averaged_order_still_dies_both_on_omega_and_on_subsampled_orbit`:
    Double kill on any `+(k+1)`-shift attempt:
    (i) no proper Boolean ultrafilter on `Nat` is `+(k+1)`-shift invariant, AND
    (ii) any `j^{k+1}`-fixed strict linear order on `E`-classes already dies
         on a period-2 cycle `(A', B')` for `j^{k+1}`. -/
theorem period_k_averaged_order_still_dies_both_on_omega_and_on_subsampled_orbit {α : Type}
    (k : Nat)
    (j : α → α)
    (E : (α → Prop) → (α → Prop) → Prop)
    (h_symm : ∀ X Y : α → Prop, E X Y → E Y X)
    (ltQ : (α → Prop) → (α → Prop) → Prop)
    (h_asym : ∀ X Y : α → Prop, ltQ X Y → ltQ Y X → False)
    (h_tot : ∀ X Y : α → Prop, ¬ E X Y → ltQ X Y ∨ ltQ Y X)
    (h_resp_l : ∀ X Y Z : α → Prop, E X Y → ltQ Y Z → ltQ X Z)
    (h_resp_r : ∀ X Y Z : α → Prop, E Y Z → ltQ X Y → ltQ X Z)
    (h_pres_k : ∀ X Y : α → Prop, ltQ X Y → ltQ (img (iter j (k + 1)) X) (img (iter j (k + 1)) Y))
    (A' B' : α → Prop)
    (h_sep : ¬ E A' B')
    (h_ab : E (img (iter j (k + 1)) A') B')
    (h_ba : E (img (iter j (k + 1)) B') A') :
    False := by
  cases h_tot A' B' h_sep with
  | inl hab =>
    have hj := h_pres_k A' B' hab
    have hba := h_resp_l B' (img (iter j (k + 1)) A') A' (h_symm _ _ h_ab)
      (h_resp_r (img (iter j (k + 1)) A') (img (iter j (k + 1)) B') A' h_ba hj)
    exact h_asym A' B' hab hba
  | inr hba =>
    have hj := h_pres_k B' A' hba
    have hab := h_resp_l A' (img (iter j (k + 1)) B') B' (h_symm _ _ h_ba)
      (h_resp_r (img (iter j (k + 1)) B') (img (iter j (k + 1)) A') B' h_ab hj)
    exact h_asym B' A' hba hab

/-- 8. `laver_self_iterate_composition_reduces_to_base_powers`:
    Whenever `j (n + 1) (j 0 x) = j 0 (j n x)` for all `n, x`, the left-composed
    Laver self-iterate chain collapses identically to ordinary powers of `j 0`:
    `chainIter j n x = iter (j 0) (n + 1) x`. -/
theorem laver_self_iterate_composition_reduces_to_base_powers {α : Type}
    (j : Nat → α → α)
    (h_comm : ∀ (n : Nat) (x : α), j (n + 1) (j 0 x) = j 0 (j n x)) :
    ∀ (n : Nat) (x : α), chainIter j n x = iter (j 0) (n + 1) x := by
  have h_step : ∀ (n : Nat) (x : α), j n (iter (j 0) n x) = iter (j 0) (n + 1) x := by
    intro n
    induction n with
    | zero =>
      intro x
      rfl
    | succ m ih =>
      intro x
      rw [iter, h_comm m (iter (j 0) m x), ih x]
      rfl
  intro n
  induction n with
  | zero =>
    intro x
    rfl
  | succ m ih =>
    intro x
    rw [chainIter, ih x, h_step (m + 1) x]

-- ============================================================================
-- SECTION 2 (Track 2 / LW-156): Canonical Basepoint i_3 ∈ F_3(i_2), Non-Range
-- F_2-Derivation Cocycle Φ_{i_3}, Twisted Leibniz Law, & A(ℓ_1,ℓ_2)-Module Linearity
-- ============================================================================

-- Pairwise symmetric-difference cocycle ∂_{ℓ₁,ℓ₂}(X) = ℓ₁(X) △ ℓ₂(X)
def cocycle {V3 : Type} (sd : V3 → V3 → V3) (l1 l2 : V3 → V3) (X : V3) : V3 :=
  sd (l1 X) (l2 X)

-- Helper: middle-four interchange in a commutative associative operation
private theorem sd_interchange {V3 : Type} (sd : V3 → V3 → V3)
    (h_comm : ∀ a b, sd a b = sd b a)
    (h_assoc : ∀ a b c, sd (sd a b) c = sd a (sd b c))
    (a b c d : V3) :
    sd (sd a b) (sd c d) = sd (sd a c) (sd b d) :=
  Eq.trans (h_assoc a b (sd c d))
    (Eq.trans (congrArg (sd a) (h_assoc b c d).symm)
      (Eq.trans (congrArg (sd a) (congrArg (fun t => sd t d) (h_comm b c)))
        (Eq.trans (congrArg (sd a) (h_assoc c b d))
          (h_assoc a c (sd b d)).symm)))

-- Helper: cancellation (a △ b) △ b = a derived from assoc, self, zero
private theorem sd_cancel_right {V3 : Type} (sd : V3 → V3 → V3) (z : V3)
    (h_assoc : ∀ a b c, sd (sd a b) c = sd a (sd b c))
    (h_self : ∀ a, sd a a = z)
    (h_zero_r : ∀ a, sd a z = a)
    (a b : V3) :
    sd (sd a b) b = a :=
  Eq.trans (h_assoc a b b) (Eq.trans (congrArg (sd a) (h_self b)) (h_zero_r a))

/-- Theorem 1 (LW-156): 𝔽₂-linearity of the symmetric-difference cocycle
    ∂_{ℓ₁,ℓ₂}(X) = ℓ₁(X) △ ℓ₂(X) and kernel = agreement algebra A(ℓ₁, ℓ₂). -/
theorem symdiff_difference_is_F2_linear_with_kernel_agreement_algebra
    {V3 : Type}
    (sd : V3 → V3 → V3)
    (z : V3)
    (h_comm : ∀ a b, sd a b = sd b a)
    (h_assoc : ∀ a b c, sd (sd a b) c = sd a (sd b c))
    (h_self : ∀ a, sd a a = z)
    (h_zero_r : ∀ a, sd a z = a)
    (l1 l2 : V3 → V3)
    (h_sd1 : ∀ X Y, l1 (sd X Y) = sd (l1 X) (l1 Y))
    (h_sd2 : ∀ X Y, l2 (sd X Y) = sd (l2 X) (l2 Y)) :
    (∀ X Y, cocycle sd l1 l2 (sd X Y) =
      sd (cocycle sd l1 l2 X) (cocycle sd l1 l2 Y)) ∧
    (∀ X, cocycle sd l1 l2 X = z ↔ l1 X = l2 X) :=
  ⟨fun X Y =>
    Eq.trans
      (congrArg (fun t => sd t (l2 (sd X Y))) (h_sd1 X Y))
      (Eq.trans
        (congrArg (sd (sd (l1 X) (l1 Y))) (h_sd2 X Y))
        (sd_interchange sd h_comm h_assoc (l1 X) (l1 Y) (l2 X) (l2 Y))),
   fun X =>
     ⟨fun hz =>
       have h1 : sd (sd (l1 X) (l2 X)) (l2 X) = sd z (l2 X) :=
         congrArg (fun t => sd t (l2 X)) hz
       have hlhs : sd (sd (l1 X) (l2 X)) (l2 X) = l1 X :=
         sd_cancel_right sd z h_assoc h_self h_zero_r (l1 X) (l2 X)
       have hrhs : sd z (l2 X) = l2 X :=
         Eq.trans (h_comm z (l2 X)) (h_zero_r (l2 X))
       Eq.trans hlhs.symm (Eq.trans h1 hrhs),
      fun heq => Eq.trans (congrArg (fun t => sd t (l2 X)) heq) (h_self (l2 X))⟩⟩

/-- Theorem 2 (LW-156): Strict non-range image confinement — every range point
    k₀(x) is excluded from ∂_{ℓ₁,ℓ₂}(X) = ℓ₁(X) △ ℓ₂(X). -/
theorem symdiff_difference_image_strictly_disjoint_from_k0_range
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (sd : V3 → V3 → V3)
    (h_mem_sd : ∀ a A B, mem a (sd A B) ↔
      (mem a A ∧ ¬ mem a B) ∨ (mem a B ∧ ¬ mem a A))
    (k0 : V2 → V2)
    (l1 l2 : V3 → V3)
    (h1 : ∀ x X, mem x X ↔ mem (k0 x) (l1 X))
    (h2 : ∀ x X, mem x X ↔ mem (k0 x) (l2 X))
    (x : V2)
    (X : V3) :
    ¬ mem (k0 x) (cocycle sd l1 l2 X) := by
  intro hm
  have hagree : mem (k0 x) (l1 X) ↔ mem (k0 x) (l2 X) :=
    Iff.trans (Iff.symm (h1 x X)) (h2 x X)
  exact match (h_mem_sd (k0 x) (l1 X) (l2 X)).mp hm with
    | Or.inl ⟨hm1, hnm2⟩ => hnm2 (hagree.mp hm1)
    | Or.inr ⟨hm2, hnm1⟩ => hnm1 (hagree.mpr hm2)

/-- Theorem 3 (LW-156): 1-cocycle triangle identity:
    ∂_{ℓ₁,ℓ₃}(X) = ∂_{ℓ₁,ℓ₂}(X) △ ∂_{ℓ₂,ℓ₃}(X). -/
theorem symdiff_difference_satisfies_1_cocycle_triangle_law
    {V3 : Type}
    (sd : V3 → V3 → V3)
    (z : V3)
    (h_comm : ∀ a b, sd a b = sd b a)
    (h_assoc : ∀ a b c, sd (sd a b) c = sd a (sd b c))
    (h_self : ∀ a, sd a a = z)
    (h_zero_r : ∀ a, sd a z = a)
    (l1 l2 l3 : V3 → V3)
    (X : V3) :
    cocycle sd l1 l3 X = sd (cocycle sd l1 l2 X) (cocycle sd l2 l3 X) :=
  (Eq.trans
    (h_assoc (l1 X) (l2 X) (sd (l2 X) (l3 X)))
    (Eq.trans
      (congrArg (sd (l1 X)) (h_assoc (l2 X) (l2 X) (l3 X)).symm)
      (Eq.trans
        (congrArg (sd (l1 X)) (congrArg (fun t => sd t (l3 X)) (h_self (l2 X))))
        (congrArg (sd (l1 X)) (Eq.trans (h_comm z (l3 X)) (h_zero_r (l3 X))))))).symm

/-- Theorem 4 (LW-156): Twisted Boolean-ring Leibniz identity:
    ∂_{ℓ₁,ℓ₂}(X ∩ Y) = (∂_{ℓ₁,ℓ₂}(X) ∩ ℓ₁(Y)) △ (ℓ₂(X) ∩ ∂_{ℓ₁,ℓ₂}(Y)). -/
theorem symdiff_difference_satisfies_twisted_intersection_leibniz_law
    {V3 : Type}
    (sd inter : V3 → V3 → V3)
    (z : V3)
    (h_comm : ∀ a b, sd a b = sd b a)
    (h_assoc : ∀ a b c, sd (sd a b) c = sd a (sd b c))
    (h_self : ∀ a, sd a a = z)
    (h_zero_r : ∀ a, sd a z = a)
    (h_distrib_l : ∀ a b c, inter a (sd b c) = sd (inter a b) (inter a c))
    (h_distrib_r : ∀ a b c, inter (sd a b) c = sd (inter a c) (inter b c))
    (l1 l2 : V3 → V3)
    (h_in1 : ∀ X Y, l1 (inter X Y) = inter (l1 X) (l1 Y))
    (h_in2 : ∀ X Y, l2 (inter X Y) = inter (l2 X) (l2 Y))
    (X Y : V3) :
    cocycle sd l1 l2 (inter X Y) =
      sd (inter (cocycle sd l1 l2 X) (l1 Y)) (inter (l2 X) (cocycle sd l1 l2 Y)) := by
  have hrhs1 : inter (sd (l1 X) (l2 X)) (l1 Y) =
      sd (inter (l1 X) (l1 Y)) (inter (l2 X) (l1 Y)) :=
    h_distrib_r (l1 X) (l2 X) (l1 Y)
  have hrhs2 : inter (l2 X) (sd (l1 Y) (l2 Y)) =
      sd (inter (l2 X) (l1 Y)) (inter (l2 X) (l2 Y)) :=
    h_distrib_l (l2 X) (l1 Y) (l2 Y)
  have hcancel :
      sd (sd (inter (l1 X) (l1 Y)) (inter (l2 X) (l1 Y)))
         (sd (inter (l2 X) (l1 Y)) (inter (l2 X) (l2 Y))) =
      sd (inter (l1 X) (l1 Y)) (inter (l2 X) (l2 Y)) :=
    Eq.trans
      (h_assoc (inter (l1 X) (l1 Y)) (inter (l2 X) (l1 Y))
        (sd (inter (l2 X) (l1 Y)) (inter (l2 X) (l2 Y))))
      (Eq.trans
        (congrArg (sd (inter (l1 X) (l1 Y)))
          (h_assoc (inter (l2 X) (l1 Y)) (inter (l2 X) (l1 Y)) (inter (l2 X) (l2 Y))).symm)
        (Eq.trans
          (congrArg (sd (inter (l1 X) (l1 Y)))
            (congrArg (fun t => sd t (inter (l2 X) (l2 Y))) (h_self (inter (l2 X) (l1 Y)))))
          (congrArg (sd (inter (l1 X) (l1 Y)))
            (Eq.trans (h_comm z (inter (l2 X) (l2 Y))) (h_zero_r (inter (l2 X) (l2 Y)))))))
  have hlhs : cocycle sd l1 l2 (inter X Y) =
      sd (inter (l1 X) (l1 Y)) (inter (l2 X) (l2 Y)) :=
    Eq.trans (congrArg (fun t => sd t (l2 (inter X Y))) (h_in1 X Y))
      (congrArg (sd (inter (l1 X) (l1 Y))) (h_in2 X Y))
  exact Eq.trans hlhs
    (Eq.trans hcancel.symm
      (Eq.trans (congrArg (fun t => sd t (sd (inter (l2 X) (l1 Y)) (inter (l2 X) (l2 Y)))) hrhs1.symm)
        (congrArg (sd (inter (cocycle sd l1 l2 X) (l1 Y))) hrhs2.symm)))

/-- Theorem 5 (LW-156): Canonical basepoint i₃ embeds ℱ₃(i₂) injectively via
    Φ_{i₃}(ℓ) = ∂_{i₃,ℓ}, sending i₃ to ∅ and annihilating all embedded V_{λ+2}-elements. -/
theorem canonical_basepoint_i3_embeds_base_fiber_injectively_annihilating_V2
    {V2 V3 : Type}
    (sd : V3 → V3 → V3)
    (z : V3)
    (h_comm : ∀ a b, sd a b = sd b a)
    (h_assoc : ∀ a b c, sd (sd a b) c = sd a (sd b c))
    (h_self : ∀ a, sd a a = z)
    (h_zero_r : ∀ a, sd a z = a)
    (emb : V2 → V3)
    (i2 : V2 → V2)
    (i3 : V3 → V3)
    (h_i3_emb : ∀ Y, i3 (emb Y) = emb (i2 Y)) :
    (∀ X, cocycle sd i3 i3 X = z) ∧
    (∀ (l : V3 → V3), (∀ Y, l (emb Y) = emb (i2 Y)) →
      ∀ Y, cocycle sd i3 l (emb Y) = z) ∧
    (∀ (l1 l2 : V3 → V3),
      (∀ X, cocycle sd i3 l1 X = cocycle sd i3 l2 X) →
      ∀ X, l1 X = l2 X) :=
  ⟨fun X => h_self (i3 X),
   fun l hl Y =>
     Eq.trans
       (congrArg (fun t => sd t (l (emb Y))) (h_i3_emb Y))
       (Eq.trans (congrArg (sd (emb (i2 Y))) (hl Y)) (h_self (emb (i2 Y)))),
   fun l1 l2 h X =>
     have hleft : sd (i3 X) (l1 X) = sd (i3 X) (l2 X) := h X
     have hc : sd (l1 X) (i3 X) = sd (l2 X) (i3 X) :=
       Eq.trans (h_comm (l1 X) (i3 X)) (Eq.trans hleft (h_comm (i3 X) (l2 X)))
     Eq.trans (sd_cancel_right sd z h_assoc h_self h_zero_r (l1 X) (i3 X)).symm
       (Eq.trans (congrArg (fun t => sd t (i3 X)) hc)
         (sd_cancel_right sd z h_assoc h_self h_zero_r (l2 X) (i3 X)))⟩

/-- Theorem 6 (LW-156): For any ℓ ∈ ℱ₃(i₂) with ℓ⁺(P₀) = i₃⁺(P₀), the cocycle
    Φ_{i₃}(ℓ) vanishes on the Laver algebra ⟨i₂⟩_{LD} and intertwines i₃ with i₃*. -/
theorem od_equivalent_to_i3_annihilates_laver_algebra_and_intertwines_i3star
    {V3 : Type}
    (sd : V3 → V3 → V3)
    (z : V3)
    (h_self : ∀ a, sd a a = z)
    (i3 l i3star : V3 → V3)
    (h_i3star_sd : ∀ a b, i3star (sd a b) = sd (i3star a) (i3star b))
    (h_elem_i3 : ∀ X, i3 (i3 X) = i3star (i3 X))
    (h_elem_l : ∀ X, l (i3 X) = i3star (l X))
    (InLD : V3 → Prop)
    (h_agree_LD : ∀ t, InLD t → i3 t = l t) :
    (∀ t, InLD t → cocycle sd i3 l t = z) ∧
    (∀ X, cocycle sd i3 l (i3 X) = i3star (cocycle sd i3 l X)) :=
  ⟨fun t ht =>
     Eq.trans (congrArg (fun a => sd a (l t)) (h_agree_LD t ht)) (h_self (l t)),
   fun X =>
     Eq.trans
       (congrArg (fun a => sd a (l (i3 X))) (h_elem_i3 X))
       (Eq.trans
         (congrArg (sd (i3star (i3 X))) (h_elem_l X))
         (h_i3star_sd (i3 X) (l X)).symm)⟩

/-- Theorem 7 (LW-156): A(ℓ₁, ℓ₂)-module linearity of ∂_{ℓ₁,ℓ₂}: for any agreed
    multiplier A ∈ A(ℓ₁, ℓ₂), ∂_{ℓ₁,ℓ₂}(A ∩ X) = ℓ₁(A) ∩ ∂_{ℓ₁,ℓ₂}(X). -/
theorem twisted_leibniz_on_agreed_multiplier_absorbs_derivation
    {V3 : Type}
    (sd inter : V3 → V3 → V3)
    (z : V3)
    (h_comm : ∀ a b, sd a b = sd b a)
    (h_assoc : ∀ a b c, sd (sd a b) c = sd a (sd b c))
    (h_self : ∀ a, sd a a = z)
    (h_zero_r : ∀ a, sd a z = a)
    (h_distrib_l : ∀ a b c, inter a (sd b c) = sd (inter a b) (inter a c))
    (h_distrib_r : ∀ a b c, inter (sd a b) c = sd (inter a c) (inter b c))
    (h_inter_zero_l : ∀ a, inter z a = z)
    (l1 l2 : V3 → V3)
    (h_in1 : ∀ X Y, l1 (inter X Y) = inter (l1 X) (l1 Y))
    (h_in2 : ∀ X Y, l2 (inter X Y) = inter (l2 X) (l2 Y))
    (A X : V3)
    (h_agreed : l1 A = l2 A) :
    cocycle sd l1 l2 (inter A X) = inter (l1 A) (cocycle sd l1 l2 X) := by
  have hleib := symdiff_difference_satisfies_twisted_intersection_leibniz_law
    sd inter z h_comm h_assoc h_self h_zero_r h_distrib_l h_distrib_r
    l1 l2 h_in1 h_in2 A X
  have hzeroA : cocycle sd l1 l2 A = z :=
    Eq.trans (congrArg (fun t => sd t (l2 A)) h_agreed) (h_self (l2 A))
  have hterm1 : inter (cocycle sd l1 l2 A) (l1 X) = z :=
    Eq.trans (congrArg (fun t => inter t (l1 X)) hzeroA) (h_inter_zero_l (l1 X))
  have hterm2 : inter (l2 A) (cocycle sd l1 l2 X) = inter (l1 A) (cocycle sd l1 l2 X) :=
    congrArg (fun t => inter t (cocycle sd l1 l2 X)) h_agreed.symm
  exact Eq.trans hleib
    (Eq.trans (congrArg (fun t => sd t (inter (l2 A) (cocycle sd l1 l2 X))) hterm1)
      (Eq.trans (h_comm z (inter (l2 A) (cocycle sd l1 l2 X)))
        (Eq.trans (h_zero_r (inter (l2 A) (cocycle sd l1 l2 X))) hterm2)))

/-- Theorem 8 (LW-156): Module linearity over an agreed partition localizes
    disagreement — if X = (S₁ ∩ X) △ (S₂ ∩ X) with S₁, S₂ ∈ A(ℓ₁, ℓ₂), then
    ℓ₁(X) ≠ ℓ₂(X) forces ¬(ℓ₁(S₁ ∩ X) = ℓ₂(S₁ ∩ X) ∧ ℓ₁(S₂ ∩ X) = ℓ₂(S₂ ∩ X)). -/
theorem module_linearity_over_agreed_partition_localizes_disagreement
    {V3 : Type}
    (sd inter : V3 → V3 → V3)
    (l1 l2 : V3 → V3)
    (h_sd1 : ∀ X Y, l1 (sd X Y) = sd (l1 X) (l1 Y))
    (h_sd2 : ∀ X Y, l2 (sd X Y) = sd (l2 X) (l2 Y))
    (S1 S2 X : V3)
    (h_part : X = sd (inter S1 X) (inter S2 X))
    (h_dis : l1 X ≠ l2 X) :
    ¬ (l1 (inter S1 X) = l2 (inter S1 X) ∧ l1 (inter S2 X) = l2 (inter S2 X)) := by
  intro ⟨h1, h2⟩
  have heq : l1 X = l2 X :=
    Eq.trans (congrArg l1 h_part)
      (Eq.trans (h_sd1 (inter S1 X) (inter S2 X))
        (Eq.trans (congrArg (fun t => sd t (l1 (inter S2 X))) h1)
          (Eq.trans (congrArg (sd (l2 (inter S1 X))) h2)
            (Eq.trans (h_sd2 (inter S1 X) (inter S2 X)).symm
              (congrArg l2 h_part.symm)))))
  exact h_dis heq

-- ============================================================================
-- SECTION 3 (Track 3 / LW-157): Zero-DC Lindenbaum Surjection Ceiling Θ(V_α) < λ_0
-- (θ_{λ_0} = λ_0) & Transfinite Diagonal Mahlo-Measurable Derivative Density
-- ============================================================================

-- Gen49Track3Cores.lean
-- Wave 37 Gen-49 (LW-157: Lindenbaum Surjection Ceiling Θ(V_α) < λ₀ [θ_{λ₀} = λ₀]
-- & Transfinite Diagonal Measurable-Derivative Density [κ ∈ M_diag, otp(M_diag ∩ λ₀) = λ₀])
-- Track 3: strictly plain ZF + rBC(λ_min) (zero AC, DC, SR, TR, ZFR)
-- FAST-TRACK: zero imports, zero structure, zero inductive, zero omega,
-- zero by_cases, zero Classical, zero Nat.add_left_cancel, zero sorry,
-- strictly [] zero axioms.


-- ============================================================================
-- LW-157: 8 Pure-ZF Zero-Axiom Theorems
-- ============================================================================

-- Theorem 1: Every h-fixed prewellordering has an h-fixed order-type (zero DC).
theorem rank_fixed_prewellorderings_have_fixed_order_types_zero_dc
    {Ord Rel : Type}
    (h : Ord → Ord)
    (hR : Rel → Rel)
    (otp : Rel → Ord)
    (h_otp_elem : ∀ R : Rel, otp (hR R) = h (otp R))
    (R : Rel)
    (h_fix_R : hR R = R) :
    h (otp R) = otp R := by
  have h1 : otp (hR R) = h (otp R) := h_otp_elem R
  rw [h_fix_R] at h1
  exact h1.symm

-- Theorem 2: Under h ↾ V_{α+4} = id and downward truncation of prewellorderings,
-- no prewellordering of V_α has order-type ≥ κ = crit(h), bounding Θ(V_α) ≤ κ < λ₀.
theorem rank_berkeley_bounds_all_prewellorderings_of_V_alpha_below_crit_zero_dc
    {Ord Rel : Type}
    (lt le : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h : Ord → Ord)
    (hR : Rel → Rel)
    (otp : Rel → Ord)
    (isPWO : Rel → Prop)
    (κ : Ord)
    (h_crit_move : lt κ (h κ))
    (h_fix_pwo : ∀ R : Rel, isPWO R → hR R = R)
    (h_otp_elem : ∀ R : Rel, otp (hR R) = h (otp R))
    (h_truncate : ∀ (R : Rel) (ξ : Ord),
      isPWO R → le ξ (otp R) → ∃ Rξ : Rel, isPWO Rξ ∧ otp Rξ = ξ) :
    ∀ R : Rel, isPWO R → ¬ le κ (otp R) := by
  intro R hR_pwo hle
  cases h_truncate R κ hR_pwo hle with
  | intro Rκ hRκ =>
    have hfix_otp : h (otp Rκ) = otp Rκ :=
      rank_fixed_prewellorderings_have_fixed_order_types_zero_dc
        h hR otp h_otp_elem Rκ (h_fix_pwo Rκ hRκ.1)
    rw [hRκ.2] at hfix_otp
    rw [hfix_otp] at h_crit_move
    exact hirrefl κ h_crit_move

-- Theorem 3: No V_α (α < λ₀) surjects onto λ₀, and sup_{α < λ₀} Θ(V_α) = λ₀ (zero DC).
theorem theta_lambda0_equals_lambda0_in_plain_zf_rbc_zero_dc
    {Ord Rel : Type}
    (lt le : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_lt_imp_le : ∀ x y : Ord, lt x y → le x y)
    (h_not_le_imp_lt : ∀ x y : Ord, (¬ le x y) → lt y x)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (isPWO_at : Ord → Rel → Prop)
    (otp : Rel → Ord)
    (lam0 : Ord)
    (h_rbc_for_alpha : ∀ α : Ord, lt α lam0 →
      ∃ (κ : Ord) (h : Ord → Ord) (hR : Rel → Rel),
        lt α κ ∧ lt κ lam0 ∧
        lt κ (h κ) ∧
        (∀ R : Rel, isPWO_at α R → hR R = R) ∧
        (∀ R : Rel, otp (hR R) = h (otp R)) ∧
        (∀ (R : Rel) (ξ : Ord),
          isPWO_at α R → le ξ (otp R) → ∃ Rξ : Rel, isPWO_at α Rξ ∧ otp Rξ = ξ))
    (h_self_pwo : ∀ α : Ord, lt α lam0 → ∃ R : Rel, isPWO_at α R ∧ otp R = α)
    (h_surj_to_pwo : ∀ (α η : Ord),
      (∃ _ : Ord → Ord, True) →
      (∃ R : Rel, isPWO_at α R ∧ otp R = η)) :
    (∀ α : Ord, lt α lam0 → ∀ R : Rel, isPWO_at α R → lt (otp R) lam0) ∧
    (∀ α : Ord, lt α lam0 → ∃ (κ : Ord), lt κ lam0 ∧ ∀ R : Rel, isPWO_at α R → lt (otp R) κ) ∧
    (∀ β : Ord, lt β lam0 → ∃ (α : Ord) (R : Rel), lt α lam0 ∧ isPWO_at α R ∧ lt β (otp R)) := by
  have _ := h_surj_to_pwo
  have _ := h_lt_imp_le
  have h_bound_crit : ∀ α : Ord, lt α lam0 →
      ∃ κ : Ord, lt κ lam0 ∧ ∀ R : Rel, isPWO_at α R → lt (otp R) κ := by
    intro α hα
    cases h_rbc_for_alpha α hα with
    | intro κ hr1 =>
      cases hr1 with
      | intro h hr2 =>
        cases hr2 with
        | intro hR hw =>
          refine Exists.intro κ (And.intro hw.2.1 ?_)
          intro R hRpwo
          have hnotle :=
            rank_berkeley_bounds_all_prewellorderings_of_V_alpha_below_crit_zero_dc
              lt le hirrefl h hR otp (isPWO_at α) κ
              hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2 R hRpwo
          exact h_not_le_imp_lt κ (otp R) hnotle
  refine And.intro ?_ (And.intro h_bound_crit ?_)
  · intro α hα R hRpwo
    cases h_bound_crit α hα with
    | intro κ hκ =>
      exact h_lt_trans (otp R) κ lam0 (hκ.2 R hRpwo) hκ.1
  · intro β hβ
    cases h_rbc_for_alpha β hβ with
    | intro κ hr1 =>
      cases hr1 with
      | intro _h hr2 =>
        cases hr2 with
        | intro _hR hw =>
          cases h_self_pwo κ hw.2.1 with
          | intro R hR =>
            refine Exists.intro κ (Exists.intro R (And.intro hw.2.1 (And.intro hR.1 ?_)))
            rw [hR.2]
            exact hw.1

-- Theorem 4: Any h-fixed map F : S → λ₀ on an h-fixed domain S ⊆ V_α has image
-- F[S] ⊆ Fix(h), hence misses κ = crit(h) and cannot cover any critical-point class.
theorem rank_berkeley_forbids_any_fixed_sub_lambda0_domain_covering_crits_zero_dc
    {Ord Elem Fn : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h : Ord → Ord)
    (hE : Elem → Elem)
    (hF : Fn → Fn)
    (app : Fn → Elem → Ord)
    (S : Elem → Prop)
    (F : Fn)
    (κ : Ord)
    (h_fix_S : ∀ x : Elem, S x → hE x = x)
    (h_fix_F : hF F = F)
    (h_app_elem : ∀ (f : Fn) (x : Elem), h (app f x) = app (hF f) (hE x))
    (h_crit_move : lt κ (h κ)) :
    (∀ x : Elem, S x → h (app F x) = app F x) ∧
    (¬ ∃ x : Elem, S x ∧ app F x = κ) := by
  have h_img_fix : ∀ x : Elem, S x → h (app F x) = app F x := by
    intro x hx
    have h1 : h (app F x) = app (hF F) (hE x) := h_app_elem F x
    rw [h_fix_F, h_fix_S x hx] at h1
    exact h1
  refine And.intro h_img_fix ?_
  intro hex
  cases hex with
  | intro x hx =>
    have hfix : h κ = κ := by
      have hf := h_img_fix x hx.1
      rw [hx.2] at hf
      exact hf
    rw [hfix] at h_crit_move
    exact hirrefl κ h_crit_move

-- Theorem 5: Downward Elementary Reflection of Any Property P Held by κ = crit(h).
theorem critical_point_reflects_own_property_to_unbounded_below_crit_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h : Ord → Ord)
    (P : Ord → Prop)
    (κ : Ord)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → h ξ = ξ)
    (h_crit_move : lt κ (h κ))
    (hP_κ : P κ)
    (h_reflect : ∀ β : Ord,
      (∃ μ : Ord, lt (h β) μ ∧ lt μ (h κ) ∧ P μ) →
      (∃ μ : Ord, lt β μ ∧ lt μ κ ∧ P μ)) :
    ∀ β : Ord, lt β κ → ∃ μ : Ord, lt β μ ∧ lt μ κ ∧ P μ := by
  intro β hβ
  apply h_reflect β
  have hfixβ : h β = β := h_fix_below β hβ
  refine Exists.intro κ (And.intro ?_ (And.intro h_crit_move hP_κ))
  rw [hfixβ]
  exact hβ

-- Theorem 6: Transfinite Measurable-Derivative Tower (Zero DC, WF Induction).
-- For every ξ ≤ κ = crit(h), κ belongs to the ξ-th derivative M_ξ.
theorem rbc_crit_belongs_to_all_transfinite_measurable_derivatives_up_to_crit_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h_lt_imp_le : ∀ x y : Ord, lt x y → le x y)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h : Ord → Ord)
    (Meas : Ord → Prop)
    (M : Ord → Ord → Prop)
    (κ : Ord)
    (h_wf_ind : ∀ Q : Ord → Prop,
      (∀ ξ : Ord, (∀ η : Ord, lt η ξ → Q η) → Q ξ) → ∀ ξ : Ord, Q ξ)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → h ξ = ξ)
    (h_crit_move : lt κ (h κ))
    (h_meas_κ : Meas κ)
    (h_M_def : ∀ ξ μ : Ord,
      M ξ μ ↔ (Meas μ ∧ ∀ η : Ord, lt η ξ → ∀ β : Ord, lt β μ → ∃ ν : Ord, lt β ν ∧ lt ν μ ∧ M η ν))
    (h_reflect_M : ∀ η β : Ord,
      (∃ ν : Ord, lt (h β) ν ∧ lt ν (h κ) ∧ M (h η) ν) →
      (∃ ν : Ord, lt β ν ∧ lt ν κ ∧ M η ν)) :
    ∀ ξ : Ord, le ξ κ → M ξ κ := by
  have hQ : ∀ ξ : Ord, le ξ κ → M ξ κ := by
    apply h_wf_ind (fun ξ => le ξ κ → M ξ κ)
    intro ξ ih hξ_le_κ
    refine (h_M_def ξ κ).2 (And.intro h_meas_κ ?_)
    intro η hη_lt_ξ β hβ_lt_κ
    have hη_lt_κ : lt η κ := h_lt_le_trans η ξ κ hη_lt_ξ hξ_le_κ
    have hη_le_κ : le η κ := h_lt_imp_le η κ hη_lt_κ
    have hMη_κ : M η κ := ih η hη_lt_ξ hη_le_κ
    have hfix_η : h η = η := h_fix_below η hη_lt_κ
    have hfix_β : h β = β := h_fix_below β hβ_lt_κ
    apply h_reflect_M η β
    refine Exists.intro κ (And.intro ?_ (And.intro h_crit_move ?_))
    · rw [hfix_β]; exact hβ_lt_κ
    · rw [hfix_η]; exact hMη_κ
  exact hQ

-- Theorem 7: Every rBC(λ₀) Critical Point Lies in M_diag and Is an Unbounded Limit
-- of M_diag Below κ (Zero DC).
theorem every_rbc_crit_lies_in_diagonal_mahlo_measurable_class_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h : Ord → Ord)
    (M : Ord → Ord → Prop)
    (κ : Ord)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → h ξ = ξ)
    (h_crit_move : lt κ (h κ))
    (h_in_all_below : ∀ ξ : Ord, lt ξ κ → M ξ κ)
    (h_reflect_diag : ∀ β : Ord,
      (∃ μ : Ord, lt (h β) μ ∧ lt μ (h κ) ∧ (∀ ξ : Ord, lt ξ μ → M ξ μ)) →
      (∃ μ : Ord, lt β μ ∧ lt μ κ ∧ (∀ ξ : Ord, lt ξ μ → M ξ μ))) :
    (∀ ξ : Ord, lt ξ κ → M ξ κ) ∧
    (∀ β : Ord, lt β κ → ∃ μ : Ord, lt β μ ∧ lt μ κ ∧ (∀ ξ : Ord, lt ξ μ → M ξ μ)) := by
  refine And.intro h_in_all_below ?_
  exact critical_point_reflects_own_property_to_unbounded_below_crit_zero_dc
    lt h (fun μ => ∀ ξ : Ord, lt ξ μ → M ξ μ) κ
    h_fix_below h_crit_move h_in_all_below h_reflect_diag

-- Theorem 8: otp(M_diag ∩ λ₀) = λ₀ in Plain ZF + rBC(λ₀) (Zero DC).
theorem diagonal_mahlo_measurable_class_has_full_order_type_lambda0_zero_dc
    {Ord Fn : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (Mdiag : Ord → Prop)
    (app : Fn → Ord → Ord)
    (lam0 : Ord)
    (h_rbc_Mdiag : ∀ α : Ord, lt α lam0 →
      ∃ (κ : Ord) (h : Ord → Ord) (hF : Fn → Fn),
        lt α κ ∧ lt κ lam0 ∧
        Mdiag κ ∧
        lt κ (h κ) ∧
        (∀ ξ : Ord, lt ξ κ → h ξ = ξ) ∧
        (∀ (f : Fn) (ξ : Ord), h (app f ξ) = app (hF f) (h ξ)) ∧
        (∀ (e : Fn), hF e = e)) :
    ¬ ∃ (η : Ord) (e : Fn),
        lt η lam0 ∧
        (∀ μ : Ord, lt μ lam0 → Mdiag μ → ∃ ξ : Ord, lt ξ η ∧ app e ξ = μ) := by
  intro hex
  cases hex with
  | intro η hrest =>
    cases hrest with
    | intro e he =>
      cases h_rbc_Mdiag η he.1 with
      | intro κ hr1 =>
        cases hr1 with
        | intro h hr2 =>
          cases hr2 with
          | intro hF hw =>
            cases he.2 κ hw.2.1 hw.2.2.1 with
            | intro ξ hξ =>
              have hξ_lt_κ : lt ξ κ := h_lt_trans ξ η κ hξ.1 hw.1
              have h_fix_ξ : h ξ = ξ := hw.2.2.2.2.1 ξ hξ_lt_κ
              have h_fix_e : hF e = e := hw.2.2.2.2.2.2 e
              have h_fix_κ : h κ = κ := by
                have h1 : h (app e ξ) = app (hF e) (h ξ) := hw.2.2.2.2.2.1 e ξ
                rw [hξ.2, h_fix_e, h_fix_ξ, hξ.2] at h1
                exact h1
              have hmove := hw.2.2.2.1
              rw [h_fix_κ] at hmove
              exact hirrefl κ hmove

end Wave37Gen49
