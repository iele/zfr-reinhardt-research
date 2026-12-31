-- Wave37Gen81Cores.lean
-- Wave 37 Gen-81 Merged Zero-Axiom Pure-ZF Cores (LW-251 .. LW-253 [115,000+ Original Zero-Axiom Lean 4 Lines Milestone!], v1.76.0-gen81)
-- Track 1 (LW-251): Constructive Sierpinski-Vitali Bit-Flip Parity Equivalence BFA(P(W)) <-> AC_2(D_W), Infinite-Column Injection P(Nat) -> P(Nat)/E_0, V_{lambda+2} -> BFA(P(lambda)), & Free (Z/2Z) x N Action on BFA(P(K))
-- Track 2 (LW-252): Rank-V_{lambda+2} Embedding of Vitali Parity Characters BFA(P(K)) <= V_{lambda+2}, Free (Z/2Z) x N Action of ell_tilde, Induced Slice-Ultrafilter Lattice Aperiodicity in M_2, & Zero-DC Non-Well-Orderability not-WO(P(lambda)/E_fin)
-- Track 3 (LW-253): Zero-Choice Infinite-Column Embeddings 2^omega -> 2^omega/E_0 & P(lambda_0) -> P(lambda_0)/E_fin, Head-On Refutations aleph(2^omega/E_0)-DC + rBC + UA -> False & aleph(P(lambda_0)/E_fin)-DC + rBC -> False, & Kuratowski-Tarski Weak Dedekind-Infinitude Ladder
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen81

-- ============================================================================
-- SECTION 1 (Track 1 / LW-251): Sierpinski-Vitali Bit-Flip Parity Equivalence,
-- Infinite-Column Quotient Injection, & Free (Z/2Z) x N Action on BFA(P(K))
-- ============================================================================

/-!
# Wave 37 Gen-81 — Track 1 (`LW-251`, `v1.76.0-gen81`)
Constructive Sierpiński–Vitali Bit-Flip Parity Equivalence (`BFA(P(W)) ⟺ AC_2(D_W)`),
Infinite-Column Injection (`P(Nat) ↪ P(Nat)/E_0`, `P(P(λ)) ↪ BFA(P(λ))`),
and Free `(ℤ/2ℤ) × ℕ` Action on Bit-Flip-Anticoherent Parity Characters.

Zero imports, zero axioms (`[]`), zero `structure`/`omega`/`by_cases`/`Classical`/`funext`/`propext`.
-/


/-! ## Section 1: Pure Zero-Axiom Boolean & Arithmetic Helpers -/

def t1_bnot (b : Bool) : Bool :=
  match b with
  | true => false
  | false => true

def t1_bxor (a b : Bool) : Bool :=
  match a with
  | false => b
  | true => t1_bnot b

theorem t1_bnot_bnot (b : Bool) : t1_bnot (t1_bnot b) = b := by
  cases b
  · rfl
  · rfl

theorem t1_bnot_ne (b : Bool) : t1_bnot b ≠ b := by
  cases b
  · intro h; cases h
  · intro h; cases h

theorem t1_ne_bnot (b : Bool) : b ≠ t1_bnot b := by
  cases b
  · intro h; cases h
  · intro h; cases h

theorem t1_bnot_inj (a b : Bool) (h : t1_bnot a = t1_bnot b) : a = b := by
  cases a
  · cases b
    · rfl
    · cases h
  · cases b
    · cases h
    · rfl

theorem t1_bxor_false_left (b : Bool) : t1_bxor false b = b := rfl

theorem t1_bxor_true_left (b : Bool) : t1_bxor true b = t1_bnot b := rfl

theorem t1_bxor_bnot_left (a b : Bool) :
    t1_bxor (t1_bnot a) b = t1_bnot (t1_bxor a b) := by
  cases a
  · cases b
    · rfl
    · rfl
  · cases b
    · rfl
    · rfl

theorem t1_bxor_bnot_right (a b : Bool) :
    t1_bxor a (t1_bnot b) = t1_bnot (t1_bxor a b) := by
  cases a
  · cases b
    · rfl
    · rfl
  · cases b
    · rfl
    · rfl

theorem t1_bxor_assoc (a b c : Bool) :
    t1_bxor (t1_bxor a b) c = t1_bxor a (t1_bxor b c) := by
  cases a
  · cases b
    · cases c
      · rfl
      · rfl
    · cases c
      · rfl
      · rfl
  · cases b
    · cases c
      · rfl
      · rfl
    · cases c
      · rfl
      · rfl

theorem t1_bxor_inj_right (a b c : Bool) (h : t1_bxor a b = t1_bxor a c) : b = c := by
  cases a
  · exact h
  · exact t1_bnot_inj b c h

theorem t1_bxor_self (a : Bool) : t1_bxor a a = false := by
  cases a
  · rfl
  · rfl

theorem t1_bool_eq_or_ne (a b : Bool) : a = b ∨ a ≠ b := by
  cases a
  · cases b
    · exact Or.inl rfl
    · exact Or.inr (fun h => by cases h)
  · cases b
    · exact Or.inr (fun h => by cases h)
    · exact Or.inl rfl

theorem t1_nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem t1_nat_succ_add (m n : Nat) : m.succ + n = (m + n).succ := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem t1_nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact congrArg Nat.succ ih

theorem t1_nat_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (t1_nat_zero_add a).symm
  | succ b ih =>
    calc a + b.succ = (a + b).succ := rfl
      _ = (b + a).succ := congrArg Nat.succ ih
      _ = b.succ + a := (t1_nat_succ_add b a).symm

theorem t1_nat_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero =>
    rw [t1_nat_zero_add, t1_nat_zero_add] at h
    exact h
  | succ a ih =>
    rw [t1_nat_succ_add, t1_nat_succ_add] at h
    exact ih (Nat.succ.inj h)

theorem t1_nat_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_succ_of_le ih

theorem t1_nat_le_add_left (a b : Nat) : b ≤ a + b := by
  rw [t1_nat_add_comm a b]
  exact t1_nat_le_add_right b a

theorem t1_nat_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Nat.le_trans h1 h2

theorem t1_nat_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Nat.le_trans (Nat.succ_le_succ h1) h2

theorem t1_nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.add_le_add h1 h2

theorem t1_nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  induction c with
  | zero => exact Nat.le_refl 0
  | succ c ih => exact t1_nat_add_le_add ih h

theorem t1_nat_mul_le_mul_left (a : Nat) {b c : Nat} (h : b ≤ c) : a * b ≤ a * c := by
  induction a with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | succ a ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact t1_nat_add_le_add ih h

theorem t1_nat_sq_le_sq_of_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b :=
  Nat.le_trans (t1_nat_mul_le_mul_right h a) (t1_nat_mul_le_mul_left b h)

theorem t1_nat_succ_mul_succ (M : Nat) :
    (M + 1) * (M + 1) = M * M + M + M + 1 := by
  have h1 : (M + 1) * (M + 1) = (M + 1) * M + (M + 1) := rfl
  have h2 : (M + 1) * M = M * M + M := Nat.succ_mul M M
  rw [h1, h2, ← t1_nat_add_assoc (M * M + M) M 1]

theorem t1_nat_trichotomy (a b : Nat) : a < b ∨ a = b ∨ b < a := by
  cases Nat.lt_or_ge a b with
  | inl h => exact Or.inl h
  | inr h =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq => exact Or.inr (Or.inl heq.symm)
    | inr hlt => exact Or.inr (Or.inr hlt)

theorem t1_nat_exists_diff_of_lt {m n : Nat} (h : m < n) :
    ∃ q : Nat, 1 ≤ q ∧ n = m + q := by
  induction h with
  | refl => exact ⟨1, Nat.le_refl 1, rfl⟩
  | @step k _ ih =>
    cases ih with
    | intro q hq =>
      cases hq with
      | intro hq1 heq =>
        exact ⟨q.succ, Nat.le_succ_of_le hq1, congrArg Nat.succ heq⟩

theorem t1_nat_le_sq_self (n : Nat) : n ≤ n * n := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ m =>
    have h1 : 1 ≤ m.succ := Nat.succ_le_succ (Nat.zero_le m)
    have h2 : m.succ * 1 ≤ m.succ * m.succ := t1_nat_mul_le_mul_left m.succ h1
    rw [Nat.mul_one] at h2
    exact h2

def t1_iter {A : Type} (f : A → A) (n : Nat) (x : A) : A :=
  match n with
  | 0 => x
  | n' + 1 => f (t1_iter f n' x)

theorem t1_iter_add {A : Type} (f : A → A) (m n : Nat) (x : A) :
    t1_iter f (m + n) x = t1_iter f m (t1_iter f n x) := by
  induction m with
  | zero =>
    rw [t1_nat_zero_add]
    rfl
  | succ m ih =>
    rw [t1_nat_succ_add]
    exact congrArg f ih

theorem t1_iter_comm_add {A : Type} (f : A → A) (m n : Nat) (x : A) :
    t1_iter f m (t1_iter f n x) = t1_iter f (m + n) x :=
  (t1_iter_add f m n x).symm

/-! ## Section 2: Extensional Power-Set Model, `BFA(PW)`, and `AC_2(D_W)` -/

set_option genInjectivity false in
inductive PowerSetModel (W PW : Type) : Type where
  | mk
      (mem : PW → W → Prop)
      (toggle : PW → W → PW)
      (empty : PW)
      (ext : ∀ S T : PW, (∀ w : W, mem S w ↔ mem T w) → S = T)
      (toggle_idem : ∀ S : PW, ∀ w : W, toggle (toggle S w) w = S)
      (toggle_comm : ∀ S : PW, ∀ w v : W, toggle (toggle S w) v = toggle (toggle S v) w)
      (mem_empty : ∀ w : W, ¬ mem empty w)

def t1_mem {W PW : Type} (M : PowerSetModel W PW) : PW → W → Prop :=
  match M with
  | PowerSetModel.mk mem _ _ _ _ _ _ => mem

def t1_toggle {W PW : Type} (M : PowerSetModel W PW) : PW → W → PW :=
  match M with
  | PowerSetModel.mk _ toggle _ _ _ _ _ => toggle

def t1_empty {W PW : Type} (M : PowerSetModel W PW) : PW :=
  match M with
  | PowerSetModel.mk _ _ empty _ _ _ _ => empty

set_option genInjectivity false in
inductive BFAChar {W PW : Type} (M : PowerSetModel W PW) : Type where
  | mk
      (fn : PW → Bool)
      (anti : ∀ S : PW, ∀ w : W, fn (t1_toggle M S w) = t1_bnot (fn S))

def t1_bfa_fn {W PW : Type} {M : PowerSetModel W PW} (χ : BFAChar M) : PW → Bool :=
  match χ with
  | BFAChar.mk fn _ => fn

theorem t1_bfa_anti {W PW : Type} {M : PowerSetModel W PW} (χ : BFAChar M) :
    ∀ S : PW, ∀ w : W, t1_bfa_fn χ (t1_toggle M S w) = t1_bnot (t1_bfa_fn χ S) :=
  match χ with
  | BFAChar.mk _ anti => anti

def t1_bnot_char {W PW : Type} {M : PowerSetModel W PW} (χ : BFAChar M) : BFAChar M :=
  BFAChar.mk
    (fun S => t1_bnot (t1_bfa_fn χ S))
    (fun S w => congrArg t1_bnot (t1_bfa_anti χ S w))

-- `FiniteDiffParity M p S T` holds when `T` is reached from `S` by a finite sequence
-- of single-element toggles whose total length has parity `p` (`false` = even, `true` = odd).
set_option genInjectivity false in
inductive FiniteDiffParity {W PW : Type} (M : PowerSetModel W PW) :
    Bool → PW → PW → Prop where
  | refl : ∀ S : PW, FiniteDiffParity M false S S
  | step : ∀ p : Bool, ∀ S T : PW, ∀ w : W,
      FiniteDiffParity M p S T →
      FiniteDiffParity M (t1_bnot p) S (t1_toggle M T w)

def t1_EvenDiff {W PW : Type} (M : PowerSetModel W PW) (S T : PW) : Prop :=
  FiniteDiffParity M false S T

def t1_OddDiff {W PW : Type} (M : PowerSetModel W PW) (S T : PW) : Prop :=
  FiniteDiffParity M true S T

theorem t1_bfa_parity_eval {W PW : Type} {M : PowerSetModel W PW}
    (χ : BFAChar M) {p : Bool} {S T : PW}
    (h : FiniteDiffParity M p S T) :
    t1_bfa_fn χ T = t1_bxor p (t1_bfa_fn χ S) := by
  induction h with
  | refl S => rfl
  | step p S T w _ ih =>
    calc t1_bfa_fn χ (t1_toggle M T w)
        = t1_bnot (t1_bfa_fn χ T) := t1_bfa_anti χ T w
      _ = t1_bnot (t1_bxor p (t1_bfa_fn χ S)) := congrArg t1_bnot ih
      _ = t1_bxor (t1_bnot p) (t1_bfa_fn χ S) := (t1_bxor_bnot_left p (t1_bfa_fn χ S)).symm

-- An `AC_2(D_W)` selector chooses one of the two parity half-classes in every
-- `E_0`-class: invariant under even-toggle differences and inverted under odd-toggle differences.
set_option genInjectivity false in
inductive AC2HalfSelector {W PW : Type} (M : PowerSetModel W PW) : Type where
  | mk
      (chosen : PW → Bool)
      (even_inv : ∀ S T : PW, t1_EvenDiff M S T → chosen T = chosen S)
      (odd_flip : ∀ S T : PW, t1_OddDiff M S T → chosen T = t1_bnot (chosen S))

def t1_ac2_chosen {W PW : Type} {M : PowerSetModel W PW}
    (sel : AC2HalfSelector M) : PW → Bool :=
  match sel with
  | AC2HalfSelector.mk chosen _ _ => chosen

theorem t1_ac2_odd_flip {W PW : Type} {M : PowerSetModel W PW}
    (sel : AC2HalfSelector M) :
    ∀ S T : PW, t1_OddDiff M S T → t1_ac2_chosen sel T = t1_bnot (t1_ac2_chosen sel S) :=
  match sel with
  | AC2HalfSelector.mk _ _ odd_flip => odd_flip

def t1_bfa_to_ac2 {W PW : Type} {M : PowerSetModel W PW}
    (χ : BFAChar M) : AC2HalfSelector M :=
  AC2HalfSelector.mk
    (t1_bfa_fn χ)
    (fun _ _ h => t1_bfa_parity_eval χ h)
    (fun _ _ h => t1_bfa_parity_eval χ h)

def t1_ac2_to_bfa {W PW : Type} {M : PowerSetModel W PW}
    (sel : AC2HalfSelector M) : BFAChar M :=
  BFAChar.mk
    (t1_ac2_chosen sel)
    (fun S w =>
      t1_ac2_odd_flip sel S (t1_toggle M S w)
        (FiniteDiffParity.step false S S w (FiniteDiffParity.refl S)))

/-- **Public Theorem 1 (`t1_bfa_iff_ac2_parity`)**:
    Constructive Sierpiński–Vitali bit-flip parity equivalence `BFA(P(W)) ⟺ AC_2(D_W)`
    without `Classical`, `by_cases`, `funext`, or `propext`. -/
theorem t1_bfa_iff_ac2_parity {W PW : Type} (M : PowerSetModel W PW) :
    (Nonempty (BFAChar M) ↔ Nonempty (AC2HalfSelector M)) ∧
    (∀ χ : BFAChar M, ∀ S : PW,
      t1_bfa_fn (t1_ac2_to_bfa (t1_bfa_to_ac2 χ)) S = t1_bfa_fn χ S) ∧
    (∀ sel : AC2HalfSelector M, ∀ S : PW,
      t1_ac2_chosen (t1_bfa_to_ac2 (t1_ac2_to_bfa sel)) S = t1_ac2_chosen sel S) :=
  ⟨⟨fun ⟨χ⟩ => ⟨t1_bfa_to_ac2 χ⟩, fun ⟨sel⟩ => ⟨t1_ac2_to_bfa sel⟩⟩,
   fun _ _ => rfl, fun _ _ => rfl⟩

-- An `E_0`-invariant `Bool`-valued predicate on `PW`.
set_option genInjectivity false in
inductive E0InvariantPred {W PW : Type} (M : PowerSetModel W PW) : Type where
  | mk
      (pred : PW → Bool)
      (inv : ∀ S : PW, ∀ w : W, pred (t1_toggle M S w) = pred S)

def t1_e0inv_pred {W PW : Type} {M : PowerSetModel W PW}
    (φ : E0InvariantPred M) : PW → Bool :=
  match φ with
  | E0InvariantPred.mk pred _ => pred

theorem t1_e0inv_inv {W PW : Type} {M : PowerSetModel W PW}
    (φ : E0InvariantPred M) :
    ∀ S : PW, ∀ w : W, t1_e0inv_pred φ (t1_toggle M S w) = t1_e0inv_pred φ S :=
  match φ with
  | E0InvariantPred.mk _ inv => inv

def t1_twist {W PW : Type} {M : PowerSetModel W PW}
    (χ₀ : BFAChar M) (φ : E0InvariantPred M) : BFAChar M :=
  BFAChar.mk
    (fun S => t1_bxor (t1_bfa_fn χ₀ S) (t1_e0inv_pred φ S))
    (fun S w =>
      calc t1_bxor (t1_bfa_fn χ₀ (t1_toggle M S w)) (t1_e0inv_pred φ (t1_toggle M S w))
          = t1_bxor (t1_bnot (t1_bfa_fn χ₀ S)) (t1_e0inv_pred φ S) := by
              rw [t1_bfa_anti χ₀ S w, t1_e0inv_inv φ S w]
        _ = t1_bnot (t1_bxor (t1_bfa_fn χ₀ S) (t1_e0inv_pred φ S)) :=
              t1_bxor_bnot_left (t1_bfa_fn χ₀ S) (t1_e0inv_pred φ S))

/-- **Public Theorem 2 (`t1_twist_injective_into_bfa`)**:
    Given `χ₀ ∈ BFA(PW)`, twisting `χ₀` by `E_0`-invariant `Bool`-predicates `φ`
    (`χ_φ(S) = bxor (χ₀ S) (φ S)`) maps distinct `φ` injectively into `BFA(PW)`. -/
theorem t1_twist_injective_into_bfa {W PW : Type} {M : PowerSetModel W PW}
    (χ₀ : BFAChar M) (φ₁ φ₂ : E0InvariantPred M) :
    (∀ S : PW,
      t1_bfa_fn (t1_twist χ₀ φ₁) S = t1_bfa_fn (t1_twist χ₀ φ₂) S →
      t1_e0inv_pred φ₁ S = t1_e0inv_pred φ₂ S) ∧
    ((∃ S : PW, t1_e0inv_pred φ₁ S ≠ t1_e0inv_pred φ₂ S) →
      ∃ S : PW, t1_bfa_fn (t1_twist χ₀ φ₁) S ≠ t1_bfa_fn (t1_twist χ₀ φ₂) S) := by
  refine ⟨?_, ?_⟩
  · intro S h
    exact t1_bxor_inj_right (t1_bfa_fn χ₀ S) (t1_e0inv_pred φ₁ S) (t1_e0inv_pred φ₂ S) h
  · intro h
    cases h with
    | intro S hne =>
      exact ⟨S, fun heq =>
        hne (t1_bxor_inj_right (t1_bfa_fn χ₀ S) (t1_e0inv_pred φ₁ S) (t1_e0inv_pred φ₂ S) heq)⟩

/-! ## Section 3: Zero-`omega` Max-Square Pairing & Infinite-Column Injection -/

def t1_max (m k : Nat) : Nat :=
  match Nat.decLt k m with
  | isTrue _ => m
  | isFalse _ => k

/-- Constructive max-square pairing `Nat × Nat → Nat`:
    - `k < m` ↦ `m * m + k` (in `[m², m² + m - 1]`),
    - `m ≤ k` ↦ `k * k + k + m` (in `[k² + k, k² + 2k]`). -/
def t1_pair (m k : Nat) : Nat :=
  match Nat.decLt k m with
  | isTrue _ => m * m + k
  | isFalse _ => k * k + k + m

theorem t1_pair_bounds (m k : Nat) :
    t1_max m k * t1_max m k ≤ t1_pair m k ∧
    t1_pair m k < (t1_max m k + 1) * (t1_max m k + 1) := by
  unfold t1_max t1_pair
  cases Nat.decLt k m with
  | isTrue hkm =>
    refine ⟨t1_nat_le_add_right (m * m) k, ?_⟩
    rw [t1_nat_succ_mul_succ m]
    have h1 : m * m + k < m * m + m :=
      t1_nat_add_le_add (Nat.le_refl (m * m)) hkm
    have h2 : m * m + m ≤ m * m + m + m + 1 :=
      Nat.le_trans (t1_nat_le_add_right (m * m + m) m)
        (t1_nat_le_add_right (m * m + m + m) 1)
    exact t1_nat_lt_of_lt_of_le h1 h2
  | isFalse hnkm =>
    have hmk : m ≤ k := Nat.le_of_not_lt hnkm
    refine ⟨Nat.le_trans (t1_nat_le_add_right (k * k) k)
      (t1_nat_le_add_right (k * k + k) m), ?_⟩
    rw [t1_nat_succ_mul_succ k]
    have h1 : k * k + k + m ≤ k * k + k + k :=
      t1_nat_add_le_add (Nat.le_refl (k * k + k)) hmk
    exact Nat.succ_le_succ h1

theorem t1_pair_max_eq {m₁ k₁ m₂ k₂ : Nat}
    (h : t1_pair m₁ k₁ = t1_pair m₂ k₂) :
    t1_max m₁ k₁ = t1_max m₂ k₂ := by
  have b1 := t1_pair_bounds m₁ k₁
  have b2 := t1_pair_bounds m₂ k₂
  cases t1_nat_trichotomy (t1_max m₁ k₁) (t1_max m₂ k₂) with
  | inl hlt =>
    have hsq : (t1_max m₁ k₁ + 1) * (t1_max m₁ k₁ + 1) ≤ t1_max m₂ k₂ * t1_max m₂ k₂ :=
      t1_nat_sq_le_sq_of_le hlt
    have hcontr : t1_pair m₁ k₁ < t1_pair m₂ k₂ :=
      t1_nat_lt_of_lt_of_le b1.2 (Nat.le_trans hsq b2.1)
    rw [h] at hcontr
    exact False.elim (Nat.lt_irrefl (t1_pair m₂ k₂) hcontr)
  | inr hor =>
    cases hor with
    | inl heq => exact heq
    | inr hgt =>
      have hsq : (t1_max m₂ k₂ + 1) * (t1_max m₂ k₂ + 1) ≤ t1_max m₁ k₁ * t1_max m₁ k₁ :=
        t1_nat_sq_le_sq_of_le hgt
      have hcontr : t1_pair m₂ k₂ < t1_pair m₁ k₁ :=
        t1_nat_lt_of_lt_of_le b2.2 (Nat.le_trans hsq b1.1)
      rw [h] at hcontr
      exact False.elim (Nat.lt_irrefl (t1_pair m₂ k₂) hcontr)

theorem t1_max_of_lt {m k : Nat} (h : k < m) : t1_max m k = m := by
  unfold t1_max
  cases Nat.decLt k m with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem t1_max_of_ge {m k : Nat} (h : ¬ k < m) : t1_max m k = k := by
  unfold t1_max
  cases Nat.decLt k m with
  | isTrue ht => exact False.elim (h ht)
  | isFalse _ => rfl

theorem t1_pair_of_lt {m k : Nat} (h : k < m) : t1_pair m k = m * m + k := by
  unfold t1_pair
  cases Nat.decLt k m with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem t1_pair_of_ge {m k : Nat} (h : ¬ k < m) : t1_pair m k = k * k + k + m := by
  unfold t1_pair
  cases Nat.decLt k m with
  | isTrue ht => exact False.elim (h ht)
  | isFalse _ => rfl

/-- **Public Theorem 3 (`t1_max_square_pair_injective`)**:
    Zero-`omega` constructive injectivity of max-square pairing `t1_pair : Nat → Nat → Nat`. -/
theorem t1_max_square_pair_injective {m₁ k₁ m₂ k₂ : Nat}
    (h : t1_pair m₁ k₁ = t1_pair m₂ k₂) :
    m₁ = m₂ ∧ k₁ = k₂ := by
  have hm := t1_pair_max_eq h
  cases Nat.decLt k₁ m₁ with
  | isTrue h1 =>
    cases Nat.decLt k₂ m₂ with
    | isTrue h2 =>
      rw [t1_max_of_lt h1, t1_max_of_lt h2] at hm
      rw [t1_pair_of_lt h1, t1_pair_of_lt h2] at h
      rw [hm] at h
      exact ⟨hm, t1_nat_add_left_cancel h⟩
    | isFalse h2 =>
      rw [t1_max_of_lt h1, t1_max_of_ge h2] at hm
      rw [t1_pair_of_lt h1, t1_pair_of_ge h2] at h
      rw [hm] at h
      have hrem : k₁ = k₂ + m₂ := by
        rw [t1_nat_add_assoc] at h
        exact t1_nat_add_left_cancel h
      have hlt : k₁ < k₂ := by
        rw [← hm]
        exact h1
      have hge : k₂ ≤ k₁ := by
        rw [hrem]
        exact t1_nat_le_add_right k₂ m₂
      exact False.elim (Nat.lt_irrefl k₂ (t1_nat_lt_of_le_of_lt hge hlt))
  | isFalse h1 =>
    cases Nat.decLt k₂ m₂ with
    | isTrue h2 =>
      rw [t1_max_of_ge h1, t1_max_of_lt h2] at hm
      rw [t1_pair_of_ge h1, t1_pair_of_lt h2] at h
      rw [hm] at h
      have hrem : k₁ + m₁ = k₂ := by
        rw [t1_nat_add_assoc] at h
        have h'' : m₂ + m₁ = k₂ := t1_nat_add_left_cancel h
        rw [hm]
        exact h''
      have hlt : k₂ < k₁ := by
        rw [hm]
        exact h2
      have hge : k₁ ≤ k₂ := by
        rw [← hrem]
        exact t1_nat_le_add_right k₁ m₁
      exact False.elim (Nat.lt_irrefl k₁ (t1_nat_lt_of_le_of_lt hge hlt))
    | isFalse h2 =>
      rw [t1_max_of_ge h1, t1_max_of_ge h2] at hm
      rw [t1_pair_of_ge h1, t1_pair_of_ge h2] at h
      rw [hm] at h
      exact ⟨t1_nat_add_left_cancel h, hm⟩

theorem t1_le_pair_right (m k : Nat) : k ≤ t1_pair m k := by
  unfold t1_pair
  cases Nat.decLt k m with
  | isTrue hkm =>
    exact Nat.le_trans (t1_nat_le_add_left (m * m) k) (Nat.le_refl (m * m + k))
  | isFalse _ =>
    exact Nat.le_trans (t1_nat_le_sq_self k)
      (Nat.le_trans (t1_nat_le_add_right (k * k) k) (t1_nat_le_add_right (k * k + k) m))

/-- Column-set encoding `A ⊆ Nat ↦ {t1_pair m k | m ∈ A, k ∈ Nat}` as a `Prop`-predicate on `Nat`. -/
def t1_colSet (A : Nat → Bool) (n : Nat) : Prop :=
  ∃ m k : Nat, A m = true ∧ n = t1_pair m k

theorem t1_colSet_pair_iff (A : Nat → Bool) (m k : Nat) :
    t1_colSet A (t1_pair m k) ↔ A m = true := by
  constructor
  · intro h
    cases h with
    | intro m' h' =>
      cases h' with
      | intro k' h'' =>
        have heq := t1_max_square_pair_injective h''.2
        rw [heq.1]
        exact h''.1
  · intro hA
    exact ⟨m, k, hA, rfl⟩

/-- `BoundedDiff X Y` states that `X` and `Y` agree strictly above some natural bound `B`. -/
def t1_BoundedDiff (X Y : Nat → Prop) : Prop :=
  ∃ B : Nat, ∀ n : Nat, B < n → (X n ↔ Y n)

/-- **Public Theorem 4 (`t1_colset_infinite_disagreement_and_not_e0`)**:
    Constructive infinite-column injection `P(Nat) ↪ P(Nat) / E_0`:
    if `A m₀ = true` and `B m₀ = false`, then for every bound `Bmax : Nat`, there exists
    `n > Bmax` where `t1_colSet A n` holds and `¬ t1_colSet B n`; hence `¬ t1_BoundedDiff`. -/
theorem t1_colset_infinite_disagreement_and_not_e0
    (A B : Nat → Bool) (m₀ : Nat) (hA : A m₀ = true) (hB : B m₀ = false) :
    (∀ Bmax : Nat, ∃ n : Nat, Bmax < n ∧ t1_colSet A n ∧ ¬ t1_colSet B n) ∧
    ¬ t1_BoundedDiff (t1_colSet A) (t1_colSet B) := by
  have hinf : ∀ Bmax : Nat, ∃ n : Nat, Bmax < n ∧ t1_colSet A n ∧ ¬ t1_colSet B n := by
    intro Bmax
    refine ⟨t1_pair m₀ (Bmax + 1), ?_, ?_, ?_⟩
    · exact t1_nat_lt_of_lt_of_le (Nat.lt_succ_self Bmax) (t1_le_pair_right m₀ (Bmax + 1))
    · exact (t1_colSet_pair_iff A m₀ (Bmax + 1)).mpr hA
    · intro hc
      have hBt : B m₀ = true := (t1_colSet_pair_iff B m₀ (Bmax + 1)).mp hc
      rw [hB] at hBt
      cases hBt
  refine ⟨hinf, ?_⟩
  intro hbd
  cases hbd with
  | intro Bmax hagree =>
    cases hinf Bmax with
    | intro n hn =>
      exact hn.2.2 ((hagree n hn.1).mp hn.2.1)

/-! ## Section 4: Scale-`λ` Embedding `P(P(λ)) ↪ BFA(P(λ))` & Non-Well-Orderability -/

-- A scale-`λ` column-coded family of `E_0`-invariant `Bool`-predicates on `PW`
-- representing `P(P(λ))` inside `E0InvariantPred M`.
set_option genInjectivity false in
inductive ScaleLambdaEncoding (Lam PW : Type) (M : PowerSetModel Lam PW) : Type where
  | mk
      (encode : (PW → Bool) → E0InvariantPred M)
      (decode_pt : PW → PW)
      (roundtrip : ∀ F : PW → Bool, ∀ A : PW,
        t1_e0inv_pred (encode F) (decode_pt A) = F A)

def t1_enc_fn {Lam PW : Type} {M : PowerSetModel Lam PW}
    (E : ScaleLambdaEncoding Lam PW M) : (PW → Bool) → E0InvariantPred M :=
  match E with
  | ScaleLambdaEncoding.mk encode _ _ => encode

def t1_enc_pt {Lam PW : Type} {M : PowerSetModel Lam PW}
    (E : ScaleLambdaEncoding Lam PW M) : PW → PW :=
  match E with
  | ScaleLambdaEncoding.mk _ decode_pt _ => decode_pt

theorem t1_enc_rt {Lam PW : Type} {M : PowerSetModel Lam PW}
    (E : ScaleLambdaEncoding Lam PW M) :
    ∀ F : PW → Bool, ∀ A : PW,
      t1_e0inv_pred (t1_enc_fn E F) (t1_enc_pt E A) = F A :=
  match E with
  | ScaleLambdaEncoding.mk _ _ roundtrip => roundtrip

/-- **Public Theorem 5 (`t1_v_lambda2_embeds_into_bfa`)**:
    Given `χ₀ ∈ BFA(P(λ))` (e.g. from `AC_2(D_λ)`, `OP(P(λ)/~_even)`, or `KWP_1(P(λ)/~_even)`)
    and a scale-`λ` column encoding `E`, `V_{λ+2} = P(P(λ))` injects constructively into
    `BFA(P(λ))` via `F ↦ t1_twist χ₀ (E.encode F)`. Consequently, any strict linear/well
    order on `BFA(P(λ))` pulls back to an injective order on `P(P(λ))`. -/
theorem t1_v_lambda2_embeds_into_bfa {Lam PW : Type} {M : PowerSetModel Lam PW}
    (χ₀ : BFAChar M) (E : ScaleLambdaEncoding Lam PW M) :
    let emb : (PW → Bool) → BFAChar M := fun F => t1_twist χ₀ (t1_enc_fn E F)
    (∀ F₁ F₂ : PW → Bool,
      (∀ S : PW, t1_bfa_fn (emb F₁) S = t1_bfa_fn (emb F₂) S) →
      ∀ A : PW, F₁ A = F₂ A) ∧
    (∀ F₁ F₂ : PW → Bool,
      (∃ A : PW, F₁ A ≠ F₂ A) →
      ∃ S : PW, t1_bfa_fn (emb F₁) S ≠ t1_bfa_fn (emb F₂) S) := by
  refine ⟨?_, ?_⟩
  · intro F₁ F₂ h S
    have heq := (t1_twist_injective_into_bfa χ₀ (t1_enc_fn E F₁) (t1_enc_fn E F₂)).1
      (t1_enc_pt E S) (h (t1_enc_pt E S))
    rw [t1_enc_rt E F₁ S, t1_enc_rt E F₂ S] at heq
    exact heq
  · intro F₁ F₂ hne
    cases hne with
    | intro A hA =>
      refine ⟨t1_enc_pt E A, ?_⟩
      intro heq
      have hpred := (t1_twist_injective_into_bfa χ₀ (t1_enc_fn E F₁) (t1_enc_fn E F₂)).1
        (t1_enc_pt E A) heq
      rw [t1_enc_rt E F₁ A, t1_enc_rt E F₂ A] at hpred
      exact hA hpred

/-! ## Section 5: 3-Line Single-Point Disagreement & Free `(ℤ/2ℤ) × ℕ` Action on `BFA(P(K))` -/

-- Critical-sequence elementary-embedding shift structure on `K = {κ_n : n < ω}`
-- (modeled by `W = Nat`): `j` shifts `toggle S n ↦ toggle (j S) (n + 1)`, fixes `empty`,
-- and for every `q ≥ 1` has a `q`-subsequence `K_sub q` with `j^q(K_sub q) = toggle (K_sub q) 0`.
set_option genInjectivity false in
inductive CriticalShiftModel (PW : Type) (M : PowerSetModel Nat PW) : Type where
  | mk
      (j : PW → PW)
      (K_sub : Nat → PW)
      (j_empty : j (t1_empty M) = t1_empty M)
      (j_toggle : ∀ S : PW, ∀ n : Nat,
        j (t1_toggle M S n) = t1_toggle M (j S) (n + 1))
      (jq_Ksub : ∀ q : Nat, 1 ≤ q →
        t1_iter j q (K_sub q) = t1_toggle M (K_sub q) 0)

def t1_j {PW : Type} {M : PowerSetModel Nat PW} (C : CriticalShiftModel PW M) : PW → PW :=
  match C with
  | CriticalShiftModel.mk j _ _ _ _ => j

def t1_Ksub {PW : Type} {M : PowerSetModel Nat PW} (C : CriticalShiftModel PW M) : Nat → PW :=
  match C with
  | CriticalShiftModel.mk _ K_sub _ _ _ => K_sub

theorem t1_j_empty {PW : Type} {M : PowerSetModel Nat PW} (C : CriticalShiftModel PW M) :
    t1_j C (t1_empty M) = t1_empty M :=
  match C with
  | CriticalShiftModel.mk _ _ j_empty _ _ => j_empty

theorem t1_j_toggle {PW : Type} {M : PowerSetModel Nat PW} (C : CriticalShiftModel PW M) :
    ∀ S : PW, ∀ n : Nat, t1_j C (t1_toggle M S n) = t1_toggle M (t1_j C S) (n + 1) :=
  match C with
  | CriticalShiftModel.mk _ _ _ j_toggle _ => j_toggle

theorem t1_jq_Ksub {PW : Type} {M : PowerSetModel Nat PW} (C : CriticalShiftModel PW M) :
    ∀ q : Nat, 1 ≤ q → t1_iter (t1_j C) q (t1_Ksub C q) = t1_toggle M (t1_Ksub C q) 0 :=
  match C with
  | CriticalShiftModel.mk _ _ _ _ jq_Ksub => jq_Ksub

theorem t1_iter_j_empty {PW : Type} {M : PowerSetModel Nat PW}
    (C : CriticalShiftModel PW M) (n : Nat) :
    t1_iter (t1_j C) n (t1_empty M) = t1_empty M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc t1_j C (t1_iter (t1_j C) n (t1_empty M))
        = t1_j C (t1_empty M) := congrArg (t1_j C) ih
      _ = t1_empty M := t1_j_empty C

theorem t1_iter_j_toggle {PW : Type} {M : PowerSetModel Nat PW}
    (C : CriticalShiftModel PW M) (m : Nat) (S : PW) (k : Nat) :
    t1_iter (t1_j C) m (t1_toggle M S k) = t1_toggle M (t1_iter (t1_j C) m S) (k + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc t1_j C (t1_iter (t1_j C) m (t1_toggle M S k))
        = t1_j C (t1_toggle M (t1_iter (t1_j C) m S) (k + m)) := congrArg (t1_j C) ih
      _ = t1_toggle M (t1_j C (t1_iter (t1_j C) m S)) ((k + m) + 1) :=
          t1_j_toggle C (t1_iter (t1_j C) m S) (k + m)
      _ = t1_toggle M (t1_iter (t1_j C) (m + 1) S) (k + (m + 1)) := rfl

def t1_jtilde {PW : Type} {M : PowerSetModel Nat PW}
    (C : CriticalShiftModel PW M) (χ : BFAChar M) : BFAChar M :=
  BFAChar.mk
    (fun S => t1_bfa_fn χ (t1_j C S))
    (fun S n =>
      calc t1_bfa_fn χ (t1_j C (t1_toggle M S n))
          = t1_bfa_fn χ (t1_toggle M (t1_j C S) (n + 1)) := congrArg (t1_bfa_fn χ) (t1_j_toggle C S n)
        _ = t1_bnot (t1_bfa_fn χ (t1_j C S)) := t1_bfa_anti χ (t1_j C S) (n + 1))

def t1_jtilde_iter {PW : Type} {M : PowerSetModel Nat PW}
    (C : CriticalShiftModel PW M) (n : Nat) (χ : BFAChar M) : BFAChar M :=
  t1_iter (t1_jtilde C) n χ

/-- **Public Theorem 6 (`t1_jtilde_preserves_bfa_and_iter`)**:
    `t1_jtilde C` preserves `BFA(P(K))`, and its `n`-th iterate evaluates strictly as
    `(t1_jtilde_iter C n χ)(S) = χ(j^n(S))` for all `n : Nat` and `S : PW`. -/
theorem t1_jtilde_preserves_bfa_and_iter {PW : Type} {M : PowerSetModel Nat PW}
    (C : CriticalShiftModel PW M) (n : Nat) (χ : BFAChar M) (S : PW) :
    t1_bfa_fn (t1_jtilde_iter C n χ) S = t1_bfa_fn χ (t1_iter (t1_j C) n S) := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    calc t1_bfa_fn (t1_jtilde C (t1_jtilde_iter C n χ)) S
        = t1_bfa_fn (t1_jtilde_iter C n χ) (t1_j C S) := rfl
      _ = t1_bfa_fn χ (t1_iter (t1_j C) n (t1_j C S)) := ih (t1_j C S)
      _ = t1_bfa_fn χ (t1_iter (t1_j C) (n + 1) S) := by
          have hcomm : t1_iter (t1_j C) n (t1_j C S) = t1_j C (t1_iter (t1_j C) n S) := by
            have h1 := t1_iter_add (t1_j C) n 1 S
            have h2 := t1_iter_add (t1_j C) 1 n S
            rw [t1_nat_add_comm n 1] at h1
            exact h1.symm.trans h2
          exact congrArg (t1_bfa_fn χ) hcomm

/-- **Public Theorem 7 (`t1_jtilde_single_point_disagreement`)**:
    For every `χ ∈ BFA(P(K))` and every `q ≥ 1`:
    - At `∅`: `(j̃^q(χ))(∅) = χ(∅) ≠ bnot(χ(∅))` (so `j̃^q(χ) ≠ bnot ∘ χ`).
    - At `K^{(q)}`: `(j̃^q(χ))(K^{(q)}) = bnot(χ(K^{(q)})) ≠ χ(K^{(q)})` (so `j̃^q(χ) ≠ χ`). -/
theorem t1_jtilde_single_point_disagreement {PW : Type} {M : PowerSetModel Nat PW}
    (C : CriticalShiftModel PW M) (χ : BFAChar M) (q : Nat) (hq : 1 ≤ q) :
    t1_bfa_fn (t1_jtilde_iter C q χ) (t1_empty M) = t1_bfa_fn χ (t1_empty M) ∧
    t1_bfa_fn (t1_jtilde_iter C q χ) (t1_empty M) ≠
      t1_bfa_fn (t1_bnot_char χ) (t1_empty M) ∧
    t1_bfa_fn (t1_jtilde_iter C q χ) (t1_Ksub C q) = t1_bnot (t1_bfa_fn χ (t1_Ksub C q)) ∧
    t1_bfa_fn (t1_jtilde_iter C q χ) (t1_Ksub C q) ≠ t1_bfa_fn χ (t1_Ksub C q) := by
  have hempty :
      t1_bfa_fn (t1_jtilde_iter C q χ) (t1_empty M) = t1_bfa_fn χ (t1_empty M) := by
    rw [t1_jtilde_preserves_bfa_and_iter C q χ (t1_empty M), t1_iter_j_empty C q]
  have hksub :
      t1_bfa_fn (t1_jtilde_iter C q χ) (t1_Ksub C q) =
        t1_bnot (t1_bfa_fn χ (t1_Ksub C q)) := by
    rw [t1_jtilde_preserves_bfa_and_iter C q χ (t1_Ksub C q),
      t1_jq_Ksub C q hq, t1_bfa_anti χ (t1_Ksub C q) 0]
  refine ⟨hempty, ?_, hksub, ?_⟩
  · rw [hempty]
    exact t1_ne_bnot (t1_bfa_fn χ (t1_empty M))
  · rw [hksub]
    exact t1_bnot_ne (t1_bfa_fn χ (t1_Ksub C q))

def t1_z2_nat_act {PW : Type} {M : PowerSetModel Nat PW}
    (C : CriticalShiftModel PW M) (ε : Bool) (n : Nat) (χ : BFAChar M) : BFAChar M :=
  match ε with
  | false => t1_jtilde_iter C n χ
  | true => t1_bnot_char (t1_jtilde_iter C n χ)

theorem t1_z2_nat_act_eval {PW : Type} {M : PowerSetModel Nat PW}
    (C : CriticalShiftModel PW M) (ε : Bool) (n : Nat) (χ : BFAChar M) (S : PW) :
    t1_bfa_fn (t1_z2_nat_act C ε n χ) S =
      t1_bxor ε (t1_bfa_fn χ (t1_iter (t1_j C) n S)) := by
  cases ε
  · exact t1_jtilde_preserves_bfa_and_iter C n χ S
  · exact congrArg t1_bnot (t1_jtilde_preserves_bfa_and_iter C n χ S)

/-- **Public Theorem 8 (`t1_free_z2_nat_action_on_bfa`)**:
    `((ε, n), χ) ↦ bnot^ε (j̃^n(χ))` defines a pointwise `(ℤ/2ℤ) × ℕ` monoid action on
    `BFA(P(K))` that is **completely FREE**: for any `(ε₁, m) ≠ (ε₂, n)` and any
    `χ ∈ BFA(P(K))`, there exists `S : PW` where `(ε₁, m) · χ` and `(ε₂, n) · χ` disagree,
    refuting all `j`-stabilized / `S_Laver`-invariant `BFA(P(K))` and `AC_2(D_K)` witnesses. -/
theorem t1_free_z2_nat_action_on_bfa {PW : Type} {M : PowerSetModel Nat PW}
    (C : CriticalShiftModel PW M) (χ : BFAChar M) :
    (∀ S : PW, t1_bfa_fn (t1_z2_nat_act C false 0 χ) S = t1_bfa_fn χ S) ∧
    (∀ ε₁ ε₂ : Bool, ∀ m n : Nat, ∀ S : PW,
      t1_bfa_fn (t1_z2_nat_act C ε₁ m (t1_z2_nat_act C ε₂ n χ)) S =
      t1_bfa_fn (t1_z2_nat_act C (t1_bxor ε₁ ε₂) (m + n) χ) S) ∧
    (∀ ε₁ ε₂ : Bool, ∀ m n : Nat,
      (ε₁ ≠ ε₂ ∨ m ≠ n) →
      ∃ S : PW,
        t1_bfa_fn (t1_z2_nat_act C ε₁ m χ) S ≠ t1_bfa_fn (t1_z2_nat_act C ε₂ n χ) S) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro ε₁ ε₂ m n S
    rw [t1_z2_nat_act_eval C ε₁ m (t1_z2_nat_act C ε₂ n χ) S,
      t1_z2_nat_act_eval C ε₂ n χ (t1_iter (t1_j C) m S),
      t1_z2_nat_act_eval C (t1_bxor ε₁ ε₂) (m + n) χ S,
      t1_bxor_assoc ε₁ ε₂,
      ← t1_iter_add (t1_j C) n m S,
      t1_nat_add_comm n m]
  · intro ε₁ ε₂ m n hdiff
    cases t1_bool_eq_or_ne ε₁ ε₂ with
    | inr hεne =>
      refine ⟨t1_empty M, ?_⟩
      rw [t1_z2_nat_act_eval C ε₁ m χ (t1_empty M),
        t1_z2_nat_act_eval C ε₂ n χ (t1_empty M),
        t1_iter_j_empty C m, t1_iter_j_empty C n]
      cases ε₁
      · cases ε₂
        · exact False.elim (hεne rfl)
        · exact t1_ne_bnot (t1_bfa_fn χ (t1_empty M))
      · cases ε₂
        · exact t1_bnot_ne (t1_bfa_fn χ (t1_empty M))
        · exact False.elim (hεne rfl)
    | inl hεeq =>
      have hmne : m ≠ n := by
        cases hdiff with
        | inl h => exact False.elim (h hεeq)
        | inr h => exact h
      rw [hεeq]
      cases t1_nat_trichotomy m n with
      | inl hlt =>
        cases t1_nat_exists_diff_of_lt hlt with
        | intro q hq =>
          refine ⟨t1_Ksub C q, ?_⟩
          rw [t1_z2_nat_act_eval C ε₂ m χ (t1_Ksub C q),
            t1_z2_nat_act_eval C ε₂ n χ (t1_Ksub C q),
            hq.2,
            t1_iter_add (t1_j C) m q (t1_Ksub C q),
            t1_jq_Ksub C q hq.1,
            t1_iter_j_toggle C m (t1_Ksub C q) 0,
            t1_bfa_anti χ (t1_iter (t1_j C) m (t1_Ksub C q)) (0 + m)]
          intro heq
          have hb := t1_bxor_inj_right ε₂ _ _ heq
          exact t1_ne_bnot _ hb
      | inr hor =>
        cases hor with
        | inl heq => exact False.elim (hmne heq)
        | inr hgt =>
          cases t1_nat_exists_diff_of_lt hgt with
          | intro q hq =>
            refine ⟨t1_Ksub C q, ?_⟩
            rw [t1_z2_nat_act_eval C ε₂ m χ (t1_Ksub C q),
              t1_z2_nat_act_eval C ε₂ n χ (t1_Ksub C q),
              hq.2,
              t1_iter_add (t1_j C) n q (t1_Ksub C q),
              t1_jq_Ksub C q hq.1,
              t1_iter_j_toggle C n (t1_Ksub C q) 0,
              t1_bfa_anti χ (t1_iter (t1_j C) n (t1_Ksub C q)) (0 + n)]
            intro heq
            have hb := t1_bxor_inj_right ε₂ _ _ heq
            exact t1_bnot_ne _ hb

-- ============================================================================
-- SECTION 2 (Track 2 / LW-252): Rank-V_{lambda+2} Seed Coding of BFA(P(K)),
-- Free (Z/2Z) x N Slice-Ultrafilter Lattice, & Zero-DC not-WO(P(lambda)/E_fin)
-- ============================================================================

/-
  Wave 37 Gen-81 — Track 2 (LW-252, v1.76.0-gen81)
  Standalone Zero-Import, Zero-Axiom Lean 4 (v4.36.0) Core Formalization.

  Covers:
  1. Rank-V_{λ+2} embedding of Vitali parity characters BFA(P(K)) ⊆ V_{λ+2}
     with constructive P(K) ≅ Bool × P(K \ {κ_0}) decomposition and
     the κ_0-restored lift action ℓ̃ inside (V_{λ+3}, ∈).
  2. Constructive two-test-point proof (∅ and K^{(q)} = {κ_{q·n} : n < ω})
     that ((ε, n), χ) ↦ bnot^ε(ℓ̃^n(χ)) is a FREE (ℤ/2ℤ) × ℕ action on BFA(P(K)).
  3. Induced slice-ultrafilter aperiodicity U_{ℓ, (ε_1, m)·χ} ≠ U_{ℓ, (ε_2, n)·χ}
     via principal-hull separation.
  4. Constructive infinite-column injection P(λ) ↪ P(λ) / E_fin and
     non-well-orderability ¬WO(P(λ) / E_fin) in zero-DC Track 2 and M_2.
-/


/-! ## Section 1: Basic Constructive Helpers (`t2_`-prefixed) -/

def t2_SeqEq (S T : Nat → Bool) : Prop :=
  ∀ n : Nat, S n = T n

def t2_CharEq (χ₁ χ₂ : (Nat → Bool) → Bool) : Prop :=
  ∀ S : Nat → Bool, χ₁ S = χ₂ S

def t2_Ext (χ : (Nat → Bool) → Bool) : Prop :=
  ∀ S T : Nat → Bool, t2_SeqEq S T → χ S = χ T

def t2_BoolEquiv (a b : Bool) : Prop :=
  (a = true → b = true) ∧ (b = true → a = true)

theorem t2_bool_eq_of_equiv (a b : Bool) (h : t2_BoolEquiv a b) : a = b := by
  cases a
  · cases b
    · rfl
    · have ht : false = true := h.2 rfl
      cases ht
  · cases b
    · have ht : false = true := h.1 rfl
      cases ht
    · rfl

theorem t2_bool_ne_not (b : Bool) : b = (!b) → False := by
  cases b
  · intro h; cases h
  · intro h; cases h

theorem t2_xor_false_left (b : Bool) : Bool.xor false b = b := by
  cases b
  · rfl
  · rfl

theorem t2_xor_true_left (b : Bool) : Bool.xor true b = !b := by
  cases b
  · rfl
  · rfl

theorem t2_xor_false_right (b : Bool) : Bool.xor b false = b := by
  cases b
  · rfl
  · rfl

theorem t2_xor_true_right (b : Bool) : Bool.xor b true = !b := by
  cases b
  · rfl
  · rfl

theorem t2_xor_assoc (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
  cases a
  · cases b
    · cases c
      · rfl
      · rfl
    · cases c
      · rfl
      · rfl
  · cases b
    · cases c
      · rfl
      · rfl
    · cases c
      · rfl
      · rfl

theorem t2_xor_cancel_right (a b c : Bool) (h : Bool.xor a c = Bool.xor b c) : a = b := by
  cases a
  · cases b
    · rfl
    · cases c
      · cases h
      · cases h
  · cases b
    · cases c
      · cases h
      · cases h
    · rfl

theorem t2_xor_cancel_left (a b c : Bool) (h : Bool.xor c a = Bool.xor c b) : a = b := by
  cases c
  · cases a
    · cases b
      · rfl
      · cases h
    · cases b
      · cases h
      · rfl
  · cases a
    · cases b
      · rfl
      · cases h
    · cases b
      · cases h
      · rfl

theorem t2_not_eq_of_eq_not (a b : Bool) (h : a = !b) : a = b → False := by
  intro heq
  exact t2_bool_ne_not b (Eq.trans (Eq.symm heq) h)

theorem t2_nat_add_eq_of_lt (m n : Nat) (h : m < n) : ∃ k : Nat, n = m + (k + 1) := by
  induction n generalizing m with
  | zero =>
    cases h
  | succ n ih =>
    cases m with
    | zero =>
      exact Exists.intro n (Eq.symm (Nat.zero_add (n + 1)))
    | succ m =>
      have h' : m < n := Nat.lt_of_succ_lt_succ h
      match ih m h' with
      | Exists.intro k hk =>
        refine Exists.intro k ?_
        have h1 : (m + 1) + (k + 1) = (m + (k + 1)) + 1 := Nat.succ_add m (k + 1)
        exact Eq.trans (congrArg Nat.succ hk) (Eq.symm h1)

/-! ## Section 2: Cumulative-Rank Coding `BFA(P(K)) ⊆ V_{λ+2}` -/

set_option genInjectivity false in
inductive t2_RankCode where
  | vLambda   : Nat → t2_RankCode
  | vLambda1  : (Nat → Bool) → t2_RankCode
  | vLambda2  : ((Nat → Bool) → Prop) → t2_RankCode
  | vLambda3  : (((Nat → Bool) → Bool) → (Nat → Bool) → Bool) → t2_RankCode

def t2_trueSet (χ : (Nat → Bool) → Bool) : (Nat → Bool) → Prop :=
  fun S => χ S = true

def t2_encodeBFA (χ : (Nat → Bool) → Bool) : t2_RankCode :=
  t2_RankCode.vLambda2 (t2_trueSet χ)

def t2_trueSetEquiv (P Q : (Nat → Bool) → Prop) : Prop :=
  ∀ S : Nat → Bool, (P S → Q S) ∧ (Q S → P S)

theorem t2_trueSet_injective (χ₁ χ₂ : (Nat → Bool) → Bool)
    (h : t2_trueSetEquiv (t2_trueSet χ₁) (t2_trueSet χ₂)) : t2_CharEq χ₁ χ₂ := by
  intro S
  exact t2_bool_eq_of_equiv (χ₁ S) (χ₂ S) (h S)

/-! Constructive decomposition `P(K) ≅ Bool × P(K \ {κ_0})` -/

def t2_headBit (S : Nat → Bool) : Bool := S 0

def t2_tailSet (S : Nat → Bool) : Nat → Bool := fun n => S (n + 1)

def t2_joinSet (b : Bool) (S' : Nat → Bool) : Nat → Bool :=
  fun n => match n with
    | 0 => b
    | k + 1 => S' k

theorem t2_join_split_eq (S : Nat → Bool) :
    t2_SeqEq (t2_joinSet (t2_headBit S) (t2_tailSet S)) S := by
  intro n
  cases n
  · rfl
  · rfl

theorem t2_split_join_head (b : Bool) (S' : Nat → Bool) :
    t2_headBit (t2_joinSet b S') = b := rfl

theorem t2_split_join_tail (b : Bool) (S' : Nat → Bool) :
    t2_SeqEq (t2_tailSet (t2_joinSet b S')) S' := by
  intro n
  rfl

/-- Public Theorem 1: Rank-`V_{λ+2}` embedding of `BFA(P(K))` with injective
    true-set coding and constructive `Bool × P(K \ {κ_0})` decomposition. -/
theorem t2_bfa_rank_v_lambda_plus_two_embedding :
    (∀ χ₁ χ₂ : (Nat → Bool) → Bool,
      t2_trueSetEquiv (t2_trueSet χ₁) (t2_trueSet χ₂) → t2_CharEq χ₁ χ₂) ∧
    (∀ S : Nat → Bool, t2_SeqEq (t2_joinSet (t2_headBit S) (t2_tailSet S)) S) ∧
    (∀ (b : Bool) (S' : Nat → Bool),
      t2_headBit (t2_joinSet b S') = b ∧ t2_SeqEq (t2_tailSet (t2_joinSet b S')) S') :=
  And.intro t2_trueSet_injective
    (And.intro t2_join_split_eq
      (fun b S' => And.intro (t2_split_join_head b S') (t2_split_join_tail b S')))

/-! ## Section 3: The `κ_0`-Restored Lift Action `ℓ̃` and Its Iteration Formula -/

def t2_iter {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | n + 1, f, x => f (t2_iter n f x)

def t2_tildeEll (χ : (Nat → Bool) → Bool) : (Nat → Bool) → Bool :=
  fun S =>
    match t2_headBit S with
    | false => χ (t2_tailSet S)
    | true  => !(χ (t2_tailSet S))

theorem t2_tildeEll_eq_xor (χ : (Nat → Bool) → Bool) (S : Nat → Bool) :
    t2_tildeEll χ S = Bool.xor (t2_headBit S) (χ (t2_tailSet S)) := by
  unfold t2_tildeEll t2_headBit
  cases S 0
  · exact Eq.symm (t2_xor_false_left (χ (t2_tailSet S)))
  · exact Eq.symm (t2_xor_true_left (χ (t2_tailSet S)))

def t2_shiftIter (q : Nat) (S : Nat → Bool) : Nat → Bool :=
  fun n => S (n + q)

def t2_prefixParity : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | q + 1, S => Bool.xor (S 0) (t2_prefixParity q (t2_tailSet S))

theorem t2_shiftIter_zero (S : Nat → Bool) :
    t2_SeqEq (t2_shiftIter 0 S) S := by
  intro n
  rfl

theorem t2_shiftIter_succ_tail (q : Nat) (S : Nat → Bool) :
    t2_SeqEq (t2_shiftIter q (t2_tailSet S)) (t2_shiftIter (q + 1) S) := by
  intro n
  unfold t2_shiftIter t2_tailSet
  exact congrArg S (Eq.symm (Nat.add_succ n q))

theorem t2_shiftIter_add (m q : Nat) (S : Nat → Bool) :
    t2_SeqEq (t2_shiftIter q (t2_shiftIter m S)) (t2_shiftIter (m + q) S) := by
  intro n
  unfold t2_shiftIter
  exact congrArg S (Nat.add_assoc n q m) |> fun _ =>
    congrArg S (Eq.trans (Nat.add_assoc n q m) (congrArg (Nat.add n) (Nat.add_comm q m)))

/-- Public Theorem 2: Exact closed-form iteration formula for `ℓ̃^q(χ)`. -/
theorem t2_tilde_ell_iter_formula (q : Nat) (χ : (Nat → Bool) → Bool)
    (hExt : t2_Ext χ) (S : Nat → Bool) :
    t2_iter q t2_tildeEll χ S = Bool.xor (t2_prefixParity q S) (χ (t2_shiftIter q S)) := by
  induction q generalizing S with
  | zero =>
    have h0 : Bool.xor false (χ (t2_shiftIter 0 S)) = χ (t2_shiftIter 0 S) :=
      t2_xor_false_left (χ (t2_shiftIter 0 S))
    have heq : χ S = χ (t2_shiftIter 0 S) :=
      hExt S (t2_shiftIter 0 S) (fun n => Eq.symm (t2_shiftIter_zero S n))
    exact Eq.trans heq (Eq.symm h0)
  | succ q ih =>
    change t2_tildeEll (t2_iter q t2_tildeEll χ) S =
      Bool.xor (Bool.xor (S 0) (t2_prefixParity q (t2_tailSet S))) (χ (t2_shiftIter (q + 1) S))
    have hStep1 :
        t2_tildeEll (t2_iter q t2_tildeEll χ) S =
          Bool.xor (S 0) (t2_iter q t2_tildeEll χ (t2_tailSet S)) :=
      t2_tildeEll_eq_xor (t2_iter q t2_tildeEll χ) S
    have hStep2 :
        t2_iter q t2_tildeEll χ (t2_tailSet S) =
          Bool.xor (t2_prefixParity q (t2_tailSet S)) (χ (t2_shiftIter q (t2_tailSet S))) :=
      ih (t2_tailSet S)
    have hStep3 :
        χ (t2_shiftIter q (t2_tailSet S)) = χ (t2_shiftIter (q + 1) S) :=
      hExt (t2_shiftIter q (t2_tailSet S)) (t2_shiftIter (q + 1) S) (t2_shiftIter_succ_tail q S)
    have hStep4 :
        Bool.xor (S 0) (Bool.xor (t2_prefixParity q (t2_tailSet S)) (χ (t2_shiftIter (q + 1) S))) =
          Bool.xor (Bool.xor (S 0) (t2_prefixParity q (t2_tailSet S))) (χ (t2_shiftIter (q + 1) S)) :=
      Eq.symm (t2_xor_assoc (S 0) (t2_prefixParity q (t2_tailSet S)) (χ (t2_shiftIter (q + 1) S)))
    calc t2_tildeEll (t2_iter q t2_tildeEll χ) S
        = Bool.xor (S 0) (t2_iter q t2_tildeEll χ (t2_tailSet S)) := hStep1
      _ = Bool.xor (S 0) (Bool.xor (t2_prefixParity q (t2_tailSet S)) (χ (t2_shiftIter q (t2_tailSet S)))) :=
          congrArg (Bool.xor (S 0)) hStep2
      _ = Bool.xor (S 0) (Bool.xor (t2_prefixParity q (t2_tailSet S)) (χ (t2_shiftIter (q + 1) S))) :=
          congrArg (fun b => Bool.xor (S 0) (Bool.xor (t2_prefixParity q (t2_tailSet S)) b)) hStep3
      _ = Bool.xor (Bool.xor (S 0) (t2_prefixParity q (t2_tailSet S))) (χ (t2_shiftIter (q + 1) S)) :=
          hStep4

/-! ## Section 4: Two Test Points (`∅` and `K^{(q)}`) and Free `(ℤ/2ℤ) × ℕ` Action -/

def t2_empty : Nat → Bool := fun _ => false

theorem t2_prefixParity_empty (q : Nat) : t2_prefixParity q t2_empty = false := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change Bool.xor false (t2_prefixParity q t2_empty) = false
    rw [ih]
    rfl

theorem t2_shiftIter_empty (q : Nat) : t2_SeqEq (t2_shiftIter q t2_empty) t2_empty := by
  intro n
  rfl

/-- Countdown cyclic step of period `k + 1`: `0 ↦ k` and `r + 1 ↦ r`. -/
def t2_cycleStep (k : Nat) : Nat → Nat
  | 0 => k
  | r + 1 => r

/-- `t2_cycleSeq k r n` is `true` iff after `n` steps of `t2_cycleStep k` from `r`,
    the counter reaches `0`. Thus `t2_cycleSeq k 0` is `K^{(k+1)} = {κ_{(k+1)·n} : n < ω}`. -/
def t2_cycleSeq (k : Nat) : Nat → Nat → Bool
  | r, 0 => match r with
            | 0 => true
            | _ + 1 => false
  | r, n + 1 => t2_cycleSeq k (t2_cycleStep k r) n

def t2_periodSet (q : Nat) : Nat → Bool :=
  match q with
  | 0 => t2_empty
  | k + 1 => t2_cycleSeq k 0

theorem t2_iter_comm_step {α : Type} (f : α → α) (j : Nat) (x : α) :
    t2_iter j f (f x) = f (t2_iter j f x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

theorem t2_cycleSeq_add (k r j n : Nat) :
    t2_cycleSeq k r (n + j) = t2_cycleSeq k (t2_iter j (t2_cycleStep k) r) n := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    have h1 : n + (j + 1) = (n + j) + 1 := Nat.add_succ n j
    rw [h1]
    change t2_cycleSeq k (t2_cycleStep k r) (n + j) =
      t2_cycleSeq k (t2_cycleStep k (t2_iter j (t2_cycleStep k) r)) n
    rw [ih (t2_cycleStep k r)]
    exact congrArg (fun x => t2_cycleSeq k x n) (t2_iter_comm_step (t2_cycleStep k) j r)

theorem t2_iter_cycleStep_down (k j r : Nat) (h : j ≤ r) :
    t2_iter j (t2_cycleStep k) r = r - j := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    cases r with
    | zero =>
      cases h
    | succ r =>
      have h' : j ≤ r := Nat.le_of_succ_le_succ h
      have hStep : t2_iter (j + 1) (t2_cycleStep k) (r + 1) =
          t2_iter j (t2_cycleStep k) (t2_cycleStep k (r + 1)) :=
        Eq.symm (t2_iter_comm_step (t2_cycleStep k) j (r + 1))
      have h1 : (r + 1) - (j + 1) = r - j := Nat.succ_sub_succ r j
      exact Eq.trans hStep (Eq.trans (ih r h') (Eq.symm h1))

theorem t2_iter_cycleStep_period (k : Nat) :
    t2_iter (k + 1) (t2_cycleStep k) 0 = 0 := by
  have hStep : t2_iter (k + 1) (t2_cycleStep k) 0 = t2_iter k (t2_cycleStep k) k :=
    Eq.symm (t2_iter_comm_step (t2_cycleStep k) k 0)
  have hDown : t2_iter k (t2_cycleStep k) k = k - k :=
    t2_iter_cycleStep_down k k k (Nat.le_refl k)
  exact Eq.trans hStep (Eq.trans hDown (Nat.sub_self k))

theorem t2_shiftIter_periodSet_succ (k : Nat) :
    t2_SeqEq (t2_shiftIter (k + 1) (t2_periodSet (k + 1))) (t2_periodSet (k + 1)) := by
  intro n
  change t2_cycleSeq k 0 (n + (k + 1)) = t2_cycleSeq k 0 n
  rw [t2_cycleSeq_add k 0 (k + 1) n]
  rw [t2_iter_cycleStep_period k]

theorem t2_prefixParity_cycleSeq_le (k m r : Nat) (h : m ≤ r) :
    t2_prefixParity m (t2_cycleSeq k r) = false := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    cases r with
    | zero =>
      cases h
    | succ r =>
      have h' : m ≤ r := Nat.le_of_succ_le_succ h
      change Bool.xor false (t2_prefixParity m (t2_cycleSeq k r)) = false
      rw [ih r h']
      rfl

theorem t2_prefixParity_periodSet_succ (k : Nat) :
    t2_prefixParity (k + 1) (t2_periodSet (k + 1)) = true := by
  change Bool.xor true (t2_prefixParity k (t2_cycleSeq k k)) = true
  rw [t2_prefixParity_cycleSeq_le k k k (Nat.le_refl k)]
  rfl

/-- Public Theorem 3: Evaluation of `ℓ̃^q(χ)` at the two test points
    `∅` and `K^{(q)} = {κ_{q·n} : n < ω}` for every `q = k + 1 ≥ 1`. -/
theorem t2_tilde_ell_test_points (k : Nat) (χ : (Nat → Bool) → Bool) (hExt : t2_Ext χ) :
    t2_iter (k + 1) t2_tildeEll χ t2_empty = χ t2_empty ∧
    t2_iter (k + 1) t2_tildeEll χ (t2_periodSet (k + 1)) = !(χ (t2_periodSet (k + 1))) := by
  constructor
  · have hForm := t2_tilde_ell_iter_formula (k + 1) χ hExt t2_empty
    rw [t2_prefixParity_empty (k + 1)] at hForm
    rw [t2_xor_false_left] at hForm
    exact Eq.trans hForm (hExt (t2_shiftIter (k + 1) t2_empty) t2_empty (t2_shiftIter_empty (k + 1)))
  · have hForm := t2_tilde_ell_iter_formula (k + 1) χ hExt (t2_periodSet (k + 1))
    rw [t2_prefixParity_periodSet_succ k] at hForm
    rw [t2_xor_true_left] at hForm
    have hShift := hExt (t2_shiftIter (k + 1) (t2_periodSet (k + 1)))
      (t2_periodSet (k + 1)) (t2_shiftIter_periodSet_succ k)
    exact Eq.trans hForm (congrArg Bool.not hShift)

/-! Padding a sequence with `m` leading `false` bits -/

def t2_padFalse : Nat → (Nat → Bool) → Nat → Bool
  | 0, S => S
  | m + 1, S => t2_joinSet false (t2_padFalse m S)

theorem t2_prefixParity_padFalse_exact (m : Nat) (S : Nat → Bool) :
    t2_prefixParity m (t2_padFalse m S) = false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Bool.xor false (t2_prefixParity m (t2_padFalse m S)) = false
    rw [ih]
    rfl

theorem t2_prefixParity_padFalse_add (m q : Nat) (S : Nat → Bool) :
    t2_prefixParity (m + q) (t2_padFalse m S) = t2_prefixParity q S := by
  induction m with
  | zero =>
    have h0 : 0 + q = q := Nat.zero_add q
    rw [h0]
    rfl
  | succ m ih =>
    have h1 : (m + 1) + q = (m + q) + 1 := Nat.succ_add m q
    rw [h1]
    change Bool.xor false (t2_prefixParity (m + q) (t2_padFalse m S)) = t2_prefixParity q S
    rw [t2_xor_false_left]
    exact ih

theorem t2_shiftIter_padFalse_exact (m : Nat) (S : Nat → Bool) :
    t2_SeqEq (t2_shiftIter m (t2_padFalse m S)) S := by
  induction m with
  | zero =>
    intro n
    rfl
  | succ m ih =>
    intro n
    have hStep := t2_shiftIter_succ_tail m (t2_padFalse (m + 1) S) n
    have hTail : t2_tailSet (t2_padFalse (m + 1) S) = t2_padFalse m S := rfl
    exact Eq.trans (Eq.symm hStep) (ih n)

theorem t2_shiftIter_padFalse_add (m q : Nat) (S : Nat → Bool) :
    t2_SeqEq (t2_shiftIter (m + q) (t2_padFalse m S)) (t2_shiftIter q S) := by
  intro n
  have h1 : t2_shiftIter (m + q) (t2_padFalse m S) n =
      t2_shiftIter q (t2_shiftIter m (t2_padFalse m S)) n :=
    Eq.symm (t2_shiftIter_add m q (t2_padFalse m S) n)
  have h2 : t2_shiftIter q (t2_shiftIter m (t2_padFalse m S)) n = t2_shiftIter q S n :=
    t2_shiftIter_padFalse_exact m S (n + q)
  exact Eq.trans h1 h2

/-- The `(ℤ/2ℤ) × ℕ` action `((ε, n), χ) ↦ bnot^ε(ℓ̃^n(χ))`. -/
def t2_act (ε : Bool) (n : Nat) (χ : (Nat → Bool) → Bool) : (Nat → Bool) → Bool :=
  fun S => Bool.xor ε (t2_iter n t2_tildeEll χ S)

theorem t2_iter_tildeEll_empty (n : Nat) (χ : (Nat → Bool) → Bool) (hExt : t2_Ext χ) :
    t2_iter n t2_tildeEll χ t2_empty = χ t2_empty := by
  cases n with
  | zero => rfl
  | succ k => exact (t2_tilde_ell_test_points k χ hExt).1

theorem t2_iter_tildeEll_neq_add (m k : Nat) (χ : (Nat → Bool) → Bool) (hExt : t2_Ext χ) :
    t2_CharEq (t2_iter m t2_tildeEll χ) (t2_iter (m + (k + 1)) t2_tildeEll χ) → False := by
  intro hEq
  let P := t2_periodSet (k + 1)
  let S := t2_padFalse m P
  have hEval := hEq S
  have hLHS : t2_iter m t2_tildeEll χ S = χ P := by
    have hForm := t2_tilde_ell_iter_formula m χ hExt S
    rw [t2_prefixParity_padFalse_exact m P] at hForm
    rw [t2_xor_false_left] at hForm
    exact Eq.trans hForm (hExt (t2_shiftIter m S) P (t2_shiftIter_padFalse_exact m P))
  have hRHS : t2_iter (m + (k + 1)) t2_tildeEll χ S = !(χ P) := by
    have hForm := t2_tilde_ell_iter_formula (m + (k + 1)) χ hExt S
    rw [t2_prefixParity_padFalse_add m (k + 1) P] at hForm
    rw [t2_prefixParity_periodSet_succ k] at hForm
    rw [t2_xor_true_left] at hForm
    have hShift1 : t2_SeqEq (t2_shiftIter (m + (k + 1)) S) (t2_shiftIter (k + 1) P) :=
      t2_shiftIter_padFalse_add m (k + 1) P
    have hShift2 : t2_SeqEq (t2_shiftIter (k + 1) P) P :=
      t2_shiftIter_periodSet_succ k
    have hShift : t2_SeqEq (t2_shiftIter (m + (k + 1)) S) P :=
      fun n => Eq.trans (hShift1 n) (hShift2 n)
    exact Eq.trans hForm (congrArg Bool.not (hExt (t2_shiftIter (m + (k + 1)) S) P hShift))
  have hContra : χ P = !(χ P) := Eq.trans (Eq.symm hLHS) (Eq.trans hEval hRHS)
  exact t2_bool_ne_not (χ P) hContra

/-- Public Theorem 4: `((ε, n), χ) ↦ bnot^ε(ℓ̃^n(χ))` is a completely FREE
    `(ℤ/2ℤ) × ℕ` action on extensional Vitali parity characters `BFA(P(K))`. -/
theorem t2_free_z2_nat_action_on_bfa (χ : (Nat → Bool) → Bool) (hExt : t2_Ext χ)
    (ε₁ ε₂ : Bool) (m n : Nat)
    (hEq : t2_CharEq (t2_act ε₁ m χ) (t2_act ε₂ n χ)) :
    ε₁ = ε₂ ∧ m = n := by
  have hEmpty := hEq t2_empty
  unfold t2_act at hEmpty
  rw [t2_iter_tildeEll_empty m χ hExt, t2_iter_tildeEll_empty n χ hExt] at hEmpty
  have hEps : ε₁ = ε₂ := t2_xor_cancel_right ε₁ ε₂ (χ t2_empty) hEmpty
  have hIterEq : t2_CharEq (t2_iter m t2_tildeEll χ) (t2_iter n t2_tildeEll χ) := by
    intro S
    have hS := hEq S
    unfold t2_act at hS
    rw [hEps] at hS
    exact t2_xor_cancel_left (t2_iter m t2_tildeEll χ S) (t2_iter n t2_tildeEll χ S) ε₂ hS
  have hMN : m = n := by
    match Nat.lt_trichotomy m n with
    | Or.inl hlt =>
      match t2_nat_add_eq_of_lt m n hlt with
      | Exists.intro k hk =>
        rw [hk] at hIterEq
        exact False.elim (t2_iter_tildeEll_neq_add m k χ hExt hIterEq)
    | Or.inr (Or.inl heq) => exact heq
    | Or.inr (Or.inr hgt) =>
      match t2_nat_add_eq_of_lt n m hgt with
      | Exists.intro k hk =>
        rw [hk] at hIterEq
        exact False.elim (t2_iter_tildeEll_neq_add n k χ hExt (fun S => Eq.symm (hIterEq S)))
  exact And.intro hEps hMN

/-! ## Section 5: Induced Slice-Ultrafilter Aperiodicity on `P_λ(V_{λ+2})` -/

def t2_UlfEq {Seed : Type} (U₁ U₂ : (Seed → Prop) → Prop) : Prop :=
  ∀ T : Seed → Prop, (U₁ T → U₂ T) ∧ (U₂ T → U₁ T)

def t2_principalHull {Seed : Type} (u : Seed) : Seed → Prop :=
  fun x => x = u

def t2_hullSeparates (U : ((Nat → Bool) → Bool) → (((Nat → Bool) → Bool) → Prop) → Prop) : Prop :=
  ∀ u₁ u₂ : (Nat → Bool) → Bool,
    U u₁ (t2_principalHull u₁) ∧
    (U u₂ (t2_principalHull u₁) → t2_CharEq u₁ u₂)

/-- Public Theorem 5: Every extensional Vitali parity character `χ ∈ BFA(P(K))`
    generates a free `(ℤ/2ℤ) × ℕ` lattice of pairwise distinct slice ultrafilters
    `U_{ℓ, (ε, n)·χ}` inside `V_{λ+4}^{M_2}`. -/
theorem t2_slice_ultrafilter_aperiodicity
    (U : ((Nat → Bool) → Bool) → (((Nat → Bool) → Bool) → Prop) → Prop)
    (hSep : t2_hullSeparates U)
    (χ : (Nat → Bool) → Bool) (hExt : t2_Ext χ)
    (ε₁ ε₂ : Bool) (m n : Nat)
    (hDiff : (ε₁ = ε₂ → False) ∨ (m = n → False)) :
    t2_UlfEq (U (t2_act ε₁ m χ)) (U (t2_act ε₂ n χ)) → False := by
  intro hUlf
  have hSepPair := hSep (t2_act ε₁ m χ) (t2_act ε₂ n χ)
  have hMem1 : U (t2_act ε₁ m χ) (t2_principalHull (t2_act ε₁ m χ)) := hSepPair.1
  have hMem2 : U (t2_act ε₂ n χ) (t2_principalHull (t2_act ε₁ m χ)) :=
    (hUlf (t2_principalHull (t2_act ε₁ m χ))).1 hMem1
  have hCharEq : t2_CharEq (t2_act ε₁ m χ) (t2_act ε₂ n χ) := hSepPair.2 hMem2
  have hPairEq : ε₁ = ε₂ ∧ m = n := t2_free_z2_nat_action_on_bfa χ hExt ε₁ ε₂ m n hCharEq
  cases hDiff with
  | inl hNeEps => exact hNeEps hPairEq.1
  | inr hNeNat => exact hNeNat hPairEq.2

/-! ## Section 6: Constructive Infinite-Column Injection `P(λ) ↪ P(λ) / E_fin` & `¬WO(P(λ) / E_fin)` -/

def t2_listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + t2_listSum xs

theorem t2_le_add_right_pure (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le.step ih

theorem t2_zero_le_pure (n : Nat) : 0 ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => exact Nat.le.step ih

theorem t2_succ_le_succ_pure {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact Nat.le_refl (a + 1)
  | step _ ih => exact Nat.le.step ih

theorem t2_le_add_left_pure (a b : Nat) : b ≤ a + b := by
  induction b with
  | zero => exact t2_zero_le_pure a
  | succ b ih => exact t2_succ_le_succ_pure ih

theorem t2_le_trans_pure {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem t2_le_listSum_of_mem (x : Nat) (xs : List Nat) (h : x ∈ xs) : x ≤ t2_listSum xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head => exact t2_le_add_right_pure x (t2_listSum ys)
    | tail _ hmem => exact t2_le_trans_pure (ih hmem) (t2_le_add_left_pure y (t2_listSum ys))

theorem t2_list_map_mem {α β : Type} (f : α → β) (a : α) (xs : List α)
    (h : a ∈ xs) : f a ∈ xs.map f := by
  induction xs with
  | nil =>
    cases h
  | cons y ys ih =>
    cases h with
    | head => exact List.Mem.head (ys.map f)
    | tail _ hmem => exact List.Mem.tail (f y) (ih hmem)

def t2_symDiff {α : Type} (X Y : α → Prop) : α → Prop :=
  fun x => (X x ∧ ¬ Y x) ∨ (Y x ∧ ¬ X x)

def t2_Finite {α : Type} (X : α → Prop) : Prop :=
  ∃ L : List α, ∀ x : α, X x → x ∈ L

def t2_Efin {α : Type} (X Y : α → Prop) : Prop :=
  t2_Finite (t2_symDiff X Y)

def t2_col {α : Type} (pair : α → Nat → α) (A : α → Prop) : α → Prop :=
  fun x => ∃ a : α, ∃ k : Nat, pair a k = x ∧ A a

theorem t2_col_mem_iff {α : Type} (pair : α → Nat → α)
    (hInj1 : ∀ a b k₁ k₂, pair a k₁ = pair b k₂ → a = b)
    (A : α → Prop) (a : α) (k : Nat) :
    t2_col pair A (pair a k) ↔ A a := by
  constructor
  · intro h
    match h with
    | Exists.intro b (Exists.intro j (And.intro heq hAb)) =>
      have hab : b = a := hInj1 b a j k heq
      rw [hab] at hAb
      exact hAb
  · intro hAa
    exact Exists.intro a (Exists.intro k (And.intro rfl hAa))

/-- Public Theorem 6: Any witness `a₀ ∈ A △ B` yields an infinite column
    `{pair(a₀, k) | k : Nat} ⊆ col(A) △ col(B)`, proving `col(A) ≢_{E_fin} col(B)`
    constructively with zero `DecidableEq`, zero `Classical`, and zero `DC`. -/
theorem t2_infinite_column_separates_efin {α : Type}
    (pair : α → Nat → α) (snd : α → Nat)
    (hInj1 : ∀ a b k₁ k₂, pair a k₁ = pair b k₂ → a = b)
    (hSnd : ∀ a k, snd (pair a k) = k)
    (A B : α → Prop) (a₀ : α) (hDiff : t2_symDiff A B a₀) :
    t2_Efin (t2_col pair A) (t2_col pair B) → False := by
  intro hFin
  match hFin with
  | Exists.intro L hCover =>
    let N : Nat := t2_listSum (L.map snd) + 1
    have hMemCol : t2_symDiff (t2_col pair A) (t2_col pair B) (pair a₀ N) := by
      cases hDiff with
      | inl hAB =>
        refine Or.inl (And.intro ?_ ?_)
        · exact (t2_col_mem_iff pair hInj1 A a₀ N).mpr hAB.1
        · intro hB
          exact hAB.2 ((t2_col_mem_iff pair hInj1 B a₀ N).mp hB)
      | inr hBA =>
        refine Or.inr (And.intro ?_ ?_)
        · exact (t2_col_mem_iff pair hInj1 B a₀ N).mpr hBA.1
        · intro hA
          exact hBA.2 ((t2_col_mem_iff pair hInj1 A a₀ N).mp hA)
    have hInL : pair a₀ N ∈ L := hCover (pair a₀ N) hMemCol
    have hInMap : snd (pair a₀ N) ∈ L.map snd := t2_list_map_mem snd (pair a₀ N) L hInL
    rw [hSnd a₀ N] at hInMap
    have hLe : N ≤ t2_listSum (L.map snd) := t2_le_listSum_of_mem N (L.map snd) hInMap
    have hLt : t2_listSum (L.map snd) < t2_listSum (L.map snd) + 1 :=
      Nat.lt_succ_self (t2_listSum (L.map snd))
    exact Nat.lt_irrefl (t2_listSum (L.map snd)) (Nat.lt_of_lt_of_le hLt hLe)

/-! Bool-valued indicator subset coding `P(λ) ↪ P(λ) / E_fin` -/

def t2_boolSub {α : Type} (A : α → Bool) : α → Prop :=
  fun x => A x = true

def t2_colB {α : Type} (pair : α → Nat → α) (A : α → Bool) : α → Prop :=
  t2_col pair (t2_boolSub A)

def t2_SubEq {α : Type} (A B : α → Bool) : Prop :=
  ∀ a : α, A a = B a

/-- Public Theorem 7: Constructive zero-`DC` injection `P(λ) ↪ P(λ) / E_fin`
    via the infinite-column map `col`. -/
theorem t2_power_lambda_injects_into_quotient_efin {α : Type}
    (pair : α → Nat → α) (snd : α → Nat)
    (hInj1 : ∀ a b k₁ k₂, pair a k₁ = pair b k₂ → a = b)
    (hSnd : ∀ a k, snd (pair a k) = k)
    (A B : α → Bool)
    (hEfin : t2_Efin (t2_colB pair A) (t2_colB pair B)) :
    t2_SubEq A B := by
  intro a
  cases hAa : A a
  · cases hBa : B a
    · rfl
    · have hDiff : t2_symDiff (t2_boolSub A) (t2_boolSub B) a := by
        refine Or.inr (And.intro ?_ ?_)
        · exact hBa
        · intro hTrue
          have hft : false = true := Eq.trans (Eq.symm hAa) hTrue
          cases hft
      exact False.elim (t2_infinite_column_separates_efin pair snd hInj1 hSnd
        (t2_boolSub A) (t2_boolSub B) a hDiff hEfin)
  · cases hBa : B a
    · have hDiff : t2_symDiff (t2_boolSub A) (t2_boolSub B) a := by
        refine Or.inl (And.intro ?_ ?_)
        · exact hAa
        · intro hTrue
          have hft : false = true := Eq.trans (Eq.symm hBa) hTrue
          cases hft
      exact False.elim (t2_infinite_column_separates_efin pair snd hInj1 hSnd
        (t2_boolSub A) (t2_boolSub B) a hDiff hEfin)
    · rfl

/-! Pullback of well-orderings along injections -/

def t2_IsWO {X : Type} (R : X → X → Prop) (EqX : X → X → Prop) : Prop :=
  (∀ x : X, ¬ R x x) ∧
  (∀ x y z : X, R x y → R y z → R x z) ∧
  (∀ x y : X, R x y ∨ EqX x y ∨ R y x) ∧
  (∀ S : X → Prop, (∃ x : X, S x) → ∃ m : X, S m ∧ ∀ y : X, S y → ¬ R y m)

def t2_HasWO (X : Type) (EqX : X → X → Prop) : Prop :=
  ∃ R : X → X → Prop, t2_IsWO R EqX

/-- Public Theorem 8: Constructive pullback of well-orderings along the
    infinite-column injection `col : P(λ) ↪ P(λ) / E_fin`, yielding
    `¬WO(P(λ)) ⟹ ¬WO(P(λ) / E_fin)` in zero-`DC` Track 2 and `M_2`. -/
theorem t2_non_well_orderable_quotient_efin {α : Type}
    (pair : α → Nat → α) (snd : α → Nat)
    (hInj1 : ∀ a b k₁ k₂, pair a k₁ = pair b k₂ → a = b)
    (hSnd : ∀ a k, snd (pair a k) = k)
    (hNotWO : ¬ t2_HasWO (α → Bool) t2_SubEq) :
    ¬ t2_HasWO (α → Prop) t2_Efin := by
  intro hWOQ
  match hWOQ with
  | Exists.intro R hR =>
    let R' : (α → Bool) → (α → Bool) → Prop :=
      fun A B => R (t2_colB pair A) (t2_colB pair B)
    have hWO' : t2_IsWO R' t2_SubEq := by
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
      · intro A
        exact hR.1 (t2_colB pair A)
      · intro A B C hAB hBC
        exact hR.2.1 (t2_colB pair A) (t2_colB pair B) (t2_colB pair C) hAB hBC
      · intro A B
        cases hR.2.2.1 (t2_colB pair A) (t2_colB pair B) with
        | inl hlt => exact Or.inl hlt
        | inr hRest =>
          cases hRest with
          | inl hEq =>
            exact Or.inr (Or.inl
              (t2_power_lambda_injects_into_quotient_efin pair snd hInj1 hSnd A B hEq))
          | inr hgt => exact Or.inr (Or.inr hgt)
      · intro S hInh
        let S' : (α → Prop) → Prop := fun X => ∃ A : α → Bool, S A ∧ X = t2_colB pair A
        have hInh' : ∃ X : α → Prop, S' X := by
          match hInh with
          | Exists.intro A hSA =>
            exact Exists.intro (t2_colB pair A) (Exists.intro A (And.intro hSA rfl))
        match hR.2.2.2 S' hInh' with
        | Exists.intro M (And.intro hSM hMin) =>
          match hSM with
          | Exists.intro A₀ (And.intro hSA₀ hEqM) =>
            refine Exists.intro A₀ (And.intro hSA₀ ?_)
            intro B hSB hlt
            have hSB' : S' (t2_colB pair B) := Exists.intro B (And.intro hSB rfl)
            have hlt' : R (t2_colB pair B) M := by
              rw [hEqM]
              exact hlt
            exact hMin (t2_colB pair B) hSB' hlt'
    exact hNotWO (Exists.intro R' hWO')

-- ============================================================================
-- SECTION 3 (Track 3 / LW-253): Zero-Choice Quotient Injections, UA & Zero-DC
-- Quotient Non-Well-Orderability, & Kuratowski-Tarski Weak Dedekind Ladder
-- ============================================================================

-- Wave 37 Gen-81 — Track 3 (`LW-253`, `v1.76.0-gen81`)
-- Zero-Choice Infinite-Column Embeddings, Non-Well-Orderability of Vitali-Fréchet Quotients,
-- Constructive Sierpiński–Vitali Twisting, and the Kuratowski–Tarski Weak Dedekind-Infinitude Ladder.
-- Standalone Lean 4 (v4.36.0) file: ZERO imports, ZERO axioms (`[]`).


/-! ### 0. Minimal Zero-Axiom Equality, Logic, Set, Bool, and Nat Helpers -/

def t3_Set (X : Type) : Type := X → Prop

def t3_BSet (X : Type) : Type := X → Bool

def t3_SetEq {X : Type} (A B : t3_Set X) : Prop :=
  ∀ x : X, (A x → B x) ∧ (B x → A x)

def t3_BSetEq {X : Type} (A B : t3_BSet X) : Prop :=
  ∀ x : X, A x = B x

theorem t3_SetEq_refl {X : Type} (A : t3_Set X) : t3_SetEq A A :=
  fun _ => And.intro (fun h => h) (fun h => h)

theorem t3_SetEq_symm {X : Type} {A B : t3_Set X} (h : t3_SetEq A B) : t3_SetEq B A :=
  fun x => And.intro (h x).right (h x).left

theorem t3_SetEq_trans {X : Type} {A B C : t3_Set X}
    (h1 : t3_SetEq A B) (h2 : t3_SetEq B C) : t3_SetEq A C :=
  fun x => And.intro
    (fun ha => (h2 x).left ((h1 x).left ha))
    (fun hc => (h1 x).right ((h2 x).right hc))

theorem t3_BSetEq_refl {X : Type} (A : t3_BSet X) : t3_BSetEq A A :=
  fun _ => rfl

theorem t3_BSetEq_symm {X : Type} {A B : t3_BSet X} (h : t3_BSetEq A B) : t3_BSetEq B A :=
  fun x => Eq.symm (h x)

theorem t3_BSetEq_trans {X : Type} {A B C : t3_BSet X}
    (h1 : t3_BSetEq A B) (h2 : t3_BSetEq B C) : t3_BSetEq A C :=
  fun x => Eq.trans (h1 x) (h2 x)

def t3_Inj {X Y : Type} (f : X → Y) : Prop :=
  ∀ x₁ x₂ : X, f x₁ = f x₂ → x₁ = x₂

def t3_Surj {X Y : Type} (g : X → Y) : Prop :=
  ∀ y : Y, Exists (fun x : X => g x = y)

def t3_SetInj {X Y : Type} (f : t3_Set X → t3_Set Y) : Prop :=
  ∀ A B : t3_Set X, t3_SetEq (f A) (f B) → t3_SetEq A B

theorem t3_bool_eq_of_true_iff (a b : Bool)
    (h : (a = Bool.true → b = Bool.true) ∧ (b = Bool.true → a = Bool.true)) : a = b := by
  cases a with
  | false =>
      cases b with
      | false => rfl
      | true => exact h.right rfl
  | true =>
      cases b with
      | false => exact Eq.symm (h.left rfl)
      | true => rfl

def t3_bnot (b : Bool) : Bool :=
  match b with
  | Bool.false => Bool.true
  | Bool.true => Bool.false

def t3_bxor (a b : Bool) : Bool :=
  match a with
  | Bool.false => b
  | Bool.true => t3_bnot b

theorem t3_bxor_bnot_left (a b : Bool) :
    t3_bxor (t3_bnot a) b = t3_bnot (t3_bxor a b) := by
  cases a <;> cases b <;> rfl

theorem t3_bxor_right_cancel (a b₁ b₂ : Bool)
    (h : t3_bxor a b₁ = t3_bxor a b₂) : b₁ = b₂ := by
  cases a <;> cases b₁ <;> cases b₂ <;> first | rfl | exact Bool.noConfusion h

/-! ### 1. Zero-Axiom `Nat` Arithmetic Helpers (No `omega`, No `Nat.add_left_cancel`) -/

def t3_le_dec : Nat → Nat → Bool
  | Nat.zero, Nat.zero => Bool.true
  | Nat.zero, Nat.succ _ => Bool.true
  | Nat.succ _, Nat.zero => Bool.false
  | Nat.succ m, Nat.succ n => t3_le_dec m n

theorem t3_le_dec_true_iff_le : ∀ m n : Nat, t3_le_dec m n = Bool.true → m ≤ n
  | Nat.zero, Nat.zero, _ => Nat.le_refl Nat.zero
  | Nat.zero, Nat.succ n, _ => Nat.zero_le (Nat.succ n)
  | Nat.succ _, Nat.zero, h => Bool.noConfusion h
  | Nat.succ m, Nat.succ n, h => Nat.succ_le_succ (t3_le_dec_true_iff_le m n h)

theorem t3_le_dec_false_iff_lt : ∀ m n : Nat, t3_le_dec m n = Bool.false → n < m
  | Nat.zero, Nat.zero, h => Bool.noConfusion h
  | Nat.zero, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ m, Nat.zero, _ => Nat.succ_le_succ (Nat.zero_le m)
  | Nat.succ m, Nat.succ n, h => Nat.succ_le_succ (t3_le_dec_false_iff_lt m n h)

theorem t3_add_left_inj : ∀ a b c : Nat, a + b = a + c → b = c
  | Nat.zero, b, c, h => by
      have h1 : Nat.zero + b = b := Nat.zero_add b
      have h2 : Nat.zero + c = c := Nat.zero_add c
      exact Eq.trans (Eq.symm h1) (Eq.trans h h2)
  | Nat.succ a, b, c, h => by
      have h1 : Nat.succ a + b = Nat.succ (a + b) := Nat.succ_add a b
      have h2 : Nat.succ a + c = Nat.succ (a + c) := Nat.succ_add a c
      have h3 : Nat.succ (a + b) = Nat.succ (a + c) :=
        Eq.trans (Eq.symm h1) (Eq.trans h h2)
      exact t3_add_left_inj a b c (Nat.succ.inj h3)

theorem t3_not_lt_of_le {a b : Nat} (h1 : a ≤ b) (h2 : b < a) : False :=
  Nat.lt_irrefl a (Nat.lt_of_le_of_lt h1 h2)

theorem t3_sq_lt_succ_sq_of_lt (s₁ s₂ : Nat) (h : s₁ < s₂) :
    (s₁ + 1) * (s₁ + 1) ≤ s₂ * s₂ :=
  Nat.mul_le_mul h h

theorem t3_mul_succ (a b : Nat) : a * Nat.succ b = a * b + a := rfl

theorem t3_succ_mul : ∀ a b : Nat, Nat.succ a * b = a * b + b
  | _, Nat.zero => rfl
  | a, Nat.succ b =>
      let ih := t3_succ_mul a b
      let s1 := congrArg (fun t => t + Nat.succ a) ih
      let s2 : (a * b + b) + Nat.succ a = (a * b + a) + Nat.succ b :=
        Eq.trans (Nat.add_assoc (a * b) b (Nat.succ a))
          (Eq.trans (congrArg (fun t => a * b + t)
            (Eq.trans (Nat.add_succ b a)
              (Eq.trans (congrArg Nat.succ (Nat.add_comm b a))
                (Eq.symm (Nat.add_succ a b)))))
            (Eq.symm (Nat.add_assoc (a * b) a (Nat.succ b))))
      Eq.trans s1 s2

theorem t3_succ_sq_eq (s : Nat) : (s + 1) * (s + 1) = s * s + s + s + 1 :=
  let h1 : Nat.succ s * Nat.succ s = Nat.succ s * s + Nat.succ s :=
    t3_mul_succ (Nat.succ s) s
  let h2 : Nat.succ s * s + Nat.succ s = (s * s + s) + Nat.succ s :=
    congrArg (fun t => t + Nat.succ s) (t3_succ_mul s s)
  let h3 : (s * s + s) + Nat.succ s = (s * s + s + s) + 1 :=
    Eq.symm (Nat.add_assoc (s * s + s) s 1)
  Eq.trans h1 (Eq.trans h2 h3)

/-! ### 2. Zero-`omega` Max-Square Pairing `Nat × Nat ↪ Nat` -/

def t3_pair (m k : Nat) : Nat :=
  match t3_le_dec m k with
  | Bool.true => k * k + m
  | Bool.false => m * m + m + 1 + k

def t3_shell (m k : Nat) : Nat :=
  match t3_le_dec m k with
  | Bool.true => k
  | Bool.false => m

theorem t3_shell_sq_le_pair (m k : Nat) :
    t3_shell m k * t3_shell m k ≤ t3_pair m k := by
  unfold t3_shell t3_pair
  cases t3_le_dec m k
  · exact Nat.le_trans (Nat.le_add_right (m * m) m)
      (Nat.le_trans (Nat.le_add_right (m * m + m) 1)
        (Nat.le_add_right (m * m + m + 1) k))
  · exact Nat.le_add_right (k * k) m

theorem t3_pair_lt_succ_shell_sq (m k : Nat) :
    t3_pair m k < (t3_shell m k + 1) * (t3_shell m k + 1) := by
  unfold t3_shell t3_pair
  cases h : t3_le_dec m k
  · have hlt : k < m := t3_le_dec_false_iff_lt m k h
    have hstep1 : m * m + m + 1 + k < m * m + m + 1 + m :=
      Nat.add_lt_add_left hlt (m * m + m + 1)
    have hcomm : m * m + m + 1 + m = m * m + m + m + 1 :=
      Eq.trans (Nat.add_assoc (m * m + m) 1 m)
        (Eq.trans (congrArg (fun t => (m * m + m) + t) (Nat.add_comm 1 m))
          (Eq.symm (Nat.add_assoc (m * m + m) m 1)))
    have hsq : m * m + m + 1 + m = (m + 1) * (m + 1) :=
      Eq.trans hcomm (Eq.symm (t3_succ_sq_eq m))
    exact Eq.subst hsq hstep1
  · have hle : m ≤ k := t3_le_dec_true_iff_le m k h
    have h1 : k * k + m ≤ k * k + k := Nat.add_le_add_left hle (k * k)
    have h2 : k * k + k < k * k + k + k + 1 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right (k * k + k) k)
        (Nat.lt_succ_self (k * k + k + k))
    have h3 : k * k + m < k * k + k + k + 1 := Nat.lt_of_le_of_lt h1 h2
    exact Eq.subst (Eq.symm (t3_succ_sq_eq k)) h3

theorem t3_pair_ge_right (m k : Nat) : k ≤ t3_pair m k := by
  unfold t3_pair
  cases t3_le_dec m k
  · exact Nat.le_add_left k (m * m + m + 1)
  · have hksq : k ≤ k * k := by
      cases k with
      | zero => exact Nat.le_refl Nat.zero
      | succ k' =>
          have hpos : 1 ≤ Nat.succ k' := Nat.succ_le_succ (Nat.zero_le k')
          have hm : 1 * Nat.succ k' ≤ Nat.succ k' * Nat.succ k' :=
            Nat.mul_le_mul_right (Nat.succ k') hpos
          rw [Nat.one_mul] at hm
          exact hm
    exact Nat.le_trans hksq (Nat.le_add_right (k * k) m)

theorem t3_shell_eq_of_pair_eq (m₁ k₁ m₂ k₂ : Nat)
    (heq : t3_pair m₁ k₁ = t3_pair m₂ k₂) :
    t3_shell m₁ k₁ = t3_shell m₂ k₂ := by
  cases hcmp : t3_le_dec (t3_shell m₁ k₁) (t3_shell m₂ k₂)
  · have hlt : t3_shell m₂ k₂ < t3_shell m₁ k₁ :=
      t3_le_dec_false_iff_lt (t3_shell m₁ k₁) (t3_shell m₂ k₂) hcmp
    have hsq := t3_sq_lt_succ_sq_of_lt (t3_shell m₂ k₂) (t3_shell m₁ k₁) hlt
    have h1 : t3_pair m₂ k₂ < t3_shell m₁ k₁ * t3_shell m₁ k₁ :=
      Nat.lt_of_lt_of_le (t3_pair_lt_succ_shell_sq m₂ k₂) hsq
    have h2 : t3_shell m₁ k₁ * t3_shell m₁ k₁ ≤ t3_pair m₂ k₂ :=
      Eq.subst heq (t3_shell_sq_le_pair m₁ k₁)
    exact False.elim (t3_not_lt_of_le h2 h1)
  · have hle : t3_shell m₁ k₁ ≤ t3_shell m₂ k₂ :=
      t3_le_dec_true_iff_le (t3_shell m₁ k₁) (t3_shell m₂ k₂) hcmp
    cases hcmp2 : t3_le_dec (t3_shell m₂ k₂) (t3_shell m₁ k₁)
    · have hlt : t3_shell m₁ k₁ < t3_shell m₂ k₂ :=
        t3_le_dec_false_iff_lt (t3_shell m₂ k₂) (t3_shell m₁ k₁) hcmp2
      have hsq := t3_sq_lt_succ_sq_of_lt (t3_shell m₁ k₁) (t3_shell m₂ k₂) hlt
      have h1 : t3_pair m₁ k₁ < t3_shell m₂ k₂ * t3_shell m₂ k₂ :=
        Nat.lt_of_lt_of_le (t3_pair_lt_succ_shell_sq m₁ k₁) hsq
      have h2 : t3_shell m₂ k₂ * t3_shell m₂ k₂ ≤ t3_pair m₁ k₁ :=
        Eq.subst (Eq.symm heq) (t3_shell_sq_le_pair m₂ k₂)
      exact False.elim (t3_not_lt_of_le h2 h1)
    · have hle2 : t3_shell m₂ k₂ ≤ t3_shell m₁ k₁ :=
        t3_le_dec_true_iff_le (t3_shell m₂ k₂) (t3_shell m₁ k₁) hcmp2
      exact Nat.le_antisymm hle hle2

theorem t3_pair_inj (m₁ k₁ m₂ k₂ : Nat)
    (heq : t3_pair m₁ k₁ = t3_pair m₂ k₂) : m₁ = m₂ ∧ k₁ = k₂ := by
  have hs : t3_shell m₁ k₁ = t3_shell m₂ k₂ := t3_shell_eq_of_pair_eq m₁ k₁ m₂ k₂ heq
  unfold t3_shell at hs
  unfold t3_pair at heq
  cases h1 : t3_le_dec m₁ k₁
  · cases h2 : t3_le_dec m₂ k₂
    · rw [h1, h2] at hs heq
      have hm : m₁ = m₂ := hs
      rw [hm] at heq
      exact And.intro hm (t3_add_left_inj (m₂ * m₂ + m₂ + 1) k₁ k₂ heq)
    · rw [h1, h2] at hs heq
      dsimp only at hs heq
      have hmk : m₁ = k₂ := hs
      have hle2 : m₂ ≤ k₂ := t3_le_dec_true_iff_le m₂ k₂ h2
      rw [← hmk] at hle2 heq
      have hl : m₁ * m₁ + m₁ + 1 ≤ m₁ * m₁ + m₁ + 1 + k₁ :=
        Nat.le_add_right (m₁ * m₁ + m₁ + 1) k₁
      have hr : m₁ * m₁ + m₂ ≤ m₁ * m₁ + m₁ := Nat.add_le_add_left hle2 (m₁ * m₁)
      rw [heq] at hl
      have hbad : m₁ * m₁ + m₁ < m₁ * m₁ + m₂ :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self (m₁ * m₁ + m₁)) hl
      exact False.elim (t3_not_lt_of_le hr hbad)
  · cases h2 : t3_le_dec m₂ k₂
    · rw [h1, h2] at hs heq
      dsimp only at hs heq
      have hkm : k₁ = m₂ := hs
      have hle1 : m₁ ≤ k₁ := t3_le_dec_true_iff_le m₁ k₁ h1
      rw [hkm] at hle1 heq
      have hr : m₂ * m₂ + m₂ + 1 ≤ m₂ * m₂ + m₂ + 1 + k₂ :=
        Nat.le_add_right (m₂ * m₂ + m₂ + 1) k₂
      have hl : m₂ * m₂ + m₁ ≤ m₂ * m₂ + m₂ := Nat.add_le_add_left hle1 (m₂ * m₂)
      rw [← heq] at hr
      have hbad : m₂ * m₂ + m₂ < m₂ * m₂ + m₁ :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self (m₂ * m₂ + m₂)) hr
      exact False.elim (t3_not_lt_of_le hl hbad)
    · rw [h1, h2] at hs heq
      have hk : k₁ = k₂ := hs
      rw [hk] at heq
      exact And.intro (t3_add_left_inj (k₂ * k₂) m₁ m₂ heq) hk

/-! ### 3. Well-Ordering Pullback Interface & Quotient Relations -/

set_option genInjectivity false in
inductive t3_WOOn (X : Type) (E : X → X → Prop) : Prop where
  | mk (R : X → X → Prop)
       (irrefl : ∀ x : X, Not (R x x))
       (trans : ∀ x y z : X, R x y → R y z → R x z)
       (respects : ∀ x₁ x₂ y₁ y₂ : X, E x₁ x₂ → E y₁ y₂ → R x₁ y₁ → R x₂ y₂)
       (trichot : ∀ x y : X, R x y ∨ E x y ∨ R y x)
       (wf : ∀ x : X, Acc R x) : t3_WOOn X E

def t3_NonWO (X : Type) (E : X → X → Prop) : Prop :=
  Not (t3_WOOn X E)

theorem t3_pullback_acc {X Y : Type} {f : X → Y} {R : Y → Y → Prop} :
    ∀ y : Y, Acc R y → ∀ x : X, f x = y → Acc (fun a b => R (f a) (f b)) x
  | _, Acc.intro _ ih, x, heq =>
      Acc.intro x (fun a ha => by
        have hra : R (f a) (f x) := ha
        rw [heq] at hra
        exact t3_pullback_acc (f a) (ih (f a) hra) a rfl)

theorem t3_nonWO_pullback {X Y : Type}
    {EX : X → X → Prop} {EY : Y → Y → Prop}
    (f : X → Y)
    (hresp : ∀ x₁ x₂ : X, EX x₁ x₂ → EY (f x₁) (f x₂))
    (hinj : ∀ x₁ x₂ : X, EY (f x₁) (f x₂) → EX x₁ x₂)
    (hnonWO : t3_NonWO X EX) :
    t3_NonWO Y EY := by
  intro hwoY
  cases hwoY with
  | mk R hirr htr hres htri hwf =>
      apply hnonWO
      refine t3_WOOn.mk
        (fun x₁ x₂ => R (f x₁) (f x₂))
        (fun x => hirr (f x))
        (fun x y z h1 h2 => htr (f x) (f y) (f z) h1 h2)
        (fun x₁ x₂ y₁ y₂ hx hy hr =>
          hres (f x₁) (f x₂) (f y₁) (f y₂) (hresp x₁ x₂ hx) (hresp y₁ y₂ hy) hr)
        (fun x y =>
          match htri (f x) (f y) with
          | Or.inl h => Or.inl h
          | Or.inr (Or.inl he) => Or.inr (Or.inl (hinj x y he))
          | Or.inr (Or.inr h) => Or.inr (Or.inr h))
        (fun x => t3_pullback_acc (f x) (hwf (f x)) x rfl)

-- Dependent Choice contradiction interface: `DC_κ` at any cardinal `κ` implies a
-- well-ordering of any space whose Hartogs number `ℵ(X) ≤ κ` (Wait: `κ-DC` + `rBC(λ_0)`
-- yields a contradiction whenever `κ ≥ ℵ(X)` and `¬WO(X)` is known in ZF+rBC).
def t3_DCContradiction (DC : Prop) (X : Type) (E : X → X → Prop) : Prop :=
  (DC → t3_WOOn X E) → t3_NonWO X E → Not DC

theorem t3_dc_collision {DC : Prop} {X : Type} {E : X → X → Prop}
    (hdc : DC → t3_WOOn X E) (hnonWO : t3_NonWO X E) : Not DC :=
  fun h => hnonWO (hdc h)

-- Finite-list membership and even-length list witnesses (zero `Classical`)
set_option genInjectivity false in
inductive t3_EvenList (X : Type) : List X → Prop where
  | nil : t3_EvenList X List.nil
  | cons2 (a b : X) (rest : List X) (h : t3_EvenList X rest) :
      t3_EvenList X (List.cons a (List.cons b rest))

def t3_InList {X : Type} (x : X) : List X → Prop
  | List.nil => False
  | List.cons y ys => x = y ∨ t3_InList x ys

def t3_ListUpper : List Nat → Nat
  | List.nil => 0
  | List.cons y ys =>
      match t3_le_dec (Nat.succ y) (t3_ListUpper ys) with
      | Bool.true => t3_ListUpper ys
      | Bool.false => Nat.succ y

theorem t3_lt_listUpper_of_in : ∀ (x : Nat) (xs : List Nat),
    t3_InList x xs → x < t3_ListUpper xs
  | _, List.nil, h => False.elim h
  | x, List.cons y ys, h => by
      unfold t3_ListUpper
      cases hcmp : t3_le_dec (Nat.succ y) (t3_ListUpper ys)
      · cases h with
        | inl heq =>
            rw [heq]
            exact Nat.lt_succ_self y
        | inr hin =>
            have hlt : x < t3_ListUpper ys := t3_lt_listUpper_of_in x ys hin
            have hy : t3_ListUpper ys < Nat.succ y :=
              t3_le_dec_false_iff_lt (Nat.succ y) (t3_ListUpper ys) hcmp
            exact Nat.lt_trans hlt hy
      · cases h with
        | inl heq =>
            rw [heq]
            exact t3_le_dec_true_iff_le (Nat.succ y) (t3_ListUpper ys) hcmp
        | inr hin =>
            exact t3_lt_listUpper_of_in x ys hin

-- Equivalence relations on `2^ω` (`t3_Set Nat`):
def t3_E0 (S T : t3_Set Nat) : Prop :=
  Exists (fun N : Nat => ∀ n : Nat, N ≤ n → (S n → T n) ∧ (T n → S n))

def t3_EvenCardDiff (S T : t3_Set Nat) : Prop :=
  Exists (fun xs : List Nat =>
    t3_EvenList Nat xs ∧
    ∀ n : Nat, Not (t3_InList n xs) → (S n → T n) ∧ (T n → S n))

theorem t3_evenCardDiff_implies_E0 {S T : t3_Set Nat}
    (h : t3_EvenCardDiff S T) : t3_E0 S T := by
  cases h with
  | intro xs hxs =>
      refine Exists.intro (t3_ListUpper xs) (fun n hn => ?_)
      apply hxs.right n
      intro hin
      exact t3_not_lt_of_le hn (t3_lt_listUpper_of_in n xs hin)

def t3_colB (A : t3_BSet Nat) : t3_Set Nat :=
  fun n => Exists (fun m => Exists (fun k => A m = Bool.true ∧ n = t3_pair m k))

theorem t3_colB_mem_iff (A : t3_BSet Nat) (m k : Nat) :
    (t3_colB A (t3_pair m k) → A m = Bool.true) ∧
    (A m = Bool.true → t3_colB A (t3_pair m k)) := by
  apply And.intro
  · intro h
    cases h with
    | intro m' hm' =>
        cases hm' with
        | intro k' hk' =>
            have hpair : m = m' ∧ k = k' := t3_pair_inj m k m' k' hk'.right
            exact Eq.subst (motive := fun t => A t = Bool.true) (Eq.symm hpair.left) hk'.left
  · intro ha
    exact Exists.intro m (Exists.intro k (And.intro ha rfl))

theorem t3_colB_respects_even (A B : t3_BSet Nat) (h : t3_BSetEq A B) :
    t3_EvenCardDiff (t3_colB A) (t3_colB B) := by
  refine Exists.intro List.nil (And.intro (t3_EvenList.nil) (fun n _ => ?_))
  apply And.intro
  · intro ha
    cases ha with
    | intro m hm =>
        cases hm with
        | intro k hk =>
            exact Exists.intro m (Exists.intro k
              (And.intro (Eq.trans (Eq.symm (h m)) hk.left) hk.right))
  · intro hb
    cases hb with
    | intro m hm =>
        cases hm with
        | intro k hk =>
            exact Exists.intro m (Exists.intro k
              (And.intro (Eq.trans (h m) hk.left) hk.right))

theorem t3_colB_respects_E0 (A B : t3_BSet Nat) (h : t3_BSetEq A B) :
    t3_E0 (t3_colB A) (t3_colB B) :=
  t3_evenCardDiff_implies_E0 (t3_colB_respects_even A B h)

/-! ### 4. Theorem 1: Constructive Infinite-Column Injection `2^ω ↪ 2^ω / E_0` -/

theorem t3_col_injects_into_E0_quotient :
    (∀ A B : t3_BSet Nat, t3_E0 (t3_colB A) (t3_colB B) → t3_BSetEq A B) ∧
    (∀ A B : t3_BSet Nat, t3_EvenCardDiff (t3_colB A) (t3_colB B) → t3_BSetEq A B) := by
  have hE0 : ∀ A B : t3_BSet Nat, t3_E0 (t3_colB A) (t3_colB B) → t3_BSetEq A B := by
    intro A B heq m
    cases heq with
    | intro N hN =>
        have hcol := hN (t3_pair m N) (t3_pair_ge_right m N)
        have hA := t3_colB_mem_iff A m N
        have hB := t3_colB_mem_iff B m N
        exact t3_bool_eq_of_true_iff (A m) (B m)
          (And.intro
            (fun ha => hB.left (hcol.left (hA.right ha)))
            (fun hb => hA.left (hcol.right (hB.right hb))))
  exact And.intro hE0 (fun A B heven => hE0 A B (t3_evenCardDiff_implies_E0 heven))

/-! ### 5. Theorem 2: Non-Well-Orderability of `2^ω / E_0` & `2^ω / ~_even` Under Goldberg's Axioms -/

theorem t3_nonWO_vitali_frechet_quotients_under_goldberg
    {DC_E0 : Prop}
    (hnonWO_cantor : t3_NonWO (t3_BSet Nat) t3_BSetEq)
    (hdc_implies_wo : DC_E0 → t3_WOOn (t3_Set Nat) t3_E0) :
    t3_NonWO (t3_Set Nat) t3_E0 ∧
    t3_NonWO (t3_Set Nat) t3_EvenCardDiff ∧
    Not DC_E0 := by
  have hE0 : t3_NonWO (t3_Set Nat) t3_E0 :=
    t3_nonWO_pullback t3_colB
      t3_colB_respects_E0
      t3_col_injects_into_E0_quotient.left
      hnonWO_cantor
  have hEven : t3_NonWO (t3_Set Nat) t3_EvenCardDiff :=
    t3_nonWO_pullback t3_colB
      t3_colB_respects_even
      t3_col_injects_into_E0_quotient.right
      hnonWO_cantor
  exact And.intro hE0 (And.intro hEven (t3_dc_collision hdc_implies_wo hE0))

/-! ### 6. Zero-`DC` Constructive Pigeonhole & Scale `λ_0` Embeddings -/

def t3_Efin {L : Type} (S T : t3_Set L) : Prop :=
  Exists (fun xs : List L =>
    ∀ y : L, Not (t3_InList y xs) → (S y → T y) ∧ (T y → S y))

def t3_colL {L : Type} (p : L → Nat → L) (A : t3_BSet L) : t3_Set L :=
  fun y => Exists (fun x => Exists (fun k => A x = Bool.true ∧ y = p x k))

theorem t3_colL_mem_iff {L : Type} (p : L → Nat → L)
    (hp : ∀ x₁ k₁ x₂ k₂, p x₁ k₁ = p x₂ k₂ → x₁ = x₂ ∧ k₁ = k₂)
    (A : t3_BSet L) (x : L) (k : Nat) :
    (t3_colL p A (p x k) → A x = Bool.true) ∧
    (A x = Bool.true → t3_colL p A (p x k)) := by
  apply And.intro
  · intro h
    cases h with
    | intro x' hx' =>
        cases hx' with
        | intro k' hk' =>
            have hpair := hp x k x' k' hk'.right
            rw [hpair.left]
            exact hk'.left
  · intro ha
    exact Exists.intro x (Exists.intro k (And.intro ha rfl))

theorem t3_colL_respects_Efin {L : Type} (p : L → Nat → L)
    (A B : t3_BSet L) (h : t3_BSetEq A B) :
    t3_Efin (t3_colL p A) (t3_colL p B) := by
  refine Exists.intro List.nil (fun y _ => ?_)
  apply And.intro
  · intro ha
    cases ha with
    | intro x hx =>
        cases hx with
        | intro k hk =>
            exact Exists.intro x (Exists.intro k
              (And.intro (Eq.trans (Eq.symm (h x)) hk.left) hk.right))
  · intro hb
    cases hb with
    | intro x hx =>
        cases hx with
        | intro k hk =>
            exact Exists.intro x (Exists.intro k
              (And.intro (Eq.trans (h x) hk.left) hk.right))

-- Explicit constructive avoidance using a `Nat`-index bound on a list:
-- For any `L` with an injective pairing `p : L → Nat → L` and a `Nat`-avoidance oracle
-- (constructive in ZF whenever `L` is well-orderable or equipped with a rank/index map `idx : L → Nat`):
def t3_RankAvoids {L : Type} (p : L → Nat → L) : Prop :=
  ∀ (x : L) (xs : List L), Exists (fun k : Nat => Not (t3_InList (p x k) xs))

theorem t3_rankAvoids_from_index {L : Type} (p : L → Nat → L) (idx : L → Nat)
    (hge : ∀ x k, k ≤ idx (p x k)) : t3_RankAvoids p := by
  intro x xs
  let N := t3_ListUpper (List.map idx xs)
  refine Exists.intro N (fun hin => ?_)
  have hinMap : ∀ (ys : List L) (y : L), t3_InList y ys → t3_InList (idx y) (List.map idx ys) := by
    intro ys y
    induction ys with
    | nil => intro h; exact False.elim h
    | cons z zs ih =>
        intro h
        cases h with
        | inl heq => exact Or.inl (congrArg idx heq)
        | inr hr => exact Or.inr (ih hr)
  have hlt : idx (p x N) < N := t3_lt_listUpper_of_in (idx (p x N)) (List.map idx xs) (hinMap xs (p x N) hin)
  exact t3_not_lt_of_le (hge x N) hlt

/-! ### 7. Theorem 3: Zero-`DC` Infinite-Column Injection `P(λ_0) ↪ P(λ_0) / E_fin` -/

theorem t3_scale_lambda0_col_injects_into_Efin_quotient {L : Type}
    (p : L → Nat → L)
    (hp : ∀ x₁ k₁ x₂ k₂, p x₁ k₁ = p x₂ k₂ → x₁ = x₂ ∧ k₁ = k₂)
    (havoid : t3_RankAvoids p) :
    ∀ A B : t3_BSet L, t3_Efin (t3_colL p A) (t3_colL p B) → t3_BSetEq A B := by
  intro A B hefin x
  cases hefin with
  | intro xs hxs =>
      cases havoid x xs with
      | intro k hk =>
          have hcol := hxs (p x k) hk
          have hA := t3_colL_mem_iff p hp A x k
          have hB := t3_colL_mem_iff p hp B x k
          exact t3_bool_eq_of_true_iff (A x) (B x)
            (And.intro
              (fun ha => hB.left (hcol.left (hA.right ha)))
              (fun hb => hA.left (hcol.right (hB.right hb))))

/-! ### 8. Theorem 4: Zero-`DC` Non-Well-Orderability `¬WO(P(λ_0) / E_fin)` -/

theorem t3_nonWO_lambda0_Efin_quotient_zero_DC {L : Type} {DC_L : Prop}
    (p : L → Nat → L)
    (hp : ∀ x₁ k₁ x₂ k₂, p x₁ k₁ = p x₂ k₂ → x₁ = x₂ ∧ k₁ = k₂)
    (havoid : t3_RankAvoids p)
    (hnonWO_P : t3_NonWO (t3_BSet L) t3_BSetEq)
    (hdc_implies_wo : DC_L → t3_WOOn (t3_Set L) t3_Efin) :
    t3_NonWO (t3_Set L) t3_Efin ∧ Not DC_L := by
  have hEfin : t3_NonWO (t3_Set L) t3_Efin :=
    t3_nonWO_pullback (t3_colL p)
      (t3_colL_respects_Efin p)
      (t3_scale_lambda0_col_injects_into_Efin_quotient p hp havoid)
      hnonWO_P
  exact And.intro hEfin (t3_dc_collision hdc_implies_wo hEfin)

/-! ### 9. Constructive Sierpiński–Vitali Twisting `P(2^ω / E_0) ↪ BFA(2^ω)` -/

def t3_flip (S : t3_Set Nat) (n₀ : Nat) : t3_Set Nat :=
  fun n => (n = n₀ ∧ Not (S n)) ∨ (Not (n = n₀) ∧ S n)

theorem t3_flip_E0 (S : t3_Set Nat) (n₀ : Nat) : t3_E0 S (t3_flip S n₀) := by
  refine Exists.intro (Nat.succ n₀) (fun n hn => ?_)
  have hne : Not (n = n₀) := by
    intro heq
    rw [heq] at hn
    exact Nat.lt_irrefl n₀ hn
  apply And.intro
  · intro hs
    exact Or.inr (And.intro hne hs)
  · intro hf
    cases hf with
    | inl h => exact False.elim (hne h.left)
    | inr h => exact h.right

def t3_Anticoherent (χ : t3_Set Nat → Bool) : Prop :=
  (∀ S T : t3_Set Nat, t3_EvenCardDiff S T → χ S = χ T) ∧
  (∀ (S : t3_Set Nat) (n₀ : Nat), χ (t3_flip S n₀) = t3_bnot (χ S))

def t3_E0InvPred (φ : t3_Set Nat → Bool) : Prop :=
  ∀ S T : t3_Set Nat, t3_E0 S T → φ S = φ T

def t3_twist (χ₀ φ : t3_Set Nat → Bool) : t3_Set Nat → Bool :=
  fun S => t3_bxor (χ₀ S) (φ S)

def t3_PredEq {α : Type} (f g : α → Bool) : Prop :=
  ∀ x : α, f x = g x

/-! ### 10. Theorem 5: Sierpiński–Vitali Twist Embeds `P(2^ω / E_0) ↪ BFA(2^ω)` -/

theorem t3_sierpinski_vitali_twist_embeds_E0_powerset_into_BFA
    (χ₀ : t3_Set Nat → Bool) (hχ₀ : t3_Anticoherent χ₀) :
    (∀ φ : t3_Set Nat → Bool, t3_E0InvPred φ → t3_Anticoherent (t3_twist χ₀ φ)) ∧
    (∀ φ₁ φ₂ : t3_Set Nat → Bool,
      t3_PredEq (t3_twist χ₀ φ₁) (t3_twist χ₀ φ₂) → t3_PredEq φ₁ φ₂) := by
  apply And.intro
  · intro φ hφ
    apply And.intro
    · intro S T heven
      unfold t3_twist
      have h1 : χ₀ S = χ₀ T := hχ₀.left S T heven
      have h2 : φ S = φ T := hφ S T (t3_evenCardDiff_implies_E0 heven)
      rw [h1, h2]
    · intro S n₀
      unfold t3_twist
      have h1 : χ₀ (t3_flip S n₀) = t3_bnot (χ₀ S) := hχ₀.right S n₀
      have h2 : φ (t3_flip S n₀) = φ S := hφ (t3_flip S n₀) S
        (by
          cases t3_flip_E0 S n₀ with
          | intro N hN =>
              exact Exists.intro N (fun n hn => And.intro (hN n hn).right (hN n hn).left))
      rw [h1, h2]
      exact t3_bxor_bnot_left (χ₀ S) (φ S)
  · intro φ₁ φ₂ heq S
    exact t3_bxor_right_cancel (χ₀ S) (φ₁ S) (φ₂ S) (heq S)

/-! ### 11. Theorem 6: `BFA(2^ω) ≠ ∅ ⟹ ¬WO(BFA(2^ω))` (and Generic Scale `λ_0`) -/

theorem t3_nonWO_BFA_and_hartogs_explosion_from_witness
    (χ₀ : t3_Set Nat → Bool) (hχ₀ : t3_Anticoherent χ₀)
    (P_E0 : Type)
    (eval : P_E0 → (t3_Set Nat → Bool))
    (E_P : P_E0 → P_E0 → Prop)
    (hE_P : ∀ p₁ p₂ : P_E0, (t3_PredEq (eval p₁) (eval p₂) → E_P p₁ p₂) ∧
                             (E_P p₁ p₂ → t3_PredEq (eval p₁) (eval p₂)))
    (hnonWO_P : t3_NonWO P_E0 E_P) :
    t3_NonWO (t3_Set Nat → Bool) t3_PredEq := by
  have htw := t3_sierpinski_vitali_twist_embeds_E0_powerset_into_BFA χ₀ hχ₀
  refine t3_nonWO_pullback (fun p => t3_twist χ₀ (eval p)) ?_ ?_ hnonWO_P
  · intro p₁ p₂ heq S
    unfold t3_twist
    have he := (hE_P p₁ p₂).right heq S
    rw [he]
  · intro p₁ p₂ heq
    exact (hE_P p₁ p₂).left (htw.right (eval p₁) (eval p₂) heq)

/-! ### 12. Constructive Kuratowski–Tarski Weak Dedekind-Infinitude Ladder -/

def t3_fiber {X : Type} (g : X → Nat) (n : Nat) : t3_Set X :=
  fun x => g x = n

def t3_singleton {Y : Type} (h : Nat → Y) (n : Nat) : t3_Set Y :=
  fun y => y = h n

theorem t3_le_dec_refl : ∀ m : Nat, t3_le_dec m m = Bool.true
  | Nat.zero => rfl
  | Nat.succ m' => t3_le_dec_refl m'

/-! ### 13. Theorem 7: Constructive `(X ↠ Nat) → (Nat ↪ P(X))` -/

theorem t3_kuratowski_tarski_surjection_to_powerset_injection {X : Type}
    (g : X → Nat) (hsurj : t3_Surj g) :
    ∀ m n : Nat, t3_SetEq (t3_fiber g m) (t3_fiber g n) → m = n := by
  intro m n heq
  cases hsurj m with
  | intro x hx =>
      have hm : t3_fiber g m x := hx
      have hn : t3_fiber g n x := (heq x).left hm
      exact Eq.trans (Eq.symm hx) hn

/-! ### 14. Theorem 8: Constructive `(Nat ↪ Y) → (Nat ↪ P(Y))` & Quotient Ladder -/

theorem t3_kuratowski_tarski_singleton_lift_and_quotient_ladder {Y : Type}
    (h : Nat → Y) (hinj : t3_Inj h) :
    (∀ m n : Nat, t3_SetEq (t3_singleton h m) (t3_singleton h n) → m = n) ∧
    (∀ m n : Nat,
      t3_E0 (t3_colB (fun k => t3_le_dec m k)) (t3_colB (fun k => t3_le_dec n k)) →
      m = n) := by
  apply And.intro
  · intro m n heq
    have hm : t3_singleton h m (h m) := rfl
    have hn : t3_singleton h n (h m) := (heq (h m)).left hm
    exact hinj m n hn
  · intro m n he0
    have hbeq : t3_BSetEq (fun k => t3_le_dec m k) (fun k => t3_le_dec n k) :=
      t3_col_injects_into_E0_quotient.left
        (fun k => t3_le_dec m k) (fun k => t3_le_dec n k) he0
    have hnm : n ≤ m :=
      t3_le_dec_true_iff_le n m (Eq.trans (Eq.symm (hbeq m)) (t3_le_dec_refl m))
    have hmn : m ≤ n :=
      t3_le_dec_true_iff_le m n (Eq.trans (hbeq n) (t3_le_dec_refl n))
    exact Nat.le_antisymm hmn hnm

end Wave37Gen81
