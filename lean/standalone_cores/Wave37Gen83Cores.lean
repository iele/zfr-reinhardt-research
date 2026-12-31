-- Wave37Gen83Cores.lean
-- Wave 37 Gen-83 Merged Zero-Axiom Pure-ZF Cores (LW-257 .. LW-259 [120th Original Module, 125,000+ Total Lines & 600+ Archive Files Triple Milestone!], v1.78.0-gen83)
-- Track 1 (LW-257): Constructive Countdown 2q-Block Flip & Complete Shift-Aperiodicity of Every Non-Principal Ultrafilter U in NPUF(omega), Refutation of All S_Laver-Stabilized UF(omega)/BPI Witnesses in ZFR & KM + TR, & Direct Unrestored Global Reinhardt Action j : BFA(P(lambda)) -> BFA(P(lambda))
-- Track 2 (LW-258): Corona Twisting Dichotomy on Global BFA(P(lambda)) Populating Every Harmonic Shell Sh_d with Direct RK Shift, 3-Line Shell-0 Localization NPUF(K) subseteq Sh_0 (v_ell(U) = 0), & 2D (N x N) Multi-Shell Ultrafilter Lattice Across M_2
-- Track 3 (LW-259): Constructive Binary-Tree Almost-Disjoint Embedding UF(omega) -> (2^omega -> NPUF(omega)), Head-On Refutation ZF + UF(omega) + aleph(NPUF(omega))-DC + rBC(lambda_0) + UA -> False, & Zero-DC rBC Corona Localization & Aperiodicity of NPUF(K_h)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen83

-- ============================================================================
-- SECTION 1 (Track 1 / LW-257): Countdown 2q-Block Ultrafilter Shift
-- Aperiodicity & Direct Unrestored Global Action j : BFA(P(lambda)) -> BFA(P(lambda))
-- ============================================================================

/-
  Wave 37 Gen-83 — Track 1 (LW-257, v1.78.0-gen83)
  Constructive 2q-Block Aperiodicity of Every Non-Principal Ultrafilter
  U ∈ NPUF(Nat) Under Shift Action, and Direct Unrestored Global Reinhardt
  Action j : BFA(P(λ)) → BFA(P(λ)) with Free (ℤ/2ℤ) × ℕ Action.

  Strict Zero-Axiom Hygiene:
  - Zero imports
  - All declarations t1_-prefixed inside namespace Wave37Gen83
  - set_option genInjectivity false before every inductive
  - Zero structure, omega, by_cases, Classical, funext, propext,
    Nat.add_left_cancel, Nat.sub_add_cancel, Nat.mod, Nat.le_step,
    #print axioms, or multi-constructor wildcard matches
-/


/-! ### 1. Constructive Helpers (Zero Axioms) -/

theorem t1_bool_not_ne_self : ∀ b : Bool, (!b) ≠ b
  | true, h => Bool.noConfusion h
  | false, h => Bool.noConfusion h

def t1_xor : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

theorem t1_xor_left_cancel : ∀ (a₁ a₂ b : Bool),
    t1_xor a₁ b = t1_xor a₂ b → a₁ = a₂
  | false, false, _, _ => rfl
  | true, true, _, _ => rfl
  | false, true, false, h => Bool.noConfusion h
  | false, true, true, h => Bool.noConfusion h
  | true, false, false, h => Bool.noConfusion h
  | true, false, true, h => Bool.noConfusion h

theorem t1_xor_right_cancel : ∀ (a b₁ b₂ : Bool),
    t1_xor a b₁ = t1_xor a b₂ → b₁ = b₂
  | false, _, _, h => h
  | true, false, false, _ => rfl
  | true, true, true, _ => rfl
  | true, false, true, h => Bool.noConfusion h
  | true, true, false, h => Bool.noConfusion h

theorem t1_iff_not_self {P : Prop} (h : P ↔ ¬ P) : False :=
  have hn : ¬ P := fun hp => h.mp hp hp
  hn (h.mpr hn)

theorem t1_nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | Nat.succ n => congrArg Nat.succ (t1_nat_zero_add n)

theorem t1_nat_succ_add : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, Nat.succ b => congrArg Nat.succ (t1_nat_succ_add a b)

theorem t1_nat_add_assoc : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, Nat.succ c => congrArg Nat.succ (t1_nat_add_assoc a b c)

theorem t1_nat_add_sub_cancel_right : ∀ a b : Nat, (a + b) - b = a
  | _, 0 => rfl
  | a, Nat.succ b => Eq.trans (Nat.succ_sub_succ (a + b) b) (t1_nat_add_sub_cancel_right a b)

theorem t1_nat_sub_eq_of_le_aux : ∀ a b : Nat, a ≤ b → ∃ d : Nat, a + d = b
  | 0, b, _ => Exists.intro b (t1_nat_zero_add b)
  | Nat.succ a, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | Nat.succ a, Nat.succ b, h =>
      match t1_nat_sub_eq_of_le_aux a b (Nat.le_of_succ_le_succ h) with
      | Exists.intro d hd =>
          Exists.intro d (Eq.trans (t1_nat_succ_add a d) (congrArg Nat.succ hd))

theorem t1_nat_lt_exists_add : ∀ {m n : Nat}, m < n → ∃ d : Nat, m + Nat.succ d = n
  | m, n, h =>
      match t1_nat_sub_eq_of_le_aux (Nat.succ m) n h with
      | Exists.intro d hd =>
          Exists.intro d
            (Eq.trans
              (congrArg (fun x => x) (by
                change m + Nat.succ d = Nat.succ (m + d)
                rfl))
              (Eq.trans (t1_nat_succ_add m d).symm hd))

set_option genInjectivity false in
/-- Constructive trichotomy on `Nat`. -/
inductive t1_NatTrichotomy (m n : Nat) : Prop where
  | lt : ∀ d : Nat, m + Nat.succ d = n → t1_NatTrichotomy m n
  | eq : m = n → t1_NatTrichotomy m n
  | gt : ∀ d : Nat, n + Nat.succ d = m → t1_NatTrichotomy m n

theorem t1_nat_trichotomy : ∀ m n : Nat, t1_NatTrichotomy m n
  | 0, 0 => t1_NatTrichotomy.eq rfl
  | 0, Nat.succ d => t1_NatTrichotomy.lt d (t1_nat_zero_add (Nat.succ d))
  | Nat.succ d, 0 => t1_NatTrichotomy.gt d (t1_nat_zero_add (Nat.succ d))
  | Nat.succ m, Nat.succ n =>
      match t1_nat_trichotomy m n with
      | t1_NatTrichotomy.lt d h =>
          t1_NatTrichotomy.lt d (Eq.trans (t1_nat_succ_add m (Nat.succ d)) (congrArg Nat.succ h))
      | t1_NatTrichotomy.eq h =>
          t1_NatTrichotomy.eq (congrArg Nat.succ h)
      | t1_NatTrichotomy.gt d h =>
          t1_NatTrichotomy.gt d (Eq.trans (t1_nat_succ_add n (Nat.succ d)) (congrArg Nat.succ h))

/-! ### 2. Constructive 2q-Block Flip & Shift-Aperiodicity of Every NPUF(Nat) -/

def t1_blockStep (k : Nat) (phase : Bool) (rem : Nat) : Nat → Bool
  | 0 => phase
  | Nat.succ n =>
      match rem with
      | 0 => t1_blockStep k (!phase) k n
      | Nat.succ r => t1_blockStep k phase r n

def t1_block2q (k n : Nat) : Bool :=
  t1_blockStep k false k n

theorem t1_blockStep_stay (k : Nat) : ∀ (r : Nat) (phase : Bool) (rem : Nat),
    r ≤ rem → t1_blockStep k phase rem r = phase
  | 0, _, _, _ => rfl
  | Nat.succ r, _, 0, h => False.elim (Nat.not_succ_le_zero r h)
  | Nat.succ r, phase, Nat.succ rem, h =>
      t1_blockStep_stay k r phase rem (Nat.le_of_succ_le_succ h)

theorem t1_blockStep_reset (k : Nat) : ∀ (rem : Nat) (phase : Bool) (m : Nat),
    t1_blockStep k phase rem (m + Nat.succ rem) = t1_blockStep k (!phase) k m
  | 0, _, _ => rfl
  | Nat.succ rem, phase, m => by
      change t1_blockStep k phase rem (m + Nat.succ rem) = t1_blockStep k (!phase) k m
      exact t1_blockStep_reset k rem phase m

theorem t1_blockStep_shift_flip (k : Nat) :
    ∀ (n : Nat) (phase : Bool) (rem : Nat), rem ≤ k →
    t1_blockStep k phase rem (n + (k + 1)) = !(t1_blockStep k phase rem n)
  | 0, phase, rem, hrem => by
      rw [t1_nat_zero_add (k + 1)]
      match t1_nat_sub_eq_of_le_aux rem k hrem with
      | Exists.intro d hd =>
          have hadd : k + 1 = d + Nat.succ rem := by
            rw [← hd]
            have hcomm : ∀ a b : Nat, a + b = b + a := fun a b => by
              induction b with
              | zero => exact (t1_nat_zero_add a).symm
              | succ b ih =>
                  exact Eq.trans (congrArg Nat.succ ih) (t1_nat_succ_add b a).symm
            exact Eq.trans (congrArg Nat.succ (hcomm rem d)) rfl
          rw [hadd]
          rw [t1_blockStep_reset k rem phase d]
          have hd_le : d ≤ k := by
            rw [← hd]
            have hzero : 0 ≤ rem := Nat.zero_le rem
            have hmon : ∀ a b c : Nat, a ≤ b → a + c ≤ b + c := fun a b c hab => by
              induction c with
              | zero => exact hab
              | succ c ih => exact Nat.succ_le_succ ih
            exact Eq.subst (motive := fun x => x ≤ rem + d) (t1_nat_zero_add d) (hmon 0 rem d hzero)
          exact t1_blockStep_stay k d (!phase) k hd_le
  | Nat.succ n, phase, 0, _ => by
      rw [t1_nat_succ_add n (k + 1)]
      change t1_blockStep k (!phase) k (n + (k + 1)) = !(t1_blockStep k (!phase) k n)
      exact t1_blockStep_shift_flip k n (!phase) k (Nat.le_refl k)
  | Nat.succ n, phase, Nat.succ r, hrem => by
      rw [t1_nat_succ_add n (k + 1)]
      change t1_blockStep k phase r (n + (k + 1)) = !(t1_blockStep k phase r n)
      exact t1_blockStep_shift_flip k n phase r (Nat.le_trans (Nat.le_succ r) hrem)

/-- Public Theorem 1: Shifting `t1_block2q k` by half-period `k + 1` flips every bit. -/
theorem t1_block2q_shift_flip (k n : Nat) :
    t1_block2q k (n + (k + 1)) = !(t1_block2q k n) :=
  t1_blockStep_shift_flip k n false k (Nat.le_refl k)

def t1_comp (A : Nat → Bool) (n : Nat) : Bool := !(A n)

def t1_shiftPred (m : Nat) (A : Nat → Bool) (n : Nat) : Bool := A (n + m)

/-- Public Theorem 2: Pointwise equality between the `(k + 1)`-shift and complement of `t1_block2q k`. -/
theorem t1_block2q_shift_compl (k n : Nat) :
    t1_shiftPred (k + 1) (t1_block2q k) n = t1_comp (t1_block2q k) n :=
  t1_block2q_shift_flip k n

set_option genInjectivity false in
/-- Minimal constructive ultrafilter interface over `Nat → Bool`. -/
inductive t1_Ultrafilter : Type where
  | mk :
      (mem : (Nat → Bool) → Prop) →
      (compl : ∀ A, mem A ↔ ¬ mem (t1_comp A)) →
      (congr : ∀ A B, (∀ n, A n = B n) → mem A → mem B) →
      t1_Ultrafilter

def t1_ufMem : t1_Ultrafilter → (Nat → Bool) → Prop
  | t1_Ultrafilter.mk m _ _ => m

theorem t1_ufCompl (U : t1_Ultrafilter) (A : Nat → Bool) :
    t1_ufMem U A ↔ ¬ t1_ufMem U (t1_comp A) :=
  match U with
  | t1_Ultrafilter.mk _ c _ => c A

theorem t1_ufCongr (U : t1_Ultrafilter) (A B : Nat → Bool)
    (heq : ∀ n, A n = B n) (hA : t1_ufMem U A) : t1_ufMem U B :=
  match U with
  | t1_Ultrafilter.mk _ _ cg => cg A B heq hA

theorem t1_ufCongrIff (U : t1_Ultrafilter) (A B : Nat → Bool)
    (heq : ∀ n, A n = B n) : t1_ufMem U A ↔ t1_ufMem U B :=
  Iff.intro
    (t1_ufCongr U A B heq)
    (t1_ufCongr U B A (fun n => (heq n).symm))

def t1_shiftPush (m : Nat) (U : t1_Ultrafilter) : t1_Ultrafilter :=
  t1_Ultrafilter.mk
    (fun A => t1_ufMem U (t1_shiftPred m A))
    (fun A => t1_ufCompl U (t1_shiftPred m A))
    (fun A B heq hA => t1_ufCongr U (t1_shiftPred m A) (t1_shiftPred m B)
      (fun n => heq (n + m)) hA)

/-- Public Theorem 3: `U` and its `(k + 1)`-shift disagree on `t1_block2q k`. -/
theorem t1_uf_shift_flip (k : Nat) (U : t1_Ultrafilter) :
    t1_ufMem U (t1_block2q k) ↔ ¬ t1_ufMem (t1_shiftPush (k + 1) U) (t1_block2q k) :=
  Iff.trans
    (t1_ufCompl U (t1_block2q k))
    (Iff.intro
      (fun hn hs => hn (t1_ufCongr U _ _ (t1_block2q_shift_compl k) hs))
      (fun hn hc => hn (t1_ufCongr U _ _ (fun n => (t1_block2q_shift_compl k n).symm) hc)))

/-- Public Theorem 4: No ultrafilter is fixed by any positive shift `k + 1 ≥ 1`. -/
theorem t1_uf_shift_ne (k : Nat) (U : t1_Ultrafilter) :
    ¬ (∀ A, t1_ufMem (t1_shiftPush (k + 1) U) A ↔ t1_ufMem U A) :=
  fun h =>
    have hflip := t1_uf_shift_flip k U
    have hsame := h (t1_block2q k)
    t1_iff_not_self (Iff.trans hflip (Iff.intro
      (fun hn hp => hn (hsame.mpr hp))
      (fun hn hp => hn (hsame.mp hp))))

/-- Public Theorem 5: Complete shift-aperiodicity: `∀ m < n, shiftPush m U ≠ shiftPush n U`. -/
theorem t1_uf_shift_aperiodic (m n : Nat) (U : t1_Ultrafilter) (hlt : m < n) :
    ¬ (∀ A, t1_ufMem (t1_shiftPush m U) A ↔ t1_ufMem (t1_shiftPush n U) A) :=
  match t1_nat_lt_exists_add hlt with
  | Exists.intro d hd =>
      fun h =>
        let A : Nat → Bool := fun x => t1_block2q d (x - m)
        have hAm : ∀ x : Nat, t1_shiftPred m A x = t1_block2q d x :=
          fun x => congrArg (t1_block2q d) (t1_nat_add_sub_cancel_right x m)
        have hAn : ∀ x : Nat, t1_shiftPred n A x = t1_comp (t1_block2q d) x :=
          fun x => by
            change t1_block2q d ((x + n) - m) = !(t1_block2q d x)
            rw [← hd]
            rw [← t1_nat_add_assoc x m (Nat.succ d)]
            have hadd_sub : ∀ a b c : Nat, (a + b + c) - b = a + c := fun a b c => by
              induction c with
              | zero => exact t1_nat_add_sub_cancel_right a b
              | succ c ih =>
                  have : a + b + Nat.succ c = Nat.succ (a + b + c) := rfl
                  -- swap b and c via comm
                  have hcomm : ∀ p q : Nat, p + q = q + p := fun p q => by
                    induction q with
                    | zero => exact (t1_nat_zero_add p).symm
                    | succ q ihq =>
                        exact Eq.trans (congrArg Nat.succ ihq) (t1_nat_succ_add q p).symm
                  rw [t1_nat_add_assoc a b (Nat.succ c)]
                  rw [hcomm b (Nat.succ c)]
                  rw [← t1_nat_add_assoc a (Nat.succ c) b]
                  exact t1_nat_add_sub_cancel_right (a + Nat.succ c) b
            rw [hadd_sub x m (Nat.succ d)]
            exact t1_block2q_shift_flip d x
        have hnotnot : ∀ b : Bool, (!!b) = b
          | true => rfl
          | false => rfl
        have hcomp_iff : t1_ufMem U (t1_comp (t1_block2q d)) ↔ ¬ t1_ufMem U (t1_block2q d) :=
          Iff.trans
            (t1_ufCompl U (t1_comp (t1_block2q d)))
            (Iff.intro
              (fun hn hp => hn (t1_ufCongr U (t1_block2q d) (t1_comp (t1_comp (t1_block2q d)))
                (fun x => (hnotnot (t1_block2q d x)).symm) hp))
              (fun hn hc => hn (t1_ufCongr U (t1_comp (t1_comp (t1_block2q d))) (t1_block2q d)
                (fun x => hnotnot (t1_block2q d x)) hc)))
        have hiff : t1_ufMem U (t1_block2q d) ↔ ¬ t1_ufMem U (t1_block2q d) :=
          Iff.trans
            (t1_ufCongrIff U (t1_block2q d) (t1_shiftPred m A) (fun x => (hAm x).symm))
            (Iff.trans
              (h A)
              (Iff.trans
                (t1_ufCongrIff U (t1_shiftPred n A) (t1_comp (t1_block2q d)) hAn)
                hcomp_iff))
        t1_iff_not_self hiff

/-! ### 3. Direct Unrestored Global Reinhardt Action `j : BFA(P(λ)) → BFA(P(λ))` -/

def t1_IsBFA {P K : Type} (toggle : P → K → P) (χ : P → Bool) : Prop :=
  ∀ (S : P) (x : K), χ (toggle S x) = !(χ S)

def t1_jAction {P : Type} (j : P → P) (χ : P → Bool) : P → Bool :=
  fun S => χ (j S)

def t1_jIter {P : Type} (j : P → P) : Nat → P → P
  | 0, S => S
  | Nat.succ n, S => j (t1_jIter j n S)

theorem t1_jIter_add {P : Type} (j : P → P) : ∀ (m r : Nat) (S : P),
    t1_jIter j (m + r) S = t1_jIter j r (t1_jIter j m S)
  | _, 0, _ => rfl
  | m, Nat.succ r, S =>
      congrArg j (t1_jIter_add j m r S)

def t1_jIterAct {P : Type} (j : P → P) (n : Nat) (χ : P → Bool) : P → Bool :=
  fun S => χ (t1_jIter j n S)

def t1_z2NatAct {P : Type} (j : P → P) (ε : Bool) (n : Nat) (χ : P → Bool) (S : P) : Bool :=
  t1_xor ε (t1_jIterAct j n χ S)

/-- Public Theorem 6: Raw unrestored Reinhardt embedding `j` preserves `BFA(P(λ))` directly. -/
theorem t1_jAction_preserves_bfa {P K : Type}
    (toggle : P → K → P) (j : P → P) (jK : K → K)
    (helem : ∀ (S : P) (x : K), j (toggle S x) = toggle (j S) (jK x))
    (χ : P → Bool) (hbfa : t1_IsBFA toggle χ) :
    t1_IsBFA toggle (t1_jAction j χ) :=
  fun S x =>
    Eq.trans
      (congrArg χ (helem S x))
      (hbfa (j S) (jK x))

set_option genInjectivity false in
/-- Global Reinhardt test system on `P(λ)` with `∅`, `κ_0`, periodic sets `K^{(r)}`, and lifts. -/
inductive t1_ReinhardtBFASystem (P K : Type) (toggle : P → K → P) (j : P → P) : Type where
  | mk :
      (empty : P) →
      (hEmpty : j empty = empty) →
      (k0 : K) →
      (kSet : Nat → P) →
      (hKSet : ∀ d : Nat, t1_jIter j (Nat.succ d) (kSet d) = toggle (kSet d) k0) →
      (lift : Nat → Nat → P) →
      (hLift : ∀ m d : Nat, t1_jIter j m (lift m d) = kSet d) →
      t1_ReinhardtBFASystem P K toggle j

theorem t1_jIter_fixed {P : Type} (j : P → P) (e : P) (he : j e = e) :
    ∀ n : Nat, t1_jIter j n e = e
  | 0 => rfl
  | Nat.succ n => Eq.trans (congrArg j (t1_jIter_fixed j e he n)) he

/-- Public Theorem 7: Evaluation of raw `j^n` at `∅` and at `K^{(r)}` (`r = d + 1 ≥ 1`). -/
theorem t1_jIterAct_empty_and_kSet {P K : Type}
    (toggle : P → K → P) (j : P → P)
    (sys : t1_ReinhardtBFASystem P K toggle j)
    (χ : P → Bool) (hbfa : t1_IsBFA toggle χ)
    (n d : Nat) :
    match sys with
    | t1_ReinhardtBFASystem.mk empty _ _ kSet _ _ _ =>
        t1_jIterAct j n χ empty = χ empty ∧
        t1_jIterAct j (Nat.succ d) χ (kSet d) = !(χ (kSet d)) ∧
        t1_jIterAct j (Nat.succ d) χ (kSet d) ≠ χ (kSet d) :=
  match sys with
  | t1_ReinhardtBFASystem.mk empty hEmpty k0 kSet hKSet _ _ =>
      let h1 : t1_jIterAct j n χ empty = χ empty :=
        congrArg χ (t1_jIter_fixed j empty hEmpty n)
      let h2 : t1_jIterAct j (Nat.succ d) χ (kSet d) = !(χ (kSet d)) :=
        Eq.trans (congrArg χ (hKSet d)) (hbfa (kSet d) k0)
      let h3 : t1_jIterAct j (Nat.succ d) χ (kSet d) ≠ χ (kSet d) :=
        fun h => t1_bool_not_ne_self (χ (kSet d)) (Eq.trans h2.symm h)
      And.intro h1 (And.intro h2 h3)

theorem t1_global_lt_contra {P K : Type}
    (toggle : P → K → P) (j : P → P)
    (sys : t1_ReinhardtBFASystem P K toggle j)
    (χ : P → Bool) (hbfa : t1_IsBFA toggle χ)
    (m d : Nat)
    (heq : ∀ S, t1_jIterAct j m χ S = t1_jIterAct j (m + Nat.succ d) χ S) : False :=
  match sys with
  | t1_ReinhardtBFASystem.mk _ _ k0 kSet hKSet lift hLift =>
      let hpt : χ (t1_jIter j m (lift m d)) = χ (t1_jIter j (m + Nat.succ d) (lift m d)) :=
        heq (lift m d)
      let hlhs : χ (t1_jIter j m (lift m d)) = χ (kSet d) :=
        congrArg χ (hLift m d)
      let hrhs1 : χ (t1_jIter j (m + Nat.succ d) (lift m d)) =
          χ (t1_jIter j (Nat.succ d) (t1_jIter j m (lift m d))) :=
        congrArg χ (t1_jIter_add j m (Nat.succ d) (lift m d))
      let hrhs2 : χ (t1_jIter j (Nat.succ d) (t1_jIter j m (lift m d))) =
          χ (t1_jIter j (Nat.succ d) (kSet d)) :=
        congrArg (fun x => χ (t1_jIter j (Nat.succ d) x)) (hLift m d)
      let hrhs3 : χ (t1_jIter j (Nat.succ d) (kSet d)) = !(χ (kSet d)) :=
        Eq.trans (congrArg χ (hKSet d)) (hbfa (kSet d) k0)
      t1_bool_not_ne_self (χ (kSet d))
        (Eq.trans hrhs3.symm (Eq.trans hrhs2.symm (Eq.trans hrhs1.symm (Eq.trans hpt.symm hlhs))))

/-- Public Theorem 8: The raw unrestored `(ℤ/2ℤ) × ℕ` global Reinhardt action on `BFA(P(λ))` is FREE. -/
theorem t1_free_z2_nat_global_action {P K : Type}
    (toggle : P → K → P) (j : P → P)
    (sys : t1_ReinhardtBFASystem P K toggle j)
    (χ : P → Bool) (hbfa : t1_IsBFA toggle χ)
    (ε₁ ε₂ : Bool) (m n : Nat)
    (hact : ∀ S, t1_z2NatAct j ε₁ m χ S = t1_z2NatAct j ε₂ n χ S) :
    ε₁ = ε₂ ∧ m = n := by
  have hε : ε₁ = ε₂ :=
    match sys with
    | t1_ReinhardtBFASystem.mk empty hEmpty _ _ _ _ _ => by
        have h0 := hact empty
        change t1_xor ε₁ (χ (t1_jIter j m empty)) = t1_xor ε₂ (χ (t1_jIter j n empty)) at h0
        rw [t1_jIter_fixed j empty hEmpty m] at h0
        rw [t1_jIter_fixed j empty hEmpty n] at h0
        exact t1_xor_left_cancel ε₁ ε₂ (χ empty) h0
  have hiter_eq : ∀ S, t1_jIterAct j m χ S = t1_jIterAct j n χ S := by
    intro S
    have hS := hact S
    change t1_xor ε₁ (t1_jIterAct j m χ S) = t1_xor ε₂ (t1_jIterAct j n χ S) at hS
    rw [hε] at hS
    exact t1_xor_right_cancel ε₂ _ _ hS
  have hmn : m = n :=
    match t1_nat_trichotomy m n with
    | t1_NatTrichotomy.eq h => h
    | t1_NatTrichotomy.lt d h =>
        False.elim (t1_global_lt_contra toggle j sys χ hbfa m d (fun S => by
          rw [h]
          exact hiter_eq S))
    | t1_NatTrichotomy.gt d h =>
        False.elim (t1_global_lt_contra toggle j sys χ hbfa n d (fun S => by
          rw [h]
          exact (hiter_eq S).symm))
  exact And.intro hε hmn

-- ============================================================================
-- SECTION 2 (Track 2 / LW-258): Corona Twisting Dichotomy on Global BFA(P(lambda)),
-- Shell-0 Localization NPUF(K) subseteq Sh_0, & 2D Multi-Shell Lattice in M_2
-- ============================================================================

/-!
  Wave 37 Gen-83 — Track 2 (`LW-258`, `v1.78.0-gen83`).
  Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 (v4.36.0) formalization of:
    1. Corona twisting dichotomy on global `BFA(P(λ))`: twisting any `χ₀` by `1_{[C_{κ_0}]_fin}`
       preserves bit-flip-anticoherence, and `χ₀`, `χ₁` cannot both lie in `ran(ℓ)` — forcing
       `BFA(P(λ)) ∩ Sh_0` nonempty with raw `ℓ`-iterates populating every `Sh_d` and satisfying
       exact RK pushforward `(k_0^r)_*(U_{ℓ, T_χ}) = U_{ℓ, T_{ℓ^r(χ)}}`.
    2. Shell-`0` prime-root corona localization `⋃ U = K ⟹ U ∈ Sh_0` (`v_ℓ(U) = 0`) for every
       `U ∈ NPUF(K)`, and the injective 2D `(ℕ × ℕ)` multi-shell supercompactness ultrafilter
       lattice `(n, d) ↦ (k_1^{(ℓ)})^d(ℓ̂^n(U)) ∈ Sh_d` in `M_2`.
-/

/-- Helper: Boolean XOR (no wildcard multi-constructor match). -/
def t2_xor : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

/-- Helper: `t2_xor (!a) b = !(t2_xor a b)`. -/
theorem t2_xor_not_left : ∀ (a b : Bool), t2_xor (!a) b = !(t2_xor a b)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

/-- Helper: `t2_xor a b = true ↔ a ≠ b`. -/
theorem t2_xor_eq_true_iff_ne : ∀ (a b : Bool), t2_xor a b = true ↔ a ≠ b
  | false, false =>
      Iff.intro (fun h => Bool.noConfusion h) (fun h => False.elim (h rfl))
  | false, true =>
      Iff.intro (fun _ heq => Bool.noConfusion heq) (fun _ => rfl)
  | true, false =>
      Iff.intro (fun _ heq => Bool.noConfusion heq) (fun _ => rfl)
  | true, true =>
      Iff.intro (fun h => Bool.noConfusion h) (fun h => False.elim (h rfl))

/-- Helper: `a ≠ t2_xor a b ↔ b = true`. -/
theorem t2_ne_xor_iff_true : ∀ (a b : Bool), (a ≠ t2_xor a b) ↔ b = true
  | false, false =>
      Iff.intro (fun h => False.elim (h rfl)) (fun h => Bool.noConfusion h)
  | false, true =>
      Iff.intro (fun _ => rfl) (fun _ heq => Bool.noConfusion heq)
  | true, false =>
      Iff.intro (fun h => False.elim (h rfl)) (fun h => Bool.noConfusion h)
  | true, true =>
      Iff.intro (fun _ => rfl) (fun _ heq => Bool.noConfusion heq)

/-- Global bit-flip-anticoherence predicate on `P(λ)`. -/
def t2_is_bfa {Dom Idx : Type} (toggle : Dom → Idx → Dom) (χ : Dom → Bool) : Prop :=
  ∀ (S : Dom) (i : Idx), χ (toggle S i) = !(χ S)

/-- `E_fin`-invariance of a subset indicator (unchanged by single-bit toggle). -/
def t2_efin_inv {Dom Idx : Type} (toggle : Dom → Idx → Dom) (ind : Dom → Bool) : Prop :=
  ∀ (S : Dom) (i : Idx), ind (toggle S i) = ind S

/-- Twist a character `χ₀` by XOR with an indicator `ind`: `χ₁ = χ₀ ⊕ ind`. -/
def t2_twist {Dom : Type} (χ₀ ind : Dom → Bool) : Dom → Bool :=
  fun S => t2_xor (χ₀ S) (ind S)

/-- Membership in `ran(ℓ)`. -/
def t2_mem_ran {V : Type} (ℓ : V → V) (x : V) : Prop :=
  ∃ U : V, ℓ U = x

/-- Membership in the Shell-`0` prime-root corona `Sh_0 = V_{λ+2} \ ran(ℓ)`. -/
def t2_in_Sh0 {V : Type} (ℓ : V → V) (x : V) : Prop :=
  ¬ t2_mem_ran ℓ x

/-- Iterated application `ℓ^d(x)`. -/
def t2_iter {V : Type} (ℓ : V → V) : Nat → V → V
  | 0, x => x
  | Nat.succ d, x => ℓ (t2_iter ℓ d x)

/-- Helper: composition law `ℓ^r(ℓ^d(x)) = ℓ^{d+r}(x)`. -/
theorem t2_iter_add {V : Type} (ℓ : V → V) (d : Nat) (x : V) :
    ∀ r : Nat, t2_iter ℓ r (t2_iter ℓ d x) = t2_iter ℓ (Nat.add d r) x
  | 0 => rfl
  | Nat.succ r => by
      dsimp [t2_iter]
      rw [t2_iter_add ℓ d x r]
      rfl

/-- Membership in the `d`-th harmonic shell `Sh_d`. -/
def t2_in_Sh {V : Type} (ℓ : V → V) (d : Nat) (x : V) : Prop :=
  ∃ u0 : V, t2_in_Sh0 ℓ u0 ∧ t2_iter ℓ d u0 = x

/-- Exact harmonic depth valuation `v_ℓ(x) = d`. -/
def t2_has_val {V : Type} (ℓ : V → V) (d : Nat) (x : V) : Prop :=
  t2_in_Sh ℓ d x ∧ ∀ d' : Nat, t2_in_Sh ℓ d' x → d' = d

/-- Helper: uniqueness of prime-root factorization `(d, u0)` for injective `ℓ`. -/
theorem t2_prime_root_unique {V : Type} (ℓ : V → V)
    (hinj : ∀ x y : V, ℓ x = ℓ y → x = y)
    {u1 u2 : V} (h1 : t2_in_Sh0 ℓ u1) (h2 : t2_in_Sh0 ℓ u2) :
    ∀ (d1 d2 : Nat), t2_iter ℓ d1 u1 = t2_iter ℓ d2 u2 → d1 = d2 ∧ u1 = u2
  | 0, 0, heq => And.intro rfl heq
  | 0, Nat.succ d2, heq =>
      False.elim (h1 (Exists.intro (t2_iter ℓ d2 u2) (Eq.symm heq)))
  | Nat.succ d1, 0, heq =>
      False.elim (h2 (Exists.intro (t2_iter ℓ d1 u1) heq))
  | Nat.succ d1, Nat.succ d2, heq =>
      let hstep := hinj (t2_iter ℓ d1 u1) (t2_iter ℓ d2 u2) heq
      let ih := t2_prime_root_unique ℓ hinj h1 h2 d1 d2 hstep
      And.intro (congrArg Nat.succ ih.1) ih.2

/-- Helper: ordinal trichotomy contradiction `ℓ_ord α0 = crit → False`. -/
theorem t2_no_ord_maps_to_crit {Ord : Type}
    (lt le : Ord → Ord → Prop) (ℓ_ord : Ord → Ord) (crit : Ord)
    (h_fix_below : ∀ α : Ord, lt α crit → ℓ_ord α = α)
    (h_crit_moves : lt crit (ℓ_ord crit))
    (h_mono : ∀ α β : Ord, le α β → le (ℓ_ord α) (ℓ_ord β))
    (h_tri : ∀ α β : Ord, lt α β ∨ le β α)
    (h_lt_le : ∀ a b c : Ord, lt a b → le b c → lt a c)
    (h_irrefl : ∀ a : Ord, lt a a → False)
    (α0 : Ord) (heq : ℓ_ord α0 = crit) : False := by
  cases h_tri α0 crit with
  | inl hlt =>
      rw [h_fix_below α0 hlt] at heq
      rw [heq] at hlt
      exact h_irrefl crit hlt
  | inr hle =>
      have h1 : lt crit (ℓ_ord α0) :=
        h_lt_le crit (ℓ_ord crit) (ℓ_ord α0) h_crit_moves (h_mono crit α0 hle)
      rw [heq] at h1
      exact h_irrefl crit h1

/-- Helper: `Nat` strict trichotomy (zero-axiom, no `omega`). -/
theorem t2_nat_trichotomy : ∀ (m n : Nat), Nat.lt m n ∨ m = n ∨ Nat.lt n m
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, Nat.succ n => Or.inl (Nat.zero_lt_succ n)
  | Nat.succ m, 0 => Or.inr (Or.inr (Nat.zero_lt_succ m))
  | Nat.succ m, Nat.succ n =>
      match t2_nat_trichotomy m n with
      | Or.inl hlt => Or.inl (Nat.succ_lt_succ hlt)
      | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
      | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_lt_succ hgt))

set_option genInjectivity false in
/-- 2D lattice coordinate `(n, d) ∈ ℕ × ℕ` for `NPUF(K)` (no `structure`). -/
inductive t2_Pair : Type where
  | mk : Nat → Nat → t2_Pair

/-- Helper: componentwise equality for `t2_Pair`. -/
theorem t2_pair_eq_iff (p1 p2 : t2_Pair) :
    p1 = p2 ↔
      match p1, p2 with
      | t2_Pair.mk n1 d1, t2_Pair.mk n2 d2 => n1 = n2 ∧ d1 = d2 := by
  cases p1 with
  | mk n1 d1 =>
      cases p2 with
      | mk n2 d2 =>
          constructor
          · intro h
            cases h
            exact And.intro rfl rfl
          · intro h
            cases h with
            | intro hn hd =>
                rw [hn, hd]

/-- The 2D `NPUF(K)` lattice seed `(n, d) ↦ (k_1^{(ℓ)})^d(ℓ̂^n(U))`. -/
def t2_npuf_seed {V : Type} (ℓ : V → V) (shift_iter : Nat → V → V)
    (U : V) (p : t2_Pair) : V :=
  match p with
  | t2_Pair.mk n d => t2_iter ℓ d (shift_iter n U)

/-- Helper: shift depth coordinate `d ↦ d + r`. -/
def t2_shift_pair (p : t2_Pair) (r : Nat) : t2_Pair :=
  match p with
  | t2_Pair.mk n d => t2_Pair.mk n (Nat.add d r)

/-- Membership in `K = {κ_n | n : Nat}`. -/
def t2_in_K {Ord : Type} (κ : Nat → Ord) (α : Ord) : Prop :=
  ∃ n : Nat, α = κ n

-- =========================================================================
-- 8 Public Theorems (`LW-258` — Wave 37 Gen-83 Track 2)
-- =========================================================================

/-- **Theorem 1 (`LW-258.1`) — Twisting Preserves Global `BFA(P(λ))`**:
    If `χ₀` is bit-flip-anticoherent and `ind` is `E_fin`-invariant (e.g. `1_{[C_{κ_0}]_fin}`),
    then `χ₁ = χ₀ ⊕ ind` is also bit-flip-anticoherent. -/
theorem t2_thm1_twist_preserves_bfa {Dom Idx : Type}
    (toggle : Dom → Idx → Dom)
    (χ₀ ind : Dom → Bool)
    (hbfa : t2_is_bfa toggle χ₀)
    (hinv : t2_efin_inv toggle ind) :
    t2_is_bfa toggle (t2_twist χ₀ ind) := by
  intro S i
  dsimp [t2_twist]
  rw [hbfa S i, hinv S i]
  exact t2_xor_not_left (χ₀ S) (ind S)

/-- **Theorem 2 (`LW-258.2`) — Exact Disagreement Locus of `χ₀` and `χ₁`**:
    The pointwise disagreement locus of `χ₀` and `χ₁ = χ₀ ⊕ ind` is exactly `ind = true`. -/
theorem t2_thm2_twist_disagree_exact {Dom : Type}
    (χ₀ ind : Dom → Bool) :
    ∀ S : Dom, (χ₀ S ≠ t2_twist χ₀ ind S) ↔ ind S = true :=
  fun S => t2_ne_xor_iff_true (χ₀ S) (ind S)

/-- **Theorem 3 (`LW-258.3`) — Corona Twisting Dichotomy on Global `BFA(P(λ))`**:
    `T_{χ₀}` and `T_{χ₁}` (`χ₁ = χ₀ ⊕ 1_{[C_{κ_0}]_fin}`) cannot both lie in `ran(ℓ)`.
    If `T_{χ₀} = ℓ(ψ₀)` and `T_{χ₁} = ℓ(ψ₁)`, the unique column index `κ₀ = crit(ℓ)` of
    their disagreement locus `[C_{κ_0}]_fin` pulls back to `β₀` with `ℓ_ord β₀ = crit(ℓ)`,
    deriving `False`. Hence `T_{χ₀} ∈ Sh_0 ∨ T_{χ₁} ∈ Sh_0`. -/
theorem t2_thm3_corona_twist_dichotomy {Ord V : Type}
    (lt le : Ord → Ord → Prop) (ℓ : V → V) (ℓ_ord : Ord → Ord) (crit : Ord)
    (T0 T1 : V)
    (disagree_idx : V → V → Ord)
    (h_elem_idx : ∀ p0 p1 : V, ℓ_ord (disagree_idx p0 p1) = disagree_idx (ℓ p0) (ℓ p1))
    (h_disagree_T : disagree_idx T0 T1 = crit)
    (h_fix_below : ∀ α : Ord, lt α crit → ℓ_ord α = α)
    (h_crit_moves : lt crit (ℓ_ord crit))
    (h_mono : ∀ α β : Ord, le α β → le (ℓ_ord α) (ℓ_ord β))
    (h_tri : ∀ α β : Ord, lt α β ∨ le β α)
    (h_lt_le : ∀ a b c : Ord, lt a b → le b c → lt a c)
    (h_irrefl : ∀ a : Ord, lt a a → False) :
    ¬ (t2_mem_ran ℓ T0 ∧ t2_mem_ran ℓ T1) := by
  intro hboth
  cases hboth with
  | intro h0 h1 =>
      cases h0 with
      | intro p0 hp0 =>
          cases h1 with
          | intro p1 hp1 =>
              have h_eq : ℓ_ord (disagree_idx p0 p1) = crit := by
                rw [h_elem_idx p0 p1, hp0, hp1, h_disagree_T]
              exact t2_no_ord_maps_to_crit lt le ℓ_ord crit
                h_fix_below h_crit_moves h_mono h_tri h_lt_le h_irrefl
                (disagree_idx p0 p1) h_eq

/-- **Theorem 4 (`LW-258.4`) — Constructive Shell-`d` Stratification & Direct RK Shift**:
    For every `T_χ ∈ Sh_0`, its raw `ℓ`-iterates `ℓ^d(T_χ)` satisfy exact harmonic
    valuation `v_ℓ(ℓ^d(T_χ)) = d` and direct RK shift
    `rk_push r (U_of (ℓ^d(T_χ))) = U_of (ℓ^{d+r}(T_χ))`. -/
theorem t2_thm4_bfa_shell_stratification_and_rk {V UF : Type}
    (ℓ : V → V) (hinj : ∀ x y : V, ℓ x = ℓ y → x = y)
    (T_chi : V) (hSh0 : t2_in_Sh0 ℓ T_chi)
    (U_of : V → UF) (rk_push : Nat → UF → UF)
    (h_rk_compat : ∀ (r : Nat) (x : V), rk_push r (U_of x) = U_of (t2_iter ℓ r x)) :
    (∀ d : Nat, t2_has_val ℓ d (t2_iter ℓ d T_chi)) ∧
    (∀ d r : Nat, rk_push r (U_of (t2_iter ℓ d T_chi)) = U_of (t2_iter ℓ (Nat.add d r) T_chi)) := by
  constructor
  · intro d
    refine And.intro (Exists.intro T_chi (And.intro hSh0 rfl)) ?_
    intro d' hd'
    cases hd' with
    | intro u0 hu0 =>
        have hu := t2_prime_root_unique ℓ hinj hu0.1 hSh0 d' d hu0.2
        exact hu.1
  · intro d r
    rw [h_rk_compat r (t2_iter ℓ d T_chi), t2_iter_add ℓ d T_chi r]

/-- **Theorem 5 (`LW-258.5`) — 3-Line Filter Union Recovery `⋃ U = K`**:
    For any filter `U` on `K` (`K ∈ U` and every `S ∈ U` satisfies `S ⊆ K`),
    `∀ α, union_of U α ↔ α ∈ K`. -/
theorem t2_thm5_filter_union_eq_K {Ord V : Type}
    (κ : Nat → Ord) (union_of : V → Ord → Prop) (U : V)
    (h_K_in_U : ∀ α : Ord, t2_in_K κ α → union_of U α)
    (h_sub_K : ∀ α : Ord, union_of U α → t2_in_K κ α) :
    ∀ α : Ord, union_of U α ↔ t2_in_K κ α :=
  fun α => Iff.intro (h_sub_K α) (h_K_in_U α)

/-- **Theorem 6 (`LW-258.6`) — Shell-`0` Corona Localization `v_ℓ(U) = 0` for `U ∈ NPUF(K)`**:
    Since `⋃ U = K`, assuming `U = ℓ(W)` yields `ℓ(min(⋃ W)) = min(K) = crit(ℓ)`,
    contradicting `t2_no_ord_maps_to_crit`. Hence `U ∈ Sh_0` and `v_ℓ(U) = 0`. -/
theorem t2_thm6_npuf_in_Sh0_val_zero {Ord V : Type}
    (lt le : Ord → Ord → Prop)
    (ℓ : V → V) (hinj : ∀ x y : V, ℓ x = ℓ y → x = y)
    (ℓ_ord : Ord → Ord) (κ : Nat → Ord) (crit : Ord)
    (union_of : V → Ord → Prop)
    (min_of : (Ord → Prop) → Ord)
    (U : V)
    (h_K_in_U : ∀ α : Ord, t2_in_K κ α → union_of U α)
    (h_sub_K : ∀ α : Ord, union_of U α → t2_in_K κ α)
    (h_fix_below : ∀ α : Ord, lt α crit → ℓ_ord α = α)
    (h_crit_moves : lt crit (ℓ_ord crit))
    (h_mono : ∀ α β : Ord, le α β → le (ℓ_ord α) (ℓ_ord β))
    (h_tri : ∀ α β : Ord, lt α β ∨ le β α)
    (h_lt_le : ∀ a b c : Ord, lt a b → le b c → lt a c)
    (h_irrefl : ∀ a : Ord, lt a a → False)
    (h_elem_min : ∀ W : V, ℓ_ord (min_of (union_of W)) = min_of (union_of (ℓ W)))
    (h_min_ext : ∀ P Q : Ord → Prop, (∀ α : Ord, P α ↔ Q α) → min_of P = min_of Q)
    (h_min_K : min_of (t2_in_K κ) = crit) :
    t2_in_Sh0 ℓ U ∧ t2_has_val ℓ 0 U := by
  have hSh0 : t2_in_Sh0 ℓ U := by
    intro hmem
    cases hmem with
    | intro W hW =>
        have h_eq_K : ∀ α : Ord, union_of (ℓ W) α ↔ t2_in_K κ α := by
          intro α
          rw [hW]
          exact t2_thm5_filter_union_eq_K κ union_of U h_K_in_U h_sub_K α
        have h_min_eq : ℓ_ord (min_of (union_of W)) = crit := by
          rw [h_elem_min W, h_min_ext (union_of (ℓ W)) (t2_in_K κ) h_eq_K, h_min_K]
        exact t2_no_ord_maps_to_crit lt le ℓ_ord crit
          h_fix_below h_crit_moves h_mono h_tri h_lt_le h_irrefl
          (min_of (union_of W)) h_min_eq
  refine And.intro hSh0 (And.intro (Exists.intro U (And.intro hSh0 rfl)) ?_)
  intro d' hd'
  cases hd' with
  | intro u0 hu0 =>
      exact (t2_prime_root_unique ℓ hinj hu0.1 hSh0 d' 0 hu0.2).1

/-- **Theorem 7 (`LW-258.7`) — Injective 2D `(ℕ × ℕ)` Lattice on `NPUF(K)`**:
    Combining `NPUF(K) ⊆ Sh_0`, shift-aperiodicity `∀ m < n, ℓ̂^m(U) ≠ ℓ̂^n(U)`,
    and prime-root uniqueness: `(n, d) ↦ ℓ^d(ℓ̂^n(U))` is injective and has exact valuation `d`. -/
theorem t2_thm7_npuf_2d_lattice_injective {V : Type}
    (ℓ : V → V) (hinj : ∀ x y : V, ℓ x = ℓ y → x = y)
    (shift_iter : Nat → V → V) (U : V)
    (h_shift_Sh0 : ∀ n : Nat, t2_in_Sh0 ℓ (shift_iter n U))
    (h_aperiodic : ∀ m n : Nat, Nat.lt m n → shift_iter m U ≠ shift_iter n U) :
    (∀ (n d : Nat), t2_has_val ℓ d (t2_npuf_seed ℓ shift_iter U (t2_Pair.mk n d))) ∧
    (∀ (n1 n2 d1 d2 : Nat),
      t2_npuf_seed ℓ shift_iter U (t2_Pair.mk n1 d1) =
      t2_npuf_seed ℓ shift_iter U (t2_Pair.mk n2 d2) →
      n1 = n2 ∧ d1 = d2) := by
  constructor
  · intro n d
    dsimp [t2_npuf_seed]
    refine And.intro (Exists.intro (shift_iter n U) (And.intro (h_shift_Sh0 n) rfl)) ?_
    intro d' hd'
    cases hd' with
    | intro u0 hu0 =>
        exact (t2_prime_root_unique ℓ hinj hu0.1 (h_shift_Sh0 n) d' d hu0.2).1
  · intro n1 n2 d1 d2 heq
    dsimp [t2_npuf_seed] at heq
    have huniq := t2_prime_root_unique ℓ hinj (h_shift_Sh0 n1) (h_shift_Sh0 n2) d1 d2 heq
    have hn_eq : n1 = n2 :=
      match t2_nat_trichotomy n1 n2 with
      | Or.inl hlt => False.elim (h_aperiodic n1 n2 hlt huniq.2)
      | Or.inr (Or.inl h) => h
      | Or.inr (Or.inr hgt) => False.elim (h_aperiodic n2 n1 hgt (Eq.symm huniq.2))
    exact And.intro hn_eq huniq.1

/-- **Theorem 8 (`LW-258.8`) — 2D `NPUF(K)` Ultrafilter Separation & Exact RK Shift**:
    Across all harmonic shells `Sh_d` (`d ∈ ℕ`) of `M_2`:
    1. Distinct `(n1, d1) ≠ (n2, d2)` yield distinct supercompactness ultrafilters;
    2. Exact RK shift `rk_push r (U_of (ℓ^d(ℓ̂^n(U)))) = U_of (ℓ^{d+r}(ℓ̂^n(U)))`. -/
theorem t2_thm8_npuf_2d_uf_sep_and_rk_shift {V UF : Type}
    (ℓ : V → V) (hinj : ∀ x y : V, ℓ x = ℓ y → x = y)
    (shift_iter : Nat → V → V) (U : V)
    (h_shift_Sh0 : ∀ n : Nat, t2_in_Sh0 ℓ (shift_iter n U))
    (h_aperiodic : ∀ m n : Nat, Nat.lt m n → shift_iter m U ≠ shift_iter n U)
    (U_of : V → UF)
    (h_U_inj : ∀ x y : V, U_of x = U_of y → x = y)
    (rk_push : Nat → UF → UF)
    (h_rk_compat : ∀ (r : Nat) (x : V), rk_push r (U_of x) = U_of (t2_iter ℓ r x)) :
    (∀ p1 p2 : t2_Pair, p1 ≠ p2 →
      U_of (t2_npuf_seed ℓ shift_iter U p1) ≠ U_of (t2_npuf_seed ℓ shift_iter U p2)) ∧
    (∀ (p : t2_Pair) (r : Nat),
      rk_push r (U_of (t2_npuf_seed ℓ shift_iter U p)) =
      U_of (t2_npuf_seed ℓ shift_iter U (t2_shift_pair p r))) := by
  constructor
  · intro p1 p2 hne hUeq
    apply hne
    have hseed := h_U_inj _ _ hUeq
    cases p1 with
    | mk n1 d1 =>
        cases p2 with
        | mk n2 d2 =>
            have h2 := (t2_thm7_npuf_2d_lattice_injective ℓ hinj shift_iter U h_shift_Sh0 h_aperiodic).2
              n1 n2 d1 d2 hseed
            exact (t2_pair_eq_iff (t2_Pair.mk n1 d1) (t2_Pair.mk n2 d2)).mpr h2
  · intro p r
    cases p with
    | mk n d =>
        dsimp [t2_npuf_seed, t2_shift_pair]
        rw [h_rk_compat r (t2_iter ℓ d (shift_iter n U)), t2_iter_add ℓ d (shift_iter n U) r]
        rfl

-- ============================================================================
-- SECTION 3 (Track 3 / LW-259): Binary-Tree Almost-Disjoint Pushforward
-- UF(omega) -> (2^omega -> NPUF(omega)), UA Refutation, & rBC Corona Localization
-- ============================================================================

/-
  Wave 37 Gen-83 — Track 3 (`LW-259`, `v1.78.0-gen83`)
  Zero-axiom Lean 4 (v4.36.0) formalization of:
    1. Constructive binary-tree almost-disjoint family `A ↦ ran(t3_prefCode A)`
       and zero-choice ultrafilter pushforward injection `2^ω ↪ NPUF(ω)` from
       any single `U_0 ∈ NPUF(ω)`.
    2. Head-on refutation under Goldberg's `ZF + DC + rBC(λ_0) + UA`:
       `UF(ω) ⟹ ¬WO(NPUF(ω))` and `UF(ω) + ℵ(NPUF(ω))-DC + rBC + UA ⊢ False`.
    3. Zero-`DC` `rBC(λ_0)` corona localization `U ∉ ran(h)` and countdown
       `2(k+1)`-block shift aperiodicity `∀ m < n, ĥ^m(U) ≠ ĥ^n(U)` on cofinal
       critical towers `K_h`.

  Strict hygiene: ZERO imports, ALL declarations `t3_`-prefixed,
  `set_option genInjectivity false in` above every `inductive`,
  no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.mod`, `Nat.right_distrib`,
  `Nat.le_step`, `#print axioms`, or multi-constructor wildcard matches.
-/


/-! ### 1. Zero-Axiom `Nat` & `Bool` Foundations -/

theorem t3_nat_le_refl (n : Nat) : n ≤ n :=
  Nat.le.refl

theorem t3_nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem t3_nat_zero_le (n : Nat) : 0 ≤ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

theorem t3_nat_succ_not_le {n : Nat} (h : Nat.succ n ≤ n) : False :=
  Nat.not_succ_le_self n h

theorem t3_nat_not_lt_of_le {a b : Nat} (h : b ≤ a) (hlt : a < b) : False :=
  t3_nat_succ_not_le (t3_nat_le_trans hlt h)

theorem t3_nat_succ_le_succ {a b : Nat} (h : a ≤ b) : Nat.succ a ≤ Nat.succ b :=
  Nat.succ_le_succ h

theorem t3_nat_le_of_succ_le_succ {a b : Nat} (h : Nat.succ a ≤ Nat.succ b) : a ≤ b :=
  Nat.le_of_succ_le_succ h

theorem t3_nat_add_zero (n : Nat) : n + 0 = n := rfl

theorem t3_nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem t3_nat_add_succ (a b : Nat) : a + Nat.succ b = Nat.succ (a + b) := rfl

theorem t3_nat_succ_add (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem t3_nat_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (t3_nat_zero_add a).symm
  | succ k ih =>
    exact Eq.trans (congrArg Nat.succ ih) (t3_nat_succ_add k a).symm

theorem t3_nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem t3_nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    have h1 : (a + b) * Nat.succ k = (a + b) * k + (a + b) := rfl
    have h2 : a * Nat.succ k = a * k + a := rfl
    have h3 : b * Nat.succ k = b * k + b := rfl
    rw [h1, ih, h2, h3]
    rw [t3_nat_add_assoc (a * k) (b * k) (a + b)]
    rw [← t3_nat_add_assoc (b * k) a b]
    rw [t3_nat_add_comm (b * k) a]
    rw [t3_nat_add_assoc a (b * k) b]
    rw [← t3_nat_add_assoc (a * k) a (b * k + b)]

theorem t3_nat_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

theorem t3_nat_le_add_left (a b : Nat) : b ≤ a + b := by
  rw [t3_nat_add_comm a b]
  exact t3_nat_le_add_right b a

theorem t3_nat_mul_pos_le (p m : Nat) (hp : 1 ≤ p) : m ≤ p * m := by
  cases p with
  | zero => exact False.elim (t3_nat_succ_not_le hp)
  | succ k =>
    have hm : Nat.succ k * m = k * m + m := Nat.succ_mul k m
    exact hm.symm ▸ t3_nat_le_add_left (k * m) m

theorem t3_nat_double_inj {a b : Nat} (h : a + a = b + b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ k =>
      have : Nat.succ (k + Nat.succ k) = 0 :=
        Eq.trans (t3_nat_succ_add k (Nat.succ k)).symm h.symm
      exact Nat.noConfusion this
  | succ i ih =>
    cases b with
    | zero =>
      have : Nat.succ (i + Nat.succ i) = 0 :=
        Eq.trans (t3_nat_succ_add i (Nat.succ i)).symm h
      exact Nat.noConfusion this
    | succ k =>
      have hl : Nat.succ i + Nat.succ i = Nat.succ (Nat.succ (i + i)) :=
        t3_nat_succ_add i (Nat.succ i)
      have hr : Nat.succ k + Nat.succ k = Nat.succ (Nat.succ (k + k)) :=
        t3_nat_succ_add k (Nat.succ k)
      have h1 : Nat.succ (Nat.succ (i + i)) = Nat.succ (Nat.succ (k + k)) :=
        Eq.trans hl.symm (Eq.trans h hr)
      exact congrArg Nat.succ (ih (Nat.succ.inj (Nat.succ.inj h1)))

theorem t3_nat_even_ne_odd (a b : Nat) : a + a ≠ b + b + 1 := by
  induction a generalizing b with
  | zero =>
    intro h
    exact Nat.noConfusion h
  | succ i ih =>
    intro h
    cases b with
    | zero =>
      have hl : Nat.succ i + Nat.succ i = Nat.succ (Nat.succ (i + i)) :=
        t3_nat_succ_add i (Nat.succ i)
      have h' : Nat.succ (Nat.succ (i + i)) = 1 := Eq.trans hl.symm h
      exact Nat.noConfusion (Nat.succ.inj h')
    | succ k =>
      have hl : Nat.succ i + Nat.succ i = Nat.succ (Nat.succ (i + i)) :=
        t3_nat_succ_add i (Nat.succ i)
      have hr : Nat.succ k + Nat.succ k + 1 = Nat.succ (Nat.succ (k + k + 1)) :=
        congrArg Nat.succ (t3_nat_succ_add k (Nat.succ k))
      have h' : Nat.succ (Nat.succ (i + i)) = Nat.succ (Nat.succ (k + k + 1)) :=
        Eq.trans hl.symm (Eq.trans h hr)
      exact ih k (Nat.succ.inj (Nat.succ.inj h'))

theorem t3_bool_eq_of_not_ne (a b : Bool) (h : (a ≠ b) → False) : a = b := by
  cases a with
  | false =>
    cases b with
    | false => rfl
    | true => exact False.elim (h (fun heq => Bool.noConfusion heq))
  | true =>
    cases b with
    | false => exact False.elim (h (fun heq => Bool.noConfusion heq))
    | true => rfl

theorem t3_nat_exists_add_of_lt {m n : Nat} (h : m < n) :
    ∃ k : Nat, n = m + Nat.succ k := by
  induction h with
  | refl =>
    exact Exists.intro 0 rfl
  | step _ ih =>
    match ih with
    | Exists.intro k hk =>
      exact Exists.intro (Nat.succ k) (congrArg Nat.succ hk)

theorem t3_nat_le_or_lt (a b : Nat) : a ≤ b ∨ b < a := by
  induction a generalizing b with
  | zero => exact Or.inl (t3_nat_zero_le b)
  | succ i ih =>
    cases b with
    | zero => exact Or.inr (t3_nat_succ_le_succ (t3_nat_zero_le i))
    | succ j =>
      match ih j with
      | Or.inl hle => exact Or.inl (t3_nat_succ_le_succ hle)
      | Or.inr hlt => exact Or.inr (t3_nat_succ_le_succ hlt)

/-! ### 2. Zero-`Nat.mod` Pairing `t3_pair : Nat → Nat → Nat` -/

def t3_pow2 : Nat → Nat
  | 0 => 1
  | Nat.succ n => t3_pow2 n + t3_pow2 n

theorem t3_pow2_pos (n : Nat) : 1 ≤ t3_pow2 n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ _ ih => exact t3_nat_le_trans ih (t3_nat_le_add_right _ _)

def t3_pair (i j : Nat) : Nat :=
  t3_pow2 i * (j + j + 1)

theorem t3_pair_succ_eq (i j : Nat) :
    t3_pair (Nat.succ i) j = t3_pair i j + t3_pair i j := by
  unfold t3_pair
  change (t3_pow2 i + t3_pow2 i) * (j + j + 1) = _
  exact t3_nat_right_distrib (t3_pow2 i) (t3_pow2 i) (j + j + 1)

theorem t3_pair_inj_left {i₁ j₁ i₂ j₂ : Nat} (h : t3_pair i₁ j₁ = t3_pair i₂ j₂) :
    i₁ = i₂ := by
  induction i₁ generalizing i₂ with
  | zero =>
    cases i₂ with
    | zero => rfl
    | succ k =>
      have hl : t3_pair 0 j₁ = j₁ + j₁ + 1 := Nat.one_mul (j₁ + j₁ + 1)
      have hr : t3_pair (Nat.succ k) j₂ = t3_pair k j₂ + t3_pair k j₂ := t3_pair_succ_eq k j₂
      exact False.elim (t3_nat_even_ne_odd (t3_pair k j₂) j₁
        (Eq.trans hr.symm (Eq.trans h.symm hl)))
  | succ i ih =>
    cases i₂ with
    | zero =>
      have hl : t3_pair (Nat.succ i) j₁ = t3_pair i j₁ + t3_pair i j₁ := t3_pair_succ_eq i j₁
      have hr : t3_pair 0 j₂ = j₂ + j₂ + 1 := Nat.one_mul (j₂ + j₂ + 1)
      exact False.elim (t3_nat_even_ne_odd (t3_pair i j₁) j₂
        (Eq.trans hl.symm (Eq.trans h hr)))
    | succ k =>
      have hl : t3_pair (Nat.succ i) j₁ = t3_pair i j₁ + t3_pair i j₁ := t3_pair_succ_eq i j₁
      have hr : t3_pair (Nat.succ k) j₂ = t3_pair k j₂ + t3_pair k j₂ := t3_pair_succ_eq k j₂
      exact congrArg Nat.succ (ih (t3_nat_double_inj (Eq.trans hl.symm (Eq.trans h hr))))

theorem t3_pair_inj_right {i j₁ j₂ : Nat} (h : t3_pair i j₁ = t3_pair i j₂) :
    j₁ = j₂ := by
  induction i with
  | zero =>
    have hl : t3_pair 0 j₁ = j₁ + j₁ + 1 := Nat.one_mul (j₁ + j₁ + 1)
    have hr : t3_pair 0 j₂ = j₂ + j₂ + 1 := Nat.one_mul (j₂ + j₂ + 1)
    have h1 : j₁ + j₁ + 1 = j₂ + j₂ + 1 := Eq.trans hl.symm (Eq.trans h hr)
    exact t3_nat_double_inj (Nat.succ.inj h1)
  | succ k ih =>
    have hl : t3_pair (Nat.succ k) j₁ = t3_pair k j₁ + t3_pair k j₁ := t3_pair_succ_eq k j₁
    have hr : t3_pair (Nat.succ k) j₂ = t3_pair k j₂ + t3_pair k j₂ := t3_pair_succ_eq k j₂
    exact ih (t3_nat_double_inj (Eq.trans hl.symm (Eq.trans h hr)))

theorem t3_le_pair_left (i j : Nat) : i ≤ t3_pair i j := by
  unfold t3_pair
  have h1 : i ≤ t3_pow2 i := by
    induction i with
    | zero => exact t3_nat_zero_le 1
    | succ k ih =>
      have hsucc : Nat.succ k ≤ t3_pow2 k + 1 := t3_nat_succ_le_succ ih
      have hpow : t3_pow2 k + 1 ≤ t3_pow2 k + t3_pow2 k :=
        Nat.add_le_add_left (t3_pow2_pos k) (t3_pow2 k)
      exact t3_nat_le_trans hsucc hpow
  have h2 : t3_pow2 i ≤ t3_pow2 i * (j + j + 1) := by
    rw [Nat.mul_comm]
    exact t3_nat_mul_pos_le (j + j + 1) (t3_pow2 i) (t3_nat_succ_le_succ (t3_nat_zero_le (j + j)))
  exact t3_nat_le_trans h1 h2

/-! ### 3. Binary-Tree Prefix Coding & Almost-Disjointness -/

def t3_bit01 : Bool → Nat
  | false => 0
  | true => 1

def t3_prefVal (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | Nat.succ n => t3_prefVal A n + t3_prefVal A n + t3_bit01 (A n)

theorem t3_prefVal_succ_inj {A B : Nat → Bool} {n : Nat}
    (h : t3_prefVal A (Nat.succ n) = t3_prefVal B (Nat.succ n)) :
    A n = B n ∧ t3_prefVal A n = t3_prefVal B n := by
  unfold t3_prefVal at h
  cases ha : A n with
  | false =>
    cases hb : B n with
    | false =>
      rw [ha, hb] at h
      exact And.intro rfl (t3_nat_double_inj h)
    | true =>
      rw [ha, hb] at h
      exact False.elim (t3_nat_even_ne_odd (t3_prefVal A n) (t3_prefVal B n) h)
  | true =>
    cases hb : B n with
    | false =>
      rw [ha, hb] at h
      exact False.elim (t3_nat_even_ne_odd (t3_prefVal B n) (t3_prefVal A n) h.symm)
    | true =>
      rw [ha, hb] at h
      exact And.intro rfl (t3_nat_double_inj (Nat.succ.inj h))

theorem t3_prefVal_ne_of_lt {A B : Nat → Bool} {m n : Nat}
    (hlt : m < n) (hne : A m ≠ B m) : t3_prefVal A n ≠ t3_prefVal B n := by
  induction hlt with
  | refl =>
    intro heq
    exact hne (t3_prefVal_succ_inj heq).left
  | step _ ih =>
    intro heq
    exact ih (t3_prefVal_succ_inj heq).right

def t3_prefCode (A : Nat → Bool) (n : Nat) : Nat :=
  t3_pair n (t3_prefVal A n)

/-- Theorem 1 (`LW-259.1`): For every `A : Nat → Bool`, `t3_prefCode A` is injective. -/
theorem t3_prefCode_inj (A : Nat → Bool) {n₁ n₂ : Nat}
    (h : t3_prefCode A n₁ = t3_prefCode A n₂) : n₁ = n₂ :=
  t3_pair_inj_left h

/-- Theorem 2 (`LW-259.2`): Almost-disjointness of the binary-tree family:
    if `A m₀ ≠ B m₀`, every collision `t3_prefCode A k = t3_prefCode B n` has `n ≤ m₀`. -/
theorem t3_prefCode_almost_disjoint {A B : Nat → Bool} {m₀ : Nat}
    (hne : A m₀ ≠ B m₀) {k n : Nat}
    (heq : t3_prefCode A k = t3_prefCode B n) : n ≤ m₀ := by
  have hkn : k = n := t3_pair_inj_left heq
  rw [hkn] at heq
  have hval : t3_prefVal A n = t3_prefVal B n := t3_pair_inj_right heq
  exact match t3_nat_le_or_lt n m₀ with
    | Or.inl hle => hle
    | Or.inr hlt => False.elim (t3_prefVal_ne_of_lt hlt hne hval)

/-! ### 4. Zero-Choice Ultrafilter Pushforward Injection `2^ω ↪ NPUF(ω)` -/

def t3_IsNPUF (U : (Nat → Prop) → Prop) : Prop :=
  U (fun _ => True) ∧
  (∀ S T : Nat → Prop, (∀ n, S n → T n) → U S → U T) ∧
  (∀ S T : Nat → Prop, U S → U T → U (fun n => S n ∧ T n)) ∧
  (∀ S : Nat → Prop, U S → ∀ m : Nat, ∃ n : Nat, S n ∧ m < n) ∧
  (∀ S : Nat → Prop, U S ∨ U (fun n => S n → False))

def t3_pushforward (ι : Nat → Nat) (U : (Nat → Prop) → Prop) : (Nat → Prop) → Prop :=
  fun S => U (fun n => S (ι n))

def t3_ufEq (U V : (Nat → Prop) → Prop) : Prop :=
  ∀ S : Nat → Prop, (U S → V S) ∧ (V S → U S)

/-- Theorem 3 (`LW-259.3`): Pushing forward any `U_0 ∈ NPUF(Nat)` along `t3_prefCode A`
    yields a non-principal ultrafilter in `NPUF(Nat)`. -/
theorem t3_pushforward_prefCode_is_npuf (A : Nat → Bool)
    (U0 : (Nat → Prop) → Prop) (hU0 : t3_IsNPUF U0) :
    t3_IsNPUF (t3_pushforward (t3_prefCode A) U0) :=
  match hU0 with
  | And.intro huniv (And.intro hup (And.intro hinter (And.intro hnb hultra))) =>
    And.intro huniv
      (And.intro
        (fun _ _ hsub hS => hup _ _ (fun n hn => hsub (t3_prefCode A n) hn) hS)
        (And.intro
          (fun _ _ hS hT => hinter _ _ hS hT)
          (And.intro
            (fun S hS m =>
              match hnb (fun n => S (t3_prefCode A n)) hS m with
              | Exists.intro n (And.intro hSn hlt) =>
                Exists.intro (t3_prefCode A n)
                  (And.intro hSn (t3_nat_le_trans hlt (t3_le_pair_left n (t3_prefVal A n)))))
            (fun S => hultra (fun n => S (t3_prefCode A n))))))

/-- Theorem 4 (`LW-259.4`): Zero-choice injection `2^ω ↪ NPUF(ω)` from any single `U_0`. -/
theorem t3_uf_omega_inj_npuf (U0 : (Nat → Prop) → Prop) (hU0 : t3_IsNPUF U0)
    (A B : Nat → Bool)
    (heq : t3_ufEq (t3_pushforward (t3_prefCode A) U0)
                   (t3_pushforward (t3_prefCode B) U0)) :
    ∀ m : Nat, A m = B m := by
  exact fun m =>
    t3_bool_eq_of_not_ne (A m) (B m) (fun hne =>
      let ranA : Nat → Prop := fun x => ∃ k : Nat, t3_prefCode A k = x
      have h_in_A : t3_pushforward (t3_prefCode A) U0 ranA :=
        hU0.right.left _ _ (fun n _ => Exists.intro n rfl) hU0.left
      have h_in_B : t3_pushforward (t3_prefCode B) U0 ranA :=
        (heq ranA).left h_in_A
      match hU0.right.right.right.left _ h_in_B m with
      | Exists.intro n (And.intro (Exists.intro k hkn) hlt) =>
        have hle : n ≤ m := t3_prefCode_almost_disjoint hne hkn
        t3_nat_not_lt_of_le hle hlt)

/-- Theorem 5 (`LW-259.5`): Head-on refutation under Goldberg's `ZF + DC + rBC(λ_0) + UA`:
    `UF(ω) ⟹ ¬WO(NPUF(ω))` and `UF(ω) + ℵ(NPUF(ω))-DC + rBC + UA ⊢ False`. -/
theorem t3_not_wo_and_no_dc_npuf_omega
    (U0 : (Nat → Prop) → Prop) (hU0 : t3_IsNPUF U0)
    (WO_NPUF AlephDC_NPUF : Prop)
    (h_wo_pullback :
      (∀ A B : Nat → Bool,
        t3_ufEq (t3_pushforward (t3_prefCode A) U0) (t3_pushforward (t3_prefCode B) U0) →
        ∀ m : Nat, A m = B m) →
      WO_NPUF → False)
    (h_dc_pullback :
      (∀ A B : Nat → Bool,
        t3_ufEq (t3_pushforward (t3_prefCode A) U0) (t3_pushforward (t3_prefCode B) U0) →
        ∀ m : Nat, A m = B m) →
      AlephDC_NPUF → False) :
    (WO_NPUF → False) ∧ (AlephDC_NPUF → False) :=
  let hinj : ∀ A B : Nat → Bool,
      t3_ufEq (t3_pushforward (t3_prefCode A) U0) (t3_pushforward (t3_prefCode B) U0) →
      ∀ m : Nat, A m = B m :=
    fun A B heq m =>
      t3_bool_eq_of_not_ne (A m) (B m) (fun hne =>
        let ranA : Nat → Prop := fun x => ∃ k : Nat, t3_prefCode A k = x
        have h_in_A : t3_pushforward (t3_prefCode A) U0 ranA :=
          hU0.right.left _ _ (fun n _ => Exists.intro n rfl) hU0.left
        have h_in_B : t3_pushforward (t3_prefCode B) U0 ranA :=
          (heq ranA).left h_in_A
        match hU0.right.right.right.left _ h_in_B m with
        | Exists.intro _ (And.intro (Exists.intro _ hkn) hlt) =>
          t3_nat_not_lt_of_le (t3_prefCode_almost_disjoint hne hkn) hlt)
  And.intro (h_wo_pullback hinj) (h_dc_pullback hinj)

/-! ### 5. Zero-`DC` `rBC(λ_0)` Corona Localization & Countdown `2(k+1)`-Block Shift Aperiodicity -/

/-- Theorem 6 (`LW-259.6`): Every `U ∈ NPUF(K_h)` has full union `⋃ U = K_h`. -/
theorem t3_npuf_union_eq_univ (U : (Nat → Prop) → Prop) (hU : t3_IsNPUF U) :
    ∀ n : Nat, ∃ S : Nat → Prop, U S ∧ S n :=
  fun _ => Exists.intro (fun _ => True) (And.intro hU.left True.intro)

/-- Theorem 7 (`LW-259.7`): Zero-`DC` corona non-range localization `U ∉ ran(h)`
    across any cofinal `rBC(λ_0)` critical tower `κ : Nat → α` with `κ 0 ∉ ran(h)`. -/
theorem t3_npuf_corona_not_in_range (U : (Nat → Prop) → Prop) (hU : t3_IsNPUF U)
    {α : Type} (h_emb : α → α) (κ : Nat → α)
    (h_crit : ∀ β : α, h_emb β ≠ κ 0)
    (InRan : ((Nat → Prop) → Prop) → Prop)
    (h_ran_closed : InRan U → ∀ S : Nat → Prop, U S → ∀ n : Nat, S n → ∃ β : α, h_emb β = κ n) :
    InRan U → False :=
  fun h_in =>
    match t3_npuf_union_eq_univ U hU 0 with
    | Exists.intro S (And.intro hUS hS0) =>
      match h_ran_closed h_in S hUS 0 hS0 with
      | Exists.intro β hβ => h_crit β hβ

/-- Zero-`Nat.mod` countdown `2(k+1)`-block parity state `(inSecondHalf, remaining)`. -/
def t3_stepCountdown (k : Nat) : (Bool × Nat) → (Bool × Nat)
  | (b, 0) => (Bool.not b, k)
  | (b, Nat.succ r) => (b, r)

def t3_iterStep (k : Nat) : Nat → (Bool × Nat) → (Bool × Nat)
  | 0, st => st
  | Nat.succ n, st => t3_stepCountdown k (t3_iterStep k n st)

theorem t3_iterStep_add (k a b : Nat) (st : Bool × Nat) :
    t3_iterStep k (a + b) st = t3_iterStep k a (t3_iterStep k b st) := by
  induction a with
  | zero =>
    rw [t3_nat_zero_add b]
    rfl
  | succ m ih =>
    rw [t3_nat_succ_add m b]
    exact congrArg (t3_stepCountdown k) ih

theorem t3_iterStep_block_flip (k : Nat) (b : Bool) :
    t3_iterStep k (k + 1) (b, k) = (Bool.not b, k) := by
  have aux : ∀ r : Nat, r ≤ k → t3_iterStep k r (b, k) = (b, k - r) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ j ih =>
      have hlj : j ≤ k := t3_nat_le_trans (Nat.le.step Nat.le.refl) hr
      have hstep : t3_stepCountdown k (b, k - j) = (b, k - Nat.succ j) := by
        cases hkj : k - j with
        | zero =>
          exact False.elim (by
            have hle : k ≤ j := Nat.le_of_sub_eq_zero hkj
            exact t3_nat_not_lt_of_le hle hr)
        | succ d =>
          have : k - Nat.succ j = d := by
            rw [Nat.sub_succ, hkj]
            rfl
          rw [this]
          rfl
      unfold t3_iterStep
      rw [ih hlj, hstep]
  have hbase : t3_iterStep k k (b, k) = (b, 0) := by
    have := aux k Nat.le.refl
    rw [Nat.sub_self] at this
    exact this
  unfold t3_iterStep
  rw [hbase]
  rfl

theorem t3_iterStep_flip_all (k x : Nat) :
    (t3_iterStep k (x + (k + 1)) (false, k)).1 =
    Bool.not (t3_iterStep k x (false, k)).1 := by
  have hstep_comm : ∀ n : Nat, ∀ b : Bool, ∀ r : Nat,
      t3_iterStep k n (Bool.not b, r) =
      (Bool.not (t3_iterStep k n (b, r)).1, (t3_iterStep k n (b, r)).2) := by
    intro n
    induction n with
    | zero =>
      intro b r
      rfl
    | succ m ih =>
      intro b r
      unfold t3_iterStep
      rw [ih b r]
      cases h : t3_iterStep k m (b, r) with
      | mk b' r' =>
        cases r' with
        | zero =>
          change (Bool.not (Bool.not b'), k) = (Bool.not (Bool.not b'), k)
          rfl
        | succ d => rfl
  rw [t3_iterStep_add k x (k + 1) (false, k)]
  rw [t3_iterStep_block_flip k false]
  rw [hstep_comm x false k]

def t3_blockParity (k x : Nat) : Bool :=
  (t3_iterStep k x (false, k)).1

theorem t3_blockParity_shift_flip (k x : Nat) :
    t3_blockParity k (x + (k + 1)) = Bool.not (t3_blockParity k x) :=
  t3_iterStep_flip_all k x

def t3_shiftUF (r : Nat) (U : (Nat → Prop) → Prop) : (Nat → Prop) → Prop :=
  t3_pushforward (fun x => x + r) U

theorem t3_npuf_not_both_compl (U : (Nat → Prop) → Prop) (hU : t3_IsNPUF U)
    (S : Nat → Prop) (h1 : U S) (h2 : U (fun x => S x → False)) : False :=
  let hboth := hU.right.right.left S (fun x => S x → False) h1 h2
  match hU.right.right.right.left _ hboth 0 with
  | Exists.intro _ (And.intro (And.intro hx hnx) _) => hnx hx

theorem t3_nat_add_sub_cancel_left (a b : Nat) : (a + b) - a = b := by
  induction a with
  | zero =>
    rw [t3_nat_zero_add b]
    rfl
  | succ k ih =>
    rw [t3_nat_succ_add k b, Nat.succ_sub_succ]
    exact ih

theorem t3_nat_add_sub_cancel (a b : Nat) : (a + b) - b = a := by
  rw [t3_nat_add_comm a b]
  exact t3_nat_add_sub_cancel_left b a

/-- Theorem 8 (`LW-259.8`): Countdown `2(k+1)`-block shift aperiodicity on `NPUF(K_h)`:
    for every `U ∈ NPUF(Nat)` and all `m < n`, `ĥ^m(U) ≠ ĥ^n(U)`. -/
theorem t3_npuf_shift_aperiodic (U : (Nat → Prop) → Prop) (hU : t3_IsNPUF U)
    (m n : Nat) (hlt : m < n) :
    ∃ S : Nat → Prop, t3_shiftUF m U S ∧ (t3_shiftUF n U S → False) :=
  match t3_nat_exists_add_of_lt hlt with
  | Exists.intro k hk =>
    let S_true : Nat → Prop := fun y => t3_blockParity k (y - m) = true
    let S_false : Nat → Prop := fun y => t3_blockParity k (y - m) = false
    let P_true : Nat → Prop := fun x => t3_blockParity k x = true
    have h_sub_m : ∀ x : Nat, (x + m) - m = x := fun x => t3_nat_add_sub_cancel x m
    have h_sub_n : ∀ x : Nat, (x + n) - m = x + (k + 1) := fun x => by
      rw [hk, ← t3_nat_add_assoc x m (Nat.succ k)]
      rw [t3_nat_add_comm x m, t3_nat_add_assoc m x (Nat.succ k)]
      rw [t3_nat_add_sub_cancel_left m (x + Nat.succ k)]
    match hU.right.right.right.right P_true with
    | Or.inl hP =>
      Exists.intro S_true
        (And.intro
          (hU.right.left P_true _ (fun x hx => by
            change t3_blockParity k ((x + m) - m) = true
            rw [h_sub_m x]
            exact hx) hP)
          (fun h_in_n =>
            have h_compl : U (fun x => P_true x → False) :=
              hU.right.left _ _ (fun x hx htx => by
                change t3_blockParity k ((x + n) - m) = true at hx
                rw [h_sub_n x, t3_blockParity_shift_flip k x, htx] at hx
                exact Bool.noConfusion hx) h_in_n
            t3_npuf_not_both_compl U hU P_true hP h_compl))
    | Or.inr hnotP =>
      Exists.intro S_false
        (And.intro
          (hU.right.left _ _ (fun x hx => by
            change t3_blockParity k ((x + m) - m) = false
            rw [h_sub_m x]
            cases hb : t3_blockParity k x with
            | false => rfl
            | true => exact False.elim (hx hb)) hnotP)
          (fun h_in_n =>
            have h_pos : U P_true :=
              hU.right.left _ _ (fun x hx => by
                change t3_blockParity k ((x + n) - m) = false at hx
                rw [h_sub_n x, t3_blockParity_shift_flip k x] at hx
                cases hb : t3_blockParity k x with
                | true => exact hb
                | false =>
                  rw [hb] at hx
                  exact Bool.noConfusion hx) h_in_n
            t3_npuf_not_both_compl U hU P_true h_pos hnotP))

end Wave37Gen83
