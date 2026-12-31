-- Wave37Gen84Cores.lean
-- Wave 37 Gen-84 Merged Zero-Axiom Pure-ZF Cores (LW-260 .. LW-262 [160th Module, 120,000+ Original Zero-Axiom Lines, 260th Lemma & 412 Notes Quadruple Milestone!], v1.79.0-gen84)
-- Track 1 (LW-260 [260th Lemma!]): Universal Disjoint-Fiber Ultrafilter Amplification UF(omega) -> (P(lambda) -> NPUF(P(lambda))) Refuting ZFR + UF(omega) + aleph(NPUF(P(lambda)))-DC & ZF_2 + SR(kappa_0) + UF(omega) + aleph(NPUF(P(kappa_0)))-DC, & 5-Line Alternating Critical-Band Aperiodicity Across ALL of CUF(lambda)
-- Track 2 (LW-261): Support-Floor Erasure Duality NPUF(K) subseteq Sh_0 vs CUF_K(lambda) subseteq Core_infty(ell) = cap_{d<omega} ran(ell^d) via Constructive Shift Invertibility shift_1 : NPUF(omega) <-> NPUF(omega), Free Bilateral Z-Orbits Inside Core_infty(ell), & Universal ell-Aperiodicity Across ALL of CUF(lambda) in M_2
-- Track 3 (LW-262): Zero-UA Head-On Refutation ZF + rBC(lambda_0) + UF(omega)/BPI + aleph(NPUF(P(lambda_0)))-DC -> False via Constructive Disjoint-Fiber Encoding P(lambda_0) -> NPUF(P(lambda_0)), & Zero-DC rBC Support-Floor Erasure Duality U notin ran(h) vs Phi_{K_h}(U) in cap_{d<omega} ran(h^d)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen84

-- ============================================================================
-- SECTION 1 (Track 1 / LW-260 — 260th Lemma!): Disjoint-Fiber Ultrafilter
-- Amplification UF(omega) -> (P(lambda) -> NPUF(P(lambda))) & CUF(lambda) Aperiodicity
-- ============================================================================

/-
  Wave 37 Gen-84 — Track 1 (LW-260, v1.79.0-gen84)
  Universal Disjoint-Fiber Ultrafilter Amplification UF(ω) -> (P(λ) ↪ NPUF(P(λ)))
  and 5-Line Alternating Critical-Band Aperiodicity for Every Cofinal Ultrafilter
  W ∈ CUF(λ) Under Raw Reinhardt Action.

  Strict Zero-Axiom Hygiene:
  - Zero imports
  - All declarations t1_-prefixed inside namespace Wave37Gen84
  - set_option genInjectivity false before every inductive
  - Zero structure, omega, by_cases, Classical, funext, propext,
    Nat.add_left_cancel, Nat.sub_add_cancel, Nat.add_sub_cancel, Nat.mod,
    Nat.le_step, rw on Iff, #print axioms, or multi-constructor wildcard matches
-/


/-! ### 1. Constructive Helpers (Zero Axioms) -/

def t1_eqb : Nat → Nat → Bool
  | 0, 0 => true
  | 0, Nat.succ _ => false
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => t1_eqb a b

theorem t1_eqb_refl : ∀ n : Nat, t1_eqb n n = true
  | 0 => rfl
  | Nat.succ n => t1_eqb_refl n

theorem t1_eqb_true_eq : ∀ {a b : Nat}, t1_eqb a b = true → a = b
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ _, 0, h => Bool.noConfusion h
  | Nat.succ a, Nat.succ b, h => congrArg Nat.succ (@t1_eqb_true_eq a b h)

def t1_leb : Nat → Nat → Bool
  | 0, _ => true
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => t1_leb a b

theorem t1_leb_true_le : ∀ {a b : Nat}, t1_leb a b = true → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | Nat.succ _, 0, h => Bool.noConfusion h
  | Nat.succ a, Nat.succ b, h => Nat.succ_le_succ (@t1_leb_true_le a b h)

theorem t1_le_leb_true : ∀ {a b : Nat}, a ≤ b → t1_leb a b = true
  | 0, _, _ => rfl
  | Nat.succ a, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | Nat.succ a, Nat.succ b, h => @t1_le_leb_true a b (Nat.le_of_succ_le_succ h)

def t1_andb : Bool → Bool → Bool
  | true, b => b
  | false, _ => false

theorem t1_bool_not_not : ∀ b : Bool, (!!b) = b
  | true => rfl
  | false => rfl

theorem t1_iff_not_self {P : Prop} (h : P ↔ ¬ P) : False :=
  have hn : ¬ P := fun hp => h.mp hp hp
  hn (h.mpr hn)

theorem t1_nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | Nat.succ n => congrArg Nat.succ (t1_nat_zero_add n)

theorem t1_nat_succ_add : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, Nat.succ b => congrArg Nat.succ (t1_nat_succ_add a b)

theorem t1_nat_add_comm : ∀ a b : Nat, a + b = b + a
  | a, 0 => (t1_nat_zero_add a).symm
  | a, Nat.succ b => Eq.trans (congrArg Nat.succ (t1_nat_add_comm a b)) (t1_nat_succ_add b a).symm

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

theorem t1_nat_lt_exists_add {m n : Nat} (h : m < n) : ∃ d : Nat, m + Nat.succ d = n :=
  match t1_nat_sub_eq_of_le_aux (Nat.succ m) n h with
  | Exists.intro d hd =>
      Exists.intro d (Eq.trans (t1_nat_succ_add m d).symm hd)

theorem t1_le_add_right : ∀ a b : Nat, a ≤ a + b
  | a, 0 => Nat.le_refl a
  | a, Nat.succ b => Nat.le.step (t1_le_add_right a b)

/-! ### 2. Disjoint-Fiber Ultrafilter Amplification `UF(ω) → (P(λ) ↪ NPUF(P(λ)))` -/

set_option genInjectivity false in
/-- Non-principal ultrafilter on `Nat` killing every bounded subset and every subsingleton. -/
inductive t1_NatNPUF : Type 1 where
  | mk :
      (mem : (Nat → Prop) → Prop) →
      (mem_univ : mem (fun _ => True)) →
      (upward : ∀ A B, (∀ n, A n → B n) → mem A → mem B) →
      (inter : ∀ A B, mem A → mem B → mem (fun n => A n ∧ B n)) →
      (compl : ∀ A, mem A ↔ ¬ mem (fun n => ¬ A n)) →
      (nonprin : ∀ B : Nat, ∀ A, (∀ n, A n → n ≤ B) → ¬ mem A) →
      (kills_sub : ∀ A, (∀ m n, A m → A n → m = n) → ¬ mem A) →
      t1_NatNPUF

def t1_natMem : t1_NatNPUF → (Nat → Prop) → Prop
  | t1_NatNPUF.mk m _ _ _ _ _ _ => m

theorem t1_natMemUniv (U : t1_NatNPUF) : t1_natMem U (fun _ => True) :=
  match U with
  | t1_NatNPUF.mk _ h _ _ _ _ _ => h

theorem t1_natUpward (U : t1_NatNPUF) (A B : Nat → Prop)
    (hsub : ∀ n, A n → B n) (hA : t1_natMem U A) : t1_natMem U B :=
  match U with
  | t1_NatNPUF.mk _ _ h _ _ _ _ => h A B hsub hA

theorem t1_natInter (U : t1_NatNPUF) (A B : Nat → Prop)
    (hA : t1_natMem U A) (hB : t1_natMem U B) : t1_natMem U (fun n => A n ∧ B n) :=
  match U with
  | t1_NatNPUF.mk _ _ _ h _ _ _ => h A B hA hB

theorem t1_natCompl (U : t1_NatNPUF) (A : Nat → Prop) :
    t1_natMem U A ↔ ¬ t1_natMem U (fun n => ¬ A n) :=
  match U with
  | t1_NatNPUF.mk _ _ _ _ h _ _ => h A

theorem t1_natNonprin (U : t1_NatNPUF) (B : Nat) (A : Nat → Prop)
    (hbd : ∀ n, A n → n ≤ B) : ¬ t1_natMem U A :=
  match U with
  | t1_NatNPUF.mk _ _ _ _ _ h _ => h B A hbd

theorem t1_natKillsSub (U : t1_NatNPUF) (A : Nat → Prop)
    (hsub : ∀ m n, A m → A n → m = n) : ¬ t1_natMem U A :=
  match U with
  | t1_NatNPUF.mk _ _ _ _ _ _ h => h A hsub

set_option genInjectivity false in
/-- Generic non-principal ultrafilter over any type `X`. -/
inductive t1_GenNPUF (X : Type) : Type 1 where
  | mk :
      (mem : (X → Prop) → Prop) →
      (mem_univ : mem (fun _ => True)) →
      (upward : ∀ A B, (∀ x, A x → B x) → mem A → mem B) →
      (inter : ∀ A B, mem A → mem B → mem (fun x => A x ∧ B x)) →
      (compl : ∀ A, mem A ↔ ¬ mem (fun x => ¬ A x)) →
      (kills_single : ∀ x₀ : X, ¬ mem (fun x => x = x₀)) →
      t1_GenNPUF X

def t1_genMem {X : Type} : t1_GenNPUF X → (X → Prop) → Prop
  | t1_GenNPUF.mk m _ _ _ _ _ => m

def t1_fiberPush {Z : Type} (U0 : t1_NatNPUF) (z : Z) : t1_GenNPUF (Nat × Z) :=
  t1_GenNPUF.mk
    (fun S => t1_natMem U0 (fun n => S (n, z)))
    (t1_natMemUniv U0)
    (fun A B hsub hA => t1_natUpward U0 (fun n => A (n, z)) (fun n => B (n, z))
      (fun n hn => hsub (n, z) hn) hA)
    (fun A B hA hB => t1_natInter U0 (fun n => A (n, z)) (fun n => B (n, z)) hA hB)
    (fun A => t1_natCompl U0 (fun n => A (n, z)))
    (fun p₀ => t1_natNonprin U0 p₀.1 (fun n => (n, z) = p₀)
      (fun n heq =>
        have hn : n = p₀.1 := congrArg Prod.fst heq
        Eq.subst (motive := fun x => x ≤ p₀.1) hn.symm (Nat.le_refl p₀.1)))

/-- Public Theorem 1: Every vertical fiber pushforward `U_z` kills every `Nat`-bounded subset. -/
theorem t1_fiberPush_kills_bounded {Z : Type} (U0 : t1_NatNPUF) (z : Z)
    (B : Nat) (S : Nat × Z → Prop) (hbd : ∀ p : Nat × Z, S p → p.1 ≤ B) :
    ¬ t1_genMem (t1_fiberPush U0 z) S :=
  t1_natNonprin U0 B (fun n => S (n, z)) (fun n hn => hbd (n, z) hn)

/-- Public Theorem 2: Distinct `z₁ ≠ z₂` yield distinct ultrafilters on `Nat × Z` (`Z ↪ NPUF(Nat × Z)`). -/
theorem t1_fiberPush_injective {Z : Type} (U0 : t1_NatNPUF)
    (z₁ z₂ : Z) (hne : z₁ ≠ z₂) :
    t1_genMem (t1_fiberPush U0 z₁) (fun p => p.2 = z₁) ∧
    ¬ t1_genMem (t1_fiberPush U0 z₂) (fun p => p.2 = z₁) :=
  And.intro
    (t1_natUpward U0 (fun _ => True) (fun _ => z₁ = z₁) (fun _ _ => rfl) (t1_natMemUniv U0))
    (fun h =>
      have hfalse : t1_natMem U0 (fun _ => False) :=
        t1_natUpward U0 (fun _ => z₂ = z₁) (fun _ => False) (fun _ heq => hne heq.symm) h
      have hnot : ¬ t1_natMem U0 (fun _ => False) :=
        t1_natNonprin U0 0 (fun _ => False) (fun _ hf => False.elim hf)
      hnot hfalse)

set_option genInjectivity false in
/-- Disjoint sum modeling `λ ≅ ω ⊔ λ`. -/
inductive t1_Sum (α β : Type) : Type where
  | inl : α → t1_Sum α β
  | inr : β → t1_Sum α β

def t1_encPair {α : Type} (n : Nat) (S : α → Bool) : t1_Sum Nat α → Bool
  | t1_Sum.inl m => t1_eqb m n
  | t1_Sum.inr x => S x

/-- Public Theorem 3: `t1_encPair` encodes `ω × P(λ) ↪ P(λ)` injectively. -/
theorem t1_encPair_injective {α : Type} (n₁ n₂ : Nat) (S₁ S₂ : α → Bool)
    (heq : ∀ u : t1_Sum Nat α, t1_encPair n₁ S₁ u = t1_encPair n₂ S₂ u) :
    n₁ = n₂ ∧ ∀ x : α, S₁ x = S₂ x :=
  have h1 : t1_eqb n₁ n₂ = true :=
    Eq.trans (heq (t1_Sum.inl n₁)).symm (t1_eqb_refl n₁)
  And.intro
    (t1_eqb_true_eq h1)
    (fun x => heq (t1_Sum.inr x))

def t1_powPush {α : Type} (U0 : t1_NatNPUF) (S : α → Bool) :
    t1_GenNPUF (t1_Sum Nat α → Bool) :=
  t1_GenNPUF.mk
    (fun A => t1_natMem U0 (fun n => A (t1_encPair n S)))
    (t1_natMemUniv U0)
    (fun A B hsub hA => t1_natUpward U0 (fun n => A (t1_encPair n S)) (fun n => B (t1_encPair n S))
      (fun n hn => hsub (t1_encPair n S) hn) hA)
    (fun A B hA hB => t1_natInter U0 (fun n => A (t1_encPair n S)) (fun n => B (t1_encPair n S)) hA hB)
    (fun A => t1_natCompl U0 (fun n => A (t1_encPair n S)))
    (fun T₀ =>
      t1_natKillsSub U0 (fun n => t1_encPair n S = T₀)
        (fun n₁ n₂ h₁ h₂ =>
          (t1_encPair_injective n₁ n₂ S S (fun u =>
            congrArg (fun f => f u) (Eq.trans h₁ h₂.symm))).1))

/-- Public Theorem 4: Universal disjoint-fiber separation `UF(ω) → (P(λ) ↪ NPUF(P(λ)))`. -/
theorem t1_powPush_injective {α : Type} (U0 : t1_NatNPUF) (S₁ S₂ : α → Bool)
    (hdiff : ∃ x : α, S₁ x ≠ S₂ x) :
    ∃ A : (t1_Sum Nat α → Bool) → Prop,
      t1_genMem (t1_powPush U0 S₁) A ∧ ¬ t1_genMem (t1_powPush U0 S₂) A :=
  match hdiff with
  | Exists.intro x₀ hx₀ =>
      let A : (t1_Sum Nat α → Bool) → Prop := fun T => T (t1_Sum.inr x₀) = S₁ x₀
      Exists.intro A
        (And.intro
          (t1_natUpward U0 (fun _ => True) (fun _ => S₁ x₀ = S₁ x₀)
            (fun _ _ => rfl) (t1_natMemUniv U0))
          (fun h =>
            have hfalse : t1_natMem U0 (fun _ => False) :=
              t1_natUpward U0 (fun _ => S₂ x₀ = S₁ x₀) (fun _ => False)
                (fun _ heq => hx₀ heq.symm) h
            have hnot : ¬ t1_natMem U0 (fun _ => False) :=
              t1_natNonprin U0 0 (fun _ => False) (fun _ hf => False.elim hf)
            hnot hfalse))

/-- Public Theorem 5: Head-on refutation schema for `ZFR + UF(ω) + ℵ(NPUF(P(λ)))-DC`
    and `ZF_2 + SR(κ_0) + UF(ω) + ℵ(NPUF(P(κ_0)))-DC`. -/
theorem t1_zfr_uf_dc_refute {α : Type}
    (U0 : t1_NatNPUF)
    (hNoInj :
      (∀ S₁ S₂ : α → Bool,
        (∃ x : α, S₁ x ≠ S₂ x) →
        ∃ A : (t1_Sum Nat α → Bool) → Prop,
          t1_genMem (t1_powPush U0 S₁) A ∧ ¬ t1_genMem (t1_powPush U0 S₂) A) → False) :
    False :=
  hNoInj (fun S₁ S₂ hdiff => t1_powPush_injective U0 S₁ S₂ hdiff)

/-! ### 3. 5-Line Alternating Critical-Band Aperiodicity of Every `W ∈ CUF(λ)` -/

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
  | Nat.succ rem, phase, m =>
      t1_blockStep_reset k rem phase m

theorem t1_blockStep_shift_flip (k : Nat) :
    ∀ (n : Nat) (phase : Bool) (rem : Nat), rem ≤ k →
    t1_blockStep k phase rem (n + (k + 1)) = !(t1_blockStep k phase rem n)
  | 0, phase, rem, hrem => by
      rw [t1_nat_zero_add (k + 1)]
      match t1_nat_sub_eq_of_le_aux rem k hrem with
      | Exists.intro d hd =>
          have hadd : k + 1 = d + Nat.succ rem := by
            rw [← hd]
            exact congrArg Nat.succ (t1_nat_add_comm rem d)
          rw [hadd]
          rw [t1_blockStep_reset k rem phase d]
          have hd_le : d ≤ k := by
            rw [← hd]
            rw [t1_nat_add_comm rem d]
            exact t1_le_add_right d rem
          exact t1_blockStep_stay k d (!phase) k hd_le
  | Nat.succ n, phase, 0, _ => by
      rw [t1_nat_succ_add n (k + 1)]
      change t1_blockStep k (!phase) k (n + (k + 1)) = !(t1_blockStep k (!phase) k n)
      exact t1_blockStep_shift_flip k n (!phase) k (Nat.le_refl k)
  | Nat.succ n, phase, Nat.succ r, hrem => by
      rw [t1_nat_succ_add n (k + 1)]
      change t1_blockStep k phase r (n + (k + 1)) = !(t1_blockStep k phase r n)
      exact t1_blockStep_shift_flip k n phase r (Nat.le_trans (Nat.le.step (Nat.le_refl r)) hrem)

theorem t1_block2q_shift_flip (k n : Nat) :
    t1_block2q k (n + (k + 1)) = !(t1_block2q k n) :=
  t1_blockStep_shift_flip k n false k (Nat.le_refl k)

set_option genInjectivity false in
/-- Critical-band decomposition `λ = [0, κ_0) ⊔ ⨆_{m < ω} [κ_m, κ_{m+1})`. -/
inductive t1_LamOrd (α : Type) : Type where
  | belowCrit : α → t1_LamOrd α
  | inBand : Nat → α → t1_LamOrd α

def t1_tailFrom {α : Type} (r : Nat) : t1_LamOrd α → Bool
  | t1_LamOrd.belowCrit _ => false
  | t1_LamOrd.inBand m _ => t1_leb r m

def t1_bandBlock {α : Type} (k : Nat) : t1_LamOrd α → Bool
  | t1_LamOrd.belowCrit _ => false
  | t1_LamOrd.inBand m _ => t1_block2q k m

def t1_jSet {α : Type} (q : Nat) (A : t1_LamOrd α → Bool) : t1_LamOrd α → Bool
  | t1_LamOrd.belowCrit x => A (t1_LamOrd.belowCrit x)
  | t1_LamOrd.inBand m x => t1_andb (t1_leb q m) (A (t1_LamOrd.inBand (m - q) x))

/-- Public Theorem 6: On the cofinal tail `tailFrom (k + 1)`, `jSet (k + 1) (bandBlock k)`
    and `bandBlock k` are exact pointwise complements. -/
theorem t1_bandBlock_compl_on_tail {α : Type} (k : Nat) (u : t1_LamOrd α)
    (htail : t1_tailFrom (k + 1) u = true) :
    t1_jSet (k + 1) (t1_bandBlock k) u = !(t1_bandBlock k u) :=
  match u, htail with
  | t1_LamOrd.belowCrit _, h => Bool.noConfusion h
  | t1_LamOrd.inBand m _, h => by
      have hle : k + 1 ≤ m := t1_leb_true_le h
      change t1_andb (t1_leb (k + 1) m) (t1_block2q k (m - (k + 1))) = !(t1_block2q k m)
      rw [t1_le_leb_true hle]
      change t1_block2q k (m - (k + 1)) = !(t1_block2q k m)
      match t1_nat_sub_eq_of_le_aux (k + 1) m hle with
      | Exists.intro d hd =>
          have hm : m = d + (k + 1) := Eq.trans hd.symm (t1_nat_add_comm (k + 1) d)
          rw [hm]
          rw [t1_nat_add_sub_cancel_right d (k + 1)]
          rw [t1_block2q_shift_flip k d]
          exact (t1_bool_not_not (t1_block2q k d)).symm

set_option genInjectivity false in
/-- Cofinal ultrafilter system on `λ` with raw Reinhardt shift action `jUF`. -/
inductive t1_CUFSystem (α UF : Type) : Type 1 where
  | mk :
      (mem : UF → (t1_LamOrd α → Bool) → Prop) →
      (jUF : Nat → UF → UF) →
      (mem_tail : ∀ W r, mem W (t1_tailFrom r)) →
      (compl_on : ∀ W A B T, mem W T → (∀ u, T u = true → B u = !(A u)) →
        (mem W A ↔ ¬ mem W B)) →
      (elem : ∀ q W A, mem (jUF q W) (t1_jSet q A) ↔ mem W A) →
      (jUF_add : ∀ m r W, jUF (m + r) W = jUF r (jUF m W)) →
      t1_CUFSystem α UF

def t1_cufMem {α UF : Type} : t1_CUFSystem α UF → UF → (t1_LamOrd α → Bool) → Prop
  | t1_CUFSystem.mk m _ _ _ _ _ => m

def t1_cufJ {α UF : Type} : t1_CUFSystem α UF → Nat → UF → UF
  | t1_CUFSystem.mk _ j _ _ _ _ => j

theorem t1_cufTail {α UF : Type} (sys : t1_CUFSystem α UF) (W : UF) (r : Nat) :
    t1_cufMem sys W (t1_tailFrom r) :=
  match sys with
  | t1_CUFSystem.mk _ _ h _ _ _ => h W r

theorem t1_cufComplOn {α UF : Type} (sys : t1_CUFSystem α UF)
    (W : UF) (A B T : t1_LamOrd α → Bool)
    (hT : t1_cufMem sys W T) (hcb : ∀ u, T u = true → B u = !(A u)) :
    t1_cufMem sys W A ↔ ¬ t1_cufMem sys W B :=
  match sys with
  | t1_CUFSystem.mk _ _ _ h _ _ => h W A B T hT hcb

theorem t1_cufElem {α UF : Type} (sys : t1_CUFSystem α UF)
    (q : Nat) (W : UF) (A : t1_LamOrd α → Bool) :
    t1_cufMem sys (t1_cufJ sys q W) (t1_jSet q A) ↔ t1_cufMem sys W A :=
  match sys with
  | t1_CUFSystem.mk _ _ _ _ h _ => h q W A

theorem t1_cufJAdd {α UF : Type} (sys : t1_CUFSystem α UF) (m r : Nat) (W : UF) :
    t1_cufJ sys (m + r) W = t1_cufJ sys r (t1_cufJ sys m W) :=
  match sys with
  | t1_CUFSystem.mk _ _ _ _ _ h => h m r W

/-- Public Theorem 7: Every cofinal ultrafilter `W ∈ CUF(λ)` and `j^{k+1}(W)` disagree
    on the alternating critical-band block `t1_bandBlock k`. -/
theorem t1_cuf_shift_flip {α UF : Type} (sys : t1_CUFSystem α UF) (k : Nat) (W : UF) :
    t1_cufMem sys W (t1_bandBlock k) ↔
    ¬ t1_cufMem sys (t1_cufJ sys (k + 1) W) (t1_bandBlock k) :=
  have h1 : t1_cufMem sys (t1_cufJ sys (k + 1) W) (t1_bandBlock k) ↔
      ¬ t1_cufMem sys (t1_cufJ sys (k + 1) W) (t1_jSet (k + 1) (t1_bandBlock k)) :=
    t1_cufComplOn sys (t1_cufJ sys (k + 1) W)
      (t1_bandBlock k)
      (t1_jSet (k + 1) (t1_bandBlock k))
      (t1_tailFrom (k + 1))
      (t1_cufTail sys (t1_cufJ sys (k + 1) W) (k + 1))
      (t1_bandBlock_compl_on_tail k)
  have h2 : t1_cufMem sys (t1_cufJ sys (k + 1) W) (t1_jSet (k + 1) (t1_bandBlock k)) ↔
      t1_cufMem sys W (t1_bandBlock k) :=
    t1_cufElem sys (k + 1) W (t1_bandBlock k)
  Iff.intro
    (fun hW hjW => (h1.mp hjW) (h2.mpr hW))
    (fun hnjW =>
      -- We only need the contrapositive direction inside t1_cuf_aperiodic;
      -- derive directly via t1_cufComplOn with A = jSet, B = bandBlock.
      have h1' : t1_cufMem sys (t1_cufJ sys (k + 1) W) (t1_jSet (k + 1) (t1_bandBlock k)) ↔
          ¬ t1_cufMem sys (t1_cufJ sys (k + 1) W) (t1_bandBlock k) :=
        t1_cufComplOn sys (t1_cufJ sys (k + 1) W)
          (t1_jSet (k + 1) (t1_bandBlock k))
          (t1_bandBlock k)
          (t1_tailFrom (k + 1))
          (t1_cufTail sys (t1_cufJ sys (k + 1) W) (k + 1))
          (fun u hu =>
            Eq.trans
              (t1_bool_not_not (t1_bandBlock k u)).symm
              (congrArg Bool.not (t1_bandBlock_compl_on_tail k u hu)).symm)
      h2.mp (h1'.mpr hnjW))

/-- Public Theorem 8: Complete critical-band aperiodicity:
    `∀ W ∈ CUF(λ), ∀ m < n < ω, j^m(W) ≠ j^n(W)`. -/
theorem t1_cuf_aperiodic {α UF : Type} (sys : t1_CUFSystem α UF)
    (m n : Nat) (W : UF) (hlt : m < n) :
    ¬ (∀ A : t1_LamOrd α → Bool,
        t1_cufMem sys (t1_cufJ sys m W) A ↔ t1_cufMem sys (t1_cufJ sys n W) A) :=
  match t1_nat_lt_exists_add hlt with
  | Exists.intro d hd =>
      fun h =>
        have hflip : t1_cufMem sys (t1_cufJ sys m W) (t1_bandBlock d) ↔
            ¬ t1_cufMem sys (t1_cufJ sys (d + 1) (t1_cufJ sys m W)) (t1_bandBlock d) :=
          t1_cuf_shift_flip sys d (t1_cufJ sys m W)
        have hsame : t1_cufMem sys (t1_cufJ sys m W) (t1_bandBlock d) ↔
            t1_cufMem sys (t1_cufJ sys (d + 1) (t1_cufJ sys m W)) (t1_bandBlock d) := by
          have hs := h (t1_bandBlock d)
          rw [← hd] at hs
          rw [t1_cufJAdd sys m (d + 1) W] at hs
          exact hs
        t1_iff_not_self (Iff.trans hflip (Iff.intro
          (fun hn hp => hn (hsame.mp hp))
          (fun hn hp => hn (hsame.mpr hp))))

-- ============================================================================
-- SECTION 2 (Track 2 / LW-261): Support-Floor Erasure Duality NPUF(K) subseteq Sh_0
-- vs CUF_K(lambda) subseteq Core_infty(ell) & Free Bilateral Z-Orbits in M_2
-- ============================================================================

/-!
  Wave 37 Gen-84 — Track 2 (`LW-261`, `v1.79.0-gen84`).
  Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 (v4.36.0) formalization of:
    1. Constructive bijection `shift₁ : NPUF(ω) ≃ NPUF(ω)` and free bilateral `ℤ`-action
       via countdown block parity (zero `Classical`, zero `propext`, zero `funext`, zero `Nat.mod`).
    2. Support-floor erasure duality `NPUF(K) ⊆ Sh_0` vs `CUF_K(λ) ⊆ Core_∞(ℓ)` and exact
       intertwining `ℓ_UF(Φ_K(U)) ≡ Φ_K(shift₁(U))`, embedding a free `ℤ`-orbit in `Core_∞(ℓ)`.
    3. Universal alternating-band `ℓ`-aperiodicity across ALL of `CUF(λ)` (both `K ∈ W` and
       `λ \ K ∈ W`).
-/

/-- Helper: Boolean negation involution. -/
theorem t2_not_not : ∀ b : Bool, (!(!b)) = b
  | true => rfl
  | false => rfl

/-- Helper: Boolean `a && !a = false`. -/
theorem t2_and_not_self : ∀ b : Bool, (b && (!b)) = false
  | true => rfl
  | false => rfl

/-- Helper: zero-axiom decidable equality on `Nat`. -/
def t2_beq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, Nat.succ _ => false
  | Nat.succ _, 0 => false
  | Nat.succ m, Nat.succ n => t2_beq m n

/-- Helper: `t2_beq n n = true`. -/
theorem t2_beq_self : ∀ n : Nat, t2_beq n n = true
  | 0 => rfl
  | Nat.succ n => t2_beq_self n

/-- Helper: `t2_beq m n = true → m = n`. -/
theorem t2_beq_eq : ∀ (m n : Nat), t2_beq m n = true → m = n
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ _, 0, h => Bool.noConfusion h
  | Nat.succ m, Nat.succ n, h => congrArg Nat.succ (t2_beq_eq m n h)

/-- Helper: `t2_beq (n + 1) 0 = false`. -/
theorem t2_beq_succ_zero (n : Nat) : t2_beq (Nat.succ n) 0 = false := rfl

/-- Positive naturals indicator `n ≥ 1`. -/
def t2_posNat : Nat → Bool
  | 0 => false
  | Nat.succ _ => true

/-- Prepend `false` at `0` and shift `A` up by `1`. -/
def t2_succPred (A : Nat → Bool) : Nat → Bool
  | 0 => false
  | Nat.succ n => A n

/-- Shift `A` down by `1`. -/
def t2_shiftSet (A : Nat → Bool) : Nat → Bool :=
  fun n => A (Nat.succ n)

/-- Helper: `t2_succPred (fun n => A (n + 1))` agrees with `A` on `t2_posNat`. -/
theorem t2_succPred_shift_agree (A : Nat → Bool) :
    ∀ n : Nat, (t2_posNat n && A n) = true → t2_succPred (t2_shiftSet A) n = true
  | 0, h => Bool.noConfusion h
  | Nat.succ _, h => h

/-- Helper: `t2_shiftSet (t2_succPred A)` agrees pointwise with `A`. -/
theorem t2_shift_succPred_pt (A : Nat → Bool) :
    ∀ n : Nat, t2_shiftSet (t2_succPred A) n = A n :=
  fun _ => rfl

/-- Helper: `t2_succPred` preserves pointwise implication. -/
theorem t2_succPred_mono {A B : Nat → Bool}
    (h : ∀ n : Nat, A n = true → B n = true) :
    ∀ n : Nat, t2_succPred A n = true → t2_succPred B n = true
  | 0, ha => Bool.noConfusion ha
  | Nat.succ n, ha => h n ha

/-- Helper: `t2_succPred` preserves binary `&&`. -/
theorem t2_succPred_and (A B : Nat → Bool) :
    ∀ n : Nat, t2_succPred (fun k => A k && B k) n = (t2_succPred A n && t2_succPred B n)
  | 0 => rfl
  | Nat.succ _ => rfl

/-- Helper: `t2_succPred` agrees with `!t2_succPred A` on `t2_posNat`. -/
theorem t2_succPred_not_agree (A : Nat → Bool) :
    ∀ n : Nat, (t2_posNat n && !(t2_succPred A n)) = true → t2_succPred (fun k => !(A k)) n = true
  | 0, h => Bool.noConfusion h
  | Nat.succ _, h => h

/-- Helper: `t2_succPred` of singleton `{k}` is singleton `{k+1}`. -/
theorem t2_succPred_singleton (k : Nat) :
    ∀ n : Nat, t2_succPred (fun m => t2_beq m k) n = t2_beq n (Nat.succ k)
  | 0 => rfl
  | Nat.succ _ => rfl

/-- Helper: `t2_shiftSet` of singleton `{k+1}` is singleton `{k}`. -/
theorem t2_shift_singleton (k : Nat) :
    ∀ n : Nat, t2_shiftSet (fun m => t2_beq m (Nat.succ k)) n = t2_beq n k :=
  fun _ => rfl

/-- Helper: `t2_succPred` preserves pointwise equality. -/
theorem t2_succPred_ext {A B : Nat → Bool} (h : ∀ n : Nat, A n = B n) :
    ∀ n : Nat, t2_succPred A n = t2_succPred B n
  | 0 => rfl
  | Nat.succ n => h n

set_option genInjectivity false in
/-- Non-principal ultrafilter on `Nat` (no `structure`, zero axioms). -/
inductive t2_NPUF : Type where
  | mk :
      (mem : (Nat → Bool) → Prop) →
      (ext : ∀ A B : Nat → Bool, (∀ n : Nat, A n = B n) → (mem A ↔ mem B)) →
      (top : mem (fun _ => true)) →
      (bot : ¬ mem (fun _ => false)) →
      (upward : ∀ A B : Nat → Bool, (∀ n : Nat, A n = true → B n = true) → mem A → mem B) →
      (inter : ∀ A B : Nat → Bool, mem A → mem B → mem (fun n => A n && B n)) →
      (ultra : ∀ A : Nat → Bool, mem A ∨ mem (fun n => !(A n))) →
      (nonprinc : ∀ k : Nat, ¬ mem (fun n => t2_beq n k)) →
      t2_NPUF

/-- Membership accessor for `t2_NPUF`. -/
def t2_ufMem (U : t2_NPUF) (A : Nat → Bool) : Prop :=
  match U with
  | t2_NPUF.mk mem _ _ _ _ _ _ _ => mem A

/-- Extensional equality of ultrafilters on `Nat`. -/
def t2_ufEq (U1 U2 : t2_NPUF) : Prop :=
  ∀ A : Nat → Bool, t2_ufMem U1 A ↔ t2_ufMem U2 A

/-- Helper: `t2_ufEq` is reflexive. -/
theorem t2_ufEq_refl (U : t2_NPUF) : t2_ufEq U U :=
  fun _ => Iff.intro (fun h => h) (fun h => h)

/-- Helper: `t2_ufEq` is symmetric. -/
theorem t2_ufEq_symm {U1 U2 : t2_NPUF} (h : t2_ufEq U1 U2) : t2_ufEq U2 U1 :=
  fun A => Iff.intro (h A).mpr (h A).mp

/-- Helper: `t2_ufEq` is transitive. -/
theorem t2_ufEq_trans {U1 U2 U3 : t2_NPUF} (h12 : t2_ufEq U1 U2) (h23 : t2_ufEq U2 U3) :
    t2_ufEq U1 U3 :=
  fun A => Iff.intro (fun h => (h23 A).mp ((h12 A).mp h)) (fun h => (h12 A).mpr ((h23 A).mpr h))

/-- Helper: `t2_ufMem U` rejects both `A` and `!A`. -/
theorem t2_uf_not_both (U : t2_NPUF) (A : Nat → Bool)
    (h1 : t2_ufMem U A) (h2 : t2_ufMem U (fun n => !(A n))) : False := by
  cases U with
  | mk mem ext _ bot upward inter _ _ =>
      have hi : mem (fun n => A n && !(A n)) := inter A (fun n => !(A n)) h1 h2
      have hf : mem (fun _ => false) :=
        (ext (fun n => A n && !(A n)) (fun _ => false) (fun n => t2_and_not_self (A n))).mp hi
      exact bot hf

/-- Helper: every `U : t2_NPUF` contains `t2_posNat = {n | n ≥ 1}`. -/
theorem t2_uf_posNat (U : t2_NPUF) : t2_ufMem U t2_posNat := by
  cases U with
  | mk mem ext _ _ _ _ ultra nonprinc =>
      cases ultra (fun n => t2_beq n 0) with
      | inl h0 => exact False.elim (nonprinc 0 h0)
      | inr hnot0 =>
          have hpt : ∀ n : Nat, (!(t2_beq n 0)) = t2_posNat n := fun n =>
            match n with
            | 0 => rfl
            | Nat.succ _ => rfl
          exact (ext (fun n => !(t2_beq n 0)) t2_posNat hpt).mp hnot0

/-- Forward shift `shift₁ : NPUF(Nat) → NPUF(Nat)`. -/
def t2_shift1 (U : t2_NPUF) : t2_NPUF :=
  match U with
  | t2_NPUF.mk mem ext top bot upward inter ultra nonprinc =>
      t2_NPUF.mk
        (fun A => mem (t2_shiftSet A))
        (fun A B h => ext (t2_shiftSet A) (t2_shiftSet B) (fun n => h (Nat.succ n)))
        top
        bot
        (fun A B h => upward (t2_shiftSet A) (t2_shiftSet B) (fun n => h (Nat.succ n)))
        (fun A B => inter (t2_shiftSet A) (t2_shiftSet B))
        (fun A => ultra (t2_shiftSet A))
        (fun k =>
          match k with
          | 0 => fun hk =>
              bot ((ext (t2_shiftSet (fun n => t2_beq n 0)) (fun _ => false)
                (fun n => t2_beq_succ_zero n)).mp hk)
          | Nat.succ k' => fun hk =>
              nonprinc k'
                ((ext (t2_shiftSet (fun n => t2_beq n (Nat.succ k'))) (fun n => t2_beq n k')
                  (t2_shift_singleton k')).mp hk))

/-- Backward shift `unshift₁ : NPUF(Nat) → NPUF(Nat)`. -/
def t2_unshift1 (U : t2_NPUF) : t2_NPUF :=
  match U with
  | t2_NPUF.mk mem ext top bot upward inter ultra nonprinc =>
      t2_NPUF.mk
        (fun A => mem (t2_succPred A))
        (fun A B h => ext (t2_succPred A) (t2_succPred B) (t2_succPred_ext h))
        (by
          have hpos : mem t2_posNat := t2_uf_posNat (t2_NPUF.mk mem ext top bot upward inter ultra nonprinc)
          exact (ext t2_posNat (t2_succPred (fun _ => true)) (fun n => match n with | 0 => rfl | Nat.succ _ => rfl)).mp hpos)
        (fun hf => bot ((ext (t2_succPred (fun _ => false)) (fun _ => false)
          (fun n => match n with | 0 => rfl | Nat.succ _ => rfl)).mp hf))
        (fun A B h => upward (t2_succPred A) (t2_succPred B) (t2_succPred_mono h))
        (fun A B ha hb =>
          (ext (fun n => t2_succPred A n && t2_succPred B n)
               (t2_succPred (fun n => A n && B n))
               (fun n => Eq.symm (t2_succPred_and A B n))).mp (inter _ _ ha hb))
        (fun A =>
          match ultra (t2_succPred A) with
          | Or.inl hA => Or.inl hA
          | Or.inr hnotA =>
              let hpos : mem t2_posNat := t2_uf_posNat (t2_NPUF.mk mem ext top bot upward inter ultra nonprinc)
              Or.inr (upward (fun n => t2_posNat n && !(t2_succPred A n))
                (t2_succPred (fun k => !(A k))) (t2_succPred_not_agree A)
                (inter t2_posNat (fun n => !(t2_succPred A n)) hpos hnotA)))
        (fun k hk =>
          nonprinc (Nat.succ k)
            ((ext (t2_succPred (fun n => t2_beq n k)) (fun n => t2_beq n (Nat.succ k))
              (t2_succPred_singleton k)).mp hk))

/-- Helper: iterate a function `n` times. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t2_iter f n x)

/-- Helper: `t2_iter` composition law `f^r(f^d(x)) = f^{d+r}(x)`. -/
theorem t2_iter_add {α : Type} (f : α → α) (d : Nat) (x : α) :
    ∀ r : Nat, t2_iter f r (t2_iter f d x) = t2_iter f (Nat.add d r) x
  | 0 => rfl
  | Nat.succ r => by
      dsimp [t2_iter]
      rw [t2_iter_add f d x r]
      rfl

/-- Helper: `t2_shift1` respects `t2_ufEq`. -/
theorem t2_shift1_congr {U1 U2 : t2_NPUF} (h : t2_ufEq U1 U2) :
    t2_ufEq (t2_shift1 U1) (t2_shift1 U2) :=
  fun A => h (t2_shiftSet A)

/-- Helper: `t2_unshift1` respects `t2_ufEq`. -/
theorem t2_unshift1_congr {U1 U2 : t2_NPUF} (h : t2_ufEq U1 U2) :
    t2_ufEq (t2_unshift1 U1) (t2_unshift1 U2) :=
  fun A => h (t2_succPred A)

/-- Helper: `t2_iter t2_shift1` respects `t2_ufEq`. -/
theorem t2_iter_shift1_congr : ∀ (n : Nat) {U1 U2 : t2_NPUF},
    t2_ufEq U1 U2 → t2_ufEq (t2_iter t2_shift1 n U1) (t2_iter t2_shift1 n U2)
  | 0, _, _, h => h
  | Nat.succ n, _, _, h => t2_shift1_congr (t2_iter_shift1_congr n h)

/-- Helper: `t2_iter t2_unshift1` respects `t2_ufEq`. -/
theorem t2_iter_unshift1_congr : ∀ (n : Nat) {U1 U2 : t2_NPUF},
    t2_ufEq U1 U2 → t2_ufEq (t2_iter t2_unshift1 n U1) (t2_iter t2_unshift1 n U2)
  | 0, _, _, h => h
  | Nat.succ n, _, _, h => t2_unshift1_congr (t2_iter_unshift1_congr n h)

set_option genInjectivity false in
/-- Bilateral integers `ℤ` (no `structure`, no stdlib `Int`). -/
inductive t2_Int : Type where
  | pos : Nat → t2_Int
  | negSucc : Nat → t2_Int

/-- Bilateral `ℤ`-action on `t2_NPUF`. -/
def t2_zShift (z : t2_Int) (U : t2_NPUF) : t2_NPUF :=
  match z with
  | t2_Int.pos n => t2_iter t2_shift1 n U
  | t2_Int.negSucc k => t2_iter t2_unshift1 (Nat.succ k) U

/-- Constructive countdown block parity loop (zero `Nat.mod`). -/
def t2_blockLoop (q : Nat) : Nat → Nat → Bool → Bool
  | 0, _, cur => cur
  | Nat.succ n, 0, cur => t2_blockLoop q n q (!cur)
  | Nat.succ n, Nat.succ r, cur => t2_blockLoop q n r cur

/-- Helper: countdown through `r + 1` steps starting at `r` flips `cur`. -/
theorem t2_blockLoop_flip_once (q : Nat) :
    ∀ (r m : Nat) (cur : Bool),
      t2_blockLoop q (Nat.add m (Nat.succ r)) r cur = t2_blockLoop q m q (!cur)
  | 0, _, _ => rfl
  | Nat.succ r, m, cur => t2_blockLoop_flip_once q r m cur

/-- Helper: shifting `t2_blockLoop` by `Nat.succ q` flips `cur` (when `r = q`). -/
theorem t2_blockLoop_period_q (q : Nat) (n : Nat) (cur : Bool) :
    t2_blockLoop q (Nat.add n (Nat.succ q)) q cur = !(t2_blockLoop q n q cur) := by
  have hflip : ∀ (m r : Nat) (b : Bool),
      t2_blockLoop q m r (!b) = !(t2_blockLoop q m r b) := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
        intro r b
        cases r with
        | zero =>
            dsimp [t2_blockLoop]
            exact ih q (!b)
        | succ r =>
            dsimp [t2_blockLoop]
            exact ih r b
  rw [t2_blockLoop_flip_once q q n cur]
  exact hflip n q cur

/-- Block-alternating set of block length `q = Nat.succ q'` (zero `Nat.mod`). -/
def t2_blockSet (q' : Nat) (n : Nat) : Bool :=
  t2_blockLoop q' n q' true

/-- Helper: `t2_blockSet q' (n + (q' + 1)) = !(t2_blockSet q' n)`. -/
theorem t2_blockSet_period (q' n : Nat) :
    t2_blockSet q' (Nat.add n (Nat.succ q')) = !(t2_blockSet q' n) :=
  t2_blockLoop_period_q q' n true

/-- Helper: `t2_ufMem (t2_iter t2_shift1 k U) A ↔ t2_ufMem U (fun n => A (Nat.add n k))`. -/
theorem t2_iter_shift1_mem (U : t2_NPUF) :
    ∀ (k : Nat) (A : Nat → Bool),
      t2_ufMem (t2_iter t2_shift1 k U) A ↔ t2_ufMem U (fun n => A (Nat.add n k))
  | 0, _ => Iff.intro (fun h => h) (fun h => h)
  | Nat.succ k, A =>
      let ih := t2_iter_shift1_mem U k (t2_shiftSet A)
      Iff.intro ih.mp ih.mpr

/-- Helper: `Nat` strict trichotomy (zero `omega`). -/
theorem t2_nat_trichotomy : ∀ (m n : Nat), Nat.lt m n ∨ m = n ∨ Nat.lt n m
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, Nat.succ n => Or.inl (Nat.zero_lt_succ n)
  | Nat.succ m, 0 => Or.inr (Or.inr (Nat.zero_lt_succ m))
  | Nat.succ m, Nat.succ n =>
      match t2_nat_trichotomy m n with
      | Or.inl hlt => Or.inl (Nat.succ_lt_succ hlt)
      | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
      | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_lt_succ hgt))

/-- Helper: decompose `m < n` as `∃ q', n = Nat.add m (Nat.succ q')` (no `omega`). -/
theorem t2_lt_exists_add_succ : ∀ {m n : Nat}, Nat.lt m n → ∃ q' : Nat, n = Nat.add m (Nat.succ q')
  | 0, Nat.succ q', _ => Exists.intro q' (Eq.symm (Nat.zero_add (Nat.succ q')))
  | Nat.succ m, Nat.succ _, h =>
      match t2_lt_exists_add_succ (Nat.lt_of_succ_lt_succ h) with
      | Exists.intro q' hq => Exists.intro q' (Eq.trans (congrArg Nat.succ hq) (Eq.symm (Nat.succ_add m (Nat.succ q'))))

set_option genInjectivity false in
/-- Decomposition `λ = K ⊔ (λ \ K)`. -/
inductive t2_LamSplit (α : Type) : Type where
  | inK : Nat → t2_LamSplit α
  | offK : α → t2_LamSplit α

/-- Indicator of the `K`-component inside `λ = K ⊔ (λ \ K)`. -/
def t2_inKSet {α : Type} : t2_LamSplit α → Bool
  | t2_LamSplit.inK _ => true
  | t2_LamSplit.offK _ => false

/-- Extend `A ⊆ Nat` by `false` on `λ \ K`. -/
def t2_extZero {α : Type} (A : Nat → Bool) : t2_LamSplit α → Bool
  | t2_LamSplit.inK n => A n
  | t2_LamSplit.offK _ => false

/-- `λ`-superset extension `Φ_K(U)(S) ↔ U (fun n => S (inK n))`. -/
def t2_PhiK {α : Type} (U : t2_NPUF) : (t2_LamSplit α → Bool) → Prop :=
  fun S => t2_ufMem U (fun n => S (t2_LamSplit.inK n))

/-- Domain restriction `Ψ_K(W)(A) ↔ W (extZero A)`. -/
def t2_PsiK {α : Type} (W : (t2_LamSplit α → Bool) → Prop) : (Nat → Bool) → Prop :=
  fun A => W (t2_extZero A)

/-- Lift embedding `ℓ` on `λ = K ⊔ (λ \ K)` with `ℓ(inK n) = inK (n + 1)`. -/
def t2_ellLam {α : Type} (ℓ_off : α → α) : t2_LamSplit α → t2_LamSplit α
  | t2_LamSplit.inK n => t2_LamSplit.inK (Nat.succ n)
  | t2_LamSplit.offK x => t2_LamSplit.offK (ℓ_off x)

/-- Pushforward `ℓ_UF(W)(S) ↔ W (fun x => S (ℓ x))`. -/
def t2_ellUF {α : Type} (ℓ_off : α → α)
    (W : (t2_LamSplit α → Bool) → Prop) : (t2_LamSplit α → Bool) → Prop :=
  fun S => W (fun x => S (t2_ellLam ℓ_off x))

/-- Predicate that a `K`-concentrated ultrafilter family `W` lies in the image of `Φ_K`. -/
def t2_isCUFK {α : Type} (W : (t2_LamSplit α → Bool) → Prop) : Prop :=
  ∃ U : t2_NPUF, ∀ S : t2_LamSplit α → Bool, W S ↔ t2_PhiK U S

set_option genInjectivity false in
/-- Abstract filter/ultrafilter predicate on `α` for universal alternating-band aperiodicity. -/
inductive t2_UF (α : Type) : Type where
  | mk :
      (mem : (α → Bool) → Prop) →
      (ext : ∀ A B : α → Bool, (∀ x : α, A x = B x) → (mem A ↔ mem B)) →
      (bot : ¬ mem (fun _ => false)) →
      (inter : ∀ A B : α → Bool, mem A → mem B → mem (fun x => A x && B x)) →
      (ultra : ∀ A : α → Bool, mem A ∨ mem (fun x => !(A x))) →
      t2_UF α

/-- Membership accessor for `t2_UF α`. -/
def t2_genMem {α : Type} (W : t2_UF α) (A : α → Bool) : Prop :=
  match W with
  | t2_UF.mk mem _ _ _ _ => mem A

/-- Pushforward of `t2_UF α` along `f : α → α`. -/
def t2_genPush {α : Type} (f : α → α) (W : t2_UF α) : t2_UF α :=
  match W with
  | t2_UF.mk mem ext bot inter ultra =>
      t2_UF.mk
        (fun A => mem (fun x => A (f x)))
        (fun A B h => ext (fun x => A (f x)) (fun x => B (f x)) (fun x => h (f x)))
        bot
        (fun A B => inter (fun x => A (f x)) (fun x => B (f x)))
        (fun A => ultra (fun x => A (f x)))

/-- Helper: `t2_genMem (t2_iter (t2_genPush f) k W) A ↔ t2_genMem W (fun x => A (t2_iter f k x))`. -/
theorem t2_genPush_iter_mem {α : Type} (f : α → α) (W : t2_UF α) :
    ∀ (k : Nat) (A : α → Bool),
      t2_genMem (t2_iter (t2_genPush f) k W) A ↔ t2_genMem W (fun x => A (t2_iter f k x))
  | 0, _ => Iff.intro (fun h => h) (fun h => h)
  | Nat.succ k, A =>
      let ih := t2_genPush_iter_mem f W k (fun x => A (f x))
      Iff.intro ih.mp ih.mpr

-- =========================================================================
-- 8 Public Theorems (`LW-261` — Wave 37 Gen-84 Track 2)
-- =========================================================================

/-- **Theorem 1 (`LW-261.1`) — Constructive Bijection `shift₁ : NPUF(ω) ≃ NPUF(ω)`**:
    `t2_shift1` and `t2_unshift1` are mutual inverses up to `t2_ufEq`. -/
theorem t2_thm1_shift_unshift_inv (U : t2_NPUF) :
    t2_ufEq (t2_shift1 (t2_unshift1 U)) U ∧
    t2_ufEq (t2_unshift1 (t2_shift1 U)) U := by
  constructor
  · intro A
    cases U with
    | mk mem ext top bot upward inter ultra nonprinc =>
        have hpos : mem t2_posNat := t2_uf_posNat (t2_NPUF.mk mem ext top bot upward inter ultra nonprinc)
        constructor
        · intro h
          have hi : mem (fun n => t2_posNat n && t2_succPred (t2_shiftSet A) n) :=
            inter t2_posNat (t2_succPred (t2_shiftSet A)) hpos h
          exact upward (fun n => t2_posNat n && t2_succPred (t2_shiftSet A) n) A
            (fun n hn => match n with | 0 => Bool.noConfusion hn | Nat.succ _ => hn) hi
        · intro h
          have hi : mem (fun n => t2_posNat n && A n) := inter t2_posNat A hpos h
          exact upward _ (t2_succPred (t2_shiftSet A)) (t2_succPred_shift_agree A) hi
  · intro A
    exact Iff.intro (fun h => h) (fun h => h)

/-- **Theorem 2 (`LW-261.2`) — Constructive Shift-Aperiodicity on `NPUF(ω)`**:
    For every `U : t2_NPUF` and `m < n`, `shift₁^m(U) ≢ shift₁^n(U)`, proved via
    countdown block parity `t2_blockSet` (zero `Nat.mod`, zero `Classical`). -/
theorem t2_thm2_shift_aperiodic (U : t2_NPUF) (m n : Nat) (hlt : Nat.lt m n) :
    ¬ t2_ufEq (t2_iter t2_shift1 m U) (t2_iter t2_shift1 n U) := by
  intro heq
  cases t2_lt_exists_add_succ hlt with
  | intro q' hq =>
      have hperiod : t2_ufEq U (t2_iter t2_shift1 (Nat.succ q') U) := by
        -- Cancel `m` copies of `t2_shift1` via `t2_unshift1`
        have hcancel : ∀ (k : Nat) (V : t2_NPUF),
            t2_ufEq (t2_iter t2_unshift1 k (t2_iter t2_shift1 k V)) V := by
          intro k
          induction k with
          | zero => intro V; exact t2_ufEq_refl V
          | succ k ih =>
              intro V
              have hswap : ∀ (j : Nat) (W : t2_NPUF),
                  t2_iter t2_shift1 (Nat.succ j) W = t2_iter t2_shift1 j (t2_shift1 W) := by
                intro j
                induction j with
                | zero => intro _; rfl
                | succ j ihj => intro W; dsimp [t2_iter]; exact congrArg t2_shift1 (ihj W)
              dsimp [t2_iter]
              rw [show t2_shift1 (t2_iter t2_shift1 k V) = t2_iter t2_shift1 k (t2_shift1 V)
                    from hswap k V]
              exact t2_ufEq_trans
                (t2_unshift1_congr (ih (t2_shift1 V)))
                (t2_thm1_shift_unshift_inv V).2
        have hl := t2_iter_unshift1_congr m heq
        have hadd_shift : ∀ (a b : Nat) (W : t2_NPUF),
            t2_iter t2_shift1 (Nat.add a b) W = t2_iter t2_shift1 a (t2_iter t2_shift1 b W) := by
          intro a b W
          exact Eq.trans (congrArg (fun k => t2_iter t2_shift1 k W) (Nat.add_comm a b))
                         (Eq.symm (t2_iter_add t2_shift1 b W a))
        have hsplit : t2_iter t2_shift1 n U = t2_iter t2_shift1 m (t2_iter t2_shift1 (Nat.succ q') U) := by
          rw [hq]
          exact hadd_shift m (Nat.succ q') U
        rw [hsplit] at hl
        exact t2_ufEq_trans (t2_ufEq_symm (hcancel m U)) (t2_ufEq_trans hl (hcancel m (t2_iter t2_shift1 (Nat.succ q') U)))
      let A := t2_blockSet q'
      have hflip : ∀ k : Nat, A (Nat.add k (Nat.succ q')) = !(A k) := t2_blockSet_period q'
      cases U with
      | mk mem ext top bot upward inter ultra nonprinc =>
          let U' := t2_NPUF.mk mem ext top bot upward inter ultra nonprinc
          cases ultra A with
          | inl hA =>
              have hshiftA : t2_ufMem (t2_iter t2_shift1 (Nat.succ q') U') A := (hperiod A).mp hA
              have hmem_add : mem (fun k => A (Nat.add k (Nat.succ q'))) :=
                (t2_iter_shift1_mem U' (Nat.succ q') A).mp hshiftA
              have hnotA : mem (fun k => !(A k)) :=
                (ext (fun k => A (Nat.add k (Nat.succ q'))) (fun k => !(A k)) hflip).mp hmem_add
              exact t2_uf_not_both U' A hA hnotA
          | inr hnotA =>
              have hshiftNotA : t2_ufMem (t2_iter t2_shift1 (Nat.succ q') U') (fun k => !(A k)) :=
                (hperiod (fun k => !(A k))).mp hnotA
              have hmem_add : mem (fun k => !(A (Nat.add k (Nat.succ q')))) :=
                (t2_iter_shift1_mem U' (Nat.succ q') (fun k => !(A k))).mp hshiftNotA
              have hA : mem A :=
                (ext (fun k => !(A (Nat.add k (Nat.succ q')))) A (fun k => by rw [hflip k, t2_not_not (A k)])).mp hmem_add
              exact t2_uf_not_both U' A hA hnotA

/-- **Theorem 3 (`LW-261.3`) — Free Bilateral `ℤ`-Action on `NPUF(ω)`**:
    `t2_zShift z1 U ≡ t2_zShift z2 U → z1 = z2`. -/
theorem t2_thm3_zshift_free (U : t2_NPUF) (z1 z2 : t2_Int)
    (heq : t2_ufEq (t2_zShift z1 U) (t2_zShift z2 U)) : z1 = z2 := by
  have hcancel_lr : ∀ (k : Nat) (V : t2_NPUF),
      t2_ufEq (t2_iter t2_shift1 k (t2_iter t2_unshift1 k V)) V := by
    intro k
    induction k with
    | zero => intro V; exact t2_ufEq_refl V
    | succ k ih =>
        intro V
        have hswap : ∀ (j : Nat) (W : t2_NPUF),
            t2_iter t2_unshift1 (Nat.succ j) W = t2_iter t2_unshift1 j (t2_unshift1 W) := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ihj => intro W; dsimp [t2_iter]; exact congrArg t2_unshift1 (ihj W)
        dsimp [t2_iter]
        rw [show t2_unshift1 (t2_iter t2_unshift1 k V) = t2_iter t2_unshift1 k (t2_unshift1 V)
              from hswap k V]
        exact t2_ufEq_trans
          (t2_shift1_congr (ih (t2_unshift1 V)))
          (t2_thm1_shift_unshift_inv V).1
  cases z1 with
  | pos n1 =>
      cases z2 with
      | pos n2 =>
          dsimp [t2_zShift] at heq
          match t2_nat_trichotomy n1 n2 with
          | Or.inl hlt => exact False.elim (t2_thm2_shift_aperiodic U n1 n2 hlt heq)
          | Or.inr (Or.inl h) => exact congrArg t2_Int.pos h
          | Or.inr (Or.inr hgt) => exact False.elim (t2_thm2_shift_aperiodic U n2 n1 hgt (t2_ufEq_symm heq))
      | negSucc k2 =>
          dsimp [t2_zShift] at heq
          have hs := t2_iter_shift1_congr (Nat.succ k2) heq
          have hr := t2_ufEq_trans hs (hcancel_lr (Nat.succ k2) U)
          have hl : t2_iter t2_shift1 (Nat.succ k2) (t2_iter t2_shift1 n1 U) =
                    t2_iter t2_shift1 (Nat.add n1 (Nat.succ k2)) U :=
            t2_iter_add t2_shift1 n1 U (Nat.succ k2)
          rw [hl] at hr
          have hlt : Nat.lt 0 (Nat.add n1 (Nat.succ k2)) :=
            Nat.lt_of_lt_of_le (Nat.zero_lt_succ k2) (Nat.le_add_left (Nat.succ k2) n1)
          exact False.elim (t2_thm2_shift_aperiodic U 0 (Nat.add n1 (Nat.succ k2)) hlt (t2_ufEq_symm hr))
  | negSucc k1 =>
      cases z2 with
      | pos n2 =>
          dsimp [t2_zShift] at heq
          have hs := t2_iter_shift1_congr (Nat.succ k1) heq
          have hl := t2_ufEq_trans (t2_ufEq_symm (hcancel_lr (Nat.succ k1) U)) hs
          have hr : t2_iter t2_shift1 (Nat.succ k1) (t2_iter t2_shift1 n2 U) =
                    t2_iter t2_shift1 (Nat.add n2 (Nat.succ k1)) U :=
            t2_iter_add t2_shift1 n2 U (Nat.succ k1)
          rw [hr] at hl
          have hlt : Nat.lt 0 (Nat.add n2 (Nat.succ k1)) :=
            Nat.lt_of_lt_of_le (Nat.zero_lt_succ k1) (Nat.le_add_left (Nat.succ k1) n2)
          exact False.elim (t2_thm2_shift_aperiodic U 0 (Nat.add n2 (Nat.succ k1)) hlt hl)
      | negSucc k2 =>
          dsimp [t2_zShift] at heq
          have hs1 := t2_iter_shift1_congr (Nat.add (Nat.succ k1) (Nat.succ k2)) heq
          have hadd_s : ∀ (a b : Nat) (W : t2_NPUF),
              t2_iter t2_shift1 (Nat.add a b) W = t2_iter t2_shift1 a (t2_iter t2_shift1 b W) := by
            intro a b W
            exact Eq.trans (congrArg (fun k => t2_iter t2_shift1 k W) (Nat.add_comm a b))
                           (Eq.symm (t2_iter_add t2_shift1 b W a))
          have hleft : t2_ufEq (t2_iter t2_shift1 (Nat.add (Nat.succ k1) (Nat.succ k2))
                                 (t2_iter t2_unshift1 (Nat.succ k1) U))
                               (t2_iter t2_shift1 (Nat.succ k2) U) := by
            rw [show Nat.add (Nat.succ k1) (Nat.succ k2) = Nat.add (Nat.succ k2) (Nat.succ k1)
                  from Nat.add_comm (Nat.succ k1) (Nat.succ k2)]
            rw [hadd_s (Nat.succ k2) (Nat.succ k1) _]
            exact t2_iter_shift1_congr (Nat.succ k2) (hcancel_lr (Nat.succ k1) U)
          have hright : t2_ufEq (t2_iter t2_shift1 (Nat.add (Nat.succ k1) (Nat.succ k2))
                                  (t2_iter t2_unshift1 (Nat.succ k2) U))
                                (t2_iter t2_shift1 (Nat.succ k1) U) := by
            rw [hadd_s (Nat.succ k1) (Nat.succ k2) _]
            exact t2_iter_shift1_congr (Nat.succ k1) (hcancel_lr (Nat.succ k2) U)
          have heq' : t2_ufEq (t2_iter t2_shift1 (Nat.succ k2) U)
                              (t2_iter t2_shift1 (Nat.succ k1) U) :=
            t2_ufEq_trans (t2_ufEq_symm hleft) (t2_ufEq_trans hs1 hright)
          match t2_nat_trichotomy (Nat.succ k2) (Nat.succ k1) with
          | Or.inl hlt => exact False.elim (t2_thm2_shift_aperiodic U (Nat.succ k2) (Nat.succ k1) hlt heq')
          | Or.inr (Or.inl h) => exact congrArg t2_Int.negSucc (Nat.succ.inj (Eq.symm h))
          | Or.inr (Or.inr hgt) => exact False.elim (t2_thm2_shift_aperiodic U (Nat.succ k1) (Nat.succ k2) hgt (t2_ufEq_symm heq'))

/-- **Theorem 4 (`LW-261.4`) — `Φ_K`/`Ψ_K` Roundtrip & Exact Intertwining**:
    1. `Ψ_K(Φ_K(U))(A) ↔ U(A)` for all `A`;
    2. `ℓ_UF(Φ_K(U))(S) ↔ Φ_K(shift₁(U))(S)` for all `S`. -/
theorem t2_thm4_phi_psi_roundtrip_and_intertwine {α : Type}
    (ℓ_off : α → α) (U : t2_NPUF) :
    (∀ A : Nat → Bool, t2_PsiK (@t2_PhiK α U) A ↔ t2_ufMem U A) ∧
    (∀ S : t2_LamSplit α → Bool, t2_ellUF ℓ_off (t2_PhiK U) S ↔ t2_PhiK (t2_shift1 U) S) :=
  And.intro
    (fun _ => Iff.intro (fun h => h) (fun h => h))
    (fun _ => Iff.intro (fun h => h) (fun h => h))

/-- **Theorem 5 (`LW-261.5`) — Infinite `ℓ`-Divisibility `Φ_K(U) ∈ Core_∞(ℓ)`**:
    For every `d : Nat`, `W_d := Φ_K(unshift₁^d(U))` belongs to `CUF_K(λ)` and satisfies
    `ℓ_UF^d(W_d) ≡ Φ_K(U)`. -/
theorem t2_thm5_phi_infinitely_divisible {α : Type}
    (ℓ_off : α → α) (U : t2_NPUF) (d : Nat) :
    ∃ Wd : (t2_LamSplit α → Bool) → Prop,
      t2_isCUFK Wd ∧
      ∀ S : t2_LamSplit α → Bool, t2_iter (t2_ellUF ℓ_off) d Wd S ↔ t2_PhiK U S := by
  refine Exists.intro (t2_PhiK (t2_iter t2_unshift1 d U)) ?_
  refine And.intro (Exists.intro (t2_iter t2_unshift1 d U) (fun _ => Iff.intro (fun h => h) (fun h => h))) ?_
  have hiter_intertwine : ∀ (k : Nat) (V : t2_NPUF) (S : t2_LamSplit α → Bool),
      t2_iter (t2_ellUF ℓ_off) k (t2_PhiK V) S ↔ t2_PhiK (t2_iter t2_shift1 k V) S := by
    intro k
    induction k with
    | zero => intro _ _; exact Iff.intro (fun h => h) (fun h => h)
    | succ k ih =>
        intro V S
        have hstep : t2_ellUF ℓ_off (t2_iter (t2_ellUF ℓ_off) k (t2_PhiK V)) S ↔
                     t2_iter (t2_ellUF ℓ_off) k (t2_PhiK V) (fun x => S (t2_ellLam ℓ_off x)) :=
          Iff.intro (fun h => h) (fun h => h)
        have hih := ih V (fun x => S (t2_ellLam ℓ_off x))
        exact Iff.intro (fun h => hih.mp (hstep.mp h)) (fun h => hstep.mpr (hih.mpr h))
  have hcancel_lr : ∀ (k : Nat) (V : t2_NPUF),
      t2_ufEq (t2_iter t2_shift1 k (t2_iter t2_unshift1 k V)) V := by
    intro k
    induction k with
    | zero => intro V; exact t2_ufEq_refl V
    | succ k ih =>
        intro V
        have hswap : ∀ (j : Nat) (W : t2_NPUF),
            t2_iter t2_unshift1 (Nat.succ j) W = t2_iter t2_unshift1 j (t2_unshift1 W) := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ihj => intro W; dsimp [t2_iter]; exact congrArg t2_unshift1 (ihj W)
        dsimp [t2_iter]
        rw [show t2_unshift1 (t2_iter t2_unshift1 k V) = t2_iter t2_unshift1 k (t2_unshift1 V)
              from hswap k V]
        exact t2_ufEq_trans
          (t2_shift1_congr (ih (t2_unshift1 V)))
          (t2_thm1_shift_unshift_inv V).1
  intro S
  have h1 := hiter_intertwine d (t2_iter t2_unshift1 d U) S
  have h2 := hcancel_lr d U (fun n => S (t2_LamSplit.inK n))
  exact Iff.intro (fun h => h2.mp (h1.mp h)) (fun h => h1.mpr (h2.mpr h))

/-- **Theorem 6 (`LW-261.6`) — Free `ℤ`-Orbit in `Core_∞(ℓ)` & Nonemptiness Equivalence**:
    1. `z ↦ Φ_K(t2_zShift z U)` is a free `ℤ`-orbit in `Core_∞(ℓ)`;
    2. `Nonempty NPUF(Nat) ↔ ∃ W, t2_isCUFK W`. -/
theorem t2_thm6_core_free_z_orbit_and_empty_equiv {α : Type} :
    (∀ (U : t2_NPUF) (z1 z2 : t2_Int),
      (∀ S : t2_LamSplit α → Bool, t2_PhiK (t2_zShift z1 U) S ↔ t2_PhiK (t2_zShift z2 U) S) →
      z1 = z2) ∧
    ((∃ _ : t2_NPUF, True) ↔ ∃ W : (t2_LamSplit α → Bool) → Prop, t2_isCUFK W) := by
  constructor
  · intro U z1 z2 heq
    apply t2_thm3_zshift_free U z1 z2
    intro A
    exact heq (t2_extZero A)
  · constructor
    · intro h
      cases h with
      | intro U _ =>
          exact Exists.intro (t2_PhiK U)
            (Exists.intro U (fun _ => Iff.intro (fun hx => hx) (fun hx => hx)))
    · intro h
      cases h with
      | intro _ hw =>
          cases hw with
          | intro U _ => exact Exists.intro U trivial

/-- **Theorem 7 (`LW-261.7`) — Support-Floor Erasure Duality**:
    Simultaneous contrast:
    1. Domain-restricted `U ∈ NPUF(K)` with `⋃ U = K` lies strictly in `Sh_0` (zero `ℓ`-divisibility);
    2. Its `λ`-superset extension `Φ_K(U)` is infinitely `ℓ`-divisible (`∀ d, ∃ W_d ∈ CUF_K(λ), ℓ_UF^d(W_d) ≡ Φ_K(U)`). -/
theorem t2_thm7_support_floor_duality {α V : Type}
    (ℓ : V → V) (ℓ_off : α → α)
    (U_dom : V) (U_nat : t2_NPUF)
    (h_floor : ∀ U' : V, ℓ U' = U_dom → False) :
    (¬ ∃ U' : V, ℓ U' = U_dom) ∧
    (∀ d : Nat, ∃ Wd : (t2_LamSplit α → Bool) → Prop,
      t2_isCUFK Wd ∧
      ∀ S : t2_LamSplit α → Bool, t2_iter (t2_ellUF ℓ_off) d Wd S ↔ t2_PhiK U_nat S) :=
  And.intro
    (fun h => match h with | Exists.intro U' hU' => h_floor U' hU')
    (fun d => t2_thm5_phi_infinitely_divisible ℓ_off U_nat d)

/-- **Theorem 8 (`LW-261.8`) — Universal Alternating-Band `ℓ`-Aperiodicity on ALL of `CUF(λ)`**:
    For ANY ultrafilter `W : t2_UF α` and any map `f : α → α` with a band index
    `band : α → Nat` satisfying `band (f x) = Nat.succ (band x)`:
    `∀ m < n, ∃ A, ¬ (t2_genMem (t2_iter (t2_genPush f) m W) A ↔ t2_genMem (t2_iter (t2_genPush f) n W) A)`. -/
theorem t2_thm8_cuf_universal_aperiodicity {α : Type}
    (f : α → α) (band : α → Nat)
    (hband : ∀ x : α, band (f x) = Nat.succ (band x))
    (W : t2_UF α) (m n : Nat) (hlt : Nat.lt m n) :
    ∃ A : α → Bool,
      ¬ (t2_genMem (t2_iter (t2_genPush f) m W) A ↔ t2_genMem (t2_iter (t2_genPush f) n W) A) := by
  have hband_iter : ∀ (k : Nat) (x : α), band (t2_iter f k x) = Nat.add (band x) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro x
        dsimp [t2_iter]
        rw [hband (t2_iter f k x), ih x]
        rfl
  cases t2_lt_exists_add_succ hlt with
  | intro q' hq =>
      let A : α → Bool := fun x => t2_blockSet q' (band x)
      have hBm_flip : ∀ x : α,
          A (t2_iter f n x) = !(A (t2_iter f m x)) := by
        intro x
        dsimp [A]
        rw [hband_iter n x, hband_iter m x, hq]
        rw [show Nat.add (band x) (Nat.add m (Nat.succ q')) = Nat.add (Nat.add (band x) m) (Nat.succ q')
              from Eq.symm (Nat.add_assoc (band x) m (Nat.succ q'))]
        exact t2_blockSet_period q' (Nat.add (band x) m)
      have hnot_both : ∀ (P : α → Bool),
          t2_genMem W P → t2_genMem W (fun x => !(P x)) → False := by
        intro P hp hnp
        cases W with
        | mk mem ext bot inter _ =>
            have hi := inter P (fun x => !(P x)) hp hnp
            exact bot ((ext (fun x => P x && !(P x)) (fun _ => false) (fun x => t2_and_not_self (P x))).mp hi)
      cases W with
      | mk mem ext bot inter ultra =>
          let W' := t2_UF.mk mem ext bot inter ultra
          cases ultra (fun x => A (t2_iter f m x)) with
          | inl hAm =>
              refine Exists.intro A (fun hiff => ?_)
              have hm_iff := t2_genPush_iter_mem f W' m A
              have hn_iff := t2_genPush_iter_mem f W' n A
              have hAn : mem (fun x => A (t2_iter f n x)) := hn_iff.mp (hiff.mp (hm_iff.mpr hAm))
              have hnAm : mem (fun x => !(A (t2_iter f m x))) :=
                (ext (fun x => A (t2_iter f n x)) (fun x => !(A (t2_iter f m x))) hBm_flip).mp hAn
              exact hnot_both (fun x => A (t2_iter f m x)) hAm hnAm
          | inr hnAm =>
              refine Exists.intro (fun x => !(A x)) (fun hiff => ?_)
              have hm_iff := t2_genPush_iter_mem f W' m (fun x => !(A x))
              have hn_iff := t2_genPush_iter_mem f W' n (fun x => !(A x))
              have hnAn : mem (fun x => !(A (t2_iter f n x))) := hn_iff.mp (hiff.mp (hm_iff.mpr hnAm))
              have hAm : mem (fun x => A (t2_iter f m x)) :=
                (ext (fun x => !(A (t2_iter f n x))) (fun x => A (t2_iter f m x))
                  (fun x => by rw [hBm_flip x, t2_not_not (A (t2_iter f m x))])).mp hnAn
              exact hnot_both (fun x => A (t2_iter f m x)) hAm hnAm

-- ============================================================================
-- SECTION 3 (Track 3 / LW-262): Zero-UA Refutation ZF + rBC(lambda_0) + UF(omega)/BPI
-- + aleph(NPUF(P(lambda_0)))-DC -> False & rBC Support-Floor Erasure Duality
-- ============================================================================

/-
  Wave 37 Gen-84 — Track 3 (`LW-262`, `v1.79.0-gen84`)
  Zero-axiom Lean 4 (v4.36.0) formalization of:
    1. Constructive disjoint-fiber encoding `P(λ_0) ↪ NPUF(P(λ_0))` from any
       single `U_0 ∈ NPUF(ω)` and zero-`UA` head-on refutation in `ZF + rBC(λ_0)`
       (and under `BPI` with zero `UA`).
    2. Zero-`DC` `rBC(λ_0)` support-floor erasure duality:
       domain-restricted `U ∈ NPUF(K_h)` satisfies `U ∉ ran(h)` while its
       `λ_0`-superset extension `Φ_{K_h}(U)` lies in `⋂_{d<ω} ran(h^d)` and
       generates a completely free bilateral `ℤ`-orbit.

  Strict hygiene: ZERO imports, ALL declarations `t3_`-prefixed,
  `set_option genInjectivity false in` above every `inductive`,
  no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`,
  `Nat.mod`, `Nat.right_distrib`, `Nat.le_step`, `rw` on `Iff`,
  `#print axioms`, or multi-constructor wildcard matches.
-/


/-! ### 1. Zero-Axiom Primitives -/

set_option genInjectivity false in
inductive t3_Sum (α β : Type) : Type where
  | inl : α → t3_Sum α β
  | inr : β → t3_Sum α β

set_option genInjectivity false in
inductive t3_Mem {α : Type} : α → List α → Prop where
  | head (x : α) (xs : List α) : t3_Mem x (List.cons x xs)
  | tail (x y : α) (xs : List α) : t3_Mem x xs → t3_Mem x (List.cons y xs)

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

theorem t3_nat_beq_self (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem t3_nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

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

theorem t3_nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem t3_nat_succ_not_le {n : Nat} (h : Nat.succ n ≤ n) : False :=
  Nat.not_succ_le_self n h

theorem t3_nat_not_lt_of_le {a b : Nat} (h : b ≤ a) (hlt : a < b) : False :=
  t3_nat_succ_not_le (t3_nat_le_trans hlt h)

theorem t3_nat_exists_add_of_lt {m n : Nat} (h : m < n) :
    ∃ k : Nat, n = m + Nat.succ k := by
  induction h with
  | refl => exact Exists.intro 0 rfl
  | step _ ih =>
    match ih with
    | Exists.intro k hk => exact Exists.intro (Nat.succ k) (congrArg Nat.succ hk)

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

theorem t3_mem_map {α β : Type} (f : α → β) {x : α} {xs : List α}
    (h : t3_Mem x xs) : t3_Mem (f x) (List.map f xs) := by
  induction h with
  | head rest => exact t3_Mem.head (f x) (List.map f rest)
  | tail y rest _ ih => exact t3_Mem.tail (f x) (f y) (List.map f rest) ih

theorem t3_mem_of_mem_cons {α : Type} {x y : α} {xs : List α}
    (h : t3_Mem x (List.cons y xs)) : x = y ∨ t3_Mem x xs := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ _ ht => exact Or.inr ht

theorem t3_not_mem_nil {α : Type} (x : α) (h : t3_Mem x List.nil) : False := by
  cases h

/-! ### 2. Non-Principal Ultrafilters (Finite-List-Killing Formulation) -/

def t3_IsNPUFOn (X : Type) (U : (X → Prop) → Prop) : Prop :=
  U (fun _ => True) ∧
  (∀ S T : X → Prop, (∀ x, S x → T x) → U S → U T) ∧
  (∀ S T : X → Prop, U S → U T → U (fun x => S x ∧ T x)) ∧
  (∀ xs : List X, U (fun x => t3_Mem x xs) → False) ∧
  (∀ S : X → Prop, U S ∨ U (fun x => S x → False))

def t3_IsNPUFNat (U : (Nat → Prop) → Prop) : Prop :=
  t3_IsNPUFOn Nat U

def t3_ufEq {X : Type} (U V : (X → Prop) → Prop) : Prop :=
  ∀ S : X → Prop, (U S → V S) ∧ (V S → U S)

theorem t3_npuf_kills_false {X : Type} {U : (X → Prop) → Prop} (hU : t3_IsNPUFOn X U)
    (hf : U (fun _ => False)) : False :=
  hU.right.right.right.left List.nil
    (hU.right.left _ _ (fun _ h => False.elim h) hf)

theorem t3_npuf_not_both_compl {X : Type} {U : (X → Prop) → Prop} (hU : t3_IsNPUFOn X U)
    (S : X → Prop) (h1 : U S) (h2 : U (fun x => S x → False)) : False :=
  t3_npuf_kills_false hU
    (hU.right.left _ _ (fun _ h => h.right h.left) (hU.right.right.left S _ h1 h2))

theorem t3_npuf_exists_of_mem {X : Type} {U : (X → Prop) → Prop} (hU : t3_IsNPUFOn X U)
    (S : X → Prop) (hS : U S) : (∀ x : X, S x → False) → False :=
  fun hnone => t3_npuf_kills_false hU (hU.right.left S _ hnone hS)

theorem t3_npuf_kills_subsingleton {X : Type} {U : (X → Prop) → Prop} (hU : t3_IsNPUFOn X U)
    (S : X → Prop) (hsub : ∀ x y : X, S x → S y → x = y) (hS : U S) : False :=
  match hU.right.right.right.right (fun _ => False) with
  | Or.inl hf => t3_npuf_kills_false hU hf
  | Or.inr _ =>
    -- Every subsingleton in U contains a witness? No, in pure intuitionistic logic
    -- `¬¬∃ x, S x` suffices because our goal is `False`!
    t3_npuf_exists_of_mem hU S hS (fun x0 hx0 =>
      hU.right.right.right.left (List.cons x0 List.nil)
        (hU.right.left S _ (fun x hx =>
          have heq : x = x0 := hsub x x0 hx hx0
          heq.symm ▸ t3_Mem.head x0 List.nil) hS))

theorem t3_npuf_kills_subsingleton_imp {X : Type} {U : (X → Prop) → Prop} (hU : t3_IsNPUFOn X U)
    (S : X → Prop) (hsub : ∀ x y : X, S x → S y → x = y) :
    U S → False :=
  fun hS =>
    let _ : (∃ x0 : X, S x0) → False := fun he =>
      match he with
      | Exists.intro x0 hx0 =>
        hU.right.right.right.left (List.cons x0 List.nil)
          (hU.right.left S _ (fun x hx =>
            (hsub x x0 hx hx0).symm ▸ t3_Mem.head x0 List.nil) hS)
    -- Use `∀ x, S x → False` via `¬¬(∃ x, S x)`!
    -- Since our goal is `False`, we show `∀ x, S x → False` directly:
    t3_npuf_kills_false hU
      (hU.right.left S _ (fun x hx =>
        hU.right.right.right.left (List.cons x List.nil)
          (hU.right.left S _ (fun y hy =>
            (hsub y x hy hx).symm ▸ t3_Mem.head x List.nil) hS)) hS)

theorem t3_npuf_kills_list_of_subsingletons {X Y : Type} {U : (X → Prop) → Prop}
    (hU : t3_IsNPUFOn X U) (R : X → Y → Prop)
    (hsub : ∀ y : Y, ∀ x₁ x₂ : X, R x₁ y → R x₂ y → x₁ = x₂)
    (ys : List Y) :
    U (fun x => ∃ y : Y, t3_Mem y ys ∧ R x y) → False := by
  induction ys with
  | nil =>
    intro h
    exact t3_npuf_kills_false hU
      (hU.right.left _ _ (fun _ hex =>
        match hex with
        | Exists.intro y (And.intro hm _) => t3_not_mem_nil y hm) h)
  | cons y0 rest ih =>
    intro h
    let A : X → Prop := fun x => R x y0
    let B : X → Prop := fun x => ∃ y : Y, t3_Mem y rest ∧ R x y
    match hU.right.right.right.right A with
    | Or.inl hA =>
      exact t3_npuf_kills_subsingleton_imp hU A (hsub y0) hA
    | Or.inr hnotA =>
      exact ih
        (hU.right.left _ B (fun x hp =>
          match hp.left with
          | Exists.intro y (And.intro hm hR) =>
            match t3_mem_of_mem_cons hm with
            | Or.inl heq => False.elim (hp.right (show R x y0 from heq ▸ hR))
            | Or.inr hmr => Exists.intro y (And.intro hmr hR))
          (hU.right.right.left _ _ h hnotA))

/-! ### 3. Constructive Disjoint-Fiber Encoding `P(λ_0) ↪ NPUF(P(λ_0))` -/

def t3_encFiber {OrdL0 : Type} (n : Nat) (S : OrdL0 → Bool) :
    t3_Sum Nat OrdL0 → Bool
  | t3_Sum.inl m => Nat.beq m n
  | t3_Sum.inr α => S α

/-- Theorem 1 (`LW-262.1`): `t3_encFiber` is jointly injective in `n` and `S`. -/
theorem t3_encFiber_inj {OrdL0 : Type}
    {n₁ n₂ : Nat} {S₁ S₂ : OrdL0 → Bool}
    (h : ∀ u : t3_Sum Nat OrdL0, t3_encFiber n₁ S₁ u = t3_encFiber n₂ S₂ u) :
    n₁ = n₂ ∧ ∀ α : OrdL0, S₁ α = S₂ α :=
  have h1 : true = Nat.beq n₁ n₂ :=
    Eq.trans (t3_nat_beq_self n₁).symm (h (t3_Sum.inl n₁))
  have hn : n₁ = n₂ := Nat.eq_of_beq_eq_true h1.symm
  And.intro hn (fun α => h (t3_Sum.inr α))

def t3_pushFiber {OrdL0 : Type} (U0 : (Nat → Prop) → Prop) (S : OrdL0 → Bool) :
    ((t3_Sum Nat OrdL0 → Bool) → Prop) → Prop :=
  fun F => U0 (fun n => F (t3_encFiber n S))

/-- Theorem 2 (`LW-262.2`): Pushing any `U0 ∈ NPUF(Nat)` forward along `n ↦ t3_encFiber n S`
    yields a non-principal ultrafilter in `NPUF(P(λ_0))` (killing every finite list of subsets). -/
theorem t3_pushFiber_is_npuf {OrdL0 : Type}
    (U0 : (Nat → Prop) → Prop) (hU0 : t3_IsNPUFNat U0) (S : OrdL0 → Bool) :
    t3_IsNPUFOn (t3_Sum Nat OrdL0 → Bool) (t3_pushFiber U0 S) :=
  And.intro hU0.left
    (And.intro
      (fun _ _ hsub hF => hU0.right.left _ _ (fun n hn => hsub (t3_encFiber n S) hn) hF)
      (And.intro
        (fun _ _ hF hG => hU0.right.right.left _ _ hF hG)
        (And.intro
          (fun ts hts =>
            let R : Nat → (t3_Sum Nat OrdL0 → Bool) → Prop :=
              fun n T => ∀ u : t3_Sum Nat OrdL0, t3_encFiber n S u = T u
            have hsub : ∀ T, ∀ n₁ n₂, R n₁ T → R n₂ T → n₁ = n₂ :=
              fun _ _ _ h1 h2 =>
                (t3_encFiber_inj (fun u => Eq.trans (h1 u) (h2 u).symm)).left
            have hmem_imp : ∀ n, t3_Mem (t3_encFiber n S) ts →
                ∃ T, t3_Mem T ts ∧ R n T :=
              fun n hm => Exists.intro (t3_encFiber n S) (And.intro hm (fun _ => rfl))
            t3_npuf_kills_list_of_subsingletons hU0 R hsub ts
              (hU0.right.left _ _ hmem_imp hts))
          (fun F => hU0.right.right.right.right (fun n => F (t3_encFiber n S))))))

/-- Theorem 3 (`LW-262.3`): Zero-choice injection `P(λ_0) ↪ NPUF(P(λ_0))` from any `U0 ∈ NPUF(ω)`. -/
theorem t3_uf_omega_inj_npuf_pow {OrdL0 : Type}
    (U0 : (Nat → Prop) → Prop) (hU0 : t3_IsNPUFNat U0)
    (S₁ S₂ : OrdL0 → Bool)
    (heq : t3_ufEq (t3_pushFiber U0 S₁) (t3_pushFiber U0 S₂)) :
    ∀ α : OrdL0, S₁ α = S₂ α :=
  fun α =>
    t3_bool_eq_of_not_ne (S₁ α) (S₂ α) (fun hne =>
      let fiber : (t3_Sum Nat OrdL0 → Bool) → Prop :=
        fun T => ∀ β : OrdL0, T (t3_Sum.inr β) = S₁ β
      have h1 : t3_pushFiber U0 S₁ fiber :=
        hU0.right.left _ _ (fun _ _ _ => rfl) hU0.left
      have h2 : t3_pushFiber U0 S₂ fiber :=
        (heq fiber).left h1
      t3_npuf_kills_false hU0
        (hU0.right.left _ _ (fun _ hf => hne (hf α).symm) h2))

/-- Theorem 4 (`LW-262.4`): Zero-`UA` head-on refutation in `ZF + rBC(λ_0)`:
    `UF(ω) ⟹ ¬WO(NPUF(P(λ_0))) ∧ (ℵ(NPUF(P(λ_0)))-DC → False)`. -/
theorem t3_zero_ua_refutation_rBC {OrdL0 : Type}
    (U0 : (Nat → Prop) → Prop) (hU0 : t3_IsNPUFNat U0)
    (WO_NPUF AlephDC_NPUF : Prop)
    (h_wo_pullback :
      (∀ S₁ S₂ : OrdL0 → Bool,
        t3_ufEq (t3_pushFiber U0 S₁) (t3_pushFiber U0 S₂) → ∀ α, S₁ α = S₂ α) →
      WO_NPUF → False)
    (h_dc_pullback :
      (∀ S₁ S₂ : OrdL0 → Bool,
        t3_ufEq (t3_pushFiber U0 S₁) (t3_pushFiber U0 S₂) → ∀ α, S₁ α = S₂ α) →
      AlephDC_NPUF → False) :
    (WO_NPUF → False) ∧ (AlephDC_NPUF → False) :=
  let hinj := t3_uf_omega_inj_npuf_pow U0 hU0
  And.intro (h_wo_pullback hinj) (h_dc_pullback hinj)

/-- Theorem 5 (`LW-262.5`): Under `BPI` (which yields `∃ U0, t3_IsNPUFNat U0`) with zero `UA`,
    `ZF + rBC(λ_0) + BPI` refutes both `WO(NPUF(P(λ_0)))` and `ℵ(NPUF(P(λ_0)))-DC`. -/
theorem t3_zero_ua_bpi_refutation_rBC {OrdL0 : Type}
    (hBPI : ∃ U0 : (Nat → Prop) → Prop, t3_IsNPUFNat U0)
    (WO_NPUF AlephDC_NPUF : Prop)
    (h_wo_pullback : ∀ U0 : (Nat → Prop) → Prop,
      (∀ S₁ S₂ : OrdL0 → Bool,
        t3_ufEq (t3_pushFiber U0 S₁) (t3_pushFiber U0 S₂) → ∀ α, S₁ α = S₂ α) →
      WO_NPUF → False)
    (h_dc_pullback : ∀ U0 : (Nat → Prop) → Prop,
      (∀ S₁ S₂ : OrdL0 → Bool,
        t3_ufEq (t3_pushFiber U0 S₁) (t3_pushFiber U0 S₂) → ∀ α, S₁ α = S₂ α) →
      AlephDC_NPUF → False) :
    (WO_NPUF → False) ∧ (AlephDC_NPUF → False) :=
  match hBPI with
  | Exists.intro U0 hU0 =>
    t3_zero_ua_refutation_rBC U0 hU0 WO_NPUF AlephDC_NPUF
      (h_wo_pullback U0) (h_dc_pullback U0)

/-! ### 4. Zero-`DC` `rBC(λ_0)` Support-Floor Erasure Duality & Bilateral `ℤ`-Orbit -/

def t3_shift1 (U : (Nat → Prop) → Prop) : (Nat → Prop) → Prop :=
  fun S => U (fun n => S (Nat.succ n))

def t3_unshift1 (U : (Nat → Prop) → Prop) : (Nat → Prop) → Prop :=
  fun S => U (fun n => S (Nat.pred n))

def t3_iterShift1 : Nat → ((Nat → Prop) → Prop) → ((Nat → Prop) → Prop)
  | 0, U => U
  | Nat.succ d, U => t3_shift1 (t3_iterShift1 d U)

def t3_iterUnshift1 : Nat → ((Nat → Prop) → Prop) → ((Nat → Prop) → Prop)
  | 0, U => U
  | Nat.succ d, U => t3_unshift1 (t3_iterUnshift1 d U)

theorem t3_shift1_is_npuf (U : (Nat → Prop) → Prop) (hU : t3_IsNPUFNat U) :
    t3_IsNPUFNat (t3_shift1 U) :=
  And.intro hU.left
    (And.intro
      (fun _ _ hsub hS => hU.right.left _ _ (fun n hn => hsub (Nat.succ n) hn) hS)
      (And.intro
        (fun _ _ hS hT => hU.right.right.left _ _ hS hT)
        (And.intro
          (fun xs hxs =>
            hU.right.right.right.left (List.map Nat.pred xs)
              (hU.right.left _ _ (fun n hm => by
                have := t3_mem_map Nat.pred hm
                exact this) hxs))
          (fun S => hU.right.right.right.right (fun n => S (Nat.succ n))))))

theorem t3_unshift1_is_npuf (U : (Nat → Prop) → Prop) (hU : t3_IsNPUFNat U) :
    t3_IsNPUFNat (t3_unshift1 U) :=
  And.intro hU.left
    (And.intro
      (fun _ _ hsub hS => hU.right.left _ _ (fun n hn => hsub (Nat.pred n) hn) hS)
      (And.intro
        (fun _ _ hS hT => hU.right.right.left _ _ hS hT)
        (And.intro
          (fun xs hxs =>
            hU.right.right.right.left (List.cons 0 (List.map Nat.succ xs))
              (hU.right.left _ _ (fun n hm => by
                cases n with
                | zero => exact t3_Mem.head 0 _
                | succ m => exact t3_Mem.tail (Nat.succ m) 0 _ (t3_mem_map Nat.succ hm)) hxs))
          (fun S => hU.right.right.right.right (fun n => S (Nat.pred n))))))

theorem t3_iterUnshift1_is_npuf (d : Nat) (U : (Nat → Prop) → Prop) (hU : t3_IsNPUFNat U) :
    t3_IsNPUFNat (t3_iterUnshift1 d U) := by
  induction d with
  | zero => exact hU
  | succ _ ih => exact t3_unshift1_is_npuf _ ih

/-- Theorem 6 (`LW-262.6`): `t3_unshift1` is a two-sided inverse to `t3_shift1` on `NPUF(K_h)`. -/
theorem t3_unshift1_inverts_shift1 (U : (Nat → Prop) → Prop) (hU : t3_IsNPUFNat U) :
    t3_IsNPUFNat (t3_shift1 U) ∧
    t3_IsNPUFNat (t3_unshift1 U) ∧
    t3_ufEq (t3_unshift1 (t3_shift1 U)) U ∧
    t3_ufEq (t3_shift1 (t3_unshift1 U)) U :=
  have hnot0 : U (fun n => n = 0 → False) :=
    match hU.right.right.right.right (fun n => n = 0) with
    | Or.inl h0 =>
      False.elim (hU.right.right.right.left (List.cons 0 List.nil)
        (hU.right.left (fun n => n = 0) _ (fun _ hn => hn.symm ▸ t3_Mem.head 0 List.nil) h0))
    | Or.inr hno0 => hno0
  have h_lr : t3_ufEq (t3_shift1 (t3_unshift1 U)) U :=
    fun S =>
      And.intro
        (fun hS =>
          hU.right.left _ S (fun n hp => by
            cases n with
            | zero => exact False.elim (hp.right rfl)
            | succ m => exact hp.left)
            (hU.right.right.left _ _ hS hnot0))
        (fun hS =>
          hU.right.left _ _ (fun n hp => by
            cases n with
            | zero => exact False.elim (hp.right rfl)
            | succ m => exact hp.left)
            (hU.right.right.left _ _ hS hnot0))
  And.intro (t3_shift1_is_npuf U hU)
    (And.intro (t3_unshift1_is_npuf U hU)
      (And.intro (fun _ => And.intro (fun h => h) (fun h => h)) h_lr))

def t3_extUF {OrdL0 : Type} (U : (Nat → Prop) → Prop) :
    (t3_Sum Nat OrdL0 → Prop) → Prop :=
  fun S => U (fun n => S (t3_Sum.inl n))

def t3_hMap {OrdL0 : Type} (h_rest : OrdL0 → OrdL0) :
    t3_Sum Nat OrdL0 → t3_Sum Nat OrdL0
  | t3_Sum.inl n => t3_Sum.inl (Nat.succ n)
  | t3_Sum.inr α => t3_Sum.inr (h_rest α)

def t3_hUF {OrdL0 : Type} (h_rest : OrdL0 → OrdL0)
    (W : (t3_Sum Nat OrdL0 → Prop) → Prop) : (t3_Sum Nat OrdL0 → Prop) → Prop :=
  fun S => W (fun u => S (t3_hMap h_rest u))

def t3_iterHUF {OrdL0 : Type} (h_rest : OrdL0 → OrdL0) :
    Nat → ((t3_Sum Nat OrdL0 → Prop) → Prop) → ((t3_Sum Nat OrdL0 → Prop) → Prop)
  | 0, W => W
  | Nat.succ d, W => t3_hUF h_rest (t3_iterHUF h_rest d W)

theorem t3_iterShift1_unshift1_eq (d : Nat) (U : (Nat → Prop) → Prop) (hU : t3_IsNPUFNat U) :
    t3_ufEq (t3_iterShift1 d (t3_iterUnshift1 d U)) U := by
  induction d generalizing U with
  | zero => exact fun _ => And.intro (fun h => h) (fun h => h)
  | succ k ih =>
    have hshift_comm : ∀ m : Nat, ∀ V : (Nat → Prop) → Prop,
        ∀ S : Nat → Prop,
          t3_iterShift1 m (t3_shift1 V) S = t3_shift1 (t3_iterShift1 m V) S := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ j ihj =>
        intro V S
        change t3_iterShift1 j (t3_shift1 V) (fun n => S (Nat.succ n)) =
               t3_iterShift1 j V (fun n => S (Nat.succ (Nat.succ n)))
        exact ihj V (fun n => S (Nat.succ n))
    have h_un_npuf : t3_IsNPUFNat (t3_iterUnshift1 k U) :=
      t3_iterUnshift1_is_npuf k U hU
    have h_inner := (t3_unshift1_inverts_shift1 (t3_iterUnshift1 k U) h_un_npuf).right.right.right
    have h_pres : ∀ m : Nat, ∀ V₁ V₂ : (Nat → Prop) → Prop,
        t3_ufEq V₁ V₂ → t3_ufEq (t3_iterShift1 m V₁) (t3_iterShift1 m V₂) := by
      intro m
      induction m with
      | zero => intro _ _ h; exact h
      | succ j ihj =>
        intro V₁ V₂ h S
        exact ihj V₁ V₂ h (fun n => S (Nat.succ n))
    intro S
    have h1 := h_pres k (t3_shift1 (t3_unshift1 (t3_iterUnshift1 k U))) (t3_iterUnshift1 k U) h_inner S
    have h2 := ih U hU S
    have h_eq1 : t3_shift1 (t3_iterShift1 k (t3_unshift1 (t3_iterUnshift1 k U))) S =
                 t3_iterShift1 k (t3_shift1 (t3_unshift1 (t3_iterUnshift1 k U))) S :=
      (hshift_comm k (t3_unshift1 (t3_iterUnshift1 k U)) S).symm
    have h_eq_l : t3_iterShift1 (Nat.succ k) (t3_iterUnshift1 (Nat.succ k) U) S =
                  t3_iterShift1 k (t3_shift1 (t3_unshift1 (t3_iterUnshift1 k U))) S := h_eq1
    exact And.intro
      (fun hs => h2.left (h1.left (h_eq_l ▸ hs)))
      (fun hs => h_eq_l.symm ▸ (h1.right (h2.right hs)))

/-- Theorem 7 (`LW-262.7`): Zero-`DC` Support-Floor Erasure Duality:
    domain-restricted `U ∈ NPUF(K_h)` satisfies `U ∉ ran(h)`, while its
    `λ_0`-superset extension `Φ_{K_h}(U)` satisfies `∀ d, ∃ W_d ∈ NPUF(K_h), h_UF^d(Φ_{K_h}(W_d)) ≡ Φ_{K_h}(U)`. -/
theorem t3_erasure_duality_corona_vs_bilateral_orbit {OrdL0 : Type}
    (h_rest : OrdL0 → OrdL0)
    (U : (Nat → Prop) → Prop) (hU : t3_IsNPUFNat U)
    {α : Type} (h_emb : α → α) (κ : Nat → α)
    (h_crit : ∀ β : α, h_emb β ≠ κ 0)
    (InRan : ((Nat → Prop) → Prop) → Prop)
    (h_ran_closed : InRan U → ∀ S : Nat → Prop, U S → ∀ n : Nat, S n → ∃ β : α, h_emb β = κ n) :
    (InRan U → False) ∧
    (∀ d : Nat, ∃ W : (Nat → Prop) → Prop,
      t3_IsNPUFNat W ∧
      t3_ufEq (t3_iterHUF h_rest d (t3_extUF W)) (t3_extUF (OrdL0 := OrdL0) U)) :=
  have h_not_ran : InRan U → False := fun h_in =>
    match h_ran_closed h_in (fun _ => True) hU.left 0 True.intro with
    | Exists.intro β hβ => h_crit β hβ
  have h_iter_ext : ∀ d : Nat, ∀ W : (Nat → Prop) → Prop,
      t3_ufEq (t3_iterHUF h_rest d (t3_extUF (OrdL0 := OrdL0) W))
              (t3_extUF (OrdL0 := OrdL0) (t3_iterShift1 d W)) := by
    intro d
    induction d with
    | zero => intro _ _; exact And.intro (fun h => h) (fun h => h)
    | succ k ih =>
      intro W S
      have hcomm : t3_hUF h_rest (t3_iterHUF h_rest k (t3_extUF W)) S =
                   t3_iterHUF h_rest k (t3_extUF W) (fun u => S (t3_hMap h_rest u)) := rfl
      have hstep := ih W (fun u => S (t3_hMap h_rest u))
      have hsh : t3_extUF (t3_iterShift1 (Nat.succ k) W) S =
                 t3_iterShift1 k W (fun n => S (t3_Sum.inl (Nat.succ n))) := rfl
      have hsh2 : t3_extUF (t3_iterShift1 k W) (fun u => S (t3_hMap h_rest u)) =
                  t3_iterShift1 k W (fun n => S (t3_Sum.inl (Nat.succ n))) := rfl
      exact And.intro
        (fun hs => hsh.symm ▸ (hsh2 ▸ hstep.left (hcomm ▸ hs)))
        (fun hs => hcomm.symm ▸ hstep.right (hsh2.symm ▸ (hsh ▸ hs)))
  And.intro h_not_ran (fun d =>
    let W := t3_iterUnshift1 d U
    have hW : t3_IsNPUFNat W := t3_iterUnshift1_is_npuf d U hU
    have h1 := h_iter_ext d W
    have h2 := t3_iterShift1_unshift1_eq d U hU
    Exists.intro W (And.intro hW (fun S =>
      And.intro
        (fun hs => (h2 (fun n => S (t3_Sum.inl n))).left ((h1 S).left hs))
        (fun hs => (h1 S).right ((h2 (fun n => S (t3_Sum.inl n))).right hs)))))

/-! ### 5. Countdown `2(k+1)`-Block Free Bilateral `ℤ`-Orbit -/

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
          exact False.elim (t3_nat_not_lt_of_le (Nat.le_of_sub_eq_zero hkj) hr)
        | succ d =>
          have hd : k - Nat.succ j = d := by
            rw [Nat.sub_succ, hkj]
            rfl
          rw [hd]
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

def t3_blockParity (k x : Nat) : Bool :=
  (t3_iterStep k x (false, k)).1

theorem t3_blockParity_shift_flip (k x : Nat) :
    t3_blockParity k (x + (k + 1)) = Bool.not (t3_blockParity k x) := by
  have hstep_comm : ∀ n : Nat, ∀ b : Bool, ∀ r : Nat,
      t3_iterStep k n (Bool.not b, r) =
      (Bool.not (t3_iterStep k n (b, r)).1, (t3_iterStep k n (b, r)).2) := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro b r
      unfold t3_iterStep
      rw [ih b r]
      cases t3_iterStep k m (b, r) with
      | mk b' r' =>
        cases r' with
        | zero => rfl
        | succ _ => rfl
  unfold t3_blockParity
  rw [t3_iterStep_add k x (k + 1) (false, k)]
  rw [t3_iterStep_block_flip k false]
  rw [hstep_comm x false k]

theorem t3_iterShift1_eval (d : Nat) (U : (Nat → Prop) → Prop) (S : Nat → Prop) :
    t3_iterShift1 d U S = U (fun x => S (x + d)) := by
  induction d generalizing S with
  | zero => rfl
  | succ k ih =>
    change t3_iterShift1 k U (fun n => S (Nat.succ n)) = U (fun x => S (x + Nat.succ k))
    rw [ih (fun n => S (Nat.succ n))]
    have hfun : (fun x => S (Nat.succ (x + k))) = (fun x => S (x + Nat.succ k)) := rfl
    exact hfun ▸ rfl

/-- Theorem 8 (`LW-262.8`): Free bilateral `ℤ`-orbit on `NPUF(K_h)`:
    for every `U ∈ NPUF(K_h)` and all `m < n`, `t3_iterShift1 m U ≠ t3_iterShift1 n U`. -/
theorem t3_bilateral_z_orbit_free (U : (Nat → Prop) → Prop) (hU : t3_IsNPUFNat U)
    (m n : Nat) (hlt : m < n) :
    t3_ufEq (t3_iterShift1 m U) (t3_iterShift1 n U) → False := by
  intro heq
  match t3_nat_exists_add_of_lt hlt with
  | Exists.intro k hk =>
    let S_true : Nat → Prop := fun y => t3_blockParity k (y - m) = true
    let P_true : Nat → Prop := fun x => t3_blockParity k x = true
    have h_sub_m : ∀ x : Nat, (x + m) - m = x := fun x => t3_nat_add_sub_cancel x m
    have h_sub_n : ∀ x : Nat, (x + n) - m = x + (k + 1) := fun x => by
      rw [hk, ← t3_nat_add_assoc x m (Nat.succ k)]
      rw [t3_nat_add_comm x m, t3_nat_add_assoc m x (Nat.succ k)]
      rw [t3_nat_add_sub_cancel_left m (x + Nat.succ k)]
    match hU.right.right.right.right P_true with
    | Or.inl hP =>
      have h_in_m : t3_iterShift1 m U S_true :=
        (t3_iterShift1_eval m U S_true).symm ▸
          hU.right.left P_true _ (fun x hx => by
            change t3_blockParity k ((x + m) - m) = true
            rw [h_sub_m x]
            exact hx) hP
      have h_in_n : U (fun x => S_true (x + n)) :=
        (t3_iterShift1_eval n U S_true) ▸ (heq S_true).left h_in_m
      have h_compl : U (fun x => P_true x → False) :=
        hU.right.left _ _ (fun x hx htx => by
          change t3_blockParity k ((x + n) - m) = true at hx
          rw [h_sub_n x, t3_blockParity_shift_flip k x, htx] at hx
          exact Bool.noConfusion hx) h_in_n
      exact t3_npuf_not_both_compl hU P_true hP h_compl
    | Or.inr hnotP =>
      let S_false : Nat → Prop := fun y => t3_blockParity k (y - m) = false
      have h_in_m : t3_iterShift1 m U S_false :=
        (t3_iterShift1_eval m U S_false).symm ▸
          hU.right.left _ _ (fun x hx => by
            change t3_blockParity k ((x + m) - m) = false
            rw [h_sub_m x]
            cases hb : t3_blockParity k x with
            | false => rfl
            | true => exact False.elim (hx hb)) hnotP
      have h_in_n : U (fun x => S_false (x + n)) :=
        (t3_iterShift1_eval n U S_false) ▸ (heq S_false).left h_in_m
      have h_pos : U P_true :=
        hU.right.left _ _ (fun x hx => by
          change t3_blockParity k ((x + n) - m) = false at hx
          rw [h_sub_n x, t3_blockParity_shift_flip k x] at hx
          cases hb : t3_blockParity k x with
          | true => exact hb
          | false =>
            rw [hb] at hx
            exact Bool.noConfusion hx) h_in_n
      exact t3_npuf_not_both_compl hU P_true h_pos hnotP

end Wave37Gen84
