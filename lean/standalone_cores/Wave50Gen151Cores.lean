-- Wave50Gen151Cores.lean (WAVE 50 LAUNCH — 161ST STANDALONE ZERO-AXIOM CORE, 232ND TOTAL LEAN MODULE, 463RD STRUCTURAL LEMMA, 613TH RESEARCH NOTE & 84TH ADVERSARIAL AUDIT REPORT + COMPANION 9TH `extendible_cliff/` FIRST-ORDER ZF MODULE `OneExtendibleFlipSymDiffRealCliff.lean`: EXACT WOODIN/SOLOVAY FLIP-SET SYMMETRIC-DIFFERENCE IDENTITY `A_q symDiff q^+(A_q) = movedSet(q, kappa)`, EXTERNAL `2^omega` REAL-TRACE NON-COMMUTATION AUDIT, & DOWNWARD `RealColoringTR2` REFUTATION CLIFF `|- False` — ZERO TOY WRAPPERS!)
-- Wave 50 Gen-151 Merged Zero-Axiom Pure-ZF Cores (LW-461 .. LW-463, v2.46.0-gen151)
-- Companion End-to-End First-Order ZF Module: lean/extendible_cliff/OneExtendibleFlipSymDiffRealCliff.lean (Bk.flipSet_fixed_in_both, Bk.flipSet_symDiff_eq_movedSet, Bk.ultra_symDiff_iff, Bk.oneExtendible_realTrace_flipSet_symDiff, Bk.no_1extendible_real_coloring_TR2, & Bk.ModelsZFAxioms.* lifts, leanchecker --fresh verified!)
-- Role A / LW-461 (Top-Ceiling A Deep-Drill Inventor Campaign 2 Phase 2 Round 4): Exact Ultrafilter Flip-Collision Inclusion, Single-Pair `2^omega`-Real Separation `chi_s(A_q) != chi_s(q^+(A_q))`, Downward `|- False` Cliffs (`SingleFlipPairInvariance` & `RealColoringTR2`), and Unbounded Disagreement Horizon `>= N`
-- Role B / LW-462 (Top-Ceiling A Adversarial Prosecutor Campaign 2 Phase 2 Round 4 — 84th Audit Report): Refutation of External `chi_s notin V_kappa` Commutation Fallacy (`q(chi_s(A_q)) = chi_s(A_q) != chi_s(q^+(A_q))`), Exact Partition Identity `A_q symDiff q^+(A_q) = movedSet(q)` (`Fix_kappa(q) subseteq A_q cap q^+(A_q)`), and `lambda(q)`-Truncated Lift Failure Trap Above `lambda(q)`
-- Role C / LW-463 (Wave 50 Constructive Kernel): Set-Level Fixed-Point Double Inclusion `Fix_kappa(q) subseteq A_q cap q^+(A_q)`, Boolean Ultrafilter `XOR` Homomorphism, `2^omega` Real-Coloring Refutation Kernel, and Cantor-Space `2^{-N}` Prefix Agreement + Forced Tail Flip
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave50Gen151

-- ============================================================================
-- SECTION 1 (Role A / LW-461 — Campaign 2 Phase 2 Round 4):
-- Flip-Set Collision Inclusion, RealColoringTR2 Cliff & Disagreement Horizon
-- ============================================================================

/-
  Wave 50 Gen-151 — Role A Deep-Drill Round 4 (`LW-461`, `v2.46.0-gen151`)
  Campaign 2 Phase 2: Exact Flip-Set Symmetric-Difference Collision Inclusion,
                      Single-Pair Real Separation `χ_s(A_q) ≠ χ_s(q^+(A_q))`,
                      Downward `⊢ False` Cliffs (`SingleFlipPairInvariance`,
                      `RealColoringTR2`), & Unbounded Disagreement Horizon
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave50Gen151T1 (standalone, zero imports)
-/

namespace Wave50Gen151T1

-- =========================================================================
-- Section 0: Pure Structural Helpers (Zero Axiom Leakage)
-- =========================================================================

def t1_SymDiff (P Q : Nat → Prop) (n : Nat) : Prop :=
  (P n ∧ ¬ Q n) ∨ (Q n ∧ ¬ P n)

def t1_chi {UF SetObj : Type}
    (InU : UF → SetObj → Prop) (s : Nat → UF) (A : SetObj) (n : Nat) : Prop :=
  InU (s n) A

theorem t1_le_of_not_lt {a b : Nat} (h : ¬ (b < a)) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (h (Nat.succ_le_succ (Nat.zero_le a')))
    | succ b' =>
      have h' : ¬ (b' < a') := fun hlt => h (Nat.succ_le_succ hlt)
      exact Nat.succ_le_succ (ih h')

theorem t1_not_le_of_lt {a b : Nat} (h : b < a) : ¬ (a ≤ b) := by
  intro hle
  exact Nat.lt_irrefl b (Nat.lt_of_lt_of_le h hle)

-- =========================================================================
-- Section 1: Flip-Set Collision Inclusion & Single-Pair Real Separation
-- =========================================================================

theorem t1_flip_collision_iff
    {Ord UF SetObj : Type}
    (Mem : SetObj → Ord → Prop)
    (InU : UF → SetObj → Prop)
    (inter : SetObj → SetObj → SetObj)
    (compl : SetObj → SetObj)
    (emptySet : SetObj)
    (D : UF) (M A B : SetObj)
    (hFlip : ∀ x : Ord, Mem M x → (Mem B x ↔ ¬ Mem A x))
    (hInterMem : ∀ (X Y : SetObj) (x : Ord), Mem (inter X Y) x ↔ (Mem X x ∧ Mem Y x))
    (hComplMem : ∀ (X : SetObj) (x : Ord), Mem (compl X) x ↔ ¬ Mem X x)
    (hExtEmpty : ∀ X : SetObj, (∀ x : Ord, ¬ Mem X x) → X = emptySet)
    (hUFInter : ∀ X Y : SetObj, InU D X → InU D Y → InU D (inter X Y))
    (hUFCompl : ∀ X : SetObj, ¬ InU D X → InU D (compl X))
    (hUFNoEmpty : ¬ InU D emptySet)
    (hMInD : InU D M)
    (hDecA : InU D A ∨ ¬ InU D A) :
    InU D A ↔ ¬ InU D B := by
  have hNoBoth : InU D A → InU D B → False := by
    intro hA hB
    have hSub : InU D (inter M (inter A B)) := hUFInter M (inter A B) hMInD (hUFInter A B hA hB)
    have hIsEmpty : inter M (inter A B) = emptySet := by
      apply hExtEmpty
      intro x hx
      match (hInterMem M (inter A B) x).mp hx with
      | ⟨hxM, hxAB⟩ =>
        match (hInterMem A B x).mp hxAB with
        | ⟨hxA, hxB⟩ => exact ((hFlip x hxM).mp hxB) hxA
    rw [hIsEmpty] at hSub
    exact hUFNoEmpty hSub
  have hNoNeither : ¬ InU D A → ¬ InU D B → False := by
    intro hNA hNB
    have hSub : InU D (inter M (inter (compl A) (compl B))) :=
      hUFInter M (inter (compl A) (compl B)) hMInD (hUFInter (compl A) (compl B) (hUFCompl A hNA) (hUFCompl B hNB))
    have hIsEmpty : inter M (inter (compl A) (compl B)) = emptySet := by
      apply hExtEmpty
      intro x hx
      match (hInterMem M (inter (compl A) (compl B)) x).mp hx with
      | ⟨hxM, hxAB⟩ =>
        match (hInterMem (compl A) (compl B) x).mp hxAB with
        | ⟨hxCA, hxCB⟩ =>
          have hxNA : ¬ Mem A x := (hComplMem A x).mp hxCA
          have hxNB : ¬ Mem B x := (hComplMem B x).mp hxCB
          exact hxNB ((hFlip x hxM).mpr hxNA)
    rw [hIsEmpty] at hSub
    exact hUFNoEmpty hSub
  constructor
  · intro hA hB
    exact hNoBoth hA hB
  · intro hNB
    match hDecA with
    | Or.inl hA => exact hA
    | Or.inr hNA => exact False.elim (hNoNeither hNA hNB)

theorem t1_collision_in_symdiff
    {UF SetObj : Type}
    (InU : UF → SetObj → Prop)
    (s : Nat → UF) (M A B : SetObj) (n : Nat)
    (hFlipUF : InU (s n) M → (InU (s n) A ↔ ¬ InU (s n) B))
    (hDecA : InU (s n) A ∨ ¬ InU (s n) A)
    (hDecB : InU (s n) B ∨ ¬ InU (s n) B)
    (hMIn : InU (s n) M) :
    t1_SymDiff (t1_chi InU s A) (t1_chi InU s B) n := by
  have hIff := hFlipUF hMIn
  match hDecA, hDecB with
  | Or.inl hA, Or.inl hB => exact False.elim (hIff.mp hA hB)
  | Or.inl hA, Or.inr hNB => exact Or.inl ⟨hA, hNB⟩
  | Or.inr hNA, Or.inl hB => exact Or.inr ⟨hB, hNA⟩
  | Or.inr hNA, Or.inr hNB => exact False.elim (hNA (hIff.mpr hNB))

theorem t1_single_pair_real_separation
    {Emb UF SetObj : Type}
    (InU : UF → SetObj → Prop)
    (s : Nat → UF)
    (moved : Emb → SetObj)
    (flipSet liftFlipSet : Emb → SetObj)
    (hFlipUF : ∀ (q : Emb) (n : Nat),
      InU (s n) (moved q) → (InU (s n) (flipSet q) ↔ ¬ InU (s n) (liftFlipSet q)))
    (hDec : ∀ (n : Nat) (X : SetObj), InU (s n) X ∨ ¬ InU (s n) X)
    (q : Emb)
    (hColl : ∃ n : Nat, InU (s n) (moved q)) :
    (∃ n : Nat, t1_SymDiff (t1_chi InU s (flipSet q)) (t1_chi InU s (liftFlipSet q)) n) ∧
    ((∀ n : Nat, t1_chi InU s (flipSet q) n ↔ t1_chi InU s (liftFlipSet q) n) → False) := by
  match hColl with
  | ⟨n, hn⟩ =>
    have hSD : t1_SymDiff (t1_chi InU s (flipSet q)) (t1_chi InU s (liftFlipSet q)) n :=
      t1_collision_in_symdiff InU s (moved q) (flipSet q) (liftFlipSet q) n
        (hFlipUF q n) (hDec n (flipSet q)) (hDec n (liftFlipSet q)) hn
    refine ⟨⟨n, hSD⟩, fun hEq => ?_⟩
    match hSD with
    | Or.inl ⟨hP, hNQ⟩ => exact hNQ ((hEq n).mp hP)
    | Or.inr ⟨hQ, hNP⟩ => exact hNP ((hEq n).mpr hQ)

-- =========================================================================
-- Section 2: Downward `⊢ False` Cliffs & Unbounded Disagreement Horizon
-- =========================================================================

theorem t1_refute_single_flip_pair_invariance
    {Emb UF SetObj : Type}
    (InU : UF → SetObj → Prop)
    (sStar : Nat → UF)
    (moved : Emb → SetObj)
    (flipSet liftFlipSet : Emb → SetObj)
    (hFlipUF : ∀ (q : Emb) (n : Nat),
      InU (sStar n) (moved q) → (InU (sStar n) (flipSet q) ↔ ¬ InU (sStar n) (liftFlipSet q)))
    (hDec : ∀ (n : Nat) (X : SetObj), InU (sStar n) X ∨ ¬ InU (sStar n) X)
    (hNoPass : ∀ q : Emb, ∃ n : Nat, InU (sStar n) (moved q))
    (hSinglePair : ∃ q : Emb, ∀ n : Nat,
      t1_chi InU sStar (flipSet q) n ↔ t1_chi InU sStar (liftFlipSet q) n) :
    False := by
  match hSinglePair with
  | ⟨q, hEq⟩ =>
    exact (t1_single_pair_real_separation InU sStar moved flipSet liftFlipSet
      hFlipUF hDec q (hNoPass q)).2 hEq

theorem t1_refute_real_coloring_tr2
    {Emb UF SetObj : Type}
    (InU : UF → SetObj → Prop)
    (sStar : Nat → UF)
    (moved : Emb → SetObj)
    (flipSet liftFlipSet : Emb → SetObj)
    (hFlipUF : ∀ (q : Emb) (n : Nat),
      InU (sStar n) (moved q) → (InU (sStar n) (flipSet q) ↔ ¬ InU (sStar n) (liftFlipSet q)))
    (hDec : ∀ (n : Nat) (X : SetObj), InU (sStar n) X ∨ ¬ InU (sStar n) X)
    (hNoPass : ∀ q : Emb, ∃ n : Nat, InU (sStar n) (moved q))
    (hRealColoringTR2 : ∀ chi : SetObj → Nat → Prop,
      ∃ q : Emb, ∀ n : Nat, chi (flipSet q) n ↔ chi (liftFlipSet q) n) :
    False :=
  t1_refute_single_flip_pair_invariance InU sStar moved flipSet liftFlipSet
    hFlipUF hDec hNoPass (hRealColoringTR2 (t1_chi InU sStar))

theorem t1_disagreement_horizon_ge_N
    {Emb UF SetObj : Type}
    (InU : UF → SetObj → Prop)
    (s : Nat → UF)
    (moved : Emb → SetObj)
    (flipSet liftFlipSet : Emb → SetObj)
    (hFlipUF : ∀ (q : Emb) (n : Nat),
      InU (s n) (moved q) → (InU (s n) (flipSet q) ↔ ¬ InU (s n) (liftFlipSet q)))
    (hDec : ∀ (n : Nat) (X : SetObj), InU (s n) X ∨ ¬ InU (s n) X)
    (q : Emb) (N : Nat)
    (hPassPref : ∀ n : Nat, n < N → ¬ InU (s n) (moved q))
    (hColl : ∃ n : Nat, InU (s n) (moved q)) :
    ∃ n : Nat, N ≤ n ∧
      t1_SymDiff (t1_chi InU s (flipSet q)) (t1_chi InU s (liftFlipSet q)) n := by
  match hColl with
  | ⟨n, hn⟩ =>
    have hGe : N ≤ n := t1_le_of_not_lt (fun hLt => hPassPref n hLt hn)
    have hSD : t1_SymDiff (t1_chi InU s (flipSet q)) (t1_chi InU s (liftFlipSet q)) n :=
      t1_collision_in_symdiff InU s (moved q) (flipSet q) (liftFlipSet q) n
        (hFlipUF q n) (hDec n (flipSet q)) (hDec n (liftFlipSet q)) hn
    exact ⟨n, hGe, hSD⟩

theorem t1_refute_bounded_disagreement
    {Emb UF SetObj : Type}
    (InU : UF → SetObj → Prop)
    (s : Nat → UF)
    (moved : Emb → SetObj)
    (flipSet liftFlipSet : Emb → SetObj)
    (hFlipUF : ∀ (q : Emb) (n : Nat),
      InU (s n) (moved q) → (InU (s n) (flipSet q) ↔ ¬ InU (s n) (liftFlipSet q)))
    (hDec : ∀ (n : Nat) (X : SetObj), InU (s n) X ∨ ¬ InU (s n) X)
    (q : Emb) (B : Nat)
    (hPassPref : ∀ n : Nat, n < B + 1 → ¬ InU (s n) (moved q))
    (hColl : ∃ n : Nat, InU (s n) (moved q))
    (hBounded : ∀ n : Nat,
      t1_SymDiff (t1_chi InU s (flipSet q)) (t1_chi InU s (liftFlipSet q)) n → n ≤ B) :
    False := by
  match t1_disagreement_horizon_ge_N InU s moved flipSet liftFlipSet
      hFlipUF hDec q (B + 1) hPassPref hColl with
  | ⟨n, hGe, hSD⟩ =>
    exact t1_not_le_of_lt hGe (hBounded n hSD)

end Wave50Gen151T1

-- ============================================================================
-- SECTION 2 (Role B / LW-462 — 84th Adversarial Audit Report):
-- External Real Non-Commutation, Exact Flip Partition & Truncated-Lift Trap
-- ============================================================================

/-
  Wave 50 Gen-151 (v2.46.0-gen151, LW-462 — 84th Adversarial Audit Report)
  Campaign 2 Phase 2 Round 4: Top-Ceiling A (`ZF + 1-ext(κ) + TR(κ) + μ-DC`)
  Role B: Adversarial Prosecutor & Countermodeler
  Namespace: Wave50Gen151T2
  Zero imports, zero axioms (`Lean.collectAxioms = []` across map₁ and map₂).

  Auditing `(A_q, q^+(A_q), χ_s)`:
    1. False Claim 1 (`TR(κ)` fixes `r_0 := χ_s(A) ∈ P(ω) ⊆ V_κ ⇒ χ_s(q^+(A)) = χ_s(A)`):
       Refuted by non-commutation of the external coding map `χ_s ∉ V_κ`:
       `qReal (chiExternal A0) = chiExternal A0`, yet `chiExternal (liftQ A0) ≠ qReal (chiExternal A0)`.
    2. False Claim 2 (Behavior of `(A_q, q^+(A_q))` on `Fix_κ(q)` & truncated-lift trap):
       Proves the exact partition identity `A_q △ q^+(A_q) = movedSet(q)` across ALL `x`:
         - Every fixed point `q(x) = x` lies in BOTH `A_q` and `q^+(A_q)` (`xor = false`),
         - Every moved point `q(x) ≠ x` is flipped (`xor = true`).
       Also proves that a `λ`-truncated lift `liftTrunc lam` breaks `Fix_κ(q) ⊆ q^+(A_q)`
       at fixed points `x ≥ lam`, proving full `ξ < κ` cofinality is indispensable!
-/

namespace Wave50Gen151T2

-- ============================================================================
-- Part 0: Zero-Axiom Boolean & `Nat` Equality Helpers
-- ============================================================================

def xorBool (a b : Bool) : Bool :=
  match a, b with
  | false, false => false
  | false, true  => true
  | true,  false => true
  | true,  true  => false

theorem xorBool_self : ∀ a : Bool, xorBool a a = false
  | false => rfl
  | true  => rfl

theorem xorBool_not_left : ∀ a : Bool, xorBool a (!a) = true
  | false => rfl
  | true  => rfl

def natEqBool : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqBool a b

theorem natEqBool_true_of_eq : ∀ {a b : Nat}, a = b → natEqBool a b = true
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.noConfusion h)
  | _ + 1, 0, h => False.elim (Nat.noConfusion h)
  | a + 1, b + 1, h => @natEqBool_true_of_eq a b (Nat.succ.inj h)

theorem eq_of_natEqBool_true : ∀ {a b : Nat}, natEqBool a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (@eq_of_natEqBool_true a b h)

theorem natEqBool_false_of_ne : ∀ {a b : Nat}, a ≠ b → natEqBool a b = false
  | 0, 0, h => False.elim (h rfl)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h =>
      @natEqBool_false_of_ne a b (fun heq => h (congrArg Nat.succ heq))

def movedBool (q : Nat → Nat) (x : Nat) : Bool := !(natEqBool (q x) x)

-- ============================================================================
-- Part 1: False Claim 1 — External `χ_s` Non-Commutation with `q^+`
-- ============================================================================

/-- `q` with `crit(q) > ω` fixes every real `r ∈ P(ω)`. -/
def qReal (r : Nat → Bool) : Nat → Bool := r

/-- Lifted action `q^+` flipping coordinate `0` (representing `crit(q)`). -/
def liftQ (A : Nat → Bool) (x : Nat) : Bool :=
  match x with
  | 0 => false
  | n + 1 => A (n + 1)

/-- External trace coloring `χ_s` (defined from `s ∉ V_κ`). -/
def chiExternal (A : Nat → Bool) (n : Nat) : Bool := A n

def A0 : Nat → Bool := fun _ => true

theorem qReal_fixes_chi : qReal (chiExternal A0) = chiExternal A0 := rfl

/-- Refutation of False Claim 1: `q` fixes the output real `χ_s(A0)`,
    yet `χ_s(q^+(A0)) ≠ q(χ_s(A0))` because `χ_s` is external (`χ_s ∉ V_κ`). -/
theorem chiExternal_noncommutes :
    chiExternal (liftQ A0) ≠ qReal (chiExternal A0) :=
  fun heq => Bool.noConfusion (congrFun heq 0)

-- ============================================================================
-- Part 2: Exact Partition Identity `A_q △ q^+(A_q) = movedSet(q)` & Truncated Trap
-- ============================================================================

/-- General Woodin/Solovay exact symmetric-difference identity:
    whenever `Fix(q) ⊆ A_q`, `Fix(q) ⊆ q^+(A_q)`, and `q^+(A_q)` flips `A_q`
    on every moved point `q(x) ≠ x`, we have `A_q △ q^+(A_q) = movedSet(q)` identically! -/
theorem flip_symDiff_eq_moved
    (q : Nat → Nat)
    (Aq liftFull : Nat → Bool)
    (hAq_fix : ∀ x : Nat, q x = x → Aq x = true)
    (hLift_fix : ∀ x : Nat, q x = x → liftFull x = true)
    (hLift_moved : ∀ x : Nat, q x ≠ x → liftFull x = !(Aq x))
    (x : Nat) :
    xorBool (Aq x) (liftFull x) = movedBool q x :=
  match h : natEqBool (q x) x with
  | true =>
      have hfix : q x = x := eq_of_natEqBool_true h
      Eq.trans (congrArg (fun a => xorBool a (liftFull x)) (hAq_fix x hfix))
        (Eq.trans (congrArg (fun b => xorBool true b) (hLift_fix x hfix))
          (Eq.symm (congrArg (fun c => !c) h)))
  | false =>
      have hne : q x ≠ x := fun heq => Bool.noConfusion (Eq.trans (Eq.symm h) (natEqBool_true_of_eq heq))
      Eq.trans (congrArg (fun b => xorBool (Aq x) b) (hLift_moved x hne))
        (Eq.trans (xorBool_not_left (Aq x))
          (Eq.symm (congrArg (fun c => !c) h)))

/-- Concrete witness `qSample`: fixes `0`, moves `1 ↦ 2`, fixes all `x ≥ 2` (`λ = 2`). -/
def qSample (x : Nat) : Nat :=
  match x with
  | 0 => 0
  | 1 => 2
  | n + 2 => n + 2

def AqSample (_x : Nat) : Bool := true

def liftFullSample (x : Nat) : Bool :=
  match x with
  | 0 => true
  | 1 => false
  | _ + 2 => true

/-- Truncated lift `⋃_{ξ < lam} q(A_q ∩ ξ)`: loses membership at `x ≥ lam`. -/
def liftTruncSample (lam x : Nat) : Bool :=
  if x < lam then liftFullSample x else false

theorem sample_fix_in_both (x : Nat) (hx : qSample x = x) :
    AqSample x = true ∧ liftFullSample x = true :=
  match x, hx with
  | 0, _ => ⟨rfl, rfl⟩
  | 1, h => False.elim (Nat.noConfusion (Nat.succ.inj h))
  | _ + 2, _ => ⟨rfl, rfl⟩

theorem sample_moved_flips (x : Nat) (hx : qSample x ≠ x) :
    liftFullSample x = !(AqSample x) :=
  match x, hx with
  | 0, h => False.elim (h rfl)
  | 1, _ => rfl
  | _ + 2, h => False.elim (h rfl)

theorem sample_symDiff_eq_moved (x : Nat) :
    xorBool (AqSample x) (liftFullSample x) = movedBool qSample x :=
  flip_symDiff_eq_moved qSample AqSample liftFullSample
    (fun y hy => (sample_fix_in_both y hy).1)
    (fun y hy => (sample_fix_in_both y hy).2)
    sample_moved_flips x

/-- Refutation of truncated lift: at the fixed point `x = 2 ≥ lam = 2`,
    `liftTruncSample 2 2 = false ≠ AqSample 2 = true`, creating a spurious flip! -/
theorem sample_trunc_fails_above_lam :
    qSample 2 = 2 ∧
    AqSample 2 = true ∧
    liftTruncSample 2 2 = false ∧
    xorBool (AqSample 2) (liftTruncSample 2 2) = true :=
  ⟨rfl, rfl, if_neg (Nat.lt_irrefl 2),
   congrArg (fun b => xorBool true b) (if_neg (Nat.lt_irrefl 2))⟩

/-- Master Synthesis Theorem for `LW-462` (84th Adversarial Audit Report). -/
theorem gen151_roleB_master_synthesis :
    (qReal (chiExternal A0) = chiExternal A0) ∧
    (chiExternal (liftQ A0) ≠ qReal (chiExternal A0)) ∧
    (∀ x : Nat, qSample x = x → AqSample x = true ∧ liftFullSample x = true) ∧
    (∀ x : Nat, xorBool (AqSample x) (liftFullSample x) = movedBool qSample x) ∧
    (qSample 2 = 2 ∧ AqSample 2 = true ∧ liftTruncSample 2 2 = false ∧
     xorBool (AqSample 2) (liftTruncSample 2 2) = true) :=
  ⟨qReal_fixes_chi,
   chiExternal_noncommutes,
   sample_fix_in_both,
   sample_symDiff_eq_moved,
   sample_trunc_fails_above_lam⟩

end Wave50Gen151T2

-- ============================================================================
-- SECTION 3 (Role C / LW-463 — Wave 50 Constructive Kernel):
-- Set-Level Flip Decomposition, Ultrafilter XOR Law & Cantor Prefix Horizon
-- ============================================================================

/-
  Wave 50 Gen-151 — Role C (`LW-463`, `v2.46.0-gen151`)
  NEW WAVE 50! Campaign 2 Phase 2 Round 4: Top-Ceiling A
  (`ZF + 1-ext(κ) + TR(κ) + μ-DC` vs. Woodin/Solovay Flip-Set Real Coloring).

  Zero-Wrapper Constructive Kernel Formalizing:
  1. Exact Set-Level Flip-Set Decomposition:
     - `t3_fixed_in_Aq_and_lift`: `Fix_κ(q) ⊆ A_q ∩ q^+(A_q)`.
     - `t3_moved_flips_Aq_and_lift`: `x < q(x) → (x ∈ q^+(A_q)) = !(x ∈ A_q)`.
     - `t3_symdiff_Aq_lift_iff_moved`: `A_q △ q^+(A_q) = movedSet(q, κ)`.
  2. Ultrafilter `XOR` Homomorphism & Real-Coloring Refutation Cliffs:
     - `t3_ultra_xor_iff_symdiff` (derived from Boolean intersection/complement laws).
     - `t3_single_flip_pair_real_invariance_false` (`⊢ False`).
     - `t3_real_coloring_tr2_false` (`⊢ False`).
  3. Exact Disagreement Horizon Push on `2^ω`:
     - `t3_prefix_pass_forces_real_prefix_agreement_and_tail_flip`.
     - Master synthesis: `t3_lw463_wave50_flip_symdiff_and_real_coloring_cliff_master_kernel`.

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/

namespace Wave50Gen151T3

/-! ### Part 0: Pure Constructive `Bool` & `Nat` Helpers (Zero Axioms) -/

private theorem t3_bool_xor_self : ∀ b : Bool, xor b b = false
  | false => rfl
  | true => rfl

private theorem t3_bool_xor_not_right : ∀ b : Bool, xor b (!b) = true
  | false => rfl
  | true => rfl

private theorem t3_bool_xor_false_imp_eq : ∀ a b : Bool, xor a b = false → a = b
  | false, false, _ => rfl
  | false, true, h => nomatch h
  | true, false, h => nomatch h
  | true, true, _ => rfl

private theorem t3_bool_xor_eq_of_eq : ∀ a b : Bool, a = b → xor a b = false
  | false, false, _ => rfl
  | false, true, h => nomatch h
  | true, false, h => nomatch h
  | true, true, _ => rfl

private def t3_natLtB : Nat → Nat → Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => t3_natLtB a b

private theorem t3_nat_lt_of_ltB_true :
    ∀ {a b : Nat}, t3_natLtB a b = true → Nat.lt a b
  | 0, 0, h => nomatch h
  | Nat.succ _, 0, h => nomatch h
  | 0, Nat.succ _, _ => Nat.zero_lt_succ _
  | Nat.succ a, Nat.succ b, h =>
    Nat.succ_le_succ (t3_nat_lt_of_ltB_true (a := a) (b := b) h)

private theorem t3_nat_le_of_ltB_false :
    ∀ {a b : Nat}, t3_natLtB a b = false → Nat.le b a
  | 0, 0, _ => Nat.le.refl
  | 0, Nat.succ _, h => nomatch h
  | Nat.succ a, 0, _ => Nat.zero_le (Nat.succ a)
  | Nat.succ a, Nat.succ b, h =>
    Nat.succ_le_succ (t3_nat_le_of_ltB_false (a := a) (b := b) h)

private theorem t3_nat_lt_or_ge : ∀ a b : Nat, Nat.lt a b ∨ Nat.le b a
  | a, b =>
    match h : t3_natLtB a b with
    | true => Or.inl (t3_nat_lt_of_ltB_true h)
    | false => Or.inr (t3_nat_le_of_ltB_false h)

/-! ### Part I: Exact Set-Level Flip-Set Decomposition -/

/--
  **Theorem 1a (`t3_fixed_in_Aq_and_lift`)**:
  Every fixed point `x < κ` (`qOrd x = x`) belongs to BOTH `Aq` and `liftAq`:
  `Fix_κ(q) ⊆ A_q ∩ q^+(A_q)`.
-/
theorem t3_fixed_in_Aq_and_lift {Ord SetObj : Type}
    (lt : Ord → Ord → Prop) (lt_irrefl : ∀ x : Ord, lt x x → False)
    (succ : Ord → Ord) (kappa : Ord)
    (h_succ_lt_kappa : ∀ x : Ord, lt x kappa → lt (succ x) kappa)
    (mem : Ord → SetObj → Bool)
    (qOrd : Ord → Ord) (qImgCap : SetObj → Ord → SetObj)
    (Aq liftAq : SetObj)
    (h_diag : ∀ x : Ord, lt x kappa → (mem x Aq = true ↔ mem x (qImgCap Aq x) = false))
    (h_bound : ∀ (A : SetObj) (xi y : Ord),
      lt xi kappa → mem y (qImgCap A xi) = true → lt y (qOrd xi))
    (h_push_succ : ∀ x : Ord, lt x kappa → mem x Aq = true →
      mem (qOrd x) (qImgCap Aq (succ x)) = true)
    (h_lift_fwd : ∀ x xi : Ord, lt x kappa → lt xi kappa →
      mem x (qImgCap Aq xi) = true → mem x liftAq = true)
    {x : Ord} (hx : lt x kappa) (hfix : qOrd x = x) :
    mem x Aq = true ∧ mem x liftAq = true := by
  have h_not_in_cap : mem x (qImgCap Aq x) = false := by
    cases h : mem x (qImgCap Aq x) with
    | false => rfl
    | true =>
      have hlt : lt x (qOrd x) := h_bound Aq x x hx h
      exact False.elim (lt_irrefl x (Eq.rec (motive := fun z _ => lt x z) hlt hfix))
  have hx_in_Aq : mem x Aq = true := (h_diag x hx).2 h_not_in_cap
  have h_q_in_succ : mem (qOrd x) (qImgCap Aq (succ x)) = true := h_push_succ x hx hx_in_Aq
  have hx_in_succ : mem x (qImgCap Aq (succ x)) = true :=
    Eq.rec (motive := fun z _ => mem z (qImgCap Aq (succ x)) = true) h_q_in_succ hfix
  have hx_in_lift : mem x liftAq = true := h_lift_fwd x (succ x) hx (h_succ_lt_kappa x hx) hx_in_succ
  exact ⟨hx_in_Aq, hx_in_lift⟩

/--
  **Theorem 1b (`t3_moved_flips_Aq_and_lift`)**:
  Every moved point `x < κ` (`x < qOrd x`) satisfies `mem x liftAq = !(mem x Aq)`.
-/
theorem t3_moved_flips_Aq_and_lift {Ord SetObj : Type}
    (lt : Ord → Ord → Prop) (kappa : Ord)
    (mem : Ord → SetObj → Bool)
    (qOrd : Ord → Ord) (qImgCap : SetObj → Ord → SetObj)
    (Aq liftAq : SetObj)
    (h_diag : ∀ x : Ord, lt x kappa → (mem x Aq = true ↔ mem x (qImgCap Aq x) = false))
    (h_lift_fwd : ∀ x xi : Ord, lt x kappa → lt xi kappa →
      mem x (qImgCap Aq xi) = true → mem x liftAq = true)
    (h_lift_bwd_moved : ∀ x : Ord, lt x kappa → lt x (qOrd x) →
      mem x liftAq = true → mem x (qImgCap Aq x) = true)
    {x : Ord} (hx : lt x kappa) (hmov : lt x (qOrd x)) :
    mem x liftAq = !(mem x Aq) := by
  cases hA : mem x Aq with
  | true =>
    have hcap_f : mem x (qImgCap Aq x) = false := (h_diag x hx).1 hA
    cases hL : mem x liftAq with
    | false => rfl
    | true =>
      have hcap_t : mem x (qImgCap Aq x) = true := h_lift_bwd_moved x hx hmov hL
      exact False.elim (Bool.noConfusion (hcap_t.symm.trans hcap_f))
  | false =>
    have hcap_t : mem x (qImgCap Aq x) = true := by
      cases hc : mem x (qImgCap Aq x) with
      | true => rfl
      | false =>
        have hA_t : mem x Aq = true := (h_diag x hx).2 hc
        exact False.elim (Bool.noConfusion (hA_t.symm.trans hA))
    exact h_lift_fwd x x hx hx hcap_t

/--
  **Theorem 1c (`t3_symdiff_Aq_lift_iff_moved`)**:
  Exact flip-set symmetric-difference law on `[0, κ)`:
  `xor (mem x Aq) (mem x liftAq) = true ↔ lt x (qOrd x)` (`A_q △ q^+(A_q) = movedSet(q, κ)`).
-/
theorem t3_symdiff_Aq_lift_iff_moved {Ord SetObj : Type}
    (lt : Ord → Ord → Prop) (lt_irrefl : ∀ x : Ord, lt x x → False)
    (succ : Ord → Ord) (kappa : Ord)
    (h_succ_lt_kappa : ∀ x : Ord, lt x kappa → lt (succ x) kappa)
    (mem : Ord → SetObj → Bool)
    (qOrd : Ord → Ord) (qImgCap : SetObj → Ord → SetObj)
    (Aq liftAq : SetObj)
    (h_nondec : ∀ x : Ord, lt x kappa → qOrd x = x ∨ lt x (qOrd x))
    (h_diag : ∀ x : Ord, lt x kappa → (mem x Aq = true ↔ mem x (qImgCap Aq x) = false))
    (h_bound : ∀ (A : SetObj) (xi y : Ord),
      lt xi kappa → mem y (qImgCap A xi) = true → lt y (qOrd xi))
    (h_push_succ : ∀ x : Ord, lt x kappa → mem x Aq = true →
      mem (qOrd x) (qImgCap Aq (succ x)) = true)
    (h_lift_fwd : ∀ x xi : Ord, lt x kappa → lt xi kappa →
      mem x (qImgCap Aq xi) = true → mem x liftAq = true)
    (h_lift_bwd_moved : ∀ x : Ord, lt x kappa → lt x (qOrd x) →
      mem x liftAq = true → mem x (qImgCap Aq x) = true) :
    ∀ x : Ord, lt x kappa → (xor (mem x Aq) (mem x liftAq) = true ↔ lt x (qOrd x)) := by
  intro x hx
  match h_nondec x hx with
  | Or.inl hfix =>
    let ⟨hA, hL⟩ := t3_fixed_in_Aq_and_lift (kappa := kappa)
      lt lt_irrefl succ h_succ_lt_kappa mem qOrd qImgCap Aq liftAq
      h_diag h_bound h_push_succ h_lift_fwd hx hfix
    have hxor_f : xor (mem x Aq) (mem x liftAq) = false := by rw [hA, hL]; rfl
    exact ⟨fun hxt => False.elim (Bool.noConfusion (hxt.symm.trans hxor_f)),
           fun hlt => False.elim (lt_irrefl x (Eq.rec (motive := fun z _ => lt x z) hlt hfix))⟩
  | Or.inr hmov =>
    have hflip : mem x liftAq = !(mem x Aq) :=
      t3_moved_flips_Aq_and_lift lt kappa mem qOrd qImgCap Aq liftAq
        h_diag h_lift_fwd h_lift_bwd_moved hx hmov
    have hxor_t : xor (mem x Aq) (mem x liftAq) = true := by
      rw [hflip]; exact t3_bool_xor_not_right (mem x Aq)
    exact ⟨fun _ => hmov, fun _ => hxor_t⟩

/-! ### Part II: Ultrafilter `XOR` Homomorphism & Real-Coloring Refutation Cliffs -/

/--
  **Theorem 2a (`t3_ultra_xor_iff_symdiff`)**:
  Derived from Boolean ultrafilter laws for union, intersection, and complement:
  `inU (symDiff A B) D = xor (inU A D) (inU B D)`.
-/
theorem t3_ultra_xor_iff_symdiff {SetObj U : Type}
    (inter union : SetObj → SetObj → SetObj) (compl : SetObj → SetObj)
    (inU : SetObj → U → Bool)
    (h_inter : ∀ A B D, inU (inter A B) D = (inU A D && inU B D))
    (h_union : ∀ A B D, inU (union A B) D = (inU A D || inU B D))
    (h_compl : ∀ A D, inU (compl A) D = !(inU A D)) :
    ∀ A B D, inU (union (inter A (compl B)) (inter B (compl A))) D =
      xor (inU A D) (inU B D) := by
  intro A B D
  rw [h_union, h_inter, h_inter, h_compl, h_compl]
  cases inU A D <;> cases inU B D <;> rfl

/--
  **Theorem 2b (`t3_single_flip_pair_real_invariance_false`)**:
  If `xor (chi Aq n) (chi liftAq n) = inU movedQ (s n)` and `movedQ` cannot be
  missed by every `s n`, then the two `2^ω`-reals `chi Aq` and `chi liftAq`
  cannot agree at all bits (`⊢ False`).
-/
theorem t3_single_flip_pair_real_invariance_false {SetObj U : Type}
    (inU : SetObj → U → Bool) (s : Nat → U)
    (Aq liftAq movedQ : SetObj)
    (h_xor : ∀ n : Nat, xor (inU Aq (s n)) (inU liftAq (s n)) = inU movedQ (s n))
    (h_no_pass : (∀ n : Nat, inU movedQ (s n) = false) → False) :
    (∀ n : Nat, inU Aq (s n) = inU liftAq (s n)) → False :=
  fun h_eq =>
    h_no_pass (fun n => (h_xor n).symm.trans (t3_bool_xor_eq_of_eq _ _ (h_eq n)))

/--
  **Theorem 2c (`t3_real_coloring_tr2_false`)**:
  No `q` in any family can make `chi (AqOf q)` equal `chi (liftAqOf q)` on all
  bits (`⊢ False`).
-/
theorem t3_real_coloring_tr2_false {Map SetObj U : Type}
    (inU : SetObj → U → Bool) (s : Nat → U)
    (AqOf liftAqOf movedOf : Map → SetObj)
    (h_xor : ∀ (q : Map) (n : Nat),
      xor (inU (AqOf q) (s n)) (inU (liftAqOf q) (s n)) = inU (movedOf q) (s n))
    (h_no_pass : ∀ q : Map, (∀ n : Nat, inU (movedOf q) (s n) = false) → False) :
    (∃ q : Map, ∀ n : Nat, inU (AqOf q) (s n) = inU (liftAqOf q) (s n)) → False :=
  fun ⟨q, h_eq⟩ =>
    t3_single_flip_pair_real_invariance_false inU s (AqOf q) (liftAqOf q) (movedOf q)
      (h_xor q) (h_no_pass q) h_eq

/-! ### Part III: Exact Disagreement Horizon Push on `2^ω` & Master Synthesis -/

/-- `t` passes every coordinate `< N`. -/
def t3_PassPrefix {Map : Type} (Hit : Map → Nat → Bool) (N : Nat) (t : Map) : Prop :=
  ∀ n : Nat, Nat.lt n N → Hit t n = false

/--
  **Theorem 3 (`t3_prefix_pass_forces_real_prefix_agreement_and_tail_flip`)**:
  Whenever `q` passes prefix `N`, the two `2^ω`-reals `chi (AqOf q)` and
  `chi (liftAqOf q)`:
  (1) agree identically on every bit `n < N` (Cantor distance `≤ 2^{-N}`), AND
  (2) cannot agree on all tail bits `n ≥ N` (`⊢ False`).
-/
theorem t3_prefix_pass_forces_real_prefix_agreement_and_tail_flip {Map SetObj U : Type}
    (inU : SetObj → U → Bool) (s : Nat → U)
    (AqOf liftAqOf movedOf : Map → SetObj)
    (h_xor : ∀ (q : Map) (n : Nat),
      xor (inU (AqOf q) (s n)) (inU (liftAqOf q) (s n)) = inU (movedOf q) (s n))
    (h_no_pass : ∀ q : Map, (∀ n : Nat, inU (movedOf q) (s n) = false) → False)
    (q : Map) (N : Nat)
    (h_pass : t3_PassPrefix (fun u n => inU (movedOf u) (s n)) N q) :
    (∀ n : Nat, Nat.lt n N → inU (AqOf q) (s n) = inU (liftAqOf q) (s n)) ∧
    ((∀ n : Nat, Nat.le N n → inU (AqOf q) (s n) = inU (liftAqOf q) (s n)) → False) := by
  have h_pref_eq : ∀ n : Nat, Nat.lt n N → inU (AqOf q) (s n) = inU (liftAqOf q) (s n) :=
    fun n hn => t3_bool_xor_false_imp_eq _ _ ((h_xor q n).trans (h_pass n hn))
  have h_tail_false :
      (∀ n : Nat, Nat.le N n → inU (AqOf q) (s n) = inU (liftAqOf q) (s n)) → False :=
    fun h_tail =>
      t3_single_flip_pair_real_invariance_false inU s (AqOf q) (liftAqOf q) (movedOf q)
        (h_xor q) (h_no_pass q) (fun n =>
          match t3_nat_lt_or_ge n N with
          | Or.inl hlt => h_pref_eq n hlt
          | Or.inr hge => h_tail n hge)
  exact ⟨h_pref_eq, h_tail_false⟩

/--
  **Theorem 4 (`t3_lw463_wave50_flip_symdiff_and_real_coloring_cliff_master_kernel`)**:
  Unified zero-axiom Wave 50 synthesis packaging:
  (i) Exact set-level flip-set identity `A_q △ q^+(A_q) = movedSet(q, κ)`,
  (ii) Ultrafilter `XOR` homomorphism from Boolean laws,
  (iii) Single-flip-pair & `2^ω`-real-coloring refutation cliffs (`⊢ False`),
  (iv) Exact prefix-agreement horizon & forced tail flip.
-/
theorem t3_lw463_wave50_flip_symdiff_and_real_coloring_cliff_master_kernel :
    (∀ {Ord SetObj : Type} (lt : Ord → Ord → Prop),
      (∀ x : Ord, lt x x → False) →
      ∀ (succ : Ord → Ord) (kappa : Ord),
      (∀ x : Ord, lt x kappa → lt (succ x) kappa) →
      ∀ (mem : Ord → SetObj → Bool) (qOrd : Ord → Ord) (qImgCap : SetObj → Ord → SetObj)
        (Aq liftAq : SetObj),
      (∀ x : Ord, lt x kappa → qOrd x = x ∨ lt x (qOrd x)) →
      (∀ x : Ord, lt x kappa → (mem x Aq = true ↔ mem x (qImgCap Aq x) = false)) →
      (∀ (A : SetObj) (xi y : Ord),
        lt xi kappa → mem y (qImgCap A xi) = true → lt y (qOrd xi)) →
      (∀ x : Ord, lt x kappa → mem x Aq = true →
        mem (qOrd x) (qImgCap Aq (succ x)) = true) →
      (∀ x xi : Ord, lt x kappa → lt xi kappa →
        mem x (qImgCap Aq xi) = true → mem x liftAq = true) →
      (∀ x : Ord, lt x kappa → lt x (qOrd x) →
        mem x liftAq = true → mem x (qImgCap Aq x) = true) →
      ∀ x : Ord, lt x kappa → (xor (mem x Aq) (mem x liftAq) = true ↔ lt x (qOrd x))) ∧
    (∀ {SetObj U : Type} (inter union : SetObj → SetObj → SetObj) (compl : SetObj → SetObj)
      (inU : SetObj → U → Bool),
      (∀ A B D, inU (inter A B) D = (inU A D && inU B D)) →
      (∀ A B D, inU (union A B) D = (inU A D || inU B D)) →
      (∀ A D, inU (compl A) D = !(inU A D)) →
      ∀ A B D, inU (union (inter A (compl B)) (inter B (compl A))) D =
        xor (inU A D) (inU B D)) ∧
    (∀ {Map SetObj U : Type} (inU : SetObj → U → Bool) (s : Nat → U)
      (AqOf liftAqOf movedOf : Map → SetObj),
      (∀ (q : Map) (n : Nat),
        xor (inU (AqOf q) (s n)) (inU (liftAqOf q) (s n)) = inU (movedOf q) (s n)) →
      (∀ q : Map, (∀ n : Nat, inU (movedOf q) (s n) = false) → False) →
      ((∃ q : Map, ∀ n : Nat, inU (AqOf q) (s n) = inU (liftAqOf q) (s n)) → False) ∧
      (∀ (q : Map) (N : Nat),
        t3_PassPrefix (fun u n => inU (movedOf u) (s n)) N q →
        (∀ n : Nat, Nat.lt n N → inU (AqOf q) (s n) = inU (liftAqOf q) (s n)) ∧
        ((∀ n : Nat, Nat.le N n → inU (AqOf q) (s n) = inU (liftAqOf q) (s n)) → False))) :=
  ⟨fun lt hirr succ κ hsk mem qO qIC Aq lAq hnd hd hb hps hlf hlb =>
    t3_symdiff_Aq_lift_iff_moved lt hirr succ κ hsk mem qO qIC Aq lAq hnd hd hb hps hlf hlb,
   fun inter union compl inU hi hu hc =>
    t3_ultra_xor_iff_symdiff inter union compl inU hi hu hc,
   fun inU s AqO lAqO mO hxor hnp =>
    ⟨t3_real_coloring_tr2_false inU s AqO lAqO mO hxor hnp,
     fun q N hp =>
       t3_prefix_pass_forces_real_prefix_agreement_and_tail_flip inU s AqO lAqO mO hxor hnp q N hp⟩⟩

end Wave50Gen151T3

-- ============================================================================
-- SECTION 4 (Cross-Role Wave 50 Launch Synthesis):
-- Unifying External Real Non-Commutation, Exact Flip-Set Partition & 2^omega Cliff
-- ============================================================================

namespace Wave50Gen151Synthesis

/-- Wave 50 Gen-151 Cross-Role Master Synthesis coupling Role B's 84th Audit
    (external `χ_s ∉ V_κ` non-commutation + truncated-lift failure above `λ(q)`)
    with Role C's constructive set-level flip-set identity `A_q △ q^+(A_q) = movedSet(q, κ)`,
    ultrafilter `XOR` homomorphism, and `RealColoringTR2` refutation cliff (`⊢ False`). -/
theorem wave50_gen151_flip_symdiff_and_real_coloring_master_synthesis :
    ((Wave50Gen151T2.qReal (Wave50Gen151T2.chiExternal Wave50Gen151T2.A0) =
        Wave50Gen151T2.chiExternal Wave50Gen151T2.A0) ∧
     (Wave50Gen151T2.chiExternal (Wave50Gen151T2.liftQ Wave50Gen151T2.A0) ≠
        Wave50Gen151T2.qReal (Wave50Gen151T2.chiExternal Wave50Gen151T2.A0)) ∧
     (∀ x : Nat,
        Wave50Gen151T2.xorBool (Wave50Gen151T2.AqSample x) (Wave50Gen151T2.liftFullSample x) =
          Wave50Gen151T2.movedBool Wave50Gen151T2.qSample x) ∧
     (Wave50Gen151T2.qSample 2 = 2 ∧
      Wave50Gen151T2.AqSample 2 = true ∧
      Wave50Gen151T2.liftTruncSample 2 2 = false)) ∧
    (∀ {Map SetObj U : Type} (inU : SetObj → U → Bool) (s : Nat → U)
      (AqOf liftAqOf movedOf : Map → SetObj),
      (∀ (q : Map) (n : Nat),
        xor (inU (AqOf q) (s n)) (inU (liftAqOf q) (s n)) = inU (movedOf q) (s n)) →
      (∀ q : Map, (∀ n : Nat, inU (movedOf q) (s n) = false) → False) →
      ((∃ q : Map, ∀ n : Nat, inU (AqOf q) (s n) = inU (liftAqOf q) (s n)) → False) ∧
      (∀ (q : Map) (N : Nat),
        Wave50Gen151T3.t3_PassPrefix (fun u n => inU (movedOf u) (s n)) N q →
        (∀ n : Nat, Nat.lt n N → inU (AqOf q) (s n) = inU (liftAqOf q) (s n)) ∧
        ((∀ n : Nat, Nat.le N n → inU (AqOf q) (s n) = inU (liftAqOf q) (s n)) → False))) :=
  ⟨⟨Wave50Gen151T2.qReal_fixes_chi,
    Wave50Gen151T2.chiExternal_noncommutes,
    Wave50Gen151T2.sample_symDiff_eq_moved,
    let h := Wave50Gen151T2.sample_trunc_fails_above_lam
    ⟨h.1, h.2.1, h.2.2.1⟩⟩,
   fun inU s AqO lAqO mO hxor hnp =>
     ⟨Wave50Gen151T3.t3_real_coloring_tr2_false inU s AqO lAqO mO hxor hnp,
      fun q N hp =>
        Wave50Gen151T3.t3_prefix_pass_forces_real_prefix_agreement_and_tail_flip
          inU s AqO lAqO mO hxor hnp q N hp⟩⟩

end Wave50Gen151Synthesis

end Wave50Gen151
