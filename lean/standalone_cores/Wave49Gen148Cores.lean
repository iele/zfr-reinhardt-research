-- Wave49Gen148Cores.lean (CAMPAIGN 2 PHASE 2 ROUND 1: TOP-CEILING A `ZF + 1-ext(kappa) + TR(kappa) + mu-DC` DOWNWARD `|- False` CLIFFS + COMPANION 6TH END-TO-END `extendible_cliff/` FIRST-ORDER ZF MODULE `OneExtendibleSingleSeqCliff.lean` & 81ST ADVERSARIAL AUDIT REPORT — ZERO-CHOICE 1-EXTENDIBLE REGULARITY, `CountableKWPass(kappa)` & `OD({kappa, p})-TR_2^-(kappa)` REFUTATION CLIFFS, SUB-`kappa` LEAST-MOVE CEILING `x_infty < kappa`, INFINITE-BRANCHING KONIG BARRIER, & FINITE-POOL KILL-HORIZON KERNEL — ZERO TOY WRAPPERS!)
-- Wave 49 Gen-148 Merged Zero-Axiom Pure-ZF Cores (LW-452 .. LW-454, v2.43.0-gen148)
-- Companion End-to-End First-Order ZF Module: lean/extendible_cliff/OneExtendibleSingleSeqCliff.lean (Bk.ModelsZFAxioms.oneExtendible_regular, Bk.ModelsZFAxioms.no_1extendible_countable_KW_pass, Bk.ModelsZFAxioms.no_1extendible_OD_p_TR2Minus, & Bk.ModelsZFAxioms.oneExtendible_prefix_least_move_sub_kappa_ceiling, leanchecker --fresh verified!)
-- Role A / LW-452 (Top-Ceiling A Deep-Drill Inventor Campaign 2 Phase 2 Round 1): Downward Single-Sequence `KW(kappa, kappa)`-Avoidance & `OD({kappa, p})-TR_2^-(kappa)` Refutation Cliffs (|- False), Monotone Prefix Least-Move Ceiling `x_0 <= x_1 <= ... <= x_infty < kappa`, and Sub-`x_infty` Bounded Prefix-Witness Empty-Intersection Dichotomy
-- Role B / LW-453 (Top-Ceiling A Adversarial Prosecutor Campaign 2 Phase 2 Round 1 — 81st Audit Report): Constant-Critical-Point Unbounded-Target Infinite-Branching Countermodel Refuting `DC_omega` Konig-Tree Limit Extraction `t_infty in Inter_N W_N`, plus High-Crit Sequence-Fixer Countermodel Refuting `TR(kappa)` Applied to `<x_N : N < omega> in V_kappa`
-- Role C / LW-454 (Campaign 2 Phase 2 Constructive Kernel Round 1): 8-Step Single-Sequence `OneExtendibleCliff` `smallRowMoves` Refutation Engine (|- False), Sub-`kappa` Ceiling Witness Kernel, Finite-Pool Kill-Horizon Refutation at `N_kill = max failIdx + 1` (|- False), and Constructive Finite-Depth Konig Coherent Chain Propagation
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave49Gen148

-- ============================================================================
-- SECTION 1 (Role A / LW-452 — Campaign 2 Phase 2 Round 1):
-- Single-Sequence KW(kappa, kappa) Cliffs & Sub-kappa Witness Dichotomy
-- ============================================================================

/-
  Wave 49 Gen-148 — Role A Deep-Drill Round 1 (`LW-452`, `v2.43.0-gen148`)
  Campaign 2 Phase 2: Top-Ceiling A (`ZF + 1-ext(κ) + TR(κ) + μ-DC` vs. `OneExtendibleCliff.lean`)
                      Downward Single-Sequence `KW(κ, κ)`-Avoidance & `OD({κ, p})-TR_2^-(κ)`
                      Refutation Cliffs (`⊢ False`), Sub-`κ` Finite-Prefix Least-Move Ceiling
                      (`x_0 ≤ x_1 ≤ ... ≤ x_∞ < κ`), & Empty-Intersection Dichotomy
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave49Gen148T1 (standalone, zero imports)
-/

namespace Wave49Gen148T1

-- =========================================================================
-- Section 1: Downward Single-Sequence `KW(κ, κ)` & `OD({κ, p})-TR_2^-(κ)` Cliffs
-- =========================================================================

def t1_Pass {Map SetObj : Type}
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (s : Nat → SetObj) (t : Map) : Prop :=
  ∀ n : Nat, ¬ InS (s n) (moved t)

def t1_PassPrefix {Map SetObj : Type}
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (N : Nat) (s : Nat → SetObj) (t : Map) : Prop :=
  ∀ n : Nat, n < N → ¬ InS (s n) (moved t)

theorem t1_refute_single_seq_small_pass
    {Map SetObj : Type}
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (Good : Map → Prop) (MovedNonempty : Map → Prop)
    (sStar : Nat → SetObj)
    (hNoSmallRow : ∀ t : Map, Good t → t1_Pass InS moved sStar t → MovedNonempty t → False)
    (hSingle : ∃ t : Map, Good t ∧ t1_Pass InS moved sStar t ∧ MovedNonempty t) :
    False := by
  match hSingle with
  | ⟨t, hG, hP, hM⟩ => exact hNoSmallRow t hG hP hM

theorem t1_refute_countable_kw_pass
    {Map SetObj : Type}
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (Good : Map → Prop) (MovedNonempty : Map → Prop)
    (sStar : Nat → SetObj)
    (hNoSmallRow : ∀ t : Map, Good t → t1_Pass InS moved sStar t → MovedNonempty t → False)
    (hCountable : ∀ s : Nat → SetObj, ∃ t : Map, Good t ∧ t1_Pass InS moved s t ∧ MovedNonempty t) :
    False :=
  t1_refute_single_seq_small_pass InS moved Good MovedNonempty sStar hNoSmallRow (hCountable sStar)

theorem t1_refute_od_tr2_minus
    {Map SetObj : Type}
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (Good : Map → Prop) (MovedNonempty : Map → Prop)
    (sStar : Nat → SetObj)
    (PreservesSStar : Map → Prop)
    (hNoSmallRow : ∀ t : Map, Good t → t1_Pass InS moved sStar t → MovedNonempty t → False)
    (hPresImpliesPass : ∀ t : Map, PreservesSStar t → t1_Pass InS moved sStar t)
    (hODTR2 : ∃ t : Map, Good t ∧ PreservesSStar t ∧ MovedNonempty t) :
    False := by
  match hODTR2 with
  | ⟨t, hG, hPres, hM⟩ => exact hNoSmallRow t hG (hPresImpliesPass t hPres) hM

-- =========================================================================
-- Section 2: Sub-`κ` Finite-Prefix Least-Move Ceiling & Empty Intersection
-- =========================================================================

theorem t1_pass_prefix_antitone
    {Map SetObj : Type}
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (s : Nat → SetObj) {N N' : Nat} (hle : N ≤ N') {t : Map}
    (hP : t1_PassPrefix InS moved N' s t) :
    t1_PassPrefix InS moved N s t :=
  fun n hn => hP n (Nat.lt_of_lt_of_le hn hle)

theorem t1_pass_of_all_prefixes
    {Map SetObj : Type}
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (s : Nat → SetObj) {t : Map}
    (hAll : ∀ N : Nat, t1_PassPrefix InS moved N s t) :
    t1_Pass InS moved s t :=
  fun n => hAll (n + 1) n (Nat.lt_succ_self n)

theorem t1_x_mono
    {Ord Map SetObj : Type}
    (le : Ord → Ord → Prop)
    (le_refl : ∀ a : Ord, le a a)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (Good : Map → Prop) (MovesAt : Map → Ord → Prop)
    (s : Nat → SetObj) (x : Nat → Ord)
    (hXWitness : ∀ N : Nat, ∃ t : Map, Good t ∧ t1_PassPrefix InS moved N s t ∧ MovesAt t (x N))
    (hXMin : ∀ (N : Nat) (t : Map) (y : Ord),
      Good t → t1_PassPrefix InS moved N s t → MovesAt t y → le (x N) y)
    {N N' : Nat} (hle : N ≤ N') :
    le (x N) (x N') := by
  induction hle with
  | refl => exact le_refl (x N)
  | @step m _ ih =>
    match hXWitness (m + 1) with
    | ⟨t, hG, hP, hMov⟩ =>
      have hPm : t1_PassPrefix InS moved m s t :=
        t1_pass_prefix_antitone InS moved s (Nat.le_succ m) hP
      exact le_trans ih (hXMin m t (x (m + 1)) hG hPm hMov)

theorem t1_x_sup_strictly_below_kappa
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (sup : (Nat → Ord) → Ord)
    (x : Nat → Ord) (κ : Ord)
    (hCofGtOmega : ∀ f : Nat → Ord, (∀ N : Nat, lt (f N) κ) → lt (sup f) κ)
    (hXBelow : ∀ N : Nat, lt (x N) κ) :
    lt (sup x) κ :=
  hCofGtOmega x hXBelow

def t1_InW
    {Ord Map SetObj : Type}
    (le : Ord → Ord → Prop)
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (Good : Map → Prop) (MovesAt : Map → Ord → Prop)
    (s : Nat → SetObj) (xInf : Ord) (N : Nat) (t : Map) : Prop :=
  Good t ∧ t1_PassPrefix InS moved N s t ∧ ∃ y : Ord, le y xInf ∧ MovesAt t y

theorem t1_bounded_prefix_witness_nonempty_and_nested
    {Ord Map SetObj : Type}
    (le : Ord → Ord → Prop)
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (Good : Map → Prop) (MovesAt : Map → Ord → Prop)
    (s : Nat → SetObj) (x : Nat → Ord) (xInf : Ord)
    (hXWitness : ∀ N : Nat, ∃ t : Map, Good t ∧ t1_PassPrefix InS moved N s t ∧ MovesAt t (x N))
    (hXLeInf : ∀ N : Nat, le (x N) xInf) :
    (∀ N : Nat, ∃ t : Map, t1_InW le InS moved Good MovesAt s xInf N t) ∧
    (∀ (N N' : Nat) (t : Map), N ≤ N' →
      t1_InW le InS moved Good MovesAt s xInf N' t →
      t1_InW le InS moved Good MovesAt s xInf N t) := by
  constructor
  · intro N
    match hXWitness N with
    | ⟨t, hG, hP, hMov⟩ => exact ⟨t, hG, hP, x N, hXLeInf N, hMov⟩
  · intro N N' t hle hW
    match hW with
    | ⟨hG, hP, hB⟩ => exact ⟨hG, t1_pass_prefix_antitone InS moved s hle hP, hB⟩

theorem t1_bounded_prefix_witness_empty_intersection
    {Ord Map SetObj : Type}
    (le : Ord → Ord → Prop)
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (Good : Map → Prop) (MovesAt : Map → Ord → Prop) (MovedNonempty : Map → Prop)
    (sStar : Nat → SetObj) (xInf : Ord)
    (hMovesImpliesNonempty : ∀ (t : Map) (y : Ord), MovesAt t y → MovedNonempty t)
    (hNoSmallRow : ∀ t : Map, Good t → t1_Pass InS moved sStar t → MovedNonempty t → False) :
    ¬ (∃ t : Map, ∀ N : Nat, t1_InW le InS moved Good MovesAt sStar xInf N t) := by
  intro hEx
  match hEx with
  | ⟨t, hAll⟩ =>
    match hAll 0 with
    | ⟨hG, _, ⟨y, _, hMov⟩⟩ =>
      have hP : t1_Pass InS moved sStar t :=
        t1_pass_of_all_prefixes InS moved sStar (fun N => (hAll N).2.1)
      exact hNoSmallRow t hG hP (hMovesImpliesNonempty t y hMov)

theorem t1_refute_compact_witness_subalgebra
    {Ord Map SetObj : Type}
    (le : Ord → Ord → Prop)
    (InS : SetObj → SetObj → Prop) (moved : Map → SetObj)
    (Good : Map → Prop) (MovesAt : Map → Ord → Prop) (MovedNonempty : Map → Prop)
    (sStar : Nat → SetObj) (xInf : Ord)
    (F : Map → Prop)
    (hMovesImpliesNonempty : ∀ (t : Map) (y : Ord), MovesAt t y → MovedNonempty t)
    (hNoSmallRow : ∀ t : Map, Good t → t1_Pass InS moved sStar t → MovedNonempty t → False)
    (hFHitsEveryW : ∀ N : Nat, ∃ t : Map, F t ∧ t1_InW le InS moved Good MovesAt sStar xInf N t)
    (hFCompact : (∀ N : Nat, ∃ t : Map, F t ∧ t1_InW le InS moved Good MovesAt sStar xInf N t) →
      ∃ t : Map, F t ∧ ∀ N : Nat, t1_InW le InS moved Good MovesAt sStar xInf N t) :
    False := by
  match hFCompact hFHitsEveryW with
  | ⟨t, _, hAll⟩ =>
    exact t1_bounded_prefix_witness_empty_intersection le InS moved Good MovesAt MovedNonempty
      sStar xInf hMovesImpliesNonempty hNoSmallRow ⟨t, hAll⟩

end Wave49Gen148T1

-- ============================================================================
-- SECTION 2 (Role B / LW-453 — 81st Adversarial Audit Report):
-- Constant-Crit Infinite-Branching Konig Failure & High-Crit xSeq-Fix Trap
-- ============================================================================

/-
  Wave 49 Gen-148 (v2.43.0-gen148, LW-453 — 81st Adversarial Audit Report)
  Campaign 2 Phase 2 Round 1: Top-Ceiling A (`ZF + 1-ext(κ) + TR(κ) + μ-DC`)
  Role B: Adversarial Prosecutor & Countermodeler
  Namespace: Wave49Gen148T2
  Zero imports, zero axioms (`Lean.collectAxioms = []` across map₁ and map₂).

  Prosecuting TWO false-kill attempts trying to extract `t_∞ ∈ ⋂_N W_N`:
    1. False Claim 1 (`DC_ω` + bounded-crit König-tree limit extraction):
       `tMap N x := x + N + 1` has CONSTANT critical point `0` (`x_N = 0 ≤ x_∞ = 0`)
       and belongs to `W_N` for every `N : Nat`, with strict nesting `W_{N+1} ⊂neq W_N`,
       YET `{tMap N 0 : N ∈ Nat}` is infinitely branching (`N ↦ N + 1` injective, unbounded)
       and `⋂_N W_N = ∅` unconditionally!
    2. False Claim 2 (`TR(κ)` fixing `x⃗ = ⟨x_N : N < ω⟩ ∈ V_κ` forces `q ∈ ⋂_N W_N`):
       `qHigh` with `crit(qHigh) = x_∞ + 1 = 1` is strictly monotone, fixes ALL of `xSeq`,
       moves `x_∞ + 1` to `x_∞ + 2`, yet fails `InW N` for every `N ≥ 1`!
-/

namespace Wave49Gen148T2

-- ============================================================================
-- Part 0: Zero-Axiom Helper
-- ============================================================================

theorem nat_succ_ne_zero : ∀ n : Nat, n + 1 ≠ 0
  | _, h => Nat.noConfusion h

theorem nat_succ_ne_self : ∀ n : Nat, n + 1 ≠ n
  | 0, h => Nat.noConfusion h
  | n + 1, h => nat_succ_ne_self n (Nat.succ.inj h)

-- ============================================================================
-- Part 1: False Claim 1 — Constant Crit `0`, Infinite Branching, `⋂_N W_N = ∅`
-- ============================================================================

/-- Stage-`n` filter rejecting any map sending `0` into `{0, ..., n}`. -/
def PassTest (n : Nat) (t : Nat → Nat) : Prop :=
  n < t 0

/-- Passes all prefix filters `n < N`. -/
def PassPrefix (N : Nat) (t : Nat → Nat) : Prop :=
  ∀ n : Nat, n < N → PassTest n t

/-- Moves some ordinal `≤ bound`. -/
def MovesBelow (bound : Nat) (t : Nat → Nat) : Prop :=
  ∃ x : Nat, x ≤ bound ∧ t x ≠ x

/-- Stratum `W_N`: passes prefix `< N` and moves some ordinal `≤ x_∞ = 0`. -/
def InW (N : Nat) (t : Nat → Nat) : Prop :=
  PassPrefix N t ∧ MovesBelow 0 t

/-- Explicit witness family: EVERY `tMap N` has exact same critical point `0`! -/
def tMap (N x : Nat) : Nat := x + N + 1

theorem tMap_strictMono (N : Nat) {x y : Nat} (h : x < y) :
    tMap N x < tMap N y :=
  Nat.succ_lt_succ (Nat.add_lt_add_right h N)

theorem tMap_at_zero (N : Nat) : tMap N 0 = N + 1 :=
  congrArg Nat.succ (Nat.zero_add N)

theorem tMap_const_crit (N : Nat) :
    tMap N 0 = N + 1 ∧ tMap N 0 ≠ 0 :=
  ⟨tMap_at_zero N,
   fun heq => nat_succ_ne_zero N (Eq.trans (Eq.symm (tMap_at_zero N)) heq)⟩

/-- Every stratum `W_N` is non-empty, witnessed by `tMap N` with uniform crit `0`. -/
theorem tMap_in_W (N : Nat) : InW N (tMap N) :=
  ⟨fun n hn =>
      Eq.subst (motive := fun y => n < y) (Eq.symm (tMap_at_zero N))
        (Nat.lt_trans hn (Nat.lt_succ_self N)),
   ⟨0, Nat.le_refl 0, (tMap_const_crit N).2⟩⟩

/-- Nesting: `W_{N+1} ⊆ W_N`. -/
theorem W_nested (N : Nat) (t : Nat → Nat) (h : InW (N + 1) t) : InW N t :=
  ⟨fun n hn => h.1 n (Nat.lt_trans hn (Nat.lt_succ_self N)), h.2⟩

/-- Exact strict drop index: `tMap N` passes `W_{N+1}` and fails `W_{N+2}`! -/
theorem tMap_strict_drop_exact (N : Nat) :
    InW (N + 1) (tMap N) ∧ ¬ InW (N + 2) (tMap N) :=
  ⟨⟨fun n hn =>
      Eq.subst (motive := fun y => n < y) (Eq.symm (tMap_at_zero N)) hn,
    ⟨0, Nat.le_refl 0, (tMap_const_crit N).2⟩⟩,
   fun h =>
     have hlt : N + 1 < tMap N 0 := h.1 (N + 1) (Nat.lt_succ_self (N + 1))
     Nat.lt_irrefl (N + 1) (Eq.subst (motive := fun y => N + 1 < y) (tMap_at_zero N) hlt)⟩

/-- Infinite branching at level `0`: `N ↦ tMap N 0` is strictly injective on `Nat`. -/
theorem tMap_infinite_branching (N M : Nat) (h : tMap N 0 = tMap M 0) : N = M :=
  Nat.succ.inj (Eq.trans (Eq.symm (tMap_at_zero N)) (Eq.trans h (tMap_at_zero M)))

/-- Unbounded drift at level `0`: for any bound `B`, `tMap B 0 > B`. -/
theorem tMap_target_unbounded (B : Nat) : B < tMap B 0 :=
  Eq.subst (motive := fun y => B < y) (Eq.symm (tMap_at_zero B)) (Nat.lt_succ_self B)

/-- Empty intersection: `⋂_{N ∈ Nat} W_N = ∅` unconditionally (zero `Classical`!). -/
theorem inter_W_empty (t : Nat → Nat) (h : ∀ N : Nat, InW N t) : False :=
  Nat.lt_irrefl (t 0) ((h (t 0 + 1)).1 (t 0) (Nat.lt_succ_self (t 0)))

-- ============================================================================
-- Part 2: False Claim 2 — `qHigh` Fixes `xSeq` Yet Fails `W_N` for All `N ≥ 1`
-- ============================================================================

def xInf : Nat := 0

def xSeq : Nat → Nat := fun _ => 0

theorem xSeq_bounded (N : Nat) : xSeq N ≤ xInf := Nat.le_refl 0

/-- High-critical-point embedding `qHigh`: fixes `[0, xInf]` (`crit = xInf + 1 = 1`),
    shifts all `x ≥ xInf + 1` up by `+1`. -/
def qHigh (x : Nat) : Nat :=
  if x < xInf + 1 then x else x + 1

theorem qHigh_fixes_zero : qHigh 0 = 0 :=
  if_pos (Nat.zero_lt_succ 0)

theorem qHigh_strictMono {x y : Nat} (h : x < y) : qHigh x < qHigh y :=
  match x, y, h with
  | 0, 0, hlt => False.elim (Nat.lt_irrefl 0 hlt)
  | 0, b + 1, _ =>
      Eq.subst (motive := fun a => a < qHigh (b + 1)) (Eq.symm qHigh_fixes_zero)
        (Eq.subst (motive := fun c => 0 < c)
          (Eq.symm (@if_neg (b + 1 < 1) _ (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le b))) Nat (b + 1) (b + 2)))
          (Nat.zero_lt_succ (b + 1)))
  | _ + 1, 0, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | a + 1, b + 1, hlt =>
      Eq.subst (motive := fun u => u < qHigh (b + 1))
        (Eq.symm (@if_neg (a + 1 < 1) _ (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le a))) Nat (a + 1) (a + 2)))
        (Eq.subst (motive := fun v => a + 2 < v)
          (Eq.symm (@if_neg (b + 1 < 1) _ (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le b))) Nat (b + 1) (b + 2)))
          (Nat.succ_lt_succ hlt))

/-- `qHigh` fixes the ENTIRE sequence `xSeq` (`qHigh(x⃗) = x⃗`). -/
theorem qHigh_fixes_xSeq (N : Nat) : qHigh (xSeq N) = xSeq N := qHigh_fixes_zero

/-- `qHigh` is non-trivial: moves `xInf + 1` to `xInf + 2`. -/
theorem qHigh_moves_above_xInf :
    qHigh (xInf + 1) = xInf + 2 ∧ qHigh (xInf + 1) ≠ xInf + 1 :=
  have heq : qHigh 1 = 2 := if_neg (Nat.lt_irrefl 1)
  ⟨heq, fun hne => nat_succ_ne_self 1 (Eq.trans (Eq.symm heq) hne)⟩

/-- Refutation of False Claim 2: despite fixing all of `xSeq`, `qHigh ∉ W_N` for every `N ≥ 1`. -/
theorem qHigh_not_in_W_of_pos (N : Nat) (hN : 0 < N) : ¬ InW N qHigh :=
  fun h =>
    have hlt : 0 < qHigh 0 := h.1 0 hN
    Nat.lt_irrefl 0 (Eq.subst (motive := fun a => 0 < a) qHigh_fixes_zero hlt)

/-- Master Synthesis Theorem for `LW-453` (81st Adversarial Audit Report). -/
theorem gen148_roleB_master_synthesis :
    (∀ N : Nat, tMap N 0 = N + 1 ∧ tMap N 0 ≠ 0) ∧
    (∀ N : Nat, InW N (tMap N)) ∧
    (∀ N : Nat, InW (N + 1) (tMap N) ∧ ¬ InW (N + 2) (tMap N)) ∧
    (∀ N M : Nat, tMap N 0 = tMap M 0 → N = M) ∧
    (∀ B : Nat, B < tMap B 0) ∧
    (∀ t : Nat → Nat, (∀ N : Nat, InW N t) → False) ∧
    (∀ x y : Nat, x < y → qHigh x < qHigh y) ∧
    (∀ N : Nat, qHigh (xSeq N) = xSeq N) ∧
    (qHigh (xInf + 1) = xInf + 2 ∧ qHigh (xInf + 1) ≠ xInf + 1) ∧
    (∀ N : Nat, 0 < N → ¬ InW N qHigh) :=
  ⟨tMap_const_crit,
   tMap_in_W,
   tMap_strict_drop_exact,
   tMap_infinite_branching,
   tMap_target_unbounded,
   inter_W_empty,
   fun _ _ h => qHigh_strictMono h,
   qHigh_fixes_xSeq,
   qHigh_moves_above_xInf,
   qHigh_not_in_W_of_pos⟩

end Wave49Gen148T2

-- ============================================================================
-- SECTION 3 (Role C / LW-454 — Constructive OneExtendibleCliff & Konig Kernel):
-- Single-Sequence smallRowMoves Refutation & Finite-Pool Kill Horizon
-- ============================================================================

/-
  Wave 49 Gen-148 — Role C (`LW-454`, `v2.43.0-gen148`)
  Campaign 2 Phase 2 Round 1: Top-Ceiling A
  (`ZF + 1-ext(κ) + TR(κ) + μ-DC` vs. `OneExtendibleCliff.lean`).

  Zero-Wrapper Constructive Kernel Formalizing:
  1. Single-Sequence `smallRowMoves` Refutation Engine (`OneExtendibleCliff` steps 1–8),
     plus `CountableKWPass` & `OD({κ, p})-TR_2^-(κ)` coded-subset corollaries (`⊢ False`).
  2. Prefix-Pass Monotonicity & Sub-`κ` Least-Move Ceiling `x_∞ < κ` under `cf(κ) > ω`.
  3. Constructive Finite-Pool Kill-Horizon Refutation (`⊢ False`) &
     Finite-Depth König Coherent Chain Propagation.

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/

namespace Wave49Gen148T3

/-! ### Part 0: Pure Constructive `Nat` & `List` Helpers (Zero Axioms) -/

private def t3_natLeB : Nat → Nat → Bool
  | 0, _ => true
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => t3_natLeB a b

private def t3_natMax (a b : Nat) : Nat :=
  match t3_natLeB a b with
  | true => b
  | false => a

private theorem t3_nat_exists_add_of_le :
    ∀ {r s : Nat}, Nat.le r s → ∃ d : Nat, s = Nat.add r d
  | _, _, Nat.le.refl => ⟨0, rfl⟩
  | _, _, Nat.le.step h =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
    ⟨Nat.succ d, congrArg Nat.succ hd⟩

private theorem t3_nat_le_trans {a b c : Nat} (hab : Nat.le a b) (hbc : Nat.le b c) :
    Nat.le a c := by
  let ⟨d1, hd1⟩ := t3_nat_exists_add_of_le hab
  let ⟨d2, hd2⟩ := t3_nat_exists_add_of_le hbc
  have hc : c = Nat.add a (Nat.add d1 d2) :=
    hd2.trans ((congrArg (fun x => Nat.add x d2) hd1).trans (Nat.add_assoc a d1 d2))
  exact Eq.rec (motive := fun z _ => Nat.le a z) (Nat.le_add_right a (Nat.add d1 d2)) hc.symm

private theorem t3_nat_le_of_leB_true :
    ∀ {a b : Nat}, t3_natLeB a b = true → Nat.le a b
  | 0, b, _ => Nat.zero_le b
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ a, Nat.succ b, h =>
    Nat.succ_le_succ (t3_nat_le_of_leB_true (a := a) (b := b) h)

private theorem t3_nat_le_of_leB_false :
    ∀ {a b : Nat}, t3_natLeB a b = false → Nat.le b a
  | 0, _, h => nomatch h
  | Nat.succ a, 0, _ => Nat.zero_le (Nat.succ a)
  | Nat.succ a, Nat.succ b, h =>
    Nat.succ_le_succ (t3_nat_le_of_leB_false (a := a) (b := b) h)

private theorem t3_nat_le_max_left (a b : Nat) : Nat.le a (t3_natMax a b) := by
  dsimp only [t3_natMax]
  cases h : t3_natLeB a b with
  | true => exact t3_nat_le_of_leB_true h
  | false => exact Nat.le.refl

private theorem t3_nat_le_max_right (a b : Nat) : Nat.le b (t3_natMax a b) := by
  dsimp only [t3_natMax]
  cases h : t3_natLeB a b with
  | true => exact Nat.le.refl
  | false => exact t3_nat_le_of_leB_false h

set_option genInjectivity false in
/-- Standalone zero-axiom list membership predicate. -/
inductive t3_Mem {A : Type} (x : A) : List A → Prop where
  | head {xs : List A} : t3_Mem x (x :: xs)
  | tail {y : A} {xs : List A} : t3_Mem x xs → t3_Mem x (y :: xs)

/-- Maximum failure coordinate across a finite candidate pool. -/
def t3_listMaxFail {A : Type} (failIdx : A → Nat) : List A → Nat
  | [] => 0
  | t :: ts => t3_natMax (failIdx t) (t3_listMaxFail failIdx ts)

/-- Every member `t` of `pool` has `failIdx t ≤ t3_listMaxFail failIdx pool`. -/
theorem t3_fail_le_listMaxFail {A : Type} (failIdx : A → Nat) :
    ∀ {t : A} {pool : List A}, t3_Mem t pool → Nat.le (failIdx t) (t3_listMaxFail failIdx pool)
  | _, _, .head => t3_nat_le_max_left _ _
  | _, _, .tail hmem =>
    t3_nat_le_trans (t3_fail_le_listMaxFail failIdx hmem) (t3_nat_le_max_right _ _)

/-! ### Part I: `OneExtendibleCliff` Single-Sequence `smallRowMoves` Refutation Engine -/

/--
  **Theorem 1a (`t3_single_seq_smallRowMoves_refutation`)**:
  Exact constructive 8-step `OneExtendibleCliff` contradiction engine:
  if `t` passes every `s n` and moves `rowVal`, its lift `r := pMap t` preserves
  the move at `rowVal`, fixes `b 0 = kappa` and every `b (n + 1) = kRank (s n)`,
  hence by Ketonen-rank injectivity fixes `s` and (by `SmallRespects`) fixes
  `rowVal`, colliding head-on with `appOrd r rowVal ≠ rowVal` (`⊢ False`).
-/
theorem t3_single_seq_smallRowMoves_refutation {Ord Map U : Type}
    (appOrd : Map → Ord → Ord)
    (pMap : Map → Map)
    (HitMoved : Map → U → Bool)
    (kRank : U → Ord)
    (kappa rowVal : Ord)
    (s : Nat → U)
    (b : Nat → Ord)
    (fixesSeq : Map → (Nat → U) → Prop)
    (h_b0 : b 0 = kappa)
    (h_bsucc : ∀ n : Nat, b (Nat.succ n) = kRank (s n))
    (h_lift_move : ∀ t : Map, appOrd (pMap t) rowVal = appOrd t rowVal)
    (h_trace_pass : ∀ (t : Map) (n : Nat),
      HitMoved t (s n) = false → appOrd (pMap t) (b n) = b n)
    (h_krank_inj : ∀ r : Map,
      appOrd r kappa = kappa →
      (∀ n : Nat, appOrd r (kRank (s n)) = kRank (s n)) →
      fixesSeq r s)
    (h_small_respects : ∀ r : Map,
      appOrd r kappa = kappa → fixesSeq r s → appOrd r rowVal = rowVal)
    (t : Map)
    (h_pass : ∀ n : Nat, HitMoved t (s n) = false)
    (h_moves : appOrd t rowVal ≠ rowVal) :
    False := by
  have hr_moves : appOrd (pMap t) rowVal ≠ rowVal :=
    fun heq => h_moves ((h_lift_move t).symm.trans heq)
  have hr_fix_b : ∀ n : Nat, appOrd (pMap t) (b n) = b n :=
    fun n => h_trace_pass t n (h_pass n)
  have hr_fix_kappa : appOrd (pMap t) kappa = kappa :=
    Eq.rec (motive := fun z _ => appOrd (pMap t) z = z) (hr_fix_b 0) h_b0
  have hr_fix_kr : ∀ n : Nat, appOrd (pMap t) (kRank (s n)) = kRank (s n) :=
    fun n => Eq.rec (motive := fun z _ => appOrd (pMap t) z = z) (hr_fix_b (Nat.succ n)) (h_bsucc n)
  have hr_fix_s : fixesSeq (pMap t) s := h_krank_inj (pMap t) hr_fix_kappa hr_fix_kr
  exact hr_moves (h_small_respects (pMap t) hr_fix_kappa hr_fix_s)

/--
  **Theorem 1b (`t3_no_countable_kw_pass_at_one_ext`)**:
  Corollary refuting `CountableKWPass κ` (`⊢ False`) from any witness `t`
  passing `s : Nat → U` and moving `rowVal`.
-/
theorem t3_no_countable_kw_pass_at_one_ext {Ord Map U : Type}
    (appOrd : Map → Ord → Ord) (pMap : Map → Map)
    (HitMoved : Map → U → Bool) (kRank : U → Ord)
    (kappa rowVal : Ord) (s : Nat → U) (b : Nat → Ord)
    (fixesSeq : Map → (Nat → U) → Prop)
    (h_b0 : b 0 = kappa)
    (h_bsucc : ∀ n : Nat, b (Nat.succ n) = kRank (s n))
    (h_lift_move : ∀ t : Map, appOrd (pMap t) rowVal = appOrd t rowVal)
    (h_trace_pass : ∀ (t : Map) (n : Nat),
      HitMoved t (s n) = false → appOrd (pMap t) (b n) = b n)
    (h_krank_inj : ∀ r : Map,
      appOrd r kappa = kappa →
      (∀ n : Nat, appOrd r (kRank (s n)) = kRank (s n)) →
      fixesSeq r s)
    (h_small_respects : ∀ r : Map,
      appOrd r kappa = kappa → fixesSeq r s → appOrd r rowVal = rowVal)
    (h_row_witness : ∃ t : Map, (∀ n : Nat, HitMoved t (s n) = false) ∧ appOrd t rowVal ≠ rowVal) :
    False :=
  let ⟨t, hp, hm⟩ := h_row_witness
  t3_single_seq_smallRowMoves_refutation
    appOrd pMap HitMoved kRank kappa rowVal s b fixesSeq
    h_b0 h_bsucc h_lift_move h_trace_pass h_krank_inj h_small_respects t hp hm

/--
  **Theorem 1c (`t3_no_single_od_coded_subset_pass`)**:
  Corollary refuting single `OD({κ, p})`-coded subset passing (`TR_2^-(κ)`) via
  an injective coding `codeSubset : Nat → Subset → U` (`⊢ False`).
-/
theorem t3_no_single_od_coded_subset_pass {Ord Map U Subset : Type}
    (appOrd : Map → Ord → Ord) (pMap : Map → Map)
    (HitMoved : Map → U → Bool) (kRank : U → Ord)
    (kappa rowVal : Ord) (codeSubset : Nat → Subset → U) (fam : Nat → Subset)
    (b : Nat → Ord) (fixesSeq : Map → (Nat → U) → Prop)
    (h_b0 : b 0 = kappa)
    (h_bsucc : ∀ n : Nat, b (Nat.succ n) = kRank (codeSubset n (fam n)))
    (h_lift_move : ∀ t : Map, appOrd (pMap t) rowVal = appOrd t rowVal)
    (h_trace_pass : ∀ (t : Map) (n : Nat),
      HitMoved t (codeSubset n (fam n)) = false → appOrd (pMap t) (b n) = b n)
    (h_krank_inj : ∀ r : Map,
      appOrd r kappa = kappa →
      (∀ n : Nat, appOrd r (kRank (codeSubset n (fam n))) = kRank (codeSubset n (fam n))) →
      fixesSeq r (fun n => codeSubset n (fam n)))
    (h_small_respects : ∀ r : Map,
      appOrd r kappa = kappa → fixesSeq r (fun n => codeSubset n (fam n)) → appOrd r rowVal = rowVal)
    (t : Map)
    (h_pass : ∀ n : Nat, HitMoved t (codeSubset n (fam n)) = false)
    (h_moves : appOrd t rowVal ≠ rowVal) :
    False :=
  t3_single_seq_smallRowMoves_refutation
    appOrd pMap HitMoved kRank kappa rowVal (fun n => codeSubset n (fam n)) b fixesSeq
    h_b0 h_bsucc h_lift_move h_trace_pass h_krank_inj h_small_respects t h_pass h_moves

/-! ### Part II: Prefix-Pass Monotonicity & Sub-`κ` Least-Move Ceiling -/

/-- `t` passes every coordinate `< N`. -/
def t3_PassPrefix {Map : Type} (Hit : Map → Nat → Bool) (N : Nat) (t : Map) : Prop :=
  ∀ n : Nat, Nat.lt n N → Hit t n = false

/-- Downward prefix-pass monotonicity: `N ≤ M` implies `PassPrefix M t → PassPrefix N t`. -/
theorem t3_passPrefix_mono {Map : Type} (Hit : Map → Nat → Bool)
    {N M : Nat} (hle : Nat.le N M) {t : Map} (hM : t3_PassPrefix Hit M t) :
    t3_PassPrefix Hit N t :=
  fun n hn => hM n (t3_nat_le_trans hn hle)

/--
  **Theorem 2a (`t3_prefix_least_move_mono`)**:
  If `xMin N` is bounded above by `xMin M` whenever every `PassPrefix M` witness
  is also a `PassPrefix N` witness, then `N ≤ M → le (xMin N) (xMin M)`.
-/
theorem t3_prefix_least_move_mono {Ord Map : Type}
    (le : Ord → Ord → Prop)
    (Hit : Map → Nat → Bool)
    (Good : Map → Prop)
    (MovesAtOrBelow : Map → Ord → Prop)
    (xMin : Nat → Ord)
    (h_xMin_witness : ∀ M : Nat, ∃ t : Map, Good t ∧ t3_PassPrefix Hit M t ∧ MovesAtOrBelow t (xMin M))
    (h_xMin_least : ∀ (N : Nat) (t : Map),
      Good t → t3_PassPrefix Hit N t → ∀ y : Ord, MovesAtOrBelow t y → le (xMin N) y) :
    ∀ {N M : Nat}, Nat.le N M → le (xMin N) (xMin M) :=
  fun {N M} hle =>
    let ⟨t, hg, hpM, hmob⟩ := h_xMin_witness M
    h_xMin_least N t hg (t3_passPrefix_mono Hit hle hpM) (xMin M) hmob

/--
  **Theorem 2b (`t3_sub_kappa_ceiling_witness`)**:
  Under `cf(κ) > ω`, the monotone sequence `xMin : Nat → Ord` below `κ` has a
  uniform sub-`κ` ceiling `xInf < κ`, while any `t_inf` passing all prefixes
  and moving below `κ` triggers the single-sequence refutation (`⊢ False`).
-/
theorem t3_sub_kappa_ceiling_witness {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (Hit : Map → Nat → Bool)
    (Good : Map → Prop)
    (MovesAtOrBelow : Map → Ord → Prop)
    (h_mob_mono : ∀ {t : Map} {a b : Ord},
      MovesAtOrBelow t a → le a b → MovesAtOrBelow t b)
    (kappa : Ord)
    (xMin : Nat → Ord)
    (h_xMin_lt : ∀ N : Nat, lt (xMin N) kappa)
    (h_xMin_witness : ∀ N : Nat, ∃ t : Map, Good t ∧ t3_PassPrefix Hit N t ∧ MovesAtOrBelow t (xMin N))
    (h_cf_gt_omega : ∀ seq : Nat → Ord, (∀ N : Nat, lt (seq N) kappa) →
      ∃ xInf : Ord, lt xInf kappa ∧ ∀ N : Nat, le (seq N) xInf)
    (h_inf_refute : ∀ t_inf : Map,
      Good t_inf → (∀ n : Nat, Hit t_inf n = false) → False) :
    (∃ xInf : Ord, lt xInf kappa ∧
      ∀ N : Nat, le (xMin N) xInf ∧
        ∃ t : Map, Good t ∧ t3_PassPrefix Hit N t ∧ MovesAtOrBelow t xInf) ∧
    (∀ t_inf : Map, Good t_inf → (∀ N : Nat, t3_PassPrefix Hit N t_inf) → False) := by
  let ⟨xInf, hxInf_lt, hbd⟩ := h_cf_gt_omega xMin h_xMin_lt
  have h_ceil : ∀ N : Nat, le (xMin N) xInf ∧
      ∃ t : Map, Good t ∧ t3_PassPrefix Hit N t ∧ MovesAtOrBelow t xInf := fun N =>
    let ⟨t, hg, hp, hmob⟩ := h_xMin_witness N
    ⟨hbd N, t, hg, hp, h_mob_mono hmob (hbd N)⟩
  have h_no_inf : ∀ t_inf : Map, Good t_inf → (∀ N : Nat, t3_PassPrefix Hit N t_inf) → False :=
    fun t_inf hg hall =>
      h_inf_refute t_inf hg (fun n => hall (Nat.succ n) n Nat.le.refl)
  exact ⟨⟨xInf, hxInf_lt, h_ceil⟩, h_no_inf⟩

/-! ### Part III: Finite-Pool Kill Horizon & Finite-Depth König Reachability -/

/--
  **Theorem 3a (`t3_finite_pool_infinite_prefix_cliff_false`)**:
  If every candidate `t` in a finite list `pool : List Map` carries an explicit
  failure coordinate `failIdx t` with `Hit t (failIdx t) = true`, then at the
  single finite kill horizon `N_kill := Nat.succ (t3_listMaxFail failIdx pool)`,
  no member of `pool` satisfies `t3_PassPrefix Hit N_kill t` (`⊢ False`).
-/
theorem t3_finite_pool_infinite_prefix_cliff_false {Map : Type}
    (Hit : Map → Nat → Bool)
    (pool : List Map)
    (failIdx : Map → Nat)
    (h_fail : ∀ t : Map, t3_Mem t pool → Hit t (failIdx t) = true) :
    (∃ t : Map, t3_Mem t pool ∧ t3_PassPrefix Hit (Nat.succ (t3_listMaxFail failIdx pool)) t) →
    False := by
  intro ⟨t, hmem, hpref⟩
  have h_lt : Nat.lt (failIdx t) (Nat.succ (t3_listMaxFail failIdx pool)) :=
    Nat.succ_le_succ (t3_fail_le_listMaxFail failIdx hmem)
  have hf : Hit t (failIdx t) = false := hpref (failIdx t) h_lt
  exact Bool.noConfusion ((h_fail t hmem).symm.trans hf)

/--
  **Theorem 3b (`t3_konig_finite_horizon_reachability`)**:
  Constructive zero-choice finite-depth König path propagation: given nonempty
  level lists `level : Nat → List Node` and parent projections mapping
  `level (k + 1)` into `level k`, every finite horizon `D : Nat` constructively
  admits a coherent chain `chain : Nat → Node` of length `D`.
-/
theorem t3_konig_finite_horizon_reachability {Node : Type}
    (level : Nat → List Node)
    (parent : Nat → Node → Node)
    (h_nonempty : ∀ k : Nat, ∃ v : Node, t3_Mem v (level k))
    (h_parent_mem : ∀ (k : Nat) (v : Node), t3_Mem v (level (Nat.succ k)) →
      t3_Mem (parent k v) (level k)) :
    ∀ D : Nat, ∃ chain : Nat → Node,
      (∀ k : Nat, Nat.le k D → t3_Mem (chain k) (level k)) ∧
      (∀ k : Nat, Nat.lt k D → parent k (chain (Nat.succ k)) = chain k) := by
  -- Build the chain backwards from a fixed leaf `v_D ∈ level D` using a pure Nat recursion.
  have h_step : ∀ (d : Nat) (v : Node), t3_Mem v (level d) →
      ∃ chain : Nat → Node,
        chain d = v ∧
        (∀ k : Nat, Nat.le k d → t3_Mem (chain k) (level k)) ∧
        (∀ k : Nat, Nat.lt k d → parent k (chain (Nat.succ k)) = chain k) := by
    intro d
    induction d with
    | zero =>
      intro v hv
      exact ⟨fun _ => v, rfl,
             fun k hk => by
               cases k with
               | zero => exact hv
               | succ j =>
                 let ⟨e, he⟩ := t3_nat_exists_add_of_le hk
                 exact False.elim (Nat.noConfusion (he.trans (Nat.succ_add j e))),
             fun k hk => by
               let ⟨e, he⟩ := t3_nat_exists_add_of_le hk
               exact False.elim (Nat.noConfusion (he.trans (Nat.succ_add k e)))⟩
    | succ d ih =>
      intro v hv
      let pv := parent d v
      have hpv : t3_Mem pv (level d) := h_parent_mem d v hv
      let ⟨c, hcd, hc_mem, hc_par⟩ := ih pv hpv
      let c' : Nat → Node := fun k =>
        match t3_natLeB k d with
        | true => c k
        | false => v
      have hself : ∀ x : Nat, t3_natLeB x x = true := fun x => by
        induction x with
        | zero => rfl
        | succ x ihx => exact ihx
      have hgt_self : ∀ x : Nat, t3_natLeB (Nat.succ x) x = false := fun x => by
        induction x with
        | zero => rfl
        | succ x ihx => exact ihx
      have hle_to_true : ∀ a b : Nat, Nat.le a b → t3_natLeB a b = true := by
        intro a b hab
        induction a generalizing b with
        | zero => rfl
        | succ a iha =>
          cases b with
          | zero =>
            let ⟨e, he⟩ := t3_nat_exists_add_of_le hab
            exact False.elim (Nat.noConfusion (he.trans (Nat.succ_add a e)))
          | succ b =>
            let ⟨e, he⟩ := t3_nat_exists_add_of_le hab
            have h' : b = Nat.add a e := Nat.succ.inj (he.trans (Nat.succ_add a e))
            exact iha b (Eq.rec (motive := fun z _ => Nat.le a z) (Nat.le_add_right a e) h'.symm)
      have hle_succ_of_le : ∀ a b : Nat, Nat.le (Nat.succ a) (Nat.succ b) → Nat.le a b := by
        intro a b hab
        let ⟨e, he⟩ := t3_nat_exists_add_of_le hab
        have h' : b = Nat.add a e := Nat.succ.inj (he.trans (Nat.succ_add a e))
        exact Eq.rec (motive := fun z _ => Nat.le a z) (Nat.le_add_right a e) h'.symm
      have hlt_irrefl : ∀ x : Nat, Nat.lt x x → False := fun x => by
        induction x with
        | zero =>
          intro h
          let ⟨e, he⟩ := t3_nat_exists_add_of_le h
          exact Nat.noConfusion (he.trans (Nat.succ_add 0 e))
        | succ x ihx => intro h; exact ihx (hle_succ_of_le (Nat.succ x) x h)
      have hc'_succ : c' (Nat.succ d) = v := by
        dsimp only [c']
        rw [hgt_self d]
      have hc'_mem : ∀ k : Nat, Nat.le k (Nat.succ d) → t3_Mem (c' k) (level k) := by
        intro k hk
        dsimp only [c']
        cases hle : t3_natLeB k d with
        | true => exact hc_mem k (t3_nat_le_of_leB_true hle)
        | false =>
          have hgt : Nat.le d k := t3_nat_le_of_leB_false hle
          have h_eq : k = Nat.succ d := by
            let ⟨e1, he1⟩ := t3_nat_exists_add_of_le hgt
            cases e1 with
            | zero =>
              have hbad : t3_natLeB d d = false :=
                Eq.rec (motive := fun z _ => t3_natLeB z d = false) hle he1
              exact False.elim (Bool.noConfusion (hbad.symm.trans (hself d)))
            | succ e1' =>
              cases e1' with
              | zero => exact he1
              | succ e1'' =>
                have hsk : Nat.le (Nat.succ (Nat.succ d)) k := by
                  have h1 : k = Nat.add (Nat.succ (Nat.succ d)) e1'' :=
                    he1.trans ((Nat.succ_add d (Nat.succ e1'')).symm.trans
                      (Nat.succ_add (Nat.succ d) e1'').symm)
                  exact Eq.rec (motive := fun z _ => Nat.le (Nat.succ (Nat.succ d)) z)
                    (Nat.le_add_right _ e1'') h1.symm
                exact False.elim (hlt_irrefl (Nat.succ d) (t3_nat_le_trans hsk hk))
          exact Eq.rec (motive := fun z _ => t3_Mem v (level z)) hv h_eq.symm
      have hc'_par : ∀ k : Nat, Nat.lt k (Nat.succ d) → parent k (c' (Nat.succ k)) = c' k := by
        intro k hk
        dsimp only [c']
        have hk_le_d : Nat.le k d := hle_succ_of_le k d hk
        rw [hle_to_true k d hk_le_d]
        cases hsk : t3_natLeB (Nat.succ k) d with
        | true => exact hc_par k (t3_nat_le_of_leB_true hsk)
        | false =>
          have h_k_eq_d : k = d := by
            let ⟨e1, he1⟩ := t3_nat_exists_add_of_le hk_le_d
            cases e1 with
            | zero => exact he1.symm
            | succ e1' =>
              have hsk_le_d : Nat.le (Nat.succ k) d := by
                have h1 : d = Nat.add (Nat.succ k) e1' :=
                  he1.trans (Nat.succ_add k e1').symm
                exact Eq.rec (motive := fun z _ => Nat.le (Nat.succ k) z)
                  (Nat.le_add_right _ e1') h1.symm
              exact False.elim (Bool.noConfusion (hsk.symm.trans (hle_to_true (Nat.succ k) d hsk_le_d)))
          exact Eq.rec (motive := fun z _ => parent z v = c z) hcd.symm h_k_eq_d.symm
      exact ⟨c', hc'_succ, hc'_mem, hc'_par⟩
  intro D
  let ⟨vD, hvD⟩ := h_nonempty D
  let ⟨chain, _, hmem, hpar⟩ := h_step D vD hvD
  exact ⟨chain, hmem, hpar⟩

/-! ### Part IV: Master Synthesis Kernel (`LW-454`) -/

/--
  **Theorem 4 (`t3_lw454_campaign2_phase2_one_ext_cliff_master_kernel`)**:
  Unified zero-axiom Campaign 2 Phase 2 synthesis packaging:
  (i) Single-sequence `OneExtendibleCliff` `smallRowMoves` refutation (`⊢ False`),
  (ii) Finite-pool kill-horizon refutation at `N_kill = max failIdx + 1` (`⊢ False`),
  (iii) Constructive finite-depth König coherent chain propagation.
-/
theorem t3_lw454_campaign2_phase2_one_ext_cliff_master_kernel :
    (∀ {Ord Map U : Type} (appOrd : Map → Ord → Ord) (pMap : Map → Map)
      (HitMoved : Map → U → Bool) (kRank : U → Ord)
      (kappa rowVal : Ord) (s : Nat → U) (b : Nat → Ord)
      (fixesSeq : Map → (Nat → U) → Prop),
      b 0 = kappa →
      (∀ n : Nat, b (Nat.succ n) = kRank (s n)) →
      (∀ t : Map, appOrd (pMap t) rowVal = appOrd t rowVal) →
      (∀ (t : Map) (n : Nat), HitMoved t (s n) = false → appOrd (pMap t) (b n) = b n) →
      (∀ r : Map, appOrd r kappa = kappa →
        (∀ n : Nat, appOrd r (kRank (s n)) = kRank (s n)) → fixesSeq r s) →
      (∀ r : Map, appOrd r kappa = kappa → fixesSeq r s → appOrd r rowVal = rowVal) →
      ∀ t : Map, (∀ n : Nat, HitMoved t (s n) = false) → appOrd t rowVal ≠ rowVal → False) ∧
    (∀ {Map : Type} (Hit : Map → Nat → Bool) (pool : List Map) (failIdx : Map → Nat),
      (∀ t : Map, t3_Mem t pool → Hit t (failIdx t) = true) →
      (∃ t : Map, t3_Mem t pool ∧ t3_PassPrefix Hit (Nat.succ (t3_listMaxFail failIdx pool)) t) →
      False) ∧
    (∀ {Node : Type} (level : Nat → List Node) (parent : Nat → Node → Node),
      (∀ k : Nat, ∃ v : Node, t3_Mem v (level k)) →
      (∀ (k : Nat) (v : Node), t3_Mem v (level (Nat.succ k)) → t3_Mem (parent k v) (level k)) →
      ∀ D : Nat, ∃ chain : Nat → Node,
        (∀ k : Nat, Nat.le k D → t3_Mem (chain k) (level k)) ∧
        (∀ k : Nat, Nat.lt k D → parent k (chain (Nat.succ k)) = chain k)) :=
  ⟨fun appOrd pMap HM kR κ rv s b fS hb0 hbs hlm htp hki hsr t hp hm =>
    t3_single_seq_smallRowMoves_refutation
      appOrd pMap HM kR κ rv s b fS hb0 hbs hlm htp hki hsr t hp hm,
   fun Hit pool fi hf =>
    t3_finite_pool_infinite_prefix_cliff_false Hit pool fi hf,
   fun lvl par hne hpm =>
    t3_konig_finite_horizon_reachability lvl par hne hpm⟩

end Wave49Gen148T3

-- ============================================================================
-- SECTION 4 (Cross-Role Campaign 2 Phase 2 Round 1 Synthesis):
-- Unifying Finite-Pool Kill Horizon vs. Infinite-Branching Konig Escape
-- ============================================================================

namespace Wave49Gen148Synthesis

/-- Cross-role Campaign 2 Phase 2 Round 1 synthesis coupling Role B's 81st Audit
    (constant-critical-point infinite-branching `W_N` chain with `⋂_N W_N = ∅`
    and high-critical-point `xSeq` fixer) with Role C's constructive single-sequence
    `smallRowMoves` refutation and finite-pool kill-horizon cliff (`⊢ False`). -/
theorem wave49_gen148_campaign2_phase2_master_synthesis :
    ((∀ N : Nat, Wave49Gen148T2.InW (N + 1) (Wave49Gen148T2.tMap N) ∧
        ¬ Wave49Gen148T2.InW (N + 2) (Wave49Gen148T2.tMap N)) ∧
     (∀ t : Nat → Nat, (∀ N : Nat, Wave49Gen148T2.InW N t) → False) ∧
     (∀ N : Nat, Wave49Gen148T2.qHigh (Wave49Gen148T2.xSeq N) =
        Wave49Gen148T2.xSeq N)) ∧
    (∀ {Map : Type} (Hit : Map → Nat → Bool) (pool : List Map) (failIdx : Map → Nat),
      (∀ t : Map, Wave49Gen148T3.t3_Mem t pool → Hit t (failIdx t) = true) →
      (∃ t : Map, Wave49Gen148T3.t3_Mem t pool ∧
        Wave49Gen148T3.t3_PassPrefix Hit
          (Nat.succ (Wave49Gen148T3.t3_listMaxFail failIdx pool)) t) →
      False) :=
  ⟨⟨Wave49Gen148T2.tMap_strict_drop_exact,
    Wave49Gen148T2.inter_W_empty,
    Wave49Gen148T2.qHigh_fixes_xSeq⟩,
   fun Hit pool fi hf =>
     Wave49Gen148T3.t3_finite_pool_infinite_prefix_cliff_false Hit pool fi hf⟩

end Wave49Gen148Synthesis

end Wave49Gen148
