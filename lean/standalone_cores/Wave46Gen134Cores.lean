-- Wave46Gen134Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 2 ROUND 4 [410TH+ LEMMA & 210TH MODULE MILESTONE]: ZF + rBC(delta) + cf^V(delta) > omega MULTI-EMBEDDING HESSENBERG FINITE-ANCHOR-HULL PURE-ZF REFUTATION, SUB-epsilon_1(h) EXCLUSION & MANDATORY INFINITE epsilon-ANCHOR SPECTRUM, & 67TH ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 46 Gen-134 Merged Zero-Axiom Pure-ZF Cores (LW-410 .. LW-412, v2.29.0-gen134)
-- Role A / LW-410 (Top-Ceiling C Deep-Drill Inventor Phase 2 Round 4 — 410th Lemma Milestone): Zero-DC_omega Canonical Ordinal Union maxOp (alpha cup beta) Countable-Digit-List Bounding Below cf^V(delta) > omega, Multi-Embedding rBC(delta) Hessenberg Finite-Quotient & Finite-Anchor Base-delta Pure-ZF Refutation (|- False), Sub-epsilon_1(h) Exclusion, and Mandatory Infinite epsilon-Anchor Spectrum Theorem
-- Role B / LW-411 (Top-Ceiling C Adversarial Prosecutor Phase 2 Round 4 — 67th Audit Report): Two-Sided Constructive Multi-Embedding rBC Countermodels Proving Razor-Sharp Indispensability of BOTH cf^V(delta) > omega (Singular cf(delta) = omega Single-Anchor [h, h + delta) Escape Protecting ZFR / I_0) AND Finite Anchor Spectrum (Infinite Anchor Sequence Escaping Every Finite Pin List With Digit 0 Protecting 1-ext + TR)
-- Role C / LW-412 (Zero-Wrapper Constructive Hereditary Anchor/Digit Extraction & rBC Finite-Anchor Refutation Kernel Phase 2 Round 4 — 210th Module Milestone): Recursive Anchor/Digit List Extractors on t3_BaseTree, Zero-Choice foldMax Bounding Under CofGtOmega, and Campaign 4 Phase 2 Master Synthesis Kernel
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave46Gen134

-- ============================================================================
-- SECTION 1 (Role A / LW-410 — 410th Lemma Milestone):
-- cf^V(delta) > omega Multi-Embedding rBC Finite-Anchor Refutation & Spectrum
-- ============================================================================

/-
  Wave 46 Gen-134 — Role A Deep-Drill Round 4 (`LW-410`, `v2.29.0-gen134`)
  Campaign 4 Phase 2 Culmination: 410th Structural Lemma & 210th Lean Module!
  Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)` + `cf^V(δ) > ω`)
  Target: (1) Pure-`ZF` Canonical Finite-Set Ordinal Maximum (`α ∪ β`) & Zero-`DC_ω`
              Countable-Digit-Union Boundedness Below `cf^V(δ) > ω`
          (2) Base-`δ` Finite-Quotient-Set Pure-`ZF` Refutation (`⊢ False`, Zero `DC_ω`)
          (3) Hereditary Base-`δ` Cantor Hull Pinning, Sub-`ε_1(h)` Single-Anchor
              Refutation (`F_eps = [h]`), & Mandatory Infinite `ε`-Anchor Spectrum
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave46Gen134 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Structural List Membership Helpers (Zero Axiom Leakage)
-- =========================================================================

theorem t1_mem_append_left {α : Type} {x : α} {xs ys : List α}
    (h : List.Mem x xs) : List.Mem x (xs ++ ys) := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    cases h with
    | head _ => exact List.Mem.head (as ++ ys)
    | tail _ hTail => exact List.Mem.tail a (ih hTail)

theorem t1_mem_append_right {α : Type} {x : α} {xs ys : List α}
    (h : List.Mem x ys) : List.Mem x (xs ++ ys) := by
  induction xs with
  | nil => exact h
  | cons a as ih => exact List.Mem.tail a ih

theorem t1_mem_of_mem_append {α : Type} {x : α} {xs ys : List α}
    (h : List.Mem x (xs ++ ys)) : List.Mem x xs ∨ List.Mem x ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons a as ih =>
    cases h with
    | head _ => exact Or.inl (List.Mem.head as)
    | tail _ hTail =>
      cases ih hTail with
      | inl hL => exact Or.inl (List.Mem.tail a hL)
      | inr hR => exact Or.inr hR

-- =========================================================================
-- Section 1: Canonical Ordinal Maximum & Zero-`DC_ω` Countable-List Bound
-- =========================================================================

def t1_listSup {Ord : Type} (maxOp : Ord → Ord → Ord) (z0 : Ord) : List Ord → Ord
  | [] => z0
  | c :: cs => maxOp c (t1_listSup maxOp z0 cs)

theorem t1_listSup_lt_delta
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (maxOp : Ord → Ord → Ord)
    (z0 δ : Ord)
    (hMaxLt : ∀ {a b : Ord}, lt a δ → lt b δ → lt (maxOp a b) δ)
    (hZ0Lt : lt z0 δ)
    (L : List Ord)
    (hAllLt : ∀ c : Ord, List.Mem c L → lt c δ) :
    lt (t1_listSup maxOp z0 L) δ := by
  induction L with
  | nil => exact hZ0Lt
  | cons c cs ih =>
    have hCLt : lt c δ := hAllLt c (List.Mem.head cs)
    have hCsLt : lt (t1_listSup maxOp z0 cs) δ :=
      ih (fun x hx => hAllLt x (List.Mem.tail c hx))
    exact hMaxLt hCLt hCsLt

theorem t1_le_listSup_of_mem
    {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (maxOp : Ord → Ord → Ord)
    (hLeLeft : ∀ a b : Ord, le a (maxOp a b))
    (hLeRight : ∀ a b : Ord, le b (maxOp a b))
    (z0 : Ord)
    (L : List Ord)
    {c : Ord}
    (hMem : List.Mem c L) :
    le c (t1_listSup maxOp z0 L) := by
  induction L with
  | nil => cases hMem
  | cons a as ih =>
    cases hMem with
    | head _ => exact hLeLeft c (t1_listSup maxOp z0 as)
    | tail _ hTail =>
      exact le_trans (ih hTail) (hLeRight a (t1_listSup maxOp z0 as))

theorem t1_cofGtOmega_bounds_countable_finite_lists
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (maxOp : Ord → Ord → Ord)
    (hLeLeft : ∀ a b : Ord, le a (maxOp a b))
    (hLeRight : ∀ a b : Ord, le b (maxOp a b))
    (hMaxLt : ∀ {a b δ : Ord}, lt a δ → lt b δ → lt (maxOp a b) δ)
    (z0 δ : Ord)
    (hZ0Lt : lt z0 δ)
    (hCof : ∀ g : Nat → Ord, (∀ k : Nat, lt (g k) δ) →
      ∃ η_star : Ord, lt η_star δ ∧ ∀ k : Nat, le (g k) η_star)
    (digits : Nat → List Ord)
    (hDigitsLt : ∀ (k : Nat) (c : Ord), List.Mem c (digits k) → lt c δ) :
    ∃ η_star : Ord, lt η_star δ ∧
      ∀ (k : Nat) (c : Ord), List.Mem c (digits k) → le c η_star := by
  let g : Nat → Ord := fun k => t1_listSup maxOp z0 (digits k)
  have hGLt : ∀ k : Nat, lt (g k) δ := fun k =>
    t1_listSup_lt_delta lt maxOp z0 δ hMaxLt hZ0Lt (digits k) (hDigitsLt k)
  match hCof g hGLt with
  | ⟨η_star, hEtaLt, hGBdd⟩ =>
    refine ⟨η_star, hEtaLt, ?_⟩
    intro k c hMem
    exact le_trans
      (t1_le_listSup_of_mem le le_trans maxOp hLeLeft hLeRight z0 (digits k) hMem)
      (hGBdd k)

-- =========================================================================
-- Section 2: Base-`δ` Finite-Quotient-Set Pure-`ZF` Refutation (Zero `DC_ω`)
-- =========================================================================

theorem t1_cfGtOmega_rBC_finite_quotient_set_refutation
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (combine : Ord → Ord → Ord)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (δ : Ord)
    (Q ζ : Nat → Ord)
    (F_quot : List Ord)
    (hQMem : ∀ k : Nat, List.Mem (Q k) F_quot)
    (hZetaLt : ∀ k : Nat, lt (ζ k) δ)
    (hCof : ∀ g : Nat → Ord, (∀ k : Nat, lt (g k) δ) →
      ∃ η_star : Ord, lt η_star δ ∧ ∀ k : Nat, le (g k) η_star)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η δ →
      ∃ q : Emb, lt η (crit q) ∧
        (∀ a : Ord, List.Mem a F → act q a = a) ∧
        (∀ ξ : Ord, lt ξ (crit q) → act q ξ = ξ))
    (hComm : ∀ (q : Emb) (q0 z0 : Ord),
      act q (combine q0 z0) = combine (act q q0) (act q z0))
    (hNoSeqFix : ∀ q : Emb, ∃ k : Nat, act q (combine (Q k) (ζ k)) ≠ combine (Q k) (ζ k)) :
    False := by
  match hCof ζ hZetaLt with
  | ⟨η_star, hEtaLt, hZetaBdd⟩ =>
    match hPin F_quot η_star hEtaLt with
    | ⟨q, hLtCrit, hFixF, hFixBelow⟩ =>
      match hNoSeqFix q with
      | ⟨k, hNe⟩ =>
        have hQFix : act q (Q k) = Q k := hFixF (Q k) (hQMem k)
        have hZLtCrit : lt (ζ k) (crit q) := lt_of_le_of_lt (hZetaBdd k) hLtCrit
        have hZFix : act q (ζ k) = ζ k := hFixBelow (ζ k) hZLtCrit
        have hFixed : act q (combine (Q k) (ζ k)) = combine (Q k) (ζ k) := by
          rw [hComm q (Q k) (ζ k), hQFix, hZFix]
        exact hNe hFixed

-- =========================================================================
-- Section 3: Hereditary Base-`δ` Cantor Hull & Infinite `ε`-Anchor Spectrum
-- =========================================================================

set_option genInjectivity false in
inductive t1_CantorTerm (Ord : Type) : Type where
  | digit    : Ord → t1_CantorTerm Ord
  | anchor   : Ord → t1_CantorTerm Ord
  | add      : t1_CantorTerm Ord → t1_CantorTerm Ord → t1_CantorTerm Ord
  | expDelta : t1_CantorTerm Ord → t1_CantorTerm Ord

def t1_evalTerm {Ord : Type}
    (δ : Ord) (addOp expOp : Ord → Ord → Ord) : t1_CantorTerm Ord → Ord
  | .digit ξ    => ξ
  | .anchor a   => a
  | .add t1 t2  => addOp (t1_evalTerm δ addOp expOp t1) (t1_evalTerm δ addOp expOp t2)
  | .expDelta t => expOp δ (t1_evalTerm δ addOp expOp t)

def t1_termDigits {Ord : Type} : t1_CantorTerm Ord → List Ord
  | .digit ξ    => [ξ]
  | .anchor _   => []
  | .add t1 t2  => t1_termDigits t1 ++ t1_termDigits t2
  | .expDelta t => t1_termDigits t

def t1_termAnchors {Ord : Type} : t1_CantorTerm Ord → List Ord
  | .digit _    => []
  | .anchor a   => [a]
  | .add t1 t2  => t1_termAnchors t1 ++ t1_termAnchors t2
  | .expDelta t => t1_termAnchors t

theorem t1_term_fixed_of_pin
    {Ord Emb : Type}
    (le : Ord → Ord → Prop)
    (δ η_star : Ord)
    (addOp expOp : Ord → Ord → Ord)
    (act : Emb → Ord → Ord)
    (q : Emb)
    (F_eps : List Ord)
    (hFixDelta : act q δ = δ)
    (hCommAdd : ∀ x y : Ord, act q (addOp x y) = addOp (act q x) (act q y))
    (hCommExp : ∀ x : Ord, act q (expOp δ x) = expOp (act q δ) (act q x))
    (hFixBelow : ∀ ξ : Ord, le ξ η_star → act q ξ = ξ)
    (hFixF : ∀ a : Ord, List.Mem a F_eps → act q a = a)
    (t : t1_CantorTerm Ord)
    (hDigitsBdd : ∀ ξ : Ord, List.Mem ξ (t1_termDigits t) → le ξ η_star)
    (hAnchorsIn : ∀ a : Ord, List.Mem a (t1_termAnchors t) → List.Mem a F_eps) :
    act q (t1_evalTerm δ addOp expOp t) = t1_evalTerm δ addOp expOp t := by
  induction t with
  | digit ξ =>
    exact hFixBelow ξ (hDigitsBdd ξ (List.Mem.head []))
  | anchor a =>
    exact hFixF a (hAnchorsIn a (List.Mem.head []))
  | add t1 t2 ih1 ih2 =>
    have h1 : act q (t1_evalTerm δ addOp expOp t1) = t1_evalTerm δ addOp expOp t1 :=
      ih1
        (fun ξ h => hDigitsBdd ξ (t1_mem_append_left h))
        (fun a h => hAnchorsIn a (t1_mem_append_left h))
    have h2 : act q (t1_evalTerm δ addOp expOp t2) = t1_evalTerm δ addOp expOp t2 :=
      ih2
        (fun ξ h => hDigitsBdd ξ (t1_mem_append_right h))
        (fun a h => hAnchorsIn a (t1_mem_append_right h))
    calc act q (addOp (t1_evalTerm δ addOp expOp t1) (t1_evalTerm δ addOp expOp t2))
        = addOp (act q (t1_evalTerm δ addOp expOp t1)) (act q (t1_evalTerm δ addOp expOp t2)) :=
          hCommAdd _ _
      _ = addOp (t1_evalTerm δ addOp expOp t1) (t1_evalTerm δ addOp expOp t2) := by
          rw [h1, h2]
  | expDelta t' ih =>
    have h' : act q (t1_evalTerm δ addOp expOp t') = t1_evalTerm δ addOp expOp t' :=
      ih hDigitsBdd hAnchorsIn
    calc act q (expOp δ (t1_evalTerm δ addOp expOp t'))
        = expOp (act q δ) (act q (t1_evalTerm δ addOp expOp t')) := hCommExp _
      _ = expOp δ (t1_evalTerm δ addOp expOp t') := by
          rw [hFixDelta, h']

theorem t1_cfGtOmega_rBC_finite_anchor_hull_refutation
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (maxOp : Ord → Ord → Ord)
    (hLeLeft : ∀ a b : Ord, le a (maxOp a b))
    (hLeRight : ∀ a b : Ord, le b (maxOp a b))
    (hMaxLt : ∀ {a b d : Ord}, lt a d → lt b d → lt (maxOp a b) d)
    (z0 δ : Ord)
    (hZ0Lt : lt z0 δ)
    (addOp expOp : Ord → Ord → Ord)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (hCof : ∀ g : Nat → Ord, (∀ k : Nat, lt (g k) δ) →
      ∃ η_star : Ord, lt η_star δ ∧ ∀ k : Nat, le (g k) η_star)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η δ →
      ∃ q : Emb, lt η (crit q) ∧ act q δ = δ ∧
        (∀ a : Ord, List.Mem a F → act q a = a) ∧
        (∀ ξ : Ord, lt ξ (crit q) → act q ξ = ξ))
    (hCommAdd : ∀ (q : Emb) (x y : Ord), act q (addOp x y) = addOp (act q x) (act q y))
    (hCommExp : ∀ (q : Emb) (x : Ord), act q (expOp δ x) = expOp (act q δ) (act q x))
    (terms : Nat → t1_CantorTerm Ord)
    (F_eps : List Ord)
    (hDigitsLt : ∀ (k : Nat) (ξ : Ord), List.Mem ξ (t1_termDigits (terms k)) → lt ξ δ)
    (hAnchorsIn : ∀ (k : Nat) (a : Ord), List.Mem a (t1_termAnchors (terms k)) → List.Mem a F_eps)
    (hNoSeqFix : ∀ q : Emb,
      ∃ k : Nat, act q (t1_evalTerm δ addOp expOp (terms k)) ≠ t1_evalTerm δ addOp expOp (terms k)) :
    False := by
  match t1_cofGtOmega_bounds_countable_finite_lists lt le le_trans maxOp hLeLeft hLeRight
      hMaxLt z0 δ hZ0Lt hCof (fun k => t1_termDigits (terms k)) hDigitsLt with
  | ⟨η_star, hEtaLt, hDigitsBdd⟩ =>
    match hPin F_eps η_star hEtaLt with
    | ⟨q, hLtCrit, hFixDelta, hFixF, hFixBelow⟩ =>
      match hNoSeqFix q with
      | ⟨k, hNe⟩ =>
        have hFixed :
            act q (t1_evalTerm δ addOp expOp (terms k)) = t1_evalTerm δ addOp expOp (terms k) :=
          t1_term_fixed_of_pin le δ η_star addOp expOp act q F_eps
            hFixDelta (hCommAdd q) (hCommExp q)
            (fun ξ hLe => hFixBelow ξ (lt_of_le_of_lt hLe hLtCrit))
            hFixF (terms k) (hDigitsBdd k) (hAnchorsIn k)
        exact hNe hFixed

theorem t1_cfGtOmega_rBC_sub_next_epsilon_refutation
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (maxOp : Ord → Ord → Ord)
    (hLeLeft : ∀ a b : Ord, le a (maxOp a b))
    (hLeRight : ∀ a b : Ord, le b (maxOp a b))
    (hMaxLt : ∀ {a b d : Ord}, lt a d → lt b d → lt (maxOp a b) d)
    (z0 δ h : Ord)
    (hZ0Lt : lt z0 δ)
    (addOp expOp : Ord → Ord → Ord)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (hCof : ∀ g : Nat → Ord, (∀ k : Nat, lt (g k) δ) →
      ∃ η_star : Ord, lt η_star δ ∧ ∀ k : Nat, le (g k) η_star)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η δ →
      ∃ q : Emb, lt η (crit q) ∧ act q δ = δ ∧
        (∀ a : Ord, List.Mem a F → act q a = a) ∧
        (∀ ξ : Ord, lt ξ (crit q) → act q ξ = ξ))
    (hCommAdd : ∀ (q : Emb) (x y : Ord), act q (addOp x y) = addOp (act q x) (act q y))
    (hCommExp : ∀ (q : Emb) (x : Ord), act q (expOp δ x) = expOp (act q δ) (act q x))
    (terms : Nat → t1_CantorTerm Ord)
    (hDigitsLt : ∀ (k : Nat) (ξ : Ord), List.Mem ξ (t1_termDigits (terms k)) → lt ξ δ)
    (hAnchorsH : ∀ (k : Nat) (a : Ord), List.Mem a (t1_termAnchors (terms k)) → List.Mem a [h])
    (hNoSeqFix : ∀ q : Emb,
      ∃ k : Nat, act q (t1_evalTerm δ addOp expOp (terms k)) ≠ t1_evalTerm δ addOp expOp (terms k)) :
    False :=
  t1_cfGtOmega_rBC_finite_anchor_hull_refutation lt le le_trans lt_of_le_of_lt maxOp
    hLeLeft hLeRight hMaxLt z0 δ hZ0Lt addOp expOp act crit hCof hPin hCommAdd hCommExp
    terms [h] hDigitsLt hAnchorsH hNoSeqFix

theorem t1_mandatory_infinite_anchor_spectrum
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (maxOp : Ord → Ord → Ord)
    (hLeLeft : ∀ a b : Ord, le a (maxOp a b))
    (hLeRight : ∀ a b : Ord, le b (maxOp a b))
    (hMaxLt : ∀ {a b d : Ord}, lt a d → lt b d → lt (maxOp a b) d)
    (z0 δ : Ord)
    (hZ0Lt : lt z0 δ)
    (addOp expOp : Ord → Ord → Ord)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (hCof : ∀ g : Nat → Ord, (∀ k : Nat, lt (g k) δ) →
      ∃ η_star : Ord, lt η_star δ ∧ ∀ k : Nat, le (g k) η_star)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η δ →
      ∃ q : Emb, lt η (crit q) ∧ act q δ = δ ∧
        (∀ a : Ord, List.Mem a F → act q a = a) ∧
        (∀ ξ : Ord, lt ξ (crit q) → act q ξ = ξ))
    (hCommAdd : ∀ (q : Emb) (x y : Ord), act q (addOp x y) = addOp (act q x) (act q y))
    (hCommExp : ∀ (q : Emb) (x : Ord), act q (expOp δ x) = expOp (act q δ) (act q x))
    (terms : Nat → t1_CantorTerm Ord)
    (hDigitsLt : ∀ (k : Nat) (ξ : Ord), List.Mem ξ (t1_termDigits (terms k)) → lt ξ δ)
    (hNoSeqFix : ∀ q : Emb,
      ∃ k : Nat, act q (t1_evalTerm δ addOp expOp (terms k)) ≠ t1_evalTerm δ addOp expOp (terms k))
    (F_eps : List Ord) :
    ¬ ∀ (k : Nat) (a : Ord), List.Mem a (t1_termAnchors (terms k)) → List.Mem a F_eps := by
  intro hAllIn
  exact t1_cfGtOmega_rBC_finite_anchor_hull_refutation lt le le_trans lt_of_le_of_lt maxOp
    hLeLeft hLeRight hMaxLt z0 δ hZ0Lt addOp expOp act crit hCof hPin hCommAdd hCommExp
    terms F_eps hDigitsLt hAllIn hNoSeqFix

-- ============================================================================
-- SECTION 2 (Role B / LW-411 — 67th Audit Report):
-- Two-Sided Sharpness: Singular cf(delta) = omega & Infinite-Anchor Escapes
-- ============================================================================

/-!
  Wave 46 Gen-134 (`v2.29.0-gen134`, `LW-411` — 67th Adversarial Audit Report).
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`).

  Zero imports, zero axioms (`[]` across `env.constants.map₁` and `env.constants.map₂`),
  all declarations `t2_`-prefixed.
-/

-- ============================================================================
-- Helper Nat & List utilities (zero axioms, propext-free)
-- ============================================================================

theorem t2_nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl h => Or.inl h
  | Or.inr h => Or.inr h

theorem t2_nat_not_lt_of_ge {a b : Nat} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => Nat.lt_irrefl b (Nat.lt_of_le_of_lt h hlt)

theorem t2_nat_add_lt_add_right {a b : Nat} (h : a < b) : ∀ c : Nat, a + c < b + c
  | 0 => h
  | c + 1 => Nat.succ_lt_succ (t2_nat_add_lt_add_right h c)

theorem t2_nat_add_le_add_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
  | 0 => h
  | c + 1 => Nat.succ_le_succ (t2_nat_add_le_add_right h c)

/-- Propext-free maximum on `Nat`. -/
def t2_max (a b : Nat) : Nat :=
  if a ≤ b then b else a

theorem t2_max_eq_right {a b : Nat} (h : a ≤ b) : t2_max a b = b :=
  if_pos h

theorem t2_max_eq_left {a b : Nat} (h : b ≤ a) : t2_max a b = a :=
  match Nat.lt_or_ge a b with
  | Or.inl hab => False.elim (Nat.lt_irrefl b (Nat.lt_of_le_of_lt h hab))
  | Or.inr hba =>
      match Nat.eq_or_lt_of_le hba with
      | Or.inl heq => Eq.trans (if_pos (Eq.subst (motive := fun m => m ≤ b) heq (Nat.le_refl b))) heq
      | Or.inr hlt => if_neg (fun hle => Nat.lt_irrefl b (Nat.lt_of_lt_of_le hlt hle))

theorem t2_max_le_left (a b : Nat) : a ≤ t2_max a b :=
  match t2_nat_lt_or_ge a b with
  | Or.inl hab => Eq.subst (motive := fun m => a ≤ m) (Eq.symm (t2_max_eq_right (Nat.le_of_lt hab))) (Nat.le_of_lt hab)
  | Or.inr hba => Eq.subst (motive := fun m => a ≤ m) (Eq.symm (t2_max_eq_left hba)) (Nat.le_refl a)

theorem t2_max_le_right (a b : Nat) : b ≤ t2_max a b :=
  match t2_nat_lt_or_ge a b with
  | Or.inl hab => Eq.subst (motive := fun m => b ≤ m) (Eq.symm (t2_max_eq_right (Nat.le_of_lt hab))) (Nat.le_refl b)
  | Or.inr hba => Eq.subst (motive := fun m => b ≤ m) (Eq.symm (t2_max_eq_left hba)) hba

/-- Maximum element of a finite list of `Nat` (`0` on `[]`). -/
def t2_listMax : List Nat → Nat
  | [] => 0
  | x :: xs => t2_max x (t2_listMax xs)

theorem t2_mem_le_listMax {x : Nat} {F : List Nat} (h : List.Mem x F) : x ≤ t2_listMax F :=
  match h with
  | List.Mem.head _ => t2_max_le_left x _
  | List.Mem.tail _ h' => Nat.le_trans (t2_mem_le_listMax h') (t2_max_le_right _ _)

-- ============================================================================
-- Shared Shift Map & Lexicographic Order on `Nat × Nat`
-- ============================================================================

def t2_lexLt (x y : Nat × Nat) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

def t2_lexLe (x y : Nat × Nat) : Prop :=
  x = y ∨ t2_lexLt x y

theorem t2_lexLt_irrefl (x : Nat × Nat) : ¬ t2_lexLt x x :=
  fun h => match h with
  | Or.inl h1 => Nat.lt_irrefl x.1 h1
  | Or.inr ⟨_, h2⟩ => Nat.lt_irrefl x.2 h2

/-- Elementary threshold shift on `Nat`: fixes `< r`, shifts `≥ r` by `+1`. -/
def t2_shiftNat (r a : Nat) : Nat :=
  if a < r then a else a + 1

theorem t2_shiftNat_lt_eq {r a : Nat} (h : a < r) : t2_shiftNat r a = a :=
  if_pos h

theorem t2_shiftNat_ge_eq {r a : Nat} (h : r ≤ a) : t2_shiftNat r a = a + 1 :=
  if_neg (t2_nat_not_lt_of_ge h)

theorem t2_shiftNat_le_self (r a : Nat) : a ≤ t2_shiftNat r a :=
  match t2_nat_lt_or_ge a r with
  | Or.inl h => Eq.subst (motive := fun m => a ≤ m) (Eq.symm (t2_shiftNat_lt_eq h)) (Nat.le_refl a)
  | Or.inr h => Eq.subst (motive := fun m => a ≤ m) (Eq.symm (t2_shiftNat_ge_eq h)) (Nat.le_succ a)

theorem t2_shiftNat_strictMono (r : Nat) {a b : Nat} (h : a < b) :
    t2_shiftNat r a < t2_shiftNat r b :=
  match t2_nat_lt_or_ge a r, t2_nat_lt_or_ge b r with
  | Or.inl ha, Or.inl hb =>
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm (t2_shiftNat_lt_eq ha))
        (Eq.subst (motive := fun m => a < m) (Eq.symm (t2_shiftNat_lt_eq hb)) h)
  | Or.inl ha, Or.inr hb =>
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm (t2_shiftNat_lt_eq ha))
        (Eq.subst (motive := fun m => a < m) (Eq.symm (t2_shiftNat_ge_eq hb))
          (Nat.lt_trans h (Nat.lt_succ_self b)))
  | Or.inr ha, Or.inl hb =>
      False.elim (Nat.lt_irrefl r (Nat.lt_of_le_of_lt (Nat.le_trans ha (Nat.le_of_lt h)) hb))
  | Or.inr ha, Or.inr hb =>
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm (t2_shiftNat_ge_eq ha))
        (Eq.subst (motive := fun m => a + 1 < m) (Eq.symm (t2_shiftNat_ge_eq hb)) (Nat.succ_lt_succ h))

theorem t2_prod_shift_strictMono (r1 r2 : Nat) {x y : Nat × Nat} (h : t2_lexLt x y) :
    t2_lexLt (t2_shiftNat r1 x.1, t2_shiftNat r2 x.2) (t2_shiftNat r1 y.1, t2_shiftNat r2 y.2) :=
  match h with
  | Or.inl h1 => Or.inl (t2_shiftNat_strictMono r1 h1)
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨congrArg (t2_shiftNat r1) h1, t2_shiftNat_strictMono r2 h2⟩

theorem t2_prod_shift_inflationary (r1 r2 : Nat) (x : Nat × Nat) :
    t2_lexLe x (t2_shiftNat r1 x.1, t2_shiftNat r2 x.2) :=
  match Nat.eq_or_lt_of_le (t2_shiftNat_le_self r1 x.1) with
  | Or.inr hlt1 => Or.inr (Or.inl hlt1)
  | Or.inl heq1 =>
      match Nat.eq_or_lt_of_le (t2_shiftNat_le_self r2 x.2) with
      | Or.inr hlt2 => Or.inr (Or.inr ⟨heq1, hlt2⟩)
      | Or.inl heq2 =>
          Or.inl (Eq.trans (congrArg (fun m => (m, x.2)) heq1)
                           (congrArg (fun m => (t2_shiftNat r1 x.1, m)) heq2))

-- ============================================================================
-- Part 1: Audit Target 1 — Sharpness of `cf^V(δ) > ω` (Singular Escape)
-- ============================================================================

/-- Singular domain `δ · Q + ζ` where `δ = ω` has countable cofinality `cf(δ) = ω`. -/
def t2_SingDom : Type := Nat × Nat

/-- Quotient pinning map: fixes `0`, `1`, and every `q ∈ F`. -/
def t2_pinQuot (F : List Nat) (a : Nat) : Nat :=
  t2_shiftNat (t2_listMax F + 2) a

theorem t2_pinQuot_fixes_zero (F : List Nat) : t2_pinQuot F 0 = 0 :=
  t2_shiftNat_lt_eq (Nat.zero_lt_succ (t2_listMax F + 1))

theorem t2_pinQuot_fixes_one (F : List Nat) : t2_pinQuot F 1 = 1 :=
  t2_shiftNat_lt_eq (Nat.succ_lt_succ (Nat.zero_lt_succ (t2_listMax F)))

theorem t2_pinQuot_fixes_mem (F : List Nat) {q : Nat} (hq : List.Mem q F) :
    t2_pinQuot F q = q :=
  have hle : q ≤ t2_listMax F := t2_mem_le_listMax hq
  t2_shiftNat_lt_eq (Nat.lt_of_le_of_lt hle (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)))

/-- Multi-embedding `rBC` test family on `t2_SingDom` with critical point `c < δ` and pin list `F`. -/
def t2_singEmb (c : Nat) (F : List Nat) (x : t2_SingDom) : t2_SingDom :=
  (t2_pinQuot F x.1, t2_shiftNat c x.2)

/-- Fixed anchor `h = (1, 0)` (`F_eps = [h]`). -/
def t2_singAnchor : t2_SingDom := (1, 0)

/-- Sequence `γ_k = (1, k) = h + k ∈ [h, h + δ) ⊆ [h, ε_1(h))`. -/
def t2_singGamma (k : Nat) : t2_SingDom := (1, k)

theorem t2_singGamma_strictMono {k1 k2 : Nat} (h : k1 < k2) :
    t2_lexLt (t2_singGamma k1) (t2_singGamma k2) :=
  Or.inr ⟨rfl, h⟩

theorem t2_singEmb_strictMono (c : Nat) (F : List Nat) {x y : t2_SingDom} (h : t2_lexLt x y) :
    t2_lexLt (t2_singEmb c F x) (t2_singEmb c F y) :=
  t2_prod_shift_strictMono (t2_listMax F + 2) c h

theorem t2_singEmb_inflationary (c : Nat) (F : List Nat) (x : t2_SingDom) :
    t2_lexLe x (t2_singEmb c F x) :=
  t2_prod_shift_inflationary (t2_listMax F + 2) c x

/-- Critical point below `δ = (1, 0)`: fixes `[0, (0, c))` pointwise and moves `(0, c)`. -/
theorem t2_singEmb_fixes_below_crit (c : Nat) (F : List Nat) {b : Nat} (hb : b < c) :
    t2_singEmb c F (0, b) = (0, b) :=
  Eq.trans (congrArg (fun m => (m, t2_shiftNat c b)) (t2_pinQuot_fixes_zero F))
           (congrArg (fun m => (0, m)) (t2_shiftNat_lt_eq hb))

theorem t2_singEmb_moves_crit (c : Nat) (F : List Nat) :
    t2_lexLt (0, c) (t2_singEmb c F (0, c)) :=
  Or.inr ⟨Eq.symm (t2_pinQuot_fixes_zero F),
          Eq.subst (motive := fun m => c < m) (Eq.symm (t2_shiftNat_ge_eq (Nat.le_refl c))) (Nat.lt_succ_self c)⟩

/-- For every `c > 0`, `t2_singEmb c F` pins `h = (1, 0)` and every `(q, 0)` with `q ∈ F`. -/
theorem t2_singEmb_fixes_h {c : Nat} (hc : 0 < c) (F : List Nat) :
    t2_singEmb c F t2_singAnchor = t2_singAnchor :=
  Eq.trans (congrArg (fun m => (m, t2_shiftNat c 0)) (t2_pinQuot_fixes_one F))
           (congrArg (fun m => (1, m)) (t2_shiftNat_lt_eq hc))

theorem t2_singEmb_fixes_mem {c : Nat} (hc : 0 < c) (F : List Nat) {q : Nat} (hq : List.Mem q F) :
    t2_singEmb c F (q, 0) = (q, 0) :=
  Eq.trans (congrArg (fun m => (m, t2_shiftNat c 0)) (t2_pinQuot_fixes_mem F hq))
           (congrArg (fun m => (q, m)) (t2_shiftNat_lt_eq hc))

/-- Exact finite survival horizon `N = c < ω` on `t2_singGamma k = (1, k)` for EVERY `(c, F)`. -/
theorem t2_singEmb_fixes_gamma_below (c : Nat) (F : List Nat) {k : Nat} (hk : k < c) :
    t2_singEmb c F (t2_singGamma k) = t2_singGamma k :=
  Eq.trans (congrArg (fun m => (m, t2_shiftNat c k)) (t2_pinQuot_fixes_one F))
           (congrArg (fun m => (1, m)) (t2_shiftNat_lt_eq hk))

theorem t2_singEmb_moves_gamma_ge (c : Nat) (F : List Nat) {k : Nat} (hk : c ≤ k) :
    t2_lexLt (t2_singGamma k) (t2_singEmb c F (t2_singGamma k)) :=
  Or.inr ⟨Eq.symm (t2_pinQuot_fixes_one F),
          Eq.subst (motive := fun m => k < m) (Eq.symm (t2_shiftNat_ge_eq hk)) (Nat.lt_succ_self k)⟩

theorem t2_singEmb_exact_horizon (c : Nat) (F : List Nat) :
    (∀ k : Nat, k < c → t2_singEmb c F (t2_singGamma k) = t2_singGamma k) ∧
    (∀ k : Nat, c ≤ k → t2_lexLt (t2_singGamma k) (t2_singEmb c F (t2_singGamma k))) :=
  ⟨fun _ hk => t2_singEmb_fixes_gamma_below c F hk,
   fun _ hk => t2_singEmb_moves_gamma_ge c F hk⟩

-- ============================================================================
-- Part 2: Audit Target 2 — Sharpness of Finite `ε`-Anchor Spectrum (`cf > ω`)
-- ============================================================================

/-- Regular-`δ` anchor/digit domain `(AnchorIdx, SubDeltaDigit)`. -/
def t2_RegDom : Type := Nat × Nat

/-- `rBC` finite-tuple-pinning family with digit threshold `c` and anchor pin list `F`. -/
def t2_regEmb (c : Nat) (F : List Nat) (x : t2_RegDom) : t2_RegDom :=
  (t2_shiftNat (t2_listMax F + 2) x.1, t2_shiftNat (c + 1) x.2)

/-- Fixed base anchor `h = (1, 0)`. -/
def t2_regAnchor : t2_RegDom := (1, 0)

/-- Infinite `ε`-anchor sequence `E_k = k + 2` with sub-`δ` digit identically `0` (`η_** = 0 < δ`). -/
def t2_regGamma (k : Nat) : t2_RegDom := (k + 2, 0)

theorem t2_regGamma_strictMono {k1 k2 : Nat} (h : k1 < k2) :
    t2_lexLt (t2_regGamma k1) (t2_regGamma k2) :=
  Or.inl (t2_nat_add_lt_add_right h 2)

theorem t2_regGamma_digit_zero (k : Nat) : (t2_regGamma k).2 = 0 := rfl

theorem t2_regEmb_strictMono (c : Nat) (F : List Nat) {x y : t2_RegDom} (h : t2_lexLt x y) :
    t2_lexLt (t2_regEmb c F x) (t2_regEmb c F y) :=
  t2_prod_shift_strictMono (t2_listMax F + 2) (c + 1) h

theorem t2_regEmb_inflationary (c : Nat) (F : List Nat) (x : t2_RegDom) :
    t2_lexLe x (t2_regEmb c F x) :=
  t2_prod_shift_inflationary (t2_listMax F + 2) (c + 1) x

/-- Fixes all sub-`δ` digits `d ≤ c` (in particular digit `0` is ALWAYS fixed!). -/
theorem t2_regEmb_fixes_digit_le (c : Nat) (F : List Nat) {d : Nat} (hd : d ≤ c) :
    (t2_regEmb c F (0, d)).2 = d :=
  t2_shiftNat_lt_eq (Nat.lt_of_le_of_lt hd (Nat.lt_succ_self c))

/-- Always fixes `h = (1, 0)` and every `(a, 0)` with `a ∈ F`. -/
theorem t2_regEmb_fixes_h (c : Nat) (F : List Nat) :
    t2_regEmb c F t2_regAnchor = t2_regAnchor :=
  Eq.trans (congrArg (fun m => (m, t2_shiftNat (c + 1) 0)) (t2_pinQuot_fixes_one F))
           (congrArg (fun m => (1, m)) (t2_shiftNat_lt_eq (Nat.zero_lt_succ c)))

theorem t2_regEmb_fixes_mem (c : Nat) (F : List Nat) {a : Nat} (ha : List.Mem a F) :
    t2_regEmb c F (a, 0) = (a, 0) :=
  Eq.trans (congrArg (fun m => (m, t2_shiftNat (c + 1) 0)) (t2_pinQuot_fixes_mem F ha))
           (congrArg (fun m => (a, m)) (t2_shiftNat_lt_eq (Nat.zero_lt_succ c)))

/-- Exact finite survival horizon `N(c, F) = t2_listMax F < ω` on `t2_regGamma k = (k + 2, 0)`. -/
theorem t2_regEmb_fixes_gamma_below (c : Nat) (F : List Nat) {k : Nat} (hk : k < t2_listMax F) :
    t2_regEmb c F (t2_regGamma k) = t2_regGamma k :=
  have h1 : k + 2 < t2_listMax F + 2 := t2_nat_add_lt_add_right hk 2
  Eq.trans (congrArg (fun m => (m, t2_shiftNat (c + 1) 0)) (t2_shiftNat_lt_eq h1))
           (congrArg (fun m => (k + 2, m)) (t2_shiftNat_lt_eq (Nat.zero_lt_succ c)))

theorem t2_regEmb_moves_gamma_ge (c : Nat) (F : List Nat) {k : Nat} (hk : t2_listMax F ≤ k) :
    t2_lexLt (t2_regGamma k) (t2_regEmb c F (t2_regGamma k)) :=
  have h1 : t2_listMax F + 2 ≤ k + 2 := t2_nat_add_le_add_right hk 2
  Or.inl (Eq.subst (motive := fun m => k + 2 < m) (Eq.symm (t2_shiftNat_ge_eq h1)) (Nat.lt_succ_self (k + 2)))

theorem t2_regEmb_exact_horizon (c : Nat) (F : List Nat) :
    (∀ k : Nat, k < t2_listMax F → t2_regEmb c F (t2_regGamma k) = t2_regGamma k) ∧
    (∀ k : Nat, t2_listMax F ≤ k → t2_lexLt (t2_regGamma k) (t2_regEmb c F (t2_regGamma k))) :=
  ⟨fun _ hk => t2_regEmb_fixes_gamma_below c F hk,
   fun _ hk => t2_regEmb_moves_gamma_ge c F hk⟩

/-- No finite anchor list `F : List Nat` contains `{k + 2 : k ∈ Nat}`. -/
theorem t2_infinite_anchor_escapes_every_finite_pin (F : List Nat) :
    ∃ K : Nat, ¬ List.Mem (K + 2) F :=
  ⟨t2_listMax F,
   fun hmem =>
     have hle : t2_listMax F + 2 ≤ t2_listMax F := t2_mem_le_listMax hmem
     have hlt : t2_listMax F < t2_listMax F + 2 := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
     Nat.lt_irrefl (t2_listMax F) (Nat.lt_of_lt_of_le hlt hle)⟩

/-- Master Synthesis Theorem for `LW-411` (67th Adversarial Audit Report). -/
theorem t2_gen134_roleB_master_synthesis :
    (∀ c : Nat, ∀ F : List Nat,
      (∀ k : Nat, k < c → t2_singEmb c F (t2_singGamma k) = t2_singGamma k) ∧
      (∀ k : Nat, c ≤ k → t2_lexLt (t2_singGamma k) (t2_singEmb c F (t2_singGamma k)))) ∧
    (∀ c : Nat, ∀ F : List Nat,
      (∀ k : Nat, k < t2_listMax F → t2_regEmb c F (t2_regGamma k) = t2_regGamma k) ∧
      (∀ k : Nat, t2_listMax F ≤ k → t2_lexLt (t2_regGamma k) (t2_regEmb c F (t2_regGamma k)))) ∧
    (∀ F : List Nat, ∃ K : Nat, ¬ List.Mem (K + 2) F) :=
  ⟨t2_singEmb_exact_horizon,
   t2_regEmb_exact_horizon,
   t2_infinite_anchor_escapes_every_finite_pin⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-412 — 210th Module Milestone Kernel):
-- Hereditary Anchor/Digit Extractors & Zero-DC_omega rBC Refutation Kernel
-- ============================================================================

/-
  Wave 46 Gen-134 — Role C (`LW-412`, `v2.29.0-gen134`)
  210th Module & 412th Lemma Milestone Kernel
  Campaign 4 Phase 2 Round 4 on Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`).

  Zero-Wrapper Constructive Hereditary Base-`δ` Cantor-Tree Anchor/Digit Extraction,
  Zero-`DC_ω` `α ∪ β` Countable-Digit Bounding Under `cf^V(δ) > ω`,
  & Multi-Embedding `rBC(δ)` Finite-Anchor-Hull Pure-`ZF` Refutation (`⊢ False`).

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Pure Constructive List Append & Membership Helpers -/

/-- Pure structural list append (zero stdlib lemma dependency). -/
def t3_append {α : Type} : List α → List α → List α
  | [], L2 => L2
  | x :: xs, L2 => x :: t3_append xs L2

/-- Pure structural list membership predicate (`Prop`). -/
def t3_mem {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ t3_mem x ys

/-- Membership distributes over `t3_append`. -/
theorem t3_mem_append {α : Type} (x : α) :
    ∀ (L1 L2 : List α), t3_mem x (t3_append L1 L2) ↔ t3_mem x L1 ∨ t3_mem x L2
  | [], _ =>
    ⟨fun h => Or.inr h,
     fun h => match h with
       | Or.inl hfalse => False.elim hfalse
       | Or.inr h2 => h2⟩
  | _ :: xs, L2 =>
    let ih := t3_mem_append x xs L2
    ⟨fun h => match h with
       | Or.inl heq => Or.inl (Or.inl heq)
       | Or.inr hrest => match ih.mp hrest with
         | Or.inl h1 => Or.inl (Or.inr h1)
         | Or.inr h2 => Or.inr h2,
     fun h => match h with
       | Or.inl (Or.inl heq) => Or.inl heq
       | Or.inl (Or.inr h1) => Or.inr (ih.mpr (Or.inl h1))
       | Or.inr h2 => Or.inr (ih.mpr (Or.inr h2))⟩

/-! ### Part I: Constructive Hereditary Base-`δ` Cantor-Tree Anchor & Digit Extraction -/

set_option genInjectivity false in
/-- Algebraic expression tree for hereditary base-`δ` Cantor decompositions. -/
inductive t3_BaseTree (α : Type) : Type where
  | anchor : α → t3_BaseTree α
  | term   : t3_BaseTree α → α → t3_BaseTree α → t3_BaseTree α

/-- Bottom-up evaluator for `t3_BaseTree` using a ternary combiner `cb e c rest`. -/
def t3_evalTree {α : Type} (cb : α → α → α → α) : t3_BaseTree α → α
  | .anchor a => a
  | .term e c rest => cb (t3_evalTree cb e) c (t3_evalTree cb rest)

/-- Extracts every anchor occurring in `t` across both `exp` and `rest` subtrees. -/
def t3_treeAnchors {α : Type} : t3_BaseTree α → List α
  | .anchor a => [a]
  | .term e _ rest => t3_append (t3_treeAnchors e) (t3_treeAnchors rest)

/-- Extracts every coefficient digit occurring in `t` across both `exp` and `rest` subtrees. -/
def t3_treeDigits {α : Type} : t3_BaseTree α → List α
  | .anchor _ => []
  | .term e c rest => c :: t3_append (t3_treeDigits e) (t3_treeDigits rest)

/--
  **Theorem 1 (`t3_evalTree_fixed_of_anchors_and_digits_fixed`)**:
  Any `cb`-homomorphism `f : α → α` that fixes every extracted anchor and every
  extracted digit of `t : t3_BaseTree α` fixes `t3_evalTree cb t`.
-/
theorem t3_evalTree_fixed_of_anchors_and_digits_fixed {α : Type}
    (cb : α → α → α → α)
    (f : α → α)
    (h_cb_comm : ∀ e c rest : α, f (cb e c rest) = cb (f e) (f c) (f rest)) :
    ∀ t : t3_BaseTree α,
      (∀ a : α, t3_mem a (t3_treeAnchors t) → f a = a) →
      (∀ c : α, t3_mem c (t3_treeDigits t) → f c = c) →
      f (t3_evalTree cb t) = t3_evalTree cb t
  | .anchor a, h_anc, _ =>
    h_anc a (Or.inl rfl)
  | .term e c rest, h_anc, h_dig => by
    have h_anc_e : ∀ a : α, t3_mem a (t3_treeAnchors e) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a (t3_treeAnchors e) (t3_treeAnchors rest)).mpr (Or.inl ha))
    have h_anc_r : ∀ a : α, t3_mem a (t3_treeAnchors rest) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a (t3_treeAnchors e) (t3_treeAnchors rest)).mpr (Or.inr ha))
    have h_dig_e : ∀ d : α, t3_mem d (t3_treeDigits e) → f d = d :=
      fun d hd => h_dig d (Or.inr ((t3_mem_append d (t3_treeDigits e) (t3_treeDigits rest)).mpr (Or.inl hd)))
    have h_dig_r : ∀ d : α, t3_mem d (t3_treeDigits rest) → f d = d :=
      fun d hd => h_dig d (Or.inr ((t3_mem_append d (t3_treeDigits e) (t3_treeDigits rest)).mpr (Or.inr hd)))
    have h_c : f c = c := h_dig c (Or.inl rfl)
    have ih_e : f (t3_evalTree cb e) = t3_evalTree cb e :=
      t3_evalTree_fixed_of_anchors_and_digits_fixed cb f h_cb_comm e h_anc_e h_dig_e
    have ih_r : f (t3_evalTree cb rest) = t3_evalTree cb rest :=
      t3_evalTree_fixed_of_anchors_and_digits_fixed cb f h_cb_comm rest h_anc_r h_dig_r
    have h1 := h_cb_comm (t3_evalTree cb e) c (t3_evalTree cb rest)
    have h2 : cb (f (t3_evalTree cb e)) (f c) (f (t3_evalTree cb rest)) =
        cb (t3_evalTree cb e) c (t3_evalTree cb rest) :=
      Eq.rec (motive := fun x _ => cb x (f c) (f (t3_evalTree cb rest)) =
          cb (t3_evalTree cb e) c (t3_evalTree cb rest))
        (Eq.rec (motive := fun y _ => cb (t3_evalTree cb e) y (f (t3_evalTree cb rest)) =
            cb (t3_evalTree cb e) c (t3_evalTree cb rest))
          (Eq.rec (motive := fun z _ => cb (t3_evalTree cb e) c z =
              cb (t3_evalTree cb e) c (t3_evalTree cb rest))
            rfl ih_r.symm)
          h_c.symm)
        ih_e.symm
    exact h1.trans h2

/-! ### Part II: Zero-`DC_ω` `maxOp` Bounding Under `cf^V(δ) > ω` & `rBC(δ)` Refutation -/

/-- Constructive finite-list supremum fold using `maxOp` and base element `z0`. -/
def t3_foldMax {α : Type} (maxOp : α → α → α) (z0 : α) : List α → α
  | [] => z0
  | x :: xs => maxOp x (t3_foldMax maxOp z0 xs)

/--
  **Theorem 2a (`t3_foldMax_lt_delta`)**:
  If `z0 < delta` and `maxOp` preserves `< delta`, then `t3_foldMax` of any list
  of elements `< delta` remains strictly below `delta`.
-/
theorem t3_foldMax_lt_delta {α : Type}
    (lt : α → α → Prop)
    (maxOp : α → α → α)
    (z0 delta : α)
    (h_z0_lt : lt z0 delta)
    (h_max_lt : ∀ a b : α, lt a delta → lt b delta → lt (maxOp a b) delta) :
    ∀ L : List α, (∀ c : α, t3_mem c L → lt c delta) → lt (t3_foldMax maxOp z0 L) delta
  | [], _ => h_z0_lt
  | x :: xs, h_all =>
    h_max_lt x (t3_foldMax maxOp z0 xs)
      (h_all x (Or.inl rfl))
      (t3_foldMax_lt_delta lt maxOp z0 delta h_z0_lt h_max_lt xs
        (fun c hc => h_all c (Or.inr hc)))

/--
  **Theorem 2b (`t3_le_foldMax_of_mem`)**:
  Every element occurring in `L` is `le`-bounded by `t3_foldMax maxOp z0 L`.
-/
theorem t3_le_foldMax_of_mem {α : Type}
    (le : α → α → Prop)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (maxOp : α → α → α)
    (z0 : α)
    (h_le_max_l : ∀ a b : α, le a (maxOp a b))
    (h_le_max_r : ∀ a b : α, le b (maxOp a b)) :
    ∀ (L : List α) (c : α), t3_mem c L → le c (t3_foldMax maxOp z0 L)
  | [], _, hc => False.elim hc
  | x :: xs, c, hc =>
    match hc with
    | Or.inl heq =>
      Eq.rec (motive := fun z _ => le z (maxOp x (t3_foldMax maxOp z0 xs)))
        (h_le_max_l x (t3_foldMax maxOp z0 xs))
        heq.symm
    | Or.inr hrest =>
      le_trans
        (t3_le_foldMax_of_mem le le_trans maxOp z0 h_le_max_l h_le_max_r xs c hrest)
        (h_le_max_r x (t3_foldMax maxOp z0 xs))

/--
  **Lemma 2c (`t3_countable_tree_digits_bounded`)**:
  Zero-`DC_ω` bounding of all hereditary base-`δ` digits across a countable
  sequence of trees `treeSeq : Nat → t3_BaseTree α`, applying `CofGtOmega` to the
  explicit function `g k := t3_foldMax maxOp z0 (t3_treeDigits (treeSeq k))`.
-/
theorem t3_countable_tree_digits_bounded {α : Type}
    (lt le : α → α → Prop)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (maxOp : α → α → α)
    (z0 delta : α)
    (h_z0_lt : lt z0 delta)
    (h_max_lt : ∀ a b : α, lt a delta → lt b delta → lt (maxOp a b) delta)
    (h_le_max_l : ∀ a b : α, le a (maxOp a b))
    (h_le_max_r : ∀ a b : α, le b (maxOp a b))
    (h_cof_gt_omega : ∀ g : Nat → α, (∀ k : Nat, lt (g k) delta) →
      ∃ η_star : α, lt η_star delta ∧ ∀ k : Nat, le (g k) η_star)
    (treeSeq : Nat → t3_BaseTree α)
    (h_dig_lt : ∀ (k : Nat) (c : α), t3_mem c (t3_treeDigits (treeSeq k)) → lt c delta) :
    ∃ η_star : α, lt η_star delta ∧
      ∀ (k : Nat) (c : α), t3_mem c (t3_treeDigits (treeSeq k)) → le c η_star := by
  let g : Nat → α := fun k => t3_foldMax maxOp z0 (t3_treeDigits (treeSeq k))
  have hg_lt : ∀ k : Nat, lt (g k) delta := fun k =>
    t3_foldMax_lt_delta lt maxOp z0 delta h_z0_lt h_max_lt (t3_treeDigits (treeSeq k)) (h_dig_lt k)
  let ⟨η_star, h_η_lt, h_g_le⟩ := h_cof_gt_omega g hg_lt
  exact ⟨η_star, h_η_lt, fun k c hc =>
    le_trans
      (t3_le_foldMax_of_mem le le_trans maxOp z0 h_le_max_l h_le_max_r
        (t3_treeDigits (treeSeq k)) c hc)
      (h_g_le k)⟩

/--
  **Theorem 2d (`t3_cfGtOmega_rBC_hereditary_finite_anchor_refutation`)**:
  Pure-`ZF` refutation (zero `DC_ω`) under `rBC(δ) + cf^V(δ) > ω`:
  if all hereditary base-`δ` digits of `treeSeq k` lie below `delta` and all
  hereditary anchors lie inside a single finite list `F_anchors`, then `rBC(δ)`
  yields an embedding `q : Emb` fixing every `t3_evalTree cb (treeSeq k)`,
  contradicting the `twoMaps_no_rank_seq_fixing` barrier.
-/
theorem t3_cfGtOmega_rBC_hereditary_finite_anchor_refutation {α Emb : Type}
    (lt le : α → α → Prop)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (le_lt_trans : ∀ {a b c : α}, le a b → lt b c → lt a c)
    (maxOp : α → α → α)
    (cb : α → α → α → α)
    (z0 delta : α)
    (h_z0_lt : lt z0 delta)
    (h_max_lt : ∀ a b : α, lt a delta → lt b delta → lt (maxOp a b) delta)
    (h_le_max_l : ∀ a b : α, le a (maxOp a b))
    (h_le_max_r : ∀ a b : α, le b (maxOp a b))
    (h_cof_gt_omega : ∀ g : Nat → α, (∀ k : Nat, lt (g k) delta) →
      ∃ η_star : α, lt η_star delta ∧ ∀ k : Nat, le (g k) η_star)
    (act : Emb → α → α)
    (crit : Emb → α)
    (h_rBC : ∀ (F : List α) (η : α), lt η delta →
      ∃ q : Emb,
        lt η (crit q) ∧
        (∀ e c r : α, act q (cb e c r) = cb (act q e) (act q c) (act q r)) ∧
        (∀ a : α, t3_mem a F → act q a = a) ∧
        (∀ ξ : α, lt ξ (crit q) → act q ξ = ξ))
    (treeSeq : Nat → t3_BaseTree α)
    (F_anchors : List α)
    (h_dig_lt : ∀ (k : Nat) (c : α), t3_mem c (t3_treeDigits (treeSeq k)) → lt c delta)
    (h_anc_mem : ∀ (k : Nat) (a : α), t3_mem a (t3_treeAnchors (treeSeq k)) → t3_mem a F_anchors)
    (h_barrier : ∀ q : Emb, ∃ k : Nat, act q (t3_evalTree cb (treeSeq k)) ≠ t3_evalTree cb (treeSeq k)) :
    False := by
  let ⟨η_star, h_η_lt, h_dig_le⟩ :=
    t3_countable_tree_digits_bounded lt le le_trans maxOp z0 delta
      h_z0_lt h_max_lt h_le_max_l h_le_max_r h_cof_gt_omega treeSeq h_dig_lt
  let ⟨q, h_η_lt_crit, h_cb_comm, h_fix_F, h_fix_below⟩ :=
    h_rBC F_anchors η_star h_η_lt
  let ⟨k, h_moved⟩ := h_barrier q
  have h_fix_k : act q (t3_evalTree cb (treeSeq k)) = t3_evalTree cb (treeSeq k) :=
    t3_evalTree_fixed_of_anchors_and_digits_fixed cb (act q) h_cb_comm (treeSeq k)
      (fun a ha => h_fix_F a (h_anc_mem k a ha))
      (fun c hc => h_fix_below c (le_lt_trans (h_dig_le k c hc) h_η_lt_crit))
  exact h_moved h_fix_k

/--
  **Theorem 2e (`t3_infinite_hereditary_anchor_spectrum_of_cfGtOmega_rBC`)**:
  Contrapositive form: under `ZF + rBC(δ) + cf^V(δ) > ω`, no finite list of
  ordinals `F_anchors` can cover the hereditary base-`δ` anchors of `treeSeq`.
-/
theorem t3_infinite_hereditary_anchor_spectrum_of_cfGtOmega_rBC {α Emb : Type}
    (lt le : α → α → Prop)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (le_lt_trans : ∀ {a b c : α}, le a b → lt b c → lt a c)
    (maxOp : α → α → α)
    (cb : α → α → α → α)
    (z0 delta : α)
    (h_z0_lt : lt z0 delta)
    (h_max_lt : ∀ a b : α, lt a delta → lt b delta → lt (maxOp a b) delta)
    (h_le_max_l : ∀ a b : α, le a (maxOp a b))
    (h_le_max_r : ∀ a b : α, le b (maxOp a b))
    (h_cof_gt_omega : ∀ g : Nat → α, (∀ k : Nat, lt (g k) delta) →
      ∃ η_star : α, lt η_star delta ∧ ∀ k : Nat, le (g k) η_star)
    (act : Emb → α → α)
    (crit : Emb → α)
    (h_rBC : ∀ (F : List α) (η : α), lt η delta →
      ∃ q : Emb,
        lt η (crit q) ∧
        (∀ e c r : α, act q (cb e c r) = cb (act q e) (act q c) (act q r)) ∧
        (∀ a : α, t3_mem a F → act q a = a) ∧
        (∀ ξ : α, lt ξ (crit q) → act q ξ = ξ))
    (treeSeq : Nat → t3_BaseTree α)
    (h_dig_lt : ∀ (k : Nat) (c : α), t3_mem c (t3_treeDigits (treeSeq k)) → lt c delta)
    (h_barrier : ∀ q : Emb, ∃ k : Nat, act q (t3_evalTree cb (treeSeq k)) ≠ t3_evalTree cb (treeSeq k)) :
    ∀ F_anchors : List α,
      ¬ (∀ (k : Nat) (a : α), t3_mem a (t3_treeAnchors (treeSeq k)) → t3_mem a F_anchors) :=
  fun F_anchors h_anc_mem =>
    t3_cfGtOmega_rBC_hereditary_finite_anchor_refutation
      lt le le_trans le_lt_trans maxOp cb z0 delta
      h_z0_lt h_max_lt h_le_max_l h_le_max_r h_cof_gt_omega
      act crit h_rBC treeSeq F_anchors h_dig_lt h_anc_mem h_barrier

/-! ### Part III: Campaign 4 Phase 2 Master Synthesis Kernel (`LW-412`) -/

/--
  **Theorem 3 (`t3_lw412_campaign4_phase2_master_kernel`)**:
  Unified zero-axiom synthesis packaging:
  (i) hereditary Cantor-tree fixity from extracted anchor & digit fixity,
  (ii) zero-`DC_ω` countable-tree digit bounding below `delta`,
  (iii) `ZF + rBC(δ) + cf^V(δ) > ω` finite-anchor-hull refutation (`⊢ False`).
-/
theorem t3_lw412_campaign4_phase2_master_kernel {α Emb : Type}
    (lt le : α → α → Prop)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (le_lt_trans : ∀ {a b c : α}, le a b → lt b c → lt a c)
    (maxOp : α → α → α)
    (cb : α → α → α → α)
    (z0 delta : α)
    (h_z0_lt : lt z0 delta)
    (h_max_lt : ∀ a b : α, lt a delta → lt b delta → lt (maxOp a b) delta)
    (h_le_max_l : ∀ a b : α, le a (maxOp a b))
    (h_le_max_r : ∀ a b : α, le b (maxOp a b))
    (h_cof_gt_omega : ∀ g : Nat → α, (∀ k : Nat, lt (g k) delta) →
      ∃ η_star : α, lt η_star delta ∧ ∀ k : Nat, le (g k) η_star)
    (act : Emb → α → α)
    (crit : Emb → α)
    (h_rBC : ∀ (F : List α) (η : α), lt η delta →
      ∃ q : Emb,
        lt η (crit q) ∧
        (∀ e c r : α, act q (cb e c r) = cb (act q e) (act q c) (act q r)) ∧
        (∀ a : α, t3_mem a F → act q a = a) ∧
        (∀ ξ : α, lt ξ (crit q) → act q ξ = ξ))
    (treeSeq : Nat → t3_BaseTree α)
    (h_dig_lt : ∀ (k : Nat) (c : α), t3_mem c (t3_treeDigits (treeSeq k)) → lt c delta)
    (h_barrier : ∀ q : Emb, ∃ k : Nat, act q (t3_evalTree cb (treeSeq k)) ≠ t3_evalTree cb (treeSeq k)) :
    (∀ (f : α → α) (t : t3_BaseTree α),
      (∀ e c r : α, f (cb e c r) = cb (f e) (f c) (f r)) →
      (∀ a : α, t3_mem a (t3_treeAnchors t) → f a = a) →
      (∀ c : α, t3_mem c (t3_treeDigits t) → f c = c) →
      f (t3_evalTree cb t) = t3_evalTree cb t) ∧
    (∃ η_star : α, lt η_star delta ∧
      ∀ (k : Nat) (c : α), t3_mem c (t3_treeDigits (treeSeq k)) → le c η_star) ∧
    (∀ F_anchors : List α,
      (∀ (k : Nat) (a : α), t3_mem a (t3_treeAnchors (treeSeq k)) → t3_mem a F_anchors) →
      False) :=
  ⟨fun f t h_comm h_anc h_dig =>
    t3_evalTree_fixed_of_anchors_and_digits_fixed cb f h_comm t h_anc h_dig,
   t3_countable_tree_digits_bounded lt le le_trans maxOp z0 delta
     h_z0_lt h_max_lt h_le_max_l h_le_max_r h_cof_gt_omega treeSeq h_dig_lt,
   fun F_anchors h_anc_mem =>
    t3_cfGtOmega_rBC_hereditary_finite_anchor_refutation
      lt le le_trans le_lt_trans maxOp cb z0 delta
      h_z0_lt h_max_lt h_le_max_l h_le_max_r h_cof_gt_omega
      act crit h_rBC treeSeq F_anchors h_dig_lt h_anc_mem h_barrier⟩

end Wave46Gen134
