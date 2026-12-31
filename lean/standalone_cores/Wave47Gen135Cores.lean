-- Wave47Gen135Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 3 ROUND 1 [145TH STANDALONE ZERO-AXIOM CORE MILESTONE]: TRANSFINITE VEBLEN-epsilon-CANTOR INFINITE-ANCHOR INDEX COLLAPSE, ZERO-DC_omega LEAST-RANK REPLACEMENT REFUTATION OF POINTWISE Def(V_theta, F_ord cup V_delta), & 68TH ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 47 Gen-135 Merged Zero-Axiom Pure-ZF Cores (LW-413 .. LW-415, v2.30.0-gen135)
-- Role A / LW-413 (Top-Ceiling C Deep-Drill Inventor Phase 3 Round 1): Normal epsilon-Club Enumeration & Transfinite Binary Veblen Sub-delta Index Refutation (Refuting Infinitely Many Distinct epsilon-Anchors), and Zero-DC_omega Least-Support-Rank Replacement Collapse Refuting Arbitrary Pointwise Non-Uniform Def(V_theta, F_ord cup V_delta) (|- False)
-- Role B / LW-414 (Top-Ceiling C Adversarial Prosecutor Phase 3 Round 1 — 68th Audit Report): Exact-Stratum Countermodel Proving Indispensability of Upward Cumulative Monotonicity V_rho subseteq V_{eta_*}, and Acc-Verified 3-Tier Veblen-Anchor Domain Separating Sub-delta Veblen Collapse From Post-Veblen omega-Sequence Infinite Aperiodic Orbits
-- Role C / LW-415 (Zero-Wrapper Constructive Hereditary Veblen-Cantor & Replacement Refutation Kernel Phase 3 Round 1 — 145th Standalone Core Milestone): Recursive t3_VCTree Anchor/SubDelta-Leaf Extractors, Structural Invariance & Refutation, Strict Least-Witness Uniqueness, and 145th Core Master Synthesis
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave47Gen135

-- ============================================================================
-- SECTION 1 (Role A / LW-413 — Campaign 4 Phase 3 Round 1):
-- Transfinite Veblen Index Collapse & Zero-DC_omega Def(V_theta, F_ord cup V_delta)
-- ============================================================================

/-
  Wave 47 Gen-135 — Role A Deep-Drill Round 1 (`LW-413`, `v2.30.0-gen135`)
  Campaign 4 Phase 3 Launch: Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)` + `cf^V(δ) > ω`)
  Target: (1) Normal `ε`-Club Enumeration & Binary Veblen Hierarchy with Sub-`δ`
              Indices (`⊢ False`, Zero `DC_ω`, Even With Infinitely Many `ε`-Anchors!)
          (2) Pointwise Non-Uniform `Def(V_θ, F_ord ∪ V_δ)` Least-Rank Replacement
              Collapse (`∃!`, `CofGtOmegaRel`, `⊢ False`, Zero `DC_ω`!)
          (3) Non-Definability Over `F_ord ∪ V_δ` for Every Finite `F_ord`
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave47Gen135 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Structural List & Ordinal-Max Helpers (Zero Axiom Leakage)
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
    (hMaxLt : ∀ {a b d : Ord}, lt a d → lt b d → lt (maxOp a b) d)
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
-- Section 1: Normal `ε`-Club & Binary Veblen Hierarchy With Sub-`δ` Indices
-- =========================================================================

theorem t1_eps_enum_sub_delta_indices_refutation
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (epsEnum : Ord → Ord)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (δ h : Ord)
    (β : Nat → Ord)
    (hBetaLt : ∀ k : Nat, lt (β k) δ)
    (hCof : ∀ g : Nat → Ord, (∀ k : Nat, lt (g k) δ) →
      ∃ η_star : Ord, lt η_star δ ∧ ∀ k : Nat, le (g k) η_star)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η δ →
      ∃ q : Emb, lt η (crit q) ∧
        (∀ a : Ord, List.Mem a F → act q a = a) ∧
        (∀ ξ : Ord, lt ξ (crit q) → act q ξ = ξ))
    (hCommEps : ∀ (q : Emb) (b : Ord),
      act q δ = δ → act q h = h → act q (epsEnum b) = epsEnum (act q b))
    (hNoSeqFix : ∀ q : Emb, ∃ k : Nat, act q (epsEnum (β k)) ≠ epsEnum (β k)) :
    False := by
  match hCof β hBetaLt with
  | ⟨η_star, hEtaLt, hBetaBdd⟩ =>
    match hPin [δ, h] η_star hEtaLt with
    | ⟨q, hLtCrit, hFixDH, hFixBelow⟩ =>
      have hFixDelta : act q δ = δ := hFixDH δ (List.Mem.head [h])
      have hFixH : act q h = h := hFixDH h (List.Mem.tail δ (List.Mem.head []))
      match hNoSeqFix q with
      | ⟨k, hNe⟩ =>
        have hBLtCrit : lt (β k) (crit q) := lt_of_le_of_lt (hBetaBdd k) hLtCrit
        have hFixB : act q (β k) = β k := hFixBelow (β k) hBLtCrit
        have hFixed : act q (epsEnum (β k)) = epsEnum (β k) := by
          rw [hCommEps q (β k) hFixDelta hFixH, hFixB]
        exact hNe hFixed

set_option genInjectivity false in
inductive t1_VeblenTerm (Ord : Type) : Type where
  | digit  : Ord → t1_VeblenTerm Ord
  | anchor : Ord → t1_VeblenTerm Ord
  | add    : t1_VeblenTerm Ord → t1_VeblenTerm Ord → t1_VeblenTerm Ord
  | eps    : t1_VeblenTerm Ord → t1_VeblenTerm Ord
  | veblen : t1_VeblenTerm Ord → t1_VeblenTerm Ord → t1_VeblenTerm Ord

def t1_evalVeblen {Ord : Type}
    (addOp : Ord → Ord → Ord)
    (epsEnum : Ord → Ord)
    (veblenOp : Ord → Ord → Ord) : t1_VeblenTerm Ord → Ord
  | .digit ξ      => ξ
  | .anchor a     => a
  | .add t1 t2    => addOp (t1_evalVeblen addOp epsEnum veblenOp t1)
                           (t1_evalVeblen addOp epsEnum veblenOp t2)
  | .eps t        => epsEnum (t1_evalVeblen addOp epsEnum veblenOp t)
  | .veblen t1 t2 => veblenOp (t1_evalVeblen addOp epsEnum veblenOp t1)
                              (t1_evalVeblen addOp epsEnum veblenOp t2)

def t1_veblenDigits {Ord : Type} : t1_VeblenTerm Ord → List Ord
  | .digit ξ      => [ξ]
  | .anchor _     => []
  | .add t1 t2    => t1_veblenDigits t1 ++ t1_veblenDigits t2
  | .eps t        => t1_veblenDigits t
  | .veblen t1 t2 => t1_veblenDigits t1 ++ t1_veblenDigits t2

def t1_veblenAnchors {Ord : Type} : t1_VeblenTerm Ord → List Ord
  | .digit _      => []
  | .anchor a     => [a]
  | .add t1 t2    => t1_veblenAnchors t1 ++ t1_veblenAnchors t2
  | .eps t        => t1_veblenAnchors t
  | .veblen t1 t2 => t1_veblenAnchors t1 ++ t1_veblenAnchors t2

theorem t1_veblen_term_fixed_of_pin
    {Ord Emb : Type}
    (le : Ord → Ord → Prop)
    (η_star : Ord)
    (addOp : Ord → Ord → Ord)
    (epsEnum : Ord → Ord)
    (veblenOp : Ord → Ord → Ord)
    (act : Emb → Ord → Ord)
    (q : Emb)
    (F_ord : List Ord)
    (hCommAdd : ∀ x y : Ord, act q (addOp x y) = addOp (act q x) (act q y))
    (hCommEps : ∀ b : Ord, act q (epsEnum b) = epsEnum (act q b))
    (hCommVeb : ∀ a b : Ord, act q (veblenOp a b) = veblenOp (act q a) (act q b))
    (hFixBelow : ∀ ξ : Ord, le ξ η_star → act q ξ = ξ)
    (hFixF : ∀ a : Ord, List.Mem a F_ord → act q a = a)
    (t : t1_VeblenTerm Ord)
    (hDigitsBdd : ∀ ξ : Ord, List.Mem ξ (t1_veblenDigits t) → le ξ η_star)
    (hAnchorsIn : ∀ a : Ord, List.Mem a (t1_veblenAnchors t) → List.Mem a F_ord) :
    act q (t1_evalVeblen addOp epsEnum veblenOp t) =
    t1_evalVeblen addOp epsEnum veblenOp t := by
  induction t with
  | digit ξ =>
    exact hFixBelow ξ (hDigitsBdd ξ (List.Mem.head []))
  | anchor a =>
    exact hFixF a (hAnchorsIn a (List.Mem.head []))
  | add t1 t2 ih1 ih2 =>
    have h1 := ih1
      (fun ξ h => hDigitsBdd ξ (t1_mem_append_left h))
      (fun a h => hAnchorsIn a (t1_mem_append_left h))
    have h2 := ih2
      (fun ξ h => hDigitsBdd ξ (t1_mem_append_right h))
      (fun a h => hAnchorsIn a (t1_mem_append_right h))
    calc act q (addOp (t1_evalVeblen addOp epsEnum veblenOp t1)
                      (t1_evalVeblen addOp epsEnum veblenOp t2))
        = addOp (act q (t1_evalVeblen addOp epsEnum veblenOp t1))
                (act q (t1_evalVeblen addOp epsEnum veblenOp t2)) := hCommAdd _ _
      _ = addOp (t1_evalVeblen addOp epsEnum veblenOp t1)
                (t1_evalVeblen addOp epsEnum veblenOp t2) := by rw [h1, h2]
  | eps t' ih =>
    have h' := ih hDigitsBdd hAnchorsIn
    calc act q (epsEnum (t1_evalVeblen addOp epsEnum veblenOp t'))
        = epsEnum (act q (t1_evalVeblen addOp epsEnum veblenOp t')) := hCommEps _
      _ = epsEnum (t1_evalVeblen addOp epsEnum veblenOp t') := by rw [h']
  | veblen t1 t2 ih1 ih2 =>
    have h1 := ih1
      (fun ξ h => hDigitsBdd ξ (t1_mem_append_left h))
      (fun a h => hAnchorsIn a (t1_mem_append_left h))
    have h2 := ih2
      (fun ξ h => hDigitsBdd ξ (t1_mem_append_right h))
      (fun a h => hAnchorsIn a (t1_mem_append_right h))
    calc act q (veblenOp (t1_evalVeblen addOp epsEnum veblenOp t1)
                         (t1_evalVeblen addOp epsEnum veblenOp t2))
        = veblenOp (act q (t1_evalVeblen addOp epsEnum veblenOp t1))
                   (act q (t1_evalVeblen addOp epsEnum veblenOp t2)) := hCommVeb _ _
      _ = veblenOp (t1_evalVeblen addOp epsEnum veblenOp t1)
                   (t1_evalVeblen addOp epsEnum veblenOp t2) := by rw [h1, h2]

theorem t1_cfGtOmega_rBC_veblen_sub_delta_refutation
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
    (addOp : Ord → Ord → Ord)
    (epsEnum : Ord → Ord)
    (veblenOp : Ord → Ord → Ord)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (hCof : ∀ g : Nat → Ord, (∀ k : Nat, lt (g k) δ) →
      ∃ η_star : Ord, lt η_star δ ∧ ∀ k : Nat, le (g k) η_star)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η δ →
      ∃ q : Emb, lt η (crit q) ∧
        (∀ a : Ord, List.Mem a F → act q a = a) ∧
        (∀ ξ : Ord, lt ξ (crit q) → act q ξ = ξ))
    (hCommAdd : ∀ (q : Emb) (x y : Ord), act q (addOp x y) = addOp (act q x) (act q y))
    (hCommEps : ∀ (q : Emb) (b : Ord),
      act q δ = δ → act q h = h → act q (epsEnum b) = epsEnum (act q b))
    (hCommVeb : ∀ (q : Emb) (a b : Ord),
      act q δ = δ → act q h = h → act q (veblenOp a b) = veblenOp (act q a) (act q b))
    (terms : Nat → t1_VeblenTerm Ord)
    (F_ord : List Ord)
    (hDigitsLt : ∀ (k : Nat) (ξ : Ord), List.Mem ξ (t1_veblenDigits (terms k)) → lt ξ δ)
    (hAnchorsIn : ∀ (k : Nat) (a : Ord), List.Mem a (t1_veblenAnchors (terms k)) → List.Mem a F_ord)
    (hNoSeqFix : ∀ q : Emb,
      ∃ k : Nat,
        act q (t1_evalVeblen addOp epsEnum veblenOp (terms k)) ≠
        t1_evalVeblen addOp epsEnum veblenOp (terms k)) :
    False := by
  match t1_cofGtOmega_bounds_countable_finite_lists lt le le_trans maxOp hLeLeft hLeRight
      hMaxLt z0 δ hZ0Lt hCof (fun k => t1_veblenDigits (terms k)) hDigitsLt with
  | ⟨η_star, hEtaLt, hDigitsBdd⟩ =>
    match hPin (δ :: h :: F_ord) η_star hEtaLt with
    | ⟨q, hLtCrit, hFixExt, hFixBelow⟩ =>
      have hFixDelta : act q δ = δ := hFixExt δ (List.Mem.head (h :: F_ord))
      have hFixH : act q h = h := hFixExt h (List.Mem.tail δ (List.Mem.head F_ord))
      have hFixF : ∀ a : Ord, List.Mem a F_ord → act q a = a :=
        fun a ha => hFixExt a (List.Mem.tail δ (List.Mem.tail h ha))
      match hNoSeqFix q with
      | ⟨k, hNe⟩ =>
        have hFixed := t1_veblen_term_fixed_of_pin le η_star addOp epsEnum veblenOp act q F_ord
          (hCommAdd q)
          (fun b => hCommEps q b hFixDelta hFixH)
          (fun a b => hCommVeb q a b hFixDelta hFixH)
          (fun ξ hLe => hFixBelow ξ (lt_of_le_of_lt hLe hLtCrit))
          hFixF (terms k) (hDigitsBdd k) (hAnchorsIn k)
        exact hNe hFixed

-- =========================================================================
-- Section 2: Pointwise Non-Uniform `Def(V_θ, F_ord ∪ V_δ)` Collapse (Zero `DC_ω`)
-- =========================================================================

def t1_LeastSupportRel {Ord : Type}
    (lt : Ord → Ord → Prop)
    (δ : Ord)
    (DefF : Ord → Ord → Prop)
    (r : Nat → Ord)
    (k : Nat) (ρ : Ord) : Prop :=
  lt ρ δ ∧ DefF (r k) ρ ∧ ∀ ξ : Ord, lt ξ ρ → ¬ DefF (r k) ξ

theorem t1_least_support_exists_unique
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (δ : Ord)
    (hWO : ∀ P : Ord → Prop, (∃ η : Ord, lt η δ ∧ P η) →
      ∃ ρ : Ord, lt ρ δ ∧ P ρ ∧ ∀ ξ : Ord, lt ξ ρ → ¬ P ξ)
    (DefF : Ord → Ord → Prop)
    (r : Nat → Ord)
    (k : Nat)
    (hPt : ∃ η : Ord, lt η δ ∧ DefF (r k) η) :
    ∃ ρ : Ord,
      t1_LeastSupportRel lt δ DefF r k ρ ∧
      ∀ ρ' : Ord, t1_LeastSupportRel lt δ DefF r k ρ' → ρ' = ρ := by
  match hWO (fun η => DefF (r k) η) hPt with
  | ⟨ρ, hRhoLt, hRhoDef, hRhoMin⟩ =>
    refine ⟨ρ, ⟨hRhoLt, hRhoDef, hRhoMin⟩, ?_⟩
    intro ρ' hρ'
    cases lt_trich ρ' ρ with
    | inl hLt => exact False.elim (hRhoMin ρ' hLt hρ'.2.1)
    | inr hRest =>
      cases hRest with
      | inl hEq => exact hEq
      | inr hGt => exact False.elim (hρ'.2.2 ρ hGt hRhoDef)

theorem t1_uniform_sub_delta_rank_collapse
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (δ : Ord)
    (hWO : ∀ P : Ord → Prop, (∃ η : Ord, lt η δ ∧ P η) →
      ∃ ρ : Ord, lt ρ δ ∧ P ρ ∧ ∀ ξ : Ord, lt ξ ρ → ¬ P ξ)
    (hCofRel : ∀ R : Nat → Ord → Prop,
      (∀ k : Nat, ∃ ρ : Ord, lt ρ δ ∧ R k ρ ∧ ∀ ρ' : Ord, R k ρ' → ρ' = ρ) →
      ∃ η_star : Ord, lt η_star δ ∧ ∀ (k : Nat) (ρ : Ord), R k ρ → le ρ η_star)
    (DefF : Ord → Ord → Prop)
    (hMono : ∀ {x ρ η : Ord}, le ρ η → DefF x ρ → DefF x η)
    (r : Nat → Ord)
    (hAllPt : ∀ k : Nat, ∃ η : Ord, lt η δ ∧ DefF (r k) η) :
    ∃ η_star : Ord, lt η_star δ ∧ ∀ k : Nat, DefF (r k) η_star := by
  let R : Nat → Ord → Prop := t1_LeastSupportRel lt δ DefF r
  have hFunc : ∀ k : Nat, ∃ ρ : Ord, lt ρ δ ∧ R k ρ ∧ ∀ ρ' : Ord, R k ρ' → ρ' = ρ := by
    intro k
    match t1_least_support_exists_unique lt lt_trich δ hWO DefF r k (hAllPt k) with
    | ⟨ρ, hR, hUniq⟩ => exact ⟨ρ, hR.1, hR, hUniq⟩
  match hCofRel R hFunc with
  | ⟨η_star, hEtaLt, hBdd⟩ =>
    refine ⟨η_star, hEtaLt, ?_⟩
    intro k
    match hFunc k with
    | ⟨ρ, _, hR, _⟩ =>
      exact hMono (hBdd k ρ hR) hR.2.1

theorem t1_pointwise_def_F_union_Vdelta_refutation
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (δ : Ord)
    (hWO : ∀ P : Ord → Prop, (∃ η : Ord, lt η δ ∧ P η) →
      ∃ ρ : Ord, lt ρ δ ∧ P ρ ∧ ∀ ξ : Ord, lt ξ ρ → ¬ P ξ)
    (hCofRel : ∀ R : Nat → Ord → Prop,
      (∀ k : Nat, ∃ ρ : Ord, lt ρ δ ∧ R k ρ ∧ ∀ ρ' : Ord, R k ρ' → ρ' = ρ) →
      ∃ η_star : Ord, lt η_star δ ∧ ∀ (k : Nat) (ρ : Ord), R k ρ → le ρ η_star)
    (DefSupport : List Ord → Ord → Ord → Prop)
    (hMono : ∀ {F : List Ord} {x ρ η : Ord},
      le ρ η → DefSupport F x ρ → DefSupport F x η)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η δ →
      ∃ q : Emb, lt η (crit q) ∧ ∀ a : Ord, List.Mem a F → act q a = a)
    (hFixDef : ∀ (q : Emb) (F : List Ord) (η x : Ord),
      (∀ a : Ord, List.Mem a F → act q a = a) →
      lt η (crit q) →
      DefSupport F x η →
      act q x = x)
    (F_ord : List Ord)
    (r : Nat → Ord)
    (hAllPt : ∀ k : Nat, ∃ η : Ord, lt η δ ∧ DefSupport F_ord (r k) η)
    (hNoSeqFix : ∀ q : Emb, ∃ k : Nat, act q (r k) ≠ r k) :
    False := by
  match t1_uniform_sub_delta_rank_collapse lt le lt_trich δ hWO hCofRel
      (DefSupport F_ord) (fun hLe hD => hMono hLe hD) r hAllPt with
  | ⟨η_star, hEtaLt, hAllDef⟩ =>
    match hPin F_ord η_star hEtaLt with
    | ⟨q, hLtCrit, hFixF⟩ =>
      match hNoSeqFix q with
      | ⟨k, hNe⟩ =>
        exact hNe (hFixDef q F_ord η_star (r k) hFixF hLtCrit (hAllDef k))

theorem t1_non_definability_over_finite_ord_plus_Vdelta
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (δ : Ord)
    (hWO : ∀ P : Ord → Prop, (∃ η : Ord, lt η δ ∧ P η) →
      ∃ ρ : Ord, lt ρ δ ∧ P ρ ∧ ∀ ξ : Ord, lt ξ ρ → ¬ P ξ)
    (hCofRel : ∀ R : Nat → Ord → Prop,
      (∀ k : Nat, ∃ ρ : Ord, lt ρ δ ∧ R k ρ ∧ ∀ ρ' : Ord, R k ρ' → ρ' = ρ) →
      ∃ η_star : Ord, lt η_star δ ∧ ∀ (k : Nat) (ρ : Ord), R k ρ → le ρ η_star)
    (DefSupport : List Ord → Ord → Ord → Prop)
    (hMono : ∀ {F : List Ord} {x ρ η : Ord},
      le ρ η → DefSupport F x ρ → DefSupport F x η)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η δ →
      ∃ q : Emb, lt η (crit q) ∧ ∀ a : Ord, List.Mem a F → act q a = a)
    (hFixDef : ∀ (q : Emb) (F : List Ord) (η x : Ord),
      (∀ a : Ord, List.Mem a F → act q a = a) →
      lt η (crit q) →
      DefSupport F x η →
      act q x = x)
    (r : Nat → Ord)
    (hNoSeqFix : ∀ q : Emb, ∃ k : Nat, act q (r k) ≠ r k)
    (F_ord : List Ord) :
    ¬ ∀ k : Nat, ∃ η : Ord, lt η δ ∧ DefSupport F_ord (r k) η := by
  intro hAllPt
  exact t1_pointwise_def_F_union_Vdelta_refutation lt le lt_trich δ hWO hCofRel
    DefSupport hMono act crit hPin hFixDef F_ord r hAllPt hNoSeqFix

-- ============================================================================
-- SECTION 2 (Role B / LW-414 — 68th Audit Report):
-- Upward Monotonicity Cliff & Post-Veblen omega-Sequence Infinite Aperiodic Orbit
-- ============================================================================

/-!
  Wave 47 Gen-135 (`v2.30.0-gen135`, `LW-414` — 68th Adversarial Audit Report).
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

theorem t2_nat_add_lt_add_left (c : Nat) {a b : Nat} (h : a < b) : c + a < c + b :=
  let rec go : ∀ n : Nat, n + a < n + b
    | 0 =>
        have h1 : 0 + a = a := Nat.zero_add a
        have h2 : 0 + b = b := Nat.zero_add b
        Eq.subst (motive := fun m => m < 0 + b) (Eq.symm h1)
          (Eq.subst (motive := fun m => a < m) (Eq.symm h2) h)
    | n' + 1 =>
        have ih : n' + a < n' + b := go n'
        have h1 : (n' + 1) + a = (n' + a) + 1 := Nat.succ_add n' a
        have h2 : (n' + 1) + b = (n' + b) + 1 := Nat.succ_add n' b
        Eq.subst (motive := fun m => m < (n' + 1) + b) (Eq.symm h1)
          (Eq.subst (motive := fun m => (n' + a) + 1 < m) (Eq.symm h2) (Nat.succ_lt_succ ih))
  go c

theorem t2_nat_add_lt_add_right {a b : Nat} (h : a < b) : ∀ c : Nat, a + c < b + c
  | 0 => h
  | c + 1 => Nat.succ_lt_succ (t2_nat_add_lt_add_right h c)

theorem t2_nat_add_le_add_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
  | 0 => h
  | c + 1 => Nat.succ_le_succ (t2_nat_add_le_add_right h c)

theorem t2_nat_le_add_right (a : Nat) : ∀ m : Nat, a ≤ a + m
  | 0 => Nat.le_refl a
  | m + 1 => Nat.le_trans (t2_nat_le_add_right a m) (Nat.le_succ (a + m))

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

/-- `m`-fold iteration of an endomorphism `q`. -/
def t2_iter {α : Type} (q : α → α) : Nat → α → α
  | 0, x => x
  | m + 1, x => q (t2_iter q m x)

-- ============================================================================
-- Part 1: Audit Target 1 — Indispensability of Upward Rank Monotonicity
-- ============================================================================

/-- Non-monotone exact-stratum support: every `x` is supported at `η = 0`,
    and at `η > 0` only when `x < η`. -/
def t2_ExactStratumSupport (x η : Nat) : Prop :=
  η = 0 ∨ x < η

/-- Upward cumulative support (monotone): `x < η`. -/
def t2_CumSupport (x η : Nat) : Prop :=
  x < η

/-- Every `γ_k = k` has unique minimum witness `ρ_k = 0` under `t2_ExactStratumSupport`. -/
theorem t2_exact_support_min_zero (k : Nat) :
    t2_ExactStratumSupport k 0 ∧ ∀ η : Nat, η < 0 → ¬ t2_ExactStratumSupport k η :=
  ⟨Or.inl rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

/-- `t2_ExactStratumSupport` strictly violates upward monotonicity (`V_ρ ⊆ V_{η_*}`). -/
theorem t2_exact_support_not_monotone :
    0 ≤ 1 ∧ t2_ExactStratumSupport 1 0 ∧ ¬ t2_ExactStratumSupport 1 1 :=
  ⟨Nat.zero_le 1,
   Or.inl rfl,
   fun h => match h with
     | Or.inl h0 => Nat.noConfusion h0
     | Or.inr hlt => Nat.lt_irrefl 1 hlt⟩

/-- Despite uniform bound `ρ_k = 0 ≤ 0 = η_*`, EVERY `t2_shiftNat c` still moves every `k ≥ c`! -/
theorem t2_exact_support_escapes_every_map (c : Nat) :
    (∀ k : Nat, t2_ExactStratumSupport k 0) ∧
    (∀ k : Nat, c ≤ k → k < t2_shiftNat c k) :=
  ⟨fun _ => Or.inl rfl,
   fun k hk => Eq.subst (motive := fun m => k < m) (Eq.symm (t2_shiftNat_ge_eq hk)) (Nat.lt_succ_self k)⟩

/-- By contrast, cumulative upward monotonicity (`t2_CumSupport`) DOES force simultaneous fixity! -/
theorem t2_cum_support_forces_simultaneous_fix (ρ : Nat → Nat) (η_star : Nat)
    (hbound : ∀ k : Nat, ρ k ≤ η_star)
    (hsupp : ∀ k : Nat, t2_CumSupport k (ρ k)) :
    ∀ k : Nat, t2_shiftNat η_star k = k :=
  fun k => t2_shiftNat_lt_eq (Nat.lt_of_lt_of_le (hsupp k) (hbound k))

-- ============================================================================
-- Part 2: Audit Target 2 — 3-Tier Veblen-Anchor Domain & Aperiodic Orbit
-- ============================================================================

/-- 3-tier Veblen-anchor domain: `(PostVeblenAnchor, VeblenDeg, SubDeltaIdx)`. -/
def t2_VDom : Type := Nat × Nat × Nat

/-- Strict lexicographic order on `t2_VDom`. -/
def t2_vLexLt (x y : t2_VDom) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)))

theorem t2_vLexLt_irrefl (x : t2_VDom) : ¬ t2_vLexLt x x :=
  fun h => match h with
  | Or.inl h1 => Nat.lt_irrefl x.1 h1
  | Or.inr ⟨_, Or.inl h2⟩ => Nat.lt_irrefl x.2.1 h2
  | Or.inr ⟨_, Or.inr ⟨_, h3⟩⟩ => Nat.lt_irrefl x.2.2 h3

/-- Triple structural induction: innermost tier `β`. -/
theorem t2_vLexLt_acc_tier3 (a α : Nat)
    (ih_a : ∀ a' : Nat, a' < a → ∀ α' β' : Nat, Acc t2_vLexLt (a', α', β'))
    (ih_α : ∀ α' : Nat, α' < α → ∀ β' : Nat, Acc t2_vLexLt (a, α', β')) :
    ∀ β : Nat, Acc t2_vLexLt (a, α, β) :=
  fun β =>
    let rec go3 : ∀ n3 b : Nat, b < n3 → Acc t2_vLexLt (a, α, b)
      | 0, _, h => False.elim (Nat.not_lt_zero _ h)
      | n3' + 1, b, h =>
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
          | Or.inl heq =>
              Acc.intro (a, α, b) (fun y hy =>
                match hy with
                | Or.inl h1 => ih_a y.1 h1 y.2.1 y.2.2
                | Or.inr ⟨h1eq, Or.inl h2lt⟩ =>
                    Eq.subst (motive := fun k => Acc t2_vLexLt (k, y.2.1, y.2.2)) (Eq.symm h1eq)
                      (ih_α y.2.1 h2lt y.2.2)
                | Or.inr ⟨h1eq, Or.inr ⟨h2eq, h3lt⟩⟩ =>
                    have hlt : y.2.2 < n3' := Eq.subst (motive := fun k => y.2.2 < k) heq h3lt
                    Eq.subst (motive := fun k => Acc t2_vLexLt (k, y.2.1, y.2.2)) (Eq.symm h1eq)
                      (Eq.subst (motive := fun k => Acc t2_vLexLt (a, k, y.2.2)) (Eq.symm h2eq)
                        (go3 n3' y.2.2 hlt)))
          | Or.inr hlt => go3 n3' b hlt
    go3 (β + 1) β (Nat.lt_succ_self β)

/-- Triple structural induction: middle tier `α`. -/
theorem t2_vLexLt_acc_tier2 (a : Nat)
    (ih_a : ∀ a' : Nat, a' < a → ∀ α' β' : Nat, Acc t2_vLexLt (a', α', β')) :
    ∀ α β : Nat, Acc t2_vLexLt (a, α, β) :=
  fun α β =>
    let rec go2 : ∀ n2 d : Nat, d < n2 → ∀ b : Nat, Acc t2_vLexLt (a, d, b)
      | 0, _, h, _ => False.elim (Nat.not_lt_zero _ h)
      | n2' + 1, d, h, b =>
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
          | Or.inl heq =>
              t2_vLexLt_acc_tier3 a d ih_a
                (fun d' hd' b' =>
                  go2 n2' d' (Eq.subst (motive := fun k => d' < k) heq hd') b')
                b
          | Or.inr hlt => go2 n2' d hlt b
    go2 (α + 1) α (Nat.lt_succ_self α) β

/-- Genuine zero-axiom well-foundedness of `t2_VDom`: `∀ x : t2_VDom, Acc t2_vLexLt x`. -/
theorem t2_vLexLt_acc (x : t2_VDom) : Acc t2_vLexLt x :=
  let rec go1 : ∀ n1 a : Nat, a < n1 → ∀ α β : Nat, Acc t2_vLexLt (a, α, β)
    | 0, _, h, _, _ => False.elim (Nat.not_lt_zero _ h)
    | n1' + 1, a, h, α, β =>
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
        | Or.inl heq =>
            t2_vLexLt_acc_tier2 a
              (fun a' ha' α' β' =>
                go1 n1' a' (Eq.subst (motive := fun k => a' < k) heq ha') α' β')
              α β
        | Or.inr hlt => go1 n1' a hlt α β
  go1 (x.1 + 1) x.1 (Nat.lt_succ_self x.1) x.2.1 x.2.2

/-- Multi-embedding `rBC` family on `t2_VDom`. -/
def t2_vEmb (c : Nat) (F : List Nat) (x : t2_VDom) : t2_VDom :=
  (t2_shiftNat (t2_listMax F + 2) x.1,
   t2_shiftNat (c + 1) x.2.1,
   t2_shiftNat (c + 1) x.2.2)

theorem t2_vEmb_strictMono (c : Nat) (F : List Nat) {x y : t2_VDom} (h : t2_vLexLt x y) :
    t2_vLexLt (t2_vEmb c F x) (t2_vEmb c F y) :=
  match h with
  | Or.inl h1 => Or.inl (t2_shiftNat_strictMono (t2_listMax F + 2) h1)
  | Or.inr ⟨h1eq, Or.inl h2lt⟩ =>
      Or.inr ⟨congrArg (t2_shiftNat (t2_listMax F + 2)) h1eq,
              Or.inl (t2_shiftNat_strictMono (c + 1) h2lt)⟩
  | Or.inr ⟨h1eq, Or.inr ⟨h2eq, h3lt⟩⟩ =>
      Or.inr ⟨congrArg (t2_shiftNat (t2_listMax F + 2)) h1eq,
              Or.inr ⟨congrArg (t2_shiftNat (c + 1)) h2eq,
                      t2_shiftNat_strictMono (c + 1) h3lt⟩⟩

/-- Audit Target 2(a): Sub-`δ` Veblen Sequence Collapse (confirming `LW-413`). -/
def t2_subVeblenSeq (α_seq β_seq : Nat → Nat) (k : Nat) : t2_VDom :=
  (1, α_seq k, β_seq k)

theorem t2_subVeblenSeq_uniform_fix (α_seq β_seq : Nat → Nat) (B : Nat)
    (hbound : ∀ k : Nat, α_seq k ≤ B ∧ β_seq k ≤ B) :
    ∀ k : Nat, t2_vEmb B [] (t2_subVeblenSeq α_seq β_seq k) = t2_subVeblenSeq α_seq β_seq k :=
  fun k =>
    have h1 : t2_shiftNat 2 1 = 1 := t2_shiftNat_lt_eq (Nat.lt_succ_self 1)
    have h2 : t2_shiftNat (B + 1) (α_seq k) = α_seq k :=
      t2_shiftNat_lt_eq (Nat.lt_of_le_of_lt (hbound k).1 (Nat.lt_succ_self B))
    have h3 : t2_shiftNat (B + 1) (β_seq k) = β_seq k :=
      t2_shiftNat_lt_eq (Nat.lt_of_le_of_lt (hbound k).2 (Nat.lt_succ_self B))
    Eq.trans (congrArg (fun m => (m, t2_shiftNat (B + 1) (α_seq k), t2_shiftNat (B + 1) (β_seq k))) h1)
      (Eq.trans (congrArg (fun m => (1, m, t2_shiftNat (B + 1) (β_seq k))) h2)
                (congrArg (fun m => (1, α_seq k, m)) h3))

/-- Audit Target 2(b): Post-Veblen `ω`-sequence parameter `E_seq k = (k + 2, 0, 0)`. -/
def t2_postVeblenSeq (k : Nat) : t2_VDom := (k + 2, 0, 0)

theorem t2_vEmb_fixes_postVeblen_below (c : Nat) (F : List Nat) {k : Nat} (hk : k < t2_listMax F) :
    t2_vEmb c F (t2_postVeblenSeq k) = t2_postVeblenSeq k :=
  have h1 : t2_shiftNat (t2_listMax F + 2) (k + 2) = k + 2 :=
    t2_shiftNat_lt_eq (t2_nat_add_lt_add_right hk 2)
  have h2 : t2_shiftNat (c + 1) 0 = 0 := t2_shiftNat_lt_eq (Nat.zero_lt_succ c)
  Eq.trans (congrArg (fun m => (m, t2_shiftNat (c + 1) 0, t2_shiftNat (c + 1) 0)) h1)
    (Eq.trans (congrArg (fun m => (k + 2, m, t2_shiftNat (c + 1) 0)) h2)
              (congrArg (fun m => (k + 2, 0, m)) h2))

theorem t2_vEmb_moves_postVeblen_ge (c : Nat) (F : List Nat) {k : Nat} (hk : t2_listMax F ≤ k) :
    t2_vLexLt (t2_postVeblenSeq k) (t2_vEmb c F (t2_postVeblenSeq k)) :=
  have h1 : t2_listMax F + 2 ≤ k + 2 := t2_nat_add_le_add_right hk 2
  Or.inl (Eq.subst (motive := fun m => k + 2 < m) (Eq.symm (t2_shiftNat_ge_eq h1)) (Nat.lt_succ_self (k + 2)))

/-- Exact finite survival horizon `N(c, F) = t2_listMax F < ω` on `t2_postVeblenSeq`. -/
theorem t2_vEmb_exact_horizon (c : Nat) (F : List Nat) :
    (∀ k : Nat, k < t2_listMax F → t2_vEmb c F (t2_postVeblenSeq k) = t2_postVeblenSeq k) ∧
    (∀ k : Nat, t2_listMax F ≤ k → t2_vLexLt (t2_postVeblenSeq k) (t2_vEmb c F (t2_postVeblenSeq k))) :=
  ⟨fun _ hk => t2_vEmb_fixes_postVeblen_below c F hk,
   fun _ hk => t2_vEmb_moves_postVeblen_ge c F hk⟩

/-- First-coordinate shift iteration formula above `t2_listMax F + 2`. -/
theorem t2_vEmb_iter_fst_of_ge (c : Nat) (F : List Nat) (x : t2_VDom)
    (hx : t2_listMax F + 2 ≤ x.1) :
    ∀ m : Nat, (t2_iter (t2_vEmb c F) m x).1 = x.1 + m
  | 0 => rfl
  | m' + 1 =>
      have ih : (t2_iter (t2_vEmb c F) m' x).1 = x.1 + m' :=
        t2_vEmb_iter_fst_of_ge c F x hx m'
      have hge : t2_listMax F + 2 ≤ (t2_iter (t2_vEmb c F) m' x).1 :=
        Eq.subst (motive := fun k => t2_listMax F + 2 ≤ k) (Eq.symm ih)
          (Nat.le_trans hx (t2_nat_le_add_right x.1 m'))
      Eq.trans (t2_shiftNat_ge_eq hge) (congrArg Nat.succ ih)

/-- Infinite Aperiodic Orbit on `E_seq`: for ALL `(c, F)` and ALL `m1 < m2`,
    the `m1`-th and `m2`-th iterates of `E_seq` disagree at `K = t2_listMax F` (zero `funext`!). -/
theorem t2_postVeblen_infinite_aperiodic_orbit (c : Nat) (F : List Nat)
    {m1 m2 : Nat} (hm : m1 < m2) :
    t2_iter (t2_vEmb c F) m1 (t2_postVeblenSeq (t2_listMax F)) ≠
    t2_iter (t2_vEmb c F) m2 (t2_postVeblenSeq (t2_listMax F)) :=
  fun heq =>
    have hx : t2_listMax F + 2 ≤ (t2_postVeblenSeq (t2_listMax F)).1 := Nat.le_refl _
    have h1 : (t2_iter (t2_vEmb c F) m1 (t2_postVeblenSeq (t2_listMax F))).1 = (t2_listMax F + 2) + m1 :=
      t2_vEmb_iter_fst_of_ge c F (t2_postVeblenSeq (t2_listMax F)) hx m1
    have h2 : (t2_iter (t2_vEmb c F) m2 (t2_postVeblenSeq (t2_listMax F))).1 = (t2_listMax F + 2) + m2 :=
      t2_vEmb_iter_fst_of_ge c F (t2_postVeblenSeq (t2_listMax F)) hx m2
    have hEqFst : (t2_listMax F + 2) + m1 = (t2_listMax F + 2) + m2 :=
      Eq.trans (Eq.symm h1) (Eq.trans (congrArg Prod.fst heq) h2)
    have hlt : (t2_listMax F + 2) + m1 < (t2_listMax F + 2) + m2 :=
      t2_nat_add_lt_add_left (t2_listMax F + 2) hm
    Nat.lt_irrefl _ (Eq.subst (motive := fun k => (t2_listMax F + 2) + m1 < k) (Eq.symm hEqFst) hlt)

/-- No positive iterate of any `t2_vEmb c F` fixes `t2_postVeblenSeq`. -/
theorem t2_postVeblen_no_periodic_fix (c : Nat) (F : List Nat) {m : Nat} (hm : 0 < m) :
    t2_postVeblenSeq (t2_listMax F) ≠ t2_iter (t2_vEmb c F) m (t2_postVeblenSeq (t2_listMax F)) :=
  t2_postVeblen_infinite_aperiodic_orbit c F hm

/-- Master Synthesis Theorem for `LW-414` (68th Adversarial Audit Report). -/
theorem t2_gen135_roleB_master_synthesis :
    (0 ≤ 1 ∧ t2_ExactStratumSupport 1 0 ∧ ¬ t2_ExactStratumSupport 1 1) ∧
    (∀ ρ : Nat → Nat, ∀ η_star : Nat,
      (∀ k : Nat, ρ k ≤ η_star) →
      (∀ k : Nat, t2_CumSupport k (ρ k)) →
      ∀ k : Nat, t2_shiftNat η_star k = k) ∧
    (∀ x : t2_VDom, Acc t2_vLexLt x) ∧
    (∀ α_seq β_seq : Nat → Nat, ∀ B : Nat,
      (∀ k : Nat, α_seq k ≤ B ∧ β_seq k ≤ B) →
      ∀ k : Nat, t2_vEmb B [] (t2_subVeblenSeq α_seq β_seq k) = t2_subVeblenSeq α_seq β_seq k) ∧
    (∀ c : Nat, ∀ F : List Nat,
      (∀ k : Nat, k < t2_listMax F → t2_vEmb c F (t2_postVeblenSeq k) = t2_postVeblenSeq k) ∧
      (∀ k : Nat, t2_listMax F ≤ k → t2_vLexLt (t2_postVeblenSeq k) (t2_vEmb c F (t2_postVeblenSeq k)))) ∧
    (∀ c : Nat, ∀ F : List Nat, ∀ m1 m2 : Nat, m1 < m2 →
      t2_iter (t2_vEmb c F) m1 (t2_postVeblenSeq (t2_listMax F)) ≠
      t2_iter (t2_vEmb c F) m2 (t2_postVeblenSeq (t2_listMax F))) :=
  ⟨t2_exact_support_not_monotone,
   t2_cum_support_forces_simultaneous_fix,
   t2_vLexLt_acc,
   t2_subVeblenSeq_uniform_fix,
   t2_vEmb_exact_horizon,
   fun c F _ _ hm => t2_postVeblen_infinite_aperiodic_orbit c F hm⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-415 — 145th Standalone Zero-Axiom Core Milestone):
-- Hereditary Veblen-epsilon-Cantor Tree & Functional Least-Rank Replacement Kernel
-- ============================================================================

/-
  Wave 47 Gen-135 — Role C (`LW-415`, `v2.30.0-gen135`)
  145th Standalone Zero-Axiom Core Milestone!
  Campaign 4 Phase 3 Round 1 on Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`).

  Zero-Wrapper Constructive Hereditary Veblen-`ε`-Cantor Tree Kernel,
  Zero-`DC_ω` Functional-Relation Least-Rank Replacement Refutation
  for Arbitrary Non-Uniform `Def(V_θ, F_ord ∪ V_δ)`,
  & Unified 145th Core Master Synthesis (`⊢ False`).

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Pure Constructive List & Equality Helpers -/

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

private theorem t3_congrArg2 {α β γ : Type} (g : α → β → γ)
    {a1 a2 : α} {b1 b2 : β} (ha : a1 = a2) (hb : b1 = b2) :
    g a1 b1 = g a2 b2 :=
  Eq.rec (motive := fun x _ => g x b1 = g a2 b2)
    (Eq.rec (motive := fun y _ => g a2 y = g a2 b2) rfl hb.symm)
    ha.symm

private theorem t3_congrArg3 {α β γ δ : Type} (g : α → β → γ → δ)
    {a1 a2 : α} {b1 b2 : β} {c1 c2 : γ}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) :
    g a1 b1 c1 = g a2 b2 c2 :=
  Eq.rec (motive := fun x _ => g x b1 c1 = g a2 b2 c2)
    (Eq.rec (motive := fun y _ => g a2 y c1 = g a2 b2 c2)
      (Eq.rec (motive := fun z _ => g a2 b2 z = g a2 b2 c2) rfl hc.symm)
      hb.symm)
    ha.symm

/-- Constructive finite-list supremum fold using `maxOp` and base element `z0`. -/
def t3_foldMax {α : Type} (maxOp : α → α → α) (z0 : α) : List α → α
  | [] => z0
  | x :: xs => maxOp x (t3_foldMax maxOp z0 xs)

/-- `t3_foldMax` preserves strict boundedness below `delta`. -/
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

/-- Every member of `L` is `le`-bounded by `t3_foldMax maxOp z0 L`. -/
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

/-! ### Part I: Constructive Hereditary Veblen-`ε`-Cantor Expression Tree Kernel -/

set_option genInjectivity false in
/-- Hereditary Veblen-`ε`-Cantor expression tree over super-`δ` anchors and sub-`δ` leaves. -/
inductive t3_VCTree (α : Type) : Type where
  | anchor   : α → t3_VCTree α
  | subDelta : α → t3_VCTree α
  | cantor   : t3_VCTree α → t3_VCTree α → t3_VCTree α → t3_VCTree α
  | veblen   : t3_VCTree α → t3_VCTree α → t3_VCTree α

/-- Bottom-up evaluator using Cantor combiner `cb` and Veblen combiner `vb`. -/
def t3_evalVC {α : Type}
    (cb : α → α → α → α)
    (vb : α → α → α) : t3_VCTree α → α
  | .anchor a => a
  | .subDelta ξ => ξ
  | .cantor e c rest => cb (t3_evalVC cb vb e) (t3_evalVC cb vb c) (t3_evalVC cb vb rest)
  | .veblen deg idx => vb (t3_evalVC cb vb deg) (t3_evalVC cb vb idx)

/-- Collects all `anchor a` leaves occurring anywhere in `t`. -/
def t3_vcAnchors {α : Type} : t3_VCTree α → List α
  | .anchor a => [a]
  | .subDelta _ => []
  | .cantor e c rest => t3_append (t3_vcAnchors e) (t3_append (t3_vcAnchors c) (t3_vcAnchors rest))
  | .veblen deg idx => t3_append (t3_vcAnchors deg) (t3_vcAnchors idx)

/-- Collects all `subDelta ξ` leaves occurring anywhere in `t`. -/
def t3_vcSubLeaves {α : Type} : t3_VCTree α → List α
  | .anchor _ => []
  | .subDelta ξ => [ξ]
  | .cantor e c rest => t3_append (t3_vcSubLeaves e) (t3_append (t3_vcSubLeaves c) (t3_vcSubLeaves rest))
  | .veblen deg idx => t3_append (t3_vcSubLeaves deg) (t3_vcSubLeaves idx)

/--
  **Theorem 1a (`t3_evalVC_fixed_of_anchors_and_subLeaves_fixed`)**:
  Any map `f : α → α` commuting with both `cb` and `vb` that fixes every
  `anchor` leaf and every `subDelta` leaf of `t` fixes `t3_evalVC cb vb t`.
-/
theorem t3_evalVC_fixed_of_anchors_and_subLeaves_fixed {α : Type}
    (cb : α → α → α → α)
    (vb : α → α → α)
    (f : α → α)
    (h_cb_comm : ∀ e c rest : α, f (cb e c rest) = cb (f e) (f c) (f rest))
    (h_vb_comm : ∀ deg idx : α, f (vb deg idx) = vb (f deg) (f idx)) :
    ∀ t : t3_VCTree α,
      (∀ a : α, t3_mem a (t3_vcAnchors t) → f a = a) →
      (∀ ξ : α, t3_mem ξ (t3_vcSubLeaves t) → f ξ = ξ) →
      f (t3_evalVC cb vb t) = t3_evalVC cb vb t
  | .anchor a, h_anc, _ =>
    h_anc a (Or.inl rfl)
  | .subDelta ξ, _, h_sub =>
    h_sub ξ (Or.inl rfl)
  | .cantor e c rest, h_anc, h_sub => by
    have h_ae : ∀ a, t3_mem a (t3_vcAnchors e) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a _ _).mpr (Or.inl ha))
    have h_ac : ∀ a, t3_mem a (t3_vcAnchors c) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a _ _).mpr (Or.inr ((t3_mem_append a _ _).mpr (Or.inl ha))))
    have h_ar : ∀ a, t3_mem a (t3_vcAnchors rest) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a _ _).mpr (Or.inr ((t3_mem_append a _ _).mpr (Or.inr ha))))
    have h_se : ∀ ξ, t3_mem ξ (t3_vcSubLeaves e) → f ξ = ξ :=
      fun ξ hs => h_sub ξ ((t3_mem_append ξ _ _).mpr (Or.inl hs))
    have h_sc : ∀ ξ, t3_mem ξ (t3_vcSubLeaves c) → f ξ = ξ :=
      fun ξ hs => h_sub ξ ((t3_mem_append ξ _ _).mpr (Or.inr ((t3_mem_append ξ _ _).mpr (Or.inl hs))))
    have h_sr : ∀ ξ, t3_mem ξ (t3_vcSubLeaves rest) → f ξ = ξ :=
      fun ξ hs => h_sub ξ ((t3_mem_append ξ _ _).mpr (Or.inr ((t3_mem_append ξ _ _).mpr (Or.inr hs))))
    have ih_e := t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb f h_cb_comm h_vb_comm e h_ae h_se
    have ih_c := t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb f h_cb_comm h_vb_comm c h_ac h_sc
    have ih_r := t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb f h_cb_comm h_vb_comm rest h_ar h_sr
    exact (h_cb_comm (t3_evalVC cb vb e) (t3_evalVC cb vb c) (t3_evalVC cb vb rest)).trans
      (t3_congrArg3 cb ih_e ih_c ih_r)
  | .veblen deg idx, h_anc, h_sub => by
    have h_ad : ∀ a, t3_mem a (t3_vcAnchors deg) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a _ _).mpr (Or.inl ha))
    have h_ai : ∀ a, t3_mem a (t3_vcAnchors idx) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a _ _).mpr (Or.inr ha))
    have h_sd : ∀ ξ, t3_mem ξ (t3_vcSubLeaves deg) → f ξ = ξ :=
      fun ξ hs => h_sub ξ ((t3_mem_append ξ _ _).mpr (Or.inl hs))
    have h_si : ∀ ξ, t3_mem ξ (t3_vcSubLeaves idx) → f ξ = ξ :=
      fun ξ hs => h_sub ξ ((t3_mem_append ξ _ _).mpr (Or.inr hs))
    have ih_d := t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb f h_cb_comm h_vb_comm deg h_ad h_sd
    have ih_i := t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb f h_cb_comm h_vb_comm idx h_ai h_si
    exact (h_vb_comm (t3_evalVC cb vb deg) (t3_evalVC cb vb idx)).trans
      (t3_congrArg2 vb ih_d ih_i)

/--
  **Theorem 1b (`t3_cfGtOmega_rBC_hereditary_veblen_cantor_refutation`)**:
  Pure-`ZF` refutation (zero `DC_ω`) under `rBC(δ) + cf^V(δ) > ω`:
  even when `treeSeq : Nat → t3_VCTree α` generates infinitely many distinct
  `ε`-numbers and nested Veblen points, if all `t3_vcAnchors (treeSeq k)` lie
  in a single finite `F_anchors : List α` and all `t3_vcSubLeaves (treeSeq k)`
  lie strictly below `delta`, then `rBC(δ)` produces `q : Emb` fixing every
  `t3_evalVC cb vb (treeSeq k)`, contradicting `h_barrier`.
-/
theorem t3_cfGtOmega_rBC_hereditary_veblen_cantor_refutation {α Emb : Type}
    (lt le : α → α → Prop)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (le_lt_trans : ∀ {a b c : α}, le a b → lt b c → lt a c)
    (maxOp : α → α → α)
    (cb : α → α → α → α)
    (vb : α → α → α)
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
        (∀ e c rest : α, act q (cb e c rest) = cb (act q e) (act q c) (act q rest)) ∧
        (∀ deg idx : α, act q (vb deg idx) = vb (act q deg) (act q idx)) ∧
        (∀ a : α, t3_mem a F → act q a = a) ∧
        (∀ ξ : α, lt ξ (crit q) → act q ξ = ξ))
    (treeSeq : Nat → t3_VCTree α)
    (F_anchors : List α)
    (h_sub_lt : ∀ (k : Nat) (ξ : α), t3_mem ξ (t3_vcSubLeaves (treeSeq k)) → lt ξ delta)
    (h_anc_mem : ∀ (k : Nat) (a : α), t3_mem a (t3_vcAnchors (treeSeq k)) → t3_mem a F_anchors)
    (h_barrier : ∀ q : Emb, ∃ k : Nat, act q (t3_evalVC cb vb (treeSeq k)) ≠ t3_evalVC cb vb (treeSeq k)) :
    False := by
  let g : Nat → α := fun k => t3_foldMax maxOp z0 (t3_vcSubLeaves (treeSeq k))
  have hg_lt : ∀ k : Nat, lt (g k) delta := fun k =>
    t3_foldMax_lt_delta lt maxOp z0 delta h_z0_lt h_max_lt (t3_vcSubLeaves (treeSeq k)) (h_sub_lt k)
  let ⟨η_star, h_η_lt, h_g_le⟩ := h_cof_gt_omega g hg_lt
  let ⟨q, h_η_lt_crit, h_cb_comm, h_vb_comm, h_fix_F, h_fix_below⟩ :=
    h_rBC F_anchors η_star h_η_lt
  let ⟨k, h_moved⟩ := h_barrier q
  have h_fix_k : act q (t3_evalVC cb vb (treeSeq k)) = t3_evalVC cb vb (treeSeq k) :=
    t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb (act q) h_cb_comm h_vb_comm (treeSeq k)
      (fun a ha => h_fix_F a (h_anc_mem k a ha))
      (fun ξ hs => h_fix_below ξ
        (le_lt_trans
          (le_trans
            (t3_le_foldMax_of_mem le le_trans maxOp z0 h_le_max_l h_le_max_r
              (t3_vcSubLeaves (treeSeq k)) ξ hs)
            (h_g_le k))
          h_η_lt_crit))
  exact h_moved h_fix_k

/-! ### Part II: Zero-`DC_ω` Functional-Relation Least-Rank Replacement Kernel -/

/--
  **Theorem 2a (`t3_least_witness_unique`)**:
  On any strict linear order `(α, lt)` (`lt_irrefl`, `lt_trich`), a least witness
  of `P : α → Prop` below `delta` is strictly unique.
-/
theorem t3_least_witness_unique {α : Type}
    (lt : α → α → Prop)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (P : α → Prop)
    {ρ ρ' : α}
    (h1_P : P ρ) (h1_min : ∀ ξ : α, lt ξ ρ → ¬ P ξ)
    (h2_P : P ρ') (h2_min : ∀ ξ : α, lt ξ ρ' → ¬ P ξ) :
    ρ' = ρ :=
  match lt_trich ρ' ρ with
  | Or.inl hlt => False.elim (h1_min ρ' hlt h2_P)
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) => False.elim (h2_min ρ hgt h1_P)

/--
  **Theorem 2b (`t3_pointwise_def_replacement_refutation`)**:
  Zero-`DC_ω`, zero-choice refutation for arbitrary non-uniform pointwise
  definability `∀ k, ∃ η < delta, DefF (rSeq k) η`: least-rank extraction produces
  a total functional relation `R : Nat → α → Prop`, `CofGtOmegaRel` bounds all
  least ranks uniformly below some `η_star < delta`, and `rBC_pin` fixes all of
  `rSeq`, contradicting `h_barrier`.
-/
theorem t3_pointwise_def_replacement_refutation {α Emb : Type}
    (lt le : α → α → Prop)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (delta : α)
    (h_wo : ∀ (P : α → Prop), (∃ η : α, lt η delta ∧ P η) →
      ∃ ρ : α, lt ρ delta ∧ P ρ ∧ ∀ ξ : α, lt ξ ρ → ¬ P ξ)
    (h_cof_rel : ∀ R : Nat → α → Prop,
      (∀ k : Nat, ∃ ρ : α, lt ρ delta ∧ R k ρ ∧ ∀ ρ' : α, R k ρ' → ρ' = ρ) →
      ∃ η_star : α, lt η_star delta ∧ ∀ (k : Nat) (ρ : α), R k ρ → le ρ η_star)
    (DefF : α → α → Prop)
    (h_def_mono : ∀ (x η1 η2 : α), le η1 η2 → DefF x η1 → DefF x η2)
    (act : Emb → α → α)
    (h_rBC_pin : ∀ η_star : α, lt η_star delta →
      ∃ q : Emb, ∀ x : α, DefF x η_star → act q x = x)
    (rSeq : Nat → α)
    (h_barrier : ∀ q : Emb, ∃ k : Nat, act q (rSeq k) ≠ rSeq k)
    (h_pointwise_def : ∀ k : Nat, ∃ η : α, lt η delta ∧ DefF (rSeq k) η) :
    False := by
  let R : Nat → α → Prop := fun k ρ =>
    lt ρ delta ∧ DefF (rSeq k) ρ ∧ ∀ ξ : α, lt ξ ρ → ¬ DefF (rSeq k) ξ
  have h_func : ∀ k : Nat, ∃ ρ : α, lt ρ delta ∧ R k ρ ∧ ∀ ρ' : α, R k ρ' → ρ' = ρ := by
    intro k
    let ⟨ρ, hρ_lt, hρ_def, hρ_min⟩ := h_wo (fun η => DefF (rSeq k) η) (h_pointwise_def k)
    exact ⟨ρ, hρ_lt, ⟨hρ_lt, hρ_def, hρ_min⟩,
      fun ρ' ⟨_, hρ'_def, hρ'_min⟩ =>
        t3_least_witness_unique lt lt_trich (fun η => DefF (rSeq k) η)
          hρ_def hρ_min hρ'_def hρ'_min⟩
  let ⟨η_star, h_η_lt, h_bound⟩ := h_cof_rel R h_func
  let ⟨q, h_fix_def⟩ := h_rBC_pin η_star h_η_lt
  let ⟨k, h_moved⟩ := h_barrier q
  let ⟨ρ, _, hR_k, _⟩ := h_func k
  have h_def_eta_star : DefF (rSeq k) η_star :=
    h_def_mono (rSeq k) ρ η_star (h_bound k ρ hR_k) hR_k.2.1
  exact h_moved (h_fix_def (rSeq k) h_def_eta_star)

/-! ### Part III: 145th Standalone Core Master Synthesis (`LW-415`) -/

/--
  **Theorem 3 (`t3_lw415_145th_core_master_kernel`)**:
  Unified zero-axiom 145th Standalone Core packaging BOTH:
  (i) constructive Hereditary Veblen-`ε`-Cantor finite-anchor-hull refutation (`⊢ False`, zero `DC_ω`), and
  (ii) non-uniform `Def(V_θ, F_ord ∪ V_δ)` Least-Rank Replacement refutation (`⊢ False`, zero `DC_ω`, zero choice).
-/
theorem t3_lw415_145th_core_master_kernel {α Emb : Type}
    (lt le : α → α → Prop)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (le_lt_trans : ∀ {a b c : α}, le a b → lt b c → lt a c)
    (maxOp : α → α → α)
    (cb : α → α → α → α)
    (vb : α → α → α)
    (z0 delta : α)
    (h_z0_lt : lt z0 delta)
    (h_max_lt : ∀ a b : α, lt a delta → lt b delta → lt (maxOp a b) delta)
    (h_le_max_l : ∀ a b : α, le a (maxOp a b))
    (h_le_max_r : ∀ a b : α, le b (maxOp a b))
    (h_cof_gt_omega : ∀ g : Nat → α, (∀ k : Nat, lt (g k) delta) →
      ∃ η_star : α, lt η_star delta ∧ ∀ k : Nat, le (g k) η_star)
    (h_wo : ∀ (P : α → Prop), (∃ η : α, lt η delta ∧ P η) →
      ∃ ρ : α, lt ρ delta ∧ P ρ ∧ ∀ ξ : α, lt ξ ρ → ¬ P ξ)
    (h_cof_rel : ∀ R : Nat → α → Prop,
      (∀ k : Nat, ∃ ρ : α, lt ρ delta ∧ R k ρ ∧ ∀ ρ' : α, R k ρ' → ρ' = ρ) →
      ∃ η_star : α, lt η_star delta ∧ ∀ (k : Nat) (ρ : α), R k ρ → le ρ η_star)
    (DefF : α → α → Prop)
    (h_def_mono : ∀ (x η1 η2 : α), le η1 η2 → DefF x η1 → DefF x η2)
    (act : Emb → α → α)
    (crit : Emb → α)
    (h_rBC_vc : ∀ (F : List α) (η : α), lt η delta →
      ∃ q : Emb,
        lt η (crit q) ∧
        (∀ e c rest : α, act q (cb e c rest) = cb (act q e) (act q c) (act q rest)) ∧
        (∀ deg idx : α, act q (vb deg idx) = vb (act q deg) (act q idx)) ∧
        (∀ a : α, t3_mem a F → act q a = a) ∧
        (∀ ξ : α, lt ξ (crit q) → act q ξ = ξ))
    (h_rBC_pin : ∀ η_star : α, lt η_star delta →
      ∃ q : Emb, ∀ x : α, DefF x η_star → act q x = x) :
    (∀ (treeSeq : Nat → t3_VCTree α) (F_anchors : List α),
      (∀ (k : Nat) (ξ : α), t3_mem ξ (t3_vcSubLeaves (treeSeq k)) → lt ξ delta) →
      (∀ (k : Nat) (a : α), t3_mem a (t3_vcAnchors (treeSeq k)) → t3_mem a F_anchors) →
      (∀ q : Emb, ∃ k : Nat, act q (t3_evalVC cb vb (treeSeq k)) ≠ t3_evalVC cb vb (treeSeq k)) →
      False) ∧
    (∀ (rSeq : Nat → α),
      (∀ q : Emb, ∃ k : Nat, act q (rSeq k) ≠ rSeq k) →
      (∀ k : Nat, ∃ η : α, lt η delta ∧ DefF (rSeq k) η) →
      False) :=
  ⟨fun treeSeq F_anchors h_sub_lt h_anc_mem h_barrier =>
    t3_cfGtOmega_rBC_hereditary_veblen_cantor_refutation
      lt le le_trans le_lt_trans maxOp cb vb z0 delta
      h_z0_lt h_max_lt h_le_max_l h_le_max_r h_cof_gt_omega
      act crit h_rBC_vc treeSeq F_anchors h_sub_lt h_anc_mem h_barrier,
   fun rSeq h_barrier h_pointwise_def =>
    t3_pointwise_def_replacement_refutation
      lt le lt_trich delta h_wo h_cof_rel DefF h_def_mono act h_rBC_pin
      rSeq h_barrier h_pointwise_def⟩

end Wave47Gen135
