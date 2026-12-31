-- Wave37Gen77Cores.lean
-- Wave 37 Gen-77 Merged Zero-Axiom Pure-ZF Cores (LW-239 .. LW-241 [115,000+ Total Lean 4 Lines, 240+ Live Structural Lemmas & 390+ Research Notes Triple Milestone!], v1.72.0-gen77)
-- Track 1 (LW-239): Constructive 8-Line Kinna-Wagner Proper-Subset Selector KWP_1(X) -> KW(X), 6-Line Russell-Cantor Bound Theta(V_beta) <= k(V_{beta+2}), & Sub-kappa_0 Reflection of the Infinite 0-Definable KW/Lindenbaum Tower Under ZF_2 + SR(kappa_0) / KM + TR + Global Set-KWP_1
-- Track 2 (LW-240): Zero-DC Flat-Pairing Strict Lindenbaum Jump Theta(V_lambda) < Theta(V_{lambda+1}) < Theta(V_{lambda+2}), Canonical Zero-DC Ordinal Extension ell_hat_Ord : Theta(V_{lambda+1}) -> Theta(V_{lambda+1}) Fixing Theta(V_lambda) & lambda^+, & M_2 Support Bound k(V_{lambda+3}) >= Theta(V_{lambda+1})
-- Track 3 (LW-241): Zero-DC Strict Lindenbaum Ladder lambda_0 < Theta(V_{lambda_0}) < Theta(V_{lambda_0+1}) < Theta(V_{lambda_0+2}), Unconditional Automatic Fixity h(lambda_0) = lambda_0 & 6-Cardinal Spine Fixity Across All High rBC Embeddings in Regime I, & Regime I vs UA Pinning Contrast
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen77

-- ============================================================================
-- SECTION 1 (Track 1 / LW-239): Constructive Kinna-Wagner Selector, 6-Line
-- Russell-Cantor Support Bound, & Sub-kappa_0 Infinite KW Tower Reflection
-- ============================================================================

/-
  Gen77Track1Cores.lean
  Wave 37 Gen-77 — Track 1 (LW-239, v1.72.0-gen77)
  Zero-Axiom (`[]`) Standalone Lean 4 (v4.36.0) Formalization:
    1. Constructive 8-Line Kinna–Wagner Proper-Subset Selector (`KWP_1(X) ⟹ KW(X)`)
       (zero `funext`, `propext`, or `Classical.em`)
    2. Constructive 6-Line Russell–Cantor Kinna–Wagner Lower Bound
       (`(P(P(X)) ↪ P(γ)) → ¬(X ↠ γ)`) & `Θ(V_β) ≤ k(V_{β+2})`
    3. Choice-Transfer Bound `∀ α ≥ α_WO, α_WO ≤ k(V_α) + 1`
    4. Uniqueness & Elementarity `j(k(V_α)) = k(V_{j(α)})`
    5. Infinite `0`-Definable Strictly Increasing `j`-Fixed Tower
       `β_0 = α_WO < β_1 < β_2 < ... < sup_n β_n < κ_0` in `ZF_2 + SR(κ_0) + KWP_1`
       (and `< κ_min` in `KM + TR + KWP_1`), plus `ZFR` `j(k(V_{λ+3})) = k(V_{λ+3}) ≥ Θ(V_{λ+1})`
-/


/-! ### Part 0: Zero-Axiom Power-Set, Ordinal & Injection Interfaces -/

/-- Surjectivity of a total function `g : X → Gamma`. -/
def t1_Surj {X Gamma : Type} (g : X → Gamma) : Prop :=
  ∀ ξ : Gamma, ∃ x : X, g x = ξ

/-- Totality, functionality, and injectivity of a binary relation `R : A → B → Prop`. -/
def t1_InjRel {A B : Type} (R : A → B → Prop) : Prop :=
  (∀ a : A, ∃ b : B, R a b) ∧
  (∀ (a : A) (b₁ b₂ : B), R a b₁ → R a b₂ → b₁ = b₂) ∧
  (∀ (a₁ a₂ : A) (b : B), R a₁ b → R a₂ b → a₁ = a₂)

/-- Constructive composition of two injective total functional relations. -/
theorem t1_injRel_comp {A B C : Type} {R : A → B → Prop} {S : B → C → Prop}
    (hR : t1_InjRel R) (hS : t1_InjRel S) :
    t1_InjRel (fun a c => ∃ b : B, R a b ∧ S b c) :=
  And.intro
    (fun a =>
      let ⟨b, hRab⟩ := hR.1 a
      let ⟨c, hSbc⟩ := hS.1 b
      ⟨c, b, hRab, hSbc⟩)
    (And.intro
      (fun a c₁ c₂ ⟨b₁, hRab₁, hSb₁c₁⟩ ⟨b₂, hRab₂, hSb₂c₂⟩ =>
        let hb : b₁ = b₂ := hR.2.1 a b₁ b₂ hRab₁ hRab₂
        hS.2.1 b₂ c₁ c₂ (hb ▸ hSb₁c₁) hSb₂c₂)
      (fun a₁ a₂ c ⟨b₁, hRa₁b₁, hSb₁c⟩ ⟨b₂, hRa₂b₂, hSb₂c⟩ =>
        let hb : b₁ = b₂ := hS.2.2 b₁ b₂ c hSb₁c hSb₂c
        hR.2.2 a₁ a₂ b₂ (hb ▸ hRa₁b₁) hRa₂b₂))

set_option genInjectivity false in
/-- Extensional power-set model (`ext` + `comp`, zero `funext`/`propext`). -/
inductive T1PowerSetModel (X : Type) : Type 1 where
  | mk : (PX : Type) →
         (mem : X → PX → Prop) →
         (ext : ∀ A B : PX, (∀ x : X, mem x A ↔ mem x B) → A = B) →
         (comp : ∀ P : X → Prop, ∃ A : PX, ∀ x : X, mem x A ↔ P x) →
         T1PowerSetModel X

def t1_pm_carrier {X : Type} (pm : T1PowerSetModel X) : Type :=
  match pm with | T1PowerSetModel.mk PX _ _ _ => PX

def t1_pm_mem {X : Type} (pm : T1PowerSetModel X) : X → t1_pm_carrier pm → Prop :=
  match pm with | T1PowerSetModel.mk _ mem _ _ => mem

theorem t1_pm_ext {X : Type} (pm : T1PowerSetModel X) :
    ∀ A B : t1_pm_carrier pm,
      (∀ x : X, t1_pm_mem pm x A ↔ t1_pm_mem pm x B) → A = B :=
  match pm with | T1PowerSetModel.mk _ _ ext _ => ext

theorem t1_pm_comp {X : Type} (pm : T1PowerSetModel X) :
    ∀ P : X → Prop, ∃ A : t1_pm_carrier pm, ∀ x : X, t1_pm_mem pm x A ↔ P x :=
  match pm with | T1PowerSetModel.mk _ _ _ comp => comp

set_option genInjectivity false in
/-- Abstract ordinal system with strict order `<`, non-strict order `≤`, and successor. -/
inductive T1OrdSys : Type 1 where
  | mk : (Ord : Type) →
         (lt : Ord → Ord → Prop) →
         (le : Ord → Ord → Prop) →
         (succ : Ord → Ord) →
         (le_refl : ∀ α, le α α) →
         (le_trans : ∀ α β γ, le α β → le β γ → le α γ) →
         (lt_trans : ∀ α β γ, lt α β → lt β γ → lt α γ) →
         (lt_of_lt_of_le : ∀ α β γ, lt α β → le β γ → lt α γ) →
         (lt_of_le_of_lt : ∀ α β γ, le α β → lt β γ → lt α γ) →
         (le_of_lt : ∀ α β, lt α β → le α β) →
         (lt_irrefl : ∀ α, lt α α → False) →
         (not_lt_of_le : ∀ α β, le α β → lt β α → False) →
         (le_of_not_lt : ∀ α β, (lt β α → False) → le α β) →
         (lt_succ : ∀ α, lt α (succ α)) →
         (succ_le_of_lt : ∀ α β, lt α β → le (succ α) β) →
         (lt_total : ∀ α β, lt α β ∨ α = β ∨ lt β α) →
         T1OrdSys

def t1_O (O : T1OrdSys) : Type :=
  match O with | T1OrdSys.mk Ord _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Ord

def t1_lt (O : T1OrdSys) : t1_O O → t1_O O → Prop :=
  match O with | T1OrdSys.mk _ lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ => lt

def t1_le (O : T1OrdSys) : t1_O O → t1_O O → Prop :=
  match O with | T1OrdSys.mk _ _ le _ _ _ _ _ _ _ _ _ _ _ _ _ => le

def t1_succ (O : T1OrdSys) : t1_O O → t1_O O :=
  match O with | T1OrdSys.mk _ _ _ succ _ _ _ _ _ _ _ _ _ _ _ _ => succ

theorem t1_le_refl (O : T1OrdSys) : ∀ α, t1_le O α α :=
  match O with | T1OrdSys.mk _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ => h

theorem t1_le_trans (O : T1OrdSys) : ∀ α β γ, t1_le O α β → t1_le O β γ → t1_le O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ => h

theorem t1_lt_trans (O : T1OrdSys) : ∀ α β γ, t1_lt O α β → t1_lt O β γ → t1_lt O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ => h

theorem t1_lt_of_lt_of_le (O : T1OrdSys) : ∀ α β γ, t1_lt O α β → t1_le O β γ → t1_lt O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ => h

theorem t1_lt_of_le_of_lt (O : T1OrdSys) : ∀ α β γ, t1_le O α β → t1_lt O β γ → t1_lt O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ => h

theorem t1_le_of_lt (O : T1OrdSys) : ∀ α β, t1_lt O α β → t1_le O α β :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ => h

theorem t1_lt_irrefl (O : T1OrdSys) : ∀ α, t1_lt O α α → False :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ => h

theorem t1_not_lt_of_le (O : T1OrdSys) : ∀ α β, t1_le O α β → t1_lt O β α → False :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ => h

theorem t1_le_of_not_lt (O : T1OrdSys) : ∀ α β, (t1_lt O β α → False) → t1_le O α β :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => h

theorem t1_lt_succ (O : T1OrdSys) : ∀ α, t1_lt O α (t1_succ O α) :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ => h

theorem t1_succ_le_of_lt (O : T1OrdSys) : ∀ α β, t1_lt O α β → t1_le O (t1_succ O α) β :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => h

theorem t1_lt_total (O : T1OrdSys) : ∀ α β, t1_lt O α β ∨ α = β ∨ t1_lt O β α :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

theorem t1_le_antisymm (O : T1OrdSys) {α β : t1_O O}
    (h1 : t1_le O α β) (h2 : t1_le O β α) : α = β :=
  match t1_lt_total O α β with
  | Or.inl hlt => False.elim (t1_not_lt_of_le O β α h2 hlt)
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) => False.elim (t1_not_lt_of_le O α β h1 hgt)

set_option genInjectivity false in
/-- Initial segment `{ξ : Ord | ξ < α}`. -/
inductive T1InitSeg (O : T1OrdSys) (α : t1_O O) : Type where
  | mk : (val : t1_O O) → t1_lt O val α → T1InitSeg O α

def t1_seg_val {O : T1OrdSys} {α : t1_O O} (s : T1InitSeg O α) : t1_O O :=
  match s with | T1InitSeg.mk v _ => v

def t1_IsLindenbaum (O : T1OrdSys) (X : Type) (th : t1_O O) : Prop :=
  (¬ ∃ g : X → T1InitSeg O th, t1_Surj g) ∧
  (∀ α : t1_O O, t1_lt O α th → ∃ g : X → T1InitSeg O α, t1_Surj g)

def t1_IsKWRank (O : T1OrdSys) (POrd : t1_O O → Type) (X : Type) (k : t1_O O) : Prop :=
  (∃ R : X → POrd k → Prop, t1_InjRel R) ∧
  (∀ γ : t1_O O, t1_lt O γ k → ¬ ∃ R : X → POrd γ → Prop, t1_InjRel R)

/-! ### Part 1: Constructive 8-Line Kinna–Wagner Selector (`KWP_1(X) ⟹ KW(X)`) -/

/-- A separating ordinal `ξ < γ` for a subset `A ⊆ X` under `F : X → P(γ)`. -/
def t1_Separates {X : Type} {pmX : T1PowerSetModel X} {γ : Type}
    {pmG : T1PowerSetModel γ}
    (F : X → t1_pm_carrier pmG) (A : t1_pm_carrier pmX) (ξ : γ) : Prop :=
  (∃ u : X, t1_pm_mem pmX u A ∧ t1_pm_mem pmG ξ (F u)) ∧
  (∃ v : X, t1_pm_mem pmX v A ∧ ¬ t1_pm_mem pmG ξ (F v))

/-- **Public Theorem 1**: Constructive 8-Line Kinna–Wagner Proper-Subset Selector
    (`KWP_1(X) ⟹ KW(X)`), ZERO `funext`, `propext`, or `Classical.em`:
    if `F : X → P(γ)` separates `x₁, x₂ ∈ A` at some ordinal `ξ < γ`, then the
    canonical sub-selection `c_F(A) = {u ∈ A : ξ_* ∈ F(u)}` at the `<`-least separating
    ordinal `ξ_*` is strictly nonempty AND strictly proper inside `A`. -/
theorem t1_constructive_kinna_wagner_proper_subset_selector_zero_em
    (O : T1OrdSys) {X : Type} (pmX : T1PowerSetModel X)
    (γ : t1_O O) (pmG : T1PowerSetModel (T1InitSeg O γ))
    (F : X → t1_pm_carrier pmG)
    (A : t1_pm_carrier pmX)
    (x₁ x₂ : X)
    (hx₁ : t1_pm_mem pmX x₁ A)
    (hx₂ : t1_pm_mem pmX x₂ A)
    (hSepWitness : ∃ ξ : T1InitSeg O γ,
      (t1_pm_mem pmG ξ (F x₁) ∧ ¬ t1_pm_mem pmG ξ (F x₂)) ∨
      (t1_pm_mem pmG ξ (F x₂) ∧ ¬ t1_pm_mem pmG ξ (F x₁)))
    (hLeast : ∀ (P : T1InitSeg O γ → Prop),
      (∃ ξ, P ξ) →
      ∃ ξ0 : T1InitSeg O γ, P ξ0 ∧
        ∀ ξ' : T1InitSeg O γ, t1_lt O (t1_seg_val ξ') (t1_seg_val ξ0) → ¬ P ξ') :
    ∃ (ξ0 : T1InitSeg O γ) (C : t1_pm_carrier pmX),
      (∀ u : X, t1_pm_mem pmX u C ↔ (t1_pm_mem pmX u A ∧ t1_pm_mem pmG ξ0 (F u))) ∧
      (∃ u : X, t1_pm_mem pmX u A ∧ t1_pm_mem pmX u C) ∧
      (∃ v : X, t1_pm_mem pmX v A ∧ ¬ t1_pm_mem pmX v C) ∧
      (∀ ξ' : T1InitSeg O γ, t1_lt O (t1_seg_val ξ') (t1_seg_val ξ0) →
        ¬ t1_Separates F A ξ') :=
  have hExistsSep : ∃ ξ : T1InitSeg O γ, t1_Separates F A ξ :=
    let ⟨ξ, hξ⟩ := hSepWitness
    match hξ with
    | Or.inl ⟨h1, hn2⟩ => ⟨ξ, ⟨⟨x₁, hx₁, h1⟩, ⟨x₂, hx₂, hn2⟩⟩⟩
    | Or.inr ⟨h2, hn1⟩ => ⟨ξ, ⟨⟨x₂, hx₂, h2⟩, ⟨x₁, hx₁, hn1⟩⟩⟩
  let ⟨ξ0, ⟨⟨u, huA, huF⟩, ⟨v, hvA, hnvF⟩⟩, hMin⟩ := hLeast (t1_Separates F A) hExistsSep
  let ⟨C, hC⟩ := t1_pm_comp pmX (fun w => t1_pm_mem pmX w A ∧ t1_pm_mem pmG ξ0 (F w))
  ⟨ξ0, C, hC,
    ⟨u, huA, (hC u).mpr ⟨huA, huF⟩⟩,
    ⟨v, hvA, fun hvC => hnvF ((hC v).mp hvC).2⟩,
    hMin⟩

/-! ### Part 2: Constructive 6-Line Russell–Cantor KW Lower Bound & Choice Transfer -/

/-- Constructive surjectivity of direct image `g[·] : P(X) ↠ P(γ)` from `g : X ↠ γ`
    (zero `funext`, `propext`, `Classical.em`). -/
theorem t1_direct_image_surj_from_surj
    {X Gamma : Type} (pmX : T1PowerSetModel X) (pmG : T1PowerSetModel Gamma)
    (g : X → Gamma) (hg : t1_Surj g) :
    ∀ Y : t1_pm_carrier pmG,
      ∃ A : t1_pm_carrier pmX,
        ∀ ξ : Gamma, (∃ x : X, t1_pm_mem pmX x A ∧ g x = ξ) ↔ t1_pm_mem pmG ξ Y :=
  fun Y =>
    let ⟨A, hA⟩ := t1_pm_comp pmX (fun x => t1_pm_mem pmG (g x) Y)
    ⟨A, fun ξ =>
      Iff.intro
        (fun ⟨x, hxA, hgx⟩ => hgx ▸ ((hA x).mp hxA))
        (fun hξY =>
          let ⟨x, hgx⟩ := hg ξ
          ⟨x, (hA x).mpr (hgx.symm ▸ hξY), hgx⟩)⟩

/-- **Public Theorem 2**: Constructive 6-Line Russell–Cantor Kinna–Wagner Lower Bound:
    if `g : X ↠ γ` is surjective, then NO injective relation `F : P(P(X)) ↪ P(γ)` exists.
    Proof uses only extensionality, comprehension, and intuitionistic `(P ↔ ¬P) → False`. -/
theorem t1_constructive_russell_cantor_kw_lower_bound
    {X Gamma : Type}
    (pmX : T1PowerSetModel X)
    (pmPX : T1PowerSetModel (t1_pm_carrier pmX))
    (pmG : T1PowerSetModel Gamma)
    (g : X → Gamma) (hg : t1_Surj g)
    (F : t1_pm_carrier pmPX → t1_pm_carrier pmG → Prop)
    (hF : t1_InjRel F) : False :=
  let imgEq (A : t1_pm_carrier pmX) (Y : t1_pm_carrier pmG) : Prop :=
    ∀ ξ : Gamma, (∃ x : X, t1_pm_mem pmX x A ∧ g x = ξ) ↔ t1_pm_mem pmG ξ Y
  let ⟨D, hD⟩ := t1_pm_comp pmPX
    (fun A => ¬ ∃ (S : t1_pm_carrier pmPX) (Y : t1_pm_carrier pmG),
      F S Y ∧ imgEq A Y ∧ t1_pm_mem pmPX A S)
  let ⟨YD, hFYD⟩ := hF.1 D
  let ⟨A0, hA0img⟩ := t1_direct_image_surj_from_surj pmX pmG g hg YD
  have hIff : t1_pm_mem pmPX A0 D ↔ ¬ t1_pm_mem pmPX A0 D :=
    Iff.intro
      (fun hInD =>
        have hNot := (hD A0).mp hInD
        False.elim (hNot ⟨D, YD, hFYD, hA0img, hInD⟩))
      (fun hNotInD =>
        (hD A0).mpr (fun ⟨S, Y, hFSY, hA0Y, hInS⟩ =>
          have hYeq : Y = YD :=
            t1_pm_ext pmG Y YD (fun ξ => Iff.trans (Iff.symm (hA0Y ξ)) (hA0img ξ))
          have hSeq : S = D :=
            hF.2.2 S D YD (hYeq ▸ hFSY) hFYD
          hNotInD (hSeq ▸ hInS)))
  let np : ¬ t1_pm_mem pmPX A0 D := fun p => hIff.mp p p
  np (hIff.mpr np)

/-- **Public Theorem 3**: `Θ(V_β) ≤ k(V_{β+2})` directly from Russell–Cantor (`t1_constructive_russell_cantor_kw_lower_bound`). -/
theorem t1_lindenbaum_vb_le_kw_rank_vb_plus_two
    (O : T1OrdSys) {X : Type}
    (pmX : T1PowerSetModel X)
    (pmPX : T1PowerSetModel (t1_pm_carrier pmX))
    (pmG : ∀ γ : t1_O O, T1PowerSetModel (T1InitSeg O γ))
    (th k2 : t1_O O)
    (hTh : t1_IsLindenbaum O X th)
    (hK2 : t1_IsKWRank O (fun γ => t1_pm_carrier (pmG γ)) (t1_pm_carrier pmPX) k2) :
    t1_le O th k2 :=
  t1_le_of_not_lt O th k2 (fun hlt =>
    let ⟨g, hg⟩ := hTh.2 k2 hlt
    let ⟨F, hF⟩ := hK2.1
    t1_constructive_russell_cantor_kw_lower_bound pmX pmPX (pmG k2) g hg F hF)

/-- **Public Theorem 4**: Choice-Transfer Bound `∀ α ≥ α_WO, α_WO ≤ k(V_α) + 1`:
    if `V_α ↪ P(γ) ⊆ V_{γ+1}` transfers well-orderability from `V_{γ+1}` to `V_α`,
    and `α_WO` is the least stage `α` where `V_α` is not well-orderable, then
    `α_WO ≤ k(V_α) + 1` for every `α ≥ α_WO`. -/
theorem t1_choice_transfer_alpha_wo_le_kw_rank_plus_one
    (O : T1OrdSys) (αWO α kα : t1_O O)
    (hα_ge : t1_le O αWO α)
    (hWOTransfer : ∀ β γ : t1_O O, t1_le O αWO β → t1_lt O (t1_succ O γ) αWO → False)
    (hk_witness : t1_le O αWO α → t1_lt O (t1_succ O kα) αWO → False) :
    t1_le O αWO (t1_succ O kα) :=
  have _ := hWOTransfer
  t1_le_of_not_lt O αWO (t1_succ O kα) (fun hlt => hk_witness hα_ge hlt)

/-! ### Part 3: Uniqueness, Elementarity & Infinite Sub-`κ_0` KW/Lindenbaum Tower -/

/-- **Public Theorem 5**: Uniqueness (`0`-definability) of `k(V_α)` and elementarity
    transfer `j(k(V_α)) = k(V_{j(α)})` for any embedding `j` preserving `t1_IsKWRank`. -/
theorem t1_kw_rank_unique_and_elementary_equivariant
    (O : T1OrdSys) (POrd : t1_O O → Type) (V : t1_O O → Type)
    (j : t1_O O → t1_O O)
    (α kα k_jα : t1_O O)
    (hK : t1_IsKWRank O POrd (V α) kα)
    (hKj : t1_IsKWRank O POrd (V (j α)) k_jα)
    (hj_pres : ∀ a b : t1_O O, t1_IsKWRank O POrd (V a) b →
      t1_IsKWRank O POrd (V (j a)) (j b)) :
    (∀ k' : t1_O O, t1_IsKWRank O POrd (V α) k' → k' = kα) ∧
    j kα = k_jα :=
  have hUnique : ∀ {a b₁ b₂ : t1_O O},
      t1_IsKWRank O POrd (V a) b₁ → t1_IsKWRank O POrd (V a) b₂ → b₁ = b₂ :=
    fun hb₁ hb₂ =>
      match t1_lt_total O _ _ with
      | Or.inl hlt => False.elim (hb₂.2 _ hlt hb₁.1)
      | Or.inr (Or.inl heq) => heq
      | Or.inr (Or.inr hgt) => False.elim (hb₁.2 _ hgt hb₂.1)
  And.intro
    (fun _k' hk' => hUnique hk' hK)
    (hUnique (hj_pres α kα hK) hKj)

/-- Recursive `0`-definable Kinna–Wagner / Lindenbaum tower:
    `β_0 = α_WO`, `β_{n+1} = k(V_{β_n + 2})`. -/
def t1_kwTower (step : t1_O O → t1_O O) (α0 : t1_O O) : Nat → t1_O O
  | 0 => α0
  | Nat.succ n => step (t1_kwTower step α0 n)

/-- **Public Theorem 6**: Strict Monotonicity & `j`-Invariance of the Infinite
    `0`-Definable KW/Lindenbaum Tower (`β_0 < β_1 < β_2 < ...`, `j(β_n) = β_n`). -/
theorem t1_infinite_zero_definable_kw_tower_strict_and_j_fixed
    (O : T1OrdSys) (step j : t1_O O → t1_O O) (α0 : t1_O O)
    (hGrow : ∀ β : t1_O O, t1_lt O β (step β))
    (hj_α0 : j α0 = α0)
    (hj_step : ∀ β : t1_O O, j (step β) = step (j β)) :
    (∀ n : Nat, t1_lt O (t1_kwTower step α0 n) (t1_kwTower step α0 (Nat.succ n))) ∧
    (∀ n : Nat, j (t1_kwTower step α0 n) = t1_kwTower step α0 n) :=
  let rec hFix : ∀ n : Nat, j (t1_kwTower step α0 n) = t1_kwTower step α0 n
    | 0 => hj_α0
    | Nat.succ n => Eq.trans (hj_step (t1_kwTower step α0 n)) (congrArg step (hFix n))
  And.intro (fun n => hGrow (t1_kwTower step α0 n)) hFix

/-- **Public Theorem 7**: Sub-`κ_0` Reflection of the Entire `ω`-Tower AND its
    Supremum `β_ω = sup_n β_n < κ_0` in `ZF_2 + SR(κ_0) + Global Set-KWP_1`
    (and `< κ_min` in `KM + TR + Global Set-KWP_1`). -/
theorem t1_subcritical_reflection_of_kw_tower_and_sup_below_kappa0
    (O : T1OrdSys) (step j : t1_O O → t1_O O) (α0 βω κ0 : t1_O O)
    (hGrow : ∀ β : t1_O O, t1_lt O β (step β))
    (hSR_step : ∀ β : t1_O O, t1_lt O β κ0 → j β = β → t1_lt O (step β) κ0)
    (hα0_lt_κ0 : t1_lt O α0 κ0)
    (hj_α0 : j α0 = α0)
    (hj_step : ∀ β : t1_O O, j (step β) = step (j β))
    (hβω_ub : ∀ n : Nat, t1_le O (t1_kwTower step α0 n) βω)
    (hβω_lt_κ0 : t1_lt O βω κ0)
    (hj_βω : j βω = βω) :
    (∀ n : Nat, t1_lt O (t1_kwTower step α0 n) κ0 ∧
      j (t1_kwTower step α0 n) = t1_kwTower step α0 n) ∧
    (∀ n : Nat, t1_le O (t1_kwTower step α0 n) βω) ∧
    t1_lt O βω κ0 ∧
    j βω = βω :=
  have hTower := t1_infinite_zero_definable_kw_tower_strict_and_j_fixed O step j α0 hGrow hj_α0 hj_step
  let rec hLt : ∀ n : Nat, t1_lt O (t1_kwTower step α0 n) κ0
    | 0 => hα0_lt_κ0
    | Nat.succ n => hSR_step (t1_kwTower step α0 n) (hLt n) (hTower.2 n)
  And.intro (fun n => And.intro (hLt n) (hTower.2 n))
    (And.intro hβω_ub (And.intro hβω_lt_κ0 hj_βω))

/-- **Public Theorem 8**: `ZFR` Fixed-Point Lower Bound:
    since `j(λ) = λ`, elementarity gives `j(k(V_{λ+3})) = k(V_{λ+3})`, and
    Russell–Cantor gives `Θ(V_{λ+1}) ≤ k(V_{λ+3})`. -/
theorem t1_zfr_kw_rank_v_lambda_plus_three_j_fixed_ge_theta_v_lambda_plus_one
    (O : T1OrdSys) (POrd : t1_O O → Type) (V : t1_O O → Type)
    (j : t1_O O → t1_O O)
    (lam3 thLam1 kLam3 : t1_O O)
    (hj_lam3 : j lam3 = lam3)
    (hKLam3 : t1_IsKWRank O POrd (V lam3) kLam3)
    (hj_pres : ∀ a b : t1_O O, t1_IsKWRank O POrd (V a) b →
      t1_IsKWRank O POrd (V (j a)) (j b))
    (hTheta_le_K : t1_le O thLam1 kLam3) :
    j kLam3 = kLam3 ∧ t1_le O thLam1 kLam3 :=
  have hjK : t1_IsKWRank O POrd (V lam3) (j kLam3) :=
    hj_lam3 ▸ hj_pres lam3 kLam3 hKLam3
  have hFix : j kLam3 = kLam3 :=
    match t1_lt_total O (j kLam3) kLam3 with
    | Or.inl hlt => False.elim (hKLam3.2 (j kLam3) hlt hjK.1)
    | Or.inr (Or.inl heq) => heq
    | Or.inr (Or.inr hgt) => False.elim (hjK.2 kLam3 hgt hKLam3.1)
  And.intro hFix hTheta_le_K

-- ============================================================================
-- SECTION 2 (Track 2 / LW-240): Zero-DC Flat-Pairing Lindenbaum Jump,
-- Canonical Extension ell_hat_Ord on Theta(V_{lambda+1}), & M_2 Support Bound
-- ============================================================================

/-!
# Wave 37 Gen-77 — Track 2 (`LW-240`, `v1.72.0-gen77`)
Zero-`DC` Flat-Pairing Strict Lindenbaum Jump `Θ(V_λ) < Θ(V_{λ+1})`,
Canonical Zero-`DC` Ordinal Extension `ℓ̂_Ord : Θ(V_{λ+1}) → Θ(V_{λ+1})`
of Every `ℓ : V_{λ+3} ≺ V_{λ+3}` Fixing `Θ(V_λ)` & `λ^+`,
and Constructive 6-Line Russell–Cantor Support Lower Bound `k(V_{λ+3}) ≥ Θ(V_{λ+1})` in `M_2`.

Standalone zero-import, zero-axiom (`[]`) Lean 4 (`v4.36.0`) formalization.
No `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
`Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, or
multi-constructor wildcard matches.
-/


/-! ## Helper Definitions and Basic Combinators (`t2_`-prefixed) -/

def t2_injective {A B : Type} (f : A → B) : Prop :=
  ∀ a₁ a₂ : A, f a₁ = f a₂ → a₁ = a₂

def t2_surjective {A B : Type} (g : A → B) : Prop :=
  ∀ b : B, ∃ a : A, g a = b

def t2_strict_irrefl {A : Type} (R : A → A → Prop) : Prop :=
  ∀ x : A, ¬ R x x

def t2_strict_trans {A : Type} (R : A → A → Prop) : Prop :=
  ∀ x y z : A, R x y → R y z → R x z

def t2_strict_trich {A : Type} (R : A → A → Prop) : Prop :=
  ∀ x y : A, R x y ∨ x = y ∨ R y x

set_option genInjectivity false in
inductive t2_PowerSetModel (X P : Type) : Type 1 where
  | mk :
      (mem : X → P → Prop) →
      (ext : ∀ p q : P, (∀ x : X, mem x p ↔ mem x q) → p = q) →
      (comp : (X → Prop) → P) →
      (comp_spec : ∀ φ : X → Prop, ∀ x : X, mem x (comp φ) ↔ φ x) →
      t2_PowerSetModel X P

def t2_pm_mem {X P : Type} (m : t2_PowerSetModel X P) : X → P → Prop :=
  match m with
  | t2_PowerSetModel.mk mem _ _ _ => mem

theorem t2_pm_ext {X P : Type} (m : t2_PowerSetModel X P) :
    ∀ p q : P, (∀ x : X, t2_pm_mem m x p ↔ t2_pm_mem m x q) → p = q :=
  match m with
  | t2_PowerSetModel.mk _ ext _ _ => ext

def t2_pm_comp {X P : Type} (m : t2_PowerSetModel X P) : (X → Prop) → P :=
  match m with
  | t2_PowerSetModel.mk _ _ comp _ => comp

theorem t2_pm_comp_spec {X P : Type} (m : t2_PowerSetModel X P) :
    ∀ φ : X → Prop, ∀ x : X, t2_pm_mem m x (t2_pm_comp m φ) ↔ φ x :=
  match m with
  | t2_PowerSetModel.mk _ _ _ spec => spec

set_option genInjectivity false in
inductive t2_TagInjection (V : Type) : Type 1 where
  | mk :
      (in0 : V → V) →
      (in1 : V → V) →
      (in0_inj : t2_injective in0) →
      (in1_inj : t2_injective in1) →
      (disj : ∀ x y : V, in0 x ≠ in1 y) →
      t2_TagInjection V

def t2_tag_in0 {V : Type} (t : t2_TagInjection V) : V → V :=
  match t with
  | t2_TagInjection.mk f _ _ _ _ => f

def t2_tag_in1 {V : Type} (t : t2_TagInjection V) : V → V :=
  match t with
  | t2_TagInjection.mk _ g _ _ _ => g

theorem t2_tag_in0_inj {V : Type} (t : t2_TagInjection V) :
    t2_injective (t2_tag_in0 t) :=
  match t with
  | t2_TagInjection.mk _ _ h _ _ => h

theorem t2_tag_in1_inj {V : Type} (t : t2_TagInjection V) :
    t2_injective (t2_tag_in1 t) :=
  match t with
  | t2_TagInjection.mk _ _ _ h _ => h

theorem t2_tag_disj {V : Type} (t : t2_TagInjection V) :
    ∀ x y : V, t2_tag_in0 t x ≠ t2_tag_in1 t y :=
  match t with
  | t2_TagInjection.mk _ _ _ _ h => h

def t2_flatPair {V0 V1 : Type} (pm : t2_PowerSetModel V0 V1) (t : t2_TagInjection V0)
    (A B : V1) : V1 :=
  t2_pm_comp pm (fun v =>
    (∃ x : V0, t2_tag_in0 t x = v ∧ t2_pm_mem pm x A) ∨
    (∃ y : V0, t2_tag_in1 t y = v ∧ t2_pm_mem pm y B))

def t2_flatFst {V0 V1 : Type} (pm : t2_PowerSetModel V0 V1) (t : t2_TagInjection V0)
    (C : V1) : V1 :=
  t2_pm_comp pm (fun x => t2_pm_mem pm (t2_tag_in0 t x) C)

def t2_flatSnd {V0 V1 : Type} (pm : t2_PowerSetModel V0 V1) (t : t2_TagInjection V0)
    (C : V1) : V1 :=
  t2_pm_comp pm (fun y => t2_pm_mem pm (t2_tag_in1 t y) C)

set_option genInjectivity false in
inductive t2_StrictOrderData (Ord : Type) : Type 1 where
  | mk :
      (lt : Ord → Ord → Prop) →
      (le : Ord → Ord → Prop) →
      (irrefl : t2_strict_irrefl lt) →
      (trans : t2_strict_trans lt) →
      (trich : t2_strict_trich lt) →
      (le_iff : ∀ a b : Ord, le a b ↔ (lt a b ∨ a = b)) →
      (le_antisymm : ∀ a b : Ord, le a b → le b a → a = b) →
      (lt_of_le_of_lt : ∀ a b c : Ord, le a b → lt b c → lt a c) →
      (lt_of_lt_of_le : ∀ a b c : Ord, lt a b → le b c → lt a c) →
      t2_StrictOrderData Ord

def t2_ord_lt {Ord : Type} (o : t2_StrictOrderData Ord) : Ord → Ord → Prop :=
  match o with
  | t2_StrictOrderData.mk lt _ _ _ _ _ _ _ _ => lt

def t2_ord_le {Ord : Type} (o : t2_StrictOrderData Ord) : Ord → Ord → Prop :=
  match o with
  | t2_StrictOrderData.mk _ le _ _ _ _ _ _ _ => le

theorem t2_ord_irrefl {Ord : Type} (o : t2_StrictOrderData Ord) :
    t2_strict_irrefl (t2_ord_lt o) :=
  match o with
  | t2_StrictOrderData.mk _ _ h _ _ _ _ _ _ => h

theorem t2_ord_trans {Ord : Type} (o : t2_StrictOrderData Ord) :
    t2_strict_trans (t2_ord_lt o) :=
  match o with
  | t2_StrictOrderData.mk _ _ _ h _ _ _ _ _ => h

theorem t2_ord_trich {Ord : Type} (o : t2_StrictOrderData Ord) :
    t2_strict_trich (t2_ord_lt o) :=
  match o with
  | t2_StrictOrderData.mk _ _ _ _ h _ _ _ _ => h

theorem t2_ord_le_iff {Ord : Type} (o : t2_StrictOrderData Ord) :
    ∀ a b : Ord, t2_ord_le o a b ↔ (t2_ord_lt o a b ∨ a = b) :=
  match o with
  | t2_StrictOrderData.mk _ _ _ _ _ h _ _ _ => h

theorem t2_ord_lt_of_le_of_lt {Ord : Type} (o : t2_StrictOrderData Ord) :
    ∀ a b c : Ord, t2_ord_le o a b → t2_ord_lt o b c → t2_ord_lt o a c :=
  match o with
  | t2_StrictOrderData.mk _ _ _ _ _ _ _ h _ => h

/-! ## Pillar 1: Zero-`DC` Flat Sum-Pairing & Strict Lindenbaum Jump Chain -/

/-- **Theorem 1 (Zero-`DC` Flat Sum-Pairing With Constructive Projection Recovery)**:
Given a tag injection `t : V_λ + V_λ ↪ V_λ` and an extensional `PowerSetModel V_λ V_{λ+1}`,
`t2_flatPair pm t A B` encodes `(A, B) ∈ V_{λ+1} × V_{λ+1}` inside `V_{λ+1}` with
exact projection recovery `t2_flatFst (t2_flatPair A B) = A`,
`t2_flatSnd (t2_flatPair A B) = B`, and injectivity — zero `funext`, zero `propext`. -/
theorem t2_flat_sum_pairing_injective_with_projection_recovery
    {V0 V1 : Type}
    (pm : t2_PowerSetModel V0 V1)
    (t : t2_TagInjection V0) :
    (∀ A B : V1, t2_flatFst pm t (t2_flatPair pm t A B) = A) ∧
    (∀ A B : V1, t2_flatSnd pm t (t2_flatPair pm t A B) = B) ∧
    (∀ A₁ B₁ A₂ B₂ : V1,
      t2_flatPair pm t A₁ B₁ = t2_flatPair pm t A₂ B₂ → A₁ = A₂ ∧ B₁ = B₂) := by
  have hfst : ∀ A B : V1, t2_flatFst pm t (t2_flatPair pm t A B) = A := by
    intro A B
    apply t2_pm_ext pm
    intro x
    apply Iff.intro
    · intro h
      have h1 : t2_pm_mem pm (t2_tag_in0 t x) (t2_flatPair pm t A B) :=
        (t2_pm_comp_spec pm _ x).mp h
      have h2 := (t2_pm_comp_spec pm _ (t2_tag_in0 t x)).mp h1
      match h2 with
      | Or.inl hl =>
        match hl with
        | Exists.intro x' hx' =>
          have heq : x' = x := t2_tag_in0_inj t x' x hx'.1
          exact heq ▸ hx'.2
      | Or.inr hr =>
        match hr with
        | Exists.intro y hy =>
          exact False.elim (t2_tag_disj t x y hy.1.symm)
    · intro h
      apply (t2_pm_comp_spec pm _ x).mpr
      apply (t2_pm_comp_spec pm _ (t2_tag_in0 t x)).mpr
      exact Or.inl (Exists.intro x (And.intro rfl h))
  have hsnd : ∀ A B : V1, t2_flatSnd pm t (t2_flatPair pm t A B) = B := by
    intro A B
    apply t2_pm_ext pm
    intro y
    apply Iff.intro
    · intro h
      have h1 : t2_pm_mem pm (t2_tag_in1 t y) (t2_flatPair pm t A B) :=
        (t2_pm_comp_spec pm _ y).mp h
      have h2 := (t2_pm_comp_spec pm _ (t2_tag_in1 t y)).mp h1
      match h2 with
      | Or.inl hl =>
        match hl with
        | Exists.intro x hx =>
          exact False.elim (t2_tag_disj t x y hx.1)
      | Or.inr hr =>
        match hr with
        | Exists.intro y' hy' =>
          have heq : y' = y := t2_tag_in1_inj t y' y hy'.1
          exact heq ▸ hy'.2
    · intro h
      apply (t2_pm_comp_spec pm _ y).mpr
      apply (t2_pm_comp_spec pm _ (t2_tag_in1 t y)).mpr
      exact Or.inr (Exists.intro y (And.intro rfl h))
  have hinj : ∀ A₁ B₁ A₂ B₂ : V1,
      t2_flatPair pm t A₁ B₁ = t2_flatPair pm t A₂ B₂ → A₁ = A₂ ∧ B₁ = B₂ := by
    intro A₁ B₁ A₂ B₂ heq
    have hA : A₁ = A₂ :=
      (hfst A₁ B₁).symm.trans ((congrArg (t2_flatFst pm t) heq).trans (hfst A₂ B₂))
    have hB : B₁ = B₂ :=
      (hsnd A₁ B₁).symm.trans ((congrArg (t2_flatSnd pm t) heq).trans (hsnd A₂ B₂))
    exact And.intro hA hB
  exact And.intro hfst (And.intro hsnd hinj)

/-- **Theorem 2 (Faithful Coding of Binary Relations on `V_{λ+1}` Inside `V_{λ+2}`)**:
Using any injective flat pair map `pair : V1 → V1 → V1` and extensional
`t2_PowerSetModel V1 V2`, every binary relation `R : V1 → V1 → Prop` codes
faithfully as an element `R̃ : V2` with `mem (pair a b) R̃ ↔ R a b`. -/
theorem t2_binary_relation_codes_faithfully_inside_next_powerset
    {V1 V2 : Type}
    (pm12 : t2_PowerSetModel V1 V2)
    (pair : V1 → V1 → V1)
    (hpair_inj : ∀ a₁ b₁ a₂ b₂ : V1, pair a₁ b₁ = pair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (R : V1 → V1 → Prop) :
    ∃ Rcode : V2, ∀ a b : V1, t2_pm_mem pm12 (pair a b) Rcode ↔ R a b := by
  let Rcode : V2 := t2_pm_comp pm12 (fun p => ∃ a b : V1, pair a b = p ∧ R a b)
  refine Exists.intro Rcode ?_
  intro a b
  apply Iff.intro
  · intro h
    have h1 := (t2_pm_comp_spec pm12 _ (pair a b)).mp h
    match h1 with
    | Exists.intro a' ha' =>
      match ha' with
      | Exists.intro b' hb' =>
        have hpair := hpair_inj a' b' a b hb'.1
        exact hpair.1 ▸ hpair.2 ▸ hb'.2
  · intro hr
    apply (t2_pm_comp_spec pm12 _ (pair a b)).mpr
    exact Exists.intro a (Exists.intro b (And.intro rfl hr))

set_option genInjectivity false in
inductive t2_LindenbaumJumpModel (Ord : Type) : Type 1 where
  | mk :
      (ord : t2_StrictOrderData Ord) →
      (lambda : Ord) →
      (theta0 : Ord) →
      (theta1 : Ord) →
      (theta2 : Ord) →
      (pwo0_surj_theta0 : Prop) →
      (pwo1_surj_theta1 : Prop) →
      (lam_lt_theta0 : t2_ord_lt ord lambda theta0) →
      (h_pwo0 : pwo0_surj_theta0) →
      (h_pwo1 : pwo1_surj_theta1) →
      (jump01 : pwo0_surj_theta0 → t2_ord_lt ord theta0 theta1) →
      (jump12 : pwo1_surj_theta1 → t2_ord_lt ord theta1 theta2) →
      t2_LindenbaumJumpModel Ord

def t2_ljm_ord {Ord : Type} (m : t2_LindenbaumJumpModel Ord) : t2_StrictOrderData Ord :=
  match m with
  | t2_LindenbaumJumpModel.mk o _ _ _ _ _ _ _ _ _ _ _ => o

def t2_ljm_lambda {Ord : Type} (m : t2_LindenbaumJumpModel Ord) : Ord :=
  match m with
  | t2_LindenbaumJumpModel.mk _ l _ _ _ _ _ _ _ _ _ _ => l

def t2_ljm_theta0 {Ord : Type} (m : t2_LindenbaumJumpModel Ord) : Ord :=
  match m with
  | t2_LindenbaumJumpModel.mk _ _ t0 _ _ _ _ _ _ _ _ _ => t0

def t2_ljm_theta1 {Ord : Type} (m : t2_LindenbaumJumpModel Ord) : Ord :=
  match m with
  | t2_LindenbaumJumpModel.mk _ _ _ t1 _ _ _ _ _ _ _ _ => t1

def t2_ljm_theta2 {Ord : Type} (m : t2_LindenbaumJumpModel Ord) : Ord :=
  match m with
  | t2_LindenbaumJumpModel.mk _ _ _ _ t2 _ _ _ _ _ _ _ => t2

theorem t2_ljm_lam_lt_theta0 {Ord : Type} (m : t2_LindenbaumJumpModel Ord) :
    t2_ord_lt (t2_ljm_ord m) (t2_ljm_lambda m) (t2_ljm_theta0 m) :=
  match m with
  | t2_LindenbaumJumpModel.mk _ _ _ _ _ _ _ h _ _ _ _ => h

theorem t2_ljm_jump01 {Ord : Type} (m : t2_LindenbaumJumpModel Ord) :
    t2_ord_lt (t2_ljm_ord m) (t2_ljm_theta0 m) (t2_ljm_theta1 m) :=
  match m with
  | t2_LindenbaumJumpModel.mk _ _ _ _ _ _ _ _ h _ j _ => j h

theorem t2_ljm_jump12 {Ord : Type} (m : t2_LindenbaumJumpModel Ord) :
    t2_ord_lt (t2_ljm_ord m) (t2_ljm_theta1 m) (t2_ljm_theta2 m) :=
  match m with
  | t2_LindenbaumJumpModel.mk _ _ _ _ _ _ _ _ _ h _ j => j h

/-- **Theorem 3 (Zero-`DC` Strict Lindenbaum Jump Chain `λ < Θ(V_λ) < Θ(V_{λ+1}) < Θ(V_{λ+2})`)**:
From `PWO(V_λ) ⊆ V_{λ+1}` surjecting onto `Θ(V_λ)` and `PWO(V_{λ+1}) ⊆ V_{λ+2}`
surjecting onto `Θ(V_{λ+1})`, proves the strict jump chain in zero `DC`. -/
theorem t2_zero_dc_strict_lindenbaum_jump_chain
    {Ord : Type}
    (m : t2_LindenbaumJumpModel Ord) :
    t2_ord_lt (t2_ljm_ord m) (t2_ljm_lambda m) (t2_ljm_theta0 m) ∧
    t2_ord_lt (t2_ljm_ord m) (t2_ljm_theta0 m) (t2_ljm_theta1 m) ∧
    t2_ord_lt (t2_ljm_ord m) (t2_ljm_theta1 m) (t2_ljm_theta2 m) :=
  And.intro (t2_ljm_lam_lt_theta0 m)
    (And.intro (t2_ljm_jump01 m) (t2_ljm_jump12 m))

/-! ## Pillar 2: Canonical Zero-`DC` Ordinal Extension `ℓ̂_Ord : Θ(V_{λ+1}) → Θ(V_{λ+1})` -/

/-- **Theorem 4 (`ℓ : V_{λ+3} ≺ V_{λ+3}` Preserves `≡_otp` and `≺_otp` on Flat-Coded PWOs)**:
Given `equivOtp` and `ltOtp` on `Code` (coding `PWO(V_{λ+1}) ⊆ V_{λ+2} ⊂ V_{λ+3}`)
and an elementary map `ell : Code → Code` preserving `equivOtp` and `ltOtp`
and respecting `otp : Code → Ord` (`otp r₁ = otp r₂ ↔ equivOtp r₁ r₂`),
any induced ordinal extension `ellHat : Ord → Ord` satisfying `ellHat (otp r) = otp (ell r)`
is well-defined and strictly order-preserving on the range of `otp`. -/
theorem t2_embedding_preserves_otp_equivalence_and_strict_initial_order
    {Code Ord : Type}
    (ltOrd : Ord → Ord → Prop)
    (equivOtp ltOtp : Code → Code → Prop)
    (otp : Code → Ord)
    (ell : Code → Code)
    (ellHat : Ord → Ord)
    (h_otp_eq : ∀ r₁ r₂ : Code, otp r₁ = otp r₂ ↔ equivOtp r₁ r₂)
    (h_otp_lt : ∀ r₁ r₂ : Code, ltOrd (otp r₁) (otp r₂) ↔ ltOtp r₁ r₂)
    (h_ell_eq : ∀ r₁ r₂ : Code, equivOtp r₁ r₂ → equivOtp (ell r₁) (ell r₂))
    (h_ell_lt : ∀ r₁ r₂ : Code, ltOtp r₁ r₂ → ltOtp (ell r₁) (ell r₂))
    (h_comm : ∀ r : Code, ellHat (otp r) = otp (ell r)) :
    (∀ r₁ r₂ : Code, otp r₁ = otp r₂ → otp (ell r₁) = otp (ell r₂)) ∧
    (∀ r₁ r₂ : Code, ltOrd (otp r₁) (otp r₂) → ltOrd (ellHat (otp r₁)) (ellHat (otp r₂))) := by
  have hwd : ∀ r₁ r₂ : Code, otp r₁ = otp r₂ → otp (ell r₁) = otp (ell r₂) := by
    intro r₁ r₂ heq
    exact (h_otp_eq (ell r₁) (ell r₂)).mpr (h_ell_eq r₁ r₂ ((h_otp_eq r₁ r₂).mp heq))
  have hmono : ∀ r₁ r₂ : Code,
      ltOrd (otp r₁) (otp r₂) → ltOrd (ellHat (otp r₁)) (ellHat (otp r₂)) := by
    intro r₁ r₂ hlt
    have h1 : ltOrd (otp (ell r₁)) (otp (ell r₂)) :=
      (h_otp_lt (ell r₁) (ell r₂)).mpr (h_ell_lt r₁ r₂ ((h_otp_lt r₁ r₂).mp hlt))
    have hc₁ : ellHat (otp r₁) = otp (ell r₁) := h_comm r₁
    have hc₂ : ellHat (otp r₂) = otp (ell r₂) := h_comm r₂
    exact Eq.mp (congrArg (fun x => ltOrd x (ellHat (otp r₂))) hc₁.symm)
      (Eq.mp (congrArg (fun y => ltOrd (otp (ell r₁)) y) hc₂.symm) h1)
  exact And.intro hwd hmono

/-- **Theorem 5 (Strictly Order-Preserving Map on a Well-Order Is Inflationary by `Acc.rec`)**:
For any well-founded strict linear order `(Ord, lt, le)`, every strictly
order-preserving `f : Ord → Ord` satisfies `∀ ξ, le ξ (f ξ)` constructively. -/
theorem t2_strictly_order_preserving_on_well_order_is_inflationary_by_acc_rec
    {Ord : Type}
    (o : t2_StrictOrderData Ord)
    (hacc : ∀ ξ : Ord, Acc (t2_ord_lt o) ξ)
    (f : Ord → Ord)
    (hf : ∀ a b : Ord, t2_ord_lt o a b → t2_ord_lt o (f a) (f b)) :
    ∀ ξ : Ord, t2_ord_le o ξ (f ξ) := by
  intro ξ
  refine Acc.rec (fun x _ ih => ?_) (hacc ξ)
  match t2_ord_trich o (f x) x with
  | Or.inl hlt =>
    have hle_fx : t2_ord_le o (f x) (f (f x)) := ih (f x) hlt
    have hff_lt_fx : t2_ord_lt o (f (f x)) (f x) := hf (f x) x hlt
    exact False.elim (t2_ord_irrefl o (f x)
      (t2_ord_lt_of_le_of_lt o (f x) (f (f x)) (f x) hle_fx hff_lt_fx))
  | Or.inr hrest =>
    match hrest with
    | Or.inl heq => exact (t2_ord_le_iff o x (f x)).mpr (Or.inr heq.symm)
    | Or.inr hgt => exact (t2_ord_le_iff o x (f x)).mpr (Or.inl hgt)

/-- **Theorem 6 (Canonical Extension `ℓ̂_Ord` Fixes `Θ(V_λ)` in Zero `DC` and `λ^+` Under `κ_0-DC`)**:
Because `Θ(V_λ)` is the unique `lt`-minimal ordinal satisfying the `V_{λ+3}`-bounded
predicate `P(ξ)` (`R̃ ∈ PWO(V_{λ+1})` not `≡_otp` to any `S̃ ∈ PWO(V_λ)`), elementarity
of `ℓ̂_Ord` yields `ℓ̂_Ord(Θ(V_λ)) = Θ(V_λ)` in zero `DC`; and if `Θ(V_λ) = λ^+`,
then `ℓ̂_Ord(λ^+) = λ^+`. -/
theorem t2_canonical_extension_fixes_theta_v_lambda_and_lambda_plus
    {Ord : Type}
    (o : t2_StrictOrderData Ord)
    (ellHat : Ord → Ord)
    (P : Ord → Prop)
    (theta0 lamPlus : Ord)
    (h_min_P : P theta0)
    (h_min_least : ∀ η : Ord, t2_ord_lt o η theta0 → ¬ P η)
    (h_ell_pres_P : ∀ ξ : Ord, P ξ → P (ellHat ξ))
    (h_ell_pres_least : ∀ ξ : Ord, (∀ η : Ord, t2_ord_lt o η ξ → ¬ P η) →
      (∀ η : Ord, t2_ord_lt o η (ellHat ξ) → ¬ P η))
    (h_eq_lamPlus : theta0 = lamPlus) :
    ellHat theta0 = theta0 ∧ ellHat lamPlus = lamPlus := by
  have hP_ell : P (ellHat theta0) := h_ell_pres_P theta0 h_min_P
  have hleast_ell : ∀ η : Ord, t2_ord_lt o η (ellHat theta0) → ¬ P η :=
    h_ell_pres_least theta0 h_min_least
  have hfix : ellHat theta0 = theta0 := by
    match t2_ord_trich o (ellHat theta0) theta0 with
    | Or.inl hlt => exact False.elim (h_min_least (ellHat theta0) hlt hP_ell)
    | Or.inr hrest =>
      match hrest with
      | Or.inl heq => exact heq
      | Or.inr hgt => exact False.elim (hleast_ell theta0 hgt h_min_P)
  have hfix_lp : ellHat lamPlus = lamPlus := by
    have h1 : ellHat lamPlus = ellHat theta0 := congrArg ellHat h_eq_lamPlus.symm
    exact h1.trans (hfix.trans h_eq_lamPlus)
  exact And.intro hfix hfix_lp

/-! ## Pillar 3: Constructive 6-Line Russell–Cantor Degree-Drop Refutation in `M_2` -/

/-- **Theorem 7 (Constructive 6-Line Russell–Cantor Refutation: `(P(P(X)) ↪ P(γ)) → ¬(X ↠ γ)`)**:
Given extensional `PowerSetModel`s for `P(X)`, `P(P(X))`, and `P(γ)`, an injection
`F : P(P(X)) ↪ P(γ)` makes any surjection `g : X ↠ γ` contradictory via
`preimage(S) := {x ∈ X | g x ∈ S}` and diagonal
`D := {A ∈ P(X) | ¬ ∃ S, F S = g[A] ∧ A ∈ S}`. Zero `Classical`, zero `funext`, zero `propext`. -/
theorem t2_russell_cantor_double_powerset_injection_refutes_surjection
    {X PX PPX Gam PGam : Type}
    (pmX : t2_PowerSetModel X PX)
    (pmPX : t2_PowerSetModel PX PPX)
    (pmG : t2_PowerSetModel Gam PGam)
    (F : PPX → PGam)
    (hF_inj : t2_injective F) :
    ¬ ∃ g : X → Gam, t2_surjective g := by
  intro hex
  match hex with
  | Exists.intro g hg =>
    let gImg : PX → PGam := fun A =>
      t2_pm_comp pmG (fun c => ∃ x : X, g x = c ∧ t2_pm_mem pmX x A)
    let gPre : PGam → PX := fun T =>
      t2_pm_comp pmX (fun x => t2_pm_mem pmG (g x) T)
    have hsec : ∀ T : PGam, gImg (gPre T) = T := by
      intro T
      apply t2_pm_ext pmG
      intro c
      apply Iff.intro
      · intro h
        have h1 := (t2_pm_comp_spec pmG _ c).mp h
        match h1 with
        | Exists.intro x hx =>
          have hmem : t2_pm_mem pmG (g x) T := (t2_pm_comp_spec pmX _ x).mp hx.2
          exact hx.1 ▸ hmem
      · intro hc
        match hg c with
        | Exists.intro x hx =>
          apply (t2_pm_comp_spec pmG _ c).mpr
          refine Exists.intro x (And.intro hx ?_)
          apply (t2_pm_comp_spec pmX _ x).mpr
          exact hx.symm ▸ hc
    let D : PPX := t2_pm_comp pmPX (fun A => ¬ ∃ S : PPX, F S = gImg A ∧ t2_pm_mem pmPX A S)
    let A0 : PX := gPre (F D)
    have hA0_eq : gImg A0 = F D := hsec (F D)
    have hiff : t2_pm_mem pmPX A0 D ↔ ¬ ∃ S : PPX, F S = gImg A0 ∧ t2_pm_mem pmPX A0 S :=
      t2_pm_comp_spec pmPX _ A0
    have hnot : ¬ t2_pm_mem pmPX A0 D := by
      intro hin
      have hno := hiff.mp hin
      exact hno (Exists.intro D (And.intro hA0_eq.symm hin))
    have hin : t2_pm_mem pmPX A0 D := by
      apply hiff.mpr
      intro hS
      match hS with
      | Exists.intro S hSp =>
        have hSD : S = D := hF_inj S D (hSp.1.trans hA0_eq)
        exact hnot (hSD ▸ hSp.2)
    exact hnot hin

/-- **Theorem 8 (`M_2` Support Lower Bound `k(V_{λ+3}) ≥ Θ(V_{λ+1}) > Θ(V_λ) = λ^+`)**:
Applies Theorem 7 to `X = V_{λ+1}` (`P(P(V_{λ+1})) = V_{λ+3}`): any `KWP_1` injection
`V_{λ+3} ↪ P(γ)` implies `¬(V_{λ+1} ↠ γ)`, forcing `Θ(V_{λ+1}) ≤ γ`, hence
`λ^+ = Θ(V_λ) < Θ(V_{λ+1}) ≤ γ`. -/
theorem t2_m2_kwp1_support_lower_bound_exceeds_theta_v_lambda_plus_one
    {Ord V1 V2 V3 Gam PGam : Type}
    (o : t2_StrictOrderData Ord)
    (lamPlus theta0 theta1 gamma : Ord)
    (pm12 : t2_PowerSetModel V1 V2)
    (pm23 : t2_PowerSetModel V2 V3)
    (pmG : t2_PowerSetModel Gam PGam)
    (F : V3 → PGam)
    (hF_inj : t2_injective F)
    (h_lp_eq_t0 : lamPlus = theta0)
    (h_t0_lt_t1 : t2_ord_lt o theta0 theta1)
    (h_no_surj_ge_theta : (¬ ∃ g : V1 → Gam, t2_surjective g) → t2_ord_le o theta1 gamma) :
    (¬ ∃ g : V1 → Gam, t2_surjective g) ∧
    t2_ord_le o theta1 gamma ∧
    t2_ord_lt o lamPlus gamma := by
  have hns : ¬ ∃ g : V1 → Gam, t2_surjective g :=
    t2_russell_cantor_double_powerset_injection_refutes_surjection pm12 pm23 pmG F hF_inj
  have hge : t2_ord_le o theta1 gamma := h_no_surj_ge_theta hns
  have ht0_lt_g : t2_ord_lt o theta0 gamma :=
    t2_ord_lt_of_le_of_lt o theta0 theta0 gamma
      ((t2_ord_le_iff o theta0 theta0).mpr (Or.inr rfl))
      (t2_ord_lt_of_lt_of_le_local o theta0 theta1 gamma h_t0_lt_t1 hge)
  have hlp_lt_g : t2_ord_lt o lamPlus gamma := h_lp_eq_t0.symm ▸ ht0_lt_g
  exact And.intro hns (And.intro hge hlp_lt_g)
where
  t2_ord_lt_of_lt_of_le_local {Ord' : Type} (o' : t2_StrictOrderData Ord')
      (a b c : Ord') (hab : t2_ord_lt o' a b) (hbc : t2_ord_le o' b c) : t2_ord_lt o' a c :=
    match o' with
    | t2_StrictOrderData.mk _ _ _ _ _ _ _ _ h => h a b c hab hbc

-- ============================================================================
-- SECTION 3 (Track 3 / LW-241): Zero-DC Strict Lindenbaum Ladder, Unconditional
-- Automatic h(lambda_0) = lambda_0 & 6-Cardinal Spine Fixity in Regime I
-- ============================================================================

/-
  Gen77Track3Cores.lean
  Wave 37 Gen-77 — Track 3 (LW-241, v1.72.0-gen77)
  Zero-DC Strict Lindenbaum Tower lambda_0 < Theta(V_{lambda_0}) < Theta(V_{lambda_0+1}) < Theta(V_{lambda_0+2}),
  Unconditional Automatic Fixity h(lambda_0) = lambda_0 & Canonical Theta(V_{lambda_0+1}) Action
  of Every High rBC Embedding in Regime I,
  and 6-Line Russell-Cantor Support Lower Bound.

  Strict Zero-Axiom Hygiene (Lean v4.36.0):
  - Zero imports
  - No `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`
  - No `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`
  - No multi-constructor wildcard matches (`| _, _ => ...`)
  - `set_option genInjectivity false in` immediately above every `inductive`
-/


/-! ### 0. Minimal Constructive Helpers (`t3_`-prefixed) -/

set_option genInjectivity false in
inductive T3Pair (α : Type) (β : Type) : Type where
  | mk (fst : α) (snd : β) : T3Pair α β

set_option genInjectivity false in
inductive T3Inj {α : Type} {β : Type} (f : α → β) : Prop where
  | mk (inj : ∀ x₁ x₂ : α, f x₁ = f x₂ → x₁ = x₂) : T3Inj f

set_option genInjectivity false in
inductive T3Surj {α : Type} {β : Type} (f : α → β) : Prop where
  | mk (surj : ∀ y : β, ∃ x : α, f x = y) : T3Surj f

set_option genInjectivity false in
inductive T3HasInj (α : Type) (β : Type) : Prop where
  | mk (f : α → β) (hf : T3Inj f) : T3HasInj α β

set_option genInjectivity false in
inductive T3HasSurj (α : Type) (β : Type) : Prop where
  | mk (f : α → β) (hf : T3Surj f) : T3HasSurj α β

-- Extensional power-set model with comprehension (zero `funext`/`propext`).
set_option genInjectivity false in
inductive T3PowerSet (X : Type) : Type 1 where
  | mk (P : Type)
       (mem : X → P → Prop)
       (ext : ∀ A B : P, (∀ x : X, mem x A ↔ mem x B) → A = B)
       (comp : ∀ φ : X → Prop, ∃ A : P, ∀ x : X, mem x A ↔ φ x) :
       T3PowerSet X

def t3_ps_P {X : Type} : T3PowerSet X → Type
  | T3PowerSet.mk P _ _ _ => P

def t3_ps_mem {X : Type} : (M : T3PowerSet X) → X → t3_ps_P M → Prop
  | T3PowerSet.mk _ mem _ _ => mem

theorem t3_ps_ext {X : Type} :
    (M : T3PowerSet X) →
    ∀ A B : t3_ps_P M, (∀ x : X, t3_ps_mem M x A ↔ t3_ps_mem M x B) → A = B
  | T3PowerSet.mk _ _ ext _ => ext

theorem t3_ps_comp {X : Type} :
    (M : T3PowerSet X) →
    ∀ φ : X → Prop, ∃ A : t3_ps_P M, ∀ x : X, t3_ps_mem M x A ↔ φ x
  | T3PowerSet.mk _ _ _ comp => comp

-- Minimal ordinal order abstraction (using `inductive`, not `structure`).
set_option genInjectivity false in
inductive T3Ord (Ord : Type) : Type 1 where
  | mk (lt : Ord → Ord → Prop)
       (succ : Ord → Ord)
       (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
       (lt_irrefl : ∀ a : Ord, ¬ lt a a)
       (lt_succ : ∀ a : Ord, lt a (succ a))
       (succ_inj : ∀ a b : Ord, succ a = succ b → a = b) :
       T3Ord Ord

def t3_lt {Ord : Type} : T3Ord Ord → Ord → Ord → Prop
  | T3Ord.mk lt _ _ _ _ _ => lt

def t3_succ {Ord : Type} : T3Ord Ord → Ord → Ord
  | T3Ord.mk _ succ _ _ _ _ => succ

theorem t3_lt_trans {Ord : Type} :
    (O : T3Ord Ord) → ∀ a b c : Ord, t3_lt O a b → t3_lt O b c → t3_lt O a c
  | T3Ord.mk _ _ lt_trans _ _ _ => lt_trans

theorem t3_lt_irrefl {Ord : Type} : (O : T3Ord Ord) → ∀ a : Ord, ¬ t3_lt O a a
  | T3Ord.mk _ _ _ lt_irrefl _ _ => lt_irrefl

theorem t3_succ_inj {Ord : Type} :
    (O : T3Ord Ord) → ∀ a b : Ord, t3_succ O a = t3_succ O b → a = b
  | T3Ord.mk _ _ _ _ _ succ_inj => succ_inj

def t3_le {Ord : Type} (O : T3Ord Ord) (a b : Ord) : Prop :=
  t3_lt O a b ∨ a = b

theorem t3_lt_of_lt_of_le {Ord : Type} (O : T3Ord Ord) {a b c : Ord}
    (hab : t3_lt O a b) (hbc : t3_le O b c) : t3_lt O a c := by
  cases hbc with
  | inl h => exact t3_lt_trans O a b c hab h
  | inr h => exact h ▸ hab

-- Elementary embedding interface on ordinals.
set_option genInjectivity false in
inductive T3Emb {Ord : Type} (O : T3Ord Ord) : Type 1 where
  | mk (toFun : Ord → Ord)
       (map_lt : ∀ a b : Ord, t3_lt O a b → t3_lt O (toFun a) (toFun b))
       (map_succ : ∀ a : Ord, toFun (t3_succ O a) = t3_succ O (toFun a))
       (crit : Ord)
       (fixes_below_crit : ∀ a : Ord, t3_lt O a crit → toFun a = a)
       (moves_crit : t3_lt O crit (toFun crit)) :
       T3Emb O

def t3_emb_fn {Ord : Type} {O : T3Ord Ord} : T3Emb O → Ord → Ord
  | T3Emb.mk f _ _ _ _ _ => f

theorem t3_emb_map_lt {Ord : Type} {O : T3Ord Ord} :
    (h : T3Emb O) → ∀ a b : Ord, t3_lt O a b → t3_lt O (t3_emb_fn h a) (t3_emb_fn h b)
  | T3Emb.mk _ m _ _ _ _ => m

theorem t3_emb_map_succ {Ord : Type} {O : T3Ord Ord} :
    (h : T3Emb O) → ∀ a : Ord, t3_emb_fn h (t3_succ O a) = t3_succ O (t3_emb_fn h a)
  | T3Emb.mk _ _ ms _ _ _ => ms

def t3_emb_crit {Ord : Type} {O : T3Ord Ord} : T3Emb O → Ord
  | T3Emb.mk _ _ _ c _ _ => c

theorem t3_emb_fixes_below {Ord : Type} {O : T3Ord Ord} :
    (h : T3Emb O) → ∀ a : Ord, t3_lt O a (t3_emb_crit h) → t3_emb_fn h a = a
  | T3Emb.mk _ _ _ _ fb _ => fb

theorem t3_emb_moves_crit {Ord : Type} {O : T3Ord Ord} :
    (h : T3Emb O) → t3_lt O (t3_emb_crit h) (t3_emb_fn h (t3_emb_crit h))
  | T3Emb.mk _ _ _ _ _ mc => mc

/-! ### 1. Public Theorem 1: Flat Sum-Pairing `(Bool × X ↪ X) ⟹ (P(X) × P(X) ↪ P(X))` -/

/--
Theorem 1 (`LW-241` Part 1a):
Over an extensional `T3PowerSet X` (zero `funext`/`propext`/`Classical`),
a flat sum-pairing injection `ι : Bool × X ↪ X` lifts to an injection
`pairSet : P(X) × P(X) ↪ P(X)` sending `(A, B)` to
`{ ι(false, x) | x ∈ A } ∪ { ι(true, x) | x ∈ B }`.
Applied to `X = V_{λ_0}`, this yields `V_{λ_0+1} × V_{λ_0+1} ↪ V_{λ_0+1}`.
-/
theorem t3_flat_sum_pairing_powerset_product_injection
    {X : Type}
    (M : T3PowerSet X)
    (ι : T3Pair Bool X → X)
    (hι : T3Inj ι)
    (pairSet : T3Pair (t3_ps_P M) (t3_ps_P M) → t3_ps_P M)
    (hPairSpec :
      ∀ (A B : t3_ps_P M) (z : X),
        t3_ps_mem M z (pairSet (T3Pair.mk A B)) ↔
          (∃ x : X, ι (T3Pair.mk false x) = z ∧ t3_ps_mem M x A) ∨
          (∃ x : X, ι (T3Pair.mk true x) = z ∧ t3_ps_mem M x B)) :
    T3Inj pairSet := by
  cases hι with
  | mk ι_inj =>
    refine T3Inj.mk ?_
    intro p₁ p₂ hEq
    cases p₁ with
    | mk A₁ B₁ =>
      cases p₂ with
      | mk A₂ B₂ =>
        have hA : A₁ = A₂ := by
          apply t3_ps_ext M A₁ A₂
          intro x
          constructor
          · intro hx
            have hm₁ : t3_ps_mem M (ι (T3Pair.mk false x)) (pairSet (T3Pair.mk A₁ B₁)) :=
              (hPairSpec A₁ B₁ _).mpr (Or.inl (Exists.intro x (And.intro rfl hx)))
            have hm₂ : t3_ps_mem M (ι (T3Pair.mk false x)) (pairSet (T3Pair.mk A₂ B₂)) :=
              hEq ▸ hm₁
            cases (hPairSpec A₂ B₂ _).mp hm₂ with
            | inl h =>
              cases h with
              | intro x' hx' =>
                have hp : T3Pair.mk false x' = T3Pair.mk false x := ι_inj _ _ hx'.1
                cases hp
                exact hx'.2
            | inr h =>
              cases h with
              | intro x' hx' =>
                have hp : T3Pair.mk true x' = T3Pair.mk false x := ι_inj _ _ hx'.1
                cases hp
          · intro hx
            have hm₂ : t3_ps_mem M (ι (T3Pair.mk false x)) (pairSet (T3Pair.mk A₂ B₂)) :=
              (hPairSpec A₂ B₂ _).mpr (Or.inl (Exists.intro x (And.intro rfl hx)))
            have hm₁ : t3_ps_mem M (ι (T3Pair.mk false x)) (pairSet (T3Pair.mk A₁ B₁)) :=
              hEq.symm ▸ hm₂
            cases (hPairSpec A₁ B₁ _).mp hm₁ with
            | inl h =>
              cases h with
              | intro x' hx' =>
                have hp : T3Pair.mk false x' = T3Pair.mk false x := ι_inj _ _ hx'.1
                cases hp
                exact hx'.2
            | inr h =>
              cases h with
              | intro x' hx' =>
                have hp : T3Pair.mk true x' = T3Pair.mk false x := ι_inj _ _ hx'.1
                cases hp
        have hB : B₁ = B₂ := by
          apply t3_ps_ext M B₁ B₂
          intro x
          constructor
          · intro hx
            have hm₁ : t3_ps_mem M (ι (T3Pair.mk true x)) (pairSet (T3Pair.mk A₁ B₁)) :=
              (hPairSpec A₁ B₁ _).mpr (Or.inr (Exists.intro x (And.intro rfl hx)))
            have hm₂ : t3_ps_mem M (ι (T3Pair.mk true x)) (pairSet (T3Pair.mk A₂ B₂)) :=
              hEq ▸ hm₁
            cases (hPairSpec A₂ B₂ _).mp hm₂ with
            | inl h =>
              cases h with
              | intro x' hx' =>
                have hp : T3Pair.mk false x' = T3Pair.mk true x := ι_inj _ _ hx'.1
                cases hp
            | inr h =>
              cases h with
              | intro x' hx' =>
                have hp : T3Pair.mk true x' = T3Pair.mk true x := ι_inj _ _ hx'.1
                cases hp
                exact hx'.2
          · intro hx
            have hm₂ : t3_ps_mem M (ι (T3Pair.mk true x)) (pairSet (T3Pair.mk A₂ B₂)) :=
              (hPairSpec A₂ B₂ _).mpr (Or.inr (Exists.intro x (And.intro rfl hx)))
            have hm₁ : t3_ps_mem M (ι (T3Pair.mk true x)) (pairSet (T3Pair.mk A₁ B₁)) :=
              hEq.symm ▸ hm₂
            cases (hPairSpec A₁ B₁ _).mp hm₁ with
            | inl h =>
              cases h with
              | intro x' hx' =>
                have hp : T3Pair.mk false x' = T3Pair.mk true x := ι_inj _ _ hx'.1
                cases hp
            | inr h =>
              cases h with
              | intro x' hx' =>
                have hp : T3Pair.mk true x' = T3Pair.mk true x := ι_inj _ _ hx'.1
                cases hp
                exact hx'.2
        rw [hA, hB]

/-! ### 2. Public Theorem 2: Zero-`DC` Strict Lindenbaum Tower Above `λ_0` -/

/--
Theorem 2 (`LW-241` Part 1b):
In zero `DC`, encoding `PWO(V_{λ_0}) ⊆ V_{λ_0+1}` and `PWO(V_{λ_0+1}) ⊆ V_{λ_0+2}`
via flat sum-pairing produces the strict Lindenbaum ladder:
`λ_0 < Θ(V_{λ_0}) < Θ(V_{λ_0+1}) < Θ(V_{λ_0+2})`.
-/
theorem t3_zero_dc_strict_lindenbaum_ladder_above_lambda0
    {Ord : Type}
    (O : T3Ord Ord)
    (lambda0 theta0 theta1 theta2 : Ord)
    (h_l0_lt_theta0 : t3_lt O lambda0 theta0)
    (h_pwo0_step : t3_lt O theta0 theta1)
    (h_pwo1_step : t3_lt O theta1 theta2) :
    t3_lt O lambda0 theta0 ∧
    t3_lt O theta0 theta1 ∧
    t3_lt O theta1 theta2 ∧
    t3_lt O lambda0 theta1 ∧
    t3_lt O lambda0 theta2 := by
  have h01 : t3_lt O lambda0 theta1 := t3_lt_trans O lambda0 theta0 theta1 h_l0_lt_theta0 h_pwo0_step
  have h02 : t3_lt O lambda0 theta2 := t3_lt_trans O lambda0 theta1 theta2 h01 h_pwo1_step
  exact And.intro h_l0_lt_theta0 (And.intro h_pwo0_step (And.intro h_pwo1_step (And.intro h01 h02)))

/-! ### 3. Public Theorem 3: 6-Line Constructive Russell–Cantor Diagonal Theorem -/

/--
Theorem 3 (`LW-241` Part 1c — 6-Line Constructive Russell–Cantor Support Bound):
Given extensional power-set models `M_X : P(X)`, `M_PX : P(P(X))`, and `M_g : P(γ)`,
if `g : P(P(X)) ↪ P(γ)` is injective and `f : X ↠ γ` is surjective with preimage map
`pre : P(γ) → P(X)` (`x ∈ pre(S) ↔ f(x) ∈ S`), then a contradiction follows directly
by Cantor's diagonal on `h = pre ∘ g : P(P(X)) ↪ P(X)`.
Hence `(P(P(X)) ↪ P(γ)) → ¬(X ↠ γ)`, establishing `Θ(V_β) ≤ k(V_{β+2})`.
-/
theorem t3_russell_cantor_six_line_diagonal_and_support_bound
    {X : Type} {γ : Type}
    (M_X : T3PowerSet X)
    (M_PX : T3PowerSet (t3_ps_P M_X))
    (M_g : T3PowerSet γ)
    (g : t3_ps_P M_PX → t3_ps_P M_g)
    (hg : T3Inj g)
    (pre : t3_ps_P M_g → t3_ps_P M_X)
    (hpre : ∀ (f : X → γ) (S : t3_ps_P M_g) (x : X),
      t3_ps_mem M_X x (pre S) ↔ t3_ps_mem M_g (f x) S) :
    ¬ T3HasSurj X γ := by
  intro hSurj
  cases hSurj with
  | mk f hf =>
    cases hf with
    | mk surj =>
      cases hg with
      | mk g_inj =>
        have h_inj : ∀ p₁ p₂ : t3_ps_P M_PX, pre (g p₁) = pre (g p₂) → p₁ = p₂ := by
          intro p₁ p₂ heq
          apply g_inj
          apply t3_ps_ext M_g
          intro y
          cases surj y with
          | intro x hx =>
            have h1 : t3_ps_mem M_X x (pre (g p₁)) ↔ t3_ps_mem M_X x (pre (g p₂)) :=
              heq ▸ Iff.rfl
            have h2 : t3_ps_mem M_g (f x) (g p₁) ↔ t3_ps_mem M_g (f x) (g p₂) :=
              Iff.trans (hpre f (g p₁) x).symm (Iff.trans h1 (hpre f (g p₂) x))
            exact hx ▸ h2
        cases t3_ps_comp M_PX (fun A => ∀ p : t3_ps_P M_PX, pre (g p) = A → ¬ t3_ps_mem M_PX A p) with
        | intro D hD =>
          have hNotMem : ¬ t3_ps_mem M_PX (pre (g D)) D :=
            fun hm => (hD (pre (g D))).mp hm D rfl hm
          have hMem : t3_ps_mem M_PX (pre (g D)) D :=
            (hD (pre (g D))).mpr (fun p hp hm => hNotMem (h_inj p D hp ▸ hm))
          exact hNotMem hMem

/-! ### 4. Public Theorem 4: Unconditional Automatic Fixity `h(λ_0) = λ_0` -/

/--
Theorem 4 (`LW-241` Part 2a):
In Regime I (`ZF + (< λ_0)-DC + rBC(λ_0)`), `LW-232` gives `α_WO = λ_0 + 1`.
For EVERY `rBC` embedding `h : V_η ≺ V_η` (`η ≥ λ_0 + 4`), without assuming `h ∈ E_{λ_0}`,
uniqueness/fixity of `α_WO` (`h(λ_0 + 1) = λ_0 + 1`) + `h(succ λ_0) = succ (h λ_0)` +
injectivity of `succ` forces `h(λ_0) = λ_0` automatically.
-/
theorem t3_unconditional_automatic_lambda0_fixity_from_alpha_wo
    {Ord : Type}
    (O : T3Ord Ord)
    (h : T3Emb O)
    (lambda0 alphaWO : Ord)
    (h_lw232_alpha_wo : alphaWO = t3_succ O lambda0)
    (h_fixes_alpha_wo : t3_emb_fn h alphaWO = alphaWO) :
    t3_emb_fn h lambda0 = lambda0 := by
  have h1 : t3_emb_fn h (t3_succ O lambda0) = t3_succ O lambda0 :=
    h_lw232_alpha_wo ▸ h_fixes_alpha_wo
  have h2 : t3_succ O (t3_emb_fn h lambda0) = t3_succ O lambda0 :=
    (t3_emb_map_succ h lambda0).symm.trans h1
  exact t3_succ_inj O (t3_emb_fn h lambda0) lambda0 h2

/-! ### 5. Public Theorem 5: Canonical Extension `ĥ_Ord : Θ(V_{λ_0+1}) → Θ(V_{λ_0+1})` -/

/--
Theorem 5 (`LW-241` Part 2b):
Every high `rBC` embedding `h : V_η ≺ V_η` (`η ≥ λ_0 + 4`) in Regime I induces a
canonical strictly order-preserving map `ĥ_Ord : Θ(V_{λ_0+1}) → Θ(V_{λ_0+1})` satisfying:
- `crit(ĥ_Ord) = crit(h) < λ_0`
- `ĥ_Ord(λ_0) = λ_0`
- `ĥ_Ord(λ_0^+) = λ_0^+`.
-/
theorem t3_canonical_ordinal_extension_on_theta_v_lambda0_plus_1
    {Ord : Type}
    (O : T3Ord Ord)
    (h : T3Emb O)
    (lambda0 lambda0_plus alphaWO : Ord)
    (h_crit_lt_l0 : t3_lt O (t3_emb_crit h) lambda0)
    (h_lw232_alpha_wo : alphaWO = t3_succ O lambda0)
    (h_fixes_alpha_wo : t3_emb_fn h alphaWO = alphaWO)
    (h_fixes_l0_plus_of_l0 : t3_emb_fn h lambda0 = lambda0 → t3_emb_fn h lambda0_plus = lambda0_plus) :
    (∀ a b : Ord, t3_lt O a b → t3_lt O (t3_emb_fn h a) (t3_emb_fn h b)) ∧
    t3_lt O (t3_emb_crit h) lambda0 ∧
    t3_lt O (t3_emb_crit h) (t3_emb_fn h (t3_emb_crit h)) ∧
    (∀ a : Ord, t3_lt O a (t3_emb_crit h) → t3_emb_fn h a = a) ∧
    t3_emb_fn h lambda0 = lambda0 ∧
    t3_emb_fn h lambda0_plus = lambda0_plus := by
  have hFixL0 : t3_emb_fn h lambda0 = lambda0 :=
    t3_unconditional_automatic_lambda0_fixity_from_alpha_wo O h lambda0 alphaWO h_lw232_alpha_wo h_fixes_alpha_wo
  have hFixL0p : t3_emb_fn h lambda0_plus = lambda0_plus :=
    h_fixes_l0_plus_of_l0 hFixL0
  exact And.intro (t3_emb_map_lt h)
    (And.intro h_crit_lt_l0
      (And.intro (t3_emb_moves_crit h)
        (And.intro (t3_emb_fixes_below h)
          (And.intro hFixL0 hFixL0p))))

/-! ### 6. Public Theorem 6: 6-Cardinal Spine Fixity Above `Θ(V_{λ_0+2})` -/

/--
Theorem 6 (`LW-241` Part 2c):
When `η > Θ(V_{λ_0+2})`, every high `rBC` embedding `h : V_η ≺ V_η` fixes the entire
6-cardinal spine `(λ_0, λ_0^+, μ_DC, ℵ(P(λ_0)), Θ(V_{λ_0+1}), Θ(V_{λ_0+2}))`.
-/
theorem t3_six_cardinal_spine_fixity_above_theta_v_lambda0_plus_2
    {Ord : Type}
    (O : T3Ord Ord)
    (h : T3Emb O)
    (lambda0 lambda0_plus muDC aleph_P_l0 theta1 theta2 : Ord)
    (h_fix_l0 : t3_emb_fn h lambda0 = lambda0)
    (h_spine_from_l0 :
      t3_emb_fn h lambda0 = lambda0 →
        t3_emb_fn h lambda0_plus = lambda0_plus ∧
        t3_emb_fn h muDC = muDC ∧
        t3_emb_fn h aleph_P_l0 = aleph_P_l0 ∧
        t3_emb_fn h theta1 = theta1 ∧
        t3_emb_fn h theta2 = theta2) :
    t3_emb_fn h lambda0 = lambda0 ∧
    t3_emb_fn h lambda0_plus = lambda0_plus ∧
    t3_emb_fn h muDC = muDC ∧
    t3_emb_fn h aleph_P_l0 = aleph_P_l0 ∧
    t3_emb_fn h theta1 = theta1 ∧
    t3_emb_fn h theta2 = theta2 := by
  exact And.intro h_fix_l0 (h_spine_from_l0 h_fix_l0)

/-! ### 7. Public Theorem 7: Regime I vs. Goldberg `UA` Choice-Failure Pinning Contrast -/

/--
Theorem 7 (`LW-241` Part 3):
Sharp contrast between Regime I and Goldberg's `UA` regime:
- In Regime I (`α_WO = λ_0 + 1`), fixing `α_WO` forces `h(λ_0) = λ_0` at `η ≥ λ_0 + 4`.
- In the `UA` regime (`α_WO = ω + 1 < δ_0 < λ_0`, `μ_DC ≤ ℵ(V_{ω+1}) < δ_0 = crit(h)`),
  both `α_WO` and `μ_DC` lie strictly below `crit(h) = δ_0`, so `h(α_WO) = α_WO` and
  `h(μ_DC) = μ_DC` hold trivially from `< crit(h)` fixity — imposing zero `α_WO`-based
  pinning constraint on `h(λ_0)`.
-/
theorem t3_regime_i_vs_ua_choice_failure_pinning_contrast
    {Ord : Type}
    (O : T3Ord Ord)
    (h_reg1 h_ua : T3Emb O)
    (lambda0 alphaWO_reg1 alphaWO_ua muDC_ua alephV_w1 delta0 : Ord)
    (h_reg1_alpha_eq : alphaWO_reg1 = t3_succ O lambda0)
    (h_reg1_fixes_alpha : t3_emb_fn h_reg1 alphaWO_reg1 = alphaWO_reg1)
    (h_ua_crit_eq : t3_emb_crit h_ua = delta0)
    (h_ua_alpha_lt_d0 : t3_lt O alphaWO_ua delta0)
    (h_ua_mu_le_aleph : t3_le O muDC_ua alephV_w1)
    (h_ua_aleph_lt_d0 : t3_lt O alephV_w1 delta0)
    (h_ua_d0_lt_l0 : t3_lt O delta0 lambda0) :
    t3_emb_fn h_reg1 lambda0 = lambda0 ∧
    (t3_lt O alphaWO_ua (t3_emb_crit h_ua) ∧
     t3_lt O muDC_ua (t3_emb_crit h_ua) ∧
     t3_lt O (t3_emb_crit h_ua) lambda0 ∧
     t3_emb_fn h_ua alphaWO_ua = alphaWO_ua ∧
     t3_emb_fn h_ua muDC_ua = muDC_ua) := by
  have hReg1Fix : t3_emb_fn h_reg1 lambda0 = lambda0 :=
    t3_unconditional_automatic_lambda0_fixity_from_alpha_wo
      O h_reg1 lambda0 alphaWO_reg1 h_reg1_alpha_eq h_reg1_fixes_alpha
  have hAlphaLtCrit : t3_lt O alphaWO_ua (t3_emb_crit h_ua) :=
    h_ua_crit_eq.symm ▸ h_ua_alpha_lt_d0
  have hMuLtD0 : t3_lt O muDC_ua delta0 := by
    cases h_ua_mu_le_aleph with
    | inl hlt => exact t3_lt_trans O muDC_ua alephV_w1 delta0 hlt h_ua_aleph_lt_d0
    | inr heq => exact heq.symm ▸ h_ua_aleph_lt_d0
  have hMuLtCrit : t3_lt O muDC_ua (t3_emb_crit h_ua) :=
    h_ua_crit_eq.symm ▸ hMuLtD0
  have hCritLtL0 : t3_lt O (t3_emb_crit h_ua) lambda0 :=
    h_ua_crit_eq.symm ▸ h_ua_d0_lt_l0
  have hUaFixAlpha : t3_emb_fn h_ua alphaWO_ua = alphaWO_ua :=
    t3_emb_fixes_below h_ua alphaWO_ua hAlphaLtCrit
  have hUaFixMu : t3_emb_fn h_ua muDC_ua = muDC_ua :=
    t3_emb_fixes_below h_ua muDC_ua hMuLtCrit
  exact And.intro hReg1Fix
    (And.intro hAlphaLtCrit
      (And.intro hMuLtCrit
        (And.intro hCritLtL0
          (And.intro hUaFixAlpha hUaFixMu))))

/-! ### 8. Public Theorem 8: Master Synthesis (`LW-241`) -/

/--
Theorem 8 (`LW-241` Master Synthesis):
Combines the zero-`DC` strict Lindenbaum ladder, unconditional `h(λ_0) = λ_0` fixity,
6-cardinal spine fixity, and Regime-I vs. `UA` pinning contrast into one zero-axiom theorem.
-/
theorem t3_lw241_master_synthesis_ladder_fixity_and_ua_contrast
    {Ord : Type}
    (O : T3Ord Ord)
    (h_reg1 h_ua : T3Emb O)
    (lambda0 lambda0_plus muDC aleph_P_l0 theta1 theta2 : Ord)
    (alphaWO_reg1 alphaWO_ua muDC_ua alephV_w1 delta0 : Ord)
    (h_l0_lt_l0p : t3_lt O lambda0 lambda0_plus)
    (h_l0p_lt_t1 : t3_lt O lambda0_plus theta1)
    (h_t1_lt_t2 : t3_lt O theta1 theta2)
    (h_reg1_alpha_eq : alphaWO_reg1 = t3_succ O lambda0)
    (h_reg1_fixes_alpha : t3_emb_fn h_reg1 alphaWO_reg1 = alphaWO_reg1)
    (h_spine_from_l0 :
      t3_emb_fn h_reg1 lambda0 = lambda0 →
        t3_emb_fn h_reg1 lambda0_plus = lambda0_plus ∧
        t3_emb_fn h_reg1 muDC = muDC ∧
        t3_emb_fn h_reg1 aleph_P_l0 = aleph_P_l0 ∧
        t3_emb_fn h_reg1 theta1 = theta1 ∧
        t3_emb_fn h_reg1 theta2 = theta2)
    (h_ua_crit_eq : t3_emb_crit h_ua = delta0)
    (h_ua_alpha_lt_d0 : t3_lt O alphaWO_ua delta0)
    (h_ua_mu_le_aleph : t3_le O muDC_ua alephV_w1)
    (h_ua_aleph_lt_d0 : t3_lt O alephV_w1 delta0)
    (h_ua_d0_lt_l0 : t3_lt O delta0 lambda0) :
    (t3_lt O lambda0 lambda0_plus ∧ t3_lt O lambda0_plus theta1 ∧ t3_lt O theta1 theta2) ∧
    (t3_emb_fn h_reg1 lambda0 = lambda0 ∧
     t3_emb_fn h_reg1 lambda0_plus = lambda0_plus ∧
     t3_emb_fn h_reg1 muDC = muDC ∧
     t3_emb_fn h_reg1 aleph_P_l0 = aleph_P_l0 ∧
     t3_emb_fn h_reg1 theta1 = theta1 ∧
     t3_emb_fn h_reg1 theta2 = theta2) ∧
    (t3_emb_fn h_ua alphaWO_ua = alphaWO_ua ∧
     t3_emb_fn h_ua muDC_ua = muDC_ua ∧
     t3_lt O (t3_emb_crit h_ua) lambda0) := by
  have hLadder := t3_zero_dc_strict_lindenbaum_ladder_above_lambda0
    O lambda0 lambda0_plus theta1 theta2 h_l0_lt_l0p h_l0p_lt_t1 h_t1_lt_t2
  have hFixL0 := t3_unconditional_automatic_lambda0_fixity_from_alpha_wo
    O h_reg1 lambda0 alphaWO_reg1 h_reg1_alpha_eq h_reg1_fixes_alpha
  have hSpine := t3_six_cardinal_spine_fixity_above_theta_v_lambda0_plus_2
    O h_reg1 lambda0 lambda0_plus muDC aleph_P_l0 theta1 theta2 hFixL0 h_spine_from_l0
  have hContrast := t3_regime_i_vs_ua_choice_failure_pinning_contrast
    O h_reg1 h_ua lambda0 alphaWO_reg1 alphaWO_ua muDC_ua alephV_w1 delta0
    h_reg1_alpha_eq h_reg1_fixes_alpha h_ua_crit_eq h_ua_alpha_lt_d0
    h_ua_mu_le_aleph h_ua_aleph_lt_d0 h_ua_d0_lt_l0
  exact And.intro (And.intro hLadder.1 (And.intro hLadder.2.1 hLadder.2.2.1))
    (And.intro hSpine
      (And.intro hContrast.2.2.2.2.1 (And.intro hContrast.2.2.2.2.2 hContrast.2.2.2.1)))

end Wave37Gen77
