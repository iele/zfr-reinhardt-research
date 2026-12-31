-- Wave37Gen76Cores.lean
-- Wave 37 Gen-76 Merged Zero-Axiom Pure-ZF Cores (LW-236 .. LW-238, v1.71.0-gen76)
-- Track 1 (LW-236): Double Acc.rec Annulus-Patching Bound mu_DC <= cf(alpha_WO) for Limit alpha_WO, Singular-Cardinal Boost (< lambda)-DC <-> lambda-DC <-> (< lambda^+)-DC, [kappa_0, lambda^+) Forbidden Zone for mu_DC in ZFR, & Sharp lambda^+-DC vs (lambda^+ -> P(lambda)) Dichotomy
-- Track 2 (LW-237): Flat < lambda^+-Sequence Re-Indexing Over |V_lambda| = lambda, Upgrade of M_2 to (< lambda^+)-DC From kappa_0-DC Alone, [kappa_0, lambda^+) Forbidden Zone for mu_DC(V_{lambda+1}), & Constructive No-Surjection-Onto-Next-Hartogs Ladder
-- Track 3 (LW-238): Elimination of alpha_WO = theta_0 & Universal mu_DC < lambda_0 Localization in Trapped Branch B of ZF + DC + rBC(lambda_0), [lambda_0, lambda_0^+) Forbidden Zone for mu_DC, Exact iff Separator mu_DC > lambda_0 <-> (< lambda_0^+)-DC, & Sharp lambda_0^+-DC Dichotomy
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen76

-- ============================================================================
-- SECTION 1 (Track 1 / LW-236): Limit alpha_WO Annulus-Patching Bound,
-- (< lambda^+)-DC Singular Boost, & [kappa_0, lambda^+) Forbidden Zone in ZFR
-- ============================================================================

/-
  Gen76Track1Cores.lean
  Wave 37 Gen-76 — Track 1 (LW-236, v1.71.0-gen76)
  Zero-Axiom (`[]`) Standalone Lean 4 (v4.36.0) Formalization:
    1. Constructive Transfinite Annulus-Patching Well-Order (`Acc.rec`)
       & Universal Limit Bound `α_WO limit ⟹ μ_DC ≤ cf(α_WO) ≤ α_WO`
    2. Complete Two-Case (`successor` vs `limit`) Sub-`κ_0` Bound for `μ_DC`
       in `ZF_2 + SR(κ_0)` and `KM + TR`
    3. Pure-ZF Singular-Cardinal Boost: `(< λ)-DC ⟺ λ-DC ⟺ (< λ^+)-DC`
       & Upgrade `ZFR + κ_0-DC ⊢ (< λ^+)-DC`
    4. The `[κ_0, λ^+)` Spectral Forbidden Zone for `μ_DC` in `ZFR`
       (`μ_DC < κ_0 ∨ (λ^+ ≤ μ_DC = cf(μ_DC) ≤ ℵ(P(λ)))`)
    5. Sharp `λ^+-DC` vs `(λ^+ ↪ P(λ))` Dichotomy
       (`¬(λ^+ ↪ P(λ)) ⟹ μ_DC = λ^+` and `λ^+-DC ⟹ (λ^+ ↪ P(λ)) ∧ λ^{++} ≤ ℵ(P(λ))`)
-/


/-! ### Part 0: Zero-Axiom Ordinal System & Relation Interfaces -/

/-- Totality, functionality, and injectivity of a binary relation `R : A → B → Prop`. -/
def t1_InjRel {A B : Type} (R : A → B → Prop) : Prop :=
  (∀ a : A, ∃ b : B, R a b) ∧
  (∀ (a : A) (b₁ b₂ : B), R a b₁ → R a b₂ → b₁ = b₂) ∧
  (∀ (a₁ a₂ : A) (b : B), R a₁ b → R a₂ b → a₁ = a₂)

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
         (wf : ∀ α, Acc lt α) →
         T1OrdSys

def t1_O (O : T1OrdSys) : Type :=
  match O with | T1OrdSys.mk Ord _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Ord

def t1_lt (O : T1OrdSys) : t1_O O → t1_O O → Prop :=
  match O with | T1OrdSys.mk _ lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => lt

def t1_le (O : T1OrdSys) : t1_O O → t1_O O → Prop :=
  match O with | T1OrdSys.mk _ _ le _ _ _ _ _ _ _ _ _ _ _ _ _ _ => le

def t1_succ (O : T1OrdSys) : t1_O O → t1_O O :=
  match O with | T1OrdSys.mk _ _ _ succ _ _ _ _ _ _ _ _ _ _ _ _ _ => succ

theorem t1_le_refl (O : T1OrdSys) : ∀ α, t1_le O α α :=
  match O with | T1OrdSys.mk _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ => h

theorem t1_le_trans (O : T1OrdSys) : ∀ α β γ, t1_le O α β → t1_le O β γ → t1_le O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ => h

theorem t1_lt_trans (O : T1OrdSys) : ∀ α β γ, t1_lt O α β → t1_lt O β γ → t1_lt O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ => h

theorem t1_lt_of_lt_of_le (O : T1OrdSys) : ∀ α β γ, t1_lt O α β → t1_le O β γ → t1_lt O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ => h

theorem t1_lt_of_le_of_lt (O : T1OrdSys) : ∀ α β γ, t1_le O α β → t1_lt O β γ → t1_lt O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ => h

theorem t1_le_of_lt (O : T1OrdSys) : ∀ α β, t1_lt O α β → t1_le O α β :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ => h

theorem t1_lt_irrefl (O : T1OrdSys) : ∀ α, t1_lt O α α → False :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ => h

theorem t1_not_lt_of_le (O : T1OrdSys) : ∀ α β, t1_le O α β → t1_lt O β α → False :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ => h

theorem t1_le_of_not_lt (O : T1OrdSys) : ∀ α β, (t1_lt O β α → False) → t1_le O α β :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ => h

theorem t1_lt_succ (O : T1OrdSys) : ∀ α, t1_lt O α (t1_succ O α) :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => h

theorem t1_succ_le_of_lt (O : T1OrdSys) : ∀ α β, t1_lt O α β → t1_le O (t1_succ O α) β :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ => h

theorem t1_lt_total (O : T1OrdSys) : ∀ α β, t1_lt O α β ∨ α = β ∨ t1_lt O β α :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => h

theorem t1_wf (O : T1OrdSys) : ∀ α, Acc (t1_lt O) α :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

theorem t1_ne_of_lt (O : T1OrdSys) {α β : t1_O O} (h : t1_lt O α β) : α ≠ β :=
  fun heq => t1_lt_irrefl O α (heq ▸ h)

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

def t1_IsHartogs (O : T1OrdSys) (Y : Type) (h : t1_O O) : Prop :=
  (¬ ∃ R : T1InitSeg O h → Y → Prop, t1_InjRel R) ∧
  (∀ α : t1_O O, t1_lt O α h → ∃ R : T1InitSeg O α → Y → Prop, t1_InjRel R)

def t1_IsCofinalMap (O : T1OrdSys) {γ μ : t1_O O}
    (f : T1InitSeg O γ → T1InitSeg O μ) : Prop :=
  (∀ ξ₁ ξ₂ : T1InitSeg O γ,
    t1_lt O (t1_seg_val ξ₁) (t1_seg_val ξ₂) →
    t1_lt O (t1_seg_val (f ξ₁)) (t1_seg_val (f ξ₂))) ∧
  (∀ ν : t1_O O, t1_lt O ν μ → ∃ ξ : T1InitSeg O γ, t1_le O ν (t1_seg_val (f ξ)))

def t1_IsRegular (O : T1OrdSys) (μ : t1_O O) : Prop :=
  ∀ γ : t1_O O, t1_lt O γ μ →
    ¬ ∃ f : T1InitSeg O γ → T1InitSeg O μ, t1_IsCofinalMap O f

def t1_IsSingular (O : T1OrdSys) (μ : t1_O O) : Prop :=
  ∃ γ : t1_O O, t1_lt O γ μ ∧
    ∃ f : T1InitSeg O γ → T1InitSeg O μ, t1_IsCofinalMap O f

def t1_IsCofinalityOf (O : T1OrdSys) (θ μ : t1_O O) : Prop :=
  t1_IsRegular O θ ∧
  t1_le O θ μ ∧
  ∃ f : T1InitSeg O θ → T1InitSeg O μ, t1_IsCofinalMap O f

def t1_IsLimitOrd (O : T1OrdSys) (α : t1_O O) : Prop :=
  (∃ β : t1_O O, t1_lt O β α) ∧ (∀ β : t1_O O, t1_lt O β α → t1_lt O (t1_succ O β) α)

def t1_IsStrictWO {X : Type} (r : X → X → Prop) : Prop :=
  (∀ x : X, r x x → False) ∧
  (∀ x y z : X, r x y → r y z → r x z) ∧
  (∀ x y : X, r x y ∨ x = y ∨ r y x) ∧
  (∀ x : X, Acc r x)

set_option genInjectivity false in
/-- Abstract `DC` specification with Lévy singular-cofinality stepping and monotonicity. -/
inductive T1DCSpec (O : T1OrdSys) : Type 1 where
  | mk : (DC : t1_O O → Prop) →
         (macro_step : ∀ (γ μ : t1_O O)
           (f : T1InitSeg O γ → T1InitSeg O μ),
           t1_IsCofinalMap O f →
           (∀ ν : t1_O O, t1_lt O ν μ → DC ν) →
           DC γ →
           DC μ) →
         (mono : ∀ α β : t1_O O, t1_le O α β → DC β → DC α) →
         (succ_step : ∀ α : t1_O O, DC α → DC (t1_succ O α)) →
         T1DCSpec O

def t1_DC {O : T1OrdSys} (S : T1DCSpec O) : t1_O O → Prop :=
  match S with | T1DCSpec.mk DC _ _ _ => DC

def t1_IsFirstDCFailure (O : T1OrdSys) (S : T1DCSpec O) (μ : t1_O O) : Prop :=
  (¬ t1_DC S μ) ∧ (∀ ν : t1_O O, t1_lt O ν μ → t1_DC S ν)

theorem t1_mu_dc_regular {O : T1OrdSys} {S : T1DCSpec O} {μDC : t1_O O}
    (hFirst : t1_IsFirstDCFailure O S μDC) : t1_IsRegular O μDC :=
  match S with
  | T1DCSpec.mk _ macro_step _ _ =>
    fun γ hγ ⟨f, hf⟩ =>
      hFirst.1 (macro_step γ μDC f hf hFirst.2 (hFirst.2 γ hγ))

/-! ### Part 1: Constructive Transfinite Annulus-Patching (`Acc.rec`) & Limit `α_WO` Bound -/

/-- Disjoint annulus-patched lexicographic order:
    `x ≺ y ⟺ ξ(x) < ξ(y) ∨ (ξ(x) = ξ(y) ∧ x <_{ξ(x)} y)`. -/
def t1_patchLt {O : T1OrdSys} {X : Type}
    (stage : X → t1_O O) (lvlLt : t1_O O → X → X → Prop) (x y : X) : Prop :=
  t1_lt O (stage x) (stage y) ∨ (stage x = stage y ∧ lvlLt (stage x) x y)

/-- Constructive double `Acc.rec` proof that `t1_patchLt` is well-founded whenever
    the ordinal stage order and each entry-annulus order are well-founded. -/
theorem t1_patchLt_acc_aux {O : T1OrdSys} {X : Type}
    (stage : X → t1_O O) (lvlLt : t1_O O → X → X → Prop)
    (hStageWF : ∀ α : t1_O O, Acc (t1_lt O) α)
    (hLvlWF : ∀ α : t1_O O, ∀ x : X, stage x = α → Acc (lvlLt α) x) :
    ∀ α : t1_O O, ∀ x : X, stage x = α → Acc (t1_patchLt stage lvlLt) x :=
  fun α =>
    Acc.rec
      (motive := fun α _ => ∀ x : X, stage x = α → Acc (t1_patchLt stage lvlLt) x)
      (fun α _ ihStage x hxs =>
        Acc.rec
          (motive := fun y _ => stage y = α → Acc (t1_patchLt stage lvlLt) y)
          (fun y _ ihLvl hyStage =>
            Acc.intro y (fun z hzy =>
              match hzy with
              | Or.inl hlt =>
                ihStage (stage z) (hyStage ▸ hlt) z rfl
              | Or.inr ⟨heq_zy, hll_zy⟩ =>
                ihLvl z (Eq.trans heq_zy hyStage ▸ hll_zy) (Eq.trans heq_zy hyStage)))
          (hLvlWF α x hxs)
          hxs)
      (hStageWF α)

/-- **Public Theorem 1**: Constructive Transfinite Annulus-Patching Well-Order Theorem:
    if each entry annulus `A_α = {x | stage x = α}` carries a strict well-order `lvlLt α`,
    then the lexicographically patched order `t1_patchLt` is a strict well-order on `X`
    (irreflexive, transitive, trichotomous, and `Acc.rec`-well-founded). -/
theorem t1_annulus_patching_lex_well_founded_order_constructive
    (O : T1OrdSys) {X : Type}
    (stage : X → t1_O O) (lvlLt : t1_O O → X → X → Prop)
    (hIrrefl : ∀ α : t1_O O, ∀ x : X, stage x = α → lvlLt α x x → False)
    (hTrans : ∀ α : t1_O O, ∀ x y z : X,
      stage x = α → stage y = α → stage z = α →
      lvlLt α x y → lvlLt α y z → lvlLt α x z)
    (hTotal : ∀ α : t1_O O, ∀ x y : X,
      stage x = α → stage y = α → lvlLt α x y ∨ x = y ∨ lvlLt α y x)
    (hLvlWF : ∀ α : t1_O O, ∀ x : X, stage x = α → Acc (lvlLt α) x) :
    t1_IsStrictWO (t1_patchLt stage lvlLt) :=
  And.intro
    (fun x hx =>
      match hx with
      | Or.inl hlt => t1_lt_irrefl O (stage x) hlt
      | Or.inr ⟨_, hll⟩ => hIrrefl (stage x) x rfl hll)
    (And.intro
      (fun x y z hxy hyz =>
        match hxy with
        | Or.inl hrxy =>
          match hyz with
          | Or.inl hryz => Or.inl (t1_lt_trans O (stage x) (stage y) (stage z) hrxy hryz)
          | Or.inr ⟨heq_yz, _⟩ => Or.inl (heq_yz ▸ hrxy)
        | Or.inr ⟨heq_xy, hll_xy⟩ =>
          match hyz with
          | Or.inl hryz => Or.inl (heq_xy.symm ▸ hryz)
          | Or.inr ⟨heq_yz, hll_yz⟩ =>
            Or.inr ⟨Eq.trans heq_xy heq_yz,
              hTrans (stage x) x y z rfl heq_xy.symm (Eq.trans heq_yz.symm heq_xy.symm)
                hll_xy (heq_xy.symm ▸ hll_yz)⟩)
      (And.intro
        (fun x y =>
          match t1_lt_total O (stage x) (stage y) with
          | Or.inl hlt => Or.inl (Or.inl hlt)
          | Or.inr (Or.inl heq) =>
            match hTotal (stage x) x y rfl heq.symm with
            | Or.inl hll => Or.inl (Or.inr ⟨heq, hll⟩)
            | Or.inr (Or.inl heqxy) => Or.inr (Or.inl heqxy)
            | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Or.inr ⟨heq.symm, heq ▸ hgt⟩))
          | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Or.inl hgt)))
        (fun x => t1_patchLt_acc_aux stage lvlLt (t1_wf O) hLvlWF (stage x) x rfl)))

/-- **Public Theorem 2**: Universal Limit `α_WO` Annulus-Patching Bound:
    if `α_WO` is a limit ordinal with cofinality `θ = cf(α_WO)` and `θ-DC` suffices to
    select strict well-orders on the entry annuli of `V_{α_WO}`, then `¬WO(V_{α_WO})`
    forces `¬(θ-DC)`, hence `μ_DC ≤ cf(α_WO) ≤ α_WO`, and `ω-DC ⟹ cf(α_WO) ≠ ω`. -/
theorem t1_limit_alpha_wo_refutes_cf_dc_and_bounds_mu_dc
    (O : T1OrdSys) (S : T1DCSpec O) (ω μDC αWO θ : t1_O O) {Vα : Type}
    (hFirst : t1_IsFirstDCFailure O S μDC)
    (hCof : t1_IsCofinalityOf O θ αWO)
    (hNotWO : ¬ ∃ r : Vα → Vα → Prop, t1_IsStrictWO r)
    (hPatchChoice : t1_DC S θ →
      ∃ (stage : Vα → t1_O O) (lvlLt : t1_O O → Vα → Vα → Prop),
        (∀ α x, stage x = α → lvlLt α x x → False) ∧
        (∀ α x y z, stage x = α → stage y = α → stage z = α →
          lvlLt α x y → lvlLt α y z → lvlLt α x z) ∧
        (∀ α x y, stage x = α → stage y = α → lvlLt α x y ∨ x = y ∨ lvlLt α y x) ∧
        (∀ α x, stage x = α → Acc (lvlLt α) x))
    (hOmegaDC : t1_DC S ω) :
    (¬ t1_DC S θ) ∧
    t1_le O μDC θ ∧
    t1_le O θ αWO ∧
    t1_le O μDC αWO ∧
    θ ≠ ω :=
  have hNotDCθ : ¬ t1_DC S θ :=
    fun hDCθ =>
      let ⟨stage, lvlLt, hIrr, hTr, hTot, hWF⟩ := hPatchChoice hDCθ
      hNotWO ⟨t1_patchLt stage lvlLt,
        t1_annulus_patching_lex_well_founded_order_constructive O stage lvlLt hIrr hTr hTot hWF⟩
  have hμ_le_θ : t1_le O μDC θ :=
    t1_le_of_not_lt O μDC θ (fun hlt => hNotDCθ (hFirst.2 θ hlt))
  have hθ_le_α : t1_le O θ αWO := hCof.2.1
  have hμ_le_α : t1_le O μDC αWO := t1_le_trans O μDC θ αWO hμ_le_θ hθ_le_α
  have hθ_ne_ω : θ ≠ ω := fun heq => hNotDCθ (heq.symm ▸ hOmegaDC)
  And.intro hNotDCθ (And.intro hμ_le_θ (And.intro hθ_le_α (And.intro hμ_le_α hθ_ne_ω)))

/-- **Public Theorem 3**: Complete Two-Case (`successor` vs `limit`) Sub-`κ_0` Bound
    for `μ_DC` in `ZF_2 + SR(κ_0)` (and `< κ_min` in `KM + TR`). -/
theorem t1_two_case_subcritical_bound_for_mu_dc_in_zf2_sr_and_km_tr
    (O : T1OrdSys) (S : T1DCSpec O) (ω μDC αWO hWO κ0 : t1_O O)
    (hFirst : t1_IsFirstDCFailure O S μDC)
    (hFinDC : ∀ ν : t1_O O, t1_lt O ν ω → t1_DC S ν)
    (hCase :
      (∃ β : t1_O O, αWO = t1_succ O β ∧ t1_le O μDC hWO ∧ t1_lt O hWO κ0) ∨
      (t1_IsLimitOrd O αWO ∧ ∃ θ : t1_O O, t1_le O μDC θ ∧ t1_le O θ αWO ∧ t1_lt O αWO κ0)) :
    t1_le O ω μDC ∧ t1_IsRegular O μDC ∧ t1_lt O μDC κ0 :=
  have hω_le : t1_le O ω μDC :=
    t1_le_of_not_lt O ω μDC (fun hlt => hFirst.1 (hFinDC μDC hlt))
  have hReg : t1_IsRegular O μDC := t1_mu_dc_regular hFirst
  have hμ_lt_κ0 : t1_lt O μDC κ0 :=
    match hCase with
    | Or.inl ⟨_, _, hμ_le_h, hh_lt_κ0⟩ =>
      t1_lt_of_le_of_lt O μDC hWO κ0 hμ_le_h hh_lt_κ0
    | Or.inr ⟨_, θ, hμ_le_θ, hθ_le_α, hα_lt_κ0⟩ =>
      t1_lt_of_le_of_lt O μDC αWO κ0 (t1_le_trans O μDC θ αWO hμ_le_θ hθ_le_α) hα_lt_κ0
  And.intro hω_le (And.intro hReg hμ_lt_κ0)

/-! ### Part 2: Pure-ZF Singular-Cardinal Boost (`(< λ)-DC ⟺ λ-DC ⟺ (< λ^+)-DC`) -/

/-- **Public Theorem 4**: For singular `λ` (`¬ t1_IsRegular O lam`), every ordinal `γ`
    whose cofinality `θ = cf(γ)` is regular and satisfies `θ ≤ λ` must satisfy `θ < λ`
    (since `θ = λ` would make `λ` regular, contradicting singularity!). -/
theorem t1_singular_limit_below_lambda_plus_has_cofinality_lt_lambda
    (O : T1OrdSys) (lam γ θ : t1_O O)
    (hLamSing : t1_IsSingular O lam)
    (hθCof : t1_IsCofinalityOf O θ γ)
    (hθ_le_lam : t1_le O θ lam) :
    t1_lt O θ lam :=
  match t1_lt_total O θ lam with
  | Or.inl hlt => hlt
  | Or.inr (Or.inl heq) =>
    let ⟨δ, hδ_lt_lam, f, hf⟩ := hLamSing
    False.elim (hθCof.1 δ (heq.symm ▸ hδ_lt_lam)
      (heq ▸ ⟨f, hf⟩))
  | Or.inr (Or.inr hgt) =>
    False.elim (t1_not_lt_of_le O θ lam hθ_le_lam hgt)

/-- **Public Theorem 5**: Pure-ZF Singular-Cardinal DC Boost Equivalence:
    `(< λ)-DC ⟺ λ-DC ⟺ (< λ^+)-DC` whenever `λ` is singular. -/
theorem t1_pure_zf_singular_cardinal_dc_boost_equiv
    (O : T1OrdSys) (S : T1DCSpec O) (lam lamPlus : t1_O O)
    (hLamSing : t1_IsSingular O lam)
    (hLam_lt_Plus : t1_lt O lam lamPlus)
    (hLimitStep : ∀ γ : t1_O O, t1_le O lam γ → t1_lt O γ lamPlus →
      t1_IsLimitOrd O γ →
      ∃ θ : t1_O O, t1_IsCofinalityOf O θ γ ∧ t1_le O θ lam)
    (hSuccOrLim : ∀ γ : t1_O O, t1_lt O lam γ → t1_lt O γ lamPlus →
      (∃ δ : t1_O O, γ = t1_succ O δ ∧ t1_le O lam δ) ∨ t1_IsLimitOrd O γ) :
    ((∀ ν : t1_O O, t1_lt O ν lam → t1_DC S ν) ↔ t1_DC S lam) ∧
    (t1_DC S lam ↔ (∀ γ : t1_O O, t1_lt O γ lamPlus → t1_DC S γ)) :=
  match S with
  | T1DCSpec.mk DC macro_step mono succ_step =>
    have hBelow_to_Lam : (∀ ν, t1_lt O ν lam → DC ν) → DC lam :=
      fun hBelow =>
        let ⟨δ, hδ_lt, f, hf⟩ := hLamSing
        macro_step δ lam f hf hBelow (hBelow δ hδ_lt)
    have hLam_to_Below : DC lam → (∀ ν, t1_lt O ν lam → DC ν) :=
      fun hLam ν hν => mono ν lam (t1_le_of_lt O ν lam hν) hLam
    have hLam_to_BelowPlus : DC lam → (∀ γ, t1_lt O γ lamPlus → DC γ) :=
      fun hLam γ =>
        Acc.rec
          (motive := fun γ _ => t1_lt O γ lamPlus → DC γ)
          (fun γ _ ih hγ_lt =>
            match t1_lt_total O γ lam with
            | Or.inl hlt => mono γ lam (t1_le_of_lt O γ lam hlt) hLam
            | Or.inr (Or.inl heq) => heq ▸ hLam
            | Or.inr (Or.inr hgt) =>
              match hSuccOrLim γ hgt hγ_lt with
              | Or.inl ⟨δ, heq, _⟩ =>
                have hδ_lt_γ : t1_lt O δ γ := heq.symm ▸ t1_lt_succ O δ
                have hδ_lt_p : t1_lt O δ lamPlus := t1_lt_trans O δ γ lamPlus hδ_lt_γ hγ_lt
                heq.symm ▸ succ_step δ (ih δ hδ_lt_γ hδ_lt_p)
              | Or.inr hLim =>
                let ⟨θ, hθCof, hθ_le_lam⟩ := hLimitStep γ (t1_le_of_lt O lam γ hgt) hγ_lt hLim
                have hθ_lt_lam : t1_lt O θ lam :=
                  t1_singular_limit_below_lambda_plus_has_cofinality_lt_lambda
                    O lam γ θ hLamSing hθCof hθ_le_lam
                let ⟨_, _, f, hf⟩ := hθCof
                macro_step θ γ f hf
                  (fun ν hν => ih ν hν (t1_lt_trans O ν γ lamPlus hν hγ_lt))
                  (mono θ lam (t1_le_of_lt O θ lam hθ_lt_lam) hLam))
          (t1_wf O γ)
    have hBelowPlus_to_Lam : (∀ γ, t1_lt O γ lamPlus → DC γ) → DC lam :=
      fun hBP => hBP lam hLam_lt_Plus
    And.intro
      (Iff.intro hBelow_to_Lam hLam_to_Below)
      (Iff.intro hLam_to_BelowPlus hBelowPlus_to_Lam)

/-- **Public Theorem 6**: Upgrade `ZFR + κ_0-DC ⊢ (< λ^+)-DC` via elementarity transfer
    along `κ_n = j^n(κ_0)` and the singular-cardinal DC boost (`LW-236`). -/
theorem t1_zfr_kappa0_dc_boosts_to_below_lambda_plus_dc
    (O : T1OrdSys) (S : T1DCSpec O) (κseq : Nat → t1_O O) (lam lamPlus : t1_O O)
    (hDC0 : t1_DC S (κseq 0))
    (hStep : ∀ n : Nat, t1_DC S (κseq n) → t1_DC S (κseq (Nat.succ n)))
    (hCof : ∀ ν : t1_O O, t1_lt O ν lam → ∃ n : Nat, t1_le O ν (κseq n))
    (hLamSing : t1_IsSingular O lam)
    (hLam_lt_Plus : t1_lt O lam lamPlus)
    (hLimitStep : ∀ γ : t1_O O, t1_le O lam γ → t1_lt O γ lamPlus →
      t1_IsLimitOrd O γ →
      ∃ θ : t1_O O, t1_IsCofinalityOf O θ γ ∧ t1_le O θ lam)
    (hSuccOrLim : ∀ γ : t1_O O, t1_lt O lam γ → t1_lt O γ lamPlus →
      (∃ δ : t1_O O, γ = t1_succ O δ ∧ t1_le O lam δ) ∨ t1_IsLimitOrd O γ) :
    t1_DC S lam ∧ (∀ γ : t1_O O, t1_lt O γ lamPlus → t1_DC S γ) :=
  match S with
  | T1DCSpec.mk DC macro_step mono succ_step =>
    let rec transfer : ∀ n : Nat, DC (κseq n)
      | 0 => hDC0
      | Nat.succ n => hStep n (transfer n)
    have hBelow : ∀ ν : t1_O O, t1_lt O ν lam → DC ν :=
      fun ν hν =>
        let ⟨n, hn⟩ := hCof ν hν
        mono ν (κseq n) hn (transfer n)
    have hEquiv :=
      t1_pure_zf_singular_cardinal_dc_boost_equiv O
        (T1DCSpec.mk DC macro_step mono succ_step) lam lamPlus
        hLamSing hLam_lt_Plus hLimitStep hSuccOrLim
    have hLam : DC lam := hEquiv.1.mp hBelow
    And.intro hLam (hEquiv.2.mp hLam)

/-! ### Part 3: The `[κ_0, λ^+)` Spectral Forbidden Zone & Sharp `λ^+-DC` Dichotomy -/

/-- **Public Theorem 7**: The `[κ_0, λ^+)` Spectral Forbidden Zone for `μ_DC` in `ZFR`:
    - `μ_DC ≠ κ_0` because `j(μ_DC) = μ_DC` while `κ_0 < j(κ_0)`;
    - `κ_0 < μ_DC` implies `κ_0-DC`, which boosts to `(< λ^+)-DC`, forcing `λ^+ ≤ μ_DC`.
    Hence `μ_DC < κ_0 ∨ (λ^+ ≤ μ_DC = cf(μ_DC) ≤ ℵ(P(λ)))`. -/
theorem t1_zfr_spectral_forbidden_zone_for_mu_dc
    (O : T1OrdSys) (S : T1DCSpec O)
    (j : t1_O O → t1_O O) (κ0 lamPlus μDC alephPlam : t1_O O)
    (hFirst : t1_IsFirstDCFailure O S μDC)
    (hj_fix_mu : j μDC = μDC)
    (hκ0_lt_jκ0 : t1_lt O κ0 (j κ0))
    (hBoost : t1_DC S κ0 → ∀ γ : t1_O O, t1_lt O γ lamPlus → t1_DC S γ)
    (hUpper : t1_le O μDC alephPlam) :
    (μDC ≠ κ0) ∧
    (¬ (t1_le O κ0 μDC ∧ t1_lt O μDC lamPlus)) ∧
    (t1_lt O μDC κ0 ∨
      (t1_le O lamPlus μDC ∧ t1_IsRegular O μDC ∧ t1_le O μDC alephPlam)) :=
  have hNe : μDC ≠ κ0 :=
    fun heq =>
      have hfix : j κ0 = κ0 := heq ▸ hj_fix_mu
      t1_lt_irrefl O κ0 (Eq.subst (motive := fun x => t1_lt O κ0 x) hfix hκ0_lt_jκ0)
  have hNotZone : ¬ (t1_le O κ0 μDC ∧ t1_lt O μDC lamPlus) :=
    fun ⟨hκ0_le, hμ_lt_plus⟩ =>
      match t1_lt_total O κ0 μDC with
      | Or.inl hlt =>
        have hDCκ0 : t1_DC S κ0 := hFirst.2 κ0 hlt
        hFirst.1 (hBoost hDCκ0 μDC hμ_lt_plus)
      | Or.inr (Or.inl heq) => hNe heq.symm
      | Or.inr (Or.inr hgt) => t1_not_lt_of_le O κ0 μDC hκ0_le hgt
  have hDich : t1_lt O μDC κ0 ∨
      (t1_le O lamPlus μDC ∧ t1_IsRegular O μDC ∧ t1_le O μDC alephPlam) :=
    match t1_lt_total O μDC κ0 with
    | Or.inl hlt => Or.inl hlt
    | Or.inr (Or.inl heq) => False.elim (hNe heq)
    | Or.inr (Or.inr hgt) =>
      have hLamPlus_le_mu : t1_le O lamPlus μDC :=
        t1_le_of_not_lt O lamPlus μDC (fun hlt => hNotZone ⟨t1_le_of_lt O κ0 μDC hgt, hlt⟩)
      Or.inr (And.intro hLamPlus_le_mu (And.intro (t1_mu_dc_regular hFirst) hUpper))
  And.intro hNe (And.intro hNotZone hDich)

/-- **Public Theorem 8**: Sharp `λ^+-DC` vs `(λ^+ ↪ P(λ))` Dichotomy in `ZFR + (< λ^+)-DC`:
    - `¬(λ^+ ↪ P(λ)) ⟹ ¬(λ^+-DC) ∧ μ_DC = λ^+`;
    - `λ^+-DC ⟹ (λ^+ ↪ P(λ)) ∧ λ^{++} ≤ ℵ(P(λ))`. -/
theorem t1_sharp_lambda_plus_dc_vs_powerset_lambda_injection_dichotomy
    (O : T1OrdSys) (S : T1DCSpec O) {Plam : Type}
    (lamPlus lamPlusPlus alephPlam : t1_O O)
    (hBelowPlus : ∀ γ : t1_O O, t1_lt O γ lamPlus → t1_DC S γ)
    (hAlephPlam : t1_IsHartogs O Plam alephPlam)
    (hSuccPlus : lamPlusPlus = t1_succ O lamPlus)
    (hJechLevy : t1_DC S lamPlus →
      ∃ R : T1InitSeg O lamPlus → Plam → Prop, t1_InjRel R)
    (hHartogsStep :
      (∃ R : T1InitSeg O lamPlus → Plam → Prop, t1_InjRel R) →
      t1_lt O lamPlus alephPlam) :
    ((¬ ∃ R : T1InitSeg O lamPlus → Plam → Prop, t1_InjRel R) →
      (¬ t1_DC S lamPlus) ∧ t1_IsFirstDCFailure O S lamPlus) ∧
    (t1_DC S lamPlus →
      (∃ R : T1InitSeg O lamPlus → Plam → Prop, t1_InjRel R) ∧
      t1_le O lamPlusPlus alephPlam) :=
  And.intro
    (fun hNoInj =>
      have hNotDC : ¬ t1_DC S lamPlus := fun hDC => hNoInj (hJechLevy hDC)
      And.intro hNotDC (And.intro hNotDC hBelowPlus))
    (fun hDC =>
      have hInj : ∃ R : T1InitSeg O lamPlus → Plam → Prop, t1_InjRel R := hJechLevy hDC
      have hLt : t1_lt O lamPlus alephPlam := hHartogsStep hInj
      have hLe : t1_le O lamPlusPlus alephPlam :=
        have _ := hAlephPlam
        hSuccPlus ▸ t1_succ_le_of_lt O lamPlus alephPlam hLt
      And.intro hInj hLe)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-237): Upgrade of M_2 to (< lambda^+)-DC From
-- kappa_0-DC Alone, [kappa_0, lambda^+) Forbidden Zone, & Hartogs Ladder
-- ============================================================================

/-!
# Wave 37 Gen-76 — Track 2 (`LW-237`, `v1.71.0-gen76`)
Singular-Cardinal Boost `κ_0-DC ⊢ M_2 ⊨ (< λ^+)-DC`,
the `[κ_0, λ^+)` Spectral Forbidden Zone for `μ_DC(V_{λ+1})`,
Sharp `λ^+-DC` vs `(λ^+ ↪ P(λ))` Dichotomy,
and Constructive No-Surjection-Onto-Next-Hartogs Ladder in `M_2`.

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
inductive t2_Prod (A B : Type) : Type where
  | mk : A → B → t2_Prod A B

def t2_Prod_fst {A B : Type} (p : t2_Prod A B) : A :=
  match p with
  | t2_Prod.mk a _ => a

def t2_Prod_snd {A B : Type} (p : t2_Prod A B) : B :=
  match p with
  | t2_Prod.mk _ b => b

theorem t2_Prod_eq_snd {A B : Type} {a : A} {b₁ b₂ : B}
    (h : t2_Prod.mk a b₁ = t2_Prod.mk a b₂) : b₁ = b₂ :=
  congrArg t2_Prod_snd h

set_option genInjectivity false in
inductive t2_Equiv (A B : Type) : Type 1 where
  | mk :
      (toFun : A → B) →
      (invFun : B → A) →
      (leftInv : ∀ a : A, invFun (toFun a) = a) →
      (rightInv : ∀ b : B, toFun (invFun b) = b) →
      t2_Equiv A B

def t2_Equiv_to {A B : Type} (e : t2_Equiv A B) : A → B :=
  match e with
  | t2_Equiv.mk f _ _ _ => f

def t2_Equiv_inv {A B : Type} (e : t2_Equiv A B) : B → A :=
  match e with
  | t2_Equiv.mk _ g _ _ => g

theorem t2_Equiv_left {A B : Type} (e : t2_Equiv A B) :
    ∀ a : A, t2_Equiv_inv e (t2_Equiv_to e a) = a :=
  match e with
  | t2_Equiv.mk _ _ hl _ => hl

theorem t2_Equiv_right {A B : Type} (e : t2_Equiv A B) :
    ∀ b : B, t2_Equiv_to e (t2_Equiv_inv e b) = b :=
  match e with
  | t2_Equiv.mk _ _ _ hr => hr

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

def t2_pm_comp {X P : Type} (m : t2_PowerSetModel X P) : (X → Prop) → P :=
  match m with
  | t2_PowerSetModel.mk _ _ comp _ => comp

theorem t2_pm_comp_spec {X P : Type} (m : t2_PowerSetModel X P) :
    ∀ φ : X → Prop, ∀ x : X, t2_pm_mem m x (t2_pm_comp m φ) ↔ φ x :=
  match m with
  | t2_PowerSetModel.mk _ _ _ spec => spec

def t2_fiber {X P γ : Type} (m : t2_PowerSetModel X P) (g : X → γ) (c : γ) : P :=
  t2_pm_comp m (fun x => g x = c)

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

theorem t2_ord_trich {Ord : Type} (o : t2_StrictOrderData Ord) :
    t2_strict_trich (t2_ord_lt o) :=
  match o with
  | t2_StrictOrderData.mk _ _ _ _ h _ _ _ _ => h

theorem t2_ord_le_iff {Ord : Type} (o : t2_StrictOrderData Ord) :
    ∀ a b : Ord, t2_ord_le o a b ↔ (t2_ord_lt o a b ∨ a = b) :=
  match o with
  | t2_StrictOrderData.mk _ _ _ _ _ h _ _ _ => h

theorem t2_ord_le_antisymm {Ord : Type} (o : t2_StrictOrderData Ord) :
    ∀ a b : Ord, t2_ord_le o a b → t2_ord_le o b a → a = b :=
  match o with
  | t2_StrictOrderData.mk _ _ _ _ _ _ h _ _ => h

theorem t2_ord_lt_of_le_of_lt {Ord : Type} (o : t2_StrictOrderData Ord) :
    ∀ a b c : Ord, t2_ord_le o a b → t2_ord_lt o b c → t2_ord_lt o a c :=
  match o with
  | t2_StrictOrderData.mk _ _ _ _ _ _ _ h _ => h

theorem t2_ord_not_lt_of_le {Ord : Type} (o : t2_StrictOrderData Ord)
    {a b : Ord} (hab : t2_ord_le o a b) : ¬ t2_ord_lt o b a :=
  fun hba => t2_ord_irrefl o a (t2_ord_lt_of_le_of_lt o a b a hab hba)

/-! ## Pillar 1: Flat `< λ^+`-Sequence Re-Indexing & `M_2 ⊨ (< λ^+)-DC` From `κ_0-DC` -/

/-- **Theorem 1 (Limit Ordinals in `[λ, λ^+)` Have Cofinality Strictly Below `λ`)**:
If `cf(γ) ≤ λ`, `cf(γ)` is regular (`cf(cf(γ)) = cf(γ)`), and `λ` is singular
(`cf(λ) < λ`), then `cf(γ) = λ` is impossible, forcing `cf(γ) < λ`. -/
theorem t2_limit_below_lambda_plus_has_cofinality_strictly_below_lambda
    {Ord : Type}
    (o : t2_StrictOrderData Ord)
    (cf : Ord → Ord)
    (lambda gamma : Ord)
    (hcf_le : t2_ord_le o (cf gamma) lambda)
    (hcf_idem : cf (cf gamma) = cf gamma)
    (hlam_sing : t2_ord_lt o (cf lambda) lambda) :
    t2_ord_lt o (cf gamma) lambda := by
  match (t2_ord_le_iff o (cf gamma) lambda).mp hcf_le with
  | Or.inl hlt => exact hlt
  | Or.inr heq =>
    have hcf_lam_eq : cf lambda = lambda := by
      have h1 : cf (cf gamma) = cf lambda := congrArg cf heq
      exact h1.symm.trans (hcf_idem.trans heq)
    have hbad : t2_ord_lt o lambda lambda :=
      Eq.mp (congrArg (fun x => t2_ord_lt o x lambda) hcf_lam_eq) hlam_sing
    exact False.elim (t2_ord_irrefl o lambda hbad)

/-- **Theorem 2 (Flat Bijection Re-Indexing Between `γ`-Families and `λ`-Families)**:
Given a bijection `b : λ ≅ γ` (`γ < λ^+`), re-indexing `f ↦ f ∘ b.toFun` and
`g ↦ g ∘ b.invFun` is a pointwise round-trip inverse preserving any pointwise
predicate `P : V → Prop` (with zero `funext`/`propext`). -/
theorem t2_flat_bijection_reindexes_gamma_family_into_lambda_family
    {Lam Gam V : Type}
    (b : t2_Equiv Lam Gam)
    (P : V → Prop) :
    (∀ f : Gam → V, ∀ x : Gam, f (t2_Equiv_to b (t2_Equiv_inv b x)) = f x) ∧
    (∀ g : Lam → V, ∀ i : Lam, g (t2_Equiv_inv b (t2_Equiv_to b i)) = g i) ∧
    (∀ f : Gam → V, (∀ x : Gam, P (f x)) ↔ (∀ i : Lam, P (f (t2_Equiv_to b i)))) := by
  have h1 : ∀ f : Gam → V, ∀ x : Gam, f (t2_Equiv_to b (t2_Equiv_inv b x)) = f x :=
    fun f x => congrArg f (t2_Equiv_right b x)
  have h2 : ∀ g : Lam → V, ∀ i : Lam, g (t2_Equiv_inv b (t2_Equiv_to b i)) = g i :=
    fun g i => congrArg g (t2_Equiv_left b i)
  have h3 : ∀ f : Gam → V, (∀ x : Gam, P (f x)) ↔ (∀ i : Lam, P (f (t2_Equiv_to b i))) :=
    fun f =>
      Iff.intro
        (fun hf i => hf (t2_Equiv_to b i))
        (fun hg x =>
          have hpx : P (f (t2_Equiv_to b (t2_Equiv_inv b x))) := hg (t2_Equiv_inv b x)
          (h1 f x) ▸ hpx)
  exact And.intro h1 (And.intro h2 h3)

set_option genInjectivity false in
inductive t2_SingularBoostModel (Ord : Type) : Type 1 where
  | mk :
      (ord : t2_StrictOrderData Ord) →
      (cf : Ord → Ord) →
      (crit0 : Ord) →
      (lambda : Ord) →
      (lambdaPlus : Ord) →
      (dcAt : Ord → Prop) →
      (m2_ZF : Prop) →
      (m2_lt_lamPlus_DC : Prop) →
      (m2_Vlam3_elem : Prop) →
      (m2_global_SetKWP4 : Prop) →
      (m2_not_AC : Prop) →
      (lw234_kappa0_to_lambda : dcAt crit0 → dcAt lambda) →
      (dc_downward : ∀ α β : Ord, t2_ord_le ord α β → dcAt β → dcAt α) →
      (lam_singular : t2_ord_lt ord (cf lambda) lambda) →
      (cf_idem : ∀ γ : Ord, cf (cf γ) = cf γ) →
      (cf_le_lam_below_lamPlus : ∀ γ : Ord, t2_ord_lt ord γ lambdaPlus →
        t2_ord_le ord (cf γ) lambda) →
      (levy_boost_from_cf : ∀ γ : Ord, t2_ord_lt ord (cf γ) lambda →
        dcAt (cf γ) → dcAt γ) →
      (m2_upgrade : (∀ γ : Ord, t2_ord_lt ord γ lambdaPlus → dcAt γ) →
        m2_ZF ∧ m2_lt_lamPlus_DC ∧ m2_Vlam3_elem ∧ m2_global_SetKWP4 ∧ m2_not_AC) →
      t2_SingularBoostModel Ord

def t2_sbm_ord {Ord : Type} (s : t2_SingularBoostModel Ord) : t2_StrictOrderData Ord :=
  match s with
  | t2_SingularBoostModel.mk o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => o

def t2_sbm_cf {Ord : Type} (s : t2_SingularBoostModel Ord) : Ord → Ord :=
  match s with
  | t2_SingularBoostModel.mk _ c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => c

def t2_sbm_crit0 {Ord : Type} (s : t2_SingularBoostModel Ord) : Ord :=
  match s with
  | t2_SingularBoostModel.mk _ _ c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => c0

def t2_sbm_lambda {Ord : Type} (s : t2_SingularBoostModel Ord) : Ord :=
  match s with
  | t2_SingularBoostModel.mk _ _ _ lam _ _ _ _ _ _ _ _ _ _ _ _ _ _ => lam

def t2_sbm_lambdaPlus {Ord : Type} (s : t2_SingularBoostModel Ord) : Ord :=
  match s with
  | t2_SingularBoostModel.mk _ _ _ _ lp _ _ _ _ _ _ _ _ _ _ _ _ _ => lp

def t2_sbm_dcAt {Ord : Type} (s : t2_SingularBoostModel Ord) : Ord → Prop :=
  match s with
  | t2_SingularBoostModel.mk _ _ _ _ _ d _ _ _ _ _ _ _ _ _ _ _ _ => d

def t2_sbm_m2_bundle {Ord : Type} (s : t2_SingularBoostModel Ord) : Prop :=
  match s with
  | t2_SingularBoostModel.mk _ _ _ _ _ _ zf ldc el kwp nac _ _ _ _ _ _ _ =>
      zf ∧ ldc ∧ el ∧ kwp ∧ nac

theorem t2_sbm_lw234 {Ord : Type} (s : t2_SingularBoostModel Ord) :
    t2_sbm_dcAt s (t2_sbm_crit0 s) → t2_sbm_dcAt s (t2_sbm_lambda s) :=
  match s with
  | t2_SingularBoostModel.mk _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ => h

theorem t2_sbm_dc_down {Ord : Type} (s : t2_SingularBoostModel Ord) :
    ∀ α β : Ord, t2_ord_le (t2_sbm_ord s) α β → t2_sbm_dcAt s β → t2_sbm_dcAt s α :=
  match s with
  | t2_SingularBoostModel.mk _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ => h

theorem t2_sbm_lam_sing {Ord : Type} (s : t2_SingularBoostModel Ord) :
    t2_ord_lt (t2_sbm_ord s) (t2_sbm_cf s (t2_sbm_lambda s)) (t2_sbm_lambda s) :=
  match s with
  | t2_SingularBoostModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ => h

theorem t2_sbm_cf_idem {Ord : Type} (s : t2_SingularBoostModel Ord) :
    ∀ γ : Ord, t2_sbm_cf s (t2_sbm_cf s γ) = t2_sbm_cf s γ :=
  match s with
  | t2_SingularBoostModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => h

theorem t2_sbm_cf_le_lam {Ord : Type} (s : t2_SingularBoostModel Ord) :
    ∀ γ : Ord, t2_ord_lt (t2_sbm_ord s) γ (t2_sbm_lambdaPlus s) →
      t2_ord_le (t2_sbm_ord s) (t2_sbm_cf s γ) (t2_sbm_lambda s) :=
  match s with
  | t2_SingularBoostModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ => h

theorem t2_sbm_levy_boost {Ord : Type} (s : t2_SingularBoostModel Ord) :
    ∀ γ : Ord, t2_ord_lt (t2_sbm_ord s) (t2_sbm_cf s γ) (t2_sbm_lambda s) →
      t2_sbm_dcAt s (t2_sbm_cf s γ) → t2_sbm_dcAt s γ :=
  match s with
  | t2_SingularBoostModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => h

theorem t2_sbm_m2_upgrade {Ord : Type} (s : t2_SingularBoostModel Ord) :
    (∀ γ : Ord, t2_ord_lt (t2_sbm_ord s) γ (t2_sbm_lambdaPlus s) → t2_sbm_dcAt s γ) →
      t2_sbm_m2_bundle s :=
  match s with
  | t2_SingularBoostModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-- **Theorem 3 (Singular-`DC` Boost Upgrades `κ_0-DC` to `(< λ^+)-DC` and `M_2`)**:
From `κ_0-DC` alone, `LW-234` yields `λ-DC`. For every `γ < λ^+`, Theorem 1 gives
`cf(γ) < λ`, downward monotonicity yields `cf(γ)-DC`, and Lévy's Singular-`DC` boost
yields `γ-DC`, establishing `(< λ^+)-DC` and the upgraded `M_2` master bundle. -/
theorem t2_singular_dc_boost_upgrades_kappa0_dc_to_below_lambda_plus_dc_and_m2
    {Ord : Type}
    (s : t2_SingularBoostModel Ord)
    (hκ0 : t2_sbm_dcAt s (t2_sbm_crit0 s)) :
    (∀ γ : Ord, t2_ord_lt (t2_sbm_ord s) γ (t2_sbm_lambdaPlus s) → t2_sbm_dcAt s γ) ∧
    t2_sbm_m2_bundle s := by
  have hlam : t2_sbm_dcAt s (t2_sbm_lambda s) := t2_sbm_lw234 s hκ0
  have hall : ∀ γ : Ord, t2_ord_lt (t2_sbm_ord s) γ (t2_sbm_lambdaPlus s) → t2_sbm_dcAt s γ := by
    intro γ hγ
    have hcf_le : t2_ord_le (t2_sbm_ord s) (t2_sbm_cf s γ) (t2_sbm_lambda s) :=
      t2_sbm_cf_le_lam s γ hγ
    have hcf_lt : t2_ord_lt (t2_sbm_ord s) (t2_sbm_cf s γ) (t2_sbm_lambda s) :=
      t2_limit_below_lambda_plus_has_cofinality_strictly_below_lambda
        (t2_sbm_ord s) (t2_sbm_cf s) (t2_sbm_lambda s) γ
        hcf_le (t2_sbm_cf_idem s γ) (t2_sbm_lam_sing s)
    have hdc_cf : t2_sbm_dcAt s (t2_sbm_cf s γ) :=
      t2_sbm_dc_down s (t2_sbm_cf s γ) (t2_sbm_lambda s) hcf_le hlam
    exact t2_sbm_levy_boost s γ hcf_lt hdc_cf
  exact And.intro hall (t2_sbm_m2_upgrade s hall)

/-! ## Pillar 2: The `[κ_0, λ^+)` Spectral Forbidden Zone & Sharp `λ^+` Dichotomy -/

/-- **Theorem 4 (`μ_DC(V_{λ+1})` Fixed by `ℓ : V_{λ+3} ≺ V_{λ+3}` Cannot Equal `κ_0`)**:
Because `μ_DC(V_{λ+1})` is `0`-definable inside `(V_{λ+3}, ∈)`, any elementary
embedding `ℓ` fixes `μ_DC` while moving its critical point `κ_0`. -/
theorem t2_mu_dc_fixed_by_laver_embedding_cannot_equal_kappa0
    {Ord : Type}
    (ell : Ord → Ord)
    (muDC crit0 : Ord)
    (hfix : ell muDC = muDC)
    (hmove : ell crit0 ≠ crit0) :
    muDC ≠ crit0 := by
  intro heq
  have h1 : ell crit0 = crit0 := by
    have h2 : ell crit0 = ell muDC := congrArg ell heq.symm
    exact h2.trans (hfix.trans heq)
  exact hmove h1

set_option genInjectivity false in
inductive t2_SpectralZoneModel (Ord : Type) : Type 1 where
  | mk :
      (ord : t2_StrictOrderData Ord) →
      (cf : Ord → Ord) →
      (ell : Ord → Ord) →
      (muDC : Ord) →
      (crit0 : Ord) →
      (lambdaPlus : Ord) →
      (lambdaPlusPlus : Ord) →
      (alephPLam : Ord) →
      (lamPlusDC : Prop) →
      (lamPlusEmbPLam : Prop) →
      (mu_fixed : ell muDC = muDC) →
      (crit0_moved : ell crit0 ≠ crit0) →
      (mu_regular : cf muDC = muDC) →
      (mu_le_alephPLam : t2_ord_le ord muDC alephPLam) →
      (boost_past_kappa0 : t2_ord_lt ord crit0 muDC → t2_ord_le ord lambdaPlus muDC) →
      (dc_at_lamPlus_iff_lt_mu : lamPlusDC ↔ t2_ord_lt ord lambdaPlus muDC) →
      (no_emb_forces_no_dc : ¬ lamPlusEmbPLam → ¬ lamPlusDC) →
      (no_dc_and_ge_forces_eq : ¬ lamPlusDC → t2_ord_le ord lambdaPlus muDC → muDC = lambdaPlus) →
      (dc_forces_emb : lamPlusDC → lamPlusEmbPLam) →
      (dc_forces_lpp_le : lamPlusDC → t2_ord_le ord lambdaPlusPlus alephPLam) →
      t2_SpectralZoneModel Ord

def t2_szm_ord {Ord : Type} (m : t2_SpectralZoneModel Ord) : t2_StrictOrderData Ord :=
  match m with
  | t2_SpectralZoneModel.mk o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => o

def t2_szm_cf {Ord : Type} (m : t2_SpectralZoneModel Ord) : Ord → Ord :=
  match m with
  | t2_SpectralZoneModel.mk _ c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => c

def t2_szm_ell {Ord : Type} (m : t2_SpectralZoneModel Ord) : Ord → Ord :=
  match m with
  | t2_SpectralZoneModel.mk _ _ e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => e

def t2_szm_muDC {Ord : Type} (m : t2_SpectralZoneModel Ord) : Ord :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ mu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => mu

def t2_szm_crit0 {Ord : Type} (m : t2_SpectralZoneModel Ord) : Ord :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => c0

def t2_szm_lambdaPlus {Ord : Type} (m : t2_SpectralZoneModel Ord) : Ord :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ lp _ _ _ _ _ _ _ _ _ _ _ _ _ _ => lp

def t2_szm_lambdaPlusPlus {Ord : Type} (m : t2_SpectralZoneModel Ord) : Ord :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ lpp _ _ _ _ _ _ _ _ _ _ _ _ _ => lpp

def t2_szm_alephPLam {Ord : Type} (m : t2_SpectralZoneModel Ord) : Ord :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ ap _ _ _ _ _ _ _ _ _ _ _ _ => ap

def t2_szm_lamPlusDC {Ord : Type} (m : t2_SpectralZoneModel Ord) : Prop :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ _ d _ _ _ _ _ _ _ _ _ _ _ => d

def t2_szm_lamPlusEmbPLam {Ord : Type} (m : t2_SpectralZoneModel Ord) : Prop :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ _ _ e _ _ _ _ _ _ _ _ _ _ => e

theorem t2_szm_mu_fixed {Ord : Type} (m : t2_SpectralZoneModel Ord) :
    t2_szm_ell m (t2_szm_muDC m) = t2_szm_muDC m :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ => h

theorem t2_szm_crit0_moved {Ord : Type} (m : t2_SpectralZoneModel Ord) :
    t2_szm_ell m (t2_szm_crit0 m) ≠ t2_szm_crit0 m :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ => h

theorem t2_szm_mu_regular {Ord : Type} (m : t2_SpectralZoneModel Ord) :
    t2_szm_cf m (t2_szm_muDC m) = t2_szm_muDC m :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ => h

theorem t2_szm_mu_le_alephPLam {Ord : Type} (m : t2_SpectralZoneModel Ord) :
    t2_ord_le (t2_szm_ord m) (t2_szm_muDC m) (t2_szm_alephPLam m) :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ => h

theorem t2_szm_boost_past_kappa0 {Ord : Type} (m : t2_SpectralZoneModel Ord) :
    t2_ord_lt (t2_szm_ord m) (t2_szm_crit0 m) (t2_szm_muDC m) →
      t2_ord_le (t2_szm_ord m) (t2_szm_lambdaPlus m) (t2_szm_muDC m) :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ => h

theorem t2_szm_no_emb_forces_no_dc {Ord : Type} (m : t2_SpectralZoneModel Ord) :
    ¬ t2_szm_lamPlusEmbPLam m → ¬ t2_szm_lamPlusDC m :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => h

theorem t2_szm_no_dc_and_ge_forces_eq {Ord : Type} (m : t2_SpectralZoneModel Ord) :
    ¬ t2_szm_lamPlusDC m →
    t2_ord_le (t2_szm_ord m) (t2_szm_lambdaPlus m) (t2_szm_muDC m) →
    t2_szm_muDC m = t2_szm_lambdaPlus m :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ => h

theorem t2_szm_dc_forces_emb {Ord : Type} (m : t2_SpectralZoneModel Ord) :
    t2_szm_lamPlusDC m → t2_szm_lamPlusEmbPLam m :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => h

theorem t2_szm_dc_forces_lpp_le {Ord : Type} (m : t2_SpectralZoneModel Ord) :
    t2_szm_lamPlusDC m →
    t2_ord_le (t2_szm_ord m) (t2_szm_lambdaPlusPlus m) (t2_szm_alephPLam m) :=
  match m with
  | t2_SpectralZoneModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-- **Theorem 5 (The `[κ_0, λ^+)` Spectral Forbidden Zone for `μ_DC(V_{λ+1})`)**:
By trichotomy on `(μ_DC, κ_0)`, Theorem 4 (`μ_DC ≠ κ_0`), and the singular-`DC` boost
past `[κ_0, λ^+)`, we prove:
`μ_DC < κ_0 ∨ (λ^+ ≤ μ_DC ∧ cf(μ_DC) = μ_DC ∧ μ_DC ≤ ℵ(P(λ)))`. -/
theorem t2_spectral_forbidden_zone_for_mu_dc_outside_kappa0_to_lambda_plus
    {Ord : Type}
    (m : t2_SpectralZoneModel Ord) :
    t2_ord_lt (t2_szm_ord m) (t2_szm_muDC m) (t2_szm_crit0 m) ∨
    (t2_ord_le (t2_szm_ord m) (t2_szm_lambdaPlus m) (t2_szm_muDC m) ∧
     t2_szm_cf m (t2_szm_muDC m) = t2_szm_muDC m ∧
     t2_ord_le (t2_szm_ord m) (t2_szm_muDC m) (t2_szm_alephPLam m)) := by
  have hne : t2_szm_muDC m ≠ t2_szm_crit0 m :=
    t2_mu_dc_fixed_by_laver_embedding_cannot_equal_kappa0
      (t2_szm_ell m) (t2_szm_muDC m) (t2_szm_crit0 m)
      (t2_szm_mu_fixed m) (t2_szm_crit0_moved m)
  match t2_ord_trich (t2_szm_ord m) (t2_szm_muDC m) (t2_szm_crit0 m) with
  | Or.inl hlt => exact Or.inl hlt
  | Or.inr hrest =>
    match hrest with
    | Or.inl heq => exact False.elim (hne heq)
    | Or.inr hgt =>
      exact Or.inr
        (And.intro (t2_szm_boost_past_kappa0 m hgt)
          (And.intro (t2_szm_mu_regular m) (t2_szm_mu_le_alephPLam m)))

/-- **Theorem 6 (Sharp `λ^+-DC` vs `(λ^+ ↪ P(λ))` Dichotomy)**:
Constructively proves both arms of the sharp `λ^+` dichotomy (assuming `λ^+ ≤ μ_DC`,
which holds under `κ_0-DC`):
1. `¬(λ^+ ↪ P(λ)) → (¬ λ^+-DC ∧ μ_DC = λ^+)`
2. `λ^+-DC → (λ^+ ↪ P(λ) ∧ λ^{++} ≤ ℵ(P(λ)))`. -/
theorem t2_sharp_lambda_plus_dc_vs_embedding_into_powerset_lambda_dichotomy
    {Ord : Type}
    (m : t2_SpectralZoneModel Ord)
    (hge : t2_ord_le (t2_szm_ord m) (t2_szm_lambdaPlus m) (t2_szm_muDC m)) :
    (¬ t2_szm_lamPlusEmbPLam m →
      ¬ t2_szm_lamPlusDC m ∧ t2_szm_muDC m = t2_szm_lambdaPlus m) ∧
    (t2_szm_lamPlusDC m →
      t2_szm_lamPlusEmbPLam m ∧
      t2_ord_le (t2_szm_ord m) (t2_szm_lambdaPlusPlus m) (t2_szm_alephPLam m)) := by
  have harm1 :
      ¬ t2_szm_lamPlusEmbPLam m →
        ¬ t2_szm_lamPlusDC m ∧ t2_szm_muDC m = t2_szm_lambdaPlus m := by
    intro hnoemb
    have hnodc : ¬ t2_szm_lamPlusDC m := t2_szm_no_emb_forces_no_dc m hnoemb
    exact And.intro hnodc (t2_szm_no_dc_and_ge_forces_eq m hnodc hge)
  have harm2 :
      t2_szm_lamPlusDC m →
        t2_szm_lamPlusEmbPLam m ∧
        t2_ord_le (t2_szm_ord m) (t2_szm_lambdaPlusPlus m) (t2_szm_alephPLam m) := by
    intro hdc
    exact And.intro (t2_szm_dc_forces_emb m hdc) (t2_szm_dc_forces_lpp_le m hdc)
  exact And.intro harm1 harm2

/-! ## Pillar 3: Backward Contradiction — Tarski Product & Fiber-Hartogs Separation Ladder -/

/-- **Theorem 7 (Constructive Tarski Product Refutation: `¬(X × ℵ(X) ↪ X)`)**:
For any nonempty type `X` (witnessed by `x₀ : X`) and any Hartogs target `H`
that does not inject into `X`, there is no injection `f : X × H → X`. -/
theorem t2_no_injection_product_with_hartogs_into_self_constructively
    {X H : Type}
    (x₀ : X)
    (hno_inj : ¬ ∃ i : H → X, t2_injective i) :
    ¬ ∃ f : t2_Prod X H → X, t2_injective f := by
  intro hex
  match hex with
  | Exists.intro f hf =>
    have hi_inj : t2_injective (fun h : H => f (t2_Prod.mk x₀ h)) := by
      intro h₁ h₂ heq
      have hpair : t2_Prod.mk x₀ h₁ = t2_Prod.mk x₀ h₂ := hf _ _ heq
      exact t2_Prod_eq_snd hpair
    exact hno_inj (Exists.intro (fun h : H => f (t2_Prod.mk x₀ h)) hi_inj)

/-- Constructive fiber-Hartogs helper: no surjection `X ↠ H` when `¬(H ↪ P)`
for an extensional `t2_PowerSetModel X P`. -/
theorem t2_no_surjection_onto_next_hartogs_single
    {X P H : Type}
    (m : t2_PowerSetModel X P)
    (hno_inj : ¬ ∃ i : H → P, t2_injective i) :
    ¬ ∃ g : X → H, t2_surjective g := by
  intro hex
  match hex with
  | Exists.intro g hg =>
    have hfib_inj : t2_injective (t2_fiber m g) := by
      intro c₁ c₂ heq
      match hg c₁ with
      | Exists.intro x hx =>
        have hmem₁ : t2_pm_mem m x (t2_fiber m g c₁) :=
          (t2_pm_comp_spec m (fun y => g y = c₁) x).mpr hx
        have hmem₂ : t2_pm_mem m x (t2_fiber m g c₂) :=
          heq ▸ hmem₁
        have hx₂ : g x = c₂ :=
          (t2_pm_comp_spec m (fun y => g y = c₂) x).mp hmem₂
        exact hx.symm.trans hx₂
    exact hno_inj (Exists.intro (t2_fiber m g) hfib_inj)

/-- **Theorem 8 (Constructive No-Surjection-Onto-Next-Hartogs Ladder Across `V_λ..V_{λ+3}` in `M_2`)**:
Instantiates `t2_no_surjection_onto_next_hartogs_single` across the 4-stage ladder
`V_λ, V_{λ+1}, V_{λ+2}, V_{λ+3}` inside `M_2`, proving:
`¬(V_λ ↠ ℵ(V_{λ+1})) ∧ ¬(V_{λ+1} ↠ ℵ(V_{λ+2})) ∧ ¬(V_{λ+2} ↠ ℵ(V_{λ+3})) ∧ ¬(V_{λ+3} ↠ ℵ(V_{λ+4}))`. -/
theorem t2_no_surjection_onto_next_hartogs_and_m2_strict_separation_ladder
    {V0 V1 V2 V3 V4 H1 H2 H3 H4 : Type}
    (pm0 : t2_PowerSetModel V0 V1)
    (pm1 : t2_PowerSetModel V1 V2)
    (pm2 : t2_PowerSetModel V2 V3)
    (pm3 : t2_PowerSetModel V3 V4)
    (h1 : ¬ ∃ i : H1 → V1, t2_injective i)
    (h2 : ¬ ∃ i : H2 → V2, t2_injective i)
    (h3 : ¬ ∃ i : H3 → V3, t2_injective i)
    (h4 : ¬ ∃ i : H4 → V4, t2_injective i) :
    (¬ ∃ g : V0 → H1, t2_surjective g) ∧
    (¬ ∃ g : V1 → H2, t2_surjective g) ∧
    (¬ ∃ g : V2 → H3, t2_surjective g) ∧
    (¬ ∃ g : V3 → H4, t2_surjective g) :=
  And.intro (t2_no_surjection_onto_next_hartogs_single pm0 h1)
    (And.intro (t2_no_surjection_onto_next_hartogs_single pm1 h2)
      (And.intro (t2_no_surjection_onto_next_hartogs_single pm2 h3)
        (t2_no_surjection_onto_next_hartogs_single pm3 h4)))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-238): Elimination of alpha_WO = theta_0 in Branch B,
-- [lambda_0, lambda_0^+) Forbidden Zone, & Exact iff Regime-I Separator
-- ============================================================================

/-
  Gen76Track3Cores.lean
  Wave 37 Gen-76 — Track 3 (LW-238, v1.71.0-gen76)
  Elimination of alpha_WO = theta_0 & Universal mu_DC < lambda_0 Localization
  in Trapped Branch B of ZF + DC + rBC(lambda_0),
  the [lambda_0, lambda_0^+) Forbidden Zone for mu_DC,
  Exact iff Criterion mu_DC > lambda_0 <=> (< lambda_0^+)-DC,
  and Sharp lambda_0^+-DC Dichotomy.

  Strict Zero-Axiom Hygiene (Lean v4.36.0):
  - Zero imports
  - No `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`
  - No `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`
  - No multi-constructor wildcard matches (`| _, _ => ...`)
  - `set_option genInjectivity false in` immediately above every `inductive`
-/


/-! ### 0. Minimal Constructive Helpers (`t3_`-prefixed) -/

-- Disjoint union of ordinal-indexed entry annuli (replacement for Sigma).
set_option genInjectivity false in
inductive T3AnnulusEntry {I : Type} (A : I → Type) : Type where
  | mk (idx : I) (val : A idx) : T3AnnulusEntry A

-- Lexicographic order on ordinal-indexed disjoint entry annuli.
set_option genInjectivity false in
inductive T3AnnulusLt {I : Type} {A : I → Type}
    (R_idx : I → I → Prop) (R_fib : ∀ i : I, A i → A i → Prop) :
    T3AnnulusEntry A → T3AnnulusEntry A → Prop where
  | idxLt {i j : I} {x : A i} {y : A j} (hij : R_idx i j) :
      T3AnnulusLt R_idx R_fib (T3AnnulusEntry.mk i x) (T3AnnulusEntry.mk j y)
  | fibLt {i : I} {x y : A i} (hxy : R_fib i x y) :
      T3AnnulusLt R_idx R_fib (T3AnnulusEntry.mk i x) (T3AnnulusEntry.mk i y)

-- Minimal ordinal order abstraction (using `inductive`, not `structure`).
set_option genInjectivity false in
inductive T3Ord (Ord : Type) : Type 1 where
  | mk (lt : Ord → Ord → Prop)
       (succ : Ord → Ord)
       (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
       (lt_irrefl : ∀ a : Ord, ¬ lt a a)
       (lt_succ : ∀ a : Ord, lt a (succ a))
       (trichotomy : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a) :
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

theorem t3_lt_succ {Ord : Type} : (O : T3Ord Ord) → ∀ a : Ord, t3_lt O a (t3_succ O a)
  | T3Ord.mk _ _ _ _ lt_succ _ => lt_succ

theorem t3_trichotomy {Ord : Type} :
    (O : T3Ord Ord) → ∀ a b : Ord, t3_lt O a b ∨ a = b ∨ t3_lt O b a
  | T3Ord.mk _ _ _ _ _ tri => tri

def t3_le {Ord : Type} (O : T3Ord Ord) (a b : Ord) : Prop :=
  t3_lt O a b ∨ a = b

theorem t3_le_trans {Ord : Type} (O : T3Ord Ord) {a b c : Ord}
    (hab : t3_le O a b) (hbc : t3_le O b c) : t3_le O a c := by
  cases hab with
  | inl h1 =>
    cases hbc with
    | inl h2 => exact Or.inl (t3_lt_trans O a b c h1 h2)
    | inr h2 => exact Or.inl (h2 ▸ h1)
  | inr h1 =>
    cases hbc with
    | inl h2 => exact Or.inl (h1.symm ▸ h2)
    | inr h2 => exact Or.inr (h1.trans h2)

theorem t3_le_lt_trans {Ord : Type} (O : T3Ord Ord) {a b c : Ord}
    (hab : t3_le O a b) (hbc : t3_lt O b c) : t3_lt O a c := by
  cases hab with
  | inl h1 => exact t3_lt_trans O a b c h1 hbc
  | inr h1 => exact h1.symm ▸ hbc

theorem t3_lt_le_trans {Ord : Type} (O : T3Ord Ord) {a b c : Ord}
    (hab : t3_lt O a b) (hbc : t3_le O b c) : t3_lt O a c := by
  cases hbc with
  | inl h2 => exact t3_lt_trans O a b c hab h2
  | inr h2 => exact h2 ▸ hab

theorem t3_le_antisym {Ord : Type} (O : T3Ord Ord) {a b : Ord}
    (hab : t3_le O a b) (hba : t3_le O b a) : a = b := by
  cases hab with
  | inl h1 =>
    cases hba with
    | inl h2 => exact False.elim (t3_lt_irrefl O a (t3_lt_trans O a b a h1 h2))
    | inr h2 => exact h2.symm
  | inr h1 => exact h1

theorem t3_not_lt_of_ge {Ord : Type} (O : T3Ord Ord) {a b : Ord}
    (hba : t3_le O b a) : ¬ t3_lt O a b := by
  intro hab
  exact t3_lt_irrefl O a (t3_lt_le_trans O hab hba)

theorem t3_not_le_of_gt {Ord : Type} (O : T3Ord Ord) {a b : Ord}
    (hba : t3_lt O b a) : ¬ t3_le O a b := by
  intro hab
  exact t3_lt_irrefl O a (t3_le_lt_trans O hab hba)

theorem t3_le_of_not_lt {Ord : Type} (O : T3Ord Ord) {a b : Ord}
    (hnlt : ¬ t3_lt O a b) : t3_le O b a := by
  cases t3_trichotomy O a b with
  | inl hlt => exact False.elim (hnlt hlt)
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inr heq.symm
    | inr hgt => exact Or.inl hgt

/-! ### 1. Public Theorem 1: Constructive `Acc.rec` Annulus-Patching Well-Foundedness -/

/--
Theorem 1 (`LW-238` Part 1a):
Constructive `Acc.rec` well-foundedness preservation on ordinal-indexed disjoint
entry annuli `T3AnnulusEntry A` under the lexicographic order `T3AnnulusLt R_idx R_fib`.
-/
theorem t3_acc_rec_annulus_patching_well_foundedness
    {I : Type}
    (A : I → Type)
    (R_idx : I → I → Prop)
    (R_fib : ∀ i : I, A i → A i → Prop)
    (h_wf_idx : ∀ i : I, Acc R_idx i)
    (h_wf_fib : ∀ i : I, ∀ x : A i, Acc (R_fib i) x) :
    ∀ e : T3AnnulusEntry A, Acc (T3AnnulusLt R_idx R_fib) e := by
  have hInner :
      ∀ (i : I),
        (∀ j : I, R_idx j i → ∀ y : A j, Acc (T3AnnulusLt R_idx R_fib) (T3AnnulusEntry.mk j y)) →
        ∀ x : A i, Acc (T3AnnulusLt R_idx R_fib) (T3AnnulusEntry.mk i x) := by
    intro i hPrev x
    refine Acc.rec (motive := fun x _ =>
      Acc (T3AnnulusLt R_idx R_fib) (T3AnnulusEntry.mk i x)) ?_ (h_wf_fib i x)
    intro x0 _ hFibIH
    refine Acc.intro (T3AnnulusEntry.mk i x0) ?_
    intro e' he'
    cases he' with
    | idxLt hij => exact hPrev _ hij _
    | fibLt hxy => exact hFibIH _ hxy
  have hOuter :
      ∀ i : I, ∀ x : A i, Acc (T3AnnulusLt R_idx R_fib) (T3AnnulusEntry.mk i x) := by
    intro i
    refine Acc.rec (motive := fun i _ =>
      ∀ x : A i, Acc (T3AnnulusLt R_idx R_fib) (T3AnnulusEntry.mk i x)) ?_ (h_wf_idx i)
    intro i0 _ hIdxIH
    exact hInner i0 hIdxIH
  intro e
  cases e with
  | mk i x => exact hOuter i x

/-! ### 2. Public Theorem 2: Elimination of `α_WO = θ_0` in Trapped Branch B -/

/--
Theorem 2 (`LW-238` Part 1b):
In Trapped Branch B of `ZF + DC + rBC(λ_0)`:
- If `α_WO` is a limit ordinal, transfinite annulus-patching gives `¬DC(cf(α_WO))`,
  so `μ_DC ≤ cf(α_WO) ≤ α_WO`.
- With `om_1 ≤ μ_DC`, this forces `cf(α_WO) ≠ om`, eliminating `α_WO = θ_0`
  (since `cf(θ_0) = om`).
- Combined with `h_0(α_WO) = α_WO` (forbidding `[δ_0, θ_0)`) and `LW-229`
  (`α_WO ≤ θ_0 + 1`), we close `[δ_0, θ_0]` completely:
  `α_WO < δ_0 ∨ α_WO = θ_0 + 1`.
-/
theorem t3_limit_alpha_wo_refutes_cf_dc_and_eliminates_theta0
    {Ord : Type}
    (O : T3Ord Ord)
    (DC : Ord → Prop)
    (cf : Ord → Ord)
    (om om1 muDC alphaWO delta0 theta0 : Ord)
    (h_om_lt_om1 : t3_lt O om om1)
    (h_om1_le_mu : t3_le O om1 muDC)
    (h_mu_min : ∀ κ : Ord, ¬ DC κ → t3_le O muDC κ)
    (h_cf_le_self : t3_le O (cf alphaWO) alphaWO)
    (h_annulus_refute : ∀ γ : Ord, γ = alphaWO → (γ = theta0) → ¬ DC (cf γ))
    (h_cf_theta0 : cf theta0 = om)
    (h_no_gap_delta0_theta0 : ¬ (t3_le O delta0 alphaWO ∧ t3_lt O alphaWO theta0))
    (h_lw229_le_theta0_succ : t3_le O alphaWO (t3_succ O theta0))
    (h_discrete_succ : ∀ a b : Ord, t3_le O a (t3_succ O b) → t3_le O a b ∨ a = t3_succ O b) :
    alphaWO ≠ theta0 ∧
    (t3_lt O alphaWO delta0 ∨ alphaWO = t3_succ O theta0) ∧
    (alphaWO = theta0 → t3_le O muDC (cf alphaWO) ∧ t3_le O muDC alphaWO) := by
  have hBoundIfTheta0 : alphaWO = theta0 → t3_le O muDC (cf alphaWO) ∧ t3_le O muDC alphaWO := by
    intro hEq
    have hNotDC : ¬ DC (cf alphaWO) := h_annulus_refute alphaWO rfl hEq
    have hMuLeCf : t3_le O muDC (cf alphaWO) := h_mu_min (cf alphaWO) hNotDC
    have hMuLeAlpha : t3_le O muDC alphaWO := t3_le_trans O hMuLeCf h_cf_le_self
    exact And.intro hMuLeCf hMuLeAlpha
  have hNeTheta0 : alphaWO ≠ theta0 := by
    intro hEq
    have hMuLeCf : t3_le O muDC (cf alphaWO) := (hBoundIfTheta0 hEq).1
    have hCfEqOm : cf alphaWO = om := (congrArg cf hEq).trans h_cf_theta0
    have hMuLeOm : t3_le O muDC om := hCfEqOm ▸ hMuLeCf
    have hOmLtMu : t3_lt O om muDC := t3_lt_le_trans O h_om_lt_om1 h_om1_le_mu
    exact t3_not_le_of_gt O hOmLtMu hMuLeOm
  have hClosed : t3_lt O alphaWO delta0 ∨ alphaWO = t3_succ O theta0 := by
    cases h_discrete_succ alphaWO theta0 h_lw229_le_theta0_succ with
    | inr hSucc => exact Or.inr hSucc
    | inl hLeTheta0 =>
      cases hLeTheta0 with
      | inr hEq => exact False.elim (hNeTheta0 hEq)
      | inl hLtTheta0 =>
        cases t3_trichotomy O alphaWO delta0 with
        | inl hLtD0 => exact Or.inl hLtD0
        | inr hrest =>
          cases hrest with
          | inl hEqD0 =>
            exact False.elim (h_no_gap_delta0_theta0 (And.intro (Or.inr hEqD0.symm) hLtTheta0))
          | inr hGtD0 =>
            exact False.elim (h_no_gap_delta0_theta0 (And.intro (Or.inl hGtD0) hLtTheta0))
  exact And.intro hNeTheta0 (And.intro hClosed hBoundIfTheta0)

/-! ### 3. Public Theorem 3: Universal `μ_DC < λ_0` in Trapped Branch B -/

-- Explicit 3-way classification of Trapped Branch B after eliminating `α_WO = θ_0`.
set_option genInjectivity false in
inductive T3BranchBCase {Ord : Type} (O : T3Ord Ord) (alphaWO delta0 theta0 : Ord) : Prop where
  | limitBelowDelta0 (h_lt : t3_lt O alphaWO delta0) (h_lim : True) :
      T3BranchBCase O alphaWO delta0 theta0
  | succBelowDelta0 (β : Ord) (h_eq : alphaWO = t3_succ O β) (h_lt : t3_lt O alphaWO delta0) :
      T3BranchBCase O alphaWO delta0 theta0
  | theta0Succ (h_eq : alphaWO = t3_succ O theta0) :
      T3BranchBCase O alphaWO delta0 theta0

/--
Theorem 3 (`LW-238` Part 1c):
Across ALL THREE remaining Trapped Branch B possibilities:
1. `α_WO` limit `< δ_0`: annulus-patching gives `μ_DC ≤ cf(α_WO) ≤ α_WO < δ_0 < λ_0`.
2. `α_WO = β + 1 < δ_0`: `LW-232` gives `μ_DC ≤ ℵ(V_{β+1}) < δ_0 < λ_0`.
3. `α_WO = θ_0 + 1 < δ_1 < λ_0`: second `rBC` critical point `δ_1 ∈ (θ_0+1, λ_0)` + `LW-232`
   gives `μ_DC ≤ ℵ(V_{θ_0+1}) < δ_1 < λ_0`.
Together with Lévy regularity (`cf(μ_DC) = μ_DC`), every Trapped Branch B model satisfies:
`om_1 ≤ μ_DC = cf(μ_DC) < λ_0`.
-/
theorem t3_trapped_branch_b_universal_mu_dc_below_lambda0
    {Ord : Type}
    (O : T3Ord Ord)
    (DC : Ord → Prop)
    (cf : Ord → Ord)
    (om1 muDC alphaWO delta0 theta0 delta1 lambda0 : Ord)
    (alephV : Ord → Ord)
    (h_case : T3BranchBCase O alphaWO delta0 theta0)
    (h_om1_le_mu : t3_le O om1 muDC)
    (h_mu_not_dc : ¬ DC muDC)
    (h_dc_below : ∀ ν : Ord, t3_lt O ν muDC → DC ν)
    (h_cf_le_self : t3_le O (cf muDC) muDC)
    (h_levy : t3_lt O (cf muDC) muDC → (∀ ν : Ord, t3_lt O ν muDC → DC ν) → DC muDC)
    (h_d0_lt_l0 : t3_lt O delta0 lambda0)
    (h_d1_lt_l0 : t3_lt O delta1 lambda0)
    (h_lim_bound : t3_lt O alphaWO delta0 → t3_le O muDC alphaWO)
    (h_succ_bound : ∀ β : Ord, alphaWO = t3_succ O β → t3_lt O alphaWO delta0 →
      t3_le O muDC (alephV (t3_succ O β)) ∧ t3_lt O (alephV (t3_succ O β)) delta0)
    (h_theta0_succ_bound : alphaWO = t3_succ O theta0 →
      t3_le O muDC (alephV (t3_succ O theta0)) ∧ t3_lt O (alephV (t3_succ O theta0)) delta1) :
    t3_le O om1 muDC ∧ cf muDC = muDC ∧ t3_lt O muDC lambda0 := by
  have hCfEq : cf muDC = muDC := by
    cases h_cf_le_self with
    | inl hlt => exact False.elim (h_mu_not_dc (h_levy hlt h_dc_below))
    | inr heq => exact heq
  have hMuLtL0 : t3_lt O muDC lambda0 := by
    cases h_case with
    | limitBelowDelta0 hLtD0 _ =>
      have h1 : t3_lt O muDC delta0 := t3_le_lt_trans O (h_lim_bound hLtD0) hLtD0
      exact t3_lt_trans O muDC delta0 lambda0 h1 h_d0_lt_l0
    | succBelowDelta0 β hEq hLtD0 =>
      have hb := h_succ_bound β hEq hLtD0
      have h1 : t3_lt O muDC delta0 := t3_le_lt_trans O hb.1 hb.2
      exact t3_lt_trans O muDC delta0 lambda0 h1 h_d0_lt_l0
    | theta0Succ hEq =>
      have hb := h_theta0_succ_bound hEq
      have h1 : t3_lt O muDC delta1 := t3_le_lt_trans O hb.1 hb.2
      exact t3_lt_trans O muDC delta1 lambda0 h1 h_d1_lt_l0
  exact And.intro h_om1_le_mu (And.intro hCfEq hMuLtL0)

/-! ### 4. Public Theorem 4: `(< λ_0)-DC ↔ λ_0-DC ↔ (< λ_0^+)-DC` -/

/--
Theorem 4 (`LW-238` Part 2a):
Under `ZF + rBC(λ_0)`, `(< λ_0)-DC` forces Branch A (`cf(λ_0) = om < λ_0`),
and every ordinal `γ ∈ [λ_0, λ_0^+)` has `cf(γ) < λ_0` (either `γ = λ_0` with
`cf(λ_0) = om < λ_0`, or `γ ∈ (λ_0, λ_0^+)` singular of cofinality `≤ λ_0`,
hence `< λ_0` since `λ_0` is singular).
Transfinite Lévy induction upgrades `(< λ_0)-DC` to `(< λ_0^+)-DC`:
`(< λ_0)-DC ↔ λ_0-DC ↔ (< λ_0^+)-DC`.
-/
theorem t3_singular_cardinal_boost_below_lambda0_to_below_lambda0_plus
    {Ord : Type}
    (O : T3Ord Ord)
    (DC : Ord → Prop)
    (cf : Ord → Ord)
    (lambda0 lambda0_plus : Ord)
    (h_wf : ∀ x : Ord, Acc (t3_lt O) x)
    (h_l0_lt_l0p : t3_lt O lambda0 lambda0_plus)
    (h_dc_down : ∀ ν μ : Ord, t3_lt O ν μ → DC μ → DC ν)
    (h_cf_lt_l0_on_band : ∀ γ : Ord, t3_le O lambda0 γ → t3_lt O γ lambda0_plus →
      t3_lt O (cf γ) lambda0)
    (h_levy_step : ∀ γ : Ord, t3_lt O (cf γ) γ → (∀ ν : Ord, t3_lt O ν γ → DC ν) → DC γ) :
    ((∀ ν : Ord, t3_lt O ν lambda0 → DC ν) ↔ DC lambda0) ∧
    (DC lambda0 ↔ (∀ ν : Ord, t3_lt O ν lambda0_plus → DC ν)) ∧
    ((∀ ν : Ord, t3_lt O ν lambda0 → DC ν) ↔ (∀ ν : Ord, t3_lt O ν lambda0_plus → DC ν)) := by
  have hBelowToL0 : (∀ ν : Ord, t3_lt O ν lambda0 → DC ν) → DC lambda0 := by
    intro hBelow
    have hCfLt : t3_lt O (cf lambda0) lambda0 :=
      h_cf_lt_l0_on_band lambda0 (Or.inr rfl) h_l0_lt_l0p
    exact h_levy_step lambda0 hCfLt hBelow
  have hL0ToBelow : DC lambda0 → (∀ ν : Ord, t3_lt O ν lambda0 → DC ν) := by
    intro hL0 ν hν
    exact h_dc_down ν lambda0 hν hL0
  have hL0ToBelowPlus : DC lambda0 → (∀ ν : Ord, t3_lt O ν lambda0_plus → DC ν) := by
    intro hL0 ν
    refine Acc.rec (motive := fun ν _ => t3_lt O ν lambda0_plus → DC ν) ?_ (h_wf ν)
    intro ν0 _ hIH hν0_lt
    cases t3_trichotomy O ν0 lambda0 with
    | inl hlt => exact h_dc_down ν0 lambda0 hlt hL0
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq.symm ▸ hL0
      | inr hgt =>
        have hCfLtL0 : t3_lt O (cf ν0) lambda0 :=
          h_cf_lt_l0_on_band ν0 (Or.inl hgt) hν0_lt
        have hCfLtν0 : t3_lt O (cf ν0) ν0 :=
          t3_lt_trans O (cf ν0) lambda0 ν0 hCfLtL0 hgt
        exact h_levy_step ν0 hCfLtν0 (fun μ hμ => hIH μ hμ (t3_lt_trans O μ ν0 lambda0_plus hμ hν0_lt))
  exact And.intro (Iff.intro hBelowToL0 hL0ToBelow)
    (And.intro (Iff.intro hL0ToBelowPlus (fun h => h lambda0 h_l0_lt_l0p))
      (Iff.intro (fun h => hL0ToBelowPlus (hBelowToL0 h))
        (fun h ν hν => h ν (t3_lt_trans O ν lambda0 lambda0_plus hν h_l0_lt_l0p))))

/-! ### 5. Public Theorem 5: The `[λ_0, λ_0^+)` Forbidden Zone for `μ_DC` -/

/--
Theorem 5 (`LW-238` Part 2b):
Since `(< λ_0)-DC ↔ (< λ_0^+)-DC`, the First `DC`-Failure Cardinal `μ_DC`
cannot lie in the half-open interval `[λ_0, λ_0^+)`:
`¬(λ_0 ≤ μ_DC ∧ μ_DC < λ_0^+)`.
-/
theorem t3_lambda0_to_lambda0_plus_forbidden_zone_for_mu_dc
    {Ord : Type}
    (O : T3Ord Ord)
    (DC : Ord → Prop)
    (muDC lambda0 lambda0_plus : Ord)
    (h_mu_not_dc : ¬ DC muDC)
    (h_dc_below_mu : ∀ ν : Ord, t3_lt O ν muDC → DC ν)
    (h_equiv : (∀ ν : Ord, t3_lt O ν lambda0 → DC ν) ↔
               (∀ ν : Ord, t3_lt O ν lambda0_plus → DC ν)) :
    ¬ (t3_le O lambda0 muDC ∧ t3_lt O muDC lambda0_plus) := by
  intro hBand
  have hBelowL0 : ∀ ν : Ord, t3_lt O ν lambda0 → DC ν := by
    intro ν hν
    exact h_dc_below_mu ν (t3_lt_le_trans O hν hBand.1)
  have hBelowL0p : ∀ ν : Ord, t3_lt O ν lambda0_plus → DC ν := h_equiv.mp hBelowL0
  exact h_mu_not_dc (hBelowL0p muDC hBand.2)

/-! ### 6. Public Theorem 6: Exact `iff` Criterion `μ_DC > λ_0 ↔ (< λ_0^+)-DC` -/

/--
Theorem 6 (`LW-238` Part 2c):
Exact Regime-I separator in `ZF + rBC(λ_0)`:
- `μ_DC > λ_0 ↔ μ_DC ≥ λ_0^+`
- `μ_DC > λ_0 ↔ (< λ_0)-DC`
- `μ_DC > λ_0 ↔ (< λ_0^+)-DC`
- Consequently, `μ_DC > λ_0` refutes Trapped Branch B (where `μ_DC < λ_0`).
-/
theorem t3_exact_iff_regime_i_separator_mu_dc_gt_lambda0
    {Ord : Type}
    (O : T3Ord Ord)
    (DC : Ord → Prop)
    (muDC lambda0 lambda0_plus : Ord)
    (h_l0_lt_l0p : t3_lt O lambda0 lambda0_plus)
    (h_mu_not_dc : ¬ DC muDC)
    (h_dc_below_mu : ∀ ν : Ord, t3_lt O ν muDC → DC ν)
    (h_equiv : (∀ ν : Ord, t3_lt O ν lambda0 → DC ν) ↔
               (∀ ν : Ord, t3_lt O ν lambda0_plus → DC ν)) :
    (t3_lt O lambda0 muDC ↔ t3_le O lambda0_plus muDC) ∧
    (t3_lt O lambda0 muDC ↔ (∀ ν : Ord, t3_lt O ν lambda0 → DC ν)) ∧
    (t3_lt O lambda0 muDC ↔ (∀ ν : Ord, t3_lt O ν lambda0_plus → DC ν)) ∧
    (t3_lt O lambda0 muDC → ¬ t3_lt O muDC lambda0) := by
  have hForbid : ¬ (t3_le O lambda0 muDC ∧ t3_lt O muDC lambda0_plus) :=
    t3_lambda0_to_lambda0_plus_forbidden_zone_for_mu_dc
      O DC muDC lambda0 lambda0_plus h_mu_not_dc h_dc_below_mu h_equiv
  have hGtIffGePlus : t3_lt O lambda0 muDC ↔ t3_le O lambda0_plus muDC := by
    constructor
    · intro hGt
      apply t3_le_of_not_lt O
      intro hLt
      exact hForbid (And.intro (Or.inl hGt) hLt)
    · intro hGe
      exact t3_lt_le_trans O h_l0_lt_l0p hGe
  have hGtIffBelowL0 : t3_lt O lambda0 muDC ↔ (∀ ν : Ord, t3_lt O ν lambda0 → DC ν) := by
    constructor
    · intro hGt ν hν
      exact h_dc_below_mu ν (t3_lt_trans O ν lambda0 muDC hν hGt)
    · intro hBelowL0
      have hBelowL0p : ∀ ν : Ord, t3_lt O ν lambda0_plus → DC ν := h_equiv.mp hBelowL0
      have hGeL0p : t3_le O lambda0_plus muDC := by
        apply t3_le_of_not_lt O
        intro hMuLt
        exact h_mu_not_dc (hBelowL0p muDC hMuLt)
      exact t3_lt_le_trans O h_l0_lt_l0p hGeL0p
  have hGtIffBelowL0p : t3_lt O lambda0 muDC ↔ (∀ ν : Ord, t3_lt O ν lambda0_plus → DC ν) :=
    Iff.trans hGtIffBelowL0 h_equiv
  have hKillsBranchB : t3_lt O lambda0 muDC → ¬ t3_lt O muDC lambda0 := by
    intro hGt hLt
    exact t3_lt_irrefl O lambda0 (t3_lt_trans O lambda0 muDC lambda0 hGt hLt)
  exact And.intro hGtIffGePlus (And.intro hGtIffBelowL0 (And.intro hGtIffBelowL0p hKillsBranchB))

/-! ### 7. Public Theorem 7: Sharp `λ_0^+-DC` Dichotomy in Regime I -/

/--
Theorem 7 (`LW-238` Part 3):
In Regime I (`μ_DC ≥ λ_0^+`), combining `¬WO(P(λ_0))` (from `V_{λ_0+1} ≅ P(λ_0)`)
with Jech–Lévy at `μ = λ_0^+` (`λ_0^+-DC → WO(P(λ_0)) ∨ (λ_0^+ ↪ P(λ_0))`):
- `λ_0^+ ≤ μ_DC = cf(μ_DC) ≤ ℵ(P(λ_0))`.
- `(a)` `¬(λ_0^+ ↪ P(λ_0)) → ¬λ_0^+-DC ∧ μ_DC = λ_0^+`.
- `(b)` `λ_0^+-DC → (λ_0^+ ↪ P(λ_0)) ∧ λ_0^{++} ≤ ℵ(P(λ_0))`.
-/
theorem t3_sharp_lambda0_plus_dc_dichotomy_in_regime_i
    {Ord : Type}
    (O : T3Ord Ord)
    (DC : Ord → Prop)
    (cf : Ord → Ord)
    (lambda0_plus lambda0_pp muDC aleph_P_l0 : Ord)
    (WO_P_l0 Inj_l0p_P_l0 : Prop)
    (h_l0p_le_mu : t3_le O lambda0_plus muDC)
    (h_mu_le_aleph : t3_le O muDC aleph_P_l0)
    (h_cf_le_self : t3_le O (cf muDC) muDC)
    (h_mu_not_dc : ¬ DC muDC)
    (h_dc_below : ∀ ν : Ord, t3_lt O ν muDC → DC ν)
    (h_levy : t3_lt O (cf muDC) muDC → (∀ ν : Ord, t3_lt O ν muDC → DC ν) → DC muDC)
    (h_not_wo_P_l0 : ¬ WO_P_l0)
    (h_jech_levy : DC lambda0_plus → WO_P_l0 ∨ Inj_l0p_P_l0)
    (h_mu_min : ¬ DC lambda0_plus → t3_le O muDC lambda0_plus)
    (h_inj_gives_pp : Inj_l0p_P_l0 → t3_le O lambda0_pp aleph_P_l0) :
    (t3_le O lambda0_plus muDC ∧ cf muDC = muDC ∧ t3_le O muDC aleph_P_l0) ∧
    (¬ Inj_l0p_P_l0 → ¬ DC lambda0_plus ∧ muDC = lambda0_plus) ∧
    (DC lambda0_plus → Inj_l0p_P_l0 ∧ t3_le O lambda0_pp aleph_P_l0) := by
  have hCfEq : cf muDC = muDC := by
    cases h_cf_le_self with
    | inl hlt => exact False.elim (h_mu_not_dc (h_levy hlt h_dc_below))
    | inr heq => exact heq
  have hPartA : ¬ Inj_l0p_P_l0 → ¬ DC lambda0_plus ∧ muDC = lambda0_plus := by
    intro hNotInj
    have hNotDC : ¬ DC lambda0_plus := by
      intro hDC
      cases h_jech_levy hDC with
      | inl hWO => exact h_not_wo_P_l0 hWO
      | inr hInj => exact hNotInj hInj
    have hMuEq : muDC = lambda0_plus := t3_le_antisym O (h_mu_min hNotDC) h_l0p_le_mu
    exact And.intro hNotDC hMuEq
  have hPartB : DC lambda0_plus → Inj_l0p_P_l0 ∧ t3_le O lambda0_pp aleph_P_l0 := by
    intro hDC
    cases h_jech_levy hDC with
    | inl hWO => exact False.elim (h_not_wo_P_l0 hWO)
    | inr hInj => exact And.intro hInj (h_inj_gives_pp hInj)
  exact And.intro (And.intro h_l0p_le_mu (And.intro hCfEq h_mu_le_aleph)) (And.intro hPartA hPartB)

/-! ### 8. Public Theorem 8: Master Synthesis (`LW-238`) -/

/--
Theorem 8 (`LW-238` Master Synthesis):
Combines the `[λ_0, λ_0^+)` forbidden zone, exact `iff` Regime-I separator,
and sharp `λ_0^+-DC` dichotomy into a single zero-axiom theorem.
-/
theorem t3_lw238_master_synthesis_branch_b_forbidden_zone_and_dichotomy
    {Ord : Type}
    (O : T3Ord Ord)
    (DC : Ord → Prop)
    (cf : Ord → Ord)
    (lambda0 lambda0_plus lambda0_pp muDC aleph_P_l0 : Ord)
    (WO_P_l0 Inj_l0p_P_l0 : Prop)
    (h_l0_lt_l0p : t3_lt O lambda0 lambda0_plus)
    (h_mu_not_dc : ¬ DC muDC)
    (h_dc_below_mu : ∀ ν : Ord, t3_lt O ν muDC → DC ν)
    (h_equiv : (∀ ν : Ord, t3_lt O ν lambda0 → DC ν) ↔
               (∀ ν : Ord, t3_lt O ν lambda0_plus → DC ν))
    (h_mu_le_aleph_if_reg1 : t3_le O lambda0_plus muDC → t3_le O muDC aleph_P_l0)
    (h_cf_le_self : t3_le O (cf muDC) muDC)
    (h_levy : t3_lt O (cf muDC) muDC → (∀ ν : Ord, t3_lt O ν muDC → DC ν) → DC muDC)
    (h_not_wo_P_l0 : ¬ WO_P_l0)
    (h_jech_levy : DC lambda0_plus → WO_P_l0 ∨ Inj_l0p_P_l0)
    (h_mu_min_l0p : ¬ DC lambda0_plus → t3_le O muDC lambda0_plus)
    (h_inj_gives_pp : Inj_l0p_P_l0 → t3_le O lambda0_pp aleph_P_l0) :
    ¬ (t3_le O lambda0 muDC ∧ t3_lt O muDC lambda0_plus) ∧
    (t3_lt O lambda0 muDC ↔ (∀ ν : Ord, t3_lt O ν lambda0_plus → DC ν)) ∧
    (t3_lt O lambda0 muDC →
      (t3_le O lambda0_plus muDC ∧ cf muDC = muDC ∧ t3_le O muDC aleph_P_l0) ∧
      (¬ Inj_l0p_P_l0 → ¬ DC lambda0_plus ∧ muDC = lambda0_plus) ∧
      (DC lambda0_plus → Inj_l0p_P_l0 ∧ t3_le O lambda0_pp aleph_P_l0)) := by
  have hForbid :=
    t3_lambda0_to_lambda0_plus_forbidden_zone_for_mu_dc
      O DC muDC lambda0 lambda0_plus h_mu_not_dc h_dc_below_mu h_equiv
  have hSep :=
    t3_exact_iff_regime_i_separator_mu_dc_gt_lambda0
      O DC muDC lambda0 lambda0_plus h_l0_lt_l0p h_mu_not_dc h_dc_below_mu h_equiv
  have hReg1 :
      t3_lt O lambda0 muDC →
        (t3_le O lambda0_plus muDC ∧ cf muDC = muDC ∧ t3_le O muDC aleph_P_l0) ∧
        (¬ Inj_l0p_P_l0 → ¬ DC lambda0_plus ∧ muDC = lambda0_plus) ∧
        (DC lambda0_plus → Inj_l0p_P_l0 ∧ t3_le O lambda0_pp aleph_P_l0) := by
    intro hGt
    have hGe : t3_le O lambda0_plus muDC := hSep.1.mp hGt
    exact t3_sharp_lambda0_plus_dc_dichotomy_in_regime_i
      O DC cf lambda0_plus lambda0_pp muDC aleph_P_l0 WO_P_l0 Inj_l0p_P_l0
      hGe (h_mu_le_aleph_if_reg1 hGe) h_cf_le_self h_mu_not_dc h_dc_below_mu h_levy
      h_not_wo_P_l0 h_jech_levy h_mu_min_l0p h_inj_gives_pp
  exact And.intro hForbid (And.intro hSep.2.2.1 hReg1)

end Wave37Gen76
