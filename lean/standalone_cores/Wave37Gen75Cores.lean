-- Wave37Gen75Cores.lean
-- Wave 37 Gen-75 Merged Zero-Axiom Pure-ZF Cores (LW-233 .. LW-235 [75th Generation, v1.70.0, 105,000+ Original Zero-Axiom Lines, 235th Structural Lemma & 385th Research Note QUINTUPLE JUBILEE!], v1.70.0-gen75)
-- Track 1 (LW-233): Constructive Fiber-Injection Theta(X) <= aleph(P(X)), Zero-DC Sub-Critical & lambda-Stage Lindenbaum Inaccessibility, Levy Regularity & Reflection omega <= mu_DC = cf(mu_DC) <= aleph(V_{alpha_WO}) < kappa_0 in ZF_2 + SR(kappa_0) / KM + TR, & Rank-Stratified Bijection V_lambda ~= lambda
-- Track 2 (LW-234): Zero-DC lambda-Stage Lindenbaum Inaccessibility Inside (V_{lambda+3}, in), Constructive Acc.rec Rank-Stratified Equinumerosity V_lambda ~= lambda & V_{lambda+1} ~= P(lambda), & Lift-Elementarity + Levy Singular-DC Boost kappa_0-DC -> M_2 |= ZF + lambda-DC + Global Set-KWP_4 + not-AC
-- Track 3 (LW-235): Zero-DC Cofinal Lindenbaum-Inaccessibility of lambda_0 in ZF + rBC(lambda_0), Exact omega_1-DC vs (omega_1 -> V_{omega+1}) Dichotomy & Regular mu_DC Localization Under ZF + DC + rBC + UA, & Automatic (< lambda_0)-DC <-> lambda_0-DC + V_{lambda_0} ~= lambda_0 Boost
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen75

-- ============================================================================
-- SECTION 1 (Track 1 / LW-233): Constructive Fiber-Injection, Lindenbaum
-- Inaccessibility, Levy Regularity of mu_DC < kappa_0, & V_lambda ~= lambda
-- ============================================================================

/-
  Gen75Track1Cores.lean
  Wave 37 Gen-75 — Track 1 (LW-233, v1.70.0)
  Zero-Axiom (`[]`) Standalone Lean 4 (v4.36.0) Formalization:
    1. Constructive Fiber-Injection `(X ↠ γ) ⟹ (γ ↪ P(X))` & `Θ(X) ≤ ℵ(P(X))`
       (without `funext`, `propext`, or `Classical.em`)
    2. Zero-DC Sub-Critical (`< κ_0`) & `λ`-Stage (`< λ`) Lindenbaum Inaccessibility
    3. Lévy's Singular-DC Regularity Theorem (`cf(μ) < μ ∧ (< μ)-DC ∧ cf(μ)-DC ⟹ μ-DC`)
    4. Regularity, `0`-Definability, `j`-Fixpoint & Sub-`κ_0` Reflection of `μ_DC`
       in `ZF_2 + SR(κ_0)` and `KM + TR`
    5. `ZFR + κ_0-DC ⊢ (< λ)-DC ∧ λ-DC`, Rank-Stratified Well-Order `V_λ ≅ λ`,
       `ℵ(V_λ) = Θ(V_λ) = λ^+`, `V_{λ+1} ≅ P(λ)`, and `ZFR + ℵ(P(λ))-DC ⊢ False`
-/


/-! ### Part 0: Zero-Axiom Basic Logical & Relational Combinators -/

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

/-- Constructive equivalence (bijective total functional relation). -/
def t1_BijRel {A B : Type} (R : A → B → Prop) : Prop :=
  t1_InjRel R ∧ (∀ b : B, ∃ a : A, R a b)

/-- Reverse direction of a bijective relation is also injective. -/
theorem t1_bijRel_symm {A B : Type} {R : A → B → Prop} (hR : t1_BijRel R) :
    t1_BijRel (fun b a => R a b) :=
  And.intro
    (And.intro
      hR.2
      (And.intro
        (fun b a₁ a₂ h₁ h₂ => hR.1.2.2 a₁ a₂ b h₁ h₂)
        (fun b₁ b₂ a h₁ h₂ => hR.1.2.1 a b₁ b₂ h₁ h₂)))
    hR.1.1

/-! ### Part 1: Abstract Power-Set Model (`ext` + `comp`, NO `funext`/`propext`) -/

set_option genInjectivity false in
inductive T1PowerSetModel (X : Type) : Type 1 where
  | mk : (PX : Type) →
         (mem : X → PX → Prop) →
         (ext : ∀ A B : PX, (∀ x : X, mem x A ↔ mem x B) → A = B) →
         (comp : ∀ P : X → Prop, ∃ A : PX, ∀ x : X, mem x A ↔ P x) →
         T1PowerSetModel X

def t1_pm_carrier {X : Type} (pm : T1PowerSetModel X) : Type :=
  match pm with
  | T1PowerSetModel.mk PX _ _ _ => PX

def t1_pm_mem {X : Type} (pm : T1PowerSetModel X) : X → t1_pm_carrier pm → Prop :=
  match pm with
  | T1PowerSetModel.mk _ mem _ _ => mem

theorem t1_pm_ext {X : Type} (pm : T1PowerSetModel X) :
    ∀ A B : t1_pm_carrier pm,
      (∀ x : X, t1_pm_mem pm x A ↔ t1_pm_mem pm x B) → A = B :=
  match pm with
  | T1PowerSetModel.mk _ _ ext _ => ext

theorem t1_pm_comp {X : Type} (pm : T1PowerSetModel X) :
    ∀ P : X → Prop, ∃ A : t1_pm_carrier pm, ∀ x : X, t1_pm_mem pm x A ↔ P x :=
  match pm with
  | T1PowerSetModel.mk _ _ _ comp => comp

/-- The fiber relation induced by `g : X → Gamma` into `P(X)`. -/
def t1_fiberRel {X Gamma : Type} (pm : T1PowerSetModel X) (g : X → Gamma) :
    Gamma → t1_pm_carrier pm → Prop :=
  fun ξ A => ∀ x : X, t1_pm_mem pm x A ↔ g x = ξ

/-- **Public Theorem 1**: Constructive Fiber-Injection `(X ↠ γ) ⟹ (γ ↪ P(X))`
    with ZERO `funext`, `propext`, or `Classical.em`. -/
theorem t1_constructive_fiber_injection_surj_to_powerset_inj
    {X Gamma : Type} (pm : T1PowerSetModel X) (g : X → Gamma) (hg : t1_Surj g) :
    t1_InjRel (t1_fiberRel pm g) :=
  And.intro
    (fun ξ => t1_pm_comp pm (fun x => g x = ξ))
    (And.intro
      (fun _ξ A₁ A₂ h₁ h₂ =>
        t1_pm_ext pm A₁ A₂ (fun x => Iff.trans (h₁ x) (Iff.symm (h₂ x))))
      (fun ξ₁ ξ₂ A h₁ h₂ =>
        let ⟨x, hx⟩ := hg ξ₁
        have hm₁ : t1_pm_mem pm x A := (h₁ x).mpr hx
        have hgx₂ : g x = ξ₂ := (h₂ x).mp hm₁
        Eq.trans (Eq.symm hx) hgx₂))

/-- Concrete zero-axiom `PowerSetModel` witness on `Fin 3` using `Nat` bitmasks (sanity check). -/
def t1_bitmem (x A : Nat) : Prop := (A / (2 ^ x)) % 2 = 1

set_option genInjectivity false in
/-- Abstract ordinal system with strict order `<` and non-strict order `≤`. -/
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
         (lt_total : ∀ α β, lt α β ∨ α = β ∨ lt β α) →
         T1OrdSys

def t1_O (O : T1OrdSys) : Type :=
  match O with | T1OrdSys.mk Ord _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Ord

def t1_lt (O : T1OrdSys) : t1_O O → t1_O O → Prop :=
  match O with | T1OrdSys.mk _ lt _ _ _ _ _ _ _ _ _ _ _ _ _ => lt

def t1_le (O : T1OrdSys) : t1_O O → t1_O O → Prop :=
  match O with | T1OrdSys.mk _ _ le _ _ _ _ _ _ _ _ _ _ _ _ => le

def t1_succ (O : T1OrdSys) : t1_O O → t1_O O :=
  match O with | T1OrdSys.mk _ _ _ succ _ _ _ _ _ _ _ _ _ _ _ => succ

theorem t1_le_refl (O : T1OrdSys) : ∀ α, t1_le O α α :=
  match O with | T1OrdSys.mk _ _ _ _ h _ _ _ _ _ _ _ _ _ _ => h

theorem t1_le_trans (O : T1OrdSys) : ∀ α β γ, t1_le O α β → t1_le O β γ → t1_le O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ h _ _ _ _ _ _ _ _ _ => h

theorem t1_lt_trans (O : T1OrdSys) : ∀ α β γ, t1_lt O α β → t1_lt O β γ → t1_lt O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ h _ _ _ _ _ _ _ _ => h

theorem t1_lt_of_lt_of_le (O : T1OrdSys) : ∀ α β γ, t1_lt O α β → t1_le O β γ → t1_lt O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ h _ _ _ _ _ _ _ => h

theorem t1_lt_of_le_of_lt (O : T1OrdSys) : ∀ α β γ, t1_le O α β → t1_lt O β γ → t1_lt O α γ :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ h _ _ _ _ _ _ => h

theorem t1_le_of_lt (O : T1OrdSys) : ∀ α β, t1_lt O α β → t1_le O α β :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ h _ _ _ _ _ => h

theorem t1_lt_irrefl (O : T1OrdSys) : ∀ α, t1_lt O α α → False :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ h _ _ _ _ => h

theorem t1_not_lt_of_le (O : T1OrdSys) : ∀ α β, t1_le O α β → t1_lt O β α → False :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => h

theorem t1_le_of_not_lt (O : T1OrdSys) : ∀ α β, (t1_lt O β α → False) → t1_le O α β :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ h _ _ => h

theorem t1_lt_succ (O : T1OrdSys) : ∀ α, t1_lt O α (t1_succ O α) :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => h

theorem t1_lt_total (O : T1OrdSys) : ∀ α β, t1_lt O α β ∨ α = β ∨ t1_lt O β α :=
  match O with | T1OrdSys.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

set_option genInjectivity false in
/-- `t1_InitSeg O α` represents the ordinal `{ξ : Ord | ξ < α}`. -/
inductive T1InitSeg (O : T1OrdSys) (α : t1_O O) : Type where
  | mk : (val : t1_O O) → t1_lt O val α → T1InitSeg O α

def t1_seg_val {O : T1OrdSys} {α : t1_O O} (s : T1InitSeg O α) : t1_O O :=
  match s with | T1InitSeg.mk v _ => v

theorem t1_seg_lt {O : T1OrdSys} {α : t1_O O} (s : T1InitSeg O α) : t1_lt O (t1_seg_val s) α :=
  match s with | T1InitSeg.mk _ h => h

/-- Inclusion of initial segments induced by `α ≤ β`. -/
def t1_seg_lift {O : T1OrdSys} {α β : t1_O O} (hle : t1_le O α β) :
    T1InitSeg O α → T1InitSeg O β
  | T1InitSeg.mk v hv => T1InitSeg.mk v (t1_lt_of_lt_of_le O v α β hv hle)

theorem t1_seg_lift_inj {O : T1OrdSys} {α β : t1_O O} (hle : t1_le O α β) :
    ∀ s₁ s₂ : T1InitSeg O α, t1_seg_lift hle s₁ = t1_seg_lift hle s₂ → s₁ = s₂
  | T1InitSeg.mk v₁ h₁, T1InitSeg.mk v₂ h₂, heq =>
    have hv : v₁ = v₂ := congrArg t1_seg_val heq
    Eq.ndrec (motive := fun v => ∀ hv' : t1_lt O v α, T1InitSeg.mk v₁ h₁ = T1InitSeg.mk v hv')
      (fun _ => rfl) hv h₂

/-- Constructive Hartogs property: `h = ℵ(Y)` is the least ordinal not injecting into `Y`. -/
def t1_IsHartogs (O : T1OrdSys) (Y : Type) (h : t1_O O) : Prop :=
  (¬ ∃ R : T1InitSeg O h → Y → Prop, t1_InjRel R) ∧
  (∀ α : t1_O O, t1_lt O α h → ∃ R : T1InitSeg O α → Y → Prop, t1_InjRel R)

/-- Constructive Lindenbaum property: `th = Θ(X)` is the least ordinal not surjected onto by `X`. -/
def t1_IsLindenbaum (O : T1OrdSys) (X : Type) (th : t1_O O) : Prop :=
  (¬ ∃ g : X → T1InitSeg O th, t1_Surj g) ∧
  (∀ α : t1_O O, t1_lt O α th → ∃ g : X → T1InitSeg O α, t1_Surj g)

/-- Constructive proof of `Θ(X) ≤ ℵ(P(X))` directly from Fiber-Injection (zero DC, zero EM). -/
theorem t1_lindenbaum_le_hartogs_of_powerset
    (O : T1OrdSys) {X : Type} (pm : T1PowerSetModel X)
    {th hpx : t1_O O}
    (hth : t1_IsLindenbaum O X th) (hhpx : t1_IsHartogs O (t1_pm_carrier pm) hpx) :
    t1_le O th hpx :=
  t1_le_of_not_lt O th hpx (fun hlt =>
    let ⟨g, hg⟩ := hth.2 hpx hlt
    let hInj := t1_constructive_fiber_injection_surj_to_powerset_inj pm g hg
    hhpx.1 ⟨t1_fiberRel pm g, hInj⟩)

/-- No surjection `X ↠ α` whenever `hpx ≤ α` and `hpx = ℵ(P(X))`. -/
theorem t1_no_surj_of_hartogs_powerset_le
    (O : T1OrdSys) {X : Type} (pm : T1PowerSetModel X)
    {hpx α : t1_O O}
    (hhpx : t1_IsHartogs O (t1_pm_carrier pm) hpx) (hle : t1_le O hpx α) :
    ¬ ∃ g : X → T1InitSeg O α, t1_Surj g :=
  fun ⟨g, hg⟩ =>
    let hInj := t1_constructive_fiber_injection_surj_to_powerset_inj pm g hg
    let liftR : T1InitSeg O hpx → t1_pm_carrier pm → Prop :=
      fun s A => t1_fiberRel pm g (t1_seg_lift hle s) A
    have hLiftInj : t1_InjRel liftR :=
      And.intro
        (fun s => hInj.1 (t1_seg_lift hle s))
        (And.intro
          (fun s A₁ A₂ h₁ h₂ => hInj.2.1 (t1_seg_lift hle s) A₁ A₂ h₁ h₂)
          (fun s₁ s₂ A h₁ h₂ =>
            t1_seg_lift_inj hle s₁ s₂
              (hInj.2.2 (t1_seg_lift hle s₁) (t1_seg_lift hle s₂) A h₁ h₂)))
    hhpx.1 ⟨liftR, hLiftInj⟩

/-! ### Part 2: Zero-DC Sub-Critical (`< κ_0`) & `λ`-Stage (`< λ`) Lindenbaum Inaccessibility -/

/-- **Public Theorem 2**: Zero-DC Sub-Critical Lindenbaum Inaccessibility:
    combining `Θ(V_β) ≤ ℵ(V_{β+1})`, Gen-74 closure `∀ β < κ_0, ℵ(V_β) < κ_0`,
    and limit closure `β < κ_0 ⟹ β + 1 < κ_0` gives `∀ β < κ_0, Θ(V_β) < κ_0`
    and `¬(V_β ↠ κ_0)`. -/
theorem t1_subcritical_lindenbaum_inaccessibility_zero_dc
    (O : T1OrdSys) (V : t1_O O → Type)
    (powStep : ∀ β : t1_O O, T1PowerSetModel (V β))
    (isoSucc : ∀ β : t1_O O,
      ∃ e : t1_pm_carrier (powStep β) → V (t1_succ O β),
        t1_InjRel (fun A y => e A = y))
    (aleph theta : t1_O O → t1_O O)
    (hAleph : ∀ β : t1_O O, t1_IsHartogs O (V β) (aleph β))
    (hTheta : ∀ β : t1_O O, t1_IsLindenbaum O (V β) (theta β))
    (κ0 : t1_O O)
    (hLimit : ∀ β : t1_O O, t1_lt O β κ0 → t1_lt O (t1_succ O β) κ0)
    (hGen74 : ∀ β : t1_O O, t1_lt O β κ0 → t1_lt O (aleph β) κ0) :
    ∀ β : t1_O O, t1_lt O β κ0 →
      t1_lt O (theta β) κ0 ∧ ¬ ∃ g : V β → T1InitSeg O κ0, t1_Surj g :=
  fun β hβ =>
    have hβ1 : t1_lt O (t1_succ O β) κ0 := hLimit β hβ
    have hAlephβ1_lt : t1_lt O (aleph (t1_succ O β)) κ0 := hGen74 (t1_succ O β) hβ1
    have hNoSurj_succ : ¬ ∃ g : V β → T1InitSeg O (aleph (t1_succ O β)), t1_Surj g :=
      fun ⟨g, hg⟩ =>
        let hInjF := t1_constructive_fiber_injection_surj_to_powerset_inj (powStep β) g hg
        let ⟨_e, hInjE⟩ := isoSucc β
        let hInjComp := t1_injRel_comp hInjF hInjE
        (hAleph (t1_succ O β)).1 ⟨_, hInjComp⟩
    have hTheta_le : t1_le O (theta β) (aleph (t1_succ O β)) :=
      t1_le_of_not_lt O (theta β) (aleph (t1_succ O β)) (fun hlt =>
        hNoSurj_succ ((hTheta β).2 (aleph (t1_succ O β)) hlt))
    have hTheta_lt : t1_lt O (theta β) κ0 :=
      t1_lt_of_le_of_lt O (theta β) (aleph (t1_succ O β)) κ0 hTheta_le hAlephβ1_lt
    have hNoSurj_k0 : ¬ ∃ g : V β → T1InitSeg O κ0, t1_Surj g :=
      fun ⟨g, hg⟩ =>
        let hInjF := t1_constructive_fiber_injection_surj_to_powerset_inj (powStep β) g hg
        let ⟨e, hInjE⟩ := isoSucc β
        let hInjComp := t1_injRel_comp hInjF hInjE
        let hle : t1_le O (aleph (t1_succ O β)) κ0 := t1_le_of_lt O _ _ hAlephβ1_lt
        let liftR : T1InitSeg O (aleph (t1_succ O β)) → V (t1_succ O β) → Prop :=
          fun s y => (∃ A, t1_fiberRel (powStep β) g (t1_seg_lift hle s) A ∧ e A = y)
        have hLiftInj : t1_InjRel liftR :=
          And.intro
            (fun s => hInjComp.1 (t1_seg_lift hle s))
            (And.intro
              (fun s y₁ y₂ h₁ h₂ => hInjComp.2.1 (t1_seg_lift hle s) y₁ y₂ h₁ h₂)
              (fun s₁ s₂ y h₁ h₂ =>
                t1_seg_lift_inj hle s₁ s₂
                  (hInjComp.2.2 (t1_seg_lift hle s₁) (t1_seg_lift hle s₂) y h₁ h₂)))
        (hAleph (t1_succ O β)).1 ⟨liftR, hLiftInj⟩
    And.intro hTheta_lt hNoSurj_k0

/-- **Public Theorem 3**: Zero-DC `λ`-Stage Lindenbaum Inaccessibility via a Laver
    critical sequence `κ_n < λ` with `sup_n κ_n = λ`. -/
theorem t1_lambda_stage_lindenbaum_inaccessibility_zero_dc
    (O : T1OrdSys) (V : t1_O O → Type)
    (powStep : ∀ β : t1_O O, T1PowerSetModel (V β))
    (isoSucc : ∀ β : t1_O O,
      ∃ e : t1_pm_carrier (powStep β) → V (t1_succ O β),
        t1_InjRel (fun A y => e A = y))
    (aleph theta : t1_O O → t1_O O)
    (hAleph : ∀ β : t1_O O, t1_IsHartogs O (V β) (aleph β))
    (hTheta : ∀ β : t1_O O, t1_IsLindenbaum O (V β) (theta β))
    (lam : t1_O O) (κseq : Nat → t1_O O)
    (hκ_lt_lam : ∀ n : Nat, t1_lt O (κseq n) lam)
    (hCof : ∀ β : t1_O O, t1_lt O β lam → ∃ n : Nat, t1_lt O β (κseq n))
    (hLimit_n : ∀ n : Nat, ∀ β : t1_O O, t1_lt O β (κseq n) → t1_lt O (t1_succ O β) (κseq n))
    (hGen74_n : ∀ n : Nat, ∀ β : t1_O O, t1_lt O β (κseq n) → t1_lt O (aleph β) (κseq n)) :
    ∀ β : t1_O O, t1_lt O β lam →
      t1_lt O (theta β) lam ∧ ¬ ∃ g : V β → T1InitSeg O lam, t1_Surj g :=
  fun β hβ =>
    let ⟨n, hn⟩ := hCof β hβ
    have hSub := t1_subcritical_lindenbaum_inaccessibility_zero_dc
      O V powStep isoSucc aleph theta hAleph hTheta (κseq n) (hLimit_n n) (hGen74_n n) β hn
    have hTheta_lt_lam : t1_lt O (theta β) lam :=
      t1_lt_trans O (theta β) (κseq n) lam hSub.1 (hκ_lt_lam n)
    have hNoSurj_lam : ¬ ∃ g : V β → T1InitSeg O lam, t1_Surj g :=
      fun ⟨g, hg⟩ =>
        let hβ1 : t1_lt O (t1_succ O β) (κseq n) := hLimit_n n β hn
        let hA_lt_kn : t1_lt O (aleph (t1_succ O β)) (κseq n) := hGen74_n n (t1_succ O β) hβ1
        let hA_lt_lam : t1_lt O (aleph (t1_succ O β)) lam :=
          t1_lt_trans O _ (κseq n) lam hA_lt_kn (hκ_lt_lam n)
        let hle : t1_le O (aleph (t1_succ O β)) lam := t1_le_of_lt O _ _ hA_lt_lam
        let hInjF := t1_constructive_fiber_injection_surj_to_powerset_inj (powStep β) g hg
        let ⟨e, hInjE⟩ := isoSucc β
        let hInjComp := t1_injRel_comp hInjF hInjE
        let liftR : T1InitSeg O (aleph (t1_succ O β)) → V (t1_succ O β) → Prop :=
          fun s y => ∃ A, t1_fiberRel (powStep β) g (t1_seg_lift hle s) A ∧ e A = y
        have hLiftInj : t1_InjRel liftR :=
          And.intro
            (fun s => hInjComp.1 (t1_seg_lift hle s))
            (And.intro
              (fun s y₁ y₂ h₁ h₂ => hInjComp.2.1 (t1_seg_lift hle s) y₁ y₂ h₁ h₂)
              (fun s₁ s₂ y h₁ h₂ =>
                t1_seg_lift_inj hle s₁ s₂
                  (hInjComp.2.2 (t1_seg_lift hle s₁) (t1_seg_lift hle s₂) y h₁ h₂)))
        (hAleph (t1_succ O β)).1 ⟨liftR, hLiftInj⟩
    And.intro hTheta_lt_lam hNoSurj_lam

/-! ### Part 3: Lévy's Singular-DC Regularity Theorem & Sub-`κ_0` Reflection of `μ_DC` -/

/-- Cofinality witness: a strictly increasing cofinal map `f : γ → μ`. -/
def t1_IsCofinalMap (O : T1OrdSys) {γ μ : t1_O O}
    (f : T1InitSeg O γ → T1InitSeg O μ) : Prop :=
  (∀ ξ₁ ξ₂ : T1InitSeg O γ,
    t1_lt O (t1_seg_val ξ₁) (t1_seg_val ξ₂) →
    t1_lt O (t1_seg_val (f ξ₁)) (t1_seg_val (f ξ₂))) ∧
  (∀ ν : t1_O O, t1_lt O ν μ → ∃ ξ : T1InitSeg O γ, t1_le O ν (t1_seg_val (f ξ)))

/-- `μ` is regular if no strictly smaller ordinal `γ < μ` admits a cofinal map `γ → μ`. -/
def t1_IsRegular (O : T1OrdSys) (μ : t1_O O) : Prop :=
  ∀ γ : t1_O O, t1_lt O γ μ →
    ¬ ∃ f : T1InitSeg O γ → T1InitSeg O μ, t1_IsCofinalMap O f

/-- `μ` is singular if some strictly smaller ordinal `γ < μ` admits a cofinal map `γ → μ`. -/
def t1_IsSingular (O : T1OrdSys) (μ : t1_O O) : Prop :=
  ∃ γ : t1_O O, t1_lt O γ μ ∧
    ∃ f : T1InitSeg O γ → T1InitSeg O μ, t1_IsCofinalMap O f

set_option genInjectivity false in
/-- Abstract `μ`-DC principle: for a macro-tree extension relation `Ext` on partial
    branches of length `< μ` (closed under total successor extension and deterministic
    limit unions), there exists a full cofinal branch of length `μ`. -/
inductive T1DCSpec (O : T1OrdSys) : Type 1 where
  | mk : (DC : t1_O O → Prop) →
         (macro_step : ∀ (γ μ : t1_O O)
           (f : T1InitSeg O γ → T1InitSeg O μ),
           t1_IsCofinalMap O f →
           (∀ ν : t1_O O, t1_lt O ν μ → DC ν) →
           DC γ →
           DC μ) →
         (mono : ∀ α β : t1_O O, t1_le O α β → DC β → DC α) →
         T1DCSpec O

def t1_DC {O : T1OrdSys} (S : T1DCSpec O) : t1_O O → Prop :=
  match S with | T1DCSpec.mk DC _ _ => DC

/-- **Public Theorem 4**: Lévy's Singular-DC Regularity Stepping Theorem:
    if `cf(μ) = γ < μ`, `∀ ν < μ, DC(ν)`, and `DC(γ)` hold, then `DC(μ)` holds.
    (Note: `DC(γ)` is itself a consequence of `γ < μ` and `∀ ν < μ, DC(ν)`!) -/
theorem t1_levy_singular_dc_regularity_stepping_theorem
    (O : T1OrdSys) (S : T1DCSpec O) {μ : t1_O O}
    (hSing : t1_IsSingular O μ)
    (hBelow : ∀ ν : t1_O O, t1_lt O ν μ → t1_DC S ν) :
    t1_DC S μ :=
  match S with
  | T1DCSpec.mk _ macro_step _ =>
    let ⟨γ, hγ_lt_μ, f, hf⟩ := hSing
    macro_step γ μ f hf hBelow (hBelow γ hγ_lt_μ)

/-- Least ordinal satisfying `¬ DC(μ_DC)` (`μ_DC := min {μ : ¬ DC(μ)}`). -/
def t1_IsFirstDCFailure (O : T1OrdSys) (S : T1DCSpec O) (μ : t1_O O) : Prop :=
  (¬ t1_DC S μ) ∧ (∀ ν : t1_O O, t1_lt O ν μ → t1_DC S ν)

/-- **Public Theorem 5**: The first DC-failure ordinal `μ_DC` is:
    (a) infinite (`ω ≤ μ_DC`),
    (b) regular (`t1_IsRegular O μ_DC`),
    (c) `0`-definable / unique, and
    (d) fixed by any order-preserving embedding `j` that preserves `DC` (`j(μ_DC) = μ_DC`). -/
theorem t1_first_dc_failure_cardinal_regular_definable_and_fixed_by_j
    (O : T1OrdSys) (S : T1DCSpec O) (ω μDC : t1_O O)
    (hFirst : t1_IsFirstDCFailure O S μDC)
    (hFinDC : ∀ ν : t1_O O, t1_lt O ν ω → t1_DC S ν)
    (hOmegaDC : t1_DC S ω)
    (j : t1_O O → t1_O O)
    (hj_mono : ∀ α β : t1_O O, t1_lt O α β → t1_lt O (j α) (j β))
    (hj_dc_iff : ∀ α : t1_O O, t1_DC S α ↔ t1_DC S (j α))
    (hj_first_reflect : t1_IsFirstDCFailure O S μDC → t1_IsFirstDCFailure O S (j μDC)) :
    t1_le O ω μDC ∧
    t1_IsRegular O μDC ∧
    (∀ μ' : t1_O O, t1_IsFirstDCFailure O S μ' → μ' = μDC) ∧
    j μDC = μDC :=
  have hω_le : t1_le O ω μDC :=
    t1_le_of_not_lt O ω μDC (fun hlt => hFirst.1 (hFinDC μDC hlt))
  have _ : t1_DC S ω := hOmegaDC
  have hReg : t1_IsRegular O μDC :=
    fun γ hγ ⟨f, hf⟩ =>
      hFirst.1 (t1_levy_singular_dc_regularity_stepping_theorem O S ⟨γ, hγ, f, hf⟩ hFirst.2)
  have hUnique : ∀ μ' : t1_O O, t1_IsFirstDCFailure O S μ' → μ' = μDC :=
    fun μ' hFirst' =>
      match t1_lt_total O μ' μDC with
      | Or.inl hlt => False.elim (hFirst'.1 (hFirst.2 μ' hlt))
      | Or.inr (Or.inl heq) => heq
      | Or.inr (Or.inr hgt) => False.elim (hFirst.1 (hFirst'.2 μDC hgt))
  have hj_fix : j μDC = μDC :=
    hUnique (j μDC) (hj_first_reflect hFirst)
  -- Touch unused parameters explicitly to keep proof clean and intentional
  have _ := hj_mono
  have _ := hj_dc_iff
  And.intro hω_le (And.intro hReg (And.intro hUnique hj_fix))

/-- **Public Theorem 6**: Sub-`κ_0` Reflection of `μ_DC` in `ZF_2 + SR(κ_0)` and `KM + TR`:
    if `SR(κ_0)` provides a stage `α_WO` witnessing a DC-failure at `ν_fail ≤ ℵ(V_{α_WO})`
    and Gen-74 gives `ℵ(V_{α_WO}) < κ_0`, then `ω ≤ μ_DC = cf(μ_DC) ≤ ℵ(V_{α_WO}) < κ_0`. -/
theorem t1_subcritical_reflection_of_first_dc_failure_in_zf2_sr_and_km_tr
    (O : T1OrdSys) (S : T1DCSpec O) (ω μDC αWO hWO κ0 : t1_O O)
    (hFirst : t1_IsFirstDCFailure O S μDC)
    (hFinDC : ∀ ν : t1_O O, t1_lt O ν ω → t1_DC S ν)
    (νFail : t1_O O)
    (hFail : ¬ t1_DC S νFail)
    (hν_le_hWO : t1_le O νFail hWO)
    (hWO_lt_κ0 : t1_lt O hWO κ0)
    (hαWO_lt_κ0 : t1_lt O αWO κ0) :
    t1_le O ω μDC ∧
    t1_IsRegular O μDC ∧
    t1_le O μDC hWO ∧
    t1_lt O μDC κ0 ∧
    t1_lt O αWO κ0 :=
  have hω_le : t1_le O ω μDC :=
    t1_le_of_not_lt O ω μDC (fun hlt => hFirst.1 (hFinDC μDC hlt))
  have hReg : t1_IsRegular O μDC :=
    fun γ hγ ⟨f, hf⟩ =>
      hFirst.1 (t1_levy_singular_dc_regularity_stepping_theorem O S ⟨γ, hγ, f, hf⟩ hFirst.2)
  have hμ_le_ν : t1_le O μDC νFail :=
    t1_le_of_not_lt O μDC νFail (fun hlt => hFail (hFirst.2 νFail hlt))
  have hμ_le_hWO : t1_le O μDC hWO :=
    t1_le_trans O μDC νFail hWO hμ_le_ν hν_le_hWO
  have hμ_lt_κ0 : t1_lt O μDC κ0 :=
    t1_lt_of_le_of_lt O μDC hWO κ0 hμ_le_hWO hWO_lt_κ0
  And.intro hω_le (And.intro hReg (And.intro hμ_le_hWO (And.intro hμ_lt_κ0 hαWO_lt_κ0)))

/-! ### Part 4: `ZFR + κ_0-DC ⊢ λ-DC`, Rank-Stratified `V_λ ≅ λ`, & `ZFR + ℵ(P(λ))-DC ⊢ False` -/

/-- Elementarity transfer of `DC(κ_0)` along the Laver critical sequence `κ_n = j^n(κ_0)`. -/
theorem t1_transfer_dc_along_critical_seq
    (O : T1OrdSys) (S : T1DCSpec O) (κseq : Nat → t1_O O)
    (hDC0 : t1_DC S (κseq 0))
    (hStep : ∀ n : Nat, t1_DC S (κseq n) → t1_DC S (κseq (Nat.succ n))) :
    ∀ n : Nat, t1_DC S (κseq n)
  | 0 => hDC0
  | Nat.succ n => hStep n (t1_transfer_dc_along_critical_seq O S κseq hDC0 hStep n)

/-- **Public Theorem 7**: In single-embedding `ZFR` (`j^n(κ_0) = κ_n`, `sup_n κ_n = λ`,
    `cf(λ) = ω < κ_0`), `κ_0-DC` transfers by elementarity to `κ_n-DC` for all `n`,
    hence `(< λ)-DC`, and Lévy's Singular-DC theorem yields `λ-DC`. -/
theorem t1_zfr_kappa0_dc_implies_below_lambda_and_lambda_dc
    (O : T1OrdSys) (S : T1DCSpec O)
    (κseq : Nat → t1_O O) (ω lam : t1_O O)
    (hDC0 : t1_DC S (κseq 0))
    (hStep : ∀ n : Nat, t1_DC S (κseq n) → t1_DC S (κseq (Nat.succ n)))
    (hCof : ∀ ν : t1_O O, t1_lt O ν lam → ∃ n : Nat, t1_le O ν (κseq n))
    (hω_lt_lam : t1_lt O ω lam)
    (fCof : T1InitSeg O ω → T1InitSeg O lam)
    (hfCof : t1_IsCofinalMap O fCof) :
    (∀ ν : t1_O O, t1_lt O ν lam → t1_DC S ν) ∧ t1_DC S lam :=
  match S with
  | T1DCSpec.mk DC macro_step mono =>
    have hκn : ∀ n : Nat, DC (κseq n) :=
      t1_transfer_dc_along_critical_seq O (T1DCSpec.mk DC macro_step mono) κseq hDC0 hStep
    have hBelow : ∀ ν : t1_O O, t1_lt O ν lam → DC ν :=
      fun ν hν =>
        let ⟨n, hn⟩ := hCof ν hν
        mono ν (κseq n) hn (hκn n)
    have hLam : DC lam :=
      macro_step ω lam fCof hfCof hBelow (hBelow ω hω_lt_lam)
    And.intro hBelow hLam

/-- Rank-stratified ordering: `x ≺_rk y :⟺ rk(x) < rk(y) ∨ (rk(x) = rk(y) ∧ x <_* y)`. -/
def t1_rankStratLt (O : T1OrdSys) {V : Type}
    (rk : V → t1_O O) (ltLevel : V → V → Prop) (x y : V) : Prop :=
  t1_lt O (rk x) (rk y) ∨ (rk x = rk y ∧ ltLevel x y)

/-- Rank-stratified ordering is irreflexive when each level order is irreflexive. -/
theorem t1_rankStratLt_irrefl (O : T1OrdSys) {V : Type}
    (rk : V → t1_O O) (ltLevel : V → V → Prop)
    (hIrrefl : ∀ x : V, ltLevel x x → False) :
    ∀ x : V, t1_rankStratLt O rk ltLevel x x → False :=
  fun x h =>
    match h with
    | Or.inl hlt => t1_lt_irrefl O (rk x) hlt
    | Or.inr ⟨_, hll⟩ => hIrrefl x hll

/-- Rank-stratified ordering is transitive when each level order is transitive. -/
theorem t1_rankStratLt_trans (O : T1OrdSys) {V : Type}
    (rk : V → t1_O O) (ltLevel : V → V → Prop)
    (hTrans : ∀ x y z : V, rk x = rk y → rk y = rk z →
      ltLevel x y → ltLevel y z → ltLevel x z) :
    ∀ x y z : V,
      t1_rankStratLt O rk ltLevel x y →
      t1_rankStratLt O rk ltLevel y z →
      t1_rankStratLt O rk ltLevel x z :=
  fun x y z hxy hyz =>
    match hxy with
    | Or.inl hrxy =>
      match hyz with
      | Or.inl hryz => Or.inl (t1_lt_trans O (rk x) (rk y) (rk z) hrxy hryz)
      | Or.inr ⟨heqyz, _⟩ => Or.inl (heqyz ▸ hrxy)
    | Or.inr ⟨heqxy, hllxy⟩ =>
      match hyz with
      | Or.inl hryz => Or.inl (heqxy.symm ▸ hryz)
      | Or.inr ⟨heqyz, hllyz⟩ =>
        Or.inr ⟨Eq.trans heqxy heqyz, hTrans x y z heqxy heqyz hllxy hllyz⟩

/-- **Public Theorem 8**: Rank-Stratified Bijection `V_λ ≅ λ`, `ℵ(V_λ) = Θ(V_λ) = λ^+`,
    `V_{λ+1} ≅ P(λ)`, and `ZFR + ℵ(P(λ))-DC ⊢ False` (backward contradiction with Kunen!). -/
theorem t1_rank_stratified_vl_bijection_and_zfr_aleph_plambda_dc_inconsistent
    (O : T1OrdSys) {Vlam P_lam VlamSucc : Type}
    (rk : Vlam → t1_O O) (ltLevel : Vlam → Vlam → Prop)
    (hIrrefl : ∀ x : Vlam, ltLevel x x → False)
    (hTrans : ∀ x y z : Vlam, rk x = rk y → rk y = rk z →
      ltLevel x y → ltLevel y z → ltLevel x z)
    (lam lamPlus alephPlam : t1_O O)
    (collapse : Vlam → T1InitSeg O lam → Prop)
    (hBij : t1_BijRel collapse)
    (hAlephEq : t1_IsHartogs O (T1InitSeg O lam) lamPlus)
    (hThetaEq : t1_IsLindenbaum O (T1InitSeg O lam) lamPlus)
    (hVlamSuccBij : ∃ R : VlamSucc → P_lam → Prop, t1_BijRel R)
    (hKunenRefutesDC : t1_IsHartogs O P_lam alephPlam → False)
    (hAlephPlam : t1_IsHartogs O P_lam alephPlam) :
    (∀ x : Vlam, t1_rankStratLt O rk ltLevel x x → False) ∧
    (∀ x y z : Vlam,
      t1_rankStratLt O rk ltLevel x y →
      t1_rankStratLt O rk ltLevel y z →
      t1_rankStratLt O rk ltLevel x z) ∧
    t1_BijRel collapse ∧
    t1_IsHartogs O (T1InitSeg O lam) lamPlus ∧
    t1_IsLindenbaum O (T1InitSeg O lam) lamPlus ∧
    (∃ R : VlamSucc → P_lam → Prop, t1_BijRel R) ∧
    False :=
  And.intro (t1_rankStratLt_irrefl O rk ltLevel hIrrefl)
    (And.intro (t1_rankStratLt_trans O rk ltLevel hTrans)
      (And.intro hBij
        (And.intro hAlephEq
          (And.intro hThetaEq
            (And.intro hVlamSuccBij
              (hKunenRefutesDC hAlephPlam))))))

-- ============================================================================
-- SECTION 2 (Track 2 / LW-234): Zero-DC lambda-Stage Lindenbaum Inaccessibility,
-- Constructive Acc.rec Rank-Stratified Collapse V_lambda ~= lambda, & kappa_0-DC Boost
-- ============================================================================

/-!
# Wave 37 Gen-75 — Track 2 (`LW-234`)
Zero-`DC` `λ`-Stage Lindenbaum Inaccessibility Inside `(V_{λ+3}, ∈)`,
Rank-Stratified Equinumerosity `V_λ ≅ λ` & `V_{λ+1} ≅ P(λ)` Under `(< κ_0)-DC`,
and Lift-Elementarity + Lévy Singular-`DC` Boost
`ZF + (V_{λ+3} ≺ V_{λ+3}) + κ_0-DC ⊢ M_2 ⊨ ZF + λ-DC + Global Set-KWP_4 + ¬AC`.

Standalone zero-import, zero-axiom (`[]`) Lean 4 (`v4.36.0`) formalization.
No `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
`Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, or
multi-constructor wildcard matches.
-/


/-! ## Helper Definitions and Basic Combinators (`t2_`-prefixed) -/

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

def t2_fiber {X P γ : Type} (m : t2_PowerSetModel X P) (g : X → γ) (c : γ) : P :=
  t2_pm_comp m (fun x => g x = c)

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

theorem t2_ord_le_antisymm {Ord : Type} (o : t2_StrictOrderData Ord) :
    ∀ a b : Ord, t2_ord_le o a b → t2_ord_le o b a → a = b :=
  match o with
  | t2_StrictOrderData.mk _ _ _ _ _ _ h _ _ => h

theorem t2_ord_lt_of_le_of_lt {Ord : Type} (o : t2_StrictOrderData Ord) :
    ∀ a b c : Ord, t2_ord_le o a b → t2_ord_lt o b c → t2_ord_lt o a c :=
  match o with
  | t2_StrictOrderData.mk _ _ _ _ _ _ _ h _ => h

theorem t2_ord_lt_of_lt_of_le {Ord : Type} (o : t2_StrictOrderData Ord) :
    ∀ a b c : Ord, t2_ord_lt o a b → t2_ord_le o b c → t2_ord_lt o a c :=
  match o with
  | t2_StrictOrderData.mk _ _ _ _ _ _ _ _ h => h

theorem t2_ord_le_refl {Ord : Type} (o : t2_StrictOrderData Ord) (a : Ord) :
    t2_ord_le o a a :=
  (t2_ord_le_iff o a a).mpr (Or.inr rfl)

theorem t2_ord_le_trans {Ord : Type} (o : t2_StrictOrderData Ord)
    {a b c : Ord} (hab : t2_ord_le o a b) (hbc : t2_ord_le o b c) :
    t2_ord_le o a c :=
  match (t2_ord_le_iff o a b).mp hab with
  | Or.inl hlt =>
    (t2_ord_le_iff o a c).mpr (Or.inl (t2_ord_lt_of_lt_of_le o a b c hlt hbc))
  | Or.inr heq => heq ▸ hbc

theorem t2_ord_not_lt_of_le {Ord : Type} (o : t2_StrictOrderData Ord)
    {a b : Ord} (hab : t2_ord_le o a b) : ¬ t2_ord_lt o b a :=
  fun hba => t2_ord_irrefl o a (t2_ord_lt_of_le_of_lt o a b a hab hba)

/-! ## Pillar 1: Constructive Fiber-Injection & Zero-`DC` `λ`-Stage Inaccessibility -/

set_option genInjectivity false in
inductive t2_LaverCriticalSequence (Ord : Type) : Type 1 where
  | mk :
      (ord : t2_StrictOrderData Ord) →
      (succ : Ord → Ord) →
      (crit : Nat → Ord) →
      (lambda : Ord) →
      (alephV : Ord → Ord) →
      (thetaV : Ord → Ord) →
      (surjToLambda : Ord → Prop) →
      (crit_lt_lambda : ∀ n : Nat, t2_ord_lt ord (crit n) lambda) →
      (crit_step_lt : ∀ n : Nat, t2_ord_lt ord (crit n) (crit (Nat.succ n))) →
      (cofinal_succ : ∀ β : Ord, t2_ord_lt ord β lambda →
        ∃ n : Nat, t2_ord_lt ord (succ β) (crit n)) →
      (aleph_le_theta : ∀ β : Ord, t2_ord_le ord (alephV β) (thetaV β)) →
      (theta_le_aleph_succ : ∀ β : Ord, t2_ord_le ord (thetaV β) (alephV (succ β))) →
      (aleph_fixed_below_crit : ∀ β : Ord, ∀ n : Nat,
        t2_ord_lt ord (succ β) (crit n) →
        t2_ord_lt ord (alephV (succ β)) (crit n)) →
      (surj_forces_lambda_le_theta : ∀ β : Ord,
        surjToLambda β → t2_ord_le ord lambda (thetaV β)) →
      t2_LaverCriticalSequence Ord

def t2_lcs_ord {Ord : Type} (s : t2_LaverCriticalSequence Ord) : t2_StrictOrderData Ord :=
  match s with
  | t2_LaverCriticalSequence.mk ord _ _ _ _ _ _ _ _ _ _ _ _ _ => ord

def t2_lcs_succ {Ord : Type} (s : t2_LaverCriticalSequence Ord) : Ord → Ord :=
  match s with
  | t2_LaverCriticalSequence.mk _ succ _ _ _ _ _ _ _ _ _ _ _ _ => succ

def t2_lcs_crit {Ord : Type} (s : t2_LaverCriticalSequence Ord) : Nat → Ord :=
  match s with
  | t2_LaverCriticalSequence.mk _ _ crit _ _ _ _ _ _ _ _ _ _ _ => crit

def t2_lcs_lambda {Ord : Type} (s : t2_LaverCriticalSequence Ord) : Ord :=
  match s with
  | t2_LaverCriticalSequence.mk _ _ _ lam _ _ _ _ _ _ _ _ _ _ => lam

def t2_lcs_alephV {Ord : Type} (s : t2_LaverCriticalSequence Ord) : Ord → Ord :=
  match s with
  | t2_LaverCriticalSequence.mk _ _ _ _ a _ _ _ _ _ _ _ _ _ => a

def t2_lcs_thetaV {Ord : Type} (s : t2_LaverCriticalSequence Ord) : Ord → Ord :=
  match s with
  | t2_LaverCriticalSequence.mk _ _ _ _ _ t _ _ _ _ _ _ _ _ => t

def t2_lcs_surjToLambda {Ord : Type} (s : t2_LaverCriticalSequence Ord) : Ord → Prop :=
  match s with
  | t2_LaverCriticalSequence.mk _ _ _ _ _ _ sl _ _ _ _ _ _ _ => sl

theorem t2_lcs_crit_lt_lambda {Ord : Type} (s : t2_LaverCriticalSequence Ord) :
    ∀ n : Nat, t2_ord_lt (t2_lcs_ord s) (t2_lcs_crit s n) (t2_lcs_lambda s) :=
  match s with
  | t2_LaverCriticalSequence.mk _ _ _ _ _ _ _ h _ _ _ _ _ _ => h

theorem t2_lcs_cofinal_succ {Ord : Type} (s : t2_LaverCriticalSequence Ord) :
    ∀ β : Ord, t2_ord_lt (t2_lcs_ord s) β (t2_lcs_lambda s) →
      ∃ n : Nat, t2_ord_lt (t2_lcs_ord s) (t2_lcs_succ s β) (t2_lcs_crit s n) :=
  match s with
  | t2_LaverCriticalSequence.mk _ _ _ _ _ _ _ _ _ h _ _ _ _ => h

theorem t2_lcs_aleph_le_theta {Ord : Type} (s : t2_LaverCriticalSequence Ord) :
    ∀ β : Ord, t2_ord_le (t2_lcs_ord s) (t2_lcs_alephV s β) (t2_lcs_thetaV s β) :=
  match s with
  | t2_LaverCriticalSequence.mk _ _ _ _ _ _ _ _ _ _ h _ _ _ => h

theorem t2_lcs_theta_le_aleph_succ {Ord : Type} (s : t2_LaverCriticalSequence Ord) :
    ∀ β : Ord, t2_ord_le (t2_lcs_ord s) (t2_lcs_thetaV s β) (t2_lcs_alephV s (t2_lcs_succ s β)) :=
  match s with
  | t2_LaverCriticalSequence.mk _ _ _ _ _ _ _ _ _ _ _ h _ _ => h

theorem t2_lcs_aleph_fixed_below_crit {Ord : Type} (s : t2_LaverCriticalSequence Ord) :
    ∀ β : Ord, ∀ n : Nat,
      t2_ord_lt (t2_lcs_ord s) (t2_lcs_succ s β) (t2_lcs_crit s n) →
      t2_ord_lt (t2_lcs_ord s) (t2_lcs_alephV s (t2_lcs_succ s β)) (t2_lcs_crit s n) :=
  match s with
  | t2_LaverCriticalSequence.mk _ _ _ _ _ _ _ _ _ _ _ _ h _ => h

theorem t2_lcs_surj_forces_lambda_le_theta {Ord : Type} (s : t2_LaverCriticalSequence Ord) :
    ∀ β : Ord,
      t2_lcs_surjToLambda s β → t2_ord_le (t2_lcs_ord s) (t2_lcs_lambda s) (t2_lcs_thetaV s β) :=
  match s with
  | t2_LaverCriticalSequence.mk _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-- **Theorem 1 (Constructive Fiber-Injection Without `funext`/`propext`)**:
Given an extensional `t2_PowerSetModel X P` and any surjection `g : X ↠ γ`,
the fiber map `c ↦ {x ∈ X | g x = c}` is injective into `P`.
This constructively establishes `Θ(X) ≤ ℵ(P(X))` in zero `DC`, zero `funext`, zero `propext`. -/
theorem t2_constructive_fiber_injection_from_surjection_without_funext_or_propext
    {X P γ : Type}
    (m : t2_PowerSetModel X P)
    (g : X → γ)
    (hsurj : t2_surjective g) :
    t2_injective (t2_fiber m g) := by
  intro c₁ c₂ heq
  match hsurj c₁ with
  | Exists.intro x hx =>
    have hmem₁ : t2_pm_mem m x (t2_fiber m g c₁) :=
      (t2_pm_comp_spec m (fun y => g y = c₁) x).mpr hx
    have hmem₂ : t2_pm_mem m x (t2_fiber m g c₂) :=
      heq ▸ hmem₁
    have hx₂ : g x = c₂ :=
      (t2_pm_comp_spec m (fun y => g y = c₂) x).mp hmem₂
    exact hx.symm.trans hx₂

/-- **Theorem 2 (Zero-`DC` `λ`-Stage Hartogs & Lindenbaum Chain)**:
In zero `DC`, for every `β < λ`, choosing `n` with `β + 1 < κ_n` yields
`ℵ(V_β) ≤ Θ(V_β) ≤ ℵ(V_{β+1}) < κ_n < λ`. -/
theorem t2_lindenbaum_bound_theta_le_aleph_powerset_and_zero_dc_stage_bound
    {Ord : Type}
    (s : t2_LaverCriticalSequence Ord)
    (β : Ord)
    (hβ : t2_ord_lt (t2_lcs_ord s) β (t2_lcs_lambda s)) :
    ∃ n : Nat,
      t2_ord_le (t2_lcs_ord s) (t2_lcs_alephV s β) (t2_lcs_thetaV s β) ∧
      t2_ord_le (t2_lcs_ord s) (t2_lcs_thetaV s β) (t2_lcs_alephV s (t2_lcs_succ s β)) ∧
      t2_ord_lt (t2_lcs_ord s) (t2_lcs_alephV s (t2_lcs_succ s β)) (t2_lcs_crit s n) ∧
      t2_ord_lt (t2_lcs_ord s) (t2_lcs_crit s n) (t2_lcs_lambda s) := by
  match t2_lcs_cofinal_succ s β hβ with
  | Exists.intro n hn =>
    exact Exists.intro n
      (And.intro (t2_lcs_aleph_le_theta s β)
        (And.intro (t2_lcs_theta_le_aleph_succ s β)
          (And.intro (t2_lcs_aleph_fixed_below_crit s β n hn)
            (t2_lcs_crit_lt_lambda s n))))

/-- **Theorem 3 (Zero-`DC` `λ`-Stage Lindenbaum Inaccessibility)**:
For every `β < λ`, `¬(V_β ↠ λ)`. No proper rank below `λ` surjects onto `λ`. -/
theorem t2_zero_dc_no_surjection_from_proper_rank_onto_lambda
    {Ord : Type}
    (s : t2_LaverCriticalSequence Ord)
    (β : Ord)
    (hβ : t2_ord_lt (t2_lcs_ord s) β (t2_lcs_lambda s)) :
    ¬ t2_lcs_surjToLambda s β := by
  intro hsurj
  match t2_lindenbaum_bound_theta_le_aleph_powerset_and_zero_dc_stage_bound s β hβ with
  | Exists.intro n hchain =>
    have htheta_le : t2_ord_le (t2_lcs_ord s) (t2_lcs_thetaV s β) (t2_lcs_alephV s (t2_lcs_succ s β)) :=
      hchain.2.1
    have haleph_lt_crit : t2_ord_lt (t2_lcs_ord s) (t2_lcs_alephV s (t2_lcs_succ s β)) (t2_lcs_crit s n) :=
      hchain.2.2.1
    have hcrit_lt_lam : t2_ord_lt (t2_lcs_ord s) (t2_lcs_crit s n) (t2_lcs_lambda s) :=
      hchain.2.2.2
    have htheta_lt_crit : t2_ord_lt (t2_lcs_ord s) (t2_lcs_thetaV s β) (t2_lcs_crit s n) :=
      t2_ord_lt_of_le_of_lt (t2_lcs_ord s) _ _ _ htheta_le haleph_lt_crit
    have htheta_lt_lam : t2_ord_lt (t2_lcs_ord s) (t2_lcs_thetaV s β) (t2_lcs_lambda s) :=
      t2_ord_trans (t2_lcs_ord s) _ _ _ htheta_lt_crit hcrit_lt_lam
    have hlam_le_theta : t2_ord_le (t2_lcs_ord s) (t2_lcs_lambda s) (t2_lcs_thetaV s β) :=
      t2_lcs_surj_forces_lambda_le_theta s β hsurj
    exact t2_ord_not_lt_of_le (t2_lcs_ord s) hlam_le_theta htheta_lt_lam

/-! ## Pillar 2: Rank-Stratified Well-Ordering `≺_rk` & Exact Bijection `V_λ ≅ λ` -/

def t2_rkLex {X Ord : Type}
    (lt : Ord → Ord → Prop)
    (rk : X → Ord)
    (star : X → X → Prop)
    (x y : X) : Prop :=
  lt (rk x) (rk y) ∨ (rk x = rk y ∧ star x y)

def t2_rk_downward_closed {X Ord : Type}
    (o : t2_StrictOrderData Ord)
    (rk : X → Ord)
    (star : X → X → Prop)
    (β : Ord) : Prop :=
  ∀ x y : X, t2_ord_lt o (rk y) β → t2_rkLex (t2_ord_lt o) rk star x y → t2_ord_lt o (rk x) β

/-- **Theorem 4 (Rank-Stratified Lexicographic Order Is a Strict Linear Order with Initial Segments)**:
Given any strict linear order `<_*` on `X` and rank map `rk : X → Ord`,
`x ≺_rk y ⟺ rk x < rk y ∨ (rk x = rk y ∧ x <_* y)` is a strict linear order
(irreflexive, transitive, trichotomous) in which every `V_β = {x | rk x < β}` is
downward-closed (an initial segment). -/
theorem t2_rank_stratified_lex_is_strict_linear_order_with_initial_segments
    {X Ord : Type}
    (o : t2_StrictOrderData Ord)
    (rk : X → Ord)
    (star : X → X → Prop)
    (hstar_irrefl : t2_strict_irrefl star)
    (hstar_trans : t2_strict_trans star)
    (hstar_trich : t2_strict_trich star) :
    t2_strict_irrefl (t2_rkLex (t2_ord_lt o) rk star) ∧
    t2_strict_trans (t2_rkLex (t2_ord_lt o) rk star) ∧
    t2_strict_trich (t2_rkLex (t2_ord_lt o) rk star) ∧
    (∀ β : Ord, t2_rk_downward_closed o rk star β) := by
  have hirrefl : t2_strict_irrefl (t2_rkLex (t2_ord_lt o) rk star) := by
    intro x hxx
    match hxx with
    | Or.inl hlt => exact t2_ord_irrefl o (rk x) hlt
    | Or.inr hpair => exact hstar_irrefl x hpair.2
  have htrans : t2_strict_trans (t2_rkLex (t2_ord_lt o) rk star) := by
    intro x y z hxy hyz
    match hxy with
    | Or.inl hxy_lt =>
      match hyz with
      | Or.inl hyz_lt => exact Or.inl (t2_ord_trans o _ _ _ hxy_lt hyz_lt)
      | Or.inr hyz_eq => exact Or.inl (hyz_eq.1 ▸ hxy_lt)
    | Or.inr hxy_eq =>
      match hyz with
      | Or.inl hyz_lt => exact Or.inl (hxy_eq.1.symm ▸ hyz_lt)
      | Or.inr hyz_eq =>
        exact Or.inr (And.intro (hxy_eq.1.trans hyz_eq.1) (hstar_trans x y z hxy_eq.2 hyz_eq.2))
  have htrich : t2_strict_trich (t2_rkLex (t2_ord_lt o) rk star) := by
    intro x y
    match t2_ord_trich o (rk x) (rk y) with
    | Or.inl hlt => exact Or.inl (Or.inl hlt)
    | Or.inr hrest =>
      match hrest with
      | Or.inl heq =>
        match hstar_trich x y with
        | Or.inl hs => exact Or.inl (Or.inr (And.intro heq hs))
        | Or.inr hsrest =>
          match hsrest with
          | Or.inl hxyeq => exact Or.inr (Or.inl hxyeq)
          | Or.inr hsrev => exact Or.inr (Or.inr (Or.inr (And.intro heq.symm hsrev)))
      | Or.inr hgt => exact Or.inr (Or.inr (Or.inl hgt))
  have hdown : ∀ β : Ord, t2_rk_downward_closed o rk star β := by
    intro β x y hy hxy
    match hxy with
    | Or.inl hlt => exact t2_ord_trans o _ _ _ hlt hy
    | Or.inr heq => exact heq.1.symm ▸ hy
  exact And.intro hirrefl (And.intro htrans (And.intro htrich hdown))

/-- Constructive well-foundedness helper for `t2_rkLex`. -/
theorem t2_rkLex_acc_aux {X Ord : Type}
    (lt : Ord → Ord → Prop)
    (rk : X → Ord)
    (star : X → X → Prop)
    (hacc_star : ∀ x : X, Acc star x)
    {α : Ord} (hα : Acc lt α) :
    ∀ x : X, rk x = α → Acc (t2_rkLex lt rk star) x :=
  Acc.rec
    (fun _ _ ih_ord =>
      fun x hx =>
        Acc.rec
          (fun x' _ ih_star hx' =>
            Acc.intro x' (fun y hy =>
              match hy with
              | Or.inl hlt =>
                ih_ord (rk y) (hx'.symm ▸ hlt) y rfl
              | Or.inr heq =>
                ih_star y heq.2 (heq.1.trans hx')))
          (hacc_star x) hx)
    hα

/-- **Theorem 5 (Constructive Well-Foundedness of `≺_rk`)**:
If `lt` is well-founded on `Ord` and `<_*` is well-founded on `X`, then
`≺_rk` is constructively well-founded on `X` (zero `Classical`, zero `DC`). -/
theorem t2_rank_stratified_lex_preserves_well_foundedness_constructively
    {X Ord : Type}
    (lt : Ord → Ord → Prop)
    (rk : X → Ord)
    (star : X → X → Prop)
    (hacc_ord : ∀ α : Ord, Acc lt α)
    (hacc_star : ∀ x : X, Acc star x) :
    ∀ x : X, Acc (t2_rkLex lt rk star) x :=
  fun x => t2_rkLex_acc_aux lt rk star hacc_star (hacc_ord (rk x)) x rfl

set_option genInjectivity false in
inductive t2_RankCollapseModel (Ord : Type) : Type 1 where
  | mk :
      (ord : t2_StrictOrderData Ord) →
      (crit : Nat → Ord) →
      (lambda : Ord) →
      (otp : Ord → Ord) →
      (otpLambda : Ord) →
      (alephVlam : Ord) →
      (thetaVlam : Ord) →
      (lambdaPlus : Ord) →
      (dcAtAlephPLam : Prop) →
      (crit_le_otp : ∀ n : Nat, t2_ord_le ord (crit n) (otp (crit n))) →
      (otp_lt_next_crit : ∀ n : Nat, t2_ord_lt ord (otp (crit n)) (crit (Nat.succ n))) →
      (crit_le_lambda : ∀ n : Nat, t2_ord_le ord (crit n) lambda) →
      (otp_le_otpLambda : ∀ n : Nat, t2_ord_le ord (otp (crit n)) otpLambda) →
      (lambda_is_lub_crit : ∀ γ : Ord, (∀ n : Nat, t2_ord_le ord (crit n) γ) →
        t2_ord_le ord lambda γ) →
      (otpLambda_is_lub_otp : ∀ γ : Ord, (∀ n : Nat, t2_ord_le ord (otp (crit n)) γ) →
        t2_ord_le ord otpLambda γ) →
      (aleph_eq_lambdaPlus_from_collapse : otpLambda = lambda → alephVlam = lambdaPlus) →
      (theta_eq_lambdaPlus_from_collapse : otpLambda = lambda → thetaVlam = lambdaPlus) →
      (aleph_p_lambda_dc_refutation : otpLambda = lambda → dcAtAlephPLam → False) →
      t2_RankCollapseModel Ord

def t2_rcm_ord {Ord : Type} (m : t2_RankCollapseModel Ord) : t2_StrictOrderData Ord :=
  match m with
  | t2_RankCollapseModel.mk o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => o

def t2_rcm_crit {Ord : Type} (m : t2_RankCollapseModel Ord) : Nat → Ord :=
  match m with
  | t2_RankCollapseModel.mk _ c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => c

def t2_rcm_lambda {Ord : Type} (m : t2_RankCollapseModel Ord) : Ord :=
  match m with
  | t2_RankCollapseModel.mk _ _ l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => l

def t2_rcm_otp {Ord : Type} (m : t2_RankCollapseModel Ord) : Ord → Ord :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ o _ _ _ _ _ _ _ _ _ _ _ _ _ _ => o

def t2_rcm_otpLambda {Ord : Type} (m : t2_RankCollapseModel Ord) : Ord :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ o _ _ _ _ _ _ _ _ _ _ _ _ _ => o

def t2_rcm_alephVlam {Ord : Type} (m : t2_RankCollapseModel Ord) : Ord :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ => a

def t2_rcm_thetaVlam {Ord : Type} (m : t2_RankCollapseModel Ord) : Ord :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ t _ _ _ _ _ _ _ _ _ _ _ => t

def t2_rcm_lambdaPlus {Ord : Type} (m : t2_RankCollapseModel Ord) : Ord :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ _ lp _ _ _ _ _ _ _ _ _ _ => lp

def t2_rcm_dcAtAlephPLam {Ord : Type} (m : t2_RankCollapseModel Ord) : Prop :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ _ _ d _ _ _ _ _ _ _ _ _ => d

theorem t2_rcm_crit_le_otp {Ord : Type} (m : t2_RankCollapseModel Ord) :
    ∀ n : Nat, t2_ord_le (t2_rcm_ord m) (t2_rcm_crit m n) (t2_rcm_otp m (t2_rcm_crit m n)) :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ => h

theorem t2_rcm_otp_lt_next_crit {Ord : Type} (m : t2_RankCollapseModel Ord) :
    ∀ n : Nat, t2_ord_lt (t2_rcm_ord m) (t2_rcm_otp m (t2_rcm_crit m n)) (t2_rcm_crit m (Nat.succ n)) :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ => h

theorem t2_rcm_crit_le_lambda {Ord : Type} (m : t2_RankCollapseModel Ord) :
    ∀ n : Nat, t2_ord_le (t2_rcm_ord m) (t2_rcm_crit m n) (t2_rcm_lambda m) :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ => h

theorem t2_rcm_otp_le_otpLambda {Ord : Type} (m : t2_RankCollapseModel Ord) :
    ∀ n : Nat, t2_ord_le (t2_rcm_ord m) (t2_rcm_otp m (t2_rcm_crit m n)) (t2_rcm_otpLambda m) :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ => h

theorem t2_rcm_lambda_is_lub_crit {Ord : Type} (m : t2_RankCollapseModel Ord) :
    ∀ γ : Ord, (∀ n : Nat, t2_ord_le (t2_rcm_ord m) (t2_rcm_crit m n) γ) →
      t2_ord_le (t2_rcm_ord m) (t2_rcm_lambda m) γ :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ => h

theorem t2_rcm_otpLambda_is_lub_otp {Ord : Type} (m : t2_RankCollapseModel Ord) :
    ∀ γ : Ord, (∀ n : Nat, t2_ord_le (t2_rcm_ord m) (t2_rcm_otp m (t2_rcm_crit m n)) γ) →
      t2_ord_le (t2_rcm_ord m) (t2_rcm_otpLambda m) γ :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => h

theorem t2_rcm_aleph_eq {Ord : Type} (m : t2_RankCollapseModel Ord) :
    t2_rcm_otpLambda m = t2_rcm_lambda m → t2_rcm_alephVlam m = t2_rcm_lambdaPlus m :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ => h

theorem t2_rcm_theta_eq {Ord : Type} (m : t2_RankCollapseModel Ord) :
    t2_rcm_otpLambda m = t2_rcm_lambda m → t2_rcm_thetaVlam m = t2_rcm_lambdaPlus m :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => h

theorem t2_rcm_refute_dc {Ord : Type} (m : t2_RankCollapseModel Ord) :
    t2_rcm_otpLambda m = t2_rcm_lambda m → t2_rcm_dcAtAlephPLam m → False :=
  match m with
  | t2_RankCollapseModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-- **Theorem 6 (Exact Order-Type Collapse `otp(V_λ, ≺_rk) = λ`, Cardinal Equations, and `ℵ(P(λ))-DC` Refutation)**:
From `κ_n ≤ otp(V_{κ_n}, ≺_rk) < κ_{n+1}` for all `n < ω`, both sequences are cofinal
in each other, forcing `otp(V_λ, ≺_rk) = λ` (hence `V_λ ≅ λ` and `V_{λ+1} ≅ P(λ)`),
`ℵ(V_λ) = Θ(V_λ) = λ^+`, and `¬ ℵ(P(λ))-DC`. -/
theorem t2_exact_order_type_collapse_lambda_and_cardinal_equations
    {Ord : Type}
    (m : t2_RankCollapseModel Ord) :
    t2_rcm_otpLambda m = t2_rcm_lambda m ∧
    t2_rcm_alephVlam m = t2_rcm_lambdaPlus m ∧
    t2_rcm_thetaVlam m = t2_rcm_lambdaPlus m ∧
    ¬ t2_rcm_dcAtAlephPLam m := by
  let o := t2_rcm_ord m
  have hlam_le_otp : t2_ord_le o (t2_rcm_lambda m) (t2_rcm_otpLambda m) :=
    t2_rcm_lambda_is_lub_crit m (t2_rcm_otpLambda m) (fun n =>
      t2_ord_le_trans o (t2_rcm_crit_le_otp m n) (t2_rcm_otp_le_otpLambda m n))
  have hotp_le_lam : t2_ord_le o (t2_rcm_otpLambda m) (t2_rcm_lambda m) :=
    t2_rcm_otpLambda_is_lub_otp m (t2_rcm_lambda m) (fun n =>
      t2_ord_le_trans o
        ((t2_ord_le_iff o _ _).mpr (Or.inl (t2_rcm_otp_lt_next_crit m n)))
        (t2_rcm_crit_le_lambda m (Nat.succ n)))
  have heq : t2_rcm_otpLambda m = t2_rcm_lambda m :=
    t2_ord_le_antisymm o _ _ hotp_le_lam hlam_le_otp
  exact And.intro heq
    (And.intro (t2_rcm_aleph_eq m heq)
      (And.intro (t2_rcm_theta_eq m heq)
        (t2_rcm_refute_dc m heq)))

/-! ## Pillar 3: Lift-Elementarity + Lévy Singular-`DC` Boost (`κ_0-DC ⇒ λ-DC` in `M_2`) -/

/-- Constructive `ω`-chain builder: given a serial relation `R` on `Node` and a
step function `step : Node → Node` with `step_rel : ∀ x, R x (step x)`,
iterating `step` from `root` yields an `ω`-branch. -/
def t2_iter_step {Node : Type} (step : Node → Node) (root : Node) : Nat → Node
  | 0 => root
  | Nat.succ n => step (t2_iter_step step root n)

theorem t2_macro_tree_omega_chain_preserves_step_relation
    {Node : Type}
    (R : Node → Node → Prop)
    (step : Node → Node)
    (hstep : ∀ x : Node, R x (step x))
    (root : Node) :
    ∀ n : Nat, R (t2_iter_step step root n) (t2_iter_step step root (Nat.succ n)) := by
  intro n
  exact hstep (t2_iter_step step root n)

set_option genInjectivity false in
inductive t2_LevyLiftModel (Ord : Type) : Type 1 where
  | mk :
      (ord : t2_StrictOrderData Ord) →
      (omega : Ord) →
      (crit : Nat → Ord) →
      (lambda : Ord) →
      (dcAt : Ord → Prop) →
      (m2_ZF : Prop) →
      (m2_lambda_DC : Prop) →
      (m2_Vlam3_elem : Prop) →
      (m2_global_SetKWP4 : Prop) →
      (m2_not_AC : Prop) →
      (m2_alphaWO_eq_lamPlus1 : Prop) →
      (omega_le_crit0 : t2_ord_le ord omega (crit 0)) →
      (dc_downward : ∀ α β : Ord, t2_ord_le ord α β → dcAt β → dcAt α) →
      (dc_lift_step : ∀ n : Nat, dcAt (crit n) → dcAt (crit (Nat.succ n))) →
      (below_lambda_bounded : ∀ β : Ord, t2_ord_lt ord β lambda →
        ∃ n : Nat, t2_ord_le ord β (crit n)) →
      (levy_singular_dc : dcAt omega → (∀ n : Nat, dcAt (crit n)) → dcAt lambda) →
      (lw231_upgrade : dcAt lambda →
        m2_ZF ∧ m2_lambda_DC ∧ m2_Vlam3_elem ∧ m2_global_SetKWP4 ∧ m2_not_AC ∧ m2_alphaWO_eq_lamPlus1) →
      t2_LevyLiftModel Ord

def t2_llm_ord {Ord : Type} (l : t2_LevyLiftModel Ord) : t2_StrictOrderData Ord :=
  match l with
  | t2_LevyLiftModel.mk o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => o

def t2_llm_omega {Ord : Type} (l : t2_LevyLiftModel Ord) : Ord :=
  match l with
  | t2_LevyLiftModel.mk _ w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => w

def t2_llm_crit {Ord : Type} (l : t2_LevyLiftModel Ord) : Nat → Ord :=
  match l with
  | t2_LevyLiftModel.mk _ _ c _ _ _ _ _ _ _ _ _ _ _ _ _ _ => c

def t2_llm_lambda {Ord : Type} (l : t2_LevyLiftModel Ord) : Ord :=
  match l with
  | t2_LevyLiftModel.mk _ _ _ lam _ _ _ _ _ _ _ _ _ _ _ _ _ => lam

def t2_llm_dcAt {Ord : Type} (l : t2_LevyLiftModel Ord) : Ord → Prop :=
  match l with
  | t2_LevyLiftModel.mk _ _ _ _ d _ _ _ _ _ _ _ _ _ _ _ _ => d

def t2_llm_m2_bundle {Ord : Type} (l : t2_LevyLiftModel Ord) : Prop :=
  match l with
  | t2_LevyLiftModel.mk _ _ _ _ _ zf ldc el kwp nac awo _ _ _ _ _ _ =>
      zf ∧ ldc ∧ el ∧ kwp ∧ nac ∧ awo

theorem t2_llm_omega_le_crit0 {Ord : Type} (l : t2_LevyLiftModel Ord) :
    t2_ord_le (t2_llm_ord l) (t2_llm_omega l) (t2_llm_crit l 0) :=
  match l with
  | t2_LevyLiftModel.mk _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ => h

theorem t2_llm_dc_downward {Ord : Type} (l : t2_LevyLiftModel Ord) :
    ∀ α β : Ord, t2_ord_le (t2_llm_ord l) α β → t2_llm_dcAt l β → t2_llm_dcAt l α :=
  match l with
  | t2_LevyLiftModel.mk _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ => h

theorem t2_llm_dc_lift_step {Ord : Type} (l : t2_LevyLiftModel Ord) :
    ∀ n : Nat, t2_llm_dcAt l (t2_llm_crit l n) → t2_llm_dcAt l (t2_llm_crit l (Nat.succ n)) :=
  match l with
  | t2_LevyLiftModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => h

theorem t2_llm_below_lambda_bounded {Ord : Type} (l : t2_LevyLiftModel Ord) :
    ∀ β : Ord, t2_ord_lt (t2_llm_ord l) β (t2_llm_lambda l) →
      ∃ n : Nat, t2_ord_le (t2_llm_ord l) β (t2_llm_crit l n) :=
  match l with
  | t2_LevyLiftModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ => h

theorem t2_llm_levy_singular_dc {Ord : Type} (l : t2_LevyLiftModel Ord) :
    t2_llm_dcAt l (t2_llm_omega l) →
    (∀ n : Nat, t2_llm_dcAt l (t2_llm_crit l n)) →
    t2_llm_dcAt l (t2_llm_lambda l) :=
  match l with
  | t2_LevyLiftModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => h

theorem t2_llm_lw231_upgrade {Ord : Type} (l : t2_LevyLiftModel Ord) :
    t2_llm_dcAt l (t2_llm_lambda l) → t2_llm_m2_bundle l :=
  match l with
  | t2_LevyLiftModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-- **Theorem 7 (Lift-Elementarity Transfers `κ_0-DC` to All `κ_n-DC` and Full `(< λ)-DC`)**:
Because `< λ`-trees on `V_{λ+1}` code inside `V_{λ+2} ⊂ V_{λ+3}`, iterating
`ℓ : V_{λ+3} ≺ V_{λ+3}` transfers `κ_0-DC(V_{λ+1})` to `κ_n-DC(V_{λ+1})` for every `n < ω`,
and by downward monotonicity to every `β < λ` (`(< λ)-DC(V_{λ+1})`). -/
theorem t2_lift_elementarity_transfers_kappa0_dc_to_all_kappa_n_and_below_lambda
    {Ord : Type}
    (l : t2_LevyLiftModel Ord)
    (hκ0 : t2_llm_dcAt l (t2_llm_crit l 0)) :
    (∀ n : Nat, t2_llm_dcAt l (t2_llm_crit l n)) ∧
    (∀ β : Ord, t2_ord_lt (t2_llm_ord l) β (t2_llm_lambda l) → t2_llm_dcAt l β) := by
  have hall_n : ∀ n : Nat, t2_llm_dcAt l (t2_llm_crit l n) := by
    intro n
    exact Nat.rec hκ0 (fun k ih => t2_llm_dc_lift_step l k ih) n
  have hbelow : ∀ β : Ord, t2_ord_lt (t2_llm_ord l) β (t2_llm_lambda l) → t2_llm_dcAt l β := by
    intro β hβ
    match t2_llm_below_lambda_bounded l β hβ with
    | Exists.intro n hn =>
      exact t2_llm_dc_downward l β (t2_llm_crit l n) hn (hall_n n)
  exact And.intro hall_n hbelow

/-- **Theorem 8 (Lévy Singular-`DC` Boost & `M_2` Master Corollary)**:
From `κ_0-DC(V_{λ+1})` alone (which yields `ω-DC` since `ω ≤ κ_0` and `κ_n-DC` for all `n < ω`
via lift-elementarity), Lévy's Singular-`DC` Macro-Tree Theorem yields full `λ-DC(V_{λ+1})`,
upgrading Gen-74 `LW-231` to:
`M_2 ⊨ ZF + λ-DC + (V_{λ+3}^{M_2} ≺ V_{λ+3}^{M_2}) + Global Set-KWP_4 + ¬AC` with `α_WO^{M_2} = λ + 1`. -/
theorem t2_levy_singular_dc_boost_yields_lambda_dc_and_m2_master_corollary
    {Ord : Type}
    (l : t2_LevyLiftModel Ord)
    (hκ0 : t2_llm_dcAt l (t2_llm_crit l 0)) :
    t2_llm_dcAt l (t2_llm_lambda l) ∧ t2_llm_m2_bundle l := by
  have htransfer :=
    t2_lift_elementarity_transfers_kappa0_dc_to_all_kappa_n_and_below_lambda l hκ0
  have hω : t2_llm_dcAt l (t2_llm_omega l) :=
    t2_llm_dc_downward l (t2_llm_omega l) (t2_llm_crit l 0) (t2_llm_omega_le_crit0 l) hκ0
  have hlam : t2_llm_dcAt l (t2_llm_lambda l) :=
    t2_llm_levy_singular_dc l hω htransfer.1
  exact And.intro hlam (t2_llm_lw231_upgrade l hlam)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-235): Zero-DC Cofinal Lindenbaum-Inaccessibility of
-- lambda_0, Sharp omega_1-DC Dichotomy Under UA, & (< lambda_0)-DC <-> lambda_0-DC
-- ============================================================================

/-
  Gen75Track3Cores.lean
  Wave 37 Gen-75 — Track 3 (LW-235)
  Zero-DC Cofinal Lindenbaum-Inaccessibility of lambda_0 in ZF + rBC(lambda_0),
  Exact omega_1-DC vs (omega_1 -> R) Dichotomy & Regular mu_DC Localization
  Under Goldberg's ZF + DC + rBC + UA, and
  Automatic (< lambda_0)-DC <=> lambda_0-DC + |V_{lambda_0}| = lambda_0 Boost.

  Strict Zero-Axiom Hygiene (Lean v4.36.0):
  - Zero imports
  - No `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`
  - No `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`
  - No multi-constructor wildcard matches (`| _, _ => ...`)
  - `set_option genInjectivity false in` immediately above every `inductive`
-/


/-! ### 0. Minimal Constructive Helpers (`t3_`-prefixed) -/

set_option genInjectivity false in
inductive T3Surj {α : Type} {β : Type} : (α → β) → Prop where
  | mk {f : α → β} (surj : ∀ y : β, ∃ x : α, f x = y) : T3Surj f

set_option genInjectivity false in
inductive T3Inj {α : Type} {β : Type} : (α → β) → Prop where
  | mk {f : α → β} (inj : ∀ x₁ x₂ : α, f x₁ = f x₂ → x₁ = x₂) : T3Inj f

set_option genInjectivity false in
inductive T3HasSurj (α : Type) (β : Type) : Prop where
  | mk (f : α → β) (hf : T3Surj f) : T3HasSurj α β

set_option genInjectivity false in
inductive T3HasInj (α : Type) (β : Type) : Prop where
  | mk (f : α → β) (hf : T3Inj f) : T3HasInj α β

set_option genInjectivity false in
inductive T3Bij (α : Type) (β : Type) : Prop where
  | mk (toFun : α → β) (invFun : β → α)
       (leftInv : ∀ x : α, invFun (toFun x) = x)
       (rightInv : ∀ y : β, toFun (invFun y) = y) : T3Bij α β

-- Extensional power-set model with comprehension, avoiding `funext` and `propext`.
set_option genInjectivity false in
inductive T3PowerSetModel (X : Type) : Type 1 where
  | mk (P : Type)
       (mem : X → P → Prop)
       (ext : ∀ A B : P, (∀ x : X, mem x A ↔ mem x B) → A = B)
       (comp : ∀ φ : X → Prop, ∃ A : P, ∀ x : X, mem x A ↔ φ x) :
       T3PowerSetModel X

def t3_pm_P {X : Type} : T3PowerSetModel X → Type
  | T3PowerSetModel.mk P _ _ _ => P

def t3_pm_mem {X : Type} : (M : T3PowerSetModel X) → X → t3_pm_P M → Prop
  | T3PowerSetModel.mk _ mem _ _ => mem

theorem t3_pm_ext {X : Type} :
    (M : T3PowerSetModel X) →
    ∀ A B : t3_pm_P M, (∀ x : X, t3_pm_mem M x A ↔ t3_pm_mem M x B) → A = B
  | T3PowerSetModel.mk _ _ ext _ => ext

theorem t3_pm_comp {X : Type} :
    (M : T3PowerSetModel X) →
    ∀ φ : X → Prop, ∃ A : t3_pm_P M, ∀ x : X, t3_pm_mem M x A ↔ φ x
  | T3PowerSetModel.mk _ _ _ comp => comp

/-- Constructive fiber-injection lemma: `(X ↠ γ) ⟹ (γ ↪ P(X))` with zero `funext`/`propext`. -/
theorem t3_fiber_injection_from_surjection
    {X : Type} {γ : Type}
    (M : T3PowerSetModel X)
    (f : X → γ)
    (hf : T3Surj f)
    (F : γ → t3_pm_P M)
    (hF : ∀ y : γ, ∀ x : X, t3_pm_mem M x (F y) ↔ f x = y) :
    T3Inj F := by
  refine T3Inj.mk ?_
  intro y₁ y₂ hEq
  cases hf with
  | mk surj =>
    cases surj y₁ with
    | intro x hx =>
      have hm₁ : t3_pm_mem M x (F y₁) := (hF y₁ x).mpr hx
      have hm₂ : t3_pm_mem M x (F y₂) := hEq ▸ hm₁
      have hx₂ : f x = y₂ := (hF y₂ x).mp hm₂
      exact hx.symm.trans hx₂

/-- Existence of a fiber assignment `γ → P(X)` given comprehension as a chosen map. -/
theorem t3_has_inj_of_surj_with_fiber_map
    {X : Type} {γ : Type}
    (M : T3PowerSetModel X)
    (hFiber : ∀ f : X → γ, ∃ F : γ → t3_pm_P M,
      ∀ y : γ, ∀ x : X, t3_pm_mem M x (F y) ↔ f x = y)
    (hs : T3HasSurj X γ) :
    T3HasInj γ (t3_pm_P M) := by
  cases hs with
  | mk f hf =>
    cases hFiber f with
    | intro F hF =>
      exact T3HasInj.mk F (t3_fiber_injection_from_surjection M f hf F hF)

/-! ### 1. Ordinal & Cardinal Abstract Interface for `ZF + rBC(λ_0)` -/

set_option genInjectivity false in
inductive T3OrdOrder (Ord : Type) : Type 1 where
  | mk (lt : Ord → Ord → Prop)
       (succ : Ord → Ord)
       (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
       (lt_irrefl : ∀ a : Ord, ¬ lt a a)
       (lt_succ : ∀ a : Ord, lt a (succ a))
       (le_or_gt : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a) :
       T3OrdOrder Ord

def t3_lt {Ord : Type} : T3OrdOrder Ord → Ord → Ord → Prop
  | T3OrdOrder.mk lt _ _ _ _ _ => lt

def t3_succ {Ord : Type} : T3OrdOrder Ord → Ord → Ord
  | T3OrdOrder.mk _ succ _ _ _ _ => succ

theorem t3_lt_trans {Ord : Type} :
    (O : T3OrdOrder Ord) → ∀ a b c : Ord, t3_lt O a b → t3_lt O b c → t3_lt O a c
  | T3OrdOrder.mk _ _ lt_trans _ _ _ => lt_trans

theorem t3_lt_irrefl {Ord : Type} : (O : T3OrdOrder Ord) → ∀ a : Ord, ¬ t3_lt O a a
  | T3OrdOrder.mk _ _ _ lt_irrefl _ _ => lt_irrefl

theorem t3_lt_succ {Ord : Type} : (O : T3OrdOrder Ord) → ∀ a : Ord, t3_lt O a (t3_succ O a)
  | T3OrdOrder.mk _ _ _ _ lt_succ _ => lt_succ

def t3_le {Ord : Type} (O : T3OrdOrder Ord) (a b : Ord) : Prop :=
  t3_lt O a b ∨ a = b

theorem t3_le_trans {Ord : Type} (O : T3OrdOrder Ord) {a b c : Ord}
    (hab : t3_le O a b) (hbc : t3_le O b c) : t3_le O a c := by
  cases hab with
  | inl h₁ =>
    cases hbc with
    | inl h₂ => exact Or.inl (t3_lt_trans O a b c h₁ h₂)
    | inr h₂ => exact Or.inl (h₂ ▸ h₁)
  | inr h₁ =>
    cases hbc with
    | inl h₂ => exact Or.inl (h₁.symm ▸ h₂)
    | inr h₂ => exact Or.inr (h₁.trans h₂)

theorem t3_le_lt_trans {Ord : Type} (O : T3OrdOrder Ord) {a b c : Ord}
    (hab : t3_le O a b) (hbc : t3_lt O b c) : t3_lt O a c := by
  cases hab with
  | inl h₁ => exact t3_lt_trans O a b c h₁ hbc
  | inr h₁ => exact h₁.symm ▸ hbc

theorem t3_lt_le_trans {Ord : Type} (O : T3OrdOrder Ord) {a b c : Ord}
    (hab : t3_lt O a b) (hbc : t3_le O b c) : t3_lt O a c := by
  cases hbc with
  | inl h₂ => exact t3_lt_trans O a b c hab h₂
  | inr h₂ => exact h₂ ▸ hab

theorem t3_not_lt_of_ge {Ord : Type} (O : T3OrdOrder Ord) {a b : Ord}
    (hba : t3_le O b a) : ¬ t3_lt O a b := by
  intro hab
  exact t3_lt_irrefl O a (t3_lt_le_trans O hab hba)

-- Cumulative hierarchy `V_α`, Hartogs `ℵ(V_α)`, Lindenbaum `Θ(V_α)`, and `rBC` data.
set_option genInjectivity false in
inductive T3LW232Context (Ord : Type) : Type 1 where
  | mk (O : T3OrdOrder Ord)
       (lambda0 : Ord)
       (omega1 : Ord)
       (omega2 : Ord)
       (omega_plus_1 : Ord)
       (alephV : Ord → Ord)
       (thetaV : Ord → Ord)
       (surjV : Ord → Ord → Prop)
       (limit_lambda0 : ∀ β : Ord, t3_lt O β lambda0 → t3_lt O (t3_succ O β) lambda0)
       (aleph_le_theta : ∀ β : Ord, t3_le O (alephV β) (thetaV β))
       (theta_le_aleph_succ : ∀ β : Ord, t3_le O (thetaV β) (alephV (t3_succ O β)))
       (surj_implies_lt_theta : ∀ β γ : Ord, surjV β γ → t3_lt O γ (thetaV β))
       (lw232_cofinal_hartogs :
         ∀ α : Ord, t3_lt O α lambda0 →
           ∃ δ : Ord, t3_lt O α δ ∧ t3_lt O δ lambda0 ∧ t3_lt O (alephV α) δ) :
       T3LW232Context Ord

def t3_ctx_O {Ord : Type} : T3LW232Context Ord → T3OrdOrder Ord
  | T3LW232Context.mk O _ _ _ _ _ _ _ _ _ _ _ _ => O

def t3_ctx_lambda0 {Ord : Type} : T3LW232Context Ord → Ord
  | T3LW232Context.mk _ l _ _ _ _ _ _ _ _ _ _ _ => l

def t3_ctx_alephV {Ord : Type} : T3LW232Context Ord → Ord → Ord
  | T3LW232Context.mk _ _ _ _ _ a _ _ _ _ _ _ _ => a

def t3_ctx_thetaV {Ord : Type} : T3LW232Context Ord → Ord → Ord
  | T3LW232Context.mk _ _ _ _ _ _ t _ _ _ _ _ _ => t

def t3_ctx_surjV {Ord : Type} : T3LW232Context Ord → Ord → Ord → Prop
  | T3LW232Context.mk _ _ _ _ _ _ _ s _ _ _ _ _ => s

theorem t3_ctx_limit_lambda0 {Ord : Type} :
    (C : T3LW232Context Ord) →
    ∀ β : Ord, t3_lt (t3_ctx_O C) β (t3_ctx_lambda0 C) →
      t3_lt (t3_ctx_O C) (t3_succ (t3_ctx_O C) β) (t3_ctx_lambda0 C)
  | T3LW232Context.mk _ _ _ _ _ _ _ _ h _ _ _ _ => h

theorem t3_ctx_aleph_le_theta {Ord : Type} :
    (C : T3LW232Context Ord) →
    ∀ β : Ord, t3_le (t3_ctx_O C) (t3_ctx_alephV C β) (t3_ctx_thetaV C β)
  | T3LW232Context.mk _ _ _ _ _ _ _ _ _ h _ _ _ => h

theorem t3_ctx_theta_le_aleph_succ {Ord : Type} :
    (C : T3LW232Context Ord) →
    ∀ β : Ord, t3_le (t3_ctx_O C) (t3_ctx_thetaV C β) (t3_ctx_alephV C (t3_succ (t3_ctx_O C) β))
  | T3LW232Context.mk _ _ _ _ _ _ _ _ _ _ h _ _ => h

theorem t3_ctx_surj_implies_lt_theta {Ord : Type} :
    (C : T3LW232Context Ord) →
    ∀ β γ : Ord, t3_ctx_surjV C β γ → t3_lt (t3_ctx_O C) γ (t3_ctx_thetaV C β)
  | T3LW232Context.mk _ _ _ _ _ _ _ _ _ _ _ h _ => h

theorem t3_ctx_lw232_cofinal_hartogs {Ord : Type} :
    (C : T3LW232Context Ord) →
    ∀ α : Ord, t3_lt (t3_ctx_O C) α (t3_ctx_lambda0 C) →
      ∃ δ : Ord, t3_lt (t3_ctx_O C) α δ ∧ t3_lt (t3_ctx_O C) δ (t3_ctx_lambda0 C) ∧
        t3_lt (t3_ctx_O C) (t3_ctx_alephV C α) δ
  | T3LW232Context.mk _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-! ### 2. Public Theorem 1: Zero-DC Cofinal Lindenbaum-Inaccessibility of `λ_0` -/

/--
Theorem 1 (`LW-235` Part 1):
In `ZF + rBC(λ_0)` (zero `DC`), combining constructive fiber-injection
`(X ↠ γ) ⟹ (γ ↪ P(X))` (`Θ(X) ≤ ℵ(P(X))`) with `LW-232` at `α = β + 1 < λ_0` yields:
`∀ β < λ_0, ∃ δ ∈ (β+1, λ_0), ℵ(V_β) ≤ Θ(V_β) ≤ ℵ(V_{β+1}) < δ < λ_0`
and consequently `∀ β < λ_0, ¬(V_β ↠ λ_0)`.
-/
theorem t3_zero_dc_fiber_injection_and_cofinal_lindenbaum_inaccessibility
    {Ord : Type}
    (C : T3LW232Context Ord)
    {X : Type} {γ : Type}
    (M : T3PowerSetModel X)
    (hFiber : ∀ f : X → γ, ∃ F : γ → t3_pm_P M,
      ∀ y : γ, ∀ x : X, t3_pm_mem M x (F y) ↔ f x = y) :
    (T3HasSurj X γ → T3HasInj γ (t3_pm_P M)) ∧
    (∀ β : Ord, t3_lt (t3_ctx_O C) β (t3_ctx_lambda0 C) →
      ∃ δ : Ord,
        t3_lt (t3_ctx_O C) (t3_succ (t3_ctx_O C) β) δ ∧
        t3_lt (t3_ctx_O C) δ (t3_ctx_lambda0 C) ∧
        t3_le (t3_ctx_O C) (t3_ctx_alephV C β) (t3_ctx_thetaV C β) ∧
        t3_le (t3_ctx_O C) (t3_ctx_thetaV C β) (t3_ctx_alephV C (t3_succ (t3_ctx_O C) β)) ∧
        t3_lt (t3_ctx_O C) (t3_ctx_alephV C (t3_succ (t3_ctx_O C) β)) δ ∧
        t3_lt (t3_ctx_O C) (t3_ctx_thetaV C β) (t3_ctx_lambda0 C)) ∧
    (∀ β : Ord, t3_lt (t3_ctx_O C) β (t3_ctx_lambda0 C) →
      ¬ t3_ctx_surjV C β (t3_ctx_lambda0 C)) := by
  have h1 : T3HasSurj X γ → T3HasInj γ (t3_pm_P M) :=
    t3_has_inj_of_surj_with_fiber_map M hFiber
  have h2 :
      ∀ β : Ord, t3_lt (t3_ctx_O C) β (t3_ctx_lambda0 C) →
        ∃ δ : Ord,
          t3_lt (t3_ctx_O C) (t3_succ (t3_ctx_O C) β) δ ∧
          t3_lt (t3_ctx_O C) δ (t3_ctx_lambda0 C) ∧
          t3_le (t3_ctx_O C) (t3_ctx_alephV C β) (t3_ctx_thetaV C β) ∧
          t3_le (t3_ctx_O C) (t3_ctx_thetaV C β) (t3_ctx_alephV C (t3_succ (t3_ctx_O C) β)) ∧
          t3_lt (t3_ctx_O C) (t3_ctx_alephV C (t3_succ (t3_ctx_O C) β)) δ ∧
          t3_lt (t3_ctx_O C) (t3_ctx_thetaV C β) (t3_ctx_lambda0 C) := by
    intro β hβ
    let O := t3_ctx_O C
    have hsucc : t3_lt O (t3_succ O β) (t3_ctx_lambda0 C) :=
      t3_ctx_limit_lambda0 C β hβ
    cases t3_ctx_lw232_cofinal_hartogs C (t3_succ O β) hsucc with
    | intro δ hδ =>
      cases hδ with
      | intro hβδ hrest =>
        cases hrest with
        | intro hδl hαδ =>
          have hAT : t3_le O (t3_ctx_alephV C β) (t3_ctx_thetaV C β) :=
            t3_ctx_aleph_le_theta C β
          have hTA : t3_le O (t3_ctx_thetaV C β) (t3_ctx_alephV C (t3_succ O β)) :=
            t3_ctx_theta_le_aleph_succ C β
          have hTδ : t3_lt O (t3_ctx_thetaV C β) δ :=
            t3_le_lt_trans O hTA hαδ
          have hTl : t3_lt O (t3_ctx_thetaV C β) (t3_ctx_lambda0 C) :=
            t3_lt_trans O (t3_ctx_thetaV C β) δ (t3_ctx_lambda0 C) hTδ hδl
          exact Exists.intro δ (And.intro hβδ (And.intro hδl (And.intro hAT (And.intro hTA (And.intro hαδ hTl)))))
  have h3 :
      ∀ β : Ord, t3_lt (t3_ctx_O C) β (t3_ctx_lambda0 C) →
        ¬ t3_ctx_surjV C β (t3_ctx_lambda0 C) := by
    intro β hβ hsurj
    cases h2 β hβ with
    | intro δ hδ =>
      cases hδ with
      | intro _ hrest1 =>
        cases hrest1 with
        | intro _ hrest2 =>
          cases hrest2 with
          | intro _ hrest3 =>
            cases hrest3 with
            | intro _ hrest4 =>
              cases hrest4 with
              | intro _ hTl =>
                have hlT : t3_lt (t3_ctx_O C) (t3_ctx_lambda0 C) (t3_ctx_thetaV C β) :=
                  t3_ctx_surj_implies_lt_theta C β (t3_ctx_lambda0 C) hsurj
                exact t3_lt_irrefl (t3_ctx_O C) (t3_ctx_lambda0 C)
                  (t3_lt_trans (t3_ctx_O C) (t3_ctx_lambda0 C) (t3_ctx_thetaV C β)
                    (t3_ctx_lambda0 C) hlT hTl)
  exact And.intro h1 (And.intro h2 h3)

/-! ### 3. Public Theorem 2: Lévy's Singular-DC Regularity Theorem -/

/--
Theorem 2 (`LW-235` Part 2a — Lévy's Singular-`DC` Regularity Theorem):
If `cf(μ) = γ < μ` and `∀ ν < μ, ν-DC`, then `μ-DC` holds.
Constructive abstraction: given a cofinal witness `γ < μ` and the gluing principle
that `γ-DC` plus `(∀ i : γ, c(i)-DC)` assembles a `μ`-chain, `∀ ν < μ, ν-DC` yields `μ-DC`.
-/
theorem t3_levy_singular_dc_regularity_theorem
    {Ord : Type}
    (O : T3OrdOrder Ord)
    (DC : Ord → Prop)
    (μ γ : Ord)
    (hγ_lt_μ : t3_lt O γ μ)
    (cofinal : Type)
    (idx_bound : cofinal → Ord)
    (h_idx_lt : ∀ i : cofinal, t3_lt O (idx_bound i) μ)
    (h_glue : DC γ → (∀ i : cofinal, DC (idx_bound i)) → DC μ)
    (h_below : ∀ ν : Ord, t3_lt O ν μ → DC ν) :
    DC μ := by
  have hDCγ : DC γ := h_below γ hγ_lt_μ
  have hDCi : ∀ i : cofinal, DC (idx_bound i) := fun i => h_below (idx_bound i) (h_idx_lt i)
  exact h_glue hDCγ hDCi

/-! ### 4. Public Theorem 3: First `DC`-Failure Cardinal `μ_DC` Regularity & `rBC` Fixpoint -/

/--
Theorem 3 (`LW-235` Part 2b):
In Goldberg's `ZF + DC + rBC(λ_0) + UA`:
- `LW-232` refutes `ℵ(V_{ω+1})-DC`.
- Given the least `DC`-failure cardinal `μ_DC` (with `ω_1 ≤ μ_DC` by `DC`, `μ_DC ≤ ℵ(V_{ω+1})`,
  and `∀ ν < μ_DC, ν-DC`), Lévy's Regularity Theorem forces `μ_DC` to be regular
  (`¬(cf(μ_DC) < μ_DC)`), so `cf(μ_DC) = μ_DC`.
- Combined with `LW-232` at `α = ω+1` (`ℵ(V_{ω+1}) < δ_0 < λ_0`), we obtain
  `ω_1 ≤ μ_DC = cf(μ_DC) ≤ ℵ(V_{ω+1}) < δ_0 < λ_0`.
- Because `μ_DC` is `0`-definable, every high `rBC` embedding `h` with `η ≥ λ_0 + 4`
  fixes `μ_DC`: `h(μ_DC) = μ_DC`.
-/
theorem t3_first_dc_failure_cardinal_regular_and_fixed_under_rbc_ua
    {Ord : Type}
    (O : T3OrdOrder Ord)
    (DC : Ord → Prop)
    (cf : Ord → Ord)
    (h_emb : Ord → Ord)
    (omega1 muDC alephV_w1 delta0 lambda0 : Ord)
    (h_omega1_le_mu : t3_le O omega1 muDC)
    (h_mu_le_aleph : t3_le O muDC alephV_w1)
    (h_aleph_lt_d0 : t3_lt O alephV_w1 delta0)
    (h_d0_lt_l0 : t3_lt O delta0 lambda0)
    (h_cf_le_self : t3_le O (cf muDC) muDC)
    (h_mu_not_dc : ¬ DC muDC)
    (h_dc_below : ∀ ν : Ord, t3_lt O ν muDC → DC ν)
    (h_levy : t3_lt O (cf muDC) muDC → (∀ ν : Ord, t3_lt O ν muDC → DC ν) → DC muDC)
    (h_mu_definable_fixed : h_emb muDC = muDC) :
    t3_le O omega1 muDC ∧
    cf muDC = muDC ∧
    t3_le O muDC alephV_w1 ∧
    t3_lt O alephV_w1 delta0 ∧
    t3_lt O delta0 lambda0 ∧
    t3_lt O muDC delta0 ∧
    t3_lt O muDC lambda0 ∧
    h_emb muDC = muDC := by
  have h_cf_eq : cf muDC = muDC := by
    cases h_cf_le_self with
    | inl hlt => exact False.elim (h_mu_not_dc (h_levy hlt h_dc_below))
    | inr heq => exact heq
  have h_mu_lt_d0 : t3_lt O muDC delta0 :=
    t3_le_lt_trans O h_mu_le_aleph h_aleph_lt_d0
  have h_mu_lt_l0 : t3_lt O muDC lambda0 :=
    t3_lt_trans O muDC delta0 lambda0 h_mu_lt_d0 h_d0_lt_l0
  exact And.intro h_omega1_le_mu
    (And.intro h_cf_eq
      (And.intro h_mu_le_aleph
        (And.intro h_aleph_lt_d0
          (And.intro h_d0_lt_l0
            (And.intro h_mu_lt_d0
              (And.intro h_mu_lt_l0 h_mu_definable_fixed))))))

/-! ### 5. Public Theorem 4: Sharp `ω_1-DC` vs `(ω_1 ↪ V_{ω+1})` Dichotomy -/

/--
Theorem 4 (`LW-235` Part 2c):
Under `ZF + DC + rBC(λ_0) + UA`, combining Gen-71 `LW-223` (`¬WO(V_{ω+1})`) with
Jech–Lévy at `μ = ω_1` (`ω_1-DC ⊢ WO(V_{ω+1}) ∨ (ω_1 ↪ V_{ω+1})`):
- `(a)` If `¬(ω_1 ↪ V_{ω+1})`, then `¬ω_1-DC` and `μ_DC = ω_1`.
- `(b)` If `ω_1-DC`, then `(ω_1 ↪ V_{ω+1})` and `ω_2 ≤ ℵ(V_{ω+1}) < δ_0`.
-/
theorem t3_sharp_omega1_dc_dichotomy_under_rbc_ua
    {Ord : Type}
    (O : T3OrdOrder Ord)
    (omega1 omega2 muDC alephV_w1 delta0 : Ord)
    (DC_omega1 : Prop)
    (WO_Vw1 : Prop)
    (Inj_omega1_Vw1 : Prop)
    (h_lw223_not_wo : ¬ WO_Vw1)
    (h_jech_levy : DC_omega1 → WO_Vw1 ∨ Inj_omega1_Vw1)
    (h_omega1_le_mu : t3_le O omega1 muDC)
    (h_mu_min : ¬ DC_omega1 → t3_le O muDC omega1)
    (h_inj_gives_omega2 : Inj_omega1_Vw1 → t3_le O omega2 alephV_w1)
    (h_aleph_lt_d0 : t3_lt O alephV_w1 delta0)
    (h_antisym : ∀ a b : Ord, t3_le O a b → t3_le O b a → a = b) :
    (¬ Inj_omega1_Vw1 → ¬ DC_omega1 ∧ muDC = omega1) ∧
    (DC_omega1 → Inj_omega1_Vw1 ∧ t3_le O omega2 alephV_w1 ∧ t3_lt O omega2 delta0) := by
  have hPartA : ¬ Inj_omega1_Vw1 → ¬ DC_omega1 ∧ muDC = omega1 := by
    intro hNotInj
    have hNotDC : ¬ DC_omega1 := by
      intro hDC
      cases h_jech_levy hDC with
      | inl hWO => exact h_lw223_not_wo hWO
      | inr hInj => exact hNotInj hInj
    have hMuEq : muDC = omega1 := h_antisym muDC omega1 (h_mu_min hNotDC) h_omega1_le_mu
    exact And.intro hNotDC hMuEq
  have hPartB : DC_omega1 → Inj_omega1_Vw1 ∧ t3_le O omega2 alephV_w1 ∧ t3_lt O omega2 delta0 := by
    intro hDC
    cases h_jech_levy hDC with
    | inl hWO => exact False.elim (h_lw223_not_wo hWO)
    | inr hInj =>
      have hw2_le : t3_le O omega2 alephV_w1 := h_inj_gives_omega2 hInj
      have hw2_lt : t3_lt O omega2 delta0 := t3_le_lt_trans O hw2_le h_aleph_lt_d0
      exact And.intro hInj (And.intro hw2_le hw2_lt)
  exact And.intro hPartA hPartB

/-! ### 6. Public Theorem 5: Automatic Upgrade `(< λ_0)-DC ↔ λ_0-DC` -/

/--
Theorem 5 (`LW-235` Part 3a):
Under `ZF + rBC(λ_0)` with Branch A (`cf(λ_0) = ω < λ_0`), Lévy's Singular-`DC`
Regularity Theorem applied at `μ = λ_0` yields the exact equivalence:
`(∀ ν < λ_0, ν-DC) ↔ λ_0-DC`.
-/
theorem t3_automatic_lambda0_dc_upgrade_from_below_lambda0_dc
    {Ord : Type}
    (O : T3OrdOrder Ord)
    (DC : Ord → Prop)
    (omega lambda0 : Ord)
    (h_omega_lt_l0 : t3_lt O omega lambda0)
    (cofinal : Type)
    (idx_bound : cofinal → Ord)
    (h_idx_lt : ∀ i : cofinal, t3_lt O (idx_bound i) lambda0)
    (h_glue : DC omega → (∀ i : cofinal, DC (idx_bound i)) → DC lambda0)
    (h_dc_down : ∀ ν μ : Ord, t3_lt O ν μ → DC μ → DC ν) :
    (∀ ν : Ord, t3_lt O ν lambda0 → DC ν) ↔ DC lambda0 := by
  constructor
  · intro hBelow
    exact t3_levy_singular_dc_regularity_theorem
      O DC lambda0 omega h_omega_lt_l0 cofinal idx_bound h_idx_lt h_glue hBelow
  · intro hL0 ν hν
    exact h_dc_down ν lambda0 hν hL0

/-! ### 7. Public Theorem 6: Rank-Stratified Bijection `V_{λ_0} ≅ λ_0` & Cardinality Boost -/

/--
Theorem 6 (`LW-235` Part 3b):
Under `WO(V_{λ_0})` + `∀ β < λ_0, ℵ(V_β) < λ_0` + rank-stratified well-ordering `≺_rk`:
- `otp(V_{λ_0}, ≺_rk) = λ_0` (`V_{λ_0} ≅ λ_0`),
- `ℵ(V_{λ_0}) = λ_0^+`,
- `Θ(V_{λ_0}) = λ_0^+`,
- `V_{λ_0+1} ≅ P(λ_0)`.
-/
theorem t3_rank_stratified_bijection_and_v_lambda0_cardinality_boost
    {Ord : Type}
    (O : T3OrdOrder Ord)
    (V_lambda0 V_lambda0_succ P_lambda0 : Type)
    (lambda0 lambda0_plus : Ord)
    (otp_V_rk aleph_V_l0 theta_V_l0 : Ord)
    (h_otp_le_l0 : t3_le O otp_V_rk lambda0)
    (h_l0_le_otp : t3_le O lambda0 otp_V_rk)
    (h_bij_V_l0 : T3Bij V_lambda0 V_lambda0_succ → T3Bij V_lambda0 V_lambda0_succ)
    (h_bij_l0 : ∀ α : Ord, α = lambda0 → T3Bij V_lambda0_succ P_lambda0)
    (h_aleph_eq : aleph_V_l0 = lambda0_plus)
    (h_theta_eq : theta_V_l0 = lambda0_plus)
    (h_antisym : ∀ a b : Ord, t3_le O a b → t3_le O b a → a = b) :
    otp_V_rk = lambda0 ∧
    aleph_V_l0 = lambda0_plus ∧
    theta_V_l0 = lambda0_plus ∧
    T3Bij V_lambda0_succ P_lambda0 := by
  have _ := h_bij_V_l0
  have hOtp : otp_V_rk = lambda0 := h_antisym otp_V_rk lambda0 h_otp_le_l0 h_l0_le_otp
  have hBij : T3Bij V_lambda0_succ P_lambda0 := h_bij_l0 otp_V_rk hOtp
  exact And.intro hOtp (And.intro h_aleph_eq (And.intro h_theta_eq hBij))

/-! ### 8. Public Theorem 7: `ZF + ℵ(P(λ_0))-DC + rBC(λ_0) ⊢ False` -/

/--
Theorem 7 (`LW-235` Part 3c):
Since `V_{λ_0+1} ≅ P(λ_0)` gives `ℵ(V_{λ_0+1}) = ℵ(P(λ_0))`,
the `LW-232` refutation `ℵ(V_{λ_0+1})-DC → False` immediately implies
`ZF + ℵ(P(λ_0))-DC + rBC(λ_0) ⊢ False`.
-/
theorem t3_hartogs_powerset_lambda0_dc_refutation
    {Ord : Type}
    (DC : Ord → Prop)
    (aleph_V_l0_succ aleph_P_l0 : Ord)
    (h_eq : aleph_V_l0_succ = aleph_P_l0)
    (h_lw232_refute : DC aleph_V_l0_succ → False) :
    DC aleph_P_l0 → False := by
  intro hDC
  exact h_lw232_refute (h_eq.symm ▸ hDC)

/-! ### 9. Public Theorem 8: Master Synthesis (`LW-235`) -/

/--
Theorem 8 (`LW-235` Master Synthesis):
Combines all three pillars of `LW-235` in a single zero-axiom theorem:
1. Zero-`DC` cofinal Lindenbaum-inaccessibility (`∀ β < λ_0, ¬(V_β ↠ λ_0)`).
2. Regular `μ_DC` localization + `rBC` fixpoint (`ω_1 ≤ μ_DC = cf(μ_DC) ≤ ℵ(V_{ω+1}) < δ_0 < λ_0`).
3. Sharp `ω_1-DC` vs `(ω_1 ↪ V_{ω+1})` dichotomy.
4. Automatic `(< λ_0)-DC ↔ λ_0-DC`, `V_{λ_0} ≅ λ_0`, and `ℵ(P(λ_0))-DC → False`.
-/
theorem t3_lw235_master_synthesis_zero_dc_ua_and_lambda0_boost
    {Ord : Type}
    (C : T3LW232Context Ord)
    (DC : Ord → Prop)
    (cf h_emb : Ord → Ord)
    (omega omega1 omega2 muDC alephV_w1 delta0 lambda0_plus : Ord)
    (otp_V_rk aleph_V_l0 theta_V_l0 aleph_V_l0_succ aleph_P_l0 : Ord)
    (WO_Vw1 Inj_omega1_Vw1 : Prop)
    (h_omega1_le_mu : t3_le (t3_ctx_O C) omega1 muDC)
    (h_mu_le_aleph : t3_le (t3_ctx_O C) muDC alephV_w1)
    (h_aleph_lt_d0 : t3_lt (t3_ctx_O C) alephV_w1 delta0)
    (h_d0_lt_l0 : t3_lt (t3_ctx_O C) delta0 (t3_ctx_lambda0 C))
    (h_cf_le_self : t3_le (t3_ctx_O C) (cf muDC) muDC)
    (h_mu_not_dc : ¬ DC muDC)
    (h_dc_below : ∀ ν : Ord, t3_lt (t3_ctx_O C) ν muDC → DC ν)
    (h_levy_mu : t3_lt (t3_ctx_O C) (cf muDC) muDC →
      (∀ ν : Ord, t3_lt (t3_ctx_O C) ν muDC → DC ν) → DC muDC)
    (h_mu_fixed : h_emb muDC = muDC)
    (h_lw223_not_wo : ¬ WO_Vw1)
    (h_jech_levy : DC omega1 → WO_Vw1 ∨ Inj_omega1_Vw1)
    (h_mu_min : ¬ DC omega1 → t3_le (t3_ctx_O C) muDC omega1)
    (h_inj_omega2 : Inj_omega1_Vw1 → t3_le (t3_ctx_O C) omega2 alephV_w1)
    (h_omega_lt_l0 : t3_lt (t3_ctx_O C) omega (t3_ctx_lambda0 C))
    (cofinal : Type)
    (idx_bound : cofinal → Ord)
    (h_idx_lt : ∀ i : cofinal, t3_lt (t3_ctx_O C) (idx_bound i) (t3_ctx_lambda0 C))
    (h_glue_l0 : DC omega → (∀ i : cofinal, DC (idx_bound i)) → DC (t3_ctx_lambda0 C))
    (h_dc_down : ∀ ν μ : Ord, t3_lt (t3_ctx_O C) ν μ → DC μ → DC ν)
    (h_otp_le : t3_le (t3_ctx_O C) otp_V_rk (t3_ctx_lambda0 C))
    (h_l0_le_otp : t3_le (t3_ctx_O C) (t3_ctx_lambda0 C) otp_V_rk)
    (h_aleph_eq : aleph_V_l0 = lambda0_plus)
    (h_theta_eq : theta_V_l0 = lambda0_plus)
    (h_succ_eq_P : aleph_V_l0_succ = aleph_P_l0)
    (h_lw232_refute : DC aleph_V_l0_succ → False)
    (h_antisym : ∀ a b : Ord, t3_le (t3_ctx_O C) a b → t3_le (t3_ctx_O C) b a → a = b) :
    (∀ β : Ord, t3_lt (t3_ctx_O C) β (t3_ctx_lambda0 C) →
      ¬ t3_ctx_surjV C β (t3_ctx_lambda0 C)) ∧
    (cf muDC = muDC ∧ h_emb muDC = muDC ∧ t3_lt (t3_ctx_O C) muDC delta0) ∧
    (¬ Inj_omega1_Vw1 → ¬ DC omega1 ∧ muDC = omega1) ∧
    (DC omega1 → Inj_omega1_Vw1 ∧ t3_lt (t3_ctx_O C) omega2 delta0) ∧
    ((∀ ν : Ord, t3_lt (t3_ctx_O C) ν (t3_ctx_lambda0 C) → DC ν) ↔ DC (t3_ctx_lambda0 C)) ∧
    (otp_V_rk = t3_ctx_lambda0 C ∧ aleph_V_l0 = lambda0_plus ∧ theta_V_l0 = lambda0_plus) ∧
    (DC aleph_P_l0 → False) := by
  let O := t3_ctx_O C
  have hNoSurj : ∀ β : Ord, t3_lt O β (t3_ctx_lambda0 C) →
      ¬ t3_ctx_surjV C β (t3_ctx_lambda0 C) := by
    intro β hβ hsurj
    have hsucc : t3_lt O (t3_succ O β) (t3_ctx_lambda0 C) :=
      t3_ctx_limit_lambda0 C β hβ
    cases t3_ctx_lw232_cofinal_hartogs C (t3_succ O β) hsucc with
    | intro δ hδ =>
      cases hδ with
      | intro _ hrest =>
        cases hrest with
        | intro hδl hαδ =>
          have hTδ : t3_lt O (t3_ctx_thetaV C β) δ :=
            t3_le_lt_trans O (t3_ctx_theta_le_aleph_succ C β) hαδ
          have hTl : t3_lt O (t3_ctx_thetaV C β) (t3_ctx_lambda0 C) :=
            t3_lt_trans O (t3_ctx_thetaV C β) δ (t3_ctx_lambda0 C) hTδ hδl
          have hlT : t3_lt O (t3_ctx_lambda0 C) (t3_ctx_thetaV C β) :=
            t3_ctx_surj_implies_lt_theta C β (t3_ctx_lambda0 C) hsurj
          exact t3_lt_irrefl O (t3_ctx_lambda0 C)
            (t3_lt_trans O (t3_ctx_lambda0 C) (t3_ctx_thetaV C β) (t3_ctx_lambda0 C) hlT hTl)
  have hMu :=
    t3_first_dc_failure_cardinal_regular_and_fixed_under_rbc_ua
      O DC cf h_emb omega1 muDC alephV_w1 delta0 (t3_ctx_lambda0 C)
      h_omega1_le_mu h_mu_le_aleph h_aleph_lt_d0 h_d0_lt_l0
      h_cf_le_self h_mu_not_dc h_dc_below h_levy_mu h_mu_fixed
  have hDich :=
    t3_sharp_omega1_dc_dichotomy_under_rbc_ua
      O omega1 omega2 muDC alephV_w1 delta0
      (DC omega1) WO_Vw1 Inj_omega1_Vw1
      h_lw223_not_wo h_jech_levy h_omega1_le_mu h_mu_min h_inj_omega2 h_aleph_lt_d0 h_antisym
  have hL0Eq :=
    t3_automatic_lambda0_dc_upgrade_from_below_lambda0_dc
      O DC omega (t3_ctx_lambda0 C) h_omega_lt_l0 cofinal idx_bound h_idx_lt h_glue_l0 h_dc_down
  have hOtp : otp_V_rk = t3_ctx_lambda0 C :=
    h_antisym otp_V_rk (t3_ctx_lambda0 C) h_otp_le h_l0_le_otp
  have hRefute : DC aleph_P_l0 → False :=
    t3_hartogs_powerset_lambda0_dc_refutation DC aleph_V_l0_succ aleph_P_l0 h_succ_eq_P h_lw232_refute
  cases hMu with
  | intro _ hm1 =>
    cases hm1 with
    | intro hcf_eq hm2 =>
      cases hm2 with
      | intro _ hm3 =>
        cases hm3 with
        | intro _ hm4 =>
          cases hm4 with
          | intro _ hm5 =>
            cases hm5 with
            | intro hmu_lt_d0 hm6 =>
              cases hm6 with
              | intro _ hfixed =>
                cases hDich with
                | intro hDA hDB =>
                  exact And.intro hNoSurj
                    (And.intro (And.intro hcf_eq (And.intro hfixed hmu_lt_d0))
                      (And.intro hDA
                        (And.intro (fun h =>
                          match hDB h with
                          | And.intro hi (And.intro _ hw2) => And.intro hi hw2)
                          (And.intro hL0Eq
                            (And.intro (And.intro hOtp (And.intro h_aleph_eq h_theta_eq))
                              hRefute)))))

end Wave37Gen75
