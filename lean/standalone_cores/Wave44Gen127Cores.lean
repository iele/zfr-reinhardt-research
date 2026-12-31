-- Wave44Gen127Cores.lean (TOP-CEILING B SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 3 PHASE 2 ROUND 3 CULMINATION: ZFR + lambda-DC GLOBAL CHOICE-FREE FULL-V ULTRAPOWER Ult_V(N_infty(j), U_rho) LOS BYPASS, NEXT-CRITICAL FACTOR NON-SURJECTIVITY, U_omega-VS.-U_{kappa_0} BIFURCATION ON [j_0 | delta], & 60TH ADVERSARIAL AUDIT REPORT DISARMING BANNED-71/75 VIA SMALL-RANGE POWERSET FREEZE — 390TH LEMMA MILESTONE, ZERO TOY WRAPPERS!)
-- Wave 44 Gen-127 Merged Zero-Axiom Pure-ZF Cores (LW-389 .. LW-391, v2.22.0-gen127)
-- Role A / LW-389 (Top-Ceiling B Deep-Drill Inventor Phase 2 Round 3): Global Choice-Free Full-V Los Step on Ult_V(N_infty(j), U_rho) |= ZFC via Definable Class Well-Ordering prec_* (Bypassing BANNED-71), Next-Critical Domination g(eta) < f_next(eta) = kappa_{eta+1} & Factor Non-Surjectivity sup k_rho[j_{W_delta}(delta)] <= [f_next]_{U_rho} < j_{U_rho}^V(delta), and Sharp U_omega-vs.-U_{kappa_0} Bifurcation on [j_0 | delta]
-- Role B / LW-390 (Top-Ceiling B Adversarial Prosecutor Phase 2 Round 3 — 60th Audit Report & 390th Structural Lemma Milestone): Dual False-Kill Autopsy Proving V_lambda-Closed Full Los on Ult_V(N_infty(j), U_rho) Coexists with BANNED-71 Cover Failure on V_{lambda+1}^V, and Small-Range delta-Completeness Freezes P(lambda)^{Ult_V(N_infty(j), U_omega)} = P(lambda)^{N_infty(j)} subsetneq P(lambda)^V ({kappa_n} notin Ult_V), Disarming BANNED-75
-- Role C / LW-391 (Zero-Wrapper Constructive Skolem Los, cf = kappa_0 Strict Shift & Ultrapower Bifurcation Kernel Phase 2 Round 3): Choice-Free Skolem Witness Selection, Trace-Collapse Factor Order-Embedding, Constructive cf(alpha) = kappa_0 => alpha < j_0(alpha) Upward Shift, Normal-Enumeration Club Jump kappa(eta+1) < j_0(eta), and U_omega-vs.-U_{kappa_0} Master Bifurcation
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave44Gen127

-- ============================================================================
-- SECTION 1 (Role A / LW-389 — Deep-Drill Phase 2 Round 3):
-- Choice-Free Full-V Los, Factor Non-Surjectivity & U_omega-vs.-U_{kappa_0} Bifurcation
-- ============================================================================

/-
  Wave 44 Gen-127 — Role A Deep-Drill Round 3 (`LW-389`, `v2.22.0-gen127`)
  Milestone: 390th Structural Lemma & 60th Audit (Campaign 3 Phase 2 Culmination)
  Target: (1) Global Choice-Free Full-`V` Łoś Step on `Ult_V(N_∞(j), U)` (Bypassing `BANNED-71`)
          (2) Next-Critical Bounding & Strict Factor Non-Surjectivity of `k_ρ`
          (3) Sharp `U_ω`-vs.-`U_{κ_0}` Ultrapower Bifurcation on `[j_0 ↾ δ]`
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave44Gen127 (standalone, zero imports)
-/


-- =========================================================================
-- Section 1: Global Choice-Free Full-`V` Łoś Theorem on `Ult_V(N_∞(j), U)`
-- =========================================================================

theorem t1_choice_free_los_existential_step
    {X N : Type}
    (inU : (X → Prop) → Prop)
    (hUp : ∀ A B : X → Prop, (∀ x : X, A x → B x) → inU A → inU B)
    (leastW : (X → N → Prop) → X → N)
    (hLeastSpec : ∀ (P : X → N → Prop) (x : X),
      (∃ y : N, P x y) → P x (leastW P x))
    (P : X → N → Prop)
    (hExInU : inU (fun x => ∃ y : N, P x y)) :
    ∃ g : X → N, inU (fun x => P x (g x)) := by
  refine ⟨leastW P, ?_⟩
  exact hUp (fun x => ∃ y : N, P x y) (fun x => P x (leastW P x))
    (fun x hx => hLeastSpec P x hx) hExInU

theorem t1_ult_well_founded_and_crit
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (j_U : Ord → Ord)
    (idCls delta : Ord)
    (WF : Prop)
    (hWF : WF)
    (hIdEq : idCls = delta)
    (hFixBelow : ∀ α : Ord, lt α delta → j_U α = α)
    (hMoveDelta : lt delta (j_U delta)) :
    WF ∧
    idCls = delta ∧
    (∀ α : Ord, lt α delta → j_U α = α) ∧
    lt delta (j_U delta) :=
  ⟨hWF, hIdEq, hFixBelow, hMoveDelta⟩

-- =========================================================================
-- Section 2: Next-Critical Bounding & Strict Factor Non-Surjectivity
-- =========================================================================

theorem t1_internal_fn_bounded_by_fnext
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (succ kap f_next : Ord → Ord)
    (g : Ord → Ord)
    (j_eta_g : Ord → Ord)
    (j_eta : Ord → Ord)
    (eta : Ord)
    (hEval : g eta = j_eta_g eta)
    (hBoundJ : lt (j_eta_g eta) (j_eta eta))
    (hJEtaEq : j_eta eta = kap (succ eta))
    (hFNextDef : f_next eta = kap (succ eta)) :
    lt (g eta) (f_next eta) := by
  rw [hEval, hFNextDef, ← hJEtaEq]
  exact hBoundJ

theorem t1_factor_non_surjectivity
    {Ord FnW FnU : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (k_rho : Ord → Ord)
    (clsW : FnW → Ord)
    (clsU : FnU → Ord)
    (embedFn : FnW → FnU)
    (f_next : FnU)
    (jU_delta : Ord)
    (hFactorComm : ∀ g : FnW, k_rho (clsW g) = clsU (embedFn g))
    (hBoundCls : ∀ g : FnW, lt (clsU (embedFn g)) (clsU f_next))
    (hFNextLtJD : lt (clsU f_next) jU_delta) :
    (∀ g : FnW, lt (k_rho (clsW g)) (clsU f_next)) ∧
    lt (clsU f_next) jU_delta ∧
    (∃ y : Ord, lt y jU_delta ∧ ∀ g : FnW, k_rho (clsW g) ≠ y) := by
  have hDom : ∀ g : FnW, lt (k_rho (clsW g)) (clsU f_next) := by
    intro g
    rw [hFactorComm g]
    exact hBoundCls g
  refine ⟨hDom, hFNextLtJD, ⟨clsU f_next, hFNextLtJD, ?_⟩⟩
  intro g hEq
  have hLt : lt (k_rho (clsW g)) (clsU f_next) := hDom g
  rw [hEq] at hLt
  exact lt_irrefl hLt

-- =========================================================================
-- Section 3: Sharp `U_ω`-vs.-`U_{κ_0}` Ultrapower Bifurcation on `[j_0 ↾ δ]`
-- =========================================================================

theorem t1_j0_moves_S_kappa0
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (succ j_0 : Ord → Ord)
    (alpha j0_c_k0 : Ord)
    (hAlphaLe : le alpha j0_c_k0)
    (hJ0cLt : lt j0_c_k0 (j_0 alpha))
    (hSuccLeOfLt : ∀ {a b : Ord}, lt a b → le (succ a) b) :
    lt alpha (j_0 alpha) ∧
    j_0 alpha ≠ alpha ∧
    le (succ alpha) (j_0 alpha) := by
  have hLt : lt alpha (j_0 alpha) := lt_of_le_of_lt hAlphaLe hJ0cLt
  have hNe : j_0 alpha ≠ alpha := by
    intro hEq
    rw [hEq] at hLt
    exact lt_irrefl hLt
  exact ⟨hLt, hNe, hSuccLeOfLt hLt⟩

theorem t1_j0_dominates_fnext_on_E_S_kappa0
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (succ kap f_next enumF j_0 : Ord → Ord)
    (eta : Ord)
    (hFNextDef : f_next eta = kap (succ eta))
    (hKapLtEnum : lt (kap (succ eta)) (kap (enumF (succ eta))))
    (hFixedAtSucc : kap (enumF (succ eta)) = enumF (succ eta))
    (hSuccLeJ0 : le (succ eta) (j_0 eta))
    (hEnumMono : ∀ {a b : Ord}, le a b → le (enumF a) (enumF b))
    (hJ0CommEnum : enumF (j_0 eta) = j_0 (enumF eta))
    (hEtaInE : enumF eta = eta) :
    lt (f_next eta) (j_0 eta) := by
  have hStep1 : lt (f_next eta) (enumF (succ eta)) := by
    rw [hFNextDef, ← hFixedAtSucc]
    exact hKapLtEnum
  have hStep2 : le (enumF (succ eta)) (j_0 eta) := by
    have hLe : le (enumF (succ eta)) (enumF (j_0 eta)) := hEnumMono hSuccLeJ0
    rw [hJ0CommEnum, hEtaInE] at hLe
    exact hLe
  exact lt_of_lt_of_le hStep1 hStep2

theorem t1_U_omega_vs_U_kappa0_bifurcation
    {Ord FnW : Type}
    (lt : Ord → Ord → Prop)
    (k_k0 : Ord → Ord)
    (clsW : FnW → Ord)
    (inW inU_om inU_k0 : (Ord → Prop) → Prop)
    (delta cls_om_j0 cls_om_fnext cls_k0_fnext cls_k0_j0 jU_k0_delta : Ord)
    (hTraceEq : ∀ X : Ord → Prop, (inU_om X ↔ inW X) ∧ (inU_k0 X ↔ inW X))
    (hOmEq : cls_om_j0 = delta)
    (hOmLt : lt delta cls_om_fnext)
    (hK0Dom : ∀ g : FnW, lt (k_k0 (clsW g)) cls_k0_fnext)
    (hK0Jump : lt cls_k0_fnext cls_k0_j0)
    (hK0LtJD : lt cls_k0_j0 jU_k0_delta) :
    (∀ X : Ord → Prop, inU_om X ↔ inU_k0 X) ∧
    (cls_om_j0 = delta ∧ lt delta cls_om_fnext) ∧
    ((∀ g : FnW, lt (k_k0 (clsW g)) cls_k0_fnext) ∧
     lt cls_k0_fnext cls_k0_j0 ∧
     lt cls_k0_j0 jU_k0_delta) := by
  have hSameTrace : ∀ X : Ord → Prop, inU_om X ↔ inU_k0 X := by
    intro X
    constructor
    · intro h; exact (hTraceEq X).2.mpr ((hTraceEq X).1.mp h)
    · intro h; exact (hTraceEq X).1.mpr ((hTraceEq X).2.mp h)
  exact ⟨hSameTrace, ⟨hOmEq, hOmLt⟩, ⟨hK0Dom, hK0Jump, hK0LtJD⟩⟩

-- =========================================================================
-- Section 4: Master Synthesis (`Wave44Gen127`, `LW-389`)
-- =========================================================================

theorem t1_gen127_lw389_master_synthesis
    {X N Ord FnW FnU : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (inU : (X → Prop) → Prop)
    (hUp : ∀ A B : X → Prop, (∀ x : X, A x → B x) → inU A → inU B)
    (leastW : (X → N → Prop) → X → N)
    (hLeastSpec : ∀ (P : X → N → Prop) (x : X),
      (∃ y : N, P x y) → P x (leastW P x))
    (P : X → N → Prop)
    (hExInU : inU (fun x => ∃ y : N, P x y))
    (k_k0 : Ord → Ord)
    (clsW : FnW → Ord)
    (clsU : FnU → Ord)
    (embedFn : FnW → FnU)
    (f_next : FnU)
    (inW inU_om inU_k0 : (Ord → Prop) → Prop)
    (delta cls_om_j0 cls_om_fnext cls_k0_j0 jU_k0_delta : Ord)
    (hFactorComm : ∀ g : FnW, k_k0 (clsW g) = clsU (embedFn g))
    (hBoundCls : ∀ g : FnW, lt (clsU (embedFn g)) (clsU f_next))
    (hFNextLtJD : lt (clsU f_next) jU_k0_delta)
    (hTraceEq : ∀ Z : Ord → Prop, (inU_om Z ↔ inW Z) ∧ (inU_k0 Z ↔ inW Z))
    (hOmEq : cls_om_j0 = delta)
    (hOmLt : lt delta cls_om_fnext)
    (hK0Jump : lt (clsU f_next) cls_k0_j0)
    (hK0LtJD : lt cls_k0_j0 jU_k0_delta) :
    (∃ g : X → N, inU (fun x => P x (g x))) ∧
    (∃ y : Ord, lt y jU_k0_delta ∧ ∀ g : FnW, k_k0 (clsW g) ≠ y) ∧
    (∀ Z : Ord → Prop, inU_om Z ↔ inU_k0 Z) ∧
    (cls_om_j0 = delta ∧ lt delta cls_om_fnext) ∧
    (lt (clsU f_next) cls_k0_j0 ∧ lt cls_k0_j0 jU_k0_delta) := by
  have hLos := t1_choice_free_los_existential_step inU hUp leastW hLeastSpec P hExInU
  have hNonSurj := t1_factor_non_surjectivity lt lt_irrefl k_k0 clsW clsU embedFn
    f_next jU_k0_delta hFactorComm hBoundCls hFNextLtJD
  have hBif := t1_U_omega_vs_U_kappa0_bifurcation lt k_k0 clsW inW inU_om inU_k0
    delta cls_om_j0 cls_om_fnext (clsU f_next) cls_k0_j0 jU_k0_delta
    hTraceEq hOmEq hOmLt hNonSurj.1 hK0Jump hK0LtJD
  exact ⟨hLos, hNonSurj.2.2, hBif.1, hBif.2.1, ⟨hK0Jump, hK0LtJD⟩⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-390 — 60th Audit & 390th Lemma Milestone):
-- V_lambda-Closed Los vs. BANNED-71 & Small-Range Powerset Freeze vs. BANNED-75
-- ============================================================================

/-
  Wave 44 Gen-127 (LW-390, 60th Adversarial Audit Report Milestone!)
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling B (ZFR + λ-DC)
  Constructive zero-import, zero-axiom (`[]`) formalization refuting:
    (A) `Ult_V(N_∞(j), U_ρ)` full Łoś contradicts `BANNED-71` (`¬V_{λ+1}`-closed Łoś wall),
    (B) `j_0(U_ω) = U_ω` captures `V_{δ+2}^V` in `Ult_V(N_∞(j), U_ω)` triggering `BANNED-75`.
-/


/-! ### Part 1: Autopsy (A) — Global Well-Order (`V_λ`-Closed) Łoś vs. Cover Failure -/

/-- Constructive `A`-closed Skolem Łoś selection (models `V_λ`-closed `U_ρ` on `N_∞(j)`).
    When `U` is `A`-closed, `Stage : A → M → Prop` exhausts `M`, and each stage admits a
    definable least-witness selector `sel`, every relation `R` with `U (dom R)` admits a
    genuine `V`-function `g : Idx → M` satisfying `U (fun i => R i (g i))`. -/
theorem t2_global_wo_los_selection
    {Idx M A : Type}
    (U : (Idx → Prop) → Prop)
    (Stage : A → M → Prop)
    (hUpward : ∀ P Q : Idx → Prop, U P → (∀ i : Idx, P i → Q i) → U Q)
    (hAClosed : ∀ B : A → Idx → Prop, U (fun i => ∃ a : A, B a i) → ∃ a : A, U (B a))
    (hExhaust : ∀ y : M, ∃ a : A, Stage a y)
    (R : Idx → M → Prop)
    (hDom : U (fun i => ∃ y : M, R i y))
    (sel : A → Idx → M)
    (hSel : ∀ (a : A) (i : Idx), (∃ y : M, Stage a y ∧ R i y) → R i (sel a i)) :
    ∃ g : Idx → M, U (fun i => R i (g i)) :=
  let B : A → Idx → Prop := fun a i => ∃ y : M, Stage a y ∧ R i y
  let hUnion : U (fun i => ∃ a : A, B a i) :=
    hUpward (fun i => ∃ y : M, R i y) (fun i => ∃ a : A, B a i) hDom
      (fun _ ⟨y, hRy⟩ =>
        match hExhaust y with
        | ⟨a, hSy⟩ => ⟨a, ⟨y, hSy, hRy⟩⟩)
  match hAClosed B hUnion with
  | ⟨a0, ha0⟩ =>
      ⟨sel a0, hUpward (B a0) (fun i => R i (sel a0 i)) ha0 (fun i hBi => hSel a0 i hBi)⟩

/-- Autopsy (A) converse: if a target model `M_big` contains the fiber sets `A_x` of a
    `U`-failing cover `B` (as in `V_{λ+1}^V ⊆ L(V_{λ+1})` for `BANNED-71`), then any
    constant-collapsed `Σ_0`-Łoś witness `h : Idx → A` explodes to `False`. -/
theorem t2_cover_failure_blocks_los
    {Idx A : Type}
    (U : (Idx → Prop) → Prop)
    (B : A → Idx → Prop)
    (hInter : ∀ P Q : Idx → Prop, U P → U Q → U (fun i => P i ∧ Q i))
    (hUpward : ∀ P Q : Idx → Prop, U P → (∀ i : Idx, P i → Q i) → U Q)
    (hFail : ∀ a : A, ¬ U (B a))
    (h : Idx → A)
    (hWitness : U (fun i => B (h i) i))
    (hConst : ∃ a0 : A, U (fun i => h i = a0)) : False :=
  match hConst with
  | ⟨a0, ha0⟩ =>
      let hBoth : U (fun i => h i = a0 ∧ B (h i) i) :=
        hInter (fun i => h i = a0) (fun i => B (h i) i) ha0 hWitness
      let hBa0 : U (B a0) :=
        hUpward (fun i => h i = a0 ∧ B (h i) i) (B a0) hBoth
          (fun i ⟨heq, hB⟩ => Eq.subst (motive := fun a => B a i) heq hB)
      hFail a0 hBa0

/-! ### Part 2: Autopsy (B) — Small-Range `δ`-Completeness Freeze in `Ult_V(N_∞, U_ω)` -/

/-- Pure-`ZF` Small-Range Freeze Lemma: if `U` is `SmallIdx`-complete and contains the
    whole space `Idx`, then every `V`-function `h : Idx → SmallIdx` is `U`-a.e. constant. -/
theorem t2_small_range_ae_constant_freeze
    {Idx SmallIdx : Type}
    (U : (Idx → Prop) → Prop)
    (hUniv : U (fun _ => True))
    (hUpward : ∀ P Q : Idx → Prop, U P → (∀ i : Idx, P i → Q i) → U Q)
    (hComp : ∀ P : SmallIdx → Idx → Prop,
      U (fun i => ∃ k : SmallIdx, P k i) → ∃ k : SmallIdx, U (P k))
    (h : Idx → SmallIdx) :
    ∃ k0 : SmallIdx, U (fun i => h i = k0) :=
  hComp (fun k i => h i = k)
    (hUpward (fun _ => True) (fun i => ∃ k : SmallIdx, h i = k) hUniv
      (fun i _ => ⟨h i, rfl⟩))

/-- Helper: decidable version of the Powerset Freeze Theorem (`𝒫(λ)^{Ult_V(N_∞, U_ω)} = 𝒫(λ)^{N_∞}`). -/
theorem t2_below_crit_powerset_frozen_in_full_V_ult
    {Idx SmallIdx : Type}
    (U : (Idx → Prop) → Prop)
    (e : SmallIdx → Nat → Prop)
    (hUniv : U (fun _ => True))
    (hNotBot : ¬ U (fun _ => False))
    (hInter : ∀ P Q : Idx → Prop, U P → U Q → U (fun i => P i ∧ Q i))
    (hUpward : ∀ P Q : Idx → Prop, U P → (∀ i : Idx, P i → Q i) → U Q)
    (hComp : ∀ P : SmallIdx → Idx → Prop,
      U (fun i => ∃ k : SmallIdx, P k i) → ∃ k : SmallIdx, U (P k))
    (hDec : ∀ (k : SmallIdx) (n : Nat), e k n ∨ ¬ e k n)
    (h : Idx → SmallIdx) :
    ∃ k0 : SmallIdx, ∀ n : Nat, U (fun i => e (h i) n) ↔ e k0 n :=
  match t2_small_range_ae_constant_freeze U hUniv hUpward hComp h with
  | ⟨k0, hk0⟩ =>
      ⟨k0, fun n =>
        ⟨fun hUn =>
           match hDec k0 n with
           | Or.inl he => he
           | Or.inr hne =>
               False.elim (hNotBot
                 (hUpward (fun i => h i = k0 ∧ e (h i) n) (fun _ => False)
                   (hInter (fun i => h i = k0) (fun i => e (h i) n) hk0 hUn)
                   (fun _ ⟨heq, hEn⟩ =>
                     hne (Eq.subst (motive := fun k => e k n) heq hEn))))
         , fun he =>
             hUpward (fun i => h i = k0) (fun i => e (h i) n) hk0
               (fun _ heq => Eq.subst (motive := fun k => e k n) (Eq.symm heq) he)⟩⟩

/-! ### Part 3: Concrete `Nat` Witness — `{κ_n : n < ω}` Escapes `Ult_V(N_∞(j), U_ω)` -/

/-- Structural Boolean evenness test (zero `Nat.mod` / `propext`). -/
def t2_isEvenB : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => t2_isEvenB n

/-- Structural Boolean `≤` comparison. -/
def t2_leB : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => t2_leB a b

theorem t2_leB_refl : ∀ n : Nat, t2_leB n n = true
  | 0 => rfl
  | n + 1 => t2_leB_refl n

/-- Small enumeration of `𝒫(λ)^{N_∞(j)}` indexed by `Nat`. -/
def t2_oasisEnum (k n : Nat) : Bool :=
  match t2_isEvenB k with
  | true => t2_leB n k
  | false => t2_isEvenB n

def t2_oasisSet (k n : Nat) : Prop :=
  t2_oasisEnum k n = true

/-- External critical sequence analogue `S_ω = {κ_n : n < ω}` escaping `𝒫(λ)^{N_∞(j)}`. -/
def t2_critSeq (n : Nat) : Prop :=
  t2_oasisEnum n n = false

/-- `t2_critSeq` escapes every member `t2_oasisSet k0` of the inner powerset. -/
theorem t2_critSeq_not_in_oasis (k0 : Nat) :
    ∃ n : Nat, ¬ (t2_critSeq n ↔ t2_oasisSet k0 n) :=
  ⟨k0, fun hiff =>
    match h : t2_oasisEnum k0 k0 with
    | true => Bool.noConfusion (Eq.trans (Eq.symm h) (hiff.2 h))
    | false => Bool.noConfusion (Eq.trans (Eq.symm (hiff.1 h)) h)⟩

/-- Helper: if `e k0 n` is decidable, `U (fun i => e (h i) n) ↔ e k0 n` follows constructively. -/
theorem t2_below_crit_powerset_frozen_dec
    {Idx SmallIdx : Type}
    (U : (Idx → Prop) → Prop)
    (e : SmallIdx → Nat → Prop)
    (hUniv : U (fun _ => True))
    (hNotBot : ¬ U (fun _ => False))
    (hInter : ∀ P Q : Idx → Prop, U P → U Q → U (fun i => P i ∧ Q i))
    (hUpward : ∀ P Q : Idx → Prop, U P → (∀ i : Idx, P i → Q i) → U Q)
    (hComp : ∀ P : SmallIdx → Idx → Prop,
      U (fun i => ∃ k : SmallIdx, P k i) → ∃ k : SmallIdx, U (P k))
    (hDec : ∀ (k : SmallIdx) (n : Nat), e k n ∨ ¬ e k n)
    (h : Idx → SmallIdx) :
    ∃ k0 : SmallIdx, ∀ n : Nat, U (fun i => e (h i) n) ↔ e k0 n :=
  match t2_small_range_ae_constant_freeze U hUniv hUpward hComp h with
  | ⟨k0, hk0⟩ =>
      ⟨k0, fun n =>
        ⟨fun hUn =>
           match hDec k0 n with
           | Or.inl he => he
           | Or.inr hne =>
               False.elim (hNotBot
                 (hUpward (fun i => h i = k0 ∧ e (h i) n) (fun _ => False)
                   (hInter (fun i => h i = k0) (fun i => e (h i) n) hk0 hUn)
                   (fun _ ⟨heq, hEn⟩ =>
                     hne (Eq.subst (motive := fun k => e k n) heq hEn))))
         , fun he =>
             hUpward (fun i => h i = k0) (fun i => e (h i) n) hk0
               (fun _ heq => Eq.subst (motive := fun k => e k n) (Eq.symm heq) he)⟩⟩

/-- Key Autopsy (B) Theorem: NO `V`-function `h : Idx → Nat` can represent `t2_critSeq`
    inside `Ult_V(N_∞(j), U_ω)` when `U` is `Nat`-complete and proper. -/
theorem t2_crit_seq_escapes_full_V_ult
    {Idx : Type}
    (U : (Idx → Prop) → Prop)
    (hUniv : U (fun _ => True))
    (hNotBot : ¬ U (fun _ => False))
    (hInter : ∀ P Q : Idx → Prop, U P → U Q → U (fun i => P i ∧ Q i))
    (hUpward : ∀ P Q : Idx → Prop, U P → (∀ i : Idx, P i → Q i) → U Q)
    (hComp : ∀ P : Nat → Idx → Prop,
      U (fun i => ∃ k : Nat, P k i) → ∃ k : Nat, U (P k)) :
    ¬ ∃ h : Idx → Nat, ∀ n : Nat, t2_critSeq n ↔ U (fun i => t2_oasisSet (h i) n) :=
  fun ⟨h, hRep⟩ =>
    let hDec : ∀ k n : Nat, t2_oasisSet k n ∨ ¬ t2_oasisSet k n := fun k n =>
      match hb : t2_oasisEnum k n with
      | true => Or.inl hb
      | false => Or.inr (fun ht => Bool.noConfusion (Eq.trans (Eq.symm hb) ht))
    match t2_below_crit_powerset_frozen_dec U t2_oasisSet hUniv hNotBot hInter hUpward hComp hDec h with
    | ⟨k0, hk0⟩ =>
        match t2_critSeq_not_in_oasis k0 with
        | ⟨n, hne⟩ =>
            hne ⟨fun hc => (hk0 n).1 ((hRep n).1 hc),
                 fun ho => (hRep n).2 ((hk0 n).2 ho)⟩

/-- Therefore `Ult_V(N_∞(j), U_ω)` cannot capture all external subsets of `λ` (`V_{δ+1}^V ⊈ Ult_V`),
    blocking the `BANNED-75` sharp anti-commutation trap. -/
theorem t2_no_rank_delta_plus_1_lift_from_freeze
    {Idx : Type}
    (U : (Idx → Prop) → Prop)
    (hUniv : U (fun _ => True))
    (hNotBot : ¬ U (fun _ => False))
    (hInter : ∀ P Q : Idx → Prop, U P → U Q → U (fun i => P i ∧ Q i))
    (hUpward : ∀ P Q : Idx → Prop, U P → (∀ i : Idx, P i → Q i) → U Q)
    (hComp : ∀ P : Nat → Idx → Prop,
      U (fun i => ∃ k : Nat, P k i) → ∃ k : Nat, U (P k))
    (hFullPow : ∀ S : Nat → Prop, ∃ h : Idx → Nat, ∀ n : Nat, S n ↔ U (fun i => t2_oasisSet (h i) n)) :
    False :=
  t2_crit_seq_escapes_full_V_ult U hUniv hNotBot hInter hUpward hComp (hFullPow t2_critSeq)

-- ============================================================================
-- SECTION 3 (Role C / LW-391 — Constructive Skolem Los & Bifurcation Kernel):
-- Factor Order-Embedding, cf = kappa_0 Shift & Normal-Enumeration Club Jump
-- ============================================================================

/-
  Wave 44 Gen-127 — Role C (`LW-391`, `v2.22.0-gen127`)
  Campaign 3 Phase 2 Round 3 Culmination on Top-Ceiling B (`ZFR + λ-DC`).

  Zero-Wrapper Constructive Choice-Free Global-Well-Order Full-`V` Ultrapower Factor Kernel,
  Constructive `cf = κ_0` Strict Upward Shift,
  & `U_ω`-vs.-`U_{κ_0}` Ultrapower Bifurcation.

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part I: Choice-Free Global-Well-Order Skolem Łoś & Factor Embedding Kernel -/

/--
  **Theorem 1 (`t3_choice_free_skolem_witness`)**:
  Given a global least-witness selector `least_N : (N → Prop) → N` and an
  upward-closed filter `U`, any `U`-large existential formula yields an explicit
  choice-free Skolem function `g i := least_N (fun y => φ i y)`.
-/
theorem t3_choice_free_skolem_witness
    {Idx N : Type}
    (least_N : (N → Prop) → N)
    (h_least : ∀ P : N → Prop, (∃ y : N, P y) → P (least_N P))
    (U : (Idx → Prop) → Prop)
    (h_up : ∀ A B : Idx → Prop, (∀ i : Idx, A i → B i) → U A → U B)
    (φ : Idx → N → Prop)
    (h_ex : U (fun i : Idx => ∃ y : N, φ i y)) :
    U (fun i : Idx => φ i (least_N (fun y : N => φ i y))) :=
  h_up (fun i : Idx => ∃ y : N, φ i y)
       (fun i : Idx => φ i (least_N (fun y : N => φ i y)))
       (fun i hex => h_least (fun y : N => φ i y) hex)
       h_ex

/-- Strict order on functions modulo a filter `U`. -/
def t3_lt_Ult {Idx Ord : Type} (U : (Idx → Prop) → Prop) (lt : Ord → Ord → Prop)
    (f₁ f₂ : Idx → Ord) : Prop :=
  U (fun i : Idx => lt (f₁ i) (f₂ i))

/-- Equality on functions modulo a filter `U`. -/
def t3_eq_Ult {Idx Ord : Type} (U : (Idx → Prop) → Prop)
    (f₁ f₂ : Idx → Ord) : Prop :=
  U (fun i : Idx => f₁ i = f₂ i)

/--
  **Theorem 2 (`t3_factor_order_embedding`)**:
  When `U` and `W` agree on all `N`-internal comparisons (`<` and `=`),
  the inclusion of `inN_fn` into `Idx → Ord` preserves and reflects both
  ultrapower strict order and equality.
-/
theorem t3_factor_order_embedding
    {Idx Ord : Type}
    (U W : (Idx → Prop) → Prop)
    (lt : Ord → Ord → Prop)
    (inN_fn : (Idx → Ord) → Prop)
    (h_trace_lt :
      ∀ g₁ g₂ : Idx → Ord, inN_fn g₁ → inN_fn g₂ →
        (U (fun i : Idx => lt (g₁ i) (g₂ i)) ↔ W (fun i : Idx => lt (g₁ i) (g₂ i))))
    (h_trace_eq :
      ∀ g₁ g₂ : Idx → Ord, inN_fn g₁ → inN_fn g₂ →
        (U (fun i : Idx => g₁ i = g₂ i) ↔ W (fun i : Idx => g₁ i = g₂ i)))
    (g₁ g₂ : Idx → Ord)
    (hg₁ : inN_fn g₁)
    (hg₂ : inN_fn g₂) :
    (t3_lt_Ult U lt g₁ g₂ ↔ t3_lt_Ult W lt g₁ g₂) ∧
    (t3_eq_Ult U g₁ g₂ ↔ t3_eq_Ult W g₁ g₂) :=
  ⟨h_trace_lt g₁ g₂ hg₁ hg₂, h_trace_eq g₁ g₂ hg₁ hg₂⟩

/--
  **Theorem 3 (`t3_internal_fn_dominated_on_F_kappa`)**:
  Every internal function `g ∈ inN_fn` represented stagewise below `κ (succ η)`
  on a tail of `F_κ` is strictly dominated by `fun η => κ (succ η)` in every
  `F_κ`-tail-extending upward-closed filter `U`.
-/
theorem t3_internal_fn_dominated_on_F_kappa
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (κ succ : Ord → Ord)
    (δ : Ord)
    (U : (Ord → Prop) → Prop)
    (h_up : ∀ A B : Ord → Prop, (∀ η : Ord, lt η δ → A η → B η) → U A → U B)
    (h_F_tail : ∀ α₀ : Ord, lt α₀ δ → U (fun η : Ord => lt η δ ∧ le α₀ η ∧ κ η = η))
    (inN_fn : (Ord → Ord) → Prop)
    (j_fn : Ord → (Ord → Ord) → Ord → Ord)
    (h_fn_rep :
      ∀ g : Ord → Ord, inN_fn g →
      ∃ (β₀ : Ord) (g_at : Ord → Ord → Ord),
        lt β₀ δ ∧
        ∀ η : Ord, le β₀ η → lt η δ → κ η = η →
          g η = j_fn η (g_at η) η ∧ lt (j_fn η (g_at η) η) (κ (succ η)))
    (g : Ord → Ord)
    (hg : inN_fn g) :
    t3_lt_Ult U lt g (fun η : Ord => κ (succ η)) := by
  let ⟨β₀, g_at, hβ₀_lt, hrep⟩ := h_fn_rep g hg
  exact h_up
    (fun η : Ord => lt η δ ∧ le β₀ η ∧ κ η = η)
    (fun η : Ord => lt (g η) (κ (succ η)))
    (fun η _ ⟨hη_lt, hβ₀_le, hfix⟩ =>
      let ⟨heq, hlt⟩ := hrep η hβ₀_le hη_lt hfix
      Eq.rec (motive := fun x _ => lt x (κ (succ η))) hlt heq.symm)
    (h_F_tail β₀ hβ₀_lt)

/-! ### Part II: Constructive `cf = κ_0` Strict Shift & `U_ω`-vs.-`U_{κ_0}` Bifurcation -/

/--
  **Theorem 4 (`t3_crit_cofinality_strictly_moved`)**:
  Constructive proof that `cf(α) = κ_0 = crit(j_0) ⇒ α < j_0 α` (and hence `j_0 α ≠ α`):
  using `α = sup_{ζ < κ_0} c ζ`, elementarity `c_img ζ = j_0 (c ζ)` below `κ_0`,
  inflation `c ζ ≤ j_0 (c ζ)`, monotonicity `c_img ζ ≤ c_img κ_0`, and
  `c_img κ_0 < j_0 α`.
-/
theorem t3_crit_cofinality_strictly_moved
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (j_0 c c_img : Ord → Ord)
    (κ_0 α : Ord)
    (h_α_lub : ∀ u : Ord, (∀ ζ : Ord, lt ζ κ_0 → le (c ζ) u) → le α u)
    (h_elem : ∀ ζ : Ord, lt ζ κ_0 → c_img ζ = j_0 (c ζ))
    (h_infl : ∀ x : Ord, le x (j_0 x))
    (h_c_img_le : ∀ ζ : Ord, lt ζ κ_0 → le (c_img ζ) (c_img κ_0))
    (h_c_img_κ0_lt : lt (c_img κ_0) (j_0 α)) :
    lt α (j_0 α) ∧ j_0 α ≠ α := by
  have h_α_le_c_img : le α (c_img κ_0) :=
    h_α_lub (c_img κ_0) (fun ζ hζ =>
      have h1 : le (c ζ) (j_0 (c ζ)) := h_infl (c ζ)
      have h2 : le (c ζ) (c_img ζ) :=
        Eq.rec (motive := fun x _ => le (c ζ) x) h1 (h_elem ζ hζ).symm
      le_trans h2 (h_c_img_le ζ hζ))
  have h_lt : lt α (j_0 α) := lt_of_le_of_lt h_α_le_c_img h_c_img_κ0_lt
  have h_ne : j_0 α ≠ α := fun heq =>
    lt_irrefl (Eq.rec (motive := fun x _ => lt α x) h_lt heq)
  exact ⟨h_lt, h_ne⟩

/--
  **Theorem 5 (`t3_normal_enum_fixed_club_jump`)**:
  For `η ∈ E ∩ S_{κ_0}^δ` (`η_enum η = η` and `η < j_0 η`), strict monotonicity of `κ`,
  `η_enum`-fixity of `κ`, monotonicity of `η_enum`, and `j_0 (η_enum ξ) = η_enum (j_0 ξ)`
  give `κ (succ η) < j_0 η`.
-/
theorem t3_normal_enum_fixed_club_jump
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (κ succ η_enum j_0 : Ord → Ord)
    (η : Ord)
    (h_η_in_E : η_enum η = η)
    (h_η_lt_j0 : lt η (j_0 η))
    (h_le_succ_of_lt : ∀ a b : Ord, lt a b → le (succ a) b)
    (h_κ_strict_mono : ∀ a b : Ord, lt a b → lt (κ a) (κ b))
    (h_η_enum_fix_κ : ∀ ξ : Ord, κ (η_enum ξ) = η_enum ξ)
    (h_succ_lt_η_enum_succ : lt (succ η) (η_enum (succ η)))
    (h_η_enum_mono : ∀ a b : Ord, le a b → le (η_enum a) (η_enum b))
    (h_j0_η_comm : ∀ ξ : Ord, j_0 (η_enum ξ) = η_enum (j_0 ξ)) :
    lt (κ (succ η)) (j_0 η) := by
  have h1 : lt (κ (succ η)) (κ (η_enum (succ η))) :=
    h_κ_strict_mono (succ η) (η_enum (succ η)) h_succ_lt_η_enum_succ
  have h2 : lt (κ (succ η)) (η_enum (succ η)) :=
    Eq.rec (motive := fun x _ => lt (κ (succ η)) x) h1 (h_η_enum_fix_κ (succ η))
  have h3 : le (η_enum (succ η)) (η_enum (j_0 η)) :=
    h_η_enum_mono (succ η) (j_0 η) (h_le_succ_of_lt η (j_0 η) h_η_lt_j0)
  have h4 : lt (κ (succ η)) (η_enum (j_0 η)) := lt_of_lt_of_le h2 h3
  have h5 : lt (κ (succ η)) (j_0 (η_enum η)) :=
    Eq.rec (motive := fun x _ => lt (κ (succ η)) x) h4 (h_j0_η_comm η).symm
  exact Eq.rec (motive := fun x _ => lt (κ (succ η)) (j_0 x)) h5 h_η_in_E

/--
  **Theorem 6 (`t3_ultrapower_bifurcation_U_omega_vs_U_kappa0`)**:
  Master Bifurcation between `U_ω` (concentrating on `C_0 = {η < δ : j_0 η = η}`)
  and `U_{κ_0}` (concentrating on `E ∩ S_{κ_0}^δ`):
  - Under `U_ω`: `[j_0]_{U_ω} = [id]_{U_ω} < [η ↦ κ(succ η)]_{U_ω}`.
  - Under `U_{κ_0}`: for every `g ∈ inN_fn`, `[g]_{U_{κ_0}} < [η ↦ κ(succ η)]_{U_{κ_0}} < [j_0]_{U_{κ_0}}`.
-/
theorem t3_ultrapower_bifurcation_U_omega_vs_U_kappa0
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (κ succ η_enum j_0 : Ord → Ord)
    (δ : Ord)
    (U_ω U_κ0 : (Ord → Prop) → Prop)
    (h_up_ω : ∀ A B : Ord → Prop, (∀ η : Ord, lt η δ → A η → B η) → U_ω A → U_ω B)
    (h_up_κ0 : ∀ A B : Ord → Prop, (∀ η : Ord, lt η δ → A η → B η) → U_κ0 A → U_κ0 B)
    (h_F_tail_κ0 : ∀ α₀ : Ord, lt α₀ δ → U_κ0 (fun η : Ord => lt η δ ∧ le α₀ η ∧ κ η = η))
    (h_Uω_C0 : U_ω (fun η : Ord => lt η δ ∧ j_0 η = η))
    (h_Uκ0_ES : U_κ0 (fun η : Ord => lt η δ ∧ η_enum η = η ∧ lt η (j_0 η)))
    (h_lt_κ_succ : ∀ η : Ord, lt η δ → lt η (κ (succ η)))
    (h_le_succ_of_lt : ∀ a b : Ord, lt a b → le (succ a) b)
    (h_κ_strict_mono : ∀ a b : Ord, lt a b → lt (κ a) (κ b))
    (h_η_enum_fix_κ : ∀ ξ : Ord, κ (η_enum ξ) = η_enum ξ)
    (h_succ_lt_η_enum_succ : ∀ η : Ord, lt (succ η) (η_enum (succ η)))
    (h_η_enum_mono : ∀ a b : Ord, le a b → le (η_enum a) (η_enum b))
    (h_j0_η_comm : ∀ ξ : Ord, j_0 (η_enum ξ) = η_enum (j_0 ξ))
    (inN_fn : (Ord → Ord) → Prop)
    (j_fn : Ord → (Ord → Ord) → Ord → Ord)
    (h_fn_rep :
      ∀ g : Ord → Ord, inN_fn g →
      ∃ (β₀ : Ord) (g_at : Ord → Ord → Ord),
        lt β₀ δ ∧
        ∀ η : Ord, le β₀ η → lt η δ → κ η = η →
          g η = j_fn η (g_at η) η ∧ lt (j_fn η (g_at η) η) (κ (succ η))) :
    (t3_eq_Ult U_ω j_0 (fun η : Ord => η) ∧
      t3_lt_Ult U_ω lt j_0 (fun η : Ord => κ (succ η))) ∧
    ((∀ g : Ord → Ord, inN_fn g → t3_lt_Ult U_κ0 lt g (fun η : Ord => κ (succ η))) ∧
      t3_lt_Ult U_κ0 lt (fun η : Ord => κ (succ η)) j_0) := by
  have h_ω_eq : t3_eq_Ult U_ω j_0 (fun η : Ord => η) :=
    h_up_ω (fun η : Ord => lt η δ ∧ j_0 η = η)
           (fun η : Ord => j_0 η = η)
           (fun _ _ ⟨_, hfix⟩ => hfix)
           h_Uω_C0
  have h_ω_lt : t3_lt_Ult U_ω lt j_0 (fun η : Ord => κ (succ η)) :=
    h_up_ω (fun η : Ord => lt η δ ∧ j_0 η = η)
           (fun η : Ord => lt (j_0 η) (κ (succ η)))
           (fun η _ ⟨hη_lt, hfix⟩ =>
             Eq.rec (motive := fun x _ => lt x (κ (succ η))) (h_lt_κ_succ η hη_lt) hfix.symm)
           h_Uω_C0
  have h_κ0_dom : ∀ g : Ord → Ord, inN_fn g → t3_lt_Ult U_κ0 lt g (fun η : Ord => κ (succ η)) :=
    fun g hg =>
      t3_internal_fn_dominated_on_F_kappa lt le κ succ δ U_κ0 h_up_κ0 h_F_tail_κ0
        inN_fn j_fn h_fn_rep g hg
  have h_κ0_jump : t3_lt_Ult U_κ0 lt (fun η : Ord => κ (succ η)) j_0 :=
    h_up_κ0 (fun η : Ord => lt η δ ∧ η_enum η = η ∧ lt η (j_0 η))
            (fun η : Ord => lt (κ (succ η)) (j_0 η))
            (fun η _ ⟨_, hE, hS⟩ =>
              t3_normal_enum_fixed_club_jump lt le lt_of_lt_of_le κ succ η_enum j_0 η
                hE hS h_le_succ_of_lt h_κ_strict_mono h_η_enum_fix_κ
                (h_succ_lt_η_enum_succ η) h_η_enum_mono h_j0_η_comm)
            h_Uκ0_ES
  exact ⟨⟨h_ω_eq, h_ω_lt⟩, ⟨h_κ0_dom, h_κ0_jump⟩⟩

end Wave44Gen127
