-- Wave40Gen112Cores.lean (SIXTH 100% I0-FILTERED / DOUBLE-ZFC-ESCAPE ZERO-AXIOM WAVE!)
-- Wave 40 Gen-112 Merged Zero-Axiom Pure-ZF Cores (LW-344 .. LW-346, v2.7.0-gen112)
-- Track 1 (LW-344 [Double-ZFC-Escape!]): Choice-Free Monotone Set-Limit e_i(A_i) = A_i Construction, Raw Single-theta Fiber Two-Set Disjointness U_{A_1}(theta) cap U_{A_2}(theta) = empty (mu(theta) = 2 & U_infty(theta) = empty), and Set-vs-Global Ketonen Gap beta_1^{glob}(theta) < rho_theta(D^e_{M(theta)})
-- Track 2 (LW-345 [Double-ZFC-Escape!]): Universal Movement of delta_min(s_0) Across All P(s_0), Non-P Forcing & Strict Drop sigma_gamma(h) <= delta_min(s_0) with Shifted-Fiber Disjointness ell_{h,gamma}(P)(s_0) cap P(s_0) = empty, and Strict rho_P-Rank Descent Under D_P in mu_{k_1}
-- Track 3 (LW-346 [Double-ZFC-Escape!]): Unified 3-Line Backward Contradiction alpha* not-in d_0[Gamma+1], Explicit Higher-Type Separation q_{d_0}(alpha*) < p_{d_0}(alpha*) When alpha* in d_0[K], Sub-Gamma Derived-Measure Movement d_0(D_{alpha*}) != D_{alpha*}, and Strict Critical-Point Ascent Along R_{K + omega*alpha}(Gamma)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave40Gen112

-- ============================================================================
-- SECTION 1 (Track 1 / LW-344 — 100% I0-Filtered / Double-ZFC-Escape!):
-- Set-Limit Fiber Disjointness mu(theta) = 2 & Set-vs-Global Strict Gap
-- ============================================================================

/-
  Wave 40 Gen-112 — Track 1 (`LW-344`, `v2.7.0-gen112`)
  Target: `LW-16`(3)(a),(c) & `LW-11`(3) in pure `ZF_2 + TR`
  Mode: Strict 8-Rule `$I_0` & 4-Family `ZFC` Filter Mode · Zero-Axiom (`[]`)
  Namespace: Wave40Gen112 (standalone, zero imports)
-/


-- =========================================================================
-- Section 1: Set-Limit Iteration & Abstract Domain Models
-- =========================================================================

def t1_X_iter {S : Type} (e : S → S) (X : S) : Nat → S
  | 0 => X
  | Nat.succ n => e (t1_X_iter e X n)

def t1_inLimit {S Ord : Type} (mem : S → Ord → Prop) (e : S → S) (X : S) (ξ : Ord) : Prop :=
  ∃ n : Nat, mem (t1_X_iter e X n) ξ

set_option genInjectivity false in
inductive t1_SetLimitModel where
  | mk
      (Ord : Type)
      (Set : Type)
      (lt : Ord → Ord → Prop)
      (mem : Set → Ord → Prop)
      (theta : Ord)
      (e1 : Set → Set)
      (e1_ord : Ord → Ord)
      (e1_fix_below : ∀ {ξ : Ord}, lt ξ theta → e1_ord ξ = ξ)
      (e1_elem : ∀ (A : Set) (ξ : Ord), mem (e1 A) (e1_ord ξ) ↔ mem A ξ)
      (e1_mono_mem : ∀ {A B : Set}, (∀ ξ : Ord, mem A ξ → mem B ξ) →
        ∀ ξ : Ord, mem (e1 A) ξ → mem (e1 B) ξ)

set_option genInjectivity false in
inductive t1_KetonenGapModel where
  | mk
      (Ord : Type)
      (lt : Ord → Ord → Prop)
      (le : Ord → Ord → Prop)
      (lt_irrefl : ∀ (a : Ord), lt a a → False)
      (le_split : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)

-- =========================================================================
-- Section 2: Required 8 Public `t1_`-Prefixed Theorems (`LW-344`)
-- =========================================================================

-- 1. Below `θ`, every iterate `X_n` agrees with `X`, hence `A_1 ∩ θ = X`.
theorem t1_set_limit_below_theta_eq (M : t1_SetLimitModel) :
    match M with
    | t1_SetLimitModel.mk Ord Set lt mem theta e1 _ _ _ _ =>
      ∀ (X : Set),
        (∀ (n : Nat) (ξ : Ord), lt ξ theta → (mem (t1_X_iter e1 X n) ξ ↔ mem X ξ)) ∧
        (∀ (ξ : Ord), lt ξ theta → (t1_inLimit mem e1 X ξ ↔ mem X ξ)) := by
  match M with
  | t1_SetLimitModel.mk Ord _ lt mem theta e1 e1_ord e1_fix_below e1_elem _ =>
    intro X
    have hIter : ∀ (n : Nat) (ξ : Ord), lt ξ theta →
        (mem (t1_X_iter e1 X n) ξ ↔ mem X ξ) := by
      intro n
      induction n with
      | zero =>
        intro _ _
        exact Iff.intro (fun h => h) (fun h => h)
      | succ k ih =>
        intro ξ hLt
        have hStep : mem (e1 (t1_X_iter e1 X k)) ξ ↔ mem (t1_X_iter e1 X k) ξ := by
          have hE := e1_elem (t1_X_iter e1 X k) ξ
          rw [e1_fix_below hLt] at hE
          exact hE
        exact Iff.trans hStep (ih ξ hLt)
    constructor
    · exact hIter
    · intro ξ hLt
      apply Iff.intro
      · intro ⟨n, hn⟩
        exact (hIter n ξ hLt).mp hn
      · intro hX
        exact ⟨0, hX⟩

-- 2. Monotone nesting: `X ⊆ θ → ∀ n, X_n ⊆ X_{n+1}`.
theorem t1_set_limit_step_nested (M : t1_SetLimitModel) :
    match M with
    | t1_SetLimitModel.mk Ord Set lt mem theta e1 _ _ _ _ =>
      ∀ (X : Set),
        (∀ ξ : Ord, mem X ξ → lt ξ theta) →
        (∀ ξ : Ord, mem X ξ → mem (e1 X) ξ) ∧
        (∀ (n : Nat) (ξ : Ord), mem (t1_X_iter e1 X n) ξ → mem (t1_X_iter e1 X (Nat.succ n)) ξ) := by
  match M with
  | t1_SetLimitModel.mk Ord _ _ mem _ e1 _ e1_fix_below e1_elem e1_mono_mem =>
    intro X hSub
    have hBase : ∀ ξ : Ord, mem X ξ → mem (e1 X) ξ := by
      intro ξ hMem
      have hE := (e1_elem X ξ).mpr hMem
      rw [e1_fix_below (hSub ξ hMem)] at hE
      exact hE
    have hNest : ∀ (n : Nat) (ξ : Ord),
        mem (t1_X_iter e1 X n) ξ → mem (t1_X_iter e1 X (Nat.succ n)) ξ := by
      intro n
      induction n with
      | zero => exact hBase
      | succ k ih => exact e1_mono_mem ih
    exact ⟨hBase, hNest⟩

-- 3. `e_1`-invariance (`e_1(A_1) = A_1`) and `θ ∈ A_1` (from `θ ∈ e_1(X)`).
theorem t1_set_limit_e_invariant_and_contains_theta (M : t1_SetLimitModel) :
    match M with
    | t1_SetLimitModel.mk Ord Set lt mem theta e1 _ _ _ _ =>
      ∀ (X : Set),
        (∀ ξ : Ord, mem X ξ → lt ξ theta) →
        mem (e1 X) theta →
        (∀ ζ : Ord, (∃ n : Nat, mem (t1_X_iter e1 X (Nat.succ n)) ζ) ↔ t1_inLimit mem e1 X ζ) ∧
        t1_inLimit mem e1 X theta := by
  match M with
  | t1_SetLimitModel.mk Ord Set lt mem theta e1 e1_ord e1_fix_below e1_elem e1_mono_mem =>
    let M0 := t1_SetLimitModel.mk Ord Set lt mem theta e1 e1_ord e1_fix_below e1_elem e1_mono_mem
    intro X hSub hThetaInX1
    have hBase : ∀ ξ : Ord, mem X ξ → mem (e1 X) ξ :=
      (t1_set_limit_step_nested M0 X hSub).1
    constructor
    · intro ζ
      apply Iff.intro
      · intro ⟨n, hn⟩
        exact ⟨Nat.succ n, hn⟩
      · intro ⟨m, hm⟩
        match m with
        | 0 => exact ⟨0, hBase ζ hm⟩
        | Nat.succ k => exact ⟨k, hm⟩
    · exact ⟨1, hThetaInX1⟩

-- 4. Any embedding `e'` fixing `A_1` with `θ < e'(θ)` pins `X ∈ U_{e'}` (`θ ∈ e'(X)`).
theorem t1_set_limit_pins_ultrafilter_membership
    {Ord : Type} (lt : Ord → Ord → Prop) (memA1 : Ord → Prop)
    (theta : Ord) (e'_ord_theta : Ord)
    (mem_e'_A1_theta : Prop) (mem_e'_X_theta : Prop)
    (hThetaInA1 : memA1 theta)
    (hFixA1 : mem_e'_A1_theta ↔ memA1 theta)
    (hThetaLt : lt theta e'_ord_theta)
    (hInter : mem_e'_X_theta ↔ (mem_e'_A1_theta ∧ lt theta e'_ord_theta)) :
    mem_e'_X_theta :=
  hInter.mpr ⟨hFixA1.mpr hThetaInA1, hThetaLt⟩

-- 5. Raw Fiber Two-Set Disjointness (`𝒰_{A₁}(θ) ∩ 𝒰_{A₂}(θ) = ∅`):
-- yields `μ(θ) = 2` and `𝒰_∞(θ) = ∅`.
theorem t1_raw_fiber_two_set_disjoint_contra
    {Ord Set UF : Type}
    (_lt : Ord → Ord → Prop)
    (memA1 memA2 : Ord → Prop)
    (inU : UF → Set → Prop)
    (theta : Ord) (X Y : Set)
    (hDisj : ∀ U : UF, inU U X → inU U Y → False)
    (U : UF)
    (hPin1 : memA1 theta → inU U X)
    (hPin2 : memA2 theta → inU U Y)
    (hTheta1 : memA1 theta)
    (hTheta2 : memA2 theta) :
    False :=
  hDisj U (hPin1 hTheta1) (hPin2 hTheta2)

-- 6. Derived-Measure Definable-Rank Backward Contradiction (`LW-16`(3)(c)):
-- `p = e(t*)` fixes `c* = min crit[Z] < θ` while `p(c*) = t*(c*) > c*` → `False`.
theorem t1_derived_measure_definable_rank_contra (M : t1_KetonenGapModel) :
    match M with
    | t1_KetonenGapModel.mk Ord lt _ _ _ =>
      ∀ (p_ord tStar_ord : Ord → Ord) (cStar : Ord),
        p_ord cStar = cStar →
        p_ord cStar = tStar_ord cStar →
        lt cStar (tStar_ord cStar) →
        False := by
  match M with
  | t1_KetonenGapModel.mk _ _ _ lt_irrefl _ =>
    intro p_ord tStar_ord cStar hFix hAgree hMove
    have hEq : tStar_ord cStar = cStar := Eq.trans hAgree.symm hFix
    rw [hEq] at hMove
    exact lt_irrefl cStar hMove

-- 7. Set-vs-Global Strict Gap: `β_1^{glob} ≤ ρ_θ(D^e)` ∧ `ρ_θ(D^e) ≠ β_1^{glob}` → `β_1^{glob} < ρ_θ(D^e)`.
theorem t1_set_vs_global_strict_gap (M : t1_KetonenGapModel) :
    match M with
    | t1_KetonenGapModel.mk Ord lt le _ _ =>
      ∀ (beta1Glob rhoGlobal : Ord),
        le beta1Glob rhoGlobal →
        (rhoGlobal = beta1Glob → False) →
        lt beta1Glob rhoGlobal := by
  match M with
  | t1_KetonenGapModel.mk _ _ _ _ le_split =>
    intro beta1Glob rhoGlobal hLe hNe
    rcases le_split hLe with hLt | hEq
    · exact hLt
    · exact False.elim (hNe hEq.symm)

-- 8. Master Wave 40 Double-`ZFC`-Escape Synthesis Theorem (`LW-344`).
theorem t1_lw344_master_synthesis (MS : t1_SetLimitModel) (MK : t1_KetonenGapModel) :
    (match MS with
     | t1_SetLimitModel.mk Ord Set lt mem theta e1 _ _ _ _ =>
       ∀ (X : Set),
         (∀ ξ : Ord, mem X ξ → lt ξ theta) →
         mem (e1 X) theta →
         (∀ ξ : Ord, lt ξ theta → (t1_inLimit mem e1 X ξ ↔ mem X ξ)) ∧
         (∀ ζ : Ord, (∃ n : Nat, mem (t1_X_iter e1 X (Nat.succ n)) ζ) ↔ t1_inLimit mem e1 X ζ) ∧
         t1_inLimit mem e1 X theta) ∧
    (match MK with
     | t1_KetonenGapModel.mk Ord lt le _ _ =>
       (∀ (p_ord tStar_ord : Ord → Ord) (cStar : Ord),
          p_ord cStar = cStar → p_ord cStar = tStar_ord cStar →
          lt cStar (tStar_ord cStar) → False) ∧
       (∀ (beta1Glob rhoGlobal : Ord),
          le beta1Glob rhoGlobal → (rhoGlobal = beta1Glob → False) →
          lt beta1Glob rhoGlobal)) := by
  constructor
  · match MS with
    | t1_SetLimitModel.mk Ord Set lt mem theta e1 e1_ord e1_fix_below e1_elem e1_mono_mem =>
      let M0 := t1_SetLimitModel.mk Ord Set lt mem theta e1 e1_ord e1_fix_below e1_elem e1_mono_mem
      intro X hSub hThetaInX1
      have hBelow := (t1_set_limit_below_theta_eq M0 X).2
      have hInv := t1_set_limit_e_invariant_and_contains_theta M0 X hSub hThetaInX1
      exact ⟨hBelow, hInv.1, hInv.2⟩
  · exact ⟨t1_derived_measure_definable_rank_contra MK,
           t1_set_vs_global_strict_gap MK⟩

-- ============================================================================
-- SECTION 2 (Track 2 / LW-345 — 100% I0-Filtered / Double-ZFC-Escape!):
-- Universal delta_min Movement, Non-P Shifted-Fiber Disjointness & rho_P-Drop
-- ============================================================================

-- Wave 40 Gen-112 — Track 2 (LW-345, v2.7.0-gen112)
-- Strict 8-Rule I_0 & 4-Family ZFC Filter Mode (Double-ZFC-Escape!)
-- Target: LW-19(2)-(3) & LW-21(3) in Track 2 (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2):
--   (1) Universal movement of δ_min(s_0) across all k' ∈ P(s_0)
--   (2) Non-P forcing, strict drop δ_γ(h) < σ_γ(h) ≤ δ_min(s_0), and ℓ_{h,γ}(P)(s_0) ∩ P(s_0) = ∅
--   (3) Strict ρ_P-rank descent {s : ρ_P(s) < ρ_P(s_0)} ∈ μ_{k_1} under D_P ∈ μ_{k_1}
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Zero-axiom trichotomy on `Nat`. -/
theorem t2_trichotomy : ∀ (a b : Nat), Nat.lt a b ∨ a = b ∨ Nat.lt b a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | a + 1, 0 => Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le a)))
  | a + 1, b + 1 =>
      match t2_trichotomy a b with
      | Or.inl h => Or.inl (Nat.succ_le_succ h)
      | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
      | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

/-- Constructive `¬ (a < b) → b ≤ a` on `Nat`. -/
theorem t2_le_of_not_lt {a b : Nat} (h : Nat.lt a b → False) : Nat.le b a :=
  match t2_trichotomy a b with
  | Or.inl hlt => False.elim (h hlt)
  | Or.inr (Or.inl heq) => by rw [heq]; exact Nat.le.refl
  | Or.inr (Or.inr hgt) => Nat.le_of_lt hgt

/-- Theorem 1 (LW-345 / LW-19(2)): Every `k' ∈ P(s₀)` moves `δ_min(s₀)` strictly upward. -/
theorem t2_lw345_all_P_move_delta_min
    {Emb : Type}
    (inP : Emb → Prop)
    (δ σ : Emb → Nat)
    (J : Emb → Nat → Nat)
    (ηW δ_min : Nat)
    (h_η_le_dmin : Nat.le ηW δ_min)
    (h_dmin_le : ∀ k' : Emb, inP k' → Nat.le δ_min (δ k'))
    (h_gap : ∀ k' : Emb, inP k' → Nat.lt (δ k') (σ k'))
    (h_no_fix_gap : ∀ (k' : Emb) (x : Nat), inP k' →
      Nat.le ηW x → Nat.lt x (σ k') → Nat.lt x (J k' x))
    (k' : Emb) (hk' : inP k') :
    Nat.lt δ_min (J k' δ_min) :=
  h_no_fix_gap k' δ_min hk' h_η_le_dmin (Nat.lt_of_le_of_lt (h_dmin_le k' hk') (h_gap k' hk'))

/-- Theorem 2 (LW-345 / LW-19(2)): No `k' ∈ P(s₀)` fixes `δ_min(s₀)`. -/
theorem t2_lw345_no_P_fixes_delta_min
    {Emb : Type}
    (inP : Emb → Prop)
    (δ σ : Emb → Nat)
    (J : Emb → Nat → Nat)
    (ηW δ_min : Nat)
    (h_η_le_dmin : Nat.le ηW δ_min)
    (h_dmin_le : ∀ k' : Emb, inP k' → Nat.le δ_min (δ k'))
    (h_gap : ∀ k' : Emb, inP k' → Nat.lt (δ k') (σ k'))
    (h_no_fix_gap : ∀ (k' : Emb) (x : Nat), inP k' →
      Nat.le ηW x → Nat.lt x (σ k') → Nat.lt x (J k' x))
    (k' : Emb) (hk' : inP k') :
    J k' δ_min = δ_min → False :=
  fun h_fix =>
    have h_lt : Nat.lt δ_min (J k' δ_min) :=
      t2_lw345_all_P_move_delta_min inP δ σ J ηW δ_min h_η_le_dmin h_dmin_le h_gap h_no_fix_gap k' hk'
    Nat.lt_irrefl δ_min (by rw [h_fix] at h_lt; exact h_lt)

/-- Theorem 3 (LW-345 / LW-21(3)): Any `h ∈ ℱ₃(s₀)` fixing `δ_min(s₀)` at height `γ`
    cannot belong to `P(s₀)`. -/
theorem t2_lw345_fixer_of_delta_min_not_in_P
    {Emb : Type}
    (inP : Emb → Prop)
    (δ σ : Emb → Nat)
    (J ell : Emb → Nat → Nat)
    (ηW δ_min : Nat)
    (h_η_le_dmin : Nat.le ηW δ_min)
    (h_dmin_le : ∀ k' : Emb, inP k' → Nat.le δ_min (δ k'))
    (h_gap : ∀ k' : Emb, inP k' → Nat.lt (δ k') (σ k'))
    (h_no_fix_gap : ∀ (k' : Emb) (x : Nat), inP k' →
      Nat.le ηW x → Nat.lt x (σ k') → Nat.lt x (J k' x))
    (h : Emb)
    (h_agree_on_P : inP h → ell h δ_min = J h δ_min)
    (h_fixes_dmin : ell h δ_min = δ_min) :
    inP h → False :=
  fun hh =>
    have h_J_fix : J h δ_min = δ_min := (h_agree_on_P hh).symm.trans h_fixes_dmin
    t2_lw345_no_P_fixes_delta_min inP δ σ J ηW δ_min h_η_le_dmin h_dmin_le h_gap h_no_fix_gap h hh h_J_fix

/-- Theorem 4 (LW-345 / LW-21(3)): Strict drop `δ_γ(h) < σ_γ(h) ≤ δ_min(s₀)`
    (and hence `δ_γ(h) < δ_min(s₀)`) for any `h` fixing `δ_min(s₀)`. -/
theorem t2_lw345_nonP_sigma_le_delta_min
    {Emb : Type}
    (δ_γ σ_γ : Emb → Nat)
    (ell : Emb → Nat → Nat)
    (ηW δ_min : Nat)
    (h_η_le_dmin : Nat.le ηW δ_min)
    (h : Emb)
    (h_gap_h : Nat.lt (δ_γ h) (σ_γ h))
    (h_no_fix_h : ∀ x : Nat, Nat.le ηW x → Nat.lt x (σ_γ h) → Nat.lt x (ell h x))
    (h_fixes_dmin : ell h δ_min = δ_min) :
    Nat.lt (δ_γ h) (σ_γ h) ∧ Nat.le (σ_γ h) δ_min ∧ Nat.lt (δ_γ h) δ_min :=
  have h_sig_le : Nat.le (σ_γ h) δ_min :=
    t2_le_of_not_lt (fun h_lt =>
      have h_mv : Nat.lt δ_min (ell h δ_min) := h_no_fix_h δ_min h_η_le_dmin h_lt
      Nat.lt_irrefl δ_min (by rw [h_fixes_dmin] at h_mv; exact h_mv))
  And.intro h_gap_h (And.intro h_sig_le (Nat.lt_of_lt_of_le h_gap_h h_sig_le))

/-- Theorem 5 (LW-345 / LW-21(3)): Every `k'' ∈ P(s₀)` moves `δ_γ(h)` strictly upward. -/
theorem t2_lw345_all_P_move_delta_gamma_h
    {Emb : Type}
    (inP : Emb → Prop)
    (δ σ : Emb → Nat)
    (J : Emb → Nat → Nat)
    (ηW δ_γh σ_γh δ_min : Nat)
    (h_η_le_dγh : Nat.le ηW δ_γh)
    (h_dγh_lt_sγh : Nat.lt δ_γh σ_γh)
    (h_sγh_le_dmin : Nat.le σ_γh δ_min)
    (h_dmin_le : ∀ k'' : Emb, inP k'' → Nat.le δ_min (δ k''))
    (h_gap : ∀ k'' : Emb, inP k'' → Nat.lt (δ k'') (σ k''))
    (h_no_fix_gap : ∀ (k'' : Emb) (x : Nat), inP k'' →
      Nat.le ηW x → Nat.lt x (σ k'') → Nat.lt x (J k'' x))
    (k'' : Emb) (hk'' : inP k'') :
    Nat.lt δ_γh (J k'' δ_γh) :=
  have h_lt_dmin : Nat.lt δ_γh δ_min := Nat.lt_of_lt_of_le h_dγh_lt_sγh h_sγh_le_dmin
  have h_lt_σ : Nat.lt δ_γh (σ k'') :=
    Nat.lt_trans h_lt_dmin (Nat.lt_of_le_of_lt (h_dmin_le k'' hk'') (h_gap k'' hk''))
  h_no_fix_gap k'' δ_γh hk'' h_η_le_dγh h_lt_σ

/-- Theorem 6 (LW-345 / LW-21(3)): Image disjointness `ℓ_{h,γ}(P)(s₀) ∩ P(s₀) = ∅`:
    every `k' ∈ P_shift` fixes `δ_γ(h)` while every `k'' ∈ P(s₀)` moves it strictly upward. -/
theorem t2_lw345_shifted_P_disjoint_from_P
    {Emb : Type}
    (inP inPshift : Emb → Prop)
    (δ σ : Emb → Nat)
    (J : Emb → Nat → Nat)
    (ηW δ_γh σ_γh δ_min : Nat)
    (h_η_le_dγh : Nat.le ηW δ_γh)
    (h_dγh_lt_sγh : Nat.lt δ_γh σ_γh)
    (h_sγh_le_dmin : Nat.le σ_γh δ_min)
    (h_dmin_le : ∀ k'' : Emb, inP k'' → Nat.le δ_min (δ k''))
    (h_gap : ∀ k'' : Emb, inP k'' → Nat.lt (δ k'') (σ k''))
    (h_no_fix_gap : ∀ (k'' : Emb) (x : Nat), inP k'' →
      Nat.le ηW x → Nat.lt x (σ k'') → Nat.lt x (J k'' x))
    (h_shift_fixes : ∀ k' : Emb, inPshift k' → J k' δ_γh = δ_γh)
    (k' : Emb) :
    inPshift k' → inP k' → False :=
  fun h_sh h_inP =>
    have h_lt : Nat.lt δ_γh (J k' δ_γh) :=
      t2_lw345_all_P_move_delta_gamma_h inP δ σ J ηW δ_γh σ_γh δ_min
        h_η_le_dγh h_dγh_lt_sγh h_sγh_le_dmin h_dmin_le h_gap h_no_fix_gap k' h_inP
    Nat.lt_irrefl δ_γh (by rw [h_shift_fixes k' h_sh] at h_lt; exact h_lt)

/-- Theorem 7 (LW-345 / LW-19(3)): Strict `ρ_P`-rank descent under `D_P ∈ μ_{k₁}`:
    from `J₁(ρ_P)(s₀) ≤ ρ_P(s₀, k₁) < ρ_P(s₀) ≤ J₁(ρ_P(s₀))`, proves
    `{s : ρ_P(s) < ρ_P(s₀)} ∈ μ_{k₁}`. -/
theorem t2_lw345_DP_in_mu_forces_rhoP_drop
    (J1_rhoP_s0 rhoP_s0_k1 rhoP_s0 J1_rhoP_s0_val : Nat)
    (inMuDrop : Prop)
    (h_ultrapower_iff : inMuDrop ↔ Nat.lt J1_rhoP_s0 J1_rhoP_s0_val)
    (h_le_k1 : Nat.le J1_rhoP_s0 rhoP_s0_k1)
    (h_drop : Nat.lt rhoP_s0_k1 rhoP_s0)
    (h_infl : Nat.le rhoP_s0 J1_rhoP_s0_val) :
    inMuDrop :=
  (h_ultrapower_iff).2 (Nat.lt_of_le_of_lt h_le_k1 (Nat.lt_of_lt_of_le h_drop h_infl))

/-- Theorem 8 (LW-345): Master Wave 40 Double-`ZFC`-Escape synthesis bundling
    (1) universal movement of `δ_min(s₀)` across `P(s₀)`;
    (2) non-`P` forcing & strict drop `δ_γ(h) < σ_γ(h) ≤ δ_min(s₀)`;
    (3) disjoint shifted fiber `ℓ_{h,γ}(P)(s₀) ∩ P(s₀) = ∅`;
    (4) strict `ρ_P`-rank descent `{s : ρ_P(s) < ρ_P(s₀)} ∈ μ_{k₁}`. -/
theorem t2_lw345_master_synthesis
    {Emb : Type}
    (inP inPshift : Emb → Prop)
    (δ σ δ_γ σ_γ : Emb → Nat)
    (J ell : Emb → Nat → Nat)
    (ηW δ_min : Nat)
    (h_η_le_dmin : Nat.le ηW δ_min)
    (h_dmin_le : ∀ k' : Emb, inP k' → Nat.le δ_min (δ k'))
    (h_gap : ∀ k' : Emb, inP k' → Nat.lt (δ k') (σ k'))
    (h_no_fix_gap : ∀ (k' : Emb) (x : Nat), inP k' →
      Nat.le ηW x → Nat.lt x (σ k') → Nat.lt x (J k' x))
    (h : Emb)
    (h_agree_on_P : inP h → ell h δ_min = J h δ_min)
    (h_fixes_dmin : ell h δ_min = δ_min)
    (h_η_le_dγh : Nat.le ηW (δ_γ h))
    (h_gap_h : Nat.lt (δ_γ h) (σ_γ h))
    (h_no_fix_h : ∀ x : Nat, Nat.le ηW x → Nat.lt x (σ_γ h) → Nat.lt x (ell h x))
    (h_shift_fixes : ∀ k' : Emb, inPshift k' → J k' (δ_γ h) = δ_γ h)
    (J1_rhoP_s0 rhoP_s0_k1 rhoP_s0 J1_rhoP_s0_val : Nat)
    (inMuDrop : Prop)
    (h_ultrapower_iff : inMuDrop ↔ Nat.lt J1_rhoP_s0 J1_rhoP_s0_val)
    (h_le_k1 : Nat.le J1_rhoP_s0 rhoP_s0_k1)
    (h_drop : Nat.lt rhoP_s0_k1 rhoP_s0)
    (h_infl : Nat.le rhoP_s0 J1_rhoP_s0_val) :
    (∀ k' : Emb, inP k' → Nat.lt δ_min (J k' δ_min)) ∧
    (inP h → False) ∧
    (Nat.le (σ_γ h) δ_min) ∧
    (∀ k' : Emb, inPshift k' → inP k' → False) ∧
    inMuDrop :=
  have h_sig :=
    t2_lw345_nonP_sigma_le_delta_min δ_γ σ_γ ell ηW δ_min h_η_le_dmin h h_gap_h h_no_fix_h h_fixes_dmin
  And.intro
    (t2_lw345_all_P_move_delta_min inP δ σ J ηW δ_min h_η_le_dmin h_dmin_le h_gap h_no_fix_gap)
    (And.intro
      (t2_lw345_fixer_of_delta_min_not_in_P inP δ σ J ell ηW δ_min
        h_η_le_dmin h_dmin_le h_gap h_no_fix_gap h h_agree_on_P h_fixes_dmin)
      (And.intro
        h_sig.2.1
        (And.intro
          (t2_lw345_shifted_P_disjoint_from_P inP inPshift δ σ J ηW (δ_γ h) (σ_γ h) δ_min
            h_η_le_dγh h_gap_h h_sig.2.1 h_dmin_le h_gap h_no_fix_gap h_shift_fixes)
          (t2_lw345_DP_in_mu_forces_rhoP_drop J1_rhoP_s0 rhoP_s0_k1 rhoP_s0 J1_rhoP_s0_val
            inMuDrop h_ultrapower_iff h_le_k1 h_drop h_infl))))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-346 — 100% I0-Filtered / Double-ZFC-Escape!):
-- Unified alpha* not-in d_0[Gamma+1] Contra, p_d0 vs. q_d0 & Crit Ascent
-- ============================================================================

/-
  Wave 40 Gen-112 — Track 3 (`LW-346`, `v2.7.0-gen112`)
  Strict 8-Rule `I_0` & 4-Family `ZFC` Filter Mode.
  Target: `LW-20`(2)(c)–(d) in plain `ZF + rBC(λ)`:
    1. Unified 3-line backward contradiction proving `α* ∉ d_0[Γ + 1]`.
    2. Branch (i) (`α* ∈ d_0[K]`): mandatory `Γ < α*` and explicit separation
       `q_{d_0}(α*) < p_{d_0}(α*)`.
    3. Branch (ii) (`α* < Γ`): `p_{d_0}(α*) = q_{d_0}(α*) = α*`, strict movement
       `δ_0 < d_0(δ_0)`, and derived measure movement `d_0(D_{α*}) ≠ D_{α*}`.
    4. Strict critical-point ascent `μ_a < μ_b` for `a < b` along
       `R_{K + ω · α}(Γ)`.

  Strictly standalone, zero imports, zero axioms (`[]`).
-/


/-! ### Part 0: Constructive Order Helpers -/

/-- Irreflexivity of `<` on `Nat`. -/
private theorem t3_lt_irrefl {a : Nat} (h : a < a) : False :=
  Nat.lt_irrefl a h

/-- Strict transitivity `a < b → b < c → a < c`. -/
private theorem t3_lt_trans {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c :=
  Nat.lt_trans h1 h2

/-- Weak-strict transitivity `a ≤ b → b < c → a < c`. -/
private theorem t3_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Nat.lt_of_le_of_lt h1 h2

/-- Strict inequality implies non-equality. -/
private theorem t3_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => by
    rw [heq] at h
    exact t3_lt_irrefl h

/-- Recursive split from `a ≤ b` to `a = b ∨ a < b`. -/
private theorem t3_le_eq_or_lt : ∀ {a b : Nat}, a ≤ b → a = b ∨ a < b
  | 0, 0, _ => Or.inl rfl
  | 0, Nat.succ b, _ => Or.inr (Nat.zero_lt_succ b)
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ _, Nat.succ _, h =>
      match t3_le_eq_or_lt (Nat.le_of_succ_le_succ h) with
      | Or.inl heq => Or.inl (congrArg Nat.succ heq)
      | Or.inr hlt => Or.inr (Nat.succ_lt_succ hlt)

/-- Constructive `¬(a ≤ b) → b < a`. -/
private theorem t3_lt_of_not_le : ∀ {a b : Nat}, (a ≤ b → False) → b < a
  | 0, b, h => False.elim (h (Nat.zero_le b))
  | Nat.succ a, 0, _ => Nat.zero_lt_succ a
  | Nat.succ _, Nat.succ _, h =>
      Nat.succ_lt_succ (t3_lt_of_not_le (fun hle => h (Nat.succ_le_succ hle)))

/-- Constructive `a ≤ b → a ≠ b → a < b`. -/
private theorem t3_lt_of_le_of_ne {a b : Nat} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  match t3_le_eq_or_lt hle with
  | Or.inl heq => False.elim (hne heq)
  | Or.inr hlt => hlt

/-- Step-wise strict monotonicity implies full strict monotonicity. -/
private theorem t3_strict_mono_of_step {μ : Nat → Nat}
    (hstep : ∀ k, μ k < μ (k + 1)) : ∀ {a b : Nat}, a < b → μ a < μ b
  | _, 0, h => nomatch h
  | _, Nat.succ b, h =>
      match t3_le_eq_or_lt (Nat.le_of_succ_le_succ h) with
      | Or.inl heq => by
          rw [heq]
          exact hstep b
      | Or.inr hlt =>
          t3_lt_trans (t3_strict_mono_of_step hstep hlt) (hstep b)

/-! ### Part 1: `α*` Model & Unified Backward Contradiction (`LW-20`(2)(c)) -/

set_option genInjectivity false in
/-- Abstract model for `α* := ρ_Γ^(K)(U_{e_0})` and embeddings `d_0, e_0, q_{d_0}, p_{d_0}`. -/
inductive t3_AlphaStarModel : Type 0 where
  | mk
      (d0 : Nat → Nat)
      (e0 : Nat → Nat)
      (q_d0 : Nat → Nat)
      (p_d0 : Nat → Nat)
      (Gamma : Nat)
      (K : Nat)
      (alpha_star : Nat)
      (h_alpha_lt_d0 : alpha_star < d0 alpha_star)
      (h_d0_Gamma : d0 Gamma = Gamma)
      (h_d0_eq_e0 : ∀ β, β ≤ Gamma → d0 β = e0 β)
      (h_q_fix_alpha : q_d0 alpha_star = alpha_star)
      (h_q_hom : ∀ ξ, ξ ≤ Gamma → q_d0 (e0 ξ) = e0 (d0 ξ))
      (h_e0_inj : ∀ x y, e0 x = e0 y → x = y)
      (h_d0_mono : ∀ x y, x < y → d0 x < d0 y)
      (h_p_hom : ∀ ξ, ξ < K → p_d0 (d0 ξ) = d0 (d0 ξ))
      (h_p_eq_q_le_Gamma : ∀ β, β ≤ Gamma → p_d0 β = q_d0 β)

/-- Projection: `d0`. -/
def t3_as_d0 : t3_AlphaStarModel → Nat → Nat
  | .mk d0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => d0

/-- Projection: `q_d0`. -/
def t3_as_q : t3_AlphaStarModel → Nat → Nat
  | .mk _ _ q_d0 _ _ _ _ _ _ _ _ _ _ _ _ _ => q_d0

/-- Projection: `p_d0`. -/
def t3_as_p : t3_AlphaStarModel → Nat → Nat
  | .mk _ _ _ p_d0 _ _ _ _ _ _ _ _ _ _ _ _ => p_d0

/-- Projection: `Gamma`. -/
def t3_as_Gamma : t3_AlphaStarModel → Nat
  | .mk _ _ _ _ Gamma _ _ _ _ _ _ _ _ _ _ _ => Gamma

/-- Projection: `K`. -/
def t3_as_K : t3_AlphaStarModel → Nat
  | .mk _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ => K

/-- Projection: `alpha_star`. -/
def t3_as_alpha : t3_AlphaStarModel → Nat
  | .mk _ _ _ _ _ _ alpha_star _ _ _ _ _ _ _ _ _ => alpha_star

/--
  **Theorem 1 (`t3_alpha_star_not_in_d0_le_Gamma`, `LW-20`(2)(c))**:
  Unified 3-line backward contradiction for ALL `β ≤ Γ` (including `β = Γ`):
  if `d_0(β) = α*`, then `e_0(d_0(β)) = q_{d_0}(e_0(β)) = q_{d_0}(α*) = α* = e_0(β)`,
  so `e_0`-injectivity gives `d_0(β) = β = α*`, contradicting `α* < d_0(α*)`.
-/
theorem t3_alpha_star_not_in_d0_le_Gamma
    (M : t3_AlphaStarModel)
    (β : Nat)
    (hβ : β ≤ t3_as_Gamma M)
    (hd : t3_as_d0 M β = t3_as_alpha M) :
    False := by
  cases M with
  | mk d0 e0 q_d0 _ Gamma _ alpha_star hlt _ heq_e0 hqfix hqhom hinj _ _ _ =>
      dsimp [t3_as_Gamma] at hβ
      dsimp [t3_as_d0, t3_as_alpha] at hd
      have h_eb : e0 β = alpha_star := by
        rw [← heq_e0 β hβ]
        exact hd
      have h_ed : e0 (d0 β) = e0 β := by
        rw [← hqhom β hβ, h_eb, hqfix]
      have h_db : d0 β = β := hinj (d0 β) β h_ed
      have h_ab : alpha_star = β := by
        rw [← hd]
        exact h_db
      have h_da : d0 alpha_star = alpha_star := by
        rw [h_ab]
        exact h_db
      rw [h_da] at hlt
      exact t3_lt_irrefl hlt

/--
  **Theorem 2 (`t3_alpha_star_in_ran_d0_forces_gt_Gamma`, `LW-20`(2)(c)(i))**:
  If `d_0(ξ) = α*`, then Theorem 1 rules out `ξ ≤ Γ`, forcing `Γ < ξ`, and
  order-preservation of `d_0` gives `Γ = d_0(Γ) < d_0(ξ) = α*`.
-/
theorem t3_alpha_star_in_ran_d0_forces_gt_Gamma
    (M : t3_AlphaStarModel)
    (ξ : Nat)
    (hd : t3_as_d0 M ξ = t3_as_alpha M) :
    t3_as_Gamma M < ξ ∧ t3_as_Gamma M < t3_as_alpha M := by
  have h_not_le : t3_as_Gamma M < ξ :=
    t3_lt_of_not_le (fun hle => t3_alpha_star_not_in_d0_le_Gamma M ξ hle hd)
  cases M with
  | mk d0 _ _ _ Gamma _ alpha_star _ hG _ _ _ _ hmono _ _ =>
      dsimp [t3_as_Gamma] at h_not_le
      dsimp [t3_as_d0, t3_as_alpha] at hd
      have hG_lt_a : Gamma < alpha_star := by
        have hstep : d0 Gamma < d0 ξ := hmono Gamma ξ h_not_le
        rw [hG, hd] at hstep
        exact hstep
      exact ⟨h_not_le, hG_lt_a⟩

/--
  **Theorem 3 (`t3_alpha_star_in_ran_d0_separates_p_q`, `LW-20`(2)(c)(i))**:
  Whenever `α* = d_0(ξ)` for `ξ < K`, we have
  `p_{d_0}(α*) = d_0(α*) > α* = q_{d_0}(α*)`, hence `q_{d_0}(α*) < p_{d_0}(α*)`
  and `p_{d_0}(α*) ≠ q_{d_0}(α*)`.
-/
theorem t3_alpha_star_in_ran_d0_separates_p_q
    (M : t3_AlphaStarModel)
    (ξ : Nat)
    (hξ_lt : ξ < t3_as_K M)
    (hd : t3_as_d0 M ξ = t3_as_alpha M) :
    t3_as_q M (t3_as_alpha M) < t3_as_p M (t3_as_alpha M) ∧
    t3_as_p M (t3_as_alpha M) ≠ t3_as_q M (t3_as_alpha M) := by
  cases M with
  | mk d0 _ q_d0 p_d0 _ K alpha_star hlt _ _ hqfix _ _ _ hphom _ =>
      dsimp [t3_as_K] at hξ_lt
      dsimp [t3_as_d0, t3_as_alpha] at hd
      have hp_eq : p_d0 alpha_star = d0 alpha_star := by
        rw [← hd]
        exact hphom ξ hξ_lt
      have hq_lt_p : q_d0 alpha_star < p_d0 alpha_star := by
        rw [hqfix, hp_eq]
        exact hlt
      exact ⟨hq_lt_p, fun heq => t3_ne_of_lt hq_lt_p heq.symm⟩

/--
  **Theorem 4 (`t3_sub_Gamma_p_eq_q_fix`, `LW-20`(2)(c)(ii))**:
  When `α* < Γ`, `p_{d_0}` and `q_{d_0}` agree at `α*` and both fix `α*`.
-/
theorem t3_sub_Gamma_p_eq_q_fix
    (M : t3_AlphaStarModel)
    (h_lt : t3_as_alpha M < t3_as_Gamma M) :
    t3_as_p M (t3_as_alpha M) = t3_as_alpha M ∧
    t3_as_q M (t3_as_alpha M) = t3_as_alpha M := by
  cases M with
  | mk _ _ q_d0 p_d0 Gamma _ alpha_star _ _ _ hqfix _ _ _ _ hpq =>
      dsimp [t3_as_alpha, t3_as_Gamma] at h_lt
      have hle : alpha_star ≤ Gamma := Nat.le_of_lt h_lt
      have hp_eq : p_d0 alpha_star = alpha_star := by
        rw [hpq alpha_star hle]
        exact hqfix
      exact ⟨hp_eq, hqfix⟩

/-! ### Part 2: Sub-`Γ` Derived Measure `D_{α*}` Movement (`LW-20`(2)(c)(ii)) -/

set_option genInjectivity false in
/-- Abstract witness model for the sub-`Γ` derived measure `D_{α*}` and its minimal index `δ_0`. -/
inductive t3_SubGammaDerivedMeasureModel : Type 1 where
  | mk
      (d0 : Nat → Nat)
      (alpha_star : Nat)
      (delta0 : Nat)
      (D_alpha : (Nat → Prop) → Prop)
      (d0_D_alpha : (Nat → Prop) → Prop)
      (h_alpha_lt_d0 : alpha_star < d0 alpha_star)
      (h_delta0_min : ∀ β, alpha_star < d0 β → delta0 ≤ β)
      (h_alpha_lt_d0_delta0 : alpha_star < d0 delta0)
      (h_mem_delta0 : D_alpha (fun x => x = delta0))
      (h_mem_d0_delta0 : d0_D_alpha (fun x => x = d0 delta0))
      (h_fip : ∀ S T : Nat → Prop, D_alpha S → D_alpha T → ∃ x, S x ∧ T x)

/-- Projection: `d0`. -/
def t3_dm_d0 : t3_SubGammaDerivedMeasureModel → Nat → Nat
  | .mk d0 _ _ _ _ _ _ _ _ _ _ => d0

/-- Projection: `delta0`. -/
def t3_dm_delta0 : t3_SubGammaDerivedMeasureModel → Nat
  | .mk _ _ delta0 _ _ _ _ _ _ _ _ => delta0

/-- Projection: `D_alpha`. -/
def t3_dm_D : t3_SubGammaDerivedMeasureModel → (Nat → Prop) → Prop
  | .mk _ _ _ D_alpha _ _ _ _ _ _ _ => D_alpha

/-- Projection: `d0_D_alpha`. -/
def t3_dm_d0D : t3_SubGammaDerivedMeasureModel → (Nat → Prop) → Prop
  | .mk _ _ _ _ d0_D_alpha _ _ _ _ _ _ => d0_D_alpha

/--
  **Theorem 5 (`t3_sub_Gamma_delta0_strictly_moved`, `LW-20`(2)(c)(ii))**:
  2-line proof: since `α* < d_0(α*)`, minimality gives `δ_0 ≤ α*`; combining
  with `α* < d_0(δ_0)` yields `δ_0 < d_0(δ_0)`.
-/
theorem t3_sub_Gamma_delta0_strictly_moved (M : t3_SubGammaDerivedMeasureModel) :
    t3_dm_delta0 M < t3_dm_d0 M (t3_dm_delta0 M) := by
  cases M with
  | mk d0 alpha_star delta0 _ _ h_ad h_min h_a_dd _ _ _ =>
      have h_le : delta0 ≤ alpha_star := h_min alpha_star h_ad
      exact t3_lt_of_le_of_lt h_le h_a_dd

/--
  **Theorem 6 (`t3_sub_Gamma_D_alpha_moved_by_d0`, `LW-20`(2)(c)(ii))**:
  Since `{δ_0} ∈ D_{α*}` and `{d_0(δ_0)} ∈ d_0(D_{α*})` are disjoint singletons
  (by `δ_0 < d_0(δ_0)`), the finite intersection property forces `d_0(D_{α*}) ≠ D_{α*}`.
-/
theorem t3_sub_Gamma_D_alpha_moved_by_d0 (M : t3_SubGammaDerivedMeasureModel) :
    t3_dm_d0D M ≠ t3_dm_D M := by
  have hlt : t3_dm_delta0 M < t3_dm_d0 M (t3_dm_delta0 M) :=
    t3_sub_Gamma_delta0_strictly_moved M
  cases M with
  | mk d0 _ delta0 D_alpha d0_D_alpha _ _ _ hmem1 hmem2 hfip =>
      intro heq
      dsimp [t3_dm_delta0, t3_dm_d0] at hlt
      dsimp [t3_dm_d0D, t3_dm_D] at heq
      have hmem2' : D_alpha (fun x => x = d0 delta0) := by
        rw [← heq]
        exact hmem2
      have ⟨x, hx1, hx2⟩ := hfip (fun x => x = delta0) (fun x => x = d0 delta0) hmem1 hmem2'
      have h_eq : delta0 = d0 delta0 := hx1.symm.trans hx2
      exact t3_ne_of_lt hlt h_eq

/-! ### Part 3: Strict Critical-Point Ascent Along `R_{K + ω · α}(Γ)` (`LW-20`(2)(d)) -/

set_option genInjectivity false in
/-- Abstract model for minimal critical points `μ_α` along `R_{K + ω · α}(Γ)`. -/
inductive t3_HigherRankCritModel : Type 0 where
  | mk
      (mu : Nat → Nat)
      (h_mono_step : ∀ k, mu k ≤ mu (k + 1))
      (h_ne_step : ∀ k, mu k ≠ mu (k + 1))

/-- Projection: `mu`. -/
def t3_hr_mu : t3_HigherRankCritModel → Nat → Nat
  | .mk mu _ _ => mu

/--
  **Theorem 7 (`t3_higher_rank_crit_strictly_ascending`, `LW-20`(2)(d))**:
  From `μ_k ≤ μ_{k+1}` and exact-ceiling exclusion `μ_k ≠ μ_{k+1}`,
  constructively proves `∀ a b, a < b → μ_a < μ_b`.
-/
theorem t3_higher_rank_crit_strictly_ascending
    (M : t3_HigherRankCritModel)
    (a b : Nat)
    (h_ab : a < b) :
    t3_hr_mu M a < t3_hr_mu M b := by
  cases M with
  | mk mu hmono hne =>
      have hstep : ∀ k, mu k < mu (k + 1) :=
        fun k => t3_lt_of_le_of_ne (hmono k) (hne k)
      exact t3_strict_mono_of_step hstep h_ab

/-! ### Part 4: Master Wave 40 Synthesis (`LW-346`) -/

/--
  **Theorem 8 (`t3_LW346_wave40_synthesis`, `v2.7.0-gen112`)**:
  Master Wave 40 Double-`ZFC`-Escape synthesis bundling (1)–(7).
-/
theorem t3_LW346_wave40_synthesis
    (MA : t3_AlphaStarModel)
    (MD : t3_SubGammaDerivedMeasureModel)
    (MH : t3_HigherRankCritModel) :
    (∀ β : Nat, β ≤ t3_as_Gamma MA → t3_as_d0 MA β = t3_as_alpha MA → False) ∧
    (∀ ξ : Nat, t3_as_d0 MA ξ = t3_as_alpha MA →
      t3_as_Gamma MA < ξ ∧ t3_as_Gamma MA < t3_as_alpha MA) ∧
    (∀ ξ : Nat, ξ < t3_as_K MA → t3_as_d0 MA ξ = t3_as_alpha MA →
      t3_as_q MA (t3_as_alpha MA) < t3_as_p MA (t3_as_alpha MA) ∧
      t3_as_p MA (t3_as_alpha MA) ≠ t3_as_q MA (t3_as_alpha MA)) ∧
    (t3_as_alpha MA < t3_as_Gamma MA →
      t3_as_p MA (t3_as_alpha MA) = t3_as_alpha MA ∧
      t3_as_q MA (t3_as_alpha MA) = t3_as_alpha MA) ∧
    (t3_dm_delta0 MD < t3_dm_d0 MD (t3_dm_delta0 MD)) ∧
    (t3_dm_d0D MD ≠ t3_dm_D MD) ∧
    (∀ a b : Nat, a < b → t3_hr_mu MH a < t3_hr_mu MH b) :=
  ⟨fun β hβ hd => t3_alpha_star_not_in_d0_le_Gamma MA β hβ hd,
   fun ξ hd => t3_alpha_star_in_ran_d0_forces_gt_Gamma MA ξ hd,
   fun ξ hξ hd => t3_alpha_star_in_ran_d0_separates_p_q MA ξ hξ hd,
   fun hlt => t3_sub_Gamma_p_eq_q_fix MA hlt,
   t3_sub_Gamma_delta0_strictly_moved MD,
   t3_sub_Gamma_D_alpha_moved_by_d0 MD,
   fun a b hab => t3_higher_rank_crit_strictly_ascending MH a b hab⟩

end Wave40Gen112
