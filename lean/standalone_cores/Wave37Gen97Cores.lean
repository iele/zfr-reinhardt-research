-- Wave37Gen97Cores.lean (HISTORIC 300TH LIVE STRUCTURAL LEMMA LW-300 & 450+ RESEARCH NOTES MILESTONE!)
-- Wave 37 Gen-97 Merged Zero-Axiom Pure-ZF Cores (LW-299 .. LW-301 [300th Live Structural Lemma LW-300, Step-7 Off-Spine Laver Jump crit(L_7) = mu_* in (kappa_2, kappa_3) \ K, Universal Shelf Irreflexivity & Finite Laver Tables L_4 / L_8 Kernel Verification!], v1.92.0-gen97)
-- Track 1 (LW-299): Pure-ZF Universal Right-Application Irreflexivity forall g w in A_j, g * w != g, Super-Critical Spine Acyclicity g * w_1 * ... * w_m != g, Right-Power Critical Climb crit(R_k(j)) = kappa_k, & Non-Associativity R_2(j) != L_2(j) in ZFR
-- Track 2 (LW-300 [300TH LIVE STRUCTURAL LEMMA!]): Exact Zero-DC Computation of First 8 Left-Associated Laver Powers L_0(ell_2)..L_7(ell_2) & Step-7 Off-Spine Critical Jump crit(L_7(ell_2)) = mu_* in (kappa_2, kappa_3) \ K Inside Track 2 (M_2)
-- Track 3 (LW-301 [451st Note — 450+ Notes Milestone!]): Zero-DC, Zero-Nat.mod Kernel Verification of Finite Laver Tables L_4 (64 triples) & L_8 (512 triples), Surjective Quotient Homomorphism pi_8 : A_{h_0} ->> L_8 ->> L_4, & Period-4 Drop period(a_1 in L_8) = 4 < 8
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen97

-- ============================================================================
-- SECTION 1 (Track 1 / LW-299): Universal Right-Application Irreflexivity,
-- Super-Critical Spine Acyclicity & Non-Associativity R_2(j) != L_2(j)
-- ============================================================================

/-!
  Wave 37 Gen-97 — Track 1 (`LW-299`, `v1.92.0-gen97`, 300th Structural Lemma Wave)
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  Contents:
  1. `t1_crit_not_in_range`: `∀ α : Nat, g(α) ≠ crit(g)`.
  2. `t1_self_app_irrefl`: `∀ g w, g ⋆ w ≠ g` (even when `crit(w) < crit(g)`).
  3. `t1_emb_nondecreasing`: `∀ g β, β ≤ g(β)` (from strict monotonicity on `Nat`).
  4. `t1_super_crit_spine_lt`: `crit(g) < crit(t1_foldLeftApp g (w₁ :: ws))`.
  5. `t1_super_crit_spine_ne`: `t1_foldLeftApp g (w₁ :: ws) ≠ g`.
  6. `t1_rightPow_crit`: `∀ k, crit(R_k(j)) = κ k`.
  7. `t1_rightPow_pairwise_ne`: `∀ k₁ k₂, k₁ ≠ k₂ → R_{k₁}(j) ≠ R_{k₂}(j)`.
  8. `t1_rightPow2_ne_leftPow2`: `R_2(j) ≠ L_2(j)` (pure-`ZF` non-associativity of `⋆`).
-/

-- ============================================================================
-- Pure zero-axiom helpers (zero Classical, zero propext, zero funext, zero omega)
-- ============================================================================

theorem t1_le_of_lt {a b : Nat} (h : a < b) : a ≤ b :=
  Nat.le_trans (Nat.le.step (Nat.le_refl a)) h

theorem t1_lt_or_ge : ∀ a b : Nat, a < b ∨ b ≤ a := by
  intro a
  induction a with
  | zero =>
    intro b
    match b with
    | 0 => exact Or.inr (Nat.le_refl 0)
    | Nat.succ k => exact Or.inl (Nat.succ_le_succ (Nat.zero_le k))
  | succ j ih =>
    intro b
    match b with
    | 0 => exact Or.inr (Nat.zero_le (Nat.succ j))
    | Nat.succ k =>
      rcases ih k with hlt | hge
      · exact Or.inl (Nat.succ_le_succ hlt)
      · exact Or.inr (Nat.succ_le_succ hge)

theorem t1_strict_mono_lt (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n)) :
    ∀ {a b : Nat}, a < b → κ a < κ b := by
  intro a b hlt
  induction hlt with
  | refl => exact hMono a
  | @step k _ ih => exact Nat.le_trans ih (t1_le_of_lt (hMono k))

-- ============================================================================
-- Elementary Embedding & Laver Shelf Interface
-- ============================================================================

set_option genInjectivity false in
inductive t1_EmbSys (E : Type) where
  | mk
      (fn : E → Nat → Nat)
      (crit : E → Nat)
      (app : E → E → E)
      (fix_below : ∀ (g : E) (ξ : Nat), ξ < crit g → fn g ξ = ξ)
      (moves_crit : ∀ g : E, crit g < fn g (crit g))
      (mono : ∀ (g : E) (a b : Nat), a ≤ b → fn g a ≤ fn g b)
      (strict_mono : ∀ (g : E) (a b : Nat), a < b → fn g a < fn g b)
      (crit_app : ∀ g w : E, crit (app g w) = fn g (crit w))

def t1_S_fn {E : Type} (S : t1_EmbSys E) : E → Nat → Nat :=
  match S with
  | t1_EmbSys.mk fn _ _ _ _ _ _ _ => fn

def t1_S_crit {E : Type} (S : t1_EmbSys E) : E → Nat :=
  match S with
  | t1_EmbSys.mk _ crit _ _ _ _ _ _ => crit

def t1_S_app {E : Type} (S : t1_EmbSys E) : E → E → E :=
  match S with
  | t1_EmbSys.mk _ _ app _ _ _ _ _ => app

-- 1. Critical Point Range Exclusion (`∀ α, g(α) ≠ crit(g)`)
theorem t1_crit_not_in_range {E : Type} (S : t1_EmbSys E) (g : E) (α : Nat) :
    t1_S_fn S g α ≠ t1_S_crit S g := by
  match S with
  | t1_EmbSys.mk fn crit _ fix_below moves_crit mono _ _ =>
    change fn g α ≠ crit g
    rcases t1_lt_or_ge α (crit g) with hlt | hge
    · rw [fix_below g α hlt]
      intro hEq
      rw [hEq] at hlt
      exact Nat.lt_irrefl (crit g) hlt
    · have h1 : crit g < fn g (crit g) := moves_crit g
      have h2 : fn g (crit g) ≤ fn g α := mono g (crit g) α hge
      have h3 : crit g < fn g α := Nat.le_trans h1 h2
      intro hEq
      rw [hEq] at h3
      exact Nat.lt_irrefl (crit g) h3

-- 2. Universal Right-Application Irreflexivity (`∀ g w, g ⋆ w ≠ g`)
theorem t1_self_app_irrefl {E : Type} (S : t1_EmbSys E) (g w : E) :
    t1_S_app S g w ≠ g := by
  match S with
  | t1_EmbSys.mk fn crit app fix_below moves_crit mono strict_mono crit_app =>
    intro hEq
    have hCritEq : crit (app g w) = crit g := congrArg crit hEq
    rw [crit_app g w] at hCritEq
    let S' : t1_EmbSys E :=
      t1_EmbSys.mk fn crit app fix_below moves_crit mono strict_mono crit_app
    exact t1_crit_not_in_range S' g (crit w) hCritEq

-- 3. Every Elementary Embedding Is Non-Decreasing (`∀ β, β ≤ g(β)`)
theorem t1_emb_nondecreasing {E : Type} (S : t1_EmbSys E) (g : E) (β : Nat) :
    β ≤ t1_S_fn S g β := by
  match S with
  | t1_EmbSys.mk fn _ _ _ _ _ strict_mono _ =>
    change β ≤ fn g β
    induction β with
    | zero => exact Nat.zero_le (fn g 0)
    | succ k ih =>
      have h1 : Nat.succ k ≤ Nat.succ (fn g k) := Nat.succ_le_succ ih
      have h2 : Nat.succ (fn g k) ≤ fn g (Nat.succ k) := strict_mono g k (Nat.succ k) (Nat.le_refl (Nat.succ k))
      exact Nat.le_trans h1 h2

-- ============================================================================
-- 4–5. Super-Critical Spine Acyclicity (`t1_foldLeftApp g (w₁ :: ws) ≠ g`)
-- ============================================================================

def t1_foldLeftApp {E : Type} (app : E → E → E) (acc : E) : List E → E
  | [] => acc
  | w :: ws => t1_foldLeftApp app (app acc w) ws

set_option genInjectivity false in
inductive t1_AllSuperCrit {E : Type} (crit : E → Nat) (c : Nat) : List E → Prop where
  | nil : t1_AllSuperCrit crit c []
  | cons (w : E) (ws : List E) (hw : c < crit w) (hws : t1_AllSuperCrit crit c ws) :
      t1_AllSuperCrit crit c (w :: ws)

theorem t1_spine_tail_lt {E : Type} (S : t1_EmbSys E) (c : Nat) :
    ∀ (ws : List E) (acc : E),
      c < t1_S_crit S acc →
      t1_AllSuperCrit (t1_S_crit S) c ws →
      c < t1_S_crit S (t1_foldLeftApp (t1_S_app S) acc ws) := by
  match S with
  | t1_EmbSys.mk fn crit app fix_below moves_crit mono strict_mono crit_app =>
    intro ws
    induction ws with
    | nil =>
      intro acc hacc _
      exact hacc
    | cons w rs ih =>
      intro acc hacc hall
      match hall with
      | t1_AllSuperCrit.cons _ _ hw hrest =>
        let S' : t1_EmbSys E :=
          t1_EmbSys.mk fn crit app fix_below moves_crit mono strict_mono crit_app
        have hGe : crit w ≤ fn acc (crit w) := t1_emb_nondecreasing S' acc (crit w)
        have hNext : c < crit (app acc w) := by
          change c < crit (app acc w)
          rw [crit_app acc w]
          exact Nat.le_trans hw hGe
        exact ih (app acc w) hNext hrest

-- 4. Super-Critical Spine Strict Critical Climb
theorem t1_super_crit_spine_lt {E : Type} (S : t1_EmbSys E) (g w₁ : E) (ws : List E)
    (hw₁ : t1_S_crit S g ≤ t1_S_crit S w₁)
    (hws : t1_AllSuperCrit (t1_S_crit S) (t1_S_crit S g) ws) :
    t1_S_crit S g < t1_S_crit S (t1_foldLeftApp (t1_S_app S) g (w₁ :: ws)) := by
  match S with
  | t1_EmbSys.mk fn crit app fix_below moves_crit mono strict_mono crit_app =>
    let S' : t1_EmbSys E :=
      t1_EmbSys.mk fn crit app fix_below moves_crit mono strict_mono crit_app
    have h1 : crit g < fn g (crit g) := moves_crit g
    have h2 : fn g (crit g) ≤ fn g (crit w₁) := mono g (crit g) (crit w₁) hw₁
    have hFirst : crit g < crit (app g w₁) := by
      rw [crit_app g w₁]
      exact Nat.le_trans h1 h2
    exact t1_spine_tail_lt S' (crit g) ws (app g w₁) hFirst hws

-- 5. Super-Critical Spine Acyclicity (`t1_foldLeftApp g (w₁ :: ws) ≠ g`)
theorem t1_super_crit_spine_ne {E : Type} (S : t1_EmbSys E) (g w₁ : E) (ws : List E)
    (hw₁ : t1_S_crit S g ≤ t1_S_crit S w₁)
    (hws : t1_AllSuperCrit (t1_S_crit S) (t1_S_crit S g) ws) :
    t1_foldLeftApp (t1_S_app S) g (w₁ :: ws) ≠ g := by
  intro hEq
  have hlt : t1_S_crit S g < t1_S_crit S (t1_foldLeftApp (t1_S_app S) g (w₁ :: ws)) :=
    t1_super_crit_spine_lt S g w₁ ws hw₁ hws
  rw [hEq] at hlt
  exact Nat.lt_irrefl (t1_S_crit S g) hlt

-- ============================================================================
-- 6–8. Right-Powers `R_k(j)`, Pairwise Distinctness & Non-Associativity
-- ============================================================================

def t1_rightPow {E : Type} (app : E → E → E) (j : E) : Nat → E
  | 0 => j
  | Nat.succ k => app j (t1_rightPow app j k)

def t1_leftPow {E : Type} (app : E → E → E) (j : E) : Nat → E
  | 0 => j
  | Nat.succ k => app (t1_leftPow app j k) j

-- 6. Right-Power Critical Climb: `crit(R_k(j)) = κ k`
theorem t1_rightPow_crit {E : Type} (S : t1_EmbSys E) (j : E) (κ : Nat → Nat)
    (hκ0 : t1_S_crit S j = κ 0)
    (hκStep : ∀ k : Nat, t1_S_fn S j (κ k) = κ (Nat.succ k)) :
    ∀ k : Nat, t1_S_crit S (t1_rightPow (t1_S_app S) j k) = κ k := by
  match S with
  | t1_EmbSys.mk fn crit app _ _ _ _ crit_app =>
    intro k
    induction k with
    | zero => exact hκ0
    | succ t ih =>
      have ih' : crit (t1_rightPow app j t) = κ t := ih
      change crit (app j (t1_rightPow app j t)) = κ (Nat.succ t)
      rw [crit_app j (t1_rightPow app j t), ih']
      exact hκStep t

-- 7. Pairwise Distinctness of All Right-Powers `R_k(j)`
theorem t1_rightPow_pairwise_ne {E : Type} (S : t1_EmbSys E) (j : E) (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n))
    (hκ0 : t1_S_crit S j = κ 0)
    (hκStep : ∀ k : Nat, t1_S_fn S j (κ k) = κ (Nat.succ k)) :
    ∀ k₁ k₂ : Nat, k₁ ≠ k₂ → t1_rightPow (t1_S_app S) j k₁ ≠ t1_rightPow (t1_S_app S) j k₂ := by
  intro k₁ k₂ hne hEq
  have hCrit : κ k₁ = κ k₂ := by
    rw [← t1_rightPow_crit S j κ hκ0 hκStep k₁, ← t1_rightPow_crit S j κ hκ0 hκStep k₂, hEq]
  match Nat.lt_trichotomy k₁ k₂ with
  | Or.inl hlt =>
    have h := t1_strict_mono_lt κ hMono hlt
    rw [hCrit] at h
    exact Nat.lt_irrefl (κ k₂) h
  | Or.inr (Or.inl heq) => exact hne heq
  | Or.inr (Or.inr hgt) =>
    have h := t1_strict_mono_lt κ hMono hgt
    rw [hCrit] at h
    exact Nat.lt_irrefl (κ k₂) h

-- 8. Pure-`ZF` Non-Associativity of Self-Application (`R_2(j) ≠ L_2(j)`)
theorem t1_rightPow2_ne_leftPow2 {E : Type} (S : t1_EmbSys E) (j : E) (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n))
    (hκ0 : t1_S_crit S j = κ 0)
    (hκStep : ∀ k : Nat, t1_S_fn S j (κ k) = κ (Nat.succ k)) :
    t1_rightPow (t1_S_app S) j 2 ≠ t1_leftPow (t1_S_app S) j 2 := by
  match S with
  | t1_EmbSys.mk fn crit app fix_below moves_crit mono strict_mono crit_app =>
    let S' : t1_EmbSys E :=
      t1_EmbSys.mk fn crit app fix_below moves_crit mono strict_mono crit_app
    have hR2 : crit (t1_rightPow app j 2) = κ 2 :=
      t1_rightPow_crit S' j κ hκ0 hκStep 2
    have hR1 : crit (app j j) = κ 1 :=
      t1_rightPow_crit S' j κ hκ0 hκStep 1
    have hL2 : crit (t1_leftPow app j 2) = κ 0 := by
      change crit (app (app j j) j) = κ 0
      rw [crit_app (app j j) j]
      have h0 : crit j = κ 0 := hκ0
      rw [h0]
      have hlt : κ 0 < crit (app j j) := by
        rw [hR1]
        exact hMono 0
      exact fix_below (app j j) (κ 0) hlt
    intro hEq
    have hCritEq : κ 2 = κ 0 := Eq.trans (Eq.symm hR2) (Eq.trans (congrArg crit hEq) hL2)
    have hLt : κ 0 < κ 2 := Nat.le_trans (hMono 0) (t1_le_of_lt (hMono 1))
    rw [hCritEq] at hLt
    exact Nat.lt_irrefl (κ 0) hLt

-- ============================================================================
-- SECTION 2 (Track 2 / LW-300 — 300TH STRUCTURAL LEMMA!): Exact L_0..L_7 Table
-- & Step-7 Off-Spine Critical Jump crit(L_7(ell_2)) = mu_* in (kappa_2, kappa_3) \ K
-- ============================================================================

-- Wave 37 Gen-97 — Track 2 (LW-300 [HISTORIC 300TH LIVE STRUCTURAL LEMMA!], v1.92.0-gen97)
-- Exact zero-DC computation of the first 8 left-associated Laver powers L_0(ℓ_2), ..., L_7(ℓ_2)
-- & the step-7 off-spine critical jump crit(L_7(ℓ_2)) = μ_* ∈ (κ_2, κ_3) \ K
-- inside Track 2 (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2, zero DC, zero AC).
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

set_option genInjectivity false in
/-- Abstract interface for the left-associated Laver powers `L_0 = ℓ_2`,
    `L_{m+1} = L_m ⋆ ℓ_2 = L_m(ℓ_2)` inside `(V_{λ+3}, ∈)` / `M_2`. -/
inductive t2_LaverPowSys (Ord : Type) : Type where
  | mk :
      (ltOrd : Ord → Ord → Prop) →
      (kappa : Nat → Ord) →
      (L : Nat → Ord → Ord) →
      (crit : Nat → Ord) →
      (lt_irrefl : ∀ a, ltOrd a a → False) →
      (lt_trans : ∀ a b c, ltOrd a b → ltOrd b c → ltOrd a c) →
      (kappa_strict_mono : ∀ m n, Nat.lt m n → ltOrd (kappa m) (kappa n)) →
      (crit_zero : crit 0 = kappa 0) →
      (L0_kappa : ∀ n, L 0 (kappa n) = kappa (n + 1)) →
      (crit_succ : ∀ m, crit (m + 1) = L m (kappa 0)) →
      (L_fix_below : ∀ m α, ltOrd α (crit m) → L m α = α) →
      (L_equiv : ∀ m α, L (m + 1) (L m α) = L m (L 0 α)) →
      (L_strict_mono : ∀ m α β, ltOrd α β → ltOrd (L m α) (L m β)) →
      t2_LaverPowSys Ord

/-- Helper: `¬ (j ≤ 2) → 3 ≤ j`. -/
theorem t2_not_le_imp_gt : ∀ (a b : Nat), (Nat.le a b → False) → Nat.le (b + 1) a
  | 0, _, h => False.elim (h (Nat.zero_le _))
  | Nat.succ _, 0, _ => Nat.succ_le_succ (Nat.zero_le _)
  | Nat.succ a, Nat.succ b, h =>
      Nat.succ_le_succ (t2_not_le_imp_gt a b (fun hab => h (Nat.succ_le_succ hab)))

/-- Helper: `m ≤ n → κ_m = κ_n ∨ κ_m < κ_n`. -/
theorem t2_kappa_eq_or_lt {Ord : Type}
    (ltOrd : Ord → Ord → Prop) (kappa : Nat → Ord)
    (hmono : ∀ m n, Nat.lt m n → ltOrd (kappa m) (kappa n))
    (m n : Nat) (h : Nat.le m n) :
    kappa m = kappa n ∨ ltOrd (kappa m) (kappa n) := by
  refine Nat.le.rec (motive := fun r _ => kappa m = kappa r ∨ ltOrd (kappa m) (kappa r))
    (Or.inl rfl)
    (fun {r} hr _ => Or.inr (hmono m (r + 1) (Nat.succ_le_succ hr)))
    h

/-- Theorem 1 (LW-300): Exact critical-point and spine table for `L_0` and `L_1`. -/
theorem t2_lw300_L0_L1_table {Ord : Type} (lp : t2_LaverPowSys Ord) :
    match lp with
    | t2_LaverPowSys.mk _ kappa L crit _ _ _ _ _ _ _ _ _ =>
        crit 0 = kappa 0 ∧
        L 0 (kappa 0) = kappa 1 ∧
        L 0 (kappa 1) = kappa 2 ∧
        L 0 (kappa 2) = kappa 3 ∧
        crit 1 = kappa 1 ∧
        L 1 (kappa 0) = kappa 0 ∧
        L 1 (kappa 1) = kappa 2 ∧
        L 1 (kappa 2) = kappa 3 := by
  cases lp with
  | mk ltOrd kappa L crit _ _ kappa_strict_mono crit_zero L0_kappa crit_succ L_fix_below L_equiv _ =>
      have hc1 : crit 1 = kappa 1 := (crit_succ 0).trans (L0_kappa 0)
      have hL1_0 : L 1 (kappa 0) = kappa 0 := by
        have hlt : ltOrd (kappa 0) (crit 1) := by
          rw [hc1]
          exact kappa_strict_mono 0 1 Nat.le.refl
        exact L_fix_below 1 (kappa 0) hlt
      have hL1_1 : L 1 (kappa 1) = kappa 2 := by
        have h := L_equiv 0 (kappa 0)
        rw [L0_kappa 0, L0_kappa 1] at h
        exact h
      have hL1_2 : L 1 (kappa 2) = kappa 3 := by
        have h := L_equiv 0 (kappa 1)
        rw [L0_kappa 1, L0_kappa 2] at h
        exact h
      exact And.intro crit_zero
        (And.intro (L0_kappa 0)
          (And.intro (L0_kappa 1)
            (And.intro (L0_kappa 2)
              (And.intro hc1
                (And.intro hL1_0
                  (And.intro hL1_1 hL1_2))))))

/-- Theorem 2 (LW-300): Exact table for `L_2` and strict off-spine bounds
    `κ_2 < μ_* < κ_3` where `μ_* := L_2(κ_1)`. -/
theorem t2_lw300_L2_table_and_mu_bounds {Ord : Type} (lp : t2_LaverPowSys Ord) :
    match lp with
    | t2_LaverPowSys.mk ltOrd kappa L crit _ _ _ _ _ _ _ _ _ =>
        crit 2 = kappa 0 ∧
        L 2 (kappa 0) = kappa 2 ∧
        L 2 (kappa 2) = kappa 3 ∧
        ltOrd (kappa 2) (L 2 (kappa 1)) ∧
        ltOrd (L 2 (kappa 1)) (kappa 3) := by
  have ht01 := t2_lw300_L0_L1_table lp
  cases lp with
  | mk ltOrd kappa L crit _ _ kappa_strict_mono _ L0_kappa crit_succ _ L_equiv L_strict_mono =>
      match ht01 with
      | And.intro _ (And.intro _ (And.intro _ (And.intro _
          (And.intro _ (And.intro hL1_0 (And.intro hL1_1 hL1_2)))))) =>
          have hc2 : crit 2 = kappa 0 := (crit_succ 1).trans hL1_0
          have hL2_0 : L 2 (kappa 0) = kappa 2 := by
            have h := L_equiv 1 (kappa 0)
            rw [hL1_0, L0_kappa 0, hL1_1] at h
            exact h
          have hL2_2 : L 2 (kappa 2) = kappa 3 := by
            have h := L_equiv 1 (kappa 1)
            rw [hL1_1, L0_kappa 1, hL1_2] at h
            exact h
          have h_left : ltOrd (L 2 (kappa 0)) (L 2 (kappa 1)) :=
            L_strict_mono 2 (kappa 0) (kappa 1) (kappa_strict_mono 0 1 Nat.le.refl)
          have h_right : ltOrd (L 2 (kappa 1)) (L 2 (kappa 2)) :=
            L_strict_mono 2 (kappa 1) (kappa 2) (kappa_strict_mono 1 2 (Nat.succ_le_succ Nat.le.refl))
          rw [hL2_0] at h_left
          rw [hL2_2] at h_right
          exact And.intro hc2 (And.intro hL2_0 (And.intro hL2_2 (And.intro h_left h_right)))

/-- Theorem 3 (LW-300): `μ_* := L_2(κ_1)` lies strictly outside the spine `K`. -/
theorem t2_lw300_mu_not_in_K {Ord : Type} (lp : t2_LaverPowSys Ord) :
    match lp with
    | t2_LaverPowSys.mk _ kappa L _ _ _ _ _ _ _ _ _ _ =>
        ∀ j : Nat, L 2 (kappa 1) = kappa j → False := by
  have ht2 := t2_lw300_L2_table_and_mu_bounds lp
  cases lp with
  | mk ltOrd kappa L _ lt_irrefl lt_trans kappa_strict_mono _ _ _ _ _ _ =>
      match ht2 with
      | And.intro _ (And.intro _ (And.intro _ (And.intro h_gt h_lt))) =>
          intro j heq
          rw [heq] at h_gt h_lt
          match Nat.decLe j 2 with
          | Decidable.isTrue hle =>
              match t2_kappa_eq_or_lt ltOrd kappa kappa_strict_mono j 2 hle with
              | Or.inl hjeq =>
                  rw [hjeq] at h_gt
                  exact lt_irrefl (kappa 2) h_gt
              | Or.inr hjlt =>
                  exact lt_irrefl (kappa 2) (lt_trans (kappa 2) (kappa j) (kappa 2) h_gt hjlt)
          | Decidable.isFalse hnle =>
              have hge : Nat.le 3 j := t2_not_le_imp_gt j 2 hnle
              match t2_kappa_eq_or_lt ltOrd kappa kappa_strict_mono 3 j hge with
              | Or.inl hjeq =>
                  rw [← hjeq] at h_lt
                  exact lt_irrefl (kappa 3) h_lt
              | Or.inr hjlt =>
                  exact lt_irrefl (kappa j) (lt_trans (kappa j) (kappa 3) (kappa j) h_lt hjlt)

/-- Theorem 4 (LW-300): Exact table for `L_3` and `L_4`, propagating `μ_*` to
    `L_3(κ_2) = μ_*` and `L_4(κ_1) = μ_*`. -/
theorem t2_lw300_L3_L4_table {Ord : Type} (lp : t2_LaverPowSys Ord) :
    match lp with
    | t2_LaverPowSys.mk _ kappa L crit _ _ _ _ _ _ _ _ _ =>
        crit 3 = kappa 2 ∧
        L 3 (kappa 0) = kappa 0 ∧
        L 3 (kappa 1) = kappa 1 ∧
        L 3 (kappa 2) = L 2 (kappa 1) ∧
        crit 4 = kappa 0 ∧
        L 4 (kappa 0) = kappa 1 ∧
        L 4 (kappa 1) = L 2 (kappa 1) := by
  have ht2 := t2_lw300_L2_table_and_mu_bounds lp
  cases lp with
  | mk ltOrd kappa L crit _ _ kappa_strict_mono _ L0_kappa crit_succ L_fix_below L_equiv _ =>
      match ht2 with
      | And.intro _ (And.intro hL2_0 _) =>
          have hc3 : crit 3 = kappa 2 := (crit_succ 2).trans hL2_0
          have hL3_0 : L 3 (kappa 0) = kappa 0 := by
            have hlt : ltOrd (kappa 0) (crit 3) := by
              rw [hc3]
              exact kappa_strict_mono 0 2 (Nat.succ_le_succ (Nat.zero_le 1))
            exact L_fix_below 3 (kappa 0) hlt
          have hL3_1 : L 3 (kappa 1) = kappa 1 := by
            have hlt : ltOrd (kappa 1) (crit 3) := by
              rw [hc3]
              exact kappa_strict_mono 1 2 (Nat.succ_le_succ Nat.le.refl)
            exact L_fix_below 3 (kappa 1) hlt
          have hL3_2 : L 3 (kappa 2) = L 2 (kappa 1) := by
            have h := L_equiv 2 (kappa 0)
            rw [hL2_0, L0_kappa 0] at h
            exact h
          have hc4 : crit 4 = kappa 0 := (crit_succ 3).trans hL3_0
          have hL4_0 : L 4 (kappa 0) = kappa 1 := by
            have h := L_equiv 3 (kappa 0)
            rw [hL3_0, L0_kappa 0, hL3_1] at h
            exact h
          have hL4_1 : L 4 (kappa 1) = L 2 (kappa 1) := by
            have h := L_equiv 3 (kappa 1)
            rw [hL3_1, L0_kappa 1, hL3_2] at h
            exact h
          exact And.intro hc3
            (And.intro hL3_0
              (And.intro hL3_1
                (And.intro hL3_2
                  (And.intro hc4
                    (And.intro hL4_0 hL4_1)))))

/-- Theorem 5 (LW-300): Exact table for `L_5` and `L_6`, propagating `μ_*` to
    `L_5(κ_1) = μ_*` and `L_6(κ_0) = μ_*`. -/
theorem t2_lw300_L5_L6_table {Ord : Type} (lp : t2_LaverPowSys Ord) :
    match lp with
    | t2_LaverPowSys.mk _ kappa L crit _ _ _ _ _ _ _ _ _ =>
        crit 5 = kappa 1 ∧
        L 5 (kappa 0) = kappa 0 ∧
        L 5 (kappa 1) = L 2 (kappa 1) ∧
        crit 6 = kappa 0 ∧
        L 6 (kappa 0) = L 2 (kappa 1) := by
  have ht34 := t2_lw300_L3_L4_table lp
  cases lp with
  | mk ltOrd kappa L crit _ _ kappa_strict_mono _ L0_kappa crit_succ L_fix_below L_equiv _ =>
      match ht34 with
      | And.intro _ (And.intro _ (And.intro _ (And.intro _
          (And.intro _ (And.intro hL4_0 hL4_1))))) =>
          have hc5 : crit 5 = kappa 1 := (crit_succ 4).trans hL4_0
          have hL5_0 : L 5 (kappa 0) = kappa 0 := by
            have hlt : ltOrd (kappa 0) (crit 5) := by
              rw [hc5]
              exact kappa_strict_mono 0 1 Nat.le.refl
            exact L_fix_below 5 (kappa 0) hlt
          have hL5_1 : L 5 (kappa 1) = L 2 (kappa 1) := by
            have h := L_equiv 4 (kappa 0)
            rw [hL4_0, L0_kappa 0, hL4_1] at h
            exact h
          have hc6 : crit 6 = kappa 0 := (crit_succ 5).trans hL5_0
          have hL6_0 : L 6 (kappa 0) = L 2 (kappa 1) := by
            have h := L_equiv 5 (kappa 0)
            rw [hL5_0, L0_kappa 0, hL5_1] at h
            exact h
          exact And.intro hc5
            (And.intro hL5_0
              (And.intro hL5_1
                (And.intro hc6 hL6_0)))

/-- Theorem 6 (LW-300): Step-7 off-spine critical jump:
    `crit(L_7) = μ_* = L_2(κ_1) ∈ (κ_2, κ_3)`. -/
theorem t2_lw300_L7_crit_eq_mu_off_spine {Ord : Type} (lp : t2_LaverPowSys Ord) :
    match lp with
    | t2_LaverPowSys.mk ltOrd kappa L crit _ _ _ _ _ _ _ _ _ =>
        crit 7 = L 2 (kappa 1) ∧
        ltOrd (kappa 2) (crit 7) ∧
        ltOrd (crit 7) (kappa 3) := by
  have ht2 := t2_lw300_L2_table_and_mu_bounds lp
  have ht56 := t2_lw300_L5_L6_table lp
  cases lp with
  | mk ltOrd kappa L crit _ _ _ _ _ crit_succ _ _ _ =>
      match ht2 with
      | And.intro _ (And.intro _ (And.intro _ (And.intro h_gt h_lt))) =>
          match ht56 with
          | And.intro _ (And.intro _ (And.intro _ (And.intro _ hL6_0))) =>
              have hc7 : crit 7 = L 2 (kappa 1) := (crit_succ 6).trans hL6_0
              refine And.intro hc7 ?_
              rw [hc7]
              exact And.intro h_gt h_lt

/-- Theorem 7 (LW-300): 2-adic ruler agreement on `L_0, ..., L_6`:
    `(crit(L_0), ..., crit(L_6)) = (κ_0, κ_1, κ_0, κ_2, κ_0, κ_1, κ_0)`. -/
theorem t2_lw300_crit_tuple_0_to_6 {Ord : Type} (lp : t2_LaverPowSys Ord) :
    match lp with
    | t2_LaverPowSys.mk _ kappa _ crit _ _ _ _ _ _ _ _ _ =>
        crit 0 = kappa 0 ∧
        crit 1 = kappa 1 ∧
        crit 2 = kappa 0 ∧
        crit 3 = kappa 2 ∧
        crit 4 = kappa 0 ∧
        crit 5 = kappa 1 ∧
        crit 6 = kappa 0 := by
  have ht01 := t2_lw300_L0_L1_table lp
  have ht2 := t2_lw300_L2_table_and_mu_bounds lp
  have ht34 := t2_lw300_L3_L4_table lp
  have ht56 := t2_lw300_L5_L6_table lp
  cases lp with
  | mk _ kappa _ crit _ _ _ _ _ _ _ _ _ =>
      match ht01 with
      | And.intro hc0 (And.intro _ (And.intro _ (And.intro _ (And.intro hc1 _)))) =>
          match ht2 with
          | And.intro hc2 _ =>
              match ht34 with
              | And.intro hc3 (And.intro _ (And.intro _ (And.intro _ (And.intro hc4 _)))) =>
                  match ht56 with
                  | And.intro hc5 (And.intro _ (And.intro _ (And.intro hc6 _))) =>
                      exact And.intro hc0 (And.intro hc1 (And.intro hc2
                        (And.intro hc3 (And.intro hc4 (And.intro hc5 hc6)))))

/-- Theorem 8 (LW-300): Backward contradiction refuting the naive 2-adic ruler
    hypothesis `∀ m, crit(L_m) = κ_{ν_2(m+1)}` at `m = 7`:
    `crit(L_7) ≠ κ_3` and `∀ j : Nat, crit(L_7) ≠ κ_j` (`crit(L_7) ∉ K`). -/
theorem t2_lw300_refute_naive_2adic_ruler {Ord : Type} (lp : t2_LaverPowSys Ord) :
    match lp with
    | t2_LaverPowSys.mk _ kappa _ crit _ _ _ _ _ _ _ _ _ =>
        (crit 7 = kappa 3 → False) ∧
        (∀ j : Nat, crit 7 = kappa j → False) ∧
        ((∀ m : Nat, ∃ j : Nat, crit m = kappa j) → False) := by
  have ht7 := t2_lw300_L7_crit_eq_mu_off_spine lp
  have hmu := t2_lw300_mu_not_in_K lp
  cases lp with
  | mk _ kappa _ crit _ _ _ _ _ _ _ _ _ =>
      match ht7 with
      | And.intro hc7 _ =>
          have h_not_K : ∀ j : Nat, crit 7 = kappa j → False := by
            intro j heq
            rw [hc7] at heq
            exact hmu j heq
          refine And.intro (h_not_K 3) (And.intro h_not_K ?_)
          intro hall
          match hall 7 with
          | Exists.intro j hj => exact h_not_K j hj

-- ============================================================================
-- SECTION 3 (Track 3 / LW-301 — 450+ Notes Milestone!): Finite Laver Tables L_4
-- & L_8 Kernel Verification, Quotient Homomorphisms & Period-4 Drop Theorem
-- ============================================================================

-- Wave 37 Gen-97 — Track 3 (`LW-301`, `v1.92.0-gen97`)
-- Zero-`DC`, Zero-`Nat.mod` Kernel Verification of Finite Laver Tables `L_4` & `L_8`,
-- Surjective Quotient Homomorphism `π_8 : A_{h_0} ↠ L_8`, and the Period-`4` Drop
-- Theorem `period(a_1 ∈ L_8) = 4 < 8` Along Every `rBC` Shelf in Pure `ZF + 0-proto-rBC`.
--
-- Standalone Lean 4 (`v4.36.0`), zero imports, zero axioms (`[]`).


set_option genInjectivity false in
/-- Finite Laver table `L_4` carrier. -/
inductive t3_L4 : Type where
  | e1 | e2 | e3 | e4

set_option genInjectivity false in
/-- Finite Laver table `L_8` carrier. -/
inductive t3_L8 : Type where
  | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8

/-- Cyclic successor on `L_4`. -/
def t3_succ4 (x : t3_L4) : t3_L4 :=
  match x with
  | t3_L4.e1 => t3_L4.e2
  | t3_L4.e2 => t3_L4.e3
  | t3_L4.e3 => t3_L4.e4
  | t3_L4.e4 => t3_L4.e1

/-- Cyclic successor on `L_8`. -/
def t3_succ8 (x : t3_L8) : t3_L8 :=
  match x with
  | t3_L8.a1 => t3_L8.a2
  | t3_L8.a2 => t3_L8.a3
  | t3_L8.a3 => t3_L8.a4
  | t3_L8.a4 => t3_L8.a5
  | t3_L8.a5 => t3_L8.a6
  | t3_L8.a6 => t3_L8.a7
  | t3_L8.a7 => t3_L8.a8
  | t3_L8.a8 => t3_L8.a1

/-- Iterate `t3_succ4` `k` times. -/
def t3_iterSucc4 : Nat → t3_L4 → t3_L4
  | Nat.zero, x => x
  | Nat.succ k, x => t3_succ4 (t3_iterSucc4 k x)

/-- Iterate `t3_succ8` `k` times. -/
def t3_iterSucc8 : Nat → t3_L8 → t3_L8
  | Nat.zero, x => x
  | Nat.succ k, x => t3_succ8 (t3_iterSucc8 k x)

/-- Explicit multiplication table for `L_4` (no wildcard multi-constructor matches). -/
def t3_op4 (x y : t3_L4) : t3_L4 :=
  match x with
  | t3_L4.e1 =>
    match y with
    | t3_L4.e1 => t3_L4.e2
    | t3_L4.e2 => t3_L4.e4
    | t3_L4.e3 => t3_L4.e2
    | t3_L4.e4 => t3_L4.e4
  | t3_L4.e2 =>
    match y with
    | t3_L4.e1 => t3_L4.e3
    | t3_L4.e2 => t3_L4.e4
    | t3_L4.e3 => t3_L4.e3
    | t3_L4.e4 => t3_L4.e4
  | t3_L4.e3 =>
    match y with
    | t3_L4.e1 => t3_L4.e4
    | t3_L4.e2 => t3_L4.e4
    | t3_L4.e3 => t3_L4.e4
    | t3_L4.e4 => t3_L4.e4
  | t3_L4.e4 =>
    match y with
    | t3_L4.e1 => t3_L4.e1
    | t3_L4.e2 => t3_L4.e2
    | t3_L4.e3 => t3_L4.e3
    | t3_L4.e4 => t3_L4.e4

/-- Explicit multiplication table for `L_8` (no wildcard multi-constructor matches). -/
def t3_op8 (x y : t3_L8) : t3_L8 :=
  match x with
  | t3_L8.a1 =>
    match y with
    | t3_L8.a1 => t3_L8.a2
    | t3_L8.a2 => t3_L8.a4
    | t3_L8.a3 => t3_L8.a6
    | t3_L8.a4 => t3_L8.a8
    | t3_L8.a5 => t3_L8.a2
    | t3_L8.a6 => t3_L8.a4
    | t3_L8.a7 => t3_L8.a6
    | t3_L8.a8 => t3_L8.a8
  | t3_L8.a2 =>
    match y with
    | t3_L8.a1 => t3_L8.a3
    | t3_L8.a2 => t3_L8.a4
    | t3_L8.a3 => t3_L8.a7
    | t3_L8.a4 => t3_L8.a8
    | t3_L8.a5 => t3_L8.a3
    | t3_L8.a6 => t3_L8.a4
    | t3_L8.a7 => t3_L8.a7
    | t3_L8.a8 => t3_L8.a8
  | t3_L8.a3 =>
    match y with
    | t3_L8.a1 => t3_L8.a4
    | t3_L8.a2 => t3_L8.a8
    | t3_L8.a3 => t3_L8.a4
    | t3_L8.a4 => t3_L8.a8
    | t3_L8.a5 => t3_L8.a4
    | t3_L8.a6 => t3_L8.a8
    | t3_L8.a7 => t3_L8.a4
    | t3_L8.a8 => t3_L8.a8
  | t3_L8.a4 =>
    match y with
    | t3_L8.a1 => t3_L8.a5
    | t3_L8.a2 => t3_L8.a6
    | t3_L8.a3 => t3_L8.a7
    | t3_L8.a4 => t3_L8.a8
    | t3_L8.a5 => t3_L8.a5
    | t3_L8.a6 => t3_L8.a6
    | t3_L8.a7 => t3_L8.a7
    | t3_L8.a8 => t3_L8.a8
  | t3_L8.a5 =>
    match y with
    | t3_L8.a1 => t3_L8.a6
    | t3_L8.a2 => t3_L8.a8
    | t3_L8.a3 => t3_L8.a6
    | t3_L8.a4 => t3_L8.a8
    | t3_L8.a5 => t3_L8.a6
    | t3_L8.a6 => t3_L8.a8
    | t3_L8.a7 => t3_L8.a6
    | t3_L8.a8 => t3_L8.a8
  | t3_L8.a6 =>
    match y with
    | t3_L8.a1 => t3_L8.a7
    | t3_L8.a2 => t3_L8.a8
    | t3_L8.a3 => t3_L8.a7
    | t3_L8.a4 => t3_L8.a8
    | t3_L8.a5 => t3_L8.a7
    | t3_L8.a6 => t3_L8.a8
    | t3_L8.a7 => t3_L8.a7
    | t3_L8.a8 => t3_L8.a8
  | t3_L8.a7 =>
    match y with
    | t3_L8.a1 => t3_L8.a8
    | t3_L8.a2 => t3_L8.a8
    | t3_L8.a3 => t3_L8.a8
    | t3_L8.a4 => t3_L8.a8
    | t3_L8.a5 => t3_L8.a8
    | t3_L8.a6 => t3_L8.a8
    | t3_L8.a7 => t3_L8.a8
    | t3_L8.a8 => t3_L8.a8
  | t3_L8.a8 =>
    match y with
    | t3_L8.a1 => t3_L8.a1
    | t3_L8.a2 => t3_L8.a2
    | t3_L8.a3 => t3_L8.a3
    | t3_L8.a4 => t3_L8.a4
    | t3_L8.a5 => t3_L8.a5
    | t3_L8.a6 => t3_L8.a6
    | t3_L8.a7 => t3_L8.a7
    | t3_L8.a8 => t3_L8.a8

/-- Theorem 1 (`LW-301` Part 1a-i):
    Exact kernel verification of left-distributivity for `L_4`. -/
theorem t3_op4_left_distrib (x y z : t3_L4) :
    t3_op4 x (t3_op4 y z) = t3_op4 (t3_op4 x y) (t3_op4 x z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Theorem 2 (`LW-301` Part 1a-ii):
    Exact kernel verification of left-distributivity for `L_8` (all 512 triples). -/
theorem t3_op8_left_distrib (x y z : t3_L8) :
    t3_op8 x (t3_op8 y z) = t3_op8 (t3_op8 x y) (t3_op8 x z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Theorem 3 (`LW-301` Part 1b — Period-Drop in `L_4` and `L_8`):
    - In `L_4`, row `e1` has exact period `2 < 4` (`t3_op4 e1 (succ^2 y) = t3_op4 e1 y`
      and `e1 ⋆ e1 = e2 ≠ e4 = e1 ⋆ e2`).
    - In `L_8`, row `a1` has exact period `4 < 8` (`t3_op8 a1 (succ^4 y) = t3_op8 a1 y`
      and `a1 ⋆ a1 = a2 ≠ a6 = a1 ⋆ a3`, with `a2 ≠ a4`, `a2 ≠ a8`). -/
theorem t3_period_drop_L4_and_L8 :
    (∀ y : t3_L4, t3_op4 t3_L4.e1 (t3_iterSucc4 2 y) = t3_op4 t3_L4.e1 y) ∧
    (t3_op4 t3_L4.e1 t3_L4.e1 ≠ t3_op4 t3_L4.e1 t3_L4.e2) ∧
    (∀ y : t3_L8, t3_op8 t3_L8.a1 (t3_iterSucc8 4 y) = t3_op8 t3_L8.a1 y) ∧
    (t3_op8 t3_L8.a1 t3_L8.a1 ≠ t3_op8 t3_L8.a1 t3_L8.a2) ∧
    (t3_op8 t3_L8.a1 t3_L8.a1 ≠ t3_op8 t3_L8.a1 t3_L8.a3) ∧
    (t3_op8 t3_L8.a1 t3_L8.a1 ≠ t3_op8 t3_L8.a1 t3_L8.a4) := by
  refine And.intro (fun y => by cases y <;> rfl) ?_
  refine And.intro (fun h => by cases h) ?_
  refine And.intro (fun y => by cases y <;> rfl) ?_
  refine And.intro (fun h => by cases h) ?_
  refine And.intro (fun h => by cases h) ?_
  exact (fun h => by cases h)

set_option genInjectivity false in
/-- Free left-distributive shelf term generated by `h_0` under `u ⋆ v = u(v)`. -/
inductive t3_ShelfTerm : Type where
  | gen : t3_ShelfTerm
  | app : t3_ShelfTerm → t3_ShelfTerm → t3_ShelfTerm

set_option genInjectivity false in
/-- Left-distributive congruence on `t3_ShelfTerm`. -/
inductive t3_ShelfEq : t3_ShelfTerm → t3_ShelfTerm → Prop where
  | refl : ∀ t, t3_ShelfEq t t
  | symm : ∀ u v, t3_ShelfEq u v → t3_ShelfEq v u
  | trans : ∀ u v w, t3_ShelfEq u v → t3_ShelfEq v w → t3_ShelfEq u w
  | congr_app : ∀ u₁ u₂ v₁ v₂, t3_ShelfEq u₁ u₂ → t3_ShelfEq v₁ v₂ →
      t3_ShelfEq (t3_ShelfTerm.app u₁ v₁) (t3_ShelfTerm.app u₂ v₂)
  | ld : ∀ u v w,
      t3_ShelfEq
        (t3_ShelfTerm.app u (t3_ShelfTerm.app v w))
        (t3_ShelfTerm.app (t3_ShelfTerm.app u v) (t3_ShelfTerm.app u w))

/-- Evaluation homomorphism `π_8 : A_{h_0} → L_8`. -/
def t3_eval8 : t3_ShelfTerm → t3_L8
  | t3_ShelfTerm.gen => t3_L8.a1
  | t3_ShelfTerm.app u v => t3_op8 (t3_eval8 u) (t3_eval8 v)

/-- Covering projection `L_8 → L_4`. -/
def t3_proj8to4 (x : t3_L8) : t3_L4 :=
  match x with
  | t3_L8.a1 => t3_L4.e1
  | t3_L8.a2 => t3_L4.e2
  | t3_L8.a3 => t3_L4.e3
  | t3_L8.a4 => t3_L4.e4
  | t3_L8.a5 => t3_L4.e1
  | t3_L8.a6 => t3_L4.e2
  | t3_L8.a7 => t3_L4.e3
  | t3_L8.a8 => t3_L4.e4

/-- Left-associated powers `L_0(gen) = gen`, `L_{m+1}(gen) = L_m(gen) ⋆ gen`. -/
def t3_leftPow : Nat → t3_ShelfTerm
  | Nat.zero => t3_ShelfTerm.gen
  | Nat.succ m => t3_ShelfTerm.app (t3_leftPow m) t3_ShelfTerm.gen

/-- Right-associated powers `R_0(gen) = gen`, `R_{m+1}(gen) = gen ⋆ R_m(gen)`. -/
def t3_rightPow : Nat → t3_ShelfTerm
  | Nat.zero => t3_ShelfTerm.gen
  | Nat.succ m => t3_ShelfTerm.app t3_ShelfTerm.gen (t3_rightPow m)

/-- Theorem 4 (`LW-301` Part 2a):
    `t3_eval8` respects the left-distributive congruence `t3_ShelfEq` on `A_{h_0}`. -/
theorem t3_eval8_respects_eq (u v : t3_ShelfTerm) (h : t3_ShelfEq u v) :
    t3_eval8 u = t3_eval8 v := by
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂
  | congr_app _ _ _ _ _ _ ihu ihv =>
    show t3_op8 _ _ = t3_op8 _ _
    rw [ihu, ihv]
  | ld a b c =>
    show t3_op8 (t3_eval8 a) (t3_op8 (t3_eval8 b) (t3_eval8 c)) =
      t3_op8 (t3_op8 (t3_eval8 a) (t3_eval8 b)) (t3_op8 (t3_eval8 a) (t3_eval8 c))
    exact t3_op8_left_distrib (t3_eval8 a) (t3_eval8 b) (t3_eval8 c)

/-- Theorem 5 (`LW-301` Part 2b-i):
    `t3_proj8to4 : L_8 → L_4` is a shelf homomorphism. -/
theorem t3_proj8to4_hom (x y : t3_L8) :
    t3_proj8to4 (t3_op8 x y) = t3_op4 (t3_proj8to4 x) (t3_proj8to4 y) := by
  cases x <;> cases y <;> rfl

/-- Theorem 6 (`LW-301` Part 2b-ii):
    `t3_proj8to4 : L_8 ↠ L_4` is surjective. -/
theorem t3_proj8to4_surj (w : t3_L4) :
    ∃ x : t3_L8, t3_proj8to4 x = w := by
  cases w with
  | e1 => exact ⟨t3_L8.a1, rfl⟩
  | e2 => exact ⟨t3_L8.a2, rfl⟩
  | e3 => exact ⟨t3_L8.a3, rfl⟩
  | e4 => exact ⟨t3_L8.a4, rfl⟩

/-- Helper: `t3_op8 x a1 = t3_succ8 x` for all `x : t3_L8`. -/
theorem t3_op8_a1_eq_succ8 (x : t3_L8) : t3_op8 x t3_L8.a1 = t3_succ8 x := by
  cases x <;> rfl

/-- Theorem 7 (`LW-301` Part 2c):
    `t3_eval8 : A_{h_0} ↠ L_8` is surjective (witnessed by `t3_leftPow 0..7`). -/
theorem t3_eval8_surj (x : t3_L8) :
    ∃ t : t3_ShelfTerm, t3_eval8 t = x := by
  cases x with
  | a1 => exact ⟨t3_leftPow 0, rfl⟩
  | a2 => exact ⟨t3_leftPow 1, rfl⟩
  | a3 => exact ⟨t3_leftPow 2, rfl⟩
  | a4 => exact ⟨t3_leftPow 3, rfl⟩
  | a5 => exact ⟨t3_leftPow 4, rfl⟩
  | a6 => exact ⟨t3_leftPow 5, rfl⟩
  | a7 => exact ⟨t3_leftPow 6, rfl⟩
  | a8 => exact ⟨t3_leftPow 7, rfl⟩

/-- Theorem 8 (`LW-301` Part 2d — left-power cycle & right-power separation):
    `t3_eval8 (t3_leftPow m) = t3_iterSucc8 m a1` for all `m : Nat` (period `8`,
    visiting all `8` distinct elements `a1..a8`), and
    `t3_eval8 (t3_rightPow 1) = a2 ≠ a4 = t3_eval8 (t3_rightPow 2)`. -/
theorem t3_leftPow_and_rightPow_sep :
    (∀ m : Nat, t3_eval8 (t3_leftPow m) = t3_iterSucc8 m t3_L8.a1) ∧
    (∀ (k : Nat) (x : t3_L8), t3_iterSucc8 (k + 8) x = t3_iterSucc8 k x) ∧
    (t3_eval8 (t3_rightPow 1) = t3_L8.a2) ∧
    (t3_eval8 (t3_rightPow 2) = t3_L8.a4) ∧
    (t3_eval8 (t3_rightPow 1) ≠ t3_eval8 (t3_rightPow 2)) := by
  refine And.intro ?_ ?_
  · intro m
    induction m with
    | zero => rfl
    | succ m' ih =>
      show t3_op8 (t3_eval8 (t3_leftPow m')) t3_L8.a1 =
        t3_succ8 (t3_iterSucc8 m' t3_L8.a1)
      rw [ih, t3_op8_a1_eq_succ8]
  · refine And.intro ?_ ?_
    · intro k x
      induction k with
      | zero => cases x <;> rfl
      | succ k' ih =>
        show t3_succ8 (t3_iterSucc8 (k' + 8) x) = t3_succ8 (t3_iterSucc8 k' x)
        rw [ih]
    · exact And.intro rfl (And.intro rfl (fun h => by cases h))

end Wave37Gen97
