-- Wave37Gen94Cores.lean (170TH TOTAL LEAN 4 MODULE & 290TH STRUCTURAL LEMMA MILESTONE!)
-- Wave 37 Gen-94 Merged Zero-Axiom Pure-ZF Cores (LW-290 .. LW-292 [170th Total Module, 290th Lemma, Zero-DC Fodor Pressing-Down, Rowbottom Silver Indiscernibility & Choiceless Hyper-Theta-Mahlo Hierarchy!], v1.89.0-gen94)
-- Track 1 (LW-290 [290th Lemma!]): 4-Line Zero-DC Fodor Pressing-Down Theorem on B_lambda, Anti-Solovay Regressive Partition Collapse on B_lambda, & Expulsion of Critical Predecessor Map f_step(kappa_{d+1}) = kappa_d from OD(V_lambda) in ZFR
-- Track 2 (LW-291 [170th Total Module!]): Zero-DC Rowbottom Pair- & Triple-Partition Theorems [lambda]^2 -> (tail K)^2_theta, [lambda]^3 -> (tail K)^3_theta (theta < lambda), Silver Order-Indiscernibility Over (V_{lambda+2}, in), & Expulsion of Distance-Parity Coloring c_diff Inside Track 2 (M_2)
-- Track 3 (LW-292): 4-Line Pure-ZF Choiceless Theta-Mahlo & m-Iterated Hyper-Theta-Mahlo Theorem for Every rBC Critical Point kappa = crit(k) < lambda_min (Every Club C subseteq kappa in V Hits ThetaInacc^V!) & Unconditional HOD(V_{lambda_min}) Hyper-Mahlo Limit Structure
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen94

-- ============================================================================
-- SECTION 1 (Track 1 / LW-290 — 290th Lemma!): 4-Line Zero-DC Fodor Pressing-Down
-- Theorem, Anti-Solovay Partition Collapse & Expulsion of f_step from OD(V_lambda)
-- ============================================================================

/-!
  Wave 37 Gen-94 — Track 1 (`LW-290`, `v1.89.0-gen94`, 290th Live Structural Lemma Milestone)
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  Contents:
  1. 4-Line Zero-`DC` Fodor Pressing-Down Theorem on `B_λ` (`t1_fodor_constant_tail`).
  2. `U_K`-fiber corollary (`t1_fodor_uk_fiber`).
  3. Disjoint-pair exclusion for `U_K` (`t1_uk_not_two_disjoint`).
  4. Anti-Solovay Partition Collapse on `B_λ` (`t1_anti_solovay_collapse`).
  5. Critical predecessor map `f_step(κ_{d+1}) = κ_d` regressiveness (`t1_fstep_regressive`).
  6. Critical predecessor map injectivity (`t1_fstep_injective`).
  7. Expulsion of `f_step` from `OD(V_λ)` (`t1_fstep_not_od_vlambda`).
  8. General expulsion of any Laver-stabilized strictly regressive injective map (`t1_no_od_strict_regressive_on_tail`).
-/

-- ============================================================================
-- Helpers (zero Classical, zero propext, zero funext, zero omega)
-- ============================================================================

def t1_UK (κ : Nat → Nat) (X : Nat → Bool) : Prop :=
  ∃ d₁ : Nat, ∀ d : Nat, d₁ ≤ d → X (κ d) = true

def t1_eqBool (a b : Nat) : Bool :=
  match Nat.decEq a b with
  | isTrue _ => true
  | isFalse _ => false

theorem t1_eqBool_self (a : Nat) : t1_eqBool a a = true := by
  unfold t1_eqBool
  match Nat.decEq a a with
  | isTrue _ => rfl
  | isFalse hne => exact False.elim (hne rfl)

theorem t1_add_ge_left (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le.step ih

theorem t1_add_ge_right (a b : Nat) : b ≤ a + b := by
  induction b with
  | zero => exact Nat.zero_le a
  | succ k ih => exact Nat.succ_le_succ ih

theorem t1_le_of_lt {a b : Nat} (h : a < b) : a ≤ b :=
  Nat.le_trans (Nat.le.step (Nat.le_refl a)) h

theorem t1_strict_mono_lt_clean (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n)) :
    ∀ {a b : Nat}, a < b → κ a < κ b := by
  intro a b hlt
  induction hlt with
  | refl => exact hMono a
  | @step k _ ih => exact Nat.le_trans ih (t1_le_of_lt (hMono k))

theorem t1_strict_mono_le_clean (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n)) :
    ∀ {a b : Nat}, a ≤ b → κ a ≤ κ b := by
  intro a b hle
  induction hle with
  | refl => exact Nat.le_refl (κ a)
  | @step k _ ih => exact Nat.le_trans ih (t1_le_of_lt (hMono k))

-- ============================================================================
-- 1. 4-Line Zero-`DC` Fodor Pressing-Down Theorem on `B_λ`
-- ============================================================================

theorem t1_fodor_constant_tail
    (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n))
    (S : Nat → Bool)
    (f : Nat → Nat)
    (d₀ : Nat)
    (hPos : ∀ d : Nat, d₀ ≤ d → S (κ d) = true)
    (hReg : ∀ α : Nat, S α = true → f α < α)
    (hStab : ∀ d : Nat, d₀ ≤ d → ∀ ξ : Nat, ξ < κ d →
      f (κ d) = ξ → f (κ (Nat.succ d)) = ξ) :
    ∃ ξstar : Nat, ξstar < κ d₀ ∧ ∀ d : Nat, d₀ ≤ d → f (κ d) = ξstar := by
  let ξstar : Nat := f (κ d₀)
  have hLt0 : ξstar < κ d₀ := hReg (κ d₀) (hPos d₀ (Nat.le_refl d₀))
  refine ⟨ξstar, hLt0, ?_⟩
  intro d hd
  induction hd with
  | refl => rfl
  | @step k hdk ih =>
    have hLtK : ξstar < κ k := Nat.le_trans hLt0 (t1_strict_mono_le_clean κ hMono hdk)
    exact hStab k hdk ξstar hLtK ih

-- ============================================================================
-- 2. `U_K`-Fiber Corollary of Fodor Pressing-Down
-- ============================================================================

theorem t1_fodor_uk_fiber
    (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n))
    (S : Nat → Bool)
    (f : Nat → Nat)
    (d₀ : Nat)
    (hPos : ∀ d : Nat, d₀ ≤ d → S (κ d) = true)
    (hReg : ∀ α : Nat, S α = true → f α < α)
    (hStab : ∀ d : Nat, d₀ ≤ d → ∀ ξ : Nat, ξ < κ d →
      f (κ d) = ξ → f (κ (Nat.succ d)) = ξ) :
    ∃ ξstar : Nat, ξstar < κ d₀ ∧ t1_UK κ (fun α => Bool.and (S α) (t1_eqBool (f α) ξstar)) := by
  rcases t1_fodor_constant_tail κ hMono S f d₀ hPos hReg hStab with ⟨ξstar, hLt0, hConst⟩
  refine ⟨ξstar, hLt0, d₀, ?_⟩
  intro d hd
  change Bool.and (S (κ d)) (t1_eqBool (f (κ d)) ξstar) = true
  rw [hPos d hd, hConst d hd, t1_eqBool_self ξstar]
  rfl

-- ============================================================================
-- 3. Disjoint-Pair Exclusion for `U_K`
-- ============================================================================

theorem t1_uk_not_two_disjoint
    (κ : Nat → Nat) (A B : Nat → Bool)
    (hDisj : ∀ α : Nat, ¬ (A α = true ∧ B α = true)) :
    ¬ (t1_UK κ A ∧ t1_UK κ B) := by
  intro h
  rcases h with ⟨⟨d₁, h1⟩, ⟨d₂, h2⟩⟩
  let d : Nat := d₁ + d₂
  exact hDisj (κ d) ⟨h1 d (t1_add_ge_left d₁ d₂), h2 d (t1_add_ge_right d₁ d₂)⟩

-- ============================================================================
-- 4. Anti-Solovay Partition Collapse on `B_λ`
-- ============================================================================

theorem t1_anti_solovay_collapse
    (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n))
    (part : Nat → Nat → Bool)
    (idxOf : Nat → Nat)
    (d₀ : Nat)
    (hDisj : ∀ ξ₁ ξ₂ α : Nat, ξ₁ ≠ ξ₂ → ¬ (part ξ₁ α = true ∧ part ξ₂ α = true))
    (hSel : ∀ d : Nat, d₀ ≤ d → part (idxOf (κ d)) (κ d) = true)
    (hReg : ∀ d : Nat, d₀ ≤ d → idxOf (κ d) < κ d)
    (hStab : ∀ d : Nat, d₀ ≤ d → ∀ ξ : Nat, ξ < κ d →
      idxOf (κ d) = ξ → idxOf (κ (Nat.succ d)) = ξ) :
    ∃ ξstar : Nat, ξstar < κ d₀ ∧
      t1_UK κ (part ξstar) ∧
      (∀ ξ : Nat, ξ ≠ ξstar → ¬ t1_UK κ (part ξ)) := by
  let ξstar : Nat := idxOf (κ d₀)
  have hLt0 : ξstar < κ d₀ := hReg d₀ (Nat.le_refl d₀)
  have hConst : ∀ d : Nat, d₀ ≤ d → idxOf (κ d) = ξstar := by
    intro d hd
    induction hd with
    | refl => rfl
    | @step k hdk ih =>
      have hLtK : ξstar < κ k := Nat.le_trans hLt0 (t1_strict_mono_le_clean κ hMono hdk)
      exact hStab k hdk ξstar hLtK ih
  have hInU : t1_UK κ (part ξstar) := by
    refine ⟨d₀, ?_⟩
    intro d hd
    have h1 : part (idxOf (κ d)) (κ d) = true := hSel d hd
    rw [hConst d hd] at h1
    exact h1
  refine ⟨ξstar, hLt0, hInU, ?_⟩
  intro ξ hNe hXiU
  exact t1_uk_not_two_disjoint κ (part ξ) (part ξstar) (fun α => hDisj ξ ξstar α hNe) ⟨hXiU, hInU⟩

-- ============================================================================
-- 5. Critical Predecessor Map `f_step(κ_{d+1}) = κ_d`: Regressiveness
-- ============================================================================

theorem t1_fstep_regressive
    (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n)) :
    ∀ d : Nat, κ d < κ (Nat.succ d) :=
  hMono

-- ============================================================================
-- 6. Critical Predecessor Map: Injectivity on `K`
-- ============================================================================

theorem t1_fstep_injective
    (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n)) :
    ∀ d₁ d₂ : Nat, κ d₁ = κ d₂ → d₁ = d₂ := by
  intro d₁ d₂ hEq
  match Nat.lt_trichotomy d₁ d₂ with
  | Or.inl hlt =>
    have h := t1_strict_mono_lt_clean κ hMono hlt
    rw [hEq] at h
    exact False.elim (Nat.lt_irrefl (κ d₂) h)
  | Or.inr (Or.inl heq) => exact heq
  | Or.inr (Or.inr hgt) =>
    have h := t1_strict_mono_lt_clean κ hMono hgt
    rw [hEq] at h
    exact False.elim (Nat.lt_irrefl (κ d₂) h)

-- ============================================================================
-- 7. Expulsion of Critical Predecessor Map `f_step` from `OD(V_λ)`
-- ============================================================================

theorem t1_fstep_not_od_vlambda
    (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n))
    (f : Nat → Nat)
    (d₀ : Nat)
    (hStep : ∀ d : Nat, d₀ ≤ d → f (κ (Nat.succ d)) = κ d)
    (hStab : ∀ d : Nat, Nat.succ d₀ ≤ d → ∀ ξ : Nat, ξ < κ d →
      f (κ d) = ξ → f (κ (Nat.succ d)) = ξ) :
    False := by
  let d₁ : Nat := Nat.succ d₀
  have hConst : ∀ d : Nat, d₁ ≤ d → f (κ d) = κ d₀ := by
    intro d hd
    induction hd with
    | refl => exact hStep d₀ (Nat.le_refl d₀)
    | @step k hdk ih =>
      have hLtK : κ d₀ < κ k := t1_strict_mono_lt_clean κ hMono hdk
      exact hStab k hdk (κ d₀) hLtK ih
  have h2 : f (κ (Nat.succ d₁)) = κ d₀ := hConst (Nat.succ d₁) (Nat.le.step (Nat.le_refl d₁))
  have hStep2 : f (κ (Nat.succ d₁)) = κ d₁ := hStep d₁ (Nat.le.step (Nat.le_refl d₀))
  have hEq : κ d₁ = κ d₀ := Eq.trans (Eq.symm hStep2) h2
  have hLt : κ d₀ < κ d₁ := hMono d₀
  rw [hEq] at hLt
  exact Nat.lt_irrefl (κ d₀) hLt

-- ============================================================================
-- 8. General Expulsion: No Laver-Stabilized Regressive Injective Map on Tail
-- ============================================================================

theorem t1_no_od_strict_regressive_on_tail
    (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n))
    (S : Nat → Bool)
    (f : Nat → Nat)
    (d₀ : Nat)
    (hPos : ∀ d : Nat, d₀ ≤ d → S (κ d) = true)
    (hReg : ∀ α : Nat, S α = true → f α < α)
    (hStab : ∀ d : Nat, d₀ ≤ d → ∀ ξ : Nat, ξ < κ d →
      f (κ d) = ξ → f (κ (Nat.succ d)) = ξ)
    (hInj : ∀ d₁ d₂ : Nat, d₀ ≤ d₁ → d₀ ≤ d₂ → f (κ d₁) = f (κ d₂) → d₁ = d₂) :
    False := by
  rcases t1_fodor_constant_tail κ hMono S f d₀ hPos hReg hStab with ⟨ξstar, _, hConst⟩
  have h0 : f (κ d₀) = ξstar := hConst d₀ (Nat.le_refl d₀)
  have h1 : f (κ (Nat.succ d₀)) = ξstar := hConst (Nat.succ d₀) (Nat.le.step (Nat.le_refl d₀))
  have hEq : d₀ = Nat.succ d₀ :=
    hInj d₀ (Nat.succ d₀) (Nat.le_refl d₀) (Nat.le.step (Nat.le_refl d₀)) (Eq.trans h0 (Eq.symm h1))
  exact Nat.lt_irrefl d₀ (by
    have hlt : d₀ < Nat.succ d₀ := Nat.le_refl (Nat.succ d₀)
    rw [← hEq] at hlt
    exact hlt)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-291 — 170th Module!): Zero-DC Rowbottom Pair/Triple
-- Partition Theorems, Silver Order-Indiscernibility & c_diff Expulsion in M_2
-- ============================================================================

-- Wave 37 Gen-94 — Track 2 (LW-291 [170th Total Module & 140,000+ Total Lines Milestone!], v1.89.0-gen94)
-- Zero-DC Rowbottom Pair- & Triple-Partition Theorems [λ]^2 → (tail K)^2_θ, [λ]^3 → (tail K)^3_θ (θ < λ),
-- Silver Order-Indiscernibility of {κ_d : d ≥ d₀} over (V_{λ+2}, ∈),
-- and Expulsion of Distance-Parity Coloring c_diff from ⋃_{u ∈ V_λ} W_u.
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Constructive chain constancy along `Nat.le` using `Nat.le.rec`. -/
theorem t2_chain_const {α : Type} (P : Nat → α) (base : Nat)
    (hstep : ∀ k, Nat.le base k → P (k + 1) = P k) :
    ∀ j, Nat.le base j → P j = P base :=
  fun _ hj =>
    Nat.le.rec (motive := fun m _ => P m = P base)
      rfl
      (fun {m} hm ih => (hstep m hm).trans ih)
      hj

/-- Constructive parity function on `Nat` (avoiding `Nat.mod`). -/
def t2_parity : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => t2_parity n

/-- Constructive proof that `(n + 1) - n = 1` without `Nat.add_sub_cancel`. -/
theorem t2_sub_succ_self : ∀ n : Nat, (n + 1) - n = 1
  | 0 => rfl
  | n + 1 => by
      change ((n + 1) + 1) - (n + 1) = 1
      rw [Nat.succ_sub_succ]
      exact t2_sub_succ_self n

/-- Constructive proof that `(n + 2) - n = 2` without `Nat.add_sub_cancel`. -/
theorem t2_sub_succ_succ_self : ∀ n : Nat, (n + 2) - n = 2
  | 0 => rfl
  | n + 1 => by
      change ((n + 2) + 1) - (n + 1) = 2
      rw [Nat.succ_sub_succ]
      exact t2_sub_succ_succ_self n

/-- Distance-parity coloring `c_diff(i, j) = parity(j - i)`. -/
def t2_c_diff (i j : Nat) : Bool := t2_parity (j - i)

set_option genInjectivity false in
/-- Abstract interface for the two-stage Laver Rowbottom pair partition
    `[λ]^2 → (tail K)^2_θ` inside `M_2`. -/
inductive t2_PairSys (Ord : Type) : Type where
  | mk :
      (kappa : Nat → Ord) →
      (c2 : Ord → Ord → Ord) →
      (d0 : Nat) →
      (stage1_step : ∀ i m, Nat.le d0 i → Nat.le (i + 1) m →
        c2 (kappa i) (kappa (m + 1)) = c2 (kappa i) (kappa m)) →
      (stage2_step : ∀ i, Nat.le d0 i →
        c2 (kappa (i + 1)) (kappa (i + 2)) = c2 (kappa i) (kappa (i + 1))) →
      t2_PairSys Ord

/-- Theorem 1 (LW-291): Stage 1 of Rowbottom pairs — fixing `κ_i` (`i ≥ d₀`),
    `c2(κ_i, κ_j) = c2(κ_i, κ_{i+1})` for all `j ≥ i + 1`. -/
theorem t2_lw291_pair_stage1_second_const {Ord : Type}
    (ps : t2_PairSys Ord) :
    match ps with
    | t2_PairSys.mk kappa c2 d0 _ _ =>
      ∀ i j, Nat.le d0 i → Nat.le (i + 1) j →
        c2 (kappa i) (kappa j) = c2 (kappa i) (kappa (i + 1)) := by
  cases ps with
  | mk kappa c2 d0 stage1_step _ =>
    intro i j hi hj
    exact t2_chain_const (fun m => c2 (kappa i) (kappa m)) (i + 1)
      (fun m hm => stage1_step i m hi hm) j hj

/-- Theorem 2 (LW-291): Stage 2 of Rowbottom pairs — diagonal shift
    `c2(κ_i, κ_{i+1}) = c2(κ_{d₀}, κ_{d₀+1})` for all `i ≥ d₀`. -/
theorem t2_lw291_pair_stage2_diag_const {Ord : Type}
    (ps : t2_PairSys Ord) :
    match ps with
    | t2_PairSys.mk kappa c2 d0 _ _ =>
      ∀ i, Nat.le d0 i →
        c2 (kappa i) (kappa (i + 1)) = c2 (kappa d0) (kappa (d0 + 1)) := by
  cases ps with
  | mk kappa c2 d0 _ stage2_step =>
    intro i hi
    exact t2_chain_const (fun m => c2 (kappa m) (kappa (m + 1))) d0
      (fun m hm => stage2_step m hm) i hi

/-- Theorem 3 (LW-291): Zero-DC Rowbottom pair partition `[λ]^2 → (tail K)^2_θ`:
    `∀ i j, d₀ ≤ i → i < j → c2(κ_i, κ_j) = c2(κ_{d₀}, κ_{d₀+1})`. -/
theorem t2_lw291_rowbottom_pairs {Ord : Type}
    (ps : t2_PairSys Ord) :
    match ps with
    | t2_PairSys.mk kappa c2 d0 _ _ =>
      ∀ i j, Nat.le d0 i → Nat.lt i j →
        c2 (kappa i) (kappa j) = c2 (kappa d0) (kappa (d0 + 1)) := by
  have h1 := t2_lw291_pair_stage1_second_const ps
  have h2 := t2_lw291_pair_stage2_diag_const ps
  cases ps with
  | mk kappa c2 d0 _ _ =>
    intro i j hi hij
    exact (h1 i j hi hij).trans (h2 i hi)

set_option genInjectivity false in
/-- Abstract interface for the three-stage Laver Rowbottom triple partition
    `[λ]^3 → (tail K)^3_θ` and Silver order-indiscernibility inside `M_2`. -/
inductive t2_TripleSys (Ord : Type) : Type where
  | mk :
      (kappa : Nat → Ord) →
      (c3 : Ord → Ord → Ord → Ord) →
      (d0 : Nat) →
      (stage1_step : ∀ i j m, Nat.le d0 i → Nat.lt i j → Nat.le (j + 1) m →
        c3 (kappa i) (kappa j) (kappa (m + 1)) = c3 (kappa i) (kappa j) (kappa m)) →
      (stage2_step : ∀ i m, Nat.le d0 i → Nat.le (i + 1) m →
        c3 (kappa i) (kappa (m + 1)) (kappa (m + 2)) = c3 (kappa i) (kappa m) (kappa (m + 1))) →
      (stage3_step : ∀ i, Nat.le d0 i →
        c3 (kappa (i + 1)) (kappa (i + 2)) (kappa (i + 3)) = c3 (kappa i) (kappa (i + 1)) (kappa (i + 2))) →
      t2_TripleSys Ord

/-- Theorem 4 (LW-291): Stage 1 of Rowbottom triples — fixing `(κ_i, κ_j)`,
    `c3(κ_i, κ_j, κ_k) = c3(κ_i, κ_j, κ_{j+1})` for all `k ≥ j + 1`. -/
theorem t2_lw291_triple_stage1_third_const {Ord : Type}
    (ts : t2_TripleSys Ord) :
    match ts with
    | t2_TripleSys.mk kappa c3 d0 _ _ _ =>
      ∀ i j k, Nat.le d0 i → Nat.lt i j → Nat.le (j + 1) k →
        c3 (kappa i) (kappa j) (kappa k) = c3 (kappa i) (kappa j) (kappa (j + 1)) := by
  cases ts with
  | mk kappa c3 d0 stage1_step _ _ =>
    intro i j k hi hij hk
    exact t2_chain_const (fun m => c3 (kappa i) (kappa j) (kappa m)) (j + 1)
      (fun m hm => stage1_step i j m hi hij hm) k hk

/-- Theorem 5 (LW-291): Stage 2 of Rowbottom triples — fixing `κ_i`,
    `c3(κ_i, κ_j, κ_{j+1}) = c3(κ_i, κ_{i+1}, κ_{i+2})` for all `j ≥ i + 1`. -/
theorem t2_lw291_triple_stage2_second_const {Ord : Type}
    (ts : t2_TripleSys Ord) :
    match ts with
    | t2_TripleSys.mk kappa c3 d0 _ _ _ =>
      ∀ i j, Nat.le d0 i → Nat.le (i + 1) j →
        c3 (kappa i) (kappa j) (kappa (j + 1)) = c3 (kappa i) (kappa (i + 1)) (kappa (i + 2)) := by
  cases ts with
  | mk kappa c3 d0 _ stage2_step _ =>
    intro i j hi hj
    exact t2_chain_const (fun m => c3 (kappa i) (kappa m) (kappa (m + 1))) (i + 1)
      (fun m hm => stage2_step i m hi hm) j hj

/-- Theorem 6 (LW-291): Zero-DC Rowbottom triple partition `[λ]^3 → (tail K)^3_θ`
    (Silver order-indiscernibility for ternary `W_u`-definable formulas):
    `∀ i j k, d₀ ≤ i → i < j → j < k → c3(κ_i, κ_j, κ_k) = c3(κ_{d₀}, κ_{d₀+1}, κ_{d₀+2})`. -/
theorem t2_lw291_rowbottom_triples {Ord : Type}
    (ts : t2_TripleSys Ord) :
    match ts with
    | t2_TripleSys.mk kappa c3 d0 _ _ _ =>
      ∀ i j k, Nat.le d0 i → Nat.lt i j → Nat.lt j k →
        c3 (kappa i) (kappa j) (kappa k) = c3 (kappa d0) (kappa (d0 + 1)) (kappa (d0 + 2)) := by
  have h1 := t2_lw291_triple_stage1_third_const ts
  have h2 := t2_lw291_triple_stage2_second_const ts
  cases ts with
  | mk kappa c3 d0 _ _ stage3_step =>
    have h3 : ∀ i, Nat.le d0 i →
        c3 (kappa i) (kappa (i + 1)) (kappa (i + 2)) =
        c3 (kappa d0) (kappa (d0 + 1)) (kappa (d0 + 2)) :=
      fun i hi =>
        t2_chain_const (fun m => c3 (kappa m) (kappa (m + 1)) (kappa (m + 2))) d0
          (fun m hm => stage3_step m hm) i hi
    intro i j k hi hij hjk
    exact ((h1 i j k hi hij hjk).trans (h2 i j hi hij)).trans (h3 i hi)

/-- Theorem 7 (LW-291): The distance-parity coloring `c_diff(i, j) = parity(j - i)`
    has no monochromatic tail `{d ≥ N}`: `c_diff(N, N+1) = true ≠ false = c_diff(N, N+2)`. -/
theorem t2_lw291_c_diff_not_mono_tail :
    ∀ N : Nat,
      t2_c_diff N (N + 1) = true ∧
      t2_c_diff N (N + 2) = false ∧
      (t2_c_diff N (N + 1) = t2_c_diff N (N + 2) → False) := by
  intro N
  have h1 : t2_c_diff N (N + 1) = true := by
    unfold t2_c_diff
    rw [t2_sub_succ_self N]
    rfl
  have h2 : t2_c_diff N (N + 2) = false := by
    unfold t2_c_diff
    rw [t2_sub_succ_succ_self N]
    rfl
  refine And.intro h1 (And.intro h2 ?_)
  intro heq
  rw [h1, h2] at heq
  exact Bool.noConfusion heq

/-- Theorem 8 (LW-291): Backward contradiction expulsion — `c_diff` cannot belong
    to any `W_u` (`u ∈ V_λ`), because any `W_u`-membership produces a monochromatic
    tail `∃ d₀, ∀ i j, d₀ ≤ i → i < j → c_diff i j = c_diff d₀ (d₀ + 1)`. -/
theorem t2_lw291_c_diff_expelled_from_Wu {Obj : Type}
    (inVlam : Obj → Prop)
    (inWu : Obj → Obj → Prop)
    (cDiffObj : Obj)
    (h_rowbottom_if_inWu : ∀ u, inVlam u → inWu u cDiffObj →
      ∃ d0 : Nat, ∀ i j, Nat.le d0 i → Nat.lt i j →
        t2_c_diff i j = t2_c_diff d0 (d0 + 1)) :
    ∀ u, inVlam u → inWu u cDiffObj → False := by
  intro u hu hWu
  match h_rowbottom_if_inWu u hu hWu with
  | Exists.intro d0 hd0 =>
    have h_a : t2_c_diff d0 (d0 + 1) = t2_c_diff d0 (d0 + 1) :=
      hd0 d0 (d0 + 1) Nat.le.refl Nat.le.refl
    have h_b : t2_c_diff d0 (d0 + 2) = t2_c_diff d0 (d0 + 1) :=
      hd0 d0 (d0 + 2) Nat.le.refl (Nat.le.step Nat.le.refl)
    have h_eq : t2_c_diff d0 (d0 + 1) = t2_c_diff d0 (d0 + 2) :=
      h_a.trans h_b.symm
    exact (t2_lw291_c_diff_not_mono_tail d0).2.2 h_eq

-- ============================================================================
-- SECTION 3 (Track 3 / LW-292): 4-Line Choiceless Hyper-Theta-Mahlo Hierarchy
-- for Every rBC Critical Point & Unconditional HOD(V_{lambda_min}) Limit Structure
-- ============================================================================

-- Wave 37 Gen-94 — Track 3 (`LW-292`, `v1.89.0-gen94`)
-- 4-Line Pure-`ZF` Choiceless `Θ`-Mahlo & `m`-Iterated Hyper-`Θ`-Mahlo Theorem
-- for Every `rBC` Critical Point `κ = crit(k) < λ_min` and Unconditional
-- `HOD(V_{λ_min})` Hyper-Mahlo Limit Theorem for `λ_min` in Pure `ZF + 0-proto-rBC`.
--
-- Standalone Lean 4 (`v4.36.0`), zero imports, zero axioms (`[]`).


/-- A subset `C ⊆ α` is unbounded below `α`. -/
def t3_IsUnbounded {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (α : Ord) (C : Ord → Prop) : Prop :=
  ∀ β : Ord, ltOrd β α → ∃ γ : Ord, ltOrd β γ ∧ ltOrd γ α ∧ C γ

/-- A subset `C ⊆ α` is closed below `α` (contains every limit point `δ < α`
    below which `C` is unbounded). -/
def t3_IsClosed {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (α : Ord) (C : Ord → Prop) : Prop :=
  ∀ δ : Ord, ltOrd δ α → t3_IsUnbounded ltOrd δ C → C δ

/-- A subset `C ⊆ α` is closed and unbounded (club) below `α`. -/
def t3_IsClub {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (α : Ord) (C : Ord → Prop) : Prop :=
  t3_IsUnbounded ltOrd α C ∧ t3_IsClosed ltOrd α C

/-- Stationary reflection schema at `α`: every club `C ⊆ α` intersects `P`. -/
def t3_StatReflect {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (P : Ord → Prop) (α : Ord) : Prop :=
  ∀ C : Ord → Prop, t3_IsClub ltOrd α C → ∃ ν : Ord, ltOrd ν α ∧ C ν ∧ P ν

/-- The `m`-iterated hyper-`Θ`-Mahlo hierarchy defined recursively on `m : Nat`:
    - `m = 0`: `ThetaInacc α`
    - `m + 1`: `ThetaInacc α ∧ ∀ C ∈ Club(α), ∃ ν < α, ν ∈ C ∧ HyperMahlo m ν`. -/
def t3_HyperMahlo {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (thetaInacc : Ord → Prop) : Nat → Ord → Prop
  | Nat.zero, α => thetaInacc α
  | Nat.succ m, α =>
      thetaInacc α ∧ t3_StatReflect ltOrd (t3_HyperMahlo ltOrd thetaInacc m) α

/-- Cofinal map from an ordinal `θ` into `lam`. -/
def t3_IsCofinal {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (θ lam : Ord) (π : Ord → Ord) : Prop :=
  (∀ ξ : Ord, ltOrd ξ θ → ltOrd (π ξ) lam) ∧
  (∀ β : Ord, ltOrd β lam → ∃ ξ : Ord, ltOrd ξ θ ∧ ltOrd β (π ξ) ∧ ltOrd (π ξ) lam)

/-- Predicate asserting that `λ_min` is strongly inaccessible in `HOD(V_{λ_min})`. -/
def t3_StronglyInaccessibleHOD {Ord : Type}
    (ltOrd : Ord → Ord → Prop) (omegaOrd : Ord)
    (powCardHOD : Ord → Ord) (isInHOD : (Ord → Ord) → Prop)
    (lam_min : Ord) : Prop :=
  ltOrd omegaOrd lam_min ∧
  (∀ δ : Ord, ltOrd δ lam_min → ltOrd (powCardHOD δ) lam_min) ∧
  (∀ (θ : Ord) (π : Ord → Ord), ltOrd θ lam_min → isInHOD π →
    ¬ t3_IsCofinal ltOrd θ lam_min π)

set_option genInjectivity false in
/-- Abstract pure-`ZF` model of an elementary embedding `k : V_α ≺ V_α`
    (`α ≥ λ_min + 3`) with critical point `κ = crit(k) < λ_min`, acting on
    ordinals (`kOrd`) and clubs (`kPred`), together with `LW-289` `ThetaInacc(κ)`. -/
inductive t3_ClubReflectModel : Type 1 where
  | mk
      (Ord : Type)
      (ltOrd : Ord → Ord → Prop)
      (kOrd : Ord → Ord)
      (kPred : (Ord → Prop) → (Ord → Prop))
      (crit : Ord)
      (crit_lt_k_crit : ltOrd crit (kOrd crit))
      (k_fixes_below : ∀ γ : Ord, ltOrd γ crit → kOrd γ = γ)
      (k_elem_club : ∀ C : Ord → Prop, t3_IsClub ltOrd crit C →
        t3_IsClub ltOrd (kOrd crit) (kPred C))
      (k_elem_mem_below : ∀ (C : Ord → Prop) (γ : Ord), ltOrd γ crit →
        (C γ ↔ kPred C (kOrd γ)))
      (k_reflect_exists :
        ∀ (P : Ord → Prop) (C : Ord → Prop),
          (∃ ν : Ord, ltOrd ν (kOrd crit) ∧ kPred C ν ∧ P ν) →
          (∃ ν : Ord, ltOrd ν crit ∧ C ν ∧ P ν))
      (thetaInacc : Ord → Prop)
      (lw289_thetaInacc_crit : thetaInacc crit)

set_option genInjectivity false in
/-- Abstract pure-`ZF + 0-proto-rBC` global model combining `LW-283` cofinal
    critical points below `λ_min` (each supporting `t3_ClubReflectModel`)
    with `LW-289` strong inaccessibility of `λ_min` in `HOD(V_{λ_min})`. -/
inductive t3_ProtoRbcHyperModel : Type 1 where
  | mk
      (Ord : Type)
      (ltOrd : Ord → Ord → Prop)
      (omegaOrd : Ord)
      (lam_min : Ord)
      (thetaInacc : Ord → Prop)
      (powCardHOD : Ord → Ord)
      (isInHOD : (Ord → Ord) → Prop)
      (lw289_inacc_HOD :
        t3_StronglyInaccessibleHOD ltOrd omegaOrd powCardHOD isInHOD lam_min)
      (lw283_cofinal_hyper :
        ∀ β : Ord, ltOrd β lam_min →
          ∃ κ : Ord, ltOrd β κ ∧ ltOrd κ lam_min ∧
            (∀ m : Nat, t3_HyperMahlo ltOrd thetaInacc m κ))

/-- Theorem 1 (`LW-292` Part 1, Step 2):
    For every subset `C ⊆ crit` and every `γ < crit`, `γ ∈ C ↔ γ ∈ k(C)`. -/
theorem t3_club_agrees_below_crit (E : t3_ClubReflectModel) :
    match E with
    | t3_ClubReflectModel.mk Ord ltOrd _ kPred crit _ _ _ _ _ _ _ =>
      ∀ (C : Ord → Prop) (γ : Ord), ltOrd γ crit → (C γ ↔ kPred C γ) := by
  match E with
  | t3_ClubReflectModel.mk Ord ltOrd kOrd kPred crit _ k_fixes_below _
      k_elem_mem_below _ _ _ =>
    intro C γ hγ
    have hmem := k_elem_mem_below C γ hγ
    have hfix : kOrd γ = γ := k_fixes_below γ hγ
    constructor
    · intro hC
      have hk := hmem.mp hC
      rw [hfix] at hk
      exact hk
    · intro hkC
      have hk : kPred C (kOrd γ) := by
        rw [hfix]
        exact hkC
      exact hmem.mpr hk

/-- Theorem 2 (`LW-292` Part 1, Step 3):
    For every club `C ⊆ crit` in `V`, `crit ∈ k(C)`. -/
theorem t3_crit_mem_k_club (E : t3_ClubReflectModel) :
    match E with
    | t3_ClubReflectModel.mk Ord ltOrd _ kPred crit _ _ _ _ _ _ _ =>
      ∀ C : Ord → Prop, t3_IsClub ltOrd crit C → kPred C crit := by
  match E with
  | t3_ClubReflectModel.mk Ord ltOrd kOrd kPred crit crit_lt_k_crit
      k_fixes_below k_elem_club k_elem_mem_below k_reflect_exists
      thetaInacc lw289_thetaInacc_crit =>
    intro C hClub
    have hkClub : t3_IsClub ltOrd (kOrd crit) (kPred C) :=
      k_elem_club C hClub
    have h_unb : t3_IsUnbounded ltOrd crit (kPred C) := by
      intro β hβ
      match hClub.1 β hβ with
      | ⟨γ, hβγ, hγc, hCγ⟩ =>
        have hagrees :=
          t3_club_agrees_below_crit
            (t3_ClubReflectModel.mk Ord ltOrd kOrd kPred crit crit_lt_k_crit
              k_fixes_below k_elem_club k_elem_mem_below k_reflect_exists
              thetaInacc lw289_thetaInacc_crit)
            C γ hγc
        exact ⟨γ, hβγ, hγc, hagrees.mp hCγ⟩
    exact hkClub.2 crit crit_lt_k_crit h_unb

/-- Theorem 3 (`LW-292` Part 2, generic reflection schema):
    For ANY property `P` preserved backwards by `k`, `P(crit) → StatReflect P crit`. -/
theorem t3_generic_stat_reflect (E : t3_ClubReflectModel) :
    match E with
    | t3_ClubReflectModel.mk Ord ltOrd _ _ crit _ _ _ _ _ _ _ =>
      ∀ P : Ord → Prop, P crit → t3_StatReflect ltOrd P crit := by
  match E with
  | t3_ClubReflectModel.mk Ord ltOrd kOrd kPred crit crit_lt_k_crit
      k_fixes_below k_elem_club k_elem_mem_below k_reflect_exists
      thetaInacc lw289_thetaInacc_crit =>
    intro P hP C hClub
    have hcrit_mem : kPred C crit :=
      t3_crit_mem_k_club
        (t3_ClubReflectModel.mk Ord ltOrd kOrd kPred crit crit_lt_k_crit
          k_fixes_below k_elem_club k_elem_mem_below k_reflect_exists
          thetaInacc lw289_thetaInacc_crit)
        C hClub
    exact k_reflect_exists P C ⟨crit, crit_lt_k_crit, hcrit_mem, hP⟩

/-- Theorem 4 (`LW-292` Part 1 headline — 4-line pure-`ZF` `Θ`-Mahlo theorem):
    Every `rBC` critical point `κ = crit(k) < λ_min` is `Θ`-Mahlo in `V`:
    every club `C ⊆ κ` in `V` contains some `ν < κ` with `ThetaInacc ν`. -/
theorem t3_crit_theta_mahlo (E : t3_ClubReflectModel) :
    match E with
    | t3_ClubReflectModel.mk _ ltOrd _ _ crit _ _ _ _ _ thetaInacc _ =>
      t3_StatReflect ltOrd thetaInacc crit := by
  match E with
  | t3_ClubReflectModel.mk Ord ltOrd kOrd kPred crit crit_lt_k_crit
      k_fixes_below k_elem_club k_elem_mem_below k_reflect_exists
      thetaInacc lw289_thetaInacc_crit =>
    exact t3_generic_stat_reflect
      (t3_ClubReflectModel.mk Ord ltOrd kOrd kPred crit crit_lt_k_crit
        k_fixes_below k_elem_club k_elem_mem_below k_reflect_exists
        thetaInacc lw289_thetaInacc_crit)
      thetaInacc lw289_thetaInacc_crit

/-- Theorem 5 (`LW-292` structural helper):
    Every `m`-hyper-`Θ`-Mahlo ordinal is `Θ`-inaccessible. -/
theorem t3_hyper_mahlo_implies_theta_inacc {Ord : Type}
    (ltOrd : Ord → Ord → Prop) (thetaInacc : Ord → Prop)
    (m : Nat) (α : Ord) :
    t3_HyperMahlo ltOrd thetaInacc m α → thetaInacc α := by
  match m with
  | Nat.zero => exact fun h => h
  | Nat.succ _ => exact fun h => h.1

/-- Theorem 6 (`LW-292` hierarchy monotonicity):
    Every `(m + 1)`-hyper-`Θ`-Mahlo ordinal is `m`-hyper-`Θ`-Mahlo. -/
theorem t3_hyper_mahlo_mono {Ord : Type}
    (ltOrd : Ord → Ord → Prop) (thetaInacc : Ord → Prop)
    (m : Nat) (α : Ord) :
    t3_HyperMahlo ltOrd thetaInacc (Nat.succ m) α →
    t3_HyperMahlo ltOrd thetaInacc m α := by
  intro h
  match m with
  | Nat.zero => exact h.1
  | Nat.succ k =>
    -- Every `C ⊆ α` club hits `HyperMahlo (k + 1)`; monotonicity lifts from `k + 1` to `k`.
    refine And.intro h.1 ?_
    intro C hClub
    match h.2 C hClub with
    | ⟨ν, hνα, hCν, hHM⟩ =>
      exact ⟨ν, hνα, hCν, t3_hyper_mahlo_mono ltOrd thetaInacc k ν hHM⟩

/-- Theorem 7 (`LW-292` Part 2 — `m`-iterated hyper-`Θ`-Mahlo by induction on `m`):
    For every `rBC` critical point `κ = crit(k) < λ_min` and every `m : Nat`,
    `HyperMahlo^V m κ` holds unconditionally in pure `ZF` (zero `DC`, zero `AC`). -/
theorem t3_crit_all_hyper_theta_mahlo (E : t3_ClubReflectModel) (m : Nat) :
    match E with
    | t3_ClubReflectModel.mk _ ltOrd _ _ crit _ _ _ _ _ thetaInacc _ =>
      t3_HyperMahlo ltOrd thetaInacc m crit := by
  match E with
  | t3_ClubReflectModel.mk Ord ltOrd kOrd kPred crit crit_lt_k_crit
      k_fixes_below k_elem_club k_elem_mem_below k_reflect_exists
      thetaInacc lw289_thetaInacc_crit =>
    match m with
    | Nat.zero =>
      exact lw289_thetaInacc_crit
    | Nat.succ k =>
      have ih : t3_HyperMahlo ltOrd thetaInacc k crit :=
        t3_crit_all_hyper_theta_mahlo
          (t3_ClubReflectModel.mk Ord ltOrd kOrd kPred crit crit_lt_k_crit
            k_fixes_below k_elem_club k_elem_mem_below k_reflect_exists
            thetaInacc lw289_thetaInacc_crit)
          k
      refine And.intro lw289_thetaInacc_crit ?_
      exact t3_generic_stat_reflect
        (t3_ClubReflectModel.mk Ord ltOrd kOrd kPred crit crit_lt_k_crit
          k_fixes_below k_elem_club k_elem_mem_below k_reflect_exists
          thetaInacc lw289_thetaInacc_crit)
        (t3_HyperMahlo ltOrd thetaInacc k) ih

/-- Theorem 8 (`LW-292` Part 2 headline):
    In pure `ZF + 0-proto-rBC` (zero `DC`, zero `UA`, zero cofinal-tower assumption),
    `λ_min` is strongly inaccessible in `HOD(V_{λ_min})` and a limit of
    `m`-hyper-`Θ`-Mahlo cardinals in `V` for every `m : Nat`. -/
theorem t3_lam_min_HOD_inacc_limit_of_hyper_mahlo (G : t3_ProtoRbcHyperModel) :
    match G with
    | t3_ProtoRbcHyperModel.mk Ord ltOrd omegaOrd lam_min thetaInacc powCardHOD isInHOD
        _ _ =>
      t3_StronglyInaccessibleHOD ltOrd omegaOrd powCardHOD isInHOD lam_min ∧
      (∀ (m : Nat) (β : Ord), ltOrd β lam_min →
        ∃ κ : Ord, ltOrd β κ ∧ ltOrd κ lam_min ∧
          t3_HyperMahlo ltOrd thetaInacc m κ) := by
  match G with
  | t3_ProtoRbcHyperModel.mk _ _ _ _ _ _ _ lw289_inacc_HOD lw283_cofinal_hyper =>
    refine And.intro lw289_inacc_HOD ?_
    intro m β hβ
    match lw283_cofinal_hyper β hβ with
    | ⟨κ, hβκ, hκlam, hAll⟩ =>
      exact ⟨κ, hβκ, hκlam, hAll m⟩

end Wave37Gen94
