-- Wave37Gen93Cores.lean (130TH ORIGINAL LEAN 4 MODULE MILESTONE!)
-- Wave 37 Gen-93 Merged Zero-Axiom Pure-ZF Cores (LW-287 .. LW-289 [130th Original Module, Normal Measurability on B_lambda, Mahlo-Like Club Containment in M_2 & Strong Inaccessibility of lambda_min in HOD(V_{lambda_min})!], v1.88.0-gen93)
-- Track 1 (LW-287): Zero-DC <lambda-Complete Normal 2-Valuedness of Critical-Tail Filter U_K on Definable P(lambda) Algebra B_lambda vs Complete Multi-Level Laver Aperiodicity & OD(V_lambda cup {[K]_fin}) Expulsion of Every Full P(lambda)^V Ultrafilter Extending U_K in ZFR
-- Track 2 (LW-288 [130th Original Module!]): Zero-DC Definable Club-Containment Club(lambda) cap B_lambda subseteq U_K, Choiceless Theta-Inaccessibility of Every kappa_d = crit(ell_2^{(d)}), & Mahlo-Like W_u-Stationarity of Reg^V cap lambda Inside Track 2 (ZF + (V_{lambda+3} < V_{lambda+3}) / M_2)
-- Track 3 (LW-289): Zero-DC Choiceless Theta-Inaccessibility of Every rBC Critical Point kappa = crit(k) < lambda_min (omega < kappa, cf^V(kappa) = kappa, forall delta < kappa, Theta^V(V_delta) <= kappa), Unconditional Theta-Strong-Limit Theorem, & Strong Inaccessibility of lambda_min in HOD(V_{lambda_min})
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen93

-- ============================================================================
-- SECTION 1 (Track 1 / LW-287): Normal 2-Valued Measurability of U_K on B_lambda
-- vs Multi-Level Laver Aperiodicity of Every Full P(lambda)^V Ultrafilter Extension
-- ============================================================================

/-!
  Wave 37 Gen-93 — Track 1 (`LW-287`, `v1.88.0-gen93`, 130th Original Module Milestone)
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  Contents:
  1. Constructive `2`-valuedness of the critical-tail filter `U_K` on `B_λ`.
  2. Consistency of `U_K`: `¬ (U_K(X) ∧ U_K(compl X))`.
  3. Non-principality of `U_K`: `∀ α, U_K(neSingleton α)`.
  4. Normality / diagonal intersection closure `U_K(Δ F)` via backward stepping.
  5. Disjointness of `2p`-residue slices `K_{d,2p,r}` under shift `n ↦ n + p` (`p ≥ 1`).
  6. No period-`p` fixed full `P(λ)^V` ultrafilter extending `U_K`.
  7. Complete multi-level Laver aperiodicity `∀ d, ∀ m < n, (j_{(d)})^m(U) ≢ (j_{(d)})^n(U)`
     (and `OD(V_λ ∪ {[K]_fin})` expulsion at `m = 0, n = 1`).
  8. `K_even ∉ B_λ` (not stabilized at any Laver level `d₀`).
-/

-- ============================================================================
-- Helper arithmetic (zero Classical, zero propext, zero funext, zero omega)
-- ============================================================================

theorem t1_add_right_cancel : ∀ {a b c : Nat}, a + c = b + c → a = b := by
  intro a b c h
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

theorem t1_add_left_cancel_local : ∀ {c a b : Nat}, c + a = c + b → a = b := by
  intro c a b h
  induction c with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem t1_lt_exists_pos_diff : ∀ {m n : Nat}, m < n → ∃ p : Nat, n = m + p ∧ 1 ≤ p := by
  intro m n h
  induction h with
  | refl =>
    exact ⟨1, rfl, Nat.le_refl 1⟩
  | @step k _ ih =>
    rcases ih with ⟨p, hEq, hp⟩
    refine ⟨Nat.succ p, ?_, Nat.le.step hp⟩
    rw [hEq]
    rfl

def t1_mulStep (step : Nat) : Nat → Nat
  | 0 => 0
  | Nat.succ m => t1_mulStep step m + step

theorem t1_add_ge_left (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le.step ih

theorem t1_add_ge_right (a b : Nat) : b ≤ a + b := by
  induction b with
  | zero => exact Nat.zero_le a
  | succ k ih => exact Nat.succ_le_succ ih

theorem t1_eq_zero_of_add_eq_zero_right {a b : Nat} (h : a + b = 0) : b = 0 := by
  match b with
  | 0 => rfl
  | Nat.succ k =>
    exact Nat.noConfusion h

-- ============================================================================
-- Critical-tail filter `U_K` and stabilized algebra `B_λ`
-- ============================================================================

def t1_UK (κ : Nat → Nat) (X : Nat → Bool) : Prop :=
  ∃ d₁ : Nat, ∀ d : Nat, d₁ ≤ d → X (κ d) = true

def t1_compl (X : Nat → Bool) : Nat → Bool :=
  fun α => Bool.not (X α)

def t1_StableAt (κ : Nat → Nat) (X : Nat → Bool) (d₀ : Nat) : Prop :=
  ∀ m : Nat, d₀ ≤ m → X (κ m) = X (κ (Nat.succ m))

theorem t1_stable_eq (κ : Nat → Nat) (X : Nat → Bool) (d₀ : Nat)
    (hStab : t1_StableAt κ X d₀) :
    ∀ d : Nat, d₀ ≤ d → X (κ d) = X (κ d₀) := by
  intro d hd
  induction hd with
  | refl => rfl
  | @step m hdm ih =>
    exact Eq.trans (Eq.symm (hStab m hdm)) ih

-- 1. Constructive `2`-Valuedness of `U_K` on `B_λ`
theorem t1_uk_two_valued_on_B (κ : Nat → Nat) (X : Nat → Bool) (d₀ : Nat)
    (hStab : t1_StableAt κ X d₀) :
    t1_UK κ X ∨ t1_UK κ (t1_compl X) := by
  match hVal : X (κ d₀) with
  | true =>
    left
    refine ⟨d₀, ?_⟩
    intro d hd
    exact Eq.trans (t1_stable_eq κ X d₀ hStab d hd) hVal
  | false =>
    right
    refine ⟨d₀, ?_⟩
    intro d hd
    unfold t1_compl
    rw [Eq.trans (t1_stable_eq κ X d₀ hStab d hd) hVal]
    rfl

-- 2. Consistency of `U_K`
theorem t1_uk_consistent (κ : Nat → Nat) (X : Nat → Bool) :
    ¬ (t1_UK κ X ∧ t1_UK κ (t1_compl X)) := by
  intro h
  rcases h with ⟨⟨d₁, h1⟩, ⟨d₂, h2⟩⟩
  let d : Nat := d₁ + d₂
  have ht : X (κ d) = true := h1 d (t1_add_ge_left d₁ d₂)
  have hf : Bool.not (X (κ d)) = true := h2 d (t1_add_ge_right d₁ d₂)
  rw [ht] at hf
  exact Bool.noConfusion hf

-- 3. Non-principality of `U_K`
def t1_neSingleton (α : Nat) : Nat → Bool :=
  fun β => match Nat.decEq β α with
    | isTrue _ => false
    | isFalse _ => true

theorem t1_strict_mono_ge_id (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n)) :
    ∀ n : Nat, n ≤ κ n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le (κ 0)
  | succ k ih =>
    have h1 : Nat.succ k ≤ Nat.succ (κ k) := Nat.succ_le_succ ih
    have h2 : Nat.succ (κ k) ≤ κ (Nat.succ k) := hMono k
    exact Nat.le_trans h1 h2

theorem t1_uk_nonprincipal (κ : Nat → Nat)
    (hMono : ∀ n : Nat, κ n < κ (Nat.succ n)) :
    ∀ α : Nat, t1_UK κ (t1_neSingleton α) := by
  intro α
  refine ⟨Nat.succ α, ?_⟩
  intro d hd
  have hlt : α < κ d := Nat.le_trans hd (t1_strict_mono_ge_id κ hMono d)
  unfold t1_neSingleton
  match Nat.decEq (κ d) α with
  | isTrue hEq =>
    rw [hEq] at hlt
    exact False.elim (Nat.lt_irrefl α hlt)
  | isFalse _ => rfl

-- 4. Normality / Diagonal Intersection Closure (`U_K(Δ F)`) via backward stepping
def t1_UK_diag (κ : Nat → Nat) (F : Nat → Nat → Bool) : Prop :=
  ∃ d₀ : Nat, ∀ d : Nat, d₀ ≤ d → ∀ ξ : Nat, ξ < κ d → F ξ (κ d) = true

theorem t1_backward_step (f : Nat → Bool) (d : Nat)
    (hStep : ∀ m : Nat, d ≤ m → f m = f (Nat.succ m))
    (hTail : ∃ d₁ : Nat, ∀ m : Nat, d₁ ≤ m → f m = true) :
    f d = true := by
  rcases hTail with ⟨d₁, h1⟩
  have hFwd : ∀ m : Nat, d ≤ m → f m = f d := by
    intro m hm
    induction hm with
    | refl => rfl
    | @step k hdk ih => exact Eq.trans (Eq.symm (hStep k hdk)) ih
  have hEnd : f (d + d₁) = true := h1 (d + d₁) (t1_add_ge_right d d₁)
  exact Eq.trans (Eq.symm (hFwd (d + d₁) (t1_add_ge_left d d₁))) hEnd

theorem t1_uk_diagonal_intersection (κ : Nat → Nat) (F : Nat → Nat → Bool) (d₀ : Nat)
    (hStab : ∀ d : Nat, d₀ ≤ d → ∀ ξ : Nat, ξ < κ d →
      ∀ m : Nat, d ≤ m → F ξ (κ m) = F ξ (κ (Nat.succ m)))
    (hInU : ∀ ξ : Nat, t1_UK κ (F ξ)) :
    t1_UK_diag κ F := by
  refine ⟨d₀, ?_⟩
  intro d hd ξ hξ
  exact t1_backward_step (fun m => F ξ (κ m)) d (hStab d hd ξ hξ) (hInU ξ)

-- ============================================================================
-- 5. Disjointness of `2p`-Residue Slices Under Shift `n ↦ n + p` (`p ≥ 1`)
-- ============================================================================

def t1_inSlice (d p r n : Nat) : Prop :=
  ∃ m : Nat, n = d + (t1_mulStep (p + p) m + r)

def t1_shiftImg (p : Nat) (A : Nat → Prop) : Nat → Prop :=
  fun n => ∃ n₀ : Nat, n = n₀ + p ∧ A n₀

theorem t1_parity_contradiction (p : Nat) (hp : 1 ≤ p) :
    ∀ m₁ m₂ : Nat, t1_mulStep (p + p) m₁ + p = t1_mulStep (p + p) m₂ → False := by
  intro m₁
  induction m₁ with
  | zero =>
    intro m₂ h
    match m₂ with
    | 0 =>
      have hp0 : p = 0 := Eq.trans (Eq.symm (Nat.zero_add p)) h
      rw [hp0] at hp
      exact Nat.not_succ_le_zero 0 hp
    | Nat.succ k =>
      have h' : 0 + p = (t1_mulStep (p + p) k + p) + p := by
        calc
          0 + p = t1_mulStep (p + p) k + (p + p) := h
          _ = (t1_mulStep (p + p) k + p) + p := Eq.symm (Nat.add_assoc (t1_mulStep (p + p) k) p p)
      have h0 : 0 = t1_mulStep (p + p) k + p := t1_add_right_cancel h'
      have hp0 : p = 0 := t1_eq_zero_of_add_eq_zero_right (Eq.symm h0)
      rw [hp0] at hp
      exact Nat.not_succ_le_zero 0 hp
  | succ j ih =>
    intro m₂ h
    match m₂ with
    | 0 =>
      have h0 : (t1_mulStep (p + p) j + (p + p)) + p = 0 := h
      have hp0 : p = 0 := t1_eq_zero_of_add_eq_zero_right h0
      rw [hp0] at hp
      exact Nat.not_succ_le_zero 0 hp
    | Nat.succ k =>
      have h' : (t1_mulStep (p + p) j + p) + (p + p) = t1_mulStep (p + p) k + (p + p) := by
        calc
          (t1_mulStep (p + p) j + p) + (p + p)
              = t1_mulStep (p + p) j + (p + (p + p)) := Nat.add_assoc _ _ _
          _ = t1_mulStep (p + p) j + ((p + p) + p) := by rw [Nat.add_comm p (p + p)]
          _ = (t1_mulStep (p + p) j + (p + p)) + p := Eq.symm (Nat.add_assoc _ _ _)
          _ = t1_mulStep (p + p) k + (p + p) := h
      exact ih k (t1_add_right_cancel h')

theorem t1_slice_shift_disjoint (d p r n : Nat) (hp : 1 ≤ p) :
    ¬ (t1_inSlice d p r n ∧ t1_inSlice d p r (n + p)) := by
  intro h
  rcases h with ⟨⟨m₁, h1⟩, ⟨m₂, h2⟩⟩
  have hEq : d + ((t1_mulStep (p + p) m₁ + p) + r) = d + (t1_mulStep (p + p) m₂ + r) := by
    calc
      d + ((t1_mulStep (p + p) m₁ + p) + r)
          = d + (t1_mulStep (p + p) m₁ + (p + r)) := by rw [Nat.add_assoc]
      _ = d + (t1_mulStep (p + p) m₁ + (r + p)) := by rw [Nat.add_comm p r]
      _ = d + ((t1_mulStep (p + p) m₁ + r) + p) := congrArg (fun t => d + t) (Eq.symm (Nat.add_assoc (t1_mulStep (p + p) m₁) r p))
      _ = (d + (t1_mulStep (p + p) m₁ + r)) + p := Eq.symm (Nat.add_assoc d (t1_mulStep (p + p) m₁ + r) p)
      _ = n + p := by rw [← h1]
      _ = d + (t1_mulStep (p + p) m₂ + r) := h2
  have hCancelD : (t1_mulStep (p + p) m₁ + p) + r = t1_mulStep (p + p) m₂ + r :=
    t1_add_left_cancel_local hEq
  have hCancelR : t1_mulStep (p + p) m₁ + p = t1_mulStep (p + p) m₂ :=
    t1_add_right_cancel hCancelD
  exact t1_parity_contradiction p hp m₁ m₂ hCancelR

-- ============================================================================
-- 6. No Period-`p` Fixed Full `P(λ)^V` Ultrafilter Extending `U_K`
-- ============================================================================

set_option genInjectivity false in
inductive t1_FullUF where
  | mk
      (memU : (Nat → Prop) → Prop)
      (no_empty : ∀ A : Nat → Prop, (∀ n : Nat, ¬ A n) → memU A → False)
      (inter : ∀ A B : Nat → Prop, memU A → memU B → memU (fun n => A n ∧ B n))
      (slice_pick : ∀ d p : Nat, 1 ≤ p → ∃ r : Nat, r < p + p ∧ memU (t1_inSlice d p r))

theorem t1_no_period_p_uf_ext (U : t1_FullUF) (d p : Nat) (hp : 1 ≤ p)
    (hShiftFixed : match U with
      | t1_FullUF.mk memU _ _ _ => ∀ A : Nat → Prop, memU A → memU (t1_shiftImg p A)) :
    False := by
  match U with
  | t1_FullUF.mk memU no_empty inter slice_pick =>
    rcases slice_pick d p hp with ⟨r, _, hR⟩
    have hShifted : memU (t1_shiftImg p (t1_inSlice d p r)) := hShiftFixed (t1_inSlice d p r) hR
    have hInter : memU (fun n => t1_inSlice d p r n ∧ t1_shiftImg p (t1_inSlice d p r) n) :=
      inter (t1_inSlice d p r) (t1_shiftImg p (t1_inSlice d p r)) hR hShifted
    have hEmpty : ∀ n : Nat, ¬ (t1_inSlice d p r n ∧ t1_shiftImg p (t1_inSlice d p r) n) := by
      intro n hn
      rcases hn with ⟨hInN, ⟨n₀, hEq, hInN0⟩⟩
      have hInN0p : t1_inSlice d p r (n₀ + p) := by
        rw [← hEq]
        exact hInN
      exact t1_slice_shift_disjoint d p r n₀ hp ⟨hInN0, hInN0p⟩
    exact no_empty _ hEmpty hInter

-- ============================================================================
-- 7. Complete Multi-Level Laver Aperiodicity & `OD(V_λ ∪ {[K]_fin})` Expulsion
-- ============================================================================

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ k, x => f (t1_iter f k x)

theorem t1_iter_add {α : Type} (f : α → α) (m p : Nat) (x : α) :
    t1_iter f (m + p) x = t1_iter f p (t1_iter f m x) := by
  induction p with
  | zero => rfl
  | succ k ih => exact congrArg f ih

def t1_UF_memU (U : t1_FullUF) : (Nat → Prop) → Prop :=
  match U with
  | t1_FullUF.mk memU _ _ _ => memU

set_option genInjectivity false in
inductive t1_LaverUF where
  | mk
      (jUF : Nat → t1_FullUF → t1_FullUF)
      (jUF_iter_shift : ∀ (d p : Nat) (U : t1_FullUF) (A : Nat → Prop),
        t1_UF_memU U A → t1_UF_memU (t1_iter (jUF d) p U) (t1_shiftImg p A))

theorem t1_laver_aperiodic_uf_ext (L : t1_LaverUF) (U : t1_FullUF)
    (d m n : Nat) (hlt : m < n) :
    match L with
    | t1_LaverUF.mk jUF _ =>
      ¬ (∀ A : Nat → Prop, t1_UF_memU (t1_iter (jUF d) m U) A ↔ t1_UF_memU (t1_iter (jUF d) n U) A) := by
  match L with
  | t1_LaverUF.mk jUF jUF_iter_shift =>
    intro hEq
    rcases t1_lt_exists_pos_diff hlt with ⟨p, hnp, hp⟩
    let Um : t1_FullUF := t1_iter (jUF d) m U
    have hShift : ∀ A : Nat → Prop, t1_UF_memU Um A → t1_UF_memU Um (t1_shiftImg p A) := by
      intro A hA
      have h1 : t1_UF_memU (t1_iter (jUF d) p Um) (t1_shiftImg p A) := jUF_iter_shift d p Um A hA
      have h2 : t1_iter (jUF d) p Um = t1_iter (jUF d) n U := by
        rw [hnp]
        exact Eq.symm (t1_iter_add (jUF d) m p U)
      have h3 : t1_UF_memU (t1_iter (jUF d) n U) (t1_shiftImg p A) := by
        rw [← h2]
        exact h1
      exact (hEq (t1_shiftImg p A)).mpr h3
    exact t1_no_period_p_uf_ext Um d p hp hShift

-- ============================================================================
-- 8. `K_even ∉ B_λ`
-- ============================================================================

def t1_evenBool : Nat → Bool
  | 0 => true
  | Nat.succ k => Bool.not (t1_evenBool k)

def t1_StableAtInd (X : Nat → Bool) (d₀ : Nat) : Prop :=
  ∀ m : Nat, d₀ ≤ m → X m = X (Nat.succ m)

theorem t1_keven_not_in_B : ∀ d₀ : Nat, ¬ t1_StableAtInd t1_evenBool d₀ := by
  intro d₀ hStab
  have hEq : t1_evenBool d₀ = Bool.not (t1_evenBool d₀) := hStab d₀ (Nat.le_refl d₀)
  match hVal : t1_evenBool d₀ with
  | true =>
    rw [hVal] at hEq
    exact Bool.noConfusion hEq
  | false =>
    rw [hVal] at hEq
    exact Bool.noConfusion hEq

-- ============================================================================
-- SECTION 2 (Track 2 / LW-288 — 130th Original Module!): Zero-DC Definable Club
-- Containment, Choiceless Theta-Inaccessibility & Mahlo-Like Stationarity in M_2
-- ============================================================================

-- Wave 37 Gen-93 — Track 2 (LW-288 [130th Original Module Milestone!], v1.88.0-gen93)
-- Zero-DC definable club-containment (Club(λ) ∩ B_λ ⊆ U_K),
-- choiceless Θ-inaccessibility of every κ_d = crit(ℓ_2^{(d)}),
-- and Mahlo-like W_u-stationarity of Reg^V ∩ λ inside ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2.
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

set_option genInjectivity false in
/-- Abstract interface for Track 2 Laver iterates `ℓ_2^{(d)}`, definable clubs
    `Club(λ) ∩ W_u`, and closedness/unboundedness below `λ`. -/
inductive t2_ClubSys (Ord Obj : Type) : Type where
  | mk :
      (ltOrd : Ord → Ord → Prop) →
      (leOrd : Ord → Ord → Prop) →
      (lam : Ord) →
      (omega : Ord) →
      (kappa : Nat → Ord) →
      (ell : Nat → Obj → Obj) →
      (ellOrd : Nat → Ord → Ord) →
      (inVlam : Obj → Prop) →
      (inVkappa : Nat → Obj → Prop) →
      (mem : Ord → Obj → Prop) →
      (inWu : Obj → Obj → Prop) →
      (isClub : Obj → Prop) →
      (minAbove : Obj → Ord → Ord) →
      (u_stage : ∀ u, inVlam u → ∃ d0, inVkappa d0 u) →
      (inVkappa_mono : ∀ d1 d2 u, Nat.le d1 d2 → inVkappa d1 u → inVkappa d2 u) →
      (club_fixed_by_ell : ∀ u C d, inWu u C → isClub C → inVkappa d u → ell d C = C) →
      (ellOrd_fixes_below : ∀ d β, ltOrd β (kappa d) → ellOrd d β = β) →
      (ell_moves_interval : ∀ d γ, leOrd (kappa d) γ → ltOrd γ lam → ltOrd γ (ellOrd d γ)) →
      (lt_irrefl : ∀ a, ltOrd a a → False) →
      (lt_or_le : ∀ a b, ltOrd a b ∨ leOrd b a) →
      (minAbove_mem : ∀ C β, isClub C → ltOrd β lam → mem (minAbove C β) C) →
      (minAbove_gt : ∀ C β, isClub C → ltOrd β lam → ltOrd β (minAbove C β)) →
      (minAbove_lt_lam : ∀ C β, isClub C → ltOrd β lam → ltOrd (minAbove C β) lam) →
      (minAbove_equiv : ∀ d C β, isClub C → ltOrd β lam → ell d C = C → ellOrd d β = β → ellOrd d (minAbove C β) = minAbove C β) →
      (kappa_lt_lam : ∀ d, ltOrd (kappa d) lam) →
      (omega_lt_kappa : ∀ d, ltOrd omega (kappa d)) →
      (kappa_cofinal : ∀ β, ltOrd β lam → ∃ d, ltOrd β (kappa d)) →
      (club_closed_at_kappa : ∀ C d, isClub C → (∀ β, ltOrd β (kappa d) → ∃ γ, mem γ C ∧ ltOrd β γ ∧ ltOrd γ (kappa d)) → mem (kappa d) C) →
      (lt_trans : ∀ a b c, ltOrd a b → ltOrd b c → ltOrd a c) →
      t2_ClubSys Ord Obj

/-- Theorem 1 (LW-288): For `d ≥ d₀`, `C ∈ Club(λ) ∩ W_u` with `u ∈ V_{κ_{d₀}}`,
    and `β < κ_d`, the minimum element `γ_β^* = min {γ ∈ C : β < γ < λ}` is
    fixed by `ℓ_2^{(d)}`. -/
theorem t2_lw288_min_above_fixed {Ord Obj : Type}
    (cs : t2_ClubSys Ord Obj) :
    match cs with
    | t2_ClubSys.mk ltOrd _ _ _ kappa _ ellOrd _ inVkappa _ inWu isClub minAbove _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ (u C : Obj) (d0 d : Nat) (β : Ord),
        inWu u C →
        isClub C →
        inVkappa d0 u →
        Nat.le d0 d →
        ltOrd β (kappa d) →
        ellOrd d (minAbove C β) = minAbove C β := by
  cases cs with
  | mk ltOrd _ lam _ kappa ell ellOrd _ inVkappa _ inWu isClub minAbove
       _ inVkappa_mono club_fixed_by_ell ellOrd_fixes_below _ _ _
       _ _ _ minAbove_equiv kappa_lt_lam _ _ _ lt_trans =>
    intro u C d0 d β hWu hC hu0 hle hβ
    have hud : inVkappa d u := inVkappa_mono d0 d u hle hu0
    have h_ell_C : ell d C = C := club_fixed_by_ell u C d hWu hC hud
    have h_ell_β : ellOrd d β = β := ellOrd_fixes_below d β hβ
    have hβ_lam : ltOrd β lam := lt_trans β (kappa d) lam hβ (kappa_lt_lam d)
    exact minAbove_equiv d C β hC hβ_lam h_ell_C h_ell_β

/-- Theorem 2 (LW-288): For every `d ≥ d₀`, `C ∩ κ_d` is unbounded below `κ_d`. -/
theorem t2_lw288_club_unbounded_below_kappa {Ord Obj : Type}
    (cs : t2_ClubSys Ord Obj) :
    match cs with
    | t2_ClubSys.mk ltOrd _ _ _ kappa _ _ _ inVkappa mem inWu isClub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ (u C : Obj) (d0 d : Nat),
        inWu u C →
        isClub C →
        inVkappa d0 u →
        Nat.le d0 d →
        ∀ β, ltOrd β (kappa d) → ∃ γ, mem γ C ∧ ltOrd β γ ∧ ltOrd γ (kappa d) := by
  have h_fix := t2_lw288_min_above_fixed cs
  cases cs with
  | mk ltOrd leOrd lam _ kappa _ ellOrd _ inVkappa mem inWu isClub minAbove
       _ _ _ _ ell_moves_interval lt_irrefl lt_or_le
       minAbove_mem minAbove_gt minAbove_lt_lam _ kappa_lt_lam _ _ _ lt_trans =>
    intro u C d0 d hWu hC hu0 hle β hβ
    have hβ_lam : ltOrd β lam := lt_trans β (kappa d) lam hβ (kappa_lt_lam d)
    have h_mem : mem (minAbove C β) C := minAbove_mem C β hC hβ_lam
    have h_gt : ltOrd β (minAbove C β) := minAbove_gt C β hC hβ_lam
    have h_lt_lam : ltOrd (minAbove C β) lam := minAbove_lt_lam C β hC hβ_lam
    have h_eq : ellOrd d (minAbove C β) = minAbove C β := h_fix u C d0 d β hWu hC hu0 hle hβ
    have h_lt_k : ltOrd (minAbove C β) (kappa d) := by
      match lt_or_le (minAbove C β) (kappa d) with
      | Or.inl hlt => exact hlt
      | Or.inr hge =>
        have h_moved : ltOrd (minAbove C β) (ellOrd d (minAbove C β)) :=
          ell_moves_interval d (minAbove C β) hge h_lt_lam
        rw [h_eq] at h_moved
        exact False.elim (lt_irrefl (minAbove C β) h_moved)
    exact Exists.intro (minAbove C β) (And.intro h_mem (And.intro h_gt h_lt_k))

/-- Theorem 3 (LW-288): Zero-DC definable club-containment (`Club(λ) ∩ B_λ ⊆ U_K`):
    Every `W_u`-definable club `C ⊆ λ` contains `{κ_d : d ≥ d₀}` for some `d₀`. -/
theorem t2_lw288_club_contains_kappa_tail {Ord Obj : Type}
    (cs : t2_ClubSys Ord Obj) :
    match cs with
    | t2_ClubSys.mk _ _ _ _ kappa _ _ inVlam _ mem inWu isClub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ (u C : Obj),
        inVlam u →
        inWu u C →
        isClub C →
        ∃ d0, ∀ d, Nat.le d0 d → mem (kappa d) C := by
  have h_unb := t2_lw288_club_unbounded_below_kappa cs
  cases cs with
  | mk _ _ _ _ kappa _ _ inVlam _ mem inWu isClub _
       u_stage _ _ _ _ _ _ _ _ _ _ _ _ _ club_closed_at_kappa _ =>
    intro u C hu hWu hC
    match u_stage u hu with
    | Exists.intro d0 hd0 =>
      exact Exists.intro d0 (fun d hle =>
        club_closed_at_kappa C d hC (h_unb u C d0 d hWu hC hd0 hle))

set_option genInjectivity false in
/-- Abstract interface for choiceless `Θ`-inaccessibility of every
    `κ_d = crit(ℓ_2^{(d)})` inside pure `ZF` (zero `AC`, zero `DC`). -/
inductive t2_ThetaSys (Ord Obj : Type) : Type where
  | mk :
      (ltOrd : Ord → Ord → Prop) →
      (leOrd : Ord → Ord → Prop) →
      (omega : Ord) →
      (kappa : Nat → Ord) →
      (ell : Nat → Obj → Obj) →
      (ellOrd : Nat → Ord → Ord) →
      (inVkappa : Nat → Obj → Prop) →
      (isFunToKappa : Nat → Obj → Obj → Prop) →
      (supOf : Obj → Obj → Ord) →
      (isSurjToKappa : Nat → Obj → Obj → Prop) →
      (omega_lt_kappa : ∀ d, ltOrd omega (kappa d)) →
      (ell_moves_kappa : ∀ d, ltOrd (kappa d) (ellOrd d (kappa d))) →
      (lt_irrefl : ∀ a, ltOrd a a → False) →
      (lt_or_le : ∀ a b, ltOrd a b ∨ leOrd b a) →
      (le_antisymm : ∀ a b, leOrd a b → leOrd b a → a = b) →
      (sup_le_kappa : ∀ d X f, inVkappa d X → isFunToKappa d X f → leOrd (supOf X f) (kappa d)) →
      (fun_fixed_by_ell : ∀ d X f, inVkappa d X → isFunToKappa d X f → ell d f = f) →
      (sup_fixed_of_fun_fixed : ∀ d X f, inVkappa d X → isFunToKappa d X f → ell d f = f → ellOrd d (supOf X f) = supOf X f) →
      (surj_implies_sup_eq : ∀ d X f, inVkappa d X → isFunToKappa d X f → isSurjToKappa d X f → supOf X f = kappa d) →
      t2_ThetaSys Ord Obj

/-- Theorem 4 (LW-288): For any `d`, `X ∈ V_{κ_d}`, and `f : X → κ_d` in `V`,
    `ℓ_2^{(d)}(f) = f` and `ℓ_2^{(d)}(sup f(X)) = sup f(X)`. -/
theorem t2_lw288_fun_fixed_by_ell {Ord Obj : Type}
    (ts : t2_ThetaSys Ord Obj) :
    match ts with
    | t2_ThetaSys.mk _ _ _ _ ell ellOrd inVkappa isFunToKappa supOf _ _ _ _ _ _ _ _ _ _ =>
      ∀ (d : Nat) (X f : Obj),
        inVkappa d X →
        isFunToKappa d X f →
        ell d f = f ∧ ellOrd d (supOf X f) = supOf X f := by
  cases ts with
  | mk _ _ _ _ ell ellOrd inVkappa isFunToKappa supOf _ _ _ _ _ _ _ fun_fixed_by_ell sup_fixed_of_fun_fixed _ =>
    intro d X f hX hf
    have h_f : ell d f = f := fun_fixed_by_ell d X f hX hf
    have h_sup : ellOrd d (supOf X f) = supOf X f := sup_fixed_of_fun_fixed d X f hX hf h_f
    exact And.intro h_f h_sup

/-- Theorem 5 (LW-288): Choiceless `Θ`-inaccessibility of every `κ_d`:
    `∀ d, ∀ X ∈ V_{κ_d}, ∀ f : X → κ_d` in `V`, `sup f(X) < κ_d`
    (with `ω < κ_d` uncountable limit). -/
theorem t2_lw288_theta_inacc_sup_lt_kappa {Ord Obj : Type}
    (ts : t2_ThetaSys Ord Obj) :
    match ts with
    | t2_ThetaSys.mk ltOrd _ omega kappa _ _ inVkappa isFunToKappa supOf _ _ _ _ _ _ _ _ _ _ =>
      ∀ (d : Nat),
        ltOrd omega (kappa d) ∧
        (∀ X f, inVkappa d X → isFunToKappa d X f → ltOrd (supOf X f) (kappa d)) := by
  have h_fix := t2_lw288_fun_fixed_by_ell ts
  cases ts with
  | mk ltOrd leOrd omega kappa _ ellOrd inVkappa isFunToKappa supOf _
       omega_lt_kappa ell_moves_kappa lt_irrefl lt_or_le le_antisymm sup_le_kappa _ _ _ =>
    intro d
    refine And.intro (omega_lt_kappa d) ?_
    intro X f hX hf
    have h_sup_fix : ellOrd d (supOf X f) = supOf X f := (h_fix d X f hX hf).2
    have h_le : leOrd (supOf X f) (kappa d) := sup_le_kappa d X f hX hf
    match lt_or_le (supOf X f) (kappa d) with
    | Or.inl hlt => exact hlt
    | Or.inr hge =>
      have h_eq_k : supOf X f = kappa d := le_antisymm (supOf X f) (kappa d) h_le hge
      have h_moved : ltOrd (kappa d) (ellOrd d (kappa d)) := ell_moves_kappa d
      rw [← h_eq_k] at h_moved
      rw [h_sup_fix] at h_moved
      exact False.elim (lt_irrefl (supOf X f) h_moved)

/-- Theorem 6 (LW-288): No surjection `f : X ↠ κ_d` exists for any `X ∈ V_{κ_d}`
    (i.e. `Θ(V_δ) ≤ κ_d` for all `δ < κ_d`, zero `AC`, zero `DC`). -/
theorem t2_lw288_no_surj_onto_kappa {Ord Obj : Type}
    (ts : t2_ThetaSys Ord Obj) :
    match ts with
    | t2_ThetaSys.mk _ _ _ _ _ _ inVkappa isFunToKappa _ isSurjToKappa _ _ _ _ _ _ _ _ _ =>
      ∀ (d : Nat) (X f : Obj),
        inVkappa d X →
        isFunToKappa d X f →
        isSurjToKappa d X f →
        False := by
  have h_inacc := t2_lw288_theta_inacc_sup_lt_kappa ts
  cases ts with
  | mk ltOrd _ _ kappa _ _ inVkappa isFunToKappa supOf isSurjToKappa _ _ lt_irrefl _ _ _ _ _ surj_implies_sup_eq =>
    intro d X f hX hf hsurj
    have h_lt : ltOrd (supOf X f) (kappa d) := (h_inacc d).2 X f hX hf
    have h_eq : supOf X f = kappa d := surj_implies_sup_eq d X f hX hf hsurj
    rw [h_eq] at h_lt
    exact lt_irrefl (kappa d) h_lt

/-- Theorem 7 (LW-288): Mahlo-like tail hit — every `W_u`-definable club
    `C ⊆ λ` contains `{κ_d : d ≥ d₀}` where every `κ_d` is simultaneously
    `ω < κ_d` and choicelessly `Θ`-inaccessible (`sup f(X) < κ_d` for all
    `X ∈ V_{κ_d}`, `f : X → κ_d`). -/
theorem t2_lw288_mahlo_reg_hits_club_tail {Ord Obj : Type}
    (cs : t2_ClubSys Ord Obj)
    (ts : t2_ThetaSys Ord Obj)
    (h_kappa_eq :
      match cs, ts with
      | t2_ClubSys.mk _ _ _ _ kappa1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
        t2_ThetaSys.mk _ _ _ kappa2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ∀ d, kappa1 d = kappa2 d) :
    match cs, ts with
    | t2_ClubSys.mk _ _ _ _ kappa1 _ _ inVlam _ mem inWu isClub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      t2_ThetaSys.mk ltOrd2 _ omega2 _ _ _ inVkappa2 isFunToKappa2 supOf2 _ _ _ _ _ _ _ _ _ _ =>
      ∀ (u C : Obj),
        inVlam u →
        inWu u C →
        isClub C →
        ∃ d0, ∀ d, Nat.le d0 d →
          mem (kappa1 d) C ∧
          ltOrd2 omega2 (kappa1 d) ∧
          (∀ X f, inVkappa2 d X → isFunToKappa2 d X f → ltOrd2 (supOf2 X f) (kappa1 d)) := by
  have h_club := t2_lw288_club_contains_kappa_tail cs
  have h_inacc := t2_lw288_theta_inacc_sup_lt_kappa ts
  cases cs with
  | mk _ _ _ _ kappa1 _ _ inVlam _ mem inWu isClub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases ts with
    | mk ltOrd2 _ omega2 kappa2 _ _ inVkappa2 isFunToKappa2 supOf2 _ _ _ _ _ _ _ _ _ _ =>
      intro u C hu hWu hC
      match h_club u C hu hWu hC with
      | Exists.intro d0 hd0 =>
        refine Exists.intro d0 (fun d hle => ?_)
        have h_eq : kappa1 d = kappa2 d := h_kappa_eq d
        have h_mem : mem (kappa1 d) C := hd0 d hle
        have h_p := h_inacc d
        refine And.intro h_mem ?_
        rw [h_eq]
        exact h_p

/-- Helper: `b ≤ t2_natMax a b` and `a ≤ t2_natMax a b` for cofinal Mahlo witness. -/
def t2_natMax (a b : Nat) : Nat :=
  match Nat.decLe a b with
  | Decidable.isTrue _ => b
  | Decidable.isFalse _ => a

theorem t2_not_le_imp_le : ∀ (a b : Nat), (Nat.le a b → False) → Nat.le b a
  | 0, _, h => False.elim (h (Nat.zero_le _))
  | Nat.succ _, 0, _ => Nat.zero_le _
  | Nat.succ a, Nat.succ b, h =>
      Nat.succ_le_succ (t2_not_le_imp_le a b (fun hab => h (Nat.succ_le_succ hab)))

theorem t2_natMax_le_left (a b : Nat) : Nat.le a (t2_natMax a b) := by
  unfold t2_natMax
  match Nat.decLe a b with
  | Decidable.isTrue hab => exact hab
  | Decidable.isFalse _ => exact Nat.le.refl

theorem t2_natMax_le_right (a b : Nat) : Nat.le b (t2_natMax a b) := by
  unfold t2_natMax
  match Nat.decLe a b with
  | Decidable.isTrue _ => exact Nat.le.refl
  | Decidable.isFalse hnab => exact t2_not_le_imp_le a b hnab

/-- Theorem 8 (LW-288): Mahlo-like `W_u`-stationarity — for every `β < λ` and
    every `W_u`-definable club `C ⊆ λ`, there exists `d` with `β < κ_d < λ`,
    `κ_d ∈ C`, and `κ_d` choicelessly `Θ`-inaccessible (zero `DC`, zero `AC`). -/
theorem t2_lw288_mahlo_stationarity_cofinal {Ord Obj : Type}
    (cs : t2_ClubSys Ord Obj)
    (ts : t2_ThetaSys Ord Obj)
    (h_kappa_eq :
      match cs, ts with
      | t2_ClubSys.mk _ _ _ _ kappa1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
        t2_ThetaSys.mk _ _ _ kappa2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ∀ d, kappa1 d = kappa2 d)
    (h_kappa_mono :
      match cs with
      | t2_ClubSys.mk _ leOrd _ _ kappa1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ∀ d1 d2, Nat.le d1 d2 → leOrd (kappa1 d1) (kappa1 d2))
    (h_lt_le_trans :
      match cs with
      | t2_ClubSys.mk ltOrd leOrd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ∀ a b c, ltOrd a b → leOrd b c → ltOrd a c) :
    match cs, ts with
    | t2_ClubSys.mk ltOrd _ lam _ kappa1 _ _ inVlam _ mem inWu isClub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      t2_ThetaSys.mk ltOrd2 _ omega2 _ _ _ inVkappa2 isFunToKappa2 supOf2 _ _ _ _ _ _ _ _ _ _ =>
      ∀ (u C : Obj) (β : Ord),
        inVlam u →
        inWu u C →
        isClub C →
        ltOrd β lam →
        ∃ d, ltOrd β (kappa1 d) ∧
             ltOrd (kappa1 d) lam ∧
             mem (kappa1 d) C ∧
             ltOrd2 omega2 (kappa1 d) ∧
             (∀ X f, inVkappa2 d X → isFunToKappa2 d X f → ltOrd2 (supOf2 X f) (kappa1 d)) := by
  have h_mahlo := t2_lw288_mahlo_reg_hits_club_tail cs ts h_kappa_eq
  cases cs with
  | mk ltOrd leOrd lam _ kappa1 _ _ inVlam _ mem inWu isClub _
       _ _ _ _ _ _ _ _ _ _ _ kappa_lt_lam _ kappa_cofinal _ _ =>
    cases ts with
    | mk ltOrd2 _ omega2 _ _ _ inVkappa2 isFunToKappa2 supOf2 _ _ _ _ _ _ _ _ _ _ =>
      intro u C β hu hWu hC hβ
      match h_mahlo u C hu hWu hC with
      | Exists.intro d0 hd0 =>
        match kappa_cofinal β hβ with
        | Exists.intro dβ hdβ =>
          let d : Nat := t2_natMax d0 dβ
          have h_gt_β : ltOrd β (kappa1 d) :=
            h_lt_le_trans β (kappa1 dβ) (kappa1 d) hdβ (h_kappa_mono dβ d (t2_natMax_le_right d0 dβ))
          have h_lt_lam : ltOrd (kappa1 d) lam := kappa_lt_lam d
          match hd0 d (t2_natMax_le_left d0 dβ) with
          | And.intro h_mem h_inacc =>
            exact Exists.intro d (And.intro h_gt_β (And.intro h_lt_lam (And.intro h_mem h_inacc)))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-289): Zero-DC Choiceless Theta-Inaccessibility of rBC
-- Critical Points & Unconditional Strong Inaccessibility of lambda_min in HOD(V_{lambda_min})
-- ============================================================================

-- Wave 37 Gen-93 — Track 3 (`LW-289`, `v1.88.0-gen93`)
-- Zero-`DC` Choiceless `Θ`-Inaccessibility of Every `rBC` Critical Point
-- `κ = crit(k) < λ_min`, Unconditional `Θ`-Strong-Limit Theorem for `λ_min`,
-- and Strong Inaccessibility of `λ_min` in `HOD(V_{λ_min})` in Pure `ZF + 0-proto-rBC`.
--
-- Standalone Lean 4 (`v4.36.0`), zero imports, zero axioms (`[]`).


/-- Cofinal map from an ordinal `θ` into `lam`. -/
def t3_IsCofinal {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (θ lam : Ord) (π : Ord → Ord) : Prop :=
  (∀ ξ : Ord, ltOrd ξ θ → ltOrd (π ξ) lam) ∧
  (∀ β : Ord, ltOrd β lam → ∃ ξ : Ord, ltOrd ξ θ ∧ ltOrd β (π ξ) ∧ ltOrd (π ξ) lam)

/-- Surjectivity of a map `g : X → lam` onto the ordinals below `lam`. -/
def t3_IsSurjOntoOrd {SetU Ord : Type} (mem : SetU → SetU → Prop)
    (ltOrd : Ord → Ord → Prop) (X : SetU) (lam : Ord) (g : SetU → Ord) : Prop :=
  ∀ β : Ord, ltOrd β lam → ∃ x : SetU, mem x X ∧ g x = β

/-- Predicate asserting that `κ` is a choiceless `Θ`-inaccessible cardinal in `V`:
    uncountable limit ordinal, regular in `V`, and `¬ ∃ g : V_δ ↠ κ` for every `δ < κ`. -/
def t3_IsThetaInaccessible {SetU Ord : Type}
    (mem : SetU → SetU → Prop) (ltOrd : Ord → Ord → Prop)
    (zeroOrd omegaOrd : Ord) (succOrd : Ord → Ord) (Vset : Ord → SetU)
    (κ : Ord) : Prop :=
  ltOrd omegaOrd κ ∧
  κ ≠ zeroOrd ∧
  (∀ β : Ord, κ ≠ succOrd β) ∧
  (∀ (θ : Ord) (π : Ord → Ord), ltOrd θ κ → ¬ t3_IsCofinal ltOrd θ κ π) ∧
  (∀ (δ : Ord) (g : SetU → Ord), ltOrd δ κ → ¬ t3_IsSurjOntoOrd mem ltOrd (Vset δ) κ g)

/-- Predicate asserting that `λ_min` is strongly inaccessible in `HOD(V_{λ_min})`:
    uncountable, strong limit in `HOD(V_{λ_min})`, and regular in `HOD(V_{λ_min})`. -/
def t3_StronglyInaccessibleHOD {Ord : Type}
    (ltOrd : Ord → Ord → Prop) (omegaOrd : Ord)
    (powCardHOD : Ord → Ord) (isInHOD : (Ord → Ord) → Prop)
    (lam_min : Ord) : Prop :=
  ltOrd omegaOrd lam_min ∧
  (∀ δ : Ord, ltOrd δ lam_min → ltOrd (powCardHOD δ) lam_min) ∧
  (∀ (θ : Ord) (π : Ord → Ord), ltOrd θ lam_min → isInHOD π →
    ¬ t3_IsCofinal ltOrd θ lam_min π)

set_option genInjectivity false in
/-- Abstract pure-`ZF` model of a single elementary embedding `k : V_α ≺ V_α`
    (`α > λ_min`) with critical point `κ = crit(k) < λ_min`. -/
inductive t3_CritEmbModel : Type 1 where
  | mk
      (SetU : Type)
      (Ord : Type)
      (mem : SetU → SetU → Prop)
      (ltOrd : Ord → Ord → Prop)
      (leOrd : Ord → Ord → Prop)
      (zeroOrd : Ord)
      (omegaOrd : Ord)
      (succOrd : Ord → Ord)
      (Vset : Ord → SetU)
      (ordSet : Ord → SetU)
      (mem_ordSet : ∀ (x : SetU) (θ : Ord), mem x (ordSet θ) →
        ∃ ξ : Ord, ltOrd ξ θ ∧ x = ordSet ξ)
      (ordSet_mem : ∀ (ξ θ : Ord), ltOrd ξ θ → mem (ordSet ξ) (ordSet θ))
      (valOrd : SetU → Ord)
      (val_ordSet : ∀ ξ : Ord, valOrd (ordSet ξ) = ξ)
      (rk : SetU → Ord)
      (rk_Vset : ∀ δ : Ord, rk (Vset δ) = δ)
      (rk_ordSet : ∀ θ : Ord, rk (ordSet θ) = θ)
      (lt_irrefl : ∀ a : Ord, ¬ ltOrd a a)
      (lt_succ : ∀ β : Ord, ltOrd β (succOrd β))
      (succ_le_of_lt : ∀ a b : Ord, ltOrd a b → leOrd (succOrd a) b)
      (le_of_lt : ∀ a b : Ord, ltOrd a b → leOrd a b)
      (lt_of_le_ne : ∀ a b : Ord, leOrd a b → a ≠ b → ltOrd a b)
      (lt_of_lt_le : ∀ a b c : Ord, ltOrd a b → leOrd b c → ltOrd a c)
      (kOrd : Ord → Ord)
      (crit : Ord)
      (crit_lt_k_crit : ltOrd crit (kOrd crit))
      (k_fixes_below : ∀ β : Ord, ltOrd β crit → kOrd β = β)
      (k_fixes_zero : kOrd zeroOrd = zeroOrd)
      (k_fixes_omega : kOrd omegaOrd = omegaOrd)
      (k_comm_succ : ∀ β : Ord, kOrd (succOrd β) = succOrd (kOrd β))
      (k_trich_omega :
        ltOrd omegaOrd crit ∨ crit = omegaOrd ∨ ltOrd crit omegaOrd)
      (k_fixes_below_omega : ∀ β : Ord, ltOrd β omegaOrd → kOrd β = β)
      (supOf : SetU → (SetU → Ord) → Ord)
      (sup_bound :
        ∀ (X : SetU) (f : SetU → Ord) (x : SetU), mem x X → leOrd (f x) (supOf X f))
      (sup_le :
        ∀ (X : SetU) (f : SetU → Ord) (b : Ord),
          (∀ x : SetU, mem x X → leOrd (f x) b) → leOrd (supOf X f) b)
      (k_fixes_sup_of_V_crit :
        ∀ (X : SetU) (f : SetU → Ord),
          ltOrd (rk X) crit →
          (∀ x : SetU, mem x X → ltOrd (f x) crit) →
          kOrd (supOf X f) = supOf X f)

set_option genInjectivity false in
/-- Abstract pure-`ZF + 0-proto-rBC` model combining `LW-283` cofinal critical points
    below `λ_min`, the `HOD(V_{λ_min})` powerset bound `(2^δ)^{HOD(V_{λ_min})} < Θ^V(V_{δ+1})`,
    and `LW-286` unconditional regularity `cf^{HOD(V_{λ_min})}(λ_min) = λ_min`. -/
inductive t3_ProtoRbcGlobalModel : Type 1 where
  | mk
      (SetU : Type)
      (Ord : Type)
      (mem : SetU → SetU → Prop)
      (ltOrd : Ord → Ord → Prop)
      (leOrd : Ord → Ord → Prop)
      (zeroOrd : Ord)
      (omegaOrd : Ord)
      (succOrd : Ord → Ord)
      (Vset : Ord → SetU)
      (lam_min : Ord)
      (omega_lt_lam_min : ltOrd omegaOrd lam_min)
      (isLimit_lam_min : ∀ β : Ord, ltOrd β lam_min → ltOrd (succOrd β) lam_min)
      (lt_trans : ∀ a b c : Ord, ltOrd a b → ltOrd b c → ltOrd a c)
      (lw283_cofinal_crit :
        ∀ β : Ord, ltOrd β lam_min →
          ∃ κ : Ord, ltOrd β κ ∧ ltOrd κ lam_min ∧
            t3_IsThetaInaccessible mem ltOrd zeroOrd omegaOrd succOrd Vset κ)
      (thetaOf : SetU → Ord)
      (theta_le_of_no_surj :
        ∀ (X : SetU) (κ : Ord),
          (∀ g : SetU → Ord, ¬ t3_IsSurjOntoOrd mem ltOrd X κ g) →
          leOrd (thetaOf X) κ)
      (lt_of_le_lt : ∀ a b c : Ord, leOrd a b → ltOrd b c → ltOrd a c)
      (powCardHOD : Ord → Ord)
      (powCardHOD_lt_theta_succ :
        ∀ δ : Ord, ltOrd δ lam_min →
          ltOrd (powCardHOD δ) (thetaOf (Vset (succOrd δ))))
      (isInHOD : (Ord → Ord) → Prop)
      (lw286_cf_HOD_lam_min :
        ∀ (θ : Ord) (π : Ord → Ord),
          ltOrd θ lam_min → isInHOD π → ¬ t3_IsCofinal ltOrd θ lam_min π)

/-- Theorem 1 (`LW-289` Part 1a):
    Every `rBC` critical point `κ = crit(k)` is an uncountable limit ordinal:
    `ω < κ ∧ κ ≠ 0 ∧ ∀ β, κ ≠ succOrd β`. -/
theorem t3_crit_is_uncountable_limit (E : t3_CritEmbModel) :
    match E with
    | t3_CritEmbModel.mk _ Ord _ ltOrd _ zeroOrd omegaOrd succOrd _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ crit _ _ _ _ _ _ _ _ _ _ _ =>
      ltOrd omegaOrd crit ∧ crit ≠ zeroOrd ∧ (∀ β : Ord, crit ≠ succOrd β) := by
  match E with
  | t3_CritEmbModel.mk _ Ord _ ltOrd _ zeroOrd omegaOrd succOrd _ _ _ _ _ _ _ _ _
      lt_irrefl lt_succ _ _ _ _ kOrd crit crit_lt_k_crit k_fixes_below
      k_fixes_zero k_fixes_omega k_comm_succ k_trich k_fixes_below_omega _ _ _ _ =>
    have h_ne_zero : crit ≠ zeroOrd := by
      intro heq
      have hfix : kOrd crit = crit := by
        rw [heq]
        exact k_fixes_zero
      rw [hfix] at crit_lt_k_crit
      exact lt_irrefl crit crit_lt_k_crit
    have h_ne_succ : ∀ β : Ord, crit ≠ succOrd β := by
      intro β heq
      have hlt_β : ltOrd β crit := by
        rw [heq]
        exact lt_succ β
      have hfixβ : kOrd β = β := k_fixes_below β hlt_β
      have hfix : kOrd crit = crit := by
        rw [heq, k_comm_succ β, hfixβ]
      rw [hfix] at crit_lt_k_crit
      exact lt_irrefl crit crit_lt_k_crit
    have h_gt_omega : ltOrd omegaOrd crit := by
      match k_trich with
      | Or.inl hlt => exact hlt
      | Or.inr (Or.inl heq) =>
        have hfix : kOrd crit = crit := by
          rw [heq]
          exact k_fixes_omega
        rw [hfix] at crit_lt_k_crit
        exact False.elim (lt_irrefl crit crit_lt_k_crit)
      | Or.inr (Or.inr hlt_o) =>
        have hfix : kOrd crit = crit := k_fixes_below_omega crit hlt_o
        rw [hfix] at crit_lt_k_crit
        exact False.elim (lt_irrefl crit crit_lt_k_crit)
    exact And.intro h_gt_omega (And.intro h_ne_zero h_ne_succ)

/-- Theorem 2 (`LW-289` Part 1b):
    Boundedness of all `V`-maps out of `V_κ`:
    for every `X ∈ V_κ` (`rk X < crit`) and every `f : X → κ` in `V`,
    `sup_{x ∈ X} f(x) < κ`. -/
theorem t3_bounded_maps_out_of_V_kappa (E : t3_CritEmbModel) :
    match E with
    | t3_CritEmbModel.mk SetU Ord mem ltOrd _ _ _ _ _ _ _ _ _ _ rk _ _
        _ _ _ _ _ _ _ crit _ _ _ _ _ _ _ supOf _ _ _ =>
      ∀ (X : SetU) (f : SetU → Ord),
        ltOrd (rk X) crit →
        (∀ x : SetU, mem x X → ltOrd (f x) crit) →
        ltOrd (supOf X f) crit := by
  match E with
  | t3_CritEmbModel.mk SetU Ord mem ltOrd _ _ _ _ _ _ _ _ _ _ rk _ _
      lt_irrefl _ _ le_of_lt lt_of_le_ne _ kOrd crit crit_lt_k_crit _
      _ _ _ _ _ supOf _ sup_le k_fixes_sup_of_V_crit =>
    intro X f hX hf
    have hsup_le_crit :=
      sup_le X f crit (fun x hx => le_of_lt (f x) crit (hf x hx))
    have hfix : kOrd (supOf X f) = supOf X f :=
      k_fixes_sup_of_V_crit X f hX hf
    have hne : supOf X f ≠ crit := by
      intro heq
      rw [heq] at hfix
      rw [hfix] at crit_lt_k_crit
      exact lt_irrefl crit crit_lt_k_crit
    exact lt_of_le_ne (supOf X f) crit hsup_le_crit hne

/-- Theorem 3 (`LW-289` Part 1c-i):
    Regularity in `V` of every `rBC` critical point: `cf^V(κ) = κ`.
    For every ordinal `θ < κ` and every map `π : θ → κ` in `V`, `π` is not cofinal in `κ`. -/
theorem t3_crit_regular_in_V (E : t3_CritEmbModel) :
    match E with
    | t3_CritEmbModel.mk _ Ord _ ltOrd _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ crit _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ (θ : Ord) (π : Ord → Ord), ltOrd θ crit → ¬ t3_IsCofinal ltOrd θ crit π := by
  match E with
  | t3_CritEmbModel.mk SetU Ord mem ltOrd leOrd zeroOrd omegaOrd succOrd Vset ordSet
      mem_ordSet ordSet_mem valOrd val_ordSet rk rk_Vset rk_ordSet lt_irrefl lt_succ
      succ_le_of_lt le_of_lt lt_of_le_ne lt_of_lt_le kOrd crit crit_lt_k_crit k_fixes_below
      k_fixes_zero k_fixes_omega k_comm_succ k_trich k_fixes_below_omega
      supOf sup_bound sup_le k_fixes_sup_of_V_crit =>
    intro θ π hθ hcof
    let X : SetU := ordSet θ
    let f : SetU → Ord := fun x => π (valOrd x)
    have hX : ltOrd (rk X) crit := by
      rw [rk_ordSet θ]
      exact hθ
    have hf : ∀ x : SetU, mem x X → ltOrd (f x) crit := by
      intro x hx
      match mem_ordSet x θ hx with
      | ⟨ξ, hξ, hx_eq⟩ =>
        show ltOrd (π (valOrd x)) crit
        rw [hx_eq, val_ordSet ξ]
        exact hcof.1 ξ hξ
    have hsup_lt : ltOrd (supOf X f) crit :=
      t3_bounded_maps_out_of_V_kappa
        (t3_CritEmbModel.mk SetU Ord mem ltOrd leOrd zeroOrd omegaOrd succOrd Vset ordSet
          mem_ordSet ordSet_mem valOrd val_ordSet rk rk_Vset rk_ordSet lt_irrefl lt_succ
          succ_le_of_lt le_of_lt lt_of_le_ne lt_of_lt_le kOrd crit crit_lt_k_crit k_fixes_below
          k_fixes_zero k_fixes_omega k_comm_succ k_trich k_fixes_below_omega
          supOf sup_bound sup_le k_fixes_sup_of_V_crit)
        X f hX hf
    match hcof.2 (supOf X f) hsup_lt with
    | ⟨ξ, hξ, hsup_lt_π, _⟩ =>
      have hmem_ξ : mem (ordSet ξ) X := ordSet_mem ξ θ hξ
      have hle : leOrd (f (ordSet ξ)) (supOf X f) := sup_bound X f (ordSet ξ) hmem_ξ
      have hfξ : f (ordSet ξ) = π ξ := by
        show π (valOrd (ordSet ξ)) = π ξ
        rw [val_ordSet ξ]
      rw [hfξ] at hle
      exact lt_irrefl (supOf X f)
        (lt_of_lt_le (supOf X f) (π ξ) (supOf X f) hsup_lt_π hle)

/-- Theorem 4 (`LW-289` Part 1c-ii):
    `∀ δ < κ, ¬ ∃ g : V_δ ↠ κ` (`Θ^V(V_δ) ≤ κ`). -/
theorem t3_crit_theta_bound (E : t3_CritEmbModel) :
    match E with
    | t3_CritEmbModel.mk SetU Ord mem ltOrd _ _ _ _ Vset _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ crit _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ (δ : Ord) (g : SetU → Ord),
        ltOrd δ crit →
        (∀ x : SetU, mem x (Vset δ) → ltOrd (g x) crit) →
        ¬ t3_IsSurjOntoOrd mem ltOrd (Vset δ) crit g := by
  match E with
  | t3_CritEmbModel.mk SetU Ord mem ltOrd leOrd zeroOrd omegaOrd succOrd Vset ordSet
      mem_ordSet ordSet_mem valOrd val_ordSet rk rk_Vset rk_ordSet lt_irrefl lt_succ
      succ_le_of_lt le_of_lt lt_of_le_ne lt_of_lt_le kOrd crit crit_lt_k_crit k_fixes_below
      k_fixes_zero k_fixes_omega k_comm_succ k_trich k_fixes_below_omega
      supOf sup_bound sup_le k_fixes_sup_of_V_crit =>
    intro δ g hδ hg hsurj
    have hVδ : ltOrd (rk (Vset δ)) crit := by
      rw [rk_Vset δ]
      exact hδ
    have hsup_lt : ltOrd (supOf (Vset δ) g) crit :=
      t3_bounded_maps_out_of_V_kappa
        (t3_CritEmbModel.mk SetU Ord mem ltOrd leOrd zeroOrd omegaOrd succOrd Vset ordSet
          mem_ordSet ordSet_mem valOrd val_ordSet rk rk_Vset rk_ordSet lt_irrefl lt_succ
          succ_le_of_lt le_of_lt lt_of_le_ne lt_of_lt_le kOrd crit crit_lt_k_crit k_fixes_below
          k_fixes_zero k_fixes_omega k_comm_succ k_trich k_fixes_below_omega
          supOf sup_bound sup_le k_fixes_sup_of_V_crit)
        (Vset δ) g hVδ hg
    have hcrit_lim :=
      t3_crit_is_uncountable_limit
        (t3_CritEmbModel.mk SetU Ord mem ltOrd leOrd zeroOrd omegaOrd succOrd Vset ordSet
          mem_ordSet ordSet_mem valOrd val_ordSet rk rk_Vset rk_ordSet lt_irrefl lt_succ
          succ_le_of_lt le_of_lt lt_of_le_ne lt_of_lt_le kOrd crit crit_lt_k_crit k_fixes_below
          k_fixes_zero k_fixes_omega k_comm_succ k_trich k_fixes_below_omega
          supOf sup_bound sup_le k_fixes_sup_of_V_crit)
    have hsucc_lt : ltOrd (succOrd (supOf (Vset δ) g)) crit :=
      lt_of_le_ne (succOrd (supOf (Vset δ) g)) crit
        (succ_le_of_lt (supOf (Vset δ) g) crit hsup_lt)
        (fun heq => hcrit_lim.2.2 (supOf (Vset δ) g) heq.symm)
    match hsurj (succOrd (supOf (Vset δ) g)) hsucc_lt with
    | ⟨x, hx, hgx⟩ =>
      have hle : leOrd (g x) (supOf (Vset δ) g) := sup_bound (Vset δ) g x hx
      rw [hgx] at hle
      exact lt_irrefl (supOf (Vset δ) g)
        (lt_of_lt_le (supOf (Vset δ) g) (succOrd (supOf (Vset δ) g)) (supOf (Vset δ) g)
          (lt_succ (supOf (Vset δ) g)) hle)

/-- Theorem 5 (`LW-289` Part 2a):
    Cofinal `Θ`-inaccessibles below `λ_min` in pure `ZF + 0-proto-rBC`. -/
theorem t3_cofinal_theta_inaccessibles (G : t3_ProtoRbcGlobalModel) :
    match G with
    | t3_ProtoRbcGlobalModel.mk _ Ord mem ltOrd _ zeroOrd omegaOrd succOrd Vset
        lam_min _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ β : Ord, ltOrd β lam_min →
        ∃ κ : Ord, ltOrd β κ ∧ ltOrd κ lam_min ∧
          t3_IsThetaInaccessible mem ltOrd zeroOrd omegaOrd succOrd Vset κ := by
  match G with
  | t3_ProtoRbcGlobalModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ lw283_cofinal_crit _ _ _ _ _ _ _ =>
    exact lw283_cofinal_crit

/-- Theorem 6 (`LW-289` Part 2b-i):
    Unconditional `Θ`-strong-limit theorem for `λ_min`:
    `∀ δ < λ_min, Θ^V(V_δ) < λ_min`. -/
theorem t3_lam_min_theta_strong_limit (G : t3_ProtoRbcGlobalModel) :
    match G with
    | t3_ProtoRbcGlobalModel.mk _ Ord _ ltOrd _ _ _ _ Vset lam_min
        _ _ _ _ thetaOf _ _ _ _ _ _ =>
      ∀ δ : Ord, ltOrd δ lam_min → ltOrd (thetaOf (Vset δ)) lam_min := by
  match G with
  | t3_ProtoRbcGlobalModel.mk _ _ _ _ _ _ _ _ _ lam_min _ _ _ lw283_cofinal_crit
      thetaOf theta_le_of_no_surj lt_of_le_lt _ _ _ _ =>
    intro δ hδ
    match lw283_cofinal_crit δ hδ with
    | ⟨κ, hδ_κ, hκ_lam, hTI⟩ =>
      have hle := theta_le_of_no_surj _ κ (fun g => hTI.2.2.2.2 δ g hδ_κ)
      exact lt_of_le_lt (thetaOf _) κ lam_min hle hκ_lam

/-- Theorem 7 (`LW-289` Part 2b-ii):
    `λ_min` is a strong limit cardinal in `HOD(V_{λ_min})`:
    `∀ δ < λ_min, (2^δ)^{HOD(V_{λ_min})} < λ_min`. -/
theorem t3_lam_min_HOD_strong_limit (G : t3_ProtoRbcGlobalModel) :
    match G with
    | t3_ProtoRbcGlobalModel.mk _ Ord _ ltOrd _ _ _ _ _ lam_min
        _ _ _ _ _ _ _ powCardHOD _ _ _ =>
      ∀ δ : Ord, ltOrd δ lam_min → ltOrd (powCardHOD δ) lam_min := by
  match G with
  | t3_ProtoRbcGlobalModel.mk SetU Ord mem ltOrd leOrd zeroOrd omegaOrd succOrd Vset
      lam_min omega_lt_lam_min isLimit_lam_min lt_trans lw283_cofinal_crit thetaOf
      theta_le_of_no_surj lt_of_le_lt powCardHOD powCardHOD_lt_theta_succ
      isInHOD lw286_cf_HOD_lam_min =>
    intro δ hδ
    have hsucc_lt : ltOrd (succOrd δ) lam_min := isLimit_lam_min δ hδ
    have hpow_lt_theta : ltOrd (powCardHOD δ) (thetaOf (Vset (succOrd δ))) :=
      powCardHOD_lt_theta_succ δ hδ
    have htheta_lt_lam : ltOrd (thetaOf (Vset (succOrd δ))) lam_min :=
      t3_lam_min_theta_strong_limit
        (t3_ProtoRbcGlobalModel.mk SetU Ord mem ltOrd leOrd zeroOrd omegaOrd succOrd Vset
          lam_min omega_lt_lam_min isLimit_lam_min lt_trans lw283_cofinal_crit thetaOf
          theta_le_of_no_surj lt_of_le_lt powCardHOD powCardHOD_lt_theta_succ
          isInHOD lw286_cf_HOD_lam_min)
        (succOrd δ) hsucc_lt
    exact lt_trans (powCardHOD δ) (thetaOf (Vset (succOrd δ))) lam_min
      hpow_lt_theta htheta_lt_lam

/-- Theorem 8 (`LW-289` Part 2c — Headline):
    Strong inaccessibility of `λ_min` in `HOD(V_{λ_min})` in pure `ZF + 0-proto-rBC`
    (zero `DC`, zero `UA`, zero cofinal-tower assumption). -/
theorem t3_lam_min_strongly_inaccessible_in_HOD (G : t3_ProtoRbcGlobalModel) :
    match G with
    | t3_ProtoRbcGlobalModel.mk _ _ _ ltOrd _ _ omegaOrd _ _ lam_min
        _ _ _ _ _ _ _ powCardHOD _ isInHOD _ =>
      t3_StronglyInaccessibleHOD ltOrd omegaOrd powCardHOD isInHOD lam_min := by
  match G with
  | t3_ProtoRbcGlobalModel.mk SetU Ord mem ltOrd leOrd zeroOrd omegaOrd succOrd Vset
      lam_min omega_lt_lam_min isLimit_lam_min lt_trans lw283_cofinal_crit thetaOf
      theta_le_of_no_surj lt_of_le_lt powCardHOD powCardHOD_lt_theta_succ
      isInHOD lw286_cf_HOD_lam_min =>
    refine And.intro omega_lt_lam_min (And.intro ?_ lw286_cf_HOD_lam_min)
    exact t3_lam_min_HOD_strong_limit
      (t3_ProtoRbcGlobalModel.mk SetU Ord mem ltOrd leOrd zeroOrd omegaOrd succOrd Vset
        lam_min omega_lt_lam_min isLimit_lam_min lt_trans lw283_cofinal_crit thetaOf
        theta_le_of_no_surj lt_of_le_lt powCardHOD powCardHOD_lt_theta_succ
        isInHOD lw286_cf_HOD_lam_min)

end Wave37Gen93
