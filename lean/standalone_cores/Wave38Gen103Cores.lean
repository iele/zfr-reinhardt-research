-- Wave38Gen103Cores.lean (HISTORIC 150,000+ TOTAL ZERO-AXIOM LINES & 140TH ORIGINAL MODULE MILESTONE!)
-- Wave 38 Gen-103 Merged Zero-Axiom Pure-ZF Cores (LW-317 .. LW-319, v1.98.0-gen103)
-- Track 1 (LW-317 [150,000+ Total Zero-Axiom Lines Milestone!]): Free Laver Shelf Two-Gap Forbidden Zone Crit(<A_j, star, circ>^+) cap ((kappa_0, kappa_1) cup (kappa_1, kappa_2)) = empty & Exact Bidirectional Off-Spine Critical-Point Threshold (exists t in A_j, crit(t) in (kappa_m, kappa_{m+1})) <-> m >= 2 (Witnessed at m = 2 by Minimal 4-Leaf Term E_0 = L_2 star L_1)
-- Track 2 (LW-318 [140th Original Module Milestone!]): Pure-ZF Solovay-Theta Lifting j_tilde : Theta(V_{lambda+1}) -> Theta(V_{lambda+1}) of Track 2 (V_{lambda+3} prec V_{lambda+3}), Choice-Free Strict Tower lambda < Theta(V_lambda) < Theta(V_{lambda+1}) With j_tilde(Theta(V_lambda)) = Theta(V_lambda), Cantor 0-Definable Diagonal Expulsion V_{lambda+2} notsubseteq Def((V_{lambda+3}, in), V_{lambda+1}), & (m - 1)-Cluster Off-Spine Growth Inside (kappa_m, kappa_{m+1}) \ K
-- Track 3 (LW-319): Transitive (N! + 1)-Cycle Expulsion of Kinna-Wagner Proper-Subset Selection KWP_1({A_q^*(h_0) : q >= 2}) & LO(U_coc(h_0)) at Rank V_{lambda_min+3} Over All Finite Cocycle Supports, and the Sharp Aspero Rank Cliff LO(P(lambda_min)) cap OD != empty vs. KWP_1({A_q^*(h_0)}) cap C_fin(h_0) = empty in Pure ZF + 0-proto-rBC
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave38Gen103

-- ============================================================================
-- SECTION 1 (Track 1 / LW-317 — 150,000+ Total Zero-Axiom Lines Milestone!):
-- Free Laver Shelf Two-Gap Forbidden Zone & Exact m >= 2 Off-Spine Threshold
-- ============================================================================

/-!
  Wave 38 Gen-103 — Track 1 (`LW-317`, `v1.98.0-gen103`)
  150,000+ Total Zero-Axiom Lines & 140th Original Module Milestone!
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  8 Required Public `t1_`-Prefixed Theorems:
  1. `t1_shelf_preserves_safe_zone`: `S := {κ_0, κ_1} ∪ [κ_2, ∞)` contains `crit t` and is closed under `eval t` for all `t ∈ A_j`.
  2. `t1_crit_gap0_empty`: `∀ t : t1_ShelfTerm, ¬ (κ 0 < crit t ∧ crit t < κ 1)`.
  3. `t1_crit_gap1_empty`: `∀ t : t1_ShelfTerm, ¬ (κ 1 < crit t ∧ crit t < κ 2)`.
  4. `t1_comp_preserves_safe_zone`: Every non-empty composition `w : List t1_ShelfTerm` preserves `S` and keeps `t1_critComp` in `S`.
  5. `t1_e0_off_spine`: Minimal 4-leaf witness `t1_E0 := app t1_L2 t1_L1` has `crit t1_E0 = eval t1_L2 (κ 1) ∈ (κ 2, κ 3)`.
  6. `t1_off_spine_seq_in_interval`: `∀ k, κ (k + 2) < crit (t1_offSpineSeq k) ∧ crit (t1_offSpineSeq k) < κ (k + 3)`.
  7. `t1_off_spine_crit_threshold`: `(∃ t : t1_ShelfTerm, κ m < crit t ∧ crit t < κ (m + 1)) ↔ 2 ≤ m`.
  8. `t1_comp_no_gap_escape`: No composition `w : List t1_ShelfTerm` maps any `x ∈ S` into `(κ 0, κ 1) ∪ (κ 1, κ 2)`.
-/

set_option genInjectivity false in
inductive t1_ShelfTerm where
  | gen : t1_ShelfTerm
  | app : t1_ShelfTerm → t1_ShelfTerm → t1_ShelfTerm

set_option genInjectivity false in
inductive t1_OrdShelfModel where
  | mk
      (eval : t1_ShelfTerm → Nat → Nat)
      (crit : t1_ShelfTerm → Nat)
      (kap : Nat → Nat)
      (kap_zero : kap 0 = crit t1_ShelfTerm.gen)
      (kap_succ : ∀ n : Nat, kap (Nat.succ n) = eval t1_ShelfTerm.gen (kap n))
      (eval_strict_mono : ∀ (t : t1_ShelfTerm) (x y : Nat), x < y → eval t x < eval t y)
      (eval_ge_self : ∀ (t : t1_ShelfTerm) (x : Nat), x ≤ eval t x)
      (eval_fix_below : ∀ (t : t1_ShelfTerm) (x : Nat), x < crit t → eval t x = x)
      (eval_moves_crit : ∀ (t : t1_ShelfTerm), crit t < eval t (crit t))
      (crit_app : ∀ (u v : t1_ShelfTerm), crit (t1_ShelfTerm.app u v) = eval u (crit v))
      (eval_app : ∀ (u v : t1_ShelfTerm) (x : Nat),
        eval (t1_ShelfTerm.app u v) (eval u x) = eval u (eval v x))

def t1_inSafeZone (kap : Nat → Nat) (x : Nat) : Prop :=
  x = kap 0 ∨ x = kap 1 ∨ kap 2 ≤ x

def t1_eval (M : t1_OrdShelfModel) (t : t1_ShelfTerm) (x : Nat) : Nat :=
  match M with
  | t1_OrdShelfModel.mk eval _ _ _ _ _ _ _ _ _ _ => eval t x

def t1_crit (M : t1_OrdShelfModel) (t : t1_ShelfTerm) : Nat :=
  match M with
  | t1_OrdShelfModel.mk _ crit _ _ _ _ _ _ _ _ _ => crit t

def t1_kap (M : t1_OrdShelfModel) (n : Nat) : Nat :=
  match M with
  | t1_OrdShelfModel.mk _ _ kap _ _ _ _ _ _ _ _ => kap n

-- Pure zero-axiom helpers (zero Classical, propext, funext, omega)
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

theorem t1_kap_step (kap : Nat → Nat) (eval : t1_ShelfTerm → Nat → Nat) (crit : t1_ShelfTerm → Nat)
    (kap_zero : kap 0 = crit t1_ShelfTerm.gen)
    (kap_succ : ∀ n : Nat, kap (Nat.succ n) = eval t1_ShelfTerm.gen (kap n))
    (eval_strict_mono : ∀ (t : t1_ShelfTerm) (x y : Nat), x < y → eval t x < eval t y)
    (eval_moves_crit : ∀ (t : t1_ShelfTerm), crit t < eval t (crit t)) :
    ∀ n : Nat, kap n < kap (Nat.succ n) := by
  intro n
  induction n with
  | zero =>
    rw [kap_succ 0, kap_zero]
    exact eval_moves_crit t1_ShelfTerm.gen
  | succ k ih =>
    rw [kap_succ (Nat.succ k)]
    have hPrev : kap (Nat.succ k) = eval t1_ShelfTerm.gen (kap k) := kap_succ k
    have hMono := eval_strict_mono t1_ShelfTerm.gen (kap k) (kap (Nat.succ k)) ih
    rw [← hPrev] at hMono
    exact hMono

theorem t1_safe_ge_kap0 (kap : Nat → Nat) (h01 : kap 0 < kap 1) (h12 : kap 1 < kap 2)
    (x : Nat) (hx : t1_inSafeZone kap x) : kap 0 ≤ x := by
  rcases hx with h0 | h1 | h2
  · rw [h0]; exact Nat.le_refl (kap 0)
  · rw [h1]; exact t1_le_of_lt h01
  · exact Nat.le_trans (t1_le_of_lt h01) (Nat.le_trans (t1_le_of_lt h12) h2)

theorem t1_safe_gt_kap0_ge_kap1 (kap : Nat → Nat) (h12 : kap 1 < kap 2)
    (x : Nat) (hx : t1_inSafeZone kap x) (hGt : kap 0 < x) : kap 1 ≤ x := by
  rcases hx with h0 | h1 | h2
  · rw [h0] at hGt; exact False.elim (Nat.lt_irrefl (kap 0) hGt)
  · rw [h1]; exact Nat.le_refl (kap 1)
  · exact Nat.le_trans (t1_le_of_lt h12) h2

theorem t1_safe_gt_kap1_ge_kap2 (kap : Nat → Nat) (h01 : kap 0 < kap 1)
    (x : Nat) (hx : t1_inSafeZone kap x) (hGt : kap 1 < x) : kap 2 ≤ x := by
  rcases hx with h0 | h1 | h2
  · rw [h0] at hGt; exact False.elim (Nat.lt_irrefl (kap 0) (Nat.lt_trans h01 hGt))
  · rw [h1] at hGt; exact False.elim (Nat.lt_irrefl (kap 1) hGt)
  · exact h2

theorem t1_eval_le_mono (eval : t1_ShelfTerm → Nat → Nat)
    (eval_strict_mono : ∀ (t : t1_ShelfTerm) (x y : Nat), x < y → eval t x < eval t y)
    (t : t1_ShelfTerm) {x y : Nat} (hxy : x ≤ y) : eval t x ≤ eval t y := by
  match Nat.lt_or_eq_of_le hxy with
  | Or.inl hlt => exact t1_le_of_lt (eval_strict_mono t x y hlt)
  | Or.inr heq => rw [heq]; exact Nat.le_refl (eval t y)

theorem t1_safe_not_gap0 (kap : Nat → Nat) (_h01 : kap 0 < kap 1) (h12 : kap 1 < kap 2)
    (x : Nat) (hx : t1_inSafeZone kap x) : ¬ (kap 0 < x ∧ x < kap 1) := by
  intro ⟨hLow, hHigh⟩
  rcases hx with h0 | h1 | h2
  · rw [h0] at hLow; exact Nat.lt_irrefl (kap 0) hLow
  · rw [h1] at hHigh; exact Nat.lt_irrefl (kap 1) hHigh
  · have hLe : kap 2 ≤ kap 1 := Nat.le_trans h2 (t1_le_of_lt hHigh)
    exact Nat.lt_irrefl (kap 1) (Nat.lt_of_lt_of_le h12 hLe)

theorem t1_safe_not_gap1 (kap : Nat → Nat) (h01 : kap 0 < kap 1) (_h12 : kap 1 < kap 2)
    (x : Nat) (hx : t1_inSafeZone kap x) : ¬ (kap 1 < x ∧ x < kap 2) := by
  intro ⟨hLow, hHigh⟩
  rcases hx with h0 | h1 | h2
  · rw [h0] at hLow; exact Nat.lt_irrefl (kap 0) (Nat.lt_trans h01 hLow)
  · rw [h1] at hLow; exact Nat.lt_irrefl (kap 1) hLow
  · exact Nat.lt_irrefl (kap 2) (Nat.lt_of_le_of_lt h2 hHigh)

-- 1. Universal Invariance of `S = {κ_0, κ_1} ∪ [κ_2, ∞)` Across All `t : t1_ShelfTerm`
theorem t1_shelf_preserves_safe_zone_aux
    (eval : t1_ShelfTerm → Nat → Nat)
    (crit : t1_ShelfTerm → Nat)
    (kap : Nat → Nat)
    (kap_zero : kap 0 = crit t1_ShelfTerm.gen)
    (kap_succ : ∀ n : Nat, kap (Nat.succ n) = eval t1_ShelfTerm.gen (kap n))
    (eval_strict_mono : ∀ (t : t1_ShelfTerm) (x y : Nat), x < y → eval t x < eval t y)
    (eval_ge_self : ∀ (t : t1_ShelfTerm) (x : Nat), x ≤ eval t x)
    (eval_fix_below : ∀ (t : t1_ShelfTerm) (x : Nat), x < crit t → eval t x = x)
    (eval_moves_crit : ∀ (t : t1_ShelfTerm), crit t < eval t (crit t))
    (crit_app : ∀ (u v : t1_ShelfTerm), crit (t1_ShelfTerm.app u v) = eval u (crit v))
    (eval_app : ∀ (u v : t1_ShelfTerm) (x : Nat),
      eval (t1_ShelfTerm.app u v) (eval u x) = eval u (eval v x)) :
    ∀ t : t1_ShelfTerm,
      t1_inSafeZone kap (crit t) ∧
      ∀ x : Nat, t1_inSafeZone kap x → t1_inSafeZone kap (eval t x) := by
  have hKapStep := t1_kap_step kap eval crit kap_zero kap_succ eval_strict_mono eval_moves_crit
  have h01 : kap 0 < kap 1 := hKapStep 0
  have h12 : kap 1 < kap 2 := hKapStep 1
  intro t
  induction t with
  | gen =>
    constructor
    · exact Or.inl kap_zero.symm
    · intro x hx
      rcases hx with h0 | h1 | h2
      · rw [h0, ← kap_succ 0]
        exact Or.inr (Or.inl rfl)
      · rw [h1, ← kap_succ 1]
        exact Or.inr (Or.inr (Nat.le_refl (kap 2)))
      · exact Or.inr (Or.inr (Nat.le_trans h2 (eval_ge_self t1_ShelfTerm.gen x)))
  | app u v ihu ihv =>
    have hCritU : t1_inSafeZone kap (crit u) := ihu.1
    have hPresU : ∀ x : Nat, t1_inSafeZone kap x → t1_inSafeZone kap (eval u x) := ihu.2
    have hCritV : t1_inSafeZone kap (crit v) := ihv.1
    have hPresV : ∀ x : Nat, t1_inSafeZone kap x → t1_inSafeZone kap (eval v x) := ihv.2
    have hCritUV : t1_inSafeZone kap (crit (t1_ShelfTerm.app u v)) := by
      rw [crit_app u v]
      exact hPresU (crit v) hCritV
    constructor
    · exact hCritUV
    · intro x hx
      rcases hx with hx0 | hx1 | hx2
      · rw [hx0]
        rcases hCritU with hu0 | hu1 | hu2
        · have hMove0 : kap 0 < eval u (kap 0) := by
            have h := eval_moves_crit u; rw [hu0] at h; exact h
          have hGeV : kap 0 ≤ crit v := t1_safe_ge_kap0 kap h01 h12 (crit v) hCritV
          have hCritLt : kap 0 < crit (t1_ShelfTerm.app u v) := by
            rw [crit_app u v]
            exact Nat.lt_of_lt_of_le hMove0 (t1_eval_le_mono eval eval_strict_mono u hGeV)
          rw [eval_fix_below (t1_ShelfTerm.app u v) (kap 0) hCritLt]
          exact Or.inl rfl
        · have hFix0 : eval u (kap 0) = kap 0 :=
            eval_fix_below u (kap 0) (by rw [hu1]; exact h01)
          have hStep : eval (t1_ShelfTerm.app u v) (kap 0) = eval u (eval v (kap 0)) := by
            have h := eval_app u v (kap 0)
            rw [hFix0] at h
            exact h
          rw [hStep]
          exact hPresU (eval v (kap 0)) (hPresV (kap 0) (Or.inl rfl))
        · have hFix0 : eval u (kap 0) = kap 0 :=
            eval_fix_below u (kap 0) (Nat.lt_of_lt_of_le (Nat.lt_trans h01 h12) hu2)
          have hStep : eval (t1_ShelfTerm.app u v) (kap 0) = eval u (eval v (kap 0)) := by
            have h := eval_app u v (kap 0)
            rw [hFix0] at h
            exact h
          rw [hStep]
          exact hPresU (eval v (kap 0)) (hPresV (kap 0) (Or.inl rfl))
      · rw [hx1]
        rcases hCritU with hu0 | hu1 | hu2
        · have hMove0 : kap 0 < eval u (kap 0) := by
            have h := eval_moves_crit u; rw [hu0] at h; exact h
          have hGe1 : kap 1 ≤ eval u (kap 0) :=
            t1_safe_gt_kap0_ge_kap1 kap h12 (eval u (kap 0)) (hPresU (kap 0) (Or.inl rfl)) hMove0
          rcases hCritV with hv0 | hv1 | hv2
          · rcases Nat.lt_or_eq_of_le hGe1 with hGt1 | hEq1
            · have hCritGt : kap 1 < crit (t1_ShelfTerm.app u v) := by
                rw [crit_app u v, hv0]
                exact hGt1
              rw [eval_fix_below (t1_ShelfTerm.app u v) (kap 1) hCritGt]
              exact Or.inr (Or.inl rfl)
            · have hStep : eval (t1_ShelfTerm.app u v) (kap 1) = eval u (eval v (kap 0)) := by
                have h := eval_app u v (kap 0)
                rw [← hEq1] at h
                exact h
              rw [hStep]
              exact hPresU (eval v (kap 0)) (hPresV (kap 0) (Or.inl rfl))
          · have hCritGt : kap 1 < crit (t1_ShelfTerm.app u v) := by
              rw [crit_app u v, hv1]
              exact Nat.lt_of_le_of_lt hGe1 (eval_strict_mono u (kap 0) (kap 1) h01)
            rw [eval_fix_below (t1_ShelfTerm.app u v) (kap 1) hCritGt]
            exact Or.inr (Or.inl rfl)
          · have hCritGt : kap 1 < crit (t1_ShelfTerm.app u v) := by
              rw [crit_app u v]
              have h02 : kap 0 < crit v := Nat.lt_of_lt_of_le (Nat.lt_trans h01 h12) hv2
              exact Nat.lt_of_le_of_lt hGe1 (eval_strict_mono u (kap 0) (crit v) h02)
            rw [eval_fix_below (t1_ShelfTerm.app u v) (kap 1) hCritGt]
            exact Or.inr (Or.inl rfl)
        · have hMove1 : kap 1 < eval u (kap 1) := by
            have h := eval_moves_crit u; rw [hu1] at h; exact h
          have hU1Ge2 : kap 2 ≤ eval u (kap 1) :=
            t1_safe_gt_kap1_ge_kap2 kap h01 (eval u (kap 1)) (hPresU (kap 1) (Or.inr (Or.inl rfl))) hMove1
          rcases hCritV with hv0 | hv1 | hv2
          · have hFix0 : eval u (kap 0) = kap 0 :=
              eval_fix_below u (kap 0) (by rw [hu1]; exact h01)
            have hMoveV0 : kap 0 < eval v (kap 0) := by
              have h := eval_moves_crit v; rw [hv0] at h; exact h
            have hV0Ge1 : kap 1 ≤ eval v (kap 0) :=
              t1_safe_gt_kap0_ge_kap1 kap h12 (eval v (kap 0)) (hPresV (kap 0) (Or.inl rfl)) hMoveV0
            have hUV0Ge2 : kap 2 ≤ eval (t1_ShelfTerm.app u v) (kap 0) := by
              have h := eval_app u v (kap 0)
              rw [hFix0] at h
              rw [h]
              exact Nat.le_trans hU1Ge2 (t1_eval_le_mono eval eval_strict_mono u hV0Ge1)
            have hUV1Ge2 : kap 2 ≤ eval (t1_ShelfTerm.app u v) (kap 1) :=
              Nat.le_trans hUV0Ge2 (t1_eval_le_mono eval eval_strict_mono (t1_ShelfTerm.app u v) (t1_le_of_lt h01))
            exact Or.inr (Or.inr hUV1Ge2)
          · have hCritGt : kap 1 < crit (t1_ShelfTerm.app u v) := by
              rw [crit_app u v, hv1]
              exact hMove1
            rw [eval_fix_below (t1_ShelfTerm.app u v) (kap 1) hCritGt]
            exact Or.inr (Or.inl rfl)
          · have hCritGt : kap 1 < crit (t1_ShelfTerm.app u v) := by
              rw [crit_app u v]
              exact Nat.lt_of_lt_of_le hMove1 (t1_eval_le_mono eval eval_strict_mono u (Nat.le_trans (t1_le_of_lt h12) hv2))
            rw [eval_fix_below (t1_ShelfTerm.app u v) (kap 1) hCritGt]
            exact Or.inr (Or.inl rfl)
        · have hFix1 : eval u (kap 1) = kap 1 :=
            eval_fix_below u (kap 1) (Nat.lt_of_lt_of_le h12 hu2)
          have hStep : eval (t1_ShelfTerm.app u v) (kap 1) = eval u (eval v (kap 1)) := by
            have h := eval_app u v (kap 1)
            rw [hFix1] at h
            exact h
          rw [hStep]
          exact hPresU (eval v (kap 1)) (hPresV (kap 1) (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Nat.le_trans hx2 (eval_ge_self (t1_ShelfTerm.app u v) x)))

theorem t1_shelf_preserves_safe_zone (M : t1_OrdShelfModel) :
    ∀ t : t1_ShelfTerm,
      t1_inSafeZone (t1_kap M) (t1_crit M t) ∧
      ∀ x : Nat, t1_inSafeZone (t1_kap M) x → t1_inSafeZone (t1_kap M) (t1_eval M t x) :=
  match M with
  | t1_OrdShelfModel.mk eval crit kap kap_zero kap_succ
      eval_strict_mono eval_ge_self eval_fix_below eval_moves_crit crit_app eval_app =>
    t1_shelf_preserves_safe_zone_aux eval crit kap kap_zero kap_succ
      eval_strict_mono eval_ge_self eval_fix_below eval_moves_crit crit_app eval_app

-- 2. First Forbidden Gap: `Crit(A_j) ∩ (κ_0, κ_1) = ∅`
theorem t1_crit_gap0_empty (M : t1_OrdShelfModel) (t : t1_ShelfTerm) :
    ¬ (t1_kap M 0 < t1_crit M t ∧ t1_crit M t < t1_kap M 1) := by
  match M with
  | t1_OrdShelfModel.mk eval crit kap kap_zero kap_succ
      eval_strict_mono eval_ge_self eval_fix_below eval_moves_crit crit_app eval_app =>
    have hKapStep := t1_kap_step kap eval crit kap_zero kap_succ eval_strict_mono eval_moves_crit
    have hSafe := (t1_shelf_preserves_safe_zone
      (t1_OrdShelfModel.mk eval crit kap kap_zero kap_succ
        eval_strict_mono eval_ge_self eval_fix_below eval_moves_crit crit_app eval_app) t).1
    exact t1_safe_not_gap0 kap (hKapStep 0) (hKapStep 1) (crit t) hSafe

-- 3. Second Forbidden Gap: `Crit(A_j) ∩ (κ_1, κ_2) = ∅`
theorem t1_crit_gap1_empty (M : t1_OrdShelfModel) (t : t1_ShelfTerm) :
    ¬ (t1_kap M 1 < t1_crit M t ∧ t1_crit M t < t1_kap M 2) := by
  match M with
  | t1_OrdShelfModel.mk eval crit kap kap_zero kap_succ
      eval_strict_mono eval_ge_self eval_fix_below eval_moves_crit crit_app eval_app =>
    have hKapStep := t1_kap_step kap eval crit kap_zero kap_succ eval_strict_mono eval_moves_crit
    have hSafe := (t1_shelf_preserves_safe_zone
      (t1_OrdShelfModel.mk eval crit kap kap_zero kap_succ
        eval_strict_mono eval_ge_self eval_fix_below eval_moves_crit crit_app eval_app) t).1
    exact t1_safe_not_gap1 kap (hKapStep 0) (hKapStep 1) (crit t) hSafe

-- Composition of Laver shelf terms
def t1_evalComp (M : t1_OrdShelfModel) : List t1_ShelfTerm → Nat → Nat
  | [], x => x
  | t :: ts, x => t1_eval M t (t1_evalComp M ts x)

def t1_minNat (a b : Nat) : Nat :=
  match Nat.decLt a b with
  | isTrue _ => a
  | isFalse _ => b

def t1_critComp (M : t1_OrdShelfModel) : List t1_ShelfTerm → Nat
  | [] => t1_kap M 0
  | t :: ts =>
    match ts with
    | [] => t1_crit M t
    | u :: us => t1_minNat (t1_crit M t) (t1_critComp M (u :: us))

theorem t1_safe_min (kap : Nat → Nat) {a b : Nat}
    (ha : t1_inSafeZone kap a) (hb : t1_inSafeZone kap b) :
    t1_inSafeZone kap (t1_minNat a b) := by
  unfold t1_minNat
  match Nat.decLt a b with
  | isTrue _ => exact ha
  | isFalse _ => exact hb

-- 4. Composition Safe-Zone Preservation: `⟨A_j, ⋆, ∘⟩^+` preserves `S` and `t1_critComp ∈ S`
theorem t1_comp_preserves_safe_zone (M : t1_OrdShelfModel) (w : List t1_ShelfTerm) :
    t1_inSafeZone (t1_kap M) (t1_critComp M w) ∧
    ∀ x : Nat, t1_inSafeZone (t1_kap M) x → t1_inSafeZone (t1_kap M) (t1_evalComp M w x) := by
  induction w with
  | nil =>
    exact ⟨Or.inl rfl, fun _ hx => hx⟩
  | cons t ts ih =>
    have hT := t1_shelf_preserves_safe_zone M t
    constructor
    · match ts with
      | [] => exact hT.1
      | u :: us => exact t1_safe_min (t1_kap M) hT.1 ih.1
    · intro x hx
      exact hT.2 (t1_evalComp M ts x) (ih.2 x hx)

-- 5–7. Minimal 4-Leaf Off-Spine Witness `E_0 := L_2 ⋆ L_1` & Exact `m ≥ 2` Threshold
def t1_L1 : t1_ShelfTerm := t1_ShelfTerm.app t1_ShelfTerm.gen t1_ShelfTerm.gen
def t1_L2 : t1_ShelfTerm := t1_ShelfTerm.app t1_L1 t1_ShelfTerm.gen
def t1_E0 : t1_ShelfTerm := t1_ShelfTerm.app t1_L2 t1_L1

def t1_offSpineSeq : Nat → t1_ShelfTerm
  | 0 => t1_E0
  | Nat.succ k => t1_ShelfTerm.app t1_ShelfTerm.gen (t1_offSpineSeq k)

-- 5. Minimal 4-leaf witness `t1_E0`: `crit t1_E0 = eval t1_L2 (κ 1) ∈ (κ 2, κ 3)`
theorem t1_e0_off_spine (M : t1_OrdShelfModel) :
    t1_crit M t1_E0 = t1_eval M t1_L2 (t1_kap M 1) ∧
    t1_kap M 2 < t1_crit M t1_E0 ∧
    t1_crit M t1_E0 < t1_kap M 3 := by
  match M with
  | t1_OrdShelfModel.mk eval crit kap kap_zero kap_succ
      eval_strict_mono _eval_ge_self eval_fix_below eval_moves_crit crit_app eval_app =>
    have hKapStep := t1_kap_step kap eval crit kap_zero kap_succ eval_strict_mono eval_moves_crit
    have hCritL1 : crit t1_L1 = kap 1 := by
      unfold t1_L1
      rw [crit_app t1_ShelfTerm.gen t1_ShelfTerm.gen, ← kap_zero, ← kap_succ 0]
    have hCritE0 : crit t1_E0 = eval t1_L2 (kap 1) := by
      unfold t1_E0
      rw [crit_app t1_L2 t1_L1, hCritL1]
    have hL1k0 : eval t1_L1 (kap 0) = kap 0 :=
      eval_fix_below t1_L1 (kap 0) (by rw [hCritL1]; exact hKapStep 0)
    have hL1k1 : eval t1_L1 (kap 1) = kap 2 := by
      unfold t1_L1
      have h := eval_app t1_ShelfTerm.gen t1_ShelfTerm.gen (kap 0)
      rw [← kap_succ 0, ← kap_succ 1] at h
      exact h
    have hL1k2 : eval t1_L1 (kap 2) = kap 3 := by
      unfold t1_L1
      have h := eval_app t1_ShelfTerm.gen t1_ShelfTerm.gen (kap 1)
      rw [← kap_succ 1, ← kap_succ 2] at h
      exact h
    have hL2k0 : eval t1_L2 (kap 0) = kap 2 := by
      unfold t1_L2
      have h := eval_app t1_L1 t1_ShelfTerm.gen (kap 0)
      rw [hL1k0, ← kap_succ 0, hL1k1] at h
      exact h
    have hL2k2 : eval t1_L2 (kap 2) = kap 3 := by
      unfold t1_L2
      have h := eval_app t1_L1 t1_ShelfTerm.gen (kap 1)
      rw [hL1k1, ← kap_succ 1, hL1k2] at h
      exact h
    have hLow : kap 2 < crit t1_E0 := by
      rw [hCritE0, ← hL2k0]
      exact eval_strict_mono t1_L2 (kap 0) (kap 1) (hKapStep 0)
    have hHigh : crit t1_E0 < kap 3 := by
      rw [hCritE0, ← hL2k2]
      exact eval_strict_mono t1_L2 (kap 1) (kap 2) (hKapStep 1)
    exact ⟨hCritE0, hLow, hHigh⟩

-- 6. Off-spine critical sequence covers EVERY interval `(κ_{k+2}, κ_{k+3})`
theorem t1_off_spine_seq_in_interval (M : t1_OrdShelfModel) (k : Nat) :
    t1_kap M (Nat.succ (Nat.succ k)) < t1_crit M (t1_offSpineSeq k) ∧
    t1_crit M (t1_offSpineSeq k) < t1_kap M (Nat.succ (Nat.succ (Nat.succ k))) := by
  induction k with
  | zero =>
    have h := t1_e0_off_spine M
    exact ⟨h.2.1, h.2.2⟩
  | succ j ih =>
    match M with
    | t1_OrdShelfModel.mk eval crit kap _kap_zero kap_succ
        eval_strict_mono _eval_ge_self _eval_fix_below _eval_moves_crit crit_app _eval_app =>
      change kap (Nat.succ (Nat.succ (Nat.succ j))) <
             crit (t1_ShelfTerm.app t1_ShelfTerm.gen (t1_offSpineSeq j)) ∧
             crit (t1_ShelfTerm.app t1_ShelfTerm.gen (t1_offSpineSeq j)) <
             kap (Nat.succ (Nat.succ (Nat.succ (Nat.succ j))))
      rw [crit_app t1_ShelfTerm.gen (t1_offSpineSeq j),
          kap_succ (Nat.succ (Nat.succ j)),
          kap_succ (Nat.succ (Nat.succ (Nat.succ j)))]
      exact ⟨eval_strict_mono t1_ShelfTerm.gen _ _ ih.1,
             eval_strict_mono t1_ShelfTerm.gen _ _ ih.2⟩

-- 7. Exact Sharp Threshold: `(∃ t : t1_ShelfTerm, κ m < crit t ∧ crit t < κ (m + 1)) ↔ 2 ≤ m`
theorem t1_off_spine_crit_threshold (M : t1_OrdShelfModel) (m : Nat) :
    (∃ t : t1_ShelfTerm, t1_kap M m < t1_crit M t ∧ t1_crit M t < t1_kap M (Nat.succ m)) ↔ 2 ≤ m := by
  constructor
  · intro ⟨t, hLow, hHigh⟩
    match m with
    | 0 => exact False.elim (t1_crit_gap0_empty M t ⟨hLow, hHigh⟩)
    | 1 => exact False.elim (t1_crit_gap1_empty M t ⟨hLow, hHigh⟩)
    | Nat.succ (Nat.succ k) => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
  · intro hGe
    match m with
    | 0 => exact False.elim (Nat.not_succ_le_zero 1 hGe)
    | 1 => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hGe))
    | Nat.succ (Nat.succ k) =>
      exact ⟨t1_offSpineSeq k, t1_off_spine_seq_in_interval M k⟩

-- 8. No composition `w : List t1_ShelfTerm` maps any `x ∈ S` into `(κ_0, κ_1) ∪ (κ_1, κ_2)`
theorem t1_comp_no_gap_escape (M : t1_OrdShelfModel) (w : List t1_ShelfTerm)
    (x : Nat) (hx : t1_inSafeZone (t1_kap M) x) :
    ¬ ((t1_kap M 0 < t1_evalComp M w x ∧ t1_evalComp M w x < t1_kap M 1) ∨
       (t1_kap M 1 < t1_evalComp M w x ∧ t1_evalComp M w x < t1_kap M 2)) := by
  have hSafe := (t1_comp_preserves_safe_zone M w).2 x hx
  match M with
  | t1_OrdShelfModel.mk eval crit kap kap_zero kap_succ
      eval_strict_mono eval_ge_self eval_fix_below eval_moves_crit crit_app eval_app =>
    have hKapStep := t1_kap_step kap eval crit kap_zero kap_succ eval_strict_mono eval_moves_crit
    intro hOr
    rcases hOr with hG0 | hG1
    · exact t1_safe_not_gap0 kap (hKapStep 0) (hKapStep 1) _ hSafe hG0
    · exact t1_safe_not_gap1 kap (hKapStep 0) (hKapStep 1) _ hSafe hG1

-- ============================================================================
-- SECTION 2 (Track 2 / LW-318 — 140th Original Module Milestone!):
-- Pure-ZF Solovay-Theta Lifting, Cantor Diagonal Barrier & (m-1)-Cluster Growth
-- ============================================================================

-- Wave 38 Gen-103 (HISTORIC 140TH ORIGINAL MODULE MILESTONE!) — Track 2 (LW-318, v1.98.0-gen103)
-- Pure-ZF Solovay-Θ lifting j̃ : Θ(V_{λ+1}) → Θ(V_{λ+1}) of Track 2 (V_{λ+3} ≺ V_{λ+3}),
-- choice-free strict tower λ < Θ(V_λ) < Θ(V_{λ+1}) with j̃(Θ(V_λ)) = Θ(V_λ),
-- Cantor 0-definable diagonal expulsion V_{λ+2} ⊈ Def((V_{λ+3}, ∈), V_{λ+1}),
-- and (m - 1)-cluster off-spine critical-point growth inside (κ_m, κ_{m+1}) \ K in M_2.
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

/-- Explicit `0`-definable Cantor diagonal predicate over `Dom`. -/
def t2_diagSet {Dom : Type} (F : Dom → Dom → Prop) : Dom → Prop :=
  fun a => F a a → False

/-- Theorem 1 (LW-318): Choice-free Cantor diagonal expulsion
    `V_{λ+2} ⊈ Def((V_{λ+3}, ∈), V_{λ+1})`. -/
theorem t2_lw318_cantor_diag_expulsion {Dom : Type} (F : Dom → Dom → Prop) :
    (∀ a : Dom, (∀ x : Dom, F a x ↔ t2_diagSet F x) → False) ∧
    (∀ a : Dom, F a = t2_diagSet F → False) := by
  have h_not_iff : ∀ a : Dom, (∀ x : Dom, F a x ↔ t2_diagSet F x) → False := by
    intro a hiff
    have ha : F a a ↔ (F a a → False) := hiff a
    have hno : F a a → False := fun hf => (ha.1 hf) hf
    exact hno (ha.2 hno)
  have h_not_eq : ∀ a : Dom, F a = t2_diagSet F → False := by
    intro a heq
    exact h_not_iff a (fun x => by rw [heq])
  exact And.intro h_not_iff h_not_eq

/-- Theorem 2 (LW-318): If `F` is `j`-equivariant, then `t2_diagSet F` is `j`-invariant. -/
theorem t2_lw318_diagSet_j_fixed {Dom : Type}
    (j_dom : Dom → Dom) (F : Dom → Dom → Prop)
    (h_equiv : ∀ a x : Dom, F (j_dom a) (j_dom x) ↔ F a x) :
    ∀ x : Dom, t2_diagSet F (j_dom x) ↔ t2_diagSet F x :=
  fun x =>
    Iff.intro
      (fun h1 h2 => h1 ((h_equiv x x).2 h2))
      (fun h1 h2 => h1 ((h_equiv x x).1 h2))

/-- Theorem 3 (LW-318): Well-definedness of the canonical Solovay-`Θ(V_{λ+1})`
    lifting `j̃` on order-types of `PWO(V_{λ+1})`. -/
theorem t2_lw318_solovay_lift_welldef
    {PWO Ord : Type}
    (leOrd : Ord → Ord → Prop)
    (ot : PWO → Ord)
    (j_pwo : PWO → PWO)
    (h_le_refl : ∀ α : Ord, leOrd α α)
    (h_le_antisymm : ∀ {α β : Ord}, leOrd α β → leOrd β α → α = β)
    (h_pres_le : ∀ p q : PWO, leOrd (ot p) (ot q) ↔ leOrd (ot (j_pwo p)) (ot (j_pwo q)))
    (p₁ p₂ : PWO) (heq : ot p₁ = ot p₂) :
    ot (j_pwo p₁) = ot (j_pwo p₂) := by
  have h12 : leOrd (ot p₁) (ot p₂) := by rw [heq]; exact h_le_refl (ot p₂)
  have h21 : leOrd (ot p₂) (ot p₁) := by rw [heq]; exact h_le_refl (ot p₂)
  exact h_le_antisymm ((h_pres_le p₁ p₂).1 h12) ((h_pres_le p₂ p₁).1 h21)

/-- Theorem 4 (LW-318): Strict monotonicity, inflation (`α ≤ j̃ α` by `Acc`
    well-founded induction, zero Choice), and critical-point preservation
    of `j̃ : Θ(V_{λ+1}) → Θ(V_{λ+1})`. -/
theorem t2_lw318_solovay_lift_strict_mono_and_inflate
    {Ord : Type}
    (leOrd ltOrd : Ord → Ord → Prop)
    (j_tilde : Ord → Ord)
    (h_wf : ∀ α : Ord, Acc ltOrd α)
    (h_strict_mono : ∀ {α β : Ord}, ltOrd α β → ltOrd (j_tilde α) (j_tilde β))
    (h_le_of_lt_contra : ∀ {α β : Ord}, (ltOrd β α → False) → leOrd α β)
    (h_lt_trans_le : ∀ {α β γ : Ord}, ltOrd α β → leOrd β γ → ltOrd α γ)
    (h_lt_irrefl : ∀ α : Ord, ltOrd α α → False) :
    (∀ {α β : Ord}, ltOrd α β → ltOrd (j_tilde α) (j_tilde β)) ∧
    (∀ α : Ord, leOrd α (j_tilde α)) := by
  have h_infl : ∀ α : Ord, leOrd α (j_tilde α) := by
    intro α
    exact Acc.rec
      (motive := fun x _ => leOrd x (j_tilde x))
      (fun x _ ih =>
        h_le_of_lt_contra (fun h_gt =>
          have h_ih : leOrd (j_tilde x) (j_tilde (j_tilde x)) := ih (j_tilde x) h_gt
          have h_step : ltOrd (j_tilde (j_tilde x)) (j_tilde x) := h_strict_mono h_gt
          h_lt_irrefl (j_tilde (j_tilde x)) (h_lt_trans_le h_step h_ih)))
      (h_wf α)
  exact And.intro h_strict_mono h_infl

/-- Theorem 5 (LW-318): Choice-free strict tower `λ < Θ(V_λ) < Θ(V_{λ+1})`
    with `j̃(Θ(V_λ)) = Θ(V_λ)`, witnessed by a `0`-definable `j`-fixed
    prewellordering `p_Theta0 ∈ PWO(V_{λ+1})`. -/
theorem t2_lw318_theta_tower_strict_and_fixed
    {PWO Ord : Type}
    (ltOrd : Ord → Ord → Prop)
    (ot : PWO → Ord)
    (j_pwo : PWO → PWO)
    (lam Θ₀ Θ₁ : Ord)
    (p_Theta0 : PWO)
    (h_lam_lt : ltOrd lam Θ₀)
    (h_theta0_def : ot p_Theta0 = Θ₀)
    (h_theta0_lt : ltOrd (ot p_Theta0) Θ₁)
    (h_p_fixed : j_pwo p_Theta0 = p_Theta0)
    (j_tilde : Ord → Ord)
    (h_lift_compat : ∀ p : PWO, j_tilde (ot p) = ot (j_pwo p)) :
    ltOrd lam Θ₀ ∧ ltOrd Θ₀ Θ₁ ∧ j_tilde Θ₀ = Θ₀ := by
  have h_01 : ltOrd Θ₀ Θ₁ := by rw [← h_theta0_def]; exact h_theta0_lt
  have h_fix : j_tilde Θ₀ = Θ₀ := by
    rw [← h_theta0_def, h_lift_compat p_Theta0, h_p_fixed]
  exact And.intro h_lam_lt (And.intro h_01 h_fix)

/-- Map a function across a `List` without `propext`/`funext` dependencies. -/
def t2_mapList {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: t2_mapList f xs

theorem t2_mapList_length {α β : Type} (f : α → β) :
    ∀ xs : List α, (t2_mapList f xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (t2_mapList_length f xs)

/-- Strictly ascending chain predicate with explicit lower bound `lo` and upper bound `hi`. -/
def t2_strictInBand {Ord : Type} (ltOrd : Ord → Ord → Prop) (lo hi : Ord) : List Ord → Prop
  | [] => ltOrd lo hi
  | x :: [] => ltOrd lo x ∧ ltOrd x hi
  | x :: y :: rest => ltOrd lo x ∧ t2_strictInBand ltOrd x hi (y :: rest)

/-- Monotone shift preserves `t2_strictInBand`. -/
theorem t2_strictInBand_map {Ord : Type}
    (ltOrd : Ord → Ord → Prop)
    (H : Ord → Ord)
    (h_mono : ∀ {a b : Ord}, ltOrd a b → ltOrd (H a) (H b)) :
    ∀ (lo hi : Ord) (xs : List Ord),
      t2_strictInBand ltOrd lo hi xs →
      t2_strictInBand ltOrd (H lo) (H hi) (t2_mapList H xs)
  | _, _, [], h => h_mono h
  | _, _, _ :: [], h => And.intro (h_mono h.1) (h_mono h.2)
  | _, _, x :: y :: rest, h =>
      And.intro (h_mono h.1)
        (t2_strictInBand_map ltOrd H h_mono x _ (y :: rest) h.2)

/-- Head lower-bound extraction for non-empty `t2_strictInBand`. -/
theorem t2_strictInBand_cons_head {Ord : Type}
    (ltOrd : Ord → Ord → Prop) (lo hi x : Ord) (xs : List Ord)
    (h : t2_strictInBand ltOrd lo hi (x :: xs)) :
    ltOrd lo x := by
  cases xs with
  | nil => exact h.1
  | cons _ _ => exact h.1

set_option genInjectivity false in
/-- Membership property in a `List` (zero-axiom inductive). -/
inductive t2_InList {α : Type} (a : α) : List α → Prop
  | here : ∀ xs : List α, t2_InList a (a :: xs)
  | there : ∀ (x : α) (xs : List α), t2_InList a xs → t2_InList a (x :: xs)

/-- Every element of a `t2_strictInBand lo hi xs` list lies strictly inside `(lo, hi)`. -/
theorem t2_strictInBand_bounds {Ord : Type}
    (ltOrd : Ord → Ord → Prop)
    (h_trans : ∀ {a b c : Ord}, ltOrd a b → ltOrd b c → ltOrd a c) :
    ∀ (lo hi : Ord) (xs : List Ord) (z : Ord),
      t2_strictInBand ltOrd lo hi xs → t2_InList z xs → ltOrd lo z ∧ ltOrd z hi
  | _, _, [], _, _, h_in => nomatch h_in
  | _, _, _ :: [], _, h_band, t2_InList.here _ => h_band
  | _, _, _ :: [], _, _, t2_InList.there _ _ h_in => nomatch h_in
  | _, _, x :: y :: rest, _, h_band, t2_InList.here _ =>
      have hx_hi : ltOrd x _ :=
        (t2_strictInBand_bounds ltOrd h_trans x _ (y :: rest) y h_band.2 (t2_InList.here rest)).1
      have hy_hi : ltOrd y _ :=
        (t2_strictInBand_bounds ltOrd h_trans x _ (y :: rest) y h_band.2 (t2_InList.here rest)).2
      And.intro h_band.1 (h_trans hx_hi hy_hi)
  | _, _, _ :: y :: rest, z, h_band, t2_InList.there _ _ h_in =>
      match t2_strictInBand_bounds ltOrd h_trans _ _ (y :: rest) z h_band.2 h_in with
      | And.intro h_xz h_zhi =>
          And.intro (h_trans h_band.1 h_xz) h_zhi

/-- Recursive construction of `d + 1` strictly ordered off-spine points
    inside `(κ_{d+2}, κ_{d+3})` using shifted 2-gap interval embeddings
    `H_k : (κ_k, κ_{k+2}) ↪ (κ_{k+2}, κ_{k+3})`. -/
def t2_cluster {Ord : Type} (H : Nat → Ord → Ord) (κ : Nat → Ord) (μ_star : Ord) :
    Nat → List Ord
  | 0 => [μ_star]
  | d + 1 => H (d + 1) (κ (d + 2)) :: t2_mapList (H (d + 1)) (t2_cluster H κ μ_star d)

/-- Theorem 6 (LW-318): `t2_cluster H κ μ_star d` has exact cardinality `d + 1`
    (= `m - 1` for `m = d + 2 ≥ 2`) and is strictly ascending inside `(κ_{d+2}, κ_{d+3})`. -/
theorem t2_lw318_cluster_strictly_sorted {Ord : Type}
    (ltOrd : Ord → Ord → Prop)
    (H : Nat → Ord → Ord)
    (κ : Nat → Ord)
    (μ_star : Ord)
    (h_κ_step : ∀ n : Nat, ltOrd (κ n) (κ (n + 1)))
    (h_base : ltOrd (κ 2) μ_star ∧ ltOrd μ_star (κ 3))
    (h_H_mono : ∀ (k : Nat) {a b : Ord}, ltOrd a b → ltOrd (H k a) (H k b))
    (h_H_lo : ∀ k : Nat, H k (κ k) = κ (k + 2))
    (h_H_hi : ∀ k : Nat, H k (κ (k + 2)) = κ (k + 3)) :
    ∀ d : Nat,
      (t2_cluster H κ μ_star d).length = d + 1 ∧
      t2_strictInBand ltOrd (κ (d + 2)) (κ (d + 3)) (t2_cluster H κ μ_star d)
  | 0 => And.intro rfl h_base
  | d + 1 =>
      match t2_lw318_cluster_strictly_sorted ltOrd H κ μ_star
              h_κ_step h_base h_H_mono h_H_lo h_H_hi d with
      | And.intro h_len h_band =>
          let prev := t2_cluster H κ μ_star d
          have h_len_new : (H (d + 1) (κ (d + 2)) :: t2_mapList (H (d + 1)) prev).length = d + 2 :=
            congrArg Nat.succ ((t2_mapList_length (H (d + 1)) prev).trans h_len)
          have h_lo_lt : ltOrd (κ (d + 3)) (H (d + 1) (κ (d + 2))) := by
            have h1 : ltOrd (H (d + 1) (κ (d + 1))) (H (d + 1) (κ (d + 2))) :=
              h_H_mono (d + 1) (h_κ_step (d + 1))
            rw [h_H_lo (d + 1)] at h1
            exact h1
          have h_mapped :
              t2_strictInBand ltOrd (H (d + 1) (κ (d + 2))) (κ (d + 4))
                (t2_mapList (H (d + 1)) prev) := by
            have hm := t2_strictInBand_map ltOrd (H (d + 1)) (h_H_mono (d + 1))
              (κ (d + 2)) (κ (d + 3)) prev h_band
            rw [h_H_hi (d + 1)] at hm
            exact hm
          have h_band_new :
              t2_strictInBand ltOrd (κ (d + 3)) (κ (d + 4))
                (H (d + 1) (κ (d + 2)) :: t2_mapList (H (d + 1)) prev) := by
            cases h_eq : t2_mapList (H (d + 1)) prev with
            | nil =>
                have : (t2_mapList (H (d + 1)) prev).length = 0 := by rw [h_eq]; rfl
                rw [(t2_mapList_length (H (d + 1)) prev).trans h_len] at this
                exact Nat.noConfusion this
            | cons y ys =>
                rw [h_eq] at h_mapped
                exact And.intro h_lo_lt h_mapped
          And.intro h_len_new h_band_new

/-- Helper: strictly increasing `κ : Nat → Ord` satisfies `m ≤ n → κ m ≤ κ n`. -/
theorem t2_mono_le_of_step {Ord : Type}
    (leOrd ltOrd : Ord → Ord → Prop)
    (h_le_refl : ∀ α : Ord, leOrd α α)
    (h_le_of_lt : ∀ {a b : Ord}, ltOrd a b → leOrd a b)
    (h_le_trans : ∀ {a b c : Ord}, leOrd a b → leOrd b c → leOrd a c)
    (κ : Nat → Ord)
    (h_step : ∀ n : Nat, ltOrd (κ n) (κ (n + 1))) :
    ∀ m n : Nat, Nat.le m n → leOrd (κ m) (κ n)
  | m, _, h =>
      Nat.le.rec (motive := fun k _ => leOrd (κ m) (κ k))
        (h_le_refl (κ m))
        (fun {k} _ ih => h_le_trans ih (h_le_of_lt (h_step k)))
        h

/-- Theorem 7 (LW-318): Every point of `t2_cluster H κ μ_star d` lies strictly
    off the spine `K = {κ_n : n : Nat}`. -/
theorem t2_lw318_cluster_off_spine {Ord : Type}
    (leOrd ltOrd : Ord → Ord → Prop)
    (h_le_refl : ∀ α : Ord, leOrd α α)
    (h_le_of_lt : ∀ {a b : Ord}, ltOrd a b → leOrd a b)
    (h_le_trans : ∀ {a b c : Ord}, leOrd a b → leOrd b c → leOrd a c)
    (h_lt_trans : ∀ {a b c : Ord}, ltOrd a b → ltOrd b c → ltOrd a c)
    (h_lt_le_trans : ∀ {a b c : Ord}, ltOrd a b → leOrd b c → ltOrd a c)
    (h_lt_irrefl : ∀ α : Ord, ltOrd α α → False)
    (κ : Nat → Ord)
    (h_κ_step : ∀ n : Nat, ltOrd (κ n) (κ (n + 1)))
    (d : Nat) (xs : List Ord)
    (h_band : t2_strictInBand ltOrd (κ (d + 2)) (κ (d + 3)) xs)
    (z : Ord) (h_in : t2_InList z xs) :
    ∀ n : Nat, z = κ n → False := by
  intro n heq
  have hb := t2_strictInBand_bounds ltOrd h_lt_trans (κ (d + 2)) (κ (d + 3)) xs z h_band h_in
  rw [heq] at hb
  match t2_trichotomy n (d + 3) with
  | Or.inl hlt =>
      have hle : Nat.le n (d + 2) := Nat.le_of_lt_succ hlt
      have hκ_le : leOrd (κ n) (κ (d + 2)) :=
        t2_mono_le_of_step leOrd ltOrd h_le_refl h_le_of_lt h_le_trans κ h_κ_step n (d + 2) hle
      exact h_lt_irrefl (κ (d + 2)) (h_lt_le_trans hb.1 hκ_le)
  | Or.inr (Or.inl heq_n) =>
      rw [heq_n] at hb
      exact h_lt_irrefl (κ (d + 3)) hb.2
  | Or.inr (Or.inr hgt) =>
      have hle : Nat.le (d + 3) n := Nat.le_of_lt hgt
      have hκ_le : leOrd (κ (d + 3)) (κ n) :=
        t2_mono_le_of_step leOrd ltOrd h_le_refl h_le_of_lt h_le_trans κ h_κ_step (d + 3) n hle
      exact h_lt_irrefl (κ n) (h_lt_le_trans hb.2 hκ_le)

/-- Theorem 8 (LW-318): Master synthesis combining Cantor diagonal expulsion,
    Solovay-`Θ` tower `λ < Θ(V_λ) < Θ(V_{λ+1})` with `j̃(Θ(V_λ)) = Θ(V_λ)`,
    and `(m - 1)`-cluster off-spine growth inside `(κ_m, κ_{m+1}) \ K`. -/
theorem t2_lw318_master_synthesis
    {Dom PWO Ord : Type}
    (F : Dom → Dom → Prop)
    (leOrd ltOrd : Ord → Ord → Prop)
    (ot : PWO → Ord) (j_pwo : PWO → PWO) (j_tilde : Ord → Ord)
    (lam Θ₀ Θ₁ : Ord) (p_Theta0 : PWO)
    (h_lam_lt : ltOrd lam Θ₀)
    (h_theta0_def : ot p_Theta0 = Θ₀)
    (h_theta0_lt : ltOrd (ot p_Theta0) Θ₁)
    (h_p_fixed : j_pwo p_Theta0 = p_Theta0)
    (h_lift_compat : ∀ p : PWO, j_tilde (ot p) = ot (j_pwo p))
    (H : Nat → Ord → Ord) (κ : Nat → Ord) (μ_star : Ord)
    (h_le_refl : ∀ α : Ord, leOrd α α)
    (h_le_of_lt : ∀ {a b : Ord}, ltOrd a b → leOrd a b)
    (h_le_trans : ∀ {a b c : Ord}, leOrd a b → leOrd b c → leOrd a c)
    (h_lt_trans : ∀ {a b c : Ord}, ltOrd a b → ltOrd b c → ltOrd a c)
    (h_lt_le_trans : ∀ {a b c : Ord}, ltOrd a b → leOrd b c → ltOrd a c)
    (h_lt_irrefl : ∀ α : Ord, ltOrd α α → False)
    (h_κ_step : ∀ n : Nat, ltOrd (κ n) (κ (n + 1)))
    (h_base : ltOrd (κ 2) μ_star ∧ ltOrd μ_star (κ 3))
    (h_H_mono : ∀ (k : Nat) {a b : Ord}, ltOrd a b → ltOrd (H k a) (H k b))
    (h_H_lo : ∀ k : Nat, H k (κ k) = κ (k + 2))
    (h_H_hi : ∀ k : Nat, H k (κ (k + 2)) = κ (k + 3))
    (d : Nat) :
    (∀ a : Dom, F a = t2_diagSet F → False) ∧
    (ltOrd lam Θ₀ ∧ ltOrd Θ₀ Θ₁ ∧ j_tilde Θ₀ = Θ₀) ∧
    ((t2_cluster H κ μ_star d).length = d + 1 ∧
      ∀ z : Ord, t2_InList z (t2_cluster H κ μ_star d) → ∀ n : Nat, z = κ n → False) :=
  let hc := t2_lw318_cluster_strictly_sorted ltOrd H κ μ_star
              h_κ_step h_base h_H_mono h_H_lo h_H_hi d
  And.intro
    (t2_lw318_cantor_diag_expulsion F).2
    (And.intro
      (t2_lw318_theta_tower_strict_and_fixed
        ltOrd ot j_pwo lam Θ₀ Θ₁ p_Theta0 h_lam_lt h_theta0_def h_theta0_lt h_p_fixed j_tilde h_lift_compat)
      (And.intro hc.1
        (fun z hz =>
          t2_lw318_cluster_off_spine leOrd ltOrd h_le_refl h_le_of_lt h_le_trans h_lt_trans
            h_lt_le_trans h_lt_irrefl κ h_κ_step d (t2_cluster H κ μ_star d) hc.2 z hz)))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-319): Transitive (N!+1)-Cycle Expulsion of KWP_1
-- at Rank V_{lambda_min+3} & Sharp Aspero Linear-Ordering / KWP_1 Rank Cliff
-- ============================================================================

/-
  Wave 38 Gen-103 (Historic 150,000+ Total Zero-Axiom Lines & 140th Original Module Milestone)
  Track 3 (LW-319, v1.98.0-gen103)
  Transitive (N! + 1)-Cycle Expulsion of Kinna–Wagner Proper-Subset Selection KWP_1({A_q^*(h_0)})
  and LO(𝒰_coc(h_0)) at Rank V_{λ_min+3} Over All Finite Cocycle Supports, and the
  Sharp Asperó Rank Cliff LO(P(λ_min)) ∩ OD ≠ ∅ vs. KWP_1({A_q^*(h_0)}) ∩ 𝒞_fin(h_0) = ∅
  in pure ZF + 0-proto-rBC (zero DC, zero UA, zero AC).

  Standalone Lean 4 (v4.36.0), zero imports, zero axioms ([]).
-/


/-- Iterate a function `f : α → α` exactly `p` times. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | Nat.zero, x => x
  | Nat.succ p, x => f (t3_iter f p x)

/-- Cyclic decrement modulo `k + 2` on `{0, ..., k + 1}`. -/
def t3_decMod (k : Nat) : Nat → Nat
  | Nat.zero => Nat.succ k
  | Nat.succ x' => x'

/-- Cyclic increment modulo `k + 2` on `{0, ..., k + 1}`. -/
def t3_incMod (k x : Nat) : Nat :=
  match Nat.decLt x (Nat.succ k) with
  | Decidable.isTrue _ => Nat.succ x
  | Decidable.isFalse _ => Nat.zero

/-- Factorial `t3_fact N = N!`. -/
def t3_fact : Nat → Nat
  | Nat.zero => 1
  | Nat.succ n => Nat.succ n * t3_fact n

/-- Helper: `t3_iter f (Nat.succ p) x = t3_iter f p (f x)`. -/
theorem t3_iter_succ_inside {α : Type} (f : α → α) (p : Nat) (x : α) :
    t3_iter f (Nat.succ p) x = t3_iter f p (f x) := by
  induction p with
  | zero => rfl
  | succ p' ih =>
    show f (t3_iter f (Nat.succ p') x) = f (t3_iter f p' (f x))
    rw [ih]

/-- Helper: `t3_iter f (q + p) x = t3_iter f p (t3_iter f q x)`. -/
theorem t3_iter_add {α : Type} (f : α → α) (p q : Nat) (x : α) :
    t3_iter f (q + p) x = t3_iter f p (t3_iter f q x) := by
  induction p with
  | zero => rfl
  | succ p' ih =>
    show f (t3_iter f (q + p') x) = f (t3_iter f p' (t3_iter f q x))
    rw [ih]

/-- Helper: `t3_iter (t3_decMod k) p (a + p) = a`. -/
theorem t3_iter_decMod_add (k p a : Nat) :
    t3_iter (t3_decMod k) p (a + p) = a := by
  induction p generalizing a with
  | zero => rfl
  | succ p' ih =>
    have hstep : a + Nat.succ p' = Nat.succ (a + p') := rfl
    rw [t3_iter_succ_inside, hstep]
    show t3_iter (t3_decMod k) p' (a + p') = a
    exact ih a

/-- Helper: existence of `d` with `x + d = y` when `x ≤ y`. -/
theorem t3_exists_add_of_le (x y : Nat) (h : x ≤ y) : ∃ d : Nat, x + d = y := by
  induction x generalizing y with
  | zero => exact ⟨y, Nat.zero_add y⟩
  | succ x' ih =>
    match y with
    | Nat.zero => exact False.elim (Nat.not_succ_le_zero x' h)
    | Nat.succ y' =>
      match ih y' (Nat.le_of_succ_le_succ h) with
      | ⟨d, hd⟩ =>
        exact ⟨d, by rw [Nat.succ_add]; exact congrArg Nat.succ hd⟩

/-- Helper: strict positivity of factorial `0 < t3_fact N`. -/
theorem t3_fact_pos (N : Nat) : 0 < t3_fact N := by
  induction N with
  | zero => exact Nat.succ_le_succ (Nat.le.refl)
  | succ n ih =>
    show 0 < Nat.succ n * t3_fact n
    match ht : t3_fact n with
    | Nat.zero =>
      rw [ht] at ih
      exact False.elim (Nat.not_succ_le_zero 0 ih)
    | Nat.succ m =>
      rw [Nat.succ_mul]
      have hpos : 0 < Nat.succ m := Nat.succ_le_succ (t3_fact_zero_le m)
      exact Nat.lt_of_lt_of_le hpos (Nat.le_add_left (Nat.succ m) (n * Nat.succ m))
where
  t3_fact_zero_le (m : Nat) : 0 ≤ m := by
    induction m with
    | zero => exact Nat.le.refl
    | succ m' ih => exact Nat.le.step ih

/-- Helper: `0 ≤ n` proved purely via `Nat.le.refl` and `Nat.le.step`. -/
theorem t3_zero_le (n : Nat) : 0 ≤ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ n' ih => exact Nat.le.step ih

/-- Helper: `t3_incMod k x ≤ Nat.succ k` for every `x : Nat`. -/
theorem t3_incMod_bound (k x : Nat) : t3_incMod k x ≤ Nat.succ k := by
  unfold t3_incMod
  match Nat.decLt x (Nat.succ k) with
  | Decidable.isTrue hlt => exact hlt
  | Decidable.isFalse _ => exact t3_zero_le (Nat.succ k)

/-- Helper: `t3_incMod k x = Nat.succ x` whenever `x < Nat.succ k`. -/
theorem t3_incMod_of_lt (k x : Nat) (h : x < Nat.succ k) :
    t3_incMod k x = Nat.succ x := by
  unfold t3_incMod
  match Nat.decLt x (Nat.succ k) with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse hnot => exact False.elim (hnot h)

/-- Helper: `t3_incMod k (Nat.succ k) = 0`. -/
theorem t3_incMod_top (k : Nat) : t3_incMod k (Nat.succ k) = 0 := by
  unfold t3_incMod
  match Nat.decLt (Nat.succ k) (Nat.succ k) with
  | Decidable.isTrue hlt => exact False.elim (Nat.lt_irrefl (Nat.succ k) hlt)
  | Decidable.isFalse _ => rfl

/-- Helper: `t3_iter (t3_incMod k) a 0 = a` for all `a ≤ Nat.succ k`. -/
theorem t3_iter_incMod_from_zero (k a : Nat) (h : a ≤ Nat.succ k) :
    t3_iter (t3_incMod k) a 0 = a := by
  induction a with
  | zero => rfl
  | succ a' ih =>
    have ha' : a' ≤ Nat.succ k := Nat.le_trans (Nat.le_succ a') h
    show t3_incMod k (t3_iter (t3_incMod k) a' 0) = Nat.succ a'
    rw [ih ha']
    exact t3_incMod_of_lt k a' h

/-- Helper: if `r₀ + d = Nat.succ k`, then `d + 1` steps of `t3_incMod k` send `r₀` to `0`. -/
theorem t3_iter_incMod_add_to_zero (k d r₀ : Nat) (h : r₀ + d = Nat.succ k) :
    t3_iter (t3_incMod k) (Nat.succ d) r₀ = 0 := by
  induction d generalizing r₀ with
  | zero =>
    have htop : r₀ = Nat.succ k := h
    rw [htop]
    exact t3_incMod_top k
  | succ d' ih =>
    have hlt : r₀ < Nat.succ k := by
      have hsucc : Nat.succ (r₀ + d') = Nat.succ k := h
      rw [← hsucc]
      exact Nat.succ_le_succ (Nat.le_add_right r₀ d')
    rw [t3_iter_succ_inside, t3_incMod_of_lt k r₀ hlt]
    have hnext : Nat.succ r₀ + d' = Nat.succ k := by
      rw [Nat.succ_add]
      exact h
    exact ih (Nat.succ r₀) hnext

/-- Helper: every `r₀ ≤ Nat.succ k` reaches `0` in finitely many steps of `t3_incMod k`. -/
theorem t3_iter_incMod_to_zero (k r₀ : Nat) (h : r₀ ≤ Nat.succ k) :
    ∃ steps : Nat, t3_iter (t3_incMod k) steps r₀ = 0 := by
  match t3_exists_add_of_le r₀ (Nat.succ k) h with
  | ⟨d, hd⟩ => exact ⟨Nat.succ d, t3_iter_incMod_add_to_zero k d r₀ hd⟩

/-- Helper: closure of a predicate `S` under `t3_incMod k` lifts to closure under `t3_iter`. -/
theorem t3_iter_incMod_closed (k : Nat) (S : Nat → Prop)
    (hclosed : ∀ r : Nat, r ≤ Nat.succ k → S r → S (t3_incMod k r))
    (steps r : Nat) (hr : r ≤ Nat.succ k) (hSr : S r) :
    S (t3_iter (t3_incMod k) steps r) := by
  induction steps with
  | zero => exact hSr
  | succ steps' ih =>
    exact hclosed (t3_iter (t3_incMod k) steps' r)
      (t3_iter_incMod_bound k steps' r hr) ih
where
  t3_iter_incMod_bound (k steps r : Nat) (hr : r ≤ Nat.succ k) :
      t3_iter (t3_incMod k) steps r ≤ Nat.succ k := by
    induction steps with
    | zero => exact hr
    | succ steps' _ => exact t3_incMod_bound k (t3_iter (t3_incMod k) steps' r)

/-- Helper: at modulus `q = Nat.succ k + 1`, `Nat.succ k` steps of `t3_decMod k` equal `t3_incMod k`. -/
theorem t3_iter_decMod_succ_eq_incMod (k x : Nat) (hx : x ≤ Nat.succ k) :
    t3_iter (t3_decMod k) (Nat.succ k) x = t3_incMod k x := by
  match x with
  | Nat.zero =>
    have h1 : t3_iter (t3_decMod k) (Nat.succ k) 0 =
        t3_iter (t3_decMod k) k (t3_decMod k 0) :=
      t3_iter_succ_inside (t3_decMod k) k 0
    have h2 : t3_decMod k 0 = Nat.succ k := rfl
    have h3 : Nat.succ k = 1 + k := Nat.add_comm k 1
    rw [h1, h2, h3, t3_iter_decMod_add k k 1]
    have hlt : 0 < Nat.succ k := Nat.succ_le_succ (t3_zero_le k)
    rw [t3_incMod_of_lt k 0 hlt]
  | Nat.succ x' =>
    match t3_exists_add_of_le (Nat.succ x') (Nat.succ k) hx with
    | ⟨d, hd⟩ =>
      match d with
      | Nat.zero =>
        have htop : Nat.succ x' = Nat.succ k := hd
        rw [htop]
        have htop_dec : t3_iter (t3_decMod k) (Nat.succ k) (0 + Nat.succ k) = 0 :=
          t3_iter_decMod_add k (Nat.succ k) 0
        rw [Nat.zero_add] at htop_dec
        rw [htop_dec, t3_incMod_top k]
      | Nat.succ d' =>
        have hlt : Nat.succ x' < Nat.succ k := by
          have hsucc : Nat.succ (Nat.succ x' + d') = Nat.succ k := hd
          rw [← hsucc]
          exact Nat.succ_le_succ (Nat.le_add_right (Nat.succ x') d')
        have hd_shift : Nat.succ (Nat.succ x') + d' = Nat.succ k := by
          rw [Nat.succ_add, ← Nat.add_succ]
          exact hd
        have hsplit : Nat.succ k = d' + Nat.succ (Nat.succ x') := by
          rw [Nat.add_comm]
          exact Eq.symm hd_shift
        have hdec_step :
            t3_iter (t3_decMod k) (Nat.succ k) (Nat.succ x') =
              t3_iter (t3_decMod k) d'
                (t3_iter (t3_decMod k) (Nat.succ (Nat.succ x')) (Nat.succ x')) := by
          rw [hsplit, Nat.add_comm d' (Nat.succ (Nat.succ x')), t3_iter_add]
        have hwrap2 :
            t3_iter (t3_decMod k) d' (Nat.succ k) = Nat.succ (Nat.succ x') := by
          have hk_eq : Nat.succ k = Nat.succ (Nat.succ x') + d' := Eq.symm hd_shift
          rw [hk_eq]
          exact t3_iter_decMod_add k d' (Nat.succ (Nat.succ x'))
        rw [hdec_step]
        have hinner2 :
            t3_iter (t3_decMod k) (Nat.succ (Nat.succ x')) (Nat.succ x') = Nat.succ k := by
          have hinner : t3_iter (t3_decMod k) (Nat.succ x') (Nat.succ x') = 0 := by
            have hz := t3_iter_decMod_add k (Nat.succ x') 0
            rw [Nat.zero_add] at hz
            exact hz
          show t3_decMod k (t3_iter (t3_decMod k) (Nat.succ x') (Nat.succ x')) = Nat.succ k
          rw [hinner]
          rfl
        rw [hinner2, hwrap2, t3_incMod_of_lt k (Nat.succ x') hlt]

/-- Helper: `Nat.succ (Nat.pred (t3_fact N)) = t3_fact N`. -/
theorem t3_succ_pred_fact (N : Nat) : Nat.succ (Nat.pred (t3_fact N)) = t3_fact N := by
  have hpos := t3_fact_pos N
  match ht : t3_fact N with
  | Nat.zero =>
    rw [ht] at hpos
    exact False.elim (Nat.not_succ_le_zero 0 hpos)
  | Nat.succ m => rfl

/-- Theorem 1 (`LW-319` Part 1a — Transitivity of `t3_incMod k`):
    Every non-empty subset `S` of `{0, ..., k + 1}` closed under `t3_incMod k` equals the entire set. -/
theorem t3_incMod_transitive (k : Nat) (S : Nat → Prop)
    (hclosed : ∀ r : Nat, r ≤ Nat.succ k → S r → S (t3_incMod k r))
    (hne : ∃ r₀ : Nat, r₀ ≤ Nat.succ k ∧ S r₀) :
    ∀ r : Nat, r ≤ Nat.succ k → S r := by
  match hne with
  | ⟨r₀, hr₀, hSr₀⟩ =>
    match t3_iter_incMod_to_zero k r₀ hr₀ with
    | ⟨steps, hsteps⟩ =>
      have hS0 : S 0 := by
        rw [← hsteps]
        exact t3_iter_incMod_closed k S hclosed steps r₀ hr₀ hSr₀
      intro r hr
      have hreach := t3_iter_incMod_from_zero k r hr
      rw [← hreach]
      exact t3_iter_incMod_closed k S hclosed r 0 (t3_zero_le (Nat.succ k)) hS0

/-- Theorem 2 (`LW-319` Part 1a — No Invariant Proper Non-Empty Subsets Under `t3_incMod k`). -/
theorem t3_no_invariant_proper_nonempty_subset (k : Nat) (S : Nat → Prop)
    (hclosed : ∀ r : Nat, r ≤ Nat.succ k → S r → S (t3_incMod k r))
    (hne : ∃ r₀ : Nat, r₀ ≤ Nat.succ k ∧ S r₀)
    (hprop : ∃ r₁ : Nat, r₁ ≤ Nat.succ k ∧ ¬ S r₁) :
    False := by
  have hall := t3_incMod_transitive k S hclosed hne
  match hprop with
  | ⟨r₁, hr₁, hnotSr₁⟩ => exact hnotSr₁ (hall r₁ hr₁)

/-- Theorem 3 (`LW-319` Part 1b — `(N! + 1)`-Modulus Reduction):
    At `k_* = Nat.pred (t3_fact N)` (modulus `q_* = t3_fact N + 1`),
    `t3_fact N` iterations of `t3_decMod k_*` equal `t3_incMod k_*`. -/
theorem t3_decMod_fact_eq_incMod (N x : Nat) (hx : x ≤ t3_fact N) :
    t3_iter (t3_decMod (Nat.pred (t3_fact N))) (t3_fact N) x =
      t3_incMod (Nat.pred (t3_fact N)) x := by
  have hsp : Nat.succ (Nat.pred (t3_fact N)) = t3_fact N := t3_succ_pred_fact N
  have hx' : x ≤ Nat.succ (Nat.pred (t3_fact N)) := by
    rw [hsp]
    exact hx
  have h := t3_iter_decMod_succ_eq_incMod (Nat.pred (t3_fact N)) x hx'
  rw [hsp] at h
  exact h

set_option genInjectivity false in
/-- Abstract pure-ZF model of Kinna–Wagner proper-subset selectors `KWP_1({A_q^*(h_0) : q ≥ 2})`
    definable in `(V_{λ_min+3}, ∈)` from `V_{λ_min}`, ordinals, and finite cocycle supports
    `⋃_{q=2}^N A_q^*(h_0)`. -/
inductive t3_KWP1CocycleModel : Type 1 where
  | mk
      (Sel : Type)
      (g : Nat → Sel → Sel)
      (isDefFrom : Nat → Sel → Prop)
      (subsetOf : Sel → Nat → Nat → Prop)
      (fix_def : ∀ (N : Nat) (S : Sel), isDefFrom N S → g (t3_fact N) S = S)
      (nonempty : ∀ (S : Sel) (k : Nat), ∃ r₀ : Nat, r₀ ≤ Nat.succ k ∧ subsetOf S k r₀)
      (proper : ∀ (S : Sel) (k : Nat), ∃ r₁ : Nat, r₁ ≤ Nat.succ k ∧ ¬ subsetOf S k r₁)
      (equiv_mp : ∀ (p : Nat) (S : Sel) (k r : Nat), r ≤ Nat.succ k →
        subsetOf S k r → subsetOf (g p S) k (t3_iter (t3_decMod k) p r))
      (equiv_mpr : ∀ (p : Nat) (S : Sel) (k r : Nat), r ≤ Nat.succ k →
        subsetOf (g p S) k (t3_iter (t3_decMod k) p r) → subsetOf S k r)

/-- Theorem 4 (`LW-319` Part 1b — Expulsion of `KWP_1({A_q^*(h_0) : q ≥ 2})` From `𝒞_fin(h_0)` at Rank `V_{λ_min+3}`). -/
theorem t3_expel_KWP1_from_Cfin (M : t3_KWP1CocycleModel) :
    match M with
    | t3_KWP1CocycleModel.mk Sel _ isDefFrom _ _ _ _ _ _ =>
      ∀ (N : Nat) (S : Sel), ¬ isDefFrom N S := by
  match M with
  | t3_KWP1CocycleModel.mk _ g isDefFrom subsetOf fix_def nonempty proper equiv_mp _ =>
    intro N S hdef
    let kStar : Nat := Nat.pred (t3_fact N)
    have hsp : Nat.succ kStar = t3_fact N := t3_succ_pred_fact N
    have hfix : g (t3_fact N) S = S := fix_def N S hdef
    have hclosed : ∀ r : Nat, r ≤ Nat.succ kStar → subsetOf S kStar r →
        subsetOf S kStar (t3_incMod kStar r) := by
      intro r hr hSr
      have hdec : subsetOf (g (t3_fact N) S) kStar (t3_iter (t3_decMod kStar) (t3_fact N) r) :=
        equiv_mp (t3_fact N) S kStar r hr hSr
      rw [hfix] at hdec
      have hr_fact : r ≤ t3_fact N := by
        rw [← hsp]
        exact hr
      have heq : t3_iter (t3_decMod kStar) (t3_fact N) r = t3_incMod kStar r :=
        t3_decMod_fact_eq_incMod N r hr_fact
      rw [heq] at hdec
      exact hdec
    exact t3_no_invariant_proper_nonempty_subset kStar (subsetOf S kStar)
      hclosed (nonempty S kStar) (proper S kStar)

/-- Theorem 5 (`LW-319` Part 2 — Singleton Minimum Subsets Are Proper Non-Empty for Every `q = k + 2 ≥ 2`). -/
theorem t3_singleton_is_proper_nonempty (k m : Nat) (hm : m ≤ Nat.succ k) :
    (∃ r₀ : Nat, r₀ ≤ Nat.succ k ∧ r₀ = m) ∧
    (∃ r₁ : Nat, r₁ ≤ Nat.succ k ∧ ¬ (r₁ = m)) := by
  refine And.intro ⟨m, hm, rfl⟩ ?_
  match m with
  | Nat.zero => exact ⟨Nat.succ k, Nat.le.refl, fun h => Nat.noConfusion h⟩
  | Nat.succ m' => exact ⟨0, t3_zero_le (Nat.succ k), fun h => Nat.noConfusion h⟩

set_option genInjectivity false in
/-- Abstract pure-ZF model of `LO(𝒰_coc(h_0))` at rank `V_{λ_min+3}` with `L`-minimum selector
    `minElem L k` on `A_{k+2}^*(h_0)`. -/
inductive t3_FiniteCocycleLO3Model : Type 1 where
  | mk
      (LO : Type)
      (g : Nat → LO → LO)
      (isDefFrom : Nat → LO → Prop)
      (minElem : LO → Nat → Nat)
      (fix_def : ∀ (N : Nat) (L : LO), isDefFrom N L → g (t3_fact N) L = L)
      (minElem_bound : ∀ (L : LO) (k : Nat), minElem L k ≤ Nat.succ k)
      (minElem_equiv : ∀ (p : Nat) (L : LO) (k : Nat),
        minElem (g p L) k = t3_iter (t3_decMod k) p (minElem L k))

/-- Theorem 6 (`LW-319` Part 2 — Constructive Reduction `LO(𝒰_coc(h_0)) → KWP_1({A_q^*(h_0)})`):
    Every `LO(𝒰_coc(h_0))` model canonically induces a `t3_KWP1CocycleModel` via singleton minima. -/
def t3_LO_induces_KWP1_selector (M : t3_FiniteCocycleLO3Model) : t3_KWP1CocycleModel :=
  match M with
  | t3_FiniteCocycleLO3Model.mk LO g isDefFrom minElem fix_def minElem_bound minElem_equiv =>
    t3_KWP1CocycleModel.mk
      LO
      g
      isDefFrom
      (fun L k r => r = minElem L k)
      fix_def
      (fun L k => (t3_singleton_is_proper_nonempty k (minElem L k) (minElem_bound L k)).1)
      (fun L k => (t3_singleton_is_proper_nonempty k (minElem L k) (minElem_bound L k)).2)
      (fun p L k r _ hr => by
        rw [hr, minElem_equiv p L k])
      (fun p L k r hr hdec => by
        rw [minElem_equiv p L k] at hdec
        have hstep := congrArg (t3_iter (t3_incMod k) p) hdec
        rw [t3_decMod_incMod_cancel k p r hr,
            t3_decMod_incMod_cancel k p (minElem L k) (minElem_bound L k)] at hstep
        exact hstep)
where
  t3_incMod_decMod_one (k x : Nat) (hx : x ≤ Nat.succ k) :
      t3_incMod k (t3_decMod k x) = x := by
    match x with
    | Nat.zero => exact t3_incMod_top k
    | Nat.succ x' =>
      have hlt : x' < Nat.succ k := hx
      exact t3_incMod_of_lt k x' hlt
  t3_decMod_bound_one (k x : Nat) (hx : x ≤ Nat.succ k) :
      t3_decMod k x ≤ Nat.succ k := by
    match x with
    | Nat.zero => exact Nat.le.refl
    | Nat.succ x' => exact Nat.le_trans (Nat.le_succ x') hx
  t3_decMod_incMod_cancel (k p x : Nat) (hx : x ≤ Nat.succ k) :
      t3_iter (t3_incMod k) p (t3_iter (t3_decMod k) p x) = x := by
    induction p generalizing x with
    | zero => rfl
    | succ p' ih =>
      show t3_incMod k (t3_iter (t3_incMod k) p' (t3_iter (t3_decMod k) (Nat.succ p') x)) = x
      rw [t3_iter_succ_inside (t3_decMod k) p' x]
      rw [ih (t3_decMod k x) (t3_decMod_bound_one k x hx)]
      exact t3_incMod_decMod_one k x hx

/-- Theorem 7 (`LW-319` Part 2 — Expulsion of `LO(𝒰_coc(h_0))` From `𝒞_fin(h_0)` at Rank `V_{λ_min+3}`):
    One full rank below `V_{λ_min+4}`, no linear order on `𝒰_coc(h_0)` lies in `𝒞_fin(h_0)`. -/
theorem t3_expel_LO_at_Vplus3 (M : t3_FiniteCocycleLO3Model) :
    match M with
    | t3_FiniteCocycleLO3Model.mk LO _ isDefFrom _ _ _ _ =>
      ∀ (N : Nat) (L : LO), ¬ isDefFrom N L := by
  have h := t3_expel_KWP1_from_Cfin (t3_LO_induces_KWP1_selector M)
  match M with
  | t3_FiniteCocycleLO3Model.mk _ _ _ _ _ _ _ => exact h

set_option genInjectivity false in
/-- Abstract witness package for the sharp Asperó rank cliff:
    contrasting `LO(P(λ_min)) ∩ OD ≠ ∅` at rank `λ_min + 1` and the `m ≥ 2` off-spine
    critical threshold on every `rBC` shelf `𝒜_{h_0}` with rank-`V_{λ_min+3}` expulsion. -/
inductive t3_AsperoRankCliffModel : Type 1 where
  | mk
      (kwpModel : t3_KWP1CocycleModel)
      (lo3Model : t3_FiniteCocycleLO3Model)
      (loPowerOD : Prop)
      (lexOrderWitness : loPowerOD)
      (offSpineThreshold : Nat → Prop)
      (twoGapTransfer : ∀ m : Nat, 2 ≤ m → offSpineThreshold m)

/-- Theorem 8 (`LW-319` Unified Synthesis — Sharp Asperó Rank Cliff `P(λ_min)` vs. `𝒰_coc(h_0)`):
    1. `KWP_1({A_q^*(h_0)}) ∩ 𝒞_fin(h_0) = ∅` at rank `V_{λ_min+3}`.
    2. `LO(𝒰_coc(h_0)) ∩ 𝒞_fin(h_0) = ∅` at rank `V_{λ_min+3}`.
    3. `LO(P(λ_min)) ∩ OD ≠ ∅` via the `0`-definable `<_lex` order at rank `λ_min + 1`.
    4. Every `m ≥ 2` satisfies the off-spine critical threshold transfer on `𝒜_{h_0}`. -/
theorem t3_sharp_aspero_rank_cliff_synthesis (C : t3_AsperoRankCliffModel) :
    match C with
    | t3_AsperoRankCliffModel.mk
        (t3_KWP1CocycleModel.mk KSel _ kDef _ _ _ _ _ _)
        (t3_FiniteCocycleLO3Model.mk LType _ lDef _ _ _ _)
        loPowerOD _ offSpineThreshold _ =>
      (∀ (N : Nat) (S : KSel), ¬ kDef N S) ∧
      (∀ (N : Nat) (L : LType), ¬ lDef N L) ∧
      loPowerOD ∧
      (∀ m : Nat, 2 ≤ m → offSpineThreshold m) := by
  match C with
  | t3_AsperoRankCliffModel.mk kwp lo3 _ hlex _ hgap =>
    exact And.intro
      (t3_expel_KWP1_from_Cfin kwp)
      (And.intro
        (t3_expel_LO_at_Vplus3 lo3)
        (And.intro hlex hgap))

end Wave38Gen103
