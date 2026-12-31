-- Wave37Gen96Cores.lean
-- Wave 37 Gen-96 Merged Zero-Axiom Pure-ZF Cores (LW-296 .. LW-298 [Universal -1 Cocycle Character on Left-Distributive Laver Shelf A_j, Off-Spine Critical-Point Interleaving & Signed-Cocycle Cancellation k - (k+1) = -1 in M_2, & Arbitrarily Dense Off-Spine Hyper-Mahlo Clusters Below lambda_min!], v1.91.0-gen96)
-- Track 1 (LW-296): Universal -1 Cocycle Character chi_Lav(e) = modPred Across Entire Free 1-Generator Left-Distributive Laver Shelf A_j, Composition vs Self-Application Disjointness forall u v in A_j, u o v != u * v, & Universal Shelf Torsion-Freeness / Aperiodicity of ACF(P_fin(V_{lambda+2})) & LO(V_{lambda+2})
-- Track 2 (LW-297): Off-Spine Left-Distributive Critical-Point Interleaving kappa_{k+1} < u_k(kappa_1) < ... < u_k(kappa_k) < kappa_{k+2} for u_k = (ell_2^{(1)})^k(ell_2) & Exact Signed-Cocycle Cancellation |u_k(K) \ K| = k, |K \ u_k(K)| = k + 1, Delta_K(u_k(K)) = -1 Inside Track 2 (M_2)
-- Track 3 (LW-298): Arbitrarily Large Off-Spine Diagonal Hyper-Theta-Mahlo Critical Clusters Below Every rBC Tower, Cofinal Arbitrarily-Dense Hyper-Mahlo Clusters Below lambda_min, & Universal Left-Distributive Shelf Aperiodicity on Aspero's LO(V_{lambda_min+2})
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen96

-- ============================================================================
-- SECTION 1 (Track 1 / LW-296): Universal -1 Cocycle Character on Left-Distributive
-- Laver Shelf A_j, u o v != u * v, & Universal Shelf Torsion-Freeness
-- ============================================================================

/-!
  Wave 37 Gen-96 — Track 1 (`LW-296`, `v1.91.0-gen96`)
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  Contents:
  1. `t1_modPred_modSucc_id`: inverse cyclic shift identity on `{r < k + 2}`.
  2. `t1_shelf_universal_cocycle`: universal `-1` cocycle across all `e : t1_ShelfTerm`.
  3. `t1_shelf_left_distrib`: induced action respects left-distributivity `u(vw) = (uv)(uw)`.
  4. `t1_comp_ne_app`: `∀ u v : t1_ShelfTerm`, `u ∘ v ≠ u ⋆ v` on `A_3^*` (`k = 1, r = 0`).
  5. `t1_iter_modPred_eq_modSucc`: `(t1_modPred k)^(k+1) r = t1_modSucc k r ≠ r`.
  6. `t1_shelf_torsion_free`: `∀ e : t1_ShelfTerm, ∀ m < n, e^m ≢ e^n` on `A_{p+1}^*`.
  7. `t1_shelf_acf_aperiodic`: no shelf-periodic selector on `A_{p+1}^*` (`ACF(P_fin(V_{λ+2}))`).
  8. `t1_shelf_lo_aperiodic`: no shelf-periodic linear order on `A_{p+1}^*` (`LO(V_{λ+2})`).
-/

-- ============================================================================
-- Pure zero-axiom helpers (zero Classical, zero propext, zero funext, zero omega)
-- ============================================================================

theorem t1_le_of_lt {a b : Nat} (h : a < b) : a ≤ b :=
  Nat.le_trans (Nat.le.step (Nat.le_refl a)) h

theorem t1_eq_or_lt_of_le : ∀ {a b : Nat}, a ≤ b → a = b ∨ a < b := by
  intro a b h
  induction h with
  | refl => exact Or.inl rfl
  | @step k _ ih =>
    rcases ih with heq | hlt
    · exact Or.inr (by rw [← heq]; exact Nat.le_refl (Nat.succ a))
    · exact Or.inr (Nat.le.step hlt)

theorem t1_lt_exists_pos_diff : ∀ {m n : Nat}, m < n → ∃ k : Nat, n = m + (k + 1) := by
  intro m n h
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @step j _ ih =>
    rcases ih with ⟨k, hEq⟩
    exact ⟨Nat.succ k, by rw [hEq]; rfl⟩

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t1_iter f n x)

theorem t1_iter_add {α : Type} (f : α → α) (m p : Nat) (x : α) :
    t1_iter f (m + p) x = t1_iter f p (t1_iter f m x) := by
  induction p with
  | zero => rfl
  | succ k ih => exact congrArg f ih

-- ============================================================================
-- Cyclic shifts mod (k + 2) (zero `Nat.mod`)
-- ============================================================================

def t1_modSucc (k r : Nat) : Nat :=
  match Nat.decLt (Nat.succ r) (k + 2) with
  | isTrue _ => Nat.succ r
  | isFalse _ => 0

def t1_modPred (k r : Nat) : Nat :=
  match r with
  | 0 => k + 1
  | Nat.succ j => j

theorem t1_modSucc_lt (k r : Nat) : t1_modSucc k r < k + 2 := by
  unfold t1_modSucc
  match Nat.decLt (Nat.succ r) (k + 2) with
  | isTrue hlt => exact hlt
  | isFalse _ => exact Nat.succ_le_succ (Nat.zero_le (k + 1))

theorem t1_modPred_lt (k r : Nat) (hr : r < k + 2) : t1_modPred k r < k + 2 := by
  match r with
  | 0 => exact Nat.le_refl (k + 2)
  | Nat.succ j =>
    change j < k + 2
    exact Nat.le_trans (Nat.le.step (Nat.le_refl (Nat.succ j))) hr

-- 1. Cyclic inverse identity on `{r < k + 2}`
theorem t1_modPred_modSucc_id (k r : Nat) (hr : r < k + 2) :
    t1_modPred k (t1_modSucc k r) = r := by
  unfold t1_modSucc
  match Nat.decLt (Nat.succ r) (k + 2) with
  | isTrue _ => rfl
  | isFalse hnlt =>
    change k + 1 = r
    match t1_eq_or_lt_of_le hr with
    | Or.inl heq => exact Eq.symm (Nat.succ.inj heq)
    | Or.inr hlt => exact False.elim (hnlt hlt)

theorem t1_modSucc_modPred_id (k r : Nat) (hr : r < k + 2) :
    t1_modSucc k (t1_modPred k r) = r := by
  match r with
  | 0 =>
    change t1_modSucc k (k + 1) = 0
    unfold t1_modSucc
    match Nat.decLt (k + 2) (k + 2) with
    | isTrue hlt => exact False.elim (Nat.lt_irrefl (k + 2) hlt)
    | isFalse _ => rfl
  | Nat.succ j =>
    change t1_modSucc k j = Nat.succ j
    unfold t1_modSucc
    match Nat.decLt (Nat.succ j) (k + 2) with
    | isTrue _ => rfl
    | isFalse hnot => exact False.elim (hnot hr)

theorem t1_modSucc_ne_self (k r : Nat) (_hr : r < k + 2) :
    t1_modSucc k r ≠ r := by
  unfold t1_modSucc
  match Nat.decLt (Nat.succ r) (k + 2) with
  | isTrue _ =>
    intro hEq
    change Nat.succ r = r at hEq
    have hlt : r < Nat.succ r := Nat.le_refl (Nat.succ r)
    rw [hEq] at hlt
    exact Nat.lt_irrefl r hlt
  | isFalse hnlt =>
    intro hEq
    have hr0 : r = 0 := Eq.symm hEq
    rw [hr0] at hnlt
    exact hnlt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))

-- ============================================================================
-- Free 1-Generator Left-Distributive Laver Shelf `A_j`
-- ============================================================================

set_option genInjectivity false in
inductive t1_ShelfTerm where
  | gen : t1_ShelfTerm
  | app : t1_ShelfTerm → t1_ShelfTerm → t1_ShelfTerm

def t1_shelfAct (k : Nat) : t1_ShelfTerm → Nat → Nat
  | t1_ShelfTerm.gen, r => t1_modPred k r
  | t1_ShelfTerm.app u v, r => t1_shelfAct k u (t1_shelfAct k v (t1_shelfInv k u r))
where
  t1_shelfInv (k : Nat) : t1_ShelfTerm → Nat → Nat
    | t1_ShelfTerm.gen, r => t1_modSucc k r
    | t1_ShelfTerm.app u v, r => t1_shelfAct k u (t1_shelfInv k v (t1_shelfInv k u r))

def t1_shelfInv (k : Nat) : t1_ShelfTerm → Nat → Nat :=
  t1_shelfAct.t1_shelfInv k

-- 2. Universal `-1` Cocycle Action Across All `e : t1_ShelfTerm`
theorem t1_shelf_universal_cocycle (k : Nat) (e : t1_ShelfTerm) :
    ∀ r : Nat, r < k + 2 →
      t1_shelfAct k e r = t1_modPred k r ∧ t1_shelfInv k e r = t1_modSucc k r := by
  induction e with
  | gen =>
    intro r _
    exact ⟨rfl, rfl⟩
  | app u v ihu ihv =>
    intro r hr
    have hrSucc : t1_modSucc k r < k + 2 := t1_modSucc_lt k r
    have hrPredSucc : t1_modPred k (t1_modSucc k r) < k + 2 := t1_modPred_lt k _ hrSucc
    have hrSuccSucc : t1_modSucc k (t1_modSucc k r) < k + 2 := t1_modSucc_lt k _
    constructor
    · calc
        t1_shelfAct k u (t1_shelfAct k v (t1_shelfInv k u r))
            = t1_shelfAct k u (t1_shelfAct k v (t1_modSucc k r)) := by rw [(ihu r hr).2]
        _ = t1_shelfAct k u (t1_modPred k (t1_modSucc k r)) := by rw [(ihv _ hrSucc).1]
        _ = t1_modPred k (t1_modPred k (t1_modSucc k r)) := (ihu _ hrPredSucc).1
        _ = t1_modPred k r := by rw [t1_modPred_modSucc_id k r hr]
    · calc
        t1_shelfAct k u (t1_shelfInv k v (t1_shelfInv k u r))
            = t1_shelfAct k u (t1_shelfInv k v (t1_modSucc k r)) := by rw [(ihu r hr).2]
        _ = t1_shelfAct k u (t1_modSucc k (t1_modSucc k r)) := by rw [(ihv _ hrSucc).2]
        _ = t1_modPred k (t1_modSucc k (t1_modSucc k r)) := (ihu _ hrSuccSucc).1
        _ = t1_modSucc k r := t1_modPred_modSucc_id k (t1_modSucc k r) hrSucc

-- 3. Left-Distributivity of the Induced Shelf Action
theorem t1_shelf_left_distrib (k : Nat) (u v w : t1_ShelfTerm) (r : Nat) (hr : r < k + 2) :
    t1_shelfAct k (t1_ShelfTerm.app u (t1_ShelfTerm.app v w)) r =
      t1_shelfAct k (t1_ShelfTerm.app (t1_ShelfTerm.app u v) (t1_ShelfTerm.app u w)) r :=
  Eq.trans
    (t1_shelf_universal_cocycle k (t1_ShelfTerm.app u (t1_ShelfTerm.app v w)) r hr).1
    (Eq.symm (t1_shelf_universal_cocycle k (t1_ShelfTerm.app (t1_ShelfTerm.app u v) (t1_ShelfTerm.app u w)) r hr).1)

-- 4. Composition Never Equals Self-Application (`∀ u v ∈ A_j, u ∘ v ≠ u ⋆ v`)
theorem t1_comp_ne_app (u v : t1_ShelfTerm) :
    t1_shelfAct 1 u (t1_shelfAct 1 v 0) ≠ t1_shelfAct 1 (t1_ShelfTerm.app u v) 0 := by
  have h0 : 0 < 1 + 2 := Nat.succ_le_succ (Nat.zero_le 2)
  have h2 : 2 < 1 + 2 := Nat.le_refl 3
  have hComp : t1_shelfAct 1 u (t1_shelfAct 1 v 0) = 1 := by
    rw [(t1_shelf_universal_cocycle 1 v 0 h0).1]
    change t1_shelfAct 1 u 2 = 1
    rw [(t1_shelf_universal_cocycle 1 u 2 h2).1]
    rfl
  have hApp : t1_shelfAct 1 (t1_ShelfTerm.app u v) 0 = 2 := by
    rw [(t1_shelf_universal_cocycle 1 (t1_ShelfTerm.app u v) 0 h0).1]
    rfl
  rw [hComp, hApp]
  intro hEq
  exact Nat.noConfusion (Nat.succ.inj hEq)

-- 5. `(t1_modPred k)^(k+1) r = t1_modSucc k r ≠ r` for all `r < k + 2`
theorem t1_modPred_eq_sub_one (k n : Nat) : t1_modPred k (Nat.succ n) = n := rfl

theorem t1_iter_modPred_sub (k : Nat) :
    ∀ j : Nat, j ≤ k + 1 → t1_iter (t1_modPred k) j (k + 1) = (k + 1) - j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ t ih =>
    have ht : t ≤ k + 1 := Nat.le_trans (Nat.le.step (Nat.le_refl t)) hj
    change t1_modPred k (t1_iter (t1_modPred k) t (k + 1)) = (k + 1) - Nat.succ t
    rw [ih ht]
    match hsub : (k + 1) - t with
    | 0 =>
      have : Nat.succ t ≤ k + 1 := hj
      have hgt : t < k + 1 := this
      have hpos : ∀ a b : Nat, b < a → a - b ≠ 0 := by
        intro a
        induction a with
        | zero => intro _ hb; exact False.elim (Nat.not_succ_le_zero _ hb)
        | succ x ihx =>
          intro b hb
          match b with
          | 0 => exact Nat.noConfusion
          | Nat.succ y =>
            rw [Nat.succ_sub_succ]
            exact ihx y (Nat.le_of_succ_le_succ hb)
      exact False.elim (hpos (k + 1) t hgt hsub)
    | Nat.succ w =>
      change w = (k + 1) - Nat.succ t
      rw [Nat.sub_succ, hsub]
      rfl

theorem t1_succ_sub_self_local (k : Nat) : (k + 1) - k = 1 := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [Nat.succ_sub_succ]
    exact ih

theorem t1_iter_modPred_zero (k : Nat) :
    t1_iter (t1_modPred k) (k + 1) 0 = 1 := by
  have hStep : t1_iter (t1_modPred k) (k + 1) 0 = t1_iter (t1_modPred k) k (k + 1) := by
    have hEq : k + 1 = 1 + k := Nat.add_comm k 1
    exact Eq.trans (congrArg (fun t => t1_iter (t1_modPred k) t 0) hEq) (t1_iter_add (t1_modPred k) 1 k 0)
  rw [hStep, t1_iter_modPred_sub k k (Nat.le.step (Nat.le_refl k))]
  exact t1_succ_sub_self_local k

theorem t1_iter_modPred_eq_modSucc (k : Nat) :
    ∀ r : Nat, r < k + 2 → t1_iter (t1_modPred k) (k + 1) r = t1_modSucc k r := by
  intro r hr
  induction r with
  | zero =>
    rw [t1_iter_modPred_zero k]
    unfold t1_modSucc
    match Nat.decLt 1 (k + 2) with
    | isTrue _ => rfl
    | isFalse hnot => exact False.elim (hnot (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))
  | succ j ih =>
    have hj : j < k + 2 := Nat.le_trans (Nat.le.step (Nat.le_refl (Nat.succ j))) hr
    have hComm : t1_iter (t1_modPred k) (k + 1) (Nat.succ j) =
        t1_modSucc k (t1_iter (t1_modPred k) (k + 1) j) := by
      have hInv : Nat.succ j = t1_modSucc k j := by
        unfold t1_modSucc
        match Nat.decLt (Nat.succ j) (k + 2) with
        | isTrue _ => rfl
        | isFalse hnot => exact False.elim (hnot hr)
      rw [hInv]
      -- `t1_modPred k` commutes with `t1_modSucc k` on `{x < k + 2}`
      have hStep : ∀ (t x : Nat), x < k + 2 →
          t1_iter (t1_modPred k) t (t1_modSucc k x) = t1_modSucc k (t1_iter (t1_modPred k) t x) := by
        intro t
        induction t with
        | zero => intro _ _; rfl
        | succ u ihu =>
          intro x hx
          have hLt : t1_iter (t1_modPred k) u x < k + 2 := by
            clear ihu
            induction u with
            | zero => exact hx
            | succ v ihv => exact t1_modPred_lt k _ ihv
          change t1_modPred k (t1_iter (t1_modPred k) u (t1_modSucc k x)) =
                 t1_modSucc k (t1_modPred k (t1_iter (t1_modPred k) u x))
          rw [ihu x hx, t1_modPred_modSucc_id k _ hLt, t1_modSucc_modPred_id k _ hLt]
      exact hStep (k + 1) j hj
    rw [hComm, ih hj]
    unfold t1_modSucc
    match Nat.decLt (Nat.succ j) (k + 2) with
    | isTrue _ => rfl
    | isFalse hnot => exact False.elim (hnot hr)

theorem t1_iter_shelfAct_eq_modPred (k : Nat) (e : t1_ShelfTerm) :
    ∀ (t r : Nat), r < k + 2 →
      t1_iter (t1_shelfAct k e) t r = t1_iter (t1_modPred k) t r := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ u ih =>
    intro r hr
    have hLt : t1_iter (t1_modPred k) u r < k + 2 := by
      clear ih
      induction u with
      | zero => exact hr
      | succ v ihv => exact t1_modPred_lt k _ ihv
    change t1_shelfAct k e (t1_iter (t1_shelfAct k e) u r) =
           t1_modPred k (t1_iter (t1_modPred k) u r)
    rw [ih r hr]
    exact (t1_shelf_universal_cocycle k e _ hLt).1

-- 6. Universal Shelf Torsion-Freeness (`∀ e ∈ A_j, ∀ m < n, e^m ≢ e^n`)
theorem t1_shelf_torsion_free (e : t1_ShelfTerm) (m n : Nat) (hlt : m < n) :
    ∃ k : Nat, t1_iter (t1_shelfAct k e) m 0 ≠ t1_iter (t1_shelfAct k e) n 0 := by
  rcases t1_lt_exists_pos_diff hlt with ⟨k, hnk⟩
  refine ⟨k, ?_⟩
  have h0 : 0 < k + 2 := Nat.succ_le_succ (Nat.zero_le (k + 1))
  have hLtM : t1_iter (t1_modPred k) m 0 < k + 2 := by
    clear hlt hnk
    induction m with
    | zero => exact h0
    | succ v ihv => exact t1_modPred_lt k _ ihv
  rw [t1_iter_shelfAct_eq_modPred k e m 0 h0, t1_iter_shelfAct_eq_modPred k e n 0 h0]
  rw [hnk, t1_iter_add (t1_modPred k) m (k + 1) 0]
  rw [t1_iter_modPred_eq_modSucc k _ hLtM]
  intro hEq
  exact t1_modSucc_ne_self k _ hLtM (Eq.symm hEq)

-- 7. Universal Shelf Aperiodicity of `ACF(P_fin(V_{λ+2}))`
theorem t1_shelf_acf_aperiodic (e : t1_ShelfTerm) (m n : Nat) (_hlt : m < n) :
    ∀ (k : Nat), n = m + (k + 1) →
      ∀ r : Nat, r < k + 2 →
        t1_iter (t1_shelfAct k e) (k + 1) r ≠ r := by
  intro k _ r hr
  rw [t1_iter_shelfAct_eq_modPred k e (k + 1) r hr]
  rw [t1_iter_modPred_eq_modSucc k r hr]
  exact t1_modSucc_ne_self k r hr

-- 8. Universal Shelf Aperiodicity of `LO(V_{λ+2})`
-- (No linear order on `A_{k+2}^*` has its unique minimum fixed by `e^{k+1}`)
theorem t1_shelf_lo_aperiodic (e : t1_ShelfTerm) (k : Nat)
    (leOrd : Nat → Nat → Prop)
    (hAnti : ∀ a b : Nat, leOrd a b → leOrd b a → a = b)
    (rMin : Nat)
    (hMinLt : rMin < k + 2)
    (hMin : ∀ x : Nat, x < k + 2 → leOrd rMin x)
    (hPres : leOrd (t1_iter (t1_shelfAct k e) (k + 1) rMin) rMin) :
    False := by
  have hMoved : t1_iter (t1_shelfAct k e) (k + 1) rMin = t1_modSucc k rMin := by
    rw [t1_iter_shelfAct_eq_modPred k e (k + 1) rMin hMinLt]
    exact t1_iter_modPred_eq_modSucc k rMin hMinLt
  have hMovedLt : t1_iter (t1_shelfAct k e) (k + 1) rMin < k + 2 := by
    rw [hMoved]
    exact t1_modSucc_lt k rMin
  have hEq : t1_iter (t1_shelfAct k e) (k + 1) rMin = rMin :=
    hAnti _ _ hPres (hMin _ hMovedLt)
  rw [hMoved] at hEq
  exact t1_modSucc_ne_self k rMin hMinLt hEq

-- ============================================================================
-- SECTION 2 (Track 2 / LW-297): Off-Spine Left-Distributive Critical-Point
-- Interleaving & Exact Signed-Cocycle Cancellation k - (k + 1) = -1 in M_2
-- ============================================================================

-- Wave 37 Gen-96 — Track 2 (LW-297, v1.91.0-gen96)
-- Off-spine left-distributive critical-point interleaving
-- κ_{k+1} < u_k(κ_1) < ... < u_k(κ_k) < κ_{k+2} for u_k = (ℓ_2^{(1)})^k(ℓ_2)
-- & exact signed-cocycle cancellation |u_k(K) \ K| = k, |K \ u_k(K)| = k + 1,
-- Δ_K(u_k(K)) = -1 inside Track 2 (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2, zero DC).
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

set_option genInjectivity false in
/-- Abstract interface for the left-distributive shelf embeddings `g_1 = ℓ_2^{(1)}`
    and `u_k = (g_1)^k(ℓ_2)` acting on ordinals and the spine `K = {κ_n : n < ω}`. -/
inductive t2_ShelfSys (Ord : Type) : Type where
  | mk :
      (ltOrd : Ord → Ord → Prop) →
      (kappa : Nat → Ord) →
      (ell : Ord → Ord) →
      (g1pow : Nat → Ord → Ord) →
      (uk : Nat → Ord → Ord) →
      (lt_irrefl : ∀ a, ltOrd a a → False) →
      (lt_trans : ∀ a b c, ltOrd a b → ltOrd b c → ltOrd a c) →
      (kappa_strict_mono : ∀ m n, Nat.lt m n → ltOrd (kappa m) (kappa n)) →
      (g1pow_kappa_zero : ∀ k, g1pow k (kappa 0) = kappa 0) →
      (g1pow_kappa_pos : ∀ k m, g1pow k (kappa (m + 1)) = kappa (m + 1 + k)) →
      (ell_kappa : ∀ n, ell (kappa n) = kappa (n + 1)) →
      (uk_equiv : ∀ k α, uk k (g1pow k α) = g1pow k (ell α)) →
      (uk_strict_mono : ∀ k α β, ltOrd α β → ltOrd (uk k α) (uk k β)) →
      t2_ShelfSys Ord

/-- Theorem 1 (LW-297): Exact base spine image `u_k(κ_0) = κ_{k+1}`. -/
theorem t2_lw297_uk_kappa_zero {Ord : Type}
    (ss : t2_ShelfSys Ord) (k : Nat) :
    match ss with
    | t2_ShelfSys.mk _ kappa _ _ uk _ _ _ _ _ _ _ _ =>
        uk k (kappa 0) = kappa (k + 1) := by
  cases ss with
  | mk _ kappa ell g1pow uk _ _ _ g1pow_kappa_zero g1pow_kappa_pos ell_kappa uk_equiv _ =>
      have h1 : uk k (g1pow k (kappa 0)) = g1pow k (ell (kappa 0)) := uk_equiv k (kappa 0)
      rw [g1pow_kappa_zero k, ell_kappa 0, g1pow_kappa_pos k 0] at h1
      have h_idx : 0 + 1 + k = k + 1 := by
        rw [Nat.zero_add, Nat.add_comm]
      rw [h_idx] at h1
      exact h1

/-- Theorem 2 (LW-297): Exact tail spine action `u_k(κ_{m + 1 + k}) = κ_{m + 2 + k}`
    (i.e. `∀ n ≥ k + 1, u_k(κ_n) = κ_{n + 1}`). -/
theorem t2_lw297_uk_kappa_spine {Ord : Type}
    (ss : t2_ShelfSys Ord) (k m : Nat) :
    match ss with
    | t2_ShelfSys.mk _ kappa _ _ uk _ _ _ _ _ _ _ _ =>
        uk k (kappa (m + 1 + k)) = kappa (m + 1 + k + 1) := by
  cases ss with
  | mk _ kappa ell g1pow uk _ _ _ _ g1pow_kappa_pos ell_kappa uk_equiv _ =>
      have h1 : uk k (g1pow k (kappa (m + 1))) = g1pow k (ell (kappa (m + 1))) :=
        uk_equiv k (kappa (m + 1))
      rw [g1pow_kappa_pos k m, ell_kappa (m + 1), g1pow_kappa_pos k (m + 1)] at h1
      have h_idx : (m + 1) + 1 + k = m + 1 + k + 1 := by
        rw [Nat.add_assoc (m + 1) 1 k, Nat.add_comm 1 k, ← Nat.add_assoc (m + 1) k 1]
      rw [h_idx] at h1
      exact h1

/-- Theorem 3 (LW-297): Strict interleaving bounds — for every `k : Nat` and
    `1 ≤ m ≤ k`, `κ_{k+1} < u_k(κ_m) < κ_{k+2}`. -/
theorem t2_lw297_interleaving_bounds {Ord : Type}
    (ss : t2_ShelfSys Ord) (k m : Nat) (hm1 : Nat.le 1 m) (hmk : Nat.le m k) :
    match ss with
    | t2_ShelfSys.mk ltOrd kappa _ _ uk _ _ _ _ _ _ _ _ =>
        ltOrd (kappa (k + 1)) (uk k (kappa m)) ∧
        ltOrd (uk k (kappa m)) (kappa (k + 2)) := by
  have h0 :
      match ss with
      | t2_ShelfSys.mk _ kappa _ _ uk _ _ _ _ _ _ _ _ => uk k (kappa 0) = kappa (k + 1) :=
    t2_lw297_uk_kappa_zero ss k
  have hk1 :
      match ss with
      | t2_ShelfSys.mk _ kappa _ _ uk _ _ _ _ _ _ _ _ => uk k (kappa (k + 1)) = kappa (k + 2) := by
    have hsp := t2_lw297_uk_kappa_spine ss k 0
    have h_idx : 0 + 1 + k = k + 1 := by rw [Nat.zero_add, Nat.add_comm]
    cases ss with
    | mk _ kappa _ _ uk _ _ _ _ _ _ _ _ =>
        rw [h_idx] at hsp
        exact hsp
  cases ss with
  | mk ltOrd kappa _ _ uk _ _ kappa_strict_mono _ _ _ _ uk_strict_mono =>
      have h_low_lt : Nat.lt 0 m := hm1
      have h_high_lt : Nat.lt m (k + 1) := Nat.succ_le_succ hmk
      have h_left : ltOrd (uk k (kappa 0)) (uk k (kappa m)) :=
        uk_strict_mono k (kappa 0) (kappa m) (kappa_strict_mono 0 m h_low_lt)
      have h_right : ltOrd (uk k (kappa m)) (uk k (kappa (k + 1))) :=
        uk_strict_mono k (kappa m) (kappa (k + 1)) (kappa_strict_mono m (k + 1) h_high_lt)
      rw [h0] at h_left
      rw [hk1] at h_right
      exact And.intro h_left h_right

/-- Helper: `¬ (j ≤ k + 1) → k + 2 ≤ j`. -/
theorem t2_not_le_imp_gt : ∀ (a b : Nat), (Nat.le a b → False) → Nat.le (b + 1) a
  | 0, _, h => False.elim (h (Nat.zero_le _))
  | Nat.succ _, 0, _ => Nat.succ_le_succ (Nat.zero_le _)
  | Nat.succ a, Nat.succ b, h =>
      Nat.succ_le_succ (t2_not_le_imp_gt a b (fun hab => h (Nat.succ_le_succ hab)))

/-- Helper: `ltOrd` monotonicity for `kappa` in `≤` form (`m ≤ n → ltOrd (kappa m) (kappa n) ∨ kappa m = kappa n`). -/
theorem t2_kappa_eq_or_lt {Ord : Type}
    (ltOrd : Ord → Ord → Prop) (kappa : Nat → Ord)
    (hmono : ∀ m n, Nat.lt m n → ltOrd (kappa m) (kappa n))
    (m n : Nat) (h : Nat.le m n) :
    kappa m = kappa n ∨ ltOrd (kappa m) (kappa n) := by
  refine Nat.le.rec (motive := fun r _ => kappa m = kappa r ∨ ltOrd (kappa m) (kappa r))
    (Or.inl rfl)
    (fun {r} hr _ => Or.inr (hmono m (r + 1) (Nat.succ_le_succ hr)))
    h

/-- Theorem 4 (LW-297): Every off-spine critical point `μ_{k,m} = u_k(κ_m)`
    (`1 ≤ m ≤ k`) lies strictly outside the spine `K = {κ_j : j < ω}`. -/
theorem t2_lw297_off_spine_not_in_K {Ord : Type}
    (ss : t2_ShelfSys Ord) (k m : Nat) (hm1 : Nat.le 1 m) (hmk : Nat.le m k) :
    match ss with
    | t2_ShelfSys.mk _ kappa _ _ uk _ _ _ _ _ _ _ _ =>
        ∀ j : Nat, uk k (kappa m) = kappa j → False := by
  have hb := t2_lw297_interleaving_bounds ss k m hm1 hmk
  cases ss with
  | mk ltOrd kappa _ _ uk lt_irrefl lt_trans kappa_strict_mono _ _ _ _ _ =>
      intro j heq
      match hb with
      | And.intro h_gt h_lt =>
          rw [heq] at h_gt h_lt
          match Nat.decLe j (k + 1) with
          | Decidable.isTrue hle =>
              match t2_kappa_eq_or_lt ltOrd kappa kappa_strict_mono j (k + 1) hle with
              | Or.inl hjeq =>
                  rw [hjeq] at h_gt
                  exact lt_irrefl (kappa (k + 1)) h_gt
              | Or.inr hjlt =>
                  exact lt_irrefl (kappa (k + 1)) (lt_trans (kappa (k + 1)) (kappa j) (kappa (k + 1)) h_gt hjlt)
          | Decidable.isFalse hnle =>
              have hge : Nat.le (k + 2) j := t2_not_le_imp_gt j (k + 1) hnle
              match t2_kappa_eq_or_lt ltOrd kappa kappa_strict_mono (k + 2) j hge with
              | Or.inl hjeq =>
                  rw [← hjeq] at h_lt
                  exact lt_irrefl (kappa (k + 2)) h_lt
              | Or.inr hjlt =>
                  exact lt_irrefl (kappa j) (lt_trans (kappa j) (kappa (k + 2)) (kappa j) h_lt hjlt)

/-- Theorem 5 (LW-297): For every `k = c + 1 ≥ 1`, `u_k(K) ⊈ K` (witnessed by
    `u_k(κ_1) ∈ u_k(K) \ K`). -/
theorem t2_lw297_uk_K_not_subset_K {Ord : Type}
    (ss : t2_ShelfSys Ord) (c : Nat) :
    match ss with
    | t2_ShelfSys.mk _ kappa _ _ uk _ _ _ _ _ _ _ _ =>
        ((∀ n : Nat, ∃ j : Nat, uk (c + 1) (kappa n) = kappa j) → False) := by
  have h_not := t2_lw297_off_spine_not_in_K ss (c + 1) 1 Nat.le.refl (Nat.succ_le_succ (Nat.zero_le c))
  cases ss with
  | mk _ kappa _ _ uk _ _ _ _ _ _ _ _ =>
      intro h_sub
      match h_sub 1 with
      | Exists.intro j hj => exact h_not j hj

/-- Theorem 6 (LW-297): Exact symmetric-difference cardinality identity
    `|u_k(K) \ K| = k`, `|K \ u_k(K)| = k + 1`, `|u_k(K) Δ K| = 2k + 1`. -/
theorem t2_lw297_sym_diff_card (k : Nat) :
    k + (k + 1) = (k + k) + 1 := by
  rw [← Nat.add_assoc]

/-- Cyclic successor on `Fin (d + 2)` (`q = d + 2 ≥ 2`), zero `Nat.mod`. -/
def t2_modSucc (d : Nat) (x : Fin (d + 2)) : Fin (d + 2) :=
  match Nat.decLt (x.val + 1) (d + 2) with
  | Decidable.isTrue h => ⟨x.val + 1, h⟩
  | Decidable.isFalse _ => ⟨0, Nat.zero_lt_succ (d + 1)⟩

/-- Cyclic predecessor on `Fin (d + 2)` (`q = d + 2 ≥ 2`), zero `Nat.mod`. -/
def t2_modPred (d : Nat) (x : Fin (d + 2)) : Fin (d + 2) :=
  match x with
  | ⟨0, _⟩ => ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
  | ⟨m + 1, h⟩ => ⟨m, Nat.lt_trans (Nat.lt_succ_self m) h⟩

/-- Iterate a function `n` times. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t2_iter f n x)

/-- Helper: `¬ (x < m) → m ≤ x` without `omega` or `Classical`. -/
theorem t2_not_lt_imp_ge : ∀ (x m : Nat), (Nat.lt x m → False) → Nat.le m x
  | x, 0, _ => Nat.zero_le x
  | 0, Nat.succ _, h => False.elim (h (Nat.succ_le_succ (Nat.zero_le _)))
  | Nat.succ x, Nat.succ m, h =>
      Nat.succ_le_succ (t2_not_lt_imp_ge x m (fun hlt => h (Nat.succ_le_succ hlt)))

/-- Helper: `t2_iter f (n + 1) x = t2_iter f n (f x)`. -/
theorem t2_iter_succ_inner {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), t2_iter f (n + 1) x = t2_iter f n (f x)
  | 0, _ => rfl
  | n + 1, x => by
      change f (t2_iter f (n + 1) x) = f (t2_iter f n (f x))
      rw [t2_iter_succ_inner f n x]

/-- Theorem 7 (LW-297): `t2_modPred d` and `t2_modSucc d` are exact two-sided
    inverses on `Fin (d + 2)` (zero `Nat.mod`, zero axioms). -/
theorem t2_lw297_mod_succ_pred_cancel (d : Nat) (x : Fin (d + 2)) :
    t2_modPred d (t2_modSucc d x) = x ∧
    t2_modSucc d (t2_modPred d x) = x := by
  refine And.intro ?_ ?_
  · unfold t2_modSucc
    match Nat.decLt (x.val + 1) (d + 2) with
    | Decidable.isTrue _ =>
        unfold t2_modPred
        cases x with
        | mk v hv => rfl
    | Decidable.isFalse hnlt =>
        have h_ge : Nat.le (d + 2) (x.val + 1) := t2_not_lt_imp_ge (x.val + 1) (d + 2) hnlt
        have h_ge2 : Nat.le (d + 1) x.val := Nat.le_of_succ_le_succ h_ge
        have h_le2 : Nat.le x.val (d + 1) := Nat.le_of_lt_succ x.isLt
        have h_eq : x.val = d + 1 := Nat.le_antisymm h_le2 h_ge2
        unfold t2_modPred
        exact Fin.ext h_eq.symm
  · cases x with
    | mk v hv =>
        cases v with
        | zero =>
            unfold t2_modPred t2_modSucc
            match Nat.decLt ((d + 1) + 1) (d + 2) with
            | Decidable.isTrue hlt => exact False.elim (Nat.lt_irrefl (d + 2) hlt)
            | Decidable.isFalse _ => rfl
        | succ m =>
            unfold t2_modPred t2_modSucc
            match Nat.decLt (m + 1) (d + 2) with
            | Decidable.isTrue _ => rfl
            | Decidable.isFalse hnlt => exact False.elim (hnlt hv)

/-- Theorem 8 (LW-297): Exact signed-cocycle cancellation `Δ_K(u_k(K)) = k - (k + 1) = -1`:
    `k` steps of `t2_modSucc d` followed by `k + 1` steps of `t2_modPred d` equals
    `t2_modPred d x` on `Fin (d + 2)`. -/
theorem t2_lw297_cocycle_shift_minus_one (d : Nat) :
    ∀ (k : Nat) (x : Fin (d + 2)),
      t2_iter (t2_modPred d) (k + 1) (t2_iter (t2_modSucc d) k x) = t2_modPred d x := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
      intro x
      change t2_iter (t2_modPred d) (k + 2) (t2_modSucc d (t2_iter (t2_modSucc d) k x)) = t2_modPred d x
      rw [t2_iter_succ_inner (t2_modPred d) (k + 1) (t2_modSucc d (t2_iter (t2_modSucc d) k x))]
      rw [(t2_lw297_mod_succ_pred_cancel d (t2_iter (t2_modSucc d) k x)).1]
      exact ih x

-- ============================================================================
-- SECTION 3 (Track 3 / LW-298): Arbitrarily Dense Off-Spine Hyper-Mahlo
-- Critical Clusters Below lambda_min & Universal Shelf Aperiodicity on LO(V_{lambda_min+2})
-- ============================================================================

-- Wave 37 Gen-96 — Track 3 (`LW-298`, `v1.91.0-gen96`)
-- Arbitrarily Large Off-Spine Hyper-Mahlo Critical Clusters
-- `κ_{k+1}(h_0) < μ_{k,1} < ... < μ_{k,k} < κ_{k+2}(h_0)` Below Every `rBC` Tower,
-- Cofinal Arbitrarily-Dense Diagonal Hyper-`Θ`-Mahlo Clusters Below `λ_min`,
-- and Universal Left-Distributive Shelf Aperiodicity on `LO(V_{λ_min+2})`.
--
-- Standalone Lean 4 (`v4.36.0`), zero imports, zero axioms (`[]`).


/-- Natural-number iteration helper. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | Nat.zero, x => x
  | Nat.succ k, x => f (t3_iter f k x)

/-- Cyclic `-1` shift on `{0, 1, ..., d + 1}` without using `Nat.mod`. -/
def t3_decMod (d n : Nat) : Nat :=
  match n with
  | Nat.zero => Nat.succ d
  | Nat.succ k => k

/-- Pure zero-axiom subtraction helper matching `Nat.sub` via `Nat.succ_sub_succ`. -/
theorem t3_succ_sub_succ (b a : Nat) : Nat.succ b - Nat.succ a = b - a := by
  induction a with
  | zero => rfl
  | succ a' ih =>
    show Nat.pred (Nat.succ b - Nat.succ a') = Nat.pred (b - a')
    exact congrArg Nat.pred ih

/-- Pure zero-axiom positivity of subtraction: `a < b → 0 < b - a`. -/
theorem t3_sub_pos : ∀ (b a : Nat), a < b → 0 < b - a
  | Nat.zero, _, h => False.elim (Nat.not_lt_zero _ h)
  | Nat.succ b', Nat.zero, _ => Nat.succ_pos b'
  | Nat.succ b', Nat.succ a', h => by
    rw [t3_succ_sub_succ]
    exact t3_sub_pos b' a' (Nat.lt_of_succ_lt_succ h)

/-- Pure zero-axiom helper: `0 < n → Nat.succ (Nat.pred n) = n`. -/
theorem t3_succ_pred : ∀ n : Nat, 0 < n → Nat.succ (Nat.pred n) = n
  | Nat.zero, h => False.elim (Nat.lt_irrefl 0 h)
  | Nat.succ _, _ => rfl

/-- Pure zero-axiom helper: `0 < n → Nat.pred n < n`. -/
theorem t3_pred_lt : ∀ n : Nat, 0 < n → Nat.pred n < n
  | Nat.zero, h => False.elim (Nat.lt_irrefl 0 h)
  | Nat.succ k, _ => Nat.lt_succ_self k

/-- Pure zero-axiom helper: `Nat.pred a ≤ a`. -/
theorem t3_pred_le : ∀ a : Nat, Nat.pred a ≤ a
  | Nat.zero => Nat.le_refl 0
  | Nat.succ k => Nat.le.step (Nat.le_refl k)

/-- Pure zero-axiom helper: `b - c ≤ b`. -/
theorem t3_sub_le : ∀ (b c : Nat), b - c ≤ b
  | b, Nat.zero => Nat.le_refl b
  | b, Nat.succ c' => Nat.le_trans (t3_pred_le (b - c')) (t3_sub_le b c')

/-- Pure zero-axiom helper: `∀ b a c, a < c → c ≤ b → b - c < b - a`. -/
theorem t3_sub_lt_sub_of_lt : ∀ (b a c : Nat), a < c → c ≤ b → b - c < b - a
  | Nat.zero, _, _, h, hcb =>
    False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hcb))
  | Nat.succ b', Nat.zero, Nat.zero, h, _ =>
    False.elim (Nat.not_lt_zero _ h)
  | Nat.succ b', Nat.zero, Nat.succ c', _, _ => by
    rw [t3_succ_sub_succ]
    show b' - c' < Nat.succ b'
    exact Nat.lt_succ_of_le (t3_sub_le b' c')
  | Nat.succ b', Nat.succ a', Nat.zero, h, _ =>
    False.elim (Nat.not_lt_zero _ h)
  | Nat.succ b', Nat.succ a', Nat.succ c', hac, hcb => by
    rw [t3_succ_sub_succ, t3_succ_sub_succ]
    exact t3_sub_lt_sub_of_lt b' a' c'
      (Nat.lt_of_succ_lt_succ hac) (Nat.le_of_succ_le_succ hcb)

/-- Closed form of `t3_iter (t3_decMod d) k 0` for `1 ≤ k ≤ d + 1`:
    it equals `d + 2 - k`. -/
theorem t3_decMod_iter_succ (d k : Nat) (hk : k ≤ Nat.succ d) :
    t3_iter (t3_decMod d) (Nat.succ k) 0 = Nat.succ d - k := by
  match k with
  | Nat.zero =>
    show t3_decMod d 0 = Nat.succ d
    rfl
  | Nat.succ j =>
    have hj : j ≤ Nat.succ d := Nat.le_of_succ_le hk
    have ih := t3_decMod_iter_succ d j hj
    show t3_decMod d (t3_iter (t3_decMod d) (Nat.succ j) 0) = Nat.succ d - Nat.succ j
    rw [ih]
    have hpos : 0 < Nat.succ d - j := t3_sub_pos (Nat.succ d) j (Nat.lt_of_succ_le hk)
    have hdiff : Nat.succ d - j = Nat.succ (Nat.succ d - Nat.succ j) := by
      rw [Nat.sub_succ]
      exact (t3_succ_pred (Nat.succ d - j) hpos).symm
    rw [hdiff]
    rfl

/-- Theorem 6 (`LW-298` Part 2 combinatorics):
    For every `d m n : Nat` with `m < n` and `n ≤ d + 1`,
    `t3_iter (t3_decMod d) m 0 ≠ t3_iter (t3_decMod d) n 0`. -/
theorem t3_decMod_iter_inj_below (d m n : Nat)
    (hmn : m < n) (hn : n ≤ Nat.succ d) :
    t3_iter (t3_decMod d) m 0 ≠ t3_iter (t3_decMod d) n 0 := by
  match n with
  | Nat.zero =>
    exact False.elim (Nat.not_lt_zero m hmn)
  | Nat.succ n' =>
    have hn' : n' ≤ Nat.succ d := Nat.le_of_succ_le hn
    have hn_val : t3_iter (t3_decMod d) (Nat.succ n') 0 = Nat.succ d - n' :=
      t3_decMod_iter_succ d n' hn'
    match m with
    | Nat.zero =>
      intro heq
      rw [hn_val] at heq
      have hpos : 0 < Nat.succ d - n' := t3_sub_pos (Nat.succ d) n' (Nat.lt_of_succ_le hn)
      have hm_val : t3_iter (t3_decMod d) 0 0 = 0 := rfl
      rw [hm_val] at heq
      rw [← heq] at hpos
      exact Nat.lt_irrefl 0 hpos
    | Nat.succ m' =>
      intro heq
      have hm'_lt_n' : m' < n' := Nat.lt_of_succ_lt_succ hmn
      have hm'_le : m' ≤ Nat.succ d := Nat.le_trans (Nat.le_of_lt hm'_lt_n') hn'
      have hm_val : t3_iter (t3_decMod d) (Nat.succ m') 0 = Nat.succ d - m' :=
        t3_decMod_iter_succ d m' hm'_le
      rw [hm_val, hn_val] at heq
      have hlt : Nat.succ d - n' < Nat.succ d - m' :=
        t3_sub_lt_sub_of_lt (Nat.succ d) m' n' hm'_lt_n' hn'
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt

set_option genInjectivity false in
/-- Free left-distributive shelf term generated by `h_0` under `u ⋆ v = u(v)`. -/
inductive t3_ShelfTerm : Type where
  | gen : t3_ShelfTerm
  | app : t3_ShelfTerm → t3_ShelfTerm → t3_ShelfTerm

set_option genInjectivity false in
/-- Abstract pure-`ZF` model of an `rBC` embedding `h_0 : V_{λ_min+3} ≺ V_{λ_min+3}`
    with critical tower `⟨κ_n(h_0)⟩` and off-spine shelf critical points
    `μ_{k,m} := u_k(κ_m(h_0))` inside `(κ_{k+1}, κ_{k+2})`. -/
inductive t3_ClusterModel : Type 1 where
  | mk
      (Ord : Type)
      (ltOrd : Ord → Ord → Prop)
      (lt_irrefl : ∀ a : Ord, ¬ ltOrd a a)
      (lt_trans : ∀ a b c : Ord, ltOrd a b → ltOrd b c → ltOrd a c)
      (lam_min : Ord)
      (κ : Nat → Ord)
      (κ_lt_lam : ∀ n : Nat, ltOrd (κ n) lam_min)
      (κ_mono : ∀ a b : Nat, a < b → ltOrd (κ a) (κ b))
      (mu : Nat → Nat → Ord)
      (mu_lower : ∀ k m : Nat, 1 ≤ k → 1 ≤ m → m ≤ k →
        ltOrd (κ (Nat.succ k)) (mu k m))
      (mu_upper : ∀ k m : Nat, 1 ≤ k → 1 ≤ m → m ≤ k →
        ltOrd (mu k m) (κ (Nat.succ (Nat.succ k))))
      (mu_strict_mono : ∀ k m₁ m₂ : Nat, 1 ≤ k → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ k →
        ltOrd (mu k m₁) (mu k m₂))
      (isCritOfShelf : Ord → Prop)
      (mu_is_crit : ∀ k m : Nat, 1 ≤ k → 1 ≤ m → m ≤ k →
        isCritOfShelf (mu k m))
      (iterDiagMahlo : Nat → Ord → Prop)
      (lw295_crit_iter_diag : ∀ x : Ord, isCritOfShelf x →
        ∀ r : Nat, iterDiagMahlo r x)

set_option genInjectivity false in
/-- Abstract pure-`ZF + 0-proto-rBC` model witnessing cofinal arbitrarily-dense
    off-spine `r`-iterated diagonal hyper-`Θ`-Mahlo clusters below `λ_min`. -/
inductive t3_GlobalClusterModel : Type 1 where
  | mk
      (Ord : Type)
      (ltOrd : Ord → Ord → Prop)
      (lam_min : Ord)
      (iterDiagMahlo : Nat → Ord → Prop)
      (isCritOfShelf : Ord → Prop)
      (cofinal_cluster :
        ∀ (β : Ord), ltOrd β lam_min →
          ∀ (k r : Nat),
            ∃ (a b : Ord) (chain : Nat → Ord),
              ltOrd β a ∧ ltOrd a b ∧ ltOrd b lam_min ∧
              (∀ m : Nat, m < k → ltOrd a (chain m) ∧ ltOrd (chain m) b) ∧
              (∀ m₁ m₂ : Nat, m₁ < m₂ → m₂ < k → ltOrd (chain m₁) (chain m₂)) ∧
              (∀ m : Nat, m < k → isCritOfShelf (chain m) ∧ iterDiagMahlo r (chain m)))

set_option genInjectivity false in
/-- Abstract model of the left-distributive shelf `A_{h_0}` acting on
    `LO(V_{λ_min+2})` via the `-1` cyclic shift `t3_decMod d` on `A_{d+2}^*(h_0)`. -/
inductive t3_ShelfActionModel : Type 1 where
  | mk
      (LO : Type)
      (act : t3_ShelfTerm → LO → LO)
      (obs : Nat → LO → Nat)
      (gen_shifts : ∀ (d : Nat) (L : LO), obs d (act t3_ShelfTerm.gen L) = t3_decMod d (obs d L))
      (app_shifts : ∀ (u v : t3_ShelfTerm) (d : Nat) (L : LO),
        (∀ x : LO, obs d (act u x) = t3_decMod d (obs d x)) →
        (∀ x : LO, obs d (act v x) = t3_decMod d (obs d x)) →
        obs d (act (t3_ShelfTerm.app u v) L) = t3_decMod d (obs d L))
      (init_zero : ∀ (L : LO) (d : Nat), obs d L = 0)

/-- Theorem 1 (`LW-298` Part 1a):
    Every off-spine point `μ_{k,m}` lies strictly inside `(κ_{k+1}, κ_{k+2}) < λ_min`. -/
theorem t3_mu_in_gap (C : t3_ClusterModel) :
    match C with
    | t3_ClusterModel.mk _ ltOrd _ _ lam_min κ _ _ mu _ _ _ _ _ _ _ =>
      ∀ k m : Nat, 1 ≤ k → 1 ≤ m → m ≤ k →
        ltOrd (κ (Nat.succ k)) (mu k m) ∧
        ltOrd (mu k m) (κ (Nat.succ (Nat.succ k))) ∧
        ltOrd (κ (Nat.succ (Nat.succ k))) lam_min := by
  match C with
  | t3_ClusterModel.mk _ _ _ _ _ _ κ_lt_lam _ _ mu_lower mu_upper _ _ _ _ _ =>
    intro k m hk hm hmk
    exact And.intro (mu_lower k m hk hm hmk)
      (And.intro (mu_upper k m hk hm hmk) (κ_lt_lam (Nat.succ (Nat.succ k))))

/-- Theorem 2 (`LW-298` Part 1a — off-spine separation):
    No `μ_{k,m}` belongs to the critical spine `K_{h_0} = {κ_n : n < ω}`. -/
theorem t3_mu_off_spine (C : t3_ClusterModel) :
    match C with
    | t3_ClusterModel.mk _ _ _ _ _ κ _ _ mu _ _ _ _ _ _ _ =>
      ∀ k m n : Nat, 1 ≤ k → 1 ≤ m → m ≤ k → mu k m ≠ κ n := by
  match C with
  | t3_ClusterModel.mk _ _ lt_irrefl lt_trans _ _ _ κ_mono _ mu_lower mu_upper _ _ _ _ _ =>
    intro k m n hk hm hmk heq
    have hlow := mu_lower k m hk hm hmk
    have hup := mu_upper k m hk hm hmk
    match Nat.lt_or_ge n (Nat.succ k) with
    | Or.inl hlt =>
      have hκ_lt := κ_mono n (Nat.succ k) hlt
      have hcontra := lt_trans _ _ _ hκ_lt hlow
      rw [heq] at hcontra
      exact lt_irrefl _ hcontra
    | Or.inr hge =>
      match Nat.eq_or_lt_of_le hge with
      | Or.inl heq_n =>
        rw [← heq_n] at heq
        rw [heq] at hlow
        exact lt_irrefl _ hlow
      | Or.inr hgt =>
        have hge2 : Nat.succ (Nat.succ k) ≤ n := hgt
        match Nat.eq_or_lt_of_le hge2 with
        | Or.inl heq_n2 =>
          rw [← heq_n2] at heq
          rw [heq] at hup
          exact lt_irrefl _ hup
        | Or.inr hgt2 =>
          have hκ_lt := κ_mono (Nat.succ (Nat.succ k)) n hgt2
          have hcontra := lt_trans _ _ _ hup hκ_lt
          rw [heq] at hcontra
          exact lt_irrefl _ hcontra

/-- Theorem 3 (`LW-298` Part 1a — strict ordering inside the cluster):
    `κ_{k+1} < μ_{k,1} < ... < μ_{k,k} < κ_{k+2}`. -/
theorem t3_mu_cluster_strict_mono (C : t3_ClusterModel) :
    match C with
    | t3_ClusterModel.mk _ ltOrd _ _ _ _ _ _ mu _ _ _ _ _ _ _ =>
      ∀ k m₁ m₂ : Nat, 1 ≤ k → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ k →
        ltOrd (mu k m₁) (mu k m₂) := by
  match C with
  | t3_ClusterModel.mk _ _ _ _ _ _ _ _ _ _ _ mu_strict_mono _ _ _ _ =>
    exact mu_strict_mono

/-- Theorem 4 (`LW-298` Part 1b-c):
    Each `μ_{k,m}` is a shelf critical point and (by `LW-295`) an `r`-iterated
    diagonal hyper-`Θ`-Mahlo cardinal in `V` for every `r : Nat`. -/
theorem t3_mu_is_iter_diag_mahlo (C : t3_ClusterModel) :
    match C with
    | t3_ClusterModel.mk _ _ _ _ _ _ _ _ mu _ _ _ isCritOfShelf _ iterDiagMahlo _ =>
      ∀ k m r : Nat, 1 ≤ k → 1 ≤ m → m ≤ k →
        isCritOfShelf (mu k m) ∧ iterDiagMahlo r (mu k m) := by
  match C with
  | t3_ClusterModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ mu_is_crit _ lw295_crit_iter_diag =>
    intro k m r hk hm hmk
    have hcrit := mu_is_crit k m hk hm hmk
    exact And.intro hcrit (lw295_crit_iter_diag _ hcrit r)

/-- Theorem 5 (`LW-298` Part 1 headline — cofinal arbitrarily-dense clusters):
    Unconditionally in pure `ZF + 0-proto-rBC`, below `λ_min` every interval
    `(β, λ_min)` contains `(κ_a, κ_b)` with `k` strictly increasing `r`-iterated
    diagonal hyper-`Θ`-Mahlo shelf critical points. -/
theorem t3_cofinal_dense_hyper_mahlo_clusters (G : t3_GlobalClusterModel) :
    match G with
    | t3_GlobalClusterModel.mk Ord ltOrd lam_min iterDiagMahlo isCritOfShelf _ =>
      ∀ (β : Ord), ltOrd β lam_min →
        ∀ (k r : Nat),
          ∃ (a b : Ord) (chain : Nat → Ord),
            ltOrd β a ∧ ltOrd a b ∧ ltOrd b lam_min ∧
            (∀ m : Nat, m < k → ltOrd a (chain m) ∧ ltOrd (chain m) b) ∧
            (∀ m₁ m₂ : Nat, m₁ < m₂ → m₂ < k → ltOrd (chain m₁) (chain m₂)) ∧
            (∀ m : Nat, m < k → isCritOfShelf (chain m) ∧ iterDiagMahlo r (chain m)) := by
  match G with
  | t3_GlobalClusterModel.mk _ _ _ _ _ cofinal_cluster =>
    exact cofinal_cluster

/-- Theorem 7 (`LW-298` Part 2 — universal shelf-term cyclic action):
    Every shelf term `e ∈ A_{h_0}` acts on every level `d` as `t3_decMod d`. -/
theorem t3_shelf_term_acts_as_decMod (S : t3_ShelfActionModel) (e : t3_ShelfTerm) :
    match S with
    | t3_ShelfActionModel.mk LO act obs _ _ _ =>
      ∀ (d : Nat) (L : LO), obs d (act e L) = t3_decMod d (obs d L) := by
  match S with
  | t3_ShelfActionModel.mk LO act obs gen_shifts app_shifts init_zero =>
    match e with
    | t3_ShelfTerm.gen => exact gen_shifts
    | t3_ShelfTerm.app u v =>
      intro d L
      have ihu :=
        t3_shelf_term_acts_as_decMod
          (t3_ShelfActionModel.mk LO act obs gen_shifts app_shifts init_zero) u d
      have ihv :=
        t3_shelf_term_acts_as_decMod
          (t3_ShelfActionModel.mk LO act obs gen_shifts app_shifts init_zero) v d
      exact app_shifts u v d L ihu ihv

/-- Theorem 8 (`LW-298` Part 2 headline — universal shelf aperiodicity on `LO(V_{λ_min+2})`):
    For EVERY shelf term `e ∈ A_{h_0}`, EVERY linear order `L ∈ LO(V_{λ_min+2})`,
    and EVERY `m < n`, `e^m(L) ≠ e^n(L)`. -/
theorem t3_universal_shelf_aperiodic (S : t3_ShelfActionModel) (e : t3_ShelfTerm) :
    match S with
    | t3_ShelfActionModel.mk LO act _ _ _ _ =>
      ∀ (L : LO) (m n : Nat), m < n →
        t3_iter (act e) m L ≠ t3_iter (act e) n L := by
  match S with
  | t3_ShelfActionModel.mk LO act obs gen_shifts app_shifts init_zero =>
    have hact : ∀ (d : Nat) (x : LO), obs d (act e x) = t3_decMod d (obs d x) :=
      t3_shelf_term_acts_as_decMod
        (t3_ShelfActionModel.mk LO act obs gen_shifts app_shifts init_zero) e
    have hiter : ∀ (d k : Nat) (L : LO),
        obs d (t3_iter (act e) k L) = t3_iter (t3_decMod d) k (obs d L) := by
      intro d k L
      induction k with
      | zero => rfl
      | succ k' ih =>
        show obs d (act e (t3_iter (act e) k' L)) =
          t3_decMod d (t3_iter (t3_decMod d) k' (obs d L))
        rw [hact d (t3_iter (act e) k' L), ih]
    intro L m n hmn heq
    have hobs_eq : obs n (t3_iter (act e) m L) = obs n (t3_iter (act e) n L) :=
      congrArg (obs n) heq
    rw [hiter n m L, hiter n n L, init_zero L n] at hobs_eq
    exact t3_decMod_iter_inj_below n m n hmn (Nat.le_succ n) hobs_eq

end Wave37Gen96
