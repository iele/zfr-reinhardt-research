-- Wave37Gen98Cores.lean (135TH ORIGINAL LEAN 4 MODULE MILESTONE!)
-- Wave 37 Gen-98 Merged Zero-Axiom Pure-ZF Cores (LW-302 .. LW-304 [135th Original Module, Universal Zero-Fixed-Ordinal Shelf Rigidity, Refutation of Period-8 Left-Power Wraparound L_8 != L_0 in M_2, & Faithful Representation of Richard Thompson's Infinite Monoid F^+ Inside Every rBC Shelf!], v1.93.0-gen98)
-- Track 1 (LW-302): Universal Zero-Fixed-Ordinal Shelf Theorem forall e in A_j, forall gamma in [crit(e), lambda), e(gamma) > gamma, Fundamental Dehornoy Semi-Braid Law (u * v) o u = u o v, & Braided Right-Power Telescoping R_m(j) o ... o R_0(j) = j^{m+1} in ZFR
-- Track 2 (LW-303 [135th Original Module!]): Beyond Finite Laver Table L_8: 4-Line Zero-DC Refutation of Period-8 Left-Power Wraparound L_8(ell_2) != L_0(ell_2) (L_8(kappa_2) = L_7(kappa_3) > kappa_3 = L_0(kappa_2)) & Complete Pairwise Separation of All Nine Left-Powers L_0..L_8 in M_2
-- Track 3 (LW-304): Exact Faithful Representation of Richard Thompson's Infinite Monoid F^+ = <R_0, R_1, ... | R_{b+1} o R_a = R_a o R_b (0 <= a <= b)>, Non-Abelianness R_1 o R_0 != R_0 o R_1, & Ascending Normal-Form Reduction Inside Every rBC Critical-Tower Shelf
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen98

-- ============================================================================
-- SECTION 1 (Track 1 / LW-302): Universal Zero-Fixed-Ordinal Shelf Rigidity,
-- Dehornoy Semi-Braid Law & Braided Right-Power Telescoping R_m o ... o R_0 = j^{m+1}
-- ============================================================================

/-!
  Wave 37 Gen-98 — Track 1 (`LW-302`, `v1.93.0-gen98`, 135th Original Module Milestone)
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  Contents:
  1. `t1_shelf_crit_lt_lam`: `∀ e : t1_ShelfTerm, crit(e) < λ`.
  2. `t1_shelf_fix_lam`: `∀ e : t1_ShelfTerm, e(λ) = λ`.
  3. `t1_shelf_no_fixed_below_lam`: `∀ e γ, crit(e) ≤ γ → γ < λ → γ < e(γ)`.
  4. `t1_shelf_moved_iff_ge_crit`: `∀ e γ, γ < λ → (e(γ) ≠ γ ↔ crit(e) ≤ γ)`.
  5. `t1_dehornoy_semi_braid`: `∀ u v x, (u ⋆ v)(u(x)) = u(v(x))`.
  6. `t1_rightPow_braid_step`: `∀ m x, R_{m+1}(j(x)) = j(R_m(x))`.
  7. `t1_rightPow_iter_lift`: `∀ k x, R_{k+1}(j^{k+1}(x)) = j^{k+2}(x)`.
  8. `t1_rightPow_telescoping`: `∀ m x, (R_m ∘ ... ∘ R_0)(x) = j^{m+1}(x)`.
-/

-- ============================================================================
-- Pure zero-axiom helpers (zero Classical, zero propext, zero funext, zero omega)
-- ============================================================================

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

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ k, x => f (t1_iter f k x)

-- ============================================================================
-- Free 1-Generator Left-Distributive Shelf Syntax
-- ============================================================================

set_option genInjectivity false in
inductive t1_ShelfTerm where
  | gen : t1_ShelfTerm
  | app : t1_ShelfTerm → t1_ShelfTerm → t1_ShelfTerm

def t1_rightPow : Nat → t1_ShelfTerm
  | 0 => t1_ShelfTerm.gen
  | Nat.succ m => t1_ShelfTerm.app t1_ShelfTerm.gen (t1_rightPow m)

-- ============================================================================
-- Shelf Embedding Model Below `λ`
-- ============================================================================

set_option genInjectivity false in
inductive t1_ShelfModel (lam : Nat) where
  | mk
      (fn : t1_ShelfTerm → Nat → Nat)
      (crit : t1_ShelfTerm → Nat)
      (gen_crit_lt : crit t1_ShelfTerm.gen < lam)
      (gen_fix_lam : fn t1_ShelfTerm.gen lam = lam)
      (gen_no_fixed : ∀ γ : Nat, crit t1_ShelfTerm.gen ≤ γ → γ < lam → γ < fn t1_ShelfTerm.gen γ)
      (fix_below : ∀ (e : t1_ShelfTerm) (γ : Nat), γ < crit e → fn e γ = γ)
      (strict_mono : ∀ (e : t1_ShelfTerm) (a b : Nat), a < b → fn e a < fn e b)
      (crit_app : ∀ u v : t1_ShelfTerm, crit (t1_ShelfTerm.app u v) = fn u (crit v))
      (fix_lam_transfer : ∀ u v : t1_ShelfTerm,
        fn u lam = lam → fn v lam = lam → fn (t1_ShelfTerm.app u v) lam = lam)
      (no_fixed_transfer : ∀ u v : t1_ShelfTerm,
        crit v < lam → fn v lam = lam →
        (∀ γ : Nat, crit v ≤ γ → γ < lam → γ < fn v γ) →
        ∀ γ : Nat, crit (t1_ShelfTerm.app u v) ≤ γ → γ < lam → γ < fn (t1_ShelfTerm.app u v) γ)
      (semi_braid : ∀ (u v : t1_ShelfTerm) (x : Nat),
        fn (t1_ShelfTerm.app u v) (fn u x) = fn u (fn v x))

def t1_M_fn {lam : Nat} (M : t1_ShelfModel lam) : t1_ShelfTerm → Nat → Nat :=
  match M with
  | t1_ShelfModel.mk fn _ _ _ _ _ _ _ _ _ _ => fn

def t1_M_crit {lam : Nat} (M : t1_ShelfModel lam) : t1_ShelfTerm → Nat :=
  match M with
  | t1_ShelfModel.mk _ crit _ _ _ _ _ _ _ _ _ => crit

-- Combined inductive invariant for theorems 1, 2, 3
theorem t1_shelf_inv {lam : Nat} (M : t1_ShelfModel lam) (e : t1_ShelfTerm) :
    t1_M_crit M e < lam ∧
    t1_M_fn M e lam = lam ∧
    (∀ γ : Nat, t1_M_crit M e ≤ γ → γ < lam → γ < t1_M_fn M e γ) := by
  match M with
  | t1_ShelfModel.mk fn crit gen_crit_lt gen_fix_lam gen_no_fixed _ strict_mono crit_app fix_lam_transfer no_fixed_transfer _ =>
    induction e with
    | gen =>
      exact ⟨gen_crit_lt, gen_fix_lam, gen_no_fixed⟩
    | app u v ihu ihv =>
      rcases ihu with ⟨_, huLam, _⟩
      rcases ihv with ⟨hvCrit, hvLam, hvNoFix⟩
      refine ⟨?_, ?_, ?_⟩
      · change crit (t1_ShelfTerm.app u v) < lam
        rw [crit_app u v]
        have hlt : fn u (crit v) < fn u lam := strict_mono u (crit v) lam hvCrit
        have huLam' : fn u lam = lam := huLam
        rw [huLam'] at hlt
        exact hlt
      · exact fix_lam_transfer u v huLam hvLam
      · exact no_fixed_transfer u v hvCrit hvLam hvNoFix

-- 1. `∀ e : t1_ShelfTerm, crit(e) < λ`
theorem t1_shelf_crit_lt_lam {lam : Nat} (M : t1_ShelfModel lam) (e : t1_ShelfTerm) :
    t1_M_crit M e < lam :=
  (t1_shelf_inv M e).1

-- 2. `∀ e : t1_ShelfTerm, e(λ) = λ`
theorem t1_shelf_fix_lam {lam : Nat} (M : t1_ShelfModel lam) (e : t1_ShelfTerm) :
    t1_M_fn M e lam = lam :=
  (t1_shelf_inv M e).2.1

-- 3. `∀ e γ, crit(e) ≤ γ → γ < λ → γ < e(γ)` (Zero Fixed Ordinals in `[crit(e), λ)`)
theorem t1_shelf_no_fixed_below_lam {lam : Nat} (M : t1_ShelfModel lam) (e : t1_ShelfTerm)
    (γ : Nat) (hge : t1_M_crit M e ≤ γ) (hlt : γ < lam) :
    γ < t1_M_fn M e γ :=
  (t1_shelf_inv M e).2.2 γ hge hlt

-- 4. `∀ e γ, γ < λ → (e(γ) ≠ γ ↔ crit(e) ≤ γ)`
theorem t1_shelf_moved_iff_ge_crit {lam : Nat} (M : t1_ShelfModel lam) (e : t1_ShelfTerm)
    (γ : Nat) (hγ : γ < lam) :
    t1_M_fn M e γ ≠ γ ↔ t1_M_crit M e ≤ γ := by
  have hNoFix : t1_M_crit M e ≤ γ → γ < t1_M_fn M e γ :=
    fun hge => t1_shelf_no_fixed_below_lam M e γ hge hγ
  match M with
  | t1_ShelfModel.mk fn crit _ _ _ fix_below _ _ _ _ _ =>
    change fn e γ ≠ γ ↔ crit e ≤ γ
    constructor
    · intro hne
      rcases t1_lt_or_ge γ (crit e) with hlt | hge
      · exact False.elim (hne (fix_below e γ hlt))
      · exact hge
    · intro hge hEq
      have hlt : γ < fn e γ := hNoFix hge
      rw [hEq] at hlt
      exact Nat.lt_irrefl γ hlt

-- ============================================================================
-- 5–8. Dehornoy Semi-Braid Law & Right-Power Telescoping Identity
-- ============================================================================

-- 5. Fundamental Dehornoy Semi-Braid Identity: `(u ⋆ v)(u(x)) = u(v(x))`
theorem t1_dehornoy_semi_braid {lam : Nat} (M : t1_ShelfModel lam)
    (u v : t1_ShelfTerm) (x : Nat) :
    t1_M_fn M (t1_ShelfTerm.app u v) (t1_M_fn M u x) = t1_M_fn M u (t1_M_fn M v x) := by
  match M with
  | t1_ShelfModel.mk _ _ _ _ _ _ _ _ _ _ semi_braid =>
    exact semi_braid u v x

-- 6. Right-Power Braid Step: `R_{m+1}(j(x)) = j(R_m(x))`
theorem t1_rightPow_braid_step {lam : Nat} (M : t1_ShelfModel lam)
    (m x : Nat) :
    t1_M_fn M (t1_rightPow (Nat.succ m)) (t1_M_fn M t1_ShelfTerm.gen x) =
      t1_M_fn M t1_ShelfTerm.gen (t1_M_fn M (t1_rightPow m) x) :=
  t1_dehornoy_semi_braid M t1_ShelfTerm.gen (t1_rightPow m) x

-- 7. Right-Power Iterate Lift: `R_{k+1}(j^{k+1}(x)) = j^{k+2}(x)`
theorem t1_rightPow_iter_lift {lam : Nat} (M : t1_ShelfModel lam) :
    ∀ (k x : Nat),
      t1_M_fn M (t1_rightPow (Nat.succ k)) (t1_iter (t1_M_fn M t1_ShelfTerm.gen) (k + 1) x) =
        t1_iter (t1_M_fn M t1_ShelfTerm.gen) (k + 2) x := by
  intro k
  induction k with
  | zero =>
    intro x
    exact t1_rightPow_braid_step M 0 x
  | succ t ih =>
    intro x
    change t1_M_fn M (t1_rightPow (Nat.succ (Nat.succ t)))
        (t1_M_fn M t1_ShelfTerm.gen (t1_iter (t1_M_fn M t1_ShelfTerm.gen) (t + 1) x)) =
      t1_M_fn M t1_ShelfTerm.gen (t1_iter (t1_M_fn M t1_ShelfTerm.gen) (t + 2) x)
    rw [t1_rightPow_braid_step M (Nat.succ t) (t1_iter (t1_M_fn M t1_ShelfTerm.gen) (t + 1) x)]
    exact congrArg (t1_M_fn M t1_ShelfTerm.gen) (ih x)

-- Descending composition: `t1_descComp M m x = (R_m ∘ R_{m-1} ∘ ... ∘ R_0)(x)`
def t1_descComp {lam : Nat} (M : t1_ShelfModel lam) : Nat → Nat → Nat
  | 0, x => t1_M_fn M (t1_rightPow 0) x
  | Nat.succ m, x => t1_M_fn M (t1_rightPow (Nat.succ m)) (t1_descComp M m x)

-- 8. Exact Right-Power Telescoping Identity: `(R_m ∘ ... ∘ R_0)(x) = j^{m+1}(x)`
theorem t1_rightPow_telescoping {lam : Nat} (M : t1_ShelfModel lam) :
    ∀ (m x : Nat),
      t1_descComp M m x = t1_iter (t1_M_fn M t1_ShelfTerm.gen) (m + 1) x := by
  intro m
  induction m with
  | zero =>
    intro x
    rfl
  | succ k ih =>
    intro x
    change t1_M_fn M (t1_rightPow (Nat.succ k)) (t1_descComp M k x) =
      t1_iter (t1_M_fn M t1_ShelfTerm.gen) (k + 2) x
    rw [ih x]
    exact t1_rightPow_iter_lift M k x

-- ============================================================================
-- SECTION 2 (Track 2 / LW-303 — 135th Original Module!): Beyond L_8 — Zero-DC
-- Refutation of Period-8 Wraparound L_8(ell_2) != L_0(ell_2) & All-9 Separation
-- ============================================================================

-- Wave 37 Gen-98 — Track 2 (LW-303 [135th Original Lean 4 Module Milestone!], v1.93.0-gen98)
-- Beyond finite Laver table L_8: 4-line zero-DC refutation of period-8 wraparound
-- L_8(ℓ_2) ≠ L_0(ℓ_2) (L_8(κ_2) = L_7(κ_3) > κ_3 = L_0(κ_2))
-- & complete pairwise separation of all nine left-powers L_0(ℓ_2), ..., L_8(ℓ_2)
-- inside Track 2 (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2, zero DC, zero AC).
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

set_option genInjectivity false in
/-- Abstract interface for left-associated Laver powers `L_0 = ℓ_2`,
    `L_{m+1} = L_m ⋆ ℓ_2` inside `(V_{λ+3}, ∈)` / `M_2`, including
    zero-fixed-ordinal rigidity on `[crit(L_m), λ)`. -/
inductive t2_Laver9Sys (Ord : Type) : Type where
  | mk :
      (ltOrd : Ord → Ord → Prop) →
      (leOrd : Ord → Ord → Prop) →
      (lam : Ord) →
      (kappa : Nat → Ord) →
      (L : Nat → Ord → Ord) →
      (crit : Nat → Ord) →
      (lt_irrefl : ∀ a, ltOrd a a → False) →
      (lt_trans : ∀ a b c, ltOrd a b → ltOrd b c → ltOrd a c) →
      (lt_imp_le : ∀ a b, ltOrd a b → leOrd a b) →
      (kappa_strict_mono : ∀ m n, Nat.lt m n → ltOrd (kappa m) (kappa n)) →
      (kappa_lt_lam : ∀ n, ltOrd (kappa n) lam) →
      (crit_zero : crit 0 = kappa 0) →
      (L0_kappa : ∀ n, L 0 (kappa n) = kappa (n + 1)) →
      (crit_succ : ∀ m, crit (m + 1) = L m (kappa 0)) →
      (L_fix_below : ∀ m α, ltOrd α (crit m) → L m α = α) →
      (L_moves_interval : ∀ m γ, leOrd (crit m) γ → ltOrd γ lam → ltOrd γ (L m γ)) →
      (L_equiv : ∀ m α, L (m + 1) (L m α) = L m (L 0 α)) →
      (L_strict_mono : ∀ m α β, ltOrd α β → ltOrd (L m α) (L m β)) →
      t2_Laver9Sys Ord

/-- Helper: `a < b → a ≠ b`. -/
theorem t2_ne_of_lt {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (lt_irrefl : ∀ x, ltOrd x x → False) {a b : Ord} (h : ltOrd a b) :
    a = b → False := by
  intro heq
  rw [heq] at h
  exact lt_irrefl b h

/-- Helper: `a < b → b ≠ a`. -/
theorem t2_ne_of_gt {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (lt_irrefl : ∀ x, ltOrd x x → False) {a b : Ord} (h : ltOrd a b) :
    b = a → False := by
  intro heq
  rw [← heq] at h
  exact lt_irrefl b h

/-- Helper: `crit` equality follows from pointwise equality of `L i` and `L j`
    via `crit_succ` when both indices are `≥ 1` — even simpler, pass `crit_ext` or
    compare values directly! Here we bundle the `L_0..L_7` table derived solely
    from `t2_Laver9Sys`. -/
theorem t2_table_0_to_7 {Ord : Type} (lp : t2_Laver9Sys Ord) :
    match lp with
    | t2_Laver9Sys.mk ltOrd _ _ kappa L crit _ _ _ _ _ _ _ _ _ _ _ _ =>
        (crit 0 = kappa 0 ∧ L 0 (kappa 0) = kappa 1 ∧ L 0 (kappa 1) = kappa 2 ∧ L 0 (kappa 2) = kappa 3) ∧
        (crit 1 = kappa 1 ∧ L 1 (kappa 0) = kappa 0 ∧ L 1 (kappa 1) = kappa 2 ∧ L 1 (kappa 2) = kappa 3) ∧
        (crit 2 = kappa 0 ∧ L 2 (kappa 0) = kappa 2 ∧ L 2 (kappa 2) = kappa 3 ∧
          ltOrd (kappa 2) (L 2 (kappa 1)) ∧ ltOrd (L 2 (kappa 1)) (kappa 3)) ∧
        (crit 3 = kappa 2 ∧ L 3 (kappa 0) = kappa 0 ∧ L 3 (kappa 1) = kappa 1 ∧ L 3 (kappa 2) = L 2 (kappa 1)) ∧
        (crit 4 = kappa 0 ∧ L 4 (kappa 0) = kappa 1 ∧ L 4 (kappa 1) = L 2 (kappa 1)) ∧
        (crit 5 = kappa 1 ∧ L 5 (kappa 0) = kappa 0 ∧ L 5 (kappa 1) = L 2 (kappa 1)) ∧
        (crit 6 = kappa 0 ∧ L 6 (kappa 0) = L 2 (kappa 1)) ∧
        (crit 7 = L 2 (kappa 1)) := by
  cases lp with
  | mk ltOrd _ _ kappa L crit _ _ _ kappa_strict_mono _ crit_zero L0_kappa crit_succ L_fix_below _ L_equiv L_strict_mono =>
      have hc1 : crit 1 = kappa 1 := (crit_succ 0).trans (L0_kappa 0)
      have hL1_0 : L 1 (kappa 0) = kappa 0 :=
        L_fix_below 1 (kappa 0) (by rw [hc1]; exact kappa_strict_mono 0 1 Nat.le.refl)
      have hL1_1 : L 1 (kappa 1) = kappa 2 := by
        have h := L_equiv 0 (kappa 0); rw [L0_kappa 0, L0_kappa 1] at h; exact h
      have hL1_2 : L 1 (kappa 2) = kappa 3 := by
        have h := L_equiv 0 (kappa 1); rw [L0_kappa 1, L0_kappa 2] at h; exact h
      have hc2 : crit 2 = kappa 0 := (crit_succ 1).trans hL1_0
      have hL2_0 : L 2 (kappa 0) = kappa 2 := by
        have h := L_equiv 1 (kappa 0); rw [hL1_0, L0_kappa 0, hL1_1] at h; exact h
      have hL2_2 : L 2 (kappa 2) = kappa 3 := by
        have h := L_equiv 1 (kappa 1); rw [hL1_1, L0_kappa 1, hL1_2] at h; exact h
      have hmu_gt : ltOrd (kappa 2) (L 2 (kappa 1)) := by
        have h := L_strict_mono 2 (kappa 0) (kappa 1) (kappa_strict_mono 0 1 Nat.le.refl)
        rw [hL2_0] at h; exact h
      have hmu_lt : ltOrd (L 2 (kappa 1)) (kappa 3) := by
        have h := L_strict_mono 2 (kappa 1) (kappa 2) (kappa_strict_mono 1 2 (Nat.succ_le_succ Nat.le.refl))
        rw [hL2_2] at h; exact h
      have hc3 : crit 3 = kappa 2 := (crit_succ 2).trans hL2_0
      have hL3_0 : L 3 (kappa 0) = kappa 0 :=
        L_fix_below 3 (kappa 0) (by rw [hc3]; exact kappa_strict_mono 0 2 (Nat.succ_le_succ (Nat.zero_le 1)))
      have hL3_1 : L 3 (kappa 1) = kappa 1 :=
        L_fix_below 3 (kappa 1) (by rw [hc3]; exact kappa_strict_mono 1 2 (Nat.succ_le_succ Nat.le.refl))
      have hL3_2 : L 3 (kappa 2) = L 2 (kappa 1) := by
        have h := L_equiv 2 (kappa 0); rw [hL2_0, L0_kappa 0] at h; exact h
      have hc4 : crit 4 = kappa 0 := (crit_succ 3).trans hL3_0
      have hL4_0 : L 4 (kappa 0) = kappa 1 := by
        have h := L_equiv 3 (kappa 0); rw [hL3_0, L0_kappa 0, hL3_1] at h; exact h
      have hL4_1 : L 4 (kappa 1) = L 2 (kappa 1) := by
        have h := L_equiv 3 (kappa 1); rw [hL3_1, L0_kappa 1, hL3_2] at h; exact h
      have hc5 : crit 5 = kappa 1 := (crit_succ 4).trans hL4_0
      have hL5_0 : L 5 (kappa 0) = kappa 0 :=
        L_fix_below 5 (kappa 0) (by rw [hc5]; exact kappa_strict_mono 0 1 Nat.le.refl)
      have hL5_1 : L 5 (kappa 1) = L 2 (kappa 1) := by
        have h := L_equiv 4 (kappa 0); rw [hL4_0, L0_kappa 0, hL4_1] at h; exact h
      have hc6 : crit 6 = kappa 0 := (crit_succ 5).trans hL5_0
      have hL6_0 : L 6 (kappa 0) = L 2 (kappa 1) := by
        have h := L_equiv 5 (kappa 0); rw [hL5_0, L0_kappa 0, hL5_1] at h; exact h
      have hc7 : crit 7 = L 2 (kappa 1) := (crit_succ 6).trans hL6_0
      exact And.intro (And.intro crit_zero (And.intro (L0_kappa 0) (And.intro (L0_kappa 1) (L0_kappa 2))))
        (And.intro (And.intro hc1 (And.intro hL1_0 (And.intro hL1_1 hL1_2)))
          (And.intro (And.intro hc2 (And.intro hL2_0 (And.intro hL2_2 (And.intro hmu_gt hmu_lt))))
            (And.intro (And.intro hc3 (And.intro hL3_0 (And.intro hL3_1 hL3_2)))
              (And.intro (And.intro hc4 (And.intro hL4_0 hL4_1))
                (And.intro (And.intro hc5 (And.intro hL5_0 hL5_1))
                  (And.intro (And.intro hc6 hL6_0) hc7))))))

/-- Theorem 1 (LW-303): `L_7` fixes `κ_0`, `κ_1`, and `κ_2` pointwise
    (since `κ_0 < κ_1 < κ_2 < μ_* = crit(L_7)`). -/
theorem t2_lw303_L7_fixes_k0_k1_k2 {Ord : Type} (lp : t2_Laver9Sys Ord) :
    match lp with
    | t2_Laver9Sys.mk ltOrd _ _ kappa L crit _ _ _ _ _ _ _ _ _ _ _ _ =>
        ltOrd (kappa 2) (crit 7) ∧
        ltOrd (crit 7) (kappa 3) ∧
        L 7 (kappa 0) = kappa 0 ∧
        L 7 (kappa 1) = kappa 1 ∧
        L 7 (kappa 2) = kappa 2 := by
  have ht := t2_table_0_to_7 lp
  cases lp with
  | mk ltOrd _ _ kappa L crit _ lt_trans _ kappa_strict_mono _ _ _ _ L_fix_below _ _ _ =>
      match ht with
      | And.intro _ (And.intro _ (And.intro (And.intro _ (And.intro _ (And.intro _ (And.intro hmu_gt hmu_lt))))
          (And.intro _ (And.intro _ (And.intro _ (And.intro _ hc7)))))) =>
          have h2_lt : ltOrd (kappa 2) (crit 7) := by rw [hc7]; exact hmu_gt
          have h_lt3 : ltOrd (crit 7) (kappa 3) := by rw [hc7]; exact hmu_lt
          have h1_lt : ltOrd (kappa 1) (crit 7) :=
            lt_trans (kappa 1) (kappa 2) (crit 7) (kappa_strict_mono 1 2 (Nat.succ_le_succ Nat.le.refl)) h2_lt
          have h0_lt : ltOrd (kappa 0) (crit 7) :=
            lt_trans (kappa 0) (kappa 1) (crit 7) (kappa_strict_mono 0 1 Nat.le.refl) h1_lt
          exact And.intro h2_lt (And.intro h_lt3
            (And.intro (L_fix_below 7 (kappa 0) h0_lt)
              (And.intro (L_fix_below 7 (kappa 1) h1_lt)
                (L_fix_below 7 (kappa 2) h2_lt))))

/-- Theorem 2 (LW-303): Exact action of `L_8` on `crit`, `κ_0`, `κ_1`, and `κ_2`:
    `crit(L_8) = κ_0`, `L_8(κ_0) = κ_1`, `L_8(κ_1) = κ_2`, `L_8(κ_2) = L_7(κ_3)`. -/
theorem t2_lw303_L8_table {Ord : Type} (lp : t2_Laver9Sys Ord) :
    match lp with
    | t2_Laver9Sys.mk _ _ _ kappa L crit _ _ _ _ _ _ _ _ _ _ _ _ =>
        crit 8 = kappa 0 ∧
        L 8 (kappa 0) = kappa 1 ∧
        L 8 (kappa 1) = kappa 2 ∧
        L 8 (kappa 2) = L 7 (kappa 3) := by
  have h7 := t2_lw303_L7_fixes_k0_k1_k2 lp
  cases lp with
  | mk _ _ _ kappa L crit _ _ _ _ _ _ L0_kappa crit_succ _ _ L_equiv _ =>
      match h7 with
      | And.intro _ (And.intro _ (And.intro h7_0 (And.intro h7_1 h7_2))) =>
          have hc8 : crit 8 = kappa 0 := (crit_succ 7).trans h7_0
          have h8_0 : L 8 (kappa 0) = kappa 1 := by
            have h := L_equiv 7 (kappa 0); rw [h7_0, L0_kappa 0, h7_1] at h; exact h
          have h8_1 : L 8 (kappa 1) = kappa 2 := by
            have h := L_equiv 7 (kappa 1); rw [h7_1, L0_kappa 1, h7_2] at h; exact h
          have h8_2 : L 8 (kappa 2) = L 7 (kappa 3) := by
            have h := L_equiv 7 (kappa 2); rw [h7_2, L0_kappa 2] at h; exact h
          exact And.intro hc8 (And.intro h8_0 (And.intro h8_1 h8_2))

/-- Theorem 3 (LW-303): Zero-fixed-ordinal rigidity forces
    `L_0(κ_2) = κ_3 < L_7(κ_3) = L_8(κ_2)`. -/
theorem t2_lw303_L0_lt_L8_at_k2 {Ord : Type} (lp : t2_Laver9Sys Ord) :
    match lp with
    | t2_Laver9Sys.mk ltOrd _ _ kappa L _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        L 0 (kappa 2) = kappa 3 ∧
        ltOrd (kappa 3) (L 7 (kappa 3)) ∧
        ltOrd (L 0 (kappa 2)) (L 8 (kappa 2)) := by
  have h7 := t2_lw303_L7_fixes_k0_k1_k2 lp
  have h8 := t2_lw303_L8_table lp
  cases lp with
  | mk ltOrd _ _ kappa L _ _ _ lt_imp_le _ kappa_lt_lam _ L0_kappa _ _ L_moves_interval _ _ =>
      match h7 with
      | And.intro _ (And.intro h_c7_lt3 _) =>
          match h8 with
          | And.intro _ (And.intro _ (And.intro _ h8_2)) =>
              have h_rig : ltOrd (kappa 3) (L 7 (kappa 3)) :=
                L_moves_interval 7 (kappa 3) (lt_imp_le _ _ h_c7_lt3) (kappa_lt_lam 3)
              have h_sep : ltOrd (L 0 (kappa 2)) (L 8 (kappa 2)) := by
                rw [L0_kappa 2, h8_2]
                exact h_rig
              exact And.intro (L0_kappa 2) (And.intro h_rig h_sep)

/-- Theorem 4 (LW-303): 4-line zero-DC refutation of period-8 wraparound
    `L_8(ℓ_2) ≠ L_0(ℓ_2)`. -/
theorem t2_lw303_refute_period8_wraparound {Ord : Type} (lp : t2_Laver9Sys Ord) :
    match lp with
    | t2_Laver9Sys.mk _ _ _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        (∀ α, L 8 α = L 0 α) → False := by
  have hsep := t2_lw303_L0_lt_L8_at_k2 lp
  cases lp with
  | mk ltOrd _ _ kappa L _ lt_irrefl _ _ _ _ _ _ _ _ _ _ _ =>
      intro hall
      exact t2_ne_of_lt ltOrd lt_irrefl hsep.2.2 (hall (kappa 2)).symm

/-- Theorem 5 (LW-303): Pairwise separation of the 4 odd powers `L_1, L_3, L_5, L_7`
    using explicit witnesses on `{κ_0, κ_1}`. -/
theorem t2_lw303_odd_pairwise_distinct {Ord : Type} (lp : t2_Laver9Sys Ord) :
    match lp with
    | t2_Laver9Sys.mk _ _ _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ((∀ α, L 1 α = L 3 α) → False) ∧
        ((∀ α, L 1 α = L 5 α) → False) ∧
        ((∀ α, L 1 α = L 7 α) → False) ∧
        ((∀ α, L 3 α = L 5 α) → False) ∧
        ((∀ α, L 3 α = L 7 α) → False) ∧
        ((∀ α, L 5 α = L 7 α) → False) := by
  have ht := t2_table_0_to_7 lp
  have h7 := t2_lw303_L7_fixes_k0_k1_k2 lp
  cases lp with
  | mk ltOrd _ _ kappa L _ lt_irrefl lt_trans _ kappa_strict_mono _ _ _ _ _ _ _ _ =>
      match ht with
      | And.intro _ (And.intro (And.intro _ (And.intro _ (And.intro h1_1 _)))
          (And.intro (And.intro _ (And.intro _ (And.intro _ (And.intro hmu_gt _))))
            (And.intro (And.intro _ (And.intro _ (And.intro h3_1 _)))
              (And.intro _ (And.intro (And.intro _ (And.intro _ h5_1)) _))))) =>
          match h7 with
          | And.intro _ (And.intro _ (And.intro _ (And.intro h7_1 _))) =>
              have hk12 : ltOrd (kappa 1) (kappa 2) := kappa_strict_mono 1 2 (Nat.succ_le_succ Nat.le.refl)
              have hk1mu : ltOrd (kappa 1) (L 2 (kappa 1)) := lt_trans (kappa 1) (kappa 2) (L 2 (kappa 1)) hk12 hmu_gt
              refine And.intro (fun h => ?_) (And.intro (fun h => ?_) (And.intro (fun h => ?_)
                (And.intro (fun h => ?_) (And.intro (fun h => ?_) (fun h => ?_)))))
              · have heq := h (kappa 1); rw [h1_1, h3_1] at heq; exact t2_ne_of_gt ltOrd lt_irrefl hk12 heq
              · have heq := h (kappa 1); rw [h1_1, h5_1] at heq; exact t2_ne_of_lt ltOrd lt_irrefl hmu_gt heq
              · have heq := h (kappa 1); rw [h1_1, h7_1] at heq; exact t2_ne_of_gt ltOrd lt_irrefl hk12 heq
              · have heq := h (kappa 1); rw [h3_1, h5_1] at heq; exact t2_ne_of_lt ltOrd lt_irrefl hk1mu heq
              · have heq := h (kappa 1); rw [h3_1, h7_1] at heq
                -- Separate L_3 and L_7 at κ_2: L_3(κ_2) = μ_* > κ_2 = L_7(κ_2)
                have h32 : L 3 (kappa 2) = L 2 (kappa 1) := by
                  match ht with
                  | And.intro _ (And.intro _ (And.intro _ (And.intro (And.intro _ (And.intro _ (And.intro _ h32'))) _))) =>
                      exact h32'
                have heq2 := h (kappa 2); rw [h32, h7.2.2.2.2] at heq2
                exact t2_ne_of_gt ltOrd lt_irrefl hmu_gt heq2
              · have heq := h (kappa 1); rw [h5_1, h7_1] at heq; exact t2_ne_of_gt ltOrd lt_irrefl hk1mu heq

/-- Theorem 6 (LW-303): Pairwise separation of the 5 even powers `L_0, L_2, L_4, L_6, L_8`
    using explicit witnesses on `{κ_0, κ_1, κ_2}`. -/
theorem t2_lw303_even_pairwise_distinct {Ord : Type} (lp : t2_Laver9Sys Ord) :
    match lp with
    | t2_Laver9Sys.mk _ _ _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ((∀ α, L 0 α = L 2 α) → False) ∧
        ((∀ α, L 0 α = L 4 α) → False) ∧
        ((∀ α, L 0 α = L 6 α) → False) ∧
        ((∀ α, L 0 α = L 8 α) → False) ∧
        ((∀ α, L 2 α = L 4 α) → False) ∧
        ((∀ α, L 2 α = L 6 α) → False) ∧
        ((∀ α, L 2 α = L 8 α) → False) ∧
        ((∀ α, L 4 α = L 6 α) → False) ∧
        ((∀ α, L 4 α = L 8 α) → False) ∧
        ((∀ α, L 6 α = L 8 α) → False) := by
  have ht := t2_table_0_to_7 lp
  have h8 := t2_lw303_L8_table lp
  have hrig := t2_lw303_L0_lt_L8_at_k2 lp
  cases lp with
  | mk ltOrd _ _ kappa L _ lt_irrefl lt_trans _ kappa_strict_mono _ _ _ _ _ _ _ _ =>
      match ht with
      | And.intro (And.intro _ (And.intro h0_0 (And.intro h0_1 h0_2)))
          (And.intro _ (And.intro (And.intro _ (And.intro h2_0 (And.intro h2_2 (And.intro hmu_gt _))))
            (And.intro _ (And.intro (And.intro _ (And.intro h4_0 h4_1))
              (And.intro _ (And.intro (And.intro _ h6_0) _)))))) =>
          match h8 with
          | And.intro _ (And.intro h8_0 (And.intro h8_1 h8_2)) =>
              have hk12 : ltOrd (kappa 1) (kappa 2) := kappa_strict_mono 1 2 (Nat.succ_le_succ Nat.le.refl)
              have hk1mu : ltOrd (kappa 1) (L 2 (kappa 1)) := lt_trans (kappa 1) (kappa 2) (L 2 (kappa 1)) hk12 hmu_gt
              refine And.intro (fun h => ?_) (And.intro (fun h => ?_) (And.intro (fun h => ?_)
                (And.intro (fun h => ?_) (And.intro (fun h => ?_) (And.intro (fun h => ?_)
                  (And.intro (fun h => ?_) (And.intro (fun h => ?_) (And.intro (fun h => ?_) (fun h => ?_)))))))))
              · have e := h (kappa 0); rw [h0_0, h2_0] at e; exact t2_ne_of_lt ltOrd lt_irrefl hk12 e
              · have e := h (kappa 1); rw [h0_1, h4_1] at e; exact t2_ne_of_lt ltOrd lt_irrefl hmu_gt e
              · have e := h (kappa 0); rw [h0_0, h6_0] at e; exact t2_ne_of_lt ltOrd lt_irrefl hk1mu e
              · have e := h (kappa 2); rw [h0_2, h8_2] at e; exact t2_ne_of_lt ltOrd lt_irrefl hrig.2.1 e
              · have e := h (kappa 0); rw [h2_0, h4_0] at e; exact t2_ne_of_gt ltOrd lt_irrefl hk12 e
              · have e := h (kappa 0); rw [h2_0, h6_0] at e; exact t2_ne_of_lt ltOrd lt_irrefl hmu_gt e
              · have e := h (kappa 0); rw [h2_0, h8_0] at e; exact t2_ne_of_gt ltOrd lt_irrefl hk12 e
              · have e := h (kappa 0); rw [h4_0, h6_0] at e; exact t2_ne_of_lt ltOrd lt_irrefl hk1mu e
              · have e := h (kappa 1); rw [h4_1, h8_1] at e; exact t2_ne_of_gt ltOrd lt_irrefl hmu_gt e
              · have e := h (kappa 0); rw [h6_0, h8_0] at e; exact t2_ne_of_gt ltOrd lt_irrefl hk1mu e

/-- Theorem 7 (LW-303): Every even power `e ∈ {0,2,4,6,8}` differs from every
    odd power `o ∈ {1,3,5,7}` at `κ_0` (`L_e(κ_0) > κ_0 = L_o(κ_0)`). -/
theorem t2_lw303_even_ne_odd {Ord : Type} (lp : t2_Laver9Sys Ord) :
    match lp with
    | t2_Laver9Sys.mk _ _ _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ∀ (e o : Nat),
          (e = 0 ∨ e = 2 ∨ e = 4 ∨ e = 6 ∨ e = 8) →
          (o = 1 ∨ o = 3 ∨ o = 5 ∨ o = 7) →
          (∀ α, L e α = L o α) → False := by
  have ht := t2_table_0_to_7 lp
  have h7 := t2_lw303_L7_fixes_k0_k1_k2 lp
  have h8 := t2_lw303_L8_table lp
  cases lp with
  | mk ltOrd _ _ kappa L _ lt_irrefl lt_trans _ kappa_strict_mono _ _ _ _ _ _ _ _ =>
      match ht with
      | And.intro (And.intro _ (And.intro h0_0 _))
          (And.intro (And.intro _ (And.intro h1_0 _))
            (And.intro (And.intro _ (And.intro h2_0 (And.intro _ (And.intro hmu_gt _))))
              (And.intro (And.intro _ (And.intro h3_0 _))
                (And.intro (And.intro _ (And.intro h4_0 _))
                  (And.intro (And.intro _ (And.intro h5_0 _))
                    (And.intro (And.intro _ h6_0) _)))))) =>
          match h7 with
          | And.intro _ (And.intro _ (And.intro h7_0 _)) =>
              match h8 with
              | And.intro _ (And.intro h8_0 _) =>
                  have hk01 : ltOrd (kappa 0) (kappa 1) := kappa_strict_mono 0 1 Nat.le.refl
                  have hk02 : ltOrd (kappa 0) (kappa 2) := kappa_strict_mono 0 2 (Nat.succ_le_succ (Nat.zero_le 1))
                  have hk0mu : ltOrd (kappa 0) (L 2 (kappa 1)) := lt_trans (kappa 0) (kappa 2) (L 2 (kappa 1)) hk02 hmu_gt
                  intro e o he ho hall
                  have h_o0 : L o (kappa 0) = kappa 0 := by
                    match ho with
                    | Or.inl h => rw [h]; exact h1_0
                    | Or.inr (Or.inl h) => rw [h]; exact h3_0
                    | Or.inr (Or.inr (Or.inl h)) => rw [h]; exact h5_0
                    | Or.inr (Or.inr (Or.inr h)) => rw [h]; exact h7_0
                  have h_e0_gt : ltOrd (kappa 0) (L e (kappa 0)) := by
                    match he with
                    | Or.inl h => rw [h, h0_0]; exact hk01
                    | Or.inr (Or.inl h) => rw [h, h2_0]; exact hk02
                    | Or.inr (Or.inr (Or.inl h)) => rw [h, h4_0]; exact hk01
                    | Or.inr (Or.inr (Or.inr (Or.inl h))) => rw [h, h6_0]; exact hk0mu
                    | Or.inr (Or.inr (Or.inr (Or.inr h))) => rw [h, h8_0]; exact hk01
                  have h_eq : L e (kappa 0) = kappa 0 := (hall (kappa 0)).trans h_o0
                  exact t2_ne_of_gt ltOrd lt_irrefl h_e0_gt h_eq

/-- Theorem 8 (LW-303): Complete pairwise separation of all nine left-powers:
    `∀ i j : Nat, i < j → j ≤ 8 → (∀ α, L i α = L j α) → False`. -/
theorem t2_lw303_all9_pairwise_distinct {Ord : Type} (lp : t2_Laver9Sys Ord) :
    match lp with
    | t2_Laver9Sys.mk _ _ _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ∀ (i j : Nat), Nat.lt i j → Nat.le j 8 → (∀ α, L i α = L j α) → False := by
  have hodd := t2_lw303_odd_pairwise_distinct lp
  have heven := t2_lw303_even_pairwise_distinct lp
  have heo := t2_lw303_even_ne_odd lp
  cases lp with
  | mk _ _ _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have h_sym : ∀ (a b : Nat), (∀ α, L a α = L b α) → (∀ α, L b α = L a α) :=
        fun _ _ h α => (h α).symm
      intro i j hij hj hall
      -- Case-split on j ≤ 8 via decidable equality on 0..8
      have h_cases : ∀ n, Nat.le n 8 →
          n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by
        intro n hn
        match n with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr (Or.inl rfl)
        | 2 => exact Or.inr (Or.inr (Or.inl rfl))
        | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        | 8 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
        | n + 9 =>
            have h_bad : Nat.le 9 8 := Nat.le_trans (Nat.le_add_left 9 n) hn
            exact False.elim (Nat.not_succ_le_self 8 h_bad)
      have hi_le : Nat.le i 8 := Nat.le_trans (Nat.le_of_lt hij) hj
      have hne_ij : i = j → False := fun heq => by rw [heq] at hij; exact Nat.lt_irrefl j hij
      have h_pair_dist : ∀ (a b : Nat),
          (a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8) →
          (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8) →
          (a = b → False) → (∀ α, L a α = L b α) → False := by
        intro a b ha hb hne hab
        match ha with
        | Or.inl h1 =>
            rw [h1] at hne hab
            match hb with
            | Or.inl h2 => rw [h2] at hne; exact hne rfl
            | Or.inr (Or.inl h2) => rw [h2] at hab; exact heven.1 hab
            | Or.inr (Or.inr (Or.inl h2)) => rw [h2] at hab; exact heven.2.1 hab
            | Or.inr (Or.inr (Or.inr (Or.inl h2))) => rw [h2] at hab; exact heven.2.2.1 hab
            | Or.inr (Or.inr (Or.inr (Or.inr h2))) => rw [h2] at hab; exact heven.2.2.2.1 hab
        | Or.inr (Or.inl h1) =>
            rw [h1] at hne hab
            match hb with
            | Or.inl h2 => rw [h2] at hab; exact heven.1 (h_sym _ _ hab)
            | Or.inr (Or.inl h2) => rw [h2] at hne; exact hne rfl
            | Or.inr (Or.inr (Or.inl h2)) => rw [h2] at hab; exact heven.2.2.2.2.1 hab
            | Or.inr (Or.inr (Or.inr (Or.inl h2))) => rw [h2] at hab; exact heven.2.2.2.2.2.1 hab
            | Or.inr (Or.inr (Or.inr (Or.inr h2))) => rw [h2] at hab; exact heven.2.2.2.2.2.2.1 hab
        | Or.inr (Or.inr (Or.inl h1)) =>
            rw [h1] at hne hab
            match hb with
            | Or.inl h2 => rw [h2] at hab; exact heven.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inl h2) => rw [h2] at hab; exact heven.2.2.2.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inr (Or.inl h2)) => rw [h2] at hne; exact hne rfl
            | Or.inr (Or.inr (Or.inr (Or.inl h2))) => rw [h2] at hab; exact heven.2.2.2.2.2.2.2.1 hab
            | Or.inr (Or.inr (Or.inr (Or.inr h2))) => rw [h2] at hab; exact heven.2.2.2.2.2.2.2.2.1 hab
        | Or.inr (Or.inr (Or.inr (Or.inl h1))) =>
            rw [h1] at hne hab
            match hb with
            | Or.inl h2 => rw [h2] at hab; exact heven.2.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inl h2) => rw [h2] at hab; exact heven.2.2.2.2.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inr (Or.inl h2)) => rw [h2] at hab; exact heven.2.2.2.2.2.2.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inr (Or.inr (Or.inl h2))) => rw [h2] at hne; exact hne rfl
            | Or.inr (Or.inr (Or.inr (Or.inr h2))) => rw [h2] at hab; exact heven.2.2.2.2.2.2.2.2.2 hab
        | Or.inr (Or.inr (Or.inr (Or.inr h1))) =>
            rw [h1] at hne hab
            match hb with
            | Or.inl h2 => rw [h2] at hab; exact heven.2.2.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inl h2) => rw [h2] at hab; exact heven.2.2.2.2.2.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inr (Or.inl h2)) => rw [h2] at hab; exact heven.2.2.2.2.2.2.2.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inr (Or.inr (Or.inl h2))) => rw [h2] at hab; exact heven.2.2.2.2.2.2.2.2.2 (h_sym _ _ hab)
            | Or.inr (Or.inr (Or.inr (Or.inr h2))) => rw [h2] at hne; exact hne rfl
      have h_odd_dist : ∀ (a b : Nat),
          (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) →
          (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7) →
          (a = b → False) → (∀ α, L a α = L b α) → False := by
        intro a b ha hb hne hab
        match ha with
        | Or.inl h1 =>
            rw [h1] at hne hab
            match hb with
            | Or.inl h2 => rw [h2] at hne; exact hne rfl
            | Or.inr (Or.inl h2) => rw [h2] at hab; exact hodd.1 hab
            | Or.inr (Or.inr (Or.inl h2)) => rw [h2] at hab; exact hodd.2.1 hab
            | Or.inr (Or.inr (Or.inr h2)) => rw [h2] at hab; exact hodd.2.2.1 hab
        | Or.inr (Or.inl h1) =>
            rw [h1] at hne hab
            match hb with
            | Or.inl h2 => rw [h2] at hab; exact hodd.1 (h_sym _ _ hab)
            | Or.inr (Or.inl h2) => rw [h2] at hne; exact hne rfl
            | Or.inr (Or.inr (Or.inl h2)) => rw [h2] at hab; exact hodd.2.2.2.1 hab
            | Or.inr (Or.inr (Or.inr h2)) => rw [h2] at hab; exact hodd.2.2.2.2.1 hab
        | Or.inr (Or.inr (Or.inl h1)) =>
            rw [h1] at hne hab
            match hb with
            | Or.inl h2 => rw [h2] at hab; exact hodd.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inl h2) => rw [h2] at hab; exact hodd.2.2.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inr (Or.inl h2)) => rw [h2] at hne; exact hne rfl
            | Or.inr (Or.inr (Or.inr h2)) => rw [h2] at hab; exact hodd.2.2.2.2.2 hab
        | Or.inr (Or.inr (Or.inr h1)) =>
            rw [h1] at hne hab
            match hb with
            | Or.inl h2 => rw [h2] at hab; exact hodd.2.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inl h2) => rw [h2] at hab; exact hodd.2.2.2.2.1 (h_sym _ _ hab)
            | Or.inr (Or.inr (Or.inl h2)) => rw [h2] at hab; exact hodd.2.2.2.2.2 (h_sym _ _ hab)
            | Or.inr (Or.inr (Or.inr h2)) => rw [h2] at hne; exact hne rfl
      have h_split : ∀ n, Nat.le n 8 →
          (n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8) ∨ (n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7) := by
        intro n hn
        match h_cases n hn with
        | Or.inl h => exact Or.inl (Or.inl h)
        | Or.inr (Or.inl h) => exact Or.inr (Or.inl h)
        | Or.inr (Or.inr (Or.inl h)) => exact Or.inl (Or.inr (Or.inl h))
        | Or.inr (Or.inr (Or.inr (Or.inl h))) => exact Or.inr (Or.inr (Or.inl h))
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) => exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) => exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) => exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))) => exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
      match h_split i hi_le, h_split j hj with
      | Or.inl hi, Or.inl hj' => exact h_pair_dist i j hi hj' hne_ij hall
      | Or.inr hi, Or.inr hj' => exact h_odd_dist i j hi hj' hne_ij hall
      | Or.inl hi, Or.inr hj' => exact heo i j hi hj' hall
      | Or.inr hi, Or.inl hj' => exact heo j i hj' hi (h_sym i j hall)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-304): Faithful Representation of Richard Thompson's
-- Infinite Monoid F^+ & Ascending Normal Form Inside Every rBC Shelf
-- ============================================================================

-- Wave 37 Gen-98 — Track 3 (`LW-304`, `v1.93.0-gen98`)
-- Exact Faithful Representation of Richard Thompson's Infinite Monoid
-- `F^+ = ⟨R_0, R_1, R_2, ... | R_{b+1} ∘ R_a = R_a ∘ R_b (0 ≤ a ≤ b)⟩`
-- & Non-Abelianness `R_1 ∘ R_0 ≢ R_0 ∘ R_1` Inside Every `rBC` Critical-Tower Shelf.
--
-- Standalone Lean 4 (`v4.36.0`), zero imports, zero axioms (`[]`).


/-- Pure zero-axiom iteration helper. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | Nat.zero, x => x
  | Nat.succ k, x => f (t3_iter f k x)

/-- Pure zero-axiom left cancellation for `Nat` addition. -/
theorem t3_add_left_cancel : ∀ (a b c : Nat), a + b = a + c → b = c
  | Nat.zero, b, c, h => by
    have hb : 0 + b = b := Nat.zero_add b
    have hc : 0 + c = c := Nat.zero_add c
    rw [hb, hc] at h
    exact h
  | Nat.succ a', b, c, h => by
    have h1 : Nat.succ (a' + b) = Nat.succ (a' + c) := by
      have hl : Nat.succ a' + b = Nat.succ (a' + b) := Nat.succ_add a' b
      have hr : Nat.succ a' + c = Nat.succ (a' + c) := Nat.succ_add a' c
      rw [← hl, ← hr]
      exact h
    exact t3_add_left_cancel a' b c (Nat.succ.inj h1)

/-- Pure zero-axiom helper: `a ≤ b → ∃ d, a + d = b`. -/
theorem t3_exists_add_of_le : ∀ (a b : Nat), a ≤ b → ∃ d : Nat, a + d = b
  | Nat.zero, b, _ => ⟨b, Nat.zero_add b⟩
  | Nat.succ a', Nat.zero, h => False.elim (Nat.not_succ_le_zero a' h)
  | Nat.succ a', Nat.succ b', h =>
    match t3_exists_add_of_le a' b' (Nat.le_of_succ_le_succ h) with
    | ⟨d, hd⟩ =>
      ⟨d, by
        have hl : Nat.succ a' + d = Nat.succ (a' + d) := Nat.succ_add a' d
        rw [hl, hd]⟩

/-- Action of Thompson generator `R_a` on critical spine index `n : Nat`:
    fixes `n < a`, increments `n ≥ a`. -/
def t3_step (a n : Nat) : Nat :=
  match Nat.decLt n a with
  | Decidable.isTrue _ => n
  | Decidable.isFalse _ => Nat.succ n

/-- Evaluation of a positive Thompson word `w : List Nat` on spine index `n`
    (right-to-left composition: `a :: bs` represents `R_a ∘ eval bs`). -/
def t3_evalWord : List Nat → Nat → Nat
  | [], n => n
  | a :: bs, n => t3_step a (t3_evalWord bs n)

/-- Predicate asserting a word `w : List Nat` is in ascending normal form. -/
def t3_IsAsc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ t3_IsAsc (b :: rest)

/-- Thompson rewrite insertion: inserts `b` on the left of an ascending word
    using `R_{b'+1} ∘ R_a → R_a ∘ R_{b'}` whenever `a ≤ b'`. -/
def t3_insertAscAux : List Nat → Nat → List Nat
  | [], b => [b]
  | a :: bs, b =>
    match b.ble a with
    | true => b :: a :: bs
    | false =>
      match b with
      | Nat.zero => 0 :: a :: bs
      | Nat.succ b' => a :: t3_insertAscAux bs b'

def t3_insertAsc (b : Nat) (bs : List Nat) : List Nat :=
  t3_insertAscAux bs b

/-- Normalize any positive Thompson word to ascending normal form. -/
def t3_normalize : List Nat → List Nat
  | [] => []
  | b :: bs => t3_insertAsc b (t3_normalize bs)

set_option genInjectivity false in
/-- Abstract pure-`ZF` model of an `rBC` embedding `h_0 : V_{λ_min+3} ≺ V_{λ_min+3}`
    with right-associated Laver climbs `R_n := h_0^n(h_0 ↾ V_{λ̃+2})`,
    elementarity shift law, Dehornoy semi-braid law, and critical spine `κ`. -/
inductive t3_ThompsonShelfModel : Type 1 where
  | mk
      (Dom : Type)
      (R : Nat → Dom → Dom)
      (app : Nat → Nat → Nat)
      (h_elem_shift : ∀ a u v : Nat, app (a + u) (a + v) = a + app u v)
      (app_zero : ∀ d : Nat, app 0 d = Nat.succ d)
      (dehornoy_semi_braid : ∀ (a b : Nat) (x : Dom),
        R (app a b) (R a x) = R a (R b x))
      (κ : Nat → Dom)
      (κ_inj : ∀ m n : Nat, κ m = κ n → m = n)
      (R_on_κ : ∀ a n : Nat, R a (κ n) = κ (t3_step a n))

/-- Helper: `t3_step a n = n` when `n < a`. -/
theorem t3_step_of_lt (a n : Nat) (h : n < a) : t3_step a n = n := by
  unfold t3_step
  match Nat.decLt n a with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse hneg => exact False.elim (hneg h)

/-- Helper: `t3_step a n = Nat.succ n` when `a ≤ n`. -/
theorem t3_step_of_ge (a n : Nat) (h : a ≤ n) : t3_step a n = Nat.succ n := by
  unfold t3_step
  match Nat.decLt n a with
  | Decidable.isTrue hlt =>
    exact False.elim (Nat.not_lt_of_ge h hlt)
  | Decidable.isFalse _ => rfl

/-- Helper: `t3_iter (t3_step a) p n = n` when `n < a`. -/
theorem t3_step_iter_lt (a p n : Nat) (h : n < a) :
    t3_iter (t3_step a) p n = n := by
  induction p with
  | zero => rfl
  | succ p' ih =>
    show t3_step a (t3_iter (t3_step a) p' n) = n
    rw [ih, t3_step_of_lt a n h]

/-- Helper: `t3_iter (t3_step a) p a = a + p`. -/
theorem t3_step_iter_self (a p : Nat) :
    t3_iter (t3_step a) p a = a + p := by
  induction p with
  | zero => rfl
  | succ p' ih =>
    show t3_step a (t3_iter (t3_step a) p' a) = a + Nat.succ p'
    rw [ih, t3_step_of_ge a (a + p') (Nat.le_add_right a p')]
    rfl

/-- Theorem 1 (`LW-304` Part 1a — Shift-Shelf Law):
    For all `a ≤ b`, `R_a ⋆ R_b = R_{b+1}` (derived from `h_elem_shift` + `app_zero`). -/
theorem t3_shift_shelf_law (M : t3_ThompsonShelfModel) :
    match M with
    | t3_ThompsonShelfModel.mk _ _ app _ _ _ _ _ _ =>
      ∀ a b : Nat, a ≤ b → app a b = Nat.succ b := by
  match M with
  | t3_ThompsonShelfModel.mk _ _ app h_elem_shift app_zero _ _ _ _ =>
    intro a b hab
    match t3_exists_add_of_le a b hab with
    | ⟨d, hd⟩ =>
      have h0 : a + 0 = a := Nat.add_zero a
      have h1 := h_elem_shift a 0 d
      rw [h0, hd, app_zero d] at h1
      rw [h1]
      exact congrArg Nat.succ hd

/-- Theorem 2 (`LW-304` Part 1b — Richard Thompson's Infinite Monoid Relations):
    `∀ a b, a ≤ b → ∀ x, (R_{b+1} ∘ R_a)(x) = (R_a ∘ R_b)(x)`. -/
theorem t3_thompson_relation (M : t3_ThompsonShelfModel) :
    match M with
    | t3_ThompsonShelfModel.mk Dom R _ _ _ _ _ _ _ =>
      ∀ a b : Nat, a ≤ b → ∀ x : Dom, R (Nat.succ b) (R a x) = R a (R b x) := by
  match M with
  | t3_ThompsonShelfModel.mk Dom R app h_elem_shift app_zero dehornoy_semi_braid κ κ_inj R_on_κ =>
    intro a b hab x
    have happ : app a b = Nat.succ b :=
      t3_shift_shelf_law
        (t3_ThompsonShelfModel.mk Dom R app h_elem_shift app_zero
          dehornoy_semi_braid κ κ_inj R_on_κ)
        a b hab
    rw [← happ]
    exact dehornoy_semi_braid a b x

/-- Theorem 3 (`LW-304` Part 1c — Strict Non-Abelianness):
    `(R_1 ∘ R_0)(κ_0) = κ_2`, `(R_0 ∘ R_1)(κ_0) = κ_1`, and `R_1 ∘ R_0 ≢ R_0 ∘ R_1`. -/
theorem t3_non_abelian_R0_R1 (M : t3_ThompsonShelfModel) :
    match M with
    | t3_ThompsonShelfModel.mk _ R _ _ _ _ κ _ _ =>
      R 1 (R 0 (κ 0)) = κ 2 ∧
      R 0 (R 1 (κ 0)) = κ 1 ∧
      R 1 (R 0 (κ 0)) ≠ R 0 (R 1 (κ 0)) := by
  match M with
  | t3_ThompsonShelfModel.mk _ R _ _ _ _ κ κ_inj R_on_κ =>
    have h1 : R 1 (R 0 (κ 0)) = κ 2 := by
      rw [R_on_κ 0 0, t3_step_of_ge 0 0 Nat.le.refl,
          R_on_κ 1 1, t3_step_of_ge 1 1 Nat.le.refl]
    have h2 : R 0 (R 1 (κ 0)) = κ 1 := by
      rw [R_on_κ 1 0, t3_step_of_lt 1 0 Nat.le.refl,
          R_on_κ 0 0, t3_step_of_ge 0 0 Nat.le.refl]
    refine And.intro h1 (And.intro h2 ?_)
    intro heq
    rw [h1, h2] at heq
    have hnum : (2 : Nat) = 1 := κ_inj 2 1 heq
    exact Nat.noConfusion (Nat.succ.inj hnum)

/-- Theorem 4 (`LW-304` Part 2a — Thompson's Relation on Spine Indices):
    `a ≤ b → ∀ n, t3_step (b + 1) (t3_step a n) = t3_step a (t3_step b n)`. -/
theorem t3_step_thompson (a b n : Nat) (hab : a ≤ b) :
    t3_step (Nat.succ b) (t3_step a n) = t3_step a (t3_step b n) := by
  match Nat.decLt n a with
  | Decidable.isTrue hna =>
    have hnb : n < b := Nat.lt_of_lt_of_le hna hab
    have hnsb : n < Nat.succ b := Nat.lt_succ_of_lt hnb
    rw [t3_step_of_lt a n hna, t3_step_of_lt (Nat.succ b) n hnsb,
        t3_step_of_lt b n hnb, t3_step_of_lt a n hna]
  | Decidable.isFalse hna =>
    have han : a ≤ n := Nat.le_of_not_lt hna
    rw [t3_step_of_ge a n han]
    match Nat.decLt n b with
    | Decidable.isTrue hnb =>
      have hsnsb : Nat.succ n < Nat.succ b := Nat.succ_lt_succ hnb
      rw [t3_step_of_lt (Nat.succ b) (Nat.succ n) hsnsb,
          t3_step_of_lt b n hnb, t3_step_of_ge a n han]
    | Decidable.isFalse hnb =>
      have hbn : b ≤ n := Nat.le_of_not_lt hnb
      have hsbsn : Nat.succ b ≤ Nat.succ n := Nat.succ_le_succ hbn
      have hasn : a ≤ Nat.succ n := Nat.le_trans han (Nat.le.step (Nat.le_refl n))
      rw [t3_step_of_ge (Nat.succ b) (Nat.succ n) hsbsn,
          t3_step_of_ge b n hbn, t3_step_of_ge a (Nat.succ n) hasn]

/-- Helper: `a ≤ b → a.ble b = true` (zero-axiom structural induction). -/
theorem t3_ble_of_le (a b : Nat) (h : a ≤ b) : a.ble b = true := by
  induction a generalizing b with
  | zero => rfl
  | succ a' ih =>
    match b with
    | Nat.zero => exact False.elim (Nat.not_succ_le_zero a' h)
    | Nat.succ b' => exact ih b' (Nat.le_of_succ_le_succ h)

/-- Helper: `a < b → b.ble a = false` (zero-axiom). -/
theorem t3_ble_false_of_lt (a b : Nat) (h : a < b) : b.ble a = false := by
  cases hble : b.ble a with
  | false => rfl
  | true =>
    have hba : b ≤ a := by
      clear h
      induction b generalizing a with
      | zero => exact Nat.zero_le a
      | succ b' ih =>
        match a with
        | Nat.zero => cases hble
        | Nat.succ a' => exact Nat.succ_le_succ (ih a' hble)
    exact False.elim (Nat.not_lt_of_ge hba h)

/-- Helper: `t3_insertAsc b [] = [b]`. -/
theorem t3_insertAsc_nil (b : Nat) : t3_insertAsc b [] = [b] := rfl

/-- Helper: `t3_insertAsc b (a :: bs) = b :: a :: bs` when `b ≤ a`. -/
theorem t3_insertAsc_cons_le (b a : Nat) (bs : List Nat) (h : b ≤ a) :
    t3_insertAsc b (a :: bs) = b :: a :: bs := by
  unfold t3_insertAsc t3_insertAscAux
  rw [t3_ble_of_le b a h]

/-- Helper: `t3_insertAsc (Nat.succ b') (a :: bs) = a :: t3_insertAsc b' bs` when `a ≤ b'`. -/
theorem t3_insertAsc_cons_gt (b' a : Nat) (bs : List Nat) (h : a ≤ b') :
    t3_insertAsc (Nat.succ b') (a :: bs) = a :: t3_insertAsc b' bs := by
  unfold t3_insertAsc
  rw [t3_insertAscAux, t3_ble_false_of_lt a (Nat.succ b') (Nat.lt_succ_of_le h)]

/-- Helper: `t3_insertAsc` preserves `t3_IsAsc`. -/
theorem t3_insertAsc_isAsc (b : Nat) (bs : List Nat) (h : t3_IsAsc bs) :
    t3_IsAsc (t3_insertAsc b bs) := by
  induction bs generalizing b with
  | nil =>
    rw [t3_insertAsc_nil]
    exact True.intro
  | cons a rest ih =>
    match Nat.decLe b a with
    | Decidable.isTrue hba =>
      rw [t3_insertAsc_cons_le b a rest hba]
      exact And.intro hba h
    | Decidable.isFalse hba =>
      have hab : a < b := Nat.lt_of_not_ge hba
      match b with
      | Nat.zero => exact False.elim (Nat.not_lt_zero a hab)
      | Nat.succ b' =>
        have hab' : a ≤ b' := Nat.le_of_lt_succ hab
        rw [t3_insertAsc_cons_gt b' a rest hab']
        have hrest : t3_IsAsc rest := by
          match rest with
          | [] => exact True.intro
          | _ :: _ => exact h.2
        have hih : t3_IsAsc (t3_insertAsc b' rest) := ih b' hrest
        match rest with
        | [] =>
          rw [t3_insertAsc_nil]
          exact And.intro hab' True.intro
        | c :: cs =>
          have hac : a ≤ c := h.1
          match Nat.decLe b' c with
          | Decidable.isTrue hb'c =>
            rw [t3_insertAsc_cons_le b' c cs hb'c] at hih ⊢
            exact And.intro hab' hih
          | Decidable.isFalse hb'c =>
            have hcb' : c < b' := Nat.lt_of_not_ge hb'c
            match b' with
            | Nat.zero => exact False.elim (Nat.not_lt_zero c hcb')
            | Nat.succ b'' =>
              have hcb'' : c ≤ b'' := Nat.le_of_lt_succ hcb'
              rw [t3_insertAsc_cons_gt b'' c cs hcb''] at hih ⊢
              exact And.intro hac hih

/-- Theorem 5 (`LW-304` Part 2b — Rewrite Soundness):
    `t3_insertAsc` preserves both semantics (`t3_evalWord`) and ascending order (`t3_IsAsc`). -/
theorem t3_step_insertAsc_sound (b : Nat) (bs : List Nat) :
    (∀ n : Nat, t3_evalWord (t3_insertAsc b bs) n = t3_step b (t3_evalWord bs n)) ∧
    (t3_IsAsc bs → t3_IsAsc (t3_insertAsc b bs)) := by
  refine And.intro ?_ (t3_insertAsc_isAsc b bs)
  induction bs generalizing b with
  | nil =>
    intro n
    rw [t3_insertAsc_nil]
    rfl
  | cons a rest ih =>
    intro n
    match Nat.decLe b a with
    | Decidable.isTrue hba =>
      rw [t3_insertAsc_cons_le b a rest hba]
      rfl
    | Decidable.isFalse hba =>
      have hab : a < b := Nat.lt_of_not_ge hba
      match b with
      | Nat.zero => exact False.elim (Nat.not_lt_zero a hab)
      | Nat.succ b' =>
        have hab' : a ≤ b' := Nat.le_of_lt_succ hab
        rw [t3_insertAsc_cons_gt b' a rest hab']
        show t3_step a (t3_evalWord (t3_insertAsc b' rest) n) =
          t3_step (Nat.succ b') (t3_step a (t3_evalWord rest n))
        rw [ih b' n]
        exact (t3_step_thompson a b' (t3_evalWord rest n) hab').symm

/-- Theorem 6 (`LW-304` Part 2c — Ascending Normal Form Existence):
    Every positive Thompson word `w : List Nat` reduces to an ascending normal form
    `t3_normalize w` with identical action on all spine indices. -/
theorem t3_word_normal_form (w : List Nat) :
    t3_IsAsc (t3_normalize w) ∧
    (∀ n : Nat, t3_evalWord (t3_normalize w) n = t3_evalWord w n) := by
  induction w with
  | nil =>
    exact And.intro True.intro (fun _ => rfl)
  | cons b bs ih =>
    have hsound := t3_step_insertAsc_sound b (t3_normalize bs)
    refine And.intro (hsound.2 ih.1) ?_
    intro n
    show t3_evalWord (t3_insertAsc b (t3_normalize bs)) n =
      t3_step b (t3_evalWord bs n)
    rw [hsound.1 n, ih.2 n]

/-- Theorem 7 (`LW-304` Part 2d — Faithfulness on Generators & Powers on `Nat`):
    For `p₁, p₂ ≥ 1`, distinct pairs `(a₁, p₁) ≠ (a₂, p₂)` induce distinct
    transformations `(t3_step a₁)^{p₁} ≠ (t3_step a₂)^{p₂}` on `Nat`. -/
theorem t3_step_gen_pow_faithful (a₁ p₁ a₂ p₂ : Nat)
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (heq : ∀ n : Nat, t3_iter (t3_step a₁) p₁ n = t3_iter (t3_step a₂) p₂ n) :
    a₁ = a₂ ∧ p₁ = p₂ := by
  have ha : a₁ = a₂ := by
    match Nat.lt_or_ge a₁ a₂ with
    | Or.inl hlt =>
      have h0 := heq a₁
      rw [t3_step_iter_self a₁ p₁, t3_step_iter_lt a₂ p₂ a₁ hlt] at h0
      have h0' : a₁ + p₁ = a₁ + 0 := by
        rw [Nat.add_zero]
        exact h0
      have hp0 : p₁ = 0 := t3_add_left_cancel a₁ p₁ 0 h0'
      rw [hp0] at hp₁
      exact False.elim (Nat.not_succ_le_zero 0 hp₁)
    | Or.inr hge =>
      match Nat.eq_or_lt_of_le hge with
      | Or.inl h => exact h.symm
      | Or.inr hgt =>
        have h0 := heq a₂
        rw [t3_step_iter_lt a₁ p₁ a₂ hgt, t3_step_iter_self a₂ p₂] at h0
        have h0' : a₂ + 0 = a₂ + p₂ := by
          rw [Nat.add_zero]
          exact h0
        have hp0 : 0 = p₂ := t3_add_left_cancel a₂ 0 p₂ h0'
        rw [← hp0] at hp₂
        exact False.elim (Nat.not_succ_le_zero 0 hp₂)
  refine And.intro ha ?_
  rw [ha] at heq
  have h1 := heq a₂
  rw [t3_step_iter_self a₂ p₁, t3_step_iter_self a₂ p₂] at h1
  exact t3_add_left_cancel a₂ p₁ p₂ h1

/-- Theorem 8 (`LW-304` Part 2d headline — Faithfulness Inside Every `rBC` Shelf):
    If `(R_{a₁})^{p₁}` and `(R_{a₂})^{p₂}` (`p₁, p₂ ≥ 1`) agree on all critical
    points `κ_n`, then `a₁ = a₂ ∧ p₁ = p₂` (zero torsion, zero level collapse). -/
theorem t3_shelf_gen_pow_faithful (M : t3_ThompsonShelfModel) :
    match M with
    | t3_ThompsonShelfModel.mk _ R _ _ _ _ κ _ _ =>
      ∀ a₁ p₁ a₂ p₂ : Nat, 1 ≤ p₁ → 1 ≤ p₂ →
        (∀ n : Nat, t3_iter (R a₁) p₁ (κ n) = t3_iter (R a₂) p₂ (κ n)) →
        a₁ = a₂ ∧ p₁ = p₂ := by
  match M with
  | t3_ThompsonShelfModel.mk _ R _ _ _ _ κ κ_inj R_on_κ =>
    have hiter : ∀ (a p n : Nat), t3_iter (R a) p (κ n) = κ (t3_iter (t3_step a) p n) := by
      intro a p n
      induction p with
      | zero => rfl
      | succ p' ih =>
        show R a (t3_iter (R a) p' (κ n)) = κ (t3_step a (t3_iter (t3_step a) p' n))
        rw [ih, R_on_κ]
    intro a₁ p₁ a₂ p₂ hp₁ hp₂ heq
    apply t3_step_gen_pow_faithful a₁ p₁ a₂ p₂ hp₁ hp₂
    intro n
    have hn := heq n
    rw [hiter a₁ p₁ n, hiter a₂ p₂ n] at hn
    exact κ_inj _ _ hn

end Wave37Gen98
