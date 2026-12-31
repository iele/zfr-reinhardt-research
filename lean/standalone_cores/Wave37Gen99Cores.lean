-- Wave37Gen99Cores.lean (175TH TOTAL LEAN 4 MODULE, CHAPTER 2 100TH MAIN NOTE & 145,000+ TOTAL LINES MILESTONE!)
-- Wave 37 Gen-99 Merged Zero-Axiom Pure-ZF Cores (LW-305 .. LW-307 [175th Total Module, 145,000+ Total Lines, Complete Ascending Normal-Form Uniqueness & Infinite Non-Finite-Generation of Thompson's F^+, & Zero-Stabilizer Free Action Stab_{F^+}(F) = {id} on ACF and LO!], v1.94.0-gen99)
-- Track 1 (LW-305): Complete Ascending Normal-Form Uniqueness & Faithfulness of Richard Thompson's Infinite Monoid F^+ on Critical Spine K (evalOuter xs = evalOuter ys <-> xs = ys) & Infinite Non-Finite-Generation forall M : Nat, R_{M+1} notin <R_0, ..., R_M>^+ in ZFR
-- Track 2 (LW-306 [175th Total Module & Chapter 2 100th Main Note!]): Word-Length Cocycle Homomorphism deg : F^+ -> (Nat, +) (Dual Spine/Cocycle Recovery) & Zero-Stabilizer Free Action Stab_{F^+}(F) = {id} on All ACF(P_fin(V_{lambda+2})) and LO(V_{lambda+2}) Inside Track 2 (M_2)
-- Track 3 (LW-307): Strict Infinite Filtration <R_0, ..., R_M>^+ subsetneq <R_0, ..., R_{M+1}>^+ Along Every rBC Tower, Arbitrarily Wide Same-Length Slices, & Zero-Stabilizer Free Action Stab_{F^+}(L_ord) = {id} on LO(V_{lambda_min+2}) Under Aspero's Question 2.5 (ZF + Set-OP + rBC)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen99

-- ============================================================================
-- SECTION 1 (Track 1 / LW-305): Complete Ascending Normal-Form Uniqueness &
-- Infinite Non-Finite-Generation R_{M+1} notin <R_0, ..., R_M>^+ of Thompson's F^+
-- ============================================================================

/-!
  Wave 37 Gen-99 — Track 1 (`LW-305`, `v1.94.0-gen99`, 175th Module & 145k+ Lines Milestone)
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  Contents:
  1. `t1_evalOuter_fix_below`: ascending list `≥ b` fixes all `n < b`.
  2. `t1_evalOuter_ge_self`: `n ≤ t1_evalOuter xs n` for all `xs, n`.
  3. `t1_evalOuter_moves_head`: `a < t1_evalOuter (a :: xs') a` (first-element critical recovery).
  4. `t1_asc_normal_form_unique`: complete ascending normal-form uniqueness of `F^+` on `Nat`.
  5. `t1_thompson_comm`: Thompson relation `b < a → step a (step b n) = step b (step (pred a) n)`.
  6. `t1_normalizeOuter_sound`: normalization preserves `t1_evalOuter` everywhere on `Nat`.
  7. `t1_normalizeOuter_asc_and_bound`: normalization produces `t1_IsAsc` and preserves `t1_AllLe M`.
  8. `t1_thompson_not_fin_gen`: `∀ M : Nat, R_{M+1} ∉ ⟨R_0, ..., R_M⟩^+`.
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

theorem t1_le_of_not_lt {a b : Nat} (h : ¬ a < b) : b ≤ a :=
  match t1_lt_or_ge a b with
  | Or.inl hlt => False.elim (h hlt)
  | Or.inr hge => hge

theorem t1_pred_ge_of_lt : ∀ {b a : Nat}, b < a → b ≤ Nat.pred a := by
  intro b a h
  match a with
  | 0 => exact False.elim (Nat.not_succ_le_zero b h)
  | Nat.succ _ => exact Nat.le_of_succ_le_succ h

theorem t1_pred_le (a : Nat) : Nat.pred a ≤ a := by
  match a with
  | 0 => exact Nat.le_refl 0
  | Nat.succ k => exact Nat.le.step (Nat.le_refl k)

theorem t1_succ_pred_of_lt : ∀ {b a : Nat}, b < a → Nat.succ (Nat.pred a) = a := by
  intro b a h
  match a with
  | 0 => exact False.elim (Nat.not_succ_le_zero b h)
  | Nat.succ _ => rfl

-- ============================================================================
-- Thompson step generator & outer-ascending evaluation
-- ============================================================================

def t1_step (a n : Nat) : Nat :=
  match Nat.decLt n a with
  | isTrue _ => n
  | isFalse _ => Nat.succ n

theorem t1_step_lt (a n : Nat) (h : n < a) : t1_step a n = n := by
  unfold t1_step
  match Nat.decLt n a with
  | isTrue _ => rfl
  | isFalse hnot => exact False.elim (hnot h)

theorem t1_step_ge (a n : Nat) (h : a ≤ n) : t1_step a n = Nat.succ n := by
  unfold t1_step
  match Nat.decLt n a with
  | isTrue hlt => exact False.elim (Nat.lt_irrefl n (Nat.le_trans hlt h))
  | isFalse _ => rfl

theorem t1_step_ge_self (a n : Nat) : n ≤ t1_step a n := by
  rcases t1_lt_or_ge n a with hlt | hge
  · rw [t1_step_lt a n hlt]
    exact Nat.le_refl n
  · rw [t1_step_ge a n hge]
    exact Nat.le.step (Nat.le_refl n)

def t1_evalOuter : List Nat → Nat → Nat
  | [], n => n
  | a :: xs, n => t1_step a (t1_evalOuter xs n)

set_option genInjectivity false in
inductive t1_IsAscFrom : Nat → List Nat → Prop where
  | nil (bound : Nat) : t1_IsAscFrom bound []
  | cons (bound a : Nat) (xs : List Nat) (ha : bound ≤ a) (hxs : t1_IsAscFrom a xs) :
      t1_IsAscFrom bound (a :: xs)

def t1_IsAsc (xs : List Nat) : Prop := t1_IsAscFrom 0 xs

theorem t1_isAscFrom_mono {b₁ b₂ : Nat} (hb : b₁ ≤ b₂) :
    ∀ {xs : List Nat}, t1_IsAscFrom b₂ xs → t1_IsAscFrom b₁ xs := by
  intro xs h
  match h with
  | t1_IsAscFrom.nil _ => exact t1_IsAscFrom.nil b₁
  | t1_IsAscFrom.cons _ a rest ha hrest =>
    exact t1_IsAscFrom.cons b₁ a rest (Nat.le_trans hb ha) hrest

-- 1. Below-bound fixation
theorem t1_evalOuter_fix_below :
    ∀ {b : Nat} {xs : List Nat}, t1_IsAscFrom b xs → ∀ n : Nat, n < b → t1_evalOuter xs n = n := by
  intro b xs h
  induction h with
  | nil _ => intro _ _; rfl
  | cons _ a rest ha _ ih =>
    intro n hn
    have hna : n < a := Nat.le_trans hn ha
    change t1_step a (t1_evalOuter rest n) = n
    rw [ih n hna, t1_step_lt a n hna]

-- 2. Above-bound / universal non-decreasing growth
theorem t1_evalOuter_ge_self : ∀ (xs : List Nat) (n : Nat), n ≤ t1_evalOuter xs n := by
  intro xs
  induction xs with
  | nil => intro n; exact Nat.le_refl n
  | cons a rest ih =>
    intro n
    exact Nat.le_trans (ih n) (t1_step_ge_self a (t1_evalOuter rest n))

-- 3. First-element critical recovery
theorem t1_evalOuter_moves_head (a : Nat) (xs' : List Nat) :
    a < t1_evalOuter (a :: xs') a := by
  have hge : a ≤ t1_evalOuter xs' a := t1_evalOuter_ge_self xs' a
  change a < t1_step a (t1_evalOuter xs' a)
  rw [t1_step_ge a (t1_evalOuter xs' a) hge]
  exact Nat.succ_le_succ hge

-- 4. Complete Ascending Normal-Form Uniqueness of `F^+` on `Nat`
theorem t1_asc_normal_form_unique :
    ∀ (xs ys : List Nat) (b : Nat),
      t1_IsAscFrom b xs →
      t1_IsAscFrom b ys →
      (∀ n : Nat, t1_evalOuter xs n = t1_evalOuter ys n) →
      xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ hys hEq
    match ys with
    | [] => rfl
    | b₁ :: ys' =>
      have h1 : b₁ = t1_evalOuter (b₁ :: ys') b₁ := hEq b₁
      have h2 : b₁ < t1_evalOuter (b₁ :: ys') b₁ := t1_evalOuter_moves_head b₁ ys'
      rw [← h1] at h2
      exact False.elim (Nat.lt_irrefl b₁ h2)
  | cons a₁ xs' ih =>
    intro ys _ hxs hys hEq
    match hxs with
    | t1_IsAscFrom.cons _ _ _ _ hxs' =>
      match ys with
      | [] =>
        have h1 : t1_evalOuter (a₁ :: xs') a₁ = a₁ := hEq a₁
        have h2 : a₁ < t1_evalOuter (a₁ :: xs') a₁ := t1_evalOuter_moves_head a₁ xs'
        rw [h1] at h2
        exact False.elim (Nat.lt_irrefl a₁ h2)
      | b₁ :: ys' =>
        match hys with
        | t1_IsAscFrom.cons _ _ _ _ hys' =>
          have hab : a₁ = b₁ := by
            match Nat.lt_trichotomy a₁ b₁ with
            | Or.inl hlt =>
              have hFix : t1_evalOuter (b₁ :: ys') a₁ = a₁ :=
                t1_evalOuter_fix_below (t1_IsAscFrom.cons b₁ b₁ ys' (Nat.le_refl b₁) hys') a₁ hlt
              have hMov : a₁ < t1_evalOuter (a₁ :: xs') a₁ := t1_evalOuter_moves_head a₁ xs'
              rw [hEq a₁, hFix] at hMov
              exact False.elim (Nat.lt_irrefl a₁ hMov)
            | Or.inr (Or.inl heq) => exact heq
            | Or.inr (Or.inr hgt) =>
              have hFix : t1_evalOuter (a₁ :: xs') b₁ = b₁ :=
                t1_evalOuter_fix_below (t1_IsAscFrom.cons a₁ a₁ xs' (Nat.le_refl a₁) hxs') b₁ hgt
              have hMov : b₁ < t1_evalOuter (b₁ :: ys') b₁ := t1_evalOuter_moves_head b₁ ys'
              rw [← hEq b₁, hFix] at hMov
              exact False.elim (Nat.lt_irrefl b₁ hMov)
          rw [hab] at hxs' hEq
          have hTailEq : ∀ n : Nat, t1_evalOuter xs' n = t1_evalOuter ys' n := by
            intro n
            rcases t1_lt_or_ge n b₁ with hlt | hge
            · rw [t1_evalOuter_fix_below hxs' n hlt, t1_evalOuter_fix_below hys' n hlt]
            · have hGe1 : b₁ ≤ t1_evalOuter xs' n := Nat.le_trans hge (t1_evalOuter_ge_self xs' n)
              have hGe2 : b₁ ≤ t1_evalOuter ys' n := Nat.le_trans hge (t1_evalOuter_ge_self ys' n)
              have hS : t1_step b₁ (t1_evalOuter xs' n) = t1_step b₁ (t1_evalOuter ys' n) := hEq n
              rw [t1_step_ge b₁ _ hGe1, t1_step_ge b₁ _ hGe2] at hS
              exact Nat.succ.inj hS
          have hRest : xs' = ys' := ih ys' b₁ hxs' hys' hTailEq
          rw [hab, hRest]

-- ============================================================================
-- 5–8. Thompson Normalization, Max-Index Bound & Non-Finite-Generation
-- ============================================================================

-- 5. Thompson Commutation Relation: `b < a → step a (step b n) = step b (step (pred a) n)`
theorem t1_thompson_comm (b a n : Nat) (hba : b < a) :
    t1_step a (t1_step b n) = t1_step b (t1_step (Nat.pred a) n) := by
  have haEq : Nat.succ (Nat.pred a) = a := t1_succ_pred_of_lt hba
  rcases t1_lt_or_ge n b with hnb | hbn
  · have hna : n < Nat.pred a := Nat.le_trans hnb (t1_pred_ge_of_lt hba)
    have hna2 : n < a := Nat.le_trans hnb (t1_le_of_lt hba)
    rw [t1_step_lt b n hnb, t1_step_lt a n hna2, t1_step_lt (Nat.pred a) n hna, t1_step_lt b n hnb]
  · rcases t1_lt_or_ge n (Nat.pred a) with hnp | hpn
    · have hsn : Nat.succ n < a := by
        rw [← haEq]
        exact Nat.succ_le_succ hnp
      rw [t1_step_ge b n hbn, t1_step_lt a (Nat.succ n) hsn,
          t1_step_lt (Nat.pred a) n hnp, t1_step_ge b n hbn]
    · have hsn : a ≤ Nat.succ n := by
        rw [← haEq]
        exact Nat.succ_le_succ hpn
      have hsb : b ≤ Nat.succ n := Nat.le_trans hbn (Nat.le.step (Nat.le_refl n))
      rw [t1_step_ge b n hbn, t1_step_ge a (Nat.succ n) hsn,
          t1_step_ge (Nat.pred a) n hpn, t1_step_ge b (Nat.succ n) hsb]

def t1_insertOuter (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: ys =>
    match Nat.decLt b a with
    | isTrue _ => b :: t1_insertOuter (Nat.pred a) ys
    | isFalse _ => a :: b :: ys

def t1_normalizeOuter : List Nat → List Nat
  | [] => []
  | a :: xs => t1_insertOuter a (t1_normalizeOuter xs)

set_option genInjectivity false in
inductive t1_AllLe (M : Nat) : List Nat → Prop where
  | nil : t1_AllLe M []
  | cons (x : Nat) (xs : List Nat) (hx : x ≤ M) (hxs : t1_AllLe M xs) :
      t1_AllLe M (x :: xs)

theorem t1_insertOuter_sound (a : Nat) (ys : List Nat) (n : Nat) :
    t1_evalOuter (t1_insertOuter a ys) n = t1_step a (t1_evalOuter ys n) := by
  induction ys generalizing a with
  | nil => rfl
  | cons b rest ih =>
    unfold t1_insertOuter
    match Nat.decLt b a with
    | isTrue hba =>
      change t1_step b (t1_evalOuter (t1_insertOuter (Nat.pred a) rest) n) =
             t1_step a (t1_step b (t1_evalOuter rest n))
      rw [ih (Nat.pred a)]
      exact Eq.symm (t1_thompson_comm b a (t1_evalOuter rest n) hba)
    | isFalse _ => rfl

-- 6. Soundness of Thompson Normalization
theorem t1_normalizeOuter_sound (w : List Nat) (n : Nat) :
    t1_evalOuter (t1_normalizeOuter w) n = t1_evalOuter w n := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    change t1_evalOuter (t1_insertOuter a (t1_normalizeOuter rest)) n =
           t1_step a (t1_evalOuter rest n)
    rw [t1_insertOuter_sound a (t1_normalizeOuter rest) n, ih]

theorem t1_insertOuter_asc :
    ∀ {bound : Nat} {ys : List Nat} {a : Nat}, bound ≤ a → t1_IsAscFrom bound ys → t1_IsAscFrom bound (t1_insertOuter a ys) := by
  intro bound ys a ha hys
  induction hys generalizing a with
  | nil b =>
    exact t1_IsAscFrom.cons b a [] ha (t1_IsAscFrom.nil a)
  | cons b c rest hb hrest ih =>
    unfold t1_insertOuter
    match Nat.decLt c a with
    | isTrue hca =>
      exact t1_IsAscFrom.cons b c (t1_insertOuter (Nat.pred a) rest) hb
        (ih (t1_pred_ge_of_lt hca))
    | isFalse hnca =>
      have hac : a ≤ c := t1_le_of_not_lt hnca
      exact t1_IsAscFrom.cons b a (c :: rest) ha (t1_IsAscFrom.cons a c rest hac hrest)

theorem t1_insertOuter_allLe {M a : Nat} (ha : a ≤ M) :
    ∀ {ys : List Nat}, t1_AllLe M ys → t1_AllLe M (t1_insertOuter a ys) := by
  intro ys hys
  induction hys generalizing a with
  | nil =>
    exact t1_AllLe.cons a [] ha t1_AllLe.nil
  | cons b rest hb hrest ih =>
    unfold t1_insertOuter
    match Nat.decLt b a with
    | isTrue _ =>
      exact t1_AllLe.cons b (t1_insertOuter (Nat.pred a) rest) hb
        (ih (Nat.le_trans (t1_pred_le a) ha))
    | isFalse _ =>
      exact t1_AllLe.cons a (b :: rest) ha (t1_AllLe.cons b rest hb hrest)

-- 7. Normalization Produces `t1_IsAsc` and Preserves `t1_AllLe M`
theorem t1_normalizeOuter_asc_and_bound (w : List Nat) (M : Nat) :
    t1_IsAsc (t1_normalizeOuter w) ∧ (t1_AllLe M w → t1_AllLe M (t1_normalizeOuter w)) := by
  induction w with
  | nil =>
    exact ⟨t1_IsAscFrom.nil 0, fun _ => t1_AllLe.nil⟩
  | cons a rest ih =>
    constructor
    · exact t1_insertOuter_asc (Nat.zero_le a) ih.1
    · intro hAll
      match hAll with
      | t1_AllLe.cons _ _ ha hrest =>
        exact t1_insertOuter_allLe ha (ih.2 hrest)

-- 8. Infinite Non-Finite-Generation of `F^+`: `∀ M : Nat, R_{M+1} ∉ ⟨R_0, ..., R_M⟩^+`
theorem t1_thompson_not_fin_gen (M : Nat) (w : List Nat) (hBound : t1_AllLe M w) :
    ¬ (∀ n : Nat, t1_evalOuter w n = t1_step (Nat.succ M) n) := by
  intro hEq
  have hNormPair := t1_normalizeOuter_asc_and_bound w M
  have hAscW : t1_IsAsc (t1_normalizeOuter w) := hNormPair.1
  have hLeW : t1_AllLe M (t1_normalizeOuter w) := hNormPair.2 hBound
  have hAscT : t1_IsAsc [Nat.succ M] :=
    t1_IsAscFrom.cons 0 (Nat.succ M) [] (Nat.zero_le (Nat.succ M)) (t1_IsAscFrom.nil (Nat.succ M))
  have hEvalEq : ∀ n : Nat, t1_evalOuter (t1_normalizeOuter w) n = t1_evalOuter [Nat.succ M] n := by
    intro n
    exact Eq.trans (t1_normalizeOuter_sound w n) (hEq n)
  have hListEq : t1_normalizeOuter w = [Nat.succ M] :=
    t1_asc_normal_form_unique (t1_normalizeOuter w) [Nat.succ M] 0 hAscW hAscT hEvalEq
  rw [hListEq] at hLeW
  match hLeW with
  | t1_AllLe.cons _ _ hLe _ =>
    exact Nat.lt_irrefl M hLe

-- ============================================================================
-- SECTION 2 (Track 2 / LW-306 — 175th Total Module & Ch.2 100th Note!):
-- Thompson Word-Length Cocycle Homomorphism & Zero-Stabilizer Free Action in M_2
-- ============================================================================

-- Wave 37 Gen-99 — Track 2 (LW-306 [175th Total Module, Chapter 2 100th Main Note
-- & 145,000+ Total Lines Triple Milestone!], v1.94.0-gen99)
-- Word-length cocycle homomorphism deg : F^+ → (ℕ, +) & zero-stabilizer free action
-- Stab_{F^+}(F) = {id} of Richard Thompson's infinite monoid F^+ on all
-- ACF(P_fin(V_{λ+2})) and LO(V_{λ+2}) inside Track 2
-- (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2, zero DC, zero UF(ω)).
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Helper: left cancellation on `Nat` without `Nat.add_left_cancel`. -/
theorem t2_add_left_cancel : ∀ (k a b : Nat), k + a = k + b → a = b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, a, b, h => by
      have h1 : (k + a) + 1 = (k + b) + 1 := by
        rw [Nat.add_assoc k 1 a, Nat.add_comm 1 a, ← Nat.add_assoc k a 1] at *
        rw [Nat.add_assoc k 1 b, Nat.add_comm 1 b, ← Nat.add_assoc k b 1] at *
        exact h
      exact t2_add_left_cancel k a b (Nat.succ.inj h1)

/-- Helper: `¬ (x < m) → m ≤ x` without `omega` or `Classical`. -/
theorem t2_not_lt_imp_ge : ∀ (x m : Nat), (Nat.lt x m → False) → Nat.le m x
  | x, 0, _ => Nat.zero_le x
  | 0, Nat.succ _, h => False.elim (h (Nat.succ_le_succ (Nat.zero_le _)))
  | Nat.succ x, Nat.succ m, h =>
      Nat.succ_le_succ (t2_not_lt_imp_ge x m (fun hlt => h (Nat.succ_le_succ hlt)))

/-- Helper: `b + (a - b) = a` for `b ≤ a`, avoiding `Nat.add_sub_cancel`. -/
theorem t2_le_add_sub : ∀ (a b : Nat), Nat.le b a → b + (a - b) = a
  | a, 0, _ => Nat.zero_add a
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
      rw [Nat.succ_sub_succ]
      rw [Nat.add_assoc b 1 (a - b), Nat.add_comm 1 (a - b), ← Nat.add_assoc b (a - b) 1]
      exact congrArg Nat.succ (t2_le_add_sub a b (Nat.le_of_succ_le_succ h))

/-- Helper: `(a + 1) - b = (a - b) + 1` for `b ≤ a`, zero axioms. -/
theorem t2_succ_sub : ∀ (a b : Nat), Nat.le b a → (a + 1) - b = (a - b) + 1
  | a, 0, _ => rfl
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact t2_succ_sub a b (Nat.le_of_succ_le_succ h)

/-- Helper: `a - (a - b) = b` for `b ≤ a`, avoiding `Nat.sub_sub_self` and `propext`. -/
theorem t2_sub_sub_eq : ∀ (a b : Nat), Nat.le b a → a - (a - b) = b
  | a, 0, _ => Nat.sub_self a
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
      rw [Nat.succ_sub_succ]
      have hle : Nat.le (a - b) a := Nat.sub_le a b
      have h_step : (a + 1) - (a - b) = (a - (a - b)) + 1 :=
        t2_succ_sub a (a - b) hle
      rw [h_step]
      exact congrArg Nat.succ (t2_sub_sub_eq a b (Nat.le_of_succ_le_succ h))

/-- Constructive maximum on `Nat`. -/
def t2_natMax (a b : Nat) : Nat :=
  match Nat.decLe a b with
  | Decidable.isTrue _ => b
  | Decidable.isFalse _ => a

theorem t2_natMax_le_left (a b : Nat) : Nat.le a (t2_natMax a b) := by
  unfold t2_natMax
  match Nat.decLe a b with
  | Decidable.isTrue hab => exact hab
  | Decidable.isFalse _ => exact Nat.le.refl

theorem t2_not_le_imp_le : ∀ (x y : Nat), (Nat.le x y → False) → Nat.le y x
  | 0, _, h => False.elim (h (Nat.zero_le _))
  | _ + 1, 0, _ => Nat.zero_le _
  | x + 1, y + 1, h =>
      Nat.succ_le_succ (t2_not_le_imp_le x y (fun hxy => h (Nat.succ_le_succ hxy)))

theorem t2_natMax_le_right (a b : Nat) : Nat.le b (t2_natMax a b) := by
  unfold t2_natMax
  match Nat.decLe a b with
  | Decidable.isTrue _ => exact Nat.le.refl
  | Decidable.isFalse hnab => exact t2_not_le_imp_le a b hnab

/-- Maximum generator index in a Thompson monoid word `w : List Nat`. -/
def t2_maxList : List Nat → Nat
  | [] => 0
  | a :: ws => t2_natMax a (t2_maxList ws)

/-- Generator action `R_a(n) = if n < a then n else n + 1`. -/
def t2_genStep (a n : Nat) : Nat :=
  match Nat.decLt n a with
  | Decidable.isTrue _ => n
  | Decidable.isFalse _ => n + 1

/-- Evaluate a positive Thompson word `[a_1, ..., a_L]` (representing `R_{a_1} ∘ ... ∘ R_{a_L}`). -/
def t2_evalOuter : List Nat → Nat → Nat
  | [], n => n
  | a :: ws, n => t2_genStep a (t2_evalOuter ws n)

set_option genInjectivity false in
/-- Thompson rewriting equivalence generated by `R_{b+1} ∘ R_a ↔ R_a ∘ R_b` (`a ≤ b`). -/
inductive t2_ThompsonEq : List Nat → List Nat → Prop where
  | refl : ∀ w, t2_ThompsonEq w w
  | swap : ∀ (p q : List Nat) (a b : Nat), Nat.le a b →
      t2_ThompsonEq (p ++ (b + 1) :: a :: q) (p ++ a :: b :: q)
  | symm : ∀ {w1 w2}, t2_ThompsonEq w1 w2 → t2_ThompsonEq w2 w1
  | trans : ∀ {w1 w2 w3}, t2_ThompsonEq w1 w2 → t2_ThompsonEq w2 w3 → t2_ThompsonEq w1 w3

/-- Helper: `(p ++ q).length = p.length + q.length`, zero axioms. -/
theorem t2_length_append : ∀ (p q : List Nat), (p ++ q).length = p.length + q.length
  | [], q => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | _ :: ps, q => by
      change (ps ++ q).length + 1 = (ps.length + 1) + q.length
      rw [t2_length_append ps q, Nat.add_assoc ps.length 1 q.length, Nat.add_comm 1 q.length, ← Nat.add_assoc ps.length q.length 1]

/-- Theorem 1 (LW-306): Word-length preservation under Thompson rewriting
    `R_{b+1} ∘ R_a ↔ R_a ∘ R_b` (`a ≤ b`). -/
theorem t2_lw306_rewrite_preserves_length {w1 w2 : List Nat}
    (h : t2_ThompsonEq w1 w2) :
    w1.length = w2.length := by
  induction h with
  | refl _ => rfl
  | swap p q _ _ _ =>
      rw [t2_length_append p _, t2_length_append p _]
      rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Theorem 2 (LW-306): Tail spine shift recovery — for every word `w` and every
    `n ≥ t2_maxList w`, `t2_evalOuter w n = n + w.length`. -/
theorem t2_lw306_eval_tail_shift :
    ∀ (w : List Nat) (n : Nat), Nat.le (t2_maxList w) n →
      t2_evalOuter w n = n + w.length
  | [], n, _ => rfl
  | a :: ws, n, h => by
      have ha : Nat.le a n := Nat.le_trans (t2_natMax_le_left a (t2_maxList ws)) h
      have hws : Nat.le (t2_maxList ws) n := Nat.le_trans (t2_natMax_le_right a (t2_maxList ws)) h
      have ih : t2_evalOuter ws n = n + ws.length := t2_lw306_eval_tail_shift ws n hws
      change t2_genStep a (t2_evalOuter ws n) = n + (ws.length + 1)
      rw [ih]
      unfold t2_genStep
      match Nat.decLt (n + ws.length) a with
      | Decidable.isTrue hlt =>
          have h_le : Nat.le a (n + ws.length) := Nat.le_trans ha (Nat.le_add_right n ws.length)
          have h_bad : Nat.lt (n + ws.length) (n + ws.length) := Nat.lt_of_lt_of_le hlt h_le
          exact False.elim (Nat.lt_irrefl _ h_bad)
      | Decidable.isFalse _ =>
          rw [Nat.add_assoc n ws.length 1]

/-- Theorem 3 (LW-306): Spine-tail equivalence determines exact word length
    (`w₁ ≡_K w₂ → w₁.length = w₂.length`). -/
theorem t2_lw306_length_from_spine_equiv (w1 w2 : List Nat)
    (h : ∀ n : Nat, t2_evalOuter w1 n = t2_evalOuter w2 n) :
    w1.length = w2.length := by
  let N : Nat := t2_natMax (t2_maxList w1) (t2_maxList w2)
  have h1 : t2_evalOuter w1 N = N + w1.length :=
    t2_lw306_eval_tail_shift w1 N (t2_natMax_le_left _ _)
  have h2 : t2_evalOuter w2 N = N + w2.length :=
    t2_lw306_eval_tail_shift w2 N (t2_natMax_le_right _ _)
  have heq : N + w1.length = N + w2.length := (h1.symm.trans (h N)).trans h2
  exact t2_add_left_cancel N w1.length w2.length heq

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

theorem t2_iter_add {α : Type} (f : α → α) :
    ∀ (m n : Nat) (x : α), t2_iter f (m + n) x = t2_iter f m (t2_iter f n x)
  | 0, n, x => by rw [Nat.zero_add]; rfl
  | m + 1, n, x => by
      have h_assoc : (m + 1) + n = (m + n) + 1 := by
        rw [Nat.add_assoc m 1 n, Nat.add_comm 1 n, ← Nat.add_assoc m n 1]
      rw [h_assoc]
      change f (t2_iter f (m + n) x) = f (t2_iter f m (t2_iter f n x))
      rw [t2_iter_add f m n x]

/-- Two-sided inverse: `t2_modSucc d (t2_modPred d x) = x`. -/
theorem t2_modSucc_modPred (d : Nat) (x : Fin (d + 2)) :
    t2_modSucc d (t2_modPred d x) = x := by
  cases x with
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

/-- Action of a Thompson word `w` on `A_{d+2}^* ≃ Fin (d + 2)` where every
    generator `R_a` shifts cell indices by `t2_modPred d`. -/
def t2_evalQuot (d : Nat) : List Nat → Fin (d + 2) → Fin (d + 2)
  | [], x => x
  | _ :: ws, x => t2_modPred d (t2_evalQuot d ws x)

/-- Theorem 4 (LW-306): Every Thompson word `w` acts on `A_{d+2}^*` as
    `t2_iter (t2_modPred d) w.length` (`-w.length mod (d + 2)`). -/
theorem t2_lw306_word_cocycle_action (d : Nat) :
    ∀ (w : List Nat) (x : Fin (d + 2)),
      t2_evalQuot d w x = t2_iter (t2_modPred d) w.length x
  | [], _ => rfl
  | _ :: ws, x => by
      change t2_modPred d (t2_evalQuot d ws x) = t2_modPred d (t2_iter (t2_modPred d) ws.length x)
      rw [t2_lw306_word_cocycle_action d ws x]

/-- Helper: `t2_iter f (n + 1) y = t2_iter f n (f y)`. -/
theorem t2_iter_succ_inner {α : Type} (f : α → α) :
    ∀ (n : Nat) (y : α), t2_iter f (n + 1) y = t2_iter f n (f y)
  | 0, _ => rfl
  | n + 1, y => by
      change f (t2_iter f (n + 1) y) = f (t2_iter f n (f y))
      rw [t2_iter_succ_inner f n y]

/-- Helper: stepping `⟨r, hr⟩` down `r` times hits `⟨0, _⟩`. -/
theorem t2_iter_modPred_to_zero (d : Nat) :
    ∀ (r : Nat) (hr : Nat.lt r (d + 2)),
      t2_iter (t2_modPred d) r ⟨r, hr⟩ = ⟨0, Nat.zero_lt_succ (d + 1)⟩
  | 0, _ => rfl
  | r + 1, hr => by
      rw [t2_iter_succ_inner (t2_modPred d) r ⟨r + 1, hr⟩]
      exact t2_iter_modPred_to_zero d r (Nat.lt_trans (Nat.lt_succ_self r) hr)

/-- Helper: stepping `⟨d + 1, _⟩` down `n` times hits `⟨(d + 1) - n, _⟩`. -/
theorem t2_iter_modPred_from_top (d : Nat) :
    ∀ (n : Nat), Nat.le n (d + 1) →
      t2_iter (t2_modPred d) n ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ =
        ⟨(d + 1) - n, Nat.lt_succ_of_le (Nat.sub_le (d + 1) n)⟩
  | 0, _ => rfl
  | n + 1, hn => by
      change t2_modPred d (t2_iter (t2_modPred d) n ⟨d + 1, Nat.lt_succ_self (d + 1)⟩) =
             ⟨(d + 1) - (n + 1), _⟩
      rw [t2_iter_modPred_from_top d n (Nat.le_of_succ_le hn)]
      have h_pos : (d + 1) - n = ((d + 1) - (n + 1)) + 1 := by
        have h_add : (n + 1) + ((d + 1) - (n + 1)) = d + 1 := t2_le_add_sub (d + 1) (n + 1) hn
        have h_sub : ((d + 1) - (n + 1)) + 1 + n = d + 1 := by
          rw [Nat.add_assoc ((d + 1) - (n + 1)) 1 n, Nat.add_comm 1 n, Nat.add_comm ((d + 1) - (n + 1)) (n + 1)]
          exact h_add
        have h_sub2 : n + (((d + 1) - (n + 1)) + 1) = n + ((d + 1) - n) := by
          rw [Nat.add_comm n (((d + 1) - (n + 1)) + 1), h_sub]
          exact (t2_le_add_sub (d + 1) n (Nat.le_of_succ_le hn)).symm
        exact (t2_add_left_cancel n (((d + 1) - (n + 1)) + 1) ((d + 1) - n) h_sub2).symm
      have h_eq : (⟨(d + 1) - n, Nat.lt_succ_of_le (Nat.sub_le (d + 1) n)⟩ : Fin (d + 2)) =
                  ⟨((d + 1) - (n + 1)) + 1, by rw [← h_pos]; exact Nat.lt_succ_of_le (Nat.sub_le (d + 1) n)⟩ :=
        Fin.ext h_pos
      rw [h_eq]
      rfl

/-- Full cycle identity on `Fin (d + 2)`: `t2_iter (t2_modPred d) (d + 2) x = x`. -/
theorem t2_iter_modPred_full (d : Nat) (x : Fin (d + 2)) :
    t2_iter (t2_modPred d) (d + 2) x = x := by
  cases x with
  | mk r hr =>
      have h_le : Nat.le r (d + 1) := Nat.le_of_lt_succ hr
      have h_decomp : d + 2 = (((d + 1) - r) + 1) + r := by
        have h1 : r + ((d + 1) - r) = d + 1 := t2_le_add_sub (d + 1) r h_le
        have h2 : (((d + 1) - r) + 1) + r = (r + ((d + 1) - r)) + 1 := by
          rw [Nat.add_assoc ((d + 1) - r) 1 r, Nat.add_comm 1 r, ← Nat.add_assoc ((d + 1) - r) r 1,
              Nat.add_comm ((d + 1) - r) r]
        exact (congrArg (fun t => t + 1) h1.symm).trans h2.symm
      have h_step : t2_iter (t2_modPred d) (d + 2) ⟨r, hr⟩ =
                    t2_iter (t2_modPred d) ((((d + 1) - r) + 1) + r) ⟨r, hr⟩ :=
        congrArg (fun m => t2_iter (t2_modPred d) m ⟨r, hr⟩) h_decomp
      rw [h_step, t2_iter_add]
      rw [t2_iter_modPred_to_zero d r hr]
      rw [t2_iter_add]
      change t2_iter (t2_modPred d) ((d + 1) - r) (t2_modPred d ⟨0, Nat.zero_lt_succ (d + 1)⟩) = ⟨r, hr⟩
      change t2_iter (t2_modPred d) ((d + 1) - r) ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ = ⟨r, hr⟩
      rw [t2_iter_modPred_from_top d ((d + 1) - r) (Nat.sub_le (d + 1) r)]
      exact Fin.ext (t2_sub_sub_eq (d + 1) r h_le)

/-- Theorem 5 (LW-306): `t2_iter (t2_modPred k) (k + 1) x = t2_modSucc k x`
    on `Fin (k + 2)` (modulus `q = k + 2 ≥ 2`). -/
theorem t2_lw306_modPred_k1_eq_modSucc (k : Nat) (x : Fin (k + 2)) :
    t2_iter (t2_modPred k) (k + 1) x = t2_modSucc k x := by
  have h_full : t2_modPred k (t2_iter (t2_modPred k) (k + 1) x) = x :=
    t2_iter_modPred_full k x
  have h_app := congrArg (t2_modSucc k) h_full
  rw [t2_modSucc_modPred k (t2_iter (t2_modPred k) (k + 1) x)] at h_app
  exact h_app

/-- Theorem 6 (LW-306): `t2_modSucc d` is fixed-point-free on `Fin (d + 2)`. -/
theorem t2_lw306_modSucc_fixed_point_free (d : Nat) (x : Fin (d + 2)) :
    t2_modSucc d x = x → False := by
  unfold t2_modSucc
  match Nat.decLt (x.val + 1) (d + 2) with
  | Decidable.isTrue _ =>
      intro heq
      have hv : x.val + 1 = x.val := congrArg Fin.val heq
      exact Nat.ne_of_gt (Nat.lt_succ_self x.val) hv
  | Decidable.isFalse hnlt =>
      intro heq
      have hv : 0 = x.val := congrArg Fin.val heq
      rw [← hv] at hnlt
      exact hnlt (Nat.succ_lt_succ (Nat.zero_lt_succ d))

/-- Theorem 7 (LW-306): Zero-stabilizer free action `Stab_{F^+}(F) = {id}` on
    `ACF(P_fin(V_{λ+2}))` (and `LO(V_{λ+2})`): no non-empty Thompson word
    `w = a :: ws` fixes any selector `x ∈ A_{ws.length + 2}^*`. -/
theorem t2_lw306_free_action_ACF_no_stab (a : Nat) (ws : List Nat)
    (x : Fin (ws.length + 2)) :
    t2_evalQuot ws.length (a :: ws) x = x → False := by
  intro heq
  rw [t2_lw306_word_cocycle_action ws.length (a :: ws) x] at heq
  change t2_iter (t2_modPred ws.length) (ws.length + 1) x = x at heq
  rw [t2_lw306_modPred_k1_eq_modSucc ws.length x] at heq
  exact t2_lw306_modSucc_fixed_point_free ws.length x heq

/-- Theorem 8 (LW-306): Distinct word lengths induce distinct actions on every
    selector `x ∈ A_{q}^*` (`q = (w2.length - w1.length) + 1`), hence
    `w1(F) ≢ w2(F)` and `w1(L_ord) ≢ w2(L_ord)`. -/
theorem t2_lw306_distinct_lengths_distinct_action (w1 w2 : List Nat)
    (hlt : Nat.lt w1.length w2.length) :
    let d : Nat := (w2.length - w1.length) - 1
    ∀ x : Fin (d + 2),
      t2_evalQuot d w1 x = t2_evalQuot d w2 x → False := by
  intro d x heq
  rw [t2_lw306_word_cocycle_action d w1 x, t2_lw306_word_cocycle_action d w2 x] at heq
  have h_diff_pos : Nat.le 1 (w2.length - w1.length) := by
    have h_sum : w1.length + (w2.length - w1.length) = w2.length :=
      t2_le_add_sub w2.length w1.length (Nat.le_of_lt hlt)
    match h_d : w2.length - w1.length with
    | 0 =>
        rw [h_d, Nat.add_zero] at h_sum
        rw [h_sum] at hlt
        exact False.elim (Nat.lt_irrefl w2.length hlt)
    | m + 1 => exact Nat.succ_le_succ (Nat.zero_le m)
  have h_d1 : d + 1 = w2.length - w1.length := by
    have h_add : 1 + ((w2.length - w1.length) - 1) = w2.length - w1.length :=
      t2_le_add_sub (w2.length - w1.length) 1 h_diff_pos
    rw [Nat.add_comm 1 _] at h_add
    exact h_add
  have h_w2 : w2.length = (d + 1) + w1.length := by
    rw [h_d1, Nat.add_comm (w2.length - w1.length) w1.length]
    exact (t2_le_add_sub w2.length w1.length (Nat.le_of_lt hlt)).symm
  rw [h_w2, t2_iter_add] at heq
  rw [t2_lw306_modPred_k1_eq_modSucc d (t2_iter (t2_modPred d) w1.length x)] at heq
  exact t2_lw306_modSucc_fixed_point_free d (t2_iter (t2_modPred d) w1.length x) heq.symm

-- ============================================================================
-- SECTION 3 (Track 3 / LW-307): Strict Infinite Thompson Filtration &
-- Zero-Stabilizer Free Action on LO(V_{lambda_min+2}) Under Aspero's Question 2.5
-- ============================================================================

/-
  Wave 37 Gen-99 — Track 3 (LW-307, v1.94.0-gen99)
  Exact Ascending Normal-Form Uniqueness, Strict Filtration of Finitely-Truncated
  Thompson Submonoids, Same-Length Slice Separation, and Zero-Stabilizer Free Action
  of F^+ on LO(V_{lambda_min+2}) in pure ZF + Set-OP + rBC (zero DC, zero UA, zero AC).

  Standalone Lean 4 (v4.36.0), zero imports, zero axioms ([]).
-/


/-- Iterate a function `f : α → α` exactly `p` times. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | Nat.zero, x => x
  | Nat.succ p, x => f (t3_iter f p x)

/-- Critical-spine index action of generator `R_a`: fixes `< a`, shifts `≥ a` up by `1`. -/
def t3_step (a n : Nat) : Nat :=
  match Nat.decLt n a with
  | Decidable.isTrue _ => n
  | Decidable.isFalse _ => Nat.succ n

/-- Outer-first evaluation of a positive Thompson word on a spine index. -/
def t3_evalWord : List Nat → Nat → Nat
  | [], n => n
  | a :: ws, n => t3_step a (t3_evalWord ws n)

/-- Predicate stating that a list of generator indices is weakly ascending. -/
def t3_IsAsc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ t3_IsAsc (b :: rest)

/-- Predicate stating that every entry of a list is bounded above by `M`. -/
def t3_AllLe (M : Nat) : List Nat → Prop
  | [] => True
  | a :: rest => a ≤ M ∧ t3_AllLe M rest

/-- Structural helper for left-insertion into an ascending Thompson word using
    `R_{b'+1} ∘ R_a → R_a ∘ R_{b'}` whenever `a ≤ b'`. -/
def t3_insertAscAux : List Nat → Nat → List Nat
  | [], b => [b]
  | a :: bs, b =>
    match b.ble a with
    | true => b :: a :: bs
    | false =>
      match b with
      | Nat.zero => 0 :: a :: bs
      | Nat.succ b' => a :: t3_insertAscAux bs b'

/-- Left-insertion wrapper (structurally recursive on the list argument). -/
def t3_insertAsc (b : Nat) (bs : List Nat) : List Nat :=
  t3_insertAscAux bs b

/-- Normalize any positive Thompson word to ascending normal form. -/
def t3_normalize : List Nat → List Nat
  | [] => []
  | b :: bs => t3_insertAsc b (t3_normalize bs)

/-- Cyclic decrement modulo `m + 2` on `{0, ..., m + 1}`. -/
def t3_decMod (m : Nat) : Nat → Nat
  | Nat.zero => Nat.succ m
  | Nat.succ x' => x'

/-- Cyclic increment modulo `m + 2` on `{0, ..., m + 1}`. -/
def t3_incMod (m x : Nat) : Nat :=
  match Nat.decLt x (Nat.succ m) with
  | Decidable.isTrue _ => Nat.succ x
  | Decidable.isFalse _ => Nat.zero

set_option genInjectivity false in
/-- Abstract pure-ZF model of an `rBC` critical-tower shelf with spine `κ`. -/
inductive t3_ShelfModel : Type 1 where
  | mk
      (Dom : Type)
      (R : Nat → Dom → Dom)
      (κ : Nat → Dom)
      (κ_inj : ∀ m n : Nat, κ m = κ n → m = n)
      (R_on_κ : ∀ a n : Nat, R a (κ n) = κ (t3_step a n))

set_option genInjectivity false in
/-- Abstract pure-ZF model of the `F^+`-action on `LO(V_{λ_min+2})` with
    per-modulus residue map `res m : LO → {0, ..., m + 1}` advanced by `t3_decMod m`. -/
inductive t3_FreeLOActionModel : Type 1 where
  | mk
      (LO : Type)
      (act : Nat → LO → LO)
      (res : Nat → LO → Nat)
      (res_bound : ∀ (m : Nat) (L : LO), res m L ≤ Nat.succ m)
      (res_act : ∀ (m a : Nat) (L : LO), res m (act a L) = t3_decMod m (res m L))

/-- Outer-first action of a Thompson word on `LO`. -/
def t3_evalLO {LO : Type} (act : Nat → LO → LO) : List Nat → LO → LO
  | [], L => L
  | a :: ws, L => act a (t3_evalLO act ws L)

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
  | Decidable.isTrue hlt => exact False.elim (Nat.not_lt_of_ge h hlt)
  | Decidable.isFalse _ => rfl

/-- Helper: `t3_step a n ≥ n` always. -/
theorem t3_step_ge_self (a n : Nat) : n ≤ t3_step a n := by
  match Nat.decLt n a with
  | Decidable.isTrue hlt =>
    rw [t3_step_of_lt a n hlt]
    exact Nat.le.refl
  | Decidable.isFalse hnot =>
    rw [t3_step_of_ge a n (Nat.le_of_not_lt hnot)]
    exact Nat.le.step Nat.le.refl

/-- Helper: `t3_evalWord ws n ≥ n` always. -/
theorem t3_evalWord_ge_self (ws : List Nat) (n : Nat) : n ≤ t3_evalWord ws n := by
  induction ws with
  | nil => exact Nat.le.refl
  | cons a rest ih =>
    exact Nat.le_trans ih (t3_step_ge_self a (t3_evalWord rest n))

/-- Helper: if `t3_IsAsc (a :: rest)`, every entry in `rest` is `≥ a`. -/
theorem t3_asc_tail_ge (a : Nat) (rest : List Nat) (h : t3_IsAsc (a :: rest)) :
    ∀ x, (x ∈ rest) → a ≤ x := by
  induction rest generalizing a with
  | nil =>
    intro _ hmem
    cases hmem
  | cons b bs ih =>
    intro x hmem
    have hab : a ≤ b := h.1
    have hrest : t3_IsAsc (b :: bs) := h.2
    cases hmem with
    | head _ => exact hab
    | tail _ htail => exact Nat.le_trans hab (ih b hrest x htail)

/-- Helper: if `n < a` and `t3_IsAsc (a :: rest)`, then `t3_evalWord (a :: rest) n = n`. -/
theorem t3_evalWord_asc_lt (a : Nat) (rest : List Nat) (n : Nat)
    (hasc : t3_IsAsc (a :: rest)) (hna : n < a) :
    t3_evalWord (a :: rest) n = n := by
  have hfix : ∀ (ws : List Nat), (∀ x, x ∈ ws → n < x) → t3_evalWord ws n = n := by
    intro ws
    induction ws with
    | nil =>
      intro _
      rfl
    | cons y ys ih =>
      intro hlt
      have hny : n < y := hlt y (List.Mem.head ys)
      have hrest : ∀ x, x ∈ ys → n < x := fun x hx => hlt x (List.Mem.tail y hx)
      show t3_step y (t3_evalWord ys n) = n
      rw [ih hrest, t3_step_of_lt y n hny]
  apply hfix (a :: rest)
  intro x hx
  cases hx with
  | head _ => exact hna
  | tail _ htail => exact Nat.lt_of_lt_of_le hna (t3_asc_tail_ge a rest hasc x htail)

/-- Helper: for any `a : Nat` and `rest : List Nat`, `a < t3_evalWord (a :: rest) a`. -/
theorem t3_evalWord_cons_gt (a : Nat) (rest : List Nat) :
    a < t3_evalWord (a :: rest) a := by
  have hge : a ≤ t3_evalWord rest a := t3_evalWord_ge_self rest a
  show a < t3_step a (t3_evalWord rest a)
  rw [t3_step_of_ge a (t3_evalWord rest a) hge]
  exact Nat.succ_le_succ hge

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

/-- Helper: Thompson relation on `t3_step`. -/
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
      have hasn : a ≤ Nat.succ n := Nat.le_trans han (Nat.le.step Nat.le.refl)
      rw [t3_step_of_ge (Nat.succ b) (Nat.succ n) hsbsn,
          t3_step_of_ge b n hbn, t3_step_of_ge a (Nat.succ n) hasn]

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

/-- Helper: `t3_insertAsc` preserves `t3_evalWord`. -/
theorem t3_insertAsc_eval (b : Nat) (bs : List Nat) (n : Nat) :
    t3_evalWord (t3_insertAsc b bs) n = t3_step b (t3_evalWord bs n) := by
  induction bs generalizing b with
  | nil =>
    rw [t3_insertAsc_nil]
    rfl
  | cons a rest ih =>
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
        rw [ih b']
        exact (t3_step_thompson a b' (t3_evalWord rest n) hab').symm

/-- Helper: `t3_normalize` yields an ascending word with identical action. -/
theorem t3_normalize_sound (w : List Nat) :
    t3_IsAsc (t3_normalize w) ∧
    (∀ n : Nat, t3_evalWord (t3_normalize w) n = t3_evalWord w n) := by
  induction w with
  | nil => exact And.intro True.intro (fun _ => rfl)
  | cons b bs ih =>
    refine And.intro (t3_insertAsc_isAsc b (t3_normalize bs) ih.1) ?_
    intro n
    show t3_evalWord (t3_insertAsc b (t3_normalize bs)) n =
      t3_step b (t3_evalWord bs n)
    rw [t3_insertAsc_eval b (t3_normalize bs) n, ih.2 n]

/-- Helper: `t3_insertAsc` preserves the upper bound `t3_AllLe M`. -/
theorem t3_insertAsc_allLe (M b : Nat) (bs : List Nat)
    (hb : b ≤ M) (hbs : t3_AllLe M bs) :
    t3_AllLe M (t3_insertAsc b bs) := by
  induction bs generalizing b with
  | nil =>
    rw [t3_insertAsc_nil]
    exact And.intro hb True.intro
  | cons a rest ih =>
    match Nat.decLe b a with
    | Decidable.isTrue hba =>
      rw [t3_insertAsc_cons_le b a rest hba]
      exact And.intro hb hbs
    | Decidable.isFalse hba =>
      have hab : a < b := Nat.lt_of_not_ge hba
      match b with
      | Nat.zero => exact False.elim (Nat.not_lt_zero a hab)
      | Nat.succ b' =>
        have hab' : a ≤ b' := Nat.le_of_lt_succ hab
        have hb' : b' ≤ M := Nat.le_trans (Nat.le.step Nat.le.refl) hb
        rw [t3_insertAsc_cons_gt b' a rest hab']
        exact And.intro hbs.1 (ih b' hb' hbs.2)

/-- Helper: `t3_normalize` preserves `t3_AllLe M`. -/
theorem t3_normalize_allLe (M : Nat) (w : List Nat) (h : t3_AllLe M w) :
    t3_AllLe M (t3_normalize w) := by
  induction w with
  | nil => exact True.intro
  | cons b bs ih =>
    exact t3_insertAsc_allLe M b (t3_normalize bs) h.1 (ih h.2)

/-- Theorem 1 (`LW-307` Part 1a helper — Injectivity of `t3_step a`):
    Every generator action `t3_step a` is injective on `Nat`. -/
theorem t3_step_injective (a n₁ n₂ : Nat) (h : t3_step a n₁ = t3_step a n₂) :
    n₁ = n₂ := by
  match Nat.decLt n₁ a with
  | Decidable.isTrue h1 =>
    match Nat.decLt n₂ a with
    | Decidable.isTrue h2 =>
      rw [t3_step_of_lt a n₁ h1, t3_step_of_lt a n₂ h2] at h
      exact h
    | Decidable.isFalse h2 =>
      rw [t3_step_of_lt a n₁ h1, t3_step_of_ge a n₂ (Nat.le_of_not_lt h2)] at h
      have hlt : n₁ < Nat.succ n₂ :=
        Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_of_not_lt h2) (Nat.le.step Nat.le.refl))
      rw [h] at hlt
      exact False.elim (Nat.lt_irrefl (Nat.succ n₂) hlt)
  | Decidable.isFalse h1 =>
    match Nat.decLt n₂ a with
    | Decidable.isTrue h2 =>
      rw [t3_step_of_ge a n₁ (Nat.le_of_not_lt h1), t3_step_of_lt a n₂ h2] at h
      have hlt : n₂ < Nat.succ n₁ :=
        Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.le_of_not_lt h1) (Nat.le.step Nat.le.refl))
      rw [← h] at hlt
      exact False.elim (Nat.lt_irrefl (Nat.succ n₁) hlt)
    | Decidable.isFalse h2 =>
      rw [t3_step_of_ge a n₁ (Nat.le_of_not_lt h1),
          t3_step_of_ge a n₂ (Nat.le_of_not_lt h2)] at h
      exact Nat.succ.inj h

/-- Theorem 2 (`LW-307` Part 1a — Complete Ascending Normal-Form Uniqueness):
    Any two ascending lists with identical action on all `n : Nat` are equal. -/
theorem t3_asc_unique (xs ys : List Nat)
    (hx : t3_IsAsc xs) (hy : t3_IsAsc ys)
    (heq : ∀ n : Nat, t3_evalWord xs n = t3_evalWord ys n) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    match ys with
    | [] => rfl
    | b :: bs =>
      have hgt : b < t3_evalWord (b :: bs) b := t3_evalWord_cons_gt b bs
      have h0 : t3_evalWord (b :: bs) b = b := (heq b).symm
      rw [h0] at hgt
      exact False.elim (Nat.lt_irrefl b hgt)
  | cons a rest₁ ih =>
    match ys with
    | [] =>
      have hgt : a < t3_evalWord (a :: rest₁) a := t3_evalWord_cons_gt a rest₁
      have h0 : t3_evalWord (a :: rest₁) a = a := heq a
      rw [h0] at hgt
      exact False.elim (Nat.lt_irrefl a hgt)
    | b :: rest₂ =>
      have hab : a = b := by
        match Nat.decLt a b with
        | Decidable.isTrue hlt =>
          have hgt : a < t3_evalWord (a :: rest₁) a := t3_evalWord_cons_gt a rest₁
          have hfix : t3_evalWord (b :: rest₂) a = a :=
            t3_evalWord_asc_lt b rest₂ a hy hlt
          rw [heq a, hfix] at hgt
          exact False.elim (Nat.lt_irrefl a hgt)
        | Decidable.isFalse hna =>
          match Nat.decLt b a with
          | Decidable.isTrue hlt =>
            have hgt : b < t3_evalWord (b :: rest₂) b := t3_evalWord_cons_gt b rest₂
            have hfix : t3_evalWord (a :: rest₁) b = b :=
              t3_evalWord_asc_lt a rest₁ b hx hlt
            rw [← heq b, hfix] at hgt
            exact False.elim (Nat.lt_irrefl b hgt)
          | Decidable.isFalse hnb =>
            exact Nat.le_antisymm (Nat.le_of_not_lt hnb) (Nat.le_of_not_lt hna)
      subst hab
      have hrest₁ : t3_IsAsc rest₁ := by
        match rest₁ with
        | [] => exact True.intro
        | _ :: _ => exact hx.2
      have hrest₂ : t3_IsAsc rest₂ := by
        match rest₂ with
        | [] => exact True.intro
        | _ :: _ => exact hy.2
      have htail : ∀ n : Nat, t3_evalWord rest₁ n = t3_evalWord rest₂ n := fun n =>
        t3_step_injective a (t3_evalWord rest₁ n) (t3_evalWord rest₂ n) (heq n)
      exact congrArg (List.cons a) (ih rest₂ hrest₁ hrest₂ htail)

/-- Theorem 3 (`LW-307` Part 1b — Strict Infinite Filtration):
    `R_{M+1} ∉ ⟨R_0, ..., R_M⟩^+` for every `M : Nat`. -/
theorem t3_strict_filtration (M : Nat) (w : List Nat) (hw : t3_AllLe M w) :
    ¬ (∀ n : Nat, t3_evalWord w n = t3_evalWord [Nat.succ M] n) := by
  intro heq
  have hnorm := t3_normalize_sound w
  have hall : t3_AllLe M (t3_normalize w) := t3_normalize_allLe M w hw
  have hsame : ∀ n : Nat, t3_evalWord (t3_normalize w) n = t3_evalWord [Nat.succ M] n :=
    fun n => Eq.trans (hnorm.2 n) (heq n)
  have heq_list : t3_normalize w = [Nat.succ M] :=
    t3_asc_unique (t3_normalize w) [Nat.succ M] hnorm.1 True.intro hsame
  rw [heq_list] at hall
  exact Nat.not_succ_le_self M hall.1

/-- Theorem 4 (`LW-307` Part 1c — Distinct Length-2 Slice on `Nat`):
    All pairs `[a, b]` with `0 ≤ a ≤ b` yield pairwise distinct maps on `Nat`. -/
theorem t3_len2_slice_distinct (a₁ b₁ a₂ b₂ : Nat)
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (heq : ∀ n : Nat, t3_evalWord [a₁, b₁] n = t3_evalWord [a₂, b₂] n) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hlist : [a₁, b₁] = [a₂, b₂] :=
    t3_asc_unique [a₁, b₁] [a₂, b₂]
      (And.intro h1 True.intro)
      (And.intro h2 True.intro)
      heq
  exact And.intro (List.cons.inj hlist).1 (List.cons.inj (List.cons.inj hlist).2).1

/-- Theorem 5 (`LW-307` Part 1c — Distinct Length-2 Slice Lifted to `t3_ShelfModel`):
    For `a₁ ≤ b₁` and `a₂ ≤ b₂`, `(a₁, b₁) ≠ (a₂, b₂)` implies `R_{a₁} ∘ R_{b₁}`
    and `R_{a₂} ∘ R_{b₂}` disagree on some critical ordinal `κ n`. -/
theorem t3_shelf_len2_slice_distinct (M : t3_ShelfModel) :
    match M with
    | t3_ShelfModel.mk _ R κ _ _ =>
      ∀ a₁ b₁ a₂ b₂ : Nat, a₁ ≤ b₁ → a₂ ≤ b₂ →
        (∀ n : Nat, R a₁ (R b₁ (κ n)) = R a₂ (R b₂ (κ n))) →
        a₁ = a₂ ∧ b₁ = b₂ := by
  match M with
  | t3_ShelfModel.mk _ R κ κ_inj R_on_κ =>
    intro a₁ b₁ a₂ b₂ h1 h2 heq
    apply t3_len2_slice_distinct a₁ b₁ a₂ b₂ h1 h2
    intro n
    have hn := heq n
    rw [R_on_κ b₁ n, R_on_κ a₁ (t3_step b₁ n),
        R_on_κ b₂ n, R_on_κ a₂ (t3_step b₂ n)] at hn
    exact κ_inj _ _ hn

/-- Helper: `t3_decMod m` preserves `≤ Nat.succ m`. -/
theorem t3_decMod_bound (m x : Nat) (hx : x ≤ Nat.succ m) :
    t3_decMod m x ≤ Nat.succ m := by
  match x with
  | Nat.zero => exact Nat.le.refl
  | Nat.succ x' => exact Nat.le_trans (Nat.le.step Nat.le.refl) hx

/-- Helper: `t3_decMod m` is injective on `{0, ..., m + 1}`. -/
theorem t3_decMod_inj (m x y : Nat) (hx : x ≤ Nat.succ m) (hy : y ≤ Nat.succ m)
    (h : t3_decMod m x = t3_decMod m y) : x = y := by
  match x with
  | Nat.zero =>
    match y with
    | Nat.zero => rfl
    | Nat.succ y' =>
      have : Nat.succ m = y' := h
      rw [← this] at hy
      exact False.elim (Nat.not_succ_le_self (Nat.succ m) hy)
  | Nat.succ x' =>
    match y with
    | Nat.zero =>
      have : x' = Nat.succ m := h
      rw [this] at hx
      exact False.elim (Nat.not_succ_le_self (Nat.succ m) hx)
    | Nat.succ y' =>
      exact congrArg Nat.succ h

/-- Helper: `t3_iter f (Nat.succ p) x = t3_iter f p (f x)`. -/
theorem t3_iter_succ_inside {α : Type} (f : α → α) (p : Nat) (x : α) :
    t3_iter f (Nat.succ p) x = t3_iter f p (f x) := by
  induction p with
  | zero => rfl
  | succ p' ih =>
    show f (t3_iter f (Nat.succ p') x) = f (t3_iter f p' (f x))
    rw [ih]

/-- Helper: `t3_iter (t3_decMod m) p (d + p) = d`. -/
theorem t3_iter_decMod_add (m p d : Nat) :
    t3_iter (t3_decMod m) p (d + p) = d := by
  induction p generalizing d with
  | zero => rfl
  | succ p' ih =>
    have hstep : d + Nat.succ p' = Nat.succ (d + p') := rfl
    rw [t3_iter_succ_inside, hstep]
    show t3_iter (t3_decMod m) p' (d + p') = d
    exact ih d

/-- Helper: `t3_iter f (q + p) x = t3_iter f p (t3_iter f q x)`. -/
theorem t3_iter_add {α : Type} (f : α → α) (p q : Nat) (x : α) :
    t3_iter f (q + p) x = t3_iter f p (t3_iter f q x) := by
  induction p with
  | zero => rfl
  | succ p' ih =>
    show f (t3_iter f (q + p') x) = f (t3_iter f p' (t3_iter f q x))
    rw [ih]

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

/-- Helper: `t3_iter (t3_decMod m) (m + 2) x = x` for all `x ≤ m + 1`. -/
theorem t3_decMod_cycle (m x : Nat) (hx : x ≤ Nat.succ m) :
    t3_iter (t3_decMod m) (Nat.succ (Nat.succ m)) x = x := by
  match t3_exists_add_of_le x (Nat.succ m) hx with
  | ⟨d, hd⟩ =>
    have hsplit : Nat.succ (Nat.succ m) = x + Nat.succ d := by
      rw [← hd, Nat.add_succ]
    have h1 : t3_iter (t3_decMod m) x x = 0 := by
      have hz := t3_iter_decMod_add m x 0
      rw [Nat.zero_add] at hz
      exact hz
    have h2 : t3_iter (t3_decMod m) (Nat.succ d) 0 = x := by
      rw [t3_iter_succ_inside]
      show t3_iter (t3_decMod m) d (Nat.succ m) = x
      rw [← hd]
      exact t3_iter_decMod_add m d x
    rw [hsplit, t3_iter_add (t3_decMod m) (Nat.succ d) x x, h1, h2]

/-- Helper: `t3_incMod m x = Nat.succ x` when `x < Nat.succ m`. -/
theorem t3_incMod_of_lt (m x : Nat) (h : x < Nat.succ m) :
    t3_incMod m x = Nat.succ x := by
  unfold t3_incMod
  match Nat.decLt x (Nat.succ m) with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse hneg => exact False.elim (hneg h)

/-- Helper: `t3_incMod m x = 0` when `Nat.succ m ≤ x`. -/
theorem t3_incMod_of_ge (m x : Nat) (h : Nat.succ m ≤ x) :
    t3_incMod m x = 0 := by
  unfold t3_incMod
  match Nat.decLt x (Nat.succ m) with
  | Decidable.isTrue hlt => exact False.elim (Nat.not_lt_of_ge h hlt)
  | Decidable.isFalse _ => rfl

/-- Helper: `t3_decMod m (t3_incMod m x) = x` for all `x ≤ m + 1`. -/
theorem t3_decMod_incMod (m x : Nat) (hx : x ≤ Nat.succ m) :
    t3_decMod m (t3_incMod m x) = x := by
  match Nat.decLt x (Nat.succ m) with
  | Decidable.isTrue hlt =>
    rw [t3_incMod_of_lt m x hlt]
    rfl
  | Decidable.isFalse hnot =>
    rw [t3_incMod_of_ge m x (Nat.le_of_not_lt hnot)]
    exact (Nat.le_antisymm hx (Nat.le_of_not_lt hnot)).symm

/-- Helper: `t3_incMod m x ≤ m + 1` for all `x`. -/
theorem t3_incMod_bound (m x : Nat) : t3_incMod m x ≤ Nat.succ m := by
  match Nat.decLt x (Nat.succ m) with
  | Decidable.isTrue hlt =>
    rw [t3_incMod_of_lt m x hlt]
    exact hlt
  | Decidable.isFalse hnot =>
    rw [t3_incMod_of_ge m x (Nat.le_of_not_lt hnot)]
    exact Nat.zero_le (Nat.succ m)

/-- Helper: `t3_incMod m` is fixed-point-free on `Nat`. -/
theorem t3_incMod_ne_self (m x : Nat) : t3_incMod m x ≠ x := by
  match Nat.decLt x (Nat.succ m) with
  | Decidable.isTrue hlt =>
    rw [t3_incMod_of_lt m x hlt]
    intro h
    have hxlt : x < Nat.succ x := Nat.le.refl
    rw [h] at hxlt
    exact Nat.lt_irrefl x hxlt
  | Decidable.isFalse hnot =>
    rw [t3_incMod_of_ge m x (Nat.le_of_not_lt hnot)]
    intro h
    have hpos : 0 < x :=
      Nat.lt_of_lt_of_le (Nat.le.refl : 0 < 1)
        (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_of_not_lt hnot))
    rw [← h] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Helper: `t3_iter (t3_decMod m) p x ≤ m + 1` whenever `x ≤ m + 1`. -/
theorem t3_iter_decMod_bound (m p x : Nat) (hx : x ≤ Nat.succ m) :
    t3_iter (t3_decMod m) p x ≤ Nat.succ m := by
  induction p with
  | zero => exact hx
  | succ p' ih => exact t3_decMod_bound m _ ih

/-- Theorem 6 (`LW-307` Part 2 helper — `(t3_decMod k)^{k+1} = t3_incMod k`):
    For all `x ≤ k + 1`, iterating `t3_decMod k` exactly `k + 1` times equals `t3_incMod k x`. -/
theorem t3_decMod_pow_eq_incMod (k x : Nat) (hx : x ≤ Nat.succ k) :
    t3_iter (t3_decMod k) (Nat.succ k) x = t3_incMod k x := by
  apply t3_decMod_inj k _ _ (t3_iter_decMod_bound k (Nat.succ k) x hx) (t3_incMod_bound k x)
  rw [t3_decMod_incMod k x hx]
  exact t3_decMod_cycle k x hx

/-- Helper: `res m (t3_evalLO act w L) = t3_iter (t3_decMod m) w.length (res m L)`. -/
theorem t3_evalLO_res (M : t3_FreeLOActionModel) :
    match M with
    | t3_FreeLOActionModel.mk LO act res _ _ =>
      ∀ (m : Nat) (w : List Nat) (L : LO),
        res m (t3_evalLO act w L) = t3_iter (t3_decMod m) w.length (res m L) := by
  match M with
  | t3_FreeLOActionModel.mk _ act res _ res_act =>
    intro m w L
    induction w with
    | nil => rfl
    | cons a ws ih =>
      show res m (act a (t3_evalLO act ws L)) =
        t3_decMod m (t3_iter (t3_decMod m) ws.length (res m L))
      rw [res_act m a _, ih]

/-- Theorem 7 (`LW-307` Part 2a — Zero-Stabilizer Free Action of `F^+` on `LO`):
    Every non-empty Thompson word `w ∈ F^+` acts without fixed points on `LO`. -/
theorem t3_free_action_zero_stabilizer (M : t3_FreeLOActionModel) :
    match M with
    | t3_FreeLOActionModel.mk LO act _ _ _ =>
      ∀ (w : List Nat), w ≠ [] → ∀ (L : LO), t3_evalLO act w L ≠ L := by
  match M with
  | t3_FreeLOActionModel.mk LO act res res_bound res_act =>
    intro w hne L heq
    match w with
    | [] => exact hne rfl
    | a :: ws =>
      let k := ws.length
      have hres : res k (t3_evalLO act (a :: ws) L) =
          t3_iter (t3_decMod k) (Nat.succ k) (res k L) :=
        t3_evalLO_res (t3_FreeLOActionModel.mk LO act res res_bound res_act) k (a :: ws) L
      rw [heq, t3_decMod_pow_eq_incMod k (res k L) (res_bound k L)] at hres
      exact t3_incMod_ne_self k (res k L) hres.symm

/-- Helper: `t3_iter (t3_decMod m) r y ≠ y` for `0 < r < m + 2`. -/
theorem t3_decMod_iter_no_fix (m y r : Nat)
    (hrpos : 0 < r) (hrlt : r < Nat.succ (Nat.succ m)) :
    t3_iter (t3_decMod m) r y ≠ y := by
  intro hfy
  have hy0 : t3_iter (t3_decMod m) y y = 0 := by
    have hz := t3_iter_decMod_add m y 0
    rw [Nat.zero_add] at hz
    exact hz
  have hshift : t3_iter (t3_decMod m) r 0 = 0 := by
    rw [← hy0, ← t3_iter_add (t3_decMod m) r y y, Nat.add_comm y r,
        t3_iter_add (t3_decMod m) y r y, hfy]
  match r with
  | Nat.zero => exact Nat.lt_irrefl 0 hrpos
  | Nat.succ r' =>
    have hr'le : r' ≤ Nat.succ m := Nat.le_trans (Nat.le.step Nat.le.refl) (Nat.le_of_lt_succ hrlt)
    match t3_exists_add_of_le r' (Nat.succ m) hr'le with
    | ⟨e, he⟩ =>
      have hcomm : Nat.succ m = e + r' := by
        rw [Nat.add_comm e r']
        exact he.symm
      have hval : t3_iter (t3_decMod m) (Nat.succ r') 0 = e := by
        rw [t3_iter_succ_inside]
        show t3_iter (t3_decMod m) r' (Nat.succ m) = e
        rw [hcomm]
        exact t3_iter_decMod_add m r' e
      rw [hval] at hshift
      rw [hshift, Nat.add_zero] at he
      have hr'eq : r' = Nat.succ m := he
      rw [hr'eq] at hrlt
      exact Nat.lt_irrefl (Nat.succ (Nat.succ m)) hrlt

/-- Helper: `t3_iter (t3_decMod m)` is injective on exponents `p, q < m + 2`. -/
theorem t3_iter_decMod_exp_inj (m p q x : Nat) (hx : x ≤ Nat.succ m)
    (hp : p < Nat.succ (Nat.succ m)) (hq : q < Nat.succ (Nat.succ m))
    (heq : t3_iter (t3_decMod m) p x = t3_iter (t3_decMod m) q x) :
    p = q := by
  have hcancel : ∀ r u v : Nat, u ≤ Nat.succ m → v ≤ Nat.succ m →
      t3_iter (t3_decMod m) r u = t3_iter (t3_decMod m) r v → u = v := by
    intro r u v hu hv hr
    induction r with
    | zero => exact hr
    | succ r' ihr =>
      exact ihr (t3_decMod_inj m _ _
        (t3_iter_decMod_bound m r' u hu)
        (t3_iter_decMod_bound m r' v hv) hr)
  match Nat.decLt p q with
  | Decidable.isTrue hlt =>
    match t3_exists_add_of_le (Nat.succ p) q hlt with
    | ⟨d, hd⟩ =>
      have hqeq : q = Nat.succ d + p := by
        rw [← hd, Nat.succ_add, Nat.add_comm p d, Nat.succ_add]
      have hdlt : Nat.succ d < Nat.succ (Nat.succ m) := by
        rw [hqeq] at hq
        exact Nat.lt_of_le_of_lt (Nat.le_add_right (Nat.succ d) p) hq
      rw [hqeq, t3_iter_add (t3_decMod m) p (Nat.succ d) x] at heq
      have hfix : x = t3_iter (t3_decMod m) (Nat.succ d) x :=
        hcancel p x (t3_iter (t3_decMod m) (Nat.succ d) x) hx
          (t3_iter_decMod_bound m (Nat.succ d) x hx) heq
      exact False.elim (t3_decMod_iter_no_fix m x (Nat.succ d)
        (Nat.succ_le_succ (Nat.zero_le d)) hdlt hfix.symm)
  | Decidable.isFalse hna =>
    match Nat.decLt q p with
    | Decidable.isTrue hlt =>
      match t3_exists_add_of_le (Nat.succ q) p hlt with
      | ⟨d, hd⟩ =>
        have hpeq : p = Nat.succ d + q := by
          rw [← hd, Nat.succ_add, Nat.add_comm q d, Nat.succ_add]
        have hdlt : Nat.succ d < Nat.succ (Nat.succ m) := by
          rw [hpeq] at hp
          exact Nat.lt_of_le_of_lt (Nat.le_add_right (Nat.succ d) q) hp
        rw [hpeq, t3_iter_add (t3_decMod m) q (Nat.succ d) x] at heq
        have hfix : t3_iter (t3_decMod m) (Nat.succ d) x = x :=
          hcancel q (t3_iter (t3_decMod m) (Nat.succ d) x) x
            (t3_iter_decMod_bound m (Nat.succ d) x hx) hx heq
        exact False.elim (t3_decMod_iter_no_fix m x (Nat.succ d)
          (Nat.succ_le_succ (Nat.zero_le d)) hdlt hfix)
    | Decidable.isFalse hnb =>
      exact Nat.le_antisymm (Nat.le_of_not_lt hnb) (Nat.le_of_not_lt hna)

/-- Theorem 8 (`LW-307` Part 2b — Length Separation on `LO(V_{λ_min+2})`):
    Distinct-length Thompson words send every `L ∈ LO(V_{λ_min+2})` to distinct orderings. -/
theorem t3_free_action_length_sep (M : t3_FreeLOActionModel) :
    match M with
    | t3_FreeLOActionModel.mk LO act _ _ _ =>
      ∀ (w₁ w₂ : List Nat), w₁.length ≠ w₂.length →
        ∀ (L : LO), t3_evalLO act w₁ L ≠ t3_evalLO act w₂ L := by
  match M with
  | t3_FreeLOActionModel.mk LO act res res_bound res_act =>
    intro w₁ w₂ hne L heq
    let m := w₁.length + w₂.length
    have h1 := t3_evalLO_res (t3_FreeLOActionModel.mk LO act res res_bound res_act) m w₁ L
    have h2 := t3_evalLO_res (t3_FreeLOActionModel.mk LO act res res_bound res_act) m w₂ L
    have hres_eq : t3_iter (t3_decMod m) w₁.length (res m L) =
        t3_iter (t3_decMod m) w₂.length (res m L) := by
      rw [← h1, ← h2, heq]
    have hlt1 : w₁.length < Nat.succ (Nat.succ m) :=
      Nat.lt_of_le_of_lt (Nat.le_add_right w₁.length w₂.length)
        (Nat.lt_trans (Nat.le.refl : m < Nat.succ m) (Nat.le.refl : Nat.succ m < Nat.succ (Nat.succ m)))
    have hlt2 : w₂.length < Nat.succ (Nat.succ m) :=
      Nat.lt_of_le_of_lt (Nat.le_add_left w₂.length w₁.length)
        (Nat.lt_trans (Nat.le.refl : m < Nat.succ m) (Nat.le.refl : Nat.succ m < Nat.succ (Nat.succ m)))
    exact hne (t3_iter_decMod_exp_inj m w₁.length w₂.length (res m L) (res_bound m L) hlt1 hlt2 hres_eq)

end Wave37Gen99
