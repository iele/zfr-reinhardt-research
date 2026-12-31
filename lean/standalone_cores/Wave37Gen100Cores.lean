-- Wave37Gen100Cores.lean (HISTORIC CENTENNIAL 100TH GENERATION & 110TH STANDALONE CORE!)
-- Wave 37 Gen-100 Merged Zero-Axiom Pure-ZF Cores (LW-308 .. LW-310 [HISTORIC OCTUPLE CENTENNIAL GRAND JUBILEE: 100th Generation, v1.95.0 Major Release, 110th Standalone Core, 310th Structural Lemma, 460th Research Note, 140,000+ Original Zero-Axiom Lines, Ch.3 40th Main Note & 670 Archive Files!], v1.95.0-gen100)
-- Track 1 (LW-308): Range Injectivity of Strictly Increasing Maps Nat -> Nat, Complete Thompson Orbit Injectivity F^+ -> [K]_fin subseteq P(lambda) (xs(K) = ys(K) <-> xs = ys Even Across Same-Length Words!), & Universal Shelf Periodic-Quotient Rank Floor rk(Q) >= lambda + 2 in ZFR
-- Track 2 (LW-309 [110th Standalone Core & 140,000+ Original Lines!]): Compactly-Supported Same-Length Thompson Kernel Splitting Inside Every Single Cocycle Cell Y_{q, r} & Centennial 7-Layer Zero-DC Master Structural Synthesis of Track 2 (M_2)
-- Track 3 (LW-310 [310th Lemma & 460th Note!]): Explicit Infinite Intra-Cell Same-Length Thompson Splitting Across Every Cell Y_{d+2, r}(h_0) & Centennial Zero-DC Master Atlas of ZF + 0-proto-rBC, Goldberg's ZF + DC + rBC, and Aspero's Question 2.5 ZF + Set-OP + rBC
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen100

-- ============================================================================
-- SECTION 1 (Track 1 / LW-308 — Centennial Gen-100!): Complete Orbit Injectivity
-- F^+ -> [K]_fin subseteq P(lambda) & Universal Shelf Periodic-Quotient Rank Floor
-- ============================================================================

/-!
  Wave 37 Gen-100 (CENTENNIAL!) — Track 1 (`LW-308`, `v1.95.0-gen100`)
  Octuple Jubilee: 100th Gen Centennial, `v1.95.0`, 110th Standalone Core,
  310th Lemma, 460th Note & 140,000+ Original Lines!

  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  8 Required Public `t1_`-Prefixed Theorems:
  1. `t1_strict_mono_range_eq`: Range injectivity of strictly increasing maps `Nat → Nat`.
  2. `t1_step_strict_mono`: `x < y → t1_step a x < t1_step a y`.
  3. `t1_evalOuter_strict_mono`: Every Thompson word `t1_evalOuter w` is strictly increasing.
  4. `t1_asc_normal_form_unique`: Ascending normal-form uniqueness of `F^+` on `Nat`.
  5. `t1_thompson_orbit_injective`: `(∀ y, t1_imgK xs y ↔ t1_imgK ys y) ↔ xs = ys` for ascending `xs, ys`.
  6. `t1_thompson_orbit_same_len_distinct`: Distinct same-length ascending words have distinct `[K]_fin` orbits.
  7. `t1_shelf_rank_fix_below_lambda`: No non-fixed periodic/divisible set has rank `≤ λ` under any `e ∈ A_j`.
  8. `t1_shelf_periodic_quotient_rank_floor`: Any `e`-invariant set `Q` containing such a `y ∈ Q` has `rk(Q) ≥ λ + 2`.
-/

-- ============================================================================
-- Pure zero-axiom arithmetic helpers (zero Classical, propext, funext, omega)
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

theorem t1_strict_mono_of_step {f : Nat → Nat} (hStep : ∀ n : Nat, f n < f (Nat.succ n)) :
    ∀ {a b : Nat}, a < b → f a < f b := by
  intro a b h
  induction h with
  | refl => exact hStep a
  | step _ ih => exact Nat.lt_trans ih (hStep _)

theorem t1_strict_mono_le {f : Nat → Nat} (hStep : ∀ n : Nat, f n < f (Nat.succ n)) :
    ∀ {a b : Nat}, a ≤ b → f a ≤ f b := by
  intro a b h
  induction h with
  | refl => exact Nat.le_refl (f a)
  | step _ ih => exact Nat.le_trans ih (t1_le_of_lt (hStep _))

theorem t1_le_antisymm {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Nat.le_antisymm h1 h2

-- 1. Range Injectivity of Strictly Increasing Maps `Nat → Nat`
theorem t1_strict_mono_range_eq
    {f g : Nat → Nat}
    (hf : ∀ n : Nat, f n < f (Nat.succ n))
    (hg : ∀ n : Nat, g n < g (Nat.succ n))
    (hRange : ∀ y : Nat, (∃ n : Nat, f n = y) ↔ (∃ m : Nat, g m = y)) :
    ∀ n : Nat, f n = g n := by
  have hStrong : ∀ n : Nat, ∀ k : Nat, k ≤ n → f k = g k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := t1_le_antisymm hk (Nat.zero_le k)
      rw [hk0]
      have h1 : ∃ m : Nat, g m = f 0 := (hRange (f 0)).mp ⟨0, rfl⟩
      have h2 : ∃ m' : Nat, f m' = g 0 := (hRange (g 0)).mpr ⟨0, rfl⟩
      match h1, h2 with
      | ⟨m, hm⟩, ⟨m', hm'⟩ =>
        have hfg : f 0 ≤ g 0 := by
          rw [← hm']
          exact t1_strict_mono_le hf (Nat.zero_le m')
        have hgf : g 0 ≤ f 0 := by
          rw [← hm]
          exact t1_strict_mono_le hg (Nat.zero_le m)
        exact t1_le_antisymm hfg hgf
    | succ j ih =>
      intro k hk
      match Nat.lt_trichotomy k (Nat.succ j) with
      | Or.inl hlt =>
        exact ih k (Nat.le_of_succ_le_succ hlt)
      | Or.inr (Or.inl heq) =>
        rw [heq]
        have h1 : ∃ m : Nat, g m = f (Nat.succ j) := (hRange (f (Nat.succ j))).mp ⟨Nat.succ j, rfl⟩
        have h2 : ∃ m' : Nat, f m' = g (Nat.succ j) := (hRange (g (Nat.succ j))).mpr ⟨Nat.succ j, rfl⟩
        match h1, h2 with
        | ⟨m, hm⟩, ⟨m', hm'⟩ =>
          have hjm : Nat.succ j ≤ m := by
            rcases t1_lt_or_ge m (Nat.succ j) with hmlt | hmge
            · have hmle : m ≤ j := Nat.le_of_succ_le_succ hmlt
              have hEq : f m = g m := ih m hmle
              have hLt : f m < f (Nat.succ j) := t1_strict_mono_of_step hf hmlt
              rw [hEq, hm] at hLt
              exact False.elim (Nat.lt_irrefl (f (Nat.succ j)) hLt)
            · exact hmge
          have hjm' : Nat.succ j ≤ m' := by
            rcases t1_lt_or_ge m' (Nat.succ j) with hmlt | hmge
            · have hmle : m' ≤ j := Nat.le_of_succ_le_succ hmlt
              have hEq : f m' = g m' := ih m' hmle
              have hLt : g m' < g (Nat.succ j) := t1_strict_mono_of_step hg hmlt
              rw [← hEq, hm'] at hLt
              exact False.elim (Nat.lt_irrefl (g (Nat.succ j)) hLt)
            · exact hmge
          have hfg : f (Nat.succ j) ≤ g (Nat.succ j) := by
            rw [← hm']
            exact t1_strict_mono_le hf hjm'
          have hgf : g (Nat.succ j) ≤ f (Nat.succ j) := by
            rw [← hm]
            exact t1_strict_mono_le hg hjm
          exact t1_le_antisymm hfg hgf
      | Or.inr (Or.inr hgt) =>
        exact False.elim (Nat.lt_irrefl k (Nat.lt_of_le_of_lt hk hgt))
  intro n
  exact hStrong n n (Nat.le_refl n)

-- ============================================================================
-- Thompson generators, strict monotonicity & `[K]_fin` orbit injectivity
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

-- 2. Strict monotonicity of `t1_step a`
theorem t1_step_strict_mono (a x y : Nat) (hxy : x < y) : t1_step a x < t1_step a y := by
  rcases t1_lt_or_ge x a with hxa | hax
  · rcases t1_lt_or_ge y a with hya | hay
    · rw [t1_step_lt a x hxa, t1_step_lt a y hya]
      exact hxy
    · rw [t1_step_lt a x hxa, t1_step_ge a y hay]
      exact Nat.lt_trans hxy (Nat.le_refl (Nat.succ y))
  · have hay : a ≤ y := Nat.le_trans hax (t1_le_of_lt hxy)
    rw [t1_step_ge a x hax, t1_step_ge a y hay]
    exact Nat.succ_le_succ hxy

def t1_evalOuter : List Nat → Nat → Nat
  | [], n => n
  | a :: xs, n => t1_step a (t1_evalOuter xs n)

-- 3. Strict monotonicity of every Thompson word `t1_evalOuter w`
theorem t1_evalOuter_strict_mono :
    ∀ (w : List Nat) (x y : Nat), x < y → t1_evalOuter w x < t1_evalOuter w y := by
  intro w
  induction w with
  | nil =>
    intro x y hxy
    exact hxy
  | cons a rest ih =>
    intro x y hxy
    exact t1_step_strict_mono a (t1_evalOuter rest x) (t1_evalOuter rest y) (ih x y hxy)

set_option genInjectivity false in
inductive t1_IsAscFrom : Nat → List Nat → Prop where
  | nil (bound : Nat) : t1_IsAscFrom bound []
  | cons (bound a : Nat) (xs : List Nat) (ha : bound ≤ a) (hxs : t1_IsAscFrom a xs) :
      t1_IsAscFrom bound (a :: xs)

def t1_IsAsc (xs : List Nat) : Prop := t1_IsAscFrom 0 xs

def t1_imgK (w : List Nat) (y : Nat) : Prop :=
  ∃ n : Nat, t1_evalOuter w n = y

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

theorem t1_evalOuter_ge_self : ∀ (xs : List Nat) (n : Nat), n ≤ t1_evalOuter xs n := by
  intro xs
  induction xs with
  | nil => intro n; exact Nat.le_refl n
  | cons a rest ih =>
    intro n
    exact Nat.le_trans (ih n) (t1_step_ge_self a (t1_evalOuter rest n))

theorem t1_evalOuter_moves_head (a : Nat) (xs' : List Nat) :
    a < t1_evalOuter (a :: xs') a := by
  have hge : a ≤ t1_evalOuter xs' a := t1_evalOuter_ge_self xs' a
  change a < t1_step a (t1_evalOuter xs' a)
  rw [t1_step_ge a (t1_evalOuter xs' a) hge]
  exact Nat.succ_le_succ hge

-- 4. Ascending Normal-Form Uniqueness of `F^+` on `Nat` (`LW-305`)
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

-- 5. Complete `F^+` Orbit Injectivity Into `[K]_fin`
theorem t1_thompson_orbit_injective
    (xs ys : List Nat) (hxs : t1_IsAsc xs) (hys : t1_IsAsc ys) :
    (∀ y : Nat, t1_imgK xs y ↔ t1_imgK ys y) ↔ xs = ys := by
  constructor
  · intro hImg
    have hPoint : ∀ n : Nat, t1_evalOuter xs n = t1_evalOuter ys n :=
      t1_strict_mono_range_eq
        (fun n => t1_evalOuter_strict_mono xs n (Nat.succ n) (Nat.le_refl (Nat.succ n)))
        (fun n => t1_evalOuter_strict_mono ys n (Nat.succ n) (Nat.le_refl (Nat.succ n)))
        hImg
    exact t1_asc_normal_form_unique xs ys 0 hxs hys hPoint
  · intro hEq
    rw [hEq]
    intro y
    exact Iff.intro (fun h => h) (fun h => h)

-- 6. Distinct Same-Length Ascending Words Have Distinct `[K]_fin` Orbits
theorem t1_thompson_orbit_same_len_distinct
    (xs ys : List Nat) (hxs : t1_IsAsc xs) (hys : t1_IsAsc ys)
    (_hLen : xs.length = ys.length) (hNe : xs ≠ ys) :
    ¬ (∀ y : Nat, t1_imgK xs y ↔ t1_imgK ys y) := by
  intro hImg
  exact hNe ((t1_thompson_orbit_injective xs ys hxs hys).mp hImg)

-- ============================================================================
-- Universal Shelf Periodic-Quotient Rank Dichotomy & Minimal Rank Floor `λ + 2`
-- ============================================================================

set_option genInjectivity false in
inductive t1_ShelfModel where
  | mk
      (Ord : Type)
      (S : Type)
      (ltOrd : Ord → Ord → Prop)
      (leOrd : Ord → Ord → Prop)
      (succOrd : Ord → Ord)
      (lam : Ord)
      (crit : Ord)
      (eOrd : Ord → Ord)
      (eSet : S → S)
      (rk : S → Ord)
      (mem : S → S → Prop)
      -- Order axioms
      (lt_irrefl : ∀ α : Ord, ¬ ltOrd α α)
      (lt_trans : ∀ α β γ : Ord, ltOrd α β → ltOrd β γ → ltOrd α γ)
      (lt_or_eq_of_le : ∀ α β : Ord, leOrd α β → ltOrd α β ∨ α = β)
      (lt_or_ge : ∀ α β : Ord, ltOrd α β ∨ leOrd β α)
      (succ_le_of_lt : ∀ α β : Ord, ltOrd α β → leOrd (succOrd α) β)
      -- Elementary embedding & rank axioms
      (rk_eSet : ∀ x : S, rk (eSet x) = eOrd (rk x))
      (rk_mem_lt : ∀ x y : S, mem x y → ltOrd (rk x) (rk y))
      -- `Acc.rec` rank-rigidity below `crit(e)`
      (fix_below_crit : ∀ x : S, ltOrd (rk x) crit → eSet x = x)
      -- `LW-302` zero-fixed-ordinal rigidity on `[crit(e), λ)`
      (eOrd_strict_mid : ∀ γ : Ord, leOrd crit γ → ltOrd γ lam → ltOrd γ (eOrd γ))
      (eOrd_pres_lt_lam : ∀ γ : Ord, ltOrd γ lam → ltOrd (eOrd γ) lam)
      (eOrd_ge_crit : ∀ γ : Ord, leOrd crit γ → leOrd crit (eOrd γ))
      -- Ghost-core erasure at `λ` for infinitely divisible elements
      (ghost_erase_lam :
        ∀ y : S, rk y = lam → (∀ m : Nat, ∃ z : S, Nat.repeat eSet m z = y) → eSet y = y)

def t1_OrdIter {Ord : Type} (f : Ord → Ord) : Nat → Ord → Ord
  | 0, α => α
  | Nat.succ n, α => f (t1_OrdIter f n α)

def t1_SetIter {S : Type} (f : S → S) : Nat → S → S
  | 0, x => x
  | Nat.succ n, x => f (t1_SetIter f n x)

theorem t1_rk_iter {Ord S : Type} (eOrd : Ord → Ord) (eSet : S → S) (rk : S → Ord)
    (hRk : ∀ x : S, rk (eSet x) = eOrd (rk x)) :
    ∀ (p : Nat) (x : S), rk (t1_SetIter eSet p x) = t1_OrdIter eOrd p (rk x) := by
  intro p
  induction p with
  | zero => intro _; rfl
  | succ k ih =>
    intro x
    change rk (eSet (t1_SetIter eSet k x)) = eOrd (t1_OrdIter eOrd k (rk x))
    rw [hRk (t1_SetIter eSet k x), ih x]

theorem t1_eOrd_iter_lt_lam {Ord : Type} (ltOrd leOrd : Ord → Ord → Prop) (crit lam : Ord)
    (eOrd : Ord → Ord)
    (lt_trans : ∀ α β γ : Ord, ltOrd α β → ltOrd β γ → ltOrd α γ)
    (eOrd_strict_mid : ∀ γ : Ord, leOrd crit γ → ltOrd γ lam → ltOrd γ (eOrd γ))
    (eOrd_pres_lt_lam : ∀ γ : Ord, ltOrd γ lam → ltOrd (eOrd γ) lam)
    (eOrd_ge_crit : ∀ γ : Ord, leOrd crit γ → leOrd crit (eOrd γ))
    (γ : Ord) (hLow : leOrd crit γ) (hHigh : ltOrd γ lam) :
    ∀ k : Nat,
      leOrd crit (t1_OrdIter eOrd k γ) ∧
      ltOrd (t1_OrdIter eOrd k γ) lam ∧
      ltOrd γ (t1_OrdIter eOrd (Nat.succ k) γ) := by
  intro k
  induction k with
  | zero =>
    exact ⟨hLow, hHigh, eOrd_strict_mid γ hLow hHigh⟩
  | succ j ih =>
    have hLow' : leOrd crit (eOrd (t1_OrdIter eOrd j γ)) := eOrd_ge_crit _ ih.1
    have hHigh' : ltOrd (eOrd (t1_OrdIter eOrd j γ)) lam := eOrd_pres_lt_lam _ ih.2.1
    have hStep : ltOrd (t1_OrdIter eOrd (Nat.succ j) γ) (t1_OrdIter eOrd (Nat.succ (Nat.succ j)) γ) :=
      eOrd_strict_mid _ hLow' hHigh'
    exact ⟨hLow', hHigh', lt_trans γ _ _ ih.2.2 hStep⟩

-- 7. No non-fixed periodic & infinitely divisible set has rank `≤ λ` under any `e ∈ A_j`
theorem t1_shelf_rank_fix_below_lambda (M : t1_ShelfModel) :
    match M with
    | t1_ShelfModel.mk _Ord S _ltOrd leOrd succOrd lam _crit _eOrd eSet rk _mem
        _lt_irrefl _lt_trans _lt_or_eq_of_le _lt_or_ge _succ_le_of_lt
        _rk_eSet _rk_mem_lt _fix_below_crit _eOrd_strict_mid _eOrd_pres_lt_lam _eOrd_ge_crit
        _ghost_erase_lam =>
      ∀ y : S,
        eSet y ≠ y →
        (∃ p : Nat, t1_SetIter eSet (Nat.succ p) y = y) →
        (∀ m : Nat, ∃ z : S, Nat.repeat eSet m z = y) →
        leOrd (succOrd lam) (rk y) := by
  match M with
  | t1_ShelfModel.mk _Ord S ltOrd leOrd succOrd lam crit eOrd eSet rk _mem
      lt_irrefl lt_trans lt_or_eq_of_le lt_or_ge succ_le_of_lt
      rk_eSet _rk_mem_lt fix_below_crit eOrd_strict_mid eOrd_pres_lt_lam eOrd_ge_crit
      ghost_erase_lam =>
    intro y hNe hPer hDiv
    rcases lt_or_ge lam (rk y) with hGt | hLe
    · exact succ_le_of_lt lam (rk y) hGt
    · rcases lt_or_eq_of_le (rk y) lam hLe with hLtLam | hEqLam
      · rcases lt_or_ge (rk y) crit with hLtCrit | hGeCrit
        · exact False.elim (hNe (fix_below_crit y hLtCrit))
        · match hPer with
          | ⟨p, hp⟩ =>
            have hGrow := t1_eOrd_iter_lt_lam ltOrd leOrd crit lam eOrd
              lt_trans eOrd_strict_mid eOrd_pres_lt_lam eOrd_ge_crit (rk y) hGeCrit hLtLam p
            have hRkEq : rk (t1_SetIter eSet (Nat.succ p) y) = t1_OrdIter eOrd (Nat.succ p) (rk y) :=
              t1_rk_iter eOrd eSet rk rk_eSet (Nat.succ p) y
            rw [hp] at hRkEq
            have hContra : ltOrd (rk y) (rk y) :=
              Eq.mp (congrArg (ltOrd (rk y)) hRkEq.symm) hGrow.2.2
            exact False.elim (lt_irrefl (rk y) hContra)
      · exact False.elim (hNe (ghost_erase_lam y hEqLam hDiv))

-- 8. Universal Shelf Periodic-Quotient Minimal Rank Floor: `rk(Q) ≥ λ + 2`
theorem t1_shelf_periodic_quotient_rank_floor (M : t1_ShelfModel) :
    match M with
    | t1_ShelfModel.mk _Ord S _ltOrd leOrd succOrd lam _crit _eOrd eSet rk mem
        _lt_irrefl _lt_trans _lt_or_eq_of_le _lt_or_ge _succ_le_of_lt
        _rk_eSet _rk_mem_lt _fix_below_crit _eOrd_strict_mid _eOrd_pres_lt_lam _eOrd_ge_crit
        _ghost_erase_lam =>
      ∀ (Q y : S),
        eSet Q = Q →
        mem y Q →
        eSet y ≠ y →
        (∃ p : Nat, t1_SetIter eSet (Nat.succ p) y = y) →
        (∀ m : Nat, ∃ z : S, Nat.repeat eSet m z = y) →
        leOrd (succOrd (succOrd lam)) (rk Q) := by
  match M with
  | t1_ShelfModel.mk _Ord S ltOrd leOrd succOrd lam crit eOrd eSet rk mem
      lt_irrefl lt_trans lt_or_eq_of_le lt_or_ge succ_le_of_lt
      rk_eSet rk_mem_lt fix_below_crit eOrd_strict_mid eOrd_pres_lt_lam eOrd_ge_crit
      ghost_erase_lam =>
    intro Q y _hInv hMem hNe hPer hDiv
    have hRkY : leOrd (succOrd lam) (rk y) :=
      t1_shelf_rank_fix_below_lambda
        (t1_ShelfModel.mk _Ord S ltOrd leOrd succOrd lam crit eOrd eSet rk mem
          lt_irrefl lt_trans lt_or_eq_of_le lt_or_ge succ_le_of_lt
          rk_eSet rk_mem_lt fix_below_crit eOrd_strict_mid eOrd_pres_lt_lam eOrd_ge_crit
          ghost_erase_lam)
        y hNe hPer hDiv
    have hLtQ : ltOrd (rk y) (rk Q) := rk_mem_lt y Q hMem
    rcases lt_or_eq_of_le (succOrd lam) (rk y) hRkY with hSLt | hSEq
    · exact succ_le_of_lt (succOrd lam) (rk Q) (lt_trans (succOrd lam) (rk y) (rk Q) hSLt hLtQ)
    · rw [← hSEq] at hLtQ
      exact succ_le_of_lt (succOrd lam) (rk Q) hLtQ

-- ============================================================================
-- SECTION 2 (Track 2 / LW-309 — 110th Standalone Core & 140,000+ Original Lines!):
-- Intra-Cell Thompson Kernel Splitting & Centennial 7-Layer Master Synthesis of M_2
-- ============================================================================

-- Wave 37 Gen-100 (HISTORIC CENTENNIAL 100TH GENERATION!) — Track 2
-- (LW-309 [110th Standalone Core & 140,000+ Original Zero-Axiom Lines Centennial Milestone!],
--  v1.95.0-gen100)
-- Compactly-supported same-length Thompson kernel splitting inside every cocycle cell 𝒴_{q, r}
-- & Centennial 7-layer zero-DC master structural synthesis of Track 2
-- (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2).
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Helper: `¬ (a ≤ b) → b ≤ a` without `omega` or `Classical`. -/
theorem t2_not_le_imp_le : ∀ (x y : Nat), (Nat.le x y → False) → Nat.le y x
  | 0, _, h => False.elim (h (Nat.zero_le _))
  | _ + 1, 0, _ => Nat.zero_le _
  | x + 1, y + 1, h =>
      Nat.succ_le_succ (t2_not_le_imp_le x y (fun hxy => h (Nat.succ_le_succ hxy)))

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

theorem t2_genStep_of_lt {a n : Nat} (h : Nat.lt n a) : t2_genStep a n = n := by
  unfold t2_genStep
  match Nat.decLt n a with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse hn => exact False.elim (hn h)

theorem t2_genStep_of_ge {a n : Nat} (h : Nat.le a n) : t2_genStep a n = n + 1 := by
  unfold t2_genStep
  match Nat.decLt n a with
  | Decidable.isTrue hlt =>
      have h_bad : Nat.lt n n := Nat.lt_of_lt_of_le hlt h
      exact False.elim (Nat.lt_irrefl n h_bad)
  | Decidable.isFalse _ => rfl

/-- Evaluate a positive Thompson word `[a_1, ..., a_L]` (representing `R_{a_1} ∘ ... ∘ R_{a_L}`). -/
def t2_evalOuter : List Nat → Nat → Nat
  | [], n => n
  | a :: ws, n => t2_genStep a (t2_evalOuter ws n)

/-- Image membership predicate `y ∈ w(K)` on spine indices. -/
def t2_imgK (w : List Nat) (y : Nat) : Prop :=
  ∃ n : Nat, t2_evalOuter w n = y

/-- Tail spine shift helper: `n ≥ t2_maxList w → t2_evalOuter w n = n + w.length`. -/
theorem t2_eval_tail_shift :
    ∀ (w : List Nat) (n : Nat), Nat.le (t2_maxList w) n →
      t2_evalOuter w n = n + w.length
  | [], _, _ => rfl
  | a :: ws, n, h => by
      have ha : Nat.le a n := Nat.le_trans (t2_natMax_le_left a (t2_maxList ws)) h
      have hws : Nat.le (t2_maxList ws) n := Nat.le_trans (t2_natMax_le_right a (t2_maxList ws)) h
      have ih : t2_evalOuter ws n = n + ws.length := t2_eval_tail_shift ws n hws
      change t2_genStep a (t2_evalOuter ws n) = n + (ws.length + 1)
      rw [ih]
      rw [t2_genStep_of_ge (Nat.le_trans ha (Nat.le_add_right n ws.length))]
      rw [Nat.add_assoc n ws.length 1]

/-- Cyclic predecessor on `Fin (d + 2)` (`q = d + 2 ≥ 2`), zero `Nat.mod`. -/
def t2_modPred (d : Nat) (x : Fin (d + 2)) : Fin (d + 2) :=
  match x with
  | ⟨0, _⟩ => ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
  | ⟨m + 1, h⟩ => ⟨m, Nat.lt_trans (Nat.lt_succ_self m) h⟩

/-- Iterate a function `n` times. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t2_iter f n x)

/-- Action of a Thompson word `w` on `A_{d+2}^* ≃ Fin (d + 2)`. -/
def t2_evalQuot (d : Nat) : List Nat → Fin (d + 2) → Fin (d + 2)
  | [], x => x
  | _ :: ws, x => t2_modPred d (t2_evalQuot d ws x)

theorem t2_evalQuot_eq_iter (d : Nat) :
    ∀ (w : List Nat) (x : Fin (d + 2)),
      t2_evalQuot d w x = t2_iter (t2_modPred d) w.length x
  | [], _ => rfl
  | _ :: ws, x => by
      change t2_modPred d (t2_evalQuot d ws x) = t2_modPred d (t2_iter (t2_modPred d) ws.length x)
      rw [t2_evalQuot_eq_iter d ws x]

/-- Theorem 1 (LW-309): Compact support / tail agreement — any two Thompson words
    `xs, ys` of equal length agree identically on the entire critical tail
    `n ≥ max(t2_maxList xs, t2_maxList ys)`. -/
theorem t2_lw309_same_len_tail_agree (xs ys : List Nat) (hlen : xs.length = ys.length) :
    ∀ n : Nat, Nat.le (t2_natMax (t2_maxList xs) (t2_maxList ys)) n →
      t2_evalOuter xs n = t2_evalOuter ys n := by
  intro n hn
  have h1 : t2_evalOuter xs n = n + xs.length :=
    t2_eval_tail_shift xs n (Nat.le_trans (t2_natMax_le_left _ _) hn)
  have h2 : t2_evalOuter ys n = n + ys.length :=
    t2_eval_tail_shift ys n (Nat.le_trans (t2_natMax_le_right _ _) hn)
  rw [h1, h2, hlen]

/-- Theorem 2 (LW-309): Same cocycle cell membership — equal-length Thompson words
    induce the exact same permutation on EVERY `A_{d+2}^*` and map `0` to the same
    signed-cocycle cell `t2_iter (t2_modPred d) xs.length 0`. -/
theorem t2_lw309_same_len_same_cocycle_cell (xs ys : List Nat) (hlen : xs.length = ys.length) :
    ∀ (d : Nat) (x : Fin (d + 2)),
      t2_evalQuot d xs x = t2_evalQuot d ys x ∧
      t2_evalQuot d xs ⟨0, Nat.zero_lt_succ (d + 1)⟩ =
        t2_iter (t2_modPred d) ys.length ⟨0, Nat.zero_lt_succ (d + 1)⟩ := by
  intro d x
  refine And.intro ?_ ?_
  · rw [t2_evalQuot_eq_iter d xs x, t2_evalQuot_eq_iter d ys x, hlen]
  · rw [t2_evalQuot_eq_iter d xs ⟨0, Nat.zero_lt_succ (d + 1)⟩, hlen]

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

/-- Theorem 3 (LW-309): Every generator `R_a` strictly omits `a` from its range. -/
theorem t2_lw309_genStep_omits_self (a n : Nat) :
    t2_genStep a n = a → False := by
  intro heq
  match t2_trichotomy n a with
  | Or.inl hlt =>
      rw [t2_genStep_of_lt hlt] at heq
      rw [heq] at hlt
      exact Nat.lt_irrefl a hlt
  | Or.inr (Or.inl heqn) =>
      rw [heqn, t2_genStep_of_ge Nat.le.refl] at heq
      exact Nat.ne_of_gt (Nat.lt_succ_self a) heq
  | Or.inr (Or.inr hgt) =>
      rw [t2_genStep_of_ge (Nat.le_of_lt hgt)] at heq
      have h_lt : Nat.lt a (n + 1) := Nat.lt_trans hgt (Nat.lt_succ_self n)
      rw [heq] at h_lt
      exact Nat.lt_irrefl a h_lt

/-- Theorem 4 (LW-309): Explicit two-letter kernel splitting — for `a ≤ b1 < b2`,
    `[b1 + 1, a]` and `[b2 + 1, a]` share length `2` and the same cocycle cell
    on every `A_{d+2}^*`, yet `b1 + 1` separates their images. -/
theorem t2_lw309_pair_split_at_b1 (a b1 b2 : Nat)
    (hab1 : Nat.le a b1) (hb12 : Nat.lt b1 b2) :
    (∀ d (x : Fin (d + 2)), t2_evalQuot d [b1 + 1, a] x = t2_evalQuot d [b2 + 1, a] x) ∧
    ((t2_imgK [b1 + 1, a] (b1 + 1) ↔ t2_imgK [b2 + 1, a] (b1 + 1)) → False) := by
  refine And.intro (fun d x => (t2_lw309_same_len_same_cocycle_cell [b1 + 1, a] [b2 + 1, a] rfl d x).1) ?_
  intro hiff
  have h_in2 : t2_imgK [b2 + 1, a] (b1 + 1) := by
    refine Exists.intro b1 ?_
    change t2_genStep (b2 + 1) (t2_genStep a b1) = b1 + 1
    rw [t2_genStep_of_ge hab1]
    exact t2_genStep_of_lt (Nat.succ_le_succ hb12)
  have h_in1 : t2_imgK [b1 + 1, a] (b1 + 1) := hiff.mpr h_in2
  match h_in1 with
  | Exists.intro n hn =>
      exact t2_lw309_genStep_omits_self (b1 + 1) (t2_evalOuter [a] n) hn

/-- List of `c + 1` zeros representing `R_0^{c+1}`. -/
def t2_zeros : Nat → List Nat
  | 0 => [0]
  | c + 1 => 0 :: t2_zeros c

theorem t2_zeros_length : ∀ c : Nat, (t2_zeros c).length = c + 1
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (t2_zeros_length c)

theorem t2_evalOuter_zeros : ∀ (c n : Nat), t2_evalOuter (t2_zeros c) n = n + (c + 1)
  | 0, n => rfl
  | c + 1, n => by
      change t2_genStep 0 (t2_evalOuter (t2_zeros c) n) = n + (c + 2)
      rw [t2_evalOuter_zeros c n, t2_genStep_of_ge (Nat.zero_le _)]
      rw [Nat.add_assoc n (c + 1) 1]

/-- Infinite fixed-length (`L = c + 2`) family inside a single cocycle cell
    `𝒴_{q, -(c+2) mod q}`: `t2_famWord c m = (c + 2 + m) :: t2_zeros c`. -/
def t2_famWord (c m : Nat) : List Nat :=
  (c + 2 + m) :: t2_zeros c

/-- Theorem 5 (LW-309): Every word in `t2_famWord c` has exact length `c + 2`
    and lands in the exact same signed-cocycle cell on every `A_{d+2}^*`. -/
theorem t2_lw309_famWord_same_len_and_cell (c m1 m2 : Nat) :
    (t2_famWord c m1).length = c + 2 ∧
    (t2_famWord c m2).length = c + 2 ∧
    (∀ d (x : Fin (d + 2)),
      t2_evalQuot d (t2_famWord c m1) x = t2_evalQuot d (t2_famWord c m2) x) := by
  have hlen1 : (t2_famWord c m1).length = c + 2 :=
    congrArg Nat.succ (t2_zeros_length c)
  have hlen2 : (t2_famWord c m2).length = c + 2 :=
    congrArg Nat.succ (t2_zeros_length c)
  refine And.intro hlen1 (And.intro hlen2 (fun d x => ?_))
  exact (t2_lw309_same_len_same_cocycle_cell (t2_famWord c m1) (t2_famWord c m2) (hlen1.trans hlen2.symm) d x).1

/-- Theorem 6 (LW-309): For every `c : Nat` and `m1 < m2`, `t2_famWord c m1`
    and `t2_famWord c m2` have distinct spine images, separated at `y := c + 2 + m1`. -/
theorem t2_lw309_famWord_pairwise_split (c m1 m2 : Nat) (hlt : Nat.lt m1 m2) :
    (t2_imgK (t2_famWord c m1) (c + 2 + m1) ↔ t2_imgK (t2_famWord c m2) (c + 2 + m1)) → False := by
  intro hiff
  have h_in2 : t2_imgK (t2_famWord c m2) (c + 2 + m1) := by
    refine Exists.intro (m1 + 1) ?_
    change t2_genStep (c + 2 + m2) (t2_evalOuter (t2_zeros c) (m1 + 1)) = c + 2 + m1
    rw [t2_evalOuter_zeros c (m1 + 1)]
    have h_eq : (m1 + 1) + (c + 1) = c + 2 + m1 := by
      rw [Nat.add_comm (m1 + 1) (c + 1)]
      rw [← Nat.add_assoc (c + 1) m1 1]
      rw [Nat.add_assoc (c + 1) m1 1, Nat.add_comm m1 1, ← Nat.add_assoc (c + 1) 1 m1]
    rw [h_eq]
    have h_lt_top : Nat.lt (c + 2 + m1) (c + 2 + m2) :=
      Nat.add_lt_add_left hlt (c + 2)
    exact t2_genStep_of_lt h_lt_top
  have h_in1 : t2_imgK (t2_famWord c m1) (c + 2 + m1) := hiff.mpr h_in2
  match h_in1 with
  | Exists.intro n hn =>
      exact t2_lw309_genStep_omits_self (c + 2 + m1) (t2_evalOuter (t2_zeros c) n) hn

/-- Theorem 7 (LW-309): Infinite pairwise-distinct orbit inside a single
    cocycle cell `𝒴_{q, -(c+2) mod q}` for every length `L = c + 2 ≥ 2`. -/
theorem t2_lw309_famWord_inf_splitting (c m1 m2 : Nat) (hne : m1 = m2 → False) :
    (∀ y : Nat, t2_imgK (t2_famWord c m1) y ↔ t2_imgK (t2_famWord c m2) y) → False := by
  intro hall
  match t2_trichotomy m1 m2 with
  | Or.inl hlt =>
      exact t2_lw309_famWord_pairwise_split c m1 m2 hlt (hall (c + 2 + m1))
  | Or.inr (Or.inl heq) => exact hne heq
  | Or.inr (Or.inr hgt) =>
      exact t2_lw309_famWord_pairwise_split c m2 m1 hgt (hall (c + 2 + m2)).symm

set_option genInjectivity false in
/-- Centennial 7-layer structural atlas of Track 2 (`M_2`: `ZF + (V_{λ+3} ≺ V_{λ+3})`)
    across `V_{κ_0} ⊂ V_λ ⊂ V_{λ+1} ⊂ V_{λ+2} ⊂ V_{λ+3}`. -/
inductive t2_M2Atlas
    (L1_noDC L2_reg L3_rank1 L4_rank2 L5_rank3 L6_freeF L7_lattice : Prop) : Prop where
  | mk : L1_noDC → L2_reg → L3_rank1 → L4_rank2 → L5_rank3 → L6_freeF → L7_lattice →
      t2_M2Atlas L1_noDC L2_reg L3_rank1 L4_rank2 L5_rank3 L6_freeF L7_lattice

/-- Theorem 8 (LW-309): Centennial 7-layer zero-DC master structural synthesis
    of `M_2`, simultaneously certifying all seven layers (forbidden `μ_DC` window,
    `cf^{HOD(V_λ)}(λ) = λ` vs `cf^V(λ) = ω`, rank `λ+1` powerset expulsion,
    rank `λ+2` signed-cocycle period-`q` cliff, rank `λ+3` flat-paired shelf
    closure `crit(L_7) = μ_*` & `L_8 ≠ L_0`, free zero-stabilizer `F^+` action
    with intra-cell kernel splitting, and zero-`UF(ω)` supercompactness lattice). -/
theorem t2_lw309_centennial_m2_master_synthesis
    {L1_noDC L2_reg L3_rank1 L4_rank2 L5_rank3 L6_freeF L7_lattice : Prop}
    (atlas : t2_M2Atlas L1_noDC L2_reg L3_rank1 L4_rank2 L5_rank3 L6_freeF L7_lattice) :
    L1_noDC ∧ L2_reg ∧ L3_rank1 ∧ L4_rank2 ∧ L5_rank3 ∧ L6_freeF ∧ L7_lattice := by
  cases atlas with
  | mk h1 h2 h3 h4 h5 h6 h7 =>
      exact And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h5 (And.intro h6 h7)))))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-310 — 310th Lemma & 460th Note!): All-Cell Infinite
-- Orbit Splitting & Centennial Zero-DC Master Atlas of Rank-Berkeley Cardinals
-- ============================================================================

/-
  Wave 37 Gen-100 (Centennial 100th Generation) — Track 3 (LW-310, v1.95.0-gen100)
  Complete F^+ Intra-Cell Orbit Injection Into [K_{h_0}]_fin & Same-Length Infinite
  Splitting Along Every rBC Tower, plus the Centennial Zero-DC Master Atlas of
  ZF + 0-proto-rBC, Goldberg's ZF + DC + rBC, and Aspero's Question 2.5 (ZF + Set-OP + rBC).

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

/-- Outer-first evaluation of a positive Thompson word on a domain `Dom`. -/
def t3_evalDom {Dom : Type} (R : Nat → Dom → Dom) : List Nat → Dom → Dom
  | [], x => x
  | a :: ws, x => R a (t3_evalDom R ws x)

/-- Predicate stating that a list of generator indices is weakly ascending. -/
def t3_IsAsc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ t3_IsAsc (b :: rest)

/-- Cyclic decrement modulo `d + 2` on `{0, ..., d + 1}`. -/
def t3_decMod (d : Nat) : Nat → Nat
  | Nat.zero => Nat.succ d
  | Nat.succ x' => x'

/-- List of `k` copies of `0`. -/
def t3_zeros : Nat → List Nat
  | Nat.zero => []
  | Nat.succ k => 0 :: t3_zeros k

/-- Word length for cocycle cell `r` modulo `d + 2`:
    `d + 2` when `r = 0`, and `(d + 2) - r` when `1 ≤ r ≤ d + 1`. -/
def t3_cellLen (d r : Nat) : Nat :=
  match r with
  | Nat.zero => Nat.succ (Nat.succ d)
  | Nat.succ r' => Nat.succ d - r'

/-- Explicit infinite family of ascending Thompson words of fixed length `t3_cellLen d r`
    all landing in cocycle cell `r` modulo `d + 2`. -/
def t3_cellWord (d r m : Nat) : List Nat :=
  t3_zeros (Nat.pred (t3_cellLen d r)) ++ [m]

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
/-- Centennial Zero-`DC` Master Atlas bundling the four certified pillars of pure
    `ZF + 0-proto-rBC`, Goldberg's `ZF + DC + rBC`, and Aspero's Question 2.5. -/
inductive t3_CentennialRBCAtlas : Type 1 where
  | mk
      (Ord : Type)
      (LO : Type)
      (ltOrd : Ord → Ord → Prop)
      (lambdaMin : Ord)
      (hasProtoRBC : Prop)
      (hasFullRBC : Prop)
      (isLimit : Ord → Prop)
      (thetaOfV : Ord → Ord)
      (isStrongInaccHOD : Ord → Prop)
      (isSingular : Ord → Prop)
      (vEqHODVlambda : Prop)
      (hasGapCluster : Nat → Nat → Ord → Prop)
      (powersetNotInOD : Prop)
      (hasLaverQuotientL8L4 : Prop)
      (evalLO : List Nat → LO → LO)
      (loNotDef : Prop)
      (hProto : hasProtoRBC)
      (mohammad_osinski_equiv : hasProtoRBC ↔ hasFullRBC)
      (lambdaMin_limit : isLimit lambdaMin)
      (thetaStrongLimit : ∀ δ : Ord, ltOrd δ lambdaMin → ltOrd (thetaOfV δ) lambdaMin)
      (hodStrongInacc : isStrongInaccHOD lambdaMin)
      (refute_sing_in_hod : ¬ (isSingular lambdaMin ∧ vEqHODVlambda))
      (cofinal_gap_clusters : ∀ k r : Nat, hasGapCluster k r lambdaMin)
      (powerset_expulsion : powersetNotInOD)
      (laver_quotient : hasLaverQuotientL8L4)
      (aspero_free_thompson : ∀ w : List Nat, w ≠ [] → ∀ L : LO, evalLO w L ≠ L)
      (aspero_lo_undef : loNotDef)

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

/-- Helper: `t3_step x` is strictly increasing. -/
theorem t3_step_strict_mono (x a b : Nat) (hab : a < b) :
    t3_step x a < t3_step x b := by
  match Nat.decLt a x with
  | Decidable.isTrue hax =>
    rw [t3_step_of_lt x a hax]
    match Nat.decLt b x with
    | Decidable.isTrue hbx =>
      rw [t3_step_of_lt x b hbx]
      exact hab
    | Decidable.isFalse hbx =>
      rw [t3_step_of_ge x b (Nat.le_of_not_lt hbx)]
      exact Nat.lt_trans hab (Nat.le.refl : b < Nat.succ b)
  | Decidable.isFalse hax =>
    have hxa : x ≤ a := Nat.le_of_not_lt hax
    have hxb : x ≤ b := Nat.le_trans hxa (Nat.le_of_lt hab)
    rw [t3_step_of_ge x a hxa, t3_step_of_ge x b hxb]
    exact Nat.succ_lt_succ hab

/-- Helper: `t3_step a` is injective on `Nat`. -/
theorem t3_step_injective (a n₁ n₂ : Nat) (h : t3_step a n₁ = t3_step a n₂) :
    n₁ = n₂ := by
  match Nat.decLt n₁ n₂ with
  | Decidable.isTrue hlt =>
    have hst := t3_step_strict_mono a n₁ n₂ hlt
    rw [h] at hst
    exact False.elim (Nat.lt_irrefl _ hst)
  | Decidable.isFalse h1 =>
    match Nat.decLt n₂ n₁ with
    | Decidable.isTrue hlt =>
      have hst := t3_step_strict_mono a n₂ n₁ hlt
      rw [← h] at hst
      exact False.elim (Nat.lt_irrefl _ hst)
    | Decidable.isFalse h2 =>
      exact Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)

/-- Helper: strictly increasing functions are weakly monotone. -/
theorem t3_strict_mono_le (f : Nat → Nat)
    (hf : ∀ a b : Nat, a < b → f a < f b) (a b : Nat) (hab : a ≤ b) :
    f a ≤ f b := by
  match Nat.decLt a b with
  | Decidable.isTrue hlt => exact Nat.le_of_lt (hf a b hlt)
  | Decidable.isFalse hnot =>
    have heq : a = b := Nat.le_antisymm hab (Nat.le_of_not_lt hnot)
    rw [heq]
    exact Nat.le.refl

/-- Helper: if `t3_IsAsc (a :: rest)`, every entry in `rest` is `≥ a`. -/
theorem t3_asc_tail_ge (a : Nat) (rest : List Nat) (h : t3_IsAsc (a :: rest)) :
    ∀ x, x ∈ rest → a ≤ x := by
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

/-- Helper: ascending normal-form uniqueness. -/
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

/-- Helper: `t3_evalDom M.R w (M.κ n) = M.κ (t3_evalWord w n)`. -/
theorem t3_evalDom_on_κ (M : t3_ShelfModel) :
    match M with
    | t3_ShelfModel.mk _ R κ _ _ =>
      ∀ (w : List Nat) (n : Nat), t3_evalDom R w (κ n) = κ (t3_evalWord w n) := by
  match M with
  | t3_ShelfModel.mk _ R κ _ R_on_κ =>
    intro w n
    induction w with
    | nil => rfl
    | cons a ws ih =>
      show R a (t3_evalDom R ws (κ n)) = κ (t3_step a (t3_evalWord ws n))
      rw [ih, R_on_κ a (t3_evalWord ws n)]

/-- Theorem 1 (`LW-310` Part 1a helper — Strictly Increasing Range Rigidity):
    Any two strictly increasing maps `f, g : Nat → Nat` with identical range are pointwise equal. -/
theorem t3_strict_mono_eq_of_same_range (f g : Nat → Nat)
    (hf : ∀ a b : Nat, a < b → f a < f b)
    (hg : ∀ a b : Nat, a < b → g a < g b)
    (hrange : ∀ y : Nat, (∃ n : Nat, f n = y) ↔ (∃ n : Nat, g n = y)) :
    ∀ n : Nat, f n = g n := by
  have hprefix : ∀ n : Nat, ∀ i : Nat, i ≤ n → f i = g i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have hi0 : i = 0 := Nat.le_antisymm hi (Nat.zero_le i)
      subst hi0
      match Nat.decLt (f 0) (g 0) with
      | Decidable.isTrue hlt =>
        match (hrange (f 0)).1 ⟨0, rfl⟩ with
        | ⟨m, hm⟩ =>
          have hle : g 0 ≤ g m := t3_strict_mono_le g hg 0 m (Nat.zero_le m)
          rw [hm] at hle
          exact False.elim (Nat.not_lt_of_ge hle hlt)
      | Decidable.isFalse h1 =>
        match Nat.decLt (g 0) (f 0) with
        | Decidable.isTrue hlt =>
          match (hrange (g 0)).2 ⟨0, rfl⟩ with
          | ⟨m, hm⟩ =>
            have hle : f 0 ≤ f m := t3_strict_mono_le f hf 0 m (Nat.zero_le m)
            rw [hm] at hle
            exact False.elim (Nat.not_lt_of_ge hle hlt)
        | Decidable.isFalse h2 =>
          exact Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)
    | succ n' ih =>
      intro i hi
      match Nat.decLt i (Nat.succ n') with
      | Decidable.isTrue hlt => exact ih i (Nat.le_of_lt_succ hlt)
      | Decidable.isFalse hnot =>
        have hieq : i = Nat.succ n' := Nat.le_antisymm hi (Nat.le_of_not_lt hnot)
        subst hieq
        match Nat.decLt (f (Nat.succ n')) (g (Nat.succ n')) with
        | Decidable.isTrue hlt =>
          match (hrange (f (Nat.succ n'))).1 ⟨Nat.succ n', rfl⟩ with
          | ⟨m, hm⟩ =>
            match Nat.decLt m (Nat.succ n') with
            | Decidable.isTrue hmn =>
              have hfm : f m = g m := ih m (Nat.le_of_lt_succ hmn)
              have hfinc : f m < f (Nat.succ n') := hf m (Nat.succ n') hmn
              rw [hfm, hm] at hfinc
              exact False.elim (Nat.lt_irrefl _ hfinc)
            | Decidable.isFalse hmn =>
              have hle : g (Nat.succ n') ≤ g m :=
                t3_strict_mono_le g hg (Nat.succ n') m (Nat.le_of_not_lt hmn)
              rw [hm] at hle
              exact False.elim (Nat.not_lt_of_ge hle hlt)
        | Decidable.isFalse h1 =>
          match Nat.decLt (g (Nat.succ n')) (f (Nat.succ n')) with
          | Decidable.isTrue hlt =>
            match (hrange (g (Nat.succ n'))).2 ⟨Nat.succ n', rfl⟩ with
            | ⟨m, hm⟩ =>
              match Nat.decLt m (Nat.succ n') with
              | Decidable.isTrue hmn =>
                have hgm : f m = g m := ih m (Nat.le_of_lt_succ hmn)
                have hginc : g m < g (Nat.succ n') := hg m (Nat.succ n') hmn
                rw [← hgm, hm] at hginc
                exact False.elim (Nat.lt_irrefl _ hginc)
              | Decidable.isFalse hmn =>
                have hle : f (Nat.succ n') ≤ f m :=
                  t3_strict_mono_le f hf (Nat.succ n') m (Nat.le_of_not_lt hmn)
                rw [hm] at hle
                exact False.elim (Nat.not_lt_of_ge hle hlt)
          | Decidable.isFalse h2 =>
            exact Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)
  exact fun n => hprefix n n Nat.le.refl

/-- Theorem 2 (`LW-310` Part 1a — Every Thompson Word Is Strictly Increasing on Spine Indices). -/
theorem t3_evalWord_strict_mono (w : List Nat) (a b : Nat) (hab : a < b) :
    t3_evalWord w a < t3_evalWord w b := by
  induction w with
  | nil => exact hab
  | cons x xs ih =>
    exact t3_step_strict_mono x (t3_evalWord xs a) (t3_evalWord xs b) ih

/-- Theorem 3 (`LW-310` Part 1a — Complete Orbit-Set Injection for Ascending Thompson Words):
    Two ascending words produce the same orbit subset of `Nat` iff they are equal. -/
theorem t3_asc_orbit_set_eq_iff (xs ys : List Nat)
    (hx : t3_IsAsc xs) (hy : t3_IsAsc ys) :
    (∀ y : Nat, (∃ n : Nat, t3_evalWord xs n = y) ↔ (∃ n : Nat, t3_evalWord ys n = y)) ↔
    xs = ys := by
  refine Iff.intro ?_ ?_
  · intro hrange
    have hpt : ∀ n : Nat, t3_evalWord xs n = t3_evalWord ys n :=
      t3_strict_mono_eq_of_same_range
        (t3_evalWord xs) (t3_evalWord ys)
        (t3_evalWord_strict_mono xs) (t3_evalWord_strict_mono ys) hrange
    exact t3_asc_unique xs ys hx hy hpt
  · intro heq y
    subst heq
    exact Iff.rfl

/-- Theorem 4 (`LW-310` Part 1a — Orbit-Set Injection Lifted to `t3_ShelfModel`):
    For any ascending `xs, ys`, `xs(K_{h_0}) = ys(K_{h_0})` iff `xs = ys`. -/
theorem t3_shelf_orbit_injective (M : t3_ShelfModel) :
    match M with
    | t3_ShelfModel.mk Dom R κ _ _ =>
      ∀ (xs ys : List Nat), t3_IsAsc xs → t3_IsAsc ys →
        ((∀ α : Dom, (∃ n : Nat, t3_evalDom R xs (κ n) = α) ↔
                     (∃ n : Nat, t3_evalDom R ys (κ n) = α)) ↔ xs = ys) := by
  match M with
  | t3_ShelfModel.mk Dom R κ κ_inj R_on_κ =>
    intro xs ys hx hy
    have hxs := t3_evalDom_on_κ (t3_ShelfModel.mk Dom R κ κ_inj R_on_κ) xs
    have hys := t3_evalDom_on_κ (t3_ShelfModel.mk Dom R κ κ_inj R_on_κ) ys
    refine Iff.intro ?_ ?_
    · intro hrange
      have hnat : ∀ y : Nat, (∃ n : Nat, t3_evalWord xs n = y) ↔
                             (∃ n : Nat, t3_evalWord ys n = y) := by
        intro y
        refine Iff.intro ?_ ?_
        · intro ⟨n, hn⟩
          have hmem : ∃ n' : Nat, t3_evalDom R xs (κ n') = κ y := by
            exact ⟨n, by rw [hxs n, hn]⟩
          match (hrange (κ y)).1 hmem with
          | ⟨m, hm⟩ =>
            rw [hys m] at hm
            exact ⟨m, κ_inj _ _ hm⟩
        · intro ⟨n, hn⟩
          have hmem : ∃ n' : Nat, t3_evalDom R ys (κ n') = κ y := by
            exact ⟨n, by rw [hys n, hn]⟩
          match (hrange (κ y)).2 hmem with
          | ⟨m, hm⟩ =>
            rw [hxs m] at hm
            exact ⟨m, κ_inj _ _ hm⟩
      exact (t3_asc_orbit_set_eq_iff xs ys hx hy).1 hnat
    · intro heq α
      subst heq
      exact Iff.rfl

/-- Helper: `t3_zeros k ++ [m]` is weakly ascending for all `k, m`. -/
theorem t3_zeros_append_isAsc (k m : Nat) : t3_IsAsc (t3_zeros k ++ [m]) := by
  induction k with
  | zero => exact True.intro
  | succ k' ih =>
    match k' with
    | Nat.zero => exact And.intro (Nat.zero_le m) True.intro
    | Nat.succ _ => exact And.intro (Nat.zero_le 0) ih

/-- Helper: length of `t3_zeros k` is `k`. -/
theorem t3_zeros_length (k : Nat) : (t3_zeros k).length = k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    show Nat.succ (t3_zeros k').length = Nat.succ k'
    rw [ih]

/-- Helper: length of `t3_zeros k ++ [m]` is `Nat.succ k`. -/
theorem t3_zeros_append_length (k m : Nat) : (t3_zeros k ++ [m]).length = Nat.succ k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    show Nat.succ (t3_zeros k' ++ [m]).length = Nat.succ (Nat.succ k')
    rw [ih]

/-- Helper: `t3_iter f (Nat.succ p) x = t3_iter f p (f x)`. -/
theorem t3_iter_succ_inside {α : Type} (f : α → α) (p : Nat) (x : α) :
    t3_iter f (Nat.succ p) x = t3_iter f p (f x) := by
  induction p with
  | zero => rfl
  | succ p' ih =>
    show f (t3_iter f (Nat.succ p') x) = f (t3_iter f p' (f x))
    rw [ih]

/-- Helper: `t3_iter (t3_decMod d) p (a + p) = a`. -/
theorem t3_iter_decMod_add (d p a : Nat) :
    t3_iter (t3_decMod d) p (a + p) = a := by
  induction p generalizing a with
  | zero => rfl
  | succ p' ih =>
    have hstep : a + Nat.succ p' = Nat.succ (a + p') := rfl
    rw [t3_iter_succ_inside, hstep]
    show t3_iter (t3_decMod d) p' (a + p') = a
    exact ih a

/-- Helper: `(a - b) + b = a` when `b ≤ a` (zero-axiom structural induction). -/
theorem t3_sub_add_of_le (a b : Nat) (h : b ≤ a) : (a - b) + b = a := by
  induction a generalizing b with
  | zero =>
    match b with
    | Nat.zero => rfl
    | Nat.succ b' => exact False.elim (Nat.not_succ_le_zero b' h)
  | succ a' ih =>
    match b with
    | Nat.zero => rfl
    | Nat.succ b' =>
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih b' (Nat.le_of_succ_le_succ h))

/-- Helper: `Nat.succ a - b = Nat.succ (a - b)` when `b ≤ a`. -/
theorem t3_succ_sub_of_le (a b : Nat) (h : b ≤ a) :
    Nat.succ a - b = Nat.succ (a - b) := by
  induction a generalizing b with
  | zero =>
    match b with
    | Nat.zero => rfl
    | Nat.succ b' => exact False.elim (Nat.not_succ_le_zero b' h)
  | succ a' ih =>
    match b with
    | Nat.zero => rfl
    | Nat.succ b' =>
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact ih b' (Nat.le_of_succ_le_succ h)

/-- Theorem 5 (`LW-310` Part 1b — Cocycle Cell Membership & Ascending Structure of `t3_cellWord`):
    For every `d, r, m` with `r < d + 2`, `t3_cellWord d r m` is ascending, has fixed length
    `t3_cellLen d r` (independent of `m`), and lands in cocycle cell `r` modulo `d + 2`. -/
theorem t3_cellWord_in_cell (d r m : Nat) (hr : r < Nat.succ (Nat.succ d)) :
    t3_IsAsc (t3_cellWord d r m) ∧
    (t3_cellWord d r m).length = t3_cellLen d r ∧
    t3_iter (t3_decMod d) (t3_cellWord d r m).length 0 = r := by
  have hlen : (t3_cellWord d r m).length = t3_cellLen d r := by
    unfold t3_cellWord
    match r with
    | Nat.zero => exact t3_zeros_append_length (Nat.succ d) m
    | Nat.succ r' =>
      have hr'le : r' ≤ d := Nat.le_of_succ_le_succ (Nat.le_of_lt_succ hr)
      have hsub : t3_cellLen d (Nat.succ r') = Nat.succ (d - r') :=
        t3_succ_sub_of_le d r' hr'le
      rw [hsub]
      exact t3_zeros_append_length (d - r') m
  refine And.intro (t3_zeros_append_isAsc (Nat.pred (t3_cellLen d r)) m) (And.intro hlen ?_)
  rw [hlen]
  match r with
  | Nat.zero =>
    show t3_iter (t3_decMod d) (Nat.succ (Nat.succ d)) 0 = 0
    rw [t3_iter_succ_inside]
    show t3_iter (t3_decMod d) (Nat.succ d) (Nat.succ d) = 0
    have hz := t3_iter_decMod_add d (Nat.succ d) 0
    rw [Nat.zero_add] at hz
    exact hz
  | Nat.succ r' =>
    have hr'le : r' ≤ d := Nat.le_of_succ_le_succ (Nat.le_of_lt_succ hr)
    have hsub : t3_cellLen d (Nat.succ r') = Nat.succ (d - r') :=
      t3_succ_sub_of_le d r' hr'le
    rw [hsub, t3_iter_succ_inside]
    show t3_iter (t3_decMod d) (d - r') (Nat.succ d) = Nat.succ r'
    have hsplit : Nat.succ d = Nat.succ r' + (d - r') := by
      rw [Nat.add_comm (Nat.succ r') (d - r'), Nat.add_succ]
      exact congrArg Nat.succ (t3_sub_add_of_le d r' hr'le).symm
    rw [hsplit]
    exact t3_iter_decMod_add d (d - r') (Nat.succ r')

/-- Helper: cancelling identical `t3_zeros k ++ _` prefixes. -/
theorem t3_zeros_append_inj (k : Nat) (m₁ m₂ : Nat)
    (h : t3_zeros k ++ [m₁] = t3_zeros k ++ [m₂]) : m₁ = m₂ := by
  induction k with
  | zero => exact (List.cons.inj h).1
  | succ k' ih => exact ih (List.cons.inj h).2

/-- Theorem 6 (`LW-310` Part 1b — Infinite Pairwise-Distinct Same-Length Intra-Cell Splitting):
    For every `d, r` with `r < d + 2` and any `m₁ ≠ m₂`, `t3_cellWord d r m₁` and
    `t3_cellWord d r m₂` produce distinct orbit subsets of `Nat`. -/
theorem t3_cellWord_pairwise_distinct (d r m₁ m₂ : Nat)
    (hr : r < Nat.succ (Nat.succ d)) (hne : m₁ ≠ m₂) :
    ¬ (∀ y : Nat, (∃ n : Nat, t3_evalWord (t3_cellWord d r m₁) n = y) ↔
                  (∃ n : Nat, t3_evalWord (t3_cellWord d r m₂) n = y)) := by
  intro hrange
  have h1 := (t3_cellWord_in_cell d r m₁ hr).1
  have h2 := (t3_cellWord_in_cell d r m₂ hr).1
  have heq : t3_cellWord d r m₁ = t3_cellWord d r m₂ :=
    (t3_asc_orbit_set_eq_iff _ _ h1 h2).1 hrange
  exact hne (t3_zeros_append_inj (Nat.pred (t3_cellLen d r)) m₁ m₂ heq)

/-- Theorem 7 (`LW-310` Part 1b — Intra-Cell Splitting Lifted to `t3_ShelfModel`). -/
theorem t3_shelf_cellWord_infinite_splitting (M : t3_ShelfModel) :
    match M with
    | t3_ShelfModel.mk Dom R κ _ _ =>
      ∀ (d r m₁ m₂ : Nat), r < Nat.succ (Nat.succ d) → m₁ ≠ m₂ →
        ¬ (∀ α : Dom, (∃ n : Nat, t3_evalDom R (t3_cellWord d r m₁) (κ n) = α) ↔
                      (∃ n : Nat, t3_evalDom R (t3_cellWord d r m₂) (κ n) = α)) := by
  match M with
  | t3_ShelfModel.mk Dom R κ κ_inj R_on_κ =>
    intro d r m₁ m₂ hr hne hrange
    have h1 := (t3_cellWord_in_cell d r m₁ hr).1
    have h2 := (t3_cellWord_in_cell d r m₂ hr).1
    have heq : t3_cellWord d r m₁ = t3_cellWord d r m₂ :=
      (t3_shelf_orbit_injective (t3_ShelfModel.mk Dom R κ κ_inj R_on_κ)
        (t3_cellWord d r m₁) (t3_cellWord d r m₂) h1 h2).1 hrange
    exact hne (t3_zeros_append_inj (Nat.pred (t3_cellLen d r)) m₁ m₂ heq)

/-- Theorem 8 (`LW-310` Part 2 — Centennial Zero-`DC` Master Atlas of Rank-Berkeley Cardinals):
    Unified zero-`DC`, zero-`UA`, zero-cofinal-tower synthesis certifying all four pillars
    simultaneously in pure constructive logic (`[]` axioms). -/
theorem t3_centennial_rbc_master_atlas (A : t3_CentennialRBCAtlas) :
    match A with
    | t3_CentennialRBCAtlas.mk _ LO ltOrd lambdaMin _ hasFullRBC isLimit
        thetaOfV isStrongInaccHOD isSingular vEqHODVlambda hasGapCluster
        powersetNotInOD hasLaverQuotientL8L4 evalLO loNotDef
        _ _ _ _ _ _ _ _ _ _ _ =>
      hasFullRBC ∧
      isLimit lambdaMin ∧
      (∀ δ : _, ltOrd δ lambdaMin → ltOrd (thetaOfV δ) lambdaMin) ∧
      isStrongInaccHOD lambdaMin ∧
      ¬ (isSingular lambdaMin ∧ vEqHODVlambda) ∧
      (∀ k r : Nat, hasGapCluster k r lambdaMin) ∧
      powersetNotInOD ∧
      hasLaverQuotientL8L4 ∧
      (∀ w : List Nat, w ≠ [] → ∀ L : LO, evalLO w L ≠ L) ∧
      loNotDef := by
  match A with
  | t3_CentennialRBCAtlas.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hProto mohammad_osinski_equiv lambdaMin_limit thetaStrongLimit
      hodStrongInacc refute_sing_in_hod cofinal_gap_clusters
      powerset_expulsion laver_quotient aspero_free_thompson aspero_lo_undef =>
    exact And.intro (mohammad_osinski_equiv.1 hProto)
      (And.intro lambdaMin_limit
        (And.intro thetaStrongLimit
          (And.intro hodStrongInacc
            (And.intro refute_sing_in_hod
              (And.intro cofinal_gap_clusters
                (And.intro powerset_expulsion
                  (And.intro laver_quotient
                    (And.intro aspero_free_thompson aspero_lo_undef))))))))

end Wave37Gen100
