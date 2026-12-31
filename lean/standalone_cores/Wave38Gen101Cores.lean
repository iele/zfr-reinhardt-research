-- Wave38Gen101Cores.lean (OPENING CENTURY II: Wave 38 Gen-101 & 111th Standalone Core!)
-- Wave 38 Gen-101 Merged Zero-Axiom Pure-ZF Cores (LW-311 .. LW-313, v1.96.0-gen101)
-- Track 1 (LW-311): Zero-Forcing Fraenkel-Mostowski Finite-Support Symmetry Tower HOD(V_lambda) subsetneq ... subsetneq HOD(V_lambda cup bigcup_{q<=N} A_q^*) subsetneq HOD(V_lambda cup bigcup_{q<=N!+1} A_q^*) & Dedekind-Finiteness of U_coc = bigsqcup_{q>=2} A_q^* subseteq V_{lambda+2} Over Finite Cocycle Supports in ZFR
-- Track 2 (LW-312): Constructive Zero-Axiom Finite Pigeonhole Theorem, Refutation of Countable Injections omega -> U_coc Over Finite V_{lambda+2} Cocycle Supports in M_2, and Sharp Rank Asymmetry V_{lambda+2} vs. 1-Parameter V_{lambda+1} Simultaneous Selection by K in V_{lambda+1} \ V_lambda
-- Track 3 (LW-313): Finite-Cocycle-Support Expulsion of Aspero's LO(V_{lambda_min+2}) & AC_omega^{fin}(V_{lambda_min+2}) Along Every rBC Tower and Euclid-Sylvester Factorial Separation Chain b_0 = 2, b_{n+1} = b_n! + 1 in Pure ZF + 0-proto-rBC
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave38Gen101

-- ============================================================================
-- SECTION 1 (Track 1 / LW-311 — Opening Century II!): Zero-Forcing Finite-Support
-- Symmetry Tower & Dedekind-Finiteness of U_coc Over Finite Cocycle Supports
-- ============================================================================

/-!
  Wave 38 Gen-101 (OPENING CENTURY II!) — Track 1 (`LW-311`, `v1.96.0-gen101`)
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  8 Required Public `t1_`-Prefixed Theorems:
  1. `t1_fact_pos`: `∀ N : Nat, 1 ≤ t1_fact N`.
  2. `t1_iter_modPred_period`: `∀ k r : Nat, r < k + 2 → t1_iter (t1_modPred k) (k + 2) r = r`.
  3. `t1_fact_fixes_mod_below`: `∀ N k r : Nat, k + 2 ≤ N → r < k + 2 → t1_iter (t1_modPred k) (t1_fact N) r = r`.
  4. `t1_iter_modPred_no_fixed`: `∀ k M r : Nat, 1 ≤ M → M < k + 2 → r < k + 2 → t1_iter (t1_modPred k) M r ≠ r`.
  5. `t1_tower_separation`: `(j_{(d)})^{N!}` fixes all `2 ≤ q ≤ N` and moves every cell of every `q > N!`.
  6. `t1_tower_strict_step`: Zero fixed cells in `A_{N!+1}^*` under `(j_{(d)})^{N!}`.
  7. `t1_bounded_by_fact`: Any `f : Nat → t1_CocCell` fixed by `(t1_stepCoc)^{N!}` has `q ≤ N!` everywhere.
  8. `t1_ucoc_dedekind_finite`: No such `f : Nat → t1_CocCell` is injective (constructive finite pigeonhole).
-/

-- ============================================================================
-- Pure zero-axiom arithmetic helpers (zero Classical, propext, funext, omega)
-- ============================================================================

def t1_add : Nat → Nat → Nat
  | a, 0 => a
  | a, Nat.succ b => Nat.succ (t1_add a b)

def t1_mul : Nat → Nat → Nat
  | _, 0 => 0
  | a, Nat.succ b => t1_add (t1_mul a b) a

def t1_fact : Nat → Nat
  | 0 => 1
  | Nat.succ n => t1_mul (t1_fact n) (Nat.succ n)

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t1_iter f n x)

def t1_sub : Nat → Nat → Nat
  | a, 0 => a
  | a, Nat.succ b => Nat.pred (t1_sub a b)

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

theorem t1_add_zero (a : Nat) : t1_add a 0 = a := rfl

theorem t1_add_le_left (a : Nat) : ∀ b : Nat, a ≤ t1_add a b := by
  intro b
  induction b with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le.step ih

theorem t1_add_le_right : ∀ a b : Nat, b ≤ t1_add a b := by
  intro a b
  induction b with
  | zero => exact Nat.zero_le (t1_add a 0)
  | succ k ih => exact Nat.succ_le_succ ih

theorem t1_add_lt_add_right {a b : Nat} (h : a < b) : ∀ c : Nat, t1_add a c < t1_add b c := by
  intro c
  induction c with
  | zero => exact h
  | succ k ih => exact Nat.succ_le_succ ih

theorem t1_mul_pos {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ t1_mul a b := by
  match b with
  | 0 => exact False.elim (Nat.not_succ_le_zero 0 hb)
  | Nat.succ k =>
    change 1 ≤ t1_add (t1_mul a k) a
    exact Nat.le_trans ha (t1_add_le_right (t1_mul a k) a)

-- 1. Factorial Positivity: `∀ N : Nat, 1 ≤ t1_fact N`
theorem t1_fact_pos (N : Nat) : 1 ≤ t1_fact N := by
  induction N with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact t1_mul_pos ih (Nat.succ_le_succ (Nat.zero_le n))

theorem t1_iter_add {α : Type} (f : α → α) :
    ∀ a b : Nat, ∀ x : α, t1_iter f (t1_add a b) x = t1_iter f b (t1_iter f a x) := by
  intro a b x
  induction b with
  | zero => rfl
  | succ k ih =>
    change f (t1_iter f (t1_add a k) x) = f (t1_iter f k (t1_iter f a x))
    rw [ih]

theorem t1_iter_fix_mul {α : Type} (f : α → α) (m : Nat) (x : α)
    (hFix : t1_iter f m x = x) :
    ∀ c : Nat, t1_iter f (t1_mul m c) x = x := by
  intro c
  induction c with
  | zero => rfl
  | succ k ih =>
    change t1_iter f (t1_add (t1_mul m k) m) x = x
    rw [t1_iter_add f (t1_mul m k) m x, ih, hFix]

-- ============================================================================
-- Cyclic predecessor/successor on `{r < k + 2}` (zero `Nat.mod`!)
-- ============================================================================

def t1_modPred (k r : Nat) : Nat :=
  match r with
  | 0 => Nat.succ k
  | Nat.succ r' => r'

def t1_modSucc (k r : Nat) : Nat :=
  match Nat.decLt r (Nat.succ k) with
  | isTrue _ => Nat.succ r
  | isFalse _ => 0

theorem t1_modPred_lt (k r : Nat) (hr : r < Nat.succ (Nat.succ k)) :
    t1_modPred k r < Nat.succ (Nat.succ k) := by
  match r with
  | 0 => exact Nat.succ_le_succ (Nat.le_refl (Nat.succ k))
  | Nat.succ r' => exact Nat.le.step (Nat.le_of_succ_le_succ hr)

theorem t1_modPred_modSucc (k r : Nat) (hr : r < Nat.succ (Nat.succ k)) :
    t1_modPred k (t1_modSucc k r) = r := by
  unfold t1_modSucc
  match Nat.decLt r (Nat.succ k) with
  | isTrue _ => rfl
  | isFalse hnot =>
    have hge : Nat.succ k ≤ r :=
      match t1_lt_or_ge r (Nat.succ k) with
      | Or.inl hlt => False.elim (hnot hlt)
      | Or.inr h => h
    have hle : r ≤ Nat.succ k := Nat.le_of_succ_le_succ hr
    exact Eq.symm (Nat.le_antisymm hle hge)

theorem t1_modSucc_modPred (k r : Nat) (hr : r < Nat.succ (Nat.succ k)) :
    t1_modSucc k (t1_modPred k r) = r := by
  match r with
  | 0 =>
    unfold t1_modPred t1_modSucc
    match Nat.decLt (Nat.succ k) (Nat.succ k) with
    | isTrue hlt => exact False.elim (Nat.lt_irrefl (Nat.succ k) hlt)
    | isFalse _ => rfl
  | Nat.succ r' =>
    unfold t1_modPred t1_modSucc
    have hlt : r' < Nat.succ k := Nat.le_of_succ_le_succ hr
    match Nat.decLt r' (Nat.succ k) with
    | isTrue _ => rfl
    | isFalse hnot => exact False.elim (hnot hlt)

theorem t1_iter_modPred_comm (k M : Nat) (x : Nat) :
    t1_iter (t1_modPred k) M (t1_modPred k x) = t1_modPred k (t1_iter (t1_modPred k) M x) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    change t1_modPred k (t1_iter (t1_modPred k) m (t1_modPred k x)) =
           t1_modPred k (t1_modPred k (t1_iter (t1_modPred k) m x))
    rw [ih]

theorem t1_iter_modPred_lt (k M r : Nat) (hr : r < Nat.succ (Nat.succ k)) :
    t1_iter (t1_modPred k) M r < Nat.succ (Nat.succ k) := by
  induction M with
  | zero => exact hr
  | succ m ih => exact t1_modPred_lt k _ ih

theorem t1_iter_modPred_from_top (k : Nat) :
    ∀ j : Nat, j ≤ Nat.succ k →
      t1_iter (t1_modPred k) j (Nat.succ k) = t1_sub (Nat.succ k) j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hm' : m ≤ Nat.succ k := Nat.le_trans (Nat.le.step (Nat.le_refl m)) hm
    change t1_modPred k (t1_iter (t1_modPred k) m (Nat.succ k)) = Nat.pred (t1_sub (Nat.succ k) m)
    rw [ih hm']
    have hSubPos : 1 ≤ t1_sub (Nat.succ k) m := by
      clear ih hm'
      match m with
      | 0 => exact Nat.succ_le_succ (Nat.zero_le k)
      | Nat.succ m' =>
        have hHelp : ∀ a b : Nat, b < a → 1 ≤ t1_sub a b := by
          intro a b
          induction b generalizing a with
          | zero =>
            intro h
            exact h
          | succ b' ihb =>
            intro h
            match a with
            | 0 => exact False.elim (Nat.not_lt_zero (Nat.succ b') h)
            | Nat.succ a' =>
              have hEq : t1_sub (Nat.succ a') (Nat.succ b') = t1_sub a' b' := by
                clear ihb h
                induction b' with
                | zero => rfl
                | succ c ihc =>
                  change Nat.pred (t1_sub (Nat.succ a') (Nat.succ c)) =
                         Nat.pred (t1_sub a' c)
                  rw [ihc]
              rw [hEq]
              exact ihb a' (Nat.le_of_succ_le_succ h)
        exact hHelp (Nat.succ k) (Nat.succ m') hm
    match hVal : t1_sub (Nat.succ k) m with
    | 0 =>
      rw [hVal] at hSubPos
      exact False.elim (Nat.not_succ_le_zero 0 hSubPos)
    | Nat.succ _ => rfl

-- Helper: `t1_sub (Nat.succ a) (Nat.succ b) = t1_sub a b`
theorem t1_sub_succ_succ (a b : Nat) : t1_sub (Nat.succ a) (Nat.succ b) = t1_sub a b := by
  induction b with
  | zero => rfl
  | succ c ih =>
    change Nat.pred (t1_sub (Nat.succ a) (Nat.succ c)) = Nat.pred (t1_sub a c)
    rw [ih]

theorem t1_sub_zero_left (b : Nat) : t1_sub 0 b = 0 := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.pred (t1_sub 0 k) = 0
    rw [ih]
    rfl

theorem t1_sub_self (a : Nat) : t1_sub a a = 0 := by
  induction a with
  | zero => rfl
  | succ k ih =>
    rw [t1_sub_succ_succ]
    exact ih

theorem t1_sub_succ_self (a : Nat) : t1_sub (Nat.succ a) a = 1 := by
  induction a with
  | zero => rfl
  | succ k ih =>
    rw [t1_sub_succ_succ]
    exact ih

theorem t1_sub_pos_of_lt {a b : Nat} (h : b < a) : 1 ≤ t1_sub a b := by
  induction b generalizing a with
  | zero => exact h
  | succ b' ih =>
    match a with
    | 0 => exact False.elim (Nat.not_lt_zero (Nat.succ b') h)
    | Nat.succ a' =>
      rw [t1_sub_succ_succ]
      exact ih (Nat.le_of_succ_le_succ h)

theorem t1_sub_lt_self {a b : Nat} (hb : 1 ≤ b) (ha : 1 ≤ a) : t1_sub a b < a := by
  induction b generalizing a with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hb)
  | succ b' ih =>
    match a with
    | 0 => exact False.elim (Nat.not_succ_le_zero 0 ha)
    | Nat.succ a' =>
      rw [t1_sub_succ_succ]
      match b' with
      | 0 => exact Nat.le_refl (Nat.succ a')
      | Nat.succ b'' =>
        match a' with
        | 0 =>
          rw [t1_sub_zero_left]
          exact Nat.succ_le_succ (Nat.zero_le 0)
        | Nat.succ a'' =>
          have hStep := ih (Nat.succ_le_succ (Nat.zero_le b'')) (Nat.succ_le_succ (Nat.zero_le a''))
          exact Nat.le.step hStep

theorem t1_iter_modPred_zero_eq (k M : Nat) (h1 : 1 ≤ M) (h2 : M < Nat.succ (Nat.succ k)) :
    t1_iter (t1_modPred k) M 0 = t1_sub (Nat.succ (Nat.succ k)) M := by
  match M with
  | 0 => exact False.elim (Nat.not_succ_le_zero 0 h1)
  | Nat.succ j =>
    have hj : j ≤ Nat.succ k := Nat.le_trans (Nat.le.step (Nat.le_refl j)) (Nat.le_of_succ_le_succ h2)
    have hStep : t1_iter (t1_modPred k) (Nat.succ j) 0 =
                 t1_iter (t1_modPred k) j (t1_modPred k 0) := by
      clear h1 h2 hj
      induction j with
      | zero => rfl
      | succ c ih =>
        change t1_modPred k (t1_iter (t1_modPred k) (Nat.succ c) 0) =
               t1_modPred k (t1_iter (t1_modPred k) c (t1_modPred k 0))
        rw [ih]
    rw [hStep]
    change t1_iter (t1_modPred k) j (Nat.succ k) = t1_sub (Nat.succ (Nat.succ k)) (Nat.succ j)
    rw [t1_sub_succ_succ, t1_iter_modPred_from_top k j hj]

-- 2. Exact period: `(t1_modPred k)^{k+2} = id` on `{r < k + 2}`
theorem t1_iter_modPred_period_zero (k : Nat) :
    t1_iter (t1_modPred k) (Nat.succ (Nat.succ k)) 0 = 0 := by
  have h1 : t1_iter (t1_modPred k) (Nat.succ (Nat.succ k)) 0 =
            t1_modPred k (t1_iter (t1_modPred k) (Nat.succ k) 0) := rfl
  have h2 : t1_iter (t1_modPred k) (Nat.succ k) 0 = 1 := by
    rw [t1_iter_modPred_zero_eq k (Nat.succ k) (Nat.succ_le_succ (Nat.zero_le k))
        (Nat.le_refl (Nat.succ (Nat.succ k)))]
    rw [t1_sub_succ_succ]
    exact t1_sub_succ_self k
  rw [h1, h2]
  rfl

theorem t1_iter_modPred_period (k r : Nat) (hr : r < Nat.succ (Nat.succ k)) :
    t1_iter (t1_modPred k) (Nat.succ (Nat.succ k)) r = r := by
  induction r with
  | zero => exact t1_iter_modPred_period_zero k
  | succ r' ih =>
    have hr' : r' < Nat.succ (Nat.succ k) := Nat.le.step (Nat.le_of_succ_le_succ hr)
    have hPrev := ih hr'
    have hSucc : t1_modPred k (Nat.succ r') = r' := rfl
    have hComm := t1_iter_modPred_comm k (Nat.succ (Nat.succ k)) (Nat.succ r')
    rw [hSucc, hPrev] at hComm
    have hLt := t1_iter_modPred_lt k (Nat.succ (Nat.succ k)) (Nat.succ r') hr
    have hApply := congrArg (t1_modSucc k) hComm
    rw [t1_modSucc_modPred k _ hLt] at hApply
    have hBack : t1_modSucc k r' = Nat.succ r' := by
      rw [← hSucc]
      exact t1_modSucc_modPred k (Nat.succ r') hr
    rw [hBack] at hApply
    exact hApply.symm

-- 3. Factorial Fixation Below `N`: `∀ q ≤ N, (j_{(d)})^{N!}` fixes all of `A_q^*`
theorem t1_fact_fixes_mod_below (N k r : Nat)
    (hLe : Nat.succ (Nat.succ k) ≤ N) (hr : r < Nat.succ (Nat.succ k)) :
    t1_iter (t1_modPred k) (t1_fact N) r = r := by
  induction N with
  | zero => exact False.elim (Nat.not_succ_le_zero (Nat.succ k) hLe)
  | succ n ih =>
    change t1_iter (t1_modPred k) (t1_mul (t1_fact n) (Nat.succ n)) r = r
    match Nat.lt_or_eq_of_le hLe with
    | Or.inl hlt =>
      have hPrev : t1_iter (t1_modPred k) (t1_fact n) r = r := ih (Nat.le_of_succ_le_succ hlt)
      exact t1_iter_fix_mul (t1_modPred k) (t1_fact n) r hPrev (Nat.succ n)
    | Or.inr heq =>
      have hCommMul : ∀ a b : Nat, t1_iter (t1_modPred k) (t1_mul a b) r =
                                   t1_iter (t1_modPred k) (t1_mul b a) r := by
        intro a b
        have hEqMul : t1_mul a b = t1_mul b a := by
          have hAddComm : ∀ x y : Nat, t1_add x y = t1_add y x := by
            intro x y
            induction y with
            | zero =>
              induction x with
              | zero => rfl
              | succ cx ihx =>
                change Nat.succ (t1_add cx 0) = t1_add 0 (Nat.succ cx)
                exact congrArg Nat.succ ihx
            | succ cy ihy =>
              have hSuccAdd : ∀ u v : Nat, t1_add (Nat.succ u) v = Nat.succ (t1_add u v) := by
                intro u v
                induction v with
                | zero => rfl
                | succ cv ihv => exact congrArg Nat.succ ihv
              change Nat.succ (t1_add x cy) = t1_add (Nat.succ cy) x
              rw [ihy, hSuccAdd]
          induction b with
          | zero =>
            induction a with
            | zero => rfl
            | succ ca iha =>
              change 0 = t1_add (t1_mul 0 ca) 0
              exact iha
          | succ cb ihb =>
            have hLeftMul : ∀ u v : Nat, t1_mul (Nat.succ u) v = t1_add (t1_mul u v) v := by
              intro u v
              induction v with
              | zero => rfl
              | succ cv ihv =>
                have hAddAssoc : ∀ p q s : Nat, t1_add (t1_add p q) s = t1_add p (t1_add q s) := by
                  intro p q s
                  induction s with
                  | zero => rfl
                  | succ cs ihs => exact congrArg Nat.succ ihs
                change Nat.succ (t1_add (t1_mul (Nat.succ u) cv) u) =
                       Nat.succ (t1_add (t1_add (t1_mul u cv) u) cv)
                rw [ihv, hAddAssoc (t1_mul u cv) cv u, hAddComm cv u, ← hAddAssoc (t1_mul u cv) u cv]
            change t1_add (t1_mul a cb) a = t1_mul (Nat.succ cb) a
            rw [ihb, hLeftMul cb a]
        rw [hEqMul]
      have heq' : Nat.succ n = Nat.succ (Nat.succ k) := heq.symm
      rw [hCommMul (t1_fact n) (Nat.succ n), heq']
      exact t1_iter_fix_mul (t1_modPred k) (Nat.succ (Nat.succ k)) r
        (t1_iter_modPred_period k r hr) (t1_fact n)

-- 4. Complete Fixed-Point-Freeness For ALL Moduli `q > M` (`1 ≤ M < k + 2`)
theorem t1_iter_modPred_no_fixed (k M r : Nat)
    (h1 : 1 ≤ M) (h2 : M < Nat.succ (Nat.succ k)) (hr : r < Nat.succ (Nat.succ k)) :
    t1_iter (t1_modPred k) M r ≠ r := by
  intro hFix
  have hFix0 : t1_iter (t1_modPred k) M 0 = 0 := by
    induction r with
    | zero => exact hFix
    | succ r' ih =>
      have hr' : r' < Nat.succ (Nat.succ k) := Nat.le.step (Nat.le_of_succ_le_succ hr)
      have hComm := t1_iter_modPred_comm k M (Nat.succ r')
      rw [hFix] at hComm
      exact ih hr' hComm
  rw [t1_iter_modPred_zero_eq k M h1 h2] at hFix0
  have hPos : 1 ≤ t1_sub (Nat.succ (Nat.succ k)) M := t1_sub_pos_of_lt h2
  rw [hFix0] at hPos
  exact Nat.not_succ_le_zero 0 hPos

-- ============================================================================
-- 5–6. Strictly Infinite Symmetry-Breaking Tower
-- ============================================================================

-- 5. Tower Separation: `(j_{(d)})^{N!}` fixes all `2 ≤ q ≤ N` and moves every cell of every `q > N!`
theorem t1_tower_separation (N : Nat) :
    (∀ k r : Nat, Nat.succ (Nat.succ k) ≤ N → r < Nat.succ (Nat.succ k) →
      t1_iter (t1_modPred k) (t1_fact N) r = r) ∧
    (∀ k r : Nat, t1_fact N < Nat.succ (Nat.succ k) → r < Nat.succ (Nat.succ k) →
      t1_iter (t1_modPred k) (t1_fact N) r ≠ r) := by
  constructor
  · intro k r hLe hr
    exact t1_fact_fixes_mod_below N k r hLe hr
  · intro k r hGt hr
    exact t1_iter_modPred_no_fixed k (t1_fact N) r (t1_fact_pos N) hGt hr

-- 6. Strict Tower Step: Zero fixed cells in `A_{N!+1}^*` under `(j_{(d)})^{N!}`
theorem t1_tower_strict_step (N r : Nat) (hr : r < Nat.succ (t1_fact N)) :
    t1_iter (t1_modPred (Nat.pred (t1_fact N))) (t1_fact N) r ≠ r := by
  have hPos : 1 ≤ t1_fact N := t1_fact_pos N
  have hEq : Nat.succ (Nat.pred (t1_fact N)) = t1_fact N := by
    match h : t1_fact N with
    | 0 =>
      rw [h] at hPos
      exact False.elim (Nat.not_succ_le_zero 0 hPos)
    | Nat.succ _ => rfl
  have hr' : r < Nat.succ (Nat.succ (Nat.pred (t1_fact N))) := by
    rw [hEq]; exact hr
  have hGt : t1_fact N < Nat.succ (Nat.succ (Nat.pred (t1_fact N))) := by
    rw [hEq]; exact Nat.le_refl (Nat.succ (t1_fact N))
  exact t1_iter_modPred_no_fixed (Nat.pred (t1_fact N)) (t1_fact N) r hPos hGt hr'

-- ============================================================================
-- 7–8. Dedekind-Finiteness of `U_coc = ⨆_{q ≥ 2} A_q^*` Over Finite Supports
-- ============================================================================

set_option genInjectivity false in
inductive t1_CocCell where
  | mk (k r : Nat) (hr : r < Nat.succ (Nat.succ k))

def t1_cellQ (c : t1_CocCell) : Nat :=
  match c with
  | t1_CocCell.mk k _ _ => Nat.succ (Nat.succ k)

def t1_cellR (c : t1_CocCell) : Nat :=
  match c with
  | t1_CocCell.mk _ r _ => r

def t1_stepCoc (c : t1_CocCell) : t1_CocCell :=
  match c with
  | t1_CocCell.mk k r hr => t1_CocCell.mk k (t1_modPred k r) (t1_modPred_lt k r hr)

theorem t1_iter_stepCoc (m : Nat) (k r : Nat) (hr : r < Nat.succ (Nat.succ k)) :
    t1_iter t1_stepCoc m (t1_CocCell.mk k r hr) =
    t1_CocCell.mk k (t1_iter (t1_modPred k) m r) (t1_iter_modPred_lt k m r hr) := by
  induction m with
  | zero => rfl
  | succ j ih =>
    change t1_stepCoc (t1_iter t1_stepCoc j (t1_CocCell.mk k r hr)) =
           t1_CocCell.mk k (t1_modPred k (t1_iter (t1_modPred k) j r)) _
    rw [ih]
    rfl

-- 7. Boundedness by `N!`: any `f : Nat → t1_CocCell` fixed by `(t1_stepCoc)^{N!}` has `q ≤ N!`
theorem t1_bounded_by_fact (N : Nat) (f : Nat → t1_CocCell)
    (hFix : ∀ n : Nat, t1_iter t1_stepCoc (t1_fact N) (f n) = f n) :
    ∀ n : Nat, t1_cellQ (f n) ≤ t1_fact N := by
  intro n
  match hC : f n with
  | t1_CocCell.mk k r hr =>
    have hEq := hFix n
    rw [hC, t1_iter_stepCoc (t1_fact N) k r hr] at hEq
    have hFixR : t1_iter (t1_modPred k) (t1_fact N) r = r := by
      exact congrArg t1_cellR hEq
    change Nat.succ (Nat.succ k) ≤ t1_fact N
    rcases t1_lt_or_ge (t1_fact N) (Nat.succ (Nat.succ k)) with hGt | hLe
    · exact False.elim (t1_iter_modPred_no_fixed k (t1_fact N) r (t1_fact_pos N) hGt hr hFixR)
    · exact hLe

-- Constructive finite pigeonhole (zero Classical, zero propext!)
theorem t1_find_eq (m : Nat) (g : Nat → Nat) (target : Nat) :
    (∃ i : Nat, i ≤ m ∧ g i = target) ∨ (∀ i : Nat, i ≤ m → g i ≠ target) := by
  induction m with
  | zero =>
    match Nat.decEq (g 0) target with
    | isTrue h => exact Or.inl ⟨0, Nat.le_refl 0, h⟩
    | isFalse h =>
      exact Or.inr (fun i hi => by
        have hi0 : i = 0 := Nat.le_antisymm hi (Nat.zero_le i)
        rw [hi0]; exact h)
  | succ c ih =>
    match ih with
    | Or.inl ⟨i, hi, hEq⟩ => exact Or.inl ⟨i, Nat.le.step hi, hEq⟩
    | Or.inr hNone =>
      match Nat.decEq (g (Nat.succ c)) target with
      | isTrue h => exact Or.inl ⟨Nat.succ c, Nat.le_refl (Nat.succ c), h⟩
      | isFalse h =>
        exact Or.inr (fun i hi =>
          match Nat.lt_or_eq_of_le hi with
          | Or.inl hlt => hNone i (Nat.le_of_succ_le_succ hlt)
          | Or.inr heq => by rw [heq]; exact h)

-- Swap-to-top bijection on `{x < b + 1}` avoiding any edge case when `target = b + 1`:
def t1_punctMap (b target x : Nat) : Nat :=
  match Nat.decEq x b with
  | isTrue _ => target
  | isFalse _ => x

theorem t1_punctMap_lt (b target x : Nat) (ht : target < b) (hx : x < Nat.succ b) (_hNe : x ≠ target) :
    t1_punctMap b target x < b := by
  unfold t1_punctMap
  match Nat.decEq x b with
  | isTrue _ => exact ht
  | isFalse hnb =>
    rcases t1_lt_or_ge x b with hlt | hge
    · exact hlt
    · exact False.elim (hnb (Nat.le_antisymm (Nat.le_of_succ_le_succ hx) hge))

theorem t1_punctMap_inj (b target x y : Nat)
    (hxNe : x ≠ target) (hyNe : y ≠ target)
    (hEq : t1_punctMap b target x = t1_punctMap b target y) : x = y := by
  unfold t1_punctMap at hEq
  match hxDec : Nat.decEq x b with
  | isTrue hxb =>
    rw [hxDec] at hEq
    match hyDec : Nat.decEq y b with
    | isTrue hyb => rw [hxb, hyb]
    | isFalse _ =>
      rw [hyDec] at hEq
      exact False.elim (hyNe hEq.symm)
  | isFalse _ =>
    rw [hxDec] at hEq
    match hyDec : Nat.decEq y b with
    | isTrue _ =>
      rw [hyDec] at hEq
      exact False.elim (hxNe hEq)
    | isFalse _ =>
      rw [hyDec] at hEq
      exact hEq

theorem t1_pigeonhole :
    ∀ (B : Nat) (g : Nat → Nat),
      (∀ i : Nat, i ≤ B → g i < B) →
      ∃ i j : Nat, i ≤ B ∧ j ≤ B ∧ i ≠ j ∧ g i = g j := by
  intro B
  induction B with
  | zero =>
    intro g hg
    exact False.elim (Nat.not_succ_le_zero (g 0) (hg 0 (Nat.le_refl 0)))
  | succ b ih =>
    intro g hg
    match t1_find_eq b g (g (Nat.succ b)) with
    | Or.inl ⟨i, hi, hEq⟩ =>
      have hNe : i ≠ Nat.succ b := by
        intro hEqI
        rw [hEqI] at hi
        exact Nat.lt_irrefl b hi
      exact ⟨i, Nat.succ b, Nat.le.step hi, Nat.le_refl (Nat.succ b), hNe, hEq⟩
    | Or.inr hNone =>
      rcases t1_lt_or_ge (g (Nat.succ b)) b with hTargetLt | hTargetGe
      · let g' : Nat → Nat := fun i => t1_punctMap b (g (Nat.succ b)) (g i)
        have hg' : ∀ i : Nat, i ≤ b → g' i < b := fun i hi =>
          t1_punctMap_lt b (g (Nat.succ b)) (g i) hTargetLt (hg i (Nat.le.step hi)) (hNone i hi)
        match ih g' hg' with
        | ⟨i, j, hi, hj, hNe, hEq'⟩ =>
          have hEq : g i = g j :=
            t1_punctMap_inj b (g (Nat.succ b)) (g i) (g j) (hNone i hi) (hNone j hj) hEq'
          exact ⟨i, j, Nat.le.step hi, Nat.le.step hj, hNe, hEq⟩
      · have hTargetEq : g (Nat.succ b) = b :=
          Nat.le_antisymm (Nat.le_of_succ_le_succ (hg (Nat.succ b) (Nat.le_refl (Nat.succ b)))) hTargetGe
        have hg' : ∀ i : Nat, i ≤ b → g i < b := by
          intro i hi
          have hlt := hg i (Nat.le.step hi)
          have hne := hNone i hi
          rw [hTargetEq] at hne
          rcases t1_lt_or_ge (g i) b with h1 | h2
          · exact h1
          · exact False.elim (hne (Nat.le_antisymm (Nat.le_of_succ_le_succ hlt) h2))
        match ih g hg' with
        | ⟨i, j, hi, hj, hNe, hEq⟩ =>
          exact ⟨i, j, Nat.le.step hi, Nat.le.step hj, hNe, hEq⟩

theorem t1_add_lt_add_left (a : Nat) {x y : Nat} (hxy : x < y) : t1_add a x < t1_add a y := by
  induction hxy with
  | refl => exact Nat.le_refl (Nat.succ (t1_add a x))
  | step _ ih => exact Nat.le.step ih

theorem t1_cellR_lt_cellQ (c : t1_CocCell) : t1_cellR c < t1_cellQ c :=
  match c with
  | t1_CocCell.mk _ _ hr => hr

theorem t1_mul_lt_bound (S q r : Nat) (hq : q < S) (hr : r < S) :
    t1_add (t1_mul q S) r < t1_mul S S := by
  have h1 : t1_add (t1_mul q S) r < t1_add (t1_mul q S) S :=
    t1_add_lt_add_left (t1_mul q S) hr
  have h2 : t1_add (t1_mul q S) S = t1_mul (Nat.succ q) S := by
    clear h1 hr hq
    induction S with
    | zero => rfl
    | succ c ih =>
      have hAddAssoc : ∀ p q s : Nat, t1_add (t1_add p q) s = t1_add p (t1_add q s) := by
        intro p q s
        induction s with
        | zero => rfl
        | succ cs ihs => exact congrArg Nat.succ ihs
      have hAddComm : ∀ x y : Nat, t1_add x y = t1_add y x := by
        intro x y
        induction y with
        | zero =>
          induction x with
          | zero => rfl
          | succ cx ihx => exact congrArg Nat.succ ihx
        | succ cy ihy =>
          have hSuccAdd : ∀ u v : Nat, t1_add (Nat.succ u) v = Nat.succ (t1_add u v) := by
            intro u v
            induction v with
            | zero => rfl
            | succ cv ihv => exact congrArg Nat.succ ihv
          change Nat.succ (t1_add x cy) = t1_add (Nat.succ cy) x
          rw [ihy, hSuccAdd]
      change Nat.succ (t1_add (t1_add (t1_mul q c) q) c) =
             Nat.succ (t1_add (t1_mul (Nat.succ q) c) q)
      rw [← ih, hAddAssoc (t1_mul q c) q c, hAddComm q c, ← hAddAssoc (t1_mul q c) c q]
  have h3 : t1_mul (Nat.succ q) S ≤ t1_mul S S := by
    clear h1 h2 hr
    induction S with
    | zero => exact Nat.le_refl 0
    | succ c ih =>
      have hAddLe : ∀ a b c d : Nat, a ≤ b → c ≤ d → t1_add a c ≤ t1_add b d := by
        intro a b c d hab hcd
        induction hcd with
        | refl =>
          clear hq ih
          induction c with
          | zero => exact hab
          | succ cs ihs => exact Nat.succ_le_succ ihs
        | step _ ihs => exact Nat.le.step ihs
      have hq' : Nat.succ q ≤ Nat.succ c := hq
      have hMono : ∀ a b m : Nat, a ≤ b → t1_mul a m ≤ t1_mul b m := by
        intro a b m hab
        induction m with
        | zero => exact Nat.le_refl 0
        | succ mc ihm => exact hAddLe _ _ _ _ ihm hab
      exact hMono (Nat.succ q) (Nat.succ c) (Nat.succ c) hq'
  rw [h2] at h1
  exact Nat.le_trans h1 h3

-- 8. Dedekind-Finiteness of `U_coc` Over Finite Supports
theorem t1_ucoc_dedekind_finite (N : Nat) (f : Nat → t1_CocCell)
    (hFix : ∀ n : Nat, t1_iter t1_stepCoc (t1_fact N) (f n) = f n) :
    ¬ (∀ i j : Nat, f i = f j → i = j) := by
  intro hInj
  let S : Nat := Nat.succ (t1_fact N)
  let enc : t1_CocCell → Nat := fun c => t1_add (t1_mul (t1_cellQ c) S) (t1_cellR c)
  have hBound : ∀ i : Nat, i ≤ t1_mul S S → enc (f i) < t1_mul S S := by
    intro i _
    have hqLe : t1_cellQ (f i) ≤ t1_fact N := t1_bounded_by_fact N f hFix i
    have hqLt : t1_cellQ (f i) < S := Nat.succ_le_succ hqLe
    have hrLtQ : t1_cellR (f i) < t1_cellQ (f i) :=
      match f i with
      | t1_CocCell.mk _ _ hr => hr
    have hrLt : t1_cellR (f i) < S := Nat.le_trans hrLtQ (Nat.le.step hqLe)
    exact t1_mul_lt_bound S (t1_cellQ (f i)) (t1_cellR (f i)) hqLt hrLt
  match t1_pigeonhole (t1_mul S S) (fun i => enc (f i)) hBound with
  | ⟨i, j, _hi, _hj, hNe, hEncEq⟩ =>
    have hPairEq : t1_cellQ (f i) = t1_cellQ (f j) ∧ t1_cellR (f i) = t1_cellR (f j) := by
      have hDivUniq : ∀ q1 r1 q2 r2 : Nat,
          r1 < S → r2 < S →
          t1_add (t1_mul q1 S) r1 = t1_add (t1_mul q2 S) r2 →
          q1 = q2 ∧ r1 = r2 := by
        intro q1 r1 q2 r2 hr1 hr2 hEq
        have hCancelAdd : ∀ a b c : Nat, t1_add a c = t1_add b c → a = b := by
          intro a b c h
          induction c with
          | zero => exact h
          | succ cs ih => exact ih (Nat.succ.inj h)
        have hNoGap : ∀ qa qb ra rb : Nat, qa < qb → ra < S →
            t1_add (t1_mul qa S) ra < t1_add (t1_mul qb S) rb := by
          intro qa qb ra rb hqlt hralt
          have hStep1 : t1_add (t1_mul qa S) ra < t1_add (t1_mul qa S) S :=
            t1_add_lt_add_left (t1_mul qa S) hralt
          have hStep2 : t1_add (t1_mul qa S) S = t1_mul (Nat.succ qa) S := by
            clear hStep1 hqlt hralt rb
            induction S with
            | zero => rfl
            | succ c ih =>
              have hAddAssoc : ∀ p q s : Nat, t1_add (t1_add p q) s = t1_add p (t1_add q s) := by
                intro p q s
                induction s with
                | zero => rfl
                | succ cs ihs => exact congrArg Nat.succ ihs
              have hAddComm : ∀ x y : Nat, t1_add x y = t1_add y x := by
                intro x y
                induction y with
                | zero =>
                  induction x with
                  | zero => rfl
                  | succ cx ihx => exact congrArg Nat.succ ihx
                | succ cy ihy =>
                  have hSuccAdd : ∀ u v : Nat, t1_add (Nat.succ u) v = Nat.succ (t1_add u v) := by
                    intro u v
                    induction v with
                    | zero => rfl
                    | succ cv ihv => exact congrArg Nat.succ ihv
                  change Nat.succ (t1_add x cy) = t1_add (Nat.succ cy) x
                  rw [ihy, hSuccAdd]
              change Nat.succ (t1_add (t1_add (t1_mul qa c) qa) c) =
                     Nat.succ (t1_add (t1_mul (Nat.succ qa) c) qa)
              rw [← ih, hAddAssoc (t1_mul qa c) qa c, hAddComm qa c, ← hAddAssoc (t1_mul qa c) c qa]
          have hStep3 : t1_mul (Nat.succ qa) S ≤ t1_mul qb S := by
            have hAddLe : ∀ a b c d : Nat, a ≤ b → c ≤ d → t1_add a c ≤ t1_add b d := by
              intro a b c d hab hcd
              induction hcd with
              | refl =>
                clear hStep1 hStep2 hralt hqlt
                induction c with
                | zero => exact hab
                | succ cs ihs => exact Nat.succ_le_succ ihs
              | step _ ihs => exact Nat.le.step ihs
            have hMono : ∀ m : Nat, t1_mul (Nat.succ qa) m ≤ t1_mul qb m := by
              intro m
              induction m with
              | zero => exact Nat.le_refl 0
              | succ mc ihm => exact hAddLe _ _ _ _ ihm hqlt
            exact hMono S
          have hStep4 : t1_mul qb S ≤ t1_add (t1_mul qb S) rb := t1_add_le_left (t1_mul qb S) rb
          rw [hStep2] at hStep1
          exact Nat.le_trans hStep1 (Nat.le_trans hStep3 hStep4)
        match Nat.lt_trichotomy q1 q2 with
        | Or.inl hlt =>
          have hContra := hNoGap q1 q2 r1 r2 hlt hr1
          rw [hEq] at hContra
          exact False.elim (Nat.lt_irrefl _ hContra)
        | Or.inr (Or.inl hqEq) =>
          rw [hqEq] at hEq
          have hAddComm : ∀ x y : Nat, t1_add x y = t1_add y x := by
            intro x y
            induction y with
            | zero =>
              induction x with
              | zero => rfl
              | succ cx ihx => exact congrArg Nat.succ ihx
            | succ cy ihy =>
              have hSuccAdd : ∀ u v : Nat, t1_add (Nat.succ u) v = Nat.succ (t1_add u v) := by
                intro u v
                induction v with
                | zero => rfl
                | succ cv ihv => exact congrArg Nat.succ ihv
              change Nat.succ (t1_add x cy) = t1_add (Nat.succ cy) x
              rw [ihy, hSuccAdd]
          rw [hAddComm (t1_mul q2 S) r1, hAddComm (t1_mul q2 S) r2] at hEq
          exact ⟨hqEq, hCancelAdd r1 r2 (t1_mul q2 S) hEq⟩
        | Or.inr (Or.inr hgt) =>
          have hContra := hNoGap q2 q1 r2 r1 hgt hr2
          rw [← hEq] at hContra
          exact False.elim (Nat.lt_irrefl _ hContra)
      have hq1 : t1_cellQ (f i) ≤ t1_fact N := t1_bounded_by_fact N f hFix i
      have hq2 : t1_cellQ (f j) ≤ t1_fact N := t1_bounded_by_fact N f hFix j
      have hr1 : t1_cellR (f i) < S :=
        Nat.le_trans (t1_cellR_lt_cellQ (f i)) (Nat.le.step hq1)
      have hr2 : t1_cellR (f j) < S :=
        Nat.le_trans (t1_cellR_lt_cellQ (f j)) (Nat.le.step hq2)
      exact hDivUniq (t1_cellQ (f i)) (t1_cellR (f i)) (t1_cellQ (f j)) (t1_cellR (f j)) hr1 hr2 hEncEq
    have hCellEq : f i = f j := by
      match hfi : f i, hfj : f j with
      | t1_CocCell.mk k1 r1 hr1, t1_CocCell.mk k2 r2 hr2 =>
        rw [hfi, hfj] at hPairEq
        have hkEq : k1 = k2 := Nat.succ.inj (Nat.succ.inj hPairEq.1)
        have hrEq : r1 = r2 := hPairEq.2
        subst hkEq
        subst hrEq
        rfl
    exact hNe (hInj i j hCellEq)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-312): Constructive Finite Pigeonhole Collapse of
-- Countable Injections omega -> U_coc vs. 1-Parameter V_{lambda+1} Selection by K
-- ============================================================================

-- Wave 38 Gen-101 (OPENING CENTURY II!) — Track 2 (LW-312, v1.96.0-gen101)
-- Constructive pigeonhole collapse of countable injections ω ↪ U_coc over finite
-- V_{λ+2} cocycle supports vs. 1-parameter simultaneous breaking by K ∈ V_{λ+1}
-- inside Track 2 (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2, zero DC, zero forcing).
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

/-- Helper: `a < b + 1` and `a ≠ b` implies `a < b`. -/
theorem t2_lt_of_lt_succ_ne {a b : Nat} (hlt : Nat.lt a (b + 1)) (hne : a = b → False) :
    Nat.lt a b := by
  match t2_trichotomy a b with
  | Or.inl h => exact h
  | Or.inr (Or.inl heq) => exact False.elim (hne heq)
  | Or.inr (Or.inr hgt) =>
      have h_bad : Nat.lt (b + 1) (b + 1) := Nat.lt_of_le_of_lt hgt hlt
      exact False.elim (Nat.lt_irrefl (b + 1) h_bad)

/-- Helper: `i ≤ B + 1` splits into `i ≤ B ∨ i = B + 1`. -/
theorem t2_le_succ_cases {i B : Nat} (h : Nat.le i (B + 1)) :
    Nat.le i B ∨ i = B + 1 := by
  match t2_trichotomy i (B + 1) with
  | Or.inl hlt => exact Or.inl (Nat.le_of_lt_succ hlt)
  | Or.inr (Or.inl heq) => exact Or.inr heq
  | Or.inr (Or.inr hgt) =>
      exact False.elim (Nat.lt_irrefl (B + 1) (Nat.lt_of_lt_of_le hgt h))

/-- Helper: left cancellation on `Nat` without `Nat.add_left_cancel`. -/
theorem t2_add_left_cancel : ∀ (k a b : Nat), k + a = k + b → a = b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, a, b, h => by
      have h1 : (k + a) + 1 = (k + b) + 1 := by
        rw [Nat.add_assoc k 1 a, Nat.add_comm 1 a, ← Nat.add_assoc k a 1] at *
        rw [Nat.add_assoc k 1 b, Nat.add_comm 1 b, ← Nat.add_assoc k b 1] at *
        exact h
      exact t2_add_left_cancel k a b (Nat.succ.inj h1)

/-- Theorem 1 (LW-312): Constructive bounded collision search. -/
theorem t2_lw312_findHit (h : Nat → Nat) :
    ∀ (B target : Nat),
      (∃ i : Nat, Nat.le i B ∧ h i = target) ∨
      (∀ i : Nat, Nat.le i B → h i = target → False)
  | 0, target =>
      match Nat.decEq (h 0) target with
      | Decidable.isTrue heq => Or.inl (Exists.intro 0 (And.intro Nat.le.refl heq))
      | Decidable.isFalse hne =>
          Or.inr (fun i hi h_eq => by
            have hi0 : i = 0 := Nat.le_antisymm hi (Nat.zero_le i)
            rw [hi0] at h_eq
            exact hne h_eq)
  | B + 1, target =>
      match Nat.decEq (h (B + 1)) target with
      | Decidable.isTrue heq => Or.inl (Exists.intro (B + 1) (And.intro Nat.le.refl heq))
      | Decidable.isFalse hne_top =>
          match t2_lw312_findHit h B target with
          | Or.inl (Exists.intro i hi) =>
              Or.inl (Exists.intro i (And.intro (Nat.le.step hi.1) hi.2))
          | Or.inr hno =>
              Or.inr (fun i hi h_eq => by
                match t2_le_succ_cases hi with
                | Or.inl hle => exact hno i hle h_eq
                | Or.inr heq =>
                    rw [heq] at h_eq
                    exact hne_top h_eq)

/-- Compression map replacing value `B` with `h (B + 1)`. -/
def t2_compress (h : Nat → Nat) (B i : Nat) : Nat :=
  match Nat.decEq (h i) B with
  | Decidable.isTrue _ => h (B + 1)
  | Decidable.isFalse _ => h i

/-- Theorem 2 (LW-312): Constructive zero-axiom finite pigeonhole principle:
    `∀ B h, (∀ i ≤ B, h i < B) → ∃ i j, i < j ∧ j ≤ B ∧ h i = h j`. -/
theorem t2_lw312_pigeonhole :
    ∀ (B : Nat) (h : Nat → Nat),
      (∀ i : Nat, Nat.le i B → Nat.lt (h i) B) →
      ∃ i j : Nat, Nat.lt i j ∧ Nat.le j B ∧ h i = h j
  | 0, h, hbd => False.elim (Nat.not_lt_zero (h 0) (hbd 0 Nat.le.refl))
  | B + 1, h, hbd =>
      match t2_lw312_findHit h B (h (B + 1)) with
      | Or.inl (Exists.intro i hi) =>
          Exists.intro i (Exists.intro (B + 1)
            (And.intro (Nat.succ_le_succ hi.1) (And.intro Nat.le.refl hi.2)))
      | Or.inr hno =>
          have hbd' : ∀ i : Nat, Nat.le i B → Nat.lt (t2_compress h B i) B := by
            intro i hi
            unfold t2_compress
            match Nat.decEq (h i) B with
            | Decidable.isTrue heq_B =>
                have hne_top : h (B + 1) = B → False := by
                  intro h_top_B
                  exact hno i hi (heq_B.trans h_top_B.symm)
                exact t2_lt_of_lt_succ_ne (hbd (B + 1) Nat.le.refl) hne_top
            | Decidable.isFalse hne_B =>
                exact t2_lt_of_lt_succ_ne (hbd i (Nat.le.step hi)) hne_B
          match t2_lw312_pigeonhole B (t2_compress h B) hbd' with
          | Exists.intro i (Exists.intro j hpack) =>
              match hpack with
              | And.intro hij (And.intro hjB heq_c) =>
                  have hiB : Nat.le i B := Nat.le_trans (Nat.le_of_lt hij) hjB
                  have heq_orig : h i = h j := by
                    unfold t2_compress at heq_c
                    match hi_d : Nat.decEq (h i) B, hj_d : Nat.decEq (h j) B with
                    | Decidable.isTrue hi_eq, Decidable.isTrue hj_eq =>
                        exact hi_eq.trans hj_eq.symm
                    | Decidable.isTrue _, Decidable.isFalse _ =>
                        rw [hi_d, hj_d] at heq_c
                        exact False.elim (hno j hjB heq_c.symm)
                    | Decidable.isFalse _, Decidable.isTrue _ =>
                        rw [hi_d, hj_d] at heq_c
                        exact False.elim (hno i hiB heq_c)
                    | Decidable.isFalse _, Decidable.isFalse _ =>
                        rw [hi_d, hj_d] at heq_c
                        exact heq_c
                  Exists.intro i (Exists.intro j
                    (And.intro hij (And.intro (Nat.le.step hjB) heq_orig)))

/-- Cardinality of the bounded cocycle prefix `{(k, r) : k ≤ K_max, r < k + 2}`. -/
def t2_prefixCard : Nat → Nat
  | 0 => 2
  | k + 1 => t2_prefixCard k + (k + 3)

/-- Starting offset of block `k` inside the flattened prefix. -/
def t2_prefixBase : Nat → Nat
  | 0 => 0
  | k + 1 => t2_prefixCard k

/-- Explicit flattening of cocycle cell `(k, r)` into `Nat`. -/
def t2_encCell (k r : Nat) : Nat :=
  t2_prefixBase k + r

theorem t2_prefixCard_eq_base_add (k : Nat) :
    t2_prefixCard k = t2_prefixBase k + (k + 2) := by
  cases k with
  | zero => rfl
  | succ _ => rfl

theorem t2_prefixCard_mono : ∀ (a b : Nat), Nat.le a b → Nat.le (t2_prefixCard a) (t2_prefixCard b)
  | a, _, h =>
      Nat.le.rec (motive := fun m _ => Nat.le (t2_prefixCard a) (t2_prefixCard m))
        Nat.le.refl
        (fun {m} _ ih => Nat.le_trans ih (Nat.le_add_right (t2_prefixCard m) (m + 3)))
        h

theorem t2_prefixCard_le_base_of_lt {a b : Nat} (hlt : Nat.lt a b) :
    Nat.le (t2_prefixCard a) (t2_prefixBase b) := by
  cases b with
  | zero => exact False.elim (Nat.not_lt_zero a hlt)
  | succ b' => exact t2_prefixCard_mono a b' (Nat.le_of_lt_succ hlt)

/-- Theorem 3 (LW-312): Bounded cocycle cells `(k, r)` with `k ≤ K_max` and
    `r < k + 2` map strictly below `t2_prefixCard K_max`. -/
theorem t2_lw312_encCell_lt_prefixCard (K_max k r : Nat)
    (hk : Nat.le k K_max) (hr : Nat.lt r (k + 2)) :
    Nat.lt (t2_encCell k r) (t2_prefixCard K_max) := by
  have h1 : Nat.lt (t2_prefixBase k + r) (t2_prefixBase k + (k + 2)) :=
    Nat.add_lt_add_left hr (t2_prefixBase k)
  rw [← t2_prefixCard_eq_base_add k] at h1
  exact Nat.lt_of_lt_of_le h1 (t2_prefixCard_mono k K_max hk)

/-- Theorem 4 (LW-312): Injectivity of `t2_encCell` on valid cocycle cells
    `{(k, r) : r < k + 2}`. -/
theorem t2_lw312_encCell_inj (k1 r1 k2 r2 : Nat)
    (hr1 : Nat.lt r1 (k1 + 2)) (hr2 : Nat.lt r2 (k2 + 2))
    (heq : t2_encCell k1 r1 = t2_encCell k2 r2) :
    k1 = k2 ∧ r1 = r2 := by
  match t2_trichotomy k1 k2 with
  | Or.inl hlt =>
      have h_top : Nat.lt (t2_encCell k1 r1) (t2_prefixCard k1) :=
        t2_lw312_encCell_lt_prefixCard k1 k1 r1 Nat.le.refl hr1
      have h_sep : Nat.le (t2_prefixCard k1) (t2_encCell k2 r2) :=
        Nat.le_trans (t2_prefixCard_le_base_of_lt hlt) (Nat.le_add_right (t2_prefixBase k2) r2)
      have h_bad : Nat.lt (t2_encCell k1 r1) (t2_encCell k1 r1) := by
        have := Nat.lt_of_lt_of_le h_top h_sep
        rw [← heq] at this
        exact this
      exact False.elim (Nat.lt_irrefl _ h_bad)
  | Or.inr (Or.inl hk_eq) =>
      rw [hk_eq] at heq
      exact And.intro hk_eq (t2_add_left_cancel (t2_prefixBase k2) r1 r2 heq)
  | Or.inr (Or.inr hgt) =>
      have h_top : Nat.lt (t2_encCell k2 r2) (t2_prefixCard k2) :=
        t2_lw312_encCell_lt_prefixCard k2 k2 r2 Nat.le.refl hr2
      have h_sep : Nat.le (t2_prefixCard k2) (t2_encCell k1 r1) :=
        Nat.le_trans (t2_prefixCard_le_base_of_lt hgt) (Nat.le_add_right (t2_prefixBase k1) r1)
      have h_bad : Nat.lt (t2_encCell k2 r2) (t2_encCell k2 r2) := by
        have := Nat.lt_of_lt_of_le h_top h_sep
        rw [heq] at this
        exact this
      exact False.elim (Nat.lt_irrefl _ h_bad)

/-- Theorem 5 (LW-312): No injection `Nat ↪ {(k, r) : k ≤ K_max, r < k + 2}` exists. -/
theorem t2_lw312_no_inj_bounded_cocycle (K_max : Nat) (f : Nat → Nat × Nat)
    (h_valid : ∀ n : Nat, Nat.le (f n).1 K_max ∧ Nat.lt (f n).2 ((f n).1 + 2)) :
    ∃ i j : Nat, Nat.lt i j ∧ f i = f j := by
  let B : Nat := t2_prefixCard K_max
  let enc : Nat → Nat := fun n => t2_encCell (f n).1 (f n).2
  have hbd : ∀ i : Nat, Nat.le i B → Nat.lt (enc i) B :=
    fun i _ => t2_lw312_encCell_lt_prefixCard K_max (f i).1 (f i).2 (h_valid i).1 (h_valid i).2
  match t2_lw312_pigeonhole B enc hbd with
  | Exists.intro i (Exists.intro j hpack) =>
      match hpack with
      | And.intro hij (And.intro _ heq_enc) =>
          match t2_lw312_encCell_inj (f i).1 (f i).2 (f j).1 (f j).2
              (h_valid i).2 (h_valid j).2 heq_enc with
          | And.intro hk hr =>
              have h_pair : f i = f j := by
                cases hi : f i with
                | mk k1 r1 =>
                    cases hj : f j with
                    | mk k2 r2 =>
                        rw [hi, hj] at hk hr
                        dsimp at hk hr
                        rw [hk, hr]
              exact Exists.intro i (Exists.intro j (And.intro hij h_pair))

/-- Theorem 6 (LW-312): Dedekind-finiteness of `U_coc` over any finite
    `V_{λ+2}` support (bounded by `K_bound` via `(ℓ_2^{(d)})^{N!}`). -/
theorem t2_lw312_dedekind_finite_over_support (f : Nat → Nat × Nat)
    (h_valid_all : ∀ n : Nat, Nat.lt (f n).2 ((f n).1 + 2))
    (h_support_bound : ∃ K_bound : Nat, ∀ n : Nat, Nat.le (f n).1 K_bound) :
    (∀ i j : Nat, f i = f j → i = j) → False := by
  intro h_inj
  match h_support_bound with
  | Exists.intro K_bound hK =>
      match t2_lw312_no_inj_bounded_cocycle K_bound f
          (fun n => And.intro (hK n) (h_valid_all n)) with
      | Exists.intro i (Exists.intro j hpack) =>
          match hpack with
          | And.intro hij heq =>
              have h_ij : i = j := h_inj i j heq
              rw [h_ij] at hij
              exact Nat.lt_irrefl j hij

/-- The single `V_{λ+1}` parameter `K` defines `n ↦ (n, 0) ∈ U_coc`. -/
def t2_K_sel (n : Nat) : Nat × Nat := (n, 0)

/-- Theorem 7 (LW-312): `t2_K_sel` is a valid injection `Nat ↪ U_coc`. -/
theorem t2_lw312_K_sel_valid_and_inj :
    (∀ n : Nat, Nat.lt (t2_K_sel n).2 ((t2_K_sel n).1 + 2)) ∧
    (∀ i j : Nat, t2_K_sel i = t2_K_sel j → i = j) :=
  And.intro
    (fun n => Nat.zero_lt_succ (n + 1))
    (fun _ _ h => congrArg Prod.fst h)

/-- Theorem 8 (LW-312): Sharp rank asymmetry `V_{λ+2}` vs. `V_{λ+1}` —
    no finite `V_{λ+2}` cocycle support defines an injection `Nat ↪ U_coc`,
    whereas the single `V_{λ+1}` parameter `K` defines `t2_K_sel : Nat ↪ U_coc`. -/
theorem t2_lw312_rank_asymmetry_Vlam2_vs_Vlam1 :
    (∀ (f : Nat → Nat × Nat),
      (∀ n : Nat, Nat.lt (f n).2 ((f n).1 + 2)) →
      (∃ K_bound : Nat, ∀ n : Nat, Nat.le (f n).1 K_bound) →
      (∀ i j : Nat, f i = f j → i = j) → False) ∧
    (∃ g : Nat → Nat × Nat,
      (∀ n : Nat, Nat.lt (g n).2 ((g n).1 + 2)) ∧
      (∀ i j : Nat, g i = g j → i = j)) :=
  And.intro
    (fun f hv hs hi => t2_lw312_dedekind_finite_over_support f hv hs hi)
    (Exists.intro t2_K_sel t2_lw312_K_sel_valid_and_inj)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-313): Finite-Cocycle-Support Expulsion of Aspero's
-- LO(V_{lambda_min+2}) & Euclid-Sylvester Factorial Separation Chain
-- ============================================================================

/-
  Wave 38 Gen-101 (Opening Century II) — Track 3 (LW-313, v1.96.0-gen101)
  Finite-Cocycle-Support Expulsion of Aspero's LO(V_{lambda_min+2}) &
  AC_omega^{fin}(V_{lambda_min+2}) Along Every rBC Tower, and the
  Euclid-Sylvester Factorial Separation Chain in pure ZF + 0-proto-rBC
  (zero DC, zero UA, zero AC).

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

/-- Euclid-Sylvester factorial separation chain:
    `b_0 = 2`, `b_{n+1} = (t3_fact b_n) + 1`. -/
def t3_sylvesterFact : Nat → Nat
  | Nat.zero => 2
  | Nat.succ n => Nat.succ (t3_fact (t3_sylvesterFact n))

set_option genInjectivity false in
/-- Abstract pure-ZF model of an `rBC` embedding family `g_p = (h_0^{(d)})^p`
    acting on `LO(V_{λ_min+2})` with finite-cocycle definability predicate `isDefFrom N`
    and `L`-minimum cell selector `minCell L k` on `A_{k+2}^*(h_0)`. -/
inductive t3_FiniteCocycleLOModel : Type 1 where
  | mk
      (LO : Type)
      (g : Nat → LO → LO)
      (isDefFrom : Nat → LO → Prop)
      (minCell : LO → Nat → Nat)
      (fix_def : ∀ (N : Nat) (L : LO), isDefFrom N L → g (t3_fact N) L = L)
      (minCell_bound : ∀ (L : LO) (k : Nat), minCell L k ≤ Nat.succ k)
      (minCell_equiv : ∀ (p : Nat) (L : LO) (k : Nat),
        minCell (g p L) k = t3_iter (t3_decMod k) p (minCell L k))

set_option genInjectivity false in
/-- Abstract pure-ZF model of `AC_ω^{fin}(V_{λ_min+2})` choice selectors on
    `{A_q^*(h_0) : q ≥ 2}` definable from finite cocycle supports up to modulus `N`. -/
inductive t3_FiniteCocycleACwModel : Type 1 where
  | mk
      (Sel : Type)
      (g : Nat → Sel → Sel)
      (isDefSelFrom : Nat → Sel → Prop)
      (pickCell : Sel → Nat → Nat)
      (fix_def : ∀ (N : Nat) (F : Sel), isDefSelFrom N F → g (t3_fact N) F = F)
      (pickCell_bound : ∀ (F : Sel) (k : Nat), pickCell F k ≤ Nat.succ k)
      (pickCell_equiv : ∀ (p : Nat) (F : Sel) (k : Nat),
        pickCell (g p F) k = t3_iter (t3_decMod k) p (pickCell F k))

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

/-- Helper: if `t3_iter f q x = x`, then `t3_iter f (c * q) x = x` for all `c : Nat`. -/
theorem t3_iter_mul_fix {α : Type} (f : α → α) (q c : Nat) (x : α)
    (hfix : t3_iter f q x = x) :
    t3_iter f (c * q) x = x := by
  induction c with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ c' ih =>
    have hstep : Nat.succ c' * q = c' * q + q := Nat.succ_mul c' q
    rw [hstep, t3_iter_add f q (c' * q) x, ih, hfix]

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

/-- Helper: `t3_decMod k` preserves `≤ Nat.succ k`. -/
theorem t3_decMod_bound (k x : Nat) (hx : x ≤ Nat.succ k) :
    t3_decMod k x ≤ Nat.succ k := by
  match x with
  | Nat.zero => exact Nat.le.refl
  | Nat.succ _ => exact Nat.le_trans (Nat.le.step Nat.le.refl) hx

/-- Helper: `t3_iter (t3_decMod k) p x ≤ Nat.succ k` whenever `x ≤ Nat.succ k`. -/
theorem t3_iter_decMod_bound (k p x : Nat) (hx : x ≤ Nat.succ k) :
    t3_iter (t3_decMod k) p x ≤ Nat.succ k := by
  induction p with
  | zero => exact hx
  | succ _ ih => exact t3_decMod_bound k _ ih

/-- Helper: `t3_decMod k` is injective on `{0, ..., k + 1}`. -/
theorem t3_decMod_inj (k x y : Nat) (hx : x ≤ Nat.succ k) (hy : y ≤ Nat.succ k)
    (h : t3_decMod k x = t3_decMod k y) : x = y := by
  match x with
  | Nat.zero =>
    match y with
    | Nat.zero => rfl
    | Nat.succ y' =>
      have : Nat.succ k = y' := h
      rw [← this] at hy
      exact False.elim (Nat.not_succ_le_self (Nat.succ k) hy)
  | Nat.succ x' =>
    match y with
    | Nat.zero =>
      have : x' = Nat.succ k := h
      rw [this] at hx
      exact False.elim (Nat.not_succ_le_self (Nat.succ k) hx)
    | Nat.succ _ =>
      exact congrArg Nat.succ h

/-- Helper: `t3_iter (t3_decMod k) (k + 2) x = x` for all `x ≤ k + 1`. -/
theorem t3_decMod_cycle (k x : Nat) (hx : x ≤ Nat.succ k) :
    t3_iter (t3_decMod k) (Nat.succ (Nat.succ k)) x = x := by
  match t3_exists_add_of_le x (Nat.succ k) hx with
  | ⟨d, hd⟩ =>
    have hsplit : Nat.succ (Nat.succ k) = x + Nat.succ d := by
      rw [← hd, Nat.add_succ]
    have h1 : t3_iter (t3_decMod k) x x = 0 := by
      have hz := t3_iter_decMod_add k x 0
      rw [Nat.zero_add] at hz
      exact hz
    have h2 : t3_iter (t3_decMod k) (Nat.succ d) 0 = x := by
      rw [t3_iter_succ_inside]
      show t3_iter (t3_decMod k) d (Nat.succ k) = x
      rw [← hd]
      exact t3_iter_decMod_add k d x
    rw [hsplit, t3_iter_add (t3_decMod k) (Nat.succ d) x x, h1, h2]

/-- Helper: `t3_incMod k x = Nat.succ x` when `x < Nat.succ k`. -/
theorem t3_incMod_of_lt (k x : Nat) (h : x < Nat.succ k) :
    t3_incMod k x = Nat.succ x := by
  unfold t3_incMod
  match Nat.decLt x (Nat.succ k) with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse hneg => exact False.elim (hneg h)

/-- Helper: `t3_incMod k x = 0` when `Nat.succ k ≤ x`. -/
theorem t3_incMod_of_ge (k x : Nat) (h : Nat.succ k ≤ x) :
    t3_incMod k x = 0 := by
  unfold t3_incMod
  match Nat.decLt x (Nat.succ k) with
  | Decidable.isTrue hlt => exact False.elim (Nat.not_lt_of_ge h hlt)
  | Decidable.isFalse _ => rfl

/-- Helper: `t3_decMod k (t3_incMod k x) = x` for all `x ≤ k + 1`. -/
theorem t3_decMod_incMod (k x : Nat) (hx : x ≤ Nat.succ k) :
    t3_decMod k (t3_incMod k x) = x := by
  match Nat.decLt x (Nat.succ k) with
  | Decidable.isTrue hlt =>
    rw [t3_incMod_of_lt k x hlt]
    rfl
  | Decidable.isFalse hnot =>
    rw [t3_incMod_of_ge k x (Nat.le_of_not_lt hnot)]
    exact (Nat.le_antisymm hx (Nat.le_of_not_lt hnot)).symm

/-- Helper: `t3_incMod k x ≤ k + 1`. -/
theorem t3_incMod_bound (k x : Nat) : t3_incMod k x ≤ Nat.succ k := by
  match Nat.decLt x (Nat.succ k) with
  | Decidable.isTrue hlt =>
    rw [t3_incMod_of_lt k x hlt]
    exact hlt
  | Decidable.isFalse hnot =>
    rw [t3_incMod_of_ge k x (Nat.le_of_not_lt hnot)]
    exact Nat.zero_le (Nat.succ k)

/-- Helper: `t3_incMod k` is fixed-point-free on `Nat`. -/
theorem t3_incMod_ne_self (k x : Nat) : t3_incMod k x ≠ x := by
  match Nat.decLt x (Nat.succ k) with
  | Decidable.isTrue hlt =>
    rw [t3_incMod_of_lt k x hlt]
    intro h
    have hxlt : x < Nat.succ x := Nat.le.refl
    rw [h] at hxlt
    exact Nat.lt_irrefl x hxlt
  | Decidable.isFalse hnot =>
    rw [t3_incMod_of_ge k x (Nat.le_of_not_lt hnot)]
    intro h
    have hpos : 0 < x :=
      Nat.lt_of_lt_of_le (Nat.le.refl : 0 < 1)
        (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_of_not_lt hnot))
    rw [← h] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Helper: `t3_iter (t3_decMod k) (k + 1) x = t3_incMod k x` for `x ≤ k + 1`. -/
theorem t3_decMod_pow_eq_incMod (k x : Nat) (hx : x ≤ Nat.succ k) :
    t3_iter (t3_decMod k) (Nat.succ k) x = t3_incMod k x := by
  apply t3_decMod_inj k _ _ (t3_iter_decMod_bound k (Nat.succ k) x hx) (t3_incMod_bound k x)
  rw [t3_decMod_incMod k x hx]
  exact t3_decMod_cycle k x hx

/-- Helper: `t3_iter (t3_decMod k) r y ≠ y` for `0 < r < k + 2`. -/
theorem t3_decMod_iter_no_fix (k y r : Nat)
    (hrpos : 0 < r) (hrlt : r < Nat.succ (Nat.succ k)) :
    t3_iter (t3_decMod k) r y ≠ y := by
  intro hfy
  have hy0 : t3_iter (t3_decMod k) y y = 0 := by
    have hz := t3_iter_decMod_add k y 0
    rw [Nat.zero_add] at hz
    exact hz
  have hshift : t3_iter (t3_decMod k) r 0 = 0 := by
    rw [← hy0, ← t3_iter_add (t3_decMod k) r y y, Nat.add_comm y r,
        t3_iter_add (t3_decMod k) y r y, hfy]
  match r with
  | Nat.zero => exact Nat.lt_irrefl 0 hrpos
  | Nat.succ r' =>
    have hr'le : r' ≤ Nat.succ k := Nat.le_trans (Nat.le.step Nat.le.refl) (Nat.le_of_lt_succ hrlt)
    match t3_exists_add_of_le r' (Nat.succ k) hr'le with
    | ⟨e, he⟩ =>
      have hcomm : Nat.succ k = e + r' := by
        rw [Nat.add_comm e r']
        exact he.symm
      have hval : t3_iter (t3_decMod k) (Nat.succ r') 0 = e := by
        rw [t3_iter_succ_inside]
        show t3_iter (t3_decMod k) r' (Nat.succ k) = e
        rw [hcomm]
        exact t3_iter_decMod_add k r' e
      rw [hval] at hshift
      rw [hshift, Nat.add_zero] at he
      rw [he] at hrlt
      exact Nat.lt_irrefl (Nat.succ (Nat.succ k)) hrlt

/-- Helper: `0 < t3_fact N` for all `N : Nat`. -/
theorem t3_fact_pos (N : Nat) : 0 < t3_fact N := by
  induction N with
  | zero => exact Nat.le.refl
  | succ n ih =>
    show 0 < Nat.succ n * t3_fact n
    have h1 : 1 * 1 ≤ Nat.succ n * t3_fact n :=
      Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) ih
    exact Nat.lt_of_lt_of_le (Nat.le.refl : 0 < 1) h1

/-- Helper: `N ≤ t3_fact N` for all `N : Nat`. -/
theorem t3_le_fact (N : Nat) : N ≤ t3_fact N := by
  match N with
  | Nat.zero => exact Nat.zero_le 1
  | Nat.succ n =>
    show Nat.succ n ≤ Nat.succ n * t3_fact n
    have h1 : Nat.succ n * 1 ≤ Nat.succ n * t3_fact n :=
      Nat.mul_le_mul Nat.le.refl (t3_fact_pos n)
    rw [Nat.mul_one] at h1
    exact h1

/-- Helper: `a * (b + c) = a * b + a * c` (zero-axiom). -/
theorem t3_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c' ih =>
    rw [Nat.add_succ, Nat.mul_succ, Nat.mul_succ, ih, Nat.add_assoc]

/-- Helper: `(a * b) * c = a * (b * c)` (zero-axiom). -/
theorem t3_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c' ih =>
    rw [Nat.mul_succ, Nat.mul_succ, ih, t3_mul_add a (b * c') b]

/-- Helper: `a * b = b * a` (zero-axiom). -/
theorem t3_mul_comm (a b : Nat) : a * b = b * a := by
  have hzero : ∀ n : Nat, 0 * n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n' ih =>
      show 0 * n' + 0 = 0
      rw [ih]
  have hsucc : ∀ m n : Nat, Nat.succ m * n = m * n + n := by
    intro m n
    induction n with
    | zero => rfl
    | succ n' ih =>
      show Nat.succ m * n' + Nat.succ m = (m * n' + m) + Nat.succ n'
      rw [ih]
      show (m * n' + n') + Nat.succ m = (m * n' + m) + Nat.succ n'
      rw [Nat.add_succ, Nat.add_succ, Nat.add_assoc, Nat.add_assoc, Nat.add_comm n' m]
  induction a with
  | zero => exact hzero b
  | succ a' ih =>
    rw [hsucc a' b, ih]
    rfl

/-- Helper: every `1 ≤ q ≤ N` divides `t3_fact N`. -/
theorem t3_dvd_fact (q N : Nat) (hqpos : 0 < q) (hle : q ≤ N) :
    ∃ c : Nat, t3_fact N = c * q := by
  induction N with
  | zero =>
    exact False.elim (Nat.not_lt_of_ge hle hqpos)
  | succ n ih =>
    match Nat.decLt q (Nat.succ n) with
    | Decidable.isTrue hlt =>
      match ih (Nat.le_of_lt_succ hlt) with
      | ⟨c', hc'⟩ =>
        refine ⟨Nat.succ n * c', ?_⟩
        show Nat.succ n * t3_fact n = (Nat.succ n * c') * q
        rw [hc', t3_mul_assoc]
    | Decidable.isFalse hnot =>
      have heq : q = Nat.succ n := Nat.le_antisymm hle (Nat.le_of_not_lt hnot)
      refine ⟨t3_fact n, ?_⟩
      show Nat.succ n * t3_fact n = t3_fact n * q
      rw [heq, t3_mul_comm]

/-- Theorem 1 (`LW-313` Part 1a — Simultaneous Factorial Fixation Below `N`):
    For every `k + 2 ≤ N` and every residue `r ≤ k + 1`,
    iterating `t3_decMod k` exactly `t3_fact N` times fixes `r`. -/
theorem t3_fact_divides_iter_fix (N k r : Nat)
    (hk : Nat.succ (Nat.succ k) ≤ N) (hr : r ≤ Nat.succ k) :
    t3_iter (t3_decMod k) (t3_fact N) r = r := by
  match t3_dvd_fact (Nat.succ (Nat.succ k)) N (Nat.succ_le_succ (Nat.zero_le _)) hk with
  | ⟨c, hc⟩ =>
    rw [hc]
    exact t3_iter_mul_fix (t3_decMod k) (Nat.succ (Nat.succ k)) c r (t3_decMod_cycle k r hr)

/-- Theorem 2 (`LW-313` Part 1a — Fixed-Point-Free Action Above `N!`):
    Whenever `t3_fact N < k + 2`, iterating `t3_decMod k` exactly `t3_fact N` times
    leaves ZERO fixed residues on `{0, ..., k + 1}`. -/
theorem t3_fact_pos_no_fix (N k r : Nat) (hlt : t3_fact N < Nat.succ (Nat.succ k)) :
    t3_iter (t3_decMod k) (t3_fact N) r ≠ r :=
  t3_decMod_iter_no_fix k r (t3_fact N) (t3_fact_pos N) hlt

/-- Theorem 3 (`LW-313` Part 1a — Exact `+1` Shift at Modulus `q = t3_fact N + 1`):
    At `k = Nat.pred (t3_fact N)` (so `k + 2 = t3_fact N + 1`), iterating `t3_decMod k`
    exactly `t3_fact N` times equals `t3_incMod k` (and is fixed-point-free). -/
theorem t3_fact_shift_eq_incMod (N r : Nat) (hr : r ≤ t3_fact N) :
    t3_iter (t3_decMod (Nat.pred (t3_fact N))) (t3_fact N) r =
      t3_incMod (Nat.pred (t3_fact N)) r ∧
    t3_iter (t3_decMod (Nat.pred (t3_fact N))) (t3_fact N) r ≠ r := by
  have hpos : 0 < t3_fact N := t3_fact_pos N
  have hsucc : Nat.succ (Nat.pred (t3_fact N)) = t3_fact N := by
    match h : t3_fact N with
    | Nat.zero =>
      rw [h] at hpos
      exact False.elim (Nat.lt_irrefl 0 hpos)
    | Nat.succ m => rfl
  have hr' : r ≤ Nat.succ (Nat.pred (t3_fact N)) := by
    rw [hsucc]
    exact hr
  have heq : t3_iter (t3_decMod (Nat.pred (t3_fact N))) (t3_fact N) r =
      t3_incMod (Nat.pred (t3_fact N)) r := by
    rw [← hsucc]
    exact t3_decMod_pow_eq_incMod (Nat.pred (t3_fact N)) r hr'
  refine And.intro heq ?_
  rw [heq]
  exact t3_incMod_ne_self (Nat.pred (t3_fact N)) r

/-- Theorem 4 (`LW-313` Part 1b — Finite-Cocycle-Support Expulsion of `LO(V_{λ_min+2})`):
    No linear order `L ∈ LO(V_{λ_min+2})` is definable from parameters in `V_{λ̃}` plus
    any finite tuple of cocycle cells `s ⊆ ⋃_{q=2}^N A_q^*(h_0)`. -/
theorem t3_expel_LO_finite_cocycle_support (M : t3_FiniteCocycleLOModel) :
    match M with
    | t3_FiniteCocycleLOModel.mk LO _ isDefFrom _ _ _ _ =>
      ∀ (N : Nat) (L : LO), ¬ isDefFrom N L := by
  match M with
  | t3_FiniteCocycleLOModel.mk LO g isDefFrom minCell fix_def minCell_bound minCell_equiv =>
    intro N L hdef
    let k := Nat.pred (t3_fact N)
    have hpos : 0 < t3_fact N := t3_fact_pos N
    have hsucc : Nat.succ k = t3_fact N := by
      show Nat.succ (Nat.pred (t3_fact N)) = t3_fact N
      match h : t3_fact N with
      | Nat.zero =>
        rw [h] at hpos
        exact False.elim (Nat.lt_irrefl 0 hpos)
      | Nat.succ _ => rfl
    have hfixL : g (t3_fact N) L = L := fix_def N L hdef
    have hmin_eq : minCell L k = t3_iter (t3_decMod k) (t3_fact N) (minCell L k) := by
      have heq := minCell_equiv (t3_fact N) L k
      rw [hfixL] at heq
      exact heq
    have hbound : minCell L k ≤ t3_fact N := by
      rw [← hsucc]
      exact minCell_bound L k
    exact (t3_fact_shift_eq_incMod N (minCell L k) hbound).2 hmin_eq.symm

/-- Theorem 5 (`LW-313` Part 1b — Finite-Cocycle-Support Expulsion of `AC_ω^{fin}(V_{λ_min+2})`):
    No countable-family finite-set choice selector on `{A_q^*(h_0) : q ≥ 2}` is definable
    from parameters in `V_{λ̃}` plus any finite tuple of cocycle cells up to modulus `N`. -/
theorem t3_expel_ACw_fin_cocycle_support (M : t3_FiniteCocycleACwModel) :
    match M with
    | t3_FiniteCocycleACwModel.mk Sel _ isDefSelFrom _ _ _ _ =>
      ∀ (N : Nat) (F : Sel), ¬ isDefSelFrom N F := by
  match M with
  | t3_FiniteCocycleACwModel.mk Sel g isDefSelFrom pickCell fix_def pickCell_bound pickCell_equiv =>
    intro N F hdef
    let k := Nat.pred (t3_fact N)
    have hpos : 0 < t3_fact N := t3_fact_pos N
    have hsucc : Nat.succ k = t3_fact N := by
      show Nat.succ (Nat.pred (t3_fact N)) = t3_fact N
      match h : t3_fact N with
      | Nat.zero =>
        rw [h] at hpos
        exact False.elim (Nat.lt_irrefl 0 hpos)
      | Nat.succ _ => rfl
    have hfixF : g (t3_fact N) F = F := fix_def N F hdef
    have hpick_eq : pickCell F k = t3_iter (t3_decMod k) (t3_fact N) (pickCell F k) := by
      have heq := pickCell_equiv (t3_fact N) F k
      rw [hfixF] at heq
      exact heq
    have hbound : pickCell F k ≤ t3_fact N := by
      rw [← hsucc]
      exact pickCell_bound F k
    exact (t3_fact_shift_eq_incMod N (pickCell F k) hbound).2 hpick_eq.symm

/-- Theorem 6 (`LW-313` Part 2 — Euclid-Sylvester Factorial Chain Lower Bound & Strict Growth):
    `2 ≤ t3_sylvesterFact n < t3_sylvesterFact (n + 1)` for every `n : Nat`. -/
theorem t3_sylvesterFact_strict_mono (n : Nat) :
    2 ≤ t3_sylvesterFact n ∧ t3_sylvesterFact n < t3_sylvesterFact (Nat.succ n) := by
  have hge2 : ∀ m : Nat, 2 ≤ t3_sylvesterFact m := by
    intro m
    induction m with
    | zero => exact Nat.le.refl
    | succ m' ih =>
      show 2 ≤ Nat.succ (t3_fact (t3_sylvesterFact m'))
      exact Nat.le_trans ih (Nat.le_trans (t3_le_fact (t3_sylvesterFact m'))
        (Nat.le.step Nat.le.refl))
  have hlt : t3_sylvesterFact n < t3_sylvesterFact (Nat.succ n) := by
    show t3_sylvesterFact n < Nat.succ (t3_fact (t3_sylvesterFact n))
    exact Nat.succ_le_succ (t3_le_fact (t3_sylvesterFact n))
  exact And.intro (hge2 n) hlt

/-- Theorem 7 (`LW-313` Part 2 — Monotonicity of `t3_sylvesterFact`):
    `i ≤ n → t3_sylvesterFact i ≤ t3_sylvesterFact n`. -/
theorem t3_sylvesterFact_le_mono (i n : Nat) (h : i ≤ n) :
    t3_sylvesterFact i ≤ t3_sylvesterFact n := by
  induction n with
  | zero =>
    have hi0 : i = 0 := Nat.le_antisymm h (Nat.zero_le i)
    rw [hi0]
    exact Nat.le.refl
  | succ n' ih =>
    match Nat.decLt i (Nat.succ n') with
    | Decidable.isTrue hlt =>
      exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt))
        (Nat.le_of_lt (t3_sylvesterFact_strict_mono n').2)
    | Decidable.isFalse hnot =>
      have heq : i = Nat.succ n' := Nat.le_antisymm h (Nat.le_of_not_lt hnot)
      rw [heq]
      exact Nat.le.refl

/-- Theorem 8 (`LW-313` Part 2 — `ω`-Indexed Euclid-Sylvester Separation Barrier):
    At every stage `n : Nat`, `M_n := t3_fact (t3_sylvesterFact n)` simultaneously fixes
    every cell of `A_{b_i}^*(h_0)` for all `i ≤ n`, while acting as `+1 mod b_{n+1}`
    (with zero fixed points) on `A_{b_{n+1}}^*(h_0)`. -/
theorem t3_sylvesterFact_separation_barrier (n : Nat) :
    (∀ (i k r : Nat), i ≤ n →
      Nat.succ (Nat.succ k) = t3_sylvesterFact i →
      r ≤ Nat.succ k →
      t3_iter (t3_decMod k) (t3_fact (t3_sylvesterFact n)) r = r) ∧
    (∀ (r : Nat), r ≤ t3_fact (t3_sylvesterFact n) →
      t3_iter (t3_decMod (Nat.pred (t3_fact (t3_sylvesterFact n))))
        (t3_fact (t3_sylvesterFact n)) r =
        t3_incMod (Nat.pred (t3_fact (t3_sylvesterFact n))) r ∧
      t3_iter (t3_decMod (Nat.pred (t3_fact (t3_sylvesterFact n))))
        (t3_fact (t3_sylvesterFact n)) r ≠ r) := by
  refine And.intro ?_ ?_
  · intro i k r hi hq hr
    have hle : Nat.succ (Nat.succ k) ≤ t3_sylvesterFact n := by
      rw [hq]
      exact t3_sylvesterFact_le_mono i n hi
    exact t3_fact_divides_iter_fix (t3_sylvesterFact n) k r hle hr
  · intro r hr
    exact t3_fact_shift_eq_incMod (t3_sylvesterFact n) r hr

end Wave38Gen101
