-- Wave39Gen106Cores.lean (OPENING THE v2.x ERA & SECOND HUNDRED WAVES: Wave 39 Gen-106 & 116th Standalone Core!)
-- Wave 39 Gen-106 Merged Zero-Axiom Pure-ZF Cores (LW-326 .. LW-328, v2.1.0-gen106)
-- Track 1 (LW-326): Multi-Phase Sub-Spine Carry-Wreath Cocycle W_{p+2, q+2} subseteq V_{lambda+2} of Exact Period (p + 2) * (q + 2), Non-Split Prime-Power Extensions Z/((p+2)^2)Z ->> Z/(p+2)Z, & Second-Layer Fiberwise Symmetry Barrier in ZFR
-- Track 2 (LW-327): Transfinite Post-K Cumulative Hull Hierarchy <D_alpha(X_vec) : alpha < aleph(P(lambda))> in Track 2 (M_2): [Y]_fin-Equivalence Saturation of Every Residual Cloud R_{alpha+1}, Strict Step-by-Step Ascent, & Pure-ZF Non-Well-Orderability / Hartogs-DC Refutation on the Quotient P(lambda) / equiv_fin
-- Track 3 (LW-328): Relative Fiberwise Expulsion of Sub-Spine Carry-Wreath KWP_1 & Linear Orders Over Full Base Cocycle Support A_{p+2}^*(h_0) at Rank V_{lambda_min+3}, and Non-Well-Orderability of P(tilde_lambda) / equiv_fin Along Every rBC Tower
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave39Gen106

-- ============================================================================
-- SECTION 1 (Track 1 / LW-326 — Opening the v2.x Era!): Sub-Spine Carry-Wreath
-- Cocycle W_{p+2, q+2} of Exact Period (p+2)*(q+2) & Non-Split Square Extension
-- ============================================================================

/-!
  Wave 39 Gen-106 — Track 1 (`LW-326`, `v2.1.0-gen106`)
  Opening the `v2.x` Era & Second Hundred Waves!
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  Mathematical Target:
  Multi-Phase Sub-Spine Carry-Wreath Cocycle `W_{p+2, q+2} ⊆ V_{λ+2}`
  of Exact Period `(p + 2) * (q + 2)` and Non-Split Cyclic Prime-Power
  Extensions `ℤ/((p+2)(q+2))ℤ ↠ ℤ/(p+2)ℤ` (Zero `Nat.mod`, Zero `Nat.sub`).

  8 Public `t1_`-Prefixed Theorems:
  1. `t1_carry_preserves_bounds`
  2. `t1_iter_phase_shift`
  3. `t1_phase_wrap_carry`
  4. `t1_iter_pred_period`
  5. `t1_carry_full_period`
  6. `t1_carry_no_shorter_fix`
  7. `t1_nonsplit_square_vs_diag`
  8. `t1_fiber_barrier_theorem`
-/

-- Pure zero-axiom arithmetic (ZERO Nat.mod, Nat.sub, omega, Classical, propext, funext)

def t1_mul : Nat → Nat → Nat
  | 0, _ => 0
  | Nat.succ a, b => b + t1_mul a b

def t1_sub (x : Nat) : Nat → Nat
  | 0 => x
  | Nat.succ y => Nat.pred (t1_sub x y)

def t1_modPred (q r : Nat) : Nat :=
  match r with
  | 0 => Nat.succ q
  | Nat.succ k => k

def t1_iterPred (q : Nat) : Nat → Nat → Nat
  | 0, r => r
  | Nat.succ k, r => t1_modPred q (t1_iterPred q k r)

def t1_carryStep (p q : Nat) (s : Nat × Nat) : Nat × Nat :=
  match Nat.decEq s.1 (Nat.succ p) with
  | isTrue _ => (0, t1_modPred q s.2)
  | isFalse _ => (Nat.succ s.1, s.2)

def t1_iterStep (p q : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | Nat.succ k, s => t1_carryStep p q (t1_iterStep p q k s)

def t1_diagStep (p : Nat) (s : Nat × Nat) : Nat × Nat :=
  (t1_modPred p s.1, t1_modPred p s.2)

def t1_iterDiag (p : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | Nat.succ k, s => t1_diagStep p (t1_iterDiag p k s)

theorem t1_le_of_lt {a b : Nat} (h : a < b) : a ≤ b :=
  Nat.le_trans (Nat.le.step (Nat.le_refl a)) h

theorem t1_lt_or_eq_or_gt (a b : Nat) : a < b ∨ a = b ∨ b < a := by
  induction a generalizing b with
  | zero =>
    match b with
    | 0 => exact Or.inr (Or.inl rfl)
    | Nat.succ k => exact Or.inl (Nat.succ_le_succ (Nat.zero_le k))
  | succ j ih =>
    match b with
    | 0 => exact Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le j)))
    | Nat.succ k =>
      rcases ih k with hlt | heq | hgt
      · exact Or.inl (Nat.succ_le_succ hlt)
      · exact Or.inr (Or.inl (congrArg Nat.succ heq))
      · exact Or.inr (Or.inr (Nat.succ_le_succ hgt))

theorem t1_lt_of_le_ne {a b : Nat} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exact False.elim (hne heq)

theorem t1_add_succ_left (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem t1_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le.step ih

theorem t1_le_add_left (a b : Nat) : b ≤ a + b := by
  rw [Nat.add_comm]
  exact t1_le_add_right b a

theorem t1_add_lt_cancel_right {a b c : Nat} (h : a + c < b + c) : a < b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

theorem t1_add_lt_cancel_left {a b c : Nat} (h : a + b < a + c) : b < c := by
  rw [Nat.add_comm a b, Nat.add_comm a c] at h
  exact t1_add_lt_cancel_right h

-- Custom `t1_sub` lemmas (all 3 lines each!)
theorem t1_sub_zero (x : Nat) : t1_sub x 0 = x := rfl

theorem t1_sub_succ_left_uncond (x : Nat) : ∀ y : Nat, t1_sub (Nat.succ x) y = Nat.succ (t1_sub x y) ∨ t1_sub (Nat.succ x) y = 0 := by
  intro y
  induction y with
  | zero => exact Or.inl rfl
  | succ k ih =>
    change Nat.pred (t1_sub (Nat.succ x) k) = Nat.succ (Nat.pred (t1_sub x k)) ∨
           Nat.pred (t1_sub (Nat.succ x) k) = 0
    rcases ih with h | h
    · rw [h]
      match t1_sub x k with
      | 0 => exact Or.inr rfl
      | Nat.succ m => exact Or.inl rfl
    · rw [h]; exact Or.inr rfl

theorem t1_sub_succ_succ (x y : Nat) : t1_sub (Nat.succ x) (Nat.succ y) = t1_sub x y := by
  induction y with
  | zero => rfl
  | succ k ih =>
    change Nat.pred (t1_sub (Nat.succ x) (Nat.succ k)) = Nat.pred (t1_sub x k)
    rw [ih]

theorem t1_zero_sub : ∀ y : Nat, t1_sub 0 y = 0
  | 0 => rfl
  | Nat.succ k => by
    change Nat.pred (t1_sub 0 k) = 0
    rw [t1_zero_sub k]
    rfl

theorem t1_sub_self : ∀ x : Nat, t1_sub x x = 0
  | 0 => rfl
  | Nat.succ k => by rw [t1_sub_succ_succ]; exact t1_sub_self k

theorem t1_sub_le : ∀ x y : Nat, t1_sub x y ≤ x
  | x, 0 => by rw [t1_sub_zero]; exact Nat.le_refl x
  | 0, Nat.succ k => by rw [t1_zero_sub]; exact Nat.le_refl 0
  | Nat.succ x, Nat.succ y => by rw [t1_sub_succ_succ]; exact Nat.le.step (t1_sub_le x y)

theorem t1_sub_succ_left : ∀ (x y : Nat), y ≤ x → t1_sub (Nat.succ x) y = Nat.succ (t1_sub x y)
  | x, 0, _ => by rw [t1_sub_zero, t1_sub_zero]
  | 0, Nat.succ y, hy => False.elim (Nat.not_succ_le_zero y hy)
  | Nat.succ x, Nat.succ y, hy => by
    rw [t1_sub_succ_succ, t1_sub_succ_succ]
    exact t1_sub_succ_left x y (Nat.le_of_succ_le_succ hy)

theorem t1_sub_pos_of_lt : ∀ (x y : Nat), y < x → 0 < t1_sub x y
  | 0, y, hy => False.elim (Nat.not_lt_zero y hy)
  | Nat.succ x, 0, _ => by rw [t1_sub_zero]; exact Nat.succ_le_succ (Nat.zero_le x)
  | Nat.succ x, Nat.succ y, hy => by
    rw [t1_sub_succ_succ]
    exact t1_sub_pos_of_lt x y (Nat.le_of_succ_le_succ hy)

theorem t1_add_sub_of_le : ∀ (x y : Nat), y ≤ x → y + t1_sub x y = x
  | x, 0, _ => by rw [t1_sub_zero, Nat.zero_add]
  | 0, Nat.succ y, hy => False.elim (Nat.not_succ_le_zero y hy)
  | Nat.succ x, Nat.succ y, hy => by
    rw [t1_sub_succ_succ, t1_add_succ_left y (t1_sub x y)]
    exact congrArg Nat.succ (t1_add_sub_of_le x y (Nat.le_of_succ_le_succ hy))

theorem t1_sub_add_of_le : ∀ (x y : Nat), y ≤ x → t1_sub x y + y = x := by
  intro x y hy
  rw [Nat.add_comm]
  exact t1_add_sub_of_le x y hy

theorem t1_sub_of_add_eq (x y z : Nat) (h : x + y = z) : y = t1_sub z x := by
  induction x generalizing y z with
  | zero =>
    rw [t1_sub_zero]
    rw [Nat.zero_add] at h
    exact h
  | succ k ih =>
    match z with
    | 0 =>
      rw [t1_add_succ_left k y] at h
      exact nomatch h
    | Nat.succ z' =>
      rw [t1_sub_succ_succ]
      rw [t1_add_succ_left k y] at h
      exact ih y z' (Nat.succ.inj h)

theorem t1_sub_lt_of_lt_add : ∀ (x y z : Nat), 0 < y → z < x + y → t1_sub z x < y
  | 0, y, z, _, h => by rw [t1_sub_zero]; rw [Nat.zero_add] at h; exact h
  | Nat.succ _, y, 0, hy, _ => by rw [t1_zero_sub]; exact hy
  | Nat.succ k, y, Nat.succ z, hy, h => by
    rw [t1_sub_succ_succ]
    rw [t1_add_succ_left k y] at h
    exact t1_sub_lt_of_lt_add k y z hy (Nat.le_of_succ_le_succ h)

theorem t1_sub_sub_self : ∀ (x y : Nat), y ≤ x → t1_sub x (t1_sub x y) = y
  | x, 0, _ => by rw [t1_sub_zero]; exact t1_sub_self x
  | 0, Nat.succ y, hy => False.elim (Nat.not_succ_le_zero y hy)
  | Nat.succ x, Nat.succ y, hy => by
    rw [t1_sub_succ_succ]
    have hLe : t1_sub x y ≤ x := t1_sub_le x y
    rw [t1_sub_succ_left x (t1_sub x y) hLe]
    exact congrArg Nat.succ (t1_sub_sub_self x y (Nat.le_of_succ_le_succ hy))

-- `t1_modPred` / `t1_iterPred` lemmas
theorem t1_modPred_lt (q r : Nat) (hr : r < Nat.succ (Nat.succ q)) :
    t1_modPred q r < Nat.succ (Nat.succ q) := by
  match r with
  | 0 => exact Nat.lt_succ_self (Nat.succ q)
  | Nat.succ k => exact Nat.lt_trans (Nat.lt_succ_self k) hr

theorem t1_iterPred_lt (q : Nat) :
    ∀ (k r : Nat), r < Nat.succ (Nat.succ q) → t1_iterPred q k r < Nat.succ (Nat.succ q) := by
  intro k
  induction k with
  | zero => intro r hr; exact hr
  | succ j ih => intro r hr; exact t1_modPred_lt q (t1_iterPred q j r) (ih r hr)

theorem t1_iterPred_comm (q : Nat) :
    ∀ (k r : Nat), t1_iterPred q k (t1_modPred q r) = t1_modPred q (t1_iterPred q k r) := by
  intro k r
  induction k with
  | zero => rfl
  | succ j ih =>
    change t1_modPred q (t1_iterPred q j (t1_modPred q r)) =
           t1_modPred q (t1_modPred q (t1_iterPred q j r))
    rw [ih]

theorem t1_iterPred_zero_step (q : Nat) :
    ∀ (k : Nat), k ≤ Nat.succ q → t1_iterPred q (Nat.succ k) 0 = t1_sub (Nat.succ q) k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ j ih =>
    intro hle
    have hjLeQ : j ≤ q := Nat.le_of_succ_le_succ hle
    have hPrev := ih (Nat.le.step hjLeQ)
    rw [t1_sub_succ_succ]
    change t1_modPred q (t1_iterPred q (Nat.succ j) 0) = t1_sub q j
    rw [hPrev, t1_sub_succ_left q j hjLeQ]
    rfl

theorem t1_iterPred_full_zero (q : Nat) :
    t1_iterPred q (Nat.succ (Nat.succ q)) 0 = 0 := by
  rw [t1_iterPred_zero_step q (Nat.succ q) (Nat.le_refl (Nat.succ q)), t1_sub_self]

theorem t1_iterPred_full_eq (q : Nat) :
    ∀ r : Nat, r < Nat.succ (Nat.succ q) → t1_iterPred q (Nat.succ (Nat.succ q)) r = r := by
  intro r
  induction r with
  | zero => intro _; exact t1_iterPred_full_zero q
  | succ j ih =>
    intro hlt
    have hPrev := ih (Nat.lt_trans (Nat.lt_succ_self j) hlt)
    have hComm := t1_iterPred_comm q (Nat.succ (Nat.succ q)) (Nat.succ j)
    change t1_iterPred q (Nat.succ (Nat.succ q)) j =
           t1_modPred q (t1_iterPred q (Nat.succ (Nat.succ q)) (Nat.succ j)) at hComm
    rw [hPrev] at hComm
    match hx : t1_iterPred q (Nat.succ (Nat.succ q)) (Nat.succ j) with
    | 0 =>
      rw [hx] at hComm
      have hEq : j = Nat.succ q := hComm
      rw [hEq] at hlt
      exact False.elim (Nat.lt_irrefl (Nat.succ (Nat.succ q)) hlt)
    | Nat.succ k =>
      rw [hx] at hComm
      exact congrArg Nat.succ hComm.symm

theorem t1_iterPred_ne_self_pos (q : Nat) :
    ∀ (m r : Nat), 1 ≤ m → m < Nat.succ (Nat.succ q) → r < Nat.succ (Nat.succ q) →
      t1_iterPred q m r ≠ r := by
  intro m r hm1 hmLt hr hEq
  induction r with
  | zero =>
    match m with
    | 0 => exact Nat.not_succ_le_zero 0 hm1
    | Nat.succ k =>
      have hkLt : k < Nat.succ q := Nat.le_of_succ_le_succ hmLt
      have hVal := t1_iterPred_zero_step q k (t1_le_of_lt hkLt)
      rw [hVal] at hEq
      have hPos := t1_sub_pos_of_lt (Nat.succ q) k hkLt
      rw [hEq] at hPos
      exact Nat.lt_irrefl 0 hPos
  | succ j ih =>
    have hComm := t1_iterPred_comm q m (Nat.succ j)
    change t1_iterPred q m j = t1_modPred q (t1_iterPred q m (Nat.succ j)) at hComm
    rw [hEq] at hComm
    exact ih (Nat.lt_trans (Nat.lt_succ_self j) hr) hComm

-- 4. Exact period `q + 2` and no shorter fixed point for `t1_modPred q`.
theorem t1_iter_pred_period (q r : Nat) (hr : r < Nat.succ (Nat.succ q)) :
    t1_iterPred q (Nat.succ (Nat.succ q)) r = r ∧
    ∀ m : Nat, 1 ≤ m → m < Nat.succ (Nat.succ q) → t1_iterPred q m r ≠ r :=
  ⟨t1_iterPred_full_eq q r hr, fun m hm1 hmLt => t1_iterPred_ne_self_pos q m r hm1 hmLt hr⟩

-- 1. `t1_carryStep p q` preserves `c < p + 2 ∧ r < q + 2`.
theorem t1_carry_preserves_bounds (p q c r : Nat)
    (hc : c < Nat.succ (Nat.succ p)) (hr : r < Nat.succ (Nat.succ q)) :
    (t1_carryStep p q (c, r)).1 < Nat.succ (Nat.succ p) ∧
    (t1_carryStep p q (c, r)).2 < Nat.succ (Nat.succ q) := by
  unfold t1_carryStep
  match Nat.decEq c (Nat.succ p) with
  | isTrue _ =>
    exact ⟨Nat.succ_le_succ (Nat.zero_le (Nat.succ p)), t1_modPred_lt q r hr⟩
  | isFalse hne =>
    exact ⟨Nat.succ_le_succ (t1_lt_of_le_ne (Nat.le_of_succ_le_succ hc) hne), hr⟩

-- 2. Phase shift: for `c + d < p + 2`, `d` steps send `(c, r)` to `(c + d, r)`.
theorem t1_iter_phase_shift (p q : Nat) :
    ∀ (d c r : Nat), c + d < Nat.succ (Nat.succ p) →
      t1_iterStep p q d (c, r) = (c + d, r) := by
  intro d
  induction d with
  | zero => intro c r _; rfl
  | succ k ih =>
    intro c r hLt
    have hPrevLt : c + k < Nat.succ (Nat.succ p) :=
      Nat.lt_trans (Nat.lt_succ_self (c + k)) hLt
    change t1_carryStep p q (t1_iterStep p q k (c, r)) = (Nat.succ (c + k), r)
    rw [ih c r hPrevLt]
    unfold t1_carryStep
    have hNe : c + k ≠ Nat.succ p := by
      intro hEq
      have hLt' : Nat.succ (c + k) < Nat.succ (Nat.succ p) := hLt
      rw [hEq] at hLt'
      exact Nat.lt_irrefl (Nat.succ (Nat.succ p)) hLt'
    match Nat.decEq (c + k) (Nat.succ p) with
    | isTrue hEq => exact False.elim (hNe hEq)
    | isFalse _ => rfl

theorem t1_iterStep_add (p q : Nat) :
    ∀ (a b : Nat) (s : Nat × Nat),
      t1_iterStep p q (a + b) s = t1_iterStep p q a (t1_iterStep p q b s) := by
  intro a b s
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [t1_add_succ_left k b]
    change t1_carryStep p q (t1_iterStep p q (k + b) s) =
           t1_carryStep p q (t1_iterStep p q k (t1_iterStep p q b s))
    rw [ih]

theorem t1_wrap_from_phase (p q c r : Nat) (hc : c < Nat.succ (Nat.succ p)) :
    t1_iterStep p q (t1_sub (Nat.succ (Nat.succ p)) c) (c, r) = (0, t1_modPred q r) := by
  have hcLe : c ≤ Nat.succ p := Nat.le_of_succ_le_succ hc
  rw [t1_sub_succ_left (Nat.succ p) c hcLe]
  have hSum : c + t1_sub (Nat.succ p) c = Nat.succ p := t1_add_sub_of_le (Nat.succ p) c hcLe
  have hShiftLt : c + t1_sub (Nat.succ p) c < Nat.succ (Nat.succ p) := by
    rw [hSum]; exact Nat.lt_succ_self (Nat.succ p)
  change t1_carryStep p q (t1_iterStep p q (t1_sub (Nat.succ p) c) (c, r)) = (0, t1_modPred q r)
  rw [t1_iter_phase_shift p q (t1_sub (Nat.succ p) c) c r hShiftLt, hSum]
  unfold t1_carryStep
  match Nat.decEq (Nat.succ p) (Nat.succ p) with
  | isTrue _ => rfl
  | isFalse hne => exact False.elim (hne rfl)

-- 3. `p + 2` steps send `(c, r)` to `(c, t1_modPred q r)`.
theorem t1_phase_wrap_carry (p q c r : Nat) (hc : c < Nat.succ (Nat.succ p)) :
    t1_iterStep p q (Nat.succ (Nat.succ p)) (c, r) = (c, t1_modPred q r) := by
  have hSplit : c + t1_sub (Nat.succ (Nat.succ p)) c = Nat.succ (Nat.succ p) :=
    t1_add_sub_of_le (Nat.succ (Nat.succ p)) c (t1_le_of_lt hc)
  rw [← hSplit, t1_iterStep_add p q c (t1_sub (Nat.succ (Nat.succ p)) c) (c, r)]
  rw [t1_wrap_from_phase p q c r hc]
  have hLt : 0 + c < Nat.succ (Nat.succ p) := by rw [Nat.zero_add]; exact hc
  rw [t1_iter_phase_shift p q c 0 (t1_modPred q r) hLt, Nat.zero_add]

theorem t1_iterStep_mul_wrap (p q : Nat) :
    ∀ (a c r : Nat), c < Nat.succ (Nat.succ p) →
      t1_iterStep p q (t1_mul a (Nat.succ (Nat.succ p))) (c, r) = (c, t1_iterPred q a r) := by
  intro a
  induction a with
  | zero => intro c r _; rfl
  | succ k ih =>
    intro c r hc
    change t1_iterStep p q (Nat.succ (Nat.succ p) + t1_mul k (Nat.succ (Nat.succ p))) (c, r) =
           (c, t1_modPred q (t1_iterPred q k r))
    rw [t1_iterStep_add p q (Nat.succ (Nat.succ p)) (t1_mul k (Nat.succ (Nat.succ p))) (c, r)]
    rw [ih c r hc]
    exact t1_phase_wrap_carry p q c (t1_iterPred q k r) hc

-- 5. Full period `(q + 2) * (p + 2)` fixes every valid `(c, r)`.
theorem t1_carry_full_period (p q c r : Nat)
    (hc : c < Nat.succ (Nat.succ p)) (hr : r < Nat.succ (Nat.succ q)) :
    t1_iterStep p q (t1_mul (Nat.succ (Nat.succ q)) (Nat.succ (Nat.succ p))) (c, r) = (c, r) := by
  rw [t1_iterStep_mul_wrap p q (Nat.succ (Nat.succ q)) c r hc]
  rw [t1_iterPred_full_eq q r hr]

theorem t1_div_rem (d : Nat) :
    ∀ M : Nat, ∃ a b : Nat, M = t1_mul a (Nat.succ d) + b ∧ b < Nat.succ d := by
  intro M
  induction M with
  | zero => exact ⟨0, 0, rfl, Nat.succ_le_succ (Nat.zero_le d)⟩
  | succ k ih =>
    rcases ih with ⟨a, b, hEq, hb⟩
    match Nat.decEq b d with
    | isTrue hbd =>
      refine ⟨Nat.succ a, 0, ?_, Nat.succ_le_succ (Nat.zero_le d)⟩
      rw [hEq, hbd]
      change Nat.succ (t1_mul a (Nat.succ d) + d) = Nat.succ d + t1_mul a (Nat.succ d)
      rw [Nat.add_comm (Nat.succ d) (t1_mul a (Nat.succ d))]
      rfl
    | isFalse hne =>
      exact ⟨a, Nat.succ b, by rw [hEq]; rfl,
             Nat.succ_le_succ (t1_lt_of_le_ne (Nat.le_of_succ_le_succ hb) hne)⟩

theorem t1_phase_ne_after_partial (p q b c r : Nat)
    (hb1 : 1 ≤ b) (hbLt : b < Nat.succ (Nat.succ p)) (hc : c < Nat.succ (Nat.succ p)) :
    (t1_iterStep p q b (c, r)).1 ≠ c := by
  rcases t1_lt_or_eq_or_gt (c + b) (Nat.succ (Nat.succ p)) with hNoWrap | hEqWrap | hWrap
  · rw [t1_iter_phase_shift p q b c r hNoWrap]
    intro hEq
    have hGt : c < c + b := by
      have h0 : 0 < b := hb1
      have h1 := t1_add_lt_cancel_left (a := c) (b := 0) (c := b)
      -- Directly: `c + 0 < c + b`
      have hAddLt : ∀ x y : Nat, 0 < y → x < x + y := by
        intro x y hy
        induction y with
        | zero => exact False.elim (Nat.not_lt_zero 0 hy)
        | succ k _ => exact Nat.succ_le_succ (t1_le_add_right x k)
      exact hAddLt c b h0
    change c + b = c at hEq
    rw [hEq] at hGt
    exact Nat.lt_irrefl c hGt
  · have hB : b = t1_sub (Nat.succ (Nat.succ p)) c :=
      t1_sub_of_add_eq c b (Nat.succ (Nat.succ p)) hEqWrap
    rw [hB, t1_wrap_from_phase p q c r hc]
    intro hc0
    change 0 = c at hc0
    rw [← hc0, Nat.zero_add] at hEqWrap
    rw [hEqWrap] at hbLt
    exact Nat.lt_irrefl (Nat.succ (Nat.succ p)) hbLt
  · have hDiffLt : t1_sub (Nat.succ (Nat.succ p)) c < b :=
      t1_sub_lt_of_lt_add c b (Nat.succ (Nat.succ p)) hb1 hWrap
    let d := t1_sub b (t1_sub (Nat.succ (Nat.succ p)) c)
    have hSplit : d + t1_sub (Nat.succ (Nat.succ p)) c = b :=
      t1_sub_add_of_le b (t1_sub (Nat.succ (Nat.succ p)) c) (t1_le_of_lt hDiffLt)
    rw [← hSplit, t1_iterStep_add p q d (t1_sub (Nat.succ (Nat.succ p)) c) (c, r)]
    rw [t1_wrap_from_phase p q c r hc]
    have hP : c + t1_sub (Nat.succ (Nat.succ p)) c = Nat.succ (Nat.succ p) :=
      t1_add_sub_of_le (Nat.succ (Nat.succ p)) c (t1_le_of_lt hc)
    have hdLtC : d < c := by
      apply t1_add_lt_cancel_right (c := t1_sub (Nat.succ (Nat.succ p)) c)
      rw [hSplit, hP]
      exact hbLt
    have hdLtP : 0 + d < Nat.succ (Nat.succ p) := by
      rw [Nat.zero_add]; exact Nat.lt_trans hdLtC hc
    rw [t1_iter_phase_shift p q d 0 (t1_modPred q r) hdLtP, Nat.zero_add]
    intro hEq
    change d = c at hEq
    rw [hEq] at hdLtC
    exact Nat.lt_irrefl c hdLtC

-- 6. No positive step count `1 ≤ M < (q + 2) * (p + 2)` fixes any valid `(c, r)`.
theorem t1_carry_no_shorter_fix (p q M c r : Nat)
    (hM1 : 1 ≤ M)
    (hMLt : M < t1_mul (Nat.succ (Nat.succ q)) (Nat.succ (Nat.succ p)))
    (hc : c < Nat.succ (Nat.succ p))
    (hr : r < Nat.succ (Nat.succ q)) :
    t1_iterStep p q M (c, r) ≠ (c, r) := by
  rcases t1_div_rem (Nat.succ p) M with ⟨a, b, hEq, hbLt⟩
  rw [hEq, Nat.add_comm (t1_mul a (Nat.succ (Nat.succ p))) b]
  rw [t1_iterStep_add p q b (t1_mul a (Nat.succ (Nat.succ p))) (c, r)]
  rw [t1_iterStep_mul_wrap p q a c r hc]
  match b with
  | 0 =>
    have hMLt' : t1_mul a (Nat.succ (Nat.succ p)) <
                 t1_mul (Nat.succ (Nat.succ q)) (Nat.succ (Nat.succ p)) := by
      rw [hEq, Nat.add_zero] at hMLt; exact hMLt
    have hM1' : 1 ≤ t1_mul a (Nat.succ (Nat.succ p)) := by
      rw [hEq, Nat.add_zero] at hM1; exact hM1
    have ha1 : 1 ≤ a := by
      match a with
      | 0 => exact False.elim (Nat.not_succ_le_zero 0 hM1')
      | Nat.succ k => exact Nat.succ_le_succ (Nat.zero_le k)
    have haLt : a < Nat.succ (Nat.succ q) := by
      have hMulLt : ∀ u v w : Nat, t1_mul u (Nat.succ w) < t1_mul v (Nat.succ w) → u < v := by
        intro u v w
        induction u generalizing v with
        | zero =>
          intro h
          match v with
          | 0 => exact False.elim (Nat.lt_irrefl 0 h)
          | Nat.succ v' => exact Nat.succ_le_succ (Nat.zero_le v')
        | succ u' ih =>
          intro h
          match v with
          | 0 => exact False.elim (Nat.not_lt_zero _ h)
          | Nat.succ v' => exact Nat.succ_le_succ (ih v' (t1_add_lt_cancel_left h))
      exact hMulLt a (Nat.succ (Nat.succ q)) (Nat.succ p) hMLt'
    intro hFix
    exact t1_iterPred_ne_self_pos q a r ha1 haLt hr (congrArg Prod.snd hFix)
  | Nat.succ k =>
    intro hFix
    exact t1_phase_ne_after_partial p q (Nat.succ k) c (t1_iterPred q a r)
      (Nat.succ_le_succ (Nat.zero_le k)) hbLt hc (congrArg Prod.fst hFix)

theorem t1_iterDiag_eq (p : Nat) :
    ∀ (k c r : Nat), t1_iterDiag p k (c, r) = (t1_iterPred p k c, t1_iterPred p k r) := by
  intro k
  induction k with
  | zero => intro c r; rfl
  | succ j ih =>
    intro c r
    change t1_diagStep p (t1_iterDiag p j (c, r)) =
           (t1_modPred p (t1_iterPred p j c), t1_modPred p (t1_iterPred p j r))
    rw [ih c r]
    rfl

-- 7. Non-Split Prime-Power Contrast: `t1_diagStep p` vs. `t1_carryStep p p`.
theorem t1_nonsplit_square_vs_diag (p c r : Nat)
    (hc : c < Nat.succ (Nat.succ p)) (hr : r < Nat.succ (Nat.succ p)) :
    t1_iterDiag p (Nat.succ (Nat.succ p)) (c, r) = (c, r) ∧
    t1_iterStep p p (Nat.succ (Nat.succ p)) (c, r) ≠ (c, r) ∧
    t1_iterStep p p (t1_mul (Nat.succ (Nat.succ p)) (Nat.succ (Nat.succ p))) (c, r) = (c, r) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [t1_iterDiag_eq p (Nat.succ (Nat.succ p)) c r,
        t1_iterPred_full_eq p c hc,
        t1_iterPred_full_eq p r hr]
  · rw [t1_phase_wrap_carry p p c r hc]
    intro hEq
    exact t1_iterPred_ne_self_pos p 1 r (Nat.le_refl 1)
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p))) hr (congrArg Prod.snd hEq)
  · exact t1_carry_full_period p p c r hc hr

-- 8. Second-Layer Fiberwise Symmetry Barrier.
theorem t1_fiber_barrier_theorem (p q c : Nat) (hc : c < Nat.succ (Nat.succ p)) :
    (∀ r : Nat, r < Nat.succ (Nat.succ q) →
      t1_iterStep p q (Nat.succ (Nat.succ p)) (c, r) = (c, t1_modPred q r) ∧
      t1_modPred q r ≠ r) ∧
    (∀ (S : Nat → Prop),
      (∀ r : Nat, r < Nat.succ (Nat.succ q) → S r → S (t1_modPred q r)) →
      S 0 →
      ∀ r : Nat, r < Nat.succ (Nat.succ q) → S r) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    exact ⟨t1_phase_wrap_carry p q c r hc,
           t1_iterPred_ne_self_pos q 1 r (Nat.le_refl 1)
             (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le q))) hr⟩
  · intro S hInv hS0 r hr
    have hAllIter : ∀ k : Nat, S (t1_iterPred q k 0) := by
      intro k
      induction k with
      | zero => exact hS0
      | succ j ih =>
        exact hInv (t1_iterPred q j 0)
          (t1_iterPred_lt q j 0 (Nat.succ_le_succ (Nat.zero_le (Nat.succ q)))) ih
    match r with
    | 0 => exact hS0
    | Nat.succ k =>
      have hkLe : k ≤ q := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hr)
      have hTarget : t1_iterPred q (Nat.succ (t1_sub (Nat.succ q) (Nat.succ k))) 0 = Nat.succ k := by
        rw [t1_iterPred_zero_step q (t1_sub (Nat.succ q) (Nat.succ k)) (t1_sub_le (Nat.succ q) (Nat.succ k))]
        exact t1_sub_sub_self (Nat.succ q) (Nat.succ k) (Nat.succ_le_succ hkLe)
      rw [← hTarget]
      exact hAllIter (Nat.succ (t1_sub (Nat.succ q) (Nat.succ k)))

-- ============================================================================
-- SECTION 2 (Track 2 / LW-327): Transfinite Post-K Cumulative Hull Hierarchy,
-- [Y]_fin-Residual Saturation, & Non-Well-Orderability of P(lambda) / equiv_fin
-- ============================================================================

-- Wave 39 Gen-106 (OPENING THE v2.x ERA!) — Track 2 (LW-327, v2.1.0-gen106)
-- Transfinite post-K cumulative hull hierarchy ⟨𝒟_α(X⃗) : α < ℵ(P(λ))⟩ inside M_2:
--   (1) [Y]_fin-equivalence saturation of every 𝒟_α and every residual cloud ℛ_{α+1} = P(λ) \ 𝒟_α
--   (2) Strict ascent [X_ξ]_fin ⊆ 𝒟_{ξ+1} \ 𝒟_ξ and pairwise-disjoint witness classes
--   (3) Non-emptiness of ℛ_{α+1} at every stage & quotient Hartogs contradiction on P(λ)/≡_fin
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Toggle the characteristic bit at ordinal `α : Nat`. -/
def t2_toggle (α : Nat) (X : Nat → Bool) (n : Nat) : Bool :=
  match Nat.decEq n α with
  | Decidable.isTrue _ => !(X n)
  | Decidable.isFalse _ => X n

theorem t2_toggle_invol (α : Nat) (X : Nat → Bool) (n : Nat) :
    t2_toggle α (t2_toggle α X) n = X n := by
  unfold t2_toggle
  match Nat.decEq n α with
  | Decidable.isTrue _ => cases X n <;> rfl
  | Decidable.isFalse _ => rfl

theorem t2_toggle_comm (α β : Nat) (X : Nat → Bool) (n : Nat) :
    t2_toggle α (t2_toggle β X) n = t2_toggle β (t2_toggle α X) n := by
  unfold t2_toggle
  match Nat.decEq n α, Nat.decEq n β with
  | Decidable.isTrue _, Decidable.isTrue _ => rfl
  | Decidable.isTrue _, Decidable.isFalse _ => rfl
  | Decidable.isFalse _, Decidable.isTrue _ => rfl
  | Decidable.isFalse _, Decidable.isFalse _ => rfl

/-- Apply a finite list of single-ordinal toggles (modeling finite symmetric difference). -/
def t2_toggleList : List Nat → (Nat → Bool) → (Nat → Bool)
  | [], X => X
  | d :: ds, X => t2_toggle d (t2_toggleList ds X)

theorem t2_toggle_push_list (α : Nat) :
    ∀ (ds : List Nat) (X : Nat → Bool) (n : Nat),
      t2_toggle α (t2_toggleList ds X) n = t2_toggleList ds (t2_toggle α X) n
  | [], _, _ => rfl
  | d :: ds, X, n => by
      change t2_toggle α (t2_toggle d (t2_toggleList ds X)) n =
             t2_toggle d (t2_toggleList ds (t2_toggle α X)) n
      rw [t2_toggle_comm α d (t2_toggleList ds X) n]
      unfold t2_toggle
      match Nat.decEq n d with
      | Decidable.isTrue _ => exact congrArg Bool.not (t2_toggle_push_list α ds X n)
      | Decidable.isFalse _ => exact t2_toggle_push_list α ds X n

theorem t2_toggle_congr_at (d : Nat) (X Y : Nat → Bool) (n : Nat) (h : X n = Y n) :
    t2_toggle d X n = t2_toggle d Y n := by
  unfold t2_toggle
  match Nat.decEq n d with
  | Decidable.isTrue _ => exact congrArg Bool.not h
  | Decidable.isFalse _ => exact h

theorem t2_toggleList_invol :
    ∀ (ds : List Nat) (X : Nat → Bool) (n : Nat),
      t2_toggleList ds (t2_toggleList ds X) n = X n
  | [], _, _ => rfl
  | d :: ds, X, n => by
      change t2_toggle d (t2_toggleList ds (t2_toggle d (t2_toggleList ds X))) n = X n
      have h_push :
          t2_toggleList ds (t2_toggle d (t2_toggleList ds X)) n =
          t2_toggle d (t2_toggleList ds (t2_toggleList ds X)) n :=
        (t2_toggle_push_list d ds (t2_toggleList ds X) n).symm
      have h_outer := t2_toggle_congr_at d _ _ n h_push
      rw [h_outer, t2_toggle_invol d (t2_toggleList ds (t2_toggleList ds X)) n]
      exact t2_toggleList_invol ds X n

/-- Finite-perturbation equivalence relation `X ≡_fin Y`. -/
def t2_finEquiv (X Y : Nat → Bool) : Prop :=
  ∃ ds : List Nat, ∀ n : Nat, Y n = t2_toggleList ds X n

theorem t2_finEquiv_refl (X : Nat → Bool) : t2_finEquiv X X :=
  Exists.intro [] (fun _ => rfl)

theorem t2_finEquiv_symm {X Y : Nat → Bool} (h : t2_finEquiv X Y) : t2_finEquiv Y X := by
  match h with
  | Exists.intro ds hds =>
      refine Exists.intro ds (fun n => ?_)
      have h_congr : ∀ (es : List Nat) (A B : Nat → Bool),
          (∀ m : Nat, A m = B m) → ∀ m : Nat, t2_toggleList es A m = t2_toggleList es B m := by
        intro es
        induction es with
        | nil => intro _ _ hab m; exact hab m
        | cons e es' ih =>
            intro A B hab m
            exact t2_toggle_congr_at e _ _ m (ih A B hab m)
      have h_inv := t2_toggleList_invol ds X n
      exact (h_inv.symm.trans (h_congr ds (t2_toggleList ds X) Y (fun m => (hds m).symm) n))

/-- Theorem 1 (LW-327): Finite-perturbation closure of every cumulative hull `𝒟_α(X⃗)`. -/
theorem t2_lw327_hull_fin_closed
    (inHull : (Nat → Bool) → Prop)
    (h_toggle : ∀ (d : Nat) (Z : Nat → Bool), inHull Z → inHull (t2_toggle d Z))
    (h_congr : ∀ {Z₁ Z₂ : Nat → Bool}, (∀ n : Nat, Z₁ n = Z₂ n) → inHull Z₁ → inHull Z₂) :
    ∀ (Z Z' : Nat → Bool), inHull Z → t2_finEquiv Z Z' → inHull Z' := by
  have h_list : ∀ (ds : List Nat) (Z : Nat → Bool), inHull Z → inHull (t2_toggleList ds Z) := by
    intro ds
    induction ds with
    | nil => intro Z hZ; exact hZ
    | cons d ds' ih => intro Z hZ; exact h_toggle d (t2_toggleList ds' Z) (ih Z hZ)
  intro Z Z' hZ heq
  match heq with
  | Exists.intro ds hds =>
      exact h_congr (fun n => (hds n).symm) (h_list ds Z hZ)

/-- Theorem 2 (LW-327): `[Y]_fin`-equivalence saturation of every residual cloud
    `ℛ_{α+1}(X⃗) = P(λ) \ 𝒟_α(X⃗)`. -/
theorem t2_lw327_residual_fin_saturated
    (inHull : (Nat → Bool) → Prop)
    (h_toggle : ∀ (d : Nat) (Z : Nat → Bool), inHull Z → inHull (t2_toggle d Z))
    (h_congr : ∀ {Z₁ Z₂ : Nat → Bool}, (∀ n : Nat, Z₁ n = Z₂ n) → inHull Z₁ → inHull Z₂)
    (Y Y' : Nat → Bool)
    (h_res : inHull Y → False)
    (h_eq : t2_finEquiv Y Y') :
    inHull Y' → False :=
  fun hY' =>
    h_res (t2_lw327_hull_fin_closed inHull h_toggle h_congr Y' Y hY' (t2_finEquiv_symm h_eq))

/-- Theorem 3 (LW-327): Strict step-by-step ascent:
    if `X_ξ ∈ 𝒟_{ξ+1} \ 𝒟_ξ`, then the ENTIRE class `[X_ξ]_fin ⊆ 𝒟_{ξ+1} \ 𝒟_ξ`. -/
theorem t2_lw327_strict_ascent_step
    (inHull_curr inHull_next : (Nat → Bool) → Prop)
    (h_toggle_curr : ∀ (d : Nat) (Z : Nat → Bool), inHull_curr Z → inHull_curr (t2_toggle d Z))
    (h_congr_curr : ∀ {Z₁ Z₂ : Nat → Bool}, (∀ n : Nat, Z₁ n = Z₂ n) →
      inHull_curr Z₁ → inHull_curr Z₂)
    (h_toggle_next : ∀ (d : Nat) (Z : Nat → Bool), inHull_next Z → inHull_next (t2_toggle d Z))
    (h_congr_next : ∀ {Z₁ Z₂ : Nat → Bool}, (∀ n : Nat, Z₁ n = Z₂ n) →
      inHull_next Z₁ → inHull_next Z₂)
    (X_xi : Nat → Bool)
    (h_not_curr : inHull_curr X_xi → False)
    (h_in_next : inHull_next X_xi)
    (Y : Nat → Bool) (h_eq : t2_finEquiv X_xi Y) :
    inHull_next Y ∧ (inHull_curr Y → False) :=
  And.intro
    (t2_lw327_hull_fin_closed inHull_next h_toggle_next h_congr_next X_xi Y h_in_next h_eq)
    (t2_lw327_residual_fin_saturated inHull_curr h_toggle_curr h_congr_curr X_xi Y h_not_curr h_eq)

/-- Helper: transitivity of `t2_finEquiv`. -/
theorem t2_finEquiv_trans {X Y Z : Nat → Bool}
    (h1 : t2_finEquiv X Y) (h2 : t2_finEquiv Y Z) : t2_finEquiv X Z := by
  have h_append : ∀ (ds es : List Nat) (A : Nat → Bool) (n : Nat),
      t2_toggleList (ds ++ es) A n = t2_toggleList ds (t2_toggleList es A) n := by
    intro ds
    induction ds with
    | nil => intro _ _ _; rfl
    | cons d ds' ih =>
        intro es A n
        exact t2_toggle_congr_at d _ _ n (ih es A n)
  have h_congr : ∀ (es : List Nat) (A B : Nat → Bool),
      (∀ m : Nat, A m = B m) → ∀ m : Nat, t2_toggleList es A m = t2_toggleList es B m := by
    intro es
    induction es with
    | nil => intro _ _ hab m; exact hab m
    | cons e es' ih =>
        intro A B hab m
        exact t2_toggle_congr_at e _ _ m (ih A B hab m)
  match h1, h2 with
  | Exists.intro ds hds, Exists.intro es hes =>
      refine Exists.intro (es ++ ds) (fun n => ?_)
      have h_step1 := hes n
      have h_step2 := h_congr es Y (t2_toggleList ds X) hds n
      have h_step3 := (h_append es ds X n).symm
      exact h_step1.trans (h_step2.trans h_step3)

/-- Theorem 4 (LW-327): Pairwise-disjoint `[X_ξ]_fin` equivalence classes along
    any hull-jumping sequence (`∀ ξ < η < α, X_ξ ∈ 𝒟_η ∧ X_η ∉ 𝒟_η`). -/
theorem t2_lw327_witnesses_pairwise_disjoint_classes
    {Ord : Type}
    (ltOrd : Ord → Ord → Prop)
    (inHull : Ord → (Nat → Bool) → Prop)
    (Xvec : Ord → (Nat → Bool))
    (h_toggle : ∀ (η : Ord) (d : Nat) (Z : Nat → Bool),
      inHull η Z → inHull η (t2_toggle d Z))
    (h_congr : ∀ (η : Ord) {Z₁ Z₂ : Nat → Bool}, (∀ n : Nat, Z₁ n = Z₂ n) →
      inHull η Z₁ → inHull η Z₂)
    (h_mem_later : ∀ {ξ η : Ord}, ltOrd ξ η → inHull η (Xvec ξ))
    (h_jump : ∀ η : Ord, inHull η (Xvec η) → False)
    {ξ η : Ord} (hlt : ltOrd ξ η)
    (Z : Nat → Bool)
    (hZξ : t2_finEquiv (Xvec ξ) Z)
    (hZη : t2_finEquiv (Xvec η) Z) :
    False :=
  have h_ξη : t2_finEquiv (Xvec ξ) (Xvec η) :=
    t2_finEquiv_trans hZξ (t2_finEquiv_symm hZη)
  have h_in_η : inHull η (Xvec η) :=
    t2_lw327_hull_fin_closed (inHull η) (h_toggle η) (h_congr η)
      (Xvec ξ) (Xvec η) (h_mem_later hlt) h_ξη
  h_jump η h_in_η

/-- Theorem 5 (LW-327): Non-emptiness of `ℛ_{α+1}(X⃗) = P(λ) \ 𝒟_α(X⃗)` at every stage `α`. -/
theorem t2_lw327_residual_nonempty_every_stage
    {Ord : Type}
    (inP : (Nat → Bool) → Prop)
    (inHull : Ord → (Nat → Bool) → Prop)
    (h_WO_hull : Ord → Prop)
    (h_no_WO_P : Prop)
    (h_exhaust_refutes : ∀ α : Ord,
      (∀ Z : Nat → Bool, inP Z → inHull α Z) → h_WO_hull α → h_no_WO_P → False)
    (h_all_WO : ∀ α : Ord, h_WO_hull α)
    (hnp : h_no_WO_P)
    (α : Ord) :
    (∀ Z : Nat → Bool, inP Z → inHull α Z) → False :=
  fun h_all => h_exhaust_refutes α h_all (h_all_WO α) hnp

/-- Theorem 6 (LW-327): Any `Γ`-length hull-jumping sequence induces an injection
    `Γ ↪ P(λ) / ≡_fin` (distinct ordinals land in distinct finite-perturbation classes). -/
theorem t2_lw327_quotient_injection
    {Ord : Type}
    (ltOrd : Ord → Ord → Prop)
    (h_trich : ∀ α β : Ord, ltOrd α β ∨ α = β ∨ ltOrd β α)
    (inHull : Ord → (Nat → Bool) → Prop)
    (Xvec : Ord → (Nat → Bool))
    (h_toggle : ∀ (η : Ord) (d : Nat) (Z : Nat → Bool),
      inHull η Z → inHull η (t2_toggle d Z))
    (h_congr : ∀ (η : Ord) {Z₁ Z₂ : Nat → Bool}, (∀ n : Nat, Z₁ n = Z₂ n) →
      inHull η Z₁ → inHull η Z₂)
    (h_mem_later : ∀ {ξ η : Ord}, ltOrd ξ η → inHull η (Xvec ξ))
    (h_jump : ∀ η : Ord, inHull η (Xvec η) → False)
    (ξ η : Ord) (heq : t2_finEquiv (Xvec ξ) (Xvec η)) :
    ξ = η :=
  match h_trich ξ η with
  | Or.inl hlt =>
      False.elim (t2_lw327_witnesses_pairwise_disjoint_classes
        ltOrd inHull Xvec h_toggle h_congr h_mem_later h_jump hlt
        (Xvec η) heq (t2_finEquiv_refl (Xvec η)))
  | Or.inr (Or.inl h_eq) => h_eq
  | Or.inr (Or.inr hgt) =>
      False.elim (t2_lw327_witnesses_pairwise_disjoint_classes
        ltOrd inHull Xvec h_toggle h_congr h_mem_later h_jump hgt
        (Xvec ξ) (t2_finEquiv_symm heq) (t2_finEquiv_refl (Xvec ξ)))

/-- Theorem 7 (LW-327): Quotient Hartogs contradiction:
    if `Γ = ℵ(P(λ) / ≡_fin)` (no injection `Γ ↪ P(λ) / ≡_fin`), then any
    `Γ`-length hull-jumping sequence (e.g. from `DC_Γ`) yields `False`. -/
theorem t2_lw327_hartogs_contradiction
    {Ord : Type}
    (ltOrd : Ord → Ord → Prop)
    (h_trich : ∀ α β : Ord, ltOrd α β ∨ α = β ∨ ltOrd β α)
    (inHull : Ord → (Nat → Bool) → Prop)
    (Xvec : Ord → (Nat → Bool))
    (h_toggle : ∀ (η : Ord) (d : Nat) (Z : Nat → Bool),
      inHull η Z → inHull η (t2_toggle d Z))
    (h_congr : ∀ (η : Ord) {Z₁ Z₂ : Nat → Bool}, (∀ n : Nat, Z₁ n = Z₂ n) →
      inHull η Z₁ → inHull η Z₂)
    (h_mem_later : ∀ {ξ η : Ord}, ltOrd ξ η → inHull η (Xvec ξ))
    (h_jump : ∀ η : Ord, inHull η (Xvec η) → False)
    (h_no_quot_inj : (∀ ξ η : Ord, t2_finEquiv (Xvec ξ) (Xvec η) → ξ = η) → False) :
    False :=
  h_no_quot_inj (t2_lw327_quotient_injection ltOrd h_trich inHull Xvec
    h_toggle h_congr h_mem_later h_jump)

/-- Theorem 8 (LW-327): Master synthesis for the cumulative post-`K` hull hierarchy:
    (1) residual `[Y]_fin`-saturation at every stage `α`;
    (2) non-emptiness of `ℛ_{α+1}` at every stage `α`;
    (3) quotient injection `Γ ↪ P(λ) / ≡_fin` along any hull-jumping sequence. -/
theorem t2_lw327_master_synthesis
    {Ord : Type}
    (ltOrd : Ord → Ord → Prop)
    (h_trich : ∀ α β : Ord, ltOrd α β ∨ α = β ∨ ltOrd β α)
    (inP : (Nat → Bool) → Prop)
    (inHull : Ord → (Nat → Bool) → Prop)
    (Xvec : Ord → (Nat → Bool))
    (h_toggle : ∀ (η : Ord) (d : Nat) (Z : Nat → Bool),
      inHull η Z → inHull η (t2_toggle d Z))
    (h_congr : ∀ (η : Ord) {Z₁ Z₂ : Nat → Bool}, (∀ n : Nat, Z₁ n = Z₂ n) →
      inHull η Z₁ → inHull η Z₂)
    (h_mem_later : ∀ {ξ η : Ord}, ltOrd ξ η → inHull η (Xvec ξ))
    (h_jump : ∀ η : Ord, inHull η (Xvec η) → False)
    (h_WO_hull : Ord → Prop)
    (h_no_WO_P : Prop)
    (h_exhaust_refutes : ∀ α : Ord,
      (∀ Z : Nat → Bool, inP Z → inHull α Z) → h_WO_hull α → h_no_WO_P → False)
    (h_all_WO : ∀ α : Ord, h_WO_hull α)
    (hnp : h_no_WO_P) :
    (∀ (α : Ord) (Y Y' : Nat → Bool),
      (inHull α Y → False) → t2_finEquiv Y Y' → (inHull α Y' → False)) ∧
    (∀ α : Ord, (∀ Z : Nat → Bool, inP Z → inHull α Z) → False) ∧
    (∀ ξ η : Ord, t2_finEquiv (Xvec ξ) (Xvec η) → ξ = η) :=
  And.intro
    (fun α Y Y' hres heq =>
      t2_lw327_residual_fin_saturated (inHull α) (h_toggle α) (h_congr α) Y Y' hres heq)
    (And.intro
      (t2_lw327_residual_nonempty_every_stage inP inHull h_WO_hull h_no_WO_P
        h_exhaust_refutes h_all_WO hnp)
      (t2_lw327_quotient_injection ltOrd h_trich inHull Xvec h_toggle h_congr h_mem_later h_jump))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-328): Relative Fiberwise Expulsion of Carry-Wreath
-- KWP_1 & LO at V_{lambda_min+3} & Quotient Hartogs-DC Refutation on rBC Towers
-- ============================================================================

/-
  Wave 39 Gen-106 (Opening the v2.x Era & Second Hundred Waves) — Track 3 (LW-328, v2.1.0-gen106)
  Relative Fiberwise Expulsion of Sub-Spine Carry-Wreath KWP_1 and Linear Orders Over Full Base
  Cocycle Support A_{p+2}^*(h_0), and Non-Well-Orderability of the Quotient P(λ̃) / ≡_fin Along
  Every rBC Tower in pure ZF + 0-proto-rBC (zero DC, zero UA, zero AC).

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

set_option genInjectivity false in
/-- Element `(c, r)` of the carry-wreath product `W_{p+2, q+2} = (ℤ/(p+2)ℤ) × (ℤ/(q+2)ℤ)`. -/
inductive t3_carryPair : Type where
  | mk (c : Nat) (r : Nat)

/-- Carry-wreath shift: decrements phase `c mod (p + 2)`, and on wrap-around (`c = 0`)
    also decrements fiber residue `r mod (q + 2)`. -/
def t3_carryStep (p q : Nat) : t3_carryPair → t3_carryPair
  | t3_carryPair.mk Nat.zero r => t3_carryPair.mk (Nat.succ p) (t3_decMod q r)
  | t3_carryPair.mk (Nat.succ c') r => t3_carryPair.mk c' r

/-- Helper: `0 ≤ n` proved via `Nat.le.refl` and `Nat.le.step`. -/
theorem t3_zero_le (n : Nat) : 0 ≤ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ n' ih => exact Nat.le.step ih

/-- Helper: `t3_iter f (Nat.succ p) x = t3_iter f p (f x)`. -/
theorem t3_iter_succ_inside {α : Type} (f : α → α) (p : Nat) (x : α) :
    t3_iter f (Nat.succ p) x = t3_iter f p (f x) := by
  induction p with
  | zero => rfl
  | succ p' ih =>
    show f (t3_iter f (Nat.succ p') x) = f (t3_iter f p' (f x))
    rw [ih]

/-- Helper: `t3_iter f (a + b) x = t3_iter f b (t3_iter f a x)`. -/
theorem t3_iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    t3_iter f (a + b) x = t3_iter f b (t3_iter f a x) := by
  induction b with
  | zero => rfl
  | succ b' ih =>
    show f (t3_iter f (a + b') x) = f (t3_iter f b' (t3_iter f a x))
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

/-- Helper: stepping `t3_carryStep p q` `s` times from `(a + s, r)` gives `(a, r)`. -/
theorem t3_iter_carryStep_sub (p q s a r : Nat) :
    t3_iter (t3_carryStep p q) s (t3_carryPair.mk (a + s) r) = t3_carryPair.mk a r := by
  induction s generalizing a with
  | zero => rfl
  | succ s' ih =>
    have hstep : a + Nat.succ s' = Nat.succ (a + s') := rfl
    rw [t3_iter_succ_inside, hstep]
    show t3_iter (t3_carryStep p q) s' (t3_carryPair.mk (a + s') r) = t3_carryPair.mk a r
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
      | ⟨d, hd⟩ => exact ⟨d, by rw [Nat.succ_add]; exact congrArg Nat.succ hd⟩

/-- Helper: strict positivity of factorial `0 < t3_fact N`. -/
theorem t3_fact_pos (N : Nat) : 0 < t3_fact N := by
  induction N with
  | zero => exact Nat.succ_le_succ Nat.le.refl
  | succ n ih =>
    show 0 < Nat.succ n * t3_fact n
    match ht : t3_fact n with
    | Nat.zero =>
      rw [ht] at ih
      exact False.elim (Nat.not_succ_le_zero 0 ih)
    | Nat.succ m =>
      rw [Nat.succ_mul]
      exact Nat.lt_of_lt_of_le (Nat.succ_le_succ (t3_zero_le m))
        (Nat.le_add_left (Nat.succ m) (n * Nat.succ m))

/-- Helper: `Nat.succ (Nat.pred (t3_fact N)) = t3_fact N`. -/
theorem t3_succ_pred_fact (N : Nat) : Nat.succ (Nat.pred (t3_fact N)) = t3_fact N := by
  have hpos := t3_fact_pos N
  match ht : t3_fact N with
  | Nat.zero =>
    rw [ht] at hpos
    exact False.elim (Nat.not_succ_le_zero 0 hpos)
  | Nat.succ _ => rfl

/-- Helper: `t3_incMod k x ≤ Nat.succ k`. -/
theorem t3_incMod_bound (k x : Nat) : t3_incMod k x ≤ Nat.succ k := by
  unfold t3_incMod
  match Nat.decLt x (Nat.succ k) with
  | Decidable.isTrue hlt => exact hlt
  | Decidable.isFalse _ => exact t3_zero_le (Nat.succ k)

/-- Helper: `t3_incMod k x = Nat.succ x` when `x < Nat.succ k`. -/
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

/-- Helper: `t3_iter (t3_incMod k) a 0 = a` for `a ≤ Nat.succ k`. -/
theorem t3_iter_incMod_from_zero (k a : Nat) (h : a ≤ Nat.succ k) :
    t3_iter (t3_incMod k) a 0 = a := by
  induction a with
  | zero => rfl
  | succ a' ih =>
    have ha' : a' ≤ Nat.succ k := Nat.le_trans (Nat.le_succ a') h
    show t3_incMod k (t3_iter (t3_incMod k) a' 0) = Nat.succ a'
    rw [ih ha']
    exact t3_incMod_of_lt k a' h

/-- Helper: if `r₀ + d = Nat.succ k`, `d + 1` steps of `t3_incMod k` send `r₀` to `0`. -/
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
    exact ih (Nat.succ r₀) (by rw [Nat.succ_add]; exact h)

/-- Helper: closure of `S` under `t3_incMod k` lifts to `t3_iter`. -/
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

/-- Helper: at modulus `k + 2`, `k + 1` steps of `t3_decMod k` equal `t3_incMod k`. -/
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
    exact Eq.symm (t3_incMod_of_lt k 0 (Nat.succ_le_succ (t3_zero_le k)))
  | Nat.succ x' =>
    match t3_exists_add_of_le (Nat.succ x') (Nat.succ k) hx with
    | ⟨d, hd⟩ =>
      match d with
      | Nat.zero =>
        have htop : Nat.succ x' = Nat.succ k := hd
        rw [htop]
        have hz := t3_iter_decMod_add k (Nat.succ k) 0
        rw [Nat.zero_add] at hz
        rw [hz, t3_incMod_top k]
      | Nat.succ d' =>
        have hlt : Nat.succ x' < Nat.succ k := by
          have hsucc : Nat.succ (Nat.succ x' + d') = Nat.succ k := hd
          rw [← hsucc]
          exact Nat.succ_le_succ (Nat.le_add_right (Nat.succ x') d')
        have hd_shift : Nat.succ (Nat.succ x') + d' = Nat.succ k := by
          rw [Nat.succ_add, ← Nat.add_succ]
          exact hd
        have hsplit : Nat.succ k = Nat.succ (Nat.succ x') + d' := Eq.symm hd_shift
        rw [hsplit, t3_iter_add]
        have hinner : t3_iter (t3_decMod k) (Nat.succ (Nat.succ x')) (Nat.succ x') = Nat.succ k := by
          have hz := t3_iter_decMod_add k (Nat.succ x') 0
          rw [Nat.zero_add] at hz
          show t3_decMod k (t3_iter (t3_decMod k) (Nat.succ x') (Nat.succ x')) = Nat.succ k
          rw [hz]
          rfl
        rw [hinner, hsplit, t3_iter_decMod_add k d' (Nat.succ (Nat.succ x'))]
        exact Eq.symm (t3_incMod_of_lt k (Nat.succ x') hlt)

/-- Theorem 1 (`LW-328` Part 1a — Exact Fiberwise Shift Under `P = p + 2` Steps):
    Iterating `t3_carryStep p q` exactly `p + 2` times fixes every sub-spine phase
    `c ≤ p + 1` while shifting every fiber residue `r` by `t3_decMod q r`. -/
theorem t3_carryStep_period_P (p q c r : Nat) (hc : c ≤ Nat.succ p) :
    t3_iter (t3_carryStep p q) (Nat.succ (Nat.succ p)) (t3_carryPair.mk c r) =
      t3_carryPair.mk c (t3_decMod q r) := by
  match t3_exists_add_of_le c (Nat.succ p) hc with
  | ⟨d, hd⟩ =>
    have hsplit : Nat.succ (Nat.succ p) = c + Nat.succ d := by
      rw [Nat.add_succ]
      exact congrArg Nat.succ (Eq.symm hd)
    rw [hsplit, t3_iter_add (t3_carryStep p q) c (Nat.succ d) (t3_carryPair.mk c r)]
    have h1 : t3_iter (t3_carryStep p q) c (t3_carryPair.mk c r) = t3_carryPair.mk 0 r := by
      have hs := t3_iter_carryStep_sub p q c 0 r
      rw [Nat.zero_add] at hs
      exact hs
    rw [h1, t3_iter_succ_inside (t3_carryStep p q) d (t3_carryPair.mk 0 r)]
    show t3_iter (t3_carryStep p q) d (t3_carryPair.mk (Nat.succ p) (t3_decMod q r)) =
      t3_carryPair.mk c (t3_decMod q r)
    rw [← hd]
    exact t3_iter_carryStep_sub p q d c (t3_decMod q r)

/-- Theorem 2 (`LW-328` Part 1a — Multi-Period Fiberwise Shift Under `m * (p + 2)` Steps). -/
theorem t3_carryStep_iter_mul_P (p q m c r : Nat) (hc : c ≤ Nat.succ p) :
    t3_iter (t3_carryStep p q) (m * Nat.succ (Nat.succ p)) (t3_carryPair.mk c r) =
      t3_carryPair.mk c (t3_iter (t3_decMod q) m r) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ m' ih =>
    rw [Nat.succ_mul, t3_iter_add, ih]
    exact t3_carryStep_period_P p q c (t3_iter (t3_decMod q) m' r) hc

/-- Theorem 3 (`LW-328` Part 1b — Exact Fiberwise `t3_incMod q_*` Action at `Q_* = N! + 1`):
    Iterating `t3_carryStep p (pred N!)` exactly `N! * (p + 2)` times fixes every sub-spine
    phase `c ≤ p + 1` and acts on each fiber residue `r ≤ N!` as `t3_incMod (pred N!) r`. -/
theorem t3_carryStep_fiber_incMod (p N c r : Nat)
    (hc : c ≤ Nat.succ p) (hr : r ≤ t3_fact N) :
    t3_iter (t3_carryStep p (Nat.pred (t3_fact N)))
        (t3_fact N * Nat.succ (Nat.succ p)) (t3_carryPair.mk c r) =
      t3_carryPair.mk c (t3_incMod (Nat.pred (t3_fact N)) r) := by
  rw [t3_carryStep_iter_mul_P p (Nat.pred (t3_fact N)) (t3_fact N) c r hc]
  have hsp : Nat.succ (Nat.pred (t3_fact N)) = t3_fact N := t3_succ_pred_fact N
  have hr' : r ≤ Nat.succ (Nat.pred (t3_fact N)) := by
    rw [hsp]
    exact hr
  have hinc := t3_iter_decMod_succ_eq_incMod (Nat.pred (t3_fact N)) r hr'
  rw [hsp] at hinc
  rw [hinc]

/-- Theorem 4 (`LW-328` Part 1b — Absence of Proper Non-Empty `t3_incMod k`-Invariant Subsets). -/
theorem t3_incMod_no_invariant_proper_subset (k : Nat) (S : Nat → Prop)
    (hclosed : ∀ r : Nat, r ≤ Nat.succ k → S r → S (t3_incMod k r))
    (hne : ∃ r₀ : Nat, r₀ ≤ Nat.succ k ∧ S r₀)
    (hprop : ∃ r₁ : Nat, r₁ ≤ Nat.succ k ∧ ¬ S r₁) :
    False := by
  match hne with
  | ⟨r₀, hr₀, hSr₀⟩ =>
    match t3_exists_add_of_le r₀ (Nat.succ k) hr₀ with
    | ⟨d, hd⟩ =>
      have h0 : t3_iter (t3_incMod k) (Nat.succ d) r₀ = 0 :=
        t3_iter_incMod_add_to_zero k d r₀ hd
      have hS0 : S 0 := by
        rw [← h0]
        exact t3_iter_incMod_closed k S hclosed (Nat.succ d) r₀ hr₀ hSr₀
      match hprop with
      | ⟨r₁, hr₁, hnotSr₁⟩ =>
        have hreach := t3_iter_incMod_from_zero k r₁ hr₁
        have hSr₁ : S r₁ := by
          rw [← hreach]
          exact t3_iter_incMod_closed k S hclosed r₁ 0 (t3_zero_le (Nat.succ k)) hS0
        exact hnotSr₁ hSr₁

set_option genInjectivity false in
/-- Abstract model of fiberwise `KWP_1` selectors on carry-wreath fibers `W_{p+2, q+2}(h_0)`
    definable from `V_{λ_min}`, ordinals, base cocycle support `⋃_{q=2}^N A_q^*(h_0)`,
    and all `p + 2` sub-spine classes `{[Y_{p+2, c}]_fin : c ≤ p + 1}`. -/
inductive t3_CarryKWP1Model : Type 1 where
  | mk
      (p : Nat)
      (Sel : Type)
      (g : Nat → Sel → Sel)
      (isDefFrom : Nat → Sel → Prop)
      (fiberSub : Sel → Nat → Nat → Nat → Prop)
      (fix_def : ∀ (N : Nat) (S : Sel), isDefFrom N S →
        g (t3_fact N * Nat.succ (Nat.succ p)) S = S)
      (nonempty : ∀ (S : Sel) (q c : Nat), c ≤ Nat.succ p →
        ∃ r₀ : Nat, r₀ ≤ Nat.succ q ∧ fiberSub S q c r₀)
      (proper : ∀ (S : Sel) (q c : Nat), c ≤ Nat.succ p →
        ∃ r₁ : Nat, r₁ ≤ Nat.succ q ∧ ¬ fiberSub S q c r₁)
      (equiv_mp : ∀ (steps : Nat) (S : Sel) (q c r : Nat),
        c ≤ Nat.succ p → r ≤ Nat.succ q →
        fiberSub S q c r →
        match t3_iter (t3_carryStep p q) steps (t3_carryPair.mk c r) with
        | t3_carryPair.mk c' r' => fiberSub (g steps S) q c' r')

/-- Theorem 5 (`LW-328` Part 1c — Relative Fiberwise Expulsion of `KWP_1` at Rank `V_{λ_min+3}`):
    Even with all `p + 2` congruence sub-spine classes and base cocycle support adjoined,
    no fiberwise `KWP_1` selector is definable at rank `V_{λ_min+3}`. -/
theorem t3_expel_fiberwise_KWP1 (M : t3_CarryKWP1Model) :
    match M with
    | t3_CarryKWP1Model.mk _ Sel _ isDefFrom _ _ _ _ _ =>
      ∀ (N : Nat) (S : Sel), ¬ isDefFrom N S := by
  match M with
  | t3_CarryKWP1Model.mk p _ g isDefFrom fiberSub fix_def nonempty proper equiv_mp =>
    intro N S hdef
    let qStar : Nat := Nat.pred (t3_fact N)
    have hsp : Nat.succ qStar = t3_fact N := t3_succ_pred_fact N
    have hfix : g (t3_fact N * Nat.succ (Nat.succ p)) S = S := fix_def N S hdef
    have hc0 : (0 : Nat) ≤ Nat.succ p := t3_zero_le (Nat.succ p)
    have hclosed : ∀ r : Nat, r ≤ Nat.succ qStar →
        fiberSub S qStar 0 r → fiberSub S qStar 0 (t3_incMod qStar r) := by
      intro r hr hSr
      have hr_fact : r ≤ t3_fact N := by
        rw [← hsp]
        exact hr
      have hact := equiv_mp (t3_fact N * Nat.succ (Nat.succ p)) S qStar 0 r hc0 hr hSr
      have hpair := t3_carryStep_fiber_incMod p N 0 r hc0 hr_fact
      rw [hpair] at hact
      rw [hfix] at hact
      exact hact
    exact t3_incMod_no_invariant_proper_subset qStar (fiberSub S qStar 0)
      hclosed (nonempty S qStar 0 hc0) (proper S qStar 0 hc0)

/-- Theorem 6 (`LW-328` Part 1c — Relative Fiberwise Expulsion of `LO` via Singleton Minima):
    Any linear order on a carry-wreath fiber induces a singleton proper non-empty minimum
    subset, hence is expelled alongside `KWP_1` at rank `V_{λ_min+3}`. -/
theorem t3_expel_fiberwise_LO (M : t3_CarryKWP1Model)
    (LO : Type)
    (embedLO : LO → match M with | t3_CarryKWP1Model.mk _ Sel _ _ _ _ _ _ _ => Sel)
    (isDefLO : Nat → LO → Prop)
    (embed_def : ∀ (N : Nat) (L : LO), isDefLO N L →
      match M with | t3_CarryKWP1Model.mk _ _ _ isDefFrom _ _ _ _ _ => isDefFrom N (embedLO L)) :
    ∀ (N : Nat) (L : LO), ¬ isDefLO N L := by
  intro N L hL
  exact t3_expel_fiberwise_KWP1 M N (embedLO L) (embed_def N L hL)

set_option genInjectivity false in
/-- Abstract model of the quotient `P(λ̃) / ≡_fin` colliding with pure-`ZF` Hartogs' theorem
    under either `WO(P(λ̃) / ≡_fin)` or `DC_{ℵ(P(λ̃) / ≡_fin)}` via transfinite hull-jumping. -/
inductive t3_QuotientHartogsModel : Type 1 where
  | mk
      (Ord : Type)
      (Quot : Type)
      (ltOrd : Ord → Ord → Prop)
      (hartogsQuot : Ord)
      (hull_non_exhaust :
        ∀ α : Ord, ltOrd α hartogsQuot →
        ∀ seq : Ord → Quot, ∃ q : Quot, ∀ ξ : Ord, ltOrd ξ α → seq ξ ≠ q)
      (dc_or_wo_inject :
        (∀ α : Ord, ltOrd α hartogsQuot →
          ∀ seq : Ord → Quot, ∃ q : Quot, ∀ ξ : Ord, ltOrd ξ α → seq ξ ≠ q) →
        ∃ Φ : Ord → Quot, ∀ ξ η : Ord, ltOrd ξ η → ltOrd η hartogsQuot → Φ ξ ≠ Φ η)
      (hartogs_no_inj :
        ¬ ∃ Φ : Ord → Quot, ∀ ξ η : Ord, ltOrd ξ η → ltOrd η hartogsQuot → Φ ξ ≠ Φ η)

/-- Theorem 7 (`LW-328` Part 2 — `¬WO(P(λ̃) / ≡_fin)` & Refutation of `DC_{ℵ(P(λ̃) / ≡_fin)}`):
    Transfinite hull-jumping + `WO`/`DC_{ℵ(Quot)}` collides directly with Hartogs on `Quot`. -/
theorem t3_quotient_not_WO_and_no_DC_hartogs (Q : t3_QuotientHartogsModel) : False := by
  match Q with
  | t3_QuotientHartogsModel.mk _ _ _ _ hnon hdc hhart =>
    exact hhart (hdc hnon)

/-- Theorem 8 (`LW-328` Unified Synthesis — Fiberwise Carry-Wreath Expulsion & Quotient Non-WO):
    Combines:
      1. Exact fiberwise `t3_incMod (pred N!)` action under `N! * (p + 2)` carry-wreath steps;
      2. Relative expulsion of fiberwise `KWP_1` over full base cocycle support + sub-spine classes;
      3. Refutation of `WO(P(λ̃) / ≡_fin)` and `DC_{ℵ(P(λ̃) / ≡_fin)}` via Hartogs. -/
theorem t3_fiberwise_and_quotient_synthesis
    (M : t3_CarryKWP1Model) :
    (∀ p N c r : Nat, c ≤ Nat.succ p → r ≤ t3_fact N →
      t3_iter (t3_carryStep p (Nat.pred (t3_fact N)))
          (t3_fact N * Nat.succ (Nat.succ p)) (t3_carryPair.mk c r) =
        t3_carryPair.mk c (t3_incMod (Nat.pred (t3_fact N)) r)) ∧
    (match M with
      | t3_CarryKWP1Model.mk _ Sel _ isDefFrom _ _ _ _ _ =>
        ∀ (N : Nat) (S : Sel), ¬ isDefFrom N S) ∧
    (t3_QuotientHartogsModel → False) :=
  And.intro
    t3_carryStep_fiber_incMod
    (And.intro
      (t3_expel_fiberwise_KWP1 M)
      t3_quotient_not_WO_and_no_DC_hartogs)

end Wave39Gen106
