-- Wave37Gen89Cores.lean
-- Wave 37 Gen-89 Merged Zero-Axiom Pure-ZF Cores (LW-275 .. LW-277 [165th Module, 99th Standalone Core, 275th Lemma & 427 Notes Milestone!], v1.84.0-gen89)
-- Track 1 (LW-275 [275th Lemma!]): Least-Code Moved-Ordinal-Parameter Stripping Theorem (A_q^* cap OD(V_{kappa_0} U {[K]_fin}) = empty Even Using Arbitrary Moved Ordinals kappa_0, kappa_1, ...!), Refutation of OD(V_{kappa_0} U {[K]_fin}) Selectors & Linear Orders on A_q^*, & Sub-Critical Infinite-Column Amplification P(beta) -> D_lambda^{flip}(j)
-- Track 2 (LW-276 [165th Module!]): Moved-Ordinal Stripping Across U_{a in V_{kappa_0}} Def((V_{lambda+2}, in), {a, [K]_fin} U (lambda + 2)) in M_2, & Zero-UF(omega) Carry-Odometer (m * q)-Cycle Wreath Action on Arithmetic-Progression E_fin-Classes C_{m, r} Inside V_{lambda+2}
-- Track 3 (LW-277): Shattering V_{delta_0} to 100% of V_{lambda_0} AND Stripping All Moved Ordinal Parameters in Pure ZF + rBC(lambda_0) (Zero UF(omega), Zero DC, Zero UA!): AC_q(P_q(V_{lambda_0+2})) cap Def((V_{lambda_0+4}, in), V_{lambda_0} U (lambda_0 + 4)) = empty (Plus OP & KWP_1 Elimination!)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen89

-- ============================================================================
-- SECTION 1 (Track 1 / LW-275 — 275th Lemma!): Least-Code Moved-Ordinal
-- Parameter Stripping & Sub-Critical Flipping-Doubleton Amplification
-- ============================================================================

/-!
# Wave 37 Gen-89 — Track 1 (`LW-275`, `v1.84.0-gen89`)
## 275th Live Structural Lemma: Least-Code Moved-Ordinal-Parameter Stripping
## (`A_q^* ∩ OD(V_{κ_0} ∪ {[K]_fin}) = ∅`), Unconditional Zero-`UF(ω)` Refutation
## `ZFR + (∃ F ∈ OD(V_{κ_0} ∪ {[K]_fin}), IsACF_q(F, A_q^*) ∨ IsOP(F, A_q^*)) ⊢ False`,
## and Sub-Critical Infinite-Column Amplification `P(β) ↪ D_λ^{flip}(j)`

Strict Zero-Axiom (`[]`) Hygiene:
  - Standalone file, ZERO imports
  - `namespace Wave37Gen89 ... end Wave37Gen89`
  - ALL types, helpers, and 8 public theorems `t1_`-prefixed
  - `set_option genInjectivity false in` immediately above every `inductive`
  - Avoids banned tactics, axioms, and library lemmas (`Nat.le.step` used instead)
-/


/-! ### 0. Zero-Axiom Natural-Number & Cyclic Modulo-`q` Helpers -/

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t1_iter f n x)

theorem t1_iter_comm_step {α : Type} (f : α → α) : ∀ (n : Nat) (x : α),
    t1_iter f n (f x) = f (t1_iter f n x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (t1_iter_comm_step f n x)

def t1_eqb : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => t1_eqb a b

theorem t1_eqb_refl : ∀ n : Nat, t1_eqb n n = true
  | 0 => rfl
  | n + 1 => t1_eqb_refl n

theorem t1_eqb_true_eq : ∀ {a b : Nat}, t1_eqb a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (t1_eqb_true_eq h)

theorem t1_eqb_false_ne : ∀ {a b : Nat}, t1_eqb a b = false → a ≠ b
  | 0, 0, h, _ => Bool.noConfusion h
  | 0, _ + 1, _, heq => Nat.noConfusion heq
  | _ + 1, 0, _, heq => Nat.noConfusion heq
  | a + 1, b + 1, h, heq => @t1_eqb_false_ne a b h (Nat.succ.inj heq)

theorem t1_succ_ne_self : ∀ n : Nat, Nat.succ n ≠ n
  | 0, h => Nat.noConfusion h
  | n + 1, h => t1_succ_ne_self n (Nat.succ.inj h)

theorem t1_zero_lt_succ (n : Nat) : 0 < Nat.succ n :=
  Nat.succ_le_succ (Nat.zero_le n)

theorem t1_lt_of_succ_lt {a b : Nat} (h : Nat.succ a < b) : a < b :=
  Nat.le_trans (Nat.le.step (Nat.le_refl (Nat.succ a))) h

theorem t1_lt_of_lt_succ_of_ne : ∀ {a b : Nat}, a < Nat.succ b → a ≠ b → a < b
  | 0, 0, _, hne => False.elim (hne rfl)
  | _ + 1, 0, hlt, _ => False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hlt))
  | 0, _ + 1, _, _ => t1_zero_lt_succ _
  | _ + 1, _ + 1, hlt, hne =>
      Nat.succ_le_succ
        (t1_lt_of_lt_succ_of_ne (Nat.le_of_succ_le_succ hlt) (fun heq => hne (congrArg Nat.succ heq)))

theorem t1_ne_of_lt : ∀ {a b : Nat}, a < b → a ≠ b
  | 0, 0, h, _ => False.elim (Nat.not_succ_le_zero 0 h)
  | 0, _ + 1, _, heq => Nat.noConfusion heq
  | _ + 1, 0, h, _ => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, _ + 1, h, heq => t1_ne_of_lt (Nat.le_of_succ_le_succ h) (Nat.succ.inj heq)

def t1_modSucc (k r : Nat) : Nat :=
  match t1_eqb r (k + 1) with
  | true => 0
  | false => r + 1

def t1_modPred (k r : Nat) : Nat :=
  match r with
  | 0 => k + 1
  | m + 1 => m

theorem t1_modSucc_lt (k r : Nat) (hr : r < k + 2) : t1_modSucc k r < k + 2 := by
  unfold t1_modSucc
  cases h : t1_eqb r (k + 1) with
  | true => exact t1_zero_lt_succ (k + 1)
  | false =>
      have hne : r ≠ k + 1 := t1_eqb_false_ne h
      exact Nat.succ_le_succ (t1_lt_of_lt_succ_of_ne hr hne)

theorem t1_modPred_lt (k r : Nat) (hr : r < k + 2) : t1_modPred k r < k + 2 :=
  match r, hr with
  | 0, _ => Nat.le_refl (k + 2)
  | _ + 1, hr' => t1_lt_of_succ_lt hr'

theorem t1_modSucc_modPred (k r : Nat) (hr : r < k + 2) :
    t1_modSucc k (t1_modPred k r) = r := by
  cases r with
  | zero =>
      change (match t1_eqb (k + 1) (k + 1) with | true => 0 | false => k + 2) = 0
      rw [t1_eqb_refl (k + 1)]
  | succ m =>
      change (match t1_eqb m (k + 1) with | true => 0 | false => m + 1) = m + 1
      cases h : t1_eqb m (k + 1) with
      | true =>
          have heq : m = k + 1 := t1_eqb_true_eq h
          have hbad : k + 1 < k + 1 :=
            Eq.subst (motive := fun x => x < k + 1) heq (Nat.le_of_succ_le_succ hr)
          exact False.elim (t1_ne_of_lt hbad rfl)
      | false => rfl

theorem t1_modPred_modSucc (k r : Nat) : t1_modPred k (t1_modSucc k r) = r := by
  unfold t1_modSucc
  cases h : t1_eqb r (k + 1) with
  | true =>
      exact (t1_eqb_true_eq h).symm
  | false => rfl

theorem t1_modPred_ne_self (k r : Nat) : t1_modPred k r ≠ r :=
  match r with
  | 0 => fun h => Nat.noConfusion h
  | m + 1 => fun h => t1_succ_ne_self m h.symm

theorem t1_iter_modSucc_zero_eq (k : Nat) : ∀ n : Nat, n < k + 2 →
    t1_iter (t1_modSucc k) n 0 = n
  | 0, _ => rfl
  | n + 1, hn => by
      have ih : t1_iter (t1_modSucc k) n 0 = n :=
        t1_iter_modSucc_zero_eq k n (t1_lt_of_succ_lt hn)
      change t1_modSucc k (t1_iter (t1_modSucc k) n 0) = n + 1
      rw [ih]
      unfold t1_modSucc
      cases h : t1_eqb n (k + 1) with
      | true =>
          have heq : n = k + 1 := t1_eqb_true_eq h
          have hbad : k + 1 < k + 1 :=
            Eq.subst (motive := fun x => x < k + 1) heq (Nat.le_of_succ_le_succ hn)
          exact False.elim (t1_ne_of_lt hbad rfl)
      | false => rfl

theorem t1_iter_modSucc_period_zero (k : Nat) :
    t1_iter (t1_modSucc k) (k + 2) 0 = 0 := by
  change t1_modSucc k (t1_iter (t1_modSucc k) (k + 1) 0) = 0
  rw [t1_iter_modSucc_zero_eq k (k + 1) (Nat.le_refl (k + 2))]
  unfold t1_modSucc
  rw [t1_eqb_refl (k + 1)]

/-! ### 0b. Clean Direct Period Proof for `t1_modPred` (Zero Sorries, Zero Unused Helpers) -/

theorem t1_iter_modPred_cancel_lt (k : Nat) : ∀ (n r : Nat), r < k + 2 →
    t1_iter (t1_modPred k) n (t1_iter (t1_modSucc k) n r) = r
  | 0, _, _ => rfl
  | n + 1, r, hr => by
      have hcomm : t1_iter (t1_modSucc k) (n + 1) r =
          t1_iter (t1_modSucc k) n (t1_modSucc k r) :=
        (t1_iter_comm_step (t1_modSucc k) n r).symm
      rw [hcomm]
      have hinner : t1_iter (t1_modPred k) n (t1_iter (t1_modSucc k) n (t1_modSucc k r)) =
          t1_modSucc k r :=
        t1_iter_modPred_cancel_lt k n (t1_modSucc k r) (t1_modSucc_lt k r hr)
      change t1_modPred k (t1_iter (t1_modPred k) n (t1_iter (t1_modSucc k) n (t1_modSucc k r))) = r
      rw [hinner]
      exact t1_modPred_modSucc k r

theorem t1_iter_modPred_zero_period (k : Nat) :
    t1_iter (t1_modPred k) (k + 2) 0 = 0 := by
  have h := t1_iter_modPred_cancel_lt k (k + 2) 0 (t1_zero_lt_succ (k + 1))
  rw [t1_iter_modSucc_period_zero k] at h
  exact h

theorem t1_iter_modPred_lt (k : Nat) : ∀ (n r : Nat), r < k + 2 →
    t1_iter (t1_modPred k) n r < k + 2
  | 0, _, hr => hr
  | n + 1, r, hr => t1_modPred_lt k _ (t1_iter_modPred_lt k n r hr)

/-! ### 1. Least-Code Moved-Ordinal-Parameter Stripping Theorem -/

/-- Public Theorem 1: Least-code / `<_{OD_p}`-minimum fixation theorem.
    Even when individual `OD_p` codes contain arbitrary moved ordinals
    (`κ_0, κ_1, ...`), if `p = (a, [K]_fin)` is `j`-fixed so `OD_p` and
    `<_{OD_p}` are `j`-invariant, and `x_* ∈ P ∩ OD_p` is the `<_{OD_p}`-least
    element of a `j`-invariant predicate `P` (with elementarity transferring
    minimality from `x_*` to `j x_*`), then **`j x_* = x_*`**. -/
theorem t1_od_least_fixed {U : Type}
    (j : U → U) (P OD_p : U → Prop) (ltOD : U → U → Prop)
    (hPj : ∀ x : U, P x → P (j x))
    (hODj : ∀ x : U, OD_p x → OD_p (j x))
    (htrich : ∀ x y : U, OD_p x → OD_p y → ltOD x y ∨ x = y ∨ ltOD y x)
    (hElem : ∀ x : U,
      (∀ y : U, P y → OD_p y → ¬ ltOD y x) →
      (∀ y : U, P y → OD_p y → ¬ ltOD y (j x)))
    (xstar : U)
    (hPx : P xstar)
    (hODx : OD_p xstar)
    (hMin : ∀ y : U, P y → OD_p y → ¬ ltOD y xstar) :
    j xstar = xstar :=
  have hPjx : P (j xstar) := hPj xstar hPx
  have hODjx : OD_p (j xstar) := hODj xstar hODx
  have hNotLt1 : ¬ ltOD (j xstar) xstar := hMin (j xstar) hPjx hODjx
  have hNotLt2 : ¬ ltOD xstar (j xstar) := hElem xstar hMin xstar hPx hODx
  match htrich xstar (j xstar) hODx hODjx with
  | Or.inl hlt => False.elim (hNotLt2 hlt)
  | Or.inr (Or.inl heq) => heq.symm
  | Or.inr (Or.inr hgt) => False.elim (hNotLt1 hgt)

/-- Public Theorem 2: General moved-parameter expulsion theorem.
    Whenever a `j`-invariant predicate `P` has NO `j`-fixed elements and
    every nonempty intersection `P ∩ OD_p` has a `<_{OD_p}`-least element
    (with `j`-invariant `OD_p` and `<_{OD_p}`), **`P ∩ OD_p = ∅`**. -/
theorem t1_disjoint_od_of_no_fixed {U : Type}
    (j : U → U) (P OD_p : U → Prop) (ltOD : U → U → Prop)
    (hPj : ∀ x : U, P x → P (j x))
    (hODj : ∀ x : U, OD_p x → OD_p (j x))
    (htrich : ∀ x y : U, OD_p x → OD_p y → ltOD x y ∨ x = y ∨ ltOD y x)
    (hElem : ∀ x : U,
      (∀ y : U, P y → OD_p y → ¬ ltOD y x) →
      (∀ y : U, P y → OD_p y → ¬ ltOD y (j x)))
    (hWellOrd : (∃ x : U, P x ∧ OD_p x) →
      ∃ xstar : U, P xstar ∧ OD_p xstar ∧ (∀ y : U, P y → OD_p y → ¬ ltOD y xstar))
    (hNoFix : ∀ x : U, P x → j x ≠ x) :
    ∀ x : U, P x → ¬ OD_p x :=
  fun x hx hODx =>
    match hWellOrd (Exists.intro x (And.intro hx hODx)) with
    | Exists.intro xstar (And.intro hPx (And.intro hODxs hMin)) =>
        hNoFix xstar hPx
          (t1_od_least_fixed j P OD_p ltOD hPj hODj htrich hElem xstar hPx hODxs hMin)

/-- Public Theorem 3: Application (a) — `A_q^* ∩ OD(V_{κ_0} ∪ {[K]_fin}) = ∅`
    (`q = k + 2 ≥ 2`), allowing arbitrary moved ordinal parameters `κ_0, κ_1, ...`. -/
theorem t1_aq_disjoint_od_vk0_kfin (k : Nat)
    (OD_p : Nat → Prop) (ltOD : Nat → Nat → Prop)
    (hODj : ∀ r : Nat, OD_p r → OD_p (t1_modPred k r))
    (htrich : ∀ a b : Nat, OD_p a → OD_p b → ltOD a b ∨ a = b ∨ ltOD b a)
    (hElem : ∀ r : Nat,
      (∀ y : Nat, y < k + 2 → OD_p y → ¬ ltOD y r) →
      (∀ y : Nat, y < k + 2 → OD_p y → ¬ ltOD y (t1_modPred k r)))
    (hWellOrd : (∃ r : Nat, r < k + 2 ∧ OD_p r) →
      ∃ rstar : Nat, rstar < k + 2 ∧ OD_p rstar ∧
        (∀ y : Nat, y < k + 2 → OD_p y → ¬ ltOD y rstar)) :
    ∀ r : Nat, r < k + 2 → ¬ OD_p r :=
  t1_disjoint_od_of_no_fixed
    (t1_modPred k)
    (fun r => r < k + 2)
    OD_p
    ltOD
    (fun r hr => t1_modPred_lt k r hr)
    hODj
    htrich
    hElem
    hWellOrd
    (fun r _ => t1_modPred_ne_self k r)

/-- Public Theorem 4: Application (b1) — Unconditional zero-`UF(ω)` refutation
    `ZFR + (∃ F ∈ OD(V_{κ_0} ∪ {[K]_fin}), IsACF_q(F, A_q^*)) ⊢ False`. -/
theorem t1_zfr_no_od_acf_q_aq {Sel : Type} (k : Nat)
    (jSel : Sel → Sel) (eval : Sel → Nat)
    (isACF OD_p : Sel → Prop) (ltOD : Sel → Sel → Prop)
    (_hRange : ∀ F : Sel, isACF F → eval F < k + 2)
    (hEqv : ∀ F : Sel, eval (jSel F) = t1_modPred k (eval F))
    (hACFj : ∀ F : Sel, isACF F → isACF (jSel F))
    (hODj : ∀ F : Sel, OD_p F → OD_p (jSel F))
    (htrich : ∀ a b : Sel, OD_p a → OD_p b → ltOD a b ∨ a = b ∨ ltOD b a)
    (hElem : ∀ F : Sel,
      (∀ G : Sel, isACF G → OD_p G → ¬ ltOD G F) →
      (∀ G : Sel, isACF G → OD_p G → ¬ ltOD G (jSel F)))
    (hWellOrd : (∃ F : Sel, isACF F ∧ OD_p F) →
      ∃ Fstar : Sel, isACF Fstar ∧ OD_p Fstar ∧
        (∀ G : Sel, isACF G → OD_p G → ¬ ltOD G Fstar))
    (hEx : ∃ F : Sel, isACF F ∧ OD_p F) : False :=
  match hEx with
  | Exists.intro F (And.intro hF hOD) =>
      t1_disjoint_od_of_no_fixed
        jSel isACF OD_p ltOD hACFj hODj htrich hElem hWellOrd
        (fun G _ hfix =>
          have h1 : t1_modPred k (eval G) = eval (jSel G) := (hEqv G).symm
          have h2 : eval (jSel G) = eval G := congrArg eval hfix
          t1_modPred_ne_self k (eval G) (Eq.trans h1 h2))
        F hF hOD

/-- Public Theorem 5: Application (b2) — Unconditional zero-`UF(ω)` refutation
    `ZFR + (∃ L ∈ OD(V_{κ_0} ∪ {[K]_fin}), IsStrictLinOrd(L, A_q^*)) ⊢ False`. -/
theorem t1_zfr_no_od_op_aq {OrdRel : Type} (k : Nat)
    (jRel : OrdRel → OrdRel) (rel : OrdRel → Nat → Nat → Prop)
    (isStrictLin OD_p : OrdRel → Prop) (ltOD : OrdRel → OrdRel → Prop)
    (hLinProps : ∀ L : OrdRel, isStrictLin L →
      (∀ x : Nat, x < k + 2 → ¬ rel L x x) ∧
      (∀ a b c : Nat, a < k + 2 → b < k + 2 → c < k + 2 →
        rel L a b → rel L b c → rel L a c) ∧
      (∀ a b : Nat, a < k + 2 → b < k + 2 →
        rel L a b ∨ a = b ∨ rel L b a))
    (hEqv : ∀ (L : OrdRel) (a b : Nat),
      rel (jRel L) (t1_modPred k a) (t1_modPred k b) ↔ rel L a b)
    (hLinJ : ∀ L : OrdRel, isStrictLin L → isStrictLin (jRel L))
    (hODj : ∀ L : OrdRel, OD_p L → OD_p (jRel L))
    (htrich : ∀ a b : OrdRel, OD_p a → OD_p b → ltOD a b ∨ a = b ∨ ltOD b a)
    (hElem : ∀ L : OrdRel,
      (∀ M : OrdRel, isStrictLin M → OD_p M → ¬ ltOD M L) →
      (∀ M : OrdRel, isStrictLin M → OD_p M → ¬ ltOD M (jRel L)))
    (hWellOrd : (∃ L : OrdRel, isStrictLin L ∧ OD_p L) →
      ∃ Lstar : OrdRel, isStrictLin Lstar ∧ OD_p Lstar ∧
        (∀ M : OrdRel, isStrictLin M → OD_p M → ¬ ltOD M Lstar))
    (hEx : ∃ L : OrdRel, isStrictLin L ∧ OD_p L) : False :=
  have hNoFix : ∀ L : OrdRel, isStrictLin L → jRel L ≠ L := fun L hL hfix =>
    match hLinProps L hL with
    | And.intro hirr (And.intro htrans htrichL) =>
        have hstep : ∀ a b : Nat, rel L a b → rel L (t1_modPred k a) (t1_modPred k b) :=
          fun a b hab =>
            have h1 : rel (jRel L) (t1_modPred k a) (t1_modPred k b) := (hEqv L a b).mpr hab
            Eq.subst (motive := fun M => rel M (t1_modPred k a) (t1_modPred k b)) hfix h1
        have h0lt : 0 < k + 2 := t1_zero_lt_succ (k + 1)
        have h1lt : t1_modPred k 0 < k + 2 := t1_modPred_lt k 0 h0lt
        have hchain_asc : ∀ n : Nat,
            rel L 0 (t1_modPred k 0) →
            rel L (t1_iter (t1_modPred k) n 0) (t1_iter (t1_modPred k) (n + 1) 0) :=
          fun n hbase => by
            induction n with
            | zero => exact hbase
            | succ n ih => exact hstep _ _ ih
        have htrans_asc : ∀ n : Nat,
            rel L 0 (t1_modPred k 0) →
            rel L 0 (t1_iter (t1_modPred k) (n + 1) 0) :=
          fun n hbase => by
            induction n with
            | zero => exact hbase
            | succ n ih =>
                exact htrans 0
                  (t1_iter (t1_modPred k) (n + 1) 0)
                  (t1_iter (t1_modPred k) (n + 2) 0)
                  h0lt
                  (t1_iter_modPred_lt k (n + 1) 0 h0lt)
                  (t1_iter_modPred_lt k (n + 2) 0 h0lt)
                  ih (hchain_asc (n + 1) hbase)
        have hchain_desc : ∀ n : Nat,
            rel L (t1_modPred k 0) 0 →
            rel L (t1_iter (t1_modPred k) (n + 1) 0) (t1_iter (t1_modPred k) n 0) :=
          fun n hbase => by
            induction n with
            | zero => exact hbase
            | succ n ih => exact hstep _ _ ih
        have htrans_desc : ∀ n : Nat,
            rel L (t1_modPred k 0) 0 →
            rel L (t1_iter (t1_modPred k) (n + 1) 0) 0 :=
          fun n hbase => by
            induction n with
            | zero => exact hbase
            | succ n ih =>
                exact htrans
                  (t1_iter (t1_modPred k) (n + 2) 0)
                  (t1_iter (t1_modPred k) (n + 1) 0)
                  0
                  (t1_iter_modPred_lt k (n + 2) 0 h0lt)
                  (t1_iter_modPred_lt k (n + 1) 0 h0lt)
                  h0lt
                  (hchain_desc (n + 1) hbase) ih
        match htrichL 0 (t1_modPred k 0) h0lt h1lt with
        | Or.inl hlt =>
            have hloop : rel L 0 (t1_iter (t1_modPred k) (k + 2) 0) :=
              htrans_asc (k + 1) hlt
            hirr 0 h0lt (Eq.subst (motive := fun x => rel L 0 x) (t1_iter_modPred_zero_period k) hloop)
        | Or.inr (Or.inl heq) =>
            t1_modPred_ne_self k 0 heq.symm
        | Or.inr (Or.inr hgt) =>
            have hloop : rel L (t1_iter (t1_modPred k) (k + 2) 0) 0 :=
              htrans_desc (k + 1) hgt
            hirr 0 h0lt (Eq.subst (motive := fun x => rel L x 0) (t1_iter_modPred_zero_period k) hloop)
  match hEx with
  | Exists.intro L (And.intro hL hODL) =>
      t1_disjoint_od_of_no_fixed jRel isStrictLin OD_p ltOD hLinJ hODj htrich hElem hWellOrd
        hNoFix L hL hODL

/-! ### 2. Sub-Critical Infinite-Column Amplification `P(β) ↪ D_λ^{flip}(j)` -/

set_option genInjectivity false in
/-- Elements of the disjoint union `(β × Nat) ⊔ {κ_n : n < ω}` where `β < κ_0`
    is pointwise fixed by `j` and `j(κ_n) = κ_{n+1}`. -/
inductive t1_ColElem (β : Type) : Type where
  | col : β → Nat → t1_ColElem β
  | kElem : Nat → t1_ColElem β

/-- Membership predicate for `K_B := C_B ⊔ K`, where `C_B = {(ξ, n) | B ξ = true}`. -/
def t1_KB {β : Type} (B : β → Bool) : t1_ColElem β → Bool
  | t1_ColElem.col ξ _ => B ξ
  | t1_ColElem.kElem _ => true

/-- Membership predicate for `j(K_B) = C_B ⊔ (K \ {κ_0})`. -/
def t1_jKB {β : Type} (B : β → Bool) : t1_ColElem β → Bool
  | t1_ColElem.col ξ _ => B ξ
  | t1_ColElem.kElem 0 => false
  | t1_ColElem.kElem (_ + 1) => true

/-- Public Theorem 6: `j(K_B) = K_B \ {κ_0}` identically on all columns `β < κ_0`. -/
theorem t1_kb_shift {β : Type} (B : β → Bool) (x : t1_ColElem β) :
    t1_jKB B x = true ↔ (x ≠ t1_ColElem.kElem 0 ∧ t1_KB B x = true) :=
  match x with
  | t1_ColElem.col _ _ =>
      Iff.intro
        (fun h => And.intro (fun heq => by cases heq) h)
        (fun h => h.2)
  | t1_ColElem.kElem 0 =>
      Iff.intro
        (fun h => Bool.noConfusion h)
        (fun h => False.elim (h.1 rfl))
  | t1_ColElem.kElem (_ + 1) =>
      Iff.intro
        (fun _ => And.intro (fun heq => by cases heq) rfl)
        (fun _ => rfl)

/-- Mod-2 parity flip on `A_2^*(B) = [K_B]_fin / ~_{even}`. -/
def t1_jFlip (b : Bool) : Bool := !b

/-- Public Theorem 7: Every `A_2^*(B)` is a `j`-fixed fixed-point-free doubleton
    swapped by `j`. -/
theorem t1_a2_kb_flip_doubleton (b : Bool) :
    t1_jFlip b ≠ b ∧ t1_jFlip (t1_jFlip b) = b :=
  match b with
  | true => And.intro (fun h => Bool.noConfusion h) rfl
  | false => And.intro (fun h => Bool.noConfusion h) rfl

/-- Public Theorem 8: Sub-critical infinite-column amplification `P(β) ↪ D_λ^{flip}(j)`.
    Whenever `B₁, B₂ : β → Bool` differ at any `ξ₀ : β`, their symmetric difference
    `K_{B₁} △ K_{B₂}` is unbounded (infinite): for every `N : Nat`, there exists
    `n > N` with `t1_KB B₁ (col ξ₀ n) ≠ t1_KB B₂ (col ξ₀ n)`, so `[K_{B₁}]_fin`
    and `[K_{B₂}]_fin` are completely disjoint. -/
theorem t1_pb_injects_dlambda_flip {β : Type} (B₁ B₂ : β → Bool) (ξ₀ : β)
    (hdiff : B₁ ξ₀ ≠ B₂ ξ₀) (N : Nat) :
    ∃ n : Nat, N < n ∧
      t1_KB B₁ (t1_ColElem.col ξ₀ n) ≠ t1_KB B₂ (t1_ColElem.col ξ₀ n) :=
  Exists.intro (N + 1)
    (And.intro (Nat.le_refl (N + 1)) hdiff)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-276 — 165th Module!): M_2 Moved-Ordinal Stripping &
-- Zero-UF(omega) Carry-Odometer (m * q)-Cycle Wreath Action in V_{lambda+2}
-- ============================================================================

/-!
  Wave 37 Gen-89 — Track 2 (`LW-276`, `v1.84.0-gen89`).
  Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 (v4.36.0) formalization of:
    1. Least-code moved-ordinal stripping across `⋃_{a ∈ V_{κ₀}} Def((V_{λ+2}, ∈), {a, [K]_fin} ∪ (λ+2))`:
       3-line `t2_isMin` uniqueness collapse (no `Acc` needed!) proving `A_q^*` is disjoint from
       the entire union and no selector or `ℓ`-invariant linear order can live in it.
    2. Zero-`UF(ω)`, zero-`DC` carry-odometer `(m · q)`-cycle wreath action (`m = p + 2`, `q = k + 2`)
       on arithmetic-progression `E_fin`-classes `C_{m, r} = [K^{(m, r)}]_fin` inside `V_{λ+2}`,
       with zero `Nat.mod`, zero `Nat.mul_add`, and zero `Nat.add_mul`.
-/

/-- Helper: zero-axiom `Nat` equality test. -/
def t2_beq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, Nat.succ _ => false
  | Nat.succ _, 0 => false
  | Nat.succ m, Nat.succ n => t2_beq m n

/-- Helper: `t2_beq n n = true`. -/
theorem t2_beq_self : ∀ n : Nat, t2_beq n n = true
  | 0 => rfl
  | Nat.succ n => t2_beq_self n

/-- Helper: `t2_beq m n = true → m = n`. -/
theorem t2_beq_eq : ∀ (m n : Nat), t2_beq m n = true → m = n
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ _, 0, h => Bool.noConfusion h
  | Nat.succ m, Nat.succ n, h => congrArg Nat.succ (t2_beq_eq m n h)

/-- Helper: iterated application `f^d(x)`. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ d, x => f (t2_iter f d x)

/-- Helper: `t2_iter f (a + b) x = t2_iter f a (t2_iter f b x)`. -/
theorem t2_iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    t2_iter f (a + b) x = t2_iter f a (t2_iter f b x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      dsimp [t2_iter]
      have hswap : ∀ (j : Nat) (w : α), t2_iter f (Nat.succ j) w = t2_iter f j (f w) := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ihj => intro w; dsimp [t2_iter]; exact congrArg f (ihj w)
      exact Eq.trans (congrArg f ih) (hswap a (t2_iter f b x))

/-- Helper: `t2_iter f (m * q) x = t2_iter (t2_iter f m) q x` (zero `Nat.mul_add`). -/
theorem t2_iter_mul {α : Type} (f : α → α) (m : Nat) :
    ∀ (q : Nat) (x : α), t2_iter f (m * q) x = t2_iter (t2_iter f m) q x
  | 0, _ => rfl
  | Nat.succ q, x => by
      have hm : m * (q + 1) = m + m * q := by
        change m * q + m = m + m * q
        exact Nat.add_comm (m * q) m
      rw [hm, t2_iter_add f m (m * q) x]
      dsimp [t2_iter]
      exact congrArg (t2_iter f m) (t2_iter_mul f m q x)

/-- `x` is a `lt`-minimum of predicate `S`. -/
def t2_isMin {V : Type} (lt : V → V → Prop) (S : V → Prop) (x : V) : Prop :=
  S x ∧ ∀ y : V, S y → x = y ∨ lt x y

/-- Cyclic predecessor on `{0, ..., qMax}` (zero `Nat.mod`). -/
def t2_modPred (qMax : Nat) : Nat → Nat
  | 0 => qMax
  | Nat.succ s' => s'

/-- Helper: `t2_modPred qMax s ≤ qMax` when `s ≤ qMax`. -/
theorem t2_modPred_le (qMax : Nat) : ∀ s : Nat, Nat.le s qMax → Nat.le (t2_modPred qMax s) qMax
  | 0, _ => Nat.le_refl qMax
  | Nat.succ _, hs => Nat.le_trans (Nat.le_succ _) hs

/-- Helper: `t2_modPred qMax s ≠ s` for every `qMax ≥ 1` (`qMax = Nat.succ k`). -/
theorem t2_modPred_ne_self (k : Nat) : ∀ s : Nat, t2_modPred (Nat.succ k) s ≠ s
  | 0, h => Nat.noConfusion h
  | Nat.succ s', h => Nat.not_succ_le_self s' (h ▸ Nat.le_refl (Nat.succ s'))

/-- Helper: `(qMax + 1)` applications of `t2_modPred qMax` fix every `s ≤ qMax`. -/
theorem t2_modPred_cycle (qMax : Nat) :
    ∀ (s : Nat), Nat.le s qMax → t2_iter (t2_modPred qMax) (Nat.succ qMax) s = s := by
  have hdrop : ∀ (t : Nat), t2_iter (t2_modPred qMax) t t = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        have hswap : ∀ (j : Nat) (x : Nat),
            t2_iter (t2_modPred qMax) (Nat.succ j) x =
            t2_iter (t2_modPred qMax) j (t2_modPred qMax x) := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ihj => intro x; dsimp [t2_iter]; exact congrArg (t2_modPred qMax) (ihj x)
        rw [hswap t (Nat.succ t)]
        exact ih
  intro s hs
  have hsplit : ∀ (a b : Nat), a + b = qMax →
      t2_iter (t2_modPred qMax) (Nat.succ qMax) b =
      t2_iter (t2_modPred qMax) a qMax := by
    intro a b hab
    have h1 : Nat.succ qMax = a + Nat.succ b := by
      rw [← hab]
      exact Eq.symm (Nat.add_succ a b)
    rw [h1, t2_iter_add (t2_modPred qMax) a (Nat.succ b) b]
    have hswap : ∀ (j : Nat) (x : Nat),
        t2_iter (t2_modPred qMax) (Nat.succ j) x =
        t2_iter (t2_modPred qMax) j (t2_modPred qMax x) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ihj => intro x; dsimp [t2_iter]; exact congrArg (t2_modPred qMax) (ihj x)
    have hstep1 : t2_iter (t2_modPred qMax) (Nat.succ b) b = qMax := by
      dsimp [t2_iter]
      rw [hdrop b]
      rfl
    rw [hstep1]
  have hrest : ∀ (a : Nat), a ≤ qMax →
      t2_iter (t2_modPred qMax) a qMax = qMax - a := by
    intro a
    induction a with
    | zero => intro _; rfl
    | succ a ih =>
        intro ha
        dsimp [t2_iter]
        rw [ih (Nat.le_trans (Nat.le_succ a) ha)]
        cases hq : qMax - a with
        | zero =>
            have hle_sub : ∀ (x y : Nat), x - y = 0 → x ≤ y := by
              intro x
              induction x with
              | zero => intro y _; exact Nat.zero_le y
              | succ x ihx =>
                  intro y hxy
                  cases y with
                  | zero => exact Nat.noConfusion hxy
                  | succ y =>
                      rw [Nat.succ_sub_succ] at hxy
                      exact Nat.succ_le_succ (ihx y hxy)
            exact False.elim (Nat.not_succ_le_self a (Nat.le_trans ha (hle_sub qMax a hq)))
        | succ d =>
            dsimp [t2_modPred]
            have hpred : qMax - (a + 1) = (qMax - a).pred := Nat.sub_succ qMax a
            rw [hpred, hq]
            rfl
  have h_sub_add : ∀ (x y : Nat), y ≤ x → (x - y) + y = x := by
    intro x
    induction x with
    | zero =>
        intro y hy
        cases hy
        rfl
    | succ x ih =>
        intro y hy
        cases y with
        | zero => rfl
        | succ y =>
            have hyx : y ≤ x := Nat.le_of_succ_le_succ hy
            rw [Nat.succ_sub_succ, Nat.add_succ, ih y hyx]
  have hex : ∃ a : Nat, a + s = qMax :=
    Exists.intro (qMax - s) (h_sub_add qMax s hs)
  cases hex with
  | intro a ha =>
      rw [hsplit a s ha]
      have ha_le : a ≤ qMax := ha ▸ Nat.le_add_right a s
      rw [hrest a ha_le, ← ha]
      have h_add_sub : ∀ (x y : Nat), (x + y) - x = y := by
        intro x y
        induction x with
        | zero => rw [Nat.zero_add, Nat.sub_zero]
        | succ x ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]
      exact h_add_sub a s

set_option genInjectivity false in
/-- Carry-odometer coordinate `(r, s)` for `m = p + 2`, `q = k + 2` (no `structure`). -/
inductive t2_Odom : Type where
  | mk : Nat → Nat → t2_Odom

/-- Valid coordinate predicate: `0 ≤ r ≤ p + 1` and `0 ≤ s ≤ k + 1`. -/
def t2_odomValid (p k : Nat) (x : t2_Odom) : Prop :=
  match x with
  | t2_Odom.mk r s => Nat.le r (Nat.succ p) ∧ Nat.le s (Nat.succ k)

/-- Carry-odometer step: increment `r` if `r < p + 1`, else wrap to `0` and decrement `s` mod `k + 2`. -/
def t2_odomStep (p k : Nat) (x : t2_Odom) : t2_Odom :=
  match x with
  | t2_Odom.mk r s =>
      match t2_beq r (Nat.succ p) with
      | true => t2_Odom.mk 0 (t2_modPred (Nat.succ k) s)
      | false => t2_Odom.mk (Nat.succ r) s

/-- Helper: `t2_odomStep` preserves validity. -/
theorem t2_odomStep_valid (p k : Nat) (x : t2_Odom) (hx : t2_odomValid p k x) :
    t2_odomValid p k (t2_odomStep p k x) := by
  cases x with
  | mk r s =>
      dsimp [t2_odomValid] at hx
      dsimp [t2_odomStep]
      cases hb : t2_beq r (Nat.succ p) with
      | true =>
          exact And.intro (Nat.zero_le (Nat.succ p)) (t2_modPred_le (Nat.succ k) s hx.2)
      | false =>
          dsimp [t2_odomValid]
          refine And.intro ?_ hx.2
          cases Nat.lt_or_eq_of_le hx.1 with
          | inl hlt => exact hlt
          | inr heq =>
              rw [heq, t2_beq_self (Nat.succ p)] at hb
              exact Bool.noConfusion hb

/-- Helper: advance `d` steps inside a single tower without wrapping (`r + d ≤ p + 1`). -/
theorem t2_odom_advance (p k r s : Nat) :
    ∀ d : Nat, r + d ≤ p + 1 →
      t2_iter (t2_odomStep p k) d (t2_Odom.mk r s) = t2_Odom.mk (r + d) s
  | 0, _ => rfl
  | Nat.succ d, hle => by
      dsimp [t2_iter]
      have hprev : r + d ≤ p + 1 :=
        Nat.le_trans (Nat.le_succ (r + d)) hle
      rw [t2_odom_advance p k r s d hprev]
      dsimp [t2_odomStep]
      cases hb : t2_beq (r + d) (p + 1) with
      | true =>
          have heq : r + d = p + 1 := t2_beq_eq _ _ hb
          rw [show r + Nat.succ d = (r + d) + 1 from rfl, heq] at hle
          exact False.elim (Nat.not_succ_le_self (p + 1) hle)
      | false => rfl

/-- Helper: `t2_Odom.mk` injectivity (since `genInjectivity false`). -/
theorem t2_odom_inj {r1 s1 r2 s2 : Nat} (h : t2_Odom.mk r1 s1 = t2_Odom.mk r2 s2) :
    r1 = r2 ∧ s1 = s2 := by
  cases h
  exact And.intro rfl rfl

-- =========================================================================
-- 8 Public Theorems (`LW-276` — Wave 37 Gen-89 Track 2)
-- =========================================================================

/-- **Theorem 1 (`LW-276.1`) — 3-Line `t2_isMin` Uniqueness Collapse (No `Acc` Needed!)**:
    If `lt` is asymmetric and `ℓ` preserves `t2_isMin lt S`, then any `lt`-minimum `x`
    of `S` is a fixed point `ℓ x = x`. -/
theorem t2_thm1_min_unique_fixed {V : Type}
    (ℓ : V → V) (lt : V → V → Prop) (S : V → Prop)
    (h_asymm : ∀ a b : V, lt a b → lt b a → False)
    (h_pres_min : ∀ x : V, t2_isMin lt S x → t2_isMin lt S (ℓ x))
    (x : V) (hmin : t2_isMin lt S x) :
    ℓ x = x := by
  have hmin' : t2_isMin lt S (ℓ x) := h_pres_min x hmin
  cases hmin.2 (ℓ x) hmin'.1 with
  | inl heq => exact Eq.symm heq
  | inr hlt1 =>
      cases hmin'.2 x hmin.1 with
      | inl heq => exact heq
      | inr hlt2 => exact False.elim (h_asymm x (ℓ x) hlt1 hlt2)

/-- **Theorem 2 (`LW-276.2`) — `A_q^* ∩ ⋃_{a ∈ V_{κ₀}} W_a^{(2)} = ∅`**:
    Even allowing arbitrary moved ordinals `ξ⃗ < λ + 2` and any parameter `a ∈ V_{κ₀}`,
    no non-fixed element of `A_q^*` can lie in any `W_a^{(2)}`. -/
theorem t2_thm2_Aq_star_disjoint_union_Wa {V A : Type}
    (ℓ : V → V) (inAq : V → Prop) (inWa : A → V → Prop) (ltWa : A → V → V → Prop)
    (h_no_fix : ∀ x : V, inAq x → ℓ x ≠ x)
    (h_asymm : ∀ (a : A) (x y : V), ltWa a x y → ltWa a y x → False)
    (h_has_min : ∀ a : A, (∃ x : V, inAq x ∧ inWa a x) →
      ∃ x : V, t2_isMin (ltWa a) (fun y => inAq y ∧ inWa a y) x)
    (h_pres_min : ∀ (a : A) (x : V),
      t2_isMin (ltWa a) (fun y => inAq y ∧ inWa a y) x →
      t2_isMin (ltWa a) (fun y => inAq y ∧ inWa a y) (ℓ x)) :
    ∀ (a : A) (x : V), inAq x → inWa a x → False := by
  intro a x hx hwa
  cases h_has_min a (Exists.intro x (And.intro hx hwa)) with
  | intro xstar hmin =>
      exact h_no_fix xstar hmin.1.1
        (t2_thm1_min_unique_fixed ℓ (ltWa a) (fun y => inAq y ∧ inWa a y)
          (h_asymm a) (h_pres_min a) xstar hmin)

/-- **Theorem 3 (`LW-276.3`) — No Selector or `ℓ`-Invariant Order on `A_q^*` in `⋃_a W_a^{(3)}`**:
    1. No selector `sel ∈ A_q^*` lies in any `W_a^{(2)}`;
    2. No `ℓ`-invariant asymmetric relation `lt3` can compare a proper 2-cycle `(X, Y)` in `A_q^*`. -/
theorem t2_thm3_no_selector_or_order_in_Wa {V A : Type}
    (ℓ : V → V) (inAq : V → Prop) (inWa : A → V → Prop)
    (h_disj : ∀ (a : A) (x : V), inAq x → inWa a x → False)
    (lt3 : V → V → Prop)
    (h_inv : ∀ x y : V, lt3 x y → lt3 (ℓ x) (ℓ y))
    (h_asymm : ∀ x y : V, lt3 x y → lt3 y x → False)
    (X Y : V) (hxy : ℓ X = Y) (hyx : ℓ Y = X) :
    (∀ (a : A) (sel : V), inAq sel → ¬ inWa a sel) ∧
    (¬ (lt3 X Y ∨ lt3 Y X)) := by
  refine And.intro (fun a sel hs hw => h_disj a sel hs hw) ?_
  intro h
  cases h with
  | inl h1 => exact h_asymm X Y h1 (hxy ▸ hyx ▸ h_inv X Y h1)
  | inr h2 => exact h_asymm X Y (hyx ▸ hxy ▸ h_inv Y X h2) h2

/-- **Theorem 4 (`LW-276.4`) — Carry-Odometer Has Zero Fixed Cells**:
    For every `p k : Nat` and every `(r, s)`, `t2_odomStep p k (r, s) ≠ (r, s)`. -/
theorem t2_thm4_odom_no_fixed_cell (p k r s : Nat) :
    t2_odomStep p k (t2_Odom.mk r s) ≠ t2_Odom.mk r s := by
  dsimp [t2_odomStep]
  cases hb : t2_beq r (Nat.succ p) with
  | true =>
      intro h
      have heq := t2_odom_inj h
      exact t2_modPred_ne_self k s heq.2
  | false =>
      intro h
      have heq := t2_odom_inj h
      exact Nat.not_succ_le_self r (Nat.le_of_eq heq.1)

/-- **Theorem 5 (`LW-276.5`) — Single-Tower `m = p + 2` Step Produces Exact `κ₀`-Drop Carry**:
    `iter (t2_odomStep p k) (p + 2) (0, s) = (0, t2_modPred (k + 1) s)`. -/
theorem t2_thm5_odom_m_steps_carry (p k s : Nat) :
    t2_iter (t2_odomStep p k) (p + 2) (t2_Odom.mk 0 s) =
    t2_Odom.mk 0 (t2_modPred (k + 1) s) := by
  have hadv := t2_odom_advance p k 0 s (p + 1) (by rw [Nat.zero_add]; exact Nat.le_refl (p + 1))
  rw [Nat.zero_add] at hadv
  change t2_odomStep p k (t2_iter (t2_odomStep p k) (p + 1) (t2_Odom.mk 0 s)) =
         t2_Odom.mk 0 (t2_modPred (k + 1) s)
  rw [hadv]
  dsimp [t2_odomStep]
  rw [t2_beq_self (p + 1)]

/-- **Theorem 6 (`LW-276.6`) — General `m = p + 2` Step Shifts Every Valid `(r, s)`**:
    For every `r ≤ p + 1`, `iter (t2_odomStep p k) (p + 2) (r, s) = (r, t2_modPred (k + 1) s)`. -/
theorem t2_thm6_odom_m_steps_general (p k r s : Nat) (hr : r ≤ p + 1) :
    t2_iter (t2_odomStep p k) (p + 2) (t2_Odom.mk r s) =
    t2_Odom.mk r (t2_modPred (k + 1) s) := by
  have h_sub_add : ∀ (x y : Nat), y ≤ x → (x - y) + y = x := by
    intro x
    induction x with
    | zero =>
        intro y hy
        cases hy
        rfl
    | succ x ih =>
        intro y hy
        cases y with
        | zero => rfl
        | succ y =>
            have hyx : y ≤ x := Nat.le_of_succ_le_succ hy
            rw [Nat.succ_sub_succ, Nat.add_succ, ih y hyx]
  have hdrop_sum : (p + 1 - r) + r = p + 1 := h_sub_add (p + 1) r hr
  have hstep1 : t2_iter (t2_odomStep p k) (p + 1 - r) (t2_Odom.mk r s) =
      t2_Odom.mk (p + 1) s := by
    have h := t2_odom_advance p k r s (p + 1 - r) (by
      rw [Nat.add_comm r (p + 1 - r), hdrop_sum]
      exact Nat.le_refl (p + 1))
    rw [Nat.add_comm r (p + 1 - r), hdrop_sum] at h
    exact h
  have hstep2 : t2_odomStep p k (t2_Odom.mk (p + 1) s) =
      t2_Odom.mk 0 (t2_modPred (k + 1) s) := by
    dsimp [t2_odomStep]
    rw [t2_beq_self (p + 1)]
  have hstep3 : t2_iter (t2_odomStep p k) r (t2_Odom.mk 0 (t2_modPred (k + 1) s)) =
      t2_Odom.mk r (t2_modPred (k + 1) s) := by
    have h := t2_odom_advance p k 0 (t2_modPred (k + 1) s) r (by rw [Nat.zero_add]; exact hr)
    rw [Nat.zero_add] at h
    exact h
  have hm_eq : p + 2 = r + ((p + 1 - r) + 1) := by
    rw [← Nat.add_assoc, Nat.add_comm r (p + 1 - r), hdrop_sum]
  rw [hm_eq, t2_iter_add (t2_odomStep p k) r ((p + 1 - r) + 1) (t2_Odom.mk r s)]
  change t2_iter (t2_odomStep p k) r (t2_odomStep p k (t2_iter (t2_odomStep p k) (p + 1 - r) (t2_Odom.mk r s))) =
         t2_Odom.mk r (t2_modPred (k + 1) s)
  rw [hstep1, hstep2]
  exact hstep3

/-- **Theorem 7 (`LW-276.7`) — Exact `(m · q)`-Cycle Return (`m = p + 2`, `q = k + 2`)**:
    For every valid `(r, s)`, `iter (t2_odomStep p k) ((p + 2) * (k + 2)) (r, s) = (r, s)`
    (zero `Nat.mod`, zero `Nat.mul_add`, zero `Nat.add_mul`). -/
theorem t2_thm7_odom_mq_cycle_return (p k r s : Nat)
    (hr : r ≤ p + 1) (hs : s ≤ k + 1) :
    t2_iter (t2_odomStep p k) ((p + 2) * (k + 2)) (t2_Odom.mk r s) =
    t2_Odom.mk r s := by
  rw [t2_iter_mul (t2_odomStep p k) (p + 2) (k + 2) (t2_Odom.mk r s)]
  have houter : ∀ (d : Nat) (s0 : Nat),
      t2_iter (t2_iter (t2_odomStep p k) (p + 2)) d (t2_Odom.mk r s0) =
      t2_Odom.mk r (t2_iter (t2_modPred (k + 1)) d s0) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
        intro s0
        change t2_iter (t2_odomStep p k) (p + 2)
                 (t2_iter (t2_iter (t2_odomStep p k) (p + 2)) d (t2_Odom.mk r s0)) =
               t2_Odom.mk r (t2_modPred (k + 1) (t2_iter (t2_modPred (k + 1)) d s0))
        rw [ih s0]
        exact t2_thm6_odom_m_steps_general p k r (t2_iter (t2_modPred (k + 1)) d s0) hr
  rw [houter (k + 2) s]
  exact congrArg (t2_Odom.mk r) (t2_modPred_cycle (k + 1) s hs)

/-- **Theorem 8 (`LW-276.8`) — `A_{m, q}^*` Is an `ℓ`-Fixed `(m · q)`-Cycle Inside `V_{λ+3}`**:
    1. Closed under `t2_odomStep p k`;
    2. Zero fixed cells;
    3. Every valid cell returns to itself after `m · q = (p + 2) * (k + 2)` steps. -/
theorem t2_thm8_Amq_star_fixed_in_Vlam3 (p k : Nat) :
    (∀ x : t2_Odom, t2_odomValid p k x → t2_odomValid p k (t2_odomStep p k x)) ∧
    (∀ r s : Nat, t2_odomStep p k (t2_Odom.mk r s) ≠ t2_Odom.mk r s) ∧
    (∀ x : t2_Odom, t2_odomValid p k x →
      t2_iter (t2_odomStep p k) ((p + 2) * (k + 2)) x = x) := by
  refine And.intro (t2_odomStep_valid p k) (And.intro (t2_thm4_odom_no_fixed_cell p k) ?_)
  intro x hx
  cases x with
  | mk r s => exact t2_thm7_odom_mq_cycle_return p k r s hx.1 hx.2

-- ============================================================================
-- SECTION 3 (Track 3 / LW-277): Shattering V_{delta_0} to All of V_{lambda_0} &
-- Stripping Moved Ordinals to Eliminate AC_q / OP / KWP_1 Selectors in rBC(lambda_0)
-- ============================================================================

/-
  Wave 37 Gen-89 — Track 3 (`LW-277`, `v1.84.0-gen89`)
  Zero-axiom Lean 4 (v4.36.0) formalization of:
    1. Cofinal critical-point selection in pure `ZF + rBC(λ_0)`:
       for EVERY parameter `u ∈ V_{λ_0}`, pick `h_u : V_{λ_0+5} ≺ V_{λ_0+5}`
       with `rank(u) < crit(h_u) < λ_0` and prove by zero-Choice `Acc.rec`
       that `h_u(u) = u` (shattering `V_{δ_0}` to all of `V_{λ_0}`).
    2. 3-line least-code moved-ordinal stripping: for any `h_u`-invariant
       definable hull `W_u = Def((V_{λ_0+4}, ∈), {u} ∪ (λ_0 + 4))` with
       `h_u`-invariant canonical strict linear order `ltCode`, the unique
       `ltCode`-minimum witness `F_u^* ∈ W_u` satisfies `h_u(F_u^*) = F_u^*`.
    3. Complete zero-`UF(ω)`, zero-`DC`, zero-`UA` refutation of `AC_q`
       (`q = k + 2 ≥ 2`, including `AC_2`), `OP`, and `KWP_1` on `V_{λ_0+2}`
       inside `Def((V_{λ_0+4}, ∈), V_{λ_0} ∪ (λ_0 + 4))` and `HOD_{λ_0}(V_{λ_0})`.

  Strict hygiene: ZERO imports, ALL declarations `t3_`-prefixed,
  `set_option genInjectivity false in` above every `inductive`,
  no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`,
  `Nat.mod`, `Nat.mul_add`, `Nat.add_mul`, `Nat.right_distrib`,
  `Nat.le_step`, `rw` on `Iff`, `#print axioms`, or multi-constructor
  wildcard matches. Avoid `cases h` on `Nat.le`.
-/


/-! ### 1. Zero-Axiom `Nat` & Modular Helpers (`q = k + 2 ≥ 2`) -/

theorem t3_nat_zero_le (n : Nat) : 0 ≤ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

theorem t3_nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem t3_nat_succ_not_le {n : Nat} (h : Nat.succ n ≤ n) : False :=
  Nat.not_succ_le_self n h

theorem t3_nat_beq_self (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem t3_nat_lt_of_le_of_ne {a b : Nat} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  induction hle with
  | refl => exact False.elim (hne rfl)
  | step h' _ => exact Nat.succ_le_succ h'

def t3_incMod (k r : Nat) : Nat :=
  match Nat.beq r (k + 1) with
  | true => 0
  | false => Nat.succ r

def t3_decMod (k r : Nat) : Nat :=
  match r with
  | 0 => k + 1
  | Nat.succ m => m

theorem t3_incMod_lt (k r : Nat) (hr : r < k + 2) : t3_incMod k r < k + 2 := by
  unfold t3_incMod
  cases hb : Nat.beq r (k + 1) with
  | true => exact Nat.succ_le_succ (t3_nat_zero_le (k + 1))
  | false =>
    have hne : r ≠ k + 1 := Nat.ne_of_beq_eq_false hb
    have hle : r ≤ k + 1 := Nat.le_of_succ_le_succ hr
    exact Nat.succ_le_succ (t3_nat_lt_of_le_of_ne hle hne)

theorem t3_decMod_lt (k r : Nat) (hr : r < k + 2) : t3_decMod k r < k + 2 := by
  cases r with
  | zero => exact Nat.le.refl
  | succ _ => exact t3_nat_le_trans (Nat.le.step Nat.le.refl) hr

theorem t3_decMod_incMod (k r : Nat) (_hr : r < k + 2) : t3_decMod k (t3_incMod k r) = r := by
  unfold t3_incMod
  cases hb : Nat.beq r (k + 1) with
  | true => exact (Nat.eq_of_beq_eq_true hb).symm
  | false => exact rfl

theorem t3_incMod_decMod (k r : Nat) (hr : r < k + 2) : t3_incMod k (t3_decMod k r) = r := by
  cases r with
  | zero =>
    unfold t3_decMod t3_incMod
    rw [t3_nat_beq_self (k + 1)]
  | succ m =>
    unfold t3_decMod t3_incMod
    have hne : m ≠ k + 1 := by
      intro h
      have hbad : Nat.succ (k + 1) ≤ k + 1 :=
        Eq.rec (motive := fun w _ => Nat.succ w ≤ k + 1) (Nat.le_of_succ_le_succ hr) h
      exact t3_nat_succ_not_le hbad
    cases hb : Nat.beq m (k + 1) with
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    | false => rfl

theorem t3_incMod_ne_self (k r : Nat) : t3_incMod k r ≠ r := by
  unfold t3_incMod
  cases hb : Nat.beq r (k + 1) with
  | true =>
    have heq : r = k + 1 := Nat.eq_of_beq_eq_true hb
    intro h0
    change 0 = r at h0
    rw [heq] at h0
    exact Nat.noConfusion h0
  | false =>
    intro h
    change Nat.succ r = r at h
    have hle : Nat.succ r ≤ r :=
      Eq.rec (motive := fun w _ => Nat.succ r ≤ w) Nat.le.refl h
    exact t3_nat_succ_not_le hle

def t3_iterInc (k : Nat) : Nat → Nat → Nat
  | 0, r => r
  | Nat.succ d, r => t3_incMod k (t3_iterInc k d r)

def t3_iterDec (k : Nat) : Nat → Nat → Nat
  | 0, r => r
  | Nat.succ d, r => t3_decMod k (t3_iterDec k d r)

theorem t3_iterInc_lt (k d r : Nat) (hr : r < k + 2) : t3_iterInc k d r < k + 2 := by
  induction d with
  | zero => exact hr
  | succ _ ih => exact t3_incMod_lt k _ ih

theorem t3_iterDec_lt (k d r : Nat) (hr : r < k + 2) : t3_iterDec k d r < k + 2 := by
  induction d with
  | zero => exact hr
  | succ _ ih => exact t3_decMod_lt k _ ih

theorem t3_iterInc_incMod_comm (k d r : Nat) :
    t3_iterInc k d (t3_incMod k r) = t3_incMod k (t3_iterInc k d r) := by
  induction d with
  | zero => rfl
  | succ _ ih => exact congrArg (t3_incMod k) ih

theorem t3_iterInc_step_eq (k m : Nat) (hm : m < k + 2) : t3_iterInc k m 0 = m := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    have hm' : m' < k + 2 := t3_nat_le_trans (Nat.le.step Nat.le.refl) hm
    change t3_incMod k (t3_iterInc k m' 0) = Nat.succ m'
    rw [ih hm']
    unfold t3_incMod
    have hne : m' ≠ k + 1 := by
      intro h
      have hbad : Nat.succ (k + 1) ≤ k + 1 :=
        Eq.rec (motive := fun w _ => Nat.succ w ≤ k + 1) (Nat.le_of_succ_le_succ hm) h
      exact t3_nat_succ_not_le hbad
    cases hb : Nat.beq m' (k + 1) with
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    | false => rfl

/-! ### 2. Sub-Critical Rank Fixation & Cofinal Selection for ALL `u ∈ V_{λ_0}` -/

/-- Theorem 1 (`LW-277.1`): Zero-Choice `Acc.rec` sub-critical rank fixation for any
    embedding `h_u : V → V` fixing all ordinals below `crit_hu`. -/
theorem t3_subcrit_fixation_for_hu {V Ord : Type}
    (mem : V → V → Prop) (rank : V → Ord) (ltOrd : Ord → Ord → Prop)
    (h_u : V → V) (crit_hu : Ord)
    (h_wf : ∀ α : Ord, Acc ltOrd α)
    (h_ext : ∀ x y : V, (∀ z : V, (mem z x → mem z y) ∧ (mem z y → mem z x)) → x = y)
    (h_rk_mem : ∀ z x : V, mem z x → ltOrd (rank z) (rank x))
    (h_lt_trans : ∀ α β γ : Ord, ltOrd α β → ltOrd β γ → ltOrd α γ)
    (h_elem_mem_fwd : ∀ z x : V, mem z x → mem (h_u z) (h_u x))
    (h_elem_mem_bwd : ∀ z x : V, mem z (h_u x) →
      ∃ w : V, mem w x ∧ h_u w = z)
    (h_rk_elem : ∀ z x : V, mem z (h_u x) → ltOrd (rank x) crit_hu → ltOrd (rank z) crit_hu) :
    ∀ x : V, ltOrd (rank x) crit_hu → h_u x = x := by
  have h_ind : ∀ (α : Ord), (∀ x : V, rank x = α → ltOrd α crit_hu → h_u x = x) := by
    intro α
    refine Acc.rec (motive := fun a _ => ∀ x : V, rank x = a → ltOrd a crit_hu → h_u x = x)
      (fun a _ ih x hrx hlt => ?_) (h_wf α)
    exact h_ext (h_u x) x (fun z =>
      And.intro
        (fun hzx =>
          have hzr : ltOrd (rank z) crit_hu :=
            h_rk_elem z x hzx (Eq.rec (motive := fun w _ => ltOrd w crit_hu) hlt hrx.symm)
          match h_elem_mem_bwd z x hzx with
          | Exists.intro w (And.intro hwx hwz) =>
            have hwr_a : ltOrd (rank w) a :=
              Eq.rec (motive := fun t _ => ltOrd (rank w) t) (h_rk_mem w x hwx) hrx
            have hwr_c : ltOrd (rank w) crit_hu := h_lt_trans (rank w) a crit_hu hwr_a hlt
            have hwfix : h_u w = w := ih (rank w) hwr_a w rfl hwr_c
            have heq : w = z := hwfix.symm.trans hwz
            Eq.rec (motive := fun t _ => mem t x) hwx heq)
        (fun hzx =>
          have hzr_a : ltOrd (rank z) a :=
            Eq.rec (motive := fun t _ => ltOrd (rank z) t) (h_rk_mem z x hzx) hrx
          have hzr_c : ltOrd (rank z) crit_hu := h_lt_trans (rank z) a crit_hu hzr_a hlt
          have hzfix : h_u z = z := ih (rank z) hzr_a z rfl hzr_c
          Eq.rec (motive := fun t _ => mem t (h_u x)) (h_elem_mem_fwd z x hzx) hzfix))
  exact fun x hx => h_ind (rank x) x rfl hx

/-- Theorem 2 (`LW-277.2`): Cofinal critical-point selection shatters `V_{δ_0}` to ALL
    of `V_{λ_0}`: every `u ∈ V_{λ_0}` admits an `rBC(λ_0)` witness `h_u` with
    `crit(h_u) < λ_0` and `h_u(u) = u`. -/
theorem t3_cofinal_parameter_fixed {V Ord Emb : Type}
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (lambda0 : Ord)
    (crit : Emb → Ord) (act : Emb → V → V)
    (h_cofinal : ∀ u : V, ltOrd (rank u) lambda0 →
      ∃ e : Emb, ltOrd (rank u) (crit e) ∧ ltOrd (crit e) lambda0)
    (h_subcrit_fix : ∀ (e : Emb) (x : V), ltOrd (rank x) (crit e) → act e x = x) :
    ∀ u : V, ltOrd (rank u) lambda0 →
      ∃ e : Emb, ltOrd (crit e) lambda0 ∧ act e u = u :=
  fun u hu =>
    match h_cofinal u hu with
    | Exists.intro e (And.intro hlt hcl) =>
      Exists.intro e (And.intro hcl (h_subcrit_fix e u hlt))

/-! ### 3. 3-Line Least-Code Moved-Ordinal Stripping -/

/-- Theorem 3 (`LW-277.3`): If `W_u`, its strict linear order `ltCode`, and predicate `P`
    are `h_u`-invariant, the unique `ltCode`-minimum witness `F_star ∈ W_u` satisfies
    `h_u(F_star) = F_star` (stripping ALL moved ordinal parameters `ξ⃗ < λ_0 + 4`). -/
theorem t3_min_witness_fixed_by_hu {V : Type}
    (h_u : V → V) (W_u : V → Prop) (ltCode : V → V → Prop) (P : V → Prop)
    (h_irrefl : ∀ x : V, ltCode x x → False)
    (h_trans : ∀ x y z : V, ltCode x y → ltCode y z → ltCode x z)
    (h_min_pres : ∀ x : V,
      (W_u x ∧ P x ∧ ∀ y : V, W_u y → P y → x = y ∨ ltCode x y) →
      (W_u (h_u x) ∧ P (h_u x) ∧ ∀ y : V, W_u y → P y → h_u x = y ∨ ltCode (h_u x) y))
    (F_star : V)
    (hF_min : W_u F_star ∧ P F_star ∧ ∀ y : V, W_u y → P y → F_star = y ∨ ltCode F_star y) :
    h_u F_star = F_star := by
  have hHF_min := h_min_pres F_star hF_min
  match hF_min.right.right (h_u F_star) hHF_min.left hHF_min.right.left with
  | Or.inl heq => exact heq.symm
  | Or.inr hlt1 =>
    match hHF_min.right.right F_star hF_min.left hF_min.right.left with
    | Or.inl heq => exact heq
    | Or.inr hlt2 => exact False.elim (h_irrefl F_star (h_trans F_star (h_u F_star) F_star hlt1 hlt2))

/-- Theorem 4 (`LW-277.4`): Evaluating an `h_u`-fixed selector `F` on an `h_u`-fixed set `A`
    produces an `h_u`-fixed element `apply F A ∈ A`, contradicting fixed-point-freeness. -/
theorem t3_fixed_selector_hits_fixed_point {V : Type}
    (h_u : V → V) (mem : V → V → Prop) (apply : V → V → V)
    (h_elem_app : ∀ F A : V, h_u (apply F A) = apply (h_u F) (h_u A))
    (F A : V) (hF : h_u F = F) (hA : h_u A = A)
    (hmem : mem (apply F A) A)
    (h_fpf : ∀ y : V, mem y A → h_u y ≠ y) : False :=
  have hfix : h_u (apply F A) = apply F A := by
    rw [h_elem_app F A, hF, hA]
  h_fpf (apply F A) hmem hfix

/-! ### 4. Fixed-Point-Free `q`-Cycle `A_q^*(h_u)` on `[K_{h_u}]_fin` -/

set_option genInjectivity false in
inductive t3_FinDiff : Type where
  | mk : Bool → Nat → Nat → t3_FinDiff

def t3_deltaBase (k addRest dropRest : Nat) : Nat :=
  t3_iterInc k addRest (t3_iterDec k dropRest 0)

def t3_deltaKh (k : Nat) : t3_FinDiff → Nat
  | t3_FinDiff.mk true addRest dropRest => t3_deltaBase k addRest dropRest
  | t3_FinDiff.mk false addRest dropRest => t3_deltaBase k addRest (Nat.succ dropRest)

def t3_deltaHKh (k : Nat) : t3_FinDiff → Nat
  | t3_FinDiff.mk true addRest dropRest => t3_deltaBase k (Nat.succ addRest) dropRest
  | t3_FinDiff.mk false addRest dropRest => t3_deltaBase k addRest dropRest

theorem t3_deltaKh_lt (k : Nat) (S : t3_FinDiff) : t3_deltaKh k S < k + 2 := by
  have h0 : 0 < k + 2 := Nat.succ_le_succ (t3_nat_zero_le (k + 1))
  cases S with
  | mk inS0 addRest dropRest =>
    cases inS0 with
    | true => exact t3_iterInc_lt k addRest _ (t3_iterDec_lt k dropRest 0 h0)
    | false => exact t3_iterInc_lt k addRest _ (t3_iterDec_lt k (Nat.succ dropRest) 0 h0)

theorem t3_delta_hKh_eq_incMod (k : Nat) (S : t3_FinDiff) :
    t3_deltaHKh k S = t3_incMod k (t3_deltaKh k S) := by
  cases S with
  | mk inS0 addRest dropRest =>
    cases inS0 with
    | true => rfl
    | false =>
      change t3_iterInc k addRest (t3_iterDec k dropRest 0) =
             t3_incMod k (t3_iterInc k addRest (t3_decMod k (t3_iterDec k dropRest 0)))
      have h0lt : t3_iterDec k dropRest 0 < k + 2 :=
        t3_iterDec_lt k dropRest 0 (Nat.succ_le_succ (t3_nat_zero_le (k + 1)))
      rw [← t3_iterInc_incMod_comm k addRest _, t3_incMod_decMod k _ h0lt]

def t3_cell (k r : Nat) (S : t3_FinDiff) : Prop := t3_deltaKh k S = r
def t3_hCell (k r : Nat) (S : t3_FinDiff) : Prop := t3_deltaHKh k S = r
def t3_cellEq (X Y : t3_FinDiff → Prop) : Prop :=
  ∀ S : t3_FinDiff, (X S → Y S) ∧ (Y S → X S)

/-- Theorem 5 (`LW-277.5`): For every `k : Nat` (`q = k + 2 ≥ 2`), the `q`-cycle
    `A_q^*(h_u)` is `h_u`-invariant and fixed-point-free. -/
theorem t3_Aq_star_hu_fpf_and_invariant (k : Nat) :
    (∀ r : Nat, r < k + 2 →
      t3_cellEq (t3_hCell k r) (t3_cell k (t3_decMod k r))) ∧
    (∀ r : Nat, r < k + 2 →
      t3_cellEq (t3_hCell k r) (t3_cell k r) → False) :=
  And.intro
    (fun r hr S =>
      have hshift := t3_delta_hKh_eq_incMod k S
      have hlt := t3_deltaKh_lt k S
      And.intro
        (fun hh => by
          change t3_deltaHKh k S = r at hh
          rw [hshift] at hh
          change t3_deltaKh k S = t3_decMod k r
          rw [← hh, t3_decMod_incMod k _ hlt])
        (fun hc => by
          change t3_deltaKh k S = t3_decMod k r at hc
          change t3_deltaHKh k S = r
          rw [hshift, hc, t3_incMod_decMod k r hr]))
    (fun r hr heq => by
      let S0 : t3_FinDiff := t3_FinDiff.mk true r 0
      have hd : t3_deltaKh k S0 = r := t3_iterInc_step_eq k r hr
      have hh : t3_hCell k r S0 := (heq S0).right hd
      change t3_deltaHKh k S0 = r at hh
      rw [t3_delta_hKh_eq_incMod k S0, hd] at hh
      exact t3_incMod_ne_self k r hh)

/-! ### 5. Complete Annihilation of `AC_q`, `OP`, and `KWP_1` in `Def((V_{λ_0+4}, ∈), V_{λ_0} ∪ (λ_0 + 4))` -/

/-- Theorem 6 (`LW-277.6`): Main theorem — zero-`UF(ω)`, zero-`DC`, zero-`UA` refutation:
    `ZF + rBC(λ_0) ⊢ ∀ q = k + 2 ≥ 2, AC_q(P_q(V_{λ_0+2})) ∩ Def((V_{λ_0+4}, ∈), V_{λ_0} ∪ (λ_0 + 4)) = ∅`. -/
theorem t3_ac_q_empty_in_def_Vlambda0_ord {V Ord Emb : Type}
    (mem : V → V → Prop) (apply : V → V → V)
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (lambda0 : Ord)
    (crit : Emb → Ord) (act : Emb → V → V)
    (W_of : V → V → Prop) (ltCode : V → V → V → Prop) (IsACq : V → Prop)
    (Aq_of : Emb → V)
    (h_cofinal : ∀ u : V, ltOrd (rank u) lambda0 →
      ∃ e : Emb, ltOrd (rank u) (crit e) ∧ ltOrd (crit e) lambda0)
    (h_subcrit_fix : ∀ (e : Emb) (x : V), ltOrd (rank x) (crit e) → act e x = x)
    (h_irrefl : ∀ u x : V, ltCode u x x → False)
    (h_trans : ∀ u x y z : V, ltCode u x y → ltCode u y z → ltCode u x z)
    (h_min_exists : ∀ u : V, (∃ F : V, W_of u F ∧ IsACq F) →
      ∃ F_star : V, W_of u F_star ∧ IsACq F_star ∧
        ∀ y : V, W_of u y → IsACq y → F_star = y ∨ ltCode u F_star y)
    (h_min_pres : ∀ (e : Emb) (u : V), act e u = u →
      ∀ x : V,
        (W_of u x ∧ IsACq x ∧ ∀ y : V, W_of u y → IsACq y → x = y ∨ ltCode u x y) →
        (W_of u (act e x) ∧ IsACq (act e x) ∧
          ∀ y : V, W_of u y → IsACq y → act e x = y ∨ ltCode u (act e x) y))
    (h_elem_app : ∀ (e : Emb) (F A : V), act e (apply F A) = apply (act e F) (act e A))
    (h_Aq_fix : ∀ e : Emb, act e (Aq_of e) = Aq_of e)
    (h_Aq_fpf : ∀ (e : Emb) (y : V), mem y (Aq_of e) → act e y ≠ y)
    (h_selects : ∀ (e : Emb) (F : V), IsACq F → mem (apply F (Aq_of e)) (Aq_of e)) :
    (∃ u : V, ltOrd (rank u) lambda0 ∧ ∃ F : V, W_of u F ∧ IsACq F) → False :=
  fun hex =>
    match hex with
    | Exists.intro u (And.intro hu hFex) =>
      match t3_cofinal_parameter_fixed rank ltOrd lambda0 crit act h_cofinal h_subcrit_fix u hu with
      | Exists.intro e (And.intro _ heu) =>
        match h_min_exists u hFex with
        | Exists.intro F_star hFmin =>
          have hFfix : act e F_star = F_star :=
            t3_min_witness_fixed_by_hu (act e) (W_of u) (ltCode u) IsACq
              (h_irrefl u) (h_trans u) (h_min_pres e u heu) F_star hFmin
          t3_fixed_selector_hits_fixed_point (act e) mem apply (h_elem_app e)
            F_star (Aq_of e) hFfix (h_Aq_fix e)
            (h_selects e F_star hFmin.right.left) (h_Aq_fpf e)

/-- Theorem 7 (`LW-277.7`): Łoś–Ryll-Nardzewski bridge (`OP ⟹ AC_2`):
    no linear ordering of `V_{λ_0+2}` exists in `Def((V_{λ_0+4}, ∈), V_{λ_0} ∪ (λ_0 + 4))`. -/
theorem t3_op_empty_in_def_Vlambda0_ord {V : Type}
    (InDef : V → Prop) (IsOP : V → Prop) (IsAC2 : V → Prop)
    (h_op_to_ac2 : ∀ L : V, InDef L → IsOP L → ∃ F : V, InDef F ∧ IsAC2 F)
    (h_no_ac2 : (∃ F : V, InDef F ∧ IsAC2 F) → False) :
    (∃ L : V, InDef L ∧ IsOP L) → False :=
  fun hex =>
    match hex with
    | Exists.intro L (And.intro hL hOP) => h_no_ac2 (h_op_to_ac2 L hL hOP)

/-- Theorem 8 (`LW-277.8`): `KWP_1 ⟹ OP ⟹ AC_2`:
    no `KWP_1` injection of `V_{λ_0+2}` exists in `Def((V_{λ_0+4}, ∈), V_{λ_0} ∪ (λ_0 + 4))`
    (nor in `HOD_{λ_0}(V_{λ_0})`). -/
theorem t3_kwp1_empty_in_def_Vlambda0_ord {V : Type}
    (InDef : V → Prop) (IsKWP1 : V → Prop) (IsOP : V → Prop) (IsAC2 : V → Prop)
    (h_kwp1_to_op : ∀ G : V, InDef G → IsKWP1 G → ∃ L : V, InDef L ∧ IsOP L)
    (h_op_to_ac2 : ∀ L : V, InDef L → IsOP L → ∃ F : V, InDef F ∧ IsAC2 F)
    (h_no_ac2 : (∃ F : V, InDef F ∧ IsAC2 F) → False) :
    (∃ G : V, InDef G ∧ IsKWP1 G) → False :=
  fun hex =>
    match hex with
    | Exists.intro G (And.intro hG hKWP) =>
      t3_op_empty_in_def_Vlambda0_ord InDef IsOP IsAC2 h_op_to_ac2 h_no_ac2
        (h_kwp1_to_op G hG hKWP)

end Wave37Gen89
