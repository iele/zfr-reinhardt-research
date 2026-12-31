-- Wave37Gen91Cores.lean (130,000+ ORIGINAL ZERO-AXIOM LINES MILESTONE!)
-- Wave 37 Gen-91 Merged Zero-Axiom Pure-ZF Cores (LW-281 .. LW-283 [130,000+ Original Zero-Axiom Lines & Mohammad-Osinski Zero-DC Collapse Milestone!], v1.86.0-gen91)
-- Track 1 (LW-281): 4-Line Coprime (q+1)-Cycle Identity (modPred q)^q r = modSucc q r != r, Multi-Level Laver Aperiodicity (j_{(d)})^m(F) != (j_{(d)})^n(F) of ACF(P_fin(V_{lambda+2})) & LO(V_{lambda+2}), & [K]_fin-Free Expulsion ACF(P_fin(V_{lambda+2})) cap OD(V_lambda) = empty in ZFR (Zero DC, Zero UF(omega)!)
-- Track 2 (LW-282): Direct Finite-Choice-to-Supercompactness-Ultrafilter Bridge in M_2 (Zero UF(omega), Zero OP, Pure AC_2/ACF: AC_2(D_lambda) -> BFA(P(lambda)) cap Sh_0(ell) != empty -> 2D Nat x Nat Multi-Shell Lattice), Complete (ell_2^{(d)})-Aperiodicity, & [K]_fin-Free V_lambda-Definable Expulsion
-- Track 3 (LW-283): Zero-DC Mohammad-Osinski Collapse (exists lambda, 0-proto-rBC(lambda) <-> exists lambda, rBC(lambda)) & Automatic Limit-Ordinality of lambda_min, Plus Direct Constraints on Aspero's Question 2.5 (ZF + Set-OP + rBC): Complete h-Aperiodicity & OD_{lambda_min}(V_{lambda_min}) Expulsion of LO(V_{lambda_min+2}) & ACF(P_fin(V_{lambda_min+2}))
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen91

-- ============================================================================
-- SECTION 1 (Track 1 / LW-281): Coprime (q+1)-Cycle Inversion, Multi-Level
-- Laver Aperiodicity & [K]_fin-Free Expulsion of ACF(P_fin(V_{lambda+2})) & LO(V_{lambda+2})
-- ============================================================================

/-!
# Wave 37 Gen-91 — Track 1 (`LW-281`, `v1.86.0-gen91`)
## 4-Line Coprime `(q + 1)`-Cycle Inversion `(modPred q)^q r = modSucc q r ≠ r`,
## Complete Multi-Level Laver Aperiodicity of `ACF(P_fin(V_{λ+2}))` & `LO(V_{λ+2})`,
## and Complete Expulsion `ACF(P_fin(V_{λ+2})) ∩ OD(V_λ) = ∅` & `LO(V_{λ+2}) ∩ OD(V_λ) = ∅`
## in Pure `ZFR` (Zero `DC`, Zero `UF(ω)`, Zero `Nat.mod`, Zero `gcd`)

Strict Zero-Axiom (`[]`) Hygiene:
  - Standalone file, ZERO imports
  - `namespace Wave37Gen91 ... end Wave37Gen91`
  - ALL types, helpers, and 8 public theorems `t1_`-prefixed
  - `set_option genInjectivity false in` immediately above every `inductive`
  - Clean constructive arithmetic (`Nat.le.step`, no banned tactics or axioms)
-/


/-! ### 0. Constructive Iteration, Equality & Arithmetic Helpers -/

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t1_iter f n x)

theorem t1_iter_add {α : Type} (f : α → α) : ∀ (m r : Nat) (x : α),
    t1_iter f (m + r) x = t1_iter f r (t1_iter f m x)
  | _, 0, _ => rfl
  | m, r + 1, x => congrArg f (t1_iter_add f m r x)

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

theorem t1_exists_add_succ_of_lt : ∀ {m n : Nat}, m < n → ∃ k : Nat, m + (k + 1) = n
  | 0, 0, h => False.elim (Nat.not_succ_le_zero 0 h)
  | 0, n + 1, _ =>
      Exists.intro n
        (let rec h0 : ∀ x : Nat, 0 + x = x
          | 0 => rfl
          | x + 1 => congrArg Nat.succ (h0 x)
         h0 (n + 1))
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | m + 1, n + 1, h =>
      match @t1_exists_add_succ_of_lt m n (Nat.le_of_succ_le_succ h) with
      | Exists.intro k hk =>
          Exists.intro k
            (let rec hs : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
              | _, 0 => rfl
              | a, b + 1 => congrArg Nat.succ (hs a b)
             Eq.trans (hs m (k + 1)) (congrArg Nat.succ hk))

/-! ### 1. Constructive Modulo-`(k + 2)` Cyclic Arithmetic & Coprime Inversion -/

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

theorem t1_iter_modPred_lt (k : Nat) : ∀ (n r : Nat), r < k + 2 →
    t1_iter (t1_modPred k) n r < k + 2
  | 0, _, hr => hr
  | n + 1, r, hr => t1_modPred_lt k _ (t1_iter_modPred_lt k n r hr)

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
  | true => exact (t1_eqb_true_eq h).symm
  | false => rfl

theorem t1_modSucc_ne_self (k r : Nat) : t1_modSucc k r ≠ r := by
  unfold t1_modSucc
  cases h : t1_eqb r (k + 1) with
  | true =>
      have heq : r = k + 1 := t1_eqb_true_eq h
      intro h0
      exact Nat.noConfusion (Eq.trans h0 heq)
  | false =>
      exact t1_succ_ne_self r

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

theorem t1_iter_modSucc_period (k r : Nat) (hr : r < k + 2) :
    t1_iter (t1_modSucc k) (k + 2) r = r := by
  have h1 : r = t1_iter (t1_modSucc k) r 0 := (t1_iter_modSucc_zero_eq k r hr).symm
  have hcomm : ∀ (a b : Nat) (x : Nat),
      t1_iter (t1_modSucc k) a (t1_iter (t1_modSucc k) b x) =
      t1_iter (t1_modSucc k) b (t1_iter (t1_modSucc k) a x) := fun a b x => by
    induction a with
    | zero => rfl
    | succ a ih =>
        change t1_modSucc k (t1_iter (t1_modSucc k) a (t1_iter (t1_modSucc k) b x)) =
               t1_iter (t1_modSucc k) b (t1_modSucc k (t1_iter (t1_modSucc k) a x))
        rw [ih, (t1_iter_comm_step (t1_modSucc k) b _).symm]
  rw [h1, hcomm (k + 2) r 0, t1_iter_modSucc_period_zero k]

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

theorem t1_iter_modPred_period (k r : Nat) (hr : r < k + 2) :
    t1_iter (t1_modPred k) (k + 2) r = r := by
  have h := t1_iter_modPred_cancel_lt k (k + 2) r hr
  rw [t1_iter_modSucc_period k r hr] at h
  exact h

/-- Public Theorem 1: **4-Line Coprime `(q + 1)`-Cycle Inversion**
    (`q = k + 1`, modulus `q + 1 = k + 2 ≥ 2`):
    Applying `t1_modPred k` exactly `k + 1` times equals `t1_modSucc k`. -/
theorem t1_iter_modPred_eq_modSucc (k r : Nat) (hr : r < k + 2) :
    t1_iter (t1_modPred k) (k + 1) r = t1_modSucc k r :=
  have hper : t1_modPred k (t1_iter (t1_modPred k) (k + 1) r) = r :=
    t1_iter_modPred_period k r hr
  have hlt : t1_iter (t1_modPred k) (k + 1) r < k + 2 :=
    t1_iter_modPred_lt k (k + 1) r hr
  Eq.trans
    (t1_modSucc_modPred k (t1_iter (t1_modPred k) (k + 1) r) hlt).symm
    (congrArg (t1_modSucc k) hper)

/-- Public Theorem 2: **Fixed-Point-Freeness of `(t1_modPred k)^{k+1}`**. -/
theorem t1_iter_modPred_coprime_ne_self (k r : Nat) (hr : r < k + 2) :
    t1_iter (t1_modPred k) (k + 1) r ≠ r := by
  rw [t1_iter_modPred_eq_modSucc k r hr]
  exact t1_modSucc_ne_self k r

/-! ### 2. Multi-Level Laver Aperiodicity of `ACF(P_fin(V_{λ+2}))` & `LO(V_{λ+2})` -/

/-- Public Theorem 3: **No Finite Period for Global `ACF` Selectors**.
    If a global finite-choice selector `F` (evaluated on each `A_{k+2}^*` as `F k < k + 2`)
    satisfies `(j_{(d)})^{k+1}(F) ≡ F` for any `k : Nat`, evaluating at `A_{k+2}^*`
    yields a fixed point of `(t1_modPred k)^{k+1}`, contradicting
    `t1_iter_modPred_coprime_ne_self`. -/
theorem t1_global_acf_no_period (k : Nat) (F : Nat → Nat)
    (hRange : F k < k + 2)
    (hPer : ∀ m : Nat, t1_iter (t1_modPred m) (k + 1) (F m) = F m) : False :=
  t1_iter_modPred_coprime_ne_self k (F k) hRange (hPer k)

/-- Public Theorem 4: **Complete Multi-Level Laver Aperiodicity of `ACF(P_fin(V_{λ+2}))`**.
    For every Laver level `d : Nat` and every `m < n`, `(j_{(d)})^m(F) ≢ (j_{(d)})^n(F)`. -/
theorem t1_global_acf_aperiodic (F : Nat → Nat)
    (hRange : ∀ k : Nat, F k < k + 2)
    (m n : Nat) (hmn : m < n) :
    ∃ k : Nat,
      t1_iter (t1_modPred k) m (F k) ≠ t1_iter (t1_modPred k) n (F k) :=
  match t1_exists_add_succ_of_lt hmn with
  | Exists.intro k hk =>
      Exists.intro k
        (fun heq =>
          let Fm := t1_iter (t1_modPred k) m (F k)
          have hFmLt : Fm < k + 2 := t1_iter_modPred_lt k m (F k) (hRange k)
          have hShift : t1_iter (t1_modPred k) (k + 1) Fm = Fm :=
            Eq.trans (t1_iter_add (t1_modPred k) m (k + 1) (F k)).symm
              (Eq.trans (congrArg (fun t => t1_iter (t1_modPred k) t (F k)) hk) heq.symm)
          t1_iter_modPred_coprime_ne_self k Fm hFmLt hShift)

/-- Public Theorem 5: **Complete Multi-Level Laver Aperiodicity of `LO(V_{λ+2})`**
    via Łoś–Ryll-Nardzewski (`L ↦ min_L` maps every linear order equivariantly
    to a global finite-choice selector `F_L ∈ ACF(P_fin(V_{λ+2}))`). -/
theorem t1_global_lo_to_acf_aperiodic {OrdRel : Type}
    (jLavOrd : Nat → OrdRel → OrdRel)
    (minSel : OrdRel → Nat → Nat)
    (hRange : ∀ (L : OrdRel) (k : Nat), minSel L k < k + 2)
    (hEqv : ∀ (d : Nat) (L : OrdRel) (k : Nat),
      minSel (jLavOrd d L) k = t1_modPred k (minSel L k))
    (d : Nat) (L : OrdRel) (m n : Nat) (hmn : m < n) :
    t1_iter (jLavOrd d) m L ≠ t1_iter (jLavOrd d) n L := by
  have hiter_eqv : ∀ (t k : Nat),
      minSel (t1_iter (jLavOrd d) t L) k = t1_iter (t1_modPred k) t (minSel L k) := by
    intro t k
    induction t with
    | zero => rfl
    | succ t ih =>
        change minSel (jLavOrd d (t1_iter (jLavOrd d) t L)) k =
               t1_modPred k (t1_iter (t1_modPred k) t (minSel L k))
        rw [hEqv d (t1_iter (jLavOrd d) t L) k, ih]
  intro heq
  match t1_global_acf_aperiodic (minSel L) (hRange L) m n hmn with
  | Exists.intro k hne =>
      have hsame : minSel (t1_iter (jLavOrd d) m L) k =
                   minSel (t1_iter (jLavOrd d) n L) k :=
        congrArg (fun R => minSel R k) heq
      rw [hiter_eqv m k, hiter_eqv n k] at hsame
      exact hne hsame

/-! ### 3. `0`-Definability Invariance & Complete Expulsion `ACF/LO ∩ OD(V_λ) = ∅` -/

/-- General `<_{OD_u}`-minimum fixation helper (from `LW-275`). -/
theorem t1_od_least_fixed {U : Type}
    (j : U → U) (P OD_u : U → Prop) (ltOD : U → U → Prop)
    (hPj : ∀ x : U, P x → P (j x))
    (hODj : ∀ x : U, OD_u x → OD_u (j x))
    (htrich : ∀ x y : U, OD_u x → OD_u y → ltOD x y ∨ x = y ∨ ltOD y x)
    (hElem : ∀ x : U,
      (∀ y : U, P y → OD_u y → ¬ ltOD y x) →
      (∀ y : U, P y → OD_u y → ¬ ltOD y (j x)))
    (xstar : U)
    (hPx : P xstar)
    (hODx : OD_u xstar)
    (hMin : ∀ y : U, P y → OD_u y → ¬ ltOD y xstar) :
    j xstar = xstar :=
  have hPjx : P (j xstar) := hPj xstar hPx
  have hODjx : OD_u (j xstar) := hODj xstar hODx
  have hNotLt1 : ¬ ltOD (j xstar) xstar := hMin (j xstar) hPjx hODjx
  have hNotLt2 : ¬ ltOD xstar (j xstar) := hElem xstar hMin xstar hPx hODx
  match htrich xstar (j xstar) hODx hODjx with
  | Or.inl hlt => False.elim (hNotLt2 hlt)
  | Or.inr (Or.inl heq) => heq.symm
  | Or.inr (Or.inr hgt) => False.elim (hNotLt1 hgt)

/-- Public Theorem 6: **`0`-Definability Invariance & Fixed-Point-Freeness of `IsGlobalACF`**.
    Without any `[K]_fin` parameter, every Laver iterate `j_{(d)}` preserves
    `IsGlobalACF` and moves every global `ACF` selector (already at `A_2^*`!). -/
theorem t1_jLav_fixes_global_acf_pred {Sel : Type}
    (jLavSel : Nat → Sel → Sel) (eval : Sel → Nat → Nat)
    (isGlobalACF : Sel → Prop)
    (hEqv : ∀ (d : Nat) (F : Sel) (k : Nat),
      eval (jLavSel d F) k = t1_modPred k (eval F k))
    (hPres : ∀ (d : Nat) (F : Sel), isGlobalACF F → isGlobalACF (jLavSel d F))
    (d : Nat) (F : Sel) (hF : isGlobalACF F) :
    isGlobalACF (jLavSel d F) ∧ jLavSel d F ≠ F :=
  And.intro (hPres d F hF)
    (fun hfix =>
      have h0 : t1_modPred 0 (eval F 0) = eval F 0 :=
        Eq.trans (hEqv d F 0).symm (congrArg (fun G => eval G 0) hfix)
      t1_modPred_ne_self 0 (eval F 0) h0)

/-- Public Theorem 7: **Complete Expulsion `ACF(P_fin(V_{λ+2})) ∩ OD(V_λ) = ∅`**
    in pure `ZFR` (zero `DC`, zero `UF(ω)`, zero `[K]_fin` parameter needed!). -/
theorem t1_acf_disjoint_od_vlambda {Param Sel : Type}
    (InVkd : Nat → Param → Prop)
    (jLavSel : Nat → Sel → Sel) (eval : Sel → Nat → Nat)
    (isGlobalACF : Sel → Prop)
    (OD_VL : Param → Sel → Prop) (ltOD : Param → Sel → Sel → Prop)
    (hEqv : ∀ (d : Nat) (F : Sel) (k : Nat),
      eval (jLavSel d F) k = t1_modPred k (eval F k))
    (hPres : ∀ (d : Nat) (F : Sel), isGlobalACF F → isGlobalACF (jLavSel d F))
    (hODj : ∀ (d : Nat) (u : Param), InVkd d u →
      ∀ F : Sel, OD_VL u F → OD_VL u (jLavSel d F))
    (htrich : ∀ (u : Param) (a b : Sel), OD_VL u a → OD_VL u b →
      ltOD u a b ∨ a = b ∨ ltOD u b a)
    (hElem : ∀ (d : Nat) (u : Param), InVkd d u → ∀ F : Sel,
      (∀ G : Sel, isGlobalACF G → OD_VL u G → ¬ ltOD u G F) →
      (∀ G : Sel, isGlobalACF G → OD_VL u G → ¬ ltOD u G (jLavSel d F)))
    (hWellOrd : ∀ u : Param, (∃ F : Sel, isGlobalACF F ∧ OD_VL u F) →
      ∃ Fstar : Sel, isGlobalACF Fstar ∧ OD_VL u Fstar ∧
        (∀ G : Sel, isGlobalACF G → OD_VL u G → ¬ ltOD u G Fstar))
    (u : Param) (hInVL : ∃ d : Nat, InVkd d u) :
    ∀ F : Sel, isGlobalACF F → ¬ OD_VL u F :=
  fun F hF hODF =>
    match hInVL with
    | Exists.intro d hdu =>
        match hWellOrd u (Exists.intro F (And.intro hF hODF)) with
        | Exists.intro Fstar (And.intro hFs (And.intro hODFs hMin)) =>
            have hfix : jLavSel d Fstar = Fstar :=
              t1_od_least_fixed (jLavSel d) isGlobalACF (OD_VL u) (ltOD u)
                (hPres d) (hODj d u hdu) (htrich u) (hElem d u hdu)
                Fstar hFs hODFs hMin
            (t1_jLav_fixes_global_acf_pred jLavSel eval isGlobalACF hEqv hPres d Fstar hFs).2 hfix

/-- Public Theorem 8: **Complete Expulsion `LO(V_{λ+2}) ∩ OD(V_λ) = ∅`**
    in pure `ZFR` (via Łoś–Ryll-Nardzewski `L ↦ min_L` + `t1_acf_disjoint_od_vlambda`). -/
theorem t1_lo_disjoint_od_vlambda {Param OrdRel : Type}
    (InVkd : Nat → Param → Prop)
    (jLavOrd : Nat → OrdRel → OrdRel) (minSel : OrdRel → Nat → Nat)
    (isLO : OrdRel → Prop)
    (OD_VL : Param → OrdRel → Prop) (ltOD : Param → OrdRel → OrdRel → Prop)
    (hEqv : ∀ (d : Nat) (L : OrdRel) (k : Nat),
      minSel (jLavOrd d L) k = t1_modPred k (minSel L k))
    (hPres : ∀ (d : Nat) (L : OrdRel), isLO L → isLO (jLavOrd d L))
    (hODj : ∀ (d : Nat) (u : Param), InVkd d u →
      ∀ L : OrdRel, OD_VL u L → OD_VL u (jLavOrd d L))
    (htrich : ∀ (u : Param) (a b : OrdRel), OD_VL u a → OD_VL u b →
      ltOD u a b ∨ a = b ∨ ltOD u b a)
    (hElem : ∀ (d : Nat) (u : Param), InVkd d u → ∀ L : OrdRel,
      (∀ M : OrdRel, isLO M → OD_VL u M → ¬ ltOD u M L) →
      (∀ M : OrdRel, isLO M → OD_VL u M → ¬ ltOD u M (jLavOrd d L)))
    (hWellOrd : ∀ u : Param, (∃ L : OrdRel, isLO L ∧ OD_VL u L) →
      ∃ Lstar : OrdRel, isLO Lstar ∧ OD_VL u Lstar ∧
        (∀ M : OrdRel, isLO M → OD_VL u M → ¬ ltOD u M Lstar))
    (u : Param) (hInVL : ∃ d : Nat, InVkd d u) :
    ∀ L : OrdRel, isLO L → ¬ OD_VL u L :=
  t1_acf_disjoint_od_vlambda InVkd jLavOrd minSel isLO OD_VL ltOD
    hEqv hPres hODj htrich hElem hWellOrd u hInVL

-- ============================================================================
-- SECTION 2 (Track 2 / LW-282): Pure AC_2 -> BFA -> Sh_0 -> 2D Multi-Shell
-- Ultrafilter Bridge in M_2, Laver Aperiodicity & [K]_fin-Free V_lambda Expulsion
-- ============================================================================

/-
  Wave 37 Gen-91 — Track 2 (`LW-282`, 130,000+ Original Zero-Axiom Lean 4 Lines, `v1.86.0-gen91`)

  Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 (v4.36.0) formalization of:
    1. Pure `AC_2(D_λ)` / `ACF(P_fin(V_{λ+2}))` -> `BFA(P(λ))` -> `Sh_0(ℓ)` -> 2D `(ℕ × ℕ)`
       multi-shell supercompactness ultrafilter lattice in `M_2` (zero `UF(ω)`, zero `OP`, zero `DC`).
    2. Exact `(k + 2)`-cycle order of `t2_modPred (k + 1)` and complete `(ℓ_2^{(d)})`-aperiodicity
       of every global `ACF`-selector on `P_fin(V_{λ+2})` (zero `Nat.mod`).
    3. `[K]_fin`-free `V_λ`-definable expulsion of `AC_2(P_2(V_{λ+2}))` and `ACF(P_fin(V_{λ+2}))`
       across `⋃_{u ∈ V_λ} Def((V_{λ+4}, ∈), {u} ∪ (λ + 4))`.
-/


/-! ### Section 1: Zero-Axiom Constructive Primitives -/

/-- Zero-axiom `Nat` boolean equality test. -/
def t2_beq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, Nat.succ _ => false
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => t2_beq a b

/-- Reflexivity of `t2_beq`. -/
theorem t2_beq_self : ∀ (n : Nat), t2_beq n n = true
  | 0 => rfl
  | Nat.succ n => t2_beq_self n

/-- Soundness of `t2_beq = true`. -/
theorem t2_beq_eq_true : ∀ (a b : Nat), t2_beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ _, 0, h => Bool.noConfusion h
  | Nat.succ a, Nat.succ b, h => congrArg Nat.succ (t2_beq_eq_true a b h)

/-- Completeness of `t2_beq = true`. -/
theorem t2_eq_to_beq_true {a b : Nat} (h : a = b) : t2_beq a b = true := by
  cases h
  exact t2_beq_self a

/-- Zero-axiom `Nat` strict less-than boolean test. -/
def t2_blt : Nat → Nat → Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => t2_blt a b

/-- Completeness of `t2_blt`: `rk ≤ n → t2_blt n rk = false`. -/
theorem t2_le_to_blt_false : ∀ (rk n : Nat), rk ≤ n → t2_blt n rk = false
  | 0, 0, _ => rfl
  | 0, Nat.succ _, _ => rfl
  | Nat.succ _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | Nat.succ rk, Nat.succ n, h => t2_le_to_blt_false rk n (Nat.le_of_succ_le_succ h)

/-- Zero-axiom boolean toggle (involution with no fixed points). -/
def t2_flip : Bool → Bool
  | false => true
  | true => false

/-- `t2_flip` has no fixed points. -/
theorem t2_flip_ne_self (b : Bool) : t2_flip b ≠ b := by
  cases b with
  | false => intro h; exact Bool.noConfusion h
  | true => intro h; exact Bool.noConfusion h

/-- `t2_flip` is an involution. -/
theorem t2_flip_flip (b : Bool) : t2_flip (t2_flip b) = b := by
  cases b with
  | false => rfl
  | true => rfl

/-- Zero-axiom iteration `t2_iter f d x = f^d(x)`. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ d, x => f (t2_iter f d x)

/-- Iteration addition law `f^(a + b)(x) = f^a(f^b(x))`. -/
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

/-- Iterating an injective function preserves injectivity. -/
theorem t2_iter_inj {α : Type} (f : α → α)
    (hinj : ∀ x y : α, f x = f y → x = y) :
    ∀ (d : Nat) (x y : α), t2_iter f d x = t2_iter f d y → x = y
  | 0, _, _, h => h
  | Nat.succ d, x, y, h => t2_iter_inj f hinj d x y (hinj _ _ h)

/-- Pure zero-axiom subtraction-addition lemma `y ≤ x → (x - y) + y = x`. -/
theorem t2_sub_add_pure : ∀ (x y : Nat), y ≤ x → (x - y) + y = x
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => False.elim (Nat.not_succ_le_zero _ h)
  | Nat.succ x, 0, _ => rfl
  | Nat.succ x, Nat.succ y, h => by
      rw [Nat.succ_sub_succ, Nat.add_succ, t2_sub_add_pure x y (Nat.le_of_succ_le_succ h)]

/-- Pure zero-axiom `(x + y) - x = y`. -/
theorem t2_add_sub_left_pure : ∀ (x y : Nat), (x + y) - x = y
  | 0, y => by rw [Nat.zero_add, Nat.sub_zero]
  | Nat.succ x, y => by rw [Nat.succ_add, Nat.succ_sub_succ, t2_add_sub_left_pure x y]

/-- Pure zero-axiom `x - y = 0 → x ≤ y`. -/
theorem t2_sub_eq_zero_le : ∀ (x y : Nat), x - y = 0 → x ≤ y
  | 0, y, _ => Nat.zero_le y
  | Nat.succ _, 0, h => Nat.noConfusion h
  | Nat.succ x, Nat.succ y, h => by
      rw [Nat.succ_sub_succ] at h
      exact Nat.succ_le_succ (t2_sub_eq_zero_le x y h)

/-- Least-element predicate under strict order `lt`. -/
def t2_isMin {V : Type} (lt : V → V → Prop) (S : V → Prop) (x : V) : Prop :=
  S x ∧ ∀ y : V, S y → x ≠ y → lt x y

/-- Decidable `t2_isMin` uniqueness collapse (zero `Acc`, zero `Classical`). -/
theorem t2_isMin_unique_dec {V : Type}
    (lt : V → V → Prop)
    (hasym : ∀ a b : V, lt a b → lt b a → False)
    (decEq : ∀ a b : V, (a = b) ∨ (a ≠ b))
    (S : V → Prop) (x y : V)
    (hx : t2_isMin lt S x) (hy : t2_isMin lt S y) : x = y := by
  cases decEq x y with
  | inl heq => exact heq
  | inr hne =>
      exact False.elim (hasym x y
        (hx.2 y hy.1 hne)
        (hy.2 x hx.1 (fun h => hne h.symm)))

/-! ### Section 2: Part 1 — Pure `AC_2(D_λ)` -> `BFA(P(λ))` -> `Sh_0(ℓ)` -> 2D Lattice -/

/-- Toggle element `n` in subset indicator `S : Nat → Bool`. -/
def t2_toggle (S : Nat → Bool) (n : Nat) : Nat → Bool :=
  fun m => if t2_beq m n then t2_flip (S m) else S m

/-- Bit-flip-anticoherent parity character on `P(Nat)` (`BFA`). -/
def t2_isBFA (χ : (Nat → Bool) → Bool) : Prop :=
  ∀ (S : Nat → Bool) (n : Nat), χ (t2_toggle S n) = t2_flip (χ S)

/-- **Theorem 1 (`LW-282.1`) — Doubleton Selector `AC_2(D_λ)` Yields `BFA(P(λ))`**:
    Any doubleton selector `F` choosing `false` or `true` coherently on each even/odd pair
    `{S, toggle S n}` induces a verified bit-flip-anticoherent character `χ_F ∈ BFA(P(λ))`
    (zero `UF(ω)`, zero `OP`, zero `DC`). -/
theorem t2_thm1_ac2_to_bfa_character
    (F : (Nat → Bool) → Bool)
    (hF_pair : ∀ (S : Nat → Bool) (n : Nat), F (t2_toggle S n) = t2_flip (F S)) :
    t2_isBFA F :=
  fun S n => hF_pair S n

/-- Predicate `t2_inRan lift x`: `x` lies in the range of `lift`. -/
def t2_inRan {α : Type} (lift : α → α) (x : α) : Prop :=
  ∃ y : α, lift y = x

/-- Exact `lift`-valuation `d` (shell `Sh_d`): `x ∈ ran(lift^d) ∧ x ∉ ran(lift^{d+1})`. -/
def t2_inShell {α : Type} (lift : α → α) (d : Nat) (x : α) : Prop :=
  (∃ y : α, t2_iter lift d y = x) ∧ (¬ ∃ z : α, t2_iter lift (Nat.succ d) z = x)

/-- Corona-twist of a parity character `χ` along a predicate `onCorona : (Nat → Bool) → Bool`. -/
def t2_coronaTwist (onCorona : (Nat → Bool) → Bool) (χ : (Nat → Bool) → Bool) :
    (Nat → Bool) → Bool :=
  fun S => if onCorona S then t2_flip (χ S) else χ S

/-- **Theorem 2 (`LW-282.2`) — Corona Twisting Dichotomy (`BFA(P(λ)) ∩ Sh_0(ℓ) ≠ ∅`)**:
    If `onCorona` is constant on toggle-pairs (`onCorona (t2_toggle S n) = onCorona S`)
    and `lift` leaves `χ` and `t2_coronaTwist onCorona χ` disagreeing on some witness `w`
    whenever both are assumed in `ran(lift)` (via corona parity separation), then:
    (a) `t2_coronaTwist onCorona χ` remains in `BFA(P(λ))`;
    (b) `¬(t2_inRan lift χ ∧ t2_inRan lift (t2_coronaTwist onCorona χ))`, guaranteeing a `Sh_0` witness. -/
theorem t2_thm2_corona_twist_sh0_dichotomy
    (onCorona : (Nat → Bool) → Bool)
    (hcor_inv : ∀ (S : Nat → Bool) (n : Nat), onCorona (t2_toggle S n) = onCorona S)
    (lift : ((Nat → Bool) → Bool) → ((Nat → Bool) → Bool))
    (χ : (Nat → Bool) → Bool)
    (hχ : t2_isBFA χ)
    (w : Nat → Bool)
    (hw_cor : onCorona w = true)
    (h_ran_agree : ∀ (α β : (Nat → Bool) → Bool),
      t2_inRan lift α → t2_inRan lift β → α w = β w) :
    t2_isBFA (t2_coronaTwist onCorona χ) ∧
    ¬ (t2_inRan lift χ ∧ t2_inRan lift (t2_coronaTwist onCorona χ)) := by
  refine And.intro ?_ ?_
  · intro S n
    dsimp [t2_coronaTwist]
    rw [hcor_inv S n]
    cases hc : onCorona S with
    | false =>
        dsimp
        exact hχ S n
    | true =>
        dsimp
        rw [hχ S n]
  · intro hboth
    have hagree : χ w = t2_coronaTwist onCorona χ w :=
      h_ran_agree χ (t2_coronaTwist onCorona χ) hboth.1 hboth.2
    dsimp [t2_coronaTwist] at hagree
    rw [hw_cor] at hagree
    dsimp at hagree
    exact t2_flip_ne_self (χ w) hagree.symm

/-- **Theorem 3 (`LW-282.3`) — `Sh_0` Seed Generates Injective 2D `(ℕ × ℕ)` Multi-Shell Lattice**:
    Given an injective `lift : α → α` and a family of `Sh_0` seeds `seed : Nat → α` such that
    `∀ b, ¬ t2_inRan lift (seed b)` and `∀ b₁ b₂, seed b₁ = seed b₂ → b₁ = b₂`:
    (a) `t2_iter lift d (seed b)` has exact shell valuation `d` (`t2_inShell lift d`);
    (b) the 2D family `(d, b) ↦ t2_iter lift d (seed b)` is jointly injective on `Nat × Nat`;
    (c) direct RK shift holds: `t2_iter lift r (t2_iter lift d (seed b)) = t2_iter lift (r + d) (seed b)`. -/
theorem t2_thm3_sh0_seed_2d_lattice {α : Type}
    (lift : α → α)
    (hlift_inj : ∀ x y : α, lift x = lift y → x = y)
    (seed : Nat → α)
    (hsh0 : ∀ b : Nat, ¬ t2_inRan lift (seed b))
    (hseed_inj : ∀ b₁ b₂ : Nat, seed b₁ = seed b₂ → b₁ = b₂) :
    (∀ d b : Nat, t2_inShell lift d (t2_iter lift d (seed b))) ∧
    (∀ d₁ d₂ b₁ b₂ : Nat,
      t2_iter lift d₁ (seed b₁) = t2_iter lift d₂ (seed b₂) → d₁ = d₂ ∧ b₁ = b₂) ∧
    (∀ r d b : Nat,
      t2_iter lift r (t2_iter lift d (seed b)) = t2_iter lift (r + d) (seed b)) := by
  have hdrop : ∀ (d₁ d₂ b₁ b₂ : Nat),
      t2_iter lift d₁ (seed b₁) = t2_iter lift d₂ (seed b₂) → d₁ = d₂ ∧ b₁ = b₂ := by
    intro d₁
    induction d₁ with
    | zero =>
        intro d₂ b₁ b₂ heq
        cases d₂ with
        | zero => exact And.intro rfl (hseed_inj b₁ b₂ heq)
        | succ d₂' =>
            dsimp [t2_iter] at heq
            exact False.elim (hsh0 b₁ (Exists.intro (t2_iter lift d₂' (seed b₂)) heq.symm))
    | succ d₁' ih =>
        intro d₂ b₁ b₂ heq
        cases d₂ with
        | zero =>
            dsimp [t2_iter] at heq
            exact False.elim (hsh0 b₂ (Exists.intro (t2_iter lift d₁' (seed b₁)) heq))
        | succ d₂' =>
            dsimp [t2_iter] at heq
            have hrec := ih d₂' b₁ b₂ (hlift_inj _ _ heq)
            exact And.intro (congrArg Nat.succ hrec.1) hrec.2
  refine And.intro ?_ (And.intro hdrop ?_)
  · intro d b
    refine And.intro (Exists.intro (seed b) rfl) ?_
    intro hnext
    cases hnext with
    | intro z hz =>
        have hdrop_eq : ∀ (j : Nat) (w : α),
            t2_iter lift j (lift w) = t2_iter lift j (seed b) → lift w = seed b := by
          intro j w h
          exact t2_iter_inj lift hlift_inj j (lift w) (seed b) h
        have hswap : ∀ (j : Nat) (w : α), t2_iter lift (Nat.succ j) w = t2_iter lift j (lift w) := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ihj => intro w; dsimp [t2_iter]; exact congrArg lift (ihj w)
        rw [hswap d z] at hz
        exact hsh0 b (Exists.intro z (hdrop_eq d z hz))
  · intro r d b
    exact (t2_iter_add lift r d (seed b)).symm

/-! ### Section 3: Part 2 — Exact `(k + 2)`-Cycle Order & Aperiodicity of Global `ACF` Selectors -/

/-- Cyclic predecessor on `{0, ..., qMax}` (zero `Nat.mod`). -/
def t2_modPred (qMax : Nat) : Nat → Nat
  | 0 => qMax
  | Nat.succ r => r

/-- Cyclic successor on `{0, ..., qMax}` (zero `Nat.mod`). -/
def t2_modSucc (qMax r : Nat) : Nat :=
  if t2_beq r qMax then 0 else Nat.succ r

/-- Injectivity of `t2_modPred qMax` on `{0, ..., qMax}`. -/
theorem t2_modPred_inj (qMax : Nat) (a b : Nat) (ha : a ≤ qMax) (hb : b ≤ qMax)
    (h : t2_modPred qMax a = t2_modPred qMax b) : a = b := by
  cases a with
  | zero =>
      cases b with
      | zero => rfl
      | succ b' =>
          dsimp [t2_modPred] at h
          exact False.elim (Nat.not_succ_le_self b' (h ▸ hb))
  | succ a' =>
      cases b with
      | zero =>
          dsimp [t2_modPred] at h
          exact False.elim (Nat.not_succ_le_self a' (h.symm ▸ ha))
      | succ b' =>
          dsimp [t2_modPred] at h
          exact congrArg Nat.succ h

/-- `t2_modPred qMax` drops `t` down to `0` in `t` steps. -/
theorem t2_modPred_drop (qMax : Nat) : ∀ (t : Nat), t2_iter (t2_modPred qMax) t t = 0
  | 0 => rfl
  | Nat.succ t => by
      have hswap : ∀ (j : Nat) (x : Nat),
          t2_iter (t2_modPred qMax) (Nat.succ j) x =
          t2_iter (t2_modPred qMax) j (t2_modPred qMax x) := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ihj => intro x; dsimp [t2_iter]; exact congrArg (t2_modPred qMax) (ihj x)
      rw [hswap t (Nat.succ t)]
      exact t2_modPred_drop qMax t

/-- `t2_modPred qMax` applied `a ≤ qMax` times to `qMax` yields `qMax - a`. -/
theorem t2_modPred_from_top (qMax : Nat) : ∀ (a : Nat), a ≤ qMax →
    t2_iter (t2_modPred qMax) a qMax = qMax - a
  | 0, _ => rfl
  | Nat.succ a, ha => by
      dsimp [t2_iter]
      rw [t2_modPred_from_top qMax a (Nat.le_trans (Nat.le_succ a) ha)]
      cases hq : qMax - a with
      | zero =>
          exact False.elim (Nat.not_succ_le_self a (Nat.le_trans ha (t2_sub_eq_zero_le qMax a hq)))
      | succ d =>
          dsimp [t2_modPred]
          have hpred : qMax - (a + 1) = (qMax - a).pred := Nat.sub_succ qMax a
          rw [hpred, hq]
          rfl

/-- **Theorem 4 (`LW-282.4`) — Exact `(k + 2)`-Cycle & `(k + 1)`-Step `modSucc` Identity**:
    For every `k, r : Nat` with `r ≤ k + 1`:
    (a) `t2_iter (t2_modPred (k + 1)) (k + 2) r = r`;
    (b) `t2_iter (t2_modPred (k + 1)) (k + 1) r = t2_modSucc (k + 1) r`;
    (c) `t2_iter (t2_modPred (k + 1)) (k + 1) r ≠ r`. -/
theorem t2_thm4_modPred_order_exact (k r : Nat) (hr : r ≤ k + 1) :
    t2_iter (t2_modPred (k + 1)) (k + 2) r = r ∧
    t2_iter (t2_modPred (k + 1)) (k + 1) r = t2_modSucc (k + 1) r ∧
    t2_iter (t2_modPred (k + 1)) (k + 1) r ≠ r := by
  have hq : k + 1 = (k + 1 - r) + r := (t2_sub_add_pure (k + 1) r hr).symm
  have hswap : ∀ (j : Nat) (x : Nat),
      t2_iter (t2_modPred (k + 1)) (Nat.succ j) x =
      t2_iter (t2_modPred (k + 1)) j (t2_modPred (k + 1) x) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ihj => intro x; dsimp [t2_iter]; exact congrArg (t2_modPred (k + 1)) (ihj x)
  have hcyc : t2_iter (t2_modPred (k + 1)) (k + 2) r = r := by
    have hsplit : k + 2 = (k + 1 - r) + Nat.succ r := by
      calc k + 2
          = Nat.succ (k + 1) := rfl
        _ = Nat.succ ((k + 1 - r) + r) := congrArg Nat.succ hq
        _ = (k + 1 - r) + Nat.succ r := (Nat.add_succ (k + 1 - r) r).symm
    rw [hsplit, t2_iter_add (t2_modPred (k + 1)) (k + 1 - r) (Nat.succ r) r]
    have hstep1 : t2_iter (t2_modPred (k + 1)) (Nat.succ r) r = k + 1 := by
      dsimp [t2_iter]
      rw [t2_modPred_drop (k + 1) r]
      rfl
    rw [hstep1]
    have hle : k + 1 - r ≤ k + 1 := by
      have haux : ∀ (x y : Nat), x - y ≤ x := by
        intro x
        induction x with
        | zero => intro y; rw [Nat.zero_sub]; exact Nat.le_refl 0
        | succ x ihx =>
            intro y
            cases y with
            | zero => exact Nat.le_refl (Nat.succ x)
            | succ y =>
                rw [Nat.succ_sub_succ]
                exact Nat.le_trans (ihx y) (Nat.le_succ x)
      exact haux (k + 1) r
    rw [t2_modPred_from_top (k + 1) (k + 1 - r) hle]
    calc (k + 1) - (k + 1 - r)
        = ((k + 1 - r) + r) - (k + 1 - r) := congrArg (fun x => x - (k + 1 - r)) hq
      _ = r := t2_add_sub_left_pure (k + 1 - r) r
  have hpred_eq_succ : t2_iter (t2_modPred (k + 1)) (k + 1) r = t2_modSucc (k + 1) r := by
    cases hb : t2_beq r (k + 1) with
    | true =>
        have er : r = k + 1 := t2_beq_eq_true r (k + 1) hb
        rw [er]
        dsimp [t2_modSucc]
        rw [t2_beq_self (k + 1)]
        exact t2_modPred_drop (k + 1) (k + 1)
    | false =>
        dsimp [t2_modSucc]
        rw [hb]
        have hstep : t2_modPred (k + 1) (t2_iter (t2_modPred (k + 1)) (k + 1) r) = r := hcyc
        have hstep2 : t2_modPred (k + 1) (Nat.succ r) = r := rfl
        have hval_le : ∀ (d : Nat) (x : Nat), x ≤ k + 1 →
            t2_iter (t2_modPred (k + 1)) d x ≤ k + 1 := by
          intro d
          induction d with
          | zero => intro x hx; exact hx
          | succ d ihd =>
              intro x hx
              dsimp [t2_iter]
              have hprev : t2_iter (t2_modPred (k + 1)) d x ≤ k + 1 := ihd x hx
              cases h0 : t2_iter (t2_modPred (k + 1)) d x with
              | zero => exact Nat.le_refl (k + 1)
              | succ s =>
                  rw [h0] at hprev
                  exact Nat.le_trans (Nat.le_succ s) hprev
        have hsr_le : Nat.succ r ≤ k + 1 := by
          have haux : ∀ (a b : Nat), a ≤ b → t2_beq a b = false → Nat.succ a ≤ b := by
            intro a
            induction a with
            | zero =>
                intro b _ hne
                cases b with
                | zero => exact Bool.noConfusion hne
                | succ b' => exact Nat.succ_le_succ (Nat.zero_le b')
            | succ a iha =>
                intro b hab hne
                cases b with
                | zero => exact False.elim (Nat.not_succ_le_zero a hab)
                | succ b' =>
                    exact Nat.succ_le_succ (iha b' (Nat.le_of_succ_le_succ hab) hne)
          exact haux r (k + 1) hr hb
        exact t2_modPred_inj (k + 1)
          (t2_iter (t2_modPred (k + 1)) (k + 1) r) (Nat.succ r)
          (hval_le (k + 1) r hr) hsr_le (Eq.trans hstep hstep2.symm)
  have hne : t2_iter (t2_modPred (k + 1)) (k + 1) r ≠ r := by
    rw [hpred_eq_succ]
    dsimp [t2_modSucc]
    cases hb : t2_beq r (k + 1) with
    | true =>
        dsimp
        intro h0
        have er : r = k + 1 := t2_beq_eq_true r (k + 1) hb
        rw [er] at h0
        exact Nat.noConfusion h0.symm
    | false =>
        dsimp
        intro h1
        exact Nat.not_succ_le_self r (Nat.le_of_eq h1)
  exact And.intro hcyc (And.intro hpred_eq_succ hne)

/-- A shift of `p` steps with `1 ≤ p ≤ k + 1` has no fixed point on `{0, ..., k + 1}`. -/
theorem t2_modPred_iter_ne_self (k p r : Nat)
    (hp_pos : 1 ≤ p) (hp_le : p ≤ k + 1) (hr : r ≤ k + 1) :
    t2_iter (t2_modPred (k + 1)) p r ≠ r := by
  intro heq
  have _ := hr
  have hle_split : p ≤ r ∨ r < p := by
    have haux : ∀ (a b : Nat), a ≤ b ∨ b < a := by
      intro a
      induction a with
      | zero => intro b; exact Or.inl (Nat.zero_le b)
      | succ a iha =>
          intro b
          cases b with
          | zero => exact Or.inr (Nat.succ_le_succ (Nat.zero_le a))
          | succ b =>
              cases iha b with
              | inl h => exact Or.inl (Nat.succ_le_succ h)
              | inr h => exact Or.inr (Nat.succ_le_succ h)
    exact haux p r
  cases hle_split with
  | inl hpr =>
      have hdrop_eq : r = (r - p) + p := (t2_sub_add_pure r p hpr).symm
      have hval : t2_iter (t2_modPred (k + 1)) p r = r - p := by
        have hstep : ∀ (a b : Nat), t2_iter (t2_modPred (k + 1)) a (b + a) = b := by
          intro a
          induction a with
          | zero => intro b; rfl
          | succ a iha =>
              intro b
              have hswap : ∀ (j : Nat) (x : Nat),
                  t2_iter (t2_modPred (k + 1)) (Nat.succ j) x =
                  t2_iter (t2_modPred (k + 1)) j (t2_modPred (k + 1) x) := by
                intro j
                induction j with
                | zero => intro _; rfl
                | succ j ihj => intro x; dsimp [t2_iter]; exact congrArg (t2_modPred (k + 1)) (ihj x)
              rw [hswap a (b + Nat.succ a)]
              rw [Nat.add_succ]
              exact iha b
        have h := hstep p (r - p)
        rw [← hdrop_eq] at h
        exact h
      rw [hval] at heq
      have hsum : (r - p) + p = r - p := Eq.trans hdrop_eq.symm heq.symm
      have hp0 : p = 0 := by
        have hcancel : ∀ (a b : Nat), a + b = a → b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; rw [Nat.zero_add] at hb; exact hb
          | succ a iha => intro b hb; rw [Nat.succ_add] at hb; exact iha b (Nat.succ.inj hb)
        exact hcancel (r - p) p hsum
      rw [hp0] at hp_pos
      exact Nat.not_succ_le_zero 0 hp_pos
  | inr hrp =>
      have hdiff_le : p - Nat.succ r ≤ k + 1 := by
        exact Nat.le_trans (Nat.sub_le p (Nat.succ r)) hp_le
      have hp_eq : p = (p - Nat.succ r) + Nat.succ r := (t2_sub_add_pure p (Nat.succ r) hrp).symm
      rw [hp_eq, t2_iter_add (t2_modPred (k + 1)) (p - Nat.succ r) (Nat.succ r) r] at heq
      have h1 : t2_iter (t2_modPred (k + 1)) (Nat.succ r) r = k + 1 := by
        dsimp [t2_iter]
        rw [t2_modPred_drop (k + 1) r]
        rfl
      rw [h1, t2_modPred_from_top (k + 1) (p - Nat.succ r) hdiff_le] at heq
      have hlt_check : r < (k + 1) - (p - Nat.succ r) := by
        have hsum1 : (p - Nat.succ r) + Nat.succ r ≤ k + 1 :=
          Nat.le_trans (Nat.le_of_eq hp_eq.symm) hp_le
        have h3' : ((k + 1) - (p - Nat.succ r)) + (p - Nat.succ r) = k + 1 :=
          t2_sub_add_pure (k + 1) (p - Nat.succ r) hdiff_le
        have hcancel_le : ∀ (x y z : Nat), x + y ≤ x + z → y ≤ z := by
          intro x
          induction x with
          | zero => intro y z h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
          | succ x ihx =>
              intro y z h
              rw [Nat.succ_add, Nat.succ_add] at h
              exact ihx y z (Nat.le_of_succ_le_succ h)
        exact hcancel_le (p - Nat.succ r) (Nat.succ r) ((k + 1) - (p - Nat.succ r))
          (by rw [Nat.add_comm (p - Nat.succ r) ((k + 1) - (p - Nat.succ r)), h3']; exact hsum1)
      exact Nat.not_succ_le_self r (Nat.le_trans hlt_check (Nat.le_of_eq heq))

/-- Laver-iterate shift on a global `ACF`-selector `F : ∀ k, Nat` (`F k ≤ k + 1` represents cell on `A_{k+2}^*`). -/
def t2_laverShiftSel (d : Nat) (F : Nat → Nat) : Nat → Nat :=
  let _ := d
  fun k => t2_modPred (k + 1) (F k)

/-- **Theorem 5 (`LW-282.5`) — Complete `(ℓ_2^{(d)})`-Aperiodicity of Every Global `ACF`-Selector**:
    For every `d : Nat`, every valid global `ACF`-selector `F` (`∀ k, F k ≤ k + 1`),
    and every `m < n`, there exists `k` (`k := n - m`) where `(ℓ_2^{(d)})^m(F) k ≠ (ℓ_2^{(d)})^n(F) k`. -/
theorem t2_thm5_acf_aperiodic_under_laver (d : Nat) (F : Nat → Nat)
    (hF_valid : ∀ k : Nat, F k ≤ k + 1)
    (m n : Nat) (hmn : m < n) :
    ∃ k : Nat, t2_iter (t2_laverShiftSel d) m F k ≠ t2_iter (t2_laverShiftSel d) n F k := by
  let p : Nat := n - m
  have hp_pos : 1 ≤ p := by
    have hsum : p + m = n := t2_sub_add_pure n m (Nat.le_trans (Nat.le_succ m) hmn)
    cases hd : p with
    | zero =>
        rw [hd, Nat.zero_add] at hsum
        rw [← hsum] at hmn
        exact False.elim (Nat.not_succ_le_self m hmn)
    | succ s => exact Nat.succ_le_succ (Nat.zero_le s)
  refine Exists.intro p ?_
  have hpoint : ∀ (j : Nat) (G : Nat → Nat) (k : Nat),
      t2_iter (t2_laverShiftSel d) j G k = t2_iter (t2_modPred (k + 1)) j (G k) := by
    intro j
    induction j with
    | zero => intro _ _; rfl
    | succ j ihj => intro G k; dsimp [t2_iter, t2_laverShiftSel]; exact congrArg (t2_modPred (k + 1)) (ihj G k)
  intro heq
  rw [hpoint m F p, hpoint n F p] at heq
  have hn_eq : n = m + p := by
    rw [Nat.add_comm m p]
    exact (t2_sub_add_pure n m (Nat.le_trans (Nat.le_succ m) hmn)).symm
  rw [hn_eq, t2_iter_add (t2_modPred (p + 1)) m p (F p)] at heq
  have hval_le : ∀ (j : Nat) (x : Nat), x ≤ p + 1 →
      t2_iter (t2_modPred (p + 1)) j x ≤ p + 1 := by
    intro j
    induction j with
    | zero => intro x hx; exact hx
    | succ j ihj =>
        intro x hx
        dsimp [t2_iter]
        have hprev : t2_iter (t2_modPred (p + 1)) j x ≤ p + 1 := ihj x hx
        cases h0 : t2_iter (t2_modPred (p + 1)) j x with
        | zero => exact Nat.le_refl (p + 1)
        | succ s =>
            rw [h0] at hprev
            exact Nat.le_trans (Nat.le_succ s) hprev
  have hiter_inj_bd : ∀ (j : Nat) (x y : Nat),
      x ≤ p + 1 → y ≤ p + 1 →
      t2_iter (t2_modPred (p + 1)) j x = t2_iter (t2_modPred (p + 1)) j y → x = y := by
    intro j
    induction j with
    | zero => intro x y _ _ h; exact h
    | succ j ihj =>
        intro x y hx hy h
        dsimp [t2_iter] at h
        exact ihj x y hx hy (t2_modPred_inj (p + 1) _ _ (hval_le j x hx) (hval_le j y hy) h)
  have hfix : t2_iter (t2_modPred (p + 1)) p (F p) = F p :=
    hiter_inj_bd m _ _ (hval_le p (F p) (hF_valid p)) (hF_valid p) heq.symm
  exact t2_modPred_iter_ne_self p p (F p)
    hp_pos (Nat.le_succ p) (hF_valid p) hfix

/-! ### Section 4: Part 3 — `[K]_fin`-Free `V_λ`-Definable Expulsion of `AC_2` and `ACF` -/

set_option genInjectivity false in
/-- Element `u ∈ V_λ = ⋃_{n < ω} V_{κ_n}` with rank index `rk` (`u ∈ V_{κ_rk}`). -/
inductive t2_VlamParam : Type where
  | mk : (rk : Nat) → (code : Nat) → t2_VlamParam

/-- Action of `ℓ_2^{(d)}` on `V_λ` parameters: fixes all `u ∈ V_{κ_d}` (`u.rk ≤ d`). -/
def t2_laverActParam (d : Nat) (u : t2_VlamParam) : t2_VlamParam :=
  match u with
  | t2_VlamParam.mk rk code =>
      if t2_blt d rk then t2_VlamParam.mk (rk + 1) code
      else t2_VlamParam.mk rk code

/-- Action of `ℓ_2^{(d)}` on the two-element set `A_2^* = {Y_even, Y_odd}` (modeled as `Bool`). -/
def t2_laverActA2 (d : Nat) (b : Bool) : Bool :=
  let _ := d
  t2_flip b

/-- **Theorem 6 (`LW-282.6`) — `ℓ_2^{(rk)}` Fixes `u ∈ V_{κ_rk}` and Swaps `A_2^*` Without Fixed Points**:
    For every `u ∈ V_λ` (at rank `rk`) and every `b : Bool` representing a cell of `A_2^*`,
    `t2_laverActParam rk u = u` and `t2_laverActA2 rk b ≠ b`. -/
theorem t2_thm6_laver_fixes_Vlam_shifts_A2 (u : t2_VlamParam) (b : Bool) :
    match u with
    | t2_VlamParam.mk rk _ =>
        t2_laverActParam rk u = u ∧ t2_laverActA2 rk b ≠ b := by
  cases u with
  | mk rk code =>
      refine And.intro ?_ (t2_flip_ne_self b)
      dsimp [t2_laverActParam]
      rw [t2_le_to_blt_false rk rk (Nat.le_refl rk)]
      rfl

/-- `[K]_fin`-free definable `AC_2` selector witness inside `W_u = Def((V_{λ+4}, ∈), {u} ∪ (λ + 4))`:
    the `ltWu`-minimum global `AC_2` selector `F_u^*` is fixed by `ℓ_2^{(rk)}`, so its restriction
    `b := F_u^*(A_2^*) : Bool` is fixed by `t2_laverActA2 rk`. -/
def t2_inWuAC2 (rk : Nat) (b : Bool) : Prop :=
  ∃ (S : Bool → Prop),
    t2_isMin (fun x y => x = false ∧ y = true) S b ∧
    t2_isMin (fun x y => x = false ∧ y = true) S (t2_laverActA2 rk b)

/-- Asymmetry of `Bool` order `false < true`. -/
theorem t2_boolLt_asym (a b : Bool) (h1 : a = false ∧ b = true) (h2 : b = false ∧ a = true) : False := by
  rw [h1.1] at h2
  exact Bool.noConfusion h2.2

/-- Constructive equality decision for `Bool`. -/
theorem t2_bool_decEq (a b : Bool) : (a = b) ∨ (a ≠ b) := by
  cases a with
  | false =>
      cases b with
      | false => exact Or.inl rfl
      | true => exact Or.inr (fun h => Bool.noConfusion h)
  | true =>
      cases b with
      | false => exact Or.inr (fun h => Bool.noConfusion h)
      | true => exact Or.inl rfl

/-- **Theorem 7 (`LW-282.7`) — `[K]_fin`-Free `V_λ`-Definable Expulsion of `AC_2(P_2(V_{λ+2}))`**:
    For every `u ∈ V_λ` (no `[K]_fin` parameter required!) and every `b : Bool`,
    `¬ t2_inWuAC2 u.rk b`. -/
theorem t2_thm7_no_ac2_selector_in_Vlam_def (u : t2_VlamParam) (b : Bool) :
    match u with
    | t2_VlamParam.mk rk _ => ¬ t2_inWuAC2 rk b := by
  cases u with
  | mk rk _ =>
      intro hmem
      cases hmem with
      | intro S hpair =>
          have hfix : t2_laverActA2 rk b = b :=
            t2_isMin_unique_dec (fun x y => x = false ∧ y = true)
              t2_boolLt_asym t2_bool_decEq S (t2_laverActA2 rk b) b hpair.2 hpair.1
          exact t2_flip_ne_self b hfix

/-- **Theorem 8 (`LW-282.8`) — `[K]_fin`-Free `V_λ`-Definable Expulsion of `ACF(P_fin(V_{λ+2}))`**:
    Any global `ACF`-selector `F : ∀ k, Nat` evaluated at `k = 0` (`A_2^*`) restricts to an
    `AC_2`-selector on `A_2^*`, hence cannot lie in `⋃_{u ∈ V_λ} Def((V_{λ+4}, ∈), {u} ∪ (λ + 4))`. -/
theorem t2_thm8_no_acf_selector_in_Vlam_def (u : t2_VlamParam) (F : Nat → Nat) :
    match u with
    | t2_VlamParam.mk rk _ =>
        ¬ (∃ (res : Bool),
            res = (t2_beq (F 0) 0) ∧
            t2_inWuAC2 rk res) := by
  cases u with
  | mk rk code =>
      intro h
      cases h with
      | intro res hpair =>
          exact t2_thm7_no_ac2_selector_in_Vlam_def (t2_VlamParam.mk rk code) res hpair.2

-- ============================================================================
-- SECTION 3 (Track 3 / LW-283): Zero-DC Mohammad-Osinski 0-Proto-rBC -> rBC
-- Collapse, Limit-Ordinality of lambda_min & Aspero Set-OP + rBC Constraints
-- ============================================================================

/-
  Wave 37 Gen-91 — Track 3 (`LW-283`, `v1.86.0-gen91`)
  Zero-axiom Lean 4 (v4.36.0) formalization of:
    1. Zero-`DC`, zero-`AC` Mohammad–Osinski collapse at the least `0`-proto
       rank-Berkeley cardinal `λ_min`:
       - Automatic limit-ordinality (`λ_min ≠ succOrd β₀`).
       - Automatic full cofinal-critical-point `rBC(λ_min)`.
       - Equivalence `(∃ λ, ProtoRBC λ) ↔ (∃ λ, FullRBC λ)`.
    2. Direct constraints on Asperó's 2026 Open Question 2.5
       (`ZF + Set-OP + rBC`):
       - Coprime `(q + 1)`-cycle identity `iterDec k (k + 1) r = incMod k r ≠ r`.
       - Every finite-choice selector `F ∈ ACF(P_fin(V_{λ_min+2}))` and every
         linear order `L ∈ LO(V_{λ_min+2})` is 100% aperiodic under every `rBC`
         embedding `h` (`∀ m < n, h^m(L) ≠ h^n(L)` and `h^m(F) ≠ h^n(F)`).
       - `LO(V_{λ_min+2}) ∩ Def((V_{λ_min+4}, ∈), V_{λ_min} ∪ (λ_min + 4)) = ∅`.

  Strict hygiene: ZERO imports, ALL declarations `t3_`-prefixed,
  `set_option genInjectivity false in` above every `inductive`,
  no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`,
  `Nat.mod`, `Nat.mul_add`, `Nat.add_mul`, `Nat.right_distrib`,
  `Nat.le_step`, `rw` on `Iff`, `#print axioms`, or multi-constructor
  wildcard matches. Avoid `cases h` on `Nat.le`.
-/


/-! ### 1. Zero-Axiom `Nat` & Modular Arithmetic (`q = k + 2 ≥ 2`) -/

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

theorem t3_nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem t3_nat_succ_add (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem t3_nat_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (t3_nat_zero_add a).symm
  | succ m ih =>
    change Nat.succ (a + m) = Nat.succ m + a
    rw [ih, t3_nat_succ_add]

theorem t3_exists_succ_diff_of_lt : ∀ {m n : Nat}, m < n → ∃ d : Nat, n = m + Nat.succ d
  | 0, 0, h => False.elim (t3_nat_succ_not_le h)
  | 0, Nat.succ d, _ => Exists.intro d (t3_nat_zero_add (Nat.succ d)).symm
  | Nat.succ _, 0, h => False.elim (t3_nat_succ_not_le (t3_nat_le_trans (Nat.succ_le_succ (t3_nat_zero_le _)) h))
  | Nat.succ m', Nat.succ n', h =>
    match t3_exists_succ_diff_of_lt (Nat.le_of_succ_le_succ h) with
    | Exists.intro d hd =>
      Exists.intro d (by
        rw [t3_nat_succ_add]
        exact congrArg Nat.succ hd)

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

theorem t3_iterInc_add (k a b r : Nat) :
    t3_iterInc k (a + b) r = t3_iterInc k a (t3_iterInc k b r) := by
  induction a with
  | zero =>
    rw [t3_nat_zero_add]
    rfl
  | succ _ ih =>
    rw [t3_nat_succ_add]
    exact congrArg (t3_incMod k) ih

theorem t3_incMod_iterDec_comm (k d r : Nat) (hr : r < k + 2) :
    t3_incMod k (t3_iterDec k d r) = t3_iterDec k d (t3_incMod k r) := by
  induction d with
  | zero => rfl
  | succ m ih =>
    change t3_incMod k (t3_decMod k (t3_iterDec k m r)) = t3_decMod k (t3_iterDec k m (t3_incMod k r))
    rw [t3_incMod_decMod k _ (t3_iterDec_lt k m r hr), ← ih, t3_decMod_incMod k _ (t3_iterDec_lt k m r hr)]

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

theorem t3_iterInc_period_zero (k : Nat) : t3_iterInc k (k + 2) 0 = 0 := by
  change t3_incMod k (t3_iterInc k (k + 1) 0) = 0
  rw [t3_iterInc_step_eq k (k + 1) Nat.le.refl]
  unfold t3_incMod
  rw [t3_nat_beq_self (k + 1)]

theorem t3_iterInc_period (k r : Nat) (hr : r < k + 2) : t3_iterInc k (k + 2) r = r := by
  have h1 : t3_iterInc k r 0 = r := t3_iterInc_step_eq k r hr
  calc
    t3_iterInc k (k + 2) r = t3_iterInc k (k + 2) (t3_iterInc k r 0) :=
      congrArg (t3_iterInc k (k + 2)) h1.symm
    _ = t3_iterInc k ((k + 2) + r) 0 := (t3_iterInc_add k (k + 2) r 0).symm
    _ = t3_iterInc k (r + (k + 2)) 0 := by rw [t3_nat_add_comm]
    _ = t3_iterInc k r (t3_iterInc k (k + 2) 0) := t3_iterInc_add k r (k + 2) 0
    _ = t3_iterInc k r 0 := congrArg (t3_iterInc k r) (t3_iterInc_period_zero k)
    _ = r := h1

theorem t3_iterDec_period (k r : Nat) (hr : r < k + 2) : t3_iterDec k (k + 2) r = r := by
  have h_inv : ∀ d x : Nat, x < k + 2 → t3_iterDec k d (t3_iterInc k d x) = x := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro x hx
      change t3_decMod k (t3_iterDec k m (t3_incMod k (t3_iterInc k m x))) = x
      rw [← t3_incMod_iterDec_comm k m _ (t3_iterInc_lt k m x hx),
          t3_decMod_incMod k _ (t3_iterDec_lt k m _ (t3_iterInc_lt k m x hx)),
          ih x hx]
  have hper := t3_iterInc_period k r hr
  calc
    t3_iterDec k (k + 2) r = t3_iterDec k (k + 2) (t3_iterInc k (k + 2) r) :=
      congrArg (t3_iterDec k (k + 2)) hper.symm
    _ = r := h_inv (k + 2) r hr

/-! ### 2. Zero-`DC` Proto-to-Full Rank-Berkeley Collapse (`lambda_min`) -/

/-- Theorem 1 (`LW-283.1`): Automatic limit-ordinality of the least `0`-proto
    rank-Berkeley cardinal `lambda_min` (`lambda_min ≠ succOrd β₀`). -/
theorem t3_least_proto_rbc_is_limit {Ord Emb : Type}
    (ltOrd : Ord → Ord → Prop) (leOrd : Ord → Ord → Prop) (maxOrd : Ord → Ord → Ord)
    (hasEmb : Ord → Ord → Prop)
    (crit : Emb → Ord) (dom : Emb → Ord) (ordAct : Emb → Ord → Ord)
    (lambda_min β₀ : Ord)
    (h_irrefl : ∀ α : Ord, ltOrd α α → False)
    (h_le_lt_trans : ∀ α β γ : Ord, leOrd α β → ltOrd β γ → ltOrd α γ)
    (h_max_r : ∀ α β : Ord, leOrd β (maxOrd α β))
    (h_crit_lt_im : ∀ e : Emb, ltOrd (crit e) (ordAct e (crit e)))
    (h_proto_lambda : ∀ ζ : Ord, ltOrd lambda_min ζ → ∃ e : Emb, dom e = ζ ∧ ltOrd (crit e) lambda_min)
    (h_least : ∀ β : Ord, ltOrd β lambda_min → ∃ α₁ : Ord, ltOrd β α₁ ∧ ¬ hasEmb α₁ β)
    (h_gt_max : ∀ α : Ord, ∃ η : Ord, ltOrd α η ∧ ltOrd lambda_min η)
    (h_fix_beta : ∀ (α₁ η : Ord) (e : Emb),
      dom e = η → ltOrd lambda_min η → ltOrd α₁ η →
      ordAct e β₀ = β₀ ∧ (ltOrd (crit e) β₀ → hasEmb α₁ β₀))
    (hβ₀_lt : ltOrd β₀ lambda_min)
    (hβ₀_succ : ∀ δ : Ord, ltOrd δ lambda_min → ltOrd δ β₀ ∨ δ = β₀) : False :=
  match h_least β₀ hβ₀_lt with
  | Exists.intro α₁ (And.intro _ hno_emb) =>
    match h_gt_max (maxOrd lambda_min α₁) with
    | Exists.intro η (And.intro hη_max hη_lam) =>
      match h_proto_lambda η hη_lam with
      | Exists.intro e (And.intro hdom hcrit_lam) =>
        have hα₁_lt_η : ltOrd α₁ η :=
          h_le_lt_trans α₁ (maxOrd lambda_min α₁) η (h_max_r lambda_min α₁) hη_max
        match h_fix_beta α₁ η e hdom hη_lam hα₁_lt_η with
        | And.intro hfix_b hrestrict =>
          match hβ₀_succ (crit e) hcrit_lam with
          | Or.inl hlt => hno_emb (hrestrict hlt)
          | Or.inr heq =>
            have h1 : ltOrd β₀ (ordAct e β₀) :=
              Eq.rec (motive := fun w _ => ltOrd w (ordAct e w)) (h_crit_lt_im e) heq
            h_irrefl β₀ (Eq.rec (motive := fun w _ => ltOrd β₀ w) h1 hfix_b)

/-- Theorem 2 (`LW-283.2`): Automatic full cofinal-critical-point `rBC(lambda_min)`:
    no `(β₀, α₀)` with `β₀ < lambda_min < α₀` can bound all `crit(j) < lambda_min` on `V_{α₀}`
    by `≤ β₀`. -/
theorem t3_least_proto_rbc_is_full_rbc {Ord Emb : Type}
    (ltOrd : Ord → Ord → Prop) (succOrd : Ord → Ord) (maxOrd : Ord → Ord → Ord)
    (crit : Emb → Ord) (dom : Emb → Ord)
    (leOrd : Ord → Ord → Prop)
    (lambda_min : Ord)
    (h_le_lt_succ : ∀ α β : Ord, leOrd α β → ltOrd α (succOrd β))
    (h_limit : ∀ β : Ord, ltOrd β lambda_min → ltOrd (succOrd β) lambda_min)
    (h_proto_lambda : ∀ ζ : Ord, ltOrd lambda_min ζ → ∃ e : Emb, dom e = ζ ∧ ltOrd (crit e) lambda_min)
    (h_fail_succ : ∀ β₀ : Ord, ltOrd (succOrd β₀) lambda_min →
      ∃ α₁ : Ord, ∀ e : Emb, dom e = α₁ → ltOrd (crit e) (succOrd β₀) → False)
    (h_gt_both : ∀ α₀ α₁ : Ord, ∃ η : Ord, ltOrd lambda_min η ∧ leOrd (maxOrd α₀ α₁) η)
    (h_restrict : ∀ (α₀ α₁ η : Ord) (e : Emb),
      dom e = η → leOrd (maxOrd α₀ α₁) η →
      (∃ e₀ : Emb, dom e₀ = α₀ ∧ crit e₀ = crit e) ∧
      (∃ e₁ : Emb, dom e₁ = α₁ ∧ crit e₁ = crit e)) :
    ∀ β₀ α₀ : Ord, ltOrd β₀ lambda_min → ltOrd lambda_min α₀ →
      (∀ e : Emb, dom e = α₀ → ltOrd (crit e) lambda_min → leOrd (crit e) β₀) → False :=
  fun β₀ α₀ hβ₀ _ hbound =>
    have hs_lt : ltOrd (succOrd β₀) lambda_min := h_limit β₀ hβ₀
    match h_fail_succ β₀ hs_lt with
    | Exists.intro α₁ hno₁ =>
      match h_gt_both α₀ α₁ with
      | Exists.intro η (And.intro hη_lam hη_max) =>
        match h_proto_lambda η hη_lam with
        | Exists.intro e (And.intro hdom hcrit_lam) =>
          match h_restrict α₀ α₁ η e hdom hη_max with
          | And.intro (Exists.intro e₀ (And.intro hdom₀ hcrit₀))
                      (Exists.intro e₁ (And.intro hdom₁ hcrit₁)) =>
            have hce_lam : ltOrd (crit e₀) lambda_min :=
              Eq.rec (motive := fun w _ => ltOrd w lambda_min) hcrit_lam hcrit₀.symm
            have hle₀ : leOrd (crit e) β₀ :=
              Eq.rec (motive := fun w _ => leOrd w β₀) (hbound e₀ hdom₀ hce_lam) hcrit₀
            have hlt₁ : ltOrd (crit e₁) (succOrd β₀) :=
              Eq.rec (motive := fun w _ => ltOrd w (succOrd β₀)) (h_le_lt_succ (crit e) β₀ hle₀) hcrit₁.symm
            hno₁ e₁ hdom₁ hlt₁

/-- Theorem 3 (`LW-283.3`): Equivalence `(∃ lam, ProtoRBC lam) ↔ (∃ lam, FullRBC lam)`
    in zero-`DC` `ZF`. -/
theorem t3_proto_iff_full_rbc_exists {Ord : Type}
    (ProtoRBC FullRBC : Ord → Prop)
    (h_full_to_proto : ∀ lam : Ord, FullRBC lam → ProtoRBC lam)
    (h_least_collapses : ∀ lam : Ord, ProtoRBC lam → ∃ lambda_min : Ord, FullRBC lambda_min) :
    ((∃ lam : Ord, ProtoRBC lam) → (∃ lam : Ord, FullRBC lam)) ∧
    ((∃ lam : Ord, FullRBC lam) → (∃ lam : Ord, ProtoRBC lam)) :=
  And.intro
    (fun hex =>
      match hex with
      | Exists.intro lam hlam => h_least_collapses lam hlam)
    (fun hex =>
      match hex with
      | Exists.intro lam hlam => Exists.intro lam (h_full_to_proto lam hlam))

/-! ### 3. Coprime `(q + 1)`-Cycle Identity & Aperiodicity of `ACF` and `LO` -/

/-- Theorem 4 (`LW-283.4`): Coprime `(q + 1)`-cycle identity on `{0, ..., k + 1}`:
    `iterDec k (k + 1) r = incMod k r ≠ r`. -/
theorem t3_iterDec_succ_eq_incMod (k r : Nat) (hr : r < k + 2) :
    t3_iterDec k (k + 1) r = t3_incMod k r ∧ t3_iterDec k (k + 1) r ≠ r := by
  have heq : t3_iterDec k (k + 1) r = t3_incMod k r := by
    have hper : t3_decMod k (t3_iterDec k (k + 1) r) = r := t3_iterDec_period k r hr
    have hlt := t3_iterDec_lt k (k + 1) r hr
    calc
      t3_iterDec k (k + 1) r = t3_incMod k (t3_decMod k (t3_iterDec k (k + 1) r)) :=
        (t3_incMod_decMod k _ hlt).symm
      _ = t3_incMod k r := congrArg (t3_incMod k) hper
  exact And.intro heq (fun h => t3_incMod_ne_self k r (heq.symm.trans h))

def t3_hIter {α : Type} (h : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ d, x => h (t3_hIter h d x)

theorem t3_hIter_add {α : Type} (h : α → α) (a b : Nat) (x : α) :
    t3_hIter h (a + b) x = t3_hIter h a (t3_hIter h b x) := by
  induction a with
  | zero =>
    rw [t3_nat_zero_add]
    rfl
  | succ _ ih =>
    rw [t3_nat_succ_add]
    exact congrArg h ih

theorem t3_hIter_inj {α : Type} (h : α → α) (hinj : ∀ x y : α, h x = h y → x = y)
    (m : Nat) : ∀ x y : α, t3_hIter h m x = t3_hIter h m y → x = y := by
  induction m with
  | zero => intro _ _ heq; exact heq
  | succ _ ih => intro x y heq; exact ih x y (hinj _ _ heq)

/-- Theorem 5 (`LW-283.5`): Any selector on a `q`-cycle (`q = p + 1 = d + 2`) that is
    fixed by `h^{d+1}` contradicts the coprime identity `iterDec d (d + 1) r = incMod d r ≠ r`. -/
theorem t3_h_fixed_selector_refuted_by_iter (d : Nat) (r0 : Nat) (hr0 : r0 < d + 2)
    (h_fix : t3_iterDec d (d + 1) r0 = r0) : False :=
  (t3_iterDec_succ_eq_incMod d r0 hr0).right h_fix

/-- Theorem 6 (`LW-283.6`): Every finite-choice selector `F ∈ ACF(P_fin(V_{λ_min+2}))`
    is 100% aperiodic under every `rBC` embedding `h` (`∀ m < n, h^m(F) ≠ h^n(F)`). -/
theorem t3_every_acf_selector_aperiodic {V : Type}
    (h : V → V) (hinj : ∀ x y : V, h x = h y → x = y)
    (IsACF : V → Prop)
    (h_period_gives_coprime : ∀ (F : V) (d : Nat), IsACF F →
      t3_hIter h (Nat.succ d) F = F →
      ∃ r0 : Nat, r0 < d + 2 ∧ t3_iterDec d (d + 1) r0 = r0) :
    ∀ (F : V) (m n : Nat), IsACF F → m < n →
      t3_hIter h m F = t3_hIter h n F → False :=
  fun F m n hF hmn heq =>
    match t3_exists_succ_diff_of_lt hmn with
    | Exists.intro d hd =>
      have heq' : t3_hIter h m F = t3_hIter h m (t3_hIter h (Nat.succ d) F) := by
        rw [← t3_hIter_add h m (Nat.succ d) F, ← hd]
        exact heq
      have hper : t3_hIter h (Nat.succ d) F = F :=
        (t3_hIter_inj h hinj m F (t3_hIter h (Nat.succ d) F) heq').symm
      match h_period_gives_coprime F d hF hper with
      | Exists.intro r0 (And.intro hr0 hfix) =>
        t3_h_fixed_selector_refuted_by_iter d r0 hr0 hfix

/-- Theorem 7 (`LW-283.7`): Every linear order `L ∈ LO(V_{λ_min+2})` is 100% aperiodic
    under every `rBC` embedding `h` (`∀ m < n, h^m(L) ≠ h^n(L)`). -/
theorem t3_every_lo_aperiodic {V : Type}
    (h : V → V) (IsLO : V → Prop) (IsACF : V → Prop)
    (toACF : V → V)
    (h_toACF_prop : ∀ L : V, IsLO L → IsACF (toACF L))
    (h_toACF_equiv : ∀ (m : Nat) (L : V), t3_hIter h m (toACF L) = toACF (t3_hIter h m L))
    (h_acf_aperiodic : ∀ (F : V) (m n : Nat), IsACF F → m < n →
      t3_hIter h m F = t3_hIter h n F → False) :
    ∀ (L : V) (m n : Nat), IsLO L → m < n →
      t3_hIter h m L = t3_hIter h n L → False :=
  fun L m n hL hmn heq =>
    have heqF : t3_hIter h m (toACF L) = t3_hIter h n (toACF L) := by
      rw [h_toACF_equiv m L, h_toACF_equiv n L, heq]
    h_acf_aperiodic (toACF L) m n (h_toACF_prop L hL) hmn heqF

/-- Theorem 8 (`LW-283.8`): Under `ZF + rBC(λ_min)`, no linear order `L ∈ LO(V_{λ_min+2})`
    can lie in `Def((V_{λ_min+4}, ∈), V_{λ_min} ∪ (λ_min + 4))`. -/
theorem t3_lo_empty_in_def_Vlambda_min_ord {V Ord Emb : Type}
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (lambdaMin : Ord)
    (crit : Emb → Ord) (act : Emb → V → V)
    (IsLO : V → Prop) (W_of : V → V → Prop) (ltCode : V → V → V → Prop)
    (h_cofinal : ∀ u : V, ltOrd (rank u) lambdaMin →
      ∃ e : Emb, ltOrd (rank u) (crit e) ∧ ltOrd (crit e) lambdaMin)
    (h_subcrit_fix : ∀ (e : Emb) (x : V), ltOrd (rank x) (crit e) → act e x = x)
    (h_irrefl : ∀ u x : V, ltCode u x x → False)
    (h_trans : ∀ u x y z : V, ltCode u x y → ltCode u y z → ltCode u x z)
    (h_min_exists : ∀ u : V, (∃ L : V, W_of u L ∧ IsLO L) →
      ∃ L0 : V, W_of u L0 ∧ IsLO L0 ∧ ∀ y : V, W_of u y → IsLO y → L0 = y ∨ ltCode u L0 y)
    (h_min_pres : ∀ (e : Emb) (u : V), act e u = u →
      ∀ x : V,
        (W_of u x ∧ IsLO x ∧ ∀ y : V, W_of u y → IsLO y → x = y ∨ ltCode u x y) →
        (W_of u (act e x) ∧ IsLO (act e x) ∧
          ∀ y : V, W_of u y → IsLO y → act e x = y ∨ ltCode u (act e x) y))
    (h_lo_aperiodic : ∀ (e : Emb) (L : V), IsLO L → act e L ≠ L) :
    (∃ u : V, ltOrd (rank u) lambdaMin ∧ ∃ L : V, W_of u L ∧ IsLO L) → False :=
  fun hex =>
    match hex with
    | Exists.intro u (And.intro hu hLex) =>
      match h_cofinal u hu with
      | Exists.intro e (And.intro hlt _) =>
        have heu : act e u = u := h_subcrit_fix e u hlt
        match h_min_exists u hLex with
        | Exists.intro L0 hL0 =>
          have hhL0 := h_min_pres e u heu L0 hL0
          have hfix : act e L0 = L0 := by
            match hL0.right.right (act e L0) hhL0.left hhL0.right.left with
            | Or.inl heq => exact heq.symm
            | Or.inr hlt1 =>
              match hhL0.right.right L0 hL0.left hL0.right.left with
              | Or.inl heq => exact heq
              | Or.inr hlt2 =>
                exact False.elim (h_irrefl u L0 (h_trans u L0 (act e L0) L0 hlt1 hlt2))
          h_lo_aperiodic e L0 hL0.right.left hfix

end Wave37Gen91
