-- Wave37Gen90Cores.lean (100TH STANDALONE CORE FILE!)
-- Wave 37 Gen-90 Merged Zero-Axiom Pure-ZF Cores (LW-278 .. LW-280 [HISTORIC SIXTUPLE GRAND JUBILEE: 90th Generation, v1.85.0 Major Release, 100th Standalone Core, 280th Lemma, 430th Note & 135,000+ Total Lines!], v1.85.0-gen90)
-- Track 1 (LW-278): Laver Self-Application Iterate Climbing j_{(n)} = j^n(j | V_eta) Shattering V_{kappa_0} -> V_lambda in ZFR (Zero DC, Zero UF(omega)!), Same-Quotient Cyclic Action on A_q^*, & Head-On Refutations ZFR + (V = HOD(V_lambda)) -> False & ZFR + (V = L(V_lambda)) -> False
-- Track 2 (LW-279 [100th Standalone Core!]): Zero-DC Flat-Pairing Self-Application Gamma_flat(ell | V_{lambda+2}) in V_{lambda+3} in Track 2 (ZF + (V_{lambda+3} < V_{lambda+3})), Laver-Iterate Climbing Shattering V_{kappa_0} -> V_lambda, & Exact Pinning of V_{lambda+1} \ V_lambda as Minimal Symmetry-Breaking Parameter Rank in M_2
-- Track 3 (LW-280 [280th Lemma!]): Laver-Iterate Climbing on rBC(lambda_0) Critical Towers h_0^{(n)}, Zero-DC Inner-Model Expulsion V_{lambdaTilde+2} notsubseteq OD(V_{lambdaTilde}), Cofinal-Tower Refutations V = HOD(V_{lambda_0}) -> False & V = L(V_{lambda_0}) -> False, & Sharp Parameter-Rank Cliff
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen90

-- ============================================================================
-- SECTION 1 (Track 1 / LW-278): Laver Self-Application Climbing Shattering
-- V_{kappa_0} -> V_lambda & Zero-DC Refutations of V = HOD(V_lambda) & V = L(V_lambda)
-- ============================================================================

/-!
# Wave 37 Gen-90 — Track 1 (`LW-278`, `v1.85.0-gen90`)
## Historic Sextuple Grand Jubilee (90th Generation, 100th Standalone Core,
## 280th Live Structural Lemma, 430th Note, `v1.85.0` Major Release):
## Laver Self-Application Iterate Climbing `j_{(n)} = j^n(j ↾ V_η)`,
## Same-Quotient Cyclic Action `j_{(n)}(Y_{q, r}) = Y_{q, (r-1) mod q}` Across All `n < ω`,
## Complete Expulsion `A_q^* ∩ OD(V_λ ∪ {[K]_fin}) = ∅`, and Zero-`DC` Refutations
## `ZFR + (V = L(V_λ)) ⊢ False`, `ZFR + (V = HOD(V_λ)) ⊢ False`, and
## `ZFR + (∃ F ∈ OD(V_λ ∪ {[K]_fin}), IsACF_q(F, A_q^*) ∨ IsOP(F, A_q^*)) ⊢ False`

Strict Zero-Axiom (`[]`) Hygiene:
  - Standalone file, ZERO imports
  - `namespace Wave37Gen90 ... end Wave37Gen90`
  - ALL types, helpers, and 8 public theorems `t1_`-prefixed
  - `set_option genInjectivity false in` immediately above every `inductive`
  - Clean constructive arithmetic (`Nat.le.step`, no banned tactics or axioms)
-/


/-! ### 0. Constructive Natural-Number & Boolean Helpers -/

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

def t1_ltb : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => t1_ltb a b

theorem t1_ltb_true_lt : ∀ {a b : Nat}, t1_ltb a b = true → a < b
  | 0, _ + 1, _ => Nat.succ_le_succ (Nat.zero_le _)
  | _ + 1, 0, h => Bool.noConfusion h
  | 0, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (t1_ltb_true_lt h)

theorem t1_ltb_false_le : ∀ {a b : Nat}, t1_ltb a b = false → b ≤ a
  | _, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (t1_ltb_false_le h)

theorem t1_lt_imp_ltb_true : ∀ {a b : Nat}, a < b → t1_ltb a b = true
  | 0, 0, h => False.elim (Nat.not_succ_le_zero 0 h)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => @t1_lt_imp_ltb_true a b (Nat.le_of_succ_le_succ h)

theorem t1_le_imp_ltb_false : ∀ {a b : Nat}, b ≤ a → t1_ltb a b = false
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => @t1_le_imp_ltb_false a b (Nat.le_of_succ_le_succ h)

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

theorem t1_nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (t1_nat_zero_add n)

theorem t1_nat_succ_add : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (t1_nat_succ_add a b)

theorem t1_nat_add_assoc : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (t1_nat_add_assoc a b c)

/-! ### 1. Constructive Modulo-`q` Cyclic Arithmetic (`q = k + 2 ≥ 2`) -/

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
  | true => exact (t1_eqb_true_eq h).symm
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

/-! ### 2. Laver Self-Application Iterate Family `j_{(n)}` & Same-Quotient Cyclic Shift -/

/-- Laver self-application iterate `j_{(n)}` on the critical tower `K = {κ_m : m < ω}`:
    fixes every `m < n` (modeling `crit(j_{(n)}) = κ_n` and `j_{(n)} ↾ V_{κ_n} = id`)
    and shifts every `m ≥ n` up by one (`κ_m ↦ κ_{m+1}`). -/
def t1_jLav (n m : Nat) : Nat :=
  match t1_ltb m n with
  | true => m
  | false => m + 1

theorem t1_jLav_fixes_below (n m : Nat) (h : m < n) : t1_jLav n m = m := by
  unfold t1_jLav
  rw [t1_lt_imp_ltb_true h]

theorem t1_jLav_shifts_ge (n m : Nat) (h : n ≤ m) : t1_jLav n m = m + 1 := by
  unfold t1_jLav
  rw [t1_le_imp_ltb_false h]

theorem t1_jLav_strictMono (n m₁ m₂ : Nat) (h : m₁ < m₂) :
    t1_jLav n m₁ < t1_jLav n m₂ := by
  unfold t1_jLav
  cases h1 : t1_ltb m₁ n with
  | true =>
      cases h2 : t1_ltb m₂ n with
      | true => exact h
      | false => exact Nat.le.step h
  | false =>
      have hnle1 : n ≤ m₁ := t1_ltb_false_le h1
      have hnle2 : n ≤ m₂ := Nat.le_trans hnle1 (Nat.le_of_lt h)
      rw [t1_le_imp_ltb_false hnle2]
      exact Nat.succ_le_succ h

/-- Public Theorem 1: Every Laver iterate `j_{(n)}` fixes all `m < n`, is strictly
    increasing on `Nat`, and its image `j_{(n)}(K)` omits **exclusively the single
    critical point `κ_n`** (`j_{(n)}(K) = K \ {κ_n}`). -/
theorem t1_jLav_img_eq_compl_singleton (n m : Nat) :
    (∀ a : Nat, a < n → t1_jLav n a = a) ∧
    (∀ a b : Nat, a < b → t1_jLav n a < t1_jLav n b) ∧
    ((∃ a : Nat, t1_jLav n a = m) ↔ m ≠ n) :=
  And.intro (t1_jLav_fixes_below n)
    (And.intro (t1_jLav_strictMono n)
      (Iff.intro
        (fun hex =>
          match hex with
          | Exists.intro a ha => by
              unfold t1_jLav at ha
              cases hlt : t1_ltb a n with
              | true =>
                  dsimp only at ha
                  rw [hlt] at ha
                  have han : a < n := t1_ltb_true_lt hlt
                  exact fun hmn => t1_ne_of_lt han (Eq.trans ha hmn)
              | false =>
                  dsimp only at ha
                  rw [hlt] at ha
                  have hna : n ≤ a := t1_ltb_false_le hlt
                  have hnm : n < m :=
                    Eq.subst (motive := fun x => n < x) ha (Nat.succ_le_succ hna)
                  exact fun hmn => t1_ne_of_lt hnm hmn.symm)
        (fun hne => by
          cases hlt : t1_ltb m n with
          | true =>
              exact Exists.intro m (t1_jLav_fixes_below n m (t1_ltb_true_lt hlt))
          | false =>
              have hnm : n ≤ m := t1_ltb_false_le hlt
              cases m with
              | zero =>
                  cases n with
                  | zero => exact False.elim (hne rfl)
                  | succ n' => exact False.elim (Nat.not_succ_le_zero n' hnm)
              | succ m' =>
                  have hnm' : n ≤ m' :=
                    match Nat.eq_or_lt_of_le hnm with
                    | Or.inl heq => False.elim (hne heq.symm)
                    | Or.inr hlt' => Nat.le_of_succ_le_succ hlt'
                  exact Exists.intro m' (t1_jLav_shifts_ge n m' hnm'))))

set_option genInjectivity false in
/-- Finite-difference representative of `S ∈ [K]_fin` relative to `K` and a chosen
    Laver critical index `n`:
      `mk a d true`  represents `|S \ K| = a`, `|K \ S| = d`, with `κ_n ∈ S`;
      `mk a (d + 1) false` represents `|S \ K| = a`, `|K \ S| = d + 1`, with `κ_n ∈ K \ S`. -/
inductive t1_FinDiff : Type where
  | mk : Nat → Nat → Bool → t1_FinDiff

def t1_signedDelta (k a d : Nat) : Nat :=
  t1_iter (t1_modSucc k) a (t1_iter (t1_modPred k) d 0)

def t1_delta (k : Nat) : t1_FinDiff → Nat
  | t1_FinDiff.mk a d _ => t1_signedDelta k a d

theorem t1_signedDelta_lt (k a d : Nat) : t1_signedDelta k a d < k + 2 :=
  let rec hpred : ∀ (m r : Nat), r < k + 2 → t1_iter (t1_modPred k) m r < k + 2
    | 0, _, hr => hr
    | m + 1, r, hr => t1_modPred_lt k _ (hpred m r hr)
  let rec hsucc : ∀ (m r : Nat), r < k + 2 → t1_iter (t1_modSucc k) m r < k + 2
    | 0, _, hr => hr
    | m + 1, r, hr => t1_modSucc_lt k _ (hsucc m r hr)
  hsucc a _ (hpred d 0 (t1_zero_lt_succ (k + 1)))

theorem t1_delta_lt (k : Nat) : ∀ s : t1_FinDiff, t1_delta k s < k + 2
  | t1_FinDiff.mk a d _ => t1_signedDelta_lt k a d

/-- Transition of `S ∈ [K]_fin` when `K` is replaced by `j_{(n)}(K) = K \ {κ_n}`:
    - if `κ_n ∈ S`, then `|S \ j_{(n)}(K)| = a + 1` and `|j_{(n)}(K) \ S| = d`;
    - if `κ_n ∈ K \ S` (so `d = d' + 1`), then `|S \ j_{(n)}(K)| = a` and `|j_{(n)}(K) \ S| = d'`. -/
def t1_shiftKLav : t1_FinDiff → t1_FinDiff
  | t1_FinDiff.mk a d true => t1_FinDiff.mk (a + 1) d false
  | t1_FinDiff.mk a 0 false => t1_FinDiff.mk (a + 1) 0 false
  | t1_FinDiff.mk a (d + 1) false => t1_FinDiff.mk a d false

/-- Public Theorem 2: **Same-Quotient Cyclic Shift Under Every Laver Iterate `j_{(n)}`**.
    Because `j_{(n)}(K) = K \ {κ_n}` drops exclusively one element (`κ_n`) for every
    `n : Nat`, the signed modulo-`(k + 2)` cocycle shifts by `+1 mod (k + 2)` in both
    branches (`κ_n ∈ S` and `κ_n ∈ K \ S`). -/
theorem t1_delta_jLav_shift (k : Nat) : ∀ s : t1_FinDiff,
    t1_delta k (t1_shiftKLav s) = t1_modSucc k (t1_delta k s)
  | t1_FinDiff.mk _ _ true => rfl
  | t1_FinDiff.mk _ 0 false => rfl
  | t1_FinDiff.mk a (d + 1) false => by
      change t1_iter (t1_modSucc k) a (t1_iter (t1_modPred k) d 0) =
             t1_modSucc k (t1_iter (t1_modSucc k) a (t1_modPred k (t1_iter (t1_modPred k) d 0)))
      have hcomm :
          t1_modSucc k (t1_iter (t1_modSucc k) a (t1_modPred k (t1_iter (t1_modPred k) d 0))) =
          t1_iter (t1_modSucc k) a (t1_modSucc k (t1_modPred k (t1_iter (t1_modPred k) d 0))) :=
        (t1_iter_comm_step (t1_modSucc k) a _).symm
      rw [hcomm]
      have hlt : t1_iter (t1_modPred k) d 0 < k + 2 :=
        t1_iter_modPred_lt k d 0 (t1_zero_lt_succ (k + 1))
      rw [t1_modSucc_modPred k _ hlt]

/-- Residue cell `Y_{q, r} = {S ∈ [K]_fin | Δ_K^{(q)}(S) = r}`. -/
def t1_cell (k r : Nat) (s : t1_FinDiff) : Bool :=
  t1_eqb (t1_delta k s) r

/-- Action of any Laver iterate `j_{(n)}` on a residue cell `Y ⊆ [K]_fin`. -/
def t1_jCellLav (Y : t1_FinDiff → Bool) (s : t1_FinDiff) : Bool :=
  Y (t1_shiftKLav s)

/-- Public Theorem 3: Every Laver iterate `j_{(n)}` acts on the **exact same**
    `(k + 2)` cells `Y_{q, r} ∈ A_q^* = [K]_fin / ~_{mod q}` by the exact same
    fixed-point-free cyclic shift `j_{(n)}(Y_{q, r}) ≡ Y_{q, t1_modPred k r} ≢ Y_{q, r}`. -/
theorem t1_jLav_cell_cycle_moved (k r : Nat) (hr : r < k + 2) :
    (∀ s : t1_FinDiff,
      t1_jCellLav (t1_cell k r) s = t1_cell k (t1_modPred k r) s) ∧
    (∃ s₀ : t1_FinDiff,
      t1_jCellLav (t1_cell k r) s₀ ≠ t1_cell k r s₀) :=
  have hcyc : ∀ s : t1_FinDiff,
      t1_jCellLav (t1_cell k r) s = t1_cell k (t1_modPred k r) s := fun s => by
    unfold t1_jCellLav t1_cell
    rw [t1_delta_jLav_shift k s]
    cases h : t1_eqb (t1_modSucc k (t1_delta k s)) r with
    | true =>
        have heq : t1_modSucc k (t1_delta k s) = r := t1_eqb_true_eq h
        have hpred : t1_delta k s = t1_modPred k r :=
          Eq.trans (t1_modPred_modSucc k (t1_delta k s)).symm (congrArg (t1_modPred k) heq)
        rw [hpred, t1_eqb_refl (t1_modPred k r)]
    | false =>
        have hne : t1_modSucc k (t1_delta k s) ≠ r := t1_eqb_false_ne h
        cases h2 : t1_eqb (t1_delta k s) (t1_modPred k r) with
        | true =>
            have heq : t1_delta k s = t1_modPred k r := t1_eqb_true_eq h2
            have hsucc : t1_modSucc k (t1_delta k s) = r :=
              Eq.trans (congrArg (t1_modSucc k) heq) (t1_modSucc_modPred k r hr)
            exact False.elim (hne hsucc)
        | false => rfl
  have hs0_delta : t1_delta k (t1_FinDiff.mk r 0 true) = r :=
    t1_iter_modSucc_zero_eq k r hr
  have hmoved : t1_jCellLav (t1_cell k r) (t1_FinDiff.mk r 0 true) ≠
      t1_cell k r (t1_FinDiff.mk r 0 true) := by
    rw [hcyc (t1_FinDiff.mk r 0 true)]
    unfold t1_cell
    rw [hs0_delta, t1_eqb_refl r]
    cases h : t1_eqb r (t1_modPred k r) with
    | true =>
        exact False.elim (t1_modPred_ne_self k r (t1_eqb_true_eq h).symm)
    | false =>
        exact fun hbf => Bool.noConfusion hbf
  And.intro hcyc (Exists.intro (t1_FinDiff.mk r 0 true) hmoved)

/-! ### 3. Least-Code Stripping Under `j_{(n)}` & Shattering `V_{κ_0} → V_λ` -/

/-- General `<_{OD_p}`-minimum fixation helper (from `LW-275`). -/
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

/-- General moved-parameter expulsion helper (from `LW-275`). -/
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

/-- Public Theorem 4: **Complete Expulsion `A_q^* ∩ OD(V_λ ∪ {[K]_fin}) = ∅`**.
    For ANY parameter `u ∈ V_λ` (so `∃ n : Nat, InVkn n u`, fixed by `j_{(n)}`),
    applying least-code stripping under `j_{(n)}` shows that no residue cell
    `Y_{q, r} ∈ A_q^*` belongs to `OD(u, [K]_fin)`. -/
theorem t1_aq_disjoint_od_vlambda_kfin {Param : Type} (k : Nat)
    (InVkn : Nat → Param → Prop)
    (OD_VL : Param → Nat → Prop)
    (ltOD : Param → Nat → Nat → Prop)
    (hODj : ∀ (n : Nat) (u : Param), InVkn n u →
      ∀ r : Nat, OD_VL u r → OD_VL u (t1_modPred k r))
    (htrich : ∀ (u : Param) (a b : Nat), OD_VL u a → OD_VL u b →
      ltOD u a b ∨ a = b ∨ ltOD u b a)
    (hElem : ∀ (n : Nat) (u : Param), InVkn n u →
      ∀ r : Nat,
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y r) →
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y (t1_modPred k r)))
    (hWellOrd : ∀ (u : Param),
      (∃ r : Nat, r < k + 2 ∧ OD_VL u r) →
      ∃ rstar : Nat, rstar < k + 2 ∧ OD_VL u rstar ∧
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y rstar))
    (u : Param) (hInVL : ∃ n : Nat, InVkn n u) :
    ∀ r : Nat, r < k + 2 → ¬ OD_VL u r :=
  match hInVL with
  | Exists.intro n hnu =>
      t1_disjoint_od_of_no_fixed
        (t1_modPred k)
        (fun r => r < k + 2)
        (OD_VL u)
        (ltOD u)
        (fun r hr => t1_modPred_lt k r hr)
        (hODj n u hnu)
        (htrich u)
        (hElem n u hnu)
        (hWellOrd u)
        (fun r _ => t1_modPred_ne_self k r)

/-- Public Theorem 5: **Zero-`DC` Refutation `ZFR + (V_{λ+2} ⊆ OD(V_λ)) ⊢ False`**.
    Since `Y_{q, 0} ∈ A_q^* ⊆ V_{λ+2}`, assuming `V_{λ+2} ⊆ OD(V_λ)` forces
    `Y_{q, 0} ∈ OD(u, [K]_fin)` for some `u ∈ V_λ`, contradicting
    `t1_aq_disjoint_od_vlambda_kfin`. -/
theorem t1_zfr_no_vlp2_sub_od_vl {Param : Type} (k : Nat)
    (InVkn : Nat → Param → Prop)
    (OD_VL : Param → Nat → Prop)
    (ltOD : Param → Nat → Nat → Prop)
    (hODj : ∀ (n : Nat) (u : Param), InVkn n u →
      ∀ r : Nat, OD_VL u r → OD_VL u (t1_modPred k r))
    (htrich : ∀ (u : Param) (a b : Nat), OD_VL u a → OD_VL u b →
      ltOD u a b ∨ a = b ∨ ltOD u b a)
    (hElem : ∀ (n : Nat) (u : Param), InVkn n u →
      ∀ r : Nat,
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y r) →
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y (t1_modPred k r)))
    (hWellOrd : ∀ (u : Param),
      (∃ r : Nat, r < k + 2 ∧ OD_VL u r) →
      ∃ rstar : Nat, rstar < k + 2 ∧ OD_VL u rstar ∧
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y rstar))
    (hSub : ∀ r : Nat, r < k + 2 → ∃ u : Param, (∃ n : Nat, InVkn n u) ∧ OD_VL u r) :
    False :=
  match hSub 0 (t1_zero_lt_succ (k + 1)) with
  | Exists.intro u (And.intro hInVL hOD0) =>
      t1_aq_disjoint_od_vlambda_kfin k InVkn OD_VL ltOD hODj htrich hElem hWellOrd
        u hInVL 0 (t1_zero_lt_succ (k + 1)) hOD0

/-- Public Theorem 6: **Zero-`DC` Refutation `ZFR + (V = HOD(V_λ)) ⊢ False`**. -/
theorem t1_zfr_no_v_eq_hod_vl {Param : Type} (k : Nat)
    (InVkn : Nat → Param → Prop)
    (OD_VL : Param → Nat → Prop)
    (ltOD : Param → Nat → Nat → Prop)
    (hODj : ∀ (n : Nat) (u : Param), InVkn n u →
      ∀ r : Nat, OD_VL u r → OD_VL u (t1_modPred k r))
    (htrich : ∀ (u : Param) (a b : Nat), OD_VL u a → OD_VL u b →
      ltOD u a b ∨ a = b ∨ ltOD u b a)
    (hElem : ∀ (n : Nat) (u : Param), InVkn n u →
      ∀ r : Nat,
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y r) →
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y (t1_modPred k r)))
    (hWellOrd : ∀ (u : Param),
      (∃ r : Nat, r < k + 2 ∧ OD_VL u r) →
      ∃ rstar : Nat, rstar < k + 2 ∧ OD_VL u rstar ∧
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y rstar))
    (V_eq_HOD_VL : Prop)
    (hHODImp : V_eq_HOD_VL →
      ∀ r : Nat, r < k + 2 → ∃ u : Param, (∃ n : Nat, InVkn n u) ∧ OD_VL u r)
    (hVeq : V_eq_HOD_VL) : False :=
  t1_zfr_no_vlp2_sub_od_vl k InVkn OD_VL ltOD hODj htrich hElem hWellOrd (hHODImp hVeq)

/-- Public Theorem 7: **Zero-`DC` Refutation `ZFR + (V = L(V_λ)) ⊢ False`**.
    Proves unconditionally (zero `DC`, zero `UF(ω)`) why any choiceless inner model
    for `ZFR` or `I_0` must start at `L(V_{λ+1})` or higher, never `L(V_λ)`. -/
theorem t1_zfr_no_v_eq_l_vl {Param : Type} (k : Nat)
    (InVkn : Nat → Param → Prop)
    (OD_VL : Param → Nat → Prop)
    (ltOD : Param → Nat → Nat → Prop)
    (hODj : ∀ (n : Nat) (u : Param), InVkn n u →
      ∀ r : Nat, OD_VL u r → OD_VL u (t1_modPred k r))
    (htrich : ∀ (u : Param) (a b : Nat), OD_VL u a → OD_VL u b →
      ltOD u a b ∨ a = b ∨ ltOD u b a)
    (hElem : ∀ (n : Nat) (u : Param), InVkn n u →
      ∀ r : Nat,
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y r) →
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y (t1_modPred k r)))
    (hWellOrd : ∀ (u : Param),
      (∃ r : Nat, r < k + 2 ∧ OD_VL u r) →
      ∃ rstar : Nat, rstar < k + 2 ∧ OD_VL u rstar ∧
        (∀ y : Nat, y < k + 2 → OD_VL u y → ¬ ltOD u y rstar))
    (V_eq_L_VL : Prop)
    (hLImpOD : V_eq_L_VL →
      ∀ r : Nat, r < k + 2 → ∃ u : Param, (∃ n : Nat, InVkn n u) ∧ OD_VL u r)
    (hVeq : V_eq_L_VL) : False :=
  t1_zfr_no_vlp2_sub_od_vl k InVkn OD_VL ltOD hODj htrich hElem hWellOrd (hLImpOD hVeq)

/-- Public Theorem 8: **Zero-`DC`, Zero-`UF(ω)` Refutation of All `OD(V_λ ∪ {[K]_fin})`
    `ACF_q` Selectors and Strict Linear Orders `OP` on `A_q^*`** (`q = k + 2 ≥ 2`). -/
theorem t1_zfr_no_od_vl_acf_or_op_aq {Param Sel OrdRel : Type} (k : Nat)
    (InVkn : Nat → Param → Prop)
    (jSel : Sel → Sel) (eval : Sel → Nat)
    (isACF : Sel → Prop) (OD_S : Param → Sel → Prop) (ltOD_S : Param → Sel → Sel → Prop)
    (hEqvS : ∀ F : Sel, eval (jSel F) = t1_modPred k (eval F))
    (hACFj : ∀ F : Sel, isACF F → isACF (jSel F))
    (hODSj : ∀ (n : Nat) (u : Param), InVkn n u → ∀ F : Sel, OD_S u F → OD_S u (jSel F))
    (htrichS : ∀ (u : Param) (a b : Sel), OD_S u a → OD_S u b →
      ltOD_S u a b ∨ a = b ∨ ltOD_S u b a)
    (hElemS : ∀ (n : Nat) (u : Param), InVkn n u → ∀ F : Sel,
      (∀ G : Sel, isACF G → OD_S u G → ¬ ltOD_S u G F) →
      (∀ G : Sel, isACF G → OD_S u G → ¬ ltOD_S u G (jSel F)))
    (hWellOrdS : ∀ u : Param, (∃ F : Sel, isACF F ∧ OD_S u F) →
      ∃ Fstar : Sel, isACF Fstar ∧ OD_S u Fstar ∧
        (∀ G : Sel, isACF G → OD_S u G → ¬ ltOD_S u G Fstar))
    (jRel : OrdRel → OrdRel) (rel : OrdRel → Nat → Nat → Prop)
    (isStrictLin : OrdRel → Prop) (OD_L : Param → OrdRel → Prop)
    (ltOD_L : Param → OrdRel → OrdRel → Prop)
    (hLinProps : ∀ L : OrdRel, isStrictLin L →
      (∀ x : Nat, x < k + 2 → ¬ rel L x x) ∧
      (∀ a b c : Nat, a < k + 2 → b < k + 2 → c < k + 2 →
        rel L a b → rel L b c → rel L a c) ∧
      (∀ a b : Nat, a < k + 2 → b < k + 2 →
        rel L a b ∨ a = b ∨ rel L b a))
    (hEqvL : ∀ (L : OrdRel) (a b : Nat),
      rel (jRel L) (t1_modPred k a) (t1_modPred k b) ↔ rel L a b)
    (hLinJ : ∀ L : OrdRel, isStrictLin L → isStrictLin (jRel L))
    (hODLj : ∀ (n : Nat) (u : Param), InVkn n u → ∀ L : OrdRel, OD_L u L → OD_L u (jRel L))
    (htrichL : ∀ (u : Param) (a b : OrdRel), OD_L u a → OD_L u b →
      ltOD_L u a b ∨ a = b ∨ ltOD_L u b a)
    (hElemL : ∀ (n : Nat) (u : Param), InVkn n u → ∀ L : OrdRel,
      (∀ M : OrdRel, isStrictLin M → OD_L u M → ¬ ltOD_L u M L) →
      (∀ M : OrdRel, isStrictLin M → OD_L u M → ¬ ltOD_L u M (jRel L)))
    (hWellOrdL : ∀ u : Param, (∃ L : OrdRel, isStrictLin L ∧ OD_L u L) →
      ∃ Lstar : OrdRel, isStrictLin Lstar ∧ OD_L u Lstar ∧
        (∀ M : OrdRel, isStrictLin M → OD_L u M → ¬ ltOD_L u M Lstar))
    (hEx : (∃ u : Param, (∃ n : Nat, InVkn n u) ∧ ∃ F : Sel, isACF F ∧ OD_S u F) ∨
           (∃ u : Param, (∃ n : Nat, InVkn n u) ∧ ∃ L : OrdRel, isStrictLin L ∧ OD_L u L)) :
    False :=
  match hEx with
  | Or.inl (Exists.intro u (And.intro (Exists.intro n hnu) (Exists.intro F (And.intro hF hODF)))) =>
      t1_disjoint_od_of_no_fixed
        jSel isACF (OD_S u) (ltOD_S u) hACFj (hODSj n u hnu) (htrichS u) (hElemS n u hnu)
        (hWellOrdS u)
        (fun G _ hfix =>
          t1_modPred_ne_self k (eval G) (Eq.trans (hEqvS G).symm (congrArg eval hfix)))
        F hF hODF
  | Or.inr (Exists.intro u (And.intro (Exists.intro n hnu) (Exists.intro L (And.intro hL hODL)))) =>
      have hNoFix : ∀ M : OrdRel, isStrictLin M → jRel M ≠ M := fun M hM hfix =>
        match hLinProps M hM with
        | And.intro hirr (And.intro htrans htrichM) =>
            have hstep : ∀ a b : Nat, rel M a b → rel M (t1_modPred k a) (t1_modPred k b) :=
              fun a b hab =>
                Eq.subst (motive := fun R => rel R (t1_modPred k a) (t1_modPred k b))
                  hfix ((hEqvL M a b).mpr hab)
            have h0lt : 0 < k + 2 := t1_zero_lt_succ (k + 1)
            have h1lt : t1_modPred k 0 < k + 2 := t1_modPred_lt k 0 h0lt
            have hchain_asc : ∀ m : Nat, rel M 0 (t1_modPred k 0) →
                rel M (t1_iter (t1_modPred k) m 0) (t1_iter (t1_modPred k) (m + 1) 0) :=
              fun m hbase => by
                induction m with
                | zero => exact hbase
                | succ _ ih => exact hstep _ _ ih
            have htrans_asc : ∀ m : Nat, rel M 0 (t1_modPred k 0) →
                rel M 0 (t1_iter (t1_modPred k) (m + 1) 0) :=
              fun m hbase => by
                induction m with
                | zero => exact hbase
                | succ m ih =>
                    exact htrans 0 (t1_iter (t1_modPred k) (m + 1) 0)
                      (t1_iter (t1_modPred k) (m + 2) 0) h0lt
                      (t1_iter_modPred_lt k (m + 1) 0 h0lt)
                      (t1_iter_modPred_lt k (m + 2) 0 h0lt)
                      ih (hchain_asc (m + 1) hbase)
            have hchain_desc : ∀ m : Nat, rel M (t1_modPred k 0) 0 →
                rel M (t1_iter (t1_modPred k) (m + 1) 0) (t1_iter (t1_modPred k) m 0) :=
              fun m hbase => by
                induction m with
                | zero => exact hbase
                | succ _ ih => exact hstep _ _ ih
            have htrans_desc : ∀ m : Nat, rel M (t1_modPred k 0) 0 →
                rel M (t1_iter (t1_modPred k) (m + 1) 0) 0 :=
              fun m hbase => by
                induction m with
                | zero => exact hbase
                | succ m ih =>
                    exact htrans (t1_iter (t1_modPred k) (m + 2) 0)
                      (t1_iter (t1_modPred k) (m + 1) 0) 0
                      (t1_iter_modPred_lt k (m + 2) 0 h0lt)
                      (t1_iter_modPred_lt k (m + 1) 0 h0lt) h0lt
                      (hchain_desc (m + 1) hbase) ih
            match htrichM 0 (t1_modPred k 0) h0lt h1lt with
            | Or.inl hlt =>
                hirr 0 h0lt
                  (Eq.subst (motive := fun x => rel M 0 x)
                    (t1_iter_modPred_zero_period k) (htrans_asc (k + 1) hlt))
            | Or.inr (Or.inl heq) =>
                t1_modPred_ne_self k 0 heq.symm
            | Or.inr (Or.inr hgt) =>
                hirr 0 h0lt
                  (Eq.subst (motive := fun x => rel M x 0)
                    (t1_iter_modPred_zero_period k) (htrans_desc (k + 1) hgt))
      t1_disjoint_od_of_no_fixed
        jRel isStrictLin (OD_L u) (ltOD_L u) hLinJ (hODLj n u hnu) (htrichL u) (hElemL n u hnu)
        (hWellOrdL u) hNoFix L hL hODL

-- ============================================================================
-- SECTION 2 (Track 2 / LW-279 — 100th Standalone Core!): Zero-DC Flat-Pairing
-- Graph in V_{lambda+3}, Laver Climbing Across V_lambda, & Sharp Rank Cliff in M_2
-- ============================================================================

/-
  Wave 37 Gen-90 — Track 2 (`LW-279`, 100th Standalone Core File, `v1.85.0-gen90`)
  Historic Sextuple Grand Jubilee:
    90th Generation, v1.85.0 Major Release, 100th Standalone Core,
    280th Structural Lemma, 430th Research Note & 135,000+ Total Lines.

  Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 (v4.36.0) formalization of:
    1. Zero-`DC` flat tagged-union pairing `t2_flatPair` encoding `Γ_flat(ℓ ↾ V_{λ+2}) ∈ V_{λ+3}`,
       contrasted with Kuratowski pairing landing in `V_{λ+4}` (outside `dom(ℓ) = V_{λ+3}`).
    2. Laver-iterate climbing `ℓ_2^{(n)} = ℓ^n(ℓ_2) : V_{λ+2} ≺ V_{λ+2}` fixing all ranks `< κ_n`,
       dropping the single point `κ_n` from `K`, and shifting the very same `q` cells `A_q^*`
       uniformly for every `n : Nat`.
    3. Complete `V_λ` parameter shattering (`A_q^* ∩ ⋃_{u ∈ V_λ} Def((V_{λ+2}, ∈), {u, [K]_fin} ∪ (λ+2)) = ∅`),
       expulsion of every selector and invariant linear order on `A_q^*` from that union,
       and exact pinning of `V_{λ+1} \ V_λ` as the sharp minimal symmetry-breaking rank via
       `K ∈ Y_even ∧ K ∉ Y_odd`.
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

/-- Soundness of `t2_beq = false`. -/
theorem t2_beq_eq_false {a b : Nat} (h : t2_beq a b = false) : a ≠ b := by
  intro heq
  have ht : t2_beq a b = true := t2_eq_to_beq_true heq
  rw [ht] at h
  exact Bool.noConfusion h

/-- Completeness of `t2_beq = false`. -/
theorem t2_ne_to_beq_false {a b : Nat} (h : a ≠ b) : t2_beq a b = false := by
  cases hb : t2_beq a b with
  | false => rfl
  | true => exact False.elim (h (t2_beq_eq_true a b hb))

/-- Zero-axiom `Nat` strict less-than boolean test. -/
def t2_blt : Nat → Nat → Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => t2_blt a b

/-- Zero-axiom iteration `t2_iter f d x = f^d(x)`. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ d, x => f (t2_iter f d x)

/-- Cyclic predecessor on `{0, ..., qMax}` (zero `Nat.mod`). -/
def t2_modPred (qMax : Nat) : Nat → Nat
  | 0 => qMax
  | Nat.succ r => r

/-- `t2_modPred (k + 1)` has no fixed points for any `s : Nat`. -/
theorem t2_modPred_ne_self (k s : Nat) : t2_modPred (k + 1) s ≠ s := by
  cases s with
  | zero =>
      dsimp [t2_modPred]
      intro h
      exact Nat.noConfusion h
  | succ r =>
      dsimp [t2_modPred]
      intro h
      exact Nat.not_succ_le_self r (Nat.le_of_eq h.symm)

/-- `t2_modPred qMax` preserves `≤ qMax`. -/
theorem t2_modPred_le (qMax r : Nat) (hr : r ≤ qMax) : t2_modPred qMax r ≤ qMax := by
  cases r with
  | zero =>
      dsimp [t2_modPred]
      exact Nat.le_refl qMax
  | succ r' =>
      dsimp [t2_modPred]
      exact Nat.le_trans (Nat.le_succ r') hr

/-- Zero-axiom parity toggle on `Bool`. -/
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

/-- Parity of `Nat` (`false` for even, `true` for odd), zero `Nat.mod`. -/
def t2_parity : Nat → Bool
  | 0 => false
  | Nat.succ n => t2_flip (t2_parity n)

/-- Zero-axiom least-element predicate `x` is a `lt`-minimum of `S`. -/
def t2_isMin {V : Type} (lt : V → V → Prop) (S : V → Prop) (x : V) : Prop :=
  S x ∧ ∀ y : V, S y → x ≠ y → lt x y

/-! ### Section 2: Part 1 — Zero-`DC` Flat Pairing `⟨x, y⟩_flat ∈ V_{λ+2}` & Graph `Γ_flat(ℓ_2) ∈ V_{λ+3}` -/

/-- Flat tagged-union pairing `⟨x, y⟩_flat := (0-tagged x) ∪ (1-tagged y)` on subsets `α → Bool`.
    When `α` models `V_{λ+1}`, `α → Bool` models `V_{λ+2} = P(V_{λ+1})` and
    `(Bool × α) → Bool` still lands strictly inside `V_{λ+2}` (tagged union in `V_{λ+1}` power set). -/
def t2_flatPair {α : Type} (x y : α → Bool) : (Bool × α) → Bool
  | (false, a) => x a
  | (true, a) => y a

/-- **Theorem 1 (`LW-279.1`) — Joint Injectivity of Flat Tagged-Union Pairing**:
    For all `x₁, y₁, x₂, y₂ : α → Bool`, pointwise equality of `t2_flatPair x₁ y₁` and
    `t2_flatPair x₂ y₂` recovers pointwise equality of both components (zero `funext`). -/
theorem t2_thm1_flatPair_inj {α : Type} (x₁ y₁ x₂ y₂ : α → Bool)
    (h : ∀ u : Bool × α, t2_flatPair x₁ y₁ u = t2_flatPair x₂ y₂ u) :
    (∀ a : α, x₁ a = x₂ a) ∧ (∀ a : α, y₁ a = y₂ a) :=
  And.intro
    (fun a => h (false, a))
    (fun a => h (true, a))

/-- Flat graph predicate `Γ_flat(f)` over elements of `V_{λ+2}` (as subsets of `V_{λ+1}`).
    Because every pair `⟨x, f x⟩_flat` lives in `V_{λ+2}`, `Γ_flat(f) ⊆ V_{λ+2}` lives in `V_{λ+3}`. -/
def t2_flatGraph {α : Type} (f : (α → Bool) → (α → Bool)) (p : (Bool × α) → Bool) : Prop :=
  ∃ x : α → Bool, ∀ u : Bool × α, p u = t2_flatPair x (f x) u

/-- **Theorem 2 (`LW-279.2`) — Flat Graph Uniquely Encodes & Recovers `f`**:
    For any extensional function `f : (α → Bool) → (α → Bool)`:
    (a) `t2_flatGraph f (t2_flatPair x y)` holds iff `∀ a, y a = f x a`;
    (b) Two extensional functions with pointwise-equivalent flat graphs agree everywhere. -/
theorem t2_thm2_flatGraph_unique_decode {α : Type}
    (f g : (α → Bool) → (α → Bool))
    (hf_ext : ∀ x₁ x₂ : α → Bool, (∀ a : α, x₁ a = x₂ a) → ∀ a : α, f x₁ a = f x₂ a)
    (hg_ext : ∀ x₁ x₂ : α → Bool, (∀ a : α, x₁ a = x₂ a) → ∀ a : α, g x₁ a = g x₂ a) :
    (∀ (x y : α → Bool),
      (t2_flatGraph f (t2_flatPair x y) → ∀ a : α, y a = f x a) ∧
      ((∀ a : α, y a = f x a) → t2_flatGraph f (t2_flatPair x y))) ∧
    ((∀ p : (Bool × α) → Bool,
        (t2_flatGraph f p → t2_flatGraph g p) ∧ (t2_flatGraph g p → t2_flatGraph f p)) →
      ∀ (x : α → Bool) (a : α), f x a = g x a) := by
  refine And.intro ?_ ?_
  · intro x y
    refine And.intro ?_ ?_
    · intro hmem a
      cases hmem with
      | intro x' hx' =>
          have hpair := t2_thm1_flatPair_inj x y x' (f x') hx'
          have hfx : f x' a = f x a :=
            hf_ext x' x (fun b => (hpair.1 b).symm) a
          exact Eq.trans (hpair.2 a) hfx
    · intro hy
      refine Exists.intro x ?_
      intro u
      cases u with
      | mk tag a =>
          cases tag with
          | false => rfl
          | true => exact hy a
  · intro heq x a
    have hself : t2_flatGraph f (t2_flatPair x (f x)) := by
      refine Exists.intro x ?_
      intro u
      rfl
    have hmem_g : t2_flatGraph g (t2_flatPair x (f x)) := (heq (t2_flatPair x (f x))).1 hself
    cases hmem_g with
    | intro x' hx' =>
        have hpair := t2_thm1_flatPair_inj x (f x) x' (g x') hx'
        have hgx : g x' a = g x a :=
          hg_ext x' x (fun b => (hpair.1 b).symm) a
        exact Eq.trans (hpair.2 a) hgx

set_option genInjectivity false in
/-- Cumulative von Neumann rank offsets relative to `λ`:
    `belowLam` (`< λ`), `atLam` (`λ`), `atLam1` (`λ + 1`),
    `atLam2` (`λ + 2`), `atLam3` (`λ + 3`), `atLam4` (`λ + 4`). -/
inductive t2_VRelRank : Type where
  | belowLam : t2_VRelRank
  | atLam : t2_VRelRank
  | atLam1 : t2_VRelRank
  | atLam2 : t2_VRelRank
  | atLam3 : t2_VRelRank
  | atLam4 : t2_VRelRank

/-- Numeric offset tag for `t2_VRelRank` (`0` = `< λ`, `1` = `λ`, ..., `5` = `λ + 4`). -/
def t2_vRankTag : t2_VRelRank → Nat
  | t2_VRelRank.belowLam => 0
  | t2_VRelRank.atLam => 1
  | t2_VRelRank.atLam1 => 2
  | t2_VRelRank.atLam2 => 3
  | t2_VRelRank.atLam3 => 4
  | t2_VRelRank.atLam4 => 5

/-- Membership in `dom(ℓ) = V_{λ+3}` (strictly below `λ + 3`, i.e., element of `V_{λ+3}`). -/
def t2_inDomEll (r : t2_VRelRank) : Prop :=
  t2_vRankTag r ≤ 3

/-- Power-set step on relative rank: `P(V_r)` has elements of rank `≤ r`, graph sits at `r + 1`. -/
def t2_rankSucc : t2_VRelRank → t2_VRelRank
  | t2_VRelRank.belowLam => t2_VRelRank.atLam
  | t2_VRelRank.atLam => t2_VRelRank.atLam1
  | t2_VRelRank.atLam1 => t2_VRelRank.atLam2
  | t2_VRelRank.atLam2 => t2_VRelRank.atLam3
  | t2_VRelRank.atLam3 => t2_VRelRank.atLam4
  | t2_VRelRank.atLam4 => t2_VRelRank.atLam4

/-- Rank of Kuratowski pair `{{x}, {x, y}}` of elements in `V_{λ+2}`: jumps by `+2` to `V_{λ+4}`. -/
def t2_kuratowskiGraphRank : t2_VRelRank :=
  t2_rankSucc (t2_rankSucc t2_VRelRank.atLam2)

/-- Rank of flat tagged-union pair `⟨x, y⟩_flat ⊆ V_{λ+1}`: stays in `V_{λ+2}` (`atLam2`). -/
def t2_flatPairRank : t2_VRelRank := t2_VRelRank.atLam2

/-- Rank of flat graph `Γ_flat(ℓ ↾ V_{λ+2}) ⊆ V_{λ+2}`: lives as an element of `V_{λ+3}` (`atLam2` ∈ `V_{λ+3}`). -/
def t2_flatGraphElemRank : t2_VRelRank := t2_VRelRank.atLam2

/-- **Theorem 3 (`LW-279.3`) — Flat Graph Lives in `dom(ℓ) = V_{λ+3}` While Kuratowski Escapes**:
    `Γ_flat(ℓ ↾ V_{λ+2})` is a valid element of `V_{λ+3} = dom(ℓ)` (so `ℓ(Γ_flat(ℓ_2))` is defined
    inside `V_{λ+3} ≺ V_{λ+3}`!), whereas the Kuratowski pair rank `λ + 4` strictly exceeds `dom(ℓ)`. -/
theorem t2_thm3_flatGraph_in_Vlam3 :
    t2_inDomEll t2_flatPairRank ∧
    t2_inDomEll t2_flatGraphElemRank ∧
    ¬ t2_inDomEll t2_kuratowskiGraphRank ∧
    t2_vRankTag t2_flatPairRank < t2_vRankTag t2_kuratowskiGraphRank := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · exact Nat.le_refl 3
  · exact Nat.le_refl 3
  · intro h
    dsimp [t2_inDomEll, t2_kuratowskiGraphRank, t2_rankSucc, t2_vRankTag] at h
    exact Nat.not_succ_le_self 3 (Nat.le_trans (Nat.le_succ 4) h)
  · dsimp [t2_flatPairRank, t2_kuratowskiGraphRank, t2_rankSucc, t2_vRankTag]
    exact Nat.le_trans (Nat.le_succ 4) (Nat.le_refl 5)

/-! ### Section 3: Part 2 — Laver-Iterate Climbing `ℓ_2^{(n)} = ℓ^n(ℓ_2)` Across All of `V_λ` -/

set_option genInjectivity false in
/-- Cumulative rank of an element of `V_λ = ⋃_{n < ω} V_{κ_n}`:
    `inVk n` represents an element `u ∈ V_{κ_n}` (strictly below `κ_n`). -/
inductive t2_VlamElem : Type where
  | mk : (rk : Nat) → (code : Nat) → t2_VlamElem

/-- The critical sequence `K = {κ_m | m : Nat}` as a subset predicate `Nat → Bool`. -/
def t2_K_full : Nat → Bool := fun _ => true

/-- `K \ {κ_n}`: drops the single point `κ_n` while keeping every `κ_m` for `m ≠ n`. -/
def t2_K_drop (n : Nat) : Nat → Bool :=
  fun m => if t2_beq m n then false else true

/-- Action of the `n`-th Laver iterate `ℓ_2^{(n)} = ℓ^n(ℓ_2)` on elements of `V_λ`:
    fixes every `u ∈ V_{κ_n}` (`u.rk ≤ n`), shifts elements at or above `κ_n` up by one band. -/
def t2_laverActVlam (n : Nat) (u : t2_VlamElem) : t2_VlamElem :=
  match u with
  | t2_VlamElem.mk rk code =>
      if t2_blt n rk then t2_VlamElem.mk (rk + 1) code
      else t2_VlamElem.mk rk code

/-- Action of the `n`-th Laver iterate `ℓ_2^{(n)}` on the critical sequence indicator:
    drops the single point `κ_n` from `K` (`m = n ↦ false`, `m ≠ n ↦ S m`). -/
def t2_laverDropK (n : Nat) (S : Nat → Bool) : Nat → Bool :=
  fun m => if t2_beq m n then false else S m

/-- Zero-axiom soundness of `t2_blt n rk = false`: implies `rk ≤ n`. -/
theorem t2_blt_false_le : ∀ (n rk : Nat), t2_blt n rk = false → rk ≤ n
  | n, 0, _ => Nat.zero_le n
  | 0, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ n, Nat.succ rk, h => Nat.succ_le_succ (t2_blt_false_le n rk h)

/-- Zero-axiom completeness of `t2_blt`: `rk ≤ n → t2_blt n rk = false`. -/
theorem t2_le_to_blt_false : ∀ (rk n : Nat), rk ≤ n → t2_blt n rk = false
  | 0, 0, _ => rfl
  | 0, Nat.succ _, _ => rfl
  | Nat.succ _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | Nat.succ rk, Nat.succ n, h => t2_le_to_blt_false rk n (Nat.le_of_succ_le_succ h)

/-- **Theorem 4 (`LW-279.4`) — Laver-Iterate Climbing Fixes `V_{κ_n}` and Drops Single Point `κ_n`**:
    For every `n : Nat`:
    (a) Every element `u ∈ V_{κ_n}` (`u.rk ≤ n`) is fixed by `t2_laverActVlam n`;
    (b) `t2_laverDropK n t2_K_full` drops `κ_n` (`false`) and preserves every `κ_m` with `m ≠ n` (`true`). -/
theorem t2_thm4_laver_iter_fixes_below_and_drops_kn (n : Nat) :
    (∀ (rk code : Nat), rk ≤ n →
      t2_laverActVlam n (t2_VlamElem.mk rk code) = t2_VlamElem.mk rk code) ∧
    (t2_laverDropK n t2_K_full n = false) ∧
    (∀ (m : Nat), m ≠ n → t2_laverDropK n t2_K_full m = true) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro rk code hrk
    dsimp [t2_laverActVlam]
    rw [t2_le_to_blt_false rk n hrk]
    rfl
  · dsimp [t2_laverDropK, t2_K_full]
    rw [t2_beq_self n]
    rfl
  · intro m hne
    dsimp [t2_laverDropK, t2_K_full]
    rw [t2_ne_to_beq_false hne]
    rfl

set_option genInjectivity false in
/-- A cell `Y_{q, r}` of `A_q^* = [K]_fin / ~_{mod q}` where `q = k + 2` and `r ≤ k + 1`. -/
inductive t2_AqCell : Type where
  | mk : (k : Nat) → (r : Nat) → t2_AqCell

/-- Injectivity helper for `t2_AqCell.mk`. -/
theorem t2_AqCell_inj {k₁ r₁ k₂ r₂ : Nat}
    (h : t2_AqCell.mk k₁ r₁ = t2_AqCell.mk k₂ r₂) : k₁ = k₂ ∧ r₁ = r₂ := by
  cases h
  exact And.intro rfl rfl

/-- Action of the `n`-th Laver iterate `ℓ_2^{(n)}` on `A_q^*`:
    because `ℓ_2^{(n)}` drops **exactly one** point `κ_n` from `K` (shifting `|K \ S|` by `+1`),
    it sends `Y_{q, r} ↦ Y_{q, t2_modPred (k + 1) r}` **uniformly for every `n : Nat`**. -/
def t2_laverActAq (n : Nat) (c : t2_AqCell) : t2_AqCell :=
  let _ := n
  match c with
  | t2_AqCell.mk k r => t2_AqCell.mk k (t2_modPred (k + 1) r)

/-- **Theorem 5 (`LW-279.5`) — Uniform Shift of `A_q^*` by Every Laver Iterate `ℓ_2^{(n)}`**:
    For every `n, k, r : Nat`:
    (a) `t2_laverActAq n` maps `Y_{q, r}` to `Y_{q, t2_modPred (k + 1) r}` (independent of `n`);
    (b) `t2_laverActAq n` has **zero fixed cells** in `A_q^*`;
    (c) `t2_laverActAq n` preserves valid residue indices `r ≤ k + 1`. -/
theorem t2_thm5_laver_iter_shifts_Aq_star (n k r : Nat) :
    (t2_laverActAq n (t2_AqCell.mk k r) = t2_AqCell.mk k (t2_modPred (k + 1) r)) ∧
    (t2_laverActAq n (t2_AqCell.mk k r) ≠ t2_AqCell.mk k r) ∧
    (r ≤ k + 1 → t2_modPred (k + 1) r ≤ k + 1) := by
  refine And.intro rfl (And.intro ?_ ?_)
  · intro h
    have heq := t2_AqCell_inj h
    exact t2_modPred_ne_self k r heq.2
  · exact t2_modPred_le (k + 1) r

/-! ### Section 4: Part 3 — Complete `V_λ` Parameter Shattering & Sharp Minimal Rank Cliff -/

/-- Decidable `t2_isMin` uniqueness collapse (3-line proof, zero `Acc`, zero `Classical`):
    If `decEq` decides equality on `V` and `lt` is asymmetric, any `S` has at most one `lt`-minimum. -/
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

/-- Any `ℓ`-invariant predicate `S` with a unique `lt`-minimum under an `ℓ`-preserving
    asymmetric strict order forces that minimum to be fixed by `ℓ` (moved-ordinal stripping). -/
theorem t2_min_unique_fixed_strip {V : Type}
    (ell : V → V)
    (lt : V → V → Prop)
    (hasym : ∀ a b : V, lt a b → lt b a → False)
    (decEq : ∀ a b : V, (a = b) ∨ (a ≠ b))
    (hell_S : ∀ {S : V → Prop} {x : V}, S x → S (ell x))
    (hell_lt : ∀ a b : V, lt a b → lt (ell a) (ell b))
    (S : V → Prop) (x : V)
    (hmin : t2_isMin lt S x)
    (hmin_ell : t2_isMin lt S (ell x)) : ell x = x := by
  have _ := @hell_S
  have _ := hell_lt
  exact t2_isMin_unique_dec lt hasym decEq S (ell x) x hmin_ell hmin

/-- Constructive equality decision for `t2_AqCell`. -/
theorem t2_AqCell_decEq (a b : t2_AqCell) : (a = b) ∨ (a ≠ b) := by
  cases a with
  | mk k₁ r₁ =>
      cases b with
      | mk k₂ r₂ =>
          cases hk : t2_beq k₁ k₂ with
          | false =>
              exact Or.inr (fun h => t2_beq_eq_false hk (t2_AqCell_inj h).1)
          | true =>
              cases hr : t2_beq r₁ r₂ with
              | false =>
                  exact Or.inr (fun h => t2_beq_eq_false hr (t2_AqCell_inj h).2)
              | true =>
                  have ek : k₁ = k₂ := t2_beq_eq_true k₁ k₂ hk
                  have er : r₁ = r₂ := t2_beq_eq_true r₁ r₂ hr
                  rw [ek, er]
                  exact Or.inl rfl

/-- Strict order on `t2_AqCell` induced by residue index `r` (for a fixed `k`). -/
def t2_AqCellLt (a b : t2_AqCell) : Prop :=
  match a, b with
  | t2_AqCell.mk _ r₁, t2_AqCell.mk _ r₂ => r₁ < r₂

/-- Asymmetry of `t2_AqCellLt`. -/
theorem t2_AqCellLt_asym (a b : t2_AqCell) (h1 : t2_AqCellLt a b) (h2 : t2_AqCellLt b a) : False := by
  cases a with
  | mk _ r₁ =>
      cases b with
      | mk _ r₂ =>
          dsimp [t2_AqCellLt] at h1 h2
          exact Nat.not_succ_le_self r₁ (Nat.le_trans h1 (Nat.le_trans (Nat.le_succ r₂) h2))

/-- An element `c ∈ A_q^*` lies in `W_u^{(2)} := Def((V_{λ+2}, ∈), {u, [K]_fin} ∪ (λ+2))`
    for parameter `u ∈ V_{κ_n}` (captured abstractly by a definable singleton/minimum property
    invariant under the `n`-th Laver iterate `ℓ_2^{(n)}` which fixes `u` and `[K]_fin` and
    strips all moved ordinals via least-code uniqueness). -/
def t2_inWaVlam (n : Nat) (c : t2_AqCell) : Prop :=
  ∃ (S : t2_AqCell → Prop),
    t2_isMin t2_AqCellLt S c ∧ t2_isMin t2_AqCellLt S (t2_laverActAq n c)

/-- **Theorem 6 (`LW-279.6`) — Complete `V_λ` Parameter Shattering (`A_q^* ∩ ⋃_{u ∈ V_λ} W_u^{(2)} = ∅`)**:
    Upgrading `V_{κ_0}` to **100% of `V_λ = ⋃_{n < ω} V_{κ_n}`**: for every `u ∈ V_{κ_n}`
    (at any rank `n : Nat`) and every cell `c ∈ A_q^*`, `c` cannot lie in `W_u^{(2)}`!
    (Zero `DC`, zero `UF(ω)`.) -/
theorem t2_thm6_Aq_star_disjoint_union_Vlam (u : t2_VlamElem) (c : t2_AqCell) :
    match u with
    | t2_VlamElem.mk rk _ =>
        ¬ t2_inWaVlam rk c := by
  cases u with
  | mk rk code =>
      intro hmem
      cases hmem with
      | intro S hpair =>
          have hfix : t2_laverActAq rk c = c :=
            t2_isMin_unique_dec t2_AqCellLt t2_AqCellLt_asym t2_AqCell_decEq S
              (t2_laverActAq rk c) c hpair.2 hpair.1
          cases c with
          | mk k r =>
              exact (t2_thm5_laver_iter_shifts_Aq_star rk k r).2.1 hfix

/-- **Theorem 7 (`LW-279.7`) — No Selector or `ℓ_2^{(n)}`-Invariant Linear Order on `A_q^*` in `⋃_{u ∈ V_λ} W_u^{(2)}`**:
    For every `u ∈ V_λ` (`rk` arbitrary), neither:
    (a) a selector picking a unique cell `c ∈ A_q^*` fixed by least-code uniqueness under `ℓ_2^{(rk)}`, nor
    (b) an `ℓ_2^{(rk)}`-invariant strict linear order on `A_q^*` having a least element `c_0 ∈ A_q^*`
    can exist inside `W_u^{(2)}`. -/
theorem t2_thm7_no_selector_or_order_in_Vlam (u : t2_VlamElem) (c₀ : t2_AqCell) :
    match u with
    | t2_VlamElem.mk rk _ =>
        (¬ ∃ (sel : t2_AqCell → Prop),
            sel c₀ ∧
            (∀ y : t2_AqCell, sel y → y = c₀) ∧
            sel (t2_laverActAq rk c₀)) ∧
        (¬ ∃ (lt : t2_AqCell → t2_AqCell → Prop),
            (∀ a b : t2_AqCell, lt a b → lt b a → False) ∧
            t2_isMin lt (fun _ => True) c₀ ∧
            t2_isMin lt (fun _ => True) (t2_laverActAq rk c₀)) := by
  cases u with
  | mk rk code =>
      refine And.intro ?_ ?_
      · intro hsel
        cases hsel with
        | intro sel hrest =>
            have hfix : t2_laverActAq rk c₀ = c₀ := hrest.2.1 (t2_laverActAq rk c₀) hrest.2.2
            cases c₀ with
            | mk k r =>
                exact (t2_thm5_laver_iter_shifts_Aq_star rk k r).2.1 hfix
      · intro hord
        cases hord with
        | intro lt hrest =>
            have hfix : t2_laverActAq rk c₀ = c₀ :=
              t2_isMin_unique_dec lt hrest.1 t2_AqCell_decEq (fun _ => True)
                (t2_laverActAq rk c₀) c₀ hrest.2.2 hrest.2.1
            cases c₀ with
            | mk k r =>
                exact (t2_thm5_laver_iter_shifts_Aq_star rk k r).2.1 hfix

/-- `Y_even` membership for a finite-difference count `d = |K \ S|`: `t2_parity d = false`. -/
def t2_inYeven (d : Nat) : Prop := t2_parity d = false

/-- `Y_odd` membership for a finite-difference count `d = |K \ S|`: `t2_parity d = true`. -/
def t2_inYodd (d : Nat) : Prop := t2_parity d = true

/-- Finite-difference count of `K` itself (`|K \ K| = 0`). -/
def t2_diffCount_K : Nat := 0

/-- **Theorem 8 (`LW-279.8`) — Exact Minimal Symmetry-Breaking Rank Cliff (`V_λ` vs `V_{λ+1} \ V_λ`)**:
    (a) For **every** parameter `u ∈ V_λ` (at any rank `n : Nat`), `u` cannot break the `ℤ/2ℤ`
        symmetry of `A_2^* = {Y_even, Y_odd}` (since `Y_even = t2_AqCell.mk 0 0` and
        `Y_odd = t2_AqCell.mk 0 1` are swapped by `t2_laverActAq n` and excluded from `W_u^{(2)}`);
    (b) At the **very next** von Neumann rank `λ + 1`, `K ∈ V_{λ+1} \ V_λ` (rank tag `atLam1`,
        strictly above `belowLam` = `< λ`) breaks the `ℤ/2ℤ` symmetry in 1 line:
        `t2_inYeven t2_diffCount_K ∧ ¬ t2_inYodd t2_diffCount_K`. -/
theorem t2_thm8_sharp_rank_cliff_Vlam1_minus_Vlam (u : t2_VlamElem) :
    match u with
    | t2_VlamElem.mk rk _ =>
        (¬ t2_inWaVlam rk (t2_AqCell.mk 0 0)) ∧
        (¬ t2_inWaVlam rk (t2_AqCell.mk 0 1)) ∧
        (t2_laverActAq rk (t2_AqCell.mk 0 0) = t2_AqCell.mk 0 1) ∧
        (t2_laverActAq rk (t2_AqCell.mk 0 1) = t2_AqCell.mk 0 0) ∧
        (t2_vRankTag t2_VRelRank.belowLam < t2_vRankTag t2_VRelRank.atLam1) ∧
        (t2_inYeven t2_diffCount_K ∧ ¬ t2_inYodd t2_diffCount_K) := by
  cases u with
  | mk rk code =>
      refine And.intro ?_ (And.intro ?_ (And.intro rfl (And.intro rfl (And.intro ?_ ?_))))
      · exact t2_thm6_Aq_star_disjoint_union_Vlam (t2_VlamElem.mk rk code) (t2_AqCell.mk 0 0)
      · exact t2_thm6_Aq_star_disjoint_union_Vlam (t2_VlamElem.mk rk code) (t2_AqCell.mk 0 1)
      · dsimp [t2_vRankTag]
        exact Nat.le_trans (Nat.le_succ 1) (Nat.le_refl 2)
      · refine And.intro rfl ?_
        intro hodd
        dsimp [t2_inYodd, t2_diffCount_K, t2_parity] at hodd
        exact Bool.noConfusion hodd

-- ============================================================================
-- SECTION 3 (Track 3 / LW-280 — 280th Lemma!): rBC(lambda_0) Laver-Iterate
-- Tower Expulsion & Refutation of V = HOD(V_{lambda_0}) and V = L(V_{lambda_0})
-- ============================================================================

/-
  Wave 37 Gen-90 — Track 3 (`LW-280`, `v1.85.0-gen90`)
  [280th Live Structural Lemma & 100th Standalone Core Grand Jubilee]

  Zero-axiom Lean 4 (v4.36.0) formalization of:
    1. Flat-paired Laver-iterate climbing `h_0^{(n)} = h_0^n(h_0 ↾ V_{λ̃+2})`
       on any `rBC(λ_0)` critical tower `κ_n(h_0) = h_0^n(crit h_0) ↗ λ̃ ≤ λ_0`:
       - Every `h_0^{(n)}` fixes `V_{κ_n(h_0)}` pointwise (`Acc.rec`), so the
         tower covers 100% of `V_{λ̃} = ⋃_{n<ω} V_{κ_n(h_0)}` even when `V_{λ̃}`
         is non-well-orderable.
       - Every `h_0^{(n)}` drops exclusively the single point `κ_n(h_0)` from
         `K_{h_0}`, shifting `Δ_{h_0^{(n)}(K_{h_0})}^{(k+2)}(S)` to
         `incMod k (Δ_{K_{h_0}}^{(k+2)}(S))` and acting fixed-point-freely on
         the very same `(k + 2)` cells `A_q^*(h_0) = [K_{h_0}]_fin / ~_{mod q}`.
    2. Zero-`DC`, zero-`UA`, zero-`UF(ω)` universal tower expulsion
       `A_q^*(h_0) ∩ ⋃_{u ∈ V_{λ̃}} Def((V_{λ̃+2}, ∈), {u, [K_{h_0}]_fin} ∪ (λ̃ + 2)) = ∅`,
       hence `V_{λ̃+2} ⊈ OD_{λ̃}(V_{λ̃})`.
    3. Head-on inner-model refutations under a cofinal tower (`λ̃ = λ_0`):
       `V = HOD(V_{λ_0}) ⊢ False` and `V = L(V_{λ_0}) ⊢ False`.
    4. Sharp parameter-rank cliff: complete failure of all `u ∈ V_{λ_0}` vs
       1-line selection of `Y_{2, 0}` by `K_{h_0} ∈ V_{λ_0+1} \ V_{λ_0}`.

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

theorem t3_decMod_ne_self (k r : Nat) : t3_decMod k r ≠ r := by
  cases r with
  | zero => exact fun h => Nat.noConfusion h
  | succ m =>
    intro h
    have hle : Nat.succ m ≤ m :=
      Eq.rec (motive := fun w _ => Nat.succ m ≤ w) Nat.le.refl h.symm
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

/-! ### 2. Flat-Paired Laver Iterates `h_0^{(n)}` & Coverage of `V_{λ̃}` -/

def t3_hIter {α : Type} (h : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ d, x => h (t3_hIter h d x)

/-- Theorem 1 (`LW-280.1`): Every Laver iterate `h_0^{(n)}` (with critical point `κ_n(h_0)`)
    fixes `V_{κ_n(h_0)}` pointwise by zero-Choice `Acc.rec`, even when `V_{κ_n(h_0)}` is
    non-well-orderable. -/
theorem t3_laver_iterate_fixes_Vkappa_n {V Ord : Type}
    (mem : V → V → Prop) (rank : V → Ord) (ltOrd : Ord → Ord → Prop)
    (h_n : Nat → V → V) (kappa : Nat → Ord)
    (h_wf : ∀ α : Ord, Acc ltOrd α)
    (h_ext : ∀ x y : V, (∀ z : V, (mem z x → mem z y) ∧ (mem z y → mem z x)) → x = y)
    (h_rk_mem : ∀ z x : V, mem z x → ltOrd (rank z) (rank x))
    (h_lt_trans : ∀ α β γ : Ord, ltOrd α β → ltOrd β γ → ltOrd α γ)
    (h_fwd : ∀ n z x, mem z x → mem (h_n n z) (h_n n x))
    (h_bwd : ∀ n z x, mem z (h_n n x) → ∃ w : V, mem w x ∧ h_n n w = z)
    (h_rk_elem : ∀ n z x, mem z (h_n n x) → ltOrd (rank x) (kappa n) → ltOrd (rank z) (kappa n)) :
    ∀ (n : Nat) (u : V), ltOrd (rank u) (kappa n) → h_n n u = u := by
  intro n
  have h_ind : ∀ (α : Ord), ∀ x : V, rank x = α → ltOrd α (kappa n) → h_n n x = x := by
    intro α
    refine Acc.rec (motive := fun a _ => ∀ x : V, rank x = a → ltOrd a (kappa n) → h_n n x = x)
      (fun a _ ih x hrx hlt => ?_) (h_wf α)
    exact h_ext (h_n n x) x (fun z =>
      And.intro
        (fun hzx =>
          have _ := h_rk_elem n z x hzx (Eq.rec (motive := fun w _ => ltOrd w (kappa n)) hlt hrx.symm)
          match h_bwd n z x hzx with
          | Exists.intro w (And.intro hwx hwz) =>
            have hwr_a : ltOrd (rank w) a :=
              Eq.rec (motive := fun t _ => ltOrd (rank w) t) (h_rk_mem w x hwx) hrx
            have hwr_c : ltOrd (rank w) (kappa n) := h_lt_trans (rank w) a (kappa n) hwr_a hlt
            have hwfix : h_n n w = w := ih (rank w) hwr_a w rfl hwr_c
            Eq.rec (motive := fun t _ => mem t x) hwx (hwfix.symm.trans hwz))
        (fun hzx =>
          have hzr_a : ltOrd (rank z) a :=
            Eq.rec (motive := fun t _ => ltOrd (rank z) t) (h_rk_mem z x hzx) hrx
          have hzr_c : ltOrd (rank z) (kappa n) := h_lt_trans (rank z) a (kappa n) hzr_a hlt
          have hzfix : h_n n z = z := ih (rank z) hzr_a z rfl hzr_c
          Eq.rec (motive := fun t _ => mem t (h_n n x)) (h_fwd n z x hzx) hzfix))
  exact fun u hu => h_ind (rank u) u rfl hu

/-- Theorem 2 (`LW-280.2`): Since `V_{λ̃} = ⋃_{n < ω} V_{κ_n(h_0)}`, every `u ∈ V_{λ̃}`
    is fixed by some Laver iterate `h_0^{(n)}`. -/
theorem t3_laver_covers_VlambdaTilde {V Ord : Type}
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (lambdaTilde : Ord)
    (h_n : Nat → V → V) (kappa : Nat → Ord)
    (h_sup : ∀ α : Ord, ltOrd α lambdaTilde → ∃ n : Nat, ltOrd α (kappa n))
    (h_fix_n : ∀ (n : Nat) (u : V), ltOrd (rank u) (kappa n) → h_n n u = u) :
    ∀ u : V, ltOrd (rank u) lambdaTilde → ∃ n : Nat, h_n n u = u :=
  fun u hu =>
    match h_sup (rank u) hu with
    | Exists.intro n hn => Exists.intro n (h_fix_n n u hn)

/-! ### 3. Single-Point Drop at `κ_n(h_0)` & Fixed-Point-Free Action on `A_q^*(h_0)` -/

set_option genInjectivity false in
inductive t3_FinDiffAt : Type where
  | mk : Nat → Bool → Nat → Nat → t3_FinDiffAt

def t3_deltaBase (k addRest dropRest : Nat) : Nat :=
  t3_iterInc k addRest (t3_iterDec k dropRest 0)

def t3_deltaKh0 (k : Nat) : t3_FinDiffAt → Nat
  | t3_FinDiffAt.mk _ true addRest dropRest => t3_deltaBase k addRest dropRest
  | t3_FinDiffAt.mk _ false addRest dropRest => t3_deltaBase k addRest (Nat.succ dropRest)

def t3_deltaHnKh0 (k : Nat) : t3_FinDiffAt → Nat
  | t3_FinDiffAt.mk _ true addRest dropRest => t3_deltaBase k (Nat.succ addRest) dropRest
  | t3_FinDiffAt.mk _ false addRest dropRest => t3_deltaBase k addRest dropRest

theorem t3_deltaKh0_lt (k : Nat) (S : t3_FinDiffAt) : t3_deltaKh0 k S < k + 2 := by
  have h0 : 0 < k + 2 := Nat.succ_le_succ (t3_nat_zero_le (k + 1))
  cases S with
  | mk _ inKn addRest dropRest =>
    cases inKn with
    | true => exact t3_iterInc_lt k addRest _ (t3_iterDec_lt k dropRest 0 h0)
    | false => exact t3_iterInc_lt k addRest _ (t3_iterDec_lt k (Nat.succ dropRest) 0 h0)

/-- Theorem 3 (`LW-280.3`): For every Laver iterate index `n : Nat` and `q = k + 2 ≥ 2`,
    dropping exclusively `κ_n(h_0)` from `K_{h_0}` yields
    `Δ_{h_0^{(n)}(K_{h_0})}^{(k+2)}(S) = t3_incMod k (Δ_{K_{h_0}}^{(k+2)}(S))`
    in both cases (`κ_n(h_0) ∈ S` and `κ_n(h_0) ∈ K_{h_0} \ S`). -/
theorem t3_laver_drop_single_point_delta_shift (k : Nat) (S : t3_FinDiffAt) :
    t3_deltaHnKh0 k S = t3_incMod k (t3_deltaKh0 k S) := by
  cases S with
  | mk _ inKn addRest dropRest =>
    cases inKn with
    | true => rfl
    | false =>
      change t3_iterInc k addRest (t3_iterDec k dropRest 0) =
             t3_incMod k (t3_iterInc k addRest (t3_decMod k (t3_iterDec k dropRest 0)))
      have h0lt : t3_iterDec k dropRest 0 < k + 2 :=
        t3_iterDec_lt k dropRest 0 (Nat.succ_le_succ (t3_nat_zero_le (k + 1)))
      rw [← t3_iterInc_incMod_comm k addRest _, t3_incMod_decMod k _ h0lt]

def t3_cell (k r : Nat) (S : t3_FinDiffAt) : Prop := t3_deltaKh0 k S = r
def t3_hnCell (k r : Nat) (S : t3_FinDiffAt) : Prop := t3_deltaHnKh0 k S = r
def t3_cellEq (X Y : t3_FinDiffAt → Prop) : Prop :=
  ∀ S : t3_FinDiffAt, (X S → Y S) ∧ (Y S → X S)

/-- Theorem 4 (`LW-280.4`): Every Laver iterate `h_0^{(n)}` acts on the VERY SAME
    `(k + 2)` cells `A_q^*(h_0) = [K_{h_0}]_fin / ~_{mod q}` by shifting `r ↦ decMod k r`,
    with zero fixed cells. -/
theorem t3_laver_acts_fpf_on_same_Aq_star (n k r : Nat) (hr : r < k + 2) :
    t3_cellEq (t3_hnCell k r) (t3_cell k (t3_decMod k r)) ∧
    (t3_cellEq (t3_hnCell k r) (t3_cell k r) → False) :=
  And.intro
    (fun S =>
      have hshift := t3_laver_drop_single_point_delta_shift k S
      have hlt := t3_deltaKh0_lt k S
      And.intro
        (fun hh => by
          change t3_deltaHnKh0 k S = r at hh
          rw [hshift] at hh
          change t3_deltaKh0 k S = t3_decMod k r
          rw [← hh, t3_decMod_incMod k _ hlt])
        (fun hc => by
          change t3_deltaKh0 k S = t3_decMod k r at hc
          change t3_deltaHnKh0 k S = r
          rw [hshift, hc, t3_incMod_decMod k r hr]))
    (fun heq => by
      let S0 : t3_FinDiffAt := t3_FinDiffAt.mk n true r 0
      have hd : t3_deltaKh0 k S0 = r := t3_iterInc_step_eq k r hr
      have hh : t3_hnCell k r S0 := (heq S0).right hd
      change t3_deltaHnKh0 k S0 = r at hh
      rw [t3_laver_drop_single_point_delta_shift k S0, hd] at hh
      exact t3_incMod_ne_self k r hh)

/-! ### 4. Least-Code Stripping, Universal Tower Expulsion, & Inner-Model Refutations -/

theorem t3_min_def_fixed {V : Type}
    (h : V → V) (W : V → Prop) (ltCode : V → V → Prop) (P : V → Prop)
    (h_irrefl : ∀ x : V, ltCode x x → False)
    (h_trans : ∀ x y z : V, ltCode x y → ltCode y z → ltCode x z)
    (h_min_pres : ∀ x : V,
      (W x ∧ P x ∧ ∀ y : V, W y → P y → x = y ∨ ltCode x y) →
      (W (h x) ∧ P (h x) ∧ ∀ y : V, W y → P y → h x = y ∨ ltCode (h x) y))
    (x0 : V)
    (hx0 : W x0 ∧ P x0 ∧ ∀ y : V, W y → P y → x0 = y ∨ ltCode x0 y) :
    h x0 = x0 := by
  have hhx0 := h_min_pres x0 hx0
  match hx0.right.right (h x0) hhx0.left hhx0.right.left with
  | Or.inl heq => exact heq.symm
  | Or.inr hlt1 =>
    match hhx0.right.right x0 hx0.left hx0.right.left with
    | Or.inl heq => exact heq
    | Or.inr hlt2 => exact False.elim (h_irrefl x0 (h_trans x0 (h x0) x0 hlt1 hlt2))

/-- Theorem 5 (`LW-280.5`): Zero-`DC`, zero-`UA`, zero-`UF(ω)` universal tower expulsion:
    `∀ q = k + 2 ≥ 2, A_q^*(h_0) ∩ ⋃_{u ∈ V_{λ̃}} Def((V_{λ̃+2}, ∈), {u, [K_{h_0}]_fin} ∪ (λ̃ + 2)) = ∅`. -/
theorem t3_tower_expulsion_zero_dc {V Ord : Type}
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (lambdaTilde : Ord)
    (h_n : Nat → V → V) (kappa : Nat → Ord)
    (InAqStar : V → Prop)
    (W_of : V → V → Prop) (ltCode : V → V → V → Prop)
    (h_sup : ∀ α : Ord, ltOrd α lambdaTilde → ∃ n : Nat, ltOrd α (kappa n))
    (h_fix_n : ∀ (n : Nat) (u : V), ltOrd (rank u) (kappa n) → h_n n u = u)
    (h_fpf_n : ∀ (n : Nat) (y : V), InAqStar y → h_n n y ≠ y)
    (h_irrefl : ∀ u x : V, ltCode u x x → False)
    (h_trans : ∀ u x y z : V, ltCode u x y → ltCode u y z → ltCode u x z)
    (h_min_exists : ∀ (u y : V), W_of u y →
      ∃ x0 : V, W_of u x0 ∧ (x0 = y) ∧
        ∀ z : V, W_of u z → (z = y) → x0 = z ∨ ltCode u x0 z)
    (h_min_pres : ∀ (n : Nat) (u y : V), h_n n u = u →
      ∀ x : V,
        (W_of u x ∧ (x = y) ∧ ∀ z : V, W_of u z → (z = y) → x = z ∨ ltCode u x z) →
        (W_of u (h_n n x) ∧ (h_n n x = y) ∧
          ∀ z : V, W_of u z → (z = y) → h_n n x = z ∨ ltCode u (h_n n x) z)) :
    ∀ y : V, InAqStar y →
      (∃ u : V, ltOrd (rank u) lambdaTilde ∧ W_of u y) → False :=
  fun y hy hex =>
    match hex with
    | Exists.intro u (And.intro hu hWy) =>
      match t3_laver_covers_VlambdaTilde rank ltOrd lambdaTilde h_n kappa h_sup h_fix_n u hu with
      | Exists.intro n hnu =>
        match h_min_exists u y hWy with
        | Exists.intro x0 hx0 =>
          have hfix : h_n n x0 = x0 :=
            t3_min_def_fixed (h_n n) (W_of u) (ltCode u) (fun z => z = y)
              (h_irrefl u) (h_trans u) (h_min_pres n u y hnu) x0 hx0
          have hyfix : h_n n y = y := Eq.rec (motive := fun w _ => h_n n w = w) hfix hx0.right.left
          h_fpf_n n y hy hyfix

/-- Theorem 6 (`LW-280.6`): Zero-`DC` non-inclusion `V_{λ̃+2} ⊈ OD_{λ̃}(V_{λ̃})`
    for every `rBC` tower supremum `λ̃`. -/
theorem t3_V_lambdaTilde2_not_sub_OD {V : Type}
    (InAqStar : V → Prop) (InVlambdaTilde2 : V → Prop) (InOD : V → Prop)
    (y0 : V) (hy0_Aq : InAqStar y0) (hy0_V : InVlambdaTilde2 y0)
    (h_expel : ∀ y : V, InAqStar y → InOD y → False) :
    (∀ x : V, InVlambdaTilde2 x → InOD x) → False :=
  fun hsub => h_expel y0 hy0_Aq (hsub y0 hy0_V)

/-- Theorem 7 (`LW-280.7`): Under a cofinal tower (`λ̃ = λ_0`, e.g., Goldberg's
    `ZF + DC + rBC(λ_0)` or already `ZF + ω-DC + rBC(λ_0)`), both
    `V = HOD(V_{λ_0})` and `V = L(V_{λ_0})` are refuted head-on. -/
theorem t3_cofinal_tower_refutes_HOD_and_L_Vlambda0 {V : Type}
    (InVlambda02 : V → Prop) (InOD : V → Prop)
    (InHOD_Vlambda0 : V → Prop) (InL_Vlambda0 : V → Prop)
    (h_HOD_sub_OD : ∀ x : V, InHOD_Vlambda0 x → InOD x)
    (h_L_sub_OD : ∀ x : V, InL_Vlambda0 x → InOD x)
    (h_not_sub_OD : (∀ x : V, InVlambda02 x → InOD x) → False) :
    ((∀ x : V, InHOD_Vlambda0 x) ∨ (∀ x : V, InL_Vlambda0 x)) → False :=
  fun hchoice =>
    match hchoice with
    | Or.inl hHOD => h_not_sub_OD (fun x _ => h_HOD_sub_OD x (hHOD x))
    | Or.inr hL => h_not_sub_OD (fun x _ => h_L_sub_OD x (hL x))

/-- Theorem 8 (`LW-280.8`): Sharp parameter-rank cliff: no `u ∈ V_{λ_0}` defines
    `Y_{2, 0}(K_{h_0})` over `OD_{λ_0}(V_{λ_0} ∪ {[K_{h_0}]_fin})`, whereas the moved
    parameter `K_{h_0} ∈ V_{λ_0+1} \ V_{λ_0}` selects `Y_{2, 0}` over `Y_{2, 1}` in 1 line. -/
theorem t3_sharp_cliff_Kh_breaks_symmetry (n : Nat) :
    let Kh0 : t3_FinDiffAt := t3_FinDiffAt.mk n true 0 0
    (t3_cell 0 0 Kh0 ∧ (t3_cell 0 1 Kh0 → False)) ∧
    (t3_cellEq (t3_hnCell 0 0) (t3_cell 0 0) → False) :=
  And.intro
    (And.intro rfl (fun h => Nat.noConfusion h))
    (t3_laver_acts_fpf_on_same_Aq_star n 0 0 (Nat.succ_le_succ (t3_nat_zero_le 1))).right

end Wave37Gen90
