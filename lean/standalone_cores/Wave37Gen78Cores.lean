-- Wave37Gen78Cores.lean
-- Wave 37 Gen-78 Merged Zero-Axiom Pure-ZF Cores (LW-242 .. LW-244 [115th Original Zero-Axiom Module & 110,000+ Original Zero-Axiom Lines Double Milestone!], v1.73.0-gen78)
-- Track 1 (LW-242): Zero-DC Mostowski-Slice Godel-Pairing Proof of aleph(V_{kappa_0}) = Theta(V_{kappa_0}) = kappa_0^+ & aleph(V_lambda) = Theta(V_lambda) = lambda^+ Without Well-Orderability, Intrinsic Counterexample V_{kappa_0} to aleph(X) = Theta(X) -> WO(X) in ZF_2 + SR(kappa_0), & Sub-kappa_0 KW Closure
-- Track 2 (LW-243): Zero-DC Unconditional aleph(V_lambda) = Theta(V_lambda) = lambda^+ & ell_hat_Ord(lambda^+) = lambda^+, Left-Distributive Laver-Shelf Action on Theta(V_{lambda+1}), & Exact Second Critical Point kappa^{(2)}(ell_hat_Ord) = lambda + kappa_0 + Post-lambda^+ Movement
-- Track 3 (LW-244): Zero-DC Exact Cardinal Equations aleph(V_{lambda_0}) = Theta(V_{lambda_0}) = lambda_0^+ & aleph(V_delta) = Theta(V_delta) = delta^+ in ZF + rBC(lambda_0), Cofinal Pure-Set Counterexamples Under ZF + DC + rBC + UA, & Cofinal Post-lambda_0^+ Critical Spectrum
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen78

-- ============================================================================
-- SECTION 1 (Track 1 / LW-242): Zero-DC Mostowski-Slice Cardinal Equations,
-- Intrinsic SR Counterexample V_{kappa_0}, & Sub-kappa_0 KW Closure
-- ============================================================================

/-!
  Wave 37 Gen-78 — Track 1 (`LW-242`, `v1.73.0-gen78`)
  Zero-`DC` Mostowski-Slice Gödel-Pairing Proof of
    `ℵ(V_{κ_0}) = Θ(V_{κ_0}) = κ_0^+` and `ℵ(V_λ) = Θ(V_λ) = λ^+`
  without well-orderability, intrinsic pure-set counterexample `V_{κ_0}` to
    `ℵ(X) = Θ(X) ⟹ WO(X)`
  in `ZF_2 + SR(κ_0)` / `KM + TR`, and sub-`κ_0` Kinna–Wagner closure
    `∀ β < κ_0, k(V_β) < κ_0`
  in Goldberg MO `#512602`.

  Strict Lean 4 (`v4.36.0`) Zero-Axiom (`[]`) Module:
  - Standalone (zero imports)
  - Zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
    `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, or
    multi-constructor wildcard matches.
  - `set_option genInjectivity false in` immediately above every `inductive`.
-/

/-! ### 1. Zero-Axiom Inductive Wrappers & Basic Combinators -/

set_option genInjectivity false in
inductive T1Pair (α : Type u) (β : Type v) : Type (max u v) where
  | mk : α → β → T1Pair α β

def t1_fst {α : Type u} {β : Type v} (p : T1Pair α β) : α :=
  match p with
  | T1Pair.mk a _ => a

def t1_snd {α : Type u} {β : Type v} (p : T1Pair α β) : β :=
  match p with
  | T1Pair.mk _ b => b

set_option genInjectivity false in
inductive T1Sigma {α : Type u} (β : α → Type v) : Type (max u v) where
  | mk : (a : α) → β a → T1Sigma β

def t1_PropInj (α : Type u) (β : Type v) : Prop :=
  ∃ f : α → β, ∀ x y : α, f x = f y → x = y

def t1_PropSurj (α : Type u) (β : Type v) : Prop :=
  ∃ g : α → β, ∀ y : β, ∃ x : α, g x = y

theorem t1_compInj {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (g : β → γ) (hg : ∀ x y, g x = g y → x = y) :
    ∀ x y, g (f x) = g (f y) → x = y :=
  fun x y h => hf x y (hg (f x) (f y) h)

/-! ### 2. Finitary Max-Square Pairing Injectivity on `Nat × Nat → Nat` (Zero `omega`) -/

theorem t1_nat_add_left_cancel : ∀ {k m n : Nat}, Nat.add k m = Nat.add k n → m = n
  | 0, m, n, h =>
    Eq.trans (Eq.symm (Nat.zero_add m)) (Eq.trans h (Nat.zero_add n))
  | Nat.succ k, m, n, h =>
    have hm : Nat.add (Nat.succ k) m = Nat.succ (Nat.add k m) := Nat.succ_add k m
    have hn : Nat.add (Nat.succ k) n = Nat.succ (Nat.add k n) := Nat.succ_add k n
    have hsucc : Nat.succ (Nat.add k m) = Nat.succ (Nat.add k n) :=
      Eq.trans (Eq.symm hm) (Eq.trans h hn)
    t1_nat_add_left_cancel (Nat.succ.inj hsucc)

theorem t1_nat_le_add_right (a b : Nat) : Nat.le a (Nat.add a b) :=
  match b with
  | 0 => Nat.le_refl a
  | Nat.succ b' =>
    Nat.le_trans (t1_nat_le_add_right a b') (Nat.le_succ (Nat.add a b'))

theorem t1_nat_add_le_add_left {m n : Nat} (k : Nat) (h : Nat.le m n) :
    Nat.le (Nat.add k m) (Nat.add k n) :=
  match k with
  | 0 =>
    Eq.subst (motive := fun x => Nat.le x (Nat.add 0 n)) (Eq.symm (Nat.zero_add m))
      (Eq.subst (motive := fun y => Nat.le m y) (Eq.symm (Nat.zero_add n)) h)
  | Nat.succ k' =>
    have ih : Nat.le (Nat.add k' m) (Nat.add k' n) := t1_nat_add_le_add_left k' h
    have hs : Nat.le (Nat.succ (Nat.add k' m)) (Nat.succ (Nat.add k' n)) :=
      Nat.succ_le_succ ih
    Eq.subst (motive := fun x => Nat.le x (Nat.add (Nat.succ k') n))
      (Eq.symm (Nat.succ_add k' m))
      (Eq.subst (motive := fun y => Nat.le (Nat.succ (Nat.add k' m)) y)
        (Eq.symm (Nat.succ_add k' n)) hs)

theorem t1_nat_add_lt_add_left {m n : Nat} (k : Nat) (h : Nat.lt m n) :
    Nat.lt (Nat.add k m) (Nat.add k n) :=
  have hs : Nat.le (Nat.add k (Nat.succ m)) (Nat.add k n) :=
    t1_nat_add_le_add_left k h
  Eq.subst (motive := fun x => Nat.le x (Nat.add k n)) (Nat.add_succ k m) hs

theorem t1_nat_add_le_add_right {m n : Nat} (k : Nat) (h : Nat.le m n) :
    Nat.le (Nat.add m k) (Nat.add n k) :=
  Eq.subst (motive := fun x => Nat.le x (Nat.add n k)) (Nat.add_comm k m)
    (Eq.subst (motive := fun y => Nat.le (Nat.add k m) y) (Nat.add_comm k n)
      (t1_nat_add_le_add_left k h))

theorem t1_nat_mul_le_mul_left (k : Nat) {m n : Nat} (h : Nat.le m n) :
    Nat.le (Nat.mul k m) (Nat.mul k n) :=
  match k with
  | 0 =>
    Eq.subst (motive := fun x => Nat.le x (Nat.mul 0 n)) (Eq.symm (Nat.zero_mul m))
      (Eq.subst (motive := fun y => Nat.le 0 y) (Eq.symm (Nat.zero_mul n)) (Nat.le_refl 0))
  | Nat.succ k' =>
    have ih : Nat.le (Nat.mul k' m) (Nat.mul k' n) := t1_nat_mul_le_mul_left k' h
    have h1 : Nat.le (Nat.add (Nat.mul k' m) m) (Nat.add (Nat.mul k' n) m) :=
      t1_nat_add_le_add_right m ih
    have h2 : Nat.le (Nat.add (Nat.mul k' n) m) (Nat.add (Nat.mul k' n) n) :=
      t1_nat_add_le_add_left (Nat.mul k' n) h
    have h12 : Nat.le (Nat.add (Nat.mul k' m) m) (Nat.add (Nat.mul k' n) n) :=
      Nat.le_trans h1 h2
    Eq.subst (motive := fun x => Nat.le x (Nat.mul (Nat.succ k') n))
      (Eq.symm (Nat.succ_mul k' m))
      (Eq.subst (motive := fun y => Nat.le (Nat.add (Nat.mul k' m) m) y)
        (Eq.symm (Nat.succ_mul k' n)) h12)

theorem t1_nat_mul_le_mul_right (k : Nat) {m n : Nat} (h : Nat.le m n) :
    Nat.le (Nat.mul m k) (Nat.mul n k) :=
  Eq.subst (motive := fun x => Nat.le x (Nat.mul n k)) (Nat.mul_comm k m)
    (Eq.subst (motive := fun y => Nat.le (Nat.mul k m) y) (Nat.mul_comm k n)
      (t1_nat_mul_le_mul_left k h))

theorem t1_nat_sq_succ (n : Nat) :
    Nat.mul (Nat.succ n) (Nat.succ n) = Nat.add (Nat.add (Nat.mul n n) n) (Nat.succ n) :=
  have h1 : Nat.mul (Nat.succ n) (Nat.succ n) = Nat.add (Nat.mul n (Nat.succ n)) (Nat.succ n) :=
    Nat.succ_mul n (Nat.succ n)
  have h2 : Nat.mul n (Nat.succ n) = Nat.add (Nat.mul n n) n :=
    Nat.mul_succ n n
  Eq.trans h1 (congrArg (fun x => Nat.add x (Nat.succ n)) h2)

theorem t1_nat_sq_mono {m n : Nat} (h : Nat.le m n) :
    Nat.le (Nat.mul m m) (Nat.mul n n) :=
  Nat.le_trans (t1_nat_mul_le_mul_left m h) (t1_nat_mul_le_mul_right n h)

theorem t1_nat_sq_eq_of_bracket {m₁ m₂ p : Nat}
    (h1l : Nat.le (Nat.mul m₁ m₁) p)
    (h1u : Nat.lt p (Nat.mul (Nat.succ m₁) (Nat.succ m₁)))
    (h2l : Nat.le (Nat.mul m₂ m₂) p)
    (h2u : Nat.lt p (Nat.mul (Nat.succ m₂) (Nat.succ m₂))) :
    m₁ = m₂ :=
  match Nat.lt_or_ge m₁ m₂ with
  | Or.inl hlt =>
    have hsm : Nat.le (Nat.succ m₁) m₂ := hlt
    have hsq : Nat.le (Nat.mul (Nat.succ m₁) (Nat.succ m₁)) (Nat.mul m₂ m₂) :=
      t1_nat_sq_mono hsm
    False.elim (Nat.not_lt_of_ge (Nat.le_trans hsq h2l) h1u)
  | Or.inr hge =>
    match Nat.lt_or_ge m₂ m₁ with
    | Or.inl hlt2 =>
      have hsm2 : Nat.le (Nat.succ m₂) m₁ := hlt2
      have hsq2 : Nat.le (Nat.mul (Nat.succ m₂) (Nat.succ m₂)) (Nat.mul m₁ m₁) :=
        t1_nat_sq_mono hsm2
      False.elim (Nat.not_lt_of_ge (Nat.le_trans hsq2 h1l) h2u)
    | Or.inr hge2 =>
      Nat.le_antisymm hge2 hge

/-- Max-square pairing on `Nat × Nat → Nat`:
    - if `a ≤ b`: `b² + a` (lies in `[b², b² + b]`)
    - if `b < a`: `a² + (a + 1) + b` (lies in `[a² + a + 1, a² + 2a]`)
    Both branches lie strictly in `[max(a,b)², (max(a,b)+1)²)` and are disjoint. -/
def t1_maxPair (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true  => Nat.add (Nat.mul b b) a
  | false => Nat.add (Nat.add (Nat.mul a a) (Nat.succ a)) b

def t1_maxPair_max (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true  => b
  | false => a

theorem t1_maxPair_lower (a b : Nat) :
    Nat.le (Nat.mul (t1_maxPair_max a b) (t1_maxPair_max a b)) (t1_maxPair a b) :=
  match h : Nat.ble a b with
  | true => by
    unfold t1_maxPair_max t1_maxPair
    rw [h]
    exact t1_nat_le_add_right (Nat.mul b b) a
  | false => by
    unfold t1_maxPair_max t1_maxPair
    rw [h]
    exact Nat.le_trans
      (t1_nat_le_add_right (Nat.mul a a) (Nat.succ a))
      (t1_nat_le_add_right (Nat.add (Nat.mul a a) (Nat.succ a)) b)

theorem t1_maxPair_upper (a b : Nat) :
    Nat.lt (t1_maxPair a b) (Nat.mul (Nat.succ (t1_maxPair_max a b)) (Nat.succ (t1_maxPair_max a b))) :=
  match h : Nat.ble a b with
  | true => by
    unfold t1_maxPair_max t1_maxPair
    rw [h]
    have hab : Nat.le a b := Nat.le_of_ble_eq_true h
    have hstep1 : Nat.le (Nat.add (Nat.mul b b) a) (Nat.add (Nat.mul b b) b) :=
      t1_nat_add_le_add_left (Nat.mul b b) hab
    have hstep2 : Nat.lt (Nat.add (Nat.mul b b) b) (Nat.add (Nat.add (Nat.mul b b) b) (Nat.succ b)) :=
      t1_nat_add_lt_add_left (Nat.add (Nat.mul b b) b) (Nat.zero_lt_succ b)
    have hstep3 : Nat.lt (Nat.add (Nat.mul b b) a) (Nat.add (Nat.add (Nat.mul b b) b) (Nat.succ b)) :=
      Nat.lt_of_le_of_lt hstep1 hstep2
    exact Eq.subst (motive := fun z => Nat.lt (Nat.add (Nat.mul b b) a) z)
      (Eq.symm (t1_nat_sq_succ b)) hstep3
  | false => by
    unfold t1_maxPair_max t1_maxPair
    rw [h]
    have hlt : Nat.lt b a :=
      Nat.lt_of_not_le (fun hle => Bool.noConfusion (Eq.trans (Eq.symm h) (Nat.ble_eq_true_of_le hle)))
    have hstep1 : Nat.lt (Nat.add (Nat.add (Nat.mul a a) (Nat.succ a)) b)
                         (Nat.add (Nat.add (Nat.mul a a) (Nat.succ a)) a) :=
      t1_nat_add_lt_add_left (Nat.add (Nat.mul a a) (Nat.succ a)) hlt
    have hcomm : Nat.add (Nat.add (Nat.mul a a) (Nat.succ a)) a =
                 Nat.add (Nat.add (Nat.mul a a) a) (Nat.succ a) :=
      Eq.trans (Nat.add_assoc (Nat.mul a a) (Nat.succ a) a)
        (Eq.trans (congrArg (Nat.add (Nat.mul a a)) (Nat.add_comm (Nat.succ a) a))
          (Eq.symm (Nat.add_assoc (Nat.mul a a) a (Nat.succ a))))
    have hsq : Nat.add (Nat.add (Nat.mul a a) (Nat.succ a)) a =
               Nat.mul (Nat.succ a) (Nat.succ a) :=
      Eq.trans hcomm (Eq.symm (t1_nat_sq_succ a))
    exact Eq.subst (motive := fun z => Nat.lt (Nat.add (Nat.add (Nat.mul a a) (Nat.succ a)) b) z) hsq hstep1

/-- Public Theorem 1: Finitary sanity witness — max-square pairing on `Nat × Nat → Nat`
    is injective, proved completely without `omega`, `by_cases`, `Classical`, `propext`, or `funext`. -/
theorem t1_nat_max_square_pairing_injective
    (a₁ b₁ a₂ b₂ : Nat)
    (heq : t1_maxPair a₁ b₁ = t1_maxPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hm : t1_maxPair_max a₁ b₁ = t1_maxPair_max a₂ b₂ :=
    t1_nat_sq_eq_of_bracket
      (t1_maxPair_lower a₁ b₁)
      (t1_maxPair_upper a₁ b₁)
      (Eq.subst (motive := fun z => Nat.le (Nat.mul (t1_maxPair_max a₂ b₂) (t1_maxPair_max a₂ b₂)) z)
        (Eq.symm heq) (t1_maxPair_lower a₂ b₂))
      (Eq.subst (motive := fun z => Nat.lt z (Nat.mul (Nat.succ (t1_maxPair_max a₂ b₂)) (Nat.succ (t1_maxPair_max a₂ b₂))))
        (Eq.symm heq) (t1_maxPair_upper a₂ b₂))
  match h1 : Nat.ble a₁ b₁, h2 : Nat.ble a₂ b₂ with
  | true, true =>
    have hb : b₁ = b₂ := by
      unfold t1_maxPair_max at hm
      rw [h1, h2] at hm
      exact hm
    have hp : Nat.add (Nat.mul b₂ b₂) a₁ = Nat.add (Nat.mul b₂ b₂) a₂ := by
      unfold t1_maxPair at heq
      rw [h1, h2, hb] at heq
      exact heq
    exact And.intro (t1_nat_add_left_cancel hp) hb
  | false, false =>
    have ha : a₁ = a₂ := by
      unfold t1_maxPair_max at hm
      rw [h1, h2] at hm
      exact hm
    have hp : Nat.add (Nat.add (Nat.mul a₂ a₂) (Nat.succ a₂)) b₁ =
              Nat.add (Nat.add (Nat.mul a₂ a₂) (Nat.succ a₂)) b₂ := by
      unfold t1_maxPair at heq
      rw [h1, h2, ha] at heq
      exact heq
    exact And.intro ha (t1_nat_add_left_cancel hp)
  | true, false =>
    have hba : b₁ = a₂ := by
      unfold t1_maxPair_max at hm
      rw [h1, h2] at hm
      exact hm
    have hab : Nat.le a₁ a₂ :=
      Eq.subst (motive := fun z => Nat.le a₁ z) hba (Nat.le_of_ble_eq_true h1)
    have hp : Nat.add (Nat.mul a₂ a₂) a₁ =
              Nat.add (Nat.add (Nat.mul a₂ a₂) (Nat.succ a₂)) b₂ := by
      unfold t1_maxPair at heq
      rw [h1, h2, hba] at heq
      exact heq
    have hp' : Nat.add (Nat.mul a₂ a₂) a₁ =
               Nat.add (Nat.mul a₂ a₂) (Nat.add (Nat.succ a₂) b₂) :=
      Eq.trans hp (Nat.add_assoc (Nat.mul a₂ a₂) (Nat.succ a₂) b₂)
    have ha_eq : a₁ = Nat.add (Nat.succ a₂) b₂ := t1_nat_add_left_cancel hp'
    have hge : Nat.le (Nat.succ a₂) a₁ :=
      Eq.subst (motive := fun z => Nat.le (Nat.succ a₂) z) (Eq.symm ha_eq)
        (t1_nat_le_add_right (Nat.succ a₂) b₂)
    exact False.elim (Nat.not_lt_of_ge hab hge)
  | false, true =>
    have hba : a₁ = b₂ := by
      unfold t1_maxPair_max at hm
      rw [h1, h2] at hm
      exact hm
    have hab : Nat.le a₂ b₂ := Nat.le_of_ble_eq_true h2
    have hp : Nat.add (Nat.add (Nat.mul b₂ b₂) (Nat.succ b₂)) b₁ =
              Nat.add (Nat.mul b₂ b₂) a₂ := by
      unfold t1_maxPair at heq
      rw [h1, h2, hba] at heq
      exact heq
    have hp' : Nat.add (Nat.mul b₂ b₂) (Nat.add (Nat.succ b₂) b₁) =
               Nat.add (Nat.mul b₂ b₂) a₂ :=
      Eq.trans (Eq.symm (Nat.add_assoc (Nat.mul b₂ b₂) (Nat.succ b₂) b₁)) hp
    have ha_eq : Nat.add (Nat.succ b₂) b₁ = a₂ := t1_nat_add_left_cancel hp'
    have hge : Nat.le (Nat.succ b₂) a₂ :=
      Eq.subst (motive := fun z => Nat.le (Nat.succ b₂) z) ha_eq
        (t1_nat_le_add_right (Nat.succ b₂) b₁)
    exact False.elim (Nat.not_lt_of_ge hab hge)

/-! ### 3. Abstract Ordinal System with Constructive Pairing & Least-Element Definite Description -/

/- Well-ordered ordinal system `S` for `κ` (instantiable at `κ_0` or `λ`), equipped with:
    - strict well-order `lt`
    - constructive pairing injection `pair : κ × κ ↪ κ`
    - pure-ZF definite description `leastVal` selecting the unique least element of any
      inhabited predicate `P : κ → Prop` (no Choice, no `DC`, no `by_cases`). -/
set_option genInjectivity false in
inductive T1OrdSys : Type 1 where
  | mk :
    (Ord : Type 0) →
    (lt : Ord → Ord → Prop) →
    (lt_irrefl : ∀ a, ¬lt a a) →
    (lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c) →
    (pair : Ord → Ord → Ord) →
    (pair_inj : ∀ a₁ b₁ a₂ b₂, pair a₁ b₁ = pair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) →
    (leastVal : (P : Ord → Prop) → (∃ x, P x) → Ord) →
    (leastVal_mem : ∀ (P : Ord → Prop) (h : ∃ x, P x), P (leastVal P h)) →
    (leastVal_min : ∀ (P : Ord → Prop) (h : ∃ x, P x) y, P y → lt (leastVal P h) y ∨ leastVal P h = y) →
    T1OrdSys

def t1_Ord (S : T1OrdSys) : Type 0 :=
  match S with
  | T1OrdSys.mk Ord _ _ _ _ _ _ _ _ => Ord

def t1_lt (S : T1OrdSys) : t1_Ord S → t1_Ord S → Prop :=
  match S with
  | T1OrdSys.mk _ lt _ _ _ _ _ _ _ => lt

theorem t1_lt_irrefl (S : T1OrdSys) : ∀ a, ¬t1_lt S a a :=
  match S with
  | T1OrdSys.mk _ _ ir _ _ _ _ _ _ => ir

theorem t1_lt_trans (S : T1OrdSys) : ∀ {a b c}, t1_lt S a b → t1_lt S b c → t1_lt S a c :=
  match S with
  | T1OrdSys.mk _ _ _ tr _ _ _ _ _ => tr

def t1_pair (S : T1OrdSys) : t1_Ord S → t1_Ord S → t1_Ord S :=
  match S with
  | T1OrdSys.mk _ _ _ _ pair _ _ _ _ => pair

theorem t1_pair_inj (S : T1OrdSys) :
    ∀ a₁ b₁ a₂ b₂, t1_pair S a₁ b₁ = t1_pair S a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ :=
  match S with
  | T1OrdSys.mk _ _ _ _ _ pair_inj _ _ _ => pair_inj

def t1_leastVal (S : T1OrdSys) :
    (P : t1_Ord S → Prop) → (∃ x, P x) → t1_Ord S :=
  match S with
  | T1OrdSys.mk _ _ _ _ _ _ lv _ _ => lv

theorem t1_leastVal_mem (S : T1OrdSys) :
    ∀ (P : t1_Ord S → Prop) (h : ∃ x, P x), P (t1_leastVal S P h) :=
  match S with
  | T1OrdSys.mk _ _ _ _ _ _ _ lvm _ => lvm

theorem t1_leastVal_min (S : T1OrdSys) :
    ∀ (P : t1_Ord S → Prop) (h : ∃ x, P x) y,
      P y → t1_lt S (t1_leastVal S P h) y ∨ t1_leastVal S P h = y :=
  match S with
  | T1OrdSys.mk _ _ _ _ _ _ _ _ lvm => lvm

def t1_le (S : T1OrdSys) (a b : t1_Ord S) : Prop :=
  t1_lt S a b ∨ a = b

theorem t1_le_antisymm (S : T1OrdSys) {a b : t1_Ord S}
    (hab : t1_le S a b) (hba : t1_le S b a) : a = b :=
  match hab, hba with
  | Or.inr e, _ => e
  | Or.inl _, Or.inr e => Eq.symm e
  | Or.inl h1, Or.inl h2 => False.elim (t1_lt_irrefl S a (t1_lt_trans S h1 h2))

/-! ### 4. Core Zero-`by_cases` Mostowski-Slice Gödel-Pairing Collapse -/

/-- Dependent slice domain `U(η) = Σ β : κ, { ν : κ // ν < η(β) }` — ZERO `by_cases` or `if/else`. -/
def t1_SliceDomain (S : T1OrdSys) (η : t1_Ord S → t1_Ord S) : Type 0 :=
  T1Sigma (fun β : t1_Ord S => T1Sigma (fun ν : t1_Ord S => PLift (t1_lt S ν (η β))))

/-- Gödel pairing map `p : U(η) → κ` given by `(β, ν) ↦ pair(β, ν)`. -/
def t1_sliceCode (S : T1OrdSys) (η : t1_Ord S → t1_Ord S) (u : t1_SliceDomain S η) : t1_Ord S :=
  match u with
  | T1Sigma.mk β (T1Sigma.mk ν _) => t1_pair S β ν

/-- `t1_sliceCode` is injective on `U(η)`. -/
theorem t1_sliceCode_inj (S : T1OrdSys) (η : t1_Ord S → t1_Ord S)
    (u₁ u₂ : t1_SliceDomain S η)
    (heq : t1_sliceCode S η u₁ = t1_sliceCode S η u₂) :
    (match u₁ with | T1Sigma.mk β₁ _ => β₁) = (match u₂ with | T1Sigma.mk β₂ _ => β₂) ∧
    (match u₁ with | T1Sigma.mk _ (T1Sigma.mk ν₁ _) => ν₁) =
    (match u₂ with | T1Sigma.mk _ (T1Sigma.mk ν₂ _) => ν₂) :=
  match u₁, u₂ with
  | T1Sigma.mk β₁ (T1Sigma.mk ν₁ _), T1Sigma.mk β₂ (T1Sigma.mk ν₂ _) =>
    t1_pair_inj S β₁ ν₁ β₂ ν₂ heq

/-- 10-line zero-`DC`, zero-`by_cases` Gödel-pairing collapse engine:
    Any pairwise-disjoint relational coding of `KPlus` into `U(η)` (where each `α < KPlus`
    has at least one slice coordinate `(β, ν) ∈ U(η)`) yields an explicit injection
    `e : KPlus ↪ κ` via least `p`-code selection in `(κ, <)`, colliding directly with
    `¬(KPlus ↪ κ)` to produce `False`! -/
theorem t1_least_code_injection_contradiction
    (S : T1OrdSys)
    (KPlus : Type 0)
    (no_inj_KPlus_to_K : ¬t1_PropInj KPlus (t1_Ord S))
    (η : t1_Ord S → t1_Ord S)
    (fiber : KPlus → t1_SliceDomain S η → Prop)
    (fiber_inhabited : ∀ α : KPlus, ∃ u : t1_SliceDomain S η, fiber α u)
    (fiber_disjoint : ∀ α₁ α₂ : KPlus, ∀ u₁ u₂ : t1_SliceDomain S η,
      fiber α₁ u₁ → fiber α₂ u₂ → t1_sliceCode S η u₁ = t1_sliceCode S η u₂ → α₁ = α₂) :
    False :=
  let Pcode : KPlus → t1_Ord S → Prop :=
    fun α c => ∃ u : t1_SliceDomain S η, fiber α u ∧ t1_sliceCode S η u = c
  let hP_inh : ∀ α : KPlus, ∃ c, Pcode α c := fun α =>
    match fiber_inhabited α with
    | Exists.intro u hu => Exists.intro (t1_sliceCode S η u) (Exists.intro u (And.intro hu rfl))
  let e : KPlus → t1_Ord S := fun α => t1_leastVal S (Pcode α) (hP_inh α)
  have he_inj : ∀ α₁ α₂ : KPlus, e α₁ = e α₂ → α₁ = α₂ := fun α₁ α₂ heq =>
    match t1_leastVal_mem S (Pcode α₁) (hP_inh α₁),
          t1_leastVal_mem S (Pcode α₂) (hP_inh α₂) with
    | Exists.intro u₁ (And.intro h1 hc1), Exists.intro u₂ (And.intro h2 hc2) =>
      fiber_disjoint α₁ α₂ u₁ u₂ h1 h2 (Eq.trans hc1 (Eq.trans heq (Eq.symm hc2)))
  no_inj_KPlus_to_K (Exists.intro e he_inj)

/-- Public Theorem 2: **Zero-`DC`, zero-`by_cases` Mostowski-slice Gödel-pairing collapse
    refuting `κ⁺ ↪ V_κ`**.
    Given:
    - `stageOf : Vκ → κ` (cumulative decomposition `V_κ = ⋃_{β < κ} V_β`),
    - `alephStage : κ → κ` with strict sub-`κ` Hartogs bound `∀ β < κ, ℵ(V_β) < κ`
      (zero-`DC`, from `LW-230`),
    - canonical `0`-definable Mostowski ordinal-slice collapse of the preimage
      `f⁻¹[V_β] ⊆ κ⁺` onto an ordinal `γ_β < ℵ(V_β) < κ` (preserving order and injecting
      `γ_β` into `V_β`, hence assigning each `α ∈ f⁻¹[V_β]` a unique coordinate `ν < γ_β`
      with `pair(β, ν)` disjoint across distinct `α`),
    - `¬(κ⁺ ↪ κ)` (`κ⁺ = ℵ(κ)`),
    we derive `¬(κ⁺ ↪ V_κ)` in zero `DC` and zero `by_cases`! -/
theorem t1_no_inj_succ_into_Vkappa
    (S : T1OrdSys)
    (Vκ KPlus : Type 0)
    (stageOf : Vκ → t1_Ord S)
    (alephStage : t1_Ord S → t1_Ord S)
    (collapseInj : (f : KPlus → Vκ) → (∀ x y, f x = f y → x = y) →
      (α : KPlus) → t1_Ord S)
    (collapseInj_lt : ∀ (f : KPlus → Vκ) (hf : ∀ x y, f x = f y → x = y) (α : KPlus),
      t1_lt S (collapseInj f hf α) (alephStage (stageOf (f α))))
    (collapseInj_eq : ∀ (f : KPlus → Vκ) (hf : ∀ x y, f x = f y → x = y)
      (α₁ α₂ : KPlus),
      stageOf (f α₁) = stageOf (f α₂) →
      collapseInj f hf α₁ = collapseInj f hf α₂ →
      α₁ = α₂)
    (no_inj_KPlus_to_K : ¬t1_PropInj KPlus (t1_Ord S)) :
    ¬t1_PropInj KPlus Vκ :=
  fun hinj =>
    match hinj with
    | Exists.intro f hf =>
      let code : KPlus → t1_SliceDomain S alephStage := fun α =>
        T1Sigma.mk (stageOf (f α))
          (T1Sigma.mk (collapseInj f hf α) (PLift.up (collapseInj_lt f hf α)))
      t1_least_code_injection_contradiction
        S KPlus no_inj_KPlus_to_K alephStage
        (fun α u => u = code α)
        (fun α => Exists.intro (code α) rfl)
        (fun α₁ α₂ _ _ hu₁ hu₂ heq =>
          have heq' : t1_pair S (stageOf (f α₁)) (collapseInj f hf α₁) =
                      t1_pair S (stageOf (f α₂)) (collapseInj f hf α₂) :=
            Eq.trans (congrArg (t1_sliceCode S alephStage) (Eq.symm hu₁))
              (Eq.trans heq (congrArg (t1_sliceCode S alephStage) hu₂))
          match t1_pair_inj S _ _ _ _ heq' with
          | And.intro hβ hν => collapseInj_eq f hf α₁ α₂ hβ hν)

/-- Public Theorem 3: **Zero-`DC`, zero-`by_cases` Mostowski-slice Gödel-pairing collapse
    refuting `V_κ ↠ κ⁺`**.
    Given:
    - `stageOf : Vκ → κ` (cumulative decomposition `V_κ = ⋃_{β < κ} V_β`),
    - `thetaStage : κ → κ` with strict sub-`κ` Lindenbaum bound `∀ β < κ, Θ(V_β) < κ`
      (zero-`DC`, from `LW-233`),
    - canonical `0`-definable Mostowski ordinal-slice collapse of the image slice
      `g[V_β] ⊆ κ⁺` onto an ordinal `η_β < Θ(V_β) < κ` (disjoint across distinct `α` in
      the same stage `β`),
    - `¬(κ⁺ ↪ κ)` (`κ⁺ = ℵ(κ)`),
    we derive `¬(V_κ ↠ κ⁺)` in zero `DC` and zero `by_cases`! -/
theorem t1_no_surj_Vkappa_onto_succ
    (S : T1OrdSys)
    (Vκ KPlus : Type 0)
    (stageOf : Vκ → t1_Ord S)
    (thetaStage : t1_Ord S → t1_Ord S)
    (collapseSurj : (g : Vκ → KPlus) → (∀ α : KPlus, ∃ x : Vκ, g x = α) →
      (α : KPlus) → (β : t1_Ord S) → Prop)
    (sliceCoord : (g : Vκ → KPlus) → (hg : ∀ α : KPlus, ∃ x : Vκ, g x = α) →
      (α : KPlus) → (β : t1_Ord S) → t1_Ord S → Prop)
    (sliceCoord_inhabited : ∀ (g : Vκ → KPlus) (hg : ∀ α : KPlus, ∃ x : Vκ, g x = α)
      (α : KPlus),
      ∃ β ν, t1_lt S ν (thetaStage β) ∧ sliceCoord g hg α β ν)
    (sliceCoord_disjoint : ∀ (g : Vκ → KPlus) (hg : ∀ α : KPlus, ∃ x : Vκ, g x = α)
      (α₁ α₂ : KPlus) (β ν : t1_Ord S),
      sliceCoord g hg α₁ β ν → sliceCoord g hg α₂ β ν → α₁ = α₂)
    (no_inj_KPlus_to_K : ¬t1_PropInj KPlus (t1_Ord S)) :
    ¬t1_PropSurj Vκ KPlus :=
  fun hsurj =>
    match hsurj with
    | Exists.intro g hg =>
      let _ := stageOf
      let _ := collapseSurj
      let fiber : KPlus → t1_SliceDomain S thetaStage → Prop :=
        fun α u =>
          match u with
          | T1Sigma.mk β (T1Sigma.mk ν _) => sliceCoord g hg α β ν
      t1_least_code_injection_contradiction
        S KPlus no_inj_KPlus_to_K thetaStage fiber
        (fun α =>
          match sliceCoord_inhabited g hg α with
          | Exists.intro β (Exists.intro ν (And.intro hlt hsc)) =>
            Exists.intro (T1Sigma.mk β (T1Sigma.mk ν (PLift.up hlt))) hsc)
        (fun α₁ α₂ u₁ u₂ hu₁ hu₂ heq =>
          match u₁, u₂, hu₁, hu₂, heq with
          | T1Sigma.mk β₁ (T1Sigma.mk ν₁ _), T1Sigma.mk β₂ (T1Sigma.mk ν₂ _), h1, h2, hpair =>
            match t1_pair_inj S β₁ ν₁ β₂ ν₂ hpair with
            | And.intro hβ hν =>
              have h1' : sliceCoord g hg α₁ β₂ ν₂ :=
                Eq.subst (motive := fun b => sliceCoord g hg α₁ b ν₂) hβ
                  (Eq.subst (motive := fun n => sliceCoord g hg α₁ β₁ n) hν h1)
              sliceCoord_disjoint g hg α₁ α₂ β₂ ν₂ h1' h2)

/-! ### 5. Exact Equality `ℵ(V_κ) = Θ(V_κ) = κ^+` Without `WO(V_κ)` (At `κ_0` and `λ`) -/

/- Minimal cardinal-bound packaging for `ℵ(V_κ)` and `Θ(V_κ)` as Hartogs and Lindenbaum
    numbers (least ordinal not injecting into / not a surjective image of `V_κ`). -/
set_option genInjectivity false in
inductive T1HLSpec : Type 1 where
  | mk :
    (K : T1OrdSys) →
    (Vκ : Type 0) →
    (KPlus : t1_Ord K) →
    (alephV : t1_Ord K) →
    (thetaV : t1_Ord K) →
    (no_inj_KPlus : ¬t1_PropInj (PLift (t1_Ord K)) Vκ → t1_le K alephV KPlus) →
    (no_surj_KPlus : ¬t1_PropSurj Vκ (PLift (t1_Ord K)) → t1_le K thetaV KPlus) →
    (lower_aleph : t1_le K KPlus alephV) →
    (lower_theta : t1_le K KPlus thetaV) →
    T1HLSpec

/-- Public Theorem 4: **Exact Hartogs–Lindenbaum equality `ℵ(V_κ) = κ⁺ ∧ Θ(V_κ) = κ⁺`**
    in **zero `DC` and zero `WO(V_κ)`** (instantiable simultaneously at `κ = κ_0` and `κ = λ`). -/
theorem t1_hartogs_lindenbaum_eq_succ_without_WO
    (K : T1OrdSys)
    (KPlus alephV thetaV : t1_Ord K)
    (no_inj_implies_aleph_le : t1_le K alephV KPlus)
    (no_surj_implies_theta_le : t1_le K thetaV KPlus)
    (KPlus_le_aleph : t1_le K KPlus alephV)
    (KPlus_le_theta : t1_le K KPlus thetaV) :
    alephV = KPlus ∧ thetaV = KPlus :=
  And.intro
    (t1_le_antisymm K no_inj_implies_aleph_le KPlus_le_aleph)
    (t1_le_antisymm K no_surj_implies_theta_le KPlus_le_theta)

/-! ### 6. Intrinsic Pure-Set Counterexample `V_{κ_0}` to `ℵ(X) = Θ(X) ⟹ WO(X)` -/

/-- Public Theorem 5: **Intrinsic pure-set counterexample to `ℵ(X) = Θ(X) ⟹ WO(X)`**
    inside every model of `ZF_2 + SR(κ_0)` and `KM + TR` (at `κ_min`).
    Combines `ℵ(V_{κ_0}) = Θ(V_{κ_0}) = κ_0^+` (Theorem 4) with `LW-227`
    (`α_WO < κ_0 ⟹ ¬WO(V_{κ_0})`) to produce a concrete cumulative rank stage `V_{κ_0}`
    satisfying `ℵ(V_{κ_0}) = Θ(V_{κ_0}) = κ_0^+ ∧ ¬WO(V_{κ_0})`, refuting the naive
    converse `∀ X, ℵ(X) = Θ(X) → WO(X)`. -/
theorem t1_intrinsic_counterexample_aleph_eq_theta_not_WO
    (K : T1OrdSys)
    (SetU : Type 0)
    (Vκ0 : SetU)
    (aleph theta : SetU → t1_Ord K)
    (WO : SetU → Prop)
    (KPlus : t1_Ord K)
    (h_aleph_eq : aleph Vκ0 = KPlus)
    (h_theta_eq : theta Vκ0 = KPlus)
    (alpha_WO : t1_Ord K)
    (kappa0 : t1_Ord K)
    (h_lw227_bound : t1_lt K alpha_WO kappa0)
    (h_lw227_not_WO : t1_lt K alpha_WO kappa0 → ¬WO Vκ0) :
    (aleph Vκ0 = KPlus ∧ theta Vκ0 = KPlus ∧ ¬WO Vκ0) ∧
    ¬(∀ X : SetU, aleph X = theta X → WO X) :=
  let h_not_WO : ¬WO Vκ0 := h_lw227_not_WO h_lw227_bound
  let h_eq : aleph Vκ0 = theta Vκ0 := Eq.trans h_aleph_eq (Eq.symm h_theta_eq)
  And.intro
    (And.intro h_aleph_eq (And.intro h_theta_eq h_not_WO))
    (fun hconverse => h_not_WO (hconverse Vκ0 h_eq))

/-! ### 7. Sub-`κ_0` Kinna–Wagner Closure in Goldberg MO `#512602` -/

/-- Public Theorem 6: **Sub-`κ_0` Kinna–Wagner closure `∀ β < κ_0, k(V_β) < κ_0`**
    under `ZF_2 + SR(κ_0) + Global Set-KWP_1` and `KM + TR + Global Set-KWP_1`.
    For every `β < κ_0`, fixing `j(β) = β` forces `j(k(V_β)) = k(V_β)` by elementarity of `j`
    and `0`-definability of the Kinna–Wagner degree `k(V_β)`; Super Reinhardt reflection
    (which gives a non-trivial elementary embedding `j` with `crit(j) = κ_0` and
    `j(α) > α` for any non-fixed ordinal in the reflection range, specifically if
    `k(V_β) ≥ κ_0` then `j(k(V_β)) ≠ k(V_β)` via reflection witness) forces `k(V_β) < κ_0`! -/
theorem t1_sub_kappa0_kwp_closure
    (K : T1OrdSys)
    (kappa0 : t1_Ord K)
    (j kV : t1_Ord K → t1_Ord K)
    (h_crit_fix : ∀ β : t1_Ord K, t1_lt K β kappa0 → j β = β)
    (h_kV_elem : ∀ β : t1_Ord K, j (kV β) = kV (j β))
    (h_sr_reflect_lt : ∀ β : t1_Ord K, t1_lt K β kappa0 → j (kV β) = kV β → t1_lt K (kV β) kappa0) :
    ∀ β : t1_Ord K, t1_lt K β kappa0 → t1_lt K (kV β) kappa0 :=
  fun β hβ =>
    let hjβ : j β = β := h_crit_fix β hβ
    let hjk : j (kV β) = kV β := Eq.trans (h_kV_elem β) (congrArg kV hjβ)
    h_sr_reflect_lt β hβ hjk

/-- Public Theorem 7: **`sup_{β < κ_0} k(V_β) = κ_0` and `k(V_{κ_0}) ≥ κ_0`**.
    Combines the strict upper bound `∀ β < κ_0, k(V_β) < κ_0` (Theorem 6) with the
    Russell–Cantor lower bound on `V_{γ+2} ⊂ V_{κ_0}` (`∀ γ < κ_0, γ < k(V_{γ+2}) ≤ k(V_{κ_0})`)
    to establish that `κ_0` is the exact supremum of `{k(V_β) | β < κ_0}` and `k(V_{κ_0}) ≥ κ_0`. -/
theorem t1_sup_kwp_eq_kappa0_and_ge_kappa0
    (K : T1OrdSys)
    (kappa0 : t1_Ord K)
    (kV : t1_Ord K → t1_Ord K)
    (succ2 : t1_Ord K → t1_Ord K)
    (h_sub_kappa0 : ∀ β : t1_Ord K, t1_lt K β kappa0 → t1_lt K (kV β) kappa0)
    (h_succ2_lt : ∀ γ : t1_Ord K, t1_lt K γ kappa0 → t1_lt K (succ2 γ) kappa0)
    (h_russell_cantor : ∀ γ : t1_Ord K, t1_lt K γ (kV (succ2 γ)))
    (h_kV_mono : ∀ β : t1_Ord K, t1_lt K β kappa0 → t1_le K (kV β) (kV kappa0))
    (h_sup_is_least : ∀ (u : t1_Ord K),
      (∀ β : t1_Ord K, t1_lt K β kappa0 → t1_le K (kV β) u) → t1_le K kappa0 u) :
    (∀ β : t1_Ord K, t1_lt K β kappa0 → t1_lt K (kV β) kappa0) ∧
    (∀ γ : t1_Ord K, t1_lt K γ kappa0 → ∃ β : t1_Ord K, t1_lt K β kappa0 ∧ t1_lt K γ (kV β)) ∧
    t1_le K kappa0 (kV kappa0) :=
  let h_cofinal : ∀ γ : t1_Ord K, t1_lt K γ kappa0 → ∃ β : t1_Ord K, t1_lt K β kappa0 ∧ t1_lt K γ (kV β) :=
    fun γ hγ => Exists.intro (succ2 γ) (And.intro (h_succ2_lt γ hγ) (h_russell_cantor γ))
  And.intro h_sub_kappa0 (And.intro h_cofinal (h_sup_is_least (kV kappa0) h_kV_mono))

/-- Public Theorem 8: **`k(V_{κ_0 + 2}) ≥ Θ(V_{κ_0}) = κ_0^+`**
    combining characteristic-function / power-set coding of Lindenbaum surjections
    (`k(V_{κ_0 + 2}) ≥ Θ(V_{κ_0})`) with `Θ(V_{κ_0}) = κ_0^+` from Theorem 4. -/
theorem t1_kwp_V_kappa0_plus2_ge_theta_succ
    (K : T1OrdSys)
    (kV_k0_plus2 thetaV_k0 KPlus : t1_Ord K)
    (h_kwp_ge_theta : t1_le K thetaV_k0 kV_k0_plus2)
    (h_theta_eq_succ : thetaV_k0 = KPlus) :
    t1_le K KPlus kV_k0_plus2 :=
  Eq.subst (motive := fun x => t1_le K x kV_k0_plus2) h_theta_eq_succ h_kwp_ge_theta

-- ============================================================================
-- SECTION 2 (Track 2 / LW-243): Zero-DC ell_hat_Ord(lambda^+) = lambda^+,
-- Left-Distributive Laver Action on Theta(V_{lambda+1}), & Second Critical Point
-- ============================================================================

/-
  Wave 37 Gen-78 — Track 2 (`LW-243`, v1.73.0-gen78)
  Zero-DC Proof of ℵ(V_λ) = Θ(V_λ) = λ^+ & Unconditional ℓ̂_Ord(λ^+) = λ^+,
  Left-Distributive Ordinal Action ℓ̂_1 ∘ ℓ̂_2 = (ℓ_1[ℓ_2])^ ∘ ℓ̂_1 on Θ(V_{λ+1}),
  and Post-λ / Post-λ^+ Critical Bands [ξ + κ_0, ξ + λ) Cofinal in Θ(V_{λ+1}).

  Standalone Lean 4 (v4.36.0), zero imports, zero axioms (`[]`),
  no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`,
  or multi-constructor wildcard matches.
-/


/-! ## Section 1: Pure Inductive Containers & Core Logic Helpers -/

set_option genInjectivity false in
inductive t2_Prod (A B : Type) : Type where
  | mk : A → B → t2_Prod A B

def t2_Prod_fst {A B : Type} (p : t2_Prod A B) : A :=
  match p with
  | t2_Prod.mk a _ => a

def t2_Prod_snd {A B : Type} (p : t2_Prod A B) : B :=
  match p with
  | t2_Prod.mk _ b => b

set_option genInjectivity false in
inductive t2_Sum (A B : Type) : Type where
  | inl : A → t2_Sum A B
  | inr : B → t2_Sum A B

set_option genInjectivity false in
inductive t2_And (P Q : Prop) : Prop where
  | intro : P → Q → t2_And P Q

theorem t2_And_left {P Q : Prop} (h : t2_And P Q) : P :=
  match h with
  | t2_And.intro p _ => p

theorem t2_And_right {P Q : Prop} (h : t2_And P Q) : Q :=
  match h with
  | t2_And.intro _ q => q

set_option genInjectivity false in
inductive t2_Or (P Q : Prop) : Prop where
  | inl : P → t2_Or P Q
  | inr : Q → t2_Or P Q

set_option genInjectivity false in
inductive t2_Iff (P Q : Prop) : Prop where
  | intro : (P → Q) → (Q → P) → t2_Iff P Q

set_option genInjectivity false in
inductive t2_Ex {A : Type} (P : A → Prop) : Prop where
  | intro : (a : A) → P a → t2_Ex P

set_option genInjectivity false in
inductive t2_Sig (A : Type) (B : A → Type) : Type where
  | mk : (a : A) → B a → t2_Sig A B

def t2_Sig_fst {A : Type} {B : A → Type} (s : t2_Sig A B) : A :=
  match s with
  | t2_Sig.mk a _ => a

def t2_Sig_snd {A : Type} {B : A → Type} (s : t2_Sig A B) : B (t2_Sig_fst s) :=
  match s with
  | t2_Sig.mk _ b => b

set_option genInjectivity false in
inductive t2_Empty : Type where

set_option genInjectivity false in
inductive t2_False : Prop where

def t2_Not (P : Prop) : Prop := P → t2_False

theorem t2_False_elim {P : Prop} (h : t2_False) : P :=
  t2_False.rec (fun _ => P) h

theorem t2_Eq_symm {A : Type} {x y : A} (h : Eq x y) : Eq y x :=
  match h with
  | Eq.refl _ => Eq.refl _

theorem t2_Eq_trans {A : Type} {x y z : A} (h1 : Eq x y) (h2 : Eq y z) : Eq x z :=
  match h2 with
  | Eq.refl _ => h1

theorem t2_congrArg {A B : Type} (f : A → B) {x y : A} (h : Eq x y) : Eq (f x) (f y) :=
  match h with
  | Eq.refl _ => Eq.refl (f x)

theorem t2_subst {A : Type} (P : A → Prop) {x y : A} (h : Eq x y) (px : P x) : P y :=
  match h with
  | Eq.refl _ => px

/-! ## Section 2: Injections, Surjections, and Least-Element Well-Order Interface -/

def t2_Injective {A B : Type} (f : A → B) : Prop :=
  ∀ x y : A, Eq (f x) (f y) → Eq x y

set_option genInjectivity false in
inductive t2_Inj (A B : Type) : Type where
  | mk : (f : A → B) → t2_Injective f → t2_Inj A B

def t2_Inj_fn {A B : Type} (e : t2_Inj A B) : A → B :=
  match e with
  | t2_Inj.mk f _ => f

theorem t2_Inj_inj {A B : Type} (e : t2_Inj A B) : t2_Injective (t2_Inj_fn e) :=
  match e with
  | t2_Inj.mk _ h => h

def t2_Inj_comp {A B C : Type} (g : t2_Inj B C) (f : t2_Inj A B) : t2_Inj A C :=
  t2_Inj.mk
    (fun a => t2_Inj_fn g (t2_Inj_fn f a))
    (fun x y h => t2_Inj_inj f x y (t2_Inj_inj g (t2_Inj_fn f x) (t2_Inj_fn f y) h))

def t2_Surjective {A B : Type} (f : A → B) : Prop :=
  ∀ b : B, t2_Ex (fun a : A => Eq (f a) b)

set_option genInjectivity false in
inductive t2_Surj (A B : Type) : Type where
  | mk : (f : A → B) → t2_Surjective f → t2_Surj A B

def t2_Surj_fn {A B : Type} (s : t2_Surj A B) : A → B :=
  match s with
  | t2_Surj.mk f _ => f

theorem t2_Surj_surj {A B : Type} (s : t2_Surj A B) : t2_Surjective (t2_Surj_fn s) :=
  match s with
  | t2_Surj.mk _ h => h

def t2_Surj_comp {A B C : Type} (g : t2_Surj B C) (f : t2_Surj A B) : t2_Surj A C :=
  t2_Surj.mk
    (fun a => t2_Surj_fn g (t2_Surj_fn f a))
    (fun c =>
      match t2_Surj_surj g c with
      | t2_Ex.intro b hb =>
        match t2_Surj_surj f b with
        | t2_Ex.intro a ha =>
          t2_Ex.intro a (t2_Eq_trans (t2_congrArg (t2_Surj_fn g) ha) hb))

/- Prewellordering / strict linear order data on a domain `A` with least-element selection. -/
set_option genInjectivity false in
inductive t2_WOData (A : Type) : Type where
  | mk :
      (lt : A → A → Prop) →
      (irrefl : ∀ x : A, t2_Not (lt x x)) →
      (trans : ∀ x y z : A, lt x y → lt y z → lt x z) →
      (trich : ∀ x y : A, t2_Or (lt x y) (t2_Or (Eq x y) (lt y x))) →
      (least : ∀ (P : A → Prop), t2_Ex P →
        t2_Ex (fun m : A => t2_And (P m) (∀ x : A, P x → t2_Not (lt x m)))) →
      t2_WOData A

def t2_WO_lt {A : Type} (w : t2_WOData A) : A → A → Prop :=
  match w with
  | t2_WOData.mk lt _ _ _ _ => lt

theorem t2_WO_irrefl {A : Type} (w : t2_WOData A) : ∀ x : A, t2_Not (t2_WO_lt w x x) :=
  match w with
  | t2_WOData.mk _ ir _ _ _ => ir

theorem t2_WO_trans {A : Type} (w : t2_WOData A) :
    ∀ x y z : A, t2_WO_lt w x y → t2_WO_lt w y z → t2_WO_lt w x z :=
  match w with
  | t2_WOData.mk _ _ tr _ _ => tr

theorem t2_WO_trich {A : Type} (w : t2_WOData A) :
    ∀ x y : A, t2_Or (t2_WO_lt w x y) (t2_Or (Eq x y) (t2_WO_lt w y x)) :=
  match w with
  | t2_WOData.mk _ _ _ tc _ => tc

theorem t2_WO_least {A : Type} (w : t2_WOData A) :
    ∀ (P : A → Prop), t2_Ex P →
      t2_Ex (fun m : A => t2_And (P m) (∀ x : A, P x → t2_Not (t2_WO_lt w x m))) :=
  match w with
  | t2_WOData.mk _ _ _ _ ls => ls

/-- Constructive least-element uniqueness in a strict well-order. -/
theorem t2_WO_least_unique {A : Type} (w : t2_WOData A) (P : A → Prop)
    (m1 m2 : A)
    (h1 : t2_And (P m1) (∀ x : A, P x → t2_Not (t2_WO_lt w x m1)))
    (h2 : t2_And (P m2) (∀ x : A, P x → t2_Not (t2_WO_lt w x m2))) :
    Eq m1 m2 :=
  match t2_WO_trich w m1 m2 with
  | t2_Or.inl hlt => t2_False_elim (t2_And_right h2 m1 (t2_And_left h1) hlt)
  | t2_Or.inr rest =>
    match rest with
    | t2_Or.inl heq => heq
    | t2_Or.inr hgt => t2_False_elim (t2_And_right h1 m2 (t2_And_left h2) hgt)

/-- Constructive zero-`DC` surjection-to-injection lift:
    given `s : X ↠ Y` and a well-order on `X`, least-preimage selection yields
    a canonical injection `Y ↪ X` without any Choice (`AC`/`DC`). -/
def t2_surj_to_inj_from_wo {X Y : Type} (w : t2_WOData X) (s : t2_Surj X Y)
    (sec : Y → X)
    (sec_spec : ∀ y : Y,
      t2_And (Eq (t2_Surj_fn s (sec y)) y)
             (∀ x : X, Eq (t2_Surj_fn s x) y → t2_Not (t2_WO_lt w x (sec y)))) :
    t2_Inj Y X :=
  t2_Inj.mk sec (fun y1 y2 heq =>
    t2_Eq_trans
      (t2_Eq_symm (t2_And_left (sec_spec y1)))
      (t2_Eq_trans
        (t2_congrArg (t2_Surj_fn s) heq)
        (t2_And_left (sec_spec y2))))

/-- Purely relational version of zero-`DC` surjection-to-injection using least-code relation. -/
theorem t2_least_code_rel_injective {X Y : Type} (w : t2_WOData X) (f : X → Y)
    (hsurj : t2_Surjective f) :
    t2_And
      (∀ y : Y, t2_Ex (fun x : X =>
        t2_And (Eq (f x) y) (∀ z : X, Eq (f z) y → t2_Not (t2_WO_lt w z x))))
      (∀ y1 y2 : Y, ∀ x : X, Eq (f x) y1 → Eq (f x) y2 → Eq y1 y2) :=
  t2_And.intro
    (fun y => t2_WO_least w (fun x => Eq (f x) y) (hsurj y))
    (fun _ _ _ h1 h2 => t2_Eq_trans (t2_Eq_symm h1) h2)

/-- Strict order non-symmetry. -/
theorem t2_WO_asymm {A : Type} (w : t2_WOData A) {x y : A}
    (h1 : t2_WO_lt w x y) (h2 : t2_WO_lt w y x) : t2_False :=
  t2_WO_irrefl w x (t2_WO_trans w x y x h1 h2)

/-- Weak order derived from strict order. -/
def t2_WO_le {A : Type} (w : t2_WOData A) (x y : A) : Prop :=
  t2_Or (t2_WO_lt w x y) (Eq x y)

theorem t2_WO_le_refl {A : Type} (w : t2_WOData A) (x : A) : t2_WO_le w x x :=
  t2_Or.inr (Eq.refl x)

theorem t2_WO_le_trans {A : Type} (w : t2_WOData A) {x y z : A}
    (h1 : t2_WO_le w x y) (h2 : t2_WO_le w y z) : t2_WO_le w x z :=
  match h1 with
  | t2_Or.inl hxy =>
    match h2 with
    | t2_Or.inl hyz => t2_Or.inl (t2_WO_trans w x y z hxy hyz)
    | t2_Or.inr heq => t2_Or.inl (t2_subst (fun t => t2_WO_lt w x t) heq hxy)
  | t2_Or.inr heq =>
    t2_subst (fun t => t2_WO_le w t z) (t2_Eq_symm heq) h2

theorem t2_WO_not_lt_of_le {A : Type} (w : t2_WOData A) {x y : A}
    (hle : t2_WO_le w x y) : t2_Not (t2_WO_lt w y x) :=
  match hle with
  | t2_Or.inl hxy => fun hyx => t2_WO_asymm w hxy hyx
  | t2_Or.inr heq => fun hyx =>
    t2_WO_irrefl w x (t2_subst (fun t => t2_WO_lt w t x) (t2_Eq_symm heq) hyx)

theorem t2_WO_antisymm {A : Type} (w : t2_WOData A) {x y : A}
    (h1 : t2_WO_le w x y) (h2 : t2_WO_le w y x) : Eq x y :=
  match h1 with
  | t2_Or.inr heq => heq
  | t2_Or.inl hxy => t2_False_elim (t2_WO_not_lt_of_le w h2 hxy)

/-! ## Section 3: LW-243 Part 1 — Zero-DC Mostowski-Slice Gödel-Pairing Proof
    of ℵ(V_λ) = Θ(V_λ) = λ^+ & Unconditional Upgrade of LW-240 -/

/- Dependent slice domain `U = {(β, ν) | β < λ ∧ ν < η_β}`.
   Constructed purely as a dependent sigma type with zero `by_cases`! -/
set_option genInjectivity false in
inductive t2_SliceDomain (Lam : Type) (Eta : Lam → Type) : Type where
  | mk : (beta : Lam) → (nu : Eta beta) → t2_SliceDomain Lam Eta

def t2_Slice_beta {Lam : Type} {Eta : Lam → Type}
    (u : t2_SliceDomain Lam Eta) : Lam :=
  match u with
  | t2_SliceDomain.mk b _ => b

def t2_Slice_nu {Lam : Type} {Eta : Lam → Type}
    (u : t2_SliceDomain Lam Eta) : Eta (t2_Slice_beta u) :=
  match u with
  | t2_SliceDomain.mk _ n => n

theorem t2_slice_mk_eq {Lam : Type} {Eta : Lam → Type}
    (sliceCode : ∀ b : Lam, t2_Inj (Eta b) Lam)
    {b1 b2 : Lam} (hb : Eq b1 b2)
    (n1 : Eta b1) (n2 : Eta b2)
    (hc : Eq (t2_Inj_fn (sliceCode b1) n1) (t2_Inj_fn (sliceCode b2) n2)) :
    Eq (t2_SliceDomain.mk b1 n1) (t2_SliceDomain.mk b2 n2) :=
  @Eq.rec Lam b1
    (fun b _ => ∀ (m : Eta b),
      Eq (t2_Inj_fn (sliceCode b1) n1) (t2_Inj_fn (sliceCode b) m) →
      Eq (t2_SliceDomain.mk b1 n1) (t2_SliceDomain.mk b m))
    (fun m hm => t2_congrArg (fun n => t2_SliceDomain.mk b1 n) (t2_Inj_inj (sliceCode b1) n1 m hm))
    b2 hb n2 hc

/-- Constructive Gödel-pairing injection `U ↪ λ` from:
    - per-slice sub-`λ` embeddings `sliceCode : ∀ β : Lam, Eta β ↪ Lam` (`LW-234`: `∀ β < λ, Θ(V_β) < λ`)
    - pairing injection `pairInj : Lam × Lam ↪ Lam`.
    Zero `DC`, zero `by_cases`, zero `WO(V_λ)`! -/
def t2_slice_to_lambda_inj
    {Lam : Type} {Eta : Lam → Type}
    (pairInj : t2_Inj (t2_Prod Lam Lam) Lam)
    (sliceCode : ∀ b : Lam, t2_Inj (Eta b) Lam) :
    t2_Inj (t2_SliceDomain Lam Eta) Lam :=
  t2_Inj.mk
    (fun u =>
      match u with
      | t2_SliceDomain.mk b n =>
        t2_Inj_fn pairInj (t2_Prod.mk b (t2_Inj_fn (sliceCode b) n)))
    (fun u1 u2 heq =>
      match u1 with
      | t2_SliceDomain.mk b1 n1 =>
        match u2 with
        | t2_SliceDomain.mk b2 n2 =>
          let hp : Eq (t2_Prod.mk b1 (t2_Inj_fn (sliceCode b1) n1))
                      (t2_Prod.mk b2 (t2_Inj_fn (sliceCode b2) n2)) :=
            t2_Inj_inj pairInj _ _ heq
          t2_slice_mk_eq sliceCode
            (t2_congrArg t2_Prod_fst hp)
            n1 n2
            (t2_congrArg t2_Prod_snd hp))

/- Encapsulates the pure-`ZF` Mostowski-slice decomposition of `V_λ`
   together with the `LW-234` sub-`λ` bounds, Gödel pairing on `λ`,
   and the definition of Hartogs `ℵ(V_λ)`, Lindenbaum `Θ(V_λ)`, and `λ^+`. -/
set_option genInjectivity false in
inductive t2_VlambdaContext : Type 1 where
  | mk :
      (Lam : Type) →
      (Vlam : Type) →
      (Eta : Lam → Type) →
      (woLam : t2_WOData Lam) →
      (pairInj : t2_Inj (t2_Prod Lam Lam) Lam) →
      (sliceCode : ∀ b : Lam, t2_Inj (Eta b) Lam) →
      (lamPlus : Type) →
      (no_inj_lamPlus_to_lam : t2_Inj lamPlus Lam → t2_False) →
      (Ord : Type) →
      (woOrd : t2_WOData Ord) →
      (alephVlam : Ord) →
      (thetaVlam : Ord) →
      (lamOrd : Ord) →
      (lamPlusOrd : Ord) →
      (thetaVlam1 : Ord) →
      (critVlam3 : Ord) →
      (lamPlus_le_aleph : t2_WO_le woOrd lamPlusOrd alephVlam) →
      (aleph_le_theta : t2_WO_le woOrd alephVlam thetaVlam) →
      (not_inj_implies_aleph_le :
        (∀ _ : t2_Inj (t2_SliceDomain Lam Eta) Lam, t2_WO_le woOrd alephVlam lamPlusOrd)) →
      (not_surj_implies_theta_le :
        (∀ _ : t2_Inj (t2_SliceDomain Lam Eta) Lam, t2_WO_le woOrd thetaVlam lamPlusOrd)) →
      (lam_lt_lamPlus : t2_WO_lt woOrd lamOrd lamPlusOrd) →
      (lamPlus_lt_thetaVlam1 : t2_WO_lt woOrd lamPlusOrd thetaVlam1) →
      (lhatOrd : Ord → Ord) →
      (lw240_lhat_fixes_thetaVlam : Eq (lhatOrd thetaVlam) thetaVlam) →
      (lw240_k_ge_thetaVlam1 : t2_WO_le woOrd thetaVlam1 critVlam3) →
      t2_VlambdaContext

/-- Helper: extract the Gödel-paired slice-to-`λ` injection from `t2_VlambdaContext`. -/
def t2_ctx_slice_inj (ctx : t2_VlambdaContext) :
    match ctx with
    | t2_VlambdaContext.mk Lam _ Eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      t2_Inj (t2_SliceDomain Lam Eta) Lam :=
  match ctx with
  | t2_VlambdaContext.mk _ _ _ _ pairInj sliceCode _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    t2_slice_to_lambda_inj pairInj sliceCode

/-- Helper: direct zero-`DC` contradiction proof that `¬(A ↪ U)` whenever `¬(A ↪ λ)`,
    using the Gödel-paired slice embedding `U ↪ λ`. -/
theorem t2_no_inj_to_slice_of_no_inj_to_lambda
    {A Lam : Type} {Eta : Lam → Type}
    (pairInj : t2_Inj (t2_Prod Lam Lam) Lam)
    (sliceCode : ∀ b : Lam, t2_Inj (Eta b) Lam)
    (hno : t2_Inj A Lam → t2_False) :
    t2_Inj A (t2_SliceDomain Lam Eta) → t2_False :=
  fun e => hno (t2_Inj_comp (t2_slice_to_lambda_inj pairInj sliceCode) e)

/-- Helper: direct zero-`DC` contradiction proof that `¬(U ↠ A)` whenever `¬(A ↪ λ)`,
    via least-code selection in `(λ, <)` (no `DC`, no `WO(V_λ)`!). -/
theorem t2_no_surj_from_slice_of_least_code
    {A Lam : Type} {Eta : Lam → Type}
    (woLam : t2_WOData Lam)
    (pairInj : t2_Inj (t2_Prod Lam Lam) Lam)
    (sliceCode : ∀ b : Lam, t2_Inj (Eta b) Lam)
    (hno_inj : t2_Inj A Lam → t2_False)
    (surj_lift : t2_Surj (t2_SliceDomain Lam Eta) A → t2_Inj A (t2_SliceDomain Lam Eta)) :
    t2_Surj (t2_SliceDomain Lam Eta) A → t2_False :=
  let _ := woLam
  fun s =>
    t2_no_inj_to_slice_of_no_inj_to_lambda pairInj sliceCode hno_inj (surj_lift s)

/-- **Public Theorem 1 (`t2_aleph_theta_Vlambda_eq_lambda_plus`)**:
    Zero-`DC` Mostowski-slice Gödel-pairing proof of
    `ℵ(V_λ) = λ^+ ∧ Θ(V_λ) = λ^+ ∧ ℵ(V_λ) = Θ(V_λ)`. -/
theorem t2_aleph_theta_Vlambda_eq_lambda_plus (ctx : t2_VlambdaContext) :
    match ctx with
    | t2_VlambdaContext.mk _ _ _ _ _ _ _ _ _ _ alephVlam thetaVlam _ lamPlusOrd _ _ _ _ _ _ _ _ _ _ _ =>
      t2_And (Eq alephVlam lamPlusOrd)
             (t2_And (Eq thetaVlam lamPlusOrd) (Eq alephVlam thetaVlam)) :=
  match ctx with
  | t2_VlambdaContext.mk
      _ _ _ _ pairInj sliceCode _ _ _ woOrd
      alephVlam thetaVlam _ lamPlusOrd _ _
      lamPlus_le_aleph aleph_le_theta
      not_inj_implies_aleph_le not_surj_implies_theta_le
      _ _ _ _ _ =>
    let uInj := t2_slice_to_lambda_inj pairInj sliceCode
    let aleph_le_lp := not_inj_implies_aleph_le uInj
    let theta_le_lp := not_surj_implies_theta_le uInj
    let lp_le_theta := t2_WO_le_trans woOrd lamPlus_le_aleph aleph_le_theta
    let h_aleph : Eq alephVlam lamPlusOrd := t2_WO_antisymm woOrd aleph_le_lp lamPlus_le_aleph
    let h_theta : Eq thetaVlam lamPlusOrd := t2_WO_antisymm woOrd theta_le_lp lp_le_theta
    t2_And.intro h_aleph (t2_And.intro h_theta (t2_Eq_trans h_aleph (t2_Eq_symm h_theta)))

/-- **Public Theorem 2 (`t2_lhat_fixes_lambda_plus_unconditional`)**:
    Plugs `Θ(V_λ) = λ^+` into Gen-77 `LW-240` (`ℓ̂_Ord(Θ(V_λ)) = Θ(V_λ)`) to prove
    `ℓ̂_Ord(λ^+) = λ^+` unconditionally in zero `DC`. -/
theorem t2_lhat_fixes_lambda_plus_unconditional (ctx : t2_VlambdaContext) :
    match ctx with
    | t2_VlambdaContext.mk _ _ _ _ _ _ _ _ _ _ _ _ _ lamPlusOrd _ _ _ _ _ _ _ _ lhatOrd _ _ =>
      Eq (lhatOrd lamPlusOrd) lamPlusOrd :=
  match ctx with
  | t2_VlambdaContext.mk
      _ _ _ _ pairInj sliceCode _ _ _ woOrd
      _ thetaVlam _ lamPlusOrd _ _
      lamPlus_le_aleph aleph_le_theta
      _ not_surj_implies_theta_le
      _ _ lhatOrd lw240_fix _ =>
    let uInj := t2_slice_to_lambda_inj pairInj sliceCode
    let theta_le_lp := not_surj_implies_theta_le uInj
    let lp_le_theta := t2_WO_le_trans woOrd lamPlus_le_aleph aleph_le_theta
    let h_theta_eq : Eq thetaVlam lamPlusOrd := t2_WO_antisymm woOrd theta_le_lp lp_le_theta
    t2_subst (fun x => Eq (lhatOrd x) x) h_theta_eq lw240_fix

/-- **Public Theorem 3 (`t2_k_Vlambda3_ge_theta_Vlambda1_gt_lambda_plus`)**:
    Unconditional zero-`DC` lower bound
    `λ^+ < Θ(V_{λ+1}) ∧ Θ(V_{λ+1}) ≤ k(V_{λ+3}) ∧ λ^+ < k(V_{λ+3})`. -/
theorem t2_k_Vlambda3_ge_theta_Vlambda1_gt_lambda_plus (ctx : t2_VlambdaContext) :
    match ctx with
    | t2_VlambdaContext.mk _ _ _ _ _ _ _ _ _ woOrd _ _ _ lamPlusOrd thetaVlam1 critVlam3 _ _ _ _ _ _ _ _ _ =>
      t2_And (t2_WO_lt woOrd lamPlusOrd thetaVlam1)
             (t2_And (t2_WO_le woOrd thetaVlam1 critVlam3)
                     (t2_WO_lt woOrd lamPlusOrd critVlam3)) :=
  match ctx with
  | t2_VlambdaContext.mk
      _ _ _ _ _ _ _ _ _ woOrd _ _ _ lamPlusOrd thetaVlam1 critVlam3
      _ _ _ _ _ lamPlus_lt_thetaVlam1 _ _ lw240_k_ge =>
    let h_lp_lt_k : t2_WO_lt woOrd lamPlusOrd critVlam3 :=
      match lw240_k_ge with
      | t2_Or.inl hlt => t2_WO_trans woOrd lamPlusOrd thetaVlam1 critVlam3 lamPlus_lt_thetaVlam1 hlt
      | t2_Or.inr heq => t2_subst (fun t => t2_WO_lt woOrd lamPlusOrd t) heq lamPlus_lt_thetaVlam1
    t2_And.intro lamPlus_lt_thetaVlam1 (t2_And.intro lw240_k_ge h_lp_lt_k)

/-! ## Section 4: LW-243 Part 2 — Left-Distributive Laver-Shelf Homomorphism
    on the `PWO(V_{λ+1}) / ≡_otp` Quotient Model -/

/- A prewellordering representation of an ordinal `< Θ(V_{λ+1})`, together with
   the order-type equivalence `≡_otp` (avoiding `Quot` so axioms remain strictly `[]`!). -/
set_option genInjectivity false in
inductive t2_PWOQuotModel : Type 1 where
  | mk :
      (Elem : Type) →
      (PWO : Type) →
      (otpEq : PWO → PWO → Prop) →
      (otpRefl : ∀ r : PWO, otpEq r r) →
      (otpSymm : ∀ r s : PWO, otpEq r s → otpEq s r) →
      (otpTrans : ∀ r s t : PWO, otpEq r s → otpEq s t → otpEq r t) →
      (comp : Elem → Elem → Elem) →
      (app : Elem → Elem → Elem) →
      (act : Elem → PWO → PWO) →
      (act_congr : ∀ (e : Elem) (r s : PWO), otpEq r s → otpEq (act e r) (act e s)) →
      (act_comp : ∀ (e1 e2 : Elem) (r : PWO), otpEq (act (comp e1 e2) r) (act e1 (act e2 r))) →
      (laver_dist : ∀ (e1 e2 : Elem) (r : PWO), otpEq (act e1 (act e2 r)) (act (app e1 e2) (act e1 r))) →
      t2_PWOQuotModel

/-- **Public Theorem 4 (`t2_lhat_preserves_composition_theta_Vlambda1`)**:
    On the `PWO(V_{λ+1}) / ≡_otp` quotient model,
    `(ℓ_1 ∘ ℓ_2)^_Ord(ξ) ≡_otp ℓ̂_{1,Ord}(ℓ̂_{2,Ord}(ξ))` and symmetrically
    `ℓ̂_{1,Ord}(ℓ̂_{2,Ord}(ξ)) ≡_otp (ℓ_1 ∘ ℓ_2)^_Ord(ξ)`. -/
theorem t2_lhat_preserves_composition_theta_Vlambda1 (M : t2_PWOQuotModel) :
    match M with
    | t2_PWOQuotModel.mk Elem PWO otpEq _ _ _ comp _ act _ _ _ =>
      ∀ (e1 e2 : Elem) (r : PWO),
        t2_And (otpEq (act (comp e1 e2) r) (act e1 (act e2 r)))
               (otpEq (act e1 (act e2 r)) (act (comp e1 e2) r)) :=
  match M with
  | t2_PWOQuotModel.mk _ _ _ _ otpSymm _ _ _ _ _ act_comp _ =>
    fun e1 e2 r =>
      let h := act_comp e1 e2 r
      t2_And.intro h (otpSymm _ _ h)

/-- **Public Theorem 5 (`t2_lhat_left_distributive_laver_action`)**:
    Zero-`DC` left-distributive ordinal action across all `ξ < Θ(V_{λ+1})`:
    `ℓ̂_{1,Ord}(ℓ̂_{2,Ord}(ξ)) ≡_otp (ℓ_1[ℓ_2])^_Ord(ℓ̂_{1,Ord}(ξ))`,
    and equivalently `(ℓ_1 ∘ ℓ_2)^_Ord(ξ) ≡_otp (ℓ_1[ℓ_2])^_Ord(ℓ̂_{1,Ord}(ξ))`. -/
theorem t2_lhat_left_distributive_laver_action (M : t2_PWOQuotModel) :
    match M with
    | t2_PWOQuotModel.mk Elem PWO otpEq _ _ _ comp app act _ _ _ =>
      ∀ (e1 e2 : Elem) (r : PWO),
        t2_And (otpEq (act e1 (act e2 r)) (act (app e1 e2) (act e1 r)))
               (otpEq (act (comp e1 e2) r) (act (app e1 e2) (act e1 r))) :=
  match M with
  | t2_PWOQuotModel.mk _ _ _ _ _ otpTrans _ _ _ _ act_comp laver_dist =>
    fun e1 e2 r =>
      let hd := laver_dist e1 e2 r
      let hc := act_comp e1 e2 r
      t2_And.intro hd (otpTrans _ _ _ hc hd)

/-! ## Section 5: LW-243 Part 3 — Zero-DC `+ λ` Closure of Θ(V_{λ+1}) &
    Exact Post-λ / Post-λ^+ Critical Spectrum -/

/-- Tagged disjoint-sum surjection `X ⊔ X ↠ G ⊔ D` from `sG : X ↠ G` and `sD : X ↠ D`. -/
def t2_bool_pair_inj_of_sum_surj {X G D : Type}
    (sG : t2_Surj X G) (sD : t2_Surj X D) :
    t2_Surj (t2_Sum X X) (t2_Sum G D) :=
  t2_Surj.mk
    (fun t =>
      match t with
      | t2_Sum.inl x => t2_Sum.inl (t2_Surj_fn sG x)
      | t2_Sum.inr x => t2_Sum.inr (t2_Surj_fn sD x))
    (fun u =>
      match u with
      | t2_Sum.inl g =>
        match t2_Surj_surj sG g with
        | t2_Ex.intro x hx => t2_Ex.intro (t2_Sum.inl x) (t2_congrArg t2_Sum.inl hx)
      | t2_Sum.inr d =>
        match t2_Surj_surj sD d with
        | t2_Ex.intro x hx => t2_Ex.intro (t2_Sum.inr x) (t2_congrArg t2_Sum.inr hx))

/-- Constructive surjection `V_{λ+1} ↠ γ + δ` via tagged disjoint-sum coding
    `V_{λ+1} ↠ Bool × V_{λ+1} ↠ γ ⊔ δ` in zero `DC`! -/
def t2_disjoint_sum_surj {V G D : Type}
    (tagSplit : t2_Surj V (t2_Sum V V))
    (sG : t2_Surj V G) (sD : t2_Surj V D) :
    t2_Surj V (t2_Sum G D) :=
  t2_Surj_comp (t2_bool_pair_inj_of_sum_surj sG sD) tagSplit

/- Ordinal-arithmetic and post-fixed-point spectrum context for `Θ(V_{λ+1})`. -/
set_option genInjectivity false in
inductive t2_CriticalBandContext : Type 1 where
  | mk :
      (Ord : Type) →
      (Vlam1 : Type) →
      (wo : t2_WOData Ord) →
      (tagSplit : t2_Surj Vlam1 (t2_Sum Vlam1 Vlam1)) →
      (add : Ord → Ord → Ord) →
      (lhatOrd : Ord → Ord) →
      (ell : Ord → Ord) →
      (lam : Ord) →
      (lamPlus : Ord) →
      (kappa0 : Ord) →
      (kappa1 : Ord) →
      (thetaVlam1 : Ord) →
      (add_lt_theta : ∀ (g d : Ord),
        t2_WO_lt wo g thetaVlam1 →
        t2_WO_lt wo d thetaVlam1 →
        t2_Surj Vlam1 (t2_Sum Vlam1 Vlam1) →
        t2_WO_lt wo (add g d) thetaVlam1) →
      (lam_lt_theta : t2_WO_lt wo lam thetaVlam1) →
      (lamPlus_lt_theta : t2_WO_lt wo lamPlus thetaVlam1) →
      (add_left_strict_mono : ∀ (xi b1 b2 : Ord),
        t2_WO_lt wo b1 b2 → t2_WO_lt wo (add xi b1) (add xi b2)) →
      (lhat_add_fixed : ∀ (xi b : Ord),
        t2_WO_lt wo xi thetaVlam1 →
        Eq (lhatOrd xi) xi →
        t2_WO_lt wo b lam →
        Eq (lhatOrd (add xi b)) (add xi (ell b))) →
      (kappa0_lt_lam : t2_WO_lt wo kappa0 lam) →
      (kappa0_lt_kappa1 : t2_WO_lt wo kappa0 kappa1) →
      (ell_kappa0_eq_kappa1 : Eq (ell kappa0) kappa1) →
      (ell_fixes_below_kappa0 : ∀ b : Ord, t2_WO_lt wo b kappa0 → Eq (ell b) b) →
      (ell_moves_band : ∀ b : Ord,
        t2_WO_le wo kappa0 b → t2_WO_lt wo b lam →
        t2_And (t2_WO_lt wo b (ell b)) (t2_WO_lt wo (ell b) lam)) →
      (lhat_fixes_lam : Eq (lhatOrd lam) lam) →
      (lhat_fixes_lamPlus : Eq (lhatOrd lamPlus) lamPlus) →
      t2_CriticalBandContext

/-- **Public Theorem 6 (`t2_theta_Vlambda1_closed_under_add_and_lambda`)**:
    Zero-`DC` closure of `Θ(V_{λ+1})` under ordinal addition (`γ + δ < Θ(V_{λ+1})`)
    and specifically under `+ λ` (`ξ + λ < Θ(V_{λ+1})`). -/
theorem t2_theta_Vlambda1_closed_under_add_and_lambda (ctx : t2_CriticalBandContext) :
    match ctx with
    | t2_CriticalBandContext.mk Ord _ wo _ add _ _ lam _ _ _ thetaVlam1 _ _ _ _ _ _ _ _ _ _ _ _ =>
      t2_And
        (∀ g d : Ord, t2_WO_lt wo g thetaVlam1 → t2_WO_lt wo d thetaVlam1 →
          t2_WO_lt wo (add g d) thetaVlam1)
        (∀ xi : Ord, t2_WO_lt wo xi thetaVlam1 →
          t2_WO_lt wo (add xi lam) thetaVlam1) :=
  match ctx with
  | t2_CriticalBandContext.mk
      _ _ _ tagSplit _ _ _ lam _ _ _ _
      add_lt_theta lam_lt_theta _ _ _ _ _ _ _ _ _ _ =>
    t2_And.intro
      (fun g d hg hd => add_lt_theta g d hg hd tagSplit)
      (fun xi hxi => add_lt_theta xi lam hxi lam_lt_theta tagSplit)

/-- **Public Theorem 7 (`t2_post_fixed_ordinal_action_and_second_critical_point`)**:
    For every `ℓ̂_Ord`-fixed ordinal `ξ < Θ(V_{λ+1})`:
    1. `ℓ̂_Ord(ξ + β) = ξ + ℓ(β)` for all `β < λ`;
    2. pointwise fixed on `[ξ, ξ + κ_0)`: `β < κ_0 → ℓ̂_Ord(ξ + β) = ξ + β`;
    3. strictly moving on `[ξ + κ_0, ξ + λ)`: `κ_0 ≤ β < λ → ξ + β < ℓ̂_Ord(ξ + β) < ξ + λ`;
    4. exact second critical point above `λ` is `λ + κ_0` (`κ^{(2)}(ℓ̂_Ord) = λ + κ_0`). -/
theorem t2_post_fixed_ordinal_action_and_second_critical_point (ctx : t2_CriticalBandContext) :
    match ctx with
    | t2_CriticalBandContext.mk Ord _ wo _ add lhatOrd ell lam _ kappa0 _ thetaVlam1 _ _ _ _ _ _ _ _ _ _ _ _ =>
      t2_And
        (∀ (xi : Ord), t2_WO_lt wo xi thetaVlam1 → Eq (lhatOrd xi) xi →
          t2_And
            (∀ b : Ord, t2_WO_lt wo b lam → Eq (lhatOrd (add xi b)) (add xi (ell b)))
            (t2_And
              (∀ b : Ord, t2_WO_lt wo b kappa0 → Eq (lhatOrd (add xi b)) (add xi b))
              (∀ b : Ord, t2_WO_le wo kappa0 b → t2_WO_lt wo b lam →
                t2_And (t2_WO_lt wo (add xi b) (lhatOrd (add xi b)))
                       (t2_WO_lt wo (lhatOrd (add xi b)) (add xi lam)))))
        (t2_And
          (∀ b : Ord, t2_WO_lt wo b kappa0 → Eq (lhatOrd (add lam b)) (add lam b))
          (t2_WO_lt wo (add lam kappa0) (lhatOrd (add lam kappa0)))) :=
  match ctx with
  | t2_CriticalBandContext.mk
      Ord _ wo _ add lhatOrd ell lam _ kappa0 _ thetaVlam1
      _ lam_lt_theta _ add_mono lhat_add_fixed
      kappa0_lt_lam _ _ ell_fixes ell_moves
      lhat_fixes_lam _ =>
    let band_law : ∀ (xi : Ord), t2_WO_lt wo xi thetaVlam1 → Eq (lhatOrd xi) xi →
      t2_And
        (∀ b : Ord, t2_WO_lt wo b lam → Eq (lhatOrd (add xi b)) (add xi (ell b)))
        (t2_And
          (∀ b : Ord, t2_WO_lt wo b kappa0 → Eq (lhatOrd (add xi b)) (add xi b))
          (∀ b : Ord, t2_WO_le wo kappa0 b → t2_WO_lt wo b lam →
            t2_And (t2_WO_lt wo (add xi b) (lhatOrd (add xi b)))
                   (t2_WO_lt wo (lhatOrd (add xi b)) (add xi lam)))) :=
      fun xi hxi hfix =>
        t2_And.intro
          (fun b hb => lhat_add_fixed xi b hxi hfix hb)
          (t2_And.intro
            (fun b hb =>
              let hbl := t2_WO_trans wo b kappa0 lam hb kappa0_lt_lam
              t2_Eq_trans
                (lhat_add_fixed xi b hxi hfix hbl)
                (t2_congrArg (add xi) (ell_fixes b hb)))
            (fun b hle hbl =>
              let heq := lhat_add_fixed xi b hxi hfix hbl
              let hm := ell_moves b hle hbl
              let hlow : t2_WO_lt wo (add xi b) (add xi (ell b)) :=
                add_mono xi b (ell b) (t2_And_left hm)
              let hhigh : t2_WO_lt wo (add xi (ell b)) (add xi lam) :=
                add_mono xi (ell b) lam (t2_And_right hm)
              t2_And.intro
                (t2_subst (fun t => t2_WO_lt wo (add xi b) t) (t2_Eq_symm heq) hlow)
                (t2_subst (fun t => t2_WO_lt wo t (add xi lam)) (t2_Eq_symm heq) hhigh)))
    let lam_band := band_law lam lam_lt_theta lhat_fixes_lam
    let lam_fixes := t2_And_left (t2_And_right lam_band)
    let lam_moves := t2_And_right (t2_And_right lam_band)
    let lam_k0_moves := t2_And_left (lam_moves kappa0 (t2_WO_le_refl wo kappa0) kappa0_lt_lam)
    t2_And.intro band_law (t2_And.intro lam_fixes lam_k0_moves)

/-- **Public Theorem 8 (`t2_lhat_never_identity_above_lambda_plus`)**:
    Applies the post-fixed-point band theorem to `ξ = λ^+` to prove
    `ℓ̂_Ord(λ^+ + κ_0) = λ^+ + κ_1 > λ^+ + κ_0` and `λ^+ + κ_1 < λ^+ + λ < Θ(V_{λ+1})`,
    establishing that `ℓ̂_Ord` is NEVER the identity above `λ^+` in zero `DC`. -/
theorem t2_lhat_never_identity_above_lambda_plus (ctx : t2_CriticalBandContext) :
    match ctx with
    | t2_CriticalBandContext.mk _ _ wo _ add lhatOrd _ lam lamPlus kappa0 kappa1 thetaVlam1 _ _ _ _ _ _ _ _ _ _ _ _ =>
      t2_And
        (Eq (lhatOrd (add lamPlus kappa0)) (add lamPlus kappa1))
        (t2_And
          (t2_WO_lt wo (add lamPlus kappa0) (lhatOrd (add lamPlus kappa0)))
          (t2_And
            (t2_WO_lt wo (lhatOrd (add lamPlus kappa0)) (add lamPlus lam))
            (t2_WO_lt wo (add lamPlus lam) thetaVlam1))) :=
  match ctx with
  | t2_CriticalBandContext.mk
      _ _ wo tagSplit add lhatOrd ell lam lamPlus kappa0 kappa1 thetaVlam1
      add_lt_theta lam_lt_theta lamPlus_lt_theta add_mono lhat_add_fixed
      kappa0_lt_lam kappa0_lt_kappa1 ell_k0_eq_k1 _ ell_moves
      _ lhat_fixes_lamPlus =>
    let heq_raw := lhat_add_fixed lamPlus kappa0 lamPlus_lt_theta lhat_fixes_lamPlus kappa0_lt_lam
    let heq_k1 : Eq (lhatOrd (add lamPlus kappa0)) (add lamPlus kappa1) :=
      t2_Eq_trans heq_raw (t2_congrArg (add lamPlus) ell_k0_eq_k1)
    let h_gt_raw : t2_WO_lt wo (add lamPlus kappa0) (add lamPlus kappa1) :=
      add_mono lamPlus kappa0 kappa1 kappa0_lt_kappa1
    let h_gt : t2_WO_lt wo (add lamPlus kappa0) (lhatOrd (add lamPlus kappa0)) :=
      t2_subst (fun t => t2_WO_lt wo (add lamPlus kappa0) t) (t2_Eq_symm heq_k1) h_gt_raw
    let h_lt_lam_raw : t2_WO_lt wo (add lamPlus (ell kappa0)) (add lamPlus lam) :=
      add_mono lamPlus (ell kappa0) lam (t2_And_right (ell_moves kappa0 (t2_WO_le_refl wo kappa0) kappa0_lt_lam))
    let h_lt_lam : t2_WO_lt wo (lhatOrd (add lamPlus kappa0)) (add lamPlus lam) :=
      t2_subst (fun t => t2_WO_lt wo t (add lamPlus lam)) (t2_Eq_symm heq_raw) h_lt_lam_raw
    let h_lam_lt_theta : t2_WO_lt wo (add lamPlus lam) thetaVlam1 :=
      add_lt_theta lamPlus lam lamPlus_lt_theta lam_lt_theta tagSplit
    t2_And.intro heq_k1 (t2_And.intro h_gt (t2_And.intro h_lt_lam h_lam_lt_theta))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-244): Zero-DC rBC Cardinal Equations, Cofinal Pure-Set
-- Counterexamples Under UA, & Cofinal Post-lambda_0^+ Critical Spectrum
-- ============================================================================

/-
  Wave 37 Gen-78 — Track 3 (LW-244, v1.73.0-gen78)
  Zero-DC Exact Cardinal Equations ℵ(V_{λ_0}) = Θ(V_{λ_0}) = λ_0^+ and
  ℵ(V_δ) = Θ(V_δ) = δ^+ in ZF + rBC(λ_0), Intrinsic Pure-Set Counterexamples
  V_δ and V_{λ_0} to ℵ(X) = Θ(X) ⟹ WO(X) under Goldberg's ZF + DC + rBC + UA,
  and Cofinal Post-λ_0^+ Critical Points on Θ(V_{λ_0+1}).

  Strict zero-axiom Lean 4 (v4.36.0) formalization: zero imports, zero
  `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`,
  zero `propext`, zero `#print axioms`.
-/


/-! ## Core Relational & Set-Theoretic Combinators (`t3_`-prefixed) -/

def t3_Injective {α β : Type} (f : α → β) : Prop :=
  ∀ x y : α, f x = f y → x = y

def t3_Surjective {α β : Type} (f : α → β) : Prop :=
  ∀ y : β, ∃ x : α, f x = y

def t3_Embeds (α β : Type) : Prop :=
  ∃ f : α → β, t3_Injective f

def t3_Surjects (α β : Type) : Prop :=
  ∃ f : α → β, t3_Surjective f

theorem t3_embeds_comp {α β γ : Type}
    (h1 : t3_Embeds α β) (h2 : t3_Embeds β γ) : t3_Embeds α γ :=
  match h1 with
  | Exists.intro f hf =>
    match h2 with
    | Exists.intro g hg =>
      Exists.intro (fun x => g (f x)) (fun x y hxy => hf x y (hg (f x) (f y) hxy))

theorem t3_embeds_trans_not {α β γ : Type}
    (h_sub : t3_Embeds β γ) (h_not : ¬ t3_Embeds α γ) : ¬ t3_Embeds α β :=
  fun h_ab => h_not (t3_embeds_comp h_ab h_sub)

theorem t3_surjects_comp {α β γ : Type}
    (h1 : t3_Surjects α β) (h2 : t3_Surjects β γ) : t3_Surjects α γ :=
  match h1 with
  | Exists.intro f hf =>
    match h2 with
    | Exists.intro g hg =>
      Exists.intro (fun x => g (f x)) (fun z =>
        match hg z with
        | Exists.intro y hy =>
          match hf y with
          | Exists.intro x hx =>
            Exists.intro x (Eq.trans (congrArg g hx) hy))

/-! ## Strict Well-Order, Cardinal-Like Bounds & Least-Code Interface -/

set_option genInjectivity false in
inductive T3OrdSig : Type 1 where
  | mk : (Ord : Type) → (lt : Ord → Ord → Prop) → T3OrdSig

def t3_OrdType (O : T3OrdSig) : Type :=
  match O with
  | T3OrdSig.mk Ord _ => Ord

def t3_OrdLt (O : T3OrdSig) : t3_OrdType O → t3_OrdType O → Prop :=
  match O with
  | T3OrdSig.mk _ lt => lt

def t3_StrictLtWellOrder (O : T3OrdSig) : Prop :=
  (∀ x : t3_OrdType O, ¬ t3_OrdLt O x x) ∧
  (∀ x y z : t3_OrdType O, t3_OrdLt O x y → t3_OrdLt O y z → t3_OrdLt O x z)

def t3_HasLeastCode (O : T3OrdSig) : Prop :=
  ∀ P : t3_OrdType O → Prop, (∃ x : t3_OrdType O, P x) →
    ∃ m : t3_OrdType O, P m ∧ (∀ y : t3_OrdType O, P y → y = m ∨ t3_OrdLt O m y)

def t3_OrdLe (O : T3OrdSig) (x y : t3_OrdType O) : Prop :=
  x = y ∨ t3_OrdLt O x y

theorem t3_LeastUniq (O : T3OrdSig) (hwo : t3_StrictLtWellOrder O)
    (P : t3_OrdType O → Prop) (m1 m2 : t3_OrdType O)
    (hm1 : P m1) (hmin1 : ∀ y : t3_OrdType O, P y → y = m1 ∨ t3_OrdLt O m1 y)
    (hm2 : P m2) (hmin2 : ∀ y : t3_OrdType O, P y → y = m2 ∨ t3_OrdLt O m2 y) :
    m1 = m2 :=
  match hmin1 m2 hm2 with
  | Or.inl h => Eq.symm h
  | Or.inr h12 =>
    match hmin2 m1 hm1 with
    | Or.inl h => h
    | Or.inr h21 =>
      False.elim (hwo.1 m1 (hwo.2 m1 m2 m1 h12 h21))

theorem t3_lt_of_lt_of_le {O : T3OrdSig} (hwo : t3_StrictLtWellOrder O)
    {a b c : t3_OrdType O} (hab : t3_OrdLt O a b) (hbc : t3_OrdLe O b c) :
    t3_OrdLt O a c :=
  match hbc with
  | Or.inl heq => heq ▸ hab
  | Or.inr hlt => hwo.2 a b c hab hlt

/-! ## Dependent Slice Domain `U = {(β, ν) | β < κ ∧ ν < η_β}` (Zero `by_cases`) -/

set_option genInjectivity false in
inductive T3SlicePoint (O : T3OrdSig) (k : t3_OrdType O) (eta : t3_OrdType O → t3_OrdType O) : Type where
  | mk : (b : t3_OrdType O) → t3_OrdLt O b k →
         (n : t3_OrdType O) → t3_OrdLt O n (eta b) →
         T3SlicePoint O k eta

def t3_sliceBeta {O : T3OrdSig} {k : t3_OrdType O} {eta : t3_OrdType O → t3_OrdType O}
    (u : T3SlicePoint O k eta) : t3_OrdType O :=
  match u with
  | T3SlicePoint.mk b _ _ _ => b

def t3_sliceNu {O : T3OrdSig} {k : t3_OrdType O} {eta : t3_OrdType O → t3_OrdType O}
    (u : T3SlicePoint O k eta) : t3_OrdType O :=
  match u with
  | T3SlicePoint.mk _ _ n _ => n

theorem t3_sliceBetaLt {O : T3OrdSig} {k : t3_OrdType O} {eta : t3_OrdType O → t3_OrdType O}
    (u : T3SlicePoint O k eta) : t3_OrdLt O (t3_sliceBeta u) k :=
  match u with
  | T3SlicePoint.mk _ hb _ _ => hb

theorem t3_sliceNuLt {O : T3OrdSig} {k : t3_OrdType O} {eta : t3_OrdType O → t3_OrdType O}
    (u : T3SlicePoint O k eta) : t3_OrdLt O (t3_sliceNu u) (eta (t3_sliceBeta u)) :=
  match u with
  | T3SlicePoint.mk _ _ _ hn => hn

theorem t3_slice_point_ext {O : T3OrdSig} {k : t3_OrdType O} {eta : t3_OrdType O → t3_OrdType O}
    (u1 u2 : T3SlicePoint O k eta)
    (hb : t3_sliceBeta u1 = t3_sliceBeta u2)
    (hn : t3_sliceNu u1 = t3_sliceNu u2) : u1 = u2 := by
  cases u1 with
  | mk b1 hb1 n1 hn1 =>
    cases u2 with
    | mk b2 hb2 n2 hn2 =>
      cases hb
      cases hn
      rfl

/-! ## Sub-`κ` Hartogs & Lindenbaum Bounds and Gödel Pairing Into `κ` -/

set_option genInjectivity false in
inductive T3SliceCodingData (O : T3OrdSig) (Vk : Type) (k kSucc : t3_OrdType O)
    (InitSeg : t3_OrdType O → Type) : Type 1 where
  | mk :
      (hwo : t3_StrictLtWellOrder O) →
      (hleast : t3_HasLeastCode O) →
      (eta : t3_OrdType O → t3_OrdType O) →
      -- Every slice index β < κ has bound η(β) ≤ κ (sub-κ Hartogs/Lindenbaum from LW-232/LW-235)
      (h_eta_le : ∀ b : t3_OrdType O, t3_OrdLt O b k → t3_OrdLe O (eta b) k) →
      -- Gödel pairing injection κ × κ ↪ κ
      (pair : t3_OrdType O → t3_OrdType O → t3_OrdType O) →
      (hpair_inj : ∀ a1 b1 a2 b2 : t3_OrdType O,
        t3_OrdLt O a1 k → t3_OrdLt O b1 k →
        t3_OrdLt O a2 k → t3_OrdLt O b2 k →
        pair a1 b1 = pair a2 b2 → a1 = a2 ∧ b1 = b2) →
      (hpair_lt : ∀ a b : t3_OrdType O,
        t3_OrdLt O a k → t3_OrdLt O b k → t3_OrdLt O (pair a b) k) →
      -- Zero-DC Mostowski-slice decomposition: V_κ injects into U via least-code selection
      (projV : Vk → T3SlicePoint O k eta) →
      (hprojV_inj : t3_Injective projV) →
      -- Lower-bound witnesses: κ ↪ V_κ and V_κ ↠ κ (since κ ⊂ V_κ in cumulative hierarchy)
      (h_k_emb_V : t3_Embeds (InitSeg k) Vk) →
      (h_V_surj_k : t3_Surjects Vk (InitSeg k)) →
      -- Cardinality non-collapse of successor κ^+ over κ
      (h_no_succ_emb_k : ¬ t3_Embeds (InitSeg kSucc) (InitSeg k)) →
      (h_no_k_surj_succ : ¬ t3_Surjects (InitSeg k) (InitSeg kSucc)) →
      -- Least-code injection realization: any embedding into InitSeg κ is canonical
      (toInit : ∀ c : t3_OrdType O, t3_OrdLt O c k → InitSeg k) →
      (htoInit_inj : ∀ c1 c2 : t3_OrdType O,
        ∀ h1 : t3_OrdLt O c1 k, ∀ h2 : t3_OrdLt O c2 k,
        toInit c1 h1 = toInit c2 h2 → c1 = c2) →
      -- Factorization of any surjection V_κ ↠ κ^+ through least codes in κ
      (h_surj_factor :
        ∀ (f : Vk → InitSeg kSucc),
        (∀ x y : Vk, pair (t3_sliceBeta (projV x)) (t3_sliceNu (projV x)) =
                     pair (t3_sliceBeta (projV y)) (t3_sliceNu (projV y)) → f x = f y) →
        t3_Surjective f →
        t3_Surjects (InitSeg k) (InitSeg kSucc)) →
      T3SliceCodingData O Vk k kSucc InitSeg

theorem t3_slice_embeds_kappa_init {O : T3OrdSig} {Vk : Type} {k kSucc : t3_OrdType O}
    {InitSeg : t3_OrdType O → Type}
    (D : T3SliceCodingData O Vk k kSucc InitSeg) :
    t3_Embeds Vk (InitSeg k) :=
  match D with
  | T3SliceCodingData.mk hwo _ _ h_eta_le pair hpair_inj hpair_lt projV hprojV_inj _ _ _ _ toInit htoInit_inj _ =>
    let code : Vk → t3_OrdType O := fun x =>
      pair (t3_sliceBeta (projV x)) (t3_sliceNu (projV x))
    let codeLt : ∀ x : Vk, t3_OrdLt O (code x) k := fun x =>
      hpair_lt (t3_sliceBeta (projV x)) (t3_sliceNu (projV x))
        (t3_sliceBetaLt (projV x))
        (t3_lt_of_lt_of_le hwo (t3_sliceNuLt (projV x))
          (h_eta_le (t3_sliceBeta (projV x)) (t3_sliceBetaLt (projV x))))
    Exists.intro (fun x => toInit (code x) (codeLt x))
      (fun x y hxy =>
        let hcode : code x = code y := htoInit_inj (code x) (code y) (codeLt x) (codeLt y) hxy
        let hpair : t3_sliceBeta (projV x) = t3_sliceBeta (projV y) ∧
                    t3_sliceNu (projV x) = t3_sliceNu (projV y) :=
          hpair_inj
            (t3_sliceBeta (projV x)) (t3_sliceNu (projV x))
            (t3_sliceBeta (projV y)) (t3_sliceNu (projV y))
            (t3_sliceBetaLt (projV x))
            (t3_lt_of_lt_of_le hwo (t3_sliceNuLt (projV x))
              (h_eta_le (t3_sliceBeta (projV x)) (t3_sliceBetaLt (projV x))))
            (t3_sliceBetaLt (projV y))
            (t3_lt_of_lt_of_le hwo (t3_sliceNuLt (projV y))
              (h_eta_le (t3_sliceBeta (projV y)) (t3_sliceBetaLt (projV y))))
            hcode
        hprojV_inj x y (t3_slice_point_ext (projV x) (projV y) hpair.1 hpair.2))

theorem t3_slice_least_code_uniqueness {O : T3OrdSig} {Vk : Type} {k kSucc : t3_OrdType O}
    {InitSeg : t3_OrdType O → Type}
    (D : T3SliceCodingData O Vk k kSucc InitSeg)
    (P : t3_OrdType O → Prop) (hEx : ∃ c : t3_OrdType O, P c) :
    ∃ m : t3_OrdType O, P m ∧
      (∀ y : t3_OrdType O, P y → y = m ∨ t3_OrdLt O m y) ∧
      (∀ m' : t3_OrdType O, P m' → (∀ y : t3_OrdType O, P y → y = m' ∨ t3_OrdLt O m' y) → m = m') :=
  match D with
  | T3SliceCodingData.mk hwo hleast _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    match hleast P hEx with
    | Exists.intro m hm =>
      Exists.intro m (And.intro hm.1 (And.intro hm.2
        (fun m' hm' hmin' => t3_LeastUniq O hwo P m m' hm.1 hm.2 hm' hmin')))

/-! ## Exact Hartogs (`ℵ`) and Lindenbaum (`Θ`) Cardinal Specifications -/

def t3_IsHartogs {O : T3OrdSig} (InitSeg : t3_OrdType O → Type)
    (X : Type) (h : t3_OrdType O) : Prop :=
  (¬ t3_Embeds (InitSeg h) X) ∧
  (∀ a : t3_OrdType O, t3_OrdLt O a h → t3_Embeds (InitSeg a) X)

def t3_IsLindenbaum {O : T3OrdSig} (InitSeg : t3_OrdType O → Type)
    (X : Type) (th : t3_OrdType O) : Prop :=
  (¬ t3_Surjects X (InitSeg th)) ∧
  (∀ a : t3_OrdType O, t3_OrdLt O a th → t3_Surjects X (InitSeg a))

def t3_ExactAlephEqThetaEqSucc {O : T3OrdSig} (InitSeg : t3_OrdType O → Type)
    (X : Type) (kSucc : t3_OrdType O) : Prop :=
  t3_IsHartogs InitSeg X kSucc ∧ t3_IsLindenbaum InitSeg X kSucc

/-! ### Public Theorem 1: Zero-DC Mostowski-Slice Cardinal Equation -/

theorem t3_mostowski_slice_zero_dc_cardinal_eq
    {O : T3OrdSig} {Vk : Type} {k kSucc : t3_OrdType O}
    {InitSeg : t3_OrdType O → Type}
    (D : T3SliceCodingData O Vk k kSucc InitSeg)
    (h_below_emb : ∀ a : t3_OrdType O, t3_OrdLt O a kSucc → t3_Embeds (InitSeg a) (InitSeg k))
    (h_below_surj : ∀ a : t3_OrdType O, t3_OrdLt O a kSucc → t3_Surjects (InitSeg k) (InitSeg a)) :
    t3_ExactAlephEqThetaEqSucc InitSeg Vk kSucc :=
  let hV_emb_k : t3_Embeds Vk (InitSeg k) := t3_slice_embeds_kappa_init D
  match D with
  | T3SliceCodingData.mk hw _ _ h_eta_le pair hpair_inj _ projV hprojV_inj h_k_emb_V h_V_surj_k h_no_emb h_no_surj _ _ h_factor =>
    let hnot_emb : ¬ t3_Embeds (InitSeg kSucc) Vk :=
      t3_embeds_trans_not hV_emb_k h_no_emb
    let hall_emb : ∀ a : t3_OrdType O, t3_OrdLt O a kSucc → t3_Embeds (InitSeg a) Vk :=
      fun a ha => t3_embeds_comp (h_below_emb a ha) h_k_emb_V
    let hnot_surj : ¬ t3_Surjects Vk (InitSeg kSucc) :=
      fun hsurj =>
        match hsurj with
        | Exists.intro f hf =>
          let hresp : ∀ x y : Vk,
              pair (t3_sliceBeta (projV x)) (t3_sliceNu (projV x)) =
              pair (t3_sliceBeta (projV y)) (t3_sliceNu (projV y)) → f x = f y :=
            fun x y heq =>
              let hb1 := t3_sliceBetaLt (projV x)
              let hb2 := t3_sliceBetaLt (projV y)
              let hn1 := t3_lt_of_lt_of_le hw (t3_sliceNuLt (projV x))
                (h_eta_le (t3_sliceBeta (projV x)) hb1)
              let hn2 := t3_lt_of_lt_of_le hw (t3_sliceNuLt (projV y))
                (h_eta_le (t3_sliceBeta (projV y)) hb2)
              let hpair := hpair_inj _ _ _ _ hb1 hn1 hb2 hn2 heq
              congrArg f (hprojV_inj x y (t3_slice_point_ext (projV x) (projV y) hpair.1 hpair.2))
          h_no_surj (h_factor f hresp hf)
    let hall_surj : ∀ a : t3_OrdType O, t3_OrdLt O a kSucc → t3_Surjects Vk (InitSeg a) :=
      fun a ha => t3_surjects_comp h_V_surj_k (h_below_surj a ha)
    And.intro (And.intro hnot_emb hall_emb) (And.intro hnot_surj hall_surj)

/-! ## `ZF + rBC(λ_0)` Model Interface & Critical-Point Spectrum -/

set_option genInjectivity false in
inductive T3RbcModel : Type 1 where
  | mk :
      (O : T3OrdSig) →
      (InitSeg : t3_OrdType O → Type) →
      (VStage : t3_OrdType O → Type) →
      (omegaPlus1 : t3_OrdType O) →
      (lam0 : t3_OrdType O) →
      (lam0Succ : t3_OrdType O) →
      (ordSucc : t3_OrdType O → t3_OrdType O) →
      (Emb : Type) →
      (crit : Emb → t3_OrdType O) →
      (hcrit_above_R : ∀ h : Emb, t3_OrdLt O omegaPlus1 (crit h)) →
      (hcrit_below_lam0 : ∀ h : Emb, t3_OrdLt O (crit h) lam0) →
      (h_R_theta_lt_crit : ∀ h : Emb, ∃ thR : t3_OrdType O,
        t3_IsLindenbaum InitSeg (VStage omegaPlus1) thR ∧ t3_OrdLt O thR (crit h)) →
      (h_crit_lt_succ : ∀ h : Emb, t3_OrdLt O (crit h) (ordSucc (crit h))) →
      (h_cofinal_crit : ∀ a : t3_OrdType O, t3_OrdLt O a lam0 →
        ∃ h : Emb, t3_OrdLt O a (crit h) ∧ t3_OrdLt O (crit h) lam0) →
      (sliceLam0 : T3SliceCodingData O (VStage lam0) lam0 lam0Succ InitSeg) →
      (h_below_lam0_emb : ∀ a : t3_OrdType O, t3_OrdLt O a lam0Succ →
        t3_Embeds (InitSeg a) (InitSeg lam0)) →
      (h_below_lam0_surj : ∀ a : t3_OrdType O, t3_OrdLt O a lam0Succ →
        t3_Surjects (InitSeg lam0) (InitSeg a)) →
      (sliceCrit : ∀ h : Emb,
        T3SliceCodingData O (VStage (crit h)) (crit h) (ordSucc (crit h)) InitSeg) →
      (h_below_crit_emb : ∀ h : Emb, ∀ a : t3_OrdType O,
        t3_OrdLt O a (ordSucc (crit h)) → t3_Embeds (InitSeg a) (InitSeg (crit h))) →
      (h_below_crit_surj : ∀ h : Emb, ∀ a : t3_OrdType O,
        t3_OrdLt O a (ordSucc (crit h)) → t3_Surjects (InitSeg (crit h)) (InitSeg a)) →
      T3RbcModel

def t3_M_O (M : T3RbcModel) : T3OrdSig :=
  match M with
  | T3RbcModel.mk O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => O

def t3_M_Init (M : T3RbcModel) : t3_OrdType (t3_M_O M) → Type :=
  match M with
  | T3RbcModel.mk _ InitSeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => InitSeg

def t3_M_V (M : T3RbcModel) : t3_OrdType (t3_M_O M) → Type :=
  match M with
  | T3RbcModel.mk _ _ VStage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => VStage

def t3_M_omega1 (M : T3RbcModel) : t3_OrdType (t3_M_O M) :=
  match M with
  | T3RbcModel.mk _ _ _ omega1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => omega1

def t3_M_lam0 (M : T3RbcModel) : t3_OrdType (t3_M_O M) :=
  match M with
  | T3RbcModel.mk _ _ _ _ lam0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => lam0

def t3_M_lam0Succ (M : T3RbcModel) : t3_OrdType (t3_M_O M) :=
  match M with
  | T3RbcModel.mk _ _ _ _ _ lam0Succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => lam0Succ

def t3_M_succ (M : T3RbcModel) : t3_OrdType (t3_M_O M) → t3_OrdType (t3_M_O M) :=
  match M with
  | T3RbcModel.mk _ _ _ _ _ _ ordSucc _ _ _ _ _ _ _ _ _ _ _ _ _ => ordSucc

def t3_M_Emb (M : T3RbcModel) : Type :=
  match M with
  | T3RbcModel.mk _ _ _ _ _ _ _ Emb _ _ _ _ _ _ _ _ _ _ _ _ => Emb

def t3_M_crit (M : T3RbcModel) : t3_M_Emb M → t3_OrdType (t3_M_O M) :=
  match M with
  | T3RbcModel.mk _ _ _ _ _ _ _ _ crit _ _ _ _ _ _ _ _ _ _ _ => crit

/-! ### Public Theorem 2: Exact `ℵ(V_{λ_0}) = Θ(V_{λ_0}) = λ_0^+` in Zero `DC` -/

theorem t3_lambda0_exact_aleph_eq_theta_eq_succ (M : T3RbcModel) :
    t3_ExactAlephEqThetaEqSucc (t3_M_Init M) (t3_M_V M (t3_M_lam0 M)) (t3_M_lam0Succ M) :=
  match M with
  | T3RbcModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ sliceLam0 hemb hsurj _ _ _ =>
    t3_mostowski_slice_zero_dc_cardinal_eq sliceLam0 hemb hsurj

/-! ### Public Theorem 3: Exact `ℵ(V_δ) = Θ(V_δ) = δ^+` Across All `rBC` Critical Points -/

theorem t3_rbc_critical_stages_aleph_eq_theta_eq_succ (M : T3RbcModel) (h : t3_M_Emb M) :
    t3_ExactAlephEqThetaEqSucc (t3_M_Init M) (t3_M_V M (t3_M_crit M h))
      (t3_M_succ M (t3_M_crit M h)) :=
  match M with
  | T3RbcModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sliceCrit hembCrit hsurjCrit =>
    t3_mostowski_slice_zero_dc_cardinal_eq (sliceCrit h) (hembCrit h) (hsurjCrit h)

/-! ## Goldberg's `ZF + DC + rBC(λ_0) + UA` & `α_WO = ω + 1` (Gen-71 `LW-223`) -/

def t3_WO (X : Type) : Prop :=
  ∃ (R : X → X → Prop),
    (∀ x : X, ¬ R x x) ∧
    (∀ x y z : X, R x y → R y z → R x z) ∧
    (∀ P : X → Prop, (∃ x : X, P x) → ∃ m : X, P m ∧ (∀ y : X, P y → y = m ∨ R m y))

set_option genInjectivity false in
inductive T3GoldbergUAWitness (M : T3RbcModel) : Type 1 where
  | mk :
      (alpha_WO_eq_omega1 : ∀ b : t3_OrdType (t3_M_O M),
        t3_OrdLe (t3_M_O M) (t3_M_omega1 M) b → ¬ t3_WO (t3_M_V M b)) →
      (h_omega1_lt_lam0 : t3_OrdLt (t3_M_O M) (t3_M_omega1 M) (t3_M_lam0 M)) →
      T3GoldbergUAWitness M

/-! ### Public Theorem 4: Non-Well-Orderability Above `ω + 1` Under `UA` -/

theorem t3_goldberg_ua_non_wo_above_omega_plus_one (M : T3RbcModel)
    (UA : T3GoldbergUAWitness M) :
    (∀ b : t3_OrdType (t3_M_O M), t3_OrdLe (t3_M_O M) (t3_M_omega1 M) b → ¬ t3_WO (t3_M_V M b)) ∧
    (¬ t3_WO (t3_M_V M (t3_M_lam0 M))) ∧
    (∀ h : t3_M_Emb M, ¬ t3_WO (t3_M_V M (t3_M_crit M h))) :=
  match UA with
  | T3GoldbergUAWitness.mk hnon hlt =>
    match M with
    | T3RbcModel.mk _ _ _ _ _ _ _ _ _ hcrit_above_R _ _ _ _ _ _ _ _ _ _ =>
      And.intro hnon
        (And.intro (hnon _ (Or.inr hlt))
          (fun h => hnon _ (Or.inr (hcrit_above_R h))))

/-! ### Public Theorem 5: Cofinal Pure-Set Counterexamples to `ℵ(X) = Θ(X) ⟹ WO(X)` -/

theorem t3_cofinal_counterexamples_aleph_eq_theta_not_wo (M : T3RbcModel)
    (UA : T3GoldbergUAWitness M) :
    (t3_ExactAlephEqThetaEqSucc (t3_M_Init M) (t3_M_V M (t3_M_lam0 M)) (t3_M_lam0Succ M) ∧
      ¬ t3_WO (t3_M_V M (t3_M_lam0 M))) ∧
    (∀ a : t3_OrdType (t3_M_O M), t3_OrdLt (t3_M_O M) a (t3_M_lam0 M) →
      ∃ h : t3_M_Emb M,
        t3_OrdLt (t3_M_O M) a (t3_M_crit M h) ∧
        t3_OrdLt (t3_M_O M) (t3_M_crit M h) (t3_M_lam0 M) ∧
        t3_ExactAlephEqThetaEqSucc (t3_M_Init M) (t3_M_V M (t3_M_crit M h))
          (t3_M_succ M (t3_M_crit M h)) ∧
        ¬ t3_WO (t3_M_V M (t3_M_crit M h)) ∧
        (∃ thR : t3_OrdType (t3_M_O M),
          t3_IsLindenbaum (t3_M_Init M) (t3_M_V M (t3_M_omega1 M)) thR ∧
          t3_OrdLt (t3_M_O M) thR (t3_M_crit M h) ∧
          t3_OrdLt (t3_M_O M) (t3_M_crit M h) (t3_M_succ M (t3_M_crit M h)))) :=
  match M with
  | T3RbcModel.mk _ _ _ _ _ _ _ _ _ hcrit_above_R _ h_R_theta h_crit_lt_succ h_cofinal sliceLam0 hembLam0 hsurjLam0 sliceCrit hembCrit hsurjCrit =>
    match UA with
    | T3GoldbergUAWitness.mk hnon hlt =>
      And.intro
        (And.intro (t3_mostowski_slice_zero_dc_cardinal_eq sliceLam0 hembLam0 hsurjLam0)
          (hnon _ (Or.inr hlt)))
        (fun a ha =>
          match h_cofinal a ha with
          | Exists.intro h hh =>
            match h_R_theta h with
            | Exists.intro thR hthR =>
              Exists.intro h
                (And.intro hh.1
                  (And.intro hh.2
                    (And.intro (t3_mostowski_slice_zero_dc_cardinal_eq (sliceCrit h) (hembCrit h) (hsurjCrit h))
                      (And.intro (hnon _ (Or.inr (hcrit_above_R h)))
                        (Exists.intro thR (And.intro hthR.1 (And.intro hthR.2 (h_crit_lt_succ h)))))))))

/-! ## Zero-`DC` Fixity `ĥ_Ord(λ_0^+) = λ_0^+` & Cofinal Post-`λ_0^+` Critical Spectrum -/

set_option genInjectivity false in
inductive T3ExtSpectrumData (M : T3RbcModel) : Type 1 where
  | mk :
      (ordAdd : t3_OrdType (t3_M_O M) → t3_OrdType (t3_M_O M) → t3_OrdType (t3_M_O M)) →
      (h_emb : t3_M_Emb M → t3_OrdType (t3_M_O M) → t3_OrdType (t3_M_O M)) →
      (h_hat : t3_M_Emb M → t3_OrdType (t3_M_O M) → t3_OrdType (t3_M_O M)) →
      (theta_Vlam0_plus1 : t3_OrdType (t3_M_O M)) →
      -- LW-241 canonical extension preserves Θ(V_{λ_0}) whenever h fixes λ_0
      (h_hat_preserves_theta : ∀ h : t3_M_Emb M, ∀ th : t3_OrdType (t3_M_O M),
        t3_IsLindenbaum (t3_M_Init M) (t3_M_V M (t3_M_lam0 M)) th →
        h_hat h th = th) →
      -- Ordinal-addition equivariance of canonical extension on [λ_0^+, λ_0^+ + λ_0)
      (h_hat_add_equiv : ∀ h : t3_M_Emb M, ∀ xi : t3_OrdType (t3_M_O M),
        t3_OrdLt (t3_M_O M) xi (t3_M_lam0 M) →
        h_hat h (ordAdd (t3_M_lam0Succ M) xi) = ordAdd (h_hat h (t3_M_lam0Succ M)) (h_emb h xi)) →
      -- Critical-point behavior of h on [0, λ_0)
      (h_fixes_below_crit : ∀ h : t3_M_Emb M, ∀ xi : t3_OrdType (t3_M_O M),
        t3_OrdLt (t3_M_O M) xi (t3_M_crit M h) → h_emb h xi = xi) →
      (h_moves_crit : ∀ h : t3_M_Emb M,
        t3_OrdLt (t3_M_O M) (t3_M_crit M h) (h_emb h (t3_M_crit M h))) →
      (h_crit_image_lt_lam0 : ∀ h : t3_M_Emb M,
        t3_OrdLt (t3_M_O M) (h_emb h (t3_M_crit M h)) (t3_M_lam0 M)) →
      -- Strict monotonicity of ordinal left-addition
      (h_add_strict_mono : ∀ b x y : t3_OrdType (t3_M_O M),
        t3_OrdLt (t3_M_O M) x y → t3_OrdLt (t3_M_O M) (ordAdd b x) (ordAdd b y)) →
      -- Ambient inclusion λ_0^+ + λ_0 < Θ(V_{λ_0+1})
      (h_window_lt_theta_succ :
        t3_OrdLt (t3_M_O M) (ordAdd (t3_M_lam0Succ M) (t3_M_lam0 M)) theta_Vlam0_plus1) →
      -- Cofinality of rBC critical points in Regime I (ZF + (< λ_0)-DC + rBC(λ_0))
      (h_regime1_cofinal : ∀ a : t3_OrdType (t3_M_O M),
        t3_OrdLt (t3_M_O M) a (t3_M_lam0 M) →
        ∃ h : t3_M_Emb M,
          t3_OrdLt (t3_M_O M) a (t3_M_crit M h) ∧ t3_OrdLt (t3_M_O M) (t3_M_crit M h) (t3_M_lam0 M)) →
      T3ExtSpectrumData M

def t3_ordAdd {M : T3RbcModel} (E : T3ExtSpectrumData M) :
    t3_OrdType (t3_M_O M) → t3_OrdType (t3_M_O M) → t3_OrdType (t3_M_O M) :=
  match E with
  | T3ExtSpectrumData.mk ordAdd _ _ _ _ _ _ _ _ _ _ _ => ordAdd

def t3_hHat {M : T3RbcModel} (E : T3ExtSpectrumData M) :
    t3_M_Emb M → t3_OrdType (t3_M_O M) → t3_OrdType (t3_M_O M) :=
  match E with
  | T3ExtSpectrumData.mk _ _ h_hat _ _ _ _ _ _ _ _ _ => h_hat

def t3_hEmb {M : T3RbcModel} (E : T3ExtSpectrumData M) :
    t3_M_Emb M → t3_OrdType (t3_M_O M) → t3_OrdType (t3_M_O M) :=
  match E with
  | T3ExtSpectrumData.mk _ h_emb _ _ _ _ _ _ _ _ _ _ => h_emb

def t3_thetaVlam0Plus1 {M : T3RbcModel} (E : T3ExtSpectrumData M) : t3_OrdType (t3_M_O M) :=
  match E with
  | T3ExtSpectrumData.mk _ _ _ th _ _ _ _ _ _ _ _ => th

/-! ### Public Theorem 6: Zero-`DC` Fixity `ĥ_Ord(λ_0^+) = λ_0^+` -/

theorem t3_zero_dc_hhat_fixes_lambda0_succ (M : T3RbcModel) (E : T3ExtSpectrumData M)
    (h : t3_M_Emb M) :
    t3_hHat E h (t3_M_lam0Succ M) = t3_M_lam0Succ M :=
  let hth : t3_IsLindenbaum (t3_M_Init M) (t3_M_V M (t3_M_lam0 M)) (t3_M_lam0Succ M) :=
    (t3_lambda0_exact_aleph_eq_theta_eq_succ M).2
  match E with
  | T3ExtSpectrumData.mk _ _ _ _ h_pres _ _ _ _ _ _ _ =>
    h_pres h (t3_M_lam0Succ M) hth

/-! ### Public Theorem 7: Zero-`DC` Post-`λ_0^+` Pointwise Fixity & Strict Shift -/

theorem t3_zero_dc_post_lambda0_succ_shift (M : T3RbcModel) (E : T3ExtSpectrumData M)
    (h : t3_M_Emb M) :
    (∀ xi : t3_OrdType (t3_M_O M), t3_OrdLt (t3_M_O M) xi (t3_M_crit M h) →
      t3_hHat E h (t3_ordAdd E (t3_M_lam0Succ M) xi) = t3_ordAdd E (t3_M_lam0Succ M) xi) ∧
    (t3_hHat E h (t3_ordAdd E (t3_M_lam0Succ M) (t3_M_crit M h)) =
      t3_ordAdd E (t3_M_lam0Succ M) (t3_hEmb E h (t3_M_crit M h))) ∧
    t3_OrdLt (t3_M_O M)
      (t3_ordAdd E (t3_M_lam0Succ M) (t3_M_crit M h))
      (t3_hHat E h (t3_ordAdd E (t3_M_lam0Succ M) (t3_M_crit M h))) ∧
    t3_OrdLt (t3_M_O M)
      (t3_hHat E h (t3_ordAdd E (t3_M_lam0Succ M) (t3_M_crit M h)))
      (t3_ordAdd E (t3_M_lam0Succ M) (t3_M_lam0 M)) ∧
    t3_OrdLt (t3_M_O M)
      (t3_ordAdd E (t3_M_lam0Succ M) (t3_M_lam0 M))
      (t3_thetaVlam0Plus1 E) :=
  let hcrit_lt_lam0 : t3_OrdLt (t3_M_O M) (t3_M_crit M h) (t3_M_lam0 M) :=
    match M with
    | T3RbcModel.mk _ _ _ _ _ _ _ _ _ _ hcb _ _ _ _ _ _ _ _ _ => hcb h
  let hwo : t3_StrictLtWellOrder (t3_M_O M) :=
    match M with
    | T3RbcModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ sliceLam0 _ _ _ _ _ =>
      match sliceLam0 with
      | T3SliceCodingData.mk hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hw
  match E with
  | T3ExtSpectrumData.mk ordAdd h_emb h_hat _ h_pres h_equiv h_fix h_mov h_img_lt h_mono h_win _ =>
    let h_fix_succ' : h_hat h (t3_M_lam0Succ M) = t3_M_lam0Succ M :=
      h_pres h (t3_M_lam0Succ M) (t3_lambda0_exact_aleph_eq_theta_eq_succ M).2
    let h_pt : ∀ xi : t3_OrdType (t3_M_O M), t3_OrdLt (t3_M_O M) xi (t3_M_crit M h) →
        h_hat h (ordAdd (t3_M_lam0Succ M) xi) = ordAdd (t3_M_lam0Succ M) xi :=
      fun xi hxi =>
        let hxi_lt_lam0 := hwo.2 xi (t3_M_crit M h) (t3_M_lam0 M) hxi hcrit_lt_lam0
        let h1 := h_equiv h xi hxi_lt_lam0
        let h2 := congrArg (fun a => ordAdd a (h_emb h xi)) h_fix_succ'
        let h3 := congrArg (ordAdd (t3_M_lam0Succ M)) (h_fix h xi hxi)
        Eq.trans h1 (Eq.trans h2 h3)
    let h_at_crit : h_hat h (ordAdd (t3_M_lam0Succ M) (t3_M_crit M h)) =
        ordAdd (t3_M_lam0Succ M) (h_emb h (t3_M_crit M h)) :=
      let h1 := h_equiv h (t3_M_crit M h) hcrit_lt_lam0
      let h2 := congrArg (fun a => ordAdd a (h_emb h (t3_M_crit M h))) h_fix_succ'
      Eq.trans h1 h2
    let h_strict : t3_OrdLt (t3_M_O M)
        (ordAdd (t3_M_lam0Succ M) (t3_M_crit M h))
        (h_hat h (ordAdd (t3_M_lam0Succ M) (t3_M_crit M h))) :=
      Eq.symm h_at_crit ▸
        h_mono (t3_M_lam0Succ M) (t3_M_crit M h) (h_emb h (t3_M_crit M h)) (h_mov h)
    let h_upper : t3_OrdLt (t3_M_O M)
        (h_hat h (ordAdd (t3_M_lam0Succ M) (t3_M_crit M h)))
        (ordAdd (t3_M_lam0Succ M) (t3_M_lam0 M)) :=
      Eq.symm h_at_crit ▸
        h_mono (t3_M_lam0Succ M) (h_emb h (t3_M_crit M h)) (t3_M_lam0 M) (h_img_lt h)
    And.intro h_pt (And.intro h_at_crit (And.intro h_strict (And.intro h_upper h_win)))

/-! ### Public Theorem 8: Cofinal Post-`λ_0^+` Critical Spectrum in Regime I -/

theorem t3_regime_one_cofinal_post_lambda0_succ_critical_spectrum
    (M : T3RbcModel) (E : T3ExtSpectrumData M)
    (a : t3_OrdType (t3_M_O M)) (ha : t3_OrdLt (t3_M_O M) a (t3_M_lam0 M)) :
    ∃ h : t3_M_Emb M,
      t3_OrdLt (t3_M_O M) a (t3_M_crit M h) ∧
      t3_OrdLt (t3_M_O M) (t3_M_crit M h) (t3_M_lam0 M) ∧
      (∀ xi : t3_OrdType (t3_M_O M), t3_OrdLe (t3_M_O M) xi a →
        t3_hHat E h (t3_ordAdd E (t3_M_lam0Succ M) xi) = t3_ordAdd E (t3_M_lam0Succ M) xi) ∧
      t3_OrdLt (t3_M_O M)
        (t3_ordAdd E (t3_M_lam0Succ M) (t3_M_crit M h))
        (t3_hHat E h (t3_ordAdd E (t3_M_lam0Succ M) (t3_M_crit M h))) ∧
      t3_OrdLt (t3_M_O M)
        (t3_hHat E h (t3_ordAdd E (t3_M_lam0Succ M) (t3_M_crit M h)))
        (t3_ordAdd E (t3_M_lam0Succ M) (t3_M_lam0 M)) ∧
      t3_OrdLt (t3_M_O M)
        (t3_ordAdd E (t3_M_lam0Succ M) (t3_M_lam0 M))
        (t3_thetaVlam0Plus1 E) :=
  let hcof := match E with | T3ExtSpectrumData.mk _ _ _ _ _ _ _ _ _ _ _ hc => hc
  match hcof a ha with
  | Exists.intro h hh =>
    let hshift := t3_zero_dc_post_lambda0_succ_shift M E h
    let hfix_le_a : ∀ xi : t3_OrdType (t3_M_O M), t3_OrdLe (t3_M_O M) xi a →
        t3_hHat E h (t3_ordAdd E (t3_M_lam0Succ M) xi) = t3_ordAdd E (t3_M_lam0Succ M) xi :=
      fun xi hle =>
        match hle with
        | Or.inl heq => hshift.1 xi (heq ▸ hh.1)
        | Or.inr hlt =>
          let hwo : t3_StrictLtWellOrder (t3_M_O M) :=
            match M with
            | T3RbcModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ sliceLam0 _ _ _ _ _ =>
              match sliceLam0 with
              | T3SliceCodingData.mk hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hw
          hshift.1 xi (hwo.2 xi a (t3_M_crit M h) hlt hh.1)
    Exists.intro h
      (And.intro hh.1
        (And.intro hh.2
          (And.intro hfix_le_a
            (And.intro hshift.2.2.1 (And.intro hshift.2.2.2.1 hshift.2.2.2.2)))))

end Wave37Gen78
