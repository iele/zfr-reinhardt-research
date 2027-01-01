/-
Wave 79 Gen-189 Standalone Zero-Axiom Cores (Track XVII, LW-575..LW-577, 122nd Structural Audit)
Zero-axiom constructive kernel (`Lean.collectAxioms = []`) combining:
  - `Wave79Gen189T1`: Double-Critical-Tower & Two Disjoint ω-Limits (`λ₀ ≤ κ < λ₁ ≤ ketonenSup κ`)
  - `Wave79Gen189T3`: Track XVII Master Kernel Synthesis (LW-575..LW-577)
  - `Wave79Gen189T2`: 122nd Adversarial Structural Audit (`DoubleTowerOrd` escape model & stop-loss)
-/

/-
  Wave79Gen189T1T3.lean — Wave 79 Gen-189 (Track XVII: LW-575 & LW-577)
  Double-Critical-Tower Zero-Axiom Core & Track XVII Master Synthesis Kernel.
  Zero imports, zero axioms ([] across map1 & map2), zero sorry, zero True fields.
-/

set_option genInjectivity false

/-!
# Wave 79 Gen-189 — Track XVII (LW-575 & LW-577)
Zero-import, zero-axiom (`[]` across `map1` and `map2`) Lean 4.36.0 kernel verification.
-/

namespace Wave79Gen189T1

/-- Strict preorder structure on `Ord` (irreflexive and transitive relation `lt`). -/
def IsStrictPreorder {Ord : Type} (lt : Ord → Ord → Prop) : Prop :=
  (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z)

/-- Strict monotonicity of `r` with respect to `lt`. -/
def IsStrictMono {Ord : Type} (lt : Ord → Ord → Prop) (r : Ord → Ord) : Prop :=
  ∀ x y, lt x y → lt (r x) (r y)

/-- `n`-fold iterate of `r` starting at `x`. -/
def iter {Ord : Type} (r : Ord → Ord) (x : Ord) : Nat → Ord
  | 0 => x
  | n + 1 => r (iter r x n)

/-- Predicate `Φ` is invariant (closed) under forward application of `r`. -/
def IsRInvariant {Ord : Type} (r : Ord → Ord) (Φ : Ord → Prop) : Prop :=
  ∀ x, Φ x → Φ (r x)

/-- Predicate `Φ` uniquely isolates element `a`. -/
def UniquelyIsolates {Ord : Type} (Φ : Ord → Prop) (a : Ord) : Prop :=
  Φ a ∧ ∀ x, Φ x → x = a

/-- In a strict preorder, `lt x y` implies `x ≠ y`. -/
theorem t1a_strict_lt_ne
    {Ord : Type} {lt : Ord → Ord → Prop} {x y : Ord}
    (hOrd : IsStrictPreorder lt)
    (hxy : lt x y) :
    x ≠ y :=
  fun hEq => hOrd.1 x (hEq ▸ hxy)

/-- Helper: strict monotonicity of `iter r x` from `m` to `n` given one-step ascent. -/
private theorem iter_step_lt
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {x : Ord}
    (hMono : IsStrictMono lt r)
    (hStep0 : lt x (r x)) :
    ∀ n, lt (iter r x n) (iter r x (n + 1))
  | 0 => hStep0
  | n + 1 => hMono (iter r x n) (iter r x (n + 1)) (iter_step_lt hMono hStep0 n)

/-- Helper: strict monotonicity of `iter r x` for all `m < n` by induction on `n`. -/
private theorem iter_strict_mono_aux
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {x : Ord}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hStep0 : lt x (r x)) :
    ∀ m n, m < n → lt (iter r x m) (iter r x n)
  | m, 0, h => False.elim (Nat.not_lt_zero m h)
  | m, n + 1, h =>
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | Or.inl hEq => hEq ▸ iter_step_lt hMono hStep0 m
    | Or.inr hlt =>
      hOrd.2 (iter r x m) (iter r x n) (iter r x (n + 1))
        (iter_strict_mono_aux hOrd hMono hStep0 m n hlt)
        (iter_step_lt hMono hStep0 n)

/-- (a.1) Every step along the lower critical tower strictly ascends. -/
theorem t1a_lower_step
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {c : Ord}
    (hMono : IsStrictMono lt r)
    (hcStep : lt c (r c)) :
    ∀ n, lt (iter r c n) (iter r c (n + 1)) :=
  iter_step_lt hMono hcStep

/-- (a.2) Every term of the lower critical tower stays strictly below `κ`. -/
theorem t1a_lower_below_kappa
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {κ c : Ord}
    (hMono : IsStrictMono lt r)
    (hFix : r κ = κ)
    (hcκ : lt c κ) :
    ∀ n, lt (iter r c n) κ
  | 0 => hcκ
  | n + 1 =>
    hFix ▸ hMono (iter r c n) κ (t1a_lower_below_kappa hMono hFix hcκ n)

/-- (a.3) The lower critical tower is strictly increasing (`m < n → iter r c m < iter r c n`). -/
theorem t1a_lower_strict_mono
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {c : Ord}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hcStep : lt c (r c)) :
    ∀ m n, m < n → lt (iter r c m) (iter r c n) :=
  iter_strict_mono_aux hOrd hMono hcStep

/-- (a.4) Every step along the upper critical tower strictly ascends. -/
theorem t1a_upper_step
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {γ : Ord}
    (hMono : IsStrictMono lt r)
    (hγStep : lt γ (r γ)) :
    ∀ n, lt (iter r γ n) (iter r γ (n + 1)) :=
  iter_step_lt hMono hγStep

/-- (a.5) Every term of the upper critical tower stays strictly above `κ`. -/
theorem t1a_upper_above_kappa
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {κ γ : Ord}
    (hMono : IsStrictMono lt r)
    (hFix : r κ = κ)
    (hκγ : lt κ γ) :
    ∀ n, lt κ (iter r γ n)
  | 0 => hκγ
  | n + 1 =>
    hFix ▸ hMono κ (iter r γ n) (t1a_upper_above_kappa hMono hFix hκγ n)

/-- (a.6) The upper critical tower is strictly increasing (`m < n → iter r γ m < iter r γ n`). -/
theorem t1a_upper_strict_mono
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {γ : Ord}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hγStep : lt γ (r γ)) :
    ∀ m n, m < n → lt (iter r γ m) (iter r γ n) :=
  iter_strict_mono_aux hOrd hMono hγStep

/-- (a.7) Strict separation: every lower-tower term is strictly below every upper-tower term. -/
theorem t1a_lower_lt_upper
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {κ c γ : Ord}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hFix : r κ = κ)
    (hcκ : lt c κ)
    (hκγ : lt κ γ) :
    ∀ m n, lt (iter r c m) (iter r γ n) :=
  fun m n =>
    hOrd.2 (iter r c m) κ (iter r γ n)
      (t1a_lower_below_kappa hMono hFix hcκ m)
      (t1a_upper_above_kappa hMono hFix hκγ n)

/-- (a.8) Complete disjointness: the lower and upper critical towers share no elements. -/
theorem t1a_towers_disjoint
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {κ c γ : Ord}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hFix : r κ = κ)
    (hcκ : lt c κ)
    (hκγ : lt κ γ) :
    ∀ m n, iter r c m ≠ iter r γ n :=
  fun m n =>
    t1a_strict_lt_ne hOrd (t1a_lower_lt_upper hOrd hMono hFix hcκ hκγ m n)

/-- (a) Packaged Double-Critical-Tower separation and disjointness theorem (LW-575a). -/
theorem t1a_double_tower_separation
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {κ c γ : Ord}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hFix : r κ = κ)
    (hcκ : lt c κ)
    (hcStep : lt c (r c))
    (hκγ : lt κ γ)
    (hγStep : lt γ (r γ)) :
    (∀ n, lt (iter r c n) κ)
    ∧ (∀ m n, m < n → lt (iter r c m) (iter r c n))
    ∧ (∀ n, lt κ (iter r γ n))
    ∧ (∀ m n, m < n → lt (iter r γ m) (iter r γ n))
    ∧ (∀ m n, lt (iter r c m) (iter r γ n))
    ∧ (∀ m n, iter r c m ≠ iter r γ n) :=
  And.intro (t1a_lower_below_kappa hMono hFix hcκ)
    (And.intro (t1a_lower_strict_mono hOrd hMono hcStep)
      (And.intro (t1a_upper_above_kappa hMono hFix hκγ)
        (And.intro (t1a_upper_strict_mono hOrd hMono hγStep)
          (And.intro (t1a_lower_lt_upper hOrd hMono hFix hcκ hκγ)
            (t1a_towers_disjoint hOrd hMono hFix hcκ hκγ)))))

/-- (b.1) Strict inflation on any upper-tower half-open interval `[iter r γ n, iter r γ (n+1))`. -/
theorem t1b_upper_interval_strict_inflation
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {γ α : Ord} {n : Nat}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hLo : α = iter r γ n ∨ lt (iter r γ n) α)
    (hHi : lt α (iter r γ (n + 1))) :
    lt α (r α) :=
  match hLo with
  | Or.inl hEq =>
    have hHi' : lt α (r (iter r γ n)) := hHi
    hEq.symm ▸ hHi'
  | Or.inr hlt =>
    hOrd.2 α (iter r γ (n + 1)) (r α)
      hHi
      (hMono (iter r γ n) α hlt)

/-- (b.2) Non-fixation on any upper-tower half-open interval `[iter r γ n, iter r γ (n+1))`. -/
theorem t1b_upper_interval_non_fixation
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {γ α : Ord} {n : Nat}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hLo : α = iter r γ n ∨ lt (iter r γ n) α)
    (hHi : lt α (iter r γ (n + 1))) :
    r α ≠ α :=
  fun hFix =>
    t1a_strict_lt_ne hOrd
      (t1b_upper_interval_strict_inflation hOrd hMono hLo hHi)
      hFix.symm

/-- (b.3) Direct refutation of any fixed point in `[iter r γ n, iter r γ (n+1))` (`⊢ False`). -/
theorem t1b_upper_interval_no_fixpoint
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {γ α : Ord} {n : Nat}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hLo : α = iter r γ n ∨ lt (iter r γ n) α)
    (hHi : lt α (iter r γ (n + 1)))
    (hFix : r α = α) :
    False :=
  t1b_upper_interval_non_fixation hOrd hMono hLo hHi hFix

/-- (b.4) No term of the upper critical tower itself is fixed by `r`. -/
theorem t1b_no_upper_tower_fixpoint
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {γ : Ord}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hγStep : lt γ (r γ)) :
    ∀ n, r (iter r γ n) ≠ iter r γ n :=
  fun n hFix =>
    hOrd.1 (iter r γ n) (hFix ▸ t1a_upper_step hMono hγStep n)

/-- (c.1) Any `r`-invariant predicate holding at `iter r γ n` holds on the entire tail `n + k`. -/
theorem t1c_r_invariant_contains_tail
    {Ord : Type} {r : Ord → Ord} {Φ : Ord → Prop} {γ : Ord} {n : Nat}
    (hInv : IsRInvariant r Φ)
    (hAt : Φ (iter r γ n)) :
    ∀ k, Φ (iter r γ (n + k))
  | 0 => hAt
  | k + 1 => hInv (iter r γ (n + k)) (t1c_r_invariant_contains_tail hInv hAt k)

/-- (c.2) No `r`-invariant predicate can uniquely isolate any upper-tower term `iter r γ n` (`⊢ False`). -/
theorem t1c_no_r_fixed_isolator_upper_tower
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {Φ : Ord → Prop} {γ : Ord} {n : Nat}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hγStep : lt γ (r γ))
    (hInv : IsRInvariant r Φ)
    (hIso : UniquelyIsolates Φ (iter r γ n)) :
    False :=
  let hNext : Φ (iter r γ (n + 1)) := hInv (iter r γ n) hIso.1
  let hEq : iter r γ (n + 1) = iter r γ n := hIso.2 (iter r γ (n + 1)) hNext
  hOrd.1 (iter r γ n) (hEq ▸ t1a_upper_step hMono hγStep n)

/-- (c.3) Symmetrically, no `r`-invariant predicate can uniquely isolate any lower-tower term (`⊢ False`). -/
theorem t1c_no_r_fixed_isolator_lower_tower
    {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {Φ : Ord → Prop} {c : Ord} {n : Nat}
    (hOrd : IsStrictPreorder lt)
    (hMono : IsStrictMono lt r)
    (hcStep : lt c (r c))
    (hInv : IsRInvariant r Φ)
    (hIso : UniquelyIsolates Φ (iter r c n)) :
    False :=
  let hNext : Φ (iter r c (n + 1)) := hInv (iter r c n) hIso.1
  let hEq : iter r c (n + 1) = iter r c n := hIso.2 (iter r c (n + 1)) hNext
  hOrd.1 (iter r c n) (hEq ▸ t1a_lower_step hMono hcStep n)

end Wave79Gen189T1

namespace Wave79Gen189T3

open Wave79Gen189T1

/-- Lexicographic strict order on `Nat × Nat`. -/
def pairLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Concrete strictly monotone operator on `Nat × Nat` fixing `κ = (1, 0)` and
    strictly ascending along both stratum `0` (lower tower) and stratum `2+` (upper tower). -/
def pairR : Nat × Nat → Nat × Nat
  | (0, b) => (0, b + 1)
  | (1, b) => (1, b)
  | (a + 2, b) => (a + 2, b + 1)

/-- Concrete critical point `κ = (1, 0)`. -/
def pairKappa : Nat × Nat := (1, 0)

/-- Concrete lower seed `c = (0, 0)`. -/
def pairLowerSeed : Nat × Nat := (0, 0)

/-- Concrete upper seed `γ = (2, 0)`. -/
def pairUpperSeed : Nat × Nat := (2, 0)

/-- `pairLt` is a strict preorder on `Nat × Nat`. -/
theorem pairLt_strictPreorder : IsStrictPreorder pairLt :=
  And.intro
    (fun p h =>
      match h with
      | Or.inl h1 => Nat.lt_irrefl p.1 h1
      | Or.inr ⟨_, h2⟩ => Nat.lt_irrefl p.2 h2)
    (fun _ _ _ hpq hqs =>
      match hpq, hqs with
      | Or.inl h1, Or.inl h2 => Or.inl (Nat.lt_trans h1 h2)
      | Or.inl h1, Or.inr ⟨hEq, _⟩ => Or.inl (hEq ▸ h1)
      | Or.inr ⟨hEq, _⟩, Or.inl h2 => Or.inl (hEq.symm ▸ h2)
      | Or.inr ⟨hEq1, h1⟩, Or.inr ⟨hEq2, h2⟩ =>
        Or.inr ⟨Eq.trans hEq1 hEq2, Nat.lt_trans h1 h2⟩)

/-- `pairR` is strictly monotone with respect to `pairLt`. -/
theorem pairR_strictMono : IsStrictMono pairLt pairR
  | (0, _), (0, _), Or.inl h => False.elim (Nat.lt_irrefl 0 h)
  | (0, _), (0, _), Or.inr ⟨_, hb⟩ => Or.inr ⟨rfl, Nat.succ_lt_succ hb⟩
  | (0, _), (1, _), _ => Or.inl (Nat.zero_lt_succ 0)
  | (0, _), (a2 + 2, _), _ => Or.inl (Nat.zero_lt_succ (a2 + 1))
  | (1, _), (0, _), Or.inl h => False.elim (Nat.not_lt_zero 1 h)
  | (1, _), (0, _), Or.inr ⟨hEq, _⟩ => Nat.noConfusion hEq
  | (1, _), (1, _), Or.inl h => False.elim (Nat.lt_irrefl 1 h)
  | (1, _), (1, _), Or.inr ⟨_, hb⟩ => Or.inr ⟨rfl, hb⟩
  | (1, _), (a2 + 2, _), _ => Or.inl (Nat.succ_lt_succ (Nat.zero_lt_succ a2))
  | (a1 + 2, _), (0, _), Or.inl h => False.elim (Nat.not_lt_zero (a1 + 2) h)
  | (_ + 2, _), (0, _), Or.inr ⟨hEq, _⟩ => Nat.noConfusion hEq
  | (a1 + 2, _), (1, _), Or.inl h =>
    False.elim (Nat.not_lt_zero (a1 + 1) (Nat.lt_of_succ_lt_succ h))
  | (_ + 2, _), (1, _), Or.inr ⟨hEq, _⟩ =>
    Nat.noConfusion (Nat.succ.inj hEq)
  | (_ + 2, _), (_ + 2, _), Or.inl h => Or.inl h
  | (_ + 2, _), (_ + 2, _), Or.inr ⟨hEq, hb⟩ =>
    Or.inr ⟨hEq, Nat.succ_lt_succ hb⟩

/-- Closed-form lower tower on `Nat × Nat`: `iter pairR (0, 0) n = (0, n)`. -/
theorem pair_lower_iter_eq : ∀ n, iter pairR pairLowerSeed n = (0, n)
  | 0 => rfl
  | n + 1 => congrArg pairR (pair_lower_iter_eq n)

/-- Closed-form upper tower on `Nat × Nat`: `iter pairR (2, 0) n = (2, n)`. -/
theorem pair_upper_iter_eq : ∀ n, iter pairR pairUpperSeed n = (2, n)
  | 0 => rfl
  | n + 1 => congrArg pairR (pair_upper_iter_eq n)

/-- Concrete constructive two-tower witness certificate on `Nat × Nat`. -/
def ConcreteDoubleTowerWitnessNatProd : Prop :=
  IsStrictPreorder pairLt
  ∧ IsStrictMono pairLt pairR
  ∧ pairR pairKappa = pairKappa
  ∧ pairLt pairLowerSeed pairKappa
  ∧ pairLt pairLowerSeed (pairR pairLowerSeed)
  ∧ pairLt pairKappa pairUpperSeed
  ∧ pairLt pairUpperSeed (pairR pairUpperSeed)
  ∧ (∀ n, pairLt (iter pairR pairLowerSeed n) pairKappa)
  ∧ (∀ n, pairLt pairKappa (iter pairR pairUpperSeed n))
  ∧ (∀ m n, pairLt (iter pairR pairLowerSeed m) (iter pairR pairUpperSeed n))
  ∧ (∀ m n, iter pairR pairLowerSeed m ≠ iter pairR pairUpperSeed n)
  ∧ (∀ n, pairR (iter pairR pairUpperSeed n) ≠ iter pairR pairUpperSeed n)
  ∧ (∀ n, iter pairR pairLowerSeed n = (0, n))
  ∧ (∀ n, iter pairR pairUpperSeed n = (2, n))

/-- Constructive proof of the concrete double-tower witness on `Nat × Nat`. -/
theorem concrete_double_tower_witness_nat_prod : ConcreteDoubleTowerWitnessNatProd :=
  let hOrd := pairLt_strictPreorder
  let hMono := pairR_strictMono
  let hFix : pairR pairKappa = pairKappa := rfl
  let hcκ : pairLt pairLowerSeed pairKappa := Or.inl (Nat.zero_lt_succ 0)
  let hcStep : pairLt pairLowerSeed (pairR pairLowerSeed) :=
    Or.inr ⟨rfl, Nat.zero_lt_succ 0⟩
  let hκγ : pairLt pairKappa pairUpperSeed := Or.inl (Nat.lt_succ_self 1)
  let hγStep : pairLt pairUpperSeed (pairR pairUpperSeed) :=
    Or.inr ⟨rfl, Nat.zero_lt_succ 0⟩
  let hSep := t1a_double_tower_separation hOrd hMono hFix hcκ hcStep hκγ hγStep
  And.intro hOrd
    (And.intro hMono
      (And.intro hFix
        (And.intro hcκ
          (And.intro hcStep
            (And.intro hκγ
              (And.intro hγStep
                (And.intro hSep.1
                  (And.intro hSep.2.2.1
                    (And.intro hSep.2.2.2.2.1
                      (And.intro hSep.2.2.2.2.2
                        (And.intro (t1b_no_upper_tower_fixpoint hOrd hMono hγStep)
                          (And.intro pair_lower_iter_eq pair_upper_iter_eq))))))))))))

/-- Track XVII Master Synthesis Certificate (LW-577) with zero `True` fields. -/
def TrackXVIIMasterCert : Prop :=
  (∀ {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {κ c γ : Ord},
    IsStrictPreorder lt →
    IsStrictMono lt r →
    r κ = κ →
    lt c κ →
    lt c (r c) →
    lt κ γ →
    lt γ (r γ) →
    (∀ n, lt (iter r c n) κ)
    ∧ (∀ m n, m < n → lt (iter r c m) (iter r c n))
    ∧ (∀ n, lt κ (iter r γ n))
    ∧ (∀ m n, m < n → lt (iter r γ m) (iter r γ n))
    ∧ (∀ m n, lt (iter r c m) (iter r γ n))
    ∧ (∀ m n, iter r c m ≠ iter r γ n))
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {γ α : Ord} {n : Nat},
    IsStrictPreorder lt →
    IsStrictMono lt r →
    (α = iter r γ n ∨ lt (iter r γ n) α) →
    lt α (iter r γ (n + 1)) →
    lt α (r α))
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {γ α : Ord} {n : Nat},
    IsStrictPreorder lt →
    IsStrictMono lt r →
    (α = iter r γ n ∨ lt (iter r γ n) α) →
    lt α (iter r γ (n + 1)) →
    r α ≠ α)
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {γ α : Ord} {n : Nat},
    IsStrictPreorder lt →
    IsStrictMono lt r →
    (α = iter r γ n ∨ lt (iter r γ n) α) →
    lt α (iter r γ (n + 1)) →
    r α = α →
    False)
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {γ : Ord},
    IsStrictPreorder lt →
    IsStrictMono lt r →
    lt γ (r γ) →
    ∀ n, r (iter r γ n) ≠ iter r γ n)
  ∧ (∀ {Ord : Type} {r : Ord → Ord} {Φ : Ord → Prop} {γ : Ord} {n : Nat},
    IsRInvariant r Φ →
    Φ (iter r γ n) →
    ∀ k, Φ (iter r γ (n + k)))
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {Φ : Ord → Prop} {γ : Ord} {n : Nat},
    IsStrictPreorder lt →
    IsStrictMono lt r →
    lt γ (r γ) →
    IsRInvariant r Φ →
    UniquelyIsolates Φ (iter r γ n) →
    False)
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {Φ : Ord → Prop} {c : Ord} {n : Nat},
    IsStrictPreorder lt →
    IsStrictMono lt r →
    lt c (r c) →
    IsRInvariant r Φ →
    UniquelyIsolates Φ (iter r c n) →
    False)
  ∧ ConcreteDoubleTowerWitnessNatProd

/-- LW-577 Track XVII Master Synthesis Kernel theorem
    (strictly zero axioms across `map1` and `map2`). -/
theorem t3_lw577_double_tower_master_kernel : TrackXVIIMasterCert :=
  And.intro
    (fun hOrd hMono hFix hcκ hcStep hκγ hγStep =>
      t1a_double_tower_separation hOrd hMono hFix hcκ hcStep hκγ hγStep)
    (And.intro
      (fun hOrd hMono hLo hHi =>
        t1b_upper_interval_strict_inflation hOrd hMono hLo hHi)
      (And.intro
        (fun hOrd hMono hLo hHi =>
          t1b_upper_interval_non_fixation hOrd hMono hLo hHi)
        (And.intro
          (fun hOrd hMono hLo hHi hFix =>
            t1b_upper_interval_no_fixpoint hOrd hMono hLo hHi hFix)
          (And.intro
            (fun hOrd hMono hγStep =>
              t1b_no_upper_tower_fixpoint hOrd hMono hγStep)
            (And.intro
              (fun hInv hAt =>
                t1c_r_invariant_contains_tail hInv hAt)
              (And.intro
                (fun hOrd hMono hγStep hInv hIso =>
                  t1c_no_r_fixed_isolator_upper_tower hOrd hMono hγStep hInv hIso)
                (And.intro
                  (fun hOrd hMono hcStep hInv hIso =>
                    t1c_no_r_fixed_isolator_lower_tower hOrd hMono hcStep hInv hIso)
                  concrete_double_tower_witness_nat_prod)))))))

end Wave79Gen189T3

/-!
# Wave 79 Gen-189 (Track XVII, LW-576) — 122nd Audit
## `Extendible(κ) + IsIntElem(V_κ, q)` Double-Critical-Tower Cliff

Zero-import, zero-axiom (`Lean.collectAxioms = []`) escape models:
- **Model 1 (`map1`)**: Double-Critical-Tower Survival Model on `DoubleTowerOrd`.
  Two disjoint strictly ascending `ω`-towers separated by a fixed point `κ`:
  - Lower Tower: `(0, n) ↦ (0, n+1)` with limit `λ₀ = (1, 0) ≤ κ = (2, 0)`
  - Upper Tower: `(3, n) ↦ (3, n+1)` with limit `λ₁ = (4, 0) < H = (5, 0)`
  A strictly monotone endomorphism `r₀` simultaneously fixes `λ₀, κ, λ₁, H`
  and strictly shifts both towers without any order contradiction.
- **Model 2 (`map2`)**: Sharpness of Upper-Tower `r₀`-Fixedness.
  No `r₀`-fixed element lies in `[γ, λ₁)`, yet the non-`r₀`-fixed parameter
  `γ = (3, 0)` trivially generates the entire upper tower via `r₀`-iteration.
- **122nd Audit Calibration (`stop_loss_double_tower_escapes_track_xvii`)**:
  Unites `map1` and `map2`, calibrating the `+0` global refutation stop-loss.
-/


namespace Wave79Gen189T2

/-- Six disjoint order strata for the double-critical-tower escape model:
    - `t0`: Lower tower `(0, n)`
    - `t1`: Lower limit stratum containing `λ₀ = (1, 0)`
    - `t2`: Critical point stratum containing `κ = (2, 0)`
    - `t3`: Upper tower `(3, n)` starting at `γ = (3, 0)`
    - `t4`: Upper limit stratum containing `λ₁ = (4, 0)`
    - `t5`: Upper bound stratum containing `H = (5, 0)` -/
inductive Tag : Type where
  | t0 : Tag
  | t1 : Tag
  | t2 : Tag
  | t3 : Tag
  | t4 : Tag
  | t5 : Tag

def Tag.rank : Tag → Nat
  | .t0 => 0
  | .t1 => 1
  | .t2 => 2
  | .t3 => 3
  | .t4 => 4
  | .t5 => 5

/-- Concrete ordered structure for the double-critical-tower model. -/
structure DoubleTowerOrd : Type where
  tag : Tag
  idx : Nat

/-- Strict lexicographic order on `DoubleTowerOrd`. -/
def lt (x y : DoubleTowerOrd) : Prop :=
  x.tag.rank < y.tag.rank ∨ (x.tag = y.tag ∧ x.idx < y.idx)

/-- Non-strict order on `DoubleTowerOrd`. -/
def le (x y : DoubleTowerOrd) : Prop :=
  lt x y ∨ x = y

/-- Lower tower elements `(0, n)`. -/
def lower (n : Nat) : DoubleTowerOrd := ⟨.t0, n⟩

/-- Lower tower limit `λ₀ = (1, 0)`. -/
def lam0 : DoubleTowerOrd := ⟨.t1, 0⟩

/-- Critical point `κ = (2, 0)`. -/
def kappa : DoubleTowerOrd := ⟨.t2, 0⟩

/-- Upper tower base parameter `γ = (3, 0)`. -/
def gamma : DoubleTowerOrd := ⟨.t3, 0⟩

/-- Upper tower elements `(3, n)`. -/
def upper (n : Nat) : DoubleTowerOrd := ⟨.t3, n⟩

/-- Upper tower limit `λ₁ = (4, 0)`. -/
def lam1 : DoubleTowerOrd := ⟨.t4, 0⟩

/-- Bounding height `H = (5, 0)`. -/
def H : DoubleTowerOrd := ⟨.t5, 0⟩

/-- Strictly monotone endomorphism `r₀` that shifts both `ω`-towers
    while fixing `λ₀, κ, λ₁, H`. -/
def r0 : DoubleTowerOrd → DoubleTowerOrd
  | ⟨.t0, n⟩ => ⟨.t0, n + 1⟩
  | ⟨.t1, n⟩ => ⟨.t1, n⟩
  | ⟨.t2, n⟩ => ⟨.t2, n⟩
  | ⟨.t3, n⟩ => ⟨.t3, n + 1⟩
  | ⟨.t4, n⟩ => ⟨.t4, n⟩
  | ⟨.t5, n⟩ => ⟨.t5, n⟩

/-- `n`-fold iterate of `r₀`. -/
def iterR0 : Nat → DoubleTowerOrd → DoubleTowerOrd
  | 0, x => x
  | n + 1, x => r0 (iterR0 n x)

/-! ### Basic Order Properties -/

private theorem nat_eq_false {m n : Nat} (h : m = n) (hne : m ≠ n) : False := hne h

private theorem nat_ne_of_lt {m n : Nat} (hlt : m < n) : m ≠ n :=
  fun heq => Nat.lt_irrefl n (heq ▸ hlt)

private theorem nat_ne_of_gt {m n : Nat} (hgt : n < m) : m ≠ n :=
  fun heq => Nat.lt_irrefl n (heq ▸ hgt)

theorem tag_rank_inj {a b : Tag} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b
  all_goals first
    | rfl
    | exact False.elim (nat_ne_of_lt (Nat.zero_lt_succ _) h)
    | exact False.elim (nat_ne_of_gt (Nat.zero_lt_succ _) h)
    | exact False.elim (nat_ne_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ _)) h)
    | exact False.elim (nat_ne_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ _)) h)
    | exact False.elim (nat_ne_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))) h)
    | exact False.elim (nat_ne_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))) h)
    | exact False.elim (nat_ne_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))) h)
    | exact False.elim (nat_ne_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))) h)
    | exact False.elim (nat_ne_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))) h)
    | exact False.elim (nat_ne_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))) h)
    | exact False.elim (nat_ne_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))))) h)
    | exact False.elim (nat_ne_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))))) h)

theorem lt_irrefl (x : DoubleTowerOrd) : ¬ lt x x := by
  intro h
  cases h with
  | inl hrank => exact Nat.lt_irrefl _ hrank
  | inr hpair => exact Nat.lt_irrefl _ hpair.2

theorem lt_trans {x y z : DoubleTowerOrd} (hxy : lt x y) (hyz : lt y z) : lt x z := by
  cases hxy with
  | inl h1 =>
    cases hyz with
    | inl h2 => exact Or.inl (Nat.lt_trans h1 h2)
    | inr h2 =>
      apply Or.inl
      rw [← h2.1]
      exact h1
  | inr h1 =>
    cases hyz with
    | inl h2 =>
      apply Or.inl
      rw [h1.1]
      exact h2
    | inr h2 =>
      exact Or.inr ⟨Eq.trans h1.1 h2.1, Nat.lt_trans h1.2 h2.2⟩

theorem lt_asymm {x y : DoubleTowerOrd} (hxy : lt x y) : ¬ lt y x := by
  intro hyx
  exact lt_irrefl x (lt_trans hxy hyx)

theorem lt_to_le {x y : DoubleTowerOrd} (h : lt x y) : le x y :=
  Or.inl h

theorem r0_tag_eq (x : DoubleTowerOrd) : (r0 x).tag = x.tag := by
  cases x with
  | mk t n => cases t <;> rfl

theorem r0_idx_mono {t : Tag} {m n : Nat} (h : m < n) :
    (r0 ⟨t, m⟩).idx < (r0 ⟨t, n⟩).idx := by
  cases t <;> first | exact Nat.succ_lt_succ h | exact h

/-- `r₀` is strictly monotone on `DoubleTowerOrd`. -/
theorem r0_strict_mono : ∀ x y : DoubleTowerOrd, lt x y → lt (r0 x) (r0 y) := by
  intro x y h
  cases h with
  | inl hrank =>
    apply Or.inl
    rw [r0_tag_eq x, r0_tag_eq y]
    exact hrank
  | inr hpair =>
    cases x with
    | mk tx nx =>
      cases y with
      | mk ty ny =>
        have ht : tx = ty := hpair.1
        cases ht
        apply Or.inr
        refine ⟨?_, r0_idx_mono hpair.2⟩
        rw [r0_tag_eq ⟨tx, nx⟩, r0_tag_eq ⟨tx, ny⟩]

/-! ### Model 1 (`map1`): Double-Critical-Tower Survival Model -/

theorem spine_order :
    le lam0 kappa ∧ lt kappa gamma ∧ lt gamma lam1 ∧ lt lam1 H := by
  refine ⟨Or.inl (Or.inl ?_), Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;> decide

theorem r0_fixes_spine :
    r0 lam0 = lam0 ∧ r0 kappa = kappa ∧ r0 lam1 = lam1 ∧ r0 H = H := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem lower_strictly_ascending (n : Nat) : lt (lower n) (lower (n + 1)) :=
  Or.inr ⟨rfl, Nat.lt_succ_self n⟩

theorem upper_strictly_ascending (n : Nat) : lt (upper n) (upper (n + 1)) :=
  Or.inr ⟨rfl, Nat.lt_succ_self n⟩

theorem r0_shifts_lower (n : Nat) : r0 (lower n) = lower (n + 1) ∧ lt (lower n) (r0 (lower n)) :=
  ⟨rfl, lower_strictly_ascending n⟩

theorem r0_shifts_upper (n : Nat) : r0 (upper n) = upper (n + 1) ∧ lt (upper n) (r0 (upper n)) :=
  ⟨rfl, upper_strictly_ascending n⟩

theorem lower_lt_lam0 (n : Nat) : lt (lower n) lam0 :=
  Or.inl (Nat.zero_lt_one)

theorem lam0_is_sup :
    (∀ n, lt (lower n) lam0) ∧ (∀ u, (∀ n, lt (lower n) u) → le lam0 u) := by
  refine ⟨lower_lt_lam0, ?_⟩
  intro u hu
  cases u with
  | mk t k =>
    cases t with
    | t0 =>
      have hk := hu k
      cases hk with
      | inl hrank => exact False.elim (Nat.lt_irrefl 0 hrank)
      | inr hpair => exact False.elim (Nat.lt_irrefl k hpair.2)
    | t1 =>
      cases k with
      | zero => exact Or.inr rfl
      | succ k' => exact Or.inl (Or.inr ⟨rfl, Nat.zero_lt_succ k'⟩)
    | t2 => exact Or.inl (Or.inl (show 1 < 2 by decide))
    | t3 => exact Or.inl (Or.inl (show 1 < 3 by decide))
    | t4 => exact Or.inl (Or.inl (show 1 < 4 by decide))
    | t5 => exact Or.inl (Or.inl (show 1 < 5 by decide))

theorem upper_lt_lam1 (n : Nat) : lt (upper n) lam1 :=
  Or.inl (show 3 < 4 by decide)

theorem lam1_is_sup :
    (∀ n, lt (upper n) lam1) ∧ (∀ u, (∀ n, lt (upper n) u) → le lam1 u) := by
  refine ⟨upper_lt_lam1, ?_⟩
  intro u hu
  cases u with
  | mk t k =>
    cases t with
    | t0 =>
      have hk := hu 0
      cases hk with
      | inl hrank => exact False.elim ((show ¬ (3 < 0) by decide) hrank)
      | inr hpair => cases hpair.1
    | t1 =>
      have hk := hu 0
      cases hk with
      | inl hrank => exact False.elim ((show ¬ (3 < 1) by decide) hrank)
      | inr hpair => cases hpair.1
    | t2 =>
      have hk := hu 0
      cases hk with
      | inl hrank => exact False.elim ((show ¬ (3 < 2) by decide) hrank)
      | inr hpair => cases hpair.1
    | t3 =>
      have hk := hu k
      cases hk with
      | inl hrank => exact False.elim (Nat.lt_irrefl 3 hrank)
      | inr hpair => exact False.elim (Nat.lt_irrefl k hpair.2)
    | t4 =>
      cases k with
      | zero => exact Or.inr rfl
      | succ k' => exact Or.inl (Or.inr ⟨rfl, Nat.zero_lt_succ k'⟩)
    | t5 => exact Or.inl (Or.inl (show 4 < 5 by decide))

theorem towers_disjoint (n m : Nat) : lower n ≠ upper m := by
  intro h
  cases h

theorem map1_double_critical_tower_survival :
    (le lam0 kappa ∧ lt kappa gamma ∧ lt gamma lam1 ∧ lt lam1 H) ∧
    (∀ x y, lt x y → lt (r0 x) (r0 y)) ∧
    (r0 lam0 = lam0 ∧ r0 kappa = kappa ∧ r0 lam1 = lam1 ∧ r0 H = H) ∧
    (∀ n, r0 (lower n) = lower (n + 1) ∧ lt (lower n) (r0 (lower n))) ∧
    (∀ n, r0 (upper n) = upper (n + 1) ∧ lt (upper n) (r0 (upper n))) ∧
    ((∀ n, lt (lower n) lam0) ∧ (∀ u, (∀ n, lt (lower n) u) → le lam0 u)) ∧
    ((∀ n, lt (upper n) lam1) ∧ (∀ u, (∀ n, lt (upper n) u) → le lam1 u)) ∧
    (∀ n m, lower n ≠ upper m) := by
  exact ⟨spine_order, r0_strict_mono, r0_fixes_spine, r0_shifts_lower,
         r0_shifts_upper, lam0_is_sup, lam1_is_sup, towers_disjoint⟩

/-- Alias matching the Wave 79 `map1` deliverable name. -/
theorem map1 :
    (le lam0 kappa ∧ lt kappa gamma ∧ lt gamma lam1 ∧ lt lam1 H) ∧
    (∀ x y, lt x y → lt (r0 x) (r0 y)) ∧
    (r0 lam0 = lam0 ∧ r0 kappa = kappa ∧ r0 lam1 = lam1 ∧ r0 H = H) ∧
    (∀ n, r0 (lower n) = lower (n + 1) ∧ lt (lower n) (r0 (lower n))) ∧
    (∀ n, r0 (upper n) = upper (n + 1) ∧ lt (upper n) (r0 (upper n))) ∧
    ((∀ n, lt (lower n) lam0) ∧ (∀ u, (∀ n, lt (lower n) u) → le lam0 u)) ∧
    ((∀ n, lt (upper n) lam1) ∧ (∀ u, (∀ n, lt (upper n) u) → le lam1 u)) ∧
    (∀ n m, lower n ≠ upper m) :=
  map1_double_critical_tower_survival

/-! ### Model 2 (`map2`): Sharpness of Upper-Tower `r₀`-Fixedness -/

/-- Any element in the half-open interval `[γ, λ₁)` must lie in stratum `t3`. -/
theorem interval_gamma_lam1_eq_t3 {x : DoubleTowerOrd}
    (hlo : le gamma x) (hhi : lt x lam1) : x.tag = .t3 := by
  cases x with
  | mk t k =>
    cases t with
    | t0 =>
      cases hlo with
      | inl hlt =>
        cases hlt with
        | inl hr => exact False.elim ((show ¬ (3 < 0) by decide) hr)
        | inr hp => cases hp.1
      | inr heq => cases heq
    | t1 =>
      cases hlo with
      | inl hlt =>
        cases hlt with
        | inl hr => exact False.elim ((show ¬ (3 < 1) by decide) hr)
        | inr hp => cases hp.1
      | inr heq => cases heq
    | t2 =>
      cases hlo with
      | inl hlt =>
        cases hlt with
        | inl hr => exact False.elim ((show ¬ (3 < 2) by decide) hr)
        | inr hp => cases hp.1
      | inr heq => cases heq
    | t3 => rfl
    | t4 =>
      cases hhi with
      | inl hr => exact False.elim (Nat.lt_irrefl 4 hr)
      | inr hp => exact False.elim (Nat.not_lt_zero k hp.2)
    | t5 =>
      cases hhi with
      | inl hr => exact False.elim ((show ¬ (5 < 4) by decide) hr)
      | inr hp => cases hp.1

/-- No `r₀`-fixed element lies in `[γ, λ₁)`. -/
theorem no_r0_fixed_in_upper_tower {x : DoubleTowerOrd}
    (hlo : le gamma x) (hhi : lt x lam1) : r0 x ≠ x := by
  have ht : x.tag = .t3 := interval_gamma_lam1_eq_t3 hlo hhi
  cases x with
  | mk t k =>
    cases ht
    intro hfix
    have hidx : k + 1 = k := congrArg DoubleTowerOrd.idx hfix
    exact Nat.succ_ne_self k hidx

/-- The base parameter `γ = (3, 0)` is strictly moved by `r₀`. -/
theorem gamma_not_r0_fixed : r0 gamma ≠ gamma ∧ lt gamma (r0 gamma) := by
  refine ⟨?_, upper_strictly_ascending 0⟩
  intro h
  have hidx : (1 : Nat) = 0 := congrArg DoubleTowerOrd.idx h
  cases hidx

/-- Iterating `r₀` from the non-fixed parameter `γ = (3, 0)` trivially defines
    the entire upper tower `(3, n)`. -/
theorem iterR0_gamma_eq_upper (n : Nat) : iterR0 n gamma = upper n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change r0 (iterR0 k gamma) = upper (k + 1)
    rw [ih]
    rfl

/-- Every element of `[γ, λ₁)` is in the `r₀`-orbit of the non-fixed parameter `γ`. -/
theorem upper_interval_is_gamma_orbit {x : DoubleTowerOrd}
    (hlo : le gamma x) (hhi : lt x lam1) : ∃ n : Nat, x = iterR0 n gamma := by
  have ht : x.tag = .t3 := interval_gamma_lam1_eq_t3 hlo hhi
  cases x with
  | mk t k =>
    cases ht
    refine ⟨k, ?_⟩
    exact (iterR0_gamma_eq_upper k).symm

theorem map2_sharpness_upper_tower_fixedness :
    (∀ x, le gamma x → lt x lam1 → r0 x ≠ x) ∧
    (r0 gamma ≠ gamma ∧ lt gamma (r0 gamma)) ∧
    (∀ n, iterR0 n gamma = upper n) ∧
    (∀ x, le gamma x → lt x lam1 → ∃ n : Nat, x = iterR0 n gamma) := by
  exact ⟨fun _ hlo hhi => no_r0_fixed_in_upper_tower hlo hhi,
         gamma_not_r0_fixed,
         iterR0_gamma_eq_upper,
         fun _ hlo hhi => upper_interval_is_gamma_orbit hlo hhi⟩

/-- Alias matching the Wave 79 `map2` deliverable name. -/
theorem map2 :
    (∀ x, le gamma x → lt x lam1 → r0 x ≠ x) ∧
    (r0 gamma ≠ gamma ∧ lt gamma (r0 gamma)) ∧
    (∀ n, iterR0 n gamma = upper n) ∧
    (∀ x, le gamma x → lt x lam1 → ∃ n : Nat, x = iterR0 n gamma) :=
  map2_sharpness_upper_tower_fixedness

/-! ### 122nd Audit Calibration Theorem -/

/-- **122nd Audit Calibration (`stop_loss_double_tower_escapes_track_xvii`)**:
    Unites `map1` (double-critical-tower survival under strictly monotone `r₀`)
    and `map2` (absence of `r₀`-fixed points in `[γ, λ₁)` alongside exact
    definability of the upper tower as the `r₀`-orbit of non-fixed `γ = (3, 0)`).
    Certifies `+0` global refutation from the bare double-critical-tower order
    structure alone. -/
theorem stop_loss_double_tower_escapes_track_xvii :
    ((le lam0 kappa ∧ lt kappa gamma ∧ lt gamma lam1 ∧ lt lam1 H) ∧
     (∀ x y, lt x y → lt (r0 x) (r0 y)) ∧
     (r0 lam0 = lam0 ∧ r0 kappa = kappa ∧ r0 lam1 = lam1 ∧ r0 H = H) ∧
     (∀ n, r0 (lower n) = lower (n + 1) ∧ lt (lower n) (r0 (lower n))) ∧
     (∀ n, r0 (upper n) = upper (n + 1) ∧ lt (upper n) (r0 (upper n))) ∧
     ((∀ n, lt (lower n) lam0) ∧ (∀ u, (∀ n, lt (lower n) u) → le lam0 u)) ∧
     ((∀ n, lt (upper n) lam1) ∧ (∀ u, (∀ n, lt (upper n) u) → le lam1 u)) ∧
     (∀ n m, lower n ≠ upper m)) ∧
    ((∀ x, le gamma x → lt x lam1 → r0 x ≠ x) ∧
     (r0 gamma ≠ gamma ∧ lt gamma (r0 gamma)) ∧
     (∀ n, iterR0 n gamma = upper n) ∧
     (∀ x, le gamma x → lt x lam1 → ∃ n : Nat, x = iterR0 n gamma)) :=
  ⟨map1, map2⟩

end Wave79Gen189T2
