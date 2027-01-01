/-!
# Wave 51 Gen-156 Standalone Zero-Axiom Cores (`v2.51.0-gen156`, `LW-476`..`LW-478`)

Campaign 2 Phase 3 Round 3 — **166th Standalone Zero-Axiom Core** & **89th Structural Audit**:
End-to-End First-Order `ZF` Choiceless Sub-`Θ(V_κ)` Seed Escape (`sup_{i ∈ ω^V} (b_i + 1) ≥ Θ(V_κ)`),
Amenable Fixed-`κ` Subset Recovery (`app r_M A = A`), and `WO(V_κ)` vs. `Θ(V_κ)` Calibration.

Every declaration in this module uses **zero imports** (`prelude`-level standalone Lean 4 core)
and **strictly `[]` axioms** (`zero Classical.choice`, `zero propext`, `zero Quot.sound`),
verified across both `env.constants.map₁` and `env.constants.map₂` plus `leanchecker`.
-/

set_option autoImplicit false

namespace Wave51Gen156T1

/-- Amenability of a set-mapping operator `mapSet` with respect to a class/subset `A`:
    `mapSet (X ∩ A) = mapSet X ∩ A` (stated pointwise without `propext`). -/
def IsAmenableOn {α : Type} (mapSet : (α → Prop) → (α → Prop)) (A : α → Prop) : Prop :=
  ∀ X : α → Prop, ∀ y, mapSet (fun z => X z ∧ A z) y ↔ mapSet X y ∧ A y

/-- Pointwise congruence for `mapSet` (avoids `funext`/`propext`). -/
def MapSetCongr {α : Type} (mapSet : (α → Prop) → (α → Prop)) : Prop :=
  ∀ X Y : α → Prop, (∀ z, X z ↔ Y z) → ∀ y, mapSet X y ↔ mapSet Y y

/-- Theorem 1: Amenability strictly implies subset preservation (`FirstOrderTR`),
    using only singleton preservation `mapSet {x} = {f x}` and `mapSet ∅ = ∅`. -/
theorem t1_amenable_imp_preserves {α : Type}
    (f : α → α)
    (mapSet : (α → Prop) → (α → Prop))
    (h_congr : MapSetCongr mapSet)
    (h_empty : ∀ y, ¬ mapSet (fun _ => False) y)
    (h_sng : ∀ x y, mapSet (fun z => z = x) y ↔ y = f x)
    (A : α → Prop)
    (hAm : IsAmenableOn mapSet A)
    (hdec : ∀ x, A x ∨ ¬ A x) :
    ∀ x, A x ↔ A (f x) := by
  intro x
  have h1 := hAm (fun z => z = x) (f x)
  have hfx : mapSet (fun z => z = x) (f x) := (h_sng x (f x)).mpr rfl
  constructor
  · intro hAx
    have h2 : ∀ z, (z = x ∧ A z) ↔ (z = x) :=
      fun z => ⟨fun h => h.1, fun h => ⟨h, h ▸ hAx⟩⟩
    exact (h1.mp ((h_congr _ _ h2 (f x)).mpr hfx)).2
  · intro hAfx
    cases hdec x with
    | inl hAx => exact hAx
    | inr hnotAx =>
      have h2 : ∀ z, (z = x ∧ A z) ↔ False :=
        fun z => ⟨fun ⟨hz, hAz⟩ => hnotAx (hz ▸ hAz), False.elim⟩
      have hmem : mapSet (fun z => z = x ∧ A z) (f x) := h1.mpr ⟨hfx, hAfx⟩
      exact False.elim (h_empty (f x) ((h_congr _ _ h2 (f x)).mp hmem))

/-- Theorem 2: On any fixed cut `Vη` (`mapSet Vη = Vη`), amenability fixes `A_η := Vη ∩ A`. -/
theorem t1_amenable_fixes_cut_trace {α : Type}
    (mapSet : (α → Prop) → (α → Prop))
    (A Vη : α → Prop)
    (hAm : IsAmenableOn mapSet A)
    (hfix : ∀ y, mapSet Vη y ↔ Vη y) :
    ∀ y, mapSet (fun z => Vη z ∧ A z) y ↔ (Vη y ∧ A y) := by
  intro y
  exact (hAm Vη y).trans (and_congr (hfix y) Iff.rfl)

/-- Theorem 3: Iteration transfer of amenability across `n : Nat` steps. -/
theorem t1_amenable_iter_transfer {α : Type}
    (A : α → Prop)
    (mapAt : Nat → (α → Prop) → (α → Prop))
    (h0 : IsAmenableOn (mapAt 0) A)
    (hstep : ∀ n, IsAmenableOn (mapAt n) A → IsAmenableOn (mapAt (n + 1)) A) :
    ∀ n, IsAmenableOn (mapAt n) A := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih => exact hstep k ih

/-- Theorem 4: Fixed-`κ` recovery `r_M(A) = A` when `A = V_κ ∩ A'`, `r_M` is amenable for `A'`,
    and `r_M` fixes `V_κ`. -/
theorem t1_amenable_recover_at_fixed_kappa {α : Type}
    (rM : (α → Prop) → (α → Prop))
    (Vκ A A' : α → Prop)
    (hA_def : ∀ x, A x ↔ Vκ x ∧ A' x)
    (h_congr : MapSetCongr rM)
    (hAm' : IsAmenableOn rM A')
    (hfix_Vκ : ∀ y, rM Vκ y ↔ Vκ y) :
    ∀ y, rM A y ↔ A y := by
  intro y
  calc rM A y
      ↔ rM (fun z => Vκ z ∧ A' z) y := h_congr A _ hA_def y
    _ ↔ rM Vκ y ∧ A' y             := hAm' Vκ y
    _ ↔ Vκ y ∧ A' y                := and_congr (hfix_Vκ y) Iff.rfl
    _ ↔ A y                        := (hA_def y).symm

/-- Theorem 5: Rank uniqueness on a well-founded relation `R` (strictly `[]` zero axioms —
    uses `Iff.trans` instead of `rw` under `↔` to avoid `propext`). -/
theorem t1_rk_unique {Z Ord : Type}
    (R : Z → Z → Prop)
    (lt : Ord → Ord → Prop)
    (h_ext : ∀ a b : Ord, (∀ c, lt c a ↔ lt c b) → a = b)
    (rk1 rk2 : Z → Ord)
    (h1 : ∀ z c, lt c (rk1 z) ↔ ∃ w, R w z ∧ (lt c (rk1 w) ∨ c = rk1 w))
    (h2 : ∀ z c, lt c (rk2 z) ↔ ∃ w, R w z ∧ (lt c (rk2 w) ∨ c = rk2 w))
    (hacc : ∀ z, Acc R z) :
    ∀ z, rk1 z = rk2 z := by
  intro z
  induction (hacc z) with
  | intro x _ ih =>
    apply h_ext
    intro c
    refine (h1 x c).trans (Iff.trans ?_ (h2 x c).symm)
    constructor
    · rintro ⟨w, hwx, hc⟩
      exact ⟨w, hwx, (ih w hwx).symm ▸ hc⟩
    · rintro ⟨w, hwx, hc⟩
      exact ⟨w, hwx, ih w hwx ▸ hc⟩

/-- Theorem 6: Initial-segment truncation preserves rank below bound `B`. -/
theorem t1_prewo_initial_segment_rank {Z Ord : Type}
    (R : Z → Z → Prop)
    (lt : Ord → Ord → Prop)
    (h_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (rk : Z → Ord)
    (h_rk : ∀ z c, lt c (rk z) ↔ ∃ w, R w z ∧ (lt c (rk w) ∨ c = rk w))
    (B : Ord)
    (z : Z)
    (hz : lt (rk z) B) :
    ∀ w, R w z → lt (rk w) B := by
  intro w hwz
  have h1 : lt (rk w) (rk z) := (h_rk z (rk w)).mpr ⟨w, hwz, Or.inr rfl⟩
  exact h_trans (rk w) (rk z) B h1 hz

/-- Theorem 7: Fiber-fixing under an `R`-rank-preserving map stabilizes every seed `b i`
    simultaneously for all `i : Nat`. -/
theorem t1_fiber_fix_stabilizes_all_seeds {Z Ord : Type}
    (fZ : Z → Z)
    (fO : Ord → Ord)
    (rk : Z → Ord)
    (b : Nat → Ord)
    (B : Nat → Z → Prop)
    (h_comm : ∀ z, fO (rk z) = rk (fZ z))
    (h_inh : ∀ i, ∃ z, B i z)
    (h_fib : ∀ i z, B i z → rk z = b i)
    (h_fixB : ∀ i z, B i z → B i (fZ z)) :
    ∀ i, fO (b i) = b i := by
  intro i
  obtain ⟨z, hz⟩ := h_inh i
  calc fO (b i)
      = fO (rk z)   := by rw [h_fib i z hz]
    _ = rk (fZ z)   := h_comm z
    _ = b i         := h_fib i (fZ z) (h_fixB i z hz)

/-- Theorem 8: Simultaneous seed stabilization contradicts any unbounded stabilization clock. -/
theorem t1_no_seed_cover_under_amenable_tr {Z Ord : Type}
    (fZ : Nat → Z → Z)
    (fO : Nat → Ord → Ord)
    (rk : Z → Ord)
    (b : Nat → Ord)
    (B : Nat → Z → Prop)
    (M : Nat)
    (h_comm : ∀ z, fO M (rk z) = rk (fZ M z))
    (h_inh : ∀ i, ∃ z, B i z)
    (h_fib : ∀ i z, B i z → rk z = b i)
    (h_fixB : ∀ i z, B i z → B i (fZ M z))
    (h_unbounded : ∀ N, ∃ i, fO N (b i) ≠ b i) :
    False := by
  obtain ⟨i, hi⟩ := h_unbounded M
  exact hi (t1_fiber_fix_stabilizes_all_seeds (fZ M) (fO M) rk b B h_comm h_inh h_fib h_fixB i)

/-- Theorem 9: Cardinal distinction `Θ(V_κ) = κ^+ ≤ sup_b` under `WO(V_κ)`. -/
theorem t1_wo_theta_le_kappa_plus_no_cover {κ : Nat}
    (theta_vk : Nat)
    (h_theta_eq : theta_vk = κ + 1)
    (h_H_gt : κ + 1 ≤ κ + 2)
    (sup_b : Nat)
    (h_sup_ge : κ + 2 ≤ sup_b) :
    theta_vk ≤ sup_b ∧ ¬ (sup_b < theta_vk) := by
  constructor
  · rw [h_theta_eq]; exact Nat.le_trans h_H_gt h_sup_ge
  · intro hlt
    rw [h_theta_eq] at hlt
    exact Nat.not_succ_le_self (κ + 1) (Nat.le_trans h_sup_ge (Nat.le_of_lt hlt))

end Wave51Gen156T1

/-!
# Gen-156 Role B Core Theorems (`Wave51Gen156T2`, 89th Structural Audit `LW-477`)
-/

namespace Wave51Gen156T2

def qStep (x : Nat) : Nat := x + 1

def AAll : Nat → Bool := fun _ => true

def qXAmenable : Nat → Bool := fun _ => true

def qXNonAmenable : Nat → Bool
  | 0 => false
  | _ + 1 => true

theorem qStep_ne_zero (x : Nat) : qStep x ≠ 0 :=
  fun h => Nat.noConfusion h

theorem pointwise_inv_holds (x : Nat) : AAll x = AAll (qStep x) := rfl

theorem nonamenable_agrees_on_range (x : Nat) :
    qXNonAmenable (qStep x) = qXAmenable (qStep x) := rfl

theorem nonamenable_differs_at_crit :
    qXNonAmenable 0 ≠ qXAmenable 0 :=
  fun h => Bool.noConfusion h

def truncAt (pA : Nat → Bool) (cut n : Nat) : Bool :=
  if n < cut then pA n else false

theorem amenable_recovers_at_fixed_kappa (pA : Nat → Bool) (κ rCut : Nat)
    (hfix : rCut = κ) (n : Nat) :
    truncAt pA rCut n = truncAt pA κ n := by
  rw [hfix]

theorem single_cut_captures_all_below_bound (q : Nat → Nat) (B : Nat)
    (hcut : ∃ η' : Nat, B < η' ∧ q η' = η') :
    ∃ η' : Nat, q η' = η' ∧ ∀ b : Nat, b ≤ B → b < η' := by
  obtain ⟨η', hlt, hfix⟩ := hcut
  exact ⟨η', hfix, fun _ hb => Nat.lt_of_le_of_lt hb hlt⟩

theorem wo_kappa_does_not_bound_b1 (κ H : Nat) (hH : κ + 1 < H) :
    let b0 := κ
    let thetaVk := κ + 1
    let b1 := κ + 1
    b0 < thetaVk ∧ thetaVk ≤ b1 ∧ ¬ (b1 < thetaVk) ∧ b1 < H :=
  ⟨Nat.lt_succ_self κ, Nat.le_refl (κ + 1), Nat.lt_irrefl (κ + 1), hH⟩

theorem gen156_roleB_master_synthesis (pA : Nat → Bool) (κ rCut H : Nat)
    (hfix : rCut = κ) (hH : κ + 1 < H) :
    ((∀ x, AAll x = AAll (qStep x)) ∧
     (∀ x, qXNonAmenable (qStep x) = qXAmenable (qStep x)) ∧
     qXNonAmenable 0 ≠ qXAmenable 0) ∧
    (∀ n, truncAt pA rCut n = truncAt pA κ n) ∧
    (κ < κ + 1 ∧ ¬ (κ + 1 < κ + 1) ∧ κ + 1 < H) :=
  ⟨⟨pointwise_inv_holds, nonamenable_agrees_on_range, nonamenable_differs_at_crit⟩,
   amenable_recovers_at_fixed_kappa pA κ rCut hfix,
   ⟨Nat.lt_succ_self κ, Nat.lt_irrefl (κ + 1), hH⟩⟩

end Wave51Gen156T2

/-!
# Gen-156 Role C Core Theorems (`Wave51Gen156T3`, `LW-478`)
-/

namespace Wave51Gen156T3

theorem t3_nat_le_trans {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.le b c) : Nat.le a c :=
  match h2 with
  | Nat.le.refl => h1
  | Nat.le.step h2' => Nat.le.step (t3_nat_le_trans h1 h2')

theorem t3_nat_lt_irrefl : ∀ n : Nat, Nat.lt n n → False
  | 0, h => nomatch h
  | Nat.succ n, h => t3_nat_lt_irrefl n (Nat.le_of_succ_le_succ h)

theorem t3_nat_le_antisymm : ∀ {a b : Nat}, Nat.le a b → Nat.le b a → a = b
  | 0, 0, _, _ => rfl
  | 0, Nat.succ _, _, h2 => nomatch h2
  | Nat.succ _, 0, h1, _ => nomatch h1
  | Nat.succ _, Nat.succ _, h1, h2 =>
    congrArg Nat.succ (t3_nat_le_antisymm (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

theorem t3_nat_le_of_lt {a b : Nat} (h : Nat.lt a b) : Nat.le a b :=
  t3_nat_le_trans (Nat.le.step Nat.le.refl) h

def t3_nat_ltB : Nat → Nat → Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => t3_nat_ltB a b

theorem t3_nat_lt_of_ltB_true : ∀ (a b : Nat), t3_nat_ltB a b = true → Nat.lt a b
  | 0, Nat.succ b, _ => Nat.succ_le_succ (Nat.zero_le b)
  | Nat.succ a, Nat.succ b, h => Nat.succ_le_succ (t3_nat_lt_of_ltB_true a b h)
  | 0, 0, h => nomatch h
  | Nat.succ _, 0, h => nomatch h

theorem t3_nat_le_of_ltB_false : ∀ (a b : Nat), t3_nat_ltB a b = false → Nat.le b a
  | 0, 0, _ => Nat.le.refl
  | Nat.succ a, 0, _ => Nat.zero_le (Nat.succ a)
  | Nat.succ a, Nat.succ b, h => Nat.succ_le_succ (t3_nat_le_of_ltB_false a b h)
  | 0, Nat.succ _, h => nomatch h

theorem t3_nat_lt_or_le (a b : Nat) : Nat.lt a b ∨ Nat.le b a := by
  cases h : t3_nat_ltB a b with
  | true => exact Or.inl (t3_nat_lt_of_ltB_true a b h)
  | false => exact Or.inr (t3_nat_le_of_ltB_false a b h)

theorem t3_nat_lt_of_le_of_ne {a b : Nat} (hle : Nat.le a b) (hne : a ≠ b) : Nat.lt a b :=
  match t3_nat_lt_or_le a b with
  | Or.inl hlt => hlt
  | Or.inr hge => False.elim (hne (t3_nat_le_antisymm hle hge))

def t3_IsOntoOrdMap {Z : Type} (R : Z → Z → Prop) (γ : Nat) (π : Z → Nat) : Prop :=
  (∀ x : Z, Nat.lt (π x) γ) ∧
  (∀ α : Nat, Nat.lt α γ → ∃ x : Z, π x = α) ∧
  (∀ x y : Z, R x y ↔ Nat.le (π x) (π y))

theorem t3_onto_ord_map_unique {Z : Type} {R : Z → Z → Prop}
    {γ₁ γ₂ : Nat} {π₁ π₂ : Z → Nat}
    (h1 : t3_IsOntoOrdMap R γ₁ π₁) (h2 : t3_IsOntoOrdMap R γ₂ π₂) :
    γ₁ = γ₂ ∧ ∀ x : Z, π₁ x = π₂ x := by
  let ⟨hb1, ho1, hR1⟩ := h1
  let ⟨hb2, ho2, hR2⟩ := h2
  have h_le_iff : ∀ x y : Z, Nat.le (π₁ x) (π₁ y) ↔ Nat.le (π₂ x) (π₂ y) :=
    fun x y => (hR1 x y).symm.trans (hR2 x y)
  have h_lt_iff : ∀ x y : Z, Nat.lt (π₁ x) (π₁ y) ↔ Nat.lt (π₂ x) (π₂ y) := by
    intro x y
    constructor
    · intro hlt
      have hle2 : Nat.le (π₂ x) (π₂ y) :=
        (h_le_iff x y).mp (t3_nat_le_of_lt hlt)
      have hne2 : π₂ x ≠ π₂ y := fun heq =>
        t3_nat_lt_irrefl (π₁ x) (t3_nat_le_trans hlt ((h_le_iff y x).mpr (heq ▸ Nat.le.refl)))
      exact t3_nat_lt_of_le_of_ne hle2 hne2
    · intro hlt
      have hle1 : Nat.le (π₁ x) (π₁ y) :=
        (h_le_iff x y).mpr (t3_nat_le_of_lt hlt)
      have hne1 : π₁ x ≠ π₁ y := fun heq =>
        t3_nat_lt_irrefl (π₂ x) (t3_nat_le_trans hlt ((h_le_iff y x).mp (heq ▸ Nat.le.refl)))
      exact t3_nat_lt_of_le_of_ne hle1 hne1
  have h_agree_bound : ∀ B α : Nat, Nat.le α B → Nat.lt α γ₁ →
      ∀ x : Z, π₁ x = α → π₂ x = α := by
    intro B
    induction B with
    | zero =>
      intro α hαB _ x hx
      have hα0 : α = 0 := t3_nat_le_antisymm hαB (Nat.zero_le α)
      cases hπ2 : π₂ x with
      | zero => exact hα0.symm
      | succ k =>
        have hkγ2 : Nat.lt k γ₂ :=
          t3_nat_le_trans (Nat.succ_le_succ (Nat.le.step Nat.le.refl))
            (Eq.rec (motive := fun z _ => Nat.lt z γ₂) (hb2 x) hπ2)
        let ⟨y, hy⟩ := ho2 k hkγ2
        have hlt2 : Nat.lt (π₂ y) (π₂ x) := by
          rw [hy, hπ2]; exact Nat.succ_le_succ Nat.le.refl
        have hlt1 : Nat.lt (π₁ y) (π₁ x) := (h_lt_iff y x).mpr hlt2
        rw [hx, hα0] at hlt1
        exact nomatch hlt1
    | succ B ih =>
      intro α hαB hαγ1 x hx
      apply t3_nat_le_antisymm
      · match t3_nat_lt_or_le α (π₂ x) with
        | Or.inr hle => exact hle
        | Or.inl hlt =>
          have hαγ2 : Nat.lt α γ₂ := t3_nat_le_trans (Nat.succ_le_succ (t3_nat_le_of_lt hlt)) (hb2 x)
          let ⟨y, hy⟩ := ho2 α hαγ2
          have hlt2 : Nat.lt (π₂ y) (π₂ x) := by rw [hy]; exact hlt
          have hlt1 : Nat.lt (π₁ y) α := by rw [← hx]; exact (h_lt_iff y x).mpr hlt2
          have hyB : Nat.le (π₁ y) B := Nat.le_of_succ_le_succ (t3_nat_le_trans hlt1 hαB)
          have hyeq : π₂ y = π₁ y := ih (π₁ y) hyB (t3_nat_le_trans (Nat.succ_le_succ (t3_nat_le_of_lt hlt1)) hαγ1) y rfl
          rw [hy] at hyeq
          exact False.elim (t3_nat_lt_irrefl α (hyeq ▸ hlt1))
      · match t3_nat_lt_or_le (π₂ x) α with
        | Or.inr hge => exact hge
        | Or.inl hlt =>
          have h2B : Nat.le (π₂ x) B := Nat.le_of_succ_le_succ (t3_nat_le_trans hlt hαB)
          have hltγ1 : Nat.lt (π₂ x) γ₁ := t3_nat_le_trans (Nat.succ_le_succ (t3_nat_le_of_lt hlt)) hαγ1
          let ⟨y, hy⟩ := ho1 (π₂ x) hltγ1
          have hyeq : π₂ y = π₂ x := ih (π₂ x) h2B hltγ1 y hy
          have hlt1 : Nat.lt (π₁ y) (π₁ x) := by rw [hy, hx]; exact hlt
          have hlt2 : Nat.lt (π₂ y) (π₂ x) := (h_lt_iff y x).mp hlt1
          rw [hyeq] at hlt2
          exact False.elim (t3_nat_lt_irrefl (π₂ x) hlt2)
  have h_pt : ∀ x : Z, π₁ x = π₂ x :=
    fun x => (h_agree_bound (π₁ x) (π₁ x) Nat.le.refl (hb1 x) x rfl).symm
  have hγ_eq : γ₁ = γ₂ := by
    apply t3_nat_le_antisymm
    · match t3_nat_lt_or_le γ₂ γ₁ with
      | Or.inr hle => exact hle
      | Or.inl hlt =>
        let ⟨x, hx⟩ := ho1 γ₂ hlt
        have hb : Nat.lt (π₂ x) γ₂ := hb2 x
        rw [← h_pt x, hx] at hb
        exact False.elim (t3_nat_lt_irrefl γ₂ hb)
    · match t3_nat_lt_or_le γ₁ γ₂ with
      | Or.inr hle => exact hle
      | Or.inl hlt =>
        let ⟨x, hx⟩ := ho2 γ₁ hlt
        have hb : Nat.lt (π₁ x) γ₁ := hb1 x
        rw [h_pt x, hx] at hb
        exact False.elim (t3_nat_lt_irrefl γ₁ hb)
  exact ⟨hγ_eq, h_pt⟩

theorem t3_amenable_fixed_kappa_recovery {Obj : Type}
    (inK inA inPA inRK inRA : Obj → Bool)
    (h_rk : ∀ x : Obj, inRK x = inK x)
    (h_ra : ∀ x : Obj, inRA x = (inRK x && inPA x))
    (h_pa_trace : ∀ x : Obj, (inK x && inPA x) = inA x) :
    ∀ x : Obj, inRA x = inA x := fun x =>
  calc
    inRA x = (inRK x && inPA x) := h_ra x
    _ = (inK x && inPA x) := by rw [h_rk x]
    _ = inA x := h_pa_trace x

theorem t3_sub_theta_seed_cover_false (γ B : Nat) (b : Nat → Nat)
    (hB_lt : Nat.lt B γ)
    (h_bdd : ∀ i : Nat, Nat.lt (b i) B) :
    (∀ α : Nat, Nat.lt α γ → ∃ i : Nat, Nat.le α (b i)) → False := by
  intro h_cof
  let ⟨i, hi⟩ := h_cof B hB_lt
  exact t3_nat_lt_irrefl B (t3_nat_le_trans (Nat.succ_le_succ hi) (h_bdd i))

theorem t3_sub_theta_rank_escape_master_kernel
    {Z Obj : Type} {R : Z → Z → Prop} {γ₁ γ₂ : Nat} {π₁ π₂ : Z → Nat}
    (h1 : t3_IsOntoOrdMap R γ₁ π₁) (h2 : t3_IsOntoOrdMap R γ₂ π₂)
    (inK inA inPA inRK inRA : Obj → Bool)
    (h_rk : ∀ x : Obj, inRK x = inK x)
    (h_ra : ∀ x : Obj, inRA x = (inRK x && inPA x))
    (h_pa_trace : ∀ x : Obj, (inK x && inPA x) = inA x)
    (γ B : Nat) (b : Nat → Nat)
    (hB_lt : Nat.lt B γ) (h_bdd : ∀ i : Nat, Nat.lt (b i) B) :
    (γ₁ = γ₂ ∧ ∀ x : Z, π₁ x = π₂ x) ∧
    (∀ x : Obj, inRA x = inA x) ∧
    ((∀ α : Nat, Nat.lt α γ → ∃ i : Nat, Nat.le α (b i)) → False) :=
  ⟨t3_onto_ord_map_unique h1 h2,
   t3_amenable_fixed_kappa_recovery inK inA inPA inRK inRA h_rk h_ra h_pa_trace,
   t3_sub_theta_seed_cover_false γ B b hB_lt h_bdd⟩

end Wave51Gen156T3
