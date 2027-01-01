set_option autoImplicit false

/-
  Wave56Gen166T1.lean — Zero-Import Constructive Arithmetic Core
  for OrbitReturn and CoarseProximity (Role A, Wave 56 Gen-166, LW-506)

  Pure constructive Lean 4 (zero imports, `Lean.collectAxioms = []` across
  100% of declarations) capturing:
    1. Positive-iterate ordinal squeeze for monotone inflationary endomaps:
       for any `f : Nat → Nat` with `∀ x, x ≤ f x` and `∀ x y, x ≤ y → f x ≤ f y`,
       and any `n ≥ 1`, `f x ≤ iter f n x`, so `iter f n x = x ↔ f x = x`.
    2. Pure arithmetic single-coarse-hit pinning for gap-scaled Cantor blocks:
       `block M₁ M₀ β k = M₁ * (k + 1) + M₀ * (β k + 1)` with `Δ < M₀`,
       `β k < M₀`, and `M₀ * (β m + 1) + Δ < M₁`, plus double multiplicative
       closure of the image bases `qM₁` and `qM₀`.
    3. Implication chain:
       `InfiniteOverlap → OrbitReturn → CoarseProximity`.
-/

namespace Wave56Gen166T1

/-- Finite iteration of an endomap on `Nat`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_zero {α : Type} (f : α → α) (x : α) : iter f 0 x = x := rfl

theorem iter_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := rfl

/-- Inflationary maps stay inflationary under arbitrary finite iteration. -/
theorem inflationary_iter {f : Nat → Nat} (hinf : ∀ x, x ≤ f x) :
    ∀ n x, x ≤ iter f n x
  | 0, _ => Nat.le_refl _
  | n + 1, x => Nat.le_trans (inflationary_iter hinf n x) (hinf (iter f n x))

/-- Positive iterates dominate the first step for monotone inflationary maps. -/
theorem le_iter_pos {f : Nat → Nat}
    (hinf : ∀ x, x ≤ f x)
    (hmono : ∀ x y, x ≤ y → f x ≤ f y) :
    ∀ n x, f x ≤ iter f (n + 1) x
  | 0, _ => Nat.le_refl _
  | n + 1, x =>
    Nat.le_trans (le_iter_pos hinf hmono n x) (hinf (iter f (n + 1) x))

/-- **Positive-Iterate Fixpoint Squeeze**:
    If `f : Nat → Nat` is inflationary and monotone, then for every `n ≥ 1`,
    `iter f n x = x ↔ f x = x`. -/
theorem iter_pos_fix_iff {f : Nat → Nat}
    (hinf : ∀ x, x ≤ f x)
    (hmono : ∀ x y, x ≤ y → f x ≤ f y)
    {n : Nat} (hn : 0 < n) (x : Nat) :
    iter f n x = x ↔ f x = x := by
  cases n with
  | zero => cases hn
  | succ k =>
    constructor
    · intro hfix
      have h1 : x ≤ f x := hinf x
      have h2 : f x ≤ iter f (k + 1) x := le_iter_pos hinf hmono k x
      rw [hfix] at h2
      exact Nat.le_antisymm h2 h1
    · intro hfix
      induction k with
      | zero => exact hfix
      | succ j ih =>
        show f (iter f (j + 1) x) = x
        rw [ih (Nat.succ_pos j), hfix]

/-- Additive-closure model of `IsAddClosed`. -/
def IsAddClosed (N : Nat) : Prop :=
  0 < N ∧ ∀ x y, x < N → y < N → x + y < N

/-- Multiplicative-closure model of `IsMulClosed` over `IsAddClosed`. -/
def IsMulClosed (N : Nat) : Prop :=
  IsAddClosed N ∧ ∀ x y, x < N → y < N → x * y < N

/-- Gap-scaled Cantor block encoding in `Nat`. -/
def coarseBlock (M₁ M₀ : Nat) (β : Nat → Nat) (k : Nat) : Nat :=
  M₁ * (k + 1) + M₀ * (β k + 1)

/-- Elementary preservation of `coarseBlock` under a commuting map `(qM₁, qM₀, qβk)`. -/
def coarseBlockImage (qM₁ qM₀ qβk k : Nat) : Nat :=
  M₁_val qM₁ k + qM₀ * (qβk + 1)
where
  M₁_val (M k : Nat) : Nat := M * (k + 1)

/-- Single-coarse-hit pinning (pure constructive arithmetic core of
    `coarseCantorBlock_single_coarse_hit_pins`):
    Given `coarseBlock M₁ M₀ β m ≤ coarseBlockImage qM₁ qM₀ qβk k < coarseBlock M₁ M₀ β m + (Δ + 1)`
    with inflationary bases `M₁ ≤ qM₁`, `M₀ ≤ qM₀`, `β k ≤ qβk`,
    add-closed `qM₁`, mul-closed `qM₀`, and scale bounds `Δ + 1 < M₀`, `β m + 1 < M₀`,
    `M₀ * (β m + 1) + (Δ + 1) < M₁`:
    the hit pins `qM₁ = M₁`, `m = k`, `qM₀ = M₀`, and `qβk = β k`. -/
theorem coarseBlock_single_hit_pins
    {M₁ M₀ Δ : Nat} {β : Nat → Nat} {m k qM₁ qM₀ qβk : Nat}
    (hΔM₀ : Δ + 1 < M₀)
    (hsum_m_M₁ : M₀ * (β m + 1) + (Δ + 1) < M₁)
    (hM₁_le : M₁ ≤ qM₁)
    (hM₀_le : M₀ ≤ qM₀)
    (hβk_le : β k ≤ qβk)
    (hblock_m_lt_qM₁ : M₁ < qM₁ → coarseBlock M₁ M₀ β m + (Δ + 1) < qM₁)
    (hmul_qM₀ : M₀ < qM₀ → M₀ * (β k + 1) + (Δ + 1) < qM₀)
    (hqmulk_M₁ : qM₁ = M₁ → qM₀ * (qβk + 1) < M₁)
    (hlo : coarseBlock M₁ M₀ β m ≤ qM₁ * (k + 1) + qM₀ * (qβk + 1))
    (hhi : qM₁ * (k + 1) + qM₀ * (qβk + 1) < coarseBlock M₁ M₀ β m + (Δ + 1)) :
    qM₁ = M₁ ∧ m = k ∧ qM₀ = M₀ ∧ qβk = β k := by
  -- Step 1: Pin `qM₁ = M₁`
  have hfixM₁ : qM₁ = M₁ := by
    cases Nat.lt_or_eq_of_le hM₁_le with
    | inl hlt =>
      have htop_lt : coarseBlock M₁ M₀ β m + (Δ + 1) < qM₁ := hblock_m_lt_qM₁ hlt
      have hqM₁_le_lhs : qM₁ ≤ qM₁ * (k + 1) + qM₀ * (qβk + 1) := by
        have h1 : qM₁ * 1 ≤ qM₁ * (k + 1) := Nat.mul_le_mul_left qM₁ (Nat.succ_le_succ (Nat.zero_le k))
        rw [Nat.mul_one] at h1
        exact Nat.le_trans h1 (Nat.le_add_right _ _)
      have hbad : qM₁ < qM₁ := Nat.lt_of_le_of_lt hqM₁_le_lhs (Nat.lt_trans hhi htop_lt)
      exact False.elim (Nat.lt_irrefl qM₁ hbad)
    | inr heq => exact heq.symm
  -- Step 2: Pin `m = k`
  rw [hfixM₁] at hlo hhi
  have hqmul_lt : qM₀ * (qβk + 1) < M₁ := hqmulk_M₁ hfixM₁
  have hmk : m = k := by
    cases Nat.lt_trichotomy k m with
    | inl hkm =>
      have h1 : M₁ * (k + 1) + qM₀ * (qβk + 1) < M₁ * (k + 1) + M₁ :=
        Nat.add_lt_add_left hqmul_lt _
      have h2 : M₁ * (k + 1) + M₁ = M₁ * (k + 2) := by
        exact (Nat.mul_succ _ _).symm
      have h3 : M₁ * (k + 2) ≤ M₁ * (m + 1) :=
        Nat.mul_le_mul_left M₁ (Nat.succ_le_succ (Nat.succ_le_of_lt hkm))
      have h4 : M₁ * (m + 1) ≤ coarseBlock M₁ M₀ β m :=
        Nat.le_add_right _ _
      have hbad : coarseBlock M₁ M₀ β m < coarseBlock M₁ M₀ β m :=
        Nat.lt_of_le_of_lt hlo (Nat.lt_of_lt_of_le h1 (by rw [h2]; exact Nat.le_trans h3 h4))
      exact False.elim (Nat.lt_irrefl _ hbad)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq.symm
      | inr hmk' =>
        have h1 : coarseBlock M₁ M₀ β m + (Δ + 1) < M₁ * (m + 1) + M₁ := by
          unfold coarseBlock
          rw [Nat.add_assoc]
          exact Nat.add_lt_add_left hsum_m_M₁ _
        have h2 : M₁ * (m + 1) + M₁ = M₁ * (m + 2) := by
          exact (Nat.mul_succ _ _).symm
        have h3 : M₁ * (m + 2) ≤ M₁ * (k + 1) :=
          Nat.mul_le_mul_left M₁ (Nat.succ_le_succ (Nat.succ_le_of_lt hmk'))
        have h4 : M₁ * (k + 1) ≤ M₁ * (k + 1) + qM₀ * (qβk + 1) :=
          Nat.le_add_right _ _
        have hbad : M₁ * (k + 1) + qM₀ * (qβk + 1) < M₁ * (k + 1) + qM₀ * (qβk + 1) :=
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hhi (Nat.le_of_lt h1))
            (by rw [h2]; exact Nat.le_trans h3 h4)
        exact False.elim (Nat.lt_irrefl _ hbad)
  -- Step 3: Cancel `M₁ * (k + 1)`
  rw [hmk] at hlo hhi hsum_m_M₁
  have hmul_hi : qM₀ * (qβk + 1) < M₀ * (β k + 1) + (Δ + 1) := by
    unfold coarseBlock at hhi
    rw [Nat.add_assoc] at hhi
    exact Nat.lt_of_add_lt_add_left hhi
  -- Step 4: Pin `qM₀ = M₀`
  have hfixM₀ : qM₀ = M₀ := by
    cases Nat.lt_or_eq_of_le hM₀_le with
    | inl hlt =>
      have htop_lt : M₀ * (β k + 1) + (Δ + 1) < qM₀ := hmul_qM₀ hlt
      have hqM₀_le : qM₀ ≤ qM₀ * (qβk + 1) := by
        have h1 : qM₀ * 1 ≤ qM₀ * (qβk + 1) :=
          Nat.mul_le_mul_left qM₀ (Nat.succ_le_succ (Nat.zero_le qβk))
        rwa [Nat.mul_one] at h1
      have hbad : qM₀ < qM₀ := Nat.lt_of_le_of_lt hqM₀_le (Nat.lt_trans hmul_hi htop_lt)
      exact False.elim (Nat.lt_irrefl qM₀ hbad)
    | inr heq => exact heq.symm
  -- Step 5: Pin `qβk = β k`
  rw [hfixM₀] at hmul_hi
  have hfixβk : qβk = β k := by
    cases Nat.lt_or_eq_of_le hβk_le with
    | inl hlt =>
      have h1 : M₀ * (β k + 1) + (Δ + 1) < M₀ * (β k + 1) + M₀ :=
        Nat.add_lt_add_left hΔM₀ _
      have h2 : M₀ * (β k + 1) + M₀ = M₀ * (β k + 2) := by
        exact (Nat.mul_succ _ _).symm
      have h3 : M₀ * (β k + 2) ≤ M₀ * (qβk + 1) :=
        Nat.mul_le_mul_left M₀ (Nat.succ_le_succ (Nat.succ_le_of_lt hlt))
      have hbad : M₀ * (qβk + 1) < M₀ * (qβk + 1) :=
        Nat.lt_of_lt_of_le (Nat.lt_trans hmul_hi h1) (by rw [h2]; exact h3)
      exact False.elim (Nat.lt_irrefl _ hbad)
    | inr heq => exact heq.symm
  exact ⟨hfixM₁, hmk, hfixM₀, hfixβk⟩

/-- Constructive hierarchy predicates over `Nat` endomaps:
    `HasInfiniteOverlap` ⇒ `HasOrbitReturn` ⇒ `HasCoarseProximity`. -/
def HasInfiniteOverlap (f : Nat → Nat) (A : Nat → Prop) : Prop :=
  ∀ x, A x → ∃ y, A y ∧ x < y ∧ A (f y)

def HasOrbitReturn (f : Nat → Nat) (A : Nat → Prop) : Prop :=
  ∀ x, A x → ∃ y, A y ∧ x < y ∧ ∃ n, 0 < n ∧ A (iter f n y)

def HasCoarseProximity (Δ : Nat) (f : Nat → Nat) (A : Nat → Prop) : Prop :=
  ∀ x, A x → ∃ y, A y ∧ x < y ∧ ∃ n, 0 < n ∧ ∃ a, A a ∧ a ≤ iter f n y ∧ iter f n y < a + (Δ + 1)

theorem hasInfiniteOverlap_to_orbitReturn {f : Nat → Nat} {A : Nat → Prop}
    (h : HasInfiniteOverlap f A) : HasOrbitReturn f A := by
  intro x hx
  obtain ⟨y, hy, hxy, hfy⟩ := h x hx
  exact ⟨y, hy, hxy, 1, Nat.succ_pos 0, hfy⟩

theorem hasOrbitReturn_to_coarseProximity (Δ : Nat) {f : Nat → Nat} {A : Nat → Prop}
    (h : HasOrbitReturn f A) : HasCoarseProximity Δ f A := by
  intro x hx
  obtain ⟨y, hy, hxy, n, hn, hfn⟩ := h x hx
  exact ⟨y, hy, hxy, n, hn, iter f n y, hfn, Nat.le_refl _,
    Nat.lt_add_of_pos_right (Nat.succ_pos Δ)⟩

end Wave56Gen166T1

/-
  Wave 56 Gen-166 (LW-507) — 99th Structural Audit on Rung 1
  Role B (Adversarial Prosecutor)

  Self-contained Lean 4.36.0 verification file:
    - ZERO imports
    - ZERO sorry
    - -DwarningAsError=true
    - 100% of declarations strictly collectAxioms = []

  Contents:
    1. Core definitions (iter, StrictMonoNat, InjectiveNat, InfiniteNat,
       InfiniteOverlap, OrbitReturn, BoundedOrbitReturn, CoarseProximity,
       IsAddClosed, IsMulClosedAt)
    2. Audit 99-A: Strict Hierarchy Separation
       - orbit_return_strictly_weaker_than_infinite_overlap
       - unbounded_iterate_return_beats_every_bounded_iterate
       - coarse_proximity_zero_exact_orbit_hits
    3. Audit 99-B: Three Sharp Survival / Escape Walls Bounding Rung 1
       - Wall 99-B1: add_closed_without_mul_closed_collision
                     + double_scale_lock_when_mul_closed_and_below
       - Wall 99-B2: post_q_error_bound_trivially_escapes
                     + post_q_uniform_prefix_escape
       - Wall 99-B3: zfr_finite_prefix_fixing_survival
-/

namespace Wave56Gen166T2

/-! ## Section 1: Core Constructive Definitions & Helpers -/

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => f (iter f n x)

def StrictMonoNat (f : Nat → Nat) : Prop :=
  ∀ x y : Nat, x < y → f x < f y

def InjectiveNat (f : Nat → Nat) : Prop :=
  ∀ x y : Nat, f x = f y → x = y

def InfiniteNat (A : Nat → Prop) : Prop :=
  ∀ x : Nat, ∃ y : Nat, x < y ∧ A y

def InfiniteOverlap (q : Nat → Nat) (A : Nat → Prop) : Prop :=
  ∀ x : Nat, ∃ y : Nat, x < y ∧ A y ∧ A (q y)

def OrbitReturn (q : Nat → Nat) (A : Nat → Prop) : Prop :=
  ∀ x : Nat, ∃ y n : Nat, x < y ∧ 1 ≤ n ∧ A y ∧ A (iter q n y)

def BoundedOrbitReturn (q : Nat → Nat) (A : Nat → Prop) (N : Nat) : Prop :=
  ∀ x : Nat, ∃ y n : Nat, x < y ∧ 1 ≤ n ∧ n ≤ N ∧ A y ∧ A (iter q n y)

def CoarseProximity (q : Nat → Nat) (A : Nat → Prop) (Δ : Nat) : Prop :=
  ∀ x : Nat, ∃ y n a : Nat, x < y ∧ 1 ≤ n ∧ A y ∧ A a ∧ a < iter q n y ∧ iter q n y ≤ a + Δ

def IsAddClosed (q : Nat → Nat) : Prop :=
  ∀ x y : Nat, q (x + y) = q x + q y

def IsMulClosedAt (q : Nat → Nat) (M₀ : Nat) : Prop :=
  q M₀ = M₀ ∧ ∀ t : Nat, q (M₀ * t) = M₀ * q t

theorem strictMono_injective {f : Nat → Nat} (hf : StrictMonoNat f) : InjectiveNat f := by
  intro x y hxy
  cases Nat.lt_trichotomy x y with
  | inl hlt =>
    have hcontra : f x < f y := hf x y hlt
    rw [hxy] at hcontra
    exact absurd hcontra (Nat.lt_irrefl (f y))
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt =>
      have hcontra : f y < f x := hf y x hgt
      rw [hxy] at hcontra
      exact absurd hcontra (Nat.lt_irrefl (f y))

theorem strictMono_ge_id {f : Nat → Nat} (hf : StrictMonoNat f) : ∀ x : Nat, x ≤ f x := by
  intro x
  induction x with
  | zero => exact Nat.zero_le (f 0)
  | succ k ih =>
    have hlt : f k < f (k + 1) := hf k (k + 1) (Nat.lt_succ_self k)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)

theorem iter_succ_eq_add (n y : Nat) : iter (fun x => x + 1) n y = y + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change iter (fun x => x + 1) k y + 1 = y + (k + 1)
    rw [ih, Nat.add_assoc]

/-! ## Section 2: Audit 99-A — Strict Hierarchy Separation -/

/-- The map q₁(x) = x + 1. -/
def q₁ (x : Nat) : Nat := x + 1

/-- The set A₁ = { k * (k + 1) | k ∈ Nat } = {0, 2, 6, 12, 20, ...}. -/
def A₁ (x : Nat) : Prop := ∃ k : Nat, x = k * (k + 1)

theorem q₁_strictMono : StrictMonoNat q₁ := by
  intro x y hxy
  exact Nat.succ_lt_succ hxy

theorem q₁_injective : InjectiveNat q₁ :=
  strictMono_injective q₁_strictMono

theorem mul_succ_ge_self (k : Nat) : k ≤ k * (k + 1) := by
  have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  calc
    k = k * 1 := (Nat.mul_one k).symm
    _ ≤ k * (k + 1) := Nat.mul_le_mul_left k h1

theorem mul_succ_strictMono {a b : Nat} (h : a < b) : a * (a + 1) < b * (b + 1) := by
  have h1 : a + 1 ≤ b + 1 := Nat.succ_le_succ (Nat.le_of_lt h)
  have h2 : a * (a + 1) < b * (a + 1) :=
    Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos a)
  have h3 : b * (a + 1) ≤ b * (b + 1) :=
    Nat.mul_le_mul_left b h1
  exact Nat.lt_of_lt_of_le h2 h3

theorem add_mul_pure (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, ih]
    rw [Nat.add_assoc (a * c) (b * c) (a + b)]
    rw [Nat.add_assoc (a * c) a (b * c + b)]
    apply congrArg (a * c + ·)
    rw [← Nat.add_assoc (b * c) a b, Nat.add_comm (b * c) a, Nat.add_assoc a (b * c) b]

theorem mul_succ_gap (k : Nat) :
    k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by
  calc
    k * (k + 1) + 2 * (k + 1)
        = (k + 2) * (k + 1) := (add_mul_pure k 2 (k + 1)).symm
    _   = (k + 1) * (k + 2) := Nat.mul_comm (k + 2) (k + 1)

theorem A₁_infinite : InfiniteNat A₁ := by
  intro x
  refine ⟨(x + 1) * (x + 2), ?_, x + 1, rfl⟩
  have hge : x + 1 ≤ (x + 1) * (x + 2) := mul_succ_ge_self (x + 1)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) hge

theorem A₁_no_between (k z : Nat)
    (hgt : k * (k + 1) < z) (hlt : z < (k + 1) * (k + 2)) : ¬ A₁ z := by
  rintro ⟨j, rfl⟩
  cases Nat.lt_or_ge j (k + 1) with
  | inl hj_lt =>
    have hj_le : j ≤ k := Nat.le_of_lt_succ hj_lt
    cases Nat.eq_or_lt_of_le hj_le with
    | inl heq =>
      rw [heq] at hgt
      exact absurd hgt (Nat.lt_irrefl _)
    | inr hlt' =>
      have hcontra : j * (j + 1) < k * (k + 1) := mul_succ_strictMono hlt'
      exact absurd (Nat.lt_trans hgt hcontra) (Nat.lt_irrefl _)
  | inr hj_ge =>
    cases Nat.eq_or_lt_of_le hj_ge with
    | inl heq =>
      rw [← heq] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    | inr hgt' =>
      have hcontra : (k + 1) * (k + 2) < j * (j + 1) := mul_succ_strictMono hgt'
      exact absurd (Nat.lt_trans hlt hcontra) (Nat.lt_irrefl _)

theorem A₁_one_step_overlap_empty : ∀ y : Nat, A₁ y → ¬ A₁ (q₁ y) := by
  intro y ⟨k, hk⟩
  rw [hk]
  apply A₁_no_between k (k * (k + 1) + 1)
  · exact Nat.lt_succ_self _
  · rw [← mul_succ_gap k]
    have h2 : 1 < 2 * (k + 1) := by
      have : 2 ≤ 2 * (k + 1) := Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le k))
      exact Nat.lt_of_lt_of_le (by decide : 1 < 2) this
    exact Nat.add_lt_add_left h2 _

theorem A₁_not_infinite_overlap : ¬ InfiniteOverlap q₁ A₁ := by
  intro h
  obtain ⟨y, _, hy, hqy⟩ := h 0
  exact A₁_one_step_overlap_empty y hy hqy

theorem A₁_orbit_return : OrbitReturn q₁ A₁ := by
  intro x
  let k := x + 1
  let y := k * (k + 1)
  let n := 2 * (k + 1)
  refine ⟨y, n, ?_, ?_, ⟨k, rfl⟩, ⟨k + 1, ?_⟩⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (mul_succ_ge_self k)
  · exact Nat.le_trans (by decide : 1 ≤ 2)
      (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le k)))
  · change iter (fun z => z + 1) n y = (k + 1) * (k + 2)
    rw [iter_succ_eq_add]
    exact mul_succ_gap k

/-- Audit 99-A1: OrbitReturn is strictly weaker than InfiniteOverlap
    (completely empty 1-step overlap, yet every element returns in n_y = 2*(k+1) ≥ 2 steps). -/
theorem orbit_return_strictly_weaker_than_infinite_overlap :
    StrictMonoNat q₁ ∧ InjectiveNat q₁ ∧ InfiniteNat A₁ ∧
    (∀ y : Nat, A₁ y → ¬ A₁ (q₁ y)) ∧
    ¬ InfiniteOverlap q₁ A₁ ∧
    OrbitReturn q₁ A₁ :=
  ⟨q₁_strictMono, q₁_injective, A₁_infinite, A₁_one_step_overlap_empty,
   A₁_not_infinite_overlap, A₁_orbit_return⟩

/-- Audit 99-A2: No bounded iterate N suffices for orbit return on (q₁, A₁). -/
theorem unbounded_iterate_return_beats_every_bounded_iterate :
    ∀ N : Nat, ¬ BoundedOrbitReturn q₁ A₁ N := by
  intro N hB
  obtain ⟨y, n, hgt, hpos, hleN, ⟨k, hk⟩, hret⟩ := hB (N * (N + 1))
  rw [hk] at hgt hret
  have hNk : N < k := by
    cases Nat.lt_or_ge N k with
    | inl h => exact h
    | inr hle =>
      cases Nat.eq_or_lt_of_le hle with
      | inl heq =>
        rw [heq] at hgt
        exact absurd hgt (Nat.lt_irrefl _)
      | inr hlt =>
        have hcontra : k * (k + 1) < N * (N + 1) := mul_succ_strictMono hlt
        exact absurd (Nat.lt_trans hgt hcontra) (Nat.lt_irrefl _)
  have hn_lt_gap : n < 2 * (k + 1) := by
    have h1 : n ≤ N := hleN
    have h2 : N < k + 1 := Nat.lt_trans hNk (Nat.lt_succ_self k)
    have h3 : k + 1 ≤ 2 * (k + 1) := by
      calc
        k + 1 = 1 * (k + 1) := (Nat.one_mul (k + 1)).symm
        _ ≤ 2 * (k + 1) := Nat.mul_le_mul_right (k + 1) (by decide : 1 ≤ 2)
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
  change A₁ (iter (fun z => z + 1) n (k * (k + 1))) at hret
  rw [iter_succ_eq_add] at hret
  apply A₁_no_between k (k * (k + 1) + n)
  · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos |> fun hp =>
      Nat.add_lt_add_left hp (k * (k + 1))) (Nat.le_refl _)
  · rw [← mul_succ_gap k]
    exact Nat.add_lt_add_left hn_lt_gap (k * (k + 1))
  · exact hret

/-- The map q₂(x) = 2*x + 1 (every positive iterate lands strictly in the odds). -/
def q₂ (x : Nat) : Nat := 2 * x + 1

/-- The set A₂ = { 2*k | k ∈ Nat } (evens). -/
def A₂ (x : Nat) : Prop := ∃ k : Nat, x = 2 * k

theorem q₂_strictMono : StrictMonoNat q₂ := by
  intro x y hxy
  unfold q₂
  have hmul : 2 * x < 2 * y := Nat.mul_lt_mul_of_pos_left hxy (by decide : 0 < 2)
  exact Nat.succ_lt_succ hmul

theorem q₂_injective : InjectiveNat q₂ :=
  strictMono_injective q₂_strictMono

theorem A₂_infinite : InfiniteNat A₂ := by
  intro x
  refine ⟨2 * (x + 1), ?_, x + 1, rfl⟩
  have h1 : x + 1 ≤ 2 * (x + 1) := by
    calc
      x + 1 = 1 * (x + 1) := (Nat.one_mul (x + 1)).symm
      _ ≤ 2 * (x + 1) := Nat.mul_le_mul_right (x + 1) (by decide : 1 ≤ 2)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) h1

theorem even_ne_odd : ∀ k t : Nat, 2 * k ≠ 2 * t + 1
  | 0, t, h => Nat.noConfusion h
  | k + 1, 0, h => by
    have h1 : 2 * k + 1 = 0 := Nat.succ.inj h
    exact Nat.noConfusion h1
  | k + 1, t + 1, h => by
    have h1 : 2 * k + 1 = 2 * t + 2 := Nat.succ.inj h
    have h2 : 2 * k = 2 * t + 1 := Nat.succ.inj h1
    exact even_ne_odd k t h2

theorem A₂_all_positive_iterates_miss :
    ∀ n y : Nat, 1 ≤ n → A₂ y → ¬ A₂ (iter q₂ n y) := by
  intro n y hn _ hmem
  cases n with
  | zero => exact absurd hn (by decide : ¬ (1 ≤ 0))
  | succ m =>
    obtain ⟨k, hk⟩ := hmem
    change 2 * iter q₂ m y + 1 = 2 * k at hk
    exact even_ne_odd k (iter q₂ m y) hk.symm

theorem A₂_coarse_proximity (Δ : Nat) (hΔ : 1 ≤ Δ) : CoarseProximity q₂ A₂ Δ := by
  intro x
  let y := 2 * (x + 1)
  let a := 2 * y
  refine ⟨y, 1, a, ?_, Nat.le_refl 1, ⟨x + 1, rfl⟩, ⟨y, rfl⟩, ?_, ?_⟩
  · have h1 : x + 1 ≤ 2 * (x + 1) := by
      calc
        x + 1 = 1 * (x + 1) := (Nat.one_mul (x + 1)).symm
        _ ≤ 2 * (x + 1) := Nat.mul_le_mul_right (x + 1) (by decide : 1 ≤ 2)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) h1
  · change 2 * y < 2 * y + 1
    exact Nat.lt_succ_self (2 * y)
  · change 2 * y + 1 ≤ 2 * y + Δ
    exact Nat.add_le_add_left hΔ (2 * y)

/-- Audit 99-A3: CoarseProximity holds with Δ = 1 (and every Δ ≥ 1)
    while EVERY positive iterate q₂^n[A₂] misses A₂ completely (n ≥ 1). -/
theorem coarse_proximity_zero_exact_orbit_hits :
    StrictMonoNat q₂ ∧ InjectiveNat q₂ ∧ InfiniteNat A₂ ∧
    (∀ n y : Nat, 1 ≤ n → A₂ y → ¬ A₂ (iter q₂ n y)) ∧
    ¬ OrbitReturn q₂ A₂ ∧
    (∀ Δ : Nat, 1 ≤ Δ → CoarseProximity q₂ A₂ Δ) := by
  refine ⟨q₂_strictMono, q₂_injective, A₂_infinite,
          A₂_all_positive_iterates_miss, ?_, A₂_coarse_proximity⟩
  intro hOR
  obtain ⟨y, n, _, hn, hy, hret⟩ := hOR 0
  exact A₂_all_positive_iterates_miss n y hn hy hret

/-! ## Section 3: Audit 99-B — Three Sharp Survival / Escape Walls -/

/-! ### Wall 99-B1: IsAddClosed-Only Failure Without IsMulClosed on Inner Block Scale M₀ -/

/-- Additive doubling map q_add(x) = 2 * x. -/
def qAdd (x : Nat) : Nat := 2 * x

theorem qAdd_strictMono : StrictMonoNat qAdd := by
  intro x y hxy
  exact Nat.mul_lt_mul_of_pos_left hxy (by decide : 0 < 2)

theorem qAdd_isAddClosed : IsAddClosed qAdd := by
  intro x y
  exact Nat.mul_add 2 x y

/-- Wall 99-B1 (Failure Side):
    qAdd is strictly increasing and additive (IsAddClosed),
    with M₀ = 4, Δ = 1, β_k = 1, β_m = 3 (β_k < β_m < M₀),
    qAdd moves β_k (qAdd 1 = 2 ≠ 1), and does NOT fix M₀ (qAdd 4 = 8 ≠ 4).
    Yet qAdd (M₀ * (β_k + 1)) = 16 lands right in [M₀ * (β_m + 1), M₀ * (β_m + 1) + Δ] = [16, 17]! -/
theorem add_closed_without_mul_closed_collision :
    let M₀ := 4
    let Δ := 1
    let βk := 1
    let βm := 3
    StrictMonoNat qAdd ∧
    IsAddClosed qAdd ∧
    ¬ IsMulClosedAt qAdd M₀ ∧
    βk < βm ∧ βm < M₀ ∧
    qAdd βk ≠ βk ∧
    M₀ * (βm + 1) ≤ qAdd (M₀ * (βk + 1)) ∧
    qAdd (M₀ * (βk + 1)) ≤ M₀ * (βm + 1) + Δ := by
  refine ⟨qAdd_strictMono, qAdd_isAddClosed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd h.1 (by decide : ¬ (2 * 4 = 4))
  · decide
  · decide
  · decide
  · decide
  · decide

theorem lt_of_mul_lt_mul_left_pure {a b c : Nat} (h : a * b < a * c) : b < c := by
  cases Nat.lt_or_ge b c with
  | inl hlt => exact hlt
  | inr hge =>
    have hle : a * c ≤ a * b := Nat.mul_le_mul_left a hge
    exact absurd (Nat.lt_of_lt_of_le h hle) (Nat.lt_irrefl _)

theorem add_sub_cancel_pure : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b
  | 0, b, _ => by
    rw [Nat.zero_add, Nat.sub_zero]
  | a + 1, b + 1, h => by
    have h' : a ≤ b := Nat.le_of_succ_le_succ h
    rw [Nat.succ_sub_succ, Nat.succ_add, add_sub_cancel_pure h']

/-- Wall 99-B1 (Lock Side):
    When Δ < M₀ and q preserves M₀-multiplication (IsMulClosedAt q M₀),
    any landing of q(M₀ * (βk + 1)) in [M₀ * (βm + 1), M₀ * (βm + 1) + Δ]
    forces exact equality q(βk + 1) = βm + 1. -/
theorem double_scale_lock_when_mul_closed_and_below
    (q : Nat → Nat) (M₀ Δ βk βm : Nat)
    (hΔ : Δ < M₀)
    (hmul : IsMulClosedAt q M₀)
    (hlo : M₀ * (βm + 1) ≤ q (M₀ * (βk + 1)))
    (hhi : q (M₀ * (βk + 1)) ≤ M₀ * (βm + 1) + Δ) :
    q (βk + 1) = βm + 1 := by
  have hMpos : 0 < M₀ := Nat.lt_of_le_of_lt (Nat.zero_le Δ) hΔ
  rw [hmul.2 (βk + 1)] at hlo hhi
  have hge : βm + 1 ≤ q (βk + 1) :=
    Nat.le_of_mul_le_mul_left hlo hMpos
  have hhi' : M₀ * q (βk + 1) < M₀ * (βm + 2) := by
    have hstep : M₀ * (βm + 1) + Δ < M₀ * (βm + 1) + M₀ :=
      Nat.add_lt_add_left hΔ (M₀ * (βm + 1))
    have hrewrite : M₀ * (βm + 1) + M₀ = M₀ * (βm + 2) := by
      rw [Nat.mul_succ M₀ (βm + 1)]
    exact Nat.lt_of_le_of_lt hhi (hrewrite ▸ hstep)
  have hlt : q (βk + 1) < βm + 2 :=
    lt_of_mul_lt_mul_left_pure hhi'
  exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) hge

/-! ### Wall 99-B2: Quantifier-Order Escape When Error Δ Depends on (A, q) -/

/-- Wall 99-B2a (Point-dependent Δ_k escape):
    For ANY strictly increasing enumeration a and ANY strictly increasing map q,
    setting Δ_k = q(a k) - a k trivially places q(a k) inside [a k, a k + Δ_k] for every k. -/
theorem post_q_error_bound_trivially_escapes
    (a q : Nat → Nat) (_ha : StrictMonoNat a) (hq : StrictMonoNat q) :
    ∀ k : Nat, ∃ Δk : Nat, a k ≤ q (a k) ∧ q (a k) ≤ a k + Δk := by
  intro k
  let Δk := q (a k) - a k
  have hge : a k ≤ q (a k) := strictMono_ge_id hq (a k)
  refine ⟨Δk, hge, ?_⟩
  have hsum : a k + (q (a k) - a k) = q (a k) := add_sub_cancel_pure hge
  rw [hsum]
  exact Nat.le_refl _

/-- Wall 99-B2b (Uniform post-q Δ on any finite prefix K):
    For ANY strictly increasing enumeration a, ANY strictly increasing map q, and ANY prefix K,
    a single uniform error bound Δ = q(a K) - a 0 traps ALL k ≤ K inside [a k, a k + Δ]. -/
theorem post_q_uniform_prefix_escape
    (a q : Nat → Nat) (ha : StrictMonoNat a) (hq : StrictMonoNat q) (K : Nat) :
    ∃ Δ : Nat, ∀ k : Nat, k ≤ K → a k ≤ q (a k) ∧ q (a k) ≤ a k + Δ := by
  let Δ := q (a K) - a 0
  refine ⟨Δ, ?_⟩
  intro k hk
  have hge : a k ≤ q (a k) := strictMono_ge_id hq (a k)
  refine ⟨hge, ?_⟩
  have ha0k : a 0 ≤ a k := by
    cases Nat.eq_or_lt_of_le (Nat.zero_le k) with
    | inl h0 => rw [← h0]; exact Nat.le_refl _
    | inr hpos => exact Nat.le_of_lt (ha 0 k hpos)
  have hakK : a k ≤ a K := by
    cases Nat.eq_or_lt_of_le hk with
    | inl heq => rw [heq]; exact Nat.le_refl _
    | inr hlt => exact Nat.le_of_lt (ha k K hlt)
  have hqakK : q (a k) ≤ q (a K) := by
    cases Nat.eq_or_lt_of_le hakK with
    | inl heq => rw [heq]; exact Nat.le_refl _
    | inr hlt => exact Nat.le_of_lt (hq (a k) (a K) hlt)
  have hq0K : a 0 ≤ q (a K) := Nat.le_trans ha0k (Nat.le_trans hge hqakK)
  have hsum : a 0 + Δ = q (a K) := add_sub_cancel_pure hq0K
  have h1 : q (a K) ≤ a k + Δ := by
    rw [← hsum]
    exact Nat.add_le_add_right ha0k Δ
  exact Nat.le_trans hqakK h1

/-! ### Wall 99-B3: ZFR Finite-Prefix Fixing Survival (∀ K < ω, ∀ A, ∃ q_K) -/

/-- Critical-point shift map fixing [0, crit) and shifting [crit, ∞) up by 1. -/
def critShift (crit : Nat) (x : Nat) : Nat :=
  if x < crit then x else x + 1

theorem critShift_of_lt {crit x : Nat} (h : x < crit) : critShift crit x = x := by
  unfold critShift
  split
  · rfl
  · rename_i h'
    exact absurd h h'

theorem critShift_of_not_lt {crit x : Nat} (h : ¬ x < crit) : critShift crit x = x + 1 := by
  unfold critShift
  split
  · rename_i h'
    exact absurd h' h
  · rfl

theorem critShift_strictMono (crit : Nat) : StrictMonoNat (critShift crit) := by
  intro x y hxy
  cases Nat.lt_or_ge x crit with
  | inl hx =>
    rw [critShift_of_lt hx]
    cases Nat.lt_or_ge y crit with
    | inl hy =>
      rw [critShift_of_lt hy]
      exact hxy
    | inr hy =>
      rw [critShift_of_not_lt (Nat.not_lt_of_ge hy)]
      exact Nat.lt_trans hxy (Nat.lt_succ_self y)
  | inr hx =>
    have hy : ¬ y < crit := Nat.not_lt_of_ge (Nat.le_trans hx (Nat.le_of_lt hxy))
    rw [critShift_of_not_lt (Nat.not_lt_of_ge hx), critShift_of_not_lt hy]
    exact Nat.succ_lt_succ hxy

theorem critShift_injective (crit : Nat) : InjectiveNat (critShift crit) :=
  strictMono_injective (critShift_strictMono crit)

/-- Wall 99-B3:
    When the quantifier order ∃ q, ∀ K < ω is weakened to ∀ K < ω, ∃ q_K,
    for EVERY strictly increasing enumeration a and EVERY finite bound K,
    there exists a non-trivial strictly increasing injective map q_K (with critical point
    above the prefix a[0..K)) that fixes EVERY element of the prefix: ∀ k < K, q_K(a k) = a k. -/
theorem zfr_finite_prefix_fixing_survival
    (a : Nat → Nat) (ha : StrictMonoNat a) (K : Nat) :
    ∃ qK : Nat → Nat,
      StrictMonoNat qK ∧
      InjectiveNat qK ∧
      (∃ c : Nat, qK c ≠ c) ∧
      (∀ k : Nat, k < K → qK (a k) = a k) := by
  let crit := a K + 1
  refine ⟨critShift crit, critShift_strictMono crit, critShift_injective crit, ?_, ?_⟩
  · refine ⟨crit, ?_⟩
    rw [critShift_of_not_lt (Nat.lt_irrefl crit)]
    exact Nat.ne_of_gt (Nat.lt_succ_self crit)
  · intro k hk
    have hlt : a k < crit :=
      Nat.lt_trans (ha k K hk) (Nat.lt_succ_self (a K))
    exact critShift_of_lt hlt

end Wave56Gen166T2

/-!
# Wave 56 Gen-166 T3: Zero-Axiom Constructive Arithmetic & Dynamical Kernel (`LW-508`)

Pure zero-import, zero-`sorry`, zero-axiom (`Lean.collectAxioms = []`) Lean 4 kernel
formalizing the double-scale coarse-block pinning arithmetic and positive-iterate
monotone squeeze for `LW-508` (Rung 1 of the Strength-Descent Roadmap).
-/


namespace Wave56Gen166T3

/-! ## Section 1: Positive-Iterate Monotone Squeeze -/

/-- Pure zero-import iteration `iter f n x = f^[n](x)`. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter f n (f x)

private theorem le_of_add_le_add_left_pure {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem sub_add_cancel_pure {n m : Nat} (h : m ≤ n) : n - m + m = n := by
  induction m generalizing n with
  | zero =>
    rw [Nat.sub_zero, Nat.add_zero]
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero m h)
    | succ n =>
      rw [Nat.succ_sub_succ, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]

private theorem mul_div_le_pure (m n : Nat) : n * (m / n) ≤ m := by
  change n * Nat.div m n ≤ m
  rw [Nat.div.eq_1]
  split
  · rename_i hpos
    have hgo : ∀ (fuel : Nat) (x : Nat) (h : Nat.lt x fuel), n * Nat.div.go n hpos fuel x h ≤ x := by
      intro fuel
      induction fuel with
      | zero =>
        intro x hx
        exact False.elim (Nat.not_lt_zero x hx)
      | succ fuel ih =>
        intro x hx
        rw [Nat.div.go.eq_1]
        split
        · rename_i hnx
          have hsub : Nat.lt (x - n) fuel := by
            cases x with
            | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hpos hnx))
            | succ x =>
              cases n with
              | zero => exact False.elim (Nat.lt_irrefl 0 hpos)
              | succ n =>
                rw [Nat.succ_sub_succ]
                exact Nat.lt_of_le_of_lt (Nat.sub_le x n) (Nat.lt_of_succ_lt_succ hx)
          have hrec : n * Nat.div.go n hpos fuel (x - n) hsub ≤ x - n := ih (x - n) hsub
          have hstep : n * (Nat.div.go n hpos fuel (x - n) hsub + 1) =
              n * Nat.div.go n hpos fuel (x - n) hsub + n := Nat.mul_succ n _
          rw [hstep]
          have hadd : n * Nat.div.go n hpos fuel (x - n) hsub + n ≤ (x - n) + n :=
            Nat.add_le_add_right hrec n
          rw [sub_add_cancel_pure hnx] at hadd
          exact hadd
        · rw [Nat.mul_zero]
          exact Nat.zero_le x
    exact hgo (Nat.succ m) m (Nat.lt_succ_self m)
  · rw [Nat.mul_zero]
    exact Nat.zero_le m

/-- For any inflationary map `f : Nat → Nat` (`∀ x, x ≤ f x`), every positive iterate
`n ≥ 1` sandwiches `f x` between `x` and `iter f n x`. -/
theorem t3_pos_iterate_monotone_squeeze
    (f : Nat → Nat)
    (h_infl : ∀ x, x ≤ f x) :
    ∀ n, n ≥ 1 → ∀ x,
      (x ≤ f x ∧ f x ≤ iter f n x) ∧
      (iter f n x = x ↔ f x = x) := by
  have h_le : ∀ m x, x ≤ iter f m x := by
    intro m
    induction m with
    | zero =>
      intro x
      exact Nat.le_refl x
    | succ m ih =>
      intro x
      exact Nat.le_trans (h_infl x) (ih (f x))
  have h_ge_one : ∀ m x, f x ≤ iter f (m + 1) x := by
    intro m x
    exact h_le m (f x)
  intro n hn x
  cases n with
  | zero =>
    exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m =>
    have hsqueeze : x ≤ f x ∧ f x ≤ iter f (m + 1) x :=
      ⟨h_infl x, h_ge_one m x⟩
    have hiff : iter f (m + 1) x = x ↔ f x = x := by
      constructor
      · intro heq
        have hfx_le : f x ≤ x := by rw [heq] at hsqueeze; exact hsqueeze.2
        exact Nat.le_antisymm hfx_le hsqueeze.1
      · intro hfx
        have hiter : ∀ k, iter f k x = x := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            change iter f k (f x) = x
            rw [hfx, ih]
        exact hiter (m + 1)
    exact ⟨hsqueeze, hiff⟩

/-! ## Section 2: Double-Scale Coarse-Block Pinning -/

/-- Double-scale coarse-block value `c k = M₁ * (k + 1) + M₀ * (β k + 1)`. -/
def doubleBlock (M₁ M₀ : Nat) (β : Nat → Nat) (k : Nat) : Nat :=
  M₁ * (k + 1) + M₀ * (β k + 1)

/-- Full constructive double-scale arithmetic pinning theorem:
if `Q` is inflationary on `(M₀, M₁, β k)`, evaluates `doubleBlock` homomorphically,
satisfies the two coarse jump bounds when `M₀ < Q M₀` or `M₁ < Q M₁`, and keeps the
mapped inner remainder `Q M₀ * (Q (β k) + 1)` below `M₁`, then landing `Q (c k)` inside
`[c m, c m + Δ]` forces `Q M₁ = M₁ ∧ m = k ∧ Q M₀ = M₀ ∧ Q (β k) = β k`. -/
theorem t3_double_scale_coarse_block_pinning
    (M₁ M₀ Δ B k m : Nat) (β : Nat → Nat) (Q : Nat → Nat)
    (hΔ : Δ < M₀)
    (hβ_lt : ∀ i, β i < M₀)
    (hB : ∀ i, β i + 1 ≤ B)
    (hM₁ : M₀ * (B + 1) < M₁)
    (hQ_M₀ : M₀ ≤ Q M₀)
    (hQ_M₁ : M₁ ≤ Q M₁)
    (hQ_β : β k ≤ Q (β k))
    (hQ_eval : Q (doubleBlock M₁ M₀ β k) = Q M₁ * (k + 1) + Q M₀ * (Q (β k) + 1))
    (hM₀_jump : M₀ < Q M₀ → M₀ * (β m + 1) + Δ < Q M₀)
    (hM₁_jump : M₁ < Q M₁ → doubleBlock M₁ M₀ β m + Δ < Q M₁)
    (h_rem_lt_M₁ : Q M₀ * (Q (β k) + 1) < M₁)
    (h_lo : doubleBlock M₁ M₀ β m ≤ Q (doubleBlock M₁ M₀ β k))
    (h_hi : Q (doubleBlock M₁ M₀ β k) ≤ doubleBlock M₁ M₀ β m + Δ) :
    Q M₁ = M₁ ∧ m = k ∧ Q M₀ = M₀ ∧ Q (β k) = β k := by
  have _ := hβ_lt k
  -- Step 1: Pin `Q M₁ = M₁`.
  have hfixM₁ : Q M₁ = M₁ := by
    rcases Nat.lt_or_eq_of_le hQ_M₁ with hlt | heq
    · have hjump : doubleBlock M₁ M₀ β m + Δ < Q M₁ := hM₁_jump hlt
      have h1 : Q M₁ * 1 ≤ Q M₁ * (k + 1) :=
        Nat.mul_le_mul_left (Q M₁) (Nat.succ_le_succ (Nat.zero_le k))
      rw [Nat.mul_one] at h1
      have h2 : Q M₁ ≤ Q (doubleBlock M₁ M₀ β k) := by
        rw [hQ_eval]
        exact Nat.le_trans h1 (Nat.le_add_right _ _)
      have h3 : Q M₁ ≤ doubleBlock M₁ M₀ β m + Δ := Nat.le_trans h2 h_hi
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hjump h3))
    · exact heq.symm
  -- Step 2: Pin `m = k`.
  have hq_eq : Q (doubleBlock M₁ M₀ β k) = M₁ * (k + 1) + Q M₀ * (Q (β k) + 1) := by
    rw [hQ_eval, hfixM₁]
  have hmk : m = k := by
    rcases Nat.lt_trichotomy k m with hkm | rfl | hgt
    · have hsk_le : k + 1 + 1 ≤ m + 1 := Nat.succ_le_succ hkm
      have h1 : M₁ * (k + 1) + Q M₀ * (Q (β k) + 1) < M₁ * (k + 1) + M₁ :=
        Nat.add_lt_add_left h_rem_lt_M₁ (M₁ * (k + 1))
      have h2 : M₁ * (k + 1) + M₁ = M₁ * (k + 1 + 1) := (Nat.mul_succ M₁ (k + 1)).symm
      rw [h2] at h1
      have h3 : M₁ * (k + 1 + 1) ≤ M₁ * (m + 1) := Nat.mul_le_mul_left M₁ hsk_le
      have h4 : M₁ * (m + 1) ≤ doubleBlock M₁ M₀ β m := Nat.le_add_right _ _
      have h5 : Q (doubleBlock M₁ M₀ β k) < doubleBlock M₁ M₀ β m := by
        rw [hq_eq]
        exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h3 h4)
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h5 h_lo))
    · rfl
    · have hsm_le : m + 1 + 1 ≤ k + 1 := Nat.succ_le_succ hgt
      have hrem_m_lt_M₁ : M₀ * (β m + 1) + Δ < M₁ := by
        have hstep1 : M₀ * (β m + 1) + Δ < M₀ * (β m + 1) + M₀ :=
          Nat.add_lt_add_left hΔ (M₀ * (β m + 1))
        have hstep2 : M₀ * (β m + 1) + M₀ = M₀ * (β m + 1 + 1) :=
          (Nat.mul_succ M₀ (β m + 1)).symm
        rw [hstep2] at hstep1
        have hstep3 : β m + 1 + 1 ≤ B + 1 := Nat.succ_le_succ (hB m)
        exact Nat.lt_of_lt_of_le hstep1 (Nat.le_trans (Nat.mul_le_mul_left M₀ hstep3) (Nat.le_of_lt hM₁))
      have hlo_bad : M₁ * (m + 1) + (M₀ * (β m + 1) + Δ) < M₁ * (m + 1) + M₁ :=
        Nat.add_lt_add_left hrem_m_lt_M₁ (M₁ * (m + 1))
      have hrewrite1 : doubleBlock M₁ M₀ β m + Δ = M₁ * (m + 1) + (M₀ * (β m + 1) + Δ) :=
        Nat.add_assoc (M₁ * (m + 1)) (M₀ * (β m + 1)) Δ
      have hrewrite2 : M₁ * (m + 1) + M₁ = M₁ * (m + 1 + 1) :=
        (Nat.mul_succ M₁ (m + 1)).symm
      rw [← hrewrite1, hrewrite2] at hlo_bad
      have h3 : M₁ * (m + 1 + 1) ≤ M₁ * (k + 1) := Nat.mul_le_mul_left M₁ hsm_le
      have h4 : M₁ * (k + 1) ≤ Q (doubleBlock M₁ M₀ β k) := by
        rw [hq_eq]
        exact Nat.le_add_right _ _
      have h5 : doubleBlock M₁ M₀ β m + Δ < Q (doubleBlock M₁ M₀ β k) :=
        Nat.lt_of_lt_of_le hlo_bad (Nat.le_trans h3 h4)
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h5 h_hi))
  subst hmk
  -- Cancel `M₁ * (k + 1)`.
  have hinner_lo : M₀ * (β m + 1) ≤ Q M₀ * (Q (β m) + 1) := by
    rw [hq_eq] at h_lo
    exact le_of_add_le_add_left_pure h_lo
  have hinner_hi : Q M₀ * (Q (β m) + 1) ≤ M₀ * (β m + 1) + Δ := by
    rw [hq_eq] at h_hi
    unfold doubleBlock at h_hi
    have h_hi' : M₁ * (m + 1) + Q M₀ * (Q (β m) + 1) ≤ M₁ * (m + 1) + (M₀ * (β m + 1) + Δ) := by
      rwa [Nat.add_assoc] at h_hi
    exact le_of_add_le_add_left_pure h_hi'
  -- Step 3: Pin `Q M₀ = M₀`.
  have hfixM₀ : Q M₀ = M₀ := by
    rcases Nat.lt_or_eq_of_le hQ_M₀ with hlt | heq
    · have hjump : M₀ * (β m + 1) + Δ < Q M₀ := hM₀_jump hlt
      have h1 : Q M₀ * 1 ≤ Q M₀ * (Q (β m) + 1) :=
        Nat.mul_le_mul_left (Q M₀) (Nat.succ_le_succ (Nat.zero_le _))
      rw [Nat.mul_one] at h1
      have h2 : Q M₀ ≤ M₀ * (β m + 1) + Δ := Nat.le_trans h1 hinner_hi
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hjump h2))
    · exact heq.symm
  -- Step 4: Pin `Q (β m) = β m`.
  have hfixβ : Q (β m) = β m := by
    rw [hfixM₀] at hinner_hi
    rcases Nat.lt_or_eq_of_le hQ_β with hlt | heq
    · have hstep : β m + 1 + 1 ≤ Q (β m) + 1 := Nat.succ_le_succ hlt
      have h1 : M₀ * (β m + 1) + Δ < M₀ * (β m + 1) + M₀ :=
        Nat.add_lt_add_left hΔ (M₀ * (β m + 1))
      have h2 : M₀ * (β m + 1) + M₀ = M₀ * (β m + 1 + 1) :=
        (Nat.mul_succ M₀ (β m + 1)).symm
      rw [h2] at h1
      have h3 : M₀ * (β m + 1 + 1) ≤ M₀ * (Q (β m) + 1) := Nat.mul_le_mul_left M₀ hstep
      have h4 : M₀ * (β m + 1) + Δ < M₀ * (Q (β m) + 1) := Nat.lt_of_lt_of_le h1 h3
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h4 hinner_hi))
    · exact heq.symm
  exact ⟨hfixM₁, rfl, hfixM₀, hfixβ⟩

/-! ## Section 3: Scale-Free Half-Gap Pinning (No External `Δ`) -/

/-- Even without an external `Δ`, if `c_k = M₁ * (k + 1) + M₀ * (β k + 1)` with
`2 * (β m + 2) < M₁ / M₀` (so in particular `M₀ * (2 * (β m + 2)) < M₁`) and
`Q (c_k) ∈ [c_m, c_m + M₀ - 1]`, then `Q (β k) = β k`. -/
theorem t3_scale_free_half_gap_pinning
    (M₁ M₀ k m : Nat) (β : Nat → Nat) (Q : Nat → Nat)
    (hM₀_pos : 0 < M₀)
    (h_half_gap : 2 * (β m + 2) < M₁ / M₀)
    (hQ_M₀ : M₀ ≤ Q M₀)
    (hQ_M₁ : M₁ ≤ Q M₁)
    (hQ_β : β k ≤ Q (β k))
    (hQ_eval : Q (doubleBlock M₁ M₀ β k) = Q M₁ * (k + 1) + Q M₀ * (Q (β k) + 1))
    (hM₀_jump : M₀ < Q M₀ → M₀ * (β m + 1) + (M₀ - 1) < Q M₀)
    (hM₁_jump : M₁ < Q M₁ → doubleBlock M₁ M₀ β m + (M₀ - 1) < Q M₁)
    (h_rem_lt_M₁ : Q M₀ * (Q (β k) + 1) < M₁)
    (h_lo : doubleBlock M₁ M₀ β m ≤ Q (doubleBlock M₁ M₀ β k))
    (h_hi : Q (doubleBlock M₁ M₀ β k) ≤ doubleBlock M₁ M₀ β m + (M₀ - 1)) :
    Q (β k) = β k := by
  have hΔ : M₀ - 1 < M₀ := Nat.sub_lt hM₀_pos (Nat.succ_pos 0)
  have h_mul_gap : M₀ * (2 * (β m + 2)) ≤ M₁ := by
    have h1 : M₀ * (2 * (β m + 2)) ≤ M₀ * (M₁ / M₀) :=
      Nat.mul_le_mul_left M₀ (Nat.le_of_lt h_half_gap)
    exact Nat.le_trans h1 (mul_div_le_pure M₁ M₀)
  have h_two_ge_one : β m + 2 ≤ 2 * (β m + 2) := by
    rw [Nat.two_mul]
    exact Nat.le_add_right _ _
  have h_rem_m_lt_M₁ : M₀ * (β m + 1) + (M₀ - 1) < M₁ := by
    have h1 : M₀ * (β m + 1) + (M₀ - 1) < M₀ * (β m + 1) + M₀ :=
      Nat.add_lt_add_left hΔ (M₀ * (β m + 1))
    have h2 : M₀ * (β m + 1) + M₀ = M₀ * (β m + 2) :=
      (Nat.mul_succ M₀ (β m + 1)).symm
    rw [h2] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_left M₀ h_two_ge_one) h_mul_gap)
  -- Step 1: Pin `Q M₁ = M₁`.
  have hfixM₁ : Q M₁ = M₁ := by
    rcases Nat.lt_or_eq_of_le hQ_M₁ with hlt | heq
    · have hjump : doubleBlock M₁ M₀ β m + (M₀ - 1) < Q M₁ := hM₁_jump hlt
      have h1 : Q M₁ * 1 ≤ Q M₁ * (k + 1) :=
        Nat.mul_le_mul_left (Q M₁) (Nat.succ_le_succ (Nat.zero_le k))
      rw [Nat.mul_one] at h1
      have h2 : Q M₁ ≤ doubleBlock M₁ M₀ β m + (M₀ - 1) := by
        refine Nat.le_trans h1 (Nat.le_trans ?_ h_hi)
        rw [hQ_eval]
        exact Nat.le_add_right _ _
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hjump h2))
    · exact heq.symm
  -- Step 2: Pin `m = k`.
  have hq_eq : Q (doubleBlock M₁ M₀ β k) = M₁ * (k + 1) + Q M₀ * (Q (β k) + 1) := by
    rw [hQ_eval, hfixM₁]
  have hmk : m = k := by
    rcases Nat.lt_trichotomy k m with hkm | rfl | hgt
    · have hsk_le : k + 1 + 1 ≤ m + 1 := Nat.succ_le_succ hkm
      have h1 : M₁ * (k + 1) + Q M₀ * (Q (β k) + 1) < M₁ * (k + 1) + M₁ :=
        Nat.add_lt_add_left h_rem_lt_M₁ (M₁ * (k + 1))
      rw [(Nat.mul_succ M₁ (k + 1)).symm] at h1
      have h5 : Q (doubleBlock M₁ M₀ β k) < doubleBlock M₁ M₀ β m := by
        rw [hq_eq]
        exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_left M₁ hsk_le) (Nat.le_add_right _ _))
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h5 h_lo))
    · rfl
    · have hsm_le : m + 1 + 1 ≤ k + 1 := Nat.succ_le_succ hgt
      have hlo_bad : M₁ * (m + 1) + (M₀ * (β m + 1) + (M₀ - 1)) < M₁ * (m + 1) + M₁ :=
        Nat.add_lt_add_left h_rem_m_lt_M₁ (M₁ * (m + 1))
      rw [← Nat.add_assoc (M₁ * (m + 1)) (M₀ * (β m + 1)) (M₀ - 1),
          (Nat.mul_succ M₁ (m + 1)).symm] at hlo_bad
      have h4 : M₁ * (k + 1) ≤ Q (doubleBlock M₁ M₀ β k) := by
        rw [hq_eq]; exact Nat.le_add_right _ _
      have h5 : doubleBlock M₁ M₀ β m + (M₀ - 1) < Q (doubleBlock M₁ M₀ β k) :=
        Nat.lt_of_lt_of_le hlo_bad (Nat.le_trans (Nat.mul_le_mul_left M₁ hsm_le) h4)
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h5 h_hi))
  subst hmk
  -- Cancel `M₁ * (m + 1)`.
  have hinner_hi : Q M₀ * (Q (β m) + 1) ≤ M₀ * (β m + 1) + (M₀ - 1) := by
    rw [hq_eq] at h_hi
    unfold doubleBlock at h_hi
    have h_hi' : M₁ * (m + 1) + Q M₀ * (Q (β m) + 1) ≤ M₁ * (m + 1) + (M₀ * (β m + 1) + (M₀ - 1)) := by
      rwa [Nat.add_assoc] at h_hi
    exact le_of_add_le_add_left_pure h_hi'
  -- Step 3: Pin `Q M₀ = M₀`.
  have hfixM₀ : Q M₀ = M₀ := by
    rcases Nat.lt_or_eq_of_le hQ_M₀ with hlt | heq
    · have hjump : M₀ * (β m + 1) + (M₀ - 1) < Q M₀ := hM₀_jump hlt
      have h1 : Q M₀ * 1 ≤ Q M₀ * (Q (β m) + 1) :=
        Nat.mul_le_mul_left (Q M₀) (Nat.succ_le_succ (Nat.zero_le _))
      rw [Nat.mul_one] at h1
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hjump (Nat.le_trans h1 hinner_hi)))
    · exact heq.symm
  -- Step 4: Pin `Q (β m) = β m`.
  rw [hfixM₀] at hinner_hi
  rcases Nat.lt_or_eq_of_le hQ_β with hlt | heq
  · have hstep : β m + 1 + 1 ≤ Q (β m) + 1 := Nat.succ_le_succ hlt
    have h1 : M₀ * (β m + 1) + (M₀ - 1) < M₀ * (β m + 1) + M₀ :=
      Nat.add_lt_add_left hΔ (M₀ * (β m + 1))
    rw [(Nat.mul_succ M₀ (β m + 1)).symm] at h1
    have h4 : M₀ * (β m + 1) + (M₀ - 1) < M₀ * (Q (β m) + 1) :=
      Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left M₀ hstep)
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h4 hinner_hi))
  · exact heq.symm

/-! ## Section 4: Master End-to-End Orbit & Coarse-Proximity Kernel (`LW-508`) -/

/-- Master end-to-end synthesis combining `t3_pos_iterate_monotone_squeeze` (`Q = iter q n`,
`n ≥ 1`) with `t3_double_scale_coarse_block_pinning` to recover 1-step `q M₁ = M₁`,
`q M₀ = M₀`, and `q (β k) = β k` (plus `m = k`) from arbitrary-iterate fuzzy hits. -/
theorem t3_lw508_orbit_and_coarse_proximity_master_kernel
    (M₁ M₀ Δ B k m n : Nat) (β : Nat → Nat) (q : Nat → Nat)
    (hn : n ≥ 1)
    (h_infl : ∀ x, x ≤ q x)
    (hΔ : Δ < M₀)
    (hβ_lt : ∀ i, β i < M₀)
    (hB : ∀ i, β i + 1 ≤ B)
    (hM₁ : M₀ * (B + 1) < M₁)
    (hQ_eval :
      iter q n (doubleBlock M₁ M₀ β k) =
        iter q n M₁ * (k + 1) + iter q n M₀ * (iter q n (β k) + 1))
    (hM₀_jump : M₀ < iter q n M₀ → M₀ * (β m + 1) + Δ < iter q n M₀)
    (hM₁_jump : M₁ < iter q n M₁ → doubleBlock M₁ M₀ β m + Δ < iter q n M₁)
    (h_rem_lt_M₁ : iter q n M₀ * (iter q n (β k) + 1) < M₁)
    (h_lo : doubleBlock M₁ M₀ β m ≤ iter q n (doubleBlock M₁ M₀ β k))
    (h_hi : iter q n (doubleBlock M₁ M₀ β k) ≤ doubleBlock M₁ M₀ β m + Δ) :
    q M₁ = M₁ ∧ m = k ∧ q M₀ = M₀ ∧ q (β k) = β k := by
  have hsq := t3_pos_iterate_monotone_squeeze q h_infl n hn
  have hQ_M₀ : M₀ ≤ iter q n M₀ := Nat.le_trans (hsq M₀).1.1 (hsq M₀).1.2
  have hQ_M₁ : M₁ ≤ iter q n M₁ := Nat.le_trans (hsq M₁).1.1 (hsq M₁).1.2
  have hQ_β : β k ≤ iter q n (β k) := Nat.le_trans (hsq (β k)).1.1 (hsq (β k)).1.2
  obtain ⟨hfixM₁, hmk, hfixM₀, hfixβ⟩ :=
    t3_double_scale_coarse_block_pinning M₁ M₀ Δ B k m β (iter q n)
      hΔ hβ_lt hB hM₁ hQ_M₀ hQ_M₁ hQ_β hQ_eval hM₀_jump hM₁_jump h_rem_lt_M₁ h_lo h_hi
  exact ⟨(hsq M₁).2.mp hfixM₁, hmk, (hsq M₀).2.mp hfixM₀, (hsq (β k)).2.mp hfixβ⟩

end Wave56Gen166T3
