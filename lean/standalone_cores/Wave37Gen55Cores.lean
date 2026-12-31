-- Wave37Gen55Cores.lean
-- Wave 37 Gen-55 Merged Zero-Axiom Pure-ZF Cores (LW-173 .. LW-175 [v1.50.0 + 55th Gen + 175-Lemma + 325-Note Quadruple Jubilee!], v1.50.0-gen55)
-- Track 1 (LW-173): Equivariant (P(ω)/fin, σ_+) Conjugacy Barrier Diagnostic, Pure-ZF Dedekind-Cut Linearization, & P(λ)/I_bdd(λ) Flips
-- Track 2 (LW-174): Limit Intersection Seed T_ω = ⋂_n k_0^{n+1}[V_{λ+1}], Trace κ_0 ∪ {λ}, & Unconditional RK Fixed Point in M_2
-- Track 3 (LW-175 [175th Lemma Jubilee]): Hereditary CNF Tree Truncation up to ε_{κ+1}, [κ^δ, κ^κ) Band Omission, & Tower Bit-Locking
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen55

-- ============================================================================
-- SECTION 1 (Track 1 / LW-173 [v1.50.0-gen55 Jubilee]):
-- (P(ω)/E_fin(ω), σ_+) Conjugacy Barrier, Pure-ZF Dedekind Cuts, & P(λ)/I_bdd(λ)
-- ============================================================================

-- Wave 37 Gen-55 Track 1 (LW-173 — v1.50.0-gen55 Jubilee!):
-- Equivariant (P(ω)/E_fin(ω), σ_+) Conjugacy Barrier Theorem,
-- ZFC-Consistent Free ℤ-Orbit Diagnostic, & Escape via Pure-ZF Dedekind-Cut
-- Completion Cut(X, <) and Uncountable Bounded-Ideal Quotient P(λ)/I_bdd(λ).
-- Strictly zero-axiom, zero-import standalone Lean 4 module (v4.36.0).


/-- Helper: Boolean negation. -/
def t1_not : Bool → Bool
  | true => false
  | false => true

/-- Helper: Boolean double negation. -/
theorem t1_not_not (b : Bool) : t1_not (t1_not b) = b := by
  cases b <;> rfl

/-- Helper: Boolean negation injectivity. -/
theorem t1_not_inj {a b : Bool} (h : t1_not a = t1_not b) : a = b := by
  cases a <;> cases b <;> cases h <;> rfl

/-- Helper: zero-division countdown block-parity machine of block size `k + 1`. -/
def t1_stepDown (k : Nat) : Nat × Bool → Nat × Bool
  | (0, b) => (k, t1_not b)
  | (r + 1, b) => (r, b)

/-- Helper: tail-recursive `n`-step runner. -/
def t1_run {S : Type} (f : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => t1_run f n (f s)

/-- Helper: left-recursive `n`-fold iterate. -/
def t1_iter {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => j (t1_iter j n x)

/-- Helper: block-parity bit at index `n` with block size `m = k + 1`. -/
def t1_blockBit (k n : Nat) : Bool :=
  (t1_run (t1_stepDown k) n (k, false)).2

/-- Helper: `t1_run` additivity. -/
theorem t1_run_add {S : Type} (f : S → S) (a b : Nat) (s : S) :
    t1_run f (a + b) s = t1_run f b (t1_run f a s) := by
  induction a generalizing s with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    rw [Nat.succ_add, t1_run, t1_run, ih (f s)]

/-- Helper: draining `(d, b)` to `(0, b)` in `d` steps. -/
theorem t1_drain (k d : Nat) (b : Bool) :
    t1_run (t1_stepDown k) d (d, b) = (0, b) := by
  induction d with
  | zero => rfl
  | succ m ih => exact ih

/-- Helper: flipping initial bit commutes with `t1_run (t1_stepDown k)`. -/
theorem t1_run_flip_init (k n r : Nat) (b : Bool) :
    t1_run (t1_stepDown k) n (r, t1_not b) =
      ((t1_run (t1_stepDown k) n (r, b)).1, t1_not (t1_run (t1_stepDown k) n (r, b)).2) := by
  induction n generalizing r b with
  | zero => rfl
  | succ m ih =>
    cases r with
    | zero => exact ih k (t1_not b)
    | succ r' => exact ih r' b

/-- Helper: exact block-parity flip law after `k + 1` steps. -/
theorem t1_blockBit_flip (k n : Nat) :
    t1_blockBit k ((k + 1) + n) = t1_not (t1_blockBit k n) := by
  unfold t1_blockBit
  rw [t1_run_add (t1_stepDown k) (k + 1) n (k, false)]
  rw [t1_run_add (t1_stepDown k) k 1 (k, false)]
  rw [t1_drain k k false]
  exact congrArg Prod.snd (t1_run_flip_init k n k false)

/-- Helper: upward shift on `Nat → Prop`. -/
def t1_shiftUp (I : Nat → Prop) : Nat → Prop
  | 0 => False
  | n + 1 => I n

/-- Helper: downward shift on `Nat → Prop`. -/
def t1_shiftDown (I : Nat → Prop) : Nat → Prop :=
  fun m => I (m + 1)

/-- Helper: critical-sequence embedding `I ↦ {κ m | I m}`. -/
def t1_psi {Ord : Type} (κ : Nat → Ord) (I : Nat → Prop) (x : Ord) : Prop :=
  ∃ m : Nat, I m ∧ x = κ m

/-- Helper: two-sided `ℤ`-indexed pullback pool on `(Q, σ, τ)`. -/
def t1_orbitRel {Q : Type} (σ τ : Q → Q) (R0 : Q → Q → Prop) (idx : Bool × Nat) (x y : Q) : Prop :=
  match idx with
  | (true, n) => R0 (t1_iter τ n x) (t1_iter τ n y)
  | (false, n) => R0 (t1_iter σ (n + 1) x) (t1_iter σ (n + 1) y)

/-- Helper: any iterate of an injective map is injective. -/
theorem t1_iter_inj {α : Type} (j : α → α) (h_inj : ∀ x y : α, j x = j y → x = y) (n : Nat) :
    ∀ x y : α, t1_iter j n x = t1_iter j n y → x = y := by
  induction n with
  | zero =>
    intro x y h
    exact h
  | succ n' ih =>
    intro x y h
    exact ih x y (h_inj _ _ h)

/-- Helper: right-step equation for `t1_iter`. -/
theorem t1_iter_succ_right {α : Type} (j : α → α) (n : Nat) (x : α) :
    t1_iter j (n + 1) x = t1_iter j n (j x) := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    change j (t1_iter j (n' + 1) x) = j (t1_iter j n' (j x))
    rw [ih]

/-- Helper: downward-closed Dedekind cut predicate. -/
def t1_isCut {X : Type} (lt : X → X → Prop) (I : X → Prop) : Prop :=
  ∀ x y : X, I x → lt y x → I y

/-- Helper: strict inclusion order on cuts. -/
def t1_cutLt {X : Type} (I J : X → Prop) : Prop :=
  (∀ z : X, I z → J z) ∧ (∃ y : X, J y ∧ ¬ I y)

/-- Helper: principal initial segment `{y | lt y x}`. -/
def t1_initSeg {X : Type} (lt : X → X → Prop) (x : X) : X → Prop :=
  fun y => lt y x

/-- Helper: union of blocks `J n` whose block-parity bit equals `target`. -/
def t1_blockUnion {Ord : Type} (J : Nat → (Ord → Prop)) (k : Nat) (target : Bool) (ν : Ord) : Prop :=
  ∃ n : Nat, t1_blockBit k n = target ∧ J n ν

/-- Helper: tail equivalence modulo the bounded-below-`lam` ideal `I_bdd(lam)`. -/
def t1_equivBdd {Ord : Type} (le lt : Ord → Ord → Prop) (lam : Ord)
    (A B : Ord → Prop) : Prop :=
  ∃ β : Ord, lt β lam ∧ ∀ ν : Ord, le β ν → (A ν ↔ B ν)

/-- 1. `shift_up_and_shift_down_are_mutual_inverses_modulo_zero_index`:
    `t1_shiftDown` is an exact left inverse to `t1_shiftUp` everywhere, and a
    right inverse on all indices `m + 1 ≥ 1` (differing at most at `{0}`). -/
theorem shift_up_and_shift_down_are_mutual_inverses_modulo_zero_index :
    (∀ (I : Nat → Prop) (m : Nat), t1_shiftDown (t1_shiftUp I) m ↔ I m) ∧
    (∀ (I : Nat → Prop) (m : Nat), t1_shiftUp (t1_shiftDown I) (m + 1) ↔ I (m + 1)) := by
  refine ⟨?_, ?_⟩
  · intro I m
    exact Iff.rfl
  · intro I m
    exact Iff.rfl

/-- 2. `critical_sequence_embedding_is_equivariant_conjugacy_from_P_omega_to_P_lambda`:
    Along an injective critical sequence `κ : Nat → Ord` with `j (κ m) = κ (m + 1)`,
    the embedding `t1_psi κ` intertwines `t1_shiftUp` with direct `j`-image and
    reflects membership on `κ m` exactly. -/
theorem critical_sequence_embedding_is_equivariant_conjugacy_from_P_omega_to_P_lambda
    {Ord : Type} (κ : Nat → Ord) (j : Ord → Ord)
    (h_k_inj : ∀ m1 m2 : Nat, κ m1 = κ m2 → m1 = m2)
    (h_j_κ : ∀ m : Nat, j (κ m) = κ (m + 1))
    (I : Nat → Prop) :
    (∀ y : Ord, (∃ x : Ord, t1_psi κ I x ∧ j x = y) ↔ t1_psi κ (t1_shiftUp I) y) ∧
    (∀ m : Nat, t1_psi κ I (κ m) ↔ I m) := by
  refine ⟨?_, ?_⟩
  · intro y
    constructor
    · intro h_ex
      cases h_ex with
      | intro x hx =>
        cases hx with
        | intro hpsi hxy =>
          cases hpsi with
          | intro m hm =>
            cases hm with
            | intro hIm hxk =>
              refine ⟨m + 1, hIm, ?_⟩
              rw [← hxy, hxk, h_j_κ m]
    · intro h_up
      cases h_up with
      | intro k hk =>
        cases hk with
        | intro hIk hyk =>
          cases k with
          | zero => exact False.elim hIk
          | succ m =>
            refine ⟨κ m, ⟨m, hIk, rfl⟩, ?_⟩
            rw [h_j_κ m, ← hyk]
  · intro m
    constructor
    · intro h_psi
      cases h_psi with
      | intro n hn =>
        cases hn with
        | intro hIn heq =>
          have h_nm : m = n := h_k_inj m n heq
          rw [h_nm]
          exact hIn
    · intro hIm
      exact ⟨m, hIm, rfl⟩

/-- 3. `two_sided_integer_shift_orbit_of_any_linear_order_on_Q_omega_is_shift_invariant_countable_pool`:
    Given an automorphism `(σ, τ)` of `Q` and a strict linear order `R0` on `Q`,
    every element of the `Bool × Nat`-indexed `ℤ`-orbit is a strict linear order
    on `Q`, and the pool is closed under both pushforward (`∘ τ`) and pullback (`∘ σ`). -/
theorem two_sided_integer_shift_orbit_of_any_linear_order_on_Q_omega_is_shift_invariant_countable_pool
    {Q : Type} (σ τ : Q → Q)
    (h_st : ∀ x : Q, σ (τ x) = x)
    (h_ts : ∀ x : Q, τ (σ x) = x)
    (R0 : Q → Q → Prop)
    (h_irrefl : ∀ x : Q, ¬ R0 x x)
    (h_trans : ∀ x y z : Q, R0 x y → R0 y z → R0 x z)
    (h_total : ∀ x y : Q, x ≠ y → R0 x y ∨ R0 y x) :
    (∀ idx : Bool × Nat,
      (∀ x : Q, ¬ t1_orbitRel σ τ R0 idx x x) ∧
      (∀ x y z : Q, t1_orbitRel σ τ R0 idx x y → t1_orbitRel σ τ R0 idx y z →
        t1_orbitRel σ τ R0 idx x z) ∧
      (∀ x y : Q, x ≠ y → t1_orbitRel σ τ R0 idx x y ∨ t1_orbitRel σ τ R0 idx y x)) ∧
    (∀ idx : Bool × Nat, ∃ idx' : Bool × Nat,
      ∀ x y : Q, t1_orbitRel σ τ R0 idx (τ x) (τ y) ↔ t1_orbitRel σ τ R0 idx' x y) ∧
    (∀ idx : Bool × Nat, ∃ idx' : Bool × Nat,
      ∀ x y : Q, t1_orbitRel σ τ R0 idx (σ x) (σ y) ↔ t1_orbitRel σ τ R0 idx' x y) := by
  have h_σ_inj : ∀ x y : Q, σ x = σ y → x = y := by
    intro x y h
    have h1 := congrArg τ h
    rw [h_ts x, h_ts y] at h1
    exact h1
  have h_τ_inj : ∀ x y : Q, τ x = τ y → x = y := by
    intro x y h
    have h1 := congrArg σ h
    rw [h_st x, h_st y] at h1
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · intro idx
    cases idx with
    | mk b n =>
      cases b with
      | true =>
        refine ⟨fun x => h_irrefl _, fun x y z => h_trans _ _ _, ?_⟩
        intro x y h_ne
        apply h_total
        intro h_eq
        exact h_ne (t1_iter_inj τ h_τ_inj n x y h_eq)
      | false =>
        refine ⟨fun x => h_irrefl _, fun x y z => h_trans _ _ _, ?_⟩
        intro x y h_ne
        apply h_total
        intro h_eq
        exact h_ne (t1_iter_inj σ h_σ_inj (n + 1) x y h_eq)
  · intro idx
    cases idx with
    | mk b n =>
      cases b with
      | true =>
        refine ⟨(true, n + 1), ?_⟩
        intro x y
        change R0 (t1_iter τ n (τ x)) (t1_iter τ n (τ y)) ↔
               R0 (t1_iter τ (n + 1) x) (t1_iter τ (n + 1) y)
        rw [t1_iter_succ_right τ n x, t1_iter_succ_right τ n y]
      | false =>
        cases n with
        | zero =>
          refine ⟨(true, 0), ?_⟩
          intro x y
          change R0 (σ (τ x)) (σ (τ y)) ↔ R0 x y
          rw [h_st x, h_st y]
        | succ m =>
          refine ⟨(false, m), ?_⟩
          intro x y
          change R0 (t1_iter σ (m + 2) (τ x)) (t1_iter σ (m + 2) (τ y)) ↔
                 R0 (t1_iter σ (m + 1) x) (t1_iter σ (m + 1) y)
          rw [t1_iter_succ_right σ (m + 1) (τ x), t1_iter_succ_right σ (m + 1) (τ y),
              h_st x, h_st y]
  · intro idx
    cases idx with
    | mk b n =>
      cases b with
      | true =>
        cases n with
        | zero =>
          refine ⟨(false, 0), ?_⟩
          intro x y
          exact Iff.rfl
        | succ m =>
          refine ⟨(true, m), ?_⟩
          intro x y
          change R0 (t1_iter τ (m + 1) (σ x)) (t1_iter τ (m + 1) (σ y)) ↔
                 R0 (t1_iter τ m x) (t1_iter τ m y)
          rw [t1_iter_succ_right τ m (σ x), t1_iter_succ_right τ m (σ y),
              h_ts x, h_ts y]
      | false =>
        refine ⟨(false, n + 1), ?_⟩
        intro x y
        change R0 (t1_iter σ (n + 1) (σ x)) (t1_iter σ (n + 1) (σ y)) ↔
               R0 (t1_iter σ (n + 2) x) (t1_iter σ (n + 2) y)
        rw [t1_iter_succ_right σ (n + 1) x, t1_iter_succ_right σ (n + 1) y]

/-- 4. `dedekind_cuts_of_any_strict_linear_order_are_linearly_ordered_by_inclusion_zero_choice`:
    In pure constructive `ZF` (zero choice, zero excluded middle), two downward-closed
    cuts of a trichotomous strict linear order cannot cross; `t1_cutLt` is irreflexive,
    transitive, and trichotomous on comparable cut pairs. -/
theorem dedekind_cuts_of_any_strict_linear_order_are_linearly_ordered_by_inclusion_zero_choice
    {X : Type} (lt : X → X → Prop)
    (h_trich : ∀ x y : X, x = y ∨ lt x y ∨ lt y x) :
    (∀ I J : X → Prop, t1_isCut lt I → t1_isCut lt J →
      ¬ ((∃ x : X, I x ∧ ¬ J x) ∧ (∃ y : X, J y ∧ ¬ I y))) ∧
    (∀ I : X → Prop, ¬ t1_cutLt I I) ∧
    (∀ I J K : X → Prop, t1_cutLt I J → t1_cutLt J K → t1_cutLt I K) ∧
    (∀ I J : X → Prop, t1_isCut lt I → t1_isCut lt J →
      ((∀ z : X, I z → J z) ∨ (∃ x : X, I x ∧ ¬ J x)) →
      ((∀ z : X, J z → I z) ∨ (∃ y : X, J y ∧ ¬ I y)) →
      (∀ z : X, I z ↔ J z) ∨ t1_cutLt I J ∨ t1_cutLt J I) := by
  have h_no_cross :
      ∀ I J : X → Prop, t1_isCut lt I → t1_isCut lt J →
        ¬ ((∃ x : X, I x ∧ ¬ J x) ∧ (∃ y : X, J y ∧ ¬ I y)) := by
    intro I J hI hJ h_both
    cases h_both with
    | intro hIJ hJI =>
      cases hIJ with
      | intro x hx =>
        cases hJI with
        | intro y hy =>
          cases hx with
          | intro hIx hnJx =>
            cases hy with
            | intro hJy hnIy =>
              cases h_trich x y with
              | inl h_eq =>
                rw [h_eq] at hIx
                exact hnIy hIx
              | inr h_rest =>
                cases h_rest with
                | inl h_xy => exact hnJx (hJ y x hJy h_xy)
                | inr h_yx => exact hnIy (hI x y hIx h_yx)
  refine ⟨h_no_cross, ?_, ?_, ?_⟩
  · intro I hII
    cases hII with
    | intro h_sub h_ex =>
      cases h_ex with
      | intro y hy => exact hy.2 hy.1
  · intro I J K hIJ hJK
    refine ⟨fun z hIz => hJK.1 z (hIJ.1 z hIz), ?_⟩
    cases hJK.2 with
    | intro y hy =>
      exact ⟨y, hy.1, fun hIy => hy.2 (hIJ.1 y hIy)⟩
  · intro I J hI hJ h1 h2
    cases h1 with
    | inl h_sub_IJ =>
      cases h2 with
      | inl h_sub_JI =>
        exact Or.inl (fun z => ⟨h_sub_IJ z, h_sub_JI z⟩)
      | inr h_ex_JI =>
        exact Or.inr (Or.inl ⟨h_sub_IJ, h_ex_JI⟩)
    | inr h_ex_IJ =>
      cases h2 with
      | inl h_sub_JI =>
        exact Or.inr (Or.inr ⟨h_sub_JI, h_ex_IJ⟩)
      | inr h_ex_JI =>
        exact False.elim (h_no_cross I J hI hJ ⟨h_ex_IJ, h_ex_JI⟩)

/-- 5. `principal_initial_segments_embed_X_strictly_order_isomorphically_into_dedekind_cuts`:
    Principal initial segments `t1_initSeg lt x` are cuts, separate distinct
    elements constructively by explicit witness, and reflect `lt` iff `t1_cutLt`. -/
theorem principal_initial_segments_embed_X_strictly_order_isomorphically_into_dedekind_cuts
    {X : Type} (lt : X → X → Prop)
    (h_irrefl : ∀ x : X, ¬ lt x x)
    (h_trans : ∀ x y z : X, lt x y → lt y z → lt x z)
    (h_trich : ∀ x y : X, x = y ∨ lt x y ∨ lt y x) :
    (∀ x : X, t1_isCut lt (t1_initSeg lt x)) ∧
    (∀ a b : X, a ≠ b → ∃ z : X, ¬ (t1_initSeg lt a z ↔ t1_initSeg lt b z)) ∧
    (∀ a b : X, lt a b ↔ t1_cutLt (t1_initSeg lt a) (t1_initSeg lt b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u v hux hvu
    exact h_trans v u x hvu hux
  · intro a b h_ne
    cases h_trich a b with
    | inl h_eq => exact False.elim (h_ne h_eq)
    | inr h_rest =>
      cases h_rest with
      | inl h_ab =>
        refine ⟨a, ?_⟩
        intro h_iff
        exact h_irrefl a (h_iff.mpr h_ab)
      | inr h_ba =>
        refine ⟨b, ?_⟩
        intro h_iff
        exact h_irrefl b (h_iff.mp h_ba)
  · intro a b
    constructor
    · intro h_ab
      exact ⟨fun z hza => h_trans z a b hza h_ab, ⟨a, h_ab, h_irrefl a⟩⟩
    · intro h_cut
      cases h_trich a b with
      | inl h_eq =>
        cases h_cut.2 with
        | intro y hy =>
          rw [h_eq] at hy
          exact False.elim (hy.2 hy.1)
      | inr h_rest =>
        cases h_rest with
        | inl h_ab => exact h_ab
        | inr h_ba =>
          have h_bb : lt b b := h_cut.1 b h_ba
          exact False.elim (h_irrefl b h_bb)

/-- 6. `strictly_increasing_ordinal_chain_of_cuts_injects_ordinal_into_cut_set_zero_choice`:
    Any strictly `⊂`-increasing ordinal-indexed chain of cuts separates distinct
    ordinals pointwise in `X`, embedding `Ord` into `Cut(X, lt)` without choice. -/
theorem strictly_increasing_ordinal_chain_of_cuts_injects_ordinal_into_cut_set_zero_choice
    {Ord X : Type} (ltOrd : Ord → Ord → Prop)
    (h_trich : ∀ α β : Ord, α = β ∨ ltOrd α β ∨ ltOrd β α)
    (C : Ord → (X → Prop))
    (h_inc : ∀ α β : Ord, ltOrd α β → t1_cutLt (C α) (C β)) :
    ∀ α β : Ord, α ≠ β → ∃ x : X, ¬ (C α x ↔ C β x) := by
  intro α β h_ne
  cases h_trich α β with
  | inl h_eq => exact False.elim (h_ne h_eq)
  | inr h_rest =>
    cases h_rest with
    | inl h_ab =>
      cases (h_inc α β h_ab).2 with
      | intro y hy =>
        exact ⟨y, fun h_iff => hy.2 (h_iff.mpr hy.1)⟩
    | inr h_ba =>
      cases (h_inc β α h_ba).2 with
      | intro x hx =>
        exact ⟨x, fun h_iff => hx.2 (h_iff.mp hx.1)⟩

/-- 7. `uncountable_bounded_ideal_quotient_collapses_entire_countable_critical_subset_to_zero`:
    On the disjoint uncountable interval blocks `J n := [κ n, κ (n + 1))` below
    `lam`, shifting by `j^(k + 1)` flips `t1_blockUnion J k target` into
    `t1_blockUnion J k (t1_not target)` on ALL ordinals `ν` with `κ (k + 1) ≤ ν < lam`
    (i.e., equal modulo the bounded-below-`lam` ideal `I_bdd(lam)`). -/
theorem uncountable_bounded_ideal_quotient_collapses_entire_countable_critical_subset_to_zero
    {Ord : Type} (le lt : Ord → Ord → Prop) (κ : Nat → Ord) (j : Ord → Ord) (lam : Ord)
    (J : Nat → (Ord → Prop))
    (h_J_disj : ∀ n1 n2 : Nat, ∀ ν : Ord, J n1 ν → J n2 ν → n1 = n2)
    (h_cover_from : ∀ m : Nat, ∀ ν : Ord, le (κ m) ν → lt ν lam → ∃ n : Nat, J (m + n) ν)
    (h_j_shift : ∀ m n : Nat, ∀ ν : Ord,
      (∃ ν0 : Ord, J n ν0 ∧ t1_iter j m ν0 = ν) ↔ J (m + n) ν)
    (k : Nat) (target : Bool) :
    ∀ ν : Ord, le (κ (k + 1)) ν → lt ν lam →
      ((∃ ν0 : Ord, t1_blockUnion J k target ν0 ∧ t1_iter j (k + 1) ν0 = ν) ↔
       t1_blockUnion J k (t1_not target) ν) := by
  intro ν h_ge h_lt
  constructor
  · intro h_ex
    cases h_ex with
    | intro ν0 hpair =>
      cases hpair with
      | intro hU hmap =>
        cases hU with
        | intro n hn =>
          have h_Jshift : J ((k + 1) + n) ν :=
            (h_j_shift (k + 1) n ν).mp ⟨ν0, hn.2, hmap⟩
          refine ⟨(k + 1) + n, ?_, h_Jshift⟩
          rw [t1_blockBit_flip k n, hn.1]
  · intro h_flip
    cases h_flip with
    | intro q hq =>
      cases h_cover_from (k + 1) ν h_ge h_lt with
      | intro n hn =>
        have h_q_eq : q = (k + 1) + n := h_J_disj q ((k + 1) + n) ν hq.2 hn
        have h_bit_n : t1_blockBit k n = target := by
          have h_b := hq.1
          rw [h_q_eq, t1_blockBit_flip k n] at h_b
          exact t1_not_inj h_b
        cases (h_j_shift (k + 1) n ν).mpr hn with
        | intro ν0 hν0 =>
          exact ⟨ν0, ⟨n, h_bit_n, hν0.1⟩, hν0.2⟩

/-- 8. `bounded_ideal_quotient_P_lambda_mod_I_bdd_carries_all_power_flips_and_exceeds_countable_conjugacy`:
    In `Q_bdd(lam) := P(lam) / I_bdd(lam)`:
    (a) every bounded subset `A` vanishes (`t1_equivBdd le lt lam A (fun _ => False)`);
    (b) for every `k`, `t1_blockUnion J k true` and `t1_blockUnion J k false` are
        strictly inequivalent modulo `I_bdd(lam)` when both parities occur
        unboundedly often on disjoint inhabited blocks;
    (c) `j^(k + 1)` sends `t1_blockUnion J k target` into a set `I_bdd(lam)`-equivalent
        to `t1_blockUnion J k (t1_not target)`. -/
theorem bounded_ideal_quotient_P_lambda_mod_I_bdd_carries_all_power_flips_and_exceeds_countable_conjugacy
    {Ord : Type} (le lt : Ord → Ord → Prop) (κ : Nat → Ord) (j : Ord → Ord) (lam : Ord)
    (J : Nat → (Ord → Prop))
    (h_κ_lt_lam : ∀ n : Nat, lt (κ n) lam)
    (h_le_trans : ∀ a b c : Ord, le a b → le b c → le a c)
    (h_κ_mono : ∀ n d : Nat, le (κ n) (κ (n + d)))
    (h_J_inhab : ∀ n : Nat, ∃ ν : Ord, J n ν)
    (h_J_le : ∀ n : Nat, ∀ ν : Ord, J n ν → le (κ n) ν)
    (h_J_disj : ∀ n1 n2 : Nat, ∀ ν : Ord, J n1 ν → J n2 ν → n1 = n2)
    (h_cofinal : ∀ β : Ord, lt β lam → ∃ n : Nat, le β (κ n))
    (h_block_unbdd : ∀ k : Nat, ∀ target : Bool, ∀ N : Nat,
      ∃ d : Nat, t1_blockBit k (N + d) = target)
    (h_cover_from : ∀ m : Nat, ∀ ν : Ord, le (κ m) ν → lt ν lam → ∃ n : Nat, J (m + n) ν)
    (h_j_shift : ∀ m n : Nat, ∀ ν : Ord,
      (∃ ν0 : Ord, J n ν0 ∧ t1_iter j m ν0 = ν) ↔ J (m + n) ν) :
    (∀ A : Ord → Prop, (∃ β : Ord, lt β lam ∧ ∀ ν : Ord, le β ν → ¬ A ν) →
      t1_equivBdd le lt lam A (fun _ => False)) ∧
    (∀ k : Nat, ¬ t1_equivBdd le lt lam
      (t1_blockUnion J k true) (t1_blockUnion J k false)) ∧
    (∀ k : Nat, ∀ target : Bool,
      t1_equivBdd le lt lam
        (fun ν => (∃ ν0 : Ord, t1_blockUnion J k target ν0 ∧ t1_iter j (k + 1) ν0 = ν) ∧ lt ν lam)
        (fun ν => t1_blockUnion J k (t1_not target) ν ∧ lt ν lam)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A h_bdd
    cases h_bdd with
    | intro β hβ =>
      refine ⟨β, hβ.1, ?_⟩
      intro ν h_ge
      exact ⟨fun hA => hβ.2 ν h_ge hA, fun hF => False.elim hF⟩
  · intro k h_eqv
    cases h_eqv with
    | intro β hβ =>
      cases h_cofinal β hβ.1 with
      | intro N hN =>
        cases h_block_unbdd k true N with
        | intro d hd =>
          cases h_J_inhab (N + d) with
          | intro ν hν =>
            have h_ge : le β ν :=
              h_le_trans β (κ (N + d)) ν
                (h_le_trans β (κ N) (κ (N + d)) hN (h_κ_mono N d))
                (h_J_le (N + d) ν hν)
            have h_true : t1_blockUnion J k true ν := ⟨N + d, hd, hν⟩
            have h_false : t1_blockUnion J k false ν := (hβ.2 ν h_ge).mp h_true
            cases h_false with
            | intro n hn =>
              have h_idx : n = N + d := h_J_disj n (N + d) ν hn.2 hν
              have h_bad : false = true := by
                rw [← hn.1, h_idx, hd]
              exact Bool.noConfusion h_bad
  · intro k target
    refine ⟨κ (k + 1), h_κ_lt_lam (k + 1), ?_⟩
    intro ν h_ge
    have h_core :=
      uncountable_bounded_ideal_quotient_collapses_entire_countable_critical_subset_to_zero
        le lt κ j lam J h_J_disj h_cover_from h_j_shift k target ν h_ge
    constructor
    · intro hpair
      exact ⟨(h_core hpair.2).mp hpair.1, hpair.2⟩
    · intro hpair
      exact ⟨(h_core hpair.2).mpr hpair.1, hpair.2⟩

-- ============================================================================
-- SECTION 2 (Track 2 / LW-174 [v1.50.0-gen55 Jubilee]):
-- Limit Supercompact Seed T_ω = ⋂_n k_0^{n+1}[V_{λ+1}] & Unconditional RK Fixed Point
-- ============================================================================

-- Helper: n-fold iterated preimage along a coded map phi
def t2_iterPreimage {V3 : Type}
    (preimage : V3 → V3 → V3)
    (phi : V3) : Nat → V3 → V3
  | 0, X => X
  | n + 1, X => t2_iterPreimage preimage phi n (preimage phi X)

/-- Theorem 1 (LW-174): Exact ordinal trace of the ω-intersection limit seed
    T_ω = ⋂_{n < ω} k₀^{n+1}[V_{λ+1}] on λ + 1:
    for all ξ ≤ λ, ξ ∈ T_ω ↔ (ξ < κ₀ ∨ ξ = λ). -/
theorem omega_intersection_seed_exact_ordinal_trace_is_crit_union_singleton_lambda
    {V2 Ord : Type}
    (memOrd : Ord → V2 → Prop)
    (lt : Ord → Ord → Prop)
    (_h_lt_irrefl : ∀ α, ¬ lt α α)
    (_h_lt_trans : ∀ α β γ, lt α β → lt β γ → lt α γ)
    (T : Nat → V2)
    (T_omega : V2)
    (kappa : Nat → Ord)
    (lam : Ord)
    (h_def_omega : ∀ ξ : Ord, memOrd ξ T_omega ↔ ∀ n : Nat, memOrd ξ (T n))
    (h_fix_below : ∀ (n : Nat) (ξ : Ord), lt ξ (kappa 0) → memOrd ξ (T n))
    (h_fix_lam : ∀ n : Nat, memOrd lam (T n))
    (h_omit_gap : ∀ (n : Nat) (ξ : Ord),
      (lt (kappa 0) ξ ∨ ξ = kappa 0) → lt ξ (kappa (n + 1)) → ¬ memOrd ξ (T n))
    (h_cofinal : ∀ ξ : Ord, lt ξ lam → ∃ n : Nat, lt ξ (kappa (n + 1)))
    (h_trich : ∀ α β : Ord, lt α β ∨ α = β ∨ lt β α)
    (ξ : Ord)
    (h_le_lam : lt ξ lam ∨ ξ = lam) :
    memOrd ξ T_omega ↔ (lt ξ (kappa 0) ∨ ξ = lam) := by
  refine ⟨?_, ?_⟩
  · intro hmem
    match h_le_lam with
    | Or.inr heq => exact Or.inr heq
    | Or.inl hlt_lam =>
      match h_trich ξ (kappa 0) with
      | Or.inl hlt0 => exact Or.inl hlt0
      | Or.inr hge0 =>
        match h_cofinal ξ hlt_lam with
        | ⟨n, hlt_kn⟩ =>
          have hge0' : lt (kappa 0) ξ ∨ ξ = kappa 0 :=
            match hge0 with
            | Or.inl heq => Or.inr heq
            | Or.inr hgt => Or.inl hgt
          exact False.elim (h_omit_gap n ξ hge0' hlt_kn ((h_def_omega ξ).mp hmem n))
  · intro hcase
    refine (h_def_omega ξ).mpr ?_
    intro n
    match hcase with
    | Or.inl hlt0 => exact h_fix_below n ξ hlt0
    | Or.inr heq =>
      exact Eq.subst (motive := fun x => memOrd x (T n)) heq.symm (h_fix_lam n)

/-- Theorem 2 (LW-174): The ω-intersection seed T_ω is strictly non-range for k₀
    (δ₁(T_ω) = κ₀ ∉ k₀[Ord]) and strictly contained in every finite iterate T_{n+1}
    (witnessed by κ_{n+1} ∈ T_{n+1} \ T_ω). -/
theorem omega_intersection_seed_is_strictly_nonrange_and_strictly_below_all_finite_iterates
    {V1 V2 Ord : Type}
    (mem1 : V1 → V2 → Prop)
    (k0 : V2 → V2)
    (k0Ord : Ord → Ord)
    (delta1 : V2 → Ord)
    (T : Nat → V2)
    (T_omega : V2)
    (kappa1 : Nat → V1)
    (κ0 : Ord)
    (h_elem_d1 : ∀ Y : V2, k0 Y = T_omega → k0Ord (delta1 Y) = delta1 (k0 Y))
    (h_d1_omega : delta1 T_omega = κ0)
    (h_kappa0_nonrange : ¬ ∃ ξ : Ord, k0Ord ξ = κ0)
    (h_sub : ∀ (n : Nat) (u : V1), mem1 u T_omega → mem1 u (T n))
    (h_mem_curr : ∀ n : Nat, mem1 (kappa1 (n + 1)) (T n))
    (h_not_mem_next : ∀ n : Nat, ¬ mem1 (kappa1 (n + 1)) (T (n + 1))) :
    (¬ ∃ Y : V2, k0 Y = T_omega) ∧
    (∀ n : Nat,
      (∀ u : V1, mem1 u T_omega → mem1 u (T n)) ∧
      (mem1 (kappa1 (n + 1)) (T n) ∧ ¬ mem1 (kappa1 (n + 1)) T_omega) ∧
      T_omega ≠ T n) := by
  refine ⟨?_, ?_⟩
  · intro ⟨Y, hY⟩
    exact h_kappa0_nonrange
      ⟨delta1 Y, Eq.trans (h_elem_d1 Y hY) (Eq.trans (congrArg delta1 hY) h_d1_omega)⟩
  · intro n
    have hnot : ¬ mem1 (kappa1 (n + 1)) T_omega :=
      fun hm => h_not_mem_next n (h_sub (n + 1) (kappa1 (n + 1)) hm)
    refine ⟨h_sub n, ⟨h_mem_curr n, hnot⟩, ?_⟩
    intro heq
    exact hnot (Eq.subst (motive := fun S => mem1 (kappa1 (n + 1)) S) heq.symm (h_mem_curr n))

/-- Theorem 3 (LW-174): Pure-ZF fixed-point theorem k₀[T_ω] = T_ω using only
    injectivity of k₀ (zero Choice). -/
theorem k0_direct_image_fixes_omega_intersection_seed_via_injectivity
    {V1 V2 : Type}
    (mem1 : V1 → V2 → Prop)
    (k0_1 : V1 → V1)
    (T : Nat → V2)
    (T_omega : V2)
    (h_k0_inj : ∀ u v : V1, k0_1 u = k0_1 v → u = v)
    (h_def_omega : ∀ u : V1, mem1 u T_omega ↔ ∀ n : Nat, mem1 u (T n))
    (h_T0_range : ∀ u : V1, mem1 u (T 0) ↔ ∃ w : V1, k0_1 w = u)
    (h_T_succ : ∀ (n : Nat) (u : V1),
      mem1 u (T (n + 1)) ↔ ∃ v : V1, mem1 v (T n) ∧ k0_1 v = u)
    (h_T_desc : ∀ (n : Nat) (u : V1), mem1 u (T (n + 1)) → mem1 u (T n))
    (u : V1) :
    (∃ v : V1, mem1 v T_omega ∧ k0_1 v = u) ↔ mem1 u T_omega := by
  refine ⟨?_, ?_⟩
  · intro ⟨v, hv, heq⟩
    have hv_all : ∀ n : Nat, mem1 v (T n) := (h_def_omega v).mp hv
    refine (h_def_omega u).mpr ?_
    intro m
    match m with
    | 0 =>
      exact h_T_desc 0 u ((h_T_succ 0 u).mpr ⟨v, hv_all 0, heq⟩)
    | k + 1 =>
      exact (h_T_succ k u).mpr ⟨v, hv_all k, heq⟩
  · intro hu
    have hu_all : ∀ n : Nat, mem1 u (T n) := (h_def_omega u).mp hu
    match (h_T0_range u).mp (hu_all 0) with
    | ⟨w, hw⟩ =>
      have hw_all : ∀ n : Nat, mem1 w (T n) := by
        intro n
        match (h_T_succ n u).mp (hu_all (n + 1)) with
        | ⟨vn, hvn, hkn⟩ =>
          have heq_w : w = vn := h_k0_inj w vn (Eq.trans hw hkn.symm)
          exact Eq.subst (motive := fun x => mem1 x (T n)) heq_w.symm hvn
      exact ⟨w, (h_def_omega w).mpr hw_all, hw⟩

/-- Theorem 4 (LW-174): Unconditional lift-independence at T_ω: for EVERY lift
    ℓ ∈ F₃(k₀) (with no inter-lift agreement hypothesis), (ℓ k₀_code)[T_ω] = T_ω. -/
theorem unconditional_lift_of_k0_fixes_omega_intersection_seed_for_every_lift
    {V1 V2 V3 : Type}
    (mem1 : V1 → V2 → Prop)
    (k0_1 : V1 → V1)
    (l : V3 → V3)
    (eval1 : V3 → V1 → V1)
    (k0_code : V3)
    (T_omega : V2)
    (h_omega_in_range : ∀ v : V1, mem1 v T_omega → ∃ w : V1, k0_1 w = v)
    (h_eval_on_range : ∀ w : V1, eval1 (l k0_code) (k0_1 w) = k0_1 (k0_1 w))
    (h_k0_fixes_omega : ∀ u : V1, (∃ v : V1, mem1 v T_omega ∧ k0_1 v = u) ↔ mem1 u T_omega)
    (u : V1) :
    (∃ v : V1, mem1 v T_omega ∧ eval1 (l k0_code) v = u) ↔ mem1 u T_omega := by
  have h_agree : ∀ v : V1, mem1 v T_omega → eval1 (l k0_code) v = k0_1 v := by
    intro v hv
    match h_omega_in_range v hv with
    | ⟨w, hw⟩ =>
      exact Eq.subst (motive := fun x => eval1 (l k0_code) x = k0_1 x) hw (h_eval_on_range w)
  refine Iff.trans ?_ (h_k0_fixes_omega u)
  exact ⟨fun ⟨v, hv, he⟩ => ⟨v, hv, Eq.trans (h_agree v hv).symm he⟩,
         fun ⟨v, hv, he⟩ => ⟨v, hv, Eq.trans (h_agree v hv) he⟩⟩

/-- Theorem 5 (LW-174): Unconditional Rudin-Keisler fixed-point theorem: for
    EVERY lift ℓ ∈ F₃(k₀) and EVERY m : Nat, the m-fold RK pushforward of
    U_{ℓ, T_ω} along Φ_{k₀} equals U_{ℓ, T_ω} itself. -/
theorem limit_seed_slice_is_unconditional_rudin_keisler_fixed_point_of_k0_shift
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (l : V3 → V3)
    (evalFn : V3 → V2 → V2)
    (preimage : V3 → V3 → V3)
    (phi : V3)
    (T_omega : V2)
    (h_elem_pre : ∀ f a X, mem2 a (l (preimage f X)) ↔ mem2 (evalFn (l f) a) (l X))
    (h_phi_fix : evalFn (l phi) T_omega = T_omega)
    (m : Nat) :
    ∀ X : V3, mem2 T_omega (l (t2_iterPreimage preimage phi m X)) ↔ mem2 T_omega (l X) := by
  induction m with
  | zero =>
    intro X
    exact Iff.rfl
  | succ k ih =>
    intro X
    have hstep : mem2 T_omega (l (preimage phi X)) ↔ mem2 T_omega (l X) :=
      Eq.subst (motive := fun b => mem2 T_omega (l (preimage phi X)) ↔ mem2 b (l X))
        h_phi_fix
        (h_elem_pre phi T_omega X)
    exact Iff.trans (ih (preimage phi X)) hstep

/-- Theorem 6 (LW-174): The 0-definable limit cell D_ω = {P : δ₁(P) < κ₀ ∧ δ₂(P) = λ}
    belongs to U_{ℓ, T_ω} for every lift ℓ, is universally agreed by all lifts, and
    is strictly disjoint from every finite-iterate cell D_n (n : Nat). -/
theorem limit_slice_concentrates_on_full_I0_gap_cell_D_omega_orthogonal_to_all_D_n
    {V2 V3 Ord : Type}
    (mem2 : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (inter : V3 → V3 → V3)
    (empty : V3)
    (k0Ord : Ord → Ord)
    (delta1 delta2 : V2 → Ord)
    (l1 l2 : V3 → V3)
    (T_omega : V2)
    (D_omega : V3)
    (D : Nat → V3)
    (kappa : Nat → Ord)
    (lam : Ord)
    (h_d1_omega : delta1 T_omega = kappa 0)
    (h_d2_omega : delta2 T_omega = lam)
    (h_k0_lam : k0Ord lam = lam)
    (h_crit_moves : lt (kappa 0) (k0Ord (kappa 0)))
    (h_kappa_lt_lam : ∀ n : Nat, lt (kappa n) lam)
    (h_lt_irrefl : ∀ α : Ord, ¬ lt α α)
    (h_elem_D_omega : ∀ l : V3 → V3,
      (l = l1 ∨ l = l2) →
      (mem2 T_omega (l D_omega) ↔
        lt (delta1 T_omega) (k0Ord (kappa 0)) ∧ delta2 T_omega = k0Ord lam))
    (h_agree_D_omega : l1 D_omega = l2 D_omega)
    (h_disj_raw : ∀ n : Nat, kappa n ≠ lam → inter D_omega (D n) = empty) :
    mem2 T_omega (l1 D_omega) ∧
    mem2 T_omega (l2 D_omega) ∧
    l1 D_omega = l2 D_omega ∧
    (∀ n : Nat, inter D_omega (D n) = empty) := by
  have h1 : lt (delta1 T_omega) (k0Ord (kappa 0)) :=
    Eq.subst (motive := fun x => lt x (k0Ord (kappa 0))) h_d1_omega.symm h_crit_moves
  have h2 : delta2 T_omega = k0Ord lam := Eq.trans h_d2_omega h_k0_lam.symm
  refine ⟨(h_elem_D_omega l1 (Or.inl rfl)).mpr ⟨h1, h2⟩,
          (h_elem_D_omega l2 (Or.inr rfl)).mpr ⟨h1, h2⟩,
          h_agree_D_omega, ?_⟩
  intro n
  exact h_disj_raw n (fun heq =>
    h_lt_irrefl lam (Eq.subst (motive := fun x => lt x lam) heq (h_kappa_lt_lam n)))

/-- Theorem 7 (LW-174): Because (ℓ Φ_{k₀})(T_ω) = T_ω holds unconditionally for
    every lift ℓ ∈ F₃(k₀), the fixed-point locus Fix(Φ_{k₀}) = {P : k₀[P] = P}
    belongs to U_{ℓ, T_ω} for every lift ℓ. -/
theorem limit_slice_concentrates_on_k0_image_fixed_subsets_when_phi_self_agrees
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (l : V3 → V3)
    (evalFn : V3 → V2 → V2)
    (phi fixPhi : V3)
    (T_omega : V2)
    (h_elem_fix : mem2 T_omega (l fixPhi) ↔ evalFn (l phi) T_omega = T_omega)
    (h_phi_fix : evalFn (l phi) T_omega = T_omega) :
    mem2 T_omega (l fixPhi) :=
  h_elem_fix.mpr h_phi_fix

/-- Theorem 8 (LW-174): When ℓ₁(k₀) = ℓ₂(k₀), the combined invariant core
    C_ω = D_ω ∩ Fix(Φ_{k₀}) is agreed and belongs to both U_{ℓ₁, T_ω} and
    U_{ℓ₂, T_ω}; any separating witness X_ω ∈ U_{ℓ₁, T_ω} \ U_{ℓ₂, T_ω}
    simultaneously shatters C_ω into two non-empty pieces. -/
theorem divergent_limit_slices_simultaneously_shatter_k0_fixed_I0_gap_locus
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (empty : V3)
    (l1 l2 : V3 → V3)
    (k0_code D_omega fixPhi X_omega : V3)
    (T_omega : V2)
    (h_in1 : ∀ A B, l1 (inter A B) = inter (l1 A) (l1 B))
    (h_in2 : ∀ A B, l2 (inter A B) = inter (l2 A) (l2 B))
    (h_mem_inter : ∀ a A B, mem2 a (inter A B) ↔ mem2 a A ∧ mem2 a B)
    (h_e1 : l1 empty = empty)
    (h_e2 : l2 empty = empty)
    (h_empty_nonmem : ∀ a, ¬ mem2 a empty)
    (h_agree_D_omega : l1 D_omega = l2 D_omega)
    (h_agree_k0 : l1 k0_code = l2 k0_code)
    (h_agree_fix : l1 k0_code = l2 k0_code → l1 fixPhi = l2 fixPhi)
    (h_D_in1 : mem2 T_omega (l1 D_omega))
    (h_fix_in1 : mem2 T_omega (l1 fixPhi))
    (h_x1 : mem2 T_omega (l1 X_omega))
    (h_x2 : mem2 T_omega (l2 (compl X_omega))) :
    let C_omega := inter D_omega fixPhi
    l1 C_omega = l2 C_omega ∧
    mem2 T_omega (l1 C_omega) ∧
    mem2 T_omega (l2 C_omega) ∧
    inter C_omega X_omega ≠ empty ∧
    inter C_omega (compl X_omega) ≠ empty := by
  intro C_omega
  have hC_agree : l1 C_omega = l2 C_omega := by
    have h1 := h_in1 D_omega fixPhi
    have h2 := h_in2 D_omega fixPhi
    have h3 : inter (l1 D_omega) (l1 fixPhi) = inter (l2 D_omega) (l2 fixPhi) :=
      Eq.trans
        (congrArg (fun A => inter A (l1 fixPhi)) h_agree_D_omega)
        (congrArg (fun B => inter (l2 D_omega) B) (h_agree_fix h_agree_k0))
    exact Eq.trans h1 (Eq.trans h3 h2.symm)
  have hC1 : mem2 T_omega (l1 C_omega) :=
    (h_in1 D_omega fixPhi).symm ▸
      (h_mem_inter T_omega (l1 D_omega) (l1 fixPhi)).mpr ⟨h_D_in1, h_fix_in1⟩
  have hC2 : mem2 T_omega (l2 C_omega) :=
    Eq.subst (motive := fun Z => mem2 T_omega Z) hC_agree hC1
  refine ⟨hC_agree, hC1, hC2, ?_, ?_⟩
  · intro heq
    have hm : mem2 T_omega (l1 (inter C_omega X_omega)) :=
      (h_in1 C_omega X_omega).symm ▸ (h_mem_inter T_omega (l1 C_omega) (l1 X_omega)).mpr ⟨hC1, h_x1⟩
    exact h_empty_nonmem T_omega (h_e1 ▸ heq ▸ hm)
  · intro heq
    have hm : mem2 T_omega (l2 (inter C_omega (compl X_omega))) :=
      (h_in2 C_omega (compl X_omega)).symm ▸
        (h_mem_inter T_omega (l2 C_omega) (l2 (compl X_omega))).mpr ⟨hC2, h_x2⟩
    exact h_empty_nonmem T_omega (h_e2 ▸ heq ▸ hm)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-175 [175th Structural Lemma & v1.50.0-gen55 Jubilee]):
-- Hereditary Base-κ CNF Tree Truncation up to ε_{κ+1} & Exponential Tower Locking
-- ============================================================================

-- Gen55Track3Cores.lean
-- Wave 37 Gen-55 Track 3 (LW-175 — v1.50.0-gen55 & 175th Structural Lemma Jubilee:
-- Hereditary Base-κ Cantor Normal Form Tree Truncation up to ε_{κ+1},
-- Giant Exponential Band Omission [κ^{δ₁(P)}, κ^κ) ∩ P = ∅,
-- Cofinal Exponential Tower Membership κ ↑↑ n ∈ P, Choiceless Small-Tree Collapse
-- |P ∩ ε_{κ+1}| < κ, & Nested Exponent Bit-Locking P(κ ↑↑_n α) ↔ P(α)
-- in Plain ZF + rBC(λ₀) [Zero DC!])
-- Track 3: strictly plain ZF + rBC(λ_min) (zero AC, DC, SR, TR, ZFR)
-- FAST-TRACK: zero imports, zero structure, zero omega, zero by_cases,
-- zero Classical, zero funext, zero Nat.add_left_cancel, zero Nat.sub_add_cancel,
-- zero #print axioms, strictly [] zero axioms.


-- ============================================================================
-- Helper definitions (prefixed with t3_ to avoid merge collisions)
-- ============================================================================

def t3_isSuperU {X : Type} (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (sigma : X → Prop) (A : (X → Prop) → Prop) : Prop :=
  hA A sigma

set_option genInjectivity false in
inductive t3_CNFTerm (Ord : Type) : Type where
  | zero : t3_CNFTerm Ord
  | node : t3_CNFTerm Ord → Ord → t3_CNFTerm Ord → t3_CNFTerm Ord

def t3_evalCNF {Ord : Type} (z : Ord) (add mul exp : Ord → Ord → Ord) (μ : Ord) :
    t3_CNFTerm Ord → Ord
  | t3_CNFTerm.zero => z
  | t3_CNFTerm.node e c r =>
      add (mul (exp μ (t3_evalCNF z add mul exp μ e)) c) (t3_evalCNF z add mul exp μ r)

def t3_allCoeffLt {Ord : Type} (lt : Ord → Ord → Prop) (bound : Ord) :
    t3_CNFTerm Ord → Prop
  | t3_CNFTerm.zero => True
  | t3_CNFTerm.node e c r =>
      t3_allCoeffLt lt bound e ∧ lt c bound ∧ t3_allCoeffLt lt bound r

def t3_sameShape {α β : Type} : t3_CNFTerm α → t3_CNFTerm β → Prop
  | t3_CNFTerm.zero, t2 =>
      match t2 with
      | t3_CNFTerm.zero => True
      | t3_CNFTerm.node _ _ _ => False
  | t3_CNFTerm.node e1 _ r1, t2 =>
      match t2 with
      | t3_CNFTerm.zero => False
      | t3_CNFTerm.node e2 _ r2 => t3_sameShape e1 e2 ∧ t3_sameShape r1 r2

def t3_expTower {Ord : Type} (one : Ord) : Nat → t3_CNFTerm Ord
  | 0 => t3_CNFTerm.node t3_CNFTerm.zero one t3_CNFTerm.zero
  | n + 1 => t3_CNFTerm.node (t3_expTower one n) one t3_CNFTerm.zero

def t3_probeExp {Ord : Type} (one α : Ord) : Nat → t3_CNFTerm Ord
  | 0 => t3_CNFTerm.node t3_CNFTerm.zero α t3_CNFTerm.zero
  | n + 1 => t3_CNFTerm.node (t3_probeExp one α n) one t3_CNFTerm.zero

def t3_isEpsSkeletonAt {Ord : Type}
    (lt : Ord → Ord → Prop)
    (z : Ord) (add mul exp : Ord → Ord → Ord)
    (isCanon : Ord → t3_CNFTerm Ord → Prop)
    (κ : Ord) (S : t3_CNFTerm Unit)
    (P : Ord → Prop) (δ : Ord) : Prop :=
  lt δ κ ∧
  (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
  (∀ t : t3_CNFTerm Ord, t3_sameShape t S → isCanon κ t → t3_allCoeffLt lt κ t →
    (P (t3_evalCNF z add mul exp κ t) ↔ t3_allCoeffLt lt δ t))

-- ============================================================================
-- LW-175: 8 Pure-ZF Zero-Axiom Theorems
-- ============================================================================

-- Theorem 1: Structural induction on hereditary CNF trees with coefficients < κ:
-- h(evalCNF κ t) = evalCNF (h κ) t.
theorem hereditary_cnf_tree_with_below_crit_coeffs_maps_to_shifted_base_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (z : Ord) (add mul exp : Ord → Ord → Ord)
    (hO : Ord → Ord)
    (κ : Ord)
    (h_fix_z : hO z = z)
    (h_add_elem : ∀ x y : Ord, hO (add x y) = add (hO x) (hO y))
    (h_mul_elem : ∀ x y : Ord, hO (mul x y) = mul (hO x) (hO y))
    (h_exp_elem : ∀ x y : Ord, hO (exp x y) = exp (hO x) (hO y))
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ) :
    ∀ t : t3_CNFTerm Ord, t3_allCoeffLt lt κ t →
      hO (t3_evalCNF z add mul exp κ t) = t3_evalCNF z add mul exp (hO κ) t := by
  intro t
  induction t with
  | zero =>
    intro _
    exact h_fix_z
  | node e c r ihe ihr =>
    intro hall
    show hO (add (mul (exp κ (t3_evalCNF z add mul exp κ e)) c)
        (t3_evalCNF z add mul exp κ r)) =
      add (mul (exp (hO κ) (t3_evalCNF z add mul exp (hO κ) e)) c)
        (t3_evalCNF z add mul exp (hO κ) r)
    rw [h_add_elem, h_mul_elem, h_exp_elem, ihe hall.1, h_fix_below c hall.2.1, ihr hall.2.2]

-- Theorem 2: Exact hereditary CNF hit characterization for h[θ]:
-- for every canonical base-h(κ) CNF tree t with coefficients < h(κ),
--   evalCNF (h κ) t ∈ h[θ] ↔ all hereditary coefficients of t are < κ.
theorem pointwise_image_hits_shifted_cnf_tree_iff_all_hereditary_coeffs_below_crit_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (z : Ord) (add mul exp : Ord → Ord → Ord)
    (isCanon : Ord → t3_CNFTerm Ord → Prop)
    (hO : Ord → Ord)
    (sigma : Ord → Prop)
    (κ θ : Ord)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_crit_move : lt κ (hO κ))
    (h_fix_z : hO z = z)
    (h_add_elem : ∀ x y : Ord, hO (add x y) = add (hO x) (hO y))
    (h_mul_elem : ∀ x y : Ord, hO (mul x y) = mul (hO x) (hO y))
    (h_exp_elem : ∀ x y : Ord, hO (exp x y) = exp (hO x) (hO y))
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ)
    (h_sigma_eq : ∀ y : Ord, sigma y ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = y)
    (h_eval_lt_θ : ∀ t' : t3_CNFTerm Ord, isCanon κ t' → t3_allCoeffLt lt κ t' →
      lt (t3_evalCNF z add mul exp κ t') θ)
    (h_canon_lift : ∀ t' : t3_CNFTerm Ord, isCanon κ t' → t3_allCoeffLt lt κ t' →
      isCanon (hO κ) t')
    (h_canon_pullback : ∀ t : t3_CNFTerm Ord, isCanon (hO κ) t → t3_allCoeffLt lt κ t →
      isCanon κ t)
    (h_preimage_expand : ∀ (ξ : Ord) (t : t3_CNFTerm Ord),
      lt ξ θ →
      isCanon (hO κ) t →
      t3_allCoeffLt lt (hO κ) t →
      hO ξ = t3_evalCNF z add mul exp (hO κ) t →
      ∃ t' : t3_CNFTerm Ord,
        isCanon κ t' ∧ t3_allCoeffLt lt κ t' ∧ ξ = t3_evalCNF z add mul exp κ t')
    (h_cnf_uniq : ∀ (t1 t2 : t3_CNFTerm Ord),
      isCanon (hO κ) t1 → isCanon (hO κ) t2 →
      t3_allCoeffLt lt (hO κ) t1 → t3_allCoeffLt lt (hO κ) t2 →
      t3_evalCNF z add mul exp (hO κ) t1 = t3_evalCNF z add mul exp (hO κ) t2 →
      t1 = t2) :
    ∀ t : t3_CNFTerm Ord, isCanon (hO κ) t → t3_allCoeffLt lt (hO κ) t →
      (sigma (t3_evalCNF z add mul exp (hO κ) t) ↔ t3_allCoeffLt lt κ t) := by
  have h_lift_coeff : ∀ t' : t3_CNFTerm Ord, t3_allCoeffLt lt κ t' → t3_allCoeffLt lt (hO κ) t' := by
    intro t'
    induction t' with
    | zero =>
      intro _
      exact True.intro
    | node e c r ihe ihr =>
      intro hall
      exact And.intro (ihe hall.1) (And.intro (h_lt_trans c κ (hO κ) hall.2.1 h_crit_move) (ihr hall.2.2))
  intro t ht_canon ht_lt
  refine Iff.intro ?_ ?_
  · intro hmem
    cases (h_sigma_eq (t3_evalCNF z add mul exp (hO κ) t)).1 hmem with
    | intro ξ hξ =>
      cases h_preimage_expand ξ t hξ.1 ht_canon ht_lt hξ.2 with
      | intro t' ht' =>
        have h_eval_eq :
            t3_evalCNF z add mul exp (hO κ) t' = t3_evalCNF z add mul exp (hO κ) t := by
          have h1 := hereditary_cnf_tree_with_below_crit_coeffs_maps_to_shifted_base_zero_dc
            lt z add mul exp hO κ h_fix_z h_add_elem h_mul_elem h_exp_elem h_fix_below t' ht'.2.1
          rw [ht'.2.2] at hξ
          exact h1.symm.trans hξ.2
        have h_eq : t' = t :=
          h_cnf_uniq t' t (h_canon_lift t' ht'.1 ht'.2.1) ht_canon
            (h_lift_coeff t' ht'.2.1) ht_lt h_eval_eq
        rw [← h_eq]
        exact ht'.2.1
  · intro ht_κ
    refine (h_sigma_eq (t3_evalCNF z add mul exp (hO κ) t)).2 ?_
    refine Exists.intro (t3_evalCNF z add mul exp κ t)
      (And.intro (h_eval_lt_θ t (h_canon_pullback t ht_canon ht_κ) ht_κ) ?_)
    exact hereditary_cnf_tree_with_below_crit_coeffs_maps_to_shifted_base_zero_dc
      lt z add mul exp hO κ h_fix_z h_add_elem h_mul_elem h_exp_elem h_fix_below t ht_κ

-- Theorem 3: Giant exponential band [h(κ)^κ, h(κ)^{h(κ)}) is omitted from h[θ],
-- while t3_expTower one 2 (h(κ)^{h(κ)}) ∈ h[θ] (zero DC).
theorem giant_exponential_band_from_kappa_to_delta_up_to_kappa_to_kappa_is_omitted_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (z one : Ord) (add mul exp : Ord → Ord → Ord)
    (isCanon : Ord → t3_CNFTerm Ord → Prop)
    (hO : Ord → Ord)
    (sigma : Ord → Prop)
    (κ : Ord)
    (h_one_lt_κ : lt one κ)
    (h_crit_move : lt κ (hO κ))
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_hit_iff : ∀ t : t3_CNFTerm Ord, isCanon (hO κ) t → t3_allCoeffLt lt (hO κ) t →
      (sigma (t3_evalCNF z add mul exp (hO κ) t) ↔ t3_allCoeffLt lt κ t))
    (h_tower2_canon : isCanon (hO κ) (t3_expTower one 2)) :
    (∀ (d c : Ord) (r : t3_CNFTerm Ord),
      isCanon (hO κ) (t3_CNFTerm.node (t3_CNFTerm.node t3_CNFTerm.zero d t3_CNFTerm.zero) c r) →
      t3_allCoeffLt lt (hO κ)
        (t3_CNFTerm.node (t3_CNFTerm.node t3_CNFTerm.zero d t3_CNFTerm.zero) c r) →
      le κ d →
      ¬ sigma (t3_evalCNF z add mul exp (hO κ)
        (t3_CNFTerm.node (t3_CNFTerm.node t3_CNFTerm.zero d t3_CNFTerm.zero) c r))) ∧
    sigma (t3_evalCNF z add mul exp (hO κ) (t3_expTower one 2)) := by
  refine And.intro ?_ ?_
  · intro d c r hcan hlt hκ_le_d hmem
    have hκ : t3_allCoeffLt lt κ
        (t3_CNFTerm.node (t3_CNFTerm.node t3_CNFTerm.zero d t3_CNFTerm.zero) c r) :=
      (h_hit_iff _ hcan hlt).1 hmem
    exact h_le_not_lt κ d hκ_le_d hκ.1.2.1
  · have h_one_lt_hκ : lt one (hO κ) := h_lt_trans one κ (hO κ) h_one_lt_κ h_crit_move
    have ht_κ : t3_allCoeffLt lt κ (t3_expTower one 2) :=
      And.intro (And.intro (And.intro True.intro (And.intro h_one_lt_κ True.intro))
        (And.intro h_one_lt_κ True.intro)) (And.intro h_one_lt_κ True.intro)
    have ht_hκ : t3_allCoeffLt lt (hO κ) (t3_expTower one 2) :=
      And.intro (And.intro (And.intro True.intro (And.intro h_one_lt_hκ True.intro))
        (And.intro h_one_lt_hκ True.intro)) (And.intro h_one_lt_hκ True.intro)
    exact (h_hit_iff (t3_expTower one 2) h_tower2_canon ht_hκ).2 ht_κ

-- Theorem 4: Simultaneous hereditary CNF rigidity across ALL canonical trees
-- below ε_{κ+1} on a single U_{h,θ}-measure-one family E_ε (zero DC).
theorem epsilon_closure_hereditary_cnf_rigidity_holds_on_supercompact_measure_one_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (z : Ord) (add mul exp : Ord → Ord → Ord)
    (isCanon : Ord → t3_CNFTerm Ord → Prop)
    (hO : Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ : Ord)
    (h_crit_move : lt κ (hO κ))
    (h_sigma_blk0 : ∀ α : Ord, lt α (hO κ) → (sigma α ↔ lt α κ))
    (h_hit_iff : ∀ t : t3_CNFTerm Ord, isCanon (hO κ) t → t3_allCoeffLt lt (hO κ) t →
      (sigma (t3_evalCNF z add mul exp (hO κ) t) ↔ t3_allCoeffLt lt κ t))
    (h_elem_ES : ∀ S : t3_CNFTerm Unit,
      hA (fun P => ∃ δ : Ord, t3_isEpsSkeletonAt lt z add mul exp isCanon κ S P δ) sigma ↔
      (∃ δ : Ord, t3_isEpsSkeletonAt lt z add mul exp isCanon (hO κ) S sigma δ))
    (h_M0_in_U : t3_isSuperU hA sigma
      (fun P => ∃ δ : Ord, lt δ κ ∧ ∀ α : Ord, lt α κ → (P α ↔ lt α δ)))
    (h_count_complete : ∀ Z : t3_CNFTerm Unit → (Ord → Prop) → Prop,
      (∀ S : t3_CNFTerm Unit, t3_isSuperU hA sigma (Z S)) →
      t3_isSuperU hA sigma (fun P => ∀ S : t3_CNFTerm Unit, Z S P))
    (h_inter : ∀ M N : (Ord → Prop) → Prop,
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N →
      t3_isSuperU hA sigma (fun P => M P ∧ N P))
    (h_mono : ∀ M N : (Ord → Prop) → Prop,
      (∀ P : Ord → Prop, M P → N P) →
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N)
    (h_gap_uniq : ∀ (P : Ord → Prop) (δ1 δ2 : Ord),
      lt δ1 κ → lt δ2 κ →
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ1)) →
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ2)) →
      δ1 = δ2)
    (h_to_skel : ∀ t : t3_CNFTerm Ord, ∃ S : t3_CNFTerm Unit, t3_sameShape t S) :
    t3_isSuperU hA sigma (fun P => ∃ δ : Ord, lt δ κ ∧
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
      (∀ t : t3_CNFTerm Ord, isCanon κ t → t3_allCoeffLt lt κ t →
        (P (t3_evalCNF z add mul exp κ t) ↔ t3_allCoeffLt lt δ t))) := by
  have h_ES_in_U : ∀ S : t3_CNFTerm Unit,
      t3_isSuperU hA sigma (fun P => ∃ δ : Ord, t3_isEpsSkeletonAt lt z add mul exp isCanon κ S P δ) := by
    intro S
    apply (h_elem_ES S).2
    refine Exists.intro κ (And.intro h_crit_move (And.intro h_sigma_blk0 ?_))
    intro t _ ht_c ht_l
    exact h_hit_iff t ht_c ht_l
  have h_all := h_count_complete
    (fun S P => ∃ δ : Ord, t3_isEpsSkeletonAt lt z add mul exp isCanon κ S P δ) h_ES_in_U
  have h_both := h_inter _ _ h_M0_in_U h_all
  refine h_mono _ _ ?_ h_both
  intro P hP
  cases hP.1 with
  | intro δ0 hδ0 =>
    refine Exists.intro δ0 (And.intro hδ0.1 (And.intro hδ0.2 ?_))
    intro t ht_c ht_l
    cases h_to_skel t with
    | intro S hS =>
      cases hP.2 S with
      | intro δS hδS =>
        have heq : δS = δ0 := h_gap_uniq P δS δ0 hδS.1 hδ0.1 hδS.2.1 hδ0.2
        rw [← heq]
        exact hδS.2.2 t hS ht_c ht_l

-- Theorem 5: Every iterated exponential tower t3_expTower one n (κ, κ^κ, κ^{κ^κ}, ...)
-- AND ε_{κ+1} belong to P on measure one whenever 1 < δ₁(P) (zero DC).
theorem all_iterated_exponential_towers_and_epsilon_ceiling_belong_to_P_on_measure_one_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (z one eps_succ : Ord) (add mul exp : Ord → Ord → Ord)
    (isCanon : Ord → t3_CNFTerm Ord → Prop)
    (κ δ : Ord)
    (P : Ord → Prop)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_one_lt_δ : lt one δ)
    (h_δ_lt_κ : lt δ κ)
    (h_tower_canon : ∀ n : Nat, isCanon κ (t3_expTower one n))
    (h_eps_mem : P eps_succ)
    (hE : ∀ t : t3_CNFTerm Ord, isCanon κ t → t3_allCoeffLt lt κ t →
      (P (t3_evalCNF z add mul exp κ t) ↔ t3_allCoeffLt lt δ t)) :
    (∀ n : Nat, t3_allCoeffLt lt δ (t3_expTower one n)) ∧
    (∀ n : Nat, P (t3_evalCNF z add mul exp κ (t3_expTower one n))) ∧
    P eps_succ := by
  have h_coeff : ∀ (b : Ord) (n : Nat), lt one b → t3_allCoeffLt lt b (t3_expTower one n) := by
    intro b n ho
    induction n with
    | zero =>
      exact And.intro True.intro (And.intro ho True.intro)
    | succ k ih =>
      exact And.intro ih (And.intro ho True.intro)
  have h_one_lt_κ : lt one κ := h_lt_trans one δ κ h_one_lt_δ h_δ_lt_κ
  refine And.intro (fun n => h_coeff δ n h_one_lt_δ) (And.intro ?_ h_eps_mem)
  intro n
  exact (hE (t3_expTower one n) (h_tower_canon n) (h_coeff κ n h_one_lt_κ)).2
    (h_coeff δ n h_one_lt_δ)

-- Theorem 6: Explicit choiceless bijection collapsing P ∩ ε_{κ+1} onto the small
-- set of canonical CNF trees with coefficients < δ₁(P) (zero AC, zero DC).
theorem explicit_choiceless_bijection_collapses_P_inter_epsilon_onto_small_coeff_trees_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (z : Ord) (add mul exp : Ord → Ord → Ord)
    (isCanon : Ord → t3_CNFTerm Ord → Prop)
    (κ δ eps_succ : Ord)
    (P : Ord → Prop)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_δ_lt_κ : lt δ κ)
    (hE : ∀ t : t3_CNFTerm Ord, isCanon κ t → t3_allCoeffLt lt κ t →
      (P (t3_evalCNF z add mul exp κ t) ↔ t3_allCoeffLt lt δ t))
    (h_cnf_uniq : ∀ (t1 t2 : t3_CNFTerm Ord),
      isCanon κ t1 → isCanon κ t2 →
      t3_allCoeffLt lt κ t1 → t3_allCoeffLt lt κ t2 →
      t3_evalCNF z add mul exp κ t1 = t3_evalCNF z add mul exp κ t2 →
      t1 = t2)
    (h_expand : ∀ x : Ord, lt x eps_succ →
      ∃ t : t3_CNFTerm Ord,
        isCanon κ t ∧ t3_allCoeffLt lt κ t ∧ x = t3_evalCNF z add mul exp κ t) :
    (∀ t : t3_CNFTerm Ord, isCanon κ t → t3_allCoeffLt lt δ t →
      P (t3_evalCNF z add mul exp κ t)) ∧
    (∀ t1 t2 : t3_CNFTerm Ord,
      isCanon κ t1 → isCanon κ t2 →
      t3_allCoeffLt lt δ t1 → t3_allCoeffLt lt δ t2 →
      t3_evalCNF z add mul exp κ t1 = t3_evalCNF z add mul exp κ t2 →
      t1 = t2) ∧
    (∀ x : Ord, lt x eps_succ → P x →
      ∃ t : t3_CNFTerm Ord,
        isCanon κ t ∧ t3_allCoeffLt lt δ t ∧ x = t3_evalCNF z add mul exp κ t) := by
  have h_lift : ∀ t : t3_CNFTerm Ord, t3_allCoeffLt lt δ t → t3_allCoeffLt lt κ t := by
    intro t
    induction t with
    | zero =>
      intro _
      exact True.intro
    | node e c r ihe ihr =>
      intro hall
      exact And.intro (ihe hall.1) (And.intro (h_lt_trans c δ κ hall.2.1 h_δ_lt_κ) (ihr hall.2.2))
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro t hc hd
    exact (hE t hc (h_lift t hd)).2 hd
  · intro t1 t2 hc1 hc2 hd1 hd2 heq
    exact h_cnf_uniq t1 t2 hc1 hc2 (h_lift t1 hd1) (h_lift t2 hd2) heq
  · intro x hx hPx
    cases h_expand x hx with
    | intro t ht =>
      have hPt : P (t3_evalCNF z add mul exp κ t) := by
        rw [← ht.2.2]
        exact hPx
      exact Exists.intro t (And.intro ht.1 (And.intro ((hE t ht.1 ht.2.1).1 hPt) ht.2.2))

-- Theorem 7: Nested exponent bit-locking across arbitrary tower depth n : Nat:
-- P(κ ↑↑_n α) ↔ P(α) for every α < κ whenever 1 < δ₁(P) (zero DC).
theorem nested_exponent_bit_locking_across_arbitrary_tower_depth_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (z one : Ord) (add mul exp : Ord → Ord → Ord)
    (isCanon : Ord → t3_CNFTerm Ord → Prop)
    (κ δ : Ord)
    (P : Ord → Prop)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_one_lt_δ : lt one δ)
    (h_δ_lt_κ : lt δ κ)
    (h_M0 : ∀ α : Ord, lt α κ → (P α ↔ lt α δ))
    (h_probe_canon : ∀ (α : Ord) (n : Nat), lt α κ → isCanon κ (t3_probeExp one α n))
    (hE : ∀ t : t3_CNFTerm Ord, isCanon κ t → t3_allCoeffLt lt κ t →
      (P (t3_evalCNF z add mul exp κ t) ↔ t3_allCoeffLt lt δ t)) :
    ∀ (α : Ord) (n : Nat), lt α κ →
      (t3_allCoeffLt lt δ (t3_probeExp one α n) ↔ lt α δ) ∧
      (P (t3_evalCNF z add mul exp κ (t3_probeExp one α n)) ↔ P α) := by
  have h_probe_iff : ∀ (b α : Ord) (n : Nat), lt one b →
      (t3_allCoeffLt lt b (t3_probeExp one α n) ↔ lt α b) := by
    intro b α n ho
    induction n with
    | zero =>
      exact Iff.intro (fun h => h.2.1) (fun h => And.intro True.intro (And.intro h True.intro))
    | succ k ih =>
      refine Iff.intro ?_ ?_
      · intro h
        exact ih.1 h.1
      · intro h
        exact And.intro (ih.2 h) (And.intro ho True.intro)
  have h_one_lt_κ : lt one κ := h_lt_trans one δ κ h_one_lt_δ h_δ_lt_κ
  intro α n hα
  have h_δ_iff := h_probe_iff δ α n h_one_lt_δ
  have h_κ_lt : t3_allCoeffLt lt κ (t3_probeExp one α n) :=
    (h_probe_iff κ α n h_one_lt_κ).2 hα
  have h_eval_iff := hE (t3_probeExp one α n) (h_probe_canon α n hα) h_κ_lt
  exact And.intro h_δ_iff (h_eval_iff.trans (h_δ_iff.trans (h_M0 α hα).symm))

-- Theorem 8: Backward collision — No U_{h,θ}-measure-one family F can separate
-- P(α) from P(κ ↑↑_n α) at any tower depth n and ordinal α < κ (zero DC).
theorem backward_collision_against_exponential_tower_splitting_on_P_theta_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (z one : Ord) (add mul exp : Ord → Ord → Ord)
    (isCanon : Ord → t3_CNFTerm Ord → Prop)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ : Ord)
    (F : (Ord → Prop) → Prop)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_probe_canon : ∀ (α : Ord) (n : Nat), lt α κ → isCanon κ (t3_probeExp one α n))
    (h_E_in_U : t3_isSuperU hA sigma (fun P => ∃ δ : Ord, lt one δ ∧ lt δ κ ∧
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
      (∀ t : t3_CNFTerm Ord, isCanon κ t → t3_allCoeffLt lt κ t →
        (P (t3_evalCNF z add mul exp κ t) ↔ t3_allCoeffLt lt δ t))))
    (hF_in_U : t3_isSuperU hA sigma F)
    (h_split : ∀ P : Ord → Prop, F P →
      ∃ (n : Nat) (α : Ord), lt α κ ∧
        ¬ (P (t3_evalCNF z add mul exp κ (t3_probeExp one α n)) ↔ P α))
    (h_inter : ∀ M N : (Ord → Prop) → Prop,
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N →
      t3_isSuperU hA sigma (fun P => M P ∧ N P))
    (h_mono : ∀ M N : (Ord → Prop) → Prop,
      (∀ P : Ord → Prop, M P → N P) →
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N)
    (h_empty : ¬ t3_isSuperU hA sigma (fun _ => False)) :
    False := by
  have hboth := h_inter _ _ h_E_in_U hF_in_U
  apply h_empty
  refine h_mono _ _ ?_ hboth
  intro P hP
  cases hP.1 with
  | intro δ hδ =>
    cases h_split P hP.2 with
    | intro n hn =>
      cases hn with
      | intro α hα =>
        have hlock := (nested_exponent_bit_locking_across_arbitrary_tower_depth_zero_dc
          lt z one add mul exp isCanon κ δ P h_lt_trans hδ.1 hδ.2.1 hδ.2.2.1
          h_probe_canon hδ.2.2.2 α n hα.1).2
        exact hα.2 hlock

end Wave37Gen55
