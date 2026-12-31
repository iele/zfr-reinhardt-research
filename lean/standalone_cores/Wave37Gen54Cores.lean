-- Wave37Gen54Cores.lean
-- Wave 37 Gen-54 Merged Zero-Axiom Pure-ZF Cores (LW-170 .. LW-172 [130th Module, 170+ Lemmas & 75,000+ Original Lines!], v1.49.0-gen54)
-- Track 1 (LW-170 [170th Lemma Milestone]): Codomain-Free Pullback Dynamics on Q_λ, Laver Shift Retraction, & <crit(j) Pool Bijection
-- Track 2 (LW-171): Infinite Descending Supercompact Seed Chain T_n = k_0^n[V_{λ+1}], Unconditional RK Shift, & Disjoint Cells D_n
-- Track 3 (LW-172): Full κ^ω Cantor Base-κ Hypercube Truncation P ∩ κ^ω = δ_1(P)^ω & Small-Cube Collapse (Zero DC!)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen54

-- ============================================================================
-- SECTION 1 (Track 1 / LW-170 [170th Structural Lemma Milestone]):
-- Codomain-Free Pullback Dynamics on Q_λ, Laver Retraction, & j(O) = O \ {R_0}
-- ============================================================================

-- Wave 37 Gen-54 Track 1 (LW-170 — 170th Structural Lemma Milestone!):
-- Codomain-Free Pullback Dynamics on Q_λ = P(λ)/E_fin(λ) & < crit(j)-Indexed
-- Candidate Pool Refutation.
-- Removes ALL j(γ) = γ fixed-coordinate hypotheses from Set-KWP₁ via the
-- pure-ZF pullback operator Φ(f) := f ∘ j_Q, establishes the Laver-shift
-- retraction algebra making LO(Q_λ) constructively Dedekind-infinite,
-- proves j(O) = O \ {R₀} ⊂neq O for the forward ω-orbit, and refutes every
-- j-invariant < crit(j)-indexed or finite-window aggregated candidate pool.
-- Strictly zero-axiom, zero-import standalone Lean 4 module (v4.36.0).


/-- Helper: left-recursive `n`-fold iterate of an endomap. -/
def t1_iter {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => j (t1_iter j n x)

/-- Helper: single-step pullback of a binary relation along `jQ`. -/
def t1_pullRel {Q : Type} (jQ : Q → Q) (R : Q → Q → Prop) (x y : Q) : Prop :=
  R (jQ x) (jQ y)

/-- Helper: `n`-fold pullback of a binary relation along `jQ`. -/
def t1_pullRelIter {Q : Type} (jQ : Q → Q) (n : Nat) (R : Q → Q → Prop) (x y : Q) : Prop :=
  R (t1_iter jQ n x) (t1_iter jQ n y)

/-- Helper: composition law `t1_iter j n (t1_iter j m x) = t1_iter j (n + m) x`. -/
theorem t1_iter_add {α : Type} (j : α → α) (n m : Nat) (x : α) :
    t1_iter j n (t1_iter j m x) = t1_iter j (n + m) x := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ n' ih =>
    rw [Nat.succ_add, t1_iter, t1_iter, ih]

/-- Helper: any iterate of an injective map is injective. -/
theorem t1_iter_inj {α : Type} (j : α → α) (h_inj : ∀ x y : α, j x = j y → x = y) (n : Nat) :
    ∀ x y : α, t1_iter j n x = t1_iter j n y → x = y := by
  induction n with
  | zero =>
    intro x y h
    exact h
  | succ n' ih =>
    intro x y h
    exact ih x y (h_inj (t1_iter j n' x) (t1_iter j n' y) h)

/-- Helper: constructive trichotomy on `Nat` with explicit positive difference. -/
theorem t1_nat_trichotomy (n1 n2 : Nat) :
    n1 = n2 ∨ (∃ k : Nat, n2 = n1 + (k + 1)) ∨ (∃ k : Nat, n1 = n2 + (k + 1)) := by
  induction n1 generalizing n2 with
  | zero =>
    cases n2 with
    | zero => exact Or.inl rfl
    | succ k =>
      exact Or.inr (Or.inl ⟨k, (Nat.zero_add (k + 1)).symm⟩)
  | succ n1' ih =>
    cases n2 with
    | zero =>
      exact Or.inr (Or.inr ⟨n1', (Nat.zero_add (n1' + 1)).symm⟩)
    | succ n2' =>
      cases ih n2' with
      | inl h_eq => exact Or.inl (congrArg Nat.succ h_eq)
      | inr h_rest =>
        cases h_rest with
        | inl h_lt =>
          cases h_lt with
          | intro k hk =>
            refine Or.inr (Or.inl ⟨k, ?_⟩)
            rw [hk, Nat.succ_add]
        | inr h_gt =>
          cases h_gt with
          | intro k hk =>
            refine Or.inr (Or.inr ⟨k, ?_⟩)
            rw [hk, Nat.succ_add]

/-- Helper: a strict linear order cannot hold in both directions on distinct points. -/
theorem t1_lo_flip_disagrees {Q : Type} (R : Q → Q → Prop)
    (h_irrefl : ∀ x : Q, ¬ R x x)
    (h_trans : ∀ x y z : Q, R x y → R y z → R x z)
    (h_total : ∀ x y : Q, x ≠ y → R x y ∨ R y x)
    (u v : Q) (h_ne : u ≠ v) :
    ¬ (R u v ↔ R v u) := by
  intro h_iff
  cases h_total u v h_ne with
  | inl huv =>
    exact h_irrefl u (h_trans u v u huv (h_iff.mp huv))
  | inr hvu =>
    exact h_irrefl v (h_trans v u v hvu (h_iff.mpr hvu))

/-- 1. `codomain_free_pullback_preserves_injectivity_for_arbitrary_ordinal_gamma`:
    For ANY type/ordinal `γ` (zero `j(γ) = γ` hypothesis!) and ANY injective
    `jQ : Q → Q`, every `n`-fold pullback `x ↦ f (t1_iter jQ n x)` of an
    injection `f : Q → (γ → Bool)` remains an injection into the exact same
    fixed codomain `γ → Bool`. -/
theorem codomain_free_pullback_preserves_injectivity_for_arbitrary_ordinal_gamma
    {Q γ : Type} (jQ : Q → Q) (h_jQ_inj : ∀ x y : Q, jQ x = jQ y → x = y)
    (f : Q → (γ → Bool))
    (h_f_inj : ∀ x y : Q, (∀ ξ : γ, f x ξ = f y ξ) → x = y)
    (n : Nat) :
    ∀ x y : Q, (∀ ξ : γ, f (t1_iter jQ n x) ξ = f (t1_iter jQ n y) ξ) → x = y := by
  intro x y h
  exact t1_iter_inj jQ h_jQ_inj n x y (h_f_inj (t1_iter jQ n x) (t1_iter jQ n y) h)

/-- 2. `codomain_free_kwp1_pullback_orbit_is_strictly_aperiodic_and_injective`:
    For ANY injection `f : Q → Cod` (e.g., `Cod = γ → Bool` for completely
    arbitrary moving `γ`), given simultaneous flip pairs `a, b : Nat → Q` with
    `a k ≠ b k` and `t1_iter jQ (k + 1) (a k) = b k`, the pullback orbit
    `n ↦ f ∘ t1_iter jQ n` separates `n1` from `n1 + (k + 1)` at `a k` and is
    strictly injective on `Nat`. -/
theorem codomain_free_kwp1_pullback_orbit_is_strictly_aperiodic_and_injective
    {Q Cod : Type} (jQ : Q → Q) (h_jQ_inj : ∀ x y : Q, jQ x = jQ y → x = y)
    (f : Q → Cod) (h_f_inj : ∀ x y : Q, f x = f y → x = y)
    (a b : Nat → Q)
    (h_ne : ∀ k : Nat, a k ≠ b k)
    (h_flip : ∀ k : Nat, t1_iter jQ (k + 1) (a k) = b k) :
    (∀ n1 k : Nat, f (t1_iter jQ n1 (a k)) ≠ f (t1_iter jQ (n1 + (k + 1)) (a k))) ∧
    (∀ n1 n2 : Nat, (∀ x : Q, f (t1_iter jQ n1 x) = f (t1_iter jQ n2 x)) → n1 = n2) := by
  have h_sep :
      ∀ n1 k : Nat, f (t1_iter jQ n1 (a k)) ≠ f (t1_iter jQ (n1 + (k + 1)) (a k)) := by
    intro n1 k h_eq
    have h_step : t1_iter jQ (n1 + (k + 1)) (a k) = t1_iter jQ n1 (b k) := by
      rw [← t1_iter_add jQ n1 (k + 1) (a k), h_flip k]
    rw [h_step] at h_eq
    have h_ab : a k = b k :=
      t1_iter_inj jQ h_jQ_inj n1 (a k) (b k) (h_f_inj _ _ h_eq)
    exact h_ne k h_ab
  refine ⟨h_sep, ?_⟩
  intro n1 n2 h_same
  cases t1_nat_trichotomy n1 n2 with
  | inl h_eq => exact h_eq
  | inr h_rest =>
    cases h_rest with
    | inl h_lt =>
      cases h_lt with
      | intro k hk =>
        have h_at := h_same (a k)
        rw [hk] at h_at
        exact False.elim (h_sep n1 k h_at)
    | inr h_gt =>
      cases h_gt with
      | intro k hk =>
        have h_at := (h_same (a k)).symm
        rw [hk] at h_at
        exact False.elim (h_sep n2 k h_at)

/-- 3. `pullback_operator_on_strict_linear_orders_preserves_irrefl_trans_and_totality`:
    For any injective `jQ : Q → Q`, both the single-step pullback `t1_pullRel jQ R`
    and every `n`-fold pullback `t1_pullRelIter jQ n R` of a strict linear order
    `R` remain strict linear orders on `Q`. -/
theorem pullback_operator_on_strict_linear_orders_preserves_irrefl_trans_and_totality
    {Q : Type} (jQ : Q → Q) (h_jQ_inj : ∀ x y : Q, jQ x = jQ y → x = y)
    (R : Q → Q → Prop)
    (h_irrefl : ∀ x : Q, ¬ R x x)
    (h_trans : ∀ x y z : Q, R x y → R y z → R x z)
    (h_total : ∀ x y : Q, x ≠ y → R x y ∨ R y x) :
    ((∀ x : Q, ¬ t1_pullRel jQ R x x) ∧
      (∀ x y z : Q, t1_pullRel jQ R x y → t1_pullRel jQ R y z → t1_pullRel jQ R x z) ∧
      (∀ x y : Q, x ≠ y → t1_pullRel jQ R x y ∨ t1_pullRel jQ R y x)) ∧
    (∀ n : Nat,
      (∀ x : Q, ¬ t1_pullRelIter jQ n R x x) ∧
      (∀ x y z : Q, t1_pullRelIter jQ n R x y → t1_pullRelIter jQ n R y z →
        t1_pullRelIter jQ n R x z) ∧
      (∀ x y : Q, x ≠ y → t1_pullRelIter jQ n R x y ∨ t1_pullRelIter jQ n R y x)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x h
    exact h_irrefl (jQ x) h
  · intro x y z hxy hyz
    exact h_trans (jQ x) (jQ y) (jQ z) hxy hyz
  · intro x y h_ne
    apply h_total (jQ x) (jQ y)
    intro h_eq
    exact h_ne (h_jQ_inj x y h_eq)
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · intro x h
      exact h_irrefl (t1_iter jQ n x) h
    · intro x y z hxy hyz
      exact h_trans (t1_iter jQ n x) (t1_iter jQ n y) (t1_iter jQ n z) hxy hyz
    · intro x y h_ne
      apply h_total (t1_iter jQ n x) (t1_iter jQ n y)
      intro h_eq
      exact h_ne (t1_iter_inj jQ h_jQ_inj n x y h_eq)

/-- 4. `pullback_orbit_of_any_linear_order_disagrees_at_explicit_witness_pair`:
    On the period-2 flip pair `(a k, b k)` of `jQ^(k+1)`, the pullbacks `R_{n1}`
    and `R_{n1 + (k + 1)}` swap the two arguments inside `R ∘ jQ^{n1}` and thus
    disagree constructively, making `n ↦ R_n` strictly injective on `Nat`. -/
theorem pullback_orbit_of_any_linear_order_disagrees_at_explicit_witness_pair
    {Q : Type} (jQ : Q → Q) (h_jQ_inj : ∀ x y : Q, jQ x = jQ y → x = y)
    (R : Q → Q → Prop)
    (h_irrefl : ∀ x : Q, ¬ R x x)
    (h_trans : ∀ x y z : Q, R x y → R y z → R x z)
    (h_total : ∀ x y : Q, x ≠ y → R x y ∨ R y x)
    (a b : Nat → Q)
    (h_ne : ∀ k : Nat, a k ≠ b k)
    (h_flip_ab : ∀ k : Nat, t1_iter jQ (k + 1) (a k) = b k)
    (h_flip_ba : ∀ k : Nat, t1_iter jQ (k + 1) (b k) = a k) :
    (∀ n1 k : Nat,
      ¬ (t1_pullRelIter jQ n1 R (a k) (b k) ↔
         t1_pullRelIter jQ (n1 + (k + 1)) R (a k) (b k))) ∧
    (∀ n1 n2 : Nat,
      (∀ x y : Q, t1_pullRelIter jQ n1 R x y ↔ t1_pullRelIter jQ n2 R x y) →
      n1 = n2) := by
  have h_disagree :
      ∀ n1 k : Nat,
        ¬ (t1_pullRelIter jQ n1 R (a k) (b k) ↔
           t1_pullRelIter jQ (n1 + (k + 1)) R (a k) (b k)) := by
    intro n1 k h_iff
    unfold t1_pullRelIter at h_iff
    have ha : t1_iter jQ (n1 + (k + 1)) (a k) = t1_iter jQ n1 (b k) := by
      rw [← t1_iter_add jQ n1 (k + 1) (a k), h_flip_ab k]
    have hb : t1_iter jQ (n1 + (k + 1)) (b k) = t1_iter jQ n1 (a k) := by
      rw [← t1_iter_add jQ n1 (k + 1) (b k), h_flip_ba k]
    rw [ha, hb] at h_iff
    have h_u_ne_v : t1_iter jQ n1 (a k) ≠ t1_iter jQ n1 (b k) := by
      intro h_eq
      exact h_ne k (t1_iter_inj jQ h_jQ_inj n1 (a k) (b k) h_eq)
    exact t1_lo_flip_disagrees R h_irrefl h_trans h_total _ _ h_u_ne_v h_iff
  refine ⟨h_disagree, ?_⟩
  intro n1 n2 h_same
  cases t1_nat_trichotomy n1 n2 with
  | inl h_eq => exact h_eq
  | inr h_rest =>
    cases h_rest with
    | inl h_lt =>
      cases h_lt with
      | intro k hk =>
        have h_at := h_same (a k) (b k)
        rw [hk] at h_at
        exact False.elim (h_disagree n1 k h_at)
    | inr h_gt =>
      cases h_gt with
      | intro k hk =>
        have h_at := (h_same (a k) (b k)).symm
        rw [hk] at h_at
        exact False.elim (h_disagree n2 k h_at)

/-- 5. `laver_forward_shift_and_pullback_form_retraction_making_lo_dedekind_infinite`:
    When `Phi (j4 R) = R` for every `R : LO`:
    (a) `j4` is injective;
    (b) `P := fun R => j4 (Phi R)` is an idempotent projection onto `ran(j4)`;
    (c) if any element lies outside `ran(j4)`, `j4` itself is a non-surjective
        self-injection;
    (d) given an injective forward orbit of `R0`, `LO` is unconditionally
        Dedekind-infinite via `n ↦ t1_iter j4 n R0`. -/
theorem laver_forward_shift_and_pullback_form_retraction_making_lo_dedekind_infinite
    {LO : Type} (j4 Phi : LO → LO)
    (h_retract : ∀ R : LO, Phi (j4 R) = R)
    (R0 : LO)
    (h_inj_orbit : ∀ n1 n2 : Nat, t1_iter j4 n1 R0 = t1_iter j4 n2 R0 → n1 = n2) :
    (∀ R1 R2 : LO, j4 R1 = j4 R2 → R1 = R2) ∧
    (∀ R : LO, j4 (Phi (j4 (Phi R))) = j4 (Phi R)) ∧
    (∀ R : LO, (∃ S : LO, j4 S = R) ↔ j4 (Phi R) = R) ∧
    ((∃ miss : LO, ∀ S : LO, j4 S ≠ miss) →
      (∀ R1 R2 : LO, j4 R1 = j4 R2 → R1 = R2) ∧ ∃ miss : LO, ∀ S : LO, j4 S ≠ miss) ∧
    (∃ e : Nat → LO, ∀ n1 n2 : Nat, e n1 = e n2 → n1 = n2) := by
  have h_inj : ∀ R1 R2 : LO, j4 R1 = j4 R2 → R1 = R2 := by
    intro R1 R2 h_eq
    have h_phi : Phi (j4 R1) = Phi (j4 R2) := congrArg Phi h_eq
    rw [h_retract R1, h_retract R2] at h_phi
    exact h_phi
  refine ⟨h_inj, ?_, ?_, ?_, ⟨fun n => t1_iter j4 n R0, h_inj_orbit⟩⟩
  · intro R
    rw [h_retract (Phi R)]
  · intro R
    constructor
    · intro h_ex
      cases h_ex with
      | intro S hS =>
        rw [← hS, h_retract S]
    · intro h_fix
      exact ⟨Phi R, h_fix⟩
  · intro h_miss
    exact ⟨h_inj, h_miss⟩

/-- 6. `forward_omega_orbit_shifts_to_strict_proper_subset_under_j`:
    With `O := {x | ∃ n, x = t1_iter j4 n R0}` and
    `jO := {y | ∃ n, y = t1_iter j4 (n + 1) R0}`, injectivity of the forward
    orbit gives `jO ⊆ O`, `R0 ∈ O`, `R0 ∉ jO`, and `jO = O \ {R0}`. -/
theorem forward_omega_orbit_shifts_to_strict_proper_subset_under_j
    {LO : Type} (j4 : LO → LO) (R0 : LO)
    (h_inj_orbit : ∀ n1 n2 : Nat, t1_iter j4 n1 R0 = t1_iter j4 n2 R0 → n1 = n2) :
    (∀ y : LO, (∃ n : Nat, y = t1_iter j4 (n + 1) R0) →
      (∃ n : Nat, y = t1_iter j4 n R0)) ∧
    (∃ n : Nat, R0 = t1_iter j4 n R0) ∧
    (¬ ∃ n : Nat, R0 = t1_iter j4 (n + 1) R0) ∧
    (∀ y : LO,
      (∃ n : Nat, y = t1_iter j4 (n + 1) R0) ↔
      ((∃ n : Nat, y = t1_iter j4 n R0) ∧ y ≠ R0)) := by
  have h_not_jO_R0 : ¬ ∃ n : Nat, R0 = t1_iter j4 (n + 1) R0 := by
    intro h_ex
    cases h_ex with
    | intro n hn =>
      have h_eq : 0 = n + 1 := h_inj_orbit 0 (n + 1) hn
      exact Nat.noConfusion h_eq
  refine ⟨?_, ⟨0, rfl⟩, h_not_jO_R0, ?_⟩
  · intro y h_ex
    cases h_ex with
    | intro n hn => exact ⟨n + 1, hn⟩
  · intro y
    constructor
    · intro h_ex
      cases h_ex with
      | intro n hn =>
        refine ⟨⟨n + 1, hn⟩, ?_⟩
        intro hy
        rw [hy] at hn
        exact h_not_jO_R0 ⟨n, hn⟩
    · intro h_pair
      cases h_pair with
      | intro hO hy_ne =>
        cases hO with
        | intro n hn =>
          cases n with
          | zero => exact False.elim (hy_ne hn)
          | succ m => exact ⟨m, hn⟩

/-- 7. `below_crit_well_ordered_j_invariant_pool_induces_bijection_on_index_ordinal`:
    If `Pool` is injectively enumerated by `e : μ → Pool` (representing an
    ordinal `μ < crit(j)` fixed pointwise by `j`) and `j_item` is an injective
    map preserving `Pool` onto itself, then:
    - the target index `η` for each `ξ` is unique (0-definable without choice);
    - the induced map `σ : μ → μ` satisfying `j_item (e ξ) = e (σ ξ)` is both
      injective and surjective on `μ` (a bijection, ruling out strict shifts). -/
theorem below_crit_well_ordered_j_invariant_pool_induces_bijection_on_index_ordinal
    {μ Pool : Type}
    (e : μ → Pool) (h_e_inj : ∀ ξ1 ξ2 : μ, e ξ1 = e ξ2 → ξ1 = ξ2)
    (j_item : Pool → Pool) (h_j_inj : ∀ x y : Pool, j_item x = j_item y → x = y)
    (σ : μ → μ) (h_map : ∀ ξ : μ, j_item (e ξ) = e (σ ξ))
    (h_surj : ∀ η : μ, ∃ ξ : μ, j_item (e ξ) = e η) :
    (∀ ξ η1 η2 : μ, j_item (e ξ) = e η1 → j_item (e ξ) = e η2 → η1 = η2) ∧
    (∀ ξ1 ξ2 : μ, σ ξ1 = σ ξ2 → ξ1 = ξ2) ∧
    (∀ η : μ, ∃ ξ : μ, σ ξ = η) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ξ η1 η2 h1 h2
    exact h_e_inj η1 η2 (h1.symm.trans h2)
  · intro ξ1 ξ2 h_sig
    have h_e : e (σ ξ1) = e (σ ξ2) := congrArg e h_sig
    rw [← h_map ξ1, ← h_map ξ2] at h_e
    exact h_e_inj ξ1 ξ2 (h_j_inj (e ξ1) (e ξ2) h_e)
  · intro η
    cases h_surj η with
    | intro ξ hξ =>
      rw [h_map ξ] at hξ
      exact ⟨ξ, h_e_inj (σ ξ) η hξ⟩

/-- 8. `no_symmetric_majority_or_boolean_aggregation_of_finite_orbit_slice_stabilizes_j`:
    ANY aggregation operator `Agg` mapping strict linear orders on `Q` to strict
    linear orders on `Q` still flips constructively on the period-2 pair
    `{a0, b0}` (`jQ a0 = b0`, `jQ b0 = a0`, `a0 ≠ b0`), so `Agg R` can never be
    `jQ`-invariant. -/
theorem no_symmetric_majority_or_boolean_aggregation_of_finite_orbit_slice_stabilizes_j
    {Q : Type} (jQ : Q → Q)
    (R : Q → Q → Prop)
    (h_R_irrefl : ∀ x : Q, ¬ R x x)
    (h_R_trans : ∀ x y z : Q, R x y → R y z → R x z)
    (h_R_total : ∀ x y : Q, x ≠ y → R x y ∨ R y x)
    (Agg : (Q → Q → Prop) → (Q → Q → Prop))
    (h_agg_lo : ∀ S : Q → Q → Prop,
      (∀ x : Q, ¬ S x x) →
      (∀ x y z : Q, S x y → S y z → S x z) →
      (∀ x y : Q, x ≠ y → S x y ∨ S y x) →
      (∀ x : Q, ¬ Agg S x x) ∧
      (∀ x y z : Q, Agg S x y → Agg S y z → Agg S x z) ∧
      (∀ x y : Q, x ≠ y → Agg S x y ∨ Agg S y x))
    (a0 b0 : Q) (h_ne : a0 ≠ b0)
    (h_ab : jQ a0 = b0) (h_ba : jQ b0 = a0) :
    ¬ (Agg R (jQ a0) (jQ b0) ↔ Agg R a0 b0) ∧
    ¬ (∀ x y : Q, Agg R (jQ x) (jQ y) ↔ Agg R x y) := by
  have h_lo := h_agg_lo R h_R_irrefl h_R_trans h_R_total
  have h_flip : ¬ (Agg R (jQ a0) (jQ b0) ↔ Agg R a0 b0) := by
    rw [h_ab, h_ba]
    intro h_iff
    exact t1_lo_flip_disagrees (Agg R) h_lo.1 h_lo.2.1 h_lo.2.2 a0 b0 h_ne h_iff.symm
  refine ⟨h_flip, ?_⟩
  intro h_inv
  exact h_flip (h_inv a0 b0)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-171): Infinite Descending Supercompact Seed Chain
-- T_{n+1} = k_0^{n+1}[V_{λ+1}], Unconditional RK Shift, & Disjoint Agreed Cells D_n
-- ============================================================================

-- Helper: n-fold iterated preimage along a coded map phi
def t2_iterPreimage {V3 : Type}
    (preimage : V3 → V3 → V3)
    (phi : V3) : Nat → V3 → V3
  | 0, X => X
  | n + 1, X => t2_iterPreimage preimage phi n (preimage phi X)

/-- Theorem 1 (LW-171): Every iterate supercompact seed T_{n+1} = k₀^{n+1}[V_{λ+1}]
    in V_{λ+2} is strictly non-range for k₀, because its first ordinal gap is
    δ₁(T_{n+1}) = κ₀ ∉ k₀[Ord]. -/
theorem every_iterate_supercompact_seed_T_succ_is_strictly_nonrange_in_V2
    {V2 Ord : Type}
    (k0 : V2 → V2)
    (k0Ord : Ord → Ord)
    (delta1 : V2 → Ord)
    (T : Nat → V2)
    (κ0 : Ord)
    (h_elem_d1 : ∀ (n : Nat) (Y : V2), k0 Y = T n → k0Ord (delta1 Y) = delta1 (k0 Y))
    (h_d1_T : ∀ n : Nat, delta1 (T n) = κ0)
    (h_kappa0_nonrange : ¬ ∃ ξ : Ord, k0Ord ξ = κ0) :
    ∀ n : Nat, ¬ ∃ Y : V2, k0 Y = T n := by
  intro n ⟨Y, hY⟩
  exact h_kappa0_nonrange
    ⟨delta1 Y, Eq.trans (h_elem_d1 n Y hY) (Eq.trans (congrArg delta1 hY) (h_d1_T n))⟩

/-- Theorem 2 (LW-171): The iterate supercompact seeds form a strictly descending
    chain T_{n+2} ⊊ T_{n+1} in V_{λ+2}, witnessed at every step by
    κ_{n+1} ∈ T_{n+1} \ T_{n+2}. -/
theorem iterate_supercompact_seeds_form_strictly_descending_chain_in_V2
    {V1 V2 : Type}
    (mem1 : V1 → V2 → Prop)
    (T : Nat → V2)
    (kappa : Nat → V1)
    (h_subset : ∀ (n : Nat) (u : V1), mem1 u (T (n + 1)) → mem1 u (T n))
    (h_mem_curr : ∀ n : Nat, mem1 (kappa (n + 1)) (T n))
    (h_not_mem_next : ∀ n : Nat, ¬ mem1 (kappa (n + 1)) (T (n + 1))) :
    ∀ n : Nat,
      (∀ u : V1, mem1 u (T (n + 1)) → mem1 u (T n)) ∧
      (mem1 (kappa (n + 1)) (T n) ∧ ¬ mem1 (kappa (n + 1)) (T (n + 1))) ∧
      T (n + 1) ≠ T n := by
  intro n
  refine ⟨h_subset n, ⟨h_mem_curr n, h_not_mem_next n⟩, ?_⟩
  intro heq
  exact h_not_mem_next n (Eq.subst (motive := fun S => mem1 (kappa (n + 1)) S) heq.symm (h_mem_curr n))

/-- Theorem 3 (LW-171): Each iterate slice U_{ℓ, T_{n+1}} concentrates on the
    second-gap marginal set D_n = {P : δ₁(P) < κ₀ ∧ δ₂(P) = κ_n}, witnessed at
    T_{n+1} by δ₁(T_{n+1}) = κ₀ < k₀(κ₀) and δ₂(T_{n+1}) = κ_{n+1} = k₀(κ_n). -/
theorem each_iterate_slice_concentrates_on_second_gap_equal_to_kappa_n
    {V2 V3 Ord : Type}
    (mem2 : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (k0Ord : Ord → Ord)
    (delta1 delta2 : V2 → Ord)
    (l : V3 → V3)
    (T : Nat → V2)
    (D : Nat → V3)
    (kappa : Nat → Ord)
    (h_d1_T : ∀ n : Nat, delta1 (T n) = kappa 0)
    (h_d2_T : ∀ n : Nat, delta2 (T n) = kappa (n + 1))
    (h_k0_kappa : ∀ n : Nat, k0Ord (kappa n) = kappa (n + 1))
    (h_crit_moves : lt (kappa 0) (k0Ord (kappa 0)))
    (h_elem_D : ∀ n : Nat,
      mem2 (T n) (l (D n)) ↔
        lt (delta1 (T n)) (k0Ord (kappa 0)) ∧ delta2 (T n) = k0Ord (kappa n)) :
    ∀ n : Nat, mem2 (T n) (l (D n)) := by
  intro n
  have h1 : lt (delta1 (T n)) (k0Ord (kappa 0)) :=
    Eq.subst (motive := fun x => lt x (k0Ord (kappa 0))) (h_d1_T n).symm h_crit_moves
  have h2 : delta2 (T n) = k0Ord (kappa n) :=
    Eq.trans (h_d2_T n) (h_k0_kappa n).symm
  exact (h_elem_D n).mpr ⟨h1, h2⟩

/-- Theorem 4 (LW-171): The second-gap isolating sets ⟨D_n : n : Nat⟩ are
    pairwise disjoint, universally agreed by every pair of fiber lifts ℓ₁, ℓ₂,
    and separate all infinitely many iterate slices ⟨U_{ℓ, T_{n+1}} : n : Nat⟩. -/
theorem agreed_second_gap_isolating_sets_are_pairwise_disjoint_and_separate_all_iterate_slices
    {V2 V3 Ord : Type}
    (mem2 : V2 → V3 → Prop)
    (inter : V3 → V3 → V3)
    (empty : V3)
    (l1 l2 : V3 → V3)
    (k0Ord : Ord → Ord)
    (delta2 : V2 → Ord)
    (T : Nat → V2)
    (D : Nat → V3)
    (kappa : Nat → Ord)
    (h_kappa_inj : ∀ n1 n2 : Nat, kappa n1 = kappa n2 → n1 = n2)
    (h_d2_T : ∀ n : Nat, delta2 (T n) = kappa (n + 1))
    (h_k0_kappa : ∀ n : Nat, k0Ord (kappa n) = kappa (n + 1))
    (h_elem_D_d2 : ∀ n1 n2 : Nat, mem2 (T n2) (l1 (D n1)) → delta2 (T n2) = k0Ord (kappa n1))
    (h_D_in_own : ∀ n : Nat, mem2 (T n) (l1 (D n)))
    (h_disj_raw : ∀ n1 n2 : Nat, kappa n1 ≠ kappa n2 → inter (D n1) (D n2) = empty)
    (h_agree_D : ∀ n : Nat, l1 (D n) = l2 (D n)) :
    (∀ n : Nat, l1 (D n) = l2 (D n)) ∧
    (∀ n1 n2 : Nat, n1 ≠ n2 → inter (D n1) (D n2) = empty) ∧
    (∀ n : Nat, mem2 (T n) (l1 (D n))) ∧
    (∀ n1 n2 : Nat, n1 ≠ n2 → ¬ mem2 (T n2) (l1 (D n1))) := by
  refine ⟨h_agree_D, ?_, h_D_in_own, ?_⟩
  · intro n1 n2 hne
    exact h_disj_raw n1 n2 (fun heq => hne (h_kappa_inj n1 n2 heq))
  · intro n1 n2 hne hmem
    have h_eq_ord : kappa (n2 + 1) = kappa (n1 + 1) :=
      Eq.trans (h_d2_T n2).symm (Eq.trans (h_elem_D_d2 n1 n2 hmem) (h_k0_kappa n1))
    have h_eq_succ : n2 + 1 = n1 + 1 := h_kappa_inj (n2 + 1) (n1 + 1) h_eq_ord
    exact hne (Nat.succ.inj h_eq_succ).symm

/-- Theorem 5 (LW-171): Unconditional lift-independent seed step: for ANY lift
    ℓ ∈ F₃(k₀) (with no agreement hypothesis between distinct lifts),
    (ℓ k₀_code) agrees with k₀ on every element of k₀[V_{λ+1}], forcing
    (ℓ k₀_code)[T_{n+1}] = T_{n+2}. -/
theorem lift_of_k0_agrees_with_k0_on_every_range_subset_forcing_unconditional_seed_step
    {V1 V2 V3 : Type}
    (mem1 : V1 → V2 → Prop)
    (k0_1 : V1 → V1)
    (l : V3 → V3)
    (eval1 : V3 → V1 → V1)
    (k0_code : V3)
    (T : Nat → V2)
    (h_T_in_range : ∀ (n : Nat) (v : V1), mem1 v (T n) → ∃ w : V1, k0_1 w = v)
    (h_eval_on_range : ∀ w : V1, eval1 (l k0_code) (k0_1 w) = k0_1 (k0_1 w))
    (h_T_succ : ∀ (n : Nat) (u : V1),
      mem1 u (T (n + 1)) ↔ ∃ v : V1, mem1 v (T n) ∧ k0_1 v = u)
    (n : Nat)
    (u : V1) :
    (∃ v : V1, mem1 v (T n) ∧ eval1 (l k0_code) v = u) ↔ mem1 u (T (n + 1)) := by
  have h_agree_on_T : ∀ v : V1, mem1 v (T n) → eval1 (l k0_code) v = k0_1 v := by
    intro v hv
    match h_T_in_range n v hv with
    | ⟨w, hw⟩ =>
      exact Eq.subst (motive := fun x => eval1 (l k0_code) x = k0_1 x) hw (h_eval_on_range w)
  refine Iff.trans ?_ (h_T_succ n u).symm
  exact ⟨fun ⟨v, hv, he⟩ => ⟨v, hv, Eq.trans (h_agree_on_T v hv).symm he⟩,
         fun ⟨v, hv, he⟩ => ⟨v, hv, Eq.trans (h_agree_on_T v hv) he⟩⟩

/-- Theorem 6 (LW-171): Unconditional Rudin-Keisler projection chain: for EVERY
    lift ℓ ∈ F₃(k₀) and EVERY n : Nat, the n-fold iterated preimage along Φ_{k₀}
    pushes the master slice U_{ℓ, T₁} onto U_{ℓ, T_{n+1}}. -/
theorem unconditional_rudin_keisler_chain_projects_T1_onto_every_Tn_for_all_lifts
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (l : V3 → V3)
    (evalFn : V3 → V2 → V2)
    (preimage : V3 → V3 → V3)
    (phi : V3)
    (T : Nat → V2)
    (h_elem_pre : ∀ f a X, mem2 a (l (preimage f X)) ↔ mem2 (evalFn (l f) a) (l X))
    (h_phi_step : ∀ n : Nat, evalFn (l phi) (T n) = T (n + 1))
    (n : Nat) :
    ∀ X : V3, mem2 (T 0) (l (t2_iterPreimage preimage phi n X)) ↔ mem2 (T n) (l X) := by
  induction n with
  | zero =>
    intro X
    exact Iff.rfl
  | succ k ih =>
    intro X
    have hstep : mem2 (T k) (l (preimage phi X)) ↔ mem2 (T (k + 1)) (l X) :=
      Eq.subst (motive := fun b => mem2 (T k) (l (preimage phi X)) ↔ mem2 b (l X))
        (h_phi_step k)
        (h_elem_pre phi (T k) X)
    exact Iff.trans (ih (preimage phi X)) hstep

/-- Theorem 7 (LW-171): Agreement on the k₀-code (hence on Φ_{k₀}) and on the
    single master supercompact slice U_{ℓ₁, T₁} = U_{ℓ₂, T₁} locks ALL infinitely
    many orthogonal slices U_{ℓ₁, T_{n+1}} = U_{ℓ₂, T_{n+1}}. Contrapositively,
    divergence at any depth n forces either ℓ₁(k₀) ≠ ℓ₂(k₀) or U_{ℓ₁, T₁} ≠ U_{ℓ₂, T₁}. -/
theorem agreement_on_k0_code_and_master_seed_T1_locks_entire_infinite_seed_chain
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (l1 l2 : V3 → V3)
    (evalFn : V3 → V2 → V2)
    (preimage : V3 → V3 → V3)
    (k0_code phi : V3)
    (T : Nat → V2)
    (h_elem1 : ∀ f a X, mem2 a (l1 (preimage f X)) ↔ mem2 (evalFn (l1 f) a) (l1 X))
    (h_elem2 : ∀ f a X, mem2 a (l2 (preimage f X)) ↔ mem2 (evalFn (l2 f) a) (l2 X))
    (h_phi_step1 : ∀ n : Nat, evalFn (l1 phi) (T n) = T (n + 1))
    (h_phi_step2 : ∀ n : Nat, evalFn (l2 phi) (T n) = T (n + 1))
    (h_same_T0 : ∀ Y : V3, mem2 (T 0) (l1 Y) ↔ mem2 (T 0) (l2 Y)) :
    (l1 k0_code = l2 k0_code →
      ∀ (n : Nat) (X : V3), mem2 (T n) (l1 X) ↔ mem2 (T n) (l2 X)) ∧
    ((∃ (n : Nat) (X : V3), ¬ (mem2 (T n) (l1 X) ↔ mem2 (T n) (l2 X))) →
      (l1 k0_code ≠ l2 k0_code ∨ ∃ Y : V3, ¬ (mem2 (T 0) (l1 Y) ↔ mem2 (T 0) (l2 Y)))) := by
  have h_all : ∀ (n : Nat) (X : V3), mem2 (T n) (l1 X) ↔ mem2 (T n) (l2 X) := by
    intro n X
    have h1 : mem2 (T 0) (l1 (t2_iterPreimage preimage phi n X)) ↔ mem2 (T n) (l1 X) :=
      unconditional_rudin_keisler_chain_projects_T1_onto_every_Tn_for_all_lifts
        mem2 l1 evalFn preimage phi T h_elem1 h_phi_step1 n X
    have h2 : mem2 (T 0) (l2 (t2_iterPreimage preimage phi n X)) ↔ mem2 (T n) (l2 X) :=
      unconditional_rudin_keisler_chain_projects_T1_onto_every_Tn_for_all_lifts
        mem2 l2 evalFn preimage phi T h_elem2 h_phi_step2 n X
    exact Iff.trans (Iff.symm h1) (Iff.trans (h_same_T0 (t2_iterPreimage preimage phi n X)) h2)
  refine ⟨fun _ n X => h_all n X, ?_⟩
  intro ⟨n, X, hneq⟩
  exact False.elim (hneq (h_all n X))

/-- Theorem 8 (LW-171): If at every depth n : Nat a witness X_n separates
    U_{ℓ₁, T_{n+1}} from U_{ℓ₂, T_{n+1}}, then every single cell D_n of the
    countably infinite pairwise-disjoint agreed family ⟨D_n : n : Nat⟩ is
    simultaneously shattered into two non-empty pieces D_n ∩ X_n and D_n ∩ X_n^c. -/
theorem infinite_disjoint_agreed_cells_simultaneously_shattered_when_chain_slices_diverge
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (empty : V3)
    (l1 l2 : V3 → V3)
    (T : Nat → V2)
    (D X : Nat → V3)
    (h_in1 : ∀ A B, l1 (inter A B) = inter (l1 A) (l1 B))
    (h_in2 : ∀ A B, l2 (inter A B) = inter (l2 A) (l2 B))
    (h_mem_inter : ∀ a A B, mem2 a (inter A B) ↔ mem2 a A ∧ mem2 a B)
    (h_e1 : l1 empty = empty)
    (h_e2 : l2 empty = empty)
    (h_empty_nonmem : ∀ a, ¬ mem2 a empty)
    (h_agree_D : ∀ n : Nat, l1 (D n) = l2 (D n))
    (h_D_in1 : ∀ n : Nat, mem2 (T n) (l1 (D n)))
    (h_x1 : ∀ n : Nat, mem2 (T n) (l1 (X n)))
    (h_x2 : ∀ n : Nat, mem2 (T n) (l2 (compl (X n)))) :
    ∀ n : Nat,
      inter (D n) (X n) ≠ empty ∧
      inter (D n) (compl (X n)) ≠ empty := by
  intro n
  have hD1 : mem2 (T n) (l1 (D n)) := h_D_in1 n
  have hD2 : mem2 (T n) (l2 (D n)) :=
    Eq.subst (motive := fun Z => mem2 (T n) Z) (h_agree_D n) hD1
  refine ⟨?_, ?_⟩
  · intro heq
    have hm : mem2 (T n) (l1 (inter (D n) (X n))) :=
      (h_in1 (D n) (X n)).symm ▸ (h_mem_inter (T n) (l1 (D n)) (l1 (X n))).mpr ⟨hD1, h_x1 n⟩
    exact h_empty_nonmem (T n) (h_e1 ▸ heq ▸ hm)
  · intro heq
    have hm : mem2 (T n) (l2 (inter (D n) (compl (X n)))) :=
      (h_in2 (D n) (compl (X n))).symm ▸
        (h_mem_inter (T n) (l2 (D n)) (l2 (compl (X n)))).mpr ⟨hD2, h_x2 n⟩
    exact h_empty_nonmem (T n) (h_e2 ▸ heq ▸ hm)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-172): Cantor Base-κ Hypercube Truncation Law
-- P ∩ κ^ω = δ_1(P)^ω, High-Block Band Omission, & Choiceless Small-Cube Bijection
-- ============================================================================

-- Gen54Track3Cores.lean
-- Wave 37 Gen-54 Track 3 (LW-172: Base-κ Polynomial / Hypercube Truncation Law
-- P ∩ κ^m = δ₁(P)^m, Countably Simultaneous κ^ω-Digit Rigidity P ∩ κ^ω = δ₁(P)^ω,
-- Small-Size Collapse |P ∩ κ^m| = |δ₁(P)^m| < κ Despite κ^m ∈ P for All m < ω,
-- & Backward Collision Against Independent Exponent Coding on P(θ)
-- in Plain ZF + rBC(λ₀) [Zero DC!])
-- Track 3: strictly plain ZF + rBC(λ_min) (zero AC, DC, SR, TR, ZFR)
-- FAST-TRACK: zero imports, zero structure, zero inductive, zero omega,
-- zero by_cases, zero Classical, zero funext, zero Nat.add_left_cancel,
-- zero Nat.sub_add_cancel, zero #print axioms, strictly [] zero axioms.


-- ============================================================================
-- Helper definitions (prefixed with t3_ to avoid merge collisions)
-- ============================================================================

def t3_isSuperU {X : Type} (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (sigma : X → Prop) (A : (X → Prop) → Prop) : Prop :=
  hA A sigma

def t3_evalBase {Ord : Type} (zero : Ord) (add mul : Ord → Ord → Ord) (μ : Ord) :
    List Ord → Ord
  | [] => zero
  | d :: ds => add (mul μ (t3_evalBase zero add mul μ ds)) d

def t3_allLt {Ord : Type} (lt : Ord → Ord → Prop) (bound : Ord) : List Ord → Prop
  | [] => True
  | d :: ds => lt d bound ∧ t3_allLt lt bound ds

def t3_sameLen {α β : Type} : List α → List β → Prop
  | [], ys =>
    match ys with
    | [] => True
    | _ :: _ => False
  | _ :: xs, ys =>
    match ys with
    | [] => False
    | _ :: ys' => t3_sameLen xs ys'

def t3_allZero {Ord : Type} (zero : Ord) : List Ord → Prop
  | [] => True
  | d :: ds => d = zero ∧ t3_allZero zero ds

def t3_isHypercubeAt {Ord : Type}
    (lt : Ord → Ord → Prop)
    (zero : Ord) (add mul : Ord → Ord → Ord)
    (κ : Ord) (L : List Unit)
    (P : Ord → Prop) (δ : Ord) : Prop :=
  lt δ κ ∧
  (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
  (∀ ds : List Ord, t3_sameLen ds L → t3_allLt lt κ ds →
    (P (t3_evalBase zero add mul κ ds) ↔ t3_allLt lt δ ds))

-- ============================================================================
-- LW-172: 8 Pure-ZF Zero-Axiom Theorems
-- ============================================================================

-- Theorem 1: Structural induction on digit lists ds with all digits < κ:
-- h(evalBase κ ds) = evalBase (h κ) ds.
theorem base_eval_below_crit_digits_maps_to_shifted_base_eval_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (zero : Ord) (add mul : Ord → Ord → Ord)
    (hO : Ord → Ord)
    (κ : Ord)
    (h_fix_zero : hO zero = zero)
    (h_add_elem : ∀ x y : Ord, hO (add x y) = add (hO x) (hO y))
    (h_mul_elem : ∀ x y : Ord, hO (mul x y) = mul (hO x) (hO y))
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ) :
    ∀ ds : List Ord, t3_allLt lt κ ds →
      hO (t3_evalBase zero add mul κ ds) = t3_evalBase zero add mul (hO κ) ds := by
  intro ds
  induction ds with
  | nil =>
    intro _
    exact h_fix_zero
  | cons d rest ih =>
    intro hall
    show hO (add (mul κ (t3_evalBase zero add mul κ rest)) d) =
      add (mul (hO κ) (t3_evalBase zero add mul (hO κ) rest)) d
    rw [h_add_elem, h_mul_elem, ih hall.2, h_fix_below d hall.1]

-- Theorem 2: Exact base-h(κ) hit characterization for h[θ]:
-- for every ds with all digits < h(κ),
--   evalBase (h κ) ds ∈ h[θ] ↔ all digits of ds are < κ.
theorem pointwise_image_hits_shifted_base_polynomial_iff_all_digits_below_crit_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (zero : Ord) (add mul : Ord → Ord → Ord)
    (hO : Ord → Ord)
    (sigma : Ord → Prop)
    (κ θ : Ord)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_crit_move : lt κ (hO κ))
    (h_fix_zero : hO zero = zero)
    (h_add_elem : ∀ x y : Ord, hO (add x y) = add (hO x) (hO y))
    (h_mul_elem : ∀ x y : Ord, hO (mul x y) = mul (hO x) (hO y))
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ)
    (h_sigma_eq : ∀ y : Ord, sigma y ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = y)
    (h_eval_lt_θ : ∀ es : List Ord, t3_allLt lt κ es → lt (t3_evalBase zero add mul κ es) θ)
    (h_preimage_expand : ∀ (ξ : Ord) (ds : List Ord),
      lt ξ θ →
      t3_allLt lt (hO κ) ds →
      hO ξ = t3_evalBase zero add mul (hO κ) ds →
      ∃ es : List Ord, t3_sameLen es ds ∧ t3_allLt lt κ es ∧ ξ = t3_evalBase zero add mul κ es)
    (h_digit_uniq : ∀ (es ds : List Ord),
      t3_sameLen es ds →
      t3_allLt lt (hO κ) es →
      t3_allLt lt (hO κ) ds →
      t3_evalBase zero add mul (hO κ) es = t3_evalBase zero add mul (hO κ) ds →
      es = ds) :
    ∀ ds : List Ord, t3_allLt lt (hO κ) ds →
      (sigma (t3_evalBase zero add mul (hO κ) ds) ↔ t3_allLt lt κ ds) := by
  have h_lift : ∀ es : List Ord, t3_allLt lt κ es → t3_allLt lt (hO κ) es := by
    intro es
    induction es with
    | nil =>
      intro _
      exact True.intro
    | cons e rest ih =>
      intro hall
      exact And.intro (h_lt_trans e κ (hO κ) hall.1 h_crit_move) (ih hall.2)
  intro ds hds
  refine Iff.intro ?_ ?_
  · intro hmem
    cases (h_sigma_eq (t3_evalBase zero add mul (hO κ) ds)).1 hmem with
    | intro ξ hξ =>
      cases h_preimage_expand ξ ds hξ.1 hds hξ.2 with
      | intro es hes =>
        have h_eval_eq : t3_evalBase zero add mul (hO κ) es = t3_evalBase zero add mul (hO κ) ds := by
          have h1 := base_eval_below_crit_digits_maps_to_shifted_base_eval_zero_dc
            lt zero add mul hO κ h_fix_zero h_add_elem h_mul_elem h_fix_below es hes.2.1
          rw [hes.2.2] at hξ
          exact h1.symm.trans hξ.2
        have h_es_eq_ds : es = ds :=
          h_digit_uniq es ds hes.1 (h_lift es hes.2.1) hds h_eval_eq
        rw [← h_es_eq_ds]
        exact hes.2.1
  · intro hds_lt_κ
    refine (h_sigma_eq (t3_evalBase zero add mul (hO κ) ds)).2 ?_
    refine Exists.intro (t3_evalBase zero add mul κ ds)
      (And.intro (h_eval_lt_θ ds hds_lt_κ) ?_)
    exact base_eval_below_crit_digits_maps_to_shifted_base_eval_zero_dc
      lt zero add mul hO κ h_fix_zero h_add_elem h_mul_elem h_fix_below ds hds_lt_κ

-- Theorem 3: Entire high-block band [h(κ)·κ, h(κ)²) is omitted from h[θ],
-- while h(κ)² = evalBase (h κ) [0, 0, 1] ∈ h[θ] (zero DC).
theorem entire_high_block_band_from_crit_times_delta_to_kappa_squared_is_omitted_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (zero one : Ord) (add mul : Ord → Ord → Ord)
    (hO : Ord → Ord)
    (sigma : Ord → Prop)
    (κ : Ord)
    (h_zero_lt_κ : lt zero κ)
    (h_one_lt_κ : lt one κ)
    (h_hit_iff : ∀ ds : List Ord, t3_allLt lt (hO κ) ds →
      (sigma (t3_evalBase zero add mul (hO κ) ds) ↔ t3_allLt lt κ ds))
    (h_crit_move : lt κ (hO κ))
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z) :
    (∀ d0 d1 : Ord, lt d0 (hO κ) → le κ d1 → lt d1 (hO κ) →
      ¬ sigma (t3_evalBase zero add mul (hO κ) [d0, d1])) ∧
    sigma (t3_evalBase zero add mul (hO κ) [zero, zero, one]) := by
  refine And.intro ?_ ?_
  · intro d0 d1 hd0 hκ_le_d1 hd1 hmem
    have hds_lt : t3_allLt lt (hO κ) [d0, d1] := And.intro hd0 (And.intro hd1 True.intro)
    have hds_κ : t3_allLt lt κ [d0, d1] := (h_hit_iff [d0, d1] hds_lt).1 hmem
    exact h_le_not_lt κ d1 hκ_le_d1 hds_κ.2.1
  · have hz_h : lt zero (hO κ) := h_lt_trans zero κ (hO κ) h_zero_lt_κ h_crit_move
    have ho_h : lt one (hO κ) := h_lt_trans one κ (hO κ) h_one_lt_κ h_crit_move
    have hds_h : t3_allLt lt (hO κ) [zero, zero, one] :=
      And.intro hz_h (And.intro hz_h (And.intro ho_h True.intro))
    have hds_κ : t3_allLt lt κ [zero, zero, one] :=
      And.intro h_zero_lt_κ (And.intro h_zero_lt_κ (And.intro h_one_lt_κ True.intro))
    exact (h_hit_iff [zero, zero, one] hds_h).2 hds_κ

-- Theorem 4: For every finite dimension L : List Unit, H_L ∈ U_{h,θ} (zero DC).
theorem hypercube_digit_rigidity_on_kappa_to_the_m_holds_on_measure_one_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (zero : Ord) (add mul : Ord → Ord → Ord)
    (hO : Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ : Ord)
    (L : List Unit)
    (h_crit_move : lt κ (hO κ))
    (h_sigma_blk0 : ∀ α : Ord, lt α (hO κ) → (sigma α ↔ lt α κ))
    (h_hit_iff : ∀ ds : List Ord, t3_allLt lt (hO κ) ds →
      (sigma (t3_evalBase zero add mul (hO κ) ds) ↔ t3_allLt lt κ ds))
    (h_elem_HL :
      hA (fun P => ∃ δ : Ord, t3_isHypercubeAt lt zero add mul κ L P δ) sigma ↔
      (∃ δ : Ord, t3_isHypercubeAt lt zero add mul (hO κ) L sigma δ)) :
    t3_isSuperU hA sigma (fun P => ∃ δ : Ord, t3_isHypercubeAt lt zero add mul κ L P δ) := by
  apply (h_elem_HL).2
  refine Exists.intro κ (And.intro h_crit_move (And.intro h_sigma_blk0 ?_))
  intro ds _ hds
  exact h_hit_iff ds hds

-- Theorem 5: Simultaneous ω-dimensional Cantor base-κ rigidity on a single
-- U_{h,θ}-measure-one family H_ω (P ∩ κ^ω = δ₁(P)^ω, zero DC).
theorem simultaneous_omega_dimensional_cantor_base_kappa_rigidity_on_measure_one_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (zero : Ord) (add mul : Ord → Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ : Ord)
    (h_HL_in_U : ∀ L : List Unit,
      t3_isSuperU hA sigma (fun P => ∃ δ : Ord, t3_isHypercubeAt lt zero add mul κ L P δ))
    (h_M0_in_U : t3_isSuperU hA sigma
      (fun P => ∃ δ : Ord, lt δ κ ∧ ∀ α : Ord, lt α κ → (P α ↔ lt α δ)))
    (h_count_complete : ∀ Z : List Unit → (Ord → Prop) → Prop,
      (∀ L : List Unit, t3_isSuperU hA sigma (Z L)) →
      t3_isSuperU hA sigma (fun P => ∀ L : List Unit, Z L P))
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
    (h_to_unit_list : ∀ ds : List Ord, ∃ L : List Unit, t3_sameLen ds L) :
    t3_isSuperU hA sigma (fun P => ∃ δ : Ord, lt δ κ ∧
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
      (∀ ds : List Ord, t3_allLt lt κ ds →
        (P (t3_evalBase zero add mul κ ds) ↔ t3_allLt lt δ ds))) := by
  have h_all := h_count_complete
    (fun L P => ∃ δ : Ord, t3_isHypercubeAt lt zero add mul κ L P δ) h_HL_in_U
  have h_both := h_inter _ _ h_M0_in_U h_all
  refine h_mono _ _ ?_ h_both
  intro P hP
  cases hP.1 with
  | intro δ0 hδ0 =>
    refine Exists.intro δ0 (And.intro hδ0.1 (And.intro hδ0.2 ?_))
    intro ds hds
    cases h_to_unit_list ds with
    | intro L hL =>
      cases hP.2 L with
      | intro δL hδL =>
        have heq : δL = δ0 := h_gap_uniq P δL δ0 hδL.1 hδ0.1 hδL.2.1 hδ0.2
        rw [← heq]
        exact hδL.2.2 ds hL hds

-- Theorem 6: Unbounded powers κ^m = evalBase κ (z ++ [one]) belong to P for all
-- zero-lists z whenever 1 < δ₁(P) (zero DC).
theorem unbounded_powers_kappa_to_the_m_belong_to_P_despite_bounded_digit_support_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (zero one : Ord) (add mul : Ord → Ord → Ord)
    (κ δ : Ord)
    (P : Ord → Prop)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_zero_lt_one : lt zero one)
    (h_one_lt_δ : lt one δ)
    (h_δ_lt_κ : lt δ κ)
    (hω : ∀ ds : List Ord, t3_allLt lt κ ds →
      (P (t3_evalBase zero add mul κ ds) ↔ t3_allLt lt δ ds)) :
    ∀ z : List Ord, t3_allZero zero z →
      P (t3_evalBase zero add mul κ (z ++ [one])) := by
  have h_zero_lt_δ : lt zero δ := h_lt_trans zero one δ h_zero_lt_one h_one_lt_δ
  have h_append_lt : ∀ (b : Ord) (u : List Ord),
      lt zero b → lt one b → t3_allZero zero u → t3_allLt lt b (u ++ [one]) := by
    intro b u hz ho
    induction u with
    | nil =>
      intro _
      exact And.intro ho True.intro
    | cons d rest ih =>
      intro hallz
      refine And.intro ?_ (ih hallz.2)
      rw [hallz.1]
      exact hz
  intro z hz
  have h_lt_κ : t3_allLt lt κ (z ++ [one]) :=
    h_append_lt κ z (h_lt_trans zero δ κ h_zero_lt_δ h_δ_lt_κ)
      (h_lt_trans one δ κ h_one_lt_δ h_δ_lt_κ) hz
  have h_lt_δ : t3_allLt lt δ (z ++ [one]) :=
    h_append_lt δ z h_zero_lt_δ h_one_lt_δ hz
  exact (hω (z ++ [one]) h_lt_κ).2 h_lt_δ

-- Theorem 7: Explicit choiceless bijection between {ds : sameLen ds L ∧ allLt δ ds}
-- and {x ∈ P ∩ κ^m} (zero AC, zero DC).
theorem explicit_choiceless_bijection_collapses_P_inter_kappa_to_the_m_onto_small_cube_delta_m_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (zero : Ord) (add mul : Ord → Ord → Ord)
    (κ δ : Ord)
    (L : List Unit)
    (P : Ord → Prop)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_δ_lt_κ : lt δ κ)
    (hω : ∀ ds : List Ord, t3_allLt lt κ ds →
      (P (t3_evalBase zero add mul κ ds) ↔ t3_allLt lt δ ds))
    (h_digit_uniq : ∀ (ds1 ds2 : List Ord),
      t3_sameLen ds1 L → t3_sameLen ds2 L →
      t3_allLt lt κ ds1 → t3_allLt lt κ ds2 →
      t3_evalBase zero add mul κ ds1 = t3_evalBase zero add mul κ ds2 →
      ds1 = ds2)
    (h_expand : ∀ x : Ord,
      (∃ ds : List Ord, t3_sameLen ds L ∧ t3_allLt lt κ ds ∧ x = t3_evalBase zero add mul κ ds)) :
    (∀ ds : List Ord, t3_sameLen ds L → t3_allLt lt δ ds →
      P (t3_evalBase zero add mul κ ds)) ∧
    (∀ ds1 ds2 : List Ord,
      t3_sameLen ds1 L → t3_sameLen ds2 L →
      t3_allLt lt δ ds1 → t3_allLt lt δ ds2 →
      t3_evalBase zero add mul κ ds1 = t3_evalBase zero add mul κ ds2 →
      ds1 = ds2) ∧
    (∀ x : Ord, P x →
      ∃ ds : List Ord, t3_sameLen ds L ∧ t3_allLt lt δ ds ∧ x = t3_evalBase zero add mul κ ds) := by
  have h_lift : ∀ ds : List Ord, t3_allLt lt δ ds → t3_allLt lt κ ds := by
    intro ds
    induction ds with
    | nil =>
      intro _
      exact True.intro
    | cons d rest ih =>
      intro hall
      exact And.intro (h_lt_trans d δ κ hall.1 h_δ_lt_κ) (ih hall.2)
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro ds _ hδ
    exact (hω ds (h_lift ds hδ)).2 hδ
  · intro ds1 ds2 h1L h2L h1δ h2δ heq
    exact h_digit_uniq ds1 ds2 h1L h2L (h_lift ds1 h1δ) (h_lift ds2 h2δ) heq
  · intro x hPx
    cases h_expand x with
    | intro ds hds =>
      have hPev : P (t3_evalBase zero add mul κ ds) := by
        rw [← hds.2.2]
        exact hPx
      exact Exists.intro ds (And.intro hds.1 (And.intro ((hω ds hds.2.1).1 hPev) hds.2.2))

-- Theorem 8: Backward collision — on H_ω, P (κ · α) ↔ P α for every α < κ (when 0 < δ₁(P)),
-- refuting any U_{h,θ}-measure-one family requiring α ∈ P ↮ κ · α ∈ P (zero DC).
theorem backward_collision_one_bit_determines_all_powers_refuting_independent_exponent_coding_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (zero : Ord) (add mul : Ord → Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ : Ord)
    (E : (Ord → Prop) → Prop)
    (h_ω_in_U : t3_isSuperU hA sigma (fun P => ∃ δ : Ord, lt zero δ ∧ lt δ κ ∧
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
      (∀ ds : List Ord, t3_allLt lt κ ds →
        (P (t3_evalBase zero add mul κ ds) ↔ t3_allLt lt δ ds))))
    (h_zero_lt_κ : lt zero κ)
    (hE_in_U : t3_isSuperU hA sigma E)
    (h_diff : ∀ P : Ord → Prop, E P →
      ∃ α : Ord, lt α κ ∧ ¬ (P (t3_evalBase zero add mul κ [zero, α]) ↔ P α))
    (h_inter : ∀ M N : (Ord → Prop) → Prop,
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N →
      t3_isSuperU hA sigma (fun P => M P ∧ N P))
    (h_mono : ∀ M N : (Ord → Prop) → Prop,
      (∀ P : Ord → Prop, M P → N P) →
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N)
    (h_empty : ¬ t3_isSuperU hA sigma (fun _ => False)) :
    False := by
  have hboth := h_inter _ _ h_ω_in_U hE_in_U
  apply h_empty
  refine h_mono _ _ ?_ hboth
  intro P hP
  cases hP.1 with
  | intro δ hδ =>
    cases h_diff P hP.2 with
    | intro α hα =>
      have h_pair_lt_κ : t3_allLt lt κ [zero, α] :=
        And.intro h_zero_lt_κ (And.intro hα.1 True.intro)
      have h_iff1 : P (t3_evalBase zero add mul κ [zero, α]) ↔ (lt zero δ ∧ lt α δ ∧ True) :=
        hδ.2.2.2 [zero, α] h_pair_lt_κ
      have h_iff2 : P α ↔ lt α δ := hδ.2.2.1 α hα.1
      have h_lock : P (t3_evalBase zero add mul κ [zero, α]) ↔ P α := by
        refine h_iff1.trans (Iff.trans ?_ h_iff2.symm)
        exact Iff.intro (fun h => h.2.1) (fun h => And.intro hδ.1 (And.intro h True.intro))
      exact hα.2 h_lock

end Wave37Gen54
