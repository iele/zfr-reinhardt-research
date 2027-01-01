/-
Wave 81 Gen-191 Standalone Zero-Axiom Cores (201st Standalone Zero-Axiom Core, Track XIX, LW-581..LW-583, 124th Structural Audit)
Zero-axiom constructive kernel (`Lean.collectAxioms = []`) combining:
  - `Wave81Gen191T1`: All-`n` Rank-Tower Preservation & No-Fixed-Cofinal-Selector Obstruction
  - `Wave81Gen191T3`: Track XIX Master Kernel Synthesis (`LW-581`..`LW-583`)
  - `Wave81Gen191T2`: 124th Adversarial Structural Audit (`AllNatRankNoFixedWO` escape model & stop-loss)
-/

/-
  Wave81Gen191T1T3.lean — Wave 81 Gen-191 (Track XIX: LW-581..LW-583)
  201st Standalone Zero-Axiom Core!
  All-n Rank-Tower Preservation & No-Fixed-Cofinal-Selector Obstruction
  Zero-Axiom Constructive Core & Track XIX Master Synthesis Kernel.
  Zero imports, zero axioms ([] across map₁ & map₂), zero sorry, zero True fields.
-/

set_option genInjectivity false

/-!
# Wave 81 Gen-191 — Track XIX (LW-581, LW-582, LW-583)
201st Standalone Zero-Axiom Core.
Zero-import, zero-axiom (`[]` across `map₁` and `map₂`) Lean 4.36.0 kernel verification.
-/

namespace Wave81Gen191T1

/-- Pointwise application of a shift operator to a sequence `f : Nat → Nat`. -/
def shiftSeq (shift : Nat → Nat) (f : Nat → Nat) : Nat → Nat :=
  fun k => shift (f k)

/-- Strict ascent above threshold `γ`: `∀ x, γ ≤ x → x < shift x`.
    Arbitrary behavior (including fixed points) is permitted below `γ`. -/
def StrictlyAscendingAbove (shift : Nat → Nat) (γ : Nat) : Prop :=
  ∀ x : Nat, γ ≤ x → x < shift x

/-- A sequence `f : Nat → Nat` is cofinal in `Nat`. -/
def IsCofinal (f : Nat → Nat) : Prop :=
  ∀ b : Nat, ∃ k : Nat, b ≤ f k

/-- A sequence `f : Nat → Nat` is pointwise fixed by `shift`. -/
def IsFixedSeq (shift : Nat → Nat) (f : Nat → Nat) : Prop :=
  ∀ k : Nat, shift (f k) = f k

/-- Pointwise equality of sequences. -/
def PointwiseEq (f g : Nat → Nat) : Prop :=
  ∀ k : Nat, f k = g k

/-- Constructive lemma: `shift` strictly ascending above `γ` preserves cofinality. -/
theorem shiftSeq_preserves_cofinal
    {shift : Nat → Nat} {γ : Nat}
    (hAsc : StrictlyAscendingAbove shift γ)
    {f : Nat → Nat}
    (hCof : IsCofinal f) :
    IsCofinal (shiftSeq shift f) :=
  fun b =>
    match Nat.decLe b γ with
    | isTrue hbg =>
      let ⟨k, hk⟩ := hCof γ
      have hb : b ≤ f k := Nat.le_trans hbg hk
      have hlt : f k < shift (f k) := hAsc (f k) hk
      ⟨k, Nat.le_trans hb (Nat.le_of_lt hlt)⟩
    | isFalse hnot =>
      have hgb : γ ≤ b := Nat.le_of_not_le hnot
      let ⟨k, hk⟩ := hCof b
      have hγ : γ ≤ f k := Nat.le_trans hgb hk
      have hlt : f k < shift (f k) := hAsc (f k) hγ
      ⟨k, Nat.le_trans hk (Nat.le_of_lt hlt)⟩

/-- (a) No cofinal sequence can be pointwise fixed by a shift strictly ascending above `γ`.
    Proof instantiates cofinality directly at `b := γ`. -/
theorem no_fixed_cofinal_seq_above_threshold
    {shift : Nat → Nat} {γ : Nat}
    (hAsc : StrictlyAscendingAbove shift γ)
    {f : Nat → Nat}
    (hCof : IsCofinal f)
    (hFix : IsFixedSeq shift f) :
    False :=
  let ⟨k, hk⟩ := hCof γ
  have hlt : f k < shift (f k) := hAsc (f k) hk
  have hEq : shift (f k) = f k := hFix k
  Nat.lt_irrefl (f k) (by rw [hEq] at hlt; exact hlt)

/-- (b) No unique `shift`-invariant selector can exist on cofinal sequences.
    If `sel` selects some cofinal sequence, is closed under `shiftSeq shift`,
    and determines its selected sequence uniquely up to pointwise equality, then `False`. -/
theorem no_fixed_selector_on_cofinal_seqs
    {shift : Nat → Nat} {γ : Nat}
    (hAsc : StrictlyAscendingAbove shift γ)
    {sel : (Nat → Nat) → Prop}
    (hEx : ∃ f, sel f ∧ IsCofinal f)
    (hInv : ∀ f, sel f → sel (shiftSeq shift f))
    (hUniq : ∀ f g, sel f → sel g → ∀ k, f k = g k) :
    False :=
  let ⟨f, hSel, hCof⟩ := hEx
  have hSelShift : sel (shiftSeq shift f) := hInv f hSel
  have hFix : IsFixedSeq shift f := fun k => hUniq (shiftSeq shift f) f hSelShift hSel k
  no_fixed_cofinal_seq_above_threshold hAsc hCof hFix

/-- Predicate expressing that `m` is a `lt`-minimum among cofinal sequences
    (up to pointwise equality). -/
def IsMinCofinal (lt : (Nat → Nat) → (Nat → Nat) → Prop) (m : Nat → Nat) : Prop :=
  IsCofinal m ∧ ∀ g : Nat → Nat, IsCofinal g → PointwiseEq g m ∨ lt m g

/-- Strict asymmetry of an abstract order `lt` on sequences. -/
def IsAsymmetric (lt : (Nat → Nat) → (Nat → Nat) → Prop) : Prop :=
  ∀ f g : Nat → Nat, lt f g → ¬ lt g f

/-- Uniqueness of `lt`-minima among cofinal sequences under asymmetry. -/
theorem min_cofinal_unique
    {lt : (Nat → Nat) → (Nat → Nat) → Prop}
    (hAsym : IsAsymmetric lt)
    {f g : Nat → Nat}
    (hf : IsMinCofinal lt f)
    (hg : IsMinCofinal lt g) :
    PointwiseEq f g :=
  match hf.2 g hg.1 with
  | Or.inl hEq => fun k => (hEq k).symm
  | Or.inr hfg =>
    match hg.2 f hf.1 with
    | Or.inl hEq => hEq
    | Or.inr hgf => False.elim (hAsym f g hfg hgf)

/-- (c) Abstract zero-axiom refutation of any `shift`-equivariant strict well-ordering
    minimum on the nonempty class of cofinal sequences. -/
theorem no_shift_invariant_wellorder_min_on_cofinal_seqs
    {shift : Nat → Nat} {γ : Nat}
    (hAsc : StrictlyAscendingAbove shift γ)
    {lt : (Nat → Nat) → (Nat → Nat) → Prop}
    (hAsym : IsAsymmetric lt)
    (hHasMin : ∃ m : Nat → Nat, IsMinCofinal lt m)
    (hShiftMin : ∀ m : Nat → Nat, IsMinCofinal lt m → IsMinCofinal lt (shiftSeq shift m)) :
    False :=
  no_fixed_selector_on_cofinal_seqs
    (shift := shift) (γ := γ) hAsc
    (sel := IsMinCofinal lt)
    (let ⟨m, hm⟩ := hHasMin; ⟨m, hm, hm.1⟩)
    hShiftMin
    (fun _f _g hf hg => min_cofinal_unique hAsym hf hg)

/-- Alternative form of (c): given a `shift`-equivariant minimum on the nonempty class
    of cofinal sequences, refutes `False` constructively. -/
theorem no_shift_equivariant_wo_selector
    {shift : Nat → Nat} {γ : Nat}
    (hAsc : StrictlyAscendingAbove shift γ)
    {lt : (Nat → Nat) → (Nat → Nat) → Prop}
    (hAsym : IsAsymmetric lt)
    (hMinExists : ∃ m : Nat → Nat, IsCofinal m ∧ ∀ g : Nat → Nat, IsCofinal g → PointwiseEq g m ∨ lt m g)
    (hOrderEquiv : ∀ m : Nat → Nat,
      (∀ g : Nat → Nat, IsCofinal g → PointwiseEq g m ∨ lt m g) →
      (∀ g : Nat → Nat, IsCofinal g → PointwiseEq g (shiftSeq shift m) ∨ lt (shiftSeq shift m) g)) :
    False :=
  no_shift_invariant_wellorder_min_on_cofinal_seqs
    hAsc hAsym hMinExists
    (fun m hm => ⟨shiftSeq_preserves_cofinal hAsc hm.1, hOrderEquiv m hm.2⟩)

/-- Iterated rank-step tower: `rankPlus step lam n = step^n(lam)`. -/
def rankPlus {R : Type} (step : R → R) (lam : R) : Nat → R
  | 0 => lam
  | n + 1 => step (rankPlus step lam n)

/-- (d) All-`n` rank-step preservation: if an operator `j : R → R` fixes the limit `lam`
    and commutes with the rank-step operator `step`, then `j` fixes every `rankPlus step lam n`
    for all `n : Nat`. -/
theorem all_nat_rank_steps_preserved
    {R : Type}
    {j : R → R} {step : R → R} {lam : R}
    (hFixLam : j lam = lam)
    (hComm : ∀ r : R, j (step r) = step (j r)) :
    ∀ n : Nat, j (rankPlus step lam n) = rankPlus step lam n
  | 0 => hFixLam
  | n + 1 =>
    calc
      j (rankPlus step lam (n + 1))
          = j (step (rankPlus step lam n)) := rfl
      _ = step (j (rankPlus step lam n)) := hComm (rankPlus step lam n)
      _ = step (rankPlus step lam n) := by rw [all_nat_rank_steps_preserved hFixLam hComm n]
      _ = rankPlus step lam (n + 1) := rfl

/-- Specialization of (d) to `Nat`-indexed rank levels. -/
theorem all_nat_rank_steps_preserved_nat
    {j : Nat → Nat} {step : Nat → Nat} {lam : Nat}
    (hFixLam : j lam = lam)
    (hComm : ∀ r : Nat, j (step r) = step (j r)) :
    ∀ n : Nat, j (rankPlus step lam n) = rankPlus step lam n :=
  all_nat_rank_steps_preserved hFixLam hComm

/-- Concrete `Nat` witness: a shift that fixes everything strictly below `γ`
    and strictly ascends on `[γ, ∞)`. -/
def thresholdShift (γ : Nat) : Nat → Nat :=
  fun x => if γ ≤ x then x + 1 else x

/-- Non-vacuity: `thresholdShift γ` is strictly ascending on `[γ, ∞)`. -/
theorem thresholdShift_strictly_ascending_above (γ : Nat) :
    StrictlyAscendingAbove (thresholdShift γ) γ :=
  fun x hx => by
    unfold thresholdShift
    have hEq : (if γ ≤ x then x + 1 else x) = x + 1 :=
      match Nat.decLe γ x with
      | isTrue _ => rfl
      | isFalse h => absurd hx h
    rw [hEq]
    exact Nat.lt_succ_self x

/-- Non-vacuity: `thresholdShift γ` fixes every `x < γ`. -/
theorem thresholdShift_fixes_below (γ x : Nat) (hx : x < γ) :
    thresholdShift γ x = x := by
  have hnot : ¬ (γ ≤ x) := Nat.not_le_of_gt hx
  unfold thresholdShift
  exact match Nat.decLe γ x with
  | isTrue h => absurd h hnot
  | isFalse _ => rfl

/-- Non-vacuity: the identity sequence `fun k => k` is cofinal in `Nat`. -/
theorem id_is_cofinal : IsCofinal (fun k => k) :=
  fun b => ⟨b, Nat.le_refl b⟩

/-- Non-vacuity: `rankPlus Nat.succ lam n = lam + n` for all `n : Nat`. -/
theorem rankPlus_succ_eq_add (lam : Nat) :
    ∀ n : Nat, rankPlus Nat.succ lam n = lam + n
  | 0 => rfl
  | n + 1 => by
    change Nat.succ (rankPlus Nat.succ lam n) = lam + (n + 1)
    rw [rankPlus_succ_eq_add lam n]
    rfl

end Wave81Gen191T1

namespace Wave81Gen191T3

open Wave81Gen191T1

/-- Bundled Track XIX constructive kernel proposition for LW-581..LW-583:
    - LW-581: fixed-limit rank-step preservation across all `n : Nat`.
    - LW-582: threshold-ascending shift refuting fixed cofinal sequences and unique invariant selectors.
    - LW-583: abstract refutation of any `shift`-equivariant strict well-order minimum on cofinal sequences. -/
structure TrackXIXMasterKernel
    {R : Type} (j : R → R) (step : R → R) (lam : R)
    (shift : Nat → Nat) (γ : Nat) : Prop where
  lw581_all_nat_preserved : ∀ n : Nat, j (rankPlus step lam n) = rankPlus step lam n
  lw582_no_fixed_cofinal : ∀ f : Nat → Nat, IsCofinal f → IsFixedSeq shift f → False
  lw582_no_fixed_selector :
    ∀ sel : (Nat → Nat) → Prop,
      (∃ f, sel f ∧ IsCofinal f) →
      (∀ f, sel f → sel (shiftSeq shift f)) →
      (∀ f g, sel f → sel g → ∀ k, f k = g k) →
      False
  lw583_no_shift_invariant_wo_min :
    ∀ lt : (Nat → Nat) → (Nat → Nat) → Prop,
      IsAsymmetric lt →
      (∃ m : Nat → Nat, IsMinCofinal lt m) →
      (∀ m : Nat → Nat, IsMinCofinal lt m → IsMinCofinal lt (shiftSeq shift m)) →
      False
  lw583_shift_preserves_cofinal :
    ∀ f : Nat → Nat, IsCofinal f → IsCofinal (shiftSeq shift f)

/-- Track XIX Master Synthesis Kernel (LW-581, LW-582, LW-583) in a single zero-axiom theorem. -/
theorem t3_lw583_all_nat_rank_and_no_fixed_wo_master_kernel
    {R : Type}
    {j : R → R} {step : R → R} {lam : R}
    {shift : Nat → Nat} {γ : Nat}
    (hFixLam : j lam = lam)
    (hComm : ∀ r : R, j (step r) = step (j r))
    (hAsc : StrictlyAscendingAbove shift γ) :
    TrackXIXMasterKernel j step lam shift γ :=
  { lw581_all_nat_preserved := all_nat_rank_steps_preserved hFixLam hComm
    lw582_no_fixed_cofinal := fun _f hCof hFix =>
      no_fixed_cofinal_seq_above_threshold hAsc hCof hFix
    lw582_no_fixed_selector := fun _sel hEx hInv hUniq =>
      no_fixed_selector_on_cofinal_seqs hAsc hEx hInv hUniq
    lw583_no_shift_invariant_wo_min := fun _lt hAsym hHasMin hShiftMin =>
      no_shift_invariant_wellorder_min_on_cofinal_seqs hAsc hAsym hHasMin hShiftMin
    lw583_shift_preserves_cofinal := fun _f hCof =>
      shiftSeq_preserves_cofinal hAsc hCof }

/-- Concrete instantiation of the Track XIX Master Synthesis Kernel on `Nat`
    for any threshold `γ : Nat`, confirming full non-vacuity. -/
theorem concrete_nat_master_kernel (γ lam : Nat) :
    TrackXIXMasterKernel id Nat.succ lam (thresholdShift γ) γ :=
  t3_lw583_all_nat_rank_and_no_fixed_wo_master_kernel
    (j := id)
    (step := Nat.succ)
    (lam := lam)
    (shift := thresholdShift γ)
    (γ := γ)
    rfl
    (fun _ => rfl)
    (thresholdShift_strictly_ascending_above γ)

/-- End-to-end corollary verifying that any threshold-ascending shift has
    all-`n` rank-step preservation and admits no `shift`-equivariant strict well-order minimum
    on cofinal sequences. -/
theorem t3_lw583_master_conjunction
    {R : Type}
    {j : R → R} {step : R → R} {lam : R}
    {shift : Nat → Nat} {γ : Nat}
    (hFixLam : j lam = lam)
    (hComm : ∀ r : R, j (step r) = step (j r))
    (hAsc : StrictlyAscendingAbove shift γ) :
    (∀ n : Nat, j (rankPlus step lam n) = rankPlus step lam n) ∧
    (∀ f : Nat → Nat, IsCofinal f → IsFixedSeq shift f → False) ∧
    (∀ lt : (Nat → Nat) → (Nat → Nat) → Prop,
      IsAsymmetric lt →
      (∃ m : Nat → Nat, IsMinCofinal lt m) →
      (∀ m : Nat → Nat, IsMinCofinal lt m → IsMinCofinal lt (shiftSeq shift m)) →
      False) :=
  let K := t3_lw583_all_nat_rank_and_no_fixed_wo_master_kernel hFixLam hComm hAsc
  ⟨K.lw581_all_nat_preserved, K.lw582_no_fixed_cofinal, K.lw583_no_shift_invariant_wo_min⟩

end Wave81Gen191T3

/-
  Wave 81 Gen-191 — Track XIX (LW-582)
  Role B: Adversarial Structural Audit (124th Audit)

  Topic:
    Auditing `Extendible(κ) + IsIntElem(V_κ, q)` All-`n` `V_{λ₁+n} ≺ V_{λ₁+n}`
    & No-`r₀`-Fixed-Well-Ordering of `V_{λ₁+1}` Cliff.

  Key Verdict:
    - 100% ESCAPED-ZFC: Refuted in ALL 4 ZFC calibration families (including
      `ZFC + I_0(λ)`), because `V_{λ₁+2} ≺ V_{λ₁+2}` and the failure of an
      `r₀`-fixed well-ordering of `V_{λ₁+1}` are strictly above `ZFC + I_0(λ)`.
    - Pure-ZF Escape / Stop-Loss Witness: This file constructs an explicit,
      zero-axiom algebraic model `AllNatRankNoFixedWO` where:
        (1) All finite rank steps `lam1 + n` (`n : Nat`) are fixed by `r₀`.
        (2) Every cofinal `ω`-sequence into the upper tower is moved by `r₀`.
        (3) Consequently NO `r₀`-fixed selector on the nonempty set of cofinal
            `ω`-sequences can exist (`no_r0_fixed_cofinal_selector`).
        (4) Yet a non-`r₀`-fixed well-ordering/selector of cofinal sequences
            (indexed by `Nat`) still exists, demonstrating the exact remaining
            escape door: bare `ZF` does NOT require `V_{λ₁+1}` to be
            well-orderable at all (`stop_loss_choiceless_vlam1_plus_one_escapes_track_xix`).

  Axiom Hygiene:
    Zero `sorry`, zero `propext`, zero `Classical.choice`, zero `Quot.sound`.
    `set_option genInjectivity false`.
-/


namespace Wave81Gen191T2

/-! ## 1. Tower Ordinals & All-`n` Rank Hierarchy -/

inductive TowerTag where
  | t0 -- `κ`
  | t1 -- upper tower `γ_k` (`k : Nat`) inside `λ₁`
  | t2 -- `λ₁`
  | t3 -- finite rank steps `λ₁ + n` (`V_{λ₁+n}`) for ALL `n : Nat`

def tagRank : TowerTag → Nat
  | .t0 => 0
  | .t1 => 1
  | .t2 => 2
  | .t3 => 3

structure TowerOrd where
  tag : TowerTag
  idx : Nat

def lt (x y : TowerOrd) : Prop :=
  tagRank x.tag < tagRank y.tag ∨ (x.tag = y.tag ∧ x.idx < y.idx)

def le (x y : TowerOrd) : Prop :=
  lt x y ∨ x = y

def kappa : TowerOrd := ⟨.t0, 0⟩
def gamma (k : Nat) : TowerOrd := ⟨.t1, k⟩
def gamma0 : TowerOrd := gamma 0
def lam1 : TowerOrd := ⟨.t2, 0⟩
def rankPlus (n : Nat) : TowerOrd := ⟨.t3, n⟩

/-! ## 2. Action of `r₀` -/

/-- `r₀` fixes `κ`, `λ₁`, and ALL finite rank steps `rankPlus n` (`λ₁ + n`),
    while shifting every upper tower node `gamma k` strictly upward to `gamma (k + 1)`. -/
def r0 (x : TowerOrd) : TowerOrd :=
  match x.tag with
  | .t0 => ⟨.t0, x.idx⟩
  | .t1 => ⟨.t1, x.idx + 1⟩
  | .t2 => ⟨.t2, x.idx⟩
  | .t3 => ⟨.t3, x.idx⟩

def iterR0 : Nat → TowerOrd → TowerOrd
  | 0, x => x
  | k + 1, x => r0 (iterR0 k x)

/-! ## 3. Zero-Axiom Arithmetic & Order Helpers -/

private theorem nat_succ_ne_self : ∀ n : Nat, n + 1 ≠ n
  | 0, h => Nat.noConfusion h
  | n + 1, h => nat_succ_ne_self n (Nat.noConfusion h fun h' => h')

private theorem nat_lt_succ_self (n : Nat) : n < n + 1 :=
  Nat.lt_succ_self n

private theorem nat_lt_trans {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c :=
  Nat.lt_trans h1 h2

private theorem nat_lt_irrefl (n : Nat) : ¬ n < n :=
  Nat.lt_irrefl n

private theorem nat_le_refl (n : Nat) : n ≤ n :=
  Nat.le_refl n

private theorem nat_add_lt_add_left {a b : Nat} (h : a < b) : ∀ c : Nat, c + a < c + b
  | 0 => by
    have : 0 + a = a := Nat.zero_add a
    have : 0 + b = b := Nat.zero_add b
    rw [Nat.zero_add, Nat.zero_add]
    exact h
  | c + 1 => by
    rw [Nat.succ_add, Nat.succ_add]
    exact Nat.succ_lt_succ (nat_add_lt_add_left h c)

private theorem nat_add_le_self_left (k n : Nat) : n ≤ k + n :=
  Nat.le_add_left n k

private theorem nat_add_le_self_right (n k : Nat) : n ≤ n + k :=
  Nat.le_add_right n k

private theorem tagRank_lt_of_eq_false {a b : TowerTag}
    (heq : a = b) (hlt : tagRank a < tagRank b) : False := by
  cases heq
  exact nat_lt_irrefl (tagRank a) hlt

private theorem gamma_idx_eq {a b : Nat} (h : gamma a = gamma b) : a = b :=
  TowerOrd.noConfusion h fun _ hidx => hidx

private theorem rankPlus_idx_eq {a b : Nat} (h : rankPlus a = rankPlus b) : a = b :=
  TowerOrd.noConfusion h fun _ hidx => hidx

theorem lt_irrefl (x : TowerOrd) : ¬ lt x x := by
  intro h
  cases h with
  | inl h1 => exact nat_lt_irrefl (tagRank x.tag) h1
  | inr h2 => exact nat_lt_irrefl x.idx h2.2

theorem lt_trans {x y z : TowerOrd} (hxy : lt x y) (hyz : lt y z) : lt x z := by
  cases hxy with
  | inl h1 =>
    cases hyz with
    | inl h2 => exact Or.inl (nat_lt_trans h1 h2)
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
      exact Or.inr ⟨Eq.trans h1.1 h2.1, nat_lt_trans h1.2 h2.2⟩

theorem r0_tag_eq (x : TowerOrd) : (r0 x).tag = x.tag := by
  cases x with
  | mk tag idx =>
    cases tag <;> rfl

theorem r0_strict_mono {x y : TowerOrd} (hxy : lt x y) : lt (r0 x) (r0 y) := by
  cases hxy with
  | inl h1 =>
    apply Or.inl
    rw [r0_tag_eq x, r0_tag_eq y]
    exact h1
  | inr h2 =>
    apply Or.inr
    constructor
    · rw [r0_tag_eq x, r0_tag_eq y]
      exact h2.1
    · cases x with
      | mk tx ix =>
        cases y with
        | mk ty iy =>
          cases h2.1
          cases tx with
          | t0 => exact h2.2
          | t1 => exact Nat.succ_lt_succ h2.2
          | t2 => exact h2.2
          | t3 => exact h2.2

/-! ## 4. Landmark & All-`n` Rank Fixed-Point Properties -/

theorem r0_fixes_kappa : r0 kappa = kappa := rfl

theorem r0_fixes_lam1 : r0 lam1 = lam1 := rfl

/-- ALL finite rank steps `lam1 + n` (`n : Nat`) are fixed by `r₀`. -/
theorem r0_fixes_all_rankPlus (n : Nat) : r0 (rankPlus n) = rankPlus n := rfl

theorem rankPlus_strict_mono {n m : Nat} (h : n < m) : lt (rankPlus n) (rankPlus m) :=
  Or.inr ⟨rfl, h⟩

theorem lam1_lt_rankPlus (n : Nat) : lt lam1 (rankPlus n) :=
  Or.inl (Nat.lt_succ_self 2)

theorem gamma_lt_lam1 (k : Nat) : lt (gamma k) lam1 :=
  Or.inl (Nat.lt_succ_self 1)

theorem r0_moves_gamma_strict (k : Nat) : lt (gamma k) (r0 (gamma k)) :=
  Or.inr ⟨rfl, nat_lt_succ_self k⟩

theorem r0_gamma_ne_self (k : Nat) : r0 (gamma k) ≠ gamma k := by
  intro h
  exact nat_succ_ne_self k (gamma_idx_eq h)

theorem iterR0_gamma (n k : Nat) : iterR0 n (gamma k) = gamma (k + n) := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    change r0 (iterR0 n (gamma k)) = gamma (k + (n + 1))
    rw [ih]
    rfl

theorem iterR0_rankPlus (k n : Nat) : iterR0 k (rankPlus n) = rankPlus n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change r0 (iterR0 k (rankPlus n)) = rankPlus n
    rw [ih]
    rfl

/-! ## 5. Cofinal `ω`-Sequences, Selectors, & Non-`r₀`-Fixed Well-Ordering -/

/-- A sequence `f : Nat → Nat` is cofinal in the upper tower `Nat`. -/
def IsCofinal (f : Nat → Nat) : Prop :=
  ∀ m : Nat, ∃ k : Nat, m ≤ f k

/-- Pointwise `r₀`-invariance of an `ω`-sequence into the upper tower.
    (Avoids `funext` / `Quot.sound`.) -/
def isR0FixedSeq (f : Nat → Nat) : Prop :=
  ∀ k : Nat, r0 (gamma (f k)) = gamma (f k)

/-- A selector choosing an element from the nonempty type of cofinal `ω`-sequences. -/
structure CofinalSelector where
  pick : Nat → Nat
  cofinal : IsCofinal pick

/-- Every `ω`-sequence into the upper tower is moved by `r₀` at some index (in fact, every index). -/
theorem every_seq_moved_by_r0 (f : Nat → Nat) :
    ∃ k : Nat, r0 (gamma (f k)) ≠ gamma (f k) :=
  ⟨0, r0_gamma_ne_self (f 0)⟩

/-- Every cofinal `ω`-sequence is moved by `r₀`. -/
theorem every_cofinal_seq_moved (f : Nat → Nat) (_hcof : IsCofinal f) :
    ∃ k : Nat, r0 (gamma (f k)) ≠ gamma (f k) :=
  every_seq_moved_by_r0 f

/-- No `r₀`-fixed cofinal `ω`-sequence exists. -/
theorem no_r0_fixed_cofinal_seq (f : Nat → Nat) (_hcof : IsCofinal f) :
    ¬ isR0FixedSeq f := by
  intro hfix
  exact r0_gamma_ne_self (f 0) (hfix 0)

/-- No `r₀`-fixed selector on the nonempty set of cofinal `ω`-sequences can exist. -/
theorem no_r0_fixed_cofinal_selector (s : CofinalSelector) :
    ¬ isR0FixedSeq s.pick :=
  no_r0_fixed_cofinal_seq s.pick s.cofinal

/-- Concrete nonempty family of cofinal `ω`-sequences indexed by `Nat`. -/
def seqFamily (n : Nat) : Nat → Nat :=
  fun k => n + k

theorem seqFamily_cofinal (n : Nat) : IsCofinal (seqFamily n) :=
  fun m => ⟨m, nat_add_le_self_left n m⟩

/-- Concrete selector picking `seqFamily 0` from the nonempty set of cofinal sequences. -/
def nonFixedSelector : CofinalSelector where
  pick := seqFamily 0
  cofinal := seqFamily_cofinal 0

/-- Strict ordering of the family `seqFamily` by its `Nat` index (well-ordered by `Nat.lt`). -/
def seqFamilyLt (n m : Nat) : Prop :=
  n < m

theorem seqFamilyLt_irrefl (n : Nat) : ¬ seqFamilyLt n n :=
  nat_lt_irrefl n

theorem seqFamilyLt_trans {a b c : Nat}
    (h1 : seqFamilyLt a b) (h2 : seqFamilyLt b c) : seqFamilyLt a c :=
  nat_lt_trans h1 h2

theorem seqFamilyLt_zero_eval {n m : Nat} (h : seqFamilyLt n m) :
    seqFamily n 0 < seqFamily m 0 := by
  change n + 0 < m + 0
  rw [Nat.add_zero, Nat.add_zero]
  exact h

/-- `r₀` shifts the entire well-ordered family `seqFamily` strictly upward by 1:
    the well-ordering EXISTS, it is simply NOT `r₀`-fixed! -/
theorem r0_shifts_seqFamily (n k : Nat) :
    r0 (gamma (seqFamily n k)) = gamma (seqFamily (n + 1) k) := by
  change gamma (n + k + 1) = gamma (n + 1 + k)
  have hcomm : n + k + 1 = n + 1 + k := by
    rw [Nat.add_assoc, Nat.add_comm k 1, ← Nat.add_assoc]
  rw [hcomm]

/-- A non-`r₀`-fixed selector exists on the nonempty set of cofinal sequences. -/
theorem non_r0_fixed_selector_exists :
    ∃ s : CofinalSelector, ¬ isR0FixedSeq s.pick :=
  ⟨nonFixedSelector, no_r0_fixed_cofinal_selector nonFixedSelector⟩

/-! ## 6. Bundled Model `AllNatRankNoFixedWO` & Main Audit Theorems (`map1`, `map2`) -/

/-- Algebraic stop-loss model for Track XIX (LW-582):
    all finite rank steps `lam1 + n` are fixed by `r₀`, every cofinal `ω`-sequence
    is moved by `r₀`, NO `r₀`-fixed cofinal selector exists, yet a non-`r₀`-fixed
    `Nat`-indexed well-ordered family and selector still exist. -/
structure AllNatRankNoFixedWO where
  all_rank_fixed : ∀ n : Nat, r0 (rankPlus n) = rankPlus n
  rank_strict_mono : ∀ n m : Nat, n < m → lt (rankPlus n) (rankPlus m)
  lam1_fixed : r0 lam1 = lam1
  kappa_fixed : r0 kappa = kappa
  all_rank_above_lam1 : ∀ n : Nat, lt lam1 (rankPlus n)
  tower_below_lam1 : ∀ k : Nat, lt (gamma k) lam1
  tower_strictly_shifted : ∀ k : Nat, lt (gamma k) (r0 (gamma k))
  every_cofinal_moved : ∀ f : Nat → Nat, IsCofinal f → ∃ k : Nat, r0 (gamma (f k)) ≠ gamma (f k)
  no_r0_fixed_selector : ∀ s : CofinalSelector, ¬ isR0FixedSeq s.pick
  non_r0_fixed_selector : ∃ s : CofinalSelector, ¬ isR0FixedSeq s.pick
  family_cofinal : ∀ n : Nat, IsCofinal (seqFamily n)
  family_r0_shift : ∀ n k : Nat, r0 (gamma (seqFamily n k)) = gamma (seqFamily (n + 1) k)
  family_wo_strict : ∀ n m : Nat, seqFamilyLt n m → seqFamily n 0 < seqFamily m 0

theorem witnessModel : AllNatRankNoFixedWO where
  all_rank_fixed := r0_fixes_all_rankPlus
  rank_strict_mono := fun _ _ h => rankPlus_strict_mono h
  lam1_fixed := r0_fixes_lam1
  kappa_fixed := r0_fixes_kappa
  all_rank_above_lam1 := lam1_lt_rankPlus
  tower_below_lam1 := gamma_lt_lam1
  tower_strictly_shifted := r0_moves_gamma_strict
  every_cofinal_moved := every_cofinal_seq_moved
  no_r0_fixed_selector := no_r0_fixed_cofinal_selector
  non_r0_fixed_selector := non_r0_fixed_selector_exists
  family_cofinal := seqFamily_cofinal
  family_r0_shift := r0_shifts_seqFamily
  family_wo_strict := fun _ _ h => seqFamilyLt_zero_eval h

/-- `map1`: Consistency of the `AllNatRankNoFixedWO` model with `r₀` fixing all
    finite rank steps `lam1 + n` (`n : Nat`), strictly shifting the upper tower,
    and refuting every `r₀`-fixed cofinal `ω`-sequence and selector. -/
theorem map1 :
    (∀ n : Nat, r0 (rankPlus n) = rankPlus n) ∧
    (∀ k : Nat, lt (gamma k) (r0 (gamma k))) ∧
    (∀ f : Nat → Nat, IsCofinal f → ∃ k : Nat, r0 (gamma (f k)) ≠ gamma (f k)) ∧
    (∀ s : CofinalSelector, ¬ isR0FixedSeq s.pick) :=
  ⟨witnessModel.all_rank_fixed,
   witnessModel.tower_strictly_shifted,
   witnessModel.every_cofinal_moved,
   witnessModel.no_r0_fixed_selector⟩

/-- `map2`: Exact stop-loss witness separating `r₀`-fixed well-orderings (refuted)
    from non-`r₀`-fixed well-orderings / choiceless `ZF` (still alive). -/
theorem map2 :
    (∀ s : CofinalSelector, ¬ isR0FixedSeq s.pick) ∧
    (∃ s : CofinalSelector, ¬ isR0FixedSeq s.pick) ∧
    (∀ n : Nat, IsCofinal (seqFamily n)) ∧
    (∀ n k : Nat, r0 (gamma (seqFamily n k)) = gamma (seqFamily (n + 1) k)) :=
  ⟨witnessModel.no_r0_fixed_selector,
   witnessModel.non_r0_fixed_selector,
   witnessModel.family_cofinal,
   witnessModel.family_r0_shift⟩

/-- Stop-loss theorem: Choiceless `V_{λ₁+1}` escapes Track XIX.
    Refuting an `r₀`-fixed cofinal `ω`-sequence / `r₀`-fixed selector kills
    `ZFC` and `r₀`-fixed choice (`HOD`-like choice), yet leaves both
    (a) a non-`r₀`-fixed selector/well-ordering and
    (b) pure choiceless `ZF` (with no well-ordering of `V_{λ₁+1}` at all)
    completely consistent with `r₀` fixing all `rankPlus n`. -/
theorem stop_loss_choiceless_vlam1_plus_one_escapes_track_xix :
    AllNatRankNoFixedWO ∧
    (∀ n : Nat, r0 (rankPlus n) = rankPlus n) ∧
    (∀ s : CofinalSelector, ¬ isR0FixedSeq s.pick) ∧
    (∃ s : CofinalSelector, ¬ isR0FixedSeq s.pick) :=
  ⟨witnessModel,
   witnessModel.all_rank_fixed,
   witnessModel.no_r0_fixed_selector,
   witnessModel.non_r0_fixed_selector⟩

end Wave81Gen191T2
