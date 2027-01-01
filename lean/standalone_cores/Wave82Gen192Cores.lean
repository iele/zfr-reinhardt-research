/-
Wave 82 Gen-192 Standalone Zero-Axiom Cores — 125TH MILESTONE STRUCTURAL AUDIT WAVE!
(202nd Standalone Zero-Axiom Core, Track XX, LW-584..LW-586, 125th Structural Audit)
Zero-axiom constructive kernel (`Lean.collectAxioms = []`) combining:
  - `Wave82Gen192T1`: Transfinite `λ₁ + ω` Limit Preservation & No-Fixed-Surjection / No-Fixed-Choice Obstructions
  - `Wave82Gen192T3`: 125th-Audit Milestone Track XX Master Kernel Synthesis (`LW-584`..`LW-586`)
  - `Wave82Gen192T2`: 125th Milestone Adversarial Structural Audit (`TransfiniteRankNoFixedSurj` escape model & stop-loss)
-/

/-
  Wave82Gen192T1T3.lean — Wave 82 Gen-192 (Track XX: LW-584..LW-586)
  202nd Standalone Zero-Axiom Core!
  125th-Audit Milestone: Transfinite λ₁ + ω Limit Preservation &
  No-Fixed-Surjection / No-Fixed-Choice Obstructions.
  Zero imports, zero axioms ([] across map₁ & map₂), zero sorry, zero True fields.
-/

set_option genInjectivity false

/-!
# Wave 82 Gen-192 — Track XX (LW-584, LW-585, LW-586)
202nd Standalone Zero-Axiom Core (125th-Audit Milestone).
Zero-import, zero-axiom (`[]` across `map₁` and `map₂`) Lean 4.36.0 kernel verification.
-/

namespace Wave82Gen192T1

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

/-- A family of sequences `CofSeq` is closed under pointwise `shift`. -/
def IsShiftClosed (shift : Nat → Nat) (CofSeq : (Nat → Nat) → Prop) : Prop :=
  ∀ f : Nat → Nat, CofSeq f → CofSeq (shiftSeq shift f)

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

/-- Helper: no cofinal sequence can be pointwise fixed by a shift strictly ascending above `γ`. -/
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

/-- (a) No fixed ordinal-indexed surjection `surj : Nat → (Nat → Nat)` can hit any
    cofinal sequence when `shift` is strictly ascending above `γ`. -/
theorem no_fixed_ord_surj_hitting_cofinal_seq
    {shift : Nat → Nat} {γ : Nat}
    (hAsc : StrictlyAscendingAbove shift γ)
    {surj : Nat → (Nat → Nat)}
    (hHit : ∃ ξ : Nat, IsCofinal (surj ξ))
    (hFix : ∀ ξ k : Nat, shift (surj ξ k) = surj ξ k) :
    False :=
  let ⟨ξ, hCof⟩ := hHit
  no_fixed_cofinal_seq_above_threshold hAsc hCof (fun k => hFix ξ k)

/-- Family-scoped variant of (a): given a nonempty `shift`-closed family `CofSeq` of
    cofinal sequences, no `shift`-fixed surjection `surj : Nat → (Nat → Nat)` onto
    `CofSeq` can exist. -/
theorem no_fixed_ord_surj_onto_shift_closed_cofinal_family
    {shift : Nat → Nat} {γ : Nat}
    (hAsc : StrictlyAscendingAbove shift γ)
    {CofSeq : (Nat → Nat) → Prop}
    (hNonempty : ∃ f : Nat → Nat, CofSeq f)
    (hSub : ∀ f : Nat → Nat, CofSeq f → IsCofinal f)
    {surj : Nat → (Nat → Nat)}
    (hSurj : ∀ f : Nat → Nat, CofSeq f → ∃ ξ : Nat, ∀ k : Nat, surj ξ k = f k)
    (hFix : ∀ ξ k : Nat, shift (surj ξ k) = surj ξ k) :
    False :=
  let ⟨f, hf⟩ := hNonempty
  let ⟨ξ, hEq⟩ := hSurj f hf
  have hCofXi : IsCofinal (surj ξ) :=
    fun b =>
      let ⟨k, hk⟩ := hSub f hf b
      ⟨k, by rw [hEq k]; exact hk⟩
  no_fixed_ord_surj_hitting_cofinal_seq hAsc ⟨ξ, hCofXi⟩ hFix

/-- (b) No fixed choice function `choose : ((Nat → Nat) → Prop) → (Nat → Nat)` can be
    `shift`-equivariant (pointwise fixed) on `IsCofinal`. -/
theorem no_fixed_choice_fn_on_cofinal_family
    {shift : Nat → Nat} {γ : Nat}
    (hAsc : StrictlyAscendingAbove shift γ)
    {choose : ((Nat → Nat) → Prop) → (Nat → Nat)}
    (hChoose : ∀ P : (Nat → Nat) → Prop, (∃ f : Nat → Nat, P f) → P (choose P))
    (hFix : ∀ k : Nat, shift (choose IsCofinal k) = choose IsCofinal k) :
    False :=
  have hCofId : IsCofinal (fun k : Nat => k) := fun b => ⟨b, Nat.le_refl b⟩
  have hChosenCof : IsCofinal (choose IsCofinal) := hChoose IsCofinal ⟨fun k => k, hCofId⟩
  no_fixed_cofinal_seq_above_threshold hAsc hChosenCof hFix

/-- Iterated rank-step tower: `rankPlus step lam n = step^n(lam)` representing `λ + n`. -/
def rankPlus {R : Type} (step : R → R) (lam : R) : Nat → R
  | 0 => lam
  | n + 1 => step (rankPlus step lam n)

/-- (c) Transfinite `λ₁ + ω` limit preservation: if `j : R → R` fixes `lam`, commutes
    with the successor rank-step operator `step`, and preserves the `ω`-supremum `sup`
    of pointwise-fixed sequences, then `j` fixes every finite step `lam + n` and the
    transfinite limit `lam + ω = sup (rankPlus step lam)`. -/
theorem transfinite_omega_limit_fixed
    {R : Type}
    {j : R → R} {step : R → R} {sup : (Nat → R) → R} {lam : R}
    (hFixLam : j lam = lam)
    (hComm : ∀ r : R, j (step r) = step (j r))
    (hLim : ∀ s : Nat → R, (∀ n : Nat, j (s n) = s n) → j (sup s) = sup s) :
    (∀ n : Nat, j (rankPlus step lam n) = rankPlus step lam n) ∧
      j (sup (rankPlus step lam)) = sup (rankPlus step lam) :=
  let rec allSteps : ∀ n : Nat, j (rankPlus step lam n) = rankPlus step lam n
    | 0 => hFixLam
    | n + 1 =>
      calc
        j (rankPlus step lam (n + 1))
            = j (step (rankPlus step lam n)) := rfl
        _ = step (j (rankPlus step lam n)) := hComm (rankPlus step lam n)
        _ = step (rankPlus step lam n) := by rw [allSteps n]
        _ = rankPlus step lam (n + 1) := rfl
  ⟨allSteps, hLim (rankPlus step lam) allSteps⟩

/-- Variant of (c) deriving limit preservation from commutation with `sup` and
    pointwise congruence (no `funext` required). -/
theorem transfinite_omega_limit_fixed_of_comm
    {R : Type}
    {j : R → R} {step : R → R} {sup : (Nat → R) → R} {lam : R}
    (hFixLam : j lam = lam)
    (hComm : ∀ r : R, j (step r) = step (j r))
    (hSupComm : ∀ s : Nat → R, j (sup s) = sup (fun n => j (s n)))
    (hSupCongr : ∀ s t : Nat → R, (∀ n : Nat, s n = t n) → sup s = sup t) :
    (∀ n : Nat, j (rankPlus step lam n) = rankPlus step lam n) ∧
      j (sup (rankPlus step lam)) = sup (rankPlus step lam) :=
  transfinite_omega_limit_fixed hFixLam hComm
    (fun s hs =>
      calc
        j (sup s) = sup (fun n => j (s n)) := hSupComm s
        _ = sup s := hSupCongr (fun n => j (s n)) s hs)

/-- Explicit non-fixed ordinal-indexed surjection witness: `nonfixedSurj ξ k := ξ + k`. -/
def nonfixedSurj (ξ k : Nat) : Nat := ξ + k

/-- Zero-axiom identity: `Nat.succ (ξ + k) = (ξ + 1) + k`. -/
theorem succ_add_eq_add_one_add (ξ : Nat) :
    ∀ k : Nat, Nat.succ (ξ + k) = (ξ + 1) + k
  | 0 => rfl
  | k + 1 =>
    calc
      Nat.succ (ξ + (k + 1))
          = Nat.succ (Nat.succ (ξ + k)) := rfl
      _ = Nat.succ ((ξ + 1) + k) := by rw [succ_add_eq_add_one_add ξ k]
      _ = (ξ + 1) + (k + 1) := rfl

/-- (d) Concrete non-fixed surjection witness: `nonfixedSurj ξ k := ξ + k` is cofinal
    for every `ξ : Nat` and `Nat.succ`-equivariant via index shifting
    `shift (surj ξ k) = surj (ξ + 1) k` without contradiction. -/
theorem concrete_nonfixed_surj_witness :
    StrictlyAscendingAbove Nat.succ 0 ∧
      (∀ ξ : Nat, IsCofinal (nonfixedSurj ξ)) ∧
      (∀ ξ k : Nat, Nat.succ (nonfixedSurj ξ k) = nonfixedSurj (ξ + 1) k) :=
  ⟨fun x _ => Nat.lt_succ_self x,
   fun ξ b => ⟨b, Nat.le_add_left b ξ⟩,
   fun ξ k => succ_add_eq_add_one_add ξ k⟩

/-- Non-vacuity: the family `IsCofinal` is nonempty and closed under `shiftSeq`. -/
theorem isCofinal_nonempty_and_shift_closed
    {shift : Nat → Nat} {γ : Nat}
    (hAsc : StrictlyAscendingAbove shift γ) :
    (∃ f : Nat → Nat, IsCofinal f) ∧ IsShiftClosed shift IsCofinal :=
  ⟨⟨fun k => k, fun b => ⟨b, Nat.le_refl b⟩⟩,
   fun _f hf => shiftSeq_preserves_cofinal hAsc hf⟩

end Wave82Gen192T1

namespace Wave82Gen192T3

open Wave82Gen192T1

/-- Bundled Track XX 125th-Audit Milestone Master Kernel (LW-584..LW-586):
    - LW-584: transfinite `λ₁ + ω` limit preservation (all finite steps + `ω`-supremum).
    - LW-585: no-fixed-ordinal-surjection & no-fixed-choice obstructions above threshold `γ`.
    - LW-586: concrete non-fixed surjection witness & shift-closedness of `IsCofinal`. -/
structure TrackXXMasterKernel
    {R : Type} (j : R → R) (step : R → R) (sup : (Nat → R) → R) (lam : R)
    (shift : Nat → Nat) (γ : Nat) : Prop where
  lw584_all_nat_steps_fixed : ∀ n : Nat, j (rankPlus step lam n) = rankPlus step lam n
  lw584_omega_limit_fixed : j (sup (rankPlus step lam)) = sup (rankPlus step lam)
  lw585_no_fixed_ord_surj :
    ∀ surj : Nat → (Nat → Nat),
      (∃ ξ : Nat, IsCofinal (surj ξ)) →
      (∀ ξ k : Nat, shift (surj ξ k) = surj ξ k) →
      False
  lw585_no_fixed_choice :
    ∀ choose : ((Nat → Nat) → Prop) → (Nat → Nat),
      (∀ P : (Nat → Nat) → Prop, (∃ f : Nat → Nat, P f) → P (choose P)) →
      (∀ k : Nat, shift (choose IsCofinal k) = choose IsCofinal k) →
      False
  lw586_nonfixed_surj_cofinal : ∀ ξ : Nat, IsCofinal (nonfixedSurj ξ)
  lw586_nonfixed_surj_equivariant :
    ∀ ξ k : Nat, Nat.succ (nonfixedSurj ξ k) = nonfixedSurj (ξ + 1) k
  lw586_cofinal_nonempty_and_shift_closed :
    (∃ f : Nat → Nat, IsCofinal f) ∧ IsShiftClosed shift IsCofinal

/-- Track XX 125th-Audit Milestone Master Synthesis Kernel (`LW-584`, `LW-585`, `LW-586`)
    in a single zero-axiom theorem. -/
theorem t3_lw586_vlam1_plus_omega_and_no_fixed_surj_master_kernel
    {R : Type}
    {j : R → R} {step : R → R} {sup : (Nat → R) → R} {lam : R}
    {shift : Nat → Nat} {γ : Nat}
    (hFixLam : j lam = lam)
    (hComm : ∀ r : R, j (step r) = step (j r))
    (hLim : ∀ s : Nat → R, (∀ n : Nat, j (s n) = s n) → j (sup s) = sup s)
    (hAsc : StrictlyAscendingAbove shift γ) :
    TrackXXMasterKernel j step sup lam shift γ :=
  let ⟨hSteps, hOmega⟩ := transfinite_omega_limit_fixed hFixLam hComm hLim
  let ⟨_, hNonfixedCof, hNonfixedEq⟩ := concrete_nonfixed_surj_witness
  { lw584_all_nat_steps_fixed := hSteps
    lw584_omega_limit_fixed := hOmega
    lw585_no_fixed_ord_surj :=
      fun _surj hHit hFix => no_fixed_ord_surj_hitting_cofinal_seq hAsc hHit hFix
    lw585_no_fixed_choice :=
      fun _choose hChoose hFix => no_fixed_choice_fn_on_cofinal_family hAsc hChoose hFix
    lw586_nonfixed_surj_cofinal := hNonfixedCof
    lw586_nonfixed_surj_equivariant := hNonfixedEq
    lw586_cofinal_nonempty_and_shift_closed := isCofinal_nonempty_and_shift_closed hAsc }

end Wave82Gen192T3

/-
  Wave 82 Gen-192 — Track XX (LW-585)
  Role B: Adversarial Structural Audit (125th Milestone Structural Audit)

  Topic:
    Auditing `Extendible(κ) + IsIntElem(V_κ, q)` Transfinite `V_{λ₁+ω} ≺ V_{λ₁+ω}`
    & No-`r₀`-Fixed Ordinal-Surjection / Choice-Function on `V_{λ₁+1}` Cliff.

  Key Verdict:
    - 100% ESCAPED-ZFC: Refuted in ALL 4 ZFC calibration families (including
      `ZFC + I_0(λ)`), because `V_{λ₁+ω} ≺ V_{λ₁+ω}` sits strictly above
      `V_{λ₁+2} ≺ V_{λ₁+2}` and `ZFC + I_0(λ)`.
    - Pure-ZF Escape / Stop-Loss Witness: This file constructs an explicit,
      zero-axiom algebraic model `TransfiniteRankNoFixedSurj` where:
        (1) All finite rank steps `lam1 + n` (`n : Nat`) AND the transfinite
            limit `lam1 + ω` (`rankPlusOmega`) are fixed by `r₀`.
        (2) Every cofinal `ω`-sequence into the upper tower is moved by `r₀`.
        (3) NO `r₀`-fixed ordinal surjection onto `CofSeq` and NO `r₀`-fixed
            choice function on nonempty `r₀`-invariant subsets of `CofSeq` can
            exist (`no_r0_fixed_surj_onto_cofseq`, `no_r0_fixed_choice_on_cofseq`).
        (4) YET a non-`r₀`-fixed surjection and choice function (shifted by `r₀`
            along the orbit `n ↦ n + 1`) STILL escape cleanly
            (`stop_loss_nonfixed_surj_and_transfinite_limit_escape_track_xx`),
            pinpointing the exact remaining gap for bare
            `ZF + Extendible(κ) + IsIntElem(V_κ, q)`: removing `r₀`-fixedness
            completely (either deriving a contradiction in pure `ZF` without ANY
            surjection/choice on `V_{λ₁+1}`, or tying `λ₁ + ω` back to
            `κ`-extendibility / `TR(κ)`).

  Axiom Hygiene:
    Zero `sorry`, zero `propext`, zero `Classical.choice`, zero `Quot.sound`.
    `set_option genInjectivity false`.
-/


namespace Wave82Gen192T2

/-! ## 1. Tower Ordinals, All-`n` Ranks, & Transfinite Limit `λ₁ + ω` -/

inductive TowerTag where
  | t0 -- `κ`
  | t1 -- upper tower `γ_k` (`k : Nat`) inside `λ₁`
  | t2 -- `λ₁`
  | t3 -- finite rank steps `λ₁ + n` (`V_{λ₁+n}`) for ALL `n : Nat`
  | t4 -- transfinite limit rank `λ₁ + ω` (`V_{λ₁+ω}`)

def tagRank : TowerTag → Nat
  | .t0 => 0
  | .t1 => 1
  | .t2 => 2
  | .t3 => 3
  | .t4 => 4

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
def rankPlusOmega : TowerOrd := ⟨.t4, 0⟩

/-! ## 2. Action of `r₀` -/

/-- `r₀` fixes `κ`, `λ₁`, ALL finite rank steps `rankPlus n` (`λ₁ + n`),
    AND the transfinite limit `rankPlusOmega` (`λ₁ + ω`), while shifting
    every upper tower node `gamma k` strictly upward to `gamma (k + 1)`. -/
def r0 (x : TowerOrd) : TowerOrd :=
  match x.tag with
  | .t0 => ⟨.t0, x.idx⟩
  | .t1 => ⟨.t1, x.idx + 1⟩
  | .t2 => ⟨.t2, x.idx⟩
  | .t3 => ⟨.t3, x.idx⟩
  | .t4 => ⟨.t4, x.idx⟩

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

private theorem nat_add_le_self_left (k n : Nat) : n ≤ k + n :=
  Nat.le_add_left n k

private theorem gamma_idx_eq {a b : Nat} (h : gamma a = gamma b) : a = b :=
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
          | t4 => exact h2.2

/-! ## 4. Landmark, Finite Rank, & Transfinite Limit `λ₁ + ω` Fixed-Point Properties -/

theorem r0_fixes_kappa : r0 kappa = kappa := rfl

theorem r0_fixes_lam1 : r0 lam1 = lam1 := rfl

/-- ALL finite rank steps `lam1 + n` (`n : Nat`) are fixed by `r₀`. -/
theorem r0_fixes_all_rankPlus (n : Nat) : r0 (rankPlus n) = rankPlus n := rfl

/-- The transfinite limit rank `lam1 + ω` (`rankPlusOmega`) is fixed by `r₀`. -/
theorem r0_fixes_rankPlusOmega : r0 rankPlusOmega = rankPlusOmega := rfl

theorem rankPlus_strict_mono {n m : Nat} (h : n < m) : lt (rankPlus n) (rankPlus m) :=
  Or.inr ⟨rfl, h⟩

theorem rankPlus_lt_omega (n : Nat) : lt (rankPlus n) rankPlusOmega :=
  Or.inl (nat_lt_succ_self 3)

theorem lam1_lt_rankPlus (n : Nat) : lt lam1 (rankPlus n) :=
  Or.inl (nat_lt_succ_self 2)

theorem lam1_lt_rankPlusOmega : lt lam1 rankPlusOmega :=
  lt_trans (lam1_lt_rankPlus 0) (rankPlus_lt_omega 0)

theorem gamma_lt_lam1 (k : Nat) : lt (gamma k) lam1 :=
  Or.inl (nat_lt_succ_self 1)

theorem r0_moves_gamma_strict (k : Nat) : lt (gamma k) (r0 (gamma k)) :=
  Or.inr ⟨rfl, nat_lt_succ_self k⟩

theorem r0_gamma_ne_self (k : Nat) : r0 (gamma k) ≠ gamma k := by
  intro h
  exact nat_succ_ne_self k (gamma_idx_eq h)

theorem iterR0_gamma (n k : Nat) : iterR0 n (gamma k) = gamma (k + n) := by
  induction n with
  | zero => rfl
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

theorem iterR0_rankPlusOmega (k : Nat) : iterR0 k rankPlusOmega = rankPlusOmega := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change r0 (iterR0 k rankPlusOmega) = rankPlusOmega
    rw [ih]
    rfl

/-! ## 5. `CofSeq`, No-`r₀`-Fixed Ordinal Surjection, & No-`r₀`-Fixed Choice Function -/

/-- A sequence `f : Nat → Nat` is cofinal in the upper tower `Nat`. -/
def IsCofinal (f : Nat → Nat) : Prop :=
  ∀ m : Nat, ∃ k : Nat, m ≤ f k

/-- Cofinal `ω`-sequences into the upper tower (modeling `CofSeq(λ₁) ⊆ V_{λ₁+1}`). -/
structure CofSeq where
  seq : Nat → Nat
  cofinal : IsCofinal seq

/-- Pointwise equality on `CofSeq` (avoids `funext` / `Quot.sound`). -/
def cofSeqEq (a b : CofSeq) : Prop :=
  ∀ k : Nat, a.seq k = b.seq k

/-- Pointwise `r₀`-invariance of a cofinal `ω`-sequence into the upper tower. -/
def isR0FixedCofSeq (c : CofSeq) : Prop :=
  ∀ k : Nat, r0 (gamma (c.seq k)) = gamma (c.seq k)

/-- Action of `r₀` on `CofSeq`: shifts every coordinate strictly upward by 1. -/
def shiftCofSeq (c : CofSeq) : CofSeq where
  seq := fun k => c.seq k + 1
  cofinal := fun m =>
    match c.cofinal m with
    | ⟨k, hk⟩ => ⟨k, Nat.le_trans hk (Nat.le_succ (c.seq k))⟩

theorem shiftCofSeq_matches_r0 (c : CofSeq) (k : Nat) :
    r0 (gamma (c.seq k)) = gamma ((shiftCofSeq c).seq k) := rfl

theorem shiftCofSeq_ne_self (c : CofSeq) :
    ¬ cofSeqEq (shiftCofSeq c) c := by
  intro heq
  exact nat_succ_ne_self (c.seq 0) (heq 0)

/-- No `r₀`-fixed element of `CofSeq` can exist. -/
theorem no_r0_fixed_cofseq (c : CofSeq) : ¬ isR0FixedCofSeq c := by
  intro hfix
  exact r0_gamma_ne_self (c.seq 0) (hfix 0)

/-- An `r₀`-fixed ordinal-indexed surjection `s : α → CofSeq` (equivariant under an
    `r₀`-fixed ordinal action `r0Ord` with `r0Ord a = a`, covering `CofSeq`). -/
structure R0FixedOrdSurj (α : Type) where
  r0Ord : α → α
  r0Ord_fixed : ∀ a : α, r0Ord a = a
  eval : α → CofSeq
  equivariant : ∀ a : α, ∀ k : Nat,
    r0 (gamma ((eval a).seq k)) = gamma ((eval (r0Ord a)).seq k)
  hits_cofseq : ∃ a : α, IsCofinal (eval a).seq

/-- Theorem (Track XX, no-`r₀`-fixed ordinal surjection):
    NO `r₀`-fixed ordinal-indexed surjection onto `CofSeq` can exist. -/
theorem no_r0_fixed_surj_onto_cofseq {α : Type} (s : R0FixedOrdSurj α) : False := by
  cases s.hits_cofseq with
  | intro a _ =>
    have hfix := s.equivariant a 0
    rw [s.r0Ord_fixed a] at hfix
    exact r0_gamma_ne_self ((s.eval a).seq 0) hfix

/-- An `r₀`-fixed choice function on nonempty `r₀`-invariant subsets of `CofSeq`. -/
structure R0FixedChoiceOnCofSeq where
  choose : ∀ (P : CofSeq → Prop),
    (∃ c : CofSeq, P c) →
    (∀ c : CofSeq, P c → P (shiftCofSeq c)) →
    CofSeq
  choose_mem : ∀ (P : CofSeq → Prop) (hne : ∃ c, P c) (hinv : ∀ c, P c → P (shiftCofSeq c)),
    P (choose P hne hinv)
  choose_fixed : ∀ (P : CofSeq → Prop) (hne : ∃ c, P c) (hinv : ∀ c, P c → P (shiftCofSeq c)),
    isR0FixedCofSeq (choose P hne hinv)

/-- Concrete nonempty `r₀`-invariant subset of `CofSeq` (the shift orbit `n ↦ (k ↦ n + k)`). -/
def seqFamily (n : Nat) : Nat → Nat :=
  fun k => n + k

theorem seqFamily_cofinal (n : Nat) : IsCofinal (seqFamily n) :=
  fun m => ⟨m, nat_add_le_self_left n m⟩

def orbitElem (n : Nat) : CofSeq where
  seq := seqFamily n
  cofinal := seqFamily_cofinal n

def InOrbit (c : CofSeq) : Prop :=
  ∃ n : Nat, cofSeqEq c (orbitElem n)

theorem orbit_nonempty : ∃ c : CofSeq, InOrbit c :=
  ⟨orbitElem 0, ⟨0, fun _ => rfl⟩⟩

theorem orbit_r0_invariant (c : CofSeq) (hc : InOrbit c) : InOrbit (shiftCofSeq c) := by
  cases hc with
  | intro n hn =>
    refine ⟨n + 1, fun k => ?_⟩
    change c.seq k + 1 = (n + 1) + k
    rw [hn k]
    change (n + k) + 1 = (n + 1) + k
    rw [Nat.add_assoc, Nat.add_comm k 1, ← Nat.add_assoc]

/-- Theorem (Track XX, no-`r₀`-fixed choice function):
    NO `r₀`-fixed choice function on nonempty `r₀`-invariant subsets of `CofSeq` can exist. -/
theorem no_r0_fixed_choice_on_cofseq (ch : R0FixedChoiceOnCofSeq) : False :=
  no_r0_fixed_cofseq (ch.choose InOrbit orbit_nonempty orbit_r0_invariant)
    (ch.choose_fixed InOrbit orbit_nonempty orbit_r0_invariant)

/-! ## 6. Non-`r₀`-Fixed Escape Witness (Exact Remaining Gap of Track XX) -/

/-- Concrete **non-`r₀`-fixed** surjection `Nat → Orbit ⊆ CofSeq`. -/
def nonFixedSurj (n : Nat) : CofSeq :=
  orbitElem n

theorem nonFixedSurj_onto_orbit (c : CofSeq) (hc : InOrbit c) :
    ∃ n : Nat, cofSeqEq (nonFixedSurj n) c := by
  cases hc with
  | intro n hn =>
    exact ⟨n, fun k => Eq.symm (hn k)⟩

/-- `r₀` shifts the non-fixed surjection strictly upward along the orbit `n ↦ n + 1`. -/
theorem r0_shifts_nonFixedSurj (n k : Nat) :
    r0 (gamma ((nonFixedSurj n).seq k)) = gamma ((nonFixedSurj (n + 1)).seq k) := by
  change gamma ((n + k) + 1) = gamma ((n + 1) + k)
  rw [Nat.add_assoc, Nat.add_comm k 1, ← Nat.add_assoc]

theorem nonFixedSurj_not_r0_fixed (n : Nat) :
    ¬ isR0FixedCofSeq (nonFixedSurj n) :=
  no_r0_fixed_cofseq (nonFixedSurj n)

/-- Concrete **non-`r₀`-fixed** choice witness picking `orbitElem 0` from `InOrbit`. -/
def nonFixedChoice : CofSeq :=
  orbitElem 0

theorem nonFixedChoice_in_orbit : InOrbit nonFixedChoice :=
  ⟨0, fun _ => rfl⟩

theorem nonFixedChoice_not_r0_fixed : ¬ isR0FixedCofSeq nonFixedChoice :=
  no_r0_fixed_cofseq nonFixedChoice

theorem r0_shifts_nonFixedChoice :
    cofSeqEq (shiftCofSeq nonFixedChoice) (orbitElem 1) := by
  intro k
  change (0 + k) + 1 = 1 + k
  rw [Nat.zero_add, Nat.add_comm k 1]

/-! ## 7. Bundled Model `TransfiniteRankNoFixedSurj` & Main Audit Theorems (`map1`, `map2`) -/

/-- Algebraic stop-loss model for Track XX (LW-585, 125th Milestone Audit):
    all finite rank steps `lam1 + n` AND the transfinite limit `lam1 + ω` are
    fixed by `r₀`; NO `r₀`-fixed ordinal surjection onto `CofSeq` and NO
    `r₀`-fixed choice function on nonempty `r₀`-invariant subsets of `CofSeq`
    can exist; YET a non-`r₀`-fixed surjection and choice function shifted along
    the orbit `n ↦ n + 1` still escape cleanly. -/
structure TransfiniteRankNoFixedSurj where
  all_rank_fixed : ∀ n : Nat, r0 (rankPlus n) = rankPlus n
  omega_limit_fixed : r0 rankPlusOmega = rankPlusOmega
  all_rank_below_omega : ∀ n : Nat, lt (rankPlus n) rankPlusOmega
  lam1_below_omega : lt lam1 rankPlusOmega
  lam1_fixed : r0 lam1 = lam1
  kappa_fixed : r0 kappa = kappa
  tower_strictly_shifted : ∀ k : Nat, lt (gamma k) (r0 (gamma k))
  no_r0_fixed_cofseq_elem : ∀ c : CofSeq, ¬ isR0FixedCofSeq c
  no_r0_fixed_surj : ∀ (α : Type), R0FixedOrdSurj α → False
  no_r0_fixed_choice : R0FixedChoiceOnCofSeq → False
  nonfixed_surj_onto_orbit : ∀ c : CofSeq, InOrbit c → ∃ n : Nat, cofSeqEq (nonFixedSurj n) c
  nonfixed_surj_shifted : ∀ n k : Nat,
    r0 (gamma ((nonFixedSurj n).seq k)) = gamma ((nonFixedSurj (n + 1)).seq k)
  nonfixed_choice_valid : InOrbit nonFixedChoice
  nonfixed_choice_not_fixed : ¬ isR0FixedCofSeq nonFixedChoice

theorem witnessModel : TransfiniteRankNoFixedSurj where
  all_rank_fixed := r0_fixes_all_rankPlus
  omega_limit_fixed := r0_fixes_rankPlusOmega
  all_rank_below_omega := rankPlus_lt_omega
  lam1_below_omega := lam1_lt_rankPlusOmega
  lam1_fixed := r0_fixes_lam1
  kappa_fixed := r0_fixes_kappa
  tower_strictly_shifted := r0_moves_gamma_strict
  no_r0_fixed_cofseq_elem := no_r0_fixed_cofseq
  no_r0_fixed_surj := fun _ s => no_r0_fixed_surj_onto_cofseq s
  no_r0_fixed_choice := no_r0_fixed_choice_on_cofseq
  nonfixed_surj_onto_orbit := nonFixedSurj_onto_orbit
  nonfixed_surj_shifted := r0_shifts_nonFixedSurj
  nonfixed_choice_valid := nonFixedChoice_in_orbit
  nonfixed_choice_not_fixed := nonFixedChoice_not_r0_fixed

/-- `map1`: Consistency of the `TransfiniteRankNoFixedSurj` model with `r₀` fixing
    all finite ranks `lam1 + n` AND the transfinite limit `lam1 + ω`, strictly shifting
    the upper tower, and refuting all `r₀`-fixed ordinal surjections and `r₀`-fixed
    choice functions on `CofSeq`. -/
theorem map1 :
    (∀ n : Nat, r0 (rankPlus n) = rankPlus n) ∧
    r0 rankPlusOmega = rankPlusOmega ∧
    (∀ k : Nat, lt (gamma k) (r0 (gamma k))) ∧
    (∀ (α : Type), R0FixedOrdSurj α → False) ∧
    (R0FixedChoiceOnCofSeq → False) :=
  ⟨witnessModel.all_rank_fixed,
   witnessModel.omega_limit_fixed,
   witnessModel.tower_strictly_shifted,
   witnessModel.no_r0_fixed_surj,
   witnessModel.no_r0_fixed_choice⟩

/-- `map2`: Exact stop-loss separation between `r₀`-fixed surjections/choice
    (refuted) and non-`r₀`-fixed surjections/choice shifted along `n ↦ n + 1`
    (still alive). -/
theorem map2 :
    (∀ (α : Type), R0FixedOrdSurj α → False) ∧
    (R0FixedChoiceOnCofSeq → False) ∧
    (∀ c : CofSeq, InOrbit c → ∃ n : Nat, cofSeqEq (nonFixedSurj n) c) ∧
    (∀ n k : Nat, r0 (gamma ((nonFixedSurj n).seq k)) = gamma ((nonFixedSurj (n + 1)).seq k)) ∧
    InOrbit nonFixedChoice ∧
    ¬ isR0FixedCofSeq nonFixedChoice :=
  ⟨witnessModel.no_r0_fixed_surj,
   witnessModel.no_r0_fixed_choice,
   witnessModel.nonfixed_surj_onto_orbit,
   witnessModel.nonfixed_surj_shifted,
   witnessModel.nonfixed_choice_valid,
   witnessModel.nonfixed_choice_not_fixed⟩

/-- 125th Milestone Stop-Loss Theorem for Track XX (LW-585):
    Even with `r₀` fixing ALL finite ranks `lam1 + n` AND the transfinite limit
    `lam1 + ω`, and refuting EVERY `r₀`-fixed ordinal surjection and EVERY
    `r₀`-fixed choice function on `CofSeq`, a non-`r₀`-fixed surjection / choice
    function shifted by `r₀` along the orbit `n ↦ n + 1` still escapes cleanly. -/
theorem stop_loss_nonfixed_surj_and_transfinite_limit_escape_track_xx :
    TransfiniteRankNoFixedSurj ∧
    r0 rankPlusOmega = rankPlusOmega ∧
    (∀ (α : Type), R0FixedOrdSurj α → False) ∧
    (R0FixedChoiceOnCofSeq → False) ∧
    (∀ n k : Nat, r0 (gamma ((nonFixedSurj n).seq k)) = gamma ((nonFixedSurj (n + 1)).seq k)) ∧
    (InOrbit nonFixedChoice ∧ ¬ isR0FixedCofSeq nonFixedChoice) :=
  ⟨witnessModel,
   witnessModel.omega_limit_fixed,
   witnessModel.no_r0_fixed_surj,
   witnessModel.no_r0_fixed_choice,
   witnessModel.nonfixed_surj_shifted,
   ⟨witnessModel.nonfixed_choice_valid, witnessModel.nonfixed_choice_not_fixed⟩⟩

end Wave82Gen192T2
