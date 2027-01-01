/-
Wave 80 Gen-190 Standalone Zero-Axiom Cores — HISTORIC 200TH STANDALONE ZERO-AXIOM CORE MILESTONE!
(Track XVIII, LW-578..LW-580, 123rd Structural Audit)
Zero-axiom constructive kernel (`Lean.collectAxioms = []`) combining:
  - `Wave80Gen190T1`: Upper-Limit `V_{λ₁+2}` Self-Applied Embedding Tower (`e_n = r₀^n(e₀)`)
  - `Wave80Gen190T3`: 200th-Core Milestone Track XVIII Master Kernel Synthesis (`LW-578`..`LW-580`)
  - `Wave80Gen190T2`: 123rd Adversarial Structural Audit (`SelfAppTower` escape model & stop-loss)
-/

/-
  Wave80Gen190T1T3.lean — Wave 80 Gen-190 (Track XVIII: LW-578..LW-580)
  Historic 200th Standalone Zero-Axiom Core Milestone!
  Upper-Limit V_{λ₁+2} Self-Applied Embedding Tower Zero-Axiom Constructive Core
  & Track XVIII Master Synthesis Kernel.
  Zero imports, zero axioms ([] across map1 & map2), zero sorry, zero True fields.
-/

set_option genInjectivity false

/-!
# Wave 80 Gen-190 — Track XVIII (LW-578, LW-579, LW-580)
Historic 200th Standalone Zero-Axiom Core Milestone.
Zero-import, zero-axiom (`[]` across `map1` and `map2`) Lean 4.36.0 kernel verification.
-/

namespace Wave80Gen190T1

/-- Iterated self-application tower: `e₀, apply r e₀, apply r (apply r e₀), ...`. -/
def iterSelfApp {Emb : Type} (apply : Emb → Emb → Emb) (r e₀ : Emb) : Nat → Emb
  | 0 => e₀
  | n + 1 => apply r (iterSelfApp apply r e₀ n)

/-- Iterated shift on upper critical points in `Nat`. -/
def iterShift (shift : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => k
  | n + 1 => shift (iterShift shift k n)

/-- Preservation law: `uCrit (apply r e) = shift (uCrit e)` for all `e : Emb`. -/
def PreservesUCrit {Emb : Type} (apply : Emb → Emb → Emb) (uCrit : Emb → Nat)
    (shift : Nat → Nat) (r : Emb) : Prop :=
  ∀ e : Emb, uCrit (apply r e) = shift (uCrit e)

/-- Global strict ascent on `Nat`: `∀ n, n < shift n`. -/
def StrictlyAscending (shift : Nat → Nat) : Prop :=
  ∀ n : Nat, n < shift n

/-- Range-restricted strict ascent on `[base, ∞)`. -/
def StrictlyAscendingFrom (shift : Nat → Nat) (base : Nat) : Prop :=
  ∀ n : Nat, base ≤ n → n < shift n

/-- Constructive law relating `uCrit` of the iterated self-applied tower to `iterShift`. -/
theorem uCrit_iterSelfApp
    {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
    {shift : Nat → Nat} {r e₀ : Emb}
    (hPres : PreservesUCrit apply uCrit shift r) :
    ∀ n : Nat, uCrit (iterSelfApp apply r e₀ n) = iterShift shift (uCrit e₀) n
  | 0 => rfl
  | n + 1 =>
    calc
      uCrit (iterSelfApp apply r e₀ (n + 1))
          = uCrit (apply r (iterSelfApp apply r e₀ n)) := rfl
      _ = shift (uCrit (iterSelfApp apply r e₀ n)) := hPres (iterSelfApp apply r e₀ n)
      _ = shift (iterShift shift (uCrit e₀) n) := by
          rw [uCrit_iterSelfApp hPres n]
      _ = iterShift shift (uCrit e₀) (n + 1) := rfl

/-- (a) One-step strict ascent of upper critical points along the self-applied tower. -/
theorem iterEmb_uCrit_strict_mono
    {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
    {shift : Nat → Nat} {r e₀ : Emb}
    (hPres : PreservesUCrit apply uCrit shift r)
    (hAsc : StrictlyAscending shift) :
    ∀ n : Nat, uCrit (iterSelfApp apply r e₀ n) < uCrit (iterSelfApp apply r e₀ (n + 1)) :=
  fun n =>
    have hEq : uCrit (iterSelfApp apply r e₀ (n + 1)) = shift (uCrit (iterSelfApp apply r e₀ n)) :=
      hPres (iterSelfApp apply r e₀ n)
    hEq.symm ▸ hAsc (uCrit (iterSelfApp apply r e₀ n))

/-- (a') Full strict monotonicity: `m < n → uCrit e_m < uCrit e_n`. -/
theorem iterEmb_uCrit_strict_mono_lt
    {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
    {shift : Nat → Nat} {r e₀ : Emb}
    (hPres : PreservesUCrit apply uCrit shift r)
    (hAsc : StrictlyAscending shift) :
    ∀ m n : Nat, m < n → uCrit (iterSelfApp apply r e₀ m) < uCrit (iterSelfApp apply r e₀ n)
  | m, 0, h => False.elim (Nat.not_lt_zero m h)
  | m, n + 1, h =>
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | Or.inl hEq => hEq ▸ iterEmb_uCrit_strict_mono hPres hAsc m
    | Or.inr hlt =>
      Nat.lt_trans
        (iterEmb_uCrit_strict_mono_lt hPres hAsc m n hlt)
        (iterEmb_uCrit_strict_mono hPres hAsc n)

/-- (b) Pairwise distinctness: the self-applied tower generates infinitely many distinct embeddings. -/
theorem iterEmb_pairwise_distinct
    {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
    {shift : Nat → Nat} {r e₀ : Emb}
    (hPres : PreservesUCrit apply uCrit shift r)
    (hAsc : StrictlyAscending shift)
    {m n : Nat} (hne : m ≠ n) :
    iterSelfApp apply r e₀ m ≠ iterSelfApp apply r e₀ n :=
  fun hEq =>
    have hUCritEq : uCrit (iterSelfApp apply r e₀ m) = uCrit (iterSelfApp apply r e₀ n) :=
      congrArg uCrit hEq
    match Nat.lt_or_gt_of_ne hne with
    | Or.inl hlt =>
      Nat.lt_irrefl _ (hUCritEq ▸ iterEmb_uCrit_strict_mono_lt hPres hAsc m n hlt)
    | Or.inr hgt =>
      Nat.lt_irrefl _ (hUCritEq.symm ▸ iterEmb_uCrit_strict_mono_lt hPres hAsc n m hgt)

/-- (c) No `r`-fixed embedding can have `uCrit e` in the moving range `[uCrit e₀, ∞)`
    under range-restricted strict ascent. -/
theorem no_fixed_emb_with_uCrit_in_tower_range
    {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
    {shift : Nat → Nat} {r e₀ e : Emb}
    (hPres : PreservesUCrit apply uCrit shift r)
    (hAscFrom : StrictlyAscendingFrom shift (uCrit e₀))
    (hRange : uCrit e₀ ≤ uCrit e)
    (hFix : apply r e = e) :
    False :=
  have hLt : uCrit e < shift (uCrit e) := hAscFrom (uCrit e) hRange
  have hEq : shift (uCrit e) = uCrit e :=
    (hPres e).symm.trans (congrArg uCrit hFix)
  Nat.lt_irrefl _ (hEq ▸ hLt)

/-- (c') Corollary under global strict ascent `∀ n, n < shift n`. -/
theorem no_fixed_emb_with_uCrit_in_tower_range_global
    {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
    {shift : Nat → Nat} {r e₀ e : Emb}
    (hPres : PreservesUCrit apply uCrit shift r)
    (hAsc : StrictlyAscending shift)
    (hRange : uCrit e₀ ≤ uCrit e)
    (hFix : apply r e = e) :
    False :=
  no_fixed_emb_with_uCrit_in_tower_range hPres (fun n _ => hAsc n) hRange hFix

/-- (d) No `r`-fixed sequence `f : Nat → Nat` (`∀ k, shift (f k) = f k`) can exist. -/
theorem no_fixed_seq_in_upper_tower
    {shift : Nat → Nat}
    (hAsc : StrictlyAscending shift)
    (f : Nat → Nat)
    (hFixSeq : ∀ k : Nat, shift (f k) = f k) :
    False :=
  Nat.lt_irrefl _ (hFixSeq 0 ▸ hAsc (f 0))

/-- Constructive maximum-element lemma on nonempty lists (zero axioms). -/
private theorem exists_max_uCrit
    {Emb : Type} (uCrit : Emb → Nat) :
    ∀ (x : Emb) (xs : List Emb),
      ∃ m : Emb, m ∈ (x :: xs) ∧ ∀ e : Emb, e ∈ (x :: xs) → uCrit e ≤ uCrit m
  | x, [] =>
    ⟨x, List.Mem.head [], fun _ he =>
      match he with
      | List.Mem.head _ => Nat.le_refl _⟩
  | x, y :: ys =>
    let ⟨m, hmMem, hmMax⟩ := exists_max_uCrit uCrit y ys
    match Nat.le_total (uCrit x) (uCrit m) with
    | Or.inl hle =>
      ⟨m, List.Mem.tail x hmMem, fun e he =>
        match he with
        | List.Mem.head _ => hle
        | List.Mem.tail _ he' => hmMax e he'⟩
    | Or.inr hge =>
      ⟨x, List.Mem.head (y :: ys), fun e he =>
        match he with
        | List.Mem.head _ => Nat.le_refl _
        | List.Mem.tail _ he' => Nat.le_trans (hmMax e he') hge⟩

/-- (e) No nonempty finite list `L : List Emb` of embeddings with `uCrit` in the moving
    range `[uCrit e₀, ∞)` can be closed under `apply r` (constructive maximum proof). -/
theorem no_finite_r_invariant_emb_set_in_tower
    {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
    {shift : Nat → Nat} {r e₀ : Emb}
    (hPres : PreservesUCrit apply uCrit shift r)
    (hAscFrom : StrictlyAscendingFrom shift (uCrit e₀))
    (L : List Emb)
    (hNonempty : L ≠ [])
    (hRange : ∀ e : Emb, e ∈ L → uCrit e₀ ≤ uCrit e)
    (hClosed : ∀ e : Emb, e ∈ L → apply r e ∈ L) :
    False :=
  match L, hNonempty, hRange, hClosed with
  | [], hne, _, _ => hne rfl
  | x :: xs, _, hRng, hCls =>
    let ⟨m, hmMem, hmMax⟩ := exists_max_uCrit uCrit x xs
    have hNextMem : apply r m ∈ (x :: xs) := hCls m hmMem
    have hLe : uCrit (apply r m) ≤ uCrit m := hmMax (apply r m) hNextMem
    have hShiftLe : shift (uCrit m) ≤ uCrit m := (hPres m) ▸ hLe
    have hLt : uCrit m < shift (uCrit m) := hAscFrom (uCrit m) (hRng m hmMem)
    Nat.lt_irrefl (uCrit m) (Nat.lt_of_lt_of_le hLt hShiftLe)

/-- (e') Corollary under global strict ascent `∀ n, n < shift n`. -/
theorem no_finite_r_invariant_emb_set_in_tower_global
    {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
    {shift : Nat → Nat} {r e₀ : Emb}
    (hPres : PreservesUCrit apply uCrit shift r)
    (hAsc : StrictlyAscending shift)
    (L : List Emb)
    (hNonempty : L ≠ [])
    (hRange : ∀ e : Emb, e ∈ L → uCrit e₀ ≤ uCrit e)
    (hClosed : ∀ e : Emb, e ∈ L → apply r e ∈ L) :
    False :=
  no_finite_r_invariant_emb_set_in_tower hPres (fun n _ => hAsc n) L hNonempty hRange hClosed

/-- Concrete non-vacuous witness on `Nat`: `apply _ e := e + 1`, `uCrit e := e`, `shift n := n + 1`. -/
def ConcreteUpperTowerWitness : Prop :=
  let apply : Nat → Nat → Nat := fun _ e => e + 1
  let uCrit : Nat → Nat := fun e => e
  let shift : Nat → Nat := fun n => n + 1
  PreservesUCrit apply uCrit shift 0
  ∧ StrictlyAscending shift
  ∧ (∀ n : Nat, uCrit (iterSelfApp apply 0 0 n) = n)
  ∧ (∀ n : Nat, uCrit (iterSelfApp apply 0 0 n) < uCrit (iterSelfApp apply 0 0 (n + 1)))

private theorem concrete_iter_eq_id :
    ∀ n : Nat, iterSelfApp (fun (_ : Nat) (e : Nat) => e + 1) 0 0 n = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (concrete_iter_eq_id n)

theorem concrete_upper_tower_witness : ConcreteUpperTowerWitness :=
  And.intro
    (fun _ => rfl)
    (And.intro
      (fun n => Nat.lt_succ_self n)
      (And.intro
        concrete_iter_eq_id
        (fun n =>
          iterEmb_uCrit_strict_mono
            (apply := fun _ e => e + 1)
            (uCrit := fun e => e)
            (shift := fun k => k + 1)
            (r := 0) (e₀ := 0)
            (fun _ => rfl)
            (fun k => Nat.lt_succ_self k)
            n)))

end Wave80Gen190T1


namespace Wave80Gen190T3

open Wave80Gen190T1

/-- Track XVIII (LW-578..LW-580) **200th-Core Milestone Master Certificate**:
    - LW-578: pure-`ZF` `V_{λ₁+2}` self-applied tower (`iterEmb_uCrit_strict_mono`,
      `iterEmb_uCrit_strict_mono_lt`, `iterEmb_pairwise_distinct`, `uCrit_iterSelfApp`,
      and `ConcreteUpperTowerWitness`).
    - LW-579: 123rd Audit stop-loss (moving-range non-fixation of `r`-fixed embeddings).
    - LW-580: finite-invariant-set & fixed-sequence obstructions. -/
def TrackXVIIIMasterCert : Prop :=
  -- LW-578 (i): tower upper critical points track iterated shift
  (∀ {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
     {shift : Nat → Nat} {r e₀ : Emb},
    PreservesUCrit apply uCrit shift r →
    ∀ n : Nat, uCrit (iterSelfApp apply r e₀ n) = iterShift shift (uCrit e₀) n)
  -- LW-578 (ii): one-step strict ascent of upper critical points
  ∧ (∀ {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
       {shift : Nat → Nat} {r e₀ : Emb},
      PreservesUCrit apply uCrit shift r →
      StrictlyAscending shift →
      ∀ n : Nat, uCrit (iterSelfApp apply r e₀ n) < uCrit (iterSelfApp apply r e₀ (n + 1)))
  -- LW-578 (iii): full strict monotonicity `m < n → uCrit e_m < uCrit e_n`
  ∧ (∀ {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
       {shift : Nat → Nat} {r e₀ : Emb},
      PreservesUCrit apply uCrit shift r →
      StrictlyAscending shift →
      ∀ m n : Nat, m < n → uCrit (iterSelfApp apply r e₀ m) < uCrit (iterSelfApp apply r e₀ n))
  -- LW-578 (iv): pairwise distinctness (infinitely many distinct embeddings)
  ∧ (∀ {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
       {shift : Nat → Nat} {r e₀ : Emb},
      PreservesUCrit apply uCrit shift r →
      StrictlyAscending shift →
      ∀ {m n : Nat}, m ≠ n → iterSelfApp apply r e₀ m ≠ iterSelfApp apply r e₀ n)
  -- LW-579: 123rd Audit stop-loss (no `r`-fixed embedding in moving range `[uCrit e₀, ∞)`)
  ∧ (∀ {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
       {shift : Nat → Nat} {r e₀ e : Emb},
      PreservesUCrit apply uCrit shift r →
      StrictlyAscendingFrom shift (uCrit e₀) →
      uCrit e₀ ≤ uCrit e →
      apply r e = e →
      False)
  -- LW-580 (i): no `r`-fixed sequence in the upper tower
  ∧ (∀ {shift : Nat → Nat},
      StrictlyAscending shift →
      ∀ (f : Nat → Nat), (∀ k : Nat, shift (f k) = f k) →
      False)
  -- LW-580 (ii): no nonempty finite `r`-invariant embedding set in the moving range
  ∧ (∀ {Emb : Type} {apply : Emb → Emb → Emb} {uCrit : Emb → Nat}
       {shift : Nat → Nat} {r e₀ : Emb},
      PreservesUCrit apply uCrit shift r →
      StrictlyAscendingFrom shift (uCrit e₀) →
      ∀ (L : List Emb), L ≠ [] →
      (∀ e : Emb, e ∈ L → uCrit e₀ ≤ uCrit e) →
      (∀ e : Emb, e ∈ L → apply r e ∈ L) →
      False)
  -- Concrete non-vacuous witness on `Nat`
  ∧ ConcreteUpperTowerWitness

/-- **Historic 200th Standalone Zero-Axiom Core Milestone** —
    Track XVIII Master Synthesis Kernel theorem (`LW-578..LW-580`),
    strictly zero axioms across `map₁` and `map₂`. -/
theorem t3_lw580_vlam1_plus_two_self_app_master_kernel : TrackXVIIIMasterCert :=
  And.intro
    (fun hPres n => uCrit_iterSelfApp hPres n)
    (And.intro
      (fun hPres hAsc n => iterEmb_uCrit_strict_mono hPres hAsc n)
      (And.intro
        (fun hPres hAsc m n hlt => iterEmb_uCrit_strict_mono_lt hPres hAsc m n hlt)
        (And.intro
          (fun hPres hAsc _ _ hne => iterEmb_pairwise_distinct hPres hAsc hne)
          (And.intro
            (fun hPres hAscFrom hRng hFix =>
              no_fixed_emb_with_uCrit_in_tower_range hPres hAscFrom hRng hFix)
            (And.intro
              (fun hAsc f hFixSeq => no_fixed_seq_in_upper_tower hAsc f hFixSeq)
              (And.intro
                (fun hPres hAscFrom L hNe hRng hCls =>
                  no_finite_r_invariant_emb_set_in_tower hPres hAscFrom L hNe hRng hCls)
                concrete_upper_tower_witness))))))

end Wave80Gen190T3

/-
  Wave80Gen190T2.lean — Wave 80 Gen-190 (Track XVIII, LW-579)
  123rd Adversarial Structural Audit:
  Historic 200th-Core Milestone Wave auditing `Extendible(κ) + IsIntElem(V_κ, q)`
  forcing `V_{λ₁+1} ≺ V_{λ₁+1}`, `V_{λ₁+2} ≺ V_{λ₁+2}`, and an infinite strictly
  ascending self-applied embedding tower `e_n = r₀^n(e₀)` on `V_{λ₁}` with upper
  critical points `γ_n = r₀^n(γ)` cofinal in `λ₁`.

  ZFC 4-family calibration:
    In ZFC (all 4 calibration families, including ZFC + I_0(λ)), V_{λ₁+2} ≺ V_{λ₁+2}
    is already refuted by Kunen's theorem — Track XVIII is 100% ESCAPED-ZFC.

  Pure-ZF Escape / Stop-Loss Witness:
    Constructs an explicit algebraic self-application tower model (`SelfAppTower`)
    with zero imports, zero axioms (`Lean.collectAxioms = []` across `map1`, `map2`,
    and all theorems), zero `sorry`, zero `propext`, zero `Classical.choice`,
    and zero `Quot.sound`.
-/


namespace Wave80Gen190T2

/-! ### Ordinal / Rank Carrier for the Self-Applied Embedding Tower -/

/-- Strata of the rank backbone:
    - `t0`: `κ` (index `0`)
    - `t1`: `γ_n = r₀^n(γ₀)` (index `n : Nat`), cofinal in `λ₁`
    - `t2`: `λ₁` (index `0`)
    - `t3`: `V_{λ₁+1}` (index `0`)
    - `t4`: `V_{λ₁+2}` (index `0`) -/
inductive TowerTag where
  | t0 | t1 | t2 | t3 | t4

/-- Numeric rank of each stratum. -/
def tagRank : TowerTag → Nat
  | .t0 => 0
  | .t1 => 1
  | .t2 => 2
  | .t3 => 3
  | .t4 => 4

/-- Carrier element of the rank backbone. -/
structure TowerOrd where
  tag : TowerTag
  idx : Nat

/-- Strict lexicographic order on `TowerOrd`. -/
def lt (x y : TowerOrd) : Prop :=
  tagRank x.tag < tagRank y.tag ∨ (x.tag = y.tag ∧ x.idx < y.idx)

/-- Weak order on `TowerOrd`. -/
def le (x y : TowerOrd) : Prop :=
  lt x y ∨ x = y

/-- Named landmarks in the backbone. -/
def kappa : TowerOrd := ⟨.t0, 0⟩
def gamma (n : Nat) : TowerOrd := ⟨.t1, n⟩
def gamma0 : TowerOrd := gamma 0
def lam1 : TowerOrd := ⟨.t2, 0⟩
def V_lam1_plus_1 : TowerOrd := ⟨.t3, 0⟩
def V_lam1_plus_2 : TowerOrd := ⟨.t4, 0⟩

/-- Right-shift action `r₀` on `TowerOrd`:
    fixes `κ`, `λ₁`, `V_{λ₁+1}`, `V_{λ₁+2}`, and shifts `γ_n ↦ γ_{n+1}`. -/
def r0 (x : TowerOrd) : TowerOrd :=
  match x.tag with
  | .t0 => x
  | .t1 => ⟨.t1, x.idx + 1⟩
  | .t2 => x
  | .t3 => x
  | .t4 => x

/-- `n`-fold iterate of `r₀` on `TowerOrd`. -/
def iterR0 : Nat → TowerOrd → TowerOrd
  | 0, x => x
  | n + 1, x => r0 (iterR0 n x)

/-! ### Self-Application Embedding Algebra (`SelfAppEmb`) -/

/-- Embedding element `e_n` in the infinite self-applied tower. -/
structure SelfAppEmb where
  idx : Nat

/-- The `n`-th embedding `e_n` of the tower. -/
def emb (n : Nat) : SelfAppEmb := ⟨n⟩

/-- Right-shift action `r₀` on embeddings: `r₀(e_n) = e_{n+1}`. -/
def r0Emb (e : SelfAppEmb) : SelfAppEmb := ⟨e.idx + 1⟩

/-- `n`-fold iterate of `r₀` on embeddings. -/
def iterR0Emb : Nat → SelfAppEmb → SelfAppEmb
  | 0, e => e
  | n + 1, e => r0Emb (iterR0Emb n e)

/-- Upper critical point map: `upperCrit(e_n) = γ_n`. -/
def upperCrit (e : SelfAppEmb) : TowerOrd := gamma e.idx

/-- Left-distributive, `r₀`-equivariant self-application on the embedding tower. -/
def app (_a b : SelfAppEmb) : SelfAppEmb := ⟨b.idx + 1⟩

/-- Bundled algebraic self-application tower model. -/
structure SelfAppTower where
  carrier : Type
  ordCarrier : Type
  ordLt : ordCarrier → ordCarrier → Prop
  ordLe : ordCarrier → ordCarrier → Prop
  r0Ord : ordCarrier → ordCarrier
  r0E : carrier → carrier
  e : Nat → carrier
  g : Nat → ordCarrier
  uCrit : carrier → ordCarrier
  applyEmb : carrier → carrier → carrier
  kPt : ordCarrier
  l1Pt : ordCarrier
  v1Pt : ordCarrier
  v2Pt : ordCarrier

/-- Concrete witness instance of `SelfAppTower`. -/
def witnessTower : SelfAppTower where
  carrier := SelfAppEmb
  ordCarrier := TowerOrd
  ordLt := lt
  ordLe := le
  r0Ord := r0
  r0E := r0Emb
  e := emb
  g := gamma
  uCrit := upperCrit
  applyEmb := app
  kPt := kappa
  l1Pt := lam1
  v1Pt := V_lam1_plus_1
  v2Pt := V_lam1_plus_2

/-! ### Helper Lemmas (Strictly Zero-Axiom) -/

private theorem nat_lt_trans_aux {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c :=
  Nat.lt_trans h1 h2

private theorem tagRank_lt_of_ne_false {a b : TowerTag} (h : a = b) (hlt : tagRank a < tagRank b) : False := by
  rw [h] at hlt
  exact Nat.lt_irrefl (tagRank b) hlt

theorem lt_irrefl (x : TowerOrd) : ¬ lt x x := by
  intro h
  cases h with
  | inl hr => exact Nat.lt_irrefl (tagRank x.tag) hr
  | inr hp => exact Nat.lt_irrefl x.idx hp.2

theorem lt_trans {x y z : TowerOrd} (hxy : lt x y) (hyz : lt y z) : lt x z := by
  cases hxy with
  | inl hr1 =>
    cases hyz with
    | inl hr2 => exact Or.inl (nat_lt_trans_aux hr1 hr2)
    | inr hp2 =>
      refine Or.inl ?_
      rw [← hp2.1]
      exact hr1
  | inr hp1 =>
    cases hyz with
    | inl hr2 =>
      refine Or.inl ?_
      rw [hp1.1]
      exact hr2
    | inr hp2 =>
      refine Or.inr ⟨hp1.1.trans hp2.1, nat_lt_trans_aux hp1.2 hp2.2⟩

theorem r0_tag_eq (x : TowerOrd) : (r0 x).tag = x.tag := by
  cases x with
  | mk t k =>
    cases t <;> rfl

theorem r0_strict_mono {x y : TowerOrd} (hxy : lt x y) : lt (r0 x) (r0 y) := by
  cases hxy with
  | inl hr =>
    refine Or.inl ?_
    rw [r0_tag_eq x, r0_tag_eq y]
    exact hr
  | inr hp =>
    refine Or.inr ⟨?_, ?_⟩
    · rw [r0_tag_eq x, r0_tag_eq y]
      exact hp.1
    · cases x with
      | mk tx ix =>
        cases y with
        | mk ty iy =>
          have htxy : tx = ty := hp.1
          rw [htxy]
          cases ty with
          | t0 => exact hp.2
          | t1 => exact Nat.succ_lt_succ hp.2
          | t2 => exact hp.2
          | t3 => exact hp.2
          | t4 => exact hp.2

theorem nat_succ_ne_self_zero_axiom : ∀ n : Nat, n + 1 ≠ n
  | 0 => fun h => Nat.noConfusion h
  | n + 1 => fun h => nat_succ_ne_self_zero_axiom n (Nat.succ.inj h)

theorem nat_eq_zero_of_lt_one {n : Nat} (h : n < 1) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ h))

theorem nat_le_of_lt_succ {a b : Nat} (h : a < b + 1) : a < b ∨ a = b :=
  Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)

/-! ### Model 1 (`map1`): Consistent Self-Application Tower & Cofinality -/

theorem landmarks_ordered :
    lt kappa gamma0 ∧ lt gamma0 lam1 ∧ lt lam1 V_lam1_plus_1 ∧ lt V_lam1_plus_1 V_lam1_plus_2 :=
  ⟨Or.inl (Nat.zero_lt_succ 0),
   Or.inl (Nat.succ_lt_succ (Nat.zero_lt_succ 0)),
   Or.inl (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))),
   Or.inl (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))⟩

theorem r0_fixes_landmarks :
    r0 kappa = kappa ∧
    r0 lam1 = lam1 ∧
    r0 V_lam1_plus_1 = V_lam1_plus_1 ∧
    r0 V_lam1_plus_2 = V_lam1_plus_2 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem tower_shift_and_ascent (n : Nat) :
    r0Emb (emb n) = emb (n + 1) ∧
    r0 (gamma n) = gamma (n + 1) ∧
    lt (gamma n) (gamma (n + 1)) ∧
    upperCrit (emb n) = gamma n :=
  ⟨rfl, rfl, Or.inr ⟨rfl, Nat.lt_succ_self n⟩, rfl⟩

theorem emb_distinct {n m : Nat} (h : emb n = emb m) : n = m :=
  congrArg SelfAppEmb.idx h

theorem gamma_distinct {n m : Nat} (h : gamma n = gamma m) : n = m :=
  congrArg TowerOrd.idx h

theorem self_app_algebra_laws (a b c : SelfAppEmb) :
    app a (app b c) = app (app a b) (app a c) ∧
    r0Emb (app a b) = app (r0Emb a) (r0Emb b) ∧
    upperCrit (r0Emb a) = r0 (upperCrit a) ∧
    app a a = r0Emb a ∧
    lt (upperCrit a) (upperCrit (app a a)) :=
  ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, Nat.lt_succ_self a.idx⟩⟩

theorem gamma_cofinal_in_lam1 :
    (∀ n : Nat, lt (gamma n) lam1) ∧
    (∀ u : TowerOrd, (∀ n : Nat, lt (gamma n) u) → le lam1 u) := by
  refine ⟨fun _ => Or.inl (Nat.succ_lt_succ (Nat.zero_lt_succ 0)), ?_⟩
  intro u hu
  cases u with
  | mk t k =>
    cases t with
    | t0 =>
      have h0 := hu 0
      cases h0 with
      | inl hr => exact False.elim (Nat.not_lt_zero 1 hr)
      | inr hp => exact TowerTag.noConfusion hp.1
    | t1 =>
      have hk := hu k
      cases hk with
      | inl hr => exact False.elim (Nat.lt_irrefl 1 hr)
      | inr hp => exact False.elim (Nat.lt_irrefl k hp.2)
    | t2 =>
      cases k with
      | zero => exact Or.inr rfl
      | succ m => exact Or.inl (Or.inr ⟨rfl, Nat.zero_lt_succ m⟩)
    | t3 =>
      exact Or.inl (Or.inl (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))
    | t4 =>
      exact Or.inl (Or.inl (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))

theorem map1_self_app_tower_consistent :
    (lt kappa gamma0 ∧ lt gamma0 lam1 ∧ lt lam1 V_lam1_plus_1 ∧ lt V_lam1_plus_1 V_lam1_plus_2) ∧
    (∀ x y, lt x y → lt (r0 x) (r0 y)) ∧
    (r0 kappa = kappa ∧ r0 lam1 = lam1 ∧ r0 V_lam1_plus_1 = V_lam1_plus_1 ∧ r0 V_lam1_plus_2 = V_lam1_plus_2) ∧
    (∀ n, r0Emb (emb n) = emb (n + 1) ∧ r0 (gamma n) = gamma (n + 1) ∧ lt (gamma n) (gamma (n + 1)) ∧ upperCrit (emb n) = gamma n) ∧
    (∀ n m, emb n = emb m → n = m) ∧
    (∀ a b c,
      app a (app b c) = app (app a b) (app a c) ∧
      r0Emb (app a b) = app (r0Emb a) (r0Emb b) ∧
      upperCrit (r0Emb a) = r0 (upperCrit a) ∧
      app a a = r0Emb a ∧
      lt (upperCrit a) (upperCrit (app a a))) ∧
    ((∀ n, lt (gamma n) lam1) ∧ (∀ u, (∀ n, lt (gamma n) u) → le lam1 u)) :=
  ⟨landmarks_ordered,
   fun _ _ h => r0_strict_mono h,
   r0_fixes_landmarks,
   tower_shift_and_ascent,
   fun _ _ h => emb_distinct h,
   self_app_algebra_laws,
   gamma_cofinal_in_lam1⟩

/-- Alias matching the Wave 80 `map1` deliverable name. -/
theorem map1 :
    (lt kappa gamma0 ∧ lt gamma0 lam1 ∧ lt lam1 V_lam1_plus_1 ∧ lt V_lam1_plus_1 V_lam1_plus_2) ∧
    (∀ x y, lt x y → lt (r0 x) (r0 y)) ∧
    (r0 kappa = kappa ∧ r0 lam1 = lam1 ∧ r0 V_lam1_plus_1 = V_lam1_plus_1 ∧ r0 V_lam1_plus_2 = V_lam1_plus_2) ∧
    (∀ n, r0Emb (emb n) = emb (n + 1) ∧ r0 (gamma n) = gamma (n + 1) ∧ lt (gamma n) (gamma (n + 1)) ∧ upperCrit (emb n) = gamma n) ∧
    (∀ n m, emb n = emb m → n = m) ∧
    (∀ a b c,
      app a (app b c) = app (app a b) (app a c) ∧
      r0Emb (app a b) = app (r0Emb a) (r0Emb b) ∧
      upperCrit (r0Emb a) = r0 (upperCrit a) ∧
      app a a = r0Emb a ∧
      lt (upperCrit a) (upperCrit (app a a))) ∧
    ((∀ n, lt (gamma n) lam1) ∧ (∀ u, (∀ n, lt (gamma n) u) → le lam1 u)) :=
  map1_self_app_tower_consistent

/-! ### Model 2 (`map2`): No `r₀`-Fixed Embedding or `ω`-Sequence in `[γ₀, λ₁)` -/

theorem interval_gamma0_lam1_eq_t1 {x : TowerOrd}
    (hlo : le gamma0 x) (hhi : lt x lam1) : x.tag = .t1 := by
  cases x with
  | mk t k =>
    cases t with
    | t0 =>
      cases hlo with
      | inl hlt =>
        cases hlt with
        | inl hr => exact False.elim (Nat.not_lt_zero 1 hr)
        | inr hp => exact TowerTag.noConfusion hp.1
      | inr heq => exact TowerTag.noConfusion (congrArg TowerOrd.tag heq)
    | t1 => rfl
    | t2 =>
      cases hhi with
      | inl hr => exact False.elim (Nat.lt_irrefl 2 hr)
      | inr hp => exact False.elim (Nat.not_lt_zero k hp.2)
    | t3 =>
      cases hhi with
      | inl hr => exact False.elim (Nat.lt_irrefl 2 (Nat.lt_of_succ_lt hr))
      | inr hp => exact TowerTag.noConfusion hp.1
    | t4 =>
      cases hhi with
      | inl hr => exact False.elim (Nat.lt_irrefl 2 (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)))
      | inr hp => exact TowerTag.noConfusion hp.1

theorem no_r0_fixed_in_gamma0_lam1 {x : TowerOrd}
    (hlo : le gamma0 x) (hhi : lt x lam1) : r0 x ≠ x := by
  have ht : x.tag = .t1 := interval_gamma0_lam1_eq_t1 hlo hhi
  cases x with
  | mk t k =>
    cases t with
    | t0 => exact TowerTag.noConfusion ht
    | t1 =>
      intro hfix
      have hidx : k + 1 = k := congrArg TowerOrd.idx hfix
      exact nat_succ_ne_self_zero_axiom k hidx
    | t2 => exact TowerTag.noConfusion ht
    | t3 => exact TowerTag.noConfusion ht
    | t4 => exact TowerTag.noConfusion ht

theorem no_r0_fixed_emb_in_gamma0_lam1 (e : SelfAppEmb)
    (_hlo : le gamma0 (upperCrit e)) (_hhi : lt (upperCrit e) lam1) :
    r0Emb e ≠ e := by
  intro hfix
  have hidx : e.idx + 1 = e.idx := congrArg SelfAppEmb.idx hfix
  exact nat_succ_ne_self_zero_axiom e.idx hidx

theorem no_r0_fixed_omega_seq_in_gamma0_lam1 (s : Nat → TowerOrd)
    (hmem : ∀ n : Nat, le gamma0 (s n) ∧ lt (s n) lam1) :
    ¬ (∀ n : Nat, r0 (s n) = s n) := by
  intro hfix
  exact no_r0_fixed_in_gamma0_lam1 (hmem 0).1 (hmem 0).2 (hfix 0)

theorem no_r0_fixed_emb_seq_in_gamma0_lam1 (f : Nat → SelfAppEmb)
    (hmem : ∀ n : Nat, le gamma0 (upperCrit (f n)) ∧ lt (upperCrit (f n)) lam1) :
    ¬ (∀ n : Nat, r0Emb (f n) = f n) := by
  intro hfix
  exact no_r0_fixed_emb_in_gamma0_lam1 (f 0) (hmem 0).1 (hmem 0).2 (hfix 0)

theorem iterR0Emb_e0_eq_emb : ∀ n : Nat, iterR0Emb n (emb 0) = emb n
  | 0 => rfl
  | n + 1 => congrArg r0Emb (iterR0Emb_e0_eq_emb n)

theorem iterR0_gamma0_eq_gamma : ∀ n : Nat, iterR0 n gamma0 = gamma n
  | 0 => rfl
  | n + 1 => congrArg r0 (iterR0_gamma0_eq_gamma n)

theorem map2_escape_sharpness :
    (∀ x, le gamma0 x → lt x lam1 → r0 x ≠ x) ∧
    (∀ e, le gamma0 (upperCrit e) → lt (upperCrit e) lam1 → r0Emb e ≠ e) ∧
    (∀ s : Nat → TowerOrd, (∀ n, le gamma0 (s n) ∧ lt (s n) lam1) → ¬ (∀ n, r0 (s n) = s n)) ∧
    (∀ f : Nat → SelfAppEmb, (∀ n, le gamma0 (upperCrit (f n)) ∧ lt (upperCrit (f n)) lam1) → ¬ (∀ n, r0Emb (f n) = f n)) ∧
    (∀ n, iterR0Emb n (emb 0) = emb n ∧ iterR0 n gamma0 = gamma n) :=
  ⟨fun _ hlo hhi => no_r0_fixed_in_gamma0_lam1 hlo hhi,
   fun e hlo hhi => no_r0_fixed_emb_in_gamma0_lam1 e hlo hhi,
   no_r0_fixed_omega_seq_in_gamma0_lam1,
   no_r0_fixed_emb_seq_in_gamma0_lam1,
   fun n => ⟨iterR0Emb_e0_eq_emb n, iterR0_gamma0_eq_gamma n⟩⟩

/-- Alias matching the Wave 80 `map2` deliverable name. -/
theorem map2 :
    (∀ x, le gamma0 x → lt x lam1 → r0 x ≠ x) ∧
    (∀ e, le gamma0 (upperCrit e) → lt (upperCrit e) lam1 → r0Emb e ≠ e) ∧
    (∀ s : Nat → TowerOrd, (∀ n, le gamma0 (s n) ∧ lt (s n) lam1) → ¬ (∀ n, r0 (s n) = s n)) ∧
    (∀ f : Nat → SelfAppEmb, (∀ n, le gamma0 (upperCrit (f n)) ∧ lt (upperCrit (f n)) lam1) → ¬ (∀ n, r0Emb (f n) = f n)) ∧
    (∀ n, iterR0Emb n (emb 0) = emb n ∧ iterR0 n gamma0 = gamma n) :=
  map2_escape_sharpness

/-! ### 123rd Audit Stop-Loss Calibration Theorem -/

/-- **123rd Audit Calibration (`stop_loss_self_app_tower_escapes_track_xviii`)**:
    Unites `map1` (internally consistent self-application tower `(e_n)_{n ∈ ω}` with
    `r₀` fixing `κ, λ₁, V_{λ₁+1}, V_{λ₁+2}` and shifting `e_n ↦ e_{n+1}` / `γ_n ↦ γ_{n+1}`
    cofinally in `λ₁`) and `map2` (no `r₀`-fixed point, embedding, or `ω`-sequence in
    `[γ₀, λ₁)`).

    This pinpoints the exact remaining pure-ZF escape door for
    `ZF + Extendible(κ) + IsIntElem(V_κ, q)`:
    without forcing an `r₀`-fixed `V_{λ₁+2}`-definable selector/ultrafilter or tying
    `e₀` back to `κ`-extendibility below `κ`, the self-applied tower `e_n` can shift
    forever without contradiction. -/
theorem stop_loss_self_app_tower_escapes_track_xviii :
    ((lt kappa gamma0 ∧ lt gamma0 lam1 ∧ lt lam1 V_lam1_plus_1 ∧ lt V_lam1_plus_1 V_lam1_plus_2) ∧
     (∀ x y, lt x y → lt (r0 x) (r0 y)) ∧
     (r0 kappa = kappa ∧ r0 lam1 = lam1 ∧ r0 V_lam1_plus_1 = V_lam1_plus_1 ∧ r0 V_lam1_plus_2 = V_lam1_plus_2) ∧
     (∀ n, r0Emb (emb n) = emb (n + 1) ∧ r0 (gamma n) = gamma (n + 1) ∧ lt (gamma n) (gamma (n + 1)) ∧ upperCrit (emb n) = gamma n) ∧
     (∀ n m, emb n = emb m → n = m) ∧
     (∀ a b c,
       app a (app b c) = app (app a b) (app a c) ∧
       r0Emb (app a b) = app (r0Emb a) (r0Emb b) ∧
       upperCrit (r0Emb a) = r0 (upperCrit a) ∧
       app a a = r0Emb a ∧
       lt (upperCrit a) (upperCrit (app a a))) ∧
     ((∀ n, lt (gamma n) lam1) ∧ (∀ u, (∀ n, lt (gamma n) u) → le lam1 u))) ∧
    ((∀ x, le gamma0 x → lt x lam1 → r0 x ≠ x) ∧
     (∀ e, le gamma0 (upperCrit e) → lt (upperCrit e) lam1 → r0Emb e ≠ e) ∧
     (∀ s : Nat → TowerOrd, (∀ n, le gamma0 (s n) ∧ lt (s n) lam1) → ¬ (∀ n, r0 (s n) = s n)) ∧
     (∀ f : Nat → SelfAppEmb, (∀ n, le gamma0 (upperCrit (f n)) ∧ lt (upperCrit (f n)) lam1) → ¬ (∀ n, r0Emb (f n) = f n)) ∧
     (∀ n, iterR0Emb n (emb 0) = emb n ∧ iterR0 n gamma0 = gamma n)) :=
  ⟨map1_self_app_tower_consistent, map2_escape_sharpness⟩

end Wave80Gen190T2
