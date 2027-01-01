import LaverAlgebraAndSelfDistributiveCliff

/-!
# HOD Dichotomy and `V_{λ+2}` Rigidity (`Wave 69 Gen-179`, `LW-545`, Tracks VI & VII)

Pure first-order `ZF` formalization (zero `AC`, zero `DC`, zero `sorry`) of the
Suzuki–Goldberg fixed-parameter non-definability theorem for elementary embeddings
`j : M ≺ M` of arbitrary transitive sets `M`, specialized to `M = V_{λ+2}`,
together with parameter-free rigidity, below-critical-point rigidity, and
definable well-order rigidity.

All main theorems are lifted to `Bk.ModelsZFAxioms.*`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section FormulaHelpers

/-- Variable renaming for pure first-order formulas. -/
def Formula.map {α β : Type} (f : α → β) : Formula α → Formula β
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .neg a => .neg (a.map f)
  | .and a b => .and (a.map f) (b.map f)
  | .all a => .all (a.map (Option.map f))

theorem Formula.sat_map {V : Type} [ZF V] {α β : Type} (M : V) (f : α → β)
    (φ : Formula α) (v : β → V) :
    (φ.map f).sat M v ↔ φ.sat M (v ∘ f) := by
  induction φ generalizing β with
  | eq i j => rfl
  | mem i j => rfl
  | neg a ih => simp [map, sat, ih]
  | and a b iha ihb => simp [map, sat, iha, ihb]
  | all a ih =>
    simp only [map, sat, ih]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    have hcomp : extendEnv v x ∘ Option.map f = extendEnv (v ∘ f) x := by
      funext i
      cases i <;> rfl
    rw [hcomp]

theorem Formula.sat_ex' {V : Type} [ZF V] {α : Type} {M : V} {a : Formula (Option α)}
    {v : α → V} :
    a.ex.sat M v ↔ ∃ x, x ∈ M ∧ a.sat M (extendEnv v x) := by
  simp only [Formula.ex, Formula.sat]
  constructor
  · intro h
    exact Classical.byContradiction fun hne =>
      h fun x hx hsat => hne ⟨x, hx, hsat⟩
  · rintro ⟨x, hx, hsat⟩ hall
    exact hall x hx hsat

/-- Environment assigning `(a, x)` to `AddVars 2 Empty`.
In `AddVars 2 Empty = Option (Option Empty)`, `none ↦ x`, `some none ↦ a`. -/
def env2Add {V : Type} (a x : V) : AddVars 2 Empty → V
  | none => x
  | some none => a
  | some (some e) => nomatch e

/-- Environment assigning `(a, x, y)` to `AddVars 3 Empty`.
In `AddVars 3 Empty = Option (Option (Option Empty))`,
`none ↦ y`, `some none ↦ x`, `some (some none) ↦ a`. -/
def env3Add {V : Type} (a x y : V) : AddVars 3 Empty → V
  | none => y
  | some none => x
  | some (some none) => a
  | some (some (some e)) => nomatch e

/-- Environment assigning `(a, A, R, m)` to `AddVars 4 Empty`.
`none ↦ m`, `some none ↦ R`, `some (some none) ↦ A`, `some (some (some none)) ↦ a`. -/
def env4Add {V : Type} (a A R m : V) : AddVars 4 Empty → V
  | none => m
  | some none => R
  | some (some none) => A
  | some (some (some none)) => a
  | some (some (some (some e))) => nomatch e

theorem env2Add_in {V : Type} [ZF V] {M a x : V}
    (ha : a ∈ M) (hx : x ∈ M) :
    ∀ i, env2Add a x i ∈ M
  | none => hx
  | some none => ha
  | some (some e) => nomatch e

theorem env3Add_in {V : Type} [ZF V] {M a x y : V}
    (ha : a ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    ∀ i, env3Add a x y i ∈ M
  | none => hy
  | some none => hx
  | some (some none) => ha
  | some (some (some e)) => nomatch e

theorem env4Add_in {V : Type} [ZF V] {M a A R m : V}
    (ha : a ∈ M) (hA : A ∈ M) (hR : R ∈ M) (hm : m ∈ M) :
    ∀ i, env4Add a A R m i ∈ M
  | none => hm
  | some none => hR
  | some (some none) => hA
  | some (some (some none)) => ha
  | some (some (some (some e))) => nomatch e

/-- First-order definability of the graph of `j` in `(M, ∈)` from parameter `a`. -/
def DefinableGraphIn {V : Type} [ZF V] (M a j : V)
    (φ : Formula (AddVars 3 Empty)) : Prop :=
  ∀ x, x ∈ M → ∀ y, y ∈ M → (φ.sat M (env3Add a x y) ↔ y = app j x)

/-- Rename `(a, x, y)` to `(a, y, y)` so `φ` tests fixed points `φ(a, y, y)`. -/
def renameDiag3 : AddVars 3 Empty → AddVars 3 Empty
  | none => none
  | some none => none
  | some (some none) => some (some none)
  | some (some (some e)) => nomatch e

/-- Formula `ψ(a, x) := ∀ y ∈ x, φ(a, y, y)` over `AddVars 2 Empty`. -/
def allFixedBelowFormula (φ : Formula (AddVars 3 Empty)) : Formula (AddVars 2 Empty) :=
  Formula.all ((Formula.mem none (some none)).imp (φ.map renameDiag3))

theorem allFixedBelowFormula_sat {V : Type} [ZF V] {M a x : V}
    (φ : Formula (AddVars 3 Empty)) :
    (allFixedBelowFormula φ).sat M (env2Add a x) ↔
      ∀ y, y ∈ M → y ∈ x → φ.sat M (env3Add a y y) := by
  simp only [allFixedBelowFormula, Formula.sat, Formula.sat_imp, Formula.sat_map]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  have hmem : extendEnv (env2Add a x) y none ∈ extendEnv (env2Add a x) y (some none) ↔
      y ∈ x := Iff.rfl
  rw [hmem]
  refine imp_congr_right fun _ => ?_
  have hcomp : extendEnv (env2Add a x) y ∘ renameDiag3 = env3Add a y y := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => rfl
      | some i =>
        cases i with
        | none => rfl
        | some e => exact nomatch e
  rw [hcomp]

/-- Unordered pair formula `isUp(u, x, y)` in a transitive set `M`. -/
def isUpFormula {α : Type} (u x y : α) : Formula α :=
  Formula.all ((Formula.mem none (some u)).equiv
    ((Formula.eq none (some x)).or (Formula.eq none (some y))))

theorem isUpFormula_sat {V : Type} [ZF V] {M : V} (hM : TransSet M)
    {α : Type} (u x y : α) (v : α → V)
    (hu : v u ∈ M) (hx : v x ∈ M) (hy : v y ∈ M) :
    (isUpFormula u x y).sat M v ↔ v u = up (v x) (v y) := by
  simp only [isUpFormula, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv]
  constructor
  · intro h
    apply ext
    intro z
    rw [mem_up]
    by_cases hz : z ∈ M
    · exact h z hz
    · constructor
      · intro hzu; exact (hz (hM _ hu z hzu)).elim
      · rintro (rfl | rfl)
        · exact (hz hx).elim
        · exact (hz hy).elim
  · intro h z _
    rw [h, mem_up]

/-- Kuratowski ordered pair formula `isOp(p, x, y)` in a transitive set `M`. -/
def isOpFormula {α : Type} (p x y : α) : Formula α :=
  Formula.ex (Formula.ex (
    ((isUpFormula (some none) (some (some x)) (some (some x))).and
     (isUpFormula none (some (some x)) (some (some y)))).and
     (isUpFormula (some (some p)) (some none) none)))

theorem isOpFormula_sat {V : Type} [ZF V] {M : V} (hM : TransSet M)
    {α : Type} (p x y : α) (v : α → V)
    (hp : v p ∈ M) (hx : v x ∈ M) (hy : v y ∈ M) :
    (isOpFormula p x y).sat M v ↔ v p = op (v x) (v y) := by
  simp only [isOpFormula, Formula.sat_ex', Formula.sat]
  constructor
  · rintro ⟨u, huM, w, hwM, ⟨hu, hw⟩, hp_eq⟩
    have hu' : u = up (v x) (v x) :=
      (isUpFormula_sat hM (some none) (some (some x)) (some (some x))
        (extendEnv (extendEnv v u) w) huM hx hx).mp hu
    have hw' : w = up (v x) (v y) :=
      (isUpFormula_sat hM none (some (some x)) (some (some y))
        (extendEnv (extendEnv v u) w) hwM hx hy).mp hw
    have hp' : v p = up u w :=
      (isUpFormula_sat hM (some (some p)) (some none) none
        (extendEnv (extendEnv v u) w) hp huM hwM).mp hp_eq
    rw [hp', hu', hw']
    rfl
  · intro h
    have hp_up : up (up (v x) (v x)) (up (v x) (v y)) ∈ M := by
      have : v p = up (up (v x) (v x)) (up (v x) (v y)) := h
      rwa [← this]
    have huM : up (v x) (v x) ∈ M := hM _ hp_up _ (mem_up.mpr (.inl rfl))
    have hwM : up (v x) (v y) ∈ M := hM _ hp_up _ (mem_up.mpr (.inr rfl))
    refine ⟨up (v x) (v x), huM, up (v x) (v y), hwM, ⟨?_, ?_⟩, ?_⟩
    · exact (isUpFormula_sat hM (some none) (some (some x)) (some (some x))
        (extendEnv (extendEnv v (up (v x) (v x))) (up (v x) (v y))) huM hx hx).mpr rfl
    · exact (isUpFormula_sat hM none (some (some x)) (some (some y))
        (extendEnv (extendEnv v (up (v x) (v x))) (up (v x) (v y))) hwM hx hy).mpr rfl
    · exact (isUpFormula_sat hM (some (some p)) (some none) none
        (extendEnv (extendEnv v (up (v x) (v x))) (up (v x) (v y))) hp huM hwM).mpr h

/-- Membership of a Kuratowski ordered pair `op x y ∈ R` expressed in `(M, ∈)`. -/
def opMemFormula {α : Type} (R x y : α) : Formula α :=
  Formula.ex ((Formula.mem none (some R)).and (isOpFormula none (some x) (some y)))

theorem opMemFormula_sat {V : Type} [ZF V] {M : V} (hM : TransSet M)
    {α : Type} (R x y : α) (v : α → V)
    (hR : v R ∈ M) (hx : v x ∈ M) (hy : v y ∈ M) :
    (opMemFormula R x y).sat M v ↔ op (v x) (v y) ∈ v R := by
  simp only [opMemFormula, Formula.sat_ex', Formula.sat]
  constructor
  · rintro ⟨p, hpM, hpR, hpop⟩
    have hpeq : p = op (v x) (v y) :=
      (isOpFormula_sat hM none (some x) (some y) (extendEnv v p) hpM hx hy).mp hpop
    rwa [← hpeq]
  · intro hopR
    have hopM : op (v x) (v y) ∈ M := hM _ hR _ hopR
    refine ⟨op (v x) (v y), hopM, hopR, ?_⟩
    exact (isOpFormula_sat hM none (some x) (some y) (extendEnv v (op (v x) (v y))) hopM hx hy).mpr rfl

/-- Helper: `elemEmb` preserves `op x y` when `op x y ∈ M`. -/
theorem elemEmb_app_op {V : Type} [ZF V] {M j x y : V}
    (hM : TransSet M) (e : Elementary M j) (hopM : op x y ∈ M) :
    app j (op x y) = op (app j x) (app j y) := by
  have hfrag := e.fragment hM
  have hx_up : up x x ∈ M := hM _ hopM _ (mem_up.mpr (.inl rfl))
  have hxy_up : up x y ∈ M := hM _ hopM _ (mem_up.mpr (.inr rfl))
  have h1 : app j (op x y) = up (app j (up x x)) (app j (up x y)) := hfrag.unordered hopM
  rw [h1, hfrag.unordered hx_up, hfrag.unordered hxy_up]
  rfl

/-- Strict well-order predicate on a set `A` with relation set `R` of Kuratowski pairs. -/
def IsStrictWellOrder {V : Type} [ZF V] (A R : V) : Prop :=
  (∀ x y, x ∈ A → y ∈ A → op x y ∈ R → ¬ op y x ∈ R) ∧
  (∀ S : V, S ⊆ A → S ≠ ∅ →
    ∃ m, m ∈ S ∧ ∀ y, y ∈ S → y = m ∨ op m y ∈ R)

end FormulaHelpers

section SuzukiNonDefinability

variable {V : Type} [ZF V]

private theorem vRank_sub_mem {α β : V} (oβ : Ord β) (h : α ∈ β) :
    vRank α ⊆ vRank β := by
  intro x hx
  obtain ⟨γ, hγ, hsub⟩ := (mem_vRank_iff (oβ.mem h)).mp hx
  exact (mem_vRank_iff oβ).mpr ⟨γ, oβ.mem_trans h hγ, hsub⟩

private theorem vRank_sub_sub {α β : V} (oα : Ord α) (oβ : Ord β) (h : α ⊆ β) :
    vRank α ⊆ vRank β := by
  rcases (oα.subset_iff oβ).mp h with hlt | rfl
  · exact vRank_sub_mem oβ hlt
  · exact fun _ hx => hx

private theorem vRank_mem_mem {α β : V} (oβ : Ord β) (h : α ∈ β) :
    vRank α ∈ vRank β :=
  (mem_vRank_iff oβ).mpr ⟨α, h, fun _ hx => hx⟩

/-- **General Pure-`ZF` Suzuki Fixed-Parameter Non-Definability Theorem**:
For ANY transitive set `M`, ANY elementary embedding `j : M ≺ M`,
ANY critical point `κ ∈ M` (`CriticalAt j κ`), ANY `j`-fixed parameter `a ∈ M`
(`app j a = a`), and ANY first-order formula `φ : Formula (AddVars 3 Empty)`,
the graph of `j` is NOT definable in `(M, ∈)` from `a`. -/
theorem no_elemEmb_definable_from_fixed_param {M j κ a : V}
    (hM : TransSet M)
    (e : Elementary M j)
    (hκM : κ ∈ M) (cp : CriticalAt j κ)
    (haM : a ∈ M) (haFix : app j a = a)
    (φ : Formula (AddVars 3 Empty))
    (hdef : DefinableGraphIn M a j φ) : False := by
  have hψ_at_κ : (allFixedBelowFormula φ).sat M (env2Add a κ) := by
    rw [allFixedBelowFormula_sat]
    intro y hyM hyκ
    rw [hdef y hyM y hyM]
    exact (cp.2.2 y hyκ).symm
  have hψ_at_jκ : (allFixedBelowFormula φ).sat M (fun i => app j (env2Add a κ i)) :=
    (e.2 (allFixedBelowFormula φ) (env2Add a κ) (env2Add_in haM hκM)).mp hψ_at_κ
  have henv_eq : (fun i => app j (env2Add a κ i)) = env2Add a (app j κ) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => exact haFix
      | some e => exact nomatch e
  rw [henv_eq, allFixedBelowFormula_sat] at hψ_at_jκ
  have hκ_lt : κ ∈ app j κ := elemEmb_ord_crit_lt_app hM hM e hκM cp
  have hφ_κκ : φ.sat M (env3Add a κ κ) := hψ_at_jκ κ hκM hκ_lt
  have hfix : κ = app j κ := (hdef κ hκM κ hκM).mp hφ_κκ
  exact cp.2.1 hfix.symm

/-- Specialization to `M = V_{λ+2}` for any ordinal `λ` and `κ ∈ λ`. -/
theorem no_vlambda2_elem_definable_from_fixed_param {l j κ a : V}
    (ol : Ord l)
    (e : Elementary (vRank (succ (succ l))) j)
    (hκl : κ ∈ l) (cp : CriticalAt j κ)
    (haM : a ∈ vRank (succ (succ l))) (haFix : app j a = a)
    (φ : Formula (AddVars 3 Empty))
    (hdef : DefinableGraphIn (vRank (succ (succ l))) a j φ) : False := by
  have oM : Ord (succ (succ l)) := ol.succ.succ
  have hM : TransSet (vRank (succ (succ l))) := trans_vRank oM
  have hκ_in_ss : κ ∈ succ (succ l) :=
    mem_succ.mpr (.inl (mem_succ.mpr (.inl hκl)))
  have hκM : κ ∈ vRank (succ (succ l)) := ord_mem_vRank oM hκ_in_ss
  exact no_elemEmb_definable_from_fixed_param hM e hκM cp haM haFix φ hdef

/-- Every elementary embedding `j : M ≺ N` between transitive sets with `∅ ∈ M` fixes `∅`. -/
theorem elemEmb_app_empty {M N j : V}
    (hN : TransSet N) (e : ElemEmb M N j) (h0M : (∅ : V) ∈ M) :
    app j (∅ : V) = ∅ := by
  let ψ : Formula Unit := Formula.all (Formula.neg (Formula.mem none (some ())))
  have hempty_sat : ψ.sat M (fun _ => (∅ : V)) := by
    intro z _
    exact ZF.empty_ax z
  have h_img := (e.2 ψ (fun _ => (∅ : V)) (fun _ => h0M)).mp hempty_sat
  have hj0N : app j (∅ : V) ∈ N := e.1.app h0M
  apply ext
  intro z
  constructor
  · intro hz
    exact (h_img z (hN _ hj0N z hz) hz).elim
  · intro hz
    exact (ZF.empty_ax z hz).elim

/-- **Pure-`ZF` Parameter-Free Non-Definability at `V_{λ+2}`**:
No elementary embedding `j : V_{λ+2} ≺ V_{λ+2}` with `κ ∈ λ` is definable in
`(V_{λ+2}, ∈)` from `∅` (i.e., without parameters). -/
theorem no_vlambda2_elem_param_free_definable {l j κ : V}
    (ol : Ord l)
    (e : Elementary (vRank (succ (succ l))) j)
    (hκl : κ ∈ l) (cp : CriticalAt j κ)
    (φ : Formula (AddVars 3 Empty))
    (hdef : DefinableGraphIn (vRank (succ (succ l))) (∅ : V) j φ) : False := by
  have oM : Ord (succ (succ l)) := ol.succ.succ
  have hM : TransSet (vRank (succ (succ l))) := trans_vRank oM
  have h0_in_l : (∅ : V) ∈ l := by
    rcases ord_empty.trichotomy ol with h | h | h
    · exact h
    · rw [← h] at hκl; exact (ZF.empty_ax κ hκl).elim
    · exact (ZF.empty_ax l h).elim
  have h0_in_ss : (∅ : V) ∈ succ (succ l) :=
    mem_succ.mpr (.inl (mem_succ.mpr (.inl h0_in_l)))
  have h0M : (∅ : V) ∈ vRank (succ (succ l)) := ord_mem_vRank oM h0_in_ss
  have h0Fix : app j (∅ : V) = ∅ := elemEmb_app_empty hM e h0M
  exact no_vlambda2_elem_definable_from_fixed_param ol e hκl cp h0M h0Fix φ hdef

/-- Every elementary embedding `j : M ≺ M` of a transitive set `M` fixes `pow x`
whenever `x, pow x ∈ M` and `app j x = x`. -/
theorem elemEmb_fix_pow {M j x : V}
    (hM : TransSet M) (e : Elementary M j)
    (hxM : x ∈ M) (hpM : pow x ∈ M) (hxFix : app j x = x) :
    app j (pow x) = pow x := by
  let ψ : Formula (AddVars 2 Empty) :=
    Formula.all ((Formula.mem none (some none)).equiv
      (Formula.all ((Formula.mem none (some none)).imp
        (Formula.mem none (some (some (some none)))))))
  have hψ_sat : ψ.sat M (env2Add x (pow x)) := by
    intro z hzM
    simp only [Formula.sat, Formula.sat_equiv, Formula.sat_imp, extendEnv]
    constructor
    · intro hz w _ hwz
      exact (mem_pow.mp hz) w hwz
    · intro hsub
      apply mem_pow.mpr
      intro w hwz
      exact hsub w (hM _ hzM w hwz) hwz
  have h_img := (e.2 ψ (env2Add x (pow x)) (env2Add_in hxM hpM)).mp hψ_sat
  have hjpM : app j (pow x) ∈ M := e.1.app hpM
  apply ext
  intro z
  rw [mem_pow]
  constructor
  · intro hz
    have hzM : z ∈ M := hM _ hjpM z hz
    have hiff := h_img z hzM
    simp only [Formula.sat, Formula.sat_equiv, Formula.sat_imp, extendEnv] at hiff
    intro w hwz
    have hw : w ∈ app j x := hiff.mp hz w (hM _ hzM w hwz) hwz
    rwa [hxFix] at hw
  · intro hsub
    have hz_pow : z ∈ pow x := mem_pow.mpr hsub
    have hzM : z ∈ M := hM _ hpM z hz_pow
    have hiff := h_img z hzM
    simp only [Formula.sat, Formula.sat_equiv, Formula.sat_imp, extendEnv] at hiff
    apply hiff.mpr
    intro w _ hwz
    change w ∈ app j x
    rw [hxFix]
    exact hsub w hwz

/-- **Pure-`ZF` Lemma**: For any ordinal `λ`, any ordinal `κ ∈ λ`, and any elementary
embedding `j : V_{λ+2} ≺ V_{λ+2}` with `CriticalAt j κ`, `j` fixes every element of
`vRank κ` (proved by transfinite induction in pure `ZF`, zero `AC`, zero `DC`). -/
theorem elemEmb_fixes_vRank_below_crit {l j κ : V}
    (ol : Ord l) (e : Elementary (vRank (succ (succ l))) j)
    (hκl : κ ∈ l) (cp : CriticalAt j κ) :
    ∀ a, a ∈ vRank κ → app j a = a := by
  let M : V := vRank (succ (succ l))
  have oM : Ord (succ (succ l)) := ol.succ.succ
  have hM : TransSet M := trans_vRank oM
  have hκ_sub_l : κ ⊆ l := ol.trans _ hκl
  have hl_sub_ss : l ⊆ succ (succ l) := fun z hz =>
    mem_succ.mpr (.inl (mem_succ.mpr (.inl hz)))
  have hκ_sub_ss : κ ⊆ succ (succ l) := fun z hz => hl_sub_ss z (hκ_sub_l z hz)
  have hstep : ∀ α, α ∈ κ →
      app j (vRank α) = vRank α ∧ ∀ x, x ∈ vRank α → app j x = x := by
    apply Ord.induction cp.1
      (fun α => app j (vRank α) = vRank α ∧ ∀ x, x ∈ vRank α → app j x = x)
      (by definable)
    intro α hα ih
    have oα : Ord α := cp.1.mem hα
    have hαFix : app j α = α := cp.2.2 α hα
    have hvα_in_M : vRank α ∈ M := vRank_mem_mem oM (hκ_sub_ss α hα)
    have hvα_sub_M : vRank α ⊆ M :=
      vRank_sub_sub oα oM (fun z hz => hκ_sub_ss z (cp.1.trans _ hα z hz))
    have hvα_fix : app j (vRank α) = vRank α := by
      by_cases h0 : α = ∅
      · subst h0
        have hv0 : vRank (∅ : V) = ∅ := by
          apply ext; intro z
          constructor
          · intro hz
            obtain ⟨β, hβ, _⟩ := (mem_vRank_iff ord_empty).mp hz
            exact (ZF.empty_ax β hβ).elim
          · intro hz; exact (ZF.empty_ax z hz).elim
        rw [hv0]
        exact elemEmb_app_empty hM e (hv0 ▸ hvα_in_M)
      · by_cases hlim : ∀ β, β ∈ α → succ β ∈ α
        · -- Limit ordinal case: f := { op β (vRank β) | β ∈ α } ∈ vRank (succ α) ⊆ M
          obtain ⟨f, hf⟩ := ZF.replace α (fun β => op β (vRank β)) (by definable)
          have hf_sub : f ⊆ vRank α := by
            intro p hp
            obtain ⟨β, hβα, rfl⟩ := (hf p).mp hp
            have oβ : Ord β := oα.mem hβα
            have h1 : succ β ∈ α := hlim β hβα
            have h2 : succ (succ β) ∈ α := hlim (succ β) h1
            have h3 : succ (succ (succ β)) ∈ α := hlim (succ (succ β)) h2
            have hβ_v : β ∈ vRank (succ β) :=
              ord_mem_vRank oβ.succ (mem_succ.mpr (.inr rfl))
            have hvβ_v : vRank β ∈ vRank (succ β) :=
              vRank_mem_mem oβ.succ (mem_succ.mpr (.inr rfl))
            have hu1 : up β β ∈ vRank (succ (succ β)) := by
              rw [vRank_succ oβ.succ, mem_pow]
              intro w hw
              rcases mem_up.mp hw with rfl | rfl <;> exact hβ_v
            have hu2 : up β (vRank β) ∈ vRank (succ (succ β)) := by
              rw [vRank_succ oβ.succ, mem_pow]
              intro w hw
              rcases mem_up.mp hw with rfl | rfl
              · exact hβ_v
              · exact hvβ_v
            have hop : op β (vRank β) ∈ vRank (succ (succ (succ β))) := by
              rw [vRank_succ oβ.succ.succ, mem_pow]
              intro w hw
              rcases mem_up.mp hw with rfl | rfl
              · exact hu1
              · exact hu2
            exact vRank_sub_mem oα h3 _ hop
          have hf_in_M : f ∈ M := by
            have hf_vsα : f ∈ vRank (succ α) := by
              rw [vRank_succ oα, mem_pow]; exact hf_sub
            exact vRank_sub_sub oα.succ oM
              (fun z hz => by
                rcases mem_succ.mp hz with h | rfl
                · exact hκ_sub_ss z (cp.1.trans _ hα z h)
                · exact hκ_sub_ss z hα) _ hf_vsα
          have hαM : α ∈ M := ord_mem_vRank oM (hκ_sub_ss α hα)
          -- For limit α: z ∈ vRank α ↔ ∃ β ∈ α, ∃ w, op β w ∈ f ∧ z ∈ w
          have hlim_mem : ∀ z, z ∈ vRank α ↔ ∃ β, β ∈ α ∧ z ∈ vRank β := by
            intro z
            constructor
            · intro hzv
              obtain ⟨β, hβα, hsub⟩ := (mem_vRank_iff oα).mp hzv
              exact ⟨succ β, hlim β hβα, by
                rw [vRank_succ (oα.mem hβα), mem_pow]; exact hsub⟩
            · rintro ⟨β, hβα, hzβ⟩
              exact vRank_sub_mem oα hβα z hzβ
          let θ : Formula (AddVars 3 Empty) :=
            Formula.all (
              (Formula.mem none (some none)).equiv
                (Formula.ex (
                  (Formula.mem none (some (some (some (some none))))).and
                  (Formula.ex (
                    (opMemFormula (some (some (some (some none)))) (some none) none).and
                    (Formula.mem (some (some none)) none))))))
          have hθ_sat : θ.sat M (env3Add α f (vRank α)) := by
            intro z hzM
            simp only [Formula.sat, Formula.sat_equiv, Formula.sat_ex', extendEnv]
            constructor
            · intro hzv
              obtain ⟨β, hβα, hzβ⟩ := (hlim_mem z).mp hzv
              have hβM : β ∈ M := hM _ hαM β hβα
              have hwM : vRank β ∈ M := hM _ hvα_in_M (vRank β) (vRank_mem_mem oα hβα)
              have hop_f : op β (vRank β) ∈ f := (hf _).mpr ⟨β, hβα, rfl⟩
              refine ⟨β, hβM, hβα, vRank β, hwM, ?_, hzβ⟩
              exact (opMemFormula_sat hM
                (some (some (some (some none)))) (some none) none
                (extendEnv (extendEnv (extendEnv (env3Add α f (vRank α)) z) β) (vRank β))
                hf_in_M hβM hwM).mpr hop_f
            · rintro ⟨β, hβM, hβα, w, hwM, hop_f, hzw⟩
              have hop_f' : op β w ∈ f :=
                (opMemFormula_sat hM
                  (some (some (some (some none)))) (some none) none
                  (extendEnv (extendEnv (extendEnv (env3Add α f (vRank α)) z) β) w)
                  hf_in_M hβM hwM).mp hop_f
              obtain ⟨β', _, heq⟩ := (hf _).mp hop_f'
              obtain ⟨hβeq, hweq⟩ := op_inj heq
              subst hβeq; subst hweq
              exact (hlim_mem z).mpr ⟨β, hβα, hzw⟩
          let funcF : Formula (AddVars 2 Empty) :=
            Formula.all ((Formula.mem none (some (some none))).imp
              (Formula.all (Formula.all (
                ((opMemFormula (some (some (some none))) (some (some none)) (some none)).and
                 (opMemFormula (some (some (some none))) (some (some none)) none)).imp
                (Formula.eq (some none) none)))))
          have hfunc_sat : funcF.sat M (env2Add α f) := by
            intro β hβM
            simp only [Formula.sat, Formula.sat_imp, extendEnv]
            intro _ w₁ hw₁M w₂ hw₂M ⟨h1, h2⟩
            have h1' : op β w₁ ∈ f :=
              (opMemFormula_sat hM
                (some (some (some none))) (some (some none)) (some none)
                (extendEnv (extendEnv (extendEnv (env2Add α f) β) w₁) w₂)
                hf_in_M hβM hw₁M).mp h1
            have h2' : op β w₂ ∈ f :=
              (opMemFormula_sat hM
                (some (some (some none))) (some (some none)) none
                (extendEnv (extendEnv (extendEnv (env2Add α f) β) w₁) w₂)
                hf_in_M hβM hw₂M).mp h2
            obtain ⟨β₁, _, heq1⟩ := (hf _).mp h1'
            obtain ⟨β₂, _, heq2⟩ := (hf _).mp h2'
            obtain ⟨hb1, hw1eq⟩ := op_inj heq1
            obtain ⟨hb2, hw2eq⟩ := op_inj heq2
            rw [hw1eq, hw2eq, ← hb1, hb2]
          have hθ_img := (e.2 θ (env3Add α f (vRank α)) (env3Add_in hαM hf_in_M hvα_in_M)).mp hθ_sat
          have hfunc_img := (e.2 funcF (env2Add α f) (env2Add_in hαM hf_in_M)).mp hfunc_sat
          have hjfM : app j f ∈ M := e.1.app hf_in_M
          have hjvM : app j (vRank α) ∈ M := e.1.app hvα_in_M
          apply ext
          intro z
          constructor
          · intro hzj
            have hzM : z ∈ M := hM _ hjvM z hzj
            have hiff := hθ_img z hzM
            simp only [Formula.sat, Formula.sat_equiv, Formula.sat_ex', extendEnv] at hiff
            obtain ⟨β, hβM, hβα, w, hwM, hop_jf, hzw⟩ := hiff.mp hzj
            have hβα' : β ∈ α := by
              change β ∈ app j α at hβα
              rwa [hαFix] at hβα
            have hop_jf' : op β w ∈ app j f :=
              (opMemFormula_sat hM
                (some (some (some (some none)))) (some none) none
                (extendEnv (extendEnv (extendEnv (fun i => app j (env3Add α f (vRank α) i)) z) β) w)
                hjfM hβM hwM).mp hop_jf
            have hop_f : op β (vRank β) ∈ f := (hf _).mpr ⟨β, hβα', rfl⟩
            have hop_f_M : op β (vRank β) ∈ M := hM _ hf_in_M _ hop_f
            have hw_vβ_M : vRank β ∈ M := hM _ hvα_in_M _ (vRank_mem_mem oα hβα')
            have hop_jf_v : op β (vRank β) ∈ app j f := by
              have h := (e.fragment hM).preserves hop_f_M hf_in_M |>.mp hop_f
              rw [elemEmb_app_op hM e hop_f_M, cp.2.2 β (cp.1.trans _ hα β hβα'),
                (ih β hβα').1] at h
              exact h
            have hw_eq : w = vRank β := by
              have hfinst := hfunc_img β hβM
              simp only [Formula.sat, Formula.sat_imp, extendEnv] at hfinst
              exact hfinst hβα w hwM (vRank β) hw_vβ_M
                ⟨(opMemFormula_sat hM
                    (some (some (some none))) (some (some none)) (some none)
                    (extendEnv (extendEnv (extendEnv (fun i => app j (env2Add α f i)) β) w) (vRank β))
                    hjfM hβM hwM).mpr hop_jf',
                 (opMemFormula_sat hM
                    (some (some (some none))) (some (some none)) none
                    (extendEnv (extendEnv (extendEnv (fun i => app j (env2Add α f i)) β) w) (vRank β))
                    hjfM hβM hw_vβ_M).mpr hop_jf_v⟩
            rw [hw_eq] at hzw
            exact (hlim_mem z).mpr ⟨β, hβα', hzw⟩
          · intro hzv
            have hzM : z ∈ M := hvα_sub_M z hzv
            have hiff := hθ_img z hzM
            simp only [Formula.sat, Formula.sat_equiv, Formula.sat_ex', extendEnv] at hiff
            apply hiff.mpr
            obtain ⟨β, hβα, hzβ⟩ := (hlim_mem z).mp hzv
            have hβM : β ∈ M := hM _ hαM β hβα
            have hwM : vRank β ∈ M := hM _ hvα_in_M (vRank β) (vRank_mem_mem oα hβα)
            have hop_f : op β (vRank β) ∈ f := (hf _).mpr ⟨β, hβα, rfl⟩
            have hop_f_M : op β (vRank β) ∈ M := hM _ hf_in_M _ hop_f
            have hop_jf_v : op β (vRank β) ∈ app j f := by
              have h := (e.fragment hM).preserves hop_f_M hf_in_M |>.mp hop_f
              rw [elemEmb_app_op hM e hop_f_M, cp.2.2 β (cp.1.trans _ hα β hβα),
                (ih β hβα).1] at h
              exact h
            refine ⟨β, hβM, ?_, vRank β, hwM, ?_, hzβ⟩
            · change β ∈ app j α; rwa [hαFix]
            · exact (opMemFormula_sat hM
                (some (some (some (some none)))) (some none) none
                (extendEnv (extendEnv (extendEnv (fun i => app j (env3Add α f (vRank α) i)) z) β) (vRank β))
                hjfM hβM hwM).mpr hop_jf_v
        · -- Successor ordinal case: α = succ β
          obtain ⟨β, hβα, hsb⟩ : ∃ β, β ∈ α ∧ succ β ∉ α :=
            Classical.byContradiction fun hne =>
              hlim fun β hβα => Classical.byContradiction fun hns => hne ⟨β, hβα, hns⟩
          have oβ : Ord β := oα.mem hβα
          have hα_eq : α = succ β := by
            rcases oα.trichotomy oβ.succ with h | h | h
            · exfalso
              rcases mem_succ.mp h with h' | h'
              · exfalso
                have hself : α ∈ α := oα.mem_trans hβα h'
                have hne : up α α ≠ ∅ := fun h0 => by
                  have hm : α ∈ up α α := mem_up.mpr (.inl rfl)
                  rw [h0] at hm
                  exact ZF.empty_ax α hm
                obtain ⟨y, hy, hreg⟩ := ZF.regular hne
                rcases mem_up.mp hy with rfl | rfl <;> exact hreg y hself (mem_up.mpr (.inl rfl))
              · exfalso
                subst h'
                have hne : up α α ≠ ∅ := fun h0 => by
                  have hm : α ∈ up α α := mem_up.mpr (.inl rfl)
                  rw [h0] at hm
                  exact ZF.empty_ax α hm
                obtain ⟨y, hy, hreg⟩ := ZF.regular hne
                rcases mem_up.mp hy with rfl | rfl <;> exact hreg y hβα (mem_up.mpr (.inl rfl))
            · exact h
            · exact (hsb h).elim
          subst hα_eq
          rw [vRank_succ oβ]
          have hvβ_in_M : vRank β ∈ M := hM _ hvα_in_M _ (by
            rw [vRank_succ oβ, mem_pow]; exact fun z hz => hz)
          have hvβ_fix : app j (vRank β) = vRank β := (ih β hβα).1
          exact elemEmb_fix_pow hM e hvβ_in_M (by rwa [← vRank_succ oβ]) hvβ_fix
    refine ⟨hvα_fix, ?_⟩
    intro x hx
    have hxM : x ∈ M := hvα_sub_M x hx
    obtain ⟨β, hβα, hsub_vβ⟩ := (mem_vRank_iff oα).mp hx
    have hvβ_in_M : vRank β ∈ M := hM _ hvα_in_M _ (vRank_mem_mem oα hβα)
    have hvβ_fix : app j (vRank β) = vRank β := (ih β hβα).1
    apply ext
    intro z
    constructor
    · intro hzj
      have hzM : z ∈ M := hM _ (e.1.app hxM) z hzj
      have hsub_sat : (Formula.all ((Formula.mem none (some none)).imp
          (Formula.mem none (some (some none))))).sat M (env2Add (vRank β) x) := by
        intro w _
        simp only [Formula.sat, Formula.sat_imp, extendEnv]
        exact fun hw => hsub_vβ w hw
      have himg := (e.2 _ (env2Add (vRank β) x) (env2Add_in hvβ_in_M hxM)).mp hsub_sat
      have hz_vβ : z ∈ vRank β := by
        have h := himg z hzM
        simp only [Formula.sat, Formula.sat_imp, extendEnv] at h
        have h' := h hzj
        change z ∈ app j (vRank β) at h'
        rwa [hvβ_fix] at h'
      have hz_fix : app j z = z := (ih β hβα).2 z hz_vβ
      exact (e.fragment hM).preserves hzM hxM |>.mpr (by rwa [hz_fix])
    · intro hzx
      have hzM : z ∈ M := hM _ hxM z hzx
      have hz_fix : app j z = z := (ih β hβα).2 z (hsub_vβ z hzx)
      have h := (e.fragment hM).preserves hzM hxM |>.mp hzx
      rwa [hz_fix] at h
  intro a ha
  obtain ⟨β, hβκ, hsub⟩ := (mem_vRank_iff cp.1).mp ha
  have hβ_ord : Ord β := cp.1.mem hβκ
  have ha_vβ : a ∈ vRank (succ β) := by rw [vRank_succ hβ_ord, mem_pow]; exact hsub
  have ha_fix_β : ∀ z, z ∈ a → app j z = z := fun z hz => (hstep β hβκ).2 z (hsub z hz)
  have hvβ_fix : app j (vRank β) = vRank β := (hstep β hβκ).1
  have hκ_sub_ss : κ ⊆ succ (succ l) := fun z hz => hl_sub_ss z (hκ_sub_l z hz)
  have hvβ_in_M : vRank β ∈ M := vRank_mem_mem oM (hκ_sub_ss β hβκ)
  have haM : a ∈ M := vRank_sub_sub cp.1 oM hκ_sub_ss a ha
  apply ext
  intro z
  constructor
  · intro hzj
    have hzM : z ∈ M := hM _ (e.1.app haM) z hzj
    have hsub_sat : (Formula.all ((Formula.mem none (some none)).imp
        (Formula.mem none (some (some none))))).sat M (env2Add (vRank β) a) := by
      intro w _
      simp only [Formula.sat, Formula.sat_imp, extendEnv]
      exact fun hw => hsub w hw
    have himg := (e.2 _ (env2Add (vRank β) a) (env2Add_in hvβ_in_M haM)).mp hsub_sat
    have hz_vβ : z ∈ vRank β := by
      have h := himg z hzM
      simp only [Formula.sat, Formula.sat_imp, extendEnv] at h
      have h' := h hzj
      change z ∈ app j (vRank β) at h'
      rwa [hvβ_fix] at h'
    have hz_fix : app j z = z := (hstep β hβκ).2 z hz_vβ
    exact (e.fragment hM).preserves hzM haM |>.mpr (by rwa [hz_fix])
  · intro hza
    have hzM : z ∈ M := hM _ haM z hza
    have hz_fix : app j z = z := ha_fix_β z hza
    have h := (e.fragment hM).preserves hzM haM |>.mp hza
    rwa [hz_fix] at h

/-- **Pure-`ZF` Non-Definability from Below the Critical Point at `V_{λ+2}`**:
No elementary embedding `j : V_{λ+2} ≺ V_{λ+2}` with `CriticalAt j κ` (`κ ∈ λ`)
is definable in `(V_{λ+2}, ∈)` from ANY parameter `a ∈ vRank κ`. -/
theorem no_vlambda2_elem_definable_from_below_crit {l j κ a : V}
    (ol : Ord l)
    (e : Elementary (vRank (succ (succ l))) j)
    (hκl : κ ∈ l) (cp : CriticalAt j κ)
    (ha : a ∈ vRank κ)
    (φ : Formula (AddVars 3 Empty))
    (hdef : DefinableGraphIn (vRank (succ (succ l))) a j φ) : False := by
  have oM : Ord (succ (succ l)) := ol.succ.succ
  have hκ_sub_ss : κ ⊆ succ (succ l) := fun z hz =>
    mem_succ.mpr (.inl (mem_succ.mpr (.inl (ol.trans _ hκl z hz))))
  have haM : a ∈ vRank (succ (succ l)) :=
    vRank_sub_sub cp.1 oM hκ_sub_ss a ha
  have haFix : app j a = a := elemEmb_fixes_vRank_below_crit ol e hκl cp a ha
  exact no_vlambda2_elem_definable_from_fixed_param ol e hκl cp haM haFix φ hdef

/-- **Pure-`ZF` Definable Well-Order Rigidity Theorem**:
For ANY transitive set `M`, ANY elementary embedding `j : M ≺ M`, ANY `j`-fixed
strict well-ordering `(A, R)` in `M` (`app j A = A`, `app j R = R`), and ANY
`j`-fixed parameter `a ∈ M` (`app j a = a`), if the set of moved elements
`S := { x ∈ A : app j x ≠ x }` is `M`-definable from `a` by a formula
`φS : Formula (AddVars 2 Empty)`, then `j` fixes every element of `A`! -/
theorem no_elemEmb_fixing_wellorder_with_moved_element {M j a A R : V}
    (hM : TransSet M)
    (e : Elementary M j)
    (haM : a ∈ M) (haFix : app j a = a)
    (hAM : A ∈ M) (hAFix : app j A = A)
    (hRM : R ∈ M) (hRFix : app j R = R)
    (hwo : IsStrictWellOrder A R)
    (φS : Formula (AddVars 2 Empty))
    (hdefS : ∀ x, x ∈ A → (φS.sat M (env2Add a x) ↔ app j x ≠ x)) :
    ∀ x, x ∈ A → app j x = x := by
  obtain ⟨S, hS⟩ := ZF.separate A (fun x => app j x ≠ x) (by definable)
  intro x0 hx0A
  refine Classical.byContradiction fun hx0move => ?_
  have hSne : S ≠ ∅ := by
    intro h0
    have : x0 ∈ S := (hS x0).mpr ⟨hx0A, hx0move⟩
    rw [h0] at this
    exact ZF.empty_ax x0 this
  have hSsub : S ⊆ A := fun z hz => ((hS z).mp hz).1
  obtain ⟨m, hmS, hmin⟩ := hwo.2 S hSsub hSne
  have hmA : m ∈ A := hSsub m hmS
  have hmM : m ∈ M := hM _ hAM m hmA
  have hmmove : app j m ≠ m := ((hS m).mp hmS).2
  let liftφS_m : AddVars 2 Empty → AddVars 4 Empty
    | none => none
    | some none => some (some (some none))
    | some (some e) => nomatch e
  let liftφS_y : AddVars 2 Empty → AddVars 5 Empty
    | none => none
    | some none => some (some (some (some none)))
    | some (some e) => nomatch e
  let isMinR : Formula (AddVars 4 Empty) :=
    ((Formula.mem none (some (some none))).and (φS.map liftφS_m)).and
    (Formula.all (
      ((Formula.mem none (some (some (some none)))).and (φS.map liftφS_y)).imp
      ((Formula.eq none (some none)).or
       (opMemFormula (some (some none)) (some none) none))))
  have hmin_sat : isMinR.sat M (env4Add a A R m) := by
    refine ⟨⟨hmA, ?_⟩, ?_⟩
    · rw [Formula.sat_map]
      have hcomp : env4Add a A R m ∘ liftφS_m = env2Add a m := by
        funext i
        cases i with
        | none => rfl
        | some i =>
          cases i with
          | none => rfl
          | some e => exact nomatch e
      rw [hcomp]
      exact (hdefS m hmA).mpr hmmove
    · intro y hyM
      simp only [Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv]
      intro ⟨hyA, hφy⟩
      rw [Formula.sat_map] at hφy
      have hcomp : extendEnv (env4Add a A R m) y ∘ liftφS_y = env2Add a y := by
        funext i
        cases i with
        | none => rfl
        | some i =>
          cases i with
          | none => rfl
          | some e => exact nomatch e
      rw [hcomp] at hφy
      have hymove : app j y ≠ y := (hdefS y hyA).mp hφy
      have hyS : y ∈ S := (hS y).mpr ⟨hyA, hymove⟩
      rcases hmin y hyS with rfl | hop
      · exact .inl rfl
      · exact .inr ((opMemFormula_sat hM
          (some (some none)) (some none) none
          (extendEnv (env4Add a A R m) y) hRM hmM hyM).mpr hop)
  have hmin_img := (e.2 isMinR (env4Add a A R m) (env4Add_in haM hAM hRM hmM)).mp hmin_sat
  have henv4_img : (fun i => app j (env4Add a A R m i)) = env4Add a A R (app j m) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => exact hRFix
      | some i =>
        cases i with
        | none => exact hAFix
        | some i =>
          cases i with
          | none => exact haFix
          | some e => exact nomatch e
  rw [henv4_img] at hmin_img
  obtain ⟨⟨hjmA, hφjm⟩, hjm_min⟩ := hmin_img
  have hjmM : app j m ∈ M := hM _ hAM _ hjmA
  rw [Formula.sat_map] at hφjm
  have hcomp_jm : env4Add a A R (app j m) ∘ liftφS_m = env2Add a (app j m) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => rfl
      | some e => exact nomatch e
  rw [hcomp_jm] at hφjm
  have hjm_move : app j (app j m) ≠ app j m := (hdefS (app j m) hjmA).mp hφjm
  have hjmS : app j m ∈ S := (hS (app j m)).mpr ⟨hjmA, hjm_move⟩
  rcases hmin (app j m) hjmS with hEq | h_m_lt_jm
  · exact hmmove hEq
  · have hjm_le_m := hjm_min m hmM
    simp only [Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv] at hjm_le_m
    have hjm_le_m' := hjm_le_m ⟨hmA, by
      rw [Formula.sat_map]
      have hcomp_m : extendEnv (env4Add a A R (app j m)) m ∘ liftφS_y = env2Add a m := by
        funext i
        cases i with
        | none => rfl
        | some i =>
          cases i with
          | none => rfl
          | some e => exact nomatch e
      rw [hcomp_m]
      exact (hdefS m hmA).mpr hmmove⟩
    rcases hjm_le_m' with hEq | h_jm_lt_m
    · exact hmmove hEq.symm
    · have h_jm_lt_m' : op (app j m) m ∈ R :=
        (opMemFormula_sat hM
          (some (some none)) (some none) none
          (extendEnv (env4Add a A R (app j m)) m) hRM hjmM hmM).mp h_jm_lt_m
      exact hwo.1 m (app j m) hmA hjmA h_m_lt_jm h_jm_lt_m'

end SuzukiNonDefinability

/-! ## First-Order `ModelsZFAxioms` Lifts -/

/-- General pure-`ZF` Suzuki fixed-parameter non-definability lifted to `ModelsZFAxioms`. -/
theorem ModelsZFAxioms.no_elemEmb_definable_from_fixed_param
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (M j κ a : V) (φ : Formula (AddVars 3 Empty)),
      TransSet M → Elementary M j → κ ∈ M → CriticalAt j κ →
      a ∈ M → app j a = a → DefinableGraphIn M a j φ → False := by
  letI := m.modelsZF.interface
  intro M j κ a φ hM e hκM cp haM haFix hdef
  exact Bk.no_elemEmb_definable_from_fixed_param hM e hκM cp haM haFix φ hdef

/-- `V_{λ+2}` fixed-parameter non-definability lifted to `ModelsZFAxioms`. -/
theorem ModelsZFAxioms.no_vlambda2_elem_definable_from_fixed_param
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (l j κ a : V) (φ : Formula (AddVars 3 Empty)),
      Ord l → Elementary (vRank (succ (succ l))) j → κ ∈ l → CriticalAt j κ →
      a ∈ vRank (succ (succ l)) → app j a = a →
      DefinableGraphIn (vRank (succ (succ l))) a j φ → False := by
  letI := m.modelsZF.interface
  intro l j κ a φ ol e hκl cp haM haFix hdef
  exact Bk.no_vlambda2_elem_definable_from_fixed_param ol e hκl cp haM haFix φ hdef

/-- `V_{λ+2}` parameter-free non-definability lifted to `ModelsZFAxioms`. -/
theorem ModelsZFAxioms.no_vlambda2_elem_param_free_definable
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (l j κ : V) (φ : Formula (AddVars 3 Empty)),
      Ord l → Elementary (vRank (succ (succ l))) j → κ ∈ l → CriticalAt j κ →
      DefinableGraphIn (vRank (succ (succ l))) (∅ : V) j φ → False := by
  letI := m.modelsZF.interface
  intro l j κ φ ol e hκl cp hdef
  exact Bk.no_vlambda2_elem_param_free_definable ol e hκl cp φ hdef

/-- `V_{λ+2}` non-definability from below the critical point lifted to `ModelsZFAxioms`. -/
theorem ModelsZFAxioms.no_vlambda2_elem_definable_from_below_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (l j κ a : V) (φ : Formula (AddVars 3 Empty)),
      Ord l → Elementary (vRank (succ (succ l))) j → κ ∈ l → CriticalAt j κ →
      a ∈ vRank κ → DefinableGraphIn (vRank (succ (succ l))) a j φ → False := by
  letI := m.modelsZF.interface
  intro l j κ a φ ol e hκl cp ha hdef
  exact Bk.no_vlambda2_elem_definable_from_below_crit ol e hκl cp ha φ hdef

/-- Definable well-order rigidity lifted to `ModelsZFAxioms`. -/
theorem ModelsZFAxioms.no_elemEmb_fixing_wellorder_with_moved_element
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (M j a A R : V) (φS : Formula (AddVars 2 Empty)),
      TransSet M → Elementary M j → a ∈ M → app j a = a →
      A ∈ M → app j A = A → R ∈ M → app j R = R →
      IsStrictWellOrder A R →
      (∀ x, x ∈ A → (φS.sat M (env2Add a x) ↔ app j x ≠ x)) →
      ∀ x, x ∈ A → app j x = x := by
  letI := m.modelsZF.interface
  intro M j a A R φS hM e haM haFix hAM hAFix hRM hRFix hwo hdefS
  exact Bk.no_elemEmb_fixing_wellorder_with_moved_element
    hM e haM haFix hAM hAFix hRM hRFix hwo φS hdefS

end
end Bk
