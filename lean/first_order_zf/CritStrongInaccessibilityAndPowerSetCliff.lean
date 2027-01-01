import CofinalityPreservationAndSingularLimitCliff

/-!
# Strong Inaccessibility of `crit(j)` and Power-Set Reflection Cliffs
# at `V_{λ+2} ≺ V_{λ+2}`
# (`Wave 76 Gen-186`, `LW-566`, Track XIV)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `sorry`**) for elementary embeddings
`j : V_{λ+2} ≺ V_{λ+2}` (`Elementary (vRank (succ (succ lam))) j`) with `ClosedRank lam`,
`CriticalAt j κ`, `κ ∈ lam`, and (where used) `app j lam = lam` / `IsCritSup lam j κ`:

1. **Theorem Family 1 — Pure-`ZF` Pointwise Fixation of `pow α` Below `κ`**:
   - `elemEmb_fixes_subset_below_crit`: if `α ∈ κ` and `X ⊆ α` (with `X ∈ V_{λ+2}`),
     then `app j X = X`.
   - `elemEmb_fixes_pow_below_crit`: if `α ∈ κ` and `pow α ∈ V_{λ+2}`,
     then `app j (pow α) = pow α`.

2. **Theorem Family 2 — Pure-`ZF` Strong Inaccessibility of `κ = crit(j)`**:
   - `crit_no_cofinal_map_from_pow_below`: no `f ∈ V_{λ+2}` with `IsFun f (pow α) κ` and `α ∈ κ`
     can be cofinal in `κ` (`∀ β ∈ κ, ∃ X ∈ pow α, β ∈ app f X`).
   - `crit_no_surjection_from_pow_below`: no `f ∈ V_{λ+2}` with `IsFun f (pow α) κ` and `α ∈ κ`
     can be surjective onto `κ` (`∀ β ∈ κ, ∃ X ∈ pow α, app f X = β`).
   - `crit_no_injection_to_pow_below`: no `g ∈ V_{λ+2}` with `IsFun g κ (pow α)` and `α ∈ κ`
     can be injective (`∀ β₁ β₂ ∈ κ, app g β₁ = app g β₂ → β₁ = β₂`).

3. **Theorem Family 3 — Pure-`ZF` `j`-Fixed Map on `pow α` Boundedness Cliff**:
   - `j_fixed_fun_on_pow_below_crit_values_fixed`: if `f ∈ V_{λ+2}`, `app j f = f`,
     `IsFun f (pow α) lam`, and `α ∈ κ`, then `∀ X ∈ pow α, app j (app f X) = app f X`.
   - `j_fixed_fun_on_pow_below_crit_bounded`: under `IsCritSup lam j κ`,
     `∀ X ∈ pow α, app f X ∈ κ`.
   - `no_j_fixed_cofinal_map_from_pow_below_to_lam`: under `IsCritSup lam j κ`, no `j`-fixed
     `f : pow α → lam` (`α ∈ κ`) is cofinal in `lam` (`∀ β ∈ lam, ∃ X ∈ pow α, β ∈ app f X`).

All main theorems are lifted to `Bk.ModelsZFAxioms.*`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section PureZFCritStrongInaccessibilityAndPowerSetCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Helpers -/

private theorem ord_irrefl_ps {x : V} (_ : Ord x) : x ∉ x := by
  intro hx
  have hne : up x x ≠ ∅ := fun h0 => by
    have : x ∈ up x x := mem_up.mpr (.inl rfl)
    rw [h0] at this
    exact ZF.empty_ax x this
  obtain ⟨y, hy, hm⟩ := foundation hne
  rcases mem_up.mp hy with rfl | rfl <;> exact hm y hx (mem_up.mpr (.inl rfl))

private theorem lam_in_vlambda2_ps {lam : V} (cL : ClosedRank lam) :
    lam ∈ vRank (succ (succ lam)) :=
  ord_mem_vRank cL.ord.succ.succ (mem_succ.mpr (.inl (self_mem_succ lam)))

private theorem elem_ord_lt_app_of_ne_ps {M j α : V}
    (hM : TransSet M) (e : Elementary M j) (hαM : α ∈ M) (hα : Ord α)
    (hne : app j α ≠ α) : α ∈ app j α := by
  have hsub : α ⊆ app j α := elemEmb_ord_subset_image hM e hαM hα
  have hjα : Ord (app j α) := elemEmb_app_ord hM e hαM hα
  rcases hα.trichotomy hjα with hlt | heq | hgt
  · exact hlt
  · exact (hne heq.symm).elim
  · exact (ord_irrefl_ps hjα (hsub (app j α) hgt)).elim

private def env3Ps (a b c : V) : AddVars 3 Empty → V
  | none => c
  | some none => b
  | some (some none) => a
  | some (some (some e)) => nomatch e

private theorem env3Ps_in {M a b c : V}
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) :
    ∀ i, env3Ps a b c i ∈ M
  | none => hc
  | some none => hb
  | some (some none) => ha
  | some (some (some e)) => nomatch e

private theorem sat_ex_iff_ps {M : V} {α : Type} (φ : Formula (Option α)) (v : α → V) :
    (Formula.ex φ).sat M v ↔ ∃ x, x ∈ M ∧ φ.sat M (extendEnv v x) := by
  unfold Formula.ex
  simp only [Formula.sat, Classical.not_forall, Classical.not_not]
  constructor
  · rintro ⟨x, hx, hφ⟩; exact ⟨x, hx, hφ⟩
  · rintro ⟨x, hx, hφ⟩; exact ⟨x, hx, hφ⟩

private theorem mem_of_op_mem_trans_ps {M g x y : V} (hM : TransSet M)
    (hgM : g ∈ M) (hop : op x y ∈ g) : y ∈ M := by
  have hopM : op x y ∈ M := hM _ hgM _ hop
  have hupM : up x y ∈ M := hM _ hopM _ (mem_up.mpr (.inr rfl))
  exact hM _ hupM _ (mem_up.mpr (.inr rfl))

/-- First-order formula expressing `X ⊆ α`: `∀ y, y ∈ X → y ∈ α`. -/
private def subsetFormulaPs : Formula (AddVars 2 Empty) :=
  Formula.all ((Formula.mem none (some (some none))).imp (Formula.mem none (some none)))

private theorem subsetFormulaPs_sat {M X α : V} (hM : TransSet M)
    (hXM : X ∈ M) :
    subsetFormulaPs.sat M (env2Add X α) ↔ X ⊆ α := by
  simp only [subsetFormulaPs, Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · intro h y hyX
    exact h y (hM _ hXM y hyX) hyX
  · intro h y _ hyX
    exact h y hyX

/-- First-order formula expressing `P = pow α` (over transitive `M` containing `P` and `α`):
`∀ X, (X ∈ P → X ⊆ α) ∧ (X ⊆ α → X ∈ P)`. -/
private def isPowOfFormulaPs : Formula (AddVars 2 Empty) :=
  let subF : Formula (Option (AddVars 2 Empty)) :=
    Formula.all ((Formula.mem none (some none)).imp (Formula.mem none (some (some none))))
  let memP : Formula (Option (AddVars 2 Empty)) := Formula.mem none (some (some none))
  Formula.all ((memP.imp subF).and (subF.imp memP))

private theorem isPowOfFormulaPs_sat {M P α : V} (hM : TransSet M) :
    isPowOfFormulaPs.sat M (env2Add P α) ↔
      ∀ X, X ∈ M → (X ∈ P ↔ X ⊆ α) := by
  simp only [isPowOfFormulaPs, Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · intro h X hXM
    obtain ⟨h1, h2⟩ := h X hXM
    constructor
    · intro hXP y hyX
      exact h1 hXP y (hM _ hXM y hyX) hyX
    · intro hsub
      exact h2 (fun y _ hyX => hsub y hyX)
  · intro h X hXM
    obtain ⟨h1, h2⟩ := h X hXM
    constructor
    · intro hXP y _ hyX
      exact h1 hXP y hyX
    · intro hsub
      exact h2 (fun y hyX => hsub y (hM _ hXM y hyX) hyX)

/-- First-order formula expressing single-valuedness of `f` on domain `a`:
`∀ x ∈ a, ∀ y₁ y₂, op x y₁ ∈ f → op x y₂ ∈ f → y₁ = y₂`. -/
private def singleValuedOnFormulaPs : Formula (AddVars 2 Empty) :=
  Formula.all ((Formula.mem none (some none)).imp
    (Formula.all (Formula.all
      ((opMemFormula (some (some (some (some none)))) (some (some none)) (some none)).imp
        ((opMemFormula (some (some (some (some none)))) (some (some none)) none).imp
          (Formula.eq (some none) none))))))

private theorem singleValuedOnFormulaPs_sat {M f a : V} (hM : TransSet M)
    (hfM : f ∈ M) (haM : a ∈ M) :
    singleValuedOnFormulaPs.sat M (env2Add f a) ↔
      ∀ x, x ∈ a → ∀ y₁ y₂, y₁ ∈ M → y₂ ∈ M →
        op x y₁ ∈ f → op x y₂ ∈ f → y₁ = y₂ := by
  simp only [singleValuedOnFormulaPs, Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · intro h x hxa y₁ y₂ hy₁M hy₂M hop₁ hop₂
    have hxM : x ∈ M := hM _ haM x hxa
    have h1 := (opMemFormula_sat hM
      (some (some (some (some none)))) (some (some none)) (some none)
      (extendEnv (extendEnv (extendEnv (env2Add f a) x) y₁) y₂)
      hfM hxM hy₁M).mpr hop₁
    have h2 := (opMemFormula_sat hM
      (some (some (some (some none)))) (some (some none)) none
      (extendEnv (extendEnv (extendEnv (env2Add f a) x) y₁) y₂)
      hfM hxM hy₂M).mpr hop₂
    exact h x hxM hxa y₁ hy₁M y₂ hy₂M h1 h2
  · intro h x hxM hxa y₁ hy₁M y₂ hy₂M h1 h2
    have hop₁ := (opMemFormula_sat hM
      (some (some (some (some none)))) (some (some none)) (some none)
      (extendEnv (extendEnv (extendEnv (env2Add f a) x) y₁) y₂)
      hfM hxM hy₁M).mp h1
    have hop₂ := (opMemFormula_sat hM
      (some (some (some (some none)))) (some (some none)) none
      (extendEnv (extendEnv (extendEnv (env2Add f a) x) y₁) y₂)
      hfM hxM hy₂M).mp h2
    exact h x hxa y₁ y₂ hy₁M hy₂M hop₁ hop₂

private theorem elemEmb_app_op_and_unique_ps {M j f a b x : V}
    (hM : TransSet M) (ej : Elementary M j)
    (hfM : f ∈ M) (haM : a ∈ M) (hfun : IsFun f a b) (hxa : x ∈ a) :
    op (app j x) (app j (app f x)) ∈ app j f ∧
      ∀ z, op (app j x) z ∈ app j f → z = app j (app f x) := by
  have hop : op x (app f x) ∈ f := hfun.op_mem.mpr ⟨hxa, rfl⟩
  have hopM : op x (app f x) ∈ M := hM _ hfM _ hop
  have himg : op (app j x) (app j (app f x)) ∈ app j f := by
    have h := ((ej.fragment hM).preserves hopM hfM).mp hop
    rwa [elemEmb_app_op hM ej hopM] at h
  have hsv : singleValuedOnFormulaPs.sat M (env2Add f a) := by
    rw [singleValuedOnFormulaPs_sat hM hfM haM]
    intro u _ y₁ y₂ _ _ h1 h2
    exact (hfun.op_mem.mp h1).2.trans (hfun.op_mem.mp h2).2.symm
  have hsv_img := (ej.2 singleValuedOnFormulaPs (env2Add f a) (env2Add_in hfM haM)).mp hsv
  have henv : (fun i => app j (env2Add f a i)) = env2Add (app j f) (app j a) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => rfl
      | some e => exact nomatch e
  rw [henv] at hsv_img
  have hsv' := (singleValuedOnFormulaPs_sat hM (ej.1.app hfM) (ej.1.app haM)).mp hsv_img
  have hjx_mem : app j x ∈ app j a :=
    ((ej.fragment hM).preserves (hM _ haM x hxa) haM).mp hxa
  refine ⟨himg, fun z hz => ?_⟩
  have hzM : z ∈ M := mem_of_op_mem_trans_ps hM (ej.1.app hfM) hz
  have hvalM : app j (app f x) ∈ M := mem_of_op_mem_trans_ps hM (ej.1.app hfM) himg
  exact hsv' (app j x) hjx_mem z (app j (app f x)) hzM hvalM hz himg

/-- First-order formula expressing that `f` is cofinal from `a` into `κ`:
`∀ β ∈ κ, ∃ x ∈ a, ∃ y, op x y ∈ f ∧ β ∈ y`. -/
private def cofinalOnFormulaPs : Formula (AddVars 3 Empty) :=
  Formula.all ((Formula.mem none (some none)).imp
    (Formula.ex ((Formula.mem none (some (some (some none)))).and
      (Formula.ex ((opMemFormula (some (some (some (some (some none))))) (some none) none).and
        (Formula.mem (some (some none)) none))))))

private theorem cofinalOnFormulaPs_sat {M f a κ : V} (hM : TransSet M)
    (hfM : f ∈ M) (haM : a ∈ M) (hκM : κ ∈ M) :
    cofinalOnFormulaPs.sat M (env3Ps f a κ) ↔
      ∀ β, β ∈ κ → ∃ x, x ∈ a ∧ ∃ y, op x y ∈ f ∧ β ∈ y := by
  simp only [cofinalOnFormulaPs, Formula.sat, Formula.sat_imp, sat_ex_iff_ps, extendEnv]
  constructor
  · intro h β hβκ
    have hβM : β ∈ M := hM _ hκM β hβκ
    obtain ⟨x, hxM, hxa, y, hyM, hop_sat, hβy⟩ := h β hβM hβκ
    have hop := (opMemFormula_sat hM
      (some (some (some (some (some none))))) (some none) none
      (extendEnv (extendEnv (extendEnv (env3Ps f a κ) β) x) y)
      hfM hxM hyM).mp hop_sat
    exact ⟨x, hxa, y, hop, hβy⟩
  · intro h β hβM hβκ
    obtain ⟨x, hxa, y, hop, hβy⟩ := h β hβκ
    have hxM : x ∈ M := hM _ haM x hxa
    have hyM : y ∈ M := mem_of_op_mem_trans_ps hM hfM hop
    have hop_sat := (opMemFormula_sat hM
      (some (some (some (some (some none))))) (some none) none
      (extendEnv (extendEnv (extendEnv (env3Ps f a κ) β) x) y)
      hfM hxM hyM).mpr hop
    exact ⟨x, hxM, hxa, y, hyM, hop_sat, hβy⟩

/-- First-order formula expressing that `f` is surjective from `a` onto `κ`:
`∀ β ∈ κ, ∃ x ∈ a, op x β ∈ f`. -/
private def surjOnFormulaPs : Formula (AddVars 3 Empty) :=
  Formula.all ((Formula.mem none (some none)).imp
    (Formula.ex ((Formula.mem none (some (some (some none)))).and
      (opMemFormula (some (some (some (some none)))) none (some none)))))

private theorem surjOnFormulaPs_sat {M f a κ : V} (hM : TransSet M)
    (hfM : f ∈ M) (haM : a ∈ M) (hκM : κ ∈ M) :
    surjOnFormulaPs.sat M (env3Ps f a κ) ↔
      ∀ β, β ∈ κ → ∃ x, x ∈ a ∧ op x β ∈ f := by
  simp only [surjOnFormulaPs, Formula.sat, Formula.sat_imp, sat_ex_iff_ps, extendEnv]
  constructor
  · intro h β hβκ
    have hβM : β ∈ M := hM _ hκM β hβκ
    obtain ⟨x, hxM, hxa, hop_sat⟩ := h β hβM hβκ
    have hop := (opMemFormula_sat hM
      (some (some (some (some none)))) none (some none)
      (extendEnv (extendEnv (env3Ps f a κ) β) x)
      hfM hxM hβM).mp hop_sat
    exact ⟨x, hxa, hop⟩
  · intro h β hβM hβκ
    obtain ⟨x, hxa, hop⟩ := h β hβκ
    have hxM : x ∈ M := hM _ haM x hxa
    have hop_sat := (opMemFormula_sat hM
      (some (some (some (some none)))) none (some none)
      (extendEnv (extendEnv (env3Ps f a κ) β) x)
      hfM hxM hβM).mpr hop
    exact ⟨x, hxM, hxa, hop_sat⟩

/-! ## Section 1: Theorem Family 1 — Pointwise Fixation of `pow α` Below `κ` -/

/-- **Theorem 1.1 (`elemEmb_fixes_subset_below_crit`)**:
If `α ∈ κ = crit(j)` and `X ⊆ α` with `X ∈ V_{λ+2}`, then `app j X = X`. -/
theorem elemEmb_fixes_subset_below_crit {lam j κ α X : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hα_lt : α ∈ κ)
    (hXM : X ∈ vRank (succ (succ lam)))
    (hX_sub : X ⊆ α) :
    app j X = X := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hκM : κ ∈ vRank (succ (succ lam)) := hM _ (lam_in_vlambda2_ps cL) κ hκ_lam
  have hαM : α ∈ vRank (succ (succ lam)) := hM _ hκM α hα_lt
  have hfix_α : app j α = α := cκ.2.2 α hα_lt
  have hsat : subsetFormulaPs.sat (vRank (succ (succ lam))) (env2Add X α) :=
    (subsetFormulaPs_sat hM hXM).mpr hX_sub
  have himg := (ej.2 subsetFormulaPs (env2Add X α) (env2Add_in hXM hαM)).mp hsat
  have henv : (fun i => app j (env2Add X α i)) = env2Add (app j X) α := by
    funext i
    cases i with
    | none => exact hfix_α
    | some i =>
      cases i with
      | none => rfl
      | some e => exact nomatch e
  rw [henv] at himg
  have hjX_sub : app j X ⊆ α := (subsetFormulaPs_sat hM (ej.1.app hXM)).mp himg
  apply ext; intro y
  constructor
  · intro hy
    have hyα : y ∈ α := hjX_sub y hy
    have hyκ : y ∈ κ := cκ.1.1 α hα_lt y hyα
    have hyM : y ∈ vRank (succ (succ lam)) := hM _ hαM y hyα
    have hfix_y : app j y = y := cκ.2.2 y hyκ
    have h := (ej.fragment hM).preserves hyM hXM
    rw [hfix_y] at h
    exact h.mpr hy
  · intro hy
    have hyα : y ∈ α := hX_sub y hy
    have hyκ : y ∈ κ := cκ.1.1 α hα_lt y hyα
    have hyM : y ∈ vRank (succ (succ lam)) := hM _ hαM y hyα
    have hfix_y : app j y = y := cκ.2.2 y hyκ
    have h := (ej.fragment hM).preserves hyM hXM
    rw [hfix_y] at h
    exact h.mp hy

/-- **Theorem 1.2 (`elemEmb_fixes_pow_below_crit`)**:
If `α ∈ κ = crit(j)` and `pow α ∈ V_{λ+2}`, then `app j (pow α) = pow α`. -/
theorem elemEmb_fixes_pow_below_crit {lam j κ α : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hα_lt : α ∈ κ)
    (hPM : pow α ∈ vRank (succ (succ lam))) :
    app j (pow α) = pow α := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hκM : κ ∈ vRank (succ (succ lam)) := hM _ (lam_in_vlambda2_ps cL) κ hκ_lam
  have hαM : α ∈ vRank (succ (succ lam)) := hM _ hκM α hα_lt
  have hfix_α : app j α = α := cκ.2.2 α hα_lt
  have hsat : isPowOfFormulaPs.sat (vRank (succ (succ lam))) (env2Add (pow α) α) := by
    rw [isPowOfFormulaPs_sat hM]
    intro X _
    exact mem_pow
  have himg := (ej.2 isPowOfFormulaPs (env2Add (pow α) α) (env2Add_in hPM hαM)).mp hsat
  have henv : (fun i => app j (env2Add (pow α) α i)) = env2Add (app j (pow α)) α := by
    funext i
    cases i with
    | none => exact hfix_α
    | some i =>
      cases i with
      | none => rfl
      | some e => exact nomatch e
  rw [henv] at himg
  have hPowImg := (isPowOfFormulaPs_sat hM).mp himg
  apply ext; intro X
  constructor
  · intro hX
    have hXM : X ∈ vRank (succ (succ lam)) := hM _ (ej.1.app hPM) X hX
    exact mem_pow.mpr ((hPowImg X hXM).mp hX)
  · intro hX
    have hXM : X ∈ vRank (succ (succ lam)) := hM _ hPM X hX
    exact (hPowImg X hXM).mpr (mem_pow.mp hX)

/-! ## Section 2: Theorem Family 2 — Strong Inaccessibility of `κ = crit(j)` -/

/-- **Theorem 2.1 (`crit_no_cofinal_map_from_pow_below`)**:
Pure-`ZF` strong regularity of `κ = crit(j)` inside `V_{λ+2}`:
no `f ∈ V_{λ+2}` with `IsFun f (pow α) κ` and `α ∈ κ` can be cofinal in `κ`. -/
theorem crit_no_cofinal_map_from_pow_below {lam j κ α f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hα_lt : α ∈ κ)
    (hPM : pow α ∈ vRank (succ (succ lam)))
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfun : IsFun f (pow α) κ)
    (hcof : ∀ β, β ∈ κ → ∃ X, X ∈ pow α ∧ β ∈ app f X) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hκM : κ ∈ vRank (succ (succ lam)) := hM _ (lam_in_vlambda2_ps cL) κ hκ_lam
  have hfix_P : app j (pow α) = pow α := elemEmb_fixes_pow_below_crit cL ej cκ hκ_lam hα_lt hPM
  have hκ_lt_jκ : κ ∈ app j κ := elem_ord_lt_app_of_ne_ps hM ej hκM cκ.1 cκ.2.1
  have hsat : cofinalOnFormulaPs.sat (vRank (succ (succ lam))) (env3Ps f (pow α) κ) := by
    rw [cofinalOnFormulaPs_sat hM hfM hPM hκM]
    intro β hβκ
    obtain ⟨X, hXP, hβf⟩ := hcof β hβκ
    exact ⟨X, hXP, app f X, hfun.op_mem.mpr ⟨hXP, rfl⟩, hβf⟩
  have himg := (ej.2 cofinalOnFormulaPs (env3Ps f (pow α) κ) (env3Ps_in hfM hPM hκM)).mp hsat
  have henv : (fun i => app j (env3Ps f (pow α) κ i)) = env3Ps (app j f) (pow α) (app j κ) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => exact hfix_P
      | some i =>
        cases i with
        | none => rfl
        | some e => exact nomatch e
  rw [henv] at himg
  have hcof' := (cofinalOnFormulaPs_sat hM (ej.1.app hfM) hPM (ej.1.app hκM)).mp himg
  obtain ⟨X, hXP, y, hop_y, hκ_in_y⟩ := hcof' κ hκ_lt_jκ
  have hXM : X ∈ vRank (succ (succ lam)) := hM _ hPM X hXP
  have hfix_X : app j X = X := elemEmb_fixes_subset_below_crit cL ej cκ hκ_lam hα_lt hXM (mem_pow.mp hXP)
  have hfX_lt_κ : app f X ∈ κ := hfun.app hXP
  have hfix_fX : app j (app f X) = app f X := cκ.2.2 (app f X) hfX_lt_κ
  have ⟨_, huniq⟩ := elemEmb_app_op_and_unique_ps hM ej hfM hPM hfun hXP
  rw [hfix_X, hfix_fX] at huniq
  have hy_eq : y = app f X := huniq y hop_y
  rw [hy_eq] at hκ_in_y
  exact ord_irrefl_ps cκ.1 (cκ.1.1 (app f X) hfX_lt_κ κ hκ_in_y)

/-- **Theorem 2.2 (`crit_no_surjection_from_pow_below`)**:
Pure-`ZF` strong-limit cardinality barrier for `κ = crit(j)` inside `V_{λ+2}`:
no `f ∈ V_{λ+2}` with `IsFun f (pow α) κ` and `α ∈ κ` can be surjective onto `κ`. -/
theorem crit_no_surjection_from_pow_below {lam j κ α f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hα_lt : α ∈ κ)
    (hPM : pow α ∈ vRank (succ (succ lam)))
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfun : IsFun f (pow α) κ)
    (hsurj : ∀ β, β ∈ κ → ∃ X, X ∈ pow α ∧ app f X = β) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hκM : κ ∈ vRank (succ (succ lam)) := hM _ (lam_in_vlambda2_ps cL) κ hκ_lam
  have hfix_P : app j (pow α) = pow α := elemEmb_fixes_pow_below_crit cL ej cκ hκ_lam hα_lt hPM
  have hκ_lt_jκ : κ ∈ app j κ := elem_ord_lt_app_of_ne_ps hM ej hκM cκ.1 cκ.2.1
  have hsat : surjOnFormulaPs.sat (vRank (succ (succ lam))) (env3Ps f (pow α) κ) := by
    rw [surjOnFormulaPs_sat hM hfM hPM hκM]
    intro β hβκ
    obtain ⟨X, hXP, heq⟩ := hsurj β hβκ
    exact ⟨X, hXP, hfun.op_mem.mpr ⟨hXP, heq.symm⟩⟩
  have himg := (ej.2 surjOnFormulaPs (env3Ps f (pow α) κ) (env3Ps_in hfM hPM hκM)).mp hsat
  have henv : (fun i => app j (env3Ps f (pow α) κ i)) = env3Ps (app j f) (pow α) (app j κ) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => exact hfix_P
      | some i =>
        cases i with
        | none => rfl
        | some e => exact nomatch e
  rw [henv] at himg
  have hsurj' := (surjOnFormulaPs_sat hM (ej.1.app hfM) hPM (ej.1.app hκM)).mp himg
  obtain ⟨X, hXP, hop_κ⟩ := hsurj' κ hκ_lt_jκ
  have hXM : X ∈ vRank (succ (succ lam)) := hM _ hPM X hXP
  have hfix_X : app j X = X := elemEmb_fixes_subset_below_crit cL ej cκ hκ_lam hα_lt hXM (mem_pow.mp hXP)
  have hfX_lt_κ : app f X ∈ κ := hfun.app hXP
  have hfix_fX : app j (app f X) = app f X := cκ.2.2 (app f X) hfX_lt_κ
  have ⟨_, huniq⟩ := elemEmb_app_op_and_unique_ps hM ej hfM hPM hfun hXP
  rw [hfix_X, hfix_fX] at huniq
  have hκ_eq : κ = app f X := huniq κ hop_κ
  exact ord_irrefl_ps cκ.1 (hκ_eq ▸ hfX_lt_κ)

/-- **Theorem 2.3 (`crit_no_injection_to_pow_below`)**:
Pure-`ZF` strong-limit injection barrier for `κ = crit(j)` inside `V_{λ+2}`:
no `g ∈ V_{λ+2}` with `IsFun g κ (pow α)` and `α ∈ κ` can be injective.
Proved in pure `ZF` (zero `AC`) by constructing the inverse function `f : pow α → κ`
(sending `X ∈ range g` to its unique preimage and `X ∉ range g` to `∅ ∈ κ`) inside `V_λ ⊆ V_{λ+2}`
and applying `crit_no_surjection_from_pow_below`. -/
theorem crit_no_injection_to_pow_below {lam j κ α g : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hα_lt : α ∈ κ)
    (hPM : pow α ∈ vRank (succ (succ lam)))
    (_hgM : g ∈ vRank (succ (succ lam)))
    (hfun : IsFun g κ (pow α))
    (hinj : ∀ β₁ β₂, β₁ ∈ κ → β₂ ∈ κ → app g β₁ = app g β₂ → β₁ = β₂) :
    False := by
  -- Empty set belongs to κ since α ∈ κ and Ord κ.
  have h0_mem_κ : (∅ : V) ∈ κ := by
    have hoα : Ord α := cκ.1.mem hα_lt
    rcases (ord_empty (V := V)).trichotomy hoα with hlt | heq | hgt
    · exact cκ.1.1 α hα_lt ∅ hlt
    · exact heq ▸ hα_lt
    · exact (ZF.empty_ax α hgt).elim
  -- Build the pure-ZF inverse function `f : pow α → κ` via `graph`.
  let invVal : V → V := fun X =>
    desc (fun β => (β ∈ κ ∧ op β X ∈ g) ∨ (β = ∅ ∧ ∀ γ, γ ∈ κ → op γ X ∉ g))
  have hD_inv : D₂ (fun X β => (β ∈ κ ∧ op β X ∈ g) ∨ (β = ∅ ∧ ∀ γ, γ ∈ κ → op γ X ∉ g)) := by
    definable
  have hT_inv : T₁ invVal := fun {_ _} dx => desc_df (hD_inv dx.old .last)
  have huniq_inv : ∀ X, ∃ β,
      ((β ∈ κ ∧ op β X ∈ g) ∨ (β = ∅ ∧ ∀ γ, γ ∈ κ → op γ X ∉ g)) ∧
      ∀ β', ((β' ∈ κ ∧ op β' X ∈ g) ∨ (β' = ∅ ∧ ∀ γ, γ ∈ κ → op γ X ∉ g)) → β' = β := by
    intro X
    by_cases h : ∃ β, β ∈ κ ∧ op β X ∈ g
    · obtain ⟨β, hβκ, hop⟩ := h
      refine ⟨β, .inl ⟨hβκ, hop⟩, ?_⟩
      rintro β' (⟨hβ'κ, hop'⟩ | ⟨_, hno⟩)
      · have e1 : app g β = X := (hfun.op_mem.mp hop).2.symm
        have e2 : app g β' = X := (hfun.op_mem.mp hop').2.symm
        exact hinj β' β hβ'κ hβκ (e2.trans e1.symm)
      · exact (hno β hβκ hop).elim
    · refine ⟨∅, .inr ⟨rfl, fun γ hγκ hop => h ⟨γ, hγκ, hop⟩⟩, ?_⟩
      rintro β' (⟨hβ'κ, hop'⟩ | ⟨heq, _⟩)
      · exact (h ⟨β', hβ'κ, hop'⟩).elim
      · exact heq
  have hinv_spec : ∀ X,
      (invVal X ∈ κ ∧ op (invVal X) X ∈ g) ∨ (invVal X = ∅ ∧ ∀ γ, γ ∈ κ → op γ X ∉ g) := by
    intro X
    obtain ⟨β, hβ, hu⟩ := huniq_inv X
    have heq : invVal X = β := desc_eq hβ hu
    rw [heq]; exact hβ
  have hinv_mem_κ : ∀ X, X ∈ pow α → invVal X ∈ κ := by
    intro X _
    rcases hinv_spec X with ⟨hκ', _⟩ | ⟨heq, _⟩
    · exact hκ'
    · rw [heq]; exact h0_mem_κ
  let f : V := graph (pow α) invVal
  have hfun_f : IsFun f (pow α) κ := isFun_graph hT_inv hinv_mem_κ
  -- Show `f ∈ V_λ ⊆ V_{λ+2}` using `ClosedRank lam` closure.
  have hcl := vRank_limit_closed cL.ord cL.omega_mem cL.limit
  have hκ_Vlam : κ ∈ vRank lam := ord_mem_vRank cL.ord hκ_lam
  have hα_Vlam : α ∈ vRank lam := trans_vRank cL.ord _ hκ_Vlam α hα_lt
  have hP_Vlam : pow α ∈ vRank lam := hcl.2.2.2.1 hα_Vlam
  have hf_sub : f ⊆ pow (pow (un (up (pow α) κ))) := by
    intro z hz
    obtain ⟨X, hXP, rfl⟩ := (mem_graph hT_inv).mp hz
    have hβκ : invVal X ∈ κ := hinv_mem_κ X hXP
    have hXU : X ∈ un (up (pow α) κ) := mem_un.mpr ⟨pow α, mem_up.mpr (.inl rfl), hXP⟩
    have hβU : invVal X ∈ un (up (pow α) κ) := mem_un.mpr ⟨κ, mem_up.mpr (.inr rfl), hβκ⟩
    exact op_mem_pow hXU hβU
  have hU_Vlam : un (up (pow α) κ) ∈ vRank lam := hcl.2.2.1 (hcl.2.1 hP_Vlam hκ_Vlam)
  have hf_Vlam : f ∈ vRank lam :=
    trans_vRank cL.ord _ (hcl.2.2.2.1 (hcl.2.2.2.1 (hcl.2.2.2.1 hU_Vlam))) f (mem_pow.mpr hf_sub)
  have hfM : f ∈ vRank (succ (succ lam)) :=
    vRank_mono_sub cL.ord cL.ord.succ.succ
      (cL.ord.succ.succ.mem_subset (mem_succ.mpr (.inl (self_mem_succ lam)))) f hf_Vlam
  -- Show `f` is surjective onto `κ`.
  have hsurj_f : ∀ β, β ∈ κ → ∃ X, X ∈ pow α ∧ app f X = β := by
    intro β hβκ
    refine ⟨app g β, hfun.app hβκ, ?_⟩
    have hhop : op β (app g β) ∈ g := hfun.op_mem.mpr ⟨hβκ, rfl⟩
    have hval_eq : invVal (app g β) = β := by
      rcases hinv_spec (app g β) with ⟨hκ', hop'⟩ | ⟨_, hno⟩
      · have e1 : app g (invVal (app g β)) = app g β := (hfun.op_mem.mp hop').2.symm
        exact hinj _ β hκ' hβκ e1
      · exact (hno β hβκ hhop).elim
    have hfg : app f (app g β) = invVal (app g β) := by
      have hop_f : op (app g β) (invVal (app g β)) ∈ f :=
        (op_mem_graph hT_inv).mpr ⟨hfun.app hβκ, rfl⟩
      exact (hfun_f.op_mem.mp hop_f).2.symm
    rw [hfg, hval_eq]
  exact crit_no_surjection_from_pow_below cL ej cκ hκ_lam hα_lt hPM hfM hfun_f hsurj_f

/-! ## Section 3: Theorem Family 3 — `j`-Fixed Map on `pow α` Boundedness Cliff -/

/-- **Theorem 3.1 (`j_fixed_fun_on_pow_below_crit_values_fixed`)**:
If `f ∈ V_{λ+2}` is `j`-fixed (`app j f = f`) with `IsFun f (pow α) lam` and `α ∈ κ`,
then every value `app f X` (`X ∈ pow α`) is fixed by `j`. -/
theorem j_fixed_fun_on_pow_below_crit_values_fixed {lam j κ α f X : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hPM : pow α ∈ vRank (succ (succ lam)))
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f (pow α) lam)
    (hα_lt : α ∈ κ)
    (hXP : X ∈ pow α) :
    app j (app f X) = app f X := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have ⟨_, hcomm⟩ := j_fixed_fun_commutes_with_j cL ej hfM hfFix hfun hXP
  have hXM : X ∈ vRank (succ (succ lam)) := hM _ hPM X hXP
  have hfix_X : app j X = X :=
    elemEmb_fixes_subset_below_crit cL ej cκ hκ_lam hα_lt hXM (mem_pow.mp hXP)
  rw [hfix_X] at hcomm
  exact hcomm

/-- **Theorem 3.2 (`j_fixed_fun_on_pow_below_crit_bounded`)**:
Under `IsCritSup lam j κ`, any `j`-fixed `f ∈ V_{λ+2}` with `IsFun f (pow α) lam`
and `α ∈ κ` takes all its values strictly below `κ`: `∀ X ∈ pow α, app f X ∈ κ`. -/
theorem j_fixed_fun_on_pow_below_crit_bounded {lam j κ α f X : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hPM : pow α ∈ vRank (succ (succ lam)))
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f (pow α) lam)
    (hα_lt : α ∈ κ)
    (hXP : X ∈ pow α) :
    app f X ∈ κ := by
  have hfX_lam : app f X ∈ lam := hfun.app hXP
  have hfX_ord : Ord (app f X) := cL.ord.mem hfX_lam
  have hfix_val : app j (app f X) = app f X :=
    j_fixed_fun_on_pow_below_crit_values_fixed cL ej cκ hκ_lam hPM hfM hfFix hfun hα_lt hXP
  rcases hfX_ord.trichotomy cκ.1 with hlt | heq | hgt
  · exact hlt
  · have hmove : app f X ∈ app j (app f X) :=
      elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup hfX_lam
        (fun z hz => by rw [heq]; exact hz)
    rw [hfix_val] at hmove
    exact (ord_irrefl_ps hfX_ord hmove).elim
  · have hmove : app f X ∈ app j (app f X) :=
      elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup hfX_lam
        (hfX_ord.mem_subset hgt)
    rw [hfix_val] at hmove
    exact (ord_irrefl_ps hfX_ord hmove).elim

/-- **Theorem 3.3 (`no_j_fixed_cofinal_map_from_pow_below_to_lam`)**:
Under `IsCritSup lam j κ`, no `j`-fixed `f ∈ V_{λ+2}` with `IsFun f (pow α) lam`
and `α ∈ κ` can be cofinal in `lam` (`∀ β ∈ lam, ∃ X ∈ pow α, β ∈ app f X`). -/
theorem no_j_fixed_cofinal_map_from_pow_below_to_lam {lam j κ α f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hPM : pow α ∈ vRank (succ (succ lam)))
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f (pow α) lam)
    (hα_lt : α ∈ κ)
    (hcof : ∀ β, β ∈ lam → ∃ X, X ∈ pow α ∧ β ∈ app f X) :
    False := by
  obtain ⟨X, hXP, hκ_in_fX⟩ := hcof κ hκ_lam
  have hfX_lt_κ : app f X ∈ κ :=
    j_fixed_fun_on_pow_below_crit_bounded
      cL ej cκ hκ_lam hfix_lam hsup hPM hfM hfFix hfun hα_lt hXP
  exact ord_irrefl_ps cκ.1 (cκ.1.1 (app f X) hfX_lt_κ κ hκ_in_fX)

end PureZFCritStrongInaccessibilityAndPowerSetCliff

/-! ## Section 4: First-Order `Bk.ModelsZFAxioms` Lifted Theorems -/

theorem ModelsZFAxioms.elemEmb_fixes_subset_below_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α X : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → α ∈ κ →
      X ∈ vRank (succ (succ lam)) → X ⊆ α →
      app j X = X := by
  letI := m.modelsZF.interface
  intro lam j κ α X cL ej cκ hκ_lam hα_lt hXM hX_sub
  exact _root_.Bk.elemEmb_fixes_subset_below_crit cL ej cκ hκ_lam hα_lt hXM hX_sub

theorem ModelsZFAxioms.elemEmb_fixes_pow_below_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → α ∈ κ →
      pow α ∈ vRank (succ (succ lam)) →
      app j (pow α) = pow α := by
  letI := m.modelsZF.interface
  intro lam j κ α cL ej cκ hκ_lam hα_lt hPM
  exact _root_.Bk.elemEmb_fixes_pow_below_crit cL ej cκ hκ_lam hα_lt hPM

theorem ModelsZFAxioms.crit_no_cofinal_map_from_pow_below
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → α ∈ κ →
      pow α ∈ vRank (succ (succ lam)) →
      f ∈ vRank (succ (succ lam)) → IsFun f (pow α) κ →
      (∀ β, β ∈ κ → ∃ X, X ∈ pow α ∧ β ∈ app f X) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ α f cL ej cκ hκ_lam hα_lt hPM hfM hfun hcof
  exact _root_.Bk.crit_no_cofinal_map_from_pow_below cL ej cκ hκ_lam hα_lt hPM hfM hfun hcof

theorem ModelsZFAxioms.crit_no_surjection_from_pow_below
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → α ∈ κ →
      pow α ∈ vRank (succ (succ lam)) →
      f ∈ vRank (succ (succ lam)) → IsFun f (pow α) κ →
      (∀ β, β ∈ κ → ∃ X, X ∈ pow α ∧ app f X = β) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ α f cL ej cκ hκ_lam hα_lt hPM hfM hfun hsurj
  exact _root_.Bk.crit_no_surjection_from_pow_below cL ej cκ hκ_lam hα_lt hPM hfM hfun hsurj

theorem ModelsZFAxioms.crit_no_injection_to_pow_below
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α g : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → α ∈ κ →
      pow α ∈ vRank (succ (succ lam)) →
      g ∈ vRank (succ (succ lam)) → IsFun g κ (pow α) →
      (∀ β₁ β₂, β₁ ∈ κ → β₂ ∈ κ → app g β₁ = app g β₂ → β₁ = β₂) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ α g cL ej cκ hκ_lam hα_lt hPM hgM hfun hinj
  exact _root_.Bk.crit_no_injection_to_pow_below cL ej cκ hκ_lam hα_lt hPM hgM hfun hinj

theorem ModelsZFAxioms.j_fixed_fun_on_pow_below_crit_values_fixed
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f X : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam →
      pow α ∈ vRank (succ (succ lam)) →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f (pow α) lam → α ∈ κ → X ∈ pow α →
      app j (app f X) = app f X := by
  letI := m.modelsZF.interface
  intro lam j κ α f X cL ej cκ hκ_lam hPM hfM hfFix hfun hα_lt hXP
  exact _root_.Bk.j_fixed_fun_on_pow_below_crit_values_fixed
    cL ej cκ hκ_lam hPM hfM hfFix hfun hα_lt hXP

theorem ModelsZFAxioms.j_fixed_fun_on_pow_below_crit_bounded
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f X : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      pow α ∈ vRank (succ (succ lam)) →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f (pow α) lam → α ∈ κ → X ∈ pow α →
      app f X ∈ κ := by
  letI := m.modelsZF.interface
  intro lam j κ α f X cL ej cκ hκ_lam hfix_lam hsup hPM hfM hfFix hfun hα_lt hXP
  exact _root_.Bk.j_fixed_fun_on_pow_below_crit_bounded
    cL ej cκ hκ_lam hfix_lam hsup hPM hfM hfFix hfun hα_lt hXP

theorem ModelsZFAxioms.no_j_fixed_cofinal_map_from_pow_below_to_lam
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      pow α ∈ vRank (succ (succ lam)) →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f (pow α) lam → α ∈ κ →
      (∀ β, β ∈ lam → ∃ X, X ∈ pow α ∧ β ∈ app f X) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ α f cL ej cκ hκ_lam hfix_lam hsup hPM hfM hfFix hfun hα_lt hcof
  exact _root_.Bk.no_j_fixed_cofinal_map_from_pow_below_to_lam
    cL ej cκ hκ_lam hfix_lam hsup hPM hfM hfFix hfun hα_lt hcof

end
end Bk
