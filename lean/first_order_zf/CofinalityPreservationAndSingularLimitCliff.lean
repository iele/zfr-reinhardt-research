import CommutingEmbeddingsAndCritOrderCliff

/-!
# Cofinality Preservation, Regularity of `crit(j)`, and Image-Agreement Cliffs
# at `V_{λ+2} ≺ V_{λ+2}`
# (`Wave 75 Gen-185`, `LW-563`, Track XIII)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `sorry`**) for elementary embeddings
`j : V_{λ+2} ≺ V_{λ+2}` (`Elementary (vRank (succ (succ lam))) j`) with `ClosedRank lam`,
`CriticalAt j κ`, `κ ∈ lam`, and (where used) `app j lam = lam` / `IsCritSup lam j κ`:

1. **Theorem Family 1 — Pure-`ZF` Regularity & Cardinality of `κ = crit(j)` in `V_{λ+2}`**:
   - `crit_no_cofinal_map_from_below`: no `f ∈ V_{λ+2}` with `IsFun f α κ` and `α ∈ κ` can be
     cofinal in `κ` (`∀ β ∈ κ, ∃ γ ∈ α, β ∈ app f γ`).
   - `crit_no_surjection_from_below`: no `f ∈ V_{λ+2}` with `IsFun f α κ` and `α ∈ κ` can be
     surjective onto `κ` (`∀ β ∈ κ, ∃ γ ∈ α, app f γ = β`).

2. **Theorem Family 2 — Pure-`ZF` `j`-Fixed Map Below `κ` Boundedness & Cofinality Obstruction**:
   - `j_fixed_fun_below_crit_values_fixed`: if `f ∈ V_{λ+2}`, `app j f = f`, `IsFun f α lam`, and
     `α ∈ κ`, then `∀ γ ∈ α, app j (app f γ) = app f γ`.
   - `j_fixed_fun_below_crit_bounded_below_crit`: under `IsCritSup lam j κ`,
     `∀ γ ∈ α, app f γ ∈ κ`.
   - `no_j_fixed_map_below_crit_hits_crit_interval`: under `IsCritSup lam j κ`, no `j`-fixed
     `f : α → lam` (`α ∈ κ`) satisfies `κ ⊆ app f γ` for any `γ ∈ α`.
   - `no_j_fixed_cofinal_map_from_below_crit_to_lam`: under `IsCritSup lam j κ`, no `j`-fixed
     `f : α → lam` (`α ∈ κ`) is cofinal in `lam` (`∀ β ∈ lam, ∃ γ ∈ α, β ∈ app f γ`).

3. **Theorem Family 3 — Pure-`ZF` Image-Agreement Obstruction Below `κ`**:
   - `elemEmb_app_fun_agrees_below_crit`: if `f ∈ V_{λ+2}`, `IsFun f α κ`, and `α ∈ κ`, then
     `∀ γ ∈ α, app (app j f) γ = app f γ` (and hence `app (app j f) γ ∈ κ`).
   - `elemEmb_app_fun_mem_crit_below_crit`: corollary giving `app (app j f) γ ∈ κ`.
   - `no_shifted_fun_from_below_crit_hits_crit`: `app j f` never satisfies `κ ⊆ app (app j f) γ`
     for any `γ ∈ α` (and in particular never equals `κ`).

All main theorems are lifted to `Bk.ModelsZFAxioms.*`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section PureZFCofinalityPreservationAndSingularLimitCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Helpers -/

private theorem ord_irrefl_cof {x : V} (_ : Ord x) : x ∉ x := by
  intro hx
  have hne : up x x ≠ ∅ := fun h0 => by
    have : x ∈ up x x := mem_up.mpr (.inl rfl)
    rw [h0] at this
    exact ZF.empty_ax x this
  obtain ⟨y, hy, hm⟩ := foundation hne
  rcases mem_up.mp hy with rfl | rfl <;> exact hm y hx (mem_up.mpr (.inl rfl))

private theorem lam_in_vlambda2_cof {lam : V} (cL : ClosedRank lam) :
    lam ∈ vRank (succ (succ lam)) :=
  ord_mem_vRank cL.ord.succ.succ (mem_succ.mpr (.inl (self_mem_succ lam)))

private theorem elem_ord_lt_app_of_ne_cof {M j α : V}
    (hM : TransSet M) (e : Elementary M j) (hαM : α ∈ M) (hα : Ord α)
    (hne : app j α ≠ α) : α ∈ app j α := by
  have hsub : α ⊆ app j α := elemEmb_ord_subset_image hM e hαM hα
  have hjα : Ord (app j α) := elemEmb_app_ord hM e hαM hα
  rcases hα.trichotomy hjα with hlt | heq | hgt
  · exact hlt
  · exact (hne heq.symm).elim
  · exact (ord_irrefl_cof hjα (hsub (app j α) hgt)).elim

private def env3Cof (a b c : V) : AddVars 3 Empty → V
  | none => c
  | some none => b
  | some (some none) => a
  | some (some (some e)) => nomatch e

private theorem env3Cof_in {M a b c : V}
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) :
    ∀ i, env3Cof a b c i ∈ M
  | none => hc
  | some none => hb
  | some (some none) => ha
  | some (some (some e)) => nomatch e

/-- First-order formula expressing single-valuedness of `f` on domain `a`:
`∀ x ∈ a, ∀ y₁ y₂, op x y₁ ∈ f → op x y₂ ∈ f → y₁ = y₂`. -/
private def singleValuedOnFormula : Formula (AddVars 2 Empty) :=
  Formula.all ((Formula.mem none (some none)).imp
    (Formula.all (Formula.all
      ((opMemFormula (some (some (some (some none)))) (some (some none)) (some none)).imp
        ((opMemFormula (some (some (some (some none)))) (some (some none)) none).imp
          (Formula.eq (some none) none))))))

private theorem singleValuedOnFormula_sat {M f a : V} (hM : TransSet M)
    (hfM : f ∈ M) (haM : a ∈ M) :
    singleValuedOnFormula.sat M (env2Add f a) ↔
      ∀ x, x ∈ a → ∀ y₁ y₂, y₁ ∈ M → y₂ ∈ M →
        op x y₁ ∈ f → op x y₂ ∈ f → y₁ = y₂ := by
  simp only [singleValuedOnFormula, Formula.sat, Formula.sat_imp, extendEnv]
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

private theorem mem_of_op_mem_trans {M g x y : V} (hM : TransSet M)
    (hgM : g ∈ M) (hop : op x y ∈ g) : y ∈ M := by
  have hopM : op x y ∈ M := hM _ hgM _ hop
  have hupM : up x y ∈ M := hM _ hopM _ (mem_up.mpr (.inr rfl))
  exact hM _ hupM _ (mem_up.mpr (.inr rfl))

/-- For any `j : M ≺ M`, `f ∈ M` with `IsFun f a b`, and `x ∈ a`,
`app j f` is single-valued at `app j x` and evaluates to `app j (app f x)`. -/
private theorem elemEmb_app_op_and_unique {M j f a b x : V}
    (hM : TransSet M) (ej : Elementary M j)
    (hfM : f ∈ M) (haM : a ∈ M) (hfun : IsFun f a b) (hxa : x ∈ a) :
    op (app j x) (app j (app f x)) ∈ app j f ∧
      ∀ z, op (app j x) z ∈ app j f → z = app j (app f x) := by
  have hop : op x (app f x) ∈ f := hfun.op_mem.mpr ⟨hxa, rfl⟩
  have hopM : op x (app f x) ∈ M := hM _ hfM _ hop
  have himg : op (app j x) (app j (app f x)) ∈ app j f := by
    have h := ((ej.fragment hM).preserves hopM hfM).mp hop
    rwa [elemEmb_app_op hM ej hopM] at h
  have hsv : singleValuedOnFormula.sat M (env2Add f a) := by
    rw [singleValuedOnFormula_sat hM hfM haM]
    intro u _ y₁ y₂ _ _ h1 h2
    have e1 := (hfun.op_mem.mp h1).2
    have e2 := (hfun.op_mem.mp h2).2
    exact e1.trans e2.symm
  have hsv_img := (ej.2 singleValuedOnFormula (env2Add f a) (env2Add_in hfM haM)).mp hsv
  have henv : (fun i => app j (env2Add f a i)) = env2Add (app j f) (app j a) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => rfl
      | some e => exact nomatch e
  rw [henv] at hsv_img
  have hsv' := (singleValuedOnFormula_sat hM (ej.1.app hfM) (ej.1.app haM)).mp hsv_img
  have hjx_mem : app j x ∈ app j a :=
    ((ej.fragment hM).preserves (hM _ haM x hxa) haM).mp hxa
  refine ⟨himg, fun z hz => ?_⟩
  have hzM : z ∈ M := mem_of_op_mem_trans hM (ej.1.app hfM) hz
  have hvalM : app j (app f x) ∈ M := mem_of_op_mem_trans hM (ej.1.app hfM) himg
  exact hsv' (app j x) hjx_mem z (app j (app f x)) hzM hvalM hz himg

/-! ## Section 1: Theorem Family 1 — Pure-`ZF` Regularity & Cardinality of `κ = crit(j)` -/

/-- First-order formula expressing that `f` is cofinal from `α` into `κ`:
`∀ β ∈ κ, ∃ γ ∈ α, ∃ y, op γ y ∈ f ∧ β ∈ y`. -/
private def cofinalOnFormula : Formula (AddVars 3 Empty) :=
  Formula.all ((Formula.mem none (some none)).imp
    (Formula.ex ((Formula.mem none (some (some (some none)))).and
      (Formula.ex ((opMemFormula (some (some (some (some (some none))))) (some none) none).and
        (Formula.mem (some (some none)) none))))))

private theorem sat_ex_iff {M : V} {α : Type} (φ : Formula (Option α)) (v : α → V) :
    (Formula.ex φ).sat M v ↔ ∃ x, x ∈ M ∧ φ.sat M (extendEnv v x) := by
  unfold Formula.ex
  simp only [Formula.sat, Classical.not_forall, Classical.not_not]
  constructor
  · rintro ⟨x, hx, hφ⟩; exact ⟨x, hx, hφ⟩
  · rintro ⟨x, hx, hφ⟩; exact ⟨x, hx, hφ⟩

private theorem cofinalOnFormula_sat {M f α κ : V} (hM : TransSet M)
    (hfM : f ∈ M) (hαM : α ∈ M) (hκM : κ ∈ M) :
    cofinalOnFormula.sat M (env3Cof f α κ) ↔
      ∀ β, β ∈ κ → ∃ γ, γ ∈ α ∧ ∃ y, op γ y ∈ f ∧ β ∈ y := by
  simp only [cofinalOnFormula, Formula.sat, Formula.sat_imp, sat_ex_iff, extendEnv]
  constructor
  · intro h β hβκ
    have hβM : β ∈ M := hM _ hκM β hβκ
    obtain ⟨γ, hγM, hγα, y, hyM, hop_sat, hβy⟩ := h β hβM hβκ
    have hop := (opMemFormula_sat hM
      (some (some (some (some (some none))))) (some none) none
      (extendEnv (extendEnv (extendEnv (env3Cof f α κ) β) γ) y)
      hfM hγM hyM).mp hop_sat
    exact ⟨γ, hγα, y, hop, hβy⟩
  · intro h β hβM hβκ
    obtain ⟨γ, hγα, y, hop, hβy⟩ := h β hβκ
    have hγM : γ ∈ M := hM _ hαM γ hγα
    have hyM : y ∈ M := mem_of_op_mem_trans hM hfM hop
    have hop_sat := (opMemFormula_sat hM
      (some (some (some (some (some none))))) (some none) none
      (extendEnv (extendEnv (extendEnv (env3Cof f α κ) β) γ) y)
      hfM hγM hyM).mpr hop
    exact ⟨γ, hγM, hγα, y, hyM, hop_sat, hβy⟩

/-- First-order formula expressing that `f` is surjective from `α` onto `κ`:
`∀ β ∈ κ, ∃ γ ∈ α, op γ β ∈ f`. -/
private def surjOnFormula : Formula (AddVars 3 Empty) :=
  Formula.all ((Formula.mem none (some none)).imp
    (Formula.ex ((Formula.mem none (some (some (some none)))).and
      (opMemFormula (some (some (some (some none)))) none (some none)))))

private theorem surjOnFormula_sat {M f α κ : V} (hM : TransSet M)
    (hfM : f ∈ M) (hαM : α ∈ M) (hκM : κ ∈ M) :
    surjOnFormula.sat M (env3Cof f α κ) ↔
      ∀ β, β ∈ κ → ∃ γ, γ ∈ α ∧ op γ β ∈ f := by
  simp only [surjOnFormula, Formula.sat, Formula.sat_imp, sat_ex_iff, extendEnv]
  constructor
  · intro h β hβκ
    have hβM : β ∈ M := hM _ hκM β hβκ
    obtain ⟨γ, hγM, hγα, hop_sat⟩ := h β hβM hβκ
    have hop := (opMemFormula_sat hM
      (some (some (some (some none)))) none (some none)
      (extendEnv (extendEnv (env3Cof f α κ) β) γ)
      hfM hγM hβM).mp hop_sat
    exact ⟨γ, hγα, hop⟩
  · intro h β hβM hβκ
    obtain ⟨γ, hγα, hop⟩ := h β hβκ
    have hγM : γ ∈ M := hM _ hαM γ hγα
    have hop_sat := (opMemFormula_sat hM
      (some (some (some (some none)))) none (some none)
      (extendEnv (extendEnv (env3Cof f α κ) β) γ)
      hfM hγM hβM).mpr hop
    exact ⟨γ, hγM, hγα, hop_sat⟩

/-- **Theorem 1.1 (`crit_no_cofinal_map_from_below`)**:
Pure-`ZF` regularity of `κ = crit(j)` inside `V_{λ+2}`:
no `f ∈ V_{λ+2}` with `IsFun f α κ` and `α ∈ κ` can be cofinal in `κ`. -/
theorem crit_no_cofinal_map_from_below {lam j κ α f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hα_lt : α ∈ κ)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfun : IsFun f α κ)
    (hcof : ∀ β, β ∈ κ → ∃ γ, γ ∈ α ∧ β ∈ app f γ) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hκM : κ ∈ vRank (succ (succ lam)) := hM _ (lam_in_vlambda2_cof cL) κ hκ_lam
  have hαM : α ∈ vRank (succ (succ lam)) := hM _ hκM α hα_lt
  have hfix_α : app j α = α := cκ.2.2 α hα_lt
  have hκ_lt_jκ : κ ∈ app j κ := elem_ord_lt_app_of_ne_cof hM ej hκM cκ.1 cκ.2.1
  have hsat : cofinalOnFormula.sat (vRank (succ (succ lam))) (env3Cof f α κ) := by
    rw [cofinalOnFormula_sat hM hfM hαM hκM]
    intro β hβκ
    obtain ⟨γ, hγα, hβf⟩ := hcof β hβκ
    exact ⟨γ, hγα, app f γ, hfun.op_mem.mpr ⟨hγα, rfl⟩, hβf⟩
  have himg := (ej.2 cofinalOnFormula (env3Cof f α κ) (env3Cof_in hfM hαM hκM)).mp hsat
  have henv : (fun i => app j (env3Cof f α κ i)) = env3Cof (app j f) α (app j κ) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => exact hfix_α
      | some i =>
        cases i with
        | none => rfl
        | some e => exact nomatch e
  rw [henv] at himg
  have hcof' := (cofinalOnFormula_sat hM (ej.1.app hfM) hαM (ej.1.app hκM)).mp himg
  obtain ⟨γ, hγα, y, hop_y, hκ_in_y⟩ := hcof' κ hκ_lt_jκ
  have hγ_lt_κ : γ ∈ κ := cκ.1.1 α hα_lt γ hγα
  have hfix_γ : app j γ = γ := cκ.2.2 γ hγ_lt_κ
  have hfγ_lt_κ : app f γ ∈ κ := hfun.app hγα
  have hfix_fγ : app j (app f γ) = app f γ := cκ.2.2 (app f γ) hfγ_lt_κ
  have ⟨_, huniq⟩ := elemEmb_app_op_and_unique hM ej hfM hαM hfun hγα
  rw [hfix_γ, hfix_fγ] at huniq
  have hy_eq : y = app f γ := huniq y hop_y
  rw [hy_eq] at hκ_in_y
  exact ord_irrefl_cof cκ.1 (cκ.1.1 (app f γ) hfγ_lt_κ κ hκ_in_y)

/-- **Theorem 1.2 (`crit_no_surjection_from_below`)**:
Pure-`ZF` cardinality barrier for `κ = crit(j)` inside `V_{λ+2}`:
no `f ∈ V_{λ+2}` with `IsFun f α κ` and `α ∈ κ` can be surjective onto `κ`. -/
theorem crit_no_surjection_from_below {lam j κ α f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hα_lt : α ∈ κ)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfun : IsFun f α κ)
    (hsurj : ∀ β, β ∈ κ → ∃ γ, γ ∈ α ∧ app f γ = β) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hκM : κ ∈ vRank (succ (succ lam)) := hM _ (lam_in_vlambda2_cof cL) κ hκ_lam
  have hαM : α ∈ vRank (succ (succ lam)) := hM _ hκM α hα_lt
  have hfix_α : app j α = α := cκ.2.2 α hα_lt
  have hκ_lt_jκ : κ ∈ app j κ := elem_ord_lt_app_of_ne_cof hM ej hκM cκ.1 cκ.2.1
  have hsat : surjOnFormula.sat (vRank (succ (succ lam))) (env3Cof f α κ) := by
    rw [surjOnFormula_sat hM hfM hαM hκM]
    intro β hβκ
    obtain ⟨γ, hγα, heq⟩ := hsurj β hβκ
    exact ⟨γ, hγα, hfun.op_mem.mpr ⟨hγα, heq.symm⟩⟩
  have himg := (ej.2 surjOnFormula (env3Cof f α κ) (env3Cof_in hfM hαM hκM)).mp hsat
  have henv : (fun i => app j (env3Cof f α κ i)) = env3Cof (app j f) α (app j κ) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => exact hfix_α
      | some i =>
        cases i with
        | none => rfl
        | some e => exact nomatch e
  rw [henv] at himg
  have hsurj' := (surjOnFormula_sat hM (ej.1.app hfM) hαM (ej.1.app hκM)).mp himg
  obtain ⟨γ, hγα, hop_κ⟩ := hsurj' κ hκ_lt_jκ
  have hγ_lt_κ : γ ∈ κ := cκ.1.1 α hα_lt γ hγα
  have hfix_γ : app j γ = γ := cκ.2.2 γ hγ_lt_κ
  have hfγ_lt_κ : app f γ ∈ κ := hfun.app hγα
  have hfix_fγ : app j (app f γ) = app f γ := cκ.2.2 (app f γ) hfγ_lt_κ
  have ⟨_, huniq⟩ := elemEmb_app_op_and_unique hM ej hfM hαM hfun hγα
  rw [hfix_γ, hfix_fγ] at huniq
  have hκ_eq : κ = app f γ := huniq κ hop_κ
  exact ord_irrefl_cof cκ.1 (hκ_eq ▸ hfγ_lt_κ)

/-! ## Section 2: Theorem Family 2 — Pure-`ZF` `j`-Fixed Map Below `κ` Boundedness -/

/-- **Theorem 2.1 (`j_fixed_fun_below_crit_values_fixed`)**:
If `f ∈ V_{λ+2}` is `j`-fixed (`app j f = f`) with `IsFun f α lam` and `α ∈ κ`,
then every value `app f γ` (`γ ∈ α`) is fixed by `j`. -/
theorem j_fixed_fun_below_crit_values_fixed {lam j κ α f γ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f α lam)
    (hα_lt : α ∈ κ)
    (hγ_lt : γ ∈ α) :
    app j (app f γ) = app f γ := by
  have ⟨_, hcomm⟩ := j_fixed_fun_commutes_with_j cL ej hfM hfFix hfun hγ_lt
  have hγ_lt_κ : γ ∈ κ := cκ.1.1 α hα_lt γ hγ_lt
  rw [cκ.2.2 γ hγ_lt_κ] at hcomm
  exact hcomm

/-- **Theorem 2.2 (`j_fixed_fun_below_crit_bounded_below_crit`)**:
Under `IsCritSup lam j κ`, any `j`-fixed `f ∈ V_{λ+2}` with `IsFun f α lam` and `α ∈ κ`
takes all its values strictly below `κ`: `∀ γ ∈ α, app f γ ∈ κ`. -/
theorem j_fixed_fun_below_crit_bounded_below_crit {lam j κ α f γ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f α lam)
    (hα_lt : α ∈ κ)
    (hγ_lt : γ ∈ α) :
    app f γ ∈ κ := by
  have hfγ_lam : app f γ ∈ lam := hfun.app hγ_lt
  have hfγ_ord : Ord (app f γ) := cL.ord.mem hfγ_lam
  have hfix_val : app j (app f γ) = app f γ :=
    j_fixed_fun_below_crit_values_fixed cL ej cκ hfM hfFix hfun hα_lt hγ_lt
  rcases hfγ_ord.trichotomy cκ.1 with hlt | heq | hgt
  · exact hlt
  · have hmove : app f γ ∈ app j (app f γ) :=
      elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup hfγ_lam
        (fun z hz => by rw [heq]; exact hz)
    rw [hfix_val] at hmove
    exact (ord_irrefl_cof hfγ_ord hmove).elim
  · have hmove : app f γ ∈ app j (app f γ) :=
      elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup hfγ_lam
        (hfγ_ord.mem_subset hgt)
    rw [hfix_val] at hmove
    exact (ord_irrefl_cof hfγ_ord hmove).elim

/-- **Theorem 2.3 (`no_j_fixed_map_below_crit_hits_crit_interval`)**:
Under `IsCritSup lam j κ`, no `j`-fixed `f ∈ V_{λ+2}` with `IsFun f α lam` and `α ∈ κ`
can hit `[κ, λ)`: `κ ⊆ app f γ` yields `False`. -/
theorem no_j_fixed_map_below_crit_hits_crit_interval {lam j κ α f γ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f α lam)
    (hα_lt : α ∈ κ)
    (hγ_lt : γ ∈ α)
    (hge : κ ⊆ app f γ) :
    False := by
  have hlt : app f γ ∈ κ :=
    j_fixed_fun_below_crit_bounded_below_crit
      cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hα_lt hγ_lt
  exact ord_irrefl_cof (cκ.1.mem hlt) (hge (app f γ) hlt)

/-- **Theorem 2.4 (`no_j_fixed_cofinal_map_from_below_crit_to_lam`)**:
Under `IsCritSup lam j κ`, no `j`-fixed `f ∈ V_{λ+2}` with `IsFun f α lam` and `α ∈ κ`
can be cofinal in `lam` (`∀ β ∈ lam, ∃ γ ∈ α, β ∈ app f γ`). -/
theorem no_j_fixed_cofinal_map_from_below_crit_to_lam {lam j κ α f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f α lam)
    (hα_lt : α ∈ κ)
    (hcof : ∀ β, β ∈ lam → ∃ γ, γ ∈ α ∧ β ∈ app f γ) :
    False := by
  obtain ⟨γ, hγ_lt, hκ_in_fγ⟩ := hcof κ hκ_lam
  have hfγ_lt_κ : app f γ ∈ κ :=
    j_fixed_fun_below_crit_bounded_below_crit
      cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hα_lt hγ_lt
  exact ord_irrefl_cof cκ.1 (cκ.1.1 (app f γ) hfγ_lt_κ κ hκ_in_fγ)

/-! ## Section 3: Theorem Family 3 — Pure-`ZF` Image-Agreement Obstruction Below `κ` -/

/-- **Theorem 3.1 (`elemEmb_app_fun_agrees_below_crit`)**:
If `f ∈ V_{λ+2}` satisfies `IsFun f α κ` and `α ∈ κ`, then for every `γ ∈ α`,
`app (app j f) γ = app f γ`. -/
theorem elemEmb_app_fun_agrees_below_crit {lam j κ α f γ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfun : IsFun f α κ)
    (hα_lt : α ∈ κ)
    (hγ_lt : γ ∈ α) :
    app (app j f) γ = app f γ := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hκM : κ ∈ vRank (succ (succ lam)) := hM _ (lam_in_vlambda2_cof cL) κ hκ_lam
  have hαM : α ∈ vRank (succ (succ lam)) := hM _ hκM α hα_lt
  have hγ_lt_κ : γ ∈ κ := cκ.1.1 α hα_lt γ hγ_lt
  have hfix_γ : app j γ = γ := cκ.2.2 γ hγ_lt_κ
  have hfγ_lt_κ : app f γ ∈ κ := hfun.app hγ_lt
  have hfix_fγ : app j (app f γ) = app f γ := cκ.2.2 (app f γ) hfγ_lt_κ
  have ⟨hop, huniq⟩ := elemEmb_app_op_and_unique hM ej hfM hαM hfun hγ_lt
  rw [hfix_γ, hfix_fγ] at hop huniq
  exact desc_eq hop huniq

/-- **Theorem 3.2 (`elemEmb_app_fun_mem_crit_below_crit`)**:
Corollary: under the same hypotheses, `app (app j f) γ ∈ κ` for every `γ ∈ α`. -/
theorem elemEmb_app_fun_mem_crit_below_crit {lam j κ α f γ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfun : IsFun f α κ)
    (hα_lt : α ∈ κ)
    (hγ_lt : γ ∈ α) :
    app (app j f) γ ∈ κ := by
  rw [elemEmb_app_fun_agrees_below_crit cL ej cκ hκ_lam hfM hfun hα_lt hγ_lt]
  exact hfun.app hγ_lt

/-- **Theorem 3.3 (`no_shifted_fun_from_below_crit_hits_crit`)**:
`app j f` never hits `[κ, j(κ))` on `α`: for any `γ ∈ α`, `κ ⊆ app (app j f) γ` yields `False`. -/
theorem no_shifted_fun_from_below_crit_hits_crit {lam j κ α f γ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfun : IsFun f α κ)
    (hα_lt : α ∈ κ)
    (hγ_lt : γ ∈ α)
    (hge : κ ⊆ app (app j f) γ) :
    False := by
  have hlt : app (app j f) γ ∈ κ :=
    elemEmb_app_fun_mem_crit_below_crit cL ej cκ hκ_lam hfM hfun hα_lt hγ_lt
  exact ord_irrefl_cof (cκ.1.mem hlt) (hge (app (app j f) γ) hlt)

end PureZFCofinalityPreservationAndSingularLimitCliff

/-! ## Section 4: First-Order `Bk.ModelsZFAxioms` Lifted Theorems -/

theorem ModelsZFAxioms.crit_no_cofinal_map_from_below
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → α ∈ κ →
      f ∈ vRank (succ (succ lam)) → IsFun f α κ →
      (∀ β, β ∈ κ → ∃ γ, γ ∈ α ∧ β ∈ app f γ) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ α f cL ej cκ hκ_lam hα_lt hfM hfun hcof
  exact _root_.Bk.crit_no_cofinal_map_from_below cL ej cκ hκ_lam hα_lt hfM hfun hcof

theorem ModelsZFAxioms.crit_no_surjection_from_below
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → α ∈ κ →
      f ∈ vRank (succ (succ lam)) → IsFun f α κ →
      (∀ β, β ∈ κ → ∃ γ, γ ∈ α ∧ app f γ = β) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ α f cL ej cκ hκ_lam hα_lt hfM hfun hsurj
  exact _root_.Bk.crit_no_surjection_from_below cL ej cκ hκ_lam hα_lt hfM hfun hsurj

theorem ModelsZFAxioms.j_fixed_fun_below_crit_values_fixed
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f γ : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f α lam → α ∈ κ → γ ∈ α →
      app j (app f γ) = app f γ := by
  letI := m.modelsZF.interface
  intro lam j κ α f γ cL ej cκ hfM hfFix hfun hα_lt hγ_lt
  exact _root_.Bk.j_fixed_fun_below_crit_values_fixed cL ej cκ hfM hfFix hfun hα_lt hγ_lt

theorem ModelsZFAxioms.j_fixed_fun_below_crit_bounded_below_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f γ : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f α lam → α ∈ κ → γ ∈ α →
      app f γ ∈ κ := by
  letI := m.modelsZF.interface
  intro lam j κ α f γ cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hα_lt hγ_lt
  exact _root_.Bk.j_fixed_fun_below_crit_bounded_below_crit
    cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hα_lt hγ_lt

theorem ModelsZFAxioms.no_j_fixed_map_below_crit_hits_crit_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f γ : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f α lam → α ∈ κ → γ ∈ α → κ ⊆ app f γ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ α f γ cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hα_lt hγ_lt hge
  exact _root_.Bk.no_j_fixed_map_below_crit_hits_crit_interval
    cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hα_lt hγ_lt hge

theorem ModelsZFAxioms.no_j_fixed_cofinal_map_from_below_crit_to_lam
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f α lam → α ∈ κ →
      (∀ β, β ∈ lam → ∃ γ, γ ∈ α ∧ β ∈ app f γ) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ α f cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hα_lt hcof
  exact _root_.Bk.no_j_fixed_cofinal_map_from_below_crit_to_lam
    cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hα_lt hcof

theorem ModelsZFAxioms.elemEmb_app_fun_agrees_below_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f γ : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam →
      f ∈ vRank (succ (succ lam)) → IsFun f α κ → α ∈ κ → γ ∈ α →
      app (app j f) γ = app f γ := by
  letI := m.modelsZF.interface
  intro lam j κ α f γ cL ej cκ hκ_lam hfM hfun hα_lt hγ_lt
  exact _root_.Bk.elemEmb_app_fun_agrees_below_crit cL ej cκ hκ_lam hfM hfun hα_lt hγ_lt

theorem ModelsZFAxioms.elemEmb_app_fun_mem_crit_below_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f γ : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam →
      f ∈ vRank (succ (succ lam)) → IsFun f α κ → α ∈ κ → γ ∈ α →
      app (app j f) γ ∈ κ := by
  letI := m.modelsZF.interface
  intro lam j κ α f γ cL ej cκ hκ_lam hfM hfun hα_lt hγ_lt
  exact _root_.Bk.elemEmb_app_fun_mem_crit_below_crit cL ej cκ hκ_lam hfM hfun hα_lt hγ_lt

theorem ModelsZFAxioms.no_shifted_fun_from_below_crit_hits_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α f γ : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam →
      f ∈ vRank (succ (succ lam)) → IsFun f α κ → α ∈ κ → γ ∈ α →
      κ ⊆ app (app j f) γ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ α f γ cL ej cκ hκ_lam hfM hfun hα_lt hγ_lt hge
  exact _root_.Bk.no_shifted_fun_from_below_crit_hits_crit
    cL ej cκ hκ_lam hfM hfun hα_lt hγ_lt hge

end
end Bk
