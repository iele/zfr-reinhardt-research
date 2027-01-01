import ExtendibleIntI3AllNatRankAndNoFixedWOCoffCliff

/-!
# Wave 82 Gen-192 (`LW-584`, Track XX — 125th-Audit Milestone Wave):
# Pure-`ZF` `Extendible(κ) + IsIntElem(V_κ, q)` Transfinite `V_{λ₁+ω} ≺ V_{λ₁+ω}` Limit &
# Refutation of Any `r₀`-Fixed Ordinal-Surjection or Choice Function on `V_{λ₁+1}`

Built directly on `ExtendibleIntI3AllNatRankAndNoFixedWOCoffCliff` (Wave 81 Gen-191) over arbitrary
first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless `ZF`
(**zero `AC`, zero `DC`, zero `WO`, zero toy wrapper structures**).

## Main Theorems
1. **`extendible_intI3_forces_Vlam1_plus_omega_elem`** (Theorem 1):
   Define the pure-`ZF` transfinite ordinal sum
   `lam1PlusOmega (lam1 : V) : V := un (repl (omega V) (app (omegaRec lam1 succ)))` (i.e., `λ₁ + ω`).
   Under `ChoicelessExtendible κ + IsIntElem (vRank κ) q`, for every ordinal `β`, there exist
   `H, r₀, c₀, γ` with `ClosedRank H`, `β ∈ H`, `Elementary (vRank H) r₀`, `κ < γ < λ₁ ≤ ketonenSup κ`
   such that:
   - `Ord (lam1PlusOmega lam1) ∧ IsLimitOrd (lam1PlusOmega lam1) ∧ lam1 ∈ lam1PlusOmega lam1 ∧ lam1PlusOmega lam1 ∈ H`,
   - `app r₀ (lam1PlusOmega lam1) = lam1PlusOmega lam1`,
   - `Elementary (vRank (lam1PlusOmega lam1)) (graph (vRank (lam1PlusOmega lam1)) (app r₀))`
     fixing `κ` and `lam1`, with lower critical point `c₀ ∈ κ` and upper critical point
     `γ ∈ (κ, lam1)` (fixing every ordinal strictly between `κ` and `γ`) —
     pushing `Extendible(κ) + IsIntElem(V_κ, q)` strictly past every finite `V_{λ₁+n}` to the
     **transfinite limit `V_{λ₁+ω} ≺ V_{λ₁+ω}`**.
2. **`no_extendible_intI3_with_r0_fixed_surjection_from_ord_onto_Vlam1_plus_one`** (Theorem 2, `⊢ False`):
   Strictly strengthens Wave 81's no-fixed-well-ordering theorem: **NO** `r₀`-fixed surjection
   `s ∈ vRank H` from **any** ordinal `α ∈ H` onto `vRank (succ lam1)` can exist (`⊢ False`).
   The nonempty set `{ξ ∈ α | app s ξ ∈ CofSeq(lam1)}` has a least ordinal `ξ₀ ∈ α`, uniquely
   definable in `vRank H` from the `r₀`-fixed parameters `(s, lam1, omega V)`, hence
   `app r₀ ξ₀ = ξ₀`, so `f* := app s ξ₀ ∈ CofSeq(lam1)` is fixed by `r₀`, contradicting Wave 81.
3. **`no_extendible_intI3_with_r0_fixed_choice_fn_on_Vlam1_plus_one`** (Theorem 3, `⊢ False`):
   **NO** `r₀`-fixed choice function `C ∈ vRank H` on nonempty subsets of `vRank (succ lam1)`
   (`IsFun C (pow (vRank (succ lam1))) (vRank (succ lam1))`, `app r₀ C = C`, and
   `∀ X ∈ pow (vRank (succ lam1)), (∃ y, y ∈ X) → app C X ∈ X`) can exist (`⊢ False`).
   Applying `C` to `X := CofSeq(lam1) ∈ pow (vRank (succ lam1))` (which is fixed by `r₀`) produces
   an `r₀`-fixed cofinal `ω`-sequence `f* := app C X ∈ CofSeq(lam1)`, contradicting Wave 81.
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section ExtendibleIntI3VLambdaPlusOmegaAndNoFixedSurjCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Pure-`ZF` Transfinite Ordinal Sum `lam1 + ω` -/

/-- The pure-`ZF` transfinite ordinal sum `λ₁ + ω = ⋃_{n ∈ ω} succ^n(λ₁)`. -/
def lam1PlusOmega (lam1 : V) : V :=
  un (repl (omega V) (app (omegaRec lam1 succ)))

private theorem omegaRec_succ_props {α : V} (oα : Ord α) :
    ∀ n, n ∈ omega V →
      Ord (app (omegaRec α succ) n) ∧
      α ⊆ app (omegaRec α succ) n ∧
      app (omegaRec α succ) n ∈ app (omegaRec α succ) (succ n) := by
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  refine omega_induction
    (fun n => Ord (app seq n) ∧ α ⊆ app seq n ∧ app seq n ∈ app seq (succ n))
    (by definable) ?_ ?_
  · rw [h0, hs ∅ empty_mem_omega, h0]
    exact ⟨oα, fun _ hx => hx, self_mem_succ α⟩
  · intro n hn ih
    have hsn : app seq (succ n) = succ (app seq n) := hs n hn
    have hssn : app seq (succ (succ n)) = succ (app seq (succ n)) :=
      hs (succ n) ((omega_least V).1.2 n hn)
    refine ⟨hsn ▸ ih.1.succ,
      fun x hx => by
        rw [hsn]
        exact mem_succ.mpr (Or.inl (ih.2.1 x hx)),
      by rw [hssn]; exact self_mem_succ _⟩

private theorem lam1PlusOmega_props {α : V} (oα : Ord α) :
    Ord (lam1PlusOmega α) ∧
    IsLimitOrd (lam1PlusOmega α) ∧
    α ∈ lam1PlusOmega α ∧
    (∀ μ, Ord μ → α ∈ μ → IsLimitOrd μ → lam1PlusOmega α ⊆ μ) := by
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hp := omegaRec_succ_props oα
  have hord : Ord (lam1PlusOmega α) := by
    refine ord_un_of_ord_members fun y hy => ?_
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
    exact (hp n hn).1
  have hα_mem : α ∈ lam1PlusOmega α := by
    refine mem_un.mpr ⟨app seq (succ ∅),
      (mem_repl (by definable)).mpr ⟨succ ∅, (omega_least V).1.2 ∅ empty_mem_omega, rfl⟩, ?_⟩
    rw [hs ∅ empty_mem_omega, h0]
    exact self_mem_succ α
  have h0_mem : (∅ : V) ∈ lam1PlusOmega α := by
    rcases (ord_empty.trichotomy oα) with hlt | heq | hgt
    · exact hord.mem_trans hα_mem hlt
    · exact heq ▸ hα_mem
    · exact (ZF.empty_ax α hgt).elim
  have hsucc_mem : ∀ x, x ∈ lam1PlusOmega α → succ x ∈ lam1PlusOmega α := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
    have hsn_in : app seq (succ n) ∈ repl (omega V) (app seq) :=
      (mem_repl (by definable)).mpr ⟨succ n, (omega_least V).1.2 n hn, rfl⟩
    have hx_sub : succ x ⊆ app seq n := fun t ht => by
      rcases mem_succ.mp ht with ht | rfl
      · exact (hp n hn).1.1 _ hxu t ht
      · exact hxu
    have hsn_ord : Ord (app seq (succ n)) := (hp (succ n) ((omega_least V).1.2 n hn)).1
    exact mem_un.mpr ⟨app seq (succ n), hsn_in, by
      rw [hs n hn]
      have hsucc_sub : succ x ⊆ app seq n := fun t ht => by
        rcases mem_succ.mp ht with ht | rfl
        · exact (hp n hn).1.1 _ hxu t ht
        · exact hxu
      by_cases heq : succ x = app seq n
      · exact heq ▸ self_mem_succ _
      · exact mem_succ.mpr (Or.inl ((hord.mem hx).succ.mem_of_subset_ne (hp n hn).1 hsucc_sub heq))⟩
  have hleast : ∀ μ, Ord μ → α ∈ μ → IsLimitOrd μ → lam1PlusOmega α ⊆ μ := by
    intro μ oμ hαμ hlimμ
    have hall : ∀ n, n ∈ omega V → app seq n ∈ μ :=
      omega_induction (fun n => app seq n ∈ μ) (by definable)
        (by rw [h0]; exact hαμ)
        (fun n hn ih => by rw [hs n hn]; exact hlimμ.2.2 _ ih)
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
    exact oμ.mem_trans (hall n hn) hxu
  exact ⟨hord, ⟨hord, h0_mem, hsucc_mem⟩, hα_mem, hleast⟩

private theorem lam1PlusOmega_mono {α β : V} (oα : Ord α) (oβ : Ord β) (hαβ : α ⊆ β) :
    lam1PlusOmega α ⊆ lam1PlusOmega β := by
  let sA := omegaRec α succ
  let sB := omegaRec β succ
  have hA0 : app sA ∅ = α := omegaRec_zero (by definable)
  have hB0 : app sB ∅ = β := omegaRec_zero (by definable)
  have hAs : ∀ n, n ∈ omega V → app sA (succ n) = succ (app sA n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hBs : ∀ n, n ∈ omega V → app sB (succ n) = succ (app sB n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hsub : ∀ n, n ∈ omega V → app sA n ⊆ app sB n :=
    omega_induction (fun n => app sA n ⊆ app sB n) (by definable)
      (by rw [hA0, hB0]; exact hαβ)
      (fun n hn ih => by
        rw [hAs n hn, hBs n hn]
        intro t ht
        rcases mem_succ.mp ht with ht | rfl
        · exact mem_succ.mpr (Or.inl (ih t ht))
        · have oAn := (omegaRec_succ_props oα n hn).1
          have oBn := (omegaRec_succ_props oβ n hn).1
          by_cases heq : app sA n = app sB n
          · rw [heq]; exact self_mem_succ _
          · exact mem_succ.mpr (Or.inl (oAn.mem_of_subset_ne oBn ih heq)))
  intro x hx
  obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
  obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
  exact mem_un.mpr ⟨app sB n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hsub n hn x hxu⟩

private theorem ord_union_two {α β : V} (oα : Ord α) (oβ : Ord β) :
    Ord (un (up α β)) :=
  ord_un_of_ord_members fun y hy => by
    rcases mem_up.mp hy with rfl | rfl
    · exact oα
    · exact oβ

/-! ## Section 2: Local First-Order Formulas & Rank-Restriction Helpers -/

private def swapTop2 : {ι : Type} → Option (Option ι) → Option (Option ι)
  | _, none => some none
  | _, some none => none
  | _, some (some i) => some (some i)

private def Formula.rel2 : {ι : Type} → Formula ι → Formula (Option ι)
  | _, .mem a b => .mem (some a) (some b)
  | _, .eq a b => .eq (some a) (some b)
  | _, .neg φ => .neg φ.rel2
  | _, .and φ ψ => .and φ.rel2 ψ.rel2
  | _, .all φ => .all (.imp (.mem none (some none)) (φ.rel2.ren swapTop2))

private theorem sat_ren_local {M : V} {α β : Type} (φ : Formula α)
    (f : α → β) (v : β → V) :
    (φ.ren f).sat M v ↔ φ.sat M (v ∘ f) := by
  induction φ generalizing β with
  | mem _ _ => rfl
  | eq _ _ => rfl
  | neg φ ih => exact not_congr (ih f v)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ f v) (ih₂ f v)
  | all φ ih =>
    simp only [Formula.ren, Formula.sat]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    have heq : extendEnv v x ∘ Option.map f = extendEnv (v ∘ f) x := by
      funext a; cases a <;> rfl
    exact (ih (Option.map f) (extendEnv v x)).trans (by rw [heq])

private theorem sat_ex_local {M : V} {α : Type} (φ : Formula (Option α)) (env : α → V) :
    (Formula.ex φ).sat M env ↔ ∃ x, x ∈ M ∧ φ.sat M (extendEnv env x) := by
  unfold Formula.ex
  simp only [Formula.sat]
  constructor
  · intro h
    exact Classical.byContradiction fun hno =>
      h fun x hx hsat => hno ⟨x, hx, hsat⟩
  · rintro ⟨x, hx, hsat⟩ hall
    exact hall x hx hsat

private theorem Formula.sat_rel2 {M N : V} (hM : TransSet M) (hMN : M ∈ N) (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.rel2.sat N (extendEnv v M) ↔ φ.sat M v)
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel2 hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel2 hM hMN hN φ v hv) (Formula.sat_rel2 hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel2, Formula.sat, Formula.sat_imp]
      constructor
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := (sat_ren_local (M := N) φ.rel2 swapTop2 (extendEnv (extendEnv v M) x)).mp
          (h x hxN hxM)
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel2 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mp h1
      · intro h x _ hxM
        refine (sat_ren_local (M := N) φ.rel2 swapTop2 (extendEnv (extendEnv v M) x)).mpr ?_
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel2 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mpr (h x hxM)

private theorem UP_emb2_local {p : V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more (fun M i => p M i.1.2 i.2))
    {M N j x y : V} (hM : IsVModel M) (hN : IsVModel N) (ej : ElemEmb M N j)
    (hx : x ∈ M) (hy : y ∈ M) :
    p M x y ↔ p N (app j x) (app j y) := by
  let v : (Ctx.nil V).more.more.I → Fin 2 → V := fun i k =>
    match k with | ⟨0, _⟩ => i.1.2 | ⟨1, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, h1, rfl⟩)
    · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
    · rcases h1 with rfl | ⟨_, h2, _⟩
      · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
      · exact h2.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hiM : InM M (Γ := (Ctx.nil V).more.more) (((), x), y) :=
    ((InM.nil M ()).more hx).more hy
  have hiN : InM N (Γ := (Ctx.nil V).more.more) (((), app j x), app j y) :=
    ((InM.nil N ()).more (ej.1.app hx)).more (ej.1.app hy)
  have h1 := hφ M hM (((), x), y) hiM
  have h2 := hφ N hN (((), app j x), app j y) hiN
  have hvM : ∀ k, v (((), x), y) k ∈ M := fun k => match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy
  have h3 := ej.2 φ (v (((), x), y)) hvM
  have hfun : (fun k => app j (v (((), x), y) k)) = v (((), app j x), app j y) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

private theorem UP_emb3_local {p : V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more (fun M i => p M i.1.1.2 i.1.2 i.2))
    {M N j x y z : V} (hM : IsVModel M) (hN : IsVModel N) (ej : ElemEmb M N j)
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    p M x y z ↔ p N (app j x) (app j y) (app j z) := by
  let v : (Ctx.nil V).more.more.more.I → Fin 3 → V := fun i k =>
    match k with | ⟨0, _⟩ => i.1.1.2 | ⟨1, _⟩ => i.1.2 | ⟨2, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, h1, rfl⟩)
    · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
    · rcases h1 with rfl | ⟨_, h2, rfl⟩
      · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
      · rcases h2 with rfl | ⟨_, h3, _⟩
        · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
        · exact h3.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more) ((((), x), y), z) :=
    (((InM.nil M ()).more hx).more hy).more hz
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more) ((((), app j x), app j y), app j z) :=
    (((InM.nil N ()).more (ej.1.app hx)).more (ej.1.app hy)).more (ej.1.app hz)
  have h1 := hφ M hM ((((), x), y), z) hiM
  have h2 := hφ N hN ((((), app j x), app j y), app j z) hiN
  have hvM : ∀ k, v ((((), x), y), z) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz
  have h3 := ej.2 φ (v ((((), x), y), z)) hvM
  have hfun : (fun k => app j (v ((((), x), y), z) k)) =
      v ((((), app j x), app j y), app j z) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

private theorem elementary_restrict_fixed_rank {H r lam : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (olam : Ord lam) (hlamH : lam ∈ H) (hfix : app r lam = lam) :
    let r' := graph (vRank lam) (app r)
    Elementary (vRank lam) r' ∧ (∀ x, x ∈ vRank lam → app r' x = app r x) ∧
    app r (vRank lam) = vRank lam := by
  intro r'
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hM : TransSet (vRank H) := trans_vRank cH.ord
  have hlamM : lam ∈ vRank H := ord_mem_vRank cH.ord hlamH
  have hVlamM : vRank lam ∈ vRank H := vRank_mem_vRank cH.ord hlamH
  have hr_Vlam : app r (vRank lam) = vRank lam := by
    have h1 := (UP_emb2_local (UP.isVRankM UT.last.old .last) hMH hMH er.toElemEmb hlamM hVlamM).mp
      ((isVRankM_iff hMH olam hlamM hVlamM).mpr rfl)
    rw [hfix] at h1
    exact (isVRankM_iff hMH olam (hfix ▸ er.1.app hlamM) (er.1.app hVlamM)).mp h1
  have hr'_fun : IsFun r' (vRank lam) (vRank lam) := by
    refine isFun_graph (by definable) fun x hx => ?_
    have hxM : x ∈ vRank H := hM _ hVlamM x hx
    have hmem : app r x ∈ app r (vRank lam) := (er.toElemEmb.preserves hxM hVlamM).mp hx
    rwa [hr_Vlam] at hmem
  have happ : ∀ x, x ∈ vRank lam → app r' x = app r x :=
    fun _ hx => app_graph (by definable) hx
  have helem : ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ vRank lam) →
      (φ.sat (vRank lam) v ↔ φ.sat (vRank lam) (fun i => app r' (v i))) := by
    intro ι φ v hv
    have hL := Formula.sat_rel2 (trans_vRank olam) hVlamM hM φ v hv
    have hv' : ∀ i, app r' (v i) ∈ vRank lam := fun i => hr'_fun.app (hv i)
    have hR := Formula.sat_rel2 (trans_vRank olam) hVlamM hM φ (fun i => app r' (v i)) hv'
    have hvM : ∀ i, extendEnv v (vRank lam) i ∈ vRank H := fun
      | none => hVlamM
      | some i => hM _ hVlamM _ (hv i)
    have hmid := er.2 φ.rel2 (extendEnv v (vRank lam)) hvM
    have heq : (fun i => app r (extendEnv v (vRank lam) i)) =
        extendEnv (fun i => app r' (v i)) (vRank lam) := by
      funext i; cases i with
      | none => exact hr_Vlam
      | some j => exact (happ (v j) (hv j)).symm
    rw [heq] at hmid
    exact hL.symm.trans (hmid.trans hR)
  exact ⟨⟨hr'_fun, helem⟩, happ, hr_Vlam⟩

private theorem elementary_maps_succ {H r x : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hxH : x ∈ H) :
    app r (succ x) = succ (app r x) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hxM : x ∈ vRank H := ord_mem_vRank cH.ord hxH
  have hsxM : succ x ∈ vRank H := ord_mem_vRank cH.ord (cH.limit x hxH)
  exact (UP_emb2_local (p := fun _ a b => b = succ a)
    (UP.isSucc (fun _ hM => IsVModel.trans hM) UT.last.old .last)
    hMH hMH er.toElemEmb hxM hsxM).mp rfl

private theorem elementary_fixes_omega {H r : V} (cH : ClosedRank H) (er : Elementary (vRank H) r) :
    app r (omega V) = omega V := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact (UP.emb1 (C := IsVModel) (p := fun _ x => x = omega V)
    (UP.isOmega (fun _ hM => IsVModel.trans hM) .last) hMH hMH er.toElemEmb hωM).mp rfl

private theorem elementary_op_mem {H r a b c : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (ha : a ∈ vRank H) (hb : b ∈ vRank H) (hc : c ∈ vRank H) :
    op a b ∈ c ↔ op (app r a) (app r b) ∈ app r c :=
  UP_emb3_local (p := fun _ x y z => op x y ∈ z)
    (UP.opMem (fun _ hM => IsVModel.trans hM) UT.last.old.old UT.last.old .last)
    (Or.inl ⟨H, cH, rfl⟩) (Or.inl ⟨H, cH, rfl⟩) er.toElemEmb ha hb hc

private theorem up_mem_vRank_limit {lam x y : V} (hlim : IsLimitOrd lam)
    (hx : x ∈ vRank lam) (hy : y ∈ vRank lam) :
    up x y ∈ vRank lam := by
  have oL : Ord lam := hlim.1
  obtain ⟨α, hα, hxα⟩ := (mem_vRank_iff oL).mp hx
  obtain ⟨β, hβ, hyβ⟩ := (mem_vRank_iff oL).mp hy
  have hαβ : ∃ δ, δ ∈ lam ∧ x ⊆ vRank δ ∧ y ⊆ vRank δ := by
    rcases (oL.mem hα).trichotomy (oL.mem hβ) with hlt | heq | hgt
    · exact ⟨β, hβ, fun z hz => vRank_mono_mem (oL.mem hβ) hlt z (hxα z hz), hyβ⟩
    · exact ⟨α, hα, hxα, heq ▸ hyβ⟩
    · exact ⟨α, hα, hxα, fun z hz => vRank_mono_mem (oL.mem hα) hgt z (hyβ z hz)⟩
  obtain ⟨δ, hδ, hxδ, hyδ⟩ := hαβ
  have hsδ : succ δ ∈ lam := hlim.2.2 δ hδ
  have hssδ : succ (succ δ) ∈ lam := hlim.2.2 (succ δ) hsδ
  refine (mem_vRank_iff oL).mpr ⟨succ (succ δ), hssδ, fun z hz => ?_⟩
  rcases mem_up.mp hz with rfl | rfl
  · exact (mem_vRank_succ_iff (oL.mem hsδ)).mpr (fun t ht =>
      vRank_mono_mem (oL.mem hsδ) (self_mem_succ δ) t (hxδ t ht))
  · exact (mem_vRank_succ_iff (oL.mem hsδ)).mpr (fun t ht =>
      vRank_mono_mem (oL.mem hsδ) (self_mem_succ δ) t (hyδ t ht))

private theorem op_mem_vRank_limit {lam x y : V} (hlim : IsLimitOrd lam)
    (hx : x ∈ vRank lam) (hy : y ∈ vRank lam) :
    op x y ∈ vRank lam :=
  up_mem_vRank_limit hlim (up_mem_vRank_limit hlim hx hx) (up_mem_vRank_limit hlim hx hy)

private def isOrdFormula {α : Type} (x : α) : Formula α :=
  (Formula.all ((Formula.mem none (some x)).imp
    (Formula.all ((Formula.mem none (some none)).imp (Formula.mem none (some (some x))))))).and
  (Formula.all ((Formula.mem none (some x)).imp
    (Formula.all ((Formula.mem none (some none)).imp
      (Formula.all ((Formula.mem none (some none)).imp (Formula.mem none (some (some none)))))))))

private theorem isOrdFormula_sat {M : V} (hM : TransSet M)
    {α : Type} (x : α) (v : α → V) (hx : v x ∈ M) :
    (isOrdFormula x).sat M v ↔ Ord (v x) := by
  simp only [isOrdFormula, Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · rintro ⟨htr, hmem⟩
    refine ⟨?_, ?_⟩
    · intro a ha b hb
      have haM : a ∈ M := hM _ hx a ha
      have hbM : b ∈ M := hM _ haM b hb
      exact htr a haM ha b hbM hb
    · intro a ha b hb c hc
      have haM : a ∈ M := hM _ hx a ha
      have hbM : b ∈ M := hM _ haM b hb
      have hcM : c ∈ M := hM _ hbM c hc
      exact hmem a haM ha b hbM hb c hcM hc
  · intro ho
    refine ⟨?_, ?_⟩
    · intro a _ ha b _ hb
      exact ho.1 a ha b hb
    · intro a _ ha b _ hb c _ hc
      exact (ho.mem ha).1 b hb c hc

private def nonEmptyFormula {α : Type} (x : α) : Formula α :=
  Formula.ex (Formula.mem none (some x))

private theorem nonEmptyFormula_sat {M : V} (hM : TransSet M)
    {α : Type} (x : α) (v : α → V) (hx : v x ∈ M) :
    (nonEmptyFormula x).sat M v ↔ v x ≠ ∅ := by
  unfold nonEmptyFormula
  rw [sat_ex_local]
  simp only [Formula.sat, extendEnv]
  constructor
  · rintro ⟨z, _, hz⟩ h0
    rw [h0] at hz
    exact ZF.empty_ax z hz
  · intro hne
    refine Classical.byContradiction fun h => hne ?_
    apply ext
    intro z
    exact ⟨fun hz => (h ⟨z, hM _ hx z hz, hz⟩).elim, fun hz => (ZF.empty_ax z hz).elim⟩

private def isLimitOrdFormula {α : Type} (w : α) : Formula α :=
  (isOrdFormula w).and ((nonEmptyFormula w).and
    (Formula.all ((Formula.mem none (some w)).imp
      (Formula.ex ((Formula.mem none (some (some w))).and (Formula.mem (some none) none))))))

private theorem isLimitOrdFormula_sat {M : V} (hM : TransSet M)
    {α : Type} (w : α) (v : α → V) (hw : v w ∈ M) :
    (isLimitOrdFormula w).sat M v ↔ IsLimitOrd (v w) := by
  simp only [isLimitOrdFormula, Formula.sat, isOrdFormula_sat hM w v hw,
    nonEmptyFormula_sat hM w v hw, Formula.sat_imp, extendEnv]
  constructor
  · rintro ⟨ow, hne, hstep⟩
    have h0 : (∅ : V) ∈ v w := by
      have : ∃ z, z ∈ v w := Classical.byContradiction fun h =>
        hne (ext fun z => ⟨fun hz => (h ⟨z, hz⟩).elim, fun hz => (ZF.empty_ax z hz).elim⟩)
      obtain ⟨z, hz⟩ := this
      rcases ord_empty.trichotomy (ow.mem hz) with hlt | heq | hgt
      · exact ow.mem_trans hz hlt
      · exact heq ▸ hz
      · exact (ZF.empty_ax z hgt).elim
    refine ⟨ow, h0, fun y hy => ?_⟩
    obtain ⟨z, _, hzw, hyz⟩ := (sat_ex_local _ _).mp (hstep y (hM _ hw y hy) hy)
    have hsub : succ y ⊆ z := fun t ht => by
      rcases mem_succ.mp ht with ht | rfl
      · exact (ow.mem hzw).1 _ hyz t ht
      · exact hyz
    by_cases heq : succ y = z
    · exact heq ▸ hzw
    · exact ow.mem_trans hzw ((ow.mem hy).succ.mem_of_subset_ne (ow.mem hzw) hsub heq)
  · rintro ⟨ow, h0, hsucc⟩
    refine ⟨ow, neEmpty_of_mem h0, fun y _ hy => ?_⟩
    have hsy : succ y ∈ v w := hsucc y hy
    exact (sat_ex_local _ _).mpr ⟨succ y, hM _ hw _ hsy, hsy, self_mem_succ y⟩

private def isOpFormula {α : Type} (va vb vp : α) : Formula α :=
  .and (.ex (.and (.mem none (some vp))
    (.and (.mem (some va) none)
          (.all (.imp (.mem none (some none)) (.eq none (some (some va))))))))
  (.and (.ex (.and (.mem none (some vp))
    (.and (.mem (some va) none)
    (.and (.mem (some vb) none)
          (.all (.imp (.mem none (some none))
            (.or (.eq none (some (some va))) (.eq none (some (some vb))))))))))
  (.all (.imp (.mem none (some vp))
    (.or (.and (.mem (some va) none)
               (.all (.imp (.mem none (some none)) (.eq none (some (some va))))))
         (.and (.mem (some va) none)
         (.and (.mem (some vb) none)
               (.all (.imp (.mem none (some none))
                 (.or (.eq none (some (some va))) (.eq none (some (some vb))))))))))))

private theorem isOpFormula_sat {M : V} (hM : TransSet M) {α : Type} (va vb vp : α)
    (env : α → V) (_ha : env va ∈ M) (_hb : env vb ∈ M) (hp : env vp ∈ M) :
    (isOpFormula va vb vp).sat M env ↔ env vp = op (env va) (env vb) := by
  unfold isOpFormula
  constructor
  · rintro ⟨h1, h2, hz_all⟩
    obtain ⟨s1, _, hs1p, has1, hs1_all⟩ := (sat_ex_local _ _).mp h1
    obtain ⟨s2, _, hs2p, has2, hbs2, hs2_all⟩ := (sat_ex_local _ _).mp h2
    simp only [Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv] at hs1_all hs2_all hz_all
    have hs1_eq : s1 = up (env va) (env va) := ext fun t => by
      constructor
      · intro ht; exact mem_up.mpr (Or.inl (hs1_all t (hM _ (hM _ hp s1 hs1p) t ht) ht))
      · intro ht; rcases mem_up.mp ht with rfl | rfl <;> exact has1
    have hs2_eq : s2 = up (env va) (env vb) := ext fun t => by
      constructor
      · intro ht; exact mem_up.mpr (hs2_all t (hM _ (hM _ hp s2 hs2p) t ht) ht)
      · intro ht; rcases mem_up.mp ht with rfl | rfl <;> assumption
    exact ext fun z => by
      constructor
      · intro hz
        rcases hz_all z (hM _ hp z hz) hz with ⟨haz, hall⟩ | ⟨haz, hbz, hall⟩
        · refine mem_up.mpr (Or.inl (ext fun t => by
            constructor
            · intro ht; exact mem_up.mpr (Or.inl (hall t (hM _ (hM _ hp z hz) t ht) ht))
            · intro ht; rcases mem_up.mp ht with rfl | rfl <;> exact haz))
        · refine mem_up.mpr (Or.inr (ext fun t => by
            constructor
            · intro ht; exact mem_up.mpr (hall t (hM _ (hM _ hp z hz) t ht) ht)
            · intro ht; rcases mem_up.mp ht with rfl | rfl <;> assumption))
      · intro hz
        rcases mem_up.mp hz with rfl | rfl
        · exact hs1_eq ▸ hs1p
        · exact hs2_eq ▸ hs2p
  · intro heq
    refine ⟨(sat_ex_local _ _).mpr ⟨up (env va) (env va),
        hM _ hp _ (heq ▸ mem_up.mpr (Or.inl rfl)),
        ?_, ?_, ?_⟩,
      (sat_ex_local _ _).mpr ⟨up (env va) (env vb),
        hM _ hp _ (heq ▸ mem_up.mpr (Or.inr rfl)),
        ?_, ?_, ?_, ?_⟩,
      fun z _ hz => ?_⟩
    · simp only [Formula.sat, extendEnv]; exact heq ▸ mem_up.mpr (Or.inl rfl)
    · simp only [Formula.sat, extendEnv]; exact mem_up.mpr (Or.inl rfl)
    · simp only [Formula.sat, Formula.sat_imp, extendEnv]
      intro t _ ht; exact (mem_up.mp ht).elim id id
    · simp only [Formula.sat, extendEnv]; exact heq ▸ mem_up.mpr (Or.inr rfl)
    · simp only [Formula.sat, extendEnv]; exact mem_up.mpr (Or.inl rfl)
    · simp only [Formula.sat, extendEnv]; exact mem_up.mpr (Or.inr rfl)
    · simp only [Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv]
      intro t _ ht; exact mem_up.mp ht
    · simp only [Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv] at hz ⊢
      apply hz.2
      rcases mem_up.mp (heq ▸ hz.1) with rfl | rfl
      · exact Or.inl ⟨mem_up.mpr (Or.inl rfl), fun t _ ht => (mem_up.mp ht).elim id id⟩
      · exact Or.inr ⟨mem_up.mpr (Or.inl rfl), mem_up.mpr (Or.inr rfl), fun t _ ht => mem_up.mp ht⟩

private def isOpMemFormula {α : Type} (va vb ve : α) : Formula α :=
  .ex (.and (.mem none (some ve)) (isOpFormula (some va) (some vb) none))

private theorem isOpMemFormula_sat {M : V} (hM : TransSet M) {α : Type} (va vb ve : α)
    (env : α → V) (ha : env va ∈ M) (hb : env vb ∈ M) (he : env ve ∈ M) :
    (isOpMemFormula va vb ve).sat M env ↔ op (env va) (env vb) ∈ env ve := by
  unfold isOpMemFormula
  rw [sat_ex_local]
  constructor
  · rintro ⟨p, hpM, hpe, hpop⟩
    have := (isOpFormula_sat hM (some va) (some vb) none (extendEnv env p) ha hb hpM).mp hpop
    exact this ▸ hpe
  · intro hmem
    have hpM : op (env va) (env vb) ∈ M := hM _ he _ hmem
    exact ⟨op (env va) (env vb), hpM, hmem,
      (isOpFormula_sat hM (some va) (some vb) none (extendEnv env (op (env va) (env vb))) ha hb hpM).mpr rfl⟩

private def isCofOmegaSeqFormula {α : Type} (vf vlam vω : α) : Formula α :=
  .and (.all (.imp (.mem none (some vf))
    (.ex (.and (.mem none (some (some vω)))
      (.ex (.and (.mem none (some (some (some vlam))))
        (isOpFormula (some none) none (some (some none)))))))))
  (.and (.all (.imp (.mem none (some vω))
    (.ex (.and (.mem none (some (some vlam)))
      (.and (isOpMemFormula (some none) none (some (some vf)))
        (.all (.imp (.mem none (some (some (some vlam))))
          (.imp (isOpMemFormula (some (some none)) none (some (some (some vf))))
            (.eq none (some none))))))))))
  (.all (.imp (.mem none (some vlam))
    (.ex (.and (.mem none (some (some vω)))
      (.ex (.and (.mem none (some (some (some vlam))))
        (.and (isOpMemFormula (some none) none (some (some (some vf))))
          (.all (.imp (.mem none (some (some (some none))))
            (.mem none (some none))))))))))))

private theorem isCofOmegaSeqFormula_sat {M : V} (hM : TransSet M) {α : Type}
    (vf vlam vω : α) (env : α → V)
    (hf : env vf ∈ M) (hlam : env vlam ∈ M) (hω : env vω ∈ M) :
    (isCofOmegaSeqFormula vf vlam vω).sat M env ↔
      IsFun (env vf) (env vω) (env vlam) ∧
      ∀ β, β ∈ env vlam → ∃ n, n ∈ env vω ∧ β ⊆ app (env vf) n := by
  unfold isCofOmegaSeqFormula
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hmem_pair : ∀ z, z ∈ env vf → ∃ n y, n ∈ env vω ∧ y ∈ env vlam ∧ z = op n y := by
      intro z hz
      have hzM : z ∈ M := hM _ hf z hz
      have h1z := h1 z hzM
      simp only [Formula.sat_imp, Formula.sat, extendEnv] at h1z
      obtain ⟨n, hnM, hnω, h1n⟩ := (sat_ex_local _ _).mp (h1z hz)
      obtain ⟨y, hyM, hylam, hzop⟩ := (sat_ex_local _ _).mp h1n
      have heq := (isOpFormula_sat hM (some none) none (some (some none))
        (extendEnv (extendEnv (extendEnv env z) n) y) hnM hyM hzM).mp hzop
      exact ⟨n, y, hnω, hylam, heq⟩
    have htot : ∀ n, n ∈ env vω → ∃ y, y ∈ env vlam ∧ op n y ∈ env vf ∧
        ∀ y', y' ∈ env vlam → op n y' ∈ env vf → y' = y := by
      intro n hn
      have hnM : n ∈ M := hM _ hω n hn
      have h2n := h2 n hnM
      simp only [Formula.sat_imp, Formula.sat, extendEnv] at h2n
      obtain ⟨y, hyM, hylam, hny, huniq⟩ := (sat_ex_local _ _).mp (h2n hn)
      have hop : op n y ∈ env vf :=
        (isOpMemFormula_sat hM (some none) none (some (some vf))
          (extendEnv (extendEnv env n) y) hnM hyM hf).mp hny
      refine ⟨y, hylam, hop, fun y' hy'lam hny' => ?_⟩
      have hy'M : y' ∈ M := hM _ hlam y' hy'lam
      have h1' := huniq y' hy'M
      simp only [Formula.sat_imp, Formula.sat, extendEnv] at h1'
      have h2' := (isOpMemFormula_sat hM (some (some none)) none (some (some (some vf)))
        (extendEnv (extendEnv (extendEnv env n) y) y') hnM hy'M hf).mpr hny'
      exact h1' hy'lam h2'
    have hfun : IsFun (env vf) (env vω) (env vlam) := by
      have happ_val : ∀ n y₀, op n y₀ ∈ env vf →
          (∀ y', op n y' ∈ env vf → y' = y₀) → app (env vf) n = y₀ := by
        intro n y₀ hop₀ huniq₀
        exact desc_eq hop₀ huniq₀
      have hmem : ∀ z, z ∈ env vf → ∃ n, n ∈ env vω ∧ z = op n (app (env vf) n) := by
        intro z hz
        obtain ⟨n, y, hn, hy, rfl⟩ := hmem_pair z hz
        obtain ⟨y₀, _, hop₀, huniq₀⟩ := htot n hn
        have hy_eq : y = y₀ := huniq₀ y hy hz
        refine ⟨n, hn, ?_⟩
        rw [hy_eq]
        rw [happ_val n y₀ hop₀ (fun y' hny' => by
          obtain ⟨_, y'', _, hy''lam, heq⟩ := hmem_pair _ hny'
          have ⟨_, hye⟩ := op_inj heq
          exact huniq₀ y' (hye ▸ hy''lam) hny')]
      have happ : ∀ n, n ∈ env vω → app (env vf) n ∈ env vlam := by
        intro n hn
        obtain ⟨y₀, hy₀lam, hop₀, huniq₀⟩ := htot n hn
        rwa [happ_val n y₀ hop₀ (fun y' hny' => by
          obtain ⟨_, y'', _, hy''lam, heq⟩ := hmem_pair _ hny'
          have ⟨_, hye⟩ := op_inj heq
          exact huniq₀ y' (hye ▸ hy''lam) hny')]
      have hgraph : env vf = graph (env vω) (app (env vf)) := ext fun z => by
        constructor
        · intro hz
          obtain ⟨n, hn, rfl⟩ := hmem z hz
          exact (mem_graph (by definable)).mpr ⟨n, hn, rfl⟩
        · intro hz
          obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
          obtain ⟨y₀, _, hop₀, huniq₀⟩ := htot n hn
          rwa [happ_val n y₀ hop₀ (fun y' hny' => by
            obtain ⟨_, y'', _, hy''lam, heq⟩ := hmem_pair _ hny'
            have ⟨_, hye⟩ := op_inj heq
            exact huniq₀ y' (hye ▸ hy''lam) hny')]
      exact ⟨hgraph, happ⟩
    refine ⟨hfun, fun β hβ => ?_⟩
    have hβM : β ∈ M := hM _ hlam β hβ
    have h3β := h3 β hβM
    simp only [Formula.sat_imp, Formula.sat, extendEnv] at h3β
    obtain ⟨n, hnM, hnω, h3n⟩ := (sat_ex_local _ _).mp (h3β hβ)
    obtain ⟨y, hyM, _, hny, hsub⟩ := (sat_ex_local _ _).mp h3n
    have hop : op n y ∈ env vf :=
      (isOpMemFormula_sat hM (some none) none (some (some (some vf)))
        (extendEnv (extendEnv (extendEnv env β) n) y) hnM hyM hf).mp hny
    have hy_eq : y = app (env vf) n := (hfun.op_mem.mp hop).2
    refine ⟨n, hnω, fun t ht => ?_⟩
    rw [← hy_eq]
    have hst := hsub t (hM _ hβM t ht)
    simp only [Formula.sat_imp, Formula.sat, extendEnv] at hst
    exact hst ht
  · rintro ⟨hfun, hcof⟩
    refine ⟨fun z hzM => ?_, fun n hnM => ?_, fun β hβM => ?_⟩
    · simp only [Formula.sat_imp, Formula.sat, extendEnv]
      intro hz
      obtain ⟨n, hn, rfl⟩ := hfun.mem.mp hz
      have hnM : n ∈ M := hM _ hω n hn
      have hyM : app (env vf) n ∈ M := hM _ hlam _ (hfun.app hn)
      refine (sat_ex_local _ _).mpr ⟨n, hnM, hn, (sat_ex_local _ _).mpr ⟨app (env vf) n, hyM, hfun.app hn, ?_⟩⟩
      exact (isOpFormula_sat hM (some none) none (some (some none))
        (extendEnv (extendEnv (extendEnv env (op n (app (env vf) n))) n) (app (env vf) n)) hnM hyM hzM).mpr rfl
    · simp only [Formula.sat_imp, Formula.sat, extendEnv]
      intro hn
      have hyM : app (env vf) n ∈ M := hM _ hlam _ (hfun.app hn)
      refine (sat_ex_local _ _).mpr ⟨app (env vf) n, hyM, hfun.app hn,
        (isOpMemFormula_sat hM (some none) none (some (some vf))
          (extendEnv (extendEnv env n) (app (env vf) n)) hnM hyM hf).mpr (hfun.op_mem.mpr ⟨hn, rfl⟩),
        fun y' hy'M => ?_⟩
      simp only [Formula.sat_imp, Formula.sat, extendEnv]
      intro _ hny'
      have hop' : op n y' ∈ env vf :=
        (isOpMemFormula_sat hM (some (some none)) none (some (some (some vf)))
          (extendEnv (extendEnv (extendEnv env n) (app (env vf) n)) y') hnM hy'M hf).mp hny'
      exact (hfun.op_mem.mp hop').2
    · simp only [Formula.sat_imp, Formula.sat, extendEnv]
      intro hβ
      obtain ⟨n, hn, hsub⟩ := hcof β hβ
      have hnM : n ∈ M := hM _ hω n hn
      have hyM : app (env vf) n ∈ M := hM _ hlam _ (hfun.app hn)
      refine (sat_ex_local _ _).mpr ⟨n, hnM, hn, (sat_ex_local _ _).mpr ⟨app (env vf) n, hyM, hfun.app hn,
        (isOpMemFormula_sat hM (some none) none (some (some (some vf)))
          (extendEnv (extendEnv (extendEnv env β) n) (app (env vf) n)) hnM hyM hf).mpr (hfun.op_mem.mpr ⟨hn, rfl⟩),
        fun t _ => ?_⟩⟩
      simp only [Formula.sat_imp, Formula.sat, extendEnv]
      exact fun ht => hsub t ht

private theorem cofSeq_nonempty {H r₀ γ lam1 : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (olam1 : Ord lam1) (hlim1 : IsLimitOrd lam1) (hlam1H : lam1 ∈ H) (hfixlam1 : app r₀ lam1 = lam1)
    (hω_sub_lam1 : omega V ⊆ lam1)
    (hγ_lt : γ ∈ app r₀ γ) (hγ_lam1 : γ ∈ lam1)
    (hlam1_eq : lam1 = un (repl (omega V) (app (omegaRec γ (app r₀))))) :
    ∃ seqG, seqG ∈ vRank (succ lam1) ∧ IsFun seqG (omega V) lam1 ∧
      ∀ β, β ∈ lam1 → ∃ n, n ∈ omega V ∧ β ⊆ app seqG n := by
  have oH : Ord H := cH.ord
  have hlam1M : lam1 ∈ vRank H := ord_mem_vRank oH hlam1H
  let seq := omegaRec γ (app r₀)
  have hseq_zero : app seq ∅ = γ := omegaRec_zero (by definable)
  have hseq_succ : ∀ n, n ∈ omega V → app seq (succ n) = app r₀ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hseq_in_lam1 : ∀ n, n ∈ omega V →
      Ord (app seq n) ∧ app seq n ∈ lam1 ∧ app seq n ∈ app seq (succ n) := by
    refine omega_induction
      (fun n => Ord (app seq n) ∧ app seq n ∈ lam1 ∧ app seq n ∈ app seq (succ n))
      (by definable) ?_ ?_
    · rw [hseq_zero, hseq_succ ∅ empty_mem_omega, hseq_zero]
      exact ⟨olam1.mem hγ_lam1, hγ_lam1, hγ_lt⟩
    · intro n hn ih
      have hsn_eq : app seq (succ n) = app r₀ (app seq n) := hseq_succ n hn
      have hnM : app seq n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hlam1H ih.2.1)
      have hsn_lam1 : app seq (succ n) ∈ lam1 := by
        rw [hsn_eq, ← hfixlam1]
        exact (er₀.toElemEmb.preserves hnM hlam1M).mp ih.2.1
      have hsnM : app seq (succ n) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hlam1H hsn_lam1)
      have hssn_eq : app seq (succ (succ n)) = app r₀ (app seq (succ n)) :=
        hseq_succ (succ n) ((omega_least V).1.2 n hn)
      have hstep : app seq (succ n) ∈ app seq (succ (succ n)) := by
        rw [hssn_eq, hsn_eq]
        have h1 := (er₀.toElemEmb.preserves hnM hsnM).mp ih.2.2
        rwa [hsn_eq] at h1
      exact ⟨olam1.mem hsn_lam1, hsn_lam1, hstep⟩
  let seqG := graph (omega V) (app seq)
  have hseqG_fun : IsFun seqG (omega V) lam1 :=
    isFun_graph (by definable) (fun n hn => (hseq_in_lam1 n hn).2.1)
  have hseqG_mem_vs : seqG ∈ vRank (succ lam1) :=
    (mem_vRank_succ_iff olam1).mpr fun z hz => by
      obtain ⟨n, hn, rfl⟩ := hseqG_fun.mem.mp hz
      exact op_mem_vRank_limit hlim1
        (ord_mem_vRank olam1 (hω_sub_lam1 n hn))
        (ord_mem_vRank olam1 (hseqG_fun.app hn))
  have hseqG_cof : ∀ β, β ∈ lam1 → ∃ n, n ∈ omega V ∧ β ⊆ app seqG n := by
    intro β hβ
    rw [hlam1_eq] at hβ
    obtain ⟨u, hu, hβu⟩ := mem_un.mp hβ
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
    refine ⟨n, hn, ?_⟩
    rw [app_graph (by definable) hn]
    exact fun t ht => (hseq_in_lam1 n hn).1.1 _ hβu t ht
  exact ⟨seqG, hseqG_mem_vs, hseqG_fun, hseqG_cof⟩

/-! ## Section 3: Theorem 1 — Transfinite Limit `V_{λ₁+ω} ≺ V_{λ₁+ω}` -/

/-- **Theorem 1 (`extendible_intI3_forces_Vlam1_plus_omega_elem`)**:
Under choiceless `Extendible(κ) + IsIntElem(V_κ, q)`, for every ordinal `β`, there exist
`H, r₀, c₀, γ` with `ClosedRank H`, `β ∈ H`, `Elementary (vRank H) r₀`, `κ < γ < λ₁ ≤ ketonenSup κ`
such that `lam1PlusOmega lam1` (`= λ₁ + ω`) is a limit ordinal in `H` strictly above `λ₁`,
fixed by `r₀`, and the restriction `rw := graph (vRank (lam1PlusOmega lam1)) (app r₀)` is an
elementary embedding **`V_{λ₁+ω} ≺ V_{λ₁+ω}`** fixing `κ` and `lam1`, with lower critical point
`c₀ ∈ κ` and upper critical point `γ ∈ (κ, lam1)`. -/
theorem extendible_intI3_forces_Vlam1_plus_omega_elem {κ q c β : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (oβ : Ord β) :
    ∃ H r₀ c₀ γ,
      ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
      Elementary (vRank H) r₀ ∧
      app r₀ κ = κ ∧ app r₀ (ketonenSup κ) = ketonenSup κ ∧
      CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
      κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) ∧
      let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
      let lam1w := lam1PlusOmega lam1
      let rw := graph (vRank lam1w) (app r₀)
      Ord lam1 ∧ IsLimitOrd lam1 ∧ κ ∈ lam1 ∧ lam1 ⊆ ketonenSup κ ∧ lam1 ∈ H ∧
      γ ∈ lam1 ∧ app r₀ lam1 = lam1 ∧
      Ord lam1w ∧ IsLimitOrd lam1w ∧ lam1 ∈ lam1w ∧ lam1w ∈ H ∧
      app r₀ lam1w = lam1w ∧
      Elementary (vRank lam1w) rw ∧
      app rw κ = κ ∧ app rw lam1 = lam1 ∧
      CriticalAt rw c₀ ∧
      γ ∈ app rw γ ∧
      (∀ α, κ ∈ α → α ∈ γ → app rw α = α) := by
  -- First obtain `Ord (ketonenSup κ)` from one invocation of Wave 80.
  obtain ⟨H0, _, _, _, cH0, _, hKS0, _⟩ :=
    extendible_intI3_forces_Vlam1_plus_one_and_plus_two_elem he hq cqc hcκ oβ
  have oKS : Ord (ketonenSup κ) := cH0.ord.mem hKS0
  have hKSw_ord : Ord (lam1PlusOmega (ketonenSup κ)) := (lam1PlusOmega_props oKS).1
  let β' := un (up β (succ (lam1PlusOmega (ketonenSup κ))))
  have oβ' : Ord β' := ord_union_two oβ hKSw_ord.succ
  obtain ⟨H, r₀, c₀, γ, cH, hβ'H, hKSH, er₀, hfixκ, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    olam1, hlim1, hκlam1, hlam1KS, hlam1H, hγlam1, hfixlam1,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    extendible_intI3_forces_Vlam1_plus_one_and_plus_two_elem he hq cqc hcκ oβ'
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hβ_sub : β ⊆ β' := fun x hx => mem_un.mpr ⟨β, mem_up.mpr (Or.inl rfl), hx⟩
  have hβH : β ∈ H := by
    by_cases heq : β = β'
    · exact heq ▸ hβ'H
    · exact oH.mem_trans hβ'H (oβ.mem_of_subset_ne oβ' hβ_sub heq)
  have hKSw_in_β' : lam1PlusOmega (ketonenSup κ) ∈ β' :=
    mem_un.mpr ⟨succ (lam1PlusOmega (ketonenSup κ)), mem_up.mpr (Or.inr rfl), self_mem_succ _⟩
  have hKSwH : lam1PlusOmega (ketonenSup κ) ∈ H := oH.mem_trans hβ'H hKSw_in_β'
  let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
  let lam1w := lam1PlusOmega lam1
  obtain ⟨olam1w, hlim1w, hlam1_mem_lam1w, hleast_w⟩ := lam1PlusOmega_props olam1
  have hlam1w_sub : lam1w ⊆ lam1PlusOmega (ketonenSup κ) :=
    lam1PlusOmega_mono olam1 oKS hlam1KS
  have hlam1wH : lam1w ∈ H := by
    by_cases heq : lam1w = lam1PlusOmega (ketonenSup κ)
    · exact heq ▸ hKSwH
    · exact oH.mem_trans hKSwH (olam1w.mem_of_subset_ne hKSw_ord hlam1w_sub heq)
  -- `lam1w` is the unique least limit ordinal strictly greater than `lam1`, so `app r₀ lam1w = lam1w`.
  have hlam1M : lam1 ∈ vRank H := ord_mem_vRank oH hlam1H
  have hlam1wM : lam1w ∈ vRank H := ord_mem_vRank oH hlam1wH
  let env : Fin 2 → V := fun | ⟨0, _⟩ => lam1w | ⟨1, _⟩ => lam1
  let φLeastLim : Formula (Fin 2) :=
    .and (isLimitOrdFormula (0 : Fin 2))
      (.and (.mem (1 : Fin 2) (0 : Fin 2))
        (.all (.imp (.mem none (some (0 : Fin 2)))
          (.neg (.and (isLimitOrdFormula none) (.mem (some (1 : Fin 2)) none))))))
  have hsrc : φLeastLim.sat (vRank H) env := by
    refine ⟨(isLimitOrdFormula_sat hTH (0 : Fin 2) env hlam1wM).mpr hlim1w,
      hlam1_mem_lam1w, fun μ hμM => ?_⟩
    simp only [Formula.sat_imp, Formula.sat, extendEnv]
    rintro hμ_in ⟨hμlim, hlam_μ⟩
    have hlimμ : IsLimitOrd μ :=
      (isLimitOrdFormula_sat hTH none (extendEnv env μ) hμM).mp hμlim
    have hsub := hleast_w μ hlimμ.1 hlam_μ hlimμ
    exact mem_not_self μ (hsub μ hμ_in)
  have himg := (er₀.2 φLeastLim env (fun | ⟨0, _⟩ => hlam1wM | ⟨1, _⟩ => hlam1M)).mp hsrc
  let envImg : Fin 2 → V := fun | ⟨0, _⟩ => app r₀ lam1w | ⟨1, _⟩ => lam1
  have henv_eq : (fun i : Fin 2 => app r₀ (env i)) = envImg := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact hfixlam1
  rw [henv_eq] at himg
  have hrlwM : app r₀ lam1w ∈ vRank H := er₀.1.app hlam1wM
  have hlim_rlw : IsLimitOrd (app r₀ lam1w) :=
    (isLimitOrdFormula_sat hTH (0 : Fin 2) envImg hrlwM).mp himg.1
  have hlam1_rlw : lam1 ∈ app r₀ lam1w := himg.2.1
  have hfix_lam1w : app r₀ lam1w = lam1w := by
    rcases olam1w.trichotomy hlim_rlw.1 with hlt | heq | hgt
    · have hnot := himg.2.2 lam1w hlam1wM
      simp only [Formula.sat_imp, Formula.sat, extendEnv] at hnot
      exact (hnot hlt ⟨(isLimitOrdFormula_sat hTH none (extendEnv envImg lam1w) hlam1wM).mpr hlim1w,
        hlam1_mem_lam1w⟩).elim
    · exact heq.symm
    · have hsub := hleast_w (app r₀ lam1w) hlim_rlw.1 hlam1_rlw hlim_rlw
      exact (mem_not_self (app r₀ lam1w) (hsub _ hgt)).elim
  -- Restrict `r₀` to `vRank lam1w`.
  let rw := graph (vRank lam1w) (app r₀)
  obtain ⟨erw, happw, _⟩ := elementary_restrict_fixed_rank cH er₀ olam1w hlam1wH hfix_lam1w
  have hκ_w : κ ∈ lam1w := olam1w.mem_trans hlam1_mem_lam1w hκlam1
  have hγ_w : γ ∈ lam1w := olam1w.mem_trans hlam1_mem_lam1w hγlam1
  have hc0_w : c₀ ∈ lam1w := olam1w.mem_trans hκ_w hc₀κ
  exact ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    olam1, hlim1, hκlam1, hlam1KS, hlam1H, hγlam1, hfixlam1,
    olam1w, hlim1w, hlam1_mem_lam1w, hlam1wH, hfix_lam1w, erw,
    by rw [happw κ (ord_mem_vRank olam1w hκ_w)]; exact hfixκ,
    by rw [happw lam1 (ord_mem_vRank olam1w hlam1_mem_lam1w)]; exact hfixlam1,
    ⟨cr₀.1,
      by rw [happw c₀ (ord_mem_vRank olam1w hc0_w)]; exact cr₀.2.1,
      fun x hx => by
        rw [happw x (ord_mem_vRank olam1w (olam1w.mem_trans hc0_w hx))]
        exact cr₀.2.2 x hx⟩,
    by rw [happw γ (ord_mem_vRank olam1w hγ_w)]; exact hγlt,
    fun α hκα hαγ => by
      rw [happw α (ord_mem_vRank olam1w (olam1w.mem_trans hγ_w hαγ))]
      exact hbtw_fix α hκα hαγ⟩

/-! ## Section 4: Theorem 2 — No `r₀`-Fixed Surjection from Any Ordinal onto `V_{λ₁+1}` -/

/-- **Theorem 2 (`no_extendible_intI3_with_r0_fixed_surjection_from_ord_onto_Vlam1_plus_one`, `⊢ False`)**:
Strictly strengthens Wave 81's no-fixed-well-ordering theorem: **NO** `r₀`-fixed surjection
`s ∈ vRank H` from **any** ordinal `α ∈ H` onto `vRank (succ lam1)` can exist (`⊢ False`). -/
theorem no_extendible_intI3_with_r0_fixed_surjection_from_ord_onto_Vlam1_plus_one
    {H r₀ γ lam1 α s : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (olam1 : Ord lam1) (hlim1 : IsLimitOrd lam1) (hlam1H : lam1 ∈ H) (hfixlam1 : app r₀ lam1 = lam1)
    (hω_sub_lam1 : omega V ⊆ lam1)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ) (hγ_lam1 : γ ∈ lam1)
    (hlam1_eq : lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))))
    (oα : Ord α) (hαH : α ∈ H)
    (hsM : s ∈ vRank H) (hfixs : app r₀ s = s)
    (hsfun : IsFun s α (vRank (succ lam1)))
    (hssurj : ∀ y, y ∈ vRank (succ lam1) → ∃ ξ, ξ ∈ α ∧ app s ξ = y) :
    False := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hslam1H : succ lam1 ∈ H := cH.limit lam1 hlam1H
  have hVslam1M : vRank (succ lam1) ∈ vRank H := vRank_mem_vRank oH hslam1H
  have hlam1M : lam1 ∈ vRank H := ord_mem_vRank oH hlam1H
  have hωM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elementary_fixes_omega cH er₀
  -- Nonemptiness of `CofSeq(lam1) ⊆ vRank (succ lam1)`.
  obtain ⟨seqG, hseqG_vs, hseqG_fun, hseqG_cof⟩ :=
    cofSeq_nonempty cH er₀ olam1 hlim1 hlam1H hfixlam1 hω_sub_lam1 hγ_lt hγ_lam1 hlam1_eq
  -- Nonempty subset `{ξ ∈ α | app s ξ ∈ CofSeq(lam1)}` of the ordinal `α`.
  let S : V := sep α (fun ξ =>
    IsFun (app s ξ) (omega V) lam1 ∧ ∀ β, β ∈ lam1 → ∃ n, n ∈ omega V ∧ β ⊆ app (app s ξ) n)
  have hS_sub : S ⊆ α := fun x hx => ((mem_sep (by definable)).mp hx).1
  have hS_ne : S ≠ ∅ := by
    obtain ⟨ξ, hξα, hξeq⟩ := hssurj seqG hseqG_vs
    refine neEmpty_of_mem ((mem_sep (by definable)).mpr ⟨hξα, ?_, ?_⟩)
    · rw [hξeq]; exact hseqG_fun
    · rw [hξeq]; exact hseqG_cof
  obtain ⟨ξ₀, hξ₀S, hξ₀min⟩ := oα.minimal hS_sub hS_ne
  obtain ⟨hξ₀α, hξ₀fun, hξ₀cof⟩ := (mem_sep (by definable)).mp hξ₀S
  have hξ₀M : ξ₀ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hαH hξ₀α)
  have hfstar_vs : app s ξ₀ ∈ vRank (succ lam1) := hsfun.app hξ₀α
  have hfstar_M : app s ξ₀ ∈ vRank H := hTH _ hVslam1M _ hfstar_vs
  -- Express "`ξ` is the least ordinal with `∃ f, op ξ f ∈ s ∧ isCofOmegaSeq f lam1 ω`" in `vRank H`.
  let env : Fin 4 → V := fun | ⟨0, _⟩ => ξ₀ | ⟨1, _⟩ => s | ⟨2, _⟩ => lam1 | ⟨3, _⟩ => omega V
  let φLeastOrd : Formula (Fin 4) :=
    .and (isOrdFormula (0 : Fin 4))
      (.and (.ex (.and (isOpMemFormula (some (0 : Fin 4)) none (some (1 : Fin 4)))
                       (isCofOmegaSeqFormula none (some (2 : Fin 4)) (some (3 : Fin 4)))))
        (.all (.imp (.mem none (some (0 : Fin 4)))
          (.all (.imp (isOpMemFormula (some none) none (some (some (1 : Fin 4))))
            (.neg (isCofOmegaSeqFormula none (some (some (2 : Fin 4))) (some (some (3 : Fin 4))))))))))
  have hsrc : φLeastOrd.sat (vRank H) env := by
    refine ⟨(isOrdFormula_sat hTH (0 : Fin 4) env hξ₀M).mpr (oα.mem hξ₀α),
      (sat_ex_local _ _).mpr ⟨app s ξ₀, hfstar_M,
        (isOpMemFormula_sat hTH (some (0 : Fin 4)) none (some (1 : Fin 4))
          (extendEnv env (app s ξ₀)) hξ₀M hfstar_M hsM).mpr (hsfun.op_mem.mpr ⟨hξ₀α, rfl⟩),
        (isCofOmegaSeqFormula_sat hTH none (some (2 : Fin 4)) (some (3 : Fin 4))
          (extendEnv env (app s ξ₀)) hfstar_M hlam1M hωM).mpr ⟨hξ₀fun, hξ₀cof⟩⟩,
      fun η hηM => ?_⟩
    simp only [Formula.sat_imp, Formula.sat, extendEnv]
    intro hηξ₀ g hgM hηg hgcof
    have hηα : η ∈ α := oα.mem_trans hξ₀α hηξ₀
    have hop : op η g ∈ s :=
      (isOpMemFormula_sat hTH (some none) none (some (some (1 : Fin 4)))
        (extendEnv (extendEnv env η) g) hηM hgM hsM).mp hηg
    have hgeq : g = app s η := (hsfun.op_mem.mp hop).2
    have ⟨hgfun, hgcof'⟩ := (isCofOmegaSeqFormula_sat hTH none (some (some (2 : Fin 4)))
      (some (some (3 : Fin 4))) (extendEnv (extendEnv env η) g) hgM hlam1M hωM).mp hgcof
    have hηS : η ∈ S := (mem_sep (by definable)).mpr ⟨hηα, hgeq ▸ hgfun, hgeq ▸ hgcof'⟩
    exact mem_not_self η (hξ₀min η hηS η hηξ₀)
  have himg := (er₀.2 φLeastOrd env (fun
    | ⟨0, _⟩ => hξ₀M | ⟨1, _⟩ => hsM | ⟨2, _⟩ => hlam1M | ⟨3, _⟩ => hωM)).mp hsrc
  let envImg : Fin 4 → V :=
    fun | ⟨0, _⟩ => app r₀ ξ₀ | ⟨1, _⟩ => s | ⟨2, _⟩ => lam1 | ⟨3, _⟩ => omega V
  have henv_eq : (fun i : Fin 4 => app r₀ (env i)) = envImg := by
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact hfixs
    | ⟨2, _⟩ => exact hfixlam1
    | ⟨3, _⟩ => exact hfixω
  rw [henv_eq] at himg
  have hrξ₀M : app r₀ ξ₀ ∈ vRank H := er₀.1.app hξ₀M
  have horξ₀ : Ord (app r₀ ξ₀) :=
    (isOrdFormula_sat hTH (0 : Fin 4) envImg hrξ₀M).mp himg.1
  have hfixξ₀ : app r₀ ξ₀ = ξ₀ := by
    rcases (oα.mem hξ₀α).trichotomy horξ₀ with hlt | heq | hgt
    · have hnot := himg.2.2 ξ₀ hξ₀M
      simp only [Formula.sat_imp, Formula.sat, extendEnv] at hnot
      exact (hnot hlt (app s ξ₀) hfstar_M
        ((isOpMemFormula_sat hTH (some none) none (some (some (1 : Fin 4)))
          (extendEnv (extendEnv envImg ξ₀) (app s ξ₀)) hξ₀M hfstar_M hsM).mpr
            (hsfun.op_mem.mpr ⟨hξ₀α, rfl⟩))
        ((isCofOmegaSeqFormula_sat hTH none (some (some (2 : Fin 4)))
          (some (some (3 : Fin 4))) (extendEnv (extendEnv envImg ξ₀) (app s ξ₀))
          hfstar_M hlam1M hωM).mpr ⟨hξ₀fun, hξ₀cof⟩)).elim
    · exact heq.symm
    · obtain ⟨g, hgM, hηg, hgcof⟩ := (sat_ex_local _ _).mp himg.2.1
      have hop : op (app r₀ ξ₀) g ∈ s :=
        (isOpMemFormula_sat hTH (some (0 : Fin 4)) none (some (1 : Fin 4))
          (extendEnv envImg g) hrξ₀M hgM hsM).mp hηg
      have hgeq : g = app s (app r₀ ξ₀) := (hsfun.op_mem.mp hop).2
      have ⟨hgfun, hgcof'⟩ := (isCofOmegaSeqFormula_sat hTH none (some (2 : Fin 4))
        (some (3 : Fin 4)) (extendEnv envImg g) hgM hlam1M hωM).mp hgcof
      have hS_in : app r₀ ξ₀ ∈ S :=
        (mem_sep (by definable)).mpr ⟨oα.mem_trans hξ₀α hgt, hgeq ▸ hgfun, hgeq ▸ hgcof'⟩
      exact (mem_not_self (app r₀ ξ₀) (hξ₀min (app r₀ ξ₀) hS_in _ hgt)).elim
  -- Therefore `f* := app s ξ₀` is fixed by `r₀`, contradicting Wave 81 Theorem 2.
  have hop_img : op (app r₀ ξ₀) (app r₀ (app s ξ₀)) ∈ app r₀ s :=
    (elementary_op_mem cH er₀ hξ₀M hfstar_M hsM).mp (hsfun.op_mem.mpr ⟨hξ₀α, rfl⟩)
  rw [hfixξ₀, hfixs] at hop_img
  have hfix_fstar : app r₀ (app s ξ₀) = app s ξ₀ := (hsfun.op_mem.mp hop_img).2
  exact no_extendible_intI3_with_any_r0_fixed_cofinal_omega_seq_in_lam1
    cH er₀ hγH hγ_lt hfstar_M hfix_fstar (hlam1_eq ▸ hξ₀fun) (hlam1_eq ▸ hξ₀cof)

/-! ## Section 5: Theorem 3 — No `r₀`-Fixed Choice Function on `V_{λ₁+1}` -/

/-- **Theorem 3 (`no_extendible_intI3_with_r0_fixed_choice_fn_on_Vlam1_plus_one`, `⊢ False`)**:
**NO** `r₀`-fixed choice function `C ∈ vRank H` on nonempty subsets of `vRank (succ lam1)`
can exist (`⊢ False`). -/
theorem no_extendible_intI3_with_r0_fixed_choice_fn_on_Vlam1_plus_one
    {H r₀ γ lam1 C : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (olam1 : Ord lam1) (hlim1 : IsLimitOrd lam1) (hlam1H : lam1 ∈ H) (hfixlam1 : app r₀ lam1 = lam1)
    (hω_sub_lam1 : omega V ⊆ lam1)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ) (hγ_lam1 : γ ∈ lam1)
    (hlam1_eq : lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))))
    (hCM : C ∈ vRank H) (hfixC : app r₀ C = C)
    (hCfun : IsFun C (pow (vRank (succ lam1))) (vRank (succ lam1)))
    (hCchoice : ∀ X, X ∈ pow (vRank (succ lam1)) → (∃ y, y ∈ X) → app C X ∈ X) :
    False := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hslam1H : succ lam1 ∈ H := cH.limit lam1 hlam1H
  have hsslam1H : succ (succ lam1) ∈ H := cH.limit (succ lam1) hslam1H
  have hVslam1M : vRank (succ lam1) ∈ vRank H := vRank_mem_vRank oH hslam1H
  have hlam1M : lam1 ∈ vRank H := ord_mem_vRank oH hlam1H
  have hωM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elementary_fixes_omega cH er₀
  have hfix_slam1 : app r₀ (succ lam1) = succ lam1 := by
    rw [elementary_maps_succ cH er₀ hlam1H, hfixlam1]
  obtain ⟨_, _, hfix_Vslam1⟩ :=
    elementary_restrict_fixed_rank cH er₀ olam1.succ hslam1H hfix_slam1
  -- Form `X := CofSeq(lam1) ∈ pow (vRank (succ lam1)) ⊆ vRank (succ (succ lam1)) ⊆ vRank H`.
  let X : V := sep (vRank (succ lam1)) (fun f =>
    IsFun f (omega V) lam1 ∧ ∀ β, β ∈ lam1 → ∃ n, n ∈ omega V ∧ β ⊆ app f n)
  have hX_pow : X ∈ pow (vRank (succ lam1)) :=
    mem_pow.mpr (fun _ hf => ((mem_sep (by definable)).mp hf).1)
  have hX_M : X ∈ vRank H :=
    hTH _ (vRank_mem_vRank oH hsslam1H) X
      ((mem_vRank_succ_iff olam1.succ).mpr (mem_pow.mp hX_pow))
  obtain ⟨seqG, hseqG_vs, hseqG_fun, hseqG_cof⟩ :=
    cofSeq_nonempty cH er₀ olam1 hlim1 hlam1H hfixlam1 hω_sub_lam1 hγ_lt hγ_lam1 hlam1_eq
  have hX_ne : ∃ y, y ∈ X := ⟨seqG, (mem_sep (by definable)).mpr ⟨hseqG_vs, hseqG_fun, hseqG_cof⟩⟩
  -- `X` is uniquely defined in `vRank H` from `(vRank (succ lam1), lam1, omega V)`, hence `app r₀ X = X`.
  let env : Fin 4 → V :=
    fun | ⟨0, _⟩ => X | ⟨1, _⟩ => vRank (succ lam1) | ⟨2, _⟩ => lam1 | ⟨3, _⟩ => omega V
  let φDefX : Formula (Fin 4) :=
    .all (.and (.imp (.mem none (some (0 : Fin 4)))
                     (.and (.mem none (some (1 : Fin 4)))
                           (isCofOmegaSeqFormula none (some (2 : Fin 4)) (some (3 : Fin 4)))))
               (.imp (.and (.mem none (some (1 : Fin 4)))
                           (isCofOmegaSeqFormula none (some (2 : Fin 4)) (some (3 : Fin 4))))
                     (.mem none (some (0 : Fin 4)))))
  have hsrc : φDefX.sat (vRank H) env := fun f hfM => by
    simp only [Formula.sat, Formula.sat_imp, extendEnv]
    constructor
    · intro hfX
      obtain ⟨hfvs, hffun, hfcof⟩ := (mem_sep (by definable)).mp hfX
      exact ⟨hfvs, (isCofOmegaSeqFormula_sat hTH none (some (2 : Fin 4)) (some (3 : Fin 4))
        (extendEnv env f) hfM hlam1M hωM).mpr ⟨hffun, hfcof⟩⟩
    · rintro ⟨hfvs, hfcof⟩
      exact (mem_sep (by definable)).mpr ⟨hfvs,
        (isCofOmegaSeqFormula_sat hTH none (some (2 : Fin 4)) (some (3 : Fin 4))
          (extendEnv env f) hfM hlam1M hωM).mp hfcof⟩
  have himg := (er₀.2 φDefX env (fun
    | ⟨0, _⟩ => hX_M | ⟨1, _⟩ => hVslam1M | ⟨2, _⟩ => hlam1M | ⟨3, _⟩ => hωM)).mp hsrc
  let envImg : Fin 4 → V :=
    fun | ⟨0, _⟩ => app r₀ X | ⟨1, _⟩ => vRank (succ lam1) | ⟨2, _⟩ => lam1 | ⟨3, _⟩ => omega V
  have henv_eq : (fun i : Fin 4 => app r₀ (env i)) = envImg := by
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact hfix_Vslam1
    | ⟨2, _⟩ => exact hfixlam1
    | ⟨3, _⟩ => exact hfixω
  rw [henv_eq] at himg
  have hfixX : app r₀ X = X := ext fun f => by
    constructor
    · intro hf
      have hfM : f ∈ vRank H := hTH _ (er₀.1.app hX_M) f hf
      have hi := himg f hfM
      simp only [Formula.sat, Formula.sat_imp, extendEnv] at hi
      have h1 := hi.1 hf
      exact (mem_sep (by definable)).mpr ⟨h1.1,
        (isCofOmegaSeqFormula_sat hTH none (some (2 : Fin 4)) (some (3 : Fin 4))
          (extendEnv envImg f) hfM hlam1M hωM).mp h1.2⟩
    · intro hf
      have hfM : f ∈ vRank H := hTH _ hX_M f hf
      obtain ⟨hfvs, hffun, hfcof⟩ := (mem_sep (by definable)).mp hf
      have hi := himg f hfM
      simp only [Formula.sat, Formula.sat_imp, extendEnv] at hi
      exact hi.2 ⟨hfvs,
        (isCofOmegaSeqFormula_sat hTH none (some (2 : Fin 4)) (some (3 : Fin 4))
          (extendEnv envImg f) hfM hlam1M hωM).mpr ⟨hffun, hfcof⟩⟩
  -- Apply `C` to `X` to obtain an `r₀`-fixed `f* ∈ CofSeq(lam1)`.
  have hfstar_X : app C X ∈ X := hCchoice X hX_pow hX_ne
  obtain ⟨hfstar_vs, hfstar_fun, hfstar_cof⟩ := (mem_sep (by definable)).mp hfstar_X
  have hfstar_M : app C X ∈ vRank H := hTH _ hVslam1M _ hfstar_vs
  have hop_img : op (app r₀ X) (app r₀ (app C X)) ∈ app r₀ C :=
    (elementary_op_mem cH er₀ hX_M hfstar_M hCM).mp (hCfun.op_mem.mpr ⟨hX_pow, rfl⟩)
  rw [hfixX, hfixC] at hop_img
  have hfix_fstar : app r₀ (app C X) = app C X := (hCfun.op_mem.mp hop_img).2
  exact no_extendible_intI3_with_any_r0_fixed_cofinal_omega_seq_in_lam1
    cH er₀ hγH hγ_lt hfstar_M hfix_fstar (hlam1_eq ▸ hfstar_fun) (hlam1_eq ▸ hfstar_cof)

/-! ## Section 6: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.extendible_intI3_forces_Vlam1_plus_omega_elem
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c β : V,
      ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      Ord β →
      ∃ H r₀ c₀ γ,
        ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
        Elementary (vRank H) r₀ ∧
        app r₀ κ = κ ∧ app r₀ (ketonenSup κ) = ketonenSup κ ∧
        CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
        κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
        (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) ∧
        let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
        let lam1w := lam1PlusOmega lam1
        let rw := graph (vRank lam1w) (app r₀)
        Ord lam1 ∧ IsLimitOrd lam1 ∧ κ ∈ lam1 ∧ lam1 ⊆ ketonenSup κ ∧ lam1 ∈ H ∧
        γ ∈ lam1 ∧ app r₀ lam1 = lam1 ∧
        Ord lam1w ∧ IsLimitOrd lam1w ∧ lam1 ∈ lam1w ∧ lam1w ∈ H ∧
        app r₀ lam1w = lam1w ∧
        Elementary (vRank lam1w) rw ∧
        app rw κ = κ ∧ app rw lam1 = lam1 ∧
        CriticalAt rw c₀ ∧
        γ ∈ app rw γ ∧
        (∀ α, κ ∈ α → α ∈ γ → app rw α = α) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_forces_Vlam1_plus_omega_elem he hq cqc hcκ oβ

theorem ModelsZFAxioms.no_extendible_intI3_with_r0_fixed_surjection_from_ord_onto_Vlam1_plus_one
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ γ lam1 α s : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord lam1 → IsLimitOrd lam1 → lam1 ∈ H → app r₀ lam1 = lam1 →
      omega V ⊆ lam1 →
      γ ∈ H → γ ∈ app r₀ γ → γ ∈ lam1 →
      lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))) →
      Ord α → α ∈ H →
      s ∈ vRank H → app r₀ s = s →
      IsFun s α (vRank (succ lam1)) →
      (∀ y, y ∈ vRank (succ lam1) → ∃ ξ, ξ ∈ α ∧ app s ξ = y) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ olam1 hlim1 hlam1H hfixlam1 hω_sub_lam1
      hγH hγ_lt hγ_lam1 hlam1_eq oα hαH hsM hfixs hsfun hssurj =>
    Bk.no_extendible_intI3_with_r0_fixed_surjection_from_ord_onto_Vlam1_plus_one
      cH er₀ olam1 hlim1 hlam1H hfixlam1 hω_sub_lam1
      hγH hγ_lt hγ_lam1 hlam1_eq oα hαH hsM hfixs hsfun hssurj

theorem ModelsZFAxioms.no_extendible_intI3_with_r0_fixed_choice_fn_on_Vlam1_plus_one
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ γ lam1 C : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord lam1 → IsLimitOrd lam1 → lam1 ∈ H → app r₀ lam1 = lam1 →
      omega V ⊆ lam1 →
      γ ∈ H → γ ∈ app r₀ γ → γ ∈ lam1 →
      lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))) →
      C ∈ vRank H → app r₀ C = C →
      IsFun C (pow (vRank (succ lam1))) (vRank (succ lam1)) →
      (∀ X, X ∈ pow (vRank (succ lam1)) → (∃ y, y ∈ X) → app C X ∈ X) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ cH er₀ olam1 hlim1 hlam1H hfixlam1 hω_sub_lam1
      hγH hγ_lt hγ_lam1 hlam1_eq hCM hfixC hCfun hCchoice =>
    Bk.no_extendible_intI3_with_r0_fixed_choice_fn_on_Vlam1_plus_one
      cH er₀ olam1 hlim1 hlam1H hfixlam1 hω_sub_lam1
      hγH hγ_lt hγ_lam1 hlam1_eq hCM hfixC hCfun hCchoice

end ExtendibleIntI3VLambdaPlusOmegaAndNoFixedSurjCliff
end
end Bk
