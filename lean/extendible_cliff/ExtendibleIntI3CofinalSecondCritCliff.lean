import OneExtendibleKetonenRigidityAndSecondCritCliff

/-!
# Wave 78 Gen-188 (`LW-572`, Track XVI):
# Unconditional Cofinal Second Critical Point Cliff & Least-Cofinal-Rank-Embedding Refutation
# under Choiceless `Extendible(κ) + IsIntElem(V_κ, q)`

Built directly on `OneExtendibleKetonenRigidityAndSecondCritCliff` (Wave 63 Gen-173) and
`OneExtendibleKetonenThetaVkLowerBound` (`ketonenSup κ`) over arbitrary first-order models
`[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless `ZF`
(**zero `AC`, zero `DC`, zero `WO`, zero toy wrapper structures**).

## Key Discovery
`oneExtendible_ketonenSup_ord_and_mem_target` (`OneExtendibleKetonenThetaVkLowerBound`)
already proves that for **every** 1-extendible witness `(κ, H, p)`,
`Ord (ketonenSup κ) ∧ ketonenSup κ ∈ H ∧ ∀ W ∈ KW κ κ, app (kRank κ κ) W ∈ ketonenSup κ`.
Therefore, the external hypothesis `app (kRank κ κ) (trace p κ κ) ∈ H` of Wave 63's
`oneExtendible_intI3_forces_second_crit_above_kappa` is **100% redundant**!

## Main Theorems
1. **`oneExtendible_intI3_unconditional_second_crit_above_kappa`**:
   Even for a *single* 1-extendible witness `(κ, H, p)` + `IsIntElem (vRank κ) q`
   (`CriticalAt q c`, `c ∈ κ`), there exist `t₀`, `c₀ ∈ κ`, and `γ ∈ (κ, ketonenSup κ)`
   such that `r₀ := app p t₀ : V_H ≺ V_H` satisfies:
   - (a) `app r₀ κ = κ`,
   - (b) `CriticalAt r₀ c₀ ∧ c₀ ∈ κ`, and
   - (c) `ρ ∈ app r₀ ρ ∧ κ ∈ γ ∧ γ ⊆ ρ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧
          γ ∈ app r₀ γ ∧ ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α`
     for `ρ := app (kRank κ κ) (trace p κ κ)` (**zero** `kRank κ u ∈ H` assumption!).
2. **`extendible_intI3_unconditional_second_crit_above_kappa`** (Theorem 1):
   Under `ChoicelessExtendible κ` + `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
   for **every** ordinal `β`, there exist `H` (`ClosedRank H`, `β ∈ H`), `p₁`, `t₀`, `c₀`, `γ`
   with all of (a), (b), (c) unconditionally.
3. **`extendible_intI3_cofinal_second_crit_below_ketonenSup`** (Theorem 2):
   Fixed $H$-independent upper bound `B = ketonenSup κ` (with `κ ⊆ B`): for every ordinal `β`,
   there exist `H > β` (`ClosedRank H`), `r₀ : V_H ≺ V_H`, `c₀ ∈ κ`, and `γ ∈ (κ, B)`
   with `app r₀ κ = κ`, `CriticalAt r₀ c₀`, `γ ∈ app r₀ γ`, and
   `∀ α, κ ∈ α → α ∈ γ → app r₀ α = α`.
4. **`IntCofinalRankEmb`, `LeastIntCofinalRankEmb` & Pure-`ZF` Refutations** (Theorem 3):
   - `extendible_intI3_implies_cofinalRankEmb_below_kappa`: proves `succ c ∈ κ`,
     `IntCofinalRankEmb (succ c)`, and `IntCofinalRankEmb κ` by pushing `q` directly
     across `p : V_α ≺ V_θ` via `UP.isIntElemRelM` and `isIntElemRelM_iff`
     (valid even in externally nonstandard models of `ZF`!).
   - `no_extendible_intI3_with_no_smaller_cofinalRankEmb` (`⊢ False`).
   - `no_leastIntCofinalRankEmb_with_extendible_intI3` (`⊢ False`).
5. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section ExtendibleIntI3CofinalSecondCritCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Pure-`ZF` `exists_closedRank_above` via `Height.bound` ω-Iteration -/

/-- Lindenbaum–Hartogs ordinal `Θ(x)` for any set `x`. -/
private def thetaSet (x : V) : V :=
  sep (succ (Height.bound x)) (fun β => Ord β ∧ ∃ A, A ⊆ x ∧ ∃ f, Onto f A β)

private theorem ord_thetaSet (x : V) : Ord (thetaSet x) := by
  constructor
  · intro β hβ η hη
    obtain ⟨_, oβ, A, hA, f, hf⟩ := (mem_sep (by definable)).mp hβ
    have oη := oβ.mem hη
    let A' := sep A (fun u => app f u ∈ η)
    have hA'_sub : A' ⊆ x := fun u hu => hA u ((mem_sep (by definable)).mp hu).1
    let f' := graph A' (app f)
    have df' : T₁ (app f) := by definable
    have hf'_onto : Onto f' A' η := by
      refine ⟨isFun_graph df' (fun u hu => ((mem_sep (by definable)).mp hu).2), fun y hy => ?_⟩
      obtain ⟨u, huA, rfl⟩ := hf.2 y (oβ.mem_trans hη hy)
      have huA' : u ∈ A' := (mem_sep (by definable)).mpr ⟨huA, hy⟩
      exact ⟨u, huA', app_graph df' huA'⟩
    have hsub := Height.onto_bound hA'_sub oη hf'_onto
    refine (mem_sep (by definable)).mpr ⟨?_, oη, A', hA'_sub, f', hf'_onto⟩
    rcases (oη.subset_iff (Height.ord_bound x)).mp hsub with hlt | heq
    · exact mem_succ.mpr (.inl hlt)
    · rw [heq]; exact self_mem_succ _
  · intro β hβ
    exact ((mem_sep (by definable)).mp hβ).2.1.1

private theorem no_surj_thetaSet {x s g : V} (hs : s ⊆ x) :
    ¬ Onto g s (thetaSet x) := by
  intro hg
  have oΘ := ord_thetaSet x
  have hsub := Height.onto_bound hs oΘ hg
  have hmem : thetaSet x ∈ succ (Height.bound x) := by
    rcases (oΘ.subset_iff (Height.ord_bound x)).mp hsub with hlt | heq
    · exact mem_succ.mpr (.inl hlt)
    · rw [heq]; exact self_mem_succ _
  exact mem_not_self (thetaSet x) ((mem_sep (by definable)).mpr ⟨hmem, oΘ, s, hs, g, hg⟩)

private theorem thetaSet_df : T₁ (thetaSet (V := V)) := by
  intro Γ x dx
  have h1 : DT Γ (fun i => succ (Height.bound (x i))) := succ_df (Height.bound_df dx)
  have h2 : DP Γ.more (fun i => Ord i.2 ∧ ∃ A, A ⊆ x i.1 ∧ ∃ f, Onto f A i.2) := by
    unfold Onto
    definable
  exact sep_df h1 h2

private theorem ord_bin_local {α β : V} (oα : Ord α) (oβ : Ord β) : Ord (bin α β) := by
  rcases oα.trichotomy oβ with hlt | rfl | hgt
  · have : bin α β = β := ext fun z => by
      rw [mem_bin]
      exact ⟨fun h => h.elim (oβ.1 α hlt z) id, Or.inr⟩
    rwa [this]
  · have : bin α α = α := ext fun z => by
      rw [mem_bin]
      exact ⟨fun h => h.elim id id, Or.inl⟩
    rwa [this]
  · have : bin α β = α := ext fun z => by
      rw [mem_bin]
      exact ⟨fun h => h.elim id (oα.1 β hgt z), Or.inl⟩
    rwa [this]

/-- Pure-`ZF` existence of a `ClosedRank` strictly above any ordinal `β`
(via ω-iteration of `γ ↦ bin (succ γ) (thetaSet (vRank γ))` — zero `AC`, zero `DC`!). -/
theorem exists_closedRank_above {β : V} (oβ : Ord β) :
    ∃ (α : V), ClosedRank α ∧ β ∈ α := by
  let base : V := succ (bin (omega V) β)
  let step : V → V := fun γ => bin (succ γ) (thetaSet (vRank γ))
  have obase : Ord base := (ord_bin_local ord_omega oβ).succ
  have hstep_df : T₁ step := by
    intro Γ x dx
    change DT Γ (fun i => bin (succ (x i)) (thetaSet (vRank (x i))))
    exact bin_df (succ_df dx) (thetaSet_df (vRank_df dx))
  have hstep_ord : ∀ γ, Ord γ → Ord (step γ) := fun γ oγ =>
    ord_bin_local oγ.succ (ord_thetaSet (vRank γ))
  let seq : V := omegaRec base step
  have hseq_zero : app seq ∅ = base := omegaRec_zero hstep_df
  have hseq_succ : ∀ n, n ∈ omega V → app seq (succ n) = step (app seq n) :=
    fun n hn => omegaRec_succ hstep_df hn
  have hseq_ord : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rwa [hseq_zero])
      (fun n hn ih => by rw [hseq_succ n hn]; exact hstep_ord _ ih)
  let α := un (repl (omega V) (app seq))
  have oα : Ord α := by
    constructor
    · intro x hx y hy
      obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
      exact mem_un.mpr ⟨app seq n, hu, (hseq_ord n hn).1 x hxu y hy⟩
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
      exact ((hseq_ord n hn).mem hxu).1
  have hseq_mem : ∀ n, n ∈ omega V → app seq n ∈ α := fun n hn => by
    have hs : app seq (succ n) ∈ repl (omega V) (app seq) :=
      (mem_repl (by definable)).mpr ⟨succ n, (omega_least V).1.2 n hn, rfl⟩
    have hlt : app seq n ∈ app seq (succ n) := by
      rw [hseq_succ n hn]
      exact mem_bin.mpr (.inl (self_mem_succ _))
    exact mem_un.mpr ⟨app seq (succ n), hs, hlt⟩
  have h0_mem : base ∈ α := by
    have := hseq_mem ∅ empty_mem_omega
    rwa [hseq_zero] at this
  have hω_le : omega V ⊆ bin (omega V) β := fun z hz => mem_bin.mpr (.inl hz)
  have hβ_le : β ⊆ bin (omega V) β := fun z hz => mem_bin.mpr (.inr hz)
  have hωα : omega V ∈ α := oα.subset_mem ord_omega h0_mem (fun z hz => mem_succ.mpr (.inl (hω_le z hz)))
  have hβα : β ∈ α := oα.subset_mem oβ h0_mem (fun z hz => mem_succ.mpr (.inl (hβ_le z hz)))
  refine ⟨α, ⟨oα, hωα, ?_, ?_⟩, hβα⟩
  · intro γ hγ
    obtain ⟨y, hy, hγy⟩ := mem_un.mp hγ
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
    have hsn : succ n ∈ omega V := (omega_least V).1.2 n hn
    have hlt : succ γ ∈ app seq (succ n) := by
      rw [hseq_succ n hn]
      have hsub : succ γ ⊆ app seq n := by
        intro z hz
        rcases mem_succ.mp hz with hlt' | rfl
        · exact (hseq_ord n hn).1 γ hγy z hlt'
        · exact hγy
      rcases ((oα.mem hγ).succ.subset_iff (hseq_ord n hn)).mp hsub with h | heq
      · exact mem_bin.mpr (.inl (mem_succ.mpr (.inl h)))
      · exact mem_bin.mpr (.inl (heq ▸ self_mem_succ (app seq n)))
    exact oα.mem_trans (hseq_mem (succ n) hsn) hlt
  · intro x hx s hs g hg
    obtain ⟨γ, hγα, hxsub⟩ := (mem_vRank_iff oα).mp hx
    obtain ⟨y, hy, hγy⟩ := mem_un.mp hγα
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
    have hx_in : x ∈ vRank (app seq n) :=
      (mem_vRank_iff (hseq_ord n hn)).mpr ⟨γ, hγy, hxsub⟩
    have hΘ_in : thetaSet (vRank (app seq n)) ∈ α := by
      have hsn : succ n ∈ omega V := (omega_least V).1.2 n hn
      have hsub : thetaSet (vRank (app seq n)) ⊆ app seq (succ n) := by
        intro z hz
        rw [hseq_succ n hn]
        exact mem_bin.mpr (.inr hz)
      exact oα.subset_mem (ord_thetaSet _) (hseq_mem (succ n) hsn) hsub
    have h0Θ : (∅ : V) ∈ thetaSet (vRank (app seq n)) := by
      refine (mem_sep (by definable)).mpr ⟨?_, ord_empty, ∅, fun _ h => (not_mem_empty _ h).elim, ∅, ?_⟩
      · rcases ord_empty.trichotomy (Height.ord_bound (vRank (app seq n))) with hlt | heq | hgt
        · exact mem_succ.mpr (.inl hlt)
        · rw [heq]; exact self_mem_succ _
        · exact (not_mem_empty _ hgt).elim
      · refine ⟨⟨?_, fun _ h => (not_mem_empty _ h).elim⟩, fun _ h => (not_mem_empty _ h).elim⟩
        apply ext; intro z
        exact ⟨fun h => (not_mem_empty _ h).elim, fun h => by
          obtain ⟨u, hu, _⟩ := (mem_graph (by definable)).mp h
          exact (not_mem_empty _ hu).elim⟩
    let g' := graph s (fun u => ifSet (app g u ∈ thetaSet (vRank (app seq n))) (app g u) ∅)
    have hg' : Onto g' s (thetaSet (vRank (app seq n))) := by
      refine ⟨isFun_graph (by definable) fun u _ => ?_, fun δ hδ => ?_⟩
      · by_cases h : app g u ∈ thetaSet (vRank (app seq n))
        · rw [ifSet_pos h]; exact h
        · rw [ifSet_neg h]; exact h0Θ
      · obtain ⟨u, hus, hgu⟩ := hg.2 δ (oα.mem_trans hΘ_in hδ)
        exact ⟨u, hus, by rw [app_graph (by definable) hus, hgu, ifSet_pos hδ]⟩
    exact no_surj_thetaSet (fun z hz => trans_vRank (hseq_ord n hn) _ hx_in z (hs z hz)) hg'

/-! ## Section 2: Formula Relativization & `ChoicelessExtendible` -/

private def swapTop : {ι : Type} → Option (Option ι) → Option (Option ι)
  | _, none => some none
  | _, some none => none
  | _, some (some i) => some (some i)

private def Formula.rel : {ι : Type} → Formula ι → Formula (Option ι)
  | _, .mem a b => .mem (some a) (some b)
  | _, .eq a b => .eq (some a) (some b)
  | _, .neg φ => .neg φ.rel
  | _, .and φ ψ => .and φ.rel ψ.rel
  | _, .all φ => .all (.imp (.mem none (some none)) (φ.rel.ren swapTop))

private theorem sat_ren_local {M : V} {α β : Type} (φ : Formula α)
    (f : α → β) (v : β → V) :
    (φ.ren f).sat M v ↔ φ.sat M (v ∘ f) := by
  induction φ generalizing β with
  | mem a b => rfl
  | eq a b => rfl
  | neg φ ih => exact not_congr (ih f v)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ f v) (ih₂ f v)
  | all φ ih =>
    simp only [Formula.ren, Formula.sat]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    have heq : extendEnv v x ∘ Option.map f = extendEnv (v ∘ f) x := by
      funext a; cases a <;> rfl
    exact (ih (Option.map f) (extendEnv v x)).trans (by rw [heq])

private theorem Formula.sat_rel {M N : V} (hM : TransSet M) (hMN : M ∈ N) (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.rel.sat N (extendEnv v M) ↔ φ.sat M v)
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel hM hMN hN φ v hv) (Formula.sat_rel hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel, Formula.sat, Formula.sat_imp]
      constructor
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := (sat_ren_local (M := N) φ.rel swapTop (extendEnv (extendEnv v M) x)).mp (h x hxN hxM)
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel hM hMN hN φ (extendEnv v x) (fun | none => hxM | some i => hv i)).mp h1
      · intro h x _ hxM
        refine (sat_ren_local (M := N) φ.rel swapTop (extendEnv (extendEnv v M) x)).mpr ?_
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel hM hMN hN φ (extendEnv v x) (fun | none => hxM | some i => hv i)).mpr (h x hxM)

/-- Choiceless extendibility over `ClosedRank` heights (matching `ExtendibleVsLeastRankBerkeley.lean`):
`Ord κ` and for every `ClosedRank α` with `κ ∈ α`, there exist `ClosedRank θ` and
`p : vRank α ≺ vRank θ` with `CriticalAt p κ` and `α ∈ app p κ`. -/
def ChoicelessExtendible (κ : V) : Prop :=
  Ord κ ∧ ∀ α, ClosedRank α → κ ∈ α →
    ∃ θ p, ClosedRank θ ∧ ElemEmb (vRank α) (vRank θ) p ∧ CriticalAt p κ ∧ α ∈ app p κ

/-! ## Section 3: `ElemEmb.restrict_vRank_succ` & Extraction of Cofinal 1-Extendible Witnesses -/

private theorem UP_emb2_ext {p : V → V → V → Prop}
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

/-- Restrict `p : vRank α ≺ vRank θ` (`ClosedRank α`, `ClosedRank θ`, `κ ∈ α`) to
`p₁ : vRank (succ κ) ≺ vRank (succ (app p κ))`. -/
theorem ElemEmb.restrict_vRank_succ {α θ p κ : V}
    (cα : ClosedRank α) (cθ : ClosedRank θ)
    (ep : ElemEmb (vRank α) (vRank θ) p) (oκ : Ord κ) (hκα : κ ∈ α) :
    let H := app p κ
    let p₁ := graph (vRank (succ κ)) (app p)
    Ord H ∧ ElemEmb (vRank (succ κ)) (vRank (succ H)) p₁ ∧
      (∀ x, x ∈ vRank (succ κ) → app p₁ x = app p x) := by
  intro H p₁
  have hMα : IsVModel (vRank α) := Or.inl ⟨α, cα, rfl⟩
  have hMθ : IsVModel (vRank θ) := Or.inl ⟨θ, cθ, rfl⟩
  have hκM : κ ∈ vRank α := ord_mem_vRank cα.ord hκα
  have oH : Ord H := by
    have h := (UP.emb1 (p := fun M x => IsOrdM M x) (UP.isOrdM UT.last) hMα hMθ ep hκM).mp
      ((isOrdM_iff (trans_vRank cα.ord) hκM).mpr oκ)
    exact (isOrdM_iff (trans_vRank cθ.ord) (ep.1.app hκM)).mp h
  have hsκ_α : succ κ ∈ α := cα.limit κ hκα
  have hsκ_M : succ κ ∈ vRank α := ord_mem_vRank cα.ord hsκ_α
  have hVsk_M : vRank (succ κ) ∈ vRank α := vRank_mem_vRank cα.ord hsκ_α
  have hp_sκ : app p (succ κ) = succ H :=
    (UP_emb2_ext (p := fun _ x z => z = succ x)
      (UP.isSucc (fun _ hM => IsVModel.trans hM) UT.last.old .last)
      hMα hMθ ep hκM hsκ_M).mp rfl
  have h_app_Vsk : app p (vRank (succ κ)) = vRank (succ H) := by
    have h1 := (UP_emb2_ext (UP.isVRankM UT.last.old .last) hMα hMθ ep hsκ_M hVsk_M).mp
      ((isVRankM_iff hMα oκ.succ hsκ_M hVsk_M).mpr rfl)
    rw [hp_sκ] at h1
    exact (isVRankM_iff hMθ oH.succ (hp_sκ ▸ ep.1.app hsκ_M) (ep.1.app hVsk_M)).mp h1
  have hp₁_fun : IsFun p₁ (vRank (succ κ)) (vRank (succ H)) := by
    refine isFun_graph (by definable) fun x hx => ?_
    have hxM : x ∈ vRank α := trans_vRank cα.ord _ hVsk_M x hx
    have hmem : app p x ∈ app p (vRank (succ κ)) := (ep.preserves hxM hVsk_M).mp hx
    rwa [h_app_Vsk] at hmem
  have happ : ∀ x, x ∈ vRank (succ κ) → app p₁ x = app p x :=
    fun _ hx => app_graph (by definable) hx
  have hVsh_M : vRank (succ H) ∈ vRank θ := h_app_Vsk ▸ ep.1.app hVsk_M
  have helem : ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ vRank (succ κ)) →
      (φ.sat (vRank (succ κ)) v ↔ φ.sat (vRank (succ H)) (fun i => app p₁ (v i))) := by
    intro ι φ v hv
    have hL := Formula.sat_rel (trans_vRank oκ.succ) hVsk_M (trans_vRank cα.ord) φ v hv
    have hv_p₁ : ∀ i, app p₁ (v i) ∈ vRank (succ H) := fun i => hp₁_fun.app (hv i)
    have hR := Formula.sat_rel (trans_vRank oH.succ) hVsh_M (trans_vRank cθ.ord) φ
      (fun i => app p₁ (v i)) hv_p₁
    have hv_M : ∀ i, extendEnv v (vRank (succ κ)) i ∈ vRank α := fun
      | none => hVsk_M
      | some i => trans_vRank cα.ord _ hVsk_M _ (hv i)
    have hmid := ep.2 φ.rel (extendEnv v (vRank (succ κ))) hv_M
    have heq : (fun i => app p (extendEnv v (vRank (succ κ)) i)) =
        extendEnv (fun i => app p₁ (v i)) (vRank (succ H)) := by
      funext i; cases i with
      | none => exact h_app_Vsk
      | some j => exact (happ (v j) (hv j)).symm
    rw [heq] at hmid
    exact hL.symm.trans (hmid.trans hR)
  exact ⟨oH, ⟨hp₁_fun, helem⟩, happ⟩

theorem ChoicelessExtendible.exists_oneExtendible_above {κ β : V}
    (he : ChoicelessExtendible κ) (oβ : Ord β) :
    ∃ H p₁, Ord H ∧ ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p₁ ∧ CriticalAt p₁ κ := by
  obtain ⟨α, cα, hbinα⟩ := exists_closedRank_above (ord_bin_local he.1 oβ)
  have hκα : κ ∈ α := cα.ord.subset_mem he.1 hbinα (fun _ h => mem_bin.mpr (.inl h))
  have hβα : β ∈ α := cα.ord.subset_mem oβ hbinα (fun _ h => mem_bin.mpr (.inr h))
  obtain ⟨θ, p, cθ, ep, cp, hαpκ⟩ := he.2 α cα hκα
  obtain ⟨oH, ep₁, happ⟩ := ep.restrict_vRank_succ cα cθ he.1 hκα
  let p₁ := graph (vRank (succ κ)) (app p)
  have cp₁ : CriticalAt p₁ κ := by
    refine ⟨cp.1, ?_, fun x hx => ?_⟩
    · rw [happ κ (ord_mem_vRank he.1.succ (self_mem_succ κ))]; exact cp.2.1
    · rw [happ x (ord_mem_vRank he.1.succ (mem_succ.mpr (.inl hx)))]; exact cp.2.2 x hx
  have cH : ClosedRank (app p κ) := (OneExtendible.props he.1 oH ep₁ cp₁).2.2.2.2
  have hKSH : ketonenSup κ ∈ app p κ :=
    (oneExtendible_ketonenSup_ord_and_mem_target he.1 oH ep₁ cp₁).2.1
  exact ⟨app p κ, p₁, oH, cH,
    oH.mem_trans hαpκ hβα, hKSH, ep₁, cp₁⟩

theorem ChoicelessExtendible.closedRank {κ : V} (he : ChoicelessExtendible κ) :
    ClosedRank κ := by
  obtain ⟨H, p₁, oH, _, _, _, ep₁, cp₁⟩ := he.exists_oneExtendible_above he.1
  exact (OneExtendible.props he.1 oH ep₁ cp₁).2.2.2.1

/-! ## Section 4: `kappa_sub_ketonenSup` & Unified Second-Critical-Point Engine -/

theorem kappa_sub_ketonenSup {κ : V} (oκ : Ord κ) (hwf : WFOn (KW κ κ) (KRel κ κ)) :
    κ ⊆ ketonenSup κ := by
  have oKS : Ord (ketonenSup κ) := by
    unfold ketonenSup
    constructor
    · intro x hx y hy
      obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
      obtain ⟨D, hD, rfl⟩ := (mem_repl (by definable)).mp hu
      exact mem_un.mpr ⟨succ (app (kRank κ κ) D), hu, (hwf.rankOrd (KRel_def κ κ) hD).succ.1 x hxu y hy⟩
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
      obtain ⟨D, hD, rfl⟩ := (mem_repl (by definable)).mp hu
      exact ((hwf.rankOrd (KRel_def κ κ) hD).succ.mem hxu).1
  have hprin_sub : ∀ ξ, ξ ∈ κ → ξ ⊆ app (kRank κ κ) (prin κ ξ) :=
    oκ.induction (fun ξ => ξ ⊆ app (kRank κ κ) (prin κ ξ)) (by definable) (by
      intro ξ hξ ih ζ hζξ
      have hζκ := oκ.mem_trans hξ hζξ
      have hlt := kRank_lt hwf (prin_mem_KW_diag oκ hζκ) (prin_mem_KW_diag oκ hξ)
        (kRel_prin_of_lt oκ hξ hζξ)
      have ho := hwf.rankOrd (KRel_def κ κ) (prin_mem_KW_diag oκ hξ)
      have oζ : Ord ζ := oκ.mem hζκ
      have o_rz : Ord (app (kRank κ κ) (prin κ ζ)) := hwf.rankOrd (KRel_def κ κ) (prin_mem_KW_diag oκ hζκ)
      rcases (oζ.subset_iff o_rz).mp (ih ζ hζξ) with h | heq
      · exact ho.1 _ hlt ζ h
      · rw [heq]; exact hlt)
  intro α hα
  have hP : app (kRank κ κ) (prin κ α) ∈ ketonenSup κ :=
    mem_un.mpr ⟨succ (app (kRank κ κ) (prin κ α)),
      (mem_repl (by definable)).mpr ⟨prin κ α, prin_mem_KW_diag oκ hα, rfl⟩,
      self_mem_succ _⟩
  exact oKS.subset_mem (oκ.mem hα) hP (hprin_sub α hα)

private theorem oneExtendible_moved_below_crit {κ H p t₀ x₀ : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (et₀ : Elementary (vRank κ) t₀) (hx₀κ : x₀ ∈ κ) (hmov₀ : app t₀ x₀ ≠ x₀) :
    ∃ c₀, CriticalAt (app p t₀) c₀ ∧ c₀ ∈ κ := by
  obtain ⟨_, _, hfixV, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have ht₀M : t₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨u, hu, rfl⟩ := et₀.1.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (et₀.1.app hu)
  have hx₀V : x₀ ∈ vRank κ := ord_mem_vRank oκ hx₀κ
  have hx₀M : x₀ ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) x₀ hx₀V
  have htx₀V : app t₀ x₀ ∈ vRank κ := et₀.1.app hx₀V
  have htx₀M : app t₀ x₀ ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) _ htx₀V
  have hop := (UP.emb3 (p := fun _ x y f => op x y ∈ f)
    (UP.opMem (fun _ hM => hM.trans) UT.last.old.old UT.last.old .last)
    hMκ hMH ep hx₀M htx₀M ht₀M).mp (et₀.1.op_mem.mpr ⟨hx₀V, rfl⟩)
  rw [hfixV x₀ hx₀V, hfixV (app t₀ x₀) htx₀V] at hop
  have er₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have happ_eq : app (app p t₀) x₀ = app t₀ x₀ := ((er₀.1.op_mem.mp hop).2).symm
  let S₀ := sep κ (fun α => app (app p t₀) α ≠ α)
  have dS₀ : D₁ (fun α => app (app p t₀) α ≠ α) := by definable
  have hx₀_S₀ : x₀ ∈ S₀ := (mem_sep dS₀).mpr ⟨hx₀κ, happ_eq.symm ▸ hmov₀⟩
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := oκ.minimal (fun _ h => ((mem_sep dS₀).mp h).1) (neEmpty_of_mem hx₀_S₀)
  obtain ⟨hc₀κ, hc₀_ne⟩ := (mem_sep dS₀).mp hc₀_mem
  exact ⟨c₀, ⟨oκ.mem hc₀κ, hc₀_ne, fun y hy => Classical.byContradiction fun hne =>
    mem_not_self y (hc₀_min y ((mem_sep dS₀).mpr ⟨oκ.mem_trans hc₀κ hy, hne⟩) y hy)⟩, hc₀κ⟩

/-- **Unconditional Single-Step Upgrade of Wave 63 (`oneExtendible_intI3_unconditional_second_crit_above_kappa`)**:
Using `oneExtendible_ketonenSup_ord_and_mem_target`, the hypothesis `kRank κ u ∈ H` of
Wave 63 is **automatically satisfied** for every 1-extendible witness `(κ, H, p)`! -/
theorem oneExtendible_intI3_unconditional_second_crit_above_kappa {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    let ρ := app (kRank κ κ) (trace p κ κ)
    ∃ t₀ c₀ γ,
      Elementary (vRank κ) t₀ ∧
      Elementary (vRank H) (app p t₀) ∧
      app (app p t₀) κ = κ ∧
      CriticalAt (app p t₀) c₀ ∧ c₀ ∈ κ ∧
      ρ ∈ ketonenSup κ ∧
      ρ ∈ app (app p t₀) ρ ∧
      κ ∈ γ ∧ γ ⊆ ρ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧
      γ ∈ app (app p t₀) γ ∧
      ∀ α, κ ∈ α → α ∈ γ → app (app p t₀) α = α := by
  intro ρ
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  have hu_kw : trace p κ κ ∈ KW κ κ := oneExtendible_trace_mem_KW oκ oH ep cp hκH
  have hρKS : ρ ∈ ketonenSup κ := hmemKS _ hu_kw
  have hρH : ρ ∈ H := oH.mem_trans hKSH hρKS
  have oρ : Ord ρ := oH.mem hρH
  -- Obtain `t₀, x₀` from `oneExtendible_intI3_forces_strict_ketonen_ascent` so BOTH `c₀` and `γ`
  -- belong to the exact same `r₀ := app p t₀`!
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hru_kw, _, hrk_lt⟩ :=
    oneExtendible_intI3_forces_strict_ketonen_ascent oκ oH ep cp hq cqc hcκ
  have er₀ : Elementary (vRank H) (app p t₀) := oneExtendible_push_elementary oκ oH ep cp et₀
  obtain ⟨c₀, cr₀, hc₀κ⟩ := oneExtendible_moved_below_crit oκ oH ep cp et₀ hx₀κ hmov₀
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  have hρ_comm : app (app p t₀) ρ = app (kRank κ κ) (app (app p t₀) (trace p κ κ)) := by
    let Kρ := sep (KW κ κ) (fun E => app (kRank κ κ) E ∈ succ ρ)
    let gρ := graph Kρ (app (kRank κ κ))
    have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
    have hM : TransSet (vRank H) := trans_vRank oH
    have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
    have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
    have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hκM)) (KW_sub κ κ)
    have hKρM : Kρ ∈ vRank H := hcl.2.2.2.2 hKWκM (fun _ hz => ((mem_sep (by definable)).mp hz).1)
    have hgρ_fun : IsFun gρ Kρ (succ ρ) :=
      isFun_graph (by definable) (fun E hE => ((mem_sep (by definable)).mp hE).2)
    have hsρM : succ ρ ∈ vRank H := ord_mem_vRank oH (cH.limit ρ hρH)
    have hgρM : gρ ∈ vRank H :=
      hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKρM hsρM) gρ (mem_funcs.mpr hgρ_fun)
    have hρM : ρ ∈ vRank H := ord_mem_vRank oH hρH
    have hDM : trace p κ κ ∈ vRank H := hM _ hKWκM _ hu_kw
    have hcert_src : IsPartialKRankM (vRank H) κ κ (KW κ κ) gρ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro z _ hz
        obtain ⟨E, hEK, rfl⟩ := (mem_graph (by definable)).mp hz
        have hEkw := ((mem_sep (by definable)).mp hEK).1
        have hβ_ord : Ord (app (kRank κ κ) E) := hwf.rankOrd (KRel_def κ κ) hEkw
        have hβM : app (kRank κ κ) E ∈ vRank H := hM _ hsρM _ ((mem_sep (by definable)).mp hEK).2
        exact ⟨E, hM _ hKWκM E hEkw, hEkw, app (kRank κ κ) E, hβM,
          (isOrdM_iff hM hβM).mpr hβ_ord, rfl⟩
      · intro E _ β₁ _ β₂ _ h1 h2
        exact (hgρ_fun.op_mem.mp h1).2.trans (hgρ_fun.op_mem.mp h2).2.symm
      · intro E _ β _ hEβ C _ hCK hCE
        have hE_mem : E ∈ Kρ := (hgρ_fun.op_mem.mp hEβ).1
        have hE_lt : app (kRank κ κ) E ∈ succ ρ := ((mem_sep (by definable)).mp hE_mem).2
        have hEkw := ((mem_sep (by definable)).mp hE_mem).1
        have hCE' : KRel κ κ C E :=
          (isKRelM_iff cH hκH (ultra_of_mem_KW hEkw) (hM _ hKWκM C hCK) (hM _ hKWκM E hEkw)).mp hCE
        have hlt := kRank_lt hwf hCK hEkw hCE'
        have hC_mem : C ∈ Kρ := (mem_sep (by definable)).mpr ⟨hCK, oρ.succ.1 _ hE_lt _ hlt⟩
        exact ⟨app (kRank κ κ) C, hM _ hsρM _ ((mem_sep (by definable)).mp hC_mem).2,
          hgρ_fun.op_mem.mpr ⟨hC_mem, (app_graph (by definable) hC_mem).symm⟩⟩
      · intro E _ β _ hEβ α _
        have hE_mem : E ∈ Kρ := (hgρ_fun.op_mem.mp hEβ).1
        have hEkw := ((mem_sep (by definable)).mp hE_mem).1
        have hE_lt : app (kRank κ κ) E ∈ succ ρ := ((mem_sep (by definable)).mp hE_mem).2
        have hβ_eq : β = app (kRank κ κ) E := ((hgρ_fun.op_mem.mp hEβ).2).trans (app_graph (by definable) hE_mem)
        rw [hβ_eq]; unfold kRank
        rw [hwf.rank_mem_iff (KRel_def κ κ) hEkw]
        constructor
        · rintro ⟨C, hCK, hCE, hαC⟩
          have hlt := kRank_lt hwf hCK hEkw hCE
          have hC_mem : C ∈ Kρ := (mem_sep (by definable)).mpr ⟨hCK, oρ.succ.1 _ hE_lt _ hlt⟩
          exact ⟨C, hM _ hKWκM C hCK, hCK,
            (isKRelM_iff cH hκH (ultra_of_mem_KW hEkw) (hM _ hKWκM C hCK) (hM _ hKWκM E hEkw)).mpr hCE,
            app (kRank κ κ) C, hM _ hsρM _ ((mem_sep (by definable)).mp hC_mem).2,
            hgρ_fun.op_mem.mpr ⟨hC_mem, (app_graph (by definable) hC_mem).symm⟩, hαC⟩
        · rintro ⟨C, _, hCK, hCE, γ, _, hCγ, hαγ⟩
          have hC_mem := (hgρ_fun.op_mem.mp hCγ).1
          have hγ_eq : γ = app (kRank κ κ) C := ((hgρ_fun.op_mem.mp hCγ).2).trans (app_graph (by definable) hC_mem)
          exact ⟨C, hCK, (isKRelM_iff cH hκH (ultra_of_mem_KW hEkw) (hM _ hKWκM C hCK) (hM _ hKWκM E hEkw)).mp hCE, hγ_eq ▸ hαγ⟩
    have hcert_img : IsPartialKRankM (vRank H) κ κ (KW κ κ) (app (app p t₀) gρ) := by
      let v : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
        match k with | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
      have hn : NamesU (Γ := (Ctx.nil V).more.more.more.more) v := by
        constructor
        rintro _ (rfl | ⟨_, h1, rfl⟩)
        · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
        · rcases h1 with rfl | ⟨_, h2, rfl⟩
          · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
          · rcases h2 with rfl | ⟨_, h3, rfl⟩
            · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
            · rcases h3 with rfl | ⟨_, h4, _⟩
              · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
              · exact h4.elim
      obtain ⟨φ, hφ⟩ := (UP.isPartialKRankM UT.last.old.old.old UT.last.old.old UT.last.old .last).compile hn
      have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more) (((((), κ), κ), KW κ κ), gρ) :=
        ((((InM.nil _ ()).more hκM).more hκM).more hKWκM).more hgρM
      have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more)
          (((((), app (app p t₀) κ), app (app p t₀) κ), app (app p t₀) (KW κ κ)), app (app p t₀) gρ) :=
        ((((InM.nil _ ()).more (er₀.1.app hκM)).more (er₀.1.app hκM)).more (er₀.1.app hKWκM)).more (er₀.1.app hgρM)
      have hvM : ∀ k, v (((((), κ), κ), KW κ κ), gρ) k ∈ vRank H := fun k => match k with
        | ⟨0, _⟩ => hκM | ⟨1, _⟩ => hκM | ⟨2, _⟩ => hKWκM | ⟨3, _⟩ => hgρM
      have h3 := er₀.2 φ (v (((((), κ), κ), KW κ κ), gρ)) hvM
      have hfun : (fun k => app (app p t₀) (v (((((), κ), κ), KW κ κ), gρ) k)) =
          v (((((), app (app p t₀) κ), app (app p t₀) κ), app (app p t₀) (KW κ κ)), app (app p t₀) gρ) := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
      rw [hfun] at h3
      have h := ((hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))).mp hcert_src
      have hKW_fix : app (app p t₀) (KW κ κ) = KW κ κ := by
        have h1 := (UP.emb3 (UP.isKWM_v UT.last.old.old UT.last.old .last)
          hMH hMH er₀.toElemEmb hκM hκM hKWκM).mp
          ((isKWM_v_iff hM hκM hκM (hcl.2.2.2.1 hκM) (hcl.2.2.2.1 (hcl.2.2.2.1 hκM))
            (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM)
            (hcl.2.2.2.1 (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM))
            (vRank_limit_funcs oH cH.omega_mem cH.limit (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM) hκM)
            hKWκM).mpr rfl)
        rw [hfixκ] at h1
        exact (isKWM_v_iff hM hκM hκM (hcl.2.2.2.1 hκM) (hcl.2.2.2.1 (hcl.2.2.2.1 hκM))
          (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM)
          (hcl.2.2.2.1 (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM))
          (vRank_limit_funcs oH cH.omega_mem cH.limit (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM) hκM)
          (er₀.1.app hKWκM)).mp h1
      rwa [hfixκ, hKW_fix] at h
    have huniq : ∀ E, E ∈ KW κ κ → ∀ β, op E β ∈ app (app p t₀) gρ → β = app (kRank κ κ) E :=
      hwf.induction (fun E => ∀ β, op E β ∈ app (app p t₀) gρ → β = app (kRank κ κ) E) (by definable) (by
        intro E hEK ih β hEβ
        have hg'M := er₀.1.app hgρM
        have hEM := hM _ hKWκM E hEK
        have hβM : β ∈ vRank H := by
          obtain ⟨_, _, _, β', hβ'M, _, heq⟩ := hcert_img.1 _ (hM _ hg'M _ hEβ) hEβ
          exact (op_inj heq).2 ▸ hβ'M
        apply ext; intro α
        unfold kRank
        rw [hwf.rank_mem_iff (KRel_def κ κ) hEK]
        constructor
        · intro hα
          have hαM := hM _ hβM α hα
          obtain ⟨C, hCM, hCK, hCE, γ, _, hCγ, hαγ⟩ := (hcert_img.2.2.2 E hEM β hβM hEβ α hαM).mp hα
          have hCE' := (isKRelM_iff cH hκH (ultra_of_mem_KW hEK) hCM hEM).mp hCE
          exact ⟨C, hCK, hCE', (ih C hCK hCE' γ hCγ) ▸ hαγ⟩
        · rintro ⟨C, hCK, hCE, hαC⟩
          have hCM := hM _ hKWκM C hCK
          have hCE' := (isKRelM_iff cH hκH (ultra_of_mem_KW hEK) hCM hEM).mpr hCE
          obtain ⟨γ, hγM, hCγ⟩ := hcert_img.2.2.1 E hEM β hβM hEβ C hCM hCK hCE'
          have hγ_eq := ih C hCK hCE γ hCγ
          have hαM : α ∈ vRank H := by
            rcases hαC with rfl | hα'
            · exact hγ_eq ▸ hγM
            · exact hM _ hγM α (hγ_eq.symm ▸ hα')
          exact (hcert_img.2.2.2 E hEM β hβM hEβ α hαM).mpr ⟨C, hCM, hCK, hCE', γ, hγM, hCγ, hγ_eq.symm ▸ hαC⟩)
    have hD_in_Kρ : trace p κ κ ∈ Kρ :=
      (mem_sep (by definable : D₁ (fun E => app (kRank κ κ) E ∈ succ ρ))).mpr ⟨hu_kw, self_mem_succ ρ⟩
    have hop_src : op (trace p κ κ) ρ ∈ gρ :=
      hgρ_fun.op_mem.mpr ⟨hD_in_Kρ, (app_graph (f := fun E => app (kRank κ κ) E) (by definable) hD_in_Kρ).symm⟩
    have hop_img : op (app (app p t₀) (trace p κ κ)) (app (app p t₀) ρ) ∈ app (app p t₀) gρ :=
      (UP.emb3 (p := fun _ a b c => op a b ∈ c)
        (UP.opMem (fun _ hM => hM.trans) UT.last.old.old UT.last.old .last)
        hMH hMH er₀.toElemEmb hDM hρM hgρM).mp hop_src
    exact huniq _ hru_kw _ hop_img
  have hρ_lt : ρ ∈ app (app p t₀) ρ := hρ_comm.symm ▸ hrk_lt
  have hκ_sub_ρ : κ ⊆ ρ := oneExtendible_kappa_sub_kRank_trace oκ oH ep cp
  have hκ_lt_ρ : κ ∈ ρ := by
    rcases (oκ.subset_iff oρ).mp hκ_sub_ρ with hlt | heq
    · exact hlt
    · rw [← heq, hfixκ] at hρ_lt
      exact (mem_not_self κ hρ_lt).elim
  let S := sep (succ ρ) (fun α => κ ∈ α ∧ app (app p t₀) α ≠ α)
  have dS : D₁ (fun α => κ ∈ α ∧ app (app p t₀) α ≠ α) := by definable
  have hρ_mem_S : ρ ∈ S := (mem_sep dS).mpr ⟨self_mem_succ ρ, hκ_lt_ρ, fun h => by
    rw [h] at hρ_lt; exact mem_not_self ρ hρ_lt⟩
  obtain ⟨γ, hγ_mem, hγ_min⟩ := oρ.succ.minimal (fun _ h => ((mem_sep dS).mp h).1) (neEmpty_of_mem hρ_mem_S)
  obtain ⟨hγ_le, hκ_lt_γ, hγ_ne⟩ := (mem_sep dS).mp hγ_mem
  have hγ_sub_ρ : γ ⊆ ρ := fun z hz => by
    rcases mem_succ.mp hγ_le with hlt | rfl
    · exact oρ.1 γ hlt z hz
    · exact hz
  have hγH : γ ∈ H := by
    rcases mem_succ.mp hγ_le with hlt | rfl
    · exact oH.1 ρ hρH γ hlt
    · exact hρH
  have hγKS : γ ∈ ketonenSup κ := oKS.subset_mem (oH.mem hγH) hρKS hγ_sub_ρ
  have hγ_lt : γ ∈ app (app p t₀) γ := by
    rcases ((er₀.vRank_props cH).1 γ hγH).2 with heq | hlt
    · exact (hγ_ne heq.symm).elim
    · exact hlt
  have hγ_first : ∀ α, κ ∈ α → α ∈ γ → app (app p t₀) α = α := by
    intro α hκα hαγ
    exact Classical.byContradiction fun hne =>
      mem_not_self α (hγ_min α ((mem_sep dS).mpr ⟨oρ.succ.1 γ hγ_le α hαγ, hκα, hne⟩) α hαγ)
  exact ⟨t₀, c₀, γ, et₀, er₀, hfixκ, cr₀, hc₀κ, hρKS, hρ_lt, hκ_lt_γ, hγ_sub_ρ, hγKS, hγH, hγ_lt, hγ_first⟩

/-! ## Section 5: Theorems 1 & 2 — Cofinal Unconditional Second Critical Point Below `ketonenSup κ` -/

/-- **Theorem 1 (`extendible_intI3_unconditional_second_crit_above_kappa`)**:
Under `ChoicelessExtendible κ` + `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
for **every** ordinal `β`, there exist `H` (`ClosedRank H`, `β ∈ H`, `ketonenSup κ ∈ H`),
`p₁ : V_{κ+1} ≺ V_{H+1}`, `t₀ : V_κ ≺ V_κ`, `c₀ ∈ κ`, and `γ ∈ (κ, H)` such that
`r₀ := app p₁ t₀ : V_H ≺ V_H` satisfies:
- (a) `app r₀ κ = κ`,
- (b) `CriticalAt r₀ c₀ ∧ c₀ ∈ κ`, and
- (c) `κ ∈ γ ∧ γ ⊆ ρ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
       ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α`
  (zero external `kRank κ u ∈ H` assumption!). -/
theorem extendible_intI3_unconditional_second_crit_above_kappa {κ q c β : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (oβ : Ord β) :
    ∃ H p₁ t₀ c₀ γ,
      Ord H ∧ ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p₁ ∧ CriticalAt p₁ κ ∧
      Elementary (vRank κ) t₀ ∧
      Elementary (vRank H) (app p₁ t₀) ∧
      app (app p₁ t₀) κ = κ ∧
      CriticalAt (app p₁ t₀) c₀ ∧ c₀ ∈ κ ∧
      app (kRank κ κ) (trace p₁ κ κ) ∈ app (app p₁ t₀) (app (kRank κ κ) (trace p₁ κ κ)) ∧
      κ ∈ γ ∧ γ ⊆ app (kRank κ κ) (trace p₁ κ κ) ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧
      γ ∈ app (app p₁ t₀) γ ∧
      ∀ α, κ ∈ α → α ∈ γ → app (app p₁ t₀) α = α := by
  obtain ⟨H, p₁, oH, cH, hβH, hKSH, ep₁, cp₁⟩ := he.exists_oneExtendible_above oβ
  obtain ⟨t₀, c₀, γ, et₀, er₀, hfixκ, cr₀, hc₀κ, _, hρlt, hκγ, hγsub, hγKS, hγH, hγlt, hγfirst⟩ :=
    oneExtendible_intI3_unconditional_second_crit_above_kappa he.1 oH ep₁ cp₁ hq cqc hcκ
  exact ⟨H, p₁, t₀, c₀, γ, oH, cH, hβH, hKSH, ep₁, cp₁, et₀, er₀, hfixκ, cr₀, hc₀κ,
    hρlt, hκγ, hγsub, hγKS, hγH, hγlt, hγfirst⟩

/-- **Theorem 2 (`extendible_intI3_cofinal_second_crit_below_ketonenSup`)**:
Under `ChoicelessExtendible κ` + `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
there exists a **single fixed ordinal `B = ketonenSup κ`** (independent of `H` and `p₁`)
such that `κ ⊆ B` and for every ordinal `β`, there exist `H > β` (`ClosedRank H`),
`r₀ : V_H ≺ V_H`, `c₀ ∈ κ`, and `γ ∈ (κ, B)` with `app r₀ κ = κ`, `CriticalAt r₀ c₀`,
`γ ∈ app r₀ γ`, and `∀ α, κ ∈ α → α ∈ γ → app r₀ α = α`. -/
theorem extendible_intI3_cofinal_second_crit_below_ketonenSup {κ q c : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ B, Ord B ∧ κ ⊆ B ∧ ∀ β, Ord β →
      ∃ H r₀ c₀ γ,
        ClosedRank H ∧ β ∈ H ∧ Elementary (vRank H) r₀ ∧
        app r₀ κ = κ ∧ CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
        κ ∈ γ ∧ γ ∈ B ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
        ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α := by
  have cκ : ClosedRank κ := he.closedRank
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf he.1
  obtain ⟨H₀, p₀, oH₀, _, _, _, ep₀, cp₀⟩ := he.exists_oneExtendible_above he.1
  have oKS : Ord (ketonenSup κ) := (oneExtendible_ketonenSup_ord_and_mem_target he.1 oH₀ ep₀ cp₀).1
  refine ⟨ketonenSup κ, oKS, kappa_sub_ketonenSup he.1 hwf, fun β oβ => ?_⟩
  obtain ⟨H, p₁, t₀, c₀, γ, _, cH, hβH, _, _, _, _, er₀, hfixκ, cr₀, hc₀κ,
    _, hκγ, _, hγKS, hγH, hγlt, hγfirst⟩ :=
    extendible_intI3_unconditional_second_crit_above_kappa he hq cqc hcκ oβ
  exact ⟨H, app p₁ t₀, c₀, γ, cH, hβH, er₀, hfixκ, cr₀, hc₀κ, hκγ, hγKS, hγH, hγlt, hγfirst⟩

/-! ## Section 6: Theorem 3 — `IntCofinalRankEmb` & Least-Cofinal-Rank-Embedding Cliff (`⊢ False`) -/

/-- `IntCofinalRankEmb δ`: for every ordinal `β`, there exist `H > β` (`ClosedRank H`)
and an internally elementary embedding `r : vRank H ≺ vRank H` with a critical point `< δ`. -/
def IntCofinalRankEmb (δ : V) : Prop :=
  Ord δ ∧ ∀ β, Ord β →
    ∃ H r, ClosedRank H ∧ β ∈ H ∧ IsIntElem (vRank H) r ∧ ∃ c, CriticalAt r c ∧ c ∈ δ

/-- `LeastIntCofinalRankEmb κ`: `κ` is the least ordinal with `IntCofinalRankEmb κ`. -/
def LeastIntCofinalRankEmb (κ : V) : Prop :=
  IntCofinalRankEmb κ ∧ ∀ δ, δ ∈ κ → ¬ IntCofinalRankEmb δ

/-- **Theorem 3(a) (`extendible_intI3_implies_cofinalRankEmb_below_kappa`)**:
Under `ChoicelessExtendible κ` + `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
`IntCofinalRankEmb (succ c)` holds with **`succ c ∈ κ`** (and therefore `IntCofinalRankEmb κ` holds too)!
Valid even in externally nonstandard models of `ZF` via `UP.isIntElemRelM` and `isIntElemRelM_iff`. -/
theorem extendible_intI3_implies_cofinalRankEmb_below_kappa {κ q c : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    succ c ∈ κ ∧ IntCofinalRankEmb (succ c) ∧ IntCofinalRankEmb κ := by
  have cκ : ClosedRank κ := he.closedRank
  have hscκ : succ c ∈ κ := cκ.limit c hcκ
  have hsub : IntCofinalRankEmb (succ c) := by
    refine ⟨cqc.1.succ, fun β oβ => ?_⟩
    obtain ⟨α, cα, hbinα⟩ := exists_closedRank_above (ord_bin_local he.1 oβ)
    have hκα : κ ∈ α := cα.ord.subset_mem he.1 hbinα (fun _ h => mem_bin.mpr (.inl h))
    have hβα : β ∈ α := cα.ord.subset_mem oβ hbinα (fun _ h => mem_bin.mpr (.inr h))
    obtain ⟨θ, p, cθ, ep, cp, hαpκ⟩ := he.2 α cα hκα
    obtain ⟨oH, ep₁, happ⟩ := ep.restrict_vRank_succ cα cθ he.1 hκα
    let p₁ := graph (vRank (succ κ)) (app p)
    have cp₁ : CriticalAt p₁ κ := by
      refine ⟨cp.1, ?_, fun x hx => ?_⟩
      · rw [happ κ (ord_mem_vRank he.1.succ (self_mem_succ κ))]; exact cp.2.1
      · rw [happ x (ord_mem_vRank he.1.succ (mem_succ.mpr (.inl hx)))]; exact cp.2.2 x hx
    have cH : ClosedRank (app p κ) := (OneExtendible.props he.1 oH ep₁ cp₁).2.2.2.2
    have hβH : β ∈ app p κ := oH.mem_trans hαpκ hβα
    have hMα : IsVModel (vRank α) := Or.inl ⟨α, cα, rfl⟩
    have hMθ : IsVModel (vRank θ) := Or.inl ⟨θ, cθ, rfl⟩
    have hκM : κ ∈ vRank α := ord_mem_vRank cα.ord hκα
    have hVκM : vRank κ ∈ vRank α := vRank_mem_vRank cα.ord hκα
    have hqM : q ∈ vRank α :=
      trans_vRank cα.ord _ (vRank_limit_funcs cα.ord cα.omega_mem cα.limit hVκM hVκM)
        q (mem_funcs.mpr hq.1)
    have hcM : c ∈ vRank α := ord_mem_vRank cα.ord (cα.ord.mem_trans hκα hcκ)
    have h_app_Vκ : app p (vRank κ) = vRank (app p κ) := by
      have h1 := (UP_emb2_ext (UP.isVRankM UT.last.old .last) hMα hMθ ep hκM hVκM).mp
        ((isVRankM_iff hMα he.1 hκM hVκM).mpr rfl)
      exact (isVRankM_iff hMθ oH (ep.1.app hκM) (ep.1.app hVκM)).mp h1
    have hHθ : app p κ ∈ θ := ord_of_mem_vRank cθ.ord oH (ep.1.app hκM)
    have hint_img : IsIntElem (vRank (app p κ)) (app p q) := by
      have hsrc : IsIntElemRelM (vRank α) (vRank κ) q := (isIntElemRelM_iff cκ cα hκα).mpr hq
      have h1 := (UP_emb2_ext (UP.isIntElemRelM UT.last.old .last) hMα hMθ ep hVκM hqM).mp hsrc
      rw [h_app_Vκ] at h1
      exact (isIntElemRelM_iff cH cθ hHθ).mp h1
    have hcrit_img : CriticalAt (app p q) c := by
      refine ⟨cqc.1, ?_, fun x hx => ?_⟩
      · have hcVκ : c ∈ vRank κ := ord_mem_vRank he.1 hcκ
        have hqcVκ : app q c ∈ vRank κ := hq.1.app hcVκ
        have hqcM : app q c ∈ vRank α := trans_vRank cα.ord _ hVκM _ hqcVκ
        have hpair_q : op c (app q c) ∈ q := hq.1.op_mem.mpr ⟨hcVκ, rfl⟩
        have hpair_M : op c (app q c) ∈ vRank α :=
          vRank_limit_op cα.ord cα.omega_mem (fun γ hγ => cα.limit γ hγ) hcM hqcM
        have h_op : app p (op c (app q c)) = op (app p c) (app p (app q c)) :=
          ElemEmb.op_map (trans_vRank cα.ord) (trans_vRank cθ.ord) ep hpair_M
        have hpair_img : op (app p c) (app p (app q c)) ∈ app p q :=
          h_op ▸ (ep.preserves hpair_M hqM).mp hpair_q
        rw [cp.2.2 c hcκ] at hpair_img
        have happ_eq : app (app p q) c = app p (app q c) :=
          (hint_img.1.op_mem.mp hpair_img).2.symm
        rw [happ_eq]
        intro heq
        have heq' : app p (app q c) = app p c := heq.trans (cp.2.2 c hcκ).symm
        have hinj : app q c = c := by
          let v : Bool → V := fun | false => app q c | true => c
          have hv : ∀ k, v k ∈ vRank α := fun | false => hqcM | true => hcM
          exact (ep.2 (Formula.eq false true) v hv).mpr heq'
        exact cqc.2.1 hinj
      · have hxκ : x ∈ κ := he.1.mem_trans hcκ hx
        have hxVκ : x ∈ vRank κ := ord_mem_vRank he.1 hxκ
        have hxM : x ∈ vRank α := trans_vRank cα.ord _ hVκM _ hxVκ
        have hpair_q : op x x ∈ q := hq.1.op_mem.mpr ⟨hxVκ, (cqc.2.2 x hx).symm⟩
        have hpair_M : op x x ∈ vRank α :=
          vRank_limit_op cα.ord cα.omega_mem (fun γ hγ => cα.limit γ hγ) hxM hxM
        have h_op : app p (op x x) = op (app p x) (app p x) :=
          ElemEmb.op_map (trans_vRank cα.ord) (trans_vRank cθ.ord) ep hpair_M
        have hpair_img : op (app p x) (app p x) ∈ app p q :=
          h_op ▸ (ep.preserves hpair_M hqM).mp hpair_q
        rw [cp.2.2 x hxκ] at hpair_img
        exact (hint_img.1.op_mem.mp hpair_img).2.symm
    exact ⟨app p κ, app p q, cH, hβH, hint_img, c, hcrit_img, self_mem_succ c⟩
  have hκ_emb : IntCofinalRankEmb κ :=
    ⟨he.1, fun β oβ => by
      obtain ⟨H, r, cH, hβH, hr, c', hcr', hc'⟩ := hsub.2 β oβ
      have hc'κ : c' ∈ κ := by
        rcases mem_succ.mp hc' with hlt | rfl
        · exact he.1.mem_trans hcκ hlt
        · exact hcκ
      exact ⟨H, r, cH, hβH, hr, c', hcr', hc'κ⟩⟩
  exact ⟨hscκ, hsub, hκ_emb⟩

/-- **Theorem 3(b) (`no_extendible_intI3_with_no_smaller_cofinalRankEmb`, `⊢ False`)**:
Refutes any `ChoicelessExtendible κ` + `IsIntElem (vRank κ) q` having no `δ ∈ κ` with
`IntCofinalRankEmb δ`. -/
theorem no_extendible_intI3_with_no_smaller_cofinalRankEmb {κ q c : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hnone : ∀ δ, δ ∈ κ → ¬ IntCofinalRankEmb δ) :
    False := by
  obtain ⟨hscκ, hsub, _⟩ := extendible_intI3_implies_cofinalRankEmb_below_kappa he hq cqc hcκ
  exact hnone (succ c) hscκ hsub

/-- **Theorem 3(c) (`no_leastIntCofinalRankEmb_with_extendible_intI3`, `⊢ False`)**:
`LeastIntCofinalRankEmb κ ∧ ChoicelessExtendible κ ∧ IsIntElem (vRank κ) q ∧ CriticalAt q c ∧ c ∈ κ → False`. -/
theorem no_leastIntCofinalRankEmb_with_extendible_intI3 {κ q c : V}
    (hl : LeastIntCofinalRankEmb κ)
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    False :=
  no_extendible_intI3_with_no_smaller_cofinalRankEmb he hq cqc hcκ hl.2

/-! ## Section 7: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_unconditional_second_crit_above_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      let ρ := app (kRank κ κ) (trace p κ κ)
      ∃ t₀ c₀ γ,
        Elementary (vRank κ) t₀ ∧
        Elementary (vRank H) (app p t₀) ∧
        app (app p t₀) κ = κ ∧
        CriticalAt (app p t₀) c₀ ∧ c₀ ∈ κ ∧
        ρ ∈ ketonenSup κ ∧
        ρ ∈ app (app p t₀) ρ ∧
        κ ∈ γ ∧ γ ⊆ ρ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧
        γ ∈ app (app p t₀) γ ∧
        ∀ α, κ ∈ α → α ∈ γ → app (app p t₀) α = α :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_unconditional_second_crit_above_kappa oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.extendible_intI3_unconditional_second_crit_above_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c β : V,
      ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      Ord β →
      ∃ H p₁ t₀ c₀ γ,
        Ord H ∧ ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
        ElemEmb (vRank (succ κ)) (vRank (succ H)) p₁ ∧ CriticalAt p₁ κ ∧
        Elementary (vRank κ) t₀ ∧
        Elementary (vRank H) (app p₁ t₀) ∧
        app (app p₁ t₀) κ = κ ∧
        CriticalAt (app p₁ t₀) c₀ ∧ c₀ ∈ κ ∧
        app (kRank κ κ) (trace p₁ κ κ) ∈ app (app p₁ t₀) (app (kRank κ κ) (trace p₁ κ κ)) ∧
        κ ∈ γ ∧ γ ⊆ app (kRank κ κ) (trace p₁ κ κ) ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧
        γ ∈ app (app p₁ t₀) γ ∧
        ∀ α, κ ∈ α → α ∈ γ → app (app p₁ t₀) α = α :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_unconditional_second_crit_above_kappa he hq cqc hcκ oβ

theorem ModelsZFAxioms.extendible_intI3_cofinal_second_crit_below_ketonenSup
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c : V,
      ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ B, Ord B ∧ κ ⊆ B ∧ ∀ β, Ord β →
        ∃ H r₀ c₀ γ,
          ClosedRank H ∧ β ∈ H ∧ Elementary (vRank H) r₀ ∧
          app r₀ κ = κ ∧ CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
          κ ∈ γ ∧ γ ∈ B ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
          ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α :=
  letI := m.modelsZF.interface
  fun _ _ _ he hq cqc hcκ =>
    Bk.extendible_intI3_cofinal_second_crit_below_ketonenSup he hq cqc hcκ

theorem ModelsZFAxioms.extendible_intI3_implies_cofinalRankEmb_below_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c : V,
      ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      succ c ∈ κ ∧ IntCofinalRankEmb (succ c) ∧ IntCofinalRankEmb κ :=
  letI := m.modelsZF.interface
  fun _ _ _ he hq cqc hcκ =>
    Bk.extendible_intI3_implies_cofinalRankEmb_below_kappa he hq cqc hcκ

theorem ModelsZFAxioms.no_extendible_intI3_with_no_smaller_cofinalRankEmb
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c : V,
      ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      (∀ δ, δ ∈ κ → ¬ IntCofinalRankEmb δ) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ he hq cqc hcκ hnone =>
    Bk.no_extendible_intI3_with_no_smaller_cofinalRankEmb he hq cqc hcκ hnone

theorem ModelsZFAxioms.no_leastIntCofinalRankEmb_with_extendible_intI3
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c : V,
      LeastIntCofinalRankEmb κ →
      ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ hl he hq cqc hcκ =>
    Bk.no_leastIntCofinalRankEmb_with_extendible_intI3 hl he hq cqc hcκ

end ExtendibleIntI3CofinalSecondCritCliff
end
end Bk

#print axioms Bk.exists_closedRank_above
#print axioms Bk.oneExtendible_intI3_unconditional_second_crit_above_kappa
#print axioms Bk.extendible_intI3_unconditional_second_crit_above_kappa
#print axioms Bk.extendible_intI3_cofinal_second_crit_below_ketonenSup
#print axioms Bk.extendible_intI3_implies_cofinalRankEmb_below_kappa
#print axioms Bk.no_extendible_intI3_with_no_smaller_cofinalRankEmb
#print axioms Bk.no_leastIntCofinalRankEmb_with_extendible_intI3
#print axioms Bk.ModelsZFAxioms.oneExtendible_intI3_unconditional_second_crit_above_kappa
#print axioms Bk.ModelsZFAxioms.extendible_intI3_unconditional_second_crit_above_kappa
#print axioms Bk.ModelsZFAxioms.extendible_intI3_cofinal_second_crit_below_ketonenSup
#print axioms Bk.ModelsZFAxioms.extendible_intI3_implies_cofinalRankEmb_below_kappa
#print axioms Bk.ModelsZFAxioms.no_extendible_intI3_with_no_smaller_cofinalRankEmb
#print axioms Bk.ModelsZFAxioms.no_leastIntCofinalRankEmb_with_extendible_intI3
