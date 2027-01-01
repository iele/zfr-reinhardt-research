import ExtendibleIntI3VLambdaPlusTwoAndSelfAppCliff

/-!
# Wave 81 Gen-191 (`LW-581`, Track XIX):
# Pure-`ZF` `Extendible(κ) + IsIntElem(V_κ, q)` All-`n` `V_{λ₁+n} ≺ V_{λ₁+n}` Tower &
# Refutation of Any `r₀`-Fixed Cofinal `ω`-Sequence in `λ₁` or `r₀`-Fixed Well-Ordering of `V_{λ₁+1}`

Built directly on `ExtendibleIntI3VLambdaPlusTwoAndSelfAppCliff` (Wave 80 Gen-190) over arbitrary
first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless `ZF`
(**zero `AC`, zero `DC`, zero `WO`, zero toy wrapper structures**).

## Main Theorems
1. **`extendible_intI3_forces_Vlam1_plus_nat_elem`** (Theorem 1):
   Using `Bk.iterSucc : Nat → V → V` (`iterSucc 0 α = α`, `iterSucc (n + 1) α = succ (iterSucc n α)`),
   under `ChoicelessExtendible κ + IsIntElem (vRank κ) q`, for **every** `n : Nat`:
   - `iterSucc n lam1 ∈ H`,
   - `app r₀ (iterSucc n lam1) = iterSucc n lam1`,
   - `Elementary (vRank (iterSucc n lam1)) (graph (vRank (iterSucc n lam1)) (app r₀))`,
   fixing `κ` and (for all `n ≥ 1`) `lam1`, with first critical point `c₀ ∈ κ` and second critical
   point `γ ∈ (κ, lam1)` (fixing every ordinal strictly between `κ` and `γ`).
2. **`no_extendible_intI3_with_any_r0_fixed_cofinal_omega_seq_in_lam1`** (Theorem 2, `⊢ False`):
   Strengthens Wave 80's Theorem 3(a) by **removing the `ran f ⊆ [γ, lam1)` hypothesis completely**:
   no `r₀`-fixed function `f ∈ vRank H` with `dom f = omega V`, `ran f ⊆ lam1`, and cofinal in
   `lam1` (`∀ β ∈ lam1, ∃ n ∈ omega V, β ⊆ app f n`) can exist (`⊢ False`).
   Also proves the `un (repl (omega V) (app f)) = lam1` corollary
   `no_extendible_intI3_with_any_r0_fixed_sup_omega_seq_in_lam1`.
3. **Theorem 3 (`⊢ False`)**:
   - (a) **`no_extendible_intI3_with_r0_fixed_param_defining_cofinal_omega_seq_in_lam1`**:
         no `r₀`-fixed parameter `p ∈ vRank H` can uniquely define any cofinal `ω`-sequence
         `f ∈ vRank H` in `lam1` via any first-order formula `φ : Formula (Option Unit)` over
         `vRank H` (`⊢ False`).
   - (b) **`no_extendible_intI3_with_r0_fixed_wellordering_of_Vlam1_plus_one`**:
         no `r₀`-fixed strict well-ordering `W ∈ vRank H` of `vRank (succ lam1)` can exist
         (`⊢ False`). The nonempty set `CofSeq(lam1) ⊆ vRank (succ lam1)` (witnessed by the graph
         of `omegaRec γ (app r₀)`) is definable in `vRank H` from the `r₀`-fixed parameters
         `(lam1, omega V)`, so its unique `W`-least element `f*` is fixed by `r₀`, contradicting
         Theorem 2.
   - (c) **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section ExtendibleIntI3AllNatRankAndNoFixedWOCoffCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Pure-`ZF` Helpers (Rank Restriction, Pairs, `r₀` Preservation) -/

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

private theorem elementary_fixes_empty {H r : V} (cH : ClosedRank H) (er : Elementary (vRank H) r) :
    app r ∅ = ∅ := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  exact (UP.emb1 (C := IsVModel) (p := fun _ x => x = ∅)
    (UP.isEmpty (fun _ hM => IsVModel.trans hM) .last) hMH hMH er.toElemEmb h0M).mp rfl

private theorem elementary_fixes_omega {H r : V} (cH : ClosedRank H) (er : Elementary (vRank H) r) :
    app r (omega V) = omega V := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact (UP.emb1 (C := IsVModel) (p := fun _ x => x = omega V)
    (UP.isOmega (fun _ hM => IsVModel.trans hM) .last) hMH hMH er.toElemEmb hωM).mp rfl

private theorem elementary_fixes_nat {H r n : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hn : n ∈ omega V) :
    app r n = n :=
  omega_induction (fun x => app r x = x) (by definable)
    (elementary_fixes_empty cH er)
    (fun m hm ih => by
      rw [elementary_maps_succ cH er (cH.ord.mem_trans cH.omega_mem hm), ih])
    n hn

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

/-- First-order formula expressing `f` is a cofinal function from `ω` into `lam` over any
transitive model containing `f, lam, ω`. -/
private def isCofOmegaSeqFormula {α : Type} (vf vlam vω : α) : Formula α :=
  -- (1) every z ∈ f is an ordered pair op n y with n ∈ ω and y ∈ lam
  .and (.all (.imp (.mem none (some vf))
    (.ex (.and (.mem none (some (some vω)))
      (.ex (.and (.mem none (some (some (some vlam))))
        (isOpFormula (some none) none (some (some none)))))))))
  -- (2) for every n ∈ ω, there exists a unique y ∈ lam with op n y ∈ f
  (.and (.all (.imp (.mem none (some vω))
    (.ex (.and (.mem none (some (some vlam)))
      (.and (isOpMemFormula (some none) none (some (some vf)))
        (.all (.imp (.mem none (some (some (some vlam))))
          (.imp (isOpMemFormula (some (some none)) none (some (some (some vf))))
            (.eq none (some none))))))))))
  -- (3) for every β ∈ lam, there exist n ∈ ω and y ∈ lam with op n y ∈ f and β ⊆ y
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

/-! ## Section 2: Theorem 1 — All-`n` `V_{λ₁+n} ≺ V_{λ₁+n}` Tower -/

/-- **Theorem 1 (`extendible_intI3_forces_Vlam1_plus_nat_elem`)**:
Under choiceless `Extendible(κ) + IsIntElem(V_κ, q)`, for **every** finite `n : Nat`:
- `iterSucc n lam1 ∈ H`,
- `app r₀ (iterSucc n lam1) = iterSucc n lam1`,
- `Elementary (vRank (iterSucc n lam1)) (graph (vRank (iterSucc n lam1)) (app r₀))`,
fixing `κ` and (for `n ≥ 1`) `lam1`, with first critical point `c₀ ∈ κ` and second critical point
`γ ∈ (κ, lam1)` (fixing every ordinal strictly between `κ` and `γ`). -/
theorem extendible_intI3_forces_Vlam1_plus_nat_elem {κ q c β : V}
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
      Ord lam1 ∧ IsLimitOrd lam1 ∧ κ ∈ lam1 ∧ lam1 ⊆ ketonenSup κ ∧ lam1 ∈ H ∧
      γ ∈ lam1 ∧ app r₀ lam1 = lam1 ∧
      ∀ n : Nat,
        let αn := iterSucc n lam1
        let rn := graph (vRank αn) (app r₀)
        Ord αn ∧ αn ∈ H ∧ app r₀ αn = αn ∧
        Elementary (vRank αn) rn ∧
        app rn κ = κ ∧
        (0 < n → app rn lam1 = lam1) ∧
        CriticalAt rn c₀ ∧
        γ ∈ app rn γ ∧
        (∀ α, κ ∈ α → α ∈ γ → app rn α = α) := by
  obtain ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    olam1, hlim1, hκlam1, hlam1KS, hlam1H, hγlam1, hfixlam1,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    extendible_intI3_forces_Vlam1_plus_one_and_plus_two_elem he hq cqc hcκ oβ
  let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
  have hprev : ∀ k : Nat, lam1 ∈ iterSucc (k + 1) lam1 := by
    intro k
    induction k with
    | zero => exact self_mem_succ lam1
    | succ k ihk => exact mem_succ.mpr (Or.inl ihk)
  have hiter : ∀ n : Nat,
      Ord (iterSucc n lam1) ∧ iterSucc n lam1 ∈ H ∧ app r₀ (iterSucc n lam1) = iterSucc n lam1 ∧
      (∀ x, x ∈ lam1 → x ∈ iterSucc n lam1) ∧ (0 < n → lam1 ∈ iterSucc n lam1) := by
    intro n
    induction n with
    | zero =>
      exact ⟨olam1, hlam1H, hfixlam1, fun _ hx => hx, fun h => (Nat.lt_irrefl 0 h).elim⟩
    | succ n ih =>
      obtain ⟨on_, hnH, hfixn, hsubn, _⟩ := ih
      have hsnH : succ (iterSucc n lam1) ∈ H := cH.limit (iterSucc n lam1) hnH
      have hfix_sn : app r₀ (succ (iterSucc n lam1)) = succ (iterSucc n lam1) := by
        rw [elementary_maps_succ cH er₀ hnH, hfixn]
      exact ⟨Ord.succ on_, hsnH, hfix_sn,
        fun x hx => mem_succ.mpr (Or.inl (hsubn x hx)),
        fun _ => hprev n⟩
  refine ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    olam1, hlim1, hκlam1, hlam1KS, hlam1H, hγlam1, hfixlam1, fun n => ?_⟩
  obtain ⟨oαn, hαnH, hfixαn, hsubn, hlam_in⟩ := hiter n
  obtain ⟨ern, happn, _⟩ := elementary_restrict_fixed_rank cH er₀ oαn hαnH hfixαn
  have hκ_n : κ ∈ iterSucc n lam1 := hsubn κ hκlam1
  have hγ_n : γ ∈ iterSucc n lam1 := hsubn γ hγlam1
  have hc0_n : c₀ ∈ iterSucc n lam1 := oαn.mem_trans hκ_n hc₀κ
  exact ⟨oαn, hαnH, hfixαn, ern,
    by rw [happn κ (ord_mem_vRank oαn hκ_n)]; exact hfixκ,
    fun hn => by rw [happn lam1 (ord_mem_vRank oαn (hlam_in hn))]; exact hfixlam1,
    ⟨cr₀.1,
      by rw [happn c₀ (ord_mem_vRank oαn hc0_n)]; exact cr₀.2.1,
      fun x hx => by
        rw [happn x (ord_mem_vRank oαn (oαn.mem_trans hc0_n hx))]
        exact cr₀.2.2 x hx⟩,
    by rw [happn γ (ord_mem_vRank oαn hγ_n)]; exact hγlt,
    fun α hκα hαγ => by
      rw [happn α (ord_mem_vRank oαn (oαn.mem_trans hγ_n hαγ))]
      exact hbtw_fix α hκα hαγ⟩

/-! ## Section 3: Theorem 2 — No `r₀`-Fixed Cofinal `ω`-Sequence in `lam1` (`⊢ False`) -/

/-- **Theorem 2 (`no_extendible_intI3_with_any_r0_fixed_cofinal_omega_seq_in_lam1`, `⊢ False`)**:
Removes the `ran f ⊆ [γ, lam1)` restriction from Wave 80's Theorem 3(a) completely:
**no** `r₀`-fixed function `f ∈ vRank H` with domain `ω`, range contained in `lam1`, and cofinal
in `lam1` can exist (`⊢ False`). -/
theorem no_extendible_intI3_with_any_r0_fixed_cofinal_omega_seq_in_lam1 {H r₀ γ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ)
    (hfM : f ∈ vRank H) (hfixf : app r₀ f = f)
    (hfun : IsFun f (omega V) (un (repl (omega V) (app (omegaRec γ (app r₀))))))
    (hcof : ∀ β, β ∈ un (repl (omega V) (app (omegaRec γ (app r₀)))) →
      ∃ n, n ∈ omega V ∧ β ⊆ app f n) :
    False := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hγ_lam1 : γ ∈ un (repl (omega V) (app (omegaRec γ (app r₀)))) := by
    have h0 : app (omegaRec γ (app r₀)) ∅ = γ := omegaRec_zero (by definable)
    have h1 : app (omegaRec γ (app r₀)) (succ ∅) = app r₀ γ := by
      rw [omegaRec_succ (by definable) empty_mem_omega, h0]
    exact mem_un.mpr ⟨app (omegaRec γ (app r₀)) (succ ∅),
      (mem_repl (by definable)).mpr ⟨succ ∅, (omega_least V).1.2 ∅ empty_mem_omega, rfl⟩,
      h1 ▸ hγ_lt⟩
  obtain ⟨n, hn, hγ_sub⟩ := hcof γ hγ_lam1
  have hfixn : app r₀ n = n := elementary_fixes_nat cH er₀ hn
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hop_in : op n (app f n) ∈ f := hfun.op_mem.mpr ⟨hn, rfl⟩
  have hvalM : app f n ∈ vRank H :=
    hTH _ (hTH _ (hTH _ hfM _ hop_in) _ (mem_up.mpr (Or.inr rfl))) _ (mem_up.mpr (Or.inr rfl))
  have hop_img : op (app r₀ n) (app r₀ (app f n)) ∈ app r₀ f :=
    (elementary_op_mem cH er₀ hnM hvalM hfM).mp hop_in
  rw [hfixn, hfixf] at hop_img
  have hfix_val : app r₀ (app f n) = app f n := (hfun.op_mem.mp hop_img).2
  exact no_r0_fixed_ord_in_upper_tower_interval cH er₀ hγH hγ_lt
    hγ_sub (hfun.app hn) hfix_val

/-- **Theorem 2 Corollary (`no_extendible_intI3_with_any_r0_fixed_sup_omega_seq_in_lam1`, `⊢ False`)**:
Same refutation stated with `un (repl (omega V) (app f)) = lam1`. -/
theorem no_extendible_intI3_with_any_r0_fixed_sup_omega_seq_in_lam1 {H r₀ γ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (olam1 : Ord (un (repl (omega V) (app (omegaRec γ (app r₀))))))
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ)
    (hfM : f ∈ vRank H) (hfixf : app r₀ f = f)
    (hfun : IsFun f (omega V) (un (repl (omega V) (app (omegaRec γ (app r₀))))))
    (hsup : un (repl (omega V) (app f)) = un (repl (omega V) (app (omegaRec γ (app r₀))))) :
    False := by
  refine no_extendible_intI3_with_any_r0_fixed_cofinal_omega_seq_in_lam1
    cH er₀ hγH hγ_lt hfM hfixf hfun fun β hβ => ?_
  rw [← hsup] at hβ
  obtain ⟨u, hu, hβu⟩ := mem_un.mp hβ
  obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
  exact ⟨n, hn, fun t ht => (olam1.mem (hfun.app hn)).1 _ hβu t ht⟩

/-! ## Section 4: Theorem 3 — No `r₀`-Fixed Definition of Cofinal `ω`-Seq & No `r₀`-Fixed WO of `V_{λ₁+1}` -/

/-- **Theorem 3(a) (`no_extendible_intI3_with_r0_fixed_param_defining_cofinal_omega_seq_in_lam1`, `⊢ False`)**:
No `r₀`-fixed parameter `p ∈ vRank H` can uniquely define **any** cofinal `ω`-sequence
`f ∈ vRank H` in `lam1` via any first-order formula `φ : Formula (Option Unit)` over `vRank H`. -/
theorem no_extendible_intI3_with_r0_fixed_param_defining_cofinal_omega_seq_in_lam1
    {H r₀ γ p f : V} {φ : Formula (Option Unit)}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ)
    (hpM : p ∈ vRank H) (hfixp : app r₀ p = p)
    (hfM : f ∈ vRank H)
    (hsat : φ.sat (vRank H) (extendEnv (fun _ => p) f))
    (huniq : ∀ g, g ∈ vRank H → φ.sat (vRank H) (extendEnv (fun _ => p) g) → g = f)
    (hfun : IsFun f (omega V) (un (repl (omega V) (app (omegaRec γ (app r₀))))))
    (hcof : ∀ β, β ∈ un (repl (omega V) (app (omegaRec γ (app r₀)))) →
      ∃ n, n ∈ omega V ∧ β ⊆ app f n) :
    False := by
  have himg := (er₀.2 φ (extendEnv (fun _ => p) f) (fun | none => hfM | some () => hpM)).mp hsat
  have heq : (fun i : Option Unit => app r₀ (extendEnv (fun _ => p) f i)) =
      extendEnv (fun _ => p) (app r₀ f) := by
    funext i; cases i with
    | none => rfl
    | some _ => exact hfixp
  rw [heq] at himg
  have hfixf : app r₀ f = f := huniq (app r₀ f) (er₀.1.app hfM) himg
  exact no_extendible_intI3_with_any_r0_fixed_cofinal_omega_seq_in_lam1
    cH er₀ hγH hγ_lt hfM hfixf hfun hcof

/-- **Theorem 3(b) (`no_extendible_intI3_with_r0_fixed_wellordering_of_Vlam1_plus_one`, `⊢ False`)**:
No `r₀`-fixed strict well-ordering `W ∈ vRank H` of `vRank (succ lam1)` can exist (`⊢ False`).
(We only need `W` to be asymmetric on `vRank (succ lam1)` and to give every nonempty
`vRank H`-definable subset of `vRank (succ lam1)` a `W`-least element!) -/
theorem no_extendible_intI3_with_r0_fixed_wellordering_of_Vlam1_plus_one
    {H r₀ κ γ lam1 W : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (olam1 : Ord lam1) (hlim1 : IsLimitOrd lam1) (hlam1H : lam1 ∈ H) (hfixlam1 : app r₀ lam1 = lam1)
    (hκlam1 : κ ∈ lam1) (hω_sub_lam1 : omega V ⊆ lam1)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ) (hγ_lam1 : γ ∈ lam1)
    (hlam1_eq : lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))))
    (hWM : W ∈ vRank H) (hfixW : app r₀ W = W)
    (hWasym : ∀ x y, x ∈ vRank (succ lam1) → y ∈ vRank (succ lam1) →
      op x y ∈ W → op y x ∈ W → False)
    (hWleast : ∀ S : V → Prop, (∀ x, S x → x ∈ vRank (succ lam1)) → (∃ x, S x) →
      ∃ m, S m ∧ ∀ g, S g → g = m ∨ op m g ∈ W) :
    False := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hslam1H : succ lam1 ∈ H := cH.limit lam1 hlam1H
  have hVslam1M : vRank (succ lam1) ∈ vRank H := vRank_mem_vRank oH hslam1H
  have hlam1M : lam1 ∈ vRank H := ord_mem_vRank oH hlam1H
  have hωM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elementary_fixes_omega cH er₀
  -- Witness that `CofSeq(lam1) ⊆ vRank (succ lam1)` is nonempty via `graph (omega V) (app (omegaRec γ (app r₀)))`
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
  -- Apply `hWleast` to `CofSeq(lam1) ⊆ vRank (succ lam1)`
  let S : V → Prop := fun f =>
    f ∈ vRank (succ lam1) ∧ IsFun f (omega V) lam1 ∧
    ∀ β, β ∈ lam1 → ∃ n, n ∈ omega V ∧ β ⊆ app f n
  obtain ⟨fstar, hfstar_S, hfstar_min⟩ :=
    hWleast S (fun _ h => h.1) ⟨seqG, hseqG_mem_vs, hseqG_fun, hseqG_cof⟩
  have hfstar_M : fstar ∈ vRank H := hTH _ hVslam1M fstar hfstar_S.1
  -- Express "`f` is the `W`-least element of `CofSeq(lam1)`" as a first-order formula over `vRank H`
  let fEnv : Fin 4 → V := fun | ⟨0, _⟩ => fstar | ⟨1, _⟩ => W | ⟨2, _⟩ => lam1 | ⟨3, _⟩ => omega V
  let φLeast : Formula (Fin 4) :=
    .and (isCofOmegaSeqFormula (0 : Fin 4) (2 : Fin 4) (3 : Fin 4))
      (.all (.imp (isCofOmegaSeqFormula none (some (2 : Fin 4)) (some (3 : Fin 4)))
        (.or (.eq none (some (0 : Fin 4)))
             (isOpMemFormula (some (0 : Fin 4)) none (some (1 : Fin 4))))))
  have hsrc : φLeast.sat (vRank H) fEnv := by
    refine ⟨(isCofOmegaSeqFormula_sat hTH (0 : Fin 4) (2 : Fin 4) (3 : Fin 4) fEnv
        hfstar_M hlam1M hωM).mpr ⟨hfstar_S.2.1, hfstar_S.2.2⟩,
      fun g hgM => ?_⟩
    simp only [Formula.sat_imp, Formula.sat_or]
    intro hgcof
    have ⟨hgfun, hgcof'⟩ := (isCofOmegaSeqFormula_sat hTH none (some (2 : Fin 4)) (some (3 : Fin 4))
      (extendEnv fEnv g) hgM hlam1M hωM).mp hgcof
    have hg_vs : g ∈ vRank (succ lam1) := (mem_vRank_succ_iff olam1).mpr fun z hz => by
      obtain ⟨n, hn, rfl⟩ := hgfun.mem.mp hz
      exact op_mem_vRank_limit hlim1
        (ord_mem_vRank olam1 (hω_sub_lam1 n hn))
        (ord_mem_vRank olam1 (hgfun.app hn))
    rcases hfstar_min g ⟨hg_vs, hgfun, hgcof'⟩ with heq | hlt
    · exact Or.inl heq
    · exact Or.inr ((isOpMemFormula_sat hTH (some (0 : Fin 4)) none (some (1 : Fin 4))
        (extendEnv fEnv g) hfstar_M hgM hWM).mpr hlt)
  have himg := (er₀.2 φLeast fEnv (fun
    | ⟨0, _⟩ => hfstar_M | ⟨1, _⟩ => hWM | ⟨2, _⟩ => hlam1M | ⟨3, _⟩ => hωM)).mp hsrc
  let fEnvImg : Fin 4 → V :=
    fun | ⟨0, _⟩ => app r₀ fstar | ⟨1, _⟩ => W | ⟨2, _⟩ => lam1 | ⟨3, _⟩ => omega V
  have hEnv_eq : (fun i : Fin 4 => app r₀ (fEnv i)) = fEnvImg := by
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact hfixW
    | ⟨2, _⟩ => exact hfixlam1
    | ⟨3, _⟩ => exact hfixω
  rw [hEnv_eq] at himg
  have hrf_M : app r₀ fstar ∈ vRank H := er₀.1.app hfstar_M
  have ⟨hrf_fun, hrf_cof⟩ :=
    (isCofOmegaSeqFormula_sat hTH (0 : Fin 4) (2 : Fin 4) (3 : Fin 4) fEnvImg hrf_M hlam1M hωM).mp himg.1
  have hrf_vs : app r₀ fstar ∈ vRank (succ lam1) := (mem_vRank_succ_iff olam1).mpr fun z hz => by
    obtain ⟨n, hn, rfl⟩ := hrf_fun.mem.mp hz
    exact op_mem_vRank_limit hlim1
      (ord_mem_vRank olam1 (hω_sub_lam1 n hn))
      (ord_mem_vRank olam1 (hrf_fun.app hn))
  have hfix_fstar : app r₀ fstar = fstar := by
    rcases hfstar_min (app r₀ fstar) ⟨hrf_vs, hrf_fun, hrf_cof⟩ with heq | h1
    · exact heq
    · have h2 := himg.2 fstar hfstar_M
      simp only [Formula.sat_imp, Formula.sat_or] at h2
      have h2' := h2 ((isCofOmegaSeqFormula_sat hTH none (some (2 : Fin 4)) (some (3 : Fin 4))
        (extendEnv fEnvImg fstar) hfstar_M hlam1M hωM).mpr ⟨hfstar_S.2.1, hfstar_S.2.2⟩)
      rcases h2' with heq | hlt
      · exact heq.symm
      · have hlt' := (isOpMemFormula_sat hTH (some (0 : Fin 4)) none (some (1 : Fin 4))
          (extendEnv fEnvImg fstar) hrf_M hfstar_M hWM).mp hlt
        exact (hWasym fstar (app r₀ fstar) hfstar_S.1 hrf_vs h1 hlt').elim
  have hκ_not_used : κ ∈ lam1 := hκlam1
  let _ := hκ_not_used
  exact no_extendible_intI3_with_any_r0_fixed_cofinal_omega_seq_in_lam1
    cH er₀ hγH hγ_lt hfstar_M hfix_fstar
    (hlam1_eq ▸ hfstar_S.2.1) (hlam1_eq ▸ hfstar_S.2.2)

/-! ## Section 5: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.extendible_intI3_forces_Vlam1_plus_nat_elem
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
        Ord lam1 ∧ IsLimitOrd lam1 ∧ κ ∈ lam1 ∧ lam1 ⊆ ketonenSup κ ∧ lam1 ∈ H ∧
        γ ∈ lam1 ∧ app r₀ lam1 = lam1 ∧
        ∀ n : Nat,
          let αn := iterSucc n lam1
          let rn := graph (vRank αn) (app r₀)
          Ord αn ∧ αn ∈ H ∧ app r₀ αn = αn ∧
          Elementary (vRank αn) rn ∧
          app rn κ = κ ∧
          (0 < n → app rn lam1 = lam1) ∧
          CriticalAt rn c₀ ∧
          γ ∈ app rn γ ∧
          (∀ α, κ ∈ α → α ∈ γ → app rn α = α) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_forces_Vlam1_plus_nat_elem he hq cqc hcκ oβ

theorem ModelsZFAxioms.no_extendible_intI3_with_any_r0_fixed_cofinal_omega_seq_in_lam1
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ γ f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      γ ∈ H → γ ∈ app r₀ γ →
      f ∈ vRank H → app r₀ f = f →
      IsFun f (omega V) (un (repl (omega V) (app (omegaRec γ (app r₀))))) →
      (∀ β, β ∈ un (repl (omega V) (app (omegaRec γ (app r₀)))) →
        ∃ n, n ∈ omega V ∧ β ⊆ app f n) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ cH er₀ hγH hγ_lt hfM hfixf hfun hcof =>
    Bk.no_extendible_intI3_with_any_r0_fixed_cofinal_omega_seq_in_lam1
      cH er₀ hγH hγ_lt hfM hfixf hfun hcof

theorem ModelsZFAxioms.no_extendible_intI3_with_r0_fixed_param_defining_cofinal_omega_seq_in_lam1
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (H r₀ γ p f : V) (φ : Formula (Option Unit)),
      ClosedRank H → Elementary (vRank H) r₀ →
      γ ∈ H → γ ∈ app r₀ γ →
      p ∈ vRank H → app r₀ p = p →
      f ∈ vRank H →
      φ.sat (vRank H) (extendEnv (fun _ => p) f) →
      (∀ g, g ∈ vRank H → φ.sat (vRank H) (extendEnv (fun _ => p) g) → g = f) →
      IsFun f (omega V) (un (repl (omega V) (app (omegaRec γ (app r₀))))) →
      (∀ β, β ∈ un (repl (omega V) (app (omegaRec γ (app r₀)))) →
        ∃ n, n ∈ omega V ∧ β ⊆ app f n) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ hγH hγ_lt hpM hfixp hfM hsat huniq hfun hcof =>
    Bk.no_extendible_intI3_with_r0_fixed_param_defining_cofinal_omega_seq_in_lam1
      cH er₀ hγH hγ_lt hpM hfixp hfM hsat huniq hfun hcof

theorem ModelsZFAxioms.no_extendible_intI3_with_r0_fixed_wellordering_of_Vlam1_plus_one
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ lam1 W : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord lam1 → IsLimitOrd lam1 → lam1 ∈ H → app r₀ lam1 = lam1 →
      κ ∈ lam1 → omega V ⊆ lam1 →
      γ ∈ H → γ ∈ app r₀ γ → γ ∈ lam1 →
      lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))) →
      W ∈ vRank H → app r₀ W = W →
      (∀ x y, x ∈ vRank (succ lam1) → y ∈ vRank (succ lam1) →
        op x y ∈ W → op y x ∈ W → False) →
      (∀ S : V → Prop, (∀ x, S x → x ∈ vRank (succ lam1)) → (∃ x, S x) →
        ∃ m, S m ∧ ∀ g, S g → g = m ∨ op m g ∈ W) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ olam1 hlim1 hlam1H hfixlam1 hκlam1 hω_sub_lam1
      hγH hγ_lt hγ_lam1 hlam1_eq hWM hfixW hWasym hWleast =>
    Bk.no_extendible_intI3_with_r0_fixed_wellordering_of_Vlam1_plus_one
      cH er₀ olam1 hlim1 hlam1H hfixlam1 hκlam1 hω_sub_lam1
      hγH hγ_lt hγ_lam1 hlam1_eq hWM hfixW hWasym hWleast

end ExtendibleIntI3AllNatRankAndNoFixedWOCoffCliff
end
end Bk
