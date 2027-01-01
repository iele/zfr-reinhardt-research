import ExtendibleIntI3VLambdaPlusOmegaAndNoFixedSurjCliff

/-!
# Wave 83 Gen-193 (`LW-587`, Track XXI):
# Pure-`ZF` `Extendible(κ) + IsIntElem(V_κ, q)` `V_{ketonenSup κ} ≺ V_{ketonenSup κ}`,
# Non-Principal Tail-Normal Ultrafilter `U_γ` on `γ ∈ (κ, λ₁)`, &
# `r₀`-Fixed Ultrafilter Least-Measure Dichotomy Cliff

Built directly on `ExtendibleIntI3VLambdaPlusOmegaAndNoFixedSurjCliff` (Wave 82 Gen-192) over
arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless `ZF`
(**zero `AC`, zero `DC`, zero `WO`, zero toy wrapper structures**).

## Main Theorems
1. **`extendible_intI3_forces_VketonenSup_elem`** (Theorem 1):
   Under `ChoicelessExtendible κ + IsIntElem (vRank κ) q`, for every ordinal `β`, there exist
   `H, r₀, c₀, γ` with `ClosedRank H`, `β ∈ H`, `ketonenSup κ ∈ H`, `Elementary (vRank H) r₀`,
   `κ < γ < λ₁ ≤ ketonenSup κ`, such that `r₀` restricts to a nontrivial elementary self-embedding
   **`V_{ketonenSup κ} ≺ V_{ketonenSup κ}`** (`Elementary (vRank (ketonenSup κ)) rK`) fixing `κ`
   (and `lam1` whenever `lam1 ∈ ketonenSup κ`), with lower critical point `c₀ ∈ κ` and upper
   critical point `γ ∈ (κ, ketonenSup κ)`.
2. **`tailNormalU_is_tail_normal_ultrafilter`** &
   **`extendible_intI3_forces_tail_normal_ultrafilter_on_gamma`** (Theorem 2):
   Define `tailNormalU r₀ γ := sep (pow γ) (fun X => γ ∈ app r₀ X)`. Prove unconditionally in pure
   `ZF`:
   - `tailNormalU r₀ γ ∈ vRank (succ lam1)` and `tailNormalU r₀ γ ∈ vRank H`,
   - `tailNormalU r₀ γ` is a **non-principal ultrafilter on `γ`**: contains `γ`, excludes `∅`,
     is upward closed, closed under binary intersections, satisfies complement dichotomy, and
     excludes every singleton `up α α` for `α ∈ γ` (since `app r₀ α ∈ γ` for all `α ∈ γ`),
   - **Pure-`ZF` Tail-Normality Dichotomy on `(κ, γ)`**: for every regressive function
     `f ∈ vRank H` with `IsFun f γ γ` and `∀ ξ ∈ γ, ξ ≠ ∅ → app f ξ ∈ ξ`, either
     `sep γ (fun ξ => app f ξ ⊆ κ) ∈ tailNormalU r₀ γ` or
     `∃ α₀, κ ∈ α₀ ∧ α₀ ∈ γ ∧ sep γ (fun ξ => app f ξ = α₀) ∈ tailNormalU r₀ γ`.
3. **`no_extendible_intI3_with_r0_fixed_ultrafilter_least_measure_in_upper_interval`** (`⊢ False`) &
   **`r0_fixed_ultrafilter_on_lam1_dichotomy`** (Theorem 3):
   For any `r₀`-fixed `U ∈ vRank H` (`app r₀ U = U`, `U ⊆ pow lam1`), no least ordinal
   `β₀ ∈ lam1` with `β₀ ∈ U` can lie in `[γ, lam1)` (`⊢ False`). Consequently, every `r₀`-fixed
   `U ⊆ pow lam1` with `app r₀ U = U` satisfies either `∃ β₀ ∈ γ, β₀ ∈ U` or
   `∀ β ∈ lam1, β ∉ U`.
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section ExtendibleIntI3KetonenSupElemAndTailNormalUltrafilterCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Local First-Order Elementarity & Relativization Helpers -/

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

private theorem elementary_fixes_empty {H r : V} (cH : ClosedRank H) (er : Elementary (vRank H) r) :
    app r ∅ = ∅ := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem empty_mem_omega)
  let φEmpty : Formula (Fin 1) := .all (.neg (.mem none (some (0 : Fin 1))))
  have hsrc : φEmpty.sat (vRank H) (fun _ => ∅) := fun x _ hx => not_mem_empty x hx
  have himg := (er.2 φEmpty (fun _ => ∅) (fun _ => h0M)).mp hsrc
  have hr0M : app r ∅ ∈ vRank H := er.1.app h0M
  exact ext fun x =>
    ⟨fun hx => (himg x (hTH _ hr0M x hx) hx).elim, fun hx => (not_mem_empty x hx).elim⟩

private theorem elementary_preserves_subset {H r X Y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hXM : X ∈ vRank H) (hYM : Y ∈ vRank H) (hXY : X ⊆ Y) :
    app r X ⊆ app r Y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  let φSub : Formula (Fin 2) := .all (.imp (.mem none (some (0 : Fin 2))) (.mem none (some (1 : Fin 2))))
  let env : Fin 2 → V := fun | ⟨0, _⟩ => X | ⟨1, _⟩ => Y
  have hsrc : φSub.sat (vRank H) env := fun z _ => by
    simp only [Formula.sat_imp, Formula.sat, extendEnv, env]
    exact fun hz => hXY z hz
  have himg := (er.2 φSub env (fun | ⟨0, _⟩ => hXM | ⟨1, _⟩ => hYM)).mp hsrc
  intro z hz
  have hi := himg z (hTH _ (er.1.app hXM) z hz)
  simp only [Formula.sat_imp, Formula.sat, extendEnv, env] at hi
  exact hi hz

private theorem elementary_maps_singleton {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hαM : α ∈ vRank H) (hsM : up α α ∈ vRank H) :
    app r (up α α) = up (app r α) (app r α) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  let φSing : Formula (Fin 2) :=
    .all (.and (.imp (.mem none (some (0 : Fin 2))) (.eq none (some (1 : Fin 2))))
               (.imp (.eq none (some (1 : Fin 2))) (.mem none (some (0 : Fin 2)))))
  let env : Fin 2 → V := fun | ⟨0, _⟩ => up α α | ⟨1, _⟩ => α
  have hsrc : φSing.sat (vRank H) env := fun z _ => by
    simp only [Formula.sat, Formula.sat_imp, extendEnv, env]
    exact ⟨fun hz => by rcases mem_up.mp hz with rfl | rfl <;> rfl,
           fun h => by rw [h]; exact mem_up.mpr (Or.inl rfl)⟩
  have himg := (er.2 φSing env (fun | ⟨0, _⟩ => hsM | ⟨1, _⟩ => hαM)).mp hsrc
  exact ext fun z => by
    constructor
    · intro hz
      have hzM : z ∈ vRank H := hTH _ (er.1.app hsM) z hz
      have hi := himg z hzM
      simp only [Formula.sat, Formula.sat_imp, extendEnv, env] at hi
      rw [hi.1 hz]
      exact mem_up.mpr (Or.inl rfl)
    · intro hz
      rcases mem_up.mp hz with rfl | rfl
      all_goals
        have hi := himg (app r α) (er.1.app hαM)
        simp only [Formula.sat, Formula.sat_imp, extendEnv, env] at hi
        exact hi.2 trivial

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

private def isUpFormula {α : Type} (va vb vp : α) : Formula α :=
  .and (.mem va vp) (.and (.mem vb vp)
    (.all (.imp (.mem none (some vp)) (.or (.eq none (some va)) (.eq none (some vb))))))

private theorem isUpFormula_sat {M : V} (hM : TransSet M) {α : Type} (va vb vp : α)
    (v : α → V) (hp : v vp ∈ M) :
    (isUpFormula va vb vp).sat M v ↔ v vp = up (v va) (v vb) := by
  simp only [isUpFormula, Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv]
  constructor
  · rintro ⟨ha', hb', hsub⟩
    exact ext fun z =>
      ⟨fun hz => mem_up.mpr (hsub z (hM _ hp z hz) hz),
       fun hz => by rcases mem_up.mp hz with rfl | rfl; exact ha'; exact hb'⟩
  · intro heq
    rw [heq]
    exact ⟨mem_up.mpr (Or.inl rfl), mem_up.mpr (Or.inr rfl),
      fun z _ hz => mem_up.mp hz⟩

private def isOpFormula {α : Type} (va vb vp : α) : Formula α :=
  .and (.ex (.and (isUpFormula (some va) (some va) none) (.mem none (some vp))))
    (.and (.ex (.and (isUpFormula (some va) (some vb) none) (.mem none (some vp))))
      (.all (.imp (.mem none (some vp))
        (.or (isUpFormula (some va) (some va) none) (isUpFormula (some va) (some vb) none)))))

private theorem isOpFormula_sat {M : V} (hM : TransSet M) {α : Type} (va vb vp : α)
    (v : α → V) (hp : v vp ∈ M)
    (hu1 : up (v va) (v va) ∈ M) (hu2 : up (v va) (v vb) ∈ M) :
    (isOpFormula va vb vp).sat M v ↔ v vp = op (v va) (v vb) := by
  simp only [isOpFormula, Formula.sat]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨u1, hu1M, hu1eq, hu1mem⟩ := (sat_ex_local _ _).mp h1
    obtain ⟨u2, hu2M, hu2eq, hu2mem⟩ := (sat_ex_local _ _).mp h2
    have hu1e : u1 = up (v va) (v va) :=
      (isUpFormula_sat hM (some va) (some va) none (extendEnv v u1) hu1M).mp hu1eq
    have hu2e : u2 = up (v va) (v vb) :=
      (isUpFormula_sat hM (some va) (some vb) none (extendEnv v u2) hu2M).mp hu2eq
    exact ext fun z => by
      constructor
      · intro hz
        have hzM : z ∈ M := hM _ hp z hz
        have hzsat := h3 z hzM
        simp only [Formula.sat_imp, Formula.sat_or] at hzsat
        rcases hzsat hz with hza | hzb
        · have hze : z = up (v va) (v va) :=
            (isUpFormula_sat hM (some va) (some va) none (extendEnv v z) hzM).mp hza
          rw [hze]; exact mem_up.mpr (Or.inl rfl)
        · have hze : z = up (v va) (v vb) :=
            (isUpFormula_sat hM (some va) (some vb) none (extendEnv v z) hzM).mp hzb
          rw [hze]; exact mem_up.mpr (Or.inr rfl)
      · intro hz
        rcases mem_up.mp hz with rfl | rfl
        · exact hu1e ▸ hu1mem
        · exact hu2e ▸ hu2mem
  · intro heq
    refine ⟨(sat_ex_local _ _).mpr ⟨up (v va) (v va), hu1,
        (isUpFormula_sat hM (some va) (some va) none _ hu1).mpr rfl,
        by change up (v va) (v va) ∈ v vp; rw [heq]; exact mem_up.mpr (Or.inl rfl)⟩,
      (sat_ex_local _ _).mpr ⟨up (v va) (v vb), hu2,
        (isUpFormula_sat hM (some va) (some vb) none _ hu2).mpr rfl,
        by change up (v va) (v vb) ∈ v vp; rw [heq]; exact mem_up.mpr (Or.inr rfl)⟩,
      fun z hzM => ?_⟩
    simp only [Formula.sat_imp, Formula.sat_or]
    intro hz
    change z ∈ v vp at hz
    rw [heq] at hz
    rcases mem_up.mp hz with rfl | rfl
    · exact Or.inl ((isUpFormula_sat hM (some va) (some va) none (extendEnv v _) hzM).mpr rfl)
    · exact Or.inr ((isUpFormula_sat hM (some va) (some vb) none (extendEnv v _) hzM).mpr rfl)

private def isOpMemFormula {α : Type} (va vb ve : α) : Formula α :=
  .ex (.and (isOpFormula (some va) (some vb) none) (.mem none (some ve)))

private theorem isOpMemFormula_sat {M : V} (hM : TransSet M) {α : Type} (va vb ve : α)
    (v : α → V)
    (hu1 : up (v va) (v va) ∈ M) (hu2 : up (v va) (v vb) ∈ M) (hop : op (v va) (v vb) ∈ M) :
    (isOpMemFormula va vb ve).sat M v ↔ op (v va) (v vb) ∈ v ve := by
  unfold isOpMemFormula
  rw [sat_ex_local]
  constructor
  · rintro ⟨p, hpM, hpeq, hpmem⟩
    have hpe : p = op (v va) (v vb) :=
      (isOpFormula_sat hM (some va) (some vb) none (extendEnv v p) hpM hu1 hu2).mp hpeq
    change p ∈ v ve at hpmem
    rwa [← hpe]
  · intro hmem
    exact ⟨op (v va) (v vb), hop,
      (isOpFormula_sat hM (some va) (some vb) none (extendEnv v _) hop hu1 hu2).mpr rfl,
      hmem⟩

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

private theorem isLimitOrd_of_closedRank {H : V} (cH : ClosedRank H) : IsLimitOrd H :=
  ⟨cH.ord, cH.ord.mem_trans cH.omega_mem empty_mem_omega, cH.limit⟩

private theorem pow_ord_subset_vRank_of_mem {α lam : V} (oα : Ord α) (olam : Ord lam)
    (hαlam : α ∈ lam) :
    pow α ⊆ vRank lam := by
  intro X hX
  have hXα : X ⊆ α := mem_pow.mp hX
  have hX_vα : X ⊆ vRank α := fun z hz => ord_mem_vRank oα (hXα z hz)
  have hX_vsα : X ∈ vRank (succ α) := (mem_vRank_succ_iff oα).mpr hX_vα
  have hsα_sub : succ α ⊆ lam := by
    intro t ht
    rcases mem_succ.mp ht with h | rfl
    · exact olam.mem_trans hαlam h
    · exact hαlam
  by_cases heq : succ α = lam
  · exact heq ▸ hX_vsα
  · have hlt : succ α ∈ lam := oα.succ.mem_of_subset_ne olam hsα_sub heq
    exact vRank_mono_mem olam hlt X hX_vsα

/-! ## Section 2: Theorem 1 — Pure-`ZF` `V_{ketonenSup κ} ≺ V_{ketonenSup κ}` -/

/-- **Theorem 1 (`extendible_intI3_forces_VketonenSup_elem`)**:
Under `ChoicelessExtendible κ + IsIntElem (vRank κ) q`, for every ordinal `β`, there exist
`H, r₀, c₀, γ` with `ClosedRank H`, `β ∈ H`, `ketonenSup κ ∈ H`, `Elementary (vRank H) r₀`,
`κ < γ < lam1 ≤ ketonenSup κ`, such that `r₀` restricts to a nontrivial elementary
self-embedding **`V_{ketonenSup κ} ≺ V_{ketonenSup κ}`** fixing `κ` (and `lam1` whenever
`lam1 ∈ ketonenSup κ`), with lower critical point `c₀ ∈ κ` and upper critical point
`γ ∈ (κ, ketonenSup κ)`. -/
theorem extendible_intI3_forces_VketonenSup_elem {κ q c β : V}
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
      let rK := graph (vRank (ketonenSup κ)) (app r₀)
      Ord lam1 ∧ IsLimitOrd lam1 ∧ κ ∈ lam1 ∧ lam1 ⊆ ketonenSup κ ∧ lam1 ∈ H ∧
      γ ∈ lam1 ∧ app r₀ lam1 = lam1 ∧
      Elementary (vRank (ketonenSup κ)) rK ∧
      app rK κ = κ ∧
      (lam1 ∈ ketonenSup κ → app rK lam1 = lam1) ∧
      CriticalAt rK c₀ ∧
      γ ∈ app rK γ ∧
      (∀ α, κ ∈ α → α ∈ γ → app rK α = α) := by
  obtain ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    olam1, hlim1, hκlam1, hlam1KS, hlam1H, hγlam1, hfixlam1,
    _, _, _, _, _, _, _, _, _, _, _⟩ :=
    extendible_intI3_forces_Vlam1_plus_omega_elem he hq cqc hcκ oβ
  have oKS : Ord (ketonenSup κ) := cH.ord.mem hKSH
  let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
  let rK := graph (vRank (ketonenSup κ)) (app r₀)
  obtain ⟨erK, happK, _⟩ := elementary_restrict_fixed_rank cH er₀ oKS hKSH hKS_fix
  have hκ_KS : κ ∈ ketonenSup κ := oKS.mem_trans hγKS hκγ
  have hc₀_KS : c₀ ∈ ketonenSup κ := oKS.mem_trans hκ_KS hc₀κ
  exact ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    olam1, hlim1, hκlam1, hlam1KS, hlam1H, hγlam1, hfixlam1,
    erK,
    by rw [happK κ (ord_mem_vRank oKS hκ_KS)]; exact hfixκ,
    fun hlam1_KS => by rw [happK lam1 (ord_mem_vRank oKS hlam1_KS)]; exact hfixlam1,
    ⟨cr₀.1,
      by rw [happK c₀ (ord_mem_vRank oKS hc₀_KS)]; exact cr₀.2.1,
      fun x hx => by
        rw [happK x (ord_mem_vRank oKS (oKS.mem_trans hc₀_KS hx))]
        exact cr₀.2.2 x hx⟩,
    by rw [happK γ (ord_mem_vRank oKS hγKS)]; exact hγlt,
    fun α hκα hαγ => by
      rw [happK α (ord_mem_vRank oKS (oKS.mem_trans hγKS hαγ))]
      exact hbtw_fix α hκα hαγ⟩

/-! ## Section 3: Theorem 2 — Non-Principal Tail-Normal Ultrafilter `U_γ` on `γ` -/

/-- The pure-`ZF` ultrafilter `U_γ = {X ⊆ γ | γ ∈ r₀(X)}` derived from `r₀` at `γ`. -/
def tailNormalU (r₀ γ : V) : V :=
  sep (pow γ) (fun X => γ ∈ app r₀ X)

/-- **Theorem 2 (`tailNormalU_is_tail_normal_ultrafilter`)**:
In pure `ZF`, `tailNormalU r₀ γ` lives in `vRank (succ lam1)` (and `vRank H`), is a
**non-principal ultrafilter on `γ`**, and satisfies the **tail-normality dichotomy on `(κ, γ)`**:
every regressive function `f ∈ vRank H` on `γ` is either bounded by `κ` on a `U_γ`-large set,
or constant with value `α₀ ∈ (κ, γ)` on a `U_γ`-large set. -/
theorem tailNormalU_is_tail_normal_ultrafilter {H r₀ κ γ lam1 : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (olam1 : Ord lam1) (hlam1H : lam1 ∈ H) (hγlam1 : γ ∈ lam1) :
    let U := tailNormalU r₀ γ
    U ∈ vRank (succ lam1) ∧
    U ∈ vRank H ∧
    γ ∈ U ∧
    ∅ ∉ U ∧
    (∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ γ → Y ∈ U) ∧
    (∀ X Y, X ∈ U → Y ∈ U → sep γ (fun z => z ∈ X ∧ z ∈ Y) ∈ U) ∧
    (∀ X, X ⊆ γ → X ∈ U ∨ sep γ (fun z => z ∉ X) ∈ U) ∧
    (∀ α, α ∈ γ → up α α ∉ U) ∧
    (∀ f, f ∈ vRank H → IsFun f γ γ → (∀ ξ, ξ ∈ γ → ξ ≠ ∅ → app f ξ ∈ ξ) →
      sep γ (fun ξ => app f ξ ⊆ κ) ∈ U ∨
      ∃ α₀, κ ∈ α₀ ∧ α₀ ∈ γ ∧ sep γ (fun ξ => app f ξ = α₀) ∈ U) := by
  intro U
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  have oγ : Ord γ := oH.mem hγH
  have hκH : κ ∈ H := oH.mem_trans hγH hκγ
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hγM : γ ∈ vRank H := ord_mem_vRank oH hγH
  have hVlam1M : vRank lam1 ∈ vRank H := vRank_mem_vRank oH hlam1H
  have hpow_sub : pow γ ⊆ vRank lam1 := pow_ord_subset_vRank_of_mem oγ olam1 hγlam1
  have hU_sub_pow : U ⊆ pow γ := fun _ hX => ((mem_sep (by definable)).mp hX).1
  have hU_vs : U ∈ vRank (succ lam1) :=
    (mem_vRank_succ_iff olam1).mpr (fun X hX => hpow_sub X (hU_sub_pow X hX))
  have hslam1H : succ lam1 ∈ H := cH.limit lam1 hlam1H
  have hU_M : U ∈ vRank H := hTH _ (vRank_mem_vRank oH hslam1H) U hU_vs
  have hmemM : ∀ X, X ⊆ γ → X ∈ vRank H := fun X hX =>
    hTH _ hVlam1M X (hpow_sub X (mem_pow.mpr hX))
  have hγ_U : γ ∈ U :=
    (mem_sep (by definable)).mpr ⟨mem_pow.mpr (fun _ h => h), hγlt⟩
  have h0_not_U : (∅ : V) ∉ U := by
    intro h0
    have hγ0 : γ ∈ app r₀ ∅ := ((mem_sep (by definable)).mp h0).2
    rw [elementary_fixes_empty cH er₀] at hγ0
    exact not_mem_empty γ hγ0
  have hupward : ∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ γ → Y ∈ U := by
    intro X Y hXU hXY hYγ
    obtain ⟨hXpow, hγX⟩ := (mem_sep (by definable)).mp hXU
    have hsub := elementary_preserves_subset cH er₀
      (hmemM X (mem_pow.mp hXpow)) (hmemM Y hYγ) hXY
    exact (mem_sep (by definable)).mpr ⟨mem_pow.mpr hYγ, hsub γ hγX⟩
  have hinter : ∀ X Y, X ∈ U → Y ∈ U → sep γ (fun z => z ∈ X ∧ z ∈ Y) ∈ U := by
    intro X Y hXU hYU
    obtain ⟨hXpow, hγX⟩ := (mem_sep (by definable)).mp hXU
    obtain ⟨hYpow, hγY⟩ := (mem_sep (by definable)).mp hYU
    let Z := sep γ (fun z => z ∈ X ∧ z ∈ Y)
    have hZγ : Z ⊆ γ := fun _ hz => ((mem_sep (by definable)).mp hz).1
    have hXM : X ∈ vRank H := hmemM X (mem_pow.mp hXpow)
    have hYM : Y ∈ vRank H := hmemM Y (mem_pow.mp hYpow)
    have hZM : Z ∈ vRank H := hmemM Z hZγ
    let φInter : Formula (Fin 3) :=
      .all (.imp (.and (.mem none (some (0 : Fin 3))) (.mem none (some (1 : Fin 3))))
                 (.mem none (some (2 : Fin 3))))
    let env : Fin 3 → V := fun | ⟨0, _⟩ => X | ⟨1, _⟩ => Y | ⟨2, _⟩ => Z
    have hsrc : φInter.sat (vRank H) env := fun z _ => by
      simp only [Formula.sat_imp, Formula.sat, extendEnv, env]
      intro hz
      have hzγ : z ∈ γ := mem_pow.mp hXpow z hz.1
      exact (mem_sep (by definable)).mpr ⟨hzγ, hz.1, hz.2⟩
    have himg := (er₀.2 φInter env (fun
      | ⟨0, _⟩ => hXM | ⟨1, _⟩ => hYM | ⟨2, _⟩ => hZM)).mp hsrc
    have hi := himg γ hγM
    simp only [Formula.sat_imp, Formula.sat, extendEnv, env] at hi
    exact (mem_sep (by definable)).mpr ⟨mem_pow.mpr hZγ, hi ⟨hγX, hγY⟩⟩
  have hcomp : ∀ X, X ⊆ γ → X ∈ U ∨ sep γ (fun z => z ∉ X) ∈ U := by
    intro X hXγ
    let C := sep γ (fun z => z ∉ X)
    have hCγ : C ⊆ γ := fun _ hz => ((mem_sep (by definable)).mp hz).1
    have hXM : X ∈ vRank H := hmemM X hXγ
    have hCM : C ∈ vRank H := hmemM C hCγ
    let φComp : Formula (Fin 3) :=
      .all (.imp (.mem none (some (0 : Fin 3)))
                 (.or (.mem none (some (1 : Fin 3))) (.mem none (some (2 : Fin 3)))))
    let env : Fin 3 → V := fun | ⟨0, _⟩ => γ | ⟨1, _⟩ => X | ⟨2, _⟩ => C
    have hsrc : φComp.sat (vRank H) env := fun z _ => by
      simp only [Formula.sat_imp, Formula.sat_or, Formula.sat, extendEnv, env]
      intro hzγ
      by_cases hzX : z ∈ X
      · exact Or.inl hzX
      · exact Or.inr ((mem_sep (by definable)).mpr ⟨hzγ, hzX⟩)
    have himg := (er₀.2 φComp env (fun
      | ⟨0, _⟩ => hγM | ⟨1, _⟩ => hXM | ⟨2, _⟩ => hCM)).mp hsrc
    have hi := himg γ hγM
    simp only [Formula.sat_imp, Formula.sat_or, Formula.sat, extendEnv, env] at hi
    rcases hi hγlt with h1 | h2
    · exact Or.inl ((mem_sep (by definable)).mpr ⟨mem_pow.mpr hXγ, h1⟩)
    · exact Or.inr ((mem_sep (by definable)).mpr ⟨mem_pow.mpr hCγ, h2⟩)
  have hnonprinc : ∀ α, α ∈ γ → up α α ∉ U := by
    intro α hαγ hαU
    have hsubγ : up α α ⊆ γ := fun z hz => by rcases mem_up.mp hz with rfl | rfl <;> exact hαγ
    have hαM : α ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hαγ)
    have hsM : up α α ∈ vRank H := hmemM (up α α) hsubγ
    have hγ_in : γ ∈ app r₀ (up α α) := ((mem_sep (by definable)).mp hαU).2
    rw [elementary_maps_singleton cH er₀ hαM hsM] at hγ_in
    have hγeq : γ = app r₀ α := by rcases mem_up.mp hγ_in with h | h <;> exact h
    rcases (oγ.mem hαγ).trichotomy oκ with hlt | heq | hgt
    · have h1 : app r₀ α ∈ app r₀ κ := (er₀.toElemEmb.preserves hαM hκM).mp hlt
      rw [hfixκ] at h1
      rw [← hγeq] at h1
      exact mem_not_self γ (oγ.1 κ hκγ γ h1)
    · have h1 : app r₀ α = κ := by rw [heq, hfixκ]
      rw [← hγeq] at h1
      rw [h1] at hκγ
      exact mem_not_self κ hκγ
    · have h1 : app r₀ α = α := hbtw_fix α hgt hαγ
      rw [← hγeq] at h1
      rw [h1] at hαγ
      exact mem_not_self α hαγ
  have htail : ∀ f, f ∈ vRank H → IsFun f γ γ → (∀ ξ, ξ ∈ γ → ξ ≠ ∅ → app f ξ ∈ ξ) →
      sep γ (fun ξ => app f ξ ⊆ κ) ∈ U ∨
      ∃ α₀, κ ∈ α₀ ∧ α₀ ∈ γ ∧ sep γ (fun ξ => app f ξ = α₀) ∈ U := by
    intro f hfM hffun hfreg
    -- Step 1: Express in `vRank H` that every nonzero `ξ ∈ γ` has an image `y ∈ ξ` with `op ξ y ∈ f`.
    let φReg : Formula (Fin 2) :=
      .all (.imp (.mem none (some (0 : Fin 2)))
        (.imp (.ex (.mem none (some none)))
          (.ex (.and (.mem none (some none))
                     (isOpMemFormula (some none) none (some (some (1 : Fin 2))))))))
    let envReg : Fin 2 → V := fun | ⟨0, _⟩ => γ | ⟨1, _⟩ => f
    have hsrcReg : φReg.sat (vRank H) envReg := fun ξ hξM => by
      simp only [Formula.sat_imp]
      intro hξγ hξne
      have hne : ξ ≠ ∅ := by
        obtain ⟨t, _, ht⟩ := (sat_ex_local _ _).mp hξne
        exact neEmpty_of_mem ht
      have hy_lt : app f ξ ∈ ξ := hfreg ξ hξγ hne
      have hy_γ : app f ξ ∈ γ := oγ.1 ξ hξγ _ hy_lt
      have hyM : app f ξ ∈ vRank H := hTH _ hγM _ hy_γ
      have hu1 : up ξ ξ ∈ vRank H := up_mem_vRank_limit hlimH hξM hξM
      have hu2 : up ξ (app f ξ) ∈ vRank H := up_mem_vRank_limit hlimH hξM hyM
      have hop : op ξ (app f ξ) ∈ vRank H := op_mem_vRank_limit hlimH hξM hyM
      refine (sat_ex_local _ _).mpr ⟨app f ξ, hyM, hy_lt, ?_⟩
      exact (isOpMemFormula_sat hTH (some none) none (some (some (1 : Fin 2)))
        (extendEnv (extendEnv envReg ξ) (app f ξ)) hu1 hu2 hop).mpr
        (hffun.op_mem.mpr ⟨hξγ, rfl⟩)
    have himgReg := (er₀.2 φReg envReg (fun | ⟨0, _⟩ => hγM | ⟨1, _⟩ => hfM)).mp hsrcReg
    have hγne : (Formula.ex (.mem none (some none))).sat (vRank H)
        (extendEnv (fun i => app r₀ (envReg i)) γ) :=
      (sat_ex_local _ _).mpr ⟨κ, hκM, hκγ⟩
    have hiReg := himgReg γ hγM
    simp only [Formula.sat_imp] at hiReg
    obtain ⟨α₀, hα₀M, hα₀γ, hα₀op_sat⟩ := (sat_ex_local _ _).mp (hiReg hγlt hγne)
    have hu1γ : up γ γ ∈ vRank H := up_mem_vRank_limit hlimH hγM hγM
    have hu2γα : up γ α₀ ∈ vRank H := up_mem_vRank_limit hlimH hγM hα₀M
    have hopγα : op γ α₀ ∈ vRank H := op_mem_vRank_limit hlimH hγM hα₀M
    have hopγα_mem : op γ α₀ ∈ app r₀ f :=
      (isOpMemFormula_sat hTH (some none) none (some (some (1 : Fin 2)))
        (extendEnv (extendEnv (fun i => app r₀ (envReg i)) γ) α₀)
        hu1γ hu2γα hopγα).mp hα₀op_sat
    have oα₀ : Ord α₀ := oγ.mem hα₀γ
    -- Step 2: Trichotomy between `α₀` and `κ`.
    rcases oα₀.trichotomy oκ with hlt | heq | hgt
    · -- Case `α₀ ∈ κ` (hence `α₀ ⊆ κ`).
      left
      let A := sep γ (fun ξ => app f ξ ⊆ κ)
      have hAγ : A ⊆ γ := fun _ hξ => ((mem_sep (by definable)).mp hξ).1
      have hAM : A ∈ vRank H := hmemM A hAγ
      let φA : Formula (Fin 4) :=
        .all (.imp (.mem none (some (0 : Fin 4)))
          (.all (.imp (isOpMemFormula (some none) none (some (some (1 : Fin 4))))
            (.imp (.all (.imp (.mem none (some none)) (.mem none (some (some (some (2 : Fin 4)))))))
              (.mem (some none) (some (some (3 : Fin 4))))))))
      let envA : Fin 4 → V :=
        fun | ⟨0, _⟩ => γ | ⟨1, _⟩ => f | ⟨2, _⟩ => κ | ⟨3, _⟩ => A
      have hsrcA : φA.sat (vRank H) envA := fun ξ hξM => by
        simp only [Formula.sat_imp]
        intro hξγ y hyM
        simp only [Formula.sat_imp]
        intro hop_sat hy_sub
        have hu1 := up_mem_vRank_limit hlimH hξM hξM
        have hu2 := up_mem_vRank_limit hlimH hξM hyM
        have hop := op_mem_vRank_limit hlimH hξM hyM
        have hop_mem : op ξ y ∈ f :=
          (isOpMemFormula_sat hTH (some none) none (some (some (1 : Fin 4)))
            (extendEnv (extendEnv envA ξ) y) hu1 hu2 hop).mp hop_sat
        have hyeq : y = app f ξ := (hffun.op_mem.mp hop_mem).2
        have hsub : app f ξ ⊆ κ := fun t ht => by
          have ht' := hy_sub t (hTH _ hyM t (hyeq ▸ ht))
          simp only [Formula.sat_imp, Formula.sat, extendEnv, envA] at ht'
          exact ht' (hyeq ▸ ht)
        exact (mem_sep (by definable)).mpr ⟨hξγ, hsub⟩
      have himgA := (er₀.2 φA envA (fun
        | ⟨0, _⟩ => hγM | ⟨1, _⟩ => hfM | ⟨2, _⟩ => hκM | ⟨3, _⟩ => hAM)).mp hsrcA
      have hα₀_sub : α₀ ⊆ κ := fun t ht => oκ.1 α₀ hlt t ht
      have hiA := himgA γ hγM
      simp only [Formula.sat_imp] at hiA
      have hiA' := hiA hγlt α₀ hα₀M
      simp only [Formula.sat_imp] at hiA'
      have hγA : γ ∈ app r₀ A := hiA'
        ((isOpMemFormula_sat hTH (some none) none (some (some (1 : Fin 4)))
          (extendEnv (extendEnv (fun i => app r₀ (envA i)) γ) α₀)
          hu1γ hu2γα hopγα).mpr hopγα_mem)
        (fun t _ => by
          simp only [Formula.sat_imp, Formula.sat, extendEnv, envA]
          intro ht; rw [hfixκ]; exact hα₀_sub t ht)
      exact (mem_sep (by definable)).mpr ⟨mem_pow.mpr hAγ, hγA⟩
    · -- Case `α₀ = κ` (hence `α₀ ⊆ κ`).
      left
      let A := sep γ (fun ξ => app f ξ ⊆ κ)
      have hAγ : A ⊆ γ := fun _ hξ => ((mem_sep (by definable)).mp hξ).1
      have hAM : A ∈ vRank H := hmemM A hAγ
      let φA : Formula (Fin 4) :=
        .all (.imp (.mem none (some (0 : Fin 4)))
          (.all (.imp (isOpMemFormula (some none) none (some (some (1 : Fin 4))))
            (.imp (.all (.imp (.mem none (some none)) (.mem none (some (some (some (2 : Fin 4)))))))
              (.mem (some none) (some (some (3 : Fin 4))))))))
      let envA : Fin 4 → V :=
        fun | ⟨0, _⟩ => γ | ⟨1, _⟩ => f | ⟨2, _⟩ => κ | ⟨3, _⟩ => A
      have hsrcA : φA.sat (vRank H) envA := fun ξ hξM => by
        simp only [Formula.sat_imp]
        intro hξγ y hyM
        simp only [Formula.sat_imp]
        intro hop_sat hy_sub
        have hu1 := up_mem_vRank_limit hlimH hξM hξM
        have hu2 := up_mem_vRank_limit hlimH hξM hyM
        have hop := op_mem_vRank_limit hlimH hξM hyM
        have hop_mem : op ξ y ∈ f :=
          (isOpMemFormula_sat hTH (some none) none (some (some (1 : Fin 4)))
            (extendEnv (extendEnv envA ξ) y) hu1 hu2 hop).mp hop_sat
        have hyeq : y = app f ξ := (hffun.op_mem.mp hop_mem).2
        have hsub : app f ξ ⊆ κ := fun t ht => by
          have ht' := hy_sub t (hTH _ hyM t (hyeq ▸ ht))
          simp only [Formula.sat_imp, Formula.sat, extendEnv, envA] at ht'
          exact ht' (hyeq ▸ ht)
        exact (mem_sep (by definable)).mpr ⟨hξγ, hsub⟩
      have himgA := (er₀.2 φA envA (fun
        | ⟨0, _⟩ => hγM | ⟨1, _⟩ => hfM | ⟨2, _⟩ => hκM | ⟨3, _⟩ => hAM)).mp hsrcA
      have hiA := himgA γ hγM
      simp only [Formula.sat_imp] at hiA
      have hiA' := hiA hγlt α₀ hα₀M
      simp only [Formula.sat_imp] at hiA'
      have hγA : γ ∈ app r₀ A := hiA'
        ((isOpMemFormula_sat hTH (some none) none (some (some (1 : Fin 4)))
          (extendEnv (extendEnv (fun i => app r₀ (envA i)) γ) α₀)
          hu1γ hu2γα hopγα).mpr hopγα_mem)
        (fun t _ => by
          simp only [Formula.sat_imp, Formula.sat, extendEnv, envA]
          intro ht; rw [hfixκ]; exact heq ▸ ht)
      exact (mem_sep (by definable)).mpr ⟨mem_pow.mpr hAγ, hγA⟩
    · -- Case `κ ∈ α₀`: since `α₀ ∈ γ`, `app r₀ α₀ = α₀`.
      right
      have hfixα₀ : app r₀ α₀ = α₀ := hbtw_fix α₀ hgt hα₀γ
      let B := sep γ (fun ξ => app f ξ = α₀)
      have hBγ : B ⊆ γ := fun _ hξ => ((mem_sep (by definable)).mp hξ).1
      have hBM : B ∈ vRank H := hmemM B hBγ
      let φB : Formula (Fin 4) :=
        .all (.imp (.mem none (some (0 : Fin 4)))
          (.imp (isOpMemFormula none (some (2 : Fin 4)) (some (1 : Fin 4)))
                (.mem none (some (3 : Fin 4)))))
      let envB : Fin 4 → V :=
        fun | ⟨0, _⟩ => γ | ⟨1, _⟩ => f | ⟨2, _⟩ => α₀ | ⟨3, _⟩ => B
      have hsrcB : φB.sat (vRank H) envB := fun ξ hξM => by
        simp only [Formula.sat_imp]
        intro hξγ hop_sat
        have hu1 := up_mem_vRank_limit hlimH hξM hξM
        have hu2 := up_mem_vRank_limit hlimH hξM hα₀M
        have hop := op_mem_vRank_limit hlimH hξM hα₀M
        have hop_mem : op ξ α₀ ∈ f :=
          (isOpMemFormula_sat hTH none (some (2 : Fin 4)) (some (1 : Fin 4))
            (extendEnv envB ξ) hu1 hu2 hop).mp hop_sat
        exact (mem_sep (by definable)).mpr ⟨hξγ, (hffun.op_mem.mp hop_mem).2.symm⟩
      have himgB := (er₀.2 φB envB (fun
        | ⟨0, _⟩ => hγM | ⟨1, _⟩ => hfM | ⟨2, _⟩ => hα₀M | ⟨3, _⟩ => hBM)).mp hsrcB
      have hop_sat_img : (isOpMemFormula none (some (2 : Fin 4)) (some (1 : Fin 4))).sat
          (vRank H) (extendEnv (fun i => app r₀ (envB i)) γ) :=
        (isOpMemFormula_sat hTH none (some (2 : Fin 4)) (some (1 : Fin 4))
          (extendEnv (fun i => app r₀ (envB i)) γ)
          hu1γ (by simpa [extendEnv, envB, hfixα₀] using hu2γα)
          (by simpa [extendEnv, envB, hfixα₀] using hopγα)).mpr
          (by simpa [extendEnv, envB, hfixα₀] using hopγα_mem)
      have hiB := himgB γ hγM
      simp only [Formula.sat_imp] at hiB
      have hγB : γ ∈ app r₀ B := hiB hγlt hop_sat_img
      exact ⟨α₀, hgt, hα₀γ, (mem_sep (by definable)).mpr ⟨mem_pow.mpr hBγ, hγB⟩⟩
  exact ⟨hU_vs, hU_M, hγ_U, h0_not_U, hupward, hinter, hcomp, hnonprinc, htail⟩

/-- **Theorem 2 (Unconditional Corollary `extendible_intI3_forces_tail_normal_ultrafilter_on_gamma`)**:
Under `ChoicelessExtendible κ + IsIntElem (vRank κ) q`, for every ordinal `β`, there exist
`H, r₀, c₀, γ` such that `U_γ := tailNormalU r₀ γ` lives in `vRank (succ lam1)`, is a
non-principal ultrafilter on `γ ∈ (κ, lam1)`, and satisfies tail-normality on `(κ, γ)`. -/
theorem extendible_intI3_forces_tail_normal_ultrafilter_on_gamma {κ q c β : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (oβ : Ord β) :
    ∃ H r₀ c₀ γ,
      ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
      Elementary (vRank H) r₀ ∧
      CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
      κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
      let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
      let U := tailNormalU r₀ γ
      Ord lam1 ∧ γ ∈ lam1 ∧ lam1 ∈ H ∧
      U ∈ vRank (succ lam1) ∧
      U ∈ vRank H ∧
      γ ∈ U ∧
      ∅ ∉ U ∧
      (∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ γ → Y ∈ U) ∧
      (∀ X Y, X ∈ U → Y ∈ U → sep γ (fun z => z ∈ X ∧ z ∈ Y) ∈ U) ∧
      (∀ X, X ⊆ γ → X ∈ U ∨ sep γ (fun z => z ∉ X) ∈ U) ∧
      (∀ α, α ∈ γ → up α α ∉ U) ∧
      (∀ f, f ∈ vRank H → IsFun f γ γ → (∀ ξ, ξ ∈ γ → ξ ≠ ∅ → app f ξ ∈ ξ) →
        sep γ (fun ξ => app f ξ ⊆ κ) ∈ U ∨
        ∃ α₀, κ ∈ α₀ ∧ α₀ ∈ γ ∧ sep γ (fun ξ => app f ξ = α₀) ∈ U) := by
  obtain ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, _, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    olam1, _, _, _, hlam1H, hγlam1, _, _, _, _, _, _, _⟩ :=
    extendible_intI3_forces_VketonenSup_elem he hq cqc hcκ oβ
  have oκ : Ord κ := (cH.ord.mem hγH).mem hκγ
  exact ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, cr₀, hc₀κ, hκγ, hγKS, hγH, hγlt, olam1, hγlam1, hlam1H,
    tailNormalU_is_tail_normal_ultrafilter cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix olam1 hlam1H hγlam1⟩

/-! ## Section 4: Theorem 3 — `r₀`-Fixed Ultrafilter Least-Measure Dichotomy Cliff -/

/-- **Theorem 3 (`no_extendible_intI3_with_r0_fixed_ultrafilter_least_measure_in_upper_interval`, `⊢ False`)**:
For any `r₀`-fixed `U ∈ vRank H` (`app r₀ U = U`, `U ⊆ pow lam1`), NO least ordinal `β₀ ∈ lam1`
with `β₀ ∈ U` can lie in `[γ, lam1)` (`⊢ False`). -/
theorem no_extendible_intI3_with_r0_fixed_ultrafilter_least_measure_in_upper_interval
    {H r₀ γ lam1 U β₀ : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (olam1 : Ord lam1) (hlam1H : lam1 ∈ H) (hfixlam1 : app r₀ lam1 = lam1)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ)
    (hlam1_eq : lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))))
    (hUM : U ∈ vRank H) (hfixU : app r₀ U = U) (_hU_sub : U ⊆ pow lam1)
    (hβ₀_lam1 : β₀ ∈ lam1) (hβ₀_U : β₀ ∈ U) (hβ₀_min : ∀ β, β ∈ β₀ → β ∉ U)
    (hγ_sub_β₀ : γ ⊆ β₀) :
    False := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hlam1M : lam1 ∈ vRank H := ord_mem_vRank oH hlam1H
  have hβ₀M : β₀ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hlam1H hβ₀_lam1)
  have oβ₀ : Ord β₀ := olam1.mem hβ₀_lam1
  let env : Fin 3 → V := fun | ⟨0, _⟩ => β₀ | ⟨1, _⟩ => U | ⟨2, _⟩ => lam1
  let φLeast : Formula (Fin 3) :=
    .and (isOrdFormula (0 : Fin 3))
      (.and (.mem (0 : Fin 3) (2 : Fin 3))
        (.and (.mem (0 : Fin 3) (1 : Fin 3))
          (.all (.imp (.mem none (some (0 : Fin 3))) (.neg (.mem none (some (1 : Fin 3))))))))
  have hsrc : φLeast.sat (vRank H) env :=
    ⟨(isOrdFormula_sat hTH (0 : Fin 3) env hβ₀M).mpr oβ₀,
     hβ₀_lam1, hβ₀_U,
     fun β _ => by
       simp only [Formula.sat_imp, Formula.sat, extendEnv, env]
       exact fun hββ₀ hβU => hβ₀_min β hββ₀ hβU⟩
  have himg := (er₀.2 φLeast env (fun
    | ⟨0, _⟩ => hβ₀M | ⟨1, _⟩ => hUM | ⟨2, _⟩ => hlam1M)).mp hsrc
  let envImg : Fin 3 → V := fun | ⟨0, _⟩ => app r₀ β₀ | ⟨1, _⟩ => U | ⟨2, _⟩ => lam1
  have henv_eq : (fun i : Fin 3 => app r₀ (env i)) = envImg := by
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact hfixU
    | ⟨2, _⟩ => exact hfixlam1
  rw [henv_eq] at himg
  have hrβ₀M : app r₀ β₀ ∈ vRank H := er₀.1.app hβ₀M
  have horβ₀ : Ord (app r₀ β₀) :=
    (isOrdFormula_sat hTH (0 : Fin 3) envImg hrβ₀M).mp himg.1
  have hfixβ₀ : app r₀ β₀ = β₀ := by
    rcases oβ₀.trichotomy horβ₀ with hlt | heq | hgt
    · have hi := himg.2.2.2 β₀ hβ₀M
      simp only [Formula.sat_imp, Formula.sat, extendEnv, envImg] at hi
      exact (hi hlt hβ₀_U).elim
    · exact heq.symm
    · exact (hβ₀_min (app r₀ β₀) hgt himg.2.2.1).elim
  exact no_r0_fixed_ord_in_upper_tower_interval
    cH er₀ hγH hγ_lt hγ_sub_β₀ (hlam1_eq ▸ hβ₀_lam1) hfixβ₀

/-- **Theorem 3 Corollary (`r0_fixed_ultrafilter_on_lam1_dichotomy`)**:
Every `r₀`-fixed `U ∈ vRank H` (`app r₀ U = U`, `U ⊆ pow lam1`) satisfies either
`∃ β₀, β₀ ∈ γ ∧ β₀ ∈ U` or `∀ β, β ∈ lam1 → β ∉ U`. -/
theorem r0_fixed_ultrafilter_on_lam1_dichotomy {H r₀ γ lam1 U : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (olam1 : Ord lam1) (hlam1H : lam1 ∈ H) (hfixlam1 : app r₀ lam1 = lam1)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ)
    (hlam1_eq : lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))))
    (hUM : U ∈ vRank H) (hfixU : app r₀ U = U) (hU_sub : U ⊆ pow lam1) :
    (∃ β₀, β₀ ∈ γ ∧ β₀ ∈ U) ∨ (∀ β, β ∈ lam1 → β ∉ U) := by
  by_cases hne : ∃ β, β ∈ lam1 ∧ β ∈ U
  · left
    obtain ⟨β, hβl, hβU⟩ := hne
    let S := sep lam1 (fun x => x ∈ U)
    have hS_sub : S ⊆ lam1 := fun _ hx => ((mem_sep (by definable)).mp hx).1
    have hS_ne : S ≠ ∅ := neEmpty_of_mem ((mem_sep (by definable)).mpr ⟨hβl, hβU⟩)
    obtain ⟨β₀, hβ₀S, hβ₀min⟩ := olam1.minimal hS_sub hS_ne
    obtain ⟨hβ₀l, hβ₀U⟩ := (mem_sep (by definable)).mp hβ₀S
    have oγ : Ord γ := cH.ord.mem hγH
    have oβ₀ : Ord β₀ := olam1.mem hβ₀l
    rcases oβ₀.trichotomy oγ with hlt | heq | hgt
    · exact ⟨β₀, hlt, hβ₀U⟩
    · exact (no_extendible_intI3_with_r0_fixed_ultrafilter_least_measure_in_upper_interval
        cH er₀ olam1 hlam1H hfixlam1 hγH hγ_lt hlam1_eq hUM hfixU hU_sub
        hβ₀l hβ₀U (fun x hx hxU =>
          mem_not_self x (hβ₀min x ((mem_sep (by definable)).mpr ⟨olam1.mem_trans hβ₀l hx, hxU⟩) x hx))
        (heq ▸ fun _ hx => hx)).elim
    · exact (no_extendible_intI3_with_r0_fixed_ultrafilter_least_measure_in_upper_interval
        cH er₀ olam1 hlam1H hfixlam1 hγH hγ_lt hlam1_eq hUM hfixU hU_sub
        hβ₀l hβ₀U (fun x hx hxU =>
          mem_not_self x (hβ₀min x ((mem_sep (by definable)).mpr ⟨olam1.mem_trans hβ₀l hx, hxU⟩) x hx))
        (fun x hx => oβ₀.1 γ hgt x hx)).elim
  · right
    intro β hβl hβU
    exact hne ⟨β, hβl, hβU⟩

/-! ## Section 5: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.extendible_intI3_forces_VketonenSup_elem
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
        let rK := graph (vRank (ketonenSup κ)) (app r₀)
        Ord lam1 ∧ IsLimitOrd lam1 ∧ κ ∈ lam1 ∧ lam1 ⊆ ketonenSup κ ∧ lam1 ∈ H ∧
        γ ∈ lam1 ∧ app r₀ lam1 = lam1 ∧
        Elementary (vRank (ketonenSup κ)) rK ∧
        app rK κ = κ ∧
        (lam1 ∈ ketonenSup κ → app rK lam1 = lam1) ∧
        CriticalAt rK c₀ ∧
        γ ∈ app rK γ ∧
        (∀ α, κ ∈ α → α ∈ γ → app rK α = α) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_forces_VketonenSup_elem he hq cqc hcκ oβ

theorem ModelsZFAxioms.tailNormalU_is_tail_normal_ultrafilter
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ lam1 : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      Ord lam1 → lam1 ∈ H → γ ∈ lam1 →
      let U := tailNormalU r₀ γ
      U ∈ vRank (succ lam1) ∧
      U ∈ vRank H ∧
      γ ∈ U ∧
      ∅ ∉ U ∧
      (∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ γ → Y ∈ U) ∧
      (∀ X Y, X ∈ U → Y ∈ U → sep γ (fun z => z ∈ X ∧ z ∈ Y) ∈ U) ∧
      (∀ X, X ⊆ γ → X ∈ U ∨ sep γ (fun z => z ∉ X) ∈ U) ∧
      (∀ α, α ∈ γ → up α α ∉ U) ∧
      (∀ f, f ∈ vRank H → IsFun f γ γ → (∀ ξ, ξ ∈ γ → ξ ≠ ∅ → app f ξ ∈ ξ) →
        sep γ (fun ξ => app f ξ ⊆ κ) ∈ U ∨
        ∃ α₀, κ ∈ α₀ ∧ α₀ ∈ γ ∧ sep γ (fun ξ => app f ξ = α₀) ∈ U) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix olam1 hlam1H hγlam1 =>
    Bk.tailNormalU_is_tail_normal_ultrafilter
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix olam1 hlam1H hγlam1

theorem ModelsZFAxioms.extendible_intI3_forces_tail_normal_ultrafilter_on_gamma
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c β : V,
      ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      Ord β →
      ∃ H r₀ c₀ γ,
        ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
        Elementary (vRank H) r₀ ∧
        CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
        κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
        let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
        let U := tailNormalU r₀ γ
        Ord lam1 ∧ γ ∈ lam1 ∧ lam1 ∈ H ∧
        U ∈ vRank (succ lam1) ∧
        U ∈ vRank H ∧
        γ ∈ U ∧
        ∅ ∉ U ∧
        (∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ γ → Y ∈ U) ∧
        (∀ X Y, X ∈ U → Y ∈ U → sep γ (fun z => z ∈ X ∧ z ∈ Y) ∈ U) ∧
        (∀ X, X ⊆ γ → X ∈ U ∨ sep γ (fun z => z ∉ X) ∈ U) ∧
        (∀ α, α ∈ γ → up α α ∉ U) ∧
        (∀ f, f ∈ vRank H → IsFun f γ γ → (∀ ξ, ξ ∈ γ → ξ ≠ ∅ → app f ξ ∈ ξ) →
          sep γ (fun ξ => app f ξ ⊆ κ) ∈ U ∨
          ∃ α₀, κ ∈ α₀ ∧ α₀ ∈ γ ∧ sep γ (fun ξ => app f ξ = α₀) ∈ U) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_forces_tail_normal_ultrafilter_on_gamma he hq cqc hcκ oβ

theorem ModelsZFAxioms.no_extendible_intI3_with_r0_fixed_ultrafilter_least_measure_in_upper_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ γ lam1 U β₀ : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord lam1 → lam1 ∈ H → app r₀ lam1 = lam1 →
      γ ∈ H → γ ∈ app r₀ γ →
      lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))) →
      U ∈ vRank H → app r₀ U = U → U ⊆ pow lam1 →
      β₀ ∈ lam1 → β₀ ∈ U → (∀ β, β ∈ β₀ → β ∉ U) →
      γ ⊆ β₀ →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ olam1 hlam1H hfixlam1 hγH hγ_lt hlam1_eq
      hUM hfixU hU_sub hβ₀_lam1 hβ₀_U hβ₀_min hγ_sub_β₀ =>
    Bk.no_extendible_intI3_with_r0_fixed_ultrafilter_least_measure_in_upper_interval
      cH er₀ olam1 hlam1H hfixlam1 hγH hγ_lt hlam1_eq
      hUM hfixU hU_sub hβ₀_lam1 hβ₀_U hβ₀_min hγ_sub_β₀

theorem ModelsZFAxioms.r0_fixed_ultrafilter_on_lam1_dichotomy
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ γ lam1 U : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord lam1 → lam1 ∈ H → app r₀ lam1 = lam1 →
      γ ∈ H → γ ∈ app r₀ γ →
      lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))) →
      U ∈ vRank H → app r₀ U = U → U ⊆ pow lam1 →
      (∃ β₀, β₀ ∈ γ ∧ β₀ ∈ U) ∨ (∀ β, β ∈ lam1 → β ∉ U) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ cH er₀ olam1 hlam1H hfixlam1 hγH hγ_lt hlam1_eq
      hUM hfixU hU_sub =>
    Bk.r0_fixed_ultrafilter_on_lam1_dichotomy
      cH er₀ olam1 hlam1H hfixlam1 hγH hγ_lt hlam1_eq
      hUM hfixU hU_sub

end ExtendibleIntI3KetonenSupElemAndTailNormalUltrafilterCliff
end
end Bk
