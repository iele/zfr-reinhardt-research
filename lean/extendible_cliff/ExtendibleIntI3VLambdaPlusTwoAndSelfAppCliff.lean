import ExtendibleIntI3DoubleTowerAndKetonenSupCliff

/-!
# Wave 80 Gen-190 (`LW-578`, Track XVIII — Historic 200th-Core Milestone Wave):
# Upper-Limit `V_{λ₁+1} ≺ V_{λ₁+1}`, `V_{λ₁+2} ≺ V_{λ₁+2}`, Self-Applied Embedding Tower on `V_{λ₁}`,
# and Pure-`ZF` Local Rigidity Refutations under Choiceless `Extendible(κ) + IsIntElem(V_κ, q)`

Built directly on `ExtendibleIntI3DoubleTowerAndKetonenSupCliff` (Wave 79 Gen-189) over arbitrary
first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless `ZF`
(**zero `AC`, zero `DC`, zero `WO`, zero toy wrapper structures**).

## Main Theorems
1. **`extendible_intI3_forces_Vlam1_plus_one_and_plus_two_elem`** (Theorem 1):
   Since `lam1 ∈ H`, `ClosedRank H`, and `app r₀ lam1 = lam1`:
   - `succ lam1 ∈ H`, `succ (succ lam1) ∈ H`,
   - `app r₀ (succ lam1) = succ lam1`, `app r₀ (succ (succ lam1)) = succ (succ lam1)`,
   - `r₀` restricts to nontrivial elementary self-embeddings on **both**
     `vRank (succ lam1)` (`Elementary (vRank (succ lam1)) (graph (vRank (succ lam1)) (app r₀))`)
     AND `vRank (succ (succ lam1))`
     (`Elementary (vRank (succ (succ lam1))) (graph (vRank (succ (succ lam1))) (app r₀))`),
     fixing `κ` and `lam1`, with first critical point `c₀ ∈ κ` and second critical point
     `γ ∈ (κ, lam1)` (fixing every ordinal strictly between `κ` and `γ`).
2. **`extendible_intI3_forces_self_applied_embedding_tower_on_Vlam1`** (Theorem 2):
   For `e₀ := graph (vRank lam1) (app r₀)` (`e₀ ∈ vRank (succ lam1)` and `e₀ ∈ vRank H`)
   and the iterated self-application sequence `e_n := iterApp r₀ n e₀` (`n : Nat`), prove in pure `ZF`:
   - (a) `e_n ∈ vRank (succ lam1) ∧ e_n ∈ vRank H ∧ Elementary (vRank lam1) e_n`,
   - (b) `app e_n κ = κ`,
   - (c) `iterApp r₀ n γ ∈ app e_n (iterApp r₀ n γ)` AND
         `∀ α, κ ∈ α → α ∈ iterApp r₀ n γ → app e_n α = α`
         (so `iterApp r₀ n γ` is the **exact least moved ordinal above `κ`** of `e_n`),
   - (d) `∀ n m : Nat, n ≠ m → iterApp r₀ n e₀ ≠ iterApp r₀ m e₀`, with strictly ascending
         upper critical points `iterApp r₀ n γ ∈ iterApp r₀ (n + 1) γ` inside `(κ, lam1)`.
3. **Pure-`ZF` Local Contradictions (`⊢ False`)** (Theorem 3):
   - (a) `no_extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_upper_tower`:
         no `r₀`-fixed function `f ∈ vRank H` mapping `ω` into `[γ, lam1)` can exist (`⊢ False`),
         and in particular **`app r₀ (omegaRec γ (app r₀)) ≠ omegaRec γ (app r₀)`**.
   - (b) `no_extendible_intI3_with_r0_fixed_elem_on_Vlam1_with_upper_crit_in_interval`:
         no `r₀`-fixed elementary self-embedding `e ∈ vRank (succ lam1)` of `vRank lam1` can have
         its least moved ordinal above `κ` inside `[γ, lam1)` (`⊢ False`),
         and in particular **`app r₀ e₀ ≠ e₀`**.
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section ExtendibleIntI3VLambdaPlusTwoAndSelfAppCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Pure-`ZF` Helpers (Rank Restriction, Pairs in Limit Ranks, `r₀` Transfer) -/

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

/-- Restrict an elementary self-embedding `r : vRank H ≺ vRank H` fixing an ordinal `lam ∈ H`
to an elementary self-embedding of `vRank lam` (no `ClosedRank lam` required). -/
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

/-- `r : vRank H ≺ vRank H` preserves `succ` on `H`. -/
private theorem elementary_maps_succ {H r x : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hxH : x ∈ H) :
    app r (succ x) = succ (app r x) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hxM : x ∈ vRank H := ord_mem_vRank cH.ord hxH
  have hsxM : succ x ∈ vRank H := ord_mem_vRank cH.ord (cH.limit x hxH)
  exact (UP_emb2_local (p := fun _ a b => b = succ a)
    (UP.isSucc (fun _ hM => IsVModel.trans hM) UT.last.old .last)
    hMH hMH er.toElemEmb hxM hsxM).mp rfl

/-- `r : vRank H ≺ vRank H` fixes `∅`. -/
private theorem elementary_fixes_empty {H r : V} (cH : ClosedRank H) (er : Elementary (vRank H) r) :
    app r ∅ = ∅ := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  exact (UP.emb1 (C := IsVModel) (p := fun _ x => x = ∅)
    (UP.isEmpty (fun _ hM => IsVModel.trans hM) .last) hMH hMH er.toElemEmb h0M).mp rfl

/-- If `x, y ∈ vRank lam` and `IsLimitOrd lam`, then `up x y ∈ vRank lam`. -/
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

/-- If `x, y ∈ vRank lam` and `IsLimitOrd lam`, then `op x y ∈ vRank lam`. -/
private theorem op_mem_vRank_limit {lam x y : V} (hlim : IsLimitOrd lam)
    (hx : x ∈ vRank lam) (hy : y ∈ vRank lam) :
    op x y ∈ vRank lam :=
  up_mem_vRank_limit hlim (up_mem_vRank_limit hlim hx hx) (up_mem_vRank_limit hlim hx hy)

/-- `r : vRank H ≺ vRank H` preserves `op a b ∈ c` on `vRank H`. -/
private theorem elementary_op_mem {H r a b c : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (ha : a ∈ vRank H) (hb : b ∈ vRank H) (hc : c ∈ vRank H) :
    op a b ∈ c ↔ op (app r a) (app r b) ∈ app r c :=
  UP_emb3_local (p := fun _ x y z => op x y ∈ z)
    (UP.opMem (fun _ hM => IsVModel.trans hM) UT.last.old.old UT.last.old .last)
    (Or.inl ⟨H, cH, rfl⟩) (Or.inl ⟨H, cH, rfl⟩) er.toElemEmb ha hb hc

/-- `r : vRank H ≺ vRank H` preserves `IsFun e a b` on `vRank H`. -/
private theorem elementary_isFun {H r e a b : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (he : e ∈ vRank H) (ha : a ∈ vRank H) (hb : b ∈ vRank H) :
    IsFun e a b ↔ IsFun (app r e) (app r a) (app r b) :=
  UP_emb3_local (p := fun _ f x y => IsFun f x y)
    (UP.isFun (fun _ hM => IsVModel.trans hM) UT.last.old.old UT.last.old .last)
    (Or.inl ⟨H, cH, rfl⟩) (Or.inl ⟨H, cH, rfl⟩) er.toElemEmb he ha hb

/-- Fundamental self-application commutation identity:
for any function `e ∈ vRank H` with `IsFun e a b` (`a, b ∈ vRank H`) and any `x ∈ a`,
`app (app r e) (app r x) = app r (app e x)`. -/
private theorem elementary_app_comm {H r e a b x : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (he : e ∈ vRank H) (ha : a ∈ vRank H) (hb : b ∈ vRank H)
    (hf : IsFun e a b) (hx : x ∈ a) :
    app (app r e) (app r x) = app r (app e x) := by
  have hM : TransSet (vRank H) := trans_vRank cH.ord
  have hf' : IsFun (app r e) (app r a) (app r b) :=
    (elementary_isFun cH er he ha hb).mp hf
  have hxM : x ∈ vRank H := hM _ ha x hx
  have hyM : app e x ∈ vRank H := hM _ hb _ (hf.app hx)
  have hop_in : op x (app e x) ∈ e := hf.op_mem.mpr ⟨hx, rfl⟩
  have hop_in' : op (app r x) (app r (app e x)) ∈ app r e :=
    (elementary_op_mem cH er hxM hyM he).mp hop_in
  exact (hf'.op_mem.mp hop_in').2.symm

/-- `op a b = p` expressed as a pure Δ₀ `Formula` over any transitive model containing `a, b, p`. -/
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

/-- `op a b ∈ e` expressed as a pure Δ₀ `Formula` over any transitive model containing `a, b, e`. -/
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

/-- Split a map `Fin n → Option α` into bound (`none`) vs free (`some (Fin m)`). -/
private def splitOpt {α : Type} : (n : Nat) → (Fin n → Option α) →
    Σ m : Nat, (Fin n → Option (Fin m)) × (Fin m → α)
  | 0, _ => ⟨0, Fin.elim0, Fin.elim0⟩
  | n + 1, g =>
      let prev := splitOpt n (fun i => g ⟨i.val, by omega⟩)
      match g ⟨n, by omega⟩ with
      | none => ⟨prev.1, fun i => if hi : i.val < n then prev.2.1 ⟨i.val, hi⟩ else none, prev.2.2⟩
      | some a => ⟨prev.1 + 1,
          fun i => if hi : i.val < n then (prev.2.1 ⟨i.val, hi⟩).map Fin.castSucc else some ⟨prev.1, by omega⟩,
          fun j => if hj : j.val < prev.1 then prev.2.2 ⟨j.val, hj⟩ else a⟩

private theorem splitOpt_spec {α : Type} : ∀ (n : Nat) (g : Fin n → Option α) (i : Fin n),
    Option.map (splitOpt n g).2.2 ((splitOpt n g).2.1 i) = g i
  | 0, _, i => i.elim0
  | n + 1, g, i => by
    change Option.map
      (match g ⟨n, by omega⟩ with
      | none => (⟨(splitOpt n (fun j => g ⟨j.val, by omega⟩)).1,
          fun i => if hi : i.val < n then (splitOpt n (fun j => g ⟨j.val, by omega⟩)).2.1 ⟨i.val, hi⟩ else none,
          (splitOpt n (fun j => g ⟨j.val, by omega⟩)).2.2⟩ : Σ m, (Fin (n + 1) → Option (Fin m)) × (Fin m → α))
      | some a => ⟨(splitOpt n (fun j => g ⟨j.val, by omega⟩)).1 + 1,
          fun i => if hi : i.val < n then ((splitOpt n (fun j => g ⟨j.val, by omega⟩)).2.1 ⟨i.val, hi⟩).map Fin.castSucc
                   else some ⟨(splitOpt n (fun j => g ⟨j.val, by omega⟩)).1, by omega⟩,
          fun j => if hj : j.val < (splitOpt n (fun j => g ⟨j.val, by omega⟩)).1
                   then (splitOpt n (fun j => g ⟨j.val, by omega⟩)).2.2 ⟨j.val, hj⟩ else a⟩).2.2
      ((match g ⟨n, by omega⟩ with
      | none => (⟨(splitOpt n (fun j => g ⟨j.val, by omega⟩)).1,
          fun i => if hi : i.val < n then (splitOpt n (fun j => g ⟨j.val, by omega⟩)).2.1 ⟨i.val, hi⟩ else none,
          (splitOpt n (fun j => g ⟨j.val, by omega⟩)).2.2⟩ : Σ m, (Fin (n + 1) → Option (Fin m)) × (Fin m → α))
      | some a => ⟨(splitOpt n (fun j => g ⟨j.val, by omega⟩)).1 + 1,
          fun i => if hi : i.val < n then ((splitOpt n (fun j => g ⟨j.val, by omega⟩)).2.1 ⟨i.val, hi⟩).map Fin.castSucc
                   else some ⟨(splitOpt n (fun j => g ⟨j.val, by omega⟩)).1, by omega⟩,
          fun j => if hj : j.val < (splitOpt n (fun j => g ⟨j.val, by omega⟩)).1
                   then (splitOpt n (fun j => g ⟨j.val, by omega⟩)).2.2 ⟨j.val, hj⟩ else a⟩).2.1 i) = g i
    have hih := splitOpt_spec n (fun j => g ⟨j.val, by omega⟩)
    cases hgn : g ⟨n, by omega⟩ with
    | none =>
      dsimp only
      by_cases hi : i.val < n
      · simp only [hi, dite_true]; exact hih ⟨i.val, hi⟩
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi))
        simp only [hi, dite_false, Option.map_none]; rw [heq]; exact hgn.symm
    | some a =>
      dsimp only
      by_cases hi : i.val < n
      · simp only [hi, dite_true]
        have h1 := hih ⟨i.val, hi⟩
        cases hr : (splitOpt n (fun j => g ⟨j.val, by omega⟩)).2.1 ⟨i.val, hi⟩ with
        | none =>
          rw [hr] at h1; simp only [Option.map_none] at h1 ⊢; exact h1
        | some idx =>
          rw [hr] at h1
          simp only [Option.map_some, Fin.castSucc, Fin.castAdd, Fin.castLE, idx.isLt, dite_true] at h1 ⊢
          exact h1
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi))
        simp only [hi, dite_false, Option.map_some, Nat.lt_irrefl]; rw [heq]; exact hgn.symm

/-- Factor any `Formula ι` through a finite `Fin k`, never assuming `ι` is inhabited. -/
private theorem Formula.factor_option_fin : ∀ {ι : Type} (φ : Formula ι),
    ∃ (k : Nat) (ψ : Formula (Fin k)) (f : Fin k → ι),
      ∀ (M : V) (v : ι → V), φ.sat M v ↔ ψ.sat M (v ∘ f)
  | _, .mem a b =>
      ⟨2, .mem ⟨0, by omega⟩ ⟨1, by omega⟩,
        fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b,
        fun _ _ => Iff.rfl⟩
  | _, .eq a b =>
      ⟨2, .eq ⟨0, by omega⟩ ⟨1, by omega⟩,
        fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b,
        fun _ _ => Iff.rfl⟩
  | _, .neg φ => by
      obtain ⟨k, ψ, f, h⟩ := Formula.factor_option_fin φ
      exact ⟨k, .neg ψ, f, fun M v => not_congr (h M v)⟩
  | _, .and φ₁ φ₂ => by
      obtain ⟨k₁, ψ₁, f₁, h₁⟩ := Formula.factor_option_fin φ₁
      obtain ⟨k₂, ψ₂, f₂, h₂⟩ := Formula.factor_option_fin φ₂
      let f : Fin (k₁ + k₂) → _ := fun i =>
        if hi : i.val < k₁ then f₁ ⟨i.val, hi⟩ else f₂ ⟨i.val - k₁, by omega⟩
      refine ⟨k₁ + k₂, .and (ψ₁.ren (Fin.castAdd k₂)) (ψ₂.ren (Fin.natAdd k₁)), f, ?_⟩
      intro M v
      refine and_congr ?_ ?_
      · rw [sat_ren_local]
        have heq : (v ∘ f) ∘ Fin.castAdd k₂ = v ∘ f₁ := by
          funext i; simp [f, Function.comp, Fin.castAdd, i.isLt]
        rw [heq]; exact h₁ M v
      · rw [sat_ren_local]
        have heq : (v ∘ f) ∘ Fin.natAdd k₁ = v ∘ f₂ := by
          funext i; simp [f, Function.comp, Fin.natAdd, show ¬(k₁ + i.val < k₁) by omega]
        rw [heq]; exact h₂ M v
  | _, .all φ => by
      obtain ⟨k, ψ, f, h⟩ := Formula.factor_option_fin φ
      have hr := splitOpt_spec k f
      refine ⟨(splitOpt k f).1, .all (ψ.ren (splitOpt k f).2.1), (splitOpt k f).2.2, fun M v => ?_⟩
      simp only [Formula.sat]
      refine forall_congr' fun x => imp_congr_right fun _ => ?_
      rw [h M (extendEnv v x), sat_ren_local]
      have heq : extendEnv v x ∘ f = extendEnv (v ∘ (splitOpt k f).2.2) x ∘ (splitOpt k f).2.1 := by
        funext i
        have hri := hr i
        cases hri_val : (splitOpt k f).2.1 i with
        | none =>
          rw [hri_val] at hri; simp at hri
          simp [Function.comp, hri.symm, extendEnv, hri_val]
        | some j =>
          rw [hri_val] at hri; simp at hri
          simp [Function.comp, hri.symm, extendEnv, hri_val]
      rw [heq]

private def wrapAll : (n : Nat) → Formula (Fin (2 + n)) → Formula (Fin 2)
  | 0, g => g
  | n + 1, g => wrapAll n (.all (.imp (.mem none (some ⟨0, by omega⟩))
      (g.ren (fun i =>
        if h : i.val < 2 + n then some ⟨i.val, h⟩ else none))))

private theorem wrapAll_sat {H M : V} (hTH : TransSet (vRank H)) (hMM : M ∈ vRank H) :
    ∀ (n : Nat) (g : Formula (Fin (2 + n))) (env : Fin 2 → V),
      env ⟨0, by omega⟩ = M →
      ((wrapAll n g).sat (vRank H) env ↔
        ∀ assign : Fin n → V, (∀ i, assign i ∈ M) →
          g.sat (vRank H) (fun i =>
            if h : i.val < 2 then env ⟨i.val, h⟩ else assign ⟨i.val - 2, by omega⟩))
  | 0, g, env, _ => by
      constructor
      · intro hg assign _
        have heq : (fun i : Fin 2 =>
            if h : i.val < 2 then env ⟨i.val, h⟩ else assign ⟨i.val - 2, by omega⟩) = env := by
          funext i; simp [show i.val < 2 by omega]
        rw [heq]; exact hg
      · intro h
        have heq : (fun i : Fin 2 =>
            if h : i.val < 2 then env ⟨i.val, h⟩ else (Fin.elim0 : Fin 0 → V) ⟨i.val - 2, by omega⟩) = env := by
          funext i; simp [show i.val < 2 by omega]
        rw [← heq]; exact h Fin.elim0 (fun i => i.elim0)
  | n + 1, g, env, hM0 => by
      unfold wrapAll
      rw [wrapAll_sat hTH hMM n _ env hM0]
      constructor
      · intro h assign hassign
        let assign' : Fin n → V := fun i => assign ⟨i.val, by omega⟩
        let x : V := assign ⟨n, by omega⟩
        have hxM : x ∈ M := hassign ⟨n, by omega⟩
        have hxH : x ∈ vRank H := hTH _ hMM x hxM
        have h1 := h assign' (fun i => hassign ⟨i.val, by omega⟩)
        simp only [Formula.sat, Formula.sat_imp, extendEnv] at h1
        have h2 := h1 x hxH (by
          simp only [show (0 : Nat) < 2 by omega, dite_true]
          exact hM0.symm ▸ hxM)
        rw [sat_ren_local] at h2
        have heq : extendEnv (fun i : Fin (2 + n) =>
              if h : i.val < 2 then env ⟨i.val, h⟩ else assign' ⟨i.val - 2, by omega⟩) x ∘
            (fun i : Fin (2 + (n + 1)) =>
              if h : i.val < 2 + n then some ⟨i.val, h⟩ else none) =
            (fun i : Fin (2 + (n + 1)) =>
              if h : i.val < 2 then env ⟨i.val, h⟩ else assign ⟨i.val - 2, by omega⟩) := by
          funext i
          dsimp only [Function.comp]
          by_cases hi2 : i.val < 2
          · have hin : i.val < 2 + n := by omega
            simp only [hin, hi2, dite_true, extendEnv]
          · by_cases hin : i.val < 2 + n
            · simp only [hin, hi2, dite_true, dite_false, extendEnv, assign']
            · have hi_eq : i.val - 2 = n := by omega
              simp only [hin, hi2, dite_false, extendEnv, x]
              congr 1; exact Fin.ext hi_eq.symm
        rwa [heq] at h2
      · intro h assign' hassign'
        simp only [Formula.sat, Formula.sat_imp, extendEnv]
        intro x _ hxM
        have hxM' : x ∈ M := by
          simp only [show (0 : Nat) < 2 by omega, dite_true] at hxM
          exact hM0 ▸ hxM
        rw [sat_ren_local]
        let assign : Fin (n + 1) → V := fun i =>
          if hi : i.val < n then assign' ⟨i.val, hi⟩ else x
        have hres := h assign (fun i => by
          dsimp only [assign]
          by_cases hi : i.val < n
          · simp only [hi, dite_true]; exact hassign' ⟨i.val, hi⟩
          · simp only [hi, dite_false]; exact hxM')
        have heq : extendEnv (fun i : Fin (2 + n) =>
              if h : i.val < 2 then env ⟨i.val, h⟩ else assign' ⟨i.val - 2, by omega⟩) x ∘
            (fun i : Fin (2 + (n + 1)) =>
              if h : i.val < 2 + n then some ⟨i.val, h⟩ else none) =
            (fun i : Fin (2 + (n + 1)) =>
              if h : i.val < 2 then env ⟨i.val, h⟩ else assign ⟨i.val - 2, by omega⟩) := by
          funext i
          dsimp only [Function.comp]
          by_cases hi2 : i.val < 2
          · have hin : i.val < 2 + n := by omega
            simp only [hin, hi2, dite_true, extendEnv]
          · by_cases hin : i.val < 2 + n
            · have hsub : i.val - 2 < n := by omega
              simp only [hin, hi2, dite_true, dite_false, extendEnv, assign, hsub]
            · have hsub : ¬(i.val - 2 < n) := by omega
              simp only [hin, hi2, dite_false, extendEnv, assign, hsub]
        rwa [heq]

/-- Transfer `Elementary M e` through `r₀ : vRank H ≺ vRank H` when `app r₀ M = M`
(zero `AC`, zero `DC`, pure first-order `ZF`!). -/
private theorem elementary_transfer_fixed_model {H r₀ M e : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hMT : TransSet M) (hMM : M ∈ vRank H) (hfixM : app r₀ M = M)
    (heM : e ∈ vRank H) (ee : Elementary M e) :
    Elementary M (app r₀ e) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hf' : IsFun (app r₀ e) M M := by
    have h := (elementary_isFun cH er₀ heM hMM hMM).mp ee.1
    rwa [hfixM] at h
  refine ⟨hf', ?_⟩
  intro ι φ v hv
  obtain ⟨k, ψ, f, hfac⟩ := Formula.factor_option_fin (V := V) φ
  rw [hfac M v, hfac M (fun i => app (app r₀ e) (v i))]
  have hvf : ∀ i : Fin k, (v ∘ f) i ∈ M := fun i => hv (f i)
  suffices hfin : ∀ (u : Fin k → V), (∀ i, u i ∈ M) →
      (ψ.sat M u ↔ ψ.sat M (fun i => app (app r₀ e) (u i))) by
    exact hfin (v ∘ f) hvf
  let idxM : Fin (2 + k + k) := ⟨0, by omega⟩
  let idxE : Fin (2 + k + k) := ⟨1, by omega⟩
  let idxV (i : Fin k) : Fin (2 + k + k) := ⟨2 + i.val, by omega⟩
  let idxW (i : Fin k) : Fin (2 + k + k) := ⟨2 + k + i.val, by omega⟩
  let allOpMem : Nat → Formula (Fin (2 + k + k)) := fun m =>
    Nat.rec (.eq idxM idxM) (fun j acc =>
      if hj : j < k then .and (isOpMemFormula (idxV ⟨j, hj⟩) (idxW ⟨j, hj⟩) idxE) acc else acc) m
  have hallOp_sat : ∀ (m : Nat) (env : Fin (2 + k + k) → V),
      env idxE ∈ vRank H →
      (∀ i : Fin k, env (idxV i) ∈ vRank H ∧ env (idxW i) ∈ vRank H) →
      ((allOpMem m).sat (vRank H) env ↔
        ∀ j : Fin k, j.val < m → op (env (idxV j)) (env (idxW j)) ∈ env idxE) := by
    intro m env hE hVW
    induction m with
    | zero =>
      simp [allOpMem, Formula.sat]
    | succ m ih =>
      by_cases hm : m < k
      · have hstep : allOpMem (m + 1) =
            .and (isOpMemFormula (idxV ⟨m, hm⟩) (idxW ⟨m, hm⟩) idxE) (allOpMem m) := by
          simp only [allOpMem, hm, dite_true]
        rw [hstep, Formula.sat]
        rw [isOpMemFormula_sat hTH _ _ _ env (hVW ⟨m, hm⟩).1 (hVW ⟨m, hm⟩).2 hE, ih]
        constructor
        · rintro ⟨hhead, htail⟩ j hj
          by_cases hjm : j.val < m
          · exact htail j hjm
          · have heq : j = ⟨m, hm⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.not_lt.mp hjm))
            rw [heq]; exact hhead
        · intro h
          exact ⟨h ⟨m, hm⟩ (Nat.lt_succ_self m), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩
      · have hstep : allOpMem (m + 1) = allOpMem m := by
          simp only [allOpMem, hm, dite_false]
        rw [hstep, ih]
        constructor
        · intro h j hj; exact h j (by omega)
        · intro h j hj; exact h j (by omega)
  let fV : Option (Fin k) → Fin (2 + k + k) := fun | none => idxM | some i => idxV i
  let fW : Option (Fin k) → Fin (2 + k + k) := fun | none => idxM | some i => idxW i
  let bodyBase : Formula (Fin (2 + k + k)) :=
    .imp (allOpMem k)
      (.and (.imp (ψ.rel2.ren fV) (ψ.rel2.ren fW))
            (.imp (ψ.rel2.ren fW) (ψ.rel2.ren fV)))
  let castIdx : Fin (2 + k + k) → Fin (2 + (k + k)) := fun i => ⟨i.val, by omega⟩
  let sent : Formula (Fin 2) := wrapAll (k + k) (bodyBase.ren castIdx)
  let envSrc : Fin 2 → V := fun | ⟨0, _⟩ => M | ⟨1, _⟩ => e
  let envImg : Fin 2 → V := fun | ⟨0, _⟩ => M | ⟨1, _⟩ => app r₀ e
  have hsrc : sent.sat (vRank H) envSrc := by
    rw [wrapAll_sat hTH hMM (k + k) _ envSrc rfl]
    intro assign hassign
    rw [sat_ren_local]
    let fullEnv : Fin (2 + k + k) → V := (fun i : Fin (2 + (k + k)) =>
      if h : i.val < 2 then envSrc ⟨i.val, h⟩ else assign ⟨i.val - 2, by omega⟩) ∘ castIdx
    have hV : ∀ i : Fin k, fullEnv (idxV i) ∈ M := fun i => by
      dsimp only [fullEnv, Function.comp, castIdx, idxV]
      have hnot : ¬(2 + i.val < 2) := by omega
      simp only [hnot, dite_false]
      have hval : 2 + i.val - 2 = i.val := Nat.add_sub_cancel_left 2 i.val
      exact (congrArg (fun n => assign n) (Fin.ext hval : (⟨2 + i.val - 2, by omega⟩ : Fin (k + k)) = ⟨i.val, by omega⟩)) ▸ hassign ⟨i.val, by omega⟩
    have hW : ∀ i : Fin k, fullEnv (idxW i) ∈ M := fun i => by
      dsimp only [fullEnv, Function.comp, castIdx, idxW]
      have hnot : ¬(2 + k + i.val < 2) := by omega
      simp only [hnot, dite_false]
      have hval : 2 + k + i.val - 2 = k + i.val := by omega
      exact (congrArg (fun n => assign n) (Fin.ext hval : (⟨2 + k + i.val - 2, by omega⟩ : Fin (k + k)) = ⟨k + i.val, by omega⟩)) ▸ hassign ⟨k + i.val, by omega⟩
    have hM_eq : fullEnv idxM = M := rfl
    have hE_eq : fullEnv idxE = e := rfl
    dsimp only [bodyBase]
    simp only [Formula.sat, Formula.sat_imp]
    intro hop
    have hpair := (hallOp_sat k fullEnv (hE_eq ▸ heM) (fun i => ⟨hTH _ hMM _ (hV i), hTH _ hMM _ (hW i)⟩)).mp hop
    have hw_eq : ∀ i : Fin k, fullEnv (idxW i) = app e (fullEnv (idxV i)) := fun i =>
      (ee.1.op_mem.mp (hE_eq ▸ hpair i i.isLt)).2
    rw [sat_ren_local, sat_ren_local]
    have hL : (fullEnv ∘ fV) = extendEnv (fun i => fullEnv (idxV i)) M := by
      funext a; cases a <;> simp [Function.comp, fV, extendEnv, hM_eq]
    have hR : (fullEnv ∘ fW) = extendEnv (fun i => app e (fullEnv (idxV i))) M := by
      funext a; cases a with
      | none => simp [Function.comp, fW, extendEnv, hM_eq]
      | some i => simp [Function.comp, fW, extendEnv, hw_eq i]
    rw [hL, hR, Formula.sat_rel2 hMT hMM hTH ψ _ hV,
        Formula.sat_rel2 hMT hMM hTH ψ _ (fun i => ee.1.app (hV i))]
    have h := ee.2 ψ (fun i => fullEnv (idxV i)) hV
    exact ⟨h.mp, h.mpr⟩
  have himg : sent.sat (vRank H) envImg := by
    have h := (er₀.2 sent envSrc (fun | ⟨0, _⟩ => hMM | ⟨1, _⟩ => heM)).mp hsrc
    have heq : (fun i : Fin 2 => app r₀ (envSrc i)) = envImg := by
      funext i; match i with | ⟨0, _⟩ => exact hfixM | ⟨1, _⟩ => rfl
    rwa [heq] at h
  rw [wrapAll_sat hTH hMM (k + k) _ envImg rfl] at himg
  intro u hu
  let assign : Fin (k + k) → V := fun i =>
    if hi : i.val < k then u ⟨i.val, hi⟩ else app (app r₀ e) (u ⟨i.val - k, by omega⟩)
  have hassign : ∀ i : Fin (k + k), assign i ∈ M := fun i => by
    dsimp only [assign]
    by_cases hi : i.val < k
    · simp only [hi, dite_true]; exact hu ⟨i.val, hi⟩
    · simp only [hi, dite_false]; exact hf'.app (hu ⟨i.val - k, by omega⟩)
  have hinst := himg assign hassign
  rw [sat_ren_local] at hinst
  let fullEnv : Fin (2 + k + k) → V := (fun i : Fin (2 + (k + k)) =>
    if h : i.val < 2 then envImg ⟨i.val, h⟩ else assign ⟨i.val - 2, by omega⟩) ∘ castIdx
  have hV_eq : ∀ i : Fin k, fullEnv (idxV i) = u i := fun i => by
    dsimp only [fullEnv, Function.comp, castIdx, idxV, assign]
    have hnot : ¬(2 + i.val < 2) := by omega
    have hlt : 2 + i.val - 2 < k := by omega
    simp only [hnot, hlt, dite_false, dite_true]
    exact congrArg u (Fin.ext (Nat.add_sub_cancel_left 2 i.val))
  have hW_eq : ∀ i : Fin k, fullEnv (idxW i) = app (app r₀ e) (u i) := fun i => by
    dsimp only [fullEnv, Function.comp, castIdx, idxW, assign]
    have hnot : ¬(2 + k + i.val < 2) := by omega
    have hnotk : ¬(2 + k + i.val - 2 < k) := by omega
    simp only [hnot, hnotk, dite_false]
    exact congrArg (fun j => app (app r₀ e) (u j)) (Fin.ext (show 2 + k + i.val - 2 - k = i.val by rw [show 2 + k + i.val = 2 + (k + i.val) by rw [Nat.add_assoc], Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]))
  have hM_eq : fullEnv idxM = M := rfl
  have hE_eq : fullEnv idxE = app r₀ e := rfl
  have hop_ok : (allOpMem k).sat (vRank H) fullEnv := by
    refine (hallOp_sat k fullEnv (hE_eq ▸ er₀.1.app heM)
      (fun i => ⟨hTH _ hMM _ (hV_eq i ▸ hu i), hTH _ hMM _ (hW_eq i ▸ hf'.app (hu i))⟩)).mpr ?_
    intro j _
    rw [hE_eq, hV_eq j, hW_eq j]
    exact hf'.op_mem.mpr ⟨hu j, rfl⟩
  have hiff : (ψ.rel2.ren fV).sat (vRank H) fullEnv ↔ (ψ.rel2.ren fW).sat (vRank H) fullEnv := by
    dsimp only [bodyBase] at hinst
    simp only [Formula.sat, Formula.sat_imp] at hinst
    have h := hinst hop_ok
    exact ⟨h.1, h.2⟩
  rw [sat_ren_local, sat_ren_local] at hiff
  have hL : (fullEnv ∘ fV) = extendEnv u M := by
    funext a; cases a with
    | none => simp [Function.comp, fV, extendEnv, hM_eq]
    | some i => simp [Function.comp, fV, extendEnv, hV_eq i]
  have hR : (fullEnv ∘ fW) = extendEnv (fun i => app (app r₀ e) (u i)) M := by
    funext a; cases a with
    | none => simp [Function.comp, fW, extendEnv, hM_eq]
    | some i => simp [Function.comp, fW, extendEnv, hW_eq i]
  rw [hL, hR, Formula.sat_rel2 hMT hMM hTH ψ _ hu,
      Formula.sat_rel2 hMT hMM hTH ψ _ (fun i => hf'.app (hu i))] at hiff
  exact hiff

/-! ## Section 2: `lam1` Limit Ordinal & Fixed-Point Properties -/

private theorem omegaTower_sup_basic {H r₀ B a : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oB : Ord B) (hBH : B ∈ H) (hfixB : app r₀ B = B)
    (haB : a ∈ B) (ha_lt : a ∈ app r₀ a) :
    let lam := un (repl (omega V) (app (omegaRec a (app r₀))))
    Ord lam ∧ IsLimitOrd lam ∧ a ∈ lam ∧ lam ⊆ B ∧ lam ∈ H ∧ app r₀ lam = lam := by
  intro lam
  have oH : Ord H := cH.ord
  have hM : TransSet (vRank H) := trans_vRank oH
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let seq := omegaRec a (app r₀)
  have hseq_zero : app seq ∅ = a := omegaRec_zero (by definable)
  have hseq_succ : ∀ n, n ∈ omega V → app seq (succ n) = app r₀ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hBM : B ∈ vRank H := ord_mem_vRank oH hBH
  have hseq_props : ∀ n, n ∈ omega V →
      Ord (app seq n) ∧ app seq n ∈ B ∧ app seq n ∈ app seq (succ n) ∧
      app r₀ (app seq n) = app seq (succ n) := by
    refine omega_induction
      (fun n => Ord (app seq n) ∧ app seq n ∈ B ∧ app seq n ∈ app seq (succ n) ∧
        app r₀ (app seq n) = app seq (succ n))
      (by definable) ?_ ?_
    · have hs0 : app seq (succ ∅) = app r₀ a := by rw [hseq_succ ∅ empty_mem_omega, hseq_zero]
      rw [hseq_zero, hs0]
      exact ⟨oB.mem haB, haB, ha_lt, rfl⟩
    · intro n hn ih
      have hnH : app seq n ∈ H := oH.mem_trans hBH ih.2.1
      have hsn_eq : app seq (succ n) = app r₀ (app seq n) := ih.2.2.2.symm
      have hnM : app seq n ∈ vRank H := ord_mem_vRank oH hnH
      have hsnB : app seq (succ n) ∈ B := by
        rw [hsn_eq, ← hfixB]; exact (er₀.toElemEmb.preserves hnM hBM).mp ih.2.1
      have hsnH : app seq (succ n) ∈ H := oH.mem_trans hBH hsnB
      have hsnM : app seq (succ n) ∈ vRank H := ord_mem_vRank oH hsnH
      have hssn_eq : app seq (succ (succ n)) = app r₀ (app seq (succ n)) :=
        hseq_succ (succ n) ((omega_least V).1.2 n hn)
      have hstep : app seq (succ n) ∈ app seq (succ (succ n)) := by
        rw [hssn_eq, hsn_eq]
        have h1 := (er₀.toElemEmb.preserves hnM hsnM).mp ih.2.2.1
        rwa [hsn_eq] at h1
      exact ⟨oB.mem hsnB, hsnB, hstep, hssn_eq.symm⟩
  have oLam : Ord lam := by
    constructor
    · intro x hx y hy
      obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
      exact mem_un.mpr ⟨_, hu, (hseq_props n hn).1.1 x hxu y hy⟩
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
      exact ((hseq_props n hn).1.mem hxu).1
  have hlam_sub_B : lam ⊆ B := fun x hx => by
    obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
    exact oB.1 _ (hseq_props n hn).2.1 x hxu
  have hlam_in_H : lam ∈ H := by
    rcases oB.trichotomy oLam with hltB | heqB | hgtB
    · exact (mem_not_self B (hlam_sub_B B hltB)).elim
    · rwa [← heqB]
    · exact oH.mem_trans hBH hgtB
  have hseq_mem_lam : ∀ n, n ∈ omega V → app seq n ∈ lam := fun n hn =>
    mem_un.mpr ⟨app seq (succ n), (mem_repl (by definable)).mpr ⟨succ n, (omega_least V).1.2 n hn, rfl⟩,
      (hseq_props n hn).2.2.1⟩
  have ha_mem_lam : a ∈ lam := by
    rw [← hseq_zero]; exact hseq_mem_lam ∅ empty_mem_omega
  have hlam_lim : IsLimitOrd lam := by
    refine ⟨oLam, ?_, fun x hx => ?_⟩
    · exact oLam.1 _ ha_mem_lam ∅ (by
        rcases (oB.mem haB).trichotomy ord_empty with h | h | h
        · exact (not_mem_empty _ h).elim
        · rw [h] at ha_lt; rw [elementary_fixes_empty cH er₀] at ha_lt
          exact (not_mem_empty _ ha_lt).elim
        · exact h)
    · obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
      have hxs : succ x ∈ app seq (succ n) := by
        have o1 := (hseq_props n hn).1
        have o2 := (hseq_props (succ n) ((omega_least V).1.2 n hn)).1
        have ox : Ord x := o1.mem hxu
        have hsub : succ x ⊆ app seq n := fun z hz => by
          rcases mem_succ.mp hz with hzx | rfl
          · exact o1.1 _ hxu z hzx
          · exact hxu
        rcases (Ord.succ ox).trichotomy o1 with h1 | h2 | h3
        · exact o2.1 _ (hseq_props n hn).2.2.1 _ h1
        · rw [h2]; exact (hseq_props n hn).2.2.1
        · exact (mem_not_self _ (hsub _ h3)).elim
      exact oLam.mem_trans (hseq_mem_lam (succ n) ((omega_least V).1.2 n hn)) hxs
  have hωM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hlamM : lam ∈ vRank H := ord_mem_vRank oH hlam_in_H
  have hfix_lam : app r₀ lam = lam := by
    let seqG := graph (omega V) (app seq)
    have hseq_fun : IsFun seqG (omega V) B := isFun_graph (by definable) (fun n hn => (hseq_props n hn).2.1)
    have happ_seqG : ∀ n, n ∈ omega V → app seqG n = app seq n := fun _ hn => app_graph (by definable) hn
    have hseqM : seqG ∈ vRank H := by
      have hδ : ∃ δ, δ ∈ H ∧ omega V ⊆ δ ∧ B ⊆ δ := by
        rcases (oH.mem cH.omega_mem).trichotomy oB with hlt | heq | hgt
        · exact ⟨B, hBH, fun x hx => oB.1 _ hlt x hx, fun _ hx => hx⟩
        · exact ⟨B, hBH, fun x hx => heq ▸ hx, fun _ hx => hx⟩
        · exact ⟨omega V, cH.omega_mem, fun _ hx => hx,
            fun x hx => (oH.mem cH.omega_mem).1 _ hgt x hx⟩
      obtain ⟨δ, hδH, hωδ, hBδ⟩ := hδ
      have oδ : Ord δ := oH.mem hδH
      have hsδH : succ δ ∈ H := cH.limit δ hδH
      have hssδH : succ (succ δ) ∈ H := cH.limit (succ δ) hsδH
      have hsssδH : succ (succ (succ δ)) ∈ H := cH.limit (succ (succ δ)) hssδH
      refine (mem_vRank_iff oH).mpr ⟨succ (succ (succ δ)), hsssδH, fun z hz => ?_⟩
      obtain ⟨n, hn, rfl⟩ := hseq_fun.mem.mp hz
      have hn_d : n ∈ vRank δ := ord_mem_vRank oδ (hωδ n hn)
      have hy_d : app seq n ∈ vRank δ := ord_mem_vRank oδ (hBδ _ (hseq_props n hn).2.1)
      have hpair1 : up n n ∈ vRank (succ δ) := (mem_vRank_succ_iff oδ).mpr fun t ht => by
        rcases mem_up.mp ht with rfl | rfl <;> exact hn_d
      have hpair2 : up n (app seq n) ∈ vRank (succ δ) := (mem_vRank_succ_iff oδ).mpr fun t ht => by
        rcases mem_up.mp ht with rfl | rfl <;> assumption
      have hop_mem : op n (app seq n) ∈ vRank (succ (succ δ)) :=
        (mem_vRank_succ_iff (Ord.succ oδ)).mpr fun u hu => by
          rcases mem_up.mp hu with rfl | rfl <;> assumption
      exact (mem_vRank_succ_iff (Ord.succ (Ord.succ oδ))).mpr fun w hw =>
        trans_vRank (Ord.succ (Ord.succ oδ)) _ hop_mem w (by rwa [happ_seqG n hn] at hw)
    let pSup : V → V → V → V → Prop := fun M ω f l =>
      (∀ α, α ∈ M → α ∈ l → ∃ n, n ∈ M ∧ n ∈ ω ∧ ∃ y, y ∈ M ∧ op n y ∈ f ∧ α ∈ y) ∧
      (∀ α, α ∈ M → (∃ n, n ∈ M ∧ n ∈ ω ∧ ∃ y, y ∈ M ∧ op n y ∈ f ∧ α ∈ y) → α ∈ l)
    have dpSup : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => pSup M i.1.1.2 i.1.2 i.2) :=
      UP.and
        (UP.all (UP.imp (UP.mem .last UT.last.old)
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
            (UP.ex (UP.and (UP.opMem (fun _ hM => IsVModel.trans hM) UT.last.old .last UT.last.old.old.old.old)
              (UP.mem UT.last.old.old .last)))))))
        (UP.all (UP.imp
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
            (UP.ex (UP.and (UP.opMem (fun _ hM => IsVModel.trans hM) UT.last.old .last UT.last.old.old.old.old)
              (UP.mem UT.last.old.old .last)))))
          (UP.mem .last UT.last.old)))
    have hsrc : pSup (vRank H) (omega V) seqG lam := by
      refine ⟨fun α _ hα => ?_, fun α _ ⟨n, _, hn, y, _, hny, hαy⟩ => ?_⟩
      · obtain ⟨u, hu, hαu⟩ := mem_un.mp hα
        obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
        exact ⟨n, hM _ hωM n hn, hn, app seq n, hM _ hBM _ (hseq_props n hn).2.1,
          hseq_fun.op_mem.mpr ⟨hn, (happ_seqG n hn).symm⟩, hαu⟩
      · rw [(hseq_fun.op_mem.mp hny).2, happ_seqG n hn] at hαy
        exact oLam.mem_trans (hseq_mem_lam n hn) hαy
    have himg : pSup (vRank H) (app r₀ (omega V)) (app r₀ seqG) (app r₀ lam) :=
      (UP_emb3_local dpSup hMH hMH er₀.toElemEmb hωM hseqM hlamM).mp hsrc
    have hfixω : app r₀ (omega V) = omega V :=
      (UP.emb1 (C := IsVModel) (p := fun _ x => x = omega V)
        (UP.isOmega (fun _ hM => IsVModel.trans hM) .last) hMH hMH er₀.toElemEmb hωM).mp rfl
    rw [hfixω] at himg
    have hseqG_img_fun : IsFun (app r₀ seqG) (omega V) B := by
      have h := (elementary_isFun cH er₀ hseqM hωM hBM).mp hseq_fun
      rwa [hfixω, hfixB] at h
    have happ_img : ∀ n, n ∈ omega V → app (app r₀ seqG) n = app seq (succ n) := fun n hn => by
      have hfixn : app r₀ n = n :=
        omega_induction (fun x => app r₀ x = x) (by definable) (elementary_fixes_empty cH er₀)
          (fun m hm ih => by
            rw [elementary_maps_succ cH er₀ (oH.mem_trans cH.omega_mem hm), ih]) n hn
      have h := elementary_app_comm cH er₀ hseqM hωM hBM hseq_fun hn
      rw [hfixn, happ_seqG n hn, (hseq_props n hn).2.2.2] at h
      exact h
    exact ext fun α => by
      constructor
      · intro hα
        obtain ⟨n, _, hn, y, _, hny, hαy⟩ := himg.1 α (hM _ (er₀.1.app hlamM) α hα) hα
        rw [(hseqG_img_fun.op_mem.mp hny).2, happ_img n hn] at hαy
        exact oLam.mem_trans (hseq_mem_lam (succ n) ((omega_least V).1.2 n hn)) hαy
      · intro hα
        obtain ⟨u, hu, hαu⟩ := mem_un.mp hα
        obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
        have hα_s : α ∈ app seq (succ n) :=
          (hseq_props (succ n) ((omega_least V).1.2 n hn)).1.1 _ (hseq_props n hn).2.2.1 α hαu
        refine himg.2 α (hM _ hlamM α hα) ⟨n, hM _ hωM n hn, hn, app seq (succ n),
          hM _ hBM _ (hseq_props (succ n) ((omega_least V).1.2 n hn)).2.1,
          hseqG_img_fun.op_mem.mpr ⟨hn, (happ_img n hn).symm⟩, hα_s⟩
  exact ⟨oLam, hlam_lim, ha_mem_lam, hlam_sub_B, hlam_in_H, hfix_lam⟩

/-! ## Section 3: Theorem 1 — `V_{lam1 + 1} ≺ V_{lam1 + 1}` and `V_{lam1 + 2} ≺ V_{lam1 + 2}` -/

/-- **Theorem 1 (`extendible_intI3_forces_Vlam1_plus_one_and_plus_two_elem`)**:
Under choiceless `Extendible(κ) + IsIntElem(V_κ, q)`, Wave 79's fixed upper-tower limit `lam1 ∈ H`
satisfies `succ lam1 ∈ H`, `succ (succ lam1) ∈ H`, both fixed by `r₀`, and `r₀` restricts to
nontrivial elementary self-embeddings on **both** `vRank (succ lam1)` AND `vRank (succ (succ lam1))`,
fixing `κ` and `lam1`, with first critical point `c₀ ∈ κ` and second critical point `γ ∈ (κ, lam1)`
(fixing every ordinal strictly between `κ` and `γ`). -/
theorem extendible_intI3_forces_Vlam1_plus_one_and_plus_two_elem {κ q c β : V}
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
      succ lam1 ∈ H ∧ succ (succ lam1) ∈ H ∧
      app r₀ (succ lam1) = succ lam1 ∧ app r₀ (succ (succ lam1)) = succ (succ lam1) ∧
      Elementary (vRank (succ lam1)) (graph (vRank (succ lam1)) (app r₀)) ∧
      app (graph (vRank (succ lam1)) (app r₀)) κ = κ ∧
      app (graph (vRank (succ lam1)) (app r₀)) lam1 = lam1 ∧
      CriticalAt (graph (vRank (succ lam1)) (app r₀)) c₀ ∧
      γ ∈ app (graph (vRank (succ lam1)) (app r₀)) γ ∧
      (∀ α, κ ∈ α → α ∈ γ → app (graph (vRank (succ lam1)) (app r₀)) α = α) ∧
      Elementary (vRank (succ (succ lam1))) (graph (vRank (succ (succ lam1))) (app r₀)) ∧
      app (graph (vRank (succ (succ lam1))) (app r₀)) κ = κ ∧
      app (graph (vRank (succ (succ lam1))) (app r₀)) lam1 = lam1 ∧
      CriticalAt (graph (vRank (succ (succ lam1))) (app r₀)) c₀ ∧
      γ ∈ app (graph (vRank (succ (succ lam1))) (app r₀)) γ ∧
      (∀ α, κ ∈ α → α ∈ γ → app (graph (vRank (succ (succ lam1))) (app r₀)) α = α) := by
  obtain ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, _, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix, _, _⟩ :=
    extendible_intI3_r0_fixes_ketonenSup he hq cqc hcκ oβ
  have oH : Ord H := cH.ord
  have oKS : Ord (ketonenSup κ) := oH.mem hKSH
  obtain ⟨olam1, hlim1, hγlam1, hlam1KS, hlam1H, hfixlam1⟩ :=
    omegaTower_sup_basic cH er₀ oKS hKSH hKS_fix hγKS hγlt
  let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
  have hκlam1 : κ ∈ lam1 := olam1.mem_trans hγlam1 hκγ
  have hslam1H : succ lam1 ∈ H := cH.limit lam1 hlam1H
  have hsslam1H : succ (succ lam1) ∈ H := cH.limit (succ lam1) hslam1H
  have hfix_s : app r₀ (succ lam1) = succ lam1 := by
    rw [elementary_maps_succ cH er₀ hlam1H, hfixlam1]
  have hfix_ss : app r₀ (succ (succ lam1)) = succ (succ lam1) := by
    rw [elementary_maps_succ cH er₀ hslam1H, hfix_s]
  obtain ⟨er1, happ1, _⟩ := elementary_restrict_fixed_rank cH er₀ (Ord.succ olam1) hslam1H hfix_s
  obtain ⟨er2, happ2, _⟩ := elementary_restrict_fixed_rank cH er₀ (Ord.succ (Ord.succ olam1)) hsslam1H hfix_ss
  have hκ_s : κ ∈ succ lam1 := (Ord.succ olam1).mem_trans (self_mem_succ lam1) hκlam1
  have hγ_s : γ ∈ succ lam1 := (Ord.succ olam1).mem_trans (self_mem_succ lam1) hγlam1
  have hc0_s : c₀ ∈ succ lam1 := (Ord.succ olam1).mem_trans hκ_s hc₀κ
  have hκ_ss : κ ∈ succ (succ lam1) := (Ord.succ (Ord.succ olam1)).mem_trans (self_mem_succ _) hκ_s
  have hγ_ss : γ ∈ succ (succ lam1) := (Ord.succ (Ord.succ olam1)).mem_trans (self_mem_succ _) hγ_s
  have hc0_ss : c₀ ∈ succ (succ lam1) := (Ord.succ (Ord.succ olam1)).mem_trans (self_mem_succ _) hc0_s
  have hlam1_ss : lam1 ∈ succ (succ lam1) := (Ord.succ (Ord.succ olam1)).mem_trans (self_mem_succ _) (self_mem_succ lam1)
  exact ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    olam1, hlim1, hκlam1, hlam1KS, hlam1H, hγlam1, hfixlam1,
    hslam1H, hsslam1H, hfix_s, hfix_ss,
    er1,
    by rw [happ1 κ (ord_mem_vRank (Ord.succ olam1) hκ_s)]; exact hfixκ,
    by rw [happ1 lam1 (ord_mem_vRank (Ord.succ olam1) (self_mem_succ lam1))]; exact hfixlam1,
    ⟨cr₀.1,
      by rw [happ1 c₀ (ord_mem_vRank (Ord.succ olam1) hc0_s)]; exact cr₀.2.1,
      fun x hx => by
        rw [happ1 x (ord_mem_vRank (Ord.succ olam1) ((Ord.succ olam1).mem_trans hc0_s hx))]
        exact cr₀.2.2 x hx⟩,
    by rw [happ1 γ (ord_mem_vRank (Ord.succ olam1) hγ_s)]; exact hγlt,
    fun α hκα hαγ => by
      rw [happ1 α (ord_mem_vRank (Ord.succ olam1) ((Ord.succ olam1).mem_trans hγ_s hαγ))]
      exact hbtw_fix α hκα hαγ,
    er2,
    by rw [happ2 κ (ord_mem_vRank (Ord.succ (Ord.succ olam1)) hκ_ss)]; exact hfixκ,
    by rw [happ2 lam1 (ord_mem_vRank (Ord.succ (Ord.succ olam1)) hlam1_ss)]; exact hfixlam1,
    ⟨cr₀.1,
      by rw [happ2 c₀ (ord_mem_vRank (Ord.succ (Ord.succ olam1)) hc0_ss)]; exact cr₀.2.1,
      fun x hx => by
        rw [happ2 x (ord_mem_vRank (Ord.succ (Ord.succ olam1)) ((Ord.succ (Ord.succ olam1)).mem_trans hc0_ss hx))]
        exact cr₀.2.2 x hx⟩,
    by rw [happ2 γ (ord_mem_vRank (Ord.succ (Ord.succ olam1)) hγ_ss)]; exact hγlt,
    fun α hκα hαγ => by
      rw [happ2 α (ord_mem_vRank (Ord.succ (Ord.succ olam1)) ((Ord.succ (Ord.succ olam1)).mem_trans hγ_ss hαγ))]
      exact hbtw_fix α hκα hαγ⟩

/-! ## Section 4: Theorem 2 — Self-Applied Embedding Tower `e_n := iterApp r₀ n e₀` on `V_{lam1}` -/

/-- **Theorem 2 (`extendible_intI3_forces_self_applied_embedding_tower_on_Vlam1`)**:
Define `e₀ := graph (vRank lam1) (app r₀)` (`e₀ ∈ vRank (succ lam1)` and `e₀ ∈ vRank H`)
and the iterated self-application sequence `e_n := iterApp r₀ n e₀` (`n : Nat`).
In pure `ZF`, for every `n : Nat`:
- (a) `e_n ∈ vRank (succ lam1) ∧ e_n ∈ vRank H ∧ Elementary (vRank lam1) e_n`,
- (b) `app e_n κ = κ`,
- (c) `iterApp r₀ n γ ∈ app e_n (iterApp r₀ n γ)` AND
      `∀ α, κ ∈ α → α ∈ iterApp r₀ n γ → app e_n α = α`
      (so `iterApp r₀ n γ` is the **exact least moved ordinal above `κ`** of `e_n`),
- (d) `∀ n m : Nat, n ≠ m → iterApp r₀ n e₀ ≠ iterApp r₀ m e₀`, with strictly ascending
      upper critical points `iterApp r₀ n γ ∈ iterApp r₀ (n + 1) γ` inside `(κ, lam1)`. -/
theorem extendible_intI3_forces_self_applied_embedding_tower_on_Vlam1 {κ q c β : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (oβ : Ord β) :
    ∃ H r₀ c₀ γ,
      ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
      Elementary (vRank H) r₀ ∧
      app r₀ κ = κ ∧ app r₀ (ketonenSup κ) = ketonenSup κ ∧
      CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
      κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
      let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
      let e₀ := graph (vRank lam1) (app r₀)
      Ord lam1 ∧ IsLimitOrd lam1 ∧ κ ∈ lam1 ∧ lam1 ∈ H ∧ γ ∈ lam1 ∧ app r₀ lam1 = lam1 ∧
      e₀ ∈ vRank (succ lam1) ∧ e₀ ∈ vRank H ∧
      (∀ n : Nat,
        iterApp r₀ n e₀ ∈ vRank (succ lam1) ∧
        iterApp r₀ n e₀ ∈ vRank H ∧
        Elementary (vRank lam1) (iterApp r₀ n e₀) ∧
        app (iterApp r₀ n e₀) κ = κ ∧
        Ord (iterApp r₀ n γ) ∧ κ ∈ iterApp r₀ n γ ∧ iterApp r₀ n γ ∈ lam1 ∧
        iterApp r₀ n γ ∈ iterApp r₀ (n + 1) γ ∧
        iterApp r₀ n γ ∈ app (iterApp r₀ n e₀) (iterApp r₀ n γ) ∧
        (∀ α, κ ∈ α → α ∈ iterApp r₀ n γ → app (iterApp r₀ n e₀) α = α)) ∧
      (∀ n m : Nat, n ≠ m → iterApp r₀ n e₀ ≠ iterApp r₀ m e₀) := by
  obtain ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    olam1, hlim1, hκlam1, _, hlam1H, hγlam1, hfixlam1,
    hslam1H, _, hfix_s, _,
    _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    extendible_intI3_forces_Vlam1_plus_one_and_plus_two_elem he hq cqc hcκ oβ
  let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
  let e₀ := graph (vRank lam1) (app r₀)
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hVlam1M : vRank lam1 ∈ vRank H := vRank_mem_vRank oH hlam1H
  have hVslam1M : vRank (succ lam1) ∈ vRank H := vRank_mem_vRank oH hslam1H
  have hκM : κ ∈ vRank H := hTH _ hVlam1M κ (ord_mem_vRank olam1 hκlam1)
  obtain ⟨er₀_l1, happ0, hfix_Vlam1⟩ := elementary_restrict_fixed_rank cH er₀ olam1 hlam1H hfixlam1
  have hfix_Vslam1 : app r₀ (vRank (succ lam1)) = vRank (succ lam1) :=
    (elementary_restrict_fixed_rank cH er₀ (Ord.succ olam1) hslam1H hfix_s).2.2
  have he₀_sub : e₀ ⊆ vRank lam1 := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := er₀_l1.1.mem.mp hz
    exact op_mem_vRank_limit hlim1 hx (er₀_l1.1.app hx)
  have he₀_vs : e₀ ∈ vRank (succ lam1) := (mem_vRank_succ_iff olam1).mpr he₀_sub
  have he₀_M : e₀ ∈ vRank H := hTH _ hVslam1M e₀ he₀_vs
  have htower : ∀ n : Nat,
      iterApp r₀ n e₀ ∈ vRank (succ lam1) ∧
      iterApp r₀ n e₀ ∈ vRank H ∧
      Elementary (vRank lam1) (iterApp r₀ n e₀) ∧
      app (iterApp r₀ n e₀) κ = κ ∧
      Ord (iterApp r₀ n γ) ∧ κ ∈ iterApp r₀ n γ ∧ iterApp r₀ n γ ∈ lam1 ∧
      iterApp r₀ n γ ∈ iterApp r₀ (n + 1) γ ∧
      iterApp r₀ n γ ∈ app (iterApp r₀ n e₀) (iterApp r₀ n γ) ∧
      (∀ α, κ ∈ α → α ∈ iterApp r₀ n γ → app (iterApp r₀ n e₀) α = α) := by
    intro n
    induction n with
    | zero =>
      refine ⟨he₀_vs, he₀_M, er₀_l1, ?_, olam1.mem hγlam1, hκγ, hγlam1, hγlt, ?_, ?_⟩
      · show app e₀ κ = κ; rw [happ0 κ (ord_mem_vRank olam1 hκlam1)]; exact hfixκ
      · show γ ∈ app e₀ γ; rw [happ0 γ (ord_mem_vRank olam1 hγlam1)]; exact hγlt
      · intro α hκα hαγ
        show app e₀ α = α
        rw [happ0 α (ord_mem_vRank olam1 (olam1.mem_trans hγlam1 hαγ))]
        exact hbtw_fix α hκα hαγ
    | succ n ih =>
      obtain ⟨hen_vs, hen_M, een, hfix_en_κ, _, hκγn, hγn_l1, hγn_lt, hγn_mv, hγn_btw⟩ := ih
      have hγn_M : iterApp r₀ n γ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hlam1H hγn_l1)
      have he_sn_vs : iterApp r₀ (n + 1) e₀ ∈ vRank (succ lam1) := by
        show app r₀ (iterApp r₀ n e₀) ∈ vRank (succ lam1)
        rw [← hfix_Vslam1]
        exact (er₀.toElemEmb.preserves hen_M hVslam1M).mp hen_vs
      have he_sn_M : iterApp r₀ (n + 1) e₀ ∈ vRank H := hTH _ hVslam1M _ he_sn_vs
      have ee_sn : Elementary (vRank lam1) (iterApp r₀ (n + 1) e₀) :=
        elementary_transfer_fixed_model cH er₀ (trans_vRank olam1) hVlam1M hfix_Vlam1 hen_M een
      have hfix_sn_κ : app (iterApp r₀ (n + 1) e₀) κ = κ := by
        show app (app r₀ (iterApp r₀ n e₀)) κ = κ
        have h := elementary_app_comm cH er₀ hen_M hVlam1M hVlam1M een.1 (ord_mem_vRank olam1 hκlam1)
        rw [hfixκ, hfix_en_κ, hfixκ] at h
        exact h
      have hγ_sn_l1 : iterApp r₀ (n + 1) γ ∈ lam1 := by
        change app r₀ (iterApp r₀ n γ) ∈ un (repl (omega V) (app (omegaRec γ (app r₀))))
        rw [← hfixlam1]
        exact (er₀.toElemEmb.preserves hγn_M (ord_mem_vRank oH hlam1H)).mp hγn_l1
      have oγ_sn : Ord (iterApp r₀ (n + 1) γ) := olam1.mem hγ_sn_l1
      have hκγ_sn : κ ∈ iterApp r₀ (n + 1) γ := by
        show κ ∈ app r₀ (iterApp r₀ n γ)
        rw [← hfixκ]
        exact (er₀.toElemEmb.preserves hκM hγn_M).mp hκγn
      have hγ_sn_lt : iterApp r₀ (n + 1) γ ∈ iterApp r₀ (n + 2) γ := by
        show app r₀ (iterApp r₀ n γ) ∈ app r₀ (iterApp r₀ (n + 1) γ)
        exact (er₀.toElemEmb.preserves hγn_M (ord_mem_vRank oH (oH.mem_trans hlam1H hγ_sn_l1))).mp hγn_lt
      have hγ_sn_mv : iterApp r₀ (n + 1) γ ∈ app (iterApp r₀ (n + 1) e₀) (iterApp r₀ (n + 1) γ) := by
        show app r₀ (iterApp r₀ n γ) ∈ app (app r₀ (iterApp r₀ n e₀)) (app r₀ (iterApp r₀ n γ))
        rw [elementary_app_comm cH er₀ hen_M hVlam1M hVlam1M een.1 (ord_mem_vRank olam1 hγn_l1)]
        have hval_M : app (iterApp r₀ n e₀) (iterApp r₀ n γ) ∈ vRank H :=
          hTH _ hVlam1M _ (een.1.app (ord_mem_vRank olam1 hγn_l1))
        exact (er₀.toElemEmb.preserves hγn_M hval_M).mp hγn_mv
      have hγ_sn_btw : ∀ α, κ ∈ α → α ∈ iterApp r₀ (n + 1) γ → app (iterApp r₀ (n + 1) e₀) α = α := by
        let φ : Formula (Fin 3) :=
          .all (.imp (.mem none (some (2 : Fin 3)))
            (.imp (.mem (some (1 : Fin 3)) none)
              (isOpMemFormula none none (some (0 : Fin 3)))))
        have hsrc : φ.sat (vRank H) (fun | ⟨0, _⟩ => iterApp r₀ n e₀ | ⟨1, _⟩ => κ | ⟨2, _⟩ => iterApp r₀ n γ) := by
          intro α hαM
          simp only [Formula.sat_imp]
          intro hαγn hκα
          rw [isOpMemFormula_sat hTH none none (some (0 : Fin 3)) _ hαM hαM hen_M]
          exact een.1.op_mem.mpr ⟨ord_mem_vRank olam1 (olam1.mem_trans hγn_l1 hαγn),
            (hγn_btw α hκα hαγn).symm⟩
        have himg := (er₀.2 φ
          (fun | ⟨0, _⟩ => iterApp r₀ n e₀ | ⟨1, _⟩ => κ | ⟨2, _⟩ => iterApp r₀ n γ)
          (fun | ⟨0, _⟩ => hen_M | ⟨1, _⟩ => hκM | ⟨2, _⟩ => hγn_M)).mp hsrc
        intro α hκα hαγsn
        have hα_l1 : α ∈ lam1 := olam1.mem_trans hγ_sn_l1 hαγsn
        have hαM : α ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hlam1H hα_l1)
        have h1 := himg α hαM
        simp only [Formula.sat_imp, Formula.sat, extendEnv] at h1
        have h2 := h1 hαγsn (by simpa [hfixκ] using hκα)
        rw [isOpMemFormula_sat hTH none none (some (0 : Fin 3)) _ hαM hαM he_sn_M] at h2
        exact (ee_sn.1.op_mem.mp h2).2.symm
      exact ⟨he_sn_vs, he_sn_M, ee_sn, hfix_sn_κ, oγ_sn, hκγ_sn, hγ_sn_l1, hγ_sn_lt, hγ_sn_mv, hγ_sn_btw⟩
  have hmono : ∀ n k : Nat, iterApp r₀ n γ ∈ iterApp r₀ (n + k + 1) γ := by
    intro n k
    induction k with
    | zero => exact (htower n).2.2.2.2.2.2.2.1
    | succ k ih =>
      exact (htower (n + k + 2)).2.2.2.2.1.1 _ (htower (n + k + 1)).2.2.2.2.2.2.2.1 _ ih
  have hne : ∀ n m : Nat, n ≠ m → iterApp r₀ n e₀ ≠ iterApp r₀ m e₀ := by
    intro n m hnm heq
    rcases Nat.lt_or_gt_of_ne hnm with hlt | hgt
    · have hγ_nm : iterApp r₀ n γ ∈ iterApp r₀ m γ := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
        rw [hk]; exact hmono n k
      have hfix := (htower m).2.2.2.2.2.2.2.2.2 (iterApp r₀ n γ) (htower n).2.2.2.2.2.1 hγ_nm
      have hmv := (htower n).2.2.2.2.2.2.2.2.1
      rw [← heq] at hfix
      rw [hfix] at hmv
      exact mem_not_self _ hmv
    · have hγ_mn : iterApp r₀ m γ ∈ iterApp r₀ n γ := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
        rw [hk]; exact hmono m k
      have hfix := (htower n).2.2.2.2.2.2.2.2.2 (iterApp r₀ m γ) (htower m).2.2.2.2.2.1 hγ_mn
      have hmv := (htower m).2.2.2.2.2.2.2.2.1
      rw [heq] at hfix
      rw [hfix] at hmv
      exact mem_not_self _ hmv
  exact ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt,
    olam1, hlim1, hκlam1, hlam1H, hγlam1, hfixlam1,
    he₀_vs, he₀_M, htower, hne⟩

/-! ## Section 5: Theorem 3 — Pure-`ZF` Local Contradictions (`⊢ False`) -/

/-- **Theorem 3(a) (`no_extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_upper_tower`, `⊢ False`)**:
No `r₀`-fixed function `f ∈ vRank H` mapping `ω` into `[γ, lam1)` can exist (`⊢ False`). -/
theorem no_extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_upper_tower {H r₀ γ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ)
    (hfM : f ∈ vRank H) (hfixf : app r₀ f = f)
    (hfun : IsFun f (omega V) (un (repl (omega V) (app (omegaRec γ (app r₀))))))
    (hge : ∀ n, n ∈ omega V → γ ⊆ app f n) :
    False := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem empty_mem_omega)
  have hfix0 : app r₀ ∅ = ∅ := elementary_fixes_empty cH er₀
  have hop_in : op ∅ (app f ∅) ∈ f := hfun.op_mem.mpr ⟨empty_mem_omega, rfl⟩
  have hvalM : app f ∅ ∈ vRank H :=
    hTH _ (hTH _ (hTH _ hfM _ hop_in) _ (mem_up.mpr (Or.inr rfl))) _ (mem_up.mpr (Or.inr rfl))
  have hop_img : op (app r₀ ∅) (app r₀ (app f ∅)) ∈ app r₀ f :=
    (elementary_op_mem cH er₀ h0M hvalM hfM).mp hop_in
  rw [hfix0, hfixf] at hop_img
  have hfix_val : app r₀ (app f ∅) = app f ∅ := (hfun.op_mem.mp hop_img).2
  exact no_r0_fixed_ord_in_upper_tower_interval cH er₀ hγH hγ_lt
    (hge ∅ empty_mem_omega) (hfun.app empty_mem_omega) hfix_val

/-- **Theorem 3(a) Corollary (`r0_does_not_fix_upper_omegaRec`)**:
`app r₀ (omegaRec γ (app r₀)) ≠ omegaRec γ (app r₀)`. -/
theorem r0_does_not_fix_upper_omegaRec {H r₀ γ : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ)
    (hfM : omegaRec γ (app r₀) ∈ vRank H)
    (hfun : IsFun (omegaRec γ (app r₀)) (omega V) (un (repl (omega V) (app (omegaRec γ (app r₀))))))
    (hge : ∀ n, n ∈ omega V → γ ⊆ app (omegaRec γ (app r₀)) n) :
    app r₀ (omegaRec γ (app r₀)) ≠ omegaRec γ (app r₀) := fun hfix =>
  no_extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_upper_tower
    cH er₀ hγH hγ_lt hfM hfix hfun hge

/-- **Theorem 3(b) (`no_extendible_intI3_with_r0_fixed_elem_on_Vlam1_with_upper_crit_in_interval`, `⊢ False`)**:
No `r₀`-fixed elementary self-embedding `e ∈ vRank (succ lam1)` of `vRank lam1` can have its
least moved ordinal `δ` above `κ` inside `[γ, lam1)` (`⊢ False`). -/
theorem no_extendible_intI3_with_r0_fixed_elem_on_Vlam1_with_upper_crit_in_interval
    {H r₀ κ γ lam1 e δ : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (olam1 : Ord lam1) (hlam1H : lam1 ∈ H) (hfixlam1 : app r₀ lam1 = lam1)
    (hκlam1 : κ ∈ lam1) (hfixκ : app r₀ κ = κ)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ)
    (hlam1_eq : lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))))
    (he_vs : e ∈ vRank (succ lam1)) (he_fix : app r₀ e = e)
    (ee : Elementary (vRank lam1) e)
    (hγδ : γ ⊆ δ) (hδlam1 : δ ∈ lam1) (hκδ : κ ∈ δ)
    (hδ_mv : δ ∈ app e δ)
    (hδ_min : ∀ α, κ ∈ α → α ∈ δ → app e α = α) :
    False := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hslam1H : succ lam1 ∈ H := cH.limit lam1 hlam1H
  have hVslam1M : vRank (succ lam1) ∈ vRank H := vRank_mem_vRank oH hslam1H
  have heM : e ∈ vRank H := hTH _ hVslam1M e he_vs
  have hκM : κ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hlam1H hκlam1)
  have hlam1M : lam1 ∈ vRank H := ord_mem_vRank oH hlam1H
  have hδM : δ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hlam1H hδlam1)
  let φ : Formula (Fin 4) :=
    .and (.mem (3 : Fin 4) (2 : Fin 4))
    (.and (.mem (1 : Fin 4) (3 : Fin 4))
    (.and (.neg (isOpMemFormula (3 : Fin 4) (3 : Fin 4) (0 : Fin 4)))
          (.all (.imp (.mem none (some (3 : Fin 4)))
            (.imp (.mem (some (1 : Fin 4)) none)
              (isOpMemFormula none none (some (0 : Fin 4))))))))
  have hsrc : φ.sat (vRank H)
      (fun | ⟨0, _⟩ => e | ⟨1, _⟩ => κ | ⟨2, _⟩ => lam1 | ⟨3, _⟩ => δ) := by
    refine ⟨hδlam1, hκδ, ?_, fun α hαM => ?_⟩
    · intro hmem
      rw [isOpMemFormula_sat hTH (3 : Fin 4) (3 : Fin 4) (0 : Fin 4) _ hδM hδM heM] at hmem
      have hfixδ : app e δ = δ := (ee.1.op_mem.mp hmem).2.symm
      rw [hfixδ] at hδ_mv
      exact mem_not_self δ hδ_mv
    · simp only [Formula.sat_imp]
      intro hαδ hκα
      rw [isOpMemFormula_sat hTH none none (some (0 : Fin 4)) _ hαM hαM heM]
      exact ee.1.op_mem.mpr ⟨ord_mem_vRank olam1 (olam1.mem_trans hδlam1 hαδ),
        (hδ_min α hκα hαδ).symm⟩
  have himg := (er₀.2 φ
    (fun | ⟨0, _⟩ => e | ⟨1, _⟩ => κ | ⟨2, _⟩ => lam1 | ⟨3, _⟩ => δ)
    (fun | ⟨0, _⟩ => heM | ⟨1, _⟩ => hκM | ⟨2, _⟩ => hlam1M | ⟨3, _⟩ => hδM)).mp hsrc
  have hδ'_l1 : app r₀ δ ∈ lam1 := by
    simpa [Formula.sat, hfixlam1] using himg.1
  have hκ_δ' : κ ∈ app r₀ δ := by
    simpa [Formula.sat, hfixκ] using himg.2.1
  have hδ'_not_fix : app e (app r₀ δ) ≠ app r₀ δ := by
    intro hfix
    apply himg.2.2.1
    rw [isOpMemFormula_sat hTH (3 : Fin 4) (3 : Fin 4) (0 : Fin 4) _ (er₀.1.app hδM) (er₀.1.app hδM) (er₀.1.app heM), he_fix]
    exact ee.1.op_mem.mpr ⟨ord_mem_vRank olam1 hδ'_l1, hfix.symm⟩
  have hδ'_min : ∀ α, κ ∈ α → α ∈ app r₀ δ → app e α = α := by
    intro α hκα hαδ'
    have hα_l1 : α ∈ lam1 := olam1.mem_trans hδ'_l1 hαδ'
    have hαM : α ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hlam1H hα_l1)
    have h1 := himg.2.2.2 α hαM
    simp only [Formula.sat_imp] at h1
    have h2 := h1 hαδ' (by simpa [Formula.sat, extendEnv, hfixκ] using hκα)
    rw [isOpMemFormula_sat hTH none none (some (0 : Fin 4)) _ hαM hαM (er₀.1.app heM)] at h2
    dsimp only [extendEnv] at h2
    rw [he_fix] at h2
    exact (ee.1.op_mem.mp h2).2.symm
  have hfixδ : app r₀ δ = δ := by
    rcases (olam1.mem hδlam1).trichotomy (olam1.mem hδ'_l1) with hlt | heq | hgt
    · have hfix := hδ'_min δ hκδ hlt
      rw [hfix] at hδ_mv
      exact (mem_not_self δ hδ_mv).elim
    · exact heq.symm
    · exact (hδ'_not_fix (hδ_min (app r₀ δ) hκ_δ' hgt)).elim
  exact no_r0_fixed_ord_in_upper_tower_interval cH er₀ hγH hγ_lt hγδ (hlam1_eq ▸ hδlam1) hfixδ

/-- **Theorem 3(b) Corollary (`r0_does_not_fix_e0`)**:
`app r₀ (graph (vRank lam1) (app r₀)) ≠ graph (vRank lam1) (app r₀)`. -/
theorem r0_does_not_fix_e0 {H r₀ κ γ lam1 : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (olam1 : Ord lam1) (hlam1H : lam1 ∈ H) (hfixlam1 : app r₀ lam1 = lam1)
    (hκlam1 : κ ∈ lam1) (hfixκ : app r₀ κ = κ)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ) (hκγ : κ ∈ γ) (hγlam1 : γ ∈ lam1)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hlim1 : IsLimitOrd lam1)
    (hlam1_eq : lam1 = un (repl (omega V) (app (omegaRec γ (app r₀))))) :
    let e₀ := graph (vRank lam1) (app r₀)
    app r₀ e₀ ≠ e₀ := by
  intro e₀ he_fix
  obtain ⟨er₀_l1, happ0, _⟩ := elementary_restrict_fixed_rank cH er₀ olam1 hlam1H hfixlam1
  have he₀_vs : e₀ ∈ vRank (succ lam1) := (mem_vRank_succ_iff olam1).mpr fun z hz => by
    obtain ⟨x, hx, rfl⟩ := er₀_l1.1.mem.mp hz
    exact op_mem_vRank_limit hlim1 hx (er₀_l1.1.app hx)
  exact no_extendible_intI3_with_r0_fixed_elem_on_Vlam1_with_upper_crit_in_interval
    cH er₀ olam1 hlam1H hfixlam1 hκlam1 hfixκ hγH hγ_lt hlam1_eq he₀_vs he_fix er₀_l1
    (fun _ hx => hx) hγlam1 hκγ
    (by rw [happ0 γ (ord_mem_vRank olam1 hγlam1)]; exact hγ_lt)
    (fun α hκα hαγ => by
      rw [happ0 α (ord_mem_vRank olam1 (olam1.mem_trans hγlam1 hαγ))]
      exact hbtw_fix α hκα hαγ)

/-! ## Section 6: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.extendible_intI3_forces_Vlam1_plus_one_and_plus_two_elem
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
        succ lam1 ∈ H ∧ succ (succ lam1) ∈ H ∧
        app r₀ (succ lam1) = succ lam1 ∧ app r₀ (succ (succ lam1)) = succ (succ lam1) ∧
        Elementary (vRank (succ lam1)) (graph (vRank (succ lam1)) (app r₀)) ∧
        app (graph (vRank (succ lam1)) (app r₀)) κ = κ ∧
        app (graph (vRank (succ lam1)) (app r₀)) lam1 = lam1 ∧
        CriticalAt (graph (vRank (succ lam1)) (app r₀)) c₀ ∧
        γ ∈ app (graph (vRank (succ lam1)) (app r₀)) γ ∧
        (∀ α, κ ∈ α → α ∈ γ → app (graph (vRank (succ lam1)) (app r₀)) α = α) ∧
        Elementary (vRank (succ (succ lam1))) (graph (vRank (succ (succ lam1))) (app r₀)) ∧
        app (graph (vRank (succ (succ lam1))) (app r₀)) κ = κ ∧
        app (graph (vRank (succ (succ lam1))) (app r₀)) lam1 = lam1 ∧
        CriticalAt (graph (vRank (succ (succ lam1))) (app r₀)) c₀ ∧
        γ ∈ app (graph (vRank (succ (succ lam1))) (app r₀)) γ ∧
        (∀ α, κ ∈ α → α ∈ γ → app (graph (vRank (succ (succ lam1))) (app r₀)) α = α) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_forces_Vlam1_plus_one_and_plus_two_elem he hq cqc hcκ oβ

theorem ModelsZFAxioms.extendible_intI3_forces_self_applied_embedding_tower_on_Vlam1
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
        let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
        let e₀ := graph (vRank lam1) (app r₀)
        Ord lam1 ∧ IsLimitOrd lam1 ∧ κ ∈ lam1 ∧ lam1 ∈ H ∧ γ ∈ lam1 ∧ app r₀ lam1 = lam1 ∧
        e₀ ∈ vRank (succ lam1) ∧ e₀ ∈ vRank H ∧
        (∀ n : Nat,
          iterApp r₀ n e₀ ∈ vRank (succ lam1) ∧
          iterApp r₀ n e₀ ∈ vRank H ∧
          Elementary (vRank lam1) (iterApp r₀ n e₀) ∧
          app (iterApp r₀ n e₀) κ = κ ∧
          Ord (iterApp r₀ n γ) ∧ κ ∈ iterApp r₀ n γ ∧ iterApp r₀ n γ ∈ lam1 ∧
          iterApp r₀ n γ ∈ iterApp r₀ (n + 1) γ ∧
          iterApp r₀ n γ ∈ app (iterApp r₀ n e₀) (iterApp r₀ n γ) ∧
          (∀ α, κ ∈ α → α ∈ iterApp r₀ n γ → app (iterApp r₀ n e₀) α = α)) ∧
        (∀ n m : Nat, n ≠ m → iterApp r₀ n e₀ ≠ iterApp r₀ m e₀) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_forces_self_applied_embedding_tower_on_Vlam1 he hq cqc hcκ oβ

theorem ModelsZFAxioms.no_extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_upper_tower
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ γ f : V, ClosedRank H → Elementary (vRank H) r₀ →
      γ ∈ H → γ ∈ app r₀ γ →
      f ∈ vRank H → app r₀ f = f →
      IsFun f (omega V) (un (repl (omega V) (app (omegaRec γ (app r₀))))) →
      (∀ n, n ∈ omega V → γ ⊆ app f n) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ cH er₀ hγH hγ_lt hfM hfixf hfun hge =>
    Bk.no_extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_upper_tower
      cH er₀ hγH hγ_lt hfM hfixf hfun hge

theorem ModelsZFAxioms.no_extendible_intI3_with_r0_fixed_elem_on_Vlam1_with_upper_crit_in_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ lam1 e δ : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord lam1 → lam1 ∈ H → app r₀ lam1 = lam1 →
      κ ∈ lam1 → app r₀ κ = κ →
      γ ∈ H → γ ∈ app r₀ γ →
      lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))) →
      e ∈ vRank (succ lam1) → app r₀ e = e →
      Elementary (vRank lam1) e →
      γ ⊆ δ → δ ∈ lam1 → κ ∈ δ → δ ∈ app e δ →
      (∀ α, κ ∈ α → α ∈ δ → app e α = α) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ cH er₀ olam1 hlam1H hfixlam1 hκlam1 hfixκ hγH hγ_lt hlam1_eq
      he_vs he_fix ee hγδ hδlam1 hκδ hδ_mv hδ_min =>
    Bk.no_extendible_intI3_with_r0_fixed_elem_on_Vlam1_with_upper_crit_in_interval
      cH er₀ olam1 hlam1H hfixlam1 hκlam1 hfixκ hγH hγ_lt hlam1_eq
      he_vs he_fix ee hγδ hδlam1 hκδ hδ_mv hδ_min

theorem ModelsZFAxioms.r0_does_not_fix_e0
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ lam1 : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord lam1 → lam1 ∈ H → app r₀ lam1 = lam1 →
      κ ∈ lam1 → app r₀ κ = κ →
      γ ∈ H → γ ∈ app r₀ γ → κ ∈ γ → γ ∈ lam1 →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      IsLimitOrd lam1 →
      lam1 = un (repl (omega V) (app (omegaRec γ (app r₀)))) →
      app r₀ (graph (vRank lam1) (app r₀)) ≠ graph (vRank lam1) (app r₀) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ cH er₀ olam1 hlam1H hfixlam1 hκlam1 hfixκ hγH hγ_lt hκγ hγlam1 hbtw_fix hlim1 hlam1_eq =>
    Bk.r0_does_not_fix_e0 cH er₀ olam1 hlam1H hfixlam1 hκlam1 hfixκ hγH hγ_lt hκγ hγlam1 hbtw_fix hlim1 hlam1_eq

end ExtendibleIntI3VLambdaPlusTwoAndSelfAppCliff
end
end Bk
