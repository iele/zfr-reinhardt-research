import ExtendibleIntI3TransfinitePowTailBarrierCliff

/-!
# Wave 88 Gen-198 (Track XXVI, LW-602):
# Pure-`ZF` Cofinal Reflection of `IntI3` and Double-Critical-Point `V_μ ≺ V_μ`
# Self-Embeddings Below `κ` via `ChoicelessExtendible κ`

Over `Bk.ModelsZFAxioms` (ZERO `AC`, ZERO `DC`, ZERO `WO`, ZERO toy wrappers), this module proves:
1. **`extendible_intI3_reflects_intI3_cofinally_below_kappa`**:
   Under `ChoicelessExtendible κ` + `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
   for every ordinal `α ∈ κ` there exists a `ClosedRank` ordinal `ξ ∈ κ` with `α ∈ ξ`
   admitting a nontrivial internal elementary self-embedding `q₀ : IsIntElem (vRank ξ) q₀`
   (and hence `Elementary (vRank ξ) q₀`) with `CriticalAt q₀ c₁`, `c₁ ∈ ξ`.
   Thus `κ` is a **limit of `IntI3` cardinals** in pure `ZF`.
2. **`extendible_intI3_reflects_double_crit_rank_emb_cofinally_below_kappa`**:
   Under `ChoicelessExtendible κ` + `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
   for every ordinal `α ∈ κ` there exist `ClosedRank` ordinals `ξ ∈ κ` (`α ∈ ξ`) and `μ` (`ξ ∈ μ`),
   an elementary self-embedding `e : Elementary (vRank μ) e`, and ordinals `c₀ ∈ ξ`, `γ ∈ (ξ, μ)`
   such that `app e ξ = ξ`, `CriticalAt e c₀`, `γ ∈ app e γ`, and
   `∀ τ, ξ ∈ τ → τ ∈ γ → app e τ = τ`.
3. **`no_least_intI3_is_extendible` & `no_least_double_crit_rank_emb_base_is_extendible_intI3`**:
   Direct pure-`ZF` refutations (`⊢ False`) ruling out `κ` being least for either property.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section ExtendibleIntI3CofinalBelowKappaReflectionCliff

variable {V : Type} [ZF V]

/-! ## Section 1: `UP IsVModel` Definability & Absoluteness Helpers -/

private theorem isVM_tr88 : ∀ M : V, IsVModel M → TransSet M := fun _ h => IsVModel.trans h

private theorem UP_emb1_88 {p : V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more (fun M i => p M i.2))
    {M N j x : V} (hM : IsVModel M) (hN : IsVModel N) (ej : ElemEmb M N j)
    (hx : x ∈ M) :
    p M x ↔ p N (app j x) :=
  UP.emb1 dp hM hN ej hx

private theorem UP_emb2_88 {p : V → V → V → Prop}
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
  have h1 := hφ M hM (((), x), y) (((InM.nil M ()).more hx).more hy)
  have h2 := hφ N hN (((), app j x), app j y)
    (((InM.nil N ()).more (ej.1.app hx)).more (ej.1.app hy))
  have hvM : ∀ k, v (((), x), y) k ∈ M := fun k => match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy
  have h3 := ej.2 φ (v (((), x), y)) hvM
  have hfun : (fun k => app j (v (((), x), y) k)) = v (((), app j x), app j y) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

private theorem isFun_to_isFunM {M g A B : V} (hg : IsFun g A B) :
    IsFunM M g A B :=
  ⟨fun z hz => by
    obtain ⟨a, ha, rfl⟩ := hg.mem.mp hz
    exact ⟨a, ha, app g a, hg.app ha, rfl⟩,
   fun a ha => ⟨app g a, hg.app ha, hg.op_mem.mpr ⟨ha, rfl⟩,
    fun b' _ hb' => (hg.op_mem.mp hb').2⟩⟩

private theorem isFunM_to_isFun {M g A B : V} (hg : IsFunM M g A B) :
    IsFun g A B :=
  isFunM_iff_isFun.mp hg

private def isClosedRankM (M ξ : V) : Prop :=
  IsOrdM M ξ ∧
  (∃ om, om ∈ M ∧ om = omega V ∧ om ∈ ξ) ∧
  (∀ α, α ∈ ξ → ∃ s, s ∈ ξ ∧ s = succ α) ∧
  (∃ Vξ, Vξ ∈ M ∧ IsVRankM M ξ Vξ ∧
    ∀ x, x ∈ Vξ → ∀ s, s ∈ M → s ⊆ x → ∀ g, g ∈ M →
      ¬ (IsFunM M g s ξ ∧ ∀ y, y ∈ ξ → ∃ z, z ∈ s ∧ op z y ∈ g))

private theorem UP.isClosedRankM {Γ : Ctx V} {ξ : V → Γ.I → V}
    (dξ : UT IsVModel Γ ξ) :
    UP IsVModel Γ (fun M i => isClosedRankM M (ξ M i)) := by
  refine .and (UP.isOrdM dξ) ?_
  refine .and (.ex (.and (UP.isOmega isVM_tr88 .last) (.mem .last dξ.old))) ?_
  refine .and (UP.ball isVM_tr88 dξ
    (UP.bex isVM_tr88 dξ.old (UP.isSucc isVM_tr88 UT.last.old .last))) ?_
  exact .ex (.and (UP.isVRankM dξ.old .last)
    (UP.ball isVM_tr88 .last
      (.all (.imp (UT.sub isVM_tr88 .last UT.last.old)
        (.all (.neg (.and (UP.isFunM .last UT.last.old dξ.old.old.old.old)
          (UP.ball isVM_tr88 dξ.old.old.old.old
            (UP.bex isVM_tr88 UT.last.old.old
              (UP.opMem isVM_tr88 .last UT.last.old UT.last.old.old))))))))))

private theorem isClosedRankM_iff {α ξ : V} (cα : ClosedRank α) (hξα : ξ ∈ α) :
    isClosedRankM (vRank α) ξ ↔ ClosedRank ξ := by
  have oα : Ord α := cα.ord
  have hMtr : TransSet (vRank α) := trans_vRank oα
  have hM : IsVModel (vRank α) := Or.inl ⟨α, cα, rfl⟩
  have hξM : ξ ∈ vRank α := ord_mem_vRank oα hξα
  have hcl := vRank_limit_closed oα cα.omega_mem cα.limit
  constructor
  · rintro ⟨hoM, ⟨om, _, rfl, homξ⟩, hlim, ⟨Vξ, hVξM, hVξ, hnosurj⟩⟩
    have oξ : Ord ξ := (isOrdM_iff hMtr hξM).mp hoM
    have hVξ_eq : Vξ = vRank ξ := (isVRankM_iff hM oξ hξM hVξM).mp hVξ
    subst hVξ_eq
    refine ⟨oξ, homξ, fun β hβ => by obtain ⟨s, hs, rfl⟩ := hlim β hβ; exact hs, ?_⟩
    intro x hx s hs g honto
    have hxM : x ∈ vRank α := hMtr _ hVξM x hx
    have hsM : s ∈ vRank α := hcl.2.2.2.2 hxM hs
    have hg_fun : IsFun g s ξ := honto.1
    have hgM : g ∈ vRank α :=
      hMtr _ (vRank_limit_funcs oα cα.omega_mem cα.limit hsM hξM) g (mem_funcs.mpr hg_fun)
    have hsurj : ∀ y, y ∈ ξ → ∃ z, z ∈ s ∧ op z y ∈ g := fun y hy => by
      obtain ⟨z, hz, rfl⟩ := honto.2 y hy
      exact ⟨z, hz, hg_fun.op_mem.mpr ⟨hz, rfl⟩⟩
    exact hnosurj x hx s hsM hs g hgM ⟨isFun_to_isFunM hg_fun, hsurj⟩
  · intro cξ
    have hVξM : vRank ξ ∈ vRank α := vRank_mem_vRank oα hξα
    refine ⟨(isOrdM_iff hMtr hξM).mpr cξ.ord,
      ⟨omega V, ord_mem_vRank oα cα.omega_mem, rfl, cξ.omega_mem⟩,
      fun β hβ => ⟨succ β, cξ.limit β hβ, rfl⟩,
      ⟨vRank ξ, hVξM, (isVRankM_iff hM cξ.ord hξM hVξM).mpr rfl, ?_⟩⟩
    rintro x hx s _ hs g _ ⟨hfm, hsurj⟩
    have hg_fun : IsFun g s ξ := isFunM_to_isFun hfm
    have honto : Onto g s ξ := ⟨hg_fun, fun y hy => by
      obtain ⟨z, hz, hzy⟩ := hsurj y hy
      exact ⟨z, hz, (hg_fun.op_mem.mp hzy).2.symm⟩⟩
    exact cξ.no_surj_vRank x hx s hs g honto

private def isOmegaRegM (M ξ : V) : Prop :=
  ∃ om, om ∈ M ∧ om = omega V ∧
  ∀ g, g ∈ M → IsFunM M g om ξ →
    ∃ s, s ∈ ξ ∧ IsOrdM M s ∧
      (∀ z, z ∈ s → ∃ n, n ∈ om ∧ ∃ y, y ∈ ξ ∧ op n y ∈ g ∧ z ∈ y) ∧
      (∀ n, n ∈ om → ∀ y, y ∈ ξ → op n y ∈ g → y ⊆ s)

private theorem UP.isOmegaRegM {Γ : Ctx V} {ξ : V → Γ.I → V}
    (dξ : UT IsVModel Γ ξ) :
    UP IsVModel Γ (fun M i => isOmegaRegM M (ξ M i)) := by
  refine .ex (.and (UP.isOmega isVM_tr88 .last) ?_)
  refine .all (.imp (UP.isFunM .last UT.last.old dξ.old.old) ?_)
  refine UP.bex isVM_tr88 dξ.old.old (.and (UP.isOrdM .last) (.and ?_ ?_))
  · exact UP.ball isVM_tr88 .last
      (UP.bex isVM_tr88 UT.last.old.old.old
        (UP.bex isVM_tr88 dξ.old.old.old.old.old
          (.and (UP.opMem isVM_tr88 UT.last.old .last UT.last.old.old.old.old)
            (.mem UT.last.old.old .last))))
  · exact UP.ball isVM_tr88 UT.last.old.old
      (UP.ball isVM_tr88 dξ.old.old.old.old
        (.imp (UP.opMem isVM_tr88 UT.last.old .last UT.last.old.old.old)
          (UT.sub isVM_tr88 .last UT.last.old.old)))

private theorem isOmegaRegM_iff {α ξ : V} (cα : ClosedRank α) (hξα : ξ ∈ α) :
    isOmegaRegM (vRank α) ξ ↔
      ∀ g, IsFun g (omega V) ξ →
        Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ ξ := by
  have oα : Ord α := cα.ord
  have hMtr : TransSet (vRank α) := trans_vRank oα
  have hξM : ξ ∈ vRank α := ord_mem_vRank oα hξα
  have hωM : omega V ∈ vRank α := ord_mem_vRank oα cα.omega_mem
  constructor
  · rintro ⟨om, _, rfl, hreg⟩ g hg
    have hgM : g ∈ vRank α :=
      hMtr _ (vRank_limit_funcs oα cα.omega_mem cα.limit hωM hξM) g (mem_funcs.mpr hg)
    obtain ⟨s, hsξ, hsO, hfwd, hbwd⟩ := hreg g hgM (isFun_to_isFunM hg)
    have hs_eq_un : s = un (repl (omega V) (app g)) := by
      apply ext; intro z
      rw [mem_un]
      constructor
      · intro hz
        obtain ⟨n, hn, y, _, hny, hzy⟩ := hfwd z hz
        exact ⟨y, (mem_repl (by definable)).mpr ⟨n, hn, (hg.op_mem.mp hny).2⟩, hzy⟩
      · rintro ⟨y, hy, hzy⟩
        obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
        exact hbwd n hn (app g n) (hg.app hn) (hg.op_mem.mpr ⟨hn, rfl⟩) z hzy
    rw [← hs_eq_un]
    exact ⟨(isOrdM_iff hMtr (hMtr _ hξM s hsξ)).mp hsO, hsξ⟩
  · intro hreg
    refine ⟨omega V, hωM, rfl, fun g _ hfm => ?_⟩
    have hg : IsFun g (omega V) ξ := isFunM_to_isFun hfm
    obtain ⟨os, hsξ⟩ := hreg g hg
    refine ⟨un (repl (omega V) (app g)), hsξ,
      (isOrdM_iff hMtr (hMtr _ hξM _ hsξ)).mpr os, ?_, ?_⟩
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
      exact ⟨n, hn, app g n, hg.app hn, hg.op_mem.mpr ⟨hn, rfl⟩, hzy⟩
    · intro n hn y _ hny z hzy
      exact mem_un.mpr ⟨y, (mem_repl (by definable)).mpr ⟨n, hn, (hg.op_mem.mp hny).2⟩, hzy⟩

private def isCritAtM (M j c : V) : Prop :=
  IsOrdM M c ∧
  (∃ y, y ∈ M ∧ op c y ∈ j ∧ y ≠ c) ∧
  (∀ x, x ∈ c → op x x ∈ j)

private theorem UP.isCritAtM {Γ : Ctx V} {j c : V → Γ.I → V}
    (dj : UT IsVModel Γ j) (dc : UT IsVModel Γ c) :
    UP IsVModel Γ (fun M i => isCritAtM M (j M i) (c M i)) :=
  .and (UP.isOrdM dc)
    (.and (.ex (.and (UP.opMem isVM_tr88 dc.old .last dj.old) (.neg (.eq .last dc.old))))
      (UP.ball isVM_tr88 dc (UP.opMem isVM_tr88 .last .last dj.old)))

/-! ## Section 2: Theorem 1 — `κ` is a Limit of `IntI3` Cardinals in Pure `ZF` -/

private def hasIntI3WitnessM (M ξ : V) : Prop :=
  isClosedRankM M ξ ∧
  ∃ Vξ, Vξ ∈ M ∧ IsVRankM M ξ Vξ ∧
  ∃ q₀, q₀ ∈ M ∧ IsIntElemRelM M Vξ q₀ ∧
  ∃ c₁, c₁ ∈ ξ ∧ isCritAtM M q₀ c₁

private theorem UP.hasIntI3WitnessM {Γ : Ctx V} {ξ : V → Γ.I → V}
    (dξ : UT IsVModel Γ ξ) :
    UP IsVModel Γ (fun M i => hasIntI3WitnessM M (ξ M i)) :=
  .and (UP.isClosedRankM dξ)
    (.ex (.and (UP.isVRankM dξ.old .last)
      (.ex (.and (UP.isIntElemRelM UT.last.old .last)
        (UP.bex isVM_tr88 dξ.old.old (UP.isCritAtM UT.last.old .last))))))

private theorem hasIntI3WitnessM_iff {α ξ : V} (cα : ClosedRank α) (hξα : ξ ∈ α) :
    hasIntI3WitnessM (vRank α) ξ ↔
      ClosedRank ξ ∧ ∃ q₀ c₁, IsIntElem (vRank ξ) q₀ ∧ CriticalAt q₀ c₁ ∧ c₁ ∈ ξ := by
  have oα : Ord α := cα.ord
  have hMtr : TransSet (vRank α) := trans_vRank oα
  have hM : IsVModel (vRank α) := Or.inl ⟨α, cα, rfl⟩
  have hξM : ξ ∈ vRank α := ord_mem_vRank oα hξα
  have hVξM : vRank ξ ∈ vRank α := vRank_mem_vRank oα hξα
  constructor
  · rintro ⟨hcM, Vξ, hVξM', hVξ, q₀, _, hq₀M, c₁, hc₁ξ, hcritM⟩
    have cξ : ClosedRank ξ := (isClosedRankM_iff cα hξα).mp hcM
    have hVξ_eq : Vξ = vRank ξ := (isVRankM_iff hM cξ.ord hξM hVξM').mp hVξ
    subst hVξ_eq
    have hq₀ : IsIntElem (vRank ξ) q₀ := (isIntElemRelM_iff cξ cα hξα).mp hq₀M
    have hcrit : CriticalAt q₀ c₁ := by
      have hc₁M : c₁ ∈ vRank α := ord_mem_vRank oα (oα.mem_trans hξα hc₁ξ)
      rcases hcritM with ⟨hoM, ⟨y, _, hcy, hne⟩, hfix⟩
      exact ⟨(isOrdM_iff hMtr hc₁M).mp hoM,
        (hq₀.1.op_mem.mp hcy).2 ▸ hne,
        fun x hx => (hq₀.1.op_mem.mp (hfix x hx)).2.symm⟩
    exact ⟨cξ, q₀, c₁, hq₀, hcrit, hc₁ξ⟩
  · rintro ⟨cξ, q₀, c₁, hq₀, hcrit, hc₁ξ⟩
    have hq₀M : q₀ ∈ vRank α :=
      vRank_mono_mem oα (cα.limit ξ hξα) q₀ ((mem_vRank_succ_iff cξ.ord).mpr fun z hz => by
        obtain ⟨u, hu, rfl⟩ := hq₀.1.mem.mp hz
        exact vRank_limit_op cξ.ord cξ.omega_mem cξ.limit hu (hq₀.1.app hu))
    have hc₁V : c₁ ∈ vRank ξ := ord_mem_vRank cξ.ord hc₁ξ
    have hc₁M : c₁ ∈ vRank α := ord_mem_vRank oα (oα.mem_trans hξα hc₁ξ)
    refine ⟨(isClosedRankM_iff cα hξα).mpr cξ,
      vRank ξ, hVξM, (isVRankM_iff hM cξ.ord hξM hVξM).mpr rfl,
      q₀, hq₀M, (isIntElemRelM_iff cξ cα hξα).mpr hq₀,
      c₁, hc₁ξ, ?_⟩
    refine ⟨(isOrdM_iff hMtr hc₁M).mpr hcrit.1,
      ⟨app q₀ c₁, hMtr _ hVξM _ (hq₀.1.app hc₁V), hq₀.1.op_mem.mpr ⟨hc₁V, rfl⟩, hcrit.2.1⟩,
      fun x hx => hq₀.1.op_mem.mpr ⟨ord_mem_vRank cξ.ord (cξ.ord.mem_trans hc₁ξ hx),
        (hcrit.2.2 x hx).symm⟩⟩

/-- **Theorem 1 (`extendible_intI3_reflects_intI3_cofinally_below_kappa`)**:
Under `ChoicelessExtendible κ` + `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
for EVERY ordinal `α ∈ κ`, there exist a `ClosedRank` ordinal `ξ ∈ κ` with `α ∈ ξ`,
`q₀ : IsIntElem (vRank ξ) q₀` (hence `Elementary (vRank ξ) q₀`), and `c₁ ∈ ξ` with
`CriticalAt q₀ c₁`. Thus `κ` is a **limit of `IntI3` cardinals** in pure `ZF`. -/
theorem extendible_intI3_reflects_intI3_cofinally_below_kappa {κ q c α : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hακ : α ∈ κ) :
    ∃ ξ q₀ c₁,
      ClosedRank ξ ∧ ξ ∈ κ ∧ α ∈ ξ ∧
      IsIntElem (vRank ξ) q₀ ∧ Elementary (vRank ξ) q₀ ∧
      CriticalAt q₀ c₁ ∧ c₁ ∈ ξ := by
  have cκ : ClosedRank κ := he.closedRank
  obtain ⟨β, cβ, hκβ⟩ := exists_closedRank_above he.1
  obtain ⟨θ, p, cθ, ep, cp, hβpκ⟩ := he.2 β cβ hκβ
  have hMβ : IsVModel (vRank β) := Or.inl ⟨β, cβ, rfl⟩
  have hMθ : IsVModel (vRank θ) := Or.inl ⟨θ, cθ, rfl⟩
  have hκM : κ ∈ vRank β := ord_mem_vRank cβ.ord hκβ
  have hαM : α ∈ vRank β := ord_mem_vRank cβ.ord (cβ.ord.mem_trans hκβ hακ)
  have o_pκ : Ord (app p κ) :=
    (isOrdM_iff (trans_vRank cθ.ord) (ep.1.app hκM)).mp
      ((UP_emb1_88 (UP.isOrdM UT.last) hMβ hMθ ep hκM).mp
        ((isOrdM_iff (trans_vRank cβ.ord) hκM).mpr he.1))
  have hκ_pκ : κ ∈ app p κ := o_pκ.mem_trans hβpκ hκβ
  have hκθ : κ ∈ θ := ord_of_mem_vRank cθ.ord he.1
    (trans_vRank cθ.ord _ (ep.1.app hκM) κ hκ_pκ)
  let P : V → V → V → Prop := fun M b a =>
    ∃ ξ, ξ ∈ b ∧ a ∈ ξ ∧ hasIntI3WitnessM M ξ
  have dP : UP IsVModel (Ctx.nil V).more.more (fun M i => P M i.1.2 i.2) :=
    UP.bex isVM_tr88 UT.last.old (.and (.mem UT.last.old .last) (UP.hasIntI3WitnessM .last))
  have himg : P (vRank θ) (app p κ) (app p α) := by
    refine ⟨κ, hκ_pκ, ?_, ?_⟩
    · rw [cp.2.2 α hακ]; exact hακ
    · exact (hasIntI3WitnessM_iff cθ hκθ).mpr ⟨cκ, q, c, hq, cqc, hcκ⟩
  have hsrc : P (vRank β) κ α := (UP_emb2_88 dP hMβ hMθ ep hκM hαM).mpr himg
  obtain ⟨ξ, hξκ, hαξ, hwit⟩ := hsrc
  have hξβ : ξ ∈ β := cβ.ord.mem_trans hκβ hξκ
  obtain ⟨cξ, q₀, c₁, hq₀, hcrit, hc₁ξ⟩ := (hasIntI3WitnessM_iff cβ hξβ).mp hwit
  have h0ξ : (∅ : V) ∈ vRank ξ := ord_mem_vRank cξ.ord (cξ.ord.mem_trans cξ.omega_mem empty_mem_omega)
  exact ⟨ξ, q₀, c₁, cξ, hξκ, hαξ, hq₀, hq₀.toElementary h0ξ, hcrit, hc₁ξ⟩

/-! ## Section 3: Pool-Tracked Unconditional Second Critical Point Above `κ` -/

/-- Helper mirroring `oneExtendible_intI3_forces_trace_shift_and_twin_ultrafilter`,
retaining the `selfLiftFixed κ q₀ N₀` pool witness for `t₀` so that `IsSelfLiftPoolM`
can be pushed directly across `p : vRank β ≺ vRank θ` in Theorem 2. -/
private theorem oneExtendible_intI3_pool_trace_shift {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ q₀ N₀ x₀,
      N₀ ∈ omega V ∧ IsIntElem (vRank κ) q₀ ∧ t₀ = selfLiftFixed κ q₀ N₀ ∧
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      app (app p t₀) (trace p κ κ) ≠ trace p κ κ ∧
      movedSet t₀ κ ∈ app (app p t₀) (trace p κ κ) := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.2⟩
  have h0κ : (∅ : V) ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem empty_mem_omega)
  have eq : Elementary (vRank κ) q := hq.toElementary h0κ
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  let u := trace p κ κ
  have hu : Ultra κ u := ultra_of_mem_KW (oneExtendible_trace_mem_KW oκ oH ep cp hκH)
  have huM : u ∈ vRank H :=
    vRank_mono_mem oH (cH.limit (succ κ) (cH.limit κ hκH)) _ (by
      refine (mem_vRank_succ_iff oκ.succ).mpr fun W hW => ?_
      exact (mem_vRank_succ_iff oκ).mpr fun ξ hξ => ord_mem_vRank oκ ((hu.sub_of_mem hW) ξ hξ))
  let PMovU : V → V → V → V → Prop := fun M a u₀ y =>
    ∃ t, t ∈ M ∧ IsSelfLiftPoolM M a t ∧
    ∃ mv, mv ∈ M ∧ IsMovedSetM M t a mv ∧ mv ∉ u₀ ∧
    ∃ z, z ∈ M ∧ op y z ∈ t ∧ z ≠ y
  have dPMovU_gen : ∀ {Γ : Ctx V} {a u₀ y : V → Γ.I → V},
      UT IsVModel Γ a → UT IsVModel Γ u₀ → UT IsVModel Γ y →
      UP IsVModel Γ (fun M i => PMovU M (a M i) (u₀ M i) (y M i)) := fun da du dy =>
    .ex (.and (UP.isSelfLiftPoolM da.old .last)
      (.ex (.and (UP.isMovedSetM UT.last.old da.old.old .last)
        (.and (.neg (.mem .last du.old.old))
          (.ex (.and (UP.opMem isVM_tr88 dy.old.old.old .last UT.last.old.old)
                     (.neg (.eq .last dy.old.old.old))))))))
  let PLeastU : V → V → V → V → Prop := fun M a u₀ x =>
    x ∈ a ∧ PMovU M a u₀ x ∧ ∀ y, y ∈ x → ¬ PMovU M a u₀ y
  have dPLeastU : UP IsVModel (Ctx.nil V).more.more.more (fun M i => PLeastU M i.1.1.2 i.1.2 i.2) :=
    .and (.mem .last UT.last.old.old)
      (.and (dPMovU_gen UT.last.old.old UT.last.old .last)
        (UP.ball isVM_tr88 .last (.neg (dPMovU_gen UT.last.old.old.old UT.last.old.old .last))))
  obtain ⟨M, hMω, hM_fixκ⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH ep cp eq κ hκH
  let tW := selfLiftFixed κ q M
  have htW_fixκ : app (app p tW) κ = κ := hM_fixκ M hMω (fun _ h => h)
  have etW : Elementary (vRank κ) tW := selfLiftFixed_elementary cκ hωReg eq hMω
  have htW_not_mv : movedSet tW κ ∉ u := by
    intro hmv
    have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
    have hMHs : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
    have hκMs : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
    have hHMs : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
    have htWM : tW ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨w, hw, rfl⟩ := etW.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hw (etW.1.app hw)
    have hmvM : movedSet tW κ ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (movedSet_sub tW κ z hz)
    have erW : Elementary (vRank H) (app p tW) := oneExtendible_push_elementary oκ oH ep cp etW
    have hp_mv : app p (movedSet tW κ) = movedSet (app p tW) H := by
      have h1 := (UP.emb3 (UP.isMovedSetM UT.last.old.old UT.last.old .last)
        hMκ hMHs ep htWM hκMs hmvM).mp
        ((isMovedSetM_iff hMκ htWM hκMs hmvM etW.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl)
      rw [hpκ] at h1
      exact (isMovedSetM_iff hMHs (ep.1.app htWM) hHMs (ep.1.app hmvM) erW.1
        (fun _ h => ord_mem_vRank oH h)).mp h1
    have hκ_mv : κ ∈ movedSet (app p tW) H := by
      rw [← hp_mv]; exact (mem_trace.mp hmv).2
    have hlt : κ ∈ app (app p tW) κ := (mem_movedSet.mp hκ_mv).2
    rw [htW_fixκ] at hlt
    exact mem_not_self κ hlt
  obtain ⟨_, hcrit_in, hgood_all⟩ := selfLiftFixed_smallRowGood_and_crit cκ hωReg eq cqc hcκ
  obtain ⟨_, _, htW_crit, hcn_rs⟩ := hgood_all M hMω
  let cM := app (iterOrdSeq q c) M
  have hcM_κ : cM ∈ κ := oκ.mem_trans hcrit_in hcn_rs
  have hW_mem : PMovU (vRank H) κ u cM := by
    have htW_Vsκ : tW ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨w, hw, rfl⟩ := etW.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hw (etW.1.app hw)
    have htWH : tW ∈ vRank H := vRank_mono_mem oH (cH.limit κ hκH) tW htW_Vsκ
    have hmvH : movedSet tW κ ∈ vRank H :=
      vRank_mono_mem oH (cH.limit κ hκH) _
        ((mem_vRank_succ_iff oκ).mpr fun w hw => ord_mem_vRank oκ (movedSet_sub tW κ w hw))
    have hcM_V : cM ∈ vRank κ := ord_mem_vRank oκ hcM_κ
    exact ⟨tW, htWH, (isSelfLiftPoolM_iff cκ cH hκH hωReg).mpr ⟨q, M, hMω, hq, rfl⟩,
      movedSet tW κ, hmvH,
      (isMovedSetM_iff hMH htWH hκM hmvH etW.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl,
      htW_not_mv,
      app tW cM, (trans_vRank oH) _ (vRank_mem_vRank oH hκH) _ (etW.1.app hcM_V),
      etW.1.op_mem.mpr ⟨hcM_V, rfl⟩, htW_crit.2.1⟩
  let X_u : V := sep κ (fun y => PMovU (vRank H) κ u y)
  have dXu : D₁ (fun y => PMovU (vRank H) κ u y) := by
    unfold PMovU IsSelfLiftPoolM IsIntElemRelM IsMovedSetM IsTowerAtCutM IsTowerRelM
      IsGraphRestrM IsVRankM IsSatRelM IsFmlSetM FmlClosedM IsEnvUpdM IsCompM IsFunM
      IsTag0M IsTag1M IsTag2M IsTag3M IsTag4M; definable
  have hXu_ne : X_u ≠ ∅ := by
    intro h0
    have hm : cM ∈ X_u := (mem_sep dXu).mpr ⟨hcM_κ, hW_mem⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := oκ.minimal (fun _ h => ((mem_sep dXu).mp h).1) hXu_ne
  obtain ⟨hx₀κ, t₀, ht₀H, ht₀_pool, mv₀, hmv₀H, hmv₀_rel, hnot_mv₀_u, z₀, _, hxz₀, hz₀ne⟩ :=
    (mem_sep dXu).mp hx₀_mem
  obtain ⟨q₀, N₀, hN₀ω, hq₀, ht₀_eq⟩ := (isSelfLiftPoolM_iff cκ cH hκH hωReg).mp ht₀_pool
  have et₀ : Elementary (vRank κ) t₀ := by
    rw [ht₀_eq]; exact selfLiftFixed_elementary cκ hωReg (hq₀.toElementary h0κ) hN₀ω
  have hmv₀_eq : mv₀ = movedSet t₀ κ :=
    (isMovedSetM_iff hMH ht₀H hκM hmv₀H et₀.1 (fun _ h => ord_mem_vRank oκ h)).mp hmv₀_rel
  subst hmv₀_eq
  have hmov₀ : app t₀ x₀ ≠ x₀ := ((et₀.1.op_mem.mp hxz₀).2) ▸ hz₀ne
  have hfixκ : app (app p t₀) κ = κ := by
    apply Classical.byContradiction; intro hne
    have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
    have hMHs : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
    have hκMs : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
    have hHMs : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
    have ht₀M : t₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨w, hw, rfl⟩ := et₀.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hw (et₀.1.app hw)
    have hmvM : movedSet t₀ κ ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (movedSet_sub t₀ κ z hz)
    have er₀ : Elementary (vRank H) (app p t₀) := oneExtendible_push_elementary oκ oH ep cp et₀
    have hp_mv : app p (movedSet t₀ κ) = movedSet (app p t₀) H := by
      have h1 := (UP.emb3 (UP.isMovedSetM UT.last.old.old UT.last.old .last)
        hMκ hMHs ep ht₀M hκMs hmvM).mp
        ((isMovedSetM_iff hMκ ht₀M hκMs hmvM et₀.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl)
      rw [hpκ] at h1
      exact (isMovedSetM_iff hMHs (ep.1.app ht₀M) hHMs (ep.1.app hmvM) er₀.1
        (fun _ h => ord_mem_vRank oH h)).mp h1
    apply hnot_mv₀_u
    refine mem_trace.mpr ⟨movedSet_sub t₀ κ, ?_⟩
    rw [hp_mv]
    have hlt : κ ∈ app (app p t₀) κ := by
      rcases ((er₀.vRank_props cH).1 κ hκH).2 with heq | hlt
      · exact (hne heq.symm).elim
      · exact hlt
    exact mem_movedSet.mpr ⟨hκH, hlt⟩
  have er₀ : Elementary (vRank H) (app p t₀) := oneExtendible_push_elementary oκ oH ep cp et₀
  have hshift : app (app p t₀) u ≠ u := by
    intro hfixu
    have hsrc : PLeastU (vRank H) κ u x₀ :=
      ⟨hx₀κ, ((mem_sep dXu).mp hx₀_mem).2, fun y hy hpy =>
        mem_not_self y (hx₀_min y ((mem_sep dXu).mpr ⟨oκ.mem_trans hx₀κ hy, hpy⟩) y hy)⟩
    have hx₀M : x₀ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hκH hx₀κ)
    have himg : PLeastU (vRank H) κ u (app (app p t₀) x₀) := by
      have h := (UP.emb3 dPLeastU hMH hMH er₀.toElemEmb hκM huM hx₀M).mp hsrc
      rwa [hfixκ, hfixu] at h
    have hrx₀_eq : app (app p t₀) x₀ = x₀ := by
      have ox₀ : Ord x₀ := oκ.mem hx₀κ
      have orx₀ : Ord (app (app p t₀) x₀) := oκ.mem himg.1
      rcases ox₀.trichotomy orx₀ with hlt | heq | hgt
      · exact (himg.2.2 x₀ hlt hsrc.2.1).elim
      · exact heq.symm
      · exact (hsrc.2.2 _ hgt himg.2.1).elim
    have hagree : app (app p t₀) x₀ = app t₀ x₀ := by
      have hx₀V : x₀ ∈ vRank κ := ord_mem_vRank oκ hx₀κ
      have ht₀M : t₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
        obtain ⟨w, hw, rfl⟩ := et₀.1.mem.mp hz
        exact vRank_limit_op oκ cκ.omega_mem cκ.limit hw (et₀.1.app hw)
      have hpair_M : op x₀ (app t₀ x₀) ∈ vRank (succ κ) :=
        vRank_mono_mem oκ.succ (self_mem_succ κ) _
          (vRank_limit_op oκ cκ.omega_mem cκ.limit hx₀V (et₀.1.app hx₀V))
      have h_op : app p (op x₀ (app t₀ x₀)) = op (app p x₀) (app p (app t₀ x₀)) :=
        ElemEmb.op_map (trans_vRank oκ.succ) (trans_vRank oH.succ) ep hpair_M
      have hpair_img : op (app p x₀) (app p (app t₀ x₀)) ∈ app p t₀ :=
        h_op ▸ (ep.preserves hpair_M ht₀M).mp (et₀.1.op_mem.mpr ⟨hx₀V, rfl⟩)
      have hfx₀ : app p x₀ = x₀ := cp.2.2 x₀ hx₀κ
      have hftx₀ : app p (app t₀ x₀) = app t₀ x₀ :=
        cp.2.2 _ (((et₀.vRank_props cκ).1 x₀ hx₀κ).1)
      rw [hfx₀, hftx₀] at hpair_img
      exact (er₀.1.op_mem.mp hpair_img).2.symm
    exact hmov₀ (hagree.symm.trans hrx₀_eq)
  have hmv_in_ru : movedSet t₀ κ ∈ app (app p t₀) u := by
    apply Classical.byContradiction; intro hnot
    exact hshift ((pushed_trace_fixed_iff_movedSet_not_mem oκ oH ep cp et₀ hfixκ).1.mpr hnot)
  exact ⟨t₀, q₀, N₀, x₀, hN₀ω, hq₀, ht₀_eq, et₀, hx₀κ, hmov₀, hfixκ, hshift, hmv_in_ru⟩

private theorem oneExtendible_intI3_pool_second_crit_above_kappa {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ q₀ N₀ c₀ γ,
      N₀ ∈ omega V ∧ IsIntElem (vRank κ) q₀ ∧ t₀ = selfLiftFixed κ q₀ N₀ ∧
      Elementary (vRank κ) t₀ ∧
      Elementary (vRank H) (app p t₀) ∧
      app (app p t₀) κ = κ ∧
      CriticalAt (app p t₀) c₀ ∧ c₀ ∈ κ ∧
      κ ∈ γ ∧ γ ∈ H ∧ γ ∈ app (app p t₀) γ ∧
      ∀ τ, κ ∈ τ → τ ∈ γ → app (app p t₀) τ = τ := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  have hu_kw : trace p κ κ ∈ KW κ κ := oneExtendible_trace_mem_KW oκ oH ep cp hκH
  let ρ := app (kRank κ κ) (trace p κ κ)
  have hρKS : ρ ∈ ketonenSup κ := hmemKS _ hu_kw
  have hρH : ρ ∈ H := oH.mem_trans hKSH hρKS
  have oρ : Ord ρ := oH.mem hρH
  obtain ⟨t₀, q₀, N₀, x₀, hN₀ω, hq₀, ht₀_eq, et₀, hx₀κ, hmov₀, hfixκ, _, hmv_in⟩ :=
    oneExtendible_intI3_pool_trace_shift oκ oH ep cp hq cqc hcκ
  have er₀ : Elementary (vRank H) (app p t₀) := oneExtendible_push_elementary oκ oH ep cp et₀
  -- First critical point `c₀ ∈ κ` of `r₀ = app p t₀`:
  have hc₀_ex : ∃ c₀, CriticalAt (app p t₀) c₀ ∧ c₀ ∈ κ := by
    let Sm := sep κ (fun y => app t₀ y ≠ y)
    have dSm : D₁ (fun y => app t₀ y ≠ y) := by definable
    have hx₀Sm : x₀ ∈ Sm := (mem_sep dSm).mpr ⟨hx₀κ, hmov₀⟩
    obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := oκ.minimal (fun _ h => ((mem_sep dSm).mp h).1) (neEmpty_of_mem hx₀Sm)
    obtain ⟨hc₀κ, hc₀_ne⟩ := (mem_sep dSm).mp hc₀_mem
    have hagree : ∀ y, y ∈ κ → app (app p t₀) y = app t₀ y := by
      intro y hy
      have hyV : y ∈ vRank κ := ord_mem_vRank oκ hy
      have ht₀M : t₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
        obtain ⟨w, hw, rfl⟩ := et₀.1.mem.mp hz
        exact vRank_limit_op oκ cκ.omega_mem cκ.limit hw (et₀.1.app hw)
      have hpair_M : op y (app t₀ y) ∈ vRank (succ κ) :=
        vRank_mono_mem oκ.succ (self_mem_succ κ) _
          (vRank_limit_op oκ cκ.omega_mem cκ.limit hyV (et₀.1.app hyV))
      have h_op : app p (op y (app t₀ y)) = op (app p y) (app p (app t₀ y)) :=
        ElemEmb.op_map (trans_vRank oκ.succ) (trans_vRank oH.succ) ep hpair_M
      have hpair_img : op (app p y) (app p (app t₀ y)) ∈ app p t₀ :=
        h_op ▸ (ep.preserves hpair_M ht₀M).mp (et₀.1.op_mem.mpr ⟨hyV, rfl⟩)
      rw [cp.2.2 y hy, cp.2.2 _ (((et₀.vRank_props cκ).1 y hy).1)] at hpair_img
      exact (er₀.1.op_mem.mp hpair_img).2.symm
    refine ⟨c₀, ⟨oκ.mem hc₀κ, ?_, fun y hy => ?_⟩, hc₀κ⟩
    · rw [hagree c₀ hc₀κ]; exact hc₀_ne
    · rw [hagree y (oκ.mem_trans hc₀κ hy)]
      exact Classical.byContradiction fun hne =>
        mem_not_self y (hc₀_min y ((mem_sep dSm).mpr ⟨oκ.mem_trans hc₀κ hy, hne⟩) y hy)
  obtain ⟨c₀, cr₀, hc₀κ⟩ := hc₀_ex
  -- Second critical point `γ ∈ (κ, ρ] ∩ H` via Ketonen rank ascent of `trace p κ κ`:
  obtain ⟨hlaws, hru_kw⟩ := elementary_moveLaws_of_fix_kappa cκ cH hκH er₀ hfixκ hu_kw
  have hKRel : KRel κ κ (trace p κ κ) (app (app p t₀) (trace p κ κ)) :=
    moved_KRel oκ hlaws hu_kw hru_kw (by
      intro heq
      have hnot : movedSet t₀ κ ∉ app (app p t₀) (trace p κ κ) :=
        (pushed_trace_fixed_iff_movedSet_not_mem oκ oH ep cp et₀ hfixκ).1.mp heq
      exact hnot hmv_in)
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  have hrk_lt : ρ ∈ app (kRank κ κ) (app (app p t₀) (trace p κ κ)) :=
    kRank_lt hwf hu_kw hru_kw hKRel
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
        have hC_lt_ρ : app (kRank κ κ) C ∈ ρ := by
          rcases mem_succ.mp hE_lt with hltE | heqE
          · exact oρ.1 _ hltE _ hlt
          · exact heqE ▸ hlt
        have hC_mem : C ∈ Kρ :=
          (mem_sep (by definable)).mpr ⟨hCK, mem_succ.mpr (.inl hC_lt_ρ)⟩
        exact ⟨app (kRank κ κ) C, hM _ hsρM _ ((mem_sep (by definable)).mp hC_mem).2,
          hgρ_fun.op_mem.mpr ⟨hC_mem, (app_graph (f := fun E => app (kRank κ κ) E) (by definable) hC_mem).symm⟩⟩
      · intro E _ β _ hEβ α _
        have hE_mem : E ∈ Kρ := (hgρ_fun.op_mem.mp hEβ).1
        have hEkw := ((mem_sep (by definable)).mp hE_mem).1
        have hβ_eq : β = app (kRank κ κ) E :=
          ((hgρ_fun.op_mem.mp hEβ).2).trans (app_graph (f := fun E => app (kRank κ κ) E) (by definable) hE_mem)
        rw [hβ_eq]; unfold kRank; rw [hwf.rank_mem_iff (KRel_def κ κ) hEkw]
        constructor
        · rintro ⟨C, hCK, hCE, hαC⟩
          have hE_lt : app (kRank κ κ) E ∈ succ ρ := ((mem_sep (by definable)).mp hE_mem).2
          have hlt := kRank_lt hwf hCK hEkw hCE
          have hC_lt_ρ : app (kRank κ κ) C ∈ ρ := by
            rcases mem_succ.mp hE_lt with hltE | heqE
            · exact oρ.1 _ hltE _ hlt
            · exact heqE ▸ hlt
          have hC_mem : C ∈ Kρ :=
            (mem_sep (by definable)).mpr ⟨hCK, mem_succ.mpr (.inl hC_lt_ρ)⟩
          exact ⟨C, hM _ hKWκM C hCK, hCK,
            (isKRelM_iff cH hκH (ultra_of_mem_KW hEkw) (hM _ hKWκM C hCK) (hM _ hKWκM E hEkw)).mpr hCE,
            app (kRank κ κ) C, hM _ hsρM _ ((mem_sep (by definable)).mp hC_mem).2,
            hgρ_fun.op_mem.mpr ⟨hC_mem, (app_graph (f := fun E => app (kRank κ κ) E) (by definable) hC_mem).symm⟩, hαC⟩
        · rintro ⟨C, _, hCK, hCE, γ', _, hCγ', hαγ'⟩
          have hCE' := (isKRelM_iff cH hκH (ultra_of_mem_KW hEkw) (hM _ hKWκM C hCK) (hM _ hKWκM E hEkw)).mp hCE
          have hC_mem : C ∈ Kρ := (hgρ_fun.op_mem.mp hCγ').1
          have hγ'_eq : γ' = app (kRank κ κ) C :=
            ((hgρ_fun.op_mem.mp hCγ').2).trans (app_graph (f := fun E => app (kRank κ κ) E) (by definable) hC_mem)
          exact ⟨C, hCK, hCE', hγ'_eq ▸ hαγ'⟩
    have hcert_img : IsPartialKRankM (vRank H) κ κ (KW κ κ) (app (app p t₀) gρ) := by
      have h : IsPartialKRankM (vRank H) (app (app p t₀) κ) (app (app p t₀) κ)
          (app (app p t₀) (KW κ κ)) (app (app p t₀) gρ) := by
        let d4 := UP.isPartialKRankM (Γ := (Ctx.nil V).more.more.more.more)
          UT.last.old.old.old UT.last.old.old UT.last.old .last
        let v4 : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
          match k with
          | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
        have hn4 : NamesU (Γ := (Ctx.nil V).more.more.more.more) v4 := by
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
        obtain ⟨φ, hφ⟩ := d4.compile hn4
        have h1 := hφ (vRank H) hMH (((((), κ), κ), KW κ κ), gρ)
          (((((InM.nil _ ()).more hκM).more hκM).more hKWκM).more hgρM)
        have h2 := hφ (vRank H) hMH (((((), app (app p t₀) κ), app (app p t₀) κ),
          app (app p t₀) (KW κ κ)), app (app p t₀) gρ)
          (((((InM.nil _ ()).more (er₀.1.app hκM)).more (er₀.1.app hκM)).more
            (er₀.1.app hKWκM)).more (er₀.1.app hgρM))
        have hvM : ∀ k, v4 (((((), κ), κ), KW κ κ), gρ) k ∈ vRank H := fun k =>
          match k with
          | ⟨0, _⟩ => hκM | ⟨1, _⟩ => hκM | ⟨2, _⟩ => hKWκM | ⟨3, _⟩ => hgρM
        have h3 := er₀.toElemEmb.2 φ (v4 (((((), κ), κ), KW κ κ), gρ)) hvM
        have hfun : (fun k => app (app p t₀) (v4 (((((), κ), κ), KW κ κ), gρ) k)) =
            v4 (((((), app (app p t₀) κ), app (app p t₀) κ),
              app (app p t₀) (KW κ κ)), app (app p t₀) gρ) := by
          funext k; match k with
          | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
        rw [hfun] at h3
        exact h2.mp (h3.mp (h1.mpr hcert_src))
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
          obtain ⟨C, hCM, hCK, hCE, γ', _, hCγ', hαγ'⟩ := (hcert_img.2.2.2 E hEM β hβM hEβ α hαM).mp hα
          have hCE' := (isKRelM_iff cH hκH (ultra_of_mem_KW hEK) hCM hEM).mp hCE
          exact ⟨C, hCK, hCE', (ih C hCK hCE' γ' hCγ') ▸ hαγ'⟩
        · rintro ⟨C, hCK, hCE, hαC⟩
          have hCM := hM _ hKWκM C hCK
          have hCE' := (isKRelM_iff cH hκH (ultra_of_mem_KW hEK) hCM hEM).mpr hCE
          obtain ⟨γ', hγ'M, hCγ'⟩ := hcert_img.2.2.1 E hEM β hβM hEβ C hCM hCK hCE'
          have hγ'_eq := ih C hCK hCE γ' hCγ'
          have hαM : α ∈ vRank H := by
            rcases hαC with rfl | hα'
            · exact hγ'_eq ▸ hγ'M
            · exact hM _ hγ'M α (hγ'_eq.symm ▸ hα')
          exact (hcert_img.2.2.2 E hEM β hβM hEβ α hαM).mpr ⟨C, hCM, hCK, hCE', γ', hγ'M, hCγ', hγ'_eq.symm ▸ hαC⟩)
    have hD_in_Kρ : trace p κ κ ∈ Kρ :=
      (mem_sep (by definable : D₁ (fun E => app (kRank κ κ) E ∈ succ ρ))).mpr ⟨hu_kw, self_mem_succ ρ⟩
    have hop_src : op (trace p κ κ) ρ ∈ gρ :=
      hgρ_fun.op_mem.mpr ⟨hD_in_Kρ, (app_graph (f := fun E => app (kRank κ κ) E) (by definable) hD_in_Kρ).symm⟩
    have hop_img : op (app (app p t₀) (trace p κ κ)) (app (app p t₀) ρ) ∈ app (app p t₀) gρ :=
      (UP.emb3 (p := fun _ a b c => op a b ∈ c)
        (UP.opMem isVM_tr88 UT.last.old.old UT.last.old .last)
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
  have hγH : γ ∈ H := by
    rcases mem_succ.mp hγ_le with hlt | rfl
    · exact oH.1 ρ hρH γ hlt
    · exact hρH
  have hγ_lt : γ ∈ app (app p t₀) γ := by
    rcases ((er₀.vRank_props cH).1 γ hγH).2 with heq | hlt
    · exact (hγ_ne heq.symm).elim
    · exact hlt
  have hγ_first : ∀ τ, κ ∈ τ → τ ∈ γ → app (app p t₀) τ = τ := by
    intro τ hκτ hτγ
    exact Classical.byContradiction fun hne =>
      mem_not_self τ (hγ_min τ ((mem_sep dS).mpr ⟨oρ.succ.1 γ hγ_le τ hτγ, hκτ, hne⟩) τ hτγ)
  exact ⟨t₀, q₀, N₀, c₀, γ, hN₀ω, hq₀, ht₀_eq, et₀, er₀, hfixκ, cr₀, hc₀κ,
    hκ_lt_γ, hγH, hγ_lt, hγ_first⟩

/-! ## Section 4: Theorem 2 — Pure-`ZF` Cofinal Reflection of Double-Crit `V_μ ≺ V_μ` -/

private def hasDoubleCritRankEmbM (M ξ : V) : Prop :=
  isClosedRankM M ξ ∧
  ∃ μ, μ ∈ M ∧ ξ ∈ μ ∧ isClosedRankM M μ ∧ isOmegaRegM M μ ∧
  ∃ e, e ∈ M ∧ IsSelfLiftPoolM M μ e ∧ op ξ ξ ∈ e ∧
  (∃ c₀, c₀ ∈ ξ ∧ isCritAtM M e c₀) ∧
  (∃ γ, γ ∈ μ ∧ ξ ∈ γ ∧ (∃ δ, δ ∈ M ∧ op γ δ ∈ e ∧ γ ∈ δ) ∧
    ∀ τ, τ ∈ γ → ξ ∈ τ → op τ τ ∈ e)

private theorem UP.hasDoubleCritRankEmbM {Γ : Ctx V} {ξ : V → Γ.I → V}
    (dξ : UT IsVModel Γ ξ) :
    UP IsVModel Γ (fun M i => hasDoubleCritRankEmbM M (ξ M i)) := by
  refine .and (UP.isClosedRankM dξ) ?_
  refine .ex (.and (.mem dξ.old .last) (.and (UP.isClosedRankM .last) (.and (UP.isOmegaRegM .last) ?_)))
  refine .ex (.and (UP.isSelfLiftPoolM UT.last.old .last) (.and (UP.opMem isVM_tr88 dξ.old.old dξ.old.old .last) ?_))
  refine .and (UP.bex isVM_tr88 dξ.old.old (UP.isCritAtM UT.last.old .last)) ?_
  exact UP.bex isVM_tr88 UT.last.old
    (.and (.mem dξ.old.old.old .last)
      (.and (.ex (.and (UP.opMem isVM_tr88 UT.last.old .last UT.last.old.old) (.mem UT.last.old .last)))
        (UP.ball isVM_tr88 .last (.imp (.mem dξ.old.old.old.old .last)
          (UP.opMem isVM_tr88 .last .last UT.last.old.old)))))

private theorem hasDoubleCritRankEmbM_sound {α ξ : V} (cα : ClosedRank α) (hξα : ξ ∈ α)
    (h : hasDoubleCritRankEmbM (vRank α) ξ) :
    ∃ μ c₀ γ e,
      ClosedRank ξ ∧ ClosedRank μ ∧ ξ ∈ μ ∧
      Elementary (vRank μ) e ∧
      app e ξ = ξ ∧
      CriticalAt e c₀ ∧ c₀ ∈ ξ ∧
      ξ ∈ γ ∧ γ ∈ μ ∧ γ ∈ app e γ ∧
      ∀ τ, ξ ∈ τ → τ ∈ γ → app e τ = τ := by
  have oα : Ord α := cα.ord
  have hMtr : TransSet (vRank α) := trans_vRank oα
  obtain ⟨hcξM, μ, hμM, hξμ, hcμM, hregM, e, _, hpoolM, hfixξM,
    ⟨c₀, hc₀ξ, hcritM⟩, ⟨γ, hγμ, hξγ, ⟨δ, _, hγδ, hγltδ⟩, hbtw⟩⟩ := h
  have cξ : ClosedRank ξ := (isClosedRankM_iff cα hξα).mp hcξM
  have oμ : Ord μ := (isOrdM_iff hMtr hμM).mp hcμM.1
  have hμα : μ ∈ α := ord_of_mem_vRank oα oμ hμM
  have cμ : ClosedRank μ := (isClosedRankM_iff cα hμα).mp hcμM
  have hreg : ∀ g, IsFun g (omega V) μ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ μ :=
    (isOmegaRegM_iff cα hμα).mp hregM
  obtain ⟨q₁, N₁, hN₁ω, hq₁, rfl⟩ := (isSelfLiftPoolM_iff cμ cα hμα hreg).mp hpoolM
  have h0μ : (∅ : V) ∈ vRank μ := ord_mem_vRank cμ.ord (cμ.ord.mem_trans cμ.omega_mem empty_mem_omega)
  have ee : Elementary (vRank μ) (selfLiftFixed μ q₁ N₁) :=
    selfLiftFixed_elementary cμ hreg (hq₁.toElementary h0μ) hN₁ω
  have hfixξ : app (selfLiftFixed μ q₁ N₁) ξ = ξ := (ee.1.op_mem.mp hfixξM).2.symm
  have hc₀_ord : Ord c₀ := cξ.ord.mem hc₀ξ
  have hcrit : CriticalAt (selfLiftFixed μ q₁ N₁) c₀ :=
    ⟨hc₀_ord, by
      obtain ⟨y, _, hcy, hne⟩ := hcritM.2.1
      exact (ee.1.op_mem.mp hcy).2 ▸ hne,
     fun x hx => (ee.1.op_mem.mp (hcritM.2.2 x hx)).2.symm⟩
  have hγ_lt : γ ∈ app (selfLiftFixed μ q₁ N₁) γ := by
    have hδ_eq : app (selfLiftFixed μ q₁ N₁) γ = δ := (ee.1.op_mem.mp hγδ).2.symm
    exact hδ_eq.symm ▸ hγltδ
  have hbtw_fix : ∀ τ, ξ ∈ τ → τ ∈ γ → app (selfLiftFixed μ q₁ N₁) τ = τ :=
    fun τ hξτ hτγ => (ee.1.op_mem.mp (hbtw τ hτγ hξτ)).2.symm
  exact ⟨μ, c₀, γ, selfLiftFixed μ q₁ N₁, cξ, cμ, hξμ, ee, hfixξ, hcrit, hc₀ξ,
    hξγ, hγμ, hγ_lt, hbtw_fix⟩

/-- **Theorem 2 (`extendible_intI3_reflects_double_crit_rank_emb_cofinally_below_kappa`)**:
Under `ChoicelessExtendible κ` + `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
for EVERY ordinal `α ∈ κ`, there exist `ClosedRank` ordinals `ξ ∈ κ` (`α ∈ ξ`) and `μ`
(`ξ ∈ μ`), an elementary self-embedding `e : Elementary (vRank μ) e`, and ordinals
`c₀ ∈ ξ`, `γ ∈ (ξ, μ)` such that:
- `app e ξ = ξ`,
- `CriticalAt e c₀` (`c₀ ∈ ξ`),
- `γ ∈ app e γ`, and
- `∀ τ, ξ ∈ τ → τ ∈ γ → app e τ = τ`. -/
theorem extendible_intI3_reflects_double_crit_rank_emb_cofinally_below_kappa {κ q c α : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hακ : α ∈ κ) :
    ∃ ξ μ c₀ γ e,
      ClosedRank ξ ∧ ClosedRank μ ∧ ξ ∈ κ ∧ α ∈ ξ ∧ ξ ∈ μ ∧
      Elementary (vRank μ) e ∧
      app e ξ = ξ ∧
      CriticalAt e c₀ ∧ c₀ ∈ ξ ∧
      ξ ∈ γ ∧ γ ∈ μ ∧ γ ∈ app e γ ∧
      ∀ τ, ξ ∈ τ → τ ∈ γ → app e τ = τ := by
  have cκ : ClosedRank κ := he.closedRank
  obtain ⟨β, cβ, hκβ⟩ := exists_closedRank_above he.1
  obtain ⟨θ, p, cθ, ep, cp, hβpκ⟩ := he.2 β cβ hκβ
  obtain ⟨oH₁, ep₁, happ₁⟩ := ep.restrict_vRank_succ cβ cθ he.1 hκβ
  let H₁ := app p κ
  let p₁ := graph (vRank (succ κ)) (app p)
  have cp₁ : CriticalAt p₁ κ := by
    refine ⟨cp.1, ?_, fun x hx => ?_⟩
    · rw [happ₁ κ (ord_mem_vRank he.1.succ (self_mem_succ κ))]; exact cp.2.1
    · rw [happ₁ x (ord_mem_vRank he.1.succ (mem_succ.mpr (.inl hx)))]; exact cp.2.2 x hx
  have cH₁ : ClosedRank H₁ := (OneExtendible.props he.1 oH₁ ep₁ cp₁).2.2.2.2
  have hMβ : IsVModel (vRank β) := Or.inl ⟨β, cβ, rfl⟩
  have hMθ : IsVModel (vRank θ) := Or.inl ⟨θ, cθ, rfl⟩
  have hκMβ : κ ∈ vRank β := ord_mem_vRank cβ.ord hκβ
  have hαMβ : α ∈ vRank β := ord_mem_vRank cβ.ord (cβ.ord.mem_trans hκβ hακ)
  have hH₁Mθ : H₁ ∈ vRank θ := ep.1.app hκMβ
  have hH₁θ : H₁ ∈ θ := ord_of_mem_vRank cθ.ord oH₁ hH₁Mθ
  have hκH₁ : κ ∈ H₁ := oH₁.mem_trans hβpκ hκβ
  have hκθ : κ ∈ θ := cθ.ord.mem_trans hH₁θ hκH₁
  obtain ⟨t₀, q₀, N₀, c₀, γ, hN₀ω, hq₀, ht₀_eq, et₀, er₀, hfixκ, cr₀, hc₀κ,
    hκγ, hγH₁, hγlt, hbtw_fix⟩ :=
    oneExtendible_intI3_pool_second_crit_above_kappa he.1 oH₁ ep₁ cp₁ hq cqc hcκ
  have ht₀_Vsκ : t₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff he.1).mpr fun z hz => by
    obtain ⟨w, hw, rfl⟩ := et₀.1.mem.mp hz
    exact vRank_limit_op he.1 cκ.omega_mem cκ.limit hw (et₀.1.app hw)
  have happ_t₀ : app p₁ t₀ = app p t₀ := happ₁ t₀ ht₀_Vsκ
  have hωRegκ : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular he.1 oH₁ ep₁ cp₁ cκ.omega_mem hg).2.1,
      (oneExtendible_regular he.1 oH₁ ep₁ cp₁ cκ.omega_mem hg).2.2⟩
  have hpool_src : IsSelfLiftPoolM (vRank β) κ t₀ :=
    (isSelfLiftPoolM_iff cκ cβ hκβ hωRegκ).mpr ⟨q₀, N₀, hN₀ω, hq₀, ht₀_eq⟩
  have ht₀Mβ : t₀ ∈ vRank β := vRank_mono_mem cβ.ord (cβ.limit κ hκβ) t₀ ht₀_Vsκ
  have hpool_img : IsSelfLiftPoolM (vRank θ) H₁ (app p t₀) :=
    (UP_emb2_88 (UP.isSelfLiftPoolM UT.last.old .last) hMβ hMθ ep hκMβ ht₀Mβ).mp hpool_src
  have hreg_img : isOmegaRegM (vRank θ) H₁ :=
    (UP_emb1_88 (UP.isOmegaRegM UT.last) hMβ hMθ ep hκMβ).mp
      ((isOmegaRegM_iff cβ hκβ).mpr hωRegκ)
  rw [happ_t₀] at er₀ hfixκ cr₀ hγlt hbtw_fix
  let P : V → V → V → Prop := fun M b a =>
    ∃ ξ, ξ ∈ b ∧ a ∈ ξ ∧ hasDoubleCritRankEmbM M ξ
  have dP : UP IsVModel (Ctx.nil V).more.more (fun M i => P M i.1.2 i.2) :=
    UP.bex isVM_tr88 UT.last.old (.and (.mem UT.last.old .last) (UP.hasDoubleCritRankEmbM .last))
  have himg : P (vRank θ) (app p κ) (app p α) := by
    refine ⟨κ, hκH₁, by rw [cp.2.2 α hακ]; exact hακ, ?_⟩
    refine ⟨(isClosedRankM_iff cθ hκθ).mpr cκ,
      H₁, hH₁Mθ, hκH₁, (isClosedRankM_iff cθ hH₁θ).mpr cH₁, hreg_img,
      app p t₀, ep.1.app ht₀Mβ, hpool_img,
      er₀.1.op_mem.mpr ⟨ord_mem_vRank oH₁ hκH₁, hfixκ.symm⟩, ?_, ?_⟩
    · have hc₀V : c₀ ∈ vRank H₁ := ord_mem_vRank oH₁ (oH₁.mem_trans hκH₁ hc₀κ)
      have hc₀M : c₀ ∈ vRank θ := ord_mem_vRank cθ.ord (cθ.ord.mem_trans hH₁θ (oH₁.mem_trans hκH₁ hc₀κ))
      exact ⟨c₀, hc₀κ, (isOrdM_iff (trans_vRank cθ.ord) hc₀M).mpr cr₀.1,
        ⟨app (app p t₀) c₀, trans_vRank cθ.ord _ (vRank_mem_vRank cθ.ord hH₁θ) _ (er₀.1.app hc₀V),
          er₀.1.op_mem.mpr ⟨hc₀V, rfl⟩, cr₀.2.1⟩,
        fun x hx => er₀.1.op_mem.mpr ⟨ord_mem_vRank oH₁ (oH₁.mem_trans hκH₁ (cκ.ord.mem_trans hc₀κ hx)),
          (cr₀.2.2 x hx).symm⟩⟩
    · have hγV : γ ∈ vRank H₁ := ord_mem_vRank oH₁ hγH₁
      refine ⟨γ, hγH₁, hκγ,
        ⟨app (app p t₀) γ, trans_vRank cθ.ord _ (vRank_mem_vRank cθ.ord hH₁θ) _ (er₀.1.app hγV),
          er₀.1.op_mem.mpr ⟨hγV, rfl⟩, hγlt⟩,
        fun τ hτγ hκτ => er₀.1.op_mem.mpr ⟨ord_mem_vRank oH₁ (oH₁.mem_trans hγH₁ hτγ),
          (hbtw_fix τ hκτ hτγ).symm⟩⟩
  have hsrc : P (vRank β) κ α := (UP_emb2_88 dP hMβ hMθ ep hκMβ hαMβ).mpr himg
  obtain ⟨ξ, hξκ, hαξ, hwit⟩ := hsrc
  have hξβ : ξ ∈ β := cβ.ord.mem_trans hκβ hξκ
  obtain ⟨μ, c₀', γ', e, cξ, cμ, hξμ, ee, hfixξ, hcrit, hc₀'ξ, hξγ', hγ'μ, hγ'_lt, hbtw'⟩ :=
    hasDoubleCritRankEmbM_sound cβ hξβ hwit
  exact ⟨ξ, μ, c₀', γ', e, cξ, cμ, hξκ, hαξ, hξμ, ee, hfixξ, hcrit, hc₀'ξ, hξγ', hγ'μ, hγ'_lt, hbtw'⟩

/-! ## Section 5: Theorem 3 — Direct Pure-`ZF` Leastness Refutations (`⊢ False`) -/

/-- **Theorem 3(a) (`no_least_intI3_is_extendible`)**:
`κ` cannot be the least ordinal admitting a nontrivial internal elementary self-embedding of `V_κ`
when `ChoicelessExtendible κ` holds. -/
theorem no_least_intI3_is_extendible {κ q c : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hleast : ∀ ξ, ξ ∈ κ → ¬ ∃ q₀ c₁, IsIntElem (vRank ξ) q₀ ∧ CriticalAt q₀ c₁ ∧ c₁ ∈ ξ) :
    False := by
  have h0κ : (∅ : V) ∈ κ := he.1.mem_trans he.closedRank.omega_mem empty_mem_omega
  obtain ⟨ξ, q₀, c₁, _, hξκ, _, hq₀, _, hcrit, hc₁ξ⟩ :=
    extendible_intI3_reflects_intI3_cofinally_below_kappa he hq cqc hcκ h0κ
  exact hleast ξ hξκ ⟨q₀, c₁, hq₀, hcrit, hc₁ξ⟩

/-- **Theorem 3(b) (`no_least_double_crit_rank_emb_base_is_extendible_intI3`)**:
`κ` cannot be the least ordinal `ξ` admitting a `V_μ ≺ V_μ` (`μ > ξ`) double-critical-point
self-embedding fixing `ξ` when `ChoicelessExtendible κ + IsIntElem (vRank κ) q` holds. -/
theorem no_least_double_crit_rank_emb_base_is_extendible_intI3 {κ q c : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hleast : ∀ ξ, ξ ∈ κ → ¬ ∃ μ c₀ γ e,
      ClosedRank ξ ∧ ClosedRank μ ∧ ξ ∈ μ ∧
      Elementary (vRank μ) e ∧ app e ξ = ξ ∧
      CriticalAt e c₀ ∧ c₀ ∈ ξ ∧
      ξ ∈ γ ∧ γ ∈ μ ∧ γ ∈ app e γ ∧
      ∀ τ, ξ ∈ τ → τ ∈ γ → app e τ = τ) :
    False := by
  have h0κ : (∅ : V) ∈ κ := he.1.mem_trans he.closedRank.omega_mem empty_mem_omega
  obtain ⟨ξ, μ, c₀, γ, e, cξ, cμ, hξκ, _, hξμ, ee, hfixξ, hcrit, hc₀ξ, hξγ, hγμ, hγlt, hbtw⟩ :=
    extendible_intI3_reflects_double_crit_rank_emb_cofinally_below_kappa he hq cqc hcκ h0κ
  exact hleast ξ hξκ ⟨μ, c₀, γ, e, cξ, cμ, hξμ, ee, hfixξ, hcrit, hc₀ξ, hξγ, hγμ, hγlt, hbtw⟩

/-! ## Section 6: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.extendible_intI3_reflects_intI3_cofinally_below_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c α : V, ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ → α ∈ κ →
      ∃ ξ q₀ c₁,
        ClosedRank ξ ∧ ξ ∈ κ ∧ α ∈ ξ ∧
        IsIntElem (vRank ξ) q₀ ∧ Elementary (vRank ξ) q₀ ∧
        CriticalAt q₀ c₁ ∧ c₁ ∈ ξ :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ hακ =>
    Bk.extendible_intI3_reflects_intI3_cofinally_below_kappa he hq cqc hcκ hακ

theorem ModelsZFAxioms.extendible_intI3_reflects_double_crit_rank_emb_cofinally_below_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c α : V, ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ → α ∈ κ →
      ∃ ξ μ c₀ γ e,
        ClosedRank ξ ∧ ClosedRank μ ∧ ξ ∈ κ ∧ α ∈ ξ ∧ ξ ∈ μ ∧
        Elementary (vRank μ) e ∧ app e ξ = ξ ∧
        CriticalAt e c₀ ∧ c₀ ∈ ξ ∧
        ξ ∈ γ ∧ γ ∈ μ ∧ γ ∈ app e γ ∧
        ∀ τ, ξ ∈ τ → τ ∈ γ → app e τ = τ :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ hακ =>
    Bk.extendible_intI3_reflects_double_crit_rank_emb_cofinally_below_kappa he hq cqc hcκ hακ

theorem ModelsZFAxioms.no_least_intI3_is_extendible
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c : V, ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      (∀ ξ, ξ ∈ κ → ¬ ∃ q₀ c₁, IsIntElem (vRank ξ) q₀ ∧ CriticalAt q₀ c₁ ∧ c₁ ∈ ξ) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ he hq cqc hcκ hleast =>
    Bk.no_least_intI3_is_extendible he hq cqc hcκ hleast

theorem ModelsZFAxioms.no_least_double_crit_rank_emb_base_is_extendible_intI3
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c : V, ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      (∀ ξ, ξ ∈ κ → ¬ ∃ μ c₀ γ e,
        ClosedRank ξ ∧ ClosedRank μ ∧ ξ ∈ μ ∧
        Elementary (vRank μ) e ∧ app e ξ = ξ ∧
        CriticalAt e c₀ ∧ c₀ ∈ ξ ∧
        ξ ∈ γ ∧ γ ∈ μ ∧ γ ∈ app e γ ∧
        ∀ τ, ξ ∈ τ → τ ∈ γ → app e τ = τ) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ he hq cqc hcκ hleast =>
    Bk.no_least_double_crit_rank_emb_base_is_extendible_intI3 he hq cqc hcκ hleast

end ExtendibleIntI3CofinalBelowKappaReflectionCliff
end
end Bk
