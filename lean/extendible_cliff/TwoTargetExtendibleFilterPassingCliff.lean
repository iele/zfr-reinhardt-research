import TwoTargetExtendibleListPassingCliff

/-!
# Two-Target Extendible Filter-Passing Cliff (`Wave 65 Gen-175`, `LW-533`)

Track I of `zfr-reinhardt-research`:
Compresses `ListPassingIntI3(κ)` (quantifying over all `ω`-lists `s : ω → KW κ κ`)
down to single countably-complete proper filter avoidance `FilterPassingIntI3(κ)` —
and even further down to avoiding the **single** `TwinSeries` intersection filter
`TwinFilterPassingIntI3(κ, H₁, H₂, θ₁, θ₂, d, e)` — in pure first-order `ZF`
(**zero `AC`, zero `DC`, zero `UA`, zero `ProtoBerkeley`**).

## Core Mathematical Mechanism
For any `ω`-list `s : ω → KW κ κ` (with `Ord κ`):
- Each `app s n ∈ KW κ κ` is a countably complete ultrafilter on `κ`
  (`ultra_of_mem_KW` + `kw_omega_complete` from pure `ZF`, zero choice!).
- Therefore the canonical intersection filter
  `listInterFilter κ s := ⋂_{n ∈ ω} app s n = sep (pow κ) (fun A => ∀ n ∈ ω, A ∈ app s n)`
  is a countably complete proper filter on `κ` (`CountablyCompleteProperFilter κ`).
- For any `t`, since `movedSet t κ ⊆ κ` and each `app s n` is an ultrafilter on `κ`:
  `diff κ (movedSet t κ) ∈ listInterFilter κ s ↔ ∀ n ∈ ω, movedSet t κ ∉ app s n`.

Thus:
1. `FilterPassingIntI3 κ → ListPassingIntI3 κ` (`listPassingIntI3_of_filterPassingIntI3`).
2. `TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e → FilterPassingIntI3 κ → False`
   (`no_twoTargetExt_filterPassingIntI3`).
3. One `ClosedRank` `d : V_{θ₁} ≺ V_{θ₂}` + unbounded 1-extendible targets + `FilterPassingIntI3 κ → False`
   (`no_extendible_filterPassingIntI3`).
4. Even passing just the **single** `TwinSeries` intersection filter `listInterFilter κ s`
   directly yields `False` (`no_twoTargetExt_twinFilterPassingIntI3`).
5. All main theorems are lifted to `Bk.ModelsZFAxioms.*`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section TwoTargetExtendibleFilterPassingCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Core Definitions -/

/-- A countably complete proper filter `F` on `κ` in pure first-order `ZF`. -/
def CountablyCompleteProperFilter (κ F : V) : Prop :=
  F ⊆ pow κ ∧
  κ ∈ F ∧
  (∅ : V) ∉ F ∧
  (∀ A B : V, A ∈ F → B ⊆ κ → A ⊆ B → B ∈ F) ∧
  (∀ g : V, IsFun g (omega V) F →
    sep κ (fun x => ∀ n, n ∈ omega V → x ∈ app g n) ∈ F)

/-- The canonical intersection filter `⋂_{n ∈ ω} app s n` of an `ω`-list `s : ω → KW κ κ`. -/
def listInterFilter (κ s : V) : V :=
  sep (pow κ) (fun A => ∀ n, n ∈ omega V → A ∈ app s n)

/-- Single countably-complete proper filter avoidance axiom at `κ`:
    every countably complete proper filter `F` on `κ` contains `diff κ (movedSet t κ)`
    for some non-trivial internal elementary embedding `t : V_κ ≺ V_κ`. -/
def FilterPassingIntI3 (κ : V) : Prop :=
  ∀ F, CountablyCompleteProperFilter κ F →
    ∃ t x,
      IsIntElem (vRank κ) t ∧
      x ∈ κ ∧ app t x ≠ x ∧
      diff κ (movedSet t κ) ∈ F

/-- Sharpest single-filter axiom: only asks that the **single** `TwinSeries`
    intersection filter `listInterFilter κ s` (for `(b, s)` built from `(d, e)`)
    is passed by some non-trivial internal elementary embedding `t : V_κ ≺ V_κ`. -/
def TwinFilterPassingIntI3 (κ H₁ H₂ _θ₁ _θ₂ d e : V) : Prop :=
  ∀ b s, TwoTargetTwinSeries κ H₁ H₂ d e b s →
    ∃ t x,
      IsIntElem (vRank κ) t ∧
      x ∈ κ ∧ app t x ≠ x ∧
      diff κ (movedSet t κ) ∈ listInterFilter κ s

/-! ## Section 2: `listInterFilter` Basic Properties & Countable Completeness -/

theorem mem_listInterFilter {κ s A : V} :
    A ∈ listInterFilter κ s ↔ A ⊆ κ ∧ ∀ n, n ∈ omega V → A ∈ app s n := by
  have d : D₁ (fun A => ∀ n, n ∈ omega V → A ∈ app s n) := by definable
  unfold listInterFilter
  rw [mem_sep d, mem_pow]

/-- Passing the single intersection filter `listInterFilter κ s` is equivalent to
    avoiding every ultrafilter `app s n` (`n ∈ ω`). -/
theorem mem_listInterFilter_diff_movedSet {κ s t : V}
    (hs : IsFun s (omega V) (KW κ κ)) :
    diff κ (movedSet t κ) ∈ listInterFilter κ s ↔
      ∀ n, n ∈ omega V → movedSet t κ ∉ app s n := by
  rw [mem_listInterFilter]
  have hsub_diff : diff κ (movedSet t κ) ⊆ κ := fun _ hx => (mem_diff.mp hx).1
  constructor
  · rintro ⟨_, hall⟩ n hn
    have hu : Ultra κ (app s n) := ultra_of_mem_KW (hs.app hn)
    exact (hu.diff_iff (movedSet_sub t κ)).mp (hall n hn)
  · intro hall
    refine ⟨hsub_diff, fun n hn => ?_⟩
    have hu : Ultra κ (app s n) := ultra_of_mem_KW (hs.app hn)
    exact (hu.diff_iff (movedSet_sub t κ)).mpr (hall n hn)

/-- **Pure-`ZF` Theorem (`listInterFilter_is_countablyCompleteProperFilter`)**:
    For any ordinal `κ` and any `ω`-list `s : ω → KW κ κ`, the intersection filter
    `listInterFilter κ s = ⋂_{n ∈ ω} app s n` is a countably complete proper filter on `κ`. -/
theorem listInterFilter_is_countablyCompleteProperFilter {κ s : V}
    (oκ : Ord κ) (hs : IsFun s (omega V) (KW κ κ)) :
    CountablyCompleteProperFilter κ (listInterFilter κ s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- F ⊆ pow κ
    intro A hA
    exact mem_pow.mpr (mem_listInterFilter.mp hA).1
  · -- κ ∈ F
    rw [mem_listInterFilter]
    exact ⟨fun _ h => h, fun n hn => (ultra_of_mem_KW (hs.app hn)).full⟩
  · -- ∅ ∉ F
    intro h0
    have h0n := (mem_listInterFilter.mp h0).2 ∅ empty_mem_omega
    exact (ultra_of_mem_KW (hs.app empty_mem_omega)).not_empty h0n
  · -- Upward closed on pow κ
    intro A B hAF hBsub hAB
    rw [mem_listInterFilter]
    refine ⟨hBsub, fun n hn => ?_⟩
    have hu : Ultra κ (app s n) := ultra_of_mem_KW (hs.app hn)
    exact hu.mono ((mem_listInterFilter.mp hAF).2 n hn) hAB hBsub
  · -- Closed under countable intersections
    intro g hg
    let Iall := sep κ (fun x => ∀ m, m ∈ omega V → x ∈ app g m)
    have dI : D₁ (fun x => ∀ m, m ∈ omega V → x ∈ app g m) := by definable
    have hIsub : Iall ⊆ κ := fun _ hx => ((mem_sep dI).mp hx).1
    have hg_pow : IsFun g (omega V) (pow κ) :=
      ⟨hg.1, fun m hm => mem_pow.mpr (mem_listInterFilter.mp (hg.app hm)).1⟩
    rw [mem_listInterFilter]
    refine ⟨hIsub, fun n hn => ?_⟩
    have hsn_kw : app s n ∈ KW κ κ := hs.app hn
    have hcc : OmegaComplete κ (app s n) :=
      kw_omega_complete oκ (fun _ h => h) hsn_kw
    exact hcc g hg_pow (fun m hm => (mem_listInterFilter.mp (hg.app hm)).2 n hn)

/-! ## Section 3: Reduction & Refutation Theorems (`⊢ False` in pure `ZF`) -/

/-- `FilterPassingIntI3 κ` implies `ListPassingIntI3 κ` for any ordinal `κ`. -/
theorem listPassingIntI3_of_filterPassingIntI3 {κ : V}
    (oκ : Ord κ) (hfp : FilterPassingIntI3 κ) : ListPassingIntI3 κ := by
  intro s hs
  have hF : CountablyCompleteProperFilter κ (listInterFilter κ s) :=
    listInterFilter_is_countablyCompleteProperFilter oκ hs
  obtain ⟨t, x, ht, hxκ, hne, hdiff⟩ := hfp (listInterFilter κ s) hF
  exact ⟨t, x, ht, (mem_listInterFilter_diff_movedSet hs).mp hdiff, hxκ, hne⟩

/-- `FilterPassingIntI3 κ` implies `TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e`. -/
theorem twinFilterPassingIntI3_of_filterPassingIntI3 {κ H₁ H₂ θ₁ θ₂ d e : V}
    (oκ : Ord κ) (hfp : FilterPassingIntI3 κ) :
    TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e := by
  intro b s w
  exact hfp (listInterFilter κ s)
    (listInterFilter_is_countablyCompleteProperFilter oκ w.list)

/-- **Pure-`ZF` Theorem (`no_twoTargetExt_filterPassingIntI3`, `⊢ False`)**:
    `TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e` + `FilterPassingIntI3 κ` → `False`. -/
theorem no_twoTargetExt_filterPassingIntI3 {κ H₁ H₂ θ₁ θ₂ d e : V}
    (ht : TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e)
    (hfp : FilterPassingIntI3 κ) : False :=
  no_twoTargetExt_listPassingIntI3_auto ht (listPassingIntI3_of_filterPassingIntI3 ht.1.ord hfp)

/-- **Pure-`ZF` Corollary (`no_extendible_filterPassingIntI3`, `⊢ False`)**:
    One `ClosedRank` `d : V_{θ₁} ≺ V_{θ₂}` (`crit(d) = κ`, `app d κ = H₁`, `κ ∈ θ₁`, `H₁ ∈ θ₂`)
    + unbounded 1-extendible targets at `κ` + `FilterPassingIntI3 κ` → `False`. -/
theorem no_extendible_filterPassingIntI3 {κ H₁ θ₁ θ₂ d : V}
    (cκ : ClosedRank κ) (cH₁ : ClosedRank H₁)
    (cθ₁ : ClosedRank θ₁) (cθ₂ : ClosedRank θ₂)
    (hκθ₁ : κ ∈ θ₁) (hH₁θ₂ : H₁ ∈ θ₂)
    (ed : ElemEmb (vRank θ₁) (vRank θ₂) d) (cd : CriticalAt d κ) (hdκ : app d κ = H₁)
    (hunb : ∀ α, Ord α → ∃ H e, Ord H ∧ α ∈ H ∧
      ElemEmb (vRank (succ κ)) (vRank (succ H)) e ∧ CriticalAt e κ)
    (hfp : FilterPassingIntI3 κ) : False :=
  no_extendible_listPassingIntI3 cκ cH₁ cθ₁ cθ₂ hκθ₁ hH₁θ₂ ed cd hdκ hunb
    (listPassingIntI3_of_filterPassingIntI3 cκ.ord hfp)

private theorem isVM_tr175 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem UP_emb2_175 {p : V → V → V → Prop}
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

/-- **Sharpest Single-Filter Pure-`ZF` Theorem (`no_twoTargetExt_twinFilterPassingIntI3`, `⊢ False`)**:
    Even passing just the **single** `TwinSeries` intersection filter `listInterFilter κ s`
    (for the `(b, s)` constructed from `(d, e)`) — NOT all countably complete filters,
    NOT all `ω`-lists — directly yields `False` in pure `ZF`! -/
theorem no_twoTargetExt_twinFilterPassingIntI3 {κ H₁ H₂ θ₁ θ₂ d e : V}
    (ht : TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e)
    (htwin : TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e) : False := by
  have hb : kRankBound H₁ H₂ := ht.kRankBound
  obtain ⟨cκ, cH₁, cH₂, cθ₁, cθ₂, hκθ₁, hH₁θ₂, hH₁₂, ed, cd, hdκ, ee, ce⟩ := ht
  have oκ : Ord κ := cκ.ord
  have oH₁ : Ord H₁ := cH₁.ord
  have oH₂ : Ord H₂ := cH₂.ord
  have hM₁ : IsVModel (vRank θ₁) := Or.inl ⟨θ₁, cθ₁, rfl⟩
  have hM₂ : IsVModel (vRank θ₂) := Or.inl ⟨θ₂, cθ₂, rfl⟩
  have hMH₂ : IsVModel (vRank H₂) := Or.inl ⟨H₂, cH₂, rfl⟩
  have htr₁ : TransSet (vRank θ₁) := trans_vRank cθ₁.ord
  have htr₂ : TransSet (vRank θ₂) := trans_vRank cθ₂.ord
  have htrH₂ : TransSet (vRank H₂) := trans_vRank oH₂
  -- Step 1: Build the TwinSeries (b, s)
  obtain ⟨b, s, w⟩ := twoTargetExt_build_twinSeries
    ⟨cκ, cH₁, cH₂, cθ₁, cθ₂, hκθ₁, hH₁θ₂, hH₁₂, ed, cd, hdκ, ee, ce⟩ hb
  -- Step 2: Apply TwinFilterPassingIntI3 to this single (b, s) and unpack filter membership
  obtain ⟨t_wit, x_wit, ht_wit, hx_wit, hne_wit, hdiff_wit⟩ := htwin b s w
  have hpass_wit : ∀ n, n ∈ omega V → movedSet t_wit κ ∉ app s n :=
    (mem_listInterFilter_diff_movedSet w.list).mp hdiff_wit
  -- Find the least ordinal x₀ ∈ κ moved by some internal elementary embedding passing s
  let MovS : V → Prop := fun x =>
    ∃ t, IsIntElem (vRank κ) t ∧ (∀ n, n ∈ omega V → movedSet t κ ∉ app s n) ∧ app t x ≠ x
  have dMovS : D₁ MovS := by unfold MovS; definable
  let X := sep κ MovS
  have hx_X : x_wit ∈ X := (mem_sep dMovS).mpr ⟨hx_wit, t_wit, ht_wit, hpass_wit, hne_wit⟩
  obtain ⟨x₀, hx₀_X, hx₀_min⟩ := oκ.minimal (fun _ h => ((mem_sep dMovS).mp h).1) (neEmpty_of_mem hx_X)
  obtain ⟨hx₀κ, t₀, ht₀, hpass₀, hne₀⟩ := (mem_sep dMovS).mp hx₀_X
  have hx₀_least : ∀ y, y ∈ x₀ → ∀ t, IsIntElem (vRank κ) t →
      (∀ n, n ∈ omega V → movedSet t κ ∉ app s n) → app t y = y := by
    intro y hyx t ht hp
    apply Classical.byContradiction; intro hne
    have hy_X : y ∈ X := (mem_sep dMovS).mpr ⟨oκ.1 x₀ hx₀κ y hyx, t, ht, hp, hne⟩
    exact mem_not_self y (hx₀_min y hy_X y hyx)
  -- Step 3: Push t₀ across e to r := app e t₀ : Elementary (vRank H₂)
  have h0κ : (∅ : V) ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem empty_mem_omega)
  have et₀ : Elementary (vRank κ) t₀ := ht₀.toElementary h0κ
  let r := app e t₀
  have er : Elementary (vRank H₂) r := oneExtendible_push_elementary oκ oH₂ ee ce et₀
  have hprops_e := OneExtendible.props oκ oH₂ ee ce
  have heκ : app e κ = H₂ := hprops_e.1
  -- Step 4: r fixes every seed app b n ∈ H₂
  have hmv_eq : app e (movedSet t₀ κ) = movedSet r H₂ := by
    have hMκs : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
    have hMH₂s : IsVModel (vRank (succ H₂)) := Or.inr ⟨H₂, cH₂, rfl⟩
    have ht₀_Vsκ : t₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨u, hu, rfl⟩ := et₀.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (et₀.1.app hu)
    have hmv_Vsκ : movedSet t₀ κ ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (movedSet_sub t₀ κ z hz)
    have hκ_Vsκ : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
    have hH₂_VsH₂ : H₂ ∈ vRank (succ H₂) := ord_mem_vRank oH₂.succ (self_mem_succ H₂)
    have h1 := (UP.emb3 (UP.isMovedSetM UT.last.old.old UT.last.old .last)
      hMκs hMH₂s ee ht₀_Vsκ hκ_Vsκ hmv_Vsκ).mp
      ((isMovedSetM_iff hMκs ht₀_Vsκ hκ_Vsκ hmv_Vsκ et₀.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl)
    rw [heκ] at h1
    exact (isMovedSetM_iff hMH₂s (ee.1.app ht₀_Vsκ) hH₂_VsH₂ (ee.1.app hmv_Vsκ) er.1
      (fun _ h => ord_mem_vRank oH₂ h)).mp h1
  have hfixes_seeds : ∀ n, n ∈ omega V → app r (app b n) = app b n := by
    intro n hn
    have ibn : app b n ∈ H₂ := w.bounded n hn
    rcases ((er.vRank_props cH₂).1 (app b n) ibn).2 with hfix | hlt
    · exact hfix.symm
    · exfalso
      apply hpass₀ n hn
      rw [w.derived n hn, mem_trace]
      exact ⟨movedSet_sub t₀ κ, hmv_eq.symm ▸ mem_movedSet.mpr ⟨ibn, hlt⟩⟩
  have hfixH₁ : app r H₁ = H₁ := by
    have h := hfixes_seeds ∅ empty_mem_omega
    rwa [w.start] at h
  -- Step 5: Compute app d s ∈ vRank H₂ and prove IsFun (app d s) (omega V) (KW H₁ H₁)
  have hcl₁ := vRank_limit_closed cθ₁.ord cθ₁.omega_mem cθ₁.limit
  have hcl₂ := vRank_limit_closed cθ₂.ord cθ₂.omega_mem cθ₂.limit
  have hκM₁ : κ ∈ vRank θ₁ := ord_mem_vRank cθ₁.ord hκθ₁
  have hH₁M₂ : H₁ ∈ vRank θ₂ := ord_mem_vRank cθ₂.ord hH₁θ₂
  have hωM₁ : omega V ∈ vRank θ₁ := ord_mem_vRank cθ₁.ord cθ₁.omega_mem
  have hωM₂ : omega V ∈ vRank θ₂ := ord_mem_vRank cθ₂.ord cθ₂.omega_mem
  have hKWκM₁ : KW κ κ ∈ vRank θ₁ := hcl₁.2.2.2.2 (hcl₁.2.2.2.1 (hcl₁.2.2.2.1 hκM₁)) (KW_sub κ κ)
  have hKWH₁M₂ : KW H₁ H₁ ∈ vRank θ₂ := hcl₂.2.2.2.2 (hcl₂.2.2.2.1 (hcl₂.2.2.2.1 hH₁M₂)) (KW_sub H₁ H₁)
  have hsM₁ : s ∈ vRank θ₁ :=
    htr₁ _ (vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit hωM₁ hKWκM₁) s (mem_funcs.mpr w.list)
  have hd_ω : app d (omega V) = omega V :=
    (UP.emb1 (p := fun _ z => z = omega V) (UP.isOmega isVM_tr175 .last) hM₁ hM₂ ed hωM₁).mp rfl
  have hd_KW : app d (KW κ κ) = KW H₁ H₁ := by
    have h1 := (UP.emb3 (UP.isKWM_v UT.last.old.old UT.last.old .last)
      hM₁ hM₂ ed hκM₁ hκM₁ hKWκM₁).mp
      ((isKWM_v_iff htr₁ hκM₁ hκM₁ (hcl₁.2.2.2.1 hκM₁) (hcl₁.2.2.2.1 (hcl₁.2.2.2.1 hκM₁))
        (vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit hκM₁ hκM₁)
        (hcl₁.2.2.2.1 (vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit hκM₁ hκM₁))
        (vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit
          (vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit hκM₁ hκM₁) hκM₁)
        hKWκM₁).mpr rfl)
    rw [hdκ] at h1
    exact (isKWM_v_iff htr₂ hH₁M₂ hH₁M₂ (hcl₂.2.2.2.1 hH₁M₂) (hcl₂.2.2.2.1 (hcl₂.2.2.2.1 hH₁M₂))
      (vRank_limit_funcs cθ₂.ord cθ₂.omega_mem cθ₂.limit hH₁M₂ hH₁M₂)
      (hcl₂.2.2.2.1 (vRank_limit_funcs cθ₂.ord cθ₂.omega_mem cθ₂.limit hH₁M₂ hH₁M₂))
      (vRank_limit_funcs cθ₂.ord cθ₂.omega_mem cθ₂.limit
        (vRank_limit_funcs cθ₂.ord cθ₂.omega_mem cθ₂.limit hH₁M₂ hH₁M₂) hH₁M₂)
      (ed.1.app hKWκM₁)).mp h1
  have hds_fun : IsFun (app d s) (omega V) (KW H₁ H₁) := by
    have h := (UP.emb3 (UP.isFunM UT.last.old.old UT.last.old .last)
      hM₁ hM₂ ed hsM₁ hωM₁ hKWκM₁).mp (isFunM_iff_isFun.mpr w.list)
    rw [hd_ω, hd_KW] at h
    exact isFunM_iff_isFun.mp h
  have hds_val : ∀ n, n ∈ omega V → app (app d s) n = app d (app s n) := by
    intro n hn
    have hnκ : n ∈ κ := oκ.mem_trans cκ.omega_mem hn
    have hnM₁ : n ∈ vRank θ₁ := htr₁ _ hωM₁ n hn
    have hsnM₁ : app s n ∈ vRank θ₁ := htr₁ _ hKWκM₁ _ (w.list.app hn)
    have hop := (UP.emb3 (p := fun _ a b c => op a b ∈ c)
      (UP.opMem isVM_tr175 UT.last.old.old UT.last.old .last)
      hM₁ hM₂ ed hnM₁ hsnM₁ hsM₁).mp (w.list.op_mem.mpr ⟨hn, rfl⟩)
    rw [cd.2.2 n hnκ] at hop
    exact (hds_fun.op_mem.mp hop).2.symm
  -- Step 6: r fixes app d (app s n) for every n ∈ ω
  have hfix_ds_val : ∀ n, n ∈ omega V → app r (app d (app s n)) = app d (app s n) := by
    intro n hn
    have hsn_kw : app s n ∈ KW κ κ := w.list.app hn
    have hdsn_kw : app d (app s n) ∈ KW H₁ H₁ :=
      closedV_emb_mem_KW cθ₁ cθ₂ hκθ₁ hH₁θ₂ ed hdκ hsn_kw
    have hρH₂ : app (kRank H₁ H₁) (app d (app s n)) ∈ H₂ := hb _ hdsn_kw
    have hcomm := elementary_kRank_comm_of_fix cH₁ cH₂ hH₁₂ er hfixH₁ hdsn_kw hρH₂
    have hr_fix_b : app r (app (kRank H₁ H₁) (app d (app s n))) =
        app (kRank H₁ H₁) (app d (app s n)) := by
      rw [← w.step n hn]
      exact hfixes_seeds (succ n) (succ_mem_omega hn)
    have heq_rk : app (kRank H₁ H₁) (app r (app d (app s n))) =
        app (kRank H₁ H₁) (app d (app s n)) := hcomm.symm.trans hr_fix_b
    obtain ⟨hlaws, hrdsn_kw⟩ := elementary_moveLaws_of_fix_kappa cH₁ cH₂ hH₁₂ er hfixH₁ hdsn_kw
    exact fixed_of_rank_eq oH₁ (cH₁.thin.kwf oH₁) hlaws hdsn_kw hrdsn_kw heq_rk
  -- Step 7: Therefore r fixes app d s
  have hclH₂ := vRank_limit_closed oH₂ cH₂.omega_mem cH₂.limit
  have hH₁M : H₁ ∈ vRank H₂ := ord_mem_vRank oH₂ hH₁₂
  have hωMH₂ : omega V ∈ vRank H₂ := ord_mem_vRank oH₂ cH₂.omega_mem
  have hKWH₁MH₂ : KW H₁ H₁ ∈ vRank H₂ := hclH₂.2.2.2.2 (hclH₂.2.2.2.1 (hclH₂.2.2.2.1 hH₁M)) (KW_sub H₁ H₁)
  have hds_MH₂ : app d s ∈ vRank H₂ :=
    htrH₂ _ (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hωMH₂ hKWH₁MH₂) _ (mem_funcs.mpr hds_fun)
  have hr_ω : app r (omega V) = omega V :=
    (UP.emb1 (p := fun _ z => z = omega V) (UP.isOmega isVM_tr175 .last) hMH₂ hMH₂ er.toElemEmb hωMH₂).mp rfl
  have hr_KW : app r (KW H₁ H₁) = KW H₁ H₁ := by
    have h1 := (UP.emb3 (UP.isKWM_v UT.last.old.old UT.last.old .last)
      hMH₂ hMH₂ er.toElemEmb hH₁M hH₁M hKWH₁MH₂).mp
      ((isKWM_v_iff htrH₂ hH₁M hH₁M (hclH₂.2.2.2.1 hH₁M) (hclH₂.2.2.2.1 (hclH₂.2.2.2.1 hH₁M))
        (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M)
        (hclH₂.2.2.2.1 (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M))
        (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit
          (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M) hH₁M)
        hKWH₁MH₂).mpr rfl)
    rw [hfixH₁] at h1
    exact (isKWM_v_iff htrH₂ hH₁M hH₁M (hclH₂.2.2.2.1 hH₁M) (hclH₂.2.2.2.1 (hclH₂.2.2.2.1 hH₁M))
      (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M)
      (hclH₂.2.2.2.1 (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M))
      (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit
        (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M) hH₁M)
      (er.1.app hKWH₁MH₂)).mp h1
  have hrds_fun : IsFun (app r (app d s)) (omega V) (KW H₁ H₁) := by
    have h := (UP.emb3 (UP.isFunM UT.last.old.old UT.last.old .last)
      hMH₂ hMH₂ er.toElemEmb hds_MH₂ hωMH₂ hKWH₁MH₂).mp (isFunM_iff_isFun.mpr hds_fun)
    rw [hr_ω, hr_KW] at h
    exact isFunM_iff_isFun.mp h
  have hfix_ds : app r (app d s) = app d s := by
    have hval_eq : ∀ n, n ∈ omega V → app (app r (app d s)) n = app (app d s) n := by
      intro n hn
      have hnM : n ∈ vRank H₂ := htrH₂ _ hωMH₂ n hn
      have hvalM : app (app d s) n ∈ vRank H₂ := htrH₂ _ hKWH₁MH₂ _ (hds_fun.app hn)
      have hop := (UP.emb3 (p := fun _ a b c => op a b ∈ c)
        (UP.opMem isVM_tr175 UT.last.old.old UT.last.old .last)
        hMH₂ hMH₂ er.toElemEmb hnM hvalM hds_MH₂).mp (hds_fun.op_mem.mpr ⟨hn, rfl⟩)
      have hfix_n : app r n = n := by
        have h0M : (∅ : V) ∈ vRank H₂ := htrH₂ _ hωMH₂ ∅ empty_mem_omega
        have hr0 : app r ∅ = ∅ :=
          (UP.emb1 (p := fun _ z => z = ∅) (UP.isEmpty isVM_tr175 .last) hMH₂ hMH₂ er.toElemEmb h0M).mp rfl
        have hr_succ : ∀ k, k ∈ omega V → app r (succ k) = succ (app r k) := fun k hk => by
          have hkM : k ∈ vRank H₂ := htrH₂ _ hωMH₂ k hk
          have hskM : succ k ∈ vRank H₂ := htrH₂ _ hωMH₂ _ (succ_mem_omega hk)
          exact (UP_emb2_175 (p := fun _ a b => b = succ a)
            (UP.isSucc isVM_tr175 UT.last.old .last) hMH₂ hMH₂ er.toElemEmb hkM hskM).mp rfl
        exact omega_fixed (p := app r) (by definable) hr0 hr_succ n hn
      rw [hfix_n, hds_val n hn, hfix_ds_val n hn, ← hds_val n hn] at hop
      exact (hrds_fun.op_mem.mp hop).2.symm
    apply ext; intro z
    rw [hrds_fun.1, hds_fun.1, mem_graph (by definable), mem_graph (by definable), ← hds_fun.1]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, by rw [hval_eq n hn]⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, by rw [hval_eq n hn]⟩
  -- Step 8: Transport PLeastPass from (κ, s, x₀) via d to (H₁, app d s, x₀) in V_{θ₂},
  --         move into V_{H₂}, and apply r : Elementary (vRank H₂) to deduce app r x₀ = x₀
  have hsrc_θ₁ : PLeastPass (vRank θ₁) κ s x₀ :=
    (pLeastPass_iff cκ cθ₁ hκθ₁ w.list).mpr ⟨hx₀κ, ⟨t₀, ht₀, hpass₀, hne₀⟩, hx₀_least⟩
  have hx₀M₁ : x₀ ∈ vRank θ₁ := ord_mem_vRank cθ₁.ord (cθ₁.ord.mem_trans hκθ₁ hx₀κ)
  have himg_θ₂ : PLeastPass (vRank θ₂) H₁ (app d s) x₀ := by
    have h := (UP.emb3 (UP.pLeastPass UT.last.old.old UT.last.old .last)
      hM₁ hM₂ ed hκM₁ hsM₁ hx₀M₁).mp hsrc_θ₁
    rwa [hdκ, cd.2.2 x₀ hx₀κ] at h
  have houter_H₁ := (pLeastPass_iff cH₁ cθ₂ hH₁θ₂ hds_fun).mp himg_θ₂
  have hsrc_H₂ : PLeastPass (vRank H₂) H₁ (app d s) x₀ :=
    (pLeastPass_iff cH₁ cH₂ hH₁₂ hds_fun).mpr houter_H₁
  have hx₀M₂ : x₀ ∈ vRank H₂ := ord_mem_vRank oH₂ (oH₂.mem_trans hH₁₂ houter_H₁.1)
  have himg_H₂ : PLeastPass (vRank H₂) H₁ (app d s) (app r x₀) := by
    have h := (UP.emb3 (UP.pLeastPass UT.last.old.old UT.last.old .last)
      hMH₂ hMH₂ er.toElemEmb hH₁M hds_MH₂ hx₀M₂).mp hsrc_H₂
    rwa [hfixH₁, hfix_ds] at h
  have hrx₀_outer := (pLeastPass_iff cH₁ cH₂ hH₁₂ hds_fun).mp himg_H₂
  have hrx₀_eq : app r x₀ = x₀ := by
    rcases (oH₁.mem houter_H₁.1).trichotomy (oH₁.mem hrx₀_outer.1) with hlt | heq | hgt
    · obtain ⟨t, ht, hp, hne⟩ := houter_H₁.2.1
      exact (hne (hrx₀_outer.2.2 x₀ hlt t ht hp)).elim
    · exact heq.symm
    · obtain ⟨t, ht, hp, hne⟩ := hrx₀_outer.2.1
      exact (hne (houter_H₁.2.2 (app r x₀) hgt t ht hp)).elim
  -- Step 9: Contradict app t₀ x₀ ≠ x₀ via agreement of r = app e t₀ with t₀ on V_κ
  have hagree : app r x₀ = app t₀ x₀ := by
    have hMκs : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
    have hMH₂s : IsVModel (vRank (succ H₂)) := Or.inr ⟨H₂, cH₂, rfl⟩
    have ht₀_Vsκ : t₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨u, hu, rfl⟩ := et₀.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (et₀.1.app hu)
    have hx₀_Vκ : x₀ ∈ vRank κ := ord_mem_vRank oκ hx₀κ
    have hx₀_Vsκ : x₀ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (mem_succ.mpr (.inl hx₀κ))
    have htx₀_Vκ : app t₀ x₀ ∈ vRank κ := et₀.1.app hx₀_Vκ
    have htx₀_Vsκ : app t₀ x₀ ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) _ htx₀_Vκ
    have hop := (UP.emb3 (p := fun _ a b c => op a b ∈ c)
      (UP.opMem isVM_tr175 UT.last.old.old UT.last.old .last)
      hMκs hMH₂s ee hx₀_Vsκ htx₀_Vsκ ht₀_Vsκ).mp (et₀.1.op_mem.mpr ⟨hx₀_Vκ, rfl⟩)
    rw [hprops_e.2.2.1 x₀ hx₀_Vκ, hprops_e.2.2.1 (app t₀ x₀) htx₀_Vκ] at hop
    exact (er.1.op_mem.mp hop).2.symm
  exact hne₀ (hagree.symm.trans hrx₀_eq)

/-! ## Section 4: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.listInterFilter_is_countablyCompleteProperFilter
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ s : V, Ord κ → IsFun s (omega V) (KW κ κ) →
      CountablyCompleteProperFilter κ (listInterFilter κ s) :=
  letI := m.modelsZF.interface
  fun _ _ oκ hs => Bk.listInterFilter_is_countablyCompleteProperFilter oκ hs

theorem ModelsZFAxioms.listPassingIntI3_of_filterPassingIntI3
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V, Ord κ → FilterPassingIntI3 κ → ListPassingIntI3 κ :=
  letI := m.modelsZF.interface
  fun _ oκ hfp => Bk.listPassingIntI3_of_filterPassingIntI3 oκ hfp

theorem ModelsZFAxioms.no_twoTargetExt_filterPassingIntI3
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ H₂ θ₁ θ₂ d e : V,
      TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e → FilterPassingIntI3 κ → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ ht hfp => Bk.no_twoTargetExt_filterPassingIntI3 ht hfp

theorem ModelsZFAxioms.no_extendible_filterPassingIntI3
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ θ₁ θ₂ d : V,
      ClosedRank κ → ClosedRank H₁ → ClosedRank θ₁ → ClosedRank θ₂ →
      κ ∈ θ₁ → H₁ ∈ θ₂ →
      ElemEmb (vRank θ₁) (vRank θ₂) d → CriticalAt d κ → app d κ = H₁ →
      (∀ α, Ord α → ∃ H e, Ord H ∧ α ∈ H ∧
        ElemEmb (vRank (succ κ)) (vRank (succ H)) e ∧ CriticalAt e κ) →
      FilterPassingIntI3 κ → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ cκ cH₁ cθ₁ cθ₂ hκθ₁ hH₁θ₂ ed cd hdκ hunb hfp =>
    Bk.no_extendible_filterPassingIntI3 cκ cH₁ cθ₁ cθ₂ hκθ₁ hH₁θ₂ ed cd hdκ hunb hfp

theorem ModelsZFAxioms.no_twoTargetExt_twinFilterPassingIntI3
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ H₂ θ₁ θ₂ d e : V,
      TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e →
      TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ ht htwin => Bk.no_twoTargetExt_twinFilterPassingIntI3 ht htwin

end TwoTargetExtendibleFilterPassingCliff
end
end Bk
