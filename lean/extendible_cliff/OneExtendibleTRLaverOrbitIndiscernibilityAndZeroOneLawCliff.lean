import OneExtendibleTRLaverTailDescentAndNoFixedOrbitSubsetCliff

/-!
# Pure-`ZF` Wave 107: Single `1-ext(κ, H, p)` Witness Exact 0-1 Indiscernibility Law on Laver
# Orbits `ImE, ImL, ImM, ImD`, Monochromaticity Under Every `r₀`-Fixed `ω`-Coloring, & No
# `r₀`-Fixed Injection into `ω` Cliff!
(`Wave 107 Gen-217`, `Track XLV`, `LW-659` — Historic `150`th Structural Audit Milestone)

58th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRLaverOrbitIndiscernibilityAndZeroOneLawCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`σ_ω := sigmaOPlusOmega σ_O`, `σ_sq := sigmaOPlusOmegaSq σ_O`,
`e₀ := graph (vRank σ_O) (app r₀)`, `eSeq := iterOrdSeq r₀ e₀`,
`δ*` be the least ordinal in `σ_O` with `κ ⊆ δ* ∧ app r₀ δ* ≠ δ*`,
`dSeq := iterOrdSeq r₀ δ*`,
`L₀ := graph (vRank σ_ω) (app r₀)`, `LSeq := iterOrdSeq r₀ L₀`,
`M₀ := graph (vRank σ_sq) (app r₀)`, and `MSeq := iterOrdSeq r₀ M₀`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_laver_orbit_r0_fixed_zero_one_law`** &
   **`no_1extendible_intI3_with_r0_fixed_set_splitting_laver_orbit`** (Theorem 1):
   For every `r₀`-fixed set `A ∈ vRank H` (`app r₀ A = A`) and every `n ∈ omega V`:
   `(app eSeq n ∈ A ↔ app eSeq ∅ ∈ A) ∧ (app dSeq n ∈ A ↔ app dSeq ∅ ∈ A) ∧
    (app LSeq n ∈ A ↔ app LSeq ∅ ∈ A) ∧ (app MSeq n ∈ A ↔ app MSeq ∅ ∈ A)`.
   Hence NO `r₀`-fixed set `A ∈ vRank H` can split ANY two members of `eSeq`, `dSeq`,
   `LSeq`, or `MSeq` (`⊢ False`).
2. **`oneExtendible_intI3_r0_fixed_omega_coloring_constant_on_laver_orbits`** &
   **`no_1extendible_intI3_with_r0_fixed_omega_coloring_separating_laver_orbit`** (Theorem 2):
   Every `r₀`-fixed function `col ∈ vRank H` (`app r₀ col = col`) mapping:
   - `vRank (succ σ_O) → omega V` is constant on `eSeq` (`app col (app eSeq n) = app col (app eSeq ∅)`),
   - `σ_O → omega V` is constant on `dSeq` (`app col (app dSeq n) = app col (app dSeq ∅)`),
   - `vRank σ_sq → omega V` is constant on `LSeq` (`app col (app LSeq n) = app col (app LSeq ∅)`).
   Hence NO such `r₀`-fixed `ω`-coloring can assign distinct colors to ANY two iterates (`⊢ False`).
3. **`no_1extendible_intI3_with_r0_fixed_injection_from_laver_orbit_to_omega`** (Theorem 3, `⊢ False`):
   Using pairwise distinctness `app eSeq ∅ ≠ app eSeq (succ ∅)`,
   `app dSeq ∅ ≠ app dSeq (succ ∅)`, and `app LSeq ∅ ≠ app LSeq (succ ∅)`,
   NO `r₀`-fixed function `col : vRank (succ σ_O) → omega V` (resp. `σ_O → omega V`,
   `vRank σ_sq → omega V`) can be injective on `eSeq` (resp. `dSeq`, `LSeq`).
4. **`Bk.ModelsZFAxioms.*` lifts** for all five public theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRLaverOrbitIndiscernibilityAndZeroOneLawCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementary-Embedding & Relativization Helpers over `vRank H` -/

private theorem isVM_tr217 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_217 {p : V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more (fun M i => p M i.2))
    {H r x : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) :
    p (vRank H) x ↔ p (vRank H) (app r x) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more) v := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have h1 := hφ _ hMH ((), x) ((InM.nil _ ()).more hx)
  have h2 := hφ _ hMH ((), app r x) ((InM.nil _ ()).more (er.1.app hx))
  have h3 := er.2 φ (fun _ => x) (fun _ => hx)
  exact h1.symm.trans (h3.trans h2)

private theorem up_emb2_217 {p : V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more (fun M i => p M i.1.2 i.2))
    {H r x y : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    p (vRank H) x y ↔ p (vRank H) (app r x) (app r y) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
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
  have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more) (((), x), y) :=
    ((InM.nil _ ()).more hx).more hy
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more) (((), app r x), app r y) :=
    ((InM.nil _ ()).more (er.1.app hx)).more (er.1.app hy)
  have hvM : ∀ k, v (((), x), y) k ∈ vRank H := fun k =>
    match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy
  have h3 := er.2 φ (v (((), x), y)) hvM
  have hfun : (fun k => app r (v (((), x), y) k)) = v (((), app r x), app r y) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem up_emb3_217 {p : V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more (fun M i => p M i.1.1.2 i.1.2 i.2))
    {H r x y z : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hz : z ∈ vRank H) :
    p (vRank H) x y z ↔ p (vRank H) (app r x) (app r y) (app r z) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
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
  have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more.more) ((((), x), y), z) :=
    (((InM.nil _ ()).more hx).more hy).more hz
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more) ((((), app r x), app r y), app r z) :=
    (((InM.nil _ ()).more (er.1.app hx)).more (er.1.app hy)).more (er.1.app hz)
  have hvM : ∀ k, v ((((), x), y), z) k ∈ vRank H := fun k =>
    match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz
  have h3 := er.2 φ (v ((((), x), y), z)) hvM
  have hfun : (fun k => app r (v ((((), x), y), z) k)) = v ((((), app r x), app r y), app r z) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem elem_fixes_empty_217 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_217 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_217 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_217 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_217 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_217 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_217 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_217 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_217 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_217 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_217 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr217 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_217
      (p := fun M w => ∀ x, x ∈ w →
        (∀ z, z ∈ M → z ∉ x) ∨
        ∃ y, y ∈ M ∧ y ∈ w ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y))
      dp cH er hwM).mp fun x hx => by
        rcases omega_zero_or_succ hx with rfl | ⟨y, hy, rfl⟩
        · exact Or.inl fun z _ => not_mem_empty z
        · exact Or.inr ⟨y, hTH _ hwM _ hy, hy, fun z _ => mem_succ⟩
    intro x hx
    rcases hrw x hx with h0 | ⟨y, hyM, hyw, heq⟩
    · left; exact h0
    · right
      refine ⟨y, hyw, ext fun z => ⟨fun hz => mem_succ.mpr
        ((heq z (hTH _ (hTH _ (er.1.app hwM) x hx) z hz)).mp hz), fun hz => ?_⟩⟩
      have hzM : z ∈ vRank H := by
        rcases mem_succ.mp hz with h' | rfl
        · exact hTH _ hyM z h'
        · exact hyM
      exact (heq z hzM).mpr (mem_succ.mp hz)
  rcases hord_rw.trichotomy ord_omega with hlt | heq | hgt
  · exact (mem_not_self _ (hsub1 _ hlt)).elim
  · exact heq
  · exfalso
    let S := sep (app r (omega V)) (fun x => x ∉ omega V)
    have hSne : S ≠ ∅ := fun h => by
      have : omega V ∈ S := (mem_sep (by definable)).mpr ⟨hgt, mem_not_self _⟩
      exact not_mem_empty _ (h ▸ this)
    obtain ⟨m, hmS, hmin⟩ := foundation hSne
    obtain ⟨hmw, hm_not⟩ := (mem_sep (by definable)).mp hmS
    rcases hlim_rw m hmw with h0 | ⟨y, hyw, rfl⟩
    · have hm0 : m = ∅ := ext fun z =>
        ⟨fun hz => (h0 z (hTH _ (hTH _ (er.1.app hwM) m hmw) z hz) hz).elim,
         fun hz => (not_mem_empty z hz).elim⟩
      exact hm_not (hm0 ▸ empty_mem_omega)
    · have hy_in : y ∈ omega V := Classical.byContradiction fun hy_not =>
        hmin y (self_mem_succ y) ((mem_sep (by definable)).mpr ⟨hyw, hy_not⟩)
      exact hm_not (succ_mem_omega hy_in)

private theorem elem_app_eq_217 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_217 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem isVM_tr217 UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_217 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem isVM_tr217 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_ord_self_sub_217 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hαH : α ∈ H) :
    α ⊆ app r α := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine oH.induction (fun β => β ⊆ app r β) (by definable) ?_ α hαH
  intro β hβH ih γ hγβ
  have oβ : Ord β := oH.mem hβH
  have hγH : γ ∈ H := oH.mem_trans hβH hγβ
  have hγ_le : γ ⊆ app r γ := ih γ hγβ
  have hγM : γ ∈ vRank H := ord_mem_vRank oH hγH
  have hβM : β ∈ vRank H := ord_mem_vRank oH hβH
  have hrγ_lt : app r γ ∈ app r β :=
    (er.toElemEmb.preserves hγM hβM).mp hγβ
  have o_rβ : Ord (app r β) :=
    (isOrdM_iff hTH (er.1.app hβM)).mp <|
      (up_emb1_217 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
        cH er hβM).mp ((isOrdM_iff hTH hβM).mpr oβ)
  have oγ : Ord γ := oH.mem hγH
  have o_rγ : Ord (app r γ) := o_rβ.mem hrγ_lt
  rcases oγ.trichotomy o_rγ with h | h | h
  · exact o_rβ.1 _ hrγ_lt _ h
  · rwa [h]
  · exact (mem_not_self _ (hγ_le _ h)).elim

private theorem elem_inj_217 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (heq : app r x = app r y) : x = y :=
  (up_emb2_217 (p := fun _ a b => a = b) (UP.eq UT.last.old .last) cH er hx hy).mpr heq

private theorem elem_op_mem_iff_217 {H r x y f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hf : f ∈ vRank H) :
    op x y ∈ f ↔ op (app r x) (app r y) ∈ app r f :=
  up_emb3_217 (p := fun _ x' y' f' => op x' y' ∈ f')
    (UP.opMem isVM_tr217 UT.last.old.old UT.last.old .last) cH er hx hy hf

private theorem elementary_restrict_fixed_rank_217 {H r lam : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (olam : Ord lam) (hlamH : lam ∈ H) (hfix : app r lam = lam) :
    let r' := graph (vRank lam) (app r)
    IsFun r' (vRank lam) (vRank lam) ∧
    (∀ x, x ∈ vRank lam → app r' x = app r x) ∧
    app r (vRank lam) = vRank lam := by
  intro r'
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hM : TransSet (vRank H) := trans_vRank cH.ord
  have hlamM : lam ∈ vRank H := ord_mem_vRank cH.ord hlamH
  have hVlamM : vRank lam ∈ vRank H := vRank_mem_vRank cH.ord hlamH
  have hr_Vlam : app r (vRank lam) = vRank lam := by
    have h1 := (up_emb2_217 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
      ((isVRankM_iff hMH olam hlamM hVlamM).mpr rfl)
    rw [hfix] at h1
    exact (isVRankM_iff hMH olam (hfix ▸ er.1.app hlamM) (er.1.app hVlamM)).mp h1
  have hr'_fun : IsFun r' (vRank lam) (vRank lam) := by
    refine isFun_graph (by definable) fun x hx => ?_
    have hxM : x ∈ vRank H := hM _ hVlamM x hx
    have hmem : app r x ∈ app r (vRank lam) := (er.toElemEmb.preserves hxM hVlamM).mp hx
    rwa [hr_Vlam] at hmem
  exact ⟨hr'_fun, fun _ hx => app_graph (by definable) hx, hr_Vlam⟩

private theorem isFun_iter_on_fixed_set_217 {H r X e₀ : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hXM : X ∈ vRank H) (hXfix : app r X = X)
    (he₀M : e₀ ∈ vRank H) (he₀F : IsFun e₀ X X) :
    let eSeq := iterOrdSeq r e₀
    ∀ n, n ∈ omega V → app eSeq n ∈ vRank H ∧ IsFun (app eSeq n) X X := by
  intro eSeq
  have dr : T₁ (app r) := by definable
  have he_zero : app eSeq ∅ = e₀ := by unfold eSeq iterOrdSeq; rw [omegaRec_zero dr]
  have he_succ : ∀ n, n ∈ omega V → app eSeq (succ n) = app r (app eSeq n) := fun n hn => by
    unfold eSeq iterOrdSeq; rw [omegaRec_succ dr hn]
  refine omega_induction (fun n => app eSeq n ∈ vRank H ∧ IsFun (app eSeq n) X X)
    (by unfold eSeq iterOrdSeq; definable)
    ⟨he_zero ▸ he₀M, he_zero ▸ he₀F⟩ ?_
  intro n hn ⟨henM, henF⟩
  have hmem : app eSeq (succ n) ∈ vRank H := by rw [he_succ n hn]; exact er.1.app henM
  have hfun : IsFun (app eSeq (succ n)) X X := by
    rw [he_succ n hn]
    have hsrc : IsFunM (vRank H) (app eSeq n) X X :=
      (isFunM_iff (M := vRank H) (f := app eSeq n) (A := X) (B := X)).mpr
        ⟨fun z hz => by
            rw [henF.1] at hz
            obtain ⟨a, ha, rfl⟩ := (mem_graph (by definable)).mp hz
            exact ⟨a, ha, app (app eSeq n) a, henF.app ha, rfl⟩,
         fun a ha => ⟨app (app eSeq n) a, henF.app ha, henF.op_mem.mpr ⟨ha, rfl⟩,
            fun b' _ hb' => (henF.op_mem.mp hb').2⟩⟩
    have h := (up_emb2_217 (p := fun M f' X' => IsFunM M f' X' X')
      (UP.isFunM UT.last.old .last .last) cH er henM hXM).mp hsrc
    rw [hXfix] at h
    obtain ⟨hpair, htot⟩ := (isFunM_iff (M := vRank H) (f := app r (app eSeq n)) (A := X) (B := X)).mp h
    have happ_eq : ∀ a, a ∈ X → ∀ b, b ∈ X → op a b ∈ app r (app eSeq n) →
        app (app r (app eSeq n)) a = b := fun a ha b hb hab => by
      obtain ⟨b₀, hb₀, hmem₀, huniq₀⟩ := htot a ha
      have hbeq : b = b₀ := huniq₀ b hb hab
      subst hbeq
      exact desc_eq hmem₀ fun z hz => by
        obtain ⟨a', _, b', hb', heq⟩ := hpair (op a z) hz
        have hzeq := (op_inj heq).2
        exact huniq₀ z (hzeq ▸ hb') hz
    refine ⟨ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩, fun a ha => ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := hpair z hz
      exact (mem_graph (by definable)).mpr ⟨a, ha, by rw [happ_eq a ha b hb hz]⟩
    · obtain ⟨a, ha, rfl⟩ := (mem_graph (by definable)).mp hz
      obtain ⟨b, hb, hmem_b, _⟩ := htot a ha
      rwa [happ_eq a ha b hb hmem_b]
    · obtain ⟨b, hb, hmem_b, _⟩ := htot a ha
      rwa [happ_eq a ha b hb hmem_b]
  exact ⟨hmem, hfun⟩

private theorem sigmaO_props_217
    {κ H p t₀ : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (er₀ : Elementary (vRank H) (app p t₀)) (hfixκ : app (app p t₀) κ = κ)
    (hstep : ∀ n, n ∈ omega V →
      app (iterOrdSeq (app p t₀) (trace p κ κ)) (succ n) =
        app (app p t₀) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))
    (hmem_all : ∀ n, n ∈ omega V →
      app (iterOrdSeq (app p t₀) (trace p κ κ)) n ∈ KW κ κ)
    (hasc : ∀ n, n ∈ omega V →
      app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n) ∈
        app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) (succ n))) :
    let r₀ := app p t₀
    let uSeq := iterOrdSeq r₀ (trace p κ κ)
    let ρ := fun n => app (kRank κ κ) (app uSeq n)
    let σ_O := un (repl (omega V) ρ)
    Ord σ_O ∧ σ_O ∈ H ∧ IsLimitOrd σ_O ∧ app r₀ σ_O = σ_O ∧
    (∀ n, n ∈ omega V → ρ n ∈ σ_O) ∧
    (∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n)) := by
  intro r₀ uSeq ρ σ_O
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have ⟨hrk_fix, _⟩ := oneExtendible_r0_fixes_ketonenSup oκ oH ep cp er₀ hfixκ
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hκM)) (KW_sub κ κ)
  have hrk_fun : IsFun (kRank κ κ) (KW κ κ) (ketonenSup κ) := by
    have hrk_H : IsFun (kRank κ κ) (KW κ κ) H := Thin.bound cκ.thin oκ cH.thin oH hκH
    exact ⟨hrk_H.1, fun E hE => hmemKS E hE⟩
  have hrkM : kRank κ κ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKWκM hKSM) (kRank κ κ)
      (mem_funcs.mpr hrk_fun)
  have dρ : T₁ ρ := by unfold ρ; definable
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn =>
    hmemKS _ (hmem_all n hn)
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := hmem_all n hn
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_217 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
  have hσ_iff : ∀ α, α ∈ σ_O ↔ ∃ n, n ∈ omega V ∧ α ∈ ρ n := fun α => by
    unfold σ_O
    exact ⟨fun h => by
        obtain ⟨s, hs, hαs⟩ := mem_un.mp h
        obtain ⟨n, hn, rfl⟩ := (mem_repl dρ).mp hs
        exact ⟨n, hn, hαs⟩,
      fun ⟨n, hn, hαn⟩ => mem_un.mpr ⟨ρ n, (mem_repl dρ).mpr ⟨n, hn, rfl⟩, hαn⟩⟩
  have oσ : Ord σ_O := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
      exact (hσ_iff y).mpr ⟨n, hn, (hρ_ord n hn).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
      exact (hρ_ord n hn).2 x hxn a ha b hb
  have hσ_sub_KS : σ_O ⊆ ketonenSup κ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
    exact oKS.1 _ (hρ_KS n hn) x hxn
  have hσH : σ_O ∈ H := by
    rcases oσ.trichotomy oKS with hlt | heq | hgt
    · exact oH.1 _ hKSH _ hlt
    · exact heq ▸ hKSH
    · exact (mem_not_self _ (hσ_sub_KS _ hgt)).elim
  have hσVH : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hρ_mem_σ : ∀ n, n ∈ omega V → ρ n ∈ σ_O := fun n hn =>
    (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have h0_mem_σ : (∅ : V) ∈ σ_O :=
    oσ.1 _ (hρ_mem_σ ∅ empty_mem_omega) _ (by
      have oρ0 : Ord (ρ ∅) := hρ_ord ∅ empty_mem_omega
      rcases oρ0.trichotomy (ord_omega.mem empty_mem_omega) with h | h | h
      · exact (not_mem_empty _ h).elim
      · exfalso
        have h0f : app r₀ ∅ = ∅ := elem_fixes_empty_217 cH er₀
        have : app r₀ (ρ ∅) = ρ ∅ := by rw [← h] at h0f; exact h0f
        have hlt : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
        rw [← hρ_shift ∅ empty_mem_omega, this] at hlt
        exact mem_not_self _ hlt
      · exact h)
  have hsucc_mem_σ : ∀ α, α ∈ σ_O → succ α ∈ σ_O := by
    intro α hα
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have oα : Ord α := oσ.mem hα
    have hρn_ord : Ord (ρ n) := hρ_ord n hn
    have hsub : succ α ⊆ ρ n := fun z hz => by
      rcases mem_succ.mp hz with h | rfl
      · exact hρn_ord.1 α hαn z h
      · exact hαn
    have hlt : succ α ∈ ρ (succ n) := by
      rcases oα.succ.trichotomy hρn_ord with h | h | h
      · exact (hρ_ord (succ n) (succ_mem_omega hn)).1 _ (hasc n hn) _ h
      · exact h ▸ hasc n hn
      · exact (mem_not_self _ (hsub _ h)).elim
    exact (hσ_iff (succ α)).mpr ⟨succ n, succ_mem_omega hn, hlt⟩
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hgρ_fun : IsFun (graph (omega V) ρ) (omega V) σ_O :=
    isFun_graph dρ hρ_mem_σ
  have hgρM : graph (omega V) ρ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσVH) _ (mem_funcs.mpr hgρ_fun)
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_217 cH er₀
  have hσ_fix : app r₀ σ_O = σ_O := by
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ β, β ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
      UP.ball isVM_tr217 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr217 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd_src : ∀ β, β ∈ σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) ρ ∧ β ∈ y := by
      intro β hβ
      obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      exact ⟨n, hTH _ hwM _ hn, hn, ρ n, hTH _ hσVH _ (hρ_mem_σ n hn),
        hgρ_fun.op_mem.mpr ⟨hn, (app_graph dρ hn).symm⟩, hβn⟩
    have hfwd := (up_emb3_217
      (p := fun M w' g' σ' => ∀ β, β ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
      dpFwd cH er₀ hwM hgρM hσVH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) ρ) → z = app r₀ (ρ n) := by
        have h := (up_emb3_217
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          (UP.all (UP.imp (UP.opMem isVM_tr217 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))) cH er₀ hgρM hnM hρnM).mp
          (fun z _ hz => (hgρ_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_217 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff β).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hβy⟩
    · obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun γ hγ => (hσ_iff γ).mpr ⟨n, hn, hγ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_217 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      have hβ_lt : β ∈ ρ (succ n) :=
        (hρ_ord (succ n) (succ_mem_omega hn)).1 _ (hasc n hn) _ hβn
      exact hsub_r β hβ_lt
  exact ⟨oσ, hσH, ⟨oσ, h0_mem_σ, hsucc_mem_σ⟩, hσ_fix, hρ_mem_σ, hρ_shift⟩

/-! ## Section 3: Generic Orbit-Tail Descent, No Fixed Subset, & No Countably Complete Filter -/

private def wAdd217 (k n : V) : V :=
  app (omegaRec k succ) n

private theorem wAdd217_zero (k : V) : wAdd217 k ∅ = k := by
  unfold wAdd217; exact omegaRec_zero (by definable)


private theorem sigmaOPlusOmega_def_217 : T₁ (sigmaOPlusOmega (V := V)) := by
  unfold sigmaOPlusOmega; definable

private theorem sigmaOPlusOmega_props_217 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmega α) ∧
    IsLimitOrd (sigmaOPlusOmega α) ∧
    α ∈ sigmaOPlusOmega α ∧
    (∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α succ) n) := by
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact ih.succ)
  have hiff : ∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app seq n := fun x => by
    unfold sigmaOPlusOmega
    constructor
    · intro hx
      obtain ⟨s, hs', hxs⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hs'
      exact ⟨n, hn, hxs⟩
    · rintro ⟨n, hn, hxn⟩
      exact mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hxn⟩
  have hord : Ord (sigmaOPlusOmega α) := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hiff y).mpr ⟨n, hn, (hord_n n hn).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hord_n n hn).2 x hxn a ha b hb
  have hα_mem : α ∈ sigmaOPlusOmega α :=
    (hiff α).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, by
      rw [hs ∅ empty_mem_omega, h0]; exact self_mem_succ α⟩
  have h0_mem : (∅ : V) ∈ sigmaOPlusOmega α := by
    rcases oα.trichotomy (ord_omega.mem empty_mem_omega) with h | h | h
    · exact (not_mem_empty _ h).elim
    · exact h ▸ hα_mem
    · exact hord.1 α hα_mem ∅ h
  have hsucc_mem : ∀ x, x ∈ sigmaOPlusOmega α → succ x ∈ sigmaOPlusOmega α := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
    have hsn := succ_mem_omega hn
    have hsub : succ x ⊆ app seq n := fun z hz => by
      rcases mem_succ.mp hz with hz' | rfl
      · exact (hord_n n hn).1 x hxn z hz'
      · exact hxn
    have hlt : succ x ∈ app seq (succ n) := by
      rw [hs n hn]
      rcases ((hord_n n hn).mem hxn).succ.trichotomy (hord_n n hn) with h | h | h
      · exact mem_succ.mpr (Or.inl h)
      · exact mem_succ.mpr (Or.inr h)
      · exact (mem_not_self _ (hsub _ h)).elim
    exact (hiff (succ x)).mpr ⟨succ n, hsn, hlt⟩
  exact ⟨hord, ⟨hord, h0_mem, hsucc_mem⟩, hα_mem, hiff⟩

private theorem sigmaOPlusOmegaSq_props_217 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmegaSq α) ∧
    IsLimitOrd (sigmaOPlusOmegaSq α) ∧
    α ∈ sigmaOPlusOmegaSq α ∧
    sigmaOPlusOmega α ∈ sigmaOPlusOmegaSq α ∧
    (∀ x, x ∈ sigmaOPlusOmegaSq α ↔
      ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α sigmaOPlusOmega) n) := by
  let seq := omegaRec α sigmaOPlusOmega
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_217
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact (sigmaOPlusOmega_props_217 ih).1)
  have hiff : ∀ x, x ∈ sigmaOPlusOmegaSq α ↔ ∃ n, n ∈ omega V ∧ x ∈ app seq n := fun x => by
    unfold sigmaOPlusOmegaSq
    constructor
    · intro hx
      obtain ⟨s, hs', hxs⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hs'
      exact ⟨n, hn, hxs⟩
    · rintro ⟨n, hn, hxn⟩
      exact mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hxn⟩
  have hord : Ord (sigmaOPlusOmegaSq α) := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hiff y).mpr ⟨n, hn, (hord_n n hn).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hord_n n hn).2 x hxn a ha b hb
  have h1 : app seq (succ ∅) = sigmaOPlusOmega α := by
    rw [hs ∅ empty_mem_omega, h0]
  have hα_mem : α ∈ sigmaOPlusOmegaSq α :=
    (hiff α).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, by
      rw [h1]; exact (sigmaOPlusOmega_props_217 oα).2.2.1⟩
  have hSO_mem : sigmaOPlusOmega α ∈ sigmaOPlusOmegaSq α :=
    (hiff (sigmaOPlusOmega α)).mpr
      ⟨succ (succ ∅), succ_mem_omega (succ_mem_omega empty_mem_omega), by
        rw [hs (succ ∅) (succ_mem_omega empty_mem_omega), h1]
        exact (sigmaOPlusOmega_props_217 (sigmaOPlusOmega_props_217 oα).1).2.2.1⟩
  have h0_mem : (∅ : V) ∈ sigmaOPlusOmegaSq α :=
    hord.1 (sigmaOPlusOmega α) hSO_mem ∅ (sigmaOPlusOmega_props_217 oα).2.1.2.1
  have hsucc_mem : ∀ x, x ∈ sigmaOPlusOmegaSq α → succ x ∈ sigmaOPlusOmegaSq α := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
    have hsn := succ_mem_omega hn
    have o_sn := hord_n n hn
    have ⟨o_ssn, hlim_ssn, h_in_ssn, _⟩ := sigmaOPlusOmega_props_217 o_sn
    exact (hiff (succ x)).mpr ⟨succ n, hsn, by
      rw [hs n hn]; exact hlim_ssn.2.2 x (o_ssn.1 _ h_in_ssn x hxn)⟩
  exact ⟨hord, ⟨hord, h0_mem, hsucc_mem⟩, hα_mem, hSO_mem, hiff⟩

private theorem op_mem_vRank_of_limit_217 {lam a b : V}
    (olam : Ord lam) (hlim : IsLimitOrd lam)
    (ha : a ∈ vRank lam) (hb : b ∈ vRank lam) :
    op a b ∈ vRank lam := by
  have hmem_lim : ∀ x, x ∈ vRank lam → ∃ α, α ∈ lam ∧ x ∈ vRank α := fun x hx => by
    rw [vRank_eq olam] at hx
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
    obtain ⟨α, hα, rfl⟩ := (mem_repl (by definable)).mp hy
    exact ⟨succ α, hlim.2.2 α hα, by rwa [vRank_succ (olam.mem hα)]⟩
  obtain ⟨α, hα, haα⟩ := hmem_lim a ha
  obtain ⟨β, hβ, hbβ⟩ := hmem_lim b hb
  have oα : Ord α := olam.mem hα
  have oβ : Ord β := olam.mem hβ
  have hex : ∃ γ, γ ∈ lam ∧ a ∈ vRank γ ∧ b ∈ vRank γ := by
    rcases oα.trichotomy oβ with hlt | heq | hgt
    · exact ⟨β, hβ, vRank_mono_mem oβ hlt a haα, hbβ⟩
    · exact ⟨α, hα, haα, heq ▸ hbβ⟩
    · exact ⟨α, hα, haα, vRank_mono_mem oα hgt b hbβ⟩
  obtain ⟨γ, hγ, haγ, hbγ⟩ := hex
  have oγ : Ord γ := olam.mem hγ
  have hsγ : succ γ ∈ lam := hlim.2.2 γ hγ
  have hssγ : succ (succ γ) ∈ lam := hlim.2.2 (succ γ) hsγ
  have hsa_mem : up a a ∈ vRank (succ γ) := by
    rw [vRank_succ oγ]
    exact mem_pow.mpr fun z hz => by rcases mem_up.mp hz with rfl | rfl <;> exact haγ
  have hpab_mem : up a b ∈ vRank (succ γ) := by
    rw [vRank_succ oγ]
    exact mem_pow.mpr fun z hz => by rcases mem_up.mp hz with rfl | rfl; exact haγ; exact hbγ
  have hop_mem : op a b ∈ vRank (succ (succ γ)) := by
    rw [vRank_succ oγ.succ]
    exact mem_pow.mpr fun z hz => by rcases mem_up.mp hz with rfl | rfl; exact hsa_mem; exact hpab_mem
  exact vRank_mono_mem olam hssγ _ hop_mem

private theorem fun_mem_vRank_succ_3_217 {α f : V} (oα : Ord α)
    (hf : IsFun f (vRank α) (vRank α)) :
    f ∈ vRank (succ (succ (succ α))) := by
  have o1 : Ord (succ α) := oα.succ
  have o2 : Ord (succ (succ α)) := o1.succ
  rw [vRank_succ o2]
  refine mem_pow.mpr fun z hz => ?_
  rw [hf.1] at hz
  obtain ⟨a, ha, rfl⟩ := (mem_graph (by definable)).mp hz
  have hb : app f a ∈ vRank α := hf.app ha
  have hu1 : up a a ∈ vRank (succ α) := by
    rw [vRank_succ oα]
    exact mem_pow.mpr fun w hw => by rcases mem_up.mp hw with rfl | rfl <;> exact ha
  have hu2 : up a (app f a) ∈ vRank (succ α) := by
    rw [vRank_succ oα]
    exact mem_pow.mpr fun w hw => by
      rcases mem_up.mp hw with rfl | rfl
      · exact ha
      · exact hb
  rw [vRank_succ o1]
  exact mem_pow.mpr fun w hw => by
    rcases mem_up.mp hw with rfl | rfl
    · exact hu1
    · exact hu2

private theorem fun_mem_vRank_limit_217 {α lam f : V} (oα : Ord α) (olam : Ord lam)
    (hlim : IsLimitOrd lam) (hα : α ∈ lam)
    (hf : IsFun f (vRank α) (vRank α)) :
    f ∈ vRank lam := by
  have h3 : succ (succ (succ α)) ∈ lam :=
    hlim.2.2 _ (hlim.2.2 _ (hlim.2.2 α hα))
  exact vRank_mono_mem olam h3 f (fun_mem_vRank_succ_3_217 oα hf)

private theorem oneExtendible_src_closed_plus_omega_217 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ κ → sigmaOPlusOmega α ∈ κ := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hω_κ : omega V ∈ κ := cκ.omega_mem
  have hω_VK : omega V ∈ vRank (succ κ) :=
    ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hω_κ)
  have hκ_VK : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hMK : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  intro α hακ
  have oα : Ord α := oκ.mem hακ
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hmem_κ : ∀ n, n ∈ omega V → app seq n ∈ κ :=
    omega_induction (fun n => app seq n ∈ κ) (by definable)
      (by rw [h0]; exact hακ)
      (fun n hn ih => by rw [hs n hn]; exact cκ.limit _ ih)
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_217 oα
  have hsub_κ : sigmaOPlusOmega α ⊆ κ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oκ.1 _ (hmem_κ n hn) x hxn
  rcases oSO.trichotomy oκ with hlt | heq | hgt
  · exact hlt
  · exfalso
    let s := graph (omega V) (app seq)
    have hs_sub : s ⊆ vRank κ := fun z hz => by
      obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
      exact op_mem_vRank_of_limit_217 oκ ⟨oκ, oκ.mem_trans hω_κ empty_mem_omega, cκ.limit⟩
        (ord_mem_vRank oκ (oκ.mem_trans hω_κ hn))
        (ord_mem_vRank oκ (hmem_κ n hn))
    have hs_VK : s ∈ vRank (succ κ) := by rw [vRank_succ oκ]; exact mem_pow.mpr hs_sub
    have hcov : ∀ x, x ∈ κ → ∃ n, n ∈ vRank (succ κ) ∧ n ∈ omega V ∧
        ∃ y, y ∈ vRank (succ κ) ∧ op n y ∈ s ∧ x ∈ y := by
      intro x hx
      rw [← heq] at hx
      obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
      have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
      have hyVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
      exact ⟨n, hnVK, hn, app seq n, hyVK,
        (isFun_graph (by definable) hmem_κ).op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hxn⟩
    have dpCov : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ x, x ∈ i.1.1.2 → ∃ n, n ∈ M ∧ n ∈ i.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.2 ∧ x ∈ y) :=
      UP.ball isVM_tr217 UT.last.old.old
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr217 UT.last.old .last UT.last.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    let v3 : (Ctx.nil V).more.more.more.I → Fin 3 → V := fun i k =>
      match k with | ⟨0, _⟩ => i.1.1.2 | ⟨1, _⟩ => i.1.2 | ⟨2, _⟩ => i.2
    have hn3 : NamesU (Γ := (Ctx.nil V).more.more.more) v3 := by
      constructor
      rintro _ (rfl | ⟨_, h1, rfl⟩)
      · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
      · rcases h1 with rfl | ⟨_, h2, rfl⟩
        · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
        · rcases h2 with rfl | ⟨_, h3, _⟩
          · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
          · exact h3.elim
    obtain ⟨φ, hφ⟩ := dpCov.compile hn3
    have h3cov := ep.2 φ (v3 ((((), κ), omega V), s)) (fun k =>
      match k with | ⟨0, _⟩ => hκ_VK | ⟨1, _⟩ => hω_VK | ⟨2, _⟩ => hs_VK)
    have hfun_cov : (fun k => app p (v3 ((((), κ), omega V), s) k)) =
        v3 ((((), app p κ), app p (omega V)), app p s) := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [hfun_cov] at h3cov
    have hres := ((hφ _ hMK ((((), κ), omega V), s)
      ((((InM.nil _ ()).more hκ_VK).more hω_VK).more hs_VK)).symm.trans
      (h3cov.trans
      (hφ _ hMH ((((), app p κ), app p (omega V)), app p s)
        ((((InM.nil _ ()).more (ep.1.app hκ_VK)).more (ep.1.app hω_VK)).more (ep.1.app hs_VK))))).mp hcov
    have hpω : app p (omega V) = omega V := cp.2.2 (omega V) hω_κ
    rw [hpκ, hpω] at hres
    obtain ⟨n, _, hn, y, hyVH, hony, hκy⟩ := hres κ hκH
    have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
    have hρnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
    have huniq : ∀ z, z ∈ vRank (succ H) → op n z ∈ app p s → z = app p (app seq n) := by
      have dpU : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
        UP.all (UP.imp (UP.opMem isVM_tr217 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      obtain ⟨φU, hφU⟩ := dpU.compile hn3
      have h3U := ep.2 φU (v3 ((((), s), n), app seq n)) (fun k =>
        match k with | ⟨0, _⟩ => hs_VK | ⟨1, _⟩ => hnVK | ⟨2, _⟩ => hρnVK)
      have hfun_U : (fun k => app p (v3 ((((), s), n), app seq n) k)) =
          v3 ((((), app p s), app p n), app p (app seq n)) := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hfun_U] at h3U
      have h := ((hφU _ hMK ((((), s), n), app seq n)
        ((((InM.nil _ ()).more hs_VK).more hnVK).more hρnVK)).symm.trans
        (h3U.trans
        (hφU _ hMH ((((), app p s), app p n), app p (app seq n))
          ((((InM.nil _ ()).more (ep.1.app hs_VK)).more (ep.1.app hnVK)).more (ep.1.app hρnVK))))).mp
        (fun z _ hz => ((isFun_graph (by definable) hmem_κ).op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rw [cp.2.2 n (oκ.mem_trans hω_κ hn)] at h
      exact h
    have hyeq : y = app seq n := (huniq y hyVH hony).trans (cp.2.2 (app seq n) (hmem_κ n hn))
    rw [hyeq] at hκy
    exact mem_not_self _ (oκ.1 _ (hmem_κ n hn) _ hκy)
  · exact (mem_not_self _ (hsub_κ _ hgt)).elim

private theorem oneExtendible_target_closed_plus_omega_217 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ H → sigmaOPlusOmega α ∈ H := by
  have hκ_cl := oneExtendible_src_closed_plus_omega_217 oκ oH ep cp
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hTH : TransSet (vRank (succ H)) := trans_vRank oH.succ
  have hκ_VK : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hMK : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hsrc : ∀ α, α ∈ κ → ∃ μ, μ ∈ vRank (succ κ) ∧ μ ∈ κ ∧
      IsOrdM (vRank (succ κ)) μ ∧ α ∈ μ ∧
      ∀ β, β ∈ μ → ∃ sβ, sβ ∈ vRank (succ κ) ∧ sβ ∈ μ ∧
        ∀ z, z ∈ vRank (succ κ) → (z ∈ sβ ↔ z ∈ β ∨ z = β) := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    have ⟨oSO, hlimSO, hαSO, _⟩ := sigmaOPlusOmega_props_217 oα
    have hSOκ : sigmaOPlusOmega α ∈ κ := hκ_cl α hακ
    have hSO_VK : sigmaOPlusOmega α ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hSOκ)
    refine ⟨sigmaOPlusOmega α, hSO_VK, hSOκ,
      (isOrdM_iff (trans_vRank oκ.succ) hSO_VK).mpr oSO, hαSO, ?_⟩
    intro β hβ
    have hsβ : succ β ∈ sigmaOPlusOmega α := hlimSO.2.2 β hβ
    have hsβ_VK : succ β ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.1 _ hSOκ _ hsβ))
    exact ⟨succ β, hsβ_VK, hsβ, fun _ _ => mem_succ⟩
  have dpLim : UP IsVModel (Ctx.nil V).more
      (fun M i => ∀ α, α ∈ i.2 → ∃ μ, μ ∈ M ∧ μ ∈ i.2 ∧
        IsOrdM M μ ∧ α ∈ μ ∧
        ∀ β, β ∈ μ → ∃ sβ, sβ ∈ M ∧ sβ ∈ μ ∧
          ∀ z, z ∈ M → (z ∈ sβ ↔ z ∈ β ∨ z = β)) :=
    UP.ball isVM_tr217 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.isOrdM .last)
          (UP.and (UP.mem UT.last.old .last)
            (UP.ball isVM_tr217 .last
              (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                (UP.all (UP.iff (UP.mem .last UT.last.old)
                  (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))))))))))
  let v1 : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn1 : NamesU (Γ := (Ctx.nil V).more) v1 := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φL, hφL⟩ := dpLim.compile hn1
  have htgt := ((hφL _ hMK ((), κ) ((InM.nil _ ()).more hκ_VK)).symm.trans
    ((ep.2 φL (fun _ => κ) (fun _ => hκ_VK)).trans
    (hφL _ hMH ((), app p κ) ((InM.nil _ ()).more (ep.1.app hκ_VK))))).mp hsrc
  rw [hpκ] at htgt
  intro α hαH
  have oα : Ord α := oH.mem hαH
  obtain ⟨μ, hμVH, hμH, hordM_μ, hαμ, hsucc_μ⟩ := htgt α hαH
  have oμ : Ord μ := (isOrdM_iff hTH hμVH).mp hordM_μ
  have hsucc_real : ∀ β, β ∈ μ → succ β ∈ μ := fun β hβ => by
    obtain ⟨sβ, hsβVH, hsβμ, heq⟩ := hsucc_μ β hβ
    have hsβ_eq : sβ = succ β := ext fun z =>
      ⟨fun hz => mem_succ.mpr ((heq z (hTH _ hsβVH z hz)).mp hz),
       fun hz => (heq z (by
         rcases mem_succ.mp hz with h' | rfl
         · exact hTH _ (hTH _ hμVH β hβ) z h'
         · exact hTH _ hμVH z hβ)).mpr (mem_succ.mp hz)⟩
    rwa [← hsβ_eq]
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hmem_μ : ∀ n, n ∈ omega V → app seq n ∈ μ :=
    omega_induction (fun n => app seq n ∈ μ) (by definable)
      (by rw [h0]; exact hαμ)
      (fun n hn ih => by rw [hs n hn]; exact hsucc_real _ ih)
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_217 oα
  have hsub_μ : sigmaOPlusOmega α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oμ.1 _ (hmem_μ n hn) x hxn
  rcases oSO.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 _ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

private theorem oneExtendible_target_closed_plus_omega_sq_217 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H := by
  have hκ_cl_ω := oneExtendible_src_closed_plus_omega_217 oκ oH ep cp
  have hH_cl_ω := oneExtendible_target_closed_plus_omega_217 oκ oH ep cp
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_217
  have hTH : TransSet (vRank (succ H)) := trans_vRank oH.succ
  have hω_κ : omega V ∈ κ := cκ.omega_mem
  have hω_VK : omega V ∈ vRank (succ κ) :=
    ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hω_κ)
  have hκ_VK : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hMK : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκ_cl_sq : ∀ α, α ∈ κ → sigmaOPlusOmegaSq α ∈ κ := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    let seq := omegaRec α sigmaOPlusOmega
    have h0 : app seq ∅ = α := omegaRec_zero dSO
    have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
      fun n hn => omegaRec_succ dSO hn
    have hmem_κ : ∀ n, n ∈ omega V → app seq n ∈ κ :=
      omega_induction (fun n => app seq n ∈ κ) (by definable)
        (by rw [h0]; exact hακ)
        (fun n hn ih => by rw [hs n hn]; exact hκ_cl_ω _ ih)
    have ⟨oSq, _, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_217 oα
    have hsub_κ : sigmaOPlusOmegaSq α ⊆ κ := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
      exact oκ.1 _ (hmem_κ n hn) x hxn
    rcases oSq.trichotomy oκ with hlt | heq | hgt
    · exact hlt
    · exfalso
      let s := graph (omega V) (app seq)
      have hs_sub : s ⊆ vRank κ := fun z hz => by
        obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
        exact op_mem_vRank_of_limit_217 oκ ⟨oκ, oκ.mem_trans hω_κ empty_mem_omega, cκ.limit⟩
          (ord_mem_vRank oκ (oκ.mem_trans hω_κ hn))
          (ord_mem_vRank oκ (hmem_κ n hn))
      have hs_VK : s ∈ vRank (succ κ) := by rw [vRank_succ oκ]; exact mem_pow.mpr hs_sub
      have hcov : ∀ x, x ∈ κ → ∃ n, n ∈ vRank (succ κ) ∧ n ∈ omega V ∧
          ∃ y, y ∈ vRank (succ κ) ∧ op n y ∈ s ∧ x ∈ y := by
        intro x hx
        rw [← heq] at hx
        obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
        have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
        have hyVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
        exact ⟨n, hnVK, hn, app seq n, hyVK,
          (isFun_graph (by definable) hmem_κ).op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hxn⟩
      have dpCov : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ x, x ∈ i.1.1.2 → ∃ n, n ∈ M ∧ n ∈ i.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.2 ∧ x ∈ y) :=
        UP.ball isVM_tr217 UT.last.old.old
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
            (UP.ex (UP.and (UP.opMem isVM_tr217 UT.last.old .last UT.last.old.old.old)
              (UP.mem UT.last.old.old .last)))))
      let v3 : (Ctx.nil V).more.more.more.I → Fin 3 → V := fun i k =>
        match k with | ⟨0, _⟩ => i.1.1.2 | ⟨1, _⟩ => i.1.2 | ⟨2, _⟩ => i.2
      have hn3 : NamesU (Γ := (Ctx.nil V).more.more.more) v3 := by
        constructor
        rintro _ (rfl | ⟨_, h1, rfl⟩)
        · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
        · rcases h1 with rfl | ⟨_, h2, rfl⟩
          · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
          · rcases h2 with rfl | ⟨_, h3, _⟩
            · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
            · exact h3.elim
      obtain ⟨φ, hφ⟩ := dpCov.compile hn3
      have h3cov := ep.2 φ (v3 ((((), κ), omega V), s)) (fun k =>
        match k with | ⟨0, _⟩ => hκ_VK | ⟨1, _⟩ => hω_VK | ⟨2, _⟩ => hs_VK)
      have hfun_cov : (fun k => app p (v3 ((((), κ), omega V), s) k)) =
          v3 ((((), app p κ), app p (omega V)), app p s) := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hfun_cov] at h3cov
      have hres := ((hφ _ hMK ((((), κ), omega V), s)
        ((((InM.nil _ ()).more hκ_VK).more hω_VK).more hs_VK)).symm.trans
        (h3cov.trans
        (hφ _ hMH ((((), app p κ), app p (omega V)), app p s)
          ((((InM.nil _ ()).more (ep.1.app hκ_VK)).more (ep.1.app hω_VK)).more (ep.1.app hs_VK))))).mp hcov
      have hpω : app p (omega V) = omega V := cp.2.2 (omega V) hω_κ
      rw [hpκ, hpω] at hres
      obtain ⟨n, _, hn, y, hyVH, hony, hκy⟩ := hres κ hκH
      have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
      have hρnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
      have huniq : ∀ z, z ∈ vRank (succ H) → op n z ∈ app p s → z = app p (app seq n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr217 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        obtain ⟨φU, hφU⟩ := dpU.compile hn3
        have h3U := ep.2 φU (v3 ((((), s), n), app seq n)) (fun k =>
          match k with | ⟨0, _⟩ => hs_VK | ⟨1, _⟩ => hnVK | ⟨2, _⟩ => hρnVK)
        have hfun_U : (fun k => app p (v3 ((((), s), n), app seq n) k)) =
            v3 ((((), app p s), app p n), app p (app seq n)) := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [hfun_U] at h3U
        have h := ((hφU _ hMK ((((), s), n), app seq n)
          ((((InM.nil _ ()).more hs_VK).more hnVK).more hρnVK)).symm.trans
          (h3U.trans
          (hφU _ hMH ((((), app p s), app p n), app p (app seq n))
            ((((InM.nil _ ()).more (ep.1.app hs_VK)).more (ep.1.app hnVK)).more (ep.1.app hρnVK))))).mp
          (fun z _ hz => ((isFun_graph (by definable) hmem_κ).op_mem.mp hz).2.trans (app_graph (by definable) hn))
        rw [cp.2.2 n (oκ.mem_trans hω_κ hn)] at h
        exact h
      have hyeq : y = app seq n := (huniq y hyVH hony).trans (cp.2.2 (app seq n) (hmem_κ n hn))
      rw [hyeq] at hκy
      exact mem_not_self _ (oκ.1 _ (hmem_κ n hn) _ hκy)
    · exact (mem_not_self _ (hsub_κ _ hgt)).elim
  have hsrc : ∀ α, α ∈ κ → ∃ μ, μ ∈ vRank (succ κ) ∧ μ ∈ κ ∧
      IsOrdM (vRank (succ κ)) μ ∧ α ∈ μ ∧
      ∀ β, β ∈ μ → ∃ γ, γ ∈ vRank (succ κ) ∧ γ ∈ μ ∧
        IsOrdM (vRank (succ κ)) γ ∧ β ∈ γ ∧
        ∀ δ, δ ∈ γ → ∃ sδ, sδ ∈ vRank (succ κ) ∧ sδ ∈ γ ∧
          ∀ z, z ∈ vRank (succ κ) → (z ∈ sδ ↔ z ∈ δ ∨ z = δ) := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    have ⟨oSq, _, hαSq, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_217 oα
    have hSqκ : sigmaOPlusOmegaSq α ∈ κ := hκ_cl_sq α hακ
    have hSq_VK : sigmaOPlusOmegaSq α ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hSqκ)
    refine ⟨sigmaOPlusOmegaSq α, hSq_VK, hSqκ,
      (isOrdM_iff (trans_vRank oκ.succ) hSq_VK).mpr oSq, hαSq, ?_⟩
    intro β hβ
    obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    let seq := omegaRec α sigmaOPlusOmega
    have hs : ∀ k, k ∈ omega V → app seq (succ k) = sigmaOPlusOmega (app seq k) :=
      fun k hk => omegaRec_succ dSO hk
    have o_n : Ord (app seq n) :=
      omega_induction (fun k => Ord (app seq k)) (by definable)
        (by rw [omegaRec_zero dSO]; exact oα)
        (fun k hk ih => by rw [hs k hk]; exact (sigmaOPlusOmega_props_217 ih).1) n hn
    have ⟨oSO, hlimSO, h_in_SO, _⟩ := sigmaOPlusOmega_props_217 o_n
    have hSO_in_Sq : sigmaOPlusOmega (app seq n) ∈ sigmaOPlusOmegaSq α := by
      have hsn := succ_mem_omega hn
      have hssn := succ_mem_omega hsn
      exact (hSq_iff _).mpr ⟨succ (succ n), hssn, by
        rw [hs (succ n) hsn, hs n hn]
        exact (sigmaOPlusOmega_props_217 oSO).2.2.1⟩
    have hSO_VK : sigmaOPlusOmega (app seq n) ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.1 _ hSqκ _ hSO_in_Sq))
    refine ⟨sigmaOPlusOmega (app seq n), hSO_VK, hSO_in_Sq,
      (isOrdM_iff (trans_vRank oκ.succ) hSO_VK).mpr oSO,
      oSO.1 _ h_in_SO β hβn, ?_⟩
    intro δ hδ
    have hsδ : succ δ ∈ sigmaOPlusOmega (app seq n) := hlimSO.2.2 δ hδ
    have hsδ_VK : succ δ ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ)
        (oκ.1 _ hSqκ _ (oSq.1 _ hSO_in_Sq _ hsδ)))
    exact ⟨succ δ, hsδ_VK, hsδ, fun _ _ => mem_succ⟩
  have dpLim2 : UP IsVModel (Ctx.nil V).more
      (fun M i => ∀ α, α ∈ i.2 → ∃ μ, μ ∈ M ∧ μ ∈ i.2 ∧
        IsOrdM M μ ∧ α ∈ μ ∧
        ∀ β, β ∈ μ → ∃ γ, γ ∈ M ∧ γ ∈ μ ∧
          IsOrdM M γ ∧ β ∈ γ ∧
          ∀ δ, δ ∈ γ → ∃ sδ, sδ ∈ M ∧ sδ ∈ γ ∧
            ∀ z, z ∈ M → (z ∈ sδ ↔ z ∈ δ ∨ z = δ)) :=
    UP.ball isVM_tr217 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.isOrdM .last)
          (UP.and (UP.mem UT.last.old .last)
            (UP.ball isVM_tr217 .last
              (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                (UP.and (UP.isOrdM .last)
                  (UP.and (UP.mem UT.last.old .last)
                    (UP.ball isVM_tr217 .last
                      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                        (UP.all (UP.iff (UP.mem .last UT.last.old)
                          (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old))))))))))))))))
  let v1 : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn1 : NamesU (Γ := (Ctx.nil V).more) v1 := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φL, hφL⟩ := dpLim2.compile hn1
  have htgt := ((hφL _ hMK ((), κ) ((InM.nil _ ()).more hκ_VK)).symm.trans
    ((ep.2 φL (fun _ => κ) (fun _ => hκ_VK)).trans
    (hφL _ hMH ((), app p κ) ((InM.nil _ ()).more (ep.1.app hκ_VK))))).mp hsrc
  rw [hpκ] at htgt
  intro α hαH
  have oα : Ord α := oH.mem hαH
  obtain ⟨μ, hμVH, hμH, hordM_μ, hαμ, hcl_μ⟩ := htgt α hαH
  have oμ : Ord μ := (isOrdM_iff hTH hμVH).mp hordM_μ
  have hω_cl_μ : ∀ β, β ∈ μ → sigmaOPlusOmega β ∈ μ := fun β hβ => by
    obtain ⟨γ, hγVH, hγμ, hordM_γ, hβγ, hsucc_γ⟩ := hcl_μ β hβ
    have oγ : Ord γ := (isOrdM_iff hTH hγVH).mp hordM_γ
    have hsucc_real : ∀ δ, δ ∈ γ → succ δ ∈ γ := fun δ hδ => by
      obtain ⟨sδ, hsδVH, hsδγ, heq⟩ := hsucc_γ δ hδ
      have hsδ_eq : sδ = succ δ := ext fun z =>
        ⟨fun hz => mem_succ.mpr ((heq z (hTH _ hsδVH z hz)).mp hz),
         fun hz => (heq z (by
           rcases mem_succ.mp hz with h' | rfl
           · exact hTH _ (hTH _ hγVH δ hδ) z h'
           · exact hTH _ hγVH z hδ)).mpr (mem_succ.mp hz)⟩
      rwa [← hsδ_eq]
    let seqβ := omegaRec β succ
    have hmem_γ : ∀ n, n ∈ omega V → app seqβ n ∈ γ :=
      omega_induction (fun n => app seqβ n ∈ γ) (by definable)
        (by rw [omegaRec_zero (by definable)]; exact hβγ)
        (fun n hn ih => by rw [omegaRec_succ (by definable) hn]; exact hsucc_real _ ih)
    have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_217 (oμ.mem hβ)
    have hsub_γ : sigmaOPlusOmega β ⊆ γ := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
      exact oγ.1 _ (hmem_γ n hn) x hxn
    rcases oSO.trichotomy oγ with hlt | heq | hgt
    · exact oμ.1 _ hγμ _ hlt
    · exact heq ▸ hγμ
    · exact (mem_not_self _ (hsub_γ _ hgt)).elim
  let seq := omegaRec α sigmaOPlusOmega
  have hmem_μ : ∀ n, n ∈ omega V → app seq n ∈ μ :=
    omega_induction (fun n => app seq n ∈ μ) (by definable)
      (by rw [omegaRec_zero dSO]; exact hαμ)
      (fun n hn ih => by rw [omegaRec_succ dSO hn]; exact hω_cl_μ _ ih)
  have ⟨oSq, _, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_217 oα
  have hsub_μ : sigmaOPlusOmegaSq α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
    exact oμ.1 _ (hmem_μ n hn) x hxn
  have _ := hH_cl_ω
  rcases oSq.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 _ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

private theorem r0_fixes_sigmaOPlusOmega_217 {H r α : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oα : Ord α) (_hαH : α ∈ H) (hα'H : sigmaOPlusOmega α ∈ H) (hα_fix : app r α = α) :
    app r (sigmaOPlusOmega α) = sigmaOPlusOmega α := by
  let α' := sigmaOPlusOmega α
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have ⟨oα', hlimα', hα_in_α', hα'_iff⟩ := sigmaOPlusOmega_props_217 oα
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hmem_α' : ∀ n, n ∈ omega V → app seq n ∈ α' :=
    omega_induction (fun n => app seq n ∈ α') (by definable)
      (by rw [h0]; exact hα_in_α')
      (fun n hn ih => by rw [hs n hn]; exact hlimα'.2.2 _ ih)
  have hfix_n : ∀ n, n ∈ omega V → app r (app seq n) = app seq n :=
    omega_induction (fun n => app r (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hα_fix)
      (fun n hn ih => by
        rw [hs n hn]
        have hmH : app seq n ∈ H := oH.mem_trans hα'H (hmem_α' n hn)
        have hsmH : succ (app seq n) ∈ H := oH.mem_trans hα'H (hlimα'.2.2 _ (hmem_α' n hn))
        rw [elem_fixes_succ_217 cH er (ord_mem_vRank oH hmH) (ord_mem_vRank oH hsmH), ih])
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hα'M : α' ∈ vRank H := ord_mem_vRank oH hα'H
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) α' := isFun_graph (by definable) hmem_α'
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hα'M) _ (mem_funcs.mpr hg_fun)
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_217 cH er
  have hfwd_src : ∀ β, β ∈ α' →
      ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ β ∈ y := by
    intro β hβ
    obtain ⟨n, hn, hβn⟩ := (hα'_iff β).mp hβ
    exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hα'M _ (hmem_α' n hn),
      hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hβn⟩
  have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ β, β ∈ i.2 →
        ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
    UP.ball isVM_tr217 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem isVM_tr217 UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last)))))
  have hfwd := (up_emb3_217
    (p := fun M w' g' α'' => ∀ β, β ∈ α'' →
      ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
    dpFwd cH er hwM hgM hα'M).mp hfwd_src
  rw [hfixω] at hfwd
  refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
  · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
    have hnM : n ∈ vRank H := hTH _ hwM _ hn
    have hsnM : app seq n ∈ vRank H := hTH _ hα'M _ (hmem_α' n hn)
    have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r (graph (omega V) (app seq)) → z = app r (app seq n) := by
      have dpU : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
        UP.all (UP.imp (UP.opMem isVM_tr217 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      have h := (up_emb3_217
        (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
        dpU cH er hgM hnM hsnM).mp
        (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rwa [elem_fixes_mem_omega_217 cH er n hn] at h
    have hyeq : y = app seq n := (huniq y hyM hony).trans (hfix_n n hn)
    exact (hα'_iff β).mpr ⟨n, hn, hyeq ▸ hβy⟩
  · obtain ⟨n, hn, hβn⟩ := (hα'_iff β).mp hβ
    have hsnM : app seq n ∈ vRank H := hTH _ hα'M _ (hmem_α' n hn)
    have hsub : app seq n ⊆ α' := fun γ hγ => (hα'_iff γ).mpr ⟨n, hn, hγ⟩
    have hsub_r : app r (app seq n) ⊆ app r α' :=
      (up_emb2_217 (UP.isSubM UT.last.old .last) cH er hsnM hα'M).mp
        ((isSubM_iff hTH hsnM).mpr hsub)
      |> (isSubM_iff hTH (er.1.app hsnM)).mp
    rw [hfix_n n hn] at hsub_r
    exact hsub_r β hβn

private theorem r0_fixes_sigmaOPlusOmegaSq_217 {H r α : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oα : Ord α) (_hαH : α ∈ H) (hSqH : sigmaOPlusOmegaSq α ∈ H) (hα_fix : app r α = α)
    (hcl_H : ∀ β, β ∈ H → sigmaOPlusOmega β ∈ H) :
    app r (sigmaOPlusOmegaSq α) = sigmaOPlusOmegaSq α := by
  let αSq := sigmaOPlusOmegaSq α
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_217
  have ⟨oSq, _, hα_in_Sq, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_217 oα
  let seq := omegaRec α sigmaOPlusOmega
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact (sigmaOPlusOmega_props_217 ih).1)
  have hmem_Sq : ∀ n, n ∈ omega V → app seq n ∈ αSq :=
    omega_induction (fun n => app seq n ∈ αSq) (by definable)
      (by rw [h0]; exact hα_in_Sq)
      (fun n hn ih => by
        have o_n := hord_n n hn
        have hsn_in : app seq (succ n) ∈ αSq := (hSq_iff _).mpr
          ⟨succ (succ n), succ_mem_omega (succ_mem_omega hn), by
            rw [hs (succ n) (succ_mem_omega hn), hs n hn]
            exact (sigmaOPlusOmega_props_217 (sigmaOPlusOmega_props_217 o_n).1).2.2.1⟩
        exact hsn_in)
  have hfix_n : ∀ n, n ∈ omega V → app r (app seq n) = app seq n :=
    omega_induction (fun n => app r (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hα_fix)
      (fun n hn ih => by
        rw [hs n hn]
        have hmH : app seq n ∈ H := oH.mem_trans hSqH (hmem_Sq n hn)
        have hsmH : sigmaOPlusOmega (app seq n) ∈ H := hcl_H _ hmH
        exact r0_fixes_sigmaOPlusOmega_217 cH er (hord_n n hn) hmH hsmH ih)
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hSqM : αSq ∈ vRank H := ord_mem_vRank oH hSqH
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) αSq := isFun_graph (by definable) hmem_Sq
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hSqM) _ (mem_funcs.mpr hg_fun)
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_217 cH er
  have hfwd_src : ∀ β, β ∈ αSq →
      ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ β ∈ y := by
    intro β hβ
    obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hSqM _ (hmem_Sq n hn),
      hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hβn⟩
  have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ β, β ∈ i.2 →
        ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
    UP.ball isVM_tr217 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem isVM_tr217 UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last)))))
  have hfwd := (up_emb3_217
    (p := fun M w' g' α'' => ∀ β, β ∈ α'' →
      ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
    dpFwd cH er hwM hgM hSqM).mp hfwd_src
  rw [hfixω] at hfwd
  refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
  · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
    have hnM : n ∈ vRank H := hTH _ hwM _ hn
    have hsnM : app seq n ∈ vRank H := hTH _ hSqM _ (hmem_Sq n hn)
    have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r (graph (omega V) (app seq)) → z = app r (app seq n) := by
      have dpU : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
        UP.all (UP.imp (UP.opMem isVM_tr217 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      have h := (up_emb3_217
        (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
        dpU cH er hgM hnM hsnM).mp
        (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rwa [elem_fixes_mem_omega_217 cH er n hn] at h
    have hyeq : y = app seq n := (huniq y hyM hony).trans (hfix_n n hn)
    exact (hSq_iff β).mpr ⟨n, hn, hyeq ▸ hβy⟩
  · obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    have hsnM : app seq n ∈ vRank H := hTH _ hSqM _ (hmem_Sq n hn)
    have hsub : app seq n ⊆ αSq := fun γ hγ => (hSq_iff γ).mpr ⟨n, hn, hγ⟩
    have hsub_r : app r (app seq n) ⊆ app r αSq :=
      (up_emb2_217 (UP.isSubM UT.last.old .last) cH er hsnM hSqM).mp
        ((isSubM_iff hTH hsnM).mpr hsub)
      |> (isSubM_iff hTH (er.1.app hsnM)).mp
    rw [hfix_n n hn] at hsub_r
    exact hsub_r β hβn



/-! ## Section 4: Generic Pure-`ZF` 0-1 Indiscernibility Law, `ω`-Coloring Constancy, & No-Injection Cliff -/

/-- If `x₀ ∈ D`, `D ∈ vRank H`, and `app r D = D`, then every iterate `app (iterOrdSeq r x₀) n`
stays inside `D`. -/
private theorem iterOrdSeq_mem_fixed_217 {H r D x₀ : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hDM : D ∈ vRank H) (hDfix : app r D = D) (hx₀D : x₀ ∈ D) :
    ∀ n, n ∈ omega V → app (iterOrdSeq r x₀) n ∈ D := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  let seq := iterOrdSeq r x₀
  have dr : T₁ (app r) := by definable
  have h0 : app seq ∅ = x₀ := by unfold seq iterOrdSeq; exact omegaRec_zero dr
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  refine omega_induction (fun n => app seq n ∈ D) (by unfold seq iterOrdSeq; definable)
    (by rw [h0]; exact hx₀D) ?_
  intro n hn ih
  rw [hs n hn]
  have hM : app seq n ∈ vRank H := hTH _ hDM _ ih
  have h := (up_emb2_217 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hM hDM).mp ih
  rwa [hDfix] at h

/-- **Generic Exact 0-1 Indiscernibility Law (`Wave 107 Gen-217`)**:
For ANY `x₀ ∈ vRank H`, ANY `r`-fixed set `A ∈ vRank H` (`app r A = A`), and ANY `n ∈ omega V`:
`app (iterOrdSeq r x₀) n ∈ A ↔ app (iterOrdSeq r x₀) ∅ ∈ A`. -/
private theorem iterOrdSeq_r0_fixed_zero_one_law_217 {H r x₀ A : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hx₀M : x₀ ∈ vRank H)
    (hAM : A ∈ vRank H) (hAfix : app r A = A) :
    ∀ n, n ∈ omega V → (app (iterOrdSeq r x₀) n ∈ A ↔ app (iterOrdSeq r x₀) ∅ ∈ A) := by
  let seq := iterOrdSeq r x₀
  have dr : T₁ (app r) := by definable
  have h0 : app seq ∅ = x₀ := by unfold seq iterOrdSeq; exact omegaRec_zero dr
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  have hmemH : ∀ n, n ∈ omega V → app seq n ∈ vRank H :=
    omega_induction (fun n => app seq n ∈ vRank H) (by unfold seq iterOrdSeq; definable)
      (by rw [h0]; exact hx₀M)
      (fun n hn ih => by rw [hs n hn]; exact er.1.app ih)
  refine omega_induction (fun n => app seq n ∈ A ↔ app seq ∅ ∈ A)
    (by unfold seq iterOrdSeq; definable) Iff.rfl ?_
  intro n hn ih
  rw [hs n hn]
  have hstep : app seq n ∈ A ↔ app r (app seq n) ∈ A := by
    have h := up_emb2_217 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er (hmemH n hn) hAM
    rwa [hAfix] at h
  exact hstep.symm.trans ih

/-- **Generic No-Split Cliff (`Wave 107 Gen-217`)**:
No `r`-fixed set `A ∈ vRank H` can split any two iterates of `iterOrdSeq r x₀`. -/
private theorem iterOrdSeq_r0_fixed_no_split_217 {H r x₀ A m n : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hx₀M : x₀ ∈ vRank H)
    (hAM : A ∈ vRank H) (hAfix : app r A = A)
    (hm : m ∈ omega V) (hn : n ∈ omega V)
    (hin : app (iterOrdSeq r x₀) m ∈ A) (hout : app (iterOrdSeq r x₀) n ∉ A) : False := by
  have h0 := (iterOrdSeq_r0_fixed_zero_one_law_217 cH er hx₀M hAM hAfix m hm).mp hin
  exact hout ((iterOrdSeq_r0_fixed_zero_one_law_217 cH er hx₀M hAM hAfix n hn).mpr h0)

/-- **Generic `r`-Fixed `ω`-Coloring Constancy Law (`Wave 107 Gen-217`)**:
For ANY `r`-fixed domain `D ∈ vRank H`, ANY `x₀ ∈ D`, and ANY `r`-fixed coloring
`col ∈ vRank H` with `IsFun col D (omega V)`:
every iterate receives the exact same color
`app col (app (iterOrdSeq r x₀) n) = app col (app (iterOrdSeq r x₀) ∅)`. -/
private theorem iterOrdSeq_r0_fixed_omega_coloring_constant_217 {H r D x₀ col : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hDM : D ∈ vRank H) (hDfix : app r D = D) (hx₀D : x₀ ∈ D)
    (hcolM : col ∈ vRank H) (hcolfix : app r col = col)
    (hcolF : IsFun col D (omega V)) :
    ∀ n, n ∈ omega V → app col (app (iterOrdSeq r x₀) n) = app col (app (iterOrdSeq r x₀) ∅) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  let seq := iterOrdSeq r x₀
  have dr : T₁ (app r) := by definable
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  have hmemD : ∀ n, n ∈ omega V → app seq n ∈ D :=
    iterOrdSeq_mem_fixed_217 cH er hDM hDfix hx₀D
  have hfixn : ∀ n, n ∈ omega V → app r n = n := elem_fixes_mem_omega_217 cH er
  refine omega_induction (fun n => app col (app seq n) = app col (app seq ∅))
    (by unfold seq iterOrdSeq; definable) rfl ?_
  intro n hn ih
  rw [hs n hn]
  have hsnD : app seq n ∈ D := hmemD n hn
  have hsnM : app seq n ∈ vRank H := hTH _ hDM _ hsnD
  have hyω : app col (app seq n) ∈ omega V := hcolF.app hsnD
  have hyM : app col (app seq n) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hyω)
  have hstep := elem_app_eq_217 cH er hcolM hsnM hyM (hcolF.op_mem.mpr ⟨hsnD, rfl⟩)
    (fun z _ hz => (hcolF.op_mem.mp hz).2)
  rw [hcolfix, hfixn _ hyω] at hstep
  exact hstep.trans ih

/-- **Generic No-Injection-to-`ω` Cliff (`Wave 107 Gen-217`)**:
If `app (iterOrdSeq r x₀) ∅ ≠ app (iterOrdSeq r x₀) (succ ∅)`, then NO `r`-fixed function
`col ∈ vRank H` with `IsFun col D (omega V)` can be injective on the orbit. -/
private theorem iterOrdSeq_r0_fixed_no_injection_to_omega_217 {H r D x₀ col : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hDM : D ∈ vRank H) (hDfix : app r D = D) (hx₀D : x₀ ∈ D)
    (hne01 : app (iterOrdSeq r x₀) ∅ ≠ app (iterOrdSeq r x₀) (succ ∅))
    (hcolM : col ∈ vRank H) (hcolfix : app r col = col)
    (hcolF : IsFun col D (omega V))
    (hinj : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
      app col (app (iterOrdSeq r x₀) m) = app col (app (iterOrdSeq r x₀) n) →
      app (iterOrdSeq r x₀) m = app (iterOrdSeq r x₀) n) : False := by
  have heq_col : app col (app (iterOrdSeq r x₀) ∅) =
      app col (app (iterOrdSeq r x₀) (succ ∅)) :=
    (iterOrdSeq_r0_fixed_omega_coloring_constant_217 cH er hDM hDfix hx₀D hcolM hcolfix hcolF
      (succ ∅) (succ_mem_omega empty_mem_omega)).symm
  exact hne01 (hinj ∅ empty_mem_omega (succ ∅) (succ_mem_omega empty_mem_omega) heq_col)

/-- Any function `f : vRank α → vRank α` at a limit ordinal `α` lives in `vRank (succ α)`. -/
private theorem fun_mem_vRank_succ_of_limit_217 {α f : V}
    (oα : Ord α) (hlim : IsLimitOrd α) (hf : IsFun f (vRank α) (vRank α)) :
    f ∈ vRank (succ α) := by
  rw [vRank_succ oα]
  refine mem_pow.mpr fun z hz => ?_
  rw [hf.1] at hz
  obtain ⟨a, ha, rfl⟩ := (mem_graph (by definable)).mp hz
  exact op_mem_vRank_of_limit_217 oα hlim ha (hf.app ha)

/-! ## Section 5: Master Theorem & Public Theorems 1–3 (`Wave 107 Gen-217`) -/

private theorem oneExtendible_w107_master
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let e₀ := graph (vRank σ_O) (app r₀)
      let eSeq := iterOrdSeq r₀ e₀
      let dSeq := iterOrdSeq r₀ δstar
      let L₀ := graph (vRank σ_ω) (app r₀)
      let LSeq := iterOrdSeq r₀ L₀
      let M₀ := graph (vRank σ_sq) (app r₀)
      let MSeq := iterOrdSeq r₀ M₀
      -- Theorem 1: Exact 0-1 Indiscernibility Law on all four orbits
      (∀ A, A ∈ vRank H → app r₀ A = A → ∀ n, n ∈ omega V →
        (app eSeq n ∈ A ↔ app eSeq ∅ ∈ A) ∧
        (app dSeq n ∈ A ↔ app dSeq ∅ ∈ A) ∧
        (app LSeq n ∈ A ↔ app LSeq ∅ ∈ A) ∧
        (app MSeq n ∈ A ↔ app MSeq ∅ ∈ A)) ∧
      -- Theorem 1 Corollary: No r₀-fixed set splits any of the four orbits
      (∀ A, A ∈ vRank H → app r₀ A = A →
        ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          (app eSeq m ∈ A → app eSeq n ∉ A → False) ∧
          (app dSeq m ∈ A → app dSeq n ∉ A → False) ∧
          (app LSeq m ∈ A → app LSeq n ∉ A → False) ∧
          (app MSeq m ∈ A → app MSeq n ∉ A → False)) ∧
      -- Theorem 2: Constancy under every r₀-fixed ω-coloring
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col (vRank (succ σ_O)) (omega V) →
        ∀ n, n ∈ omega V → app col (app eSeq n) = app col (app eSeq ∅)) ∧
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col σ_O (omega V) →
        ∀ n, n ∈ omega V → app col (app dSeq n) = app col (app dSeq ∅)) ∧
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col (vRank σ_sq) (omega V) →
        ∀ n, n ∈ omega V → app col (app LSeq n) = app col (app LSeq ∅)) ∧
      -- Theorem 3: No r₀-fixed injection into ω on ImE, ImD, or ImL
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col (vRank (succ σ_O)) (omega V) →
        (∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          app col (app eSeq m) = app col (app eSeq n) → app eSeq m = app eSeq n) → False) ∧
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col σ_O (omega V) →
        (∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          app col (app dSeq m) = app col (app dSeq n) → app dSeq m = app dSeq n) → False) ∧
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col (vRank σ_sq) (omega V) →
        (∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          app col (app LSeq m) = app col (app LSeq n) → app LSeq m = app LSeq n) → False) := by
  obtain ⟨_, hκH, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let σ_ω : V := sigmaOPlusOmega σ_O
  let σ_sq : V := sigmaOPlusOmegaSq σ_O
  let e₀ : V := graph (vRank σ_O) (app r₀)
  let eSeq : V := iterOrdSeq r₀ e₀
  let L₀ : V := graph (vRank σ_ω) (app r₀)
  let LSeq : V := iterOrdSeq r₀ L₀
  let M₀ : V := graph (vRank σ_sq) (app r₀)
  let MSeq : V := iterOrdSeq r₀ M₀
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have dr₀ : T₁ (app r₀) := by definable
  -- σ_O, σ_ω, σ_sq properties & r₀-fixedness
  obtain ⟨oσ, hσH, hlimσ, hσ_fix, hρ_mem_σ, hρ_shift⟩ :=
    sigmaO_props_217 oκ oH ep cp er₀ hfixκ hstep (fun n hn => (hmem_all n hn).1) hasc
  have hcl_H : ∀ α, α ∈ H → sigmaOPlusOmega α ∈ H :=
    oneExtendible_target_closed_plus_omega_217 oκ oH ep cp
  have hcl_sq_H : ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H :=
    oneExtendible_target_closed_plus_omega_sq_217 oκ oH ep cp
  have hσωH : σ_ω ∈ H := hcl_H σ_O hσH
  have hσsqH : σ_sq ∈ H := hcl_sq_H σ_O hσH
  have ⟨oσω, hlimσω, hσ_in_σω, _⟩ := sigmaOPlusOmega_props_217 oσ
  have ⟨oσsq, _, _, hσω_in_σsq, _⟩ := sigmaOPlusOmegaSq_props_217 oσ
  have hσω_fix : app r₀ σ_ω = σ_ω :=
    r0_fixes_sigmaOPlusOmega_217 cH er₀ oσ hσH hσωH hσ_fix
  have hσsq_fix : app r₀ σ_sq = σ_sq :=
    r0_fixes_sigmaOPlusOmegaSq_217 cH er₀ oσ hσH hσsqH hσ_fix hcl_H
  -- Restricted embeddings e₀, L₀, M₀ and their ambient membership & fixed domains
  obtain ⟨he₀F, he₀_app, hVσ_fix⟩ := elementary_restrict_fixed_rank_217 cH er₀ oσ hσH hσ_fix
  obtain ⟨hL₀F, hL₀_app, _⟩ := elementary_restrict_fixed_rank_217 cH er₀ oσω hσωH hσω_fix
  obtain ⟨hM₀F, _, _⟩ := elementary_restrict_fixed_rank_217 cH er₀ oσsq hσsqH hσsq_fix
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  have hVσωM : vRank σ_ω ∈ vRank H := vRank_mem_vRank oH hσωH
  have hVσsqM : vRank σ_sq ∈ vRank H := vRank_mem_vRank oH hσsqH
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hsuccσH : succ σ_O ∈ H := cH.limit σ_O hσH
  have hsuccσM : succ σ_O ∈ vRank H := ord_mem_vRank oH hsuccσH
  have hVsuccσM : vRank (succ σ_O) ∈ vRank H := vRank_mem_vRank oH hsuccσH
  have hsuccσ_fix : app r₀ (succ σ_O) = succ σ_O := by
    rw [elem_fixes_succ_217 cH er₀ hσM hsuccσM, hσ_fix]
  have hVsuccσ_fix : app r₀ (vRank (succ σ_O)) = vRank (succ σ_O) :=
    (elementary_restrict_fixed_rank_217 cH er₀ oσ.succ hsuccσH hsuccσ_fix).2.2
  have hVσsq_fix : app r₀ (vRank σ_sq) = vRank σ_sq :=
    (elementary_restrict_fixed_rank_217 cH er₀ oσsq hσsqH hσsq_fix).2.2
  have he₀_in_Vsuccσ : e₀ ∈ vRank (succ σ_O) :=
    fun_mem_vRank_succ_of_limit_217 oσ hlimσ he₀F
  have he₀M : e₀ ∈ vRank H := hTH _ hVsuccσM _ he₀_in_Vsuccσ
  have hL₀_in_Vσsq : L₀ ∈ vRank σ_sq := by
    have hL₀_in_Vsuccσω : L₀ ∈ vRank (succ σ_ω) :=
      fun_mem_vRank_succ_of_limit_217 oσω hlimσω hL₀F
    have hsucc_in_σsq : succ σ_ω ∈ σ_sq := (sigmaOPlusOmegaSq_props_217 oσ).2.1.2.2 σ_ω hσω_in_σsq
    exact vRank_mono_mem oσsq hsucc_in_σsq L₀ hL₀_in_Vsuccσω
  have hL₀M : L₀ ∈ vRank H := hTH _ hVσsqM _ hL₀_in_Vσsq
  have hM₀M : M₀ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hVσsqM hVσsqM) M₀ (mem_funcs.mpr hM₀F)
  -- Construct least moved ordinal δ* ∈ σ_O with κ ⊆ δ*
  have hκ_sub_ρ0 : κ ⊆ ρ ∅ := by
    have h := oneExtendible_kappa_sub_kRank_trace oκ oH ep cp
    have hu0 : app uSeq ∅ = trace p κ κ := by
      unfold uSeq iterOrdSeq; rw [omegaRec_zero dr₀]
    simpa [ρ, hu0] using h
  let S := sep σ_O (fun δ => κ ⊆ δ ∧ app r₀ δ ≠ δ)
  have hρ0_S : ρ ∅ ∈ S := (mem_sep (by definable)).mpr
    ⟨hρ_mem_σ ∅ empty_mem_omega, hκ_sub_ρ0, fun heq => by
      have h1 : app r₀ (ρ ∅) = ρ (succ ∅) := hρ_shift ∅ empty_mem_omega
      rw [heq] at h1
      have hlt : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
      rw [← h1] at hlt
      exact mem_not_self (ρ ∅) hlt⟩
  have hSne : S ≠ ∅ := fun h => not_mem_empty (ρ ∅) (h ▸ hρ0_S)
  obtain ⟨δstar, hδS, hδmin⟩ := foundation hSne
  obtain ⟨hδσ, hκ_sub_δ, hδ_mov⟩ := (mem_sep (by definable)).mp hδS
  have oδ : Ord δstar := oσ.mem hδσ
  have hδH : δstar ∈ H := oH.mem_trans hσH hδσ
  have hδM : δstar ∈ vRank H := ord_mem_vRank oH hδH
  have hδ_lt_rδ : δstar ∈ app r₀ δstar := by
    have hle : δstar ⊆ app r₀ δstar := elem_ord_self_sub_217 cH er₀ hδH
    have o_rδ : Ord (app r₀ δstar) :=
      (isOrdM_iff hTH (er₀.1.app hδM)).mp <|
        (up_emb1_217 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
          cH er₀ hδM).mp ((isOrdM_iff hTH hδM).mpr oδ)
    rcases oδ.trichotomy o_rδ with h | h | h
    · exact h
    · exact (hδ_mov h.symm).elim
    · exact (mem_not_self _ (hle _ h)).elim
  have hδ_least : ∀ α, α ∈ δstar → κ ⊆ α → app r₀ α = α := fun α hαδ hκα =>
    Classical.byContradiction fun hne =>
      hδmin α hαδ ((mem_sep (by definable)).mpr ⟨oσ.1 _ hδσ _ hαδ, hκα, hne⟩)
  let dSeq := iterOrdSeq r₀ δstar
  -- Pairwise distinctness of 0 and 1 iterates for eSeq, dSeq, LSeq
  have hd_zero : app dSeq ∅ = δstar := by unfold dSeq iterOrdSeq; rw [omegaRec_zero dr₀]
  have hd_one : app dSeq (succ ∅) = app r₀ δstar := by
    unfold dSeq iterOrdSeq; rw [omegaRec_succ dr₀ empty_mem_omega, omegaRec_zero dr₀]
  have hd_ne01 : app dSeq ∅ ≠ app dSeq (succ ∅) := fun heq => by
    rw [hd_zero, hd_one] at heq
    exact hδ_mov heq.symm
  have he_zero : app eSeq ∅ = e₀ := by unfold eSeq iterOrdSeq; rw [omegaRec_zero dr₀]
  have he_one : app eSeq (succ ∅) = app r₀ e₀ := by
    unfold eSeq iterOrdSeq; rw [omegaRec_succ dr₀ empty_mem_omega, omegaRec_zero dr₀]
  have hL_zero : app LSeq ∅ = L₀ := by unfold LSeq iterOrdSeq; rw [omegaRec_zero dr₀]
  have hL_one : app LSeq (succ ∅) = app r₀ L₀ := by
    unfold LSeq iterOrdSeq; rw [omegaRec_succ dr₀ empty_mem_omega, omegaRec_zero dr₀]
  have dpL : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ α, α ∈ i.1.2 →
        (∀ z, z ∈ M → z ∈ i.1.1.2 → z ∈ α) → op α α ∈ i.2) :=
    UP.ball isVM_tr217 UT.last.old
      (UP.imp (UP.all (UP.imp (UP.mem .last UT.last.old.old.old.old) (UP.mem .last UT.last.old)))
        (UP.opMem isVM_tr217 .last .last UT.last.old))
  have he_ne01 : app eSeq ∅ ≠ app eSeq (succ ∅) := fun heq => by
    rw [he_zero, he_one] at heq
    have hsrc : ∀ α, α ∈ δstar → (∀ z, z ∈ vRank H → z ∈ κ → z ∈ α) → op α α ∈ e₀ := by
      intro α hα hsub
      have hκα : κ ⊆ α := fun z hz => hsub z (hTH _ hκM _ hz) hz
      exact he₀F.op_mem.mpr ⟨ord_mem_vRank oσ (oσ.1 _ hδσ _ hα), by rw [he₀_app α (ord_mem_vRank oσ (oσ.1 _ hδσ _ hα))]; exact (hδ_least α hα hκα).symm⟩
    have htgt := (up_emb3_217
      (p := fun M k' d' e' => ∀ α, α ∈ d' → (∀ z, z ∈ M → z ∈ k' → z ∈ α) → op α α ∈ e')
      dpL cH er₀ hκM hδM he₀M).mp hsrc
    rw [hfixκ] at htgt
    have hop : op δstar δstar ∈ app r₀ e₀ := htgt δstar hδ_lt_rδ (fun z _ hz => hκ_sub_δ z hz)
    rw [← heq] at hop
    have hval := (he₀F.op_mem.mp hop).2.symm
    rw [he₀_app δstar (ord_mem_vRank oσ hδσ)] at hval
    exact hδ_mov hval
  have hL_ne01 : app LSeq ∅ ≠ app LSeq (succ ∅) := fun heq => by
    rw [hL_zero, hL_one] at heq
    have hsrc : ∀ α, α ∈ δstar → (∀ z, z ∈ vRank H → z ∈ κ → z ∈ α) → op α α ∈ L₀ := by
      intro α hα hsub
      have hκα : κ ⊆ α := fun z hz => hsub z (hTH _ hκM _ hz) hz
      have hα_σω : α ∈ σ_ω := oσω.1 _ hσ_in_σω _ (oσ.1 _ hδσ _ hα)
      exact hL₀F.op_mem.mpr ⟨ord_mem_vRank oσω hα_σω, by rw [hL₀_app α (ord_mem_vRank oσω hα_σω)]; exact (hδ_least α hα hκα).symm⟩
    have htgt := (up_emb3_217
      (p := fun M k' d' e' => ∀ α, α ∈ d' → (∀ z, z ∈ M → z ∈ k' → z ∈ α) → op α α ∈ e')
      dpL cH er₀ hκM hδM hL₀M).mp hsrc
    rw [hfixκ] at htgt
    have hop : op δstar δstar ∈ app r₀ L₀ := htgt δstar hδ_lt_rδ (fun z _ hz => hκ_sub_δ z hz)
    rw [← heq] at hop
    have hval := (hL₀F.op_mem.mp hop).2.symm
    rw [hL₀_app δstar (ord_mem_vRank oσω (oσω.1 _ hσ_in_σω _ hδσ))] at hval
    exact hδ_mov hval
  -- Assemble all three theorems from the generic pure-ZF lemmas
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hAM hAfix n hn
    exact ⟨iterOrdSeq_r0_fixed_zero_one_law_217 cH er₀ he₀M hAM hAfix n hn,
      iterOrdSeq_r0_fixed_zero_one_law_217 cH er₀ hδM hAM hAfix n hn,
      iterOrdSeq_r0_fixed_zero_one_law_217 cH er₀ hL₀M hAM hAfix n hn,
      iterOrdSeq_r0_fixed_zero_one_law_217 cH er₀ hM₀M hAM hAfix n hn⟩
  · intro A hAM hAfix m hm n hn
    exact ⟨iterOrdSeq_r0_fixed_no_split_217 cH er₀ he₀M hAM hAfix hm hn,
      iterOrdSeq_r0_fixed_no_split_217 cH er₀ hδM hAM hAfix hm hn,
      iterOrdSeq_r0_fixed_no_split_217 cH er₀ hL₀M hAM hAfix hm hn,
      iterOrdSeq_r0_fixed_no_split_217 cH er₀ hM₀M hAM hAfix hm hn⟩
  · intro col hcolM hcolfix hcolF n hn
    exact iterOrdSeq_r0_fixed_omega_coloring_constant_217
      cH er₀ hVsuccσM hVsuccσ_fix he₀_in_Vsuccσ hcolM hcolfix hcolF n hn
  · intro col hcolM hcolfix hcolF n hn
    exact iterOrdSeq_r0_fixed_omega_coloring_constant_217
      cH er₀ hσM hσ_fix hδσ hcolM hcolfix hcolF n hn
  · intro col hcolM hcolfix hcolF n hn
    exact iterOrdSeq_r0_fixed_omega_coloring_constant_217
      cH er₀ hVσsqM hVσsq_fix hL₀_in_Vσsq hcolM hcolfix hcolF n hn
  · intro col hcolM hcolfix hcolF hinj
    exact iterOrdSeq_r0_fixed_no_injection_to_omega_217
      cH er₀ hVsuccσM hVsuccσ_fix he₀_in_Vsuccσ he_ne01 hcolM hcolfix hcolF hinj
  · intro col hcolM hcolfix hcolF hinj
    exact iterOrdSeq_r0_fixed_no_injection_to_omega_217
      cH er₀ hσM hσ_fix hδσ hd_ne01 hcolM hcolfix hcolF hinj
  · intro col hcolM hcolfix hcolF hinj
    exact iterOrdSeq_r0_fixed_no_injection_to_omega_217
      cH er₀ hVσsqM hVσsq_fix hL₀_in_Vσsq hL_ne01 hcolM hcolfix hcolF hinj

/-- **Theorem 1 (`Wave 107 Gen-217`)**:
Exact 0-1 Indiscernibility Law for EVERY `r₀`-fixed set `A ∈ vRank H` simultaneously across
ALL FOUR Laver orbits `eSeq, dSeq, LSeq, MSeq`. -/
theorem oneExtendible_intI3_laver_orbit_r0_fixed_zero_one_law
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ A, A ∈ vRank H → app r₀ A = A → ∀ n, n ∈ omega V →
        (app eSeq n ∈ A ↔ app eSeq ∅ ∈ A) ∧
        (app dSeq n ∈ A ↔ app dSeq ∅ ∈ A) ∧
        (app LSeq n ∈ A ↔ app LSeq ∅ ∈ A) ∧
        (app MSeq n ∈ A ↔ app MSeq ∅ ∈ A) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, h01, _, _, _, _, _, _, _⟩ :=
    oneExtendible_w107_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, h01⟩

/-- **Theorem 1 Corollary (`Wave 107 Gen-217`, `⊢ False`)**:
No `r₀`-fixed set `A ∈ vRank H` can split ANY two members of `eSeq`, `dSeq`, `LSeq`, or `MSeq`. -/
theorem no_1extendible_intI3_with_r0_fixed_set_splitting_laver_orbit
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ A, A ∈ vRank H → app r₀ A = A →
        ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          (app eSeq m ∈ A → app eSeq n ∉ A → False) ∧
          (app dSeq m ∈ A → app dSeq n ∉ A → False) ∧
          (app LSeq m ∈ A → app LSeq n ∉ A → False) ∧
          (app MSeq m ∈ A → app MSeq n ∉ A → False) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, hnosplit, _, _, _, _, _, _⟩ :=
    oneExtendible_w107_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hnosplit⟩

/-- **Theorem 2 (`Wave 107 Gen-217`)**:
Every `r₀`-fixed `ω`-coloring `col ∈ vRank H` is strictly monochromatic on `eSeq`
(`vRank (succ σ_O) → ω`), `dSeq` (`σ_O → ω`), and `LSeq` (`vRank σ_sq → ω`). -/
theorem oneExtendible_intI3_r0_fixed_omega_coloring_constant_on_laver_orbits
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col (vRank (succ σ_O)) (omega V) →
        ∀ n, n ∈ omega V → app col (app eSeq n) = app col (app eSeq ∅)) ∧
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col σ_O (omega V) →
        ∀ n, n ∈ omega V → app col (app dSeq n) = app col (app dSeq ∅)) ∧
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col (vRank σ_sq) (omega V) →
        ∀ n, n ∈ omega V → app col (app LSeq n) = app col (app LSeq ∅)) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, hcE, hcD, hcL, _, _, _⟩ :=
    oneExtendible_w107_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hcE, hcD, hcL⟩

/-- **Theorem 2 Corollary (`Wave 107 Gen-217`, `⊢ False`)**:
No `r₀`-fixed `ω`-coloring can assign distinct colors to ANY two iterates of `eSeq`, `dSeq`,
or `LSeq`. -/
theorem no_1extendible_intI3_with_r0_fixed_omega_coloring_separating_laver_orbit
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col (vRank (succ σ_O)) (omega V) →
        ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          app col (app eSeq m) ≠ app col (app eSeq n) → False) ∧
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col σ_O (omega V) →
        ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          app col (app dSeq m) ≠ app col (app dSeq n) → False) ∧
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col (vRank σ_sq) (omega V) →
        ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          app col (app LSeq m) ≠ app col (app LSeq n) → False) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, hcE, hcD, hcL, _, _, _⟩ :=
    oneExtendible_w107_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun col hM hF hFun m hm n hn hne => hne ((hcE col hM hF hFun m hm).trans (hcE col hM hF hFun n hn).symm),
    fun col hM hF hFun m hm n hn hne => hne ((hcD col hM hF hFun m hm).trans (hcD col hM hF hFun n hn).symm),
    fun col hM hF hFun m hm n hn hne => hne ((hcL col hM hF hFun m hm).trans (hcL col hM hF hFun n hn).symm)⟩

/-- **Theorem 3 (`Wave 107 Gen-217`, `⊢ False`)**:
No `r₀`-fixed function `col ∈ vRank H` mapping `vRank (succ σ_O) → ω` (resp. `σ_O → ω`,
`vRank σ_sq → ω`) can be injective on `eSeq` (resp. `dSeq`, `LSeq`). -/
theorem no_1extendible_intI3_with_r0_fixed_injection_from_laver_orbit_to_omega
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col (vRank (succ σ_O)) (omega V) →
        (∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          app col (app eSeq m) = app col (app eSeq n) → app eSeq m = app eSeq n) → False) ∧
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col σ_O (omega V) →
        (∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          app col (app dSeq m) = app col (app dSeq n) → app dSeq m = app dSeq n) → False) ∧
      (∀ col, col ∈ vRank H → app r₀ col = col →
        IsFun col (vRank σ_sq) (omega V) →
        (∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          app col (app LSeq m) = app col (app LSeq n) → app LSeq m = app LSeq n) → False) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, _, hiE, hiD, hiL⟩ :=
    oneExtendible_w107_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hiE, hiD, hiL⟩

end OneExtendibleTRLaverOrbitIndiscernibilityAndZeroOneLawCliff

/-! ## Section 6: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_laver_orbit_r0_fixed_zero_one_law
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀ δstar,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ A, A ∈ vRank H → app r₀ A = A → ∀ n, n ∈ omega V →
          (app eSeq n ∈ A ↔ app eSeq ∅ ∈ A) ∧
          (app dSeq n ∈ A ↔ app dSeq ∅ ∈ A) ∧
          (app LSeq n ∈ A ↔ app LSeq ∅ ∈ A) ∧
          (app MSeq n ∈ A ↔ app MSeq ∅ ∈ A) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_laver_orbit_r0_fixed_zero_one_law oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_set_splitting_laver_orbit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀ δstar,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ A, A ∈ vRank H → app r₀ A = A →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
            (app eSeq m ∈ A → app eSeq n ∉ A → False) ∧
            (app dSeq m ∈ A → app dSeq n ∉ A → False) ∧
            (app LSeq m ∈ A → app LSeq n ∉ A → False) ∧
            (app MSeq m ∈ A → app MSeq n ∉ A → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_set_splitting_laver_orbit oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_omega_coloring_constant_on_laver_orbits
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀ δstar,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        (∀ col, col ∈ vRank H → app r₀ col = col →
          IsFun col (vRank (succ σ_O)) (omega V) →
          ∀ n, n ∈ omega V → app col (app eSeq n) = app col (app eSeq ∅)) ∧
        (∀ col, col ∈ vRank H → app r₀ col = col →
          IsFun col σ_O (omega V) →
          ∀ n, n ∈ omega V → app col (app dSeq n) = app col (app dSeq ∅)) ∧
        (∀ col, col ∈ vRank H → app r₀ col = col →
          IsFun col (vRank σ_sq) (omega V) →
          ∀ n, n ∈ omega V → app col (app LSeq n) = app col (app LSeq ∅)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_omega_coloring_constant_on_laver_orbits oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_omega_coloring_separating_laver_orbit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀ δstar,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        (∀ col, col ∈ vRank H → app r₀ col = col →
          IsFun col (vRank (succ σ_O)) (omega V) →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
            app col (app eSeq m) ≠ app col (app eSeq n) → False) ∧
        (∀ col, col ∈ vRank H → app r₀ col = col →
          IsFun col σ_O (omega V) →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
            app col (app dSeq m) ≠ app col (app dSeq n) → False) ∧
        (∀ col, col ∈ vRank H → app r₀ col = col →
          IsFun col (vRank σ_sq) (omega V) →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
            app col (app LSeq m) ≠ app col (app LSeq n) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_omega_coloring_separating_laver_orbit oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_injection_from_laver_orbit_to_omega
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀ δstar,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        (∀ col, col ∈ vRank H → app r₀ col = col →
          IsFun col (vRank (succ σ_O)) (omega V) →
          (∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
            app col (app eSeq m) = app col (app eSeq n) → app eSeq m = app eSeq n) → False) ∧
        (∀ col, col ∈ vRank H → app r₀ col = col →
          IsFun col σ_O (omega V) →
          (∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
            app col (app dSeq m) = app col (app dSeq n) → app dSeq m = app dSeq n) → False) ∧
        (∀ col, col ∈ vRank H → app r₀ col = col →
          IsFun col (vRank σ_sq) (omega V) →
          (∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
            app col (app LSeq m) = app col (app LSeq n) → app LSeq m = app LSeq n) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_injection_from_laver_orbit_to_omega oκ oH ep cp hq cqc hcκ

end
end Bk
