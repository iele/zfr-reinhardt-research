import OneExtendibleTRAllNatVSigmaOAndMeasureCliff

/-!
# Pure-`ZF` Single `1-ext(κ, H, p)` Witness `V_{σ_O + ω} ≺ V_{σ_O + ω}`, No `r₀`-Fixed Pointwise-Fixed Sequence Entering `[ρ ∅, σ_O)`, & No `r₀`-Fixed Well-Ordering / Choice on `V_{σ_O + ω}` Cliff
(`Wave 94 Gen-204`, `Track XXXII`, `LW-620`)

45th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRVSigmaOPlusOmegaAndNoFixedSeqCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

Building directly on Wave 93 (`OneExtendibleTRAllNatVSigmaOAndMeasureCliff`):
From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`, and
`sigmaOPlusOmega σ_O := un (repl (omega V) (app (omegaRec σ_O succ)))` (i.e., `σ_O + ω`).

We prove in pure `ZF`:
1. **`oneExtendible_intI3_forces_VsigmaO_plus_omega_elem`** (Theorem 1):
   - First proves `∀ α, α ∈ κ → sigmaOPlusOmega α ∈ κ` (via `p : V_{κ+1} → V_{H+1}`
     and `CriticalAt p κ`), then pushes `∀ α ∈ κ, ∃ μ ∈ κ, IsLimitOrd μ ∧ α ∈ μ`
     through `p` to get `∀ α, α ∈ H → sigmaOPlusOmega α ∈ H`, hence **`σ_O + ω ∈ H`**!
   - Proves `Ord (σ_O + ω)`, `IsLimitOrd (σ_O + ω)`, `σ_O ∈ σ_O + ω`,
     `σ_O + ω ∈ H`, `app r₀ (σ_O + ω) = σ_O + ω`,
     `app r₀ (vRank (σ_O + ω)) = vRank (σ_O + ω)`,
     `Elementary (vRank (σ_O + ω)) (graph (vRank (σ_O + ω)) (app r₀))`,
     and pointwise agreement with `app r₀` on `vRank (σ_O + ω)`.
2. **`no_1extendible_intI3_with_r0_fixed_pointwise_fixed_seq_entering_interval`** (Theorem 2, `⊢ False`):
   - For ANY `Ord γ` (`γ ∈ vRank H`) that is pointwise fixed by `r₀`
     (`∀ β, β ∈ γ → app r₀ β = β`) and ANY `r₀`-fixed function `f ∈ vRank H`
     (`app r₀ f = f`, `IsFun f γ σ_O`), `f` CANNOT take ANY value in `[ρ ∅, σ_O)`
     (`∀ β, β ∈ γ → ρ ∅ ⊆ app f β → False`).
   - Corollary **`no_1extendible_intI3_with_r0_fixed_omega_cofinal_in_sigmaO`**:
     NO `r₀`-fixed `ω`-sequence `f : ω → σ_O` in `vRank H` can enter `[ρ ∅, σ_O)`
     or be cofinal in `σ_O` (`⊢ False`).
3. **`no_1extendible_intI3_with_r0_fixed_wellordering_or_choice_on_VsigmaO_plus_omega`** (Theorem 3, `⊢ False`):
   - NO `r₀`-fixed strict well-ordering `W ∈ vRank H` of `vRank (σ_O + ω)` AND
   - NO `r₀`-fixed choice function `C ∈ vRank H` on nonempty subsets of `vRank (σ_O + ω)`
     can exist (`⊢ False`).
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRVSigmaOPlusOmegaAndNoFixedSeqCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Pure-`ZF` Transfinite Ordinal Sum `α + ω` -/

/-- The pure-`ZF` transfinite ordinal sum `α + ω = ⋃_{n ∈ ω} succ^n(α)`. -/
def sigmaOPlusOmega (α : V) : V :=
  un (repl (omega V) (app (omegaRec α succ)))

private theorem omegaRec_succ_props_204 {α : V} (oα : Ord α) :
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

private theorem sigmaOPlusOmega_props_204 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmega α) ∧
    IsLimitOrd (sigmaOPlusOmega α) ∧
    α ∈ sigmaOPlusOmega α ∧
    (∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α succ) n) := by
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hp := omegaRec_succ_props_204 oα
  have hiff : ∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app seq n := fun x => by
    unfold sigmaOPlusOmega
    constructor
    · intro h
      obtain ⟨u, hu, hxu⟩ := mem_un.mp h
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
      exact ⟨n, hn, hxu⟩
    · rintro ⟨n, hn, hxn⟩
      exact mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hxn⟩
  have hord : Ord (sigmaOPlusOmega α) := by
    refine ord_un_of_ord_members fun y hy => ?_
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
    exact (hp n hn).1
  have hα_mem : α ∈ sigmaOPlusOmega α :=
    (hiff α).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, by
      rw [hs ∅ empty_mem_omega, h0]; exact self_mem_succ α⟩
  have h0_mem : (∅ : V) ∈ sigmaOPlusOmega α := by
    rcases (ord_empty.trichotomy oα) with hlt | heq | hgt
    · exact hord.mem_trans hα_mem hlt
    · exact heq ▸ hα_mem
    · exact (ZF.empty_ax α hgt).elim
  have hsucc_mem : ∀ x, x ∈ sigmaOPlusOmega α → succ x ∈ sigmaOPlusOmega α := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
    refine (hiff (succ x)).mpr ⟨succ n, succ_mem_omega hn, ?_⟩
    rw [hs n hn]
    have hsucc_sub : succ x ⊆ app seq n := fun t ht => by
      rcases mem_succ.mp ht with ht | rfl
      · exact (hp n hn).1.1 _ hxn t ht
      · exact hxn
    by_cases heq : succ x = app seq n
    · exact heq ▸ self_mem_succ _
    · exact mem_succ.mpr (Or.inl ((hord.mem hx).succ.mem_of_subset_ne (hp n hn).1 hsucc_sub heq))
  exact ⟨hord, ⟨hord, h0_mem, hsucc_mem⟩, hα_mem, hiff⟩

/-! ## Section 1: Local Elementarity & Restriction Helpers -/

private theorem isVM_tr204 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_204 {p : V → V → Prop}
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

private theorem up_emb2_204 {p : V → V → V → Prop}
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

private theorem up_emb3_204 {p : V → V → V → V → Prop}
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
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more)
      ((((), app r x), app r y), app r z) :=
    (((InM.nil _ ()).more (er.1.app hx)).more (er.1.app hy)).more (er.1.app hz)
  have hvM : ∀ k, v ((((), x), y), z) k ∈ vRank H := fun k =>
    match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz
  have h3 := er.2 φ (v ((((), x), y), z)) hvM
  have hfun : (fun k => app r (v ((((), x), y), z) k)) =
      v ((((), app r x), app r y), app r z) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem up_emb4_204 {p : V → V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {H r x y z w : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hz : z ∈ vRank H) (hw : w ∈ vRank H) :
    p (vRank H) x y z w ↔ p (vRank H) (app r x) (app r y) (app r z) (app r w) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
    match k with
    | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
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
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more) (((((), x), y), z), w) :=
    ((((InM.nil _ ()).more hx).more hy).more hz).more hw
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more)
      (((((), app r x), app r y), app r z), app r w) :=
    ((((InM.nil _ ()).more (er.1.app hx)).more (er.1.app hy)).more (er.1.app hz)).more (er.1.app hw)
  have hvM : ∀ k, v (((((), x), y), z), w) k ∈ vRank H := fun k =>
    match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz | ⟨3, _⟩ => hw
  have h3 := er.2 φ (v (((((), x), y), z), w)) hvM
  have hfun : (fun k => app r (v (((((), x), y), z), w) k)) =
      v (((((), app r x), app r y), app r z), app r w) := by
    funext k; match k with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem elem_op_mem_204 {H r x y f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hf : f ∈ vRank H) :
    op x y ∈ f ↔ op (app r x) (app r y) ∈ app r f :=
  up_emb3_204 (p := fun _ x' y' f' => op x' y' ∈ f')
    (UP.opMem isVM_tr204 UT.last.old.old UT.last.old .last) cH er hx hy hf

private theorem elem_app_eq_204 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f) (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hop_r : op (app r x) (app r y) ∈ app r f :=
    (elem_op_mem_204 cH er hx hy hf).mp hmem
  have huniq_r : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y := by
    have dp : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
      UP.all (UP.imp (UP.opMem isVM_tr204 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))
    exact (up_emb3_204 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      dp cH er hf hx hy).mp huniq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine desc_eq hop_r fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact huniq_r z hzM hz

private theorem elem_fixes_empty_204 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have oH : Ord H := cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem empty_mem_omega)
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_204 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_204 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_204 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_204 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_204 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_204 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_204 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_204 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_204 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_204 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr204 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_204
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
  have hsub2 : app r (omega V) ⊆ omega V := by
    intro x hx
    have hxM : x ∈ vRank H := hTH _ (er.1.app hwM) x hx
    rcases (hord_rw.mem hx).trichotomy ord_omega with hlt | heq | hgt
    · exact hlt
    · exfalso
      rcases hlim_rw x hx with h0 | ⟨y, _, hxe⟩
      · have hx0 : x = ∅ := ext fun z => ⟨fun hz => (h0 z (hTH _ hxM z hz) hz).elim,
          fun hz => (not_mem_empty z hz).elim⟩
        have he : (∅ : V) ∈ omega V := empty_mem_omega
        rw [← hx0, heq] at he; exact mem_not_self _ he
      · have hy_ω : y ∈ omega V := by rw [← heq, hxe]; exact self_mem_succ y
        have hsy_ω : succ y ∈ omega V := succ_mem_omega hy_ω
        rw [← hxe, heq] at hsy_ω; exact mem_not_self _ hsy_ω
    · exfalso
      have hω_rw : omega V ∈ app r (omega V) := hord_rw.mem_trans hx hgt
      rcases hlim_rw (omega V) hω_rw with h0 | ⟨y, _, hωe⟩
      · have hω0 : omega V = ∅ := ext fun z => ⟨fun hz => (h0 z (hTH _ hwM z hz) hz).elim,
          fun hz => (not_mem_empty z hz).elim⟩
        have he : (∅ : V) ∈ omega V := empty_mem_omega
        rw [hω0] at he; exact not_mem_empty ∅ he
      · have hy_ω : y ∈ omega V := by rw [hωe]; exact self_mem_succ y
        have hsy_ω : succ y ∈ omega V := succ_mem_omega hy_ω
        rw [← hωe] at hsy_ω; exact mem_not_self _ hsy_ω
  exact ext fun x => ⟨fun hx => hsub2 x hx, fun hx => hsub1 x hx⟩

private def swapTop2_204 : {ι : Type} → Option (Option ι) → Option (Option ι)
  | _, none => some none
  | _, some none => none
  | _, some (some i) => some (some i)

private def Formula.rel2_204 : {ι : Type} → Formula ι → Formula (Option ι)
  | _, .mem a b => .mem (some a) (some b)
  | _, .eq a b => .eq (some a) (some b)
  | _, .neg φ => .neg φ.rel2_204
  | _, .and φ ψ => .and φ.rel2_204 ψ.rel2_204
  | _, .all φ => .all (.imp (.mem none (some none)) (φ.rel2_204.ren swapTop2_204))

private theorem sat_ren_local_204 {M : V} {α β : Type} (φ : Formula α)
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

private theorem Formula.sat_rel2_204 {M N : V} (hM : TransSet M) (hMN : M ∈ N) (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.rel2_204.sat N (extendEnv v M) ↔ φ.sat M v)
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel2_204 hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel2_204 hM hMN hN φ v hv) (Formula.sat_rel2_204 hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel2_204, Formula.sat, Formula.sat_imp]
      constructor
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := (sat_ren_local_204 (M := N) φ.rel2_204 swapTop2_204
          (extendEnv (extendEnv v M) x)).mp (h x hxN hxM)
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_204) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel2_204 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mp h1
      · intro h x _ hxM
        refine (sat_ren_local_204 (M := N) φ.rel2_204 swapTop2_204
          (extendEnv (extendEnv v M) x)).mpr ?_
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_204) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel2_204 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mpr (h x hxM)

private theorem elementary_restrict_fixed_rank_204 {H r lam : V}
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
    have h1 := (up_emb2_204 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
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
    have hL := Formula.sat_rel2_204 (trans_vRank olam) hVlamM hM φ v hv
    have hv' : ∀ i, app r' (v i) ∈ vRank lam := fun i => hr'_fun.app (hv i)
    have hR := Formula.sat_rel2_204 (trans_vRank olam) hVlamM hM φ (fun i => app r' (v i)) hv'
    have hvM : ∀ i, extendEnv v (vRank lam) i ∈ vRank H := fun
      | none => hVlamM
      | some i => hM _ hVlamM _ (hv i)
    have hmid := er.2 φ.rel2_204 (extendEnv v (vRank lam)) hvM
    have heq : (fun i => app r (extendEnv v (vRank lam) i)) =
        extendEnv (fun i => app r' (v i)) (vRank lam) := by
      funext i; cases i with
      | none => exact hr_Vlam
      | some j => exact (happ (v j) (hv j)).symm
    rw [heq] at hmid
    exact hL.symm.trans (hmid.trans hR)
  exact ⟨⟨hr'_fun, helem⟩, happ, hr_Vlam⟩

private theorem r0_fixes_no_ord_in_interval_204 {H r₀ κ : V} {ρ : V → V}
    (dρ : T₁ ρ)
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oKS : Ord (ketonenSup κ)) (hKSH : ketonenSup κ ∈ H)
    (hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ)
    (hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n)) :
    let σ_O := un (repl (omega V) ρ)
    ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False := by
  intro σ_O α hge hα hfix
  have hM : TransSet (vRank H) := trans_vRank cH.ord
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank cH.ord hKSH
  have hσ_iff : ∀ x, x ∈ σ_O ↔ ∃ n, n ∈ omega V ∧ x ∈ ρ n := fun x => by
    unfold σ_O
    exact ⟨fun h => by
        obtain ⟨s, hs, hxs⟩ := mem_un.mp h
        obtain ⟨n, hn, rfl⟩ := (mem_repl dρ).mp hs
        exact ⟨n, hn, hxs⟩,
      fun ⟨n, hn, hxn⟩ => mem_un.mpr ⟨ρ n, (mem_repl dρ).mpr ⟨n, hn, rfl⟩, hxn⟩⟩
  have hα_KS : α ∈ ketonenSup κ := by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact oKS.1 _ (hρ_KS n hn) α hαn
  have hαM : α ∈ vRank H := hM _ hKSM α hα_KS
  have hρ_sub : ∀ n, n ∈ omega V → ρ n ⊆ α := by
    refine omega_induction (fun n => ρ n ⊆ α) (by definable) hge ?_
    intro k hk ih
    have hρkM : ρ k ∈ vRank H := hM _ hKSM _ (hρ_KS k hk)
    have hpres := (up_emb2_204
      (p := fun M a b => ∀ z, z ∈ M → z ∈ a → z ∈ b)
      (UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.mem .last UT.last.old)))
      cH er₀ hρkM hαM).mp (fun z _ hz => ih z hz)
    rw [hρ_shift k hk, hfix] at hpres
    intro z hz
    exact hpres z (hM _ (hM _ hKSM _ (hρ_KS (succ k) (succ_mem_omega hk))) z hz) hz
  obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
  exact mem_not_self α (hρ_sub n hn α hαn)

/-! ## Section 2: `1-ext(κ, H, p)` Closure of `κ` and `H` Under `α ↦ α + ω` -/

private theorem up_mem_vRank_limit_204 {σ a b : V}
    (oσ : Ord σ) (hsucc : ∀ α, α ∈ σ → succ α ∈ σ)
    (ha : a ∈ vRank σ) (hb : b ∈ vRank σ) : up a b ∈ vRank σ := by
  obtain ⟨α, hα, haα⟩ := (mem_vRank_iff oσ).mp ha
  obtain ⟨β, hβ, hbβ⟩ := (mem_vRank_iff oσ).mp hb
  have hmax : ∃ γ, γ ∈ σ ∧ a ∈ vRank γ ∧ b ∈ vRank γ := by
    rcases (oσ.mem hα).trichotomy (oσ.mem hβ) with hlt | heq | hgt
    · have haβ : a ⊆ vRank β := fun z hz => by
        obtain ⟨γ, hγ, hzγ⟩ := (mem_vRank_iff (oσ.mem hα)).mp (haα z hz)
        exact (mem_vRank_iff (oσ.mem hβ)).mpr ⟨γ, (oσ.mem hβ).mem_trans hlt hγ, hzγ⟩
      exact ⟨succ β, hsucc β hβ,
        by rw [vRank_succ (oσ.mem hβ)]; exact mem_pow.mpr haβ,
        by rw [vRank_succ (oσ.mem hβ)]; exact mem_pow.mpr hbβ⟩
    · exact ⟨succ α, hsucc α hα,
        by rw [vRank_succ (oσ.mem hα)]; exact mem_pow.mpr haα,
        by rw [vRank_succ (oσ.mem hα)]; exact mem_pow.mpr (heq ▸ hbβ)⟩
    · have hbα : b ⊆ vRank α := fun z hz => by
        obtain ⟨γ, hγ, hzγ⟩ := (mem_vRank_iff (oσ.mem hβ)).mp (hbβ z hz)
        exact (mem_vRank_iff (oσ.mem hα)).mpr ⟨γ, (oσ.mem hα).mem_trans hgt hγ, hzγ⟩
      exact ⟨succ α, hsucc α hα,
        by rw [vRank_succ (oσ.mem hα)]; exact mem_pow.mpr haα,
        by rw [vRank_succ (oσ.mem hα)]; exact mem_pow.mpr hbα⟩
  obtain ⟨γ, hγ, haγ, hbγ⟩ := hmax
  have hsub : up a b ⊆ vRank γ := fun z hz => by
    rcases mem_up.mp hz with rfl | rfl
    · exact haγ
    · exact hbγ
  exact (mem_vRank_iff oσ).mpr ⟨γ, hγ, hsub⟩

private theorem op_mem_vRank_limit_204 {σ a b : V}
    (oσ : Ord σ) (hsucc : ∀ α, α ∈ σ → succ α ∈ σ)
    (ha : a ∈ vRank σ) (hb : b ∈ vRank σ) : op a b ∈ vRank σ :=
  up_mem_vRank_limit_204 oσ hsucc
    (up_mem_vRank_limit_204 oσ hsucc ha ha)
    (up_mem_vRank_limit_204 oσ hsucc ha hb)

/-- From a single `1-ext(κ, H, p)` witness, `∀ α ∈ κ, α + ω ∈ κ` and `∀ α ∈ H, α + ω ∈ H`. -/
private theorem oneExtendible_target_closed_plus_omega_204 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ H → sigmaOPlusOmega α ∈ H := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hTH : TransSet (vRank (succ H)) := trans_vRank oH.succ
  have hω_κ : omega V ∈ κ := cκ.omega_mem
  have hω_VK : omega V ∈ vRank (succ κ) :=
    ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hω_κ)
  have hκ_VK : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hMK : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  -- Step 1: Every α ∈ κ has α + ω ∈ κ.
  have hκ_cl : ∀ α, α ∈ κ → sigmaOPlusOmega α ∈ κ := by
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
    have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_204 oα
    have hsub_κ : sigmaOPlusOmega α ⊆ κ := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
      exact oκ.1 _ (hmem_κ n hn) x hxn
    rcases oSO.trichotomy oκ with hlt | heq | hgt
    · exact hlt
    · exfalso
      let s := graph (omega V) (app seq)
      have hs_sub : s ⊆ vRank κ := fun z hz => by
        obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
        exact op_mem_vRank_limit_204 oκ cκ.limit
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
        UP.ball isVM_tr204 UT.last.old.old
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
            (UP.ex (UP.and (UP.opMem isVM_tr204 UT.last.old .last UT.last.old.old.old)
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
          UP.all (UP.imp (UP.opMem isVM_tr204 UT.last.old.old .last UT.last.old.old.old)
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
  -- Step 2: Push `∀ α ∈ κ, ∃ μ ∈ κ, Ord μ ∧ α ∈ μ ∧ ∀ β ∈ μ, succ β ∈ μ` through `p`.
  have hsrc : ∀ α, α ∈ κ → ∃ μ, μ ∈ vRank (succ κ) ∧ μ ∈ κ ∧
      IsOrdM (vRank (succ κ)) μ ∧ α ∈ μ ∧
      ∀ β, β ∈ μ → ∃ sβ, sβ ∈ vRank (succ κ) ∧ sβ ∈ μ ∧
        ∀ z, z ∈ vRank (succ κ) → (z ∈ sβ ↔ z ∈ β ∨ z = β) := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    have ⟨oSO, hlimSO, hαSO, _⟩ := sigmaOPlusOmega_props_204 oα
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
    UP.ball isVM_tr204 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.isOrdM .last)
          (UP.and (UP.mem UT.last.old .last)
            (UP.ball isVM_tr204 .last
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
  -- Step 3: For any α ∈ H, bound `sigmaOPlusOmega α ⊆ μ ∈ H`, hence `sigmaOPlusOmega α ∈ H`.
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
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_204 oα
  have hsub_μ : sigmaOPlusOmega α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oμ.1 _ (hmem_μ n hn) x hxn
  rcases oSO.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 _ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

/-! ## Section 3: Shared Setup & `CofSeq` Helpers -/

/-- The set of cofinal `ω`-sequences in `σ`. -/
private def CofSeq204 (σ : V) : V :=
  sep (vRank (succ σ)) (fun f =>
    IsFun f (omega V) σ ∧ ∀ β, β ∈ σ → ∃ n, n ∈ omega V ∧ β ∈ app f n)

private def IsCofSeqM204 (M w σ f : V) : Prop :=
  (∀ z, z ∈ f → ∃ a, a ∈ M ∧ a ∈ w ∧ ∃ b, b ∈ M ∧ b ∈ σ ∧ z = op a b) ∧
  (∀ a, a ∈ w → ∃ b, b ∈ M ∧ b ∈ σ ∧ op a b ∈ f ∧ ∀ c, c ∈ M → op a c ∈ f → c = b) ∧
  (∀ β, β ∈ σ → ∃ n, n ∈ M ∧ n ∈ w ∧ ∃ y, y ∈ M ∧ op n y ∈ f ∧ β ∈ y)

private theorem isCofSeqM_iff_204 {M w σ f : V}
    (hTM : TransSet M) (hwM : w ∈ M) (hσM : σ ∈ M) (hfM : f ∈ M) :
    IsCofSeqM204 M w σ f ↔
      IsFun f w σ ∧ ∀ β, β ∈ σ → ∃ n, n ∈ w ∧ β ∈ app f n := by
  constructor
  · rintro ⟨hsub, htot, hcof⟩
    have huniq_app : ∀ a b, a ∈ w → op a b ∈ f → app f a = b := fun a b ha hop => by
      obtain ⟨b', _, _, hop', huniq⟩ := htot a ha
      have hcp : op a b ∈ M := hTM _ hfM _ hop
      have hup : up a b ∈ M := hTM _ hcp _ (mem_up.mpr (Or.inr rfl))
      have hbM : b ∈ M := hTM _ hup _ (mem_up.mpr (Or.inr rfl))
      have hbb' : b = b' := huniq b hbM hop
      refine desc_eq hop fun c hc => ?_
      have hcp' : op a c ∈ M := hTM _ hfM _ hc
      have hup' : up a c ∈ M := hTM _ hcp' _ (mem_up.mpr (Or.inr rfl))
      have hcM : c ∈ M := hTM _ hup' _ (mem_up.mpr (Or.inr rfl))
      exact (huniq c hcM hc).trans hbb'.symm
    have hf_fun : IsFun f w σ := by
      refine ⟨ext fun z => ?_, fun a ha => ?_⟩
      · constructor
        · intro hz
          obtain ⟨a, _, haw, b, _, _, rfl⟩ := hsub z hz
          exact (mem_graph (by definable)).mpr ⟨a, haw, by rw [huniq_app a b haw hz]⟩
        · intro hz
          obtain ⟨a, haw, rfl⟩ := (mem_graph (by definable)).mp hz
          obtain ⟨b, _, _, hop, _⟩ := htot a haw
          rwa [huniq_app a b haw hop]
      · obtain ⟨b, _, hbσ, hop, _⟩ := htot a ha
        rwa [huniq_app a b ha hop]
    refine ⟨hf_fun, fun β hβ => ?_⟩
    obtain ⟨n, _, hn, y, _, hony, hβy⟩ := hcof β hβ
    have hyeq : y = app f n := (hf_fun.op_mem.mp hony).2
    exact ⟨n, hn, hyeq ▸ hβy⟩
  · rintro ⟨hf_fun, hcof⟩
    refine ⟨fun z hz => ?_, fun a ha => ?_, fun β hβ => ?_⟩
    · obtain ⟨a, haw, rfl⟩ := (IsFun.mem hf_fun).mp hz
      have hbσ : app f a ∈ σ := hf_fun.app haw
      exact ⟨a, hTM _ hwM _ haw, haw, app f a, hTM _ hσM _ hbσ, hbσ, rfl⟩
    · have hbσ : app f a ∈ σ := hf_fun.app ha
      exact ⟨app f a, hTM _ hσM _ hbσ, hbσ, hf_fun.op_mem.mpr ⟨ha, rfl⟩,
        fun c _ hc => (hf_fun.op_mem.mp hc).2⟩
    · obtain ⟨n, hn, hβn⟩ := hcof β hβ
      have hnσ : app f n ∈ σ := hf_fun.app hn
      exact ⟨n, hTM _ hwM _ hn, hn, app f n, hTM _ hσM _ hnσ,
        hf_fun.op_mem.mpr ⟨hn, rfl⟩, hβn⟩

private theorem UP_isCofSeqM_204 {Γ : Ctx V} {w σ f : V → Γ.I → V}
    (uw : UT IsVModel Γ w) (uσ : UT IsVModel Γ σ) (uf : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => IsCofSeqM204 M (w M i) (σ M i) (f M i)) := by
  unfold IsCofSeqM204
  refine UP.and ?_ (UP.and ?_ ?_)
  · exact UP.ball isVM_tr204 uf
      (UP.ex (UP.and (UP.mem .last (uw.old.old))
        (UP.ex (UP.and (UP.mem .last (uσ.old.old.old))
          (UP.isOp isVM_tr204 (UT.last.old) .last (UT.last.old.old))))))
  · exact UP.ball isVM_tr204 uw
      (UP.ex (UP.and (UP.mem .last (uσ.old.old))
        (UP.and (UP.opMem isVM_tr204 (UT.last.old) .last (uf.old.old))
          (UP.all (UP.imp (UP.opMem isVM_tr204 (UT.last.old.old) .last (uf.old.old.old))
            (UP.eq .last (UT.last.old)))))))
  · exact UP.ball isVM_tr204 uσ
      (UP.ex (UP.and (UP.mem .last (uw.old.old))
        (UP.ex (UP.and (UP.opMem isVM_tr204 (UT.last.old) .last (uf.old.old.old))
          (UP.mem (UT.last.old.old) .last)))))

private theorem elem_fixes_CofSeq_204 {H r σ : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσH : σ ∈ H) (hfixσ : app r σ = σ)
    (hfixV1 : app r (vRank (succ σ)) = vRank (succ σ)) :
    CofSeq204 σ ∈ vRank H ∧ app r (CofSeq204 σ) = CofSeq204 σ := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hσM : σ ∈ vRank H := ord_mem_vRank oH hσH
  have hsσH : succ σ ∈ H := cH.limit σ hσH
  have hssσH : succ (succ σ) ∈ H := cH.limit (succ σ) hsσH
  have hV1M : vRank (succ σ) ∈ vRank H := vRank_mem_vRank oH hsσH
  have hV2M : vRank (succ (succ σ)) ∈ vRank H := vRank_mem_vRank oH hssσH
  have hCS_sub : CofSeq204 σ ⊆ vRank (succ σ) := fun f hf => (mem_sep (by definable)).mp hf |>.1
  have hCS_M : CofSeq204 σ ∈ vRank H := by
    have hmem : CofSeq204 σ ∈ vRank (succ (succ σ)) := by
      rw [vRank_succ oσ.succ]; exact mem_pow.mpr hCS_sub
    exact hTH _ hV2M _ hmem
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_204 cH er
  have hdef : ∀ f, f ∈ vRank H →
      (f ∈ CofSeq204 σ ↔ f ∈ vRank (succ σ) ∧ IsCofSeqM204 (vRank H) (omega V) σ f) := fun f hfM => by
    unfold CofSeq204
    rw [mem_sep (by definable), isCofSeqM_iff_204 hTH hwM hσM hfM]
  have dp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => ∀ f, f ∈ M →
        (f ∈ i.2 ↔ f ∈ i.1.1.1.2 ∧ IsCofSeqM204 M i.1.1.2 i.1.2 f)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP_isCofSeqM_204 UT.last.old.old.old UT.last.old.old .last)))
  have hdef_r := (up_emb4_204
    (p := fun M V1 w σ' C => ∀ f, f ∈ M → (f ∈ C ↔ f ∈ V1 ∧ IsCofSeqM204 M w σ' f))
    dp cH er hV1M hwM hσM hCS_M).mp hdef
  rw [hfixV1, hfixω, hfixσ] at hdef_r
  have hEq : app r (CofSeq204 σ) = CofSeq204 σ := ext fun f =>
    ⟨fun hf => (hdef f (hTH _ (er.1.app hCS_M) f hf)).mpr
        ((hdef_r f (hTH _ (er.1.app hCS_M) f hf)).mp hf),
     fun hf => (hdef_r f (hTH _ hCS_M f hf)).mpr
        ((hdef f (hTH _ hCS_M f hf)).mp hf)⟩
  exact ⟨hCS_M, hEq⟩

private theorem graph_rho_mem_CofSeq_204 {σ : V} {ρ : V → V}
    (oσ : Ord σ) (h0 : (∅ : V) ∈ σ) (hsucc : ∀ α, α ∈ σ → succ α ∈ σ)
    (dρ : T₁ ρ) (hρ_mem : ∀ n, n ∈ omega V → ρ n ∈ σ)
    (hcof : ∀ β, β ∈ σ → ∃ n, n ∈ omega V ∧ β ∈ ρ n) :
    graph (omega V) ρ ∈ CofSeq204 σ := by
  have hω_sub_σ : omega V ⊆ σ :=
    omega_induction (fun n => n ∈ σ) (by definable) h0 (fun n _ ih => hsucc n ih)
  have hg_sub : graph (omega V) ρ ⊆ vRank σ := fun z hz => by
    obtain ⟨n, hn, rfl⟩ := (mem_graph dρ).mp hz
    exact op_mem_vRank_limit_204 oσ hsucc
      (ord_mem_vRank oσ (hω_sub_σ n hn))
      (ord_mem_vRank oσ (hρ_mem n hn))
  have hg_V : graph (omega V) ρ ∈ vRank (succ σ) := by
    rw [vRank_succ oσ]; exact mem_pow.mpr hg_sub
  have hg_fun : IsFun (graph (omega V) ρ) (omega V) σ := isFun_graph dρ hρ_mem
  have hg_cof : ∀ β, β ∈ σ → ∃ n, n ∈ omega V ∧ β ∈ app (graph (omega V) ρ) n := fun β hβ => by
    obtain ⟨n, hn, hβn⟩ := hcof β hβ
    exact ⟨n, hn, by rwa [app_graph dρ hn]⟩
  exact (mem_sep (by definable)).mpr ⟨hg_V, hg_fun, hg_cof⟩

/-- Shared single-witness setup aligning `(t₀, x₀)` across all Wave 94 theorems. -/
private theorem setup_w94 {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      ClosedRank H ∧
      Elementary (vRank H) r₀ ∧
      Ord σ_O ∧
      σ_O ∈ H ∧
      σ_O ∈ vRank H ∧
      (∅ : V) ∈ σ_O ∧
      (∀ α, α ∈ σ_O → succ α ∈ σ_O) ∧
      (∀ n, n ∈ omega V → ρ n ∈ σ_O) ∧
      (∀ β, β ∈ σ_O ↔ ∃ n, n ∈ omega V ∧ β ∈ ρ n) ∧
      app r₀ σ_O = σ_O ∧
      ρ ∅ ∈ σ_O ∧
      app r₀ (ρ ∅) = ρ (succ ∅) ∧
      ρ ∅ ∈ ρ (succ ∅) ∧
      (∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have ⟨hrk_fix, _⟩ := oneExtendible_r0_fixes_ketonenSup oκ oH ep cp er₀ hfixκ
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hTH : TransSet (vRank H) := trans_vRank oH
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
    hmemKS _ (hmem_all n hn).1
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_204 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hσ_ord : Ord σ_O := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
      exact (hσ_iff y).mpr ⟨n, hn, (hρ_ord n hn).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
      exact (hρ_ord n hn).2 x hxn a ha b hb
  have hσ_sub_KS : σ_O ⊆ ketonenSup κ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
    exact oKS.1 _ (hρ_KS n hn) x hxn
  have hσH : σ_O ∈ H := by
    rcases hσ_ord.trichotomy oKS with hlt | heq | hgt
    · exact oH.1 _ hKSH _ hlt
    · exact heq ▸ hKSH
    · exact (mem_not_self _ (hσ_sub_KS _ hgt)).elim
  have hσVH : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hρ_mem_σ : ∀ n, n ∈ omega V → ρ n ∈ σ_O := fun n hn =>
    (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have h0_mem_σ : (∅ : V) ∈ σ_O := by
    rcases ord_empty.trichotomy (hρ_ord ∅ empty_mem_omega) with hlt | heq | hgt
    · exact hσ_ord.mem_trans (hρ_mem_σ ∅ empty_mem_omega) hlt
    · exact heq ▸ hρ_mem_σ ∅ empty_mem_omega
    · exact (not_mem_empty _ hgt).elim
  have hsucc_mem_σ : ∀ α, α ∈ σ_O → succ α ∈ σ_O := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have hα_lt_sn : α ∈ ρ (succ n) :=
      (hρ_ord (succ n) (succ_mem_omega hn)).1 _ (hasc n hn) α hαn
    have hsub : succ α ⊆ ρ (succ n) := fun t ht => by
      rcases mem_succ.mp ht with ht | rfl
      · exact (hρ_ord (succ n) (succ_mem_omega hn)).1 _ hα_lt_sn t ht
      · exact hα_lt_sn
    have hsα_in : succ α ∈ σ_O := by
      rcases (hσ_ord.mem hα).succ.trichotomy (hρ_ord (succ n) (succ_mem_omega hn)) with hlt | heq | hgt
      · exact (hσ_iff _).mpr ⟨succ n, succ_mem_omega hn, hlt⟩
      · exact heq ▸ hρ_mem_σ (succ n) (succ_mem_omega hn)
      · exact (mem_not_self _ (hsub _ hgt)).elim
    exact hsα_in
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_204 cH er₀
  have hg_fun : IsFun (graph (omega V) ρ) (omega V) σ_O := isFun_graph dρ hρ_mem_σ
  have hgM : graph (omega V) ρ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσVH) _ (mem_funcs.mpr hg_fun)
  have hσ_fix : app r₀ σ_O = σ_O := by
    have hfwd_src : ∀ α, α ∈ σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) ρ ∧ α ∈ y := by
      intro α hα
      obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      exact ⟨n, hTH _ hwM _ hn, hn, ρ n, hTH _ hσVH _ (hρ_mem_σ n hn),
        hg_fun.op_mem.mpr ⟨hn, (app_graph dρ hn).symm⟩, hαn⟩
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ α, α ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ α ∈ y) :=
      UP.ball isVM_tr204 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr204 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_204
      (p := fun M w' g' σ' => ∀ α, α ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ α ∈ y)
      dpFwd cH er₀ hwM hgM hσVH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun α => ⟨fun hα => ?_, fun hα => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hαy⟩ := hfwd α hα
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) ρ) → z = app r₀ (ρ n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr204 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_204
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_204 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_204 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  have hno_fix : ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False :=
    r0_fixes_no_ord_in_interval_204 dρ cH er₀ oKS hKSH hρ_KS hρ_shift
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, hσ_ord, hσH, hσVH,
    h0_mem_σ, hsucc_mem_σ, hρ_mem_σ, hσ_iff, hσ_fix,
    hρ_mem_σ ∅ empty_mem_omega, hρ_shift ∅ empty_mem_omega, hasc ∅ empty_mem_omega, hno_fix⟩

/-! ## Section 4: Theorem 1 — Transfinite `V_{σ_O + ω} ≺ V_{σ_O + ω}` -/

/-- **Theorem 1 (`oneExtendible_intI3_forces_VsigmaO_plus_omega_elem`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    let `σ_ω := sigmaOPlusOmega σ_O`. Then:
    - `Ord σ_ω`, `IsLimitOrd σ_ω`, `σ_O ∈ σ_ω`, `σ_ω ∈ H`,
    - `app r₀ σ_ω = σ_ω`,
    - `app r₀ (vRank σ_ω) = vRank σ_ω`,
    - `Elementary (vRank σ_ω) (graph (vRank σ_ω) (app r₀))`,
    - agreement with `app r₀` on `vRank σ_ω`! -/
theorem oneExtendible_intI3_forces_VsigmaO_plus_omega_elem {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let σ_ω := sigmaOPlusOmega σ_O
      Ord σ_O ∧
      σ_O ∈ H ∧
      app r₀ σ_O = σ_O ∧
      ρ ∅ ∈ σ_O ∧
      app r₀ (ρ ∅) = ρ (succ ∅) ∧
      ρ ∅ ∈ ρ (succ ∅) ∧
      Ord σ_ω ∧
      IsLimitOrd σ_ω ∧
      σ_O ∈ σ_ω ∧
      σ_ω ∈ H ∧
      app r₀ σ_ω = σ_ω ∧
      app r₀ (vRank σ_ω) = vRank σ_ω ∧
      Elementary (vRank σ_ω) (graph (vRank σ_ω) (app r₀)) ∧
      (∀ x, x ∈ vRank σ_ω →
        app (graph (vRank σ_ω) (app r₀)) x = app r₀ x) := by
  have hcl_H : ∀ α, α ∈ H → sigmaOPlusOmega α ∈ H :=
    oneExtendible_target_closed_plus_omega_204 oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hσVH,
    _, _, _, _, hσ_fix, hρ0_mem, hρ0_shift, hρ0_asc, _⟩ :=
    setup_w94 oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let σ_ω : V := sigmaOPlusOmega σ_O
  have hTH : TransSet (vRank H) := trans_vRank oH
  have ⟨oσω, hlimσω, hσ_in_σω, hσω_iff⟩ := sigmaOPlusOmega_props_204 oσ
  have hσωH : σ_ω ∈ H := hcl_H σ_O hσH
  have hσωVH : σ_ω ∈ vRank H := ord_mem_vRank oH hσωH
  let seq := omegaRec σ_O succ
  have h0 : app seq ∅ = σ_O := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hseq_mem_σω : ∀ n, n ∈ omega V → app seq n ∈ σ_ω := fun n hn =>
    (hσω_iff (app seq n)).mpr ⟨succ n, succ_mem_omega hn, (omegaRec_succ_props_204 oσ n hn).2.2⟩
  have hseq_fix : ∀ n, n ∈ omega V → app r₀ (app seq n) = app seq n :=
    omega_induction (fun n => app r₀ (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hσ_fix)
      (fun n hn ih => by
        have hnM : app seq n ∈ vRank H := hTH _ hσωVH _ (hseq_mem_σω n hn)
        have hsnM : app seq (succ n) ∈ vRank H := hTH _ hσωVH _ (hseq_mem_σω (succ n) (succ_mem_omega hn))
        rw [hs n hn] at hsnM ⊢
        rw [elem_fixes_succ_204 cH er₀ hnM hsnM, ih])
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_204 cH er₀
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) σ_ω := isFun_graph (by definable) hseq_mem_σω
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσωVH) _ (mem_funcs.mpr hg_fun)
  have hσω_fix : app r₀ σ_ω = σ_ω := by
    have hfwd_src : ∀ α, α ∈ σ_ω →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧
          ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ α ∈ y := by
      intro α hα
      obtain ⟨n, hn, hαn⟩ := (hσω_iff α).mp hα
      exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hσωVH _ (hseq_mem_σω n hn),
        hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hαn⟩
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ α, α ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ α ∈ y) :=
      UP.ball isVM_tr204 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr204 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_204
      (p := fun M w' g' σ' => ∀ α, α ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ α ∈ y)
      dpFwd cH er₀ hwM hgM hσωVH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun α => ⟨fun hα => ?_, fun hα => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hαy⟩ := hfwd α hα
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hsnM : app seq n ∈ vRank H := hTH _ hσωVH _ (hseq_mem_σω n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) (app seq)) →
          z = app r₀ (app seq n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr204 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_204
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hsnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
        rwa [elem_fixes_mem_omega_204 cH er₀ n hn] at h
      have hyeq : y = app seq n := (huniq y hyM hony).trans (hseq_fix n hn)
      exact (hσω_iff α).mpr ⟨n, hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσω_iff α).mp hα
      have hsnM : app seq n ∈ vRank H := hTH _ hσωVH _ (hseq_mem_σω n hn)
      have hsub : app seq n ⊆ σ_ω := fun β hβ => (hσω_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (app seq n) ⊆ app r₀ σ_ω :=
        (up_emb2_204 (UP.isSubM UT.last.old .last) cH er₀ hsnM hσωVH).mp
          ((isSubM_iff hTH hsnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hsnM)).mp
      rw [hseq_fix n hn] at hsub_r
      exact hsub_r α hαn
  obtain ⟨eσω, happσω, hVσω_fix⟩ := elementary_restrict_fixed_rank_204 cH er₀ oσω hσωH hσω_fix
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, oσ, hσH, hσ_fix, hρ0_mem, hρ0_shift, hρ0_asc,
    oσω, hlimσω, hσ_in_σω, hσωH, hσω_fix, hVσω_fix, eσω, happσω⟩

/-! ## Section 5: Theorem 2 — No `r₀`-Fixed Pointwise-Fixed Sequence Entering `[ρ ∅, σ_O)` -/

/-- **Theorem 2 (`no_1extendible_intI3_with_r0_fixed_pointwise_fixed_seq_entering_interval`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for ANY `Ord γ` (`γ ∈ vRank H`) that is pointwise fixed by `r₀` (`∀ β ∈ γ, app r₀ β = β`)
    and ANY `r₀`-fixed function `f ∈ vRank H` (`app r₀ f = f`, `IsFun f γ σ_O`),
    `f` CANNOT take ANY value in `[ρ ∅, σ_O)` (`∀ β ∈ γ, ρ ∅ ⊆ app f β → False`)! -/
theorem no_1extendible_intI3_with_r0_fixed_pointwise_fixed_seq_entering_interval
    {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      ∀ γ f β, γ ∈ vRank H → Ord γ → (∀ ξ, ξ ∈ γ → app r₀ ξ = ξ) →
        f ∈ vRank H → IsFun f γ σ_O → app r₀ f = f →
        β ∈ γ → ρ ∅ ⊆ app f β → False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, _, hσVH,
    _, _, _, _, _, _, _, _, hno_fix⟩ :=
    setup_w94 oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro γ f β hγM _ hγfix hfM hf_fun hffix hβγ hge
  have hβM : β ∈ vRank H := hTH _ hγM β hβγ
  have hval_σ : app f β ∈ un (repl (omega V)
      (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))) :=
    hf_fun.app hβγ
  have hvalM : app f β ∈ vRank H := hTH _ hσVH _ hval_σ
  have happ := elem_app_eq_204 cH er₀ hfM hβM hvalM
    (hf_fun.op_mem.mpr ⟨hβγ, rfl⟩)
    (fun z _ hz => (hf_fun.op_mem.mp hz).2)
  rw [hffix, hγfix β hβγ] at happ
  exact hno_fix (app f β) hge hval_σ happ.symm

/-- **Corollary 2b (`no_1extendible_intI3_with_r0_fixed_omega_cofinal_in_sigmaO`)**:
    In pure `ZF`, NO `r₀`-fixed `ω`-sequence `f : ω → σ_O` in `vRank H` can enter `[ρ ∅, σ_O)`
    or be cofinal in `σ_O` (`⊢ False`)! -/
theorem no_1extendible_intI3_with_r0_fixed_omega_cofinal_in_sigmaO
    {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      (∀ f n, f ∈ vRank H → IsFun f (omega V) σ_O → app r₀ f = f →
        n ∈ omega V → ρ ∅ ⊆ app f n → False) ∧
      (∀ f, f ∈ vRank H → IsFun f (omega V) σ_O → app r₀ f = f →
        (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app f n) → False) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH,
    _, _, _, _, _, hρ0_mem, _, _, hno_fix⟩ :=
    setup_w94 oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_204 cH er₀
  have hno_enter : ∀ f n, f ∈ vRank H → IsFun f (omega V)
        (un (repl (omega V) (fun k => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) k)))) →
      app (app p t₀) f = f → n ∈ omega V →
      app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) ∅) ⊆ app f n → False := by
    intro f n hfM hf_fun hffix hn hge
    have hnM : n ∈ vRank H := hTH _ hwM n hn
    have hval_σ := hf_fun.app hn
    have hvalM : app f n ∈ vRank H := hTH _ hσVH _ hval_σ
    have happ := elem_app_eq_204 cH er₀ hfM hnM hvalM
      (hf_fun.op_mem.mpr ⟨hn, rfl⟩)
      (fun z _ hz => (hf_fun.op_mem.mp hz).2)
    rw [hffix, hfixn n hn] at happ
    exact hno_fix (app f n) hge hval_σ happ.symm
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hno_enter, ?_⟩
  intro f hfM hf_fun hffix hcof
  obtain ⟨n, hn, hmem⟩ := hcof _ hρ0_mem
  have hsub : app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) ∅) ⊆ app f n :=
    fun x hx => (oσ.mem (hf_fun.app hn)).1 _ hmem x hx
  exact hno_enter f n hfM hf_fun hffix hn hsub

/-! ## Section 6: Theorem 3 — No `r₀`-Fixed Well-Ordering or Choice on `V_{σ_O + ω}` -/

/-- **Theorem 3 (`no_1extendible_intI3_with_r0_fixed_wellordering_or_choice_on_VsigmaO_plus_omega`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    let `σ_ω := sigmaOPlusOmega σ_O`. Then:
    - (a) NO `r₀`-fixed strict well-ordering `W ∈ vRank H` of `vRank σ_ω` can exist.
    - (b) NO `r₀`-fixed choice function `C ∈ vRank H` on nonempty subsets of `vRank σ_ω`
      (`IsFun C (pow (vRank σ_ω)) (vRank σ_ω)`) can exist. -/
theorem no_1extendible_intI3_with_r0_fixed_wellordering_or_choice_on_VsigmaO_plus_omega
    {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let σ_ω := sigmaOPlusOmega σ_O
      (∀ W, W ∈ vRank H → app r₀ W = W →
        (∀ x y, x ∈ vRank σ_ω → y ∈ vRank σ_ω → op x y ∈ W → op y x ∉ W) →
        (∀ x y, x ∈ vRank σ_ω → y ∈ vRank σ_ω → x ≠ y → op x y ∈ W ∨ op y x ∈ W) →
        (∀ S, S ⊆ vRank σ_ω → S ≠ ∅ → ∃ m, m ∈ S ∧ ∀ y, y ∈ S → op y m ∉ W) →
        False) ∧
      (∀ C, C ∈ vRank H → app r₀ C = C →
        IsFun C (pow (vRank σ_ω)) (vRank σ_ω) →
        (∀ S, S ⊆ vRank σ_ω → S ≠ ∅ → app C S ∈ S) →
        False) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hσVH,
    h0_σ, hsucc_σ, hρ_mem_σ, hσ_iff, hσ_fix, hρ0_mem, _, _, hno_fix⟩ :=
    setup_w94 oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let σ_ω : V := sigmaOPlusOmega σ_O
  have hTH : TransSet (vRank H) := trans_vRank oH
  have ⟨oσω, hlimσω, hσ_in_σω, _⟩ := sigmaOPlusOmega_props_204 oσ
  have hsσH : succ σ_O ∈ H := cH.limit σ_O hσH
  have hsσVH : succ σ_O ∈ vRank H := ord_mem_vRank oH hsσH
  have hfix_sσ : app r₀ (succ σ_O) = succ σ_O := by
    rw [elem_fixes_succ_204 cH er₀ hσVH hsσVH, hσ_fix]
  have ⟨_, _, hV1_fix⟩ := elementary_restrict_fixed_rank_204 cH er₀ oσ.succ hsσH hfix_sσ
  have ⟨hCS_M, hCS_fix⟩ := elem_fixes_CofSeq_204 cH er₀ oσ hσH hσ_fix hV1_fix
  have hCS_sub_V1 : CofSeq204 σ_O ⊆ vRank (succ σ_O) := fun f hf => (mem_sep (by definable)).mp hf |>.1
  have hsσ_sub_σω : succ σ_O ⊆ σ_ω := fun t ht => by
    rcases mem_succ.mp ht with h' | rfl
    · exact oσω.1 σ_O hσ_in_σω t h'
    · exact hσ_in_σω
  have hV1_sub_Vω : vRank (succ σ_O) ⊆ vRank σ_ω := fun x hx => by
    obtain ⟨γ, hγ, hxγ⟩ := (mem_vRank_iff oσ.succ).mp hx
    exact (mem_vRank_iff oσω).mpr ⟨γ, hsσ_sub_σω γ hγ, hxγ⟩
  have hCS_sub_Vω : CofSeq204 σ_O ⊆ vRank σ_ω := fun f hf => hV1_sub_Vω f (hCS_sub_V1 f hf)
  have hCS_ne : CofSeq204 σ_O ≠ ∅ := fun h => by
    have hmem := graph_rho_mem_CofSeq_204 oσ h0_σ hsucc_σ (by definable) hρ_mem_σ
      (fun β hβ => (hσ_iff β).mp hβ)
    rw [h] at hmem; exact not_mem_empty _ hmem
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_204 cH er₀
  have hno_cof : ∀ m, m ∈ vRank H → IsFun m (omega V) σ_O → app r₀ m = m →
      (∀ β, β ∈ σ_O → ∃ n, n ∈ omega V ∧ β ∈ app m n) → False := by
    intro m hmM hm_fun hfixm hm_cof
    obtain ⟨n, hn, hmem⟩ := hm_cof _ hρ0_mem
    have hval_σ := hm_fun.app hn
    have hnM : n ∈ vRank H := hTH _ hwM n hn
    have hvalM : app m n ∈ vRank H := hTH _ hσVH _ hval_σ
    have happ := elem_app_eq_204 cH er₀ hmM hnM hvalM
      (hm_fun.op_mem.mpr ⟨hn, rfl⟩)
      (fun z _ hz => (hm_fun.op_mem.mp hz).2)
    rw [hfixm, hfixn n hn] at happ
    have hsub : ρ ∅ ⊆ app m n := fun x hx => (oσ.mem hval_σ).1 _ hmem x hx
    exact hno_fix (app m n) hsub hval_σ happ.symm
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_, ?_⟩
  · -- Part (a): No r₀-fixed strict well-ordering of vRank σ_ω.
    intro W hWM hfixW _ hWtri hWmin
    obtain ⟨m, hm_CS, hmin⟩ := hWmin (CofSeq204 σ_O) hCS_sub_Vω hCS_ne
    have hm_Vω : m ∈ vRank σ_ω := hCS_sub_Vω m hm_CS
    have hmM : m ∈ vRank H := hTH _ hCS_M m hm_CS
    have dpMin : UP IsVModel (Ctx.nil V).more.more.more
        (fun _ i => i.2 ∈ i.1.1.2 ∧ ∀ y, y ∈ i.1.1.2 → ¬ op y i.2 ∈ i.1.2) :=
      UP.and (UP.mem .last UT.last.old.old)
        (UP.ball isVM_tr204 UT.last.old.old
          (UP.neg (UP.opMem isVM_tr204 .last UT.last.old UT.last.old.old)))
    have himg := (up_emb3_204
      (p := fun _ C W' m' => m' ∈ C ∧ ∀ y, y ∈ C → op y m' ∉ W')
      dpMin cH er₀ hCS_M hWM hmM).mp ⟨hm_CS, hmin⟩
    rw [hCS_fix, hfixW] at himg
    have hrm_Vω : app r₀ m ∈ vRank σ_ω := hCS_sub_Vω (app r₀ m) himg.1
    have hfixm : app r₀ m = m := by
      rcases Classical.em (app r₀ m = m) with heq | hne
      · exact heq
      · rcases hWtri (app r₀ m) m hrm_Vω hm_Vω hne with hlt | hgt
        · exact (hmin (app r₀ m) himg.1 hlt).elim
        · exact (himg.2 m hm_CS hgt).elim
    obtain ⟨_, hm_fun, hm_cof⟩ := (mem_sep (by definable)).mp hm_CS
    exact hno_cof m hmM hm_fun hfixm hm_cof
  · -- Part (b): No r₀-fixed choice function on nonempty subsets of vRank σ_ω.
    intro C hCM hfixC hCFun hCchoice
    have hCS_pow : CofSeq204 σ_O ∈ pow (vRank σ_ω) := mem_pow.mpr hCS_sub_Vω
    have hfm_CS : app C (CofSeq204 σ_O) ∈ CofSeq204 σ_O :=
      hCchoice (CofSeq204 σ_O) hCS_sub_Vω hCS_ne
    have hfm_M : app C (CofSeq204 σ_O) ∈ vRank H := hTH _ hCS_M _ hfm_CS
    have hfix_fm : app r₀ (app C (CofSeq204 σ_O)) = app C (CofSeq204 σ_O) := by
      have happ := elem_app_eq_204 cH er₀ hCM hCS_M hfm_M
        (hCFun.op_mem.mpr ⟨hCS_pow, rfl⟩)
        (fun z _ hz => (hCFun.op_mem.mp hz).2)
      rw [hfixC, hCS_fix] at happ
      exact happ.symm
    obtain ⟨_, hfm_fun, hfm_cof⟩ := (mem_sep (by definable)).mp hfm_CS
    exact hno_cof (app C (CofSeq204 σ_O)) hfm_M hfm_fun hfix_fm hfm_cof

end OneExtendibleTRVSigmaOPlusOmegaAndNoFixedSeqCliff

/-! ## Section 7: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_forces_VsigmaO_plus_omega_elem
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let σ_ω := sigmaOPlusOmega σ_O
        Ord σ_O ∧
        σ_O ∈ H ∧
        app r₀ σ_O = σ_O ∧
        ρ ∅ ∈ σ_O ∧
        app r₀ (ρ ∅) = ρ (succ ∅) ∧
        ρ ∅ ∈ ρ (succ ∅) ∧
        Ord σ_ω ∧
        IsLimitOrd σ_ω ∧
        σ_O ∈ σ_ω ∧
        σ_ω ∈ H ∧
        app r₀ σ_ω = σ_ω ∧
        app r₀ (vRank σ_ω) = vRank σ_ω ∧
        Elementary (vRank σ_ω) (graph (vRank σ_ω) (app r₀)) ∧
        (∀ x, x ∈ vRank σ_ω →
          app (graph (vRank σ_ω) (app r₀)) x = app r₀ x) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_VsigmaO_plus_omega_elem oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_pointwise_fixed_seq_entering_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        ∀ γ f β, γ ∈ vRank H → Ord γ → (∀ ξ, ξ ∈ γ → app r₀ ξ = ξ) →
          f ∈ vRank H → IsFun f γ σ_O → app r₀ f = f →
          β ∈ γ → ρ ∅ ⊆ app f β → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_pointwise_fixed_seq_entering_interval oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_omega_cofinal_in_sigmaO
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        (∀ f n, f ∈ vRank H → IsFun f (omega V) σ_O → app r₀ f = f →
          n ∈ omega V → ρ ∅ ⊆ app f n → False) ∧
        (∀ f, f ∈ vRank H → IsFun f (omega V) σ_O → app r₀ f = f →
          (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app f n) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_omega_cofinal_in_sigmaO oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_wellordering_or_choice_on_VsigmaO_plus_omega
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let σ_ω := sigmaOPlusOmega σ_O
        (∀ W, W ∈ vRank H → app r₀ W = W →
          (∀ x y, x ∈ vRank σ_ω → y ∈ vRank σ_ω → op x y ∈ W → op y x ∉ W) →
          (∀ x y, x ∈ vRank σ_ω → y ∈ vRank σ_ω → x ≠ y → op x y ∈ W ∨ op y x ∈ W) →
          (∀ S, S ⊆ vRank σ_ω → S ≠ ∅ → ∃ m, m ∈ S ∧ ∀ y, y ∈ S → op y m ∉ W) →
          False) ∧
        (∀ C, C ∈ vRank H → app r₀ C = C →
          IsFun C (pow (vRank σ_ω)) (vRank σ_ω) →
          (∀ S, S ⊆ vRank σ_ω → S ≠ ∅ → app C S ∈ S) →
          False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_wellordering_or_choice_on_VsigmaO_plus_omega oκ oH ep cp hq cqc hcκ

end
end Bk
