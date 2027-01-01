import OneExtendibleTRSigmaOEquivRelAndOrderDynamicsCliff

/-!
# Pure-`ZF` Centennial Wave 100 Grand Synthesis: Single `1-ext(κ, H, p)` Witness
# `r₀`-Fixed Pair-Coloring Homogeneous-Anchor Rigidity, `V_{σ_O}` Substructure
# Ordinal-Supremum Gap, & Full `V_{σ_O + ω²}` + Disjoint-Clubs Synthesis Cliff
(`Wave 100 Gen-210`, `Track XXXVIII`, `LW-638`)

Historic 100th Wave / 51st `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRCentennialMasterSynthesisCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

Building directly on Wave 99 (`OneExtendibleTRSigmaOEquivRelAndOrderDynamicsCliff`):
From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`,
`ρ n := app (kRank κ κ) (app uSeq n)`, and `σ_O := un (repl (omega V) ρ)`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_pair_coloring_hom_anchor_dichotomy`** &
   **`no_1extendible_intI3_with_r0_fixed_pair_coloring_hom_anchor_only_in_interval`** (Theorem 1):
   For ANY `r₀`-fixed pair-coloring `P ∈ vRank H` (`IsFun P (cart σ_O σ_O) (omega V)`, `app r₀ P = P`)
   and ANY color `k ∈ omega V`, letting
   `Hom_k(P) := sep σ_O (fun α => ∀ β, β ∈ σ_O → α ∈ β → app P (op α β) = k)`:
   - `Hom_k(P) ∈ vRank H`, `Hom_k(P) ⊆ σ_O`, `app r₀ (Hom_k(P)) = Hom_k(P)`, and
     `un (Hom_k(P)) ∈ ρ ∅ ∨ un (Hom_k(P)) = σ_O`.
   - If `∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ (∀ β, β ∈ σ_O → α₀ ∈ β → app P (op α₀ β) = k)`, then BOTH
     `(∃ β₀, β₀ ∈ ρ ∅ ∧ ∀ β, β ∈ σ_O → β₀ ∈ β → app P (op β₀ β) = k)` AND `un (Hom_k(P)) = σ_O`
     (`⊢ False` if none below `ρ ∅`).
2. **`oneExtendible_intI3_r0_fixed_VsigmaO_substructure_ord_trace_dichotomy`** &
   **`no_1extendible_intI3_with_r0_fixed_VsigmaO_substructure_ord_sup_in_interval`** (Theorem 2):
   For ANY `r₀`-fixed subset `X ∈ vRank H` with `X ⊆ vRank σ_O` (`app r₀ X = X`),
   letting `OT := sep σ_O (fun α => α ∈ X)`:
   - `OT ∈ vRank H`, `OT ⊆ σ_O`, `app r₀ OT = OT`, and `un OT ∈ ρ ∅ ∨ un OT = σ_O`.
   - NO `r₀`-fixed subset `X ⊆ vRank σ_O` can have `un (sep σ_O (fun α => α ∈ X)) ∈ [ρ ∅, σ_O)`
     (`⊢ False`).
3. **`oneExtendible_intI3_centennial_wave100_grand_synthesis`** (Theorem 3):
   A unified Centennial Wave 100 Grand Synthesis Theorem from ONLY a single `1-ext(κ, H, p)`
   witness + `IsIntElem (vRank κ) q`, simultaneously packaging for the SAME `t₀, x₀, r₀, ρ, σ_O`:
   - (a) `∀ n : Nat`, `Elementary (vRank (iterSucc n σ_O)) (graph (vRank (iterSucc n σ_O)) (app r₀))`,
   - (b) `∀ k : Nat`, `Elementary (vRank (iterSigmaOPlusOmega k σ_O)) (graph (vRank (iterSigmaOPlusOmega k σ_O)) (app r₀))`,
   - (c) `Elementary (vRank (sigmaOPlusOmegaSq σ_O)) (graph (vRank (sigmaOPlusOmegaSq σ_O)) (app r₀))`,
   - (d) explicit disjoint clubs `C_even, C_odd` in `σ_O`,
   - (e) `r₀`-fixed subset supremum dichotomy and no nonempty `r₀`-fixed subset of `[ρ ∅, σ_O)`.
4. **`Bk.ModelsZFAxioms.*` lifts** for all five main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRCentennialMasterSynthesisCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementary-Embedding & Relativization Helpers over `vRank H` -/

private theorem isVM_tr210 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_210 {p : V → V → Prop}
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

private theorem up_emb2_210 {p : V → V → V → Prop}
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

private theorem up_emb3_210 {p : V → V → V → V → Prop}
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

private theorem up_emb4_210 {p : V → V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {H r x y z w : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hz : z ∈ vRank H) (hw : w ∈ vRank H) :
    p (vRank H) x y z w ↔ p (vRank H) (app r x) (app r y) (app r z) (app r w) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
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
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem elem_fixes_empty_210 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_210 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_210 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_210 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_210 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_210 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_210 cH er hnM hsnM, ih]

private theorem elem_app_eq_210 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f) (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have dpMem : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => op i.1.1.2 i.1.2 ∈ i.2) :=
    UP.opMem isVM_tr210 UT.last.old.old UT.last.old .last
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_210 (p := fun _ a b c => op a b ∈ c) dpMem cH er hx hy hf).mp hmem
  have dpU : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
    UP.all (UP.imp (UP.opMem isVM_tr210 UT.last.old.old .last UT.last.old.old.old)
      (UP.eq .last UT.last.old))
  have h2 := (up_emb3_210 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
    dpU cH er hf hx hy).mp huniq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_fixes_omega_210 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_210 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_210 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_210 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr210 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_210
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

private def swapTop2_210 {ι : Type} : Option (Option ι) → Option (Option ι)
  | none => some none
  | some none => none
  | some (some i) => some (some i)

private def Formula.rel2_210 : {ι : Type} → Formula ι → Formula (Option ι)
  | _, .mem i j => .mem (some i) (some j)
  | _, .eq i j => .eq (some i) (some j)
  | _, .neg φ => .neg φ.rel2_210
  | _, .and φ ψ => .and φ.rel2_210 ψ.rel2_210
  | _, .all φ => .all (.imp (.mem none (some none)) (φ.rel2_210.ren swapTop2_210))

private theorem sat_ren_local_210 {M : V} {α β : Type} (φ : Formula α)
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

private theorem Formula.sat_rel2_210 {M N : V} (hM : TransSet M) (hMN : M ∈ N)
    (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.sat M v ↔ φ.rel2_210.sat N (extendEnv v M))
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel2_210 hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel2_210 hM hMN hN φ v hv) (Formula.sat_rel2_210 hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel2_210, Formula.sat, Formula.sat_imp]
      constructor
      · intro h x _ hxM
        refine (sat_ren_local_210 (M := N) φ.rel2_210 swapTop2_210
          (extendEnv (extendEnv v M) x)).mpr ?_
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_210) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel2_210 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mp (h x hxM)
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := (sat_ren_local_210 (M := N) φ.rel2_210 swapTop2_210
          (extendEnv (extendEnv v M) x)).mp (h x hxN hxM)
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_210) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel2_210 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mpr h1

private theorem elementary_restrict_fixed_rank_210 {H r lam : V}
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
    have h1 := (up_emb2_210 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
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
    have hL := Formula.sat_rel2_210 (trans_vRank olam) hVlamM hM φ v hv
    have hv' : ∀ i, app r' (v i) ∈ vRank lam := fun i => hr'_fun.app (hv i)
    have hR := Formula.sat_rel2_210 (trans_vRank olam) hVlamM hM φ (fun i => app r' (v i)) hv'
    have hvM : ∀ i, extendEnv v (vRank lam) i ∈ vRank H := fun
      | none => hVlamM
      | some i => hM _ hVlamM _ (hv i)
    have hmid := er.2 φ.rel2_210 (extendEnv v (vRank lam)) hvM
    have heq : (fun i => app r (extendEnv v (vRank lam) i)) =
        extendEnv (fun i => app r' (v i)) (vRank lam) := by
      funext i; cases i with
      | none => exact hr_Vlam
      | some j => exact (happ (v j) (hv j)).symm
    rw [heq] at hmid
    exact hL.trans (hmid.trans hR.symm)
  exact ⟨⟨hr'_fun, helem⟩, happ, hr_Vlam⟩

/-! ## Section 2: `r₀`-Fixedness Helpers for `Hom_k(P)` and `OT(X)` -/

private theorem r0_fixes_hom_of_fixed_pair_coloring {H r σ P k : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσVH : σ ∈ vRank H) (hσ_fix : app r σ = σ)
    (hPM : P ∈ vRank H) (hP : IsFun P (cart σ σ) (omega V)) (hPfix : app r P = P)
    (hkω : k ∈ omega V) :
    let Hm := sep σ (fun α => ∀ β, β ∈ σ → α ∈ β → app P (op α β) = k)
    Hm ∈ vRank H ∧ Hm ⊆ σ ∧ app r Hm = Hm := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  have hkM : k ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem hkω)
  have hkfix : app r k = k := elem_fixes_mem_omega_210 cH er k hkω
  let Hm := sep σ (fun α => ∀ β, β ∈ σ → α ∈ β → app P (op α β) = k)
  have hHmsub : Hm ⊆ σ := fun α hα => ((mem_sep (by definable)).mp hα).1
  have hHmM : Hm ∈ vRank H := hcl.2.2.2.2 hσVH hHmsub
  have hrHm_sub : app r Hm ⊆ σ := by
    have hpres := (up_emb2_210 (UP.isSubM UT.last.old .last) cH er hHmM hσVH).mp
      ((isSubM_iff hTH hHmM).mpr hHmsub)
    rw [hσ_fix] at hpres
    exact (isSubM_iff hTH (er.1.app hHmM)).mp hpres
  have hop_mem_cart : ∀ α β, α ∈ σ → β ∈ σ → op α β ∈ cart σ σ := fun α β hα hβ => by
    unfold cart
    rw [mem_sep (by definable)]
    refine ⟨mem_pow.mpr fun u hu => mem_pow.mpr fun w hw => mem_un.mpr ?_, α, hα, β, hβ, rfl⟩
    rcases mem_up.mp hu with rfl | rfl
    · rcases mem_up.mp hw with rfl | rfl
      · exact ⟨σ, mem_up.mpr (Or.inl rfl), hα⟩
      · exact ⟨σ, mem_up.mpr (Or.inl rfl), hα⟩
    · rcases mem_up.mp hw with rfl | rfl
      · exact ⟨σ, mem_up.mpr (Or.inl rfl), hα⟩
      · exact ⟨σ, mem_up.mpr (Or.inr rfl), hβ⟩
  have hsrc : ∀ α, α ∈ vRank H →
      (α ∈ Hm ↔ α ∈ σ ∧ ∀ β, β ∈ vRank H → β ∈ σ → α ∈ β →
        ∃ z, z ∈ vRank H ∧ op z k ∈ P ∧
          ∀ u, u ∈ vRank H →
            (u ∈ z ↔
              (∀ w, w ∈ vRank H → (w ∈ u ↔ w = α)) ∨
              (∀ w, w ∈ vRank H → (w ∈ u ↔ w = α ∨ w = β)))) := fun α hαM => by
    constructor
    · intro hα
      obtain ⟨hασ, hhom⟩ := (mem_sep (by definable)).mp hα
      refine ⟨hασ, fun β hβM hβσ hαβ => ?_⟩
      have hsingM : up α α ∈ vRank H := hcl.2.1 hαM hαM
      have hupM : up α β ∈ vRank H := hcl.2.1 hαM hβM
      have hzM : op α β ∈ vRank H := hcl.2.1 hsingM hupM
      have hopP : op (op α β) k ∈ P :=
        hP.op_mem.mpr ⟨hop_mem_cart α β hασ hβσ, (hhom β hβσ hαβ).symm⟩
      refine ⟨op α β, hzM, hopP, fun u huM => ?_⟩
      change u ∈ up (up α α) (up α β) ↔ _
      rw [mem_up]
      constructor
      · rintro (rfl | rfl)
        · left; intro w _; rw [mem_up]; exact ⟨fun h => h.elim id id, Or.inl⟩
        · right; intro w _; exact mem_up
      · rintro (hs | hp)
        · left; exact ext fun w =>
            ⟨fun hw => mem_up.mpr (Or.inl ((hs w (hTH _ huM w hw)).mp hw)),
             fun hw => by
               have hwa : w = α := (mem_up.mp hw).elim id id
               rw [hwa]; exact (hs α hαM).mpr rfl⟩
        · right; exact ext fun w =>
            ⟨fun hw => mem_up.mpr ((hp w (hTH _ huM w hw)).mp hw),
             fun hw => by
               rcases mem_up.mp hw with hwa | hwb
               · rw [hwa]; exact (hp α hαM).mpr (Or.inl rfl)
               · rw [hwb]; exact (hp β hβM).mpr (Or.inr rfl)⟩
    · rintro ⟨hασ, hhom⟩
      refine (mem_sep (by definable)).mpr ⟨hασ, fun β hβσ hαβ => ?_⟩
      have hβM : β ∈ vRank H := hTH _ hσVH _ hβσ
      obtain ⟨z, hzM, hopP, hzop⟩ := hhom β hβM hβσ hαβ
      have hzeq : z = op α β := by
        refine ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩
        · rcases (hzop u (hTH _ hzM u hu)).mp hu with hs | hp
          · refine mem_up.mpr (Or.inl (ext fun w => ?_))
            exact ⟨fun hw => mem_up.mpr (Or.inl ((hs w (hTH _ (hTH _ hzM u hu) w hw)).mp hw)),
              fun hw => by
                have hwa : w = α := (mem_up.mp hw).elim id id
                rw [hwa]; exact (hs α hαM).mpr rfl⟩
          · refine mem_up.mpr (Or.inr (ext fun w => ?_))
            exact ⟨fun hw => mem_up.mpr ((hp w (hTH _ (hTH _ hzM u hu) w hw)).mp hw),
              fun hw => by
                rcases mem_up.mp hw with hwa | hwb
                · rw [hwa]; exact (hp α hαM).mpr (Or.inl rfl)
                · rw [hwb]; exact (hp β hβM).mpr (Or.inr rfl)⟩
        · rcases mem_up.mp hu with rfl | rfl
          · exact (hzop _ (hcl.2.1 hαM hαM)).mpr
              (Or.inl fun w _ => by rw [mem_up]; exact ⟨fun h => h.elim id id, Or.inl⟩)
          · exact (hzop _ (hcl.2.1 hαM hβM)).mpr (Or.inr fun w _ => mem_up)
      rw [hzeq] at hopP
      exact (hP.op_mem.mp hopP).2.symm
  -- Context inside ∃z: (Hm, σ, P, k, α, β, z) -> depths (6, 5, 4, 3, 2, 1, 0)
  have dp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => ∀ α, α ∈ M →
        (α ∈ i.1.1.1.2 ↔ α ∈ i.1.1.2 ∧
          ∀ β, β ∈ M → β ∈ i.1.1.2 → α ∈ β →
            ∃ z, z ∈ M ∧ op z i.2 ∈ i.1.2 ∧
              ∀ u, u ∈ M →
                (u ∈ z ↔
                  (∀ w, w ∈ M → (w ∈ u ↔ w = α)) ∨
                  (∀ w, w ∈ M → (w ∈ u ↔ w = α ∨ w = β))))) :=
    UP.all
      (UP.iff (UP.mem .last UT.last.old.old.old.old)
        (UP.and (UP.mem .last UT.last.old.old.old)
          (UP.all (UP.imp (UP.mem .last UT.last.old.old.old.old)
            (UP.imp (UP.mem UT.last.old .last)
              (UP.ex (UP.and
                (UP.opMem isVM_tr210 .last UT.last.old.old.old UT.last.old.old.old.old)
                (UP.all (UP.iff (UP.mem .last UT.last.old)
                  (UP.or
                    (UP.all (UP.iff (UP.mem .last UT.last.old)
                      (UP.eq .last UT.last.old.old.old.old)))
                    (UP.all (UP.iff (UP.mem .last UT.last.old)
                      (UP.or (UP.eq .last UT.last.old.old.old.old)
                             (UP.eq .last UT.last.old.old.old))))))))))))))
  have hdst := (up_emb4_210
    (p := fun M Hm' σ' P' k' => ∀ α, α ∈ M →
      (α ∈ Hm' ↔ α ∈ σ' ∧
        ∀ β, β ∈ M → β ∈ σ' → α ∈ β →
          ∃ z, z ∈ M ∧ op z k' ∈ P' ∧
            ∀ u, u ∈ M →
              (u ∈ z ↔
                (∀ w, w ∈ M → (w ∈ u ↔ w = α)) ∨
                (∀ w, w ∈ M → (w ∈ u ↔ w = α ∨ w = β)))))
    dp cH er hHmM hσVH hPM hkM).mp hsrc
  rw [hσ_fix, hPfix, hkfix] at hdst
  have hrHm_eq : app r Hm = Hm := ext fun α =>
    ⟨fun hα => (hsrc α (hTH _ hσVH _ (hrHm_sub α hα))).mpr
      ((hdst α (hTH _ hσVH _ (hrHm_sub α hα))).mp hα),
     fun hα => (hdst α (hTH _ hσVH _ (hHmsub α hα))).mpr
      ((hsrc α (hTH _ hσVH _ (hHmsub α hα))).mp hα)⟩
  exact ⟨hHmM, hHmsub, hrHm_eq⟩

private theorem r0_fixes_ord_trace_of_fixed_subset {H r σ X : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσVH : σ ∈ vRank H) (hσ_fix : app r σ = σ)
    (hXM : X ∈ vRank H) (hXfix : app r X = X) :
    let OT := sep σ (fun α => α ∈ X)
    OT ∈ vRank H ∧ OT ⊆ σ ∧ app r OT = OT := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  let OT := sep σ (fun α => α ∈ X)
  have hOTsub : OT ⊆ σ := fun α hα => ((mem_sep (by definable)).mp hα).1
  have hOTM : OT ∈ vRank H := hcl.2.2.2.2 hσVH hOTsub
  have hrOT_sub : app r OT ⊆ σ := by
    have hpres := (up_emb2_210 (UP.isSubM UT.last.old .last) cH er hOTM hσVH).mp
      ((isSubM_iff hTH hOTM).mpr hOTsub)
    rw [hσ_fix] at hpres
    exact (isSubM_iff hTH (er.1.app hOTM)).mp hpres
  have hsrc : ∀ α, α ∈ vRank H → (α ∈ OT ↔ α ∈ σ ∧ α ∈ X) := fun α _ =>
    mem_sep (by definable)
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ α, α ∈ M → (α ∈ i.1.1.2 ↔ α ∈ i.1.2 ∧ α ∈ i.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old.old.old)
      (UP.and (UP.mem .last UT.last.old.old) (UP.mem .last UT.last.old)))
  have hdst := (up_emb3_210
    (p := fun M OT' σ' X' => ∀ α, α ∈ M → (α ∈ OT' ↔ α ∈ σ' ∧ α ∈ X'))
    dp cH er hOTM hσVH hXM).mp hsrc
  rw [hσ_fix, hXfix] at hdst
  have hrOT_eq : app r OT = OT := ext fun α =>
    ⟨fun hα => (hsrc α (hTH _ hσVH _ (hrOT_sub α hα))).mpr
      ((hdst α (hTH _ hσVH _ (hrOT_sub α hα))).mp hα),
     fun hα => (hdst α (hTH _ hσVH _ (hOTsub α hα))).mpr
      ((hsrc α (hTH _ hσVH _ (hOTsub α hα))).mp hα)⟩
  exact ⟨hOTM, hOTsub, hrOT_eq⟩

/-! ## Section 3: Shared Single-Witness Setup, Ordinal Closure, & Subset Dichotomy Helpers -/

private theorem setup_w100 {κ H p q c : V}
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
      Ord (ρ ∅) ∧
      (∀ n, n ∈ omega V → Ord (ρ n)) ∧
      (∀ n, n ∈ omega V → ρ n ∈ ρ (succ n)) ∧
      (∀ n, n ∈ omega V → ρ n ∈ σ_O) ∧
      (∀ α, α ∈ σ_O ↔ ∃ n, n ∈ omega V ∧ α ∈ ρ n) ∧
      ρ ∅ ∈ σ_O ∧
      app r₀ σ_O = σ_O ∧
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
    have h := elem_app_eq_210 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_210 cH er₀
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
      UP.ball isVM_tr210 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr210 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_210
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
          UP.all (UP.imp (UP.opMem isVM_tr210 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_210
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_210 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_210 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  have hno_fix : ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False := fun α hge hα hfix => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have hαM : α ∈ vRank H := hTH _ hKSM _ (oKS.1 _ (hρ_KS n hn) _ hαn)
    have hstep_sub : ∀ k, k ∈ omega V → ρ k ⊆ α → ρ (succ k) ⊆ α := fun k hk hsub => by
      have hρkM : ρ k ∈ vRank H := hTH _ hKSM _ (hρ_KS k hk)
      have hpres := (up_emb2_210 (UP.isSubM UT.last.old .last) cH er₀ hρkM hαM).mp
        ((isSubM_iff hTH hρkM).mpr hsub)
      have hsub_r : app r₀ (ρ k) ⊆ app r₀ α := (isSubM_iff hTH (er₀.1.app hρkM)).mp hpres
      rwa [hρ_shift k hk, hfix] at hsub_r
    have hall : ∀ k, k ∈ omega V → ρ k ⊆ α :=
      omega_induction (fun k => ρ k ⊆ α) (by definable) hge hstep_sub
    exact mem_not_self α (hall n hn α hαn)
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, hσ_ord, hσH, hσVH,
    hρ_ord ∅ empty_mem_omega, hρ_ord, hasc, hρ_mem_σ, hσ_iff,
    hρ_mem_σ ∅ empty_mem_omega, hσ_fix, hno_fix⟩

private theorem r0_subset_sup_dichotomy_210 {H r σ ρ0 A : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσVH : σ ∈ vRank H) (oρ0 : Ord ρ0)
    (hσ_fix : app r σ = σ)
    (hno_fix : ∀ α, ρ0 ⊆ α → α ∈ σ → app r α = α → False)
    (hAM : A ∈ vRank H) (hAsub : A ⊆ σ) (hAfix : app r A = A) :
    un A ∈ ρ0 ∨ un A = σ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hu_ord : Ord (un A) := ord_un_of_ord_members fun y hy => oσ.mem (hAsub y hy)
  have hu_sub : un A ⊆ σ := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
    exact oσ.1 y (hAsub y hy) x hxy
  have huM : un A ∈ vRank H := by
    rcases hu_ord.trichotomy oσ with hlt | heq | hgt
    · exact hTH _ hσVH _ hlt
    · exact heq ▸ hσVH
    · exact (mem_not_self σ (hu_sub σ hgt)).elim
  have hru_sub : app r (un A) ⊆ σ := by
    have hpres := (up_emb2_210 (UP.isSubM UT.last.old .last) cH er huM hσVH).mp
      ((isSubM_iff hTH huM).mpr hu_sub)
    rw [hσ_fix] at hpres
    exact (isSubM_iff hTH (er.1.app huM)).mp hpres
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ x, x ∈ M → (x ∈ i.2 ↔ ∃ y, y ∈ M ∧ y ∈ i.1.2 ∧ x ∈ y)) :=
    UP.all
      (UP.iff (UP.mem .last UT.last.old)
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old) (UP.mem UT.last.old .last))))
  have hsrc : ∀ x, x ∈ vRank H → (x ∈ un A ↔ ∃ y, y ∈ vRank H ∧ y ∈ A ∧ x ∈ y) := fun x _ =>
    ⟨fun hx => by
        obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
        exact ⟨y, hTH _ hAM _ hy, hy, hxy⟩,
      fun ⟨y, _, hy, hxy⟩ => mem_un.mpr ⟨y, hy, hxy⟩⟩
  have hdst := (up_emb2_210
    (p := fun M A' u' => ∀ x, x ∈ M → (x ∈ u' ↔ ∃ y, y ∈ M ∧ y ∈ A' ∧ x ∈ y))
    dp cH er hAM huM).mp hsrc
  rw [hAfix] at hdst
  have hru_eq : app r (un A) = un A := ext fun x =>
    ⟨fun hx => (hsrc x (hTH _ hσVH _ (hru_sub x hx))).mpr
      ((hdst x (hTH _ hσVH _ (hru_sub x hx))).mp hx),
     fun hx => (hdst x (hTH _ hσVH _ (hu_sub x hx))).mpr
      ((hsrc x (hTH _ hσVH _ (hu_sub x hx))).mp hx)⟩
  rcases hu_ord.trichotomy oσ with hlt | heq | hgt
  · rcases oρ0.trichotomy hu_ord with hρlt | hρeq | hρgt
    · exact (hno_fix (un A) (hu_ord.1 _ hρlt) hlt hru_eq).elim
    · exact (hno_fix (un A) (fun _ hx => hρeq ▸ hx) hlt hru_eq).elim
    · left; exact hρgt
  · right; exact heq
  · exact (mem_not_self _ (hu_sub _ hgt)).elim

private theorem r0_subset_hitting_interval_210 {H r σ ρ0 A α₀ : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσVH : σ ∈ vRank H) (oρ0 : Ord ρ0)
    (hσ_fix : app r σ = σ)
    (hno_fix : ∀ α, ρ0 ⊆ α → α ∈ σ → app r α = α → False)
    (hAM : A ∈ vRank H) (hAsub : A ⊆ σ) (hAfix : app r A = A)
    (hα₀A : α₀ ∈ A) (hρ0_le_α₀ : ρ0 ⊆ α₀) :
    (∃ β₀, β₀ ∈ ρ0 ∧ β₀ ∈ A) ∧ un A = σ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hu_eq : un A = σ := by
    rcases r0_subset_sup_dichotomy_210 cH er oσ hσVH oρ0 hσ_fix hno_fix hAM hAsub hAfix with hlt | heq
    · have hρ0_le_u : ρ0 ⊆ un A := fun x hx => mem_un.mpr ⟨α₀, hα₀A, hρ0_le_α₀ x hx⟩
      exact (mem_not_self _ (hρ0_le_u _ hlt)).elim
    · exact heq
  have hAne : A ≠ ∅ := neEmpty_of_mem hα₀A
  obtain ⟨β₀, hβ₀A, hminA⟩ := foundation hAne
  have hβ₀σ : β₀ ∈ σ := hAsub β₀ hβ₀A
  have hβ₀M : β₀ ∈ vRank H := hTH _ hσVH _ hβ₀σ
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => i.2 ∈ i.1.2 ∧ i.2 ∈ i.1.1.2 ∧ ∀ β, β ∈ M → β ∈ i.2 → β ∉ i.1.1.2) :=
    UP.and (UP.mem .last UT.last.old)
      (UP.and (UP.mem .last UT.last.old.old)
        (UP.all (UP.imp (UP.mem .last UT.last.old)
          (UP.neg (UP.mem .last UT.last.old.old.old)))))
  have hres := (up_emb3_210
    (p := fun M A' σ' β' => β' ∈ σ' ∧ β' ∈ A' ∧ ∀ β, β ∈ M → β ∈ β' → β ∉ A')
    dp cH er hAM hσVH hβ₀M).mp ⟨hβ₀σ, hβ₀A, fun β _ hβ => hminA β hβ⟩
  rw [hAfix, hσ_fix] at hres
  obtain ⟨hrβσ, hrβA, hrmin⟩ := hres
  have hfixβ : app r β₀ = β₀ := by
    rcases (oσ.mem hβ₀σ).trichotomy (oσ.mem hrβσ) with h | h | h
    · exact (hrmin β₀ hβ₀M h hβ₀A).elim
    · exact h.symm
    · exact (hminA _ h hrβA).elim
  have hβ₀_in_ρ0 : β₀ ∈ ρ0 := by
    rcases oρ0.trichotomy (oσ.mem hβ₀σ) with hlt | heq | hgt
    · exact (hno_fix β₀ ((oσ.mem hβ₀σ).1 _ hlt) hβ₀σ hfixβ).elim
    · exact (hno_fix β₀ (fun _ hx => heq ▸ hx) hβ₀σ hfixβ).elim
    · exact hgt
  exact ⟨⟨β₀, hβ₀_in_ρ0, hβ₀A⟩, hu_eq⟩

/-! ## Section 4: Ordinal Closure & `r₀`-Fixity Helpers for Wave 100 Grand Synthesis -/

private theorem omegaRec_succ_props_210 {α : V} (oα : Ord α) :
    ∀ n, n ∈ omega V →
      Ord (app (omegaRec α succ) n) ∧
      α ⊆ app (omegaRec α succ) n ∧
      app (omegaRec α succ) n ∈ app (omegaRec α succ) (succ n) := by
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  refine omega_induction (fun n => Ord (app seq n) ∧ α ⊆ app seq n ∧ app seq n ∈ app seq (succ n))
    (by definable) ?_ ?_
  · rw [h0, hs ∅ empty_mem_omega, h0]
    exact ⟨oα, fun _ h => h, self_mem_succ α⟩
  · intro n hn ⟨on, hsub, _⟩
    rw [hs n hn, hs (succ n) (succ_mem_omega hn), hs n hn]
    exact ⟨on.succ, fun x hx => mem_succ.mpr (Or.inl (hsub x hx)), self_mem_succ _⟩

private theorem sigmaOPlusOmega_def_210 : T₁ (sigmaOPlusOmega (V := V)) := by
  unfold sigmaOPlusOmega; definable

private theorem sigmaOPlusOmega_props_210 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmega α) ∧
    IsLimitOrd (sigmaOPlusOmega α) ∧
    α ∈ sigmaOPlusOmega α ∧
    (∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α succ) n) := by
  let seq := omegaRec α succ
  have hp := omegaRec_succ_props_210 oα
  have hiff : ∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app seq n := fun x => by
    unfold sigmaOPlusOmega
    exact ⟨fun h => by
        obtain ⟨s, hs, hxs⟩ := mem_un.mp h
        obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hs
        exact ⟨n, hn, hxs⟩,
      fun ⟨n, hn, hxn⟩ => mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hxn⟩⟩
  have hord : Ord (sigmaOPlusOmega α) := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hiff y).mpr ⟨n, hn, (hp n hn).1.1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hp n hn).1.2 x hxn a ha b hb
  have hα_in : α ∈ sigmaOPlusOmega α :=
    (hiff α).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, by
      have h := (hp ∅ empty_mem_omega).2.2
      rwa [omegaRec_zero (by definable)] at h⟩
  have h0_in : ∅ ∈ sigmaOPlusOmega α := by
    rcases oα.trichotomy ord_empty with hlt | heq | hgt
    · exact (not_mem_empty _ hlt).elim
    · exact heq ▸ hα_in
    · exact hord.1 α hα_in ∅ hgt
  have hlim : IsLimitOrd (sigmaOPlusOmega α) :=
    ⟨hord, h0_in, fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      refine (hiff (succ x)).mpr ⟨succ (succ n), succ_mem_omega (succ_mem_omega hn), ?_⟩
      have hsn_mem : app seq n ∈ app seq (succ n) := (hp n hn).2.2
      have hssn_eq : app seq (succ (succ n)) = succ (app seq (succ n)) :=
        omegaRec_succ (by definable) (succ_mem_omega hn)
      have hx_sn : x ∈ app seq (succ n) := (hp (succ n) (succ_mem_omega hn)).1.1 _ hsn_mem x hxn
      have hsn_ord : Ord (app seq (succ n)) := (hp (succ n) (succ_mem_omega hn)).1
      rw [hssn_eq]
      rcases (hsn_ord.mem hx_sn).succ.trichotomy hsn_ord with hlt | heq | hgt
      · exact mem_succ.mpr (Or.inl hlt)
      · exact mem_succ.mpr (Or.inr heq)
      · exfalso
        rcases mem_succ.mp hgt with hlt' | heq'
        · exact mem_not_self _ (hsn_ord.mem_trans hx_sn hlt')
        · exact mem_not_self _ (heq' ▸ hx_sn)⟩
  exact ⟨hord, hlim, hα_in, hiff⟩

private theorem sigmaOPlusOmega_subset_of_limit_210 {α γ : V}
    (oα : Ord α) (oγ : Ord γ) (hαγ : α ∈ γ)
    (hlim : ∀ x, x ∈ γ → ∃ y, y ∈ γ ∧ x ∈ y) :
    sigmaOPlusOmega α ⊆ γ := by
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hmem : ∀ n, n ∈ omega V → app seq n ∈ γ :=
    omega_induction (fun n => app seq n ∈ γ) (by definable)
      (by rw [h0]; exact hαγ)
      (fun n hn ih => by
        rw [hs n hn]
        obtain ⟨y, hyγ, hxy⟩ := hlim (app seq n) ih
        rcases (oγ.mem hyγ).trichotomy (oγ.mem ih).succ with h1 | h2 | h3
        · rcases mem_succ.mp h1 with h | rfl
          · exact (mem_not_self _ ((oγ.mem ih).mem_trans h hxy)).elim
          · exact (mem_not_self _ hxy).elim
        · exact h2 ▸ hyγ
        · exact oγ.1 y hyγ _ h3)
  intro x hx
  obtain ⟨n, hn, hxn⟩ := (sigmaOPlusOmega_props_210 oα).2.2.2 x |>.mp hx
  exact oγ.1 _ (hmem n hn) x hxn

private theorem omegaRec_sigmaOPlusOmega_props_210 {α : V} (oα : Ord α) :
    ∀ n, n ∈ omega V →
      Ord (app (omegaRec α sigmaOPlusOmega) n) ∧
      α ⊆ app (omegaRec α sigmaOPlusOmega) n ∧
      app (omegaRec α sigmaOPlusOmega) n ∈ app (omegaRec α sigmaOPlusOmega) (succ n) := by
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_210
  let seq := omegaRec α sigmaOPlusOmega
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  refine omega_induction
    (fun n => Ord (app seq n) ∧ α ⊆ app seq n ∧ app seq n ∈ app seq (succ n))
    (by definable) ?_ ?_
  · rw [h0, hs ∅ empty_mem_omega, h0]
    exact ⟨oα, fun _ h => h, (sigmaOPlusOmega_props_210 oα).2.2.1⟩
  · intro n hn ⟨on, hsub, hmem⟩
    have hstep := sigmaOPlusOmega_props_210 on
    rw [hs n hn, hs (succ n) (succ_mem_omega hn), hs n hn]
    exact ⟨hstep.1, fun x hx => hstep.1.1 (app seq n) hstep.2.2.1 x (hsub x hx),
      (sigmaOPlusOmega_props_210 hstep.1).2.2.1⟩

private theorem sigmaOPlusOmegaSq_props_210 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmegaSq α) ∧
    IsLimitOrd (sigmaOPlusOmegaSq α) ∧
    α ∈ sigmaOPlusOmegaSq α ∧
    (∀ x, x ∈ sigmaOPlusOmegaSq α ↔ ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α sigmaOPlusOmega) n) := by
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_210
  let seq := omegaRec α sigmaOPlusOmega
  have hp := omegaRec_sigmaOPlusOmega_props_210 oα
  have hiff : ∀ x, x ∈ sigmaOPlusOmegaSq α ↔ ∃ n, n ∈ omega V ∧ x ∈ app seq n := fun x => by
    unfold sigmaOPlusOmegaSq
    exact ⟨fun h => by
        obtain ⟨s, hs, hxs⟩ := mem_un.mp h
        obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hs
        exact ⟨n, hn, hxs⟩,
      fun ⟨n, hn, hxn⟩ => mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hxn⟩⟩
  have hord : Ord (sigmaOPlusOmegaSq α) := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hiff y).mpr ⟨n, hn, (hp n hn).1.1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hp n hn).1.2 x hxn a ha b hb
  have hα_in : α ∈ sigmaOPlusOmegaSq α :=
    (hiff α).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, by
      have h := (hp ∅ empty_mem_omega).2.2
      rwa [omegaRec_zero dSO] at h⟩
  have h0_in : ∅ ∈ sigmaOPlusOmegaSq α := by
    rcases oα.trichotomy ord_empty with hlt | heq | hgt
    · exact (not_mem_empty _ hlt).elim
    · exact heq ▸ hα_in
    · exact hord.1 α hα_in ∅ hgt
  have hlim : IsLimitOrd (sigmaOPlusOmegaSq α) :=
    ⟨hord, h0_in, fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      have hsn_lim : IsLimitOrd (app seq (succ n)) := by
        rw [omegaRec_succ dSO hn]
        exact (sigmaOPlusOmega_props_210 (hp n hn).1).2.1
      have hx_sn : x ∈ app seq (succ n) :=
        (hp (succ n) (succ_mem_omega hn)).1.1 _ (hp n hn).2.2 x hxn
      exact (hiff (succ x)).mpr ⟨succ n, succ_mem_omega hn, hsn_lim.2.2 x hx_sn⟩⟩
  exact ⟨hord, hlim, hα_in, hiff⟩

private theorem op_mem_vRank_limit_210 {σ a b : V}
    (oσ : Ord σ) (hsucc : ∀ α, α ∈ σ → succ α ∈ σ)
    (ha : a ∈ vRank σ) (hb : b ∈ vRank σ) : op a b ∈ vRank σ := by
  have hcl : ∀ x y, x ∈ vRank σ → y ∈ vRank σ → up x y ∈ vRank σ := fun x y hx hy => by
    obtain ⟨α, hα, hxα⟩ := (mem_vRank_iff oσ).mp hx
    obtain ⟨β, hβ, hyβ⟩ := (mem_vRank_iff oσ).mp hy
    have hmem_succ : ∀ {ξ u}, ξ ∈ σ → u ⊆ vRank ξ → u ∈ vRank (succ ξ) := fun {ξ u} hξ hu => by
      rw [vRank_succ (oσ.mem hξ)]; exact mem_pow.mpr hu
    have hvr_sub : ∀ {ξ η}, ξ ∈ σ → η ∈ σ → ξ ⊆ η → vRank ξ ⊆ vRank η := fun {ξ η} hξ hη hle =>
      fun z hz => by
        obtain ⟨ζ, hζ, hzζ⟩ := (mem_vRank_iff (oσ.mem hξ)).mp hz
        exact (mem_vRank_iff (oσ.mem hη)).mpr ⟨ζ, hle ζ hζ, hzζ⟩
    obtain ⟨γ, hγ, hxγ, hyγ⟩ : ∃ γ, γ ∈ σ ∧ x ∈ vRank γ ∧ y ∈ vRank γ := by
      rcases (oσ.mem hα).trichotomy (oσ.mem hβ) with h | h | h
      · exact ⟨succ β, hsucc β hβ,
          hmem_succ hβ (fun z hz => hvr_sub hα hβ ((oσ.mem hβ).1 α h) z (hxα z hz)),
          hmem_succ hβ hyβ⟩
      · exact ⟨succ α, hsucc α hα, hmem_succ hα hxα, hmem_succ hα (h ▸ hyβ)⟩
      · exact ⟨succ α, hsucc α hα, hmem_succ hα hxα,
          hmem_succ hα (fun z hz => hvr_sub hβ hα ((oσ.mem hα).1 β h) z (hyβ z hz))⟩
    have hup_sub : up x y ⊆ vRank γ := fun z hz => by
      rcases mem_up.mp hz with rfl | rfl
      · exact hxγ
      · exact hyγ
    exact (mem_vRank_iff oσ).mpr ⟨succ γ, hsucc γ hγ, fun z hz =>
      hvr_sub hγ (hsucc γ hγ) (fun _ hw => mem_succ.mpr (Or.inl hw)) z (hup_sub z hz)⟩
  exact hcl (up a a) (up a b) (hcl a a ha ha) (hcl a b ha hb)

private theorem oneExtendible_src_closed_plus_omega_210 {κ H p : V}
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
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_210 oα
  have hsub_κ : sigmaOPlusOmega α ⊆ κ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oκ.1 _ (hmem_κ n hn) x hxn
  rcases oSO.trichotomy oκ with hlt | heq | hgt
  · exact hlt
  · exfalso
    let s := graph (omega V) (app seq)
    have hs_sub : s ⊆ vRank κ := fun z hz => by
      obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
      exact op_mem_vRank_limit_210 oκ cκ.limit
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
      UP.ball isVM_tr210 UT.last.old.old
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr210 UT.last.old .last UT.last.old.old.old)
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
        UP.all (UP.imp (UP.opMem isVM_tr210 UT.last.old.old .last UT.last.old.old.old)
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
          ((((InM.nil _ ()).more (ep.1.app hs_VK)).more (ep.1.app hnVK)).more
            (ep.1.app hρnVK))))).mp
        (fun z _ hz => ((isFun_graph (by definable) hmem_κ).op_mem.mp hz).2.trans
          (app_graph (by definable) hn))
      rwa [cp.2.2 n (oκ.mem_trans hω_κ hn)] at h
    have hyeq : y = app seq n := (huniq y hyVH hony).trans (cp.2.2 (app seq n) (hmem_κ n hn))
    rw [hyeq] at hκy
    exact mem_not_self _ (oκ.1 _ (hmem_κ n hn) _ hκy)
  · exact (mem_not_self _ (hsub_κ _ hgt)).elim

private theorem oneExtendible_target_closed_plus_omega_sq_210 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H := by
  have hκ_cl_ω := oneExtendible_src_closed_plus_omega_210 oκ oH ep cp
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_210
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
    have ⟨oSq, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_210 oα
    have hsub_κ : sigmaOPlusOmegaSq α ⊆ κ := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
      exact oκ.1 _ (hmem_κ n hn) x hxn
    rcases oSq.trichotomy oκ with hlt | heq | hgt
    · exact hlt
    · exfalso
      let s := graph (omega V) (app seq)
      have hs_sub : s ⊆ vRank κ := fun z hz => by
        obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
        exact op_mem_vRank_limit_210 oκ cκ.limit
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
        UP.ball isVM_tr210 UT.last.old.old
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
            (UP.ex (UP.and (UP.opMem isVM_tr210 UT.last.old .last UT.last.old.old.old)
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
          UP.all (UP.imp (UP.opMem isVM_tr210 UT.last.old.old .last UT.last.old.old.old)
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
            ((((InM.nil _ ()).more (ep.1.app hs_VK)).more (ep.1.app hnVK)).more
              (ep.1.app hρnVK))))).mp
          (fun z _ hz => ((isFun_graph (by definable) hmem_κ).op_mem.mp hz).2.trans
            (app_graph (by definable) hn))
        rwa [cp.2.2 n (oκ.mem_trans hω_κ hn)] at h
      have hyeq : y = app seq n := (huniq y hyVH hony).trans (cp.2.2 (app seq n) (hmem_κ n hn))
      rw [hyeq] at hκy
      exact mem_not_self _ (oκ.1 _ (hmem_κ n hn) _ hκy)
    · exact (mem_not_self _ (hsub_κ _ hgt)).elim
  have hpush_src : ∀ α, α ∈ κ →
      ∃ μ, μ ∈ vRank (succ κ) ∧ μ ∈ κ ∧ α ∈ μ ∧
        ∀ β, β ∈ μ →
          ∃ γ, γ ∈ vRank (succ κ) ∧ γ ∈ μ ∧ β ∈ γ ∧
            ∀ x, x ∈ γ → ∃ y, y ∈ vRank (succ κ) ∧ y ∈ γ ∧ x ∈ y := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    have ⟨oSq, _, hαSq, hSq_iff⟩ := sigmaOPlusOmegaSq_props_210 oα
    have hSqκ : sigmaOPlusOmegaSq α ∈ κ := hκ_cl_sq α hακ
    let seq := omegaRec α sigmaOPlusOmega
    have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
      fun n hn => omegaRec_succ dSO hn
    have hp_seq := omegaRec_sigmaOPlusOmega_props_210 oα
    refine ⟨sigmaOPlusOmegaSq α,
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hSqκ),
      hSqκ, hαSq, fun β hβ => ?_⟩
    obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    let γ := app seq (succ n)
    have hγ_mem : γ ∈ sigmaOPlusOmegaSq α :=
      (hSq_iff γ).mpr ⟨succ (succ n), succ_mem_omega (succ_mem_omega hn),
        (hp_seq (succ n) (succ_mem_omega hn)).2.2⟩
    have hγ_eq : γ = sigmaOPlusOmega (app seq n) := hs n hn
    have hγ_lim : IsLimitOrd γ := hγ_eq ▸ (sigmaOPlusOmega_props_210 (hp_seq n hn).1).2.1
    have hβγ : β ∈ γ := (hp_seq (succ n) (succ_mem_omega hn)).1.1 _ (hp_seq n hn).2.2 β hβn
    have hγ_κ : γ ∈ κ := oκ.mem_trans hSqκ hγ_mem
    refine ⟨γ, ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hγ_κ),
      hγ_mem, hβγ, fun x hx => ?_⟩
    exact ⟨succ x, ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ)
        (oκ.mem_trans hγ_κ (hγ_lim.2.2 x hx))),
      hγ_lim.2.2 x hx, self_mem_succ x⟩
  have dpPush : UP IsVModel (Ctx.nil V).more
      (fun M i => ∀ α, α ∈ i.2 →
        ∃ μ, μ ∈ M ∧ μ ∈ i.2 ∧ α ∈ μ ∧
          ∀ β, β ∈ μ →
            ∃ γ, γ ∈ M ∧ γ ∈ μ ∧ β ∈ γ ∧
              ∀ x, x ∈ γ → ∃ y, y ∈ M ∧ y ∈ γ ∧ x ∈ y) :=
    UP.ball isVM_tr210 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.mem UT.last.old .last)
          (UP.ball isVM_tr210 .last
            (UP.ex (UP.and (UP.mem .last UT.last.old.old)
              (UP.and (UP.mem UT.last.old .last)
                (UP.ball isVM_tr210 .last
                  (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                    (UP.mem UT.last.old .last)))))))))))
  let v1 : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn1 : NamesU (Γ := (Ctx.nil V).more) v1 := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φP, hφP⟩ := dpPush.compile hn1
  have h1P := ep.2 φP (fun _ => κ) (fun _ => hκ_VK)
  have hpush_tgt := ((hφP _ hMK ((), κ) ((InM.nil _ ()).more hκ_VK)).symm.trans
    (h1P.trans (hφP _ hMH ((), app p κ) ((InM.nil _ ()).more (ep.1.app hκ_VK))))).mp
    (fun α hακ => hpush_src α hακ)
  rw [hpκ] at hpush_tgt
  intro α hαH
  have oα : Ord α := oH.mem hαH
  obtain ⟨μ, _, hμH, hαμ, hμ_cl⟩ := hpush_tgt α hαH
  have oμ : Ord μ := oH.mem hμH
  let seq := omegaRec α sigmaOPlusOmega
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hseq_μ : ∀ n, n ∈ omega V → app seq n ∈ μ :=
    omega_induction (fun n => app seq n ∈ μ) (by definable)
      (by rw [h0]; exact hαμ)
      (fun n hn ih => by
        rw [hs n hn]
        obtain ⟨γ, _, hγμ, hβγ, hγlim⟩ := hμ_cl (app seq n) ih
        have oγ : Ord γ := oμ.mem hγμ
        have oβ : Ord (app seq n) := oμ.mem ih
        have hsub_γ : sigmaOPlusOmega (app seq n) ⊆ γ :=
          sigmaOPlusOmega_subset_of_limit_210 oβ oγ hβγ (fun x hx => by
            obtain ⟨y, _, hyγ, hxy⟩ := hγlim x hx
            exact ⟨y, hyγ, hxy⟩)
        rcases (sigmaOPlusOmega_props_210 oβ).1.trichotomy oγ with hlt | heq | hgt
        · exact oμ.1 γ hγμ _ hlt
        · exact heq ▸ hγμ
        · exact (mem_not_self _ (hsub_γ _ hgt)).elim)
  have ⟨oSq, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_210 oα
  have hsub_μ : sigmaOPlusOmegaSq α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
    exact oμ.1 _ (hseq_μ n hn) x hxn
  rcases oSq.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 μ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

private theorem step_sigmaOPlusOmega_fixes_210 {H r β : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oβ : Ord β) (hβ'H : sigmaOPlusOmega β ∈ H) (hβ_fix : app r β = β) :
    app r (sigmaOPlusOmega β) = sigmaOPlusOmega β := by
  let β' := sigmaOPlusOmega β
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have ⟨_, _, _, hβ'_iff⟩ := sigmaOPlusOmega_props_210 oβ
  have hβ'VH : β' ∈ vRank H := ord_mem_vRank oH hβ'H
  let seq := omegaRec β succ
  have h0 : app seq ∅ = β := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hseq_mem_β' : ∀ n, n ∈ omega V → app seq n ∈ β' := fun n hn =>
    (hβ'_iff (app seq n)).mpr ⟨succ n, succ_mem_omega hn, (omegaRec_succ_props_210 oβ n hn).2.2⟩
  have hseq_fix : ∀ n, n ∈ omega V → app r (app seq n) = app seq n :=
    omega_induction (fun n => app r (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hβ_fix)
      (fun n hn ih => by
        have hnM : app seq n ∈ vRank H := hTH _ hβ'VH _ (hseq_mem_β' n hn)
        have hsnM : app seq (succ n) ∈ vRank H :=
          hTH _ hβ'VH _ (hseq_mem_β' (succ n) (succ_mem_omega hn))
        rw [hs n hn] at hsnM ⊢
        rw [elem_fixes_succ_210 cH er hnM hsnM, ih])
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_210 cH er
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) β' :=
    isFun_graph (by definable) hseq_mem_β'
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hβ'VH) _ (mem_funcs.mpr hg_fun)
  have hfwd_src : ∀ γ, γ ∈ β' →
      ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧
        ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ γ ∈ y := by
    intro γ hγ
    obtain ⟨n, hn, hγn⟩ := (hβ'_iff γ).mp hγ
    exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hβ'VH _ (hseq_mem_β' n hn),
      hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hγn⟩
  have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ γ, γ ∈ i.2 →
        ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ γ ∈ y) :=
    UP.ball isVM_tr210 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem isVM_tr210 UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last)))))
  have hfwd := (up_emb3_210
    (p := fun M w' g' σ' => ∀ γ, γ ∈ σ' →
      ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ γ ∈ y)
    dpFwd cH er hwM hgM hβ'VH).mp hfwd_src
  rw [hfixω] at hfwd
  refine ext fun γ => ⟨fun hγ => ?_, fun hγ => ?_⟩
  · obtain ⟨n, _, hn, y, hyM, hony, hγy⟩ := hfwd γ hγ
    have hnM : n ∈ vRank H := hTH _ hwM _ hn
    have hsnM : app seq n ∈ vRank H := hTH _ hβ'VH _ (hseq_mem_β' n hn)
    have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r (graph (omega V) (app seq)) →
        z = app r (app seq n) := by
      have dpU : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
        UP.all (UP.imp (UP.opMem isVM_tr210 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      have h := (up_emb3_210
        (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
        dpU cH er hgM hnM hsnM).mp
        (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rwa [elem_fixes_mem_omega_210 cH er n hn] at h
    have hyeq : y = app seq n := (huniq y hyM hony).trans (hseq_fix n hn)
    exact (hβ'_iff γ).mpr ⟨n, hn, hyeq ▸ hγy⟩
  · obtain ⟨n, hn, hγn⟩ := (hβ'_iff γ).mp hγ
    have hsnM : app seq n ∈ vRank H := hTH _ hβ'VH _ (hseq_mem_β' n hn)
    have hsub : app seq n ⊆ β' := fun δ hδ => (hβ'_iff δ).mpr ⟨n, hn, hδ⟩
    have hsub_r : app r (app seq n) ⊆ app r β' :=
      (up_emb2_210 (UP.isSubM UT.last.old .last) cH er hsnM hβ'VH).mp
        ((isSubM_iff hTH hsnM).mpr hsub)
      |> (isSubM_iff hTH (er.1.app hsnM)).mp
    rw [hseq_fix n hn] at hsub_r
    exact hsub_r γ hγn

private theorem parityFlip_zero_210 : parityFlip (∅ : V) = succ ∅ :=
  ext fun y => by
    unfold parityFlip; rw [mem_sep (by definable)]; exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

private theorem parityFlip_succ_zero_210 : parityFlip (succ (∅ : V)) = ∅ :=
  ext fun y => by
    unfold parityFlip; rw [mem_sep (by definable)]
    exact ⟨fun ⟨_, heq⟩ => (not_mem_empty ∅ (heq ▸ self_mem_succ ∅)).elim,
      fun h => (not_mem_empty y h).elim⟩

private theorem parityFn_zero_210 : app (parityFn (V := V)) ∅ = ∅ :=
  omegaRec_zero (by unfold parityFlip; definable)

private theorem parityFn_succ_210 {n : V} (hn : n ∈ omega V) :
    app (parityFn (V := V)) (succ n) = parityFlip (app parityFn n) :=
  omegaRec_succ (by unfold parityFlip; definable) hn

private theorem parityFn_vals_210 :
    ∀ n, n ∈ omega V →
      app (parityFn (V := V)) n = ∅ ∨ app (parityFn (V := V)) n = succ ∅ := by
  refine omega_induction
    (fun n => app (parityFn (V := V)) n = ∅ ∨ app (parityFn (V := V)) n = succ ∅)
    (by definable) (Or.inl parityFn_zero_210) ?_
  intro n hn ih
  rw [parityFn_succ_210 hn]
  rcases ih with h | h
  · right; rw [h]; exact parityFlip_zero_210
  · left; rw [h]; exact parityFlip_succ_zero_210

/-! ## Section 5: Theorem 1 — Pair-Coloring Homogeneous-Anchor Rigidity -/

/-- **Theorem 1a (`oneExtendible_intI3_r0_fixed_pair_coloring_hom_anchor_dichotomy`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for ANY `r₀`-fixed pair-coloring `P ∈ vRank H` (`IsFun P (cart σ_O σ_O) (omega V)`,
    `app r₀ P = P`) and ANY color `k ∈ omega V`, letting
    `Hom_k(P) := sep σ_O (fun α => ∀ β, β ∈ σ_O → α ∈ β → app P (op α β) = k)`:
    - `Hom_k(P) ∈ vRank H`, `Hom_k(P) ⊆ σ_O`, `app r₀ (Hom_k(P)) = Hom_k(P)`, and
      `un (Hom_k(P)) ∈ ρ ∅ ∨ un (Hom_k(P)) = σ_O`.
    - If `∃ α₀ ∈ σ_O, ρ ∅ ⊆ α₀ ∧ (∀ β ∈ σ_O, α₀ ∈ β → app P (op α₀ β) = k)`, then BOTH
      `(∃ β₀ ∈ ρ ∅, ∀ β ∈ σ_O, β₀ ∈ β → app P (op β₀ β) = k)` AND `un (Hom_k(P)) = σ_O`. -/
theorem oneExtendible_intI3_r0_fixed_pair_coloring_hom_anchor_dichotomy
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
      ∀ P k, P ∈ vRank H → IsFun P (cart σ_O σ_O) (omega V) → app r₀ P = P →
        k ∈ omega V →
        let Hm := sep σ_O (fun α => ∀ β, β ∈ σ_O → α ∈ β → app P (op α β) = k)
        (Hm ∈ vRank H ∧ Hm ⊆ σ_O ∧ app r₀ Hm = Hm ∧ (un Hm ∈ ρ ∅ ∨ un Hm = σ_O)) ∧
        ((∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ ∀ β, β ∈ σ_O → α₀ ∈ β → app P (op α₀ β) = k) →
          (∃ β₀, β₀ ∈ ρ ∅ ∧ ∀ β, β ∈ σ_O → β₀ ∈ β → app P (op β₀ β) = k) ∧ un Hm = σ_O) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH, oρ0, _, _, _, _, _, hσ_fix, hno_fix⟩ :=
    setup_w100 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro P k hPM hP hPfix hkω
  obtain ⟨hHmM, hHmsub, hrHm_eq⟩ :=
    r0_fixes_hom_of_fixed_pair_coloring cH er₀ hσVH hσ_fix hPM hP hPfix hkω
  refine ⟨⟨hHmM, hHmsub, hrHm_eq,
      r0_subset_sup_dichotomy_210 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hHmM hHmsub hrHm_eq⟩, ?_⟩
  rintro ⟨α₀, hα₀σ, hρ0_le_α₀, hhomα₀⟩
  have hα₀Hm : α₀ ∈ sep _ (fun α => ∀ β, β ∈ _ → α ∈ β → app P (op α β) = k) :=
    (mem_sep (by definable)).mpr ⟨hα₀σ, hhomα₀⟩
  obtain ⟨⟨β₀, hβ₀ρ, hβ₀Hm⟩, hu_eq⟩ :=
    r0_subset_hitting_interval_210 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hHmM hHmsub hrHm_eq hα₀Hm hρ0_le_α₀
  exact ⟨⟨β₀, hβ₀ρ, ((mem_sep (by definable)).mp hβ₀Hm).2⟩, hu_eq⟩

/-- **Corollary 1b (`no_1extendible_intI3_with_r0_fixed_pair_coloring_hom_anchor_only_in_interval`)**:
    In pure `ZF`, NO `r₀`-fixed pair-coloring `P : σ_O × σ_O → ω` in `vRank H` can have a
    `k`-homogeneous anchor `α₀ ∈ [ρ ∅, σ_O)` without ALSO having one strictly below `ρ ∅`
    (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_pair_coloring_hom_anchor_only_in_interval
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
      ∀ P k, P ∈ vRank H → IsFun P (cart σ_O σ_O) (omega V) → app r₀ P = P →
        k ∈ omega V →
        (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ ∀ β, β ∈ σ_O → α₀ ∈ β → app P (op α₀ β) = k) →
        (∀ β₀, β₀ ∈ ρ ∅ → ¬ (∀ β, β ∈ σ_O → β₀ ∈ β → app P (op β₀ β) = k)) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH, oρ0, _, _, _, _, _, hσ_fix, hno_fix⟩ :=
    setup_w100 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro P k hPM hP hPfix hkω ⟨α₀, hα₀σ, hρ0_le_α₀, hhomα₀⟩ hno
  obtain ⟨hHmM, hHmsub, hrHm_eq⟩ :=
    r0_fixes_hom_of_fixed_pair_coloring cH er₀ hσVH hσ_fix hPM hP hPfix hkω
  have hα₀Hm : α₀ ∈ sep _ (fun α => ∀ β, β ∈ _ → α ∈ β → app P (op α β) = k) :=
    (mem_sep (by definable)).mpr ⟨hα₀σ, hhomα₀⟩
  obtain ⟨⟨β₀, hβ₀ρ, hβ₀Hm⟩, _⟩ :=
    r0_subset_hitting_interval_210 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hHmM hHmsub hrHm_eq hα₀Hm hρ0_le_α₀
  exact hno β₀ hβ₀ρ ((mem_sep (by definable)).mp hβ₀Hm).2

/-! ## Section 6: Theorem 2 — `V_{σ_O}` Substructure Ordinal-Supremum Gap -/

/-- **Theorem 2a (`oneExtendible_intI3_r0_fixed_VsigmaO_substructure_ord_trace_dichotomy`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for ANY `r₀`-fixed subset `X ∈ vRank H` with `X ⊆ vRank σ_O` (`app r₀ X = X`),
    letting `OT := sep σ_O (fun α => α ∈ X)`:
    `OT ∈ vRank H ∧ OT ⊆ σ_O ∧ app r₀ OT = OT ∧ (un OT ∈ ρ ∅ ∨ un OT = σ_O)`. -/
theorem oneExtendible_intI3_r0_fixed_VsigmaO_substructure_ord_trace_dichotomy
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
      ∀ X, X ∈ vRank H → X ⊆ vRank σ_O → app r₀ X = X →
        let OT := sep σ_O (fun α => α ∈ X)
        OT ∈ vRank H ∧ OT ⊆ σ_O ∧ app r₀ OT = OT ∧ (un OT ∈ ρ ∅ ∨ un OT = σ_O) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH, oρ0, _, _, _, _, _, hσ_fix, hno_fix⟩ :=
    setup_w100 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro X hXM _ hXfix
  obtain ⟨hOTM, hOTsub, hrOT_eq⟩ := r0_fixes_ord_trace_of_fixed_subset cH er₀ hσVH hσ_fix hXM hXfix
  exact ⟨hOTM, hOTsub, hrOT_eq,
    r0_subset_sup_dichotomy_210 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hOTM hOTsub hrOT_eq⟩

/-- **Corollary 2b (`no_1extendible_intI3_with_r0_fixed_VsigmaO_substructure_ord_sup_in_interval`)**:
    In pure `ZF`, NO `r₀`-fixed subset `X ⊆ vRank σ_O` in `vRank H` can have the ordinal
    supremum `un (sep σ_O (fun α => α ∈ X))` lie inside `[ρ ∅, σ_O)` (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_VsigmaO_substructure_ord_sup_in_interval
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
      ∀ X, X ∈ vRank H → X ⊆ vRank σ_O → app r₀ X = X →
        let s := un (sep σ_O (fun α => α ∈ X))
        ρ ∅ ⊆ s → s ∈ σ_O → False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH, oρ0, _, _, _, _, _, hσ_fix, hno_fix⟩ :=
    setup_w100 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro X hXM _ hXfix hge hlt
  obtain ⟨hOTM, hOTsub, hrOT_eq⟩ := r0_fixes_ord_trace_of_fixed_subset cH er₀ hσVH hσ_fix hXM hXfix
  rcases r0_subset_sup_dichotomy_210 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hOTM hOTsub hrOT_eq with h1 | h2
  · exact mem_not_self _ (hge _ h1)
  · rw [h2] at hlt; exact mem_not_self _ hlt

/-! ## Section 7: Theorem 3 — Centennial Wave 100 Grand Synthesis Cliff -/

/-- **Theorem 3 (`oneExtendible_intI3_centennial_wave100_grand_synthesis`)**:
    Unified Centennial Wave 100 Grand Synthesis Theorem from ONLY a single `1-ext(κ, H, p)`
    witness and `IsIntElem (vRank κ) q`, simultaneously packaging for the SAME witness
    `t₀, x₀, r₀, ρ, σ_O`:
    - (a) `∀ n : Nat`, `Elementary (vRank (iterSucc n σ_O)) (graph (vRank (iterSucc n σ_O)) (app r₀))`,
    - (b) `∀ k : Nat`, `Elementary (vRank (iterSigmaOPlusOmega k σ_O)) (graph (vRank (iterSigmaOPlusOmega k σ_O)) (app r₀))`,
    - (c) `Elementary (vRank (sigmaOPlusOmegaSq σ_O)) (graph (vRank (sigmaOPlusOmegaSq σ_O)) (app r₀))`,
    - (d) explicit disjoint clubs `C_even, C_odd` in `σ_O`,
    - (e) `r₀`-fixed subset supremum dichotomy and no nonempty `r₀`-fixed subset of `[ρ ∅, σ_O)`. -/
theorem oneExtendible_intI3_centennial_wave100_grand_synthesis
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
      let C_even := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = ∅ ∧ x = ρ n)
      let C_odd := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = succ ∅ ∧ x = ρ n)
      (∀ n : Nat, Elementary (vRank (iterSucc n σ_O))
        (graph (vRank (iterSucc n σ_O)) (app r₀))) ∧
      (∀ k : Nat, Elementary (vRank (iterSigmaOPlusOmega k σ_O))
        (graph (vRank (iterSigmaOPlusOmega k σ_O)) (app r₀))) ∧
      Elementary (vRank (sigmaOPlusOmegaSq σ_O))
        (graph (vRank (sigmaOPlusOmegaSq σ_O)) (app r₀)) ∧
      (IsClubIn σ_O C_even ∧ IsClubIn σ_O C_odd ∧ (∀ x, x ∈ C_even → x ∈ C_odd → False)) ∧
      (∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A → un A ∈ ρ ∅ ∨ un A = σ_O) ∧
      (∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A →
        (∃ α₀, α₀ ∈ A ∧ ρ ∅ ⊆ α₀) → (∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ A) ∧ un A = σ_O) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hσVH, oρ0,
    hρ_ord, hasc, hρ_mem_σ, hσ_iff, _, hσ_fix, hno_fix⟩ :=
    setup_w100 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let C_even := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = ∅ ∧ x = ρ n)
  let C_odd := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = succ ∅ ∧ x = ρ n)
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hTH : TransSet (vRank H) := trans_vRank oH
  -- (a) ∀ n : Nat, Elementary (vRank (iterSucc n σ_O))
  have ha_step : ∀ n : Nat,
      Ord (iterSucc n σ_O) ∧ iterSucc n σ_O ∈ H ∧ app r₀ (iterSucc n σ_O) = iterSucc n σ_O := by
    intro n
    induction n with
    | zero => exact ⟨oσ, hσH, hσ_fix⟩
    | succ k ih =>
      obtain ⟨ok, hkH, hkfix⟩ := ih
      have hskH : succ (iterSucc k σ_O) ∈ H := cH.limit _ hkH
      have hkM : iterSucc k σ_O ∈ vRank H := ord_mem_vRank oH hkH
      have hskM : succ (iterSucc k σ_O) ∈ vRank H := ord_mem_vRank oH hskH
      refine ⟨ok.succ, hskH, ?_⟩
      change app r₀ (succ (iterSucc k σ_O)) = succ (iterSucc k σ_O)
      rw [elem_fixes_succ_210 cH er₀ hkM hskM, hkfix]
  have ha : ∀ n : Nat, Elementary (vRank (iterSucc n σ_O))
      (graph (vRank (iterSucc n σ_O)) (app r₀)) := fun n =>
    (elementary_restrict_fixed_rank_210 cH er₀ (ha_step n).1 (ha_step n).2.1 (ha_step n).2.2).1
  -- (b) ∀ k : Nat, Elementary (vRank (iterSigmaOPlusOmega k σ_O))
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_210
  have hcl_sq_H : ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H :=
    oneExtendible_target_closed_plus_omega_sq_210 oκ oH ep cp
  have ⟨oSq, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_210 oσ
  have hSqH : sigmaOPlusOmegaSq σ_O ∈ H := hcl_sq_H σ_O hσH
  have hSqVH : sigmaOPlusOmegaSq σ_O ∈ vRank H := ord_mem_vRank oH hSqH
  have hp_seq := omegaRec_sigmaOPlusOmega_props_210 oσ
  let seq := omegaRec σ_O sigmaOPlusOmega
  have h0 : app seq ∅ = σ_O := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hseq_mem_sq : ∀ n, n ∈ omega V → app seq n ∈ sigmaOPlusOmegaSq σ_O := fun n hn =>
    (hSq_iff (app seq n)).mpr ⟨succ n, succ_mem_omega hn, (hp_seq n hn).2.2⟩
  have hseq_fix : ∀ n, n ∈ omega V → app r₀ (app seq n) = app seq n :=
    omega_induction (fun n => app r₀ (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hσ_fix)
      (fun n hn ih => by
        have hβ'H : sigmaOPlusOmega (app seq n) ∈ H := by
          rw [← hs n hn]; exact oH.mem_trans hSqH (hseq_mem_sq (succ n) (succ_mem_omega hn))
        rw [hs n hn]
        exact step_sigmaOPlusOmega_fixes_210 cH er₀ (hp_seq n hn).1 hβ'H ih)
  have hb_step : ∀ k : Nat,
      Ord (iterSigmaOPlusOmega k σ_O) ∧
      iterSigmaOPlusOmega k σ_O ∈ H ∧
      app r₀ (iterSigmaOPlusOmega k σ_O) = iterSigmaOPlusOmega k σ_O := by
    have hmatch : ∀ k : Nat, ∃ n, n ∈ omega V ∧ iterSigmaOPlusOmega k σ_O = app seq n := by
      intro k
      induction k with
      | zero => exact ⟨∅, empty_mem_omega, h0.symm⟩
      | succ j ih =>
        obtain ⟨n, hn, heq⟩ := ih
        refine ⟨succ n, succ_mem_omega hn, ?_⟩
        rw [hs n hn, ← heq]
        rfl
    intro k
    obtain ⟨n, hn, heq⟩ := hmatch k
    rw [heq]
    exact ⟨(hp_seq n hn).1, oH.mem_trans hSqH (hseq_mem_sq n hn), hseq_fix n hn⟩
  have hb : ∀ k : Nat, Elementary (vRank (iterSigmaOPlusOmega k σ_O))
      (graph (vRank (iterSigmaOPlusOmega k σ_O)) (app r₀)) := fun k =>
    (elementary_restrict_fixed_rank_210 cH er₀ (hb_step k).1 (hb_step k).2.1 (hb_step k).2.2).1
  -- (c) Elementary (vRank (sigmaOPlusOmegaSq σ_O))
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_210 cH er₀
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) (sigmaOPlusOmegaSq σ_O) :=
    isFun_graph (by definable) hseq_mem_sq
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hSqVH) _ (mem_funcs.mpr hg_fun)
  have hSq_fix : app r₀ (sigmaOPlusOmegaSq σ_O) = sigmaOPlusOmegaSq σ_O := by
    have hfwd_src : ∀ β, β ∈ sigmaOPlusOmegaSq σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧
          ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ β ∈ y := by
      intro β hβ
      obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
      exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hSqVH _ (hseq_mem_sq n hn),
        hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hβn⟩
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ β, β ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
      UP.ball isVM_tr210 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr210 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_210
      (p := fun M w' g' σ' => ∀ β, β ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
      dpFwd cH er₀ hwM hgM hSqVH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hsnM : app seq n ∈ vRank H := hTH _ hSqVH _ (hseq_mem_sq n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) (app seq)) →
          z = app r₀ (app seq n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr210 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_210
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hsnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
        rwa [elem_fixes_mem_omega_210 cH er₀ n hn] at h
      have hyeq : y = app seq n := (huniq y hyM hony).trans (hseq_fix n hn)
      exact (hSq_iff β).mpr ⟨n, hn, hyeq ▸ hβy⟩
    · obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
      have hsnM : app seq n ∈ vRank H := hTH _ hSqVH _ (hseq_mem_sq n hn)
      have hsub : app seq n ⊆ sigmaOPlusOmegaSq σ_O := fun γ hγ => (hSq_iff γ).mpr ⟨n, hn, hγ⟩
      have hsub_r : app r₀ (app seq n) ⊆ app r₀ (sigmaOPlusOmegaSq σ_O) :=
        (up_emb2_210 (UP.isSubM UT.last.old .last) cH er₀ hsnM hSqVH).mp
          ((isSubM_iff hTH hsnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hsnM)).mp
      rw [hseq_fix n hn] at hsub_r
      exact hsub_r β hβn
  have hc : Elementary (vRank (sigmaOPlusOmegaSq σ_O))
      (graph (vRank (sigmaOPlusOmegaSq σ_O)) (app r₀)) :=
    (elementary_restrict_fixed_rank_210 cH er₀ oSq hSqH hSq_fix).1
  -- (d) Disjoint clubs C_even, C_odd in σ_O
  have dρ : T₁ ρ := by unfold ρ; definable
  have hmono : ∀ a, a ∈ omega V → ∀ b, b ∈ a → ρ b ∈ ρ a := by
    refine omega_induction (fun a => ∀ b, b ∈ a → ρ b ∈ ρ a) (by definable)
      (fun b hb => (not_mem_empty b hb).elim) ?_
    intro j hj ih b hb
    rcases mem_succ.mp hb with hbj | rfl
    · exact (hρ_ord (succ j) (succ_mem_omega hj)).mem_trans (hasc j hj) (ih b hbj)
    · exact hasc b hj
  have hnolim : ∀ δ, δ ∈ σ_O → IsLimitOrd δ →
      ¬ (∀ α, α ∈ δ → ∃ n, n ∈ omega V ∧ α ∈ ρ n ∧ ρ n ∈ δ) := by
    intro δ hδ hlim hcof
    obtain ⟨m, hm, hδm⟩ := (hσ_iff δ).mp hδ
    have hm_sub : ∀ n, n ∈ omega V → ρ n ∈ δ → n ∈ m := by
      intro n hn hρnδ
      rcases (ord_omega.mem hm).trichotomy (ord_omega.mem hn) with hlt | heq | hgt
      · exfalso
        have h1 : ρ m ∈ ρ n := hmono n hn m hlt
        exact mem_not_self δ (hlim.1.mem_trans hρnδ ((hρ_ord n hn).mem_trans h1 hδm))
      · rw [heq] at hδm; exact (mem_not_self δ (hlim.1.mem_trans hρnδ hδm)).elim
      · exact hgt
    have hmax : ∃ n, n ∈ omega V ∧ ρ n ∈ δ ∧ ∀ j, j ∈ omega V → ρ j ∈ δ → j ⊆ n := by
      have hbd : ∀ k, k ∈ omega V →
          (∀ j, j ∈ k → ρ j ∉ δ) ∨
          ∃ n, n ∈ k ∧ ρ n ∈ δ ∧ ∀ j, j ∈ k → ρ j ∈ δ → j ⊆ n := by
        refine omega_induction
          (fun k => (∀ j, j ∈ k → ρ j ∉ δ) ∨
            ∃ n, n ∈ k ∧ ρ n ∈ δ ∧ ∀ j, j ∈ k → ρ j ∈ δ → j ⊆ n)
          (by definable) (Or.inl fun j hj => (not_mem_empty j hj).elim) ?_
        intro k hk ih
        by_cases hρk : ρ k ∈ δ
        · right
          refine ⟨k, self_mem_succ k, hρk, fun j hj _ => ?_⟩
          rcases mem_succ.mp hj with hjk | rfl
          · exact (ord_omega.mem hk).1 j hjk
          · exact fun _ hx => hx
        · rcases ih with hnone | ⟨n, hnk, hρn, hle⟩
          · left
            intro j hj
            rcases mem_succ.mp hj with hjk | rfl
            · exact hnone j hjk
            · exact hρk
          · right
            refine ⟨n, mem_succ.mpr (Or.inl hnk), hρn, fun j hj hρj => ?_⟩
            rcases mem_succ.mp hj with hjk | rfl
            · exact hle j hjk hρj
            · exact (hρk hρj).elim
      rcases hbd m hm with hnone | ⟨n, hnm, hρn, hle⟩
      · obtain ⟨n, hn, _, hρnδ⟩ := hcof ∅ hlim.2.1
        exact (hnone n (hm_sub n hn hρnδ) hρnδ).elim
      · exact ⟨n, ord_omega.mem_trans hm hnm, hρn, fun j hj hρj => hle j (hm_sub j hj hρj) hρj⟩
    obtain ⟨n₀, hn₀, hρn₀δ, hmax_n₀⟩ := hmax
    have hsn₀ : succ (ρ n₀) ∈ δ := hlim.2.2 (ρ n₀) hρn₀δ
    obtain ⟨j, hj, hltj, hρjδ⟩ := hcof (succ (ρ n₀)) hsn₀
    have hρn₀_lt_j : ρ n₀ ∈ ρ j :=
      (hρ_ord j hj).1 (succ (ρ n₀)) hltj (ρ n₀) (self_mem_succ (ρ n₀))
    have hjn₀ : j ⊆ n₀ := hmax_n₀ j hj hρjδ
    have hj_in_sn₀ : j ∈ succ n₀ := by
      rcases (ord_omega.mem hj).trichotomy (ord_omega.mem hn₀) with h | h | h
      · exact mem_succ.mpr (Or.inl h)
      · exact mem_succ.mpr (Or.inr h)
      · exact (mem_not_self _ (hjn₀ _ h)).elim
    rcases mem_succ.mp hj_in_sn₀ with hlt | rfl
    · exact mem_not_self _ ((hρ_ord n₀ hn₀).mem_trans (hmono n₀ hn₀ j hlt) hρn₀_lt_j)
    · exact mem_not_self _ hρn₀_lt_j
  have hClubEven : IsClubIn σ_O C_even := by
    refine ⟨fun x hx => ((mem_sep (by definable)).mp hx).1, ?_, ?_⟩
    · intro α hα
      obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      rcases parityFn_vals_210 n hn with hp0 | hp1
      · refine ⟨ρ n, (mem_sep (by definable)).mpr ⟨hρ_mem_σ n hn, n, hn, hp0, rfl⟩, hαn⟩
      · have hsn : succ n ∈ omega V := succ_mem_omega hn
        have hps : app parityFn (succ n) = ∅ := by rw [parityFn_succ_210 hn, hp1, parityFlip_succ_zero_210]
        exact ⟨ρ (succ n), (mem_sep (by definable)).mpr ⟨hρ_mem_σ _ hsn, succ n, hsn, hps, rfl⟩,
          (hρ_ord (succ n) hsn).1 (ρ n) (hasc n hn) α hαn⟩
    · intro δ hδ hlim hcof
      exfalso
      exact hnolim δ hδ hlim fun α hα => by
        obtain ⟨β, hβC, hαβ, hβδ⟩ := hcof α hα
        obtain ⟨_, n, hn, _, rfl⟩ := (mem_sep (by definable)).mp hβC
        exact ⟨n, hn, hαβ, hβδ⟩
  have hClubOdd : IsClubIn σ_O C_odd := by
    refine ⟨fun x hx => ((mem_sep (by definable)).mp hx).1, ?_, ?_⟩
    · intro α hα
      obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      rcases parityFn_vals_210 n hn with hp0 | hp1
      · have hsn : succ n ∈ omega V := succ_mem_omega hn
        have hps : app parityFn (succ n) = succ ∅ := by rw [parityFn_succ_210 hn, hp0, parityFlip_zero_210]
        exact ⟨ρ (succ n), (mem_sep (by definable)).mpr ⟨hρ_mem_σ _ hsn, succ n, hsn, hps, rfl⟩,
          (hρ_ord (succ n) hsn).1 (ρ n) (hasc n hn) α hαn⟩
      · refine ⟨ρ n, (mem_sep (by definable)).mpr ⟨hρ_mem_σ n hn, n, hn, hp1, rfl⟩, hαn⟩
    · intro δ hδ hlim hcof
      exfalso
      exact hnolim δ hδ hlim fun α hα => by
        obtain ⟨β, hβC, hαβ, hβδ⟩ := hcof α hα
        obtain ⟨_, n, hn, _, rfl⟩ := (mem_sep (by definable)).mp hβC
        exact ⟨n, hn, hαβ, hβδ⟩
  have hdisj : ∀ x, x ∈ C_even → x ∈ C_odd → False := by
    intro x hxe hxo
    obtain ⟨_, n, hn, hpn, rfl⟩ := (mem_sep (by definable)).mp hxe
    obtain ⟨_, m, hm, hpm, heq⟩ := (mem_sep (by definable)).mp hxo
    have hnm : n = m := by
      rcases (ord_omega.mem hn).trichotomy (ord_omega.mem hm) with h | h | h
      · exact (mem_not_self (ρ n) (heq ▸ hmono m hm n h)).elim
      · exact h
      · exact (mem_not_self (ρ m) (heq.symm ▸ hmono n hn m h)).elim
    rw [hnm, hpm] at hpn
    exact not_mem_empty ∅ (hpn ▸ self_mem_succ ∅)
  -- (e) r₀-fixed subset supremum dichotomy & interval-hitting corollary
  have he1 : ∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A → un A ∈ ρ ∅ ∨ un A = σ_O :=
    fun A hAM hAsub hAfix =>
      r0_subset_sup_dichotomy_210 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hAM hAsub hAfix
  have he2 : ∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A →
      (∃ α₀, α₀ ∈ A ∧ ρ ∅ ⊆ α₀) → (∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ A) ∧ un A = σ_O :=
    fun A hAM hAsub hAfix ⟨α₀, hα₀A, hρ0_le_α₀⟩ =>
      r0_subset_hitting_interval_210 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hAM hAsub hAfix hα₀A hρ0_le_α₀
  exact ⟨ha, hb, hc, ⟨hClubEven, hClubOdd, hdisj⟩, he1, he2⟩

end OneExtendibleTRCentennialMasterSynthesisCliff

/-! ## Section 8: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_pair_coloring_hom_anchor_dichotomy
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
        ∀ P k, P ∈ vRank H → IsFun P (cart σ_O σ_O) (omega V) → app r₀ P = P →
          k ∈ omega V →
          let Hm := sep σ_O (fun α => ∀ β, β ∈ σ_O → α ∈ β → app P (op α β) = k)
          (Hm ∈ vRank H ∧ Hm ⊆ σ_O ∧ app r₀ Hm = Hm ∧ (un Hm ∈ ρ ∅ ∨ un Hm = σ_O)) ∧
          ((∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ ∀ β, β ∈ σ_O → α₀ ∈ β → app P (op α₀ β) = k) →
            (∃ β₀, β₀ ∈ ρ ∅ ∧ ∀ β, β ∈ σ_O → β₀ ∈ β → app P (op β₀ β) = k) ∧ un Hm = σ_O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_pair_coloring_hom_anchor_dichotomy oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_pair_coloring_hom_anchor_only_in_interval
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
        ∀ P k, P ∈ vRank H → IsFun P (cart σ_O σ_O) (omega V) → app r₀ P = P →
          k ∈ omega V →
          (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ ∀ β, β ∈ σ_O → α₀ ∈ β → app P (op α₀ β) = k) →
          (∀ β₀, β₀ ∈ ρ ∅ → ¬ (∀ β, β ∈ σ_O → β₀ ∈ β → app P (op β₀ β) = k)) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_pair_coloring_hom_anchor_only_in_interval
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_VsigmaO_substructure_ord_trace_dichotomy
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
        ∀ X, X ∈ vRank H → X ⊆ vRank σ_O → app r₀ X = X →
          let OT := sep σ_O (fun α => α ∈ X)
          OT ∈ vRank H ∧ OT ⊆ σ_O ∧ app r₀ OT = OT ∧ (un OT ∈ ρ ∅ ∨ un OT = σ_O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_VsigmaO_substructure_ord_trace_dichotomy
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_VsigmaO_substructure_ord_sup_in_interval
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
        ∀ X, X ∈ vRank H → X ⊆ vRank σ_O → app r₀ X = X →
          let s := un (sep σ_O (fun α => α ∈ X))
          ρ ∅ ⊆ s → s ∈ σ_O → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_VsigmaO_substructure_ord_sup_in_interval
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_centennial_wave100_grand_synthesis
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
        let C_even := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = ∅ ∧ x = ρ n)
        let C_odd := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = succ ∅ ∧ x = ρ n)
        (∀ n : Nat, Elementary (vRank (iterSucc n σ_O))
          (graph (vRank (iterSucc n σ_O)) (app r₀))) ∧
        (∀ k : Nat, Elementary (vRank (iterSigmaOPlusOmega k σ_O))
          (graph (vRank (iterSigmaOPlusOmega k σ_O)) (app r₀))) ∧
        Elementary (vRank (sigmaOPlusOmegaSq σ_O))
          (graph (vRank (sigmaOPlusOmegaSq σ_O)) (app r₀)) ∧
        (IsClubIn σ_O C_even ∧ IsClubIn σ_O C_odd ∧ (∀ x, x ∈ C_even → x ∈ C_odd → False)) ∧
        (∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A → un A ∈ ρ ∅ ∨ un A = σ_O) ∧
        (∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A →
          (∃ α₀, α₀ ∈ A ∧ ρ ∅ ⊆ α₀) → (∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ A) ∧ un A = σ_O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_centennial_wave100_grand_synthesis oκ oH ep cp hq cqc hcκ

end
end Bk
