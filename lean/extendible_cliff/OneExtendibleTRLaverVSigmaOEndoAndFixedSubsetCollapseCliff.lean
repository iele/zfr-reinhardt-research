import OneExtendibleTRLaverRankAnnulusDesertAndCofinalityCliff

/-!
# Pure-`ZF` Wave 116: `V_{σ_O}` Fixed Rank-Bounded Subset Collapse,
# Bounded `r₀`-Fixed Endomorphism Collapse on `σ_O`, and `r₀`-Fixed `ω`-Sequence Trap Cliff!
(`Wave 116 Gen-226`, `Track LIV` — 67th `extendible_cliff/` Module)

67th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRLaverVSigmaOEndoAndFixedSubsetCollapseCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.
Since `app r₀ (ρ n) = ρ (succ n)` for all `n ∈ omega V`, `app dSeq n = ρ n`
for all `n ∈ omega V`, so `σ_O = ⋃ Im(dSeq)` and `app r₀ σ_O = σ_O`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_rank_bounded_subset_of_vSigmaO_contained_in_vDeltaStar`**:
   For ANY `r₀`-fixed set `X ∈ vRank H` (`app r₀ X = X`) bounded in rank below `σ_O`
   (`∃ n ∈ omega V, ∀ x, x ∈ X → x ∈ vRank (app dSeq n)`), proves
   `∀ x, x ∈ X → x ∈ vRank (app dSeq ∅)`.
2. **`no_1extendible_intI3_with_r0_fixed_rank_bounded_subset_of_vSigmaO_meeting_annulus`** (`⊢ False`):
   Refutes ANY `r₀`-fixed set `X ∈ vRank H` bounded inside `vRank (app dSeq n)`
   (for some `n ∈ omega V`) that contains ANY element `x ∈ X` with `x ∉ vRank (app dSeq ∅)`.
3. **`oneExtendible_intI3_r0_fixed_bounded_fn_on_sigmaO_collapses_below_deltaStar`**:
   For ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`) whose
   values on `σ_O` are bounded below `σ_O`
   (`∃ n ∈ omega V, ∀ α, α ∈ σ_O → app f α ∈ app dSeq n`), proves
   `∀ α, α ∈ σ_O → app f α ∈ app dSeq ∅`.
4. **`no_1extendible_intI3_with_r0_fixed_bounded_fn_on_sigmaO_hitting_deltaStar_tail`** (`⊢ False`):
   Refutes ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`)
   bounded below `σ_O` that takes ANY value `≥ δ*` (`app dSeq ∅ = app f α ∨ app dSeq ∅ ∈ app f α`)
   at some `α ∈ σ_O`.
5. **`oneExtendible_intI3_r0_fixed_omega_seq_in_vSigmaO_trapped_in_vDeltaStar`**:
   For ANY `r₀`-fixed `ω`-sequence `s ∈ vRank H` (`IsFun s (omega V) (vRank σ_O)`, `app r₀ s = s`),
   proves `∀ n, n ∈ omega V → app s n ∈ vRank (app dSeq ∅)`.
6. **`no_1extendible_intI3_with_r0_fixed_omega_seq_cofinal_in_sigmaO`** (`⊢ False`):
   Refutes ANY `r₀`-fixed `ω`-sequence `s ∈ vRank H` (`IsFun s (omega V) σ_O`, `app r₀ s = s`)
   that hits ANY ordinal `≥ δ*` (`∃ n ∈ omega V, app dSeq ∅ = app s n ∨ app dSeq ∅ ∈ app s n`).
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRLaverVSigmaOEndoAndFixedSubsetCollapseCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementary-Embedding Helpers over `vRank H` -/

private theorem isVM_tr226 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_226 {p : V → V → Prop}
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

private theorem up_emb2_226 {p : V → V → V → Prop}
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

private theorem up_emb3_226 {p : V → V → V → V → Prop}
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

private theorem elem_fixes_empty_226 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_226 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_226 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_226 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_226 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_226 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_226 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_226 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_226 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_226 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_226 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr226 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_226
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

private theorem elem_app_eq_226 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_226 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem isVM_tr226 UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_226 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem isVM_tr226 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_226 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_226 (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

/-! ## Section 2: `σ_O` Properties and Master Wave 116 Setup -/

private theorem sigmaO_props_226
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
    (∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n)) ∧
    (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ ρ n) := by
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
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn => hmemKS _ (hmem_all n hn)
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := hmem_all n hn
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_226 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
        have h0f : app r₀ ∅ = ∅ := elem_fixes_empty_226 cH er₀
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
  have hgρ_fun : IsFun (graph (omega V) ρ) (omega V) σ_O := isFun_graph dρ hρ_mem_σ
  have hgρM : graph (omega V) ρ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσVH) _ (mem_funcs.mpr hgρ_fun)
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_226 cH er₀
  have hσ_fix : app r₀ σ_O = σ_O := by
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ β, β ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
      UP.ball isVM_tr226 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr226 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd_src : ∀ β, β ∈ σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) ρ ∧ β ∈ y := by
      intro β hβ
      obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      exact ⟨n, hTH _ hwM _ hn, hn, ρ n, hTH _ hσVH _ (hρ_mem_σ n hn),
        hgρ_fun.op_mem.mpr ⟨hn, (app_graph dρ hn).symm⟩, hβn⟩
    have hfwd := (up_emb3_226
      (p := fun M w' g' σ' => ∀ β, β ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
      dpFwd cH er₀ hwM hgρM hσVH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) ρ) → z = app r₀ (ρ n) := by
        have h := (up_emb3_226
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          (UP.all (UP.imp (UP.opMem isVM_tr226 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))) cH er₀ hgρM hnM hρnM).mp
          (fun z _ hz => (hgρ_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_226 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff β).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hβy⟩
    · obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun γ hγ => (hσ_iff γ).mpr ⟨n, hn, hγ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_226 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      have hβ_lt : β ∈ ρ (succ n) :=
        (hρ_ord (succ n) (succ_mem_omega hn)).1 _ (hasc n hn) _ hβn
      exact hsub_r β hβ_lt
  exact ⟨oσ, hσH, ⟨oσ, h0_mem_σ, hsucc_mem_σ⟩, hσ_fix, hρ_mem_σ, hρ_shift, fun α hα => (hσ_iff α).mp hα⟩

/-- Master Wave 116 setup: witnesses `δstar := ρ ∅` so that `dSeq n = ρ n` for all
`n ∈ omega V`, `app r₀ σ_O = σ_O`, and `σ_O = ⋃ Im(dSeq)`. -/
private theorem oneExtendible_w116_setup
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
      let dSeq := iterOrdSeq r₀ δstar
      ClosedRank H ∧
      Elementary (vRank H) r₀ ∧
      Ord σ_O ∧ σ_O ∈ H ∧ IsLimitOrd σ_O ∧ app r₀ σ_O = σ_O ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ σ_O) ∧
      (∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n)) ∧
      (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n) := by
  obtain ⟨_, _, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let δstar : V := ρ ∅
  let dSeq : V := iterOrdSeq r₀ δstar
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have dr₀ : T₁ (app r₀) := by definable
  obtain ⟨oσ, hσH, hlimσ, hσfix, hρ_mem_σ, hρ_shift, hρ_cov⟩ :=
    sigmaO_props_226 oκ oH ep cp er₀ hfixκ hstep (fun n hn => (hmem_all n hn).1) hasc
  have hd0 : app dSeq ∅ = δstar := by unfold dSeq iterOrdSeq; exact omegaRec_zero dr₀
  have hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n) := fun n hn => by
    unfold dSeq iterOrdSeq; exact omegaRec_succ dr₀ hn
  have hd_eq_ρ : ∀ n, n ∈ omega V → app dSeq n = ρ n :=
    omega_induction (fun n => app dSeq n = ρ n) (by unfold dSeq ρ iterOrdSeq; definable)
      hd0
      (fun n hn ih => by rw [hds n hn, ih, hρ_shift n hn])
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hlimσ, hσfix,
    fun n hn => by rw [hd_eq_ρ n hn]; exact hρ_mem_σ n hn,
    hds,
    fun α hα => by
      obtain ⟨n, hn, hαn⟩ := hρ_cov α hα
      exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩⟩

/-! ## Section 3: Generic Pure-`ZF` Descent Lemmas (`Wave 116 Gen-226`) -/

private theorem r0_fixed_ord_descends_226 {H r σ_O dSeq α : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσH : σ_O ∈ H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hαM : α ∈ vRank H) (hαfix : app r α = α) :
    ∀ n, n ∈ omega V → α ∈ app dSeq n → α ∈ app dSeq ∅ := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => α ∈ app dSeq n → α ∈ app dSeq ∅) (by definable) id ?_
  intro k hk ih hmem
  rw [hds k hk] at hmem
  have hdkM : app dSeq k ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ k hk))
  have hback : α ∈ app dSeq k :=
    (up_emb2_226 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hαM hdkM).mpr
      (by rwa [hαfix])
  exact ih hback

private theorem r0_fixed_set_vRank_descends_226 {H r σ_O dSeq x : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hxM : x ∈ vRank H) (hxfix : app r x = x) :
    ∀ n, n ∈ omega V → x ∈ vRank (app dSeq n) → x ∈ vRank (app dSeq ∅) := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => x ∈ vRank (app dSeq n) → x ∈ vRank (app dSeq ∅))
    (by definable) id ?_
  intro k hk ih hmem
  have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
  have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
  have o_dk : Ord (app dSeq k) := oσ.mem (hd_in_σ k hk)
  have o_rdk : Ord (app r (app dSeq k)) := by
    rw [← hds k hk]; exact oσ.mem (hd_in_σ (succ k) (succ_mem_omega hk))
  have hrV : app r (vRank (app dSeq k)) = vRank (app r (app dSeq k)) :=
    elem_preserves_vRank_226 cH er o_dk hdkH o_rdk
  rw [hds k hk, ← hrV] at hmem
  have hback : x ∈ vRank (app dSeq k) :=
    (up_emb2_226 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hxM hVdkM).mpr
      (by rwa [hxfix])
  exact ih hback

private theorem r0_fixed_rank_bounded_subset_descends_226 {H r σ_O dSeq X : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hXM : X ∈ vRank H) (hXfix : app r X = X) :
    ∀ n, n ∈ omega V →
      (∀ x, x ∈ X → x ∈ vRank (app dSeq n)) →
      (∀ x, x ∈ X → x ∈ vRank (app dSeq ∅)) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine omega_induction
    (fun n => (∀ x, x ∈ X → x ∈ vRank (app dSeq n)) → (∀ x, x ∈ X → x ∈ vRank (app dSeq ∅)))
    (by definable) id ?_
  intro k hk ih hsub
  have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
  have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
  have o_dk : Ord (app dSeq k) := oσ.mem (hd_in_σ k hk)
  have o_rdk : Ord (app r (app dSeq k)) := by
    rw [← hds k hk]; exact oσ.mem (hd_in_σ (succ k) (succ_mem_omega hk))
  have hrV : app r (vRank (app dSeq k)) = vRank (app r (app dSeq k)) :=
    elem_preserves_vRank_226 cH er o_dk hdkH o_rdk
  have hsub_r : app r X ⊆ app r (vRank (app dSeq k)) := by
    rw [hXfix, hrV, ← hds k hk]; exact hsub
  have hsub_k : X ⊆ vRank (app dSeq k) :=
    (isSubM_iff hTH hXM).mp <|
      (up_emb2_226 (UP.isSubM UT.last.old .last) cH er hXM hVdkM).mpr
        ((isSubM_iff hTH (er.1.app hXM)).mpr hsub_r)
  exact ih hsub_k

private theorem r0_fixed_bounded_fn_descends_226 {H r σ_O dSeq f : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσH : σ_O ∈ H) (hσfix : app r σ_O = σ_O)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hfM : f ∈ vRank H) (hffun : IsFun f σ_O σ_O) (hffix : app r f = f) :
    ∀ n, n ∈ omega V →
      (∀ α, α ∈ σ_O → app f α ∈ app dSeq n) →
      (∀ α, α ∈ σ_O → app f α ∈ app dSeq ∅) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ α, α ∈ i.1.1.2 → ∀ y, y ∈ M → op α y ∈ i.1.2 → y ∈ i.2) :=
    UP.ball isVM_tr226 UT.last.old.old
      (UP.all (UP.imp
        (UP.opMem isVM_tr226 UT.last.old .last UT.last.old.old.old)
        (UP.mem .last UT.last.old.old)))
  refine omega_induction
    (fun n => (∀ α, α ∈ σ_O → app f α ∈ app dSeq n) → (∀ α, α ∈ σ_O → app f α ∈ app dSeq ∅))
    (by definable) id ?_
  intro k hk ih hbdd
  have hdkM : app dSeq k ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ k hk))
  have hdst : ∀ α, α ∈ app r σ_O → ∀ y, y ∈ vRank H → op α y ∈ app r f → y ∈ app r (app dSeq k) := by
    rw [hσfix, hffix, ← hds k hk]
    intro α hα y _ hop
    have hyeq : y = app f α := (hffun.op_mem.mp hop).2
    rw [hyeq]
    exact hbdd α hα
  have hsrc : ∀ α, α ∈ σ_O → ∀ y, y ∈ vRank H → op α y ∈ f → y ∈ app dSeq k :=
    (up_emb3_226
      (p := fun M σ' f' d' => ∀ α, α ∈ σ' → ∀ y, y ∈ M → op α y ∈ f' → y ∈ d')
      dp cH er hσM hfM hdkM).mpr hdst
  refine ih fun α hα => ?_
  have hop : op α (app f α) ∈ f := hffun.op_mem.mpr ⟨hα, rfl⟩
  have hyM : app f α ∈ vRank H := hTH _ hσM _ (hffun.2 α hα)
  exact hsrc α hα (app f α) hyM hop

/-! ## Section 4: Public Theorems 1–6 (`Wave 116 Gen-226`) -/

/-- **Theorem 1 (`Wave 116 Gen-226`)**:
For ANY `r₀`-fixed set `X ∈ vRank H` (`app r₀ X = X`) bounded in rank below `σ_O`
(`∃ n ∈ omega V, ∀ x, x ∈ X → x ∈ vRank (app dSeq n)`), proves
`∀ x, x ∈ X → x ∈ vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_rank_bounded_subset_of_vSigmaO_contained_in_vDeltaStar
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ X, X ∈ vRank H → app r₀ X = X →
        (∃ n, n ∈ omega V ∧ ∀ x, x ∈ X → x ∈ vRank (app dSeq n)) →
        ∀ x, x ∈ X → x ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, _, hd_in_σ, hds, _⟩ :=
    oneExtendible_w116_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun X hXM hXfix ⟨n, hn, hbdd⟩ => ?_⟩
  exact r0_fixed_rank_bounded_subset_descends_226 cH er₀ oσ hσH hd_in_σ hds hXM hXfix n hn hbdd

/-- **Theorem 2 (`Wave 116 Gen-226`, `⊢ False`)**:
Refutes ANY `r₀`-fixed set `X ∈ vRank H` bounded inside `vRank (app dSeq n)`
(for some `n ∈ omega V`) that contains ANY element `x ∈ X` with `x ∉ vRank (app dSeq ∅)`. -/
theorem no_1extendible_intI3_with_r0_fixed_rank_bounded_subset_of_vSigmaO_meeting_annulus
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ X, X ∈ vRank H → app r₀ X = X →
        (∃ n, n ∈ omega V ∧ ∀ x, x ∈ X → x ∈ vRank (app dSeq n)) →
        (∃ x, x ∈ X ∧ x ∉ vRank (app dSeq ∅)) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hmain⟩ :=
    oneExtendible_intI3_r0_fixed_rank_bounded_subset_of_vSigmaO_contained_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X hXM hXfix hbdd ⟨x, hxX, hnot⟩ => hnot (hmain X hXM hXfix hbdd x hxX)⟩

/-- **Theorem 3 (`Wave 116 Gen-226`)**:
For ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`) whose
values on `σ_O` are bounded below `σ_O`
(`∃ n ∈ omega V, ∀ α, α ∈ σ_O → app f α ∈ app dSeq n`), proves
`∀ α, α ∈ σ_O → app f α ∈ app dSeq ∅`. -/
theorem oneExtendible_intI3_r0_fixed_bounded_fn_on_sigmaO_collapses_below_deltaStar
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
      let dSeq := iterOrdSeq r₀ δstar
      ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
        (∃ n, n ∈ omega V ∧ ∀ α, α ∈ σ_O → app f α ∈ app dSeq n) →
        ∀ α, α ∈ σ_O → app f α ∈ app dSeq ∅ := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσH, _, hσfix, hd_in_σ, hds, _⟩ :=
    oneExtendible_w116_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hffun hffix ⟨n, hn, hbdd⟩ => ?_⟩
  exact r0_fixed_bounded_fn_descends_226 cH er₀ hσH hσfix hd_in_σ hds hfM hffun hffix n hn hbdd

/-- **Theorem 4 (`Wave 116 Gen-226`, `⊢ False`)**:
Refutes ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`)
bounded below `σ_O` that takes ANY value `≥ δ*` (`app dSeq ∅ = app f α ∨ app dSeq ∅ ∈ app f α`)
at some `α ∈ σ_O`. -/
theorem no_1extendible_intI3_with_r0_fixed_bounded_fn_on_sigmaO_hitting_deltaStar_tail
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
      let dSeq := iterOrdSeq r₀ δstar
      ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
        (∃ n, n ∈ omega V ∧ ∀ α, α ∈ σ_O → app f α ∈ app dSeq n) →
        (∃ α, α ∈ σ_O ∧ (app dSeq ∅ = app f α ∨ app dSeq ∅ ∈ app f α)) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hσfix, hd_in_σ, hds, _⟩ :=
    oneExtendible_w116_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hffun hffix ⟨n, hn, hbdd⟩ ⟨α, hα, hge⟩ => ?_⟩
  have hlt : app f α ∈ app (iterOrdSeq (app p t₀) δstar) ∅ :=
    r0_fixed_bounded_fn_descends_226 cH er₀ hσH hσfix hd_in_σ hds hfM hffun hffix n hn hbdd α hα
  rcases hge with heq | hgt
  · rw [← heq] at hlt
    exact mem_not_self _ hlt
  · have oδ : Ord (app (iterOrdSeq (app p t₀) δstar) ∅) :=
      oσ.mem (hd_in_σ ∅ empty_mem_omega)
    exact mem_not_self _ (oδ.mem_trans hlt hgt)

/-- **Theorem 5 (`Wave 116 Gen-226`)**:
For ANY `r₀`-fixed `ω`-sequence `s ∈ vRank H` (`IsFun s (omega V) (vRank σ_O)`, `app r₀ s = s`),
proves `∀ n, n ∈ omega V → app s n ∈ vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_omega_seq_in_vSigmaO_trapped_in_vDeltaStar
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
      let dSeq := iterOrdSeq r₀ δstar
      ∀ s, s ∈ vRank H → IsFun s (omega V) (vRank σ_O) → app r₀ s = s →
        ∀ n, n ∈ omega V → app s n ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hlimσ, _, hd_in_σ, hds, hcov⟩ :=
    oneExtendible_w116_setup oκ oH ep cp hq cqc hcκ
  let σ_O := un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun s hsM hsfun hsfix n hn => ?_⟩
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnV : app s n ∈ vRank σ_O := hsfun.2 n hn
  have hsnM : app s n ∈ vRank H := hTH _ hVσM _ hsnV
  have hsnfix : app (app p t₀) (app s n) = app s n := by
    have h := elem_app_eq_226 cH er₀ hsM hnM hsnM
      (hsfun.op_mem.mpr ⟨hn, rfl⟩)
      (fun z _ hz => (hsfun.op_mem.mp hz).2)
    rw [hsfix, elem_fixes_mem_omega_226 cH er₀ n hn] at h
    exact h.symm
  have hstage : ∃ α, α ∈ σ_O ∧ app s n ∈ vRank α := by
    rw [vRank_eq oσ] at hsnV
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hsnV
    obtain ⟨α, hα, rfl⟩ := (mem_repl (by definable)).mp hy
    exact ⟨succ α, hlimσ.2.2 α hα, by rwa [vRank_succ (oσ.mem hα)]⟩
  obtain ⟨α, hασ, hsnα⟩ := hstage
  obtain ⟨k, hk, hαk⟩ := hcov α hασ
  have hsnk : app s n ∈ vRank (app (iterOrdSeq (app p t₀) δstar) k) :=
    vRank_mono_mem (oσ.mem (hd_in_σ k hk)) hαk (app s n) hsnα
  exact r0_fixed_set_vRank_descends_226 cH er₀ oσ hσH hd_in_σ hds hsnM hsnfix k hk hsnk

/-- **Theorem 6 (`Wave 116 Gen-226`, `⊢ False`)**:
Refutes ANY `r₀`-fixed `ω`-sequence `s ∈ vRank H` (`IsFun s (omega V) σ_O`, `app r₀ s = s`)
that hits ANY ordinal `≥ δ*` (`∃ n ∈ omega V, app dSeq ∅ = app s n ∨ app dSeq ∅ ∈ app s n`). -/
theorem no_1extendible_intI3_with_r0_fixed_omega_seq_cofinal_in_sigmaO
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
      let dSeq := iterOrdSeq r₀ δstar
      ∀ s, s ∈ vRank H → IsFun s (omega V) σ_O → app r₀ s = s →
        (∃ n, n ∈ omega V ∧ (app dSeq ∅ = app s n ∨ app dSeq ∅ ∈ app s n)) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, _, hd_in_σ, hds, hcov⟩ :=
    oneExtendible_w116_setup oκ oH ep cp hq cqc hcκ
  let σ_O := un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun s hsM hsfun hsfix ⟨n, hn, hge⟩ => ?_⟩
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnσ : app s n ∈ σ_O := hsfun.2 n hn
  have hsnM : app s n ∈ vRank H := hTH _ hσM _ hsnσ
  have hsnfix : app (app p t₀) (app s n) = app s n := by
    have h := elem_app_eq_226 cH er₀ hsM hnM hsnM
      (hsfun.op_mem.mpr ⟨hn, rfl⟩)
      (fun z _ hz => (hsfun.op_mem.mp hz).2)
    rw [hsfix, elem_fixes_mem_omega_226 cH er₀ n hn] at h
    exact h.symm
  obtain ⟨k, hk, hsnk⟩ := hcov (app s n) hsnσ
  have hlt : app s n ∈ app (iterOrdSeq (app p t₀) δstar) ∅ :=
    r0_fixed_ord_descends_226 cH er₀ hσH hd_in_σ hds hsnM hsnfix k hk hsnk
  rcases hge with heq | hgt
  · rw [← heq] at hlt
    exact mem_not_self _ hlt
  · have oδ : Ord (app (iterOrdSeq (app p t₀) δstar) ∅) :=
      oσ.mem (hd_in_σ ∅ empty_mem_omega)
    exact mem_not_self _ (oδ.mem_trans hlt hgt)

end OneExtendibleTRLaverVSigmaOEndoAndFixedSubsetCollapseCliff

/-! ## Section 5: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_rank_bounded_subset_of_vSigmaO_contained_in_vDeltaStar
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
        let dSeq := iterOrdSeq r₀ δstar
        ∀ X, X ∈ vRank H → app r₀ X = X →
          (∃ n, n ∈ omega V ∧ ∀ x, x ∈ X → x ∈ vRank (app dSeq n)) →
          ∀ x, x ∈ X → x ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_rank_bounded_subset_of_vSigmaO_contained_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_rank_bounded_subset_of_vSigmaO_meeting_annulus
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
        let dSeq := iterOrdSeq r₀ δstar
        ∀ X, X ∈ vRank H → app r₀ X = X →
          (∃ n, n ∈ omega V ∧ ∀ x, x ∈ X → x ∈ vRank (app dSeq n)) →
          (∃ x, x ∈ X ∧ x ∉ vRank (app dSeq ∅)) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_rank_bounded_subset_of_vSigmaO_meeting_annulus
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_bounded_fn_on_sigmaO_collapses_below_deltaStar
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
        let dSeq := iterOrdSeq r₀ δstar
        ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
          (∃ n, n ∈ omega V ∧ ∀ α, α ∈ σ_O → app f α ∈ app dSeq n) →
          ∀ α, α ∈ σ_O → app f α ∈ app dSeq ∅ :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_bounded_fn_on_sigmaO_collapses_below_deltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_bounded_fn_on_sigmaO_hitting_deltaStar_tail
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
        let dSeq := iterOrdSeq r₀ δstar
        ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
          (∃ n, n ∈ omega V ∧ ∀ α, α ∈ σ_O → app f α ∈ app dSeq n) →
          (∃ α, α ∈ σ_O ∧ (app dSeq ∅ = app f α ∨ app dSeq ∅ ∈ app f α)) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_bounded_fn_on_sigmaO_hitting_deltaStar_tail
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_omega_seq_in_vSigmaO_trapped_in_vDeltaStar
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
        let dSeq := iterOrdSeq r₀ δstar
        ∀ s, s ∈ vRank H → IsFun s (omega V) (vRank σ_O) → app r₀ s = s →
          ∀ n, n ∈ omega V → app s n ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_omega_seq_in_vSigmaO_trapped_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_omega_seq_cofinal_in_sigmaO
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
        let dSeq := iterOrdSeq r₀ δstar
        ∀ s, s ∈ vRank H → IsFun s (omega V) σ_O → app r₀ s = s →
          (∃ n, n ∈ omega V ∧ (app dSeq ∅ = app s n ∨ app dSeq ∅ ∈ app s n)) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_omega_seq_cofinal_in_sigmaO
      oκ oH ep cp hq cqc hcκ

end
end Bk
