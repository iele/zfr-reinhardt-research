import OneExtendibleTRKetonenOrbitSupCliff

/-!
# Pure-`ZF` Single `1-ext(κ, H, p)` Witness `V_{σ_O + 2} ≺ V_{σ_O + 2}` & No-`r₀`-Fixed Well-Ordering / Ordinal-Surjection / Choice-Function on `V_{σ_O + 1}` Cliff
(`Wave 92 Gen-202`, `Track XXX`, `LW-614`)

43rd `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRVSigmaOPlusTwoAndNoFixedChoiceCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

Building directly on Wave 91 (`OneExtendibleTRKetonenOrbitSupCliff`):
From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`,
`ρ n := app (kRank κ κ) (app uSeq n)`, and `σ_O := un (repl (omega V) ρ)`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_forces_VsigmaO_plus_one_and_plus_two_elem`** (Theorem 1):
   - `succ σ_O ∈ H`, `succ (succ σ_O) ∈ H`,
   - `app r₀ (succ σ_O) = succ σ_O`, `app r₀ (succ (succ σ_O)) = succ (succ σ_O)`,
   - `app r₀ (vRank σ_O) = vRank σ_O`, `app r₀ (vRank (succ σ_O)) = vRank (succ σ_O)`,
     `app r₀ (vRank (succ (succ σ_O))) = vRank (succ (succ σ_O))`,
   - `Elementary (vRank σ_O) (graph (vRank σ_O) (app r₀))`,
   - `Elementary (vRank (succ σ_O)) (graph (vRank (succ σ_O)) (app r₀))`,
   - `Elementary (vRank (succ (succ σ_O))) (graph (vRank (succ (succ σ_O))) (app r₀))`,
   - agreement with `app r₀` on `vRank (succ (succ σ_O))`,
   - `app r₀ κ = κ`, `app r₀ σ_O = σ_O`, `ρ ∅ ∈ σ_O`, `app r₀ (ρ ∅) = ρ (succ ∅)`,
     and `ρ ∅ ∈ ρ (succ ∅)`.
2. **`no_1extendible_intI3_with_r0_fixed_wellordering_of_VsigmaO_plus_one`** (Theorem 2, `⊢ False`):
   - No `r₀`-fixed strict well-ordering `W ∈ vRank H` of `vRank (succ σ_O)`
     (asymmetric + trichotomous + every nonempty subset of `vRank (succ σ_O)`
     has a `W`-least element) can exist.
3. **`no_1extendible_intI3_with_r0_fixed_ord_surj_or_choice_on_VsigmaO_plus_one`** (Theorem 3, `⊢ False`):
   - (a) No `r₀`-fixed surjection `s ∈ vRank H` from any ordinal `α ∈ H` onto
     `vRank (succ σ_O)` can exist.
   - (b) No `r₀`-fixed choice function `C ∈ vRank H` on nonempty subsets of
     `vRank (succ σ_O)` (`IsFun C (pow (vRank (succ σ_O))) (vRank (succ σ_O))`) can exist.
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRVSigmaOPlusTwoAndNoFixedChoiceCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Compact Elementarity, Rank-Restriction & `CofSeq` Helpers -/

private theorem isVM_tr202 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_202 {p : V → V → Prop}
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

private theorem up_emb2_202 {p : V → V → V → Prop}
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

private theorem up_emb3_202 {p : V → V → V → V → Prop}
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

private theorem up_emb4_202 {p : V → V → V → V → V → Prop}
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
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem elem_op_mem_202 {H r x y f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hf : f ∈ vRank H) :
    op x y ∈ f ↔ op (app r x) (app r y) ∈ app r f :=
  up_emb3_202 (p := fun _ a b c => op a b ∈ c)
    (UP.opMem isVM_tr202 UT.last.old.old UT.last.old .last) cH er hx hy hf

private theorem elem_app_eq_202 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hop : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hop_r : op (app r x) (app r y) ∈ app r f :=
    (elem_op_mem_202 cH er hx hy hf).mp hop
  have huniq_r : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y := by
    have dp : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
      UP.all (UP.imp (UP.opMem isVM_tr202 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))
    exact (up_emb3_202 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      dp cH er hf hx hy).mp huniq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine desc_eq hop_r fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact huniq_r z hzM hz

private theorem elem_fixes_empty_202 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have oH : Ord H := cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem empty_mem_omega)
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_202 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_202 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_202 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_202 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_202 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_202 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_202 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_202 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_202 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_202 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr202 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_202
      (p := fun M w => ∀ x, x ∈ w →
        (∀ z, z ∈ M → z ∉ x) ∨
        ∃ y, y ∈ M ∧ y ∈ w ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y))
      dp cH er hwM).mp (fun x hx => by
        rcases omega_zero_or_succ hx with rfl | ⟨y, hy, rfl⟩
        · exact Or.inl fun z _ hz => not_mem_empty z hz
        · exact Or.inr ⟨y, hTH _ hwM y hy, hy, fun z _ => mem_succ⟩)
    intro x hx
    rcases hrw x hx with h0 | ⟨y, hyM, hy, hs⟩
    · exact Or.inl h0
    · refine Or.inr ⟨y, hy, ext fun z =>
        ⟨fun hz => (hs z (hTH _ (hTH _ (er.1.app hwM) x hx) z hz)).mp hz |> mem_succ.mpr,
        fun hz => ?_⟩⟩
      have hzM : z ∈ vRank H := by
        rcases mem_succ.mp hz with h' | rfl
        · exact hTH _ hyM z h'
        · exact hyM
      exact (hs z hzM).mpr (mem_succ.mp hz)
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

private theorem elem_fixes_domain_202 {H r f a b : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hfM : f ∈ vRank H) (haM : a ∈ vRank H)
    (hf : IsFun f a b) (hfixf : app r f = f) :
    app r a = a := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hdom : ∀ x, x ∈ a ↔ ∃ y, y ∈ vRank H ∧ op x y ∈ f := fun x =>
    ⟨fun hx => by
      have hop : op x (app f x) ∈ f := hf.op_mem.mpr ⟨hx, rfl⟩
      have hopM : op x (app f x) ∈ vRank H := hTH _ hfM _ hop
      have hupM : up x (app f x) ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
      have hyM : app f x ∈ vRank H := hTH _ hupM _ (mem_up.mpr (Or.inr rfl))
      exact ⟨app f x, hyM, hop⟩,
    fun ⟨y, _, hop⟩ => by
      obtain ⟨a', ha', heq⟩ := (IsFun.mem hf).mp hop
      exact (op_inj heq).1 ▸ ha'⟩
  have hdom_r : ∀ x, x ∈ vRank H → (x ∈ app r a ↔ ∃ y, y ∈ vRank H ∧ op x y ∈ f) := by
    have h := (up_emb2_202 (p := fun M a' f' =>
      ∀ x, x ∈ M → (x ∈ a' ↔ ∃ y, y ∈ M ∧ op x y ∈ f'))
      (UP.all (UP.iff (UP.mem .last UT.last.old.old)
        (UP.ex (UP.opMem isVM_tr202 UT.last.old .last UT.last.old.old))))
      cH er haM hfM).mp (fun x _ => hdom x)
    rw [hfixf] at h
    exact h
  exact ext fun x =>
    ⟨fun hx => (hdom x).mpr ((hdom_r x (hTH _ (er.1.app haM) x hx)).mp hx),
     fun hx => (hdom_r x (hTH _ haM x hx)).mpr ((hdom x).mp hx)⟩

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

private theorem sat_ren_local_202 {M : V} {α β : Type} (φ : Formula α)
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

private theorem Formula.sat_rel2_202 {M N : V} (hM : TransSet M) (hMN : M ∈ N) (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.rel2.sat N (extendEnv v M) ↔ φ.sat M v)
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel2_202 hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel2_202 hM hMN hN φ v hv) (Formula.sat_rel2_202 hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel2, Formula.sat, Formula.sat_imp]
      constructor
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := (sat_ren_local_202 (M := N) φ.rel2 swapTop2 (extendEnv (extendEnv v M) x)).mp
          (h x hxN hxM)
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel2_202 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mp h1
      · intro h x _ hxM
        refine (sat_ren_local_202 (M := N) φ.rel2 swapTop2 (extendEnv (extendEnv v M) x)).mpr ?_
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel2_202 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mpr (h x hxM)

private theorem elementary_restrict_fixed_rank_202 {H r lam : V}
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
    have h1 := (up_emb2_202 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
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
    have hL := Formula.sat_rel2_202 (trans_vRank olam) hVlamM hM φ v hv
    have hv' : ∀ i, app r' (v i) ∈ vRank lam := fun i => hr'_fun.app (hv i)
    have hR := Formula.sat_rel2_202 (trans_vRank olam) hVlamM hM φ (fun i => app r' (v i)) hv'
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

private theorem up_mem_vRank_limit_202 {σ a b : V}
    (oσ : Ord σ) (hsucc : ∀ α, α ∈ σ → succ α ∈ σ)
    (ha : a ∈ vRank σ) (hb : b ∈ vRank σ) :
    up a b ∈ vRank σ := by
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

private theorem op_mem_vRank_limit_202 {σ a b : V}
    (oσ : Ord σ) (_h0 : (∅ : V) ∈ σ) (hsucc : ∀ α, α ∈ σ → succ α ∈ σ)
    (ha : a ∈ vRank σ) (hb : b ∈ vRank σ) :
    op a b ∈ vRank σ :=
  up_mem_vRank_limit_202 oσ hsucc
    (up_mem_vRank_limit_202 oσ hsucc ha ha)
    (up_mem_vRank_limit_202 oσ hsucc ha hb)

/-- The set of cofinal `ω`-sequences in `σ`:
    `CofSeq σ := { f ∈ vRank (succ σ) | IsFun f (omega V) σ ∧ ∀ β ∈ σ, ∃ n ∈ omega V, β ∈ app f n }`. -/
private def CofSeq (σ : V) : V :=
  sep (vRank (succ σ)) (fun f =>
    IsFun f (omega V) σ ∧ ∀ β, β ∈ σ → ∃ n, n ∈ omega V ∧ β ∈ app f n)

/-- First-order predicate over `M` expressing that `f` is a cofinal `ω`-sequence in `σ`. -/
private def IsCofSeqM (M w σ f : V) : Prop :=
  (∀ z, z ∈ f → ∃ a, a ∈ M ∧ a ∈ w ∧ ∃ b, b ∈ M ∧ b ∈ σ ∧ z = op a b) ∧
  (∀ a, a ∈ w → ∃ b, b ∈ M ∧ b ∈ σ ∧ op a b ∈ f ∧ ∀ c, c ∈ M → op a c ∈ f → c = b) ∧
  (∀ β, β ∈ σ → ∃ n, n ∈ M ∧ n ∈ w ∧ ∃ y, y ∈ M ∧ op n y ∈ f ∧ β ∈ y)

private theorem isCofSeqM_iff_202 {M w σ f : V}
    (hTM : TransSet M) (hwM : w ∈ M) (hσM : σ ∈ M) (hfM : f ∈ M) :
    IsCofSeqM M w σ f ↔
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

private theorem UP_isCofSeqM_202 {Γ : Ctx V} {w σ f : V → Γ.I → V}
    (uw : UT IsVModel Γ w) (uσ : UT IsVModel Γ σ) (uf : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => IsCofSeqM M (w M i) (σ M i) (f M i)) := by
  unfold IsCofSeqM
  refine UP.and ?_ (UP.and ?_ ?_)
  · exact UP.ball isVM_tr202 uf
      (UP.ex (UP.and (UP.mem .last (uw.old.old))
        (UP.ex (UP.and (UP.mem .last (uσ.old.old.old))
          (UP.isOp isVM_tr202 (UT.last.old) .last (UT.last.old.old))))))
  · exact UP.ball isVM_tr202 uw
      (UP.ex (UP.and (UP.mem .last (uσ.old.old))
        (UP.and (UP.opMem isVM_tr202 (UT.last.old) .last (uf.old.old))
          (UP.all (UP.imp (UP.opMem isVM_tr202 (UT.last.old.old) .last (uf.old.old.old))
            (UP.eq .last (UT.last.old)))))))
  · exact UP.ball isVM_tr202 uσ
      (UP.ex (UP.and (UP.mem .last (uw.old.old))
        (UP.ex (UP.and (UP.opMem isVM_tr202 (UT.last.old) .last (uf.old.old.old))
          (UP.mem (UT.last.old.old) .last)))))

private theorem elem_fixes_CofSeq_202 {H r σ : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσH : σ ∈ H) (hfixσ : app r σ = σ)
    (hfixV1 : app r (vRank (succ σ)) = vRank (succ σ)) :
    CofSeq σ ∈ vRank H ∧ app r (CofSeq σ) = CofSeq σ := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hσM : σ ∈ vRank H := ord_mem_vRank oH hσH
  have hsσH : succ σ ∈ H := cH.limit σ hσH
  have hssσH : succ (succ σ) ∈ H := cH.limit (succ σ) hsσH
  have hV1M : vRank (succ σ) ∈ vRank H := vRank_mem_vRank oH hsσH
  have hV2M : vRank (succ (succ σ)) ∈ vRank H := vRank_mem_vRank oH hssσH
  have hCS_sub : CofSeq σ ⊆ vRank (succ σ) := fun f hf => (mem_sep (by definable)).mp hf |>.1
  have hCS_M : CofSeq σ ∈ vRank H := by
    have hmem : CofSeq σ ∈ vRank (succ (succ σ)) := by
      rw [vRank_succ oσ.succ]; exact mem_pow.mpr hCS_sub
    exact hTH _ hV2M _ hmem
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_202 cH er
  have hdef : ∀ f, f ∈ vRank H →
      (f ∈ CofSeq σ ↔ f ∈ vRank (succ σ) ∧ IsCofSeqM (vRank H) (omega V) σ f) := fun f hfM => by
    unfold CofSeq
    rw [mem_sep (by definable), isCofSeqM_iff_202 hTH hwM hσM hfM]
  have dp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => ∀ f, f ∈ M →
        (f ∈ i.2 ↔ f ∈ i.1.1.1.2 ∧ IsCofSeqM M i.1.1.2 i.1.2 f)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP_isCofSeqM_202 UT.last.old.old.old UT.last.old.old .last)))
  have hdef_r := (up_emb4_202
    (p := fun M V1 w σ' C => ∀ f, f ∈ M → (f ∈ C ↔ f ∈ V1 ∧ IsCofSeqM M w σ' f))
    dp cH er hV1M hwM hσM hCS_M).mp hdef
  rw [hfixV1, hfixω, hfixσ] at hdef_r
  have hEq : app r (CofSeq σ) = CofSeq σ := ext fun f =>
    ⟨fun hf => (hdef f (hTH _ (er.1.app hCS_M) f hf)).mpr
        ((hdef_r f (hTH _ (er.1.app hCS_M) f hf)).mp hf),
     fun hf => (hdef_r f (hTH _ hCS_M f hf)).mpr
        ((hdef f (hTH _ hCS_M f hf)).mp hf)⟩
  exact ⟨hCS_M, hEq⟩

private theorem graph_rho_mem_CofSeq_202 {σ : V} {ρ : V → V}
    (oσ : Ord σ) (h0 : (∅ : V) ∈ σ) (hsucc : ∀ α, α ∈ σ → succ α ∈ σ)
    (dρ : T₁ ρ) (hρ_mem : ∀ n, n ∈ omega V → ρ n ∈ σ)
    (hcof : ∀ β, β ∈ σ → ∃ n, n ∈ omega V ∧ β ∈ ρ n) :
    graph (omega V) ρ ∈ CofSeq σ := by
  have hω_sub_σ : omega V ⊆ σ :=
    omega_induction (fun n => n ∈ σ) (by definable) h0 (fun n _ ih => hsucc n ih)
  have hg_sub : graph (omega V) ρ ⊆ vRank σ := fun z hz => by
    obtain ⟨n, hn, rfl⟩ := (mem_graph dρ).mp hz
    exact op_mem_vRank_limit_202 oσ h0 hsucc
      (ord_mem_vRank oσ (hω_sub_σ n hn))
      (ord_mem_vRank oσ (hρ_mem n hn))
  have hg_V : graph (omega V) ρ ∈ vRank (succ σ) := by
    rw [vRank_succ oσ]; exact mem_pow.mpr hg_sub
  have hg_fun : IsFun (graph (omega V) ρ) (omega V) σ := isFun_graph dρ hρ_mem
  have hg_cof : ∀ β, β ∈ σ → ∃ n, n ∈ omega V ∧ β ∈ app (graph (omega V) ρ) n := fun β hβ => by
    obtain ⟨n, hn, hβn⟩ := hcof β hβ
    exact ⟨n, hn, by rwa [app_graph dρ hn]⟩
  exact (mem_sep (by definable)).mpr ⟨hg_V, hg_fun, hg_cof⟩

/-- Shared single-witness setup aligning `(t₀, x₀)` across allWave 92 theorems. -/
private theorem setup_w92 {κ H p q c : V}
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
      (∀ n, n ∈ omega V → ρ n ∈ ρ (succ n)) ∧
      (∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n)) ∧
      app r₀ σ_O = σ_O ∧
      (∀ β, β ∈ σ_O → ∃ n, n ∈ omega V ∧ β ∈ ρ n) ∧
      (∀ f, f ∈ vRank H → IsFun f (omega V) σ_O → app r₀ f = f →
        (∀ β, β ∈ σ_O → ∃ n, n ∈ omega V ∧ β ∈ app f n) → False) := by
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
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKWκM hKSM) (kRank κ κ) (mem_funcs.mpr hrk_fun)
  have dρ : T₁ ρ := by unfold ρ; definable
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn =>
    hmemKS _ (hmem_all n hn).1
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_202 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hσ_sub_KS : σ_O ⊆ ketonenSup κ := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact oKS.1 (ρ n) (hρ_KS n hn) α hαn
  have hσ_H : σ_O ∈ H := by
    rcases hσ_ord.trichotomy oKS with hlt | heq | hgt
    · exact oH.mem_trans hKSH hlt
    · exact heq ▸ hKSH
    · exact (mem_not_self _ (hσ_sub_KS _ hgt)).elim
  have hσ_VH : σ_O ∈ vRank H := ord_mem_vRank oH hσ_H
  have hρ_mem_σ : ∀ n, n ∈ omega V → ρ n ∈ σ_O := fun n hn =>
    (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have h0_mem_σ : (∅ : V) ∈ σ_O := by
    have h01 : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
    have h0s : (∅ : V) ∈ ρ (succ ∅) := by
      rcases (ord_omega.mem empty_mem_omega).trichotomy (hρ_ord ∅ empty_mem_omega) with hlt | heq | hgt
      · exact (hρ_ord (succ ∅) (succ_mem_omega empty_mem_omega)).1 (ρ ∅) h01 ∅ hlt
      · rwa [← heq] at h01
      · exact (not_mem_empty _ hgt).elim
    exact (hσ_iff ∅).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, h0s⟩
  have hsucc_mem_σ : ∀ α, α ∈ σ_O → succ α ∈ σ_O := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have hsn_ord : Ord (ρ (succ n)) := hρ_ord (succ n) (succ_mem_omega hn)
    have hsucc_sub : succ α ⊆ ρ n := fun z hz => by
      rcases mem_succ.mp hz with h | rfl
      · exact (hρ_ord n hn).1 α hαn z h
      · exact hαn
    have hsucc_in : succ α ∈ ρ (succ n) := by
      rcases (hσ_ord.mem hα).succ.trichotomy (hρ_ord n hn) with hlt | heq | hgt
      · exact hsn_ord.1 (ρ n) (hasc n hn) (succ α) hlt
      · rw [heq]; exact hasc n hn
      · exact (mem_not_self _ (hsucc_sub _ hgt)).elim
    exact (hσ_iff (succ α)).mpr ⟨succ n, succ_mem_omega hn, hsucc_in⟩
  -- `app r₀ σ_O = σ_O` via `elementary_un_omega_repl_iff`
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_202 cH er₀
  have hg_fun : IsFun (graph (omega V) ρ) (omega V) σ_O := isFun_graph dρ hρ_mem_σ
  have hgM : graph (omega V) ρ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσ_VH) _ (mem_funcs.mpr hg_fun)
  have hσ_fix : app r₀ σ_O = σ_O := by
    have hfwd_src : ∀ α, α ∈ σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) ρ ∧ α ∈ y := by
      intro α hα
      obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      exact ⟨n, hTH _ hwM _ hn, hn, ρ n, hTH _ hσ_VH _ (hρ_mem_σ n hn),
        hg_fun.op_mem.mpr ⟨hn, (app_graph dρ hn).symm⟩, hαn⟩
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ α, α ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ α ∈ y) :=
      UP.ball isVM_tr202 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr202 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_202
      (p := fun M w' g' σ' => ∀ α, α ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ α ∈ y)
      dpFwd cH er₀ hwM hgM hσ_VH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun α => ⟨fun hα => ?_, fun hα => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hαy⟩ := hfwd α hα
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hρnM : ρ n ∈ vRank H := hTH _ hσ_VH _ (hρ_mem_σ n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) ρ) → z = app r₀ (ρ n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr202 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_202
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_202 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσ_VH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_202 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσ_VH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  -- No `r₀`-fixed cofinal `ω`-sequence in `σ_O`
  have hnocof : ∀ f, f ∈ vRank H → IsFun f (omega V) σ_O → app r₀ f = f →
      (∀ β, β ∈ σ_O → ∃ n, n ∈ omega V ∧ β ∈ app f n) → False := by
    intro f hfM hf_fun hfixf hcof
    obtain ⟨n, hn_ω, hlt⟩ := hcof (ρ ∅) (hρ_mem_σ ∅ empty_mem_omega)
    have hfn_σ : app f n ∈ σ_O := hf_fun.app hn_ω
    have hfn_sub : ρ ∅ ⊆ app f n := (hσ_ord.mem hfn_σ).mem_subset hlt
    have hfnM : app f n ∈ vRank H := hTH _ hσ_VH _ hfn_σ
    have hnM : n ∈ vRank H := hTH _ hwM _ hn_ω
    have hfix_fn : app r₀ (app f n) = app f n := by
      have h := elem_app_eq_202 cH er₀ hfM hnM hfnM (hf_fun.op_mem.mpr ⟨hn_ω, rfl⟩)
        (fun z _ hz => (hf_fun.op_mem.mp hz).2)
      rw [hfixf, elem_fixes_mem_omega_202 cH er₀ n hn_ω] at h
      exact h.symm
    have hfn_ord : Ord (app f n) := hσ_ord.mem hfn_σ
    let A : V := sep (omega V) (fun k => app f n ∈ ρ k)
    have dA : D₁ (fun k => app f n ∈ ρ k) := by definable
    have hA_sub : A ⊆ omega V := fun k hk => (mem_sep dA).mp hk |>.1
    have hA_ne : A ≠ ∅ := fun h => by
      obtain ⟨k, hk, hαk⟩ := (hσ_iff (app f n)).mp hfn_σ
      have hmem : k ∈ A := (mem_sep dA).mpr ⟨hk, hαk⟩
      rw [h] at hmem; exact not_mem_empty k hmem
    obtain ⟨k, hk_A, hmin⟩ := ord_omega.minimal hA_sub hA_ne
    obtain ⟨hk_ω, hα_k⟩ := (mem_sep dA).mp hk_A
    rcases omega_zero_or_succ hk_ω with rfl | ⟨m, hm_ω, rfl⟩
    · exact mem_not_self _ (hfn_sub _ hα_k)
    · have hnot_m : app f n ∉ ρ m := fun hαm =>
        mem_not_self m (hmin m ((mem_sep dA).mpr ⟨hm_ω, hαm⟩) m (self_mem_succ m))
      have hρm_sub : ρ m ⊆ app f n := by
        rcases (hρ_ord m hm_ω).trichotomy hfn_ord with hlt' | heq' | hgt'
        · exact hfn_ord.mem_subset hlt'
        · exact heq' ▸ fun _ h => h
        · exact (hnot_m hgt').elim
      have hρmM : ρ m ∈ vRank H := hTH _ hσ_VH _ (hρ_mem_σ m hm_ω)
      have hsub_r : app r₀ (ρ m) ⊆ app r₀ (app f n) :=
        (up_emb2_202 (UP.isSubM UT.last.old .last) cH er₀ hρmM hfnM).mp
          ((isSubM_iff hTH hρmM).mpr hρm_sub)
        |> (isSubM_iff hTH (er₀.1.app hρmM)).mp
      rw [hρ_shift m hm_ω, hfix_fn] at hsub_r
      exact mem_not_self _ (hsub_r _ hα_k)
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, hσ_ord, hσ_H, hσ_VH,
    h0_mem_σ, hsucc_mem_σ, hρ_mem_σ, hasc, hρ_shift, hσ_fix, fun β hβ => (hσ_iff β).mp hβ, hnocof⟩

/-! ## Section 1: Theorem 1 — `V_{σ_O}`, `V_{σ_O + 1}`, and `V_{σ_O + 2}` Elementary Self-Embeddings -/

/-- **Theorem 1 (`oneExtendible_intI3_forces_VsigmaO_plus_one_and_plus_two_elem`)**:
    From a SINGLE `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
    `σ_O := un (repl (omega V) ρ)` satisfies:
    - `succ σ_O ∈ H`, `succ (succ σ_O) ∈ H`,
    - `app r₀ (succ σ_O) = succ σ_O`, `app r₀ (succ (succ σ_O)) = succ (succ σ_O)`,
    - `app r₀ (vRank σ_O) = vRank σ_O`, `app r₀ (vRank (succ σ_O)) = vRank (succ σ_O)`,
      `app r₀ (vRank (succ (succ σ_O))) = vRank (succ (succ σ_O))`,
    - `Elementary (vRank σ_O) (graph (vRank σ_O) (app r₀))`,
    - `Elementary (vRank (succ σ_O)) (graph (vRank (succ σ_O)) (app r₀))`,
    - `Elementary (vRank (succ (succ σ_O))) (graph (vRank (succ (succ σ_O))) (app r₀))`,
    - agreement with `app r₀` on `vRank (succ (succ σ_O))`,
    - `app r₀ σ_O = σ_O`, `ρ ∅ ∈ σ_O`, `app r₀ (ρ ∅) = ρ (succ ∅)`, and `ρ ∅ ∈ ρ (succ ∅)`. -/
theorem oneExtendible_intI3_forces_VsigmaO_plus_one_and_plus_two_elem {κ H p q c : V}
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
      Ord σ_O ∧
      σ_O ∈ H ∧
      succ σ_O ∈ H ∧
      succ (succ σ_O) ∈ H ∧
      app r₀ σ_O = σ_O ∧
      app r₀ (succ σ_O) = succ σ_O ∧
      app r₀ (succ (succ σ_O)) = succ (succ σ_O) ∧
      app r₀ (vRank σ_O) = vRank σ_O ∧
      app r₀ (vRank (succ σ_O)) = vRank (succ σ_O) ∧
      app r₀ (vRank (succ (succ σ_O))) = vRank (succ (succ σ_O)) ∧
      Elementary (vRank σ_O) (graph (vRank σ_O) (app r₀)) ∧
      Elementary (vRank (succ σ_O)) (graph (vRank (succ σ_O)) (app r₀)) ∧
      Elementary (vRank (succ (succ σ_O))) (graph (vRank (succ (succ σ_O))) (app r₀)) ∧
      (∀ x, x ∈ vRank (succ (succ σ_O)) →
        app (graph (vRank (succ (succ σ_O))) (app r₀)) x = app r₀ x) ∧
      ρ ∅ ∈ σ_O ∧
      app r₀ (ρ ∅) = ρ (succ ∅) ∧
      ρ ∅ ∈ ρ (succ ∅) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hσVH,
    _, _, hρ_mem_σ, hasc, hρ_shift, hσ_fix, _, _⟩ :=
    setup_w92 oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  have hsσH : succ σ_O ∈ H := cH.limit σ_O hσH
  have hssσH : succ (succ σ_O) ∈ H := cH.limit (succ σ_O) hsσH
  have hsσVH : succ σ_O ∈ vRank H := ord_mem_vRank oH hsσH
  have hssσVH : succ (succ σ_O) ∈ vRank H := ord_mem_vRank oH hssσH
  have hfix_sσ : app r₀ (succ σ_O) = succ σ_O := by
    rw [elem_fixes_succ_202 cH er₀ hσVH hsσVH, hσ_fix]
  have hfix_ssσ : app r₀ (succ (succ σ_O)) = succ (succ σ_O) := by
    rw [elem_fixes_succ_202 cH er₀ hsσVH hssσVH, hfix_sσ]
  have ⟨e0, _, hV0_fix⟩ := elementary_restrict_fixed_rank_202 cH er₀ oσ hσH hσ_fix
  have ⟨e1, _, hV1_fix⟩ := elementary_restrict_fixed_rank_202 cH er₀ oσ.succ hsσH hfix_sσ
  have ⟨e2, happ2, hV2_fix⟩ := elementary_restrict_fixed_rank_202 cH er₀ oσ.succ.succ hssσH hfix_ssσ
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, oσ, hσH, hsσH, hssσH,
    hσ_fix, hfix_sσ, hfix_ssσ, hV0_fix, hV1_fix, hV2_fix, e0, e1, e2, happ2,
    hρ_mem_σ ∅ empty_mem_omega, hρ_shift ∅ empty_mem_omega, hasc ∅ empty_mem_omega⟩

/-! ## Section 2: Theorem 2 — No `r₀`-Fixed Strict Well-Ordering of `V_{σ_O + 1}` -/

/-- **Theorem 2 (`no_1extendible_intI3_with_r0_fixed_wellordering_of_VsigmaO_plus_one`)**:
    In pure `ZF`, for a SINGLE `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    NO `r₀`-fixed strict well-ordering `W ∈ vRank H` of `vRank (succ σ_O)`
    (asymmetric + trichotomous + every nonempty subset of `vRank (succ σ_O)`
    has a `W`-least element) can exist. -/
theorem no_1extendible_intI3_with_r0_fixed_wellordering_of_VsigmaO_plus_one {κ H p q c : V}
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
      ∀ W, W ∈ vRank H → app r₀ W = W →
        (∀ x y, x ∈ vRank (succ σ_O) → y ∈ vRank (succ σ_O) → op x y ∈ W → op y x ∉ W) →
        (∀ x y, x ∈ vRank (succ σ_O) → y ∈ vRank (succ σ_O) → x ≠ y → op x y ∈ W ∨ op y x ∈ W) →
        (∀ S, S ⊆ vRank (succ σ_O) → S ≠ ∅ → ∃ m, m ∈ S ∧ ∀ y, y ∈ S → op y m ∉ W) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _,
    h0_σ, hsucc_σ, hρ_mem_σ, _, _, hσ_fix, hσ_cof, hnocof⟩ :=
    setup_w92 oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hsσH : succ σ_O ∈ H := cH.limit σ_O hσH
  have hsσVH : succ σ_O ∈ vRank H := ord_mem_vRank oH hsσH
  have hfix_sσ : app r₀ (succ σ_O) = succ σ_O := by
    rw [elem_fixes_succ_202 cH er₀ (ord_mem_vRank oH hσH) hsσVH, hσ_fix]
  have ⟨_, _, hV1_fix⟩ := elementary_restrict_fixed_rank_202 cH er₀ oσ.succ hsσH hfix_sσ
  have ⟨hCS_M, hCS_fix⟩ := elem_fixes_CofSeq_202 cH er₀ oσ hσH hσ_fix hV1_fix
  have hCS_sub : CofSeq σ_O ⊆ vRank (succ σ_O) := fun f hf => (mem_sep (by definable)).mp hf |>.1
  have hCS_ne : CofSeq σ_O ≠ ∅ := fun h => by
    have hmem := graph_rho_mem_CofSeq_202 oσ h0_σ hsucc_σ (by definable) hρ_mem_σ hσ_cof
    rw [h] at hmem; exact not_mem_empty _ hmem
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, fun W hWM hfixW _ hWtri hWmin => ?_⟩
  obtain ⟨m, hm_CS, hmin⟩ := hWmin (CofSeq σ_O) hCS_sub hCS_ne
  have hm_V1 : m ∈ vRank (succ σ_O) := hCS_sub m hm_CS
  have hmM : m ∈ vRank H := hTH _ hCS_M m hm_CS
  have dpMin : UP IsVModel (Ctx.nil V).more.more.more
      (fun _ i => i.2 ∈ i.1.1.2 ∧ ∀ y, y ∈ i.1.1.2 → ¬ op y i.2 ∈ i.1.2) :=
    UP.and (UP.mem .last UT.last.old.old)
      (UP.ball isVM_tr202 UT.last.old.old
        (UP.neg (UP.opMem isVM_tr202 .last UT.last.old UT.last.old.old)))
  have himg := (up_emb3_202
    (p := fun _ C W' m' => m' ∈ C ∧ ∀ y, y ∈ C → op y m' ∉ W')
    dpMin cH er₀ hCS_M hWM hmM).mp ⟨hm_CS, hmin⟩
  rw [hCS_fix, hfixW] at himg
  have hrm_V1 : app r₀ m ∈ vRank (succ σ_O) := hCS_sub (app r₀ m) himg.1
  have hfixm : app r₀ m = m := by
    rcases Classical.em (app r₀ m = m) with heq | hne
    · exact heq
    · rcases hWtri (app r₀ m) m hrm_V1 hm_V1 hne with hlt | hgt
      · exact (hmin (app r₀ m) himg.1 hlt).elim
      · exact (himg.2 m hm_CS hgt).elim
  obtain ⟨_, hm_fun, hm_cof⟩ := (mem_sep (by definable)).mp hm_CS
  exact hnocof m hmM hm_fun hfixm hm_cof

/-! ## Section 3: Theorem 3 — No `r₀`-Fixed Ordinal Surjection or Choice Function on `V_{σ_O + 1}` -/

/-- **Theorem 3 (`no_1extendible_intI3_with_r0_fixed_ord_surj_or_choice_on_VsigmaO_plus_one`)**:
    In pure `ZF`, for a SINGLE `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`:
    - (a) NO `r₀`-fixed surjection `s ∈ vRank H` from any ordinal `α ∈ H` onto
      `vRank (succ σ_O)` can exist.
    - (b) NO `r₀`-fixed choice function `C ∈ vRank H` on nonempty subsets of
      `vRank (succ σ_O)` (`IsFun C (pow (vRank (succ σ_O))) (vRank (succ σ_O))`) can exist. -/
theorem no_1extendible_intI3_with_r0_fixed_ord_surj_or_choice_on_VsigmaO_plus_one {κ H p q c : V}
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
      (∀ α s, α ∈ H → Ord α → s ∈ vRank H → app r₀ s = s →
        IsFun s α (vRank (succ σ_O)) →
        (∀ y, y ∈ vRank (succ σ_O) → ∃ ξ, ξ ∈ α ∧ app s ξ = y) →
        False) ∧
      (∀ C, C ∈ vRank H → app r₀ C = C →
        IsFun C (pow (vRank (succ σ_O))) (vRank (succ σ_O)) →
        (∀ S, S ⊆ vRank (succ σ_O) → S ≠ ∅ → app C S ∈ S) →
        False) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _,
    h0_σ, hsucc_σ, hρ_mem_σ, _, _, hσ_fix, hσ_cof, hnocof⟩ :=
    setup_w92 oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hsσH : succ σ_O ∈ H := cH.limit σ_O hσH
  have hsσVH : succ σ_O ∈ vRank H := ord_mem_vRank oH hsσH
  have hfix_sσ : app r₀ (succ σ_O) = succ σ_O := by
    rw [elem_fixes_succ_202 cH er₀ (ord_mem_vRank oH hσH) hsσVH, hσ_fix]
  have ⟨_, _, hV1_fix⟩ := elementary_restrict_fixed_rank_202 cH er₀ oσ.succ hsσH hfix_sσ
  have ⟨hCS_M, hCS_fix⟩ := elem_fixes_CofSeq_202 cH er₀ oσ hσH hσ_fix hV1_fix
  have hCS_sub : CofSeq σ_O ⊆ vRank (succ σ_O) := fun f hf => (mem_sep (by definable)).mp hf |>.1
  have hCS_ne : CofSeq σ_O ≠ ∅ := fun h => by
    have hmem := graph_rho_mem_CofSeq_202 oσ h0_σ hsucc_σ (by definable) hρ_mem_σ hσ_cof
    rw [h] at hmem; exact not_mem_empty _ hmem
  have hno_surj : ∀ α s, α ∈ H → Ord α → s ∈ vRank H → app r₀ s = s →
      IsFun s α (vRank (succ σ_O)) →
      (∀ y, y ∈ vRank (succ σ_O) → ∃ ξ, ξ ∈ α ∧ app s ξ = y) →
      False := by
    intro α s hαH oα hsM hfixs hs_fun hsurj
    have hαM : α ∈ vRank H := ord_mem_vRank oH hαH
    have hfixα : app r₀ α = α := elem_fixes_domain_202 cH er₀ hsM hαM hs_fun hfixs
    let A : V := sep α (fun ξ => app s ξ ∈ CofSeq σ_O)
    have dA : D₁ (fun ξ => app s ξ ∈ CofSeq σ_O) := by definable
    have hA_sub : A ⊆ α := fun ξ hξ => (mem_sep dA).mp hξ |>.1
    have hA_ne : A ≠ ∅ := fun h => by
      have hg := graph_rho_mem_CofSeq_202 oσ h0_σ hsucc_σ (by definable) hρ_mem_σ hσ_cof
      obtain ⟨ξ, hξα, hξeq⟩ := hsurj (graph (omega V) ρ) (hCS_sub _ hg)
      have hmem : ξ ∈ A := (mem_sep dA).mpr ⟨hξα, hξeq ▸ hg⟩
      rw [h] at hmem; exact not_mem_empty ξ hmem
    obtain ⟨ξ₀, hξ₀A, hmin⟩ := oα.minimal hA_sub hA_ne
    obtain ⟨hξ₀α, hsξ₀_CS⟩ := (mem_sep dA).mp hξ₀A
    have hξ₀M : ξ₀ ∈ vRank H := hTH _ hαM ξ₀ hξ₀α
    have hsξ₀_V1 : app s ξ₀ ∈ vRank (succ σ_O) := hCS_sub _ hsξ₀_CS
    have hsξ₀_M : app s ξ₀ ∈ vRank H := hTH _ hCS_M _ hsξ₀_CS
    have hsrc : ξ₀ ∈ α ∧ (∃ y, y ∈ vRank H ∧ op ξ₀ y ∈ s ∧ y ∈ CofSeq σ_O) ∧
        ∀ η, η ∈ α → (∃ y, y ∈ vRank H ∧ op η y ∈ s ∧ y ∈ CofSeq σ_O) → η ∉ ξ₀ := by
      refine ⟨hξ₀α, ⟨app s ξ₀, hsξ₀_M, hs_fun.op_mem.mpr ⟨hξ₀α, rfl⟩, hsξ₀_CS⟩, ?_⟩
      rintro η hηα ⟨y, _, hop, hyCS⟩ hηξ
      have hyeq : y = app s η := (hs_fun.op_mem.mp hop).2
      have hηA : η ∈ A := (mem_sep dA).mpr ⟨hηα, hyeq ▸ hyCS⟩
      exact mem_not_self η (hmin η hηA η hηξ)
    have dpLeast : UP IsVModel (Ctx.nil V).more.more.more.more
        (fun M i =>
          i.2 ∈ i.1.1.1.2 ∧
          (∃ y, y ∈ M ∧ op i.2 y ∈ i.1.1.2 ∧ y ∈ i.1.2) ∧
          ∀ η, η ∈ i.1.1.1.2 → (∃ y, y ∈ M ∧ op η y ∈ i.1.1.2 ∧ y ∈ i.1.2) → η ∉ i.2) :=
      UP.and (UP.mem .last UT.last.old.old.old)
        (UP.and
          (UP.ex (UP.and (UP.opMem isVM_tr202 UT.last.old .last UT.last.old.old.old)
            (UP.mem .last UT.last.old.old)))
          (UP.ball isVM_tr202 UT.last.old.old.old
            (UP.imp
              (UP.ex (UP.and (UP.opMem isVM_tr202 UT.last.old .last UT.last.old.old.old.old)
                (UP.mem .last UT.last.old.old.old)))
              (UP.neg (UP.mem .last UT.last.old)))))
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
    obtain ⟨φ, hφ⟩ := dpLeast.compile hn
    have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more) (((((), α), s), CofSeq σ_O), ξ₀) :=
      ((((InM.nil _ ()).more hαM).more hsM).more hCS_M).more hξ₀M
    have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more)
        (((((), app r₀ α), app r₀ s), app r₀ (CofSeq σ_O)), app r₀ ξ₀) :=
      ((((InM.nil _ ()).more (er₀.1.app hαM)).more (er₀.1.app hsM)).more
        (er₀.1.app hCS_M)).more (er₀.1.app hξ₀M)
    have hvM : ∀ k, v (((((), α), s), CofSeq σ_O), ξ₀) k ∈ vRank H := fun k =>
      match k with
      | ⟨0, _⟩ => hαM | ⟨1, _⟩ => hsM | ⟨2, _⟩ => hCS_M | ⟨3, _⟩ => hξ₀M
    have hsat := (er₀.2 φ (v (((((), α), s), CofSeq σ_O), ξ₀)) hvM).mp
      ((hφ _ hMH _ hiM).mpr hsrc)
    have hfun : (fun k => app r₀ (v (((((), α), s), CofSeq σ_O), ξ₀) k)) =
        v (((((), app r₀ α), app r₀ s), app r₀ (CofSeq σ_O)), app r₀ ξ₀) := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    rw [hfun] at hsat
    have himg := (hφ _ hMH _ hiN).mp hsat
    rw [hfixα, hfixs, hCS_fix] at himg
    have hfix_ξ₀ : app r₀ ξ₀ = ξ₀ := by
      rcases (oα.mem himg.1).trichotomy (oα.mem hξ₀α) with hlt | heq | hgt
      · obtain ⟨y, _, hop, hyCS⟩ := himg.2.1
        have hyeq : y = app s (app r₀ ξ₀) := (hs_fun.op_mem.mp hop).2
        have hrA : app r₀ ξ₀ ∈ A := (mem_sep dA).mpr ⟨himg.1, hyeq ▸ hyCS⟩
        exact (mem_not_self _ (hmin _ hrA _ hlt)).elim
      · exact heq
      · exact (himg.2.2 ξ₀ hξ₀α ⟨app s ξ₀, hsξ₀_M, hs_fun.op_mem.mpr ⟨hξ₀α, rfl⟩, hsξ₀_CS⟩ hgt).elim
    have hfix_sξ₀ : app r₀ (app s ξ₀) = app s ξ₀ := by
      have h := elem_app_eq_202 cH er₀ hsM hξ₀M hsξ₀_M (hs_fun.op_mem.mpr ⟨hξ₀α, rfl⟩)
        (fun z _ hz => (hs_fun.op_mem.mp hz).2)
      rw [hfixs, hfix_ξ₀] at h
      exact h.symm
    obtain ⟨_, hfun_m, hcof_m⟩ := (mem_sep (by definable)).mp hsξ₀_CS
    exact hnocof (app s ξ₀) hsξ₀_M hfun_m hfix_sξ₀ hcof_m
  have hno_choice : ∀ C, C ∈ vRank H → app r₀ C = C →
      IsFun C (pow (vRank (succ σ_O))) (vRank (succ σ_O)) →
      (∀ S, S ⊆ vRank (succ σ_O) → S ≠ ∅ → app C S ∈ S) →
      False := by
    intro C hCM hfixC hC_fun hC_sel
    have hf_CS : app C (CofSeq σ_O) ∈ CofSeq σ_O := hC_sel (CofSeq σ_O) hCS_sub hCS_ne
    have hfM : app C (CofSeq σ_O) ∈ vRank H := hTH _ hCS_M _ hf_CS
    have hfix_f : app r₀ (app C (CofSeq σ_O)) = app C (CofSeq σ_O) := by
      have h := elem_app_eq_202 cH er₀ hCM hCS_M hfM
        (hC_fun.op_mem.mpr ⟨mem_pow.mpr hCS_sub, rfl⟩)
        (fun z _ hz => (hC_fun.op_mem.mp hz).2)
      rw [hfixC, hCS_fix] at h
      exact h.symm
    obtain ⟨_, hfun_f, hcof_f⟩ := (mem_sep (by definable)).mp hf_CS
    exact hnocof (app C (CofSeq σ_O)) hfM hfun_f hfix_f hcof_f
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hno_surj, hno_choice⟩

/-! ## Section 4: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_forces_VsigmaO_plus_one_and_plus_two_elem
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
        Ord σ_O ∧
        σ_O ∈ H ∧
        succ σ_O ∈ H ∧
        succ (succ σ_O) ∈ H ∧
        app r₀ σ_O = σ_O ∧
        app r₀ (succ σ_O) = succ σ_O ∧
        app r₀ (succ (succ σ_O)) = succ (succ σ_O) ∧
        app r₀ (vRank σ_O) = vRank σ_O ∧
        app r₀ (vRank (succ σ_O)) = vRank (succ σ_O) ∧
        app r₀ (vRank (succ (succ σ_O))) = vRank (succ (succ σ_O)) ∧
        Elementary (vRank σ_O) (graph (vRank σ_O) (app r₀)) ∧
        Elementary (vRank (succ σ_O)) (graph (vRank (succ σ_O)) (app r₀)) ∧
        Elementary (vRank (succ (succ σ_O))) (graph (vRank (succ (succ σ_O))) (app r₀)) ∧
        (∀ x, x ∈ vRank (succ (succ σ_O)) →
          app (graph (vRank (succ (succ σ_O))) (app r₀)) x = app r₀ x) ∧
        ρ ∅ ∈ σ_O ∧
        app r₀ (ρ ∅) = ρ (succ ∅) ∧
        ρ ∅ ∈ ρ (succ ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_VsigmaO_plus_one_and_plus_two_elem oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_wellordering_of_VsigmaO_plus_one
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
        ∀ W, W ∈ vRank H → app r₀ W = W →
          (∀ x y, x ∈ vRank (succ σ_O) → y ∈ vRank (succ σ_O) → op x y ∈ W → op y x ∉ W) →
          (∀ x y, x ∈ vRank (succ σ_O) → y ∈ vRank (succ σ_O) → x ≠ y → op x y ∈ W ∨ op y x ∈ W) →
          (∀ S, S ⊆ vRank (succ σ_O) → S ≠ ∅ → ∃ m, m ∈ S ∧ ∀ y, y ∈ S → op y m ∉ W) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_wellordering_of_VsigmaO_plus_one oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_ord_surj_or_choice_on_VsigmaO_plus_one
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
        (∀ α s, α ∈ H → Ord α → s ∈ vRank H → app r₀ s = s →
          IsFun s α (vRank (succ σ_O)) →
          (∀ y, y ∈ vRank (succ σ_O) → ∃ ξ, ξ ∈ α ∧ app s ξ = y) →
          False) ∧
        (∀ C, C ∈ vRank H → app r₀ C = C →
          IsFun C (pow (vRank (succ σ_O))) (vRank (succ σ_O)) →
          (∀ S, S ⊆ vRank (succ σ_O) → S ≠ ∅ → app C S ∈ S) →
          False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_ord_surj_or_choice_on_VsigmaO_plus_one oκ oH ep cp hq cqc hcκ

end OneExtendibleTRVSigmaOPlusTwoAndNoFixedChoiceCliff
end
end Bk
