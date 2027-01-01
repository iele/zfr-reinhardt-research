import OneExtendibleTRVSigmaOPlusTwoAndNoFixedChoiceCliff

/-!
# Pure-`ZF` Single `1-ext(κ, H, p)` Witness All-`n` `V_{σ_O + n} ≺ V_{σ_O + n}` & `r₀`-Fixed Ultrafilter Least-Measure / Self-Embedding Dichotomy on `σ_O` Cliff
(`Wave 93 Gen-203`, `Track XXXI`, `LW-617`)

44th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRAllNatVSigmaOAndMeasureCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

Building directly on Wave 92 (`OneExtendibleTRVSigmaOPlusTwoAndNoFixedChoiceCliff`):
From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`,
`ρ n := app (kRank κ κ) (app uSeq n)`, and `σ_O := un (repl (omega V) ρ)`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_forces_VsigmaO_plus_nat_elem`** (Theorem 1):
   - Using `Bk.iterSucc : Nat → V → V`, for **EVERY `n : Nat`**:
     `Ord (iterSucc n σ_O)`,
     `iterSucc n σ_O ∈ H`,
     `app r₀ (iterSucc n σ_O) = iterSucc n σ_O`,
     `app r₀ (vRank (iterSucc n σ_O)) = vRank (iterSucc n σ_O)`,
     `Elementary (vRank (iterSucc n σ_O)) (graph (vRank (iterSucc n σ_O)) (app r₀))`,
     and pointwise agreement with `app r₀` on `vRank (iterSucc n σ_O)`.
   - In particular, **`oneExtendible_intI3_forces_VsigmaO_plus_three_elem`** gives
     `V_{σ_O + 3} ≺ V_{σ_O + 3}` unconditionally from a single `1-ext(κ, H, p)` witness!
2. **`no_1extendible_intI3_with_r0_fixed_measure_least_in_ketonen_orbit_interval`** (Theorem 2, `⊢ False`):
   - For ANY `r₀`-fixed `U ∈ vRank H` (`U ⊆ pow σ_O`, `app r₀ U = U`), NO least ordinal
     `β₀ ∈ σ_O` with `β₀ ∈ U ∧ ∀ β ∈ β₀, β ∉ U` can lie in `[ρ ∅, σ_O)` (`⊢ False`).
   - Corollary **`oneExtendible_intI3_r0_fixed_measure_on_sigmaO_dichotomy`**:
     EVERY `r₀`-fixed `U ∈ vRank H` with `U ⊆ pow σ_O` satisfies EITHER
     `∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U` OR `∀ β, β ∈ σ_O → β ∉ U`.
3. **`no_1extendible_intI3_with_r0_fixed_self_emb_on_VsigmaO_moving_first_in_interval`** (Theorem 3, `⊢ False`):
   - For ANY `r₀`-fixed `e ∈ vRank H` with `IsFun e (vRank σ_O) (vRank σ_O)` and
     `app r₀ e = e`, NO `δ ∈ σ_O` with `ρ ∅ ⊆ δ` and `CriticalAt e δ` can exist (`⊢ False`).
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk

section OneExtendibleTRAllNatVSigmaOAndMeasureCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Local Elementarity, Restriction & Interval-Exclusion Helpers -/

private theorem isVM_tr203 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_203 {p : V → V → Prop}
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

private theorem up_emb2_203 {p : V → V → V → Prop}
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

private theorem up_emb3_203 {p : V → V → V → V → Prop}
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

private theorem elem_op_mem_203 {H r x y f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hf : f ∈ vRank H) :
    op x y ∈ f ↔ op (app r x) (app r y) ∈ app r f :=
  up_emb3_203 (p := fun _ x' y' f' => op x' y' ∈ f')
    (UP.opMem isVM_tr203 UT.last.old.old UT.last.old .last) cH er hx hy hf

private theorem elem_app_eq_203 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f) (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hop_r : op (app r x) (app r y) ∈ app r f :=
    (elem_op_mem_203 cH er hx hy hf).mp hmem
  have huniq_r : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y := by
    have dp : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
      UP.all (UP.imp (UP.opMem isVM_tr203 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))
    exact (up_emb3_203 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      dp cH er hf hx hy).mp huniq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine desc_eq hop_r fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact huniq_r z hzM hz

private theorem elem_fixes_empty_203 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have oH : Ord H := cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem empty_mem_omega)
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_203 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_203 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_203 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_203 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_203 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_203 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_203 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_203 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_203 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_203 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr203 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_203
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

private def swapTop2_203 : {ι : Type} → Option (Option ι) → Option (Option ι)
  | _, none => some none
  | _, some none => none
  | _, some (some i) => some (some i)

private def Formula.rel2_203 : {ι : Type} → Formula ι → Formula (Option ι)
  | _, .mem a b => .mem (some a) (some b)
  | _, .eq a b => .eq (some a) (some b)
  | _, .neg φ => .neg φ.rel2_203
  | _, .and φ ψ => .and φ.rel2_203 ψ.rel2_203
  | _, .all φ => .all (.imp (.mem none (some none)) (φ.rel2_203.ren swapTop2_203))

private theorem sat_ren_local_203 {M : V} {α β : Type} (φ : Formula α)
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

private theorem Formula.sat_rel2_203 {M N : V} (hM : TransSet M) (hMN : M ∈ N) (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.rel2_203.sat N (extendEnv v M) ↔ φ.sat M v)
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel2_203 hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel2_203 hM hMN hN φ v hv) (Formula.sat_rel2_203 hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel2_203, Formula.sat, Formula.sat_imp]
      constructor
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := (sat_ren_local_203 (M := N) φ.rel2_203 swapTop2_203
          (extendEnv (extendEnv v M) x)).mp (h x hxN hxM)
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_203) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel2_203 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mp h1
      · intro h x _ hxM
        refine (sat_ren_local_203 (M := N) φ.rel2_203 swapTop2_203
          (extendEnv (extendEnv v M) x)).mpr ?_
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_203) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel2_203 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mpr (h x hxM)

private theorem elementary_restrict_fixed_rank_203 {H r lam : V}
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
    have h1 := (up_emb2_203 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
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
    have hL := Formula.sat_rel2_203 (trans_vRank olam) hVlamM hM φ v hv
    have hv' : ∀ i, app r' (v i) ∈ vRank lam := fun i => hr'_fun.app (hv i)
    have hR := Formula.sat_rel2_203 (trans_vRank olam) hVlamM hM φ (fun i => app r' (v i)) hv'
    have hvM : ∀ i, extendEnv v (vRank lam) i ∈ vRank H := fun
      | none => hVlamM
      | some i => hM _ hVlamM _ (hv i)
    have hmid := er.2 φ.rel2_203 (extendEnv v (vRank lam)) hvM
    have heq : (fun i => app r (extendEnv v (vRank lam) i)) =
        extendEnv (fun i => app r' (v i)) (vRank lam) := by
      funext i; cases i with
      | none => exact hr_Vlam
      | some j => exact (happ (v j) (hv j)).symm
    rw [heq] at hmid
    exact hL.symm.trans (hmid.trans hR)
  exact ⟨⟨hr'_fun, helem⟩, happ, hr_Vlam⟩

private theorem r0_fixes_no_ord_in_interval_203 {H r₀ κ : V} {ρ : V → V}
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
    have hpres := (up_emb2_203
      (p := fun M a b => ∀ z, z ∈ M → z ∈ a → z ∈ b)
      (UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.mem .last UT.last.old)))
      cH er₀ hρkM hαM).mp (fun z _ hz => ih z hz)
    rw [hρ_shift k hk, hfix] at hpres
    intro z hz
    exact hpres z (hM _ (hM _ hKSM _ (hρ_KS (succ k) (succ_mem_omega hk))) z hz) hz
  obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
  exact mem_not_self α (hρ_sub n hn α hαn)

/-! ## Section 0b: Shared Setup from a Single `1-ext(κ, H, p)` Witness -/

private theorem setup_w93 {κ H p q c : V}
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
      ρ ∅ ∈ σ_O ∧
      app r₀ (ρ ∅) = ρ (succ ∅) ∧
      ρ ∅ ∈ ρ (succ ∅) ∧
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
    have h := elem_app_eq_203 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_203 cH er₀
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
      UP.ball isVM_tr203 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr203 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_203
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
          UP.all (UP.imp (UP.opMem isVM_tr203 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_203
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_203 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_203 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  have hno_fix : ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False :=
    r0_fixes_no_ord_in_interval_203 dρ cH er₀ oKS hKSH hρ_KS hρ_shift
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, hσ_ord, hσH, hσVH,
    hρ_ord ∅ empty_mem_omega, hρ_mem_σ ∅ empty_mem_omega,
    hρ_shift ∅ empty_mem_omega, hasc ∅ empty_mem_omega, hσ_fix, hno_fix⟩

/-! ## Section 1: Theorem 1 — All-`n` `V_{σ_O + n} ≺ V_{σ_O + n}` (Including `V_{σ_O + 3}`) -/

/-- **Theorem 1 (`oneExtendible_intI3_forces_VsigmaO_plus_nat_elem`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for **EVERY `n : Nat`**:
    - `Ord (iterSucc n σ_O)`,
    - `iterSucc n σ_O ∈ H`,
    - `app r₀ (iterSucc n σ_O) = iterSucc n σ_O`,
    - `app r₀ (vRank (iterSucc n σ_O)) = vRank (iterSucc n σ_O)`,
    - `Elementary (vRank (iterSucc n σ_O)) (graph (vRank (iterSucc n σ_O)) (app r₀))`,
    - agreement with `app r₀` on `vRank (iterSucc n σ_O)`.
    In particular, a single `1-ext(κ, H, p)` witness unconditionally forces
    `V_{σ_O + 3} ≺ V_{σ_O + 3}`, `V_{σ_O + 4} ≺ V_{σ_O + 4}`, ..., all finite `V_{σ_O + n} ≺ V_{σ_O + n}`! -/
theorem oneExtendible_intI3_forces_VsigmaO_plus_nat_elem {κ H p q c : V}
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
      app r₀ σ_O = σ_O ∧
      ρ ∅ ∈ σ_O ∧
      app r₀ (ρ ∅) = ρ (succ ∅) ∧
      ρ ∅ ∈ ρ (succ ∅) ∧
      ∀ n : Nat,
        Ord (iterSucc n σ_O) ∧
        iterSucc n σ_O ∈ H ∧
        app r₀ (iterSucc n σ_O) = iterSucc n σ_O ∧
        app r₀ (vRank (iterSucc n σ_O)) = vRank (iterSucc n σ_O) ∧
        Elementary (vRank (iterSucc n σ_O)) (graph (vRank (iterSucc n σ_O)) (app r₀)) ∧
        (∀ x, x ∈ vRank (iterSucc n σ_O) →
          app (graph (vRank (iterSucc n σ_O)) (app r₀)) x = app r₀ x) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, _, hρ0_mem, hρ0_shift,
    hρ0_asc, hσ_fix, _⟩ :=
    setup_w93 oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  have hstep : ∀ n : Nat,
      Ord (iterSucc n σ_O) ∧ iterSucc n σ_O ∈ H ∧ app r₀ (iterSucc n σ_O) = iterSucc n σ_O := by
    intro n
    induction n with
    | zero => exact ⟨oσ, hσH, hσ_fix⟩
    | succ k ih =>
      obtain ⟨ok, hkH, hkfix⟩ := ih
      have hskH : succ (iterSucc k σ_O) ∈ H := cH.limit _ hkH
      have hkM : iterSucc k σ_O ∈ vRank H := ord_mem_vRank oH hkH
      have hskM : succ (iterSucc k σ_O) ∈ vRank H := ord_mem_vRank oH hskH
      have hskfix : app r₀ (succ (iterSucc k σ_O)) = succ (iterSucc k σ_O) := by
        rw [elem_fixes_succ_203 cH er₀ hkM hskM, hkfix]
      exact ⟨ok.succ, hskH, hskfix⟩
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, oσ, hσH, hσ_fix, hρ0_mem, hρ0_shift, hρ0_asc, ?_⟩
  intro n
  obtain ⟨on, hnH, hnfix⟩ := hstep n
  obtain ⟨en, happn, hVnfix⟩ := elementary_restrict_fixed_rank_203 cH er₀ on hnH hnfix
  exact ⟨on, hnH, hnfix, hVnfix, en, happn⟩

/-- **Corollary 1b (`oneExtendible_intI3_forces_VsigmaO_plus_three_elem`)**:
    In particular, a SINGLE `1-ext(κ, H, p)` witness + `IsIntElem (vRank κ) q`
    unconditionally forces `V_{σ_O + 3} ≺ V_{σ_O + 3}`! -/
theorem oneExtendible_intI3_forces_VsigmaO_plus_three_elem {κ H p q c : V}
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
      let σ₃ := succ (succ (succ σ_O))
      Ord σ₃ ∧
      σ₃ ∈ H ∧
      app r₀ σ₃ = σ₃ ∧
      app r₀ (vRank σ₃) = vRank σ₃ ∧
      Elementary (vRank σ₃) (graph (vRank σ₃) (app r₀)) ∧
      (∀ x, x ∈ vRank σ₃ → app (graph (vRank σ₃) (app r₀)) x = app r₀ x) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, _, _, hall⟩ :=
    oneExtendible_intI3_forces_VsigmaO_plus_nat_elem oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hall 3⟩

/-! ## Section 2: Theorem 2 — `r₀`-Fixed Measure Least-Element Exclusion & Dichotomy on `σ_O` -/

/-- **Theorem 2 (`no_1extendible_intI3_with_r0_fixed_measure_least_in_ketonen_orbit_interval`)**:
    For ANY `r₀`-fixed `U ∈ vRank H` (`U ⊆ pow σ_O`, `app r₀ U = U`), NO least ordinal
    `β₀ ∈ σ_O` with `β₀ ∈ U ∧ ∀ β ∈ β₀, β ∉ U` can lie in `[ρ ∅, σ_O)` (`⊢ False`)! -/
theorem no_1extendible_intI3_with_r0_fixed_measure_least_in_ketonen_orbit_interval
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
      ∀ U β₀, U ∈ vRank H → U ⊆ pow σ_O → app r₀ U = U →
        ρ ∅ ⊆ β₀ → β₀ ∈ σ_O → β₀ ∈ U → (∀ β, β ∈ β₀ → β ∉ U) → False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH,
    _, _, _, _, hσ_fix, hno_fix⟩ :=
    setup_w93 oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro U β₀ hUM _ hUfix hge hβ₀σ hβ₀U hmin
  have hβ₀M : β₀ ∈ vRank H := hTH _ hσVH β₀ hβ₀σ
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => i.2 ∈ i.1.2 ∧ i.2 ∈ i.1.1.2 ∧ ∀ β, β ∈ M → β ∈ i.2 → β ∉ i.1.1.2) :=
    UP.and (UP.mem .last UT.last.old)
      (UP.and (UP.mem .last UT.last.old.old)
        (UP.all (UP.imp (UP.mem .last UT.last.old)
          (UP.neg (UP.mem .last UT.last.old.old.old)))))
  have hres := (up_emb3_203
    (p := fun M U' σ' β' => β' ∈ σ' ∧ β' ∈ U' ∧ ∀ β, β ∈ M → β ∈ β' → β ∉ U')
    dp cH er₀ hUM hσVH hβ₀M).mp ⟨hβ₀σ, hβ₀U, fun β _ hβ => hmin β hβ⟩
  rw [hUfix, hσ_fix] at hres
  obtain ⟨hrβσ, hrβU, hrmin⟩ := hres
  have hfixβ : app (app p t₀) β₀ = β₀ := by
    rcases (oσ.mem hβ₀σ).trichotomy (oσ.mem hrβσ) with h | h | h
    · exact False.elim (hrmin β₀ hβ₀M h hβ₀U)
    · exact h.symm
    · exact False.elim (hmin _ h hrβU)
  exact hno_fix β₀ hge hβ₀σ hfixβ

/-- **Corollary 2b (`oneExtendible_intI3_r0_fixed_measure_on_sigmaO_dichotomy`)**:
    In pure `ZF`, for a single `1-ext(κ, H, p)` witness + `IsIntElem (vRank κ) q`,
    EVERY `r₀`-fixed `U ∈ vRank H` with `U ⊆ pow σ_O` satisfies EITHER:
    - `∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U`, OR
    - `∀ β, β ∈ σ_O → β ∉ U`. -/
theorem oneExtendible_intI3_r0_fixed_measure_on_sigmaO_dichotomy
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
      ∀ U, U ∈ vRank H → U ⊆ pow σ_O → app r₀ U = U →
        (∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U) ∨ (∀ β, β ∈ σ_O → β ∉ U) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH,
    oρ0, _, _, _, hσ_fix, hno_fix⟩ :=
    setup_w93 oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro U hUM _ hUfix
  by_cases hne : ∃ β, β ∈ un (repl (omega V)
      (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))) ∧ β ∈ U
  · left
    let σ_O := un (repl (omega V)
      (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))
    let S := sep σ_O (fun β => β ∈ U)
    have hSne : S ≠ ∅ := by
      obtain ⟨β, hβσ, hβU⟩ := hne
      exact neEmpty_of_mem ((mem_sep (by definable)).mpr ⟨hβσ, hβU⟩)
    obtain ⟨β₀, hβ₀S, hminS⟩ := foundation hSne
    obtain ⟨hβ₀σ, hβ₀U⟩ := (mem_sep (by definable)).mp hβ₀S
    have hmin : ∀ β, β ∈ β₀ → β ∉ U := fun β hβ hβU =>
      hminS β hβ ((mem_sep (by definable)).mpr ⟨oσ.1 β₀ hβ₀σ β hβ, hβU⟩)
    have hno_ge : app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) ∅) ⊆ β₀ → False :=
      fun hge => by
        have hβ₀M : β₀ ∈ vRank H := hTH _ hσVH β₀ hβ₀σ
        have dp : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => i.2 ∈ i.1.2 ∧ i.2 ∈ i.1.1.2 ∧ ∀ β, β ∈ M → β ∈ i.2 → β ∉ i.1.1.2) :=
          UP.and (UP.mem .last UT.last.old)
            (UP.and (UP.mem .last UT.last.old.old)
              (UP.all (UP.imp (UP.mem .last UT.last.old)
                (UP.neg (UP.mem .last UT.last.old.old.old)))))
        have hres := (up_emb3_203
          (p := fun M U' σ' β' => β' ∈ σ' ∧ β' ∈ U' ∧ ∀ β, β ∈ M → β ∈ β' → β ∉ U')
          dp cH er₀ hUM hσVH hβ₀M).mp ⟨hβ₀σ, hβ₀U, fun β _ hβ => hmin β hβ⟩
        rw [hUfix, hσ_fix] at hres
        obtain ⟨hrβσ, hrβU, hrmin⟩ := hres
        have hfixβ : app (app p t₀) β₀ = β₀ := by
          rcases (oσ.mem hβ₀σ).trichotomy (oσ.mem hrβσ) with h | h | h
          · exact False.elim (hrmin β₀ hβ₀M h hβ₀U)
          · exact h.symm
          · exact False.elim (hmin _ h hrβU)
        exact hno_fix β₀ hge hβ₀σ hfixβ
    rcases oρ0.trichotomy (oσ.mem hβ₀σ) with hlt | heq | hgt
    · exact (hno_ge fun x hx => (oσ.mem hβ₀σ).1 _ hlt x hx).elim
    · exact (hno_ge fun x hx => heq ▸ hx).elim
    · exact ⟨β₀, hgt, hβ₀U⟩
  · right
    intro β hβσ hβU
    exact hne ⟨β, hβσ, hβU⟩

/-! ## Section 3: Theorem 3 — No `r₀`-Fixed Self-Embedding on `V_{σ_O}` with First Moved Ordinal in `[ρ ∅, σ_O)` -/

/-- **Theorem 3 (`no_1extendible_intI3_with_r0_fixed_self_emb_on_VsigmaO_moving_first_in_interval`)**:
    For ANY `r₀`-fixed `e ∈ vRank H` with `IsFun e (vRank σ_O) (vRank σ_O)` and `app r₀ e = e`,
    NO least ordinal `δ ∈ σ_O` with `app e δ ≠ δ` (i.e. `CriticalAt e δ`) can lie in `[ρ ∅, σ_O)` (`⊢ False`)! -/
theorem no_1extendible_intI3_with_r0_fixed_self_emb_on_VsigmaO_moving_first_in_interval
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
      ∀ e δ, e ∈ vRank H → IsFun e (vRank σ_O) (vRank σ_O) → app r₀ e = e →
        ρ ∅ ⊆ δ → δ ∈ σ_O → CriticalAt e δ → False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH,
    _, _, _, _, hσ_fix, hno_fix⟩ :=
    setup_w93 oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro e δ heM heFun hefix hge hδσ hcrit
  have hδM : δ ∈ vRank H := hTH _ hσVH δ hδσ
  have hne : op δ δ ∉ e := fun hmem =>
    hcrit.2.1 (heFun.op_mem.mp hmem).2.symm
  have hfix_below : ∀ α, α ∈ vRank H → α ∈ δ → op α α ∈ e := fun α _ hαδ => by
    have hαVσ := ord_mem_vRank oσ (oσ.1 δ hδσ α hαδ)
    exact heFun.op_mem.mpr ⟨hαVσ, (hcrit.2.2 α hαδ).symm⟩
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => i.2 ∈ i.1.2 ∧ op i.2 i.2 ∉ i.1.1.2 ∧ ∀ α, α ∈ M → α ∈ i.2 → op α α ∈ i.1.1.2) :=
    UP.and (UP.mem .last UT.last.old)
      (UP.and (UP.neg (UP.opMem isVM_tr203 .last .last UT.last.old.old))
        (UP.all (UP.imp (UP.mem .last UT.last.old)
          (UP.opMem isVM_tr203 .last .last UT.last.old.old.old))))
  have hres := (up_emb3_203
    (p := fun M e' σ' δ' => δ' ∈ σ' ∧ op δ' δ' ∉ e' ∧ ∀ α, α ∈ M → α ∈ δ' → op α α ∈ e')
    dp cH er₀ heM hσVH hδM).mp ⟨hδσ, hne, hfix_below⟩
  rw [hefix, hσ_fix] at hres
  obtain ⟨hrδσ, hrne, hrfix_below⟩ := hres
  have hrδM : app (app p t₀) δ ∈ vRank H := hTH _ hσVH _ hrδσ
  have hfixδ : app (app p t₀) δ = δ := by
    rcases (oσ.mem hδσ).trichotomy (oσ.mem hrδσ) with h | h | h
    · exact False.elim (hne (hrfix_below δ hδM h))
    · exact h.symm
    · exact False.elim (hrne (hfix_below _ hrδM h))
  exact hno_fix δ hge hδσ hfixδ

end OneExtendibleTRAllNatVSigmaOAndMeasureCliff

/-! ## Section 4: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_forces_VsigmaO_plus_nat_elem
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
        app r₀ σ_O = σ_O ∧
        ρ ∅ ∈ σ_O ∧
        app r₀ (ρ ∅) = ρ (succ ∅) ∧
        ρ ∅ ∈ ρ (succ ∅) ∧
        ∀ n : Nat,
          Ord (iterSucc n σ_O) ∧
          iterSucc n σ_O ∈ H ∧
          app r₀ (iterSucc n σ_O) = iterSucc n σ_O ∧
          app r₀ (vRank (iterSucc n σ_O)) = vRank (iterSucc n σ_O) ∧
          Elementary (vRank (iterSucc n σ_O)) (graph (vRank (iterSucc n σ_O)) (app r₀)) ∧
          (∀ x, x ∈ vRank (iterSucc n σ_O) →
            app (graph (vRank (iterSucc n σ_O)) (app r₀)) x = app r₀ x) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_VsigmaO_plus_nat_elem oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_forces_VsigmaO_plus_three_elem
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
        let σ₃ := succ (succ (succ σ_O))
        Ord σ₃ ∧
        σ₃ ∈ H ∧
        app r₀ σ₃ = σ₃ ∧
        app r₀ (vRank σ₃) = vRank σ₃ ∧
        Elementary (vRank σ₃) (graph (vRank σ₃) (app r₀)) ∧
        (∀ x, x ∈ vRank σ₃ → app (graph (vRank σ₃) (app r₀)) x = app r₀ x) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_VsigmaO_plus_three_elem oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_measure_least_in_ketonen_orbit_interval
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
        ∀ U β₀, U ∈ vRank H → U ⊆ pow σ_O → app r₀ U = U →
          ρ ∅ ⊆ β₀ → β₀ ∈ σ_O → β₀ ∈ U → (∀ β, β ∈ β₀ → β ∉ U) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_measure_least_in_ketonen_orbit_interval oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_measure_on_sigmaO_dichotomy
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
        ∀ U, U ∈ vRank H → U ⊆ pow σ_O → app r₀ U = U →
          (∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U) ∨ (∀ β, β ∈ σ_O → β ∉ U) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_measure_on_sigmaO_dichotomy oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_self_emb_on_VsigmaO_moving_first_in_interval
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
        ∀ e δ, e ∈ vRank H → IsFun e (vRank σ_O) (vRank σ_O) → app r₀ e = e →
          ρ ∅ ⊆ δ → δ ∈ σ_O → CriticalAt e δ → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_self_emb_on_VsigmaO_moving_first_in_interval oκ oH ep cp hq cqc hcκ

end Bk
