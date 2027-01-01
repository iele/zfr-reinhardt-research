import OneExtendibleTRVSigmaOPlusOmegaAndNoFixedSeqCliff

/-!
# Pure-`ZF` Single `1-ext(κ, H, p)` Witness All-`k` `V_{σ_O + ω·k} ≺ V_{σ_O + ω·k}` & `r₀`-Fixed Countably Complete Ultrafilter Concentration Below `ρ ∅` Cliff
(`Wave 95 Gen-205`, `Track XXXIII`, `LW-623`)

46th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRVSigmaOOmegaMulNatAndUltrafilterCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

Building directly on Wave 94 (`OneExtendibleTRVSigmaOPlusOmegaAndNoFixedSeqCliff`):
From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`, and
`iterSigmaOPlusOmega k α := α + ω · k` (iterating `Bk.sigmaOPlusOmega` `k` times).

We prove in pure `ZF`:
1. **`oneExtendible_intI3_forces_VsigmaO_plus_omega_mul_nat_elem`** (Theorem 1):
   By induction on `k : Nat`, for **EVERY `k : Nat`**:
   - `Ord (iterSigmaOPlusOmega k σ_O)`,
   - `k > 0 → IsLimitOrd (iterSigmaOPlusOmega k σ_O)`,
   - `iterSigmaOPlusOmega k σ_O ∈ H`,
   - `app r₀ (iterSigmaOPlusOmega k σ_O) = iterSigmaOPlusOmega k σ_O`,
   - `app r₀ (vRank (iterSigmaOPlusOmega k σ_O)) = vRank (iterSigmaOPlusOmega k σ_O)`,
   - `Elementary (vRank (iterSigmaOPlusOmega k σ_O)) (graph (vRank (iterSigmaOPlusOmega k σ_O)) (app r₀))`,
   - pointwise agreement with `app r₀` on `vRank (iterSigmaOPlusOmega k σ_O)`.
2. **`no_1extendible_intI3_with_countably_complete_unbounded_filter_on_sigmaO`** (Theorem 2, `⊢ False`):
   For ANY family `U` on `σ_O` (not even needing `r₀`-fixedness!) such that
   `σ_O ∈ U`, `∀ β ∈ σ_O, β ∉ U`, and `U` is countably complete
   (`∀ f, IsFun f (omega V) (pow σ_O) → (∀ n ∈ omega V, app f n ∉ U) → un (repl (omega V) (app f)) ∉ U`),
   derive `False` by instantiating `f := graph (omega V) ρ`.
3. **`oneExtendible_intI3_r0_fixed_countably_complete_filter_concentrates_below_rho0`** (Theorem 3):
   Combining the `r₀`-fixed measure dichotomy on `σ_O` with Theorem 2, EVERY `r₀`-fixed
   countably complete family `U ∈ vRank H` (`U ⊆ pow σ_O`, `app r₀ U = U`, `σ_O ∈ U`)
   **MUST concentrate strictly below `ρ ∅`**: `∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U`!
   - Corollary **`no_1extendible_intI3_with_r0_fixed_countably_complete_filter_skipping_below_rho0`**
     (`⊢ False` if `∀ β ∈ ρ ∅, β ∉ U`).
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRVSigmaOOmegaMulNatAndUltrafilterCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Pure-`ZF` Iterated Transfinite Ordinal Sum `α + ω · k` -/

/-- Pure-`ZF` iterated transfinite ordinal sum `α + ω · k`, obtained by applying
    `Bk.sigmaOPlusOmega` `k` times starting from `α`. -/
def iterSigmaOPlusOmega : Nat → V → V
  | 0, α => α
  | k + 1, α => sigmaOPlusOmega (iterSigmaOPlusOmega k α)

private theorem omegaRec_succ_props_205 {α : V} (oα : Ord α) :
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

private theorem sigmaOPlusOmega_props_205 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmega α) ∧
    IsLimitOrd (sigmaOPlusOmega α) ∧
    α ∈ sigmaOPlusOmega α ∧
    (∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α succ) n) := by
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hp := omegaRec_succ_props_205 oα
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

private theorem isVM_tr205 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_205 {p : V → V → Prop}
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

private theorem up_emb2_205 {p : V → V → V → Prop}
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

private theorem up_emb3_205 {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_205 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f) (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have dpMem : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => op i.1.1.2 i.1.2 ∈ i.2) :=
    UP.opMem isVM_tr205 UT.last.old.old UT.last.old .last
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_205 (p := fun _ a b c => op a b ∈ c) dpMem cH er hx hy hf).mp hmem
  have dpU : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
    UP.all (UP.imp (UP.opMem isVM_tr205 UT.last.old.old .last UT.last.old.old.old)
      (UP.eq .last UT.last.old))
  have h2 := (up_emb3_205 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
    dpU cH er hf hx hy).mp huniq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_fixes_empty_205 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_205 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_205 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_205 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_205 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_205 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_205 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_205 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_205 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_205 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_205 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr205 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_205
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

private def swapTop2_205 : {ι : Type} → Option (Option ι) → Option (Option ι)
  | _, none => some none
  | _, some none => none
  | _, some (some i) => some (some i)

private def Formula.rel2_205 : {ι : Type} → Formula ι → Formula (Option ι)
  | _, .mem a b => .mem (some a) (some b)
  | _, .eq a b => .eq (some a) (some b)
  | _, .neg φ => .neg φ.rel2_205
  | _, .and φ ψ => .and φ.rel2_205 ψ.rel2_205
  | _, .all φ => .all (.imp (.mem none (some none)) (φ.rel2_205.ren swapTop2_205))

private theorem sat_ren_local_205 {M : V} {α β : Type} (φ : Formula α)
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

private theorem Formula.sat_rel2_205 {M N : V} (hM : TransSet M) (hMN : M ∈ N) (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.rel2_205.sat N (extendEnv v M) ↔ φ.sat M v)
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel2_205 hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel2_205 hM hMN hN φ v hv) (Formula.sat_rel2_205 hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel2_205, Formula.sat, Formula.sat_imp]
      constructor
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := (sat_ren_local_205 (M := N) φ.rel2_205 swapTop2_205
          (extendEnv (extendEnv v M) x)).mp (h x hxN hxM)
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_205) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel2_205 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mp h1
      · intro h x _ hxM
        refine (sat_ren_local_205 (M := N) φ.rel2_205 swapTop2_205
          (extendEnv (extendEnv v M) x)).mpr ?_
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_205) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel2_205 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mpr (h x hxM)

private theorem elementary_restrict_fixed_rank_205 {H r lam : V}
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
    have h1 := (up_emb2_205 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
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
    have hL := Formula.sat_rel2_205 (trans_vRank olam) hVlamM hM φ v hv
    have hv' : ∀ i, app r' (v i) ∈ vRank lam := fun i => hr'_fun.app (hv i)
    have hR := Formula.sat_rel2_205 (trans_vRank olam) hVlamM hM φ (fun i => app r' (v i)) hv'
    have hvM : ∀ i, extendEnv v (vRank lam) i ∈ vRank H := fun
      | none => hVlamM
      | some i => hM _ hVlamM _ (hv i)
    have hmid := er.2 φ.rel2_205 (extendEnv v (vRank lam)) hvM
    have heq : (fun i => app r (extendEnv v (vRank lam) i)) =
        extendEnv (fun i => app r' (v i)) (vRank lam) := by
      funext i; cases i with
      | none => exact hr_Vlam
      | some j => exact (happ (v j) (hv j)).symm
    rw [heq] at hmid
    exact hL.symm.trans (hmid.trans hR)
  exact ⟨⟨hr'_fun, helem⟩, happ, hr_Vlam⟩

private theorem r0_fixes_no_ord_in_interval_205 {H r₀ κ : V} {ρ : V → V}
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
    have hpres := (up_emb2_205
      (p := fun M a b => ∀ z, z ∈ M → z ∈ a → z ∈ b)
      (UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.mem .last UT.last.old)))
      cH er₀ hρkM hαM).mp (fun z _ hz => ih z hz)
    rw [hρ_shift k hk, hfix] at hpres
    intro z hz
    exact hpres z (hM _ (hM _ hKSM _ (hρ_KS (succ k) (succ_mem_omega hk))) z hz) hz
  obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
  exact mem_not_self α (hρ_sub n hn α hαn)

/-! ## Section 2: `1-ext(κ, H, p)` Closure of `H` Under `α ↦ α + ω` & Single Step Lemma -/

private theorem up_mem_vRank_limit_205 {σ a b : V}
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

private theorem op_mem_vRank_limit_205 {σ a b : V}
    (oσ : Ord σ) (hsucc : ∀ α, α ∈ σ → succ α ∈ σ)
    (ha : a ∈ vRank σ) (hb : b ∈ vRank σ) : op a b ∈ vRank σ :=
  up_mem_vRank_limit_205 oσ hsucc
    (up_mem_vRank_limit_205 oσ hsucc ha ha)
    (up_mem_vRank_limit_205 oσ hsucc ha hb)

/-- From a single `1-ext(κ, H, p)` witness, `∀ α ∈ H, sigmaOPlusOmega α ∈ H`. -/
private theorem oneExtendible_target_closed_plus_omega_205 {κ H p : V}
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
    have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_205 oα
    have hsub_κ : sigmaOPlusOmega α ⊆ κ := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
      exact oκ.1 _ (hmem_κ n hn) x hxn
    rcases oSO.trichotomy oκ with hlt | heq | hgt
    · exact hlt
    · exfalso
      let s := graph (omega V) (app seq)
      have hs_sub : s ⊆ vRank κ := fun z hz => by
        obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
        exact op_mem_vRank_limit_205 oκ cκ.limit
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
        UP.ball isVM_tr205 UT.last.old.old
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
            (UP.ex (UP.and (UP.opMem isVM_tr205 UT.last.old .last UT.last.old.old.old)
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
          UP.all (UP.imp (UP.opMem isVM_tr205 UT.last.old.old .last UT.last.old.old.old)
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
        ∀ x, x ∈ μ → ∃ y, y ∈ vRank (succ κ) ∧ y ∈ μ ∧ x ∈ y := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    have ⟨_, hlimSO, hαSO, _⟩ := sigmaOPlusOmega_props_205 oα
    have hSOκ : sigmaOPlusOmega α ∈ κ := hκ_cl α hακ
    refine ⟨sigmaOPlusOmega α, ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hSOκ),
      hSOκ, hαSO, fun x hx => ?_⟩
    exact ⟨succ x, ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ)
        (oκ.mem_trans hSOκ (hlimSO.2.2 x hx))),
      hlimSO.2.2 x hx, self_mem_succ x⟩
  have dpPush : UP IsVModel (Ctx.nil V).more
      (fun M i => ∀ α, α ∈ i.2 →
        ∃ μ, μ ∈ M ∧ μ ∈ i.2 ∧ α ∈ μ ∧
          ∀ x, x ∈ μ → ∃ y, y ∈ M ∧ y ∈ μ ∧ x ∈ y) :=
    UP.ball isVM_tr205 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.mem UT.last.old .last)
          (UP.ball isVM_tr205 .last
            (UP.ex (UP.and (UP.mem .last UT.last.old.old) (UP.mem UT.last.old .last)))))))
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
  obtain ⟨μ, hμVH, hμH, hαμ, hμlim⟩ := hpush_tgt α hαH
  have oμ : Ord μ := oH.mem hμH
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hseq_μ : ∀ n, n ∈ omega V → app seq n ∈ μ :=
    omega_induction (fun n => app seq n ∈ μ) (by definable)
      (by rw [h0]; exact hαμ)
      (fun n hn ih => by
        rw [hs n hn]
        obtain ⟨y, _, hyμ, hxy⟩ := hμlim (app seq n) ih
        have hsub : succ (app seq n) ⊆ y := fun t ht => by
          rcases mem_succ.mp ht with ht | rfl
          · exact (oμ.mem hyμ).1 _ hxy t ht
          · exact hxy
        rcases (oμ.mem ih).succ.trichotomy (oμ.mem hyμ) with hlt | heq | hgt
        · exact oμ.1 y hyμ _ hlt
        · exact heq ▸ hyμ
        · exact (mem_not_self _ (hsub _ hgt)).elim)
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_205 oα
  have hsub_μ : sigmaOPlusOmega α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oμ.1 _ (hseq_μ n hn) x hxn
  rcases oSO.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 μ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

/-- Single induction step: if `α ∈ H` is an ordinal fixed by `r`, then `sigmaOPlusOmega α`
    is a limit ordinal strictly above `α`, belongs to `H`, is fixed by `r`, and
    `vRank (sigmaOPlusOmega α)` is fixed by `r` with elementary restriction `graph ... (app r)`. -/
private theorem step_sigmaOPlusOmega_elem_205 {H r α : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hcl_H : ∀ β, β ∈ H → sigmaOPlusOmega β ∈ H)
    (oα : Ord α) (hαH : α ∈ H) (hα_fix : app r α = α) :
    let α' := sigmaOPlusOmega α
    Ord α' ∧ IsLimitOrd α' ∧ α ∈ α' ∧ α' ∈ H ∧ app r α' = α' ∧
    app r (vRank α') = vRank α' ∧
    Elementary (vRank α') (graph (vRank α') (app r)) ∧
    (∀ x, x ∈ vRank α' → app (graph (vRank α') (app r)) x = app r x) := by
  intro α'
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have ⟨oα', hlimα', hα_in_α', hα'_iff⟩ := sigmaOPlusOmega_props_205 oα
  have hα'H : α' ∈ H := hcl_H α hαH
  have hα'VH : α' ∈ vRank H := ord_mem_vRank oH hα'H
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hseq_mem_α' : ∀ n, n ∈ omega V → app seq n ∈ α' := fun n hn =>
    (hα'_iff (app seq n)).mpr ⟨succ n, succ_mem_omega hn, (omegaRec_succ_props_205 oα n hn).2.2⟩
  have hseq_fix : ∀ n, n ∈ omega V → app r (app seq n) = app seq n :=
    omega_induction (fun n => app r (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hα_fix)
      (fun n hn ih => by
        have hnM : app seq n ∈ vRank H := hTH _ hα'VH _ (hseq_mem_α' n hn)
        have hsnM : app seq (succ n) ∈ vRank H :=
          hTH _ hα'VH _ (hseq_mem_α' (succ n) (succ_mem_omega hn))
        rw [hs n hn] at hsnM ⊢
        rw [elem_fixes_succ_205 cH er hnM hsnM, ih])
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_205 cH er
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) α' :=
    isFun_graph (by definable) hseq_mem_α'
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hα'VH) _ (mem_funcs.mpr hg_fun)
  have hα'_fix : app r α' = α' := by
    have hfwd_src : ∀ β, β ∈ α' →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧
          ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ β ∈ y := by
      intro β hβ
      obtain ⟨n, hn, hβn⟩ := (hα'_iff β).mp hβ
      exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hα'VH _ (hseq_mem_α' n hn),
        hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hβn⟩
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ β, β ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
      UP.ball isVM_tr205 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr205 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_205
      (p := fun M w' g' σ' => ∀ β, β ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
      dpFwd cH er hwM hgM hα'VH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hsnM : app seq n ∈ vRank H := hTH _ hα'VH _ (hseq_mem_α' n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r (graph (omega V) (app seq)) →
          z = app r (app seq n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr205 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_205
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er hgM hnM hsnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
        rwa [elem_fixes_mem_omega_205 cH er n hn] at h
      have hyeq : y = app seq n := (huniq y hyM hony).trans (hseq_fix n hn)
      exact (hα'_iff β).mpr ⟨n, hn, hyeq ▸ hβy⟩
    · obtain ⟨n, hn, hβn⟩ := (hα'_iff β).mp hβ
      have hsnM : app seq n ∈ vRank H := hTH _ hα'VH _ (hseq_mem_α' n hn)
      have hsub : app seq n ⊆ α' := fun γ hγ => (hα'_iff γ).mpr ⟨n, hn, hγ⟩
      have hsub_r : app r (app seq n) ⊆ app r α' :=
        (up_emb2_205 (UP.isSubM UT.last.old .last) cH er hsnM hα'VH).mp
          ((isSubM_iff hTH hsnM).mpr hsub)
        |> (isSubM_iff hTH (er.1.app hsnM)).mp
      rw [hseq_fix n hn] at hsub_r
      exact hsub_r β hβn
  obtain ⟨eα', happα', hVα'_fix⟩ := elementary_restrict_fixed_rank_205 cH er oα' hα'H hα'_fix
  exact ⟨oα', hlimα', hα_in_α', hα'H, hα'_fix, hVα'_fix, eα', happα'⟩

/-! ## Section 3: Shared Single-Witness Setup -/

private theorem setup_w95 {κ H p q c : V}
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
      (∀ n, n ∈ omega V → ρ n ∈ σ_O) ∧
      (∀ β, β ∈ σ_O ↔ ∃ n, n ∈ omega V ∧ β ∈ ρ n) ∧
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
    have h := elem_app_eq_205 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_205 cH er₀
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
      UP.ball isVM_tr205 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr205 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_205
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
          UP.all (UP.imp (UP.opMem isVM_tr205 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_205
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_205 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_205 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  have hno_fix : ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False :=
    r0_fixes_no_ord_in_interval_205 dρ cH er₀ oKS hKSH hρ_KS hρ_shift
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, hσ_ord, hσH, hσVH,
    hρ_ord ∅ empty_mem_omega, hρ_mem_σ, hσ_iff, hσ_fix, hno_fix⟩

/-! ## Section 4: Theorem 1 — All-`k` `V_{σ_O + ω·k} ≺ V_{σ_O + ω·k}` -/

/-- **Theorem 1 (`oneExtendible_intI3_forces_VsigmaO_plus_omega_mul_nat_elem`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    by induction on `k : Nat`, for **EVERY `k : Nat`**, let
    `σ_k := iterSigmaOPlusOmega k σ_O` (i.e., `σ_O + ω · k`). Then:
    - `Ord σ_k`,
    - `k > 0 → IsLimitOrd σ_k`,
    - `σ_k ∈ H`,
    - `app r₀ σ_k = σ_k`,
    - `app r₀ (vRank σ_k) = vRank σ_k`,
    - `Elementary (vRank σ_k) (graph (vRank σ_k) (app r₀))`,
    - pointwise agreement with `app r₀` on `vRank σ_k`! -/
theorem oneExtendible_intI3_forces_VsigmaO_plus_omega_mul_nat_elem {κ H p q c : V}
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
      ∀ k : Nat,
        let σ_k : V := iterSigmaOPlusOmega k σ_O
        Ord σ_k ∧
        (k > 0 → IsLimitOrd σ_k) ∧
        σ_k ∈ H ∧
        app r₀ σ_k = σ_k ∧
        app r₀ (vRank σ_k) = vRank σ_k ∧
        Elementary (vRank σ_k) (graph (vRank σ_k) (app r₀)) ∧
        (∀ x, x ∈ vRank σ_k →
          app (graph (vRank σ_k) (app r₀)) x = app r₀ x) := by
  have hcl_H : ∀ α, α ∈ H → sigmaOPlusOmega α ∈ H :=
    oneExtendible_target_closed_plus_omega_205 oκ oH ep cp
  obtain ⟨_, _, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, oσ, hσH, hσ_fix, hρ0_mem, hρ0_shift, hρ0_asc,
    _, _, _, _, _, _, _, _⟩ :=
    oneExtendible_intI3_forces_VsigmaO_plus_omega_elem oκ oH ep cp hq cqc hcκ
  have er₀ : Elementary (vRank H) (app p t₀) := oneExtendible_push_elementary oκ oH ep cp et₀
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, oσ, hσH, hσ_fix, hρ0_mem, hρ0_shift, hρ0_asc, ?_⟩
  dsimp only
  intro k
  induction k with
  | zero =>
    obtain ⟨eσ, happσ, hVσ_fix⟩ := elementary_restrict_fixed_rank_205 cH er₀ oσ hσH hσ_fix
    exact ⟨oσ, fun h => (Nat.not_lt_zero 0 h).elim, hσH, hσ_fix, hVσ_fix, eσ, happσ⟩
  | succ k ih =>
    obtain ⟨oσk, _, hσkH, hσk_fix, _, _, _⟩ := ih
    obtain ⟨oσ', hlimσ', _, hσ'H, hσ'_fix, hVσ'_fix, eσ', happσ'⟩ :=
      step_sigmaOPlusOmega_elem_205 cH er₀ hcl_H oσk hσkH hσk_fix
    exact ⟨oσ', fun _ => hlimσ', hσ'H, hσ'_fix, hVσ'_fix, eσ', happσ'⟩

/-! ## Section 5: Theorem 2 — No Countably Complete Unbounded Filter on `σ_O` -/

/-- **Theorem 2 (`no_1extendible_intI3_with_countably_complete_unbounded_filter_on_sigmaO`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    NO family `U` on `σ_O` (not even needing `r₀`-fixedness!) can simultaneously satisfy:
    - `σ_O ∈ U`,
    - `∀ β, β ∈ σ_O → β ∉ U` (unbounded on `σ_O`),
    - countable completeness:
      `∀ f, IsFun f (omega V) (pow σ_O) → (∀ n ∈ omega V, app f n ∉ U) → un (repl (omega V) (app f)) ∉ U`. -/
theorem no_1extendible_intI3_with_countably_complete_unbounded_filter_on_sigmaO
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
      ∀ U : V, σ_O ∈ U →
        (∀ β, β ∈ σ_O → β ∉ U) →
        (∀ f, IsFun f (omega V) (pow σ_O) →
          (∀ n, n ∈ omega V → app f n ∉ U) →
          un (repl (omega V) (app f)) ∉ U) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, _, oσ, _, _, _, hρ_mem_σ, hσ_iff, _, _⟩ :=
    setup_w95 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  let ρ : V → V := fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)
  let σ_O : V := un (repl (omega V) ρ)
  have dρ : T₁ ρ := by unfold ρ; definable
  intro U hσU hunb hcc
  let f := graph (omega V) ρ
  have hf_fun : IsFun f (omega V) (pow σ_O) :=
    isFun_graph dρ (fun n hn => mem_pow.mpr (oσ.1 (ρ n) (hρ_mem_σ n hn)))
  have hfn_not_U : ∀ n, n ∈ omega V → app f n ∉ U := fun n hn => by
    rw [app_graph dρ hn]
    exact hunb (ρ n) (hρ_mem_σ n hn)
  have hun_eq : un (repl (omega V) (app f)) = σ_O := by
    refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨s, hs, hxs⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hs
      rw [app_graph dρ hn] at hxs
      exact (hσ_iff x).mpr ⟨n, hn, hxs⟩
    · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
      refine mem_un.mpr ⟨app f n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, ?_⟩
      rwa [app_graph dρ hn]
  have hnot := hcc f hf_fun hfn_not_U
  rw [hun_eq] at hnot
  exact hnot hσU

/-! ## Section 6: Theorem 3 — `r₀`-Fixed Countably Complete Filter Concentrates Below `ρ ∅` -/

/-- **Theorem 3 (`oneExtendible_intI3_r0_fixed_countably_complete_filter_concentrates_below_rho0`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    EVERY `r₀`-fixed countably complete family `U ∈ vRank H` (`U ⊆ pow σ_O`, `app r₀ U = U`,
    `σ_O ∈ U`) **MUST concentrate strictly below `ρ ∅`**: `∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U`! -/
theorem oneExtendible_intI3_r0_fixed_countably_complete_filter_concentrates_below_rho0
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
        σ_O ∈ U →
        (∀ f, IsFun f (omega V) (pow σ_O) →
          (∀ n, n ∈ omega V → app f n ∉ U) →
          un (repl (omega V) (app f)) ∉ U) →
        ∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH, oρ0,
    hρ_mem_σ, hσ_iff, hσ_fix, hno_fix⟩ :=
    setup_w95 oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  let ρ : V → V := fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)
  let σ_O : V := un (repl (omega V) ρ)
  have dρ : T₁ ρ := by unfold ρ; definable
  intro U hUM _ hUfix hσU hcc
  -- Step 1: By countable completeness and σ_O ∈ U, U must contain some ordinal β ∈ σ_O.
  have hne : ∃ β, β ∈ σ_O ∧ β ∈ U :=
    Classical.byContradiction fun hall => by
      have hunb : ∀ β, β ∈ σ_O → β ∉ U := fun β hβ hβU => hall ⟨β, hβ, hβU⟩
      let f := graph (omega V) ρ
      have hf_fun : IsFun f (omega V) (pow σ_O) :=
        isFun_graph dρ (fun n hn => mem_pow.mpr (oσ.1 (ρ n) (hρ_mem_σ n hn)))
      have hfn_not_U : ∀ n, n ∈ omega V → app f n ∉ U := fun n hn => by
        rw [app_graph dρ hn]
        exact hunb (ρ n) (hρ_mem_σ n hn)
      have hun_eq : un (repl (omega V) (app f)) = σ_O := by
        refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
        · obtain ⟨s, hs, hxs⟩ := mem_un.mp hx
          obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hs
          rw [app_graph dρ hn] at hxs
          exact (hσ_iff x).mpr ⟨n, hn, hxs⟩
        · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
          refine mem_un.mpr ⟨app f n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, ?_⟩
          rwa [app_graph dρ hn]
      have hnot := hcc f hf_fun hfn_not_U
      rw [hun_eq] at hnot
      exact hnot hσU
  -- Step 2: By r₀-fixed measure dichotomy, the least β₀ ∈ σ_O ∩ U cannot lie in [ρ ∅, σ_O).
  let S := sep σ_O (fun β => β ∈ U)
  have hSne : S ≠ ∅ := by
    obtain ⟨β, hβσ, hβU⟩ := hne
    exact neEmpty_of_mem ((mem_sep (by definable)).mpr ⟨hβσ, hβU⟩)
  obtain ⟨β₀, hβ₀S, hminS⟩ := foundation hSne
  obtain ⟨hβ₀σ, hβ₀U⟩ := (mem_sep (by definable)).mp hβ₀S
  have hmin : ∀ β, β ∈ β₀ → β ∉ U := fun β hβ hβU =>
    hminS β hβ ((mem_sep (by definable)).mpr ⟨oσ.1 β₀ hβ₀σ β hβ, hβU⟩)
  have hno_ge : ρ ∅ ⊆ β₀ → False := fun hge => by
    have hβ₀M : β₀ ∈ vRank H := hTH _ hσVH β₀ hβ₀σ
    have dp : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => i.2 ∈ i.1.2 ∧ i.2 ∈ i.1.1.2 ∧ ∀ β, β ∈ M → β ∈ i.2 → β ∉ i.1.1.2) :=
      UP.and (UP.mem .last UT.last.old)
        (UP.and (UP.mem .last UT.last.old.old)
          (UP.all (UP.imp (UP.mem .last UT.last.old)
            (UP.neg (UP.mem .last UT.last.old.old.old)))))
    have hres := (up_emb3_205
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

/-- **Corollary 3b (`no_1extendible_intI3_with_r0_fixed_countably_complete_filter_skipping_below_rho0`)**:
    In pure `ZF`, NO `r₀`-fixed countably complete family `U ∈ vRank H` (`U ⊆ pow σ_O`,
    `app r₀ U = U`, `σ_O ∈ U`) can skip all ordinals strictly below `ρ ∅` (`⊢ False`)! -/
theorem no_1extendible_intI3_with_r0_fixed_countably_complete_filter_skipping_below_rho0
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
        σ_O ∈ U →
        (∀ f, IsFun f (omega V) (pow σ_O) →
          (∀ n, n ∈ omega V → app f n ∉ U) →
          un (repl (omega V) (app f)) ∉ U) →
        (∀ β, β ∈ ρ ∅ → β ∉ U) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hconc⟩ :=
    oneExtendible_intI3_r0_fixed_countably_complete_filter_concentrates_below_rho0
      oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro U hUM hUsub hUfix hσU hcc hskip
  obtain ⟨β₀, hβ₀ρ, hβ₀U⟩ := hconc U hUM hUsub hUfix hσU hcc
  exact hskip β₀ hβ₀ρ hβ₀U

end OneExtendibleTRVSigmaOOmegaMulNatAndUltrafilterCliff

/-! ## Section 7: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_forces_VsigmaO_plus_omega_mul_nat_elem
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
        ∀ k : Nat,
          let σ_k : V := iterSigmaOPlusOmega k σ_O
          Ord σ_k ∧
          (k > 0 → IsLimitOrd σ_k) ∧
          σ_k ∈ H ∧
          app r₀ σ_k = σ_k ∧
          app r₀ (vRank σ_k) = vRank σ_k ∧
          Elementary (vRank σ_k) (graph (vRank σ_k) (app r₀)) ∧
          (∀ x, x ∈ vRank σ_k →
            app (graph (vRank σ_k) (app r₀)) x = app r₀ x) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_VsigmaO_plus_omega_mul_nat_elem oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_countably_complete_unbounded_filter_on_sigmaO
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
        ∀ U : V, σ_O ∈ U →
          (∀ β, β ∈ σ_O → β ∉ U) →
          (∀ f, IsFun f (omega V) (pow σ_O) →
            (∀ n, n ∈ omega V → app f n ∉ U) →
            un (repl (omega V) (app f)) ∉ U) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_countably_complete_unbounded_filter_on_sigmaO oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_countably_complete_filter_concentrates_below_rho0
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
          σ_O ∈ U →
          (∀ f, IsFun f (omega V) (pow σ_O) →
            (∀ n, n ∈ omega V → app f n ∉ U) →
            un (repl (omega V) (app f)) ∉ U) →
          ∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_countably_complete_filter_concentrates_below_rho0
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_countably_complete_filter_skipping_below_rho0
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
          σ_O ∈ U →
          (∀ f, IsFun f (omega V) (pow σ_O) →
            (∀ n, n ∈ omega V → app f n ∉ U) →
            un (repl (omega V) (app f)) ∉ U) →
          (∀ β, β ∈ ρ ∅ → β ∉ U) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_countably_complete_filter_skipping_below_rho0
      oκ oH ep cp hq cqc hcκ

end
end Bk
