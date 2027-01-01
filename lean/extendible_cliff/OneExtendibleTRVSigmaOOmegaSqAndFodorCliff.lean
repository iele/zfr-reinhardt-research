import OneExtendibleTRVSigmaOOmegaMulNatAndUltrafilterCliff

/-!
# Pure-`ZF` Single `1-ext(κ, H, p)` Witness `V_{σ_O + ω²} ≺ V_{σ_O + ω²}` & Unconditional Fodor/Normal Filter Refutation on `σ_O` via Ketonen-Orbit Regressive Map Cliff
(`Wave 96 Gen-206`, `Track XXXIV`, `LW-626`)

47th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRVSigmaOOmegaSqAndFodorCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

Building directly on Wave 95 (`OneExtendibleTRVSigmaOOmegaMulNatAndUltrafilterCliff`):
From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`, and
`sigmaOPlusOmegaSq α := un (repl (omega V) (app (omegaRec α sigmaOPlusOmega)))`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_forces_VsigmaO_plus_omega_sq_elem`** (Theorem 1):
   - `Ord (sigmaOPlusOmegaSq σ_O)`,
   - `IsLimitOrd (sigmaOPlusOmegaSq σ_O)`,
   - `sigmaOPlusOmegaSq σ_O ∈ H`,
   - `app r₀ (sigmaOPlusOmegaSq σ_O) = sigmaOPlusOmegaSq σ_O`,
   - `app r₀ (vRank (sigmaOPlusOmegaSq σ_O)) = vRank (sigmaOPlusOmegaSq σ_O)`,
   - `Elementary (vRank (sigmaOPlusOmegaSq σ_O)) (graph (vRank (sigmaOPlusOmegaSq σ_O)) (app r₀))`,
   - pointwise agreement with `app r₀` on `vRank (sigmaOPlusOmegaSq σ_O)`.
2. **`no_1extendible_intI3_with_unbounded_fodor_filter_on_sigmaO`** (Theorem 2, `⊢ False`):
   Constructs the explicit Ketonen-orbit regressive index function `g : σ_O → σ_O`
   (`g ∈ vRank (succ σ_O)`) mapping `α ∈ ρ ∅` to `∅` and `α ∈ σ_O \ ρ ∅` to the least
   `n ∈ ω` with `α ∈ ρ (succ n)` (using `ω ∈ ρ ∅` so `g(α) ∈ α` strictly on all nonzero
   `α ∈ σ_O`). Every fiber `{α ∈ σ_O | app g α = β}` is bounded below `ρ (succ β)` (or `ρ ∅`).
   Hence NO upward-closed unbounded family `U ⊆ pow σ_O` (NO `r₀`-fixedness needed!) can
   satisfy the Fodor/normality property.
3. **`oneExtendible_intI3_r0_fixed_fodor_filter_concentrates_below_rho0`** (Theorem 3):
   Combining Theorem 2 with the `r₀`-fixed measure dichotomy on `σ_O`, EVERY `r₀`-fixed
   upward-closed Fodor/normal family `U ∈ vRank H` (`U ⊆ pow σ_O`, `app r₀ U = U`)
   **MUST concentrate strictly below `ρ ∅`**: `∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U`!
   - Corollary **`no_1extendible_intI3_with_r0_fixed_fodor_filter_skipping_below_rho0`**
     (`⊢ False` if `∀ β ∈ ρ ∅, β ∉ U`).
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRVSigmaOOmegaSqAndFodorCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Pure-`ZF` Transfinite Ordinal Sum `α + ω²` -/

/-- Pure-`ZF` transfinite ordinal sum `α + ω² = ⋃_{n ∈ ω} (α + ω·n)`. -/
def sigmaOPlusOmegaSq (α : V) : V :=
  un (repl (omega V) (app (omegaRec α sigmaOPlusOmega)))

private theorem omegaRec_succ_props_206 {α : V} (oα : Ord α) :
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
      hs (succ n) (succ_mem_omega hn)
    refine ⟨hsn ▸ ih.1.succ,
      fun x hx => by
        rw [hsn]
        exact mem_succ.mpr (Or.inl (ih.2.1 x hx)),
      by rw [hssn]; exact self_mem_succ _⟩

private theorem sigmaOPlusOmega_props_206 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmega α) ∧
    IsLimitOrd (sigmaOPlusOmega α) ∧
    α ∈ sigmaOPlusOmega α ∧
    (∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α succ) n) := by
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hp := omegaRec_succ_props_206 oα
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

private theorem sigmaOPlusOmega_def_206 : T₁ (sigmaOPlusOmega (V := V)) := by
  unfold sigmaOPlusOmega; definable

private theorem omegaRec_sigmaOPlusOmega_props_206 {α : V} (oα : Ord α) :
    ∀ n, n ∈ omega V →
      Ord (app (omegaRec α sigmaOPlusOmega) n) ∧
      α ⊆ app (omegaRec α sigmaOPlusOmega) n ∧
      app (omegaRec α sigmaOPlusOmega) n ∈ app (omegaRec α sigmaOPlusOmega) (succ n) := by
  let seq := omegaRec α sigmaOPlusOmega
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_206
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  refine omega_induction
    (fun n => Ord (app seq n) ∧ α ⊆ app seq n ∧ app seq n ∈ app seq (succ n))
    (by definable) ?_ ?_
  · rw [h0, hs ∅ empty_mem_omega, h0]
    exact ⟨oα, fun _ hx => hx, (sigmaOPlusOmega_props_206 oα).2.2.1⟩
  · intro n hn ih
    have hsn : app seq (succ n) = sigmaOPlusOmega (app seq n) := hs n hn
    have hssn : app seq (succ (succ n)) = sigmaOPlusOmega (app seq (succ n)) :=
      hs (succ n) (succ_mem_omega hn)
    have hp := sigmaOPlusOmega_props_206 ih.1
    refine ⟨hsn ▸ hp.1,
      fun x hx => by
        rw [hsn]
        exact hp.1.1 _ hp.2.2.1 x (ih.2.1 x hx),
      by
        rw [hssn]
        exact (sigmaOPlusOmega_props_206 (hsn ▸ hp.1)).2.2.1⟩

private theorem sigmaOPlusOmegaSq_props_206 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmegaSq α) ∧
    IsLimitOrd (sigmaOPlusOmegaSq α) ∧
    α ∈ sigmaOPlusOmegaSq α ∧
    (∀ x, x ∈ sigmaOPlusOmegaSq α ↔
      ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α sigmaOPlusOmega) n) := by
  let seq := omegaRec α sigmaOPlusOmega
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_206
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hp := omegaRec_sigmaOPlusOmega_props_206 oα
  have hiff : ∀ x, x ∈ sigmaOPlusOmegaSq α ↔ ∃ n, n ∈ omega V ∧ x ∈ app seq n := fun x => by
    unfold sigmaOPlusOmegaSq
    constructor
    · intro h
      obtain ⟨u, hu, hxu⟩ := mem_un.mp h
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
      exact ⟨n, hn, hxu⟩
    · rintro ⟨n, hn, hxn⟩
      exact mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hxn⟩
  have hord : Ord (sigmaOPlusOmegaSq α) := by
    refine ord_un_of_ord_members fun y hy => ?_
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
    exact (hp n hn).1
  have hα_mem : α ∈ sigmaOPlusOmegaSq α :=
    (hiff α).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, by
      rw [hs ∅ empty_mem_omega, h0]; exact (sigmaOPlusOmega_props_206 oα).2.2.1⟩
  have h0_mem : (∅ : V) ∈ sigmaOPlusOmegaSq α := by
    rcases (ord_empty.trichotomy oα) with hlt | heq | hgt
    · exact hord.mem_trans hα_mem hlt
    · exact heq ▸ hα_mem
    · exact (ZF.empty_ax α hgt).elim
  have hsucc_mem : ∀ x, x ∈ sigmaOPlusOmegaSq α → succ x ∈ sigmaOPlusOmegaSq α := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
    refine (hiff (succ x)).mpr ⟨succ n, succ_mem_omega hn, ?_⟩
    rw [hs n hn]
    have hsp := sigmaOPlusOmega_props_206 (hp n hn).1
    exact hsp.2.1.2.2 x (hsp.1.1 _ hsp.2.2.1 x hxn)
  exact ⟨hord, ⟨hord, h0_mem, hsucc_mem⟩, hα_mem, hiff⟩

/-! ## Section 1: Local Elementarity & Restriction Helpers -/

private theorem isVM_tr206 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_206 {p : V → V → Prop}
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

private theorem up_emb2_206 {p : V → V → V → Prop}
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

private theorem up_emb3_206 {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_206 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f) (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have dpMem : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => op i.1.1.2 i.1.2 ∈ i.2) :=
    UP.opMem isVM_tr206 UT.last.old.old UT.last.old .last
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_206 (p := fun _ a b c => op a b ∈ c) dpMem cH er hx hy hf).mp hmem
  have dpU : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
    UP.all (UP.imp (UP.opMem isVM_tr206 UT.last.old.old .last UT.last.old.old.old)
      (UP.eq .last UT.last.old))
  have h2 := (up_emb3_206 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
    dpU cH er hf hx hy).mp huniq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_fixes_empty_206 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_206 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_206 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_206 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_206 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_206 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_206 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_206 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_206 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_206 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_206 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr206 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_206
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

private def swapTop2_206 : {ι : Type} → Option (Option ι) → Option (Option ι)
  | _, none => some none
  | _, some none => none
  | _, some (some i) => some (some i)

private def Formula.rel2_206 : {ι : Type} → Formula ι → Formula (Option ι)
  | _, .mem a b => .mem (some a) (some b)
  | _, .eq a b => .eq (some a) (some b)
  | _, .neg φ => .neg φ.rel2_206
  | _, .and φ ψ => .and φ.rel2_206 ψ.rel2_206
  | _, .all φ => .all (.imp (.mem none (some none)) (φ.rel2_206.ren swapTop2_206))

private theorem sat_ren_local_206 {M : V} {α β : Type} (φ : Formula α)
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

private theorem Formula.sat_rel2_206 {M N : V} (hM : TransSet M) (hMN : M ∈ N) (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.rel2_206.sat N (extendEnv v M) ↔ φ.sat M v)
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel2_206 hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel2_206 hM hMN hN φ v hv) (Formula.sat_rel2_206 hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel2_206, Formula.sat, Formula.sat_imp]
      constructor
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := (sat_ren_local_206 (M := N) φ.rel2_206 swapTop2_206
          (extendEnv (extendEnv v M) x)).mp (h x hxN hxM)
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_206) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel2_206 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mp h1
      · intro h x _ hxM
        refine (sat_ren_local_206 (M := N) φ.rel2_206 swapTop2_206
          (extendEnv (extendEnv v M) x)).mpr ?_
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_206) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel2_206 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mpr (h x hxM)

private theorem elementary_restrict_fixed_rank_206 {H r lam : V}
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
    have h1 := (up_emb2_206 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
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
    have hL := Formula.sat_rel2_206 (trans_vRank olam) hVlamM hM φ v hv
    have hv' : ∀ i, app r' (v i) ∈ vRank lam := fun i => hr'_fun.app (hv i)
    have hR := Formula.sat_rel2_206 (trans_vRank olam) hVlamM hM φ (fun i => app r' (v i)) hv'
    have hvM : ∀ i, extendEnv v (vRank lam) i ∈ vRank H := fun
      | none => hVlamM
      | some i => hM _ hVlamM _ (hv i)
    have hmid := er.2 φ.rel2_206 (extendEnv v (vRank lam)) hvM
    have heq : (fun i => app r (extendEnv v (vRank lam) i)) =
        extendEnv (fun i => app r' (v i)) (vRank lam) := by
      funext i; cases i with
      | none => exact hr_Vlam
      | some j => exact (happ (v j) (hv j)).symm
    rw [heq] at hmid
    exact hL.symm.trans (hmid.trans hR)
  exact ⟨⟨hr'_fun, helem⟩, happ, hr_Vlam⟩

private theorem r0_fixes_no_ord_in_interval_206 {H r₀ κ : V} {ρ : V → V}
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
    have hpres := (up_emb2_206
      (p := fun M a b => ∀ z, z ∈ M → z ∈ a → z ∈ b)
      (UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.mem .last UT.last.old)))
      cH er₀ hρkM hαM).mp (fun z _ hz => ih z hz)
    rw [hρ_shift k hk, hfix] at hpres
    intro z hz
    exact hpres z (hM _ (hM _ hKSM _ (hρ_KS (succ k) (succ_mem_omega hk))) z hz) hz
  obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
  exact mem_not_self α (hρ_sub n hn α hαn)

/-! ## Section 2: `1-ext(κ, H, p)` Closure of `H` Under `α ↦ α + ω` and `α ↦ α + ω²` -/

private theorem up_mem_vRank_limit_206 {σ a b : V}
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

private theorem op_mem_vRank_limit_206 {σ a b : V}
    (oσ : Ord σ) (hsucc : ∀ α, α ∈ σ → succ α ∈ σ)
    (ha : a ∈ vRank σ) (hb : b ∈ vRank σ) : op a b ∈ vRank σ :=
  up_mem_vRank_limit_206 oσ hsucc
    (up_mem_vRank_limit_206 oσ hsucc ha ha)
    (up_mem_vRank_limit_206 oσ hsucc ha hb)

/-- Helper: if `μ` is an ordinal with `α ∈ μ` and `∀ x ∈ μ, ∃ y ∈ μ, x ∈ y`,
    then `sigmaOPlusOmega α ∈ μ ∨ sigmaOPlusOmega α = μ`. -/
private theorem sigmaOPlusOmega_subset_of_limit_206 {α μ : V}
    (oα : Ord α) (oμ : Ord μ) (hαμ : α ∈ μ)
    (hlim : ∀ x, x ∈ μ → ∃ y, y ∈ μ ∧ x ∈ y) :
    sigmaOPlusOmega α ⊆ μ := by
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hseq_μ : ∀ n, n ∈ omega V → app seq n ∈ μ :=
    omega_induction (fun n => app seq n ∈ μ) (by definable)
      (by rw [h0]; exact hαμ)
      (fun n hn ih => by
        rw [hs n hn]
        obtain ⟨y, hyμ, hxy⟩ := hlim (app seq n) ih
        have hsub : succ (app seq n) ⊆ y := fun t ht => by
          rcases mem_succ.mp ht with ht | rfl
          · exact (oμ.mem hyμ).1 _ hxy t ht
          · exact hxy
        rcases (oμ.mem ih).succ.trichotomy (oμ.mem hyμ) with hlt | heq | hgt
        · exact oμ.1 y hyμ _ hlt
        · exact heq ▸ hyμ
        · exact (mem_not_self _ (hsub _ hgt)).elim)
  intro x hx
  obtain ⟨n, hn, hxn⟩ := ((sigmaOPlusOmega_props_206 oα).2.2.2 x).mp hx
  exact oμ.1 _ (hseq_μ n hn) x hxn

/-- From a single `1-ext(κ, H, p)` witness, `∀ α ∈ κ, sigmaOPlusOmega α ∈ κ`. -/
private theorem oneExtendible_src_closed_plus_omega_206 {κ H p : V}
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
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_206 oα
  have hsub_κ : sigmaOPlusOmega α ⊆ κ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oκ.1 _ (hmem_κ n hn) x hxn
  rcases oSO.trichotomy oκ with hlt | heq | hgt
  · exact hlt
  · exfalso
    let s := graph (omega V) (app seq)
    have hs_sub : s ⊆ vRank κ := fun z hz => by
      obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
      exact op_mem_vRank_limit_206 oκ cκ.limit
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
      UP.ball isVM_tr206 UT.last.old.old
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr206 UT.last.old .last UT.last.old.old.old)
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
        UP.all (UP.imp (UP.opMem isVM_tr206 UT.last.old.old .last UT.last.old.old.old)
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

/-- From a single `1-ext(κ, H, p)` witness, `∀ α ∈ H, sigmaOPlusOmegaSq α ∈ H`. -/
private theorem oneExtendible_target_closed_plus_omega_sq_206 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H := by
  have hκ_cl_ω := oneExtendible_src_closed_plus_omega_206 oκ oH ep cp
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_206
  have hω_κ : omega V ∈ κ := cκ.omega_mem
  have hω_VK : omega V ∈ vRank (succ κ) :=
    ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hω_κ)
  have hκ_VK : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hMK : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  -- Step 1: κ is closed under α ↦ α + ω².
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
    have ⟨oSq, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_206 oα
    have hsub_κ : sigmaOPlusOmegaSq α ⊆ κ := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
      exact oκ.1 _ (hmem_κ n hn) x hxn
    rcases oSq.trichotomy oκ with hlt | heq | hgt
    · exact hlt
    · exfalso
      let s := graph (omega V) (app seq)
      have hs_sub : s ⊆ vRank κ := fun z hz => by
        obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
        exact op_mem_vRank_limit_206 oκ cκ.limit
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
        UP.ball isVM_tr206 UT.last.old.old
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
            (UP.ex (UP.and (UP.opMem isVM_tr206 UT.last.old .last UT.last.old.old.old)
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
          UP.all (UP.imp (UP.opMem isVM_tr206 UT.last.old.old .last UT.last.old.old.old)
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
  -- Step 2: Push ∀ α ∈ κ, ∃ μ ∈ κ, α ∈ μ ∧ ∀ β ∈ μ, ∃ γ ∈ μ, β ∈ γ ∧ ∀ x ∈ γ, ∃ y ∈ γ, x ∈ y.
  have hpush_src : ∀ α, α ∈ κ →
      ∃ μ, μ ∈ vRank (succ κ) ∧ μ ∈ κ ∧ α ∈ μ ∧
        ∀ β, β ∈ μ →
          ∃ γ, γ ∈ vRank (succ κ) ∧ γ ∈ μ ∧ β ∈ γ ∧
            ∀ x, x ∈ γ → ∃ y, y ∈ vRank (succ κ) ∧ y ∈ γ ∧ x ∈ y := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    have ⟨oSq, _, hαSq, hSq_iff⟩ := sigmaOPlusOmegaSq_props_206 oα
    have hSqκ : sigmaOPlusOmegaSq α ∈ κ := hκ_cl_sq α hακ
    let seq := omegaRec α sigmaOPlusOmega
    have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
      fun n hn => omegaRec_succ dSO hn
    have hp_seq := omegaRec_sigmaOPlusOmega_props_206 oα
    refine ⟨sigmaOPlusOmegaSq α,
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hSqκ),
      hSqκ, hαSq, fun β hβ => ?_⟩
    obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    let γ := app seq (succ n)
    have hγ_mem : γ ∈ sigmaOPlusOmegaSq α :=
      (hSq_iff γ).mpr ⟨succ (succ n), succ_mem_omega (succ_mem_omega hn),
        (hp_seq (succ n) (succ_mem_omega hn)).2.2⟩
    have hγ_eq : γ = sigmaOPlusOmega (app seq n) := hs n hn
    have hγ_lim : IsLimitOrd γ := hγ_eq ▸ (sigmaOPlusOmega_props_206 (hp_seq n hn).1).2.1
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
    UP.ball isVM_tr206 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.mem UT.last.old .last)
          (UP.ball isVM_tr206 .last
            (UP.ex (UP.and (UP.mem .last UT.last.old.old)
              (UP.and (UP.mem UT.last.old .last)
                (UP.ball isVM_tr206 .last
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
  -- Step 3: Conclude ∀ α ∈ H, sigmaOPlusOmegaSq α ∈ H.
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
          sigmaOPlusOmega_subset_of_limit_206 oβ oγ hβγ (fun x hx => by
            obtain ⟨y, _, hyγ, hxy⟩ := hγlim x hx
            exact ⟨y, hyγ, hxy⟩)
        rcases (sigmaOPlusOmega_props_206 oβ).1.trichotomy oγ with hlt | heq | hgt
        · exact oμ.1 γ hγμ _ hlt
        · exact heq ▸ hγμ
        · exact (mem_not_self _ (hsub_γ _ hgt)).elim)
  have ⟨oSq, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_206 oα
  have hsub_μ : sigmaOPlusOmegaSq α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
    exact oμ.1 _ (hseq_μ n hn) x hxn
  rcases oSq.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 μ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

/-- Single step fixity: if `β ∈ H` is an ordinal fixed by `r` and `sigmaOPlusOmega β ∈ H`,
    then `app r (sigmaOPlusOmega β) = sigmaOPlusOmega β`. -/
private theorem step_sigmaOPlusOmega_fixes_206 {H r β : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oβ : Ord β) (_hβH : β ∈ H) (hβ'H : sigmaOPlusOmega β ∈ H) (hβ_fix : app r β = β) :
    app r (sigmaOPlusOmega β) = sigmaOPlusOmega β := by
  let β' := sigmaOPlusOmega β
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have ⟨_, _, _, hβ'_iff⟩ := sigmaOPlusOmega_props_206 oβ
  have hβ'VH : β' ∈ vRank H := ord_mem_vRank oH hβ'H
  let seq := omegaRec β succ
  have h0 : app seq ∅ = β := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hseq_mem_β' : ∀ n, n ∈ omega V → app seq n ∈ β' := fun n hn =>
    (hβ'_iff (app seq n)).mpr ⟨succ n, succ_mem_omega hn, (omegaRec_succ_props_206 oβ n hn).2.2⟩
  have hseq_fix : ∀ n, n ∈ omega V → app r (app seq n) = app seq n :=
    omega_induction (fun n => app r (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hβ_fix)
      (fun n hn ih => by
        have hnM : app seq n ∈ vRank H := hTH _ hβ'VH _ (hseq_mem_β' n hn)
        have hsnM : app seq (succ n) ∈ vRank H :=
          hTH _ hβ'VH _ (hseq_mem_β' (succ n) (succ_mem_omega hn))
        rw [hs n hn] at hsnM ⊢
        rw [elem_fixes_succ_206 cH er hnM hsnM, ih])
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_206 cH er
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
    UP.ball isVM_tr206 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem isVM_tr206 UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last)))))
  have hfwd := (up_emb3_206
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
        UP.all (UP.imp (UP.opMem isVM_tr206 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      have h := (up_emb3_206
        (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
        dpU cH er hgM hnM hsnM).mp
        (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rwa [elem_fixes_mem_omega_206 cH er n hn] at h
    have hyeq : y = app seq n := (huniq y hyM hony).trans (hseq_fix n hn)
    exact (hβ'_iff γ).mpr ⟨n, hn, hyeq ▸ hγy⟩
  · obtain ⟨n, hn, hγn⟩ := (hβ'_iff γ).mp hγ
    have hsnM : app seq n ∈ vRank H := hTH _ hβ'VH _ (hseq_mem_β' n hn)
    have hsub : app seq n ⊆ β' := fun δ hδ => (hβ'_iff δ).mpr ⟨n, hn, hδ⟩
    have hsub_r : app r (app seq n) ⊆ app r β' :=
      (up_emb2_206 (UP.isSubM UT.last.old .last) cH er hsnM hβ'VH).mp
        ((isSubM_iff hTH hsnM).mpr hsub)
      |> (isSubM_iff hTH (er.1.app hsnM)).mp
    rw [hseq_fix n hn] at hsub_r
    exact hsub_r γ hγn

/-! ## Section 3: Shared Single-Witness Setup -/

private theorem setup_w96 {κ H p q c : V}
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
      omega V ∈ ρ ∅ ∧
      (∀ n, n ∈ omega V → Ord (ρ n)) ∧
      (∀ n, n ∈ omega V → ρ n ∈ ρ (succ n)) ∧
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
    have h := elem_app_eq_206 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
  -- ω ∈ ρ ∅ since r₀ fixes ω and every n ∈ ω, whereas r₀ moves ρ ∅ strictly up.
  have hω_in_ρ0 : omega V ∈ ρ ∅ := by
    have h0_ne : app r₀ (ρ ∅) ≠ ρ ∅ := fun heq => by
      have h0_mem : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
      rw [← hρ_shift ∅ empty_mem_omega, heq] at h0_mem
      exact mem_not_self (ρ ∅) h0_mem
    rcases (ord_omega.trichotomy (hρ_ord ∅ empty_mem_omega)) with hlt | heq | hgt
    · exact hlt
    · exfalso; exact h0_ne (by rw [← heq]; exact elem_fixes_omega_206 cH er₀)
    · exfalso; exact h0_ne (elem_fixes_mem_omega_206 cH er₀ (ρ ∅) hgt)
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
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_206 cH er₀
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
      UP.ball isVM_tr206 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr206 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_206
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
          UP.all (UP.imp (UP.opMem isVM_tr206 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_206
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_206 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_206 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  have hno_fix : ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False :=
    r0_fixes_no_ord_in_interval_206 dρ cH er₀ oKS hKSH hρ_KS hρ_shift
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, hσ_ord, hσH, hσVH,
    hρ_ord ∅ empty_mem_omega, hω_in_ρ0, hρ_ord, hasc, hρ_mem_σ, hσ_iff, hσ_fix, hno_fix⟩

/-! ## Section 4: Theorem 1 — Single `1-ext(κ, H, p)` Witness Forces `V_{σ_O + ω²} ≺ V_{σ_O + ω²}` -/

/-- **Theorem 1 (`oneExtendible_intI3_forces_VsigmaO_plus_omega_sq_elem`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    let `σ_ω² := sigmaOPlusOmegaSq σ_O` (i.e., `σ_O + ω²`). Then:
    - `Ord σ_ω²`,
    - `IsLimitOrd σ_ω²`,
    - `σ_ω² ∈ H`,
    - `app r₀ σ_ω² = σ_ω²`,
    - `app r₀ (vRank σ_ω²) = vRank σ_ω²`,
    - `Elementary (vRank σ_ω²) (graph (vRank σ_ω²) (app r₀))`,
    - pointwise agreement with `app r₀` on `vRank σ_ω²`! -/
theorem oneExtendible_intI3_forces_VsigmaO_plus_omega_sq_elem {κ H p q c : V}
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
      let σ_sq := sigmaOPlusOmegaSq σ_O
      Ord σ_O ∧
      σ_O ∈ H ∧
      app r₀ σ_O = σ_O ∧
      Ord σ_sq ∧
      IsLimitOrd σ_sq ∧
      σ_O ∈ σ_sq ∧
      σ_sq ∈ H ∧
      app r₀ σ_sq = σ_sq ∧
      app r₀ (vRank σ_sq) = vRank σ_sq ∧
      Elementary (vRank σ_sq) (graph (vRank σ_sq) (app r₀)) ∧
      (∀ x, x ∈ vRank σ_sq →
        app (graph (vRank σ_sq) (app r₀)) x = app r₀ x) := by
  have hcl_sq_H : ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H :=
    oneExtendible_target_closed_plus_omega_sq_206 oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, _, _, _, _, _, _, hσ_fix, _⟩ :=
    setup_w96 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let σ_sq : V := sigmaOPlusOmegaSq σ_O
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_206
  have ⟨oSq, hlimSq, hσ_in_sq, hSq_iff⟩ := sigmaOPlusOmegaSq_props_206 oσ
  have hSqH : σ_sq ∈ H := hcl_sq_H σ_O hσH
  have hSqVH : σ_sq ∈ vRank H := ord_mem_vRank oH hSqH
  have hTH : TransSet (vRank H) := trans_vRank oH
  let seq := omegaRec σ_O sigmaOPlusOmega
  have h0 : app seq ∅ = σ_O := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hp_seq := omegaRec_sigmaOPlusOmega_props_206 oσ
  have hseq_mem_sq : ∀ n, n ∈ omega V → app seq n ∈ σ_sq := fun n hn =>
    (hSq_iff (app seq n)).mpr ⟨succ n, succ_mem_omega hn, (hp_seq n hn).2.2⟩
  have hseq_fix : ∀ n, n ∈ omega V → app r₀ (app seq n) = app seq n :=
    omega_induction (fun n => app r₀ (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hσ_fix)
      (fun n hn ih => by
        have hβH : app seq n ∈ H := oH.mem_trans hSqH (hseq_mem_sq n hn)
        have hβ'H : sigmaOPlusOmega (app seq n) ∈ H := by
          rw [← hs n hn]; exact oH.mem_trans hSqH (hseq_mem_sq (succ n) (succ_mem_omega hn))
        rw [hs n hn]
        exact step_sigmaOPlusOmega_fixes_206 cH er₀ (hp_seq n hn).1 hβH hβ'H ih)
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_206 cH er₀
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) σ_sq :=
    isFun_graph (by definable) hseq_mem_sq
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hSqVH) _ (mem_funcs.mpr hg_fun)
  have hSq_fix : app r₀ σ_sq = σ_sq := by
    have hfwd_src : ∀ β, β ∈ σ_sq →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧
          ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ β ∈ y := by
      intro β hβ
      obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
      exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hSqVH _ (hseq_mem_sq n hn),
        hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hβn⟩
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ β, β ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
      UP.ball isVM_tr206 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr206 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_206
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
          UP.all (UP.imp (UP.opMem isVM_tr206 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_206
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hsnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
        rwa [elem_fixes_mem_omega_206 cH er₀ n hn] at h
      have hyeq : y = app seq n := (huniq y hyM hony).trans (hseq_fix n hn)
      exact (hSq_iff β).mpr ⟨n, hn, hyeq ▸ hβy⟩
    · obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
      have hsnM : app seq n ∈ vRank H := hTH _ hSqVH _ (hseq_mem_sq n hn)
      have hsub : app seq n ⊆ σ_sq := fun γ hγ => (hSq_iff γ).mpr ⟨n, hn, hγ⟩
      have hsub_r : app r₀ (app seq n) ⊆ app r₀ σ_sq :=
        (up_emb2_206 (UP.isSubM UT.last.old .last) cH er₀ hsnM hSqVH).mp
          ((isSubM_iff hTH hsnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hsnM)).mp
      rw [hseq_fix n hn] at hsub_r
      exact hsub_r β hβn
  obtain ⟨eSq, happSq, hVSq_fix⟩ := elementary_restrict_fixed_rank_206 cH er₀ oSq hSqH hSq_fix
  exact ⟨oσ, hσH, hσ_fix, oSq, hlimSq, hσ_in_sq, hSqH, hSq_fix, hVSq_fix, eSq, happSq⟩

/-! ## Section 5: Theorem 2 — Unconditional Fodor/Normal Filter Refutation on `σ_O` -/

private theorem rho_monotone_206 {ρ : V → V}
    (dρ : T₁ ρ)
    (hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n))
    (hasc : ∀ n, n ∈ omega V → ρ n ∈ ρ (succ n)) :
    ∀ n, n ∈ omega V → ∀ m, m ∈ n → ρ m ∈ ρ n := by
  refine omega_induction (fun n => ∀ m, m ∈ n → ρ m ∈ ρ n) (by definable)
    (fun m hm => (not_mem_empty m hm).elim) ?_
  intro k hk ih m hm
  rcases mem_succ.mp hm with hmk | rfl
  · exact (hρ_ord (succ k) (succ_mem_omega hk)).mem_trans (hasc k hk) (ih m hmk)
  · exact hasc m hk

/-- Shared pure-`ZF` Ketonen-orbit regressive map contradiction:
    for ANY upward-closed family `U` skipping every `β ∈ σ_O`, the explicit definable
    index function `g := graph σ_O gfn` refutes the Fodor/normality property. -/
private theorem fodor_unbounded_refutation_206 {ρ : V → V} {U : V}
    (dρ : T₁ ρ)
    (oσ : Ord (un (repl (omega V) ρ)))
    (oρ0 : Ord (ρ ∅))
    (hω_in_ρ0 : omega V ∈ ρ ∅)
    (hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n))
    (hasc : ∀ n, n ∈ omega V → ρ n ∈ ρ (succ n))
    (hρ_mem_σ : ∀ n, n ∈ omega V → ρ n ∈ un (repl (omega V) ρ))
    (hσ_iff : ∀ β, β ∈ un (repl (omega V) ρ) ↔ ∃ n, n ∈ omega V ∧ β ∈ ρ n)
    (hunb : ∀ β, β ∈ un (repl (omega V) ρ) → β ∉ U)
    (hup : ∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ un (repl (omega V) ρ) → Y ∈ U)
    (hfodor : ∀ f : V, IsFun f (un (repl (omega V) ρ)) (un (repl (omega V) ρ)) →
      (∀ α, α ∈ un (repl (omega V) ρ) → α ≠ ∅ → app f α ∈ α) →
      ∃ β, β ∈ un (repl (omega V) ρ) ∧
        sep (un (repl (omega V) ρ)) (fun α => app f α = β) ∈ U) :
    False := by
  let σ_O : V := un (repl (omega V) ρ)
  have hρ_mono := rho_monotone_206 dρ hρ_ord hasc
  have hρ0_mem_σ : ρ ∅ ∈ σ_O := hρ_mem_σ ∅ empty_mem_omega
  have hω_sub_σ : ∀ n, n ∈ omega V → n ∈ σ_O := fun n hn =>
    oσ.mem_trans hρ0_mem_σ (oρ0.mem_trans hω_in_ρ0 hn)
  let P : V → V → Prop := fun α y =>
    (α ∈ ρ ∅ ∧ y = ∅) ∨
    (α ∉ ρ ∅ ∧ α ∈ ρ (succ y) ∧ α ∉ ρ y)
  have hP_uniq : ∀ α, α ∈ σ_O → ∃ y, y ∈ omega V ∧ P α y ∧ ∀ y', y' ∈ omega V → P α y' → y' = y := by
    intro α hα
    by_cases hα0 : α ∈ ρ ∅
    · refine ⟨∅, empty_mem_omega, Or.inl ⟨hα0, rfl⟩, fun y _ hy => ?_⟩
      rcases hy with ⟨_, rfl⟩ | ⟨hnot, _⟩
      · rfl
      · exact (hnot hα0).elim
    · let S := sep (omega V) (fun k => α ∈ ρ k)
      have hSne : S ≠ ∅ := by
        obtain ⟨k, hk, hαk⟩ := (hσ_iff α).mp hα
        exact neEmpty_of_mem ((mem_sep (by definable)).mpr ⟨hk, hαk⟩)
      obtain ⟨k₀, hk₀S, hminS⟩ := foundation hSne
      obtain ⟨hk₀ω, hαk₀⟩ := (mem_sep (by definable)).mp hk₀S
      rcases omega_zero_or_succ hk₀ω with rfl | ⟨n₀, hn₀ω, rfl⟩
      · exact (hα0 hαk₀).elim
      · have hnot_n₀ : α ∉ ρ n₀ := fun h =>
          hminS n₀ (self_mem_succ n₀) ((mem_sep (by definable)).mpr ⟨hn₀ω, h⟩)
        refine ⟨n₀, hn₀ω, Or.inr ⟨hα0, hαk₀, hnot_n₀⟩, fun y hyω hy => ?_⟩
        rcases hy with ⟨h, _⟩ | ⟨_, hαsy, hnot_y⟩
        · exact (hα0 h).elim
        · rcases (ord_omega.mem hyω).trichotomy (ord_omega.mem hn₀ω) with hlt | heq | hgt
          · exfalso
            have hle : succ y ∈ n₀ ∨ succ y = n₀ := by
              have hsub : succ y ⊆ n₀ := fun t ht => by
                rcases mem_succ.mp ht with ht | rfl
                · exact (ord_omega.mem hn₀ω).1 _ hlt t ht
                · exact hlt
              rcases (ord_omega.mem hyω).succ.trichotomy (ord_omega.mem hn₀ω) with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact (mem_not_self _ (hsub _ h)).elim
            have hρsy_n₀ : α ∈ ρ n₀ := by
              rcases hle with h | h
              · exact (hρ_ord n₀ hn₀ω).1 _ (hρ_mono n₀ hn₀ω (succ y) h) α hαsy
              · exact h ▸ hαsy
            exact hnot_n₀ hρsy_n₀
          · exact heq
          · exfalso
            have hle : succ n₀ ∈ y ∨ succ n₀ = y := by
              have hsub : succ n₀ ⊆ y := fun t ht => by
                rcases mem_succ.mp ht with ht | rfl
                · exact (ord_omega.mem hyω).1 _ hgt t ht
                · exact hgt
              rcases (ord_omega.mem hn₀ω).succ.trichotomy (ord_omega.mem hyω) with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact (mem_not_self _ (hsub _ h)).elim
            have hρsn₀_y : α ∈ ρ y := by
              rcases hle with h | h
              · exact (hρ_ord y hyω).1 _ (hρ_mono y hyω (succ n₀) h) α hαk₀
              · exact h ▸ hαk₀
            exact hnot_y hρsn₀_y
  -- Pure-ZF definable Ketonen-orbit regressive index function via singleton union.
  let gfn : V → V := fun α =>
    un (sep (omega V) (fun y =>
      (α ∈ ρ ∅ ∧ y = ∅) ∨ (α ∉ ρ ∅ ∧ α ∈ ρ (succ y) ∧ α ∉ ρ y)))
  have dgfn : T₁ gfn := by
    unfold gfn
    change T₁ (fun α => un (sep (omega V) (fun y =>
      (α ∈ ρ ∅ ∧ y = ∅) ∨ (¬α ∈ ρ ∅ ∧ α ∈ ρ (succ y) ∧ ¬α ∈ ρ y))))
    definable
  have hgfn_spec : ∀ α, α ∈ σ_O → gfn α ∈ omega V ∧ P α (gfn α) := by
    intro α hα
    obtain ⟨y, hyω, hPy, huniq⟩ := hP_uniq α hα
    have heq : gfn α = y := by
      refine ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
      · obtain ⟨u, hu, htu⟩ := mem_un.mp ht
        obtain ⟨huω, hPu⟩ := (mem_sep (by definable)).mp hu
        rw [huniq u huω hPu] at htu
        exact htu
      · exact mem_un.mpr ⟨y, (mem_sep (by definable)).mpr ⟨hyω, hPy⟩, ht⟩
    rw [heq]
    exact ⟨hyω, hPy⟩
  let g : V := graph σ_O gfn
  have hg_fun : IsFun g σ_O σ_O :=
    isFun_graph dgfn (fun α hα => hω_sub_σ (gfn α) (hgfn_spec α hα).1)
  have hg_reg : ∀ α, α ∈ σ_O → α ≠ ∅ → app g α ∈ α := by
    intro α hα hneα
    rw [app_graph dgfn hα]
    obtain ⟨hyω, hP⟩ := hgfn_spec α hα
    rcases hP with ⟨_, heq⟩ | ⟨hnot0, _, _⟩
    · rw [heq]
      rcases ord_empty.trichotomy (oσ.mem hα) with hlt | h0 | hgt
      · exact hlt
      · exact (hneα h0.symm).elim
      · exact (not_mem_empty α hgt).elim
    · have hρ0_sub_α : ρ ∅ ⊆ α := by
        rcases oρ0.trichotomy (oσ.mem hα) with hlt | heq | hgt
        · exact (oσ.mem hα).1 (ρ ∅) hlt
        · exact fun x hx => heq ▸ hx
        · exact (hnot0 hgt).elim
      exact hρ0_sub_α _ (oρ0.mem_trans hω_in_ρ0 hyω)
  obtain ⟨β, _, hfibU⟩ := hfodor g hg_fun hg_reg
  let F := sep σ_O (fun α => app g α = β)
  by_cases hβω : β ∈ omega V
  · have hF_sub : F ⊆ ρ (succ β) := fun α hαF => by
      obtain ⟨hασ, hga⟩ := (mem_sep (by definable)).mp hαF
      rw [app_graph dgfn hασ] at hga
      have hP : P α β := hga ▸ (hgfn_spec α hασ).2
      rcases hP with ⟨hα0, rfl⟩ | ⟨_, hαsb, _⟩
      · exact (hρ_ord (succ ∅) (succ_mem_omega empty_mem_omega)).1 (ρ ∅) (hasc ∅ empty_mem_omega) α hα0
      · exact hαsb
    have hρsb_mem : ρ (succ β) ∈ σ_O := hρ_mem_σ (succ β) (succ_mem_omega hβω)
    exact hunb (ρ (succ β)) hρsb_mem (hup F (ρ (succ β)) hfibU hF_sub (oσ.1 _ hρsb_mem))
  · have hF_sub : F ⊆ ρ ∅ := fun α hαF => by
      obtain ⟨hασ, hga⟩ := (mem_sep (by definable)).mp hαF
      rw [app_graph dgfn hασ] at hga
      exact (hβω (hga ▸ (hgfn_spec α hασ).1)).elim
    exact hunb (ρ ∅) hρ0_mem_σ (hup F (ρ ∅) hfibU hF_sub (oσ.1 _ hρ0_mem_σ))

/-- **Theorem 2 (`no_1extendible_intI3_with_unbounded_fodor_filter_on_sigmaO`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    via the explicit Ketonen-orbit regressive index function `g : σ_O → σ_O`
    (`g(α) = ∅` for `α ∈ ρ ∅`, `g(α) =` least `n ∈ ω` with `α ∈ ρ (succ n)` for `α ∈ σ_O \ ρ ∅`),
    NO upward-closed family `U ⊆ pow σ_O` (NO `r₀`-fixedness needed!) satisfying
    - `∀ β ∈ σ_O, β ∉ U` (unbounded on `σ_O`),
    - upward closure (`∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ σ_O → Y ∈ U`), and
    - Fodor/normality (`∀ f : V, IsFun f σ_O σ_O → (∀ α ∈ σ_O, α ≠ ∅ → app f α ∈ α) → ∃ β ∈ σ_O, sep σ_O (fun α => app f α = β) ∈ U`)
    can exist (`⊢ False`)! -/
theorem no_1extendible_intI3_with_unbounded_fodor_filter_on_sigmaO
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
      ∀ U : V,
        (∀ β, β ∈ σ_O → β ∉ U) →
        (∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ σ_O → Y ∈ U) →
        (∀ f : V, IsFun f σ_O σ_O →
          (∀ α, α ∈ σ_O → α ≠ ∅ → app f α ∈ α) →
          ∃ β, β ∈ σ_O ∧ sep σ_O (fun α => app f α = β) ∈ U) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, _, oσ, _, _, oρ0, hω_in_ρ0,
    hρ_ord, hasc, hρ_mem_σ, hσ_iff, _, _⟩ :=
    setup_w96 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  let ρ : V → V := fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)
  have dρ : T₁ ρ := by unfold ρ; definable
  intro U hunb hup hfodor
  exact fodor_unbounded_refutation_206 dρ oσ oρ0 hω_in_ρ0 hρ_ord hasc hρ_mem_σ hσ_iff hunb hup hfodor

/-! ## Section 6: Theorem 3 — `r₀`-Fixed Fodor/Normal Filter Concentrates Below `ρ ∅` -/

/-- **Theorem 3 (`oneExtendible_intI3_r0_fixed_fodor_filter_concentrates_below_rho0`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    EVERY `r₀`-fixed upward-closed Fodor/normal family `U ∈ vRank H` (`U ⊆ pow σ_O`,
    `app r₀ U = U`) **MUST concentrate strictly below `ρ ∅`**: `∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U`! -/
theorem oneExtendible_intI3_r0_fixed_fodor_filter_concentrates_below_rho0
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
        (∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ σ_O → Y ∈ U) →
        (∀ f : V, IsFun f σ_O σ_O →
          (∀ α, α ∈ σ_O → α ≠ ∅ → app f α ∈ α) →
          ∃ β, β ∈ σ_O ∧ sep σ_O (fun α => app f α = β) ∈ U) →
        ∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH, oρ0, hω_in_ρ0,
    hρ_ord, hasc, hρ_mem_σ, hσ_iff, hσ_fix, hno_fix⟩ :=
    setup_w96 oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  let ρ : V → V := fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)
  let σ_O : V := un (repl (omega V) ρ)
  have dρ : T₁ ρ := by unfold ρ; definable
  intro U hUM _ hUfix hup hfodor
  -- Step 1: By the Ketonen-orbit regressive map and Fodor property, U contains some β ∈ σ_O.
  have hne : ∃ β, β ∈ σ_O ∧ β ∈ U :=
    Classical.byContradiction fun hall =>
      fodor_unbounded_refutation_206 dρ oσ oρ0 hω_in_ρ0 hρ_ord hasc hρ_mem_σ hσ_iff
        (fun β hβ hβU => hall ⟨β, hβ, hβU⟩) hup hfodor
  -- Step 2: By r₀-fixed measure dichotomy, the least β₀ ∈ σ_O ∩ U lies strictly below ρ ∅.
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
    have hres := (up_emb3_206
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

/-- **Corollary 3b (`no_1extendible_intI3_with_r0_fixed_fodor_filter_skipping_below_rho0`)**:
    In pure `ZF`, NO `r₀`-fixed upward-closed Fodor/normal family `U ∈ vRank H`
    (`U ⊆ pow σ_O`, `app r₀ U = U`) can skip all ordinals strictly below `ρ ∅` (`⊢ False`)! -/
theorem no_1extendible_intI3_with_r0_fixed_fodor_filter_skipping_below_rho0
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
        (∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ σ_O → Y ∈ U) →
        (∀ f : V, IsFun f σ_O σ_O →
          (∀ α, α ∈ σ_O → α ≠ ∅ → app f α ∈ α) →
          ∃ β, β ∈ σ_O ∧ sep σ_O (fun α => app f α = β) ∈ U) →
        (∀ β, β ∈ ρ ∅ → β ∉ U) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hconc⟩ :=
    oneExtendible_intI3_r0_fixed_fodor_filter_concentrates_below_rho0
      oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro U hUM hUsub hUfix hup hfodor hskip
  obtain ⟨β₀, hβ₀ρ, hβ₀U⟩ := hconc U hUM hUsub hUfix hup hfodor
  exact hskip β₀ hβ₀ρ hβ₀U

end OneExtendibleTRVSigmaOOmegaSqAndFodorCliff

/-! ## Section 7: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_forces_VsigmaO_plus_omega_sq_elem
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
        let σ_sq := sigmaOPlusOmegaSq σ_O
        Ord σ_O ∧
        σ_O ∈ H ∧
        app r₀ σ_O = σ_O ∧
        Ord σ_sq ∧
        IsLimitOrd σ_sq ∧
        σ_O ∈ σ_sq ∧
        σ_sq ∈ H ∧
        app r₀ σ_sq = σ_sq ∧
        app r₀ (vRank σ_sq) = vRank σ_sq ∧
        Elementary (vRank σ_sq) (graph (vRank σ_sq) (app r₀)) ∧
        (∀ x, x ∈ vRank σ_sq →
          app (graph (vRank σ_sq) (app r₀)) x = app r₀ x) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_VsigmaO_plus_omega_sq_elem oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_unbounded_fodor_filter_on_sigmaO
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
        ∀ U : V,
          (∀ β, β ∈ σ_O → β ∉ U) →
          (∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ σ_O → Y ∈ U) →
          (∀ f : V, IsFun f σ_O σ_O →
            (∀ α, α ∈ σ_O → α ≠ ∅ → app f α ∈ α) →
            ∃ β, β ∈ σ_O ∧ sep σ_O (fun α => app f α = β) ∈ U) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_unbounded_fodor_filter_on_sigmaO oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fodor_filter_concentrates_below_rho0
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
          (∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ σ_O → Y ∈ U) →
          (∀ f : V, IsFun f σ_O σ_O →
            (∀ α, α ∈ σ_O → α ≠ ∅ → app f α ∈ α) →
            ∃ β, β ∈ σ_O ∧ sep σ_O (fun α => app f α = β) ∈ U) →
          ∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ U :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fodor_filter_concentrates_below_rho0 oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fodor_filter_skipping_below_rho0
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
          (∀ X Y, X ∈ U → X ⊆ Y → Y ⊆ σ_O → Y ∈ U) →
          (∀ f : V, IsFun f σ_O σ_O →
            (∀ α, α ∈ σ_O → α ≠ ∅ → app f α ∈ α) →
            ∃ β, β ∈ σ_O ∧ sep σ_O (fun α => app f α = β) ∈ U) →
          (∀ β, β ∈ ρ ∅ → β ∉ U) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fodor_filter_skipping_below_rho0
      oκ oH ep cp hq cqc hcκ

end
end Bk
