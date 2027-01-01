import OneExtendibleTRCentennialMasterSynthesisCliff

/-!
# Pure-`ZF` Wave 101: Single `1-ext(κ, H, p)` Witness Laver Self-Application Tower
# `e_n = r₀^n(e₀)` on `V_{σ_O}` & Strictly Ascending Above-`κ` Critical-Point Chain Cliff
(`Wave 101 Gen-211`, `Track XXXIX`, `LW-641`)

52nd `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRLaverSelfAppAboveKappaCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

Building directly on Centennial Wave 100 (`OneExtendibleTRCentennialMasterSynthesisCliff`):
From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`e₀ := graph (vRank σ_O) (app r₀)`, and `eSeq := iterOrdSeq r₀ e₀`.

Using `foundation` on `sep σ_O (fun δ => κ ⊆ δ ∧ app r₀ δ ≠ δ)` (nonempty since
`κ ⊆ ρ ∅ ∈ σ_O` by `oneExtendible_kappa_sub_kRank_trace` and `app r₀ (ρ ∅) = ρ (succ ∅) ≠ ρ ∅`),
we obtain `δ* ∈ σ_O` with `κ ∈ δ*`, `δ* ∈ app r₀ δ*`, and `∀ α ∈ δ*, κ ⊆ α → app r₀ α = α`.
Let `dSeq := iterOrdSeq r₀ δ*` and `δ_∞ := un (repl (omega V) (app dSeq))`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_forces_laver_self_app_above_kappa_crit_chain`** (Theorem 1):
   For every `n ∈ omega V`:
   - `app eSeq n ∈ vRank H ∧ Elementary (vRank σ_O) (app eSeq n)`,
   - `app dSeq n ∈ σ_O ∧ κ ∈ app dSeq n ∧ app dSeq n ∈ app dSeq (succ n)`,
   - `app (app eSeq n) (app dSeq n) ≠ app dSeq n ∧ ∀ α ∈ app dSeq n, κ ⊆ α → app (app eSeq n) α = α`,
   - Pairwise distinctness: `∀ m n ∈ omega V, m ∈ n → app eSeq m ≠ app eSeq n`.
2. **`no_1extendible_intI3_with_r0_fixed_laver_iterate_on_VsigmaO`** (Theorem 2, `⊢ False`):
   For every `n ∈ omega V`, `app r₀ (app eSeq n) = app eSeq n → False`.
3. **`oneExtendible_intI3_laver_above_kappa_crit_sup_elem_and_dichotomy`** (Theorem 3):
   `Ord δ_∞ ∧ IsLimitOrd δ_∞ ∧ δ* ∈ δ_∞ ∧ δ_∞ ⊆ σ_O ∧ app r₀ δ_∞ = δ_∞ ∧
    Elementary (vRank δ_∞) (graph (vRank δ_∞) (app r₀)) ∧ (δ_∞ ∈ ρ ∅ ∨ δ_∞ = σ_O)`.
4. **`Bk.ModelsZFAxioms.*` lifts** for all three main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRLaverSelfAppAboveKappaCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementary-Embedding & Relativization Helpers over `vRank H` -/

private theorem isVM_tr211 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_211 {p : V → V → Prop}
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

private theorem up_emb2_211 {p : V → V → V → Prop}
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

private theorem up_emb3_211 {p : V → V → V → V → Prop}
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

private theorem elem_fixes_empty_211 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_211 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_211 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_211 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_211 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_211 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_211 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_211 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_211 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_211 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_211 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr211 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_211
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

private theorem elem_app_eq_211 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f) (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have dpMem : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => op i.1.1.2 i.1.2 ∈ i.2) :=
    UP.opMem isVM_tr211 UT.last.old.old UT.last.old .last
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_211 (p := fun _ a b c => op a b ∈ c) dpMem cH er hx hy hf).mp hmem
  have dpU : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
    UP.all (UP.imp (UP.opMem isVM_tr211 UT.last.old.old .last UT.last.old.old.old)
      (UP.eq .last UT.last.old))
  have h2 := (up_emb3_211 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
    dpU cH er hf hx hy).mp huniq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_inj_211 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (heq : app r x = app r y) : x = y :=
  (up_emb2_211 (p := fun _ a b => a = b) (UP.eq UT.last.old .last) cH er hx hy).mpr heq

private theorem elem_ord_self_sub_211 {H r α : V} (cH : ClosedRank H)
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
      (up_emb1_211 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
        cH er hβM).mp ((isOrdM_iff hTH hβM).mpr oβ)
  have oγ : Ord γ := oH.mem hγH
  have o_rγ : Ord (app r γ) := o_rβ.mem hrγ_lt
  rcases oγ.trichotomy o_rγ with h | h | h
  · exact o_rβ.1 _ hrγ_lt _ h
  · rwa [h]
  · exact (mem_not_self _ (hγ_le _ h)).elim

private def swapTop2_211 {ι : Type} : Option (Option ι) → Option (Option ι)
  | none => some none
  | some none => none
  | some (some i) => some (some i)

private def Formula.rel2_211 : {ι : Type} → Formula ι → Formula (Option ι)
  | _, .mem i j => .mem (some i) (some j)
  | _, .eq i j => .eq (some i) (some j)
  | _, .neg φ => .neg φ.rel2_211
  | _, .and φ ψ => .and φ.rel2_211 ψ.rel2_211
  | _, .all φ => .all (.imp (.mem none (some none)) (φ.rel2_211.ren swapTop2_211))

private theorem sat_ren_local_211 {M : V} {α β : Type} (φ : Formula α)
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

private theorem Formula.sat_rel2_211 {M N : V} (hM : TransSet M) (hMN : M ∈ N)
    (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.sat M v ↔ φ.rel2_211.sat N (extendEnv v M))
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel2_211 hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel2_211 hM hMN hN φ v hv) (Formula.sat_rel2_211 hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel2_211, Formula.sat, Formula.sat_imp]
      constructor
      · intro h x _ hxM
        refine (sat_ren_local_211 (M := N) φ.rel2_211 swapTop2_211
          (extendEnv (extendEnv v M) x)).mpr ?_
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_211) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel2_211 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mp (h x hxM)
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := (sat_ren_local_211 (M := N) φ.rel2_211 swapTop2_211
          (extendEnv (extendEnv v M) x)).mp (h x hxN hxM)
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_211) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel2_211 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mpr h1

private theorem elementary_restrict_fixed_rank_211 {H r lam : V}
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
    have h1 := (up_emb2_211 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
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
    have hL := Formula.sat_rel2_211 (trans_vRank olam) hVlamM hM φ v hv
    have hv' : ∀ i, app r' (v i) ∈ vRank lam := fun i => hr'_fun.app (hv i)
    have hR := Formula.sat_rel2_211 (trans_vRank olam) hVlamM hM φ (fun i => app r' (v i)) hv'
    have hvM : ∀ i, extendEnv v (vRank lam) i ∈ vRank H := fun
      | none => hVlamM
      | some i => hM _ hVlamM _ (hv i)
    have hmid := er.2 φ.rel2_211 (extendEnv v (vRank lam)) hvM
    have heq : (fun i => app r (extendEnv v (vRank lam) i)) =
        extendEnv (fun i => app r' (v i)) (vRank lam) := by
      funext i; cases i with
      | none => exact hr_Vlam
      | some j => exact (happ (v j) (hv j)).symm
    rw [heq] at hmid
    exact hL.trans (hmid.trans hR.symm)
  exact ⟨⟨hr'_fun, helem⟩, happ, hr_Vlam⟩

/-! ## Section 2: Pushing `Elementary X e` Along `iterOrdSeq r e₀` via Pure `ZF` -/

private def updFn211 {ι : Type} [DecidableEq ι] (v : ι → V) (a : ι) (x : V) : ι → V :=
  fun b => if b = a then x else v b

private def Formula.finVars211 : {ι : Type} → Formula ι → List ι
  | _, .mem i j => [i, j]
  | _, .eq i j => [i, j]
  | _, .neg φ => φ.finVars211
  | _, .and φ ψ => φ.finVars211 ++ ψ.finVars211
  | _, .all φ => φ.finVars211.filterMap id

private theorem Formula.sat_congr211 {M : V} {ι : Type} (φ : Formula ι)
    {v w : ι → V} (h : ∀ i, i ∈ φ.finVars211 → v i = w i) :
    φ.sat M v ↔ φ.sat M w := by
  induction φ with
  | mem i j =>
    simp only [Formula.sat]
    rw [h i (by simp [Formula.finVars211]), h j (by simp [Formula.finVars211])]
  | eq i j =>
    simp only [Formula.sat]
    rw [h i (by simp [Formula.finVars211]), h j (by simp [Formula.finVars211])]
  | neg φ ih => exact not_congr (ih h)
  | and φ ψ ih₁ ih₂ =>
    exact and_congr
      (ih₁ fun i hi => h i (List.mem_append_left _ hi))
      (ih₂ fun i hi => h i (List.mem_append_right _ hi))
  | all φ ih =>
    simp only [Formula.sat]
    refine forall_congr' fun x => imp_congr_right fun _ => ih fun a ha => ?_
    cases a with
    | none => rfl
    | some i =>
      exact h i (List.mem_filterMap.mpr ⟨some i, ha, rfl⟩)

private theorem UP_formulaSat211 {ι : Type} (φ : Formula ι)
    (hTr : ∀ M : V, IsVModel M → TransSet M) :
    ∀ {Γ : Ctx V} (X : V → Γ.I → V) (_ : UT IsVModel Γ X)
      (v : ι → V → Γ.I → V) (_ : ∀ a, UT IsVModel Γ (v a)),
      UP IsVModel Γ (fun M i => φ.sat (X M i) (fun a => v a M i)) := by
  induction φ with
  | mem i j => intro Γ X _ v hv; exact UP.mem (hv i) (hv j)
  | eq i j => intro Γ X _ v hv; exact UP.eq (hv i) (hv j)
  | neg φ ih => intro Γ X hX v hv; exact UP.neg (ih X hX v hv)
  | and φ ψ ih₁ ih₂ => intro Γ X hX v hv; exact UP.and (ih₁ X hX v hv) (ih₂ X hX v hv)
  | all φ ih =>
    intro Γ X hX v hv
    refine UP.ball hTr hX ?_
    have h := ih (Γ := Γ.more) (fun M p => X M p.1) hX.old
      (fun a => match a with
        | none => fun _ p => p.2
        | some i => fun M p => v i M p.1)
      (fun a => match a with
        | none => UT.last
        | some i => (hv i).old)
    have heq : (fun M (i : Γ.more.I) => Formula.sat (X M i.1) φ (fun a =>
        (match a with
          | none => fun _ (p : Γ.more.I) => p.2
          | some j => fun M (p : Γ.more.I) => v j M p.1) M i)) =
      (fun M (i : Γ.more.I) => Formula.sat (X M i.1) φ (extendEnv (fun a => v a M i.1) i.2)) := by
      funext M i; congr 1; funext a; cases a <;> rfl
    rwa [heq] at h

private theorem DP_formulaSat211 {ι : Type} (φ : Formula ι) :
    ∀ {Γ : Ctx V} (X : Γ.I → V) (_ : DT Γ X)
      (v : ι → Γ.I → V) (_ : ∀ a, DT Γ (v a)),
      DP Γ (fun i => φ.sat (X i) (fun a => v a i)) := by
  induction φ with
  | mem i j => intro Γ X _ v hv; exact DP.mem (hv i) (hv j)
  | eq i j => intro Γ X _ v hv; exact DP.eq (hv i) (hv j)
  | neg φ ih => intro Γ X hX v hv; exact DP.neg (ih X hX v hv)
  | and φ ψ ih₁ ih₂ => intro Γ X hX v hv; exact DP.and (ih₁ X hX v hv) (ih₂ X hX v hv)
  | all φ ih =>
    intro Γ X hX v hv
    refine DP.all (DP.imp (DP.mem .last hX.old) ?_)
    have h := ih (Γ := Γ.more) (fun p => X p.1) hX.old
      (fun a => match a with
        | none => fun p => p.2
        | some i => fun p => v i p.1)
      (fun a => match a with
        | none => DT.last
        | some i => (hv i).old)
    have heq : (fun (i : Γ.more.I) => Formula.sat (X i.1) φ (fun a =>
        (match a with
          | none => fun (p : Γ.more.I) => p.2
          | some j => fun (p : Γ.more.I) => v j p.1) i)) =
      (fun (i : Γ.more.I) => Formula.sat (X i.1) φ (extendEnv (fun a => v a i.1) i.2)) := by
      funext i; congr 1; funext a; cases a <;> rfl
    rwa [heq] at h

private def evalRelSat211 {ι : Type} [DecidableEq ι] (L : List ι) (φ : Formula ι)
    (X e : V) : (ι → V) → (ι → V) → Prop :=
  match L with
  | [] => fun v w => φ.sat X v ↔ φ.sat X w
  | a :: rest => fun v w =>
    ∀ x, x ∈ X → ∀ y, y ∈ X → op x y ∈ e →
      evalRelSat211 rest φ X e (updFn211 v a x) (updFn211 w a y)

private theorem UP_evalRelSat211 {ι : Type} [DecidableEq ι]
    (L : List ι) (φ : Formula ι) :
    ∀ {Γ : Ctx V} (X e : V → Γ.I → V) (_ : UT IsVModel Γ X) (_ : UT IsVModel Γ e)
      (v w : ι → V → Γ.I → V) (_ : ∀ a, UT IsVModel Γ (v a)) (_ : ∀ a, UT IsVModel Γ (w a)),
      UP IsVModel Γ (fun M i => evalRelSat211 L φ (X M i) (e M i) (fun a => v a M i) (fun a => w a M i)) := by
  induction L with
  | nil =>
    intro Γ X e hX he v w hv hw
    exact UP.iff
      (UP_formulaSat211 φ isVM_tr211 X hX v hv)
      (UP_formulaSat211 φ isVM_tr211 X hX w hw)
  | cons a rest ih =>
    intro Γ X e hX he v w hv hw
    dsimp only [evalRelSat211]
    refine UP.ball isVM_tr211 hX ?_
    refine UP.ball isVM_tr211 hX.old ?_
    refine UP.imp (UP.opMem isVM_tr211 UT.last.old UT.last he.old.old) ?_
    have hv' : ∀ b, UT IsVModel Γ.more.more (fun M p => updFn211 (fun c => v c M p.1.1) a p.1.2 b) := by
      intro b
      by_cases hba : b = a
      · subst hba
        simpa [updFn211] using (UT.last.old : UT IsVModel Γ.more.more (fun _ p => p.1.2))
      · simpa [updFn211, hba] using (hv b).old.old
    have hw' : ∀ b, UT IsVModel Γ.more.more (fun M p => updFn211 (fun c => w c M p.1.1) a p.2 b) := by
      intro b
      by_cases hba : b = a
      · subst hba
        simpa [updFn211] using (UT.last : UT IsVModel Γ.more.more (fun _ p => p.2))
      · simpa [updFn211, hba] using (hw b).old.old
    exact ih (Γ := Γ.more.more) (fun M p => X M p.1.1) (fun M p => e M p.1.1) hX.old.old he.old.old
      (fun b M p => updFn211 (fun c => v c M p.1.1) a p.1.2 b)
      (fun b M p => updFn211 (fun c => w c M p.1.1) a p.2 b)
      hv' hw'

private theorem DP_evalRelSat211 {ι : Type} [DecidableEq ι]
    (L : List ι) (φ : Formula ι) :
    ∀ {Γ : Ctx V} (X e : Γ.I → V) (_ : DT Γ X) (_ : DT Γ e)
      (v w : ι → Γ.I → V) (_ : ∀ a, DT Γ (v a)) (_ : ∀ a, DT Γ (w a)),
      DP Γ (fun i => evalRelSat211 L φ (X i) (e i) (fun a => v a i) (fun a => w a i)) := by
  induction L with
  | nil =>
    intro Γ X e hX he v w hv hw
    exact DP.iff
      (DP_formulaSat211 φ X hX v hv)
      (DP_formulaSat211 φ X hX w hw)
  | cons a rest ih =>
    intro Γ X e hX he v w hv hw
    dsimp only [evalRelSat211]
    refine DP.all (DP.imp (DP.mem .last hX.old) ?_)
    refine DP.all (DP.imp (DP.mem .last hX.old.old) ?_)
    refine DP.imp (DP.mem (op_df DT.last.old DT.last) he.old.old) ?_
    have hv' : ∀ b, DT Γ.more.more (fun p => updFn211 (fun c => v c p.1.1) a p.1.2 b) := by
      intro b
      by_cases hba : b = a
      · subst hba
        simpa [updFn211] using (DT.last.old : DT Γ.more.more (fun p => p.1.2))
      · simpa [updFn211, hba] using (hv b).old.old
    have hw' : ∀ b, DT Γ.more.more (fun p => updFn211 (fun c => w c p.1.1) a p.2 b) := by
      intro b
      by_cases hba : b = a
      · subst hba
        simpa [updFn211] using (DT.last : DT Γ.more.more (fun p => p.2))
      · simpa [updFn211, hba] using (hw b).old.old
    exact ih (Γ := Γ.more.more) (fun p => X p.1.1) (fun p => e p.1.1) hX.old.old he.old.old
      (fun b p => updFn211 (fun c => v c p.1.1) a p.1.2 b)
      (fun b p => updFn211 (fun c => w c p.1.1) a p.2 b)
      hv' hw'

private theorem evalRelSat211_of_elem {ι : Type} [DecidableEq ι]
    (L : List ι) (φ : Formula ι) {X e : V} (he : Elementary X e)
    (v : ι → V) (hv : ∀ i, v i ∈ X) :
    evalRelSat211 L φ X e v (fun i => app e (v i)) := by
  induction L generalizing v with
  | nil =>
    exact he.2 φ v hv
  | cons a rest ih =>
    intro x hx y hy hxy
    have hyeq : y = app e x := (he.1.op_mem.mp hxy).2
    subst hyeq
    have hupd : updFn211 (fun i => app e (v i)) a (app e x) =
        fun i => app e (updFn211 v a x i) := by
      funext b
      by_cases hba : b = a
      · subst hba; simp [updFn211]
      · simp [updFn211, hba]
    rw [hupd]
    exact ih (updFn211 v a x) (fun i => by
      by_cases hia : i = a
      · subst hia; simpa [updFn211] using hx
      · simpa [updFn211, hia] using hv i)

private theorem elem_of_evalRelSat211 {ι : Type} [DecidableEq ι]
    (L : List ι) (φ : Formula ι) {X e : V} (hef : IsFun e X X)
    (v₀ w₀ v : ι → V) (hv : ∀ i, v i ∈ X)
    (hv₀ : ∀ i, i ∈ φ.finVars211 → i ∉ L → v i = v₀ i)
    (hw₀ : ∀ i, i ∈ φ.finVars211 → i ∉ L → app e (v i) = w₀ i)
    (h : evalRelSat211 L φ X e v₀ w₀) :
    φ.sat X v ↔ φ.sat X (fun i => app e (v i)) := by
  induction L generalizing v₀ w₀ with
  | nil =>
    have h1 := Formula.sat_congr211 (M := X) φ fun i hi => hv₀ i hi (by simp)
    have h2 := Formula.sat_congr211 (M := X) φ fun i hi => hw₀ i hi (by simp)
    exact h1.trans (h.trans h2.symm)
  | cons a rest ih =>
    have hstep := h (v a) (hv a) (app e (v a)) (hef.app (hv a)) (hef.op_mem.mpr ⟨hv a, rfl⟩)
    refine ih (updFn211 v₀ a (v a)) (updFn211 w₀ a (app e (v a))) ?_ ?_ hstep
    · intro i hi hni
      by_cases hia : i = a
      · subst hia; simp [updFn211]
      · simp only [updFn211, hia, ↓reduceIte]
        exact hv₀ i hi (by simp [hia, hni])
    · intro i hi hni
      by_cases hia : i = a
      · subst hia; simp [updFn211]
      · simp only [updFn211, hia, ↓reduceIte]
        exact hw₀ i hi (by simp [hia, hni])

private theorem elem_iter_on_fixed_set_211 {H r X e₀ : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hXM : X ∈ vRank H) (hXfix : app r X = X) (h0X : (∅ : V) ∈ X)
    (he₀M : e₀ ∈ vRank H) (ee₀ : Elementary X e₀) :
    let eSeq := iterOrdSeq r e₀
    ∀ n, n ∈ omega V → app eSeq n ∈ vRank H ∧ Elementary X (app eSeq n) := by
  intro eSeq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dr : T₁ (app r) := by definable
  have he_zero : app eSeq ∅ = e₀ := by unfold eSeq iterOrdSeq; rw [omegaRec_zero dr]
  have he_succ : ∀ n, n ∈ omega V → app eSeq (succ n) = app r (app eSeq n) := fun n hn => by
    unfold eSeq iterOrdSeq; rw [omegaRec_succ dr hn]
  have hall_fun : ∀ n, n ∈ omega V → app eSeq n ∈ vRank H ∧ IsFun (app eSeq n) X X := by
    refine omega_induction (fun n => app eSeq n ∈ vRank H ∧ IsFun (app eSeq n) X X)
      (by unfold eSeq iterOrdSeq; definable)
      ⟨he_zero ▸ he₀M, he_zero ▸ ee₀.1⟩ ?_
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
      have h := (up_emb2_211 (p := fun M f' X' => IsFunM M f' X' X')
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
      refine ⟨?_, ?_⟩
      · refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
        · obtain ⟨a, ha, b, hb, rfl⟩ := hpair z hz
          exact (mem_graph (by definable)).mpr ⟨a, ha, by rw [happ_eq a ha b hb hz]⟩
        · obtain ⟨a, ha, rfl⟩ := (mem_graph (by definable)).mp hz
          obtain ⟨b, hb, hmem_b, _⟩ := htot a ha
          rwa [happ_eq a ha b hb hmem_b]
      · intro a ha
        obtain ⟨b, hb, hmem_b, _⟩ := htot a ha
        rwa [happ_eq a ha b hb hmem_b]
    exact ⟨hmem, hfun⟩
  have h0fix : app r ∅ = ∅ := elem_fixes_empty_211 cH er
  have h0M : (∅ : V) ∈ vRank H := hTH _ hXM _ h0X
  intro n hn
  refine ⟨(hall_fun n hn).1, (hall_fun n hn).2, ?_⟩
  intro ι φ v hv
  classical
  let L := φ.finVars211
  let c₀ : ι → V := fun _ => ∅
  have hP : ∀ k, k ∈ omega V → evalRelSat211 L φ X (app eSeq k) c₀ c₀ := by
    have dP : D₁ (fun k => evalRelSat211 L φ X (app eSeq k) c₀ c₀) := fun {Γ} x hx => by
      have de : DT Γ (fun i => app eSeq (x i)) := by
        have h : T₁ (app eSeq) := by unfold eSeq iterOrdSeq; definable
        exact h hx
      exact DP_evalRelSat211 L φ (fun _ => X) (fun i => app eSeq (x i))
        (by definable) de (fun a _ => c₀ a) (fun a _ => c₀ a)
        (fun a => by definable) (fun a => by definable)
    refine omega_induction (fun k => evalRelSat211 L φ X (app eSeq k) c₀ c₀) dP ?_ ?_
    · rw [he_zero]
      have h0e : ∀ i, i ∈ φ.finVars211 → c₀ i = ∅ := fun _ _ => rfl
      have hev := evalRelSat211_of_elem L φ ee₀ c₀ (fun _ => h0X)
      -- Since every variable in φ.finVars211 is in L, c₀ and (fun i => app e₀ (c₀ i)) are both overwritten!
      have hcongr : ∀ (L' : List ι) (v₁ v₂ w₁ w₂ : ι → V),
          (∀ i, i ∈ φ.finVars211 → i ∉ L' → v₁ i = v₂ i ∧ w₁ i = w₂ i) →
          (evalRelSat211 L' φ X e₀ v₁ w₁ ↔ evalRelSat211 L' φ X e₀ v₂ w₂) := by
        intro L'
        induction L' with
        | nil =>
          intro v₁ v₂ w₁ w₂ h
          exact iff_congr
            (Formula.sat_congr211 φ fun i hi => (h i hi (by simp)).1)
            (Formula.sat_congr211 φ fun i hi => (h i hi (by simp)).2)
        | cons a rest ihL =>
          intro v₁ v₂ w₁ w₂ h
          exact forall_congr' fun x => imp_congr_right fun _ =>
            forall_congr' fun y => imp_congr_right fun _ =>
              imp_congr_right fun _ => ihL _ _ _ _ fun i hi hni => by
                by_cases hia : i = a
                · subst hia; simp [updFn211]
                · simp only [updFn211, hia, ↓reduceIte]
                  exact h i hi (by simp [hia, hni])
      exact (hcongr L c₀ c₀ (fun i => app e₀ (c₀ i)) c₀
        (fun i hi hni => (hni hi).elim)).mp hev
    · intro k hk ih
      rw [he_succ k hk]
      have hekM : app eSeq k ∈ vRank H := (hall_fun k hk).1
      have dp := UP_evalRelSat211 (Γ := ((Ctx.nil V).more.more).more) L φ
        (fun _ i => i.1.1.2) (fun _ i => i.1.2)
        UT.last.old.old UT.last.old
        (fun _ _ i => i.2) (fun _ _ i => i.2)
        (fun _ => UT.last) (fun _ => UT.last)
      have h := (up_emb3_211
        (p := fun _ X' e' z' => evalRelSat211 L φ X' e' (fun _ => z') (fun _ => z'))
        dp cH er hXM hekM h0M).mp ih
      rwa [hXfix, h0fix] at h
  exact elem_of_evalRelSat211 L φ (hall_fun n hn).2 c₀ c₀ v hv
    (fun i hi hni => (hni hi).elim) (fun i hi hni => (hni hi).elim) (hP n hn)

/-! ## Section 3: Main Wave 101 Pure-`ZF` Theorems -/

/-- **Theorem 1 (`Wave 101 Gen-211`)**:
From a single `1-ext(κ, H, p)` witness + `IsIntElem (vRank κ) q`, let
`r₀ := app p t₀`, `ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`e₀ := graph (vRank σ_O) (app r₀)`, and `eSeq := iterOrdSeq r₀ e₀`.
Then there exists `δ* ∈ σ_O` with `κ ∈ δ*`, `δ* ∈ app r₀ δ*`, and
`∀ α ∈ δ*, κ ⊆ α → app r₀ α = α` such that, letting `dSeq := iterOrdSeq r₀ δ*`:
for every `n ∈ omega V`:
- `app eSeq n ∈ vRank H ∧ Elementary (vRank σ_O) (app eSeq n)`,
- `app dSeq n ∈ σ_O ∧ κ ∈ app dSeq n ∧ app dSeq n ∈ app dSeq (succ n)`,
- `app (app eSeq n) (app dSeq n) ≠ app dSeq n ∧ ∀ α ∈ app dSeq n, κ ⊆ α → app (app eSeq n) α = α`,
- Pairwise distinctness: `∀ m n ∈ omega V, m ∈ n → app eSeq m ≠ app eSeq n`. -/
theorem oneExtendible_intI3_forces_laver_self_app_above_kappa_crit_chain
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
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
      let e₀ := graph (vRank σ_O) (app r₀)
      let eSeq := iterOrdSeq r₀ e₀
      ∃ δstar,
        δstar ∈ σ_O ∧ κ ∈ δstar ∧ δstar ∈ app r₀ δstar ∧
        (∀ α, α ∈ δstar → κ ⊆ α → app r₀ α = α) ∧
        let dSeq := iterOrdSeq r₀ δstar
        (∀ n, n ∈ omega V →
          app eSeq n ∈ vRank H ∧
          Elementary (vRank σ_O) (app eSeq n) ∧
          app dSeq n ∈ σ_O ∧
          κ ∈ app dSeq n ∧
          app dSeq n ∈ app dSeq (succ n) ∧
          app (app eSeq n) (app dSeq n) ≠ app dSeq n ∧
          (∀ α, α ∈ app dSeq n → κ ⊆ α → app (app eSeq n) α = α)) ∧
        (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app eSeq m ≠ app eSeq n) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let e₀ : V := graph (vRank σ_O) (app r₀)
  let eSeq : V := iterOrdSeq r₀ e₀
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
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
    hmemKS _ (hmem_all n hn).1
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_211 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_211 cH er₀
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
      UP.ball isVM_tr211 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr211 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_211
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
          UP.all (UP.imp (UP.opMem isVM_tr211 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_211
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_211 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_211 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  -- e₀ ∈ vRank H and Elementary (vRank σ_O) e₀
  obtain ⟨ee₀, he₀_app, hVσ_fix⟩ := elementary_restrict_fixed_rank_211 cH er₀ oσ hσH hσ_fix
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  have he₀M : e₀ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hVσM hVσM) e₀ (mem_funcs.mpr ee₀.1)
  have h0Vσ : (∅ : V) ∈ vRank σ_O :=
    ord_mem_vRank oσ (oσ.1 _ (hρ_mem_σ ∅ empty_mem_omega) _ (by
      have oρ0 : Ord (ρ ∅) := hρ_ord ∅ empty_mem_omega
      rcases oρ0.trichotomy (ord_omega.mem empty_mem_omega) with h | h | h
      · exact (not_mem_empty _ h).elim
      · exfalso
        have h0f : app r₀ ∅ = ∅ := elem_fixes_empty_211 cH er₀
        have : app r₀ (ρ ∅) = ρ ∅ := by rw [← h] at h0f; exact h0f
        have hlt : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
        rw [← hρ_shift ∅ empty_mem_omega, this] at hlt
        exact mem_not_self _ hlt
      · exact h))
  have he_all := elem_iter_on_fixed_set_211 cH er₀ hVσM hVσ_fix h0Vσ he₀M ee₀
  -- Existence of δ* by foundation on S := sep σ_O (fun δ => κ ⊆ δ ∧ app r₀ δ ≠ δ)
  have hκ_sub_ρ0 : κ ⊆ ρ ∅ := by
    have h := oneExtendible_kappa_sub_kRank_trace oκ oH ep cp
    have hu0 : app uSeq ∅ = trace p κ κ := by
      unfold uSeq iterOrdSeq; rw [omegaRec_zero (by definable)]
    simpa [ρ, hu0] using h
  let S := sep σ_O (fun δ => κ ⊆ δ ∧ app r₀ δ ≠ δ)
  have hρ0_S : ρ ∅ ∈ S := (mem_sep (by definable)).mpr
    ⟨hρ_mem_σ ∅ empty_mem_omega, hκ_sub_ρ0, fun heq => by
      have h1 := hρ_shift ∅ empty_mem_omega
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
  have hκ_lt_δ : κ ∈ δstar := by
    rcases oκ.trichotomy oδ with h | h | h
    · exact h
    · exact (hδ_mov (h ▸ hfixκ)).elim
    · exact (mem_not_self _ (hκ_sub_δ _ h)).elim
  have hδ_lt_rδ : δstar ∈ app r₀ δstar := by
    have hle : δstar ⊆ app r₀ δstar := elem_ord_self_sub_211 cH er₀ hδH
    have o_rδ : Ord (app r₀ δstar) :=
      (isOrdM_iff hTH (er₀.1.app hδM)).mp <|
        (up_emb1_211 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
          cH er₀ hδM).mp ((isOrdM_iff hTH hδM).mpr oδ)
    rcases oδ.trichotomy o_rδ with h | h | h
    · exact h
    · exact (hδ_mov h.symm).elim
    · exact (mem_not_self _ (hle _ h)).elim
  have hδ_least : ∀ α, α ∈ δstar → κ ⊆ α → app r₀ α = α := by
    intro α hαδ hκα
    exact Classical.byContradiction fun hne => by
      have hασ : α ∈ σ_O := oσ.1 _ hδσ _ hαδ
      exact hδmin α hαδ ((mem_sep (by definable)).mpr ⟨hασ, hκα, hne⟩)
  -- dSeq properties by omega_induction
  let dSeq := iterOrdSeq r₀ δstar
  have dr₀ : T₁ (app r₀) := by definable
  have hd_zero : app dSeq ∅ = δstar := by unfold dSeq iterOrdSeq; rw [omegaRec_zero dr₀]
  have hd_succ : ∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n) := fun n hn => by
    unfold dSeq iterOrdSeq; rw [omegaRec_succ dr₀ hn]
  have he_zero : app eSeq ∅ = e₀ := by unfold eSeq iterOrdSeq; rw [omegaRec_zero dr₀]
  have he_succ : ∀ n, n ∈ omega V → app eSeq (succ n) = app r₀ (app eSeq n) := fun n hn => by
    unfold eSeq iterOrdSeq; rw [omegaRec_succ dr₀ hn]
  have hchain : ∀ n, n ∈ omega V →
      app dSeq n ∈ σ_O ∧
      κ ∈ app dSeq n ∧
      app dSeq n ∈ app dSeq (succ n) ∧
      app (app eSeq n) (app dSeq n) ≠ app dSeq n ∧
      (∀ α, α ∈ app dSeq n → κ ⊆ α → app (app eSeq n) α = α) := by
    refine omega_induction
      (fun n => app dSeq n ∈ σ_O ∧ κ ∈ app dSeq n ∧ app dSeq n ∈ app dSeq (succ n) ∧
        app (app eSeq n) (app dSeq n) ≠ app dSeq n ∧
        (∀ α, α ∈ app dSeq n → κ ⊆ α → app (app eSeq n) α = α))
      (by unfold dSeq eSeq iterOrdSeq; definable) ?_ ?_
    · refine ⟨hd_zero ▸ hδσ, hd_zero ▸ hκ_lt_δ, ?_, ?_, ?_⟩
      · rw [hd_succ ∅ empty_mem_omega, hd_zero]; exact hδ_lt_rδ
      · rw [he_zero, hd_zero, he₀_app δstar (ord_mem_vRank oσ hδσ)]; exact hδ_mov
      · intro α hα hκα
        rw [hd_zero] at hα
        rw [he_zero, he₀_app α (ord_mem_vRank oσ (oσ.1 _ hδσ _ hα))]
        exact hδ_least α hα hκα
    · intro n hn ⟨hdσ, hκd, hd_lt, hmov, hleast⟩
      have hdM : app dSeq n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH hdσ)
      have hdsM : app dSeq (succ n) ∈ vRank H := by rw [hd_succ n hn]; exact er₀.1.app hdM
      have henM : app eSeq n ∈ vRank H := (he_all n hn).1
      have henF : IsFun (app eSeq n) (vRank σ_O) (vRank σ_O) := (he_all n hn).2.1
      have hds_σ : app dSeq (succ n) ∈ σ_O := by
        rw [hd_succ n hn]
        have h := (up_emb2_211 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er₀ hdM hσVH).mp hdσ
        rwa [hσ_fix] at h
      have hκ_ds : κ ∈ app dSeq (succ n) := by
        rw [hd_succ n hn]
        have h := (up_emb2_211 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er₀ hκM hdM).mp hκd
        rwa [hfixκ] at h
      have hds_lt : app dSeq (succ n) ∈ app dSeq (succ (succ n)) := by
        rw [hd_succ (succ n) (succ_mem_omega hn)]
        have h := (er₀.toElemEmb.preserves hdM hdsM).mp hd_lt
        rwa [← hd_succ n hn] at h
      have hds_mov : app (app eSeq (succ n)) (app dSeq (succ n)) ≠ app dSeq (succ n) := by
        rw [he_succ n hn, hd_succ n hn]
        have hdVσ : app dSeq n ∈ vRank σ_O := ord_mem_vRank oσ hdσ
        have hyVσ : app (app eSeq n) (app dSeq n) ∈ vRank σ_O := henF.app hdVσ
        have hyM : app (app eSeq n) (app dSeq n) ∈ vRank H := hTH _ hVσM _ hyVσ
        have happ := elem_app_eq_211 cH er₀ henM hdM hyM (henF.op_mem.mpr ⟨hdVσ, rfl⟩)
          (fun z _ hz => (henF.op_mem.mp hz).2)
        rw [happ]
        intro heq
        exact hmov (elem_inj_211 cH er₀ hyM hdM heq)
      have hds_least : ∀ α, α ∈ app dSeq (succ n) → κ ⊆ α → app (app eSeq (succ n)) α = α := by
        have dpL : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ α, α ∈ i.1.2 →
              (∀ z, z ∈ M → z ∈ i.1.1.2 → z ∈ α) → op α α ∈ i.2) :=
          UP.ball isVM_tr211 UT.last.old
            (UP.imp (UP.all (UP.imp (UP.mem .last UT.last.old.old.old.old) (UP.mem .last UT.last.old)))
              (UP.opMem isVM_tr211 .last .last UT.last.old))
        have hsrc : ∀ α, α ∈ app dSeq n →
            (∀ z, z ∈ vRank H → z ∈ κ → z ∈ α) → op α α ∈ app eSeq n := by
          intro α hα hsub
          have hκα : κ ⊆ α := fun z hz => hsub z (hTH _ hκM _ hz) hz
          have hαVσ : α ∈ vRank σ_O := ord_mem_vRank oσ (oσ.1 _ hdσ _ hα)
          exact henF.op_mem.mpr ⟨hαVσ, (hleast α hα hκα).symm⟩
        have htgt := (up_emb3_211
          (p := fun M k' d' e' => ∀ α, α ∈ d' → (∀ z, z ∈ M → z ∈ k' → z ∈ α) → op α α ∈ e')
          dpL cH er₀ hκM hdM henM).mp hsrc
        rw [hfixκ, ← hd_succ n hn, ← he_succ n hn] at htgt
        intro α hα hκα
        have hop := htgt α hα (fun z _ hz => hκα z hz)
        exact ((he_all (succ n) (succ_mem_omega hn)).2.1.op_mem.mp hop).2.symm
      exact ⟨hds_σ, hκ_ds, hds_lt, hds_mov, hds_least⟩
  have hmono : ∀ n, n ∈ omega V → ∀ m, m ∈ n → app dSeq m ∈ app dSeq n := by
    refine omega_induction (fun n => ∀ m, m ∈ n → app dSeq m ∈ app dSeq n)
      (by unfold dSeq iterOrdSeq; definable)
      (fun m hm => (not_mem_empty m hm).elim) ?_
    intro n hn ih m hm
    rcases mem_succ.mp hm with hmn | rfl
    · exact (oσ.mem (hchain (succ n) (succ_mem_omega hn)).1).mem_trans
        (hchain n hn).2.2.1 (ih m hmn)
    · exact (hchain m hn).2.2.1
  have hpair : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app eSeq m ≠ app eSeq n := by
    intro m hm n hn hmn heq
    have hd_lt : app dSeq m ∈ app dSeq n := hmono n hn m hmn
    have hκ_sub : κ ⊆ app dSeq m :=
      (oσ.mem (hchain m hm).1).1 κ (hchain m hm).2.1
    have hfix := (hchain n hn).2.2.2.2 (app dSeq m) hd_lt hκ_sub
    rw [← heq] at hfix
    exact (hchain m hm).2.2.2.1 hfix
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, δstar, hδσ, hκ_lt_δ, hδ_lt_rδ, hδ_least, ?_, hpair⟩
  intro n hn
  exact ⟨(he_all n hn).1, (he_all n hn).2, (hchain n hn).1, (hchain n hn).2.1,
    (hchain n hn).2.2.1, (hchain n hn).2.2.2.1, (hchain n hn).2.2.2.2⟩

/-- **Theorem 2 (`Wave 101 Gen-211`, `⊢ False`)**:
For every `n ∈ omega V`, `r₀` cannot fix the `n`-th Laver self-application iterate
`app eSeq n` on `V_{σ_O}`. -/
theorem no_1extendible_intI3_with_r0_fixed_laver_iterate_on_VsigmaO
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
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
      let e₀ := graph (vRank σ_O) (app r₀)
      let eSeq := iterOrdSeq r₀ e₀
      ∀ n, n ∈ omega V → app r₀ (app eSeq n) = app eSeq n → False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, _, _, hpair⟩ :=
    oneExtendible_intI3_forces_laver_self_app_above_kappa_crit_chain oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, fun n hn hfix => ?_⟩
  have hstep : app (iterOrdSeq (app p t₀)
      (graph (vRank (un (repl (omega V) (fun n => app (kRank κ κ)
        (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))))) (app (app p t₀)))) (succ n) =
      app (app p t₀) (app (iterOrdSeq (app p t₀)
        (graph (vRank (un (repl (omega V) (fun n => app (kRank κ κ)
          (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))))) (app (app p t₀)))) n) := by
    unfold iterOrdSeq; rw [omegaRec_succ (by definable) hn]
  exact hpair n hn (succ n) (succ_mem_omega hn) (self_mem_succ n) (hfix.symm.trans hstep.symm)

/-- **Theorem 3 (`Wave 101 Gen-211`)**:
Let `δ_∞ := un (repl (omega V) (app dSeq))`. Then in pure `ZF`:
`Ord δ_∞ ∧ IsLimitOrd δ_∞ ∧ δ* ∈ δ_∞ ∧ δ_∞ ⊆ σ_O ∧ app r₀ δ_∞ = δ_∞ ∧
 Elementary (vRank δ_∞) (graph (vRank δ_∞) (app r₀)) ∧ (δ_∞ ∈ ρ ∅ ∨ δ_∞ = σ_O)`. -/
theorem oneExtendible_intI3_laver_above_kappa_crit_sup_elem_and_dichotomy
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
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
      ∃ δstar,
        δstar ∈ σ_O ∧ κ ∈ δstar ∧ δstar ∈ app r₀ δstar ∧
        (∀ α, α ∈ δstar → κ ⊆ α → app r₀ α = α) ∧
        let dSeq := iterOrdSeq r₀ δstar
        let δ_inf := un (repl (omega V) (app dSeq))
        Ord δ_inf ∧
        IsLimitOrd δ_inf ∧
        δstar ∈ δ_inf ∧
        δ_inf ⊆ σ_O ∧
        app r₀ δ_inf = δ_inf ∧
        Elementary (vRank δ_inf) (graph (vRank δ_inf) (app r₀)) ∧
        (δ_inf ∈ ρ ∅ ∨ δ_inf = σ_O) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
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
    hmemKS _ (hmem_all n hn).1
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_211 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hno_fix : ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False := fun α hge hα hfix => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have hαM : α ∈ vRank H := hTH _ hKSM _ (oKS.1 _ (hρ_KS n hn) _ hαn)
    have hstep_sub : ∀ k, k ∈ omega V → ρ k ⊆ α → ρ (succ k) ⊆ α := fun k hk hsub => by
      have hρkM : ρ k ∈ vRank H := hTH _ hKSM _ (hρ_KS k hk)
      have hpres := (up_emb2_211 (UP.isSubM UT.last.old .last) cH er₀ hρkM hαM).mp
        ((isSubM_iff hTH hρkM).mpr hsub)
      have hsub_r : app r₀ (ρ k) ⊆ app r₀ α := (isSubM_iff hTH (er₀.1.app hρkM)).mp hpres
      rwa [hρ_shift k hk, hfix] at hsub_r
    have hall : ∀ k, k ∈ omega V → ρ k ⊆ α :=
      omega_induction (fun k => ρ k ⊆ α) (by definable) hge hstep_sub
    exact mem_not_self α (hall n hn α hαn)
  -- Existence of δ*
  have hκ_sub_ρ0 : κ ⊆ ρ ∅ := by
    have h := oneExtendible_kappa_sub_kRank_trace oκ oH ep cp
    have hu0 : app uSeq ∅ = trace p κ κ := by
      unfold uSeq iterOrdSeq; rw [omegaRec_zero (by definable)]
    simpa [ρ, hu0] using h
  let S := sep σ_O (fun δ => κ ⊆ δ ∧ app r₀ δ ≠ δ)
  have hρ0_S : ρ ∅ ∈ S := (mem_sep (by definable)).mpr
    ⟨hρ_mem_σ ∅ empty_mem_omega, hκ_sub_ρ0, fun heq => by
      have h1 := hρ_shift ∅ empty_mem_omega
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
  have hκ_lt_δ : κ ∈ δstar := by
    rcases oκ.trichotomy oδ with h | h | h
    · exact h
    · exact (hδ_mov (h ▸ hfixκ)).elim
    · exact (mem_not_self _ (hκ_sub_δ _ h)).elim
  have hδ_lt_rδ : δstar ∈ app r₀ δstar := by
    have hle : δstar ⊆ app r₀ δstar := elem_ord_self_sub_211 cH er₀ hδH
    have o_rδ : Ord (app r₀ δstar) :=
      (isOrdM_iff hTH (er₀.1.app hδM)).mp <|
        (up_emb1_211 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
          cH er₀ hδM).mp ((isOrdM_iff hTH hδM).mpr oδ)
    rcases oδ.trichotomy o_rδ with h | h | h
    · exact h
    · exact (hδ_mov h.symm).elim
    · exact (mem_not_self _ (hle _ h)).elim
  have hδ_least : ∀ α, α ∈ δstar → κ ⊆ α → app r₀ α = α := by
    intro α hαδ hκα
    exact Classical.byContradiction fun hne => by
      have hασ : α ∈ σ_O := oσ.1 _ hδσ _ hαδ
      exact hδmin α hαδ ((mem_sep (by definable)).mpr ⟨hασ, hκα, hne⟩)
  -- dSeq and δ_inf
  let dSeq := iterOrdSeq r₀ δstar
  let δ_inf := un (repl (omega V) (app dSeq))
  have dr₀ : T₁ (app r₀) := by definable
  have hd_zero : app dSeq ∅ = δstar := by unfold dSeq iterOrdSeq; rw [omegaRec_zero dr₀]
  have hd_succ : ∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n) := fun n hn => by
    unfold dSeq iterOrdSeq; rw [omegaRec_succ dr₀ hn]
  have hσ_fix : app r₀ σ_O = σ_O := by
    have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
    have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_211 cH er₀
    have hg_fun : IsFun (graph (omega V) ρ) (omega V) σ_O := isFun_graph dρ hρ_mem_σ
    have hgM : graph (omega V) ρ ∈ vRank H :=
      hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσVH) _ (mem_funcs.mpr hg_fun)
    have hfwd_src : ∀ α, α ∈ σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) ρ ∧ α ∈ y := by
      intro α hα
      obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      exact ⟨n, hTH _ hwM _ hn, hn, ρ n, hTH _ hσVH _ (hρ_mem_σ n hn),
        hg_fun.op_mem.mpr ⟨hn, (app_graph dρ hn).symm⟩, hαn⟩
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ α, α ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ α ∈ y) :=
      UP.ball isVM_tr211 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr211 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_211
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
          UP.all (UP.imp (UP.opMem isVM_tr211 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_211
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_211 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_211 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  have hd_props : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O ∧ app dSeq n ∈ app dSeq (succ n) := by
    refine omega_induction (fun n => app dSeq n ∈ σ_O ∧ app dSeq n ∈ app dSeq (succ n))
      (by unfold dSeq iterOrdSeq; definable)
      ⟨hd_zero ▸ hδσ, by rw [hd_succ ∅ empty_mem_omega, hd_zero]; exact hδ_lt_rδ⟩ ?_
    intro n hn ⟨hdσ, hdlt⟩
    have hdM : app dSeq n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH hdσ)
    have hdsM : app dSeq (succ n) ∈ vRank H := by rw [hd_succ n hn]; exact er₀.1.app hdM
    have hds_σ : app dSeq (succ n) ∈ σ_O := by
      rw [hd_succ n hn]
      have h := (up_emb2_211 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er₀ hdM hσVH).mp hdσ
      rwa [hσ_fix] at h
    have hds_lt : app dSeq (succ n) ∈ app dSeq (succ (succ n)) := by
      rw [hd_succ (succ n) (succ_mem_omega hn)]
      have h := (er₀.toElemEmb.preserves hdM hdsM).mp hdlt
      rwa [← hd_succ n hn] at h
    exact ⟨hds_σ, hds_lt⟩
  have dd : T₁ (app dSeq) := by unfold dSeq iterOrdSeq; definable
  have hδi_iff : ∀ α, α ∈ δ_inf ↔ ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α => by
    unfold δ_inf
    exact ⟨fun h => by
        obtain ⟨s, hs, hαs⟩ := mem_un.mp h
        obtain ⟨n, hn, rfl⟩ := (mem_repl dd).mp hs
        exact ⟨n, hn, hαs⟩,
      fun ⟨n, hn, hαn⟩ => mem_un.mpr ⟨app dSeq n, (mem_repl dd).mpr ⟨n, hn, rfl⟩, hαn⟩⟩
  have oδi : Ord δ_inf := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hδi_iff x).mp hx
      exact (hδi_iff y).mpr ⟨n, hn, (oσ.mem (hd_props n hn).1).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hδi_iff x).mp hx
      exact (oσ.mem (hd_props n hn).1).2 x hxn a ha b hb
  have hδstar_in_δi : δstar ∈ δ_inf :=
    (hδi_iff δstar).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, hd_zero ▸ (hd_props ∅ empty_mem_omega).2⟩
  have h0_δstar : (∅ : V) ∈ δstar := by
    rcases (ord_omega.mem empty_mem_omega).trichotomy oδ with h | h | h
    · exact h
    · exfalso; rw [← h] at hκ_lt_δ; exact not_mem_empty κ hκ_lt_δ
    · exact (not_mem_empty _ h).elim
  have hlim_δi : IsLimitOrd δ_inf := by
    refine ⟨oδi, oδi.1 δstar hδstar_in_δi ∅ h0_δstar, ?_⟩
    intro α hα
    obtain ⟨n, hn, hαn⟩ := (hδi_iff α).mp hα
    have hsn_ord : Ord (app dSeq (succ n)) := oσ.mem (hd_props (succ n) (succ_mem_omega hn)).1
    have hlt : app dSeq n ∈ app dSeq (succ n) := (hd_props n hn).2
    have hα_sn : α ∈ app dSeq (succ n) := hsn_ord.1 _ hlt _ hαn
    have hsα_le : succ α ⊆ app dSeq (succ n) := fun z hz => by
      rcases mem_succ.mp hz with h | rfl
      · exact hsn_ord.1 _ hα_sn _ h
      · exact hα_sn
    rcases (oδi.mem hα).succ.trichotomy hsn_ord with h | h | h
    · exact (hδi_iff (succ α)).mpr ⟨succ n, succ_mem_omega hn, h⟩
    · refine (hδi_iff (succ α)).mpr ⟨succ (succ n), succ_mem_omega (succ_mem_omega hn), ?_⟩
      rw [h]; exact (hd_props (succ n) (succ_mem_omega hn)).2
    · exact (mem_not_self _ (hsα_le _ h)).elim
  have hδi_sub_σ : δ_inf ⊆ σ_O := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hδi_iff x).mp hx
    exact oσ.1 _ (hd_props n hn).1 x hxn
  have hδiH : δ_inf ∈ H := by
    rcases oδi.trichotomy oσ with hlt | heq | hgt
    · exact oH.1 _ hσH _ hlt
    · exact heq ▸ hσH
    · exact (mem_not_self _ (hδi_sub_σ _ hgt)).elim
  have hδiVH : δ_inf ∈ vRank H := ord_mem_vRank oH hδiH
  have hδi_fix : app r₀ δ_inf = δ_inf := by
    have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
    have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_211 cH er₀
    have hg_fun : IsFun (graph (omega V) (app dSeq)) (omega V) δ_inf :=
      isFun_graph dd fun n hn => (hδi_iff _).mpr ⟨succ n, succ_mem_omega hn, (hd_props n hn).2⟩
    have hgM : graph (omega V) (app dSeq) ∈ vRank H :=
      hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hδiVH) _ (mem_funcs.mpr hg_fun)
    have hfwd_src : ∀ α, α ∈ δ_inf →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app dSeq) ∧ α ∈ y := by
      intro α hα
      obtain ⟨n, hn, hαn⟩ := (hδi_iff α).mp hα
      have hd_mem : app dSeq n ∈ δ_inf :=
        (hδi_iff _).mpr ⟨succ n, succ_mem_omega hn, (hd_props n hn).2⟩
      exact ⟨n, hTH _ hwM _ hn, hn, app dSeq n, hTH _ hδiVH _ hd_mem,
        hg_fun.op_mem.mpr ⟨hn, (app_graph dd hn).symm⟩, hαn⟩
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ α, α ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ α ∈ y) :=
      UP.ball isVM_tr211 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr211 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_211
      (p := fun M w' g' σ' => ∀ α, α ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ α ∈ y)
      dpFwd cH er₀ hwM hgM hδiVH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun α => ⟨fun hα => ?_, fun hα => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hαy⟩ := hfwd α hα
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hd_mem : app dSeq n ∈ δ_inf :=
        (hδi_iff _).mpr ⟨succ n, succ_mem_omega hn, (hd_props n hn).2⟩
      have hdnM : app dSeq n ∈ vRank H := hTH _ hδiVH _ hd_mem
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) (app dSeq)) →
          z = app r₀ (app dSeq n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr211 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_211
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hdnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dd hn))
        rwa [elem_fixes_mem_omega_211 cH er₀ n hn] at h
      have hyeq : y = app dSeq (succ n) := (huniq y hyM hony).trans (hd_succ n hn).symm
      exact (hδi_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hδi_iff α).mp hα
      have hα_sn : α ∈ app dSeq (succ n) :=
        (oσ.mem (hd_props (succ n) (succ_mem_omega hn)).1).1 _ (hd_props n hn).2 _ hαn
      have hd_mem : app dSeq n ∈ δ_inf :=
        (hδi_iff _).mpr ⟨succ n, succ_mem_omega hn, (hd_props n hn).2⟩
      have hdnM : app dSeq n ∈ vRank H := hTH _ hδiVH _ hd_mem
      have hsub : app dSeq n ⊆ δ_inf := fun β hβ => (hδi_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (app dSeq n) ⊆ app r₀ δ_inf :=
        (up_emb2_211 (UP.isSubM UT.last.old .last) cH er₀ hdnM hδiVH).mp
          ((isSubM_iff hTH hdnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hdnM)).mp
      rw [← hd_succ n hn] at hsub_r
      exact hsub_r α hα_sn
  have hElem_δi : Elementary (vRank δ_inf) (graph (vRank δ_inf) (app r₀)) :=
    (elementary_restrict_fixed_rank_211 cH er₀ oδi hδiH hδi_fix).1
  have hdich : δ_inf ∈ ρ ∅ ∨ δ_inf = σ_O := by
    rcases oδi.trichotomy oσ with hlt | heq | hgt
    · left
      rcases oδi.trichotomy (hρ_ord ∅ empty_mem_omega) with h | h | h
      · exact h
      · exfalso; exact hno_fix δ_inf (fun _ hx => h ▸ hx) hlt hδi_fix
      · exfalso; exact hno_fix δ_inf (fun _ hx => (oδi.1 _ h _ hx)) hlt hδi_fix
    · exact Or.inr heq
    · exact (mem_not_self _ (hδi_sub_σ _ hgt)).elim
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, δstar, hδσ, hκ_lt_δ, hδ_lt_rδ, hδ_least,
    oδi, hlim_δi, hδstar_in_δi, hδi_sub_σ, hδi_fix, hElem_δi, hdich⟩

end OneExtendibleTRLaverSelfAppAboveKappaCliff

/-! ## Section 4: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_forces_laver_self_app_above_kappa_crit_chain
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
        let e₀ := graph (vRank σ_O) (app r₀)
        let eSeq := iterOrdSeq r₀ e₀
        ∃ δstar,
          δstar ∈ σ_O ∧ κ ∈ δstar ∧ δstar ∈ app r₀ δstar ∧
          (∀ α, α ∈ δstar → κ ⊆ α → app r₀ α = α) ∧
          let dSeq := iterOrdSeq r₀ δstar
          (∀ n, n ∈ omega V →
            app eSeq n ∈ vRank H ∧
            Elementary (vRank σ_O) (app eSeq n) ∧
            app dSeq n ∈ σ_O ∧
            κ ∈ app dSeq n ∧
            app dSeq n ∈ app dSeq (succ n) ∧
            app (app eSeq n) (app dSeq n) ≠ app dSeq n ∧
            (∀ α, α ∈ app dSeq n → κ ⊆ α → app (app eSeq n) α = α)) ∧
          (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app eSeq m ≠ app eSeq n) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_laver_self_app_above_kappa_crit_chain
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_laver_iterate_on_VsigmaO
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
        let e₀ := graph (vRank σ_O) (app r₀)
        let eSeq := iterOrdSeq r₀ e₀
        ∀ n, n ∈ omega V → app r₀ (app eSeq n) = app eSeq n → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_laver_iterate_on_VsigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_laver_above_kappa_crit_sup_elem_and_dichotomy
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
        ∃ δstar,
          δstar ∈ σ_O ∧ κ ∈ δstar ∧ δstar ∈ app r₀ δstar ∧
          (∀ α, α ∈ δstar → κ ⊆ α → app r₀ α = α) ∧
          let dSeq := iterOrdSeq r₀ δstar
          let δ_inf := un (repl (omega V) (app dSeq))
          Ord δ_inf ∧
          IsLimitOrd δ_inf ∧
          δstar ∈ δ_inf ∧
          δ_inf ⊆ σ_O ∧
          app r₀ δ_inf = δ_inf ∧
          Elementary (vRank δ_inf) (graph (vRank δ_inf) (app r₀)) ∧
          (δ_inf ∈ ρ ∅ ∨ δ_inf = σ_O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_laver_above_kappa_crit_sup_elem_and_dichotomy
      oκ oH ep cp hq cqc hcκ

end
end Bk
