import OneExtendibleTRAnnulusNonFixabilityAndWellOrderTrapCliff

/-!
# Pure-`ZF` Wave 125 Front B: `σ_O` Partition & `r₀`-Fixed `ω`-Coloring Rigidity Cliff
(`Wave 125 Gen-239`, `Track LVIII` — 83rd `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_omega_coloring_color_class_is_r0_fixed`**:
   For ANY `r₀`-fixed `ω`-coloring `c ∈ vRank H` (`IsFun c (vRank σ_O) (omega V)`, `app r₀ c = c`)
   and ANY color `k ∈ omega V`, `C_k := sep (vRank σ_O) (fun x => app c x = k)` satisfies
   `C_k ∈ vRank H ∧ app r₀ C_k = C_k`.
2. **`oneExtendible_intI3_r0_fixed_omega_coloring_every_color_occurs_in_vDeltaStar`**:
   For ANY `r₀`-fixed `ω`-coloring `c : V_{σ_O} → ω` and ANY `x ∈ vRank σ_O`,
   `∃ y ∈ vRank (app dSeq ∅), app c y = app c x`.
3. **`no_1extendible_intI3_with_r0_fixed_omega_coloring_having_annulus_only_color`** (`⊢ False`):
   Refutes ANY `r₀`-fixed `ω`-coloring `c : V_{σ_O} → ω` and `k ∈ omega V` with
   `∃ x ∈ vRank σ_O, app c x = k` while `∀ y ∈ vRank (app dSeq ∅), app c y ≠ k`.
4. **`oneExtendible_intI3_r0_fixed_omega_coloring_annulus_color_hits_every_shell`**:
   If `k ∈ omega V` occurs at ANY `x ∈ V_{σ_O} \ V_{δ*}`, then
   `∀ n ∈ omega V, ∃ y ∈ vRank (app dSeq (succ n)), y ∉ vRank (app dSeq n) ∧ app c y = k`.
5. **`no_1extendible_intI3_with_r0_fixed_omega_coloring_splitting_rank_shells`** (`⊢ False`):
   Refutes ANY `r₀`-fixed `ω`-coloring `c : V_{σ_O} → ω` and `k ∈ omega V` appearing in
   rank shell `m ∈ omega V` while missing rank shell `n ∈ omega V`.
6. **`no_1extendible_intI3_with_r0_fixed_omega_coloring_unique_annulus_witness`** (`⊢ False`):
   Refutes ANY `r₀`-fixed `ω`-coloring `c : V_{σ_O} → ω` and `k ∈ omega V` having a unique
   witness `x ∈ vRank σ_O` outside `vRank (app dSeq ∅)`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOPartitionAndOmegaColoringRigidityCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementarity Helpers & `dSeq` / `σ_O` Setup (`Wave 125 Gen-239`) -/

private theorem up_emb1_239 {p : V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more (fun M i => p M i.2))
    {H r x : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) :
    p (vRank H) x ↔ p (vRank H) (app r x) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more) v := by
    constructor
    rintro _ (rfl | ⟨_, h1, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h1.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hiM : InM (vRank H) (Γ := (Ctx.nil V).more) ((), x) := (InM.nil _ ()).more hx
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more) ((), app r x) := (InM.nil _ ()).more (er.1.app hx)
  have hvM : ∀ k, v ((), x) k ∈ vRank H := fun _ => hx
  have h3 := er.2 φ (v ((), x)) hvM
  have hfun : (fun k => app r (v ((), x) k)) = v ((), app r x) := by
    funext k; match k with | ⟨0, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem up_emb2_239 {p : V → V → V → Prop}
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

private theorem up_emb3_239 {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_239 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_239 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_239 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_239 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_239 (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

private theorem elem_fixes_omega_239 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) :
    ∀ k, k ∈ omega V → app r k = k := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  have h0M : (∅ : V) ∈ vRank H := hTH _ hωM _ empty_mem_omega
  have h0fix : app r ∅ = ∅ := by
    have dp0 : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
      UP.all (UP.neg (UP.mem .last UT.last.old))
    have h := (up_emb1_239 (p := fun M a => ∀ z, z ∈ M → z ∉ a) dp0 cH er h0M).mp
      (fun z _ hz => not_mem_empty z hz)
    exact ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app h0M) _ hz) hz).elim,
      fun hz => (not_mem_empty z hz).elim⟩
  have hsucc_fix : ∀ x, x ∈ vRank H → app r x = x → succ x ∈ vRank H → app r (succ x) = succ x := by
    intro x hxM hxfix hsM
    have dpS : UP IsVModel (Ctx.nil V).more.more
        (fun M i => ∀ z, z ∈ M → (z ∈ i.2 → z ∈ i.1.2 ∨ z = i.1.2) ∧
          (z ∈ i.1.2 ∨ z = i.1.2 → z ∈ i.2)) :=
      UP.all (UP.and
        (UP.imp (UP.mem .last UT.last.old)
          (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
        (UP.imp (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old))
          (UP.mem .last UT.last.old)))
    have h := (up_emb2_239
      (p := fun M x' sx' => ∀ z, z ∈ M → (z ∈ sx' → z ∈ x' ∨ z = x') ∧ (z ∈ x' ∨ z = x' → z ∈ sx'))
      dpS cH er hxM hsM).mp (fun z _ => ⟨mem_succ.mp, mem_succ.mpr⟩)
    rw [hxfix] at h
    exact ext fun z =>
      ⟨fun hz => mem_succ.mpr ((h z (hTH _ (er.1.app hsM) _ hz)).1 hz),
       fun hz => by
         have hzM : z ∈ vRank H := hTH _ hsM _ hz
         exact (h z hzM).2 (mem_succ.mp hz)⟩
  exact omega_induction (fun k => app r k = k) (by definable) h0fix fun k hk ih =>
    hsucc_fix k (hTH _ hωM _ hk) ih (hTH _ hωM _ (succ_mem_omega hk))

private theorem color_class_mem_and_fixed_239 {H r σ_O c k : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (_oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hcM : c ∈ vRank H) (hcfun : IsFun c (vRank σ_O) (omega V)) (hcfix : app r c = c)
    (hkω : k ∈ omega V) :
    let Ck := sep (vRank σ_O) (fun x => app c x = k)
    Ck ∈ vRank H ∧ app r Ck = Ck := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank cH.ord hσH
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  have hkM : k ∈ vRank H := hTH _ hωM _ hkω
  have hkfix : app r k = k := elem_fixes_omega_239 cH er k hkω
  let Ck := sep (vRank σ_O) (fun x => app c x = k)
  have dCk : D₁ (fun x => app c x = k) := by definable
  have hCk_sub : Ck ⊆ vRank σ_O := fun x hx => ((mem_sep dCk).mp hx).1
  have hCkM : Ck ∈ vRank H := hcl.2.2.2.2 hVσM hCk_sub
  have hCk_iff : ∀ x, x ∈ Ck ↔ op x k ∈ c := fun x =>
    ⟨fun hx => by
        obtain ⟨hxV, hcx⟩ := (mem_sep dCk).mp hx
        exact hcfun.op_mem.mpr ⟨hxV, hcx.symm⟩,
     fun hop => by
        obtain ⟨hxV, hcx⟩ := hcfun.op_mem.mp hop
        exact (mem_sep dCk).mpr ⟨hxV, hcx.symm⟩⟩
  have dpCk : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ x, x ∈ M → (x ∈ i.2 → op x i.1.2 ∈ i.1.1.2) ∧
        (op x i.1.2 ∈ i.1.1.2 → x ∈ i.2)) :=
    UP.all (UP.and
      (UP.imp (UP.mem .last UT.last.old)
        (UP.opMem (fun _ h => h.trans) .last UT.last.old.old UT.last.old.old.old))
      (UP.imp (UP.opMem (fun _ h => h.trans) .last UT.last.old.old UT.last.old.old.old)
        (UP.mem .last UT.last.old)))
  have h := (up_emb3_239
    (p := fun M c' k' C' => ∀ x, x ∈ M → (x ∈ C' → op x k' ∈ c') ∧ (op x k' ∈ c' → x ∈ C'))
    dpCk cH er hcM hkM hCkM).mp (fun x _ => ⟨(hCk_iff x).mp, (hCk_iff x).mpr⟩)
  rw [hcfix, hkfix] at h
  have hCk_fix : app r Ck = Ck := ext fun x =>
    ⟨fun hx => (hCk_iff x).mpr ((h x (hTH _ (er.1.app hCkM) _ hx)).1 hx),
     fun hx => (h x (hTH _ hCkM _ hx)).2 ((hCk_iff x).mp hx)⟩
  exact ⟨hCkM, hCk_fix⟩

/-- Master Wave 125 setup providing `δstar := ρ ∅`, `σ_O = ⋃ Im(dSeq)`,
`r₀`-elementarity on `vRank H`, `dSeq` step/ascension/rank-shift identities, and coverage of `σ_O`. -/
private theorem oneExtendible_w125_setup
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
      Ord σ_O ∧ σ_O ∈ H ∧
      (∀ n, n ∈ omega V → Ord (app dSeq n)) ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ σ_O) ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n)) ∧
      (∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n)) ∧
      (∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n))) ∧
      (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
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
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn => hmemKS _ (hmem_all n hn).1
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_239 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
  have hd0 : app dSeq ∅ = δstar := by unfold dSeq iterOrdSeq; exact omegaRec_zero dr₀
  have hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n) := fun n hn => by
    unfold dSeq iterOrdSeq; exact omegaRec_succ dr₀ hn
  have hd_eq_ρ : ∀ n, n ∈ omega V → app dSeq n = ρ n :=
    omega_induction (fun n => app dSeq n = ρ n) (by unfold dSeq ρ iterOrdSeq; definable)
      hd0
      (fun n hn ih => by rw [hds n hn, ih, hρ_shift n hn])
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
  have hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n) := fun n hn => by
    rw [hd_eq_ρ n hn]; exact hρ_ord n hn
  have hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O := fun n hn => by
    rw [hd_eq_ρ n hn]; exact (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have hd_asc : ∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n) := fun n hn => by
    rw [hd_eq_ρ n hn, hd_eq_ρ (succ n) (succ_mem_omega hn)]; exact hasc n hn
  have hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)) :=
    fun n hn => by
      have hdnH : app dSeq n ∈ H := oH.mem_trans hσH (hd_in_σ n hn)
      have hord_succ : Ord (app r₀ (app dSeq n)) := by
        rw [← hds n hn]; exact hd_ord (succ n) (succ_mem_omega hn)
      rw [elem_preserves_vRank_239 cH er₀ (hd_ord n hn) hdnH hord_succ, ← hds n hn]
  have hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_ord, hd_in_σ,
    hd_asc, hds, hV_shift, hσ_cov⟩

private theorem vDeltaStar_sub_vRank_dSeq_239
    {dSeq : V} (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_asc : ∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n)) :
    ∀ n, n ∈ omega V → vRank (app dSeq ∅) ⊆ vRank (app dSeq n) :=
  omega_induction (fun n => vRank (app dSeq ∅) ⊆ vRank (app dSeq n)) (by definable)
    (fun _ h => h)
    (fun n hn ih x hx => by
      have hsub : app dSeq n ⊆ app dSeq (succ n) := (hd_ord (succ n) (succ_mem_omega hn)).1 _ (hd_asc n hn)
      exact vRank_mono_sub (hd_ord n hn) (hd_ord (succ n) (succ_mem_omega hn)) hsub _ (ih _ hx))

private theorem r0_fixed_subset_meets_vDeltaStar_239
    {H r₀ σ_O dSeq X : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hXM : X ∈ vRank H) (hXfix : app r₀ X = X) (hXsub : ∀ z, z ∈ X → z ∈ vRank σ_O)
    (hdisj : ∀ x, x ∈ X → x ∉ vRank (app dSeq ∅)) :
    ∀ x, x ∉ X := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hAll : ∀ n, n ∈ omega V → ∀ x, x ∈ X → x ∉ vRank (app dSeq n) := by
    refine omega_induction
      (fun n => ∀ x, x ∈ X → x ∉ vRank (app dSeq n))
      (by definable) hdisj ?_
    intro k hk ih
    have hdkH : app dSeq k ∈ H := cH.ord.mem_trans hσH (hd_in_σ k hk)
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank cH.ord hdkH
    have dp : UP IsVModel (Ctx.nil V).more.more
        (fun M i => ∀ x, x ∈ M → x ∈ i.1.2 → x ∉ i.2) :=
      UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.neg (UP.mem .last UT.last.old)))
    have heq := up_emb2_239 (p := fun M X' Va => ∀ x, x ∈ M → x ∈ X' → x ∉ Va)
      dp cH er₀ hXM hVdkM
    rw [hXfix, hV_shift k hk] at heq
    have hstep := heq.mp (fun x _ hxX => ih x hxX)
    exact fun x hxX => hstep x (hTH _ hXM _ hxX) hxX
  intro x hxX
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp (hXsub x hxX)
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  exact hAll n hn x hxX ((mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hsub⟩)

private theorem r0_fixed_annulus_color_hits_every_shell_239
    {H r₀ σ_O dSeq col k x : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hcolM : col ∈ vRank H) (hcolfun : IsFun col (vRank σ_O) (omega V)) (hcolfix : app r₀ col = col)
    (hkω : k ∈ omega V) (hxV : x ∈ vRank σ_O) (hx_out : x ∉ vRank (app dSeq ∅))
    (hcx : app col x = k) :
    ∀ n, n ∈ omega V → ∃ y, y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n) ∧ app col y = k := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  let Ck := sep (vRank σ_O) (fun z => app col z = k)
  have dCk : D₁ (fun z => app col z = k) := by definable
  obtain ⟨hCkM, hCkfix⟩ := color_class_mem_and_fixed_239 cH er₀ oσ hσH hcolM hcolfun hcolfix hkω
  have hbase : ∃ y, y ∈ Ck ∧ y ∈ vRank (app dSeq (succ ∅)) ∧ y ∉ vRank (app dSeq ∅) := by
    refine Classical.byContradiction fun hno => ?_
    have h0 : ∀ y, y ∈ Ck → y ∈ vRank (app dSeq (succ ∅)) → y ∈ vRank (app dSeq ∅) :=
      fun y hyC hy1 => Classical.byContradiction fun hy0 => hno ⟨y, hyC, hy1, hy0⟩
    have hstep_all : ∀ n, n ∈ omega V →
        ∀ y, y ∈ Ck → y ∈ vRank (app dSeq (succ n)) → y ∈ vRank (app dSeq n) := by
      refine omega_induction
        (fun n => ∀ y, y ∈ Ck → y ∈ vRank (app dSeq (succ n)) → y ∈ vRank (app dSeq n))
        (by definable) h0 ?_
      intro n hn ih
      have hVdnM : vRank (app dSeq n) ∈ vRank H :=
        vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ n hn))
      have hVdsnM : vRank (app dSeq (succ n)) ∈ vRank H :=
        vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ (succ n) (succ_mem_omega hn)))
      have dp : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ y, y ∈ M → y ∈ i.1.1.2 → y ∈ i.2 → y ∈ i.1.2) :=
        UP.all (UP.imp (UP.mem .last UT.last.old.old.old)
          (UP.imp (UP.mem .last UT.last.old) (UP.mem .last UT.last.old.old)))
      have heq := up_emb3_239
        (p := fun M C' Va Vb => ∀ y, y ∈ M → y ∈ C' → y ∈ Vb → y ∈ Va)
        dp cH er₀ hCkM hVdnM hVdsnM
      rw [hCkfix, hV_shift n hn, hV_shift (succ n) (succ_mem_omega hn)] at heq
      have h' := heq.mp (fun y _ hyC hyVb => ih y hyC hyVb)
      exact fun y hyC hyVsn => h' y (hTH _ hCkM _ hyC) hyC hyVsn
    have hcollapse : ∀ n, n ∈ omega V → ∀ y, y ∈ Ck → y ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq ∅) :=
      omega_induction
        (fun n => ∀ y, y ∈ Ck → y ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq ∅))
        (by definable)
        (fun _ _ h => h)
        (fun n hn ih y hyC hyS => ih y hyC (hstep_all n hn y hyC hyS))
    obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp hxV
    obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
    have hxC : x ∈ Ck := (mem_sep dCk).mpr ⟨hxV, hcx⟩
    exact hx_out (hcollapse n hn x hxC ((mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hsub⟩))
  have hAll : ∀ n, n ∈ omega V → ∃ y, y ∈ Ck ∧ y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n) := by
    refine omega_induction
      (fun n => ∃ y, y ∈ Ck ∧ y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n))
      (by definable) hbase ?_
    intro n hn ih
    have hVdnM : vRank (app dSeq n) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ n hn))
    have hVdsnM : vRank (app dSeq (succ n)) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ (succ n) (succ_mem_omega hn)))
    have dp : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∃ y, y ∈ M ∧ y ∈ i.1.1.2 ∧ y ∈ i.2 ∧ y ∉ i.1.2) :=
      UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.and (UP.mem .last UT.last.old) (UP.neg (UP.mem .last UT.last.old.old))))
    have heq := up_emb3_239
      (p := fun M C' Va Vb => ∃ y, y ∈ M ∧ y ∈ C' ∧ y ∈ Vb ∧ y ∉ Va)
      dp cH er₀ hCkM hVdnM hVdsnM
    rw [hCkfix, hV_shift n hn, hV_shift (succ n) (succ_mem_omega hn)] at heq
    obtain ⟨y, hyC, hyVb, hyVa⟩ := ih
    obtain ⟨y', _, hy'C, hy'Vb, hy'Va⟩ := heq.mp ⟨y, hTH _ hCkM _ hyC, hyC, hyVb, hyVa⟩
    exact ⟨y', hy'C, hy'Vb, hy'Va⟩
  intro n hn
  obtain ⟨y, hyC, hy1, hy0⟩ := hAll n hn
  exact ⟨y, hy1, hy0, ((mem_sep dCk).mp hyC).2⟩

/-! ## Section 2: Public Theorems 1–6 (`Wave 125 Gen-239`) -/

/-- **Theorem 1 (`Wave 125 Gen-239`)**:
For ANY `r₀`-fixed `ω`-coloring `c ∈ vRank H` (`IsFun c (vRank σ_O) (omega V)`, `app r₀ c = c`)
and ANY color `k ∈ omega V`, `C_k := sep (vRank σ_O) (fun x => app c x = k)` satisfies
`C_k ∈ vRank H ∧ app r₀ C_k = C_k`. -/
theorem oneExtendible_intI3_r0_fixed_omega_coloring_color_class_is_r0_fixed
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ (t₀ x₀ _δstar : V),
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      ∀ col k, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
        k ∈ omega V →
        let Ck := sep (vRank σ_O) (fun x => app col x = k)
        Ck ∈ vRank H ∧ app r₀ Ck = Ck := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, _, _, _, _, _⟩ :=
    oneExtendible_w125_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun col k hcolM hcolfun hcolfix hkω =>
      color_class_mem_and_fixed_239 cH er₀ oσ hσH hcolM hcolfun hcolfix hkω⟩

/-- **Theorem 2 (`Wave 125 Gen-239`)**:
For ANY `r₀`-fixed `ω`-coloring `c : V_{σ_O} → ω` and ANY `x ∈ vRank σ_O`,
there exists `y ∈ vRank (app dSeq ∅)` with `app c y = app c x`. -/
theorem oneExtendible_intI3_r0_fixed_omega_coloring_every_color_occurs_in_vDeltaStar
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
      ∀ col x, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
        x ∈ vRank σ_O →
        ∃ y, y ∈ vRank (app dSeq ∅) ∧ app col y = app col x := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_ord, hd_in_σ,
    _, _, hV_shift, hσ_cov⟩ := oneExtendible_w125_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun col x hcolM hcolfun hcolfix hxV => ?_⟩
  let k := app col x
  have hkω : k ∈ omega V := hcolfun.2 x hxV
  let Ck := sep (vRank (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))))
    (fun z => app col z = k)
  have dCk : D₁ (fun z => app col z = k) := by definable
  obtain ⟨hCkM, hCkfix⟩ := color_class_mem_and_fixed_239 cH er₀ oσ hσH hcolM hcolfun hcolfix hkω
  refine Classical.byContradiction fun hno => ?_
  have hdisj : ∀ y, y ∈ Ck → y ∉ vRank (app (iterOrdSeq (app p t₀) δstar) ∅) :=
    fun y hyC hy0 => hno ⟨y, hy0, ((mem_sep dCk).mp hyC).2⟩
  exact r0_fixed_subset_meets_vDeltaStar_239 cH er₀ oσ hσH hd_ord hd_in_σ hV_shift hσ_cov
    hCkM hCkfix (fun z hz => ((mem_sep dCk).mp hz).1) hdisj x ((mem_sep dCk).mpr ⟨hxV, rfl⟩)

/-- **Theorem 3 (`Wave 125 Gen-239`, `⊢ False`)**:
Refutes ANY `r₀`-fixed `ω`-coloring `c : V_{σ_O} → ω` and `k ∈ omega V` with
`∃ x ∈ vRank σ_O, app c x = k` while `∀ y ∈ vRank (app dSeq ∅), app c y ≠ k`. -/
theorem no_1extendible_intI3_with_r0_fixed_omega_coloring_having_annulus_only_color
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
      ∀ col k, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
        k ∈ omega V →
        (∃ x, x ∈ vRank σ_O ∧ app col x = k) →
        (∀ y, y ∈ vRank (app dSeq ∅) → app col y ≠ k) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_omega_coloring_every_color_occurs_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun col k hcolM hcolfun hcolfix _ ⟨x, hxV, hcx⟩ hmiss => by
      obtain ⟨y, hy0, hcy⟩ := hthm col x hcolM hcolfun hcolfix hxV
      exact hmiss y hy0 (hcy.trans hcx)⟩

/-- **Theorem 4 (`Wave 125 Gen-239`)**:
If `k ∈ omega V` occurs at ANY `x ∈ V_{σ_O} \ V_{δ*}`, then
`∀ n ∈ omega V, ∃ y ∈ vRank (app dSeq (succ n)), y ∉ vRank (app dSeq n) ∧ app c y = k`. -/
theorem oneExtendible_intI3_r0_fixed_omega_coloring_annulus_color_hits_every_shell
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
      ∀ col k x, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
        k ∈ omega V → x ∈ vRank σ_O → x ∉ vRank (app dSeq ∅) → app col x = k →
        ∀ n, n ∈ omega V →
          ∃ y, y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n) ∧ app col y = k := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_ord, hd_in_σ,
    _, _, hV_shift, hσ_cov⟩ := oneExtendible_w125_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun col k x hcolM hcolfun hcolfix hkω hxV hx_out hcx =>
      r0_fixed_annulus_color_hits_every_shell_239 cH er₀ oσ hσH hd_ord hd_in_σ
        hV_shift hσ_cov hcolM hcolfun hcolfix hkω hxV hx_out hcx⟩

/-- **Theorem 5 (`Wave 125 Gen-239`, `⊢ False`)**:
Refutes ANY `r₀`-fixed `ω`-coloring `c : V_{σ_O} → ω` and `k ∈ omega V` appearing in
rank shell `m ∈ omega V` while missing rank shell `n ∈ omega V`. -/
theorem no_1extendible_intI3_with_r0_fixed_omega_coloring_splitting_rank_shells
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
      ∀ col k m n, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
        k ∈ omega V → m ∈ omega V → n ∈ omega V →
        (∃ x, x ∈ vRank (app dSeq (succ m)) ∧ x ∉ vRank (app dSeq m) ∧ app col x = k) →
        (∀ y, y ∈ vRank (app dSeq (succ n)) → y ∉ vRank (app dSeq n) → app col y ≠ k) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_ord, hd_in_σ,
    hd_asc, _, hV_shift, hσ_cov⟩ := oneExtendible_w125_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun col k m n hcolM hcolfun hcolfix hkω hmω hnω ⟨x, hxm1, hxm0, hcx⟩ hmiss => ?_⟩
  have hsub_σ : app (iterOrdSeq (app p t₀) δstar) (succ m) ⊆
      un (repl (omega V) (fun j => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) j))) :=
    oσ.1 _ (hd_in_σ (succ m) (succ_mem_omega hmω))
  have hxV : x ∈ vRank (un (repl (omega V) (fun j => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) j)))) :=
    vRank_mono_sub (hd_ord (succ m) (succ_mem_omega hmω)) oσ hsub_σ x hxm1
  have hx_out : x ∉ vRank (app (iterOrdSeq (app p t₀) δstar) ∅) := fun hx0 =>
    hxm0 (vDeltaStar_sub_vRank_dSeq_239 hd_ord hd_asc m hmω x hx0)
  obtain ⟨y, hy1, hy0, hcy⟩ :=
    r0_fixed_annulus_color_hits_every_shell_239 cH er₀ oσ hσH hd_ord hd_in_σ
      hV_shift hσ_cov hcolM hcolfun hcolfix hkω hxV hx_out hcx n hnω
  exact hmiss y hy1 hy0 hcy

/-- **Theorem 6 (`Wave 125 Gen-239`, `⊢ False`)**:
Refutes ANY `r₀`-fixed `ω`-coloring `c : V_{σ_O} → ω` and `k ∈ omega V` having a unique
witness `x ∈ vRank σ_O` outside `vRank (app dSeq ∅)`. -/
theorem no_1extendible_intI3_with_r0_fixed_omega_coloring_unique_annulus_witness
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
      ∀ col k x, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
        k ∈ omega V → x ∈ vRank σ_O →
        app col x = k →
        (∀ y, y ∈ vRank σ_O → app col y = k → y = x) →
        x ∉ vRank (app dSeq ∅) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_ord, hd_in_σ,
    _, _, hV_shift, hσ_cov⟩ := oneExtendible_w125_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun col k x hcolM hcolfun hcolfix hkω hxV hcx huniq hx_out => ?_⟩
  let Ck := sep (vRank (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))))
    (fun z => app col z = k)
  have dCk : D₁ (fun z => app col z = k) := by definable
  obtain ⟨hCkM, hCkfix⟩ := color_class_mem_and_fixed_239 cH er₀ oσ hσH hcolM hcolfun hcolfix hkω
  have hdisj : ∀ y, y ∈ Ck → y ∉ vRank (app (iterOrdSeq (app p t₀) δstar) ∅) := by
    intro y hyC hy0
    obtain ⟨hyV, hcy⟩ := (mem_sep dCk).mp hyC
    exact hx_out (huniq y hyV hcy ▸ hy0)
  exact r0_fixed_subset_meets_vDeltaStar_239 cH er₀ oσ hσH hd_ord hd_in_σ hV_shift hσ_cov
    hCkM hCkfix (fun z hz => ((mem_sep dCk).mp hz).1) hdisj x ((mem_sep dCk).mpr ⟨hxV, hcx⟩)

end OneExtendibleTRSigmaOPartitionAndOmegaColoringRigidityCliff

/-! ## Section 3: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_omega_coloring_color_class_is_r0_fixed
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ (t₀ x₀ _δstar : V),
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        ∀ col k, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
          k ∈ omega V →
          let Ck := sep (vRank σ_O) (fun x => app col x = k)
          Ck ∈ vRank H ∧ app r₀ Ck = Ck :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_omega_coloring_color_class_is_r0_fixed
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_omega_coloring_every_color_occurs_in_vDeltaStar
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
        ∀ col x, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
          x ∈ vRank σ_O →
          ∃ y, y ∈ vRank (app dSeq ∅) ∧ app col y = app col x :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_omega_coloring_every_color_occurs_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_omega_coloring_having_annulus_only_color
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
        ∀ col k, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
          k ∈ omega V →
          (∃ x, x ∈ vRank σ_O ∧ app col x = k) →
          (∀ y, y ∈ vRank (app dSeq ∅) → app col y ≠ k) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_omega_coloring_having_annulus_only_color
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_omega_coloring_annulus_color_hits_every_shell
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
        ∀ col k x, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
          k ∈ omega V → x ∈ vRank σ_O → x ∉ vRank (app dSeq ∅) → app col x = k →
          ∀ n, n ∈ omega V →
            ∃ y, y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n) ∧ app col y = k :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_omega_coloring_annulus_color_hits_every_shell
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_omega_coloring_splitting_rank_shells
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
        ∀ col k m n, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
          k ∈ omega V → m ∈ omega V → n ∈ omega V →
          (∃ x, x ∈ vRank (app dSeq (succ m)) ∧ x ∉ vRank (app dSeq m) ∧ app col x = k) →
          (∀ y, y ∈ vRank (app dSeq (succ n)) → y ∉ vRank (app dSeq n) → app col y ≠ k) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_omega_coloring_splitting_rank_shells
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_omega_coloring_unique_annulus_witness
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
        ∀ col k x, col ∈ vRank H → IsFun col (vRank σ_O) (omega V) → app r₀ col = col →
          k ∈ omega V → x ∈ vRank σ_O →
          app col x = k →
          (∀ y, y ∈ vRank σ_O → app col y = k → y = x) →
          x ∉ vRank (app dSeq ∅) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_omega_coloring_unique_annulus_witness
      oκ oH ep cp hq cqc hcκ

end
end Bk
