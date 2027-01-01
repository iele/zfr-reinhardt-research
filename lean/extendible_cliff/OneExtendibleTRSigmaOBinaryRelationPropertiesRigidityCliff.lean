import OneExtendibleTRSigmaORelationEqualityAndInclusionRigidityCliff

/-!
# Pure-`ZF` Wave 127 Front D: Binary Relation First-Order Property Propagation Cliff
(95th `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

We prove in pure `ZF` the **Binary Relation First-Order Property Propagation**
(from `V_{δ*}` to ALL of `V_{σ_O}`) for ANY `r₀`-fixed `R ∈ vRank H` (`app r₀ R = R`):
1. **`oneExtendible_intI3_r0_fixed_rel_reflexive_on_vDeltaStar_is_reflexive_on_vSigmaO`**:
   Reflexivity on `V_{δ*}` propagates to ALL of `V_{σ_O}`.
2. **`oneExtendible_intI3_r0_fixed_rel_symmetric_on_vDeltaStar_is_symmetric_on_vSigmaO`**:
   Symmetry on `V_{δ*}` propagates to ALL of `V_{σ_O}`.
3. **`oneExtendible_intI3_r0_fixed_rel_antisymmetric_on_vDeltaStar_is_antisymmetric_on_vSigmaO`**:
   Antisymmetry on `V_{δ*}` propagates to ALL of `V_{σ_O}`.
4. **`oneExtendible_intI3_r0_fixed_rel_transitive_on_vDeltaStar_is_transitive_on_vSigmaO`**:
   Transitivity on `V_{δ*}` propagates to ALL of `V_{σ_O}`.
5. **`no_1extendible_intI3_with_r0_fixed_rel_transitive_on_vDeltaStar_failing_in_vSigmaO`** (`⊢ False`):
   Refutes transitivity on `V_{δ*}` together with a failing triple in `V_{σ_O}`.
6. **`no_1extendible_intI3_with_r0_fixed_rel_linear_on_vDeltaStar_incomparable_in_vSigmaO`** (`⊢ False`):
   Refutes linearity on `V_{δ*}` together with an incomparable distinct pair in `V_{σ_O}`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOBinaryRelationPropertiesRigidityCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementarity Helpers (`Wave 127 Front D`) -/

private theorem up_emb1_244 {p : V → V → Prop}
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
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more) ((), app r x) :=
    (InM.nil _ ()).more (er.1.app hx)
  have hvM : ∀ k, v ((), x) k ∈ vRank H := fun _ => hx
  have h3 := er.2 φ (v ((), x)) hvM
  have hfun : (fun k => app r (v ((), x) k)) = v ((), app r x) := by
    funext _; rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem up_emb2_244 {p : V → V → V → Prop}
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

private theorem up_emb3_244 {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_244 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_244 (p := fun _ f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_244 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_244 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_244 (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

/-! ## Section 2: Master Setup & Ordinal Covering Helpers (`Wave 127 Front D`) -/

private theorem oneExtendible_w127_setup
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
    have h := elem_app_eq_244 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hd_shift : ∀ n, n ∈ omega V → app r₀ (app dSeq n) = app dSeq (succ n) :=
    fun n hn => (hds n hn).symm
  have hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)) :=
    fun n hn => by
      have hdnH : app dSeq n ∈ H := oH.mem_trans hσH (hd_in_σ n hn)
      have hord_succ : Ord (app r₀ (app dSeq n)) := by
        rw [hd_shift n hn]; exact hd_ord (succ n) (succ_mem_omega hn)
      rw [elem_preserves_vRank_244 cH er₀ (hd_ord n hn) hdnH hord_succ, hd_shift n hn]
  have hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩

private theorem vRank_mono_of_ord_mem_244 {α β x : V} (oα : Ord α) (oβ : Ord β)
    (hαβ : α ∈ β) (hx : x ∈ vRank α) : x ∈ vRank β := by
  obtain ⟨γ, hγα, hsub⟩ := (mem_vRank_iff oα).mp hx
  exact (mem_vRank_iff oβ).mpr ⟨γ, oβ.1 _ hαβ _ hγα, hsub⟩

private theorem common_vRank_pair_244 {σ_O dSeq x y : V} (oσ : Ord σ_O)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hx : x ∈ vRank σ_O) (hy : y ∈ vRank σ_O) :
    ∃ n, n ∈ omega V ∧ x ∈ vRank (app dSeq n) ∧ y ∈ vRank (app dSeq n) := by
  obtain ⟨α, hασ, hxsub⟩ := (mem_vRank_iff oσ).mp hx
  obtain ⟨β, hβσ, hysub⟩ := (mem_vRank_iff oσ).mp hy
  obtain ⟨n₁, hn₁, hαn₁⟩ := hσ_cov α hασ
  obtain ⟨n₂, hn₂, hβn₂⟩ := hσ_cov β hβσ
  have hx1 : x ∈ vRank (app dSeq n₁) := (mem_vRank_iff (hd_ord n₁ hn₁)).mpr ⟨α, hαn₁, hxsub⟩
  have hy2 : y ∈ vRank (app dSeq n₂) := (mem_vRank_iff (hd_ord n₂ hn₂)).mpr ⟨β, hβn₂, hysub⟩
  rcases (hd_ord n₁ hn₁).trichotomy (hd_ord n₂ hn₂) with hlt | heq | hgt
  · exact ⟨n₂, hn₂, vRank_mono_of_ord_mem_244 (hd_ord n₁ hn₁) (hd_ord n₂ hn₂) hlt hx1, hy2⟩
  · exact ⟨n₁, hn₁, hx1, heq ▸ hy2⟩
  · exact ⟨n₁, hn₁, hx1, vRank_mono_of_ord_mem_244 (hd_ord n₂ hn₂) (hd_ord n₁ hn₁) hgt hy2⟩

private theorem common_vRank_triple_244 {σ_O dSeq x y z : V} (oσ : Ord σ_O)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hx : x ∈ vRank σ_O) (hy : y ∈ vRank σ_O) (hz : z ∈ vRank σ_O) :
    ∃ n, n ∈ omega V ∧
      x ∈ vRank (app dSeq n) ∧ y ∈ vRank (app dSeq n) ∧ z ∈ vRank (app dSeq n) := by
  obtain ⟨n₁, hn₁, hx1, hy1⟩ := common_vRank_pair_244 oσ hd_ord hσ_cov hx hy
  obtain ⟨γ, hγσ, hzsub⟩ := (mem_vRank_iff oσ).mp hz
  obtain ⟨n₂, hn₂, hγn₂⟩ := hσ_cov γ hγσ
  have hz2 : z ∈ vRank (app dSeq n₂) := (mem_vRank_iff (hd_ord n₂ hn₂)).mpr ⟨γ, hγn₂, hzsub⟩
  rcases (hd_ord n₁ hn₁).trichotomy (hd_ord n₂ hn₂) with hlt | heq | hgt
  · exact ⟨n₂, hn₂,
      vRank_mono_of_ord_mem_244 (hd_ord n₁ hn₁) (hd_ord n₂ hn₂) hlt hx1,
      vRank_mono_of_ord_mem_244 (hd_ord n₁ hn₁) (hd_ord n₂ hn₂) hlt hy1,
      hz2⟩
  · exact ⟨n₁, hn₁, hx1, hy1, heq ▸ hz2⟩
  · exact ⟨n₁, hn₁, hx1, hy1,
      vRank_mono_of_ord_mem_244 (hd_ord n₂ hn₂) (hd_ord n₁ hn₁) hgt hz2⟩

/-! ## Section 3: Public Theorems 1–6 (`Wave 127 Front D`) -/

/-- **Theorem 1 (`Wave 127 Front D`)**:
For ANY `r₀`-fixed `R ∈ vRank H`, reflexivity on `V_{δ*}` propagates to ALL of `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_rel_reflexive_on_vDeltaStar_is_reflexive_on_vSigmaO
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
      ∀ R, R ∈ vRank H → app r₀ R = R →
        (∀ x, x ∈ vRank (app dSeq ∅) → op x x ∈ R) →
        ∀ x, x ∈ vRank σ_O → op x x ∈ R := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w127_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun R hRM hRfix hbase x hxσ => ?_⟩
  let dSeq := iterOrdSeq (app p t₀) δstar
  have hstep : ∀ k, k ∈ omega V →
      (∀ w, w ∈ vRank (app dSeq k) → op w w ∈ R) →
      (∀ w, w ∈ vRank (app dSeq (succ k)) → op w w ∈ R) := fun k hk ih => by
    have hVdkM : vRank (app dSeq k) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ k hk))
    have hVskM : vRank (app dSeq (succ k)) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ (succ k) (succ_mem_omega hk)))
    have h := up_emb2_244
      (p := fun M R' Va => ∀ w, w ∈ M → w ∈ Va → op w w ∈ R')
      (UP.all (UP.imp (UP.mem .last UT.last.old)
        (UP.opMem (fun _ h => h.trans) .last .last UT.last.old.old)))
      cH er₀ hRM hVdkM
    rw [hRfix, hV_shift k hk] at h
    exact fun w hw => h.mp (fun z _ hz => ih z hz) w (hTH _ hVskM _ hw) hw
  have hall : ∀ n, n ∈ omega V → ∀ w, w ∈ vRank (app dSeq n) → op w w ∈ R :=
    omega_induction
      (fun n => ∀ w, w ∈ vRank (app dSeq n) → op w w ∈ R)
      (by definable)
      hbase
      hstep
  obtain ⟨α, hασ, hxsub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  exact hall n hn x ((mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hxsub⟩)

/-- **Theorem 2 (`Wave 127 Front D`)**:
For ANY `r₀`-fixed `R ∈ vRank H`, symmetry on `V_{δ*}` propagates to ALL of `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_rel_symmetric_on_vDeltaStar_is_symmetric_on_vSigmaO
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
      ∀ R, R ∈ vRank H → app r₀ R = R →
        (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → op x y ∈ R → op y x ∈ R) →
        ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → op x y ∈ R → op y x ∈ R := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w127_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun R hRM hRfix hbase x y hxσ hyσ hxy => ?_⟩
  let dSeq := iterOrdSeq (app p t₀) δstar
  have hstep : ∀ k, k ∈ omega V →
      (∀ a b, a ∈ vRank (app dSeq k) → b ∈ vRank (app dSeq k) → op a b ∈ R → op b a ∈ R) →
      (∀ a b, a ∈ vRank (app dSeq (succ k)) → b ∈ vRank (app dSeq (succ k)) →
        op a b ∈ R → op b a ∈ R) := fun k hk ih => by
    have hVdkM : vRank (app dSeq k) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ k hk))
    have hVskM : vRank (app dSeq (succ k)) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ (succ k) (succ_mem_omega hk)))
    have h := up_emb2_244
      (p := fun M R' Va =>
        ∀ a, a ∈ M → a ∈ Va → ∀ b, b ∈ M → b ∈ Va → op a b ∈ R' → op b a ∈ R')
      (UP.all (UP.imp (UP.mem .last UT.last.old)
        (UP.all (UP.imp (UP.mem .last UT.last.old.old)
          (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old)
            (UP.opMem (fun _ h => h.trans) .last UT.last.old UT.last.old.old.old))))))
      cH er₀ hRM hVdkM
    rw [hRfix, hV_shift k hk] at h
    exact fun a b ha hb hab =>
      h.mp (fun a' _ ha' b' _ hb' hab' => ih a' b' ha' hb' hab')
        a (hTH _ hVskM _ ha) ha b (hTH _ hVskM _ hb) hb hab
  have hall : ∀ n, n ∈ omega V →
      ∀ a b, a ∈ vRank (app dSeq n) → b ∈ vRank (app dSeq n) → op a b ∈ R → op b a ∈ R :=
    omega_induction
      (fun n => ∀ a b, a ∈ vRank (app dSeq n) → b ∈ vRank (app dSeq n) → op a b ∈ R → op b a ∈ R)
      (by definable)
      hbase
      hstep
  obtain ⟨n, hn, hxn, hyn⟩ := common_vRank_pair_244 oσ hd_ord hσ_cov hxσ hyσ
  exact hall n hn x y hxn hyn hxy

/-- **Theorem 3 (`Wave 127 Front D`)**:
For ANY `r₀`-fixed `R ∈ vRank H`, antisymmetry on `V_{δ*}` propagates to ALL of `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_rel_antisymmetric_on_vDeltaStar_is_antisymmetric_on_vSigmaO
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
      ∀ R, R ∈ vRank H → app r₀ R = R →
        (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) →
          op x y ∈ R → op y x ∈ R → x = y) →
        ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
          op x y ∈ R → op y x ∈ R → x = y := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w127_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun R hRM hRfix hbase x y hxσ hyσ hxy hyx => ?_⟩
  let dSeq := iterOrdSeq (app p t₀) δstar
  have hstep : ∀ k, k ∈ omega V →
      (∀ a b, a ∈ vRank (app dSeq k) → b ∈ vRank (app dSeq k) →
        op a b ∈ R → op b a ∈ R → a = b) →
      (∀ a b, a ∈ vRank (app dSeq (succ k)) → b ∈ vRank (app dSeq (succ k)) →
        op a b ∈ R → op b a ∈ R → a = b) := fun k hk ih => by
    have hVdkM : vRank (app dSeq k) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ k hk))
    have hVskM : vRank (app dSeq (succ k)) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ (succ k) (succ_mem_omega hk)))
    have h := up_emb2_244
      (p := fun M R' Va =>
        ∀ a, a ∈ M → a ∈ Va → ∀ b, b ∈ M → b ∈ Va → op a b ∈ R' → op b a ∈ R' → a = b)
      (UP.all (UP.imp (UP.mem .last UT.last.old)
        (UP.all (UP.imp (UP.mem .last UT.last.old.old)
          (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old)
            (UP.imp (UP.opMem (fun _ h => h.trans) .last UT.last.old UT.last.old.old.old)
              (UP.eq UT.last.old .last)))))))
      cH er₀ hRM hVdkM
    rw [hRfix, hV_shift k hk] at h
    exact fun a b ha hb hab hba =>
      h.mp (fun a' _ ha' b' _ hb' hab' hba' => ih a' b' ha' hb' hab' hba')
        a (hTH _ hVskM _ ha) ha b (hTH _ hVskM _ hb) hb hab hba
  have hall : ∀ n, n ∈ omega V →
      ∀ a b, a ∈ vRank (app dSeq n) → b ∈ vRank (app dSeq n) →
        op a b ∈ R → op b a ∈ R → a = b :=
    omega_induction
      (fun n => ∀ a b, a ∈ vRank (app dSeq n) → b ∈ vRank (app dSeq n) →
        op a b ∈ R → op b a ∈ R → a = b)
      (by definable)
      hbase
      hstep
  obtain ⟨n, hn, hxn, hyn⟩ := common_vRank_pair_244 oσ hd_ord hσ_cov hxσ hyσ
  exact hall n hn x y hxn hyn hxy hyx

/-- **Theorem 4 (`Wave 127 Front D`)**:
For ANY `r₀`-fixed `R ∈ vRank H`, transitivity on `V_{δ*}` propagates to ALL of `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_rel_transitive_on_vDeltaStar_is_transitive_on_vSigmaO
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
      ∀ R, R ∈ vRank H → app r₀ R = R →
        (∀ x y z, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → z ∈ vRank (app dSeq ∅) →
          op x y ∈ R → op y z ∈ R → op x z ∈ R) →
        ∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → z ∈ vRank σ_O →
          op x y ∈ R → op y z ∈ R → op x z ∈ R := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w127_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun R hRM hRfix hbase x y z hxσ hyσ hzσ hxy hyz => ?_⟩
  let dSeq := iterOrdSeq (app p t₀) δstar
  have hstep : ∀ k, k ∈ omega V →
      (∀ a b d, a ∈ vRank (app dSeq k) → b ∈ vRank (app dSeq k) → d ∈ vRank (app dSeq k) →
        op a b ∈ R → op b d ∈ R → op a d ∈ R) →
      (∀ a b d, a ∈ vRank (app dSeq (succ k)) → b ∈ vRank (app dSeq (succ k)) →
        d ∈ vRank (app dSeq (succ k)) →
        op a b ∈ R → op b d ∈ R → op a d ∈ R) := fun k hk ih => by
    have hVdkM : vRank (app dSeq k) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ k hk))
    have hVskM : vRank (app dSeq (succ k)) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ (succ k) (succ_mem_omega hk)))
    have h := up_emb2_244
      (p := fun M R' Va =>
        ∀ a, a ∈ M → a ∈ Va → ∀ b, b ∈ M → b ∈ Va → ∀ d, d ∈ M → d ∈ Va →
          op a b ∈ R' → op b d ∈ R' → op a d ∈ R')
      (UP.all (UP.imp (UP.mem .last UT.last.old)
        (UP.all (UP.imp (UP.mem .last UT.last.old.old)
          (UP.all (UP.imp (UP.mem .last UT.last.old.old.old)
            (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old UT.last.old UT.last.old.old.old.old)
              (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old.old)
                (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old.old)))))))))
      cH er₀ hRM hVdkM
    rw [hRfix, hV_shift k hk] at h
    exact fun a b d ha hb hd hab hbd =>
      h.mp (fun a' _ ha' b' _ hb' d' _ hd' hab' hbd' => ih a' b' d' ha' hb' hd' hab' hbd')
        a (hTH _ hVskM _ ha) ha b (hTH _ hVskM _ hb) hb d (hTH _ hVskM _ hd) hd hab hbd
  have hall : ∀ n, n ∈ omega V →
      ∀ a b d, a ∈ vRank (app dSeq n) → b ∈ vRank (app dSeq n) → d ∈ vRank (app dSeq n) →
        op a b ∈ R → op b d ∈ R → op a d ∈ R :=
    omega_induction
      (fun n => ∀ a b d, a ∈ vRank (app dSeq n) → b ∈ vRank (app dSeq n) →
        d ∈ vRank (app dSeq n) →
        op a b ∈ R → op b d ∈ R → op a d ∈ R)
      (by definable)
      hbase
      hstep
  obtain ⟨n, hn, hxn, hyn, hzn⟩ := common_vRank_triple_244 oσ hd_ord hσ_cov hxσ hyσ hzσ
  exact hall n hn x y z hxn hyn hzn hxy hyz

/-- **Theorem 5 (`Wave 127 Front D`, `⊢ False`)**:
Refutes transitivity of an `r₀`-fixed `R ∈ vRank H` on `V_{δ*}` together with a failing triple
in `V_{σ_O}`. -/
theorem no_1extendible_intI3_with_r0_fixed_rel_transitive_on_vDeltaStar_failing_in_vSigmaO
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
      ∀ R, R ∈ vRank H → app r₀ R = R →
        (∀ x y z, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → z ∈ vRank (app dSeq ∅) →
          op x y ∈ R → op y z ∈ R → op x z ∈ R) →
        (∃ x y z, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧ z ∈ vRank σ_O ∧
          op x y ∈ R ∧ op y z ∈ R ∧ op x z ∉ R) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, htr⟩ :=
    oneExtendible_intI3_r0_fixed_rel_transitive_on_vDeltaStar_is_transitive_on_vSigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun R hRM hRfix hbase ⟨x, y, z, hx, hy, hz, hxy, hyz, hnxz⟩ =>
      hnxz (htr R hRM hRfix hbase x y z hx hy hz hxy hyz)⟩

/-- **Theorem 6 (`Wave 127 Front D`, `⊢ False`)**:
Refutes linearity of an `r₀`-fixed `R ∈ vRank H` on `V_{δ*}` together with an incomparable
distinct pair in `V_{σ_O}`. -/
theorem no_1extendible_intI3_with_r0_fixed_rel_linear_on_vDeltaStar_incomparable_in_vSigmaO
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
      ∀ R, R ∈ vRank H → app r₀ R = R →
        (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) →
          x = y ∨ op x y ∈ R ∨ op y x ∈ R) →
        (∃ x y, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧
          x ≠ y ∧ op x y ∉ R ∧ op y x ∉ R) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w127_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun R hRM hRfix hbase ⟨x, y, hxσ, hyσ, hneq, hnxy, hnyx⟩ => ?_⟩
  let dSeq := iterOrdSeq (app p t₀) δstar
  have hbase_imp : ∀ a b, a ∈ vRank (app dSeq ∅) → b ∈ vRank (app dSeq ∅) →
      a ≠ b → op a b ∉ R → op b a ∈ R := fun a b ha hb hne hnab => by
    rcases hbase a b ha hb with rfl | hab | hba
    · exact (hne rfl).elim
    · exact (hnab hab).elim
    · exact hba
  have hstep : ∀ k, k ∈ omega V →
      (∀ a b, a ∈ vRank (app dSeq k) → b ∈ vRank (app dSeq k) →
        a ≠ b → op a b ∉ R → op b a ∈ R) →
      (∀ a b, a ∈ vRank (app dSeq (succ k)) → b ∈ vRank (app dSeq (succ k)) →
        a ≠ b → op a b ∉ R → op b a ∈ R) := fun k hk ih => by
    have hVdkM : vRank (app dSeq k) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ k hk))
    have hVskM : vRank (app dSeq (succ k)) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ (succ k) (succ_mem_omega hk)))
    have h := up_emb2_244
      (p := fun M R' Va =>
        ∀ a, a ∈ M → a ∈ Va → ∀ b, b ∈ M → b ∈ Va →
          a ≠ b → op a b ∉ R' → op b a ∈ R')
      (UP.all (UP.imp (UP.mem .last UT.last.old)
        (UP.all (UP.imp (UP.mem .last UT.last.old.old)
          (UP.imp (UP.neg (UP.eq UT.last.old .last))
            (UP.imp (UP.neg (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old))
              (UP.opMem (fun _ h => h.trans) .last UT.last.old UT.last.old.old.old)))))))
      cH er₀ hRM hVdkM
    rw [hRfix, hV_shift k hk] at h
    exact fun a b ha hb hne hnab =>
      h.mp (fun a' _ ha' b' _ hb' hne' hnab' => ih a' b' ha' hb' hne' hnab')
        a (hTH _ hVskM _ ha) ha b (hTH _ hVskM _ hb) hb hne hnab
  have hall : ∀ n, n ∈ omega V →
      ∀ a b, a ∈ vRank (app dSeq n) → b ∈ vRank (app dSeq n) →
        a ≠ b → op a b ∉ R → op b a ∈ R :=
    omega_induction
      (fun n => ∀ a b, a ∈ vRank (app dSeq n) → b ∈ vRank (app dSeq n) →
        a ≠ b → op a b ∉ R → op b a ∈ R)
      (by definable)
      hbase_imp
      hstep
  obtain ⟨n, hn, hxn, hyn⟩ := common_vRank_pair_244 oσ hd_ord hσ_cov hxσ hyσ
  exact hnyx (hall n hn x y hxn hyn hneq hnxy)

end OneExtendibleTRSigmaOBinaryRelationPropertiesRigidityCliff

/-! ## Section 4: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_rel_reflexive_on_vDeltaStar_is_reflexive_on_vSigmaO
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
        ∀ R, R ∈ vRank H → app r₀ R = R →
          (∀ x, x ∈ vRank (app dSeq ∅) → op x x ∈ R) →
          ∀ x, x ∈ vRank σ_O → op x x ∈ R :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_rel_reflexive_on_vDeltaStar_is_reflexive_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_rel_symmetric_on_vDeltaStar_is_symmetric_on_vSigmaO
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
        ∀ R, R ∈ vRank H → app r₀ R = R →
          (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → op x y ∈ R → op y x ∈ R) →
          ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → op x y ∈ R → op y x ∈ R :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_rel_symmetric_on_vDeltaStar_is_symmetric_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_rel_antisymmetric_on_vDeltaStar_is_antisymmetric_on_vSigmaO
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
        ∀ R, R ∈ vRank H → app r₀ R = R →
          (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) →
            op x y ∈ R → op y x ∈ R → x = y) →
          ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
            op x y ∈ R → op y x ∈ R → x = y :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_rel_antisymmetric_on_vDeltaStar_is_antisymmetric_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_rel_transitive_on_vDeltaStar_is_transitive_on_vSigmaO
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
        ∀ R, R ∈ vRank H → app r₀ R = R →
          (∀ x y z, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → z ∈ vRank (app dSeq ∅) →
            op x y ∈ R → op y z ∈ R → op x z ∈ R) →
          ∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → z ∈ vRank σ_O →
            op x y ∈ R → op y z ∈ R → op x z ∈ R :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_rel_transitive_on_vDeltaStar_is_transitive_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_rel_transitive_on_vDeltaStar_failing_in_vSigmaO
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
        ∀ R, R ∈ vRank H → app r₀ R = R →
          (∀ x y z, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → z ∈ vRank (app dSeq ∅) →
            op x y ∈ R → op y z ∈ R → op x z ∈ R) →
          (∃ x y z, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧ z ∈ vRank σ_O ∧
            op x y ∈ R ∧ op y z ∈ R ∧ op x z ∉ R) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_rel_transitive_on_vDeltaStar_failing_in_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_rel_linear_on_vDeltaStar_incomparable_in_vSigmaO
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
        ∀ R, R ∈ vRank H → app r₀ R = R →
          (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) →
            x = y ∨ op x y ∈ R ∨ op y x ∈ R) →
          (∃ x y, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧
            x ≠ y ∧ op x y ∉ R ∧ op y x ∉ R) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_rel_linear_on_vDeltaStar_incomparable_in_vSigmaO
      oκ oH ep cp hq cqc hcκ

end
end Bk
