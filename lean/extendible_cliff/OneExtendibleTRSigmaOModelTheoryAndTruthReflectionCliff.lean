import OneExtendibleTRSigmaOTransitiveAndExtensionalSetRigidityCliff

/-!
# Pure-`ZF` Wave 129 Front C: Set-Theoretic Constructor Closure Propagation on `V_{σ_O}` Cliff
(`Wave 129`, **104th `extendible_cliff/` Module**)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

For ANY `r₀`-fixed `A ∈ vRank H` (`app r₀ A = A`):

1. **`oneExtendible_intI3_r0_fixed_set_singleton_closed_on_vDeltaStar_is_singleton_closed_on_vSigmaO`**:
   If `∀ x ∈ vRank (app dSeq ∅), x ∈ A → up x x ∈ A`, then
   `∀ x ∈ vRank σ_O, x ∈ A → up x x ∈ A`.
2. **`oneExtendible_intI3_r0_fixed_set_op_closed_on_vDeltaStar_is_op_closed_on_vSigmaO`**:
   If `∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → x ∈ A → y ∈ A → op x y ∈ A`,
   then `∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → x ∈ A → y ∈ A → op x y ∈ A`.
3. **`no_1extendible_intI3_with_r0_fixed_set_op_closed_on_vDeltaStar_failing_in_vSigmaO`** (`⊢ False`):
   Refutes ordered-pair closure on `V_{δ*}` together with
   `∃ x y, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧ x ∈ A ∧ y ∈ A ∧ op x y ∉ A`.
4. **`oneExtendible_intI3_r0_fixed_set_succ_closed_on_vDeltaStar_is_succ_closed_on_vSigmaO`**:
   If `∀ x ∈ vRank (app dSeq ∅), x ∈ A → succ x ∈ A`, then
   `∀ x ∈ vRank σ_O, x ∈ A → succ x ∈ A`.
5. **`oneExtendible_intI3_r0_fixed_set_union_closed_on_vDeltaStar_is_union_closed_on_vSigmaO`**:
   If `∀ x ∈ vRank (app dSeq ∅), x ∈ A → un x ∈ A`, then
   `∀ x ∈ vRank σ_O, x ∈ A → un x ∈ A`.
6. **`no_1extendible_intI3_with_r0_fixed_set_union_closed_on_vDeltaStar_failing_in_vSigmaO`** (`⊢ False`):
   Refutes unary-union closure on `V_{δ*}` together with
   `∃ x, x ∈ vRank σ_O ∧ x ∈ A ∧ un x ∉ A`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOModelTheoryAndTruthReflectionCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Minimal Elementarity & `σ_O` / `dSeq` Helpers (`Wave 129 Front C`) -/

private theorem up_emb2_w129c {p : V → V → V → Prop}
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

private theorem up_emb3_w129c {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_w129c {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_w129c (p := fun _ f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_w129c (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_w129c {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_w129c (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

private theorem oneExtendible_w129c_setup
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
      (∀ n, n ∈ omega V → Ord (app dSeq n) ∧ app dSeq n ∈ σ_O) ∧
      (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n) ∧
      (∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n))) := by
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
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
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
    have h := elem_app_eq_w129c cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩
  have hrVdn : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)) :=
    fun n hn => by
      have hdnH : app dSeq n ∈ H := oH.mem_trans hσH (hd_in_σ n hn)
      rw [elem_preserves_vRank_w129c cH er₀ (hd_ord n hn) hdnH
        (by rw [← hds n hn]; exact hd_ord (succ n) (succ_mem_omega hn)), ← hds n hn]
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    fun n hn => ⟨hd_ord n hn, hd_in_σ n hn⟩, hσ_cov, hrVdn⟩

private theorem common_vRank_dSeq_w129c {σ_O dSeq x y : V}
    (oσ : Ord σ_O)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hxσ : x ∈ vRank σ_O) (hyσ : y ∈ vRank σ_O) :
    ∃ n, n ∈ omega V ∧ x ∈ vRank (app dSeq n) ∧ y ∈ vRank (app dSeq n) := by
  obtain ⟨α, hασ, hx_sub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨β, hβσ, hy_sub⟩ := (mem_vRank_iff oσ).mp hyσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  obtain ⟨m, hm, hβm⟩ := hσ_cov β hβσ
  rcases (hd_ord n hn).trichotomy (hd_ord m hm) with hlt | heq | hgt
  · have hαm : α ∈ app dSeq m := (hd_ord m hm).1 _ hlt α hαn
    exact ⟨m, hm, (mem_vRank_iff (hd_ord m hm)).mpr ⟨α, hαm, hx_sub⟩,
      (mem_vRank_iff (hd_ord m hm)).mpr ⟨β, hβm, hy_sub⟩⟩
  · have hαm : α ∈ app dSeq m := heq ▸ hαn
    exact ⟨m, hm, (mem_vRank_iff (hd_ord m hm)).mpr ⟨α, hαm, hx_sub⟩,
      (mem_vRank_iff (hd_ord m hm)).mpr ⟨β, hβm, hy_sub⟩⟩
  · have hβn : β ∈ app dSeq n := (hd_ord n hn).1 _ hgt β hβm
    exact ⟨n, hn, (mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hx_sub⟩,
      (mem_vRank_iff (hd_ord n hn)).mpr ⟨β, hβn, hy_sub⟩⟩

/-! ## Section 2: Public Theorems 1–6 (`Wave 129 Front C`, 104th `extendible_cliff/` Module) -/

/-- **Theorem 1 (`Wave 129 Front C`)**:
If an `r₀`-fixed set `A ∈ vRank H` (`app r₀ A = A`) is closed under singleton (`up x x ∈ A`)
on `V_{δ*}`, then it is closed under singleton on ALL of `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_set_singleton_closed_on_vDeltaStar_is_singleton_closed_on_vSigmaO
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
      ∀ A, A ∈ vRank H → app r₀ A = A →
        (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → up x x ∈ A) →
        ∀ x, x ∈ vRank σ_O → x ∈ A → up x x ∈ A := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w129c_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq A hAM hAfix hsg0
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hsg_all : ∀ n, n ∈ omega V →
      ∀ x, x ∈ vRank H → x ∈ vRank (app dSeq n) → x ∈ A →
        ∀ z, z ∈ vRank H → z = up x x → z ∈ A :=
    omega_induction
      (fun n => ∀ x, x ∈ vRank H → x ∈ vRank (app dSeq n) → x ∈ A →
        ∀ z, z ∈ vRank H → z = up x x → z ∈ A)
      (by definable)
      (fun x _ hx0 hxA z _ hz => by rw [hz]; exact hsg0 x hx0 hxA)
      (fun n hn ih => by
        have hVnM : vRank (app dSeq n) ∈ vRank H :=
          vRank_mem_vRank oH (oH.mem_trans hσH (hd_info n hn).2)
        have h1 := (up_emb2_w129c (p := fun M Vn A' =>
            ∀ x, x ∈ M → x ∈ Vn → x ∈ A' →
              ∀ z, z ∈ M → z = up x x → z ∈ A')
          (UP.all (UP.imp (UP.mem .last UT.last.old.old)
            (UP.imp (UP.mem .last UT.last.old)
              (UP.all (UP.imp (UP.isUp (fun _ h => h.trans) UT.last.old UT.last.old .last)
                (UP.mem .last UT.last.old.old))))))
          cH er₀ hVnM hAM).mp ih
        rw [hrVdn n hn, hAfix] at h1
        exact h1)
  intro x hxσ hxA
  obtain ⟨α, hασ, hx_sub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  have hxn : x ∈ vRank (app dSeq n) :=
    (mem_vRank_iff (hd_info n hn).1).mpr ⟨α, hαn, hx_sub⟩
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  have hxM : x ∈ vRank H := hTH _ hVσM _ hxσ
  have hupM : up x x ∈ vRank H := hcl.2.1 hxM hxM
  exact hsg_all n hn x hxM hxn hxA (up x x) hupM rfl

/-- **Theorem 2 (`Wave 129 Front C`)**:
If an `r₀`-fixed set `A ∈ vRank H` (`app r₀ A = A`) is closed under Kuratowski ordered pair
(`op x y ∈ A`) on `V_{δ*}`, then it is closed under `op x y` on ALL of `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_set_op_closed_on_vDeltaStar_is_op_closed_on_vSigmaO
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
      ∀ A, A ∈ vRank H → app r₀ A = A →
        (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) →
          x ∈ A → y ∈ A → op x y ∈ A) →
        ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
          x ∈ A → y ∈ A → op x y ∈ A := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w129c_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq A hAM hAfix hop0
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hop_all : ∀ n, n ∈ omega V →
      ∀ x, x ∈ vRank H → ∀ y, y ∈ vRank H →
        x ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq n) →
        x ∈ A → y ∈ A →
        ∀ a, a ∈ vRank H → a = up x x →
          ∀ b, b ∈ vRank H → b = up x y →
            ∀ z, z ∈ vRank H → z = up a b → z ∈ A :=
    omega_induction
      (fun n => ∀ x, x ∈ vRank H → ∀ y, y ∈ vRank H →
        x ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq n) →
        x ∈ A → y ∈ A →
        ∀ a, a ∈ vRank H → a = up x x →
          ∀ b, b ∈ vRank H → b = up x y →
            ∀ z, z ∈ vRank H → z = up a b → z ∈ A)
      (by definable)
      (fun x _ y _ hx0 hy0 hxA hyA a _ ha b _ hb z _ hz => by
        rw [hz, ha, hb]
        exact hop0 x y hx0 hy0 hxA hyA)
      (fun n hn ih => by
        have hVnM : vRank (app dSeq n) ∈ vRank H :=
          vRank_mem_vRank oH (oH.mem_trans hσH (hd_info n hn).2)
        have h1 := (up_emb2_w129c (p := fun M Vn A' =>
            ∀ x, x ∈ M → ∀ y, y ∈ M → x ∈ Vn → y ∈ Vn →
              x ∈ A' → y ∈ A' →
              ∀ a, a ∈ M → a = up x x →
                ∀ b, b ∈ M → b = up x y →
                  ∀ z, z ∈ M → z = up a b → z ∈ A')
          (UP.all (UP.all
            (UP.imp (UP.mem UT.last.old UT.last.old.old.old)
              (UP.imp (UP.mem .last UT.last.old.old.old)
                (UP.imp (UP.mem UT.last.old UT.last.old.old)
                  (UP.imp (UP.mem .last UT.last.old.old)
                    (UP.all (UP.imp (UP.isUp (fun _ h => h.trans) UT.last.old.old UT.last.old.old .last)
                      (UP.all (UP.imp (UP.isUp (fun _ h => h.trans) UT.last.old.old.old UT.last.old.old .last)
                        (UP.all (UP.imp (UP.isUp (fun _ h => h.trans) UT.last.old.old UT.last.old .last)
                          (UP.mem .last UT.last.old.old.old.old.old)))))))))))))
          cH er₀ hVnM hAM).mp ih
        rw [hrVdn n hn, hAfix] at h1
        exact h1)
  intro x y hxσ hyσ hxA hyA
  obtain ⟨n, hn, hxn, hyn⟩ := common_vRank_dSeq_w129c oσ (fun k hk => (hd_info k hk).1) hσ_cov hxσ hyσ
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  have hxM : x ∈ vRank H := hTH _ hVσM _ hxσ
  have hyM : y ∈ vRank H := hTH _ hVσM _ hyσ
  have haM : up x x ∈ vRank H := hcl.2.1 hxM hxM
  have hbM : up x y ∈ vRank H := hcl.2.1 hxM hyM
  have hzM : up (up x x) (up x y) ∈ vRank H := hcl.2.1 haM hbM
  exact hop_all n hn x hxM y hyM hxn hyn hxA hyA (up x x) haM rfl (up x y) hbM rfl (op x y) hzM rfl

/-- **Theorem 3 (`Wave 129 Front C`)**:
Refutes an `r₀`-fixed set `A ∈ vRank H` ordered-pair closed on `V_{δ*}` failing ordered-pair
closure at any `x, y ∈ V_{σ_O}` (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_set_op_closed_on_vDeltaStar_failing_in_vSigmaO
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
      ∀ A, A ∈ vRank H → app r₀ A = A →
        (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) →
          x ∈ A → y ∈ A → op x y ∈ A) →
        (∃ x y, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧ x ∈ A ∧ y ∈ A ∧ op x y ∉ A) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hop⟩ :=
    oneExtendible_intI3_r0_fixed_set_op_closed_on_vDeltaStar_is_op_closed_on_vSigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A hAM hAfix hop0 ⟨x, y, hxσ, hyσ, hxA, hyA, hnop⟩ =>
      hnop (hop A hAM hAfix hop0 x y hxσ hyσ hxA hyA)⟩

/-- **Theorem 4 (`Wave 129 Front C`)**:
If an `r₀`-fixed set `A ∈ vRank H` (`app r₀ A = A`) is closed under von Neumann successor
(`succ x ∈ A`) on `V_{δ*}`, then it is closed under `succ x` on ALL of `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_set_succ_closed_on_vDeltaStar_is_succ_closed_on_vSigmaO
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
      ∀ A, A ∈ vRank H → app r₀ A = A →
        (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → succ x ∈ A) →
        ∀ x, x ∈ vRank σ_O → x ∈ A → succ x ∈ A := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w129c_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq A hAM hAfix hsc0
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hsc_all : ∀ n, n ∈ omega V →
      ∀ x, x ∈ vRank H → x ∈ vRank (app dSeq n) → x ∈ A →
        ∀ z, z ∈ vRank H → (∀ w, w ∈ vRank H → (w ∈ z ↔ w ∈ x ∨ w = x)) → z ∈ A :=
    omega_induction
      (fun n => ∀ x, x ∈ vRank H → x ∈ vRank (app dSeq n) → x ∈ A →
        ∀ z, z ∈ vRank H → (∀ w, w ∈ vRank H → (w ∈ z ↔ w ∈ x ∨ w = x)) → z ∈ A)
      (by definable)
      (fun x hxM hx0 hxA z hzM hz => by
        have hzeq : z = succ x := by
          apply ext; intro w
          by_cases hwM : w ∈ vRank H
          · exact (hz w hwM).trans mem_succ.symm
          · constructor
            · intro hwz; exact (hwM (hTH _ hzM _ hwz)).elim
            · intro h; rcases mem_succ.mp h with hwx | rfl
              · exact (hwM (hTH _ hxM _ hwx)).elim
              · exact (hwM hxM).elim
        rw [hzeq]
        exact hsc0 x hx0 hxA)
      (fun n hn ih => by
        have hVnM : vRank (app dSeq n) ∈ vRank H :=
          vRank_mem_vRank oH (oH.mem_trans hσH (hd_info n hn).2)
        have h1 := (up_emb2_w129c (p := fun M Vn A' =>
            ∀ x, x ∈ M → x ∈ Vn → x ∈ A' →
              ∀ z, z ∈ M → (∀ w, w ∈ M → (w ∈ z ↔ w ∈ x ∨ w = x)) → z ∈ A')
          (UP.all (UP.imp (UP.mem .last UT.last.old.old)
            (UP.imp (UP.mem .last UT.last.old)
              (UP.all (UP.imp
                (UP.all (UP.iff (UP.mem .last UT.last.old)
                  (UP.or (UP.mem .last UT.last.old.old)
                    (UP.eq .last UT.last.old.old))))
                (UP.mem .last UT.last.old.old))))))
          cH er₀ hVnM hAM).mp ih
        rw [hrVdn n hn, hAfix] at h1
        exact h1)
  intro x hxσ hxA
  obtain ⟨α, hασ, hx_sub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  have hxn : x ∈ vRank (app dSeq n) :=
    (mem_vRank_iff (hd_info n hn).1).mpr ⟨α, hαn, hx_sub⟩
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  have hxM : x ∈ vRank H := hTH _ hVσM _ hxσ
  have hsxM : succ x ∈ vRank H := hcl.2.2.1 (hcl.2.1 hxM (hcl.2.1 hxM hxM))
  exact hsc_all n hn x hxM hxn hxA (succ x) hsxM (fun _ _ => mem_succ)

/-- **Theorem 5 (`Wave 129 Front C`)**:
If an `r₀`-fixed set `A ∈ vRank H` (`app r₀ A = A`) is closed under unary union
(`un x ∈ A`) on `V_{δ*}`, then it is closed under `un x` on ALL of `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_set_union_closed_on_vDeltaStar_is_union_closed_on_vSigmaO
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
      ∀ A, A ∈ vRank H → app r₀ A = A →
        (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → un x ∈ A) →
        ∀ x, x ∈ vRank σ_O → x ∈ A → un x ∈ A := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w129c_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq A hAM hAfix hu0
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hu_all : ∀ n, n ∈ omega V →
      ∀ x, x ∈ vRank H → x ∈ vRank (app dSeq n) → x ∈ A →
        ∀ z, z ∈ vRank H →
          (∀ w, w ∈ vRank H → (w ∈ z ↔ ∃ s, s ∈ vRank H ∧ s ∈ x ∧ w ∈ s)) → z ∈ A :=
    omega_induction
      (fun n => ∀ x, x ∈ vRank H → x ∈ vRank (app dSeq n) → x ∈ A →
        ∀ z, z ∈ vRank H →
          (∀ w, w ∈ vRank H → (w ∈ z ↔ ∃ s, s ∈ vRank H ∧ s ∈ x ∧ w ∈ s)) → z ∈ A)
      (by definable)
      (fun x hxM hx0 hxA z hzM hz => by
        have hzeq : z = un x := by
          apply ext; intro w
          by_cases hwM : w ∈ vRank H
          · refine (hz w hwM).trans ?_
            constructor
            · rintro ⟨s, _, hsx, hws⟩; exact mem_un.mpr ⟨s, hsx, hws⟩
            · intro h; obtain ⟨s, hsx, hws⟩ := mem_un.mp h
              exact ⟨s, hTH _ hxM _ hsx, hsx, hws⟩
          · constructor
            · intro hwz; exact (hwM (hTH _ hzM _ hwz)).elim
            · intro h; obtain ⟨s, hsx, hws⟩ := mem_un.mp h
              exact (hwM (hTH _ (hTH _ hxM _ hsx) _ hws)).elim
        rw [hzeq]
        exact hu0 x hx0 hxA)
      (fun n hn ih => by
        have hVnM : vRank (app dSeq n) ∈ vRank H :=
          vRank_mem_vRank oH (oH.mem_trans hσH (hd_info n hn).2)
        have h1 := (up_emb2_w129c (p := fun M Vn A' =>
            ∀ x, x ∈ M → x ∈ Vn → x ∈ A' →
              ∀ z, z ∈ M →
                (∀ w, w ∈ M → (w ∈ z ↔ ∃ s, s ∈ M ∧ s ∈ x ∧ w ∈ s)) → z ∈ A')
          (UP.all (UP.imp (UP.mem .last UT.last.old.old)
            (UP.imp (UP.mem .last UT.last.old)
              (UP.all (UP.imp
                (UP.all (UP.iff (UP.mem .last UT.last.old)
                  (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
                    (UP.mem UT.last.old .last)))))
                (UP.mem .last UT.last.old.old))))))
          cH er₀ hVnM hAM).mp ih
        rw [hrVdn n hn, hAfix] at h1
        exact h1)
  intro x hxσ hxA
  obtain ⟨α, hασ, hx_sub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  have hxn : x ∈ vRank (app dSeq n) :=
    (mem_vRank_iff (hd_info n hn).1).mpr ⟨α, hαn, hx_sub⟩
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  have hxM : x ∈ vRank H := hTH _ hVσM _ hxσ
  have huM : un x ∈ vRank H := hcl.2.2.1 hxM
  refine hu_all n hn x hxM hxn hxA (un x) huM fun w _ => ?_
  constructor
  · intro h; obtain ⟨s, hsx, hws⟩ := mem_un.mp h
    exact ⟨s, hTH _ hxM _ hsx, hsx, hws⟩
  · rintro ⟨s, _, hsx, hws⟩; exact mem_un.mpr ⟨s, hsx, hws⟩

/-- **Theorem 6 (`Wave 129 Front C`)**:
Refutes an `r₀`-fixed set `A ∈ vRank H` unary-union closed on `V_{δ*}` failing unary-union
closure at any `x ∈ V_{σ_O}` (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_set_union_closed_on_vDeltaStar_failing_in_vSigmaO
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
      ∀ A, A ∈ vRank H → app r₀ A = A →
        (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → un x ∈ A) →
        (∃ x, x ∈ vRank σ_O ∧ x ∈ A ∧ un x ∉ A) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hu⟩ :=
    oneExtendible_intI3_r0_fixed_set_union_closed_on_vDeltaStar_is_union_closed_on_vSigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A hAM hAfix hu0 ⟨x, hxσ, hxA, hnun⟩ =>
      hnun (hu A hAM hAfix hu0 x hxσ hxA)⟩

end OneExtendibleTRSigmaOModelTheoryAndTruthReflectionCliff

/-! ## Section 3: `Bk.ModelsZFAxioms` Lifts (`6/6` Lifts, `12/12` Exported Theorems) -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_set_singleton_closed_on_vDeltaStar_is_singleton_closed_on_vSigmaO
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
        ∀ A, A ∈ vRank H → app r₀ A = A →
          (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → up x x ∈ A) →
          ∀ x, x ∈ vRank σ_O → x ∈ A → up x x ∈ A :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_set_singleton_closed_on_vDeltaStar_is_singleton_closed_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_set_op_closed_on_vDeltaStar_is_op_closed_on_vSigmaO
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
        ∀ A, A ∈ vRank H → app r₀ A = A →
          (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) →
            x ∈ A → y ∈ A → op x y ∈ A) →
          ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
            x ∈ A → y ∈ A → op x y ∈ A :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_set_op_closed_on_vDeltaStar_is_op_closed_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_set_op_closed_on_vDeltaStar_failing_in_vSigmaO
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
        ∀ A, A ∈ vRank H → app r₀ A = A →
          (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) →
            x ∈ A → y ∈ A → op x y ∈ A) →
          (∃ x y, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧ x ∈ A ∧ y ∈ A ∧ op x y ∉ A) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_set_op_closed_on_vDeltaStar_failing_in_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_set_succ_closed_on_vDeltaStar_is_succ_closed_on_vSigmaO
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
        ∀ A, A ∈ vRank H → app r₀ A = A →
          (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → succ x ∈ A) →
          ∀ x, x ∈ vRank σ_O → x ∈ A → succ x ∈ A :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_set_succ_closed_on_vDeltaStar_is_succ_closed_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_set_union_closed_on_vDeltaStar_is_union_closed_on_vSigmaO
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
        ∀ A, A ∈ vRank H → app r₀ A = A →
          (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → un x ∈ A) →
          ∀ x, x ∈ vRank σ_O → x ∈ A → un x ∈ A :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_set_union_closed_on_vDeltaStar_is_union_closed_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_set_union_closed_on_vDeltaStar_failing_in_vSigmaO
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
        ∀ A, A ∈ vRank H → app r₀ A = A →
          (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → un x ∈ A) →
          (∃ x, x ∈ vRank σ_O ∧ x ∈ A ∧ un x ∉ A) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_set_union_closed_on_vDeltaStar_failing_in_vSigmaO
      oκ oH ep cp hq cqc hcκ

end
end Bk
