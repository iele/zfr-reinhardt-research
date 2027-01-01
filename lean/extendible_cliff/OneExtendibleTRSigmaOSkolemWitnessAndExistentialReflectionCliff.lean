import OneExtendibleTRSigmaOEndomorphismHomRigidityCliff

/-!
# Pure-`ZF` Wave 129 Front A: Existential Relation-Witness Propagation Cliff on `V_{σ_O}`
(`Wave 129 Front A` — 102nd `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

For any `r₀`-fixed `R ∈ vRank H` (`app r₀ R = R`), we prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_rel_left_total_on_vDeltaStar_is_left_total_on_vSigmaO`**:
   If `∀ x ∈ vRank (app dSeq ∅), ∃ y ∈ vRank (app dSeq ∅), op x y ∈ R`,
   then `∀ x ∈ vRank σ_O, ∃ y ∈ vRank σ_O, op x y ∈ R`.
2. **`no_1extendible_intI3_with_r0_fixed_rel_left_total_on_vDeltaStar_dead_end_in_vSigmaO`** (`⊢ False`):
   Refutes left-totality on `V_{δ*}` together with
   `∃ x ∈ vRank σ_O, ∀ y ∈ vRank σ_O, op x y ∉ R`.
3. **`oneExtendible_intI3_r0_fixed_rel_right_total_on_vDeltaStar_is_right_total_on_vSigmaO`**:
   If `∀ y ∈ vRank (app dSeq ∅), ∃ x ∈ vRank (app dSeq ∅), op x y ∈ R`,
   then `∀ y ∈ vRank σ_O, ∃ x ∈ vRank σ_O, op x y ∈ R`.
4. **`oneExtendible_intI3_r0_fixed_rel_directed_on_vDeltaStar_is_directed_on_vSigmaO`**:
   If `∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → ∃ z ∈ vRank (app dSeq ∅), op x z ∈ R ∧ op y z ∈ R`,
   then `∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → ∃ z ∈ vRank σ_O, op x z ∈ R ∧ op y z ∈ R`.
5. **`no_1extendible_intI3_with_r0_fixed_rel_directed_on_vDeltaStar_unbounded_pair_in_vSigmaO`** (`⊢ False`):
   Refutes directedness on `V_{δ*}` together with
   `∃ x y, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧ ∀ z ∈ vRank σ_O, ¬ (op x z ∈ R ∧ op y z ∈ R)`.
6. **`oneExtendible_intI3_r0_fixed_rel_dense_on_vDeltaStar_is_dense_on_vSigmaO`**:
   If `∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → op x y ∈ R → ∃ z ∈ vRank (app dSeq ∅), op x z ∈ R ∧ op z y ∈ R`,
   then `∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → op x y ∈ R → ∃ z ∈ vRank σ_O, op x z ∈ R ∧ op z y ∈ R`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOSkolemWitnessAndExistentialReflectionCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementarity & `r₀`-Invariance Helpers (`Wave 129 Front A`) -/

private theorem up_emb2_w129a {p : V → V → V → Prop}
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

private theorem up_emb3_w129a {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_w129a {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_w129a (p := fun _ f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_w129a (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_w129a {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_w129a (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

/-- Master Wave 129 Front A setup providing `r₀`-elementarity on `vRank H`, `dSeq`
step/rank-shift identities, and coverage of `σ_O`. -/
private theorem oneExtendible_w129a_setup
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
    have h := elem_app_eq_w129a cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)) :=
    fun n hn => by
      have hdnH : app dSeq n ∈ H := oH.mem_trans hσH (hd_in_σ n hn)
      have hord_succ : Ord (app r₀ (app dSeq n)) := by
        rw [← hds n hn]; exact hd_ord (succ n) (succ_mem_omega hn)
      rw [elem_preserves_vRank_w129a cH er₀ (hd_ord n hn) hdnH hord_succ, ← hds n hn]
  have hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩

private theorem mem_vDn_to_vSigmaO_w129a {σ_O dSeq x n : V}
    (oσ : Ord σ_O) (odn : Ord (app dSeq n)) (hdn : app dSeq n ∈ σ_O)
    (hx : x ∈ vRank (app dSeq n)) : x ∈ vRank σ_O := by
  obtain ⟨α, hα, hsub⟩ := (mem_vRank_iff odn).mp hx
  exact (mem_vRank_iff oσ).mpr ⟨α, oσ.1 _ hdn _ hα, hsub⟩

private theorem lift_pair_vDn_to_vSigmaO_w129a {σ_O dSeq : V} {P : V → V → Prop}
    (oσ : Ord σ_O)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hAll : ∀ n, n ∈ omega V → ∀ x y, x ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq n) → P x y) :
    ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → P x y := by
  intro x y hxσ hyσ
  obtain ⟨α, hασ, hsubx⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨β, hβσ, hsuby⟩ := (mem_vRank_iff oσ).mp hyσ
  obtain ⟨n₁, hn₁, hαn₁⟩ := hσ_cov α hασ
  obtain ⟨n₂, hn₂, hβn₂⟩ := hσ_cov β hβσ
  rcases (hd_ord n₁ hn₁).trichotomy (hd_ord n₂ hn₂) with hlt | heqd | hgt
  · have hx2 : x ∈ vRank (app dSeq n₂) :=
      (mem_vRank_iff (hd_ord n₂ hn₂)).mpr ⟨α, (hd_ord n₂ hn₂).1 _ hlt _ hαn₁, hsubx⟩
    have hy2 : y ∈ vRank (app dSeq n₂) :=
      (mem_vRank_iff (hd_ord n₂ hn₂)).mpr ⟨β, hβn₂, hsuby⟩
    exact hAll n₂ hn₂ x y hx2 hy2
  · have hx1 : x ∈ vRank (app dSeq n₁) :=
      (mem_vRank_iff (hd_ord n₁ hn₁)).mpr ⟨α, hαn₁, hsubx⟩
    have hy1 : y ∈ vRank (app dSeq n₁) :=
      (mem_vRank_iff (hd_ord n₁ hn₁)).mpr ⟨β, heqd ▸ hβn₂, hsuby⟩
    exact hAll n₁ hn₁ x y hx1 hy1
  · have hx1 : x ∈ vRank (app dSeq n₁) :=
      (mem_vRank_iff (hd_ord n₁ hn₁)).mpr ⟨α, hαn₁, hsubx⟩
    have hy1 : y ∈ vRank (app dSeq n₁) :=
      (mem_vRank_iff (hd_ord n₁ hn₁)).mpr ⟨β, (hd_ord n₁ hn₁).1 _ hgt _ hβn₂, hsuby⟩
    exact hAll n₁ hn₁ x y hx1 hy1

/-! ## Section 2: Existential Witness Propagation Helpers (`Wave 129 Front A`) -/

private theorem rel_left_total_prop_w129a
    {H r₀ σ_O dSeq R : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hRM : R ∈ vRank H) (hRfix : app r₀ R = R)
    (htot0 : ∀ x, x ∈ vRank (app dSeq ∅) → ∃ y, y ∈ vRank (app dSeq ∅) ∧ op x y ∈ R) :
    ∀ x, x ∈ vRank σ_O → ∃ y, y ∈ vRank σ_O ∧ op x y ∈ R := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  -- context: (R, Va), then x, then y
  have dp_lt : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ x, x ∈ M → x ∈ i.2 → ∃ y, y ∈ M ∧ y ∈ i.2 ∧ op x y ∈ i.1.2) :=
    UP.all (UP.imp (UP.mem .last UT.last.old)
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old))))
  have hAll : ∀ n, n ∈ omega V →
      ∀ x, x ∈ vRank (app dSeq n) → ∃ y, y ∈ vRank (app dSeq n) ∧ op x y ∈ R := by
    refine omega_induction
      (fun n => ∀ x, x ∈ vRank (app dSeq n) → ∃ y, y ∈ vRank (app dSeq n) ∧ op x y ∈ R)
      (by definable) htot0 ?_
    intro k hk ih x hx
    have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have h_step : ∀ x', x' ∈ vRank H → x' ∈ vRank (app dSeq k) →
        ∃ y', y' ∈ vRank H ∧ y' ∈ vRank (app dSeq k) ∧ op x' y' ∈ R := by
      intro x' _ hx'
      obtain ⟨y', hy', hxy'⟩ := ih x' hx'
      exact ⟨y', hTH _ hVdkM _ hy', hy', hxy'⟩
    have h_next := (up_emb2_w129a
      (p := fun M R' Va' => ∀ x', x' ∈ M → x' ∈ Va' → ∃ y', y' ∈ M ∧ y' ∈ Va' ∧ op x' y' ∈ R')
      dp_lt cH er₀ hRM hVdkM).mp h_step
    rw [hRfix, hV_shift k hk] at h_next
    have hdskH : app dSeq (succ k) ∈ H := oH.mem_trans hσH (hd_in_σ (succ k) (succ_mem_omega hk))
    have hVdskM : vRank (app dSeq (succ k)) ∈ vRank H := vRank_mem_vRank oH hdskH
    obtain ⟨y, _, hy, hxy⟩ := h_next x (hTH _ hVdskM _ hx) hx
    exact ⟨y, hy, hxy⟩
  intro x hxσ
  obtain ⟨α, hασ, hsubx⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  have hxn : x ∈ vRank (app dSeq n) := (mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hsubx⟩
  obtain ⟨y, hy, hxy⟩ := hAll n hn x hxn
  exact ⟨y, mem_vDn_to_vSigmaO_w129a oσ (hd_ord n hn) (hd_in_σ n hn) hy, hxy⟩

private theorem rel_right_total_prop_w129a
    {H r₀ σ_O dSeq R : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hRM : R ∈ vRank H) (hRfix : app r₀ R = R)
    (hrtot0 : ∀ y, y ∈ vRank (app dSeq ∅) → ∃ x, x ∈ vRank (app dSeq ∅) ∧ op x y ∈ R) :
    ∀ y, y ∈ vRank σ_O → ∃ x, x ∈ vRank σ_O ∧ op x y ∈ R := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  -- context: (R, Va), then y, then x
  have dp_rt : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ y, y ∈ M → y ∈ i.2 → ∃ x, x ∈ M ∧ x ∈ i.2 ∧ op x y ∈ i.1.2) :=
    UP.all (UP.imp (UP.mem .last UT.last.old)
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.opMem (fun _ h => h.trans) .last UT.last.old UT.last.old.old.old))))
  have hAll : ∀ n, n ∈ omega V →
      ∀ y, y ∈ vRank (app dSeq n) → ∃ x, x ∈ vRank (app dSeq n) ∧ op x y ∈ R := by
    refine omega_induction
      (fun n => ∀ y, y ∈ vRank (app dSeq n) → ∃ x, x ∈ vRank (app dSeq n) ∧ op x y ∈ R)
      (by definable) hrtot0 ?_
    intro k hk ih y hy
    have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have h_step : ∀ y', y' ∈ vRank H → y' ∈ vRank (app dSeq k) →
        ∃ x', x' ∈ vRank H ∧ x' ∈ vRank (app dSeq k) ∧ op x' y' ∈ R := by
      intro y' _ hy'
      obtain ⟨x', hx', hxy'⟩ := ih y' hy'
      exact ⟨x', hTH _ hVdkM _ hx', hx', hxy'⟩
    have h_next := (up_emb2_w129a
      (p := fun M R' Va' => ∀ y', y' ∈ M → y' ∈ Va' → ∃ x', x' ∈ M ∧ x' ∈ Va' ∧ op x' y' ∈ R')
      dp_rt cH er₀ hRM hVdkM).mp h_step
    rw [hRfix, hV_shift k hk] at h_next
    have hdskH : app dSeq (succ k) ∈ H := oH.mem_trans hσH (hd_in_σ (succ k) (succ_mem_omega hk))
    have hVdskM : vRank (app dSeq (succ k)) ∈ vRank H := vRank_mem_vRank oH hdskH
    obtain ⟨x, _, hx, hxy⟩ := h_next y (hTH _ hVdskM _ hy) hy
    exact ⟨x, hx, hxy⟩
  intro y hyσ
  obtain ⟨α, hασ, hsuby⟩ := (mem_vRank_iff oσ).mp hyσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  have hyn : y ∈ vRank (app dSeq n) := (mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hsuby⟩
  obtain ⟨x, hx, hxy⟩ := hAll n hn y hyn
  exact ⟨x, mem_vDn_to_vSigmaO_w129a oσ (hd_ord n hn) (hd_in_σ n hn) hx, hxy⟩

private theorem rel_directed_prop_w129a
    {H r₀ σ_O dSeq R : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hRM : R ∈ vRank H) (hRfix : app r₀ R = R)
    (hdir0 : ∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) →
      ∃ z, z ∈ vRank (app dSeq ∅) ∧ op x z ∈ R ∧ op y z ∈ R) :
    ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → ∃ z, z ∈ vRank σ_O ∧ op x z ∈ R ∧ op y z ∈ R := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  -- context: (R, Va), then x, then y, then z
  have dp_dir : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ x, x ∈ M → ∀ y, y ∈ M → x ∈ i.2 → y ∈ i.2 →
        ∃ z, z ∈ M ∧ z ∈ i.2 ∧ op x z ∈ i.1.2 ∧ op y z ∈ i.1.2) :=
    UP.all (UP.all (UP.imp (UP.mem UT.last.old UT.last.old.old)
      (UP.imp (UP.mem .last UT.last.old.old)
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
          (UP.and
            (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old.old)
            (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old.old)))))))
  have hAll : ∀ n, n ∈ omega V →
      ∀ x y, x ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq n) →
        ∃ z, z ∈ vRank σ_O ∧ op x z ∈ R ∧ op y z ∈ R := by
    have hAll_n : ∀ n, n ∈ omega V →
        ∀ x y, x ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq n) →
          ∃ z, z ∈ vRank (app dSeq n) ∧ op x z ∈ R ∧ op y z ∈ R := by
      refine omega_induction
        (fun n => ∀ x y, x ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq n) →
          ∃ z, z ∈ vRank (app dSeq n) ∧ op x z ∈ R ∧ op y z ∈ R)
        (by definable) hdir0 ?_
      intro k hk ih x y hx hy
      have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
      have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
      have h_step : ∀ x', x' ∈ vRank H → ∀ y', y' ∈ vRank H →
          x' ∈ vRank (app dSeq k) → y' ∈ vRank (app dSeq k) →
          ∃ z', z' ∈ vRank H ∧ z' ∈ vRank (app dSeq k) ∧ op x' z' ∈ R ∧ op y' z' ∈ R := by
        intro x' _ y' _ hx' hy'
        obtain ⟨z', hz', hxz', hyz'⟩ := ih x' y' hx' hy'
        exact ⟨z', hTH _ hVdkM _ hz', hz', hxz', hyz'⟩
      have h_next := (up_emb2_w129a
        (p := fun M R' Va' => ∀ x', x' ∈ M → ∀ y', y' ∈ M → x' ∈ Va' → y' ∈ Va' →
          ∃ z', z' ∈ M ∧ z' ∈ Va' ∧ op x' z' ∈ R' ∧ op y' z' ∈ R')
        dp_dir cH er₀ hRM hVdkM).mp h_step
      rw [hRfix, hV_shift k hk] at h_next
      have hdskH : app dSeq (succ k) ∈ H := oH.mem_trans hσH (hd_in_σ (succ k) (succ_mem_omega hk))
      have hVdskM : vRank (app dSeq (succ k)) ∈ vRank H := vRank_mem_vRank oH hdskH
      obtain ⟨z, _, hz, hxz, hyz⟩ := h_next x (hTH _ hVdskM _ hx) y (hTH _ hVdskM _ hy) hx hy
      exact ⟨z, hz, hxz, hyz⟩
    intro n hn x y hx hy
    obtain ⟨z, hz, hxz, hyz⟩ := hAll_n n hn x y hx hy
    exact ⟨z, mem_vDn_to_vSigmaO_w129a oσ (hd_ord n hn) (hd_in_σ n hn) hz, hxz, hyz⟩
  exact lift_pair_vDn_to_vSigmaO_w129a oσ hd_ord hσ_cov hAll

private theorem rel_dense_prop_w129a
    {H r₀ σ_O dSeq R : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hRM : R ∈ vRank H) (hRfix : app r₀ R = R)
    (hdense0 : ∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → op x y ∈ R →
      ∃ z, z ∈ vRank (app dSeq ∅) ∧ op x z ∈ R ∧ op z y ∈ R) :
    ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → op x y ∈ R →
      ∃ z, z ∈ vRank σ_O ∧ op x z ∈ R ∧ op z y ∈ R := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  -- context: (R, Va), then x, then y, then z
  have dp_dense : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ x, x ∈ M → ∀ y, y ∈ M → x ∈ i.2 → y ∈ i.2 → op x y ∈ i.1.2 →
        ∃ z, z ∈ M ∧ z ∈ i.2 ∧ op x z ∈ i.1.2 ∧ op z y ∈ i.1.2) :=
    UP.all (UP.all (UP.imp (UP.mem UT.last.old UT.last.old.old)
      (UP.imp (UP.mem .last UT.last.old.old)
        (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old)
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
            (UP.and
              (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old.old)
              (UP.opMem (fun _ h => h.trans) .last UT.last.old UT.last.old.old.old.old))))))))
  have hAll : ∀ n, n ∈ omega V →
      ∀ x y, x ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq n) → op x y ∈ R →
        ∃ z, z ∈ vRank σ_O ∧ op x z ∈ R ∧ op z y ∈ R := by
    have hAll_n : ∀ n, n ∈ omega V →
        ∀ x y, x ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq n) → op x y ∈ R →
          ∃ z, z ∈ vRank (app dSeq n) ∧ op x z ∈ R ∧ op z y ∈ R := by
      refine omega_induction
        (fun n => ∀ x y, x ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq n) → op x y ∈ R →
          ∃ z, z ∈ vRank (app dSeq n) ∧ op x z ∈ R ∧ op z y ∈ R)
        (by definable) hdense0 ?_
      intro k hk ih x y hx hy hxy
      have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
      have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
      have h_step : ∀ x', x' ∈ vRank H → ∀ y', y' ∈ vRank H →
          x' ∈ vRank (app dSeq k) → y' ∈ vRank (app dSeq k) → op x' y' ∈ R →
          ∃ z', z' ∈ vRank H ∧ z' ∈ vRank (app dSeq k) ∧ op x' z' ∈ R ∧ op z' y' ∈ R := by
        intro x' _ y' _ hx' hy' hxy'
        obtain ⟨z', hz', hxz', hzy'⟩ := ih x' y' hx' hy' hxy'
        exact ⟨z', hTH _ hVdkM _ hz', hz', hxz', hzy'⟩
      have h_next := (up_emb2_w129a
        (p := fun M R' Va' => ∀ x', x' ∈ M → ∀ y', y' ∈ M → x' ∈ Va' → y' ∈ Va' → op x' y' ∈ R' →
          ∃ z', z' ∈ M ∧ z' ∈ Va' ∧ op x' z' ∈ R' ∧ op z' y' ∈ R')
        dp_dense cH er₀ hRM hVdkM).mp h_step
      rw [hRfix, hV_shift k hk] at h_next
      have hdskH : app dSeq (succ k) ∈ H := oH.mem_trans hσH (hd_in_σ (succ k) (succ_mem_omega hk))
      have hVdskM : vRank (app dSeq (succ k)) ∈ vRank H := vRank_mem_vRank oH hdskH
      obtain ⟨z, _, hz, hxz, hzy⟩ := h_next x (hTH _ hVdskM _ hx) y (hTH _ hVdskM _ hy) hx hy hxy
      exact ⟨z, hz, hxz, hzy⟩
    intro n hn x y hx hy hxy
    obtain ⟨z, hz, hxz, hzy⟩ := hAll_n n hn x y hx hy hxy
    exact ⟨z, mem_vDn_to_vSigmaO_w129a oσ (hd_ord n hn) (hd_in_σ n hn) hz, hxz, hzy⟩
  exact lift_pair_vDn_to_vSigmaO_w129a oσ hd_ord hσ_cov hAll

/-! ## Section 3: Public Theorems 1–6 (`Wave 129 Front A`) -/

/-- **Theorem 1 (`Wave 129 Front A`)**:
For ANY `r₀`-fixed `R ∈ vRank H` (`app r₀ R = R`), if `R` is left-total on `vRank (app dSeq ∅)`,
then `R` is left-total on ALL of `vRank σ_O`. -/
theorem oneExtendible_intI3_r0_fixed_rel_left_total_on_vDeltaStar_is_left_total_on_vSigmaO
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
        (∀ x, x ∈ vRank (app dSeq ∅) → ∃ y, y ∈ vRank (app dSeq ∅) ∧ op x y ∈ R) →
        ∀ x, x ∈ vRank σ_O → ∃ y, y ∈ vRank σ_O ∧ op x y ∈ R := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w129a_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun R hRM hRfix htot0 =>
      rel_left_total_prop_w129a cH er₀ oσ hσH hd_ord hd_in_σ hV_shift hσ_cov hRM hRfix htot0⟩

/-- **Theorem 2 (`Wave 129 Front A`, `⊢ False`)**:
Refutes an `r₀`-fixed `R ∈ vRank H` that is left-total on `V_{δ*}` together with a dead end
in `V_{σ_O}`. -/
theorem no_1extendible_intI3_with_r0_fixed_rel_left_total_on_vDeltaStar_dead_end_in_vSigmaO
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
        (∀ x, x ∈ vRank (app dSeq ∅) → ∃ y, y ∈ vRank (app dSeq ∅) ∧ op x y ∈ R) →
        (∃ x, x ∈ vRank σ_O ∧ ∀ y, y ∈ vRank σ_O → op x y ∉ R) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_rel_left_total_on_vDeltaStar_is_left_total_on_vSigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun R hRM hRfix htot0 hdead => by
      obtain ⟨x, hxσ, hnone⟩ := hdead
      obtain ⟨y, hyσ, hxy⟩ := hthm R hRM hRfix htot0 x hxσ
      exact hnone y hyσ hxy⟩

/-- **Theorem 3 (`Wave 129 Front A`)**:
For ANY `r₀`-fixed `R ∈ vRank H` (`app r₀ R = R`), if `R` is right-total on `vRank (app dSeq ∅)`,
then `R` is right-total on ALL of `vRank σ_O`. -/
theorem oneExtendible_intI3_r0_fixed_rel_right_total_on_vDeltaStar_is_right_total_on_vSigmaO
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
        (∀ y, y ∈ vRank (app dSeq ∅) → ∃ x, x ∈ vRank (app dSeq ∅) ∧ op x y ∈ R) →
        ∀ y, y ∈ vRank σ_O → ∃ x, x ∈ vRank σ_O ∧ op x y ∈ R := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w129a_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun R hRM hRfix hrtot0 =>
      rel_right_total_prop_w129a cH er₀ oσ hσH hd_ord hd_in_σ hV_shift hσ_cov hRM hRfix hrtot0⟩

/-- **Theorem 4 (`Wave 129 Front A`)**:
For ANY `r₀`-fixed `R ∈ vRank H` (`app r₀ R = R`), if `R` is upward-directed on
`vRank (app dSeq ∅)`, then `R` is upward-directed on ALL of `vRank σ_O`. -/
theorem oneExtendible_intI3_r0_fixed_rel_directed_on_vDeltaStar_is_directed_on_vSigmaO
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
          ∃ z, z ∈ vRank (app dSeq ∅) ∧ op x z ∈ R ∧ op y z ∈ R) →
        ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
          ∃ z, z ∈ vRank σ_O ∧ op x z ∈ R ∧ op y z ∈ R := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w129a_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun R hRM hRfix hdir0 =>
      rel_directed_prop_w129a cH er₀ oσ hσH hd_ord hd_in_σ hV_shift hσ_cov hRM hRfix hdir0⟩

/-- **Theorem 5 (`Wave 129 Front A`, `⊢ False`)**:
Refutes an `r₀`-fixed `R ∈ vRank H` that is upward-directed on `V_{δ*}` together with an
unbounded pair in `V_{σ_O}`. -/
theorem no_1extendible_intI3_with_r0_fixed_rel_directed_on_vDeltaStar_unbounded_pair_in_vSigmaO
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
          ∃ z, z ∈ vRank (app dSeq ∅) ∧ op x z ∈ R ∧ op y z ∈ R) →
        (∃ x y, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧ ∀ z, z ∈ vRank σ_O → ¬ (op x z ∈ R ∧ op y z ∈ R)) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_rel_directed_on_vDeltaStar_is_directed_on_vSigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun R hRM hRfix hdir0 hunb => by
      obtain ⟨x, y, hxσ, hyσ, hnone⟩ := hunb
      obtain ⟨z, hzσ, hxz, hyz⟩ := hthm R hRM hRfix hdir0 x y hxσ hyσ
      exact hnone z hzσ ⟨hxz, hyz⟩⟩

/-- **Theorem 6 (`Wave 129 Front A`)**:
For ANY `r₀`-fixed `R ∈ vRank H` (`app r₀ R = R`), if `R` is order-dense on `vRank (app dSeq ∅)`,
then `R` is order-dense on ALL of `vRank σ_O`. -/
theorem oneExtendible_intI3_r0_fixed_rel_dense_on_vDeltaStar_is_dense_on_vSigmaO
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
        (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → op x y ∈ R →
          ∃ z, z ∈ vRank (app dSeq ∅) ∧ op x z ∈ R ∧ op z y ∈ R) →
        ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → op x y ∈ R →
          ∃ z, z ∈ vRank σ_O ∧ op x z ∈ R ∧ op z y ∈ R := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w129a_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun R hRM hRfix hdense0 =>
      rel_dense_prop_w129a cH er₀ oσ hσH hd_ord hd_in_σ hV_shift hσ_cov hRM hRfix hdense0⟩

end OneExtendibleTRSigmaOSkolemWitnessAndExistentialReflectionCliff

/-! ## Section 4: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_rel_left_total_on_vDeltaStar_is_left_total_on_vSigmaO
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
          (∀ x, x ∈ vRank (app dSeq ∅) → ∃ y, y ∈ vRank (app dSeq ∅) ∧ op x y ∈ R) →
          ∀ x, x ∈ vRank σ_O → ∃ y, y ∈ vRank σ_O ∧ op x y ∈ R :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_rel_left_total_on_vDeltaStar_is_left_total_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_rel_left_total_on_vDeltaStar_dead_end_in_vSigmaO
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
          (∀ x, x ∈ vRank (app dSeq ∅) → ∃ y, y ∈ vRank (app dSeq ∅) ∧ op x y ∈ R) →
          (∃ x, x ∈ vRank σ_O ∧ ∀ y, y ∈ vRank σ_O → op x y ∉ R) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_rel_left_total_on_vDeltaStar_dead_end_in_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_rel_right_total_on_vDeltaStar_is_right_total_on_vSigmaO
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
          (∀ y, y ∈ vRank (app dSeq ∅) → ∃ x, x ∈ vRank (app dSeq ∅) ∧ op x y ∈ R) →
          ∀ y, y ∈ vRank σ_O → ∃ x, x ∈ vRank σ_O ∧ op x y ∈ R :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_rel_right_total_on_vDeltaStar_is_right_total_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_rel_directed_on_vDeltaStar_is_directed_on_vSigmaO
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
            ∃ z, z ∈ vRank (app dSeq ∅) ∧ op x z ∈ R ∧ op y z ∈ R) →
          ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
            ∃ z, z ∈ vRank σ_O ∧ op x z ∈ R ∧ op y z ∈ R :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_rel_directed_on_vDeltaStar_is_directed_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_rel_directed_on_vDeltaStar_unbounded_pair_in_vSigmaO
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
            ∃ z, z ∈ vRank (app dSeq ∅) ∧ op x z ∈ R ∧ op y z ∈ R) →
          (∃ x y, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧ ∀ z, z ∈ vRank σ_O → ¬ (op x z ∈ R ∧ op y z ∈ R)) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_rel_directed_on_vDeltaStar_unbounded_pair_in_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_rel_dense_on_vDeltaStar_is_dense_on_vSigmaO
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
          (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → op x y ∈ R →
            ∃ z, z ∈ vRank (app dSeq ∅) ∧ op x z ∈ R ∧ op z y ∈ R) →
          ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → op x y ∈ R →
            ∃ z, z ∈ vRank σ_O ∧ op x z ∈ R ∧ op z y ∈ R :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_rel_dense_on_vDeltaStar_is_dense_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

end
end Bk
