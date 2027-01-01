import OneExtendibleTRVSigmaOCriticalPointDesertCliff

/-!
# Pure-`ZF` Wave 127 Front E: `r₀`-Fixed Substructure Closure, Disjointness, & Covering Propagation (`V_{δ*}` ⇒ `V_{σ_O}`) Cliff
(`Wave 127`, 96th `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

For ANY `r₀`-fixed `A, B, f ∈ vRank H` (`app r₀ A = A`, `app r₀ B = B`,
`app r₀ f = f`, `IsFun f (vRank σ_O) (vRank σ_O)`):

1. **`oneExtendible_intI3_r0_fixed_subsets_disjoint_on_vDeltaStar_are_disjoint_on_vSigmaO`**:
   If `∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → x ∉ B`, then
   `∀ x, x ∈ vRank σ_O → x ∈ A → x ∉ B`.
2. **`no_1extendible_intI3_with_r0_fixed_subsets_disjoint_on_vDeltaStar_meeting_in_vSigmaO`** (`⊢ False`):
   Refutes `∀ x ∈ vRank (app dSeq ∅), x ∈ A → x ∉ B` together with
   `∃ y ∈ vRank σ_O, y ∈ A ∧ y ∈ B`.
3. **`oneExtendible_intI3_r0_fixed_subsets_covering_vDeltaStar_cover_vSigmaO`**:
   If `∀ x, x ∈ vRank (app dSeq ∅) → (x ∈ A ∨ x ∈ B)`, then
   `∀ x, x ∈ vRank σ_O → (x ∈ A ∨ x ∈ B)`.
4. **`no_1extendible_intI3_with_r0_fixed_subsets_covering_vDeltaStar_missing_in_vSigmaO`** (`⊢ False`):
   Refutes `∀ x ∈ vRank (app dSeq ∅), (x ∈ A ∨ x ∈ B)` together with
   `∃ y ∈ vRank σ_O, y ∉ A ∧ y ∉ B`.
5. **`oneExtendible_intI3_r0_fixed_subset_f_closed_on_vDeltaStar_is_f_closed_on_vSigmaO`**:
   If `∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → app f x ∈ A`, then
   `∀ x, x ∈ vRank σ_O → x ∈ A → app f x ∈ A`.
6. **`no_1extendible_intI3_with_r0_fixed_subset_f_closed_on_vDeltaStar_escaping_in_vSigmaO`** (`⊢ False`):
   Refutes `∀ x ∈ vRank (app dSeq ∅), x ∈ A → app f x ∈ A` together with
   `∃ y ∈ vRank σ_O, y ∈ A ∧ app f y ∉ A`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOClosureAndFixedSubstructureRigidityCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Minimal Elementarity & `σ_O` / `dSeq` Helpers (`Wave 127 Front E`) -/

private theorem up_emb1_w127e {p : V → V → Prop}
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
  have hfun : (fun k => app r (v ((), x) k)) = v ((), app r x) := by funext _; rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem up_emb2_w127e {p : V → V → V → Prop}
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

private theorem up_emb3_w127e {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_w127e {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_w127e (p := fun _ f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_w127e (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_w127e {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_w127e (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

private theorem oneExtendible_w127e_setup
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
    have h := elem_app_eq_w127e cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
      rw [elem_preserves_vRank_w127e cH er₀ (hd_ord n hn) hdnH
        (by rw [← hds n hn]; exact hd_ord (succ n) (succ_mem_omega hn)), ← hds n hn]
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH,
    fun n hn => ⟨hd_ord n hn, hd_in_σ n hn⟩, hσ_cov, hrVdn⟩

/-! ## Section 2: Public Theorems 1–6 (`Wave 127 Front E`) -/

/-- **Theorem 1 (`Wave 127 Front E`)**:
If two `r₀`-fixed sets `A, B ∈ vRank H` (`app r₀ A = A`, `app r₀ B = B`) are disjoint
on `V_{δ*}` (`vRank (app dSeq ∅)`), then they are disjoint on ALL of `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_subsets_disjoint_on_vDeltaStar_are_disjoint_on_vSigmaO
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
      ∀ A B, A ∈ vRank H → B ∈ vRank H → app r₀ A = A → app r₀ B = B →
        (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → x ∉ B) →
        ∀ x, x ∈ vRank σ_O → x ∈ A → x ∉ B := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w127e_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq A B hAM hBM hAfix hBfix hdisj0
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hdisj_all : ∀ n, n ∈ omega V → ∀ x, x ∈ vRank (app dSeq n) → x ∈ A → x ∉ B :=
    omega_induction
      (fun n => ∀ x, x ∈ vRank (app dSeq n) → x ∈ A → x ∉ B)
      (by definable)
      hdisj0
      (fun n hn ih => by
        have hVnM : vRank (app dSeq n) ∈ vRank H :=
          vRank_mem_vRank oH (oH.mem_trans hσH (hd_info n hn).2)
        have h1 := (up_emb3_w127e (p := fun M Vn A' B' =>
            ∀ x, x ∈ M → x ∈ Vn → x ∈ A' → x ∉ B')
          (UP.all (UP.imp (UP.mem .last UT.last.old.old.old)
            (UP.imp (UP.mem .last UT.last.old.old) (UP.neg (UP.mem .last UT.last.old)))))
          cH er₀ hVnM hAM hBM).mp (fun x _ hxVn hxA hxB => ih x hxVn hxA hxB)
        rw [hrVdn n hn, hAfix, hBfix] at h1
        have hVsnM : vRank (app dSeq (succ n)) ∈ vRank H :=
          vRank_mem_vRank oH (oH.mem_trans hσH (hd_info (succ n) (succ_mem_omega hn)).2)
        exact fun x hxVsn hxA hxB => h1 x (hTH _ hVsnM _ hxVsn) hxVsn hxA hxB)
  intro x hxσ hxA hxB
  obtain ⟨α, hασ, hx_sub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  have hxn : x ∈ vRank (app dSeq n) :=
    (mem_vRank_iff (hd_info n hn).1).mpr ⟨α, hαn, hx_sub⟩
  exact hdisj_all n hn x hxn hxA hxB

/-- **Theorem 2 (`Wave 127 Front E`)**:
Refutes two `r₀`-fixed sets `A, B ∈ vRank H` disjoint on `V_{δ*}` meeting at any
`y ∈ V_{σ_O}` (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_subsets_disjoint_on_vDeltaStar_meeting_in_vSigmaO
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
      ∀ A B, A ∈ vRank H → B ∈ vRank H → app r₀ A = A → app r₀ B = B →
        (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → x ∉ B) →
        (∃ y, y ∈ vRank σ_O ∧ y ∈ A ∧ y ∈ B) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hdisj⟩ :=
    oneExtendible_intI3_r0_fixed_subsets_disjoint_on_vDeltaStar_are_disjoint_on_vSigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A B hAM hBM hAfix hBfix hdisj0 ⟨y, hyσ, hyA, hyB⟩ =>
      hdisj A B hAM hBM hAfix hBfix hdisj0 y hyσ hyA hyB⟩

/-- **Theorem 3 (`Wave 127 Front E`)**:
If two `r₀`-fixed sets `A, B ∈ vRank H` (`app r₀ A = A`, `app r₀ B = B`) cover
`V_{δ*}` (`vRank (app dSeq ∅)`), then they cover ALL of `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_subsets_covering_vDeltaStar_cover_vSigmaO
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
      ∀ A B, A ∈ vRank H → B ∈ vRank H → app r₀ A = A → app r₀ B = B →
        (∀ x, x ∈ vRank (app dSeq ∅) → (x ∈ A ∨ x ∈ B)) →
        ∀ x, x ∈ vRank σ_O → (x ∈ A ∨ x ∈ B) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w127e_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq A B hAM hBM hAfix hBfix hcov0
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hcov_all : ∀ n, n ∈ omega V → ∀ x, x ∈ vRank (app dSeq n) → (x ∈ A ∨ x ∈ B) :=
    omega_induction
      (fun n => ∀ x, x ∈ vRank (app dSeq n) → (x ∈ A ∨ x ∈ B))
      (by definable)
      hcov0
      (fun n hn ih => by
        have hVnM : vRank (app dSeq n) ∈ vRank H :=
          vRank_mem_vRank oH (oH.mem_trans hσH (hd_info n hn).2)
        have h1 := (up_emb3_w127e (p := fun M Vn A' B' =>
            ∀ x, x ∈ M → x ∈ Vn → (x ∈ A' ∨ x ∈ B'))
          (UP.all (UP.imp (UP.mem .last UT.last.old.old.old)
            (UP.or (UP.mem .last UT.last.old.old) (UP.mem .last UT.last.old))))
          cH er₀ hVnM hAM hBM).mp (fun x _ hxVn => ih x hxVn)
        rw [hrVdn n hn, hAfix, hBfix] at h1
        have hVsnM : vRank (app dSeq (succ n)) ∈ vRank H :=
          vRank_mem_vRank oH (oH.mem_trans hσH (hd_info (succ n) (succ_mem_omega hn)).2)
        exact fun x hxVsn => h1 x (hTH _ hVsnM _ hxVsn) hxVsn)
  intro x hxσ
  obtain ⟨α, hασ, hx_sub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  have hxn : x ∈ vRank (app dSeq n) :=
    (mem_vRank_iff (hd_info n hn).1).mpr ⟨α, hαn, hx_sub⟩
  exact hcov_all n hn x hxn

/-- **Theorem 4 (`Wave 127 Front E`)**:
Refutes two `r₀`-fixed sets `A, B ∈ vRank H` covering `V_{δ*}` while missing any
`y ∈ V_{σ_O}` (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_subsets_covering_vDeltaStar_missing_in_vSigmaO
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
      ∀ A B, A ∈ vRank H → B ∈ vRank H → app r₀ A = A → app r₀ B = B →
        (∀ x, x ∈ vRank (app dSeq ∅) → (x ∈ A ∨ x ∈ B)) →
        (∃ y, y ∈ vRank σ_O ∧ y ∉ A ∧ y ∉ B) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hcov⟩ :=
    oneExtendible_intI3_r0_fixed_subsets_covering_vDeltaStar_cover_vSigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A B hAM hBM hAfix hBfix hcov0 ⟨y, hyσ, hnyA, hnyB⟩ =>
      (hcov A B hAM hBM hAfix hBfix hcov0 y hyσ).elim hnyA hnyB⟩

/-- **Theorem 5 (`Wave 127 Front E`)**:
If an `r₀`-fixed set `A ∈ vRank H` (`app r₀ A = A`) is closed on `V_{δ*}` under an
`r₀`-fixed function `f ∈ vRank H` (`IsFun f (vRank σ_O) (vRank σ_O)`, `app r₀ f = f`),
then `A` is closed under `f` on ALL of `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_subset_f_closed_on_vDeltaStar_is_f_closed_on_vSigmaO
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
      ∀ A f, A ∈ vRank H → f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) →
        app r₀ A = A → app r₀ f = f →
        (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → app f x ∈ A) →
        ∀ x, x ∈ vRank σ_O → x ∈ A → app f x ∈ A := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w127e_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq A f hAM hfM hfunf hAfix hffix hcl0
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  have hcl_all : ∀ n, n ∈ omega V →
      ∀ x, x ∈ vRank H → x ∈ vRank (app dSeq n) → x ∈ A →
        ∀ y, y ∈ vRank H → op x y ∈ f → y ∈ A :=
    omega_induction
      (fun n => ∀ x, x ∈ vRank H → x ∈ vRank (app dSeq n) → x ∈ A →
        ∀ y, y ∈ vRank H → op x y ∈ f → y ∈ A)
      (by definable)
      (fun x _ hx0 hxA y _ hop => by
        rw [(hfunf.op_mem.mp hop).2]
        exact hcl0 x hx0 hxA)
      (fun n hn ih => by
        have hVnM : vRank (app dSeq n) ∈ vRank H :=
          vRank_mem_vRank oH (oH.mem_trans hσH (hd_info n hn).2)
        have h1 := (up_emb3_w127e (p := fun M Vn A' f' =>
            ∀ x, x ∈ M → x ∈ Vn → x ∈ A' → ∀ y, y ∈ M → op x y ∈ f' → y ∈ A')
          (UP.all (UP.imp (UP.mem .last UT.last.old.old.old)
            (UP.imp (UP.mem .last UT.last.old.old)
              (UP.all (UP.imp
                (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old)
                (UP.mem .last UT.last.old.old.old))))))
          cH er₀ hVnM hAM hfM).mp ih
        rw [hrVdn n hn, hAfix, hffix] at h1
        exact h1)
  intro x hxσ hxA
  obtain ⟨α, hασ, hx_sub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  have hxn : x ∈ vRank (app dSeq n) :=
    (mem_vRank_iff (hd_info n hn).1).mpr ⟨α, hαn, hx_sub⟩
  have hxM : x ∈ vRank H := hTH _ hVσM _ hxσ
  have hfxσ : app f x ∈ vRank σ_O := hfunf.2 x hxσ
  have hfxM : app f x ∈ vRank H := hTH _ hVσM _ hfxσ
  exact hcl_all n hn x hxM hxn hxA (app f x) hfxM (hfunf.op_mem.mpr ⟨hxσ, rfl⟩)

/-- **Theorem 6 (`Wave 127 Front E`)**:
Refutes an `r₀`-fixed set `A ∈ vRank H` closed on `V_{δ*}` under an `r₀`-fixed
`f : V_{σ_O} → V_{σ_O}` having any escaping witness `y ∈ V_{σ_O}` with
`y ∈ A ∧ app f y ∉ A` (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_subset_f_closed_on_vDeltaStar_escaping_in_vSigmaO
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
      ∀ A f, A ∈ vRank H → f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) →
        app r₀ A = A → app r₀ f = f →
        (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → app f x ∈ A) →
        (∃ y, y ∈ vRank σ_O ∧ y ∈ A ∧ app f y ∉ A) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hcl⟩ :=
    oneExtendible_intI3_r0_fixed_subset_f_closed_on_vDeltaStar_is_f_closed_on_vSigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A f hAM hfM hfunf hAfix hffix hcl0 ⟨y, hyσ, hyA, hfy_not⟩ =>
      hfy_not (hcl A f hAM hfM hfunf hAfix hffix hcl0 y hyσ hyA)⟩

end OneExtendibleTRSigmaOClosureAndFixedSubstructureRigidityCliff

/-! ## Section 3: `Bk.ModelsZFAxioms` Lifts (`6/6` Lifts, `12/12` Exported Theorems) -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subsets_disjoint_on_vDeltaStar_are_disjoint_on_vSigmaO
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
        ∀ A B, A ∈ vRank H → B ∈ vRank H → app r₀ A = A → app r₀ B = B →
          (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → x ∉ B) →
          ∀ x, x ∈ vRank σ_O → x ∈ A → x ∉ B :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subsets_disjoint_on_vDeltaStar_are_disjoint_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_subsets_disjoint_on_vDeltaStar_meeting_in_vSigmaO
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
        ∀ A B, A ∈ vRank H → B ∈ vRank H → app r₀ A = A → app r₀ B = B →
          (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → x ∉ B) →
          (∃ y, y ∈ vRank σ_O ∧ y ∈ A ∧ y ∈ B) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_subsets_disjoint_on_vDeltaStar_meeting_in_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subsets_covering_vDeltaStar_cover_vSigmaO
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
        ∀ A B, A ∈ vRank H → B ∈ vRank H → app r₀ A = A → app r₀ B = B →
          (∀ x, x ∈ vRank (app dSeq ∅) → (x ∈ A ∨ x ∈ B)) →
          ∀ x, x ∈ vRank σ_O → (x ∈ A ∨ x ∈ B) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subsets_covering_vDeltaStar_cover_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_subsets_covering_vDeltaStar_missing_in_vSigmaO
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
        ∀ A B, A ∈ vRank H → B ∈ vRank H → app r₀ A = A → app r₀ B = B →
          (∀ x, x ∈ vRank (app dSeq ∅) → (x ∈ A ∨ x ∈ B)) →
          (∃ y, y ∈ vRank σ_O ∧ y ∉ A ∧ y ∉ B) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_subsets_covering_vDeltaStar_missing_in_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subset_f_closed_on_vDeltaStar_is_f_closed_on_vSigmaO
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
        ∀ A f, A ∈ vRank H → f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) →
          app r₀ A = A → app r₀ f = f →
          (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → app f x ∈ A) →
          ∀ x, x ∈ vRank σ_O → x ∈ A → app f x ∈ A :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subset_f_closed_on_vDeltaStar_is_f_closed_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_subset_f_closed_on_vDeltaStar_escaping_in_vSigmaO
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
        ∀ A f, A ∈ vRank H → f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) →
          app r₀ A = A → app r₀ f = f →
          (∀ x, x ∈ vRank (app dSeq ∅) → x ∈ A → app f x ∈ A) →
          (∃ y, y ∈ vRank σ_O ∧ y ∈ A ∧ app f y ∉ A) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_subset_f_closed_on_vDeltaStar_escaping_in_vSigmaO
      oκ oH ep cp hq cqc hcκ

end
end Bk
