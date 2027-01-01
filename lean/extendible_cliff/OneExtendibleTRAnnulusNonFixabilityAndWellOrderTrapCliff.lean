import OneExtendibleTRLaverOrdinalIntervalCollapseAndShellRamseyCliff

/-!
# Pure-`ZF` Wave 121 Front B: Annulus/Tail Non-Fixability & `r₀`-Fixed Well-Order Minimum Trapping Cliff
(`Wave 121 Gen-231`, `Track LVIII` — 73rd `extendible_cliff/` Module)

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
1. **`oneExtendible_intI3_r0_fixed_nonempty_subset_of_vSigmaO_meets_vDeltaStar`**:
   For ANY `r₀`-fixed set `X ∈ vRank H` (`app r₀ X = X`, `∀ z, z ∈ X → z ∈ vRank σ_O`),
   if `∀ x, x ∈ X → x ∉ vRank (app dSeq ∅)`, then `∀ x, x ∉ X`.
2. **`no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_vSigmaO_annulus`** (`⊢ False`):
   Refutes ANY nonempty `r₀`-fixed subset `X ⊆ V_{σ_O} \ V_{δ*}`.
3. **`oneExtendible_intI3_r0_fixed_nonempty_subset_of_sigmaO_meets_deltaStar`**:
   For ANY `r₀`-fixed set `A ∈ vRank H` (`app r₀ A = A`, `∀ α, α ∈ A → α ∈ σ_O`),
   if `∀ α, α ∈ A → α ∉ app dSeq ∅`, then `∀ α, α ∉ A`.
4. **`no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_sigmaO_tail`** (`⊢ False`):
   Refutes ANY nonempty `r₀`-fixed subset `A ⊆ [δ*, σ_O)`.
5. **`oneExtendible_intI3_r0_fixed_unique_min_in_vSigmaO_trapped_in_vDeltaStar`**:
   For ANY `r₀`-fixed set `X ∈ vRank H` (`X ⊆ vRank σ_O`, `app r₀ X = X`) and ANY
   `r₀`-fixed binary relation `R ∈ vRank H` (`app r₀ R = R`), if `m ∈ X` is the unique
   `R`-minimal element of `X`, then `app r₀ m = m ∧ m ∈ vRank (app dSeq ∅)`.
6. **`no_1extendible_intI3_with_r0_fixed_unique_min_in_vSigmaO_annulus`** (`⊢ False`):
   Refutes ANY `r₀`-fixed set `X ⊆ vRank σ_O` and `r₀`-fixed relation `R ∈ vRank H`
   whose unique `R`-minimal element `m ∈ X` lies outside `vRank (app dSeq ∅)`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRAnnulusNonFixabilityAndWellOrderTrapCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementarity Helpers & `dSeq` / `σ_O` Setup (`Wave 121 Gen-231`) -/

private theorem up_emb2_231 {p : V → V → V → Prop}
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

private theorem up_emb3_231 {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_231 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_231 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_231 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_231 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_231 (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

/-- Master Wave 121 setup providing `δstar := ρ ∅`, `σ_O = ⋃ Im(dSeq)`,
`r₀`-elementarity on `vRank H`, `dSeq` step/rank-shift identities, and coverage of `σ_O`. -/
private theorem oneExtendible_w121_setup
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
    have h := elem_app_eq_231 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
      rw [elem_preserves_vRank_231 cH er₀ (hd_ord n hn) hdnH hord_succ, ← hds n hn]
  have hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_ord, hd_in_σ,
    hds, hV_shift, hσ_cov⟩

/-! ## Section 2: Public Theorems 1–6 (`Wave 121 Gen-231`) -/

/-- **Theorem 1 (`Wave 121 Gen-231`)**:
For ANY `r₀`-fixed set `X ∈ vRank H` (`app r₀ X = X`, `∀ z, z ∈ X → z ∈ vRank σ_O`),
if `∀ x, x ∈ X → x ∉ vRank (app dSeq ∅)`, then `∀ x, x ∉ X`. -/
theorem oneExtendible_intI3_r0_fixed_nonempty_subset_of_vSigmaO_meets_vDeltaStar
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
      ∀ X, X ∈ vRank H → app r₀ X = X → (∀ z, z ∈ X → z ∈ vRank σ_O) →
        (∀ x, x ∈ X → x ∉ vRank (app dSeq ∅)) →
        ∀ x, x ∉ X := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_ord, hd_in_σ,
    _, hV_shift, hσ_cov⟩ := oneExtendible_w121_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun X hXM hXfix hXsub hdisj => ?_⟩
  have hAll : ∀ n, n ∈ omega V →
      ∀ x, x ∈ X → x ∉ vRank (app (iterOrdSeq (app p t₀) δstar) n) := by
    refine omega_induction
      (fun n => ∀ x, x ∈ X → x ∉ vRank (app (iterOrdSeq (app p t₀) δstar) n))
      (by definable) hdisj ?_
    intro k hk ih
    have hdkH : app (iterOrdSeq (app p t₀) δstar) k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hVdkM : vRank (app (iterOrdSeq (app p t₀) δstar) k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have dp : UP IsVModel (Ctx.nil V).more.more
        (fun M i => ∀ x, x ∈ M → x ∈ i.1.2 → x ∉ i.2) :=
      UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.neg (UP.mem .last UT.last.old)))
    have heq := up_emb2_231
      (p := fun M X' Va => ∀ x, x ∈ M → x ∈ X' → x ∉ Va)
      dp cH er₀ hXM hVdkM
    rw [hXfix, hV_shift k hk] at heq
    have hstep := heq.mp (fun x _ hxX => ih x hxX)
    exact fun x hxX => hstep x (hTH _ hXM _ hxX) hxX
  intro x hxX
  have hxσ : x ∈ vRank (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))) :=
    hXsub x hxX
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  exact hAll n hn x hxX ((mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hsub⟩)

/-- **Theorem 2 (`Wave 121 Gen-231`, `⊢ False`)**:
Refutes ANY nonempty `r₀`-fixed subset `X ⊆ V_{σ_O} \ V_{δ*}`. -/
theorem no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_vSigmaO_annulus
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
      ∀ X, X ∈ vRank H → app r₀ X = X →
        (∃ x, x ∈ X) →
        (∀ z, z ∈ X → z ∈ vRank σ_O ∧ z ∉ vRank (app dSeq ∅)) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_nonempty_subset_of_vSigmaO_meets_vDeltaStar
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X hXM hXfix ⟨x, hxX⟩ hsub =>
      hthm X hXM hXfix (fun z hz => (hsub z hz).1) (fun z hz => (hsub z hz).2) x hxX⟩

/-- **Theorem 3 (`Wave 121 Gen-231`)**:
For ANY `r₀`-fixed set `A ∈ vRank H` (`app r₀ A = A`, `∀ α, α ∈ A → α ∈ σ_O`),
if `∀ α, α ∈ A → α ∉ app dSeq ∅`, then `∀ α, α ∉ A`. -/
theorem oneExtendible_intI3_r0_fixed_nonempty_subset_of_sigmaO_meets_deltaStar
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
      ∀ A, A ∈ vRank H → app r₀ A = A → (∀ α, α ∈ A → α ∈ σ_O) →
        (∀ α, α ∈ A → α ∉ app dSeq ∅) →
        ∀ α, α ∉ A := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσH, _, hd_in_σ,
    hds, _, hσ_cov⟩ := oneExtendible_w121_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun A hAM hAfix hAsub hdisj => ?_⟩
  have hAll : ∀ n, n ∈ omega V →
      ∀ α, α ∈ A → α ∉ app (iterOrdSeq (app p t₀) δstar) n := by
    refine omega_induction
      (fun n => ∀ α, α ∈ A → α ∉ app (iterOrdSeq (app p t₀) δstar) n)
      (by definable) hdisj ?_
    intro k hk ih
    have hdkM : app (iterOrdSeq (app p t₀) δstar) k ∈ vRank H :=
      ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ k hk))
    have dp : UP IsVModel (Ctx.nil V).more.more
        (fun M i => ∀ α, α ∈ M → α ∈ i.1.2 → α ∉ i.2) :=
      UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.neg (UP.mem .last UT.last.old)))
    have heq := up_emb2_231
      (p := fun M A' a => ∀ α, α ∈ M → α ∈ A' → α ∉ a)
      dp cH er₀ hAM hdkM
    rw [hAfix, ← hds k hk] at heq
    have hstep := heq.mp (fun α _ hαA => ih α hαA)
    exact fun α hαA => hstep α (hTH _ hAM _ hαA) hαA
  intro α hαA
  obtain ⟨n, hn, hαn⟩ := hσ_cov α (hAsub α hαA)
  exact hAll n hn α hαA hαn

/-- **Theorem 4 (`Wave 121 Gen-231`, `⊢ False`)**:
Refutes ANY nonempty `r₀`-fixed subset `A ⊆ [δ*, σ_O)`. -/
theorem no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_sigmaO_tail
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
        (∃ α, α ∈ A) →
        (∀ γ, γ ∈ A → γ ∈ σ_O ∧ γ ∉ app dSeq ∅) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_nonempty_subset_of_sigmaO_meets_deltaStar
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A hAM hAfix ⟨α, hαA⟩ hsub =>
      hthm A hAM hAfix (fun γ hγ => (hsub γ hγ).1) (fun γ hγ => (hsub γ hγ).2) α hαA⟩

/-- **Theorem 5 (`Wave 121 Gen-231`)**:
For ANY `r₀`-fixed set `X ∈ vRank H` (`app r₀ X = X`, `X ⊆ vRank σ_O`) and ANY
`r₀`-fixed binary relation `R ∈ vRank H` (`app r₀ R = R`), if `m ∈ X` is the unique
`R`-minimal element of `X`, then `app r₀ m = m ∧ m ∈ vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_unique_min_in_vSigmaO_trapped_in_vDeltaStar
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
      ∀ X R m, X ∈ vRank H → app r₀ X = X → (∀ z, z ∈ X → z ∈ vRank σ_O) →
        R ∈ vRank H → app r₀ R = R →
        m ∈ X →
        (∀ y, y ∈ X → op y m ∉ R) →
        (∀ m', m' ∈ X → (∀ y, y ∈ X → op y m' ∉ R) → m' = m) →
        app r₀ m = m ∧ m ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hd_ord, hd_in_σ,
    _, hV_shift, hσ_cov⟩ := oneExtendible_w121_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X R m hXM hXfix hXsub hRM hRfix hmX hmin huniq => ?_⟩
  have hmM : m ∈ vRank H := hTH _ hXM _ hmX
  have dp_min : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => i.2 ∈ i.1.1.2 ∧ ∀ y, y ∈ M → y ∈ i.1.1.2 → op y i.2 ∉ i.1.2) :=
    UP.and (UP.mem .last UT.last.old.old)
      (UP.all (UP.imp (UP.mem .last UT.last.old.old.old)
        (UP.neg (UP.opMem (fun _ h => h.trans) .last UT.last.old UT.last.old.old))))
  have hmin_r : app (app p t₀) m ∈ X ∧ ∀ y, y ∈ vRank H → y ∈ X → op y (app (app p t₀) m) ∉ R := by
    have heq := up_emb3_231
      (p := fun M X' R' m' => m' ∈ X' ∧ ∀ y, y ∈ M → y ∈ X' → op y m' ∉ R')
      dp_min cH er₀ hXM hRM hmM
    rw [hXfix, hRfix] at heq
    exact heq.mp ⟨hmX, fun y _ hyX => hmin y hyX⟩
  have hmfix : app (app p t₀) m = m :=
    huniq (app (app p t₀) m) hmin_r.1 (fun y hyX => hmin_r.2 y (hTH _ hXM _ hyX) hyX)
  refine ⟨hmfix, Classical.byContradiction fun hm_not => ?_⟩
  have hAll : ∀ n, n ∈ omega V → m ∉ vRank (app (iterOrdSeq (app p t₀) δstar) n) := by
    refine omega_induction
      (fun n => m ∉ vRank (app (iterOrdSeq (app p t₀) δstar) n))
      (by definable) hm_not ?_
    intro k hk ih
    have hdkH : app (iterOrdSeq (app p t₀) δstar) k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hVdkM : vRank (app (iterOrdSeq (app p t₀) δstar) k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have heq := up_emb2_231
      (p := fun _ m' Va => m' ∉ Va)
      (UP.neg (UP.mem UT.last.old .last)) cH er₀ hmM hVdkM
    rw [hmfix, hV_shift k hk] at heq
    exact heq.mp ih
  have hmσ : m ∈ vRank (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))) :=
    hXsub m hmX
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp hmσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  exact hAll n hn ((mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hsub⟩)

/-- **Theorem 6 (`Wave 121 Gen-231`, `⊢ False`)**:
Refutes ANY `r₀`-fixed set `X ⊆ vRank σ_O` and `r₀`-fixed binary relation `R ∈ vRank H`
whose unique `R`-minimal element `m ∈ X` lies outside `vRank (app dSeq ∅)`. -/
theorem no_1extendible_intI3_with_r0_fixed_unique_min_in_vSigmaO_annulus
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
      ∀ X R m, X ∈ vRank H → app r₀ X = X → (∀ z, z ∈ X → z ∈ vRank σ_O) →
        R ∈ vRank H → app r₀ R = R →
        m ∈ X →
        (∀ y, y ∈ X → op y m ∉ R) →
        (∀ m', m' ∈ X → (∀ y, y ∈ X → op y m' ∉ R) → m' = m) →
        m ∉ vRank (app dSeq ∅) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_unique_min_in_vSigmaO_trapped_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X R m hXM hXfix hXsub hRM hRfix hmX hmin huniq hm_not =>
      hm_not (hthm X R m hXM hXfix hXsub hRM hRfix hmX hmin huniq).2⟩

end OneExtendibleTRAnnulusNonFixabilityAndWellOrderTrapCliff

/-! ## Section 3: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_nonempty_subset_of_vSigmaO_meets_vDeltaStar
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
        ∀ X, X ∈ vRank H → app r₀ X = X → (∀ z, z ∈ X → z ∈ vRank σ_O) →
          (∀ x, x ∈ X → x ∉ vRank (app dSeq ∅)) →
          ∀ x, x ∉ X :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_nonempty_subset_of_vSigmaO_meets_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_vSigmaO_annulus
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
        ∀ X, X ∈ vRank H → app r₀ X = X →
          (∃ x, x ∈ X) →
          (∀ z, z ∈ X → z ∈ vRank σ_O ∧ z ∉ vRank (app dSeq ∅)) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_vSigmaO_annulus
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_nonempty_subset_of_sigmaO_meets_deltaStar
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
        ∀ A, A ∈ vRank H → app r₀ A = A → (∀ α, α ∈ A → α ∈ σ_O) →
          (∀ α, α ∈ A → α ∉ app dSeq ∅) →
          ∀ α, α ∉ A :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_nonempty_subset_of_sigmaO_meets_deltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_sigmaO_tail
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
          (∃ α, α ∈ A) →
          (∀ γ, γ ∈ A → γ ∈ σ_O ∧ γ ∉ app dSeq ∅) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_sigmaO_tail
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_unique_min_in_vSigmaO_trapped_in_vDeltaStar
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
        ∀ X R m, X ∈ vRank H → app r₀ X = X → (∀ z, z ∈ X → z ∈ vRank σ_O) →
          R ∈ vRank H → app r₀ R = R →
          m ∈ X →
          (∀ y, y ∈ X → op y m ∉ R) →
          (∀ m', m' ∈ X → (∀ y, y ∈ X → op y m' ∉ R) → m' = m) →
          app r₀ m = m ∧ m ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_unique_min_in_vSigmaO_trapped_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_unique_min_in_vSigmaO_annulus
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
        ∀ X R m, X ∈ vRank H → app r₀ X = X → (∀ z, z ∈ X → z ∈ vRank σ_O) →
          R ∈ vRank H → app r₀ R = R →
          m ∈ X →
          (∀ y, y ∈ X → op y m ∉ R) →
          (∀ m', m' ∈ X → (∀ y, y ∈ X → op y m' ∉ R) → m' = m) →
          m ∉ vRank (app dSeq ∅) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_unique_min_in_vSigmaO_annulus
      oκ oH ep cp hq cqc hcκ

end
end Bk
