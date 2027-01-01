import OneExtendibleTRClubFilterAndFodorRegressiveCliff

/-!
# Pure-`ZF` Wave 122 Front C: `σ_O` Supremum Dichotomy & `dSeq`-Filter Cofinal Intersection Cliff
(`Wave 122 Gen-232`, `Track LX` — 77th `extendible_cliff/` Module)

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
1. **`oneExtendible_intI3_r0_fixed_bounded_subset_of_sigmaO_sup_below_deltaStar`**:
   For ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O` (`app r₀ A = A`, `∀ α ∈ A, α ∈ σ_O`)
   bounded below `σ_O` (`∃ n ∈ omega V, ∀ α ∈ A, α ∈ app dSeq n`),
   `app r₀ (un A) = un A ∧ un A ∈ app dSeq ∅`.
2. **`no_1extendible_intI3_with_r0_fixed_bounded_subset_of_sigmaO_sup_in_annulus`** (`⊢ False`):
   Refutes ANY `r₀`-fixed bounded subset `A ⊆ σ_O` whose supremum `un A` satisfies
   `app dSeq ∅ = un A ∨ app dSeq ∅ ∈ un A`.
3. **`oneExtendible_intI3_r0_fixed_subset_of_sigmaO_sup_dichotomy`**:
   For ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O` (`app r₀ A = A`, `∀ α ∈ A, α ∈ σ_O`),
   `un A ∈ app dSeq ∅ ∨ un A = σ_O`.
4. **`no_1extendible_intI3_with_r0_fixed_subset_of_sigmaO_sup_in_deltaStar_sigmaO`** (`⊢ False`):
   Refutes ANY `r₀`-fixed subset `A ⊆ σ_O` with
   `(app dSeq ∅ = un A ∨ app dSeq ∅ ∈ un A) ∧ un A ∈ σ_O`.
5. **`oneExtendible_intI3_r0_fixed_dSeq_sets_intersection_has_sup_sigmaO`**:
   For ANY two `r₀`-fixed sets `A, B ∈ vRank H` of `σ_O` that both meet `Im(dSeq)`,
   `∀ n ∈ omega V, ∃ γ, γ ∈ A ∧ γ ∈ B ∧ app dSeq n ∈ γ`.
6. **`no_1extendible_intI3_with_r0_fixed_dSeq_sets_having_bounded_intersection`** (`⊢ False`):
   Refutes ANY two `r₀`-fixed sets `A, B ∈ vRank H` both meeting `Im(dSeq)` whose
   intersection is bounded below `σ_O`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOSupDichotomyAndFilterCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Minimal `r₀`-Elementarity, Union Equivariance & `dSeq` Setup (`Wave 122 Gen-232`) -/

private theorem up_emb2_232 {p : V → V → V → Prop}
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

private theorem up_emb3_232 {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_232 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_232 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_232 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_mem_iff_232 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    x ∈ y ↔ app r x ∈ app r y :=
  up_emb2_232 (p := fun _ a b => a ∈ b) (UP.mem UT.last.old .last) cH er hx hy

private theorem elem_un_eq_232 {H r A u : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hA : A ∈ vRank H) (hu : u ∈ vRank H) (heq : u = un A) :
    app r u = un (app r A) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hfwd : ∀ x, x ∈ vRank H → (x ∈ u → ∃ y, y ∈ vRank H ∧ y ∈ A ∧ x ∈ y) :=
    fun x _ hx => by
      rw [heq] at hx
      obtain ⟨y, hyA, hxy⟩ := mem_un.mp hx
      exact ⟨y, hTH _ hA _ hyA, hyA, hxy⟩
  have hbwd : ∀ x, x ∈ vRank H → (∃ y, y ∈ vRank H ∧ y ∈ A ∧ x ∈ y) → x ∈ u :=
    fun x _ ⟨y, _, hyA, hxy⟩ => by
      rw [heq]; exact mem_un.mpr ⟨y, hyA, hxy⟩
  have hfwd' : ∀ x, x ∈ vRank H → (x ∈ app r u → ∃ y, y ∈ vRank H ∧ y ∈ app r A ∧ x ∈ y) :=
    (up_emb2_232
      (p := fun M a b => ∀ x, x ∈ M → x ∈ b → ∃ y, y ∈ M ∧ y ∈ a ∧ x ∈ y)
      (UP.all (UP.imp (UP.mem .last UT.last.old)
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old) (UP.mem UT.last.old .last)))))
      cH er hA hu).mp hfwd
  have hbwd' : ∀ x, x ∈ vRank H → ((∃ y, y ∈ vRank H ∧ y ∈ app r A ∧ x ∈ y) → x ∈ app r u) :=
    (up_emb2_232
      (p := fun M a b => ∀ x, x ∈ M → (∃ y, y ∈ M ∧ y ∈ a ∧ x ∈ y) → x ∈ b)
      (UP.all (UP.imp
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old) (UP.mem UT.last.old .last)))
        (UP.mem .last UT.last.old)))
      cH er hA hu).mp hbwd
  refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have hxM : x ∈ vRank H := hTH _ (er.1.app hu) _ hx
    obtain ⟨y, _, hyA, hxy⟩ := hfwd' x hxM hx
    exact mem_un.mpr ⟨y, hyA, hxy⟩
  · obtain ⟨y, hyA, hxy⟩ := mem_un.mp hx
    have hyM : y ∈ vRank H := hTH _ (er.1.app hA) _ hyA
    have hxM : x ∈ vRank H := hTH _ hyM _ hxy
    exact hbwd' x hxM ⟨y, hyM, hyA, hxy⟩

private theorem ord_un_of_sub_ord_232 {A β : V} (oβ : Ord β)
    (hsub : ∀ α, α ∈ A → α ∈ β) :
    Ord (un A) ∧ un A ⊆ β := by
  refine ⟨⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨α, hαA, hxα⟩ := mem_un.mp hx
    exact mem_un.mpr ⟨α, hαA, (oβ.mem (hsub α hαA)).1 x hxα y hy⟩
  · obtain ⟨α, hαA, hxα⟩ := mem_un.mp hx
    exact (oβ.mem (hsub α hαA)).2 x hxα a ha b hb
  · obtain ⟨α, hαA, hxα⟩ := mem_un.mp hx
    exact oβ.1 α (hsub α hαA) x hxα

private theorem r0_fixed_ord_descends_232 {H r σ dSeq α : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσM : σ ∈ vRank H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hαM : α ∈ vRank H) (hαfix : app r α = α) :
    ∀ n, n ∈ omega V → α ∈ app dSeq n → α ∈ app dSeq ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine omega_induction (fun n => α ∈ app dSeq n → α ∈ app dSeq ∅) (by definable) id ?_
  intro k hk ih hmem
  rw [hds k hk, ← hαfix] at hmem
  have hdkM : app dSeq k ∈ vRank H := hTH _ hσM _ (hd_in_σ k hk)
  exact ih ((elem_mem_iff_232 cH er hαM hdkM).mpr hmem)

/-- Master Wave 122 Front C setup. -/
private theorem oneExtendible_w122c_setup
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
      Ord σ_O ∧
      σ_O ∈ vRank H ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ σ_O) ∧
      (∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n)) ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n)) ∧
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
    have h := elem_app_eq_232 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O := fun n hn => by
    rw [hd_eq_ρ n hn]; exact (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have hd_mono : ∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n) := fun n hn => by
    rw [hd_eq_ρ n hn, hd_eq_ρ (succ n) (succ_mem_omega hn)]
    exact hasc n hn
  have hcov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hd_in_σ, hds, hd_mono, hcov⟩

/-! ## Section 2: Public Theorems 1–6 (`Wave 122 Gen-232`) -/

/-- **Theorem 1 (`Wave 122 Gen-232`)**:
For ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O` (`app r₀ A = A`, `∀ α ∈ A, α ∈ σ_O`) that is
bounded below `σ_O` (`∃ n ∈ omega V, ∀ α ∈ A, α ∈ app dSeq n`), `un A` is `r₀`-fixed and lies
strictly below `δ* = app dSeq ∅`: `app r₀ (un A) = un A ∧ un A ∈ app dSeq ∅`. -/
theorem oneExtendible_intI3_r0_fixed_bounded_subset_of_sigmaO_sup_below_deltaStar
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
        (∀ α, α ∈ A → α ∈ σ_O) →
        (∃ n, n ∈ omega V ∧ ∀ α, α ∈ A → α ∈ app dSeq n) →
        app r₀ (un A) = un A ∧ un A ∈ app dSeq ∅ := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hd_in_σ, hds, hd_mono, _⟩ :=
    oneExtendible_w122c_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun A hAM hAfix _ ⟨n, hn, hbdd⟩ => ?_⟩
  have hdn_σ := hd_in_σ n hn
  have odn : Ord (app (iterOrdSeq (app p t₀) δstar) n) := oσ.mem hdn_σ
  obtain ⟨oU, hU_sub⟩ := ord_un_of_sub_ord_232 odn hbdd
  have hdsn_σ := hd_in_σ (succ n) (succ_mem_omega hn)
  have odsn : Ord (app (iterOrdSeq (app p t₀) δstar) (succ n)) := oσ.mem hdsn_σ
  have hU_in_dsn : un A ∈ app (iterOrdSeq (app p t₀) δstar) (succ n) := by
    rcases oU.trichotomy odn with hlt | heq | hgt
    · exact odsn.1 _ (hd_mono n hn) _ hlt
    · rw [heq]; exact hd_mono n hn
    · exact (mem_not_self _ (hU_sub _ hgt)).elim
  have hU_σ : un A ∈ _ := oσ.1 _ hdsn_σ _ hU_in_dsn
  have hUM : un A ∈ vRank H := hTH _ hσM _ hU_σ
  have hU_fix : app (app p t₀) (un A) = un A := by
    have h := elem_un_eq_232 cH er₀ hAM hUM rfl
    rwa [hAfix] at h
  exact ⟨hU_fix, r0_fixed_ord_descends_232 cH er₀ hσM hd_in_σ hds hUM hU_fix
    (succ n) (succ_mem_omega hn) hU_in_dsn⟩

/-- **Theorem 2 (`Wave 122 Gen-232`, `⊢ False`)**:
Refutes ANY `r₀`-fixed bounded subset `A ∈ vRank H` of `σ_O` whose supremum `un A` satisfies
`app dSeq ∅ = un A ∨ app dSeq ∅ ∈ un A`. -/
theorem no_1extendible_intI3_with_r0_fixed_bounded_subset_of_sigmaO_sup_in_annulus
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
        (∀ α, α ∈ A → α ∈ σ_O) →
        (∃ n, n ∈ omega V ∧ ∀ α, α ∈ A → α ∈ app dSeq n) →
        (app dSeq ∅ = un A ∨ app dSeq ∅ ∈ un A) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hd_in_σ, hds, hd_mono, _⟩ :=
    oneExtendible_w122c_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun A hAM hAfix _ ⟨n, hn, hbdd⟩ hge => ?_⟩
  have hdn_σ := hd_in_σ n hn
  have odn : Ord (app (iterOrdSeq (app p t₀) δstar) n) := oσ.mem hdn_σ
  obtain ⟨oU, hU_sub⟩ := ord_un_of_sub_ord_232 odn hbdd
  have hdsn_σ := hd_in_σ (succ n) (succ_mem_omega hn)
  have odsn : Ord (app (iterOrdSeq (app p t₀) δstar) (succ n)) := oσ.mem hdsn_σ
  have hU_in_dsn : un A ∈ app (iterOrdSeq (app p t₀) δstar) (succ n) := by
    rcases oU.trichotomy odn with hlt | heq | hgt
    · exact odsn.1 _ (hd_mono n hn) _ hlt
    · rw [heq]; exact hd_mono n hn
    · exact (mem_not_self _ (hU_sub _ hgt)).elim
  have hU_σ : un A ∈ _ := oσ.1 _ hdsn_σ _ hU_in_dsn
  have hUM : un A ∈ vRank H := hTH _ hσM _ hU_σ
  have hU_fix : app (app p t₀) (un A) = un A := by
    have h := elem_un_eq_232 cH er₀ hAM hUM rfl
    rwa [hAfix] at h
  have hlt : un A ∈ app (iterOrdSeq (app p t₀) δstar) ∅ :=
    r0_fixed_ord_descends_232 cH er₀ hσM hd_in_σ hds hUM hU_fix
      (succ n) (succ_mem_omega hn) hU_in_dsn
  rcases hge with heq | hgt
  · rw [← heq] at hlt; exact mem_not_self _ hlt
  · exact mem_not_self _ ((oσ.mem (hd_in_σ ∅ empty_mem_omega)).mem_trans hlt hgt)

/-- **Theorem 3 (`Wave 122 Gen-232`)**:
Sharp pure-`ZF` supremum dichotomy (in `dSeq` form; distinct from the earlier Wave 97 `ρ ∅`
statement `oneExtendible_intI3_r0_fixed_subset_of_sigmaO_sup_dichotomy`):
for ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O` (`app r₀ A = A`, `∀ α ∈ A, α ∈ σ_O`),
`un A ∈ app dSeq ∅ ∨ un A = σ_O`.
In particular, `un A` can never lie in `[δ*, σ_O)`. -/
theorem oneExtendible_intI3_r0_fixed_subset_of_sigmaO_sup_dichotomy_dSeq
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
        (∀ α, α ∈ A → α ∈ σ_O) →
        un A ∈ app dSeq ∅ ∨ un A = σ_O := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hd_in_σ, hds, hd_mono, hcov⟩ :=
    oneExtendible_w122c_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun A hAM hAfix hAsub => ?_⟩
  obtain ⟨oU, hU_sub⟩ := ord_un_of_sub_ord_232 oσ hAsub
  rcases oU.trichotomy oσ with hlt | heq | hgt
  · left
    obtain ⟨n, hn, hU_dn⟩ := hcov (un A) hlt
    have hUM : un A ∈ vRank H := hTH _ hσM _ hlt
    have hU_fix : app (app p t₀) (un A) = un A := by
      have h := elem_un_eq_232 cH er₀ hAM hUM rfl
      rwa [hAfix] at h
    exact r0_fixed_ord_descends_232 cH er₀ hσM hd_in_σ hds hUM hU_fix n hn hU_dn
  · exact Or.inr heq
  · exact (mem_not_self _ (hU_sub _ hgt)).elim

/-- **Theorem 4 (`Wave 122 Gen-232`, `⊢ False`)**:
Refutes ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O` with
`(app dSeq ∅ = un A ∨ app dSeq ∅ ∈ un A) ∧ un A ∈ σ_O`. -/
theorem no_1extendible_intI3_with_r0_fixed_subset_of_sigmaO_sup_in_deltaStar_sigmaO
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
        (∀ α, α ∈ A → α ∈ σ_O) →
        (app dSeq ∅ = un A ∨ app dSeq ∅ ∈ un A) ∧ un A ∈ σ_O → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hd_in_σ, hds, _, hcov⟩ :=
    oneExtendible_w122c_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun A hAM hAfix _ ⟨hge, hltσ⟩ => ?_⟩
  obtain ⟨n, hn, hU_dn⟩ := hcov (un A) hltσ
  have hUM : un A ∈ vRank H := hTH _ hσM _ hltσ
  have hU_fix : app (app p t₀) (un A) = un A := by
    have h := elem_un_eq_232 cH er₀ hAM hUM rfl
    rwa [hAfix] at h
  have hlt : un A ∈ app (iterOrdSeq (app p t₀) δstar) ∅ :=
    r0_fixed_ord_descends_232 cH er₀ hσM hd_in_σ hds hUM hU_fix n hn hU_dn
  rcases hge with heq | hgt
  · rw [← heq] at hlt; exact mem_not_self _ hlt
  · exact mem_not_self _ ((oσ.mem (hd_in_σ ∅ empty_mem_omega)).mem_trans hlt hgt)

/-- **Theorem 5 (`Wave 122 Gen-232`)**:
For ANY two `r₀`-fixed subsets `A, B ∈ vRank H` of `σ_O` that both meet `Im(dSeq)`,
their intersection `A ∩ B` is strictly cofinal in `σ_O`:
`∀ n ∈ omega V, ∃ γ, γ ∈ A ∧ γ ∈ B ∧ app dSeq n ∈ γ`. -/
theorem oneExtendible_intI3_r0_fixed_dSeq_sets_intersection_has_sup_sigmaO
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
      ∀ A B, A ∈ vRank H → app r₀ A = A → (∀ α, α ∈ A → α ∈ σ_O) →
        B ∈ vRank H → app r₀ B = B → (∀ β, β ∈ B → β ∈ σ_O) →
        (∃ m, m ∈ omega V ∧ app dSeq m ∈ A) →
        (∃ n, n ∈ omega V ∧ app dSeq n ∈ B) →
        ∀ n, n ∈ omega V → ∃ γ, γ ∈ A ∧ γ ∈ B ∧ app dSeq n ∈ γ := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσM, hd_in_σ, hds, hd_mono, _⟩ :=
    oneExtendible_w122c_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hfilt : ∀ C, C ∈ vRank H → app (app p t₀) C = C →
      (∃ m, m ∈ omega V ∧ app (iterOrdSeq (app p t₀) δstar) m ∈ C) →
      ∀ k, k ∈ omega V → app (iterOrdSeq (app p t₀) δstar) k ∈ C := by
    intro C hCM hCfix ⟨m, hm, hmC⟩
    have hiff : ∀ k, k ∈ omega V →
        (app (iterOrdSeq (app p t₀) δstar) k ∈ C ↔
         app (iterOrdSeq (app p t₀) δstar) ∅ ∈ C) :=
      omega_induction
        (fun k => app (iterOrdSeq (app p t₀) δstar) k ∈ C ↔
          app (iterOrdSeq (app p t₀) δstar) ∅ ∈ C)
        (by definable) Iff.rfl
        (fun k hk ih => by
          have hstep := elem_mem_iff_232 cH er₀ (hTH _ hσM _ (hd_in_σ k hk)) hCM
          rw [← hds k hk, hCfix] at hstep
          exact hstep.symm.trans ih)
    exact fun k hk => (hiff k hk).mpr ((hiff m hm).mp hmC)
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A B hAM hAfix _ hBM hBfix _ hA hB n hn => ?_⟩
  exact ⟨app (iterOrdSeq (app p t₀) δstar) (succ n),
    hfilt A hAM hAfix hA (succ n) (succ_mem_omega hn),
    hfilt B hBM hBfix hB (succ n) (succ_mem_omega hn),
    hd_mono n hn⟩

/-- **Theorem 6 (`Wave 122 Gen-232`, `⊢ False`)**:
Refutes ANY two `r₀`-fixed subsets `A, B ∈ vRank H` both meeting `Im(dSeq)` whose intersection
is bounded below `σ_O` (`∃ k ∈ omega V, ∀ γ, γ ∈ A → γ ∈ B → γ ∈ app dSeq k`). -/
theorem no_1extendible_intI3_with_r0_fixed_dSeq_sets_having_bounded_intersection
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ A B, A ∈ vRank H → app r₀ A = A → B ∈ vRank H → app r₀ B = B →
        (∃ m, m ∈ omega V ∧ app dSeq m ∈ A) →
        (∃ n, n ∈ omega V ∧ app dSeq n ∈ B) →
        (∃ k, k ∈ omega V ∧ ∀ γ, γ ∈ A → γ ∈ B → γ ∈ app dSeq k) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hd_in_σ, hds, hd_mono, _⟩ :=
    oneExtendible_w122c_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hfilt : ∀ C, C ∈ vRank H → app (app p t₀) C = C →
      (∃ m, m ∈ omega V ∧ app (iterOrdSeq (app p t₀) δstar) m ∈ C) →
      ∀ k, k ∈ omega V → app (iterOrdSeq (app p t₀) δstar) k ∈ C := by
    intro C hCM hCfix ⟨m, hm, hmC⟩
    have hiff : ∀ k, k ∈ omega V →
        (app (iterOrdSeq (app p t₀) δstar) k ∈ C ↔
         app (iterOrdSeq (app p t₀) δstar) ∅ ∈ C) :=
      omega_induction
        (fun k => app (iterOrdSeq (app p t₀) δstar) k ∈ C ↔
          app (iterOrdSeq (app p t₀) δstar) ∅ ∈ C)
        (by definable) Iff.rfl
        (fun k hk ih => by
          have hstep := elem_mem_iff_232 cH er₀ (hTH _ hσM _ (hd_in_σ k hk)) hCM
          rw [← hds k hk, hCfix] at hstep
          exact hstep.symm.trans ih)
    exact fun k hk => (hiff k hk).mpr ((hiff m hm).mp hmC)
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A B hAM hAfix hBM hBfix hA hB ⟨k, hk, hbdd⟩ => ?_⟩
  have hA' := hfilt A hAM hAfix hA (succ k) (succ_mem_omega hk)
  have hB' := hfilt B hBM hBfix hB (succ k) (succ_mem_omega hk)
  have hlt := hbdd _ hA' hB'
  exact mem_not_self _ ((oσ.mem (hd_in_σ k hk)).1 _ hlt _ (hd_mono k hk))

end OneExtendibleTRSigmaOSupDichotomyAndFilterCliff

/-! ## Section 3: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_bounded_subset_of_sigmaO_sup_below_deltaStar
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
          (∀ α, α ∈ A → α ∈ σ_O) →
          (∃ n, n ∈ omega V ∧ ∀ α, α ∈ A → α ∈ app dSeq n) →
          app r₀ (un A) = un A ∧ un A ∈ app dSeq ∅ :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_bounded_subset_of_sigmaO_sup_below_deltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_bounded_subset_of_sigmaO_sup_in_annulus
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
          (∀ α, α ∈ A → α ∈ σ_O) →
          (∃ n, n ∈ omega V ∧ ∀ α, α ∈ A → α ∈ app dSeq n) →
          (app dSeq ∅ = un A ∨ app dSeq ∅ ∈ un A) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_bounded_subset_of_sigmaO_sup_in_annulus
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subset_of_sigmaO_sup_dichotomy_dSeq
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
          (∀ α, α ∈ A → α ∈ σ_O) →
          un A ∈ app dSeq ∅ ∨ un A = σ_O :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subset_of_sigmaO_sup_dichotomy_dSeq
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_subset_of_sigmaO_sup_in_deltaStar_sigmaO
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
          (∀ α, α ∈ A → α ∈ σ_O) →
          (app dSeq ∅ = un A ∨ app dSeq ∅ ∈ un A) ∧ un A ∈ σ_O → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_subset_of_sigmaO_sup_in_deltaStar_sigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_dSeq_sets_intersection_has_sup_sigmaO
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
        ∀ A B, A ∈ vRank H → app r₀ A = A → (∀ α, α ∈ A → α ∈ σ_O) →
          B ∈ vRank H → app r₀ B = B → (∀ β, β ∈ B → β ∈ σ_O) →
          (∃ m, m ∈ omega V ∧ app dSeq m ∈ A) →
          (∃ n, n ∈ omega V ∧ app dSeq n ∈ B) →
          ∀ n, n ∈ omega V → ∃ γ, γ ∈ A ∧ γ ∈ B ∧ app dSeq n ∈ γ :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_dSeq_sets_intersection_has_sup_sigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_dSeq_sets_having_bounded_intersection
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
        let dSeq := iterOrdSeq r₀ δstar
        ∀ A B, A ∈ vRank H → app r₀ A = A → B ∈ vRank H → app r₀ B = B →
          (∃ m, m ∈ omega V ∧ app dSeq m ∈ A) →
          (∃ n, n ∈ omega V ∧ app dSeq n ∈ B) →
          (∃ k, k ∈ omega V ∧ ∀ γ, γ ∈ A → γ ∈ B → γ ∈ app dSeq k) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_dSeq_sets_having_bounded_intersection
      oκ oH ep cp hq cqc hcκ

end
end Bk
