import OneExtendibleTRSigmaORangeAndImageRigidityCliff

/-!
# Pure-`ZF` Wave 127 Front A: `r₀`-Fixed Function Injectivity & Bijection Propagation Cliff on `V_{σ_O}`
(`Wave 127 Front A` — 92nd `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

For any `r₀`-fixed function `f ∈ vRank H` (`IsFun f (vRank σ_O) (vRank σ_O)`,
`app r₀ f = f`), let
`CollF := sep (vRank σ_O) (fun x => ∃ y, y ∈ vRank σ_O ∧ y ≠ x ∧ app f x = app f y)`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_fn_collision_set_is_r0_fixed`**:
   `CollF ∈ vRank H ∧ app r₀ CollF = CollF`.
2. **`oneExtendible_intI3_r0_fixed_fn_inj_on_vDeltaStar_is_inj_on_vSigmaO`**:
   If `f` is injective on `vRank (app dSeq ∅)`, then `f` is injective on ALL of `vRank σ_O`.
3. **`no_1extendible_intI3_with_r0_fixed_fn_inj_on_vDeltaStar_colliding_in_vSigmaO`** (`⊢ False`):
   Refutes `f` injective on `vRank (app dSeq ∅)` together with a collision in `vRank σ_O`.
4. **`oneExtendible_intI3_r0_fixed_fn_bijective_on_vDeltaStar_is_bijective_on_vSigmaO`**:
   If `f` is injective on `vRank (app dSeq ∅)` and covers `vRank (app dSeq ∅)`,
   then `f` is a bijection on ALL of `vRank σ_O`.
5. **`oneExtendible_intI3_r0_fixed_fn_colliding_in_annulus_collides_every_shell`**:
   If `CollF` meets `V_{σ_O} \ V_{δ*}`, then `CollF` meets every rank shell
   `V_{dSeq (n+1)} \ V_{dSeq n}` (`n ∈ omega V`).
6. **`no_1extendible_intI3_with_r0_fixed_fn_collision_set_splitting_shells`** (`⊢ False`):
   Refutes `CollF` hitting shell `m ∈ omega V` while missing shell `n ∈ omega V`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOInjectivityAndBijectionRigidityCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementarity & `r₀`-Invariance Helpers (`Wave 127 Front A`) -/

private theorem up_emb1_w127a {p : V → V → Prop}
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

private theorem up_emb2_w127a {p : V → V → V → Prop}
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

private theorem up_emb3_w127a {p : V → V → V → V → Prop}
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

private theorem elem_mem_iff_w127a {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    x ∈ y ↔ app r x ∈ app r y :=
  up_emb2_w127a (p := fun _ a b => a ∈ b) (UP.mem UT.last.old .last) cH er hx hy

private theorem elem_app_eq_w127a {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_w127a (p := fun _ f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_w127a (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_w127a {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_w127a (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

private theorem elem_fix_empty_w127a {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have heM : (∅ : V) ∈ vRank H := hTH _ (ord_mem_vRank cH.ord cH.omega_mem) _ empty_mem_omega
  exact (up_emb1_w127a (p := fun _ x => x = ∅)
    (UP.isEmpty (fun _ (h : IsVModel _) => h.trans) .last) cH er heM).mp rfl

private theorem elem_preserves_succ_w127a {H r n : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hn : n ∈ vRank H) (hsn : succ n ∈ vRank H) :
    app r (succ n) = succ (app r n) :=
  (up_emb2_w127a (p := fun _ a b => b = succ a)
    (UP.isSucc (fun _ (h : IsVModel _) => h.trans) UT.last.old .last) cH er hn hsn).mp rfl

private theorem elem_fix_omega_w127a {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact (up_emb1_w127a (p := fun _ x => x = omega V)
    (UP.isOmega (fun _ (h : IsVModel _) => h.trans) .last) cH er hωM).mp rfl

private theorem elem_fix_nat_w127a {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact omega_induction (fun n => app r n = n) (by definable)
    (elem_fix_empty_w127a cH er)
    (fun n hn ih => by
      have hnM : n ∈ vRank H := hTH _ hωM _ hn
      have hsnM : succ n ∈ vRank H := hTH _ hωM _ (succ_mem_omega hn)
      rw [elem_preserves_succ_w127a cH er hnM hsnM, ih])

/-- Master Wave 127 Front A setup providing `r₀`-elementarity on `vRank H`, `dSeq`
step/monotonicity/rank-shift identities, coverage of `σ_O`, and `app r₀ (vRank σ_O) = vRank σ_O`. -/
private theorem oneExtendible_w127a_setup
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
      app r₀ σ_O = σ_O ∧
      app r₀ (vRank σ_O) = vRank σ_O ∧
      (∀ n, n ∈ omega V → Ord (app dSeq n)) ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ σ_O) ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n)) ∧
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
    have h := elem_app_eq_w127a cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
      rw [elem_preserves_vRank_w127a cH er₀ (hd_ord n hn) hdnH hord_succ, ← hds n hn]
  have hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩
  have hωM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hδσ : δstar ∈ σ_O := by rw [← hd0]; exact hd_in_σ ∅ empty_mem_omega
  have hcl_σ : ∀ y, y ∈ σ_O → app r₀ y ∈ σ_O := fun y hy => by
    obtain ⟨n, hn, hyn⟩ := hσ_cov y hy
    have hdnM : app dSeq n ∈ vRank H := hTH _ hσM _ (hd_in_σ n hn)
    have hyM : y ∈ vRank H := hTH _ hdnM _ hyn
    have hmem : app r₀ y ∈ app dSeq (succ n) := by
      have h := (elem_mem_iff_w127a cH er₀ hyM hdnM).mp hyn
      rwa [← hds n hn] at h
    exact oσ.1 _ (hd_in_σ (succ n) (succ_mem_omega hn)) _ hmem
  have hd_fun : IsFun dSeq (omega V) σ_O := omegaRec_fun dr₀ hδσ hcl_σ
  have hdM : dSeq ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hωM hσM) dSeq (mem_funcs.mpr hd_fun)
  have hr₀ω : app r₀ (omega V) = omega V := elem_fix_omega_w127a cH er₀
  have hr₀_fun_d : IsFun (app r₀ dSeq) (omega V) (app r₀ σ_O) := by
    have h := (up_emb3_w127a (p := fun _ f a b => IsFun f a b)
      (UP.isFun (fun _ h => h.trans) UT.last.old.old UT.last.old .last)
      cH er₀ hdM hωM hσM).mp hd_fun
    rwa [hr₀ω] at h
  have hr₀_d_val : ∀ n, n ∈ omega V → app (app r₀ dSeq) n = app dSeq (succ n) := fun n hn => by
    have hnM : n ∈ vRank H := hTH _ hωM _ hn
    have hdnM : app dSeq n ∈ vRank H := hTH _ hσM _ (hd_in_σ n hn)
    have h := elem_app_eq_w127a cH er₀ hdM hnM hdnM (hd_fun.op_mem.mpr ⟨hn, rfl⟩)
      (fun z _ hz => (hd_fun.op_mem.mp hz).2)
    rw [elem_fix_nat_w127a cH er₀ n hn, ← hds n hn] at h
    exact h
  have dp_un : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ α, α ∈ M → (α ∈ i.2 ↔
        ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ α ∈ y)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last))))))
  have hσ_char : ∀ α, α ∈ vRank H → (α ∈ σ_O ↔
      ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ dSeq ∧ α ∈ y) := by
    intro α _
    constructor
    · intro hα
      obtain ⟨n, hn, hαn⟩ := hσ_cov α hα
      exact ⟨n, hTH _ hωM _ hn, hn, app dSeq n, hTH _ hσM _ (hd_in_σ n hn),
        hd_fun.op_mem.mpr ⟨hn, rfl⟩, hαn⟩
    · rintro ⟨n, _, hn, y, _, hop, hαy⟩
      have hy : y = app dSeq n := (hd_fun.op_mem.mp hop).2
      rw [hy] at hαy
      exact (hσ_iff α).mpr ⟨n, hn, by rw [← hd_eq_ρ n hn]; exact hαy⟩
  have hr₀σ_char : ∀ α, α ∈ vRank H → (α ∈ app r₀ σ_O ↔
      ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ app r₀ dSeq ∧ α ∈ y) := by
    have h := (up_emb3_w127a
      (p := fun M ω' d' s' => ∀ α, α ∈ M → (α ∈ s' ↔
        ∃ n, n ∈ M ∧ n ∈ ω' ∧ ∃ y, y ∈ M ∧ op n y ∈ d' ∧ α ∈ y))
      dp_un cH er₀ hωM hdM hσM).mp hσ_char
    rwa [hr₀ω] at h
  have hr₀σ : app r₀ σ_O = σ_O := by
    apply ext
    intro α
    constructor
    · intro hα
      have hαM : α ∈ vRank H := hTH _ (er₀.1.app hσM) _ hα
      obtain ⟨n, _, hn, y, _, hop, hαy⟩ := (hr₀σ_char α hαM).mp hα
      have hy : y = app dSeq (succ n) := by
        rw [(hr₀_fun_d.op_mem.mp hop).2, hr₀_d_val n hn]
      rw [hy] at hαy
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, by rw [← hd_eq_ρ (succ n) (succ_mem_omega hn)]; exact hαy⟩
    · intro hα
      have hαM : α ∈ vRank H := hTH _ hσM _ hα
      obtain ⟨n, hn, hαn⟩ := hσ_cov α hα
      have hα_succ : α ∈ app dSeq (succ n) :=
        (hd_ord (succ n) (succ_mem_omega hn)).1 _ (hd_asc n hn) α hαn
      have hop : op n (app dSeq (succ n)) ∈ app r₀ dSeq :=
        hr₀_fun_d.op_mem.mpr ⟨hn, (hr₀_d_val n hn).symm⟩
      exact (hr₀σ_char α hαM).mpr ⟨n, hTH _ hωM _ hn, hn, app dSeq (succ n),
        hTH _ hσM _ (hd_in_σ (succ n) (succ_mem_omega hn)), hop, hα_succ⟩
  have hr₀Vσ : app r₀ (vRank σ_O) = vRank σ_O := by
    have h := elem_preserves_vRank_w127a cH er₀ oσ hσH (hr₀σ.symm ▸ oσ)
    rwa [hr₀σ] at h
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hr₀σ, hr₀Vσ,
    hd_ord, hd_in_σ, hd_asc, hV_shift, hσ_cov⟩

/-- Helper: any `r₀`-fixed set `S ∈ vRank H` with `S ⊆ vRank σ_O` that is disjoint from
`vRank (app dSeq ∅)` must be empty. -/
private theorem r0_fixed_subset_disjoint_from_vDeltaStar_empty_w127a
    {H r₀ σ_O dSeq S : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hSM : S ∈ vRank H) (hSfix : app r₀ S = S)
    (hSsub : ∀ z, z ∈ S → z ∈ vRank σ_O)
    (hdisj : ∀ z, z ∈ S → z ∉ vRank (app dSeq ∅)) :
    ∀ z, z ∉ S := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hAll : ∀ n, n ∈ omega V → ∀ z, z ∈ S → z ∉ vRank (app dSeq n) := by
    refine omega_induction
      (fun n => ∀ z, z ∈ S → z ∉ vRank (app dSeq n))
      (by definable) hdisj ?_
    intro k hk ih z hz
    have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have dp_disj : UP IsVModel (Ctx.nil V).more.more
        (fun M i => ∀ w, w ∈ M → (w ∈ i.1.2 → w ∉ i.2)) :=
      UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.neg (UP.mem .last UT.last.old)))
    have h := up_emb2_w127a (p := fun M S' Va' => ∀ w, w ∈ M → (w ∈ S' → w ∉ Va'))
      dp_disj cH er₀ hSM hVdkM
    rw [hSfix, hV_shift k hk] at h
    exact h.mp (fun w _ hw => ih w hw) z (hTH _ hSM _ hz) hz
  intro z hz
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp (hSsub z hz)
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  exact hAll n hn z hz ((mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hsub⟩)

/-- Helper: for any `r₀`-fixed `f ∈ vRank H` with `IsFun f (vRank σ_O) (vRank σ_O)`,
the collision set `CollF` lies in `vRank H` and is fixed by `r₀`. -/
private theorem fn_coll_r0_fixed_w127a
    {H r₀ σ_O f : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hσH : σ_O ∈ H) (hr₀Vσ : app r₀ (vRank σ_O) = vRank σ_O)
    (hfM : f ∈ vRank H) (hffun : IsFun f (vRank σ_O) (vRank σ_O)) (hffix : app r₀ f = f) :
    let CollF := sep (vRank σ_O) (fun x => ∃ y, y ∈ vRank σ_O ∧ y ≠ x ∧ app f x = app f y)
    CollF ∈ vRank H ∧ app r₀ CollF = CollF := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  let φC : V → Prop := fun x => ∃ y, y ∈ vRank σ_O ∧ y ≠ x ∧ app f x = app f y
  have dφC : D₁ φC := by unfold φC; definable
  let CollF : V := sep (vRank σ_O) φC
  have hCM : CollF ∈ vRank H := hcl.2.2.2.2 hVσM (fun x hx => ((mem_sep dφC).mp hx).1)
  have dp_coll : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ x, x ∈ M → (x ∈ i.2 ↔
        x ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ y ∈ i.1.1.2 ∧ y ≠ x ∧
          ∃ z, z ∈ M ∧ op x z ∈ i.1.2 ∧ op y z ∈ i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.and (UP.neg (UP.eq .last UT.last.old))
            (UP.ex (UP.and (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old.old)
              (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old.old))))))))
  have hC_char : ∀ x, x ∈ vRank H → (x ∈ CollF ↔
      x ∈ vRank σ_O ∧ ∃ y, y ∈ vRank H ∧ y ∈ vRank σ_O ∧ y ≠ x ∧
        ∃ z, z ∈ vRank H ∧ op x z ∈ f ∧ op y z ∈ f) := by
    intro x _
    constructor
    · intro hx
      obtain ⟨hxσ, y, hyσ, hne, heq⟩ := (mem_sep dφC).mp hx
      refine ⟨hxσ, y, hTH _ hVσM _ hyσ, hyσ, hne, app f x, hTH _ hVσM _ (hffun.2 x hxσ),
        hffun.op_mem.mpr ⟨hxσ, rfl⟩, hffun.op_mem.mpr ⟨hyσ, heq⟩⟩
    · rintro ⟨hxσ, y, _, hyσ, hne, z, _, hox, hoy⟩
      have hzx : z = app f x := (hffun.op_mem.mp hox).2
      have hzy : z = app f y := (hffun.op_mem.mp hoy).2
      exact (mem_sep dφC).mpr ⟨hxσ, y, hyσ, hne, hzx.symm.trans hzy⟩
  have hr₀C_char : ∀ x, x ∈ vRank H → (x ∈ app r₀ CollF ↔
      x ∈ vRank σ_O ∧ ∃ y, y ∈ vRank H ∧ y ∈ vRank σ_O ∧ y ≠ x ∧
        ∃ z, z ∈ vRank H ∧ op x z ∈ f ∧ op y z ∈ f) := by
    have h := (up_emb3_w127a
      (p := fun M Vσ' f' C' => ∀ x, x ∈ M → (x ∈ C' ↔
        x ∈ Vσ' ∧ ∃ y, y ∈ M ∧ y ∈ Vσ' ∧ y ≠ x ∧
          ∃ z, z ∈ M ∧ op x z ∈ f' ∧ op y z ∈ f'))
      dp_coll cH er₀ hVσM hfM hCM).mp hC_char
    rwa [hr₀Vσ, hffix] at h
  have hCfix : app r₀ CollF = CollF := by
    apply ext
    intro x
    constructor
    · intro hx
      have hxM : x ∈ vRank H := hTH _ (er₀.1.app hCM) _ hx
      exact (hC_char x hxM).mpr ((hr₀C_char x hxM).mp hx)
    · intro hx
      have hxM : x ∈ vRank H := hTH _ hCM _ hx
      exact (hr₀C_char x hxM).mpr ((hC_char x hxM).mp hx)
  exact ⟨hCM, hCfix⟩

/-- Helper: injectivity propagation from `vRank (app dSeq ∅)` to all of `vRank σ_O`. -/
private theorem fn_inj_prop_w127a
    {H r₀ σ_O dSeq f : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hfM : f ∈ vRank H) (hffun : IsFun f (vRank σ_O) (vRank σ_O)) (hffix : app r₀ f = f)
    (hinj0 : ∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → app f x = app f y → x = y) :
    ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → app f x = app f y → x = y := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  have dp_inj : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ x, x ∈ M → ∀ y, y ∈ M → x ∈ i.2 → y ∈ i.2 →
        (∃ z, z ∈ M ∧ op x z ∈ i.1.2 ∧ op y z ∈ i.1.2) → x = y) :=
    UP.all (UP.all (UP.imp (UP.mem UT.last.old UT.last.old.old)
      (UP.imp (UP.mem .last UT.last.old.old)
        (UP.imp (UP.ex (UP.and
            (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old.old)
            (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old.old)))
          (UP.eq UT.last.old .last)))))
  have hAll : ∀ n, n ∈ omega V →
      ∀ x y, x ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq n) → app f x = app f y → x = y := by
    refine omega_induction
      (fun n => ∀ x y, x ∈ vRank (app dSeq n) → y ∈ vRank (app dSeq n) → app f x = app f y → x = y)
      (by definable) hinj0 ?_
    intro k hk ih x y hx hy heq
    have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have h_step : ∀ x', x' ∈ vRank H → ∀ y', y' ∈ vRank H →
        x' ∈ vRank (app dSeq k) → y' ∈ vRank (app dSeq k) →
        (∃ z, z ∈ vRank H ∧ op x' z ∈ f ∧ op y' z ∈ f) → x' = y' := by
      rintro x' _ y' _ hx' hy' ⟨z, _, hox, hoy⟩
      exact ih x' y' hx' hy' ((hffun.op_mem.mp hox).2.symm.trans (hffun.op_mem.mp hoy).2)
    have h_next := (up_emb2_w127a
      (p := fun M f' Va' => ∀ x', x' ∈ M → ∀ y', y' ∈ M → x' ∈ Va' → y' ∈ Va' →
        (∃ z, z ∈ M ∧ op x' z ∈ f' ∧ op y' z ∈ f') → x' = y')
      dp_inj cH er₀ hfM hVdkM).mp h_step
    rw [hffix, hV_shift k hk] at h_next
    have hxσ : x ∈ vRank σ_O := by
      obtain ⟨α, hα, hsub⟩ := (mem_vRank_iff (hd_ord (succ k) (succ_mem_omega hk))).mp hx
      exact (mem_vRank_iff oσ).mpr ⟨α, oσ.1 _ (hd_in_σ (succ k) (succ_mem_omega hk)) _ hα, hsub⟩
    have hyσ : y ∈ vRank σ_O := by
      obtain ⟨α, hα, hsub⟩ := (mem_vRank_iff (hd_ord (succ k) (succ_mem_omega hk))).mp hy
      exact (mem_vRank_iff oσ).mpr ⟨α, oσ.1 _ (hd_in_σ (succ k) (succ_mem_omega hk)) _ hα, hsub⟩
    exact h_next x (hTH _ hVσM _ hxσ) y (hTH _ hVσM _ hyσ) hx hy
      ⟨app f x, hTH _ hVσM _ (hffun.2 x hxσ),
        hffun.op_mem.mpr ⟨hxσ, rfl⟩, hffun.op_mem.mpr ⟨hyσ, heq⟩⟩
  intro x y hxσ hyσ heq
  obtain ⟨α, hασ, hsubx⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨β, hβσ, hsuby⟩ := (mem_vRank_iff oσ).mp hyσ
  obtain ⟨n₁, hn₁, hαn₁⟩ := hσ_cov α hασ
  obtain ⟨n₂, hn₂, hβn₂⟩ := hσ_cov β hβσ
  rcases (hd_ord n₁ hn₁).trichotomy (hd_ord n₂ hn₂) with hlt | heqd | hgt
  · have hx2 : x ∈ vRank (app dSeq n₂) :=
      (mem_vRank_iff (hd_ord n₂ hn₂)).mpr ⟨α, (hd_ord n₂ hn₂).1 _ hlt _ hαn₁, hsubx⟩
    have hy2 : y ∈ vRank (app dSeq n₂) :=
      (mem_vRank_iff (hd_ord n₂ hn₂)).mpr ⟨β, hβn₂, hsuby⟩
    exact hAll n₂ hn₂ x y hx2 hy2 heq
  · have hx1 : x ∈ vRank (app dSeq n₁) :=
      (mem_vRank_iff (hd_ord n₁ hn₁)).mpr ⟨α, hαn₁, hsubx⟩
    have hy1 : y ∈ vRank (app dSeq n₁) :=
      (mem_vRank_iff (hd_ord n₁ hn₁)).mpr ⟨β, heqd ▸ hβn₂, hsuby⟩
    exact hAll n₁ hn₁ x y hx1 hy1 heq
  · have hx1 : x ∈ vRank (app dSeq n₁) :=
      (mem_vRank_iff (hd_ord n₁ hn₁)).mpr ⟨α, hαn₁, hsubx⟩
    have hy1 : y ∈ vRank (app dSeq n₁) :=
      (mem_vRank_iff (hd_ord n₁ hn₁)).mpr ⟨β, (hd_ord n₁ hn₁).1 _ hgt _ hβn₂, hsuby⟩
    exact hAll n₁ hn₁ x y hx1 hy1 heq

/-- Helper: `vRank (app dSeq ∅) ⊆ vRank (app dSeq m)` for every `m ∈ omega V`. -/
private theorem vDeltaStar_sub_vDn_w127a {dSeq : V}
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_asc : ∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n)) :
    ∀ m, m ∈ omega V → ∀ z, z ∈ vRank (app dSeq ∅) → z ∈ vRank (app dSeq m) :=
  omega_induction
    (fun m => ∀ z, z ∈ vRank (app dSeq ∅) → z ∈ vRank (app dSeq m))
    (by definable)
    (fun _ hz => hz)
    (fun k hk ih z hz => by
      obtain ⟨α, hα, hsub⟩ := (mem_vRank_iff (hd_ord k hk)).mp (ih z hz)
      exact (mem_vRank_iff (hd_ord (succ k) (succ_mem_omega hk))).mpr
        ⟨α, (hd_ord (succ k) (succ_mem_omega hk)).1 _ (hd_asc k hk) _ hα, hsub⟩)

/-! ## Section 2: Public Theorems 1–6 (`Wave 127 Front A`) -/

/-- **Theorem 1 (`Wave 127 Front A`)**:
For ANY `r₀`-fixed `f ∈ vRank H` (`IsFun f (vRank σ_O) (vRank σ_O)`, `app r₀ f = f`),
its collision set `CollF` lies in `vRank H` and is fixed by `r₀`. -/
theorem oneExtendible_intI3_r0_fixed_fn_collision_set_is_r0_fixed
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
      ∀ f, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        let CollF := sep (vRank σ_O) (fun x => ∃ y, y ∈ vRank σ_O ∧ y ≠ x ∧ app f x = app f y)
        CollF ∈ vRank H ∧ app r₀ CollF = CollF := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσH, _, hr₀Vσ,
    _, _, _, _, _⟩ := oneExtendible_w127a_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f hfM hffun hffix =>
      fn_coll_r0_fixed_w127a cH er₀ hσH hr₀Vσ hfM hffun hffix⟩

/-- **Theorem 2 (`Wave 127 Front A`)**:
If an `r₀`-fixed `f ∈ vRank H` (`IsFun f (vRank σ_O) (vRank σ_O)`, `app r₀ f = f`)
is injective on `vRank (app dSeq ∅)`, then `f` is injective on ALL of `vRank σ_O`. -/
theorem oneExtendible_intI3_r0_fixed_fn_inj_on_vDeltaStar_is_inj_on_vSigmaO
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
      ∀ f, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → app f x = app f y → x = y) →
        ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → app f x = app f y → x = y := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, _,
    hd_ord, hd_in_σ, _, hV_shift, hσ_cov⟩ := oneExtendible_w127a_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f hfM hffun hffix hinj0 =>
      fn_inj_prop_w127a cH er₀ oσ hσH hd_ord hd_in_σ hV_shift hσ_cov hfM hffun hffix hinj0⟩

/-- **Theorem 3 (`Wave 127 Front A`, `⊢ False`)**:
Refutes an `r₀`-fixed `f : V_{σ_O} → V_{σ_O}` that is injective on `V_{δ*}`
while having two distinct colliding points in `V_{σ_O}`. -/
theorem no_1extendible_intI3_with_r0_fixed_fn_inj_on_vDeltaStar_colliding_in_vSigmaO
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
      ∀ f, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → app f x = app f y → x = y) →
        (∃ x y, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧ x ≠ y ∧ app f x = app f y) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_fn_inj_on_vDeltaStar_is_inj_on_vSigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hffun hffix hinj0 hcol => by
    obtain ⟨x, y, hxσ, hyσ, hne, heq⟩ := hcol
    exact hne (hthm f hfM hffun hffix hinj0 x y hxσ hyσ heq)⟩

/-- **Theorem 4 (`Wave 127 Front A`)**:
If an `r₀`-fixed `f ∈ vRank H` (`IsFun f (vRank σ_O) (vRank σ_O)`, `app r₀ f = f`)
is injective on `vRank (app dSeq ∅)` AND covers `vRank (app dSeq ∅)`, then `f` is
automatically a bijection on ALL of `vRank σ_O`. -/
theorem oneExtendible_intI3_r0_fixed_fn_bijective_on_vDeltaStar_is_bijective_on_vSigmaO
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
      ∀ f, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → app f x = app f y → x = y) →
        (∀ y, y ∈ vRank (app dSeq ∅) → ∃ x, x ∈ vRank σ_O ∧ app f x = y) →
        (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → app f x = app f y → x = y) ∧
        (∀ y, y ∈ vRank σ_O → ∃ x, x ∈ vRank σ_O ∧ app f x = y) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hr₀Vσ,
    hd_ord, hd_in_σ, _, hV_shift, hσ_cov⟩ := oneExtendible_w127a_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hffun hffix hinj0 hcov => ?_⟩
  refine ⟨fn_inj_prop_w127a cH er₀ oσ hσH hd_ord hd_in_σ hV_shift hσ_cov hfM hffun hffix hinj0, ?_⟩
  let σ_O := un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))
  let dSeq := iterOrdSeq (app p t₀) δstar
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  let φM : V → Prop := fun z => ∀ x, x ∈ vRank σ_O → app f x ≠ z
  have dφM : D₁ φM := by unfold φM; definable
  let MissF : V := sep (vRank σ_O) φM
  have hMM : MissF ∈ vRank H := hcl.2.2.2.2 hVσM (fun z hz => ((mem_sep dφM).mp hz).1)
  have dp_miss : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ y, y ∈ M → (y ∈ i.2 ↔
        y ∈ i.1.1.2 ∧ ∀ x, x ∈ M → x ∈ i.1.1.2 → ¬ op x y ∈ i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.all (UP.imp (UP.mem .last UT.last.old.old.old.old)
          (UP.neg (UP.opMem (fun _ h => h.trans) .last UT.last.old UT.last.old.old.old))))))
  have hM_char : ∀ y, y ∈ vRank H → (y ∈ MissF ↔
      y ∈ vRank σ_O ∧ ∀ x, x ∈ vRank H → x ∈ vRank σ_O → op x y ∉ f) := by
    intro y _
    constructor
    · intro hy
      obtain ⟨hyσ, hmiss⟩ := (mem_sep dφM).mp hy
      exact ⟨hyσ, fun x _ hxσ hop => hmiss x hxσ (hffun.op_mem.mp hop).2.symm⟩
    · rintro ⟨hyσ, hno⟩
      exact (mem_sep dφM).mpr ⟨hyσ, fun x hxσ hfx =>
        hno x (hTH _ hVσM _ hxσ) hxσ (hffun.op_mem.mpr ⟨hxσ, hfx.symm⟩)⟩
  have hr₀M_char : ∀ y, y ∈ vRank H → (y ∈ app (app p t₀) MissF ↔
      y ∈ vRank σ_O ∧ ∀ x, x ∈ vRank H → x ∈ vRank σ_O → op x y ∉ f) := by
    have h := (up_emb3_w127a
      (p := fun M Vσ' f' M' => ∀ y, y ∈ M → (y ∈ M' ↔
        y ∈ Vσ' ∧ ∀ x, x ∈ M → x ∈ Vσ' → op x y ∉ f'))
      dp_miss cH er₀ hVσM hfM hMM).mp hM_char
    rwa [hr₀Vσ, hffix] at h
  have hMfix : app (app p t₀) MissF = MissF := by
    apply ext
    intro y
    constructor
    · intro hy
      have hyM : y ∈ vRank H := hTH _ (er₀.1.app hMM) _ hy
      exact (hM_char y hyM).mpr ((hr₀M_char y hyM).mp hy)
    · intro hy
      have hyM : y ∈ vRank H := hTH _ hMM _ hy
      exact (hr₀M_char y hyM).mpr ((hM_char y hyM).mp hy)
  have hdisj : ∀ z, z ∈ MissF → z ∉ vRank (app dSeq ∅) := fun z hz hzd => by
    obtain ⟨_, hmiss⟩ := (mem_sep dφM).mp hz
    obtain ⟨x, hxσ, hfx⟩ := hcov z hzd
    exact hmiss x hxσ hfx
  have hempty := r0_fixed_subset_disjoint_from_vDeltaStar_empty_w127a
    cH er₀ oσ hσH hd_ord hd_in_σ hV_shift hσ_cov hMM hMfix
    (fun z hz => ((mem_sep dφM).mp hz).1) hdisj
  intro y hyσ
  refine Classical.byContradiction fun hno => ?_
  exact hempty y ((mem_sep dφM).mpr ⟨hyσ, fun x hxσ hfx => hno ⟨x, hxσ, hfx⟩⟩)

/-- **Theorem 5 (`Wave 127 Front A`)**:
If `CollF` hits `V_{σ_O} \ V_{δ*}`, then `CollF` hits EVERY rank shell
`V_{dSeq (succ n)} \ V_{dSeq n}` (`n ∈ omega V`). -/
theorem oneExtendible_intI3_r0_fixed_fn_colliding_in_annulus_collides_every_shell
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
      ∀ f, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        let CollF := sep (vRank σ_O) (fun x => ∃ y, y ∈ vRank σ_O ∧ y ≠ x ∧ app f x = app f y)
        (∃ z, z ∈ vRank σ_O ∧ z ∉ vRank (app dSeq ∅) ∧ z ∈ CollF) →
        ∀ n, n ∈ omega V →
          ∃ x, x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n) ∧ x ∈ CollF := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hr₀Vσ,
    hd_ord, hd_in_σ, _, hV_shift, hσ_cov⟩ := oneExtendible_w127a_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hffun hffix hhit n hn => ?_⟩
  obtain ⟨hCM, hCfix⟩ := fn_coll_r0_fixed_w127a cH er₀ hσH hr₀Vσ hfM hffun hffix
  let σ_O := un (repl (omega V) (fun k => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) k)))
  let dSeq := iterOrdSeq (app p t₀) δstar
  let CollF : V := sep (vRank σ_O) (fun x => ∃ y, y ∈ vRank σ_O ∧ y ≠ x ∧ app f x = app f y)
  refine Classical.byContradiction fun hno => ?_
  have hPn : ∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ n)) → y ∈ vRank (app dSeq n) :=
    fun y hy hys => Classical.byContradiction fun hyno => hno ⟨y, hys, hyno, hy⟩
  have dp_shell : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ y, y ∈ M → (y ∈ i.1.1.2 → y ∈ i.2 → y ∈ i.1.2)) :=
    UP.all (UP.imp (UP.mem .last UT.last.old.old.old)
      (UP.imp (UP.mem .last UT.last.old) (UP.mem .last UT.last.old.old)))
  have hstep : ∀ k, k ∈ omega V →
      ((∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ k)) → y ∈ vRank (app dSeq k)) ↔
       (∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ (succ k))) → y ∈ vRank (app dSeq (succ k)))) := by
    intro k hk
    have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hdskH : app dSeq (succ k) ∈ H := oH.mem_trans hσH (hd_in_σ (succ k) (succ_mem_omega hk))
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have hVdskM : vRank (app dSeq (succ k)) ∈ vRank H := vRank_mem_vRank oH hdskH
    have h := up_emb3_w127a
      (p := fun M S' Va' Vb' => ∀ y, y ∈ M → (y ∈ S' → y ∈ Vb' → y ∈ Va'))
      dp_shell cH er₀ hCM hVdkM hVdskM
    rw [hCfix, hV_shift k hk, hV_shift (succ k) (succ_mem_omega hk)] at h
    exact ⟨fun hk_s y hyS hyB => h.mp (fun y' _ hyS' hyB' => hk_s y' hyS' hyB') y (hTH _ hCM _ hyS) hyS hyB,
           fun hsk_s y hyS hyB => h.mpr (fun y' _ hyS' hyB' => hsk_s y' hyS' hyB') y (hTH _ hCM _ hyS) hyS hyB⟩
  have hdown0 : ∀ m, m ∈ omega V →
      (∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ m)) → y ∈ vRank (app dSeq m)) →
      (∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ ∅)) → y ∈ vRank (app dSeq ∅)) :=
    omega_induction
      (fun m =>
        (∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ m)) → y ∈ vRank (app dSeq m)) →
        (∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ ∅)) → y ∈ vRank (app dSeq ∅)))
      (by definable)
      (fun h => h)
      (fun k hk ih hsk => ih ((hstep k hk).mpr hsk))
  have hP0 := hdown0 n hn hPn
  have hPall : ∀ k, k ∈ omega V →
      ∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ k)) → y ∈ vRank (app dSeq k) :=
    omega_induction
      (fun k => ∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ k)) → y ∈ vRank (app dSeq k))
      (by definable)
      hP0
      (fun k hk ih => (hstep k hk).mp ih)
  have hcollapse : ∀ m, m ∈ omega V →
      ∀ y, y ∈ CollF → y ∈ vRank (app dSeq m) → y ∈ vRank (app dSeq ∅) :=
    omega_induction
      (fun m => ∀ y, y ∈ CollF → y ∈ vRank (app dSeq m) → y ∈ vRank (app dSeq ∅))
      (by definable)
      (fun _ _ h => h)
      (fun k hk ih y hy hysk => ih y hy (hPall k hk y hy hysk))
  obtain ⟨z, hzσ, hznot, hzC⟩ := hhit
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp hzσ
  obtain ⟨m, hm, hαm⟩ := hσ_cov α hασ
  exact hznot (hcollapse m hm z hzC ((mem_vRank_iff (hd_ord m hm)).mpr ⟨α, hαm, hsub⟩))

/-- **Theorem 6 (`Wave 127 Front A`, `⊢ False`)**:
Refutes `CollF` hitting rank shell `m ∈ omega V` while missing rank shell `n ∈ omega V`. -/
theorem no_1extendible_intI3_with_r0_fixed_fn_collision_set_splitting_shells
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
      ∀ f m n, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        m ∈ omega V → n ∈ omega V →
        let CollF := sep (vRank σ_O) (fun x => ∃ y, y ∈ vRank σ_O ∧ y ≠ x ∧ app f x = app f y)
        (∃ x, x ∈ vRank (app dSeq (succ m)) ∧ x ∉ vRank (app dSeq m) ∧ x ∈ CollF) →
        (∀ y, y ∈ vRank (app dSeq (succ n)) → y ∉ vRank (app dSeq n) → y ∉ CollF) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hr₀Vσ,
    hd_ord, hd_in_σ, hd_asc, hV_shift, hσ_cov⟩ := oneExtendible_w127a_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f m n hfM hffun hffix hm hn hhitm hmissn => ?_⟩
  obtain ⟨hCM, hCfix⟩ := fn_coll_r0_fixed_w127a cH er₀ hσH hr₀Vσ hfM hffun hffix
  let σ_O := un (repl (omega V) (fun k => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) k)))
  let dSeq := iterOrdSeq (app p t₀) δstar
  let CollF : V := sep (vRank σ_O) (fun x => ∃ y, y ∈ vRank σ_O ∧ y ≠ x ∧ app f x = app f y)
  have dp_shell : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ y, y ∈ M → (y ∈ i.1.1.2 → y ∈ i.2 → y ∈ i.1.2)) :=
    UP.all (UP.imp (UP.mem .last UT.last.old.old.old)
      (UP.imp (UP.mem .last UT.last.old) (UP.mem .last UT.last.old.old)))
  have hstep : ∀ k, k ∈ omega V →
      ((∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ k)) → y ∈ vRank (app dSeq k)) ↔
       (∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ (succ k))) → y ∈ vRank (app dSeq (succ k)))) := by
    intro k hk
    have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hdskH : app dSeq (succ k) ∈ H := oH.mem_trans hσH (hd_in_σ (succ k) (succ_mem_omega hk))
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have hVdskM : vRank (app dSeq (succ k)) ∈ vRank H := vRank_mem_vRank oH hdskH
    have h := up_emb3_w127a
      (p := fun M S' Va' Vb' => ∀ y, y ∈ M → (y ∈ S' → y ∈ Vb' → y ∈ Va'))
      dp_shell cH er₀ hCM hVdkM hVdskM
    rw [hCfix, hV_shift k hk, hV_shift (succ k) (succ_mem_omega hk)] at h
    exact ⟨fun hk_s y hyS hyB => h.mp (fun y' _ hyS' hyB' => hk_s y' hyS' hyB') y (hTH _ hCM _ hyS) hyS hyB,
           fun hsk_s y hyS hyB => h.mpr (fun y' _ hyS' hyB' => hsk_s y' hyS' hyB') y (hTH _ hCM _ hyS) hyS hyB⟩
  have hdown0 : ∀ k, k ∈ omega V →
      (∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ k)) → y ∈ vRank (app dSeq k)) →
      (∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ ∅)) → y ∈ vRank (app dSeq ∅)) :=
    omega_induction
      (fun k =>
        (∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ k)) → y ∈ vRank (app dSeq k)) →
        (∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ ∅)) → y ∈ vRank (app dSeq ∅)))
      (by definable)
      (fun h => h)
      (fun k hk ih hsk => ih ((hstep k hk).mpr hsk))
  have hPn : ∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ n)) → y ∈ vRank (app dSeq n) :=
    fun y hy hys => Classical.byContradiction fun hyno => hmissn y hys hyno hy
  have hP0 := hdown0 n hn hPn
  have hPall : ∀ k, k ∈ omega V →
      ∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ k)) → y ∈ vRank (app dSeq k) :=
    omega_induction
      (fun k => ∀ y, y ∈ CollF → y ∈ vRank (app dSeq (succ k)) → y ∈ vRank (app dSeq k))
      (by definable)
      hP0
      (fun k hk ih => (hstep k hk).mp ih)
  obtain ⟨x, hxsm, hxnm, hxC⟩ := hhitm
  have _ := vDeltaStar_sub_vDn_w127a hd_ord hd_asc m hm
  exact hxnm (hPall m hm x hxC hxsm)

end OneExtendibleTRSigmaOInjectivityAndBijectionRigidityCliff

/-! ## Section 3: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_collision_set_is_r0_fixed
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
        ∀ f, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          let CollF := sep (vRank σ_O) (fun x => ∃ y, y ∈ vRank σ_O ∧ y ≠ x ∧ app f x = app f y)
          CollF ∈ vRank H ∧ app r₀ CollF = CollF :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_collision_set_is_r0_fixed
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_inj_on_vDeltaStar_is_inj_on_vSigmaO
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
        ∀ f, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → app f x = app f y → x = y) →
          ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → app f x = app f y → x = y :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_inj_on_vDeltaStar_is_inj_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fn_inj_on_vDeltaStar_colliding_in_vSigmaO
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
        ∀ f, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → app f x = app f y → x = y) →
          (∃ x y, x ∈ vRank σ_O ∧ y ∈ vRank σ_O ∧ x ≠ y ∧ app f x = app f y) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fn_inj_on_vDeltaStar_colliding_in_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_bijective_on_vDeltaStar_is_bijective_on_vSigmaO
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
        ∀ f, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) → app f x = app f y → x = y) →
          (∀ y, y ∈ vRank (app dSeq ∅) → ∃ x, x ∈ vRank σ_O ∧ app f x = y) →
          (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → app f x = app f y → x = y) ∧
          (∀ y, y ∈ vRank σ_O → ∃ x, x ∈ vRank σ_O ∧ app f x = y) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_bijective_on_vDeltaStar_is_bijective_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_colliding_in_annulus_collides_every_shell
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
        ∀ f, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          let CollF := sep (vRank σ_O) (fun x => ∃ y, y ∈ vRank σ_O ∧ y ≠ x ∧ app f x = app f y)
          (∃ z, z ∈ vRank σ_O ∧ z ∉ vRank (app dSeq ∅) ∧ z ∈ CollF) →
          ∀ n, n ∈ omega V →
            ∃ x, x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n) ∧ x ∈ CollF :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_colliding_in_annulus_collides_every_shell
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fn_collision_set_splitting_shells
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
        ∀ f m n, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          m ∈ omega V → n ∈ omega V →
          let CollF := sep (vRank σ_O) (fun x => ∃ y, y ∈ vRank σ_O ∧ y ≠ x ∧ app f x = app f y)
          (∃ x, x ∈ vRank (app dSeq (succ m)) ∧ x ∉ vRank (app dSeq m) ∧ x ∈ CollF) →
          (∀ y, y ∈ vRank (app dSeq (succ n)) → y ∉ vRank (app dSeq n) → y ∉ CollF) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fn_collision_set_splitting_shells
      oκ oH ep cp hq cqc hcκ

end
end Bk
