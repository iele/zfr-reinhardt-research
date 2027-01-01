import OneExtendibleTRLaverOrdinalIntervalCollapseAndShellRamseyCliff

/-!
# Pure-`ZF` Wave 121 Front C: Kunen `ω`-Ary / Binary Closure of `Fix(r₀) ∩ V_{σ_O}` inside `V_{δ*}` & No `r₀`-Fixed Escape into the Annulus
(`Wave 121 Gen-231`, `Track LIX` — 74th `extendible_cliff/` Module)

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
1. **`oneExtendible_intI3_r0_fixed_unary_fn_closes_fixpoints_inside_vDeltaStar`**:
   For ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f (vRank σ_O) (vRank σ_O)`,
   `app r₀ f = f`) and ANY `r₀`-fixed `x ∈ vRank σ_O` (`app r₀ x = x`),
   `app r₀ (app f x) = app f x ∧ app f x ∈ vRank (app dSeq ∅)`.
2. **`no_1extendible_intI3_with_r0_fixed_unary_fn_sending_fixpoint_into_annulus`** (`⊢ False`):
   Refutes ANY `r₀`-fixed function `f : V_{σ_O} → V_{σ_O}` sending an `r₀`-fixed
   `x ∈ V_{σ_O}` into `V_{σ_O} \ V_{δ*}`.
3. **`oneExtendible_intI3_r0_fixed_binary_op_closes_fixpoints_inside_vDeltaStar`**:
   For ANY `r₀`-fixed binary operation `opB ∈ vRank H` (`app r₀ opB = opB`,
   well-defined at `(x, y)` into `vRank σ_O`) and ANY `r₀`-fixed `x, y ∈ vRank σ_O`,
   `app r₀ (app opB (op x y)) = app opB (op x y) ∧ app opB (op x y) ∈ vRank (app dSeq ∅)`.
4. **`no_1extendible_intI3_with_r0_fixed_binary_op_sending_fixpoints_into_annulus`** (`⊢ False`):
   Refutes ANY `r₀`-fixed binary operation `opB` on `V_{σ_O}` mapping two `r₀`-fixed
   inputs `x, y ∈ V_{σ_O}` into `V_{σ_O} \ V_{δ*}`.
5. **`oneExtendible_intI3_r0_fixed_omega_ary_fn_closes_fixed_seqs_inside_vDeltaStar`**:
   For ANY `r₀`-fixed `ω`-ary function `F ∈ vRank H` (`app r₀ F = F`) and ANY
   `r₀`-fixed `ω`-sequence `s ∈ vRank H` (`IsFun s (omega V) (vRank σ_O)`, `app r₀ s = s`)
   where `F` is well-defined at `s` with `app F s ∈ vRank σ_O`,
   `app r₀ (app F s) = app F s ∧ app F s ∈ vRank (app dSeq ∅)`.
6. **`no_1extendible_intI3_with_r0_fixed_omega_ary_fn_escaping_vDeltaStar_from_fixed_seq`** (`⊢ False`):
   Refutes ANY `r₀`-fixed `ω`-ary function `F ∈ vRank H` mapping an `r₀`-fixed
   `ω`-sequence `s : ω → V_{σ_O}` to a value `app F s ∈ V_{σ_O} \ V_{δ*}`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRKunenOmegaAryClosureAndSubstructureCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Minimal `dSeq` / `r₀` Elementarity Helpers (`Wave 121 Gen-231`) -/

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

private theorem elem_up_eq_231 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    app r (up x y) = up (app r x) (app r y) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  have hupM : up x y ∈ vRank H := hcl.2.1 hx hy
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => i.1.1.2 ∈ i.2 ∧ i.1.2 ∈ i.2 ∧
        ∀ w, w ∈ M → w ∈ i.2 → w = i.1.1.2 ∨ w = i.1.2) :=
    UP.and (UP.mem UT.last.old.old .last)
      (UP.and (UP.mem UT.last.old .last)
        (UP.all (UP.imp (UP.mem .last UT.last.old)
          (UP.or (UP.eq .last UT.last.old.old.old) (UP.eq .last UT.last.old.old)))))
  have hsrc : x ∈ up x y ∧ y ∈ up x y ∧
      ∀ w, w ∈ vRank H → w ∈ up x y → w = x ∨ w = y :=
    ⟨mem_up.mpr (Or.inl rfl), mem_up.mpr (Or.inr rfl), fun _ _ hw => mem_up.mp hw⟩
  obtain ⟨h1, h2, h3⟩ := (up_emb3_231
    (p := fun M x' y' z' => x' ∈ z' ∧ y' ∈ z' ∧
      ∀ w, w ∈ M → w ∈ z' → w = x' ∨ w = y')
    dp cH er hx hy hupM).mp hsrc
  refine ext fun w => ⟨fun hw => mem_up.mpr (h3 w (hTH _ (er.1.app hupM) _ hw) hw), fun hw => ?_⟩
  rcases mem_up.mp hw with rfl | rfl
  · exact h1
  · exact h2

private theorem elem_op_eq_231 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    app r (op x y) = op (app r x) (app r y) := by
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  have hxx : up x x ∈ vRank H := hcl.2.1 hx hx
  have hxy : up x y ∈ vRank H := hcl.2.1 hx hy
  show app r (up (up x x) (up x y)) = up (up (app r x) (app r x)) (up (app r x) (app r y))
  rw [elem_up_eq_231 cH er hxx hxy,
      elem_up_eq_231 cH er hx hx,
      elem_up_eq_231 cH er hx hy]

/-- Master Wave 121 Front C setup:
provides `t₀, x₀, δstar`, `r₀ := app p t₀`, `σ_O`, `dSeq`, and the key closure lemma
that every `r₀`-fixed element of `vRank σ_O` already lies in `vRank (app dSeq ∅)`. -/
private theorem oneExtendible_w121c_setup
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
      (∀ z, z ∈ vRank σ_O → app r₀ z = z → z ∈ vRank (app dSeq ∅)) := by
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
  have hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩
  have hzero_or_succ : ∀ n, n ∈ omega V → n = ∅ ∨ ∃ m, m ∈ omega V ∧ n = succ m :=
    omega_induction (fun n => n = ∅ ∨ ∃ m, m ∈ omega V ∧ n = succ m) (by definable)
      (Or.inl rfl) (fun m hm _ => Or.inr ⟨m, hm, rfl⟩)
  have hfix_in_vDelta : ∀ z, z ∈ vRank σ_O → app r₀ z = z → z ∈ vRank (app dSeq ∅) := by
    intro z hzσ hzfix
    refine Classical.byContradiction fun hz_not => ?_
    obtain ⟨α, hασ, hz_sub⟩ := (mem_vRank_iff oσ).mp hzσ
    obtain ⟨n₀, hn₀, hαn₀⟩ := hσ_cov α hασ
    have hz_n₀ : z ∈ vRank (app dSeq n₀) :=
      (mem_vRank_iff (hd_ord n₀ hn₀)).mpr ⟨α, hαn₀, hz_sub⟩
    let S := sep (omega V) (fun n => z ∈ vRank (app dSeq n))
    have hSne : S ≠ ∅ := fun he =>
      not_mem_empty n₀ (he ▸ (mem_sep (by definable)).mpr ⟨hn₀, hz_n₀⟩)
    obtain ⟨n, hnS, hmin⟩ := foundation hSne
    obtain ⟨hnω, hzn⟩ := (mem_sep (by definable)).mp hnS
    rcases hzero_or_succ n hnω with rfl | ⟨m, hmω, rfl⟩
    · exact hz_not hzn
    · have hzm_not : z ∉ vRank (app dSeq m) := fun hzm =>
        hmin m (self_mem_succ m) ((mem_sep (by definable)).mpr ⟨hmω, hzm⟩)
      have hdmH : app dSeq m ∈ H := oH.mem_trans hσH (hd_in_σ m hmω)
      have hzM : z ∈ vRank H := hTH _ (vRank_mem_vRank oH hσH) _ hzσ
      have hVdmM : vRank (app dSeq m) ∈ vRank H := vRank_mem_vRank oH hdmH
      have hrVdm : app r₀ (vRank (app dSeq m)) = vRank (app dSeq (succ m)) := by
        rw [elem_preserves_vRank_231 cH er₀ (hd_ord m hmω) hdmH
          (by rw [← hds m hmω]; exact hd_ord (succ m) (succ_mem_omega hmω)), ← hds m hmω]
      have hmem_iff := up_emb2_231 (p := fun _ a b => a ∈ b)
        (UP.mem UT.last.old .last) cH er₀ hzM hVdmM
      rw [hzfix, hrVdm] at hmem_iff
      exact hzm_not (hmem_iff.mpr hzn)
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hfix_in_vDelta⟩

/-! ## Section 2: Public Theorems 1–6 (`Wave 121 Gen-231`) -/

/-- **Theorem 1 (`Wave 121 Gen-231`)**:
For ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f (vRank σ_O) (vRank σ_O)`,
`app r₀ f = f`) and ANY `r₀`-fixed `x ∈ vRank σ_O` (`app r₀ x = x`),
`app r₀ (app f x) = app f x ∧ app f x ∈ vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_unary_fn_closes_fixpoints_inside_vDeltaStar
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
      ∀ f x, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        x ∈ vRank σ_O → app r₀ x = x →
        app r₀ (app f x) = app f x ∧ app f x ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσH, hfix_in_vDelta⟩ :=
    oneExtendible_w121c_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq f x hfM hfun hffix hxσ hxfix
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hVσM : vRank _ ∈ vRank H := vRank_mem_vRank oH hσH
  have hxM : x ∈ vRank H := hTH _ hVσM _ hxσ
  have hyσ : app f x ∈ vRank _ := hfun.2 x hxσ
  have hyM : app f x ∈ vRank H := hTH _ hVσM _ hyσ
  have hyfix : app r₀ (app f x) = app f x := by
    have h := elem_app_eq_231 cH er₀ hfM hxM hyM
      (hfun.op_mem.mpr ⟨hxσ, rfl⟩)
      (fun z _ hz => (hfun.op_mem.mp hz).2)
    rw [hffix, hxfix] at h
    exact h.symm
  exact ⟨hyfix, hfix_in_vDelta (app f x) hyσ hyfix⟩

/-- **Theorem 2 (`Wave 121 Gen-231`)**:
Refutes ANY `r₀`-fixed function `f : V_{σ_O} → V_{σ_O}` sending an `r₀`-fixed
`x ∈ V_{σ_O}` into the annulus `V_{σ_O} \ V_{δ*}`. -/
theorem no_1extendible_intI3_with_r0_fixed_unary_fn_sending_fixpoint_into_annulus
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
      ∀ f x, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        x ∈ vRank σ_O → app r₀ x = x →
        app f x ∉ vRank (app dSeq ∅) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hcl⟩ :=
    oneExtendible_intI3_r0_fixed_unary_fn_closes_fixpoints_inside_vDeltaStar oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f x hf hfun hffix hx hxfix hout =>
    hout (hcl f x hf hfun hffix hx hxfix).2⟩

/-- **Theorem 3 (`Wave 121 Gen-231`)**:
For ANY `r₀`-fixed binary operation `opB ∈ vRank H` (`app r₀ opB = opB`,
well-defined at `(x, y)` with `app opB (op x y) ∈ vRank σ_O`) and ANY `r₀`-fixed
`x, y ∈ vRank σ_O`,
`app r₀ (app opB (op x y)) = app opB (op x y) ∧ app opB (op x y) ∈ vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_binary_op_closes_fixpoints_inside_vDeltaStar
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
      ∀ opB x y, opB ∈ vRank H → app r₀ opB = opB →
        x ∈ vRank σ_O → app r₀ x = x →
        y ∈ vRank σ_O → app r₀ y = y →
        op (op x y) (app opB (op x y)) ∈ opB →
        (∀ z, z ∈ vRank H → op (op x y) z ∈ opB → z = app opB (op x y)) →
        app opB (op x y) ∈ vRank σ_O →
        app r₀ (app opB (op x y)) = app opB (op x y) ∧
        app opB (op x y) ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσH, hfix_in_vDelta⟩ :=
    oneExtendible_w121c_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq opB x y hopBM hopBfix hxσ hxfix hyσ hyfix hmem huniq houtσ
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hVσM : vRank _ ∈ vRank H := vRank_mem_vRank oH hσH
  have hxM : x ∈ vRank H := hTH _ hVσM _ hxσ
  have hyM : y ∈ vRank H := hTH _ hVσM _ hyσ
  have hopxyM : op x y ∈ vRank H := hcl.2.1 (hcl.2.1 hxM hxM) (hcl.2.1 hxM hyM)
  have hopxy_fix : app r₀ (op x y) = op x y := by
    rw [elem_op_eq_231 cH er₀ hxM hyM, hxfix, hyfix]
  have houtM : app opB (op x y) ∈ vRank H := hTH _ hVσM _ houtσ
  have houtfix : app r₀ (app opB (op x y)) = app opB (op x y) := by
    have h := elem_app_eq_231 cH er₀ hopBM hopxyM houtM hmem huniq
    rw [hopBfix, hopxy_fix] at h
    exact h.symm
  exact ⟨houtfix, hfix_in_vDelta (app opB (op x y)) houtσ houtfix⟩

/-- **Theorem 4 (`Wave 121 Gen-231`)**:
Refutes ANY `r₀`-fixed binary operation `opB` on `V_{σ_O}` mapping two `r₀`-fixed
inputs `x, y ∈ V_{σ_O}` into `V_{σ_O} \ V_{δ*}`. -/
theorem no_1extendible_intI3_with_r0_fixed_binary_op_sending_fixpoints_into_annulus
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
      ∀ opB x y, opB ∈ vRank H → app r₀ opB = opB →
        x ∈ vRank σ_O → app r₀ x = x →
        y ∈ vRank σ_O → app r₀ y = y →
        op (op x y) (app opB (op x y)) ∈ opB →
        (∀ z, z ∈ vRank H → op (op x y) z ∈ opB → z = app opB (op x y)) →
        app opB (op x y) ∈ vRank σ_O →
        app opB (op x y) ∉ vRank (app dSeq ∅) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hcl⟩ :=
    oneExtendible_intI3_r0_fixed_binary_op_closes_fixpoints_inside_vDeltaStar oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun opB x y hopBM hopBfix hx hxfix hy hyfix hmem huniq houtσ hout =>
      hout (hcl opB x y hopBM hopBfix hx hxfix hy hyfix hmem huniq houtσ).2⟩

/-- **Theorem 5 (`Wave 121 Gen-231`)**:
Pure-`ZF` Kunen `ω`-Jonsson closure barrier: for ANY `r₀`-fixed `ω`-ary function
`F ∈ vRank H` (`app r₀ F = F`) and ANY `r₀`-fixed `ω`-sequence `s ∈ vRank H`
(`IsFun s (omega V) (vRank σ_O)`, `app r₀ s = s`) where `F` is well-defined at `s`
with `app F s ∈ vRank σ_O`,
`app r₀ (app F s) = app F s ∧ app F s ∈ vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_omega_ary_fn_closes_fixed_seqs_inside_vDeltaStar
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
      ∀ F s, F ∈ vRank H → app r₀ F = F →
        s ∈ vRank H → IsFun s (omega V) (vRank σ_O) → app r₀ s = s →
        op s (app F s) ∈ F →
        (∀ z, z ∈ vRank H → op s z ∈ F → z = app F s) →
        app F s ∈ vRank σ_O →
        app r₀ (app F s) = app F s ∧ app F s ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσH, hfix_in_vDelta⟩ :=
    oneExtendible_w121c_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq F s hFM hFfix hsM _ hsfix hmem huniq houtσ
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hVσM : vRank _ ∈ vRank H := vRank_mem_vRank oH hσH
  have houtM : app F s ∈ vRank H := hTH _ hVσM _ houtσ
  have houtfix : app r₀ (app F s) = app F s := by
    have h := elem_app_eq_231 cH er₀ hFM hsM houtM hmem huniq
    rw [hFfix, hsfix] at h
    exact h.symm
  exact ⟨houtfix, hfix_in_vDelta (app F s) houtσ houtfix⟩

/-- **Theorem 6 (`Wave 121 Gen-231`)**:
Refutes ANY `r₀`-fixed `ω`-ary function `F ∈ vRank H` mapping an `r₀`-fixed
`ω`-sequence `s : ω → V_{σ_O}` to a value `app F s ∈ V_{σ_O} \ V_{δ*}`. -/
theorem no_1extendible_intI3_with_r0_fixed_omega_ary_fn_escaping_vDeltaStar_from_fixed_seq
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
      ∀ F s, F ∈ vRank H → app r₀ F = F →
        s ∈ vRank H → IsFun s (omega V) (vRank σ_O) → app r₀ s = s →
        op s (app F s) ∈ F →
        (∀ z, z ∈ vRank H → op s z ∈ F → z = app F s) →
        app F s ∈ vRank σ_O →
        app F s ∉ vRank (app dSeq ∅) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hcl⟩ :=
    oneExtendible_intI3_r0_fixed_omega_ary_fn_closes_fixed_seqs_inside_vDeltaStar oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun F s hFM hFfix hsM hsfun hsfix hmem huniq houtσ hout =>
      hout (hcl F s hFM hFfix hsM hsfun hsfix hmem huniq houtσ).2⟩

end OneExtendibleTRKunenOmegaAryClosureAndSubstructureCliff

/-! ## Section 3: `Bk.ModelsZFAxioms` Lifts (`6/6` Lifts, `12/12` Exported Theorems) -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_unary_fn_closes_fixpoints_inside_vDeltaStar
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
        ∀ f x, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          x ∈ vRank σ_O → app r₀ x = x →
          app r₀ (app f x) = app f x ∧ app f x ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_unary_fn_closes_fixpoints_inside_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_unary_fn_sending_fixpoint_into_annulus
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
        ∀ f x, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          x ∈ vRank σ_O → app r₀ x = x →
          app f x ∉ vRank (app dSeq ∅) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_unary_fn_sending_fixpoint_into_annulus
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_binary_op_closes_fixpoints_inside_vDeltaStar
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
        ∀ opB x y, opB ∈ vRank H → app r₀ opB = opB →
          x ∈ vRank σ_O → app r₀ x = x →
          y ∈ vRank σ_O → app r₀ y = y →
          op (op x y) (app opB (op x y)) ∈ opB →
          (∀ z, z ∈ vRank H → op (op x y) z ∈ opB → z = app opB (op x y)) →
          app opB (op x y) ∈ vRank σ_O →
          app r₀ (app opB (op x y)) = app opB (op x y) ∧
          app opB (op x y) ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_binary_op_closes_fixpoints_inside_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_binary_op_sending_fixpoints_into_annulus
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
        ∀ opB x y, opB ∈ vRank H → app r₀ opB = opB →
          x ∈ vRank σ_O → app r₀ x = x →
          y ∈ vRank σ_O → app r₀ y = y →
          op (op x y) (app opB (op x y)) ∈ opB →
          (∀ z, z ∈ vRank H → op (op x y) z ∈ opB → z = app opB (op x y)) →
          app opB (op x y) ∈ vRank σ_O →
          app opB (op x y) ∉ vRank (app dSeq ∅) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_binary_op_sending_fixpoints_into_annulus
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_omega_ary_fn_closes_fixed_seqs_inside_vDeltaStar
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
        ∀ F s, F ∈ vRank H → app r₀ F = F →
          s ∈ vRank H → IsFun s (omega V) (vRank σ_O) → app r₀ s = s →
          op s (app F s) ∈ F →
          (∀ z, z ∈ vRank H → op s z ∈ F → z = app F s) →
          app F s ∈ vRank σ_O →
          app r₀ (app F s) = app F s ∧ app F s ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_omega_ary_fn_closes_fixed_seqs_inside_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_omega_ary_fn_escaping_vDeltaStar_from_fixed_seq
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
        ∀ F s, F ∈ vRank H → app r₀ F = F →
          s ∈ vRank H → IsFun s (omega V) (vRank σ_O) → app r₀ s = s →
          op s (app F s) ∈ F →
          (∀ z, z ∈ vRank H → op s z ∈ F → z = app F s) →
          app F s ∈ vRank σ_O →
          app F s ∉ vRank (app dSeq ∅) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_omega_ary_fn_escaping_vDeltaStar_from_fixed_seq
      oκ oH ep cp hq cqc hcκ

end
end Bk
