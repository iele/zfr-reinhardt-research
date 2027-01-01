import OneExtendibleTRLaverOrdinalIntervalCollapseAndShellRamseyCliff

/-!
# Pure-`ZF` Wave 121 Front A: Stationary-Splitting, `dSeq`-Ultrafilter & Fodor Regressive Function Cliff
(`Wave 121 Gen-231`, `Track LIX` — 72nd `extendible_cliff/` Module)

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
1. **`oneExtendible_intI3_r0_fixed_regressive_fn_at_dSeq0_propagates_on_dSeq`**:
   For ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`) that is
   regressive at `app dSeq ∅` (`app f (app dSeq ∅) ∈ app dSeq ∅`),
   `∀ n ∈ omega V, app f (app dSeq n) ∈ app dSeq n`.
2. **`no_1extendible_intI3_with_r0_fixed_regressive_fn_fixing_base_val_separating_dSeq`** (`⊢ False`):
   Refutes ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`) whose
   value `app f (app dSeq ∅)` is `r₀`-fixed while separating two elements `app dSeq m`,
   `app dSeq n` (`m, n ∈ omega V`).
3. **`oneExtendible_intI3_r0_fixed_set_meeting_dSeq_contains_all_dSeq`**:
   For ANY `r₀`-fixed set `C ∈ vRank H` (`app r₀ C = C`),
   `(∃ m ∈ omega V, app dSeq m ∈ C) ↔ (∀ n ∈ omega V, app dSeq n ∈ C)`.
4. **`oneExtendible_intI3_r0_fixed_dSeq_filter_intersection`**:
   For ANY two `r₀`-fixed sets `A, B ∈ vRank H` (`app r₀ A = A`, `app r₀ B = B`) both
   meeting `dSeq`, `∀ k ∈ omega V, app dSeq k ∈ A ∧ app dSeq k ∈ B`.
5. **`no_1extendible_intI3_with_r0_fixed_disjoint_sets_both_meeting_dSeq`** (`⊢ False`):
   Refutes ANY two disjoint `r₀`-fixed sets `A, B ∈ vRank H` that both hit `Im(dSeq)`.
6. **`no_1extendible_intI3_with_r0_fixed_bipartition_of_dSeq_both_nonempty`** (`⊢ False`):
   Refutes ANY pair of disjoint `r₀`-fixed sets `A, B ∈ vRank H` covering `Im(dSeq)` such
   that both `A ∩ Im(dSeq)` and `B ∩ Im(dSeq)` are nonempty.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRClubFilterAndFodorRegressiveCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Minimal `r₀`-Elementarity & `dSeq` Setup Helpers (`Wave 121 Gen-231`) -/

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

private theorem elem_mem_iff_231 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    x ∈ y ↔ app r x ∈ app r y :=
  up_emb2_231 (p := fun _ a b => a ∈ b) (UP.mem UT.last.old .last) cH er hx hy

/-- Master Wave 121 setup exposing `r₀`-elementarity, `dSeq` step equivariance,
membership in `vRank H`, and `r₀`-equivariance of any `r₀`-fixed `f : σ_O → σ_O` on `dSeq`. -/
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
      (∀ n, n ∈ omega V → app dSeq n ∈ σ_O) ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ vRank H) ∧
      (∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n)) ∧
      (∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
        ∀ n, n ∈ omega V →
          app f (app dSeq n) ∈ vRank H ∧
          app f (app dSeq (succ n)) = app r₀ (app f (app dSeq n))) := by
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
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O := fun n hn => by
    rw [hd_eq_ρ n hn]; exact (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have hd_in_M : ∀ n, n ∈ omega V → app dSeq n ∈ vRank H := fun n hn =>
    hTH _ hσM _ (hd_in_σ n hn)
  have hf_equiv : ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
      ∀ n, n ∈ omega V →
        app f (app dSeq n) ∈ vRank H ∧
        app f (app dSeq (succ n)) = app r₀ (app f (app dSeq n)) := fun f hfM hfun hffix n hn => by
    have hdn_σ : app dSeq n ∈ σ_O := hd_in_σ n hn
    have hdn_M : app dSeq n ∈ vRank H := hd_in_M n hn
    have hfdn_σ : app f (app dSeq n) ∈ σ_O := hfun.2 _ hdn_σ
    have hfdn_M : app f (app dSeq n) ∈ vRank H := hTH _ hσM _ hfdn_σ
    have heq := elem_app_eq_231 cH er₀ hfM hdn_M hfdn_M
      (hfun.op_mem.mpr ⟨hdn_σ, rfl⟩)
      (fun z _ hz => (hfun.op_mem.mp hz).2)
    rw [hffix, ← hds n hn] at heq
    exact ⟨hfdn_M, heq⟩
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, hd_in_σ, hd_in_M, hds, hf_equiv⟩

/-! ## Section 2: Public Theorems 1–6 (`Wave 121 Gen-231`) -/

/-- **Theorem 1 (`Wave 121 Gen-231`)**:
For ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`) that is regressive
at `app dSeq ∅` (`app f (app dSeq ∅) ∈ app dSeq ∅`), `f` is regressive on the entire sequence
`dSeq`: `∀ n ∈ omega V, app f (app dSeq n) ∈ app dSeq n`. -/
theorem oneExtendible_intI3_r0_fixed_regressive_fn_at_dSeq0_propagates_on_dSeq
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
      ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
        app f (app dSeq ∅) ∈ app dSeq ∅ →
        ∀ n, n ∈ omega V → app f (app dSeq n) ∈ app dSeq n := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hd_in_M, hds, hf_equiv⟩ :=
    oneExtendible_w121_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hfun hffix hbase => ?_⟩
  refine omega_induction
    (fun n => app f (app (iterOrdSeq (app p t₀) δstar) n) ∈ app (iterOrdSeq (app p t₀) δstar) n)
    (by definable) hbase ?_
  intro k hk ih
  obtain ⟨hfkM, hfeq⟩ := hf_equiv f hfM hfun hffix k hk
  have h1 := (elem_mem_iff_231 cH er₀ hfkM (hd_in_M k hk)).mp ih
  rw [← hfeq, ← hds k hk] at h1
  exact h1

/-- **Theorem 2 (`Wave 121 Gen-231`, `⊢ False`)**:
Refutes ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`) whose value
`app f (app dSeq ∅)` is `r₀`-fixed while taking distinct values on two elements `app dSeq m`,
`app dSeq n` (`m, n ∈ omega V`). -/
theorem no_1extendible_intI3_with_r0_fixed_regressive_fn_fixing_base_val_separating_dSeq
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
      ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
        app r₀ (app f (app dSeq ∅)) = app f (app dSeq ∅) →
        ∀ m n, m ∈ omega V → n ∈ omega V →
          app f (app dSeq m) ≠ app f (app dSeq n) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, _, hf_equiv⟩ :=
    oneExtendible_w121_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f hfM hfun hffix hvalfix m n hm hn hne => ?_⟩
  have hconst : ∀ k, k ∈ omega V →
      app f (app (iterOrdSeq (app p t₀) δstar) k) =
      app f (app (iterOrdSeq (app p t₀) δstar) ∅) :=
    omega_induction
      (fun k => app f (app (iterOrdSeq (app p t₀) δstar) k) =
        app f (app (iterOrdSeq (app p t₀) δstar) ∅))
      (by definable) rfl
      (fun k hk ih => by
        have hfeq := (hf_equiv f hfM hfun hffix k hk).2
        rw [hfeq, ih, hvalfix])
  exact hne ((hconst m hm).trans (hconst n hn).symm)

/-- **Theorem 3 (`Wave 121 Gen-231`)**:
For ANY `r₀`-fixed set `C ∈ vRank H` (`app r₀ C = C`), `C` hits some `app dSeq m` (`m ∈ omega V`)
if and only if `C` contains every `app dSeq n` (`n ∈ omega V`). -/
theorem oneExtendible_intI3_r0_fixed_set_meeting_dSeq_contains_all_dSeq
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ C, C ∈ vRank H → app r₀ C = C →
        ((∃ m, m ∈ omega V ∧ app dSeq m ∈ C) ↔ (∀ n, n ∈ omega V → app dSeq n ∈ C)) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hd_in_M, hds, _⟩ :=
    oneExtendible_w121_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun C hCM hCfix => ?_⟩
  have hiff : ∀ k, k ∈ omega V →
      (app (iterOrdSeq (app p t₀) δstar) k ∈ C ↔
       app (iterOrdSeq (app p t₀) δstar) ∅ ∈ C) :=
    omega_induction
      (fun k => app (iterOrdSeq (app p t₀) δstar) k ∈ C ↔
        app (iterOrdSeq (app p t₀) δstar) ∅ ∈ C)
      (by definable) Iff.rfl
      (fun k hk ih => by
        have hstep := elem_mem_iff_231 cH er₀ (hd_in_M k hk) hCM
        rw [← hds k hk, hCfix] at hstep
        exact hstep.symm.trans ih)
  exact ⟨fun ⟨m, hm, hmC⟩ n hn => (hiff n hn).mpr ((hiff m hm).mp hmC),
    fun hall => ⟨∅, empty_mem_omega, hall ∅ empty_mem_omega⟩⟩

/-- **Theorem 4 (`Wave 121 Gen-231`)**:
For ANY two `r₀`-fixed sets `A, B ∈ vRank H` (`app r₀ A = A`, `app r₀ B = B`) such that `A` meets
`dSeq` and `B` meets `dSeq`, every `app dSeq k` (`k ∈ omega V`) lies in `A ∩ B`. -/
theorem oneExtendible_intI3_r0_fixed_dSeq_filter_intersection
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
        ∀ k, k ∈ omega V → app dSeq k ∈ A ∧ app dSeq k ∈ B := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hfilt⟩ :=
    oneExtendible_intI3_r0_fixed_set_meeting_dSeq_contains_all_dSeq oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A B hAM hAfix hBM hBfix hA hB k hk =>
      ⟨(hfilt A hAM hAfix).mp hA k hk, (hfilt B hBM hBfix).mp hB k hk⟩⟩

/-- **Theorem 5 (`Wave 121 Gen-231`, `⊢ False`)**:
Refutes ANY two disjoint `r₀`-fixed sets `A, B ∈ vRank H` that both hit `Im(dSeq)`. -/
theorem no_1extendible_intI3_with_r0_fixed_disjoint_sets_both_meeting_dSeq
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
        (∀ x, x ∈ A → x ∉ B) →
        (∃ m, m ∈ omega V ∧ app dSeq m ∈ A) →
        (∃ n, n ∈ omega V ∧ app dSeq n ∈ B) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hinter⟩ :=
    oneExtendible_intI3_r0_fixed_dSeq_filter_intersection oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A B hAM hAfix hBM hBfix hdisj hA hB =>
      let ⟨h0A, h0B⟩ := hinter A B hAM hAfix hBM hBfix hA hB ∅ empty_mem_omega
      hdisj _ h0A h0B⟩

/-- **Theorem 6 (`Wave 121 Gen-231`, `⊢ False`)**:
Refutes ANY pair of disjoint `r₀`-fixed sets `A, B ∈ vRank H` covering `Im(dSeq)` such that both
`A ∩ Im(dSeq)` and `B ∩ Im(dSeq)` are nonempty. -/
theorem no_1extendible_intI3_with_r0_fixed_bipartition_of_dSeq_both_nonempty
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
        (∀ x, x ∈ A → x ∉ B) →
        (∀ n, n ∈ omega V → app dSeq n ∈ A ∨ app dSeq n ∈ B) →
        (∃ m, m ∈ omega V ∧ app dSeq m ∈ A) →
        (∃ n, n ∈ omega V ∧ app dSeq n ∈ B) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hno⟩ :=
    no_1extendible_intI3_with_r0_fixed_disjoint_sets_both_meeting_dSeq oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A B hAM hAfix hBM hBfix hdisj _ hA hB =>
      hno A B hAM hAfix hBM hBfix hdisj hA hB⟩

end OneExtendibleTRClubFilterAndFodorRegressiveCliff

/-! ## Section 3: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_regressive_fn_at_dSeq0_propagates_on_dSeq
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
        ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
          app f (app dSeq ∅) ∈ app dSeq ∅ →
          ∀ n, n ∈ omega V → app f (app dSeq n) ∈ app dSeq n :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_regressive_fn_at_dSeq0_propagates_on_dSeq
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_regressive_fn_fixing_base_val_separating_dSeq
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
        ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
          app r₀ (app f (app dSeq ∅)) = app f (app dSeq ∅) →
          ∀ m n, m ∈ omega V → n ∈ omega V →
            app f (app dSeq m) ≠ app f (app dSeq n) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_regressive_fn_fixing_base_val_separating_dSeq
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_set_meeting_dSeq_contains_all_dSeq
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
        ∀ C, C ∈ vRank H → app r₀ C = C →
          ((∃ m, m ∈ omega V ∧ app dSeq m ∈ C) ↔ (∀ n, n ∈ omega V → app dSeq n ∈ C)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_set_meeting_dSeq_contains_all_dSeq
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_dSeq_filter_intersection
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
          ∀ k, k ∈ omega V → app dSeq k ∈ A ∧ app dSeq k ∈ B :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_dSeq_filter_intersection
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_disjoint_sets_both_meeting_dSeq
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
          (∀ x, x ∈ A → x ∉ B) →
          (∃ m, m ∈ omega V ∧ app dSeq m ∈ A) →
          (∃ n, n ∈ omega V ∧ app dSeq n ∈ B) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_disjoint_sets_both_meeting_dSeq
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_bipartition_of_dSeq_both_nonempty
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
          (∀ x, x ∈ A → x ∉ B) →
          (∀ n, n ∈ omega V → app dSeq n ∈ A ∨ app dSeq n ∈ B) →
          (∃ m, m ∈ omega V ∧ app dSeq m ∈ A) →
          (∃ n, n ∈ omega V ∧ app dSeq n ∈ B) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_bipartition_of_dSeq_both_nonempty
      oκ oH ep cp hq cqc hcκ

end
end Bk
