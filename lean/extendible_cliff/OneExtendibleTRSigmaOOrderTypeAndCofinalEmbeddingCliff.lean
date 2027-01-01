import OneExtendibleTRSigmaOSupDichotomyAndFilterCliff

/-!
# Pure-`ZF` Wave 123 Front C: Strictly-Increasing Ordinal Function Dominance, Cofinality, & `dSeq` Fixpoint-Dichotomy Cliff
(`Wave 123 Gen-233`, `Track LX` — **80th** `extendible_cliff/` Module)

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
1. **`oneExtendible_intI3_strictly_inc_fn_on_sigmaO_dominates_identity`**:
   For ANY strictly `∈`-increasing function `f : σ_O → σ_O` (`IsFun f σ_O σ_O`,
   `∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β`),
   `∀ α, α ∈ σ_O → α = app f α ∨ α ∈ app f α`.
2. **`no_1extendible_intI3_with_strictly_inc_fn_on_sigmaO_regressive_at_dSeq0`** (`⊢ False`):
   Refutes ANY strictly `∈`-increasing `f : σ_O → σ_O` with `app f (app dSeq ∅) ∈ app dSeq ∅`.
3. **`oneExtendible_intI3_strictly_inc_fn_on_sigmaO_is_cofinal`**:
   For ANY strictly `∈`-increasing `f : σ_O → σ_O`,
   `∀ n, n ∈ omega V → ∃ α, α ∈ σ_O ∧ (app dSeq n = app f α ∨ app dSeq n ∈ app f α)`.
4. **`no_1extendible_intI3_with_strictly_inc_fn_on_sigmaO_bounded`** (`⊢ False`):
   Refutes ANY strictly `∈`-increasing `f : σ_O → σ_O` bounded below `σ_O`
   (`∃ n ∈ omega V, ∀ α ∈ σ_O, app f α ∈ app dSeq n`).
5. **`oneExtendible_intI3_r0_fixed_strictly_inc_fn_on_sigmaO_dSeq_fixpoint_dichotomy`**:
   For ANY `r₀`-fixed strictly `∈`-increasing `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`),
   `(∀ n, n ∈ omega V → app f (app dSeq n) = app dSeq n) ∨
    (∀ n, n ∈ omega V → app dSeq n ∈ app f (app dSeq n))`.
6. **`no_1extendible_intI3_with_r0_fixed_strictly_inc_fn_splitting_dSeq_fixpoints`** (`⊢ False`):
   Refutes ANY `r₀`-fixed strictly `∈`-increasing `f ∈ vRank H` that fixes `app dSeq m`
   while strictly moving `app dSeq n` for any `m, n ∈ omega V`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOOrderTypeAndCofinalEmbeddingCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Minimal `r₀`-Elementarity, Dominance Lemma & `dSeq` Setup (`Wave 123 Gen-233`) -/

private theorem up_emb2_233 {p : V → V → V → Prop}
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

private theorem up_emb3_233 {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_233 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_233 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_233 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_mem_iff_233 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    x ∈ y ↔ app r x ∈ app r y :=
  up_emb2_233 (p := fun _ a b => a ∈ b) (UP.mem UT.last.old .last) cH er hx hy

/-- Pure-`ZF` dominance lemma: every strictly `∈`-increasing function `f : σ → σ` on an ordinal `σ`
satisfies `∀ α ∈ σ, α = app f α ∨ α ∈ app f α`, proved via `ZF.foundation`. -/
private theorem strictly_inc_ord_fn_dominates_id_233 {σ f : V} (oσ : Ord σ)
    (hf : IsFun f σ σ)
    (hinc : ∀ α β, α ∈ σ → β ∈ σ → α ∈ β → app f α ∈ app f β) :
    ∀ α, α ∈ σ → α = app f α ∨ α ∈ app f α := by
  let S := sep σ (fun α => app f α ∈ α)
  intro α hα
  have hfa : app f α ∈ σ := hf.app hα
  rcases (oσ.mem hα).trichotomy (oσ.mem hfa) with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq
  · exfalso
    have hαS : α ∈ S := (mem_sep (by definable)).mpr ⟨hα, hgt⟩
    obtain ⟨m, hmS, hmin⟩ := foundation (neEmpty_of_mem hαS)
    obtain ⟨hmσ, hfm⟩ := (mem_sep (by definable)).mp hmS
    have hfmσ : app f m ∈ σ := oσ.1 m hmσ (app f m) hfm
    have hffm : app f (app f m) ∈ app f m := hinc (app f m) m hfmσ hmσ hfm
    have hfmS : app f m ∈ S := (mem_sep (by definable)).mpr ⟨hfmσ, hffm⟩
    exact hmin (app f m) hfm hfmS

/-- Master Wave 123 Front C setup. -/
private theorem oneExtendible_w123c_setup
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
      (∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n)) := by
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
    have h := elem_app_eq_233 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hd_in_σ, hds⟩

/-! ## Section 2: Public Theorems 1–6 (`Wave 123 Gen-233`) -/

/-- **Theorem 1 (`Wave 123 Gen-233`)**:
For ANY strictly `∈`-increasing function `f : σ_O → σ_O` (`IsFun f σ_O σ_O`,
`∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β`),
`∀ α, α ∈ σ_O → α = app f α ∨ α ∈ app f α`. -/
theorem oneExtendible_intI3_strictly_inc_fn_on_sigmaO_dominates_identity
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
      ∀ f, IsFun f σ_O σ_O →
        (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
        ∀ α, α ∈ σ_O → α = app f α ∨ α ∈ app f α := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, oσ, _, _, _⟩ :=
    oneExtendible_w123c_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f hf hinc => strictly_inc_ord_fn_dominates_id_233 oσ hf hinc⟩

/-- **Theorem 2 (`Wave 123 Gen-233`, `⊢ False`)**:
Refutes ANY strictly `∈`-increasing function `f : σ_O → σ_O` with
`app f (app dSeq ∅) ∈ app dSeq ∅`. -/
theorem no_1extendible_intI3_with_strictly_inc_fn_on_sigmaO_regressive_at_dSeq0
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ (t₀ x₀ δstar : V),
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ∀ f, IsFun f σ_O σ_O →
        (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
        app f (app dSeq ∅) ∈ app dSeq ∅ → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, oσ, _, hd_in_σ, _⟩ :=
    oneExtendible_w123c_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hf hinc hreg => ?_⟩
  have hd0 := hd_in_σ ∅ empty_mem_omega
  rcases strictly_inc_ord_fn_dominates_id_233 oσ hf hinc _ hd0 with heq | hlt
  · rw [← heq] at hreg; exact mem_not_self _ hreg
  · exact mem_not_self _ ((oσ.mem hd0).mem_trans hreg hlt)

/-- **Theorem 3 (`Wave 123 Gen-233`)**:
For ANY strictly `∈`-increasing function `f : σ_O → σ_O`, its image is cofinal in `σ_O`:
`∀ n, n ∈ omega V → ∃ α, α ∈ σ_O ∧ (app dSeq n = app f α ∨ app dSeq n ∈ app f α)`. -/
theorem oneExtendible_intI3_strictly_inc_fn_on_sigmaO_is_cofinal
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ (t₀ x₀ δstar : V),
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ∀ f, IsFun f σ_O σ_O →
        (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
        ∀ n, n ∈ omega V →
          ∃ α, α ∈ σ_O ∧ (app dSeq n = app f α ∨ app dSeq n ∈ app f α) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, oσ, _, hd_in_σ, _⟩ :=
    oneExtendible_w123c_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hf hinc n hn => ?_⟩
  have hdn := hd_in_σ n hn
  exact ⟨_, hdn, strictly_inc_ord_fn_dominates_id_233 oσ hf hinc _ hdn⟩

/-- **Theorem 4 (`Wave 123 Gen-233`, `⊢ False`)**:
Refutes ANY strictly `∈`-increasing function `f : σ_O → σ_O` whose image is bounded below `σ_O`
(`∃ n ∈ omega V, ∀ α ∈ σ_O, app f α ∈ app dSeq n`). -/
theorem no_1extendible_intI3_with_strictly_inc_fn_on_sigmaO_bounded
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ (t₀ x₀ δstar : V),
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ∀ f, IsFun f σ_O σ_O →
        (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
        (∃ n, n ∈ omega V ∧ ∀ α, α ∈ σ_O → app f α ∈ app dSeq n) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, oσ, _, hd_in_σ, _⟩ :=
    oneExtendible_w123c_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hf hinc ⟨n, hn, hbdd⟩ => ?_⟩
  have hdn := hd_in_σ n hn
  have hreg := hbdd _ hdn
  rcases strictly_inc_ord_fn_dominates_id_233 oσ hf hinc _ hdn with heq | hlt
  · rw [← heq] at hreg; exact mem_not_self _ hreg
  · exact mem_not_self _ ((oσ.mem hdn).mem_trans hreg hlt)

/-- **Theorem 5 (`Wave 123 Gen-233`)**:
For ANY `r₀`-fixed strictly `∈`-increasing function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`),
either `f` fixes every `app dSeq n`, or `f` strictly increases every `app dSeq n`:
`(∀ n, n ∈ omega V → app f (app dSeq n) = app dSeq n) ∨
 (∀ n, n ∈ omega V → app dSeq n ∈ app f (app dSeq n))`. -/
theorem oneExtendible_intI3_r0_fixed_strictly_inc_fn_on_sigmaO_dSeq_fixpoint_dichotomy
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ (t₀ x₀ δstar : V),
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
        (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
        (∀ n, n ∈ omega V → app f (app dSeq n) = app dSeq n) ∨
        (∀ n, n ∈ omega V → app dSeq n ∈ app f (app dSeq n)) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hd_in_σ, hds⟩ :=
    oneExtendible_w123c_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hf hffix hinc => ?_⟩
  have hf_shift : ∀ n, n ∈ omega V →
      app f (app (iterOrdSeq (app p t₀) δstar) (succ n)) =
      app (app p t₀) (app f (app (iterOrdSeq (app p t₀) δstar) n)) := fun n hn => by
    have hdn_σ := hd_in_σ n hn
    have hdnM : app (iterOrdSeq (app p t₀) δstar) n ∈ vRank H := hTH _ hσM _ hdn_σ
    have hfdnM : app f (app (iterOrdSeq (app p t₀) δstar) n) ∈ vRank H :=
      hTH _ hσM _ (hf.app hdn_σ)
    have h := elem_app_eq_233 cH er₀ hfM hdnM hfdnM
      (hf.op_mem.mpr ⟨hdn_σ, rfl⟩)
      (fun z _ hz => (hf.op_mem.mp hz).2)
    rwa [hffix, ← hds n hn] at h
  rcases strictly_inc_ord_fn_dominates_id_233 oσ hf hinc _ (hd_in_σ ∅ empty_mem_omega) with heq | hlt
  · left
    exact omega_induction
      (fun n => app f (app (iterOrdSeq (app p t₀) δstar) n) =
                app (iterOrdSeq (app p t₀) δstar) n)
      (by definable) heq.symm
      (fun n hn ih => by rw [hf_shift n hn, ih, ← hds n hn])
  · right
    exact omega_induction
      (fun n => app (iterOrdSeq (app p t₀) δstar) n ∈
                app f (app (iterOrdSeq (app p t₀) δstar) n))
      (by definable) hlt
      (fun n hn ih => by
        have hdn_σ := hd_in_σ n hn
        have hdnM : app (iterOrdSeq (app p t₀) δstar) n ∈ vRank H := hTH _ hσM _ hdn_σ
        have hfdnM : app f (app (iterOrdSeq (app p t₀) δstar) n) ∈ vRank H :=
          hTH _ hσM _ (hf.app hdn_σ)
        have hstep := (elem_mem_iff_233 cH er₀ hdnM hfdnM).mp ih
        rwa [← hds n hn, ← hf_shift n hn] at hstep)

/-- **Theorem 6 (`Wave 123 Gen-233`, `⊢ False`)**:
Refutes ANY `r₀`-fixed strictly `∈`-increasing function `f ∈ vRank H` (`IsFun f σ_O σ_O`,
`app r₀ f = f`) that fixes `app dSeq m` while strictly moving `app dSeq n`
for any `m, n ∈ omega V`. -/
theorem no_1extendible_intI3_with_r0_fixed_strictly_inc_fn_splitting_dSeq_fixpoints
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ (t₀ x₀ δstar : V),
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ∀ f m n, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
        (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
        m ∈ omega V → n ∈ omega V →
        app f (app dSeq m) = app dSeq m →
        app dSeq n ∈ app f (app dSeq n) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hd_in_σ, hds⟩ :=
    oneExtendible_w123c_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f m n hfM hf hffix hinc hm hn hfix_m hmov_n => ?_⟩
  have hf_shift : ∀ k, k ∈ omega V →
      app f (app (iterOrdSeq (app p t₀) δstar) (succ k)) =
      app (app p t₀) (app f (app (iterOrdSeq (app p t₀) δstar) k)) := fun k hk => by
    have hdk_σ := hd_in_σ k hk
    have hdkM : app (iterOrdSeq (app p t₀) δstar) k ∈ vRank H := hTH _ hσM _ hdk_σ
    have hfdkM : app f (app (iterOrdSeq (app p t₀) δstar) k) ∈ vRank H :=
      hTH _ hσM _ (hf.app hdk_σ)
    have h := elem_app_eq_233 cH er₀ hfM hdkM hfdkM
      (hf.op_mem.mpr ⟨hdk_σ, rfl⟩)
      (fun z _ hz => (hf.op_mem.mp hz).2)
    rwa [hffix, ← hds k hk] at h
  rcases strictly_inc_ord_fn_dominates_id_233 oσ hf hinc _ (hd_in_σ ∅ empty_mem_omega) with heq | hlt
  · have hall := omega_induction
      (fun k => app f (app (iterOrdSeq (app p t₀) δstar) k) =
                app (iterOrdSeq (app p t₀) δstar) k)
      (by definable) heq.symm
      (fun k hk ih => by rw [hf_shift k hk, ih, ← hds k hk])
    have hn_eq := hall n hn
    rw [hn_eq] at hmov_n
    exact mem_not_self _ hmov_n
  · have hall := omega_induction
      (fun k => app (iterOrdSeq (app p t₀) δstar) k ∈
                app f (app (iterOrdSeq (app p t₀) δstar) k))
      (by definable) hlt
      (fun k hk ih => by
        have hdk_σ := hd_in_σ k hk
        have hdkM : app (iterOrdSeq (app p t₀) δstar) k ∈ vRank H := hTH _ hσM _ hdk_σ
        have hfdkM : app f (app (iterOrdSeq (app p t₀) δstar) k) ∈ vRank H :=
          hTH _ hσM _ (hf.app hdk_σ)
        have hstep := (elem_mem_iff_233 cH er₀ hdkM hfdkM).mp ih
        rwa [← hds k hk, ← hf_shift k hk] at hstep)
    have hm_lt := hall m hm
    rw [hfix_m] at hm_lt
    exact mem_not_self _ hm_lt

end OneExtendibleTRSigmaOOrderTypeAndCofinalEmbeddingCliff

/-! ## Section 3: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_strictly_inc_fn_on_sigmaO_dominates_identity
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
        ∀ f, IsFun f σ_O σ_O →
          (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
          ∀ α, α ∈ σ_O → α = app f α ∨ α ∈ app f α :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_strictly_inc_fn_on_sigmaO_dominates_identity
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_strictly_inc_fn_on_sigmaO_regressive_at_dSeq0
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
        ∀ f, IsFun f σ_O σ_O →
          (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
          app f (app dSeq ∅) ∈ app dSeq ∅ → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_strictly_inc_fn_on_sigmaO_regressive_at_dSeq0
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_strictly_inc_fn_on_sigmaO_is_cofinal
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
        ∀ f, IsFun f σ_O σ_O →
          (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
          ∀ n, n ∈ omega V →
            ∃ α, α ∈ σ_O ∧ (app dSeq n = app f α ∨ app dSeq n ∈ app f α) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_strictly_inc_fn_on_sigmaO_is_cofinal
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_strictly_inc_fn_on_sigmaO_bounded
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
        ∀ f, IsFun f σ_O σ_O →
          (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
          (∃ n, n ∈ omega V ∧ ∀ α, α ∈ σ_O → app f α ∈ app dSeq n) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_strictly_inc_fn_on_sigmaO_bounded
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_strictly_inc_fn_on_sigmaO_dSeq_fixpoint_dichotomy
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
          (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
          (∀ n, n ∈ omega V → app f (app dSeq n) = app dSeq n) ∨
          (∀ n, n ∈ omega V → app dSeq n ∈ app f (app dSeq n)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_strictly_inc_fn_on_sigmaO_dSeq_fixpoint_dichotomy
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_strictly_inc_fn_splitting_dSeq_fixpoints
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
        ∀ f m n, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
          (∀ α β, α ∈ σ_O → β ∈ σ_O → α ∈ β → app f α ∈ app f β) →
          m ∈ omega V → n ∈ omega V →
          app f (app dSeq m) = app dSeq m →
          app dSeq n ∈ app f (app dSeq n) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_strictly_inc_fn_splitting_dSeq_fixpoints
      oκ oH ep cp hq cqc hcκ

end
end Bk
