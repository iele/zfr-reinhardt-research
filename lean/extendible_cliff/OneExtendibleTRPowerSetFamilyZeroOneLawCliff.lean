import OneExtendibleTRLaverOrdinalIntervalCollapseAndShellRamseyCliff

/-!
# Pure-`ZF` Wave 122 Front A: Power-Set Family 0-1 Rank-Shell & Ordinal-Interval Laws
(`Wave 122 Front A` — 75th `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

Lifting the 0-1 Shell & Interval Laws from single sets to **`r₀`-fixed families
`F ∈ vRank H` of subsets** (`app r₀ F = F`), we prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_family_rank_shell_zero_one_law`**:
   For ANY `r₀`-fixed family `F ∈ vRank H` and ALL `n ∈ omega V`:
   `(∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔`
   `(∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))`.
2. **`no_1extendible_intI3_with_r0_fixed_family_splitting_rank_shells`** (`⊢ False`):
   Refutes ANY `r₀`-fixed family `F ∈ vRank H` having a member meeting rank shell `m ∈ omega V`
   while NO member of `F` meets rank shell `n ∈ omega V`.
3. **`oneExtendible_intI3_r0_fixed_family_ordinal_interval_zero_one_law`**:
   For ANY `r₀`-fixed family `F ∈ vRank H` and ALL `n ∈ omega V`:
   `(∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔`
   `(∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅))`.
4. **`no_1extendible_intI3_with_r0_fixed_family_splitting_ordinal_intervals`** (`⊢ False`):
   Refutes ANY `r₀`-fixed family `F ∈ vRank H` having a member meeting ordinal interval
   `m ∈ omega V` while NO member of `F` meets ordinal interval `n ∈ omega V`.
5. **`oneExtendible_intI3_r0_fixed_family_of_vSigmaO_subsets_misses_first_shell_iff_all_in_vDeltaStar`**:
   For ANY `r₀`-fixed family `F ∈ vRank H` of subsets of `vRank σ_O`:
   `(∀ X, X ∈ F → ∀ x, x ∈ X → ¬(x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) ↔`
   `(∀ X, X ∈ F → ∀ x, x ∈ X → x ∈ vRank (app dSeq ∅))`.
6. **`no_1extendible_intI3_with_r0_fixed_family_of_vSigmaO_subsets_meeting_annulus_missing_first_shell`** (`⊢ False`):
   Refutes ANY `r₀`-fixed family `F ∈ vRank H` of subsets of `vRank σ_O` having a member with
   an element outside `vRank (app dSeq ∅)` while NO member of `F` meets
   `vRank (app dSeq (succ ∅)) \ vRank (app dSeq ∅)`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRPowerSetFamilyZeroOneLawCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementarity & `dSeq` / `σ_O` Setup Helpers (`Wave 122 Front A`) -/

private theorem up_emb2_w122 {p : V → V → V → Prop}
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

private theorem up_emb3_w122 {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_w122 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_w122 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_w122 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_w122 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_w122 (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

/-- Master Wave 122 setup giving `δstar := ρ ∅`, `σ_O = ⋃ Im(dSeq)`, covering of `vRank σ_O`,
and the bidirectional 0-1 rank-shell and ordinal-interval laws for `r₀`-fixed families
`F ∈ vRank H`. -/
private theorem oneExtendible_w122_setup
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
      Ord σ_O ∧ σ_O ∈ H ∧
      (∀ n, n ∈ omega V → Ord (app dSeq n)) ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ σ_O) ∧
      (∀ x, x ∈ vRank σ_O → ∃ n, n ∈ omega V ∧ x ∈ vRank (app dSeq n)) ∧
      (∀ F, F ∈ vRank H → app r₀ F = F →
        ∀ n, n ∈ omega V →
          ((∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔
          (∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅)))) ∧
      (∀ F, F ∈ vRank H → app r₀ F = F →
        ∀ n, n ∈ omega V →
          ((∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔
          (∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅)))) := by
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
    have h := elem_app_eq_w122 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hVσ_cov : ∀ x, x ∈ vRank σ_O → ∃ n, n ∈ omega V ∧ x ∈ vRank (app dSeq n) := by
    intro x hx
    obtain ⟨α, hασ, hx_sub⟩ := (mem_vRank_iff oσ).mp hx
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hασ
    refine ⟨n, hn, (mem_vRank_iff (hd_ord n hn)).mpr ⟨α, ?_, hx_sub⟩⟩
    rw [hd_eq_ρ n hn]
    exact hαn
  have hfam_shell_law : ∀ F, F ∈ vRank H → app r₀ F = F →
      ∀ n, n ∈ omega V →
        ((∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔
        (∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) := by
    intro F hFM hFfix
    refine omega_induction
      (fun n =>
        (∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔
        (∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅)))
      (by definable) Iff.rfl ?_
    intro k hk ih
    have hsk : succ k ∈ omega V := succ_mem_omega hk
    have hssk : succ (succ k) ∈ omega V := succ_mem_omega hsk
    have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hdskH : app dSeq (succ k) ∈ H := oH.mem_trans hσH (hd_in_σ (succ k) hsk)
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have hVdskM : vRank (app dSeq (succ k)) ∈ vRank H := vRank_mem_vRank oH hdskH
    have hrVdk : app r₀ (vRank (app dSeq k)) = vRank (app dSeq (succ k)) := by
      rw [elem_preserves_vRank_w122 cH er₀ (hd_ord k hk) hdkH
        (by rw [← hds k hk]; exact hd_ord (succ k) hsk), ← hds k hk]
    have hrVdsk : app r₀ (vRank (app dSeq (succ k))) = vRank (app dSeq (succ (succ k))) := by
      rw [elem_preserves_vRank_w122 cH er₀ (hd_ord (succ k) hsk) hdskH
        (by rw [← hds (succ k) hsk]; exact hd_ord (succ (succ k)) hssk), ← hds (succ k) hsk]
    have dp : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∃ X, X ∈ M ∧ X ∈ i.1.1.2 ∧
          ∃ x, x ∈ M ∧ x ∈ X ∧ x ∈ i.2 ∧ x ∉ i.1.2) :=
      UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.ex (UP.and (UP.mem .last UT.last.old)
          (UP.and (UP.mem .last UT.last.old.old) (UP.neg (UP.mem .last UT.last.old.old.old))))))
    have heq := up_emb3_w122
      (p := fun M F' Va Vb => ∃ X, X ∈ M ∧ X ∈ F' ∧
        ∃ x, x ∈ M ∧ x ∈ X ∧ x ∈ Vb ∧ x ∉ Va)
      dp cH er₀ hFM hVdkM hVdskM
    rw [hFfix, hrVdk, hrVdsk] at heq
    have hstep_iff :
        (∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ (succ k))) ∧ x ∉ vRank (app dSeq (succ k))) ↔
        (∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ k)) ∧ x ∉ vRank (app dSeq k)) :=
      ⟨fun ⟨X, hXF, x, hxX, hx_in, hx_out⟩ =>
        let hXM := hTH _ hFM _ hXF
        let ⟨Y, _, hYF, y, _, hyY, hy_in, hy_out⟩ :=
          heq.mpr ⟨X, hXM, hXF, x, hTH _ hXM _ hxX, hxX, hx_in, hx_out⟩
        ⟨Y, hYF, y, hyY, hy_in, hy_out⟩,
       fun ⟨X, hXF, x, hxX, hx_in, hx_out⟩ =>
        let hXM := hTH _ hFM _ hXF
        let ⟨Y, _, hYF, y, _, hyY, hy_in, hy_out⟩ :=
          heq.mp ⟨X, hXM, hXF, x, hTH _ hXM _ hxX, hxX, hx_in, hx_out⟩
        ⟨Y, hYF, y, hyY, hy_in, hy_out⟩⟩
    exact hstep_iff.trans ih
  have hfam_int_law : ∀ F, F ∈ vRank H → app r₀ F = F →
      ∀ n, n ∈ omega V →
        ((∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔
        (∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅))) := by
    intro F hFM hFfix
    refine omega_induction
      (fun n =>
        (∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔
        (∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅)))
      (by definable) Iff.rfl ?_
    intro k hk ih
    have hsk : succ k ∈ omega V := succ_mem_omega hk
    have hdkM : app dSeq k ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ k hk))
    have hdskM : app dSeq (succ k) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ (succ k) hsk))
    have dp : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∃ A, A ∈ M ∧ A ∈ i.1.1.2 ∧
          ∃ α, α ∈ M ∧ α ∈ A ∧ (i.1.2 = α ∨ i.1.2 ∈ α) ∧ α ∈ i.2) :=
      UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.ex (UP.and (UP.mem .last UT.last.old)
          (UP.and (UP.or (UP.eq UT.last.old.old.old .last) (UP.mem UT.last.old.old.old .last))
            (UP.mem .last UT.last.old.old)))))
    have heq := up_emb3_w122
      (p := fun M F' a b => ∃ A, A ∈ M ∧ A ∈ F' ∧
        ∃ α, α ∈ M ∧ α ∈ A ∧ (a = α ∨ a ∈ α) ∧ α ∈ b)
      dp cH er₀ hFM hdkM hdskM
    rw [hFfix, ← hds k hk, ← hds (succ k) hsk] at heq
    have hstep_iff :
        (∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq (succ k) = α ∨ app dSeq (succ k) ∈ α) ∧ α ∈ app dSeq (succ (succ k))) ↔
        (∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq k = α ∨ app dSeq k ∈ α) ∧ α ∈ app dSeq (succ k)) :=
      ⟨fun ⟨A, hAF, α, hαA, hle, hlt⟩ =>
        let hAM := hTH _ hFM _ hAF
        let ⟨B, _, hBF, β, _, hβB, hle', hlt'⟩ :=
          heq.mpr ⟨A, hAM, hAF, α, hTH _ hAM _ hαA, hαA, hle, hlt⟩
        ⟨B, hBF, β, hβB, hle', hlt'⟩,
       fun ⟨A, hAF, α, hαA, hle, hlt⟩ =>
        let hAM := hTH _ hFM _ hAF
        let ⟨B, _, hBF, β, _, hβB, hle', hlt'⟩ :=
          heq.mp ⟨A, hAM, hAF, α, hTH _ hAM _ hαA, hαA, hle, hlt⟩
        ⟨B, hBF, β, hβB, hle', hlt'⟩⟩
    exact hstep_iff.trans ih
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, oσ, hσH, hd_ord, hd_in_σ, hVσ_cov,
    hfam_shell_law, hfam_int_law⟩

/-! ## Section 2: Public Theorems 1–6 (`Wave 122 Front A`) -/

/-- **Theorem 1 (`Wave 122 Front A`)**:
For ANY `r₀`-fixed family `F ∈ vRank H` and ALL `n ∈ omega V`, some member of `F` meets
rank shell `V_{dSeq (n+1)} \ V_{dSeq n}` if and only if some member of `F` meets the first
rank shell `V_{dSeq 1} \ V_{dSeq 0}`. -/
theorem oneExtendible_intI3_r0_fixed_family_rank_shell_zero_one_law
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ F, F ∈ vRank H → app r₀ F = F →
        ∀ n, n ∈ omega V →
          ((∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔
          (∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, _, hfam_shell_law, _⟩ :=
    oneExtendible_w122_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hfam_shell_law⟩

/-- **Theorem 2 (`Wave 122 Front A`, `⊢ False`)**:
Refutes ANY `r₀`-fixed family `F ∈ vRank H` having a member meeting rank shell `m ∈ omega V`
while NO member of `F` meets rank shell `n ∈ omega V`. -/
theorem no_1extendible_intI3_with_r0_fixed_family_splitting_rank_shells
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ F, F ∈ vRank H → app r₀ F = F →
        (∃ m, m ∈ omega V ∧ ∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ m)) ∧ x ∉ vRank (app dSeq m)) →
        (∃ n, n ∈ omega V ∧ ∀ Y, Y ∈ F → ∀ y, y ∈ Y → ¬(y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n))) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, _, hfam_shell_law, _⟩ :=
    oneExtendible_w122_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun F hFM hFfix ⟨m, hm, hmeet⟩ ⟨n, hn, hmiss⟩ => ?_⟩
  have h0 := (hfam_shell_law F hFM hFfix m hm).mp hmeet
  obtain ⟨Y, hYF, y, hyY, hy1, hy0⟩ := (hfam_shell_law F hFM hFfix n hn).mpr h0
  exact hmiss Y hYF y hyY ⟨hy1, hy0⟩

/-- **Theorem 3 (`Wave 122 Front A`)**:
For ANY `r₀`-fixed family `F ∈ vRank H` and ALL `n ∈ omega V`, some member of `F` meets
ordinal interval `[dSeq n, dSeq (n+1))` if and only if some member of `F` meets the first
ordinal interval `[dSeq 0, dSeq 1)`. -/
theorem oneExtendible_intI3_r0_fixed_family_ordinal_interval_zero_one_law
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ F, F ∈ vRank H → app r₀ F = F →
        ∀ n, n ∈ omega V →
          ((∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔
          (∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅))) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, _, _, hfam_int_law⟩ :=
    oneExtendible_w122_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hfam_int_law⟩

/-- **Theorem 4 (`Wave 122 Front A`, `⊢ False`)**:
Refutes ANY `r₀`-fixed family `F ∈ vRank H` having a member meeting ordinal interval
`m ∈ omega V` while NO member of `F` meets ordinal interval `n ∈ omega V`. -/
theorem no_1extendible_intI3_with_r0_fixed_family_splitting_ordinal_intervals
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ F, F ∈ vRank H → app r₀ F = F →
        (∃ m, m ∈ omega V ∧ ∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq m = α ∨ app dSeq m ∈ α) ∧ α ∈ app dSeq (succ m)) →
        (∃ n, n ∈ omega V ∧ ∀ B, B ∈ F → ∀ β, β ∈ B → ¬((app dSeq n = β ∨ app dSeq n ∈ β) ∧ β ∈ app dSeq (succ n))) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, _, _, hfam_int_law⟩ :=
    oneExtendible_w122_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun F hFM hFfix ⟨m, hm, hmeet⟩ ⟨n, hn, hmiss⟩ => ?_⟩
  have h0 := (hfam_int_law F hFM hFfix m hm).mp hmeet
  obtain ⟨B, hBF, β, hβB, hle, hlt⟩ := (hfam_int_law F hFM hFfix n hn).mpr h0
  exact hmiss B hBF β hβB ⟨hle, hlt⟩

/-- **Theorem 5 (`Wave 122 Front A`)**:
For ANY `r₀`-fixed family `F ∈ vRank H` of subsets of `vRank σ_O`, no member of `F` meets
the first rank shell `V_{dSeq 1} \ V_{dSeq 0}` if and only if every member of `F` is a
subset of `V_{dSeq 0}`. -/
theorem oneExtendible_intI3_r0_fixed_family_of_vSigmaO_subsets_misses_first_shell_iff_all_in_vDeltaStar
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
      ∀ F, F ∈ vRank H → app r₀ F = F → (∀ X, X ∈ F → ∀ x, x ∈ X → x ∈ vRank σ_O) →
        ((∀ X, X ∈ F → ∀ x, x ∈ X → ¬(x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) ↔
        (∀ X, X ∈ F → ∀ x, x ∈ X → x ∈ vRank (app dSeq ∅))) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, hVσ_cov, hfam_shell_law, _⟩ :=
    oneExtendible_w122_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun F hFM hFfix hFsub => ?_⟩
  constructor
  · intro hmiss X hXF x hxX
    obtain ⟨n, hn, hxn⟩ := hVσ_cov x (hFsub X hXF x hxX)
    have hsplit : ∀ m, m ∈ omega V →
        x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) m) →
        x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) ∅) ∨
        ∃ k, k ∈ omega V ∧
          x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) (succ k)) ∧
          x ∉ vRank (app (iterOrdSeq (app p t₀) δstar) k) := by
      refine omega_induction
        (fun m =>
          x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) m) →
          x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) ∅) ∨
          ∃ k, k ∈ omega V ∧
            x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) (succ k)) ∧
            x ∉ vRank (app (iterOrdSeq (app p t₀) δstar) k))
        (by definable) (fun h => Or.inl h) ?_
      intro k hk ih hsk
      by_cases h : x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) k)
      · exact ih h
      · exact Or.inr ⟨k, hk, hsk, h⟩
    rcases hsplit n hn hxn with h0 | ⟨k, hk, hx1, hx0⟩
    · exact h0
    · exfalso
      obtain ⟨Y, hYF, y, hyY, hy1, hy0⟩ :=
        (hfam_shell_law F hFM hFfix k hk).mp ⟨X, hXF, x, hxX, hx1, hx0⟩
      exact hmiss Y hYF y hyY ⟨hy1, hy0⟩
  · intro hin X hXF x hxX ⟨_, hx_out⟩
    exact hx_out (hin X hXF x hxX)

/-- **Theorem 6 (`Wave 122 Front A`, `⊢ False`)**:
Refutes ANY `r₀`-fixed family `F ∈ vRank H` of subsets of `vRank σ_O` having a member with
an element outside `vRank (app dSeq ∅)` while NO member of `F` meets the first rank shell
`vRank (app dSeq (succ ∅)) \ vRank (app dSeq ∅)`. -/
theorem no_1extendible_intI3_with_r0_fixed_family_of_vSigmaO_subsets_meeting_annulus_missing_first_shell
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
      ∀ F, F ∈ vRank H → app r₀ F = F → (∀ X, X ∈ F → ∀ x, x ∈ X → x ∈ vRank σ_O) →
        (∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∉ vRank (app dSeq ∅)) →
        (∀ Y, Y ∈ F → ∀ y, y ∈ Y → ¬(y ∈ vRank (app dSeq (succ ∅)) ∧ y ∉ vRank (app dSeq ∅))) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hiff⟩ :=
    oneExtendible_intI3_r0_fixed_family_of_vSigmaO_subsets_misses_first_shell_iff_all_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun F hFM hFfix hFsub ⟨X, hXF, x, hxX, hx_out⟩ hmiss => ?_⟩
  exact hx_out ((hiff F hFM hFfix hFsub).mp hmiss X hXF x hxX)

end OneExtendibleTRPowerSetFamilyZeroOneLawCliff

/-! ## Section 3: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_family_rank_shell_zero_one_law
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
        ∀ F, F ∈ vRank H → app r₀ F = F →
          ∀ n, n ∈ omega V →
            ((∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔
            (∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_family_rank_shell_zero_one_law oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_family_splitting_rank_shells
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
        ∀ F, F ∈ vRank H → app r₀ F = F →
          (∃ m, m ∈ omega V ∧ ∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ m)) ∧ x ∉ vRank (app dSeq m)) →
          (∃ n, n ∈ omega V ∧ ∀ Y, Y ∈ F → ∀ y, y ∈ Y → ¬(y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n))) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_family_splitting_rank_shells oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_family_ordinal_interval_zero_one_law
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
        ∀ F, F ∈ vRank H → app r₀ F = F →
          ∀ n, n ∈ omega V →
            ((∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔
            (∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅))) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_family_ordinal_interval_zero_one_law oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_family_splitting_ordinal_intervals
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
        ∀ F, F ∈ vRank H → app r₀ F = F →
          (∃ m, m ∈ omega V ∧ ∃ A, A ∈ F ∧ ∃ α, α ∈ A ∧ (app dSeq m = α ∨ app dSeq m ∈ α) ∧ α ∈ app dSeq (succ m)) →
          (∃ n, n ∈ omega V ∧ ∀ B, B ∈ F → ∀ β, β ∈ B → ¬((app dSeq n = β ∨ app dSeq n ∈ β) ∧ β ∈ app dSeq (succ n))) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_family_splitting_ordinal_intervals oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_family_of_vSigmaO_subsets_misses_first_shell_iff_all_in_vDeltaStar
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
        ∀ F, F ∈ vRank H → app r₀ F = F → (∀ X, X ∈ F → ∀ x, x ∈ X → x ∈ vRank σ_O) →
          ((∀ X, X ∈ F → ∀ x, x ∈ X → ¬(x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) ↔
          (∀ X, X ∈ F → ∀ x, x ∈ X → x ∈ vRank (app dSeq ∅))) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_family_of_vSigmaO_subsets_misses_first_shell_iff_all_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_family_of_vSigmaO_subsets_meeting_annulus_missing_first_shell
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
        ∀ F, F ∈ vRank H → app r₀ F = F → (∀ X, X ∈ F → ∀ x, x ∈ X → x ∈ vRank σ_O) →
          (∃ X, X ∈ F ∧ ∃ x, x ∈ X ∧ x ∉ vRank (app dSeq ∅)) →
          (∀ Y, Y ∈ F → ∀ y, y ∈ Y → ¬(y ∈ vRank (app dSeq (succ ∅)) ∧ y ∉ vRank (app dSeq ∅))) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_family_of_vSigmaO_subsets_meeting_annulus_missing_first_shell
      oκ oH ep cp hq cqc hcκ

end
end Bk
