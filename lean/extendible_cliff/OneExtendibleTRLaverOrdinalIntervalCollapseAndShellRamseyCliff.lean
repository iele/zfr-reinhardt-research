import OneExtendibleTRLaverBidirectionalShellZeroOneLawCliff

/-!
# Pure-`ZF` Wave 120: Ordinal-Interval Collapse Equivalence & Prime-Filter / Ramsey Bipartition Dichotomy
(`Wave 120 Gen-230`, `Track LVIII` — 71st `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

Building on Wave 119's Complete Bidirectional 0-1 Rank-Shell & Ordinal-Interval Laws,
we prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_subset_of_sigmaO_misses_first_interval_iff_in_deltaStar`**:
   For ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O`:
   `(∀ α, α ∈ A → ¬((app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅))) ↔`
   `(∀ α, α ∈ A → α ∈ app dSeq ∅)`.
2. **`no_1extendible_intI3_with_r0_fixed_subset_of_sigmaO_meeting_annulus_missing_first_interval`** (`⊢ False`):
   Refutes ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O` containing an ordinal `α` with
   `app dSeq ∅ = α ∨ app dSeq ∅ ∈ α` while being disjoint from `[dSeq ∅, dSeq 1)`.
3. **`oneExtendible_intI3_r0_fixed_bipartition_of_vSigmaO_annulus_shell_ramsey_dichotomy`**:
   For ANY pair of `r₀`-fixed sets `X, Y ∈ vRank H` covering the rank annulus
   `V_{σ_O} \ V_{δ*}`, either `X` meets every rank shell `n ∈ omega V` or `Y` meets every
   rank shell `n ∈ omega V`.
4. **`no_1extendible_intI3_with_r0_fixed_bipartition_of_vSigmaO_annulus_both_missing_shells`** (`⊢ False`):
   Refutes ANY pair of `r₀`-fixed sets `X, Y ∈ vRank H` covering `V_{σ_O} \ V_{δ*}` where
   `X` misses some rank shell `m ∈ omega V` and `Y` misses some rank shell `n ∈ omega V`.
5. **`oneExtendible_intI3_r0_fixed_bipartition_of_sigmaO_tail_interval_ramsey_dichotomy`**:
   For ANY pair of `r₀`-fixed sets `A, B ∈ vRank H` covering `[δ*, σ_O)`, either `A` meets
   every ordinal interval `[dSeq n, dSeq (n+1))` or `B` meets every ordinal interval
   `[dSeq n, dSeq (n+1))`.
6. **`no_1extendible_intI3_with_r0_fixed_bipartition_of_sigmaO_tail_both_missing_intervals`** (`⊢ False`):
   Refutes ANY pair of `r₀`-fixed sets `A, B ∈ vRank H` covering `[δ*, σ_O)` where `A` misses
   some ordinal interval `m ∈ omega V` and `B` misses some ordinal interval `n ∈ omega V`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRLaverOrdinalIntervalCollapseAndShellRamseyCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Minimal `dSeq` / `σ_O` Setup Helper (`Wave 120 Gen-230`) -/

private theorem up_emb2_230 {p : V → V → V → Prop}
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

private theorem up_emb3_230 {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_230 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_230 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_230 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_230 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_230 (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

private theorem ord_not_mem_vRank_self_230 {α : V} (oα : Ord α) : α ∉ vRank α := by
  intro h
  let S := sep (succ α) (fun γ => γ ∈ vRank γ)
  have hSne : S ≠ ∅ := fun he =>
    not_mem_empty α (he ▸ (mem_sep (by definable)).mpr ⟨self_mem_succ α, h⟩)
  obtain ⟨m, hmS, hmin⟩ := foundation hSne
  obtain ⟨hm_le, hm_self⟩ := (mem_sep (by definable)).mp hmS
  have om : Ord m := oα.succ.mem hm_le
  obtain ⟨β, hβm, hm_sub⟩ := (mem_vRank_iff om).mp hm_self
  have hβ_le : β ∈ succ α := oα.succ.1 m hm_le β hβm
  exact hmin β hβm ((mem_sep (by definable)).mpr ⟨hβ_le, hm_sub β hβm⟩)

/-- Master Wave 120 setup giving `δstar := ρ ∅`, `σ_O = ⋃ Im(dSeq)`, strict ascent of `dSeq`,
and the bidirectional 0-1 rank-shell and ordinal-interval laws. -/
private theorem oneExtendible_w120_setup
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
      (∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n)) ∧
      (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n) ∧
      (∀ X, X ∈ vRank H → app r₀ X = X →
        ∀ n, n ∈ omega V →
          ((∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔
          (∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅)))) ∧
      (∀ A, A ∈ vRank H → app r₀ A = A →
        ∀ n, n ∈ omega V →
          ((∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔
          (∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅)))) := by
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
    have h := elem_app_eq_230 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩
  have hshell_law : ∀ X, X ∈ vRank H → app r₀ X = X →
      ∀ n, n ∈ omega V →
        ((∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔
        (∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) := by
    intro X hXM hXfix
    refine omega_induction
      (fun n =>
        (∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔
        (∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅)))
      (by definable) Iff.rfl ?_
    intro k hk ih
    have hsk : succ k ∈ omega V := succ_mem_omega hk
    have hssk : succ (succ k) ∈ omega V := succ_mem_omega hsk
    have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hdskH : app dSeq (succ k) ∈ H := oH.mem_trans hσH (hd_in_σ (succ k) hsk)
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have hVdskM : vRank (app dSeq (succ k)) ∈ vRank H := vRank_mem_vRank oH hdskH
    have hrVdk : app r₀ (vRank (app dSeq k)) = vRank (app dSeq (succ k)) := by
      rw [elem_preserves_vRank_230 cH er₀ (hd_ord k hk) hdkH
        (by rw [← hds k hk]; exact hd_ord (succ k) hsk), ← hds k hk]
    have hrVdsk : app r₀ (vRank (app dSeq (succ k))) = vRank (app dSeq (succ (succ k))) := by
      rw [elem_preserves_vRank_230 cH er₀ (hd_ord (succ k) hsk) hdskH
        (by rw [← hds (succ k) hsk]; exact hd_ord (succ (succ k)) hssk), ← hds (succ k) hsk]
    have dp : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∃ x, x ∈ M ∧ x ∈ i.1.1.2 ∧ x ∈ i.2 ∧ x ∉ i.1.2) :=
      UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.and (UP.mem .last UT.last.old) (UP.neg (UP.mem .last UT.last.old.old))))
    have heq := up_emb3_230
      (p := fun M X' Va Vb => ∃ x, x ∈ M ∧ x ∈ X' ∧ x ∈ Vb ∧ x ∉ Va)
      dp cH er₀ hXM hVdkM hVdskM
    rw [hXfix, hrVdk, hrVdsk] at heq
    have hstep_iff :
        (∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ (succ k))) ∧ x ∉ vRank (app dSeq (succ k))) ↔
        (∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ k)) ∧ x ∉ vRank (app dSeq k)) :=
      ⟨fun ⟨x, hxX, hx_in, hx_out⟩ =>
        let ⟨y, _, hyX, hy_in, hy_out⟩ := heq.mpr ⟨x, hTH _ hXM _ hxX, hxX, hx_in, hx_out⟩
        ⟨y, hyX, hy_in, hy_out⟩,
       fun ⟨x, hxX, hx_in, hx_out⟩ =>
        let ⟨y, _, hyX, hy_in, hy_out⟩ := heq.mp ⟨x, hTH _ hXM _ hxX, hxX, hx_in, hx_out⟩
        ⟨y, hyX, hy_in, hy_out⟩⟩
    exact hstep_iff.trans ih
  have hint_law : ∀ A, A ∈ vRank H → app r₀ A = A →
      ∀ n, n ∈ omega V →
        ((∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔
        (∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅))) := by
    intro A hAM hAfix
    refine omega_induction
      (fun n =>
        (∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔
        (∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅)))
      (by definable) Iff.rfl ?_
    intro k hk ih
    have hsk : succ k ∈ omega V := succ_mem_omega hk
    have hdkM : app dSeq k ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ k hk))
    have hdskM : app dSeq (succ k) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ (succ k) hsk))
    have dp : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∃ α, α ∈ M ∧ α ∈ i.1.1.2 ∧ (i.1.2 = α ∨ i.1.2 ∈ α) ∧ α ∈ i.2) :=
      UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.and (UP.or (UP.eq UT.last.old.old .last) (UP.mem UT.last.old.old .last))
          (UP.mem .last UT.last.old)))
    have heq := up_emb3_230
      (p := fun M A' a b => ∃ α, α ∈ M ∧ α ∈ A' ∧ (a = α ∨ a ∈ α) ∧ α ∈ b)
      dp cH er₀ hAM hdkM hdskM
    rw [hAfix, ← hds k hk, ← hds (succ k) hsk] at heq
    have hstep_iff :
        (∃ α, α ∈ A ∧ (app dSeq (succ k) = α ∨ app dSeq (succ k) ∈ α) ∧ α ∈ app dSeq (succ (succ k))) ↔
        (∃ α, α ∈ A ∧ (app dSeq k = α ∨ app dSeq k ∈ α) ∧ α ∈ app dSeq (succ k)) :=
      ⟨fun ⟨α, hαA, hle, hlt⟩ =>
        let ⟨β, _, hβA, hle', hlt'⟩ := heq.mpr ⟨α, hTH _ hAM _ hαA, hαA, hle, hlt⟩
        ⟨β, hβA, hle', hlt'⟩,
       fun ⟨α, hαA, hle, hlt⟩ =>
        let ⟨β, _, hβA, hle', hlt'⟩ := heq.mp ⟨α, hTH _ hAM _ hαA, hαA, hle, hlt⟩
        ⟨β, hβA, hle', hlt'⟩⟩
    exact hstep_iff.trans ih
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, oσ, hσH, hd_ord, hd_in_σ, hd_asc, hσ_cov,
    hshell_law, hint_law⟩

/-! ## Section 2: Public Theorems 1–6 (`Wave 120 Gen-230`) -/

/-- **Theorem 1 (`Wave 120 Gen-230`)**:
For ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O`, `A` misses the first ordinal interval
`[dSeq ∅, dSeq 1)` if and only if `A ⊆ app dSeq ∅`. -/
theorem oneExtendible_intI3_r0_fixed_subset_of_sigmaO_misses_first_interval_iff_in_deltaStar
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
      ∀ A, A ∈ vRank H → app r₀ A = A → (∀ γ, γ ∈ A → γ ∈ σ_O) →
        ((∀ α, α ∈ A → ¬((app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅))) ↔
        (∀ α, α ∈ A → α ∈ app dSeq ∅)) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, oσ, _, hd_ord, _, _, hσ_cov, _, hint_law⟩ :=
    oneExtendible_w120_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun A hAM hAfix hAsub => ?_⟩
  constructor
  · intro hmiss α hαA
    have hασ : α ∈ un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))) :=
      hAsub α hαA
    have oα : Ord α := oσ.mem hασ
    obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
    have hsplit : ∀ m, m ∈ omega V →
        α ∈ app (iterOrdSeq (app p t₀) δstar) m →
        α ∈ app (iterOrdSeq (app p t₀) δstar) ∅ ∨
        ∃ k, k ∈ omega V ∧
          (app (iterOrdSeq (app p t₀) δstar) k = α ∨ app (iterOrdSeq (app p t₀) δstar) k ∈ α) ∧
          α ∈ app (iterOrdSeq (app p t₀) δstar) (succ k) := by
      refine omega_induction
        (fun m =>
          α ∈ app (iterOrdSeq (app p t₀) δstar) m →
          α ∈ app (iterOrdSeq (app p t₀) δstar) ∅ ∨
          ∃ k, k ∈ omega V ∧
            (app (iterOrdSeq (app p t₀) δstar) k = α ∨ app (iterOrdSeq (app p t₀) δstar) k ∈ α) ∧
            α ∈ app (iterOrdSeq (app p t₀) δstar) (succ k))
        (by definable) (fun h => Or.inl h) ?_
      intro k hk ih hsk
      rcases (hd_ord k hk).trichotomy oα with hlt | heq | hgt
      · exact Or.inr ⟨k, hk, Or.inr hlt, hsk⟩
      · exact Or.inr ⟨k, hk, Or.inl heq, hsk⟩
      · exact ih hgt
    rcases hsplit n hn hαn with h0 | ⟨k, hk, hle, hlt⟩
    · exact h0
    · exfalso
      obtain ⟨β, hβA, hle', hlt'⟩ := (hint_law A hAM hAfix k hk).mp ⟨α, hαA, hle, hlt⟩
      exact hmiss β hβA ⟨hle', hlt'⟩
  · intro hin α hαA ⟨hle, _⟩
    have hα0 : α ∈ app (iterOrdSeq (app p t₀) δstar) ∅ := hin α hαA
    rcases hle with heq | hlt
    · exact mem_not_self _ (heq ▸ hα0)
    · exact mem_not_self _ ((hd_ord ∅ empty_mem_omega).1 α hα0 _ hlt)

/-- **Theorem 2 (`Wave 120 Gen-230`, `⊢ False`)**:
Refutes ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O` containing ANY ordinal `α` with
`app dSeq ∅ = α ∨ app dSeq ∅ ∈ α` while being disjoint from `[dSeq ∅, dSeq 1)`. -/
theorem no_1extendible_intI3_with_r0_fixed_subset_of_sigmaO_meeting_annulus_missing_first_interval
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
      ∀ A, A ∈ vRank H → app r₀ A = A → (∀ γ, γ ∈ A → γ ∈ σ_O) →
        (∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α)) →
        (∀ β, β ∈ A → ¬((app dSeq ∅ = β ∨ app dSeq ∅ ∈ β) ∧ β ∈ app dSeq (succ ∅))) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, oσ, _, hd_ord, _, _, hσ_cov, _, hint_law⟩ :=
    oneExtendible_w120_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun A hAM hAfix hAsub ⟨α, hαA, hle0⟩ hmiss => ?_⟩
  have hασ : α ∈ un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))) :=
    hAsub α hαA
  have oα : Ord α := oσ.mem hασ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  have hsplit : ∀ m, m ∈ omega V →
      α ∈ app (iterOrdSeq (app p t₀) δstar) m →
      α ∈ app (iterOrdSeq (app p t₀) δstar) ∅ ∨
      ∃ k, k ∈ omega V ∧
        (app (iterOrdSeq (app p t₀) δstar) k = α ∨ app (iterOrdSeq (app p t₀) δstar) k ∈ α) ∧
        α ∈ app (iterOrdSeq (app p t₀) δstar) (succ k) := by
    refine omega_induction
      (fun m =>
        α ∈ app (iterOrdSeq (app p t₀) δstar) m →
        α ∈ app (iterOrdSeq (app p t₀) δstar) ∅ ∨
        ∃ k, k ∈ omega V ∧
          (app (iterOrdSeq (app p t₀) δstar) k = α ∨ app (iterOrdSeq (app p t₀) δstar) k ∈ α) ∧
          α ∈ app (iterOrdSeq (app p t₀) δstar) (succ k))
      (by definable) (fun h => Or.inl h) ?_
    intro k hk ih hsk
    rcases (hd_ord k hk).trichotomy oα with hlt | heq | hgt
    · exact Or.inr ⟨k, hk, Or.inr hlt, hsk⟩
    · exact Or.inr ⟨k, hk, Or.inl heq, hsk⟩
    · exact ih hgt
  rcases hsplit n hn hαn with hα0 | ⟨k, hk, hle, hlt⟩
  · rcases hle0 with heq | hlt
    · exact mem_not_self _ (heq ▸ hα0)
    · exact mem_not_self _ ((hd_ord ∅ empty_mem_omega).1 α hα0 _ hlt)
  · obtain ⟨β, hβA, hle', hlt'⟩ := (hint_law A hAM hAfix k hk).mp ⟨α, hαA, hle, hlt⟩
    exact hmiss β hβA ⟨hle', hlt'⟩

/-- **Theorem 3 (`Wave 120 Gen-230`)**:
For ANY pair of `r₀`-fixed sets `X, Y ∈ vRank H` covering the rank annulus `V_{σ_O} \ V_{δ*}`,
either `X` meets every rank shell `n ∈ omega V` or `Y` meets every rank shell `n ∈ omega V`. -/
theorem oneExtendible_intI3_r0_fixed_bipartition_of_vSigmaO_annulus_shell_ramsey_dichotomy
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
      ∀ X Y, X ∈ vRank H → app r₀ X = X → Y ∈ vRank H → app r₀ Y = Y →
        (∀ z, z ∈ vRank σ_O → z ∉ vRank (app dSeq ∅) → z ∈ X ∨ z ∈ Y) →
        (∀ n, n ∈ omega V → ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ∨
        (∀ n, n ∈ omega V → ∃ y, y ∈ Y ∧ y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n)) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, oσ, _, hd_ord, hd_in_σ, hd_asc, _, hshell_law, _⟩ :=
    oneExtendible_w120_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun X Y hXM hXfix hYM hYfix hcov => ?_⟩
  have hd0_σ : app (iterOrdSeq (app p t₀) δstar) ∅ ∈
      un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))) :=
    hd_in_σ ∅ empty_mem_omega
  have hd0_vσ : app (iterOrdSeq (app p t₀) δstar) ∅ ∈
      vRank (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))) :=
    ord_mem_vRank oσ hd0_σ
  have hd0_not_v0 : app (iterOrdSeq (app p t₀) δstar) ∅ ∉
      vRank (app (iterOrdSeq (app p t₀) δstar) ∅) :=
    ord_not_mem_vRank_self_230 (hd_ord ∅ empty_mem_omega)
  have hd0_v1 : app (iterOrdSeq (app p t₀) δstar) ∅ ∈
      vRank (app (iterOrdSeq (app p t₀) δstar) (succ ∅)) :=
    ord_mem_vRank (hd_ord (succ ∅) (succ_mem_omega empty_mem_omega)) (hd_asc ∅ empty_mem_omega)
  rcases hcov _ hd0_vσ hd0_not_v0 with hd0X | hd0Y
  · exact Or.inl fun n hn => (hshell_law X hXM hXfix n hn).mpr ⟨_, hd0X, hd0_v1, hd0_not_v0⟩
  · exact Or.inr fun n hn => (hshell_law Y hYM hYfix n hn).mpr ⟨_, hd0Y, hd0_v1, hd0_not_v0⟩

/-- **Theorem 4 (`Wave 120 Gen-230`, `⊢ False`)**:
Refutes ANY pair of `r₀`-fixed sets `X, Y ∈ vRank H` covering `V_{σ_O} \ V_{δ*}` where `X`
misses some rank shell `m ∈ omega V` and `Y` misses some rank shell `n ∈ omega V`. -/
theorem no_1extendible_intI3_with_r0_fixed_bipartition_of_vSigmaO_annulus_both_missing_shells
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
      ∀ X Y, X ∈ vRank H → app r₀ X = X → Y ∈ vRank H → app r₀ Y = Y →
        (∀ z, z ∈ vRank σ_O → z ∉ vRank (app dSeq ∅) → z ∈ X ∨ z ∈ Y) →
        (∃ m, m ∈ omega V ∧ ∀ x, x ∈ X → ¬(x ∈ vRank (app dSeq (succ m)) ∧ x ∉ vRank (app dSeq m))) →
        (∃ n, n ∈ omega V ∧ ∀ y, y ∈ Y → ¬(y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n))) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hram⟩ :=
    oneExtendible_intI3_r0_fixed_bipartition_of_vSigmaO_annulus_shell_ramsey_dichotomy
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X Y hXM hXfix hYM hYfix hcov ⟨m, hm, hmissX⟩ ⟨n, hn, hmissY⟩ =>
      match hram X Y hXM hXfix hYM hYfix hcov with
      | Or.inl hX => let ⟨x, hxX, hx1, hx0⟩ := hX m hm; hmissX x hxX ⟨hx1, hx0⟩
      | Or.inr hY => let ⟨y, hyY, hy1, hy0⟩ := hY n hn; hmissY y hyY ⟨hy1, hy0⟩⟩

/-- **Theorem 5 (`Wave 120 Gen-230`)**:
For ANY pair of `r₀`-fixed sets `A, B ∈ vRank H` covering `[δ*, σ_O)`, either `A` meets every
ordinal interval `[dSeq n, dSeq (n+1))` or `B` meets every ordinal interval `[dSeq n, dSeq (n+1))`. -/
theorem oneExtendible_intI3_r0_fixed_bipartition_of_sigmaO_tail_interval_ramsey_dichotomy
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
      ∀ A B, A ∈ vRank H → app r₀ A = A → B ∈ vRank H → app r₀ B = B →
        (∀ α, α ∈ σ_O → (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) → α ∈ A ∨ α ∈ B) →
        (∀ n, n ∈ omega V → ∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ∨
        (∀ n, n ∈ omega V → ∃ β, β ∈ B ∧ (app dSeq n = β ∨ app dSeq n ∈ β) ∧ β ∈ app dSeq (succ n)) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, hd_in_σ, hd_asc, _, _, hint_law⟩ :=
    oneExtendible_w120_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun A B hAM hAfix hBM hBfix hcov => ?_⟩
  have hd0_σ := hd_in_σ ∅ empty_mem_omega
  have hd0_lt1 := hd_asc ∅ empty_mem_omega
  rcases hcov _ hd0_σ (Or.inl rfl) with hd0A | hd0B
  · exact Or.inl fun n hn => (hint_law A hAM hAfix n hn).mpr ⟨_, hd0A, Or.inl rfl, hd0_lt1⟩
  · exact Or.inr fun n hn => (hint_law B hBM hBfix n hn).mpr ⟨_, hd0B, Or.inl rfl, hd0_lt1⟩

/-- **Theorem 6 (`Wave 120 Gen-230`, `⊢ False`)**:
Refutes ANY pair of `r₀`-fixed sets `A, B ∈ vRank H` covering `[δ*, σ_O)` where `A` misses some
ordinal interval `m ∈ omega V` and `B` misses some ordinal interval `n ∈ omega V`. -/
theorem no_1extendible_intI3_with_r0_fixed_bipartition_of_sigmaO_tail_both_missing_intervals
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
      ∀ A B, A ∈ vRank H → app r₀ A = A → B ∈ vRank H → app r₀ B = B →
        (∀ α, α ∈ σ_O → (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) → α ∈ A ∨ α ∈ B) →
        (∃ m, m ∈ omega V ∧ ∀ α, α ∈ A → ¬((app dSeq m = α ∨ app dSeq m ∈ α) ∧ α ∈ app dSeq (succ m))) →
        (∃ n, n ∈ omega V ∧ ∀ β, β ∈ B → ¬((app dSeq n = β ∨ app dSeq n ∈ β) ∧ β ∈ app dSeq (succ n))) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hram⟩ :=
    oneExtendible_intI3_r0_fixed_bipartition_of_sigmaO_tail_interval_ramsey_dichotomy
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A B hAM hAfix hBM hBfix hcov ⟨m, hm, hmissA⟩ ⟨n, hn, hmissB⟩ =>
      match hram A B hAM hAfix hBM hBfix hcov with
      | Or.inl hA => let ⟨α, hαA, hle, hlt⟩ := hA m hm; hmissA α hαA ⟨hle, hlt⟩
      | Or.inr hB => let ⟨β, hβB, hle, hlt⟩ := hB n hn; hmissB β hβB ⟨hle, hlt⟩⟩

end OneExtendibleTRLaverOrdinalIntervalCollapseAndShellRamseyCliff

/-! ## Section 3: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subset_of_sigmaO_misses_first_interval_iff_in_deltaStar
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
        ∀ A, A ∈ vRank H → app r₀ A = A → (∀ γ, γ ∈ A → γ ∈ σ_O) →
          ((∀ α, α ∈ A → ¬((app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅))) ↔
          (∀ α, α ∈ A → α ∈ app dSeq ∅)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subset_of_sigmaO_misses_first_interval_iff_in_deltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_subset_of_sigmaO_meeting_annulus_missing_first_interval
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
        ∀ A, A ∈ vRank H → app r₀ A = A → (∀ γ, γ ∈ A → γ ∈ σ_O) →
          (∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α)) →
          (∀ β, β ∈ A → ¬((app dSeq ∅ = β ∨ app dSeq ∅ ∈ β) ∧ β ∈ app dSeq (succ ∅))) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_subset_of_sigmaO_meeting_annulus_missing_first_interval
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_bipartition_of_vSigmaO_annulus_shell_ramsey_dichotomy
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
        ∀ X Y, X ∈ vRank H → app r₀ X = X → Y ∈ vRank H → app r₀ Y = Y →
          (∀ z, z ∈ vRank σ_O → z ∉ vRank (app dSeq ∅) → z ∈ X ∨ z ∈ Y) →
          (∀ n, n ∈ omega V → ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ∨
          (∀ n, n ∈ omega V → ∃ y, y ∈ Y ∧ y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_bipartition_of_vSigmaO_annulus_shell_ramsey_dichotomy
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_bipartition_of_vSigmaO_annulus_both_missing_shells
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
        ∀ X Y, X ∈ vRank H → app r₀ X = X → Y ∈ vRank H → app r₀ Y = Y →
          (∀ z, z ∈ vRank σ_O → z ∉ vRank (app dSeq ∅) → z ∈ X ∨ z ∈ Y) →
          (∃ m, m ∈ omega V ∧ ∀ x, x ∈ X → ¬(x ∈ vRank (app dSeq (succ m)) ∧ x ∉ vRank (app dSeq m))) →
          (∃ n, n ∈ omega V ∧ ∀ y, y ∈ Y → ¬(y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n))) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_bipartition_of_vSigmaO_annulus_both_missing_shells
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_bipartition_of_sigmaO_tail_interval_ramsey_dichotomy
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
        ∀ A B, A ∈ vRank H → app r₀ A = A → B ∈ vRank H → app r₀ B = B →
          (∀ α, α ∈ σ_O → (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) → α ∈ A ∨ α ∈ B) →
          (∀ n, n ∈ omega V → ∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ∨
          (∀ n, n ∈ omega V → ∃ β, β ∈ B ∧ (app dSeq n = β ∨ app dSeq n ∈ β) ∧ β ∈ app dSeq (succ n)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_bipartition_of_sigmaO_tail_interval_ramsey_dichotomy
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_bipartition_of_sigmaO_tail_both_missing_intervals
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
        ∀ A B, A ∈ vRank H → app r₀ A = A → B ∈ vRank H → app r₀ B = B →
          (∀ α, α ∈ σ_O → (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) → α ∈ A ∨ α ∈ B) →
          (∃ m, m ∈ omega V ∧ ∀ α, α ∈ A → ¬((app dSeq m = α ∨ app dSeq m ∈ α) ∧ α ∈ app dSeq (succ m))) →
          (∃ n, n ∈ omega V ∧ ∀ β, β ∈ B → ¬((app dSeq n = β ∨ app dSeq n ∈ β) ∧ β ∈ app dSeq (succ n))) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_bipartition_of_sigmaO_tail_both_missing_intervals
      oκ oH ep cp hq cqc hcκ

end
end Bk
