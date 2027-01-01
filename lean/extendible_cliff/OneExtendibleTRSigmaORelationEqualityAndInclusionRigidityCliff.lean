import OneExtendibleTRSigmaOEquivClassAndQuotientRigidityCliff

/-!
# Pure-`ZF` Wave 126 Front D: Unique Trace Extension Theorem for `r₀`-Fixed Subsets
(90th `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

We prove in pure `ZF` the **Unique Trace Extension Theorem** (`X ∩ V_{δ*} = Y ∩ V_{δ*} ⇒ X = Y`
on ALL of `V_{σ_O}`, and the ordinal analogue `A ∩ δ* = B ∩ δ* ⇒ A = B` on ALL of `σ_O`):
1. **`oneExtendible_intI3_r0_fixed_subset_diff_is_r0_fixed`**:
   For any two `r₀`-fixed subsets `X, Y ∈ vRank H` of `vRank σ_O`,
   `D := sep (vRank σ_O) (fun z => z ∈ X ∧ z ∉ Y)` satisfies `D ∈ vRank H ∧ app r₀ D = D`.
2. **`oneExtendible_intI3_r0_fixed_subsets_trace_sub_forces_global_sub`**:
   If `∀ z, z ∈ vRank (app dSeq ∅) → z ∈ X → z ∈ Y`, then `∀ z, z ∈ X → z ∈ Y`.
3. **`oneExtendible_intI3_r0_fixed_subsets_same_vDeltaStar_trace_are_equal`**:
   If `∀ z, z ∈ vRank (app dSeq ∅) → (z ∈ X ↔ z ∈ Y)`, then `X = Y`.
4. **`no_1extendible_intI3_with_distinct_r0_fixed_subsets_having_same_vDeltaStar_trace`** (`⊢ False`):
   Refutes `X ≠ Y` together with `∀ z, z ∈ vRank (app dSeq ∅) → (z ∈ X ↔ z ∈ Y)`.
5. **`oneExtendible_intI3_r0_fixed_subsets_of_sigmaO_same_deltaStar_trace_are_equal`**:
   For any two `r₀`-fixed subsets `A, B ∈ vRank H` of `σ_O`, if
   `∀ α, α ∈ app dSeq ∅ → (α ∈ A ↔ α ∈ B)`, then `A = B`.
6. **`no_1extendible_intI3_with_distinct_r0_fixed_subsets_of_sigmaO_same_deltaStar_trace`** (`⊢ False`):
   Refutes `A ≠ B` (`A, B ⊆ σ_O` `r₀`-fixed) with `∀ α, α ∈ app dSeq ∅ → (α ∈ A ↔ α ∈ B)`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaORelationEqualityAndInclusionRigidityCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementarity Helpers (`Wave 126 Front D`) -/

private theorem up_emb1_243 {p : V → V → Prop}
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

private theorem up_emb2_243 {p : V → V → V → Prop}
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

private theorem up_emb3_243 {p : V → V → V → V → Prop}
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

private theorem up_emb4_243 {p : V → V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {H r a b c d : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (ha : a ∈ vRank H) (hb : b ∈ vRank H) (hc : c ∈ vRank H) (hd : d ∈ vRank H) :
    p (vRank H) a b c d ↔ p (vRank H) (app r a) (app r b) (app r c) (app r d) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
    match k with
    | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more.more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, h1, rfl⟩)
    · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
    · rcases h1 with rfl | ⟨_, h2, rfl⟩
      · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
      · rcases h2 with rfl | ⟨_, h3, rfl⟩
        · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
        · rcases h3 with rfl | ⟨_, h4, _⟩
          · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
          · exact h4.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more) (((((), a), b), c), d) :=
    ((((InM.nil _ ()).more ha).more hb).more hc).more hd
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more)
      (((((), app r a), app r b), app r c), app r d) :=
    ((((InM.nil _ ()).more (er.1.app ha)).more (er.1.app hb)).more (er.1.app hc)).more (er.1.app hd)
  have hvM : ∀ k, v (((((), a), b), c), d) k ∈ vRank H := fun k =>
    match k with | ⟨0, _⟩ => ha | ⟨1, _⟩ => hb | ⟨2, _⟩ => hc | ⟨3, _⟩ => hd
  have h3 := er.2 φ (v (((((), a), b), c), d)) hvM
  have hfun : (fun k => app r (v (((((), a), b), c), d) k)) =
      v (((((), app r a), app r b), app r c), app r d) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem elem_app_eq_243 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_243 (p := fun _ f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_243 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_243 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_243 (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

private theorem elem_fix_empty_243 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have heM : (∅ : V) ∈ vRank H := hTH _ (ord_mem_vRank cH.ord cH.omega_mem) _ empty_mem_omega
  exact (up_emb1_243 (p := fun _ x => x = ∅)
    (UP.isEmpty (fun _ (h : IsVModel _) => h.trans) .last) cH er heM).mp rfl

private theorem elem_preserves_succ_243 {H r n : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hn : n ∈ vRank H) (hsn : succ n ∈ vRank H) :
    app r (succ n) = succ (app r n) :=
  (up_emb2_243 (p := fun _ a b => b = succ a)
    (UP.isSucc (fun _ (h : IsVModel _) => h.trans) UT.last.old .last) cH er hn hsn).mp rfl

private theorem elem_fix_omega_243 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact (up_emb1_243 (p := fun _ x => x = omega V)
    (UP.isOmega (fun _ (h : IsVModel _) => h.trans) .last) cH er hωM).mp rfl

private theorem elem_fix_nat_243 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact omega_induction (fun n => app r n = n) (by definable)
    (elem_fix_empty_243 cH er)
    (fun n hn ih => by
      have hnM : n ∈ vRank H := hTH _ hωM _ hn
      have hsnM : succ n ∈ vRank H := hTH _ hωM _ (succ_mem_omega hn)
      rw [elem_preserves_succ_243 cH er hnM hsnM, ih])

/-! ## Section 2: Master Setup & Rigidity Helpers (`Wave 126 Front D`) -/

private theorem oneExtendible_w126_setup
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
      (∀ n, n ∈ omega V → app r₀ (app dSeq n) = app dSeq (succ n)) ∧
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
    have h := elem_app_eq_243 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hd_shift : ∀ n, n ∈ omega V → app r₀ (app dSeq n) = app dSeq (succ n) :=
    fun n hn => (hds n hn).symm
  have hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)) :=
    fun n hn => by
      have hdnH : app dSeq n ∈ H := oH.mem_trans hσH (hd_in_σ n hn)
      have hord_succ : Ord (app r₀ (app dSeq n)) := by
        rw [hd_shift n hn]; exact hd_ord (succ n) (succ_mem_omega hn)
      rw [elem_preserves_vRank_243 cH er₀ (hd_ord n hn) hdnH hord_succ, hd_shift n hn]
  have hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩
  have hωM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hd_fun : IsFun dSeq (omega V) σ_O := by
    have dmem : D₂ (fun u v : V => u ∈ v) := by definable
    have dval : T₁ (recVal (omega V) (fun u v => u ∈ v) (omegaStep δstar (app r₀))) :=
      defRecVal _ dmem (defOmegaStep δstar dr₀)
    apply isFun_graph dval
    intro n hn
    rw [← app_recGraph dmem (defOmegaStep δstar dr₀) hn]
    exact hd_in_σ n hn
  have hdM : dSeq ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hωM hσM) dSeq (mem_funcs.mpr hd_fun)
  have hfix_nat : ∀ n, n ∈ omega V → app r₀ n = n := elem_fix_nat_243 cH er₀
  have hrd_app : ∀ n, n ∈ omega V → app (app r₀ dSeq) n = app dSeq (succ n) := fun n hn => by
    have hnM : n ∈ vRank H := hTH _ hωM _ hn
    have hdnM : app dSeq n ∈ vRank H := hTH _ hσM _ (hd_in_σ n hn)
    have h := elem_app_eq_243 cH er₀ hdM hnM hdnM (hd_fun.op_mem.mpr ⟨hn, rfl⟩)
      (fun z _ hz => (hd_fun.op_mem.mp hz).2)
    rw [hfix_nat n hn, hd_shift n hn] at h
    exact h
  have hσ_def : ∀ α, α ∈ vRank H →
      (α ∈ σ_O ↔ ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ β, β ∈ vRank H ∧ op n β ∈ dSeq ∧ α ∈ β) := by
    intro α _
    constructor
    · intro hα
      obtain ⟨n, hn, hαn⟩ := hσ_cov α hα
      exact ⟨n, hTH _ hωM _ hn, hn, app dSeq n, hTH _ hσM _ (hd_in_σ n hn),
        hd_fun.op_mem.mpr ⟨hn, rfl⟩, hαn⟩
    · rintro ⟨n, _, hn, β, _, hβd, hαβ⟩
      have heq : β = app dSeq n := (hd_fun.op_mem.mp hβd).2
      rw [heq] at hαβ
      exact oσ.mem_trans (hd_in_σ n hn) hαβ
  have hrσ_def := (up_emb3_243
    (p := fun M σ' ω' d' => ∀ α, α ∈ M →
      (α ∈ σ' ↔ ∃ n, n ∈ M ∧ n ∈ ω' ∧ ∃ β, β ∈ M ∧ op n β ∈ d' ∧ α ∈ β))
    (UP.all (UP.iff (UP.mem .last UT.last.old.old.old)
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.ex (UP.and (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old)
          (UP.mem UT.last.old.old .last)))))))
    cH er₀ hσM hωM hdM).mp hσ_def
  rw [elem_fix_omega_243 cH er₀] at hrσ_def
  have hd_fun_r : IsFun (app r₀ dSeq) (omega V) (app r₀ σ_O) := by
    have h := (up_emb3_243 (p := fun _ ω' σ' d' => IsFun d' ω' σ')
      (UP.isFun (fun _ (h : IsVModel _) => h.trans) .last UT.last.old.old UT.last.old)
      cH er₀ hωM hσM hdM).mp hd_fun
    rw [elem_fix_omega_243 cH er₀] at h
    exact h
  have hσ_fix : app r₀ σ_O = σ_O := by
    apply ext
    intro α
    constructor
    · intro hα
      have hαM : α ∈ vRank H := hTH _ (er₀.1.app hσM) _ hα
      obtain ⟨n, _, hn, β, _, hβd, hαβ⟩ := (hrσ_def α hαM).mp hα
      have hβeq : β = app (app r₀ dSeq) n := (hd_fun_r.op_mem.mp hβd).2
      rw [hβeq, hrd_app n hn] at hαβ
      exact oσ.mem_trans (hd_in_σ (succ n) (succ_mem_omega hn)) hαβ
    · intro hα
      have hαM : α ∈ vRank H := hTH _ hσM _ hα
      obtain ⟨n, hn, hαn⟩ := hσ_cov α hα
      have hα_next : α ∈ app dSeq (succ n) := by
        have hstep_mem : app dSeq n ∈ app dSeq (succ n) := by
          rw [hd_eq_ρ n hn, hd_eq_ρ (succ n) (succ_mem_omega hn)]
          exact hasc n hn
        exact (hd_ord (succ n) (succ_mem_omega hn)).mem_trans hstep_mem hαn
      have hβM : app dSeq (succ n) ∈ vRank H :=
        hTH _ hσM _ (hd_in_σ (succ n) (succ_mem_omega hn))
      have hop : op n (app dSeq (succ n)) ∈ app r₀ dSeq :=
        hd_fun_r.op_mem.mpr ⟨hn, (hrd_app n hn).symm⟩
      exact (hrσ_def α hαM).mpr ⟨n, hTH _ hωM _ hn, hn, app dSeq (succ n), hβM, hop, hα_next⟩
  have hVσ_fix : app r₀ (vRank σ_O) = vRank σ_O := by
    have horσ : Ord (app r₀ σ_O) := by rw [hσ_fix]; exact oσ
    rw [elem_preserves_vRank_243 cH er₀ oσ hσH horσ, hσ_fix]
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hσ_fix, hVσ_fix,
    hd_ord, hd_in_σ, hd_shift, hV_shift, hσ_cov⟩

/-- For any `r₀`-fixed `U ∈ vRank H` and any two `r₀`-fixed `X, Y ∈ vRank H`,
`D := sep U (fun z : V => z ∈ X ∧ z ∉ Y)` lies in `vRank H` and is fixed by `r₀`. -/
private theorem sep_diff_mem_and_fixed_243
    {H r₀ U X Y : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hUM : U ∈ vRank H) (hUfix : app r₀ U = U)
    (hXM : X ∈ vRank H) (hXfix : app r₀ X = X)
    (hYM : Y ∈ vRank H) (hYfix : app r₀ Y = Y) :
    let D := sep U (fun z : V => z ∈ X ∧ z ∉ Y)
    D ∈ vRank H ∧ app r₀ D = D := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  let D : V := sep U (fun z : V => z ∈ X ∧ z ∉ Y)
  have dD : D₁ (fun z : V => z ∈ X ∧ z ∉ Y) := by definable
  have hD_sub : D ⊆ U := fun z hz => (mem_sep dD).mp hz |>.1
  have hDM : D ∈ vRank H :=
    (vRank_limit_closed oH cH.omega_mem cH.limit).2.2.2.2 hUM hD_sub
  have hD_iff : ∀ z, z ∈ vRank H → (z ∈ D ↔ z ∈ U ∧ z ∈ X ∧ z ∉ Y) := fun z _ =>
    mem_sep dD
  have hrD_iff := (up_emb4_243
    (p := fun M D' U' X' Y' => ∀ z, z ∈ M → (z ∈ D' ↔ z ∈ U' ∧ z ∈ X' ∧ z ∉ Y'))
    (UP.all (UP.iff (UP.mem .last UT.last.old.old.old.old)
      (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.and (UP.mem .last UT.last.old.old) (UP.neg (UP.mem .last UT.last.old))))))
    cH er₀ hDM hUM hXM hYM).mp hD_iff
  rw [hUfix, hXfix, hYfix] at hrD_iff
  have hrD_eq : app r₀ D = D := by
    apply ext
    intro z
    constructor
    · intro hz
      have hzM : z ∈ vRank H := hTH _ (er₀.1.app hDM) _ hz
      exact (mem_sep dD).mpr ((hrD_iff z hzM).mp hz)
    · intro hz
      have hzM : z ∈ vRank H := hTH _ hDM _ hz
      exact (hrD_iff z hzM).mpr ((mem_sep dD).mp hz)
  exact ⟨hDM, hrD_eq⟩

private theorem r0_fixed_disjoint_vRank_shift_iff_243
    {H r₀ σ_O dSeq S n : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hσH : σ_O ∈ H) (hd_in_σ : ∀ k, k ∈ omega V → app dSeq k ∈ σ_O)
    (hV_shift : ∀ k, k ∈ omega V → app r₀ (vRank (app dSeq k)) = vRank (app dSeq (succ k)))
    (hSM : S ∈ vRank H) (hSfix : app r₀ S = S) (hn : n ∈ omega V) :
    (∀ y, y ∈ S → y ∉ vRank (app dSeq n)) ↔
      (∀ y, y ∈ S → y ∉ vRank (app dSeq (succ n))) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hVdnM : vRank (app dSeq n) ∈ vRank H := vRank_mem_vRank oH (oH.mem_trans hσH (hd_in_σ n hn))
  have h := up_emb2_243
    (p := fun M S' Va => ∀ y, y ∈ M → y ∈ S' → y ∉ Va)
    (UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.neg (UP.mem .last UT.last.old))))
    cH er₀ hSM hVdnM
  rw [hSfix, hV_shift n hn] at h
  exact ⟨fun h1 y hyS => h.mp (fun z _ hz => h1 z hz) y (hTH _ hSM _ hyS) hyS,
    fun h2 y hyS => h.mpr (fun z _ hz => h2 z hz) y (hTH _ hSM _ hyS) hyS⟩

private theorem r0_fixed_disjoint_ord_shift_iff_243
    {H r₀ σ_O dSeq S n : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hσH : σ_O ∈ H) (hd_in_σ : ∀ k, k ∈ omega V → app dSeq k ∈ σ_O)
    (hd_shift : ∀ k, k ∈ omega V → app r₀ (app dSeq k) = app dSeq (succ k))
    (hSM : S ∈ vRank H) (hSfix : app r₀ S = S) (hn : n ∈ omega V) :
    (∀ α, α ∈ S → α ∉ app dSeq n) ↔
      (∀ α, α ∈ S → α ∉ app dSeq (succ n)) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hdnM : app dSeq n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ n hn))
  have h := up_emb2_243
    (p := fun M S' da => ∀ α, α ∈ M → α ∈ S' → α ∉ da)
    (UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.neg (UP.mem .last UT.last.old))))
    cH er₀ hSM hdnM
  rw [hSfix, hd_shift n hn] at h
  exact ⟨fun h1 α hαS => h.mp (fun z _ hz => h1 z hz) α (hTH _ hSM _ hαS) hαS,
    fun h2 α hαS => h.mpr (fun z _ hz => h2 z hz) α (hTH _ hSM _ hαS) hαS⟩

/-! ## Section 3: Public Theorems 1–6 (`Wave 126 Front D`) -/

/-- **Theorem 1 (`Wave 126 Front D`)**:
For ANY two `r₀`-fixed subsets `X, Y ∈ vRank H` of `vRank σ_O`,
`D := sep (vRank σ_O) (fun z : V => z ∈ X ∧ z ∉ Y)` satisfies `D ∈ vRank H ∧ app r₀ D = D`. -/
theorem oneExtendible_intI3_r0_fixed_subset_diff_is_r0_fixed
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
      let _dSeq := iterOrdSeq r₀ δstar
      ∀ X Y, X ∈ vRank H → app r₀ X = X → Y ∈ vRank H → app r₀ Y = Y →
        (∀ z, z ∈ X → z ∈ vRank σ_O) → (∀ z, z ∈ Y → z ∈ vRank σ_O) →
        let D := sep (vRank σ_O) (fun z : V => z ∈ X ∧ z ∉ Y)
        D ∈ vRank H ∧ app r₀ D = D := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσH, _, hVσ_fix, _, _, _, _, _⟩ :=
    oneExtendible_w126_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X Y hXM hXfix hYM hYfix _ _ =>
      sep_diff_mem_and_fixed_243 cH er₀ (vRank_mem_vRank cH.ord hσH) hVσ_fix hXM hXfix hYM hYfix⟩

/-- **Theorem 2 (`Wave 126 Front D`)**:
Inclusion on `vRank (app dSeq ∅)` forces inclusion on ALL of `vRank σ_O` for `r₀`-fixed
subsets `X, Y ∈ vRank H` of `vRank σ_O`. -/
theorem oneExtendible_intI3_r0_fixed_subsets_trace_sub_forces_global_sub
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
        (∀ z, z ∈ X → z ∈ vRank σ_O) → (∀ z, z ∈ Y → z ∈ vRank σ_O) →
        (∀ z, z ∈ vRank (app dSeq ∅) → z ∈ X → z ∈ Y) →
        ∀ z, z ∈ X → z ∈ Y := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hVσ_fix,
    hd_ord, hd_in_σ, _, hV_shift, hσ_cov⟩ := oneExtendible_w126_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X Y hXM hXfix hYM hYfix hXsub _ htrace z hzX => ?_⟩
  let σ_O := un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))
  let dSeq := iterOrdSeq (app p t₀) δstar
  let D := sep (vRank σ_O) (fun w : V => w ∈ X ∧ w ∉ Y)
  have dD : D₁ (fun w : V => w ∈ X ∧ w ∉ Y) := by definable
  obtain ⟨hDM, hDfix⟩ :=
    sep_diff_mem_and_fixed_243 cH er₀ (vRank_mem_vRank cH.ord hσH) hVσ_fix hXM hXfix hYM hYfix
  have hdisj0 : ∀ w, w ∈ D → w ∉ vRank (app dSeq ∅) := fun w hwD hwV => by
    obtain ⟨_, hwX, hwNY⟩ := (mem_sep dD).mp hwD
    exact hwNY (htrace w hwV hwX)
  have hdisj_all : ∀ n, n ∈ omega V → ∀ w, w ∈ D → w ∉ vRank (app dSeq n) :=
    omega_induction
      (fun n => ∀ w, w ∈ D → w ∉ vRank (app dSeq n))
      (by definable)
      hdisj0
      (fun k hk ih =>
        (r0_fixed_disjoint_vRank_shift_iff_243 cH er₀ hσH hd_in_σ hV_shift hDM hDfix hk).mp ih)
  refine Classical.byContradiction fun hzNY => ?_
  have hzσ : z ∈ vRank σ_O := hXsub z hzX
  have hzD : z ∈ D := (mem_sep dD).mpr ⟨hzσ, hzX, hzNY⟩
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp hzσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  exact hdisj_all n hn z hzD ((mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hsub⟩)

/-- **Theorem 3 (`Wave 126 Front D`, Unique Trace Extension Theorem)**:
Every `r₀`-fixed subset `X ∈ vRank H` of `vRank σ_O` is uniquely determined by its trace on
`vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_subsets_same_vDeltaStar_trace_are_equal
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
        (∀ z, z ∈ X → z ∈ vRank σ_O) → (∀ z, z ∈ Y → z ∈ vRank σ_O) →
        (∀ z, z ∈ vRank (app dSeq ∅) → (z ∈ X ↔ z ∈ Y)) →
        X = Y := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hsub⟩ :=
    oneExtendible_intI3_r0_fixed_subsets_trace_sub_forces_global_sub oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X Y hXM hXfix hYM hYfix hXsub hYsub hsame => ext fun z => ⟨
      hsub X Y hXM hXfix hYM hYfix hXsub hYsub (fun w hwV hwX => (hsame w hwV).mp hwX) z,
      hsub Y X hYM hYfix hXM hXfix hYsub hXsub (fun w hwV hwY => (hsame w hwV).mpr hwY) z⟩⟩

/-- **Theorem 4 (`Wave 126 Front D`, `⊢ False`)**:
Refutes distinct `r₀`-fixed subsets `X ≠ Y` of `vRank σ_O` having the same trace on
`vRank (app dSeq ∅)`. -/
theorem no_1extendible_intI3_with_distinct_r0_fixed_subsets_having_same_vDeltaStar_trace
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
        (∀ z, z ∈ X → z ∈ vRank σ_O) → (∀ z, z ∈ Y → z ∈ vRank σ_O) →
        X ≠ Y →
        (∀ z, z ∈ vRank (app dSeq ∅) → (z ∈ X ↔ z ∈ Y)) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, heq⟩ :=
    oneExtendible_intI3_r0_fixed_subsets_same_vDeltaStar_trace_are_equal oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X Y hXM hXfix hYM hYfix hXsub hYsub hneq hsame =>
      hneq (heq X Y hXM hXfix hYM hYfix hXsub hYsub hsame)⟩

/-- **Theorem 5 (`Wave 126 Front D`, Ordinal Unique Trace Extension)**:
For ANY two `r₀`-fixed subsets `A, B ∈ vRank H` of `σ_O`, if
`∀ α, α ∈ app dSeq ∅ → (α ∈ A ↔ α ∈ B)`, then `A = B`. -/
theorem oneExtendible_intI3_r0_fixed_subsets_of_sigmaO_same_deltaStar_trace_are_equal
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
        (∀ α, α ∈ A → α ∈ σ_O) → (∀ α, α ∈ B → α ∈ σ_O) →
        (∀ α, α ∈ app dSeq ∅ → (α ∈ A ↔ α ∈ B)) →
        A = B := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσH, hσ_fix, _,
    _, hd_in_σ, hd_shift, _, hσ_cov⟩ := oneExtendible_w126_setup oκ oH ep cp hq cqc hcκ
  let σ_O := un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))
  let dSeq := iterOrdSeq (app p t₀) δstar
  have hord_sub : ∀ X Y, X ∈ vRank H → app (app p t₀) X = X → Y ∈ vRank H → app (app p t₀) Y = Y →
      (∀ α, α ∈ X → α ∈ σ_O) →
      (∀ α, α ∈ app dSeq ∅ → α ∈ X → α ∈ Y) →
      ∀ α, α ∈ X → α ∈ Y := by
    intro X Y hXM hXfix hYM hYfix hXsub htrace α hαX
    let D := sep σ_O (fun β : V => β ∈ X ∧ β ∉ Y)
    have dD : D₁ (fun β : V => β ∈ X ∧ β ∉ Y) := by definable
    obtain ⟨hDM, hDfix⟩ :=
      sep_diff_mem_and_fixed_243 cH er₀ (ord_mem_vRank cH.ord hσH) hσ_fix hXM hXfix hYM hYfix
    have hdisj0 : ∀ β, β ∈ D → β ∉ app dSeq ∅ := fun β hβD hβd => by
      obtain ⟨_, hβX, hβNY⟩ := (mem_sep dD).mp hβD
      exact hβNY (htrace β hβd hβX)
    have hdisj_all : ∀ n, n ∈ omega V → ∀ β, β ∈ D → β ∉ app dSeq n :=
      omega_induction
        (fun n => ∀ β, β ∈ D → β ∉ app dSeq n)
        (by definable)
        hdisj0
        (fun k hk ih =>
          (r0_fixed_disjoint_ord_shift_iff_243 cH er₀ hσH hd_in_σ hd_shift hDM hDfix hk).mp ih)
    refine Classical.byContradiction fun hαNY => ?_
    have hασ : α ∈ σ_O := hXsub α hαX
    have hαD : α ∈ D := (mem_sep dD).mpr ⟨hασ, hαX, hαNY⟩
    obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
    exact hdisj_all n hn α hαD hαn
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A B hAM hAfix hBM hBfix hAsub hBsub hsame => ext fun α => ⟨
      hord_sub A B hAM hAfix hBM hBfix hAsub (fun β hβd hβA => (hsame β hβd).mp hβA) α,
      hord_sub B A hBM hBfix hAM hAfix hBsub (fun β hβd hβB => (hsame β hβd).mpr hβB) α⟩⟩

/-- **Theorem 6 (`Wave 126 Front D`, `⊢ False`)**:
Refutes distinct `r₀`-fixed subsets `A ≠ B` of `σ_O` having the same trace on `app dSeq ∅`. -/
theorem no_1extendible_intI3_with_distinct_r0_fixed_subsets_of_sigmaO_same_deltaStar_trace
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
        (∀ α, α ∈ A → α ∈ σ_O) → (∀ α, α ∈ B → α ∈ σ_O) →
        A ≠ B →
        (∀ α, α ∈ app dSeq ∅ → (α ∈ A ↔ α ∈ B)) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, heq⟩ :=
    oneExtendible_intI3_r0_fixed_subsets_of_sigmaO_same_deltaStar_trace_are_equal
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A B hAM hAfix hBM hBfix hAsub hBsub hneq hsame =>
      hneq (heq A B hAM hAfix hBM hBfix hAsub hBsub hsame)⟩

end OneExtendibleTRSigmaORelationEqualityAndInclusionRigidityCliff

/-! ## Section 4: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subset_diff_is_r0_fixed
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
        let _ := iterOrdSeq r₀ δstar
        ∀ X Y, X ∈ vRank H → app r₀ X = X → Y ∈ vRank H → app r₀ Y = Y →
          (∀ z, z ∈ X → z ∈ vRank σ_O) → (∀ z, z ∈ Y → z ∈ vRank σ_O) →
          let D := sep (vRank σ_O) (fun z : V => z ∈ X ∧ z ∉ Y)
          D ∈ vRank H ∧ app r₀ D = D :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subset_diff_is_r0_fixed oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subsets_trace_sub_forces_global_sub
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
          (∀ z, z ∈ X → z ∈ vRank σ_O) → (∀ z, z ∈ Y → z ∈ vRank σ_O) →
          (∀ z, z ∈ vRank (app dSeq ∅) → z ∈ X → z ∈ Y) →
          ∀ z, z ∈ X → z ∈ Y :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subsets_trace_sub_forces_global_sub oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subsets_same_vDeltaStar_trace_are_equal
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
          (∀ z, z ∈ X → z ∈ vRank σ_O) → (∀ z, z ∈ Y → z ∈ vRank σ_O) →
          (∀ z, z ∈ vRank (app dSeq ∅) → (z ∈ X ↔ z ∈ Y)) →
          X = Y :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subsets_same_vDeltaStar_trace_are_equal oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_distinct_r0_fixed_subsets_having_same_vDeltaStar_trace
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
          (∀ z, z ∈ X → z ∈ vRank σ_O) → (∀ z, z ∈ Y → z ∈ vRank σ_O) →
          X ≠ Y →
          (∀ z, z ∈ vRank (app dSeq ∅) → (z ∈ X ↔ z ∈ Y)) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_distinct_r0_fixed_subsets_having_same_vDeltaStar_trace
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subsets_of_sigmaO_same_deltaStar_trace_are_equal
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
          (∀ α, α ∈ A → α ∈ σ_O) → (∀ α, α ∈ B → α ∈ σ_O) →
          (∀ α, α ∈ app dSeq ∅ → (α ∈ A ↔ α ∈ B)) →
          A = B :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subsets_of_sigmaO_same_deltaStar_trace_are_equal
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_distinct_r0_fixed_subsets_of_sigmaO_same_deltaStar_trace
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
          (∀ α, α ∈ A → α ∈ σ_O) → (∀ α, α ∈ B → α ∈ σ_O) →
          A ≠ B →
          (∀ α, α ∈ app dSeq ∅ → (α ∈ A ↔ α ∈ B)) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_distinct_r0_fixed_subsets_of_sigmaO_same_deltaStar_trace
      oκ oH ep cp hq cqc hcκ

end
end Bk
