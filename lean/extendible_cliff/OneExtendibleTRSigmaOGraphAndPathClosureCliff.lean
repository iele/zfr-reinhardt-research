import OneExtendibleTRSkolemHullAndUniqueDefinabilityCliff

/-!
# Pure-`ZF` Wave 125 Front C: `r₀`-Fixed Directed-Graph 2-Step Neighborhood & Unique-Out-Neighbor Rigidity Cliff on `V_{σ_O}`
(`Wave 125 Front C` — 84th `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

For any `r₀`-fixed binary relation/graph `G ∈ vRank H` (`app r₀ G = G`) and any
`r₀`-fixed `x ∈ vRank σ_O` (`app r₀ x = x`), let
`N2 := sep (vRank σ_O) (fun z => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G)`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_graph_two_step_nbhd_at_fixpoint_is_r0_fixed`**:
   `N2 ∈ vRank H ∧ app r₀ N2 = N2`.
2. **`oneExtendible_intI3_r0_fixed_graph_bounded_two_step_nbhd_in_vDeltaStar`**:
   If `∃ n, n ∈ omega V ∧ ∀ z, z ∈ N2 → z ∈ vRank (app dSeq n)`, then
   `∀ z, z ∈ N2 → z ∈ vRank (app dSeq ∅)`.
3. **`no_1extendible_intI3_with_r0_fixed_graph_bounded_two_step_nbhd_hitting_annulus`** (`⊢ False`):
   Refutes `N2` being rank-bounded while containing `z ∈ vRank σ_O` with `z ∉ vRank (app dSeq ∅)`.
4. **`oneExtendible_intI3_r0_fixed_graph_unique_out_neighbor_of_fixpoint_in_vDeltaStar`**:
   If `y ∈ vRank σ_O` is the unique out-neighbor of `x` in `vRank σ_O`
   (`op x y ∈ G ∧ ∀ y', y' ∈ vRank σ_O → op x y' ∈ G → y' = y`), then
   `app r₀ y = y ∧ y ∈ vRank (app dSeq ∅)`.
5. **`no_1extendible_intI3_with_r0_fixed_graph_unique_out_neighbor_in_annulus`** (`⊢ False`):
   Refutes `x`'s unique out-neighbor `y` lying in `V_{σ_O} \ V_{δ*}`.
6. **`no_1extendible_intI3_with_r0_fixed_graph_nonempty_two_step_nbhd_disjoint_from_vDeltaStar`** (`⊢ False`):
   Refutes `N2` being nonempty yet disjoint from `vRank (app dSeq ∅)`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOGraphAndPathClosureCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementarity & `r₀`-Invariance Helpers (`Wave 125 Front C`) -/

private theorem up_emb1_w125 {p : V → V → Prop}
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

private theorem up_emb2_w125 {p : V → V → V → Prop}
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

private theorem up_emb3_w125 {p : V → V → V → V → Prop}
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

private theorem up_emb4_w125 {p : V → V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {H r w x y z : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hw : w ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hz : z ∈ vRank H) :
    p (vRank H) w x y z ↔ p (vRank H) (app r w) (app r x) (app r y) (app r z) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
    match k with | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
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
  have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more) (((((), w), x), y), z) :=
    ((((InM.nil _ ()).more hw).more hx).more hy).more hz
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more)
      (((((), app r w), app r x), app r y), app r z) :=
    ((((InM.nil _ ()).more (er.1.app hw)).more (er.1.app hx)).more (er.1.app hy)).more (er.1.app hz)
  have hvM : ∀ k, v (((((), w), x), y), z) k ∈ vRank H := fun k =>
    match k with | ⟨0, _⟩ => hw | ⟨1, _⟩ => hx | ⟨2, _⟩ => hy | ⟨3, _⟩ => hz
  have h3 := er.2 φ (v (((((), w), x), y), z)) hvM
  have hfun : (fun k => app r (v (((((), w), x), y), z) k)) =
      v (((((), app r w), app r x), app r y), app r z) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem elem_mem_iff_w125 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    x ∈ y ↔ app r x ∈ app r y :=
  up_emb2_w125 (p := fun _ a b => a ∈ b) (UP.mem UT.last.old .last) cH er hx hy

private theorem elem_app_eq_w125 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_w125 (p := fun _ f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_w125 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_w125 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_w125 (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

private theorem elem_fix_empty_w125 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have heM : (∅ : V) ∈ vRank H := hTH _ (ord_mem_vRank cH.ord cH.omega_mem) _ empty_mem_omega
  exact (up_emb1_w125 (p := fun _ x => x = ∅)
    (UP.isEmpty (fun _ (h : IsVModel _) => h.trans) .last) cH er heM).mp rfl

private theorem elem_preserves_succ_w125 {H r n : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hn : n ∈ vRank H) (hsn : succ n ∈ vRank H) :
    app r (succ n) = succ (app r n) :=
  (up_emb2_w125 (p := fun _ a b => b = succ a)
    (UP.isSucc (fun _ (h : IsVModel _) => h.trans) UT.last.old .last) cH er hn hsn).mp rfl

private theorem elem_fix_omega_w125 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact (up_emb1_w125 (p := fun _ x => x = omega V)
    (UP.isOmega (fun _ (h : IsVModel _) => h.trans) .last) cH er hωM).mp rfl

private theorem elem_fix_nat_w125 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact omega_induction (fun n => app r n = n) (by definable)
    (elem_fix_empty_w125 cH er)
    (fun n hn ih => by
      have hnM : n ∈ vRank H := hTH _ hωM _ hn
      have hsnM : succ n ∈ vRank H := hTH _ hωM _ (succ_mem_omega hn)
      rw [elem_preserves_succ_w125 cH er hnM hsnM, ih])

/-- Master Wave 125 setup providing `r₀`-elementarity on `vRank H`, `dSeq` step/rank-shift
identities, coverage of `σ_O`, and `app r₀ σ_O = σ_O` / `app r₀ (vRank σ_O) = vRank σ_O`. -/
private theorem oneExtendible_w125_setup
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
    have h := elem_app_eq_w125 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
      rw [elem_preserves_vRank_w125 cH er₀ (hd_ord n hn) hdnH hord_succ, ← hds n hn]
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
      have h := (elem_mem_iff_w125 cH er₀ hyM hdnM).mp hyn
      rwa [← hds n hn] at h
    exact oσ.1 _ (hd_in_σ (succ n) (succ_mem_omega hn)) _ hmem
  have hd_fun : IsFun dSeq (omega V) σ_O := omegaRec_fun dr₀ hδσ hcl_σ
  have hdM : dSeq ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hωM hσM) dSeq (mem_funcs.mpr hd_fun)
  have hr₀ω : app r₀ (omega V) = omega V := elem_fix_omega_w125 cH er₀
  have hr₀_fun_d : IsFun (app r₀ dSeq) (omega V) (app r₀ σ_O) := by
    have h := (up_emb3_w125 (p := fun _ f a b => IsFun f a b)
      (UP.isFun (fun _ h => h.trans) UT.last.old.old UT.last.old .last)
      cH er₀ hdM hωM hσM).mp hd_fun
    rwa [hr₀ω] at h
  have hr₀_d_val : ∀ n, n ∈ omega V → app (app r₀ dSeq) n = app dSeq (succ n) := fun n hn => by
    have hnM : n ∈ vRank H := hTH _ hωM _ hn
    have hdnM : app dSeq n ∈ vRank H := hTH _ hσM _ (hd_in_σ n hn)
    have h := elem_app_eq_w125 cH er₀ hdM hnM hdnM (hd_fun.op_mem.mpr ⟨hn, rfl⟩)
      (fun z _ hz => (hd_fun.op_mem.mp hz).2)
    rw [elem_fix_nat_w125 cH er₀ n hn, ← hds n hn] at h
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
    have h := (up_emb3_w125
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
      have hα_succ : α ∈ app dSeq (succ n) := by
        have hmem_succ : app dSeq n ∈ app dSeq (succ n) := by
          rw [hd_eq_ρ n hn, hd_eq_ρ (succ n) (succ_mem_omega hn)]
          exact hasc n hn
        exact (hd_ord (succ n) (succ_mem_omega hn)).1 _ hmem_succ α hαn
      have hop : op n (app dSeq (succ n)) ∈ app r₀ dSeq :=
        hr₀_fun_d.op_mem.mpr ⟨hn, (hr₀_d_val n hn).symm⟩
      exact (hr₀σ_char α hαM).mpr ⟨n, hTH _ hωM _ hn, hn, app dSeq (succ n),
        hTH _ hσM _ (hd_in_σ (succ n) (succ_mem_omega hn)), hop, hα_succ⟩
  have hr₀Vσ : app r₀ (vRank σ_O) = vRank σ_O := by
    have h := elem_preserves_vRank_w125 cH er₀ oσ hσH (hr₀σ.symm ▸ oσ)
    rwa [hr₀σ] at h
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hr₀σ, hr₀Vσ,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩

/-- Helper: any `r₀`-fixed element `x ∈ vRank σ_O` is trapped in `vRank (app dSeq ∅)`. -/
private theorem r0_fixed_elem_in_vSigmaO_in_vDeltaStar_w125
    {H r₀ σ_O dSeq x : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hxσ : x ∈ vRank σ_O) (hxfix : app r₀ x = x) :
    x ∈ vRank (app dSeq ∅) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hxM : x ∈ vRank H := hTH _ (vRank_mem_vRank oH hσH) _ hxσ
  refine Classical.byContradiction fun hx_not => ?_
  have hAll : ∀ n, n ∈ omega V → x ∉ vRank (app dSeq n) := by
    refine omega_induction
      (fun n => x ∉ vRank (app dSeq n))
      (by definable) hx_not ?_
    intro k hk ih
    have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have heq := up_emb2_w125 (p := fun _ m' Va => m' ∉ Va)
      (UP.neg (UP.mem UT.last.old .last)) cH er₀ hxM hVdkM
    rw [hxfix, hV_shift k hk] at heq
    exact heq.mp ih
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  exact hAll n hn ((mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hsub⟩)

/-- Helper: any `r₀`-fixed set `S ∈ vRank H` with `S ⊆ vRank (app dSeq n)` for some `n ∈ ω`
satisfies `S ⊆ vRank (app dSeq ∅)`. -/
private theorem r0_fixed_set_bounded_in_vDeltaStar_w125
    {H r₀ σ_O dSeq S : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hσH : σ_O ∈ H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hSM : S ∈ vRank H) (hSfix : app r₀ S = S)
    {n : V} (hn : n ∈ omega V) (hbd : ∀ z, z ∈ S → z ∈ vRank (app dSeq n)) :
    ∀ z, z ∈ S → z ∈ vRank (app dSeq ∅) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hstep : ∀ k, (k ∈ omega V →
      ((∀ z, z ∈ S → z ∈ vRank (app dSeq k)) ↔ (∀ z, z ∈ S → z ∈ vRank (app dSeq (succ k))))) := by
    intro k hk
    have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have dp_sub : UP IsVModel (Ctx.nil V).more.more
        (fun M i => ∀ z, z ∈ M → (z ∈ i.1.2 → z ∈ i.2)) :=
      UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.mem .last UT.last.old))
    have h := up_emb2_w125 (p := fun M S' Va' => ∀ z, z ∈ M → (z ∈ S' → z ∈ Va'))
      dp_sub cH er₀ hSM hVdkM
    rw [hSfix, hV_shift k hk] at h
    constructor
    · intro hsub z hz
      exact h.mp (fun z' _ hz' => hsub z' hz') z (hTH _ hSM _ hz) hz
    · intro hsub z hz
      exact h.mpr (fun z' _ hz' => hsub z' hz') z (hTH _ hSM _ hz) hz
  have hdown : ∀ m, m ∈ omega V →
      (∀ z, z ∈ S → z ∈ vRank (app dSeq m)) → (∀ z, z ∈ S → z ∈ vRank (app dSeq ∅)) :=
    omega_induction
      (fun m => (∀ z, z ∈ S → z ∈ vRank (app dSeq m)) → (∀ z, z ∈ S → z ∈ vRank (app dSeq ∅)))
      (by definable)
      (fun h => h)
      (fun k hk ih hsub => ih ((hstep k hk).mpr hsub))
  exact hdown n hn hbd

/-- Helper: any `r₀`-fixed set `S ∈ vRank H` with `S ⊆ vRank σ_O` that is disjoint from
`vRank (app dSeq ∅)` must be empty. -/
private theorem r0_fixed_subset_disjoint_from_vDeltaStar_empty_w125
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
    have h := up_emb2_w125 (p := fun M S' Va' => ∀ w, w ∈ M → (w ∈ S' → w ∉ Va'))
      dp_disj cH er₀ hSM hVdkM
    rw [hSfix, hV_shift k hk] at h
    exact h.mp (fun w _ hw => ih w hw) z (hTH _ hSM _ hz) hz
  intro z hz
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp (hSsub z hz)
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  exact hAll n hn z hz ((mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hsub⟩)

/-- Helper: the 2-step neighborhood `N2` of an `r₀`-fixed `x ∈ vRank σ_O` in an `r₀`-fixed
directed graph `G ∈ vRank H` belongs to `vRank H` and is `r₀`-fixed. -/
private theorem two_step_nbhd_r0_fixed_w125
    {H r₀ σ_O G x : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hσH : σ_O ∈ H) (hr₀Vσ : app r₀ (vRank σ_O) = vRank σ_O)
    (hGM : G ∈ vRank H) (hGfix : app r₀ G = G)
    (hxσ : x ∈ vRank σ_O) (hxfix : app r₀ x = x) :
    let N2 := sep (vRank σ_O) (fun z => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G)
    N2 ∈ vRank H ∧ app r₀ N2 = N2 := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  have hxM : x ∈ vRank H := hTH _ hVσM _ hxσ
  let φ : V → Prop := fun z => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G
  have dφ : D₁ φ := by unfold φ; definable
  let N2 : V := sep (vRank σ_O) φ
  have hN2sub : N2 ⊆ vRank σ_O := fun z hz => ((mem_sep dφ).mp hz).1
  have hN2M : N2 ∈ vRank H := hcl.2.2.2.2 hVσM hN2sub
  have dp_n2 : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔
        z ∈ i.1.1.1.2 ∧ ∃ y, y ∈ M ∧ y ∈ i.1.1.1.2 ∧
          op i.1.2 y ∈ i.1.1.2 ∧ op y z ∈ i.1.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old.old)
          (UP.and (UP.opMem (fun _ h => h.trans) UT.last.old.old.old .last UT.last.old.old.old.old)
            (UP.opMem (fun _ h => h.trans) .last UT.last.old UT.last.old.old.old.old))))))
  have hN2_char : ∀ z, z ∈ vRank H → (z ∈ N2 ↔
      z ∈ vRank σ_O ∧ ∃ y, y ∈ vRank H ∧ y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G) := by
    intro z _
    constructor
    · intro hz
      obtain ⟨hzσ, y, hyσ, hxy, hyz⟩ := (mem_sep dφ).mp hz
      exact ⟨hzσ, y, hTH _ hVσM _ hyσ, hyσ, hxy, hyz⟩
    · rintro ⟨hzσ, y, _, hyσ, hxy, hyz⟩
      exact (mem_sep dφ).mpr ⟨hzσ, y, hyσ, hxy, hyz⟩
  have hr₀N2_char : ∀ z, z ∈ vRank H → (z ∈ app r₀ N2 ↔
      z ∈ vRank σ_O ∧ ∃ y, y ∈ vRank H ∧ y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G) := by
    have h := (up_emb4_w125
      (p := fun M Vσ' G' x' N' => ∀ z, z ∈ M → (z ∈ N' ↔
        z ∈ Vσ' ∧ ∃ y, y ∈ M ∧ y ∈ Vσ' ∧ op x' y ∈ G' ∧ op y z ∈ G'))
      dp_n2 cH er₀ hVσM hGM hxM hN2M).mp hN2_char
    rwa [hr₀Vσ, hGfix, hxfix] at h
  have hN2fix : app r₀ N2 = N2 := by
    apply ext
    intro z
    constructor
    · intro hz
      have hzM : z ∈ vRank H := hTH _ (er₀.1.app hN2M) _ hz
      exact (hN2_char z hzM).mpr ((hr₀N2_char z hzM).mp hz)
    · intro hz
      have hzM : z ∈ vRank H := hTH _ hN2M _ hz
      exact (hr₀N2_char z hzM).mpr ((hN2_char z hzM).mp hz)
  exact ⟨hN2M, hN2fix⟩

/-! ## Section 2: Public Theorems 1–6 (`Wave 125 Front C`) -/

/-- **Theorem 1 (`Wave 125 Front C`)**:
For ANY `r₀`-fixed binary relation/graph `G ∈ vRank H` (`app r₀ G = G`) and ANY
`r₀`-fixed `x ∈ vRank σ_O` (`app r₀ x = x`), the 2-step neighborhood
`N2 := sep (vRank σ_O) (fun z => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G)`
satisfies `N2 ∈ vRank H ∧ app r₀ N2 = N2`. -/
theorem oneExtendible_intI3_r0_fixed_graph_two_step_nbhd_at_fixpoint_is_r0_fixed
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
      ∀ G x, G ∈ vRank H → app r₀ G = G →
        x ∈ vRank σ_O → app r₀ x = x →
        let N2 := sep (vRank σ_O) (fun z => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G)
        N2 ∈ vRank H ∧ app r₀ N2 = N2 := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσH, _, hr₀Vσ,
    _, _, _, _⟩ := oneExtendible_w125_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun G x hGM hGfix hxσ hxfix =>
      two_step_nbhd_r0_fixed_w125 cH er₀ hσH hr₀Vσ hGM hGfix hxσ hxfix⟩

/-- **Theorem 2 (`Wave 125 Front C`)**:
If `N2` is rank-bounded (`∃ n, n ∈ omega V ∧ ∀ z, z ∈ N2 → z ∈ vRank (app dSeq n)`),
then `∀ z, z ∈ N2 → z ∈ vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_graph_bounded_two_step_nbhd_in_vDeltaStar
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
      ∀ G x, G ∈ vRank H → app r₀ G = G →
        x ∈ vRank σ_O → app r₀ x = x →
        let N2 := sep (vRank σ_O) (fun z => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G)
        (∃ n, n ∈ omega V ∧ ∀ z, z ∈ N2 → z ∈ vRank (app dSeq n)) →
        ∀ z, z ∈ N2 → z ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσH, _, hr₀Vσ,
    _, hd_in_σ, hV_shift, _⟩ := oneExtendible_w125_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun G x hGM hGfix hxσ hxfix hbd => ?_⟩
  obtain ⟨hN2M, hN2fix⟩ :=
    two_step_nbhd_r0_fixed_w125 cH er₀ hσH hr₀Vσ hGM hGfix hxσ hxfix
  obtain ⟨n, hn, hsub⟩ := hbd
  exact r0_fixed_set_bounded_in_vDeltaStar_w125 cH er₀ hσH hd_in_σ hV_shift hN2M hN2fix hn hsub

/-- **Theorem 3 (`Wave 125 Front C`, `⊢ False`)**:
Refutes `N2` being rank-bounded while containing an element `z ∈ V_{σ_O} \ V_{δ*}`. -/
theorem no_1extendible_intI3_with_r0_fixed_graph_bounded_two_step_nbhd_hitting_annulus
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
      ∀ G x z, G ∈ vRank H → app r₀ G = G →
        x ∈ vRank σ_O → app r₀ x = x →
        let N2 := sep (vRank σ_O) (fun w => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y w ∈ G)
        (∃ n, n ∈ omega V ∧ ∀ w, w ∈ N2 → w ∈ vRank (app dSeq n)) →
        z ∈ N2 → z ∉ vRank (app dSeq ∅) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_graph_bounded_two_step_nbhd_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun G x z hGM hGfix hxσ hxfix hbd hzN2 hznot =>
      hznot (hthm G x hGM hGfix hxσ hxfix hbd z hzN2)⟩

/-- **Theorem 4 (`Wave 125 Front C`)**:
For ANY `r₀`-fixed `G ∈ vRank H` and `r₀`-fixed `x ∈ vRank σ_O`, if `y ∈ vRank σ_O` is
the UNIQUE out-neighbor of `x` in `V_{σ_O}`
(`op x y ∈ G ∧ ∀ y', y' ∈ vRank σ_O → op x y' ∈ G → y' = y`),
then `app r₀ y = y ∧ y ∈ vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_graph_unique_out_neighbor_of_fixpoint_in_vDeltaStar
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
      ∀ G x y, G ∈ vRank H → app r₀ G = G →
        x ∈ vRank σ_O → app r₀ x = x →
        y ∈ vRank σ_O →
        op x y ∈ G →
        (∀ y', y' ∈ vRank σ_O → op x y' ∈ G → y' = y) →
        app r₀ y = y ∧ y ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hr₀Vσ,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w125_setup oκ oH ep cp hq cqc hcκ
  let σ_O := un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun G x y hGM hGfix hxσ hxfix hyσ hmem huniq => ?_⟩
  have hxM : x ∈ vRank H := hTH _ hVσM _ hxσ
  have hyM : y ∈ vRank H := hTH _ hVσM _ hyσ
  have dp_wit : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun _ i => i.2 ∈ i.1.1.1.2 ∧ op i.1.2 i.2 ∈ i.1.1.2) :=
    UP.and (UP.mem .last UT.last.old.old.old)
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old)
  have hry : app (app p t₀) y ∈ vRank σ_O ∧ op x (app (app p t₀) y) ∈ G := by
    have h := (up_emb4_w125
      (p := fun _ Vσ' G' x' y' => y' ∈ Vσ' ∧ op x' y' ∈ G')
      dp_wit cH er₀ hVσM hGM hxM hyM).mp ⟨hyσ, hmem⟩
    rwa [hr₀Vσ, hGfix, hxfix] at h
  have hyfix : app (app p t₀) y = y := huniq _ hry.1 hry.2
  exact ⟨hyfix, r0_fixed_elem_in_vSigmaO_in_vDeltaStar_w125 cH er₀ oσ hσH
    hd_ord hd_in_σ hV_shift hσ_cov hyσ hyfix⟩

/-- **Theorem 5 (`Wave 125 Front C`, `⊢ False`)**:
Refutes `x`'s unique out-neighbor `y` lying in `V_{σ_O} \ V_{δ*}`. -/
theorem no_1extendible_intI3_with_r0_fixed_graph_unique_out_neighbor_in_annulus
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
      ∀ G x y, G ∈ vRank H → app r₀ G = G →
        x ∈ vRank σ_O → app r₀ x = x →
        y ∈ vRank σ_O →
        op x y ∈ G →
        (∀ y', y' ∈ vRank σ_O → op x y' ∈ G → y' = y) →
        y ∉ vRank (app dSeq ∅) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_graph_unique_out_neighbor_of_fixpoint_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun G x y hGM hGfix hxσ hxfix hyσ hmem huniq hynot =>
      hynot (hthm G x y hGM hGfix hxσ hxfix hyσ hmem huniq).2⟩

/-- **Theorem 6 (`Wave 125 Front C`, `⊢ False`)**:
Refutes `N2` being nonempty yet disjoint from `vRank (app dSeq ∅)`. -/
theorem no_1extendible_intI3_with_r0_fixed_graph_nonempty_two_step_nbhd_disjoint_from_vDeltaStar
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
      ∀ G x, G ∈ vRank H → app r₀ G = G →
        x ∈ vRank σ_O → app r₀ x = x →
        let N2 := sep (vRank σ_O) (fun z => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G)
        (∃ z, z ∈ N2) →
        (∀ z, z ∈ N2 → z ∉ vRank (app dSeq ∅)) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hr₀Vσ,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w125_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun G x hGM hGfix hxσ hxfix hne hdisj => ?_⟩
  obtain ⟨hN2M, hN2fix⟩ :=
    two_step_nbhd_r0_fixed_w125 cH er₀ hσH hr₀Vσ hGM hGfix hxσ hxfix
  have hN2sub : ∀ z, z ∈ sep (vRank (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))))
      (fun z => ∃ y, y ∈ vRank (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))) ∧ op x y ∈ G ∧ op y z ∈ G) →
      z ∈ vRank (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))) :=
    fun z hz => ((mem_sep (by definable)).mp hz).1
  obtain ⟨z, hz⟩ := hne
  exact r0_fixed_subset_disjoint_from_vDeltaStar_empty_w125
    cH er₀ oσ hσH hd_ord hd_in_σ hV_shift hσ_cov hN2M hN2fix hN2sub hdisj z hz

end OneExtendibleTRSigmaOGraphAndPathClosureCliff

/-! ## Section 3: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_graph_two_step_nbhd_at_fixpoint_is_r0_fixed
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
        ∀ G x, G ∈ vRank H → app r₀ G = G →
          x ∈ vRank σ_O → app r₀ x = x →
          let N2 := sep (vRank σ_O) (fun z => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G)
          N2 ∈ vRank H ∧ app r₀ N2 = N2 :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_graph_two_step_nbhd_at_fixpoint_is_r0_fixed
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_graph_bounded_two_step_nbhd_in_vDeltaStar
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
        ∀ G x, G ∈ vRank H → app r₀ G = G →
          x ∈ vRank σ_O → app r₀ x = x →
          let N2 := sep (vRank σ_O) (fun z => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G)
          (∃ n, n ∈ omega V ∧ ∀ z, z ∈ N2 → z ∈ vRank (app dSeq n)) →
          ∀ z, z ∈ N2 → z ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_graph_bounded_two_step_nbhd_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_graph_bounded_two_step_nbhd_hitting_annulus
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
        ∀ G x z, G ∈ vRank H → app r₀ G = G →
          x ∈ vRank σ_O → app r₀ x = x →
          let N2 := sep (vRank σ_O) (fun w => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y w ∈ G)
          (∃ n, n ∈ omega V ∧ ∀ w, w ∈ N2 → w ∈ vRank (app dSeq n)) →
          z ∈ N2 → z ∉ vRank (app dSeq ∅) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_graph_bounded_two_step_nbhd_hitting_annulus
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_graph_unique_out_neighbor_of_fixpoint_in_vDeltaStar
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
        ∀ G x y, G ∈ vRank H → app r₀ G = G →
          x ∈ vRank σ_O → app r₀ x = x →
          y ∈ vRank σ_O →
          op x y ∈ G →
          (∀ y', y' ∈ vRank σ_O → op x y' ∈ G → y' = y) →
          app r₀ y = y ∧ y ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_graph_unique_out_neighbor_of_fixpoint_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_graph_unique_out_neighbor_in_annulus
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
        ∀ G x y, G ∈ vRank H → app r₀ G = G →
          x ∈ vRank σ_O → app r₀ x = x →
          y ∈ vRank σ_O →
          op x y ∈ G →
          (∀ y', y' ∈ vRank σ_O → op x y' ∈ G → y' = y) →
          y ∉ vRank (app dSeq ∅) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_graph_unique_out_neighbor_in_annulus
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_graph_nonempty_two_step_nbhd_disjoint_from_vDeltaStar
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
        ∀ G x, G ∈ vRank H → app r₀ G = G →
          x ∈ vRank σ_O → app r₀ x = x →
          let N2 := sep (vRank σ_O) (fun z => ∃ y, y ∈ vRank σ_O ∧ op x y ∈ G ∧ op y z ∈ G)
          (∃ z, z ∈ N2) →
          (∀ z, z ∈ N2 → z ∉ vRank (app dSeq ∅)) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_graph_nonempty_two_step_nbhd_disjoint_from_vDeltaStar
      oκ oH ep cp hq cqc hcκ

end
end Bk
