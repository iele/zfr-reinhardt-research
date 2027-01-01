import OneExtendibleTRSigmaOBijectionAndCardinalRigidityCliff

/-!
# Pure-`ZF` Wave 125 Front D: `r₀`-Fixed Function Fiber `f⁻¹({b})` Rigidity Cliff on `V_{σ_O}`
(`Wave 125`, 85th `extendible_cliff/` Module)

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
`app r₀ f = f`) and any `r₀`-fixed `b ∈ vRank σ_O` (`app r₀ b = b`), let
`Fib := sep (vRank σ_O) (fun x => app f x = b)`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_fn_fiber_at_fixpoint_is_r0_fixed`**:
   `Fib ∈ vRank H ∧ app r₀ Fib = Fib`.
2. **`oneExtendible_intI3_r0_fixed_fn_nonempty_fiber_at_fixpoint_meets_vDeltaStar`**:
   If `∃ x ∈ vRank σ_O, app f x = b`, then `∃ y ∈ vRank (app dSeq ∅), app f y = b`.
3. **`no_1extendible_intI3_with_r0_fixed_fn_fiber_at_fixpoint_annulus_only`** (`⊢ False`):
   Refutes `∃ x ∈ vRank σ_O, app f x = b` while `∀ y ∈ vRank (app dSeq ∅), app f y ≠ b`.
4. **`oneExtendible_intI3_r0_fixed_fn_bounded_fiber_at_fixpoint_in_vDeltaStar`**:
   If `∃ n ∈ omega V, ∀ x ∈ Fib, x ∈ vRank (app dSeq n)`, then
   `∀ x ∈ Fib, x ∈ vRank (app dSeq ∅)`.
5. **`oneExtendible_intI3_r0_fixed_fn_fiber_meeting_annulus_hits_every_shell`**:
   If `∃ x ∈ Fib, x ∉ vRank (app dSeq ∅)`, then
   `∀ n ∈ omega V, ∃ z ∈ Fib, z ∈ vRank (app dSeq (succ n)) ∧ z ∉ vRank (app dSeq n)`.
6. **`no_1extendible_intI3_with_r0_fixed_fn_fiber_at_fixpoint_splitting_rank_shells`** (`⊢ False`):
   Refutes `Fib` meeting rank shell `m ∈ omega V` while missing rank shell `n ∈ omega V`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOFiberAndPreimageRigidityCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Minimal Elementarity & `σ_O` / `dSeq` Helpers (`Wave 125 Front D`) -/

private theorem up_emb1_w125d {p : V → V → Prop}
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
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more) ((), app r x) := (InM.nil _ ()).more (er.1.app hx)
  have hvM : ∀ k, v ((), x) k ∈ vRank H := fun _ => hx
  have h3 := er.2 φ (v ((), x)) hvM
  have hfun : (fun k => app r (v ((), x) k)) = v ((), app r x) := by funext _; rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem up_emb2_w125d {p : V → V → V → Prop}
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

private theorem up_emb3_w125d {p : V → V → V → V → Prop}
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

private theorem up_emb4_w125d {p : V → V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more.more (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {H r x y z w : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hz : z ∈ vRank H) (hw : w ∈ vRank H) :
    p (vRank H) x y z w ↔ p (vRank H) (app r x) (app r y) (app r z) (app r w) := by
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
  have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more) (((((), x), y), z), w) :=
    ((((InM.nil _ ()).more hx).more hy).more hz).more hw
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more)
      (((((), app r x), app r y), app r z), app r w) :=
    ((((InM.nil _ ()).more (er.1.app hx)).more (er.1.app hy)).more (er.1.app hz)).more (er.1.app hw)
  have hvM : ∀ k, v (((((), x), y), z), w) k ∈ vRank H := fun k =>
    match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz | ⟨3, _⟩ => hw
  have h3 := er.2 φ (v (((((), x), y), z), w)) hvM
  have hfun : (fun k => app r (v (((((), x), y), z), w) k)) =
      v (((((), app r x), app r y), app r z), app r w) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem elem_app_eq_w125d {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_w125d (p := fun _ f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_w125d (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_w125d {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_w125d (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

private theorem elem_fixes_empty_w125d {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) :
    app r ∅ = ∅ := by
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have h1 : ∀ z, z ∈ vRank H → z ∉ app r ∅ :=
    (up_emb1_w125d (p := fun M x => ∀ z, z ∈ M → z ∉ x)
      (UP.all (UP.neg (UP.mem .last UT.last.old))) cH er h0M).mp (fun z _ => not_mem_empty z)
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  exact ext fun z => ⟨fun hz => (h1 z (hTH _ (er.1.app h0M) _ hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_preserves_succ_w125d {H r n : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hnω : n ∈ omega V) :
    app r (succ n) = succ (app r n) := by
  have hnM : n ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem hnω)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem (succ_mem_omega hnω))
  exact (up_emb2_w125d (p := fun _ a b => b = succ a)
    (UP.isSucc (fun _ h => h.trans) UT.last.old .last) cH er hnM hsnM).mp rfl

private theorem elem_fixes_nat_w125d {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) :
    ∀ n, n ∈ omega V → app r n = n :=
  omega_induction (fun n => app r n = n) (by definable)
    (elem_fixes_empty_w125d cH er)
    (fun n hn ih => by rw [elem_preserves_succ_w125d cH er hn, ih])

private theorem elem_fixes_omega_w125d {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) :
    app r (omega V) = omega V := by
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact (up_emb1_w125d (p := fun _ z => z = omega V)
    (UP.isOmega (fun _ h => h.trans) .last) cH er hωM).mp rfl

/-- Master Wave 125 Front D setup:
provides `t₀, x₀, δstar`, `r₀ := app p t₀`, `σ_O`, `dSeq`, together with:
- `ClosedRank H`, `Elementary (vRank H) r₀`, `Ord σ_O`, `σ_O ∈ H`,
- `app r₀ (vRank σ_O) = vRank σ_O`,
- `∀ n ∈ omega V, Ord (app dSeq n) ∧ app dSeq n ∈ σ_O`,
- `∀ α ∈ σ_O, ∃ n ∈ omega V, α ∈ app dSeq n`,
- `∀ n ∈ omega V, app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n))`,
- `∀ n ∈ omega V, app dSeq n ∈ app dSeq (succ n)`. -/
private theorem oneExtendible_w125d_setup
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
      app r₀ (vRank σ_O) = vRank σ_O ∧
      (∀ n, n ∈ omega V → Ord (app dSeq n) ∧ app dSeq n ∈ σ_O) ∧
      (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n) ∧
      (∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n))) ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n)) := by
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
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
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
    have h := elem_app_eq_w125d cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hd_asc : ∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n) := fun n hn => by
    rw [hd_eq_ρ n hn, hd_eq_ρ (succ n) (succ_mem_omega hn)]; exact hasc n hn
  have hrVdn : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)) :=
    fun n hn => by
      have hdnH : app dSeq n ∈ H := oH.mem_trans hσH (hd_in_σ n hn)
      rw [elem_preserves_vRank_w125d cH er₀ (hd_ord n hn) hdnH
        (by rw [← hds n hn]; exact hd_ord (succ n) (succ_mem_omega hn)), ← hds n hn]
  have hd_fun : IsFun dSeq (omega V) σ_O := by
    unfold dSeq iterOrdSeq
    exact omegaRec_fun dr₀ (by rw [← hd0]; exact hd_in_σ ∅ empty_mem_omega)
      (fun x hx => by
        obtain ⟨n, hn, hxn⟩ := hσ_cov x hx
        have hxM : x ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH hx)
        have hdnM : app dSeq n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ n hn))
        have h := (up_emb2_w125d (p := fun _ a b => a ∈ b) (UP.mem UT.last.old .last)
          cH er₀ hxM hdnM).mp hxn
        rw [← hds n hn] at h
        exact oσ.1 _ (hd_in_σ (succ n) (succ_mem_omega hn)) _ h)
  have hωM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hdSeqM : dSeq ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hωM hσM) dSeq (mem_funcs.mpr hd_fun)
  have hω_fix : app r₀ (omega V) = omega V := elem_fixes_omega_w125d cH er₀
  have hr₀_σ : app r₀ σ_O = σ_O := by
    -- We define σ_O directly using `∀ α, α ∈ vRank H → (α ∈ σ_O ↔ ∃ n ∈ ω, ∃ γ, op n γ ∈ dSeq ∧ α ∈ γ)`.
    have hdef : ∀ α, α ∈ vRank H →
        (α ∈ σ_O ↔ ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ γ, γ ∈ vRank H ∧ op n γ ∈ dSeq ∧ α ∈ γ) := by
      intro α _
      constructor
      · intro hα
        obtain ⟨n, hn, hαn⟩ := hσ_cov α hα
        exact ⟨n, ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn), hn,
          app dSeq n, ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ n hn)),
          hd_fun.op_mem.mpr ⟨hn, rfl⟩, hαn⟩
      · intro ⟨n, _, hn, γ, _, hop, hαγ⟩
        have hγ : γ = app dSeq n := (hd_fun.op_mem.mp hop).2
        rw [hγ] at hαγ
        exact oσ.1 _ (hd_in_σ n hn) α hαγ
    have hdef' : ∀ α, α ∈ vRank H →
        (α ∈ app r₀ σ_O ↔ ∃ n, n ∈ vRank H ∧ n ∈ app r₀ (omega V) ∧
          ∃ γ, γ ∈ vRank H ∧ op n γ ∈ app r₀ dSeq ∧ α ∈ γ) :=
      (up_emb3_w125d (p := fun M s w d =>
          ∀ α, α ∈ M → (α ∈ s ↔ ∃ n, n ∈ M ∧ n ∈ w ∧ ∃ γ, γ ∈ M ∧ op n γ ∈ d ∧ α ∈ γ))
        (UP.all (UP.iff (UP.mem .last UT.last.old.old.old)
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
            (UP.ex (UP.and
              (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old.old)
              (UP.mem UT.last.old.old .last)))))))
        cH er₀ hσM hωM hdSeqM).mp hdef
    rw [hω_fix] at hdef'
    have hfun_rd : ∀ n, n ∈ omega V → ∀ γ, γ ∈ vRank H → op n γ ∈ app r₀ dSeq → γ = app dSeq (succ n) := by
      intro n hn γ hγM hop
      have huniq_d : ∀ m, m ∈ vRank H → m ∈ omega V →
          ∀ a, a ∈ vRank H → ∀ b, b ∈ vRank H → op m a ∈ dSeq → op m b ∈ dSeq → a = b :=
        fun m _ _ a _ b _ ha hb => (hd_fun.op_mem.mp ha).2.trans (hd_fun.op_mem.mp hb).2.symm
      have huniq_rd : ∀ m, m ∈ vRank H → m ∈ app r₀ (omega V) →
          ∀ a, a ∈ vRank H → ∀ b, b ∈ vRank H → op m a ∈ app r₀ dSeq → op m b ∈ app r₀ dSeq → a = b :=
        (up_emb2_w125d (p := fun M w d =>
            ∀ m, m ∈ M → m ∈ w → ∀ a, a ∈ M → ∀ b, b ∈ M → op m a ∈ d → op m b ∈ d → a = b)
          (UP.all (UP.imp (UP.mem .last UT.last.old.old)
            (UP.all (UP.all (UP.imp
              (UP.opMem (fun _ h => h.trans) UT.last.old.old UT.last.old UT.last.old.old.old)
              (UP.imp
                (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
                (UP.eq UT.last.old .last)))))))
          cH er₀ hωM hdSeqM).mp huniq_d
      rw [hω_fix] at huniq_rd
      have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
      have hdsnM : app dSeq (succ n) ∈ vRank H :=
        ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ (succ n) (succ_mem_omega hn)))
      have hmem_dsn : op n (app dSeq (succ n)) ∈ app r₀ dSeq := by
        have h := (up_emb3_w125d (p := fun _ d m a => op m a ∈ d)
          (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old)
          cH er₀ hdSeqM hnM (ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ n hn)))).mp
          (hd_fun.op_mem.mpr ⟨hn, rfl⟩)
        rwa [elem_fixes_nat_w125d cH er₀ n hn, ← hds n hn] at h
      exact huniq_rd n hnM hn γ hγM (app dSeq (succ n)) hdsnM hop hmem_dsn
    exact ext fun α => by
      constructor
      · intro hα
        have hαM : α ∈ vRank H := hTH _ (er₀.1.app hσM) _ hα
        obtain ⟨n, _, hn, γ, hγM, hop, hαγ⟩ := (hdef' α hαM).mp hα
        have hγ := hfun_rd n hn γ hγM hop
        rw [hγ] at hαγ
        exact oσ.1 _ (hd_in_σ (succ n) (succ_mem_omega hn)) α hαγ
      · intro hα
        have hαM : α ∈ vRank H := hTH _ hσM _ hα
        obtain ⟨n, hn, hαn⟩ := hσ_cov α hα
        have hαsn : α ∈ app dSeq (succ n) := (hd_ord (succ n) (succ_mem_omega hn)).1 _ (hd_asc n hn) α hαn
        have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
        have hdsnM : app dSeq (succ n) ∈ vRank H :=
          ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ (succ n) (succ_mem_omega hn)))
        have hmem_dsn : op n (app dSeq (succ n)) ∈ app r₀ dSeq := by
          have h := (up_emb3_w125d (p := fun _ d m a => op m a ∈ d)
            (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old)
            cH er₀ hdSeqM hnM (ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ n hn)))).mp
            (hd_fun.op_mem.mpr ⟨hn, rfl⟩)
          rwa [elem_fixes_nat_w125d cH er₀ n hn, ← hds n hn] at h
        exact (hdef' α hαM).mpr ⟨n, hnM, hn, app dSeq (succ n), hdsnM, hmem_dsn, hαsn⟩
  have hr₀_Vσ : app r₀ (vRank σ_O) = vRank σ_O := by
    rw [elem_preserves_vRank_w125d cH er₀ oσ hσH (by rw [hr₀_σ]; exact oσ), hr₀_σ]
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hr₀_Vσ,
    fun n hn => ⟨hd_ord n hn, hd_in_σ n hn⟩, hσ_cov, hrVdn, hd_asc⟩

/-! ## Section 2: General `r₀`-Fixed Subset Rigidity Lemmas on `V_{σ_O}` -/

private theorem fiber_mem_and_fixed_w125d
    {H r₀ σ_O f b : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (_oσ : Ord σ_O) (hσH : σ_O ∈ H) (hr₀_Vσ : app r₀ (vRank σ_O) = vRank σ_O)
    (hfM : f ∈ vRank H) (hfunf : IsFun f (vRank σ_O) (vRank σ_O)) (hffix : app r₀ f = f)
    (hbσ : b ∈ vRank σ_O) (hbfix : app r₀ b = b) :
    let Fib := sep (vRank σ_O) (fun x => app f x = b)
    Fib ∈ vRank H ∧ app r₀ Fib = Fib := by
  intro Fib
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank cH.ord hσH
  have hFib_sub : Fib ⊆ vRank σ_O := fun x hx => ((mem_sep (by definable)).mp hx).1
  have hFibM : Fib ∈ vRank H := hcl.2.2.2.2 hVσM hFib_sub
  have hbM : b ∈ vRank H := hTH _ hVσM _ hbσ
  have hdef : ∀ x, x ∈ vRank H → (x ∈ Fib ↔ x ∈ vRank σ_O ∧ op x b ∈ f) := by
    intro x _
    constructor
    · intro hx
      obtain ⟨hxσ, hfxb⟩ := (mem_sep (by definable)).mp hx
      exact ⟨hxσ, hfunf.op_mem.mpr ⟨hxσ, hfxb.symm⟩⟩
    · intro ⟨hxσ, hop⟩
      exact (mem_sep (by definable)).mpr ⟨hxσ, (hfunf.op_mem.mp hop).2.symm⟩
  have hdef' : ∀ x, x ∈ vRank H →
      (x ∈ app r₀ Fib ↔ x ∈ app r₀ (vRank σ_O) ∧ op x (app r₀ b) ∈ app r₀ f) :=
    (up_emb4_w125d (p := fun M F Vσ f' b' =>
        ∀ x, x ∈ M → (x ∈ F ↔ x ∈ Vσ ∧ op x b' ∈ f'))
      (UP.all (UP.iff (UP.mem .last UT.last.old.old.old.old)
        (UP.and (UP.mem .last UT.last.old.old.old)
          (UP.opMem (fun _ h => h.trans) .last UT.last.old UT.last.old.old))))
      cH er₀ hFibM hVσM hfM hbM).mp hdef
  rw [hr₀_Vσ, hbfix, hffix] at hdef'
  refine ⟨hFibM, ext fun x => ?_⟩
  constructor
  · intro hx
    exact (hdef x (hTH _ (er₀.1.app hFibM) _ hx)).mpr ((hdef' x (hTH _ (er₀.1.app hFibM) _ hx)).mp hx)
  · intro hx
    exact (hdef' x (hTH _ hFibM _ hx)).mpr ((hdef x (hTH _ hFibM _ hx)).mp hx)

private theorem r0_fixed_sub_shell_shift_w125d
    {H r₀ σ_O dSeq S n : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hσH : σ_O ∈ H)
    (hd_in_σ : ∀ k, k ∈ omega V → app dSeq k ∈ σ_O)
    (hrVdn : ∀ k, k ∈ omega V → app r₀ (vRank (app dSeq k)) = vRank (app dSeq (succ k)))
    (hSM : S ∈ vRank H) (hSfix : app r₀ S = S)
    (hnω : n ∈ omega V) :
    (∃ z, z ∈ S ∧ z ∈ vRank (app dSeq (succ n)) ∧ z ∉ vRank (app dSeq n)) ↔
    (∃ z, z ∈ S ∧ z ∈ vRank (app dSeq (succ (succ n))) ∧ z ∉ vRank (app dSeq (succ n))) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hVnM : vRank (app dSeq n) ∈ vRank H :=
    vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ n hnω))
  have hVsnM : vRank (app dSeq (succ n)) ∈ vRank H :=
    vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_in_σ (succ n) (succ_mem_omega hnω)))
  have h1 := up_emb3_w125d (p := fun M S' A B => ∃ z, z ∈ M ∧ z ∈ S' ∧ z ∈ B ∧ z ∉ A)
    (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
      (UP.and (UP.mem .last UT.last.old) (UP.neg (UP.mem .last UT.last.old.old)))))
    cH er₀ hSM hVnM hVsnM
  rw [hSfix, hrVdn n hnω, hrVdn (succ n) (succ_mem_omega hnω)] at h1
  constructor
  · intro ⟨z, hzS, hzsn, hzn⟩
    have hzM : z ∈ vRank H := hTH _ hSM _ hzS
    obtain ⟨w, _, hwS, hwssn, hwsn⟩ := h1.mp ⟨z, hzM, hzS, hzsn, hzn⟩
    exact ⟨w, hwS, hwssn, hwsn⟩
  · intro ⟨w, hwS, hwssn, hwsn⟩
    have hwM : w ∈ vRank H := hTH _ hSM _ hwS
    obtain ⟨z, _, hzS, hzsn, hzn⟩ := h1.mpr ⟨w, hwM, hwS, hwssn, hwsn⟩
    exact ⟨z, hzS, hzsn, hzn⟩

private theorem r0_fixed_sub_shell_all_iff_w125d
    {H r₀ σ_O dSeq S : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hσH : σ_O ∈ H)
    (hd_in_σ : ∀ k, k ∈ omega V → app dSeq k ∈ σ_O)
    (hrVdn : ∀ k, k ∈ omega V → app r₀ (vRank (app dSeq k)) = vRank (app dSeq (succ k)))
    (hSM : S ∈ vRank H) (hSfix : app r₀ S = S) :
    ∀ n, n ∈ omega V →
      ((∃ z, z ∈ S ∧ z ∈ vRank (app dSeq (succ n)) ∧ z ∉ vRank (app dSeq n)) ↔
       (∃ z, z ∈ S ∧ z ∈ vRank (app dSeq (succ ∅)) ∧ z ∉ vRank (app dSeq ∅))) :=
  omega_induction
    (fun n => (∃ z, z ∈ S ∧ z ∈ vRank (app dSeq (succ n)) ∧ z ∉ vRank (app dSeq n)) ↔
              (∃ z, z ∈ S ∧ z ∈ vRank (app dSeq (succ ∅)) ∧ z ∉ vRank (app dSeq ∅)))
    (by definable)
    Iff.rfl
    (fun n hn ih =>
      (r0_fixed_sub_shell_shift_w125d cH er₀ hσH hd_in_σ hrVdn hSM hSfix hn).symm.trans ih)

private theorem hzero_or_succ_w125d :
    ∀ n, n ∈ omega V → n = ∅ ∨ ∃ m, m ∈ omega V ∧ n = succ m :=
  omega_induction (fun n => n = ∅ ∨ ∃ m, m ∈ omega V ∧ n = succ m) (by definable)
    (Or.inl rfl) (fun m hm _ => Or.inr ⟨m, hm, rfl⟩)

/-! ## Section 3: Public Theorems 1–6 (`Wave 125 Front D`) -/

/-- **Theorem 1 (`Wave 125 Front D`)**:
For ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f (vRank σ_O) (vRank σ_O)`, `app r₀ f = f`)
and ANY `r₀`-fixed `b ∈ vRank σ_O` (`app r₀ b = b`), the fiber
`Fib := sep (vRank σ_O) (fun x => app f x = b)` satisfies `Fib ∈ vRank H ∧ app r₀ Fib = Fib`. -/
theorem oneExtendible_intI3_r0_fixed_fn_fiber_at_fixpoint_is_r0_fixed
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
      ∀ f b, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        b ∈ vRank σ_O → app r₀ b = b →
        let Fib := sep (vRank σ_O) (fun x => app f x = b)
        Fib ∈ vRank H ∧ app r₀ Fib = Fib := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hr₀_Vσ, _, _, _, _⟩ :=
    oneExtendible_w125d_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f b hfM hfunf hffix hbσ hbfix =>
      fiber_mem_and_fixed_w125d cH er₀ oσ hσH hr₀_Vσ hfM hfunf hffix hbσ hbfix⟩

/-- **Theorem 2 (`Wave 125 Front D`)**:
Every nonempty fiber `f⁻¹({b})` of an `r₀`-fixed function `f : V_{σ_O} → V_{σ_O}` at an
`r₀`-fixed value `b ∈ V_{σ_O}` MUST intersect `V_{δ*}` (`vRank (app dSeq ∅)`). -/
theorem oneExtendible_intI3_r0_fixed_fn_nonempty_fiber_at_fixpoint_meets_vDeltaStar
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
      ∀ f b, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        b ∈ vRank σ_O → app r₀ b = b →
        (∃ x, x ∈ vRank σ_O ∧ app f x = b) →
        ∃ y, y ∈ vRank (app dSeq ∅) ∧ app f y = b := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hr₀_Vσ, hd_info, hσ_cov, hrVdn, _⟩ :=
    oneExtendible_w125d_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq f b hfM hfunf hffix hbσ hbfix ⟨x, hxσ, hfxb⟩
  let Fib := sep (vRank σ_O) (fun w => app f w = b)
  obtain ⟨hFibM, hFibfix⟩ := fiber_mem_and_fixed_w125d cH er₀ oσ hσH hr₀_Vσ hfM hfunf hffix hbσ hbfix
  have hTH : TransSet (vRank H) := trans_vRank oH
  obtain ⟨α, hασ, hx_sub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n₀, hn₀, hαn₀⟩ := hσ_cov α hασ
  have hxn₀ : x ∈ vRank (app dSeq n₀) :=
    (mem_vRank_iff (hd_info n₀ hn₀).1).mpr ⟨α, hαn₀, hx_sub⟩
  have hxFib : x ∈ Fib := (mem_sep (by definable)).mpr ⟨hxσ, hfxb⟩
  let T := sep (omega V) (fun n => ∃ w, w ∈ Fib ∧ w ∈ vRank (app dSeq n))
  have hTne : T ≠ ∅ := fun he =>
    not_mem_empty n₀ (he ▸ (mem_sep (by definable)).mpr ⟨hn₀, x, hxFib, hxn₀⟩)
  obtain ⟨n, hnT, hmin⟩ := foundation hTne
  obtain ⟨hnω, w, hwFib, hwn⟩ := (mem_sep (by definable)).mp hnT
  rcases hzero_or_succ_w125d n hnω with rfl | ⟨m, hmω, rfl⟩
  · exact ⟨w, hwn, ((mem_sep (by definable)).mp hwFib).2⟩
  · have hVmM : vRank (app dSeq m) ∈ vRank H :=
      vRank_mem_vRank oH (oH.mem_trans hσH (hd_info m hmω).2)
    have h1 := up_emb2_w125d (p := fun M F A => ∃ z, z ∈ M ∧ z ∈ F ∧ z ∈ A)
      (UP.ex (UP.and (UP.mem .last UT.last.old.old) (UP.mem .last UT.last.old)))
      cH er₀ hFibM hVmM
    rw [hFibfix, hrVdn m hmω] at h1
    obtain ⟨z, _, hzFib, hzm⟩ := h1.mpr ⟨w, hTH _ hFibM _ hwFib, hwFib, hwn⟩
    exact (hmin m (self_mem_succ m) ((mem_sep (by definable)).mpr ⟨hmω, z, hzFib, hzm⟩)).elim

/-- **Theorem 3 (`Wave 125 Front D`)**:
Refutes any `r₀`-fixed function `f : V_{σ_O} → V_{σ_O}` and `r₀`-fixed `b ∈ V_{σ_O}`
whose fiber `f⁻¹({b})` is nonempty yet misses `V_{δ*}` (annulus-only fiber). -/
theorem no_1extendible_intI3_with_r0_fixed_fn_fiber_at_fixpoint_annulus_only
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
      ∀ f b, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        b ∈ vRank σ_O → app r₀ b = b →
        (∃ x, x ∈ vRank σ_O ∧ app f x = b) →
        (∀ y, y ∈ vRank (app dSeq ∅) → app f y ≠ b) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hcl⟩ :=
    oneExtendible_intI3_r0_fixed_fn_nonempty_fiber_at_fixpoint_meets_vDeltaStar oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f b hfM hfunf hffix hbσ hbfix hex hnone => by
      obtain ⟨y, hyd, hfyb⟩ := hcl f b hfM hfunf hffix hbσ hbfix hex
      exact hnone y hyd hfyb⟩

/-- **Theorem 4 (`Wave 125 Front D`)**:
If the fiber `Fib := f⁻¹({b})` is rank-bounded (`∃ n ∈ omega V, ∀ x ∈ Fib, x ∈ vRank (app dSeq n)`),
then `Fib ⊆ vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_fn_bounded_fiber_at_fixpoint_in_vDeltaStar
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
      ∀ f b, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        b ∈ vRank σ_O → app r₀ b = b →
        let Fib := sep (vRank σ_O) (fun x => app f x = b)
        (∃ n, n ∈ omega V ∧ ∀ x, x ∈ Fib → x ∈ vRank (app dSeq n)) →
        ∀ x, x ∈ Fib → x ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hr₀_Vσ, hd_info, _, hrVdn, _⟩ :=
    oneExtendible_w125d_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq f b hfM hfunf hffix hbσ hbfix Fib ⟨n₀, hn₀, hbdd⟩
  obtain ⟨hFibM, hFibfix⟩ := fiber_mem_and_fixed_w125d cH er₀ oσ hσH hr₀_Vσ hfM hfunf hffix hbσ hbfix
  have hTH : TransSet (vRank H) := trans_vRank oH
  let T := sep (omega V) (fun n => ∀ x, x ∈ Fib → x ∈ vRank (app dSeq n))
  have hTne : T ≠ ∅ := fun he =>
    not_mem_empty n₀ (he ▸ (mem_sep (by definable)).mpr ⟨hn₀, hbdd⟩)
  obtain ⟨n, hnT, hmin⟩ := foundation hTne
  obtain ⟨hnω, hnbdd⟩ := (mem_sep (by definable)).mp hnT
  rcases hzero_or_succ_w125d n hnω with rfl | ⟨m, hmω, rfl⟩
  · exact hnbdd
  · have hVmM : vRank (app dSeq m) ∈ vRank H :=
      vRank_mem_vRank oH (oH.mem_trans hσH (hd_info m hmω).2)
    have h1 := up_emb2_w125d (p := fun M F A => ∀ z, z ∈ M → z ∈ F → z ∈ A)
      (UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.mem .last UT.last.old)))
      cH er₀ hFibM hVmM
    rw [hFibfix, hrVdn m hmω] at h1
    have hmbdd : ∀ z, z ∈ Fib → z ∈ vRank (app dSeq m) :=
      fun z hz => h1.mpr (fun w _ hw => hnbdd w hw) z (hTH _ hFibM _ hz) hz
    exact (hmin m (self_mem_succ m) ((mem_sep (by definable)).mpr ⟨hmω, hmbdd⟩)).elim

/-- **Theorem 5 (`Wave 125 Front D`)**:
If `Fib := f⁻¹({b})` contains any element of the annulus `V_{σ_O} \ V_{δ*}`,
then `Fib` intersects every rank shell `V_{dSeq(n+1)} \ V_{dSeq(n)}` for all `n ∈ omega V`. -/
theorem oneExtendible_intI3_r0_fixed_fn_fiber_meeting_annulus_hits_every_shell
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
      ∀ f b, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        b ∈ vRank σ_O → app r₀ b = b →
        let Fib := sep (vRank σ_O) (fun x => app f x = b)
        (∃ x, x ∈ Fib ∧ x ∉ vRank (app dSeq ∅)) →
        ∀ n, n ∈ omega V →
          ∃ z, z ∈ Fib ∧ z ∈ vRank (app dSeq (succ n)) ∧ z ∉ vRank (app dSeq n) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hr₀_Vσ, hd_info, hσ_cov, hrVdn, _⟩ :=
    oneExtendible_w125d_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq f b hfM hfunf hffix hbσ hbfix Fib ⟨x, hxFib, hxout⟩ n hnω
  obtain ⟨hFibM, hFibfix⟩ := fiber_mem_and_fixed_w125d cH er₀ oσ hσH hr₀_Vσ hfM hfunf hffix hbσ hbfix
  have hxσ : x ∈ vRank σ_O := ((mem_sep (by definable)).mp hxFib).1
  obtain ⟨α, hασ, hx_sub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n₀, hn₀, hαn₀⟩ := hσ_cov α hασ
  have hxn₀ : x ∈ vRank (app dSeq n₀) :=
    (mem_vRank_iff (hd_info n₀ hn₀).1).mpr ⟨α, hαn₀, hx_sub⟩
  let T := sep (omega V) (fun k => x ∈ vRank (app dSeq k))
  have hTne : T ≠ ∅ := fun he =>
    not_mem_empty n₀ (he ▸ (mem_sep (by definable)).mpr ⟨hn₀, hxn₀⟩)
  obtain ⟨k, hkT, hmin⟩ := foundation hTne
  obtain ⟨hkω, hxk⟩ := (mem_sep (by definable)).mp hkT
  rcases hzero_or_succ_w125d k hkω with rfl | ⟨m, hmω, rfl⟩
  · exact (hxout hxk).elim
  · have hxm_not : x ∉ vRank (app dSeq m) := fun hxm =>
      hmin m (self_mem_succ m) ((mem_sep (by definable)).mpr ⟨hmω, hxm⟩)
    have hiff_m := r0_fixed_sub_shell_all_iff_w125d cH er₀ hσH (fun j hj => (hd_info j hj).2)
      hrVdn hFibM hFibfix m hmω
    have hiff_n := r0_fixed_sub_shell_all_iff_w125d cH er₀ hσH (fun j hj => (hd_info j hj).2)
      hrVdn hFibM hFibfix n hnω
    exact hiff_n.mpr (hiff_m.mp ⟨x, hxFib, hxk, hxm_not⟩)

/-- **Theorem 6 (`Wave 125 Front D`)**:
Refutes `Fib := f⁻¹({b})` meeting rank shell `m ∈ omega V` while missing rank shell `n ∈ omega V`. -/
theorem no_1extendible_intI3_with_r0_fixed_fn_fiber_at_fixpoint_splitting_rank_shells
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
      ∀ f b m n, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
        b ∈ vRank σ_O → app r₀ b = b →
        m ∈ omega V → n ∈ omega V →
        let Fib := sep (vRank σ_O) (fun x => app f x = b)
        (∃ z, z ∈ Fib ∧ z ∈ vRank (app dSeq (succ m)) ∧ z ∉ vRank (app dSeq m)) →
        (∀ w, w ∈ Fib → ¬ (w ∈ vRank (app dSeq (succ n)) ∧ w ∉ vRank (app dSeq n))) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hr₀_Vσ, hd_info, _, hrVdn, _⟩ :=
    oneExtendible_w125d_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq f b m n hfM hfunf hffix hbσ hbfix hmω hnω Fib hhit hmiss
  obtain ⟨hFibM, hFibfix⟩ := fiber_mem_and_fixed_w125d cH er₀ oσ hσH hr₀_Vσ hfM hfunf hffix hbσ hbfix
  have hiff_m := r0_fixed_sub_shell_all_iff_w125d cH er₀ hσH (fun j hj => (hd_info j hj).2)
    hrVdn hFibM hFibfix m hmω
  have hiff_n := r0_fixed_sub_shell_all_iff_w125d cH er₀ hσH (fun j hj => (hd_info j hj).2)
    hrVdn hFibM hFibfix n hnω
  obtain ⟨w, hwFib, hwsn, hwn⟩ := hiff_n.mpr (hiff_m.mp hhit)
  exact hmiss w hwFib ⟨hwsn, hwn⟩

end OneExtendibleTRSigmaOFiberAndPreimageRigidityCliff

/-! ## Section 4: `Bk.ModelsZFAxioms` Lifts (`6/6` Lifts, `12/12` Exported Theorems) -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_fiber_at_fixpoint_is_r0_fixed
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
        let _dSeq := iterOrdSeq r₀ δstar
        ∀ f b, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          b ∈ vRank σ_O → app r₀ b = b →
          let Fib := sep (vRank σ_O) (fun x => app f x = b)
          Fib ∈ vRank H ∧ app r₀ Fib = Fib :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_fiber_at_fixpoint_is_r0_fixed
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_nonempty_fiber_at_fixpoint_meets_vDeltaStar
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
        ∀ f b, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          b ∈ vRank σ_O → app r₀ b = b →
          (∃ x, x ∈ vRank σ_O ∧ app f x = b) →
          ∃ y, y ∈ vRank (app dSeq ∅) ∧ app f y = b :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_nonempty_fiber_at_fixpoint_meets_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fn_fiber_at_fixpoint_annulus_only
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
        ∀ f b, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          b ∈ vRank σ_O → app r₀ b = b →
          (∃ x, x ∈ vRank σ_O ∧ app f x = b) →
          (∀ y, y ∈ vRank (app dSeq ∅) → app f y ≠ b) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fn_fiber_at_fixpoint_annulus_only
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_bounded_fiber_at_fixpoint_in_vDeltaStar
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
        ∀ f b, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          b ∈ vRank σ_O → app r₀ b = b →
          let Fib := sep (vRank σ_O) (fun x => app f x = b)
          (∃ n, n ∈ omega V ∧ ∀ x, x ∈ Fib → x ∈ vRank (app dSeq n)) →
          ∀ x, x ∈ Fib → x ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_bounded_fiber_at_fixpoint_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_fiber_meeting_annulus_hits_every_shell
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
        ∀ f b, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          b ∈ vRank σ_O → app r₀ b = b →
          let Fib := sep (vRank σ_O) (fun x => app f x = b)
          (∃ x, x ∈ Fib ∧ x ∉ vRank (app dSeq ∅)) →
          ∀ n, n ∈ omega V →
            ∃ z, z ∈ Fib ∧ z ∈ vRank (app dSeq (succ n)) ∧ z ∉ vRank (app dSeq n) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_fiber_meeting_annulus_hits_every_shell
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fn_fiber_at_fixpoint_splitting_rank_shells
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
        ∀ f b m n, f ∈ vRank H → IsFun f (vRank σ_O) (vRank σ_O) → app r₀ f = f →
          b ∈ vRank σ_O → app r₀ b = b →
          m ∈ omega V → n ∈ omega V →
          let Fib := sep (vRank σ_O) (fun x => app f x = b)
          (∃ z, z ∈ Fib ∧ z ∈ vRank (app dSeq (succ m)) ∧ z ∉ vRank (app dSeq m)) →
          (∀ w, w ∈ Fib → ¬ (w ∈ vRank (app dSeq (succ n)) ∧ w ∉ vRank (app dSeq n))) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fn_fiber_at_fixpoint_splitting_rank_shells
      oκ oH ep cp hq cqc hcκ

end
end Bk
