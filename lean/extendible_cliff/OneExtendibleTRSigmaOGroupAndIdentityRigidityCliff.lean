import OneExtendibleTRSigmaOLatticeAndBoundRigidityCliff

/-!
# Pure-`ZF` Wave 130 Front A: Monoid Identity, Absorbing-Zero, Inverse Existence & Quasigroup-Division Propagation on `V_{σ_O}`
(`Wave 130`, 107th `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

We prove in pure `ZF` that for ANY `r₀`-fixed binary operation `m ∈ vRank H`
(`app r₀ m = m`) satisfying totality & functionality on `vRank σ_O`:
- `hm_tot : ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O → app m (op x y) ∈ vRank σ_O ∧ op (op x y) (app m (op x y)) ∈ m`
- `hm_uniq : ∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ m → z = app m (op x y)`

and ANY `r₀`-fixed element `e ∈ vRank σ_O` (`app r₀ e = e`):

1. **`oneExtendible_intI3_r0_fixed_binop_left_id_on_vDeltaStar_is_left_id_on_vSigmaO`**:
   Left-identity propagates from `V_{δ*}` to ALL of `V_{σ_O}`.
2. **`oneExtendible_intI3_r0_fixed_binop_right_id_on_vDeltaStar_is_right_id_on_vSigmaO`**:
   Right-identity propagates from `V_{δ*}` to ALL of `V_{σ_O}`.
3. **`oneExtendible_intI3_r0_fixed_binop_absorbing_zero_on_vDeltaStar_is_absorbing_on_vSigmaO`**:
   Two-sided absorbing-zero propagates from `V_{δ*}` to ALL of `V_{σ_O}`.
4. **`oneExtendible_intI3_r0_fixed_binop_has_right_inverse_on_vDeltaStar_has_on_vSigmaO`**:
   Right-inverse existence propagates from `V_{δ*}` to ALL of `V_{σ_O}`.
5. **`no_1extendible_intI3_with_r0_fixed_binop_has_right_inverse_on_vDeltaStar_failing_in_vSigmaO`** (`⊢ False`):
   Refutes right-inverse existence on `V_{δ*}` failing anywhere in `V_{σ_O}`.
6. **`oneExtendible_intI3_r0_fixed_binop_quasigroup_div_on_vDeltaStar_is_quasigroup_on_vSigmaO`**:
   Quasigroup right-division solvability propagates from `V_{δ*}` to ALL of `V_{σ_O}`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOGroupAndIdentityRigidityCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Minimal Elementarity, `UP` Combinators & `σ_O` / `dSeq` Helpers (`Wave 130 Front A`) -/

private theorem up_emb1_w130a {p : V → V → Prop}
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

private theorem up_emb2_w130a {p : V → V → V → Prop}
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

private theorem up_emb3_w130a {p : V → V → V → V → Prop}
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

private theorem UP.binOpMem_w130a {Γ : Ctx V} {x y z m : V → Γ.I → V}
    (dx : UT IsVModel Γ x) (dy : UT IsVModel Γ y)
    (dz : UT IsVModel Γ z) (dm : UT IsVModel Γ m) :
    UP IsVModel Γ (fun M i => op (op (x M i) (y M i)) (z M i) ∈ m M i) := by
  have dP : UP IsVModel Γ (fun M i =>
      ∃ p, p ∈ M ∧ p = op (x M i) (y M i) ∧ op p (z M i) ∈ m M i) :=
    .ex (.and (UP.isOp (fun _ h => h.trans) dx.old dy.old .last)
      (UP.opMem (fun _ h => h.trans) .last dz.old dm.old))
  exact .congr dP (fun M hM i hi => by
    constructor
    · rintro ⟨_, _, hp, hmem⟩; exact hp ▸ hmem
    · intro hmem
      have hT : TransSet M := hM.trans
      have hpairM : op (op (x M i) (y M i)) (z M i) ∈ M := hT _ (dm.inM hM hi) _ hmem
      have hupM : up (op (x M i) (y M i)) (op (x M i) (y M i)) ∈ M :=
        hT _ hpairM _ (mem_up.mpr (Or.inl rfl))
      have hxyM : op (x M i) (y M i) ∈ M := hT _ hupM _ (mem_up.mpr (Or.inl rfl))
      exact ⟨op (x M i) (y M i), hxyM, rfl, hmem⟩)

private theorem elem_app_eq_w130a {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_w130a (p := fun _ f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_w130a (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_w130a {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_w130a (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

private theorem elem_fixes_empty_w130a {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) :
    app r ∅ = ∅ := by
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have h1 : ∀ z, z ∈ vRank H → z ∉ app r ∅ :=
    (up_emb1_w130a (p := fun M x => ∀ z, z ∈ M → z ∉ x)
      (UP.all (UP.neg (UP.mem .last UT.last.old))) cH er h0M).mp (fun z _ => not_mem_empty z)
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  exact ext fun z => ⟨fun hz => (h1 z (hTH _ (er.1.app h0M) _ hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_preserves_succ_w130a {H r n : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hnω : n ∈ omega V) :
    app r (succ n) = succ (app r n) := by
  have hnM : n ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem hnω)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem (succ_mem_omega hnω))
  exact (up_emb2_w130a (p := fun _ a b => b = succ a)
    (UP.isSucc (fun _ h => h.trans) UT.last.old .last) cH er hnM hsnM).mp rfl

private theorem elem_fixes_nat_w130a {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) :
    ∀ n, n ∈ omega V → app r n = n :=
  omega_induction (fun n => app r n = n) (by definable)
    (elem_fixes_empty_w130a cH er)
    (fun n hn ih => by rw [elem_preserves_succ_w130a cH er hn, ih])

private theorem elem_fixes_omega_w130a {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) :
    app r (omega V) = omega V := by
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact (up_emb1_w130a (p := fun _ z => z = omega V)
    (UP.isOmega (fun _ h => h.trans) .last) cH er hωM).mp rfl

private theorem oneExtendible_w130a_setup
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
      (∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n))) := by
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
    have h := elem_app_eq_w130a cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
      rw [elem_preserves_vRank_w130a cH er₀ (hd_ord n hn) hdnH
        (by rw [← hds n hn]; exact hd_ord (succ n) (succ_mem_omega hn)), ← hds n hn]
  have hd_fun : IsFun dSeq (omega V) σ_O := by
    unfold dSeq iterOrdSeq
    exact omegaRec_fun dr₀ (by rw [← hd0]; exact hd_in_σ ∅ empty_mem_omega)
      (fun x hx => by
        obtain ⟨n, hn, hxn⟩ := hσ_cov x hx
        have hxM : x ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH hx)
        have hdnM : app dSeq n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ n hn))
        have h := (up_emb2_w130a (p := fun _ a b => a ∈ b) (UP.mem UT.last.old .last)
          cH er₀ hxM hdnM).mp hxn
        rw [← hds n hn] at h
        exact oσ.1 _ (hd_in_σ (succ n) (succ_mem_omega hn)) _ h)
  have hωM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hdSeqM : dSeq ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hωM hσM) dSeq (mem_funcs.mpr hd_fun)
  have hω_fix : app r₀ (omega V) = omega V := elem_fixes_omega_w130a cH er₀
  have hr₀_σ : app r₀ σ_O = σ_O := by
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
      (up_emb3_w130a (p := fun M s w d =>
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
        (up_emb2_w130a (p := fun M w d =>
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
        have h := (up_emb3_w130a (p := fun _ d m a => op m a ∈ d)
          (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old)
          cH er₀ hdSeqM hnM (ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ n hn)))).mp
          (hd_fun.op_mem.mpr ⟨hn, rfl⟩)
        rwa [elem_fixes_nat_w130a cH er₀ n hn, ← hds n hn] at h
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
          have h := (up_emb3_w130a (p := fun _ d m a => op m a ∈ d)
            (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old)
            cH er₀ hdSeqM hnM (ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ n hn)))).mp
            (hd_fun.op_mem.mpr ⟨hn, rfl⟩)
          rwa [elem_fixes_nat_w130a cH er₀ n hn, ← hds n hn] at h
        exact (hdef' α hαM).mpr ⟨n, hnM, hn, app dSeq (succ n), hdsnM, hmem_dsn, hαsn⟩
  have hr₀_Vσ : app r₀ (vRank σ_O) = vRank σ_O := by
    rw [elem_preserves_vRank_w130a cH er₀ oσ hσH (by rw [hr₀_σ]; exact oσ), hr₀_σ]
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hr₀_Vσ,
    fun n hn => ⟨hd_ord n hn, hd_in_σ n hn⟩, hσ_cov, hrVdn⟩

/-! ## Section 2: Generic `dSeq` Descent & Covering Helpers -/

private theorem hzero_or_succ_w130a :
    ∀ n, n ∈ omega V → n = ∅ ∨ ∃ m, m ∈ omega V ∧ n = succ m :=
  omega_induction (fun n => n = ∅ ∨ ∃ m, m ∈ omega V ∧ n = succ m) (by definable)
    (Or.inl rfl) (fun m hm _ => Or.inr ⟨m, hm, rfl⟩)

private theorem vDeltaStar_sub_vSigmaO_w130a
    {σ_O dSeq : V} (oσ : Ord σ_O)
    (hd_info : ∀ n, n ∈ omega V → Ord (app dSeq n) ∧ app dSeq n ∈ σ_O) :
    vRank (app dSeq ∅) ⊆ vRank σ_O := by
  intro x hx
  obtain ⟨α, hα, hsub⟩ := (mem_vRank_iff (hd_info ∅ empty_mem_omega).1).mp hx
  exact (mem_vRank_iff oσ).mpr ⟨α, oσ.1 _ (hd_info ∅ empty_mem_omega).2 α hα, hsub⟩

private theorem vSigmaO_elem_in_dSeq_w130a
    {σ_O dSeq x : V} (oσ : Ord σ_O)
    (hd_info : ∀ n, n ∈ omega V → Ord (app dSeq n) ∧ app dSeq n ∈ σ_O)
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hx : x ∈ vRank σ_O) :
    ∃ n, n ∈ omega V ∧ x ∈ vRank (app dSeq n) := by
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp hx
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  exact ⟨n, hn, (mem_vRank_iff (hd_info n hn).1).mpr ⟨α, hαn, hsub⟩⟩

private theorem vRank_mono_w130a {α β : V} (oα : Ord α) (oβ : Ord β) (h : α ∈ β) :
    vRank α ⊆ vRank β := by
  intro x hx
  obtain ⟨γ, hγα, hsub⟩ := (mem_vRank_iff oα).mp hx
  exact (mem_vRank_iff oβ).mpr ⟨γ, oβ.1 α h γ hγα, hsub⟩

private theorem vSigmaO_pair_in_same_dSeq_w130a
    {σ_O dSeq x y : V} (oσ : Ord σ_O)
    (hd_info : ∀ n, n ∈ omega V → Ord (app dSeq n) ∧ app dSeq n ∈ σ_O)
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hx : x ∈ vRank σ_O) (hy : y ∈ vRank σ_O) :
    ∃ n, n ∈ omega V ∧ x ∈ vRank (app dSeq n) ∧ y ∈ vRank (app dSeq n) := by
  obtain ⟨n₁, hn₁, hx₁⟩ := vSigmaO_elem_in_dSeq_w130a oσ hd_info hσ_cov hx
  obtain ⟨n₂, hn₂, hy₂⟩ := vSigmaO_elem_in_dSeq_w130a oσ hd_info hσ_cov hy
  rcases (hd_info n₁ hn₁).1.trichotomy (hd_info n₂ hn₂).1 with hlt | heq | hgt
  · exact ⟨n₂, hn₂, vRank_mono_w130a (hd_info n₁ hn₁).1 (hd_info n₂ hn₂).1 hlt x hx₁, hy₂⟩
  · exact ⟨n₁, hn₁, hx₁, heq ▸ hy₂⟩
  · exact ⟨n₁, hn₁, hx₁, vRank_mono_w130a (hd_info n₂ hn₂).1 (hd_info n₁ hn₁).1 hgt y hy₂⟩

private theorem r0_fixed_binop_pred_descends_w130a
    {H r₀ σ_O dSeq m : V} {P : V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more (fun M i => P M i.1.2 i.2))
    (hsep : ∃ T : V, ∀ n, n ∈ T ↔ n ∈ omega V ∧ P (vRank H) (vRank (app dSeq n)) m)
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hσH : σ_O ∈ H)
    (hd_info : ∀ n, n ∈ omega V → Ord (app dSeq n) ∧ app dSeq n ∈ σ_O)
    (hrVdn : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hmM : m ∈ vRank H) (hmfix : app r₀ m = m)
    {n₀ : V} (hn₀ : n₀ ∈ omega V)
    (hP₀ : P (vRank H) (vRank (app dSeq n₀)) m) :
    P (vRank H) (vRank (app dSeq ∅)) m := by
  obtain ⟨T, hT⟩ := hsep
  have hTne : T ≠ ∅ := fun he =>
    not_mem_empty n₀ (he ▸ (hT n₀).mpr ⟨hn₀, hP₀⟩)
  obtain ⟨n, hnT, hmin⟩ := foundation hTne
  obtain ⟨hnω, hPn⟩ := (hT n).mp hnT
  rcases hzero_or_succ_w130a n hnω with rfl | ⟨k, hkω, rfl⟩
  · exact hPn
  · have hVkM : vRank (app dSeq k) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_info k hkω).2)
    have hiff := up_emb2_w130a dp cH er₀ hVkM hmM
    rw [hrVdn k hkω, hmfix] at hiff
    exact (hmin k (self_mem_succ k) ((hT k).mpr ⟨hkω, hiff.mpr hPn⟩)).elim

private theorem r0_fixed_binop_elem_pred_descends_w130a
    {H r₀ σ_O dSeq m e : V} {P : V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more (fun M i => P M i.1.1.2 i.1.2 i.2))
    (hsep : ∃ T : V, ∀ n, n ∈ T ↔ n ∈ omega V ∧ P (vRank H) (vRank (app dSeq n)) m e)
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hσH : σ_O ∈ H)
    (hd_info : ∀ n, n ∈ omega V → Ord (app dSeq n) ∧ app dSeq n ∈ σ_O)
    (hrVdn : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hmM : m ∈ vRank H) (hmfix : app r₀ m = m)
    (heM : e ∈ vRank H) (hefix : app r₀ e = e)
    {n₀ : V} (hn₀ : n₀ ∈ omega V)
    (hP₀ : P (vRank H) (vRank (app dSeq n₀)) m e) :
    P (vRank H) (vRank (app dSeq ∅)) m e := by
  obtain ⟨T, hT⟩ := hsep
  have hTne : T ≠ ∅ := fun he =>
    not_mem_empty n₀ (he ▸ (hT n₀).mpr ⟨hn₀, hP₀⟩)
  obtain ⟨n, hnT, hmin⟩ := foundation hTne
  obtain ⟨hnω, hPn⟩ := (hT n).mp hnT
  rcases hzero_or_succ_w130a n hnω with rfl | ⟨k, hkω, rfl⟩
  · exact hPn
  · have hVkM : vRank (app dSeq k) ∈ vRank H :=
      vRank_mem_vRank cH.ord (cH.ord.mem_trans hσH (hd_info k hkω).2)
    have hiff := up_emb3_w130a dp cH er₀ hVkM hmM heM
    rw [hrVdn k hkω, hmfix, hefix] at hiff
    exact (hmin k (self_mem_succ k) ((hT k).mpr ⟨hkω, hiff.mpr hPn⟩)).elim

/-! ## Section 3: Public Theorems 1–6 (`Wave 130 Front A`) -/

/-- **Theorem 1 (`Wave 130 Front A`)**:
Left-identity propagation: for ANY `r₀`-fixed total binary operation `m ∈ vRank H` on `V_{σ_O}`
and ANY `r₀`-fixed element `e ∈ vRank σ_O`, if `∀ x ∈ vRank (app dSeq ∅), app m (op e x) = x`,
then `∀ x ∈ vRank σ_O, app m (op e x) = x`. -/
theorem oneExtendible_intI3_r0_fixed_binop_left_id_on_vDeltaStar_is_left_id_on_vSigmaO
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
      ∀ m e, m ∈ vRank H → e ∈ vRank σ_O → app r₀ m = m → app r₀ e = e →
        (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
          app m (op x y) ∈ vRank σ_O ∧ op (op x y) (app m (op x y)) ∈ m) →
        (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ m → z = app m (op x y)) →
        (∀ x, x ∈ vRank (app dSeq ∅) → app m (op e x) = x) →
        ∀ x, x ∈ vRank σ_O → app m (op e x) = x := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w130a_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq m e hmM heσ hmfix hefix hm_tot hm_uniq hlid x hxσ
  refine Classical.byContradiction fun hne => ?_
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank cH.ord hσH
  have heM : e ∈ vRank H := hTH _ hVσM _ heσ
  obtain ⟨n₀, hn₀, hxn₀⟩ := vSigmaO_elem_in_dSeq_w130a oσ hd_info hσ_cov hxσ
  let P : V → V → V → V → Prop := fun M A m' e' =>
    ∃ a, a ∈ M ∧ a ∈ A ∧ op (op e' a) a ∉ m'
  -- In 1-ex body (context: (((), A), m'), e'):
  -- .last = a, old = e', old^2 = m', old^3 = A
  have dp : UP IsVModel (Ctx.nil V).more.more.more (fun M i => P M i.1.1.2 i.1.2 i.2) :=
    UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
      (UP.neg (UP.binOpMem_w130a UT.last.old .last .last UT.last.old.old)))
  have hsep : ∃ T : V, ∀ n, n ∈ T ↔ n ∈ omega V ∧ P (vRank H) (vRank (app dSeq n)) m e :=
    ⟨sep (omega V) (fun n => P (vRank H) (vRank (app dSeq n)) m e),
      fun _ => mem_sep (by unfold P; definable)⟩
  have hP₀ : P (vRank H) (vRank (app dSeq n₀)) m e :=
    ⟨x, hTH _ hVσM _ hxσ, hxn₀, fun hmem => hne (hm_uniq e x x heσ hxσ hmem).symm⟩
  obtain ⟨a, _, ha0, hnot⟩ :=
    r0_fixed_binop_elem_pred_descends_w130a dp hsep cH er₀ hσH hd_info hrVdn hmM hmfix heM hefix hn₀ hP₀
  have haσ : a ∈ vRank σ_O := vDeltaStar_sub_vSigmaO_w130a oσ hd_info a ha0
  have hmem := (hm_tot e a heσ haσ).2
  rw [hlid a ha0] at hmem
  exact hnot hmem

/-- **Theorem 2 (`Wave 130 Front A`)**:
Right-identity propagation: for ANY `r₀`-fixed total binary operation `m ∈ vRank H` on `V_{σ_O}`
and ANY `r₀`-fixed element `e ∈ vRank σ_O`, if `∀ x ∈ vRank (app dSeq ∅), app m (op x e) = x`,
then `∀ x ∈ vRank σ_O, app m (op x e) = x`. -/
theorem oneExtendible_intI3_r0_fixed_binop_right_id_on_vDeltaStar_is_right_id_on_vSigmaO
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
      ∀ m e, m ∈ vRank H → e ∈ vRank σ_O → app r₀ m = m → app r₀ e = e →
        (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
          app m (op x y) ∈ vRank σ_O ∧ op (op x y) (app m (op x y)) ∈ m) →
        (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ m → z = app m (op x y)) →
        (∀ x, x ∈ vRank (app dSeq ∅) → app m (op x e) = x) →
        ∀ x, x ∈ vRank σ_O → app m (op x e) = x := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w130a_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq m e hmM heσ hmfix hefix hm_tot hm_uniq hrid x hxσ
  refine Classical.byContradiction fun hne => ?_
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank cH.ord hσH
  have heM : e ∈ vRank H := hTH _ hVσM _ heσ
  obtain ⟨n₀, hn₀, hxn₀⟩ := vSigmaO_elem_in_dSeq_w130a oσ hd_info hσ_cov hxσ
  let P : V → V → V → V → Prop := fun M A m' e' =>
    ∃ a, a ∈ M ∧ a ∈ A ∧ op (op a e') a ∉ m'
  have dp : UP IsVModel (Ctx.nil V).more.more.more (fun M i => P M i.1.1.2 i.1.2 i.2) :=
    UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
      (UP.neg (UP.binOpMem_w130a .last UT.last.old .last UT.last.old.old)))
  have hsep : ∃ T : V, ∀ n, n ∈ T ↔ n ∈ omega V ∧ P (vRank H) (vRank (app dSeq n)) m e :=
    ⟨sep (omega V) (fun n => P (vRank H) (vRank (app dSeq n)) m e),
      fun _ => mem_sep (by unfold P; definable)⟩
  have hP₀ : P (vRank H) (vRank (app dSeq n₀)) m e :=
    ⟨x, hTH _ hVσM _ hxσ, hxn₀, fun hmem => hne (hm_uniq x e x hxσ heσ hmem).symm⟩
  obtain ⟨a, _, ha0, hnot⟩ :=
    r0_fixed_binop_elem_pred_descends_w130a dp hsep cH er₀ hσH hd_info hrVdn hmM hmfix heM hefix hn₀ hP₀
  have haσ : a ∈ vRank σ_O := vDeltaStar_sub_vSigmaO_w130a oσ hd_info a ha0
  have hmem := (hm_tot a e haσ heσ).2
  rw [hrid a ha0] at hmem
  exact hnot hmem

/-- **Theorem 3 (`Wave 130 Front A`)**:
Two-sided absorbing-zero propagation: for ANY `r₀`-fixed total binary operation `m ∈ vRank H`
on `V_{σ_O}` and ANY `r₀`-fixed element `e ∈ vRank σ_O`, if
`∀ x ∈ vRank (app dSeq ∅), app m (op e x) = e ∧ app m (op x e) = e`, then
`∀ x ∈ vRank σ_O, app m (op e x) = e ∧ app m (op x e) = e`. -/
theorem oneExtendible_intI3_r0_fixed_binop_absorbing_zero_on_vDeltaStar_is_absorbing_on_vSigmaO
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
      ∀ m e, m ∈ vRank H → e ∈ vRank σ_O → app r₀ m = m → app r₀ e = e →
        (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
          app m (op x y) ∈ vRank σ_O ∧ op (op x y) (app m (op x y)) ∈ m) →
        (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ m → z = app m (op x y)) →
        (∀ x, x ∈ vRank (app dSeq ∅) → app m (op e x) = e ∧ app m (op x e) = e) →
        ∀ x, x ∈ vRank σ_O → app m (op e x) = e ∧ app m (op x e) = e := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w130a_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq m e hmM heσ hmfix hefix hm_tot hm_uniq habs x hxσ
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank cH.ord hσH
  have heM : e ∈ vRank H := hTH _ hVσM _ heσ
  obtain ⟨n₀, hn₀, hxn₀⟩ := vSigmaO_elem_in_dSeq_w130a oσ hd_info hσ_cov hxσ
  constructor
  · refine Classical.byContradiction fun hne => ?_
    let P : V → V → V → V → Prop := fun M A m' e' =>
      ∃ a, a ∈ M ∧ a ∈ A ∧ op (op e' a) e' ∉ m'
    have dp : UP IsVModel (Ctx.nil V).more.more.more (fun M i => P M i.1.1.2 i.1.2 i.2) :=
      UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.neg (UP.binOpMem_w130a UT.last.old .last UT.last.old UT.last.old.old)))
    have hsep : ∃ T : V, ∀ n, n ∈ T ↔ n ∈ omega V ∧ P (vRank H) (vRank (app dSeq n)) m e :=
      ⟨sep (omega V) (fun n => P (vRank H) (vRank (app dSeq n)) m e),
        fun _ => mem_sep (by unfold P; definable)⟩
    have hP₀ : P (vRank H) (vRank (app dSeq n₀)) m e :=
      ⟨x, hTH _ hVσM _ hxσ, hxn₀, fun hmem => hne (hm_uniq e x e heσ hxσ hmem).symm⟩
    obtain ⟨a, _, ha0, hnot⟩ :=
      r0_fixed_binop_elem_pred_descends_w130a dp hsep cH er₀ hσH hd_info hrVdn hmM hmfix heM hefix hn₀ hP₀
    have haσ : a ∈ vRank σ_O := vDeltaStar_sub_vSigmaO_w130a oσ hd_info a ha0
    have hmem := (hm_tot e a heσ haσ).2
    rw [(habs a ha0).1] at hmem
    exact hnot hmem
  · refine Classical.byContradiction fun hne => ?_
    let P : V → V → V → V → Prop := fun M A m' e' =>
      ∃ a, a ∈ M ∧ a ∈ A ∧ op (op a e') e' ∉ m'
    have dp : UP IsVModel (Ctx.nil V).more.more.more (fun M i => P M i.1.1.2 i.1.2 i.2) :=
      UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.neg (UP.binOpMem_w130a .last UT.last.old UT.last.old UT.last.old.old)))
    have hsep : ∃ T : V, ∀ n, n ∈ T ↔ n ∈ omega V ∧ P (vRank H) (vRank (app dSeq n)) m e :=
      ⟨sep (omega V) (fun n => P (vRank H) (vRank (app dSeq n)) m e),
        fun _ => mem_sep (by unfold P; definable)⟩
    have hP₀ : P (vRank H) (vRank (app dSeq n₀)) m e :=
      ⟨x, hTH _ hVσM _ hxσ, hxn₀, fun hmem => hne (hm_uniq x e e hxσ heσ hmem).symm⟩
    obtain ⟨a, _, ha0, hnot⟩ :=
      r0_fixed_binop_elem_pred_descends_w130a dp hsep cH er₀ hσH hd_info hrVdn hmM hmfix heM hefix hn₀ hP₀
    have haσ : a ∈ vRank σ_O := vDeltaStar_sub_vSigmaO_w130a oσ hd_info a ha0
    have hmem := (hm_tot a e haσ heσ).2
    rw [(habs a ha0).2] at hmem
    exact hnot hmem

/-- **Theorem 4 (`Wave 130 Front A`)**:
Right-inverse existence propagation: for ANY `r₀`-fixed total binary operation `m ∈ vRank H`
on `V_{σ_O}` and ANY `r₀`-fixed element `e ∈ vRank σ_O`, if every element of `V_{δ*}` has a
right inverse in `V_{δ*}`, then every element of `V_{σ_O}` has a right inverse in `V_{σ_O}`. -/
theorem oneExtendible_intI3_r0_fixed_binop_has_right_inverse_on_vDeltaStar_has_on_vSigmaO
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
      ∀ m e, m ∈ vRank H → e ∈ vRank σ_O → app r₀ m = m → app r₀ e = e →
        (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
          app m (op x y) ∈ vRank σ_O ∧ op (op x y) (app m (op x y)) ∈ m) →
        (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ m → z = app m (op x y)) →
        (∀ x, x ∈ vRank (app dSeq ∅) → ∃ y, y ∈ vRank (app dSeq ∅) ∧ app m (op x y) = e) →
        ∀ x, x ∈ vRank σ_O → ∃ y, y ∈ vRank σ_O ∧ app m (op x y) = e := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w130a_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq m e hmM heσ hmfix hefix hm_tot hm_uniq hinv x hxσ
  refine Classical.byContradiction fun hne => ?_
  have hno : ∀ y, y ∈ vRank σ_O → app m (op x y) ≠ e := fun y hy heq => hne ⟨y, hy, heq⟩
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank cH.ord hσH
  have heM : e ∈ vRank H := hTH _ hVσM _ heσ
  obtain ⟨n₀, hn₀, hxn₀⟩ := vSigmaO_elem_in_dSeq_w130a oσ hd_info hσ_cov hxσ
  let P : V → V → V → V → Prop := fun M A m' e' =>
    ∃ a, a ∈ M ∧ a ∈ A ∧ ∀ b, b ∈ M → b ∈ A → op (op a b) e' ∉ m'
  -- In ex + all body (context: (((), A), m'), e'):
  -- .last = b, old = a, old^2 = e', old^3 = m', old^4 = A
  have dp : UP IsVModel (Ctx.nil V).more.more.more (fun M i => P M i.1.1.2 i.1.2 i.2) :=
    UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
      (UP.all (UP.imp (UP.mem .last UT.last.old.old.old.old)
        (UP.neg (UP.binOpMem_w130a UT.last.old .last UT.last.old.old UT.last.old.old.old)))))
  have hsep : ∃ T : V, ∀ n, n ∈ T ↔ n ∈ omega V ∧ P (vRank H) (vRank (app dSeq n)) m e :=
    ⟨sep (omega V) (fun n => P (vRank H) (vRank (app dSeq n)) m e),
      fun _ => mem_sep (by unfold P; definable)⟩
  have hP₀ : P (vRank H) (vRank (app dSeq n₀)) m e :=
    ⟨x, hTH _ hVσM _ hxσ, hxn₀, fun b _ hbn₀ hmem => by
      have hbσ : b ∈ vRank σ_O := vRank_mono_w130a (hd_info n₀ hn₀).1 oσ (hd_info n₀ hn₀).2 b hbn₀
      exact hno b hbσ (hm_uniq x b e hxσ hbσ hmem).symm⟩
  obtain ⟨a, _, ha0, hnot⟩ :=
    r0_fixed_binop_elem_pred_descends_w130a dp hsep cH er₀ hσH hd_info hrVdn hmM hmfix heM hefix hn₀ hP₀
  obtain ⟨y, hy0, heq⟩ := hinv a ha0
  have haσ : a ∈ vRank σ_O := vDeltaStar_sub_vSigmaO_w130a oσ hd_info a ha0
  have hyσ : y ∈ vRank σ_O := vDeltaStar_sub_vSigmaO_w130a oσ hd_info y hy0
  have hyM : y ∈ vRank H := hTH _ hVσM _ hyσ
  have hmem := (hm_tot a y haσ hyσ).2
  rw [heq] at hmem
  exact hnot y hyM hy0 hmem

/-- **Theorem 5 (`Wave 130 Front A`)**:
Refutes any `r₀`-fixed total binary operation `m ∈ vRank H` on `V_{σ_O}` with `r₀`-fixed
`e ∈ vRank σ_O` that has right inverses on `V_{δ*}` yet has an element of `V_{σ_O}` with
no right inverse in `V_{σ_O}`. -/
theorem no_1extendible_intI3_with_r0_fixed_binop_has_right_inverse_on_vDeltaStar_failing_in_vSigmaO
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
      ∀ m e, m ∈ vRank H → e ∈ vRank σ_O → app r₀ m = m → app r₀ e = e →
        (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
          app m (op x y) ∈ vRank σ_O ∧ op (op x y) (app m (op x y)) ∈ m) →
        (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ m → z = app m (op x y)) →
        (∀ x, x ∈ vRank (app dSeq ∅) → ∃ y, y ∈ vRank (app dSeq ∅) ∧ app m (op x y) = e) →
        (∃ x, x ∈ vRank σ_O ∧ ∀ y, y ∈ vRank σ_O → app m (op x y) ≠ e) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hprop⟩ :=
    oneExtendible_intI3_r0_fixed_binop_has_right_inverse_on_vDeltaStar_has_on_vSigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun m e hmM heσ hmfix hefix hm_tot hm_uniq hinv ⟨x, hxσ, hno⟩ => by
      obtain ⟨y, hyσ, heq⟩ := hprop m e hmM heσ hmfix hefix hm_tot hm_uniq hinv x hxσ
      exact hno y hyσ heq⟩

/-- **Theorem 6 (`Wave 130 Front A`)**:
Quasigroup right-division solvability propagation: for ANY `r₀`-fixed total binary operation
`m ∈ vRank H` on `V_{σ_O}`, if
`∀ x y ∈ vRank (app dSeq ∅), ∃ z ∈ vRank (app dSeq ∅), app m (op x z) = y`, then
`∀ x y ∈ vRank σ_O, ∃ z ∈ vRank σ_O, app m (op x z) = y`. -/
theorem oneExtendible_intI3_r0_fixed_binop_quasigroup_div_on_vDeltaStar_is_quasigroup_on_vSigmaO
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
      ∀ m, m ∈ vRank H → app r₀ m = m →
        (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
          app m (op x y) ∈ vRank σ_O ∧ op (op x y) (app m (op x y)) ∈ m) →
        (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ m → z = app m (op x y)) →
        (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) →
          ∃ z, z ∈ vRank (app dSeq ∅) ∧ app m (op x z) = y) →
        ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
          ∃ z, z ∈ vRank σ_O ∧ app m (op x z) = y := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, hd_info, hσ_cov, hrVdn⟩ :=
    oneExtendible_w130a_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  intro r₀ uSeq ρ σ_O dSeq m hmM hmfix hm_tot hm_uniq hqg x y hxσ hyσ
  refine Classical.byContradiction fun hne => ?_
  have hno : ∀ z, z ∈ vRank σ_O → app m (op x z) ≠ y := fun z hz heq => hne ⟨z, hz, heq⟩
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank cH.ord hσH
  obtain ⟨n₀, hn₀, hxn₀, hyn₀⟩ := vSigmaO_pair_in_same_dSeq_w130a oσ hd_info hσ_cov hxσ hyσ
  let P : V → V → V → Prop := fun M A m' =>
    ∃ a, a ∈ M ∧ a ∈ A ∧ ∃ b, b ∈ M ∧ b ∈ A ∧ ∀ d, d ∈ M → d ∈ A → op (op a d) b ∉ m'
  -- In 2-ex + all body (context: ((), A), m'):
  -- .last = d, old = b, old^2 = a, old^3 = m', old^4 = A
  have dp : UP IsVModel (Ctx.nil V).more.more (fun M i => P M i.1.2 i.2) :=
    UP.ex (UP.and (UP.mem .last UT.last.old.old)
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.all (UP.imp (UP.mem .last UT.last.old.old.old.old)
          (UP.neg (UP.binOpMem_w130a UT.last.old.old .last UT.last.old UT.last.old.old.old)))))))
  have hsep : ∃ T : V, ∀ n, n ∈ T ↔ n ∈ omega V ∧ P (vRank H) (vRank (app dSeq n)) m :=
    ⟨sep (omega V) (fun n => P (vRank H) (vRank (app dSeq n)) m),
      fun _ => mem_sep (by unfold P; definable)⟩
  have hP₀ : P (vRank H) (vRank (app dSeq n₀)) m :=
    ⟨x, hTH _ hVσM _ hxσ, hxn₀,
      y, hTH _ hVσM _ hyσ, hyn₀,
      fun d _ hdn₀ hmem => by
        have hdσ : d ∈ vRank σ_O := vRank_mono_w130a (hd_info n₀ hn₀).1 oσ (hd_info n₀ hn₀).2 d hdn₀
        exact hno d hdσ (hm_uniq x d y hxσ hdσ hmem).symm⟩
  obtain ⟨a, _, ha0, b, _, hb0, hnot⟩ :=
    r0_fixed_binop_pred_descends_w130a dp hsep cH er₀ hσH hd_info hrVdn hmM hmfix hn₀ hP₀
  obtain ⟨z, hz0, heq⟩ := hqg a b ha0 hb0
  have haσ : a ∈ vRank σ_O := vDeltaStar_sub_vSigmaO_w130a oσ hd_info a ha0
  have hzσ : z ∈ vRank σ_O := vDeltaStar_sub_vSigmaO_w130a oσ hd_info z hz0
  have hzM : z ∈ vRank H := hTH _ hVσM _ hzσ
  have hmem := (hm_tot a z haσ hzσ).2
  rw [heq] at hmem
  exact hnot z hzM hz0 hmem

end OneExtendibleTRSigmaOGroupAndIdentityRigidityCliff

/-! ## Section 4: `Bk.ModelsZFAxioms` Lifts (`6/6` Lifts, `12/12` Exported Theorems) -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_binop_left_id_on_vDeltaStar_is_left_id_on_vSigmaO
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
        ∀ opM e, opM ∈ vRank H → e ∈ vRank σ_O → app r₀ opM = opM → app r₀ e = e →
          (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
            app opM (op x y) ∈ vRank σ_O ∧ op (op x y) (app opM (op x y)) ∈ opM) →
          (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ opM → z = app opM (op x y)) →
          (∀ x, x ∈ vRank (app dSeq ∅) → app opM (op e x) = x) →
          ∀ x, x ∈ vRank σ_O → app opM (op e x) = x :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_binop_left_id_on_vDeltaStar_is_left_id_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_binop_right_id_on_vDeltaStar_is_right_id_on_vSigmaO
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
        ∀ opM e, opM ∈ vRank H → e ∈ vRank σ_O → app r₀ opM = opM → app r₀ e = e →
          (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
            app opM (op x y) ∈ vRank σ_O ∧ op (op x y) (app opM (op x y)) ∈ opM) →
          (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ opM → z = app opM (op x y)) →
          (∀ x, x ∈ vRank (app dSeq ∅) → app opM (op x e) = x) →
          ∀ x, x ∈ vRank σ_O → app opM (op x e) = x :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_binop_right_id_on_vDeltaStar_is_right_id_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_binop_absorbing_zero_on_vDeltaStar_is_absorbing_on_vSigmaO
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
        ∀ opM e, opM ∈ vRank H → e ∈ vRank σ_O → app r₀ opM = opM → app r₀ e = e →
          (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
            app opM (op x y) ∈ vRank σ_O ∧ op (op x y) (app opM (op x y)) ∈ opM) →
          (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ opM → z = app opM (op x y)) →
          (∀ x, x ∈ vRank (app dSeq ∅) → app opM (op e x) = e ∧ app opM (op x e) = e) →
          ∀ x, x ∈ vRank σ_O → app opM (op e x) = e ∧ app opM (op x e) = e :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_binop_absorbing_zero_on_vDeltaStar_is_absorbing_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_binop_has_right_inverse_on_vDeltaStar_has_on_vSigmaO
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
        ∀ opM e, opM ∈ vRank H → e ∈ vRank σ_O → app r₀ opM = opM → app r₀ e = e →
          (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
            app opM (op x y) ∈ vRank σ_O ∧ op (op x y) (app opM (op x y)) ∈ opM) →
          (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ opM → z = app opM (op x y)) →
          (∀ x, x ∈ vRank (app dSeq ∅) → ∃ y, y ∈ vRank (app dSeq ∅) ∧ app opM (op x y) = e) →
          ∀ x, x ∈ vRank σ_O → ∃ y, y ∈ vRank σ_O ∧ app opM (op x y) = e :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_binop_has_right_inverse_on_vDeltaStar_has_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_binop_has_right_inverse_on_vDeltaStar_failing_in_vSigmaO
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
        ∀ opM e, opM ∈ vRank H → e ∈ vRank σ_O → app r₀ opM = opM → app r₀ e = e →
          (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
            app opM (op x y) ∈ vRank σ_O ∧ op (op x y) (app opM (op x y)) ∈ opM) →
          (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ opM → z = app opM (op x y)) →
          (∀ x, x ∈ vRank (app dSeq ∅) → ∃ y, y ∈ vRank (app dSeq ∅) ∧ app opM (op x y) = e) →
          (∃ x, x ∈ vRank σ_O ∧ ∀ y, y ∈ vRank σ_O → app opM (op x y) ≠ e) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_binop_has_right_inverse_on_vDeltaStar_failing_in_vSigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_binop_quasigroup_div_on_vDeltaStar_is_quasigroup_on_vSigmaO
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
        ∀ opM, opM ∈ vRank H → app r₀ opM = opM →
          (∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
            app opM (op x y) ∈ vRank σ_O ∧ op (op x y) (app opM (op x y)) ∈ opM) →
          (∀ x y z, x ∈ vRank σ_O → y ∈ vRank σ_O → op (op x y) z ∈ opM → z = app opM (op x y)) →
          (∀ x y, x ∈ vRank (app dSeq ∅) → y ∈ vRank (app dSeq ∅) →
            ∃ z, z ∈ vRank (app dSeq ∅) ∧ app opM (op x z) = y) →
          ∀ x y, x ∈ vRank σ_O → y ∈ vRank σ_O →
            ∃ z, z ∈ vRank σ_O ∧ app opM (op x z) = y :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_binop_quasigroup_div_on_vDeltaStar_is_quasigroup_on_vSigmaO
      oκ oH ep cp hq cqc hcκ

end
end Bk
