import OneExtendibleTRSigmaOOrdinalContinuityAndClubPropagationCliff

/-!
# Pure-`ZF` Wave 130 Front D: Ordinal Successor-Preservation, Strict Inflation, & Cofinal-Fixpoint Propagation (`δ*` ⇒ `σ_O`) Cliff
(`Wave 130 Front D` — **110th** `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

For ANY `r₀`-fixed `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`), we prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_ord_fn_preserves_succ_on_deltaStar_on_sigmaO`**:
   If `∀ α, α ∈ app dSeq ∅ → app f (succ α) = succ (app f α)`, then
   `∀ α, α ∈ σ_O → app f (succ α) = succ (app f α)`.
2. **`no_1extendible_intI3_with_r0_fixed_ord_fn_preserves_succ_on_deltaStar_failing_in_sigmaO`** (`⊢ False`):
   Refutes successor-preservation on `δ*` together with `∃ α, α ∈ σ_O ∧ app f (succ α) ≠ succ (app f α)`.
3. **`oneExtendible_intI3_r0_fixed_ord_fn_strictly_inflationary_on_deltaStar_on_sigmaO`**:
   If `∀ α, α ∈ app dSeq ∅ → α ∈ app f α`, then
   `∀ α, α ∈ σ_O → α ∈ app f α`.
4. **`no_1extendible_intI3_with_r0_fixed_ord_fn_strictly_inflationary_on_deltaStar_fixing_in_sigmaO`** (`⊢ False`):
   Refutes strict inflation on `δ*` together with `∃ α, α ∈ σ_O ∧ app f α = α`.
5. **`oneExtendible_intI3_r0_fixed_ord_fn_cofinal_fixpoints_on_deltaStar_on_sigmaO`**:
   If `∀ α, α ∈ app dSeq ∅ → ∃ β, β ∈ app dSeq ∅ ∧ α ∈ β ∧ app f β = β`, then
   `∀ α, α ∈ σ_O → ∃ β, β ∈ σ_O ∧ α ∈ β ∧ app f β = β`.
6. **`no_1extendible_intI3_with_r0_fixed_ord_fn_cofinal_fixpoints_on_deltaStar_bounded_in_sigmaO`** (`⊢ False`):
   Refutes cofinal fixpoints in `δ*` together with `∃ α, α ∈ σ_O ∧ ∀ β, β ∈ σ_O → α ∈ β → app f β ≠ β`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOOrdinalLimitAndNormalFnRigidityCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Minimal `r₀`-Elementarity Helpers (`Wave 130 Front D`) -/

private theorem isVM_tr247 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_247 {p : V → V → Prop}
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

private theorem up_emb2_247 {p : V → V → V → Prop}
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

private theorem up_emb3_247 {p : V → V → V → V → Prop}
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

private theorem elem_mem_iff_247 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    x ∈ y ↔ app r x ∈ app r y :=
  up_emb2_247 (p := fun _ a b => a ∈ b) (UP.mem UT.last.old .last) cH er hx hy

private theorem elem_app_eq_247 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_247 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem isVM_tr247 UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_247 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem isVM_tr247 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_fixes_empty_247 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have heM : (∅ : V) ∈ vRank H :=
    ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have h := (up_emb1_247 (p := fun M x => ∀ z, z ∈ M → z ∉ x)
    (UP.all (UP.neg (UP.mem .last UT.last.old))) cH er heM).mp
    (fun z _ => not_mem_empty z)
  exact ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app heM) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_247 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h := (up_emb2_247
    (p := fun M x y => ∀ z, z ∈ M → (z ∈ y ↔ z ∈ x ∨ z = x))
    (UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old))))
    cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => mem_succ.mpr ((h z (hTH _ (er.1.app hsa) z hz)).mp hz),
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_247 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_247 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_247 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_247 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_247 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (elem_mem_iff_247 cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨
      ∃ y, y ∈ vRank H ∧ y ∈ app r (omega V) ∧ ∀ z, z ∈ vRank H → (z ∈ x ↔ z ∈ y ∨ z = y) := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr247 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    exact (up_emb1_247
      (p := fun M w => ∀ x, x ∈ w →
        (∀ z, z ∈ M → z ∉ x) ∨
        ∃ y, y ∈ M ∧ y ∈ w ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y))
      dp cH er hwM).mp fun x hx => by
      rcases omega_zero_or_succ hx with rfl | ⟨y, hy, rfl⟩
      · exact Or.inl fun z _ => not_mem_empty z
      · exact Or.inr ⟨y, hTH _ hwM _ hy, hy, fun z _ => mem_succ⟩
  have hsub2 : app r (omega V) ⊆ omega V := by
    apply Classical.byContradiction
    intro hnot
    let S := sep (app r (omega V)) (fun x => x ∉ omega V)
    have hne : S ≠ ∅ := by
      intro he
      apply hnot
      intro x hx
      apply Classical.byContradiction
      intro hxω
      have hxS : x ∈ S := (mem_sep (by definable)).mpr ⟨hx, hxω⟩
      rw [he] at hxS
      exact not_mem_empty x hxS
    obtain ⟨m, hmS, hmin⟩ := foundation hne
    obtain ⟨hm_rw, hm_not⟩ := (mem_sep (by definable)).mp hmS
    rcases hlim_rw m hm_rw with hm0 | ⟨y, hyM, hy_rw, hsucc⟩
    · have hm_eq : m = ∅ := ext fun z =>
        ⟨fun hz => (hm0 z (hTH _ (hTH _ (er.1.app hwM) m hm_rw) z hz) hz).elim,
         fun hz => (not_mem_empty z hz).elim⟩
      exact hm_not (hm_eq ▸ empty_mem_omega)
    · have hym : y ∈ m := (hsucc y hyM).mpr (Or.inr rfl)
      have hy_ω : y ∈ omega V := by
        apply Classical.byContradiction
        intro hy_not
        exact hmin y hym ((mem_sep (by definable)).mpr ⟨hy_rw, hy_not⟩)
      have hm_eq : m = succ y := ext fun z =>
        ⟨fun hz => mem_succ.mpr ((hsucc z (hTH _ (hTH _ (er.1.app hwM) m hm_rw) z hz)).mp hz),
         fun hz => by
           have hzM : z ∈ vRank H := by
             rcases mem_succ.mp hz with h' | rfl
             · exact hTH _ hyM z h'
             · exact hyM
           exact (hsucc z hzM).mpr (mem_succ.mp hz)⟩
      exact hm_not (hm_eq ▸ succ_mem_omega hy_ω)
  exact ext fun x => ⟨fun hx => hsub2 x hx, fun hx => hsub1 x hx⟩

/-! ## Section 2: Master Setup (`Wave 130 Front D`) -/

private theorem oneExtendible_w130d_setup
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
      app r₀ σ_O = σ_O ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ σ_O) ∧
      (∀ n, n ∈ omega V → Ord (app dSeq n)) ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n)) ∧
      (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n) ∧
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
    have h := elem_app_eq_247 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hρ_mem_σ : ∀ n, n ∈ omega V → ρ n ∈ σ_O := fun n hn =>
    (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_247 cH er₀
  have hg_fun : IsFun (graph (omega V) ρ) (omega V) σ_O := isFun_graph dρ hρ_mem_σ
  have hgM : graph (omega V) ρ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσM) _ (mem_funcs.mpr hg_fun)
  have hσ_fix : app r₀ σ_O = σ_O := by
    have hfwd_src : ∀ α, α ∈ σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) ρ ∧ α ∈ y := by
      intro α hα
      obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      exact ⟨n, hTH _ hwM _ hn, hn, ρ n, hTH _ hσM _ (hρ_mem_σ n hn),
        hg_fun.op_mem.mpr ⟨hn, (app_graph dρ hn).symm⟩, hαn⟩
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ α, α ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ α ∈ y) :=
      UP.ball isVM_tr247 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr247 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_247
      (p := fun M w' g' σ' => ∀ α, α ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ α ∈ y)
      dpFwd cH er₀ hwM hgM hσM).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun α => ⟨fun hα => ?_, fun hα => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hαy⟩ := hfwd α hα
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hρnM : ρ n ∈ vRank H := hTH _ hσM _ (hρ_mem_σ n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) ρ) → z = app r₀ (ρ n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr247 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_247
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_247 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσM _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_247 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσM).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  have hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O := fun n hn => by
    rw [hd_eq_ρ n hn]; exact hρ_mem_σ n hn
  have hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n) := fun n hn => by
    rw [hd_eq_ρ n hn]; exact hρ_ord n hn
  have hd_asc : ∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n) := fun n hn => by
    rw [hd_eq_ρ n hn, hd_eq_ρ (succ n) (succ_mem_omega hn)]; exact hasc n hn
  have hd_cof : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, (hd_eq_ρ n hn).symm ▸ hαn⟩
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hσ_fix,
    hd_in_σ, hd_ord, hd_asc, hd_cof, hds⟩

/-! ## Section 3: Core Shift-Equivalence Helpers (`Wave 130 Front D`) -/

private theorem succ_mem_of_ord_mem_247 {σ γ α : V}
    (oσ : Ord σ) (hγσ : γ ∈ σ) (hαγ : α ∈ γ) : succ α ∈ σ := by
  have oγ : Ord γ := oσ.mem hγσ
  have oα : Ord α := oγ.mem hαγ
  have osα : Ord (succ α) := oα.succ
  rcases osα.trichotomy oγ with hlt | heq | hgt
  · exact oσ.1 γ hγσ (succ α) hlt
  · exact heq ▸ hγσ
  · rcases mem_succ.mp hgt with h | heq
    · exact (mem_not_self α (oα.1 γ h α hαγ)).elim
    · exact (mem_not_self α (heq ▸ hαγ)).elim

private theorem preserves_succ_shift_iff_247 {H r σ dSeq f : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσM : σ ∈ vRank H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hfM : f ∈ vRank H) (hf : IsFun f σ σ) (hffix : app r f = f)
    {k : V} (hk : k ∈ omega V) :
    (∀ α, α ∈ app dSeq k → app f (succ α) = succ (app f α)) ↔
    (∀ α, α ∈ app dSeq (succ k) → app f (succ α) = succ (app f α)) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  have hdkM : app dSeq k ∈ vRank H := hTH _ hσM _ (hd_in_σ k hk)
  let pPresSucc : V → V → V → Prop := fun M f' x' =>
    ∀ α, α ∈ x' →
      ∃ s, s ∈ M ∧ (∀ z, z ∈ M → (z ∈ s ↔ z ∈ α ∨ z = α)) ∧
        ∃ v, v ∈ M ∧ op α v ∈ f' ∧
          ∃ w, w ∈ M ∧ op s w ∈ f' ∧
            (∀ z, z ∈ M → (z ∈ w ↔ z ∈ v ∨ z = v))
  have dpPresSucc : UP IsVModel (Ctx.nil V).more.more
      (fun M i => pPresSucc M i.1.2 i.2) :=
    UP.ball isVM_tr247 .last
      (UP.ex (UP.and
        (UP.all (UP.iff (UP.mem .last UT.last.old)
          (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old))))
        (UP.ex (UP.and
          (UP.opMem isVM_tr247 UT.last.old.old .last UT.last.old.old.old.old)
          (UP.ex (UP.and
            (UP.opMem isVM_tr247 UT.last.old.old .last UT.last.old.old.old.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old)
              (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old))))))))))
  have hbridge : ∀ n, n ∈ omega V →
      ((∀ α, α ∈ app dSeq n → app f (succ α) = succ (app f α)) ↔
      pPresSucc (vRank H) f (app dSeq n)) := fun n hn => by
    constructor
    · intro h α hα
      have hαs : α ∈ σ := oσ.1 _ (hd_in_σ n hn) α hα
      have hsαs : succ α ∈ σ := succ_mem_of_ord_mem_247 oσ (hd_in_σ n hn) hα
      have hαM : α ∈ vRank H := hTH _ hσM _ hαs
      have hsαM : succ α ∈ vRank H := hTH _ hσM _ hsαs
      have hvM : app f α ∈ vRank H := hTH _ hσM _ (hf.2 α hαs)
      have hwM : app f (succ α) ∈ vRank H := hTH _ hσM _ (hf.2 (succ α) hsαs)
      have heq := h α hα
      refine ⟨succ α, hsαM, fun z _ => mem_succ,
        app f α, hvM, hf.op_mem.mpr ⟨hαs, rfl⟩,
        app f (succ α), hwM, hf.op_mem.mpr ⟨hsαs, rfl⟩,
        fun z _ => by rw [heq]; exact mem_succ⟩
    · intro h α hα
      have hαs : α ∈ σ := oσ.1 _ (hd_in_σ n hn) α hα
      have hαM : α ∈ vRank H := hTH _ hσM _ hαs
      obtain ⟨s, hsM, hsdef, v, hvM, hopv, w, hwM, hopw, hwdef⟩ := h α hα
      have hseq : s = succ α := ext fun z =>
        ⟨fun hz => mem_succ.mpr ((hsdef z (hTH _ hsM z hz)).mp hz),
         fun hz => by
           have hzM : z ∈ vRank H := by
             rcases mem_succ.mp hz with h' | rfl
             · exact hTH _ hαM z h'
             · exact hαM
           exact (hsdef z hzM).mpr (mem_succ.mp hz)⟩
      have hveq : v = app f α := (hf.op_mem.mp hopv).2
      have hweq : w = app f (succ α) := (hf.op_mem.mp (hseq ▸ hopw)).2
      have hws : w = succ v := ext fun z =>
        ⟨fun hz => mem_succ.mpr ((hwdef z (hTH _ hwM z hz)).mp hz),
         fun hz => by
           have hzM : z ∈ vRank H := by
             rcases mem_succ.mp hz with h' | rfl
             · exact hTH _ hvM z h'
             · exact hvM
           exact (hwdef z hzM).mpr (mem_succ.mp hz)⟩
      rw [← hweq, hws, hveq]
  have hemb := up_emb2_247 (p := pPresSucc) dpPresSucc cH er hfM hdkM
  rw [hffix, ← hds k hk] at hemb
  exact (hbridge k hk).trans (hemb.trans (hbridge (succ k) (succ_mem_omega hk)).symm)

private theorem strictly_inflationary_shift_iff_247 {H r σ dSeq f : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσM : σ ∈ vRank H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hfM : f ∈ vRank H) (hf : IsFun f σ σ) (hffix : app r f = f)
    {k : V} (hk : k ∈ omega V) :
    (∀ α, α ∈ app dSeq k → α ∈ app f α) ↔
    (∀ α, α ∈ app dSeq (succ k) → α ∈ app f α) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hdkM : app dSeq k ∈ vRank H := hTH _ hσM _ (hd_in_σ k hk)
  let pStrInf : V → V → V → Prop := fun M f' x' =>
    ∀ α, α ∈ x' → ∃ v, v ∈ M ∧ op α v ∈ f' ∧ α ∈ v
  have dpStrInf : UP IsVModel (Ctx.nil V).more.more
      (fun M i => pStrInf M i.1.2 i.2) :=
    UP.ball isVM_tr247 .last
      (UP.ex (UP.and (UP.opMem isVM_tr247 UT.last.old .last UT.last.old.old.old)
        (UP.mem UT.last.old .last)))
  have hbridge : ∀ n, n ∈ omega V →
      ((∀ α, α ∈ app dSeq n → α ∈ app f α) ↔
      pStrInf (vRank H) f (app dSeq n)) := fun n hn => by
    constructor
    · intro h α hα
      have hαs : α ∈ σ := oσ.1 _ (hd_in_σ n hn) α hα
      exact ⟨app f α, hTH _ hσM _ (hf.2 α hαs), hf.op_mem.mpr ⟨hαs, rfl⟩, h α hα⟩
    · intro h α hα
      obtain ⟨v, _, hopv, hαv⟩ := h α hα
      exact (hf.op_mem.mp hopv).2 ▸ hαv
  have hemb := up_emb2_247 (p := pStrInf) dpStrInf cH er hfM hdkM
  rw [hffix, ← hds k hk] at hemb
  exact (hbridge k hk).trans (hemb.trans (hbridge (succ k) (succ_mem_omega hk)).symm)

private theorem cofinal_fixpoints_shift_iff_247 {H r σ dSeq f : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσM : σ ∈ vRank H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hfM : f ∈ vRank H) (hf : IsFun f σ σ) (hffix : app r f = f)
    {k : V} (hk : k ∈ omega V) :
    (∀ α, α ∈ app dSeq k → ∃ β, β ∈ app dSeq k ∧ α ∈ β ∧ app f β = β) ↔
    (∀ α, α ∈ app dSeq (succ k) → ∃ β, β ∈ app dSeq (succ k) ∧ α ∈ β ∧ app f β = β) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hdkM : app dSeq k ∈ vRank H := hTH _ hσM _ (hd_in_σ k hk)
  let pCofFix : V → V → V → Prop := fun M f' x' =>
    ∀ α, α ∈ x' → ∃ β, β ∈ M ∧ β ∈ x' ∧ α ∈ β ∧ op β β ∈ f'
  have dpCofFix : UP IsVModel (Ctx.nil V).more.more
      (fun M i => pCofFix M i.1.2 i.2) :=
    UP.ball isVM_tr247 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.mem UT.last.old .last)
          (UP.opMem isVM_tr247 .last .last UT.last.old.old.old))))
  have hbridge : ∀ n, n ∈ omega V →
      ((∀ α, α ∈ app dSeq n → ∃ β, β ∈ app dSeq n ∧ α ∈ β ∧ app f β = β) ↔
      pCofFix (vRank H) f (app dSeq n)) := fun n hn => by
    constructor
    · intro h α hα
      obtain ⟨β, hβ, hαβ, hfix⟩ := h α hα
      have hβs : β ∈ σ := oσ.1 _ (hd_in_σ n hn) β hβ
      exact ⟨β, hTH _ hσM _ hβs, hβ, hαβ, hf.op_mem.mpr ⟨hβs, hfix.symm⟩⟩
    · intro h α hα
      obtain ⟨β, _, hβ, hαβ, hop⟩ := h α hα
      exact ⟨β, hβ, hαβ, (hf.op_mem.mp hop).2.symm⟩
  have hemb := up_emb2_247 (p := pCofFix) dpCofFix cH er hfM hdkM
  rw [hffix, ← hds k hk] at hemb
  exact (hbridge k hk).trans (hemb.trans (hbridge (succ k) (succ_mem_omega hk)).symm)

/-! ## Section 4: Public Theorems 1–6 (`Wave 130 Front D`) -/

/-- **Theorem 1 (`Wave 130 Front D`)**:
For ANY `r₀`-fixed self-map `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`),
successor-preservation on `δ* = app dSeq ∅` propagates to ALL of `σ_O`:
`∀ α, α ∈ σ_O → app f (succ α) = succ (app f α)`. -/
theorem oneExtendible_intI3_r0_fixed_ord_fn_preserves_succ_on_deltaStar_on_sigmaO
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
        (∀ α, α ∈ app dSeq ∅ → app f (succ α) = succ (app f α)) →
        ∀ α, α ∈ σ_O → app f (succ α) = succ (app f α) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, _,
    hd_in_σ, _, _, hd_cof, hds⟩ :=
    oneExtendible_w130d_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hf hffix h0 α hα => ?_⟩
  let dSeq := iterOrdSeq (app p t₀) δstar
  have hall_n : ∀ n, n ∈ omega V →
      ∀ a, a ∈ app dSeq n → app f (succ a) = succ (app f a) :=
    omega_induction
      (fun n => ∀ a, a ∈ app dSeq n → app f (succ a) = succ (app f a))
      (by definable)
      h0
      (fun k hk ih => (preserves_succ_shift_iff_247 cH er₀ oσ hσM hd_in_σ hds hfM hf hffix hk).mp ih)
  obtain ⟨n₀, hn₀, hαn₀⟩ := hd_cof α hα
  exact hall_n n₀ hn₀ α hαn₀

/-- **Theorem 2 (`Wave 130 Front D`, `⊢ False`)**:
Refutes any `r₀`-fixed `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`) that preserves
successors on `δ* = app dSeq ∅` while failing on some `α ∈ σ_O`. -/
theorem no_1extendible_intI3_with_r0_fixed_ord_fn_preserves_succ_on_deltaStar_failing_in_sigmaO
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
        (∀ α, α ∈ app dSeq ∅ → app f (succ α) = succ (app f α)) →
        (∃ α, α ∈ σ_O ∧ app f (succ α) ≠ succ (app f α)) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hall⟩ :=
    oneExtendible_intI3_r0_fixed_ord_fn_preserves_succ_on_deltaStar_on_sigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f hfM hf hffix h0 ⟨α, hα, hne⟩ => hne (hall f hfM hf hffix h0 α hα)⟩

/-- **Theorem 3 (`Wave 130 Front D`)**:
For ANY `r₀`-fixed self-map `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`),
strict inflation on `δ* = app dSeq ∅` propagates to ALL of `σ_O`:
`∀ α, α ∈ σ_O → α ∈ app f α`. -/
theorem oneExtendible_intI3_r0_fixed_ord_fn_strictly_inflationary_on_deltaStar_on_sigmaO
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
        (∀ α, α ∈ app dSeq ∅ → α ∈ app f α) →
        ∀ α, α ∈ σ_O → α ∈ app f α := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, _,
    hd_in_σ, _, _, hd_cof, hds⟩ :=
    oneExtendible_w130d_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hf hffix h0 α hα => ?_⟩
  let dSeq := iterOrdSeq (app p t₀) δstar
  have hall_n : ∀ n, n ∈ omega V →
      ∀ a, a ∈ app dSeq n → a ∈ app f a :=
    omega_induction
      (fun n => ∀ a, a ∈ app dSeq n → a ∈ app f a)
      (by definable)
      h0
      (fun k hk ih => (strictly_inflationary_shift_iff_247 cH er₀ oσ hσM hd_in_σ hds hfM hf hffix hk).mp ih)
  obtain ⟨n₀, hn₀, hαn₀⟩ := hd_cof α hα
  exact hall_n n₀ hn₀ α hαn₀

/-- **Theorem 4 (`Wave 130 Front D`, `⊢ False`)**:
Refutes any `r₀`-fixed `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`) that is
strictly inflationary on `δ* = app dSeq ∅` while fixing some `α ∈ σ_O`. -/
theorem no_1extendible_intI3_with_r0_fixed_ord_fn_strictly_inflationary_on_deltaStar_fixing_in_sigmaO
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
        (∀ α, α ∈ app dSeq ∅ → α ∈ app f α) →
        (∃ α, α ∈ σ_O ∧ app f α = α) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hall⟩ :=
    oneExtendible_intI3_r0_fixed_ord_fn_strictly_inflationary_on_deltaStar_on_sigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f hfM hf hffix h0 ⟨α, hα, hfix⟩ => by
      have h := hall f hfM hf hffix h0 α hα
      rw [hfix] at h
      exact mem_not_self α h⟩

/-- **Theorem 5 (`Wave 130 Front D`)**:
For ANY `r₀`-fixed self-map `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`),
cofinal fixpoints in `δ* = app dSeq ∅` propagate to ALL of `σ_O`:
`∀ α, α ∈ σ_O → ∃ β, β ∈ σ_O ∧ α ∈ β ∧ app f β = β`. -/
theorem oneExtendible_intI3_r0_fixed_ord_fn_cofinal_fixpoints_on_deltaStar_on_sigmaO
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
        (∀ α, α ∈ app dSeq ∅ → ∃ β, β ∈ app dSeq ∅ ∧ α ∈ β ∧ app f β = β) →
        ∀ α, α ∈ σ_O → ∃ β, β ∈ σ_O ∧ α ∈ β ∧ app f β = β := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, _,
    hd_in_σ, _, _, hd_cof, hds⟩ :=
    oneExtendible_w130d_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hf hffix h0 α hα => ?_⟩
  let dSeq := iterOrdSeq (app p t₀) δstar
  have hall_n : ∀ n, n ∈ omega V →
      ∀ a, a ∈ app dSeq n → ∃ β, β ∈ app dSeq n ∧ a ∈ β ∧ app f β = β :=
    omega_induction
      (fun n => ∀ a, a ∈ app dSeq n → ∃ β, β ∈ app dSeq n ∧ a ∈ β ∧ app f β = β)
      (by definable)
      h0
      (fun k hk ih => (cofinal_fixpoints_shift_iff_247 cH er₀ oσ hσM hd_in_σ hds hfM hf hffix hk).mp ih)
  obtain ⟨n₀, hn₀, hαn₀⟩ := hd_cof α hα
  obtain ⟨β, hβn₀, hαβ, hfix⟩ := hall_n n₀ hn₀ α hαn₀
  exact ⟨β, oσ.1 _ (hd_in_σ n₀ hn₀) β hβn₀, hαβ, hfix⟩

/-- **Theorem 6 (`Wave 130 Front D`, `⊢ False`)**:
Refutes any `r₀`-fixed `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`) with cofinal
fixpoints in `δ* = app dSeq ∅` whose fixpoints are bounded in `σ_O`. -/
theorem no_1extendible_intI3_with_r0_fixed_ord_fn_cofinal_fixpoints_on_deltaStar_bounded_in_sigmaO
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
        (∀ α, α ∈ app dSeq ∅ → ∃ β, β ∈ app dSeq ∅ ∧ α ∈ β ∧ app f β = β) →
        (∃ α, α ∈ σ_O ∧ ∀ β, β ∈ σ_O → α ∈ β → app f β ≠ β) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hall⟩ :=
    oneExtendible_intI3_r0_fixed_ord_fn_cofinal_fixpoints_on_deltaStar_on_sigmaO
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f hfM hf hffix h0 ⟨α, hα, hbdd⟩ => by
      obtain ⟨β, hβ, hαβ, hfix⟩ := hall f hfM hf hffix h0 α hα
      exact hbdd β hβ hαβ hfix⟩

end OneExtendibleTRSigmaOOrdinalLimitAndNormalFnRigidityCliff

/-! ## Section 5: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_ord_fn_preserves_succ_on_deltaStar_on_sigmaO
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
          (∀ α, α ∈ app dSeq ∅ → app f (succ α) = succ (app f α)) →
          ∀ α, α ∈ σ_O → app f (succ α) = succ (app f α) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_ord_fn_preserves_succ_on_deltaStar_on_sigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_ord_fn_preserves_succ_on_deltaStar_failing_in_sigmaO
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
          (∀ α, α ∈ app dSeq ∅ → app f (succ α) = succ (app f α)) →
          (∃ α, α ∈ σ_O ∧ app f (succ α) ≠ succ (app f α)) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_ord_fn_preserves_succ_on_deltaStar_failing_in_sigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_ord_fn_strictly_inflationary_on_deltaStar_on_sigmaO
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
          (∀ α, α ∈ app dSeq ∅ → α ∈ app f α) →
          ∀ α, α ∈ σ_O → α ∈ app f α :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_ord_fn_strictly_inflationary_on_deltaStar_on_sigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_ord_fn_strictly_inflationary_on_deltaStar_fixing_in_sigmaO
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
          (∀ α, α ∈ app dSeq ∅ → α ∈ app f α) →
          (∃ α, α ∈ σ_O ∧ app f α = α) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_ord_fn_strictly_inflationary_on_deltaStar_fixing_in_sigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_ord_fn_cofinal_fixpoints_on_deltaStar_on_sigmaO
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
          (∀ α, α ∈ app dSeq ∅ → ∃ β, β ∈ app dSeq ∅ ∧ α ∈ β ∧ app f β = β) →
          ∀ α, α ∈ σ_O → ∃ β, β ∈ σ_O ∧ α ∈ β ∧ app f β = β :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_ord_fn_cofinal_fixpoints_on_deltaStar_on_sigmaO
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_ord_fn_cofinal_fixpoints_on_deltaStar_bounded_in_sigmaO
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
          (∀ α, α ∈ app dSeq ∅ → ∃ β, β ∈ app dSeq ∅ ∧ α ∈ β ∧ app f β = β) →
          (∃ α, α ∈ σ_O ∧ ∀ β, β ∈ σ_O → α ∈ β → app f β ≠ β) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_ord_fn_cofinal_fixpoints_on_deltaStar_bounded_in_sigmaO
      oκ oH ep cp hq cqc hcκ

end
end Bk
