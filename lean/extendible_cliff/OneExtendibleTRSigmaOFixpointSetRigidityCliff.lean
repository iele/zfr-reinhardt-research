import OneExtendibleTRSigmaOOrderTypeAndCofinalEmbeddingCliff

/-!
# Pure-`ZF` Wave 125 Front E: `r₀`-Fixed Self-Map Fixpoint-Set `Fix(f) ⊆ σ_O` Rigidity Cliff
(`Wave 125 Front E` — **86th** `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

For any `r₀`-fixed self-map `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`),
let `FixF := sep σ_O (fun α => app f α = α)`. We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_fn_on_sigmaO_fixpoint_set_is_r0_fixed`**:
   `FixF ∈ vRank H ∧ app r₀ FixF = FixF`.
2. **`oneExtendible_intI3_r0_fixed_fn_on_sigmaO_nonempty_fixpoints_meets_deltaStar`**:
   If `∃ α ∈ σ_O, app f α = α`, then `∃ β ∈ app dSeq ∅, app f β = β`.
3. **`no_1extendible_intI3_with_r0_fixed_fn_on_sigmaO_tail_only_fixpoints`** (`⊢ False`):
   Refutes any `r₀`-fixed `f : σ_O → σ_O` having a fixpoint in `σ_O` while having NO fixpoint `< δ*`.
4. **`oneExtendible_intI3_r0_fixed_fn_on_sigmaO_bounded_fixpoints_below_deltaStar`**:
   If `∃ n ∈ omega V, ∀ α ∈ FixF, α ∈ app dSeq n`, then `∀ α ∈ FixF, α ∈ app dSeq ∅`.
5. **`oneExtendible_intI3_r0_fixed_fn_on_sigmaO_tail_fixpoint_hits_every_interval`**:
   If `∃ α ∈ σ_O, app f α = α ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α)`, then
   `∀ n ∈ omega V, ∃ β ∈ σ_O, app f β = β ∧ (app dSeq n = β ∨ app dSeq n ∈ β) ∧ β ∈ app dSeq (succ n)`.
6. **`no_1extendible_intI3_with_r0_fixed_fn_on_sigmaO_fixpoints_splitting_intervals`** (`⊢ False`):
   Refutes `FixF` hitting ordinal interval `m ∈ omega V` while missing ordinal interval `n ∈ omega V`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRSigmaOFixpointSetRigidityCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Minimal `r₀`-Elementarity Helpers (`Wave 125 Front E`) -/

private theorem isVM_tr235 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_235 {p : V → V → Prop}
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

private theorem up_emb2_235 {p : V → V → V → Prop}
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

private theorem up_emb3_235 {p : V → V → V → V → Prop}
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

private theorem elem_mem_iff_235 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    x ∈ y ↔ app r x ∈ app r y :=
  up_emb2_235 (p := fun _ a b => a ∈ b) (UP.mem UT.last.old .last) cH er hx hy

private theorem elem_app_eq_235 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_235 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem isVM_tr235 UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_235 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem isVM_tr235 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_fixes_empty_235 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have heM : (∅ : V) ∈ vRank H :=
    ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have h := (up_emb1_235 (p := fun M x => ∀ z, z ∈ M → z ∉ x)
    (UP.all (UP.neg (UP.mem .last UT.last.old))) cH er heM).mp
    (fun z _ => not_mem_empty z)
  exact ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app heM) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_235 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h := (up_emb2_235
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

private theorem elem_fixes_mem_omega_235 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_235 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_235 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_235 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_235 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (elem_mem_iff_235 cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_235 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨
      ∃ y, y ∈ vRank H ∧ y ∈ app r (omega V) ∧ ∀ z, z ∈ vRank H → (z ∈ x ↔ z ∈ y ∨ z = y) := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr235 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    exact (up_emb1_235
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

/-! ## Section 2: Master Setup (`Wave 125 Front E`) -/

private theorem oneExtendible_w125e_setup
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
    have h := elem_app_eq_235 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_235 cH er₀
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
      UP.ball isVM_tr235 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr235 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_235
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
          UP.all (UP.imp (UP.opMem isVM_tr235 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_235
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_235 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσM _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_235 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσM).mp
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

/-! ## Section 3: Core Fixpoint-Set Rigidity Lemmas (`Wave 125 Front E`) -/

private theorem fixpoint_set_r0_fixed_235 {H r σ f : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσM : σ ∈ vRank H) (hσfix : app r σ = σ)
    (hfM : f ∈ vRank H) (hf : IsFun f σ σ) (hffix : app r f = f) :
    let FixF := sep σ (fun α => app f α = α)
    FixF ∈ vRank H ∧ app r FixF = FixF := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  let FixF := sep σ (fun α => app f α = α)
  have hFix_iff : ∀ α, α ∈ FixF ↔ α ∈ σ ∧ op α α ∈ f := fun α => by
    change α ∈ sep σ (fun α => app f α = α) ↔ α ∈ σ ∧ op α α ∈ f
    rw [mem_sep (by definable)]
    constructor
    · rintro ⟨hα, hfa⟩
      exact ⟨hα, hf.op_mem.mpr ⟨hα, hfa.symm⟩⟩
    · rintro ⟨hα, hop⟩
      exact ⟨hα, (hf.op_mem.mp hop).2.symm⟩
  have hFix_sub : FixF ⊆ σ := fun α hα => ((hFix_iff α).mp hα).1
  have hFixM : FixF ∈ vRank H := hTH _ (hcl.2.2.2.1 hσM) _ (mem_pow.mpr hFix_sub)
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ α, α ∈ M → (α ∈ i.2 ↔ α ∈ i.1.1.2 ∧ op α α ∈ i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.opMem isVM_tr235 .last .last UT.last.old.old)))
  have hsrc : ∀ α, α ∈ vRank H → (α ∈ FixF ↔ α ∈ σ ∧ op α α ∈ f) :=
    fun α _ => hFix_iff α
  have hr : ∀ α, α ∈ vRank H → (α ∈ app r FixF ↔ α ∈ app r σ ∧ op α α ∈ app r f) :=
    (up_emb3_235 (p := fun M σ' f' F' => ∀ α, α ∈ M → (α ∈ F' ↔ α ∈ σ' ∧ op α α ∈ f'))
      dp cH er hσM hfM hFixM).mp hsrc
  rw [hσfix, hffix] at hr
  have hFix_fix : app r FixF = FixF := ext fun α =>
    ⟨fun hα => (hFix_iff α).mpr ((hr α (hTH _ (er.1.app hFixM) α hα)).mp hα),
     fun hα => (hr α (hTH _ hFixM α hα)).mpr ((hFix_iff α).mp hα)⟩
  exact ⟨hFixM, hFix_fix⟩

private theorem r0_fixed_nonempty_subset_meets_d0_235 {H r σ dSeq S : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσM : σ ∈ vRank H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ)
    (_hd_asc : ∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n))
    (hd_cof : ∀ α, α ∈ σ → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hSM : S ∈ vRank H) (hSsub : S ⊆ σ) (hSfix : app r S = S)
    (hne : ∃ α, α ∈ S) :
    ∃ β, β ∈ app dSeq ∅ ∧ β ∈ S := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  obtain ⟨α₀, hα₀⟩ := hne
  obtain ⟨μ, hμS, hμmin⟩ := foundation (neEmpty_of_mem hα₀)
  have hμσ : μ ∈ σ := hSsub μ hμS
  have hμM : μ ∈ vRank H := hTH _ hσM _ hμσ
  have hrμS : app r μ ∈ S := by
    have h := (elem_mem_iff_235 cH er hμM hSM).mp hμS
    rwa [hSfix] at h
  have hμ_fix : app r μ = μ := by
    rcases (oσ.mem hμσ).trichotomy (oσ.mem (hSsub _ hrμS)) with hlt | heq | hgt
    · have dpMin : UP IsVModel (Ctx.nil V).more.more
          (fun M i => ∀ y, y ∈ M → y ∈ i.2 → y ∉ i.1.2) :=
        UP.all (UP.imp (UP.mem .last UT.last.old) (UP.neg (UP.mem .last UT.last.old.old)))
      have hrmin := (up_emb2_235 (p := fun M S' μ' => ∀ y, y ∈ M → y ∈ μ' → y ∉ S')
        dpMin cH er hSM hμM).mp (fun y _ hym => hμmin y hym)
      rw [hSfix] at hrmin
      exact (hrmin μ hμM hlt hμS).elim
    · exact heq.symm
    · exact (hμmin (app r μ) hgt hrμS).elim
  by_cases hd0 : μ ∈ app dSeq ∅
  · exact ⟨μ, hd0, hμS⟩
  · exfalso
    obtain ⟨k₀, hk₀, hμk₀⟩ := hd_cof μ hμσ
    let K := sep (omega V) (fun k => μ ∈ app dSeq k)
    have hk₀K : k₀ ∈ K := (mem_sep (by definable)).mpr ⟨hk₀, hμk₀⟩
    obtain ⟨k, hkK, hkmin⟩ := foundation (neEmpty_of_mem hk₀K)
    obtain ⟨hkω, hμk⟩ := (mem_sep (by definable)).mp hkK
    rcases omega_zero_or_succ hkω with rfl | ⟨n, hnω, rfl⟩
    · exact hd0 hμk
    · have hμn : μ ∉ app dSeq n := fun h =>
        hkmin n (mem_succ.mpr (Or.inr rfl)) ((mem_sep (by definable)).mpr ⟨hnω, h⟩)
      have hdn_σ : app dSeq n ∈ σ := hd_in_σ n hnω
      have hdnM : app dSeq n ∈ vRank H := hTH _ hσM _ hdn_σ
      rcases (oσ.mem hdn_σ).trichotomy (oσ.mem hμσ) with hlt | heq | hgt
      · have hrlt := (elem_mem_iff_235 cH er hdnM hμM).mp hlt
        rw [← hds n hnω, hμ_fix] at hrlt
        exact mem_not_self _ ((oσ.mem hμσ).1 _ hrlt _ hμk)
      · have hreq : app dSeq (succ n) = μ := by rw [hds n hnω, heq, hμ_fix]
        rw [hreq, ← heq] at hμk
        exact mem_not_self _ hμk
      · exact hμn hgt

private theorem r0_fixed_interval_shift_iff_235 {H r σ dSeq S : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσM : σ ∈ vRank H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hSM : S ∈ vRank H) (hSfix : app r S = S)
    {j : V} (hj : j ∈ omega V) :
    (∃ β, β ∈ S ∧ (app dSeq j = β ∨ app dSeq j ∈ β) ∧ β ∈ app dSeq (succ j)) ↔
    (∃ β, β ∈ S ∧ (app dSeq (succ j) = β ∨ app dSeq (succ j) ∈ β) ∧ β ∈ app dSeq (succ (succ j))) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hdjM : app dSeq j ∈ vRank H := hTH _ hσM _ (hd_in_σ j hj)
  have hdsjM : app dSeq (succ j) ∈ vRank H := hTH _ hσM _ (hd_in_σ (succ j) (succ_mem_omega hj))
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∃ β, β ∈ M ∧ β ∈ i.1.1.2 ∧ (i.1.2 = β ∨ i.1.2 ∈ β) ∧ β ∈ i.2) :=
    UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
      (UP.and (UP.or (UP.eq UT.last.old.old .last) (UP.mem UT.last.old.old .last))
        (UP.mem .last UT.last.old)))
  have h := up_emb3_235
    (p := fun M S' x' y' => ∃ β, β ∈ M ∧ β ∈ S' ∧ (x' = β ∨ x' ∈ β) ∧ β ∈ y')
    dp cH er hSM hdjM hdsjM
  rw [hSfix, ← hds j hj, ← hds (succ j) (succ_mem_omega hj)] at h
  constructor
  · rintro ⟨β, hβS, hlo, hhi⟩
    obtain ⟨β', _, hβ'S, hlo', hhi'⟩ := h.mp ⟨β, hTH _ hSM _ hβS, hβS, hlo, hhi⟩
    exact ⟨β', hβ'S, hlo', hhi'⟩
  · rintro ⟨β, hβS, hlo, hhi⟩
    obtain ⟨β', _, hβ'S, hlo', hhi'⟩ := h.mpr ⟨β, hTH _ hSM _ hβS, hβS, hlo, hhi⟩
    exact ⟨β', hβ'S, hlo', hhi'⟩

/-! ## Section 4: Public Theorems 1–6 (`Wave 125 Front E`) -/

/-- **Theorem 1 (`Wave 125 Front E`)**:
For ANY `r₀`-fixed self-map `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`),
its fixpoint set `FixF := sep σ_O (fun α => app f α = α)` satisfies
`FixF ∈ vRank H ∧ app r₀ FixF = FixF`. -/
theorem oneExtendible_intI3_r0_fixed_fn_on_sigmaO_fixpoint_set_is_r0_fixed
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
      ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
        let FixF := sep σ_O (fun α => app f α = α)
        FixF ∈ vRank H ∧ app r₀ FixF = FixF := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσM, hσ_fix, _, _, _, _, _⟩ :=
    oneExtendible_w125e_setup oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f hfM hf hffix => fixpoint_set_r0_fixed_235 cH er₀ hσM hσ_fix hfM hf hffix⟩

/-- **Theorem 2 (`Wave 125 Front E`)**:
Every `r₀`-fixed self-map `f ∈ vRank H` of `σ_O` with ANY fixpoint in `σ_O`
must already have a fixpoint strictly below `δ* = app dSeq ∅`. -/
theorem oneExtendible_intI3_r0_fixed_fn_on_sigmaO_nonempty_fixpoints_meets_deltaStar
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
        (∃ α, α ∈ σ_O ∧ app f α = α) →
        ∃ β, β ∈ app dSeq ∅ ∧ app f β = β := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hσ_fix,
    hd_in_σ, _, hd_asc, hd_cof, hds⟩ :=
    oneExtendible_w125e_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hf hffix ⟨α, hα, hfa⟩ => ?_⟩
  obtain ⟨hFixM, hFix_fix⟩ := fixpoint_set_r0_fixed_235 cH er₀ hσM hσ_fix hfM hf hffix
  let σ_O := un (repl (omega V) fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))
  let FixF := sep σ_O (fun α => app f α = α)
  have hSsub : FixF ⊆ σ_O := fun x hx => ((mem_sep (by definable)).mp hx).1
  obtain ⟨β, hβd0, hβS⟩ := r0_fixed_nonempty_subset_meets_d0_235 cH er₀ oσ hσM
    hd_in_σ hd_asc hd_cof hds hFixM hSsub hFix_fix
    ⟨α, (mem_sep (by definable)).mpr ⟨hα, hfa⟩⟩
  exact ⟨β, hβd0, ((mem_sep (by definable)).mp hβS).2⟩

/-- **Theorem 3 (`Wave 125 Front E`, `⊢ False`)**:
Refutes ANY `r₀`-fixed `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`) having a fixpoint
in `σ_O` while having NO fixpoint strictly below `δ* = app dSeq ∅`. -/
theorem no_1extendible_intI3_with_r0_fixed_fn_on_sigmaO_tail_only_fixpoints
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
        (∃ α, α ∈ σ_O ∧ app f α = α) →
        (∀ β, β ∈ app dSeq ∅ → app f β ≠ β) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hσ_fix,
    hd_in_σ, _, hd_asc, hd_cof, hds⟩ :=
    oneExtendible_w125e_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hf hffix ⟨α, hα, hfa⟩ hno => ?_⟩
  obtain ⟨hFixM, hFix_fix⟩ := fixpoint_set_r0_fixed_235 cH er₀ hσM hσ_fix hfM hf hffix
  let σ_O := un (repl (omega V) fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))
  let FixF := sep σ_O (fun α => app f α = α)
  have hSsub : FixF ⊆ σ_O := fun x hx => ((mem_sep (by definable)).mp hx).1
  obtain ⟨β, hβd0, hβS⟩ := r0_fixed_nonempty_subset_meets_d0_235 cH er₀ oσ hσM
    hd_in_σ hd_asc hd_cof hds hFixM hSsub hFix_fix
    ⟨α, (mem_sep (by definable)).mpr ⟨hα, hfa⟩⟩
  exact hno β hβd0 ((mem_sep (by definable)).mp hβS).2

/-- **Theorem 4 (`Wave 125 Front E`)**:
If `FixF` is bounded below `σ_O` (`∃ n ∈ omega V, ∀ α ∈ FixF, α ∈ app dSeq n`),
then every fixpoint lies strictly below `δ* = app dSeq ∅` (`∀ α ∈ FixF, α ∈ app dSeq ∅`). -/
theorem oneExtendible_intI3_r0_fixed_fn_on_sigmaO_bounded_fixpoints_below_deltaStar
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
        let FixF := sep σ_O (fun α => app f α = α)
        (∃ n, n ∈ omega V ∧ ∀ α, α ∈ FixF → α ∈ app dSeq n) →
        ∀ α, α ∈ FixF → α ∈ app dSeq ∅ := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσM, hσ_fix,
    hd_in_σ, _, _, _, hds⟩ :=
    oneExtendible_w125e_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hf hffix ⟨n₀, hn₀, hbdd₀⟩ => ?_⟩
  obtain ⟨hFixM, hFix_fix⟩ := fixpoint_set_r0_fixed_235 cH er₀ hσM hσ_fix hfM hf hffix
  let σ_O := un (repl (omega V) fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))
  let FixF := sep σ_O (fun α => app f α = α)
  let B := sep (omega V) (fun n => ∀ α, α ∈ FixF → α ∈ app (iterOrdSeq (app p t₀) δstar) n)
  have hn₀B : n₀ ∈ B := (mem_sep (by definable)).mpr ⟨hn₀, hbdd₀⟩
  obtain ⟨m, hmB, hmmin⟩ := foundation (neEmpty_of_mem hn₀B)
  obtain ⟨hmω, hmbdd⟩ := (mem_sep (by definable)).mp hmB
  rcases omega_zero_or_succ hmω with rfl | ⟨k, hkω, rfl⟩
  · exact hmbdd
  · exfalso
    have hdkM : app (iterOrdSeq (app p t₀) δstar) k ∈ vRank H :=
      hTH _ hσM _ (hd_in_σ k hkω)
    have dpSub : UP IsVModel (Ctx.nil V).more.more
        (fun M i => ∀ α, α ∈ M → α ∈ i.1.2 → α ∈ i.2) :=
      UP.all (UP.imp (UP.mem .last UT.last.old.old) (UP.mem .last UT.last.old))
    have hiff := up_emb2_235 (p := fun M S' x' => ∀ α, α ∈ M → α ∈ S' → α ∈ x')
      dpSub cH er₀ hFixM hdkM
    rw [hFix_fix, ← hds k hkω] at hiff
    have hkbdd : ∀ α, α ∈ FixF → α ∈ app (iterOrdSeq (app p t₀) δstar) k := by
      have hr : ∀ α, α ∈ vRank H → α ∈ FixF → α ∈ app (iterOrdSeq (app p t₀) δstar) (succ k) :=
        fun α _ hα => hmbdd α hα
      intro α hα
      exact hiff.mpr hr α (hTH _ hFixM α hα) hα
    exact hmmin k (mem_succ.mpr (Or.inr rfl)) ((mem_sep (by definable)).mpr ⟨hkω, hkbdd⟩)

/-- **Theorem 5 (`Wave 125 Front E`)**:
If an `r₀`-fixed self-map `f ∈ vRank H` of `σ_O` has ANY fixpoint `α ∈ σ_O` with
`app dSeq ∅ = α ∨ app dSeq ∅ ∈ α`, then `FixF` hits EVERY ordinal interval `[dSeq n, dSeq (succ n))`. -/
theorem oneExtendible_intI3_r0_fixed_fn_on_sigmaO_tail_fixpoint_hits_every_interval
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
        (∃ α, α ∈ σ_O ∧ app f α = α ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α)) →
        ∀ n, n ∈ omega V →
          ∃ β, β ∈ σ_O ∧ app f β = β ∧
            (app dSeq n = β ∨ app dSeq n ∈ β) ∧ β ∈ app dSeq (succ n) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσM, hσ_fix,
    hd_in_σ, _, _, hd_cof, hds⟩ :=
    oneExtendible_w125e_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hf hffix ⟨α, hασ, hfa, htail⟩ => ?_⟩
  obtain ⟨hFixM, hFix_fix⟩ := fixpoint_set_r0_fixed_235 cH er₀ hσM hσ_fix hfM hf hffix
  let σ_O := un (repl (omega V) fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))
  let FixF := sep σ_O (fun α => app f α = α)
  let dSeq := iterOrdSeq (app p t₀) δstar
  let P : V → Prop := fun j =>
    ∃ β, β ∈ FixF ∧ (app dSeq j = β ∨ app dSeq j ∈ β) ∧ β ∈ app dSeq (succ j)
  have hP_iff : ∀ j, j ∈ omega V → (P j ↔ P (succ j)) := fun j hj =>
    r0_fixed_interval_shift_iff_235 cH er₀ hσM hd_in_σ hds hFixM hFix_fix hj
  have hα_not_d0 : α ∉ app dSeq ∅ := by
    intro h
    rcases htail with heq | hlt
    · rw [heq] at h; exact mem_not_self _ h
    · exact mem_not_self _ ((oσ.mem hασ).1 _ hlt _ h)
  obtain ⟨k₀, hk₀, hαk₀⟩ := hd_cof α hασ
  let K := sep (omega V) (fun k => α ∈ app dSeq k)
  have hk₀K : k₀ ∈ K := (mem_sep (by definable)).mpr ⟨hk₀, hαk₀⟩
  obtain ⟨k, hkK, hkmin⟩ := foundation (neEmpty_of_mem hk₀K)
  obtain ⟨hkω, hαk⟩ := (mem_sep (by definable)).mp hkK
  have hPm : ∃ m, m ∈ omega V ∧ P m := by
    rcases omega_zero_or_succ hkω with rfl | ⟨m, hmω, rfl⟩
    · exact (hα_not_d0 hαk).elim
    · have hα_not_m : α ∉ app dSeq m := fun h =>
        hkmin m (mem_succ.mpr (Or.inr rfl)) ((mem_sep (by definable)).mpr ⟨hmω, h⟩)
      have hdm_le : app dSeq m = α ∨ app dSeq m ∈ α := by
        rcases (oσ.mem (hd_in_σ m hmω)).trichotomy (oσ.mem hασ) with hlt | heq | hgt
        · exact Or.inr hlt
        · exact Or.inl heq
        · exact (hα_not_m hgt).elim
      exact ⟨m, hmω, α, (mem_sep (by definable)).mpr ⟨hασ, hfa⟩, hdm_le, hαk⟩
  have hP0 : P ∅ := by
    apply Classical.byContradiction
    intro hnot0
    have hnot_all : ∀ j, j ∈ omega V → ¬ P j :=
      omega_induction (fun j => ¬ P j) (by dsimp only [P]; definable) hnot0
        (fun j hj ih hp => ih ((hP_iff j hj).mpr hp))
    obtain ⟨m, hmω, hpm⟩ := hPm
    exact hnot_all m hmω hpm
  have hall : ∀ n, n ∈ omega V → P n :=
    omega_induction P (by dsimp only [P]; definable) hP0
      (fun j hj ih => (hP_iff j hj).mp ih)
  intro n hn
  obtain ⟨β, hβF, hlo, hhi⟩ := hall n hn
  obtain ⟨hβσ, hfβ⟩ := (mem_sep (by definable)).mp hβF
  exact ⟨β, hβσ, hfβ, hlo, hhi⟩

/-- **Theorem 6 (`Wave 125 Front E`, `⊢ False`)**:
Refutes `FixF` hitting ordinal interval `m ∈ omega V` (`[dSeq m, dSeq (succ m))`)
while missing ordinal interval `n ∈ omega V` (`[dSeq n, dSeq (succ n))`). -/
theorem no_1extendible_intI3_with_r0_fixed_fn_on_sigmaO_fixpoints_splitting_intervals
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
        m ∈ omega V → n ∈ omega V →
        (∃ β, β ∈ σ_O ∧ app f β = β ∧
          (app dSeq m = β ∨ app dSeq m ∈ β) ∧ β ∈ app dSeq (succ m)) →
        (∀ β, β ∈ σ_O → app f β = β →
          (app dSeq n = β ∨ app dSeq n ∈ β) → β ∉ app dSeq (succ n)) → False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσM, hσ_fix,
    hd_in_σ, _, _, _, hds⟩ :=
    oneExtendible_w125e_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun f m n hfM hf hffix hm hn ⟨β, hβσ, hfβ, hlo, hhi⟩ hmiss => ?_⟩
  obtain ⟨hFixM, hFix_fix⟩ := fixpoint_set_r0_fixed_235 cH er₀ hσM hσ_fix hfM hf hffix
  let σ_O := un (repl (omega V) fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))
  let FixF := sep σ_O (fun α => app f α = α)
  let dSeq := iterOrdSeq (app p t₀) δstar
  let P : V → Prop := fun j =>
    ∃ γ, γ ∈ FixF ∧ (app dSeq j = γ ∨ app dSeq j ∈ γ) ∧ γ ∈ app dSeq (succ j)
  have hP_iff : ∀ j, j ∈ omega V → (P j ↔ P (succ j)) := fun j hj =>
    r0_fixed_interval_shift_iff_235 cH er₀ hσM hd_in_σ hds hFixM hFix_fix hj
  have hPm : P m := ⟨β, (mem_sep (by definable)).mpr ⟨hβσ, hfβ⟩, hlo, hhi⟩
  by_cases hP0 : P ∅
  · have hall : ∀ j, j ∈ omega V → P j :=
      omega_induction P (by dsimp only [P]; definable) hP0 (fun j hj ih => (hP_iff j hj).mp ih)
    obtain ⟨γ, hγF, hγlo, hγhi⟩ := hall n hn
    obtain ⟨hγσ, hfγ⟩ := (mem_sep (by definable)).mp hγF
    exact hmiss γ hγσ hfγ hγlo hγhi
  · have hnot_all : ∀ j, j ∈ omega V → ¬ P j :=
      omega_induction (fun j => ¬ P j) (by dsimp only [P]; definable) hP0
        (fun j hj ih hp => ih ((hP_iff j hj).mpr hp))
    exact hnot_all m hm hPm

end OneExtendibleTRSigmaOFixpointSetRigidityCliff

/-! ## Section 5: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_on_sigmaO_fixpoint_set_is_r0_fixed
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
        ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
          let FixF := sep σ_O (fun α => app f α = α)
          FixF ∈ vRank H ∧ app r₀ FixF = FixF :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_on_sigmaO_fixpoint_set_is_r0_fixed
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_on_sigmaO_nonempty_fixpoints_meets_deltaStar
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
          (∃ α, α ∈ σ_O ∧ app f α = α) →
          ∃ β, β ∈ app dSeq ∅ ∧ app f β = β :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_on_sigmaO_nonempty_fixpoints_meets_deltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fn_on_sigmaO_tail_only_fixpoints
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
          (∃ α, α ∈ σ_O ∧ app f α = α) →
          (∀ β, β ∈ app dSeq ∅ → app f β ≠ β) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fn_on_sigmaO_tail_only_fixpoints
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_on_sigmaO_bounded_fixpoints_below_deltaStar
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
          let FixF := sep σ_O (fun α => app f α = α)
          (∃ n, n ∈ omega V ∧ ∀ α, α ∈ FixF → α ∈ app dSeq n) →
          ∀ α, α ∈ FixF → α ∈ app dSeq ∅ :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_on_sigmaO_bounded_fixpoints_below_deltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_on_sigmaO_tail_fixpoint_hits_every_interval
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
          (∃ α, α ∈ σ_O ∧ app f α = α ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α)) →
          ∀ n, n ∈ omega V →
            ∃ β, β ∈ σ_O ∧ app f β = β ∧
              (app dSeq n = β ∨ app dSeq n ∈ β) ∧ β ∈ app dSeq (succ n) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_on_sigmaO_tail_fixpoint_hits_every_interval
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fn_on_sigmaO_fixpoints_splitting_intervals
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
          m ∈ omega V → n ∈ omega V →
          (∃ β, β ∈ σ_O ∧ app f β = β ∧
            (app dSeq m = β ∨ app dSeq m ∈ β) ∧ β ∈ app dSeq (succ m)) →
          (∀ β, β ∈ σ_O → app f β = β →
            (app dSeq n = β ∨ app dSeq n ∈ β) → β ∉ app dSeq (succ n)) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fn_on_sigmaO_fixpoints_splitting_intervals
      oκ oH ep cp hq cqc hcκ

end
end Bk
