import OneExtendibleTRLaverRankShellPropagationAndTopShellCliff

/-!
# Pure-`ZF` Wave 119: Complete Bidirectional 0-1 Rank-Shell & Ordinal-Interval Law
(`Wave 119 Gen-229`, `Track LVII` — Historic 70th `extendible_cliff/` Module)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

Via `r₀`-elementarity pullback on existential statements over `vRank H`, we prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_subset_rank_shell_zero_one_law`**:
   For ANY `r₀`-fixed set `X ∈ vRank H` (`app r₀ X = X`) and ALL `n ∈ omega V`:
   `(∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔`
   `(∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))`.
2. **`no_1extendible_intI3_with_r0_fixed_subset_splitting_rank_shells`** (`⊢ False`):
   Refutes ANY `r₀`-fixed set `X ∈ vRank H` meeting rank shell `m` while missing rank shell `n`
   (for any `m, n ∈ omega V`, in either order).
3. **`oneExtendible_intI3_r0_fixed_subset_ordinal_interval_zero_one_law`**:
   For ANY `r₀`-fixed set `A ∈ vRank H` (`app r₀ A = A`) and ALL `n ∈ omega V`:
   `(∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔`
   `(∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅))`.
4. **`no_1extendible_intI3_with_r0_fixed_subset_splitting_ordinal_intervals`** (`⊢ False`):
   Refutes ANY `r₀`-fixed set `A ∈ vRank H` meeting ordinal interval `[dSeq m, dSeq (m+1))`
   while missing ordinal interval `[dSeq n, dSeq (n+1))` (for any `m, n ∈ omega V`).
5. **`oneExtendible_intI3_r0_fixed_subset_of_vSigmaO_misses_first_shell_iff_in_vDeltaStar`**:
   For ANY `r₀`-fixed subset `X ∈ vRank H` of `vRank σ_O`:
   `(∀ x, x ∈ X → ¬ (x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) ↔`
   `(∀ x, x ∈ X → x ∈ vRank (app dSeq ∅))`.
6. **`no_1extendible_intI3_with_r0_fixed_subset_of_vSigmaO_meeting_annulus_missing_first_shell`** (`⊢ False`):
   Refutes ANY `r₀`-fixed subset `X ∈ vRank H` of `vRank σ_O` containing an element outside
   `vRank (app dSeq ∅)` while missing the first rank shell `vRank (app dSeq (succ ∅)) \ vRank (app dSeq ∅)`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRLaverBidirectionalShellZeroOneLawCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementary-Embedding Helpers over `vRank H` -/

private theorem isVM_tr229 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_229 {p : V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more (fun M i => p M i.2))
    {H r x : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) :
    p (vRank H) x ↔ p (vRank H) (app r x) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more) v := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have h1 := hφ _ hMH ((), x) ((InM.nil _ ()).more hx)
  have h2 := hφ _ hMH ((), app r x) ((InM.nil _ ()).more (er.1.app hx))
  have h3 := er.2 φ (fun _ => x) (fun _ => hx)
  exact h1.symm.trans (h3.trans h2)

private theorem up_emb2_229 {p : V → V → V → Prop}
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

private theorem up_emb3_229 {p : V → V → V → V → Prop}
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

private theorem elem_fixes_empty_229 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_229 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_229 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_229 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_229 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_229 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_229 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_229 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_229 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_229 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_229 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr229 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_229
      (p := fun M w => ∀ x, x ∈ w →
        (∀ z, z ∈ M → z ∉ x) ∨
        ∃ y, y ∈ M ∧ y ∈ w ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y))
      dp cH er hwM).mp fun x hx => by
        rcases omega_zero_or_succ hx with rfl | ⟨y, hy, rfl⟩
        · exact Or.inl fun z _ => not_mem_empty z
        · exact Or.inr ⟨y, hTH _ hwM _ hy, hy, fun z _ => mem_succ⟩
    intro x hx
    rcases hrw x hx with h0 | ⟨y, hyM, hyw, heq⟩
    · left; exact h0
    · right
      refine ⟨y, hyw, ext fun z => ⟨fun hz => mem_succ.mpr
        ((heq z (hTH _ (hTH _ (er.1.app hwM) x hx) z hz)).mp hz), fun hz => ?_⟩⟩
      have hzM : z ∈ vRank H := by
        rcases mem_succ.mp hz with h' | rfl
        · exact hTH _ hyM z h'
        · exact hyM
      exact (heq z hzM).mpr (mem_succ.mp hz)
  rcases hord_rw.trichotomy ord_omega with hlt | heq | hgt
  · exact (mem_not_self _ (hsub1 _ hlt)).elim
  · exact heq
  · exfalso
    let S := sep (app r (omega V)) (fun x => x ∉ omega V)
    have hSne : S ≠ ∅ := fun h => by
      have : omega V ∈ S := (mem_sep (by definable)).mpr ⟨hgt, mem_not_self _⟩
      exact not_mem_empty _ (h ▸ this)
    obtain ⟨m, hmS, hmin⟩ := foundation hSne
    obtain ⟨hmw, hm_not⟩ := (mem_sep (by definable)).mp hmS
    rcases hlim_rw m hmw with h0 | ⟨y, hyw, rfl⟩
    · have hm0 : m = ∅ := ext fun z =>
        ⟨fun hz => (h0 z (hTH _ (hTH _ (er.1.app hwM) m hmw) z hz) hz).elim,
         fun hz => (not_mem_empty z hz).elim⟩
      exact hm_not (hm0 ▸ empty_mem_omega)
    · have hy_in : y ∈ omega V := Classical.byContradiction fun hy_not =>
        hmin y (self_mem_succ y) ((mem_sep (by definable)).mpr ⟨hyw, hy_not⟩)
      exact hm_not (succ_mem_omega hy_in)

private theorem elem_app_eq_229 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_229 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem isVM_tr229 UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_229 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem isVM_tr229 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_vRank_229 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_229 (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

/-! ## Section 2: `σ_O` Properties and Master Wave 119 Setup -/

private theorem sigmaO_props_229
    {κ H p t₀ : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (er₀ : Elementary (vRank H) (app p t₀)) (hfixκ : app (app p t₀) κ = κ)
    (hstep : ∀ n, n ∈ omega V →
      app (iterOrdSeq (app p t₀) (trace p κ κ)) (succ n) =
        app (app p t₀) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))
    (hmem_all : ∀ n, n ∈ omega V →
      app (iterOrdSeq (app p t₀) (trace p κ κ)) n ∈ KW κ κ)
    (hasc : ∀ n, n ∈ omega V →
      app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n) ∈
        app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) (succ n))) :
    let r₀ := app p t₀
    let uSeq := iterOrdSeq r₀ (trace p κ κ)
    let ρ := fun n => app (kRank κ κ) (app uSeq n)
    let σ_O := un (repl (omega V) ρ)
    Ord σ_O ∧ σ_O ∈ H ∧ IsLimitOrd σ_O ∧ app r₀ σ_O = σ_O ∧
    (∀ n, n ∈ omega V → ρ n ∈ σ_O) ∧
    (∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n)) ∧
    (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ ρ n) := by
  intro r₀ uSeq ρ σ_O
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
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
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn => hmemKS _ (hmem_all n hn)
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := hmem_all n hn
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_229 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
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
  have hσVH : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hρ_mem_σ : ∀ n, n ∈ omega V → ρ n ∈ σ_O := fun n hn =>
    (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have h0_mem_σ : (∅ : V) ∈ σ_O :=
    oσ.1 _ (hρ_mem_σ ∅ empty_mem_omega) _ (by
      have oρ0 : Ord (ρ ∅) := hρ_ord ∅ empty_mem_omega
      rcases oρ0.trichotomy (ord_omega.mem empty_mem_omega) with h | h | h
      · exact (not_mem_empty _ h).elim
      · exfalso
        have h0f : app r₀ ∅ = ∅ := elem_fixes_empty_229 cH er₀
        have : app r₀ (ρ ∅) = ρ ∅ := by rw [← h] at h0f; exact h0f
        have hlt : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
        rw [← hρ_shift ∅ empty_mem_omega, this] at hlt
        exact mem_not_self _ hlt
      · exact h)
  have hsucc_mem_σ : ∀ α, α ∈ σ_O → succ α ∈ σ_O := by
    intro α hα
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have oα : Ord α := oσ.mem hα
    have hρn_ord : Ord (ρ n) := hρ_ord n hn
    have hsub : succ α ⊆ ρ n := fun z hz => by
      rcases mem_succ.mp hz with h | rfl
      · exact hρn_ord.1 α hαn z h
      · exact hαn
    have hlt : succ α ∈ ρ (succ n) := by
      rcases oα.succ.trichotomy hρn_ord with h | h | h
      · exact (hρ_ord (succ n) (succ_mem_omega hn)).1 _ (hasc n hn) _ h
      · exact h ▸ hasc n hn
      · exact (mem_not_self _ (hsub _ h)).elim
    exact (hσ_iff (succ α)).mpr ⟨succ n, succ_mem_omega hn, hlt⟩
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hgρ_fun : IsFun (graph (omega V) ρ) (omega V) σ_O := isFun_graph dρ hρ_mem_σ
  have hgρM : graph (omega V) ρ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσVH) _ (mem_funcs.mpr hgρ_fun)
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_229 cH er₀
  have hσ_fix : app r₀ σ_O = σ_O := by
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ β, β ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
      UP.ball isVM_tr229 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr229 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd_src : ∀ β, β ∈ σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) ρ ∧ β ∈ y := by
      intro β hβ
      obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      exact ⟨n, hTH _ hwM _ hn, hn, ρ n, hTH _ hσVH _ (hρ_mem_σ n hn),
        hgρ_fun.op_mem.mpr ⟨hn, (app_graph dρ hn).symm⟩, hβn⟩
    have hfwd := (up_emb3_229
      (p := fun M w' g' σ' => ∀ β, β ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
      dpFwd cH er₀ hwM hgρM hσVH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) ρ) → z = app r₀ (ρ n) := by
        have h := (up_emb3_229
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          (UP.all (UP.imp (UP.opMem isVM_tr229 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))) cH er₀ hgρM hnM hρnM).mp
          (fun z _ hz => (hgρ_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_229 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff β).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hβy⟩
    · obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun γ hγ => (hσ_iff γ).mpr ⟨n, hn, hγ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_229 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      have hβ_lt : β ∈ ρ (succ n) :=
        (hρ_ord (succ n) (succ_mem_omega hn)).1 _ (hasc n hn) _ hβn
      exact hsub_r β hβ_lt
  exact ⟨oσ, hσH, ⟨oσ, h0_mem_σ, hsucc_mem_σ⟩, hσ_fix, hρ_mem_σ, hρ_shift, fun α hα => (hσ_iff α).mp hα⟩

/-- Master Wave 119 setup: witnesses `δstar := ρ ∅` so that `dSeq n = ρ n` for all
`n ∈ omega V`, `app r₀ σ_O = σ_O`, and `σ_O = ⋃ Im(dSeq)`. -/
private theorem oneExtendible_w119_setup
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
      Ord σ_O ∧ σ_O ∈ H ∧ IsLimitOrd σ_O ∧ app r₀ σ_O = σ_O ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ σ_O) ∧
      (∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n)) ∧
      (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n) := by
  obtain ⟨_, _, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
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
  obtain ⟨oσ, hσH, hlimσ, hσfix, hρ_mem_σ, hρ_shift, hρ_cov⟩ :=
    sigmaO_props_229 oκ oH ep cp er₀ hfixκ hstep (fun n hn => (hmem_all n hn).1) hasc
  have hd0 : app dSeq ∅ = δstar := by unfold dSeq iterOrdSeq; exact omegaRec_zero dr₀
  have hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n) := fun n hn => by
    unfold dSeq iterOrdSeq; exact omegaRec_succ dr₀ hn
  have hd_eq_ρ : ∀ n, n ∈ omega V → app dSeq n = ρ n :=
    omega_induction (fun n => app dSeq n = ρ n) (by unfold dSeq ρ iterOrdSeq; definable)
      hd0
      (fun n hn ih => by rw [hds n hn, ih, hρ_shift n hn])
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hlimσ, hσfix,
    fun n hn => by rw [hd_eq_ρ n hn]; exact hρ_mem_σ n hn,
    hds,
    fun α hα => by
      obtain ⟨n, hn, hαn⟩ := hρ_cov α hα
      exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩⟩

/-! ## Section 3: Bidirectional Elementarity-Pullback Step Helpers (`Wave 119 Gen-229`) -/

private theorem rank_shell_iff_step_229 {H r σ_O dSeq X k : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hXM : X ∈ vRank H) (hXfix : app r X = X) (hk : k ∈ omega V) :
    (∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ (succ k))) ∧ x ∉ vRank (app dSeq (succ k))) ↔
    (∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ k)) ∧ x ∉ vRank (app dSeq k)) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hsk : succ k ∈ omega V := succ_mem_omega hk
  have hssk : succ (succ k) ∈ omega V := succ_mem_omega hsk
  have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
  have hdskH : app dSeq (succ k) ∈ H := oH.mem_trans hσH (hd_in_σ (succ k) hsk)
  have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
  have hVdskM : vRank (app dSeq (succ k)) ∈ vRank H := vRank_mem_vRank oH hdskH
  have hrVdk : app r (vRank (app dSeq k)) = vRank (app dSeq (succ k)) := by
    rw [elem_preserves_vRank_229 cH er (oσ.mem (hd_in_σ k hk)) hdkH
      (by rw [← hds k hk]; exact oσ.mem (hd_in_σ (succ k) hsk)), ← hds k hk]
  have hrVdsk : app r (vRank (app dSeq (succ k))) = vRank (app dSeq (succ (succ k))) := by
    rw [elem_preserves_vRank_229 cH er (oσ.mem (hd_in_σ (succ k) hsk)) hdskH
      (by rw [← hds (succ k) hsk]; exact oσ.mem (hd_in_σ (succ (succ k)) hssk)), ← hds (succ k) hsk]
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∃ x, x ∈ M ∧ x ∈ i.1.1.2 ∧ x ∈ i.2 ∧ x ∉ i.1.2) :=
    UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
      (UP.and (UP.mem .last UT.last.old) (UP.neg (UP.mem .last UT.last.old.old))))
  have heq := up_emb3_229
    (p := fun M X' Va Vb => ∃ x, x ∈ M ∧ x ∈ X' ∧ x ∈ Vb ∧ x ∉ Va)
    dp cH er hXM hVdkM hVdskM
  rw [hXfix, hrVdk, hrVdsk] at heq
  constructor
  · intro ⟨x, hxX, hx_in, hx_out⟩
    obtain ⟨y, _, hyX, hy_in, hy_out⟩ := heq.mpr ⟨x, hTH _ hXM _ hxX, hxX, hx_in, hx_out⟩
    exact ⟨y, hyX, hy_in, hy_out⟩
  · intro ⟨x, hxX, hx_in, hx_out⟩
    obtain ⟨y, _, hyX, hy_in, hy_out⟩ := heq.mp ⟨x, hTH _ hXM _ hxX, hxX, hx_in, hx_out⟩
    exact ⟨y, hyX, hy_in, hy_out⟩

private theorem ordinal_interval_iff_step_229 {H r σ_O dSeq A k : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσH : σ_O ∈ H)
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n))
    (hAM : A ∈ vRank H) (hAfix : app r A = A) (hk : k ∈ omega V) :
    (∃ α, α ∈ A ∧ (app dSeq (succ k) = α ∨ app dSeq (succ k) ∈ α) ∧ α ∈ app dSeq (succ (succ k))) ↔
    (∃ α, α ∈ A ∧ (app dSeq k = α ∨ app dSeq k ∈ α) ∧ α ∈ app dSeq (succ k)) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hsk : succ k ∈ omega V := succ_mem_omega hk
  have hdkM : app dSeq k ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ k hk))
  have hdskM : app dSeq (succ k) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH (hd_in_σ (succ k) hsk))
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∃ α, α ∈ M ∧ α ∈ i.1.1.2 ∧ (i.1.2 = α ∨ i.1.2 ∈ α) ∧ α ∈ i.2) :=
    UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
      (UP.and (UP.or (UP.eq UT.last.old.old .last) (UP.mem UT.last.old.old .last))
        (UP.mem .last UT.last.old)))
  have heq := up_emb3_229
    (p := fun M A' a b => ∃ α, α ∈ M ∧ α ∈ A' ∧ (a = α ∨ a ∈ α) ∧ α ∈ b)
    dp cH er hAM hdkM hdskM
  rw [hAfix, ← hds k hk, ← hds (succ k) hsk] at heq
  constructor
  · intro ⟨α, hαA, hle, hlt⟩
    obtain ⟨β, _, hβA, hle', hlt'⟩ := heq.mpr ⟨α, hTH _ hAM _ hαA, hαA, hle, hlt⟩
    exact ⟨β, hβA, hle', hlt'⟩
  · intro ⟨α, hαA, hle, hlt⟩
    obtain ⟨β, _, hβA, hle', hlt'⟩ := heq.mp ⟨α, hTH _ hAM _ hαA, hαA, hle, hlt⟩
    exact ⟨β, hβA, hle', hlt'⟩

/-! ## Section 4: Public Theorems 1–6 (`Wave 119 Gen-229`) -/

/-- **Theorem 1 (`Wave 119 Gen-229`)**:
Complete Bidirectional 0-1 Rank-Shell Law: for ANY `r₀`-fixed set `X ∈ vRank H`
(`app r₀ X = X`) and ALL `n ∈ omega V`, `X` meets rank shell `n` if and only if
`X` meets rank shell `∅`. -/
theorem oneExtendible_intI3_r0_fixed_subset_rank_shell_zero_one_law
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ X, X ∈ vRank H → app r₀ X = X →
        ∀ n, n ∈ omega V →
          ((∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔
          (∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _, _, hd_in_σ, hds, _⟩ :=
    oneExtendible_w119_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun X hXM hXfix => ?_⟩
  refine omega_induction
    (fun n =>
      (∃ x, x ∈ X ∧
        x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) (succ n)) ∧
        x ∉ vRank (app (iterOrdSeq (app p t₀) δstar) n)) ↔
      (∃ x, x ∈ X ∧
        x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) (succ ∅)) ∧
        x ∉ vRank (app (iterOrdSeq (app p t₀) δstar) ∅)))
    (by definable) Iff.rfl ?_
  intro k hk ih
  exact (rank_shell_iff_step_229 cH er₀ oσ hσH hd_in_σ hds hXM hXfix hk).trans ih

/-- **Theorem 2 (`Wave 119 Gen-229`, `⊢ False`)**:
Refutes ANY `r₀`-fixed set `X ∈ vRank H` that meets rank shell `m` (`m ∈ omega V`)
while missing rank shell `n` (`n ∈ omega V`), in either order (`m < n` or `m > n`). -/
theorem no_1extendible_intI3_with_r0_fixed_subset_splitting_rank_shells
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ X, X ∈ vRank H → app r₀ X = X →
        (∃ m, m ∈ omega V ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ m)) ∧ x ∉ vRank (app dSeq m)) →
        (∃ n, n ∈ omega V ∧ ∀ y, y ∈ X → ¬(y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n))) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hlaw⟩ :=
    oneExtendible_intI3_r0_fixed_subset_rank_shell_zero_one_law oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X hXM hXfix ⟨m, hm, hhit⟩ ⟨n, hn, hmiss⟩ =>
      let h0 := (hlaw X hXM hXfix m hm).mp hhit
      let ⟨y, hyX, hy_in, hy_out⟩ := (hlaw X hXM hXfix n hn).mpr h0
      hmiss y hyX ⟨hy_in, hy_out⟩⟩

/-- **Theorem 3 (`Wave 119 Gen-229`)**:
Complete Bidirectional 0-1 Ordinal-Interval Law: for ANY `r₀`-fixed set `A ∈ vRank H`
(`app r₀ A = A`) and ALL `n ∈ omega V`, `A` meets `[dSeq n, dSeq (n+1))` if and only if
`A` meets `[dSeq ∅, dSeq 1)`. -/
theorem oneExtendible_intI3_r0_fixed_subset_ordinal_interval_zero_one_law
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ A, A ∈ vRank H → app r₀ A = A →
        ∀ n, n ∈ omega V →
          ((∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔
          (∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅))) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _, hσH, _, _, hd_in_σ, hds, _⟩ :=
    oneExtendible_w119_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun A hAM hAfix => ?_⟩
  refine omega_induction
    (fun n =>
      (∃ α, α ∈ A ∧
        (app (iterOrdSeq (app p t₀) δstar) n = α ∨ app (iterOrdSeq (app p t₀) δstar) n ∈ α) ∧
        α ∈ app (iterOrdSeq (app p t₀) δstar) (succ n)) ↔
      (∃ α, α ∈ A ∧
        (app (iterOrdSeq (app p t₀) δstar) ∅ = α ∨ app (iterOrdSeq (app p t₀) δstar) ∅ ∈ α) ∧
        α ∈ app (iterOrdSeq (app p t₀) δstar) (succ ∅)))
    (by definable) Iff.rfl ?_
  intro k hk ih
  exact (ordinal_interval_iff_step_229 cH er₀ hσH hd_in_σ hds hAM hAfix hk).trans ih

/-- **Theorem 4 (`Wave 119 Gen-229`, `⊢ False`)**:
Refutes ANY `r₀`-fixed set `A ∈ vRank H` meeting ordinal interval `[dSeq m, dSeq (m+1))`
while missing ordinal interval `[dSeq n, dSeq (n+1))` (`m, n ∈ omega V`). -/
theorem no_1extendible_intI3_with_r0_fixed_subset_splitting_ordinal_intervals
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ A, A ∈ vRank H → app r₀ A = A →
        (∃ m, m ∈ omega V ∧ ∃ α, α ∈ A ∧ (app dSeq m = α ∨ app dSeq m ∈ α) ∧ α ∈ app dSeq (succ m)) →
        (∃ n, n ∈ omega V ∧ ∀ β, β ∈ A → ¬((app dSeq n = β ∨ app dSeq n ∈ β) ∧ β ∈ app dSeq (succ n))) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hlaw⟩ :=
    oneExtendible_intI3_r0_fixed_subset_ordinal_interval_zero_one_law oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun A hAM hAfix ⟨m, hm, hhit⟩ ⟨n, hn, hmiss⟩ =>
      let h0 := (hlaw A hAM hAfix m hm).mp hhit
      let ⟨β, hβA, hle, hlt⟩ := (hlaw A hAM hAfix n hn).mpr h0
      hmiss β hβA ⟨hle, hlt⟩⟩

/-- **Theorem 5 (`Wave 119 Gen-229`)**:
For ANY `r₀`-fixed subset `X ∈ vRank H` of `vRank σ_O`, `X` misses the very first rank shell
`vRank (app dSeq (succ ∅)) \ vRank (app dSeq ∅)` if and only if `X ⊆ vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_subset_of_vSigmaO_misses_first_shell_iff_in_vDeltaStar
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
      ∀ X, X ∈ vRank H → app r₀ X = X → (∀ z, z ∈ X → z ∈ vRank σ_O) →
        ((∀ x, x ∈ X → ¬(x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) ↔
        (∀ x, x ∈ X → x ∈ vRank (app dSeq ∅))) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hlimσ, _, hd_in_σ, hds, hσ_cov⟩ :=
    oneExtendible_w119_setup oκ oH ep cp hq cqc hcκ
  have hlaw : ∀ X, X ∈ vRank H → app (app p t₀) X = X →
      ∀ n, n ∈ omega V →
        ((∃ x, x ∈ X ∧
          x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) (succ n)) ∧
          x ∉ vRank (app (iterOrdSeq (app p t₀) δstar) n)) ↔
        (∃ x, x ∈ X ∧
          x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) (succ ∅)) ∧
          x ∉ vRank (app (iterOrdSeq (app p t₀) δstar) ∅))) := by
    intro X hXM hXfix
    refine omega_induction
      (fun n =>
        (∃ x, x ∈ X ∧
          x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) (succ n)) ∧
          x ∉ vRank (app (iterOrdSeq (app p t₀) δstar) n)) ↔
        (∃ x, x ∈ X ∧
          x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) (succ ∅)) ∧
          x ∉ vRank (app (iterOrdSeq (app p t₀) δstar) ∅)))
      (by definable) Iff.rfl ?_
    intro k hk ih
    exact (rank_shell_iff_step_229 cH er₀ oσ hσH hd_in_σ hds hXM hXfix hk).trans ih
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun X hXM hXfix hXsub => ?_⟩
  constructor
  · intro hmiss x hxX
    have hxσ : x ∈ vRank (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))) :=
      hXsub x hxX
    obtain ⟨α, hασ, hxα⟩ := (mem_vRank_iff oσ).mp hxσ
    have hxsα : x ∈ vRank (succ α) := (mem_vRank_succ_iff (oσ.mem hασ)).mpr hxα
    obtain ⟨n, hn, hsαn⟩ := hσ_cov (succ α) (hlimσ.2.2 α hασ)
    have hxn : x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) n) :=
      vRank_mono_mem (oσ.mem (hd_in_σ n hn)) hsαn x hxsα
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
      by_cases hx_k : x ∈ vRank (app (iterOrdSeq (app p t₀) δstar) k)
      · exact ih hx_k
      · exact Or.inr ⟨k, hk, hsk, hx_k⟩
    rcases hsplit n hn hxn with h0 | ⟨k, hk, hx_in, hx_out⟩
    · exact h0
    · exfalso
      obtain ⟨y, hyX, hy_in, hy_out⟩ := (hlaw X hXM hXfix k hk).mp ⟨x, hxX, hx_in, hx_out⟩
      exact hmiss y hyX ⟨hy_in, hy_out⟩
  · intro hin x hxX ⟨_, hx_out⟩
    exact hx_out (hin x hxX)

/-- **Theorem 6 (`Wave 119 Gen-229`, `⊢ False`)**:
Refutes ANY `r₀`-fixed subset `X ∈ vRank H` of `vRank σ_O` that contains ANY element outside
`vRank (app dSeq ∅)` while being disjoint from the first rank shell
`vRank (app dSeq (succ ∅)) \ vRank (app dSeq ∅)`. -/
theorem no_1extendible_intI3_with_r0_fixed_subset_of_vSigmaO_meeting_annulus_missing_first_shell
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
      ∀ X, X ∈ vRank H → app r₀ X = X → (∀ z, z ∈ X → z ∈ vRank σ_O) →
        (∃ x, x ∈ X ∧ x ∉ vRank (app dSeq ∅)) →
        (∀ y, y ∈ X → ¬(y ∈ vRank (app dSeq (succ ∅)) ∧ y ∉ vRank (app dSeq ∅))) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hiff⟩ :=
    oneExtendible_intI3_r0_fixed_subset_of_vSigmaO_misses_first_shell_iff_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X hXM hXfix hXsub ⟨x, hxX, hx_out⟩ hmiss =>
      hx_out ((hiff X hXM hXfix hXsub).mp hmiss x hxX)⟩

end OneExtendibleTRLaverBidirectionalShellZeroOneLawCliff

/-! ## Section 5: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subset_rank_shell_zero_one_law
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
        ∀ X, X ∈ vRank H → app r₀ X = X →
          ∀ n, n ∈ omega V →
            ((∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ n)) ∧ x ∉ vRank (app dSeq n)) ↔
            (∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subset_rank_shell_zero_one_law
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_subset_splitting_rank_shells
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
        ∀ X, X ∈ vRank H → app r₀ X = X →
          (∃ m, m ∈ omega V ∧ ∃ x, x ∈ X ∧ x ∈ vRank (app dSeq (succ m)) ∧ x ∉ vRank (app dSeq m)) →
          (∃ n, n ∈ omega V ∧ ∀ y, y ∈ X → ¬(y ∈ vRank (app dSeq (succ n)) ∧ y ∉ vRank (app dSeq n))) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_subset_splitting_rank_shells
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subset_ordinal_interval_zero_one_law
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
        ∀ A, A ∈ vRank H → app r₀ A = A →
          ∀ n, n ∈ omega V →
            ((∃ α, α ∈ A ∧ (app dSeq n = α ∨ app dSeq n ∈ α) ∧ α ∈ app dSeq (succ n)) ↔
            (∃ α, α ∈ A ∧ (app dSeq ∅ = α ∨ app dSeq ∅ ∈ α) ∧ α ∈ app dSeq (succ ∅))) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subset_ordinal_interval_zero_one_law
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_subset_splitting_ordinal_intervals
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
        ∀ A, A ∈ vRank H → app r₀ A = A →
          (∃ m, m ∈ omega V ∧ ∃ α, α ∈ A ∧ (app dSeq m = α ∨ app dSeq m ∈ α) ∧ α ∈ app dSeq (succ m)) →
          (∃ n, n ∈ omega V ∧ ∀ β, β ∈ A → ¬((app dSeq n = β ∨ app dSeq n ∈ β) ∧ β ∈ app dSeq (succ n))) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_subset_splitting_ordinal_intervals
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subset_of_vSigmaO_misses_first_shell_iff_in_vDeltaStar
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
        ∀ X, X ∈ vRank H → app r₀ X = X → (∀ z, z ∈ X → z ∈ vRank σ_O) →
          ((∀ x, x ∈ X → ¬(x ∈ vRank (app dSeq (succ ∅)) ∧ x ∉ vRank (app dSeq ∅))) ↔
          (∀ x, x ∈ X → x ∈ vRank (app dSeq ∅))) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subset_of_vSigmaO_misses_first_shell_iff_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_subset_of_vSigmaO_meeting_annulus_missing_first_shell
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
        ∀ X, X ∈ vRank H → app r₀ X = X → (∀ z, z ∈ X → z ∈ vRank σ_O) →
          (∃ x, x ∈ X ∧ x ∉ vRank (app dSeq ∅)) →
          (∀ y, y ∈ X → ¬(y ∈ vRank (app dSeq (succ ∅)) ∧ y ∉ vRank (app dSeq ∅))) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_subset_of_vSigmaO_meeting_annulus_missing_first_shell
      oκ oH ep cp hq cqc hcκ

end
end Bk
