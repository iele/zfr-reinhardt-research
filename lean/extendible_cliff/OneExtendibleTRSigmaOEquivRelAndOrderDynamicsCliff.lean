import OneExtendibleTRSigmaOFixedFnAndColoringCliff

/-!
# Pure-`ZF` Single `1-ext(κ, H, p)` Witness `r₀`-Fixed Equivalence-Relation Minimal Representatives, Function Order-Dynamics Trichotomy, & Binary-Relation Minimal-Element Rigidity Cliff
(`Wave 99 Gen-209`, `Track XXXVII`, `LW-635`)

50th `extendible_cliff/` End-to-End First-Order `ZF` Module Milestone
(`OneExtendibleTRSigmaOEquivRelAndOrderDynamicsCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

Building directly on Wave 98 (`OneExtendibleTRSigmaOFixedFnAndColoringCliff`):
From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`,
`ρ n := app (kRank κ κ) (app uSeq n)`, and `σ_O := un (repl (omega V) ρ)`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_equiv_rel_minrep_dichotomy`** &
   **`oneExtendible_intI3_r0_fixed_equiv_rel_interval_class_forces_cofinal_classes`** (Theorem 1):
   For ANY `r₀`-fixed binary relation `E ∈ vRank H` on `σ_O` (`E ⊆ cart σ_O σ_O`, `app r₀ E = E`),
   letting `MinRep(E) := sep σ_O (fun α => ∀ β, β ∈ α → op α β ∉ E)`:
   - `MinRep(E) ∈ vRank H`, `MinRep(E) ⊆ σ_O`, `app r₀ (MinRep(E)) = MinRep(E)`, and
     `un (MinRep(E)) ∈ ρ ∅ ∨ un (MinRep(E)) = σ_O`.
   - If `∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ (∀ β, β ∈ α₀ → op α₀ β ∉ E)`, then BOTH
     `(∃ β₀, β₀ ∈ ρ ∅ ∧ ∀ β, β ∈ β₀ → op β₀ β ∉ E)` AND `un (MinRep(E)) = σ_O`.
2. **`oneExtendible_intI3_r0_fixed_fn_reg_prog_dichotomy`**,
   **`no_1extendible_intI3_with_r0_fixed_fn_regressive_only_in_interval`**, &
   **`no_1extendible_intI3_with_r0_fixed_fn_progressive_only_in_interval`** (Theorem 2, `⊢ False`):
   For ANY `r₀`-fixed `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`), letting
   `Reg(f) := sep σ_O (fun α => app f α ∈ α)` and `Prog(f) := sep σ_O (fun α => α ∈ app f α)`:
   - Both `Reg(f)` and `Prog(f)` lie in `vRank H`, are `⊆ σ_O`, are `r₀`-fixed, and satisfy
     `un (Reg(f)) ∈ ρ ∅ ∨ un (Reg(f)) = σ_O` and `un (Prog(f)) ∈ ρ ∅ ∨ un (Prog(f)) = σ_O`.
   - Corollary 2a (`⊢ False`): NO `r₀`-fixed `f : σ_O → σ_O` can be non-regressive below `ρ ∅`
     (`∀ α, α ∈ ρ ∅ → app f α ∉ α`) while being strictly regressive at some `α₀ ∈ [ρ ∅, σ_O)`.
   - Corollary 2b (`⊢ False`): NO `r₀`-fixed `f : σ_O → σ_O` can be non-progressive below `ρ ∅`
     (`∀ α, α ∈ ρ ∅ → α ∉ app f α`) while being strictly progressive at some `α₀ ∈ [ρ ∅, σ_O)`.
3. **`oneExtendible_intI3_r0_fixed_rel_minimal_dichotomy`** &
   **`no_1extendible_intI3_with_r0_fixed_rel_minimal_only_in_interval`** (Theorem 3, `⊢ False`):
   For ANY `r₀`-fixed binary relation `R ∈ vRank H` on `σ_O` (`R ⊆ cart σ_O σ_O`, `app r₀ R = R`),
   letting `Min(R) := sep σ_O (fun α => ∀ β, β ∈ σ_O → op β α ∉ R)`:
   - `Min(R) ∈ vRank H`, `Min(R) ⊆ σ_O`, `app r₀ (Min(R)) = Min(R)`, and
     `un (Min(R)) ∈ ρ ∅ ∨ un (Min(R)) = σ_O`.
   - NO `r₀`-fixed `R` on `σ_O` can have an `R`-minimal element in `[ρ ∅, σ_O)` without ALSO
     having an `R`-minimal element strictly below `ρ ∅` (`⊢ False` if none below `ρ ∅`).
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRSigmaOEquivRelAndOrderDynamicsCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementary-Embedding Helpers over `vRank H` -/

private theorem isVM_tr209 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_209 {p : V → V → Prop}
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

private theorem up_emb2_209 {p : V → V → V → Prop}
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

private theorem up_emb3_209 {p : V → V → V → V → Prop}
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

private theorem elem_fixes_empty_209 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_209 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_209 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_209 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_209 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_209 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_209 cH er hnM hsnM, ih]

private theorem elem_app_eq_209 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f) (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have dpMem : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => op i.1.1.2 i.1.2 ∈ i.2) :=
    UP.opMem isVM_tr209 UT.last.old.old UT.last.old .last
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_209 (p := fun _ a b c => op a b ∈ c) dpMem cH er hx hy hf).mp hmem
  have dpU : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
    UP.all (UP.imp (UP.opMem isVM_tr209 UT.last.old.old .last UT.last.old.old.old)
      (UP.eq .last UT.last.old))
  have h2 := (up_emb3_209 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
    dpU cH er hf hx hy).mp huniq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_fixes_omega_209 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_209 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_209 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_209 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr209 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_209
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
  have hsub2 : app r (omega V) ⊆ omega V := by
    intro x hx
    have hxM : x ∈ vRank H := hTH _ (er.1.app hwM) x hx
    rcases (hord_rw.mem hx).trichotomy ord_omega with hlt | heq | hgt
    · exact hlt
    · exfalso
      rcases hlim_rw x hx with h0 | ⟨y, _, hxe⟩
      · have hx0 : x = ∅ := ext fun z => ⟨fun hz => (h0 z (hTH _ hxM z hz) hz).elim,
          fun hz => (not_mem_empty z hz).elim⟩
        have he : (∅ : V) ∈ omega V := empty_mem_omega
        rw [← hx0, heq] at he; exact mem_not_self _ he
      · have hy_ω : y ∈ omega V := by rw [← heq, hxe]; exact self_mem_succ y
        have hsy_ω : succ y ∈ omega V := succ_mem_omega hy_ω
        rw [← hxe, heq] at hsy_ω; exact mem_not_self _ hsy_ω
    · exfalso
      have hω_rw : omega V ∈ app r (omega V) := hord_rw.mem_trans hx hgt
      rcases hlim_rw (omega V) hω_rw with h0 | ⟨y, _, hωe⟩
      · have hω0 : omega V = ∅ := ext fun z => ⟨fun hz => (h0 z (hTH _ hwM z hz) hz).elim,
          fun hz => (not_mem_empty z hz).elim⟩
        have he : (∅ : V) ∈ omega V := empty_mem_omega
        rw [hω0] at he; exact not_mem_empty ∅ he
      · have hy_ω : y ∈ omega V := by rw [hωe]; exact self_mem_succ y
        have hsy_ω : succ y ∈ omega V := succ_mem_omega hy_ω
        rw [← hωe] at hsy_ω; exact mem_not_self _ hsy_ω
  exact ext fun x => ⟨fun hx => hsub2 x hx, fun hx => hsub1 x hx⟩

/-- Cartesian product `A × B` defined in pure `ZF` via Kuratowski ordered pairs. -/
def cart (A B : V) : V :=
  sep (pow (pow (un (up A B)))) (fun z => ∃ a, a ∈ A ∧ ∃ b, b ∈ B ∧ z = op a b)

/-! ## Section 2: `r₀`-Fixedness Helpers for `MinRep(E)`, `Reg(f)`, `Prog(f)`, and `Min(R)` -/

private theorem r0_fixes_minrep_of_fixed_rel {H r σ E : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσVH : σ ∈ vRank H) (hσ_fix : app r σ = σ)
    (hEM : E ∈ vRank H) (hEfix : app r E = E) :
    let MR := sep σ (fun α => ∀ β, β ∈ α → op α β ∉ E)
    MR ∈ vRank H ∧ MR ⊆ σ ∧ app r MR = MR := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  let MR := sep σ (fun α => ∀ β, β ∈ α → op α β ∉ E)
  have hMRsub : MR ⊆ σ := fun α hα => ((mem_sep (by definable)).mp hα).1
  have hMRM : MR ∈ vRank H := hcl.2.2.2.2 hσVH hMRsub
  have hrMR_sub : app r MR ⊆ σ := by
    have hpres := (up_emb2_209 (UP.isSubM UT.last.old .last) cH er hMRM hσVH).mp
      ((isSubM_iff hTH hMRM).mpr hMRsub)
    rw [hσ_fix] at hpres
    exact (isSubM_iff hTH (er.1.app hMRM)).mp hpres
  have hsrc : ∀ α, α ∈ vRank H →
      (α ∈ MR ↔ α ∈ σ ∧ ∀ β, β ∈ vRank H → β ∈ α → op α β ∉ E) := fun α _ =>
    ⟨fun hα => by
        obtain ⟨hασ, hmin⟩ := (mem_sep (by definable)).mp hα
        exact ⟨hασ, fun β _ hβα => hmin β hβα⟩,
     fun ⟨hασ, hmin⟩ => (mem_sep (by definable)).mpr
        ⟨hασ, fun β hβα => hmin β (hTH _ (hTH _ hσVH _ hασ) _ hβα) hβα⟩⟩
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ α, α ∈ M →
        (α ∈ i.1.1.2 ↔ α ∈ i.1.2 ∧ ∀ β, β ∈ M → β ∈ α → op α β ∉ i.2)) :=
    UP.all
      (UP.iff (UP.mem .last UT.last.old.old.old)
        (UP.and (UP.mem .last UT.last.old.old)
          (UP.all (UP.imp (UP.mem .last UT.last.old)
            (UP.neg (UP.opMem isVM_tr209 UT.last.old .last UT.last.old.old))))))
  have hdst := (up_emb3_209
    (p := fun M MR' σ' E' => ∀ α, α ∈ M →
      (α ∈ MR' ↔ α ∈ σ' ∧ ∀ β, β ∈ M → β ∈ α → op α β ∉ E'))
    dp cH er hMRM hσVH hEM).mp hsrc
  rw [hσ_fix, hEfix] at hdst
  have hrMR_eq : app r MR = MR := ext fun α =>
    ⟨fun hα => (hsrc α (hTH _ hσVH _ (hrMR_sub α hα))).mpr
      ((hdst α (hTH _ hσVH _ (hrMR_sub α hα))).mp hα),
     fun hα => (hdst α (hTH _ hσVH _ (hMRsub α hα))).mpr
      ((hsrc α (hTH _ hσVH _ (hMRsub α hα))).mp hα)⟩
  exact ⟨hMRM, hMRsub, hrMR_eq⟩

private theorem r0_fixes_reg_of_fixed_fn {H r σ f : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσVH : σ ∈ vRank H) (hσ_fix : app r σ = σ)
    (hfM : f ∈ vRank H) (hf : IsFun f σ σ) (hffix : app r f = f) :
    let Rg := sep σ (fun α => app f α ∈ α)
    Rg ∈ vRank H ∧ Rg ⊆ σ ∧ app r Rg = Rg := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  let Rg := sep σ (fun α => app f α ∈ α)
  have hRgsub : Rg ⊆ σ := fun α hα => ((mem_sep (by definable)).mp hα).1
  have hRgM : Rg ∈ vRank H := hcl.2.2.2.2 hσVH hRgsub
  have hrRg_sub : app r Rg ⊆ σ := by
    have hpres := (up_emb2_209 (UP.isSubM UT.last.old .last) cH er hRgM hσVH).mp
      ((isSubM_iff hTH hRgM).mpr hRgsub)
    rw [hσ_fix] at hpres
    exact (isSubM_iff hTH (er.1.app hRgM)).mp hpres
  have hsrc : ∀ α, α ∈ vRank H →
      (α ∈ Rg ↔ α ∈ σ ∧ ∃ β, β ∈ vRank H ∧ op α β ∈ f ∧ β ∈ α) := fun α _ =>
    ⟨fun hα => by
        obtain ⟨hασ, hreg⟩ := (mem_sep (by definable)).mp hα
        exact ⟨hασ, app f α, hTH _ hσVH _ (hf.2 α hασ), hf.op_mem.mpr ⟨hασ, rfl⟩, hreg⟩,
     fun ⟨hασ, β, _, hop, hβα⟩ => (mem_sep (by definable)).mpr
        ⟨hασ, (hf.op_mem.mp hop).2 ▸ hβα⟩⟩
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ α, α ∈ M →
        (α ∈ i.1.1.2 ↔ α ∈ i.1.2 ∧ ∃ β, β ∈ M ∧ op α β ∈ i.2 ∧ β ∈ α)) :=
    UP.all
      (UP.iff (UP.mem .last UT.last.old.old.old)
        (UP.and (UP.mem .last UT.last.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr209 UT.last.old .last UT.last.old.old)
            (UP.mem .last UT.last.old)))))
  have hdst := (up_emb3_209
    (p := fun M Rg' σ' f' => ∀ α, α ∈ M →
      (α ∈ Rg' ↔ α ∈ σ' ∧ ∃ β, β ∈ M ∧ op α β ∈ f' ∧ β ∈ α))
    dp cH er hRgM hσVH hfM).mp hsrc
  rw [hσ_fix, hffix] at hdst
  have hrRg_eq : app r Rg = Rg := ext fun α =>
    ⟨fun hα => (hsrc α (hTH _ hσVH _ (hrRg_sub α hα))).mpr
      ((hdst α (hTH _ hσVH _ (hrRg_sub α hα))).mp hα),
     fun hα => (hdst α (hTH _ hσVH _ (hRgsub α hα))).mpr
      ((hsrc α (hTH _ hσVH _ (hRgsub α hα))).mp hα)⟩
  exact ⟨hRgM, hRgsub, hrRg_eq⟩

private theorem r0_fixes_prog_of_fixed_fn {H r σ f : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσVH : σ ∈ vRank H) (hσ_fix : app r σ = σ)
    (hfM : f ∈ vRank H) (hf : IsFun f σ σ) (hffix : app r f = f) :
    let Pg := sep σ (fun α => α ∈ app f α)
    Pg ∈ vRank H ∧ Pg ⊆ σ ∧ app r Pg = Pg := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  let Pg := sep σ (fun α => α ∈ app f α)
  have hPgsub : Pg ⊆ σ := fun α hα => ((mem_sep (by definable)).mp hα).1
  have hPgM : Pg ∈ vRank H := hcl.2.2.2.2 hσVH hPgsub
  have hrPg_sub : app r Pg ⊆ σ := by
    have hpres := (up_emb2_209 (UP.isSubM UT.last.old .last) cH er hPgM hσVH).mp
      ((isSubM_iff hTH hPgM).mpr hPgsub)
    rw [hσ_fix] at hpres
    exact (isSubM_iff hTH (er.1.app hPgM)).mp hpres
  have hsrc : ∀ α, α ∈ vRank H →
      (α ∈ Pg ↔ α ∈ σ ∧ ∃ β, β ∈ vRank H ∧ op α β ∈ f ∧ α ∈ β) := fun α _ =>
    ⟨fun hα => by
        obtain ⟨hασ, hprog⟩ := (mem_sep (by definable)).mp hα
        exact ⟨hασ, app f α, hTH _ hσVH _ (hf.2 α hασ), hf.op_mem.mpr ⟨hασ, rfl⟩, hprog⟩,
     fun ⟨hασ, β, _, hop, hαβ⟩ => (mem_sep (by definable)).mpr
        ⟨hασ, (hf.op_mem.mp hop).2 ▸ hαβ⟩⟩
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ α, α ∈ M →
        (α ∈ i.1.1.2 ↔ α ∈ i.1.2 ∧ ∃ β, β ∈ M ∧ op α β ∈ i.2 ∧ α ∈ β)) :=
    UP.all
      (UP.iff (UP.mem .last UT.last.old.old.old)
        (UP.and (UP.mem .last UT.last.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr209 UT.last.old .last UT.last.old.old)
            (UP.mem UT.last.old .last)))))
  have hdst := (up_emb3_209
    (p := fun M Pg' σ' f' => ∀ α, α ∈ M →
      (α ∈ Pg' ↔ α ∈ σ' ∧ ∃ β, β ∈ M ∧ op α β ∈ f' ∧ α ∈ β))
    dp cH er hPgM hσVH hfM).mp hsrc
  rw [hσ_fix, hffix] at hdst
  have hrPg_eq : app r Pg = Pg := ext fun α =>
    ⟨fun hα => (hsrc α (hTH _ hσVH _ (hrPg_sub α hα))).mpr
      ((hdst α (hTH _ hσVH _ (hrPg_sub α hα))).mp hα),
     fun hα => (hdst α (hTH _ hσVH _ (hPgsub α hα))).mpr
      ((hsrc α (hTH _ hσVH _ (hPgsub α hα))).mp hα)⟩
  exact ⟨hPgM, hPgsub, hrPg_eq⟩

private theorem r0_fixes_min_of_fixed_rel {H r σ R : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσVH : σ ∈ vRank H) (hσ_fix : app r σ = σ)
    (hRM : R ∈ vRank H) (hRfix : app r R = R) :
    let Mn := sep σ (fun α => ∀ β, β ∈ σ → op β α ∉ R)
    Mn ∈ vRank H ∧ Mn ⊆ σ ∧ app r Mn = Mn := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  let Mn := sep σ (fun α => ∀ β, β ∈ σ → op β α ∉ R)
  have hMnsub : Mn ⊆ σ := fun α hα => ((mem_sep (by definable)).mp hα).1
  have hMnM : Mn ∈ vRank H := hcl.2.2.2.2 hσVH hMnsub
  have hrMn_sub : app r Mn ⊆ σ := by
    have hpres := (up_emb2_209 (UP.isSubM UT.last.old .last) cH er hMnM hσVH).mp
      ((isSubM_iff hTH hMnM).mpr hMnsub)
    rw [hσ_fix] at hpres
    exact (isSubM_iff hTH (er.1.app hMnM)).mp hpres
  have hsrc : ∀ α, α ∈ vRank H →
      (α ∈ Mn ↔ α ∈ σ ∧ ∀ β, β ∈ vRank H → β ∈ σ → op β α ∉ R) := fun α _ =>
    ⟨fun hα => by
        obtain ⟨hασ, hmin⟩ := (mem_sep (by definable)).mp hα
        exact ⟨hασ, fun β _ hβσ => hmin β hβσ⟩,
     fun ⟨hασ, hmin⟩ => (mem_sep (by definable)).mpr
        ⟨hασ, fun β hβσ => hmin β (hTH _ hσVH _ hβσ) hβσ⟩⟩
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ α, α ∈ M →
        (α ∈ i.1.1.2 ↔ α ∈ i.1.2 ∧ ∀ β, β ∈ M → β ∈ i.1.2 → op β α ∉ i.2)) :=
    UP.all
      (UP.iff (UP.mem .last UT.last.old.old.old)
        (UP.and (UP.mem .last UT.last.old.old)
          (UP.all (UP.imp (UP.mem .last UT.last.old.old.old)
            (UP.neg (UP.opMem isVM_tr209 .last UT.last.old UT.last.old.old))))))
  have hdst := (up_emb3_209
    (p := fun M Mn' σ' R' => ∀ α, α ∈ M →
      (α ∈ Mn' ↔ α ∈ σ' ∧ ∀ β, β ∈ M → β ∈ σ' → op β α ∉ R'))
    dp cH er hMnM hσVH hRM).mp hsrc
  rw [hσ_fix, hRfix] at hdst
  have hrMn_eq : app r Mn = Mn := ext fun α =>
    ⟨fun hα => (hsrc α (hTH _ hσVH _ (hrMn_sub α hα))).mpr
      ((hdst α (hTH _ hσVH _ (hrMn_sub α hα))).mp hα),
     fun hα => (hdst α (hTH _ hσVH _ (hMnsub α hα))).mpr
      ((hsrc α (hTH _ hσVH _ (hMnsub α hα))).mp hα)⟩
  exact ⟨hMnM, hMnsub, hrMn_eq⟩

/-! ## Section 3: Shared Single-Witness Setup & Subset Dichotomy Helpers -/

private theorem setup_w99 {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      ClosedRank H ∧
      Elementary (vRank H) r₀ ∧
      Ord σ_O ∧
      σ_O ∈ vRank H ∧
      Ord (ρ ∅) ∧
      ρ ∅ ∈ σ_O ∧
      app r₀ σ_O = σ_O ∧
      (∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have ⟨hrk_fix, _⟩ := oneExtendible_r0_fixes_ketonenSup oκ oH ep cp er₀ hfixκ
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hTH : TransSet (vRank H) := trans_vRank oH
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
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn =>
    hmemKS _ (hmem_all n hn).1
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_209 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hσ_ord : Ord σ_O := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
      exact (hσ_iff y).mpr ⟨n, hn, (hρ_ord n hn).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
      exact (hρ_ord n hn).2 x hxn a ha b hb
  have hσ_sub_KS : σ_O ⊆ ketonenSup κ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
    exact oKS.1 _ (hρ_KS n hn) x hxn
  have hσH : σ_O ∈ H := by
    rcases hσ_ord.trichotomy oKS with hlt | heq | hgt
    · exact oH.1 _ hKSH _ hlt
    · exact heq ▸ hKSH
    · exact (mem_not_self _ (hσ_sub_KS _ hgt)).elim
  have hσVH : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hρ_mem_σ : ∀ n, n ∈ omega V → ρ n ∈ σ_O := fun n hn =>
    (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_209 cH er₀
  have hg_fun : IsFun (graph (omega V) ρ) (omega V) σ_O := isFun_graph dρ hρ_mem_σ
  have hgM : graph (omega V) ρ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσVH) _ (mem_funcs.mpr hg_fun)
  have hσ_fix : app r₀ σ_O = σ_O := by
    have hfwd_src : ∀ α, α ∈ σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) ρ ∧ α ∈ y := by
      intro α hα
      obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      exact ⟨n, hTH _ hwM _ hn, hn, ρ n, hTH _ hσVH _ (hρ_mem_σ n hn),
        hg_fun.op_mem.mpr ⟨hn, (app_graph dρ hn).symm⟩, hαn⟩
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ α, α ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ α ∈ y) :=
      UP.ball isVM_tr209 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr209 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_209
      (p := fun M w' g' σ' => ∀ α, α ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ α ∈ y)
      dpFwd cH er₀ hwM hgM hσVH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun α => ⟨fun hα => ?_, fun hα => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hαy⟩ := hfwd α hα
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) ρ) → z = app r₀ (ρ n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr209 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_209
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_209 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_209 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  have hno_fix : ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False := fun α hge hα hfix => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have hαM : α ∈ vRank H := hTH _ hKSM _ (oKS.1 _ (hρ_KS n hn) _ hαn)
    have hstep_sub : ∀ k, k ∈ omega V → ρ k ⊆ α → ρ (succ k) ⊆ α := fun k hk hsub => by
      have hρkM : ρ k ∈ vRank H := hTH _ hKSM _ (hρ_KS k hk)
      have hpres := (up_emb2_209 (UP.isSubM UT.last.old .last) cH er₀ hρkM hαM).mp
        ((isSubM_iff hTH hρkM).mpr hsub)
      have hsub_r : app r₀ (ρ k) ⊆ app r₀ α := (isSubM_iff hTH (er₀.1.app hρkM)).mp hpres
      rwa [hρ_shift k hk, hfix] at hsub_r
    have hall : ∀ k, k ∈ omega V → ρ k ⊆ α :=
      omega_induction (fun k => ρ k ⊆ α) (by definable) hge hstep_sub
    exact mem_not_self α (hall n hn α hαn)
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, hσ_ord, hσVH,
    hρ_ord ∅ empty_mem_omega, hρ_mem_σ ∅ empty_mem_omega, hσ_fix, hno_fix⟩

private theorem r0_subset_sup_dichotomy_209 {H r σ ρ0 A : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσVH : σ ∈ vRank H) (oρ0 : Ord ρ0)
    (hσ_fix : app r σ = σ)
    (hno_fix : ∀ α, ρ0 ⊆ α → α ∈ σ → app r α = α → False)
    (hAM : A ∈ vRank H) (hAsub : A ⊆ σ) (hAfix : app r A = A) :
    un A ∈ ρ0 ∨ un A = σ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hu_ord : Ord (un A) := ord_un_of_ord_members fun y hy => oσ.mem (hAsub y hy)
  have hu_sub : un A ⊆ σ := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
    exact oσ.1 y (hAsub y hy) x hxy
  have huM : un A ∈ vRank H := by
    rcases hu_ord.trichotomy oσ with hlt | heq | hgt
    · exact hTH _ hσVH _ hlt
    · exact heq ▸ hσVH
    · exact (mem_not_self σ (hu_sub σ hgt)).elim
  have hru_sub : app r (un A) ⊆ σ := by
    have hpres := (up_emb2_209 (UP.isSubM UT.last.old .last) cH er huM hσVH).mp
      ((isSubM_iff hTH huM).mpr hu_sub)
    rw [hσ_fix] at hpres
    exact (isSubM_iff hTH (er.1.app huM)).mp hpres
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ x, x ∈ M → (x ∈ i.2 ↔ ∃ y, y ∈ M ∧ y ∈ i.1.2 ∧ x ∈ y)) :=
    UP.all
      (UP.iff (UP.mem .last UT.last.old)
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old) (UP.mem UT.last.old .last))))
  have hsrc : ∀ x, x ∈ vRank H → (x ∈ un A ↔ ∃ y, y ∈ vRank H ∧ y ∈ A ∧ x ∈ y) := fun x _ =>
    ⟨fun hx => by
        obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
        exact ⟨y, hTH _ hAM _ hy, hy, hxy⟩,
      fun ⟨y, _, hy, hxy⟩ => mem_un.mpr ⟨y, hy, hxy⟩⟩
  have hdst := (up_emb2_209
    (p := fun M A' u' => ∀ x, x ∈ M → (x ∈ u' ↔ ∃ y, y ∈ M ∧ y ∈ A' ∧ x ∈ y))
    dp cH er hAM huM).mp hsrc
  rw [hAfix] at hdst
  have hru_eq : app r (un A) = un A := ext fun x =>
    ⟨fun hx => (hsrc x (hTH _ hσVH _ (hru_sub x hx))).mpr
      ((hdst x (hTH _ hσVH _ (hru_sub x hx))).mp hx),
     fun hx => (hdst x (hTH _ hσVH _ (hu_sub x hx))).mpr
      ((hsrc x (hTH _ hσVH _ (hu_sub x hx))).mp hx)⟩
  rcases hu_ord.trichotomy oσ with hlt | heq | hgt
  · rcases oρ0.trichotomy hu_ord with hρlt | hρeq | hρgt
    · exact (hno_fix (un A) (hu_ord.1 _ hρlt) hlt hru_eq).elim
    · exact (hno_fix (un A) (fun _ hx => hρeq ▸ hx) hlt hru_eq).elim
    · left; exact hρgt
  · right; exact heq
  · exact (mem_not_self _ (hu_sub _ hgt)).elim

private theorem r0_subset_hitting_interval_209 {H r σ ρ0 A α₀ : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσVH : σ ∈ vRank H) (oρ0 : Ord ρ0)
    (hσ_fix : app r σ = σ)
    (hno_fix : ∀ α, ρ0 ⊆ α → α ∈ σ → app r α = α → False)
    (hAM : A ∈ vRank H) (hAsub : A ⊆ σ) (hAfix : app r A = A)
    (hα₀A : α₀ ∈ A) (hρ0_le_α₀ : ρ0 ⊆ α₀) :
    (∃ β₀, β₀ ∈ ρ0 ∧ β₀ ∈ A) ∧ un A = σ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hu_eq : un A = σ := by
    rcases r0_subset_sup_dichotomy_209 cH er oσ hσVH oρ0 hσ_fix hno_fix hAM hAsub hAfix with hlt | heq
    · have hρ0_le_u : ρ0 ⊆ un A := fun x hx => mem_un.mpr ⟨α₀, hα₀A, hρ0_le_α₀ x hx⟩
      exact (mem_not_self _ (hρ0_le_u _ hlt)).elim
    · exact heq
  have hAne : A ≠ ∅ := neEmpty_of_mem hα₀A
  obtain ⟨β₀, hβ₀A, hminA⟩ := foundation hAne
  have hβ₀σ : β₀ ∈ σ := hAsub β₀ hβ₀A
  have hβ₀M : β₀ ∈ vRank H := hTH _ hσVH _ hβ₀σ
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => i.2 ∈ i.1.2 ∧ i.2 ∈ i.1.1.2 ∧ ∀ β, β ∈ M → β ∈ i.2 → β ∉ i.1.1.2) :=
    UP.and (UP.mem .last UT.last.old)
      (UP.and (UP.mem .last UT.last.old.old)
        (UP.all (UP.imp (UP.mem .last UT.last.old)
          (UP.neg (UP.mem .last UT.last.old.old.old)))))
  have hres := (up_emb3_209
    (p := fun M A' σ' β' => β' ∈ σ' ∧ β' ∈ A' ∧ ∀ β, β ∈ M → β ∈ β' → β ∉ A')
    dp cH er hAM hσVH hβ₀M).mp ⟨hβ₀σ, hβ₀A, fun β _ hβ => hminA β hβ⟩
  rw [hAfix, hσ_fix] at hres
  obtain ⟨hrβσ, hrβA, hrmin⟩ := hres
  have hfixβ : app r β₀ = β₀ := by
    rcases (oσ.mem hβ₀σ).trichotomy (oσ.mem hrβσ) with h | h | h
    · exact (hrmin β₀ hβ₀M h hβ₀A).elim
    · exact h.symm
    · exact (hminA _ h hrβA).elim
  have hβ₀_in_ρ0 : β₀ ∈ ρ0 := by
    rcases oρ0.trichotomy (oσ.mem hβ₀σ) with hlt | heq | hgt
    · exact (hno_fix β₀ ((oσ.mem hβ₀σ).1 _ hlt) hβ₀σ hfixβ).elim
    · exact (hno_fix β₀ (fun _ hx => heq ▸ hx) hβ₀σ hfixβ).elim
    · exact hgt
  exact ⟨⟨β₀, hβ₀_in_ρ0, hβ₀A⟩, hu_eq⟩

/-! ## Section 4: Theorem 1 — `r₀`-Fixed Equivalence-Relation Minimal Representatives Dichotomy -/

/-- **Theorem 1a (`oneExtendible_intI3_r0_fixed_equiv_rel_minrep_dichotomy`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for ANY `r₀`-fixed binary relation `E ∈ vRank H` on `σ_O` (`E ⊆ cart σ_O σ_O`, `app r₀ E = E`),
    letting `MinRep(E) := sep σ_O (fun α => ∀ β, β ∈ α → op α β ∉ E)`:
    `MinRep(E) ∈ vRank H ∧ MinRep(E) ⊆ σ_O ∧ app r₀ (MinRep(E)) = MinRep(E) ∧
    (un (MinRep(E)) ∈ ρ ∅ ∨ un (MinRep(E)) = σ_O)`. -/
theorem oneExtendible_intI3_r0_fixed_equiv_rel_minrep_dichotomy
    {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      ∀ E, E ∈ vRank H → E ⊆ cart σ_O σ_O → app r₀ E = E →
        let MR := sep σ_O (fun α => ∀ β, β ∈ α → op α β ∉ E)
        MR ∈ vRank H ∧ MR ⊆ σ_O ∧ app r₀ MR = MR ∧ (un MR ∈ ρ ∅ ∨ un MR = σ_O) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, _, hσ_fix, hno_fix⟩ :=
    setup_w99 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro E hEM _ hEfix
  obtain ⟨hMRM, hMRsub, hrMR_eq⟩ := r0_fixes_minrep_of_fixed_rel cH er₀ hσVH hσ_fix hEM hEfix
  exact ⟨hMRM, hMRsub, hrMR_eq,
    r0_subset_sup_dichotomy_209 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hMRM hMRsub hrMR_eq⟩

/-- **Theorem 1b (`oneExtendible_intI3_r0_fixed_equiv_rel_interval_class_forces_cofinal_classes`)**:
    In pure `ZF`, if an `r₀`-fixed binary relation `E ∈ vRank H` on `σ_O` has a minimal representative
    `α₀ ∈ [ρ ∅, σ_O)` (e.g., an equivalence class contained in `[ρ ∅, σ_O)` with least element `α₀`),
    then BOTH `(∃ β₀, β₀ ∈ ρ ∅ ∧ ∀ β, β ∈ β₀ → op β₀ β ∉ E)` AND `un (MinRep(E)) = σ_O`
    (cofinally many distinct classes). -/
theorem oneExtendible_intI3_r0_fixed_equiv_rel_interval_class_forces_cofinal_classes
    {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      ∀ E, E ∈ vRank H → E ⊆ cart σ_O σ_O → app r₀ E = E →
        (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ ∀ β, β ∈ α₀ → op α₀ β ∉ E) →
        (∃ β₀, β₀ ∈ ρ ∅ ∧ ∀ β, β ∈ β₀ → op β₀ β ∉ E) ∧
        un (sep σ_O (fun α => ∀ β, β ∈ α → op α β ∉ E)) = σ_O := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, _, hσ_fix, hno_fix⟩ :=
    setup_w99 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro E hEM _ hEfix ⟨α₀, hα₀σ, hρ0_le_α₀, hminα₀⟩
  obtain ⟨hMRM, hMRsub, hrMR_eq⟩ := r0_fixes_minrep_of_fixed_rel cH er₀ hσVH hσ_fix hEM hEfix
  have hα₀MR : α₀ ∈ sep _ (fun α => ∀ β, β ∈ α → op α β ∉ E) :=
    (mem_sep (by definable)).mpr ⟨hα₀σ, hminα₀⟩
  obtain ⟨⟨β₀, hβ₀ρ, hβ₀MR⟩, hu_eq⟩ :=
    r0_subset_hitting_interval_209 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hMRM hMRsub hrMR_eq hα₀MR hρ0_le_α₀
  exact ⟨⟨β₀, hβ₀ρ, ((mem_sep (by definable)).mp hβ₀MR).2⟩, hu_eq⟩

/-! ## Section 5: Theorem 2 — Function Order-Dynamics Trichotomy (`Reg(f)` & `Prog(f)`) -/

/-- **Theorem 2 (`oneExtendible_intI3_r0_fixed_fn_reg_prog_dichotomy`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`), letting
    `Reg(f) := sep σ_O (fun α => app f α ∈ α)` and `Prog(f) := sep σ_O (fun α => α ∈ app f α)`:
    both lie in `vRank H`, are `⊆ σ_O`, are `r₀`-fixed, and satisfy
    `(un (Reg(f)) ∈ ρ ∅ ∨ un (Reg(f)) = σ_O) ∧ (un (Prog(f)) ∈ ρ ∅ ∨ un (Prog(f)) = σ_O)`. -/
theorem oneExtendible_intI3_r0_fixed_fn_reg_prog_dichotomy
    {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
        let Rg := sep σ_O (fun α => app f α ∈ α)
        let Pg := sep σ_O (fun α => α ∈ app f α)
        (Rg ∈ vRank H ∧ Rg ⊆ σ_O ∧ app r₀ Rg = Rg ∧ (un Rg ∈ ρ ∅ ∨ un Rg = σ_O)) ∧
        (Pg ∈ vRank H ∧ Pg ⊆ σ_O ∧ app r₀ Pg = Pg ∧ (un Pg ∈ ρ ∅ ∨ un Pg = σ_O)) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, _, hσ_fix, hno_fix⟩ :=
    setup_w99 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro f hfM hf hffix
  obtain ⟨hRgM, hRgsub, hrRg_eq⟩ := r0_fixes_reg_of_fixed_fn cH er₀ hσVH hσ_fix hfM hf hffix
  obtain ⟨hPgM, hPgsub, hrPg_eq⟩ := r0_fixes_prog_of_fixed_fn cH er₀ hσVH hσ_fix hfM hf hffix
  exact ⟨⟨hRgM, hRgsub, hrRg_eq,
      r0_subset_sup_dichotomy_209 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hRgM hRgsub hrRg_eq⟩,
    ⟨hPgM, hPgsub, hrPg_eq,
      r0_subset_sup_dichotomy_209 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hPgM hPgsub hrPg_eq⟩⟩

/-- **Corollary 2a (`no_1extendible_intI3_with_r0_fixed_fn_regressive_only_in_interval`)**:
    In pure `ZF`, NO `r₀`-fixed `f : σ_O → σ_O` in `vRank H` can be non-regressive below `ρ ∅`
    while being strictly regressive at some `α₀ ∈ [ρ ∅, σ_O)` (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_fn_regressive_only_in_interval
    {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
        (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app f α₀ ∈ α₀) →
        (∀ α, α ∈ ρ ∅ → app f α ∉ α) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, _, hσ_fix, hno_fix⟩ :=
    setup_w99 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro f hfM hf hffix ⟨α₀, hα₀σ, hρ0_le_α₀, hregα₀⟩ hno
  obtain ⟨hRgM, hRgsub, hrRg_eq⟩ := r0_fixes_reg_of_fixed_fn cH er₀ hσVH hσ_fix hfM hf hffix
  have hα₀Rg : α₀ ∈ sep _ (fun α => app f α ∈ α) := (mem_sep (by definable)).mpr ⟨hα₀σ, hregα₀⟩
  obtain ⟨⟨β₀, hβ₀ρ, hβ₀Rg⟩, _⟩ :=
    r0_subset_hitting_interval_209 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hRgM hRgsub hrRg_eq hα₀Rg hρ0_le_α₀
  exact hno β₀ hβ₀ρ ((mem_sep (by definable)).mp hβ₀Rg).2

/-- **Corollary 2b (`no_1extendible_intI3_with_r0_fixed_fn_progressive_only_in_interval`)**:
    In pure `ZF`, NO `r₀`-fixed `f : σ_O → σ_O` in `vRank H` can be non-progressive below `ρ ∅`
    while being strictly progressive at some `α₀ ∈ [ρ ∅, σ_O)` (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_fn_progressive_only_in_interval
    {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
        (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ α₀ ∈ app f α₀) →
        (∀ α, α ∈ ρ ∅ → α ∉ app f α) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, _, hσ_fix, hno_fix⟩ :=
    setup_w99 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro f hfM hf hffix ⟨α₀, hα₀σ, hρ0_le_α₀, hprogα₀⟩ hno
  obtain ⟨hPgM, hPgsub, hrPg_eq⟩ := r0_fixes_prog_of_fixed_fn cH er₀ hσVH hσ_fix hfM hf hffix
  have hα₀Pg : α₀ ∈ sep _ (fun α => α ∈ app f α) := (mem_sep (by definable)).mpr ⟨hα₀σ, hprogα₀⟩
  obtain ⟨⟨β₀, hβ₀ρ, hβ₀Pg⟩, _⟩ :=
    r0_subset_hitting_interval_209 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hPgM hPgsub hrPg_eq hα₀Pg hρ0_le_α₀
  exact hno β₀ hβ₀ρ ((mem_sep (by definable)).mp hβ₀Pg).2

/-! ## Section 6: Theorem 3 — Binary-Relation Minimal-Element Rigidity Cliff -/

/-- **Theorem 3a (`oneExtendible_intI3_r0_fixed_rel_minimal_dichotomy`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for ANY `r₀`-fixed binary relation `R ∈ vRank H` on `σ_O` (`R ⊆ cart σ_O σ_O`, `app r₀ R = R`),
    letting `Min(R) := sep σ_O (fun α => ∀ β, β ∈ σ_O → op β α ∉ R)`:
    `Min(R) ∈ vRank H ∧ Min(R) ⊆ σ_O ∧ app r₀ (Min(R)) = Min(R) ∧
    (un (Min(R)) ∈ ρ ∅ ∨ un (Min(R)) = σ_O)`. -/
theorem oneExtendible_intI3_r0_fixed_rel_minimal_dichotomy
    {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      ∀ R, R ∈ vRank H → R ⊆ cart σ_O σ_O → app r₀ R = R →
        let Mn := sep σ_O (fun α => ∀ β, β ∈ σ_O → op β α ∉ R)
        Mn ∈ vRank H ∧ Mn ⊆ σ_O ∧ app r₀ Mn = Mn ∧ (un Mn ∈ ρ ∅ ∨ un Mn = σ_O) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, _, hσ_fix, hno_fix⟩ :=
    setup_w99 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro R hRM _ hRfix
  obtain ⟨hMnM, hMnsub, hrMn_eq⟩ := r0_fixes_min_of_fixed_rel cH er₀ hσVH hσ_fix hRM hRfix
  exact ⟨hMnM, hMnsub, hrMn_eq,
    r0_subset_sup_dichotomy_209 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hMnM hMnsub hrMn_eq⟩

/-- **Corollary 3b (`no_1extendible_intI3_with_r0_fixed_rel_minimal_only_in_interval`)**:
    In pure `ZF`, NO `r₀`-fixed binary relation `R ∈ vRank H` on `σ_O` can have an `R`-minimal
    element in `[ρ ∅, σ_O)` without also having an `R`-minimal element strictly below `ρ ∅`
    (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_rel_minimal_only_in_interval
    {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      ∀ R, R ∈ vRank H → R ⊆ cart σ_O σ_O → app r₀ R = R →
        (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ ∀ β, β ∈ σ_O → op β α₀ ∉ R) →
        (∀ β₀, β₀ ∈ ρ ∅ → ¬ (∀ β, β ∈ σ_O → op β β₀ ∉ R)) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, _, hσ_fix, hno_fix⟩ :=
    setup_w99 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro R hRM _ hRfix ⟨α₀, hα₀σ, hρ0_le_α₀, hminα₀⟩ hno
  obtain ⟨hMnM, hMnsub, hrMn_eq⟩ := r0_fixes_min_of_fixed_rel cH er₀ hσVH hσ_fix hRM hRfix
  have hα₀Mn : α₀ ∈ sep _ (fun α => ∀ β, β ∈ _ → op β α ∉ R) :=
    (mem_sep (by definable)).mpr ⟨hα₀σ, hminα₀⟩
  obtain ⟨⟨β₀, hβ₀ρ, hβ₀Mn⟩, _⟩ :=
    r0_subset_hitting_interval_209 cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hMnM hMnsub hrMn_eq hα₀Mn hρ0_le_α₀
  exact hno β₀ hβ₀ρ ((mem_sep (by definable)).mp hβ₀Mn).2

end OneExtendibleTRSigmaOEquivRelAndOrderDynamicsCliff

/-! ## Section 7: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_equiv_rel_minrep_dichotomy
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        ∀ E, E ∈ vRank H → E ⊆ cart σ_O σ_O → app r₀ E = E →
          let MR := sep σ_O (fun α => ∀ β, β ∈ α → op α β ∉ E)
          MR ∈ vRank H ∧ MR ⊆ σ_O ∧ app r₀ MR = MR ∧ (un MR ∈ ρ ∅ ∨ un MR = σ_O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_equiv_rel_minrep_dichotomy oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_equiv_rel_interval_class_forces_cofinal_classes
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        ∀ E, E ∈ vRank H → E ⊆ cart σ_O σ_O → app r₀ E = E →
          (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ ∀ β, β ∈ α₀ → op α₀ β ∉ E) →
          (∃ β₀, β₀ ∈ ρ ∅ ∧ ∀ β, β ∈ β₀ → op β₀ β ∉ E) ∧
          un (sep σ_O (fun α => ∀ β, β ∈ α → op α β ∉ E)) = σ_O :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_equiv_rel_interval_class_forces_cofinal_classes
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_reg_prog_dichotomy
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
          let Rg := sep σ_O (fun α => app f α ∈ α)
          let Pg := sep σ_O (fun α => α ∈ app f α)
          (Rg ∈ vRank H ∧ Rg ⊆ σ_O ∧ app r₀ Rg = Rg ∧ (un Rg ∈ ρ ∅ ∨ un Rg = σ_O)) ∧
          (Pg ∈ vRank H ∧ Pg ⊆ σ_O ∧ app r₀ Pg = Pg ∧ (un Pg ∈ ρ ∅ ∨ un Pg = σ_O)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_reg_prog_dichotomy oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fn_regressive_only_in_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
          (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app f α₀ ∈ α₀) →
          (∀ α, α ∈ ρ ∅ → app f α ∉ α) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fn_regressive_only_in_interval
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fn_progressive_only_in_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        ∀ f, f ∈ vRank H → IsFun f σ_O σ_O → app r₀ f = f →
          (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ α₀ ∈ app f α₀) →
          (∀ α, α ∈ ρ ∅ → α ∉ app f α) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fn_progressive_only_in_interval
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_rel_minimal_dichotomy
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        ∀ R, R ∈ vRank H → R ⊆ cart σ_O σ_O → app r₀ R = R →
          let Mn := sep σ_O (fun α => ∀ β, β ∈ σ_O → op β α ∉ R)
          Mn ∈ vRank H ∧ Mn ⊆ σ_O ∧ app r₀ Mn = Mn ∧ (un Mn ∈ ρ ∅ ∨ un Mn = σ_O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_rel_minimal_dichotomy oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_rel_minimal_only_in_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        ∀ R, R ∈ vRank H → R ⊆ cart σ_O σ_O → app r₀ R = R →
          (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ ∀ β, β ∈ σ_O → op β α₀ ∉ R) →
          (∀ β₀, β₀ ∈ ρ ∅ → ¬ (∀ β, β ∈ σ_O → op β β₀ ∉ R)) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_rel_minimal_only_in_interval
      oκ oH ep cp hq cqc hcκ

end
end Bk
