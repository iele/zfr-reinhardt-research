import OneExtendibleTRSigmaOClubAndSubsetDichotomyCliff

/-!
# Pure-`ZF` Single `1-ext(κ, H, p)` Witness `r₀`-Fixed Function Range / Fixed-Point Dichotomy & `r₀`-Fixed `ω`-Coloring No-Fresh-Color-in-Interval Rigidity Cliff
(`Wave 98 Gen-208`, `Track XXXVI`, `LW-632`)

49th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRSigmaOFixedFnAndColoringCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

Building directly on Wave 97 (`OneExtendibleTRSigmaOClubAndSubsetDichotomyCliff`):
From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`,
`ρ n := app (kRank κ κ) (app uSeq n)`, and `σ_O := un (repl (omega V) ρ)`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_fn_range_dichotomy`** &
   **`no_1extendible_intI3_with_r0_fixed_fn_into_interval`** (Theorem 1, `⊢ False`):
   For ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`),
   letting `Ran(f) := repl σ_O (app f)`:
   - `Ran(f) ∈ vRank H`, `Ran(f) ⊆ σ_O`, `app r₀ (Ran(f)) = Ran(f)`, and
     `un (Ran(f)) ∈ ρ ∅ ∨ un (Ran(f)) = σ_O`.
   - In particular, NO `r₀`-fixed `f : σ_O → σ_O` in `vRank H` can satisfy
     `∀ α, α ∈ σ_O → ρ ∅ ⊆ app f α` (`⊢ False`).
2. **`oneExtendible_intI3_r0_fixed_fn_fixpoints_dichotomy`**,
   **`oneExtendible_intI3_r0_fixed_fn_fixpoint_in_interval_hits_below_and_is_cofinal`**, &
   **`no_1extendible_intI3_with_r0_fixed_fn_fixpoints_only_in_interval`** (Theorem 2, `⊢ False`):
   For ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`),
   letting `Fix(f) := sep σ_O (fun α => app f α = α)`:
   - `Fix(f) ∈ vRank H`, `Fix(f) ⊆ σ_O`, `app r₀ (Fix(f)) = Fix(f)`, and
     `un (Fix(f)) ∈ ρ ∅ ∨ un (Fix(f)) = σ_O`.
   - If `∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app f α₀ = α₀`, then BOTH
     `∃ β₀, β₀ ∈ ρ ∅ ∧ app f β₀ = β₀` AND `un (Fix(f)) = σ_O`.
   - In particular, NO `r₀`-fixed `f : σ_O → σ_O` in `vRank H` can have a fixed point
     in `[ρ ∅, σ_O)` without also having a fixed point strictly below `ρ ∅` (`⊢ False`).
3. **`oneExtendible_intI3_r0_fixed_omega_coloring_rigidity`** &
   **`no_1extendible_intI3_with_r0_fixed_omega_coloring_fresh_color_in_interval`** (Theorem 3, `⊢ False`):
   For ANY `r₀`-fixed `ω`-coloring `c ∈ vRank H` (`IsFun c σ_O (omega V)`, `app r₀ c = c`)
   and ANY color `k ∈ omega V`, letting `A_k := sep σ_O (fun α => app c α = k)`:
   - `A_k ∈ vRank H`, `A_k ⊆ σ_O`, `app r₀ A_k = A_k`.
   - If `∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app c α₀ = k`, then BOTH
     `∃ β₀, β₀ ∈ ρ ∅ ∧ app c β₀ = k` AND `un A_k = σ_O`.
   - In particular, NO `r₀`-fixed `ω`-coloring `c : σ_O → ω` in `vRank H` can introduce
     a fresh color `k ∈ ω` in `[ρ ∅, σ_O)` that never occurred below `ρ ∅` (`⊢ False`).
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRSigmaOFixedFnAndColoringCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementary-Embedding Helpers over `vRank H` -/

private theorem isVM_tr208 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_208 {p : V → V → Prop}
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

private theorem up_emb2_208 {p : V → V → V → Prop}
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

private theorem up_emb3_208 {p : V → V → V → V → Prop}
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

private theorem up_emb4_208 {p : V → V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more.more (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {H r x y z w : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hz : z ∈ vRank H) (hw : w ∈ vRank H) :
    p (vRank H) x y z w ↔ p (vRank H) (app r x) (app r y) (app r z) (app r w) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
    match k with
    | ⟨0, _⟩ => i.1.1.1.2
    | ⟨1, _⟩ => i.1.1.2
    | ⟨2, _⟩ => i.1.2
    | ⟨3, _⟩ => i.2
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
    funext k
    match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem elem_fixes_empty_208 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_208 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_208 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_208 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_208 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_208 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_208 cH er hnM hsnM, ih]

private theorem elem_app_eq_208 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f) (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have dpMem : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => op i.1.1.2 i.1.2 ∈ i.2) :=
    UP.opMem isVM_tr208 UT.last.old.old UT.last.old .last
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_208 (p := fun _ a b c => op a b ∈ c) dpMem cH er hx hy hf).mp hmem
  have dpU : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
    UP.all (UP.imp (UP.opMem isVM_tr208 UT.last.old.old .last UT.last.old.old.old)
      (UP.eq .last UT.last.old))
  have h2 := (up_emb3_208 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
    dpU cH er hf hx hy).mp huniq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_fixes_omega_208 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_208 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_208 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_208 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr208 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_208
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

/-! ## Section 2: `r₀`-Fixedness of `Ran(f)`, `Fix(f)`, and Color Fibers `A_k` -/

private theorem r0_fixes_range_of_fixed_fn {H r σ f : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσVH : σ ∈ vRank H) (hσ_fix : app r σ = σ)
    (hfM : f ∈ vRank H) (hf : IsFun f σ σ) (hffix : app r f = f) :
    let R := repl σ (app f)
    R ∈ vRank H ∧ R ⊆ σ ∧ app r R = R := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  let R := repl σ (app f)
  have hRsub : R ⊆ σ := fun y hy => by
    obtain ⟨α, hα, rfl⟩ := (mem_repl (by definable)).mp hy
    exact hf.2 α hα
  have hRM : R ∈ vRank H := hcl.2.2.2.2 hσVH hRsub
  have hrR_sub : app r R ⊆ σ := by
    have hpres := (up_emb2_208 (UP.isSubM UT.last.old .last) cH er hRM hσVH).mp
      ((isSubM_iff hTH hRM).mpr hRsub)
    rw [hσ_fix] at hpres
    exact (isSubM_iff hTH (er.1.app hRM)).mp hpres
  have hsrc : ∀ y, y ∈ vRank H →
      (y ∈ R ↔ ∃ α, α ∈ vRank H ∧ α ∈ σ ∧ op α y ∈ f) := fun y _ =>
    ⟨fun hy => by
        obtain ⟨α, hα, rfl⟩ := (mem_repl (by definable)).mp hy
        exact ⟨α, hTH _ hσVH _ hα, hα, hf.op_mem.mpr ⟨hα, rfl⟩⟩,
     fun ⟨α, _, hα, hop⟩ => (mem_repl (by definable)).mpr ⟨α, hα, (hf.op_mem.mp hop).2⟩⟩
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ y, y ∈ M → (y ∈ i.1.1.2 ↔ ∃ α, α ∈ M ∧ α ∈ i.1.2 ∧ op α y ∈ i.2)) :=
    UP.all
      (UP.iff (UP.mem .last UT.last.old.old.old)
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
          (UP.opMem isVM_tr208 .last UT.last.old UT.last.old.old))))
  have hdst := (up_emb3_208
    (p := fun M R' σ' f' => ∀ y, y ∈ M → (y ∈ R' ↔ ∃ α, α ∈ M ∧ α ∈ σ' ∧ op α y ∈ f'))
    dp cH er hRM hσVH hfM).mp hsrc
  rw [hσ_fix, hffix] at hdst
  have hrR_eq : app r R = R := ext fun y =>
    ⟨fun hy => (hsrc y (hTH _ hσVH _ (hrR_sub y hy))).mpr
      ((hdst y (hTH _ hσVH _ (hrR_sub y hy))).mp hy),
     fun hy => (hdst y (hTH _ hσVH _ (hRsub y hy))).mpr
      ((hsrc y (hTH _ hσVH _ (hRsub y hy))).mp hy)⟩
  exact ⟨hRM, hRsub, hrR_eq⟩

private theorem r0_fixes_fixpoints_of_fixed_fn {H r σ f : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσVH : σ ∈ vRank H) (hσ_fix : app r σ = σ)
    (hfM : f ∈ vRank H) (hf : IsFun f σ σ) (hffix : app r f = f) :
    let F := sep σ (fun α => app f α = α)
    F ∈ vRank H ∧ F ⊆ σ ∧ app r F = F := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  let F := sep σ (fun α => app f α = α)
  have hFsub : F ⊆ σ := fun α hα => ((mem_sep (by definable)).mp hα).1
  have hFM : F ∈ vRank H := hcl.2.2.2.2 hσVH hFsub
  have hrF_sub : app r F ⊆ σ := by
    have hpres := (up_emb2_208 (UP.isSubM UT.last.old .last) cH er hFM hσVH).mp
      ((isSubM_iff hTH hFM).mpr hFsub)
    rw [hσ_fix] at hpres
    exact (isSubM_iff hTH (er.1.app hFM)).mp hpres
  have hsrc : ∀ α, α ∈ vRank H →
      (α ∈ F ↔ α ∈ σ ∧ op α α ∈ f) := fun α _ =>
    ⟨fun hα => by
        obtain ⟨hασ, hfeq⟩ := (mem_sep (by definable)).mp hα
        exact ⟨hασ, hf.op_mem.mpr ⟨hασ, hfeq.symm⟩⟩,
     fun ⟨hασ, hop⟩ => (mem_sep (by definable)).mpr ⟨hασ, (hf.op_mem.mp hop).2.symm⟩⟩
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ α, α ∈ M → (α ∈ i.1.1.2 ↔ α ∈ i.1.2 ∧ op α α ∈ i.2)) :=
    UP.all
      (UP.iff (UP.mem .last UT.last.old.old.old)
        (UP.and (UP.mem .last UT.last.old.old)
          (UP.opMem isVM_tr208 .last .last UT.last.old)))
  have hdst := (up_emb3_208
    (p := fun M F' σ' f' => ∀ α, α ∈ M → (α ∈ F' ↔ α ∈ σ' ∧ op α α ∈ f'))
    dp cH er hFM hσVH hfM).mp hsrc
  rw [hσ_fix, hffix] at hdst
  have hrF_eq : app r F = F := ext fun α =>
    ⟨fun hα => (hsrc α (hTH _ hσVH _ (hrF_sub α hα))).mpr
      ((hdst α (hTH _ hσVH _ (hrF_sub α hα))).mp hα),
     fun hα => (hdst α (hTH _ hσVH _ (hFsub α hα))).mpr
      ((hsrc α (hTH _ hσVH _ (hFsub α hα))).mp hα)⟩
  exact ⟨hFM, hFsub, hrF_eq⟩

private theorem r0_fixes_color_fiber_of_fixed_coloring {H r σ c k : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hσVH : σ ∈ vRank H) (hσ_fix : app r σ = σ)
    (hcM : c ∈ vRank H) (hc : IsFun c σ (omega V)) (hcfix : app r c = c)
    (hk : k ∈ omega V) :
    let Ak := sep σ (fun α => app c α = k)
    Ak ∈ vRank H ∧ Ak ⊆ σ ∧ app r Ak = Ak := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  have hkM : k ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem hk)
  have hkfix : app r k = k := elem_fixes_mem_omega_208 cH er k hk
  let Ak := sep σ (fun α => app c α = k)
  have hAksub : Ak ⊆ σ := fun α hα => ((mem_sep (by definable)).mp hα).1
  have hAkM : Ak ∈ vRank H := hcl.2.2.2.2 hσVH hAksub
  have hrAk_sub : app r Ak ⊆ σ := by
    have hpres := (up_emb2_208 (UP.isSubM UT.last.old .last) cH er hAkM hσVH).mp
      ((isSubM_iff hTH hAkM).mpr hAksub)
    rw [hσ_fix] at hpres
    exact (isSubM_iff hTH (er.1.app hAkM)).mp hpres
  have hsrc : ∀ α, α ∈ vRank H →
      (α ∈ Ak ↔ α ∈ σ ∧ op α k ∈ c) := fun α _ =>
    ⟨fun hα => by
        obtain ⟨hασ, hceq⟩ := (mem_sep (by definable)).mp hα
        exact ⟨hασ, hc.op_mem.mpr ⟨hασ, hceq.symm⟩⟩,
     fun ⟨hασ, hop⟩ => (mem_sep (by definable)).mpr ⟨hασ, (hc.op_mem.mp hop).2.symm⟩⟩
  have dp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => ∀ α, α ∈ M → (α ∈ i.1.1.1.2 ↔ α ∈ i.1.1.2 ∧ op α i.2 ∈ i.1.2)) :=
    UP.all
      (UP.iff (UP.mem .last UT.last.old.old.old.old)
        (UP.and (UP.mem .last UT.last.old.old.old)
          (UP.opMem isVM_tr208 .last UT.last.old UT.last.old.old)))
  have hdst := (up_emb4_208
    (p := fun M A' σ' c' k' => ∀ α, α ∈ M → (α ∈ A' ↔ α ∈ σ' ∧ op α k' ∈ c'))
    dp cH er hAkM hσVH hcM hkM).mp hsrc
  rw [hσ_fix, hcfix, hkfix] at hdst
  have hrAk_eq : app r Ak = Ak := ext fun α =>
    ⟨fun hα => (hsrc α (hTH _ hσVH _ (hrAk_sub α hα))).mpr
      ((hdst α (hTH _ hσVH _ (hrAk_sub α hα))).mp hα),
     fun hα => (hdst α (hTH _ hσVH _ (hAksub α hα))).mpr
      ((hsrc α (hTH _ hσVH _ (hAksub α hα))).mp hα)⟩
  exact ⟨hAkM, hAksub, hrAk_eq⟩

/-! ## Section 3: Shared Single-Witness Setup -/

private theorem setup_w98 {κ H p q c : V}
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
    have h := elem_app_eq_208 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_208 cH er₀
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
      UP.ball isVM_tr208 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr208 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_208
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
          UP.all (UP.imp (UP.opMem isVM_tr208 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_208
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_208 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_208 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  have hno_fix : ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False := fun α hge hα hfix => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have hαM : α ∈ vRank H := hTH _ hKSM _ (oKS.1 _ (hρ_KS n hn) _ hαn)
    have hstep_sub : ∀ k, k ∈ omega V → ρ k ⊆ α → ρ (succ k) ⊆ α := fun k hk hsub => by
      have hρkM : ρ k ∈ vRank H := hTH _ hKSM _ (hρ_KS k hk)
      have hpres := (up_emb2_208 (UP.isSubM UT.last.old .last) cH er₀ hρkM hαM).mp
        ((isSubM_iff hTH hρkM).mpr hsub)
      have hsub_r : app r₀ (ρ k) ⊆ app r₀ α := (isSubM_iff hTH (er₀.1.app hρkM)).mp hpres
      rwa [hρ_shift k hk, hfix] at hsub_r
    have hall : ∀ k, k ∈ omega V → ρ k ⊆ α :=
      omega_induction (fun k => ρ k ⊆ α) (by definable) hge hstep_sub
    exact mem_not_self α (hall n hn α hαn)
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, hσ_ord, hσVH,
    hρ_ord ∅ empty_mem_omega, hρ_mem_σ ∅ empty_mem_omega, hσ_fix, hno_fix⟩

/-! ## Section 4: Theorem 1 — `r₀`-Fixed Function Range Dichotomy & No-Interval-Range Cliff -/

private theorem r0_subset_sup_dichotomy {H r σ ρ0 A : V}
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
    have hpres := (up_emb2_208 (UP.isSubM UT.last.old .last) cH er huM hσVH).mp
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
  have hdst := (up_emb2_208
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

private theorem r0_subset_hitting_interval {H r σ ρ0 A α₀ : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσVH : σ ∈ vRank H) (oρ0 : Ord ρ0)
    (hσ_fix : app r σ = σ)
    (hno_fix : ∀ α, ρ0 ⊆ α → α ∈ σ → app r α = α → False)
    (hAM : A ∈ vRank H) (hAsub : A ⊆ σ) (hAfix : app r A = A)
    (hα₀A : α₀ ∈ A) (hρ0_le_α₀ : ρ0 ⊆ α₀) :
    (∃ β₀, β₀ ∈ ρ0 ∧ β₀ ∈ A) ∧ un A = σ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hu_eq : un A = σ := by
    rcases r0_subset_sup_dichotomy cH er oσ hσVH oρ0 hσ_fix hno_fix hAM hAsub hAfix with hlt | heq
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
  have hres := (up_emb3_208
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

/-- **Theorem 1 (`oneExtendible_intI3_r0_fixed_fn_range_dichotomy`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`),
    letting `Ran(f) := repl σ_O (app f)`:
    `Ran(f) ∈ vRank H ∧ Ran(f) ⊆ σ_O ∧ app r₀ Ran(f) = Ran(f) ∧ (un Ran(f) ∈ ρ ∅ ∨ un Ran(f) = σ_O)`. -/
theorem oneExtendible_intI3_r0_fixed_fn_range_dichotomy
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
        let R := repl σ_O (app f)
        R ∈ vRank H ∧ R ⊆ σ_O ∧ app r₀ R = R ∧ (un R ∈ ρ ∅ ∨ un R = σ_O) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, _, hσ_fix, hno_fix⟩ :=
    setup_w98 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro f hfM hf hffix
  obtain ⟨hRM, hRsub, hrR_eq⟩ := r0_fixes_range_of_fixed_fn cH er₀ hσVH hσ_fix hfM hf hffix
  exact ⟨hRM, hRsub, hrR_eq,
    r0_subset_sup_dichotomy cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hRM hRsub hrR_eq⟩

/-- **Corollary 1b (`no_1extendible_intI3_with_r0_fixed_fn_into_interval`)**:
    In pure `ZF`, NO `r₀`-fixed function `f : σ_O → σ_O` in `vRank H` can map all of `σ_O`
    into `[ρ ∅, σ_O)` (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_fn_into_interval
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
        (∀ α, α ∈ σ_O → ρ ∅ ⊆ app f α) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, hρ0_mem_σ, hσ_fix, hno_fix⟩ :=
    setup_w98 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro f hfM hf hffix hge
  obtain ⟨hRM, hRsub, hrR_eq⟩ := r0_fixes_range_of_fixed_fn cH er₀ hσVH hσ_fix hfM hf hffix
  have hmemR : app f (app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) ∅)) ∈
      repl (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)))) (app f) :=
    (mem_repl (by definable)).mpr ⟨_, hρ0_mem_σ, rfl⟩
  obtain ⟨⟨β₀, hβ₀ρ, hβ₀R⟩, _⟩ :=
    r0_subset_hitting_interval cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hRM hRsub hrR_eq hmemR (hge _ hρ0_mem_σ)
  obtain ⟨α, hα, hβeq⟩ := (mem_repl (by definable)).mp hβ₀R
  exact mem_not_self β₀ (hβeq ▸ hge α hα β₀ hβ₀ρ)

/-! ## Section 5: Theorem 2 — `r₀`-Fixed Function Fixed-Point Dichotomy & Cliff -/

/-- **Theorem 2 (`oneExtendible_intI3_r0_fixed_fn_fixpoints_dichotomy`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for ANY `r₀`-fixed function `f ∈ vRank H` (`IsFun f σ_O σ_O`, `app r₀ f = f`),
    letting `Fix(f) := sep σ_O (fun α => app f α = α)`:
    `Fix(f) ∈ vRank H ∧ Fix(f) ⊆ σ_O ∧ app r₀ Fix(f) = Fix(f) ∧ (un Fix(f) ∈ ρ ∅ ∨ un Fix(f) = σ_O)`. -/
theorem oneExtendible_intI3_r0_fixed_fn_fixpoints_dichotomy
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
        let F := sep σ_O (fun α => app f α = α)
        F ∈ vRank H ∧ F ⊆ σ_O ∧ app r₀ F = F ∧ (un F ∈ ρ ∅ ∨ un F = σ_O) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, _, hσ_fix, hno_fix⟩ :=
    setup_w98 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro f hfM hf hffix
  obtain ⟨hFM, hFsub, hrF_eq⟩ := r0_fixes_fixpoints_of_fixed_fn cH er₀ hσVH hσ_fix hfM hf hffix
  exact ⟨hFM, hFsub, hrF_eq,
    r0_subset_sup_dichotomy cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hFM hFsub hrF_eq⟩

/-- **Theorem 2b (`oneExtendible_intI3_r0_fixed_fn_fixpoint_in_interval_hits_below_and_is_cofinal`)**:
    If an `r₀`-fixed `f : σ_O → σ_O` in `vRank H` has even ONE fixed point in `[ρ ∅, σ_O)`,
    then it has a fixed point strictly below `ρ ∅` AND its fixed points are cofinal in `σ_O`. -/
theorem oneExtendible_intI3_r0_fixed_fn_fixpoint_in_interval_hits_below_and_is_cofinal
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
        (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app f α₀ = α₀) →
        (∃ β₀, β₀ ∈ ρ ∅ ∧ app f β₀ = β₀) ∧ un (sep σ_O (fun α => app f α = α)) = σ_O := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, _, hσ_fix, hno_fix⟩ :=
    setup_w98 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro f hfM hf hffix ⟨α₀, hα₀σ, hρ0_le_α₀, hfeq⟩
  obtain ⟨hFM, hFsub, hrF_eq⟩ := r0_fixes_fixpoints_of_fixed_fn cH er₀ hσVH hσ_fix hfM hf hffix
  have hα₀F : α₀ ∈ sep _ (fun α => app f α = α) := (mem_sep (by definable)).mpr ⟨hα₀σ, hfeq⟩
  obtain ⟨⟨β₀, hβ₀ρ, hβ₀F⟩, hu_eq⟩ :=
    r0_subset_hitting_interval cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hFM hFsub hrF_eq hα₀F hρ0_le_α₀
  exact ⟨⟨β₀, hβ₀ρ, ((mem_sep (by definable)).mp hβ₀F).2⟩, hu_eq⟩

/-- **Corollary 2c (`no_1extendible_intI3_with_r0_fixed_fn_fixpoints_only_in_interval`)**:
    In pure `ZF`, NO `r₀`-fixed `f : σ_O → σ_O` in `vRank H` can have a fixed point in
    `[ρ ∅, σ_O)` without also having a fixed point strictly below `ρ ∅` (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_fn_fixpoints_only_in_interval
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
        (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app f α₀ = α₀) →
        (∀ β₀, β₀ ∈ ρ ∅ → app f β₀ ≠ β₀) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hthm2b⟩ :=
    oneExtendible_intI3_r0_fixed_fn_fixpoint_in_interval_hits_below_and_is_cofinal
      oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro f hfM hf hffix hex hno
  obtain ⟨⟨β₀, hβ₀ρ, hfeq⟩, _⟩ := hthm2b f hfM hf hffix hex
  exact hno β₀ hβ₀ρ hfeq

/-! ## Section 6: Theorem 3 — `r₀`-Fixed `ω`-Coloring No-Fresh-Color-in-Interval Rigidity Cliff -/

/-- **Theorem 3 (`oneExtendible_intI3_r0_fixed_omega_coloring_rigidity`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for ANY `r₀`-fixed `ω`-coloring `c ∈ vRank H` (`IsFun c σ_O (omega V)`, `app r₀ c = c`)
    and ANY color `k ∈ omega V`, letting `A_k := sep σ_O (fun α => app c α = k)`:
    if `∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app c α₀ = k`, then BOTH
    `(∃ β₀, β₀ ∈ ρ ∅ ∧ app c β₀ = k)` AND `un A_k = σ_O`. -/
theorem oneExtendible_intI3_r0_fixed_omega_coloring_rigidity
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
      ∀ col k, col ∈ vRank H → IsFun col σ_O (omega V) → app r₀ col = col →
        k ∈ omega V →
        let Ak := sep σ_O (fun α => app col α = k)
        Ak ∈ vRank H ∧ Ak ⊆ σ_O ∧ app r₀ Ak = Ak ∧
        ((∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app col α₀ = k) →
          (∃ β₀, β₀ ∈ ρ ∅ ∧ app col β₀ = k) ∧ un Ak = σ_O) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσVH, oρ0, _, hσ_fix, hno_fix⟩ :=
    setup_w98 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro col k hcolM hcol hcolfix hk
  obtain ⟨hAkM, hAksub, hrAk_eq⟩ :=
    r0_fixes_color_fiber_of_fixed_coloring cH er₀ hσVH hσ_fix hcolM hcol hcolfix hk
  refine ⟨hAkM, hAksub, hrAk_eq, ?_⟩
  intro ⟨α₀, hα₀σ, hρ0_le_α₀, hceq⟩
  have hα₀Ak : α₀ ∈ sep _ (fun α => app col α = k) := (mem_sep (by definable)).mpr ⟨hα₀σ, hceq⟩
  obtain ⟨⟨β₀, hβ₀ρ, hβ₀Ak⟩, hu_eq⟩ :=
    r0_subset_hitting_interval cH er₀ oσ hσVH oρ0 hσ_fix hno_fix hAkM hAksub hrAk_eq hα₀Ak hρ0_le_α₀
  exact ⟨⟨β₀, hβ₀ρ, ((mem_sep (by definable)).mp hβ₀Ak).2⟩, hu_eq⟩

/-- **Corollary 3b (`no_1extendible_intI3_with_r0_fixed_omega_coloring_fresh_color_in_interval`)**:
    In pure `ZF`, NO `r₀`-fixed `ω`-coloring `col : σ_O → ω` in `vRank H` can introduce
    a fresh color `k ∈ ω` in `[ρ ∅, σ_O)` that never occurred strictly below `ρ ∅` (`⊢ False`). -/
theorem no_1extendible_intI3_with_r0_fixed_omega_coloring_fresh_color_in_interval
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
      ∀ col k, col ∈ vRank H → IsFun col σ_O (omega V) → app r₀ col = col →
        k ∈ omega V →
        (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app col α₀ = k) →
        (∀ β₀, β₀ ∈ ρ ∅ → app col β₀ ≠ k) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hthm3⟩ :=
    oneExtendible_intI3_r0_fixed_omega_coloring_rigidity oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro col k hcolM hcol hcolfix hk hex hno
  obtain ⟨_, _, _, hrig⟩ := hthm3 col k hcolM hcol hcolfix hk
  obtain ⟨⟨β₀, hβ₀ρ, hceq⟩, _⟩ := hrig hex
  exact hno β₀ hβ₀ρ hceq

end OneExtendibleTRSigmaOFixedFnAndColoringCliff

/-! ## Section 7: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_range_dichotomy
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
          let R := repl σ_O (app f)
          R ∈ vRank H ∧ R ⊆ σ_O ∧ app r₀ R = R ∧ (un R ∈ ρ ∅ ∨ un R = σ_O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_range_dichotomy oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fn_into_interval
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
          (∀ α, α ∈ σ_O → ρ ∅ ⊆ app f α) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fn_into_interval oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_fixpoints_dichotomy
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
          let F := sep σ_O (fun α => app f α = α)
          F ∈ vRank H ∧ F ⊆ σ_O ∧ app r₀ F = F ∧ (un F ∈ ρ ∅ ∨ un F = σ_O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_fixpoints_dichotomy oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_fixpoint_in_interval_hits_below_and_is_cofinal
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
          (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app f α₀ = α₀) →
          (∃ β₀, β₀ ∈ ρ ∅ ∧ app f β₀ = β₀) ∧ un (sep σ_O (fun α => app f α = α)) = σ_O :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_fixpoint_in_interval_hits_below_and_is_cofinal
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fn_fixpoints_only_in_interval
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
          (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app f α₀ = α₀) →
          (∀ β₀, β₀ ∈ ρ ∅ → app f β₀ ≠ β₀) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fn_fixpoints_only_in_interval
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_omega_coloring_rigidity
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
        ∀ col k, col ∈ vRank H → IsFun col σ_O (omega V) → app r₀ col = col →
          k ∈ omega V →
          let Ak := sep σ_O (fun α => app col α = k)
          Ak ∈ vRank H ∧ Ak ⊆ σ_O ∧ app r₀ Ak = Ak ∧
          ((∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app col α₀ = k) →
            (∃ β₀, β₀ ∈ ρ ∅ ∧ app col β₀ = k) ∧ un Ak = σ_O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_omega_coloring_rigidity oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_omega_coloring_fresh_color_in_interval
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
        ∀ col k, col ∈ vRank H → IsFun col σ_O (omega V) → app r₀ col = col →
          k ∈ omega V →
          (∃ α₀, α₀ ∈ σ_O ∧ ρ ∅ ⊆ α₀ ∧ app col α₀ = k) →
          (∀ β₀, β₀ ∈ ρ ∅ → app col β₀ ≠ k) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_omega_coloring_fresh_color_in_interval
      oκ oH ep cp hq cqc hcκ

end
end Bk
