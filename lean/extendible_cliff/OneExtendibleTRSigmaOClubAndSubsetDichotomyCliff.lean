import OneExtendibleTRVSigmaOOmegaSqAndFodorCliff

/-!
# Pure-`ZF` Single `1-ext(κ, H, p)` Witness Explicit Disjoint Clubs on `σ_O` & `r₀`-Fixed Subset Supremum / Interval-Penetration Dichotomy Cliff
(`Wave 97 Gen-207`, `Track XXXV`, `LW-629`)

48th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRSigmaOClubAndSubsetDichotomyCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

Building directly on Wave 96 (`OneExtendibleTRVSigmaOOmegaSqAndFodorCliff`):
From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`,
`ρ n := app (kRank κ κ) (app uSeq n)`, and `σ_O := un (repl (omega V) ρ)`.

We prove in pure `ZF`:
1. **`IsClubIn`**: For an ordinal `λ`, `C` is a club in `λ` if `C ⊆ λ`, `C` is unbounded
   in `λ`, and `C` is closed under limit ordinals below `λ`.
2. **`oneExtendible_intI3_sigmaO_has_disjoint_clubs`** &
   **`no_1extendible_intI3_with_proper_club_filter_on_sigmaO`** (Theorem 1, `⊢ False`):
   Using parity on `ω` defined via `omegaRec ∅ parityFlip` where
   `parityFlip x := sep (succ ∅) (fun _ => x = ∅)`, constructs two explicit disjoint clubs
   `C_even, C_odd ⊆ σ_O` from the Ketonen orbit `ρ`. Both are vacuously closed below `σ_O`
   because no limit ordinal `δ ∈ σ_O` can be a limit point of `ρ` (since `δ ∈ ρ m` for a
   finite `m ∈ ω`). Hence NO proper filter `F` on `σ_O` (`∅ ∉ F`, closed under binary
   intersection) can contain every club in `σ_O`.
3. **`oneExtendible_intI3_r0_fixed_subset_of_sigmaO_sup_dichotomy`** (Theorem 2):
   For ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O` (`A ⊆ σ_O`, `app r₀ A = A`),
   `Ord (un A)`, `un A ⊆ σ_O`, `app r₀ (un A) = un A`, and `un A ∈ ρ ∅ ∨ un A = σ_O`.
4. **`oneExtendible_intI3_r0_fixed_subset_hitting_interval_hits_below_and_is_cofinal`** &
   **`no_1extendible_intI3_with_nonempty_r0_fixed_subset_of_interval`** (Theorem 3, `⊢ False`):
   For ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O` containing even a single `α₀ ∈ A`
   with `ρ ∅ ⊆ α₀`, we have BOTH `∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ A` AND `un A = σ_O`.
   In particular, NO nonempty `r₀`-fixed subset `A ∈ vRank H` of `[ρ ∅, σ_O)` can exist.
5. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRSigmaOClubAndSubsetDichotomyCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Club Definition and Pure-`ZF` Parity on `ω` -/

/-- `C` is a club (closed unbounded subset) in the ordinal `lam`. -/
def IsClubIn (lam C : V) : Prop :=
  C ⊆ lam ∧
  (∀ α, α ∈ lam → ∃ β, β ∈ C ∧ α ∈ β) ∧
  (∀ δ, δ ∈ lam → IsLimitOrd δ →
    (∀ α, α ∈ δ → ∃ β, β ∈ C ∧ α ∈ β ∧ β ∈ δ) →
    δ ∈ C)

/-- Pure-`ZF` parity flip: sends `∅ ↦ succ ∅` and every nonempty set `↦ ∅`. -/
def parityFlip (x : V) : V :=
  sep (succ ∅) (fun _ => x = ∅)

/-- Pure-`ZF` parity function on `ω` defined by `omegaRec`. -/
def parityFn : V :=
  omegaRec ∅ parityFlip

private theorem parityFlip_zero : parityFlip (∅ : V) = succ ∅ :=
  ext fun y => by
    unfold parityFlip
    rw [mem_sep (by definable)]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

private theorem parityFlip_succ_zero : parityFlip (succ (∅ : V)) = ∅ :=
  ext fun y => by
    unfold parityFlip
    rw [mem_sep (by definable)]
    exact ⟨fun ⟨_, heq⟩ => (not_mem_empty ∅ (heq ▸ self_mem_succ ∅)).elim,
      fun h => (not_mem_empty y h).elim⟩

private theorem parityFn_zero : app (parityFn (V := V)) ∅ = ∅ :=
  omegaRec_zero (by unfold parityFlip; definable)

private theorem parityFn_succ {n : V} (hn : n ∈ omega V) :
    app (parityFn (V := V)) (succ n) = parityFlip (app parityFn n) :=
  omegaRec_succ (by unfold parityFlip; definable) hn

private theorem parityFn_vals :
    ∀ n, n ∈ omega V →
      app (parityFn (V := V)) n = ∅ ∨ app (parityFn (V := V)) n = succ ∅ := by
  refine omega_induction
    (fun n => app (parityFn (V := V)) n = ∅ ∨ app (parityFn (V := V)) n = succ ∅)
    (by definable) ?_ ?_
  · left; exact parityFn_zero
  · intro n hn ih
    rw [parityFn_succ hn]
    rcases ih with h | h
    · right; rw [h]; exact parityFlip_zero
    · left; rw [h]; exact parityFlip_succ_zero

private theorem parityFn_succ_of_zero {n : V} (hn : n ∈ omega V)
    (h0 : app (parityFn (V := V)) n = ∅) :
    app (parityFn (V := V)) (succ n) = succ ∅ := by
  rw [parityFn_succ hn, h0, parityFlip_zero]

private theorem parityFn_succ_of_one {n : V} (hn : n ∈ omega V)
    (h1 : app (parityFn (V := V)) n = succ ∅) :
    app (parityFn (V := V)) (succ n) = ∅ := by
  rw [parityFn_succ hn, h1, parityFlip_succ_zero]

private theorem zero_ne_succ_zero : (∅ : V) ≠ succ ∅ :=
  fun h => by
    have hm : (∅ : V) ∈ succ ∅ := self_mem_succ ∅
    rw [← h] at hm
    exact not_mem_empty ∅ hm

/-! ## Section 1: Elementary-Embedding Helpers over `vRank H` -/

private theorem isVM_tr207 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_207 {p : V → V → Prop}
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

private theorem elem_fixes_empty_207 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_207 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem up_emb2_207 {p : V → V → V → Prop}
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

private theorem up_emb3_207 {p : V → V → V → V → Prop}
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

private theorem elem_app_eq_207 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f) (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have dpMem : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => op i.1.1.2 i.1.2 ∈ i.2) :=
    UP.opMem isVM_tr207 UT.last.old.old UT.last.old .last
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_207 (p := fun _ a b c => op a b ∈ c) dpMem cH er hx hy hf).mp hmem
  have dpU : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
    UP.all (UP.imp (UP.opMem isVM_tr207 UT.last.old.old .last UT.last.old.old.old)
      (UP.eq .last UT.last.old))
  have h2 := (up_emb3_207 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
    dpU cH er hf hx hy).mp huniq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_fixes_succ_207 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_207 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_207 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_207 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_207 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_207 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_207 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_207 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_207 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr207 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_207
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

private theorem r0_fixes_no_ord_in_interval_207 {H r : V} {ρ : V → V}
    (dρ : T₁ ρ)
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    {KS : V} (oKS : Ord KS) (hKSH : KS ∈ H)
    (hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ KS)
    (hρ_shift : ∀ n, n ∈ omega V → app r (ρ n) = ρ (succ n)) :
    ∀ α, ρ ∅ ⊆ α → α ∈ un (repl (omega V) ρ) → app r α = α → False := by
  intro α hge hα hfix
  obtain ⟨s, hs, hαs⟩ := mem_un.mp hα
  obtain ⟨n, hn, rfl⟩ := (mem_repl dρ).mp hs
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hKSM : KS ∈ vRank H := ord_mem_vRank cH.ord hKSH
  have hαM : α ∈ vRank H := hTH _ hKSM _ (oKS.1 _ (hρ_KS n hn) _ hαs)
  have hstep : ∀ k, k ∈ omega V → ρ k ⊆ α → ρ (succ k) ⊆ α := fun k hk hsub => by
    have hρkM : ρ k ∈ vRank H := hTH _ hKSM _ (hρ_KS k hk)
    have hpres := (up_emb2_207 (UP.isSubM UT.last.old .last) cH er hρkM hαM).mp
      ((isSubM_iff hTH hρkM).mpr hsub)
    have hsub_r : app r (ρ k) ⊆ app r α := (isSubM_iff hTH (er.1.app hρkM)).mp hpres
    rwa [hρ_shift k hk, hfix] at hsub_r
  have hall : ∀ k, k ∈ omega V → ρ k ⊆ α :=
    omega_induction (fun k => ρ k ⊆ α) (by definable) hge hstep
  have hα_in_ρn : α ∈ ρ n := hαs
  exact mem_not_self α (hall n hn α hα_in_ρn)

/-! ## Section 2: Shared Single-Witness Setup -/

private theorem setup_w97 {κ H p q c : V}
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
      σ_O ∈ H ∧
      σ_O ∈ vRank H ∧
      Ord (ρ ∅) ∧
      omega V ∈ ρ ∅ ∧
      (∀ n, n ∈ omega V → Ord (ρ n)) ∧
      (∀ n, n ∈ omega V → ρ n ∈ ρ (succ n)) ∧
      (∀ n, n ∈ omega V → ρ n ∈ σ_O) ∧
      (∀ β, β ∈ σ_O ↔ ∃ n, n ∈ omega V ∧ β ∈ ρ n) ∧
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
    have h := elem_app_eq_207 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
  have hω_in_ρ0 : omega V ∈ ρ ∅ := by
    have h0_ne : app r₀ (ρ ∅) ≠ ρ ∅ := fun heq => by
      have h0_mem : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
      rw [← hρ_shift ∅ empty_mem_omega, heq] at h0_mem
      exact mem_not_self (ρ ∅) h0_mem
    rcases (ord_omega.trichotomy (hρ_ord ∅ empty_mem_omega)) with hlt | heq | hgt
    · exact hlt
    · exfalso; exact h0_ne (by rw [← heq]; exact elem_fixes_omega_207 cH er₀)
    · exfalso; exact h0_ne (elem_fixes_mem_omega_207 cH er₀ (ρ ∅) hgt)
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
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_207 cH er₀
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
      UP.ball isVM_tr207 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr207 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_207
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
          UP.all (UP.imp (UP.opMem isVM_tr207 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_207
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_207 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_207 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  have hno_fix : ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False :=
    r0_fixes_no_ord_in_interval_207 dρ cH er₀ oKS hKSH hρ_KS hρ_shift
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, hσ_ord, hσH, hσVH,
    hρ_ord ∅ empty_mem_omega, hω_in_ρ0, hρ_ord, hasc, hρ_mem_σ, hσ_iff, hσ_fix, hno_fix⟩

/-! ## Section 3: Strict Monotonicity & Finite-Bound No-Limit-Point Lemma -/

private theorem rho_strict_mono {ρ : V → V}
    (dρ : T₁ ρ)
    (hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n))
    (hasc : ∀ n, n ∈ omega V → ρ n ∈ ρ (succ n)) :
    ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → n ∈ m → ρ n ∈ ρ m := by
  refine omega_induction
    (fun m => ∀ n, n ∈ omega V → n ∈ m → ρ n ∈ ρ m)
    (by definable) ?_ ?_
  · intro n _ hn
    exact (ZF.empty_ax n hn).elim
  · intro m hm ih n hn hnm
    rcases mem_succ.mp hnm with hlt | heq
    · have h1 : ρ n ∈ ρ m := ih n hn hlt
      exact (hρ_ord (succ m) (succ_mem_omega hm)).1 (ρ m) (hasc m hm) (ρ n) h1
    · rw [heq]; exact hasc m hm

private theorem rho_inj {ρ : V → V}
    (dρ : T₁ ρ)
    (hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n))
    (hasc : ∀ n, n ∈ omega V → ρ n ∈ ρ (succ n))
    {n m : V} (hn : n ∈ omega V) (hm : m ∈ omega V)
    (heq : ρ n = ρ m) : n = m := by
  have hmono := rho_strict_mono dρ hρ_ord hasc
  rcases (ord_omega.mem hn).trichotomy (ord_omega.mem hm) with hlt | rfl | hgt
  · exact (mem_not_self (ρ n) (heq ▸ hmono m hm n hn hlt)).elim
  · rfl
  · exact (mem_not_self (ρ m) (heq.symm ▸ hmono n hn m hm hgt)).elim

private theorem finite_subset_has_max :
    ∀ m, m ∈ omega V → ∀ S : V, S ⊆ m → S ≠ ∅ →
      ∃ n₀, n₀ ∈ S ∧ ∀ n, n ∈ S → n ⊆ n₀ := by
  refine omega_induction
    (fun m => ∀ S : V, S ⊆ m → S ≠ ∅ → ∃ n₀, n₀ ∈ S ∧ ∀ n, n ∈ S → n ⊆ n₀)
    (by definable) ?_ ?_
  · intro S hsub hne
    have : ∃ x, x ∈ S := Classical.byContradiction fun h =>
      hne (ext fun x => ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩)
    obtain ⟨x, hx⟩ := this
    exact (not_mem_empty x (hsub x hx)).elim
  · intro m hm ih S hsub hne
    by_cases hmS : m ∈ S
    · refine ⟨m, hmS, fun n hn => ?_⟩
      rcases mem_succ.mp (hsub n hn) with hlt | rfl
      · exact (ord_omega.mem hm).1 n hlt
      · exact fun _ hx => hx
    · have hsub' : S ⊆ m := fun n hn => by
        rcases mem_succ.mp (hsub n hn) with hlt | rfl
        · exact hlt
        · exact (hmS hn).elim
      exact ih S hsub' hne

private theorem no_limit_point_of_rho_below_sigmaO {ρ : V → V}
    (dρ : T₁ ρ)
    (_oσ : Ord (un (repl (omega V) ρ)))
    (hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n))
    (hasc : ∀ n, n ∈ omega V → ρ n ∈ ρ (succ n))
    (hσ_iff : ∀ β, β ∈ un (repl (omega V) ρ) ↔ ∃ n, n ∈ omega V ∧ β ∈ ρ n) :
    ∀ δ, δ ∈ un (repl (omega V) ρ) → IsLimitOrd δ →
      ¬ (∀ α, α ∈ δ → ∃ n, n ∈ omega V ∧ α ∈ ρ n ∧ ρ n ∈ δ) := by
  intro δ hδ hlim hcof
  have hmono := rho_strict_mono dρ hρ_ord hasc
  obtain ⟨m, hm, hδm⟩ := (hσ_iff δ).mp hδ
  let S := sep (omega V) (fun n => ρ n ∈ δ)
  have hSsub : S ⊆ m := fun n hn => by
    obtain ⟨hnω, hρnδ⟩ := (mem_sep (by definable)).mp hn
    have hρnm : ρ n ∈ ρ m := (hρ_ord m hm).1 δ hδm (ρ n) hρnδ
    rcases (ord_omega.mem hnω).trichotomy (ord_omega.mem hm) with hlt | heq | hgt
    · exact hlt
    · exact (mem_not_self (ρ n) (heq ▸ hρnm)).elim
    · exact (mem_not_self (ρ n) ((hρ_ord n hnω).1 (ρ m) (hmono n hnω m hm hgt) (ρ n) hρnm)).elim
  have hSne : S ≠ ∅ := by
    obtain ⟨n, hnω, _, hρnδ⟩ := hcof ∅ hlim.2.1
    exact neEmpty_of_mem ((mem_sep (by definable)).mpr ⟨hnω, hρnδ⟩)
  obtain ⟨n₀, hn₀S, hmax⟩ := finite_subset_has_max m hm S hSsub hSne
  obtain ⟨hn₀ω, hρn₀δ⟩ := (mem_sep (by definable)).mp hn₀S
  obtain ⟨n₁, hn₁ω, hlt, hρn₁δ⟩ := hcof (ρ n₀) hρn₀δ
  have hn₁S : n₁ ∈ S := (mem_sep (by definable)).mpr ⟨hn₁ω, hρn₁δ⟩
  have hle : n₁ ⊆ n₀ := hmax n₁ hn₁S
  rcases (ord_omega.mem hn₁ω).trichotomy (ord_omega.mem hn₀ω) with hn₁lt | heq | hn₀lt
  · exact mem_not_self (ρ n₀) ((hρ_ord n₀ hn₀ω).1 (ρ n₁) (hmono n₀ hn₀ω n₁ hn₁ω hn₁lt) (ρ n₀) hlt)
  · exact mem_not_self (ρ n₀) (heq ▸ hlt)
  · exact mem_not_self n₀ (hle n₀ hn₀lt)

/-! ## Section 4: Theorem 1 — Explicit Disjoint Clubs on `σ_O` & Proper Club Filter Refutation -/

/-- **Theorem 1 (`oneExtendible_intI3_sigmaO_has_disjoint_clubs`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    the two explicit Ketonen-orbit parity subsets `C_even, C_odd ⊆ σ_O` are BOTH clubs
    in `σ_O` (`IsClubIn σ_O C_even`, `IsClubIn σ_O C_odd`) and are **strictly disjoint**. -/
theorem oneExtendible_intI3_sigmaO_has_disjoint_clubs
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
      let C_even := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = ∅ ∧ x = ρ n)
      let C_odd := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = succ ∅ ∧ x = ρ n)
      IsClubIn σ_O C_even ∧
      IsClubIn σ_O C_odd ∧
      (∀ x, x ∈ C_even → x ∈ C_odd → False) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, _, oσ, _, _, _, _,
    hρ_ord, hasc, hρ_mem_σ, hσ_iff, _, _⟩ :=
    setup_w97 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  let ρ : V → V := fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)
  let σ_O : V := un (repl (omega V) ρ)
  let C_even := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = ∅ ∧ x = ρ n)
  let C_odd := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = succ ∅ ∧ x = ρ n)
  have dρ : T₁ ρ := by unfold ρ; definable
  have hnolim := no_limit_point_of_rho_below_sigmaO dρ oσ hρ_ord hasc hσ_iff
  have hClubEven : IsClubIn σ_O C_even := by
    refine ⟨fun x hx => ((mem_sep (by definable)).mp hx).1, ?_, ?_⟩
    · intro α hα
      obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      rcases parityFn_vals n hn with hp0 | hp1
      · refine ⟨ρ n, (mem_sep (by definable)).mpr ⟨hρ_mem_σ n hn, n, hn, hp0, rfl⟩, hαn⟩
      · have hsn : succ n ∈ omega V := succ_mem_omega hn
        have hps : app parityFn (succ n) = ∅ := parityFn_succ_of_one hn hp1
        have hαsn : α ∈ ρ (succ n) :=
          (hρ_ord (succ n) hsn).1 (ρ n) (hasc n hn) α hαn
        exact ⟨ρ (succ n), (mem_sep (by definable)).mpr ⟨hρ_mem_σ _ hsn, succ n, hsn, hps, rfl⟩, hαsn⟩
    · intro δ hδ hlim hcof
      exfalso
      exact hnolim δ hδ hlim fun α hα => by
        obtain ⟨β, hβC, hαβ, hβδ⟩ := hcof α hα
        obtain ⟨_, n, hn, _, rfl⟩ := (mem_sep (by definable)).mp hβC
        exact ⟨n, hn, hαβ, hβδ⟩
  have hClubOdd : IsClubIn σ_O C_odd := by
    refine ⟨fun x hx => ((mem_sep (by definable)).mp hx).1, ?_, ?_⟩
    · intro α hα
      obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      rcases parityFn_vals n hn with hp0 | hp1
      · have hsn : succ n ∈ omega V := succ_mem_omega hn
        have hps : app parityFn (succ n) = succ ∅ := parityFn_succ_of_zero hn hp0
        have hαsn : α ∈ ρ (succ n) :=
          (hρ_ord (succ n) hsn).1 (ρ n) (hasc n hn) α hαn
        exact ⟨ρ (succ n), (mem_sep (by definable)).mpr ⟨hρ_mem_σ _ hsn, succ n, hsn, hps, rfl⟩, hαsn⟩
      · refine ⟨ρ n, (mem_sep (by definable)).mpr ⟨hρ_mem_σ n hn, n, hn, hp1, rfl⟩, hαn⟩
    · intro δ hδ hlim hcof
      exfalso
      exact hnolim δ hδ hlim fun α hα => by
        obtain ⟨β, hβC, hαβ, hβδ⟩ := hcof α hα
        obtain ⟨_, n, hn, _, rfl⟩ := (mem_sep (by definable)).mp hβC
        exact ⟨n, hn, hαβ, hβδ⟩
  have hdisj : ∀ x, x ∈ C_even → x ∈ C_odd → False := by
    intro x hxe hxo
    obtain ⟨_, n, hn, hp0, rfl⟩ := (mem_sep (by definable)).mp hxe
    obtain ⟨_, m, hm, hp1, heq⟩ := (mem_sep (by definable)).mp hxo
    have hnm : n = m := rho_inj dρ hρ_ord hasc hn hm heq
    rw [hnm] at hp0
    exact zero_ne_succ_zero (hp0.symm.trans hp1)
  exact ⟨hClubEven, hClubOdd, hdisj⟩

/-- **Corollary 1b (`no_1extendible_intI3_with_proper_club_filter_on_sigmaO`)**:
    In pure `ZF`, NO proper filter `F` on `σ_O` (`∅ ∉ F`, closed under binary intersection)
    can contain every `C` with `IsClubIn σ_O C` (`⊢ False`)! -/
theorem no_1extendible_intI3_with_proper_club_filter_on_sigmaO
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
      ∀ F : V,
        (∅ : V) ∉ F →
        (∀ X Y, X ∈ F → Y ∈ F → sep σ_O (fun x => x ∈ X ∧ x ∈ Y) ∈ F) →
        (∀ C, IsClubIn σ_O C → C ∈ F) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hEven, hOdd, hdisj⟩ :=
    oneExtendible_intI3_sigmaO_has_disjoint_clubs oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro F hne hinter hclubs
  have hIF := hinter _ _ (hclubs _ hEven) (hclubs _ hOdd)
  have hIempty : sep (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))))
      (fun x =>
        x ∈ sep (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))))
          (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = ∅ ∧ x = app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n)) ∧
        x ∈ sep (un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))))
          (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = succ ∅ ∧ x = app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))) = ∅ :=
    ext fun x => by
      rw [mem_sep (by definable)]
      exact ⟨fun ⟨_, h1, h2⟩ => (hdisj x h1 h2).elim, fun h => (not_mem_empty x h).elim⟩
  rw [hIempty] at hIF
  exact hne hIF

/-! ## Section 5: Theorem 2 — `r₀`-Fixed Subset Supremum Dichotomy on `σ_O` -/

private theorem r0_fixes_un_of_fixed_subset {H r σ A : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oσ : Ord σ) (hσVH : σ ∈ vRank H) (hσ_fix : app r σ = σ)
    (hAM : A ∈ vRank H) (hAsub : A ⊆ σ) (hAfix : app r A = A) :
    Ord (un A) ∧ un A ⊆ σ ∧ app r (un A) = un A := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hu_ord : Ord (un A) :=
    ord_un_of_ord_members fun y hy => oσ.mem (hAsub y hy)
  have hu_sub : un A ⊆ σ := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
    exact oσ.1 y (hAsub y hy) x hxy
  have huM : un A ∈ vRank H := by
    rcases hu_ord.trichotomy oσ with hlt | heq | hgt
    · exact hTH _ hσVH _ hlt
    · exact heq ▸ hσVH
    · exact (mem_not_self σ (hu_sub σ hgt)).elim
  have hru_sub : app r (un A) ⊆ σ := by
    have hpres := (up_emb2_207 (UP.isSubM UT.last.old .last) cH er huM hσVH).mp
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
  have hdst := (up_emb2_207
    (p := fun M A' u' => ∀ x, x ∈ M → (x ∈ u' ↔ ∃ y, y ∈ M ∧ y ∈ A' ∧ x ∈ y))
    dp cH er hAM huM).mp hsrc
  rw [hAfix] at hdst
  have hru_eq : app r (un A) = un A := ext fun x =>
    ⟨fun hx => (hsrc x (hTH _ hσVH _ (hru_sub x hx))).mpr
      ((hdst x (hTH _ hσVH _ (hru_sub x hx))).mp hx),
     fun hx => (hdst x (hTH _ hσVH _ (hu_sub x hx))).mpr
      ((hsrc x (hTH _ hσVH _ (hu_sub x hx))).mp hx)⟩
  exact ⟨hu_ord, hu_sub, hru_eq⟩

/-- **Theorem 2 (`oneExtendible_intI3_r0_fixed_subset_of_sigmaO_sup_dichotomy`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O` (`A ⊆ σ_O`, `app r₀ A = A`),
    we have `Ord (un A)`, `un A ⊆ σ_O`, `app r₀ (un A) = un A`, and the exact dichotomy:
    **`un A ∈ ρ ∅ ∨ un A = σ_O`**! -/
theorem oneExtendible_intI3_r0_fixed_subset_of_sigmaO_sup_dichotomy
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
      ∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A →
        Ord (un A) ∧ un A ⊆ σ_O ∧ app r₀ (un A) = un A ∧
        (un A ∈ ρ ∅ ∨ un A = σ_O) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH, oρ0, _,
    _, _, _, _, hσ_fix, hno_fix⟩ :=
    setup_w97 oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro A hAM hAsub hAfix
  obtain ⟨hu_ord, hu_sub, hru_eq⟩ :=
    r0_fixes_un_of_fixed_subset cH er₀ oσ hσVH hσ_fix hAM hAsub hAfix
  refine ⟨hu_ord, hu_sub, hru_eq, ?_⟩
  rcases hu_ord.trichotomy oσ with hlt | heq | hgt
  · rcases oρ0.trichotomy hu_ord with hρlt | hρeq | hρgt
    · exact (hno_fix (un A) (hu_ord.1 _ hρlt) hlt hru_eq).elim
    · exact (hno_fix (un A) (fun _ hx => hρeq ▸ hx) hlt hru_eq).elim
    · left; exact hρgt
  · right; exact heq
  · exact (mem_not_self _ (hu_sub _ hgt)).elim

/-! ## Section 6: Theorem 3 — Interval-Penetration Dichotomy & Empty-Intersection Refutation -/

/-- **Theorem 3 (`oneExtendible_intI3_r0_fixed_subset_hitting_interval_hits_below_and_is_cofinal`)**:
    In pure `ZF`, from ONLY a single `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    for ANY `r₀`-fixed subset `A ∈ vRank H` of `σ_O` (`A ⊆ σ_O`, `app r₀ A = A`)
    that contains even a SINGLE element `α₀ ∈ A` with `ρ ∅ ⊆ α₀`:
    - `(∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ A)` (must hit strictly below `ρ ∅`), AND
    - `un A = σ_O` (must be cofinal in `σ_O`)! -/
theorem oneExtendible_intI3_r0_fixed_subset_hitting_interval_hits_below_and_is_cofinal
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
      ∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A →
        (∃ α₀, α₀ ∈ A ∧ ρ ∅ ⊆ α₀) →
        (∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ A) ∧ un A = σ_O := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, _, hσVH, oρ0, _,
    _, _, _, _, hσ_fix, hno_fix⟩ :=
    setup_w97 oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro A hAM hAsub hAfix ⟨α₀, hα₀A, hρ0_le_α₀⟩
  obtain ⟨hu_ord, hu_sub, hru_eq⟩ :=
    r0_fixes_un_of_fixed_subset cH er₀ oσ hσVH hσ_fix hAM hAsub hAfix
  -- Cofinality: un A = σ_O
  have hu_eq : un A = un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))) := by
    have hdich : un A ∈ app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) ∅) ∨
        un A = un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))) := by
      rcases hu_ord.trichotomy oσ with hlt | heq | hgt
      · rcases oρ0.trichotomy hu_ord with hρlt | hρeq | hρgt
        · exact (hno_fix (un A) (hu_ord.1 _ hρlt) hlt hru_eq).elim
        · exact (hno_fix (un A) (fun _ hx => hρeq ▸ hx) hlt hru_eq).elim
        · left; exact hρgt
      · right; exact heq
      · exact (mem_not_self _ (hu_sub _ hgt)).elim
    rcases hdich with hlt | heq
    · have hρ0_le_u : app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) ∅) ⊆ un A :=
        fun x hx => mem_un.mpr ⟨α₀, hα₀A, hρ0_le_α₀ x hx⟩
      exact (mem_not_self _ (hρ0_le_u _ hlt)).elim
    · exact heq
  -- Hits strictly below ρ ∅ via the ∈-minimal element β₀ ∈ A
  have hAne : A ≠ ∅ := neEmpty_of_mem hα₀A
  obtain ⟨β₀, hβ₀A, hminA⟩ := foundation hAne
  have hβ₀σ : β₀ ∈ un (repl (omega V) (fun n => app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))) :=
    hAsub β₀ hβ₀A
  have hβ₀M : β₀ ∈ vRank H := hTH _ hσVH _ hβ₀σ
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => i.2 ∈ i.1.2 ∧ i.2 ∈ i.1.1.2 ∧ ∀ β, β ∈ M → β ∈ i.2 → β ∉ i.1.1.2) :=
    UP.and (UP.mem .last UT.last.old)
      (UP.and (UP.mem .last UT.last.old.old)
        (UP.all (UP.imp (UP.mem .last UT.last.old)
          (UP.neg (UP.mem .last UT.last.old.old.old)))))
  have hres := (up_emb3_207
    (p := fun M A' σ' β' => β' ∈ σ' ∧ β' ∈ A' ∧ ∀ β, β ∈ M → β ∈ β' → β ∉ A')
    dp cH er₀ hAM hσVH hβ₀M).mp ⟨hβ₀σ, hβ₀A, fun β _ hβ => hminA β hβ⟩
  rw [hAfix, hσ_fix] at hres
  obtain ⟨hrβσ, hrβA, hrmin⟩ := hres
  have hfixβ : app (app p t₀) β₀ = β₀ := by
    rcases (oσ.mem hβ₀σ).trichotomy (oσ.mem hrβσ) with h | h | h
    · exact (hrmin β₀ hβ₀M h hβ₀A).elim
    · exact h.symm
    · exact (hminA _ h hrβA).elim
  have hβ₀_in_ρ0 : β₀ ∈ app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) ∅) := by
    rcases oρ0.trichotomy (oσ.mem hβ₀σ) with hlt | heq | hgt
    · exact (hno_fix β₀ ((oσ.mem hβ₀σ).1 _ hlt) hβ₀σ hfixβ).elim
    · exact (hno_fix β₀ (fun _ hx => heq ▸ hx) hβ₀σ hfixβ).elim
    · exact hgt
  exact ⟨⟨β₀, hβ₀_in_ρ0, hβ₀A⟩, hu_eq⟩

/-- **Corollary 3b (`no_1extendible_intI3_with_nonempty_r0_fixed_subset_of_interval`)**:
    In pure `ZF`, NO nonempty `r₀`-fixed subset `A ∈ vRank H` of `[ρ ∅, σ_O)` can exist (`⊢ False`)! -/
theorem no_1extendible_intI3_with_nonempty_r0_fixed_subset_of_interval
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
      ∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A →
        A ≠ ∅ →
        (∀ α, α ∈ A → ρ ∅ ⊆ α) →
        False := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hthm3⟩ :=
    oneExtendible_intI3_r0_fixed_subset_hitting_interval_hits_below_and_is_cofinal
      oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, ?_⟩
  dsimp only
  intro A hAM hAsub hAfix hAne hge
  obtain ⟨α₀, hα₀A⟩ : ∃ x, x ∈ A := Classical.byContradiction fun h =>
    hAne (ext fun x => ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩)
  obtain ⟨⟨β₀, hβ₀ρ, hβ₀A⟩, _⟩ := hthm3 A hAM hAsub hAfix ⟨α₀, hα₀A, hge α₀ hα₀A⟩
  exact mem_not_self β₀ (hge β₀ hβ₀A β₀ hβ₀ρ)

end OneExtendibleTRSigmaOClubAndSubsetDichotomyCliff

/-! ## Section 7: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_sigmaO_has_disjoint_clubs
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
        let C_even := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = ∅ ∧ x = ρ n)
        let C_odd := sep σ_O (fun x => ∃ n, n ∈ omega V ∧ app parityFn n = succ ∅ ∧ x = ρ n)
        IsClubIn σ_O C_even ∧
        IsClubIn σ_O C_odd ∧
        (∀ x, x ∈ C_even → x ∈ C_odd → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_sigmaO_has_disjoint_clubs oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_proper_club_filter_on_sigmaO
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
        ∀ F : V,
          (∅ : V) ∉ F →
          (∀ X Y, X ∈ F → Y ∈ F → sep σ_O (fun x => x ∈ X ∧ x ∈ Y) ∈ F) →
          (∀ C, IsClubIn σ_O C → C ∈ F) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_proper_club_filter_on_sigmaO oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subset_of_sigmaO_sup_dichotomy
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
        ∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A →
          Ord (un A) ∧ un A ⊆ σ_O ∧ app r₀ (un A) = un A ∧
          (un A ∈ ρ ∅ ∨ un A = σ_O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subset_of_sigmaO_sup_dichotomy oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_subset_hitting_interval_hits_below_and_is_cofinal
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
        ∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A →
          (∃ α₀, α₀ ∈ A ∧ ρ ∅ ⊆ α₀) →
          (∃ β₀, β₀ ∈ ρ ∅ ∧ β₀ ∈ A) ∧ un A = σ_O :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_subset_hitting_interval_hits_below_and_is_cofinal
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_nonempty_r0_fixed_subset_of_interval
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
        ∀ A, A ∈ vRank H → A ⊆ σ_O → app r₀ A = A →
          A ≠ ∅ →
          (∀ α, α ∈ A → ρ ∅ ⊆ α) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_nonempty_r0_fixed_subset_of_interval
      oκ oH ep cp hq cqc hcκ

end
end Bk
