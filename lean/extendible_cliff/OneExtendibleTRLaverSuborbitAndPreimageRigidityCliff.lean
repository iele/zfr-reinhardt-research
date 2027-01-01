import OneExtendibleTRLaverFixedTargetAndNoOmegaSurjectionCliff

/-!
# Pure-`ZF` Wave 111: Single `1-ext(κ, H, p)` Witness `r₀`-Fixed Orbit Equivariance,
# Pointwise-Fixed Target Collapse, Parameterized Preimage/Postimage 0–1 Law,
# `k`-Step Binary Shift-Indiscernibility, & `k`-Shift Endomorphism Rigidity Cliff!
(`Wave 111 Gen-221`, `Track XLIX`)

62nd `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRLaverSuborbitAndPreimageRigidityCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`σ_ω := sigmaOPlusOmega σ_O`, `σ_sq := sigmaOPlusOmegaSq σ_O`,
`eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))`,
`dSeq := iterOrdSeq r₀ δstar`,
`LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))`, and
`MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_fn_orbit_image_is_r0_shift_orbit`** (Theorem 1):
   For ANY `r₀`-fixed function `f ∈ vRank H`, prove `app r₀ (app f (seq n)) = app f (seq (succ n))`
   for all `n ∈ omega V` simultaneously across all four Laver orbits (`eSeq, dSeq, LSeq, MSeq`).
2. **`no_1extendible_intI3_with_r0_fixed_fn_into_pointwise_fixed_set_separating_laver_orbit`**
   (Theorem 2, `⊢ False`):
   For ANY set `C ∈ vRank H` whose elements are pointwise `r₀`-fixed (`∀ y ∈ C, app r₀ y = y`),
   refute any `r₀`-fixed function `f ∈ vRank H` mapping `seq ∅` into `C` while separating two
   elements `seq m, seq n` (`app f (seq m) ≠ app f (seq n)`) on any of the four Laver orbits.
3. **`oneExtendible_intI3_r0_fixed_rel_fixed_param_preimage_postimage_zero_one_law`** (Theorem 3):
   For ANY `r₀`-fixed binary relation `R ∈ vRank H` and ANY `r₀`-fixed parameter `a ∈ vRank H`
   (`app r₀ a = a`), prove BOTH `op (seq n) a ∈ R ↔ op (seq ∅) a ∈ R` AND
   `op a (seq n) ∈ R ↔ op a (seq ∅) ∈ R` for all `n ∈ omega V`, simultaneously across all four
   Laver orbits (`eSeq, dSeq, LSeq, MSeq`).
4. **`no_1extendible_intI3_with_r0_fixed_rel_and_fixed_param_splitting_laver_orbit`**
   (Theorem 4, `⊢ False`):
   Refutes any `r₀`-fixed binary relation `R ∈ vRank H` and `r₀`-fixed parameter `a ∈ vRank H`
   that splits any of the four Laver orbits on either side (left or right).
5. **`oneExtendible_intI3_laver_orbit_k_step_shift_indiscernibility`** (Theorem 5):
   For ANY `k : Nat`, using `iterSucc k` (`n + k` on `omega V`), prove `k`-step binary
   shift-indiscernibility `op (seq n) (seq (iterSucc k n)) ∈ R ↔ op (seq ∅) (seq (iterSucc k ∅)) ∈ R`
   for every `r₀`-fixed binary relation `R ∈ vRank H` across all four Laver orbits.
6. **`no_1extendible_intI3_with_r0_fixed_endo_k_shift_deviating_on_laver_orbit`**
   (Theorem 6, `⊢ False`):
   For ANY `r₀`-fixed endomorphism `f ∈ vRank H` and `k : Nat` with
   `app f (seq ∅) = seq (iterSucc k ∅)`, prove `app f (seq n) = seq (iterSucc k n)` for all
   `n ∈ omega V`, and refute any deviation `app f (seq n) ≠ seq (iterSucc k n)` on any of the
   four Laver orbits (`eSeq, dSeq, LSeq, MSeq`).
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRLaverSuborbitAndPreimageRigidityCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Iterated Successor Helper -/

/-- `iterSucc k n` computes `n + k` inside `omega V`. -/
private def iterSucc221 : Nat → V → V
  | 0, x => x
  | k + 1, x => succ (iterSucc221 k x)

private theorem iterSucc221_mem_omega (k : Nat) {n : V} (hn : n ∈ omega V) :
    iterSucc221 k n ∈ omega V := by
  induction k with
  | zero => exact hn
  | succ k ih => exact succ_mem_omega ih

private theorem iterSucc221_succ (k : Nat) (n : V) :
    iterSucc221 k (succ n) = succ (iterSucc221 k n) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterSucc221, ih]

private theorem iterSucc221_definable (k : Nat) :
    T₁ (fun x : V => iterSucc221 k x) := by
  induction k with
  | zero => exact fun dx => dx
  | succ k ih =>
    have hs : T₁ (succ (V := V)) := by definable
    exact fun {_ _} dx => hs (ih dx)

/-! ## Section 1: Elementary-Embedding Helpers over `vRank H` -/


private theorem isVM_tr221 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_221 {p : V → V → Prop}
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

private theorem up_emb2_221 {p : V → V → V → Prop}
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

private theorem up_emb3_221 {p : V → V → V → V → Prop}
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

private theorem elem_fixes_empty_221 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_221 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_221 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_221 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_221 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_221 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_221 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_221 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_221 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_221 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_221 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr221 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_221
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

private theorem elem_inj_221 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (heq : app r x = app r y) : x = y :=
  (up_emb2_221 (p := fun _ a b => a = b) (UP.eq UT.last.old .last) cH er hx hy).mpr heq

private theorem elem_app_eq_221 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_221 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem isVM_tr221 UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_221 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem isVM_tr221 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_op_mem_iff_221 {H r x y f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hf : f ∈ vRank H) :
    op x y ∈ f ↔ op (app r x) (app r y) ∈ app r f :=
  up_emb3_221 (p := fun _ x' y' f' => op x' y' ∈ f')
    (UP.opMem isVM_tr221 UT.last.old.old UT.last.old .last) cH er hx hy hf

private theorem elem_preserves_op_eq_221 {H r a b : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (ha : a ∈ vRank H) (hb : b ∈ vRank H) (hop : op a b ∈ vRank H) :
    app r (op a b) = op (app r a) (app r b) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔
        (∀ w, w ∈ M → (w ∈ z ↔ w = i.1.1.2)) ∨
        (∀ w, w ∈ M → (w ∈ z ↔ w = i.1.1.2 ∨ w = i.1.2)))) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or
        (UP.all (UP.iff (UP.mem .last UT.last.old) (UP.eq .last UT.last.old.old.old.old)))
        (UP.all (UP.iff (UP.mem .last UT.last.old)
          (UP.or (UP.eq .last UT.last.old.old.old.old) (UP.eq .last UT.last.old.old.old))))))
  have hsrc : ∀ z, z ∈ vRank H → (z ∈ op a b ↔
      (∀ w, w ∈ vRank H → (w ∈ z ↔ w = a)) ∨
      (∀ w, w ∈ vRank H → (w ∈ z ↔ w = a ∨ w = b))) := by
    intro z hz
    constructor
    · intro hzm
      rcases mem_up.mp hzm with rfl | rfl
      · exact Or.inl fun w _ => mem_up.trans (by simp)
      · exact Or.inr fun w _ => mem_up
    · rintro (h1 | h2)
      · have hzeq : z = up a a := ext fun w =>
          ⟨fun hw => mem_up.mpr (Or.inl ((h1 w (hTH _ hz w hw)).mp hw)),
           fun hw => by
             rcases mem_up.mp hw with hw' | hw' <;> exact (h1 w (hw' ▸ ha)).mpr hw'⟩
        exact hzeq ▸ mem_up.mpr (Or.inl rfl)
      · have hzeq : z = up a b := ext fun w =>
          ⟨fun hw => mem_up.mpr ((h2 w (hTH _ hz w hw)).mp hw),
           fun hw => by
             rcases mem_up.mp hw with hw' | hw'
             · exact (h2 w (hw' ▸ ha)).mpr (Or.inl hw')
             · exact (h2 w (hw' ▸ hb)).mpr (Or.inr hw')⟩
        exact hzeq ▸ mem_up.mpr (Or.inr rfl)
  have htgt := (up_emb3_221
    (p := fun M a' b' p' => ∀ z, z ∈ M → (z ∈ p' ↔
      (∀ w, w ∈ M → (w ∈ z ↔ w = a')) ∨
      (∀ w, w ∈ M → (w ∈ z ↔ w = a' ∨ w = b'))))
    dp cH er ha hb hop).mp hsrc
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  have hra : app r a ∈ vRank H := er.1.app ha
  have hrb : app r b ∈ vRank H := er.1.app hb
  have hrop : app r (op a b) ∈ vRank H := er.1.app hop
  have hu1 : up (app r a) (app r a) ∈ vRank H := hcl.2.1 hra hra
  have hu2 : up (app r a) (app r b) ∈ vRank H := hcl.2.1 hra hrb
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · rcases (htgt z (hTH _ hrop z hz)).mp hz with h1 | h2
    · have hzeq : z = up (app r a) (app r a) := ext fun w =>
        ⟨fun hw => mem_up.mpr (Or.inl ((h1 w (hTH _ (hTH _ hrop z hz) w hw)).mp hw)),
         fun hw => by
           rcases mem_up.mp hw with hw' | hw' <;> exact (h1 w (hw' ▸ hra)).mpr hw'⟩
      exact hzeq ▸ mem_up.mpr (Or.inl rfl)
    · have hzeq : z = up (app r a) (app r b) := ext fun w =>
        ⟨fun hw => mem_up.mpr ((h2 w (hTH _ (hTH _ hrop z hz) w hw)).mp hw),
         fun hw => by
           rcases mem_up.mp hw with hw' | hw'
           · exact (h2 w (hw' ▸ hra)).mpr (Or.inl hw')
           · exact (h2 w (hw' ▸ hrb)).mpr (Or.inr hw')⟩
      exact hzeq ▸ mem_up.mpr (Or.inr rfl)
  · rcases mem_up.mp hz with rfl | rfl
    · exact (htgt _ hu1).mpr (Or.inl fun w _ => mem_up.trans (by simp))
    · exact (htgt _ hu2).mpr (Or.inr fun w _ => mem_up)

private theorem elem_app_mem_vRank_of_mem_221 {H f x y : V} (cH : ClosedRank H)
    (hf : f ∈ vRank H) (hmem : op x y ∈ f) : y ∈ vRank H := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hopM : op x y ∈ vRank H := hTH _ hf _ hmem
  have hpM : up x y ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  exact hTH _ hpM _ (mem_up.mpr (Or.inr rfl))

private theorem op_mem_vRank_221 {H a b : V} (cH : ClosedRank H)
    (ha : a ∈ vRank H) (hb : b ∈ vRank H) : op a b ∈ vRank H := by
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  exact hcl.2.1 (hcl.2.1 ha ha) (hcl.2.1 ha hb)

private theorem elementary_restrict_fixed_rank_221 {H r lam : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (olam : Ord lam) (hlamH : lam ∈ H) (hfix : app r lam = lam) :
    let r' := graph (vRank lam) (app r)
    IsFun r' (vRank lam) (vRank lam) ∧
    (∀ x, x ∈ vRank lam → app r' x = app r x) ∧
    app r (vRank lam) = vRank lam := by
  intro r'
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hM : TransSet (vRank H) := trans_vRank cH.ord
  have hlamM : lam ∈ vRank H := ord_mem_vRank cH.ord hlamH
  have hVlamM : vRank lam ∈ vRank H := vRank_mem_vRank cH.ord hlamH
  have hr_Vlam : app r (vRank lam) = vRank lam := by
    have h1 := (up_emb2_221 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
      ((isVRankM_iff hMH olam hlamM hVlamM).mpr rfl)
    rw [hfix] at h1
    exact (isVRankM_iff hMH olam (hfix ▸ er.1.app hlamM) (er.1.app hVlamM)).mp h1
  have hr'_fun : IsFun r' (vRank lam) (vRank lam) := by
    refine isFun_graph (by definable) fun x hx => ?_
    have hxM : x ∈ vRank H := hM _ hVlamM x hx
    have hmem : app r x ∈ app r (vRank lam) := (er.toElemEmb.preserves hxM hVlamM).mp hx
    rwa [hr_Vlam] at hmem
  exact ⟨hr'_fun, fun _ hx => app_graph (by definable) hx, hr_Vlam⟩

/-! ## Section 2: `σ_O`, `σ_ω`, `σ_sq` Closure & Non-Triviality of Laver Orbits -/

private theorem sigmaO_props_221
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
    (∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n)) := by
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
    have h := elem_app_eq_221 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
        have h0f : app r₀ ∅ = ∅ := elem_fixes_empty_221 cH er₀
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
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_221 cH er₀
  have hσ_fix : app r₀ σ_O = σ_O := by
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ β, β ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
      UP.ball isVM_tr221 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr221 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd_src : ∀ β, β ∈ σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) ρ ∧ β ∈ y := by
      intro β hβ
      obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      exact ⟨n, hTH _ hwM _ hn, hn, ρ n, hTH _ hσVH _ (hρ_mem_σ n hn),
        hgρ_fun.op_mem.mpr ⟨hn, (app_graph dρ hn).symm⟩, hβn⟩
    have hfwd := (up_emb3_221
      (p := fun M w' g' σ' => ∀ β, β ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
      dpFwd cH er₀ hwM hgρM hσVH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) ρ) → z = app r₀ (ρ n) := by
        have h := (up_emb3_221
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          (UP.all (UP.imp (UP.opMem isVM_tr221 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))) cH er₀ hgρM hnM hρnM).mp
          (fun z _ hz => (hgρ_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_221 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff β).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hβy⟩
    · obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun γ hγ => (hσ_iff γ).mpr ⟨n, hn, hγ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_221 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      have hβ_lt : β ∈ ρ (succ n) :=
        (hρ_ord (succ n) (succ_mem_omega hn)).1 _ (hasc n hn) _ hβn
      exact hsub_r β hβ_lt
  exact ⟨oσ, hσH, ⟨oσ, h0_mem_σ, hsucc_mem_σ⟩, hσ_fix, hρ_mem_σ, hρ_shift⟩

private theorem sigmaOPlusOmega_def_221 : T₁ (sigmaOPlusOmega (V := V)) := by
  unfold sigmaOPlusOmega; definable

private theorem sigmaOPlusOmega_props_221 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmega α) ∧
    IsLimitOrd (sigmaOPlusOmega α) ∧
    α ∈ sigmaOPlusOmega α ∧
    (∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α succ) n) := by
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact ih.succ)
  have hiff : ∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app seq n := fun x => by
    unfold sigmaOPlusOmega
    constructor
    · intro hx
      obtain ⟨s, hs', hxs⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hs'
      exact ⟨n, hn, hxs⟩
    · rintro ⟨n, hn, hxn⟩
      exact mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hxn⟩
  have hord : Ord (sigmaOPlusOmega α) := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hiff y).mpr ⟨n, hn, (hord_n n hn).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hord_n n hn).2 x hxn a ha b hb
  have hα_mem : α ∈ sigmaOPlusOmega α :=
    (hiff α).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, by
      rw [hs ∅ empty_mem_omega, h0]; exact self_mem_succ α⟩
  have h0_mem : (∅ : V) ∈ sigmaOPlusOmega α := by
    rcases oα.trichotomy (ord_omega.mem empty_mem_omega) with h | h | h
    · exact (not_mem_empty _ h).elim
    · exact h ▸ hα_mem
    · exact hord.1 α hα_mem ∅ h
  have hsucc_mem : ∀ x, x ∈ sigmaOPlusOmega α → succ x ∈ sigmaOPlusOmega α := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
    have hsn := succ_mem_omega hn
    have hsub : succ x ⊆ app seq n := fun z hz => by
      rcases mem_succ.mp hz with hz' | rfl
      · exact (hord_n n hn).1 x hxn z hz'
      · exact hxn
    have hlt : succ x ∈ app seq (succ n) := by
      rw [hs n hn]
      rcases ((hord_n n hn).mem hxn).succ.trichotomy (hord_n n hn) with h | h | h
      · exact mem_succ.mpr (Or.inl h)
      · exact mem_succ.mpr (Or.inr h)
      · exact (mem_not_self _ (hsub _ h)).elim
    exact (hiff (succ x)).mpr ⟨succ n, hsn, hlt⟩
  exact ⟨hord, ⟨hord, h0_mem, hsucc_mem⟩, hα_mem, hiff⟩

private theorem sigmaOPlusOmegaSq_props_221 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmegaSq α) ∧
    IsLimitOrd (sigmaOPlusOmegaSq α) ∧
    α ∈ sigmaOPlusOmegaSq α ∧
    sigmaOPlusOmega α ∈ sigmaOPlusOmegaSq α ∧
    (∀ x, x ∈ sigmaOPlusOmegaSq α ↔
      ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α sigmaOPlusOmega) n) := by
  let seq := omegaRec α sigmaOPlusOmega
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_221
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact (sigmaOPlusOmega_props_221 ih).1)
  have hiff : ∀ x, x ∈ sigmaOPlusOmegaSq α ↔ ∃ n, n ∈ omega V ∧ x ∈ app seq n := fun x => by
    unfold sigmaOPlusOmegaSq
    constructor
    · intro hx
      obtain ⟨s, hs', hxs⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hs'
      exact ⟨n, hn, hxs⟩
    · rintro ⟨n, hn, hxn⟩
      exact mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hxn⟩
  have hord : Ord (sigmaOPlusOmegaSq α) := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hiff y).mpr ⟨n, hn, (hord_n n hn).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hord_n n hn).2 x hxn a ha b hb
  have h1 : app seq (succ ∅) = sigmaOPlusOmega α := by
    rw [hs ∅ empty_mem_omega, h0]
  have hα_mem : α ∈ sigmaOPlusOmegaSq α :=
    (hiff α).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, by
      rw [h1]; exact (sigmaOPlusOmega_props_221 oα).2.2.1⟩
  have hSO_mem : sigmaOPlusOmega α ∈ sigmaOPlusOmegaSq α :=
    (hiff (sigmaOPlusOmega α)).mpr
      ⟨succ (succ ∅), succ_mem_omega (succ_mem_omega empty_mem_omega), by
        rw [hs (succ ∅) (succ_mem_omega empty_mem_omega), h1]
        exact (sigmaOPlusOmega_props_221 (sigmaOPlusOmega_props_221 oα).1).2.2.1⟩
  have h0_mem : (∅ : V) ∈ sigmaOPlusOmegaSq α :=
    hord.1 (sigmaOPlusOmega α) hSO_mem ∅ (sigmaOPlusOmega_props_221 oα).2.1.2.1
  have hsucc_mem : ∀ x, x ∈ sigmaOPlusOmegaSq α → succ x ∈ sigmaOPlusOmegaSq α := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
    have hsn := succ_mem_omega hn
    have o_sn := hord_n n hn
    have ⟨o_ssn, hlim_ssn, h_in_ssn, _⟩ := sigmaOPlusOmega_props_221 o_sn
    exact (hiff (succ x)).mpr ⟨succ n, hsn, by
      rw [hs n hn]; exact hlim_ssn.2.2 x (o_ssn.1 _ h_in_ssn x hxn)⟩
  exact ⟨hord, ⟨hord, h0_mem, hsucc_mem⟩, hα_mem, hSO_mem, hiff⟩

private theorem op_mem_vRank_of_limit_221 {lam a b : V}
    (olam : Ord lam) (hlim : IsLimitOrd lam)
    (ha : a ∈ vRank lam) (hb : b ∈ vRank lam) :
    op a b ∈ vRank lam := by
  have hmem_lim : ∀ x, x ∈ vRank lam → ∃ α, α ∈ lam ∧ x ∈ vRank α := fun x hx => by
    rw [vRank_eq olam] at hx
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
    obtain ⟨α, hα, rfl⟩ := (mem_repl (by definable)).mp hy
    exact ⟨succ α, hlim.2.2 α hα, by rwa [vRank_succ (olam.mem hα)]⟩
  obtain ⟨α, hα, haα⟩ := hmem_lim a ha
  obtain ⟨β, hβ, hbβ⟩ := hmem_lim b hb
  have oα : Ord α := olam.mem hα
  have oβ : Ord β := olam.mem hβ
  have hex : ∃ γ, γ ∈ lam ∧ a ∈ vRank γ ∧ b ∈ vRank γ := by
    rcases oα.trichotomy oβ with hlt | heq | hgt
    · exact ⟨β, hβ, vRank_mono_mem oβ hlt a haα, hbβ⟩
    · exact ⟨α, hα, haα, heq ▸ hbβ⟩
    · exact ⟨α, hα, haα, vRank_mono_mem oα hgt b hbβ⟩
  obtain ⟨γ, hγ, haγ, hbγ⟩ := hex
  have oγ : Ord γ := olam.mem hγ
  have hsγ : succ γ ∈ lam := hlim.2.2 γ hγ
  have hssγ : succ (succ γ) ∈ lam := hlim.2.2 (succ γ) hsγ
  have hsa_mem : up a a ∈ vRank (succ γ) := by
    rw [vRank_succ oγ]
    exact mem_pow.mpr fun z hz => by rcases mem_up.mp hz with rfl | rfl <;> exact haγ
  have hpab_mem : up a b ∈ vRank (succ γ) := by
    rw [vRank_succ oγ]
    exact mem_pow.mpr fun z hz => by rcases mem_up.mp hz with rfl | rfl; exact haγ; exact hbγ
  have hop_mem : op a b ∈ vRank (succ (succ γ)) := by
    rw [vRank_succ oγ.succ]
    exact mem_pow.mpr fun z hz => by rcases mem_up.mp hz with rfl | rfl; exact hsa_mem; exact hpab_mem
  exact vRank_mono_mem olam hssγ _ hop_mem

private theorem fun_mem_vRank_succ_of_limit_221 {α f : V}
    (oα : Ord α) (hlim : IsLimitOrd α) (hf : IsFun f (vRank α) (vRank α)) :
    f ∈ vRank (succ α) := by
  rw [vRank_succ oα]
  refine mem_pow.mpr fun z hz => ?_
  rw [hf.1] at hz
  obtain ⟨a, ha, rfl⟩ := (mem_graph (by definable)).mp hz
  exact op_mem_vRank_of_limit_221 oα hlim ha (hf.app ha)

private theorem oneExtendible_src_closed_plus_omega_221 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ κ → sigmaOPlusOmega α ∈ κ := by
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hω_κ : omega V ∈ κ := cκ.omega_mem
  have hω_VK : omega V ∈ vRank (succ κ) :=
    ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hω_κ)
  have hκ_VK : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hMK : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  intro α hακ
  have oα : Ord α := oκ.mem hακ
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hmem_κ : ∀ n, n ∈ omega V → app seq n ∈ κ :=
    omega_induction (fun n => app seq n ∈ κ) (by definable)
      (by rw [h0]; exact hακ)
      (fun n hn ih => by rw [hs n hn]; exact cκ.limit _ ih)
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_221 oα
  have hsub_κ : sigmaOPlusOmega α ⊆ κ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oκ.1 _ (hmem_κ n hn) x hxn
  rcases oSO.trichotomy oκ with hlt | heq | hgt
  · exact hlt
  · exfalso
    let s := graph (omega V) (app seq)
    have hs_sub : s ⊆ vRank κ := fun z hz => by
      obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
      exact op_mem_vRank_of_limit_221 oκ ⟨oκ, oκ.mem_trans hω_κ empty_mem_omega, cκ.limit⟩
        (ord_mem_vRank oκ (oκ.mem_trans hω_κ hn))
        (ord_mem_vRank oκ (hmem_κ n hn))
    have hs_VK : s ∈ vRank (succ κ) := by rw [vRank_succ oκ]; exact mem_pow.mpr hs_sub
    have hcov : ∀ x, x ∈ κ → ∃ n, n ∈ vRank (succ κ) ∧ n ∈ omega V ∧
        ∃ y, y ∈ vRank (succ κ) ∧ op n y ∈ s ∧ x ∈ y := by
      intro x hx
      rw [← heq] at hx
      obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
      have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
      have hyVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
      exact ⟨n, hnVK, hn, app seq n, hyVK,
        (isFun_graph (by definable) hmem_κ).op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hxn⟩
    have dpCov : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ x, x ∈ i.1.1.2 → ∃ n, n ∈ M ∧ n ∈ i.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.2 ∧ x ∈ y) :=
      UP.ball isVM_tr221 UT.last.old.old
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr221 UT.last.old .last UT.last.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    let v3 : (Ctx.nil V).more.more.more.I → Fin 3 → V := fun i k =>
      match k with | ⟨0, _⟩ => i.1.1.2 | ⟨1, _⟩ => i.1.2 | ⟨2, _⟩ => i.2
    have hn3 : NamesU (Γ := (Ctx.nil V).more.more.more) v3 := by
      constructor
      rintro _ (rfl | ⟨_, h1, rfl⟩)
      · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
      · rcases h1 with rfl | ⟨_, h2, rfl⟩
        · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
        · rcases h2 with rfl | ⟨_, h3, _⟩
          · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
          · exact h3.elim
    obtain ⟨φ, hφ⟩ := dpCov.compile hn3
    have h3cov := ep.2 φ (v3 ((((), κ), omega V), s)) (fun k =>
      match k with | ⟨0, _⟩ => hκ_VK | ⟨1, _⟩ => hω_VK | ⟨2, _⟩ => hs_VK)
    have hfun_cov : (fun k => app p (v3 ((((), κ), omega V), s) k)) =
        v3 ((((), app p κ), app p (omega V)), app p s) := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [hfun_cov] at h3cov
    have hres := ((hφ _ hMK ((((), κ), omega V), s)
      ((((InM.nil _ ()).more hκ_VK).more hω_VK).more hs_VK)).symm.trans
      (h3cov.trans
      (hφ _ hMH ((((), app p κ), app p (omega V)), app p s)
        ((((InM.nil _ ()).more (ep.1.app hκ_VK)).more (ep.1.app hω_VK)).more (ep.1.app hs_VK))))).mp hcov
    have hpω : app p (omega V) = omega V := cp.2.2 (omega V) hω_κ
    rw [hpκ, hpω] at hres
    obtain ⟨n, _, hn, y, hyVH, hony, hκy⟩ := hres κ (OneExtendible.props oκ oH ep cp).2.1
    have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
    have hρnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
    have huniq : ∀ z, z ∈ vRank (succ H) → op n z ∈ app p s → z = app p (app seq n) := by
      have dpU : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
        UP.all (UP.imp (UP.opMem isVM_tr221 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      obtain ⟨φU, hφU⟩ := dpU.compile hn3
      have h3U := ep.2 φU (v3 ((((), s), n), app seq n)) (fun k =>
        match k with | ⟨0, _⟩ => hs_VK | ⟨1, _⟩ => hnVK | ⟨2, _⟩ => hρnVK)
      have hfun_U : (fun k => app p (v3 ((((), s), n), app seq n) k)) =
          v3 ((((), app p s), app p n), app p (app seq n)) := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hfun_U] at h3U
      have h := ((hφU _ hMK ((((), s), n), app seq n)
        ((((InM.nil _ ()).more hs_VK).more hnVK).more hρnVK)).symm.trans
        (h3U.trans
        (hφU _ hMH ((((), app p s), app p n), app p (app seq n))
          ((((InM.nil _ ()).more (ep.1.app hs_VK)).more (ep.1.app hnVK)).more (ep.1.app hρnVK))))).mp
        (fun z _ hz => ((isFun_graph (by definable) hmem_κ).op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rw [cp.2.2 n (oκ.mem_trans hω_κ hn)] at h
      exact h
    have hyeq : y = app seq n := (huniq y hyVH hony).trans (cp.2.2 (app seq n) (hmem_κ n hn))
    rw [hyeq] at hκy
    exact mem_not_self _ (oκ.1 _ (hmem_κ n hn) _ hκy)
  · exact (mem_not_self _ (hsub_κ _ hgt)).elim

private theorem oneExtendible_target_closed_plus_omega_221 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ H → sigmaOPlusOmega α ∈ H := by
  have hκ_cl := oneExtendible_src_closed_plus_omega_221 oκ oH ep cp
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hTH : TransSet (vRank (succ H)) := trans_vRank oH.succ
  have hκ_VK : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hMK : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hsrc : ∀ α, α ∈ κ → ∃ μ, μ ∈ vRank (succ κ) ∧ μ ∈ κ ∧
      IsOrdM (vRank (succ κ)) μ ∧ α ∈ μ ∧
      ∀ β, β ∈ μ → ∃ sβ, sβ ∈ vRank (succ κ) ∧ sβ ∈ μ ∧
        ∀ z, z ∈ vRank (succ κ) → (z ∈ sβ ↔ z ∈ β ∨ z = β) := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    have ⟨oSO, hlimSO, hαSO, _⟩ := sigmaOPlusOmega_props_221 oα
    have hSOκ : sigmaOPlusOmega α ∈ κ := hκ_cl α hακ
    have hSO_VK : sigmaOPlusOmega α ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hSOκ)
    refine ⟨sigmaOPlusOmega α, hSO_VK, hSOκ,
      (isOrdM_iff (trans_vRank oκ.succ) hSO_VK).mpr oSO, hαSO, ?_⟩
    intro β hβ
    have hsβ : succ β ∈ sigmaOPlusOmega α := hlimSO.2.2 β hβ
    have hsβ_VK : succ β ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.1 _ hSOκ _ hsβ))
    exact ⟨succ β, hsβ_VK, hsβ, fun _ _ => mem_succ⟩
  have dpLim : UP IsVModel (Ctx.nil V).more
      (fun M i => ∀ α, α ∈ i.2 → ∃ μ, μ ∈ M ∧ μ ∈ i.2 ∧
        IsOrdM M μ ∧ α ∈ μ ∧
        ∀ β, β ∈ μ → ∃ sβ, sβ ∈ M ∧ sβ ∈ μ ∧
          ∀ z, z ∈ M → (z ∈ sβ ↔ z ∈ β ∨ z = β)) :=
    UP.ball isVM_tr221 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.isOrdM .last)
          (UP.and (UP.mem UT.last.old .last)
            (UP.ball isVM_tr221 .last
              (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                (UP.all (UP.iff (UP.mem .last UT.last.old)
                  (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))))))))))
  let v1 : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn1 : NamesU (Γ := (Ctx.nil V).more) v1 := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φL, hφL⟩ := dpLim.compile hn1
  have htgt := ((hφL _ hMK ((), κ) ((InM.nil _ ()).more hκ_VK)).symm.trans
    ((ep.2 φL (fun _ => κ) (fun _ => hκ_VK)).trans
    (hφL _ hMH ((), app p κ) ((InM.nil _ ()).more (ep.1.app hκ_VK))))).mp hsrc
  rw [hpκ] at htgt
  intro α hαH
  have oα : Ord α := oH.mem hαH
  obtain ⟨μ, hμVH, hμH, hordM_μ, hαμ, hsucc_μ⟩ := htgt α hαH
  have oμ : Ord μ := (isOrdM_iff hTH hμVH).mp hordM_μ
  have hsucc_real : ∀ β, β ∈ μ → succ β ∈ μ := fun β hβ => by
    obtain ⟨sβ, hsβVH, hsβμ, heq⟩ := hsucc_μ β hβ
    have hsβ_eq : sβ = succ β := ext fun z =>
      ⟨fun hz => mem_succ.mpr ((heq z (hTH _ hsβVH z hz)).mp hz),
       fun hz => (heq z (by
         rcases mem_succ.mp hz with h' | rfl
         · exact hTH _ (hTH _ hμVH β hβ) z h'
         · exact hTH _ hμVH z hβ)).mpr (mem_succ.mp hz)⟩
    rwa [← hsβ_eq]
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hmem_μ : ∀ n, n ∈ omega V → app seq n ∈ μ :=
    omega_induction (fun n => app seq n ∈ μ) (by definable)
      (by rw [h0]; exact hαμ)
      (fun n hn ih => by rw [hs n hn]; exact hsucc_real _ ih)
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_221 oα
  have hsub_μ : sigmaOPlusOmega α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oμ.1 _ (hmem_μ n hn) x hxn
  rcases oSO.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 _ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

private theorem oneExtendible_target_closed_plus_omega_sq_221 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H := by
  have hκ_cl_ω := oneExtendible_src_closed_plus_omega_221 oκ oH ep cp
  have hH_cl_ω := oneExtendible_target_closed_plus_omega_221 oκ oH ep cp
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_221
  have hTH : TransSet (vRank (succ H)) := trans_vRank oH.succ
  have hω_κ : omega V ∈ κ := cκ.omega_mem
  have hω_VK : omega V ∈ vRank (succ κ) :=
    ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hω_κ)
  have hκ_VK : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hMK : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκ_cl_sq : ∀ α, α ∈ κ → sigmaOPlusOmegaSq α ∈ κ := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    let seq := omegaRec α sigmaOPlusOmega
    have h0 : app seq ∅ = α := omegaRec_zero dSO
    have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
      fun n hn => omegaRec_succ dSO hn
    have hmem_κ : ∀ n, n ∈ omega V → app seq n ∈ κ :=
      omega_induction (fun n => app seq n ∈ κ) (by definable)
        (by rw [h0]; exact hακ)
        (fun n hn ih => by rw [hs n hn]; exact hκ_cl_ω _ ih)
    have ⟨oSq, _, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_221 oα
    have hsub_κ : sigmaOPlusOmegaSq α ⊆ κ := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
      exact oκ.1 _ (hmem_κ n hn) x hxn
    rcases oSq.trichotomy oκ with hlt | heq | hgt
    · exact hlt
    · exfalso
      let s := graph (omega V) (app seq)
      have hs_sub : s ⊆ vRank κ := fun z hz => by
        obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
        exact op_mem_vRank_of_limit_221 oκ ⟨oκ, oκ.mem_trans hω_κ empty_mem_omega, cκ.limit⟩
          (ord_mem_vRank oκ (oκ.mem_trans hω_κ hn))
          (ord_mem_vRank oκ (hmem_κ n hn))
      have hs_VK : s ∈ vRank (succ κ) := by rw [vRank_succ oκ]; exact mem_pow.mpr hs_sub
      have hcov : ∀ x, x ∈ κ → ∃ n, n ∈ vRank (succ κ) ∧ n ∈ omega V ∧
          ∃ y, y ∈ vRank (succ κ) ∧ op n y ∈ s ∧ x ∈ y := by
        intro x hx
        rw [← heq] at hx
        obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
        have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
        have hyVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
        exact ⟨n, hnVK, hn, app seq n, hyVK,
          (isFun_graph (by definable) hmem_κ).op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hxn⟩
      have dpCov : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ x, x ∈ i.1.1.2 → ∃ n, n ∈ M ∧ n ∈ i.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.2 ∧ x ∈ y) :=
        UP.ball isVM_tr221 UT.last.old.old
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
            (UP.ex (UP.and (UP.opMem isVM_tr221 UT.last.old .last UT.last.old.old.old)
              (UP.mem UT.last.old.old .last)))))
      let v3 : (Ctx.nil V).more.more.more.I → Fin 3 → V := fun i k =>
        match k with | ⟨0, _⟩ => i.1.1.2 | ⟨1, _⟩ => i.1.2 | ⟨2, _⟩ => i.2
      have hn3 : NamesU (Γ := (Ctx.nil V).more.more.more) v3 := by
        constructor
        rintro _ (rfl | ⟨_, h1, rfl⟩)
        · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
        · rcases h1 with rfl | ⟨_, h2, rfl⟩
          · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
          · rcases h2 with rfl | ⟨_, h3, _⟩
            · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
            · exact h3.elim
      obtain ⟨φ, hφ⟩ := dpCov.compile hn3
      have h3cov := ep.2 φ (v3 ((((), κ), omega V), s)) (fun k =>
        match k with | ⟨0, _⟩ => hκ_VK | ⟨1, _⟩ => hω_VK | ⟨2, _⟩ => hs_VK)
      have hfun_cov : (fun k => app p (v3 ((((), κ), omega V), s) k)) =
          v3 ((((), app p κ), app p (omega V)), app p s) := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hfun_cov] at h3cov
      have hres := ((hφ _ hMK ((((), κ), omega V), s)
        ((((InM.nil _ ()).more hκ_VK).more hω_VK).more hs_VK)).symm.trans
        (h3cov.trans
        (hφ _ hMH ((((), app p κ), app p (omega V)), app p s)
          ((((InM.nil _ ()).more (ep.1.app hκ_VK)).more (ep.1.app hω_VK)).more (ep.1.app hs_VK))))).mp hcov
      have hpω : app p (omega V) = omega V := cp.2.2 (omega V) hω_κ
      rw [hpκ, hpω] at hres
      obtain ⟨n, _, hn, y, hyVH, hony, hκy⟩ := hres κ (OneExtendible.props oκ oH ep cp).2.1
      have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
      have hρnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
      have huniq : ∀ z, z ∈ vRank (succ H) → op n z ∈ app p s → z = app p (app seq n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr221 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        obtain ⟨φU, hφU⟩ := dpU.compile hn3
        have h3U := ep.2 φU (v3 ((((), s), n), app seq n)) (fun k =>
          match k with | ⟨0, _⟩ => hs_VK | ⟨1, _⟩ => hnVK | ⟨2, _⟩ => hρnVK)
        have hfun_U : (fun k => app p (v3 ((((), s), n), app seq n) k)) =
            v3 ((((), app p s), app p n), app p (app seq n)) := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [hfun_U] at h3U
        have h := ((hφU _ hMK ((((), s), n), app seq n)
          ((((InM.nil _ ()).more hs_VK).more hnVK).more hρnVK)).symm.trans
          (h3U.trans
          (hφU _ hMH ((((), app p s), app p n), app p (app seq n))
            ((((InM.nil _ ()).more (ep.1.app hs_VK)).more (ep.1.app hnVK)).more (ep.1.app hρnVK))))).mp
          (fun z _ hz => ((isFun_graph (by definable) hmem_κ).op_mem.mp hz).2.trans (app_graph (by definable) hn))
        rw [cp.2.2 n (oκ.mem_trans hω_κ hn)] at h
        exact h
      have hyeq : y = app seq n := (huniq y hyVH hony).trans (cp.2.2 (app seq n) (hmem_κ n hn))
      rw [hyeq] at hκy
      exact mem_not_self _ (oκ.1 _ (hmem_κ n hn) _ hκy)
    · exact (mem_not_self _ (hsub_κ _ hgt)).elim
  have hsrc : ∀ α, α ∈ κ → ∃ μ, μ ∈ vRank (succ κ) ∧ μ ∈ κ ∧
      IsOrdM (vRank (succ κ)) μ ∧ α ∈ μ ∧
      ∀ β, β ∈ μ → ∃ ν, ν ∈ vRank (succ κ) ∧ ν ∈ μ ∧
        IsOrdM (vRank (succ κ)) ν ∧ β ∈ ν ∧
        ∀ γ, γ ∈ ν → ∃ sγ, sγ ∈ vRank (succ κ) ∧ sγ ∈ ν ∧
          ∀ z, z ∈ vRank (succ κ) → (z ∈ sγ ↔ z ∈ γ ∨ z = γ) := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    have ⟨oSq, _, hαSq, _, _⟩ := sigmaOPlusOmegaSq_props_221 oα
    have hSqκ : sigmaOPlusOmegaSq α ∈ κ := hκ_cl_sq α hακ
    have hSq_VK : sigmaOPlusOmegaSq α ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hSqκ)
    refine ⟨sigmaOPlusOmegaSq α, hSq_VK, hSqκ,
      (isOrdM_iff (trans_vRank oκ.succ) hSq_VK).mpr oSq, hαSq, ?_⟩
    intro β hβ
    have oβ : Ord β := oSq.mem hβ
    have ⟨oSO, hlimSO, hβSO, _⟩ := sigmaOPlusOmega_props_221 oβ
    have hSO_Sq : sigmaOPlusOmega β ∈ sigmaOPlusOmegaSq α := by
      have ⟨_, _, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_221 oα
      obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
      let seq := omegaRec α sigmaOPlusOmega
      have hs : ∀ k, k ∈ omega V → app seq (succ k) = sigmaOPlusOmega (app seq k) :=
        fun k hk => omegaRec_succ dSO hk
      have o_n : Ord (app seq n) := omega_induction (fun k => Ord (app seq k)) (by definable)
        (by unfold seq; rw [omegaRec_zero dSO]; exact oα)
        (fun k hk ih => by rw [hs k hk]; exact (sigmaOPlusOmega_props_221 ih).1) n hn
      have hsub : sigmaOPlusOmega β ⊆ sigmaOPlusOmega (app seq n) := fun x hx => by
        obtain ⟨k, hk, hxk⟩ := (sigmaOPlusOmega_props_221 oβ).2.2.2 x |>.mp hx
        have hle : ∀ j, j ∈ omega V → app (omegaRec β succ) j ∈ app (omegaRec (app seq n) succ) j :=
          omega_induction (fun j => app (omegaRec β succ) j ∈ app (omegaRec (app seq n) succ) j)
            (by definable)
            (by rw [omegaRec_zero (by definable), omegaRec_zero (by definable)]; exact hβn)
            (fun j hj ih => by
              rw [omegaRec_succ (by definable) hj, omegaRec_succ (by definable) hj]
              have oj : Ord (app (omegaRec (app seq n) succ) j) :=
                omega_induction (fun m => Ord (app (omegaRec (app seq n) succ) m)) (by definable)
                  (by rw [omegaRec_zero (by definable)]; exact o_n)
                  (fun m hm ihm => by rw [omegaRec_succ (by definable) hm]; exact ihm.succ) j hj
              have ob : Ord (app (omegaRec β succ) j) :=
                omega_induction (fun m => Ord (app (omegaRec β succ) m)) (by definable)
                  (by rw [omegaRec_zero (by definable)]; exact oβ)
                  (fun m hm ihm => by rw [omegaRec_succ (by definable) hm]; exact ihm.succ) j hj
              rcases ob.succ.trichotomy oj.succ with h | h | h
              · exact h
              · exfalso
                have hmem_s : app (omegaRec (app seq n) succ) j ∈ succ (app (omegaRec β succ) j) :=
                  h.symm ▸ self_mem_succ _
                rcases mem_succ.mp hmem_s with hlt | heq
                · exact mem_not_self _ (oj.1 _ ih _ hlt)
                · exact mem_not_self _ (heq ▸ ih)
              · exact (mem_not_self _ (ob.succ.1 _ h _ (mem_succ.mpr (Or.inr rfl)) |>
                  fun h' => by
                    rcases mem_succ.mp h' with h'' | heq
                    · exact oj.1 _ ih _ h''
                    · exact heq ▸ ih)).elim)
        exact ((sigmaOPlusOmega_props_221 o_n).2.2.2 x).mpr
          ⟨k, hk, (omega_induction (fun m => Ord (app (omegaRec (app seq n) succ) m)) (by definable)
            (by rw [omegaRec_zero (by definable)]; exact o_n)
            (fun m hm ihm => by rw [omegaRec_succ (by definable) hm]; exact ihm.succ) k hk).1
            _ (hle k hk) x hxk⟩
      have hs1_in : app seq (succ n) ∈ sigmaOPlusOmegaSq α :=
        (hSq_iff _).mpr ⟨succ (succ n), succ_mem_omega (succ_mem_omega hn), by
          rw [hs (succ n) (succ_mem_omega hn)]
          exact (sigmaOPlusOmega_props_221 (by rw [hs n hn]; exact (sigmaOPlusOmega_props_221 o_n).1)).2.2.1⟩
      rw [hs n hn] at hs1_in
      rcases oSO.trichotomy (sigmaOPlusOmega_props_221 o_n).1 with hlt | heq | hgt
      · exact oSq.1 _ hs1_in _ hlt
      · exact heq ▸ hs1_in
      · exact (mem_not_self _ (hsub _ hgt)).elim
    have hSO_VK : sigmaOPlusOmega β ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.1 _ hSqκ _ hSO_Sq))
    refine ⟨sigmaOPlusOmega β, hSO_VK, hSO_Sq,
      (isOrdM_iff (trans_vRank oκ.succ) hSO_VK).mpr oSO, hβSO, ?_⟩
    intro γ hγ
    have hsγ : succ γ ∈ sigmaOPlusOmega β := hlimSO.2.2 γ hγ
    have hsγ_VK : succ γ ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ)
        (oκ.1 _ hSqκ _ (oSq.1 _ hSO_Sq _ hsγ)))
    exact ⟨succ γ, hsγ_VK, hsγ, fun _ _ => mem_succ⟩
  have dpSq : UP IsVModel (Ctx.nil V).more
      (fun M i => ∀ α, α ∈ i.2 → ∃ μ, μ ∈ M ∧ μ ∈ i.2 ∧
        IsOrdM M μ ∧ α ∈ μ ∧
        ∀ β, β ∈ μ → ∃ ν, ν ∈ M ∧ ν ∈ μ ∧
          IsOrdM M ν ∧ β ∈ ν ∧
          ∀ γ, γ ∈ ν → ∃ sγ, sγ ∈ M ∧ sγ ∈ ν ∧
            ∀ z, z ∈ M → (z ∈ sγ ↔ z ∈ γ ∨ z = γ)) :=
    UP.ball isVM_tr221 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.isOrdM .last)
          (UP.and (UP.mem UT.last.old .last)
            (UP.ball isVM_tr221 .last
              (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                (UP.and (UP.isOrdM .last)
                  (UP.and (UP.mem UT.last.old .last)
                    (UP.ball isVM_tr221 .last
                      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                        (UP.all (UP.iff (UP.mem .last UT.last.old)
                          (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old))))))))))))))))
  let v1 : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn1 : NamesU (Γ := (Ctx.nil V).more) v1 := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φS, hφS⟩ := dpSq.compile hn1
  have htgt := ((hφS _ hMK ((), κ) ((InM.nil _ ()).more hκ_VK)).symm.trans
    ((ep.2 φS (fun _ => κ) (fun _ => hκ_VK)).trans
    (hφS _ hMH ((), app p κ) ((InM.nil _ ()).more (ep.1.app hκ_VK))))).mp hsrc
  rw [hpκ] at htgt
  intro α hαH
  have oα : Ord α := oH.mem hαH
  obtain ⟨μ, hμVH, hμH, hordM_μ, hαμ, hcl_μ⟩ := htgt α hαH
  have oμ : Ord μ := (isOrdM_iff hTH hμVH).mp hordM_μ
  have hSO_in_μ : ∀ β, β ∈ μ → sigmaOPlusOmega β ∈ μ := fun β hβ => by
    obtain ⟨ν, hνVH, hνμ, hordM_ν, hβν, hsucc_ν⟩ := hcl_μ β hβ
    have oν : Ord ν := (isOrdM_iff hTH hνVH).mp hordM_ν
    have hsucc_real : ∀ γ, γ ∈ ν → succ γ ∈ ν := fun γ hγ => by
      obtain ⟨sγ, hsγVH, hsγν, heq⟩ := hsucc_ν γ hγ
      have hsγ_eq : sγ = succ γ := ext fun z =>
        ⟨fun hz => mem_succ.mpr ((heq z (hTH _ hsγVH z hz)).mp hz),
         fun hz => (heq z (by
           rcases mem_succ.mp hz with h' | rfl
           · exact hTH _ (hTH _ hνVH γ hγ) z h'
           · exact hTH _ hνVH z hγ)).mpr (mem_succ.mp hz)⟩
      rwa [← hsγ_eq]
    have oβ : Ord β := oμ.mem hβ
    let s := omegaRec β succ
    have hm_ν : ∀ n, n ∈ omega V → app s n ∈ ν :=
      omega_induction (fun n => app s n ∈ ν) (by definable)
        (by unfold s; rw [omegaRec_zero (by definable)]; exact hβν)
        (fun n hn ih => by unfold s; rw [omegaRec_succ (by definable) hn]; exact hsucc_real _ ih)
    have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_221 oβ
    have hsub_ν : sigmaOPlusOmega β ⊆ ν := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
      exact oν.1 _ (hm_ν n hn) x hxn
    rcases oSO.trichotomy oν with hlt | heq | hgt
    · exact oμ.1 _ hνμ _ hlt
    · exact heq ▸ hνμ
    · exact (mem_not_self _ (hsub_ν _ hgt)).elim
  let seq := omegaRec α sigmaOPlusOmega
  have hmem_μ : ∀ n, n ∈ omega V → app seq n ∈ μ :=
    omega_induction (fun n => app seq n ∈ μ) (by definable)
      (by unfold seq; rw [omegaRec_zero dSO]; exact hαμ)
      (fun n hn ih => by unfold seq; rw [omegaRec_succ dSO hn]; exact hSO_in_μ _ ih)
  have ⟨oSq, _, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_221 oα
  have hsub_μ : sigmaOPlusOmegaSq α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
    exact oμ.1 _ (hmem_μ n hn) x hxn
  rcases oSq.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 _ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

private theorem r0_fixes_sigmaOPlusOmega_221 {H r α : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oα : Ord α) (_hαH : α ∈ H) (hα'H : sigmaOPlusOmega α ∈ H) (hα_fix : app r α = α) :
    app r (sigmaOPlusOmega α) = sigmaOPlusOmega α := by
  let α' := sigmaOPlusOmega α
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have ⟨_, hlimα', hα_in_α', hα'_iff⟩ := sigmaOPlusOmega_props_221 oα
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hmem_α' : ∀ n, n ∈ omega V → app seq n ∈ α' :=
    omega_induction (fun n => app seq n ∈ α') (by definable)
      (by rw [h0]; exact hα_in_α')
      (fun n hn ih => by rw [hs n hn]; exact hlimα'.2.2 _ ih)
  have hfix_n : ∀ n, n ∈ omega V → app r (app seq n) = app seq n :=
    omega_induction (fun n => app r (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hα_fix)
      (fun n hn ih => by
        rw [hs n hn]
        have hnM : app seq n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hα'H (hmem_α' n hn))
        have hsnM : succ (app seq n) ∈ vRank H :=
          ord_mem_vRank oH (oH.mem_trans hα'H (hlimα'.2.2 _ (hmem_α' n hn)))
        rw [elem_fixes_succ_221 cH er hnM hsnM, ih])
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hα'M : α' ∈ vRank H := ord_mem_vRank oH hα'H
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) α' := isFun_graph (by definable) hmem_α'
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hα'M) _ (mem_funcs.mpr hg_fun)
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_221 cH er
  have hfwd_src : ∀ β, β ∈ α' →
      ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ β ∈ y := by
    intro β hβ
    obtain ⟨n, hn, hβn⟩ := (hα'_iff β).mp hβ
    exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hα'M _ (hmem_α' n hn),
      hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hβn⟩
  have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ β, β ∈ i.2 →
        ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
    UP.ball isVM_tr221 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem isVM_tr221 UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last)))))
  have hfwd := (up_emb3_221
    (p := fun M w' g' α'' => ∀ β, β ∈ α'' →
      ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
    dpFwd cH er hwM hgM hα'M).mp hfwd_src
  rw [hfixω] at hfwd
  refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
  · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
    have hnM : n ∈ vRank H := hTH _ hwM _ hn
    have hsnM : app seq n ∈ vRank H := hTH _ hα'M _ (hmem_α' n hn)
    have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r (graph (omega V) (app seq)) → z = app r (app seq n) := by
      have dpU : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
        UP.all (UP.imp (UP.opMem isVM_tr221 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      have h := (up_emb3_221
        (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
        dpU cH er hgM hnM hsnM).mp
        (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rwa [elem_fixes_mem_omega_221 cH er n hn] at h
    have hyeq : y = app seq n := (huniq y hyM hony).trans (hfix_n n hn)
    exact (hα'_iff β).mpr ⟨n, hn, hyeq ▸ hβy⟩
  · obtain ⟨n, hn, hβn⟩ := (hα'_iff β).mp hβ
    have hsnM : app seq n ∈ vRank H := hTH _ hα'M _ (hmem_α' n hn)
    have hsub : app seq n ⊆ α' := fun γ hγ => (hα'_iff γ).mpr ⟨n, hn, hγ⟩
    have hsub_r : app r (app seq n) ⊆ app r α' :=
      (up_emb2_221 (UP.isSubM UT.last.old .last) cH er hsnM hα'M).mp
        ((isSubM_iff hTH hsnM).mpr hsub)
      |> (isSubM_iff hTH (er.1.app hsnM)).mp
    rw [hfix_n n hn] at hsub_r
    exact hsub_r β hβn

private theorem r0_fixes_sigmaOPlusOmegaSq_221 {H r α : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oα : Ord α) (_hαH : α ∈ H) (hSqH : sigmaOPlusOmegaSq α ∈ H) (hα_fix : app r α = α)
    (hcl_H : ∀ β, β ∈ H → sigmaOPlusOmega β ∈ H) :
    app r (sigmaOPlusOmegaSq α) = sigmaOPlusOmegaSq α := by
  let αSq := sigmaOPlusOmegaSq α
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_221
  have ⟨_, _, hα_in_Sq, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_221 oα
  let seq := omegaRec α sigmaOPlusOmega
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact (sigmaOPlusOmega_props_221 ih).1)
  have hmem_Sq : ∀ n, n ∈ omega V → app seq n ∈ αSq :=
    omega_induction (fun n => app seq n ∈ αSq) (by definable)
      (by rw [h0]; exact hα_in_Sq)
      (fun n hn _ => by
        have o_n := hord_n n hn
        exact (hSq_iff _).mpr ⟨succ (succ n), succ_mem_omega (succ_mem_omega hn), by
          rw [hs (succ n) (succ_mem_omega hn), hs n hn]
          exact (sigmaOPlusOmega_props_221 (sigmaOPlusOmega_props_221 o_n).1).2.2.1⟩)
  have hfix_n : ∀ n, n ∈ omega V → app r (app seq n) = app seq n :=
    omega_induction (fun n => app r (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hα_fix)
      (fun n hn ih => by
        rw [hs n hn]
        have hmH : app seq n ∈ H := oH.mem_trans hSqH (hmem_Sq n hn)
        have hsmH : sigmaOPlusOmega (app seq n) ∈ H := hcl_H _ hmH
        exact r0_fixes_sigmaOPlusOmega_221 cH er (hord_n n hn) hmH hsmH ih)
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hSqM : αSq ∈ vRank H := ord_mem_vRank oH hSqH
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) αSq := isFun_graph (by definable) hmem_Sq
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hSqM) _ (mem_funcs.mpr hg_fun)
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_221 cH er
  have hfwd_src : ∀ β, β ∈ αSq →
      ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ β ∈ y := by
    intro β hβ
    obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hSqM _ (hmem_Sq n hn),
      hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hβn⟩
  have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ β, β ∈ i.2 →
        ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
    UP.ball isVM_tr221 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem isVM_tr221 UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last)))))
  have hfwd := (up_emb3_221
    (p := fun M w' g' α'' => ∀ β, β ∈ α'' →
      ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
    dpFwd cH er hwM hgM hSqM).mp hfwd_src
  rw [hfixω] at hfwd
  refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
  · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
    have hnM : n ∈ vRank H := hTH _ hwM _ hn
    have hsnM : app seq n ∈ vRank H := hTH _ hSqM _ (hmem_Sq n hn)
    have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r (graph (omega V) (app seq)) → z = app r (app seq n) := by
      have dpU : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
        UP.all (UP.imp (UP.opMem isVM_tr221 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      have h := (up_emb3_221
        (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
        dpU cH er hgM hnM hsnM).mp
        (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rwa [elem_fixes_mem_omega_221 cH er n hn] at h
    have hyeq : y = app seq n := (huniq y hyM hony).trans (hfix_n n hn)
    exact (hSq_iff β).mpr ⟨n, hn, hyeq ▸ hβy⟩
  · obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    have hsnM : app seq n ∈ vRank H := hTH _ hSqM _ (hmem_Sq n hn)
    have hsub : app seq n ⊆ αSq := fun γ hγ => (hSq_iff γ).mpr ⟨n, hn, hγ⟩
    have hsub_r : app r (app seq n) ⊆ app r αSq :=
      (up_emb2_221 (UP.isSubM UT.last.old .last) cH er hsnM hSqM).mp
        ((isSubM_iff hTH hsnM).mpr hsub)
      |> (isSubM_iff hTH (er.1.app hsnM)).mp
    rw [hfix_n n hn] at hsub_r
    exact hsub_r β hβn

private theorem restrict_graph_moved_by_r0_221 {H r κ σ_O lam δstar : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (_oκ : Ord κ) (hκH : κ ∈ H) (hfixκ : app r κ = κ)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (olam : Ord lam) (_hlamH : lam ∈ H) (hσ_sub_lam : σ_O ⊆ lam)
    (hδσ : δstar ∈ σ_O) (hκδ : κ ⊆ δstar) (hmov : app r δstar ≠ δstar)
    (hmin : ∀ y, y ∈ δstar → y ∉ sep σ_O (fun δ => κ ⊆ δ ∧ app r δ ≠ δ))
    (hf₀F : IsFun (graph (vRank lam) (app r)) (vRank lam) (vRank lam))
    (hf₀M : graph (vRank lam) (app r) ∈ vRank H) :
    app r (graph (vRank lam) (app r)) ≠ graph (vRank lam) (app r) := by
  intro hf₀_fix
  let f₀ := graph (vRank lam) (app r)
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hδM : δstar ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH hδσ)
  have oδ : Ord δstar := oσ.mem hδσ
  have hrδM : app r δstar ∈ vRank H := er.1.app hδM
  have orδ : Ord (app r δstar) :=
    (isOrdM_iff hTH hrδM).mp
      ((up_emb1_221 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
        cH er hδM).mp ((isOrdM_iff hTH hδM).mpr oδ))
  have hδ_Vlam : δstar ∈ vRank lam := ord_mem_vRank olam (hσ_sub_lam δstar hδσ)
  have hf₀_self_iff : ∀ x, x ∈ vRank lam → (op x x ∈ f₀ ↔ app r x = x) := fun x hx => by
    constructor
    · intro hmem
      have h := (hf₀F.op_mem.mp hmem).2
      rw [app_graph (by definable) hx] at h
      exact h.symm
    · intro hfx
      refine hf₀F.op_mem.mpr ⟨hx, ?_⟩
      rw [app_graph (by definable) hx, hfx]
  rcases oδ.trichotomy orδ with hlt | heq | hgt
  · have hsrc : ∀ α, α ∈ δstar → κ ⊆ α → op α α ∈ f₀ := fun α hα hκα => by
      have hα_in_σ : α ∈ σ_O := oσ.1 δstar hδσ α hα
      have hfixα : app r α = α := Classical.byContradiction fun hne =>
        hmin α hα ((mem_sep (by definable)).mpr ⟨hα_in_σ, hκα, hne⟩)
      exact (hf₀_self_iff α (ord_mem_vRank olam (hσ_sub_lam α hα_in_σ))).mpr hfixα
    have dpFix : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ α, α ∈ i.1.1.2 →
          (∀ z, z ∈ i.1.2 → z ∈ α) → op α α ∈ i.2) :=
      UP.ball isVM_tr221 UT.last.old.old
        (UP.imp
          (UP.ball isVM_tr221 UT.last.old.old (UP.mem .last UT.last.old))
          (UP.opMem isVM_tr221 .last .last UT.last.old))
    have htgt := (up_emb3_221
      (p := fun M δ' κ' f' => ∀ α, α ∈ δ' → (∀ z, z ∈ κ' → z ∈ α) → op α α ∈ f')
      dpFix cH er hδM hκM hf₀M).mp hsrc
    rw [hfixκ, hf₀_fix] at htgt
    have hop : op δstar δstar ∈ f₀ := htgt δstar hlt hκδ
    exact hmov ((hf₀_self_iff δstar hδ_Vlam).mp hop)
  · exact hmov heq.symm
  · have hκ_sub_rδ : κ ⊆ app r δstar := by
      have h := (up_emb2_221 (UP.isSubM UT.last.old .last) cH er hκM hδM).mp
        ((isSubM_iff hTH hκM).mpr hκδ)
      rw [hfixκ] at h
      exact (isSubM_iff hTH (hfixκ ▸ er.1.app hκM)).mp h
    have hrδ_σ : app r δstar ∈ σ_O := oσ.1 δstar hδσ _ hgt
    have hfix_rδ : app r (app r δstar) = app r δstar := Classical.byContradiction fun hne =>
      hmin (app r δstar) hgt ((mem_sep (by definable)).mpr ⟨hrδ_σ, hκ_sub_rδ, hne⟩)
    have hrδ_Vlam : app r δstar ∈ vRank lam := ord_mem_vRank olam (hσ_sub_lam _ hrδ_σ)
    have hop_r : op (app r δstar) (app r δstar) ∈ app r f₀ := by
      rw [hf₀_fix]
      exact (hf₀_self_iff (app r δstar) hrδ_Vlam).mpr hfix_rδ
    have hop : op δstar δstar ∈ f₀ :=
      (elem_op_mem_iff_221 cH er hδM hδM hf₀M).mpr hop_r
    exact hmov ((hf₀_self_iff δstar hδ_Vlam).mp hop)

/-! ## Section 3: Generic Pure-`ZF` Lemmas (Fixed-Target, No `ω`-Surjection, Ternary Shift) -/

private theorem iterOrdSeq_mem_vRank_221 {H r z₀ : V} (_cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H) :
    ∀ n, n ∈ omega V → app (iterOrdSeq r z₀) n ∈ vRank H := by
  let seq := iterOrdSeq r z₀
  have dr : T₁ (app r) := by definable
  have h0 : app seq ∅ = z₀ := by unfold seq iterOrdSeq; exact omegaRec_zero dr
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  exact omega_induction (fun n => app seq n ∈ vRank H) (by unfold seq iterOrdSeq; definable)
    (by rw [h0]; exact hz₀)
    (fun n hn ih => by rw [hs n hn]; exact er.1.app ih)

private theorem iterOrdSeq_mem_fixed_221 {H r D z₀ : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hDM : D ∈ vRank H) (hDfix : app r D = D) (hz₀D : z₀ ∈ D) :
    ∀ n, n ∈ omega V → app (iterOrdSeq r z₀) n ∈ D := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  let seq := iterOrdSeq r z₀
  have dr : T₁ (app r) := by definable
  have h0 : app seq ∅ = z₀ := by unfold seq iterOrdSeq; exact omegaRec_zero dr
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  refine omega_induction (fun n => app seq n ∈ D) (by unfold seq iterOrdSeq; definable)
    (by rw [h0]; exact hz₀D) ?_
  intro n hn ih
  rw [hs n hn]
  have hM : app seq n ∈ vRank H := hTH _ hDM _ ih
  have h := (up_emb2_221 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hM hDM).mp ih
  rwa [hDfix] at h

private theorem iterOrdSeq_no_fixed_points_221 {H r z₀ : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H) (hmov : app r z₀ ≠ z₀) :
    ∀ k, k ∈ omega V → app r (app (iterOrdSeq r z₀) k) ≠ app (iterOrdSeq r z₀) k := by
  let seq := iterOrdSeq r z₀
  have dr : T₁ (app r) := by definable
  have h0 : app seq ∅ = z₀ := by unfold seq iterOrdSeq; exact omegaRec_zero dr
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  have hmem : ∀ n, n ∈ omega V → app seq n ∈ vRank H :=
    iterOrdSeq_mem_vRank_221 cH er hz₀
  refine omega_induction (fun k => app r (app seq k) ≠ app seq k)
    (by unfold seq iterOrdSeq; definable)
    (by rw [h0]; exact hmov) ?_
  intro k hk ih heq
  rw [hs k hk] at heq
  have hkM : app seq k ∈ vRank H := hmem k hk
  exact ih (elem_inj_221 cH er (er.1.app hkM) hkM heq)

/-- **Generic Theorem 1**: If `f ∈ vRank H` is `r`-fixed, well-defined & single-valued at
`seq ∅`, and `app r (app f (seq ∅)) = app f (seq ∅)`, then `app f (seq n) = app f (seq ∅)`
for ALL `n ∈ omega V`. -/
private theorem r0_fixed_fn_fixing_base_image_constant_221 {H r z₀ f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H)
    (hfM : f ∈ vRank H) (hffix : app r f = f)
    (hmem0 : op (app (iterOrdSeq r z₀) ∅) (app f (app (iterOrdSeq r z₀) ∅)) ∈ f)
    (huniq0 : ∀ z, z ∈ vRank H →
      op (app (iterOrdSeq r z₀) ∅) z ∈ f → z = app f (app (iterOrdSeq r z₀) ∅))
    (hy0fix : app r (app f (app (iterOrdSeq r z₀) ∅)) = app f (app (iterOrdSeq r z₀) ∅)) :
    ∀ n, n ∈ omega V →
      app f (app (iterOrdSeq r z₀) n) = app f (app (iterOrdSeq r z₀) ∅) := by
  let seq := iterOrdSeq r z₀
  let y₀ := app f (app seq ∅)
  have dr : T₁ (app r) := by definable
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  have hmem : ∀ n, n ∈ omega V → app seq n ∈ vRank H :=
    iterOrdSeq_mem_vRank_221 cH er hz₀
  have hy0M : y₀ ∈ vRank H := elem_app_mem_vRank_of_mem_221 cH hfM hmem0
  have hinv : ∀ n, n ∈ omega V →
      op (app seq n) y₀ ∈ f ∧ ∀ z, z ∈ vRank H → op (app seq n) z ∈ f → z = y₀ := by
    refine omega_induction
      (fun n => op (app seq n) y₀ ∈ f ∧ ∀ z, z ∈ vRank H → op (app seq n) z ∈ f → z = y₀)
      (by unfold seq iterOrdSeq; definable)
      ⟨hmem0, huniq0⟩ ?_
    intro n hn ⟨hmn, hun⟩
    have hnM : app seq n ∈ vRank H := hmem n hn
    constructor
    · have h1 := (elem_op_mem_iff_221 cH er hnM hy0M hfM).mp hmn
      rwa [← hs n hn, hy0fix, hffix] at h1
    · have h2 := (up_emb3_221
        (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
        (UP.all (UP.imp (UP.opMem isVM_tr221 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))) cH er hfM hnM hy0M).mp hun
      rwa [hffix, ← hs n hn, hy0fix] at h2
  intro n hn
  obtain ⟨hmn, hun⟩ := hinv n hn
  exact desc_eq hmn fun z hz => hun z (elem_app_mem_vRank_of_mem_221 cH hfM hz) hz


/-! ## Section 3b: Generic Pure-`ZF` Lemmas (`Wave 111 Gen-221`) -/

/-- **Generic Theorem 1**: For any `r`-fixed function `f ∈ vRank H` well-defined & single-valued
at `seq n`, `app r (app f (seq n)) = app f (seq (succ n))`. -/
private theorem r0_fixed_fn_orbit_image_shift_221 {H r z₀ f n : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H)
    (hfM : f ∈ vRank H) (hffix : app r f = f) (hn : n ∈ omega V)
    (hmem : op (app (iterOrdSeq r z₀) n) (app f (app (iterOrdSeq r z₀) n)) ∈ f)
    (huniq : ∀ z, z ∈ vRank H →
      op (app (iterOrdSeq r z₀) n) z ∈ f → z = app f (app (iterOrdSeq r z₀) n)) :
    app r (app f (app (iterOrdSeq r z₀) n)) = app f (app (iterOrdSeq r z₀) (succ n)) := by
  let seq := iterOrdSeq r z₀
  have dr : T₁ (app r) := by definable
  have hs : app seq (succ n) = app r (app seq n) := by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  have hnM : app seq n ∈ vRank H := iterOrdSeq_mem_vRank_221 cH er hz₀ n hn
  have hyM : app f (app seq n) ∈ vRank H := elem_app_mem_vRank_of_mem_221 cH hfM hmem
  have h := elem_app_eq_221 cH er hfM hnM hyM hmem huniq
  rw [hffix, ← hs] at h
  exact h.symm

/-- **Generic Theorem 3**: For any `r`-fixed binary relation `R ∈ vRank H` and `r`-fixed parameter
`a ∈ vRank H`, both `op (seq n) a ∈ R ↔ op (seq ∅) a ∈ R` and `op a (seq n) ∈ R ↔ op a (seq ∅) ∈ R`
for all `n ∈ omega V`. -/
private theorem r0_fixed_rel_fixed_param_zero_one_221 {H r z₀ R a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H)
    (hRM : R ∈ vRank H) (hRfix : app r R = R)
    (haM : a ∈ vRank H) (hafix : app r a = a) :
    ∀ n, n ∈ omega V →
      (op (app (iterOrdSeq r z₀) n) a ∈ R ↔ op (app (iterOrdSeq r z₀) ∅) a ∈ R) ∧
      (op a (app (iterOrdSeq r z₀) n) ∈ R ↔ op a (app (iterOrdSeq r z₀) ∅) ∈ R) := by
  let seq := iterOrdSeq r z₀
  have dr : T₁ (app r) := by definable
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  have hmem : ∀ n, n ∈ omega V → app seq n ∈ vRank H :=
    iterOrdSeq_mem_vRank_221 cH er hz₀
  refine omega_induction
    (fun n =>
      (op (app seq n) a ∈ R ↔ op (app seq ∅) a ∈ R) ∧
      (op a (app seq n) ∈ R ↔ op a (app seq ∅) ∈ R))
    (by unfold seq iterOrdSeq; definable) ⟨Iff.rfl, Iff.rfl⟩ ?_
  intro n hn ⟨ihL, ihR⟩
  have hnM : app seq n ∈ vRank H := hmem n hn
  have hL := elem_op_mem_iff_221 cH er hnM haM hRM
  rw [← hs n hn, hafix, hRfix] at hL
  have hR := elem_op_mem_iff_221 cH er haM hnM hRM
  rw [hafix, ← hs n hn, hRfix] at hR
  exact ⟨hL.symm.trans ihL, hR.symm.trans ihR⟩

/-- **Generic Theorem 5**: `k`-step binary shift-indiscernibility for any `r`-fixed binary
relation `R ∈ vRank H` and any `k : Nat`. -/
private theorem iterOrdSeq_k_step_binary_shift_221 {H r z₀ R : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H)
    (hRM : R ∈ vRank H) (hRfix : app r R = R) (k : Nat) :
    ∀ n, n ∈ omega V →
      (op (app (iterOrdSeq r z₀) n) (app (iterOrdSeq r z₀) (iterSucc221 k n)) ∈ R ↔
       op (app (iterOrdSeq r z₀) ∅) (app (iterOrdSeq r z₀) (iterSucc221 k ∅)) ∈ R) := by
  let seq := iterOrdSeq r z₀
  have dr : T₁ (app r) := by definable
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  have hmem : ∀ n, n ∈ omega V → app seq n ∈ vRank H :=
    iterOrdSeq_mem_vRank_221 cH er hz₀
  have hkdef : T₁ (fun x : V => iterSucc221 k x) := iterSucc221_definable k
  refine omega_induction
    (fun n =>
      op (app seq n) (app seq (iterSucc221 k n)) ∈ R ↔
      op (app seq ∅) (app seq (iterSucc221 k ∅)) ∈ R)
    (by
      have dseq : T₁ (fun x : V => app seq x) := by unfold seq iterOrdSeq; definable
      have h1 : T₁ (fun x : V => app seq (iterSucc221 k x)) := fun {_ _} dx => dseq (hkdef dx)
      have dop : T₂ (op (V := V)) := by definable
      have hmemR : D₂ (fun x y : V => x ∈ y) := by definable
      have hconstR : T₁ (fun _ : V => R) := by definable
      have hconst0 : T₁ (fun _ : V => op (app seq ∅) (app seq (iterSucc221 k ∅))) := by definable
      exact fun {_ _} dx => DP.iff (hmemR (dop (dseq dx) (h1 dx)) (hconstR dx)) (hmemR (hconst0 dx) (hconstR dx)))
    Iff.rfl ?_
  intro n hn ih
  have hnM : app seq n ∈ vRank H := hmem n hn
  have hnkω : iterSucc221 k n ∈ omega V := iterSucc221_mem_omega k hn
  have hnkM : app seq (iterSucc221 k n) ∈ vRank H := hmem _ hnkω
  have hiff := elem_op_mem_iff_221 cH er hnM hnkM hRM
  rw [← hs n hn, ← hs (iterSucc221 k n) hnkω, ← iterSucc221_succ k n, hRfix] at hiff
  exact hiff.symm.trans ih

/-- **Generic Theorem 6**: For any `r`-fixed endomorphism `f ∈ vRank H` well-defined &
single-valued along the orbit with `app f (seq ∅) = seq (iterSucc221 k ∅)`,
`app f (seq n) = seq (iterSucc221 k n)` for all `n ∈ omega V`. -/
private theorem r0_fixed_endo_k_shift_eq_221 {H r z₀ f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H)
    (hfM : f ∈ vRank H) (hffix : app r f = f) (k : Nat)
    (h0 : app f (app (iterOrdSeq r z₀) ∅) = app (iterOrdSeq r z₀) (iterSucc221 k ∅))
    (hmem : ∀ n, n ∈ omega V →
      op (app (iterOrdSeq r z₀) n) (app f (app (iterOrdSeq r z₀) n)) ∈ f)
    (huniq : ∀ n, n ∈ omega V → ∀ z, z ∈ vRank H →
      op (app (iterOrdSeq r z₀) n) z ∈ f → z = app f (app (iterOrdSeq r z₀) n)) :
    ∀ n, n ∈ omega V →
      app f (app (iterOrdSeq r z₀) n) = app (iterOrdSeq r z₀) (iterSucc221 k n) := by
  let seq := iterOrdSeq r z₀
  have dr : T₁ (app r) := by definable
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  have hkdef : T₁ (fun x : V => iterSucc221 k x) := iterSucc221_definable k
  refine omega_induction
    (fun n => app f (app seq n) = app seq (iterSucc221 k n))
    (by
      have dseq : T₁ (fun x : V => app seq x) := by unfold seq iterOrdSeq; definable
      have df : T₁ (fun x : V => app f x) := by definable
      have h1 : T₁ (fun x : V => app seq (iterSucc221 k x)) := fun {_ _} dx => dseq (hkdef dx)
      exact fun {_ _} dx => DP.eq (df (dseq dx)) (h1 dx))
    h0 ?_
  intro n hn ih
  have hsh := r0_fixed_fn_orbit_image_shift_221 cH er hz₀ hfM hffix hn (hmem n hn) (huniq n hn)
  rw [← hsh, ih, ← hs (iterSucc221 k n) (iterSucc221_mem_omega k hn), ← iterSucc221_succ k n]

/-! ## Section 4: Master Theorem & Public Theorems 1–6 (`Wave 111 Gen-221`) -/

private theorem oneExtendible_w111_master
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      -- Theorem 1: Orbit image shift equivariance
      (∀ f, f ∈ vRank H → app r₀ f = f → ∀ n, n ∈ omega V →
        (op (app eSeq n) (app f (app eSeq n)) ∈ f →
          (∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
          app r₀ (app f (app eSeq n)) = app f (app eSeq (succ n))) ∧
        (op (app dSeq n) (app f (app dSeq n)) ∈ f →
          (∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
          app r₀ (app f (app dSeq n)) = app f (app dSeq (succ n))) ∧
        (op (app LSeq n) (app f (app LSeq n)) ∈ f →
          (∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
          app r₀ (app f (app LSeq n)) = app f (app LSeq (succ n))) ∧
        (op (app MSeq n) (app f (app MSeq n)) ∈ f →
          (∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
          app r₀ (app f (app MSeq n)) = app f (app MSeq (succ n)))) ∧
      -- Theorem 2: Constancy of r₀-fixed fn mapping seq 0 into a pointwise r₀-fixed set C
      (∀ C f, C ∈ vRank H → (∀ y, y ∈ C → app r₀ y = y) →
        f ∈ vRank H → app r₀ f = f →
        (op (app eSeq ∅) (app f (app eSeq ∅)) ∈ f →
          (∀ z, z ∈ vRank H → op (app eSeq ∅) z ∈ f → z = app f (app eSeq ∅)) →
          app f (app eSeq ∅) ∈ C →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app eSeq m) ≠ app f (app eSeq n) → False) ∧
        (op (app dSeq ∅) (app f (app dSeq ∅)) ∈ f →
          (∀ z, z ∈ vRank H → op (app dSeq ∅) z ∈ f → z = app f (app dSeq ∅)) →
          app f (app dSeq ∅) ∈ C →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app dSeq m) ≠ app f (app dSeq n) → False) ∧
        (op (app LSeq ∅) (app f (app LSeq ∅)) ∈ f →
          (∀ z, z ∈ vRank H → op (app LSeq ∅) z ∈ f → z = app f (app LSeq ∅)) →
          app f (app LSeq ∅) ∈ C →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app LSeq m) ≠ app f (app LSeq n) → False) ∧
        (op (app MSeq ∅) (app f (app MSeq ∅)) ∈ f →
          (∀ z, z ∈ vRank H → op (app MSeq ∅) z ∈ f → z = app f (app MSeq ∅)) →
          app f (app MSeq ∅) ∈ C →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app MSeq m) ≠ app f (app MSeq n) → False)) ∧
      -- Theorem 3: Binary relation with fixed parameter preimage/postimage 0–1 law
      (∀ R a, R ∈ vRank H → app r₀ R = R → a ∈ vRank H → app r₀ a = a →
        ∀ n, n ∈ omega V →
          ((op (app eSeq n) a ∈ R ↔ op (app eSeq ∅) a ∈ R) ∧
           (op a (app eSeq n) ∈ R ↔ op a (app eSeq ∅) ∈ R)) ∧
          ((op (app dSeq n) a ∈ R ↔ op (app dSeq ∅) a ∈ R) ∧
           (op a (app dSeq n) ∈ R ↔ op a (app dSeq ∅) ∈ R)) ∧
          ((op (app LSeq n) a ∈ R ↔ op (app LSeq ∅) a ∈ R) ∧
           (op a (app LSeq n) ∈ R ↔ op a (app LSeq ∅) ∈ R)) ∧
          ((op (app MSeq n) a ∈ R ↔ op (app MSeq ∅) a ∈ R) ∧
           (op a (app MSeq n) ∈ R ↔ op a (app MSeq ∅) ∈ R))) ∧
      -- Theorem 5: k-step binary shift-indiscernibility
      (∀ (k : Nat) R, R ∈ vRank H → app r₀ R = R → ∀ n, n ∈ omega V →
        (op (app eSeq n) (app eSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
         op (app eSeq ∅) (app eSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R) ∧
        (op (app dSeq n) (app dSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
         op (app dSeq ∅) (app dSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R) ∧
        (op (app LSeq n) (app LSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
         op (app LSeq ∅) (app LSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R) ∧
        (op (app MSeq n) (app MSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
         op (app MSeq ∅) (app MSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R)) ∧
      -- Theorem 6: r₀-fixed endomorphism k-shift rigidity
      (∀ (k : Nat) f, f ∈ vRank H → app r₀ f = f →
        (app f (app eSeq ∅) = app eSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app eSeq n) (app f (app eSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
          ∀ n, n ∈ omega V → app f (app eSeq n) = app eSeq (Nat.rec n (fun _ => succ) k)) ∧
        (app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
          ∀ n, n ∈ omega V → app f (app dSeq n) = app dSeq (Nat.rec n (fun _ => succ) k)) ∧
        (app f (app LSeq ∅) = app LSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app LSeq n) (app f (app LSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
          ∀ n, n ∈ omega V → app f (app LSeq n) = app LSeq (Nat.rec n (fun _ => succ) k)) ∧
        (app f (app MSeq ∅) = app MSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app MSeq n) (app f (app MSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
          ∀ n, n ∈ omega V → app f (app MSeq n) = app MSeq (Nat.rec n (fun _ => succ) k))) := by
  have hiter_eq : ∀ (k : Nat) (x : V), Nat.rec x (fun _ => succ) k = iterSucc221 k x := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg succ ih
  obtain ⟨_, hκH, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let σ_ω : V := sigmaOPlusOmega σ_O
  let σ_sq : V := sigmaOPlusOmegaSq σ_O
  let e₀ : V := graph (vRank σ_O) (app r₀)
  let L₀ : V := graph (vRank σ_ω) (app r₀)
  let M₀ : V := graph (vRank σ_sq) (app r₀)
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dr₀ : T₁ (app r₀) := by definable
  obtain ⟨oσ, hσH, hlimσ, hσ_fix, hρ_mem_σ, hρ_shift⟩ :=
    sigmaO_props_221 oκ oH ep cp er₀ hfixκ hstep (fun n hn => (hmem_all n hn).1) hasc
  have hcl_H : ∀ α, α ∈ H → sigmaOPlusOmega α ∈ H :=
    oneExtendible_target_closed_plus_omega_221 oκ oH ep cp
  have hcl_sq_H : ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H :=
    oneExtendible_target_closed_plus_omega_sq_221 oκ oH ep cp
  have hσωH : σ_ω ∈ H := hcl_H σ_O hσH
  have hσsqH : σ_sq ∈ H := hcl_sq_H σ_O hσH
  have ⟨oσω, hlimσω, hσ_in_σω, _⟩ := sigmaOPlusOmega_props_221 oσ
  have ⟨oσsq, _, hσ_in_σsq, hσω_in_σsq, _⟩ := sigmaOPlusOmegaSq_props_221 oσ
  have hσω_fix : app r₀ σ_ω = σ_ω :=
    r0_fixes_sigmaOPlusOmega_221 cH er₀ oσ hσH hσωH hσ_fix
  have hσsq_fix : app r₀ σ_sq = σ_sq :=
    r0_fixes_sigmaOPlusOmegaSq_221 cH er₀ oσ hσH hσsqH hσ_fix hcl_H
  obtain ⟨he₀F, _, _⟩ := elementary_restrict_fixed_rank_221 cH er₀ oσ hσH hσ_fix
  obtain ⟨hL₀F, _, _⟩ := elementary_restrict_fixed_rank_221 cH er₀ oσω hσωH hσω_fix
  obtain ⟨hM₀F, _, _⟩ := elementary_restrict_fixed_rank_221 cH er₀ oσsq hσsqH hσsq_fix
  have hVσsqM : vRank σ_sq ∈ vRank H := vRank_mem_vRank oH hσsqH
  have hsuccσH : succ σ_O ∈ H := cH.limit σ_O hσH
  have hVsuccσM : vRank (succ σ_O) ∈ vRank H := vRank_mem_vRank oH hsuccσH
  have he₀M : e₀ ∈ vRank H :=
    hTH _ hVsuccσM _ (fun_mem_vRank_succ_of_limit_221 oσ hlimσ he₀F)
  have hL₀M : L₀ ∈ vRank H := by
    have hL₀_in_Vsuccσω : L₀ ∈ vRank (succ σ_ω) :=
      fun_mem_vRank_succ_of_limit_221 oσω hlimσω hL₀F
    have hsucc_in_σsq : succ σ_ω ∈ σ_sq := (sigmaOPlusOmegaSq_props_221 oσ).2.1.2.2 σ_ω hσω_in_σsq
    exact hTH _ hVσsqM _ (vRank_mono_mem oσsq hsucc_in_σsq L₀ hL₀_in_Vsuccσω)
  have hM₀M : M₀ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hVσsqM hVσsqM) M₀ (mem_funcs.mpr hM₀F)
  have hκ_sub_ρ0 : κ ⊆ ρ ∅ := by
    have h := oneExtendible_kappa_sub_kRank_trace oκ oH ep cp
    have hu0 : app uSeq ∅ = trace p κ κ := by
      unfold uSeq iterOrdSeq; rw [omegaRec_zero dr₀]
    simpa [ρ, hu0] using h
  let S := sep σ_O (fun δ => κ ⊆ δ ∧ app r₀ δ ≠ δ)
  have hρ0_S : ρ ∅ ∈ S := (mem_sep (by definable)).mpr
    ⟨hρ_mem_σ ∅ empty_mem_omega, hκ_sub_ρ0, fun heq => by
      have h1 : app r₀ (ρ ∅) = ρ (succ ∅) := hρ_shift ∅ empty_mem_omega
      rw [heq] at h1
      have hlt : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
      rw [← h1] at hlt
      exact mem_not_self (ρ ∅) hlt⟩
  have hSne : S ≠ ∅ := fun h => not_mem_empty (ρ ∅) (h ▸ hρ0_S)
  obtain ⟨δstar, hδS, _⟩ := foundation hSne
  obtain ⟨hδσ, _, _⟩ := (mem_sep (by definable)).mp hδS
  have hδM : δstar ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH hδσ)
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, ?_, ?_, ?_, ?_, ?_⟩
  -- Theorem 1
  · intro f hfM hffix n hn
    exact ⟨fun hm hu => r0_fixed_fn_orbit_image_shift_221 cH er₀ he₀M hfM hffix hn hm hu,
           fun hm hu => r0_fixed_fn_orbit_image_shift_221 cH er₀ hδM hfM hffix hn hm hu,
           fun hm hu => r0_fixed_fn_orbit_image_shift_221 cH er₀ hL₀M hfM hffix hn hm hu,
           fun hm hu => r0_fixed_fn_orbit_image_shift_221 cH er₀ hM₀M hfM hffix hn hm hu⟩
  -- Theorem 2
  · intro C f _hCM hCfix hfM hffix
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hm hu hmemC m hmw n hnw hne
      have hc := r0_fixed_fn_fixing_base_image_constant_221 cH er₀ he₀M hfM hffix hm hu (hCfix _ hmemC)
      exact hne ((hc m hmw).trans (hc n hnw).symm)
    · intro hm hu hmemC m hmw n hnw hne
      have hc := r0_fixed_fn_fixing_base_image_constant_221 cH er₀ hδM hfM hffix hm hu (hCfix _ hmemC)
      exact hne ((hc m hmw).trans (hc n hnw).symm)
    · intro hm hu hmemC m hmw n hnw hne
      have hc := r0_fixed_fn_fixing_base_image_constant_221 cH er₀ hL₀M hfM hffix hm hu (hCfix _ hmemC)
      exact hne ((hc m hmw).trans (hc n hnw).symm)
    · intro hm hu hmemC m hmw n hnw hne
      have hc := r0_fixed_fn_fixing_base_image_constant_221 cH er₀ hM₀M hfM hffix hm hu (hCfix _ hmemC)
      exact hne ((hc m hmw).trans (hc n hnw).symm)
  -- Theorem 3
  · intro R a hRM hRfix haM hafix n hn
    exact ⟨r0_fixed_rel_fixed_param_zero_one_221 cH er₀ he₀M hRM hRfix haM hafix n hn,
           r0_fixed_rel_fixed_param_zero_one_221 cH er₀ hδM hRM hRfix haM hafix n hn,
           r0_fixed_rel_fixed_param_zero_one_221 cH er₀ hL₀M hRM hRfix haM hafix n hn,
           r0_fixed_rel_fixed_param_zero_one_221 cH er₀ hM₀M hRM hRfix haM hafix n hn⟩
  -- Theorem 5
  · intro k R hRM hRfix n hn
    simp only [hiter_eq]
    exact ⟨iterOrdSeq_k_step_binary_shift_221 cH er₀ he₀M hRM hRfix k n hn,
           iterOrdSeq_k_step_binary_shift_221 cH er₀ hδM hRM hRfix k n hn,
           iterOrdSeq_k_step_binary_shift_221 cH er₀ hL₀M hRM hRfix k n hn,
           iterOrdSeq_k_step_binary_shift_221 cH er₀ hM₀M hRM hRfix k n hn⟩
  -- Theorem 6
  · intro k f hfM hffix
    simp only [hiter_eq]
    exact ⟨fun h0 hm hu => r0_fixed_endo_k_shift_eq_221 cH er₀ he₀M hfM hffix k h0 hm hu,
           fun h0 hm hu => r0_fixed_endo_k_shift_eq_221 cH er₀ hδM hfM hffix k h0 hm hu,
           fun h0 hm hu => r0_fixed_endo_k_shift_eq_221 cH er₀ hL₀M hfM hffix k h0 hm hu,
           fun h0 hm hu => r0_fixed_endo_k_shift_eq_221 cH er₀ hM₀M hfM hffix k h0 hm hu⟩

/-- **Theorem 1 (`Wave 111 Gen-221`)**:
For ANY `r₀`-fixed function `f ∈ vRank H`, `app r₀ (app f (seq n)) = app f (seq (succ n))`
for all `n ∈ omega V`, simultaneously across all four Laver orbits (`eSeq, dSeq, LSeq, MSeq`). -/
theorem oneExtendible_intI3_r0_fixed_fn_orbit_image_is_r0_shift_orbit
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ f, f ∈ vRank H → app r₀ f = f → ∀ n, n ∈ omega V →
        (op (app eSeq n) (app f (app eSeq n)) ∈ f →
          (∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
          app r₀ (app f (app eSeq n)) = app f (app eSeq (succ n))) ∧
        (op (app dSeq n) (app f (app dSeq n)) ∈ f →
          (∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
          app r₀ (app f (app dSeq n)) = app f (app dSeq (succ n))) ∧
        (op (app LSeq n) (app f (app LSeq n)) ∈ f →
          (∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
          app r₀ (app f (app LSeq n)) = app f (app LSeq (succ n))) ∧
        (op (app MSeq n) (app f (app MSeq n)) ∈ f →
          (∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
          app r₀ (app f (app MSeq n)) = app f (app MSeq (succ n))) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, h1, _, _, _, _⟩ :=
    oneExtendible_w111_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, h1⟩

/-- **Theorem 2 (`Wave 111 Gen-221`, `⊢ False`)**:
For ANY set `C ∈ vRank H` whose elements are pointwise `r₀`-fixed (`∀ y ∈ C, app r₀ y = y`),
refutes any `r₀`-fixed function `f ∈ vRank H` mapping `seq ∅` into `C` while separating two
elements `seq m, seq n` on any of the four Laver orbits (`eSeq, dSeq, LSeq, MSeq`). -/
theorem no_1extendible_intI3_with_r0_fixed_fn_into_pointwise_fixed_set_separating_laver_orbit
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ C f, C ∈ vRank H → (∀ y, y ∈ C → app r₀ y = y) →
        f ∈ vRank H → app r₀ f = f →
        (op (app eSeq ∅) (app f (app eSeq ∅)) ∈ f →
          (∀ z, z ∈ vRank H → op (app eSeq ∅) z ∈ f → z = app f (app eSeq ∅)) →
          app f (app eSeq ∅) ∈ C →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app eSeq m) ≠ app f (app eSeq n) → False) ∧
        (op (app dSeq ∅) (app f (app dSeq ∅)) ∈ f →
          (∀ z, z ∈ vRank H → op (app dSeq ∅) z ∈ f → z = app f (app dSeq ∅)) →
          app f (app dSeq ∅) ∈ C →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app dSeq m) ≠ app f (app dSeq n) → False) ∧
        (op (app LSeq ∅) (app f (app LSeq ∅)) ∈ f →
          (∀ z, z ∈ vRank H → op (app LSeq ∅) z ∈ f → z = app f (app LSeq ∅)) →
          app f (app LSeq ∅) ∈ C →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app LSeq m) ≠ app f (app LSeq n) → False) ∧
        (op (app MSeq ∅) (app f (app MSeq ∅)) ∈ f →
          (∀ z, z ∈ vRank H → op (app MSeq ∅) z ∈ f → z = app f (app MSeq ∅)) →
          app f (app MSeq ∅) ∈ C →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app MSeq m) ≠ app f (app MSeq n) → False) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, h2, _, _, _⟩ :=
    oneExtendible_w111_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, h2⟩

/-- **Theorem 3 (`Wave 111 Gen-221`)**:
For ANY `r₀`-fixed binary relation `R ∈ vRank H` and ANY `r₀`-fixed parameter `a ∈ vRank H`,
both `op (seq n) a ∈ R ↔ op (seq ∅) a ∈ R` and `op a (seq n) ∈ R ↔ op a (seq ∅) ∈ R` hold
for all `n ∈ omega V`, simultaneously across all four Laver orbits (`eSeq, dSeq, LSeq, MSeq`). -/
theorem oneExtendible_intI3_r0_fixed_rel_fixed_param_preimage_postimage_zero_one_law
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ R a, R ∈ vRank H → app r₀ R = R → a ∈ vRank H → app r₀ a = a →
        ∀ n, n ∈ omega V →
          ((op (app eSeq n) a ∈ R ↔ op (app eSeq ∅) a ∈ R) ∧
           (op a (app eSeq n) ∈ R ↔ op a (app eSeq ∅) ∈ R)) ∧
          ((op (app dSeq n) a ∈ R ↔ op (app dSeq ∅) a ∈ R) ∧
           (op a (app dSeq n) ∈ R ↔ op a (app dSeq ∅) ∈ R)) ∧
          ((op (app LSeq n) a ∈ R ↔ op (app LSeq ∅) a ∈ R) ∧
           (op a (app LSeq n) ∈ R ↔ op a (app LSeq ∅) ∈ R)) ∧
          ((op (app MSeq n) a ∈ R ↔ op (app MSeq ∅) a ∈ R) ∧
           (op a (app MSeq n) ∈ R ↔ op a (app MSeq ∅) ∈ R)) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, h3, _, _⟩ :=
    oneExtendible_w111_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, h3⟩

/-- **Theorem 4 (`Wave 111 Gen-221`, `⊢ False`)**:
Refutes any `r₀`-fixed binary relation `R ∈ vRank H` and `r₀`-fixed parameter `a ∈ vRank H`
that splits any of the four Laver orbits on either side (left or right). -/
theorem no_1extendible_intI3_with_r0_fixed_rel_and_fixed_param_splitting_laver_orbit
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ R a, R ∈ vRank H → app r₀ R = R → a ∈ vRank H → app r₀ a = a →
        ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
          ((op (app eSeq m) a ∈ R ∧ op (app eSeq n) a ∉ R → False) ∧
           (op a (app eSeq m) ∈ R ∧ op a (app eSeq n) ∉ R → False)) ∧
          ((op (app dSeq m) a ∈ R ∧ op (app dSeq n) a ∉ R → False) ∧
           (op a (app dSeq m) ∈ R ∧ op a (app dSeq n) ∉ R → False)) ∧
          ((op (app LSeq m) a ∈ R ∧ op (app LSeq n) a ∉ R → False) ∧
           (op a (app LSeq m) ∈ R ∧ op a (app LSeq n) ∉ R → False)) ∧
          ((op (app MSeq m) a ∈ R ∧ op (app MSeq n) a ∉ R → False) ∧
           (op a (app MSeq m) ∈ R ∧ op a (app MSeq n) ∉ R → False)) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, h3, _, _⟩ :=
    oneExtendible_w111_master oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun R a hRM hRfix haM hafix m hm n hn => ?_⟩
  obtain ⟨⟨hELm, hERm⟩, ⟨hDLm, hDRm⟩, ⟨hLLm, hLRm⟩, ⟨hMLm, hMRm⟩⟩ := h3 R a hRM hRfix haM hafix m hm
  obtain ⟨⟨hELn, hERn⟩, ⟨hDLn, hDRn⟩, ⟨hLLn, hLRn⟩, ⟨hMLn, hMRn⟩⟩ := h3 R a hRM hRfix haM hafix n hn
  exact ⟨⟨fun ⟨h1, h2⟩ => h2 (hELn.mpr (hELm.mp h1)), fun ⟨h1, h2⟩ => h2 (hERn.mpr (hERm.mp h1))⟩,
         ⟨fun ⟨h1, h2⟩ => h2 (hDLn.mpr (hDLm.mp h1)), fun ⟨h1, h2⟩ => h2 (hDRn.mpr (hDRm.mp h1))⟩,
         ⟨fun ⟨h1, h2⟩ => h2 (hLLn.mpr (hLLm.mp h1)), fun ⟨h1, h2⟩ => h2 (hLRn.mpr (hLRm.mp h1))⟩,
         ⟨fun ⟨h1, h2⟩ => h2 (hMLn.mpr (hMLm.mp h1)), fun ⟨h1, h2⟩ => h2 (hMRn.mpr (hMRm.mp h1))⟩⟩

/-- **Theorem 5 (`Wave 111 Gen-221`)**:
For ANY `k : Nat`, `k`-step binary shift-indiscernibility
`op (seq n) (seq (n + k)) ∈ R ↔ op (seq ∅) (seq (∅ + k)) ∈ R` holds for every `r₀`-fixed binary
relation `R ∈ vRank H` and every `n ∈ omega V`, across all four Laver orbits. -/
theorem oneExtendible_intI3_laver_orbit_k_step_shift_indiscernibility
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ (k : Nat) R, R ∈ vRank H → app r₀ R = R → ∀ n, n ∈ omega V →
        (op (app eSeq n) (app eSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
         op (app eSeq ∅) (app eSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R) ∧
        (op (app dSeq n) (app dSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
         op (app dSeq ∅) (app dSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R) ∧
        (op (app LSeq n) (app LSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
         op (app LSeq ∅) (app LSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R) ∧
        (op (app MSeq n) (app MSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
         op (app MSeq ∅) (app MSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, h5, _⟩ :=
    oneExtendible_w111_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, h5⟩

/-- **Theorem 6 (`Wave 111 Gen-221`, `⊢ False`)**:
For ANY `r₀`-fixed endomorphism `f ∈ vRank H` and `k : Nat` with `app f (seq ∅) = seq (∅ + k)`,
proves `app f (seq n) = seq (n + k)` for all `n ∈ omega V` and refutes any deviation
`app f (seq n) ≠ seq (n + k)` on any of the four Laver orbits (`eSeq, dSeq, LSeq, MSeq`). -/
theorem no_1extendible_intI3_with_r0_fixed_endo_k_shift_deviating_on_laver_orbit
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ (k : Nat) f, f ∈ vRank H → app r₀ f = f →
        (app f (app eSeq ∅) = app eSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app eSeq n) (app f (app eSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
          ∀ n, n ∈ omega V → app f (app eSeq n) ≠ app eSeq (Nat.rec n (fun _ => succ) k) → False) ∧
        (app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
          ∀ n, n ∈ omega V → app f (app dSeq n) ≠ app dSeq (Nat.rec n (fun _ => succ) k) → False) ∧
        (app f (app LSeq ∅) = app LSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app LSeq n) (app f (app LSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
          ∀ n, n ∈ omega V → app f (app LSeq n) ≠ app LSeq (Nat.rec n (fun _ => succ) k) → False) ∧
        (app f (app MSeq ∅) = app MSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app MSeq n) (app f (app MSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
          ∀ n, n ∈ omega V → app f (app MSeq n) ≠ app MSeq (Nat.rec n (fun _ => succ) k) → False) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, h6⟩ :=
    oneExtendible_w111_master oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun k f hfM hffix => ?_⟩
  obtain ⟨hE, hD, hL, hM⟩ := h6 k f hfM hffix
  exact ⟨fun h0 hm hu n hn hne => hne (hE h0 hm hu n hn),
         fun h0 hm hu n hn hne => hne (hD h0 hm hu n hn),
         fun h0 hm hu n hn hne => hne (hL h0 hm hu n hn),
         fun h0 hm hu n hn hne => hne (hM h0 hm hu n hn)⟩

end OneExtendibleTRLaverSuborbitAndPreimageRigidityCliff

/-! ## Section 5: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_fn_orbit_image_is_r0_shift_orbit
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ f, f ∈ vRank H → app r₀ f = f → ∀ n, n ∈ omega V →
          (op (app eSeq n) (app f (app eSeq n)) ∈ f →
            (∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
            app r₀ (app f (app eSeq n)) = app f (app eSeq (succ n))) ∧
          (op (app dSeq n) (app f (app dSeq n)) ∈ f →
            (∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
            app r₀ (app f (app dSeq n)) = app f (app dSeq (succ n))) ∧
          (op (app LSeq n) (app f (app LSeq n)) ∈ f →
            (∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
            app r₀ (app f (app LSeq n)) = app f (app LSeq (succ n))) ∧
          (op (app MSeq n) (app f (app MSeq n)) ∈ f →
            (∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
            app r₀ (app f (app MSeq n)) = app f (app MSeq (succ n))) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_fn_orbit_image_is_r0_shift_orbit oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_fn_into_pointwise_fixed_set_separating_laver_orbit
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ C f, C ∈ vRank H → (∀ y, y ∈ C → app r₀ y = y) →
          f ∈ vRank H → app r₀ f = f →
          (op (app eSeq ∅) (app f (app eSeq ∅)) ∈ f →
            (∀ z, z ∈ vRank H → op (app eSeq ∅) z ∈ f → z = app f (app eSeq ∅)) →
            app f (app eSeq ∅) ∈ C →
            ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app eSeq m) ≠ app f (app eSeq n) → False) ∧
          (op (app dSeq ∅) (app f (app dSeq ∅)) ∈ f →
            (∀ z, z ∈ vRank H → op (app dSeq ∅) z ∈ f → z = app f (app dSeq ∅)) →
            app f (app dSeq ∅) ∈ C →
            ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app dSeq m) ≠ app f (app dSeq n) → False) ∧
          (op (app LSeq ∅) (app f (app LSeq ∅)) ∈ f →
            (∀ z, z ∈ vRank H → op (app LSeq ∅) z ∈ f → z = app f (app LSeq ∅)) →
            app f (app LSeq ∅) ∈ C →
            ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app LSeq m) ≠ app f (app LSeq n) → False) ∧
          (op (app MSeq ∅) (app f (app MSeq ∅)) ∈ f →
            (∀ z, z ∈ vRank H → op (app MSeq ∅) z ∈ f → z = app f (app MSeq ∅)) →
            app f (app MSeq ∅) ∈ C →
            ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app f (app MSeq m) ≠ app f (app MSeq n) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_fn_into_pointwise_fixed_set_separating_laver_orbit oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_rel_fixed_param_preimage_postimage_zero_one_law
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ R a, R ∈ vRank H → app r₀ R = R → a ∈ vRank H → app r₀ a = a →
          ∀ n, n ∈ omega V →
            ((op (app eSeq n) a ∈ R ↔ op (app eSeq ∅) a ∈ R) ∧
             (op a (app eSeq n) ∈ R ↔ op a (app eSeq ∅) ∈ R)) ∧
            ((op (app dSeq n) a ∈ R ↔ op (app dSeq ∅) a ∈ R) ∧
             (op a (app dSeq n) ∈ R ↔ op a (app dSeq ∅) ∈ R)) ∧
            ((op (app LSeq n) a ∈ R ↔ op (app LSeq ∅) a ∈ R) ∧
             (op a (app LSeq n) ∈ R ↔ op a (app LSeq ∅) ∈ R)) ∧
            ((op (app MSeq n) a ∈ R ↔ op (app MSeq ∅) a ∈ R) ∧
             (op a (app MSeq n) ∈ R ↔ op a (app MSeq ∅) ∈ R)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_rel_fixed_param_preimage_postimage_zero_one_law oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_rel_and_fixed_param_splitting_laver_orbit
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ R a, R ∈ vRank H → app r₀ R = R → a ∈ vRank H → app r₀ a = a →
          ∀ m, m ∈ omega V → ∀ n, n ∈ omega V →
            ((op (app eSeq m) a ∈ R ∧ op (app eSeq n) a ∉ R → False) ∧
             (op a (app eSeq m) ∈ R ∧ op a (app eSeq n) ∉ R → False)) ∧
            ((op (app dSeq m) a ∈ R ∧ op (app dSeq n) a ∉ R → False) ∧
             (op a (app dSeq m) ∈ R ∧ op a (app dSeq n) ∉ R → False)) ∧
            ((op (app LSeq m) a ∈ R ∧ op (app LSeq n) a ∉ R → False) ∧
             (op a (app LSeq m) ∈ R ∧ op a (app LSeq n) ∉ R → False)) ∧
            ((op (app MSeq m) a ∈ R ∧ op (app MSeq n) a ∉ R → False) ∧
             (op a (app MSeq m) ∈ R ∧ op a (app MSeq n) ∉ R → False)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_rel_and_fixed_param_splitting_laver_orbit oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_laver_orbit_k_step_shift_indiscernibility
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ (k : Nat) R, R ∈ vRank H → app r₀ R = R → ∀ n, n ∈ omega V →
          (op (app eSeq n) (app eSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
           op (app eSeq ∅) (app eSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R) ∧
          (op (app dSeq n) (app dSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
           op (app dSeq ∅) (app dSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R) ∧
          (op (app LSeq n) (app LSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
           op (app LSeq ∅) (app LSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R) ∧
          (op (app MSeq n) (app MSeq (Nat.rec n (fun _ => succ) k)) ∈ R ↔
           op (app MSeq ∅) (app MSeq (Nat.rec ∅ (fun _ => succ) k)) ∈ R) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_laver_orbit_k_step_shift_indiscernibility oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_endo_k_shift_deviating_on_laver_orbit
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ (k : Nat) f, f ∈ vRank H → app r₀ f = f →
          (app f (app eSeq ∅) = app eSeq (Nat.rec ∅ (fun _ => succ) k) →
            (∀ n, n ∈ omega V → op (app eSeq n) (app f (app eSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
            ∀ n, n ∈ omega V → app f (app eSeq n) ≠ app eSeq (Nat.rec n (fun _ => succ) k) → False) ∧
          (app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) k) →
            (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
            ∀ n, n ∈ omega V → app f (app dSeq n) ≠ app dSeq (Nat.rec n (fun _ => succ) k) → False) ∧
          (app f (app LSeq ∅) = app LSeq (Nat.rec ∅ (fun _ => succ) k) →
            (∀ n, n ∈ omega V → op (app LSeq n) (app f (app LSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
            ∀ n, n ∈ omega V → app f (app LSeq n) ≠ app LSeq (Nat.rec n (fun _ => succ) k) → False) ∧
          (app f (app MSeq ∅) = app MSeq (Nat.rec ∅ (fun _ => succ) k) →
            (∀ n, n ∈ omega V → op (app MSeq n) (app f (app MSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
            ∀ n, n ∈ omega V → app f (app MSeq n) ≠ app MSeq (Nat.rec n (fun _ => succ) k) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_endo_k_shift_deviating_on_laver_orbit oκ oH ep cp hq cqc hcκ

end
end Bk
