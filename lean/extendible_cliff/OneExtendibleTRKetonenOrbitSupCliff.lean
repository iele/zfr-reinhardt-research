import OneExtendibleTROrbitTailDescentCliff
import ExtendibleIntI3DoubleTowerAndKetonenSupCliff

/-!
# Pure-`ZF` Single `1-ext(κ, H, p)` Witness Ketonen-Rank Orbit Supremum `σ_O` Rigidity & No-`r₀`-Fixed Interval / Cofinal Sequence Cliff
(`Wave 91 Gen-201`, `Track XXIX`, `LW-611`)

42nd `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRKetonenOrbitSupCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From `oneExtendible_intI3_forces_strict_pow2_omega_chain` (Wave 89),
`oneExtendible_ketonenSup_ord_and_mem_target`, and
`oneExtendible_r0_fixes_ketonenSup` (giving `app r₀ (kRank κ κ) = kRank κ κ`),
define:
- `ρ (n : V) : V := app (kRank κ κ) (app uSeq n)` (`n ∈ omega V`),
- `σ_O : V := un (repl (omega V) ρ)`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_kRank_orbit_shift_and_sup_fixed`** (Theorem 1):
   - (a) `Ord σ_O`, `σ_O ⊆ ketonenSup κ`, `σ_O ∈ H`, `σ_O ∈ vRank H`,
     `∀ n ∈ omega V, ρ n ∈ σ_O`, `∀ n ∈ omega V, app r₀ (ρ n) = ρ (succ n)`,
     and `app r₀ σ_O = σ_O`.
   - (b) `σ_O` is a limit ordinal (`∅ ∈ σ_O ∧ ∀ α ∈ σ_O, succ α ∈ σ_O`).
2. **`no_1extendible_intI3_r0_fixed_ord_in_ketonen_orbit_interval`** (Theorem 2, `⊢ False`):
   - `∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False`.
   (Proof: least `n ∈ omega V` with `α ∈ ρ n` via `ord_omega.minimal`;
    since `ρ ∅ ⊆ α`, `n = succ m` with `ρ m ⊆ α`; then
    `α ∈ ρ (succ m) = app r₀ (ρ m) ⊆ app r₀ α = α`, contradicting `mem_not_self`.)
3. **`no_1extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_ketonen_orbit_sup`**,
   **`no_1extendible_intI3_with_r0_fixed_param_defining_ord_in_ketonen_orbit_interval`**, and
   **`no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_ketonen_orbit_interval`** (Theorem 3, `⊢ False`):
   - (a) No `r₀`-fixed function `f ∈ vRank H` with `IsFun f (omega V) σ_O` is cofinal in `σ_O`.
   - (b) No `r₀`-fixed parameter `a ∈ vRank H` uniquely defines any ordinal `α ∈ [ρ ∅, σ_O)` over `vRank H`.
   - (c) No nonempty `r₀`-fixed subset `S ∈ vRank H` of `[ρ ∅, σ_O)` exists.
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRKetonenOrbitSupCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Compact Elementarity Helpers over `vRank H` -/

private theorem up_emb2_201 {p : V → V → V → Prop}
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

private theorem up_emb3_201 {p : V → V → V → V → Prop}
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
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more)
      ((((), app r x), app r y), app r z) :=
    (((InM.nil _ ()).more (er.1.app hx)).more (er.1.app hy)).more (er.1.app hz)
  have hvM : ∀ k, v ((((), x), y), z) k ∈ vRank H := fun k =>
    match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz
  have h3 := er.2 φ (v ((((), x), y), z)) hvM
  have hfun : (fun k => app r (v ((((), x), y), z) k)) =
      v ((((), app r x), app r y), app r z) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem isVM_tr201 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem elem_op_mem_201 {H r x y f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hf : f ∈ vRank H) :
    op x y ∈ f ↔ op (app r x) (app r y) ∈ app r f :=
  up_emb3_201 (p := fun _ a b c => op a b ∈ c)
    (UP.opMem isVM_tr201 UT.last.old.old UT.last.old .last) cH er hx hy hf

private theorem elem_app_eq_201 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hop : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hop_r : op (app r x) (app r y) ∈ app r f :=
    (elem_op_mem_201 cH er hx hy hf).mp hop
  have huniq_r : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y := by
    have dp : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
      UP.all (UP.imp (UP.opMem isVM_tr201 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))
    exact (up_emb3_201 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      dp cH er hf hx hy).mp huniq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  refine desc_eq hop_r fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact huniq_r z hzM hz

private theorem elem_fixes_empty_201 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have oH : Ord H := cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem empty_mem_omega)
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more) v := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hsrc : φ.sat (vRank H) (fun _ => ∅) :=
    (hφ _ hMH ((), ∅) ((InM.nil _ ()).more h0M)).mpr (fun z _ hz => not_mem_empty z hz)
  have himg := (er.2 φ (fun _ => ∅) (fun _ => h0M)).mp hsrc
  have hno := (hφ _ hMH ((), app r ∅) ((InM.nil _ ()).more (er.1.app h0M))).mp himg
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_201 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_201 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_201 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_201 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_201 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_201 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_201 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_201 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have dp := UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last
    let v : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
    have hn : NamesU (Γ := (Ctx.nil V).more) v := by
      constructor; rintro _ (rfl | ⟨_, h, _⟩)
      · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
      · exact h.elim
    obtain ⟨φ, hφ⟩ := dp.compile hn
    have hsrc : φ.sat (vRank H) (fun _ => omega V) :=
      (hφ _ hMH ((), omega V) ((InM.nil _ ()).more hwM)).mpr ((isOrdM_iff hTH hwM).mpr ord_omega)
    have himg := (er.2 φ (fun _ => omega V) (fun _ => hwM)).mp hsrc
    exact (isOrdM_iff hTH (er.1.app hwM)).mp
      ((hφ _ hMH ((), app r (omega V)) ((InM.nil _ ()).more (er.1.app hwM))).mp himg)
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr201 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    let v : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
    have hn : NamesU (Γ := (Ctx.nil V).more) v := by
      constructor; rintro _ (rfl | ⟨_, h, _⟩)
      · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
      · exact h.elim
    obtain ⟨φ, hφ⟩ := dp.compile hn
    have hsrc : φ.sat (vRank H) (fun _ => omega V) :=
      (hφ _ hMH ((), omega V) ((InM.nil _ ()).more hwM)).mpr (fun x hx => by
        rcases omega_zero_or_succ hx with rfl | ⟨y, hy, rfl⟩
        · exact Or.inl fun z _ hz => not_mem_empty z hz
        · exact Or.inr ⟨y, hTH _ hwM y hy, hy, fun z _ => mem_succ⟩)
    have himg := (er.2 φ (fun _ => omega V) (fun _ => hwM)).mp hsrc
    have hrw := (hφ _ hMH ((), app r (omega V)) ((InM.nil _ ()).more (er.1.app hwM))).mp himg
    intro x hx
    rcases hrw x hx with h0 | ⟨y, hyM, hy, hs⟩
    · exact Or.inl h0
    · refine Or.inr ⟨y, hy, ext fun z => ⟨fun hz => (hs z (hTH _ (hTH _ (er.1.app hwM) x hx) z hz)).mp hz |> mem_succ.mpr,
        fun hz => ?_⟩⟩
      have hzM : z ∈ vRank H := by
        rcases mem_succ.mp hz with h' | rfl
        · exact hTH _ hyM z h'
        · exact hyM
      exact (hs z hzM).mpr (mem_succ.mp hz)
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

private theorem elem_mem_sub_pres_201 {H r a b : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hb : b ∈ vRank H) :
    (a ∈ b ↔ app r a ∈ app r b) ∧ (a ⊆ b ↔ app r a ⊆ app r b) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hmem := up_emb2_201 (p := fun _ x y => x ∈ y) (.mem UT.last.old .last) cH er ha hb
  have hsub := up_emb2_201 (UP.isSubM UT.last.old .last) cH er ha hb
  rw [isSubM_iff hTH ha, isSubM_iff hTH (er.1.app ha)] at hsub
  exact ⟨hmem, hsub⟩

private theorem elem_isFun_omega_app_201 {H r f n : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hfM : f ∈ vRank H) (hf : IsFun f (omega V) (vRank H)) (hn : n ∈ omega V) :
    app (app r f) n = app r (app f n) := by
  have oH : Ord H := cH.ord
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hfnM : app f n ∈ vRank H := hf.app hn
  have h := elem_app_eq_201 cH er hfM hnM hfnM (hf.op_mem.mpr ⟨hn, rfl⟩)
    (fun z _ hz => (hf.op_mem.mp hz).2)
  rwa [elem_fixes_mem_omega_201 cH er n hn] at h

private theorem elem_un_omega_repl_iff_201 {H r g σ : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hgM : g ∈ vRank H) (hσM : σ ∈ vRank H)
    (hg : IsFun g (omega V) (vRank H))
    (hσ_iff : ∀ α, α ∈ σ ↔ ∃ n, n ∈ omega V ∧ α ∈ app g n) :
    ∀ α, α ∈ app r σ ↔ ∃ n, n ∈ omega V ∧ α ∈ app r (app g n) := by
  have oH : Ord H := cH.ord
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_201 cH er
  have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ α, α ∈ i.2 →
        ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧
        ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ α ∈ y) :=
    UP.ball isVM_tr201 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem isVM_tr201 UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last)))))
  have hfwd : ∀ α, α ∈ app r σ → ∃ n, n ∈ omega V ∧ α ∈ app r (app g n) := by
    have hsrc : ∀ α, α ∈ σ → ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧
        ∃ y, y ∈ vRank H ∧ op n y ∈ g ∧ α ∈ y := by
      intro α hα
      obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      exact ⟨n, ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn), hn,
        app g n, hg.app hn, hg.op_mem.mpr ⟨hn, rfl⟩, hαn⟩
    have himg := (up_emb3_201
      (p := fun M w' g' σ' => ∀ α, α ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ α ∈ y)
      dpFwd cH er hwM hgM hσM).mp hsrc
    rw [hfixω] at himg
    intro α hα
    obtain ⟨n, _, hn, y, hyM, hony, hαy⟩ := himg α hα
    have hy_eq : y = app (app r g) n := by
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r g → z = app r (app g n) := by
        have hfnM := hg.app hn
        have hnM := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr201 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_201
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er hgM hnM hfnM).mp
          (fun z _ hz => (hg.op_mem.mp hz).2)
        rwa [elem_fixes_mem_omega_201 cH er n hn] at h
      exact (huniq y hyM hony).trans (elem_isFun_omega_app_201 cH er hgM hg hn).symm
    exact ⟨n, hn, by rw [hy_eq, elem_isFun_omega_app_201 cH er hgM hg hn] at hαy; exact hαy⟩
  have hbwd : ∀ α, (∃ n, n ∈ omega V ∧ α ∈ app r (app g n)) → α ∈ app r σ := by
    rintro α ⟨n, hn, hα⟩
    have hgnM : app g n ∈ vRank H := hg.app hn
    have hsub : app g n ⊆ σ := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
    have hsub_r : app r (app g n) ⊆ app r σ :=
      (elem_mem_sub_pres_201 cH er hgnM hσM).2.mp hsub
    exact hsub_r α hα
  exact fun α => ⟨hfwd α, hbwd α⟩

private theorem r0_fixes_no_ord_in_interval {κ H r₀ uSeq : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oKS : Ord (ketonenSup κ)) (hKSH : ketonenSup κ ∈ H)
    (hρ_KS : ∀ n, n ∈ omega V → app (kRank κ κ) (app uSeq n) ∈ ketonenSup κ)
    (hρ_shift : ∀ n, n ∈ omega V →
      app r₀ (app (kRank κ κ) (app uSeq n)) = app (kRank κ κ) (app uSeq (succ n))) :
    let ρ := fun n => app (kRank κ κ) (app uSeq n)
    let σ_O := un (repl (omega V) ρ)
    ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False := by
  have oH : Ord H := cH.ord
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  have dρ : T₁ ρ := by unfold ρ; definable
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hσ_iff : ∀ α, α ∈ σ_O ↔ ∃ n, n ∈ omega V ∧ α ∈ ρ n := fun α => by
    unfold σ_O
    exact ⟨fun h => by
        obtain ⟨s, hs, hαs⟩ := mem_un.mp h
        obtain ⟨n, hn, rfl⟩ := (mem_repl dρ).mp hs
        exact ⟨n, hn, hαs⟩,
      fun ⟨n, hn, hαn⟩ => mem_un.mpr ⟨ρ n, (mem_repl dρ).mpr ⟨n, hn, rfl⟩, hαn⟩⟩
  have hσ_sub_KS : σ_O ⊆ ketonenSup κ := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact oKS.1 (ρ n) (hρ_KS n hn) α hαn
  intro ρ σ_O α hρ0_sub hα_σ hfixα
  have hα_ord : Ord α := oKS.mem (hσ_sub_KS α hα_σ)
  have hαM : α ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hKSH (hσ_sub_KS α hα_σ))
  let A : V := sep (omega V) (fun n => α ∈ ρ n)
  have dA : D₁ (fun n => α ∈ ρ n) := by definable
  have hA_sub : A ⊆ omega V := fun n hn => (mem_sep dA).mp hn |>.1
  have hA_ne : A ≠ ∅ := fun h => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα_σ
    have hmem : n ∈ A := (mem_sep dA).mpr ⟨hn, hαn⟩
    rw [h] at hmem; exact not_mem_empty n hmem
  obtain ⟨n, hn_A, hmin⟩ := ord_omega.minimal hA_sub hA_ne
  obtain ⟨hn_ω, hα_n⟩ := (mem_sep dA).mp hn_A
  rcases omega_zero_or_succ hn_ω with rfl | ⟨m, hm_ω, rfl⟩
  · exact mem_not_self α (hρ0_sub α hα_n)
  · have hnot_m : α ∉ ρ m := fun hαm =>
      mem_not_self m (hmin m ((mem_sep dA).mpr ⟨hm_ω, hαm⟩) m (self_mem_succ m))
    have hρm_sub_α : ρ m ⊆ α := by
      rcases (hρ_ord m hm_ω).trichotomy hα_ord with hlt | heq | hgt
      · exact hα_ord.mem_subset hlt
      · exact heq ▸ fun _ h => h
      · exact (hnot_m hgt).elim
    have hρmM : ρ m ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hKSH (hρ_KS m hm_ω))
    have hsub_r : app r₀ (ρ m) ⊆ app r₀ α :=
      (elem_mem_sub_pres_201 cH er₀ hρmM hαM).2.mp hρm_sub_α
    rw [hρ_shift m hm_ω, hfixα] at hsub_r
    exact mem_not_self α (hsub_r α hα_n)

/-! ## Section 1: Theorem 1 — Ketonen-Rank Orbit Shift & Fixed Limit Supremum `σ_O` -/

/-- **Theorem 1 (`oneExtendible_intI3_kRank_orbit_shift_and_sup_fixed`)**:
    For a SINGLE `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
    letting `r₀ := app p t₀`, `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`,
    `ρ n := app (kRank κ κ) (app uSeq n)`, and `σ_O := un (repl (omega V) ρ)`:
    - (a) `Ord σ_O`, `σ_O ⊆ ketonenSup κ`, `σ_O ∈ H`, `σ_O ∈ vRank H`,
      `∀ n ∈ omega V, ρ n ∈ σ_O`, `∀ n ∈ omega V, app r₀ (ρ n) = ρ (succ n)`,
      and `app r₀ σ_O = σ_O`.
    - (b) `σ_O` is a limit ordinal (`∅ ∈ σ_O ∧ ∀ α ∈ σ_O, succ α ∈ σ_O`). -/
theorem oneExtendible_intI3_kRank_orbit_shift_and_sup_fixed {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let u := trace p κ κ
      let uSeq := iterOrdSeq r₀ u
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      Ord σ_O ∧
      σ_O ⊆ ketonenSup κ ∧
      σ_O ∈ H ∧
      σ_O ∈ vRank H ∧
      (∀ n, n ∈ omega V → ρ n ∈ σ_O) ∧
      (∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n)) ∧
      app r₀ σ_O = σ_O ∧
      (∅ : V) ∈ σ_O ∧
      (∀ α, α ∈ σ_O → succ α ∈ σ_O) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let u := trace p κ κ
  let uSeq := iterOrdSeq r₀ u
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have ⟨hrk_fix, _⟩ := oneExtendible_r0_fixes_ketonenSup oκ oH ep cp er₀ hfixκ
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hM : TransSet (vRank H) := trans_vRank oH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hκM)) (KW_sub κ κ)
  have hrk_fun : IsFun (kRank κ κ) (KW κ κ) (ketonenSup κ) := by
    have hrk_H : IsFun (kRank κ κ) (KW κ κ) H := Thin.bound cκ.thin oκ cH.thin oH hκH
    exact ⟨hrk_H.1, fun E hE => hmemKS E hE⟩
  have hrkM : kRank κ κ ∈ vRank H :=
    hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKWκM hKSM) (kRank κ κ) (mem_funcs.mpr hrk_fun)
  have dρ : T₁ ρ := by unfold ρ; definable
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn =>
    hmemKS _ (hmem_all n hn).1
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hM _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hM _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_201 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
  have hσ_iff : ∀ α, α ∈ σ_O ↔ ∃ n, n ∈ omega V ∧ α ∈ ρ n := fun α => by
    unfold σ_O
    constructor
    · intro h
      obtain ⟨s, hs, hαs⟩ := mem_un.mp h
      obtain ⟨n, hn, rfl⟩ := (mem_repl dρ).mp hs
      exact ⟨n, hn, hαs⟩
    · rintro ⟨n, hn, hαn⟩
      exact mem_un.mpr ⟨ρ n, (mem_repl dρ).mpr ⟨n, hn, rfl⟩, hαn⟩
  have hσ_ord : Ord σ_O := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
      exact (hσ_iff y).mpr ⟨n, hn, (hρ_ord n hn).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
      exact (hρ_ord n hn).2 x hxn a ha b hb
  have hσ_sub_KS : σ_O ⊆ ketonenSup κ := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact oKS.1 (ρ n) (hρ_KS n hn) α hαn
  have hσ_H : σ_O ∈ H := by
    rcases hσ_ord.trichotomy oKS with hlt | heq | hgt
    · exact oH.mem_trans hKSH hlt
    · exact heq ▸ hKSH
    · exfalso; exact mem_not_self _ (hσ_sub_KS _ hgt)
  have hσ_VH : σ_O ∈ vRank H := ord_mem_vRank oH hσ_H
  have hρ_mem_σ : ∀ n, n ∈ omega V → ρ n ∈ σ_O := fun n hn =>
    (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have h0_mem_σ : (∅ : V) ∈ σ_O := by
    have h01 : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
    have h0s : (∅ : V) ∈ ρ (succ ∅) := by
      rcases (ord_omega.mem empty_mem_omega).trichotomy (hρ_ord ∅ empty_mem_omega) with hlt | heq | hgt
      · exact (hρ_ord (succ ∅) (succ_mem_omega empty_mem_omega)).1 (ρ ∅) h01 ∅ hlt
      · rwa [← heq] at h01
      · exact (not_mem_empty _ hgt).elim
    exact (hσ_iff ∅).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, h0s⟩
  have hsucc_mem_σ : ∀ α, α ∈ σ_O → succ α ∈ σ_O := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have hsn_ord : Ord (ρ (succ n)) := hρ_ord (succ n) (succ_mem_omega hn)
    have hsucc_sub : succ α ⊆ ρ n := fun z hz => by
      rcases mem_succ.mp hz with h | rfl
      · exact (hρ_ord n hn).1 α hαn z h
      · exact hαn
    have hsucc_in : succ α ∈ ρ (succ n) := by
      rcases (hσ_ord.mem hα).succ.trichotomy (hρ_ord n hn) with hlt | heq | hgt
      · exact hsn_ord.1 (ρ n) (hasc n hn) (succ α) hlt
      · rw [heq]; exact hasc n hn
      · exact (mem_not_self _ (hsucc_sub _ hgt)).elim
    exact (hσ_iff (succ α)).mpr ⟨succ n, succ_mem_omega hn, hsucc_in⟩
  have hg_fun : IsFun (graph (omega V) ρ) (omega V) (vRank H) :=
    isFun_graph dρ (fun n hn => hM _ hKSM _ (hρ_KS n hn))
  have hgM : graph (omega V) ρ ∈ vRank H := by
    have hωM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
    have hF : funcs (omega V) (ketonenSup κ) ∈ vRank H :=
      vRank_limit_funcs oH cH.omega_mem cH.limit hωM hKSM
    exact hM _ hF _ (mem_funcs.mpr (isFun_graph dρ hρ_KS))
  have hσ_iff_g : ∀ α, α ∈ σ_O ↔ ∃ n, n ∈ omega V ∧ α ∈ app (graph (omega V) ρ) n := fun α =>
    (hσ_iff α).trans ⟨fun ⟨n, hn, h⟩ => ⟨n, hn, by rwa [app_graph dρ hn]⟩,
      fun ⟨n, hn, h⟩ => ⟨n, hn, by rwa [app_graph dρ hn] at h⟩⟩
  have hσ_fix : app r₀ σ_O = σ_O := by
    have hiff := elem_un_omega_repl_iff_201 cH er₀ hgM hσ_VH hg_fun hσ_iff_g
    refine ext fun α => ⟨fun hα => ?_, fun hα => ?_⟩
    · obtain ⟨n, hn, hα'⟩ := (hiff α).mp hα
      rw [app_graph dρ hn, hρ_shift n hn] at hα'
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hα'⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_s : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      refine (hiff α).mpr ⟨n, hn, ?_⟩
      rwa [app_graph dρ hn, hρ_shift n hn]
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hσ_ord, hσ_sub_KS, hσ_H, hσ_VH,
    hρ_mem_σ, hρ_shift, hσ_fix, h0_mem_σ, hsucc_mem_σ⟩

/-! ## Section 2: Theorem 2 — No `r₀`-Fixed Ordinal in `[ρ ∅, σ_O)` -/

/-- **Theorem 2 (`no_1extendible_intI3_r0_fixed_ord_in_ketonen_orbit_interval`)**:
    In pure `ZF`, for a SINGLE `1-ext(κ, H, p)` witness and `IsIntElem (vRank κ) q`,
    `r₀ := app p t₀` fixes **NO** ordinal in `[ρ ∅, σ_O)`. -/
theorem no_1extendible_intI3_r0_fixed_ord_in_ketonen_orbit_interval {κ H p q c : V}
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
      ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, _, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have ⟨hrk_fix, _⟩ := oneExtendible_r0_fixes_ketonenSup oκ oH ep cp er₀ hfixκ
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hM : TransSet (vRank H) := trans_vRank oH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hκM)) (KW_sub κ κ)
  have hrk_fun : IsFun (kRank κ κ) (KW κ κ) (ketonenSup κ) := by
    have hrk_H : IsFun (kRank κ κ) (KW κ κ) H := Thin.bound cκ.thin oκ cH.thin oH hκH
    exact ⟨hrk_H.1, fun E hE => hmemKS E hE⟩
  have hrkM : kRank κ κ ∈ vRank H :=
    hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKWκM hKSM) (kRank κ κ) (mem_funcs.mpr hrk_fun)
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn =>
    hmemKS _ (hmem_all n hn).1
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hM _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hM _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_201 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ,
    r0_fixes_no_ord_in_interval cH er₀ oKS hKSH hρ_KS hρ_shift⟩

/-! ## Section 3: Theorem 3 — No `r₀`-Fixed Cofinal `ω`-Sequence, Parameter-Definable Ordinal, or Nonempty Subset in `[ρ ∅, σ_O)` -/

/-- **Theorem 3a (`no_1extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_ketonen_orbit_sup`)**:
    No `r₀`-fixed function `f ∈ vRank H` with `IsFun f (omega V) σ_O` is cofinal in `σ_O`. -/
theorem no_1extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_ketonen_orbit_sup {κ H p q c : V}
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
      ∀ f, f ∈ vRank H → IsFun f (omega V) σ_O → app r₀ f = f →
        (∀ β, β ∈ σ_O → ∃ n, n ∈ omega V ∧ β ∈ app f n) → False := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hM : TransSet (vRank H) := trans_vRank oH
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  obtain ⟨t₁, x₁, et₁, hx₁κ, hmov₁, hfixκ₁, _, hstep₁, hmem_all₁, _, hasc₁, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₁ := app p t₁
  let uSeq₁ := iterOrdSeq r₁ (trace p κ κ)
  let ρ₁ : V → V := fun n => app (kRank κ κ) (app uSeq₁ n)
  let σ₁ : V := un (repl (omega V) ρ₁)
  have er₁ : Elementary (vRank H) r₁ := oneExtendible_push_elementary oκ oH ep cp et₁
  have ⟨hrk_fix₁, _⟩ := oneExtendible_r0_fixes_ketonenSup oκ oH ep cp er₁ hfixκ₁
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hκM)) (KW_sub κ κ)
  have hrk_fun : IsFun (kRank κ κ) (KW κ κ) (ketonenSup κ) := by
    have hrk_H : IsFun (kRank κ κ) (KW κ κ) H := Thin.bound cκ.thin oκ cH.thin oH hκH
    exact ⟨hrk_H.1, fun E hE => hmemKS E hE⟩
  have hrkM : kRank κ κ ∈ vRank H :=
    hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKWκM hKSM) (kRank κ κ) (mem_funcs.mpr hrk_fun)
  have hρ₁_KS : ∀ n, n ∈ omega V → ρ₁ n ∈ ketonenSup κ := fun n hn =>
    hmemKS _ (hmem_all₁ n hn).1
  have hρ₁_shift : ∀ n, n ∈ omega V → app r₁ (ρ₁ n) = ρ₁ (succ n) := fun n hn => by
    have hu_kw : app uSeq₁ n ∈ KW κ κ := (hmem_all₁ n hn).1
    have huM : app uSeq₁ n ∈ vRank H := hM _ hKWκM _ hu_kw
    have hρM : ρ₁ n ∈ vRank H := hM _ hKSM _ (hρ₁_KS n hn)
    have h := elem_app_eq_201 cH er₁ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix₁, ← hstep₁ n hn] at h
    exact h.symm
  have hnofix₁ := r0_fixes_no_ord_in_interval cH er₁ oKS hKSH hρ₁_KS hρ₁_shift
  have dρ₁ : T₁ ρ₁ := by unfold ρ₁; definable
  have hρ0_σ₁ : ρ₁ ∅ ∈ σ₁ :=
    mem_un.mpr ⟨ρ₁ (succ ∅), (mem_repl dρ₁).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, rfl⟩,
      hasc₁ ∅ empty_mem_omega⟩
  have hσ₁_ord : Ord σ₁ := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨s, hs, hxs⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl dρ₁).mp hs
      exact mem_un.mpr ⟨ρ₁ n, (mem_repl dρ₁).mpr ⟨n, hn, rfl⟩, (oKS.mem (hρ₁_KS n hn)).1 x hxs y hy⟩
    · obtain ⟨s, hs, hxs⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl dρ₁).mp hs
      exact (oKS.mem (hρ₁_KS n hn)).2 x hxs a ha b hb
  have hσ₁_sub_KS : σ₁ ⊆ ketonenSup κ := fun α hα => by
    obtain ⟨s, hs, hαs⟩ := mem_un.mp hα
    obtain ⟨n, hn, rfl⟩ := (mem_repl dρ₁).mp hs
    exact oKS.1 (ρ₁ n) (hρ₁_KS n hn) α hαs
  have hσ₁_VH : σ₁ ∈ vRank H := by
    rcases hσ₁_ord.trichotomy oKS with hlt | heq | hgt
    · exact ord_mem_vRank oH (oH.mem_trans hKSH hlt)
    · exact heq ▸ hKSM
    · exact (mem_not_self _ (hσ₁_sub_KS _ hgt)).elim
  refine ⟨t₁, x₁, et₁, hx₁κ, hmov₁, hfixκ₁, fun f hfM hf_fun hfixf hcof => ?_⟩
  obtain ⟨n, hn_ω, hlt⟩ := hcof (ρ₁ ∅) hρ0_σ₁
  have hfn_σ₁ : app f n ∈ σ₁ := hf_fun.app hn_ω
  have hfn_sub : ρ₁ ∅ ⊆ app f n := (hσ₁_ord.mem hfn_σ₁).mem_subset hlt
  have hf_VH : IsFun f (omega V) (vRank H) := ⟨hf_fun.1, fun m hm => hM _ hσ₁_VH _ (hf_fun.app hm)⟩
  have hfix_fn : app r₁ (app f n) = app f n := by
    have h := elem_isFun_omega_app_201 cH er₁ hfM hf_VH hn_ω
    rw [hfixf] at h
    exact h.symm
  exact hnofix₁ (app f n) hfn_sub hfn_σ₁ hfix_fn

/-- **Theorem 3b (`no_1extendible_intI3_with_r0_fixed_param_defining_ord_in_ketonen_orbit_interval`)**:
    No `r₀`-fixed parameter `a ∈ vRank H` uniquely defines any ordinal `α ∈ [ρ ∅, σ_O)`
    over `vRank H` via any first-order formula `φ : Formula (Fin 2)`. -/
theorem no_1extendible_intI3_with_r0_fixed_param_defining_ord_in_ketonen_orbit_interval {κ H p q c : V}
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
      ∀ (α a : V) (φ : Formula (Fin 2)),
        ρ ∅ ⊆ α → α ∈ σ_O →
        a ∈ vRank H → app r₀ a = a →
        φ.sat (vRank H) (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => α) →
        (∀ β, β ∈ vRank H → φ.sat (vRank H) (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => β) → β = α) →
        False := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, _, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have ⟨hrk_fix, _⟩ := oneExtendible_r0_fixes_ketonenSup oκ oH ep cp er₀ hfixκ
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hM : TransSet (vRank H) := trans_vRank oH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hκM)) (KW_sub κ κ)
  have hrk_fun : IsFun (kRank κ κ) (KW κ κ) (ketonenSup κ) := by
    have hrk_H : IsFun (kRank κ κ) (KW κ κ) H := Thin.bound cκ.thin oκ cH.thin oH hκH
    exact ⟨hrk_H.1, fun E hE => hmemKS E hE⟩
  have hrkM : kRank κ κ ∈ vRank H :=
    hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKWκM hKSM) (kRank κ κ) (mem_funcs.mpr hrk_fun)
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn =>
    hmemKS _ (hmem_all n hn).1
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hM _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hM _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_201 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
  have hnofix := r0_fixes_no_ord_in_interval cH er₀ oKS hKSH hρ_KS hρ_shift
  have dρ : T₁ ρ := by unfold ρ; definable
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, fun α a φ hρ0 hα_σ ha hfixa hsat huniq => ?_⟩
  have hα_KS : α ∈ ketonenSup κ := by
    obtain ⟨s, hs, hαs⟩ := mem_un.mp hα_σ
    obtain ⟨n, hn, rfl⟩ := (mem_repl dρ).mp hs
    exact oKS.1 (ρ n) (hρ_KS n hn) α hαs
  have hαM : α ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hKSH hα_KS)
  let env : Fin 2 → V := fun | ⟨0, _⟩ => a | ⟨1, _⟩ => α
  have himg := (er₀.2 φ env (fun | ⟨0, _⟩ => ha | ⟨1, _⟩ => hαM)).mp hsat
  have hfun : (fun i : Fin 2 => app r₀ (env i)) = (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => app r₀ α) := by
    funext i; match i with | ⟨0, _⟩ => exact hfixa | ⟨1, _⟩ => rfl
  rw [hfun] at himg
  exact hnofix α hρ0 hα_σ (huniq (app r₀ α) (er₀.1.app hαM) himg)

/-- **Theorem 3c (`no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_ketonen_orbit_interval`)**:
    No nonempty `r₀`-fixed subset `S ∈ vRank H` of `[ρ ∅, σ_O)` exists. -/
theorem no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_ketonen_orbit_interval {κ H p q c : V}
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
      ∀ S, S ∈ vRank H →
        (∀ α, α ∈ S → ρ ∅ ⊆ α ∧ α ∈ σ_O) →
        (∃ α, α ∈ S) →
        app r₀ S = S → False := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, _, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have ⟨hrk_fix, _⟩ := oneExtendible_r0_fixes_ketonenSup oκ oH ep cp er₀ hfixκ
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hM : TransSet (vRank H) := trans_vRank oH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hκM)) (KW_sub κ κ)
  have hrk_fun : IsFun (kRank κ κ) (KW κ κ) (ketonenSup κ) := by
    have hrk_H : IsFun (kRank κ κ) (KW κ κ) H := Thin.bound cκ.thin oκ cH.thin oH hκH
    exact ⟨hrk_H.1, fun E hE => hmemKS E hE⟩
  have hrkM : kRank κ κ ∈ vRank H :=
    hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKWκM hKSM) (kRank κ κ) (mem_funcs.mpr hrk_fun)
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn =>
    hmemKS _ (hmem_all n hn).1
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hM _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hM _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_201 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
  have hnofix := r0_fixes_no_ord_in_interval cH er₀ oKS hKSH hρ_KS hρ_shift
  have dρ : T₁ ρ := by unfold ρ; definable
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, fun S hSM hSsub hSne hfixS => ?_⟩
  have hS_KS : S ⊆ ketonenSup κ := fun α hαS => by
    obtain ⟨_, hα_σ⟩ := hSsub α hαS
    obtain ⟨s, hs, hαs⟩ := mem_un.mp hα_σ
    obtain ⟨n, hn, rfl⟩ := (mem_repl dρ).mp hs
    exact oKS.1 (ρ n) (hρ_KS n hn) α hαs
  have hS_ne : S ≠ ∅ := fun h => by
    obtain ⟨α, hαS⟩ := hSne; rw [h] at hαS; exact not_mem_empty α hαS
  obtain ⟨α₀, hα₀S, hmin⟩ := oKS.minimal hS_KS hS_ne
  have ⟨hρ0_α₀, hα₀_σ⟩ := hSsub α₀ hα₀S
  have hα₀M : α₀ ∈ vRank H := hM _ hSM α₀ hα₀S
  have dpMin : UP IsVModel (Ctx.nil V).more.more
      (fun _ i => i.2 ∈ i.1.2 ∧ ∀ y, y ∈ i.1.2 → y ∉ i.2) :=
    UP.and (UP.mem .last UT.last.old)
      (UP.ball isVM_tr201 UT.last.old (UP.neg (UP.mem .last UT.last.old)))
  have hsrc : α₀ ∈ S ∧ ∀ y, y ∈ S → y ∉ α₀ :=
    ⟨hα₀S, fun y hyS hyα => mem_not_self y (hmin y hyS y hyα)⟩
  have himg := (up_emb2_201
    (p := fun _ S' x' => x' ∈ S' ∧ ∀ y, y ∈ S' → y ∉ x')
    dpMin cH er₀ hSM hα₀M).mp hsrc
  rw [hfixS] at himg
  have hα₀_ord : Ord α₀ := oKS.mem (by
    obtain ⟨s, hs, hαs⟩ := mem_un.mp hα₀_σ
    obtain ⟨n, hn, rfl⟩ := (mem_repl dρ).mp hs
    exact oKS.1 (ρ n) (hρ_KS n hn) α₀ hαs)
  have hrα₀_ord : Ord (app r₀ α₀) := oKS.mem (by
    have ⟨_, h_σ⟩ := hSsub (app r₀ α₀) himg.1
    obtain ⟨s, hs, hαs⟩ := mem_un.mp h_σ
    obtain ⟨n, hn, rfl⟩ := (mem_repl dρ).mp hs
    exact oKS.1 (ρ n) (hρ_KS n hn) (app r₀ α₀) hαs)
  have hfixα₀ : app r₀ α₀ = α₀ := by
    rcases hrα₀_ord.trichotomy hα₀_ord with hlt | heq | hgt
    · exact (mem_not_self (app r₀ α₀) (hmin (app r₀ α₀) himg.1 (app r₀ α₀) hlt)).elim
    · exact heq
    · exact (himg.2 α₀ hα₀S hgt).elim
  exact hnofix α₀ hρ0_α₀ hα₀_σ hfixα₀

/-! ## Section 4: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_kRank_orbit_shift_and_sup_fixed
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
        let u := trace p κ κ
        let uSeq := iterOrdSeq r₀ u
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        Ord σ_O ∧
        σ_O ⊆ ketonenSup κ ∧
        σ_O ∈ H ∧
        σ_O ∈ vRank H ∧
        (∀ n, n ∈ omega V → ρ n ∈ σ_O) ∧
        (∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n)) ∧
        app r₀ σ_O = σ_O ∧
        (∅ : V) ∈ σ_O ∧
        (∀ α, α ∈ σ_O → succ α ∈ σ_O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_kRank_orbit_shift_and_sup_fixed oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_r0_fixed_ord_in_ketonen_orbit_interval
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
        ∀ α, ρ ∅ ⊆ α → α ∈ σ_O → app r₀ α = α → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_r0_fixed_ord_in_ketonen_orbit_interval oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_ketonen_orbit_sup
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
        ∀ f, f ∈ vRank H → IsFun f (omega V) σ_O → app r₀ f = f →
          (∀ β, β ∈ σ_O → ∃ n, n ∈ omega V ∧ β ∈ app f n) → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_cofinal_omega_seq_in_ketonen_orbit_sup oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_param_defining_ord_in_ketonen_orbit_interval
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
        ∀ (α a : V) (φ : Formula (Fin 2)),
          ρ ∅ ⊆ α → α ∈ σ_O →
          a ∈ vRank H → app r₀ a = a →
          φ.sat (vRank H) (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => α) →
          (∀ β, β ∈ vRank H → φ.sat (vRank H) (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => β) → β = α) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_param_defining_ord_in_ketonen_orbit_interval oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_ketonen_orbit_interval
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
        ∀ S, S ∈ vRank H →
          (∀ α, α ∈ S → ρ ∅ ⊆ α ∧ α ∈ σ_O) →
          (∃ α, α ∈ S) →
          app r₀ S = S → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_ketonen_orbit_interval oκ oH ep cp hq cqc hcκ

end OneExtendibleTRKetonenOrbitSupCliff
end
end Bk
