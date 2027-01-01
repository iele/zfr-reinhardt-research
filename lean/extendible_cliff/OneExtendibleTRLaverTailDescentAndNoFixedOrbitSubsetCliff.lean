import OneExtendibleTRVSigmaOOmegaSqLaverTowerCliff

/-!
# Pure-`ZF` Wave 106: Single `1-ext(κ, H, p)` Witness Strictly Descending Laver Tail-Set Chain
# `T_k = r₀^k(Im(eSeq))` with Empty Intersection, No Nonempty `r₀`-Fixed Subset of `Im(eSeq)` or
# `Im(dSeq)`, & No `r₀`-Fixed Countably Complete Filter on `Im(eSeq)` Cliff!
(`Wave 106 Gen-216`, `Track XLIV`, `LW-656`)

57th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRLaverTailDescentAndNoFixedOrbitSubsetCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`e₀ := graph (vRank σ_O) (app r₀)`, `eSeq := iterOrdSeq r₀ e₀`,
`δ*` be the least ordinal in `σ_O` with `κ ⊆ δ* ∧ app r₀ δ* ≠ δ*`,
`dSeq := iterOrdSeq r₀ δ*`,
`ImE := repl (omega V) (app eSeq)`, `ImD := repl (omega V) (app dSeq)`, and
`TSeq := iterOrdSeq r₀ ImE`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_laver_tail_sets_strict_descending_empty_inter`** (Theorem 1):
   `ImE ∈ vRank H`, and for every `k ∈ omega V`:
   - `app TSeq k ∈ vRank H`,
   - `app eSeq k ∈ app TSeq k` AND `app eSeq k ∉ app TSeq (succ k)`,
   - `app TSeq (succ k) ⊆ app TSeq k` AND `app TSeq (succ k) ≠ app TSeq k`,
   - **Empty intersection**: `∀ x, (∀ k, k ∈ omega V → x ∈ app TSeq k) → False`.
2. **`no_1extendible_intI3_with_nonempty_r0_fixed_subset_of_laver_orbit`** (Theorem 2, `⊢ False`):
   - (a) For ANY `B ∈ vRank H` with `B ⊆ ImE`, `∃ x, x ∈ B`, and `app r₀ B = B`: `False`.
   - (b) For ANY `B ∈ vRank H` with `B ⊆ ImD`, `∃ x, x ∈ B`, and `app r₀ B = B`: `False`.
   - (c) In particular, `app r₀ ImE ≠ ImE` and `app r₀ ImD ≠ ImD`.
3. **`no_1extendible_intI3_with_r0_fixed_countably_complete_filter_containing_laver_orbit`**
   (Theorem 3, `⊢ False`):
   For ANY `r₀`-fixed filter/family `U ∈ vRank H` (`app r₀ U = U`, `∅ ∉ U`) such that
   `ImE ∈ U` and `U` is closed under countable intersections
   (`∀ S : V, IsFun S (omega V) U → sep (app S ∅) (fun x => ∀ k, k ∈ omega V → x ∈ app S k) ∈ U`),
   derive `False`.
4. **`Bk.ModelsZFAxioms.*` lifts** for all three main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRLaverTailDescentAndNoFixedOrbitSubsetCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementary-Embedding & Relativization Helpers over `vRank H` -/

private theorem isVM_tr216 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_216 {p : V → V → Prop}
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

private theorem up_emb2_216 {p : V → V → V → Prop}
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

private theorem up_emb3_216 {p : V → V → V → V → Prop}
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

private theorem elem_fixes_empty_216 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_216 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_216 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_216 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_216 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_216 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_216 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_216 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_216 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_216 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_216 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr216 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_216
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

private theorem elem_app_eq_216 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_216 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem isVM_tr216 UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_216 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem isVM_tr216 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_ord_self_sub_216 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hαH : α ∈ H) :
    α ⊆ app r α := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine oH.induction (fun β => β ⊆ app r β) (by definable) ?_ α hαH
  intro β hβH ih γ hγβ
  have oβ : Ord β := oH.mem hβH
  have hγH : γ ∈ H := oH.mem_trans hβH hγβ
  have hγ_le : γ ⊆ app r γ := ih γ hγβ
  have hγM : γ ∈ vRank H := ord_mem_vRank oH hγH
  have hβM : β ∈ vRank H := ord_mem_vRank oH hβH
  have hrγ_lt : app r γ ∈ app r β :=
    (er.toElemEmb.preserves hγM hβM).mp hγβ
  have o_rβ : Ord (app r β) :=
    (isOrdM_iff hTH (er.1.app hβM)).mp <|
      (up_emb1_216 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
        cH er hβM).mp ((isOrdM_iff hTH hβM).mpr oβ)
  have oγ : Ord γ := oH.mem hγH
  have o_rγ : Ord (app r γ) := o_rβ.mem hrγ_lt
  rcases oγ.trichotomy o_rγ with h | h | h
  · exact o_rβ.1 _ hrγ_lt _ h
  · rwa [h]
  · exact (mem_not_self _ (hγ_le _ h)).elim

private theorem elem_inj_216 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (heq : app r x = app r y) : x = y :=
  (up_emb2_216 (p := fun _ a b => a = b) (UP.eq UT.last.old .last) cH er hx hy).mpr heq

private theorem elem_op_mem_iff_216 {H r x y f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hf : f ∈ vRank H) :
    op x y ∈ f ↔ op (app r x) (app r y) ∈ app r f :=
  up_emb3_216 (p := fun _ x' y' f' => op x' y' ∈ f')
    (UP.opMem isVM_tr216 UT.last.old.old UT.last.old .last) cH er hx hy hf

private theorem elem_isFun_omega_app_eq_216 {H r g : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hgM : g ∈ vRank H) (hg_fun : IsFun g (omega V) (vRank H)) :
    (∀ n, n ∈ omega V → ∃ y, op n y ∈ app r g ∧ ∀ y', op n y' ∈ app r g → y' = y) ∧
    (∀ n, n ∈ omega V → ∀ y, op n y ∈ app r g → y = app r (app g n)) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hfixn := elem_fixes_mem_omega_216 cH er
  have huniq_val : ∀ n, n ∈ omega V → ∀ y, op n y ∈ app r g → y = app r (app g n) := by
    intro n hn y hy
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have hgnM : app g n ∈ vRank H := hg_fun.app hn
    have h := (up_emb3_216
      (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
      (UP.all (UP.imp (UP.opMem isVM_tr216 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hgM hnM hgnM).mp
      (fun z _ hz => (hg_fun.op_mem.mp hz).2)
    rw [hfixn n hn] at h
    have hopM : op n y ∈ vRank H := hTH _ (er.1.app hgM) _ hy
    have hpM : up n y ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
    have hyM : y ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
    exact h y hyM hy
  refine ⟨fun n hn => ?_, huniq_val⟩
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hgnM : app g n ∈ vRank H := hg_fun.app hn
  have hop_img : op n (app r (app g n)) ∈ app r g := by
    have h := (elem_op_mem_iff_216 cH er hnM hgnM hgM).mp (hg_fun.op_mem.mpr ⟨hn, rfl⟩)
    rwa [hfixn n hn] at h
  exact ⟨app r (app g n), hop_img, fun y hy => huniq_val n hn y hy⟩

private theorem elem_isFun_omega_mem_vRankH_216 {H r g : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hgM : g ∈ vRank H) (hg_fun : IsFun g (omega V) (vRank H)) :
    IsFun (app r g) (omega V) (vRank H) ∧
    (∀ n, n ∈ omega V → app (app r g) n = app r (app g n)) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_216 cH er
  have ⟨huniq_ex, huniq_val⟩ := elem_isFun_omega_app_eq_216 cH er hgM hg_fun
  have hrg_app : ∀ n, n ∈ omega V → app (app r g) n = app r (app g n) := fun n hn => by
    obtain ⟨y, hy, huniq⟩ := huniq_ex n hn
    have hdesc : app (app r g) n = y :=
      desc_eq (p := fun y' => op n y' ∈ app r g) hy huniq
    exact hdesc.trans (huniq_val n hn y hy)
  have dpUpEq : ∀ {Γ : Ctx V} (a b c : V → Γ.I → V),
      UT IsVModel Γ a → UT IsVModel Γ b → UT IsVModel Γ c →
      UP IsVModel Γ (fun M i => ∀ w, w ∈ M → (w ∈ c M i ↔ w = a M i ∨ w = b M i)) :=
    fun _ _ _ ha hb hc =>
      UP.all (UP.iff (UP.mem .last hc.old) (UP.or (UP.eq .last ha.old) (UP.eq .last hb.old)))
  have dpOpEq : ∀ {Γ : Ctx V} (a b c : V → Γ.I → V),
      UT IsVModel Γ a → UT IsVModel Γ b → UT IsVModel Γ c →
      UP IsVModel Γ (fun M i =>
        ∃ u, u ∈ M ∧ (∀ w, w ∈ M → (w ∈ u ↔ w = a M i ∨ w = a M i)) ∧
        ∃ v, v ∈ M ∧ (∀ w, w ∈ M → (w ∈ v ↔ w = a M i ∨ w = b M i)) ∧
        (∀ w, w ∈ M → (w ∈ c M i ↔ w = u ∨ w = v))) :=
    fun _ _ _ ha hb hc =>
      UP.ex (UP.and (dpUpEq _ _ _ ha.old ha.old .last)
        (UP.ex (UP.and (dpUpEq _ _ _ ha.old.old hb.old.old .last)
          (dpUpEq _ _ _ UT.last.old .last hc.old.old))))
  have dpDom : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ i.1.2 → ∃ n, n ∈ M ∧ n ∈ i.2 ∧ ∃ y, y ∈ M ∧
        ∃ u, u ∈ M ∧ (∀ w, w ∈ M → (w ∈ u ↔ w = n ∨ w = n)) ∧
        ∃ v, v ∈ M ∧ (∀ w, w ∈ M → (w ∈ v ↔ w = n ∨ w = y)) ∧
        (∀ w, w ∈ M → (w ∈ z ↔ w = u ∨ w = v))) :=
    UP.ball isVM_tr216 UT.last.old
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.ex (dpOpEq _ _ _ UT.last.old .last UT.last.old.old))))
  have hup_iff_eq : ∀ {a b c : V}, a ∈ vRank H → b ∈ vRank H → c ∈ vRank H →
      ((∀ w, w ∈ vRank H → (w ∈ c ↔ w = a ∨ w = b)) ↔ c = up a b) :=
    fun {a b c} ha hb hc =>
      ⟨fun h => ext fun w =>
          ⟨fun hw => mem_up.mpr ((h w (hTH _ hc _ hw)).mp hw),
           fun hw => (h w (by rcases mem_up.mp hw with rfl | rfl; exact ha; exact hb)).mpr (mem_up.mp hw)⟩,
       fun heq w _ => heq ▸ mem_up⟩
  have hsrc : ∀ z, z ∈ g → ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧
      ∃ u, u ∈ vRank H ∧ (∀ w, w ∈ vRank H → (w ∈ u ↔ w = n ∨ w = n)) ∧
      ∃ v, v ∈ vRank H ∧ (∀ w, w ∈ vRank H → (w ∈ v ↔ w = n ∨ w = y)) ∧
      (∀ w, w ∈ vRank H → (w ∈ z ↔ w = u ∨ w = v)) := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := hg_fun.mem.mp hz
    have hnM : n ∈ vRank H := hTH _ hwM _ hn
    have hyM : app g n ∈ vRank H := hg_fun.app hn
    have hoM : op n (app g n) ∈ vRank H := hTH _ hgM _ hz
    have huM : up n n ∈ vRank H := hTH _ hoM _ (mem_up.mpr (Or.inl rfl))
    have hvM : up n (app g n) ∈ vRank H := hTH _ hoM _ (mem_up.mpr (Or.inr rfl))
    exact ⟨n, hnM, hn, app g n, hyM,
      up n n, huM, (hup_iff_eq hnM hnM huM).mpr rfl,
      up n (app g n), hvM, (hup_iff_eq hnM hyM hvM).mpr rfl,
      (hup_iff_eq huM hvM hoM).mpr rfl⟩
  have himg := (up_emb2_216
    (p := fun M g' w' => ∀ z, z ∈ g' → ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧
      ∃ u, u ∈ M ∧ (∀ w, w ∈ M → (w ∈ u ↔ w = n ∨ w = n)) ∧
      ∃ v, v ∈ M ∧ (∀ w, w ∈ M → (w ∈ v ↔ w = n ∨ w = y)) ∧
      (∀ w, w ∈ M → (w ∈ z ↔ w = u ∨ w = v)))
    dpDom cH er hgM hwM).mp hsrc
  rw [hfixω] at himg
  have darg : T₁ (app (app r g)) := by definable
  refine ⟨⟨ext fun z => ?_, fun n hn => by rw [hrg_app n hn]; exact er.1.app (hg_fun.app hn)⟩, hrg_app⟩
  constructor
  · intro hz
    have hzM : z ∈ vRank H := hTH _ (er.1.app hgM) _ hz
    obtain ⟨n, hnM, hn, y, hyM, u, huM, hu_eq, v, hvM, hv_eq, hz_eq⟩ := himg z hz
    have hu' : u = up n n := (hup_iff_eq hnM hnM huM).mp hu_eq
    have hv' : v = up n y := (hup_iff_eq hnM hyM hvM).mp hv_eq
    have hze : z = op n y := by
      have h := (hup_iff_eq huM hvM hzM).mp hz_eq
      rwa [hu', hv'] at h
    rw [hze] at hz
    have hy_eq : y = app (app r g) n := (huniq_val n hn y hz).trans (hrg_app n hn).symm
    exact (mem_graph darg).mpr ⟨n, hn, by rw [hze, hy_eq]⟩
  · intro hz
    obtain ⟨n, hn, rfl⟩ := (mem_graph darg).mp hz
    rw [hrg_app n hn]
    have h := (elem_op_mem_iff_216 cH er
      (hTH _ hwM _ hn) (hg_fun.app hn) hgM).mp (hg_fun.op_mem.mpr ⟨hn, rfl⟩)
    rwa [elem_fixes_mem_omega_216 cH er n hn] at h

private theorem elem_range_omega_iff_216 {H r g S : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hgM : g ∈ vRank H) (hSM : S ∈ vRank H)
    (hg_fun : IsFun g (omega V) (vRank H))
    (hS_iff : ∀ y, y ∈ S ↔ ∃ n, n ∈ omega V ∧ y = app g n) :
    ∀ y, y ∈ app r S ↔ ∃ n, n ∈ omega V ∧ y = app r (app g n) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_216 cH er
  have ⟨_, huniq_val⟩ := elem_isFun_omega_app_eq_216 cH er hgM hg_fun
  have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ y, y ∈ i.1.1.2 → ∃ n, n ∈ M ∧ n ∈ i.1.2 ∧ op n y ∈ i.2) :=
    UP.ball isVM_tr216 UT.last.old.old
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
        (UP.opMem isVM_tr216 .last UT.last.old UT.last.old.old)))
  have hsrc : ∀ y, y ∈ S → ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ op n y ∈ g := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (hS_iff y).mp hy
    exact ⟨n, hTH _ hwM _ hn, hn, hg_fun.op_mem.mpr ⟨hn, rfl⟩⟩
  have himg := (up_emb3_216
    (p := fun M S' w' g' => ∀ y, y ∈ S' → ∃ n, n ∈ M ∧ n ∈ w' ∧ op n y ∈ g')
    dpFwd cH er hSM hwM hgM).mp hsrc
  rw [hfixω] at himg
  intro y
  constructor
  · intro hy
    obtain ⟨n, _, hn, hony⟩ := himg y hy
    exact ⟨n, hn, huniq_val n hn y hony⟩
  · rintro ⟨n, hn, rfl⟩
    have hgnM : app g n ∈ vRank H := hg_fun.app hn
    have hmem : app g n ∈ S := (hS_iff (app g n)).mpr ⟨n, hn, rfl⟩
    exact (er.toElemEmb.preserves hgnM hSM).mp hmem

/-! ## Section 2: Restricted Embeddings & `σ_O` Setup -/

private theorem elementary_restrict_fixed_rank_216 {H r lam : V}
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
    have h1 := (up_emb2_216 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
      ((isVRankM_iff hMH olam hlamM hVlamM).mpr rfl)
    rw [hfix] at h1
    exact (isVRankM_iff hMH olam (hfix ▸ er.1.app hlamM) (er.1.app hVlamM)).mp h1
  have hr'_fun : IsFun r' (vRank lam) (vRank lam) := by
    refine isFun_graph (by definable) fun x hx => ?_
    have hxM : x ∈ vRank H := hM _ hVlamM x hx
    have hmem : app r x ∈ app r (vRank lam) := (er.toElemEmb.preserves hxM hVlamM).mp hx
    rwa [hr_Vlam] at hmem
  exact ⟨hr'_fun, fun _ hx => app_graph (by definable) hx, hr_Vlam⟩

private theorem isFun_iter_on_fixed_set_216 {H r X e₀ : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hXM : X ∈ vRank H) (hXfix : app r X = X)
    (he₀M : e₀ ∈ vRank H) (he₀F : IsFun e₀ X X) :
    let eSeq := iterOrdSeq r e₀
    ∀ n, n ∈ omega V → app eSeq n ∈ vRank H ∧ IsFun (app eSeq n) X X := by
  intro eSeq
  have dr : T₁ (app r) := by definable
  have he_zero : app eSeq ∅ = e₀ := by unfold eSeq iterOrdSeq; rw [omegaRec_zero dr]
  have he_succ : ∀ n, n ∈ omega V → app eSeq (succ n) = app r (app eSeq n) := fun n hn => by
    unfold eSeq iterOrdSeq; rw [omegaRec_succ dr hn]
  refine omega_induction (fun n => app eSeq n ∈ vRank H ∧ IsFun (app eSeq n) X X)
    (by unfold eSeq iterOrdSeq; definable)
    ⟨he_zero ▸ he₀M, he_zero ▸ he₀F⟩ ?_
  intro n hn ⟨henM, henF⟩
  have hmem : app eSeq (succ n) ∈ vRank H := by rw [he_succ n hn]; exact er.1.app henM
  have hfun : IsFun (app eSeq (succ n)) X X := by
    rw [he_succ n hn]
    have hsrc : IsFunM (vRank H) (app eSeq n) X X :=
      (isFunM_iff (M := vRank H) (f := app eSeq n) (A := X) (B := X)).mpr
        ⟨fun z hz => by
            rw [henF.1] at hz
            obtain ⟨a, ha, rfl⟩ := (mem_graph (by definable)).mp hz
            exact ⟨a, ha, app (app eSeq n) a, henF.app ha, rfl⟩,
         fun a ha => ⟨app (app eSeq n) a, henF.app ha, henF.op_mem.mpr ⟨ha, rfl⟩,
            fun b' _ hb' => (henF.op_mem.mp hb').2⟩⟩
    have h := (up_emb2_216 (p := fun M f' X' => IsFunM M f' X' X')
      (UP.isFunM UT.last.old .last .last) cH er henM hXM).mp hsrc
    rw [hXfix] at h
    obtain ⟨hpair, htot⟩ := (isFunM_iff (M := vRank H) (f := app r (app eSeq n)) (A := X) (B := X)).mp h
    have happ_eq : ∀ a, a ∈ X → ∀ b, b ∈ X → op a b ∈ app r (app eSeq n) →
        app (app r (app eSeq n)) a = b := fun a ha b hb hab => by
      obtain ⟨b₀, hb₀, hmem₀, huniq₀⟩ := htot a ha
      have hbeq : b = b₀ := huniq₀ b hb hab
      subst hbeq
      exact desc_eq hmem₀ fun z hz => by
        obtain ⟨a', _, b', hb', heq⟩ := hpair (op a z) hz
        have hzeq := (op_inj heq).2
        exact huniq₀ z (hzeq ▸ hb') hz
    refine ⟨ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩, fun a ha => ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := hpair z hz
      exact (mem_graph (by definable)).mpr ⟨a, ha, by rw [happ_eq a ha b hb hz]⟩
    · obtain ⟨a, ha, rfl⟩ := (mem_graph (by definable)).mp hz
      obtain ⟨b, hb, hmem_b, _⟩ := htot a ha
      rwa [happ_eq a ha b hb hmem_b]
    · obtain ⟨b, hb, hmem_b, _⟩ := htot a ha
      rwa [happ_eq a ha b hb hmem_b]
  exact ⟨hmem, hfun⟩

private theorem sigmaO_props_216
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
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn =>
    hmemKS _ (hmem_all n hn)
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := hmem_all n hn
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_216 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
        have h0f : app r₀ ∅ = ∅ := elem_fixes_empty_216 cH er₀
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
  have hgρ_fun : IsFun (graph (omega V) ρ) (omega V) σ_O :=
    isFun_graph dρ hρ_mem_σ
  have hgρM : graph (omega V) ρ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσVH) _ (mem_funcs.mpr hgρ_fun)
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_216 cH er₀
  have hσ_fix : app r₀ σ_O = σ_O := by
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ β, β ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
      UP.ball isVM_tr216 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr216 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd_src : ∀ β, β ∈ σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) ρ ∧ β ∈ y := by
      intro β hβ
      obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      exact ⟨n, hTH _ hwM _ hn, hn, ρ n, hTH _ hσVH _ (hρ_mem_σ n hn),
        hgρ_fun.op_mem.mpr ⟨hn, (app_graph dρ hn).symm⟩, hβn⟩
    have hfwd := (up_emb3_216
      (p := fun M w' g' σ' => ∀ β, β ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
      dpFwd cH er₀ hwM hgρM hσVH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) ρ) → z = app r₀ (ρ n) := by
        have h := (up_emb3_216
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          (UP.all (UP.imp (UP.opMem isVM_tr216 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))) cH er₀ hgρM hnM hρnM).mp
          (fun z _ hz => (hgρ_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_216 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff β).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hβy⟩
    · obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun γ hγ => (hσ_iff γ).mpr ⟨n, hn, hγ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_216 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      have hβ_lt : β ∈ ρ (succ n) :=
        (hρ_ord (succ n) (succ_mem_omega hn)).1 _ (hasc n hn) _ hβn
      exact hsub_r β hβ_lt
  exact ⟨oσ, hσH, ⟨oσ, h0_mem_σ, hsucc_mem_σ⟩, hσ_fix, hρ_mem_σ, hρ_shift⟩

/-! ## Section 3: Generic Orbit-Tail Descent, No Fixed Subset, & No Countably Complete Filter -/

private def wAdd216 (k n : V) : V :=
  app (omegaRec k succ) n

private theorem wAdd216_zero (k : V) : wAdd216 k ∅ = k := by
  unfold wAdd216; exact omegaRec_zero (by definable)

private theorem wAdd216_succ {k n : V} (hn : n ∈ omega V) :
    wAdd216 k (succ n) = succ (wAdd216 k n) := by
  unfold wAdd216; exact omegaRec_succ (by definable) hn

private theorem wAdd216_omega_mem {k n : V} (hk : k ∈ omega V) (hn : n ∈ omega V) :
    wAdd216 k n ∈ omega V := by
  have d1 : D₁ (fun m => wAdd216 k m ∈ omega V) := by unfold wAdd216; definable
  exact omega_induction (fun m => wAdd216 k m ∈ omega V) d1 (by rw [wAdd216_zero]; exact hk)
    (fun m hm ihm => by rw [wAdd216_succ hm]; exact succ_mem_omega ihm) n hn

private theorem wAdd216_zero_left_omega {n : V} (hn : n ∈ omega V) : wAdd216 (∅ : V) n = n := by
  have d0 : D₁ (fun m => wAdd216 (∅ : V) m = m) := by unfold wAdd216; definable
  exact omega_induction (fun m => wAdd216 (∅ : V) m = m) d0 (wAdd216_zero (∅ : V))
    (fun m hm ihm => by rw [wAdd216_succ hm, ihm]) n hn

private theorem wAdd216_succ_left_omega {k n : V} (_hk : k ∈ omega V) (hn : n ∈ omega V) :
    wAdd216 (succ k) n = succ (wAdd216 k n) := by
  have d1 : D₁ (fun m => wAdd216 (succ k) m = succ (wAdd216 k m)) := by unfold wAdd216; definable
  exact omega_induction (fun m => wAdd216 (succ k) m = succ (wAdd216 k m)) d1
    (by rw [wAdd216_zero, wAdd216_zero])
    (fun m hm ihm => by rw [wAdd216_succ hm, wAdd216_succ hm, ihm]) n hn

private theorem wAdd216_le_left {k n : V} (_hk : k ∈ omega V) (hn : n ∈ omega V) :
    k ⊆ wAdd216 k n := by
  have d1 : D₁ (fun m => k ⊆ wAdd216 k m) := by unfold wAdd216; definable
  exact omega_induction (fun m => k ⊆ wAdd216 k m) d1
    (by rw [wAdd216_zero]; exact fun _ h => h)
    (fun m hm ihm x hx => by rw [wAdd216_succ hm]; exact mem_succ.mpr (Or.inl (ihm x hx))) n hn

private theorem orbit_pair_ne_of_lt_216 {f : V → V}
    (hpair : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → f m ≠ f n)
    {m n : V} (hm : m ∈ omega V) (hn : n ∈ omega V) (heq : f m = f n) : m = n := by
  rcases (ord_omega.mem hm).trichotomy (ord_omega.mem hn) with hlt | h | hgt
  · exact (hpair m hm n hn hlt heq).elim
  · exact h
  · exact (hpair n hn m hm hgt heq.symm).elim

private theorem orbit_tail_descent_generic_216 {H r f₀ : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hf_mem : ∀ n, n ∈ omega V → app (iterOrdSeq r f₀) n ∈ vRank H)
    (hg₀M : graph (omega V) (app (iterOrdSeq r f₀)) ∈ vRank H)
    (hImM : repl (omega V) (app (iterOrdSeq r f₀)) ∈ vRank H)
    (hpair : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n →
      app (iterOrdSeq r f₀) m ≠ app (iterOrdSeq r f₀) n) :
    let fSeq := iterOrdSeq r f₀
    let ImF := repl (omega V) (app fSeq)
    let TSeq := iterOrdSeq r ImF
    (∀ k, k ∈ omega V →
      app TSeq k ∈ vRank H ∧
      app fSeq k ∈ app TSeq k ∧
      app fSeq k ∉ app TSeq (succ k) ∧
      app TSeq (succ k) ⊆ app TSeq k ∧
      app TSeq (succ k) ≠ app TSeq k) ∧
    (∀ x, (∀ k, k ∈ omega V → x ∈ app TSeq k) → False) ∧
    (∀ B, B ∈ vRank H → B ⊆ ImF → (∃ x, x ∈ B) → app r B = B → False) ∧
    (∀ U, U ∈ vRank H → app r U = U → (∅ : V) ∉ U → ImF ∈ U →
      (∀ S, IsFun S (omega V) U →
        sep (app S ∅) (fun x => ∀ k, k ∈ omega V → x ∈ app S k) ∈ U) →
      False) := by
  intro fSeq ImF TSeq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dr : T₁ (app r) := by definable
  have df : T₁ (app fSeq) := by unfold fSeq iterOrdSeq; definable
  have hf_succ : ∀ n, n ∈ omega V → app fSeq (succ n) = app r (app fSeq n) := fun n hn => by
    unfold fSeq iterOrdSeq; exact omegaRec_succ dr hn
  have hT0 : app TSeq ∅ = ImF := by unfold TSeq iterOrdSeq; exact omegaRec_zero dr
  have hTsucc : ∀ k, k ∈ omega V → app TSeq (succ k) = app r (app TSeq k) := fun k hk => by
    unfold TSeq iterOrdSeq; exact omegaRec_succ dr hk
  have hIm_iff : ∀ y, y ∈ ImF ↔ ∃ n, n ∈ omega V ∧ y = app fSeq n := fun y => mem_repl df
  let g₀ := graph (omega V) (app fSeq)
  have hg₀_fun : IsFun g₀ (omega V) (vRank H) := isFun_graph df hf_mem
  have hg₀_eq : ∀ n, n ∈ omega V → app g₀ n = app fSeq n := fun n hn => app_graph df hn
  have hIm_iff_g : ∀ y, y ∈ ImF ↔ ∃ n, n ∈ omega V ∧ y = app g₀ n := fun y =>
    (hIm_iff y).trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, hy.trans (hg₀_eq n hn).symm⟩,
      fun ⟨n, hn, hy⟩ => ⟨n, hn, hy.trans (hg₀_eq n hn)⟩⟩
  have hrIm_iff : ∀ y, y ∈ app r ImF ↔ ∃ n, n ∈ omega V ∧ y = app fSeq (succ n) := fun y => by
    have h := elem_range_omega_iff_216 cH er hg₀M hImM hg₀_fun hIm_iff_g y
    refine h.trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩, fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩⟩
    · rw [hg₀_eq n hn, ← hf_succ n hn] at hy; exact hy
    · rw [hg₀_eq n hn, ← hf_succ n hn]; exact hy
  have hcore : ∀ k, k ∈ omega V →
      ∃ g, g ∈ vRank H ∧ IsFun g (omega V) (vRank H) ∧
        (∀ n, n ∈ omega V → app g n = app fSeq (wAdd216 k n)) ∧
        app TSeq k ∈ vRank H ∧
        (∀ y, y ∈ app TSeq k ↔ ∃ n, n ∈ omega V ∧ y = app fSeq (wAdd216 k n)) := by
    have dC : D₁ (fun k =>
      ∃ g, g ∈ vRank H ∧ IsFun g (omega V) (vRank H) ∧
        (∀ n, n ∈ omega V → app g n = app fSeq (wAdd216 k n)) ∧
        app TSeq k ∈ vRank H ∧
        (∀ y, y ∈ app TSeq k ↔ ∃ n, n ∈ omega V ∧ y = app fSeq (wAdd216 k n))) := by
      unfold TSeq fSeq iterOrdSeq wAdd216; definable
    refine omega_induction _ dC ?_ ?_
    · refine ⟨g₀, hg₀M, hg₀_fun, fun n hn => by
        rw [hg₀_eq n hn, wAdd216_zero_left_omega hn], by rwa [hT0], fun y => by
        rw [hT0]
        refine (hIm_iff y).trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩, fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩⟩
        · rwa [wAdd216_zero_left_omega hn]
        · rwa [wAdd216_zero_left_omega hn] at hy⟩
    · intro k hk ih
      obtain ⟨g, hgM, hg_fun, hg_eq, hTkM, hTk_iff⟩ := ih
      have hrgM : app r g ∈ vRank H := er.1.app hgM
      have ⟨hrg_fun, hrg_app⟩ := elem_isFun_omega_mem_vRankH_216 cH er hgM hg_fun
      have hrg_eq : ∀ n, n ∈ omega V → app (app r g) n = app fSeq (wAdd216 (succ k) n) := by
        intro n hn
        rw [hrg_app n hn, hg_eq n hn, ← hf_succ (wAdd216 k n) (wAdd216_omega_mem hk hn),
            wAdd216_succ_left_omega hk hn]
      have hTk_iff_g : ∀ y, y ∈ app TSeq k ↔ ∃ n, n ∈ omega V ∧ y = app g n := fun y =>
        (hTk_iff y).trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, hy.trans (hg_eq n hn).symm⟩,
          fun ⟨n, hn, hy⟩ => ⟨n, hn, hy.trans (hg_eq n hn)⟩⟩
      have hTskM : app TSeq (succ k) ∈ vRank H := by
        rw [hTsucc k hk]; exact er.1.app hTkM
      have hTsk_iff : ∀ y, y ∈ app TSeq (succ k) ↔
          ∃ n, n ∈ omega V ∧ y = app fSeq (wAdd216 (succ k) n) := fun y => by
        rw [hTsucc k hk]
        have h := elem_range_omega_iff_216 cH er hgM hTkM hg_fun hTk_iff_g y
        refine h.trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩, fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩⟩
        · rw [hg_eq n hn, ← hf_succ (wAdd216 k n) (wAdd216_omega_mem hk hn),
              ← wAdd216_succ_left_omega hk hn] at hy
          exact hy
        · rw [hg_eq n hn, ← hf_succ (wAdd216 k n) (wAdd216_omega_mem hk hn),
              ← wAdd216_succ_left_omega hk hn]
          exact hy
      exact ⟨app r g, hrgM, hrg_fun, hrg_eq, hTskM, hTsk_iff⟩
  have hobj : ∀ k, k ∈ omega V →
      app TSeq k ∈ vRank H ∧
      app fSeq k ∈ app TSeq k ∧
      app fSeq k ∉ app TSeq (succ k) ∧
      app TSeq (succ k) ⊆ app TSeq k ∧
      app TSeq (succ k) ≠ app TSeq k := by
    intro k hk
    obtain ⟨_, _, _, _, hTkM, hTk_iff⟩ := hcore k hk
    obtain ⟨_, _, _, _, _, hTsk_iff⟩ := hcore (succ k) (succ_mem_omega hk)
    have hsub : app TSeq (succ k) ⊆ app TSeq k := fun y hy => by
      obtain ⟨n, hn, rfl⟩ := (hTsk_iff y).mp hy
      have heq : wAdd216 (succ k) n = wAdd216 k (succ n) :=
        (wAdd216_succ_left_omega hk hn).trans (wAdd216_succ hn).symm
      rw [heq]
      exact (hTk_iff _).mpr ⟨succ n, succ_mem_omega hn, rfl⟩
    have hmem : app fSeq k ∈ app TSeq k :=
      (hTk_iff _).mpr ⟨∅, empty_mem_omega, by rw [wAdd216_zero]⟩
    have hnot : app fSeq k ∉ app TSeq (succ k) := fun h => by
      obtain ⟨n, hn, heq⟩ := (hTsk_iff _).mp h
      have hkeq : k = wAdd216 (succ k) n :=
        orbit_pair_ne_of_lt_216 hpair hk (wAdd216_omega_mem (succ_mem_omega hk) hn) heq
      have hle : succ k ⊆ wAdd216 (succ k) n := wAdd216_le_left (succ_mem_omega hk) hn
      rw [← hkeq] at hle
      exact mem_not_self k (hle k (self_mem_succ k))
    have hne : app TSeq (succ k) ≠ app TSeq k := fun e => hnot (e.symm ▸ hmem)
    exact ⟨hTkM, hmem, hnot, hsub, hne⟩
  have hempty : ∀ x, (∀ k, k ∈ omega V → x ∈ app TSeq k) → False := by
    intro x hx
    have hx0 : x ∈ ImF := by rw [← hT0]; exact hx ∅ empty_mem_omega
    obtain ⟨n, hn, rfl⟩ := (hIm_iff x).mp hx0
    exact (hobj n hn).2.2.1 (hx (succ n) (succ_mem_omega hn))
  have hno_fixed : ∀ B, B ∈ vRank H → B ⊆ ImF → (∃ x, x ∈ B) → app r B = B → False := by
    intro B hBM hBsub ⟨x, hxB⟩ hfixB
    let A : V := sep (omega V) (fun n => app fSeq n ∈ B)
    have dA : D₁ (fun n => app fSeq n ∈ B) := by unfold fSeq iterOrdSeq; definable
    have hAne : A ≠ ∅ := by
      obtain ⟨n, hn, rfl⟩ := (hIm_iff x).mp (hBsub x hxB)
      exact neEmpty_of_mem ((mem_sep dA).mpr ⟨hn, hxB⟩)
    obtain ⟨n₀, hn₀A, hn₀min⟩ := ord_omega.minimal (fun _ h => ((mem_sep dA).mp h).1) hAne
    have hn₀ω : n₀ ∈ omega V := ((mem_sep dA).mp hn₀A).1
    have hfn₀B : app fSeq n₀ ∈ B := ((mem_sep dA).mp hn₀A).2
    have hsub_r : app r B ⊆ app r ImF := by
      have htgt := (up_emb2_216 (UP.isSubM UT.last.old .last) cH er hBM hImM).mp
        ((isSubM_iff hTH hBM).mpr hBsub)
      exact (isSubM_iff hTH (er.1.app hBM)).mp htgt
    have hfn₀_rIm : app fSeq n₀ ∈ app r ImF := hsub_r _ (hfixB.symm ▸ hfn₀B)
    obtain ⟨m, hmω, heq⟩ := (hrIm_iff _).mp hfn₀_rIm
    have hn₀_eq : n₀ = succ m :=
      orbit_pair_ne_of_lt_216 hpair hn₀ω (succ_mem_omega hmω) heq
    have hrfm_B : app r (app fSeq m) ∈ app r B := by
      rw [← hf_succ m hmω, ← heq, hfixB]; exact hfn₀B
    have hfm_B : app fSeq m ∈ B := (er.toElemEmb.preserves (hf_mem m hmω) hBM).mpr hrfm_B
    have hmA : m ∈ A := (mem_sep dA).mpr ⟨hmω, hfm_B⟩
    have hmn₀ : m ∈ n₀ := by rw [hn₀_eq]; exact self_mem_succ m
    exact mem_not_self m (hn₀min m hmA m hmn₀)
  have hno_filter : ∀ U, U ∈ vRank H → app r U = U → (∅ : V) ∉ U → ImF ∈ U →
      (∀ S, IsFun S (omega V) U →
        sep (app S ∅) (fun x => ∀ k, k ∈ omega V → x ∈ app S k) ∈ U) →
      False := by
    intro U hUM hfixU h0notU hImU hcc
    have hTkU : ∀ k, k ∈ omega V → app TSeq k ∈ U := by
      have d1 : D₁ (fun k => app TSeq k ∈ U) := by unfold TSeq iterOrdSeq; definable
      refine omega_induction _ d1 (by rw [hT0]; exact hImU) ?_
      intro k hk ih
      rw [hTsucc k hk]
      have h := (er.toElemEmb.preserves (hobj k hk).1 hUM).mp ih
      rwa [hfixU] at h
    let S : V := graph (omega V) (app TSeq)
    have dT : T₁ (app TSeq) := by unfold TSeq iterOrdSeq; definable
    have hSfun : IsFun S (omega V) U := isFun_graph dT hTkU
    have hinterU : sep (app S ∅) (fun x => ∀ k, k ∈ omega V → x ∈ app S k) ∈ U := hcc S hSfun
    have hinter_eq : sep (app S ∅) (fun x => ∀ k, k ∈ omega V → x ∈ app S k) = ∅ := by
      refine ext fun x => ⟨fun hx => ?_, fun hx => (not_mem_empty x hx).elim⟩
      have hall : ∀ k, k ∈ omega V → x ∈ app S k := ((mem_sep (by definable)).mp hx).2
      exact (hempty x fun k hk => by
        have h := hall k hk
        rwa [app_graph dT hk] at h).elim
    rw [hinter_eq] at hinterU
    exact h0notU hinterU
  exact ⟨hobj, hempty, hno_fixed, hno_filter⟩

/-! ## Section 4: Master Wave 106 Setup & Main Theorems -/

private theorem oneExtendible_w106_master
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
      let e₀ := graph (vRank σ_O) (app r₀)
      let eSeq := iterOrdSeq r₀ e₀
      let dSeq := iterOrdSeq r₀ δstar
      let ImE := repl (omega V) (app eSeq)
      let ImD := repl (omega V) (app dSeq)
      let TSeq := iterOrdSeq r₀ ImE
      ImE ∈ vRank H ∧
      ImD ∈ vRank H ∧
      (∀ k, k ∈ omega V →
        app TSeq k ∈ vRank H ∧
        app eSeq k ∈ app TSeq k ∧
        app eSeq k ∉ app TSeq (succ k) ∧
        app TSeq (succ k) ⊆ app TSeq k ∧
        app TSeq (succ k) ≠ app TSeq k) ∧
      (∀ x, (∀ k, k ∈ omega V → x ∈ app TSeq k) → False) ∧
      (∀ B, B ∈ vRank H → B ⊆ ImE → (∃ x, x ∈ B) → app r₀ B = B → False) ∧
      (∀ B, B ∈ vRank H → B ⊆ ImD → (∃ x, x ∈ B) → app r₀ B = B → False) ∧
      (app r₀ ImE ≠ ImE ∧ app r₀ ImD ≠ ImD) ∧
      (∀ U, U ∈ vRank H → app r₀ U = U → (∅ : V) ∉ U → ImE ∈ U →
        (∀ S, IsFun S (omega V) U →
          sep (app S ∅) (fun x => ∀ k, k ∈ omega V → x ∈ app S k) ∈ U) →
        False) := by
  obtain ⟨_, hκH, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let e₀ : V := graph (vRank σ_O) (app r₀)
  let eSeq : V := iterOrdSeq r₀ e₀
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  obtain ⟨oσ, hσH, _, hσ_fix, hρ_mem_σ, hρ_shift⟩ :=
    sigmaO_props_216 oκ oH ep cp er₀ hfixκ hstep (fun n hn => (hmem_all n hn).1) hasc
  obtain ⟨he₀F, he₀_app, hVσ_fix⟩ := elementary_restrict_fixed_rank_216 cH er₀ oσ hσH hσ_fix
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  have he₀M : e₀ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hVσM hVσM) e₀ (mem_funcs.mpr he₀F)
  have he_all := isFun_iter_on_fixed_set_216 cH er₀ hVσM hVσ_fix he₀M he₀F
  have dr₀ : T₁ (app r₀) := by definable
  have he_zero : app eSeq ∅ = e₀ := by unfold eSeq iterOrdSeq; rw [omegaRec_zero dr₀]
  have he_succ : ∀ n, n ∈ omega V → app eSeq (succ n) = app r₀ (app eSeq n) := fun n hn => by
    unfold eSeq iterOrdSeq; rw [omegaRec_succ dr₀ hn]
  -- Construct least moved ordinal δ* ∈ σ_O with κ ⊆ δ*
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
  obtain ⟨δstar, hδS, hδmin⟩ := foundation hSne
  obtain ⟨hδσ, hκ_sub_δ, hδ_mov⟩ := (mem_sep (by definable)).mp hδS
  have oδ : Ord δstar := oσ.mem hδσ
  have hδH : δstar ∈ H := oH.mem_trans hσH hδσ
  have hδM : δstar ∈ vRank H := ord_mem_vRank oH hδH
  have hκ_lt_δ : κ ∈ δstar := by
    rcases oκ.trichotomy oδ with h | h | h
    · exact h
    · exact (hδ_mov (h ▸ hfixκ)).elim
    · exact (mem_not_self _ (hκ_sub_δ _ h)).elim
  have hδ_lt_rδ : δstar ∈ app r₀ δstar := by
    have hle : δstar ⊆ app r₀ δstar := elem_ord_self_sub_216 cH er₀ hδH
    have o_rδ : Ord (app r₀ δstar) :=
      (isOrdM_iff hTH (er₀.1.app hδM)).mp <|
        (up_emb1_216 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
          cH er₀ hδM).mp ((isOrdM_iff hTH hδM).mpr oδ)
    rcases oδ.trichotomy o_rδ with h | h | h
    · exact h
    · exact (hδ_mov h.symm).elim
    · exact (mem_not_self _ (hle _ h)).elim
  have hδ_least : ∀ α, α ∈ δstar → κ ⊆ α → app r₀ α = α := fun α hαδ hκα =>
    Classical.byContradiction fun hne =>
      hδmin α hαδ ((mem_sep (by definable)).mpr ⟨oσ.1 _ hδσ _ hαδ, hκα, hne⟩)
  let dSeq := iterOrdSeq r₀ δstar
  have hd_zero : app dSeq ∅ = δstar := by unfold dSeq iterOrdSeq; rw [omegaRec_zero dr₀]
  have hd_succ : ∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n) := fun n hn => by
    unfold dSeq iterOrdSeq; rw [omegaRec_succ dr₀ hn]
  have hchain : ∀ n, n ∈ omega V →
      app dSeq n ∈ σ_O ∧
      κ ∈ app dSeq n ∧
      app dSeq n ∈ app dSeq (succ n) ∧
      app (app eSeq n) (app dSeq n) ≠ app dSeq n ∧
      (∀ α, α ∈ app dSeq n → κ ⊆ α → app (app eSeq n) α = α) := by
    refine omega_induction
      (fun n => app dSeq n ∈ σ_O ∧ κ ∈ app dSeq n ∧ app dSeq n ∈ app dSeq (succ n) ∧
        app (app eSeq n) (app dSeq n) ≠ app dSeq n ∧
        (∀ α, α ∈ app dSeq n → κ ⊆ α → app (app eSeq n) α = α))
      (by unfold dSeq eSeq iterOrdSeq; definable) ?_ ?_
    · refine ⟨hd_zero ▸ hδσ, hd_zero ▸ hκ_lt_δ, ?_, ?_, ?_⟩
      · rw [hd_succ ∅ empty_mem_omega, hd_zero]; exact hδ_lt_rδ
      · rw [he_zero, hd_zero, he₀_app δstar (ord_mem_vRank oσ hδσ)]; exact hδ_mov
      · intro α hα hκα
        rw [hd_zero] at hα
        rw [he_zero, he₀_app α (ord_mem_vRank oσ (oσ.1 _ hδσ _ hα))]
        exact hδ_least α hα hκα
    · intro n hn ⟨hdσ, hκd, hd_lt, hmov, hleast⟩
      have hdM : app dSeq n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH hdσ)
      have hdsM : app dSeq (succ n) ∈ vRank H := by rw [hd_succ n hn]; exact er₀.1.app hdM
      have henM : app eSeq n ∈ vRank H := (he_all n hn).1
      have henF : IsFun (app eSeq n) (vRank σ_O) (vRank σ_O) := (he_all n hn).2
      have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
      have hds_σ : app dSeq (succ n) ∈ σ_O := by
        rw [hd_succ n hn]
        have h := (up_emb2_216 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er₀ hdM hσM).mp hdσ
        rwa [hσ_fix] at h
      have hκ_ds : κ ∈ app dSeq (succ n) := by
        rw [hd_succ n hn]
        have h := (up_emb2_216 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er₀ hκM hdM).mp hκd
        rwa [hfixκ] at h
      have hds_lt : app dSeq (succ n) ∈ app dSeq (succ (succ n)) := by
        rw [hd_succ (succ n) (succ_mem_omega hn)]
        have h := (er₀.toElemEmb.preserves hdM hdsM).mp hd_lt
        rwa [← hd_succ n hn] at h
      have hds_mov : app (app eSeq (succ n)) (app dSeq (succ n)) ≠ app dSeq (succ n) := by
        rw [he_succ n hn, hd_succ n hn]
        have hdVσ : app dSeq n ∈ vRank σ_O := ord_mem_vRank oσ hdσ
        have hyVσ : app (app eSeq n) (app dSeq n) ∈ vRank σ_O := henF.app hdVσ
        have hyM : app (app eSeq n) (app dSeq n) ∈ vRank H := hTH _ hVσM _ hyVσ
        have happ := elem_app_eq_216 cH er₀ henM hdM hyM (henF.op_mem.mpr ⟨hdVσ, rfl⟩)
          (fun z _ hz => (henF.op_mem.mp hz).2)
        rw [happ]
        intro heq
        exact hmov (elem_inj_216 cH er₀ hyM hdM heq)
      have hds_least : ∀ α, α ∈ app dSeq (succ n) → κ ⊆ α → app (app eSeq (succ n)) α = α := by
        have dpL : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ α, α ∈ i.1.2 →
              (∀ z, z ∈ M → z ∈ i.1.1.2 → z ∈ α) → op α α ∈ i.2) :=
          UP.ball isVM_tr216 UT.last.old
            (UP.imp (UP.all (UP.imp (UP.mem .last UT.last.old.old.old.old) (UP.mem .last UT.last.old)))
              (UP.opMem isVM_tr216 .last .last UT.last.old))
        have hsrc : ∀ α, α ∈ app dSeq n →
            (∀ z, z ∈ vRank H → z ∈ κ → z ∈ α) → op α α ∈ app eSeq n := by
          intro α hα hsub
          have hκα : κ ⊆ α := fun z hz => hsub z (hTH _ hκM _ hz) hz
          have hαVσ : α ∈ vRank σ_O := ord_mem_vRank oσ (oσ.1 _ hdσ _ hα)
          exact henF.op_mem.mpr ⟨hαVσ, (hleast α hα hκα).symm⟩
        have htgt := (up_emb3_216
          (p := fun M k' d' e' => ∀ α, α ∈ d' → (∀ z, z ∈ M → z ∈ k' → z ∈ α) → op α α ∈ e')
          dpL cH er₀ hκM hdM henM).mp hsrc
        rw [hfixκ, ← hd_succ n hn, ← he_succ n hn] at htgt
        intro α hα hκα
        have hop := htgt α hα (fun z _ hz => hκα z hz)
        exact ((he_all (succ n) (succ_mem_omega hn)).2.op_mem.mp hop).2.symm
      exact ⟨hds_σ, hκ_ds, hds_lt, hds_mov, hds_least⟩
  have hd_mono : ∀ n, n ∈ omega V → ∀ m, m ∈ n → app dSeq m ∈ app dSeq n := by
    refine omega_induction (fun n => ∀ m, m ∈ n → app dSeq m ∈ app dSeq n)
      (by unfold dSeq iterOrdSeq; definable)
      (fun m hm => (not_mem_empty m hm).elim) ?_
    intro n hn ih m hm
    rcases mem_succ.mp hm with hmn | rfl
    · exact (oσ.mem (hchain (succ n) (succ_mem_omega hn)).1).mem_trans
        (hchain n hn).2.2.1 (ih m hmn)
    · exact (hchain m hn).2.2.1
  -- Pairwise distinctness of dSeq and eSeq
  have hd_pair : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app dSeq m ≠ app dSeq n :=
    fun m hm n hn hmn heq => by
      have hlt := hd_mono n hn m hmn
      rw [heq] at hlt
      exact mem_not_self _ hlt
  have he_pair : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app eSeq m ≠ app eSeq n :=
    fun m hm n hn hmn heq => by
      have hd_lt : app dSeq m ∈ app dSeq n := hd_mono n hn m hmn
      have hκ_sub : κ ⊆ app dSeq m := (oσ.mem (hchain m hm).1).1 κ (hchain m hm).2.1
      have h1 : app (app eSeq m) (app dSeq m) = app (app eSeq n) (app dSeq m) := by rw [heq]
      have hfix := (hchain n hn).2.2.2.2 (app dSeq m) hd_lt hκ_sub
      exact (hchain m hm).2.2.2.1 (h1.trans hfix)
  -- Membership of graphs & ranges in vRank H
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfuncSpaceE_M : funcs (vRank σ_O) (vRank σ_O) ∈ vRank H :=
    vRank_limit_funcs oH cH.omega_mem cH.limit hVσM hVσM
  have he_in_space : ∀ n, n ∈ omega V → app eSeq n ∈ funcs (vRank σ_O) (vRank σ_O) :=
    fun n hn => mem_funcs.mpr (he_all n hn).2
  have hgE_M : graph (omega V) (app eSeq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hfuncSpaceE_M) _
      (mem_funcs.mpr (isFun_graph (by unfold eSeq iterOrdSeq; definable) he_in_space))
  let ImE := repl (omega V) (app eSeq)
  have hImE_M : ImE ∈ vRank H :=
    (vRank_limit_closed oH cH.omega_mem cH.limit).2.2.2.2 hfuncSpaceE_M fun y hy => by
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by unfold eSeq iterOrdSeq; definable)).mp hy
      exact he_in_space n hn
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O := fun n hn => (hchain n hn).1
  have hgD_M : graph (omega V) (app dSeq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσM) _
      (mem_funcs.mpr (isFun_graph (by unfold dSeq iterOrdSeq; definable) hd_in_σ))
  let ImD := repl (omega V) (app dSeq)
  have hImD_M : ImD ∈ vRank H :=
    (vRank_limit_closed oH cH.omega_mem cH.limit).2.2.2.2 hσM fun y hy => by
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by unfold dSeq iterOrdSeq; definable)).mp hy
      exact hd_in_σ n hn
  -- Apply generic descent theorem to eSeq and dSeq
  obtain ⟨hT_obj, hT_empty, hE_nofix, hE_nofilter⟩ :=
    orbit_tail_descent_generic_216 cH er₀ (fun n hn => (he_all n hn).1) hgE_M hImE_M he_pair
  obtain ⟨_, _, hD_nofix, _⟩ :=
    orbit_tail_descent_generic_216 cH er₀ (fun n hn => hTH _ hσM _ (hd_in_σ n hn)) hgD_M hImD_M hd_pair
  have hImE_ne : app r₀ ImE ≠ ImE := fun hfix =>
    hE_nofix ImE hImE_M (fun _ h => h)
      ⟨app eSeq ∅, (mem_repl (by unfold eSeq iterOrdSeq; definable)).mpr ⟨∅, empty_mem_omega, rfl⟩⟩
      hfix
  have hImD_ne : app r₀ ImD ≠ ImD := fun hfix =>
    hD_nofix ImD hImD_M (fun _ h => h)
      ⟨app dSeq ∅, (mem_repl (by unfold dSeq iterOrdSeq; definable)).mpr ⟨∅, empty_mem_omega, rfl⟩⟩
      hfix
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hImE_M, hImD_M,
    hT_obj, hT_empty, hE_nofix, hD_nofix, ⟨hImE_ne, hImD_ne⟩, hE_nofilter⟩

/-- **Theorem 1 (`Wave 106 Gen-216`)**:
From ONLY a single `1-ext(κ, H, p)` witness + `IsIntElem (vRank κ) q`, pure `ZF` proves that
`ImE := repl (omega V) (app eSeq) ∈ vRank H`, and the Laver tail-set chain
`TSeq := iterOrdSeq r₀ ImE` is a strictly descending `ω`-chain in `vRank H` with empty intersection. -/
theorem oneExtendible_intI3_laver_tail_sets_strict_descending_empty_inter
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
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
      let e₀ := graph (vRank σ_O) (app r₀)
      let eSeq := iterOrdSeq r₀ e₀
      let ImE := repl (omega V) (app eSeq)
      let TSeq := iterOrdSeq r₀ ImE
      ImE ∈ vRank H ∧
      (∀ k, k ∈ omega V →
        app TSeq k ∈ vRank H ∧
        app eSeq k ∈ app TSeq k ∧
        app eSeq k ∉ app TSeq (succ k) ∧
        app TSeq (succ k) ⊆ app TSeq k ∧
        app TSeq (succ k) ≠ app TSeq k) ∧
      (∀ x, (∀ k, k ∈ omega V → x ∈ app TSeq k) → False) := by
  obtain ⟨t₀, x₀, _, et₀, hx₀κ, hmov₀, hfixκ, hImE_M, _, hT_obj, hT_empty, _, _, _, _⟩ :=
    oneExtendible_w106_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hImE_M, hT_obj, hT_empty⟩

/-- **Theorem 2 (`Wave 106 Gen-216`, `⊢ False`)**:
No nonempty subset `B ∈ vRank H` of `ImE` OR `ImD` (finite or infinite) is fixed by `r₀`.
In particular, `app r₀ ImE ≠ ImE` and `app r₀ ImD ≠ ImD`. -/
theorem no_1extendible_intI3_with_nonempty_r0_fixed_subset_of_laver_orbit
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
      let e₀ := graph (vRank σ_O) (app r₀)
      let eSeq := iterOrdSeq r₀ e₀
      let dSeq := iterOrdSeq r₀ δstar
      let ImE := repl (omega V) (app eSeq)
      let ImD := repl (omega V) (app dSeq)
      (∀ B, B ∈ vRank H → B ⊆ ImE → (∃ x, x ∈ B) → app r₀ B = B → False) ∧
      (∀ B, B ∈ vRank H → B ⊆ ImD → (∃ x, x ∈ B) → app r₀ B = B → False) ∧
      app r₀ ImE ≠ ImE ∧
      app r₀ ImD ≠ ImD := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, hE_nofix, hD_nofix, ⟨hImE_ne, hImD_ne⟩, _⟩ :=
    oneExtendible_w106_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hE_nofix, hD_nofix, hImE_ne, hImD_ne⟩

/-- **Theorem 3 (`Wave 106 Gen-216`, `⊢ False`)**:
No `r₀`-fixed countably complete filter/family `U ∈ vRank H` (`app r₀ U = U`, `∅ ∉ U`)
can contain `ImE`. -/
theorem no_1extendible_intI3_with_r0_fixed_countably_complete_filter_containing_laver_orbit
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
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
      let e₀ := graph (vRank σ_O) (app r₀)
      let eSeq := iterOrdSeq r₀ e₀
      let ImE := repl (omega V) (app eSeq)
      ∀ U, U ∈ vRank H → app r₀ U = U → (∅ : V) ∉ U → ImE ∈ U →
        (∀ S, IsFun S (omega V) U →
          sep (app S ∅) (fun x => ∀ k, k ∈ omega V → x ∈ app S k) ∈ U) →
        False := by
  obtain ⟨t₀, x₀, _, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, _, _, _, hE_nofilter⟩ :=
    oneExtendible_w106_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hE_nofilter⟩

end OneExtendibleTRLaverTailDescentAndNoFixedOrbitSubsetCliff

/-! ## Section 5: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_laver_tail_sets_strict_descending_empty_inter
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
        let e₀ := graph (vRank σ_O) (app r₀)
        let eSeq := iterOrdSeq r₀ e₀
        let ImE := repl (omega V) (app eSeq)
        let TSeq := iterOrdSeq r₀ ImE
        ImE ∈ vRank H ∧
        (∀ k, k ∈ omega V →
          app TSeq k ∈ vRank H ∧
          app eSeq k ∈ app TSeq k ∧
          app eSeq k ∉ app TSeq (succ k) ∧
          app TSeq (succ k) ⊆ app TSeq k ∧
          app TSeq (succ k) ≠ app TSeq k) ∧
        (∀ x, (∀ k, k ∈ omega V → x ∈ app TSeq k) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_laver_tail_sets_strict_descending_empty_inter
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_nonempty_r0_fixed_subset_of_laver_orbit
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
        let e₀ := graph (vRank σ_O) (app r₀)
        let eSeq := iterOrdSeq r₀ e₀
        let dSeq := iterOrdSeq r₀ δstar
        let ImE := repl (omega V) (app eSeq)
        let ImD := repl (omega V) (app dSeq)
        (∀ B, B ∈ vRank H → B ⊆ ImE → (∃ x, x ∈ B) → app r₀ B = B → False) ∧
        (∀ B, B ∈ vRank H → B ⊆ ImD → (∃ x, x ∈ B) → app r₀ B = B → False) ∧
        app r₀ ImE ≠ ImE ∧
        app r₀ ImD ≠ ImD :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_nonempty_r0_fixed_subset_of_laver_orbit
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_countably_complete_filter_containing_laver_orbit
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
        let e₀ := graph (vRank σ_O) (app r₀)
        let eSeq := iterOrdSeq r₀ e₀
        let ImE := repl (omega V) (app eSeq)
        ∀ U, U ∈ vRank H → app r₀ U = U → (∅ : V) ∉ U → ImE ∈ U →
          (∀ S, IsFun S (omega V) U →
            sep (app S ∅) (fun x => ∀ k, k ∈ omega V → x ∈ app S k) ∈ U) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_countably_complete_filter_containing_laver_orbit
      oκ oH ep cp hq cqc hcκ

end
end Bk
