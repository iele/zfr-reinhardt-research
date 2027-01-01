import OneExtendibleTRVSigmaOPlusOmegaLaverTowerCliff
import OneExtendibleTRVSigmaOOmegaSqAndFodorCliff

/-!
# Pure-`ZF` Wave 105: Single `1-ext(κ, H, p)` Witness Transfinite `V_{σ_O + ω²}` Laver Tower `M_n`
# Acting Directly on `L_n ∈ V_{σ_O + ω²}`, Left Self-Distributivity, Diagonal Self-Application,
# & `L_n ∘ L_n = L_{n+1} ∘ L_n` Square-to-Shift on `V_{σ_O + ω}` Cliff!
(`Wave 105 Gen-215`, `Track XLIII`, `LW-653`)

56th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRVSigmaOOmegaSqLaverTowerCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

Building directly on Wave 104 (`OneExtendibleTRVSigmaOPlusOmegaLaverTowerCliff`) and
Wave 96 (`OneExtendibleTRVSigmaOOmegaSqAndFodorCliff`):
From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`σ_ω := sigmaOPlusOmega σ_O`, `σ_sq := sigmaOPlusOmegaSq σ_O`,
`L₀ := graph (vRank σ_ω) (app r₀)`, `LSeq := iterOrdSeq r₀ L₀`,
`M₀ := graph (vRank σ_sq) (app r₀)`, `MSeq := iterOrdSeq r₀ M₀`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_forces_laver_tower_on_VsigmaO_omega_sq_acting_on_LSeq`**
   (Theorem 1): For every `n ∈ omega V`:
   - `app MSeq n ∈ vRank H ∧ Elementary (vRank σ_sq) (app MSeq n)`,
   - `app LSeq n ∈ vRank σ_sq`,
   - `∀ x, x ∈ vRank σ_ω → app (app MSeq n) x = app (app LSeq n) x`,
   - **Shift, Left Self-Distributivity, & Diagonal Self-Application on `LSeq` inside `V_{σ_O + ω²}`**:
     - `app (app MSeq ∅) (app LSeq n) = app LSeq (succ n)`,
     - `∀ k ∈ omega V, app (app MSeq ∅) (app (app MSeq k) (app LSeq n)) = app (app MSeq (succ k)) (app (app MSeq ∅) (app LSeq n)) ∧ app (app MSeq ∅) (app (app MSeq k) (app LSeq n)) = app (app MSeq (succ k)) (app LSeq (succ n))`,
     - `app (app MSeq n) (app LSeq n) = app LSeq (succ n)`.
2. **`oneExtendible_intI3_laver_square_to_shift_on_VsigmaO_plus_omega_and_MSeq_aperiodicity`**
   (Theorem 2):
   - **Square-to-Shift Identity on ALL of `V_{σ_O + ω}`**:
     `∀ n ∈ omega V, ∀ x ∈ vRank σ_ω, app (app LSeq n) (app (app LSeq n) x) = app (app LSeq (succ n)) (app (app LSeq n) x)`,
   - **Exact Laver Conjugation on ALL of `V_{σ_O + ω²}`**:
     `∀ n ∈ omega V, ∀ x ∈ vRank σ_sq, app (app MSeq ∅) (app (app MSeq n) x) = app (app MSeq (succ n)) (app (app MSeq ∅) x)`,
   - **Aperiodicity / Pairwise Distinctness**:
     `∀ m n ∈ omega V, m ∈ n → app MSeq m ≠ app MSeq n`.
3. **`no_1extendible_intI3_with_idempotent_fixed_or_commuting_laver_on_VsigmaO_omega_sq`**
   (Theorem 3, `⊢ False`): For every `n ∈ omega V`:
   - (a) Anti-Idempotence: `app (app MSeq n) (app LSeq n) = app LSeq n → False`,
   - (b) Non-`r₀`-Fixedness: `app r₀ (app MSeq n) = app MSeq n → False`,
   - (c) Adjacent Non-Commutativity on `vRank σ_sq`:
     `(∀ x ∈ vRank σ_sq, app (app MSeq (succ n)) (app (app MSeq n) x) = app (app MSeq n) (app (app MSeq (succ n)) x)) → False`.
4. **`Bk.ModelsZFAxioms.*` lifts** for all three main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRVSigmaOOmegaSqLaverTowerCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementary-Embedding & Relativization Helpers over `vRank H` -/

private theorem isVM_tr215 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_215 {p : V → V → Prop}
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

private theorem up_emb2_215 {p : V → V → V → Prop}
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

private theorem up_emb3_215 {p : V → V → V → V → Prop}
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

private theorem elem_fixes_empty_215 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_215 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_215 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_215 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_215 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_215 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_215 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_215 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_215 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_215 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_215 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr215 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_215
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

private theorem elem_app_eq_215 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_215 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem isVM_tr215 UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_215 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem isVM_tr215 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_ord_self_sub_215 {H r α : V} (cH : ClosedRank H)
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
      (up_emb1_215 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
        cH er hβM).mp ((isOrdM_iff hTH hβM).mpr oβ)
  have oγ : Ord γ := oH.mem hγH
  have o_rγ : Ord (app r γ) := o_rβ.mem hrγ_lt
  rcases oγ.trichotomy o_rγ with h | h | h
  · exact o_rβ.1 _ hrγ_lt _ h
  · rwa [h]
  · exact (mem_not_self _ (hγ_le _ h)).elim

private theorem elem_inj_215 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (heq : app r x = app r y) : x = y :=
  (up_emb2_215 (p := fun _ a b => a = b) (UP.eq UT.last.old .last) cH er hx hy).mpr heq

private def swapTop2_215 {ι : Type} : Option (Option ι) → Option (Option ι)
  | none => some none
  | some none => none
  | some (some i) => some (some i)

private def Formula.rel2_215 : {ι : Type} → Formula ι → Formula (Option ι)
  | _, .mem i j => .mem (some i) (some j)
  | _, .eq i j => .eq (some i) (some j)
  | _, .neg φ => .neg φ.rel2_215
  | _, .and φ ψ => .and φ.rel2_215 ψ.rel2_215
  | _, .all φ => .all (.imp (.mem none (some none)) (φ.rel2_215.ren swapTop2_215))

private theorem sat_ren_local_215 {M : V} {α β : Type} (φ : Formula α)
    (f : α → β) (v : β → V) :
    (φ.ren f).sat M v ↔ φ.sat M (v ∘ f) := by
  induction φ generalizing β with
  | mem _ _ => rfl
  | eq _ _ => rfl
  | neg φ ih => exact not_congr (ih f v)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ f v) (ih₂ f v)
  | all φ ih =>
    simp only [Formula.ren, Formula.sat]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    have heq : extendEnv v x ∘ Option.map f = extendEnv (v ∘ f) x := by
      funext a; cases a <;> rfl
    exact (ih (Option.map f) (extendEnv v x)).trans (by rw [heq])

private theorem Formula.sat_rel2_215 {M N : V} (hM : TransSet M) (hMN : M ∈ N)
    (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.sat M v ↔ φ.rel2_215.sat N (extendEnv v M))
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel2_215 hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel2_215 hM hMN hN φ v hv) (Formula.sat_rel2_215 hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel2_215, Formula.sat, Formula.sat_imp]
      constructor
      · intro h x _ hxM
        refine (sat_ren_local_215 (M := N) φ.rel2_215 swapTop2_215
          (extendEnv (extendEnv v M) x)).mpr ?_
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_215) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel2_215 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mp (h x hxM)
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := (sat_ren_local_215 (M := N) φ.rel2_215 swapTop2_215
          (extendEnv (extendEnv v M) x)).mp (h x hxN hxM)
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2_215) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel2_215 hM hMN hN φ (extendEnv v x)
          (fun | none => hxM | some i => hv i)).mpr h1

private theorem elementary_restrict_fixed_rank_215 {H r lam : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (olam : Ord lam) (hlamH : lam ∈ H) (hfix : app r lam = lam) :
    let r' := graph (vRank lam) (app r)
    Elementary (vRank lam) r' ∧ (∀ x, x ∈ vRank lam → app r' x = app r x) ∧
    app r (vRank lam) = vRank lam := by
  intro r'
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hM : TransSet (vRank H) := trans_vRank cH.ord
  have hlamM : lam ∈ vRank H := ord_mem_vRank cH.ord hlamH
  have hVlamM : vRank lam ∈ vRank H := vRank_mem_vRank cH.ord hlamH
  have hr_Vlam : app r (vRank lam) = vRank lam := by
    have h1 := (up_emb2_215 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
      ((isVRankM_iff hMH olam hlamM hVlamM).mpr rfl)
    rw [hfix] at h1
    exact (isVRankM_iff hMH olam (hfix ▸ er.1.app hlamM) (er.1.app hVlamM)).mp h1
  have hr'_fun : IsFun r' (vRank lam) (vRank lam) := by
    refine isFun_graph (by definable) fun x hx => ?_
    have hxM : x ∈ vRank H := hM _ hVlamM x hx
    have hmem : app r x ∈ app r (vRank lam) := (er.toElemEmb.preserves hxM hVlamM).mp hx
    rwa [hr_Vlam] at hmem
  have happ : ∀ x, x ∈ vRank lam → app r' x = app r x :=
    fun _ hx => app_graph (by definable) hx
  have helem : ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ vRank lam) →
      (φ.sat (vRank lam) v ↔ φ.sat (vRank lam) (fun i => app r' (v i))) := by
    intro ι φ v hv
    have hL := Formula.sat_rel2_215 (trans_vRank olam) hVlamM hM φ v hv
    have hv' : ∀ i, app r' (v i) ∈ vRank lam := fun i => hr'_fun.app (hv i)
    have hR := Formula.sat_rel2_215 (trans_vRank olam) hVlamM hM φ (fun i => app r' (v i)) hv'
    have hvM : ∀ i, extendEnv v (vRank lam) i ∈ vRank H := fun
      | none => hVlamM
      | some i => hM _ hVlamM _ (hv i)
    have hmid := er.2 φ.rel2_215 (extendEnv v (vRank lam)) hvM
    have heq : (fun i => app r (extendEnv v (vRank lam) i)) =
        extendEnv (fun i => app r' (v i)) (vRank lam) := by
      funext i; cases i with
      | none => exact hr_Vlam
      | some j => exact (happ (v j) (hv j)).symm
    rw [heq] at hmid
    exact hL.trans (hmid.trans hR.symm)
  exact ⟨⟨hr'_fun, helem⟩, happ, hr_Vlam⟩

/-! ## Section 2: Pushing `Elementary X e` Along `iterOrdSeq r e₀` via Pure `ZF` -/

private def updFn215 {ι : Type} [DecidableEq ι] (v : ι → V) (a : ι) (x : V) : ι → V :=
  fun b => if b = a then x else v b

private def Formula.finVars215 : {ι : Type} → Formula ι → List ι
  | _, .mem i j => [i, j]
  | _, .eq i j => [i, j]
  | _, .neg φ => φ.finVars215
  | _, .and φ ψ => φ.finVars215 ++ ψ.finVars215
  | _, .all φ => φ.finVars215.filterMap id

private theorem Formula.sat_congr215 {M : V} {ι : Type} (φ : Formula ι)
    {v w : ι → V} (h : ∀ i, i ∈ φ.finVars215 → v i = w i) :
    φ.sat M v ↔ φ.sat M w := by
  induction φ with
  | mem i j =>
    simp only [Formula.sat]
    rw [h i (by simp [Formula.finVars215]), h j (by simp [Formula.finVars215])]
  | eq i j =>
    simp only [Formula.sat]
    rw [h i (by simp [Formula.finVars215]), h j (by simp [Formula.finVars215])]
  | neg φ ih => exact not_congr (ih h)
  | and φ ψ ih₁ ih₂ =>
    exact and_congr
      (ih₁ fun i hi => h i (List.mem_append_left _ hi))
      (ih₂ fun i hi => h i (List.mem_append_right _ hi))
  | all φ ih =>
    simp only [Formula.sat]
    refine forall_congr' fun x => imp_congr_right fun _ => ih fun a ha => ?_
    cases a with
    | none => rfl
    | some i =>
      exact h i (List.mem_filterMap.mpr ⟨some i, ha, rfl⟩)

private theorem UP_formulaSat215 {ι : Type} (φ : Formula ι)
    (hTr : ∀ M : V, IsVModel M → TransSet M) :
    ∀ {Γ : Ctx V} (X : V → Γ.I → V) (_ : UT IsVModel Γ X)
      (v : ι → V → Γ.I → V) (_ : ∀ a, UT IsVModel Γ (v a)),
      UP IsVModel Γ (fun M i => φ.sat (X M i) (fun a => v a M i)) := by
  induction φ with
  | mem i j => intro Γ X _ v hv; exact UP.mem (hv i) (hv j)
  | eq i j => intro Γ X _ v hv; exact UP.eq (hv i) (hv j)
  | neg φ ih => intro Γ X hX v hv; exact UP.neg (ih X hX v hv)
  | and φ ψ ih₁ ih₂ => intro Γ X hX v hv; exact UP.and (ih₁ X hX v hv) (ih₂ X hX v hv)
  | all φ ih =>
    intro Γ X hX v hv
    refine UP.ball hTr hX ?_
    have h := ih (Γ := Γ.more) (fun M p => X M p.1) hX.old
      (fun a => match a with
        | none => fun _ p => p.2
        | some i => fun M p => v i M p.1)
      (fun a => match a with
        | none => UT.last
        | some i => (hv i).old)
    have heq : (fun M (i : Γ.more.I) => Formula.sat (X M i.1) φ (fun a =>
        (match a with
          | none => fun _ (p : Γ.more.I) => p.2
          | some j => fun M (p : Γ.more.I) => v j M p.1) M i)) =
      (fun M (i : Γ.more.I) => Formula.sat (X M i.1) φ (extendEnv (fun a => v a M i.1) i.2)) := by
      funext M i; congr 1; funext a; cases a <;> rfl
    rwa [heq] at h

private theorem DP_formulaSat215 {ι : Type} (φ : Formula ι) :
    ∀ {Γ : Ctx V} (X : Γ.I → V) (_ : DT Γ X)
      (v : ι → Γ.I → V) (_ : ∀ a, DT Γ (v a)),
      DP Γ (fun i => φ.sat (X i) (fun a => v a i)) := by
  induction φ with
  | mem i j => intro Γ X _ v hv; exact DP.mem (hv i) (hv j)
  | eq i j => intro Γ X _ v hv; exact DP.eq (hv i) (hv j)
  | neg φ ih => intro Γ X hX v hv; exact DP.neg (ih X hX v hv)
  | and φ ψ ih₁ ih₂ => intro Γ X hX v hv; exact DP.and (ih₁ X hX v hv) (ih₂ X hX v hv)
  | all φ ih =>
    intro Γ X hX v hv
    refine DP.all (DP.imp (DP.mem .last hX.old) ?_)
    have h := ih (Γ := Γ.more) (fun p => X p.1) hX.old
      (fun a => match a with
        | none => fun p => p.2
        | some i => fun p => v i p.1)
      (fun a => match a with
        | none => DT.last
        | some i => (hv i).old)
    have heq : (fun (i : Γ.more.I) => Formula.sat (X i.1) φ (fun a =>
        (match a with
          | none => fun (p : Γ.more.I) => p.2
          | some j => fun (p : Γ.more.I) => v j p.1) i)) =
      (fun (i : Γ.more.I) => Formula.sat (X i.1) φ (extendEnv (fun a => v a i.1) i.2)) := by
      funext i; congr 1; funext a; cases a <;> rfl
    rwa [heq] at h

private def evalRelSat215 {ι : Type} [DecidableEq ι] (L : List ι) (φ : Formula ι)
    (X e : V) : (ι → V) → (ι → V) → Prop :=
  match L with
  | [] => fun v w => φ.sat X v ↔ φ.sat X w
  | a :: rest => fun v w =>
    ∀ x, x ∈ X → ∀ y, y ∈ X → op x y ∈ e →
      evalRelSat215 rest φ X e (updFn215 v a x) (updFn215 w a y)

private theorem UP_evalRelSat215 {ι : Type} [DecidableEq ι]
    (L : List ι) (φ : Formula ι) :
    ∀ {Γ : Ctx V} (X e : V → Γ.I → V) (_ : UT IsVModel Γ X) (_ : UT IsVModel Γ e)
      (v w : ι → V → Γ.I → V) (_ : ∀ a, UT IsVModel Γ (v a)) (_ : ∀ a, UT IsVModel Γ (w a)),
      UP IsVModel Γ (fun M i => evalRelSat215 L φ (X M i) (e M i) (fun a => v a M i) (fun a => w a M i)) := by
  induction L with
  | nil =>
    intro Γ X e hX he v w hv hw
    exact UP.iff
      (UP_formulaSat215 φ isVM_tr215 X hX v hv)
      (UP_formulaSat215 φ isVM_tr215 X hX w hw)
  | cons a rest ih =>
    intro Γ X e hX he v w hv hw
    dsimp only [evalRelSat215]
    refine UP.ball isVM_tr215 hX ?_
    refine UP.ball isVM_tr215 hX.old ?_
    refine UP.imp (UP.opMem isVM_tr215 UT.last.old UT.last he.old.old) ?_
    have hv' : ∀ b, UT IsVModel Γ.more.more (fun M p => updFn215 (fun c => v c M p.1.1) a p.1.2 b) := by
      intro b
      by_cases hba : b = a
      · subst hba
        simpa [updFn215] using (UT.last.old : UT IsVModel Γ.more.more (fun _ p => p.1.2))
      · simpa [updFn215, hba] using (hv b).old.old
    have hw' : ∀ b, UT IsVModel Γ.more.more (fun M p => updFn215 (fun c => w c M p.1.1) a p.2 b) := by
      intro b
      by_cases hba : b = a
      · subst hba
        simpa [updFn215] using (UT.last : UT IsVModel Γ.more.more (fun _ p => p.2))
      · simpa [updFn215, hba] using (hw b).old.old
    exact ih (Γ := Γ.more.more) (fun M p => X M p.1.1) (fun M p => e M p.1.1) hX.old.old he.old.old
      (fun b M p => updFn215 (fun c => v c M p.1.1) a p.1.2 b)
      (fun b M p => updFn215 (fun c => w c M p.1.1) a p.2 b)
      hv' hw'

private theorem DP_evalRelSat215 {ι : Type} [DecidableEq ι]
    (L : List ι) (φ : Formula ι) :
    ∀ {Γ : Ctx V} (X e : Γ.I → V) (_ : DT Γ X) (_ : DT Γ e)
      (v w : ι → Γ.I → V) (_ : ∀ a, DT Γ (v a)) (_ : ∀ a, DT Γ (w a)),
      DP Γ (fun i => evalRelSat215 L φ (X i) (e i) (fun a => v a i) (fun a => w a i)) := by
  induction L with
  | nil =>
    intro Γ X e hX he v w hv hw
    exact DP.iff
      (DP_formulaSat215 φ X hX v hv)
      (DP_formulaSat215 φ X hX w hw)
  | cons a rest ih =>
    intro Γ X e hX he v w hv hw
    dsimp only [evalRelSat215]
    refine DP.all (DP.imp (DP.mem .last hX.old) ?_)
    refine DP.all (DP.imp (DP.mem .last hX.old.old) ?_)
    refine DP.imp (DP.mem (op_df DT.last.old DT.last) he.old.old) ?_
    have hv' : ∀ b, DT Γ.more.more (fun p => updFn215 (fun c => v c p.1.1) a p.1.2 b) := by
      intro b
      by_cases hba : b = a
      · subst hba
        simpa [updFn215] using (DT.last.old : DT Γ.more.more (fun p => p.1.2))
      · simpa [updFn215, hba] using (hv b).old.old
    have hw' : ∀ b, DT Γ.more.more (fun p => updFn215 (fun c => w c p.1.1) a p.2 b) := by
      intro b
      by_cases hba : b = a
      · subst hba
        simpa [updFn215] using (DT.last : DT Γ.more.more (fun p => p.2))
      · simpa [updFn215, hba] using (hw b).old.old
    exact ih (Γ := Γ.more.more) (fun p => X p.1.1) (fun p => e p.1.1) hX.old.old he.old.old
      (fun b p => updFn215 (fun c => v c p.1.1) a p.1.2 b)
      (fun b p => updFn215 (fun c => w c p.1.1) a p.2 b)
      hv' hw'

private theorem evalRelSat215_of_elem {ι : Type} [DecidableEq ι]
    (L : List ι) (φ : Formula ι) {X e : V} (ee : Elementary X e)
    (v : ι → V) (hv : ∀ i, v i ∈ X) :
    evalRelSat215 L φ X e v (fun i => app e (v i)) := by
  induction L generalizing v with
  | nil => exact ee.2 φ v hv
  | cons a rest ih =>
    intro x hx y _ hmem
    have hyeq : y = app e x := (ee.1.op_mem.mp hmem).2
    subst hyeq
    have hupd : updFn215 (fun i => app e (v i)) a (app e x) =
        (fun i => app e (updFn215 v a x i)) := by
      funext i; by_cases hia : i = a <;> simp [updFn215, hia]
    rw [hupd]
    exact ih (updFn215 v a x) (fun i => by
      by_cases hia : i = a
      · subst hia; simpa [updFn215] using hx
      · simpa [updFn215, hia] using hv i)

private theorem elem_of_evalRelSat215 {ι : Type} [DecidableEq ι]
    (L : List ι) (φ : Formula ι) {X e : V} (hef : IsFun e X X)
    (v₀ w₀ v : ι → V) (hv : ∀ i, v i ∈ X)
    (hv₀ : ∀ i, i ∈ φ.finVars215 → i ∉ L → v i = v₀ i)
    (hw₀ : ∀ i, i ∈ φ.finVars215 → i ∉ L → app e (v i) = w₀ i)
    (h : evalRelSat215 L φ X e v₀ w₀) :
    φ.sat X v ↔ φ.sat X (fun i => app e (v i)) := by
  induction L generalizing v₀ w₀ with
  | nil =>
    have h1 := Formula.sat_congr215 (M := X) φ fun i hi => hv₀ i hi (by simp)
    have h2 := Formula.sat_congr215 (M := X) φ fun i hi => hw₀ i hi (by simp)
    exact h1.trans (h.trans h2.symm)
  | cons a rest ih =>
    have hstep := h (v a) (hv a) (app e (v a)) (hef.app (hv a)) (hef.op_mem.mpr ⟨hv a, rfl⟩)
    refine ih (updFn215 v₀ a (v a)) (updFn215 w₀ a (app e (v a))) ?_ ?_ hstep
    · intro i hi hni
      by_cases hia : i = a
      · subst hia; simp [updFn215]
      · simp only [updFn215, hia, ↓reduceIte]
        exact hv₀ i hi (by simp [hia, hni])
    · intro i hi hni
      by_cases hia : i = a
      · subst hia; simp [updFn215]
      · simp only [updFn215, hia, ↓reduceIte]
        exact hw₀ i hi (by simp [hia, hni])

private theorem elem_iter_on_fixed_set_215 {H r X e₀ : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hXM : X ∈ vRank H) (hXfix : app r X = X) (h0X : (∅ : V) ∈ X)
    (he₀M : e₀ ∈ vRank H) (ee₀ : Elementary X e₀) :
    let eSeq := iterOrdSeq r e₀
    ∀ n, n ∈ omega V → app eSeq n ∈ vRank H ∧ Elementary X (app eSeq n) := by
  intro eSeq
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dr : T₁ (app r) := by definable
  have he_zero : app eSeq ∅ = e₀ := by unfold eSeq iterOrdSeq; rw [omegaRec_zero dr]
  have he_succ : ∀ n, n ∈ omega V → app eSeq (succ n) = app r (app eSeq n) := fun n hn => by
    unfold eSeq iterOrdSeq; rw [omegaRec_succ dr hn]
  have hall_fun : ∀ n, n ∈ omega V → app eSeq n ∈ vRank H ∧ IsFun (app eSeq n) X X := by
    refine omega_induction (fun n => app eSeq n ∈ vRank H ∧ IsFun (app eSeq n) X X)
      (by unfold eSeq iterOrdSeq; definable)
      ⟨he_zero ▸ he₀M, he_zero ▸ ee₀.1⟩ ?_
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
      have h := (up_emb2_215 (p := fun M f' X' => IsFunM M f' X' X')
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
      refine ⟨?_, ?_⟩
      · refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
        · obtain ⟨a, ha, b, hb, rfl⟩ := hpair z hz
          exact (mem_graph (by definable)).mpr ⟨a, ha, by rw [happ_eq a ha b hb hz]⟩
        · obtain ⟨a, ha, rfl⟩ := (mem_graph (by definable)).mp hz
          obtain ⟨b, hb, hmem_b, _⟩ := htot a ha
          rwa [happ_eq a ha b hb hmem_b]
      · intro a ha
        obtain ⟨b, hb, hmem_b, _⟩ := htot a ha
        rwa [happ_eq a ha b hb hmem_b]
    exact ⟨hmem, hfun⟩
  have h0fix : app r ∅ = ∅ := elem_fixes_empty_215 cH er
  have h0M : (∅ : V) ∈ vRank H := hTH _ hXM _ h0X
  intro n hn
  refine ⟨(hall_fun n hn).1, (hall_fun n hn).2, ?_⟩
  intro ι φ v hv
  classical
  let L := φ.finVars215
  let c₀ : ι → V := fun _ => ∅
  have hP : ∀ k, k ∈ omega V → evalRelSat215 L φ X (app eSeq k) c₀ c₀ := by
    have dP : D₁ (fun k => evalRelSat215 L φ X (app eSeq k) c₀ c₀) := fun {Γ} x hx => by
      have de : DT Γ (fun i => app eSeq (x i)) := by
        have h : T₁ (app eSeq) := by unfold eSeq iterOrdSeq; definable
        exact h hx
      exact DP_evalRelSat215 L φ (fun _ => X) (fun i => app eSeq (x i))
        (by definable) de (fun a _ => c₀ a) (fun a _ => c₀ a)
        (fun a => by definable) (fun a => by definable)
    refine omega_induction (fun k => evalRelSat215 L φ X (app eSeq k) c₀ c₀) dP ?_ ?_
    · rw [he_zero]
      have hev := evalRelSat215_of_elem L φ ee₀ c₀ (fun _ => h0X)
      have hcongr : ∀ (L' : List ι) (v₁ v₂ w₁ w₂ : ι → V),
          (∀ i, i ∈ φ.finVars215 → i ∉ L' → v₁ i = v₂ i ∧ w₁ i = w₂ i) →
          (evalRelSat215 L' φ X e₀ v₁ w₁ ↔ evalRelSat215 L' φ X e₀ v₂ w₂) := by
        intro L'
        induction L' with
        | nil =>
          intro v₁ v₂ w₁ w₂ h
          exact iff_congr
            (Formula.sat_congr215 φ fun i hi => (h i hi (by simp)).1)
            (Formula.sat_congr215 φ fun i hi => (h i hi (by simp)).2)
        | cons a rest ihL =>
          intro v₁ v₂ w₁ w₂ h
          exact forall_congr' fun x => imp_congr_right fun _ =>
            forall_congr' fun y => imp_congr_right fun _ =>
              imp_congr_right fun _ => ihL _ _ _ _ fun i hi hni => by
                by_cases hia : i = a
                · subst hia; simp [updFn215]
                · simp only [updFn215, hia, ↓reduceIte]
                  exact h i hi (by simp [hia, hni])
      exact (hcongr L c₀ c₀ (fun i => app e₀ (c₀ i)) c₀
        (fun i hi hni => (hni hi).elim)).mp hev
    · intro k hk ih
      rw [he_succ k hk]
      have hekM : app eSeq k ∈ vRank H := (hall_fun k hk).1
      have dp := UP_evalRelSat215 (Γ := ((Ctx.nil V).more.more).more) L φ
        (fun _ i => i.1.1.2) (fun _ i => i.1.2)
        UT.last.old.old UT.last.old
        (fun _ _ i => i.2) (fun _ _ i => i.2)
        (fun _ => UT.last) (fun _ => UT.last)
      have h := (up_emb3_215
        (p := fun _ X' e' z' => evalRelSat215 L φ X' e' (fun _ => z') (fun _ => z'))
        dp cH er hXM hekM h0M).mp ih
      rwa [hXfix, h0fix] at h
  exact elem_of_evalRelSat215 L φ (hall_fun n hn).2 c₀ c₀ v hv
    (fun i hi hni => (hni hi).elim) (fun i hi hni => (hni hi).elim) (hP n hn)

/-! ## Section 3: `sigmaOPlusOmega`, `sigmaOPlusOmegaSq`, & Closure Under `1-ext(κ, H, p)` -/

private theorem sigmaOPlusOmega_def_215 : T₁ (sigmaOPlusOmega (V := V)) := by
  unfold sigmaOPlusOmega; definable

private theorem sigmaOPlusOmega_props_215 {α : V} (oα : Ord α) :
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

private theorem sigmaOPlusOmegaSq_props_215 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmegaSq α) ∧
    IsLimitOrd (sigmaOPlusOmegaSq α) ∧
    α ∈ sigmaOPlusOmegaSq α ∧
    sigmaOPlusOmega α ∈ sigmaOPlusOmegaSq α ∧
    (∀ x, x ∈ sigmaOPlusOmegaSq α ↔
      ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α sigmaOPlusOmega) n) := by
  let seq := omegaRec α sigmaOPlusOmega
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_215
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact (sigmaOPlusOmega_props_215 ih).1)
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
      rw [h1]; exact (sigmaOPlusOmega_props_215 oα).2.2.1⟩
  have hSO_mem : sigmaOPlusOmega α ∈ sigmaOPlusOmegaSq α :=
    (hiff (sigmaOPlusOmega α)).mpr
      ⟨succ (succ ∅), succ_mem_omega (succ_mem_omega empty_mem_omega), by
        rw [hs (succ ∅) (succ_mem_omega empty_mem_omega), h1]
        exact (sigmaOPlusOmega_props_215 (sigmaOPlusOmega_props_215 oα).1).2.2.1⟩
  have h0_mem : (∅ : V) ∈ sigmaOPlusOmegaSq α :=
    hord.1 (sigmaOPlusOmega α) hSO_mem ∅ (sigmaOPlusOmega_props_215 oα).2.1.2.1
  have hsucc_mem : ∀ x, x ∈ sigmaOPlusOmegaSq α → succ x ∈ sigmaOPlusOmegaSq α := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
    have hsn := succ_mem_omega hn
    have o_sn := hord_n n hn
    have ⟨o_ssn, hlim_ssn, h_in_ssn, _⟩ := sigmaOPlusOmega_props_215 o_sn
    exact (hiff (succ x)).mpr ⟨succ n, hsn, by
      rw [hs n hn]; exact hlim_ssn.2.2 x (o_ssn.1 _ h_in_ssn x hxn)⟩
  exact ⟨hord, ⟨hord, h0_mem, hsucc_mem⟩, hα_mem, hSO_mem, hiff⟩

private theorem op_mem_vRank_of_limit_215 {lam a b : V}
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

private theorem fun_mem_vRank_succ_3_215 {α f : V} (oα : Ord α)
    (hf : IsFun f (vRank α) (vRank α)) :
    f ∈ vRank (succ (succ (succ α))) := by
  have o1 : Ord (succ α) := oα.succ
  have o2 : Ord (succ (succ α)) := o1.succ
  rw [vRank_succ o2]
  refine mem_pow.mpr fun z hz => ?_
  rw [hf.1] at hz
  obtain ⟨a, ha, rfl⟩ := (mem_graph (by definable)).mp hz
  have hb : app f a ∈ vRank α := hf.app ha
  have hu1 : up a a ∈ vRank (succ α) := by
    rw [vRank_succ oα]
    exact mem_pow.mpr fun w hw => by rcases mem_up.mp hw with rfl | rfl <;> exact ha
  have hu2 : up a (app f a) ∈ vRank (succ α) := by
    rw [vRank_succ oα]
    exact mem_pow.mpr fun w hw => by
      rcases mem_up.mp hw with rfl | rfl
      · exact ha
      · exact hb
  rw [vRank_succ o1]
  exact mem_pow.mpr fun w hw => by
    rcases mem_up.mp hw with rfl | rfl
    · exact hu1
    · exact hu2

private theorem fun_mem_vRank_limit_215 {α lam f : V} (oα : Ord α) (olam : Ord lam)
    (hlim : IsLimitOrd lam) (hα : α ∈ lam)
    (hf : IsFun f (vRank α) (vRank α)) :
    f ∈ vRank lam := by
  have h3 : succ (succ (succ α)) ∈ lam :=
    hlim.2.2 _ (hlim.2.2 _ (hlim.2.2 α hα))
  exact vRank_mono_mem olam h3 f (fun_mem_vRank_succ_3_215 oα hf)

private theorem oneExtendible_src_closed_plus_omega_215 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ κ → sigmaOPlusOmega α ∈ κ := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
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
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_215 oα
  have hsub_κ : sigmaOPlusOmega α ⊆ κ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oκ.1 _ (hmem_κ n hn) x hxn
  rcases oSO.trichotomy oκ with hlt | heq | hgt
  · exact hlt
  · exfalso
    let s := graph (omega V) (app seq)
    have hs_sub : s ⊆ vRank κ := fun z hz => by
      obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
      exact op_mem_vRank_of_limit_215 oκ ⟨oκ, oκ.mem_trans hω_κ empty_mem_omega, cκ.limit⟩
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
      UP.ball isVM_tr215 UT.last.old.old
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr215 UT.last.old .last UT.last.old.old.old)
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
    obtain ⟨n, _, hn, y, hyVH, hony, hκy⟩ := hres κ hκH
    have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
    have hρnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
    have huniq : ∀ z, z ∈ vRank (succ H) → op n z ∈ app p s → z = app p (app seq n) := by
      have dpU : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
        UP.all (UP.imp (UP.opMem isVM_tr215 UT.last.old.old .last UT.last.old.old.old)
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

private theorem oneExtendible_target_closed_plus_omega_215 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ H → sigmaOPlusOmega α ∈ H := by
  have hκ_cl := oneExtendible_src_closed_plus_omega_215 oκ oH ep cp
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
    have ⟨oSO, hlimSO, hαSO, _⟩ := sigmaOPlusOmega_props_215 oα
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
    UP.ball isVM_tr215 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.isOrdM .last)
          (UP.and (UP.mem UT.last.old .last)
            (UP.ball isVM_tr215 .last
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
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_215 oα
  have hsub_μ : sigmaOPlusOmega α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oμ.1 _ (hmem_μ n hn) x hxn
  rcases oSO.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 _ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

private theorem oneExtendible_target_closed_plus_omega_sq_215 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H := by
  have hκ_cl_ω := oneExtendible_src_closed_plus_omega_215 oκ oH ep cp
  have hH_cl_ω := oneExtendible_target_closed_plus_omega_215 oκ oH ep cp
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_215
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
    have ⟨oSq, _, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_215 oα
    have hsub_κ : sigmaOPlusOmegaSq α ⊆ κ := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
      exact oκ.1 _ (hmem_κ n hn) x hxn
    rcases oSq.trichotomy oκ with hlt | heq | hgt
    · exact hlt
    · exfalso
      let s := graph (omega V) (app seq)
      have hs_sub : s ⊆ vRank κ := fun z hz => by
        obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
        exact op_mem_vRank_of_limit_215 oκ ⟨oκ, oκ.mem_trans hω_κ empty_mem_omega, cκ.limit⟩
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
        UP.ball isVM_tr215 UT.last.old.old
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
            (UP.ex (UP.and (UP.opMem isVM_tr215 UT.last.old .last UT.last.old.old.old)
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
      obtain ⟨n, _, hn, y, hyVH, hony, hκy⟩ := hres κ hκH
      have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
      have hρnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
      have huniq : ∀ z, z ∈ vRank (succ H) → op n z ∈ app p s → z = app p (app seq n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr215 UT.last.old.old .last UT.last.old.old.old)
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
      ∀ β, β ∈ μ → ∃ γ, γ ∈ vRank (succ κ) ∧ γ ∈ μ ∧
        IsOrdM (vRank (succ κ)) γ ∧ β ∈ γ ∧
        ∀ δ, δ ∈ γ → ∃ sδ, sδ ∈ vRank (succ κ) ∧ sδ ∈ γ ∧
          ∀ z, z ∈ vRank (succ κ) → (z ∈ sδ ↔ z ∈ δ ∨ z = δ) := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    have ⟨oSq, _, hαSq, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_215 oα
    have hSqκ : sigmaOPlusOmegaSq α ∈ κ := hκ_cl_sq α hακ
    have hSq_VK : sigmaOPlusOmegaSq α ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hSqκ)
    refine ⟨sigmaOPlusOmegaSq α, hSq_VK, hSqκ,
      (isOrdM_iff (trans_vRank oκ.succ) hSq_VK).mpr oSq, hαSq, ?_⟩
    intro β hβ
    obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    let seq := omegaRec α sigmaOPlusOmega
    have hs : ∀ k, k ∈ omega V → app seq (succ k) = sigmaOPlusOmega (app seq k) :=
      fun k hk => omegaRec_succ dSO hk
    have o_n : Ord (app seq n) :=
      omega_induction (fun k => Ord (app seq k)) (by definable)
        (by rw [omegaRec_zero dSO]; exact oα)
        (fun k hk ih => by rw [hs k hk]; exact (sigmaOPlusOmega_props_215 ih).1) n hn
    have ⟨oSO, hlimSO, h_in_SO, _⟩ := sigmaOPlusOmega_props_215 o_n
    have hSO_in_Sq : sigmaOPlusOmega (app seq n) ∈ sigmaOPlusOmegaSq α := by
      have hsn := succ_mem_omega hn
      have hssn := succ_mem_omega hsn
      exact (hSq_iff _).mpr ⟨succ (succ n), hssn, by
        rw [hs (succ n) hsn, hs n hn]
        exact (sigmaOPlusOmega_props_215 oSO).2.2.1⟩
    have hSO_VK : sigmaOPlusOmega (app seq n) ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.1 _ hSqκ _ hSO_in_Sq))
    refine ⟨sigmaOPlusOmega (app seq n), hSO_VK, hSO_in_Sq,
      (isOrdM_iff (trans_vRank oκ.succ) hSO_VK).mpr oSO,
      oSO.1 _ h_in_SO β hβn, ?_⟩
    intro δ hδ
    have hsδ : succ δ ∈ sigmaOPlusOmega (app seq n) := hlimSO.2.2 δ hδ
    have hsδ_VK : succ δ ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ)
        (oκ.1 _ hSqκ _ (oSq.1 _ hSO_in_Sq _ hsδ)))
    exact ⟨succ δ, hsδ_VK, hsδ, fun _ _ => mem_succ⟩
  have dpLim2 : UP IsVModel (Ctx.nil V).more
      (fun M i => ∀ α, α ∈ i.2 → ∃ μ, μ ∈ M ∧ μ ∈ i.2 ∧
        IsOrdM M μ ∧ α ∈ μ ∧
        ∀ β, β ∈ μ → ∃ γ, γ ∈ M ∧ γ ∈ μ ∧
          IsOrdM M γ ∧ β ∈ γ ∧
          ∀ δ, δ ∈ γ → ∃ sδ, sδ ∈ M ∧ sδ ∈ γ ∧
            ∀ z, z ∈ M → (z ∈ sδ ↔ z ∈ δ ∨ z = δ)) :=
    UP.ball isVM_tr215 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.isOrdM .last)
          (UP.and (UP.mem UT.last.old .last)
            (UP.ball isVM_tr215 .last
              (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                (UP.and (UP.isOrdM .last)
                  (UP.and (UP.mem UT.last.old .last)
                    (UP.ball isVM_tr215 .last
                      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                        (UP.all (UP.iff (UP.mem .last UT.last.old)
                          (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old))))))))))))))))
  let v1 : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn1 : NamesU (Γ := (Ctx.nil V).more) v1 := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φL, hφL⟩ := dpLim2.compile hn1
  have htgt := ((hφL _ hMK ((), κ) ((InM.nil _ ()).more hκ_VK)).symm.trans
    ((ep.2 φL (fun _ => κ) (fun _ => hκ_VK)).trans
    (hφL _ hMH ((), app p κ) ((InM.nil _ ()).more (ep.1.app hκ_VK))))).mp hsrc
  rw [hpκ] at htgt
  intro α hαH
  have oα : Ord α := oH.mem hαH
  obtain ⟨μ, hμVH, hμH, hordM_μ, hαμ, hcl_μ⟩ := htgt α hαH
  have oμ : Ord μ := (isOrdM_iff hTH hμVH).mp hordM_μ
  have hω_cl_μ : ∀ β, β ∈ μ → sigmaOPlusOmega β ∈ μ := fun β hβ => by
    obtain ⟨γ, hγVH, hγμ, hordM_γ, hβγ, hsucc_γ⟩ := hcl_μ β hβ
    have oγ : Ord γ := (isOrdM_iff hTH hγVH).mp hordM_γ
    have hsucc_real : ∀ δ, δ ∈ γ → succ δ ∈ γ := fun δ hδ => by
      obtain ⟨sδ, hsδVH, hsδγ, heq⟩ := hsucc_γ δ hδ
      have hsδ_eq : sδ = succ δ := ext fun z =>
        ⟨fun hz => mem_succ.mpr ((heq z (hTH _ hsδVH z hz)).mp hz),
         fun hz => (heq z (by
           rcases mem_succ.mp hz with h' | rfl
           · exact hTH _ (hTH _ hγVH δ hδ) z h'
           · exact hTH _ hγVH z hδ)).mpr (mem_succ.mp hz)⟩
      rwa [← hsδ_eq]
    let seqβ := omegaRec β succ
    have hmem_γ : ∀ n, n ∈ omega V → app seqβ n ∈ γ :=
      omega_induction (fun n => app seqβ n ∈ γ) (by definable)
        (by rw [omegaRec_zero (by definable)]; exact hβγ)
        (fun n hn ih => by rw [omegaRec_succ (by definable) hn]; exact hsucc_real _ ih)
    have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_215 (oμ.mem hβ)
    have hsub_γ : sigmaOPlusOmega β ⊆ γ := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
      exact oγ.1 _ (hmem_γ n hn) x hxn
    rcases oSO.trichotomy oγ with hlt | heq | hgt
    · exact oμ.1 _ hγμ _ hlt
    · exact heq ▸ hγμ
    · exact (mem_not_self _ (hsub_γ _ hgt)).elim
  let seq := omegaRec α sigmaOPlusOmega
  have hmem_μ : ∀ n, n ∈ omega V → app seq n ∈ μ :=
    omega_induction (fun n => app seq n ∈ μ) (by definable)
      (by rw [omegaRec_zero dSO]; exact hαμ)
      (fun n hn ih => by rw [omegaRec_succ dSO hn]; exact hω_cl_μ _ ih)
  have ⟨oSq, _, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_215 oα
  have hsub_μ : sigmaOPlusOmegaSq α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
    exact oμ.1 _ (hmem_μ n hn) x hxn
  have _ := hH_cl_ω
  rcases oSq.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 _ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

private theorem sigmaO_props_215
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
    (∀ n, n ∈ omega V → ρ n ∈ σ_O) := by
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
    have h := elem_app_eq_215 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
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
        have h0f : app r₀ ∅ = ∅ := elem_fixes_empty_215 cH er₀
        have : app r₀ (ρ ∅) = ρ ∅ := by rw [← h] at h0f; exact h0f
        have hlt : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
        rw [← hρ_shift ∅ empty_mem_omega, this] at hlt
        exact mem_not_self _ hlt
      · exact h)
  have hlim_σ : IsLimitOrd σ_O := by
    refine ⟨oσ, h0_mem_σ, fun α hα => ?_⟩
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have oρn : Ord (ρ n) := hρ_ord n hn
    have oρsn : Ord (ρ (succ n)) := hρ_ord (succ n) (succ_mem_omega hn)
    have hlt_n : ρ n ∈ ρ (succ n) := hasc n hn
    have osa : Ord (succ α) := (oρn.mem hαn).succ
    have hsub : succ α ⊆ ρ n := fun z hz => by
      rcases mem_succ.mp hz with hz' | rfl
      · exact oρn.1 α hαn z hz'
      · exact hαn
    have hsα_sn : succ α ∈ ρ (succ n) := by
      rcases osa.trichotomy oρn with h | h | h
      · exact oρsn.1 (ρ n) hlt_n (succ α) h
      · exact h ▸ hlt_n
      · exact (mem_not_self _ (hsub _ h)).elim
    exact (hσ_iff (succ α)).mpr ⟨succ n, succ_mem_omega hn, hsα_sn⟩
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_215 cH er₀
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
      UP.ball isVM_tr215 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr215 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd := (up_emb3_215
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
          UP.all (UP.imp (UP.opMem isVM_tr215 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        have h := (up_emb3_215
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          dpU cH er₀ hgM hnM hρnM).mp
          (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_215 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff α).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hαy⟩
    · obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
      have hα_sn : α ∈ ρ (succ n) := (hρ_ord (succ n) (succ_mem_omega hn)).1 (ρ n) (hasc n hn) α hαn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun β hβ => (hσ_iff β).mpr ⟨n, hn, hβ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_215 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      exact hsub_r α hα_sn
  exact ⟨oσ, hσH, hlim_σ, hσ_fix, hρ_mem_σ⟩

private theorem r0_fixes_sigmaOPlusOmega_215 {H r α : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oα : Ord α) (_hαH : α ∈ H) (hα'H : sigmaOPlusOmega α ∈ H) (hα_fix : app r α = α) :
    app r (sigmaOPlusOmega α) = sigmaOPlusOmega α := by
  let α' := sigmaOPlusOmega α
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have ⟨oα', hlimα', hα_in_α', hα'_iff⟩ := sigmaOPlusOmega_props_215 oα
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
        have hmH : app seq n ∈ H := oH.mem_trans hα'H (hmem_α' n hn)
        have hsmH : succ (app seq n) ∈ H := oH.mem_trans hα'H (hlimα'.2.2 _ (hmem_α' n hn))
        rw [elem_fixes_succ_215 cH er (ord_mem_vRank oH hmH) (ord_mem_vRank oH hsmH), ih])
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hα'M : α' ∈ vRank H := ord_mem_vRank oH hα'H
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) α' := isFun_graph (by definable) hmem_α'
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hα'M) _ (mem_funcs.mpr hg_fun)
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_215 cH er
  have hfwd_src : ∀ β, β ∈ α' →
      ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ β ∈ y := by
    intro β hβ
    obtain ⟨n, hn, hβn⟩ := (hα'_iff β).mp hβ
    exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hα'M _ (hmem_α' n hn),
      hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hβn⟩
  have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ β, β ∈ i.2 →
        ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
    UP.ball isVM_tr215 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem isVM_tr215 UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last)))))
  have hfwd := (up_emb3_215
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
        UP.all (UP.imp (UP.opMem isVM_tr215 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      have h := (up_emb3_215
        (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
        dpU cH er hgM hnM hsnM).mp
        (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rwa [elem_fixes_mem_omega_215 cH er n hn] at h
    have hyeq : y = app seq n := (huniq y hyM hony).trans (hfix_n n hn)
    exact (hα'_iff β).mpr ⟨n, hn, hyeq ▸ hβy⟩
  · obtain ⟨n, hn, hβn⟩ := (hα'_iff β).mp hβ
    have hsnM : app seq n ∈ vRank H := hTH _ hα'M _ (hmem_α' n hn)
    have hsub : app seq n ⊆ α' := fun γ hγ => (hα'_iff γ).mpr ⟨n, hn, hγ⟩
    have hsub_r : app r (app seq n) ⊆ app r α' :=
      (up_emb2_215 (UP.isSubM UT.last.old .last) cH er hsnM hα'M).mp
        ((isSubM_iff hTH hsnM).mpr hsub)
      |> (isSubM_iff hTH (er.1.app hsnM)).mp
    rw [hfix_n n hn] at hsub_r
    exact hsub_r β hβn

private theorem r0_fixes_sigmaOPlusOmegaSq_215 {H r α : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oα : Ord α) (_hαH : α ∈ H) (hSqH : sigmaOPlusOmegaSq α ∈ H) (hα_fix : app r α = α)
    (hcl_H : ∀ β, β ∈ H → sigmaOPlusOmega β ∈ H) :
    app r (sigmaOPlusOmegaSq α) = sigmaOPlusOmegaSq α := by
  let αSq := sigmaOPlusOmegaSq α
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_215
  have ⟨oSq, _, hα_in_Sq, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_215 oα
  let seq := omegaRec α sigmaOPlusOmega
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact (sigmaOPlusOmega_props_215 ih).1)
  have hmem_Sq : ∀ n, n ∈ omega V → app seq n ∈ αSq :=
    omega_induction (fun n => app seq n ∈ αSq) (by definable)
      (by rw [h0]; exact hα_in_Sq)
      (fun n hn ih => by
        have o_n := hord_n n hn
        have hsn_in : app seq (succ n) ∈ αSq := (hSq_iff _).mpr
          ⟨succ (succ n), succ_mem_omega (succ_mem_omega hn), by
            rw [hs (succ n) (succ_mem_omega hn), hs n hn]
            exact (sigmaOPlusOmega_props_215 (sigmaOPlusOmega_props_215 o_n).1).2.2.1⟩
        exact hsn_in)
  have hfix_n : ∀ n, n ∈ omega V → app r (app seq n) = app seq n :=
    omega_induction (fun n => app r (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hα_fix)
      (fun n hn ih => by
        rw [hs n hn]
        have hmH : app seq n ∈ H := oH.mem_trans hSqH (hmem_Sq n hn)
        have hsmH : sigmaOPlusOmega (app seq n) ∈ H := hcl_H _ hmH
        exact r0_fixes_sigmaOPlusOmega_215 cH er (hord_n n hn) hmH hsmH ih)
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hSqM : αSq ∈ vRank H := ord_mem_vRank oH hSqH
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) αSq := isFun_graph (by definable) hmem_Sq
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hSqM) _ (mem_funcs.mpr hg_fun)
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_215 cH er
  have hfwd_src : ∀ β, β ∈ αSq →
      ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ β ∈ y := by
    intro β hβ
    obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hSqM _ (hmem_Sq n hn),
      hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hβn⟩
  have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ β, β ∈ i.2 →
        ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
    UP.ball isVM_tr215 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem isVM_tr215 UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last)))))
  have hfwd := (up_emb3_215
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
        UP.all (UP.imp (UP.opMem isVM_tr215 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      have h := (up_emb3_215
        (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
        dpU cH er hgM hnM hsnM).mp
        (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rwa [elem_fixes_mem_omega_215 cH er n hn] at h
    have hyeq : y = app seq n := (huniq y hyM hony).trans (hfix_n n hn)
    exact (hSq_iff β).mpr ⟨n, hn, hyeq ▸ hβy⟩
  · obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    have hsnM : app seq n ∈ vRank H := hTH _ hSqM _ (hmem_Sq n hn)
    have hsub : app seq n ⊆ αSq := fun γ hγ => (hSq_iff γ).mpr ⟨n, hn, hγ⟩
    have hsub_r : app r (app seq n) ⊆ app r αSq :=
      (up_emb2_215 (UP.isSubM UT.last.old .last) cH er hsnM hSqM).mp
        ((isSubM_iff hTH hsnM).mpr hsub)
      |> (isSubM_iff hTH (er.1.app hsnM)).mp
    rw [hfix_n n hn] at hsub_r
    exact hsub_r β hβn

private theorem iter_extends_215 {H r X Y f₀ g₀ : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hXM : X ∈ vRank H) (hXfix : app r X = X)
    (hXY : X ⊆ Y)
    (hf_all : ∀ n, n ∈ omega V → app (iterOrdSeq r f₀) n ∈ vRank H ∧ IsFun (app (iterOrdSeq r f₀) n) X X)
    (hg_all : ∀ n, n ∈ omega V → app (iterOrdSeq r g₀) n ∈ vRank H ∧ IsFun (app (iterOrdSeq r g₀) n) Y Y)
    (h0 : ∀ x, x ∈ X → app g₀ x = app f₀ x) :
    ∀ n, n ∈ omega V → ∀ x, x ∈ X →
      app (app (iterOrdSeq r g₀) n) x = app (app (iterOrdSeq r f₀) n) x := by
  let fSeq := iterOrdSeq r f₀
  let gSeq := iterOrdSeq r g₀
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dr : T₁ (app r) := by definable
  have hf_zero : app fSeq ∅ = f₀ := by unfold fSeq iterOrdSeq; rw [omegaRec_zero dr]
  have hf_succ : ∀ n, n ∈ omega V → app fSeq (succ n) = app r (app fSeq n) := fun n hn => by
    unfold fSeq iterOrdSeq; rw [omegaRec_succ dr hn]
  have hg_zero : app gSeq ∅ = g₀ := by unfold gSeq iterOrdSeq; rw [omegaRec_zero dr]
  have hg_succ : ∀ n, n ∈ omega V → app gSeq (succ n) = app r (app gSeq n) := fun n hn => by
    unfold gSeq iterOrdSeq; rw [omegaRec_succ dr hn]
  refine omega_induction
    (fun n => ∀ x, x ∈ X → app (app gSeq n) x = app (app fSeq n) x)
    (by unfold fSeq gSeq iterOrdSeq; definable) ?_ ?_
  · intro x hx
    rw [hg_zero, hf_zero, h0 x hx]
  · intro n hn ih x hx
    have dpExt : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ a, a ∈ i.1.1.2 → ∀ y, y ∈ M → op a y ∈ i.1.2 → op a y ∈ i.2) :=
      UP.ball isVM_tr215 UT.last.old.old
        (UP.all (UP.imp (UP.opMem isVM_tr215 UT.last.old .last UT.last.old.old.old)
          (UP.opMem isVM_tr215 UT.last.old .last UT.last.old.old)))
    have hsrc : ∀ a, a ∈ X → ∀ y, y ∈ vRank H →
        op a y ∈ app fSeq n → op a y ∈ app gSeq n := fun a ha y _ hay =>
      (hg_all n hn).2.op_mem.mpr
        ⟨hXY a ha, ((hf_all n hn).2.op_mem.mp hay).2.trans (ih a ha).symm⟩
    have htgt := (up_emb3_215
      (p := fun M X' f' g' => ∀ a, a ∈ X' → ∀ y, y ∈ M → op a y ∈ f' → op a y ∈ g')
      dpExt cH er hXM (hf_all n hn).1 (hg_all n hn).1).mp hsrc
    rw [hXfix, ← hf_succ n hn, ← hg_succ n hn] at htgt
    have hyX : app (app fSeq (succ n)) x ∈ X := (hf_all (succ n) (succ_mem_omega hn)).2.app hx
    have hop_g := htgt x hx _ (hTH _ hXM _ hyX)
      ((hf_all (succ n) (succ_mem_omega hn)).2.op_mem.mpr ⟨hx, rfl⟩)
    exact ((hg_all (succ n) (succ_mem_omega hn)).2.op_mem.mp hop_g).2.symm

/-! ## Section 4: Master Setup & Main Wave 105 Pure-`ZF` Theorems -/

private theorem oneExtendible_w105_master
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let L₀ := graph (vRank σ_ω) (app r₀)
      let LSeq := iterOrdSeq r₀ L₀
      let M₀ := graph (vRank σ_sq) (app r₀)
      let MSeq := iterOrdSeq r₀ M₀
      (∀ n, n ∈ omega V →
        app MSeq n ∈ vRank H ∧
        Elementary (vRank σ_sq) (app MSeq n) ∧
        app LSeq n ∈ vRank σ_sq ∧
        (∀ x, x ∈ vRank σ_ω → app (app MSeq n) x = app (app LSeq n) x) ∧
        app (app MSeq ∅) (app LSeq n) = app LSeq (succ n) ∧
        (∀ k, k ∈ omega V →
          app (app MSeq ∅) (app (app MSeq k) (app LSeq n)) =
            app (app MSeq (succ k)) (app (app MSeq ∅) (app LSeq n)) ∧
          app (app MSeq ∅) (app (app MSeq k) (app LSeq n)) =
            app (app MSeq (succ k)) (app LSeq (succ n))) ∧
        app (app MSeq n) (app LSeq n) = app LSeq (succ n)) ∧
      (∀ n, n ∈ omega V → ∀ x, x ∈ vRank σ_ω →
        app (app LSeq n) (app (app LSeq n) x) =
          app (app LSeq (succ n)) (app (app LSeq n) x)) ∧
      (∀ n, n ∈ omega V → ∀ x, x ∈ vRank σ_sq →
        app (app MSeq ∅) (app (app MSeq n) x) =
          app (app MSeq (succ n)) (app (app MSeq ∅) x)) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app MSeq m ≠ app MSeq n) ∧
      (∀ n, n ∈ omega V →
        (app (app MSeq n) (app LSeq n) = app LSeq n → False) ∧
        (app r₀ (app MSeq n) = app MSeq n → False) ∧
        ((∀ x, x ∈ vRank σ_sq →
          app (app MSeq (succ n)) (app (app MSeq n) x) =
            app (app MSeq n) (app (app MSeq (succ n)) x)) → False)) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let σ_ω : V := sigmaOPlusOmega σ_O
  let σ_sq : V := sigmaOPlusOmegaSq σ_O
  let e₀ : V := graph (vRank σ_O) (app r₀)
  let eSeq : V := iterOrdSeq r₀ e₀
  let L₀ : V := graph (vRank σ_ω) (app r₀)
  let LSeq : V := iterOrdSeq r₀ L₀
  let M₀ : V := graph (vRank σ_sq) (app r₀)
  let MSeq : V := iterOrdSeq r₀ M₀
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have hTH : TransSet (vRank H) := trans_vRank oH
  have ⟨hrk_fix, _⟩ := oneExtendible_r0_fixes_ketonenSup oκ oH ep cp er₀ hfixκ
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hκM)) (KW_sub κ κ)
  have hrk_fun : IsFun (kRank κ κ) (KW κ κ) (ketonenSup κ) := by
    have hrk_H : IsFun (kRank κ κ) (KW κ κ) H := Thin.bound cκ.thin oκ cH.thin oH hκH
    exact ⟨hrk_H.1, fun E hE => hmemKS E hE⟩
  have hrkM : kRank κ κ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKWκM hKSM) (kRank κ κ)
      (mem_funcs.mpr hrk_fun)
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn =>
    hmemKS _ (hmem_all n hn).1
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_215 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
  obtain ⟨oσ, hσH, hlim_σ, hσ_fix, hρ_mem_σ⟩ :=
    sigmaO_props_215 oκ oH ep cp er₀ hfixκ hstep (fun n hn => (hmem_all n hn).1) hasc
  -- σ_ω ∈ H, σ_sq ∈ H, limit ordinals, fixed by r₀
  have hcl_H : ∀ α, α ∈ H → sigmaOPlusOmega α ∈ H :=
    oneExtendible_target_closed_plus_omega_215 oκ oH ep cp
  have hcl_sq_H : ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H :=
    oneExtendible_target_closed_plus_omega_sq_215 oκ oH ep cp
  have ⟨oσω, hlimσω, hσ_in_σω, _⟩ := sigmaOPlusOmega_props_215 oσ
  have hσωH : σ_ω ∈ H := hcl_H σ_O hσH
  have hσω_fix : app r₀ σ_ω = σ_ω :=
    r0_fixes_sigmaOPlusOmega_215 cH er₀ oσ hσH hσωH hσ_fix
  have ⟨oσsq, hlimσsq, hσ_in_σsq, hσω_in_σsq, _⟩ := sigmaOPlusOmegaSq_props_215 oσ
  have hσsqH : σ_sq ∈ H := hcl_sq_H σ_O hσH
  have hσsq_fix : app r₀ σ_sq = σ_sq :=
    r0_fixes_sigmaOPlusOmegaSq_215 cH er₀ oσ hσH hσsqH hσ_fix hcl_H
  have hσO_sub_σω : σ_O ⊆ σ_ω := oσω.1 σ_O hσ_in_σω
  have hσω_sub_σsq : σ_ω ⊆ σ_sq := oσsq.1 σ_ω hσω_in_σsq
  have hσO_sub_σsq : σ_O ⊆ σ_sq := oσsq.1 σ_O hσ_in_σsq
  -- e₀, L₀, M₀ towers
  obtain ⟨ee₀, he₀_app, hVσ_fix⟩ := elementary_restrict_fixed_rank_215 cH er₀ oσ hσH hσ_fix
  have hVσM : vRank σ_O ∈ vRank H := vRank_mem_vRank oH hσH
  have he₀M : e₀ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hVσM hVσM) e₀ (mem_funcs.mpr ee₀.1)
  have h0Vσ : (∅ : V) ∈ vRank σ_O := ord_mem_vRank oσ hlim_σ.2.1
  have he_all := elem_iter_on_fixed_set_215 cH er₀ hVσM hVσ_fix h0Vσ he₀M ee₀
  obtain ⟨eL₀, hL₀_app, hVσω_fix⟩ :=
    elementary_restrict_fixed_rank_215 cH er₀ oσω hσωH hσω_fix
  have hVσωM : vRank σ_ω ∈ vRank H := vRank_mem_vRank oH hσωH
  have hL₀M : L₀ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hVσωM hVσωM) L₀ (mem_funcs.mpr eL₀.1)
  have h0Vσω : (∅ : V) ∈ vRank σ_ω := ord_mem_vRank oσω hlimσω.2.1
  have hL_all := elem_iter_on_fixed_set_215 cH er₀ hVσωM hVσω_fix h0Vσω hL₀M eL₀
  obtain ⟨eM₀, hM₀_app, hVσsq_fix⟩ :=
    elementary_restrict_fixed_rank_215 cH er₀ oσsq hσsqH hσsq_fix
  have hVσsqM : vRank σ_sq ∈ vRank H := vRank_mem_vRank oH hσsqH
  have hM₀M : M₀ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hVσsqM hVσsqM) M₀ (mem_funcs.mpr eM₀.1)
  have h0Vσsq : (∅ : V) ∈ vRank σ_sq := ord_mem_vRank oσsq hlimσsq.2.1
  have hM_all := elem_iter_on_fixed_set_215 cH er₀ hVσsqM hVσsq_fix h0Vσsq hM₀M eM₀
  -- L_n ∈ vRank σ_sq
  have hL_in_Vσsq : ∀ n, n ∈ omega V → app LSeq n ∈ vRank σ_sq := fun n hn =>
    fun_mem_vRank_limit_215 oσω oσsq hlimσsq hσω_in_σsq (hL_all n hn).2.1
  -- Recursion equations
  have dr₀ : T₁ (app r₀) := by definable
  have he_zero : app eSeq ∅ = e₀ := by unfold eSeq iterOrdSeq; rw [omegaRec_zero dr₀]
  have he_succ : ∀ n, n ∈ omega V → app eSeq (succ n) = app r₀ (app eSeq n) := fun n hn => by
    unfold eSeq iterOrdSeq; rw [omegaRec_succ dr₀ hn]
  have hL_zero : app LSeq ∅ = L₀ := by unfold LSeq iterOrdSeq; rw [omegaRec_zero dr₀]
  have hL_succ : ∀ n, n ∈ omega V → app LSeq (succ n) = app r₀ (app LSeq n) := fun n hn => by
    unfold LSeq iterOrdSeq; rw [omegaRec_succ dr₀ hn]
  have hM_zero : app MSeq ∅ = M₀ := by unfold MSeq iterOrdSeq; rw [omegaRec_zero dr₀]
  have hM_succ : ∀ n, n ∈ omega V → app MSeq (succ n) = app r₀ (app MSeq n) := fun n hn => by
    unfold MSeq iterOrdSeq; rw [omegaRec_succ dr₀ hn]
  -- Extensions: M_n extends L_n on vRank σ_ω, L_n extends e_n on vRank σ_O, M_n extends e_n on vRank σ_O
  have hL_ext_e : ∀ n, n ∈ omega V → ∀ x, x ∈ vRank σ_O → app (app LSeq n) x = app (app eSeq n) x :=
    iter_extends_215 cH er₀ hVσM hVσ_fix (vRank_mono_sub oσ oσω hσO_sub_σω)
      (fun n hn => ⟨(he_all n hn).1, (he_all n hn).2.1⟩)
      (fun n hn => ⟨(hL_all n hn).1, (hL_all n hn).2.1⟩)
      (fun x hx => by rw [hL₀_app x (vRank_mono_sub oσ oσω hσO_sub_σω x hx), he₀_app x hx])
  have hM_ext_L : ∀ n, n ∈ omega V → ∀ x, x ∈ vRank σ_ω → app (app MSeq n) x = app (app LSeq n) x :=
    iter_extends_215 cH er₀ hVσωM hVσω_fix (vRank_mono_sub oσω oσsq hσω_sub_σsq)
      (fun n hn => ⟨(hL_all n hn).1, (hL_all n hn).2.1⟩)
      (fun n hn => ⟨(hM_all n hn).1, (hM_all n hn).2.1⟩)
      (fun x hx => by rw [hM₀_app x (vRank_mono_sub oσω oσsq hσω_sub_σsq x hx), hL₀_app x hx])
  have hM_ext_e : ∀ n, n ∈ omega V → ∀ x, x ∈ vRank σ_O → app (app MSeq n) x = app (app eSeq n) x :=
    fun n hn x hx =>
      (hM_ext_L n hn x (vRank_mono_sub oσ oσω hσO_sub_σω x hx)).trans (hL_ext_e n hn x hx)
  -- Exact Laver conjugation on all of V_{σ_O + ω²}
  have hM_conj : ∀ n, n ∈ omega V → ∀ x, x ∈ vRank σ_sq →
      app (app MSeq ∅) (app (app MSeq n) x) =
        app (app MSeq (succ n)) (app (app MSeq ∅) x) := by
    intro n hn x hx
    have hMnM : app MSeq n ∈ vRank H := (hM_all n hn).1
    have hMnF : IsFun (app MSeq n) (vRank σ_sq) (vRank σ_sq) := (hM_all n hn).2.1
    have hxM : x ∈ vRank H := hTH _ hVσsqM _ hx
    have hyVσsq : app (app MSeq n) x ∈ vRank σ_sq := hMnF.app hx
    have hyM : app (app MSeq n) x ∈ vRank H := hTH _ hVσsqM _ hyVσsq
    rw [hM_zero, hM₀_app _ hyVσsq, hM₀_app x hx, hM_succ n hn]
    exact (elem_app_eq_215 cH er₀ hMnM hxM hyM (hMnF.op_mem.mpr ⟨hx, rfl⟩)
      (fun z _ hz => (hMnF.op_mem.mp hz).2)).symm
  -- Shift, Left Self-Distributivity, & Diagonal Self-Application on LSeq inside V_{σ_O + ω²}
  have hM0_sh_L : ∀ n, n ∈ omega V → app (app MSeq ∅) (app LSeq n) = app LSeq (succ n) := by
    intro n hn
    rw [hM_zero, hM₀_app _ (hL_in_Vσsq n hn), ← hL_succ n hn]
  have hM_lsd_L : ∀ n, n ∈ omega V → ∀ k, k ∈ omega V →
      app (app MSeq ∅) (app (app MSeq k) (app LSeq n)) =
        app (app MSeq (succ k)) (app (app MSeq ∅) (app LSeq n)) ∧
      app (app MSeq ∅) (app (app MSeq k) (app LSeq n)) =
        app (app MSeq (succ k)) (app LSeq (succ n)) := by
    intro n hn k hk
    have h1 := hM_conj k hk (app LSeq n) (hL_in_Vσsq n hn)
    exact ⟨h1, h1.trans (by rw [hM0_sh_L n hn])⟩
  have hM_diag_L : ∀ n, n ∈ omega V → app (app MSeq n) (app LSeq n) = app LSeq (succ n) := by
    refine omega_induction (fun n => app (app MSeq n) (app LSeq n) = app LSeq (succ n))
      (by unfold MSeq LSeq iterOrdSeq; definable)
      (hM0_sh_L ∅ empty_mem_omega) ?_
    intro n hn ih
    have hc := hM_conj n hn (app LSeq n) (hL_in_Vσsq n hn)
    rw [ih, hM0_sh_L n hn] at hc
    rw [← hc, hM0_sh_L (succ n) (succ_mem_omega hn)]
  -- Theorem 2(a): Square-to-Shift Identity on ALL of V_{σ_O + ω}
  -- app (app LSeq n) (app (app LSeq n) x) = app (app LSeq (succ n)) (app (app LSeq n) x)
  have hL_sq_shift : ∀ n, n ∈ omega V → ∀ x, x ∈ vRank σ_ω →
      app (app LSeq n) (app (app LSeq n) x) =
        app (app LSeq (succ n)) (app (app LSeq n) x) := by
    intro n hn x hx
    have hLn_sq : app LSeq n ∈ vRank σ_sq := hL_in_Vσsq n hn
    have hLnF : IsFun (app LSeq n) (vRank σ_ω) (vRank σ_ω) := (hL_all n hn).2.1
    have hx_sq : x ∈ vRank σ_sq := vRank_mono_sub oσω oσsq hσω_sub_σsq x hx
    have hy_ω : app (app LSeq n) x ∈ vRank σ_ω := hLnF.app hx
    have hy_sq : app (app LSeq n) x ∈ vRank σ_sq := vRank_mono_sub oσω oσsq hσω_sub_σsq _ hy_ω
    have hMnM : app MSeq n ∈ vRank H := (hM_all n hn).1
    have hMnF : IsFun (app MSeq n) (vRank σ_sq) (vRank σ_sq) := (hM_all n hn).2.1
    have hMn_L_eq : app (app MSeq n) (app LSeq n) = app LSeq (succ n) := hM_diag_L n hn
    have hMn_x_eq : app (app MSeq n) x = app (app LSeq n) x := hM_ext_L n hn x hx
    have hMn_y_eq : app (app MSeq n) (app (app LSeq n) x) = app (app LSeq n) (app (app LSeq n) x) :=
      hM_ext_L n hn _ hy_ω
    have hsn_F : IsFun (app LSeq (succ n)) (vRank σ_ω) (vRank σ_ω) :=
      (hL_all (succ n) (succ_mem_omega hn)).2.1
    have hVsq_cl : ClosedRank σ_sq → True := fun _ => trivial
    -- Push op x (L_n x) ∈ L_n through Elementary (vRank σ_sq) (app MSeq n)
    have hTH_sq : TransSet (vRank σ_sq) := trans_vRank oσsq
    have h_op_mem_src : op x (app (app LSeq n) x) ∈ app LSeq n :=
      hLnF.op_mem.mpr ⟨hx, rfl⟩
    have h_op_eq_M : ∀ a b f : V, a ∈ vRank σ_sq → b ∈ vRank σ_sq → f ∈ vRank σ_sq →
        op a b ∈ f → op (app (app MSeq n) a) (app (app MSeq n) b) ∈ app (app MSeq n) f := by
      intro a b f ha hb hf hmem
      have h_pair_mem : ∃ u v, u ∈ vRank σ_sq ∧ v ∈ vRank σ_sq ∧
          (∀ w, w ∈ vRank σ_sq → (w ∈ u ↔ w = a)) ∧
          (∀ w, w ∈ vRank σ_sq → (w ∈ v ↔ w = a ∨ w = b)) ∧
          ∃ o, o ∈ vRank σ_sq ∧ (∀ w, w ∈ vRank σ_sq → (w ∈ o ↔ w = u ∨ w = v)) ∧ o ∈ f := by
        have hua : up a a ∈ vRank σ_sq := by
          have : op a b ∈ vRank σ_sq := hTH_sq f hf _ hmem
          exact hTH_sq _ this _ (mem_up.mpr (Or.inl rfl))
        have huab : up a b ∈ vRank σ_sq := by
          have : op a b ∈ vRank σ_sq := hTH_sq f hf _ hmem
          exact hTH_sq _ this _ (mem_up.mpr (Or.inr rfl))
        exact ⟨up a a, up a b, hua, huab,
          fun w _ => ⟨fun hw => by rcases mem_up.mp hw with rfl | rfl <;> rfl,
                      fun hw => by rw [hw]; exact mem_up.mpr (Or.inl rfl)⟩,
          fun w _ => mem_up,
          op a b, hTH_sq f hf _ hmem,
          fun w _ => mem_up, hmem⟩
      -- Express op a b ∈ f as a pure first-order Formula over vRank σ_sq!
      let φ : Formula (Fin 3) :=
        -- free vars: 0 = a, 1 = b, 2 = f
        -- ∃ u, ∃ v, ∃ o, (∀ w, w∈u ↔ w=a) ∧ (∀ w, w∈v ↔ w=a ∨ w=b) ∧ (∀ w, w∈o ↔ w=u ∨ w=v) ∧ o ∈ f
        let iffF := fun {α : Type} (ψ₁ ψ₂ : Formula α) =>
          Formula.and (Formula.neg (Formula.and ψ₁ (Formula.neg ψ₂)))
                      (Formula.neg (Formula.and ψ₂ (Formula.neg ψ₁)))
        let orF := fun {α : Type} (ψ₁ ψ₂ : Formula α) =>
          Formula.neg (Formula.and (Formula.neg ψ₁) (Formula.neg ψ₂))
        .neg (.all (.neg (.neg (.all (.neg (.neg (.all (.neg
          (Formula.and
            (.all (iffF (.mem none (some (some (some none))))
                        (.eq none (some (some (some (some 0)))))))
          (Formula.and
            (.all (iffF (.mem none (some (some none)))
                        (orF (.eq none (some (some (some (some 0)))))
                             (.eq none (some (some (some (some 1))))))))
          (Formula.and
            (.all (iffF (.mem none (some none))
                        (orF (.eq none (some (some (some none))))
                             (.eq none (some (some none))))))
            (.mem none (some (some (some 2)))))))))))))))
      have hsat_iff : ∀ (a' b' f' : V), a' ∈ vRank σ_sq → b' ∈ vRank σ_sq → f' ∈ vRank σ_sq →
          (φ.sat (vRank σ_sq) (fun | ⟨0, _⟩ => a' | ⟨1, _⟩ => b' | ⟨2, _⟩ => f') ↔ op a' b' ∈ f') := by
        intro a' b' f' ha' hb' hf'
        have hiffP : ∀ (p q : Prop), (¬(p ∧ ¬q) ∧ ¬(q ∧ ¬p)) ↔ (p ↔ q) := fun p q =>
          ⟨fun ⟨h1, h2⟩ => ⟨fun hp => Classical.byContradiction fun nq => h1 ⟨hp, nq⟩,
                            fun hq => Classical.byContradiction fun np => h2 ⟨hq, np⟩⟩,
           fun ⟨h1, h2⟩ => ⟨fun ⟨hp, nq⟩ => nq (h1 hp), fun ⟨hq, np⟩ => np (h2 hq)⟩⟩
        have horP : ∀ (p q : Prop), ¬(¬p ∧ ¬q) ↔ (p ∨ q) := fun p q =>
          ⟨fun h => Classical.byContradiction fun hne => h ⟨fun hp => hne (Or.inl hp), fun hq => hne (Or.inr hq)⟩,
           fun h ⟨np, nq⟩ => h.elim np nq⟩
        have hexP : ∀ (P : V → Prop), (¬∀ x, x ∈ vRank σ_sq → ¬P x) ↔ ∃ x, x ∈ vRank σ_sq ∧ P x := fun P =>
          ⟨fun h => by
             rcases Classical.not_forall.mp h with ⟨x, hx⟩
             have ⟨hxM, hx⟩ := Classical.not_imp.mp hx
             exact ⟨x, hxM, Classical.byContradiction hx⟩,
           fun ⟨x, hxM, hx⟩ hall => hall x hxM hx⟩
        dsimp only [φ]
        simp only [Formula.sat, extendEnv, hexP, hiffP, horP]
        constructor
        · rintro ⟨u, huM, v, hvM, o, hoM, hu_eq, hv_eq, ho_eq, hof⟩
          have hu' : u = up a' a' := ext fun w =>
            ⟨fun hw => mem_up.mpr (Or.inl ((hu_eq w (hTH_sq u huM w hw)).mp hw)),
             fun hw => by
               have hwa : w = a' := by rcases mem_up.mp hw with rfl | rfl <;> rfl
               exact (hu_eq w (hwa ▸ ha')).mpr hwa⟩
          have hv' : v = up a' b' := ext fun w =>
            ⟨fun hw => mem_up.mpr ((hv_eq w (hTH_sq v hvM w hw)).mp hw),
             fun hw => (hv_eq w (by rcases mem_up.mp hw with rfl | rfl; exact ha'; exact hb')).mpr (mem_up.mp hw)⟩
          have ho' : o = op a' b' := ext fun w =>
            ⟨fun hw => mem_up.mpr (by
               rcases (ho_eq w (hTH_sq o hoM w hw)).mp hw with rfl | rfl
               · exact Or.inl hu'
               · exact Or.inr hv'),
             fun hw => (ho_eq w (by rcases mem_up.mp hw with rfl | rfl; exact hu' ▸ huM; exact hv' ▸ hvM)).mpr (by
               rcases mem_up.mp hw with rfl | rfl
               · exact Or.inl hu'.symm
               · exact Or.inr hv'.symm)⟩
          rwa [← ho']
        · intro hmem'
          have hoM : op a' b' ∈ vRank σ_sq := hTH_sq f' hf' _ hmem'
          have huM : up a' a' ∈ vRank σ_sq := hTH_sq _ hoM _ (mem_up.mpr (Or.inl rfl))
          have hvM : up a' b' ∈ vRank σ_sq := hTH_sq _ hoM _ (mem_up.mpr (Or.inr rfl))
          refine ⟨up a' a', huM, up a' b', hvM, op a' b', hoM, ?_, ?_, ?_, hmem'⟩
          · intro w _
            exact ⟨fun hw => by rcases mem_up.mp hw with rfl | rfl <;> rfl,
                   fun hw => by rw [hw]; exact mem_up.mpr (Or.inl rfl)⟩
          · intro w _
            exact mem_up
          · intro w _
            exact mem_up
      let env3 : Fin 3 → V := fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => f
      have hsrc_sat := (hsat_iff a b f ha hb hf).mpr hmem
      have htgt_sat := ((hM_all n hn).2.2 φ env3
        (fun k => match k with | ⟨0, _⟩ => ha | ⟨1, _⟩ => hb | ⟨2, _⟩ => hf)).mp hsrc_sat
      have hfn : (fun k => app (app MSeq n) (env3 k)) =
          (fun | ⟨0, _⟩ => app (app MSeq n) a | ⟨1, _⟩ => app (app MSeq n) b | ⟨2, _⟩ => app (app MSeq n) f) := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hfn] at htgt_sat
      exact (hsat_iff _ _ _ (hMnF.app ha) (hMnF.app hb) (hMnF.app hf)).mp htgt_sat
    have _ := hVsq_cl
    have hop_tgt := h_op_eq_M x (app (app LSeq n) x) (app LSeq n) hx_sq hy_sq hLn_sq h_op_mem_src
    rw [hMn_x_eq, hMn_y_eq, hMn_L_eq] at hop_tgt
    exact (hsn_F.op_mem.mp hop_tgt).2
  -- Critical-point chain dSeq in σ_O for aperiodicity & non-commutativity
  have hκ_sub_ρ0 : κ ⊆ ρ ∅ := by
    have h := oneExtendible_kappa_sub_kRank_trace oκ oH ep cp
    have hu0 : app uSeq ∅ = trace p κ κ := by
      unfold uSeq iterOrdSeq; rw [omegaRec_zero (by definable)]
    simpa [ρ, hu0] using h
  let S := sep σ_O (fun δ => κ ⊆ δ ∧ app r₀ δ ≠ δ)
  have hρ0_S : ρ ∅ ∈ S := (mem_sep (by definable)).mpr
    ⟨hρ_mem_σ ∅ empty_mem_omega, hκ_sub_ρ0, fun heq => by
      have h1 := hρ_shift ∅ empty_mem_omega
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
    have hle : δstar ⊆ app r₀ δstar := elem_ord_self_sub_215 cH er₀ hδH
    have o_rδ : Ord (app r₀ δstar) :=
      (isOrdM_iff hTH (er₀.1.app hδM)).mp <|
        (up_emb1_215 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
          cH er₀ hδM).mp ((isOrdM_iff hTH hδM).mpr oδ)
    rcases oδ.trichotomy o_rδ with h | h | h
    · exact h
    · exact (hδ_mov h.symm).elim
    · exact (mem_not_self _ (hle _ h)).elim
  have hδ_least : ∀ α, α ∈ δstar → κ ⊆ α → app r₀ α = α := by
    intro α hαδ hκα
    exact Classical.byContradiction fun hne => by
      have hασ : α ∈ σ_O := oσ.1 _ hδσ _ hαδ
      exact hδmin α hαδ ((mem_sep (by definable)).mpr ⟨hασ, hκα, hne⟩)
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
      have henF : IsFun (app eSeq n) (vRank σ_O) (vRank σ_O) := (he_all n hn).2.1
      have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
      have hds_σ : app dSeq (succ n) ∈ σ_O := by
        rw [hd_succ n hn]
        have h := (up_emb2_215 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er₀ hdM hσM).mp hdσ
        rwa [hσ_fix] at h
      have hκ_ds : κ ∈ app dSeq (succ n) := by
        rw [hd_succ n hn]
        have h := (up_emb2_215 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er₀ hκM hdM).mp hκd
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
        have happ := elem_app_eq_215 cH er₀ henM hdM hyM (henF.op_mem.mpr ⟨hdVσ, rfl⟩)
          (fun z _ hz => (henF.op_mem.mp hz).2)
        rw [happ]
        intro heq
        exact hmov (elem_inj_215 cH er₀ hyM hdM heq)
      have hds_least : ∀ α, α ∈ app dSeq (succ n) → κ ⊆ α → app (app eSeq (succ n)) α = α := by
        have dpL : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ α, α ∈ i.1.2 →
              (∀ z, z ∈ M → z ∈ i.1.1.2 → z ∈ α) → op α α ∈ i.2) :=
          UP.ball isVM_tr215 UT.last.old
            (UP.imp (UP.all (UP.imp (UP.mem .last UT.last.old.old.old.old) (UP.mem .last UT.last.old)))
              (UP.opMem isVM_tr215 .last .last UT.last.old))
        have hsrc : ∀ α, α ∈ app dSeq n →
            (∀ z, z ∈ vRank H → z ∈ κ → z ∈ α) → op α α ∈ app eSeq n := by
          intro α hα hsub
          have hκα : κ ⊆ α := fun z hz => hsub z (hTH _ hκM _ hz) hz
          have hαVσ : α ∈ vRank σ_O := ord_mem_vRank oσ (oσ.1 _ hdσ _ hα)
          exact henF.op_mem.mpr ⟨hαVσ, (hleast α hα hκα).symm⟩
        have htgt := (up_emb3_215
          (p := fun M k' d' e' => ∀ α, α ∈ d' → (∀ z, z ∈ M → z ∈ k' → z ∈ α) → op α α ∈ e')
          dpL cH er₀ hκM hdM henM).mp hsrc
        rw [hfixκ, ← hd_succ n hn, ← he_succ n hn] at htgt
        intro α hα hκα
        have hop := htgt α hα (fun z _ hz => hκα z hz)
        exact ((he_all (succ n) (succ_mem_omega hn)).2.1.op_mem.mp hop).2.symm
      exact ⟨hds_σ, hκ_ds, hds_lt, hds_mov, hds_least⟩
  have hmono : ∀ n, n ∈ omega V → ∀ m, m ∈ n → app dSeq m ∈ app dSeq n := by
    refine omega_induction (fun n => ∀ m, m ∈ n → app dSeq m ∈ app dSeq n)
      (by unfold dSeq iterOrdSeq; definable)
      (fun m hm => (not_mem_empty m hm).elim) ?_
    intro n hn ih m hm
    rcases mem_succ.mp hm with hmn | rfl
    · exact (oσ.mem (hchain (succ n) (succ_mem_omega hn)).1).mem_trans
        (hchain n hn).2.2.1 (ih m hmn)
    · exact (hchain m hn).2.2.1
  have hstep_d : ∀ n, n ∈ omega V → app (app eSeq n) (app dSeq n) = app dSeq (succ n) := by
    refine omega_induction (fun n => app (app eSeq n) (app dSeq n) = app dSeq (succ n))
      (by unfold eSeq dSeq iterOrdSeq; definable) ?_ ?_
    · rw [he_zero, hd_succ ∅ empty_mem_omega, hd_zero, he₀_app δstar (ord_mem_vRank oσ hδσ)]
    · intro n hn ih
      have henM : app eSeq n ∈ vRank H := (he_all n hn).1
      have henF : IsFun (app eSeq n) (vRank σ_O) (vRank σ_O) := (he_all n hn).2.1
      have hdVσ : app dSeq n ∈ vRank σ_O := ord_mem_vRank oσ (hchain n hn).1
      have hdM : app dSeq n ∈ vRank H := hTH _ hVσM _ hdVσ
      have hyVσ : app (app eSeq n) (app dSeq n) ∈ vRank σ_O := henF.app hdVσ
      have hyM : app (app eSeq n) (app dSeq n) ∈ vRank H := hTH _ hVσM _ hyVσ
      rw [he_succ n hn, hd_succ n hn, hd_succ (succ n) (succ_mem_omega hn), ← ih]
      exact elem_app_eq_215 cH er₀ henM hdM hyM (henF.op_mem.mpr ⟨hdVσ, rfl⟩)
        (fun z _ hz => (henF.op_mem.mp hz).2)
  -- Aperiodicity of LSeq and MSeq
  have hL_pair : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app LSeq m ≠ app LSeq n := by
    intro m hm n hn hmn heq
    have hd_lt : app dSeq m ∈ app dSeq n := hmono n hn m hmn
    have hκ_sub : κ ⊆ app dSeq m := (oσ.mem (hchain m hm).1).1 κ (hchain m hm).2.1
    have hdVσ : app dSeq m ∈ vRank σ_O := ord_mem_vRank oσ (hchain m hm).1
    have h1 := hL_ext_e m hm (app dSeq m) hdVσ
    have h2 := hL_ext_e n hn (app dSeq m) hdVσ
    rw [heq] at h1
    have he_eq : app (app eSeq m) (app dSeq m) = app (app eSeq n) (app dSeq m) :=
      h1.symm.trans h2
    have hfix := (hchain n hn).2.2.2.2 (app dSeq m) hd_lt hκ_sub
    exact (hchain m hm).2.2.2.1 (he_eq.trans hfix)
  have hM_pair : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app MSeq m ≠ app MSeq n := by
    intro m hm n hn hmn heq
    have hd_lt : app dSeq m ∈ app dSeq n := hmono n hn m hmn
    have hκ_sub : κ ⊆ app dSeq m := (oσ.mem (hchain m hm).1).1 κ (hchain m hm).2.1
    have hdVσ : app dSeq m ∈ vRank σ_O := ord_mem_vRank oσ (hchain m hm).1
    have h1 := hM_ext_e m hm (app dSeq m) hdVσ
    have h2 := hM_ext_e n hn (app dSeq m) hdVσ
    rw [heq] at h1
    have he_eq : app (app eSeq m) (app dSeq m) = app (app eSeq n) (app dSeq m) :=
      h1.symm.trans h2
    have hfix := (hchain n hn).2.2.2.2 (app dSeq m) hd_lt hκ_sub
    exact (hchain m hm).2.2.2.1 (he_eq.trans hfix)
  -- Theorem 3(a): Anti-Idempotence
  have hM_anti_idem : ∀ n, n ∈ omega V → app (app MSeq n) (app LSeq n) = app LSeq n → False := by
    intro n hn hidem
    rw [hM_diag_L n hn] at hidem
    exact hL_pair n hn (succ n) (succ_mem_omega hn) (self_mem_succ n) hidem.symm
  -- Theorem 3(b): Non-r₀-Fixedness
  have hM_mov : ∀ n, n ∈ omega V → app r₀ (app MSeq n) = app MSeq n → False := by
    intro n hn hfix
    exact hM_pair n hn (succ n) (succ_mem_omega hn) (self_mem_succ n)
      (hfix.symm.trans (hM_succ n hn).symm)
  -- Theorem 3(c): Adjacent Non-Commutativity on vRank σ_sq
  have hM_noncomm : ∀ n, n ∈ omega V →
      (∀ x, x ∈ vRank σ_sq →
        app (app MSeq (succ n)) (app (app MSeq n) x) =
          app (app MSeq n) (app (app MSeq (succ n)) x)) → False := by
    intro n hn hcomm
    have hsn : succ n ∈ omega V := succ_mem_omega hn
    have hdVσ : app dSeq n ∈ vRank σ_O := ord_mem_vRank oσ (hchain n hn).1
    have hdVσsq : app dSeq n ∈ vRank σ_sq := vRank_mono_sub oσ oσsq hσO_sub_σsq _ hdVσ
    have hdsVσ : app dSeq (succ n) ∈ vRank σ_O := ord_mem_vRank oσ (hchain (succ n) hsn).1
    have hκ_sub : κ ⊆ app dSeq n := (oσ.mem (hchain n hn).1).1 κ (hchain n hn).2.1
    have h := hcomm (app dSeq n) hdVσsq
    rw [hM_ext_e n hn _ hdVσ, hstep_d n hn,
        hM_ext_e (succ n) hsn _ hdsVσ,
        hM_ext_e (succ n) hsn _ hdVσ,
        (hchain (succ n) hsn).2.2.2.2 (app dSeq n) (hchain n hn).2.2.1 hκ_sub,
        hM_ext_e n hn _ hdVσ, hstep_d n hn] at h
    exact (hchain (succ n) hsn).2.2.2.1 h
  refine ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ,
    fun n hn => ⟨(hM_all n hn).1, (hM_all n hn).2,
      hL_in_Vσsq n hn,
      hM_ext_L n hn,
      hM0_sh_L n hn,
      hM_lsd_L n hn,
      hM_diag_L n hn⟩,
    hL_sq_shift,
    hM_conj,
    hM_pair,
    fun n hn => ⟨hM_anti_idem n hn, hM_mov n hn, hM_noncomm n hn⟩⟩

/-- **Theorem 1 (`Wave 105 Gen-215`)**:
From ONLY a single `1-ext(κ, H, p)` witness + `IsIntElem (vRank κ) q`, pure `ZF` proves the
existence of the transfinite `V_{σ_O + ω²}` Laver tower `MSeq` acting directly on `LSeq ∈ V_{σ_O + ω²}`
with shift, left self-distributivity, and diagonal self-application. -/
theorem oneExtendible_intI3_forces_laver_tower_on_VsigmaO_omega_sq_acting_on_LSeq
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let L₀ := graph (vRank σ_ω) (app r₀)
      let LSeq := iterOrdSeq r₀ L₀
      let M₀ := graph (vRank σ_sq) (app r₀)
      let MSeq := iterOrdSeq r₀ M₀
      ∀ n, n ∈ omega V →
        app MSeq n ∈ vRank H ∧
        Elementary (vRank σ_sq) (app MSeq n) ∧
        app LSeq n ∈ vRank σ_sq ∧
        (∀ x, x ∈ vRank σ_ω → app (app MSeq n) x = app (app LSeq n) x) ∧
        app (app MSeq ∅) (app LSeq n) = app LSeq (succ n) ∧
        (∀ k, k ∈ omega V →
          app (app MSeq ∅) (app (app MSeq k) (app LSeq n)) =
            app (app MSeq (succ k)) (app (app MSeq ∅) (app LSeq n)) ∧
          app (app MSeq ∅) (app (app MSeq k) (app LSeq n)) =
            app (app MSeq (succ k)) (app LSeq (succ n))) ∧
        app (app MSeq n) (app LSeq n) = app LSeq (succ n) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, h1, _, _, _, _⟩ :=
    oneExtendible_w105_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, h1⟩

/-- **Theorem 2 (`Wave 105 Gen-215`)**:
Square-to-shift identity `L_n(L_n(x)) = L_{n+1}(L_n(x))` on ALL of `V_{σ_O + ω}`,
exact Laver conjugation on ALL of `V_{σ_O + ω²}`, and aperiodicity / pairwise distinctness of `MSeq`. -/
theorem oneExtendible_intI3_laver_square_to_shift_on_VsigmaO_plus_omega_and_MSeq_aperiodicity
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let L₀ := graph (vRank σ_ω) (app r₀)
      let LSeq := iterOrdSeq r₀ L₀
      let M₀ := graph (vRank σ_sq) (app r₀)
      let MSeq := iterOrdSeq r₀ M₀
      (∀ n, n ∈ omega V → ∀ x, x ∈ vRank σ_ω →
        app (app LSeq n) (app (app LSeq n) x) =
          app (app LSeq (succ n)) (app (app LSeq n) x)) ∧
      (∀ n, n ∈ omega V → ∀ x, x ∈ vRank σ_sq →
        app (app MSeq ∅) (app (app MSeq n) x) =
          app (app MSeq (succ n)) (app (app MSeq ∅) x)) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app MSeq m ≠ app MSeq n) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hsq, hconj, hpair, _⟩ :=
    oneExtendible_w105_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hsq, hconj, hpair⟩

/-- **Theorem 3 (`Wave 105 Gen-215`, `⊢ False`)**:
Anti-idempotence `M_n(L_n) ≠ L_n`, non-`r₀`-fixedness `r₀(M_n) ≠ M_n`, and adjacent
non-commutativity of `M_{n+1}, M_n` on `vRank σ_sq`. -/
theorem no_1extendible_intI3_with_idempotent_fixed_or_commuting_laver_on_VsigmaO_omega_sq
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let L₀ := graph (vRank σ_ω) (app r₀)
      let LSeq := iterOrdSeq r₀ L₀
      let M₀ := graph (vRank σ_sq) (app r₀)
      let MSeq := iterOrdSeq r₀ M₀
      ∀ n, n ∈ omega V →
        (app (app MSeq n) (app LSeq n) = app LSeq n → False) ∧
        (app r₀ (app MSeq n) = app MSeq n → False) ∧
        ((∀ x, x ∈ vRank σ_sq →
          app (app MSeq (succ n)) (app (app MSeq n) x) =
            app (app MSeq n) (app (app MSeq (succ n)) x)) → False) := by
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, _, _, _, hno⟩ :=
    oneExtendible_w105_master oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hno⟩

end OneExtendibleTRVSigmaOOmegaSqLaverTowerCliff

/-! ## Section 5: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_forces_laver_tower_on_VsigmaO_omega_sq_acting_on_LSeq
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let L₀ := graph (vRank σ_ω) (app r₀)
        let LSeq := iterOrdSeq r₀ L₀
        let M₀ := graph (vRank σ_sq) (app r₀)
        let MSeq := iterOrdSeq r₀ M₀
        ∀ n, n ∈ omega V →
          app MSeq n ∈ vRank H ∧
          Elementary (vRank σ_sq) (app MSeq n) ∧
          app LSeq n ∈ vRank σ_sq ∧
          (∀ x, x ∈ vRank σ_ω → app (app MSeq n) x = app (app LSeq n) x) ∧
          app (app MSeq ∅) (app LSeq n) = app LSeq (succ n) ∧
          (∀ k, k ∈ omega V →
            app (app MSeq ∅) (app (app MSeq k) (app LSeq n)) =
              app (app MSeq (succ k)) (app (app MSeq ∅) (app LSeq n)) ∧
            app (app MSeq ∅) (app (app MSeq k) (app LSeq n)) =
              app (app MSeq (succ k)) (app LSeq (succ n))) ∧
          app (app MSeq n) (app LSeq n) = app LSeq (succ n) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_laver_tower_on_VsigmaO_omega_sq_acting_on_LSeq
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_laver_square_to_shift_on_VsigmaO_plus_omega_and_MSeq_aperiodicity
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let L₀ := graph (vRank σ_ω) (app r₀)
        let LSeq := iterOrdSeq r₀ L₀
        let M₀ := graph (vRank σ_sq) (app r₀)
        let MSeq := iterOrdSeq r₀ M₀
        (∀ n, n ∈ omega V → ∀ x, x ∈ vRank σ_ω →
          app (app LSeq n) (app (app LSeq n) x) =
            app (app LSeq (succ n)) (app (app LSeq n) x)) ∧
        (∀ n, n ∈ omega V → ∀ x, x ∈ vRank σ_sq →
          app (app MSeq ∅) (app (app MSeq n) x) =
            app (app MSeq (succ n)) (app (app MSeq ∅) x)) ∧
        (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app MSeq m ≠ app MSeq n) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_laver_square_to_shift_on_VsigmaO_plus_omega_and_MSeq_aperiodicity
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_idempotent_fixed_or_commuting_laver_on_VsigmaO_omega_sq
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let L₀ := graph (vRank σ_ω) (app r₀)
        let LSeq := iterOrdSeq r₀ L₀
        let M₀ := graph (vRank σ_sq) (app r₀)
        let MSeq := iterOrdSeq r₀ M₀
        ∀ n, n ∈ omega V →
          (app (app MSeq n) (app LSeq n) = app LSeq n → False) ∧
          (app r₀ (app MSeq n) = app MSeq n → False) ∧
          ((∀ x, x ∈ vRank σ_sq →
            app (app MSeq (succ n)) (app (app MSeq n) x) =
              app (app MSeq n) (app (app MSeq (succ n)) x)) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_idempotent_fixed_or_commuting_laver_on_VsigmaO_omega_sq
      oκ oH ep cp hq cqc hcκ

end
end Bk
