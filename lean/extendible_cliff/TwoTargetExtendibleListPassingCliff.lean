import OneExtendibleKetonenRigidityAndSecondCritCliff
import TwoMaps

/-!
# Two-Target Extendible List-Passing Cliff (`Wave 64 Gen-174`, `LW-530`)

Stage 2 / Direction C of `zfr-reinhardt-research`:
Ports `TwoMaps.lean`'s exact `TwinSeries` engine onto a two-target extendibility
hypothesis + `ListPassingIntI3(κ)` in pure first-order `ZF`
(**zero `AC`, zero `DC`, zero `UA`, zero `ProtoBerkeley`, zero arbitrary transitive sets `M`**).

## Mathematical Precision Note on `d`'s Domain Rank
A 1-extendible map `d : V_{κ+1} ≺ V_{H₁+1}` cannot be applied to an ultrafilter
`u ∈ KW κ κ` or a list `s : ω → KW κ κ`, because any ultrafilter `u ⊆ pow κ`
contains `κ ∉ V_κ`, so `u ∈ V_{κ+2} \ V_{κ+1}` (and `s ∈ V_{κ+2} \ V_{κ+1}`).
Therefore the **exact minimal** two-target setup takes:
- `d : V_{θ₁} ≺ V_{θ₂}` (`crit(d) = κ`, `app d κ = H₁`) where `θ₁, θ₂` are `ClosedRank`
  with `κ ∈ θ₁` and `H₁ ∈ θ₂` (so `V_{θ₁}, V_{θ₂}` are `IsVModel` and contain
  `KW κ κ`, `s : ω → KW κ κ`, and `vRank κ` with full `IsIntElemRelM` absoluteness);
- `e : V_{κ+1} ≺ V_{H₂+1}` (`crit(e) = κ`) — **only 1-extendible** — with `H₁ ∈ H₂`!

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`:
1. `TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e`
2. `kRankBound H₁ H₂` (also proved automatically from `ClosedRank H₁`, `ClosedRank H₂`,
   `H₁ ∈ H₂` via `Thin.bound`!)
3. `ListPassingIntI3 κ`
4. `twoTargetExt_build_twinSeries`: builds the exact `TwinSeries`-style `ω`-sequences `(b, s)`.
5. `no_twoTargetExt_listPassingIntI3` (**unconditional pure-`ZF` `⊢ False`**).
6. `no_twoTargetExt_listPassingIntI3_auto` (drops the redundant `kRankBound` hypothesis).
7. `no_extendible_listPassingIntI3` (**corollary for `Extendible`-strength unbounded targets**).
8. `ModelsZFAxioms.*` lifts for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section TwoTargetExtendibleListPassingCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Core Definitions -/

/-- Exact two-target extendibility setup at `κ`:
    - `d : V_{θ₁} ≺ V_{θ₂}` with `crit(d) = κ`, `app d κ = H₁`, `ClosedRank θ₁`, `ClosedRank θ₂`, `κ ∈ θ₁`, `H₁ ∈ θ₂`;
    - `e : V_{κ+1} ≺ V_{H₂+1}` (1-extendible!) with `crit(e) = κ`, `H₁ ∈ H₂`. -/
def TwoTargetExt (κ H₁ H₂ θ₁ θ₂ d e : V) : Prop :=
  ClosedRank κ ∧ ClosedRank H₁ ∧ ClosedRank H₂ ∧
  ClosedRank θ₁ ∧ ClosedRank θ₂ ∧
  κ ∈ θ₁ ∧ H₁ ∈ θ₂ ∧ H₁ ∈ H₂ ∧
  ElemEmb (vRank θ₁) (vRank θ₂) d ∧ CriticalAt d κ ∧ app d κ = H₁ ∧
  ElemEmb (vRank (succ κ)) (vRank (succ H₂)) e ∧ CriticalAt e κ

/-- Ketonen-rank ceiling: every ultrafilter in `KW H₁ H₁` has Ketonen rank inside `H₂`. -/
def kRankBound (H₁ H₂ : V) : Prop :=
  ∀ u, u ∈ KW H₁ H₁ → app (kRank H₁ H₁) u ∈ H₂

/-- Countable-list-passing internal elementary embedding axiom at `κ`:
    for every `ω`-list `s : ω → KW κ κ`, there exist an internal elementary
    embedding `t : V_κ ≺ V_κ` and an ordinal `x ∈ κ` such that `movedSet t κ ∉ app s n`
    for all `n ∈ ω` and `app t x ≠ x`. -/
def ListPassingIntI3 (κ : V) : Prop :=
  ∀ s, IsFun s (omega V) (KW κ κ) →
    ∃ t x,
      IsIntElem (vRank κ) t ∧
      (∀ n, n ∈ omega V → movedSet t κ ∉ app s n) ∧
      x ∈ κ ∧ app t x ≠ x

/-- The `TwinSeries` witness built from `TwoTargetExt`. -/
structure TwoTargetTwinSeries (κ H₁ H₂ d e b s : V) : Prop where
  start : app b ∅ = H₁
  bounded : ∀ n, n ∈ omega V → app b n ∈ H₂
  step : ∀ n, n ∈ omega V →
    app b (succ n) = app (kRank H₁ H₁) (app d (app s n))
  list : IsFun s (omega V) (KW κ κ)
  derived : ∀ n, n ∈ omega V → app s n = trace e κ (app b n)

/-! ## Section 2: `UP IsVModel` Combinators & Helper Lemmas -/

private theorem isVM_tr174 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem UP_emb2_174 {p : V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more (fun M i => p M i.1.2 i.2))
    {M N j x y : V} (hM : IsVModel M) (hN : IsVModel N) (ej : ElemEmb M N j)
    (hx : x ∈ M) (hy : y ∈ M) :
    p M x y ↔ p N (app j x) (app j y) := by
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
  have hiM : InM M (Γ := (Ctx.nil V).more.more) (((), x), y) :=
    ((InM.nil M ()).more hx).more hy
  have hiN : InM N (Γ := (Ctx.nil V).more.more) (((), app j x), app j y) :=
    ((InM.nil N ()).more (ej.1.app hx)).more (ej.1.app hy)
  have h1 := hφ M hM (((), x), y) hiM
  have h2 := hφ N hN (((), app j x), app j y) hiN
  have hvM : ∀ k, v (((), x), y) k ∈ M := fun k => match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy
  have h3 := ej.2 φ (v (((), x), y)) hvM
  have hfun : (fun k => app j (v (((), x), y) k)) = v (((), app j x), app j y) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

private theorem UP_emb4_174 {p : V → V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {M N j x y z w : V} (hM : IsVModel M) (hN : IsVModel N) (ej : ElemEmb M N j)
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (hw : w ∈ M) :
    p M x y z w ↔ p N (app j x) (app j y) (app j z) (app j w) := by
  let v : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
    match k with | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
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
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more.more) (((((), x), y), z), w) :=
    ((((InM.nil M ()).more hx).more hy).more hz).more hw
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more.more) (((((), app j x), app j y), app j z), app j w) :=
    ((((InM.nil N ()).more (ej.1.app hx)).more (ej.1.app hy)).more (ej.1.app hz)).more (ej.1.app hw)
  have h1 := hφ M hM (((((), x), y), z), w) hiM
  have h2 := hφ N hN (((((), app j x), app j y), app j z), app j w) hiN
  have hvM : ∀ k, v (((((), x), y), z), w) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz | ⟨3, _⟩ => hw
  have h3 := ej.2 φ (v (((((), x), y), z), w)) hvM
  have hfun : (fun k => app j (v (((((), x), y), z), w) k)) = v (((((), app j x), app j y), app j z), app j w) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

/-- `TwoTargetExt` automatically implies `kRankBound H₁ H₂` via `Thin.bound`. -/
theorem TwoTargetExt.kRankBound {κ H₁ H₂ θ₁ θ₂ d e : V}
    (ht : TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e) : kRankBound H₁ H₂ := by
  obtain ⟨_, cH₁, cH₂, _, _, _, _, hH₁₂, _, _, _, _, _⟩ := ht
  have hfun : IsFun (kRank H₁ H₁) (KW H₁ H₁) H₂ :=
    cH₁.thin.bound cH₁.ord cH₂.thin cH₂.ord hH₁₂
  exact fun _ hu => hfun.app hu

/-- An elementary embedding `d : V_{θ₁} ≺ V_{θ₂}` (`app d κ = H₁`) sends
    `KW κ κ` into `KW H₁ H₁`. -/
theorem closedV_emb_mem_KW {κ H₁ θ₁ θ₂ d u : V}
    (cθ₁ : ClosedRank θ₁) (cθ₂ : ClosedRank θ₂)
    (hκθ₁ : κ ∈ θ₁) (hH₁θ₂ : H₁ ∈ θ₂)
    (ed : ElemEmb (vRank θ₁) (vRank θ₂) d) (hdκ : app d κ = H₁)
    (hu : u ∈ KW κ κ) :
    app d u ∈ KW H₁ H₁ := by
  have hM₁ : IsVModel (vRank θ₁) := Or.inl ⟨θ₁, cθ₁, rfl⟩
  have hM₂ : IsVModel (vRank θ₂) := Or.inl ⟨θ₂, cθ₂, rfl⟩
  have htr₁ : TransSet (vRank θ₁) := trans_vRank cθ₁.ord
  have htr₂ : TransSet (vRank θ₂) := trans_vRank cθ₂.ord
  have hcl₁ := vRank_limit_closed cθ₁.ord cθ₁.omega_mem cθ₁.limit
  have hcl₂ := vRank_limit_closed cθ₂.ord cθ₂.omega_mem cθ₂.limit
  have hκM : κ ∈ vRank θ₁ := ord_mem_vRank cθ₁.ord hκθ₁
  have hH₁M : H₁ ∈ vRank θ₂ := ord_mem_vRank cθ₂.ord hH₁θ₂
  have hPκ : pow κ ∈ vRank θ₁ := hcl₁.2.2.2.1 hκM
  have hPPκ : pow (pow κ) ∈ vRank θ₁ := hcl₁.2.2.2.1 hPκ
  have hFκ : funcs κ κ ∈ vRank θ₁ := vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit hκM hκM
  have hPFκ : pow (funcs κ κ) ∈ vRank θ₁ := hcl₁.2.2.2.1 hFκ
  have hFFκ : funcs (funcs κ κ) κ ∈ vRank θ₁ := vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit hFκ hκM
  have hKWκ : KW κ κ ∈ vRank θ₁ := hcl₁.2.2.2.2 hPPκ (KW_sub κ κ)
  have huM : u ∈ vRank θ₁ := htr₁ _ hKWκ u hu
  have hPH₁ : pow H₁ ∈ vRank θ₂ := hcl₂.2.2.2.1 hH₁M
  have hPPH₁ : pow (pow H₁) ∈ vRank θ₂ := hcl₂.2.2.2.1 hPH₁
  have hFH₁ : funcs H₁ H₁ ∈ vRank θ₂ := vRank_limit_funcs cθ₂.ord cθ₂.omega_mem cθ₂.limit hH₁M hH₁M
  have hPFH₁ : pow (funcs H₁ H₁) ∈ vRank θ₂ := hcl₂.2.2.2.1 hFH₁
  have hFFH₁ : funcs (funcs H₁ H₁) H₁ ∈ vRank θ₂ := vRank_limit_funcs cθ₂.ord cθ₂.omega_mem cθ₂.limit hFH₁ hH₁M
  have hKW_img := (UP.emb3 (UP.isKWM_v UT.last.old.old UT.last.old .last)
    hM₁ hM₂ ed hκM hκM hKWκ).mp
    ((isKWM_v_iff htr₁ hκM hκM hPκ hPPκ hFκ hPFκ hFFκ hKWκ).mpr rfl)
  rw [hdκ] at hKW_img
  have hKW_eq := (isKWM_v_iff htr₂ hH₁M hH₁M hPH₁ hPPH₁ hFH₁ hPFH₁ hFFH₁ (ed.1.app hKWκ)).mp hKW_img
  have hm := (UP_emb2_174 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last)
    hM₁ hM₂ ed huM hKWκ).mp hu
  rwa [hKW_eq] at hm

/-- An elementary embedding `r : V_H ≺ V_H` fixing `A ∈ H` commutes with `kRank A A`
    on any `D ∈ KW A A` whose Ketonen rank lies in `H`. -/
theorem elementary_kRank_comm_of_fix {A H r D : V}
    (cA : ClosedRank A) (cH : ClosedRank H) (hAH : A ∈ H)
    (er : Elementary (vRank H) r) (hfixA : app r A = A)
    (hD : D ∈ KW A A) (hρH : app (kRank A A) D ∈ H) :
    app r (app (kRank A A) D) = app (kRank A A) (app r D) := by
  let ρ := app (kRank A A) D
  have oA : Ord A := cA.ord
  have oH : Ord H := cH.ord
  have hwf : WFOn (KW A A) (KRel A A) := cA.thin.kwf oA
  have hrD_kw : app r D ∈ KW A A :=
    (elementary_moveLaws_of_fix_kappa cA cH hAH er hfixA hD).2
  have oρ : Ord ρ := oH.mem hρH
  let Kρ := sep (KW A A) (fun E => app (kRank A A) E ∈ succ ρ)
  let gρ := graph Kρ (app (kRank A A))
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hM : TransSet (vRank H) := trans_vRank oH
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hAM : A ∈ vRank H := ord_mem_vRank oH hAH
  have hKWA_M : KW A A ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hAM)) (KW_sub A A)
  have hKρM : Kρ ∈ vRank H := hcl.2.2.2.2 hKWA_M (fun _ hz => ((mem_sep (by definable)).mp hz).1)
  have hgρ_fun : IsFun gρ Kρ (succ ρ) :=
    isFun_graph (by definable) (fun E hE => ((mem_sep (by definable)).mp hE).2)
  have hsρM : succ ρ ∈ vRank H := ord_mem_vRank oH (cH.limit ρ hρH)
  have hgρM : gρ ∈ vRank H :=
    hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKρM hsρM) gρ (mem_funcs.mpr hgρ_fun)
  have hρM : ρ ∈ vRank H := ord_mem_vRank oH hρH
  have hDM : D ∈ vRank H := hM _ hKWA_M _ hD
  have hcert_src : IsPartialKRankM (vRank H) A A (KW A A) gρ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z _ hz
      obtain ⟨E, hEK, rfl⟩ := (mem_graph (by definable)).mp hz
      have hEkw := ((mem_sep (by definable)).mp hEK).1
      have hβ_ord : Ord (app (kRank A A) E) := hwf.rankOrd (KRel_def A A) hEkw
      have hβM : app (kRank A A) E ∈ vRank H := hM _ hsρM _ ((mem_sep (by definable)).mp hEK).2
      exact ⟨E, hM _ hKWA_M E hEkw, hEkw, app (kRank A A) E, hβM,
        (isOrdM_iff hM hβM).mpr hβ_ord, rfl⟩
    · intro E _ β₁ _ β₂ _ h1 h2
      exact (hgρ_fun.op_mem.mp h1).2.trans (hgρ_fun.op_mem.mp h2).2.symm
    · intro E _ β _ hEβ C _ hCK hCE
      have hE_mem : E ∈ Kρ := (hgρ_fun.op_mem.mp hEβ).1
      have hE_lt : app (kRank A A) E ∈ succ ρ := ((mem_sep (by definable)).mp hE_mem).2
      have hEkw := ((mem_sep (by definable)).mp hE_mem).1
      have hCE' : KRel A A C E :=
        (isKRelM_iff cH hAH (ultra_of_mem_KW hEkw) (hM _ hKWA_M C hCK) (hM _ hKWA_M E hEkw)).mp hCE
      have hlt := kRank_lt hwf hCK hEkw hCE'
      have hC_mem : C ∈ Kρ := (mem_sep (by definable)).mpr ⟨hCK, oρ.succ.1 _ hE_lt _ hlt⟩
      exact ⟨app (kRank A A) C, hM _ hsρM _ ((mem_sep (by definable)).mp hC_mem).2,
        hgρ_fun.op_mem.mpr ⟨hC_mem, (app_graph (by definable) hC_mem).symm⟩⟩
    · intro E _ β _ hEβ α _
      have hE_mem : E ∈ Kρ := (hgρ_fun.op_mem.mp hEβ).1
      have hEkw := ((mem_sep (by definable)).mp hE_mem).1
      have hE_lt : app (kRank A A) E ∈ succ ρ := ((mem_sep (by definable)).mp hE_mem).2
      have hβ_eq : β = app (kRank A A) E := ((hgρ_fun.op_mem.mp hEβ).2).trans (app_graph (by definable) hE_mem)
      rw [hβ_eq]; unfold kRank
      rw [hwf.rank_mem_iff (KRel_def A A) hEkw]
      constructor
      · rintro ⟨C, hCK, hCE, hαC⟩
        have hlt := kRank_lt hwf hCK hEkw hCE
        have hC_mem : C ∈ Kρ := (mem_sep (by definable)).mpr ⟨hCK, oρ.succ.1 _ hE_lt _ hlt⟩
        exact ⟨C, hM _ hKWA_M C hCK, hCK,
          (isKRelM_iff cH hAH (ultra_of_mem_KW hEkw) (hM _ hKWA_M C hCK) (hM _ hKWA_M E hEkw)).mpr hCE,
          app (kRank A A) C, hM _ hsρM _ ((mem_sep (by definable)).mp hC_mem).2,
          hgρ_fun.op_mem.mpr ⟨hC_mem, (app_graph (by definable) hC_mem).symm⟩, hαC⟩
      · rintro ⟨C, _, hCK, hCE, γ, _, hCγ, hαγ⟩
        have hC_mem := (hgρ_fun.op_mem.mp hCγ).1
        have hγ_eq : γ = app (kRank A A) C := ((hgρ_fun.op_mem.mp hCγ).2).trans (app_graph (by definable) hC_mem)
        exact ⟨C, hCK, (isKRelM_iff cH hAH (ultra_of_mem_KW hEkw) (hM _ hKWA_M C hCK) (hM _ hKWA_M E hEkw)).mp hCE, hγ_eq ▸ hαγ⟩
  have hcert_img : IsPartialKRankM (vRank H) A A (KW A A) (app r gρ) := by
    have h := (UP_emb4_174 (UP.isPartialKRankM UT.last.old.old.old UT.last.old.old UT.last.old .last)
      hMH hMH er.toElemEmb hAM hAM hKWA_M hgρM).mp hcert_src
    have hKW_fix : app r (KW A A) = KW A A := by
      have h1 := (UP.emb3 (UP.isKWM_v UT.last.old.old UT.last.old .last)
        hMH hMH er.toElemEmb hAM hAM hKWA_M).mp
        ((isKWM_v_iff hM hAM hAM (hcl.2.2.2.1 hAM) (hcl.2.2.2.1 (hcl.2.2.2.1 hAM))
          (vRank_limit_funcs oH cH.omega_mem cH.limit hAM hAM)
          (hcl.2.2.2.1 (vRank_limit_funcs oH cH.omega_mem cH.limit hAM hAM))
          (vRank_limit_funcs oH cH.omega_mem cH.limit (vRank_limit_funcs oH cH.omega_mem cH.limit hAM hAM) hAM)
          hKWA_M).mpr rfl)
      rw [hfixA] at h1
      exact (isKWM_v_iff hM hAM hAM (hcl.2.2.2.1 hAM) (hcl.2.2.2.1 (hcl.2.2.2.1 hAM))
        (vRank_limit_funcs oH cH.omega_mem cH.limit hAM hAM)
        (hcl.2.2.2.1 (vRank_limit_funcs oH cH.omega_mem cH.limit hAM hAM))
        (vRank_limit_funcs oH cH.omega_mem cH.limit (vRank_limit_funcs oH cH.omega_mem cH.limit hAM hAM) hAM)
        (er.1.app hKWA_M)).mp h1
    rwa [hfixA, hKW_fix] at h
  have huniq : ∀ E, E ∈ KW A A → ∀ β, op E β ∈ app r gρ → β = app (kRank A A) E :=
    hwf.induction (fun E => ∀ β, op E β ∈ app r gρ → β = app (kRank A A) E) (by definable) (by
      intro E hEK ih β hEβ
      have hg'M := er.1.app hgρM
      have hEM := hM _ hKWA_M E hEK
      have hβM : β ∈ vRank H := by
        obtain ⟨_, _, _, β', hβ'M, _, heq⟩ := hcert_img.1 _ (hM _ hg'M _ hEβ) hEβ
        exact (op_inj heq).2 ▸ hβ'M
      apply ext; intro α
      unfold kRank
      rw [hwf.rank_mem_iff (KRel_def A A) hEK]
      constructor
      · intro hα
        have hαM := hM _ hβM α hα
        obtain ⟨C, hCM, hCK, hCE, γ, _, hCγ, hαγ⟩ := (hcert_img.2.2.2 E hEM β hβM hEβ α hαM).mp hα
        have hCE' := (isKRelM_iff cH hAH (ultra_of_mem_KW hEK) hCM hEM).mp hCE
        have hγ_eq := ih C hCK hCE' γ hCγ
        exact ⟨C, hCK, hCE', hγ_eq ▸ hαγ⟩
      · rintro ⟨C, hCK, hCE, hαC⟩
        have hCM := hM _ hKWA_M C hCK
        have hCE' := (isKRelM_iff cH hAH (ultra_of_mem_KW hEK) hCM hEM).mpr hCE
        obtain ⟨γ, hγM, hCγ⟩ := hcert_img.2.2.1 E hEM β hβM hEβ C hCM hCK hCE'
        have hγ_eq := ih C hCK hCE γ hCγ
        have hαM : α ∈ vRank H := by
          rcases hαC with rfl | hα'
          · exact hγ_eq ▸ hγM
          · exact hM _ hγM α (hγ_eq.symm ▸ hα')
        exact (hcert_img.2.2.2 E hEM β hβM hEβ α hαM).mpr ⟨C, hCM, hCK, hCE', γ, hγM, hCγ, hγ_eq.symm ▸ hαC⟩)
  have hD_in_Kρ : D ∈ Kρ :=
    (mem_sep (by definable : D₁ (fun E => app (kRank A A) E ∈ succ ρ))).mpr ⟨hD, self_mem_succ ρ⟩
  have hop_src : op D ρ ∈ gρ :=
    hgρ_fun.op_mem.mpr ⟨hD_in_Kρ, (app_graph (f := fun E => app (kRank A A) E) (by definable) hD_in_Kρ).symm⟩
  have hop_img : op (app r D) (app r ρ) ∈ app r gρ :=
    (UP.emb3 (p := fun _ a b c => op a b ∈ c)
      (UP.opMem isVM_tr174 UT.last.old.old UT.last.old .last)
      hMH hMH er.toElemEmb hDM hρM hgρM).mp hop_src
  exact huniq _ hrD_kw _ hop_img

/-! ## Section 3: Definability & Absoluteness of `LeastMovedPassing` -/

/-- `PMovPass M a s x`: inside `M`, there is an internal elementary embedding
    `t : V_a ≺ V_a` passing every entry of the `ω`-list `s` and moving `x`. -/
def PMovPass (M a s x : V) : Prop :=
  ∃ Va, Va ∈ M ∧ IsVRankM M a Va ∧
  ∃ om, om ∈ M ∧ om = omega V ∧
  ∃ t, t ∈ M ∧ IsIntElemRelM M Va t ∧
  (∀ n, n ∈ M → n ∈ om →
    ∃ sn, sn ∈ M ∧ op n sn ∈ s ∧
    ∃ mv, mv ∈ M ∧ IsMovedSetM M t a mv ∧ mv ∉ sn) ∧
  ∃ y, y ∈ M ∧ op x y ∈ t ∧ y ≠ x

/-- `PLeastPass M a s x`: `x` is the least ordinal in `a` satisfying `PMovPass M a s x`. -/
def PLeastPass (M a s x : V) : Prop :=
  x ∈ a ∧ PMovPass M a s x ∧ ∀ y, y ∈ M → y ∈ x → ¬ PMovPass M a s y

theorem UP.pMovPass {Γ : Ctx V} {a s x : V → Γ.I → V}
    (da : UT IsVModel Γ a) (ds : UT IsVModel Γ s) (dx : UT IsVModel Γ x) :
    UP IsVModel Γ (fun M i => PMovPass M (a M i) (s M i) (x M i)) :=
  .ex (.and (UP.isVRankM da.old .last)
    (.ex (.and (UP.isOmega isVM_tr174 .last)
      (.ex (.and (UP.isIntElemRelM UT.last.old.old .last)
        (.and
          (UP.all (.imp (.mem .last UT.last.old.old)
            (.ex (.and (UP.opMem isVM_tr174 UT.last.old .last ds.old.old.old.old.old)
              (.ex (.and (UP.isMovedSetM UT.last.old.old.old da.old.old.old.old.old.old .last)
                (.neg (.mem .last UT.last.old))))))))
          (.ex (.and (UP.opMem isVM_tr174 dx.old.old.old.old .last UT.last.old)
            (.neg (.eq .last dx.old.old.old.old))))))))))

theorem UP.pLeastPass {Γ : Ctx V} {a s x : V → Γ.I → V}
    (da : UT IsVModel Γ a) (ds : UT IsVModel Γ s) (dx : UT IsVModel Γ x) :
    UP IsVModel Γ (fun M i => PLeastPass M (a M i) (s M i) (x M i)) :=
  .and (.mem dx da)
    (.and (UP.pMovPass da ds dx)
      (UP.all (.imp (.mem .last dx.old) (.neg (UP.pMovPass da.old ds.old .last)))))

/-- Absoluteness of `PMovPass` inside any closed `V_H` with `a ∈ H` and `s : ω → KW a a`. -/
theorem pMovPass_iff {H a s x : V}
    (ca : ClosedRank a) (cH : ClosedRank H) (haH : a ∈ H)
    (hs : IsFun s (omega V) (KW a a)) (hxa : x ∈ a) :
    PMovPass (vRank H) a s x ↔
      ∃ t, IsIntElem (vRank a) t ∧
        (∀ n, n ∈ omega V → movedSet t a ∉ app s n) ∧
        app t x ≠ x := by
  have oH : Ord H := cH.ord
  have oa : Ord a := ca.ord
  have hM : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have htr : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have haM : a ∈ vRank H := ord_mem_vRank oH haH
  have hVaM : vRank a ∈ vRank H := vRank_mem_vRank oH haH
  have hωM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hPaM : pow a ∈ vRank H := hcl.2.2.2.1 haM
  have hKWaM : KW a a ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 hPaM) (KW_sub a a)
  constructor
  · rintro ⟨Va, hVa_in, hVa_r, om, _, rfl, t, _, ht_r, hpass, y, _, hxy, hyne⟩
    have hVa_eq : Va = vRank a := (isVRankM_iff hM oa haM hVa_in).mp hVa_r
    subst hVa_eq
    have ht : IsIntElem (vRank a) t := (isIntElemRelM_iff ca cH haH).mp ht_r
    have hpass' : ∀ n, n ∈ omega V → movedSet t a ∉ app s n := by
      intro n hn
      have hnM : n ∈ vRank H := htr _ hωM n hn
      obtain ⟨sn, _, hnsn, mv, hmvM, hmv_r, hnot⟩ := hpass n hnM hn
      have hsn_eq : sn = app s n := (hs.op_mem.mp hnsn).2
      have hmv_eq : mv = movedSet t a :=
        (isMovedSetM_iff hM
          (vRank_mono_mem oH (cH.limit a haH) t ((mem_vRank_succ_iff oa).mpr fun z hz => by
            obtain ⟨u, hu, rfl⟩ := ht.1.mem.mp hz
            exact vRank_limit_op oa ca.omega_mem ca.limit hu (ht.1.app hu)))
          haM hmvM ht.1 (fun _ h => ord_mem_vRank oa h)).mp hmv_r
      rwa [hsn_eq, hmv_eq] at hnot
    have hy_eq : y = app t x := (ht.1.op_mem.mp hxy).2
    exact ⟨t, ht, hpass', hy_eq ▸ hyne⟩
  · rintro ⟨t, ht, hpass, hne⟩
    have htM : t ∈ vRank H :=
      vRank_mono_mem oH (cH.limit a haH) t ((mem_vRank_succ_iff oa).mpr fun z hz => by
        obtain ⟨u, hu, rfl⟩ := ht.1.mem.mp hz
        exact vRank_limit_op oa ca.omega_mem ca.limit hu (ht.1.app hu))
    have hmvM : movedSet t a ∈ vRank H := htr _ hPaM _ (mem_pow.mpr (movedSet_sub t a))
    have hxV : x ∈ vRank a := ord_mem_vRank oa hxa
    refine ⟨vRank a, hVaM, (isVRankM_iff hM oa haM hVaM).mpr rfl,
      omega V, hωM, rfl,
      t, htM, (isIntElemRelM_iff ca cH haH).mpr ht,
      fun n _ hn =>
        ⟨app s n, htr _ hKWaM _ (hs.app hn), hs.op_mem.mpr ⟨hn, rfl⟩,
         movedSet t a, hmvM,
         (isMovedSetM_iff hM htM haM hmvM ht.1 (fun _ h => ord_mem_vRank oa h)).mpr rfl,
         hpass n hn⟩,
      app t x, htr _ hVaM _ (ht.1.app hxV), ht.1.op_mem.mpr ⟨hxV, rfl⟩, hne⟩

/-- Absoluteness of `PLeastPass` inside any closed `V_H` with `a ∈ H` and `s : ω → KW a a`. -/
theorem pLeastPass_iff {H a s x : V}
    (ca : ClosedRank a) (cH : ClosedRank H) (haH : a ∈ H)
    (hs : IsFun s (omega V) (KW a a)) :
    PLeastPass (vRank H) a s x ↔
      x ∈ a ∧
      (∃ t, IsIntElem (vRank a) t ∧ (∀ n, n ∈ omega V → movedSet t a ∉ app s n) ∧ app t x ≠ x) ∧
      (∀ y, y ∈ x → ∀ t, IsIntElem (vRank a) t →
        (∀ n, n ∈ omega V → movedSet t a ∉ app s n) → app t y = y) := by
  have oa : Ord a := ca.ord
  have htr : TransSet (vRank H) := trans_vRank cH.ord
  constructor
  · rintro ⟨hxa, hpm, hmin⟩
    refine ⟨hxa, (pMovPass_iff ca cH haH hs hxa).mp hpm, fun y hyx t ht hpass => ?_⟩
    apply Classical.byContradiction; intro hne
    have hya : y ∈ a := oa.1 x hxa y hyx
    have hyM : y ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans haH hya)
    exact hmin y hyM hyx ((pMovPass_iff ca cH haH hs hya).mpr ⟨t, ht, hpass, hne⟩)
  · rintro ⟨hxa, hmv, hmin⟩
    refine ⟨hxa, (pMovPass_iff ca cH haH hs hxa).mpr hmv, fun y _ hyx hpy => ?_⟩
    have hya : y ∈ a := oa.1 x hxa y hyx
    obtain ⟨t, ht, hpass, hne⟩ := (pMovPass_iff ca cH haH hs hya).mp hpy
    exact hne (hmin y hyx t ht hpass)

/-! ## Section 4: Theorem 1 — `twoTargetExt_build_twinSeries` -/

/-- **Theorem 1 (`twoTargetExt_build_twinSeries`)**:
    Constructs the exact `TwinSeries`-style `ω`-sequences `(b, s)` from
    `TwoTargetExt` and `kRankBound`. -/
theorem twoTargetExt_build_twinSeries {κ H₁ H₂ θ₁ θ₂ d e : V}
    (ht : TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e) (hb : kRankBound H₁ H₂) :
    ∃ b s, TwoTargetTwinSeries κ H₁ H₂ d e b s := by
  obtain ⟨cκ, cH₁, cH₂, cθ₁, cθ₂, hκθ₁, hH₁θ₂, hH₁₂, ed, cd, hdκ, ee, ce⟩ := ht
  let F : V → V := fun y => app (kRank H₁ H₁) (app d (trace e κ y))
  have df : T₁ F := by unfold F; definable
  let b := omegaRec H₁ F
  have hstep_closed : ∀ y, y ∈ H₂ → F y ∈ H₂ := fun y hy =>
    hb _ (closedV_emb_mem_KW cθ₁ cθ₂ hκθ₁ hH₁θ₂ ed hdκ
      (oneExtendible_trace_mem_KW cκ.ord cH₂.ord ee ce hy))
  have bi : ∀ n, n ∈ omega V → app b n ∈ H₂ :=
    omegaRec_closed df hH₁₂ hstep_closed
  let T : V → V := fun n => trace e κ (app b n)
  have dt : T₁ T := by unfold T; definable
  let s := graph (omega V) T
  have se : ∀ n, n ∈ omega V → app s n = trace e κ (app b n) :=
    fun _ hn => app_graph dt hn
  refine ⟨b, s, omegaRec_zero df, bi, ?_, ?_, se⟩
  · intro n hn
    rw [se _ hn]
    exact omegaRec_succ df hn
  · exact isFun_graph dt fun n hn =>
      oneExtendible_trace_mem_KW cκ.ord cH₂.ord ee ce (bi n hn)

/-! ## Section 5: Theorem 2 — `no_twoTargetExt_listPassingIntI3` (`⊢ False`) -/

/-- **Theorem 2 (`no_twoTargetExt_listPassingIntI3`)**:
    Unconditional pure-`ZF` refutation (`⊢ False`):
    `TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e` + `kRankBound H₁ H₂` + `ListPassingIntI3 κ` → `False`. -/
theorem no_twoTargetExt_listPassingIntI3 {κ H₁ H₂ θ₁ θ₂ d e : V}
    (ht : TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e)
    (hb : kRankBound H₁ H₂)
    (hlp : ListPassingIntI3 κ) : False := by
  obtain ⟨cκ, cH₁, cH₂, cθ₁, cθ₂, hκθ₁, hH₁θ₂, hH₁₂, ed, cd, hdκ, ee, ce⟩ := ht
  have oκ : Ord κ := cκ.ord
  have oH₁ : Ord H₁ := cH₁.ord
  have oH₂ : Ord H₂ := cH₂.ord
  have hM₁ : IsVModel (vRank θ₁) := Or.inl ⟨θ₁, cθ₁, rfl⟩
  have hM₂ : IsVModel (vRank θ₂) := Or.inl ⟨θ₂, cθ₂, rfl⟩
  have hMH₂ : IsVModel (vRank H₂) := Or.inl ⟨H₂, cH₂, rfl⟩
  have htr₁ : TransSet (vRank θ₁) := trans_vRank cθ₁.ord
  have htr₂ : TransSet (vRank θ₂) := trans_vRank cθ₂.ord
  have htrH₂ : TransSet (vRank H₂) := trans_vRank oH₂
  -- Step 1: Build the TwinSeries (b, s)
  obtain ⟨b, s, w⟩ := twoTargetExt_build_twinSeries
    ⟨cκ, cH₁, cH₂, cθ₁, cθ₂, hκθ₁, hH₁θ₂, hH₁₂, ed, cd, hdκ, ee, ce⟩ hb
  -- Step 2: By ListPassingIntI3 κ, find the least ordinal x₀ ∈ κ moved by some
  --         internal elementary embedding passing s
  obtain ⟨t_wit, x_wit, ht_wit, hpass_wit, hx_wit, hne_wit⟩ := hlp s w.list
  let MovS : V → Prop := fun x =>
    ∃ t, IsIntElem (vRank κ) t ∧ (∀ n, n ∈ omega V → movedSet t κ ∉ app s n) ∧ app t x ≠ x
  have dMovS : D₁ MovS := by unfold MovS; definable
  let X := sep κ MovS
  have hx_X : x_wit ∈ X := (mem_sep dMovS).mpr ⟨hx_wit, t_wit, ht_wit, hpass_wit, hne_wit⟩
  obtain ⟨x₀, hx₀_X, hx₀_min⟩ := oκ.minimal (fun _ h => ((mem_sep dMovS).mp h).1) (neEmpty_of_mem hx_X)
  obtain ⟨hx₀κ, t₀, ht₀, hpass₀, hne₀⟩ := (mem_sep dMovS).mp hx₀_X
  have hx₀_least : ∀ y, y ∈ x₀ → ∀ t, IsIntElem (vRank κ) t →
      (∀ n, n ∈ omega V → movedSet t κ ∉ app s n) → app t y = y := by
    intro y hyx t ht hp
    apply Classical.byContradiction; intro hne
    have hy_X : y ∈ X := (mem_sep dMovS).mpr ⟨oκ.1 x₀ hx₀κ y hyx, t, ht, hp, hne⟩
    exact mem_not_self y (hx₀_min y hy_X y hyx)
  -- Step 3: Push t₀ across e to r := app e t₀ : Elementary (vRank H₂)
  have h0κ : (∅ : V) ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem empty_mem_omega)
  have et₀ : Elementary (vRank κ) t₀ := ht₀.toElementary h0κ
  let r := app e t₀
  have er : Elementary (vRank H₂) r := oneExtendible_push_elementary oκ oH₂ ee ce et₀
  have hprops_e := OneExtendible.props oκ oH₂ ee ce
  have heκ : app e κ = H₂ := hprops_e.1
  -- Step 4: r fixes every seed app b n ∈ H₂
  have hmv_eq : app e (movedSet t₀ κ) = movedSet r H₂ := by
    have hMκs : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
    have hMH₂s : IsVModel (vRank (succ H₂)) := Or.inr ⟨H₂, cH₂, rfl⟩
    have ht₀_Vsκ : t₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨u, hu, rfl⟩ := et₀.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (et₀.1.app hu)
    have hmv_Vsκ : movedSet t₀ κ ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (movedSet_sub t₀ κ z hz)
    have hκ_Vsκ : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
    have hH₂_VsH₂ : H₂ ∈ vRank (succ H₂) := ord_mem_vRank oH₂.succ (self_mem_succ H₂)
    have h1 := (UP.emb3 (UP.isMovedSetM UT.last.old.old UT.last.old .last)
      hMκs hMH₂s ee ht₀_Vsκ hκ_Vsκ hmv_Vsκ).mp
      ((isMovedSetM_iff hMκs ht₀_Vsκ hκ_Vsκ hmv_Vsκ et₀.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl)
    rw [heκ] at h1
    exact (isMovedSetM_iff hMH₂s (ee.1.app ht₀_Vsκ) hH₂_VsH₂ (ee.1.app hmv_Vsκ) er.1
      (fun _ h => ord_mem_vRank oH₂ h)).mp h1
  have hfixes_seeds : ∀ n, n ∈ omega V → app r (app b n) = app b n := by
    intro n hn
    have ibn : app b n ∈ H₂ := w.bounded n hn
    rcases ((er.vRank_props cH₂).1 (app b n) ibn).2 with hfix | hlt
    · exact hfix.symm
    · exfalso
      apply hpass₀ n hn
      rw [w.derived n hn, mem_trace]
      exact ⟨movedSet_sub t₀ κ, hmv_eq.symm ▸ mem_movedSet.mpr ⟨ibn, hlt⟩⟩
  have hfixH₁ : app r H₁ = H₁ := by
    have h := hfixes_seeds ∅ empty_mem_omega
    rwa [w.start] at h
  -- Step 5: Compute app d s ∈ vRank H₂ and prove IsFun (app d s) (omega V) (KW H₁ H₁)
  have hcl₁ := vRank_limit_closed cθ₁.ord cθ₁.omega_mem cθ₁.limit
  have hcl₂ := vRank_limit_closed cθ₂.ord cθ₂.omega_mem cθ₂.limit
  have hκM₁ : κ ∈ vRank θ₁ := ord_mem_vRank cθ₁.ord hκθ₁
  have hH₁M₂ : H₁ ∈ vRank θ₂ := ord_mem_vRank cθ₂.ord hH₁θ₂
  have hωM₁ : omega V ∈ vRank θ₁ := ord_mem_vRank cθ₁.ord cθ₁.omega_mem
  have hωM₂ : omega V ∈ vRank θ₂ := ord_mem_vRank cθ₂.ord cθ₂.omega_mem
  have hKWκM₁ : KW κ κ ∈ vRank θ₁ := hcl₁.2.2.2.2 (hcl₁.2.2.2.1 (hcl₁.2.2.2.1 hκM₁)) (KW_sub κ κ)
  have hKWH₁M₂ : KW H₁ H₁ ∈ vRank θ₂ := hcl₂.2.2.2.2 (hcl₂.2.2.2.1 (hcl₂.2.2.2.1 hH₁M₂)) (KW_sub H₁ H₁)
  have hsM₁ : s ∈ vRank θ₁ :=
    htr₁ _ (vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit hωM₁ hKWκM₁) s (mem_funcs.mpr w.list)
  have hd_ω : app d (omega V) = omega V :=
    (UP.emb1 (p := fun _ z => z = omega V) (UP.isOmega isVM_tr174 .last) hM₁ hM₂ ed hωM₁).mp rfl
  have hd_KW : app d (KW κ κ) = KW H₁ H₁ := by
    have h1 := (UP.emb3 (UP.isKWM_v UT.last.old.old UT.last.old .last)
      hM₁ hM₂ ed hκM₁ hκM₁ hKWκM₁).mp
      ((isKWM_v_iff htr₁ hκM₁ hκM₁ (hcl₁.2.2.2.1 hκM₁) (hcl₁.2.2.2.1 (hcl₁.2.2.2.1 hκM₁))
        (vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit hκM₁ hκM₁)
        (hcl₁.2.2.2.1 (vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit hκM₁ hκM₁))
        (vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit
          (vRank_limit_funcs cθ₁.ord cθ₁.omega_mem cθ₁.limit hκM₁ hκM₁) hκM₁)
        hKWκM₁).mpr rfl)
    rw [hdκ] at h1
    exact (isKWM_v_iff htr₂ hH₁M₂ hH₁M₂ (hcl₂.2.2.2.1 hH₁M₂) (hcl₂.2.2.2.1 (hcl₂.2.2.2.1 hH₁M₂))
      (vRank_limit_funcs cθ₂.ord cθ₂.omega_mem cθ₂.limit hH₁M₂ hH₁M₂)
      (hcl₂.2.2.2.1 (vRank_limit_funcs cθ₂.ord cθ₂.omega_mem cθ₂.limit hH₁M₂ hH₁M₂))
      (vRank_limit_funcs cθ₂.ord cθ₂.omega_mem cθ₂.limit
        (vRank_limit_funcs cθ₂.ord cθ₂.omega_mem cθ₂.limit hH₁M₂ hH₁M₂) hH₁M₂)
      (ed.1.app hKWκM₁)).mp h1
  have hds_fun : IsFun (app d s) (omega V) (KW H₁ H₁) := by
    have h := (UP.emb3 (UP.isFunM UT.last.old.old UT.last.old .last)
      hM₁ hM₂ ed hsM₁ hωM₁ hKWκM₁).mp (isFunM_iff_isFun.mpr w.list)
    rw [hd_ω, hd_KW] at h
    exact isFunM_iff_isFun.mp h
  have hds_val : ∀ n, n ∈ omega V → app (app d s) n = app d (app s n) := by
    intro n hn
    have hnκ : n ∈ κ := oκ.mem_trans cκ.omega_mem hn
    have hnM₁ : n ∈ vRank θ₁ := htr₁ _ hωM₁ n hn
    have hsnM₁ : app s n ∈ vRank θ₁ := htr₁ _ hKWκM₁ _ (w.list.app hn)
    have hop := (UP.emb3 (p := fun _ a b c => op a b ∈ c)
      (UP.opMem isVM_tr174 UT.last.old.old UT.last.old .last)
      hM₁ hM₂ ed hnM₁ hsnM₁ hsM₁).mp (w.list.op_mem.mpr ⟨hn, rfl⟩)
    rw [cd.2.2 n hnκ] at hop
    exact (hds_fun.op_mem.mp hop).2.symm
  -- Step 6: r fixes app d (app s n) for every n ∈ ω (via elementary_kRank_comm_of_fix + fixed_of_rank_eq)
  have hfix_ds_val : ∀ n, n ∈ omega V → app r (app d (app s n)) = app d (app s n) := by
    intro n hn
    have hsn_kw : app s n ∈ KW κ κ := w.list.app hn
    have hdsn_kw : app d (app s n) ∈ KW H₁ H₁ :=
      closedV_emb_mem_KW cθ₁ cθ₂ hκθ₁ hH₁θ₂ ed hdκ hsn_kw
    have hρH₂ : app (kRank H₁ H₁) (app d (app s n)) ∈ H₂ := hb _ hdsn_kw
    have hcomm := elementary_kRank_comm_of_fix cH₁ cH₂ hH₁₂ er hfixH₁ hdsn_kw hρH₂
    have hr_fix_b : app r (app (kRank H₁ H₁) (app d (app s n))) =
        app (kRank H₁ H₁) (app d (app s n)) := by
      rw [← w.step n hn]
      exact hfixes_seeds (succ n) (succ_mem_omega hn)
    have heq_rk : app (kRank H₁ H₁) (app r (app d (app s n))) =
        app (kRank H₁ H₁) (app d (app s n)) := hcomm.symm.trans hr_fix_b
    obtain ⟨hlaws, hrdsn_kw⟩ := elementary_moveLaws_of_fix_kappa cH₁ cH₂ hH₁₂ er hfixH₁ hdsn_kw
    exact fixed_of_rank_eq oH₁ (cH₁.thin.kwf oH₁) hlaws hdsn_kw hrdsn_kw heq_rk
  -- Step 7: Therefore r fixes app d s
  have hclH₂ := vRank_limit_closed oH₂ cH₂.omega_mem cH₂.limit
  have hH₁M : H₁ ∈ vRank H₂ := ord_mem_vRank oH₂ hH₁₂
  have hωMH₂ : omega V ∈ vRank H₂ := ord_mem_vRank oH₂ cH₂.omega_mem
  have hKWH₁MH₂ : KW H₁ H₁ ∈ vRank H₂ := hclH₂.2.2.2.2 (hclH₂.2.2.2.1 (hclH₂.2.2.2.1 hH₁M)) (KW_sub H₁ H₁)
  have hds_MH₂ : app d s ∈ vRank H₂ :=
    htrH₂ _ (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hωMH₂ hKWH₁MH₂) _ (mem_funcs.mpr hds_fun)
  have hr_ω : app r (omega V) = omega V :=
    (UP.emb1 (p := fun _ z => z = omega V) (UP.isOmega isVM_tr174 .last) hMH₂ hMH₂ er.toElemEmb hωMH₂).mp rfl
  have hr_KW : app r (KW H₁ H₁) = KW H₁ H₁ := by
    have h1 := (UP.emb3 (UP.isKWM_v UT.last.old.old UT.last.old .last)
      hMH₂ hMH₂ er.toElemEmb hH₁M hH₁M hKWH₁MH₂).mp
      ((isKWM_v_iff htrH₂ hH₁M hH₁M (hclH₂.2.2.2.1 hH₁M) (hclH₂.2.2.2.1 (hclH₂.2.2.2.1 hH₁M))
        (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M)
        (hclH₂.2.2.2.1 (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M))
        (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit
          (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M) hH₁M)
        hKWH₁MH₂).mpr rfl)
    rw [hfixH₁] at h1
    exact (isKWM_v_iff htrH₂ hH₁M hH₁M (hclH₂.2.2.2.1 hH₁M) (hclH₂.2.2.2.1 (hclH₂.2.2.2.1 hH₁M))
      (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M)
      (hclH₂.2.2.2.1 (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M))
      (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit
        (vRank_limit_funcs oH₂ cH₂.omega_mem cH₂.limit hH₁M hH₁M) hH₁M)
      (er.1.app hKWH₁MH₂)).mp h1
  have hrds_fun : IsFun (app r (app d s)) (omega V) (KW H₁ H₁) := by
    have h := (UP.emb3 (UP.isFunM UT.last.old.old UT.last.old .last)
      hMH₂ hMH₂ er.toElemEmb hds_MH₂ hωMH₂ hKWH₁MH₂).mp (isFunM_iff_isFun.mpr hds_fun)
    rw [hr_ω, hr_KW] at h
    exact isFunM_iff_isFun.mp h
  have hfix_ds : app r (app d s) = app d s := by
    have hval_eq : ∀ n, n ∈ omega V → app (app r (app d s)) n = app (app d s) n := by
      intro n hn
      have hnM : n ∈ vRank H₂ := htrH₂ _ hωMH₂ n hn
      have hvalM : app (app d s) n ∈ vRank H₂ := htrH₂ _ hKWH₁MH₂ _ (hds_fun.app hn)
      have hop := (UP.emb3 (p := fun _ a b c => op a b ∈ c)
        (UP.opMem isVM_tr174 UT.last.old.old UT.last.old .last)
        hMH₂ hMH₂ er.toElemEmb hnM hvalM hds_MH₂).mp (hds_fun.op_mem.mpr ⟨hn, rfl⟩)
      have hfix_n : app r n = n := by
        have h0M : (∅ : V) ∈ vRank H₂ := htrH₂ _ hωMH₂ ∅ empty_mem_omega
        have hr0 : app r ∅ = ∅ :=
          (UP.emb1 (p := fun _ z => z = ∅) (UP.isEmpty isVM_tr174 .last) hMH₂ hMH₂ er.toElemEmb h0M).mp rfl
        have hr_succ : ∀ k, k ∈ omega V → app r (succ k) = succ (app r k) := fun k hk => by
          have hkM : k ∈ vRank H₂ := htrH₂ _ hωMH₂ k hk
          have hskM : succ k ∈ vRank H₂ := htrH₂ _ hωMH₂ _ (succ_mem_omega hk)
          exact (UP_emb2_174 (p := fun _ a b => b = succ a)
            (UP.isSucc isVM_tr174 UT.last.old .last) hMH₂ hMH₂ er.toElemEmb hkM hskM).mp rfl
        exact omega_fixed (p := app r) (by definable) hr0 hr_succ n hn
      rw [hfix_n, hds_val n hn, hfix_ds_val n hn, ← hds_val n hn] at hop
      exact (hrds_fun.op_mem.mp hop).2.symm
    apply ext; intro z
    rw [hrds_fun.1, hds_fun.1, mem_graph (by definable), mem_graph (by definable), ← hds_fun.1]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, by rw [hval_eq n hn]⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, by rw [hval_eq n hn]⟩
  -- Step 8: Transport PLeastPass from (κ, s, x₀) via d to (H₁, app d s, x₀) in V_{θ₂},
  --         move into V_{H₂}, and apply r : Elementary (vRank H₂) to deduce app r x₀ = x₀!
  have hsrc_θ₁ : PLeastPass (vRank θ₁) κ s x₀ :=
    (pLeastPass_iff cκ cθ₁ hκθ₁ w.list).mpr ⟨hx₀κ, ⟨t₀, ht₀, hpass₀, hne₀⟩, hx₀_least⟩
  have hx₀M₁ : x₀ ∈ vRank θ₁ := ord_mem_vRank cθ₁.ord (cθ₁.ord.mem_trans hκθ₁ hx₀κ)
  have himg_θ₂ : PLeastPass (vRank θ₂) H₁ (app d s) x₀ := by
    have h := (UP.emb3 (UP.pLeastPass UT.last.old.old UT.last.old .last)
      hM₁ hM₂ ed hκM₁ hsM₁ hx₀M₁).mp hsrc_θ₁
    rwa [hdκ, cd.2.2 x₀ hx₀κ] at h
  have houter_H₁ := (pLeastPass_iff cH₁ cθ₂ hH₁θ₂ hds_fun).mp himg_θ₂
  have hsrc_H₂ : PLeastPass (vRank H₂) H₁ (app d s) x₀ :=
    (pLeastPass_iff cH₁ cH₂ hH₁₂ hds_fun).mpr houter_H₁
  have hx₀M₂ : x₀ ∈ vRank H₂ := ord_mem_vRank oH₂ (oH₂.mem_trans hH₁₂ houter_H₁.1)
  have himg_H₂ : PLeastPass (vRank H₂) H₁ (app d s) (app r x₀) := by
    have h := (UP.emb3 (UP.pLeastPass UT.last.old.old UT.last.old .last)
      hMH₂ hMH₂ er.toElemEmb hH₁M hds_MH₂ hx₀M₂).mp hsrc_H₂
    rwa [hfixH₁, hfix_ds] at h
  have hrx₀_outer := (pLeastPass_iff cH₁ cH₂ hH₁₂ hds_fun).mp himg_H₂
  have hrx₀_eq : app r x₀ = x₀ := by
    rcases (oH₁.mem houter_H₁.1).trichotomy (oH₁.mem hrx₀_outer.1) with hlt | heq | hgt
    · obtain ⟨t, ht, hp, hne⟩ := houter_H₁.2.1
      exact (hne (hrx₀_outer.2.2 x₀ hlt t ht hp)).elim
    · exact heq.symm
    · obtain ⟨t, ht, hp, hne⟩ := hrx₀_outer.2.1
      exact (hne (houter_H₁.2.2 (app r x₀) hgt t ht hp)).elim
  -- Step 9: Contradict app t₀ x₀ ≠ x₀ via agreement of r = app e t₀ with t₀ on V_κ!
  have hagree : app r x₀ = app t₀ x₀ := by
    have hMκs : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
    have hMH₂s : IsVModel (vRank (succ H₂)) := Or.inr ⟨H₂, cH₂, rfl⟩
    have ht₀_Vsκ : t₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨u, hu, rfl⟩ := et₀.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (et₀.1.app hu)
    have hx₀_Vκ : x₀ ∈ vRank κ := ord_mem_vRank oκ hx₀κ
    have hx₀_Vsκ : x₀ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (mem_succ.mpr (.inl hx₀κ))
    have htx₀_Vκ : app t₀ x₀ ∈ vRank κ := et₀.1.app hx₀_Vκ
    have htx₀_Vsκ : app t₀ x₀ ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) _ htx₀_Vκ
    have hop := (UP.emb3 (p := fun _ a b c => op a b ∈ c)
      (UP.opMem isVM_tr174 UT.last.old.old UT.last.old .last)
      hMκs hMH₂s ee hx₀_Vsκ htx₀_Vsκ ht₀_Vsκ).mp (et₀.1.op_mem.mpr ⟨hx₀_Vκ, rfl⟩)
    rw [hprops_e.2.2.1 x₀ hx₀_Vκ, hprops_e.2.2.1 (app t₀ x₀) htx₀_Vκ] at hop
    exact (er.1.op_mem.mp hop).2.symm
  exact hne₀ (hagree.symm.trans hrx₀_eq)

/-- **Corollary (`no_twoTargetExt_listPassingIntI3_auto`)**:
    `kRankBound H₁ H₂` is redundant under `TwoTargetExt` (derived via `Thin.bound`). -/
theorem no_twoTargetExt_listPassingIntI3_auto {κ H₁ H₂ θ₁ θ₂ d e : V}
    (ht : TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e)
    (hlp : ListPassingIntI3 κ) : False :=
  no_twoTargetExt_listPassingIntI3 ht ht.kRankBound hlp

/-- **Corollary (`no_extendible_listPassingIntI3`)**:
    If `κ` admits one extendible embedding `d : V_{θ₁} ≺ V_{θ₂}` (`crit(d) = κ`, `app d κ = H₁`,
    `ClosedRank θ₁`, `ClosedRank θ₂`, `κ ∈ θ₁`, `H₁ ∈ θ₂`) and unbounded 1-extendible targets,
    then `ListPassingIntI3 κ` is false in pure `ZF` (`⊢ False`). -/
theorem no_extendible_listPassingIntI3 {κ H₁ θ₁ θ₂ d : V}
    (cκ : ClosedRank κ) (cH₁ : ClosedRank H₁)
    (cθ₁ : ClosedRank θ₁) (cθ₂ : ClosedRank θ₂)
    (hκθ₁ : κ ∈ θ₁) (hH₁θ₂ : H₁ ∈ θ₂)
    (ed : ElemEmb (vRank θ₁) (vRank θ₂) d) (cd : CriticalAt d κ) (hdκ : app d κ = H₁)
    (hunb : ∀ α, Ord α → ∃ H e, Ord H ∧ α ∈ H ∧
      ElemEmb (vRank (succ κ)) (vRank (succ H)) e ∧ CriticalAt e κ)
    (hlp : ListPassingIntI3 κ) : False := by
  obtain ⟨H₂, e, oH₂, hH₁₂, ee, ce⟩ := hunb H₁ cH₁.ord
  have cH₂ : ClosedRank H₂ := (OneExtendible.props cκ.ord oH₂ ee ce).2.2.2.2
  exact no_twoTargetExt_listPassingIntI3_auto
    ⟨cκ, cH₁, cH₂, cθ₁, cθ₂, hκθ₁, hH₁θ₂, hH₁₂, ed, cd, hdκ, ee, ce⟩ hlp

/-! ## Section 6: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.twoTargetExt_build_twinSeries
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ H₂ θ₁ θ₂ d e : V,
      TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e → kRankBound H₁ H₂ →
      ∃ b s, TwoTargetTwinSeries κ H₁ H₂ d e b s :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ ht hb => Bk.twoTargetExt_build_twinSeries ht hb

theorem ModelsZFAxioms.no_twoTargetExt_listPassingIntI3
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ H₂ θ₁ θ₂ d e : V,
      TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e → kRankBound H₁ H₂ → ListPassingIntI3 κ → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ ht hb hlp => Bk.no_twoTargetExt_listPassingIntI3 ht hb hlp

theorem ModelsZFAxioms.no_twoTargetExt_listPassingIntI3_auto
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ H₂ θ₁ θ₂ d e : V,
      TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e → ListPassingIntI3 κ → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ ht hlp => Bk.no_twoTargetExt_listPassingIntI3_auto ht hlp

theorem ModelsZFAxioms.no_extendible_listPassingIntI3
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ θ₁ θ₂ d : V,
      ClosedRank κ → ClosedRank H₁ → ClosedRank θ₁ → ClosedRank θ₂ →
      κ ∈ θ₁ → H₁ ∈ θ₂ →
      ElemEmb (vRank θ₁) (vRank θ₂) d → CriticalAt d κ → app d κ = H₁ →
      (∀ α, Ord α → ∃ H e, Ord H ∧ α ∈ H ∧
        ElemEmb (vRank (succ κ)) (vRank (succ H)) e ∧ CriticalAt e κ) →
      ListPassingIntI3 κ → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ cκ cH₁ cθ₁ cθ₂ hκθ₁ hH₁θ₂ ed cd hdκ hunb hlp =>
    Bk.no_extendible_listPassingIntI3 cκ cH₁ cθ₁ cθ₂ hκθ₁ hH₁θ₂ ed cd hdκ hunb hlp

end TwoTargetExtendibleListPassingCliff
end
end Bk
