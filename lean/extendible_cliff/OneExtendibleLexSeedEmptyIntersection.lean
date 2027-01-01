import OneExtendibleZFCFirstStepAndReflectionCalibration

/-!
# Multi-Target 1-Extendible Lexicographic Seed Tree, Uniform Single-Map `I_3` Stabilization, Unconditional Empty-Intersection Branch Theorem (`⋂_n W_n = ∅`), & `ZF + DC_ω` Cross-Witness `s`-Fixed `KW`-Splicing (`Wave 53 Gen-163`, `v2.58.0-gen163`, `LW-497`..`LW-499`, 96th Structural Audit)

**21st `extendible_cliff/` End-to-End First-Order `ZF` Module (`256th` Total Lean 4 Module — Campaign 2 Phase 4 Unsealed Frontier).**

Investigates a brand-new choiceless large-cardinal mechanism above `1-ext(κ)`:
eliminating non-`OD` parameter escape by canonicalizing 1-extendible seeds via a
**parameter-free lexicographic-minimum witness tree** inside `V_{H₀+5} ∈ V_{H₁}` when `κ`
admits two 1-extendible targets `H₀ < H₁` (`TwoTargetOneExtendible κ`, a fortiori
`ArbHighOneExtendible κ`):

1. **`InternalOneExtWitness` & `internalOneExtPool` (Single-Formula First-Order `ZF` Witness Pool — Zero Metatheoretic `Formula` Quantification!):**
   - Naive `{p : ElemEmb V_{κ+1} V_{H₀+1} p}` is not a single first-order `ZF` separation term
     (96th Audit `LW-498`). We isolate the finite first-order `DP`-definable bundle
     `InternalOneExtWitness κ H₀ p`, prove every genuine `ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p`
     with `CriticalAt p κ` lies in `internalOneExtPool κ H₀ ∈ vRank H₁`
     (`elemEmb_imp_internalOneExtWitness`, `internalOneExtPool_mem_vRank_of_in`), and prove
     `InternalOneExtWitness κ H₀ p` **already suffices** to force
     `smallRowMoves κ (smallRecord κ) (oneExtSeries κ p) = ∅`
     (`internalOneExtWitness_smallRowMoves_empty`)!
2. **Lexicographic-Minimum Seed Tree `(lexWitnessPool κ H₀ n, lexSeed κ H₀ n)` & Unconditional Single-Map `I_3` Stabilization (`twoTargetOneExtendible_i3_uniform_lexTree_stabilizer`):**
   - Defined by `omegaRec` from `(κ, H₀)` alone in pure `ZF` (zero Choice):
     `W_0 := internalOneExtPool κ H₀ ≠ ∅`, `β^*_0 := κ`,
     `β^*_{n+1} := min {b_{n+1}(p) | p ∈ W_n} ∈ H₀`, and
     `W_{n+1} := {p ∈ W_n | b_{n+1}(p) = β^*_{n+1}} ≠ ∅`.
   - Using `IsVModel`-relativized homomorphisms `InternalPoolMapM` and `LexPairStepMapM` pushed
     along `qFixedCuts κ q` (`up3_step_iter_holds`) and `p₁ : V_{κ+1} ≺ V_{H₁+1}`, **one single**
     elementary embedding `q : V_κ ≺ V_κ` with `crit(q) < κ` (**zero** `TR(κ)` subset parameter
     `A ⊆ V_κ`, **zero** Choice!) yields **one single finite `N ∈ ω^V`** such that
     `q_N := selfLiftFixed κ q N` and `s := app p₁ q_N` fix `lexWitnessPool κ H₀ n` and
     `lexSeed κ H₀ n` for **all `n ∈ ω^V` simultaneously**, and fix **every** ultrafilter
     `D_i(p) = app (oneExtSeries κ p) i` (`i ≤ n`, `p ∈ W_{n+1}`) pointwise while forcing
     `movedSet q_N κ ∉ D_i(p)`!
3. **Unconditional Empty-Intersection Branch Theorem (`twoTargetOneExtendible_i3_lexWitnessPool_inter_empty` — Pure `ZF`, Zero Choice!):**
   - Under `TwoTargetOneExtendible κ` and `∃ q c, Elementary (vRank κ) q ∧ c ∈ κ ∧ CriticalAt q c`,
     **`⋂_{n ∈ ω^V} W_n = ∅` unconditionally**: NO witness `p` (neither `InternalOneExtWitness`
     nor metatheoretic `ElemEmb`) can attain `lexSeed κ H₀`, and the nested nonempty pools `W_n`
     never stabilize at any finite depth `n ∈ ω^V`!
4. **`ZF + DC_ω` Spliced `s`-Fixed Passing `KW`-Sequence (`twoTargetOneExtendible_i3_dcOmega_exists_sFixed_passing_kw_list`) & 96th Audit 4th Wall:**
   - Under `DependentChoiceOmega V`, diagonal selection `u_n := D_n(p^{(n)})` (`p^{(n)} ∈ W_{n+1}`)
     constructs a genuine `ListAt κ u` satisfying **`app s u = u`**, **`Pass κ u q_N`**,
     `smallRowMoves κ (smallRecord κ) u ≠ ∅`, and
     **`app q_N (first (smallRowMoves κ (smallRecord κ) u)) = first (smallRowMoves κ (smallRecord κ) u)`**
     (while 96th Audit `LW-498` proves the **4th Wall**: cross-witness trace divergence at
     `n_0(p^{(k)}) > k + 1` and `selfLiftFixed` critical-point overshoot `t^{N'}(x(u)) ≥ crit(q_N)`
     block iterating `x(u) < crit(q_N)` into an infinite ordinal descent).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleLexSeedEmptyIntersection
variable {V : Type} [ZF V]

/-! ## Section 0: Helpers, `UP.emb4_vm`, & Ordered-Pair Projections (`pFst`, `pSnd`) -/

private theorem isVM_tr163 (M : V) (h : IsVModel M) : TransSet M := h.trans

private theorem UP.emb4_vm {p : V → V → V → V → V → Prop}
    (hp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {M N e x₁ x₂ x₃ x₄ : V}
    (hM : IsVModel M) (hN : IsVModel N) (ee : ElemEmb M N e)
    (h1 : x₁ ∈ M) (h2 : x₂ ∈ M) (h3 : x₃ ∈ M) (h4 : x₄ ∈ M) :
    p M x₁ x₂ x₃ x₄ ↔
      p N (app e x₁) (app e x₂) (app e x₃) (app e x₄) := by
  let v4 : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
    match k with
    | ⟨0, _⟩ => i.1.1.1.2
    | ⟨1, _⟩ => i.1.1.2
    | ⟨2, _⟩ => i.1.2
    | ⟨3, _⟩ => i.2
  have hn4 : NamesU (Γ := (Ctx.nil V).more.more.more.more) v4 := by
    constructor
    rintro _ (rfl | ⟨_, a1, rfl⟩)
    · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
    · rcases a1 with rfl | ⟨_, a2, rfl⟩
      · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
      · rcases a2 with rfl | ⟨_, a3, rfl⟩
        · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
        · rcases a3 with rfl | ⟨_, a4, _⟩
          · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
          · exact a4.elim
  obtain ⟨φ, hφ⟩ := hp.compile hn4
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more.more) (((((), x₁), x₂), x₃), x₄) :=
    ((((InM.nil M ()).more h1).more h2).more h3).more h4
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more.more)
      (((((), app e x₁), app e x₂), app e x₃), app e x₄) :=
    ((((InM.nil N ()).more (ee.1.app h1)).more (ee.1.app h2)).more
      (ee.1.app h3)).more (ee.1.app h4)
  have hvM : ∀ k, v4 (((((), x₁), x₂), x₃), x₄) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => h1 | ⟨1, _⟩ => h2 | ⟨2, _⟩ => h3 | ⟨3, _⟩ => h4
  have hs := ee.2 φ _ hvM
  have hf : (fun k => app e (v4 (((((), x₁), x₂), x₃), x₄) k)) =
      v4 (((((), app e x₁), app e x₂), app e x₃), app e x₄) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hf] at hs
  exact (hφ M hM _ hiM).symm.trans (hs.trans (hφ N hN _ hiN))

private theorem v_opMem_local {M N e f x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    op x y ∈ f ↔ op (app e x) (app e y) ∈ app e f :=
  UP.emb3 (p := fun _ a b g => op a b ∈ g)
    (UP.opMem isVM_tr163 UT.last.old.old UT.last.old .last) hM hN ee hx hy hf

private theorem ex_mem_of_ne_empty {a : V} (h : a ≠ ∅) : ∃ x, x ∈ a := by
  apply Classical.byContradiction
  intro hno
  apply h
  exact ext fun x =>
    ⟨fun hx => (hno ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩

private theorem first_le_local {h a : V} (oh : Ord h) (sub : a ⊆ h) (hn : a ≠ ∅) :
    ∀ y, y ∈ a → first a ⊆ y := by
  obtain ⟨z, hz, hmin⟩ := oh.minimal sub hn
  have heq : first a = z := by
    apply desc_eq (p := fun x => x ∈ a ∧ ∀ y, y ∈ a → x ⊆ y) ⟨hz, hmin⟩
    intro w hw
    exact ext fun u => ⟨hw.2 z hz u, hmin w hw.1 u⟩
  rw [heq]; exact hmin

private theorem trace_mem_vRank_succ2_of_lt {p k h y : V}
    (ok : Ord k) (oh : Ord h) (hkh : k ∈ h) :
    trace p k y ∈ vRank (succ (succ h)) := by
  have hD_k2 : trace p k y ∈ vRank (succ (succ k)) :=
    (mem_vRank_succ_iff ok.succ).mpr fun U hU =>
      (mem_vRank_succ_iff ok).mpr fun u hu => ord_mem_vRank ok ((mem_trace.mp hU).1 u hu)
  have hsk_le : succ k ⊆ h := fun z hz => by
    rcases mem_succ.mp hz with hlt | rfl
    · exact oh.mem_trans hkh hlt
    · exact hkh
  have hssk_le : succ (succ k) ⊆ succ h := fun z hz => by
    rcases mem_succ.mp hz with hlt | rfl
    · exact mem_succ.mpr (.inl (hsk_le z hlt))
    · rcases (ok.succ.subset_iff oh).mp hsk_le with hlt' | rfl
      · exact mem_succ.mpr (.inl hlt')
      · exact self_mem_succ _
  have hssk_s2h : succ (succ k) ∈ succ (succ h) :=
    mem_succ.mpr ((ok.succ.succ.subset_iff oh.succ).mp hssk_le)
  exact vRank_mono_mem oh.succ.succ hssk_s2h _ hD_k2

/-- First projection of a Kuratowski ordered pair `op a b = {{a}, {a, b}}`. -/
def pFst (z : V) : V :=
  un (sep (un z) (fun a => ∀ u, u ∈ z → a ∈ u))

/-- Second projection of a Kuratowski ordered pair `op a b = {{a}, {a, b}}`. -/
def pSnd (z : V) : V :=
  un (sep (un z) (fun b => ∀ u, u ∈ z → u = up (pFst z) b ∨ u = up (pFst z) (pFst z)))

theorem pFst_df {Γ : Ctx V} {z : Γ.I → V} (dz : DT Γ z) : DT Γ (fun i => pFst (z i)) := by
  unfold pFst; definable

theorem pSnd_df {Γ : Ctx V} {z : Γ.I → V} (dz : DT Γ z) : DT Γ (fun i => pSnd (z i)) := by
  unfold pSnd
  have dP : DP Γ.more (fun i =>
      ∀ u, u ∈ z i.1 → u = up (pFst (z i.1)) i.2 ∨ u = up (pFst (z i.1)) (pFst (z i.1))) := by
    have df : DT Γ.more (fun i => pFst (z i.1)) := (pFst_df dz).old
    exact DP.all (DP.imp (DP.mem .last dz.old.old)
      (DP.or (DP.eq .last (up_df df.old DT.last.old))
             (DP.eq .last (up_df df.old df.old))))
  exact un_df (sep_df (un_df dz) dP)

theorem pFst_op (a b : V) : pFst (op a b) = a := by
  have hd : D₁ (fun x => ∀ u, u ∈ op a b → x ∈ u) := by definable
  refine ext fun x => ?_
  unfold pFst; rw [mem_un]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨_, hall⟩ := (mem_sep hd).mp hy
    have h1 : y ∈ up a a := hall (up a a) (mem_up.mpr (.inl rfl))
    have hya : y = a := by rcases mem_up.mp h1 with rfl | rfl <;> rfl
    rwa [hya] at hxy
  · intro hxa
    refine ⟨a, (mem_sep hd).mpr ⟨mem_un.mpr ⟨up a a, mem_up.mpr (.inl rfl), mem_up.mpr (.inl rfl)⟩, ?_⟩, hxa⟩
    intro u hu
    rcases mem_up.mp hu with rfl | rfl
    · exact mem_up.mpr (.inl rfl)
    · exact mem_up.mpr (.inl rfl)

theorem pSnd_op (a b : V) : pSnd (op a b) = b := by
  let c := pFst (op a b)
  have hd : D₁ (fun x => ∀ u, u ∈ op a b → u = up c x ∨ u = up c c) := by definable
  refine ext fun x => ?_
  unfold pSnd; rw [mem_un]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨hy_un, hall⟩ := (mem_sep hd).mp hy
    rw [pFst_op] at hall
    rcases hall (up a b) (mem_up.mpr (.inr rfl)) with h1 | h1
    · have hb : b ∈ up a y := h1 ▸ mem_up.mpr (.inr rfl)
      rcases mem_up.mp hb with hba | hby
      · have h1' : up a a = up a y := hba ▸ h1
        have hy_in : y ∈ up a a := h1'.symm ▸ mem_up.mpr (.inr rfl)
        have hya : y = a := by rcases mem_up.mp hy_in with rfl | rfl <;> rfl
        rw [hya, ← hba] at hxy; exact hxy
      · rwa [← hby] at hxy
    · have hb : b ∈ up a a := h1 ▸ mem_up.mpr (.inr rfl)
      have hba : b = a := by rcases mem_up.mp hb with rfl | rfl <;> rfl
      rw [hba] at hy_un ⊢
      obtain ⟨u, hu, hyu⟩ := mem_un.mp hy_un
      have hu' : u = up a a := by rcases mem_up.mp hu with rfl | rfl <;> rfl
      rw [hu'] at hyu
      have hya : y = a := by rcases mem_up.mp hyu with rfl | rfl <;> rfl
      rwa [hya] at hxy
  · intro hxb
    refine ⟨b, (mem_sep hd).mpr ⟨mem_un.mpr ⟨up a b, mem_up.mpr (.inr rfl), mem_up.mpr (.inr rfl)⟩, ?_⟩, hxb⟩
    intro u hu
    rw [pFst_op]
    rcases mem_up.mp hu with rfl | rfl
    · exact .inr rfl
    · exact .inl rfl

/-! ## Section 1: `TwoTargetOneExtendible`, `InternalOneExtWitness`, & `internalOneExtPool` -/

/-- Two-target 1-extendibility of `κ`: there exist `κ < H₀ < H₁` and elementary embeddings
    `p₀ : V_{κ+1} ≺ V_{H₀+1}` and `p₁ : V_{κ+1} ≺ V_{H₁+1}` both with critical point `κ`. -/
def TwoTargetOneExtendible (κ : V) : Prop :=
  ∃ H₀ p₀ H₁ p₁, Ord κ ∧ Ord H₀ ∧ Ord H₁ ∧ H₀ ∈ H₁ ∧
    ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀ ∧ CriticalAt p₀ κ ∧
    ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁ ∧ CriticalAt p₁ κ

/-- `ArbHighOneExtendible κ → TwoTargetOneExtendible κ`. -/
theorem arbHighOneExtendible_imp_twoTargetOneExtendible {κ : V}
    (h : ArbHighOneExtendible κ) : TwoTargetOneExtendible κ := by
  obtain ⟨H₀, p₀, oH₀, _, ep₀, cp₀⟩ := h.2 ∅ ord_empty
  obtain ⟨H₁, p₁, oH₁, hH₀H₁, ep₁, cp₁⟩ := h.2 H₀ oH₀
  exact ⟨H₀, p₀, H₁, p₁, h.1, oH₀, oH₁, hH₀H₁, ep₀, cp₀, ep₁, cp₁⟩

/-- First-order `DP`-definable local 1-extendible witness predicate inside `V`.
    Captures the exact finite bundle of properties of `p : V_{κ+1} ≺ V_{H₀+1}` needed by
    `oneExtendible_smallRowMoves_empty`, with ZERO quantification over metatheoretic `Formula`s! -/
def InternalOneExtWitness (κ H₀ p : V) : Prop :=
  Ord κ ∧ Ord H₀ ∧ ClosedRank κ ∧ ClosedRank H₀ ∧ κ ∈ H₀ ∧
  p ∈ funcs (vRank (succ κ)) (vRank (succ H₀)) ∧
  app p κ = H₀ ∧
  (∀ x, x ∈ vRank κ → app p x = x) ∧
  (∀ y, y ∈ H₀ → trace p κ y ∈ KW κ κ) ∧
  (∀ t, t ∈ funcs (vRank κ) (vRank κ) → SmallRowGood κ (smallRecord κ) t →
    SmallRowGood H₀ (smallRecord H₀) (app p t) ∧
    app p (movedSet t κ) = movedSet (app p t) H₀ ∧
    ∀ x, x ∈ κ → app (app p t) x = app t x)

theorem InternalOneExtWitness_df {Γ : Ctx V} {κ H₀ p : Γ.I → V}
    (dκ : DT Γ κ) (dH₀ : DT Γ H₀) (dp : DT Γ p) :
    DP Γ (fun i => InternalOneExtWitness (κ i) (H₀ i) (p i)) := by
  unfold InternalOneExtWitness
  definable

/-- The set-sized pool of all internal 1-extendible witnesses from `V_{κ+1}` to `V_{H₀+1}`. -/
def internalOneExtPool (κ H₀ : V) : V :=
  sep (funcs (vRank (succ κ)) (vRank (succ H₀))) (InternalOneExtWitness κ H₀)

theorem internalOneExtPool_df {Γ : Ctx V} {κ H₀ : Γ.I → V}
    (dκ : DT Γ κ) (dH₀ : DT Γ H₀) :
    DT Γ (fun i => internalOneExtPool (κ i) (H₀ i)) := by
  unfold internalOneExtPool
  exact sep_df (by definable) (InternalOneExtWitness_df dκ.old dH₀.old .last)

theorem mem_internalOneExtPool {κ H₀ p : V} :
    p ∈ internalOneExtPool κ H₀ ↔
      p ∈ funcs (vRank (succ κ)) (vRank (succ H₀)) ∧ InternalOneExtWitness κ H₀ p :=
  mem_sep (by unfold InternalOneExtWitness; definable)

/-- Every genuine metatheoretic `ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p` with
    `CriticalAt p κ` satisfies `InternalOneExtWitness κ H₀ p` and lies in `internalOneExtPool κ H₀`. -/
theorem elemEmb_imp_internalOneExtWitness {κ H₀ p : V}
    (oκ : Ord κ) (oH₀ : Ord H₀)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p) (cp : CriticalAt p κ) :
    InternalOneExtWitness κ H₀ p ∧ p ∈ internalOneExtPool κ H₀ := by
  obtain ⟨hpκ, hκH₀, hfixV, cκ, cH₀⟩ := OneExtendible.props oκ oH₀ ep cp
  obtain ⟨htr_laws, _, _, _, _, _, _, _⟩ := oneExtSeries_spec oκ oH₀ ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH₀ : IsVModel (vRank (succ H₀)) := Or.inr ⟨H₀, cH₀, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hH₀M : H₀ ∈ vRank (succ H₀) := ord_mem_vRank oH₀.succ (self_mem_succ H₀)
  have htr_kw : ∀ y, y ∈ H₀ → trace p κ y ∈ KW κ κ := fun y hy =>
    trace_mem_KW htr_laws (hpκ.symm ▸ hy) (fun bad => (mem_not_self κ bad).elim)
  have hsrκM : smallRecord κ ∈ vRank (succ κ) := smallRecord_mem_vRank_succ cκ
  have hsrH₀M : smallRecord H₀ ∈ vRank (succ H₀) := smallRecord_mem_vRank_succ cH₀
  have hp_sr : app p (smallRecord κ) = smallRecord H₀ := by
    have h1 := (UP.emb2 (UP.isSmallRecordM UT.last.old .last) hMκ hMH₀ ep hκM hsrκM).mp
      ((isSmallRecordM_iff hMκ oκ hκM hsrκM hsrκM).mpr rfl)
    rw [hpκ] at h1
    exact (isSmallRecordM_iff hMH₀ oH₀ hH₀M (ep.1.app hsrκM) hsrH₀M).mp h1
  have hpF : p ∈ funcs (vRank (succ κ)) (vRank (succ H₀)) := mem_funcs.mpr ep.1
  have hw : InternalOneExtWitness κ H₀ p := by
    refine ⟨oκ, oH₀, cκ, cH₀, hκH₀, hpF, hpκ, hfixV, htr_kw, ?_⟩
    intro t htF htGood
    have htFun : IsFun t (vRank κ) (vRank κ) := mem_funcs.mp htF
    have htM : t ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨u, hu, rfl⟩ := htFun.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (htFun.app hu)
    let r := app p t
    have hrM : r ∈ vRank (succ H₀) := ep.1.app htM
    have hrGood : SmallRowGood H₀ (smallRecord H₀) r := by
      have h1 := (UP.emb3 (UP.smallRowGoodM UT.last.old.old UT.last.old .last)
        hMκ hMH₀ ep hκM hsrκM htM).mp
        ((smallRowGoodM_iff hMκ oκ hκM hsrκM htM).mpr htGood)
      rw [hpκ, hp_sr] at h1
      exact (smallRowGoodM_iff hMH₀ oH₀ hH₀M hsrH₀M hrM).mp h1
    have hrFun : IsFun r (vRank H₀) (vRank H₀) := hrGood.1
    have hmvM : movedSet t κ ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (movedSet_sub t κ z hz)
    have hp_moved : app p (movedSet t κ) = movedSet r H₀ := by
      have h1 := (UP.emb3 (UP.isMovedSetM UT.last.old.old UT.last.old .last)
        hMκ hMH₀ ep htM hκM hmvM).mp
        ((isMovedSetM_iff hMκ htM hκM hmvM htFun (fun _ h => ord_mem_vRank oκ h)).mpr rfl)
      rw [hpκ] at h1
      exact (isMovedSetM_iff hMH₀ hrM hH₀M (ep.1.app hmvM) hrFun (fun _ h => ord_mem_vRank oH₀ h)).mp h1
    refine ⟨hrGood, hp_moved, fun x hxκ => ?_⟩
    have hxV : x ∈ vRank κ := ord_mem_vRank oκ hxκ
    have htxV : app t x ∈ vRank κ := ord_mem_vRank oκ (htGood.2.1 x hxκ).1
    have hxM : x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) x hxV
    have htxM : app t x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) _ htxV
    have hop1 := (v_opMem_local hMκ hMH₀ ep htM hxM htxM).mp (htFun.op_mem.mpr ⟨hxV, rfl⟩)
    rw [hfixV x hxV, hfixV (app t x) htxV] at hop1
    exact (hrFun.op_mem.mp hop1).2.symm
  exact ⟨hw, mem_internalOneExtPool.mpr ⟨hpF, hw⟩⟩

/-- Basic properties of `Bk.oneExtSeed κ p` and `Bk.oneExtSeries κ p`
    for any `InternalOneExtWitness κ H₀ p`. -/
theorem internalOneExtWitness_seed_and_series_props {κ H₀ p : V}
    (hw : InternalOneExtWitness κ H₀ p) :
    let b := oneExtSeed κ p
    let s := oneExtSeries κ p
    app b ∅ = κ ∧
    (∀ n, n ∈ omega V → app b n ∈ H₀) ∧
    (∀ n, n ∈ omega V → app s n = trace p κ (app b n)) ∧
    (∀ n, n ∈ omega V → app b (succ n) = app (kRank κ κ) (app s n)) ∧
    (∀ n, n ∈ omega V → app s n ∈ KW κ κ) ∧
    ListAt κ s := by
  obtain ⟨oκ, oH₀, cκ, cH₀, hκH₀, _, _, _, htr_kw, _⟩ := hw
  have hkrFun : IsFun (kRank κ κ) (KW κ κ) H₀ := cκ.thin.bound oκ cH₀.thin oH₀ hκH₀
  let F : V → V := fun y => app (kRank κ κ) (trace p κ y)
  have dF : T₁ F := by unfold F; definable
  have hb0 : app (oneExtSeed κ p) ∅ = κ := omegaRec_zero dF
  have hb_in : ∀ n, n ∈ omega V → app (oneExtSeed κ p) n ∈ H₀ :=
    omegaRec_closed dF hκH₀ (fun y hy => hkrFun.app (htr_kw y hy))
  have hs_app : ∀ n, n ∈ omega V → app (oneExtSeries κ p) n = trace p κ (app (oneExtSeed κ p) n) :=
    fun n hn => app_graph (by definable) hn
  have hb_step : ∀ n, n ∈ omega V → app (oneExtSeed κ p) (succ n) = app (kRank κ κ) (app (oneExtSeries κ p) n) :=
    fun n hn => by rw [hs_app n hn]; exact omegaRec_succ dF hn
  have hs_each : ∀ n, n ∈ omega V → app (oneExtSeries κ p) n ∈ KW κ κ :=
    fun n hn => by rw [hs_app n hn]; exact htr_kw _ (hb_in n hn)
  have hs_list : ListAt κ (oneExtSeries κ p) :=
    isFun_graph (by definable) fun n hn => KW_sub κ κ _ (htr_kw _ (hb_in n hn))
  exact ⟨hb0, hb_in, hs_app, hb_step, hs_each, hs_list⟩

/-- **Key Refactor Theorem:** `InternalOneExtWitness κ H₀ p` (single-formula `DP`-definable inside `V`,
    zero metatheoretic `Formula` quantifier!) ALREADY proves
    `smallRowMoves κ (smallRecord κ) (oneExtSeries κ p) = ∅`! -/
theorem internalOneExtWitness_smallRowMoves_empty {κ H₀ p : V}
    (hw : InternalOneExtWitness κ H₀ p) :
    smallRowMoves κ (smallRecord κ) (oneExtSeries κ p) = ∅ := by
  obtain ⟨hb0, hb_in, hs_app, hb_step, hs_each, hs_list⟩ :=
    internalOneExtWitness_seed_and_series_props hw
  obtain ⟨oκ, oH₀, cκ, cH₀, hκH₀, _, _, _, _, hpush⟩ := hw
  let b := oneExtSeed κ p
  let s := oneExtSeries κ p
  apply Classical.byContradiction
  intro hmv_ne
  let x := first (smallRowMoves κ (smallRecord κ) s)
  have hx_mem : x ∈ smallRowMoves κ (smallRecord κ) s :=
    first_mem oκ (fun _ h => (mem_smallRowMoves.mp h).1) hmv_ne
  obtain ⟨hxκ, t, htF, htGood, htPass, htMoved⟩ := mem_smallRowMoves.mp hx_mem
  obtain ⟨hrGood, hp_moved, hragree⟩ := hpush t htF htGood
  let r := app p t
  have hr_moves_x : app r x ≠ x := by rw [hragree x hxκ]; exact htMoved
  have hr_seeds : ∀ n, n ∈ omega V → app r (app b n) = app b n := by
    intro n hn
    have hbn := hb_in n hn
    rcases (hrGood.2.1 (app b n) hbn).2 with heq | hlt
    · exact heq.symm
    · apply False.elim
      apply htPass n hn
      rw [hs_app n hn, mem_trace, hp_moved]
      exact ⟨movedSet_sub t κ, mem_movedSet.mpr ⟨hbn, hlt⟩⟩
  have hrκ : app r κ = κ := by
    have h0 := hr_seeds ∅ empty_mem_omega
    rwa [hb0] at h0
  obtain ⟨hrTests, hrResp⟩ := hrGood.2.2 cH₀ κ hκH₀ hrκ
  obtain ⟨hrD, hrList⟩ := hrTests cκ.thin
  have hr_sn : ∀ n, n ∈ omega V → app r (app s n) = app s n := fun n hn => by
    obtain ⟨hml, hrDkw, hkrEq⟩ := hrD (app s n) (hs_each n hn)
    have hrk_fix : app (kRank κ κ) (app r (app s n)) = app (kRank κ κ) (app s n) := by
      rw [← hkrEq, ← hb_step n hn]
      exact hr_seeds (succ n) (succ_mem_omega hn)
    exact fixed_of_rank_eq oκ (cκ.thin.kwf oκ) hml (hs_each n hn) hrDkw hrk_fix
  have hr_s : app r s = s := hrList s hs_list hr_sn
  have hop_row : op κ (smallMakeRow κ (smallRecord H₀)) ∈ smallRecord H₀ :=
    (op_mem_smallRecord oH₀).mpr ⟨hκH₀, rfl⟩
  have hrow_eq : smallMakeRow κ (smallRecord H₀) = smallMakeRow κ (smallRecord κ) := by
    refine smallMakeRow_agree fun k hk R => ?_
    have hkH₀ := oH₀.mem_trans hκH₀ hk
    rw [op_mem_smallRecord oH₀, op_mem_smallRecord oκ]
    have hagr := smallRecord_agree oH₀ oκ k hkH₀ hk
    rw [smallRecord_eq oH₀ hkH₀, smallRecord_eq oκ hk] at hagr
    rw [hagr]
    exact ⟨fun ⟨_, e⟩ => ⟨hk, e⟩, fun ⟨_, e⟩ => ⟨hkH₀, e⟩⟩
  have hop_x : op s x ∈ smallMakeRow κ (smallRecord H₀) := by
    rw [hrow_eq]
    have hfunR := smallMakeRow_isFun (h := κ) (G := smallRecord κ) oκ
    refine hfunR.op_mem.mpr ⟨mem_funcs.mpr hs_list, ?_⟩
    have df : T₁ (fun u => ifSet (smallRowMoves κ (smallRecord κ) u ≠ ∅)
        (first (smallRowMoves κ (smallRecord κ) u)) κ) := by definable
    rw [smallMakeRow, app_graph df (mem_funcs.mpr hs_list), ifSet_pos hmv_ne]
  have hr_fix_x : app r x = x := hrResp s hs_list hr_s _ hop_row x hop_x hxκ
  exact hr_moves_x hr_fix_x

/-- `H₀ ∈ H₁ → ClosedRank H₁ → κ ∈ H₀ → internalOneExtPool κ H₀ ∈ vRank H₁`. -/
theorem internalOneExtPool_mem_vRank_of_in {κ H₀ H₁ : V}
    (oκ : Ord κ) (oH₀ : Ord H₀) (oH₁ : Ord H₁) (cH₁ : ClosedRank H₁)
    (hκH₀ : κ ∈ H₀) (hH₀H₁ : H₀ ∈ H₁) :
    internalOneExtPool κ H₀ ∈ vRank H₁ := by
  have hsh : succ H₀ ∈ H₁ := cH₁.limit H₀ hH₀H₁
  have hss : succ (succ H₀) ∈ H₁ := cH₁.limit (succ H₀) hsh
  have hvk_sub : vRank (succ κ) ⊆ vRank (succ H₀) := fun x hx => by
    have hlt : succ κ ∈ succ H₀ := by
      rcases oκ.succ.trichotomy oH₀.succ with hlt | heq | hgt
      · exact hlt
      · exact (mem_not_self H₀ (by
          rcases mem_succ.mp (heq.symm ▸ self_mem_succ H₀) with h | h
          · exact oH₀.mem_trans hκH₀ h
          · exact h ▸ hκH₀)).elim
      · exact (mem_not_self H₀ (by
          rcases mem_succ.mp (oκ.succ.mem_trans hgt (self_mem_succ H₀)) with h | h
          · exact oH₀.mem_trans hκH₀ h
          · exact h ▸ hκH₀)).elim
    exact vRank_mono_mem oH₀.succ hlt x hx
  have hss2 : succ (succ (succ H₀)) ∈ H₁ := cH₁.limit (succ (succ H₀)) hss
  have hss3 : succ (succ (succ (succ H₀))) ∈ H₁ := cH₁.limit (succ (succ (succ H₀))) hss2
  have hss4 : succ (succ (succ (succ (succ H₀)))) ∈ H₁ := cH₁.limit (succ (succ (succ (succ H₀)))) hss3
  have hpool_in : internalOneExtPool κ H₀ ∈ vRank (succ (succ (succ (succ (succ H₀))))) := by
    refine (mem_vRank_succ_iff oH₀.succ.succ.succ.succ).mpr fun f hf => ?_
    have hfun : IsFun f (vRank (succ κ)) (vRank (succ H₀)) := mem_funcs.mp (mem_internalOneExtPool.mp hf).1
    refine (mem_vRank_succ_iff oH₀.succ.succ.succ).mpr fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := hfun.mem.mp hz
    have hx' : x ∈ vRank (succ H₀) := hvk_sub x hx
    have hy' : app f x ∈ vRank (succ H₀) := hfun.app hx
    refine (mem_vRank_succ_iff oH₀.succ.succ).mpr fun u hu => ?_
    rcases mem_up.mp hu with rfl | rfl
    · exact (mem_vRank_succ_iff oH₀.succ).mpr fun w hw => by
        rcases mem_up.mp hw with rfl | rfl <;> exact hx'
    · exact (mem_vRank_succ_iff oH₀.succ).mpr fun w hw => by
        rcases mem_up.mp hw with rfl | rfl
        · exact hx'
        · exact hy'
  exact vRank_mono_mem oH₁ hss4 _ hpool_in

/-! ## Section 2: Lexicographic-Minimum Seed Tree `(lexWitnessPool κ H₀ n, lexSeed κ H₀ n)` -/

/-- One recursion step of the lexicographic-minimum seed tree:
    given state `st = op n (op W β)`, advance to `op (succ n) (op W' β')` where
    `β' = first {app (oneExtSeed κ p) (succ n) | p ∈ W}` and `W' = {p ∈ W | app (oneExtSeed κ p) (succ n) = β'}`. -/
def lexStep (κ st : V) : V :=
  let n := pFst st
  let W := pFst (pSnd st)
  let β' := first (repl W (fun p => app (oneExtSeed κ p) (succ n)))
  let W' := sep W (fun p => app (oneExtSeed κ p) (succ n) = β')
  op (succ n) (op W' β')

theorem lexStep_df {Γ : Ctx V} {κ st : Γ.I → V}
    (dκ : DT Γ κ) (dst : DT Γ st) :
    DT Γ (fun i => lexStep (κ i) (st i)) := by
  unfold lexStep
  have dn : DT Γ (fun i => pFst (st i)) := pFst_df dst
  have dW : DT Γ (fun i => pFst (pSnd (st i))) := pFst_df (pSnd_df dst)
  have dβ : DT Γ (fun i => first (repl (pFst (pSnd (st i))) (fun p => app (oneExtSeed (κ i) p) (succ (pFst (st i)))))) := by
    unfold oneExtSeed
    exact first_df (repl_df dW (by definable))
  have dW' : DT Γ (fun i => sep (pFst (pSnd (st i))) (fun p =>
      app (oneExtSeed (κ i) p) (succ (pFst (st i))) =
      first (repl (pFst (pSnd (st i))) (fun p => app (oneExtSeed (κ i) p) (succ (pFst (st i))))))) := by
    unfold oneExtSeed
    exact sep_df dW (by definable)
  exact op_df (succ_df dn) (op_df dW' dβ)

/-- The `ω`-indexed lexicographic seed tree `n ↦ op n (op (lexWitnessPool κ H₀ n) (lexSeed κ H₀ n))`. -/
def lexTree (κ H₀ : V) : V :=
  omegaRec (op ∅ (op (internalOneExtPool κ H₀) κ)) (lexStep κ)

/-- The `n`-th lexicographic witness pool `W_n ⊆ internalOneExtPool κ H₀`. -/
def lexWitnessPool (κ H₀ n : V) : V :=
  pFst (pSnd (app (lexTree κ H₀) n))

/-- The `n`-th lexicographically minimal seed ordinal `β^*_n ∈ H₀`. -/
def lexSeed (κ H₀ n : V) : V :=
  pSnd (pSnd (app (lexTree κ H₀) n))

theorem lexTree_zero (κ H₀ : V) :
    app (lexTree κ H₀) ∅ = op ∅ (op (internalOneExtPool κ H₀) κ) :=
  omegaRec_zero (f := lexStep κ) (fun {_} {_} dx => lexStep_df (by definable) dx)

theorem lexTree_succ {κ H₀ n : V} (hn : n ∈ omega V) :
    app (lexTree κ H₀) (succ n) = lexStep κ (app (lexTree κ H₀) n) :=
  omegaRec_succ (f := lexStep κ) (fun {_} {_} dx => lexStep_df (by definable) dx) hn

theorem lexWitnessPool_zero (κ H₀ : V) :
    lexWitnessPool κ H₀ ∅ = internalOneExtPool κ H₀ := by
  unfold lexWitnessPool; rw [lexTree_zero, pSnd_op, pFst_op]

theorem lexSeed_zero (κ H₀ : V) :
    lexSeed κ H₀ ∅ = κ := by
  unfold lexSeed; rw [lexTree_zero, pSnd_op, pSnd_op]

theorem lexTree_fst {κ H₀ : V} :
    ∀ n, n ∈ omega V → pFst (app (lexTree κ H₀) n) = n := by
  apply omega_induction (fun n => pFst (app (lexTree κ H₀) n) = n) (by
    unfold lexTree; definable)
  · rw [lexTree_zero, pFst_op]
  · intro n hn ih
    rw [lexTree_succ hn]; unfold lexStep; rw [pFst_op, ih]

theorem lexSeed_succ {κ H₀ n : V} (hn : n ∈ omega V) :
    lexSeed κ H₀ (succ n) =
      first (repl (lexWitnessPool κ H₀ n) (fun p => app (oneExtSeed κ p) (succ n))) := by
  unfold lexSeed lexWitnessPool
  rw [lexTree_succ hn]; unfold lexStep
  rw [pSnd_op, pSnd_op, lexTree_fst n hn]

theorem lexWitnessPool_succ {κ H₀ n : V} (hn : n ∈ omega V) :
    lexWitnessPool κ H₀ (succ n) =
      sep (lexWitnessPool κ H₀ n) (fun p => app (oneExtSeed κ p) (succ n) = lexSeed κ H₀ (succ n)) := by
  rw [lexSeed_succ hn]
  unfold lexWitnessPool
  rw [lexTree_succ hn]; unfold lexStep
  rw [pSnd_op, pFst_op, lexTree_fst n hn]

theorem lexWitnessPool_sub_succ {κ H₀ n : V} (hn : n ∈ omega V) :
    lexWitnessPool κ H₀ (succ n) ⊆ lexWitnessPool κ H₀ n := by
  intro p hp
  rw [lexWitnessPool_succ hn] at hp
  exact ((mem_sep (by unfold oneExtSeed; definable)).mp hp).1

theorem lexWitnessPool_sub_zero {κ H₀ : V} :
    ∀ n, n ∈ omega V → lexWitnessPool κ H₀ n ⊆ internalOneExtPool κ H₀ := by
  apply omega_induction (fun n => lexWitnessPool κ H₀ n ⊆ internalOneExtPool κ H₀) (by
    unfold lexWitnessPool lexTree; definable)
  · rw [lexWitnessPool_zero]; exact fun _ h => h
  · intro n hn ih p hp
    exact ih p (lexWitnessPool_sub_succ hn p hp)

theorem lexWitnessPool_nonempty {κ H₀ : V} (oH₀ : Ord H₀)
    (hne : internalOneExtPool κ H₀ ≠ ∅) :
    ∀ n, n ∈ omega V → lexWitnessPool κ H₀ n ≠ ∅ := by
  apply omega_induction (fun n => lexWitnessPool κ H₀ n ≠ ∅) (by
    unfold lexWitnessPool lexTree; definable)
  · rwa [lexWitnessPool_zero]
  · intro n hn ih
    obtain ⟨p₀, hp₀⟩ := ex_mem_of_ne_empty ih
    let S := repl (lexWitnessPool κ H₀ n) (fun p => app (oneExtSeed κ p) (succ n))
    have hS_ne : S ≠ ∅ :=
      neEmpty_of_mem ((mem_repl (by unfold oneExtSeed; definable)).mpr ⟨p₀, hp₀, rfl⟩)
    have hS_sub : S ⊆ H₀ := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := (mem_repl (by unfold oneExtSeed; definable)).mp hy
      have hw : InternalOneExtWitness κ H₀ p :=
        (mem_internalOneExtPool.mp (lexWitnessPool_sub_zero n hn p hp)).2
      exact (internalOneExtWitness_seed_and_series_props hw).2.1 (succ n) (succ_mem_omega hn)
    have hfm : first S ∈ S := first_mem oH₀ hS_sub hS_ne
    obtain ⟨p₁, hp₁, hfp₁⟩ := (mem_repl (by unfold oneExtSeed; definable)).mp hfm
    have hmem : p₁ ∈ lexWitnessPool κ H₀ (succ n) := by
      rw [lexWitnessPool_succ hn, mem_sep (by unfold oneExtSeed; definable)]
      exact ⟨hp₁, by rw [lexSeed_succ hn]; exact hfp₁.symm⟩
    exact neEmpty_of_mem hmem

theorem lexSeed_mem_H0 {κ H₀ : V} (oH₀ : Ord H₀) (hκH₀ : κ ∈ H₀)
    (hne : internalOneExtPool κ H₀ ≠ ∅) :
    ∀ n, n ∈ omega V → lexSeed κ H₀ n ∈ H₀ := by
  apply omega_induction (fun n => lexSeed κ H₀ n ∈ H₀) (by
    unfold lexSeed lexTree; definable)
  · rw [lexSeed_zero]; exact hκH₀
  · intro n hn _
    obtain ⟨p₀, hp₀⟩ := ex_mem_of_ne_empty (lexWitnessPool_nonempty oH₀ hne (succ n) (succ_mem_omega hn))
    have h0 := hp₀
    rw [lexWitnessPool_succ hn, mem_sep (by unfold oneExtSeed; definable)] at hp₀
    have hw : InternalOneExtWitness κ H₀ p₀ :=
      (mem_internalOneExtPool.mp (lexWitnessPool_sub_zero (succ n) (succ_mem_omega hn) p₀ h0)).2
    rw [← hp₀.2]
    exact (internalOneExtWitness_seed_and_series_props hw).2.1 (succ n) (succ_mem_omega hn)

theorem lexWitnessPool_seed_agree {κ H₀ : V} :
    ∀ n, n ∈ omega V → ∀ p, p ∈ lexWitnessPool κ H₀ n →
      ∀ i, i ∈ succ n → app (oneExtSeed κ p) i = lexSeed κ H₀ i := by
  apply omega_induction
    (fun n => ∀ p, p ∈ lexWitnessPool κ H₀ n → ∀ i, i ∈ succ n → app (oneExtSeed κ p) i = lexSeed κ H₀ i)
    (by unfold lexWitnessPool lexSeed lexTree oneExtSeed; definable)
  · intro p hp i hi
    have hi0 : i = ∅ := (mem_succ.mp hi).elim (fun h => (not_mem_empty i h).elim) id
    rw [hi0, lexSeed_zero]
    rw [lexWitnessPool_zero] at hp
    exact (internalOneExtWitness_seed_and_series_props (mem_internalOneExtPool.mp hp).2).1
  · intro n hn ih p hp i hi
    rcases mem_succ.mp hi with hin | rfl
    · exact ih p (lexWitnessPool_sub_succ hn p hp) i hin
    · rw [lexWitnessPool_succ hn, mem_sep (by unfold oneExtSeed; definable)] at hp
      exact hp.2

/-! ## Section 3: `UP IsVModel` Relativization of `internalOneExtPool` & One-Step Lexicographic Refinement -/

def IsVRankSuccM (M α V1 : V) : Prop :=
  ∃ sα, sα ∈ M ∧ sα = succ α ∧ IsVRankM M sα V1

theorem UP.isVRankSuccM {Γ : Ctx V} {α V1 : V → Γ.I → V}
    (dα : UT IsVModel Γ α) (dV1 : UT IsVModel Γ V1) :
    UP IsVModel Γ (fun M i => IsVRankSuccM M (α M i) (V1 M i)) :=
  .ex (.and (UP.isSucc isVM_tr163 dα.old .last) (UP.isVRankM .last dV1.old))

theorem isVRankSuccM_iff {M α V1 : V} (hM : IsVModel M)
    (oα : Ord α) (hαB : InBase M α) (hV1M : V1 ∈ M) :
    IsVRankSuccM M α V1 ↔ V1 = vRank (succ α) := by
  have hsB : InBase M (succ α) := hαB.succ
  constructor
  · rintro ⟨sα, _, rfl, hvr⟩
    exact (isVRankM_iff hM oα.succ hsB.mem hV1M).mp hvr
  · rintro rfl
    exact ⟨succ α, hsB.mem, rfl, (isVRankM_iff hM oα.succ hsB.mem hV1M).mpr rfl⟩

def IsVRankSucc2M (M α V2 : V) : Prop :=
  ∃ sα, sα ∈ M ∧ sα = succ α ∧ IsVRankSuccM M sα V2

theorem UP.isVRankSucc2M {Γ : Ctx V} {α V2 : V → Γ.I → V}
    (dα : UT IsVModel Γ α) (dV2 : UT IsVModel Γ V2) :
    UP IsVModel Γ (fun M i => IsVRankSucc2M M (α M i) (V2 M i)) :=
  .ex (.and (UP.isSucc isVM_tr163 dα.old .last) (UP.isVRankSuccM .last dV2.old))

theorem isVRankSucc2M_iff {M α V2 : V} (hM : IsVModel M)
    (oα : Ord α) (hαB : InBase M α) (hV2M : V2 ∈ M) :
    IsVRankSucc2M M α V2 ↔ V2 = vRank (succ (succ α)) := by
  have hsB : InBase M (succ α) := hαB.succ
  constructor
  · rintro ⟨sα, _, rfl, hvr⟩
    exact (isVRankSuccM_iff hM oα.succ hsB hV2M).mp hvr
  · rintro rfl
    exact ⟨succ α, hsB.mem, rfl, (isVRankSuccM_iff hM oα.succ hsB hV2M).mpr rfl⟩

def IsMovedPushM (M p k h Vsk Vsh t r : V) : Prop :=
  ∃ mvt, mvt ∈ M ∧ mvt ∈ Vsk ∧ IsMovedSetM M t k mvt ∧
    ∃ mvr, mvr ∈ M ∧ mvr ∈ Vsh ∧ IsMovedSetM M r h mvr ∧ op mvt mvr ∈ p

theorem UP.isMovedPushM {Γ : Ctx V} {p k h Vsk Vsh t r : V → Γ.I → V}
    (dp : UT IsVModel Γ p) (dk : UT IsVModel Γ k) (dh : UT IsVModel Γ h)
    (dVsk : UT IsVModel Γ Vsk) (dVsh : UT IsVModel Γ Vsh)
    (dt : UT IsVModel Γ t) (dr : UT IsVModel Γ r) :
    UP IsVModel Γ (fun M i =>
      IsMovedPushM M (p M i) (k M i) (h M i) (Vsk M i) (Vsh M i) (t M i) (r M i)) :=
  .ex (.and (.mem .last dVsk.old)
    (.and (UP.isMovedSetM dt.old dk.old .last)
      (.ex (.and (.mem .last dVsh.old.old)
        (.and (UP.isMovedSetM dr.old.old dh.old.old .last)
          (UP.opMem isVM_tr163 UT.last.old .last dp.old.old))))))

def IsTraceKWAllM (M p k h V2h : V) : Prop :=
  ∀ y, y ∈ h → ∃ D, D ∈ M ∧ D ∈ V2h ∧ IsTraceIn V2h p k y D ∧ InKWM M k k D

theorem UP.isTraceKWAllM {Γ : Ctx V} {p k h V2h : V → Γ.I → V}
    (dp : UT IsVModel Γ p) (dk : UT IsVModel Γ k) (dh : UT IsVModel Γ h)
    (dV2h : UT IsVModel Γ V2h) :
    UP IsVModel Γ (fun M i => IsTraceKWAllM M (p M i) (k M i) (h M i) (V2h M i)) :=
  UP.ball isVM_tr163 dh
    (.ex (.and (.mem .last dV2h.old.old)
      (.and (UP.isTraceIn dV2h.old.old dp.old.old dk.old.old UT.last.old .last)
        (UP.inKWM dk.old.old dk.old.old .last))))

def IsPushRowAllM (M p k h Vk Vsk Vsh srk srh : V) : Prop :=
  ∀ t, t ∈ Vsk → IsFun t Vk Vk → SmallRowGoodM M k srk t →
    ∃ r, r ∈ M ∧ r ∈ Vsh ∧ op t r ∈ p ∧ SmallRowGoodM M h srh r ∧
      IsMovedPushM M p k h Vsk Vsh t r ∧
      ∀ x, x ∈ k → ∀ tx, tx ∈ Vk → op x tx ∈ t → op x tx ∈ r

theorem UP.isPushRowAllM {Γ : Ctx V} {p k h Vk Vsk Vsh srk srh : V → Γ.I → V}
    (dp : UT IsVModel Γ p) (dk : UT IsVModel Γ k) (dh : UT IsVModel Γ h)
    (dVk : UT IsVModel Γ Vk) (dVsk : UT IsVModel Γ Vsk) (dVsh : UT IsVModel Γ Vsh)
    (dsrk : UT IsVModel Γ srk) (dsrh : UT IsVModel Γ srh) :
    UP IsVModel Γ (fun M i =>
      IsPushRowAllM M (p M i) (k M i) (h M i) (Vk M i) (Vsk M i) (Vsh M i) (srk M i) (srh M i)) :=
  UP.ball isVM_tr163 dVsk
    (.imp (UP.isFun isVM_tr163 .last dVk.old dVk.old)
      (.imp (UP.smallRowGoodM dk.old dsrk.old .last)
        (.ex (.and (.mem .last dVsh.old.old)
          (.and (UP.opMem isVM_tr163 UT.last.old .last dp.old.old)
            (.and (UP.smallRowGoodM dh.old.old dsrh.old.old .last)
              (.and (UP.isMovedPushM dp.old.old dk.old.old dh.old.old dVsk.old.old dVsh.old.old UT.last.old .last)
                (UP.ball isVM_tr163 dk.old.old
                  (UP.ball isVM_tr163 dVk.old.old.old
                    (.imp (UP.opMem isVM_tr163 UT.last.old .last UT.last.old.old.old)
                      (UP.opMem isVM_tr163 UT.last.old .last UT.last.old.old)))))))))))

def IsInternalWitnessAtM (M k h Vk Vsk Vsh V2h srk srh p : V) : Prop :=
  IsFun p Vsk Vsh ∧
  op k h ∈ p ∧
  (∀ x, x ∈ Vk → op x x ∈ p) ∧
  IsTraceKWAllM M p k h V2h ∧
  IsPushRowAllM M p k h Vk Vsk Vsh srk srh

theorem UP.isInternalWitnessAtM {Γ : Ctx V} {k h Vk Vsk Vsh V2h srk srh p : V → Γ.I → V}
    (dk : UT IsVModel Γ k) (dh : UT IsVModel Γ h)
    (dVk : UT IsVModel Γ Vk) (dVsk : UT IsVModel Γ Vsk) (dVsh : UT IsVModel Γ Vsh)
    (dV2h : UT IsVModel Γ V2h) (dsrk : UT IsVModel Γ srk) (dsrh : UT IsVModel Γ srh)
    (dp : UT IsVModel Γ p) :
    UP IsVModel Γ (fun M i =>
      IsInternalWitnessAtM M (k M i) (h M i) (Vk M i) (Vsk M i) (Vsh M i) (V2h M i)
        (srk M i) (srh M i) (p M i)) :=
  .and (UP.isFun isVM_tr163 dp dVsk dVsh)
    (.and (UP.opMem isVM_tr163 dk dh dp)
      (.and (UP.ball isVM_tr163 dVk (UP.opMem isVM_tr163 .last .last dp.old))
        (.and (UP.isTraceKWAllM dp dk dh dV2h)
          (UP.isPushRowAllM dp dk dh dVk dVsk dVsh dsrk dsrh))))

def WithRecordsPoolM (M k h Vk Vsk Vsh V2h W₀ : V) : Prop :=
  ∃ srk, srk ∈ M ∧ IsSmallRecordM M k srk ∧
    ∃ srh, srh ∈ M ∧ IsSmallRecordM M h srh ∧
      ∀ p, p ∈ M → (p ∈ W₀ ↔ IsInternalWitnessAtM M k h Vk Vsk Vsh V2h srk srh p)

theorem UP.withRecordsPoolM {Γ : Ctx V} {k h Vk Vsk Vsh V2h W₀ : V → Γ.I → V}
    (dk : UT IsVModel Γ k) (dh : UT IsVModel Γ h)
    (dVk : UT IsVModel Γ Vk) (dVsk : UT IsVModel Γ Vsk) (dVsh : UT IsVModel Γ Vsh)
    (dV2h : UT IsVModel Γ V2h) (dW : UT IsVModel Γ W₀) :
    UP IsVModel Γ (fun M i =>
      WithRecordsPoolM M (k M i) (h M i) (Vk M i) (Vsk M i) (Vsh M i) (V2h M i) (W₀ M i)) :=
  .ex (.and (UP.isSmallRecordM dk.old .last)
    (.ex (.and (UP.isSmallRecordM dh.old.old .last)
      (.all (.iff (.mem .last dW.old.old.old)
        (UP.isInternalWitnessAtM dk.old.old.old dh.old.old.old dVk.old.old.old
          dVsk.old.old.old dVsh.old.old.old dV2h.old.old.old UT.last.old.old UT.last.old .last))))))

def IsInternalPoolM (M k h W₀ : V) : Prop :=
  Ord k ∧ Ord h ∧ ClosedRankM M k ∧ ClosedRankM M h ∧ k ∈ h ∧
  ∃ Vk, Vk ∈ M ∧ IsVRankM M k Vk ∧
    ∃ Vsk, Vsk ∈ M ∧ IsVRankSuccM M k Vsk ∧
      ∃ Vsh, Vsh ∈ M ∧ IsVRankSuccM M h Vsh ∧
        ∃ V2h, V2h ∈ M ∧ IsVRankSucc2M M h V2h ∧
          WithRecordsPoolM M k h Vk Vsk Vsh V2h W₀

theorem UP.isInternalPoolM {Γ : Ctx V} {k h W₀ : V → Γ.I → V}
    (dk : UT IsVModel Γ k) (dh : UT IsVModel Γ h) (dW : UT IsVModel Γ W₀) :
    UP IsVModel Γ (fun M i => IsInternalPoolM M (k M i) (h M i) (W₀ M i)) :=
  .and (UP.ord isVM_tr163 dk)
    (.and (UP.ord isVM_tr163 dh)
      (.and (UP.closedRankM dk)
        (.and (UP.closedRankM dh)
          (.and (.mem dk dh)
            (.ex (.and (UP.isVRankM dk.old .last)
              (.ex (.and (UP.isVRankSuccM dk.old.old .last)
                (.ex (.and (UP.isVRankSuccM dh.old.old.old .last)
                  (.ex (.and (UP.isVRankSucc2M dh.old.old.old.old .last)
                    (UP.withRecordsPoolM dk.old.old.old.old dh.old.old.old.old
                      UT.last.old.old.old UT.last.old.old UT.last.old .last
                      dW.old.old.old.old)))))))))))))

theorem isInternalPoolM_iff {M k h W₀ : V} (hM : IsVModel M)
    (hkB : InBase M k) (hhB : InBase M h) (hWM : W₀ ∈ M) :
    IsInternalPoolM M k h W₀ ↔
      Ord k ∧ Ord h ∧ ClosedRank k ∧ ClosedRank h ∧ k ∈ h ∧ W₀ = internalOneExtPool k h := by
  constructor
  · rintro ⟨ok, oh, ckM, chM, hkh, Vk, hVkM, hVk, Vsk, hVskM, hVsk,
      Vsh, hVshM, hVsh, V2h, hV2hM, hV2h, srk, hsrkM', hsrk, srh, hsrhM', hsrh, hiff⟩
    have ck : ClosedRank k := (closedRankM_iff hM hkB.mem).mp ckM
    have ch : ClosedRank h := (closedRankM_iff hM hhB.mem).mp chM
    have hVkB : InBase M (vRank k) := hkB.vRank_of_ord ok
    have hVskB : InBase M (vRank (succ k)) := hkB.succ.vRank_of_ord ok.succ
    have hVshB : InBase M (vRank (succ h)) := hhB.succ.vRank_of_ord oh.succ
    have hFpB : InBase M (funcs (vRank (succ k)) (vRank (succ h))) := hVskB.funcs hVshB
    have hsrkM : smallRecord k ∈ M := hM.trans _ hVskB.mem _ (smallRecord_mem_vRank_succ ck)
    have hsrhM : smallRecord h ∈ M := hM.trans _ hVshB.mem _ (smallRecord_mem_vRank_succ ch)
    have e1 := (isVRankM_iff hM ok hkB.mem hVkM).mp hVk
    have e2 := (isVRankSuccM_iff hM ok hkB hVskM).mp hVsk
    have e3 := (isVRankSuccM_iff hM oh hhB hVshM).mp hVsh
    have e4 := (isVRankSucc2M_iff hM oh hhB hV2hM).mp hV2h
    have e5 := (isSmallRecordM_iff hM ok hkB.mem hsrkM' hsrkM).mp hsrk
    have e6 := (isSmallRecordM_iff hM oh hhB.mem hsrhM' hsrhM).mp hsrh
    subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
    have hk_Vsk : k ∈ vRank (succ k) := ord_mem_vRank ok.succ (self_mem_succ k)
    have hVk_sub : vRank k ⊆ vRank (succ k) :=
      fun z hz => vRank_mono_mem ok.succ (self_mem_succ k) z hz
    have hsk_le : succ k ⊆ h := fun z hz => by
      rcases mem_succ.mp hz with hlt | rfl
      · exact oh.mem_trans hkh hlt
      · exact hkh
    have hsk_sh : succ k ∈ succ h := mem_succ.mpr ((ok.succ.subset_iff oh).mp hsk_le)
    have hDom_p : ∀ U, U ⊆ k → U ∈ vRank (succ k) :=
      fun U hU => (mem_vRank_succ_iff ok).mpr fun u hu => ord_mem_vRank ok (hU u hu)
    have hCod_V2 : vRank (succ h) ⊆ vRank (succ (succ h)) :=
      fun u hu => vRank_mono_mem oh.succ.succ (self_mem_succ (succ h)) u hu
    have hPow_V2 : ∀ U, U ⊆ k → U ∈ vRank (succ (succ h)) :=
      fun U hU => hCod_V2 _ (vRank_mono_mem oh.succ hsk_sh U (hDom_p U hU))
    have hV2hB : InBase M (vRank (succ (succ h))) := hhB.succ.succ.vRank_of_ord oh.succ.succ
    refine ⟨ok, oh, ck, ch, hkh, ext fun p => ?_⟩
    by_cases hpM : p ∈ M
    · rw [hiff p hpM, mem_internalOneExtPool]
      constructor
      · rintro ⟨hpFun, hop_kh, hfixM, htrM, hpushM⟩
        have hpF : p ∈ funcs (vRank (succ k)) (vRank (succ h)) := mem_funcs.mpr hpFun
        refine ⟨hpF, ok, oh, ck, ch, hkh, hpF, (hpFun.op_mem.mp hop_kh).2.symm,
          fun x hx => (hpFun.op_mem.mp (hfixM x hx)).2.symm, ?_, ?_⟩
        · intro y hy
          obtain ⟨D, _, _, htrD, hkwM⟩ := htrM y hy
          rw [(isTraceIn_iff hPow_V2 hpFun hDom_p hCod_V2).mp htrD] at hkwM
          exact (inKWM_iff hM hkB hkB).mp hkwM
        · intro t htF htGood
          have htFun : IsFun t (vRank k) (vRank k) := mem_funcs.mp htF
          have ht_Vsk : t ∈ vRank (succ k) := (mem_vRank_succ_iff ok).mpr fun z hz => by
            obtain ⟨u, hu, rfl⟩ := htFun.mem.mp hz
            exact vRank_limit_op ok ck.omega_mem ck.limit hu (htFun.app hu)
          have htM : t ∈ M := hM.trans _ hVskB.mem t ht_Vsk
          obtain ⟨r, hrM, _, hop_tr, hrGoodM, ⟨mvt, hmvtM, _, hmvtDef, mvr, hmvrM, _, hmvrDef, hop_mv⟩, hragrM⟩ :=
            hpushM t ht_Vsk htFun ((smallRowGoodM_iff hM ok hkB.mem hsrkM htM).mpr htGood)
          have hr_eq : r = app p t := (hpFun.op_mem.mp hop_tr).2
          subst hr_eq
          have hrGood : SmallRowGood h (smallRecord h) (app p t) :=
            (smallRowGoodM_iff hM oh hhB.mem hsrhM hrM).mp hrGoodM
          have hmvt_eq : mvt = movedSet t k :=
            (isMovedSetM_iff hM htM hkB.mem hmvtM htFun (fun _ hz => ord_mem_vRank ok hz)).mp hmvtDef
          have hmvr_eq : mvr = movedSet (app p t) h :=
            (isMovedSetM_iff hM hrM hhB.mem hmvrM hrGood.1 (fun _ hz => ord_mem_vRank oh hz)).mp hmvrDef
          subst hmvt_eq; subst hmvr_eq
          refine ⟨hrGood, (hpFun.op_mem.mp hop_mv).2.symm, fun x hxk => ?_⟩
          have hxVk : x ∈ vRank k := ord_mem_vRank ok hxk
          have htxVk : app t x ∈ vRank k := htFun.app hxVk
          have hop_r := hragrM x hxk (app t x) htxVk (htFun.op_mem.mpr ⟨hxVk, rfl⟩)
          exact (hrGood.1.op_mem.mp hop_r).2.symm
      · rintro ⟨hpF, _, _, _, _, _, _, hp_kh, hfixV, htr_kw, hpush⟩
        have hpFun : IsFun p (vRank (succ k)) (vRank (succ h)) := mem_funcs.mp hpF
        refine ⟨hpFun, hpFun.op_mem.mpr ⟨hk_Vsk, hp_kh.symm⟩,
          fun x hx => hpFun.op_mem.mpr ⟨hVk_sub x hx, (hfixV x hx).symm⟩, ?_, ?_⟩
        · intro y hy
          let D := trace p k y
          have hD_V2 : D ∈ vRank (succ (succ h)) :=
            trace_mem_vRank_succ2_of_lt ok oh hkh
          exact ⟨D, hM.trans _ hV2hB.mem D hD_V2, hD_V2,
            (isTraceIn_iff hPow_V2 hpFun hDom_p hCod_V2).mpr rfl,
            (inKWM_iff hM hkB hkB).mpr (htr_kw y hy)⟩
        · intro t ht_Vsk htFun htGoodM
          have htM : t ∈ M := hM.trans _ hVskB.mem t ht_Vsk
          have htGood : SmallRowGood k (smallRecord k) t :=
            (smallRowGoodM_iff hM ok hkB.mem hsrkM htM).mp htGoodM
          obtain ⟨hrGood, hp_mv, hragr⟩ := hpush t (mem_funcs.mpr htFun) htGood
          let r := app p t
          have hr_Vsh : r ∈ vRank (succ h) := hpFun.app ht_Vsk
          have hrM : r ∈ M := hM.trans _ hVshB.mem r hr_Vsh
          have hmvt_Vsk : movedSet t k ∈ vRank (succ k) := hDom_p _ (movedSet_sub t k)
          have hmvr_Vsh : movedSet r h ∈ vRank (succ h) :=
            (mem_vRank_succ_iff oh).mpr fun z hz => ord_mem_vRank oh (movedSet_sub r h z hz)
          have hmvtM : movedSet t k ∈ M := hM.trans _ hVskB.mem _ hmvt_Vsk
          have hmvrM : movedSet r h ∈ M := hM.trans _ hVshB.mem _ hmvr_Vsh
          refine ⟨r, hrM, hr_Vsh, hpFun.op_mem.mpr ⟨ht_Vsk, rfl⟩,
            (smallRowGoodM_iff hM oh hhB.mem hsrhM hrM).mpr hrGood,
            ⟨movedSet t k, hmvtM, hmvt_Vsk,
              (isMovedSetM_iff hM htM hkB.mem hmvtM htFun (fun _ hz => ord_mem_vRank ok hz)).mpr rfl,
             movedSet r h, hmvrM, hmvr_Vsh,
              (isMovedSetM_iff hM hrM hhB.mem hmvrM hrGood.1 (fun _ hz => ord_mem_vRank oh hz)).mpr rfl,
              hpFun.op_mem.mpr ⟨hmvt_Vsk, hp_mv.symm⟩⟩, ?_⟩
          intro x hxk tx _ hop_tx
          have htx_eq : tx = app t x := (htFun.op_mem.mp hop_tx).2
          subst htx_eq
          exact hrGood.1.op_mem.mpr ⟨ord_mem_vRank oh (oh.mem_trans hkh hxk), (hragr x hxk).symm⟩
    · exact ⟨fun hpW => (hpM (hM.trans _ hWM p hpW)).elim,
             fun hpP => (hpM (hM.trans _ hFpB.mem p (mem_internalOneExtPool.mp hpP).1)).elim⟩
  · rintro ⟨ok, oh, ck, ch, hkh, rfl⟩
    have hVkB : InBase M (vRank k) := hkB.vRank_of_ord ok
    have hVskB : InBase M (vRank (succ k)) := hkB.succ.vRank_of_ord ok.succ
    have hVshB : InBase M (vRank (succ h)) := hhB.succ.vRank_of_ord oh.succ
    have hV2hB : InBase M (vRank (succ (succ h))) := hhB.succ.succ.vRank_of_ord oh.succ.succ
    have hsrkM : smallRecord k ∈ M := hM.trans _ hVskB.mem _ (smallRecord_mem_vRank_succ ck)
    have hsrhM : smallRecord h ∈ M := hM.trans _ hVshB.mem _ (smallRecord_mem_vRank_succ ch)
    have hk_Vsk : k ∈ vRank (succ k) := ord_mem_vRank ok.succ (self_mem_succ k)
    have hVk_sub : vRank k ⊆ vRank (succ k) :=
      fun z hz => vRank_mono_mem ok.succ (self_mem_succ k) z hz
    have hsk_le : succ k ⊆ h := fun z hz => by
      rcases mem_succ.mp hz with hlt | rfl
      · exact oh.mem_trans hkh hlt
      · exact hkh
    have hsk_sh : succ k ∈ succ h := mem_succ.mpr ((ok.succ.subset_iff oh).mp hsk_le)
    have hDom_p : ∀ U, U ⊆ k → U ∈ vRank (succ k) :=
      fun U hU => (mem_vRank_succ_iff ok).mpr fun u hu => ord_mem_vRank ok (hU u hu)
    have hCod_V2 : vRank (succ h) ⊆ vRank (succ (succ h)) :=
      fun u hu => vRank_mono_mem oh.succ.succ (self_mem_succ (succ h)) u hu
    have hPow_V2 : ∀ U, U ⊆ k → U ∈ vRank (succ (succ h)) :=
      fun U hU => hCod_V2 _ (vRank_mono_mem oh.succ hsk_sh U (hDom_p U hU))
    refine ⟨ok, oh, (closedRankM_iff hM hkB.mem).mpr ck, (closedRankM_iff hM hhB.mem).mpr ch, hkh,
      vRank k, hVkB.mem, (isVRankM_iff hM ok hkB.mem hVkB.mem).mpr rfl,
      vRank (succ k), hVskB.mem, (isVRankSuccM_iff hM ok hkB hVskB.mem).mpr rfl,
      vRank (succ h), hVshB.mem, (isVRankSuccM_iff hM oh hhB hVshB.mem).mpr rfl,
      vRank (succ (succ h)), hV2hB.mem, (isVRankSucc2M_iff hM oh hhB hV2hB.mem).mpr rfl,
      smallRecord k, hsrkM, (isSmallRecordM_iff hM ok hkB.mem hsrkM hsrkM).mpr rfl,
      smallRecord h, hsrhM, (isSmallRecordM_iff hM oh hhB.mem hsrhM hsrhM).mpr rfl, ?_⟩
    intro p hpM
    rw [mem_internalOneExtPool]
    constructor
    · rintro ⟨hpF, _, _, _, _, _, _, hp_kh, hfixV, htr_kw, hpush⟩
      have hpFun : IsFun p (vRank (succ k)) (vRank (succ h)) := mem_funcs.mp hpF
      refine ⟨hpFun, hpFun.op_mem.mpr ⟨hk_Vsk, hp_kh.symm⟩,
        fun x hx => hpFun.op_mem.mpr ⟨hVk_sub x hx, (hfixV x hx).symm⟩, ?_, ?_⟩
      · intro y hy
        let D := trace p k y
        have hD_V2 : D ∈ vRank (succ (succ h)) :=
          trace_mem_vRank_succ2_of_lt ok oh hkh
        exact ⟨D, hM.trans _ hV2hB.mem D hD_V2, hD_V2,
          (isTraceIn_iff hPow_V2 hpFun hDom_p hCod_V2).mpr rfl,
          (inKWM_iff hM hkB hkB).mpr (htr_kw y hy)⟩
      · intro t ht_Vsk htFun htGoodM
        have htM : t ∈ M := hM.trans _ hVskB.mem t ht_Vsk
        have htGood : SmallRowGood k (smallRecord k) t :=
          (smallRowGoodM_iff hM ok hkB.mem hsrkM htM).mp htGoodM
        obtain ⟨hrGood, hp_mv, hragr⟩ := hpush t (mem_funcs.mpr htFun) htGood
        let r := app p t
        have hr_Vsh : r ∈ vRank (succ h) := hpFun.app ht_Vsk
        have hrM : r ∈ M := hM.trans _ hVshB.mem r hr_Vsh
        have hmvt_Vsk : movedSet t k ∈ vRank (succ k) := hDom_p _ (movedSet_sub t k)
        have hmvr_Vsh : movedSet r h ∈ vRank (succ h) :=
          (mem_vRank_succ_iff oh).mpr fun z hz => ord_mem_vRank oh (movedSet_sub r h z hz)
        have hmvtM : movedSet t k ∈ M := hM.trans _ hVskB.mem _ hmvt_Vsk
        have hmvrM : movedSet r h ∈ M := hM.trans _ hVshB.mem _ hmvr_Vsh
        refine ⟨r, hrM, hr_Vsh, hpFun.op_mem.mpr ⟨ht_Vsk, rfl⟩,
          (smallRowGoodM_iff hM oh hhB.mem hsrhM hrM).mpr hrGood,
          ⟨movedSet t k, hmvtM, hmvt_Vsk,
            (isMovedSetM_iff hM htM hkB.mem hmvtM htFun (fun _ hz => ord_mem_vRank ok hz)).mpr rfl,
           movedSet r h, hmvrM, hmvr_Vsh,
            (isMovedSetM_iff hM hrM hhB.mem hmvrM hrGood.1 (fun _ hz => ord_mem_vRank oh hz)).mpr rfl,
            hpFun.op_mem.mpr ⟨hmvt_Vsk, hp_mv.symm⟩⟩, ?_⟩
        intro x hxk tx _ hop_tx
        have htx_eq : tx = app t x := (htFun.op_mem.mp hop_tx).2
        subst htx_eq
        exact hrGood.1.op_mem.mpr ⟨ord_mem_vRank oh (oh.mem_trans hkh hxk), (hragr x hxk).symm⟩
    · rintro ⟨hpFun, hop_kh, hfixM, htrM, hpushM⟩
      have hpF : p ∈ funcs (vRank (succ k)) (vRank (succ h)) := mem_funcs.mpr hpFun
      refine ⟨hpF, ok, oh, ck, ch, hkh, hpF, (hpFun.op_mem.mp hop_kh).2.symm,
        fun x hx => (hpFun.op_mem.mp (hfixM x hx)).2.symm, ?_, ?_⟩
      · intro y hy
        obtain ⟨D, _, _, htrD, hkwM⟩ := htrM y hy
        rw [(isTraceIn_iff hPow_V2 hpFun hDom_p hCod_V2).mp htrD] at hkwM
        exact (inKWM_iff hM hkB hkB).mp hkwM
      · intro t htF htGood
        have htFun : IsFun t (vRank k) (vRank k) := mem_funcs.mp htF
        have ht_Vsk : t ∈ vRank (succ k) := (mem_vRank_succ_iff ok).mpr fun z hz => by
          obtain ⟨u, hu, rfl⟩ := htFun.mem.mp hz
          exact vRank_limit_op ok ck.omega_mem ck.limit hu (htFun.app hu)
        have htM : t ∈ M := hM.trans _ hVskB.mem t ht_Vsk
        obtain ⟨r, hrM, _, hop_tr, hrGoodM, ⟨mvt, hmvtM, _, hmvtDef, mvr, hmvrM, _, hmvrDef, hop_mv⟩, hragrM⟩ :=
          hpushM t ht_Vsk htFun ((smallRowGoodM_iff hM ok hkB.mem hsrkM htM).mpr htGood)
        have hr_eq : r = app p t := (hpFun.op_mem.mp hop_tr).2
        subst hr_eq
        have hrGood : SmallRowGood h (smallRecord h) (app p t) :=
          (smallRowGoodM_iff hM oh hhB.mem hsrhM hrM).mp hrGoodM
        have hmvt_eq : mvt = movedSet t k :=
          (isMovedSetM_iff hM htM hkB.mem hmvtM htFun (fun _ hz => ord_mem_vRank ok hz)).mp hmvtDef
        have hmvr_eq : mvr = movedSet (app p t) h :=
          (isMovedSetM_iff hM hrM hhB.mem hmvrM hrGood.1 (fun _ hz => ord_mem_vRank oh hz)).mp hmvrDef
        subst hmvt_eq; subst hmvr_eq
        refine ⟨hrGood, (hpFun.op_mem.mp hop_mv).2.symm, fun x hxk => ?_⟩
        have hxVk : x ∈ vRank k := ord_mem_vRank ok hxk
        have htxVk : app t x ∈ vRank k := htFun.app hxVk
        have hop_r := hragrM x hxk (app t x) htxVk (htFun.op_mem.mpr ⟨hxVk, rfl⟩)
        exact (hrGood.1.op_mem.mp hop_r).2.symm

def InternalPoolMapM (M V₀ f : V) : Prop :=
  ∀ k, k ∈ V₀ → ∀ h, h ∈ V₀ → ∀ W₀, W₀ ∈ V₀ →
    IsInternalPoolM M k h W₀ →
    ∀ fk, fk ∈ M → op k fk ∈ f →
    ∀ fh, fh ∈ M → op h fh ∈ f →
    ∀ fW₀, fW₀ ∈ M → op W₀ fW₀ ∈ f →
      IsInternalPoolM M fk fh fW₀

theorem UP.internalPoolMapM {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => InternalPoolMapM M (V₀ M i) (f M i)) :=
  UP.ball isVM_tr163 dV
    (UP.ball isVM_tr163 dV.old
      (UP.ball isVM_tr163 dV.old.old
        (.imp (UP.isInternalPoolM UT.last.old.old UT.last.old .last)
          (.all (.imp (UP.opMem isVM_tr163 UT.last.old.old.old .last df.old.old.old.old)
            (.all (.imp (UP.opMem isVM_tr163 UT.last.old.old.old .last df.old.old.old.old.old)
              (.all (.imp (UP.opMem isVM_tr163 UT.last.old.old.old .last df.old.old.old.old.old.old)
                (UP.isInternalPoolM UT.last.old.old UT.last.old .last))))))))))

def HasTraceRankM (V2h kr p k bn y : V) : Prop :=
  ∃ D, D ∈ V2h ∧ IsTraceIn V2h p k bn D ∧ op D y ∈ kr

theorem UP.hasTraceRankM {Γ : Ctx V} {V2h kr p k bn y : V → Γ.I → V}
    (dV2h : UT IsVModel Γ V2h) (dkr : UT IsVModel Γ kr) (dp : UT IsVModel Γ p)
    (dk : UT IsVModel Γ k) (dbn : UT IsVModel Γ bn) (dy : UT IsVModel Γ y) :
    UP IsVModel Γ (fun M i =>
      HasTraceRankM (V2h M i) (kr M i) (p M i) (k M i) (bn M i) (y M i)) :=
  UP.bex isVM_tr163 dV2h
    (.and (UP.isTraceIn dV2h.old dp.old dk.old dbn.old .last)
      (UP.opMem isVM_tr163 .last dy.old dkr.old))

def IsMinFiberM (M V2h kr k Wn bn Wn1 bn1 : V) : Prop :=
  (∃ p, p ∈ Wn ∧ HasTraceRankM V2h kr p k bn bn1) ∧
  (∀ p, p ∈ Wn → ∀ y, y ∈ M → HasTraceRankM V2h kr p k bn y → ¬ (y ∈ bn1)) ∧
  (∀ p, p ∈ M → (p ∈ Wn1 ↔ p ∈ Wn ∧ HasTraceRankM V2h kr p k bn bn1))

theorem UP.isMinFiberM {Γ : Ctx V} {V2h kr k Wn bn Wn1 bn1 : V → Γ.I → V}
    (dV2h : UT IsVModel Γ V2h) (dkr : UT IsVModel Γ kr) (dk : UT IsVModel Γ k)
    (dWn : UT IsVModel Γ Wn) (dbn : UT IsVModel Γ bn)
    (dWn1 : UT IsVModel Γ Wn1) (dbn1 : UT IsVModel Γ bn1) :
    UP IsVModel Γ (fun M i =>
      IsMinFiberM M (V2h M i) (kr M i) (k M i) (Wn M i) (bn M i) (Wn1 M i) (bn1 M i)) :=
  .and
    (UP.bex isVM_tr163 dWn
      (UP.hasTraceRankM dV2h.old dkr.old .last dk.old dbn.old dbn1.old))
    (.and
      (UP.ball isVM_tr163 dWn
        (.all (.imp (UP.hasTraceRankM dV2h.old.old dkr.old.old UT.last.old dk.old.old dbn.old.old .last)
          (.neg (.mem .last dbn1.old.old)))))
      (.all (.iff (.mem .last dWn1.old)
        (.and (.mem .last dWn.old)
          (UP.hasTraceRankM dV2h.old dkr.old .last dk.old dbn.old dbn1.old)))))

def WithStepEnvM (M k h Wn bn Wn1 bn1 : V) : Prop :=
  bn ∈ h ∧
  ∃ W₀, W₀ ∈ M ∧ IsInternalPoolM M k h W₀ ∧ Wn ⊆ W₀ ∧
    ∃ V2h, V2h ∈ M ∧ IsVRankSucc2M M h V2h ∧
      ∃ kr, kr ∈ M ∧ IsKRankM M k kr ∧
        IsMinFiberM M V2h kr k Wn bn Wn1 bn1

theorem UP.withStepEnvM {Γ : Ctx V} {k h Wn bn Wn1 bn1 : V → Γ.I → V}
    (dk : UT IsVModel Γ k) (dh : UT IsVModel Γ h)
    (dWn : UT IsVModel Γ Wn) (dbn : UT IsVModel Γ bn)
    (dWn1 : UT IsVModel Γ Wn1) (dbn1 : UT IsVModel Γ bn1) :
    UP IsVModel Γ (fun M i =>
      WithStepEnvM M (k M i) (h M i) (Wn M i) (bn M i) (Wn1 M i) (bn1 M i)) :=
  .and (.mem dbn dh)
    (.ex (.and (UP.isInternalPoolM dk.old dh.old .last)
      (.and (UT.sub isVM_tr163 dWn.old .last)
        (.ex (.and (UP.isVRankSucc2M dh.old.old .last)
          (.ex (.and (UP.isKRankM dk.old.old.old .last)
            (UP.isMinFiberM UT.last.old .last dk.old.old.old
              dWn.old.old.old dbn.old.old.old dWn1.old.old.old dbn1.old.old.old))))))))

def IsLexPairStepM (M k h pair pairNext : V) : Prop :=
  ∃ Wn, Wn ∈ M ∧ ∃ bn, bn ∈ M ∧ pair = op Wn bn ∧
    ∃ Wn1, Wn1 ∈ M ∧ ∃ bn1, bn1 ∈ M ∧ pairNext = op Wn1 bn1 ∧
      WithStepEnvM M k h Wn bn Wn1 bn1

theorem UP.isLexPairStepM {Γ : Ctx V} {k h pair pairNext : V → Γ.I → V}
    (dk : UT IsVModel Γ k) (dh : UT IsVModel Γ h)
    (dpair : UT IsVModel Γ pair) (dnext : UT IsVModel Γ pairNext) :
    UP IsVModel Γ (fun M i =>
      IsLexPairStepM M (k M i) (h M i) (pair M i) (pairNext M i)) :=
  .ex (.ex (.and (UP.isOp isVM_tr163 UT.last.old .last dpair.old.old)
    (.ex (.ex (.and (UP.isOp isVM_tr163 UT.last.old .last dnext.old.old.old.old)
      (UP.withStepEnvM dk.old.old.old.old dh.old.old.old.old
        UT.last.old.old.old UT.last.old.old UT.last.old .last))))))

/-- `M`-independent characterization of `IsLexPairStepM M k h pair pairNext` across every `IsVModel M`
    containing `k`, `h`, `pair`, `pairNext` with `InBase M k` and `InBase M h`. -/
def LexPairStepTarget (k h pair pairNext : V) : Prop :=
  Ord k ∧ Ord h ∧ ClosedRank k ∧ ClosedRank h ∧ k ∈ h ∧
  ∃ Wn bn, pair = op Wn bn ∧ Wn ⊆ internalOneExtPool k h ∧ Wn ≠ ∅ ∧ bn ∈ h ∧
    pairNext =
      op (sep Wn (fun p => app (kRank k k) (trace p k bn) =
            first (repl Wn (fun p => app (kRank k k) (trace p k bn)))))
         (first (repl Wn (fun p => app (kRank k k) (trace p k bn))))

theorem isLexPairStepM_iff {M k h pair pairNext : V} (hM : IsVModel M)
    (hkB : InBase M k) (hhB : InBase M h) (hpairM : pair ∈ M) (hnextM : pairNext ∈ M) :
    IsLexPairStepM M k h pair pairNext ↔ LexPairStepTarget k h pair pairNext := by
  have hop_mem_M : ∀ {a b : V}, op a b ∈ M → a ∈ M ∧ b ∈ M := fun {a b} hab => by
    have hu1 : up a b ∈ M := hM.trans _ hab _ (mem_up.mpr (.inr rfl))
    exact ⟨hM.trans _ hu1 _ (mem_up.mpr (.inl rfl)), hM.trans _ hu1 _ (mem_up.mpr (.inr rfl))⟩
  constructor
  · rintro ⟨Wn, hWnM, bn, hbnM, hpair, Wn1, hWn1M, bn1, _, hnext,
      hbnh, W₀, hW₀M, hpoolM, hWnsub, V2h, hV2hM, hV2h, kr, hkrM', hkr, ⟨p₁, hp₁, htr₁⟩, hmin, hfib⟩
    obtain ⟨ok, oh, ck, ch, hkh, hW0eq⟩ := (isInternalPoolM_iff hM hkB hhB hW₀M).mp hpoolM
    subst hW0eq
    have eV2 := (isVRankSucc2M_iff hM oh hhB hV2hM).mp hV2h
    have ekr := (isKRankM_iff hM hkB ok ck.thin hkrM').mp hkr
    subst eV2; subst ekr
    have hkrFun : IsFun (kRank k k) (KW k k) h := ck.thin.bound ok ch.thin oh hkh
    have hsk_le : succ k ⊆ h := fun z hz => by
      rcases mem_succ.mp hz with hlt | rfl
      · exact oh.mem_trans hkh hlt
      · exact hkh
    have hsk_sh : succ k ∈ succ h := mem_succ.mpr ((ok.succ.subset_iff oh).mp hsk_le)
    have hDom_p : ∀ U, U ⊆ k → U ∈ vRank (succ k) :=
      fun U hU => (mem_vRank_succ_iff ok).mpr fun u hu => ord_mem_vRank ok (hU u hu)
    have hCod_V2 : vRank (succ h) ⊆ vRank (succ (succ h)) :=
      fun u hu => vRank_mono_mem oh.succ.succ (self_mem_succ (succ h)) u hu
    have hPow_V2 : ∀ U, U ⊆ k → U ∈ vRank (succ (succ h)) :=
      fun U hU => hCod_V2 _ (vRank_mono_mem oh.succ hsk_sh U (hDom_p U hU))
    have htr_eval : ∀ p, p ∈ Wn → ∀ y,
        (HasTraceRankM (vRank (succ (succ h))) (kRank k k) p k bn y ↔
         y = app (kRank k k) (trace p k bn)) := by
      intro p hpWn y
      have hw : InternalOneExtWitness k h p := (mem_internalOneExtPool.mp (hWnsub p hpWn)).2
      have hpFun : IsFun p (vRank (succ k)) (vRank (succ h)) := mem_funcs.mp hw.2.2.2.2.2.1
      have hD_kw : trace p k bn ∈ KW k k := hw.2.2.2.2.2.2.2.2.1 bn hbnh
      have hD_V2 : trace p k bn ∈ vRank (succ (succ h)) :=
        trace_mem_vRank_succ2_of_lt ok oh hkh
      constructor
      · rintro ⟨D, _, htrD, hop_kr⟩
        have hDeq : D = trace p k bn := (isTraceIn_iff hPow_V2 hpFun hDom_p hCod_V2).mp htrD
        subst hDeq
        exact (hkrFun.op_mem.mp hop_kr).2
      · rintro rfl
        exact ⟨trace p k bn, hD_V2, (isTraceIn_iff hPow_V2 hpFun hDom_p hCod_V2).mpr rfl,
          hkrFun.op_mem.mpr ⟨hD_kw, rfl⟩⟩
    let S := repl Wn (fun p => app (kRank k k) (trace p k bn))
    have dStepF : T₁ (fun p => app (kRank k k) (trace p k bn)) := by definable
    have hWn_ne : Wn ≠ ∅ := neEmpty_of_mem hp₁
    have hS_sub : S ⊆ h := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := (mem_repl dStepF).mp hy
      have hw : InternalOneExtWitness k h p := (mem_internalOneExtPool.mp (hWnsub p hp)).2
      exact hkrFun.app (hw.2.2.2.2.2.2.2.2.1 bn hbnh)
    have hbn1_eq_p1 : bn1 = app (kRank k k) (trace p₁ k bn) := (htr_eval p₁ hp₁ bn1).mp htr₁
    have hbn1_in_S : bn1 ∈ S := (mem_repl dStepF).mpr ⟨p₁, hp₁, hbn1_eq_p1⟩
    have hS_ne : S ≠ ∅ := neEmpty_of_mem hbn1_in_S
    have hfm_in_S : first S ∈ S := first_mem oh hS_sub hS_ne
    have hle1 : first S ⊆ bn1 := first_le_local oh hS_sub hS_ne bn1 hbn1_in_S
    obtain ⟨p₂, hp₂, hfp₂⟩ := (mem_repl dStepF).mp hfm_in_S
    have hfm_M : first S ∈ M := hM.trans _ hhB.mem _ (hS_sub _ hfm_in_S)
    have hnot_lt : ¬ (first S ∈ bn1) :=
      hmin p₂ hp₂ (first S) hfm_M ((htr_eval p₂ hp₂ (first S)).mpr hfp₂)
    have hofm : Ord (first S) := oh.mem (hS_sub _ hfm_in_S)
    have hobn1 : Ord bn1 := oh.mem (hS_sub _ hbn1_in_S)
    have hbn_eq : bn1 = first S := by
      rcases (hofm.subset_iff hobn1).mp hle1 with hlt | heq
      · exact (hnot_lt hlt).elim
      · exact heq.symm
    subst hbn_eq
    have dSepF : D₁ (fun p => app (kRank k k) (trace p k bn) = first S) := by definable
    have hW_eq : Wn1 = sep Wn (fun p => app (kRank k k) (trace p k bn) = first S) := by
      apply ext; intro p
      by_cases hpM : p ∈ M
      · rw [hfib p hpM, mem_sep dSepF]
        exact and_congr_right fun hpWn =>
          (htr_eval p hpWn (first S)).trans ⟨fun h => h.symm, fun h => h.symm⟩
      · exact ⟨fun hp' => (hpM (hM.trans _ hWn1M p hp')).elim,
               fun hp' => (hpM (hM.trans _ hWnM p ((mem_sep dSepF).mp hp').1)).elim⟩
    subst hW_eq
    exact ⟨ok, oh, ck, ch, hkh, Wn, bn, hpair, hWnsub, hWn_ne, hbnh, hnext⟩
  · rintro ⟨ok, oh, ck, ch, hkh, Wn, bn, hpair, hWnsub, hWn_ne, hbnh, hnext⟩
    subst hpair; subst hnext
    obtain ⟨hWnM, hbnM⟩ := hop_mem_M hpairM
    obtain ⟨hWn1M, hbn1M⟩ := hop_mem_M hnextM
    have hVskB : InBase M (vRank (succ k)) := hkB.succ.vRank_of_ord ok.succ
    have hVshB : InBase M (vRank (succ h)) := hhB.succ.vRank_of_ord oh.succ
    have hV2hB : InBase M (vRank (succ (succ h))) := hhB.succ.succ.vRank_of_ord oh.succ.succ
    have hFpB : InBase M (funcs (vRank (succ k)) (vRank (succ h))) := hVskB.funcs hVshB
    have hW₀M : internalOneExtPool k h ∈ M :=
      hM.sub_closed hFpB.mem (fun _ hp => (mem_internalOneExtPool.mp hp).1)
    have hKWB : InBase M (KW k k) := hkB.pow.pow.sub (KW_sub k k)
    have hkrM : kRank k k ∈ M := (hKWB.rank_of_wf (KRel_def k k) (ck.thin.kwf ok)).mem
    have hkrFun : IsFun (kRank k k) (KW k k) h := ck.thin.bound ok ch.thin oh hkh
    have hsk_le : succ k ⊆ h := fun z hz => by
      rcases mem_succ.mp hz with hlt | rfl
      · exact oh.mem_trans hkh hlt
      · exact hkh
    have hsk_sh : succ k ∈ succ h := mem_succ.mpr ((ok.succ.subset_iff oh).mp hsk_le)
    have hDom_p : ∀ U, U ⊆ k → U ∈ vRank (succ k) :=
      fun U hU => (mem_vRank_succ_iff ok).mpr fun u hu => ord_mem_vRank ok (hU u hu)
    have hCod_V2 : vRank (succ h) ⊆ vRank (succ (succ h)) :=
      fun u hu => vRank_mono_mem oh.succ.succ (self_mem_succ (succ h)) u hu
    have hPow_V2 : ∀ U, U ⊆ k → U ∈ vRank (succ (succ h)) :=
      fun U hU => hCod_V2 _ (vRank_mono_mem oh.succ hsk_sh U (hDom_p U hU))
    have htr_eval : ∀ p, p ∈ Wn → ∀ y,
        (HasTraceRankM (vRank (succ (succ h))) (kRank k k) p k bn y ↔
         y = app (kRank k k) (trace p k bn)) := by
      intro p hpWn y
      have hw : InternalOneExtWitness k h p := (mem_internalOneExtPool.mp (hWnsub p hpWn)).2
      have hpFun : IsFun p (vRank (succ k)) (vRank (succ h)) := mem_funcs.mp hw.2.2.2.2.2.1
      have hD_kw : trace p k bn ∈ KW k k := hw.2.2.2.2.2.2.2.2.1 bn hbnh
      have hD_V2 : trace p k bn ∈ vRank (succ (succ h)) :=
        trace_mem_vRank_succ2_of_lt ok oh hkh
      constructor
      · rintro ⟨D, _, htrD, hop_kr⟩
        have hDeq : D = trace p k bn := (isTraceIn_iff hPow_V2 hpFun hDom_p hCod_V2).mp htrD
        subst hDeq
        exact (hkrFun.op_mem.mp hop_kr).2
      · rintro rfl
        exact ⟨trace p k bn, hD_V2, (isTraceIn_iff hPow_V2 hpFun hDom_p hCod_V2).mpr rfl,
          hkrFun.op_mem.mpr ⟨hD_kw, rfl⟩⟩
    let S := repl Wn (fun p => app (kRank k k) (trace p k bn))
    have dStepF : T₁ (fun p => app (kRank k k) (trace p k bn)) := by definable
    have hS_sub : S ⊆ h := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := (mem_repl dStepF).mp hy
      have hw : InternalOneExtWitness k h p := (mem_internalOneExtPool.mp (hWnsub p hp)).2
      exact hkrFun.app (hw.2.2.2.2.2.2.2.2.1 bn hbnh)
    obtain ⟨p_ex, hp_ex⟩ := ex_mem_of_ne_empty hWn_ne
    have hS_ne : S ≠ ∅ := neEmpty_of_mem ((mem_repl dStepF).mpr ⟨p_ex, hp_ex, rfl⟩)
    have hfm_in_S : first S ∈ S := first_mem oh hS_sub hS_ne
    obtain ⟨p₂, hp₂, hfp₂⟩ := (mem_repl dStepF).mp hfm_in_S
    have dSepF : D₁ (fun p => app (kRank k k) (trace p k bn) = first S) := by definable
    refine ⟨Wn, hWnM, bn, hbnM, rfl, _, hWn1M, _, hbn1M, rfl, hbnh,
      internalOneExtPool k h, hW₀M,
      (isInternalPoolM_iff hM hkB hhB hW₀M).mpr ⟨ok, oh, ck, ch, hkh, rfl⟩, hWnsub,
      vRank (succ (succ h)), hV2hB.mem, (isVRankSucc2M_iff hM oh hhB hV2hB.mem).mpr rfl,
      kRank k k, hkrM, (isKRankM_iff hM hkB ok ck.thin hkrM).mpr rfl,
      ⟨p₂, hp₂, (htr_eval p₂ hp₂ (first S)).mpr hfp₂⟩, ?_, ?_⟩
    · intro p hpWn y _ htr_y hy_lt
      have hy_eq : y = app (kRank k k) (trace p k bn) := (htr_eval p hpWn y).mp htr_y
      have hy_S : y ∈ S := (mem_repl dStepF).mpr ⟨p, hpWn, hy_eq⟩
      exact mem_not_self y (first_le_local oh hS_sub hS_ne y hy_S y hy_lt)
    · intro p _
      rw [mem_sep dSepF]
      exact and_congr_right fun hpWn =>
        ⟨fun h => (htr_eval p hpWn (first S)).mpr h.symm,
         fun h => ((htr_eval p hpWn (first S)).mp h).symm⟩

def LexPairStepMapM (M V₀ f : V) : Prop :=
  ∀ k, k ∈ V₀ → ∀ h, h ∈ V₀ → ∀ pair, pair ∈ V₀ → ∀ pairNext, pairNext ∈ V₀ →
    IsLexPairStepM M k h pair pairNext →
    ∀ fk, fk ∈ M → op k fk ∈ f →
    ∀ fh, fh ∈ M → op h fh ∈ f →
    ∀ fpair, fpair ∈ M → op pair fpair ∈ f →
    ∀ fnext, fnext ∈ M → op pairNext fnext ∈ f →
      IsLexPairStepM M fk fh fpair fnext

theorem UP.lexPairStepMapM {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => LexPairStepMapM M (V₀ M i) (f M i)) :=
  UP.ball isVM_tr163 dV
    (UP.ball isVM_tr163 dV.old
      (UP.ball isVM_tr163 dV.old.old
        (UP.ball isVM_tr163 dV.old.old.old
          (.imp (UP.isLexPairStepM UT.last.old.old.old UT.last.old.old UT.last.old .last)
            (.all (.imp (UP.opMem isVM_tr163 UT.last.old.old.old.old .last df.old.old.old.old.old)
              (.all (.imp (UP.opMem isVM_tr163 UT.last.old.old.old.old .last df.old.old.old.old.old.old)
                (.all (.imp (UP.opMem isVM_tr163 UT.last.old.old.old.old .last df.old.old.old.old.old.old.old)
                  (.all (.imp (UP.opMem isVM_tr163 UT.last.old.old.old.old .last df.old.old.old.old.old.old.old.old)
                    (UP.isLexPairStepM UT.last.old.old.old UT.last.old.old UT.last.old .last)))))))))))))

theorem selfLiftFixed_lexPool_and_step_hom {κ q : V}
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q) :
    ∀ n, n ∈ omega V →
      let qn := selfLiftFixed κ q n
      InternalPoolMapM (vRank (succ κ)) (vRank κ) qn ∧
      LexPairStepMapM (vRank (succ κ)) (vRank κ) qn := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have hMs : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  have dq : T₁ (app q) := by definable
  obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  have hcommon4 : ∀ a₁ a₂ a₃ a₄,
      a₁ ∈ vRank κ → a₂ ∈ vRank κ → a₃ ∈ vRank κ → a₄ ∈ vRank κ →
      ∃ η, η ∈ qFixedCuts κ q ∧ Ord η ∧ η ∈ κ ∧
        a₁ ∈ vRank η ∧ a₂ ∈ vRank η ∧ a₃ ∈ vRank η ∧ a₄ ∈ vRank η := by
    intro a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄
    obtain ⟨ξ₁, hξ₁, hs₁⟩ := (mem_vRank_iff cκ.ord).mp h₁
    obtain ⟨ξ₂, hξ₂, hs₂⟩ := (mem_vRank_iff cκ.ord).mp h₂
    obtain ⟨ξ₃, hξ₃, hs₃⟩ := (mem_vRank_iff cκ.ord).mp h₃
    obtain ⟨ξ₄, hξ₄, hs₄⟩ := (mem_vRank_iff cκ.ord).mp h₄
    obtain ⟨_, h12, h1_12, h2_12⟩ := ord_bin_in_of_mem cκ.ord hξ₁ hξ₂
    obtain ⟨_, h34, h3_34, h4_34⟩ := ord_bin_in_of_mem cκ.ord hξ₃ hξ₄
    obtain ⟨oξ, hξκ, h12_ξ, h34_ξ⟩ := ord_bin_in_of_mem cκ.ord h12 h34
    let ξ := bin (bin ξ₁ ξ₂) (bin ξ₃ ξ₄)
    have hsξκ : succ ξ ∈ κ := cκ.limit ξ hξκ
    obtain ⟨oη, hηκ, hsξη, _, _, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hsξκ
    let η := limitOrbitCeiling q (succ ξ)
    have hto_η : ∀ {u ξu : V}, ξu ∈ κ → ξu ⊆ ξ → u ⊆ vRank ξu → u ∈ vRank η := by
      intro u ξu hξu hsub_u hu_sub
      have hu1 : u ∈ vRank (succ ξu) := (mem_vRank_succ_iff (cκ.ord.mem hξu)).mpr hu_sub
      have hs_le : succ ξu ⊆ succ ξ := fun z hz => by
        rcases mem_succ.mp hz with hlt | rfl
        · exact mem_succ.mpr (.inl (hsub_u z hlt))
        · rcases ((cκ.ord.mem hξu).subset_iff oξ).mp hsub_u with hlt' | rfl
          · exact mem_succ.mpr (.inl hlt')
          · exact self_mem_succ _
      have hu2 : u ∈ vRank (succ ξ) := by
        rcases ((cκ.ord.mem (cκ.limit ξu hξu)).subset_iff oξ.succ).mp hs_le with hlt | heq
        · exact vRank_mono_mem oξ.succ hlt u hu1
        · rwa [← heq]
      exact vRank_mono_mem oη hsξη u hu2
    exact ⟨η, mem_qFixedCuts.mpr ⟨hηκ, hqη⟩, oη, hηκ,
      hto_η hξ₁ (fun z hz => h12_ξ z (h1_12 z hz)) hs₁,
      hto_η hξ₂ (fun z hz => h12_ξ z (h2_12 z hz)) hs₂,
      hto_η hξ₃ (fun z hz => h34_ξ z (h3_34 z hz)) hs₃,
      hto_η hξ₄ (fun z hz => h34_ξ z (h4_34 z hz)) hs₄⟩
  let CutLex163M : V → V → V → V → Prop := fun M _ Vη w =>
    InternalPoolMapM M Vη w ∧ LexPairStepMapM M Vη w
  have dCutLex163M : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => CutLex163M M idx.1.1.2 idx.1.2 idx.2) :=
    .and (UP.internalPoolMapM UT.last.old .last) (UP.lexPairStepMapM UT.last.old .last)
  have hCut : ∀ η, η ∈ qFixedCuts κ q → Ord η → η ∈ κ →
      ∀ n, n ∈ omega V → CutLex163M (vRank κ) η (vRank η) (app (fixedCutIterTower q η) n) := by
    intro η hηC _ hηκ
    have hqη : app q η = η := (mem_qFixedCuts.mp hηC).2
    have hvη_fix : app q (vRank η) = vRank η := (hendo η hηC).1
    have hηM : η ∈ vRank κ := ord_mem_vRank cκ.ord hηκ
    have hvηM : vRank η ∈ vRank κ := vRank_mem_vRank cκ.ord hηκ
    have ha_η : ∀ m, m ∈ omega V → app (iterOrdSeq q η) m = η := by
      have d1 : D₁ (fun m => app (iterOrdSeq q η) m = η) := by unfold iterOrdSeq; definable
      refine omega_induction _ d1 (by unfold iterOrdSeq; exact omegaRec_zero dq) ?_
      intro m hm ihm; unfold iterOrdSeq at ihm ⊢; rw [omegaRec_succ dq hm, ihm, hqη]
    have hb_vη : ∀ m, m ∈ omega V → app (iterOrdSeq q (vRank η)) m = vRank η := by
      have d1 : D₁ (fun m => app (iterOrdSeq q (vRank η)) m = vRank η) := by
        unfold iterOrdSeq; definable
      refine omega_induction _ d1 (by unfold iterOrdSeq; exact omegaRec_zero dq) ?_
      intro m hm ihm; unfold iterOrdSeq at ihm ⊢; rw [omegaRec_succ dq hm, ihm, hvη_fix]
    have hu0 : IsFun (graph (vRank η) (app q)) (vRank η) (vRank η) := by
      have h0 := ((hendo η hηC).2 ∅ empty_mem_omega).1
      unfold fixedCutIterTower iterOrdSeq at h0; rwa [omegaRec_zero dq] at h0
    have hu0_eq : ∀ {u wu : V}, u ∈ vRank η → op u wu ∈ graph (vRank η) (app q) → wu = app q u :=
      fun {u _} hu h => (hu0.op_mem.mp h).2.trans (app_graph dq hu)
    have hsub : ∀ {u : V}, u ∈ vRank η → u ∈ vRank κ :=
      fun {u} hu => vRank_mono_mem cκ.ord hηκ u hu
    have hbase : CutLex163M (vRank κ) η (vRank η) (graph (vRank η) (app q)) := by
      constructor
      · intro k hk h hh W₀ hW hpool fk _ hfk fh _ hfh fW _ hfW
        rw [hu0_eq hk hfk, hu0_eq hh hfh, hu0_eq hW hfW]
        exact (UP.emb3 (UP.isInternalPoolM UT.last.old.old UT.last.old .last)
          hM hM ee (hsub hk) (hsub hh) (hsub hW)).mp hpool
      · intro k hk h hh pr hpr nx hnx hstep fk _ hfk fh _ hfh fpr _ hfpr fnx _ hfnx
        rw [hu0_eq hk hfk, hu0_eq hh hfh, hu0_eq hpr hfpr, hu0_eq hnx hfnx]
        exact (UP.emb4_vm (UP.isLexPairStepM UT.last.old.old.old UT.last.old.old UT.last.old .last)
          hM hM ee (hsub hk) (hsub hh) (hsub hpr) (hsub hnx)).mp hstep
    exact fun n hn => by
      have h := up3_step_iter_holds cκ eq dCutLex163M
        (fun m hm => by rw [ha_η m hm]; exact hηM)
        (fun m hm => by rw [hb_vη m hm]; exact hvηM)
        (fun m hm => ((hendo η hηC).2 m hm).2)
        hbase n hn
      rwa [ha_η n hn, hb_vη n hn] at h
  intro n hn
  obtain ⟨hqn_fun, heval_n⟩ := heval_all n hn
  have hsub_Ms : ∀ {u : V}, u ∈ vRank κ → u ∈ vRank (succ κ) :=
    fun {u} hu => vRank_mono_mem cκ.ord.succ (self_mem_succ κ) u hu
  have hpool_eq : ∀ {k h W₀ : V}, k ∈ vRank κ → h ∈ vRank κ → W₀ ∈ vRank κ →
      (IsInternalPoolM (vRank (succ κ)) k h W₀ ↔ IsInternalPoolM (vRank κ) k h W₀) := by
    intro k h W₀ hk hh hW
    exact (isInternalPoolM_iff hMs ⟨κ, cκ, .inr rfl, hk⟩ ⟨κ, cκ, .inr rfl, hh⟩ (hsub_Ms hW)).trans
      (isInternalPoolM_iff hM ⟨κ, cκ, .inl rfl, hk⟩ ⟨κ, cκ, .inl rfl, hh⟩ hW).symm
  have hstep_eq : ∀ {k h pr nx : V}, k ∈ vRank κ → h ∈ vRank κ → pr ∈ vRank κ → nx ∈ vRank κ →
      (IsLexPairStepM (vRank (succ κ)) k h pr nx ↔ IsLexPairStepM (vRank κ) k h pr nx) := by
    intro k h pr nx hk hh hpr hnx
    exact (isLexPairStepM_iff hMs ⟨κ, cκ, .inr rfl, hk⟩ ⟨κ, cκ, .inr rfl, hh⟩
      (hsub_Ms hpr) (hsub_Ms hnx)).trans
      (isLexPairStepM_iff hM ⟨κ, cκ, .inl rfl, hk⟩ ⟨κ, cκ, .inl rfl, hh⟩ hpr hnx).symm
  constructor
  · intro k hk h hh W₀ hW hpool fk _ hfk fh _ hfh fW _ hfW
    obtain ⟨η, hηC, oη, hηκ, hkη, hhη, hWη, _⟩ := hcommon4 k h W₀ W₀ hk hh hW hW
    have hwn := ((hendo η hηC).2 n hn).1
    have hfk_eq : fk = app (app (fixedCutIterTower q η) n) k :=
      (hqn_fun.op_mem.mp hfk).2.trans (heval_n η hηC k hkη)
    have hfh_eq : fh = app (app (fixedCutIterTower q η) n) h :=
      (hqn_fun.op_mem.mp hfh).2.trans (heval_n η hηC h hhη)
    have hfW_eq : fW = app (app (fixedCutIterTower q η) n) W₀ :=
      (hqn_fun.op_mem.mp hfW).2.trans (heval_n η hηC W₀ hWη)
    have hfk_κ : fk ∈ vRank κ := (hqn_fun.op_mem.mp hfk).2 ▸ hqn_fun.app hk
    have hfh_κ : fh ∈ vRank κ := (hqn_fun.op_mem.mp hfh).2 ▸ hqn_fun.app hh
    have hfW_κ : fW ∈ vRank κ := (hqn_fun.op_mem.mp hfW).2 ▸ hqn_fun.app hW
    exact (hpool_eq hfk_κ hfh_κ hfW_κ).mpr
      ((hCut η hηC oη hηκ n hn).1 k hkη h hhη W₀ hWη ((hpool_eq hk hh hW).mp hpool)
        fk hfk_κ (hwn.op_mem.mpr ⟨hkη, hfk_eq⟩)
        fh hfh_κ (hwn.op_mem.mpr ⟨hhη, hfh_eq⟩)
        fW hfW_κ (hwn.op_mem.mpr ⟨hWη, hfW_eq⟩))
  · intro k hk h hh pr hpr nx hnx hstep fk _ hfk fh _ hfh fpr _ hfpr fnx _ hfnx
    obtain ⟨η, hηC, oη, hηκ, hkη, hhη, hprη, hnxη⟩ := hcommon4 k h pr nx hk hh hpr hnx
    have hwn := ((hendo η hηC).2 n hn).1
    have hfk_eq : fk = app (app (fixedCutIterTower q η) n) k :=
      (hqn_fun.op_mem.mp hfk).2.trans (heval_n η hηC k hkη)
    have hfh_eq : fh = app (app (fixedCutIterTower q η) n) h :=
      (hqn_fun.op_mem.mp hfh).2.trans (heval_n η hηC h hhη)
    have hfpr_eq : fpr = app (app (fixedCutIterTower q η) n) pr :=
      (hqn_fun.op_mem.mp hfpr).2.trans (heval_n η hηC pr hprη)
    have hfnx_eq : fnx = app (app (fixedCutIterTower q η) n) nx :=
      (hqn_fun.op_mem.mp hfnx).2.trans (heval_n η hηC nx hnxη)
    have hfk_κ : fk ∈ vRank κ := (hqn_fun.op_mem.mp hfk).2 ▸ hqn_fun.app hk
    have hfh_κ : fh ∈ vRank κ := (hqn_fun.op_mem.mp hfh).2 ▸ hqn_fun.app hh
    have hfpr_κ : fpr ∈ vRank κ := (hqn_fun.op_mem.mp hfpr).2 ▸ hqn_fun.app hpr
    have hfnx_κ : fnx ∈ vRank κ := (hqn_fun.op_mem.mp hfnx).2 ▸ hqn_fun.app hnx
    exact (hstep_eq hfk_κ hfh_κ hfpr_κ hfnx_κ).mpr
      ((hCut η hηC oη hηκ n hn).2 k hkη h hhη pr hprη nx hnxη ((hstep_eq hk hh hpr hnx).mp hstep)
        fk hfk_κ (hwn.op_mem.mpr ⟨hkη, hfk_eq⟩)
        fh hfh_κ (hwn.op_mem.mpr ⟨hhη, hfh_eq⟩)
        fpr hfpr_κ (hwn.op_mem.mpr ⟨hprη, hfpr_eq⟩)
        fnx hfnx_κ (hwn.op_mem.mpr ⟨hnxη, hfnx_eq⟩))

/-! ## Section 4: Unconditional Uniform Single-Map `I_3` Stabilization, Empty-Intersection Branch Theorem, & `ZF + DC_ω` Splicing -/

/-- **Unconditional Uniform Single-Map `I_3` Stabilizer of the Lexicographic Seed Tree:**
    Given two 1-extendible witnesses `(κ, H₀, p₀)` and `(κ, H₁, p₁)` with `H₀ ∈ H₁` and **one**
    elementary embedding `q : V_κ ≺ V_κ` with `crit(q) = c ∈ κ` (**zero** `TR(κ)` subset parameter,
    **zero** Choice!), there exists a **single finite `N ∈ ω^V`** such that
    `q_N := selfLiftFixed κ q N` and `s := app p₁ q_N` simultaneously fix `lexWitnessPool κ H₀ n`
    and `lexSeed κ H₀ n` for **all `n ∈ ω^V`**, and fix **every** ultrafilter
    `app (oneExtSeries κ p) i` (`i ∈ succ n`, `p ∈ lexWitnessPool κ H₀ (succ n)`) pointwise while
    forcing `movedSet q_N κ ∉ app (oneExtSeries κ p) i`! -/
theorem twoTargetOneExtendible_i3_uniform_lexTree_stabilizer
    {κ H₀ p₀ H₁ p₁ q c : V}
    (oκ : Ord κ) (oH₀ : Ord H₀) (oH₁ : Ord H₁) (hH₀H₁ : H₀ ∈ H₁)
    (ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀) (cp₀ : CriticalAt p₀ κ)
    (ep₁ : ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁) (cp₁ : CriticalAt p₁ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ N, N ∈ omega V ∧
      let qN := selfLiftFixed κ q N
      let s := app p₁ qN
      IsFun qN (vRank κ) (vRank κ) ∧
      SmallRowGood κ (smallRecord κ) qN ∧
      CriticalAt qN (app (iterOrdSeq q c) N) ∧
      app (iterOrdSeq q c) N ∈ κ ∧
      IsFun s (vRank H₁) (vRank H₁) ∧
      SmallRowGood H₁ (smallRecord H₁) s ∧
      app s κ = κ ∧
      app s H₀ = H₀ ∧
      (∀ n, n ∈ omega V →
        app s (lexWitnessPool κ H₀ n) = lexWitnessPool κ H₀ n ∧
        app s (lexSeed κ H₀ n) = lexSeed κ H₀ n) ∧
      (∀ n, n ∈ omega V → ∀ p, p ∈ lexWitnessPool κ H₀ (succ n) → ∀ i, i ∈ succ n →
        app s (app (oneExtSeries κ p) i) = app (oneExtSeries κ p) i ∧
        movedSet qN κ ∉ app (oneExtSeries κ p) i) := by
  obtain ⟨_, hκH₀, _, cκ, cH₀⟩ := OneExtendible.props oκ oH₀ ep₀ cp₀
  obtain ⟨hp₁κ, hκH₁, hfixV₁, _, cH₁⟩ := OneExtendible.props oκ oH₁ ep₁ cp₁
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.2⟩
  obtain ⟨M₁, hM₁ω, hM₁⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH₁ ep₁ cp₁ eq κ hκH₁
  obtain ⟨M₂, hM₂ω, hM₂⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH₁ ep₁ cp₁ eq H₀ hH₀H₁
  obtain ⟨_, hNω, h1_N, h2_N⟩ := ord_bin_in_of_mem ord_omega hM₁ω hM₂ω
  let N := bin M₁ M₂
  let qN := selfLiftFixed κ q N
  let s := app p₁ qN
  have hs_κ : app s κ = κ := hM₁ N hNω h1_N
  have hs_H₀ : app s H₀ = H₀ := hM₂ N hNω h2_N
  obtain ⟨_, hcrit_in, hgood_all⟩ := selfLiftFixed_smallRowGood_and_crit cκ hωReg eq cqc hcκ
  obtain ⟨hqN_fun, hqN_good, hqN_crit, hcn_rs⟩ := hgood_all N hNω
  have hqN_cκ : app (iterOrdSeq q c) N ∈ κ := oκ.mem_trans hcrit_in hcn_rs
  obtain ⟨hs_fun, _, _, _, hs_lift⟩ :=
    pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa oκ oH₁ ep₁ cp₁ eq cqc hcκ hNω hs_κ
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH₁ : IsVModel (vRank (succ H₁)) := Or.inr ⟨H₁, cH₁, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hH₁M : H₁ ∈ vRank (succ H₁) := ord_mem_vRank oH₁.succ (self_mem_succ H₁)
  have hvκM : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hqN_M : qN ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hqN_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hx (hqN_fun.app hx)
  have hp_vκ : app p₁ (vRank κ) = vRank H₁ := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH₁ ep₁ hκM hvκM).mp
      ((isVRankM_iff hMκ oκ hκM hvκM).mpr rfl)
    rw [hp₁κ] at h1
    exact (isVRankM_iff hMH₁ oH₁ hH₁M (ep₁.1.app hvκM)).mp h1
  have hsrκM : smallRecord κ ∈ vRank (succ κ) := smallRecord_mem_vRank_succ cκ
  have hsrH₁M : smallRecord H₁ ∈ vRank (succ H₁) := smallRecord_mem_vRank_succ cH₁
  have hp_sr : app p₁ (smallRecord κ) = smallRecord H₁ := by
    have h1 := (UP.emb2 (UP.isSmallRecordM UT.last.old .last) hMκ hMH₁ ep₁ hκM hsrκM).mp
      ((isSmallRecordM_iff hMκ oκ hκM hsrκM hsrκM).mpr rfl)
    rw [hp₁κ] at h1
    exact (isSmallRecordM_iff hMH₁ oH₁ hH₁M (ep₁.1.app hsrκM) hsrH₁M).mp h1
  have hsGood : SmallRowGood H₁ (smallRecord H₁) s := by
    have h1 := (UP.emb3 (UP.smallRowGoodM UT.last.old.old UT.last.old .last)
      hMκ hMH₁ ep₁ hκM hsrκM hqN_M).mp
      ((smallRowGoodM_iff hMκ oκ hκM hsrκM hqN_M).mpr hqN_good)
    rw [hp₁κ, hp_sr] at h1
    exact (smallRowGoodM_iff hMH₁ oH₁ hH₁M hsrH₁M (ep₁.1.app hqN_M)).mp h1
  have hBasicH₁ : BasicHomMapM (vRank (succ H₁)) (vRank H₁) s := by
    have h1 := (UP.emb2 (p := fun M a b => BasicHomMapM M a b)
      (UP.basicHomMapM UT.last.old .last) hMκ hMH₁ ep₁ hvκM hqN_M).mp
      (selfLiftFixed_structural_hom cκ hωReg eq N hNω).2.1
    rwa [hp_vκ] at h1
  let LexHom163M : V → V → V → Prop := fun M V₀ f =>
    InternalPoolMapM M V₀ f ∧ LexPairStepMapM M V₀ f
  have dLexHom163M : UP IsVModel (Ctx.nil V).more.more (fun M idx => LexHom163M M idx.1.2 idx.2) :=
    .and (UP.internalPoolMapM UT.last.old .last) (UP.lexPairStepMapM UT.last.old .last)
  have hLexH₁ : LexHom163M (vRank (succ H₁)) (vRank H₁) s := by
    have h1 := (UP.emb2 dLexHom163M hMκ hMH₁ ep₁ hvκM hqN_M).mp
      (selfLiftFixed_lexPool_and_step_hom cκ hωReg eq N hNω)
    rwa [hp_vκ] at h1
  have hsub_MH₁ : ∀ {u : V}, u ∈ vRank H₁ → u ∈ vRank (succ H₁) :=
    fun {u} hu => vRank_mono_mem oH₁.succ (self_mem_succ H₁) u hu
  have hop_H₁ : ∀ {a b : V}, a ∈ vRank H₁ → b ∈ vRank H₁ → op a b ∈ vRank H₁ :=
    fun {a b} ha hb => vRank_limit_op oH₁ cH₁.omega_mem cH₁.limit ha hb
  have hκ_H₁ : κ ∈ vRank H₁ := ord_mem_vRank oH₁ hκH₁
  have hH₀_H₁ : H₀ ∈ vRank H₁ := ord_mem_vRank oH₁ hH₀H₁
  have hκB₁ : InBase (vRank (succ H₁)) κ := ⟨H₁, cH₁, .inr rfl, hκ_H₁⟩
  have hH₀B₁ : InBase (vRank (succ H₁)) H₀ := ⟨H₁, cH₁, .inr rfl, hH₀_H₁⟩
  have hW₀_H₁ : internalOneExtPool κ H₀ ∈ vRank H₁ :=
    internalOneExtPool_mem_vRank_of_in oκ oH₀ oH₁ cH₁ hκH₀ hH₀H₁
  have hpool_ne : internalOneExtPool κ H₀ ≠ ∅ :=
    neEmpty_of_mem (elemEmb_imp_internalOneExtWitness oκ oH₀ ep₀ cp₀).2
  -- 1. Base fixity `app s (internalOneExtPool κ H₀) = internalOneExtPool κ H₀`:
  have hs_W₀ : app s (internalOneExtPool κ H₀) = internalOneExtPool κ H₀ := by
    have hIn : IsInternalPoolM (vRank (succ H₁)) κ H₀ (internalOneExtPool κ H₀) :=
      (isInternalPoolM_iff hMH₁ hκB₁ hH₀B₁ (hsub_MH₁ hW₀_H₁)).mpr ⟨oκ, oH₀, cκ, cH₀, hκH₀, rfl⟩
    have hOut := hLexH₁.1 κ hκ_H₁ H₀ hH₀_H₁ (internalOneExtPool κ H₀) hW₀_H₁ hIn
      κ (hsub_MH₁ hκ_H₁) (hs_fun.op_mem.mpr ⟨hκ_H₁, hs_κ.symm⟩)
      H₀ (hsub_MH₁ hH₀_H₁) (hs_fun.op_mem.mpr ⟨hH₀_H₁, hs_H₀.symm⟩)
      (app s (internalOneExtPool κ H₀)) (hsub_MH₁ (hs_fun.app hW₀_H₁))
      (hs_fun.op_mem.mpr ⟨hW₀_H₁, rfl⟩)
    exact ((isInternalPoolM_iff hMH₁ hκB₁ hH₀B₁ (hsub_MH₁ (hs_fun.app hW₀_H₁))).mp hOut).2.2.2.2.2
  -- 2. `omega_induction` proving `app s (lexWitnessPool κ H₀ n) = ...` and `app s (lexSeed κ H₀ n) = ...`:
  have hs_tree : ∀ n, n ∈ omega V →
      app s (lexWitnessPool κ H₀ n) = lexWitnessPool κ H₀ n ∧
      app s (lexSeed κ H₀ n) = lexSeed κ H₀ n := by
    have dInd : D₁ (fun n =>
        app s (lexWitnessPool κ H₀ n) = lexWitnessPool κ H₀ n ∧
        app s (lexSeed κ H₀ n) = lexSeed κ H₀ n) := by
      unfold s qN selfLiftFixed qFixedCuts fixedCutIterTower iterOrdSeq lexWitnessPool lexSeed lexTree
      definable
    refine omega_induction _ dInd ?_ ?_
    · rw [lexWitnessPool_zero, lexSeed_zero]; exact ⟨hs_W₀, hs_κ⟩
    · intro n hn ⟨ihW, ihB⟩
      let Wn := lexWitnessPool κ H₀ n
      let bn := lexSeed κ H₀ n
      let Wn1 := lexWitnessPool κ H₀ (succ n)
      let bn1 := lexSeed κ H₀ (succ n)
      have hWn_H₁ : Wn ∈ vRank H₁ :=
        (vRank_limit_closed oH₁ cH₁.omega_mem cH₁.limit).2.2.2.2 hW₀_H₁ (lexWitnessPool_sub_zero n hn)
      have hbn_H₀ : bn ∈ H₀ := lexSeed_mem_H0 oH₀ hκH₀ hpool_ne n hn
      have hbn_H₁ : bn ∈ vRank H₁ := ord_mem_vRank oH₁ (oH₁.mem_trans hH₀H₁ hbn_H₀)
      have hWn1_H₁ : Wn1 ∈ vRank H₁ :=
        (vRank_limit_closed oH₁ cH₁.omega_mem cH₁.limit).2.2.2.2 hW₀_H₁
          (lexWitnessPool_sub_zero (succ n) (succ_mem_omega hn))
      have hbn1_H₁ : bn1 ∈ vRank H₁ :=
        ord_mem_vRank oH₁ (oH₁.mem_trans hH₀H₁
          (lexSeed_mem_H0 oH₀ hκH₀ hpool_ne (succ n) (succ_mem_omega hn)))
      have hpr_H₁ : op Wn bn ∈ vRank H₁ := hop_H₁ hWn_H₁ hbn_H₁
      have hnx_H₁ : op Wn1 bn1 ∈ vRank H₁ := hop_H₁ hWn1_H₁ hbn1_H₁
      have hs_pr : app s (op Wn bn) = op Wn bn :=
        hBasicH₁.2.1 Wn hWn_H₁ bn hbn_H₁ (op Wn bn) hpr_H₁ rfl
          Wn (hsub_MH₁ hWn_H₁) (hs_fun.op_mem.mpr ⟨hWn_H₁, ihW.symm⟩)
          bn (hsub_MH₁ hbn_H₁) (hs_fun.op_mem.mpr ⟨hbn_H₁, ihB.symm⟩)
          (app s (op Wn bn)) (hsub_MH₁ (hs_fun.app hpr_H₁)) (hs_fun.op_mem.mpr ⟨hpr_H₁, rfl⟩)
      have hs_nx : app s (op Wn1 bn1) = op (app s Wn1) (app s bn1) :=
        hBasicH₁.2.1 Wn1 hWn1_H₁ bn1 hbn1_H₁ (op Wn1 bn1) hnx_H₁ rfl
          (app s Wn1) (hsub_MH₁ (hs_fun.app hWn1_H₁)) (hs_fun.op_mem.mpr ⟨hWn1_H₁, rfl⟩)
          (app s bn1) (hsub_MH₁ (hs_fun.app hbn1_H₁)) (hs_fun.op_mem.mpr ⟨hbn1_H₁, rfl⟩)
          (app s (op Wn1 bn1)) (hsub_MH₁ (hs_fun.app hnx_H₁)) (hs_fun.op_mem.mpr ⟨hnx_H₁, rfl⟩)
      -- Verify `op Wn1 bn1` matches `LexPairStepTarget κ H₀ (op Wn bn)`:
      have heq_fn : ∀ p, p ∈ Wn →
          app (oneExtSeed κ p) (succ n) = app (kRank κ κ) (trace p κ bn) := by
        intro p hpWn
        have hw := (mem_internalOneExtPool.mp (lexWitnessPool_sub_zero n hn p hpWn)).2
        obtain ⟨_, _, hs_app, hb_step, _, _⟩ := internalOneExtWitness_seed_and_series_props hw
        have hbagr := lexWitnessPool_seed_agree n hn p hpWn n (self_mem_succ n)
        rw [hb_step n hn, hs_app n hn, hbagr]
      have hS_eq : repl Wn (fun p => app (oneExtSeed κ p) (succ n)) =
          repl Wn (fun p => app (kRank κ κ) (trace p κ bn)) := by
        have d1 : T₁ (fun p => app (oneExtSeed κ p) (succ n)) := by unfold oneExtSeed; definable
        have d2 : T₁ (fun p => app (kRank κ κ) (trace p κ bn)) := by definable
        apply ext; intro y; rw [mem_repl d1, mem_repl d2]
        exact ⟨fun ⟨p, hp, hy⟩ => ⟨p, hp, hy.trans (heq_fn p hp)⟩,
               fun ⟨p, hp, hy⟩ => ⟨p, hp, hy.trans (heq_fn p hp).symm⟩⟩
      have hbn1_eq : bn1 = first (repl Wn (fun p => app (kRank κ κ) (trace p κ bn))) := by
        change lexSeed κ H₀ (succ n) = _
        rw [lexSeed_succ hn, hS_eq]
      have hWn1_eq : Wn1 = sep Wn (fun p => app (kRank κ κ) (trace p κ bn) =
          first (repl Wn (fun p => app (kRank κ κ) (trace p κ bn)))) := by
        have d1 : D₁ (fun p => app (oneExtSeed κ p) (succ n) = bn1) := by unfold oneExtSeed; definable
        have d2 : D₁ (fun p => app (kRank κ κ) (trace p κ bn) =
            first (repl Wn (fun p => app (kRank κ κ) (trace p κ bn)))) := by definable
        change lexWitnessPool κ H₀ (succ n) = _
        rw [lexWitnessPool_succ hn]
        apply ext; intro p; rw [mem_sep d1, mem_sep d2, ← hbn1_eq]
        exact and_congr_right fun hp => by rw [heq_fn p hp]
      have hStepIn : IsLexPairStepM (vRank (succ H₁)) κ H₀ (op Wn bn) (op Wn1 bn1) :=
        (isLexPairStepM_iff hMH₁ hκB₁ hH₀B₁ (hsub_MH₁ hpr_H₁) (hsub_MH₁ hnx_H₁)).mpr
          ⟨oκ, oH₀, cκ, cH₀, hκH₀, Wn, bn, rfl, lexWitnessPool_sub_zero n hn,
           lexWitnessPool_nonempty oH₀ hpool_ne n hn, hbn_H₀, by rw [← hWn1_eq, ← hbn1_eq]⟩
      have hStepOut := hLexH₁.2 κ hκ_H₁ H₀ hH₀_H₁ (op Wn bn) hpr_H₁ (op Wn1 bn1) hnx_H₁ hStepIn
        κ (hsub_MH₁ hκ_H₁) (hs_fun.op_mem.mpr ⟨hκ_H₁, hs_κ.symm⟩)
        H₀ (hsub_MH₁ hH₀_H₁) (hs_fun.op_mem.mpr ⟨hH₀_H₁, hs_H₀.symm⟩)
        (op Wn bn) (hsub_MH₁ hpr_H₁) (hs_fun.op_mem.mpr ⟨hpr_H₁, hs_pr.symm⟩)
        (app s (op Wn1 bn1)) (hsub_MH₁ (hs_fun.app hnx_H₁)) (hs_fun.op_mem.mpr ⟨hnx_H₁, rfl⟩)
      obtain ⟨_, _, _, _, _, Wn', bn', hpr', _, _, _, hnx_eq⟩ :=
        (isLexPairStepM_iff hMH₁ hκB₁ hH₀B₁ (hsub_MH₁ hpr_H₁)
          (hsub_MH₁ (hs_fun.app hnx_H₁))).mp hStepOut
      obtain ⟨rfl, rfl⟩ := op_inj hpr'
      rw [hs_nx, ← hWn1_eq, ← hbn1_eq] at hnx_eq
      exact op_inj hnx_eq
  -- 3. Pointwise `KW` fixity (`fixed_of_rank_eq`) & move-avoidance (`flipSet_symDiff_eq_movedSet_selfLiftFixed`):
  obtain ⟨hsTests, _⟩ := hsGood.2.2 cH₁ κ hκH₁ hs_κ
  obtain ⟨hsKW, _⟩ := hsTests cκ.thin
  have hDom_κ : ∀ W, W ⊆ κ → W ∈ vRank (succ κ) :=
    fun W hW => (mem_vRank_succ_iff oκ).mpr fun u hu => ord_mem_vRank oκ (hW u hu)
  have hpw : ∀ n, n ∈ omega V → ∀ p, p ∈ lexWitnessPool κ H₀ (succ n) → ∀ i, i ∈ succ n →
      app s (app (oneExtSeries κ p) i) = app (oneExtSeries κ p) i ∧
      movedSet qN κ ∉ app (oneExtSeries κ p) i := by
    intro n hn p hp i hi
    have hiω : i ∈ omega V := ord_omega.mem_trans (succ_mem_omega hn) hi
    have hw : InternalOneExtWitness κ H₀ p :=
      (mem_internalOneExtPool.mp
        (lexWitnessPool_sub_zero (succ n) (succ_mem_omega hn) p hp)).2
    obtain ⟨_, _, _, hb_step, hs_each, _⟩ := internalOneExtWitness_seed_and_series_props hw
    let D := app (oneExtSeries κ p) i
    have hD_kw : D ∈ KW κ κ := hs_each i hiω
    have hsi_in : succ i ∈ succ (succ n) := by
      rcases mem_succ.mp hi with hlt | rfl
      · have h1 : succ i ⊆ succ n := fun z hz => by
          rcases mem_succ.mp hz with hzi | rfl
          · exact mem_succ.mpr (.inl ((ord_of_mem_omega hn).mem_trans hlt hzi))
          · exact mem_succ.mpr (.inl hlt)
        rcases ((ord_of_mem_omega (succ_mem_omega hiω)).subset_iff
          (ord_of_mem_omega (succ_mem_omega hn))).mp h1 with h2 | heq
        · exact mem_succ.mpr (.inl h2)
        · rw [heq]; exact self_mem_succ _
      · exact self_mem_succ _
    have hseed_eq : app (oneExtSeed κ p) (succ i) = lexSeed κ H₀ (succ i) :=
      lexWitnessPool_seed_agree (succ n) (succ_mem_omega hn) p hp (succ i) hsi_in
    obtain ⟨hml, hsD_kw, hkr_comm⟩ := hsKW D hD_kw
    have hrk_eq : app (kRank κ κ) (app s D) = app (kRank κ κ) D := by
      rw [← hkr_comm, ← hb_step i hiω, hseed_eq]
      exact (hs_tree (succ i) (succ_mem_omega hiω)).2
    have hs_D : app s D = D := fixed_of_rank_eq oκ (cκ.thin.kwf oκ) hml hD_kw hsD_kw hrk_eq
    refine ⟨hs_D, ?_⟩
    -- Derive `movedSet qN κ ∉ D` via `flipSet_symDiff_eq_movedSet_selfLiftFixed`:
    have huD : Ultra κ D := ultra_of_mem_KW hD_kw
    have hD_sub : D ⊆ pow κ := mem_pow.mp (KW_sub κ κ D hD_kw)
    have hD_H₁ : D ∈ vRank H₁ :=
      vRank_mono_mem oH₁ (cH₁.limit _ (cH₁.limit κ hκH₁)) D
        ((mem_vRank_succ_iff oκ.succ).mpr fun W hW => hDom_κ W (mem_pow.mp (hD_sub W hW)))
    have hpresZ : ∀ Z, Z ⊆ κ → (Z ∈ D ↔ liftFun κ qN Z ∈ D) := by
      intro Z hZ
      have hZ_H₁ : Z ∈ vRank H₁ := vRank_mono_mem oH₁ (cH₁.limit κ hκH₁) Z (hDom_κ Z hZ)
      have h1 := hBasicH₁.2.2 Z hZ_H₁ D hD_H₁
        (app s Z) (hsub_MH₁ (hs_fun.app hZ_H₁)) (hs_fun.op_mem.mpr ⟨hZ_H₁, rfl⟩)
        D (hsub_MH₁ hD_H₁) (hs_fun.op_mem.mpr ⟨hD_H₁, hs_D.symm⟩)
      rwa [hs_lift Z hZ] at h1
    let A := flipSet κ qN
    let B := liftFun κ qN A
    have hA_sub : A ⊆ κ := flipSet_sub κ qN
    obtain ⟨hB_sub, hsym_eq⟩ := flipSet_symDiff_eq_movedSet_selfLiftFixed cκ hωReg eq cqc hcκ hNω
    have hsym_sub : symDiff A B ⊆ κ := fun z hz => by
      rcases mem_bin.mp hz with h1 | h2
      · exact hA_sub z (mem_diff.mp h1).1
      · exact hB_sub z (mem_diff.mp h2).1
    intro hmv_in_D
    rw [← hsym_eq] at hmv_in_D
    by_cases hAD : A ∈ D
    · have hBD : B ∈ D := (hpresZ A hA_sub).mp hAD
      have hcapD : cap A B ∈ D := (huD.cap_iff hA_sub hB_sub).mpr ⟨hAD, hBD⟩
      have hdisj : cap (symDiff A B) (cap A B) = ∅ := ext fun z =>
        ⟨fun hz => by
          obtain ⟨hsym, hcap⟩ := mem_cap.mp hz
          obtain ⟨hzA, hzB⟩ := mem_cap.mp hcap
          rcases mem_bin.mp hsym with h1 | h2
          · exact ((mem_diff.mp h1).2 hzB).elim
          · exact ((mem_diff.mp h2).2 hzA).elim,
         fun hz => (not_mem_empty z hz).elim⟩
      have hcap_sub : cap A B ⊆ κ := fun z hz => hA_sub z (mem_cap.mp hz).1
      have hempD : (∅ : V) ∈ D := hdisj ▸ (huD.cap_iff hsym_sub hcap_sub).mpr ⟨hmv_in_D, hcapD⟩
      exact empty_not_mem_ultra huD hempD
    · have hBD : B ∉ D := fun h => hAD ((hpresZ A hA_sub).mpr h)
      have hdAD : diff κ A ∈ D := (huD.diff_iff hA_sub).mpr hAD
      have hdBD : diff κ B ∈ D := (huD.diff_iff hB_sub).mpr hBD
      have hdA_sub : diff κ A ⊆ κ := fun _ hz => (mem_diff.mp hz).1
      have hdB_sub : diff κ B ⊆ κ := fun _ hz => (mem_diff.mp hz).1
      have hcapD : cap (diff κ A) (diff κ B) ∈ D := (huD.cap_iff hdA_sub hdB_sub).mpr ⟨hdAD, hdBD⟩
      have hdisj : cap (symDiff A B) (cap (diff κ A) (diff κ B)) = ∅ := ext fun z =>
        ⟨fun hz => by
          obtain ⟨hsym, hcap⟩ := mem_cap.mp hz
          obtain ⟨hzdA, hzdB⟩ := mem_cap.mp hcap
          rcases mem_bin.mp hsym with h1 | h2
          · exact ((mem_diff.mp hzdA).2 (mem_diff.mp h1).1).elim
          · exact ((mem_diff.mp hzdB).2 (mem_diff.mp h2).1).elim,
         fun hz => (not_mem_empty z hz).elim⟩
      have hcap_sub : cap (diff κ A) (diff κ B) ⊆ κ := fun z hz => hdA_sub z (mem_cap.mp hz).1
      have hempD : (∅ : V) ∈ D := hdisj ▸ (huD.cap_iff hsym_sub hcap_sub).mpr ⟨hmv_in_D, hcapD⟩
      exact empty_not_mem_ultra huD hempD
  exact ⟨N, hNω, hqN_fun, hqN_good, hqN_crit, hqN_cκ, hs_fun, hsGood, hs_κ, hs_H₀, hs_tree, hpw⟩

/-- **Conditional Core Helper:** Empty-intersection & non-stabilization given a passing `qN`. -/
theorem lexWitnessPool_inter_empty_of_pass {κ H₀ q c N : V}
    (oκ : Ord κ) (oH₀ : Ord H₀)
    (hpool_ne : internalOneExtPool κ H₀ ≠ ∅)
    (hqN_fun : IsFun (selfLiftFixed κ q N) (vRank κ) (vRank κ))
    (hqN_good : SmallRowGood κ (smallRecord κ) (selfLiftFixed κ q N))
    (hqN_crit : CriticalAt (selfLiftFixed κ q N) (app (iterOrdSeq q c) N))
    (hqN_cκ : app (iterOrdSeq q c) N ∈ κ)
    (hpass_step : ∀ n, n ∈ omega V → ∀ p, p ∈ lexWitnessPool κ H₀ (succ n) →
      movedSet (selfLiftFixed κ q N) κ ∉ app (oneExtSeries κ p) n) :
    (∀ n, n ∈ omega V → lexWitnessPool κ H₀ n ≠ ∅) ∧
    (¬ ∃ p, ∀ n, n ∈ omega V → p ∈ lexWitnessPool κ H₀ n) ∧
    (¬ ∃ p, ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p ∧ CriticalAt p κ ∧
      ∀ n, n ∈ omega V → app (oneExtSeed κ p) n = lexSeed κ H₀ n) ∧
    (∀ n, n ∈ omega V → ¬ ∀ m, m ∈ omega V → n ∈ m →
      lexWitnessPool κ H₀ n ⊆ lexWitnessPool κ H₀ m) := by
  have hne_all : ∀ n, n ∈ omega V → lexWitnessPool κ H₀ n ≠ ∅ :=
    lexWitnessPool_nonempty oH₀ hpool_ne
  have hinter : ¬ ∃ p, ∀ n, n ∈ omega V → p ∈ lexWitnessPool κ H₀ n := by
    rintro ⟨p, hp⟩
    have hp0 : p ∈ internalOneExtPool κ H₀ := by
      have := hp ∅ empty_mem_omega; rwa [lexWitnessPool_zero] at this
    have hw : InternalOneExtWitness κ H₀ p := (mem_internalOneExtPool.mp hp0).2
    have hpass : Pass κ (oneExtSeries κ p) (selfLiftFixed κ q N) :=
      fun n hn => hpass_step n hn p (hp (succ n) (succ_mem_omega hn))
    have hmv_ne : smallRowMoves κ (smallRecord κ) (oneExtSeries κ p) ≠ ∅ :=
      neEmpty_of_mem (mem_smallRowMoves.mpr
        ⟨hqN_cκ, selfLiftFixed κ q N, mem_funcs.mpr hqN_fun, hqN_good, hpass, hqN_crit.2.1⟩)
    exact hmv_ne (internalOneExtWitness_smallRowMoves_empty hw)
  have hno_emb : ¬ ∃ p, ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p ∧ CriticalAt p κ ∧
      ∀ n, n ∈ omega V → app (oneExtSeed κ p) n = lexSeed κ H₀ n := by
    rintro ⟨p, ep, cp, hseed⟩
    apply hinter
    refine ⟨p, omega_induction (fun n => p ∈ lexWitnessPool κ H₀ n)
      (by unfold lexWitnessPool lexTree; definable) ?_ ?_⟩
    · rw [lexWitnessPool_zero]; exact (elemEmb_imp_internalOneExtWitness oκ oH₀ ep cp).2
    · intro n hn ih
      rw [lexWitnessPool_succ hn, mem_sep (by unfold oneExtSeed; definable)]
      exact ⟨ih, hseed (succ n) (succ_mem_omega hn)⟩
  have hno_stab : ∀ n, n ∈ omega V → ¬ ∀ m, m ∈ omega V → n ∈ m →
      lexWitnessPool κ H₀ n ⊆ lexWitnessPool κ H₀ m := by
    intro n hn hstab
    obtain ⟨p, hp⟩ := ex_mem_of_ne_empty (hne_all n hn)
    have hmono : ∀ a, a ∈ omega V → ∀ b, b ∈ omega V → a ⊆ b →
        lexWitnessPool κ H₀ b ⊆ lexWitnessPool κ H₀ a := by
      intro a ha
      apply omega_induction (fun b => a ⊆ b → lexWitnessPool κ H₀ b ⊆ lexWitnessPool κ H₀ a)
        (by unfold lexWitnessPool lexTree; definable)
      · intro hsub
        have ha0 : a = ∅ := ext fun x =>
          ⟨fun hx => (not_mem_empty x (hsub x hx)).elim, fun hx => (not_mem_empty x hx).elim⟩
        rw [ha0]; exact fun _ h => h
      · intro b hb ih hsub x hx
        rcases (ord_of_mem_omega ha).trichotomy (ord_of_mem_omega hb) with hab | rfl | hba
        · exact ih (fun z hz => (ord_of_mem_omega hb).mem_trans hab hz) x (lexWitnessPool_sub_succ hb x hx)
        · exact lexWitnessPool_sub_succ hb x hx
        · have ha_eq : a = succ b := ext fun z =>
            ⟨fun hz => hsub z hz, fun hz => by
              rcases mem_succ.mp hz with hzb | rfl
              · exact (ord_of_mem_omega ha).mem_trans hba hzb
              · exact hba⟩
          rw [ha_eq]; exact hx
    have hall : ∀ k, k ∈ omega V → p ∈ lexWitnessPool κ H₀ k := fun k hk => by
      rcases (ord_of_mem_omega hn).trichotomy (ord_of_mem_omega hk) with hlt | rfl | hgt
      · exact hstab k hk hlt p hp
      · exact hp
      · exact hmono k hk n hn (fun x hx => (ord_of_mem_omega hn).mem_trans hgt hx) p hp
    exact hinter ⟨p, hall⟩
  exact ⟨hne_all, hinter, hno_emb, hno_stab⟩

/-- **Main Pure-`ZF` Theorem 1 (`twoTargetOneExtendible_i3_lexWitnessPool_inter_empty`):**
    100% Unconditional End-to-End First-Order `ZF` Empty-Intersection Branch Theorem!
    Given ANY two 1-extendible witnesses `(κ, H₀, p₀)` and `(κ, H₁, p₁)` with `H₀ ∈ H₁` and
    **one** elementary embedding `q : V_κ ≺ V_κ` with `crit(q) = c ∈ κ` (**zero Choice**,
    **zero `TR(κ)` subset parameter!**):
    1. `∀ n ∈ ω^V, lexWitnessPool κ H₀ n ≠ ∅` (every finite lexicographic prefix is attained),
    2. `¬ ∃ p, ∀ n ∈ ω^V, p ∈ lexWitnessPool κ H₀ n` (`⋂_n W_n = ∅`),
    3. `¬ ∃ p, ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p ∧ CriticalAt p κ ∧ ∀ n ∈ ω^V, app (oneExtSeed κ p) n = lexSeed κ H₀ n`,
    4. `∀ n ∈ ω^V, ¬ ∀ m ∈ ω^V, n ∈ m → lexWitnessPool κ H₀ n ⊆ lexWitnessPool κ H₀ m` (strictly infinite branching / zero finite stabilization). -/
theorem twoTargetOneExtendible_i3_lexWitnessPool_inter_empty
    {κ H₀ p₀ H₁ p₁ q c : V}
    (oκ : Ord κ) (oH₀ : Ord H₀) (oH₁ : Ord H₁) (hH₀H₁ : H₀ ∈ H₁)
    (ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀) (cp₀ : CriticalAt p₀ κ)
    (ep₁ : ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁) (cp₁ : CriticalAt p₁ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    (∀ n, n ∈ omega V → lexWitnessPool κ H₀ n ≠ ∅) ∧
    (¬ ∃ p, ∀ n, n ∈ omega V → p ∈ lexWitnessPool κ H₀ n) ∧
    (¬ ∃ p, ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p ∧ CriticalAt p κ ∧
      ∀ n, n ∈ omega V → app (oneExtSeed κ p) n = lexSeed κ H₀ n) ∧
    (∀ n, n ∈ omega V → ¬ ∀ m, m ∈ omega V → n ∈ m →
      lexWitnessPool κ H₀ n ⊆ lexWitnessPool κ H₀ m) := by
  have hpool_ne : internalOneExtPool κ H₀ ≠ ∅ :=
    neEmpty_of_mem (elemEmb_imp_internalOneExtWitness oκ oH₀ ep₀ cp₀).2
  obtain ⟨N, _, hqN_fun, hqN_good, hqN_crit, hqN_cκ, _, _, _, _, _, hpw⟩ :=
    twoTargetOneExtendible_i3_uniform_lexTree_stabilizer
      oκ oH₀ oH₁ hH₀H₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ
  exact lexWitnessPool_inter_empty_of_pass oκ oH₀ hpool_ne hqN_fun hqN_good hqN_crit hqN_cκ
    (fun n hn p hp => (hpw n hn p hp n (self_mem_succ n)).2)

/-- **Main `ZF + DC_ω` Theorem 2 (`twoTargetOneExtendible_i3_dcOmega_exists_sFixed_passing_kw_list`):**
    100% Unconditional End-to-End `ZF + DC_ω` Cross-Witness `s`-Fixed Passing `KW`-Sequence Theorem!
    Under `DependentChoiceOmega V`, given `(κ, H₀, p₀)` and `(κ, H₁, p₁)` with `H₀ ∈ H₁` and one
    `q : V_κ ≺ V_κ` with `crit(q) = c ∈ κ`, there exist `N ∈ ω^V` and `u` (`ListAt κ u`) such that
    for `q_N := selfLiftFixed κ q N` and `s := app p₁ q_N`:
    1. `∀ n ∈ ω^V, app u n ∈ KW κ κ`,
    2. `∀ n ∈ ω^V, app s (app u n) = app u n` AND **`app s u = u`**,
    3. **`Pass κ u q_N`** AND `smallRowMoves κ (smallRecord κ) u ≠ ∅`,
    4. **`app q_N (first (smallRowMoves κ (smallRecord κ) u)) = first (smallRowMoves κ (smallRecord κ) u)`**
       (`first (smallRowMoves κ (smallRecord κ) u) ∈ app (iterOrdSeq q c) N`, strictly below `crit(q_N)`!). -/
theorem twoTargetOneExtendible_i3_dcOmega_exists_sFixed_passing_kw_list
    {κ H₀ p₀ H₁ p₁ q c : V}
    (hDC : DependentChoiceOmega V)
    (oκ : Ord κ) (oH₀ : Ord H₀) (oH₁ : Ord H₁) (hH₀H₁ : H₀ ∈ H₁)
    (ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀) (cp₀ : CriticalAt p₀ κ)
    (ep₁ : ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁) (cp₁ : CriticalAt p₁ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ N u,
      N ∈ omega V ∧
      let qN := selfLiftFixed κ q N
      let s := app p₁ qN
      ListAt κ u ∧
      (∀ n, n ∈ omega V → app u n ∈ KW κ κ) ∧
      (∀ n, n ∈ omega V → app s (app u n) = app u n) ∧
      app s u = u ∧
      Pass κ u qN ∧
      smallRowMoves κ (smallRecord κ) u ≠ ∅ ∧
      app qN (first (smallRowMoves κ (smallRecord κ) u)) =
        first (smallRowMoves κ (smallRecord κ) u) := by
  obtain ⟨_, hκH₁, _, cκ, cH₁⟩ := OneExtendible.props oκ oH₁ ep₁ cp₁
  have hpool_ne : internalOneExtPool κ H₀ ≠ ∅ :=
    neEmpty_of_mem (elemEmb_imp_internalOneExtWitness oκ oH₀ ep₀ cp₀).2
  obtain ⟨N, hNω, hqN_fun, hqN_good, hqN_crit, hqN_cκ, _, hsGood, hs_κ, _, _, hpw⟩ :=
    twoTargetOneExtendible_i3_uniform_lexTree_stabilizer
      oκ oH₀ oH₁ hH₀H₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ
  let qN := selfLiftFixed κ q N
  let s := app p₁ qN
  have hne_all : ∀ n, n ∈ omega V → lexWitnessPool κ H₀ n ≠ ∅ :=
    lexWitnessPool_nonempty oH₀ hpool_ne
  let R := sep (pow (pow (bin (omega V) (KW κ κ))))
    (fun z => ∃ n, n ∈ omega V ∧ ∃ p, p ∈ lexWitnessPool κ H₀ (succ n) ∧
      z = op n (app (oneExtSeries κ p) n))
  have dR : D₁ (fun z => ∃ n, n ∈ omega V ∧ ∃ p, p ∈ lexWitnessPool κ H₀ (succ n) ∧
      z = op n (app (oneExtSeries κ p) n)) := by
    unfold lexWitnessPool lexTree oneExtSeries oneExtSeed; definable
  have htot : ∀ n, n ∈ omega V → ∃ x, x ∈ KW κ κ ∧ op n x ∈ R := by
    intro n hn
    obtain ⟨p, hp⟩ := ex_mem_of_ne_empty (hne_all (succ n) (succ_mem_omega hn))
    have hp0 := lexWitnessPool_sub_zero (succ n) (succ_mem_omega hn) p hp
    have hw := (mem_internalOneExtPool.mp hp0).2
    have hkw := (internalOneExtWitness_seed_and_series_props hw).2.2.2.2.1 n hn
    exact ⟨app (oneExtSeries κ p) n, hkw,
      (mem_sep dR).mpr ⟨op_mem_pow (mem_bin.mpr (.inl hn)) (mem_bin.mpr (.inr hkw)), n, hn, p, hp, rfl⟩⟩
  obtain ⟨u, hu_fun, hu_R⟩ := dcOmega_imp_countableChoiceOn hDC (KW κ κ) R htot
  have hu_list : ListAt κ u := ⟨hu_fun.1, fun n hn => KW_sub κ κ _ (hu_fun.app hn)⟩
  have hu_props : ∀ n, n ∈ omega V →
      app s (app u n) = app u n ∧ movedSet qN κ ∉ app u n := by
    intro n hn
    obtain ⟨_, _, _, p, hp, heq⟩ := (mem_sep dR).mp (hu_R n hn)
    obtain ⟨rfl, hu_eq⟩ := op_inj heq
    rw [hu_eq]
    exact hpw n hn p hp n (self_mem_succ n)
  have hu_pass : Pass κ u qN := fun n hn => (hu_props n hn).2
  have hmv_ne : smallRowMoves κ (smallRecord κ) u ≠ ∅ :=
    neEmpty_of_mem (mem_smallRowMoves.mpr
      ⟨hqN_cκ, qN, mem_funcs.mpr hqN_fun, hqN_good, hu_pass, hqN_crit.2.1⟩)
  obtain ⟨hsTests, hsResp⟩ := hsGood.2.2 cH₁ κ hκH₁ hs_κ
  have hs_u : app s u = u := (hsTests cκ.thin).2 u hu_list (fun n hn => (hu_props n hn).1)
  let x := first (smallRowMoves κ (smallRecord κ) u)
  have hx_mem : x ∈ smallRowMoves κ (smallRecord κ) u :=
    first_mem oκ (fun _ h => (mem_smallRowMoves.mp h).1) hmv_ne
  have hxκ : x ∈ κ := (mem_smallRowMoves.mp hx_mem).1
  have hop_row : op κ (smallMakeRow κ (smallRecord H₁)) ∈ smallRecord H₁ :=
    (op_mem_smallRecord oH₁).mpr ⟨hκH₁, rfl⟩
  have hrow_eq : smallMakeRow κ (smallRecord H₁) = smallMakeRow κ (smallRecord κ) := by
    refine smallMakeRow_agree fun k hk R' => ?_
    have hkH₁ := oH₁.mem_trans hκH₁ hk
    rw [op_mem_smallRecord oH₁, op_mem_smallRecord oκ]
    have hagr := smallRecord_agree oH₁ oκ k hkH₁ hk
    rw [smallRecord_eq oH₁ hkH₁, smallRecord_eq oκ hk] at hagr
    rw [hagr]
    exact ⟨fun ⟨_, e⟩ => ⟨hk, e⟩, fun ⟨_, e⟩ => ⟨hkH₁, e⟩⟩
  have hop_x : op u x ∈ smallMakeRow κ (smallRecord H₁) := by
    rw [hrow_eq]
    have hfunR := smallMakeRow_isFun (h := κ) (G := smallRecord κ) oκ
    refine hfunR.op_mem.mpr ⟨mem_funcs.mpr hu_list, ?_⟩
    have df : T₁ (fun w => ifSet (smallRowMoves κ (smallRecord κ) w ≠ ∅)
        (first (smallRowMoves κ (smallRecord κ) w)) κ) := by definable
    rw [smallMakeRow, app_graph df (mem_funcs.mpr hu_list), ifSet_pos hmv_ne]
  have hs_x : app s x = x := hsResp u hu_list hs_u _ hop_row x hop_x hxκ
  obtain ⟨_, _, _, hagree_Vκ, _⟩ :=
    pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa oκ oH₁ ep₁ cp₁ eq cqc hcκ hNω hs_κ
  have hqN_x : app qN x = x := (hagree_Vκ x (ord_mem_vRank oκ hxκ)).symm.trans hs_x
  exact ⟨N, u, hNω, hu_list, fun n hn => hu_fun.app hn, fun n hn => (hu_props n hn).1,
    hs_u, hu_pass, hmv_ne, hqN_x⟩

end OneExtendibleLexSeedEmptyIntersection
end

/-! ## Section 5: End-to-End First-Order `ModelsZFAxioms` Lifts -/

theorem ModelsZFAxioms.arbHighOneExtendible_imp_twoTargetOneExtendible
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {κ : V}, ArbHighOneExtendible κ → TwoTargetOneExtendible κ := by
  letI := m.modelsZF.interface
  intro κ h
  exact _root_.Bk.arbHighOneExtendible_imp_twoTargetOneExtendible h

theorem ModelsZFAxioms.internalOneExtWitness_smallRowMoves_empty
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {κ H₀ p : V}, InternalOneExtWitness κ H₀ p →
      smallRowMoves κ (smallRecord κ) (oneExtSeries κ p) = ∅ := by
  letI := m.modelsZF.interface
  intro κ H₀ p hw
  exact _root_.Bk.internalOneExtWitness_smallRowMoves_empty hw

theorem ModelsZFAxioms.twoTargetOneExtendible_i3_lexWitnessPool_inter_empty
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {κ H₀ p₀ H₁ p₁ q c : V},
      Ord κ → Ord H₀ → Ord H₁ → H₀ ∈ H₁ →
      ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀ → CriticalAt p₀ κ →
      ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁ → CriticalAt p₁ κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      (∀ n, n ∈ omega V → lexWitnessPool κ H₀ n ≠ ∅) ∧
      (¬ ∃ p, ∀ n, n ∈ omega V → p ∈ lexWitnessPool κ H₀ n) ∧
      (¬ ∃ p, ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p ∧ CriticalAt p κ ∧
        ∀ n, n ∈ omega V → app (oneExtSeed κ p) n = lexSeed κ H₀ n) ∧
      (∀ n, n ∈ omega V → ¬ ∀ m, m ∈ omega V → n ∈ m →
        lexWitnessPool κ H₀ n ⊆ lexWitnessPool κ H₀ m) := by
  letI := m.modelsZF.interface
  intro κ H₀ p₀ H₁ p₁ q c oκ oH₀ oH₁ hH₀H₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ
  exact _root_.Bk.twoTargetOneExtendible_i3_lexWitnessPool_inter_empty
    oκ oH₀ oH₁ hH₀H₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ

theorem ModelsZFAxioms.twoTargetOneExtendible_i3_dcOmega_exists_sFixed_passing_kw_list
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    DependentChoiceOmega V →
    ∀ {κ H₀ p₀ H₁ p₁ q c : V},
      Ord κ → Ord H₀ → Ord H₁ → H₀ ∈ H₁ →
      ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀ → CriticalAt p₀ κ →
      ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁ → CriticalAt p₁ κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ N u,
        N ∈ omega V ∧
        let qN := selfLiftFixed κ q N
        let s := app p₁ qN
        ListAt κ u ∧
        (∀ n, n ∈ omega V → app u n ∈ KW κ κ) ∧
        (∀ n, n ∈ omega V → app s (app u n) = app u n) ∧
        app s u = u ∧
        Pass κ u qN ∧
        smallRowMoves κ (smallRecord κ) u ≠ ∅ ∧
        app qN (first (smallRowMoves κ (smallRecord κ) u)) =
          first (smallRowMoves κ (smallRecord κ) u) := by
  letI := m.modelsZF.interface
  intro hDC κ H₀ p₀ H₁ p₁ q c oκ oH₀ oH₁ hH₀H₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ
  exact _root_.Bk.twoTargetOneExtendible_i3_dcOmega_exists_sFixed_passing_kw_list
    hDC oκ oH₀ oH₁ hH₀H₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ

end Bk
