import OneExtendibleHODVkPlusOneCliff

/-!
# End-to-End First-Order `ZF` Cross-Witness `p₁`/`p₀` Audit Repair, `selfLiftFixed` Flip-Set Partition, Rank-`V_{κ+5}` Non-`OD` Localization, & Global `V ≠ HOD(V_{κ+1})` Reflection Cliff (`Wave 51 Gen-158`, `v2.53.0-gen158`, `LW-482`..`LW-484`)

16th `extendible_cliff/` End-to-End First-Order `ZF` Module (`OneExtendibleGlobalHODReflectionCliff.lean`) —
91st Adversarial Structural Audit (`LW-483`). All theorems hold over arbitrary first-order models
`[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless `ZF` (**zero `AC`, zero `DC`**).

## Audit Finding & Main Theorems
1. **91st Audit (`LW-483`) — Cross-Witness Gap in Baseline `one_extendible_totally_reinhardt_boundaries.md` Line 70 & Dual Repair**:
   - Reflecting only `oneExtSeed κ p₀` via a second witness `p₁ : V_{κ+1} ≺ V_{H₁+1}` produces
     `s := app p₁ (selfLiftFixed κ q N)` fixing `b_i(p₀)`, which yields `movedSet q_N κ ∉ trace p₁ κ b_i(p₀)`
     rather than `movedSet q_N κ ∉ trace p₀ κ b_i(p₀)` (`Wave51Gen158T2.cross_witness_trace_divergence`).
   - We formalize **both** exact choiceless first-order `ZF` repairs:
     - **Repair 1 (Series Reflection & Rank-`V_{κ+5}` Localization)**: `oneExtSeries κ p₀ ∈ V_{κ+5}`
       (independent of `H₀`!). Fixing `oneExtSeries κ p₀` and `κ` under `s := app p₁ q_N` fixes every
       `D_i = app (oneExtSeries κ p₀) i`, and combining `app s Z = liftFun κ q_N Z` (`Z ⊆ κ`) with
       `flipSet_symDiff_eq_movedSet_selfLiftFixed` forces `Pass κ (oneExtSeries κ p₀) q_N`, colliding
       with `no_1extendible_singleSeq_pass` (`⊢ False`).
     - **Repair 2 (Direct Witness `p₀` Reflection)**: Fixing `p₀` itself (`app s p₀ = p₀`), `κ`, and
       `succ (succ H₀)` under `s := app p₁ q_N` transfers `IsTraceIn` (`TraceInMapM`) and `kRank κ κ`
       commutation (`SmallRowGood H₁ (smallRecord H₁) s` / `SmallTests κ s`) by `omega_induction` to fix
       **every** seed `b_i(p₀)` and **every** ultrafilter `D_i(p₀)`, again forcing
       `Pass κ (oneExtSeries κ p₀) q_N` (`⊢ False`).
2. **`flipSet_symDiff_eq_movedSet_selfLiftFixed`**:
   Extends `flipSet_symDiff_eq_movedSet` from `Elementary (vRank κ) q` to every `q`-fixed-cut glued
   endomorphism `q_N := selfLiftFixed κ q N` (`N ∈ omega V`):
   `symDiff (flipSet κ q_N) (liftFun κ q_N (flipSet κ q_N)) = movedSet q_N κ`.
3. **`pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa`**:
   Proves with **zero** extra continuity assumption that whenever `s := app p₁ (selfLiftFixed κ q N)`
   satisfies `app s κ = κ`, `∀ x ∈ vRank κ, app s x = app q_N x` and
   **`∀ Z ⊆ κ, app s Z = liftFun κ q_N Z`**.
4. **`no_arbHigh_1extendible_trAmenable_series_OD_vRankSucc`,
   `no_arbHigh_1extendible_trAmenable_witness_OD_vRankSucc`, &
   `arbHigh_1extendible_trAmenable_exists_non_OD_in_vRank_succ5`**:
   Refutes global `V = HOD(V_{κ+1})` (and `V = L(V_{κ+1})`) under
   `ArbHighOneExtendible κ ∧ FirstOrderTRAmenable κ` already inside **`V_{κ+5}`** (`⊢ False`,
   zero `AC`, zero `DC`).
-/

set_option autoImplicit false

namespace Bk

noncomputable section

variable {V : Type} [ZF V]

private theorem isVM_tr158 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem ord_bin_of_ord158 {a b : V} (oa : Ord a) (ob : Ord b) : Ord (bin a b) := by
  rcases oa.trichotomy ob with hlt | rfl | hgt
  · have heq : bin a b = b := ext fun z =>
      ⟨fun h => by rcases mem_bin.mp h with ha | hb; exact ob.mem_trans hlt ha; exact hb,
       fun hb => mem_bin.mpr (.inr hb)⟩
    rw [heq]; exact ob
  · have heq : bin a a = a := ext fun z =>
      ⟨fun h => by rcases mem_bin.mp h with ha | ha <;> exact ha,
       fun ha => mem_bin.mpr (.inl ha)⟩
    rw [heq]; exact oa
  · have heq : bin a b = a := ext fun z =>
      ⟨fun h => by rcases mem_bin.mp h with ha | hb; exact ha; exact oa.mem_trans hgt hb,
       fun ha => mem_bin.mpr (.inl ha)⟩
    rw [heq]; exact oa

/-! ## 1. `ArbHighOneExtendible`, `UP.emb5`, `SubCapHomMapM`, `IsTraceIn`, & `TraceInMapM` -/

/-- Arbitrarily-high 1-extendibility of `κ`: for every ordinal `τ`, there exist `H > τ` (`τ ∈ H`)
    and `p : V_{κ+1} ≺ V_{H+1}` with `CriticalAt p κ`. -/
def ArbHighOneExtendible (κ : V) : Prop :=
  Ord κ ∧ ∀ τ, Ord τ → ∃ H p, Ord H ∧ τ ∈ H ∧
    ElemEmb (vRank (succ κ)) (vRank (succ H)) p ∧ CriticalAt p κ

theorem arbHighOneExtendible_imp_oneExtendible {κ : V}
    (h : ArbHighOneExtendible κ) : OneExtendible κ := by
  obtain ⟨H, p, oH, _, ep, cp⟩ := h.2 ∅ ord_empty
  exact ⟨h.1, H, p, oH, ep, cp⟩

private theorem UP.emb5 {C : V → Prop} {p : V → V → V → V → V → V → Prop}
    (hp : UP C (Ctx.nil V).more.more.more.more.more
      (fun M i => p M i.1.1.1.1.2 i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {M N e x₁ x₂ x₃ x₄ x₅ : V} (hCM : C M) (hCN : C N) (ee : ElemEmb M N e)
    (h₁ : x₁ ∈ M) (h₂ : x₂ ∈ M) (h₃ : x₃ ∈ M) (h₄ : x₄ ∈ M) (h₅ : x₅ ∈ M) :
    p M x₁ x₂ x₃ x₄ x₅ ↔
      p N (app e x₁) (app e x₂) (app e x₃) (app e x₄) (app e x₅) := by
  let v : (Ctx.nil V).more.more.more.more.more.I → Fin 5 → V := fun i k =>
    match k with
    | ⟨0, _⟩ => i.1.1.1.1.2
    | ⟨1, _⟩ => i.1.1.1.2
    | ⟨2, _⟩ => i.1.1.2
    | ⟨3, _⟩ => i.1.2
    | ⟨4, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more.more.more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, h1, rfl⟩)
    · exact ⟨⟨4, by omega⟩, fun _ => rfl⟩
    · rcases h1 with rfl | ⟨_, h2, rfl⟩
      · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
      · rcases h2 with rfl | ⟨_, h3, rfl⟩
        · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
        · rcases h3 with rfl | ⟨_, h4, rfl⟩
          · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
          · rcases h4 with rfl | ⟨_, h5, _⟩
            · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
            · exact h5.elim
  obtain ⟨φ, hφ⟩ := hp.compile hn
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more.more.more)
      ((((((), x₁), x₂), x₃), x₄), x₅) :=
    (((((InM.nil M ()).more h₁).more h₂).more h₃).more h₄).more h₅
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more.more.more)
      ((((((), app e x₁), app e x₂), app e x₃), app e x₄), app e x₅) :=
    (((((InM.nil N ()).more (ee.1.app h₁)).more (ee.1.app h₂)).more (ee.1.app h₃)).more
      (ee.1.app h₄)).more (ee.1.app h₅)
  have hL := hφ M hCM ((((((), x₁), x₂), x₃), x₄), x₅) hiM
  have hR := hφ N hCN ((((((), app e x₁), app e x₂), app e x₃), app e x₄), app e x₅) hiN
  have hvM : ∀ k, v ((((((), x₁), x₂), x₃), x₄), x₅) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₂ | ⟨2, _⟩ => h₃ | ⟨3, _⟩ => h₄ | ⟨4, _⟩ => h₅
  have hE := ee.2 φ (v ((((((), x₁), x₂), x₃), x₄), x₅)) hvM
  have hfun : (fun k => app e (v ((((((), x₁), x₂), x₃), x₄), x₅) k)) =
      v ((((((), app e x₁), app e x₂), app e x₃), app e x₄), app e x₅) := by
    funext k; match k with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
  rw [hfun] at hE
  exact hL.symm.trans (hE.trans hR)

/-- `f` preserves `⊆` and binary intersection `cap` across all elements of `V₀`. -/
def SubCapHomMapM (M V₀ f : V) : Prop :=
  (∀ u, u ∈ V₀ → ∀ v, v ∈ V₀ → u ⊆ v →
    ∀ fu, fu ∈ M → op u fu ∈ f → ∀ fv, fv ∈ M → op v fv ∈ f → fu ⊆ fv) ∧
  (∀ u, u ∈ V₀ → ∀ v, v ∈ V₀ → ∀ w, w ∈ V₀ → w = cap u v →
    ∀ fu, fu ∈ M → op u fu ∈ f → ∀ fv, fv ∈ M → op v fv ∈ f →
      ∀ fw, fw ∈ M → op w fw ∈ f → fw = cap fu fv)

theorem UP.subCapHomMapM {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => SubCapHomMapM M (V₀ M i) (f M i)) :=
  .and
    (UP.ball isVM_tr158 dV
      (UP.ball isVM_tr158 dV.old
        (.imp (UP.ball isVM_tr158 UT.last.old (.mem .last UT.last.old))
          (.all (.imp (UP.opMem isVM_tr158 UT.last.old.old .last df.old.old.old)
            (.all (.imp (UP.opMem isVM_tr158 UT.last.old.old .last df.old.old.old.old)
              (UP.ball isVM_tr158 UT.last.old (.mem .last UT.last.old)))))))))
    (UP.ball isVM_tr158 dV
      (UP.ball isVM_tr158 dV.old
        (UP.ball isVM_tr158 dV.old.old
          (.imp (UP.isCap isVM_tr158 UT.last.old.old UT.last.old .last)
            (.all (.imp (UP.opMem isVM_tr158 UT.last.old.old.old .last df.old.old.old.old)
              (.all (.imp (UP.opMem isVM_tr158 UT.last.old.old.old .last df.old.old.old.old.old)
                (.all (.imp (UP.opMem isVM_tr158 UT.last.old.old.old .last df.old.old.old.old.old.old)
                  (UP.isCap isVM_tr158 UT.last.old.old UT.last.old .last)))))))))))

/-- Ambient-model-independent bounded characterization of `D = trace e a x` inside a container `V₁`
    containing `pow a` and `cod(e)`. -/
def IsTraceIn (V₁ e a x D : V) : Prop :=
  (∀ W, W ∈ D → W ⊆ a) ∧
  (∀ W, W ∈ V₁ → (W ∈ D ↔ W ⊆ a ∧ ∃ eW, eW ∈ V₁ ∧ op W eW ∈ e ∧ x ∈ eW))

theorem isTraceIn_iff {V₁ e domE codE a x D : V}
    (hPow : ∀ W, W ⊆ a → W ∈ V₁)
    (he : IsFun e domE codE)
    (hDom : ∀ W, W ⊆ a → W ∈ domE)
    (hCod : codE ⊆ V₁) :
    IsTraceIn V₁ e a x D ↔ D = trace e a x := by
  constructor
  · rintro ⟨hsubD, hiff⟩
    apply ext; intro W
    rw [mem_trace]
    constructor
    · intro hWD
      have hWa : W ⊆ a := hsubD W hWD
      obtain ⟨_, eW, _, hop, hxeW⟩ := (hiff W (hPow W hWa)).mp hWD
      rw [(he.op_mem.mp hop).2] at hxeW
      exact ⟨hWa, hxeW⟩
    · rintro ⟨hWa, hx_app⟩
      have hW_dom : W ∈ domE := hDom W hWa
      exact (hiff W (hPow W hWa)).mpr
        ⟨hWa, app e W, hCod _ (he.app hW_dom), he.op_mem.mpr ⟨hW_dom, rfl⟩, hx_app⟩
  · rintro rfl
    refine ⟨fun W hW => (mem_trace.mp hW).1, fun W _ => ?_⟩
    rw [mem_trace]
    constructor
    · rintro ⟨hWa, hx_app⟩
      have hW_dom : W ∈ domE := hDom W hWa
      exact ⟨hWa, app e W, hCod _ (he.app hW_dom), he.op_mem.mpr ⟨hW_dom, rfl⟩, hx_app⟩
    · rintro ⟨hWa, eW, _, hop, hxeW⟩
      rw [(he.op_mem.mp hop).2] at hxeW
      exact ⟨hWa, hxeW⟩

theorem UP.isTraceIn {Γ : Ctx V} {V₁ e a x D : V → Γ.I → V}
    (dV₁ : UT IsVModel Γ V₁) (de : UT IsVModel Γ e) (da : UT IsVModel Γ a)
    (dx : UT IsVModel Γ x) (dD : UT IsVModel Γ D) :
    UP IsVModel Γ (fun M i => IsTraceIn (V₁ M i) (e M i) (a M i) (x M i) (D M i)) :=
  .and
    (UP.ball isVM_tr158 dD (UP.ball isVM_tr158 .last (.mem .last da.old.old)))
    (UP.ball isVM_tr158 dV₁
      (.iff (.mem .last dD.old)
        (.and (UP.ball isVM_tr158 .last (.mem .last da.old.old))
          (UP.bex isVM_tr158 dV₁.old
            (.and (UP.opMem isVM_tr158 UT.last.old .last de.old.old)
              (.mem dx.old.old .last))))))

/-- `f` preserves `IsTraceIn V₁ e a x D` across all `V₁, e, a, x, D ∈ V₀`. -/
def TraceInMapM (M V₀ f : V) : Prop :=
  ∀ V₁, V₁ ∈ V₀ → ∀ e, e ∈ V₀ → ∀ a, a ∈ V₀ → ∀ x, x ∈ V₀ → ∀ D, D ∈ V₀ →
    IsTraceIn V₁ e a x D →
    ∀ fV₁, fV₁ ∈ M → op V₁ fV₁ ∈ f →
    ∀ fe, fe ∈ M → op e fe ∈ f →
    ∀ fa, fa ∈ M → op a fa ∈ f →
    ∀ fx, fx ∈ M → op x fx ∈ f →
    ∀ fD, fD ∈ M → op D fD ∈ f →
      IsTraceIn fV₁ fe fa fx fD

theorem UP.traceInMapM {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => TraceInMapM M (V₀ M i) (f M i)) :=
  UP.ball isVM_tr158 dV
    (UP.ball isVM_tr158 dV.old
      (UP.ball isVM_tr158 dV.old.old
        (UP.ball isVM_tr158 dV.old.old.old
          (UP.ball isVM_tr158 dV.old.old.old.old
            (.imp (UP.isTraceIn UT.last.old.old.old.old UT.last.old.old.old UT.last.old.old UT.last.old .last)
              (.all (.imp (UP.opMem isVM_tr158 UT.last.old.old.old.old.old .last df.old.old.old.old.old.old)
                (.all (.imp (UP.opMem isVM_tr158 UT.last.old.old.old.old.old .last df.old.old.old.old.old.old.old)
                  (.all (.imp (UP.opMem isVM_tr158 UT.last.old.old.old.old.old .last df.old.old.old.old.old.old.old.old)
                    (.all (.imp (UP.opMem isVM_tr158 UT.last.old.old.old.old.old .last df.old.old.old.old.old.old.old.old.old)
                      (.all (.imp (UP.opMem isVM_tr158 UT.last.old.old.old.old.old .last df.old.old.old.old.old.old.old.old.old.old)
                        (UP.isTraceIn UT.last.old.old.old.old UT.last.old.old.old UT.last.old.old UT.last.old .last))))))))))))))))

/-! ## 2. `selfLiftFixed` Preserves `SubCapHomMapM` and `TraceInMapM` Across All `n ∈ omega V` -/

/-- Every `qn := selfLiftFixed κ q n` (`n ∈ omega V`) satisfies both `SubCapHomMapM` and
    `TraceInMapM` on `(vRank (succ κ), vRank κ)`. -/
theorem selfLiftFixed_subCap_and_traceIn_hom {κ q : V}
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q) :
    ∀ n, n ∈ omega V →
      let qn := selfLiftFixed κ q n
      SubCapHomMapM (vRank (succ κ)) (vRank κ) qn ∧
      TraceInMapM (vRank (succ κ)) (vRank κ) qn := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  have dq : T₁ (app q) := by definable
  have h0vκ : ∅ ∈ vRank κ := ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem empty_mem_omega)
  obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  have hcommon5 : ∀ a₁ a₂ a₃ a₄ a₅,
      a₁ ∈ vRank κ → a₂ ∈ vRank κ → a₃ ∈ vRank κ → a₄ ∈ vRank κ → a₅ ∈ vRank κ →
      ∃ η, η ∈ qFixedCuts κ q ∧ Ord η ∧ η ∈ κ ∧
        a₁ ∈ vRank η ∧ a₂ ∈ vRank η ∧ a₃ ∈ vRank η ∧ a₄ ∈ vRank η ∧ a₅ ∈ vRank η := by
    intro a₁ a₂ a₃ a₄ a₅ h₁ h₂ h₃ h₄ h₅
    obtain ⟨ξ₁, hξ₁, hs₁⟩ := (mem_vRank_iff cκ.ord).mp h₁
    obtain ⟨ξ₂, hξ₂, hs₂⟩ := (mem_vRank_iff cκ.ord).mp h₂
    obtain ⟨ξ₃, hξ₃, hs₃⟩ := (mem_vRank_iff cκ.ord).mp h₃
    obtain ⟨ξ₄, hξ₄, hs₄⟩ := (mem_vRank_iff cκ.ord).mp h₄
    obtain ⟨ξ₅, hξ₅, hs₅⟩ := (mem_vRank_iff cκ.ord).mp h₅
    obtain ⟨_, h12, h1_12, h2_12⟩ := ord_bin_in_of_mem cκ.ord hξ₁ hξ₂
    obtain ⟨_, h34, h3_34, h4_34⟩ := ord_bin_in_of_mem cκ.ord hξ₃ hξ₄
    obtain ⟨_, h1234, h12_4, h34_4⟩ := ord_bin_in_of_mem cκ.ord h12 h34
    obtain ⟨oξ, hξκ, h4_ξ, h5_ξ⟩ := ord_bin_in_of_mem cκ.ord h1234 hξ₅
    let ξ := bin (bin (bin ξ₁ ξ₂) (bin ξ₃ ξ₄)) ξ₅
    have hsξκ : succ ξ ∈ κ := cκ.limit ξ hξκ
    obtain ⟨oη, hηκ, hsξη, _, _, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hsξκ
    let η := limitOrbitCeiling q (succ ξ)
    have hto_η : ∀ {u ξu : V}, ξu ∈ κ → ξu ⊆ ξ → u ⊆ vRank ξu → u ∈ vRank η := by
      intro u ξu hξu hsub_u hu_sub
      have hu1 : u ∈ vRank (succ ξu) := (mem_vRank_succ_iff (cκ.ord.mem hξu)).mpr hu_sub
      have hs_le : succ ξu ⊆ succ ξ := by
        intro z hz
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
      hto_η hξ₁ (fun z hz => h4_ξ z (h12_4 z (h1_12 z hz))) hs₁,
      hto_η hξ₂ (fun z hz => h4_ξ z (h12_4 z (h2_12 z hz))) hs₂,
      hto_η hξ₃ (fun z hz => h4_ξ z (h34_4 z (h3_34 z hz))) hs₃,
      hto_η hξ₄ (fun z hz => h34_4 z (h4_34 z hz) |> h4_ξ z) hs₄,
      hto_η hξ₅ h5_ξ hs₅⟩
  let CutHom158M : V → V → V → V → Prop := fun M _ Vη w =>
    SubCapHomMapM M Vη w ∧ TraceInMapM M Vη w
  have dCutHom158M : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => CutHom158M M idx.1.1.2 idx.1.2 idx.2) :=
    .and (UP.subCapHomMapM UT.last.old .last) (UP.traceInMapM UT.last.old .last)
  have hCut : ∀ η, η ∈ qFixedCuts κ q → Ord η → η ∈ κ →
      ∀ n, n ∈ omega V → CutHom158M (vRank κ) η (vRank η) (app (fixedCutIterTower q η) n) := by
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
    have hto_κ : ∀ {u : V}, u ∈ vRank η → u ∈ vRank κ :=
      fun {u} hu => vRank_mono_mem cκ.ord hηκ u hu
    have hbase : CutHom158M (vRank κ) η (vRank η) (graph (vRank η) (app q)) := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro u hu v hv huv fu _ hfu fv _ hfv
        rw [hu0_eq hu hfu, hu0_eq hv hfv]
        exact (ee.sub_iff hM.trans hM.trans (hto_κ hu) (hto_κ hv)).mp huv
      · intro u hu v hv w hw hweq fu _ hfu fv _ hfv fw _ hfw
        rw [hu0_eq hu hfu, hu0_eq hv hfv, hu0_eq hw hfw, hweq]
        have hcapM : cap u v ∈ vRank κ :=
          (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (hto_κ hu) (cap_left_sub u v)
        exact (UP.emb3 (p := fun _ a b z => z = cap a b)
          (UP.isCap isVM_tr158 UT.last.old.old UT.last.old .last)
          hM hM ee (hto_κ hu) (hto_κ hv) hcapM).mp rfl
      · intro V₁ hV₁ e he a ha x hx D hD hTr fV₁ _ hfV₁ fe _ hfe fa _ hfa fx _ hfx fD _ hfD
        rw [hu0_eq hV₁ hfV₁, hu0_eq he hfe, hu0_eq ha hfa, hu0_eq hx hfx, hu0_eq hD hfD]
        exact (UP.emb5 (p := fun _ v1 e0 a0 x0 d0 => IsTraceIn v1 e0 a0 x0 d0)
          (UP.isTraceIn UT.last.old.old.old.old UT.last.old.old.old UT.last.old.old UT.last.old .last)
          hM hM ee (hto_κ hV₁) (hto_κ he) (hto_κ ha) (hto_κ hx) (hto_κ hD)).mp hTr
    exact fun n hn => by
      have h := up3_step_iter_holds cκ eq dCutHom158M
        (fun m hm => by rw [ha_η m hm]; exact hηM)
        (fun m hm => by rw [hb_vη m hm]; exact hvηM)
        (fun m hm => ((hendo η hηC).2 m hm).2)
        hbase n hn
      rwa [ha_η n hn, hb_vη n hn] at h
  intro n hn
  obtain ⟨hqn_fun, heval_n⟩ := heval_all n hn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu v hv huv fu _ hfu fv _ hfv
    obtain ⟨η, hηC, oη, hηκ, huη, hvη, _, _, _⟩ := hcommon5 u v ∅ ∅ ∅ hu hv h0vκ h0vκ h0vκ
    have hwn := ((hendo η hηC).2 n hn).1
    have hequ : fu = app (app (fixedCutIterTower q η) n) u :=
      (hqn_fun.op_mem.mp hfu).2.trans (heval_n η hηC u huη)
    have heqv : fv = app (app (fixedCutIterTower q η) n) v :=
      (hqn_fun.op_mem.mp hfv).2.trans (heval_n η hηC v hvη)
    exact (hCut η hηC oη hηκ n hn).1.1 u huη v hvη huv
      fu (vRank_mono_mem cκ.ord hηκ fu (hequ ▸ hwn.app huη)) (hwn.op_mem.mpr ⟨huη, hequ⟩)
      fv (vRank_mono_mem cκ.ord hηκ fv (heqv ▸ hwn.app hvη)) (hwn.op_mem.mpr ⟨hvη, heqv⟩)
  · intro u hu v hv w hw hweq fu _ hfu fv _ hfv fw _ hfw
    obtain ⟨η, hηC, oη, hηκ, huη, hvη, hwη, _, _⟩ := hcommon5 u v w ∅ ∅ hu hv hw h0vκ h0vκ
    have hwn := ((hendo η hηC).2 n hn).1
    have hequ : fu = app (app (fixedCutIterTower q η) n) u :=
      (hqn_fun.op_mem.mp hfu).2.trans (heval_n η hηC u huη)
    have heqv : fv = app (app (fixedCutIterTower q η) n) v :=
      (hqn_fun.op_mem.mp hfv).2.trans (heval_n η hηC v hvη)
    have heqw : fw = app (app (fixedCutIterTower q η) n) w :=
      (hqn_fun.op_mem.mp hfw).2.trans (heval_n η hηC w hwη)
    exact (hCut η hηC oη hηκ n hn).1.2 u huη v hvη w hwη hweq
      fu (vRank_mono_mem cκ.ord hηκ fu (hequ ▸ hwn.app huη)) (hwn.op_mem.mpr ⟨huη, hequ⟩)
      fv (vRank_mono_mem cκ.ord hηκ fv (heqv ▸ hwn.app hvη)) (hwn.op_mem.mpr ⟨hvη, heqv⟩)
      fw (vRank_mono_mem cκ.ord hηκ fw (heqw ▸ hwn.app hwη)) (hwn.op_mem.mpr ⟨hwη, heqw⟩)
  · intro V₁ hV₁ e he a ha x hx D hD hTr fV₁ _ hfV₁ fe _ hfe fa _ hfa fx _ hfx fD _ hfD
    obtain ⟨η, hηC, oη, hηκ, hV₁η, heη, haη, hxη, hDη⟩ :=
      hcommon5 V₁ e a x D hV₁ he ha hx hD
    have hwn := ((hendo η hηC).2 n hn).1
    have heqV₁ : fV₁ = app (app (fixedCutIterTower q η) n) V₁ :=
      (hqn_fun.op_mem.mp hfV₁).2.trans (heval_n η hηC V₁ hV₁η)
    have heqe : fe = app (app (fixedCutIterTower q η) n) e :=
      (hqn_fun.op_mem.mp hfe).2.trans (heval_n η hηC e heη)
    have heqa : fa = app (app (fixedCutIterTower q η) n) a :=
      (hqn_fun.op_mem.mp hfa).2.trans (heval_n η hηC a haη)
    have heqx : fx = app (app (fixedCutIterTower q η) n) x :=
      (hqn_fun.op_mem.mp hfx).2.trans (heval_n η hηC x hxη)
    have heqD : fD = app (app (fixedCutIterTower q η) n) D :=
      (hqn_fun.op_mem.mp hfD).2.trans (heval_n η hηC D hDη)
    exact (hCut η hηC oη hηκ n hn).2 V₁ hV₁η e heη a haη x hxη D hDη hTr
      fV₁ (vRank_mono_mem cκ.ord hηκ fV₁ (heqV₁ ▸ hwn.app hV₁η)) (hwn.op_mem.mpr ⟨hV₁η, heqV₁⟩)
      fe (vRank_mono_mem cκ.ord hηκ fe (heqe ▸ hwn.app heη)) (hwn.op_mem.mpr ⟨heη, heqe⟩)
      fa (vRank_mono_mem cκ.ord hηκ fa (heqa ▸ hwn.app haη)) (hwn.op_mem.mpr ⟨haη, heqa⟩)
      fx (vRank_mono_mem cκ.ord hηκ fx (heqx ▸ hwn.app hxη)) (hwn.op_mem.mpr ⟨hxη, heqx⟩)
      fD (vRank_mono_mem cκ.ord hηκ fD (heqD ▸ hwn.app hDη)) (hwn.op_mem.mpr ⟨hDη, heqD⟩)

/-! ## 3. Exact Flip-Set Partition on `selfLiftFixed κ q N` & Cofinal `liftFun` Identity -/

/-- **First-Order `ZF` Theorem 1 (`flipSet_symDiff_eq_movedSet_selfLiftFixed`):**
    Extends `flipSet_symDiff_eq_movedSet` from `Elementary (vRank κ) q` to every `q`-fixed-cut
    glued map `q_N := selfLiftFixed κ q N` (`N ∈ omega V`):
    **`symDiff (flipSet κ q_N) (liftFun κ q_N (flipSet κ q_N)) = movedSet q_N κ`**, and any
    `D ∈ KW κ κ` preserved by `liftFun κ q_N` (`∀ Z ⊆ κ, Z ∈ D ↔ liftFun κ q_N Z ∈ D`)
    excludes `movedSet q_N κ`! -/
theorem flipSet_symDiff_eq_movedSet_selfLiftFixed {κ q c N : V}
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hN : N ∈ omega V) :
    let qN := selfLiftFixed κ q N
    liftFun κ qN (flipSet κ qN) ⊆ κ ∧
    symDiff (flipSet κ qN) (liftFun κ qN (flipSet κ qN)) = movedSet qN κ := by
  let qN := selfLiftFixed κ q N
  obtain ⟨_, _, hgood_all⟩ := selfLiftFixed_smallRowGood_and_crit cκ hωReg eq cqc hcκ
  obtain ⟨hqN_fun, hqN_good, _, _⟩ := hgood_all N hN
  obtain ⟨_, hBasic, _, _⟩ := selfLiftFixed_structural_hom cκ hωReg eq N hN
  obtain ⟨hSubCap, _⟩ := selfLiftFixed_subCap_and_traceIn_hom cκ hωReg eq N hN
  have hsub_Ms : ∀ {u : V}, u ∈ vRank κ → u ∈ vRank (succ κ) :=
    fun {u} hu => vRank_mono_mem cκ.ord.succ (self_mem_succ κ) u hu
  have hmem_qN : ∀ u v, u ∈ vRank κ → v ∈ vRank κ → (u ∈ v ↔ app qN u ∈ app qN v) :=
    fun u v hu hv => hBasic.2.2 u hu v hv
      (app qN u) (hsub_Ms (hqN_fun.app hu)) (hqN_fun.op_mem.mpr ⟨hu, rfl⟩)
      (app qN v) (hsub_Ms (hqN_fun.app hv)) (hqN_fun.op_mem.mpr ⟨hv, rfl⟩)
  have hsub_qN : ∀ u v, u ∈ vRank κ → v ∈ vRank κ → u ⊆ v → app qN u ⊆ app qN v :=
    fun u v hu hv huv => hSubCap.1 u hu v hv huv
      (app qN u) (hsub_Ms (hqN_fun.app hu)) (hqN_fun.op_mem.mpr ⟨hu, rfl⟩)
      (app qN v) (hsub_Ms (hqN_fun.app hv)) (hqN_fun.op_mem.mpr ⟨hv, rfl⟩)
  have hcap_qN : ∀ u v, u ∈ vRank κ → v ∈ vRank κ → app qN (cap u v) = cap (app qN u) (app qN v) :=
    fun u v hu hv => by
      have hcap_in : cap u v ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hu (cap_left_sub u v)
      exact hSubCap.2 u hu v hv (cap u v) hcap_in rfl
        (app qN u) (hsub_Ms (hqN_fun.app hu)) (hqN_fun.op_mem.mpr ⟨hu, rfl⟩)
        (app qN v) (hsub_Ms (hqN_fun.app hv)) (hqN_fun.op_mem.mpr ⟨hv, rfl⟩)
        (app qN (cap u v)) (hsub_Ms (hqN_fun.app hcap_in)) (hqN_fun.op_mem.mpr ⟨hcap_in, rfl⟩)
  let A := flipSet κ qN
  let B := liftFun κ qN A
  have hA_sub : A ⊆ κ := flipSet_sub κ qN
  have hB_sub : B ⊆ κ := by
    intro x hx
    obtain ⟨ξ, hξ, hxξ⟩ := mem_liftFun.mp hx
    have hξM : ξ ∈ vRank κ := ord_mem_vRank cκ.ord hξ
    have hAξM : cap A ξ ∈ vRank κ :=
      (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hξM (fun _ h => (mem_cap.mp h).2)
    have hxin : x ∈ app qN ξ := hsub_qN (cap A ξ) ξ hAξM hξM (fun _ h => (mem_cap.mp h).2) x hxξ
    exact cκ.ord.mem_trans (hqN_good.2.1 ξ hξ).1 hxin
  have hSD_sub : symDiff A B ⊆ κ := symDiff_sub hA_sub hB_sub
  have hfixed_both : ∀ x, x ∈ κ → app qN x = x → x ∈ A ∧ x ∈ B := by
    intro x hx hfix
    have hxM : x ∈ vRank κ := ord_mem_vRank cκ.ord hx
    have hAxM : cap A x ∈ vRank κ :=
      (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hxM (fun _ h => (mem_cap.mp h).2)
    have hqAx_sub : app qN (cap A x) ⊆ x := by
      have h1 := hsub_qN (cap A x) x hAxM hxM (fun _ h => (mem_cap.mp h).2)
      rwa [hfix] at h1
    have hxA : x ∈ A := (flipSet_diag cκ x hx).mpr (fun hxin => mem_not_self x (hqAx_sub x hxin))
    have hsx : succ x ∈ κ := cκ.limit x hx
    have hsxM : succ x ∈ vRank κ := ord_mem_vRank cκ.ord hsx
    have hAsxM : cap A (succ x) ∈ vRank κ :=
      (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hsxM (fun _ h => (mem_cap.mp h).2)
    have hqx_in : app qN x ∈ app qN (cap A (succ x)) :=
      (hmem_qN x (cap A (succ x)) hxM hAsxM).mp (mem_cap.mpr ⟨hxA, self_mem_succ x⟩)
    rw [hfix] at hqx_in
    exact ⟨hxA, mem_liftFun.mpr ⟨succ x, hsx, hqx_in⟩⟩
  have hmoved_flips : ∀ x, x ∈ movedSet qN κ → (x ∈ B ↔ x ∉ A) := by
    intro x hx
    obtain ⟨hxκ, hxlt⟩ := mem_movedSet.mp hx
    rw [flipSet_diag cκ x hxκ, Classical.not_not, mem_liftFun]
    constructor
    · rintro ⟨ξ, hξ, hxξ⟩
      have hAξM : cap A ξ ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2
          (ord_mem_vRank cκ.ord hξ) (fun _ h => (mem_cap.mp h).2)
      have hxM : x ∈ vRank κ := ord_mem_vRank cκ.ord hxκ
      have hAxM : cap A x ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hxM (fun _ h => (mem_cap.mp h).2)
      have h1 : x ∈ cap (app qN (cap A ξ)) (app qN x) := mem_cap.mpr ⟨hxξ, hxlt⟩
      rw [← hcap_qN _ _ hAξM hxM] at h1
      have hsub : cap (cap A ξ) x ⊆ cap A x := fun z hz =>
        mem_cap.mpr ⟨(mem_cap.mp (mem_cap.mp hz).1).1, (mem_cap.mp hz).2⟩
      have hM0 : cap (cap A ξ) x ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hAxM hsub
      exact hsub_qN (cap (cap A ξ) x) (cap A x) hM0 hAxM hsub x h1
    · intro hxin; exact ⟨x, hxκ, hxin⟩
  refine ⟨hB_sub, ?_⟩
  apply ext; intro x
  constructor
  · intro hxSD
    have hxκ : x ∈ κ := hSD_sub x hxSD
    rcases (hqN_good.2.1 x hxκ).2 with hfix | hlt
    · obtain ⟨hxA, hxB⟩ := hfixed_both x hxκ hfix.symm
      rcases mem_symDiff.mp hxSD with ⟨_, hnotB⟩ | ⟨_, hnotA⟩
      · exact (hnotB hxB).elim
      · exact (hnotA hxA).elim
    · exact mem_movedSet.mpr ⟨hxκ, hlt⟩
  · intro hxMov
    have hflip := hmoved_flips x hxMov
    by_cases hxA : x ∈ A
    · exact mem_symDiff.mpr (.inl ⟨hxA, fun hxB => hflip.mp hxB hxA⟩)
    · exact mem_symDiff.mpr (.inr ⟨hflip.mpr hxA, hxA⟩)

/-- **First-Order `ZF` Theorem 2 (`pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa`, Audit 3 of `LW-483`):**
    At any 1-extendible witness `(κ, H₁, p₁)`, whenever `s := app p₁ (selfLiftFixed κ q N)`
    (`N ∈ omega V`) fixes `κ` (`app s κ = κ`):
    1. `IsFun s (vRank H₁) (vRank H₁)` and `∀ x ∈ vRank κ, app s x = app (selfLiftFixed κ q N) x`;
    2. **`∀ Z ⊆ κ, app s Z = liftFun κ (selfLiftFixed κ q N) Z`** (100% exact cofinal-cut
       `cap`-reconstruction with **zero** extra continuity assumption!). -/
theorem pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa
    {κ H₁ p₁ q c N : V}
    (oκ : Ord κ) (oH₁ : Ord H₁)
    (ep₁ : ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁)
    (cp₁ : CriticalAt p₁ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hN : N ∈ omega V)
    (hfixκ : app (app p₁ (selfLiftFixed κ q N)) κ = κ) :
    let qN := selfLiftFixed κ q N
    let s := app p₁ qN
    IsFun s (vRank H₁) (vRank H₁) ∧
    SubCapHomMapM (vRank (succ H₁)) (vRank H₁) s ∧
    TraceInMapM (vRank (succ H₁)) (vRank H₁) s ∧
    (∀ x, x ∈ vRank κ → app s x = app qN x) ∧
    (∀ Z, Z ⊆ κ → app s Z = liftFun κ qN Z) := by
  obtain ⟨hp₁κ, hκH₁, hfixV, cκ, cH₁⟩ := OneExtendible.props oκ oH₁ ep₁ cp₁
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.2⟩
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH₁ : IsVModel (vRank (succ H₁)) := Or.inr ⟨H₁, cH₁, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hvκM : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hp_vκ : app p₁ (vRank κ) = vRank H₁ := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH₁ ep₁ hκM hvκM).mp
      ((isVRankM_iff hMκ oκ hκM hvκM).mpr rfl)
    rw [hp₁κ] at h1
    exact (isVRankM_iff hMH₁ oH₁ (ord_mem_vRank oH₁.succ (self_mem_succ H₁))
      (ep₁.1.app hvκM)).mp h1
  let qN := selfLiftFixed κ q N
  let s := app p₁ qN
  obtain ⟨_, _, hgood_all⟩ := selfLiftFixed_smallRowGood_and_crit cκ hωReg eq cqc hcκ
  obtain ⟨hqN_fun, hqN_good, _, _⟩ := hgood_all N hN
  have hqN_M : qN ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hqN_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hx (hqN_fun.app hx)
  have hs_fun : IsFun s (vRank H₁) (vRank H₁) := by
    have h1 := (UP.emb3 (p := fun _ f a b => IsFun f a b)
      (UP.isFun isVM_tr158 UT.last.old.old UT.last.old .last)
      hMκ hMH₁ ep₁ hqN_M hvκM hvκM).mp hqN_fun
    rwa [hp_vκ] at h1
  -- Push `SubCapHomMapM ∧ TraceInMapM` across `ep₁`:
  have hHomκ : SubCapHomMapM (vRank (succ κ)) (vRank κ) qN ∧
      TraceInMapM (vRank (succ κ)) (vRank κ) qN :=
    selfLiftFixed_subCap_and_traceIn_hom cκ hωReg eq N hN
  let dPair2 : UP IsVModel (Ctx.nil V).more.more
      (fun M idx => SubCapHomMapM M idx.1.2 idx.2 ∧ TraceInMapM M idx.1.2 idx.2) :=
    .and (UP.subCapHomMapM UT.last.old .last) (UP.traceInMapM UT.last.old .last)
  have hHomH₁ : SubCapHomMapM (vRank (succ H₁)) (vRank H₁) s ∧
      TraceInMapM (vRank (succ H₁)) (vRank H₁) s := by
    have h1 := (UP.emb2 (p := fun M a b => SubCapHomMapM M a b ∧ TraceInMapM M a b)
      dPair2 hMκ hMH₁ ep₁ hvκM hqN_M).mp hHomκ
    rwa [hp_vκ] at h1
  have hsub_MH₁ : ∀ {u : V}, u ∈ vRank H₁ → u ∈ vRank (succ H₁) :=
    fun {u} hu => vRank_mono_mem oH₁.succ (self_mem_succ H₁) u hu
  have hs_sub : ∀ u v, u ∈ vRank H₁ → v ∈ vRank H₁ → u ⊆ v → app s u ⊆ app s v :=
    fun u v hu hv huv => hHomH₁.1.1 u hu v hv huv
      (app s u) (hsub_MH₁ (hs_fun.app hu)) (hs_fun.op_mem.mpr ⟨hu, rfl⟩)
      (app s v) (hsub_MH₁ (hs_fun.app hv)) (hs_fun.op_mem.mpr ⟨hv, rfl⟩)
  have hs_cap : ∀ u v, u ∈ vRank H₁ → v ∈ vRank H₁ → app s (cap u v) = cap (app s u) (app s v) :=
    fun u v hu hv => by
      have hcap_in : cap u v ∈ vRank H₁ :=
        (vRank_limit_closed oH₁ cH₁.omega_mem cH₁.limit).2.2.2.2 hu (cap_left_sub u v)
      exact hHomH₁.1.2 u hu v hv (cap u v) hcap_in rfl
        (app s u) (hsub_MH₁ (hs_fun.app hu)) (hs_fun.op_mem.mpr ⟨hu, rfl⟩)
        (app s v) (hsub_MH₁ (hs_fun.app hv)) (hs_fun.op_mem.mpr ⟨hv, rfl⟩)
        (app s (cap u v)) (hsub_MH₁ (hs_fun.app hcap_in)) (hs_fun.op_mem.mpr ⟨hcap_in, rfl⟩)
  have hs_agree : ∀ x, x ∈ vRank κ → app s x = app qN x := by
    intro x hx
    have hqx : app qN x ∈ vRank κ := hqN_fun.app hx
    have hxM : x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) x hx
    have hqxM : app qN x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) _ hqx
    have hop := (UP.emb3 (p := fun _ a b f => op a b ∈ f)
      (UP.opMem isVM_tr158 UT.last.old.old UT.last.old .last)
      hMκ hMH₁ ep₁ hxM hqxM hqN_M).mp (hqN_fun.op_mem.mpr ⟨hx, rfl⟩)
    rw [hfixV x hx, hfixV (app qN x) hqx] at hop
    exact (hs_fun.op_mem.mp hop).2.symm
  have hs_lift : ∀ Z, Z ⊆ κ → app s Z = liftFun κ qN Z := by
    intro Z hZ
    have hZM_succ : Z ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (hZ z hz)
    have hZ_H₁ : Z ∈ vRank H₁ := vRank_mono_mem oH₁ (cH₁.limit κ hκH₁) Z hZM_succ
    have hκ_H₁ : κ ∈ vRank H₁ := ord_mem_vRank oH₁ hκH₁
    have hsZ_sub_κ : app s Z ⊆ κ := by
      have h1 := hs_sub Z κ hZ_H₁ hκ_H₁ hZ
      rwa [hfixκ] at h1
    apply ext; intro x
    constructor
    · intro hxsZ
      have hxκ : x ∈ κ := hsZ_sub_κ x hxsZ
      have hsxκ : succ x ∈ κ := cκ.limit x hxκ
      have hsx_vκ : succ x ∈ vRank κ := ord_mem_vRank oκ hsxκ
      have hsx_H₁ : succ x ∈ vRank H₁ := vRank_mono_mem oH₁ hκH₁ _ hsx_vκ
      have hZsx_vκ : cap Z (succ x) ∈ vRank κ :=
        (vRank_limit_closed oκ cκ.omega_mem cκ.limit).2.2.2.2 hsx_vκ
          (fun _ h => (mem_cap.mp h).2)
      have hsucc_mono := hqN_good.2.1 (succ x) hsxκ
      have hx_in_qsx : x ∈ app qN (succ x) := by
        rcases hsucc_mono.2 with heq | hlt
        · exact heq ▸ self_mem_succ x
        · exact (oκ.mem hsucc_mono.1).trans (succ x) hlt x (self_mem_succ x)
      rw [← hs_agree (succ x) hsx_vκ] at hx_in_qsx
      have hcap : x ∈ cap (app s Z) (app s (succ x)) := mem_cap.mpr ⟨hxsZ, hx_in_qsx⟩
      rw [← hs_cap Z (succ x) hZ_H₁ hsx_H₁, hs_agree (cap Z (succ x)) hZsx_vκ] at hcap
      exact mem_liftFun.mpr ⟨succ x, hsxκ, hcap⟩
    · intro hxl
      obtain ⟨η, hηκ, hxη⟩ := mem_liftFun.mp hxl
      have hZη_vκ : cap Z η ∈ vRank κ :=
        (vRank_limit_closed oκ cκ.omega_mem cκ.limit).2.2.2.2
          (ord_mem_vRank oκ hηκ) (fun _ h => (mem_cap.mp h).2)
      have hZη_H₁ : cap Z η ∈ vRank H₁ := vRank_mono_mem oH₁ hκH₁ _ hZη_vκ
      rw [← hs_agree (cap Z η) hZη_vκ] at hxη
      exact hs_sub (cap Z η) Z hZη_H₁ hZ_H₁ (fun _ h => (mem_cap.mp h).1) x hxη
  exact ⟨hs_fun, hHomH₁.1, hHomH₁.2, hs_agree, hs_lift⟩

/-- Core cross-witness contradiction: if `q_N := selfLiftFixed κ q N` preserves membership in every
    `app (oneExtSeries κ p₀) i` under `liftFun κ q_N`, then `Pass κ (oneExtSeries κ p₀) q_N` holds
    via `flipSet_symDiff_eq_movedSet_selfLiftFixed`, colliding with `no_1extendible_singleSeq_pass`
    at `(p₀, H₀)` (`⊢ False`). -/
theorem cross_witness_liftFun_pres_series_false
    {κ H₀ p₀ H₁ p₁ q c N : V}
    (oκ : Ord κ) (oH₀ : Ord H₀) (oH₁ : Ord H₁)
    (ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀) (cp₀ : CriticalAt p₀ κ)
    (ep₁ : ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁) (cp₁ : CriticalAt p₁ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hN : N ∈ omega V)
    (hpres : ∀ i, i ∈ omega V → ∀ Z, Z ⊆ κ →
      (Z ∈ app (oneExtSeries κ p₀) i ↔
        liftFun κ (selfLiftFixed κ q N) Z ∈ app (oneExtSeries κ p₀) i)) :
    False := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH₁ ep₁ cp₁
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.2⟩
  let qN := selfLiftFixed κ q N
  let cN := app (iterOrdSeq q c) N
  obtain ⟨_, hLamκ, hgood_all⟩ := selfLiftFixed_smallRowGood_and_crit cκ hωReg eq cqc hcκ
  obtain ⟨hqN_fun, hqN_good, hcN_crit, hcN_lam⟩ := hgood_all N hN
  obtain ⟨hB_sub, hflip_sd⟩ := flipSet_symDiff_eq_movedSet_selfLiftFixed cκ hωReg eq cqc hcκ hN
  obtain ⟨_, _, _, _, _, hs_each, _, _⟩ := oneExtSeries_spec oκ oH₀ ep₀ cp₀
  have hpass : Pass κ (oneExtSeries κ p₀) qN := by
    intro i hi
    have hD_u : Ultra κ (app (oneExtSeries κ p₀) i) := ultra_of_mem_KW (hs_each i hi)
    have hA_sub : flipSet κ qN ⊆ κ := flipSet_sub κ qN
    have hiff := hpres i hi (flipSet κ qN) hA_sub
    have hnot : symDiff (flipSet κ qN) (liftFun κ qN (flipSet κ qN)) ∉ app (oneExtSeries κ p₀) i := by
      intro hmem
      rcases (ultra_symDiff_iff hD_u hA_sub hB_sub).mp hmem with ⟨hA, hnotB⟩ | ⟨hB, hnotA⟩
      · exact hnotB (hiff.mp hA)
      · exact hnotA (hiff.mpr hB)
    rwa [hflip_sd] at hnot
  exact no_1extendible_singleSeq_pass oκ oH₀ ep₀ cp₀
    (mem_funcs.mpr hqN_fun) hqN_good hpass (oκ.mem_trans hLamκ hcN_lam) hcN_crit.2.1

/-! ## 4. Repair 1: `oneExtSeries κ p₀ ∈ V_{κ+5}` Rank-Localization & Global Series Non-`OD` Cliff -/

/-- `oneExtSeries κ p₀` ALWAYS lies in `vRank (succ^5 κ) = V_{κ+5}` (completely independent of the
    target height `H₀`!) as well as in `vRank H` for every `ClosedRank H` with `κ ∈ H`. -/
theorem oneExtendible_series_mem_vRank_succ5 {κ H₀ p₀ : V}
    (oκ : Ord κ) (oH₀ : Ord H₀)
    (ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀) (cp₀ : CriticalAt p₀ κ) :
    oneExtSeries κ p₀ ∈ vRank (succ (succ (succ (succ (succ κ))))) ∧
    oneExtSeries κ p₀ ∈ vRank H₀ := by
  obtain ⟨_, hκH₀, _, cκ, cH₀⟩ := OneExtendible.props oκ oH₀ ep₀ cp₀
  obtain ⟨_, _, _, _, _, _, hs_list, _⟩ := oneExtSeries_spec oκ oH₀ ep₀ cp₀
  have h1 : succ κ ∈ succ (succ κ) := self_mem_succ (succ κ)
  have h01 : κ ∈ succ (succ κ) := oκ.succ.succ.mem_trans h1 (self_mem_succ κ)
  have ho2 : Ord (succ (succ κ)) := oκ.succ.succ
  have hpair : ∀ z, z ∈ oneExtSeries κ p₀ → z ∈ vRank (succ (succ (succ (succ κ)))) := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := hs_list.mem.mp hz
    have hn_v2 : n ∈ vRank (succ (succ κ)) :=
      vRank_mono_mem ho2 h01 n (ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem hn))
    have hDn_sub : app (oneExtSeries κ p₀) n ⊆ pow κ := mem_pow.mp (hs_list.app hn)
    have hDn_v2 : app (oneExtSeries κ p₀) n ∈ vRank (succ (succ κ)) :=
      (mem_vRank_succ_iff oκ.succ).mpr fun W hW =>
        (mem_vRank_succ_iff oκ).mpr fun u hu => ord_mem_vRank oκ (mem_pow.mp (hDn_sub W hW) u hu)
    have hup1 : up n n ∈ vRank (succ (succ (succ κ))) :=
      (mem_vRank_succ_iff ho2).mpr fun w hw => by
        rcases mem_up.mp hw with rfl | rfl <;> exact hn_v2
    have hup2 : up n (app (oneExtSeries κ p₀) n) ∈ vRank (succ (succ (succ κ))) :=
      (mem_vRank_succ_iff ho2).mpr fun w hw => by
        rcases mem_up.mp hw with rfl | rfl
        · exact hn_v2
        · exact hDn_v2
    exact (mem_vRank_succ_iff ho2.succ).mpr fun w hw => by
      rcases mem_up.mp hw with rfl | rfl
      · exact hup1
      · exact hup2
  have hs_v5 : oneExtSeries κ p₀ ∈ vRank (succ (succ (succ (succ (succ κ))))) :=
    (mem_vRank_succ_iff ho2.succ.succ).mpr hpair
  have hs5_H₀ : succ (succ (succ (succ (succ κ)))) ∈ H₀ :=
    cH₀.limit _ (cH₀.limit _ (cH₀.limit _ (cH₀.limit _ (cH₀.limit κ hκH₀))))
  exact ⟨hs_v5, vRank_mono_mem oH₀ hs5_H₀ _ hs_v5⟩

/-- **First-Order `ZF` Theorem 3A (`no_arbHigh_1extendible_trAmenable_series_OD_vRankSucc`):**
    Under `ArbHighOneExtendible κ` and `FirstOrderTRAmenable κ`, for **any** 1-extendible witness
    `(H₀, p₀)` at `κ` and **any** reflection ordinal `α₀` (`Ord α₀`, arbitrarily high in `Ord`!),
    `oneExtSeries κ p₀ ∈ V_{κ+5}` CANNOT be uniquely defined inside `(vRank α₀, ∈)` by any
    3-variable formula `φ₃ : Formula Var3` from any `A₀ ⊆ vRank κ` and any `θ₀ ∈ α₀` (`⊢ False`)! -/
theorem no_arbHigh_1extendible_trAmenable_series_OD_vRankSucc
    {κ H₀ p₀ A₀ α₀ θ₀ : V}
    (φ₃ : Formula Var3)
    (hArb : ArbHighOneExtendible κ)
    (oH₀ : Ord H₀)
    (ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀) (cp₀ : CriticalAt p₀ κ)
    (hTR : FirstOrderTRAmenable κ)
    (oα₀ : Ord α₀) (hA₀ : A₀ ⊆ vRank κ) (hθ₀ : θ₀ ∈ α₀)
    (hser_in : oneExtSeries κ p₀ ∈ vRank α₀)
    (hA_in : A₀ ∈ vRank α₀) (hθ_in : θ₀ ∈ vRank α₀)
    (h_uniq : ∀ y, y ∈ vRank α₀ →
      (y = oneExtSeries κ p₀ ↔ φ₃.sat (vRank α₀) (env3 y A₀ θ₀))) :
    False := by
  have oκ : Ord κ := hArb.1
  -- Pick second witness `(H₁, p₁)` strictly above `α₀`:
  obtain ⟨H₁, p₁, oH₁, hα₀H₁, ep₁, cp₁⟩ := hArb.2 α₀ oα₀
  obtain ⟨_, hκH₁, _, _, cH₁⟩ := OneExtendible.props oκ oH₁ ep₁ cp₁
  have hθ₀H₁ : θ₀ ∈ H₁ := oH₁.mem_trans hα₀H₁ hθ₀
  obtain ⟨q, c, eq, cqc, hcκ, h_amen⟩ := hTR A₀ hA₀
  let φ₄_dummy : Formula Var4 := .eq none none
  obtain ⟨N, hNω, hs_fun, hs_κ, _, hs_A, _, hs_vα₀, hs_θ₀, hs_fix_ω, hBasicH₁, hSat3H₁, _⟩ :=
    oneExtendible_trAmenable_simultaneous_sat_stabilizer φ₃ φ₄_dummy
      oκ oH₁ ep₁ cp₁ eq hA₀ h_amen hα₀H₁ hθ₀H₁
  let qN := selfLiftFixed κ q N
  let s := app p₁ qN
  let ser := oneExtSeries κ p₀
  obtain ⟨_, _, _, _, hs_lift⟩ :=
    pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa oκ oH₁ ep₁ cp₁ eq cqc hcκ hNω hs_κ
  have hsub_MH₁ : ∀ {u : V}, u ∈ vRank H₁ → u ∈ vRank (succ H₁) :=
    fun {u} hu => vRank_mono_mem oH₁.succ (self_mem_succ H₁) u hu
  have hop_H₁ : ∀ {a b : V}, a ∈ vRank H₁ → b ∈ vRank H₁ → op a b ∈ vRank H₁ :=
    fun {a b} ha hb => vRank_limit_op oH₁ cH₁.omega_mem cH₁.limit ha hb
  have hvα₀_H₁ : vRank α₀ ∈ vRank H₁ := vRank_mem_vRank oH₁ hα₀H₁
  have hser_H₁ : ser ∈ vRank H₁ := vRank_mono_mem oH₁ hα₀H₁ ser hser_in
  have hA_H₁ : A₀ ∈ vRank H₁ := vRank_mono_mem oH₁ hα₀H₁ A₀ hA_in
  have hθ_H₁ : θ₀ ∈ vRank H₁ := vRank_mono_mem oH₁ hα₀H₁ θ₀ hθ_in
  -- 1. `app s ser = ser` by unique-witness invariance inside `(vRank α₀, ∈)`:
  have hs_ser_α₀ : app s ser ∈ vRank α₀ :=
    (hBasicH₁.2.2 ser hser_H₁ (vRank α₀) hvα₀_H₁
      (app s ser) (hsub_MH₁ (hs_fun.app hser_H₁)) (hs_fun.op_mem.mpr ⟨hser_H₁, rfl⟩)
      (vRank α₀) (hsub_MH₁ hvα₀_H₁) (hs_fun.op_mem.mpr ⟨hvα₀_H₁, hs_vα₀.symm⟩)).mp hser_in
  have hsat_ser : φ₃.sat (vRank α₀) (env3 ser A₀ θ₀) := (h_uniq ser hser_in).mp rfl
  have hsat_sser : φ₃.sat (vRank α₀) (env3 (app s ser) A₀ θ₀) :=
    (hSat3H₁ (vRank α₀) hvα₀_H₁ ser hser_in A₀ hA_in θ₀ hθ_in
      (vRank α₀) (hsub_MH₁ hvα₀_H₁) (hs_fun.op_mem.mpr ⟨hvα₀_H₁, hs_vα₀.symm⟩)
      (app s ser) (hsub_MH₁ (hs_fun.app hser_H₁)) (hs_fun.op_mem.mpr ⟨hser_H₁, rfl⟩)
      A₀ (hsub_MH₁ hA_H₁) (hs_fun.op_mem.mpr ⟨hA_H₁, hs_A.symm⟩)
      θ₀ (hsub_MH₁ hθ_H₁) (hs_fun.op_mem.mpr ⟨hθ_H₁, hs_θ₀.symm⟩)).mp hsat_ser
  have hs_ser : app s ser = ser := (h_uniq (app s ser) hs_ser_α₀).mpr hsat_sser
  -- 2. Deduce `app s (app ser i) = app ser i` for every `i ∈ omega V`:
  obtain ⟨_, _, _, _, _, _, hser_list, _⟩ := oneExtSeries_spec oκ oH₀ ep₀ cp₀
  have hs_Di : ∀ i, i ∈ omega V → app s (app ser i) = app ser i := by
    intro i hi
    have hi_H₁ : i ∈ vRank H₁ := ord_mem_vRank oH₁ (oH₁.mem_trans cH₁.omega_mem hi)
    have hDi_sub : app ser i ⊆ pow κ := mem_pow.mp (hser_list.app hi)
    have hDi_v2 : app ser i ∈ vRank (succ (succ κ)) :=
      (mem_vRank_succ_iff oκ.succ).mpr fun W hW =>
        (mem_vRank_succ_iff oκ).mpr fun u hu => ord_mem_vRank oκ (mem_pow.mp (hDi_sub W hW) u hu)
    have hDi_H₁ : app ser i ∈ vRank H₁ :=
      vRank_mono_mem oH₁ (cH₁.limit _ (cH₁.limit κ hκH₁)) _ hDi_v2
    have hop_H₁_i : op i (app ser i) ∈ vRank H₁ := hop_H₁ hi_H₁ hDi_H₁
    have hop_in_ser : op i (app ser i) ∈ ser := hser_list.op_mem.mpr ⟨hi, rfl⟩
    have hs_op : app s (op i (app ser i)) = op i (app s (app ser i)) :=
      hBasicH₁.2.1 i hi_H₁ (app ser i) hDi_H₁ (op i (app ser i)) hop_H₁_i rfl
        i (hsub_MH₁ hi_H₁) (hs_fun.op_mem.mpr ⟨hi_H₁, (hs_fix_ω i hi).symm⟩)
        (app s (app ser i)) (hsub_MH₁ (hs_fun.app hDi_H₁)) (hs_fun.op_mem.mpr ⟨hDi_H₁, rfl⟩)
        (app s (op i (app ser i))) (hsub_MH₁ (hs_fun.app hop_H₁_i))
          (hs_fun.op_mem.mpr ⟨hop_H₁_i, rfl⟩)
    have hop_sDi : op i (app s (app ser i)) ∈ ser := by
      have h1 := (hBasicH₁.2.2 (op i (app ser i)) hop_H₁_i ser hser_H₁
        (app s (op i (app ser i))) (hsub_MH₁ (hs_fun.app hop_H₁_i))
          (hs_fun.op_mem.mpr ⟨hop_H₁_i, rfl⟩)
        ser (hsub_MH₁ hser_H₁) (hs_fun.op_mem.mpr ⟨hser_H₁, hs_ser.symm⟩)).mp hop_in_ser
      rwa [hs_op] at h1
    exact (hser_list.op_mem.mp hop_sDi).2
  -- 3. Combine `app s D_i = D_i` with `app s Z = liftFun κ qN Z` (`Z ⊆ κ`):
  have hpres : ∀ i, i ∈ omega V → ∀ Z, Z ⊆ κ →
      (Z ∈ app ser i ↔ liftFun κ qN Z ∈ app ser i) := by
    intro i hi Z hZ
    have hZ_H₁ : Z ∈ vRank H₁ :=
      vRank_mono_mem oH₁ (cH₁.limit κ hκH₁) Z
        ((mem_vRank_succ_iff oκ).mpr fun u hu => ord_mem_vRank oκ (hZ u hu))
    have hDi_sub : app ser i ⊆ pow κ := mem_pow.mp (hser_list.app hi)
    have hDi_H₁ : app ser i ∈ vRank H₁ :=
      vRank_mono_mem oH₁ (cH₁.limit _ (cH₁.limit κ hκH₁)) _
        ((mem_vRank_succ_iff oκ.succ).mpr fun W hW =>
          (mem_vRank_succ_iff oκ).mpr fun u hu => ord_mem_vRank oκ (mem_pow.mp (hDi_sub W hW) u hu))
    have h1 := hBasicH₁.2.2 Z hZ_H₁ (app ser i) hDi_H₁
      (app s Z) (hsub_MH₁ (hs_fun.app hZ_H₁)) (hs_fun.op_mem.mpr ⟨hZ_H₁, rfl⟩)
      (app ser i) (hsub_MH₁ hDi_H₁) (hs_fun.op_mem.mpr ⟨hDi_H₁, (hs_Di i hi).symm⟩)
    rwa [hs_lift Z hZ] at h1
  exact cross_witness_liftFun_pres_series_false oκ oH₀ oH₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ hNω hpres

/-! ## 5. Repair 2: Direct `p₀` Witness Reflection Repair (`s(p₀) = p₀` Stabilizes `b_i` and `D_i`) -/

/-- `p₀ : vRank (succ κ) → vRank (succ H₀)` lies in `vRank (succ^4 H₀)`. -/
theorem oneExtendible_witness_mem_vRank_succ4 {κ H₀ p₀ : V}
    (oκ : Ord κ) (oH₀ : Ord H₀)
    (ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀) (cp₀ : CriticalAt p₀ κ) :
    p₀ ∈ vRank (succ (succ (succ (succ H₀)))) := by
  obtain ⟨_, hκH₀, _, _, _⟩ := OneExtendible.props oκ oH₀ ep₀ cp₀
  have hsk_le : succ κ ⊆ H₀ := fun z hz => by
    rcases mem_succ.mp hz with hlt | rfl
    · exact oH₀.mem_trans hκH₀ hlt
    · exact hκH₀
  have hsk_sH₀ : succ κ ∈ succ H₀ := mem_succ.mpr ((oκ.succ.subset_iff oH₀).mp hsk_le)
  refine (mem_vRank_succ_iff oH₀.succ.succ.succ).mpr fun z hz => ?_
  obtain ⟨u, hu, rfl⟩ := ep₀.1.mem.mp hz
  have hu_H₀ : u ∈ vRank (succ H₀) := vRank_mono_mem oH₀.succ hsk_sH₀ u hu
  have hpu_H₀ : app p₀ u ∈ vRank (succ H₀) := ep₀.1.app hu
  have hup1 : up u u ∈ vRank (succ (succ H₀)) :=
    (mem_vRank_succ_iff oH₀.succ).mpr fun w hw => by
      rcases mem_up.mp hw with rfl | rfl <;> exact hu_H₀
  have hup2 : up u (app p₀ u) ∈ vRank (succ (succ H₀)) :=
    (mem_vRank_succ_iff oH₀.succ).mpr fun w hw => by
      rcases mem_up.mp hw with rfl | rfl
      · exact hu_H₀
      · exact hpu_H₀
  exact (mem_vRank_succ_iff oH₀.succ.succ).mpr fun w hw => by
    rcases mem_up.mp hw with rfl | rfl
    · exact hup1
    · exact hup2

/-- **First-Order `ZF` Theorem 3B (`fixed_p0_stabilizes_seed_and_series_and_refutes`):**
    Exact formalization of Role A/B/C's `p₀`-fixing repair of baseline Theorem 3A line 70:
    given `(κ, H₀, p₀)` and `(κ, H₁, p₁)` with `H₀ ∈ H₁`, if `s := app p₁ (selfLiftFixed κ q N)`
    satisfies `app s κ = κ`, `app s (vRank (succ (succ H₀))) = vRank (succ (succ H₀))`, and
    `app s p₀ = p₀`, then `s` fixes **every** seed `app (oneExtSeed κ p₀) i` and **every**
    ultrafilter `app (oneExtSeries κ p₀) i` (`i ∈ omega V`), yielding `False`! -/
theorem fixed_p0_stabilizes_seed_and_series_and_refutes
    {κ H₀ p₀ H₁ p₁ q c N : V}
    (oκ : Ord κ) (oH₀ : Ord H₀) (oH₁ : Ord H₁)
    (ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀) (cp₀ : CriticalAt p₀ κ)
    (ep₁ : ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁) (cp₁ : CriticalAt p₁ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hH₀H₁ : H₀ ∈ H₁) (hN : N ∈ omega V)
    (hs_κ : app (app p₁ (selfLiftFixed κ q N)) κ = κ)
    (hs_V₁ : app (app p₁ (selfLiftFixed κ q N)) (vRank (succ (succ H₀))) =
      vRank (succ (succ H₀)))
    (hs_p₀ : app (app p₁ (selfLiftFixed κ q N)) p₀ = p₀) :
    False := by
  obtain ⟨hp₁κ, hκH₁, _, cκ, cH₁⟩ := OneExtendible.props oκ oH₁ ep₁ cp₁
  obtain ⟨_, hκH₀, _, _, _⟩ := OneExtendible.props oκ oH₀ ep₀ cp₀
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.2⟩
  let qN := selfLiftFixed κ q N
  let s := app p₁ qN
  obtain ⟨_, _, hgood_all⟩ := selfLiftFixed_smallRowGood_and_crit cκ hωReg eq cqc hcκ
  obtain ⟨hqN_fun, hqN_good, _, _⟩ := hgood_all N hN
  obtain ⟨hs_fun, _, hTraceH₁, _, hs_lift⟩ :=
    pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa oκ oH₁ ep₁ cp₁ eq cqc hcκ hN hs_κ
  -- Push `SmallRowGood κ (smallRecord κ) qN` and `BasicHomMapM` along `ep₁`:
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
  have hBasicκ : BasicHomMapM (vRank (succ κ)) (vRank κ) qN :=
    (selfLiftFixed_structural_hom cκ hωReg eq N hN).2.1
  have hBasicH₁ : BasicHomMapM (vRank (succ H₁)) (vRank H₁) s := by
    have h1 := (UP.emb2 (p := fun M a b => BasicHomMapM M a b)
      (UP.basicHomMapM UT.last.old .last) hMκ hMH₁ ep₁ hvκM hqN_M).mp hBasicκ
    rwa [hp_vκ] at h1
  obtain ⟨hsTests, _⟩ := hsGood.2.2 cH₁ κ hκH₁ hs_κ
  obtain ⟨hsKW, _⟩ := hsTests cκ.thin
  -- Set `V₁ := vRank (succ (succ H₀)) ∈ vRank H₁`:
  let V₁ := vRank (succ (succ H₀))
  have hs2H₀_H₁ : succ (succ H₀) ∈ H₁ := cH₁.limit _ (cH₁.limit H₀ hH₀H₁)
  have hs4H₀_H₁ : succ (succ (succ (succ H₀))) ∈ H₁ :=
    cH₁.limit _ (cH₁.limit _ hs2H₀_H₁)
  have hV₁_H₁ : V₁ ∈ vRank H₁ := vRank_mem_vRank oH₁ hs2H₀_H₁
  have hp₀_H₁ : p₀ ∈ vRank H₁ :=
    vRank_mono_mem oH₁ hs4H₀_H₁ p₀ (oneExtendible_witness_mem_vRank_succ4 oκ oH₀ ep₀ cp₀)
  have hκ_H₁ : κ ∈ vRank H₁ := ord_mem_vRank oH₁ hκH₁
  have hsub_MH₁ : ∀ {u : V}, u ∈ vRank H₁ → u ∈ vRank (succ H₁) :=
    fun {u} hu => vRank_mono_mem oH₁.succ (self_mem_succ H₁) u hu
  have hDom_p₀ : ∀ W, W ⊆ κ → W ∈ vRank (succ κ) :=
    fun W hW => (mem_vRank_succ_iff oκ).mpr fun u hu => ord_mem_vRank oκ (hW u hu)
  have hCod_V₁ : vRank (succ H₀) ⊆ V₁ :=
    fun u hu => vRank_mono_mem oH₀.succ.succ (self_mem_succ (succ H₀)) u hu
  have hsk_le : succ κ ⊆ H₀ := fun z hz => by
    rcases mem_succ.mp hz with hlt | rfl
    · exact oH₀.mem_trans hκH₀ hlt
    · exact hκH₀
  have hsk_sH₀ : succ κ ∈ succ H₀ := mem_succ.mpr ((oκ.succ.subset_iff oH₀).mp hsk_le)
  have hPow_V₁ : ∀ W, W ⊆ κ → W ∈ V₁ :=
    fun W hW => hCod_V₁ _ (vRank_mono_mem oH₀.succ hsk_sH₀ W (hDom_p₀ W hW))
  obtain ⟨_, hb0, hb_inH₀, hs_app, hb_step, hs_each, _, _⟩ := oneExtSeries_spec oκ oH₀ ep₀ cp₀
  -- Trace preservation whenever `y ∈ H₀` has `app s y = y`:
  have hs_trace_fix : ∀ y, y ∈ H₀ → app s y = y → app s (trace p₀ κ y) = trace p₀ κ y := by
    intro y hy hfy
    have hy_H₁ : y ∈ vRank H₁ := ord_mem_vRank oH₁ (oH₁.mem_trans hH₀H₁ hy)
    let D := trace p₀ κ y
    have hD_H₁ : D ∈ vRank H₁ :=
      vRank_mono_mem oH₁ (cH₁.limit _ (cH₁.limit κ hκH₁)) D
        ((mem_vRank_succ_iff oκ.succ).mpr fun W hW =>
          hDom_p₀ W (mem_trace.mp hW).1)
    have hTrD : IsTraceIn V₁ p₀ κ y D :=
      (isTraceIn_iff hPow_V₁ ep₀.1 hDom_p₀ hCod_V₁).mpr rfl
    have hTr_sD : IsTraceIn V₁ p₀ κ y (app s D) :=
      hTraceH₁ V₁ hV₁_H₁ p₀ hp₀_H₁ κ hκ_H₁ y hy_H₁ D hD_H₁ hTrD
        V₁ (hsub_MH₁ hV₁_H₁) (hs_fun.op_mem.mpr ⟨hV₁_H₁, hs_V₁.symm⟩)
        p₀ (hsub_MH₁ hp₀_H₁) (hs_fun.op_mem.mpr ⟨hp₀_H₁, hs_p₀.symm⟩)
        κ (hsub_MH₁ hκ_H₁) (hs_fun.op_mem.mpr ⟨hκ_H₁, hs_κ.symm⟩)
        y (hsub_MH₁ hy_H₁) (hs_fun.op_mem.mpr ⟨hy_H₁, hfy.symm⟩)
        (app s D) (hsub_MH₁ (hs_fun.app hD_H₁)) (hs_fun.op_mem.mpr ⟨hD_H₁, rfl⟩)
    exact (isTraceIn_iff hPow_V₁ ep₀.1 hDom_p₀ hCod_V₁).mp hTr_sD
  -- `omega_induction` proving `∀ i ∈ omega V, app s b_i = b_i`:
  have dFixB : D₁ (fun i => app s (app (oneExtSeed κ p₀) i) = app (oneExtSeed κ p₀) i) := by
    unfold s qN selfLiftFixed qFixedCuts fixedCutIterTower iterOrdSeq oneExtSeed; definable
  have hs_bi : ∀ i, i ∈ omega V → app s (app (oneExtSeed κ p₀) i) = app (oneExtSeed κ p₀) i := by
    refine omega_induction _ dFixB ?_ ?_
    · rw [hb0]; exact hs_κ
    · intro i hi ih
      have hDi_fix : app s (app (oneExtSeries κ p₀) i) = app (oneExtSeries κ p₀) i := by
        rw [hs_app i hi]
        exact hs_trace_fix _ (hb_inH₀ i hi) ih
      have hkr_comm := (hsKW (app (oneExtSeries κ p₀) i) (hs_each i hi)).2.2
      rw [hb_step i hi, hkr_comm, hDi_fix]
  have hs_Di : ∀ i, i ∈ omega V →
      app s (app (oneExtSeries κ p₀) i) = app (oneExtSeries κ p₀) i := by
    intro i hi
    rw [hs_app i hi]
    exact hs_trace_fix _ (hb_inH₀ i hi) (hs_bi i hi)
  have hpres : ∀ i, i ∈ omega V → ∀ Z, Z ⊆ κ →
      (Z ∈ app (oneExtSeries κ p₀) i ↔
        liftFun κ qN Z ∈ app (oneExtSeries κ p₀) i) := by
    intro i hi Z hZ
    have hZ_H₁ : Z ∈ vRank H₁ :=
      vRank_mono_mem oH₁ (cH₁.limit κ hκH₁) Z (hDom_p₀ Z hZ)
    have hDi_sub : app (oneExtSeries κ p₀) i ⊆ pow κ := mem_pow.mp (KW_sub κ κ _ (hs_each i hi))
    have hDi_H₁ : app (oneExtSeries κ p₀) i ∈ vRank H₁ :=
      vRank_mono_mem oH₁ (cH₁.limit _ (cH₁.limit κ hκH₁)) _
        ((mem_vRank_succ_iff oκ.succ).mpr fun W hW => hDom_p₀ W (mem_pow.mp (hDi_sub W hW)))
    have h1 := hBasicH₁.2.2 Z hZ_H₁ (app (oneExtSeries κ p₀) i) hDi_H₁
      (app s Z) (hsub_MH₁ (hs_fun.app hZ_H₁)) (hs_fun.op_mem.mpr ⟨hZ_H₁, rfl⟩)
      (app (oneExtSeries κ p₀) i) (hsub_MH₁ hDi_H₁)
        (hs_fun.op_mem.mpr ⟨hDi_H₁, (hs_Di i hi).symm⟩)
    rwa [hs_lift Z hZ] at h1
  exact cross_witness_liftFun_pres_series_false oκ oH₀ oH₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ hN hpres

/-- **First-Order `ZF` Theorem 4 (`no_arbHigh_1extendible_trAmenable_witness_OD_vRankSucc`):**
    Under `ArbHighOneExtendible κ` and `FirstOrderTRAmenable κ`, **no** 1-extendible embedding `p₀`
    at `κ` (`(κ, H₀, p₀)`) can be uniquely defined inside `(vRank α₀, ∈)` (`Ord α₀`, arbitrarily
    high in `Ord`) by any 3-variable formula `φ₃ : Formula Var3` from any `A₀ ⊆ vRank κ` and any
    `θ₀ ∈ α₀` (`⊢ False`, zero `AC`, zero `DC`)! -/
theorem no_arbHigh_1extendible_trAmenable_witness_OD_vRankSucc
    {κ H₀ p₀ A₀ α₀ θ₀ : V}
    (φ₃ : Formula Var3)
    (hArb : ArbHighOneExtendible κ)
    (oH₀ : Ord H₀)
    (ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀) (cp₀ : CriticalAt p₀ κ)
    (hTR : FirstOrderTRAmenable κ)
    (oα₀ : Ord α₀) (hA₀ : A₀ ⊆ vRank κ) (hθ₀ : θ₀ ∈ α₀)
    (hp₀_in : p₀ ∈ vRank α₀)
    (hA_in : A₀ ∈ vRank α₀) (hθ_in : θ₀ ∈ vRank α₀)
    (h_uniq : ∀ y, y ∈ vRank α₀ →
      (y = p₀ ↔ φ₃.sat (vRank α₀) (env3 y A₀ θ₀))) :
    False := by
  have oκ : Ord κ := hArb.1
  -- Pick `τ := bin α₀ (succ H₀)` so `(H₁, p₁)` lies strictly above BOTH `α₀` and `H₀`:
  let τ := bin α₀ (succ H₀)
  have oτ : Ord τ := ord_bin_of_ord158 oα₀ oH₀.succ
  obtain ⟨H₁, p₁, oH₁, hτH₁, ep₁, cp₁⟩ := hArb.2 τ oτ
  obtain ⟨hp₁κ, _, _, cκ, cH₁⟩ := OneExtendible.props oκ oH₁ ep₁ cp₁
  have hMH₁ : IsVModel (vRank (succ H₁)) := Or.inr ⟨H₁, cH₁, rfl⟩
  have hα₀H₁ : α₀ ∈ H₁ :=
    oH₁.subset_mem oα₀ hτH₁ (fun z hz => mem_bin.mpr (.inl hz))
  have hsH₀H₁ : succ H₀ ∈ H₁ :=
    oH₁.subset_mem oH₀.succ hτH₁ (fun z hz => mem_bin.mpr (.inr hz))
  have hH₀H₁ : H₀ ∈ H₁ := oH₁.mem_trans hsH₀H₁ (self_mem_succ H₀)
  have hs2H₀H₁ : succ (succ H₀) ∈ H₁ := cH₁.limit _ hsH₀H₁
  have hθ₀H₁ : θ₀ ∈ H₁ := oH₁.mem_trans hα₀H₁ hθ₀
  obtain ⟨q, c, eq, cqc, hcκ, h_amen⟩ := hTR A₀ hA₀
  -- Simultaneously stabilize `(κ, A₀, α₀, θ₀, succ (succ H₀))` from a common `N ∈ omega V` onward:
  obtain ⟨M₁, hM₁, hRec⟩ :=
    oneExtendible_trAmenable_fixed_kappa_recovers_subset oκ oH₁ ep₁ cp₁ eq hA₀ h_amen
  obtain ⟨M₂, hM₂, hFix_α₀⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH₁ ep₁ cp₁ eq α₀ hα₀H₁
  obtain ⟨M₃, hM₃, hFix_θ₀⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH₁ ep₁ cp₁ eq θ₀ hθ₀H₁
  obtain ⟨M₄, hM₄, hFix_s2H₀⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH₁ ep₁ cp₁ eq (succ (succ H₀)) hs2H₀H₁
  obtain ⟨_, h12, h1_12, h2_12⟩ := ord_bin_in_of_mem ord_omega hM₁ hM₂
  obtain ⟨_, h34, h3_34, h4_34⟩ := ord_bin_in_of_mem ord_omega hM₃ hM₄
  obtain ⟨_, hNω, h12_N, h34_N⟩ := ord_bin_in_of_mem ord_omega h12 h34
  let N := bin (bin M₁ M₂) (bin M₃ M₄)
  obtain ⟨hs_fun, hs_κ, _, hs_A, hVRankH₁, hBasicH₁, _, _⟩ :=
    hRec N hNω (fun z hz => h12_N z (h1_12 z hz))
  let qN := selfLiftFixed κ q N
  let s := app p₁ qN
  have hs_α₀ : app s α₀ = α₀ := hFix_α₀ N hNω (fun z hz => h12_N z (h2_12 z hz))
  have hs_θ₀ : app s θ₀ = θ₀ := hFix_θ₀ N hNω (fun z hz => h34_N z (h3_34 z hz))
  have hs_s2H₀ : app s (succ (succ H₀)) = succ (succ H₀) :=
    hFix_s2H₀ N hNω (fun z hz => h34_N z (h4_34 z hz))
  have hsub_MH₁ : ∀ {u : V}, u ∈ vRank H₁ → u ∈ vRank (succ H₁) :=
    fun {u} hu => vRank_mono_mem oH₁.succ (self_mem_succ H₁) u hu
  have hvα₀_H₁ : vRank α₀ ∈ vRank H₁ := vRank_mem_vRank oH₁ hα₀H₁
  have hs_vα₀ : app s (vRank α₀) = vRank α₀ := by
    have h := (hVRankH₁ α₀ hα₀H₁ (vRank α₀) hvα₀_H₁
      ((isVRankM_iff hMH₁ oα₀ (hsub_MH₁ (ord_mem_vRank oH₁ hα₀H₁)) (hsub_MH₁ hvα₀_H₁)).mpr rfl)
      α₀ (hsub_MH₁ (ord_mem_vRank oH₁ hα₀H₁))
        (hs_fun.op_mem.mpr ⟨ord_mem_vRank oH₁ hα₀H₁, hs_α₀.symm⟩)
      (app s (vRank α₀)) (hsub_MH₁ (hs_fun.app hvα₀_H₁))
        (hs_fun.op_mem.mpr ⟨hvα₀_H₁, rfl⟩)).2
    exact (isVRankM_iff hMH₁ oα₀ (hsub_MH₁ (ord_mem_vRank oH₁ hα₀H₁))
      (hsub_MH₁ (hs_fun.app hvα₀_H₁))).mp h
  have hv2H₀_H₁ : vRank (succ (succ H₀)) ∈ vRank H₁ := vRank_mem_vRank oH₁ hs2H₀H₁
  have hs_V₁ : app s (vRank (succ (succ H₀))) = vRank (succ (succ H₀)) := by
    have h := (hVRankH₁ (succ (succ H₀)) hs2H₀H₁ (vRank (succ (succ H₀))) hv2H₀_H₁
      ((isVRankM_iff hMH₁ oH₀.succ.succ (hsub_MH₁ (ord_mem_vRank oH₁ hs2H₀H₁))
        (hsub_MH₁ hv2H₀_H₁)).mpr rfl)
      (succ (succ H₀)) (hsub_MH₁ (ord_mem_vRank oH₁ hs2H₀H₁))
        (hs_fun.op_mem.mpr ⟨ord_mem_vRank oH₁ hs2H₀H₁, hs_s2H₀.symm⟩)
      (app s (vRank (succ (succ H₀)))) (hsub_MH₁ (hs_fun.app hv2H₀_H₁))
        (hs_fun.op_mem.mpr ⟨hv2H₀_H₁, rfl⟩)).2
    exact (isVRankM_iff hMH₁ oH₀.succ.succ (hsub_MH₁ (ord_mem_vRank oH₁ hs2H₀H₁))
      (hsub_MH₁ (hs_fun.app hv2H₀_H₁))).mp h
  -- Push `Sat3MapM φ₃` along `ep₁` to deduce `app s p₀ = p₀`:
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.2⟩
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hvκM : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hqN_fun : IsFun qN (vRank κ) (vRank κ) :=
    (selfLiftFixed_isFun_and_eval cκ hωReg eq N hNω).1
  have hqN_M : qN ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hqN_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hx (hqN_fun.app hx)
  have hp_vκ : app p₁ (vRank κ) = vRank H₁ := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH₁ ep₁ hκM hvκM).mp
      ((isVRankM_iff hMκ oκ hκM hvκM).mpr rfl)
    rw [hp₁κ] at h1
    exact (isVRankM_iff hMH₁ oH₁ (ord_mem_vRank oH₁.succ (self_mem_succ H₁))
      (ep₁.1.app hvκM)).mp h1
  let φ₄_dummy : Formula Var4 := .eq none none
  have hSat3κ : Sat3MapM φ₃ (vRank (succ κ)) (vRank κ) qN :=
    (selfLiftFixed_preserves_sat3_and_sat4 φ₃ φ₄_dummy cκ hωReg eq N hNω).1
  have hSat3H₁ : Sat3MapM φ₃ (vRank (succ H₁)) (vRank H₁) s := by
    have h1 := (UP.emb2 (p := fun M a b => Sat3MapM φ₃ M a b)
      (UP.sat3MapM φ₃ UT.last.old .last) hMκ hMH₁ ep₁ hvκM hqN_M).mp hSat3κ
    rwa [hp_vκ] at h1
  have hp₀_H₁ : p₀ ∈ vRank H₁ := vRank_mono_mem oH₁ hα₀H₁ p₀ hp₀_in
  have hA_H₁ : A₀ ∈ vRank H₁ := vRank_mono_mem oH₁ hα₀H₁ A₀ hA_in
  have hθ_H₁ : θ₀ ∈ vRank H₁ := vRank_mono_mem oH₁ hα₀H₁ θ₀ hθ_in
  have hs_p₀_α₀ : app s p₀ ∈ vRank α₀ :=
    (hBasicH₁.2.2 p₀ hp₀_H₁ (vRank α₀) hvα₀_H₁
      (app s p₀) (hsub_MH₁ (hs_fun.app hp₀_H₁)) (hs_fun.op_mem.mpr ⟨hp₀_H₁, rfl⟩)
      (vRank α₀) (hsub_MH₁ hvα₀_H₁) (hs_fun.op_mem.mpr ⟨hvα₀_H₁, hs_vα₀.symm⟩)).mp hp₀_in
  have hsat_p₀ : φ₃.sat (vRank α₀) (env3 p₀ A₀ θ₀) := (h_uniq p₀ hp₀_in).mp rfl
  have hsat_sp₀ : φ₃.sat (vRank α₀) (env3 (app s p₀) A₀ θ₀) :=
    (hSat3H₁ (vRank α₀) hvα₀_H₁ p₀ hp₀_in A₀ hA_in θ₀ hθ_in
      (vRank α₀) (hsub_MH₁ hvα₀_H₁) (hs_fun.op_mem.mpr ⟨hvα₀_H₁, hs_vα₀.symm⟩)
      (app s p₀) (hsub_MH₁ (hs_fun.app hp₀_H₁)) (hs_fun.op_mem.mpr ⟨hp₀_H₁, rfl⟩)
      A₀ (hsub_MH₁ hA_H₁) (hs_fun.op_mem.mpr ⟨hA_H₁, hs_A.symm⟩)
      θ₀ (hsub_MH₁ hθ_H₁) (hs_fun.op_mem.mpr ⟨hθ_H₁, hs_θ₀.symm⟩)).mp hsat_p₀
  have hs_p₀ : app s p₀ = p₀ := (h_uniq (app s p₀) hs_p₀_α₀).mpr hsat_sp₀
  exact fixed_p0_stabilizes_seed_and_series_and_refutes oκ oH₀ oH₁ ep₀ cp₀ ep₁ cp₁
    eq cqc hcκ hH₀H₁ hNω hs_κ hs_V₁ hs_p₀

/-- **First-Order `ZF` Theorem 5 (`arbHigh_1extendible_trAmenable_exists_non_OD_in_vRank_succ5`):**
    Under `ArbHighOneExtendible κ` and `FirstOrderTRAmenable κ`, there exists an explicit set
    `S ∈ V_{κ+5}` (`S = oneExtSeries κ p₀`) that escapes global `OD(V_{κ+1})` across **every**
    3-variable formula `φ₃ : Formula Var3`, **every** ordinal reflection height `α₀` (`Ord α₀`),
    **every** `A₀ ⊆ vRank κ`, and **every** `θ₀ ∈ α₀` (refuting `V = HOD(V_{κ+1})` and
    `V = L(V_{κ+1})` already inside `V_{κ+5}` in pure `ZF`, zero `AC`, zero `DC`)! -/
theorem arbHigh_1extendible_trAmenable_exists_non_OD_in_vRank_succ5 {κ : V}
    (hArb : ArbHighOneExtendible κ) (hTR : FirstOrderTRAmenable κ) :
    ∃ S, S ∈ vRank (succ (succ (succ (succ (succ κ))))) ∧
      ∀ (φ₃ : Formula Var3) (α₀ A₀ θ₀ : V),
        Ord α₀ → A₀ ⊆ vRank κ → θ₀ ∈ α₀ →
        S ∈ vRank α₀ → A₀ ∈ vRank α₀ → θ₀ ∈ vRank α₀ →
        ¬ (∀ y, y ∈ vRank α₀ → (y = S ↔ φ₃.sat (vRank α₀) (env3 y A₀ θ₀))) := by
  obtain ⟨H₀, p₀, oH₀, _, ep₀, cp₀⟩ := hArb.2 ∅ ord_empty
  refine ⟨oneExtSeries κ p₀, (oneExtendible_series_mem_vRank_succ5 hArb.1 oH₀ ep₀ cp₀).1,
    fun φ₃ α₀ A₀ θ₀ oα₀ hA₀ hθ₀ hS_in hA_in hθ_in h_uniq => ?_⟩
  exact no_arbHigh_1extendible_trAmenable_series_OD_vRankSucc φ₃
    hArb oH₀ ep₀ cp₀ hTR oα₀ hA₀ hθ₀ hS_in hA_in hθ_in h_uniq

end

/-! ## 6. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.flipSet_symDiff_eq_movedSet_selfLiftFixed
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c N : V,
      ClosedRank κ →
      (∀ g, IsFun g (omega V) κ →
        Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ) →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ → N ∈ omega V →
      let qN := selfLiftFixed κ q N
      liftFun κ qN (flipSet κ qN) ⊆ κ ∧
      symDiff (flipSet κ qN) (liftFun κ qN (flipSet κ qN)) = movedSet qN κ := by
  letI := m.modelsZF.interface
  intro κ q c N cκ hωReg eq cqc hcκ hN
  exact _root_.Bk.flipSet_symDiff_eq_movedSet_selfLiftFixed cκ hωReg eq cqc hcκ hN

theorem ModelsZFAxioms.pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ p₁ q c N : V,
      Ord κ → Ord H₁ → ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁ → CriticalAt p₁ κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ → N ∈ omega V →
      app (app p₁ (selfLiftFixed κ q N)) κ = κ →
      let qN := selfLiftFixed κ q N
      let s := app p₁ qN
      IsFun s (vRank H₁) (vRank H₁) ∧
      (∀ x, x ∈ vRank κ → app s x = app qN x) ∧
      (∀ Z, Z ⊆ κ → app s Z = liftFun κ qN Z) := by
  letI := m.modelsZF.interface
  intro κ H₁ p₁ q c N oκ oH₁ ep₁ cp₁ eq cqc hcκ hN hfixκ
  obtain ⟨h1, _, _, h2, h3⟩ :=
    _root_.Bk.pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa oκ oH₁ ep₁ cp₁ eq cqc hcκ hN hfixκ
  exact ⟨h1, h2, h3⟩

theorem ModelsZFAxioms.no_arbHigh_1extendible_trAmenable_series_OD_vRankSucc
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (φ₃ : Formula Var3) (κ H₀ p₀ A₀ α₀ θ₀ : V),
      ArbHighOneExtendible κ → Ord H₀ →
      ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀ → CriticalAt p₀ κ →
      FirstOrderTRAmenable κ →
      Ord α₀ → A₀ ⊆ vRank κ → θ₀ ∈ α₀ →
      oneExtSeries κ p₀ ∈ vRank α₀ → A₀ ∈ vRank α₀ → θ₀ ∈ vRank α₀ →
      (∀ y, y ∈ vRank α₀ →
        (y = oneExtSeries κ p₀ ↔ φ₃.sat (vRank α₀) (env3 y A₀ θ₀))) →
      False := by
  letI := m.modelsZF.interface
  intro φ₃ κ H₀ p₀ A₀ α₀ θ₀ hArb oH₀ ep₀ cp₀ hTR oα₀ hA₀ hθ₀ hS_in hA_in hθ_in h_uniq
  exact _root_.Bk.no_arbHigh_1extendible_trAmenable_series_OD_vRankSucc φ₃
    hArb oH₀ ep₀ cp₀ hTR oα₀ hA₀ hθ₀ hS_in hA_in hθ_in h_uniq

theorem ModelsZFAxioms.no_arbHigh_1extendible_trAmenable_witness_OD_vRankSucc
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (φ₃ : Formula Var3) (κ H₀ p₀ A₀ α₀ θ₀ : V),
      ArbHighOneExtendible κ → Ord H₀ →
      ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀ → CriticalAt p₀ κ →
      FirstOrderTRAmenable κ →
      Ord α₀ → A₀ ⊆ vRank κ → θ₀ ∈ α₀ →
      p₀ ∈ vRank α₀ → A₀ ∈ vRank α₀ → θ₀ ∈ vRank α₀ →
      (∀ y, y ∈ vRank α₀ →
        (y = p₀ ↔ φ₃.sat (vRank α₀) (env3 y A₀ θ₀))) →
      False := by
  letI := m.modelsZF.interface
  intro φ₃ κ H₀ p₀ A₀ α₀ θ₀ hArb oH₀ ep₀ cp₀ hTR oα₀ hA₀ hθ₀ hp₀_in hA_in hθ_in h_uniq
  exact _root_.Bk.no_arbHigh_1extendible_trAmenable_witness_OD_vRankSucc φ₃
    hArb oH₀ ep₀ cp₀ hTR oα₀ hA₀ hθ₀ hp₀_in hA_in hθ_in h_uniq

theorem ModelsZFAxioms.arbHigh_1extendible_trAmenable_exists_non_OD_in_vRank_succ5
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V,
      ArbHighOneExtendible κ → FirstOrderTRAmenable κ →
      ∃ S, S ∈ vRank (succ (succ (succ (succ (succ κ))))) ∧
        ∀ (φ₃ : Formula Var3) (α₀ A₀ θ₀ : V),
          Ord α₀ → A₀ ⊆ vRank κ → θ₀ ∈ α₀ →
          S ∈ vRank α₀ → A₀ ∈ vRank α₀ → θ₀ ∈ vRank α₀ →
          ¬ (∀ y, y ∈ vRank α₀ → (y = S ↔ φ₃.sat (vRank α₀) (env3 y A₀ θ₀))) := by
  letI := m.modelsZF.interface
  intro κ hArb hTR
  exact _root_.Bk.arbHigh_1extendible_trAmenable_exists_non_OD_in_vRank_succ5 hArb hTR

end Bk
