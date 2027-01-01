import OneExtendibleGlobalHODReflectionCliff

/-!
# End-to-End First-Order `ZF` Ketonen Seed Upper Bound `∀ i ∈ ω^V, succ b_i < Θ(V_{κ+1})` (Zero Choice!), `AC_ω(V_{κ+1})` vs. `AC_ω(V_{κ+2})` Split, & `ZF + DC_ω` Hull Ceiling Cliff `K_H ≤ sup_i (succ b_i) < Θ(V_{κ+1})` (`K_H = Θ(V_{κ+1}) ⊢ False`) (`Wave 51 Gen-159`, `v2.54.0-gen159`, `LW-485`..`LW-487`)

17th `extendible_cliff/` End-to-End First-Order `ZF` Module (`OneExtendibleKHThetaVkPlusOneGapCliff.lean`) —
92nd Adversarial Structural Audit (`LW-486`). All theorems hold over arbitrary first-order models
`[ZF V]` / `Bk.ModelsZFAxioms V` of `ZF`.

## Audit Findings & Main Theorems
1. **Pure Choiceless `ZF` Ketonen Seed Upper Bound (`oneExtendible_seed_lt_theta_vRank_succ`, Zero `AC`, Zero `DC`!)**:
   - **92nd Audit (`LW-486`, Audit 1)**: Clarifies `one_extendible_totally_reinhardt_boundaries.md` line 35:
     in choiceless `ZF` without `DC_ω`, bare `Ultra κ E` need not have a well-founded ultrapower
     `(funcs κ κ, fRel κ E)`, whereas `KW κ κ` builds `WFOn (funcs κ κ) (fRel κ E)` directly into its
     definition (`fWF` / `trace_mem_KW` / `kSum_mem_KW`).
   - Even better, bypassing `otp(κ^κ / E)` completely: we prove `KRel_trans` (`KRel κ κ` is transitive
     via `kCompose_valid` and `kSum_compose`), deduce exact predecessor representation
     `∀ α ∈ app (kRank κ κ) E, ∃ D ∈ KW κ κ, KRel κ κ D E ∧ app (kRank κ κ) D = α`, trim `w` to
     `w' := graph (kValid κ κ w) (app w) ∈ vRank (succ κ) = V_{κ+1}`, and construct an explicit
     choiceless surjection **`Onto f W (succ (app (oneExtSeed κ p) i))`** from `W ⊆ vRank (succ κ)`
     for **every** `i ∈ omega V` (**zero `AC`, zero `DC`**!).
2. **`DependentChoiceOmega`, `CountableChoiceOn`, Monotone Pullback, & `DC_ω → ∀ X, AC_ω(X)`**:
   - Proves `countableChoiceOn_mono` (`X ⊆ Y → CountableChoiceOn Y → CountableChoiceOn X`, in
     particular `CountableChoiceOn (vRank (succ (succ κ))) → CountableChoiceOn (vRank (succ κ))`) and
     `dcOmega_imp_countableChoiceOn` (`DependentChoiceOmega → ∀ X, CountableChoiceOn X`).
3. **`AC_ω(V_{κ+1})` `K_H`-Cover Refutation (`no_1extendible_trAmenable_acOmegaVk1_OD_surjection_covers_seeds`, `⊢ False`)**:
   - Under `OneExtendible κ`, `FirstOrderTRAmenable κ`, and **only `CountableChoiceOn (vRank (succ κ))`**
     (`AC_ω(V_{κ+1})`), **no** `OD^{< H}(V_{κ+1})` partial functional relation `φ₄ : Formula Var4`
     inside `(vRank α₀, ∈)` (`α₀ ∈ H`, `A₀ ⊆ vRank κ`, `θ₀ ∈ H`) can map subsets `X ∈ vRank (succ κ)`
     onto all seeds `app (oneExtSeed κ p) i` (`⊢ False`) — proving **`K_H ≤ sup_{i ∈ ω^V} (succ b_i)`**!
4. **`AC_ω(V_{κ+2})` Flat-Coded Prewellorder Gluing & `DC_ω` Strict Gap Theorem 3B
   (`oneExtendible_acOmegaVk2_seed_sup_lt_theta_vRank_succ` &
   `oneExtendible_trAmenable_dcOmega_strict_gap_KH_lt_theta_vRank_succ`)**:
   - Encodes any surjection `Onto f W γ` (`W ⊆ vRank (succ κ)`, `Ord γ`) via `flatPair` into a single
     element `flatPWOCode κ W f ∈ vRank (succ (succ κ)) = V_{κ+2}` that decodes canonically (zero Choice!)
     back to `Onto (rank (domFlat κ P) (ltFlat P)) (domFlat κ P) γ`.
   - Under `CountableChoiceOn (vRank (succ (succ κ)))` (`AC_ω(V_{κ+2})`, hence under `DependentChoiceOmega`),
     glues the `ω^V`-many flat-coded prewellorders into **one** explicit surjection
     `Onto Fstar Wstar (sup_{i ∈ ω^V} succ b_i)` with `Wstar ⊆ vRank (succ κ)` (`sup_i (succ b_i) < Θ(V_{κ+1})`),
     while simultaneously proving that **no** `OD^{< H}(V_{κ+1})` partial functional relation from
     `vRank (succ κ)` can cover `sup_i (succ b_i)` — establishing **`K_H ≤ sup_i (succ b_i) < Θ(V_{κ+1})`**
     and refuting **`K_H = Θ(V_{κ+1})`** (`⊢ False`) across all models of `ZF + DC_ω`!
-/

set_option autoImplicit false

namespace Bk

noncomputable section

variable {V : Type} [ZF V]

/-! ## 1. Flat-Pair Injection `V_{κ+1} × V_{κ+1} ↪ V_{κ+1}` -/

/-- Flat-pair coding `(x, y) ↦ ({∅} × x) ∪ ({succ ∅} × y)` mapping `V_{κ+1} × V_{κ+1} ↪ V_{κ+1}`. -/
def flatPair (x y : V) : V :=
  bin (repl x (op ∅)) (repl y (op (succ ∅)))

theorem flatPair_df {Γ : Ctx V} {x y : Γ.I → V} (dx : DT Γ x) (dy : DT Γ y) :
    DT Γ (fun i => flatPair (x i) (y i)) := by
  unfold flatPair; definable

theorem flatPair_mem_vRankSucc {κ x y : V} (cκ : ClosedRank κ)
    (hx : x ∈ vRank (succ κ)) (hy : y ∈ vRank (succ κ)) :
    flatPair x y ∈ vRank (succ κ) := by
  have h0 : (∅ : V) ∈ vRank κ :=
    ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem empty_mem_omega)
  have h1 : succ ∅ ∈ vRank κ :=
    ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem (succ_mem_omega empty_mem_omega))
  have hx' : x ⊆ vRank κ := (mem_vRank_succ_iff cκ.ord).mp hx
  have hy' : y ⊆ vRank κ := (mem_vRank_succ_iff cκ.ord).mp hy
  refine (mem_vRank_succ_iff cκ.ord).mpr fun z hz => ?_
  rcases mem_bin.mp hz with hz0 | hz1
  · obtain ⟨u, hu, rfl⟩ := (mem_repl (by definable)).mp hz0
    exact vRank_limit_op cκ.ord cκ.omega_mem cκ.limit h0 (hx' u hu)
  · obtain ⟨v, hv, rfl⟩ := (mem_repl (by definable)).mp hz1
    exact vRank_limit_op cκ.ord cκ.omega_mem cκ.limit h1 (hy' v hv)

theorem flatPair_inj {x₁ y₁ x₂ y₂ : V} (h : flatPair x₁ y₁ = flatPair x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h0_ne_1 : (∅ : V) ≠ succ ∅ := fun heq => not_mem_empty ∅ (heq.symm ▸ self_mem_succ ∅)
  have hx : x₁ = x₂ := by
    apply ext; intro u
    have hiff : op ∅ u ∈ flatPair x₁ y₁ ↔ op ∅ u ∈ flatPair x₂ y₂ := h ▸ Iff.rfl
    constructor
    · intro hu
      have hm : op ∅ u ∈ flatPair x₂ y₂ :=
        hiff.mp (mem_bin.mpr (.inl ((mem_repl (by definable)).mpr ⟨u, hu, rfl⟩)))
      rcases mem_bin.mp hm with hm0 | hm1
      · obtain ⟨u', hu', he⟩ := (mem_repl (by definable)).mp hm0
        exact (op_inj he).2 ▸ hu'
      · obtain ⟨_, _, he⟩ := (mem_repl (by definable)).mp hm1
        exact (h0_ne_1 (op_inj he).1).elim
    · intro hu
      have hm : op ∅ u ∈ flatPair x₁ y₁ :=
        hiff.mpr (mem_bin.mpr (.inl ((mem_repl (by definable)).mpr ⟨u, hu, rfl⟩)))
      rcases mem_bin.mp hm with hm0 | hm1
      · obtain ⟨u', hu', he⟩ := (mem_repl (by definable)).mp hm0
        exact (op_inj he).2 ▸ hu'
      · obtain ⟨_, _, he⟩ := (mem_repl (by definable)).mp hm1
        exact (h0_ne_1 (op_inj he).1).elim
  have hy : y₁ = y₂ := by
    apply ext; intro v
    have hiff : op (succ ∅) v ∈ flatPair x₁ y₁ ↔ op (succ ∅) v ∈ flatPair x₂ y₂ := h ▸ Iff.rfl
    constructor
    · intro hv
      have hm : op (succ ∅) v ∈ flatPair x₂ y₂ :=
        hiff.mp (mem_bin.mpr (.inr ((mem_repl (by definable)).mpr ⟨v, hv, rfl⟩)))
      rcases mem_bin.mp hm with hm0 | hm1
      · obtain ⟨_, _, he⟩ := (mem_repl (by definable)).mp hm0
        exact (h0_ne_1 (op_inj he).1.symm).elim
      · obtain ⟨v', hv', he⟩ := (mem_repl (by definable)).mp hm1
        exact (op_inj he).2 ▸ hv'
    · intro hv
      have hm : op (succ ∅) v ∈ flatPair x₁ y₁ :=
        hiff.mpr (mem_bin.mpr (.inr ((mem_repl (by definable)).mpr ⟨v, hv, rfl⟩)))
      rcases mem_bin.mp hm with hm0 | hm1
      · obtain ⟨_, _, he⟩ := (mem_repl (by definable)).mp hm0
        exact (h0_ne_1 (op_inj he).1.symm).elim
      · obtain ⟨v', hv', he⟩ := (mem_repl (by definable)).mp hm1
        exact (op_inj he).2 ▸ hv'
  exact ⟨hx, hy⟩

/-! ## 2. Pure-`ZF` Transitivity of `KRel κ κ` & Choiceless Bound `succ b_i < Θ(V_{κ+1})` -/

/-- `KRel κ κ` is transitive on `KW κ κ` via `kCompose_valid` and `kSum_compose`. -/
theorem KRel_trans {κ C D E : V} (oκ : Ord κ) (hE : E ∈ KW κ κ)
    (hCD : KRel κ κ C D) (hDE : KRel κ κ D E) : KRel κ κ C E := by
  obtain ⟨v, hv, rfl⟩ := hCD
  obtain ⟨w, hw, rfl⟩ := hDE
  exact ⟨kCompose κ w v,
    kCompose_valid oκ oκ (fun _ h => h) (ultra_of_mem_KW hE) hw hv,
    (kSum_compose oκ E w v).symm⟩

/-- Because `KRel κ κ` is transitive and well-founded on `KW κ κ` (`cκ.thin.kwf`), every ordinal
    `α ∈ app (kRank κ κ) E` is attained **with exact equality** `app (kRank κ κ) D = α` at some
    `D ∈ KW κ κ` satisfying `KRel κ κ D E`, represented by a trimmed witness `w' ∈ vRank (succ κ)`. -/
theorem kSum_trimmed_witness_exact {κ E α : V}
    (cκ : ClosedRank κ) (hE : E ∈ KW κ κ) (hα : α ∈ app (kRank κ κ) E) :
    ∃ w', w' ∈ vRank (succ κ) ∧
      kValid κ κ w' ∈ E ∧
      kSum κ E w' ∈ KW κ κ ∧
      app (kRank κ κ) (kSum κ E w') = α := by
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf cκ.ord
  have hpred : ∀ E₀, E₀ ∈ KW κ κ → ∀ β, β ∈ app (kRank κ κ) E₀ →
      ∃ D, D ∈ KW κ κ ∧ KRel κ κ D E₀ ∧ app (kRank κ κ) D = β := by
    refine hwf.induction (fun E₀ => ∀ β, β ∈ app (kRank κ κ) E₀ →
        ∃ D, D ∈ KW κ κ ∧ KRel κ κ D E₀ ∧ app (kRank κ κ) D = β)
      (by definable) ?_
    intro E₀ hE₀ ih β hβ
    obtain ⟨D₁, hD₁, hrel₁, rfl | hlt₁⟩ := (hwf.rank_mem_iff (KRel_def κ κ) hE₀).mp hβ
    · exact ⟨D₁, hD₁, hrel₁, rfl⟩
    · obtain ⟨D, hD, hrelD, hrankD⟩ := ih D₁ hD₁ hrel₁ β hlt₁
      exact ⟨D, hD, KRel_trans cκ.ord hE₀ hrelD hrel₁, hrankD⟩
  obtain ⟨D, hD_kw, ⟨w, hw_val, hD_eq⟩, hrankD⟩ := hpred E hE α hα
  let Vw := kValid κ κ w
  let w' := graph Vw (app w)
  have hw'_sub : w' ⊆ vRank κ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_graph (by definable)).mp hz
    obtain ⟨hxκ, hwx_kw⟩ := mem_kValid.mp hx
    have hx_vκ : x ∈ vRank κ := ord_mem_vRank cκ.ord hxκ
    have hpow2 : pow (pow x) ∈ vRank κ :=
      (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.1
        ((vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.1 hx_vκ)
    have hwx_vκ : app w x ∈ vRank κ :=
      trans_vRank cκ.ord _ hpow2 _ (KW_sub κ x _ hwx_kw)
    exact vRank_limit_op cκ.ord cκ.omega_mem cκ.limit hx_vκ hwx_vκ
  have hw'_mem : w' ∈ vRank (succ κ) := (mem_vRank_succ_iff cκ.ord).mpr hw'_sub
  have hw'_app : ∀ x, x ∈ Vw → app w' x = app w x :=
    fun x hx => app_graph (by definable) hx
  have hval_sub : Vw ⊆ kValid κ κ w' := by
    intro x hx
    obtain ⟨hxκ, hwx⟩ := mem_kValid.mp hx
    exact mem_kValid.mpr ⟨hxκ, (hw'_app x hx) ▸ hwx⟩
  have hval_mem : kValid κ κ w' ∈ E :=
    (ultra_of_mem_KW hE).mono hw_val hval_sub (kValid_sub κ κ w')
  have hsum_eq : kSum κ E w' = D := by
    rw [hD_eq]; apply ext; intro A
    rw [mem_kSum, mem_kSum]
    refine and_congr_right fun _ => ?_
    have hagree : ∀ x, x ∈ Vw → (x ∈ kPull κ w' A ↔ x ∈ kPull κ w A) := by
      intro x hx
      rw [mem_kPull, mem_kPull, hw'_app x hx]
    exact (ultra_of_mem_KW hE).iff_of_agree hw_val
      (kPull_sub κ w' A) (kPull_sub κ w A) hagree
  refine ⟨w', hw'_mem, hval_mem, ?_, ?_⟩
  · rw [hsum_eq]; exact hD_kw
  · rw [hsum_eq]; exact hrankD

/-- Explicit choiceless surjection from a subset `W_E ⊆ vRank (succ κ)` onto
    `succ (app (kRank κ κ) E)` for every `E ∈ KW κ κ` (**zero `AC`, zero `DC`**). -/
theorem kRank_succ_onto_from_vRankSucc {κ E : V}
    (cκ : ClosedRank κ) (hE : E ∈ KW κ κ) :
    ∃ W f, W ⊆ vRank (succ κ) ∧ Onto f W (succ (app (kRank κ κ) E)) := by
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf cκ.ord
  have dSE : D₁ (fun w' => kValid κ κ w' ∈ E ∧ kSum κ E w' ∈ KW κ κ) := by
    unfold kValid kSum kPull; definable
  let SE := sep (vRank (succ κ)) (fun w' => kValid κ κ w' ∈ E ∧ kSum κ E w' ∈ KW κ κ)
  have h0_v1 : (∅ : V) ∈ vRank (succ κ) :=
    (mem_vRank_succ_iff cκ.ord).mpr fun z hz => (not_mem_empty z hz).elim
  have h1_v1 : succ ∅ ∈ vRank (succ κ) :=
    (mem_vRank_succ_iff cκ.ord).mpr fun z hz => by
      rcases mem_succ.mp hz with h | rfl
      · exact (not_mem_empty z h).elim
      · exact ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem empty_mem_omega)
  let topTag : V := flatPair (succ (∅ : V)) (∅ : V)
  have htop_v1 : topTag ∈ vRank (succ κ) := flatPair_mem_vRankSucc cκ h1_v1 h0_v1
  have dFP0 : T₁ (flatPair (∅ : V)) := by unfold flatPair; definable
  let WE := bin (repl SE (flatPair ∅)) (up topTag topTag)
  have hWE_sub : WE ⊆ vRank (succ κ) := by
    intro z hz
    rcases mem_bin.mp hz with hL | hR
    · obtain ⟨w', hw', rfl⟩ := (mem_repl dFP0).mp hL
      exact flatPair_mem_vRankSucc cκ h0_v1 ((mem_sep dSE).mp hw').1
    · rcases mem_up.mp hR with rfl | rfl <;> exact htop_v1
  let valFn : V → V := fun z =>
    ifSet (z = topTag) (app (kRank κ κ) E)
      (app (kRank κ κ) (kSum κ E (desc (fun w' => z = flatPair ∅ w'))))
  have dVal : T₁ valFn := by
    unfold valFn topTag flatPair kSum kPull; definable
  let fE := graph WE valFn
  have h0_ne_1 : (∅ : V) ≠ succ ∅ := fun heq => not_mem_empty ∅ (heq.symm ▸ self_mem_succ ∅)
  have hf_fun : IsFun fE WE (succ (app (kRank κ κ) E)) := by
    refine isFun_graph dVal fun z hz => ?_
    rcases mem_bin.mp hz with hL | hR
    · obtain ⟨w', hw'SE, rfl⟩ := (mem_repl dFP0).mp hL
      obtain ⟨_, hval, hsum_kw⟩ := (mem_sep dSE).mp hw'SE
      have hne : flatPair ∅ w' ≠ topTag := fun heq => h0_ne_1 (flatPair_inj heq).1
      have hdesc : desc (fun u => flatPair ∅ w' = flatPair ∅ u) = w' :=
        desc_eq rfl fun u hu => (flatPair_inj hu).2.symm
      dsimp only [valFn]
      rw [ifSet_neg hne, hdesc]
      exact mem_succ.mpr (.inl (kRank_lt hwf hsum_kw hE ⟨w', hval, rfl⟩))
    · have hz_eq : z = topTag := by rcases mem_up.mp hR with rfl | rfl <;> rfl
      rw [hz_eq]; dsimp only [valFn]; rw [ifSet_pos rfl]
      exact self_mem_succ _
  refine ⟨WE, fE, hWE_sub, hf_fun, fun α hα => ?_⟩
  rcases mem_succ.mp hα with hlt | rfl
  · obtain ⟨w', hw'v1, hval, hsum_kw, hrank⟩ := kSum_trimmed_witness_exact cκ hE hlt
    have hw'SE : w' ∈ SE := (mem_sep dSE).mpr ⟨hw'v1, hval, hsum_kw⟩
    have hz_WE : flatPair ∅ w' ∈ WE :=
      mem_bin.mpr (.inl ((mem_repl dFP0).mpr ⟨w', hw'SE, rfl⟩))
    have hne : flatPair ∅ w' ≠ topTag := fun heq => h0_ne_1 (flatPair_inj heq).1
    have hdesc : desc (fun u => flatPair ∅ w' = flatPair ∅ u) = w' :=
      desc_eq rfl fun u hu => (flatPair_inj hu).2.symm
    refine ⟨flatPair ∅ w', hz_WE, ?_⟩
    rw [app_graph dVal hz_WE]
    dsimp only [valFn]
    rw [ifSet_neg hne, hdesc, hrank]
  · have htop_WE : topTag ∈ WE := mem_bin.mpr (.inr (mem_up.mpr (.inl rfl)))
    refine ⟨topTag, htop_WE, ?_⟩
    rw [app_graph dVal htop_WE]
    dsimp only [valFn]
    rw [ifSet_pos rfl]

/-- **First-Order `ZF` Theorem 1 (`oneExtendible_seed_lt_theta_vRank_succ`, Zero `AC`, Zero `DC`!):**
    At any 1-extendible witness `(κ, H, p)` and any `i ∈ omega V`, `succ (app (oneExtSeed κ p) i)`
    is an explicit surjective image of a subset `W ⊆ vRank (succ κ) = V_{κ+1}`
    (`succ b_i < Θ(V_{κ+1})` in pure choiceless `ZF`)! -/
theorem oneExtendible_seed_lt_theta_vRank_succ {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ i, i ∈ omega V →
      ∃ W f, W ⊆ vRank (succ κ) ∧ Onto f W (succ (app (oneExtSeed κ p) i)) := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, hb0, _, _, hb_step, hs_each, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  intro i hi
  rcases omega_zero_or_succ hi with rfl | ⟨k, hk, rfl⟩
  · rw [hb0]
    have hsk_sub : succ κ ⊆ vRank (succ κ) := by
      intro ξ hξ
      refine (mem_vRank_succ_iff oκ).mpr fun u hu => ?_
      rcases mem_succ.mp hξ with hlt | rfl
      · exact ord_mem_vRank oκ (oκ.mem_trans hlt hu)
      · exact ord_mem_vRank oκ hu
    let f0 := graph (succ κ) (fun ξ => ξ)
    have hf0 : IsFun f0 (succ κ) (succ κ) := isFun_graph (by definable) fun _ h => h
    refine ⟨succ κ, f0, hsk_sub, hf0, fun α hα => ⟨α, hα, app_graph (by definable) hα⟩⟩
  · rw [hb_step k hk]
    exact kRank_succ_onto_from_vRankSucc cκ (hs_each k hk)

/-! ## 3. `CountableChoiceOn`, `DependentChoiceOmega`, & Exact Choice-Level Hierarchy -/

/-- Countable choice restricted to a set `X`: `AC_ω(X)`. -/
def CountableChoiceOn (X : V) : Prop :=
  ∀ R : V, (∀ n, n ∈ omega V → ∃ x, x ∈ X ∧ op n x ∈ R) →
    ∃ g, IsFun g (omega V) X ∧ ∀ n, n ∈ omega V → op n (app g n) ∈ R

/-- Global countable dependent choice `DC_ω` over `[ZF V]`. -/
def DependentChoiceOmega (V : Type) [ZF V] : Prop :=
  ∀ S R s₀ : V, s₀ ∈ S →
    (∀ s, s ∈ S → ∃ t, t ∈ S ∧ op s t ∈ R) →
    ∃ f, IsFun f (omega V) S ∧ app f ∅ = s₀ ∧
      ∀ n, n ∈ omega V → op (app f n) (app f (succ n)) ∈ R

/-- Downward monotonicity of `CountableChoiceOn`: `X ⊆ Y → AC_ω(Y) → AC_ω(X)`.
    In particular, `AC_ω(V_{κ+2}) → AC_ω(V_{κ+1})` since `vRank (succ κ) ⊆ vRank (succ (succ κ))`. -/
theorem countableChoiceOn_mono {X Y : V} (hXY : X ⊆ Y)
    (hY : CountableChoiceOn Y) : CountableChoiceOn X := by
  intro R htot
  let R' := sep R (fun p0 => ∃ n, n ∈ omega V ∧ ∃ x, x ∈ X ∧ p0 = op n x)
  have dR' : D₁ (fun p0 => ∃ n, n ∈ omega V ∧ ∃ x, x ∈ X ∧ p0 = op n x) := by definable
  obtain ⟨g, hgY, hgR'⟩ := hY R' fun n hn => by
    obtain ⟨x, hxX, hnx⟩ := htot n hn
    exact ⟨x, hXY x hxX, (mem_sep dR').mpr ⟨hnx, n, hn, x, hxX, rfl⟩⟩
  have hgX : IsFun g (omega V) X := ⟨hgY.1, fun n hn => by
    obtain ⟨_, n', _, x', hx'X, heq⟩ := (mem_sep dR').mp (hgR' n hn)
    exact (op_inj heq).2 ▸ hx'X⟩
  exact ⟨g, hgX, fun n hn => ((mem_sep dR').mp (hgR' n hn)).1⟩

/-- `DC_ω` implies `AC_ω(X)` for **every** set `X : V`. -/
theorem dcOmega_imp_countableChoiceOn (hDC : DependentChoiceOmega V) (X : V) :
    CountableChoiceOn X := by
  intro R htot
  let B := pow (pow (bin (omega V) X))
  have dS : D₁ (fun s => ∃ n, n ∈ omega V ∧ ∃ x, x ∈ X ∧ s = op n x ∧ op n x ∈ R) := by definable
  let S := sep B (fun s => ∃ n, n ∈ omega V ∧ ∃ x, x ∈ X ∧ s = op n x ∧ op n x ∈ R)
  have hop_in_B : ∀ {n x : V}, n ∈ omega V → x ∈ X → op n x ∈ B :=
    fun {_ _} hn hx => op_mem_pow (mem_bin.mpr (.inl hn)) (mem_bin.mpr (.inr hx))
  have dStep : D₁ (fun p0 => ∃ n, n ∈ omega V ∧ ∃ x, x ∈ X ∧ ∃ y, y ∈ X ∧
      p0 = op (op n x) (op (succ n) y) ∧ op (succ n) y ∈ R) := by definable
  let Step := sep (pow (pow (bin S S)))
    (fun p0 => ∃ n, n ∈ omega V ∧ ∃ x, x ∈ X ∧ ∃ y, y ∈ X ∧
      p0 = op (op n x) (op (succ n) y) ∧ op (succ n) y ∈ R)
  obtain ⟨x₀, hx₀, h0R⟩ := htot ∅ empty_mem_omega
  have hs₀ : op ∅ x₀ ∈ S :=
    (mem_sep dS).mpr ⟨hop_in_B empty_mem_omega hx₀, ∅, empty_mem_omega, x₀, hx₀, rfl, h0R⟩
  obtain ⟨f, hfS, hf0, hf_step⟩ := hDC S Step (op ∅ x₀) hs₀ fun s hs => by
    obtain ⟨_, n, hn, x, hx, rfl, _⟩ := (mem_sep dS).mp hs
    obtain ⟨y, hy, hsnR⟩ := htot (succ n) (succ_mem_omega hn)
    have htS : op (succ n) y ∈ S :=
      (mem_sep dS).mpr ⟨hop_in_B (succ_mem_omega hn) hy, succ n, succ_mem_omega hn, y, hy, rfl, hsnR⟩
    refine ⟨op (succ n) y, htS, (mem_sep dStep).mpr ⟨?_, n, hn, x, hx, y, hy, rfl, hsnR⟩⟩
    exact op_mem_pow (mem_bin.mpr (.inl hs)) (mem_bin.mpr (.inr htS))
  have dInv : D₁ (fun n => ∃ x, x ∈ X ∧ app f n = op n x ∧ op n x ∈ R) := by definable
  have hinv : ∀ n, n ∈ omega V → ∃ x, x ∈ X ∧ app f n = op n x ∧ op n x ∈ R := by
    refine omega_induction _ dInv ⟨x₀, hx₀, hf0, h0R⟩ ?_
    intro n hn ⟨x, _, hfn, _⟩
    have hst := ((mem_sep dStep).mp (hf_step n hn)).2
    obtain ⟨n', _, x', _, y', hy', heq, hR'⟩ := hst
    have h1 := (op_inj heq).1
    have h2 := (op_inj heq).2
    rw [hfn] at h1
    obtain ⟨rfl, _⟩ := op_inj h1
    exact ⟨y', hy', h2, hR'⟩
  let g := graph (omega V) (fun n => desc (fun x => app f n = op n x))
  have dg : T₁ (fun n => desc (fun x => app f n = op n x)) := by definable
  have hg_eq : ∀ n, n ∈ omega V → ∃ x, x ∈ X ∧ app g n = x ∧ op n x ∈ R := by
    intro n hn
    obtain ⟨x, hx, hfn, hnR⟩ := hinv n hn
    have hdesc : desc (fun u => app f n = op n u) = x :=
      desc_eq hfn fun u hu => (op_inj (hu.symm.trans hfn)).2
    refine ⟨x, hx, ?_, hnR⟩
    rw [app_graph dg hn, hdesc]
  refine ⟨g, isFun_graph dg fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨x, hx, heq, _⟩ := hg_eq n hn
    rw [app_graph dg hn] at heq; rwa [heq]
  · obtain ⟨x, _, heq, hnR⟩ := hg_eq n hn
    rwa [heq]

/-! ## 4. `tagPackOmega` & `AC_ω(V_{κ+1})` `K_H`-Cover Refutation (`⊢ False`, Theorem 3B Half 2) -/

/-- Countable tagged subset packer `tagPackOmega A₀ g`: packs `A₀` at tag `∅` and each `app g i`
    (`i ∈ omega V`) at tag `succ i` into a single subset of `V_κ`. -/
def tagPackOmega (A₀ g : V) : V :=
  bin (repl A₀ (op ∅))
    (un (repl (omega V) (fun i => repl (app g i) (op (succ i)))))

private theorem ord_succ_inj159 {a b : V} (oa : Ord a) (ob : Ord b) (h : succ a = succ b) :
    a = b := by
  have ha : a ∈ succ b := h ▸ self_mem_succ a
  have hb : b ∈ succ a := h.symm ▸ self_mem_succ b
  rcases mem_succ.mp ha with hab | rfl
  · rcases mem_succ.mp hb with hba | rfl
    · exact (mem_not_self a (oa.trans b hba a hab)).elim
    · rfl
  · rfl

theorem tagPackOmega_sub_and_slices {κ A₀ g : V} (cκ : ClosedRank κ)
    (hA₀ : A₀ ⊆ vRank κ) (hg : ∀ i, i ∈ omega V → app g i ⊆ vRank κ) :
    tagPackOmega A₀ g ⊆ vRank κ ∧
    tagSlice (vRank κ) ∅ (tagPackOmega A₀ g) = A₀ ∧
    (∀ i, i ∈ omega V → tagSlice (vRank κ) (succ i) (tagPackOmega A₀ g) = app g i) := by
  have h0_vκ : (∅ : V) ∈ vRank κ :=
    ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem empty_mem_omega)
  have d0 : T₁ (op (∅ : V)) := by definable
  have dF : T₁ (fun i => repl (app g i) (op (succ i))) := by definable
  have hsub : tagPackOmega A₀ g ⊆ vRank κ := by
    intro p0 hp0
    rcases mem_bin.mp hp0 with hL | hR
    · obtain ⟨z, hz, rfl⟩ := (mem_repl d0).mp hL
      exact vRank_limit_op cκ.ord cκ.omega_mem cκ.limit h0_vκ (hA₀ z hz)
    · obtain ⟨S, hS, hpS⟩ := mem_un.mp hR
      obtain ⟨i, hi, rfl⟩ := (mem_repl dF).mp hS
      obtain ⟨z, hz, rfl⟩ := (mem_repl (by definable)).mp hpS
      have hsi_vκ : succ i ∈ vRank κ :=
        ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem (succ_mem_omega hi))
      exact vRank_limit_op cκ.ord cκ.omega_mem cκ.limit hsi_vκ (hg i hi z hz)
  have dp0 : D₁ (fun z => op ∅ z ∈ tagPackOmega A₀ g) := by
    unfold tagPackOmega; definable
  have hslice0 : tagSlice (vRank κ) ∅ (tagPackOmega A₀ g) = A₀ := by
    apply ext; intro z
    rw [tagSlice, mem_sep dp0]
    constructor
    · rintro ⟨_, hm⟩
      rcases mem_bin.mp hm with hL | hR
      · obtain ⟨u, hu, heq⟩ := (mem_repl d0).mp hL
        exact (op_inj heq).2 ▸ hu
      · obtain ⟨S, hS, hpS⟩ := mem_un.mp hR
        obtain ⟨i, _, rfl⟩ := (mem_repl dF).mp hS
        obtain ⟨_, _, heq⟩ := (mem_repl (by definable)).mp hpS
        exact (not_mem_empty i ((op_inj heq).1 ▸ self_mem_succ i)).elim
    · intro hz
      exact ⟨hA₀ z hz, mem_bin.mpr (.inl ((mem_repl d0).mpr ⟨z, hz, rfl⟩))⟩
  refine ⟨hsub, hslice0, fun i hi => ?_⟩
  have dpsi : D₁ (fun z => op (succ i) z ∈ tagPackOmega A₀ g) := by
    unfold tagPackOmega; definable
  apply ext; intro z
  rw [tagSlice, mem_sep dpsi]
  constructor
  · rintro ⟨_, hm⟩
    rcases mem_bin.mp hm with hL | hR
    · obtain ⟨_, _, heq⟩ := (mem_repl d0).mp hL
      exact (not_mem_empty i ((op_inj heq).1.symm ▸ self_mem_succ i)).elim
    · obtain ⟨S, hS, hpS⟩ := mem_un.mp hR
      obtain ⟨j, hj, rfl⟩ := (mem_repl dF).mp hS
      obtain ⟨u, hu, heq⟩ := (mem_repl (by definable)).mp hpS
      obtain ⟨hs_eq, rfl⟩ := op_inj heq
      have hij : i = j := ord_succ_inj159 (ord_omega.mem hi) (ord_omega.mem hj) hs_eq
      rwa [hij]
  · intro hz
    refine ⟨hg i hi z hz, mem_bin.mpr (.inr (mem_un.mpr ⟨repl (app g i) (op (succ i)),
      (mem_repl dF).mpr ⟨i, hi, rfl⟩, (mem_repl (by definable)).mpr ⟨z, hz, rfl⟩⟩))⟩

/-- **First-Order `ZF` Theorem 2 (`no_1extendible_trAmenable_acOmegaVk1_OD_surjection_covers_seeds`):**
    Under `(κ, H, p)` witnessing `OneExtendible κ`, `FirstOrderTRAmenable κ`, and **only
    `CountableChoiceOn (vRank (succ κ))`** (`AC_ω(V_{κ+1})`), **no** 4-variable formula
    `φ₄ : Formula Var4` inside `(vRank α₀, ∈)` (`α₀ ∈ H`, `A₀ ⊆ vRank κ`, `θ₀ ∈ H`) can define a
    partial function from `vRank (succ κ)` covering all seeds `app (oneExtSeed κ p) i` (`⊢ False`) —
    establishing **`K_H ≤ sup_{i ∈ ω^V} (succ b_i)`**! -/
theorem no_1extendible_trAmenable_acOmegaVk1_OD_surjection_covers_seeds
    {κ H p A₀ α₀ θ₀ : V}
    (φ₄ : Formula Var4)
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hTR : FirstOrderTRAmenable κ)
    (hAC₁ : CountableChoiceOn (vRank (succ κ)))
    (hA₀ : A₀ ⊆ vRank κ) (hα₀ : α₀ ∈ H) (hθ₀ : θ₀ ∈ H)
    (hA_in : A₀ ∈ vRank α₀) (hθ_in : θ₀ ∈ vRank α₀)
    (hv1_sub : vRank (succ κ) ⊆ vRank α₀)
    (hb_in : ∀ i, i ∈ omega V → app (oneExtSeed κ p) i ∈ vRank α₀)
    (h_fun : ∀ X, X ∈ vRank (succ κ) → ∀ y₁ y₂, y₁ ∈ vRank α₀ → y₂ ∈ vRank α₀ →
      φ₄.sat (vRank α₀) (env4 X y₁ A₀ θ₀) →
      φ₄.sat (vRank α₀) (env4 X y₂ A₀ θ₀) → y₁ = y₂)
    (h_cov : ∀ i, i ∈ omega V →
      ∃ X, X ∈ vRank (succ κ) ∧ φ₄.sat (vRank α₀) (env4 X (app (oneExtSeed κ p) i) A₀ θ₀)) :
    False := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  -- 1. Choose `g : omega V → vRank (succ κ)` picking preimages `X_i = app g i` of `b_i`:
  let B := pow (pow (bin (omega V) (vRank (succ κ))))
  have dRel : D₁ (fun p0 => ∃ i, i ∈ omega V ∧ ∃ X, X ∈ vRank (succ κ) ∧
      p0 = op i X ∧ φ₄.sat (vRank α₀) (env4 X (app (oneExtSeed κ p) i) A₀ θ₀)) := by
    intro Γ p0 dp0
    refine DP.ex (.and (.mem .last (by definable))
      (.ex (.and (.mem .last (by definable))
        (.and (.eq dp0.old.old (op_df DT.last.old .last)) ?_))))
    exact Formula.sat_df φ₄ (Γ := Γ.more.more)
      (fun _ => vRank α₀) (by definable)
      (fun a j => env4 j.2 (app (oneExtSeed κ p) j.1.2) A₀ θ₀ a)
      (fun a => by
        cases a with
        | none => dsimp only [env4, extendEnv]; definable
        | some a1 => cases a1 with
          | none => dsimp only [env4, extendEnv]; definable
          | some a2 => cases a2 with
            | none => dsimp only [env4, extendEnv]; unfold oneExtSeed; definable
            | some u => cases u; dsimp only [env4, extendEnv]; exact .last)
  let R := sep B (fun p0 => ∃ i, i ∈ omega V ∧ ∃ X, X ∈ vRank (succ κ) ∧
      p0 = op i X ∧ φ₄.sat (vRank α₀) (env4 X (app (oneExtSeed κ p) i) A₀ θ₀))
  obtain ⟨g, hg_fun, hg_R⟩ := hAC₁ R fun i hi => by
    obtain ⟨X, hX, hsat⟩ := h_cov i hi
    refine ⟨X, hX, (mem_sep dRel).mpr ⟨?_, i, hi, X, hX, rfl, hsat⟩⟩
    exact op_mem_pow (mem_bin.mpr (.inl hi)) (mem_bin.mpr (.inr hX))
  have hg_sub : ∀ i, i ∈ omega V → app g i ⊆ vRank κ :=
    fun i hi => (mem_vRank_succ_iff oκ).mp (hg_fun.app hi)
  have hg_sat : ∀ i, i ∈ omega V →
      φ₄.sat (vRank α₀) (env4 (app g i) (app (oneExtSeed κ p) i) A₀ θ₀) := by
    intro i hi
    obtain ⟨_, i', _, X', _, heq, hsat⟩ := (mem_sep dRel).mp (hg_R i hi)
    obtain ⟨rfl, rfl⟩ := op_inj heq
    exact hsat
  -- 2. Pack `A₀` (at `∅`) and `app g i` (at `succ i`) into `Astar ⊆ vRank κ`:
  let Astar := tagPackOmega A₀ g
  obtain ⟨hAstar_sub, hslice0, hslice_succ⟩ := tagPackOmega_sub_and_slices cκ hA₀ hg_sub
  obtain ⟨q, c, eq, cqc, hcκ, h_amen⟩ := hTR Astar hAstar_sub
  -- 3. Simultaneously stabilize `(κ, Astar, α₀, θ₀)` at `N ∈ omega V`:
  obtain ⟨M₁, hM₁, hRec⟩ :=
    oneExtendible_trAmenable_fixed_kappa_recovers_subset oκ oH ep cp eq hAstar_sub h_amen
  obtain ⟨M₂, hM₂, hFix_α₀⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH ep cp eq α₀ hα₀
  obtain ⟨M₃, hM₃, hFix_θ₀⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH ep cp eq θ₀ hθ₀
  obtain ⟨_, h12, h1_12, h2_12⟩ := ord_bin_in_of_mem ord_omega hM₁ hM₂
  obtain ⟨_, hNω, h12_N, h3_N⟩ := ord_bin_in_of_mem ord_omega h12 hM₃
  let N := bin (bin M₁ M₂) M₃
  obtain ⟨hr_fun, hr_κ, hr_vκ, hr_Astar, hVRankH, hBasicH, hTagH, _⟩ :=
    hRec N hNω (fun z hz => h12_N z (h1_12 z hz))
  let qN := selfLiftFixed κ q N
  let rN := app p qN
  have hr_α₀ : app rN α₀ = α₀ := hFix_α₀ N hNω (fun z hz => h12_N z (h2_12 z hz))
  have hr_θ₀ : app rN θ₀ = θ₀ := hFix_θ₀ N hNω h3_N
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hsub_MH : ∀ {u : V}, u ∈ vRank H → u ∈ vRank (succ H) :=
    fun {u} hu => vRank_mono_mem oH.succ (self_mem_succ H) u hu
  have hvκ_vH : vRank κ ∈ vRank H := vRank_mem_vRank oH hκH
  have hvα₀_vH : vRank α₀ ∈ vRank H := vRank_mem_vRank oH hα₀
  have oα₀ : Ord α₀ := oH.mem hα₀
  have hr_vα₀ : app rN (vRank α₀) = vRank α₀ := by
    have h := (hVRankH α₀ hα₀ (vRank α₀) hvα₀_vH
      ((isVRankM_iff hMH oα₀ (hsub_MH (ord_mem_vRank oH hα₀)) (hsub_MH hvα₀_vH)).mpr rfl)
      α₀ (hsub_MH (ord_mem_vRank oH hα₀))
        (hr_fun.op_mem.mpr ⟨ord_mem_vRank oH hα₀, hr_α₀.symm⟩)
      (app rN (vRank α₀)) (hsub_MH (hr_fun.app hvα₀_vH))
        (hr_fun.op_mem.mpr ⟨hvα₀_vH, rfl⟩)).2
    exact (isVRankM_iff hMH oα₀ (hsub_MH (ord_mem_vRank oH hα₀))
      (hsub_MH (hr_fun.app hvα₀_vH))).mp h
  have hr_fix_ω : ∀ m, m ∈ omega V → app rN m = m := fun m hm =>
    (hr_fun.op_mem.mp (hBasicH.1 (omega V) (hsub_MH (ord_mem_vRank oH cH.omega_mem)) rfl m hm)).2.symm
  -- 4. Recover `app rN A₀ = A₀` and `∀ i ∈ omega V, app rN (app g i) = app g i` via `TagSliceMapM`:
  have hAstar_vH : Astar ∈ vRank H :=
    vRank_mono_mem oH (cH.limit κ hκH) Astar ((mem_vRank_succ_iff oκ).mpr hAstar_sub)
  have hrecover_slice : ∀ tag S, tag ∈ omega V → S ⊆ vRank κ →
      tagSlice (vRank κ) tag Astar = S → app rN S = S := by
    intro tag S htag hS hEq
    have htag_vH : tag ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem htag)
    have hS_vH : S ∈ vRank H :=
      vRank_mono_mem oH (cH.limit κ hκH) S ((mem_vRank_succ_iff oκ).mpr hS)
    have hop_in : ∀ z, z ∈ vRank κ → op tag z ∈ vRank (succ H) := fun z hz =>
      hsub_MH (vRank_limit_op oH cH.omega_mem cH.limit htag_vH (vRank_mono_mem oH hκH z hz))
    have hTagS : IsTagSliceM (vRank (succ H)) (vRank κ) tag Astar S :=
      (isTagSliceM_iff hop_in).mpr hEq.symm
    have hTag_rS : IsTagSliceM (vRank (succ H)) (vRank κ) tag Astar (app rN S) :=
      hTagH (vRank κ) hvκ_vH tag htag_vH Astar hAstar_vH S hS_vH hTagS
        (vRank κ) (hsub_MH hvκ_vH) (hr_fun.op_mem.mpr ⟨hvκ_vH, hr_vκ.symm⟩)
        tag (hsub_MH htag_vH) (hr_fun.op_mem.mpr ⟨htag_vH, (hr_fix_ω tag htag).symm⟩)
        Astar (hsub_MH hAstar_vH) (hr_fun.op_mem.mpr ⟨hAstar_vH, hr_Astar.symm⟩)
        (app rN S) (hsub_MH (hr_fun.app hS_vH)) (hr_fun.op_mem.mpr ⟨hS_vH, rfl⟩)
    exact ((isTagSliceM_iff hop_in).mp hTag_rS).trans hEq
  have hr_A₀ : app rN A₀ = A₀ := hrecover_slice ∅ A₀ empty_mem_omega hA₀ hslice0
  have hr_gi : ∀ i, i ∈ omega V → app rN (app g i) = app g i := fun i hi =>
    hrecover_slice (succ i) (app g i) (succ_mem_omega hi) (hg_sub i hi) (hslice_succ i hi)
  -- 5. Push `Sat4MapM φ₄` along `ep` and deduce `∀ i ∈ omega V, app rN b_i = b_i`:
  have hωReg : ∀ g0, IsFun g0 (omega V) κ →
      Ord (un (repl (omega V) (app g0))) ∧ un (repl (omega V) (app g0)) ∈ κ :=
    fun g0 hg0 => ⟨(oneExtendible_regular oκ oH ep cp cκ.omega_mem hg0).2.1,
      (oneExtendible_regular oκ oH ep cp cκ.omega_mem hg0).2.2⟩
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hvκM : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hqN_fun : IsFun qN (vRank κ) (vRank κ) :=
    (selfLiftFixed_isFun_and_eval cκ hωReg eq N hNω).1
  have hqN_M : qN ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hqN_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hx (hqN_fun.app hx)
  have hp_vκ : app p (vRank κ) = vRank H := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH ep hκM hvκM).mp
      ((isVRankM_iff hMκ oκ hκM hvκM).mpr rfl)
    rw [hpκ] at h1
    exact (isVRankM_iff hMH oH (ord_mem_vRank oH.succ (self_mem_succ H))
      (ep.1.app hvκM)).mp h1
  let φ₃_dummy : Formula Var3 := .eq none none
  have hSat4κ : Sat4MapM φ₄ (vRank (succ κ)) (vRank κ) qN :=
    (selfLiftFixed_preserves_sat3_and_sat4 φ₃_dummy φ₄ cκ hωReg eq N hNω).2
  have hSat4H : Sat4MapM φ₄ (vRank (succ H)) (vRank H) rN := by
    have h1 := (UP.emb2 (p := fun M a b => Sat4MapM φ₄ M a b)
      (UP.sat4MapM φ₄ UT.last.old .last) hMκ hMH ep hvκM hqN_M).mp hSat4κ
    rwa [hp_vκ] at h1
  have hA_vH : A₀ ∈ vRank H := vRank_mono_mem oH hα₀ A₀ hA_in
  have hθ_vH : θ₀ ∈ vRank H := vRank_mono_mem oH hα₀ θ₀ hθ_in
  have hall_fix : ∀ i, i ∈ omega V →
      app rN (app (oneExtSeed κ p) i) = app (oneExtSeed κ p) i := by
    intro i hi
    let Xi := app g i
    let bi := app (oneExtSeed κ p) i
    have hXi_v1 : Xi ∈ vRank (succ κ) := hg_fun.app hi
    have hXi_α₀ : Xi ∈ vRank α₀ := hv1_sub Xi hXi_v1
    have hXi_vH : Xi ∈ vRank H := vRank_mono_mem oH hα₀ Xi hXi_α₀
    have hbi_α₀ : bi ∈ vRank α₀ := hb_in i hi
    have hbi_vH : bi ∈ vRank H := vRank_mono_mem oH hα₀ bi hbi_α₀
    have hr_bi_α₀ : app rN bi ∈ vRank α₀ :=
      (hBasicH.2.2 bi hbi_vH (vRank α₀) hvα₀_vH
        (app rN bi) (hsub_MH (hr_fun.app hbi_vH)) (hr_fun.op_mem.mpr ⟨hbi_vH, rfl⟩)
        (vRank α₀) (hsub_MH hvα₀_vH) (hr_fun.op_mem.mpr ⟨hvα₀_vH, hr_vα₀.symm⟩)).mp hbi_α₀
    have hsat_r : φ₄.sat (vRank α₀) (env4 Xi (app rN bi) A₀ θ₀) :=
      (hSat4H (vRank α₀) hvα₀_vH Xi hXi_α₀ bi hbi_α₀ A₀ hA_in θ₀ hθ_in
        (vRank α₀) (hsub_MH hvα₀_vH) (hr_fun.op_mem.mpr ⟨hvα₀_vH, hr_vα₀.symm⟩)
        Xi (hsub_MH hXi_vH) (hr_fun.op_mem.mpr ⟨hXi_vH, (hr_gi i hi).symm⟩)
        (app rN bi) (hsub_MH (hr_fun.app hbi_vH)) (hr_fun.op_mem.mpr ⟨hbi_vH, rfl⟩)
        A₀ (hsub_MH hA_vH) (hr_fun.op_mem.mpr ⟨hA_vH, hr_A₀.symm⟩)
        θ₀ (hsub_MH hθ_vH) (hr_fun.op_mem.mpr ⟨hθ_vH, hr_θ₀.symm⟩)).mp (hg_sat i hi)
    exact h_fun Xi hXi_v1 (app rN bi) bi hr_bi_α₀ hbi_α₀ hsat_r (hg_sat i hi)
  exact oneExtendible_i3_unbounded_stabilization_clock oκ oH ep cp eq cqc hcκ ⟨N, hNω, hall_fix⟩

/-! ## 5. Flat-Coded Prewellorder Gluing Under `AC_ω(V_{κ+2})` & Strict Gap Theorem 3B -/

/-- Flat-coded prewellorder in `vRank (succ (succ κ)) = V_{κ+2}` induced by a surjection
    `f : W ↠ γ` (`W ⊆ vRank (succ κ)`). -/
def flatPWOCode (κ W f : V) : V :=
  sep (vRank (succ κ)) (fun z =>
    ∃ x, x ∈ W ∧ ∃ y, y ∈ W ∧ z = flatPair x y ∧ (app f x = app f y ∨ app f x ∈ app f y))

/-- Recovering the domain `W ⊆ vRank (succ κ)` from a flat-coded prewellorder `P`. -/
def domFlat (κ P : V) : V :=
  sep (vRank (succ κ)) (fun x => flatPair x x ∈ P)

/-- Strict relation `<_P` recovered from a flat-coded prewellorder `P`. -/
def ltFlat (P x y : V) : Prop :=
  flatPair x y ∈ P ∧ flatPair y x ∉ P

/-- Canonical zero-Choice decoding of `flatPWOCode κ W f`:
    `P := flatPWOCode κ W f` lies in `vRank (succ (succ κ))` and satisfies
    `Onto (rank (domFlat κ P) (ltFlat P)) (domFlat κ P) γ`! -/
theorem flatPWOCode_decode {κ W f γ : V}
    (cκ : ClosedRank κ) (hW : W ⊆ vRank (succ κ)) (oγ : Ord γ) (honto : Onto f W γ) :
    let P := flatPWOCode κ W f
    P ∈ vRank (succ (succ κ)) ∧
    domFlat κ P ⊆ vRank (succ κ) ∧
    Onto (rank (domFlat κ P) (ltFlat P)) (domFlat κ P) γ := by
  let P := flatPWOCode κ W f
  have dP : D₁ (fun z => ∃ x, x ∈ W ∧ ∃ y, y ∈ W ∧ z = flatPair x y ∧
      (app f x = app f y ∨ app f x ∈ app f y)) := by
    unfold flatPair; definable
  have hP_v2 : P ∈ vRank (succ (succ κ)) :=
    (mem_vRank_succ_iff cκ.ord.succ).mpr fun z hz => ((mem_sep dP).mp hz).1
  have dDom : D₁ (fun x => flatPair x x ∈ P) := by unfold flatPair; definable
  have hdom_eq : domFlat κ P = W := by
    apply ext; intro x
    rw [domFlat, mem_sep dDom]
    constructor
    · rintro ⟨_, hxP⟩
      obtain ⟨_, x', hx'W, _, _, heq, _⟩ := (mem_sep dP).mp hxP
      exact (flatPair_inj heq).1 ▸ hx'W
    · intro hxW
      have hx1 : x ∈ vRank (succ κ) := hW x hxW
      exact ⟨hx1, (mem_sep dP).mpr ⟨flatPair_mem_vRankSucc cκ hx1 hx1, x, hxW, x, hxW, rfl, .inl rfl⟩⟩
  have hlt_iff : ∀ x y, x ∈ W → y ∈ W → (ltFlat P x y ↔ app f x ∈ app f y) := by
    intro x y hxW hyW
    have hx1 := hW x hxW
    have hy1 := hW y hyW
    have ofx : Ord (app f x) := oγ.mem (honto.1.app hxW)
    rw [ltFlat]
    constructor
    · rintro ⟨hxy, hyx_not⟩
      obtain ⟨_, x', _, y', _, heq, hle⟩ := (mem_sep dP).mp hxy
      obtain ⟨rfl, rfl⟩ := flatPair_inj heq
      rcases hle with heq_f | hlt_f
      · exfalso; apply hyx_not
        exact (mem_sep dP).mpr ⟨flatPair_mem_vRankSucc cκ hy1 hx1, y, hyW, x, hxW, rfl, .inl heq_f.symm⟩
      · exact hlt_f
    · intro hlt_f
      refine ⟨(mem_sep dP).mpr ⟨flatPair_mem_vRankSucc cκ hx1 hy1, x, hxW, y, hyW, rfl, .inr hlt_f⟩, ?_⟩
      intro hyx
      obtain ⟨_, y', _, x', _, heq, hle⟩ := (mem_sep dP).mp hyx
      obtain ⟨rfl, rfl⟩ := flatPair_inj heq
      rcases hle with heq_f | hgt_f
      · exact mem_not_self (app f x) (heq_f ▸ hlt_f)
      · exact mem_not_self (app f x) (ofx.trans (app f y) hgt_f (app f x) hlt_f)
  have dLt : D₂ (ltFlat P) := by unfold ltFlat flatPair; definable
  have hwf : WFOn W (ltFlat P) := by
    intro Y hYW hYne
    let fY := repl Y (app f)
    have hfY_sub : fY ⊆ γ := by
      intro α hα
      obtain ⟨y, hy, rfl⟩ := (mem_repl (by definable)).mp hα
      exact honto.1.app (hYW y hy)
    obtain ⟨y₀, hy₀⟩ := exists_mem hYne
    have hfY_ne : fY ≠ ∅ :=
      neEmpty_of_mem ((mem_repl (by definable)).mpr ⟨y₀, hy₀, rfl⟩)
    obtain ⟨α₀, hα₀, hmin_α₀⟩ := oγ.minimal hfY_sub hfY_ne
    obtain ⟨x₀, hx₀Y, rfl⟩ := (mem_repl (by definable)).mp hα₀
    refine ⟨x₀, hx₀Y, fun y hyY hlt => ?_⟩
    have hlt_f : app f y ∈ app f x₀ := (hlt_iff y x₀ (hYW y hyY) (hYW x₀ hx₀Y)).mp hlt
    have hle := hmin_α₀ (app f y) ((mem_repl (by definable)).mpr ⟨y, hyY, rfl⟩)
    exact mem_not_self (app f y) (hle _ hlt_f)
  -- Show `app (rank W (ltFlat P)) x = app f x` for all `x ∈ W` by `hwf.induction`:
  have hrk_eq : ∀ x, x ∈ W → app (rank W (ltFlat P)) x = app f x := by
    refine hwf.induction (fun x => app (rank W (ltFlat P)) x = app f x)
      (by unfold ltFlat flatPair; definable) ?_
    intro x hxW ih
    have ofx : Ord (app f x) := oγ.mem (honto.1.app hxW)
    apply ext; intro β
    rw [hwf.rank_mem_iff dLt hxW]
    constructor
    · rintro ⟨y, hyW, hlt, rfl | hβ⟩
      · rw [ih y hyW hlt]
        exact (hlt_iff y x hyW hxW).mp hlt
      · rw [ih y hyW hlt] at hβ
        exact ofx.trans (app f y) ((hlt_iff y x hyW hxW).mp hlt) β hβ
    · intro hβ
      have hβγ : β ∈ γ := oγ.mem_trans (honto.1.app hxW) hβ
      obtain ⟨y, hyW, hfy⟩ := honto.2 β hβγ
      have hlt : ltFlat P y x := (hlt_iff y x hyW hxW).mpr (hfy.symm ▸ hβ)
      refine ⟨y, hyW, hlt, .inl ?_⟩
      rw [ih y hyW hlt, hfy]
  have hrk_fun : IsFun (rank W (ltFlat P)) W γ := by
    refine ⟨?_, fun x hxW => ?_⟩
    · unfold rank recGraph
      apply ext; intro z
      rw [mem_graph (by unfold ltFlat flatPair; definable),
          mem_graph (by unfold ltFlat flatPair; definable)]
      exact exists_congr fun u => and_congr_right fun hu => by
        rw [app_graph (by unfold ltFlat flatPair; definable) hu]
    · rw [hrk_eq x hxW]; exact honto.1.app hxW
  have honto_rk : Onto (rank (domFlat κ P) (ltFlat P)) (domFlat κ P) γ := by
    rw [hdom_eq]
    refine ⟨hrk_fun, fun α hα => ?_⟩
    obtain ⟨x, hxW, hfx⟩ := honto.2 α hα
    exact ⟨x, hxW, (hrk_eq x hxW).trans hfx⟩
  exact ⟨hP_v2, fun z hz => ((mem_sep dDom).mp hz).1, honto_rk⟩

/-- Canonical seed supremum `seedSup κ p := sup_{i ∈ ω^V} succ (app (oneExtSeed κ p) i)`. -/
def seedSup (κ p : V) : V :=
  un (repl (omega V) (fun i => succ (app (oneExtSeed κ p) i)))

/-- **First-Order `ZF` Theorem 3 (`oneExtendible_acOmegaVk2_seed_sup_lt_theta_vRank_succ`):**
    Under `(κ, H, p)` witnessing `OneExtendible κ` and `CountableChoiceOn (vRank (succ (succ κ)))`
    (`AC_ω(V_{κ+2})`), `seedSup κ p = sup_{i ∈ ω^V} (succ b_i)` satisfies `Ord (seedSup κ p)`,
    `seedSup κ p ∈ H`, `∀ i ∈ omega V, app (oneExtSeed κ p) i ∈ seedSup κ p`, and **admits an
    explicit surjection from a subset `Wstar ⊆ vRank (succ κ) = V_{κ+1}`**
    (`sup_{i ∈ ω^V} (succ b_i) < Θ(V_{κ+1})`)! -/
theorem oneExtendible_acOmegaVk2_seed_sup_lt_theta_vRank_succ {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hAC₂ : CountableChoiceOn (vRank (succ (succ κ)))) :
    Ord (seedSup κ p) ∧
    seedSup κ p ∈ H ∧
    (∀ i, i ∈ omega V → app (oneExtSeed κ p) i ∈ seedSup κ p) ∧
    (∃ Wstar Fstar, Wstar ⊆ vRank (succ κ) ∧ Onto Fstar Wstar (seedSup κ p)) := by
  obtain ⟨_, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, _, hb_inH, _, _, _, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  -- 1. `seedSup κ p ∈ H` and `Ord (seedSup κ p)` via `oneExtendible_target_regular`:
  have dgS : T₁ (fun i => succ (app (oneExtSeed κ p) i)) := by unfold oneExtSeed; definable
  let gSucc := graph (omega V) (fun i => succ (app (oneExtSeed κ p) i))
  have hgSucc_fun : IsFun gSucc (omega V) H :=
    isFun_graph dgS fun i hi => cH.limit _ (hb_inH i hi)
  obtain ⟨oγ₀, hγ₀H⟩ := oneExtendible_target_regular oκ oH ep cp cH.omega_mem hgSucc_fun
  have hγ₀_eq : un (repl (omega V) (app gSucc)) = seedSup κ p := by
    apply ext; intro α
    rw [mem_un, seedSup, mem_un]
    constructor
    · rintro ⟨w, hw, hαw⟩
      obtain ⟨i, hi, rfl⟩ := (mem_repl (by definable)).mp hw
      rw [app_graph dgS hi] at hαw
      exact ⟨succ (app (oneExtSeed κ p) i), (mem_repl dgS).mpr ⟨i, hi, rfl⟩, hαw⟩
    · rintro ⟨w, hw, hαw⟩
      obtain ⟨i, hi, rfl⟩ := (mem_repl dgS).mp hw
      refine ⟨app gSucc i, (mem_repl (by definable)).mpr ⟨i, hi, rfl⟩, ?_⟩
      rw [app_graph dgS hi]; exact hαw
  rw [hγ₀_eq] at oγ₀ hγ₀H
  have hb_in_sup : ∀ i, i ∈ omega V → app (oneExtSeed κ p) i ∈ seedSup κ p := fun i hi =>
    mem_un.mpr ⟨succ (app (oneExtSeed κ p) i),
      (mem_repl dgS).mpr ⟨i, hi, rfl⟩, self_mem_succ _⟩
  -- 2. Choose `gP : omega V → vRank (succ (succ κ))` of flat-coded prewellorders via `AC_ω(V_{κ+2})`:
  let B := pow (pow (bin (omega V) (vRank (succ (succ κ)))))
  have dDomT : ∀ {Γ : Ctx V} {P : Γ.I → V}, DT Γ P → DT Γ (fun j => domFlat κ (P j)) := by
    intro _ _ dP; unfold domFlat flatPair; definable
  have dRkT : ∀ {Γ : Ctx V} {P : Γ.I → V}, DT Γ P →
      DT Γ (fun j => rank (domFlat κ (P j)) (ltFlat (P j))) := by
    intro Γ P dP
    refine rank_df (S := fun j x y => ltFlat (P j) x y) (dDomT dP) ?_
    unfold ltFlat flatPair; definable
  have dRelP : D₁ (fun p0 => ∃ i, i ∈ omega V ∧ ∃ P, P ∈ vRank (succ (succ κ)) ∧
      p0 = op i P ∧
      Onto (rank (domFlat κ P) (ltFlat P)) (domFlat κ P) (succ (app (oneExtSeed κ p) i))) := by
    intro Γ p0 dp0
    refine DP.ex (.and (.mem .last (by definable))
      (.ex (.and (.mem .last (by definable))
        (.and (by definable)
          (Onto_df (dRkT .last) (dDomT .last) (by unfold oneExtSeed; definable))))))
  let RP := sep B (fun p0 => ∃ i, i ∈ omega V ∧ ∃ P, P ∈ vRank (succ (succ κ)) ∧
      p0 = op i P ∧
      Onto (rank (domFlat κ P) (ltFlat P)) (domFlat κ P) (succ (app (oneExtSeed κ p) i)))
  have hseed_onto := oneExtendible_seed_lt_theta_vRank_succ oκ oH ep cp
  obtain ⟨gP, hgP_fun, hgP_R⟩ := hAC₂ RP fun i hi => by
    obtain ⟨W, f, hW, honto⟩ := hseed_onto i hi
    have o_sbi : Ord (succ (app (oneExtSeed κ p) i)) := (oH.mem (hb_inH i hi)).succ
    obtain ⟨hP_v2, _, hP_onto⟩ := flatPWOCode_decode cκ hW o_sbi honto
    refine ⟨flatPWOCode κ W f, hP_v2,
      (mem_sep dRelP).mpr ⟨?_, i, hi, flatPWOCode κ W f, hP_v2, rfl, hP_onto⟩⟩
    exact op_mem_pow (mem_bin.mpr (.inl hi)) (mem_bin.mpr (.inr hP_v2))
  have hgP_onto : ∀ i, i ∈ omega V →
      Onto (rank (domFlat κ (app gP i)) (ltFlat (app gP i)))
           (domFlat κ (app gP i)) (succ (app (oneExtSeed κ p) i)) := by
    intro i hi
    obtain ⟨_, i', _, P', _, heq, honto⟩ := (mem_sep dRelP).mp (hgP_R i hi)
    obtain ⟨rfl, rfl⟩ := op_inj heq
    exact honto
  -- 3. Glue `{domFlat κ (app gP i) | i ∈ omega V}` into `Wstar ⊆ vRank (succ κ)` via `flatPair (up i i) x`:
  have hup_v1 : ∀ i, i ∈ omega V → up i i ∈ vRank (succ κ) := fun i hi =>
    (mem_vRank_succ_iff oκ).mpr fun w hw => by
      rcases mem_up.mp hw with rfl | rfl <;>
        exact ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem hi)
  have hup_inj : ∀ {a b : V}, up a a = up b b → a = b := fun {a b} heq => by
    have ha : a ∈ up b b := heq ▸ mem_up.mpr (.inl rfl)
    rcases mem_up.mp ha with rfl | rfl <;> rfl
  have dWstar : D₁ (fun z => ∃ i, i ∈ omega V ∧ ∃ x, x ∈ domFlat κ (app gP i) ∧
      z = flatPair (up i i) x) := by
    unfold domFlat flatPair; definable
  let Wstar := sep (vRank (succ κ))
    (fun z => ∃ i, i ∈ omega V ∧ ∃ x, x ∈ domFlat κ (app gP i) ∧ z = flatPair (up i i) x)
  have hWstar_sub : Wstar ⊆ vRank (succ κ) := fun _ hz => ((mem_sep dWstar).mp hz).1
  let idxOf : V → V := fun z => desc (fun i => ∃ x, z = flatPair (up i i) x)
  let elemOf : V → V := fun z => desc (fun x => ∃ i, z = flatPair (up i i) x)
  let evalStar : V → V := fun z =>
    app (rank (domFlat κ (app gP (idxOf z))) (ltFlat (app gP (idxOf z)))) (elemOf z)
  have dIdx : T₁ idxOf := by unfold idxOf flatPair; definable
  have dElem : T₁ elemOf := by unfold elemOf flatPair; definable
  have dEvalStar : T₁ evalStar := by
    intro Γ z dz
    exact app_df (dRkT (app_df (by definable) (dIdx dz))) (dElem dz)
  let Fstar := graph Wstar evalStar
  have hdecode_pair : ∀ i x, idxOf (flatPair (up i i) x) = i ∧ elemOf (flatPair (up i i) x) = x := by
    intro i x
    refine ⟨desc_eq ⟨x, rfl⟩ fun j ⟨y, heq⟩ => (hup_inj (flatPair_inj heq).1).symm,
            desc_eq ⟨i, rfl⟩ fun y ⟨j, heq⟩ => (flatPair_inj heq).2.symm⟩
  have hFstar_fun : IsFun Fstar Wstar (seedSup κ p) := by
    refine isFun_graph dEvalStar fun z hz => ?_
    obtain ⟨_, i, hi, x, hx_dom, rfl⟩ := (mem_sep dWstar).mp hz
    obtain ⟨hidx, helem⟩ := hdecode_pair i x
    dsimp only [evalStar]
    rw [hidx, helem]
    have hval_in : app (rank (domFlat κ (app gP i)) (ltFlat (app gP i))) x ∈
        succ (app (oneExtSeed κ p) i) := (hgP_onto i hi).1.app hx_dom
    exact mem_un.mpr ⟨succ (app (oneExtSeed κ p) i), (mem_repl dgS).mpr ⟨i, hi, rfl⟩, hval_in⟩
  refine ⟨oγ₀, hγ₀H, hb_in_sup, Wstar, Fstar, hWstar_sub, hFstar_fun, fun α hα => ?_⟩
  obtain ⟨w, hw, hαw⟩ := mem_un.mp hα
  obtain ⟨i, hi, rfl⟩ := (mem_repl dgS).mp hw
  obtain ⟨x, hx_dom, hfx⟩ := (hgP_onto i hi).2 α hαw
  have dDom_i : D₁ (fun u => flatPair u u ∈ app gP i) := by unfold flatPair; definable
  have hx_v1 : x ∈ vRank (succ κ) := ((mem_sep dDom_i).mp hx_dom).1
  let z := flatPair (up i i) x
  have hz_v1 : z ∈ vRank (succ κ) := flatPair_mem_vRankSucc cκ (hup_v1 i hi) hx_v1
  have hz_W : z ∈ Wstar := (mem_sep dWstar).mpr ⟨hz_v1, i, hi, x, hx_dom, rfl⟩
  obtain ⟨hidx, helem⟩ := hdecode_pair i x
  refine ⟨z, hz_W, ?_⟩
  rw [app_graph dEvalStar hz_W]
  dsimp only [evalStar]
  rw [hidx, helem, hfx]

/-- **First-Order `ZF` Theorem 4 (`oneExtendible_trAmenable_dcOmega_strict_gap_KH_lt_theta_vRank_succ`):**
    Complete End-to-End Formalization of Theorem 3B (`K_H ≤ sup_i (succ b_i) < Θ(V_{κ+1})`,
    `K_H = Θ(V_{κ+1}) ⊢ False`):
    Under `(κ, H, p)` witnessing `OneExtendible κ`, `FirstOrderTRAmenable κ`, and
    `CountableChoiceOn (vRank (succ (succ κ)))` (hence under `DependentChoiceOmega` / `ZF + DC_ω`):
    1. `seedSup κ p ∈ H` **IS** an ordinal `< Θ(V_{κ+1})` (`∃ Wstar ⊆ V_{κ+1}, ∃ Fstar, Onto Fstar Wstar (seedSup κ p)`), **AND**
    2. `seedSup κ p` **CANNOT** be covered by **any** `OD^{< H}(V_{κ+1})` partial functional relation
       `φ₄ : Formula Var4` from `vRank (succ κ)` inside `(vRank α₀, ∈)` (`α₀ ∈ H`, `A₀ ⊆ vRank κ`, `θ₀ ∈ H`)! -/
theorem oneExtendible_trAmenable_dcOmega_strict_gap_KH_lt_theta_vRank_succ {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hTR : FirstOrderTRAmenable κ)
    (hAC₂ : CountableChoiceOn (vRank (succ (succ κ)))) :
    Ord (seedSup κ p) ∧
    seedSup κ p ∈ H ∧
    (∃ Wstar Fstar, Wstar ⊆ vRank (succ κ) ∧ Onto Fstar Wstar (seedSup κ p)) ∧
    ∀ (φ₄ : Formula Var4) (α₀ A₀ θ₀ : V),
      α₀ ∈ H → A₀ ⊆ vRank κ → θ₀ ∈ H →
      A₀ ∈ vRank α₀ → θ₀ ∈ vRank α₀ →
      vRank (succ κ) ⊆ vRank α₀ → seedSup κ p ⊆ vRank α₀ →
      (∀ X, X ∈ vRank (succ κ) → ∀ y₁ y₂, y₁ ∈ vRank α₀ → y₂ ∈ vRank α₀ →
        φ₄.sat (vRank α₀) (env4 X y₁ A₀ θ₀) →
        φ₄.sat (vRank α₀) (env4 X y₂ A₀ θ₀) → y₁ = y₂) →
      ¬ (∀ β, β ∈ seedSup κ p →
          ∃ X, X ∈ vRank (succ κ) ∧ φ₄.sat (vRank α₀) (env4 X β A₀ θ₀)) := by
  obtain ⟨oγ₀, hγ₀H, hb_in_sup, hsurj⟩ :=
    oneExtendible_acOmegaVk2_seed_sup_lt_theta_vRank_succ oκ oH ep cp hAC₂
  have hAC₁ : CountableChoiceOn (vRank (succ κ)) :=
    countableChoiceOn_mono
      (fun u hu => vRank_mono_mem oκ.succ.succ (self_mem_succ (succ κ)) u hu) hAC₂
  refine ⟨oγ₀, hγ₀H, hsurj,
    fun φ₄ α₀ A₀ θ₀ hα₀ hA₀ hθ₀ hA_in hθ_in hv1_sub hsup_sub h_fun h_cov_all => ?_⟩
  exact no_1extendible_trAmenable_acOmegaVk1_OD_surjection_covers_seeds φ₄
    oκ oH ep cp hTR hAC₁ hA₀ hα₀ hθ₀ hA_in hθ_in hv1_sub
    (fun i hi => hsup_sub _ (hb_in_sup i hi))
    h_fun
    (fun i hi => h_cov_all _ (hb_in_sup i hi))

end

/-! ## 6. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.oneExtendible_seed_lt_theta_vRank_succ
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      ∀ i, i ∈ omega V →
        ∃ W f, W ⊆ vRank (succ κ) ∧ Onto f W (succ (app (oneExtSeed κ p) i)) := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp
  exact _root_.Bk.oneExtendible_seed_lt_theta_vRank_succ oκ oH ep cp

theorem ModelsZFAxioms.dcOmega_imp_countableChoiceOn
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    DependentChoiceOmega V → ∀ X : V, CountableChoiceOn X := by
  letI := m.modelsZF.interface
  exact _root_.Bk.dcOmega_imp_countableChoiceOn

theorem ModelsZFAxioms.no_1extendible_trAmenable_acOmegaVk1_OD_surjection_covers_seeds
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (φ₄ : Formula Var4) (κ H p A₀ α₀ θ₀ : V),
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      FirstOrderTRAmenable κ → CountableChoiceOn (vRank (succ κ)) →
      A₀ ⊆ vRank κ → α₀ ∈ H → θ₀ ∈ H →
      A₀ ∈ vRank α₀ → θ₀ ∈ vRank α₀ →
      vRank (succ κ) ⊆ vRank α₀ →
      (∀ i, i ∈ omega V → app (oneExtSeed κ p) i ∈ vRank α₀) →
      (∀ X, X ∈ vRank (succ κ) → ∀ y₁ y₂, y₁ ∈ vRank α₀ → y₂ ∈ vRank α₀ →
        φ₄.sat (vRank α₀) (env4 X y₁ A₀ θ₀) →
        φ₄.sat (vRank α₀) (env4 X y₂ A₀ θ₀) → y₁ = y₂) →
      (∀ i, i ∈ omega V →
        ∃ X, X ∈ vRank (succ κ) ∧ φ₄.sat (vRank α₀) (env4 X (app (oneExtSeed κ p) i) A₀ θ₀)) →
      False := by
  letI := m.modelsZF.interface
  intro φ₄ κ H p A₀ α₀ θ₀ oκ oH ep cp hTR hAC₁ hA₀ hα₀ hθ₀ hA_in hθ_in hv1_sub hb_in h_fun h_cov
  exact _root_.Bk.no_1extendible_trAmenable_acOmegaVk1_OD_surjection_covers_seeds φ₄
    oκ oH ep cp hTR hAC₁ hA₀ hα₀ hθ₀ hA_in hθ_in hv1_sub hb_in h_fun h_cov

theorem ModelsZFAxioms.oneExtendible_acOmegaVk2_seed_sup_lt_theta_vRank_succ
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      CountableChoiceOn (vRank (succ (succ κ))) →
      Ord (seedSup κ p) ∧
      seedSup κ p ∈ H ∧
      (∀ i, i ∈ omega V → app (oneExtSeed κ p) i ∈ seedSup κ p) ∧
      (∃ Wstar Fstar, Wstar ⊆ vRank (succ κ) ∧ Onto Fstar Wstar (seedSup κ p)) := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp hAC₂
  exact _root_.Bk.oneExtendible_acOmegaVk2_seed_sup_lt_theta_vRank_succ oκ oH ep cp hAC₂

theorem ModelsZFAxioms.oneExtendible_trAmenable_dcOmega_strict_gap_KH_lt_theta_vRank_succ
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      FirstOrderTRAmenable κ → DependentChoiceOmega V →
      Ord (seedSup κ p) ∧
      seedSup κ p ∈ H ∧
      (∃ Wstar Fstar, Wstar ⊆ vRank (succ κ) ∧ Onto Fstar Wstar (seedSup κ p)) ∧
      ∀ (φ₄ : Formula Var4) (α₀ A₀ θ₀ : V),
        α₀ ∈ H → A₀ ⊆ vRank κ → θ₀ ∈ H →
        A₀ ∈ vRank α₀ → θ₀ ∈ vRank α₀ →
        vRank (succ κ) ⊆ vRank α₀ → seedSup κ p ⊆ vRank α₀ →
        (∀ X, X ∈ vRank (succ κ) → ∀ y₁ y₂, y₁ ∈ vRank α₀ → y₂ ∈ vRank α₀ →
          φ₄.sat (vRank α₀) (env4 X y₁ A₀ θ₀) →
          φ₄.sat (vRank α₀) (env4 X y₂ A₀ θ₀) → y₁ = y₂) →
        ¬ (∀ β, β ∈ seedSup κ p →
            ∃ X, X ∈ vRank (succ κ) ∧ φ₄.sat (vRank α₀) (env4 X β A₀ θ₀)) := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp hTR hDC
  exact _root_.Bk.oneExtendible_trAmenable_dcOmega_strict_gap_KH_lt_theta_vRank_succ
    oκ oH ep cp hTR (_root_.Bk.dcOmega_imp_countableChoiceOn hDC _)

end Bk
