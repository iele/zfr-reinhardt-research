import TwoTargetExtendibleFilterPassingCliff

/-!
# Reverse-Calibration of `NoBerkeley`'s Exact Minimal Pure-`ZF` Threshold (`Wave 67 Gen-177`, `LW-539`)

Track IV of `zfr-reinhardt-research`:
Calibrates the exact minimal pure-`ZF` passing threshold refuted by `TwoTargetExt`
(and hence by one closed-rank embedding `d : V_{θ₁} ≺ V_{θ₂}` together with unbounded
1-extendible targets at `κ`) — strictly localizing the moved ordinal below any
subset `δ ⊆ κ` — in pure first-order `ZF` (**zero `AC`, zero `DC`, zero `UA`, zero `sorry`**).

## Threshold Hierarchy under `TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e`
```
  FilterPassingIntI3 κ
    ⟹ ListPassingIntI3 κ
    ⟹ TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e
    ⟸ BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e   (for any δ ⊆ κ)
```
and `TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e → False` in pure `ZF`,
so all four principles are simultaneously refuted.

All main theorems are lifted to `Bk.ModelsZFAxioms.*`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section TwoMapsMinimalThresholdCalibration

variable {V : Type} [ZF V]

/-! ## Section 1: Localized Twin-Filter-Passing Definition -/

/-- Localized single-filter passing axiom below `δ ⊆ κ`:
    for every `(b, s)` satisfying `TwoTargetTwinSeries κ H₁ H₂ d e b s`,
    there exist a non-trivial internal elementary embedding `t : V_κ ≺ V_κ`
    and an ordinal `x ∈ δ` such that `app t x ≠ x` and
    `diff κ (movedSet t κ) ∈ listInterFilter κ s`. -/
def BoundedTwinFilterPassingIntI3 (δ κ H₁ H₂ _θ₁ _θ₂ d e : V) : Prop :=
  ∀ b s, TwoTargetTwinSeries κ H₁ H₂ d e b s →
    ∃ t x,
      IsIntElem (vRank κ) t ∧
      x ∈ δ ∧ app t x ≠ x ∧
      diff κ (movedSet t κ) ∈ listInterFilter κ s

/-! ## Section 2: Pure-`ZF` Threshold Implications & Refutations -/

/-- Any `ω`-list-passing axiom at `κ` yields `TwinFilterPassingIntI3`
    for any `(H₁, H₂, θ₁, θ₂, d, e)`. -/
theorem twinFilterPassing_of_listPassing {κ H₁ H₂ θ₁ θ₂ d e : V}
    (hlp : ListPassingIntI3 κ) :
    TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e := by
  intro b s w
  obtain ⟨t, x, ht, hpass, hxκ, hne⟩ := hlp s w.list
  exact ⟨t, x, ht, hxκ, hne, (mem_listInterFilter_diff_movedSet w.list).mpr hpass⟩

/-- Monotonicity: if `δ ⊆ κ`, localized twin-filter passing below `δ` implies
    `TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e`. -/
theorem twinFilterPassing_of_bounded {δ κ H₁ H₂ θ₁ θ₂ d e : V}
    (hδ : δ ⊆ κ)
    (hbd : BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e) :
    TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e := by
  intro b s w
  obtain ⟨t, x, ht, hxδ, hne, hdiff⟩ := hbd b s w
  exact ⟨t, x, ht, hδ x hxδ, hne, hdiff⟩

/-- **Localized Pure-`ZF` Refutation (`no_twoTargetExt_boundedTwinFilterPassing`, `⊢ False`)**:
    For any `δ ⊆ κ`, `TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e` together with
    `BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e` is inconsistent in pure `ZF`. -/
theorem no_twoTargetExt_boundedTwinFilterPassing {δ κ H₁ H₂ θ₁ θ₂ d e : V}
    (hδ : δ ⊆ κ)
    (ht : TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e)
    (hbd : BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e) : False :=
  no_twoTargetExt_twinFilterPassingIntI3 ht (twinFilterPassing_of_bounded hδ hbd)

/-- **Master Pure-`ZF` Theorem (`no_berkeley_minimal_threshold_hierarchy`)**:
    Under `TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e`, the complete passing-threshold
    implication chain holds and every threshold in the hierarchy is refuted
    in pure first-order `ZF` (zero `AC`, zero `DC`, zero `UA`). -/
theorem no_berkeley_minimal_threshold_hierarchy {κ H₁ H₂ θ₁ θ₂ d e : V}
    (ht : TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e) :
    (FilterPassingIntI3 κ → ListPassingIntI3 κ) ∧
    (ListPassingIntI3 κ → TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e) ∧
    (∀ δ, δ ⊆ κ →
      BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e →
      TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e) ∧
    ¬ TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e ∧
    ¬ ListPassingIntI3 κ ∧
    ¬ FilterPassingIntI3 κ ∧
    (∀ δ, δ ⊆ κ → ¬ BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e) := by
  have oκ : Ord κ := ht.1.ord
  have hFL : FilterPassingIntI3 κ → ListPassingIntI3 κ :=
    listPassingIntI3_of_filterPassingIntI3 oκ
  have hLT : ListPassingIntI3 κ → TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e :=
    twinFilterPassing_of_listPassing
  have hBT : ∀ δ, δ ⊆ κ →
      BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e →
      TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e :=
    fun _ hδ hbd => twinFilterPassing_of_bounded hδ hbd
  have hnT : ¬ TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e :=
    fun htwin => no_twoTargetExt_twinFilterPassingIntI3 ht htwin
  have hnL : ¬ ListPassingIntI3 κ := fun hlp => hnT (hLT hlp)
  have hnF : ¬ FilterPassingIntI3 κ := fun hfp => hnL (hFL hfp)
  have hnB : ∀ δ, δ ⊆ κ → ¬ BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e :=
    fun δ hδ hbd => hnT (hBT δ hδ hbd)
  exact ⟨hFL, hLT, hBT, hnT, hnL, hnF, hnB⟩

/-- **Global Extendibility Corollary (`no_twoTargetExt_with_global_listPassing_or_filterPassing`)**:
    One closed-rank embedding `d : V_{θ₁} ≺ V_{θ₂}` (`crit(d) = κ`, `app d κ = H₁`,
    `κ ∈ θ₁`, `H₁ ∈ θ₂`) together with unbounded 1-extendible targets at `κ`
    simultaneously refutes `FilterPassingIntI3 κ`, `ListPassingIntI3 κ`,
    `TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e`, and
    `BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e` for every `δ ⊆ κ`
    in pure first-order `ZF`. -/
theorem no_twoTargetExt_with_global_listPassing_or_filterPassing {κ H₁ θ₁ θ₂ d : V}
    (cκ : ClosedRank κ) (cH₁ : ClosedRank H₁)
    (cθ₁ : ClosedRank θ₁) (cθ₂ : ClosedRank θ₂)
    (hκθ₁ : κ ∈ θ₁) (hH₁θ₂ : H₁ ∈ θ₂)
    (ed : ElemEmb (vRank θ₁) (vRank θ₂) d) (cd : CriticalAt d κ) (hdκ : app d κ = H₁)
    (hunb : ∀ α, Ord α → ∃ H e, Ord H ∧ α ∈ H ∧
      ElemEmb (vRank (succ κ)) (vRank (succ H)) e ∧ CriticalAt e κ) :
    ¬ FilterPassingIntI3 κ ∧
    ¬ ListPassingIntI3 κ ∧
    (∃ H₂ e,
      TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e ∧
      ¬ TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e ∧
      ∀ δ, δ ⊆ κ → ¬ BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e) := by
  obtain ⟨H₂, e, oH₂, hH₁₂, ee, ce⟩ := hunb H₁ cH₁.ord
  have cH₂ : ClosedRank H₂ := (OneExtendible.props cκ.ord oH₂ ee ce).2.2.2.2
  have ht : TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e :=
    ⟨cκ, cH₁, cH₂, cθ₁, cθ₂, hκθ₁, hH₁θ₂, hH₁₂, ed, cd, hdκ, ee, ce⟩
  obtain ⟨_, _, _, hnT, hnL, hnF, hnB⟩ := no_berkeley_minimal_threshold_hierarchy ht
  exact ⟨hnF, hnL, H₂, e, ht, hnT, hnB⟩

/-! ## Section 3: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.twinFilterPassing_of_listPassing
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ H₂ θ₁ θ₂ d e : V,
      ListPassingIntI3 κ → TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ hlp => Bk.twinFilterPassing_of_listPassing hlp

theorem ModelsZFAxioms.twinFilterPassing_of_bounded
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ κ H₁ H₂ θ₁ θ₂ d e : V,
      δ ⊆ κ →
      BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e →
      TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ _ hδ hbd => Bk.twinFilterPassing_of_bounded hδ hbd

theorem ModelsZFAxioms.no_twoTargetExt_boundedTwinFilterPassing
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ κ H₁ H₂ θ₁ θ₂ d e : V,
      δ ⊆ κ →
      TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e →
      BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ _ hδ ht hbd => Bk.no_twoTargetExt_boundedTwinFilterPassing hδ ht hbd

theorem ModelsZFAxioms.no_berkeley_minimal_threshold_hierarchy
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ H₂ θ₁ θ₂ d e : V,
      TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e →
      (FilterPassingIntI3 κ → ListPassingIntI3 κ) ∧
      (ListPassingIntI3 κ → TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e) ∧
      (∀ δ, δ ⊆ κ →
        BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e →
        TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e) ∧
      ¬ TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e ∧
      ¬ ListPassingIntI3 κ ∧
      ¬ FilterPassingIntI3 κ ∧
      (∀ δ, δ ⊆ κ → ¬ BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ ht => Bk.no_berkeley_minimal_threshold_hierarchy ht

theorem ModelsZFAxioms.no_twoTargetExt_with_global_listPassing_or_filterPassing
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ θ₁ θ₂ d : V,
      ClosedRank κ → ClosedRank H₁ → ClosedRank θ₁ → ClosedRank θ₂ →
      κ ∈ θ₁ → H₁ ∈ θ₂ →
      ElemEmb (vRank θ₁) (vRank θ₂) d → CriticalAt d κ → app d κ = H₁ →
      (∀ α, Ord α → ∃ H e, Ord H ∧ α ∈ H ∧
        ElemEmb (vRank (succ κ)) (vRank (succ H)) e ∧ CriticalAt e κ) →
      ¬ FilterPassingIntI3 κ ∧
      ¬ ListPassingIntI3 κ ∧
      (∃ H₂ e,
        TwoTargetExt κ H₁ H₂ θ₁ θ₂ d e ∧
        ¬ TwinFilterPassingIntI3 κ H₁ H₂ θ₁ θ₂ d e ∧
        ∀ δ, δ ⊆ κ → ¬ BoundedTwinFilterPassingIntI3 δ κ H₁ H₂ θ₁ θ₂ d e) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ cκ cH₁ cθ₁ cθ₂ hκθ₁ hH₁θ₂ ed cd hdκ hunb =>
    Bk.no_twoTargetExt_with_global_listPassing_or_filterPassing
      cκ cH₁ cθ₁ cθ₂ hκθ₁ hH₁θ₂ ed cd hdκ hunb

end TwoMapsMinimalThresholdCalibration
end
end Bk
