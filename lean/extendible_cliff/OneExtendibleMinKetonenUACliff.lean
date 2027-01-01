import OneExtendibleCanonicalFilterAndTransfiniteDCCliff

/-!
# Minimal-Rank Trace + Local Ketonen `UA` First-Order `ZF` Cliff (`Wave 61 Gen-171`, `LW-521`)

24th `extendible_cliff/` End-to-End First-Order `ZF` Module (`OneExtendibleMinKetonenUACliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`**):

1. **`SingletonMinKetonenFiber κ`**: local Ketonen `UA` at the minimal rank of `nonprincipalKW κ`.
2. **Internal First-Order Formula Coding & `UP IsVModel` Satisfaction (`fmlSet`, `IsSatRelM`, `IsIntElemM`, `IsIntElem`)**:
   - Uniformly `UP IsVModel`-definable internal Tarski truth on any set model `X`, compatible with
     nonstandard `omega V`.
   - `IsIntElem.toElementary`: every internally elementary `IsIntElem X q` (`X ≠ ∅`) is a genuine
     metatheoretic `Elementary X q`.
   - `IsIntElem.restrict_fixedCut`: for any `ClosedRank κ` and `q`-fixed cut `η ∈ qFixedCuts κ q`,
     `IsIntElem (vRank κ) q → IsIntElem (vRank η) (graph (vRank η) (app q))`.
   - `CofinalIntElemM`: cofinal fixed-cut internal elementarity, preserved by every
     `selfLiftFixed κ q n` (`n ∈ omega V`) via `up3_step_iter_holds`.
3. **Unconditional Least-`I_3`-Crit Stretching (`oneExtendible_least_intI3_crit_stretches_kappa`)**:
   For any 1-extendible witness `(κ, H, p)`, the least critical point `c_min` of any
   `IsIntElem (vRank κ) q` is stretched at `κ` by `p`: `app (app p q₀) κ ≠ κ`,
   `κ ∈ app (app p q₀) κ`, and `movedSet q₀ κ ∈ trace p κ κ`.
4. **Minimal-Rank Trace + Local Ketonen `UA` Cliff (`⊢ False`) & Corona / Non-`UA` Theorem**:
   - `no_1extendible_minRankTrace_cofinalIntElem_movedSet_in_ideal`
   - `no_1extendible_minRankTrace_intElem_movedSet_in_ideal`
   - `no_1extendible_intFirstOrderTR0_minRankTrace_and_singletonMinFiber` (`⊢ False`)
   - `oneExtendible_intFirstOrderTR0_minRankTrace_forces_corona_and_non_ua`
   - Plus `Bk.ModelsZFAxioms.*` lifts for all headline theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleMinKetonenUACliff

variable {V : Type} [ZF V]

private theorem isVM_tr171 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem ex_mem_of_ne_empty171 {a : V} (h : a ≠ ∅) : ∃ x, x ∈ a := by
  apply Classical.byContradiction
  intro hno
  apply h
  exact ext fun x =>
    ⟨fun hx => (hno ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩

private theorem first_spec171 {h a : V} (oh : Ord h) (sub : a ⊆ h) (hn : a ≠ ∅) :
    first a ∈ a ∧ ∀ y, y ∈ a → first a ⊆ y := by
  obtain ⟨z, hz, hmin⟩ := oh.minimal sub hn
  have eq : first a = z := by
    apply desc_eq (p := fun x => x ∈ a ∧ ∀ y, y ∈ a → x ⊆ y) ⟨hz, hmin⟩
    intro w hw
    exact ext fun u => ⟨hw.2 z hz u, hmin w hw.1 u⟩
  rw [eq]
  exact ⟨hz, hmin⟩

private theorem isVModel_omega_mem {M n : V} (hM : IsVModel M) (hn : n ∈ omega V) : n ∈ M := by
  rcases hM with ⟨α, cα, rfl⟩ | ⟨α, cα, rfl⟩
  · exact ord_mem_vRank cα.ord (cα.ord.mem_trans cα.omega_mem hn)
  · exact vRank_mono_mem cα.ord.succ (self_mem_succ α) _
      (ord_mem_vRank cα.ord (cα.ord.mem_trans cα.omega_mem hn))

private theorem ord_bin_mem171 {α β₁ β₂ : V} (oα : Ord α) (h₁ : β₁ ∈ α) (h₂ : β₂ ∈ α) :
    bin β₁ β₂ ∈ α ∧ β₁ ⊆ bin β₁ β₂ ∧ β₂ ⊆ bin β₁ β₂ := by
  have o1 : Ord β₁ := oα.mem h₁
  have o2 : Ord β₂ := oα.mem h₂
  rcases o1.trichotomy o2 with hlt | rfl | hgt
  · have heq : bin β₁ β₂ = β₂ := ext fun z => ⟨fun hz => (mem_bin.mp hz).elim
      (o2.mem_trans hlt) id, fun hz => mem_bin.mpr (.inr hz)⟩
    rw [heq]; exact ⟨h₂, fun z hz => o2.mem_trans hlt hz, fun _ hz => hz⟩
  · have heq : bin β₁ β₁ = β₁ := ext fun z => by rw [mem_bin, or_self]
    rw [heq]; exact ⟨h₁, fun _ hz => hz, fun _ hz => hz⟩
  · have heq : bin β₁ β₂ = β₁ := ext fun z => ⟨fun hz => (mem_bin.mp hz).elim id
      (o1.mem_trans hgt), fun hz => mem_bin.mpr (.inl hz)⟩
    rw [heq]; exact ⟨h₁, fun _ hz => hz, fun z hz => o1.mem_trans hgt hz⟩

private theorem op_mem_vRank_limit171 {α x y : V} (oα : Ord α)
    (hlim : ∀ β, β ∈ α → succ β ∈ α) (hx : x ∈ vRank α) (hy : y ∈ vRank α) :
    op x y ∈ vRank α := by
  obtain ⟨β₁, hβ₁, hx₁⟩ := (mem_vRank_iff oα).mp hx
  obtain ⟨β₂, hβ₂, hy₂⟩ := (mem_vRank_iff oα).mp hy
  obtain ⟨hβα, h1, h2⟩ := ord_bin_mem171 oα hβ₁ hβ₂
  let β := bin β₁ β₂
  have oβ : Ord β := oα.mem hβα
  have hxβ : x ∈ vRank (succ β) := by
    rw [vRank_succ oβ]; exact mem_pow.mpr fun z hz => vRank_mono_sub (oα.mem hβ₁) oβ h1 z (hx₁ z hz)
  have hyβ : y ∈ vRank (succ β) := by
    rw [vRank_succ oβ]; exact mem_pow.mpr fun z hz => vRank_mono_sub (oα.mem hβ₂) oβ h2 z (hy₂ z hz)
  have hup_mem : ∀ {γ a b : V}, Ord γ → a ∈ vRank γ → b ∈ vRank γ → up a b ∈ vRank (succ γ) := by
    intro γ a b oγ ha hb
    rw [vRank_succ oγ]
    exact mem_pow.mpr fun z hz => (mem_up.mp hz).elim (fun h => h ▸ ha) (fun h => h ▸ hb)
  have h1' : up x x ∈ vRank (succ (succ β)) := hup_mem oβ.succ hxβ hxβ
  have h2' : up x y ∈ vRank (succ (succ β)) := hup_mem oβ.succ hxβ hyβ
  have hop : op x y ∈ vRank (succ (succ (succ β))) := hup_mem oβ.succ.succ h1' h2'
  have hs3 : succ (succ (succ β)) ∈ α := hlim _ (hlim _ (hlim _ hβα))
  exact vRank_mono_mem oα hs3 _ hop

private theorem sub_vRank_succ_of_sub {α x : V} (oα : Ord α) (hx : x ⊆ vRank α) :
    x ∈ vRank (succ α) := by
  rw [vRank_succ oα]
  exact mem_pow.mpr hx

private theorem funcs_mem_vRank_succ_succ {α a b : V} (oα : Ord α)
    (hlim : ∀ β, β ∈ α → succ β ∈ α) (ha : a ⊆ vRank α) (hb : b ⊆ vRank α) :
    funcs a b ∈ vRank (succ (succ α)) := by
  have hsub : funcs a b ⊆ vRank (succ α) := by
    intro f hf
    have hfun : IsFun f a b := mem_funcs.mp hf
    refine sub_vRank_succ_of_sub oα fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := hfun.mem.mp hz
    exact op_mem_vRank_limit171 oα hlim (ha x hx) (hb _ (hfun.app hx))
  exact sub_vRank_succ_of_sub oα.succ hsub

/-! ## Section 0: Local Ketonen `UA` Predicate -/

/-- Singleton minimal-rank fiber of cobounded Ketonen ultrafilters on `κ`
    (local Ketonen `UA` at `minKetonenRank κ`). -/
def SingletonMinKetonenFiber (κ : V) : Prop :=
  ∀ u₁ u₂, u₁ ∈ minKetonenFiber κ → u₂ ∈ minKetonenFiber κ → u₁ = u₂

/-! ## Section 1: Internal First-Order Formula Coding & `UP IsVModel` Satisfaction -/

/-- Natural-number tags for internal first-order formula constructors. -/
def tagEq : V := ∅
def tagMem : V := succ tagEq
def tagNeg : V := succ tagMem
def tagAnd : V := succ tagNeg
def tagAll : V := succ tagAnd

private theorem tags_mem_omega :
    tagEq ∈ omega V ∧ tagMem ∈ omega V ∧ tagNeg ∈ omega V ∧ tagAnd ∈ omega V ∧ tagAll ∈ omega V := by
  have h0 : tagEq ∈ omega V := empty_mem_omega
  have h1 : tagMem ∈ omega V := succ_mem_omega h0
  have h2 : tagNeg ∈ omega V := succ_mem_omega h1
  have h3 : tagAnd ∈ omega V := succ_mem_omega h2
  have h4 : tagAll ∈ omega V := succ_mem_omega h3
  exact ⟨h0, h1, h2, h3, h4⟩

private theorem tags_distinct :
    (tagEq : V) ≠ tagMem ∧ (tagEq : V) ≠ tagNeg ∧ (tagEq : V) ≠ tagAnd ∧ (tagEq : V) ≠ tagAll ∧
    (tagMem : V) ≠ tagNeg ∧ (tagMem : V) ≠ tagAnd ∧ (tagMem : V) ≠ tagAll ∧
    (tagNeg : V) ≠ tagAnd ∧ (tagNeg : V) ≠ tagAll ∧
    (tagAnd : V) ≠ tagAll := by
  have hne : ∀ {a b : V}, a ∈ b → a ≠ b := fun h heq => mem_not_self _ (heq ▸ h)
  have h01 : (tagEq : V) ∈ tagMem := self_mem_succ _
  have h12 : (tagMem : V) ∈ tagNeg := self_mem_succ _
  have h23 : (tagNeg : V) ∈ tagAnd := self_mem_succ _
  have h34 : (tagAnd : V) ∈ tagAll := self_mem_succ _
  have o3 : Ord (tagAnd : V) := ord_omega.mem tags_mem_omega.2.2.2.1
  have o4 : Ord (tagAll : V) := ord_omega.mem tags_mem_omega.2.2.2.2
  have h02 : tagEq ∈ tagNeg := (ord_omega.mem tags_mem_omega.2.2.1).mem_trans h12 h01
  have h03 : tagEq ∈ tagAnd := o3.mem_trans h23 h02
  have h04 : tagEq ∈ tagAll := o4.mem_trans h34 h03
  have h13 : tagMem ∈ tagAnd := o3.mem_trans h23 h12
  have h14 : tagMem ∈ tagAll := o4.mem_trans h34 h13
  have h24 : tagNeg ∈ tagAll := o4.mem_trans h34 h23
  exact ⟨hne h01, hne h02, hne h03, hne h04, hne h12, hne h13, hne h14, hne h23, hne h24, hne h34⟩

/-- Internal formula constructors with variable indices in `omega V`. -/
def cEq (i j : V) : V := op tagEq (op i j)
def cMem (i j : V) : V := op tagMem (op i j)
def cNeg (φ : V) : V := op tagNeg φ
def cAnd (φ ψ : V) : V := op tagAnd (op φ ψ)
def cAll (i φ : V) : V := op tagAll (op i φ)

/-- `Fml` is closed under the 5 internal formula constructors over variable index set `om`. -/
def FmlClosed (om Fml : V) : Prop :=
  (∀ i, i ∈ om → ∀ j, j ∈ om → cEq i j ∈ Fml ∧ cMem i j ∈ Fml) ∧
  (∀ φ, φ ∈ Fml → cNeg φ ∈ Fml) ∧
  (∀ φ, φ ∈ Fml → ∀ ψ, ψ ∈ Fml → cAnd φ ψ ∈ Fml) ∧
  (∀ i, i ∈ om → ∀ φ, φ ∈ Fml → cAll i φ ∈ Fml)

/-- Internal base formula set (atomic equations and memberships). -/
def fmlBase : V :=
  un (repl (omega V) (fun i =>
    un (repl (omega V) (fun j => up (cEq i j) (cMem i j)))))

theorem mem_fmlBase {φ : V} :
    φ ∈ (fmlBase : V) ↔ ∃ i, i ∈ omega V ∧ ∃ j, j ∈ omega V ∧ (φ = cEq i j ∨ φ = cMem i j) := by
  have dIn : ∀ i : V, T₁ (fun j : V => up (cEq i j) (cMem i j)) := by
    intro i Γ x dx; unfold cEq cMem tagEq tagMem; exact up_df (op_df (.par ∅) (op_df (.par i) dx)) (op_df (succ_df (.par ∅)) (op_df (.par i) dx))
  have dOut : T₁ (fun i : V => un (repl (omega V) (fun j => up (cEq i j) (cMem i j)))) := by
    intro Γ x dx; unfold cEq cMem tagEq tagMem; definable
  unfold fmlBase
  rw [mem_un]
  constructor
  · rintro ⟨A, hA, hφA⟩
    obtain ⟨i, hi, rfl⟩ := (mem_repl dOut).mp hA
    obtain ⟨B, hB, hφB⟩ := mem_un.mp hφA
    obtain ⟨j, hj, rfl⟩ := (mem_repl (dIn i)).mp hB
    exact ⟨i, hi, j, hj, mem_up.mp hφB⟩
  · rintro ⟨i, hi, j, hj, h⟩
    refine ⟨_, (mem_repl dOut).mpr ⟨i, hi, rfl⟩, ?_⟩
    exact mem_un.mpr ⟨up (cEq i j) (cMem i j),
      (mem_repl (dIn i)).mpr ⟨j, hj, rfl⟩,
      mem_up.mpr h⟩

/-- One step of internal formula formation. -/
def fmlStep (F : V) : V :=
  bin (bin F (repl F cNeg))
    (bin (un (repl F (fun φ => repl F (fun ψ => cAnd φ ψ))))
         (un (repl (omega V) (fun i => repl F (fun φ => cAll i φ)))))

private theorem fmlStep_df : T₁ (fmlStep (V := V)) := by
  intro Γ x dx
  unfold fmlStep cNeg cAnd cAll tagNeg tagAnd tagAll tagMem tagEq
  definable

theorem mem_fmlStep {F φ : V} :
    φ ∈ fmlStep F ↔
      φ ∈ F ∨
      (∃ ψ, ψ ∈ F ∧ φ = cNeg ψ) ∨
      (∃ ψ₁, ψ₁ ∈ F ∧ ∃ ψ₂, ψ₂ ∈ F ∧ φ = cAnd ψ₁ ψ₂) ∨
      (∃ i, i ∈ omega V ∧ ∃ ψ, ψ ∈ F ∧ φ = cAll i ψ) := by
  have dNeg : T₁ (cNeg (V := V)) := by
    intro Γ x dx; unfold cNeg tagNeg tagMem tagEq; definable
  have dAnd1 : T₁ (fun ψ₁ : V => repl F (fun ψ₂ => cAnd ψ₁ ψ₂)) := by
    intro Γ x dx; unfold cAnd tagAnd tagNeg tagMem tagEq; definable
  have dAnd2 : ∀ ψ₁ : V, T₁ (fun ψ₂ : V => cAnd ψ₁ ψ₂) := by
    intro ψ₁ Γ x dx; unfold cAnd tagAnd tagNeg tagMem tagEq; definable
  have dAll1 : T₁ (fun i : V => repl F (fun ψ => cAll i ψ)) := by
    intro Γ x dx; unfold cAll tagAll tagAnd tagNeg tagMem tagEq; definable
  have dAll2 : ∀ i : V, T₁ (fun ψ : V => cAll i ψ) := by
    intro i Γ x dx; unfold cAll tagAll tagAnd tagNeg tagMem tagEq; definable
  unfold fmlStep
  rw [mem_bin, mem_bin, mem_bin]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl h
    · obtain ⟨ψ, hψ, rfl⟩ := (mem_repl dNeg).mp h
      exact Or.inr (Or.inl ⟨ψ, hψ, rfl⟩)
    · obtain ⟨A, hA, hφA⟩ := mem_un.mp h
      obtain ⟨ψ₁, hψ₁, rfl⟩ := (mem_repl dAnd1).mp hA
      obtain ⟨ψ₂, hψ₂, rfl⟩ := (mem_repl (dAnd2 ψ₁)).mp hφA
      exact Or.inr (Or.inr (Or.inl ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩))
    · obtain ⟨A, hA, hφA⟩ := mem_un.mp h
      obtain ⟨i, hi, rfl⟩ := (mem_repl dAll1).mp hA
      obtain ⟨ψ, hψ, rfl⟩ := (mem_repl (dAll2 i)).mp hφA
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, ψ, hψ, rfl⟩))
  · rintro (h | ⟨ψ, hψ, rfl⟩ | ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩ | ⟨i, hi, ψ, hψ, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ((mem_repl dNeg).mpr ⟨ψ, hψ, rfl⟩))
    · refine Or.inr (Or.inl (mem_un.mpr ⟨_, (mem_repl dAnd1).mpr ⟨ψ₁, hψ₁, rfl⟩, ?_⟩))
      exact (mem_repl (dAnd2 ψ₁)).mpr ⟨ψ₂, hψ₂, rfl⟩
    · refine Or.inr (Or.inr (mem_un.mpr ⟨_, (mem_repl dAll1).mpr ⟨i, hi, rfl⟩, ?_⟩))
      exact (mem_repl (dAll2 i)).mpr ⟨ψ, hψ, rfl⟩

/-- `fmlLevel n` is the set of internal formulas of syntactic depth at most `n`. -/
def fmlLevel : V := omegaRec fmlBase fmlStep

/-- `fmlSet` is the set of all internal first-order formulas (in `vRank (succ (omega V))`). -/
def fmlSet : V := un (repl (omega V) (app fmlLevel))

theorem fmlLevel_sub_succ {n : V} (hn : n ∈ omega V) :
    app fmlLevel n ⊆ app fmlLevel (succ n) := by
  intro φ hφ
  unfold fmlLevel
  rw [omegaRec_succ fmlStep_df hn]
  exact mem_fmlStep.mpr (Or.inl hφ)

theorem fmlLevel_mono {m n : V} (hm : m ∈ omega V) (hn : n ∈ omega V) (hmn : m ⊆ n) :
    app fmlLevel m ⊆ app fmlLevel n := by
  have dP : D₁ (fun k : V => m ⊆ k → app fmlLevel m ⊆ app fmlLevel k) := by
    intro Γ x dx; unfold fmlLevel; definable
  have hall : ∀ k, k ∈ omega V → (m ⊆ k → app fmlLevel m ⊆ app fmlLevel k) := by
    refine omega_induction _ dP (fun hm0 => ?_) (fun k hk ih hmsk => ?_)
    · have hm_eq : m = ∅ := ext fun z => ⟨fun hz => hm0 z hz, fun hz => (not_mem_empty _ hz).elim⟩
      rw [hm_eq]; exact fun _ h => h
    · rcases ((ord_omega.mem hm).subset_iff (ord_omega.mem (succ_mem_omega hk))).mp hmsk with
        hlt | heq
      · have hsub : m ⊆ k := by
          rcases mem_succ.mp hlt with hmk | rfl
          · exact fun z hz => (ord_omega.mem hk).mem_trans hmk hz
          · exact fun _ h => h
        exact fun φ hφ => fmlLevel_sub_succ hk φ (ih hsub φ hφ)
      · rw [heq]; exact fun _ h => h
  exact hall n hn hmn

theorem mem_fmlSet_iff {φ : V} : φ ∈ (fmlSet : V) ↔ ∃ n, n ∈ omega V ∧ φ ∈ app fmlLevel n := by
  have dApp : T₁ (fun n : V => app fmlLevel n) := by intro Γ x dx; exact app_df (.par fmlLevel) dx
  unfold fmlSet; rw [mem_un]
  exact ⟨fun ⟨A, hA, hφA⟩ => by
      obtain ⟨n, hn, rfl⟩ := (mem_repl dApp).mp hA
      exact ⟨n, hn, hφA⟩,
    fun ⟨n, hn, hφn⟩ => ⟨app fmlLevel n, (mem_repl dApp).mpr ⟨n, hn, rfl⟩, hφn⟩⟩

theorem fmlSet_closed : FmlClosed (omega V) fmlSet := by
  refine ⟨fun i hi j hj => ⟨?_, ?_⟩, fun φ hφ => ?_, fun φ hφ ψ hψ => ?_, fun i hi φ hφ => ?_⟩
  · refine mem_fmlSet_iff.mpr ⟨∅, empty_mem_omega, ?_⟩
    unfold fmlLevel; rw [omegaRec_zero fmlStep_df]
    exact mem_fmlBase.mpr ⟨i, hi, j, hj, Or.inl rfl⟩
  · refine mem_fmlSet_iff.mpr ⟨∅, empty_mem_omega, ?_⟩
    unfold fmlLevel; rw [omegaRec_zero fmlStep_df]
    exact mem_fmlBase.mpr ⟨i, hi, j, hj, Or.inr rfl⟩
  · obtain ⟨n, hn, hφn⟩ := mem_fmlSet_iff.mp hφ
    refine mem_fmlSet_iff.mpr ⟨succ n, succ_mem_omega hn, ?_⟩
    unfold fmlLevel; rw [omegaRec_succ fmlStep_df hn]
    exact mem_fmlStep.mpr (Or.inr (Or.inl ⟨φ, hφn, rfl⟩))
  · obtain ⟨n₁, hn₁, h1⟩ := mem_fmlSet_iff.mp hφ
    obtain ⟨n₂, hn₂, h2⟩ := mem_fmlSet_iff.mp hψ
    obtain ⟨hn, hs1, hs2⟩ := ord_bin_mem171 ord_omega hn₁ hn₂
    let n := bin n₁ n₂
    have h1' : φ ∈ app fmlLevel n := fmlLevel_mono hn₁ hn hs1 φ h1
    have h2' : ψ ∈ app fmlLevel n := fmlLevel_mono hn₂ hn hs2 ψ h2
    refine mem_fmlSet_iff.mpr ⟨succ n, succ_mem_omega hn, ?_⟩
    unfold fmlLevel; rw [omegaRec_succ fmlStep_df hn]
    exact mem_fmlStep.mpr (Or.inr (Or.inr (Or.inl ⟨φ, h1', ψ, h2', rfl⟩)))
  · obtain ⟨n, hn, hφn⟩ := mem_fmlSet_iff.mp hφ
    refine mem_fmlSet_iff.mpr ⟨succ n, succ_mem_omega hn, ?_⟩
    unfold fmlLevel; rw [omegaRec_succ fmlStep_df hn]
    exact mem_fmlStep.mpr (Or.inr (Or.inr (Or.inr ⟨i, hi, φ, hφn, rfl⟩)))

theorem fmlSet_min {G : V} (hG : FmlClosed (omega V) G) : fmlSet ⊆ G := by
  have dP : D₁ (fun n : V => app fmlLevel n ⊆ G) := by intro Γ x dx; unfold fmlLevel; definable
  have hall : ∀ n, n ∈ omega V → app fmlLevel n ⊆ G := by
    refine omega_induction _ dP ?_ ?_
    · intro φ hφ
      unfold fmlLevel at hφ; rw [omegaRec_zero fmlStep_df] at hφ
      obtain ⟨i, hi, j, hj, rfl | rfl⟩ := mem_fmlBase.mp hφ
      · exact (hG.1 i hi j hj).1
      · exact (hG.1 i hi j hj).2
    · intro n hn ih φ hφ
      unfold fmlLevel at hφ; rw [omegaRec_succ fmlStep_df hn] at hφ
      rcases mem_fmlStep.mp hφ with h | ⟨ψ, hψ, rfl⟩ | ⟨ψ₁, h1, ψ₂, h2, rfl⟩ | ⟨i, hi, ψ, hψ, rfl⟩
      · exact ih φ h
      · exact hG.2.1 ψ (ih ψ hψ)
      · exact hG.2.2.1 ψ₁ (ih ψ₁ h1) ψ₂ (ih ψ₂ h2)
      · exact hG.2.2.2 i hi ψ (ih ψ hψ)
  intro φ hφ
  obtain ⟨n, hn, hφn⟩ := mem_fmlSet_iff.mp hφ
  exact hall n hn φ hφn

theorem fmlSet_sub_vRank_omega : fmlSet ⊆ vRank (omega V) := by
  have ho : Ord (omega V) := ord_omega
  have hlim : ∀ β, β ∈ omega V → succ β ∈ omega V := fun _ h => succ_mem_omega h
  have h0 := ord_mem_vRank ho tags_mem_omega.1
  have h1 := ord_mem_vRank ho tags_mem_omega.2.1
  have h2 := ord_mem_vRank ho tags_mem_omega.2.2.1
  have h3 := ord_mem_vRank ho tags_mem_omega.2.2.2.1
  have h4 := ord_mem_vRank ho tags_mem_omega.2.2.2.2
  refine fmlSet_min ⟨fun i hi j hj => ⟨?_, ?_⟩, fun φ hφ => ?_, fun φ hφ ψ hψ => ?_, fun i hi φ hφ => ?_⟩
  · exact op_mem_vRank_limit171 ho hlim h0
      (op_mem_vRank_limit171 ho hlim (ord_mem_vRank ho hi) (ord_mem_vRank ho hj))
  · exact op_mem_vRank_limit171 ho hlim h1
      (op_mem_vRank_limit171 ho hlim (ord_mem_vRank ho hi) (ord_mem_vRank ho hj))
  · exact op_mem_vRank_limit171 ho hlim h2 hφ
  · exact op_mem_vRank_limit171 ho hlim h3 (op_mem_vRank_limit171 ho hlim hφ hψ)
  · exact op_mem_vRank_limit171 ho hlim h4
      (op_mem_vRank_limit171 ho hlim (ord_mem_vRank ho hi) hφ)

/-- Environment update at variable `i` to value `x`. -/
def envUpd (s i x : V) : V :=
  graph (omega V) (fun j => ifSet (j = i) x (app s j))

theorem envUpd_isFun {X s i x : V} (hs : IsFun s (omega V) X) (hi : i ∈ omega V) (hx : x ∈ X) :
    IsFun (envUpd s i x) (omega V) X ∧
    app (envUpd s i x) i = x ∧
    (∀ j, j ∈ omega V → j ≠ i → app (envUpd s i x) j = app s j) := by
  have df : T₁ (fun j : V => ifSet (j = i) x (app s j)) := by intro Γ z dz; definable
  have hfun : IsFun (envUpd s i x) (omega V) X :=
    isFun_graph df fun j hj => by
      by_cases hji : j = i
      · rw [ifSet_pos hji]; exact hx
      · rw [ifSet_neg hji]; exact hs.app hj
  refine ⟨hfun, ?_, fun j hj hne => ?_⟩
  · unfold envUpd; rw [app_graph df hi, ifSet_pos rfl]
  · unfold envUpd; rw [app_graph df hj, ifSet_neg hne]

/-- Relational `envUpd`: `s'` agrees with `s` everywhere on `om` except at `i`, where `s'(i) = x`. -/
def IsEnvUpdM (M om s s' i x : V) : Prop :=
  op i x ∈ s' ∧
  ∀ j, j ∈ om → j ≠ i → ∀ y, y ∈ M → (op j y ∈ s' ↔ op j y ∈ s)

theorem UP.isEnvUpdM {Γ : Ctx V} {om s s' i x : V → Γ.I → V}
    (dom : UT IsVModel Γ om) (ds : UT IsVModel Γ s) (ds' : UT IsVModel Γ s')
    (di : UT IsVModel Γ i) (dx : UT IsVModel Γ x) :
    UP IsVModel Γ (fun M idx => IsEnvUpdM M (om M idx) (s M idx) (s' M idx) (i M idx) (x M idx)) :=
  .and (UP.opMem isVM_tr171 di dx ds')
    (UP.ball isVM_tr171 dom
      (.imp (.neg (.eq .last di.old))
        (.all (.iff (UP.opMem isVM_tr171 UT.last.old .last ds'.old.old)
                    (UP.opMem isVM_tr171 UT.last.old .last ds.old.old)))))

theorem isEnvUpdM_iff {M X om s s' i x : V} (hM : IsVModel M)
    (hsM : s ∈ M) (hs : IsFun s om X) (hs' : IsFun s' om X) (hi : i ∈ om) :
    IsEnvUpdM M om s s' i x ↔
      app s' i = x ∧ ∀ j, j ∈ om → j ≠ i → app s' j = app s j := by
  constructor
  · rintro ⟨hix, hrest⟩
    refine ⟨(hs'.op_mem.mp hix).2.symm, fun j hj hji => ?_⟩
    have hop : op j (app s j) ∈ s := hs.op_mem.mpr ⟨hj, rfl⟩
    have hyM : app s j ∈ M := hM.val_mem hsM hop
    exact (hs'.op_mem.mp ((hrest j hj hji _ hyM).mpr hop)).2.symm
  · rintro ⟨hsi, hrest⟩
    refine ⟨hs'.op_mem.mpr ⟨hi, hsi.symm⟩, fun j hj hji y _ => ?_⟩
    rw [hs'.op_mem, hs.op_mem, hrest j hj hji]

/-- Simple `UP IsVModel` predicates for the 5 syntactic tags `tagEq`..`tagAll`. -/
def IsTag0M (x : V) : Prop := x = ∅
def IsTag1M (M x : V) : Prop := ∃ y, y ∈ M ∧ y = ∅ ∧ x = succ y
def IsTag2M (M x : V) : Prop := ∃ y, y ∈ M ∧ IsTag1M M y ∧ x = succ y
def IsTag3M (M x : V) : Prop := ∃ y, y ∈ M ∧ IsTag2M M y ∧ x = succ y
def IsTag4M (M x : V) : Prop := ∃ y, y ∈ M ∧ IsTag3M M y ∧ x = succ y

theorem UP.isTag0M {Γ : Ctx V} {x : V → Γ.I → V} (dx : UT IsVModel Γ x) :
    UP IsVModel Γ (fun M i => IsTag0M (x M i)) :=
  UP.isEmpty isVM_tr171 dx

theorem UP.isTag1M {Γ : Ctx V} {x : V → Γ.I → V} (dx : UT IsVModel Γ x) :
    UP IsVModel Γ (fun M i => IsTag1M M (x M i)) :=
  .ex (.and (UP.isEmpty isVM_tr171 .last) (UP.isSucc isVM_tr171 .last dx.old))

theorem UP.isTag2M {Γ : Ctx V} {x : V → Γ.I → V} (dx : UT IsVModel Γ x) :
    UP IsVModel Γ (fun M i => IsTag2M M (x M i)) :=
  .ex (.and (UP.isTag1M .last) (UP.isSucc isVM_tr171 .last dx.old))

theorem UP.isTag3M {Γ : Ctx V} {x : V → Γ.I → V} (dx : UT IsVModel Γ x) :
    UP IsVModel Γ (fun M i => IsTag3M M (x M i)) :=
  .ex (.and (UP.isTag2M .last) (UP.isSucc isVM_tr171 .last dx.old))

theorem UP.isTag4M {Γ : Ctx V} {x : V → Γ.I → V} (dx : UT IsVModel Γ x) :
    UP IsVModel Γ (fun M i => IsTag4M M (x M i)) :=
  .ex (.and (UP.isTag3M .last) (UP.isSucc isVM_tr171 .last dx.old))

theorem isTag0M_iff (x : V) : IsTag0M x ↔ x = tagEq := Iff.rfl

theorem isTag1M_iff {M : V} (hM : IsVModel M) (x : V) : IsTag1M M x ↔ x = tagMem :=
  ⟨fun ⟨_, _, hy, hx⟩ => by rw [hy] at hx; exact hx,
   fun hx => ⟨tagEq, isVModel_omega_mem hM tags_mem_omega.1, rfl, hx⟩⟩

theorem isTag2M_iff {M : V} (hM : IsVModel M) (x : V) : IsTag2M M x ↔ x = tagNeg :=
  ⟨fun ⟨_, _, hy, hx⟩ => by rw [(isTag1M_iff hM _).mp hy] at hx; exact hx,
   fun hx => ⟨tagMem, isVModel_omega_mem hM tags_mem_omega.2.1, (isTag1M_iff hM _).mpr rfl, hx⟩⟩

theorem isTag3M_iff {M : V} (hM : IsVModel M) (x : V) : IsTag3M M x ↔ x = tagAnd :=
  ⟨fun ⟨_, _, hy, hx⟩ => by rw [(isTag2M_iff hM _).mp hy] at hx; exact hx,
   fun hx => ⟨tagNeg, isVModel_omega_mem hM tags_mem_omega.2.2.1, (isTag2M_iff hM _).mpr rfl, hx⟩⟩

theorem isTag4M_iff {M : V} (hM : IsVModel M) (x : V) : IsTag4M M x ↔ x = tagAll :=
  ⟨fun ⟨_, _, hy, hx⟩ => by rw [(isTag3M_iff hM _).mp hy] at hx; exact hx,
   fun hx => ⟨tagAnd, isVModel_omega_mem hM tags_mem_omega.2.2.2.1, (isTag3M_iff hM _).mpr rfl, hx⟩⟩

/-- Internal `FmlClosed` inside `M`. -/
def FmlClosedM (M om Fml : V) : Prop :=
  (∃ t0, t0 ∈ M ∧ IsTag0M t0 ∧
    ∀ i, i ∈ om → ∀ j, j ∈ om →
      ∃ p, p ∈ M ∧ p = op i j ∧ ∃ φ, φ ∈ M ∧ φ = op t0 p ∧ φ ∈ Fml) ∧
  (∃ t1, t1 ∈ M ∧ IsTag1M M t1 ∧
    ∀ i, i ∈ om → ∀ j, j ∈ om →
      ∃ p, p ∈ M ∧ p = op i j ∧ ∃ φ, φ ∈ M ∧ φ = op t1 p ∧ φ ∈ Fml) ∧
  (∃ t2, t2 ∈ M ∧ IsTag2M M t2 ∧
    ∀ φ, φ ∈ Fml → ∃ ψ, ψ ∈ M ∧ ψ = op t2 φ ∧ ψ ∈ Fml) ∧
  (∃ t3, t3 ∈ M ∧ IsTag3M M t3 ∧
    ∀ φ, φ ∈ Fml → ∀ ψ, ψ ∈ Fml →
      ∃ p, p ∈ M ∧ p = op φ ψ ∧ ∃ χ, χ ∈ M ∧ χ = op t3 p ∧ χ ∈ Fml) ∧
  (∃ t4, t4 ∈ M ∧ IsTag4M M t4 ∧
    ∀ i, i ∈ om → ∀ φ, φ ∈ Fml →
      ∃ p, p ∈ M ∧ p = op i φ ∧ ∃ χ, χ ∈ M ∧ χ = op t4 p ∧ χ ∈ Fml)

theorem UP.fmlClosedM {Γ : Ctx V} {om Fml : V → Γ.I → V}
    (dom : UT IsVModel Γ om) (dF : UT IsVModel Γ Fml) :
    UP IsVModel Γ (fun M i => FmlClosedM M (om M i) (Fml M i)) :=
  .and
    (.ex (.and (UP.isTag0M .last)
      (UP.ball isVM_tr171 dom.old
        (UP.ball isVM_tr171 dom.old.old
          (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old UT.last.old .last)
            (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old.old UT.last.old .last)
                       (.mem .last dF.old.old.old.old.old)))))))))
  (.and
    (.ex (.and (UP.isTag1M .last)
      (UP.ball isVM_tr171 dom.old
        (UP.ball isVM_tr171 dom.old.old
          (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old UT.last.old .last)
            (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old.old UT.last.old .last)
                       (.mem .last dF.old.old.old.old.old)))))))))
  (.and
    (.ex (.and (UP.isTag2M .last)
      (UP.ball isVM_tr171 dF.old
        (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old UT.last.old .last)
                   (.mem .last dF.old.old.old))))))
  (.and
    (.ex (.and (UP.isTag3M .last)
      (UP.ball isVM_tr171 dF.old
        (UP.ball isVM_tr171 dF.old.old
          (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old UT.last.old .last)
            (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old.old UT.last.old .last)
                       (.mem .last dF.old.old.old.old.old)))))))))
    (.ex (.and (UP.isTag4M .last)
      (UP.ball isVM_tr171 dom.old
        (UP.ball isVM_tr171 dF.old.old
          (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old UT.last.old .last)
            (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old.old UT.last.old .last)
                       (.mem .last dF.old.old.old.old.old))))))))))))

theorem fmlClosedM_imp_fmlClosed {M om Fml : V} (hM : IsVModel M) :
    FmlClosedM M om Fml → FmlClosed om Fml := by
  rintro ⟨⟨t0, _, h0, hc0⟩, ⟨t1, _, h1, hc1⟩, ⟨t2, _, h2, hc2⟩,
          ⟨t3, _, h3, hc3⟩, ⟨t4, _, h4, hc4⟩⟩
  rw [isTag0M_iff] at h0; rw [isTag1M_iff hM] at h1; rw [isTag2M_iff hM] at h2
  rw [isTag3M_iff hM] at h3; rw [isTag4M_iff hM] at h4
  subst h0; subst h1; subst h2; subst h3; subst h4
  refine ⟨fun i hi j hj => ⟨?_, ?_⟩, fun φ hφ => ?_, fun φ hφ ψ hψ => ?_, fun i hi φ hφ => ?_⟩
  · obtain ⟨_, _, rfl, _, _, rfl, hmem⟩ := hc0 i hi j hj; exact hmem
  · obtain ⟨_, _, rfl, _, _, rfl, hmem⟩ := hc1 i hi j hj; exact hmem
  · obtain ⟨_, _, rfl, hmem⟩ := hc2 φ hφ; exact hmem
  · obtain ⟨_, _, rfl, _, _, rfl, hmem⟩ := hc3 φ hφ ψ hψ; exact hmem
  · obtain ⟨_, _, rfl, _, _, rfl, hmem⟩ := hc4 i hi φ hφ; exact hmem

theorem fmlClosed_imp_fmlClosedM {M om Fml : V} (hM : IsVModel M)
    (hom : om ⊆ vRank (omega V)) (hFsub : Fml ⊆ vRank (omega V))
    (hvO_sub_M : vRank (omega V) ⊆ M) (hcl : FmlClosed om Fml) :
    FmlClosedM M om Fml := by
  have ho : Ord (omega V) := ord_omega
  have hlim : ∀ β, β ∈ omega V → succ β ∈ omega V := fun _ h => succ_mem_omega h
  have h0 := ord_mem_vRank ho tags_mem_omega.1
  have h1 := ord_mem_vRank ho tags_mem_omega.2.1
  have h2 := ord_mem_vRank ho tags_mem_omega.2.2.1
  have h3 := ord_mem_vRank ho tags_mem_omega.2.2.2.1
  have h4 := ord_mem_vRank ho tags_mem_omega.2.2.2.2
  refine ⟨
    ⟨tagEq, isVModel_omega_mem hM tags_mem_omega.1, rfl, fun i hi j hj =>
      ⟨op i j, hvO_sub_M _ (op_mem_vRank_limit171 ho hlim (hom i hi) (hom j hj)), rfl,
       cEq i j, hvO_sub_M _ (op_mem_vRank_limit171 ho hlim h0
         (op_mem_vRank_limit171 ho hlim (hom i hi) (hom j hj))), rfl, (hcl.1 i hi j hj).1⟩⟩,
    ⟨tagMem, isVModel_omega_mem hM tags_mem_omega.2.1, (isTag1M_iff hM _).mpr rfl, fun i hi j hj =>
      ⟨op i j, hvO_sub_M _ (op_mem_vRank_limit171 ho hlim (hom i hi) (hom j hj)), rfl,
       cMem i j, hvO_sub_M _ (op_mem_vRank_limit171 ho hlim h1
         (op_mem_vRank_limit171 ho hlim (hom i hi) (hom j hj))), rfl, (hcl.1 i hi j hj).2⟩⟩,
    ⟨tagNeg, isVModel_omega_mem hM tags_mem_omega.2.2.1, (isTag2M_iff hM _).mpr rfl, fun φ hφ =>
      ⟨cNeg φ, hvO_sub_M _ (op_mem_vRank_limit171 ho hlim h2 (hFsub φ hφ)), rfl, hcl.2.1 φ hφ⟩⟩,
    ⟨tagAnd, isVModel_omega_mem hM tags_mem_omega.2.2.2.1, (isTag3M_iff hM _).mpr rfl, fun φ hφ ψ hψ =>
      ⟨op φ ψ, hvO_sub_M _ (op_mem_vRank_limit171 ho hlim (hFsub φ hφ) (hFsub ψ hψ)), rfl,
       cAnd φ ψ, hvO_sub_M _ (op_mem_vRank_limit171 ho hlim h3
         (op_mem_vRank_limit171 ho hlim (hFsub φ hφ) (hFsub ψ hψ))), rfl, hcl.2.2.1 φ hφ ψ hψ⟩⟩,
    ⟨tagAll, isVModel_omega_mem hM tags_mem_omega.2.2.2.2, (isTag4M_iff hM _).mpr rfl, fun i hi φ hφ =>
      ⟨op i φ, hvO_sub_M _ (op_mem_vRank_limit171 ho hlim (hom i hi) (hFsub φ hφ)), rfl,
       cAll i φ, hvO_sub_M _ (op_mem_vRank_limit171 ho hlim h4
         (op_mem_vRank_limit171 ho hlim (hom i hi) (hFsub φ hφ))), rfl, hcl.2.2.2 i hi φ hφ⟩⟩⟩

/-- Relational `Fml = fmlSet` inside `M`. -/
def IsFmlSetM (M om Fml : V) : Prop :=
  FmlClosedM M om Fml ∧
  ∀ G, G ∈ M → FmlClosedM M om G → ∀ φ, φ ∈ Fml → φ ∈ G

theorem UP.isFmlSetM {Γ : Ctx V} {om Fml : V → Γ.I → V}
    (dom : UT IsVModel Γ om) (dF : UT IsVModel Γ Fml) :
    UP IsVModel Γ (fun M i => IsFmlSetM M (om M i) (Fml M i)) :=
  .and (UP.fmlClosedM dom dF)
    (.all (.imp (UP.fmlClosedM dom.old .last)
      (UP.ball isVM_tr171 dF.old (.mem .last UT.last.old))))

theorem isFmlSetM_iff {M Fml : V} (hM : IsVModel M)
    (hvO_sub_M : vRank (omega V) ⊆ M) (hfml_in_M : fmlSet ∈ M) :
    IsFmlSetM M (omega V) Fml ↔ Fml = fmlSet := by
  have hom_sub : omega V ⊆ vRank (omega V) := fun _ h => ord_mem_vRank ord_omega h
  constructor
  · rintro ⟨hclM, hminM⟩
    have hsub1 : fmlSet ⊆ Fml := fmlSet_min (fmlClosedM_imp_fmlClosed hM hclM)
    have hsub2 : Fml ⊆ fmlSet :=
      hminM fmlSet hfml_in_M
        (fmlClosed_imp_fmlClosedM hM hom_sub fmlSet_sub_vRank_omega hvO_sub_M fmlSet_closed)
    exact ext fun φ => ⟨fun h => hsub2 φ h, fun h => hsub1 φ h⟩
  · rintro rfl
    exact ⟨fmlClosed_imp_fmlClosedM hM hom_sub fmlSet_sub_vRank_omega hvO_sub_M fmlSet_closed,
      fun _ _ hGMcl => fmlSet_min (fmlClosedM_imp_fmlClosed hM hGMcl)⟩

/-! ## Section 2: Internal Tarski Satisfaction `IsSatRel` / `IsSatRelM` & `IsIntElem` / `IsIntElemM` -/

/-- Cartesian product of two sets in pure `ZF`. -/
def setProd (A B : V) : V :=
  un (repl A (fun a => repl B (fun b => op a b)))

theorem mem_setProd {A B z : V} :
    z ∈ setProd A B ↔ ∃ a, a ∈ A ∧ ∃ b, b ∈ B ∧ z = op a b := by
  have dIn : ∀ a : V, T₁ (fun b : V => op a b) := fun a _ _ dx => op_df (.par a) dx
  have dOut : T₁ (fun a : V => repl B (fun b => op a b)) := by intro Γ x dx; definable
  unfold setProd; rw [mem_un]
  constructor
  · rintro ⟨C, hC, hzC⟩
    obtain ⟨a, ha, rfl⟩ := (mem_repl dOut).mp hC
    obtain ⟨b, hb, rfl⟩ := (mem_repl (dIn a)).mp hzC
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, (mem_repl dOut).mpr ⟨a, ha, rfl⟩, (mem_repl (dIn a)).mpr ⟨b, hb, rfl⟩⟩

/-- Exact Tarski satisfaction predicate on `X` over `fmlSet` and `funcs (omega V) X`. -/
def IsSatRel (X S : V) : Prop :=
  (∀ z, z ∈ S → ∃ φ, φ ∈ (fmlSet : V) ∧ ∃ s, s ∈ funcs (omega V) X ∧ z = op φ s) ∧
  (∀ i, i ∈ omega V → ∀ j, j ∈ omega V → ∀ s, s ∈ funcs (omega V) X →
    (op (cEq i j) s ∈ S ↔ app s i = app s j) ∧
    (op (cMem i j) s ∈ S ↔ app s i ∈ app s j)) ∧
  (∀ φ, φ ∈ (fmlSet : V) → ∀ s, s ∈ funcs (omega V) X →
    (op (cNeg φ) s ∈ S ↔ op φ s ∉ S)) ∧
  (∀ φ, φ ∈ (fmlSet : V) → ∀ ψ, ψ ∈ (fmlSet : V) → ∀ s, s ∈ funcs (omega V) X →
    (op (cAnd φ ψ) s ∈ S ↔ op φ s ∈ S ∧ op ψ s ∈ S)) ∧
  (∀ i, i ∈ omega V → ∀ φ, φ ∈ (fmlSet : V) → ∀ s, s ∈ funcs (omega V) X →
    (op (cAll i φ) s ∈ S ↔ ∀ x, x ∈ X → op φ (envUpd s i x) ∈ S))

/-- Uniqueness of Tarski satisfaction relation `S` on `X` (pure `ZF` `omega_induction`). -/
theorem isSatRel_unique {X S₁ S₂ : V} (h1 : IsSatRel X S₁) (h2 : IsSatRel X S₂) : S₁ = S₂ := by
  let G := sep fmlSet (fun φ => ∀ s, s ∈ funcs (omega V) X → (op φ s ∈ S₁ ↔ op φ s ∈ S₂))
  have dG : D₁ (fun φ : V => ∀ s, s ∈ funcs (omega V) X → (op φ s ∈ S₁ ↔ op φ s ∈ S₂)) := by
    intro Γ x dx; definable
  have hGcl : FmlClosed (omega V) G := by
    refine ⟨fun i hi j hj => ⟨?_, ?_⟩, fun φ hφ => ?_, fun φ hφ ψ hψ => ?_, fun i hi φ hφ => ?_⟩
    · refine (mem_sep dG).mpr ⟨(fmlSet_closed.1 i hi j hj).1, fun s hs => ?_⟩
      exact ((h1.2.1 i hi j hj s hs).1).trans ((h2.2.1 i hi j hj s hs).1).symm
    · refine (mem_sep dG).mpr ⟨(fmlSet_closed.1 i hi j hj).2, fun s hs => ?_⟩
      exact ((h1.2.1 i hi j hj s hs).2).trans ((h2.2.1 i hi j hj s hs).2).symm
    · obtain ⟨hφF, hφeq⟩ := (mem_sep dG).mp hφ
      refine (mem_sep dG).mpr ⟨fmlSet_closed.2.1 φ hφF, fun s hs => ?_⟩
      rw [h1.2.2.1 φ hφF s hs, h2.2.2.1 φ hφF s hs]
      exact not_congr (hφeq s hs)
    · obtain ⟨hφF, hφeq⟩ := (mem_sep dG).mp hφ
      obtain ⟨hψF, hψeq⟩ := (mem_sep dG).mp hψ
      refine (mem_sep dG).mpr ⟨fmlSet_closed.2.2.1 φ hφF ψ hψF, fun s hs => ?_⟩
      rw [h1.2.2.2.1 φ hφF ψ hψF s hs, h2.2.2.2.1 φ hφF ψ hψF s hs]
      exact and_congr (hφeq s hs) (hψeq s hs)
    · obtain ⟨hφF, hφeq⟩ := (mem_sep dG).mp hφ
      refine (mem_sep dG).mpr ⟨fmlSet_closed.2.2.2 i hi φ hφF, fun s hs => ?_⟩
      rw [h1.2.2.2.2 i hi φ hφF s hs, h2.2.2.2.2 i hi φ hφF s hs]
      exact forall_congr' fun x => imp_congr_right fun hx =>
        hφeq _ (mem_funcs.mpr (envUpd_isFun (mem_funcs.mp hs) hi hx).1)
  have hall : fmlSet ⊆ G := fmlSet_min hGcl
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨φ, hφ, s, hs, rfl⟩ := h1.1 z hz
    exact (((mem_sep dG).mp (hall φ hφ)).2 s hs).mp hz
  · intro hz
    obtain ⟨φ, hφ, s, hs, rfl⟩ := h2.1 z hz
    exact (((mem_sep dG).mp (hall φ hφ)).2 s hs).mpr hz

/-- Base satisfaction relation for atomic formulas. -/
def satBase (X : V) : V :=
  sep (setProd fmlBase (funcs (omega V) X)) (fun z =>
    ∃ i, i ∈ omega V ∧ ∃ j, j ∈ omega V ∧ ∃ s, s ∈ funcs (omega V) X ∧
      ((z = op (cEq i j) s ∧ app s i = app s j) ∨
       (z = op (cMem i j) s ∧ app s i ∈ app s j)))

private theorem mem_satBase {X z : V} :
    z ∈ satBase X ↔
      ∃ i, i ∈ omega V ∧ ∃ j, j ∈ omega V ∧ ∃ s, s ∈ funcs (omega V) X ∧
        ((z = op (cEq i j) s ∧ app s i = app s j) ∨
         (z = op (cMem i j) s ∧ app s i ∈ app s j)) := by
  have dP : D₁ (fun z : V =>
      ∃ i, i ∈ omega V ∧ ∃ j, j ∈ omega V ∧ ∃ s, s ∈ funcs (omega V) X ∧
        ((z = op (cEq i j) s ∧ app s i = app s j) ∨
         (z = op (cMem i j) s ∧ app s i ∈ app s j))) := by
    intro Γ x dx; unfold cEq cMem tagEq tagMem; definable
  unfold satBase
  rw [mem_sep dP]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨i, hi, j, hj, s, hs, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := h
    · exact mem_setProd.mpr ⟨_, mem_fmlBase.mpr ⟨i, hi, j, hj, Or.inl rfl⟩, s, hs, rfl⟩
    · exact mem_setProd.mpr ⟨_, mem_fmlBase.mpr ⟨i, hi, j, hj, Or.inr rfl⟩, s, hs, rfl⟩

/-- `cEq, cMem, cNeg, cAnd, cAll` are pairwise disjoint and injective. -/
theorem fml_ctor_disjoint :
    (∀ i₁ j₁ i₂ j₂ : V, cEq i₁ j₁ = cEq i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) ∧
    (∀ i₁ j₁ i₂ j₂ : V, cMem i₁ j₁ = cMem i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) ∧
    (∀ φ₁ φ₂ : V, cNeg φ₁ = cNeg φ₂ → φ₁ = φ₂) ∧
    (∀ φ₁ ψ₁ φ₂ ψ₂ : V, cAnd φ₁ ψ₁ = cAnd φ₂ ψ₂ → φ₁ = φ₂ ∧ ψ₁ = ψ₂) ∧
    (∀ i₁ φ₁ i₂ φ₂ : V, cAll i₁ φ₁ = cAll i₂ φ₂ → i₁ = i₂ ∧ φ₁ = φ₂) ∧
    (∀ i j i' j' : V, cEq i j ≠ cMem i' j') ∧
    (∀ i j φ : V, cEq i j ≠ cNeg φ) ∧
    (∀ i j φ ψ : V, cEq i j ≠ cAnd φ ψ) ∧
    (∀ i j k φ : V, cEq i j ≠ cAll k φ) ∧
    (∀ i j φ : V, cMem i j ≠ cNeg φ) ∧
    (∀ i j φ ψ : V, cMem i j ≠ cAnd φ ψ) ∧
    (∀ i j k φ : V, cMem i j ≠ cAll k φ) ∧
    (∀ φ ψ χ : V, cNeg φ ≠ cAnd ψ χ) ∧
    (∀ φ i ψ : V, cNeg φ ≠ cAll i ψ) ∧
    (∀ φ ψ i χ : V, cAnd φ ψ ≠ cAll i χ) := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := tags_distinct (V := V)
  refine ⟨fun _ _ _ _ h => op_inj (op_inj h).2,
          fun _ _ _ _ h => op_inj (op_inj h).2,
          fun _ _ h => (op_inj h).2,
          fun _ _ _ _ h => op_inj (op_inj h).2,
          fun _ _ _ _ h => op_inj (op_inj h).2,
          fun _ _ _ _ h => h01 (op_inj h).1,
          fun _ _ _ h => h02 (op_inj h).1,
          fun _ _ _ _ h => h03 (op_inj h).1,
          fun _ _ _ _ h => h04 (op_inj h).1,
          fun _ _ _ h => h12 (op_inj h).1,
          fun _ _ _ _ h => h13 (op_inj h).1,
          fun _ _ _ _ h => h14 (op_inj h).1,
          fun _ _ _ h => h23 (op_inj h).1,
          fun _ _ _ h => h24 (op_inj h).1,
          fun _ _ _ _ h => h34 (op_inj h).1⟩

/-- Every set model `X` admits a (unique) Tarski satisfaction relation `S` on `fmlSet × funcs (omega V) X`. -/
theorem isSatRel_exists (X : V) : ∃ S, IsSatRel X S := by
  let Env := funcs (omega V) X
  let step : V → V := fun P =>
    let S0 := satBase X
    let S1 := sep (setProd fmlSet Env) (fun z =>
      ∃ φ, φ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧ z = op (cNeg φ) s ∧ op φ s ∉ P)
    let S2 := sep (setProd fmlSet Env) (fun z =>
      ∃ φ, φ ∈ (fmlSet : V) ∧ ∃ ψ, ψ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧
        z = op (cAnd φ ψ) s ∧ op φ s ∈ P ∧ op ψ s ∈ P)
    let S3 := sep (setProd fmlSet Env) (fun z =>
      ∃ i, i ∈ omega V ∧ ∃ φ, φ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧
        z = op (cAll i φ) s ∧ ∀ x, x ∈ X → op φ (envUpd s i x) ∈ P)
    bin S0 (bin S1 (bin S2 S3))
  have dS1 : ∀ P : V, D₁ (fun z : V =>
      ∃ φ, φ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧ z = op (cNeg φ) s ∧ op φ s ∉ P) := by
    intro P Γ x dx; unfold cNeg tagNeg tagMem tagEq; definable
  have dS2 : ∀ P : V, D₁ (fun z : V =>
      ∃ φ, φ ∈ (fmlSet : V) ∧ ∃ ψ, ψ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧
        z = op (cAnd φ ψ) s ∧ op φ s ∈ P ∧ op ψ s ∈ P) := by
    intro P Γ x dx; unfold cAnd tagAnd tagNeg tagMem tagEq; definable
  have dS3 : ∀ P : V, D₁ (fun z : V =>
      ∃ i, i ∈ omega V ∧ ∃ φ, φ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧
        z = op (cAll i φ) s ∧ ∀ x, x ∈ X → op φ (envUpd s i x) ∈ P) := by
    intro P Γ x dx; unfold cAll tagAll tagAnd tagNeg tagMem tagEq envUpd; definable
  have dS0 : D₁ (fun z : V =>
      ∃ i, i ∈ omega V ∧ ∃ j, j ∈ omega V ∧ ∃ s, s ∈ Env ∧
        ((z = op (cEq i j) s ∧ app s i = app s j) ∨
         (z = op (cMem i j) s ∧ app s i ∈ app s j))) := by
    intro Γ x dx; unfold cEq cMem tagEq tagMem; definable
  have dStep : T₁ step := by
    intro Γ x dx
    change DT Γ (fun i =>
      bin (satBase X)
        (bin (sep (setProd fmlSet Env) (fun z => ∃ φ, φ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧ z = op (cNeg φ) s ∧ op φ s ∉ x i))
          (bin (sep (setProd fmlSet Env) (fun z => ∃ φ, φ ∈ (fmlSet : V) ∧ ∃ ψ, ψ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧ z = op (cAnd φ ψ) s ∧ op φ s ∈ x i ∧ op ψ s ∈ x i))
            (sep (setProd fmlSet Env) (fun z => ∃ j, j ∈ omega V ∧ ∃ φ, φ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧ z = op (cAll j φ) s ∧ ∀ y, y ∈ X → op φ (envUpd s j y) ∈ x i)))))
    refine bin_df (.par _) (bin_df ?_ (bin_df ?_ ?_))
    · refine sep_df (.par _) ?_; unfold cNeg tagNeg tagMem tagEq; definable
    · refine sep_df (.par _) ?_; unfold cAnd tagAnd tagNeg tagMem tagEq; definable
    · refine sep_df (.par _) ?_
      have dUpd : ∀ (Γ' : Ctx V) (s j y : Γ'.I → V),
          DT Γ' s → DT Γ' j → DT Γ' y → DT Γ' (fun i => envUpd (s i) (j i) (y i)) := by
        intro Γ' s j y ds dj dy
        unfold envUpd
        refine graph_df (.par _) ?_
        definable
      unfold cAll tagAll tagAnd tagNeg tagMem tagEq
      refine .ex (.and (.mem .last (.par _)) (.ex (.and (.mem .last (.par _))
        (.ex (.and (.mem .last (.par _)) (.and ?_ (.all (.imp (.mem .last (.par _)) ?_))))))))
      · definable
      · exact .mem (op_df DT.last.old.old (dUpd _ _ _ _ DT.last.old DT.last.old.old.old .last)) dx.old.old.old.old.old
  have homega_cases : ∀ m, m ∈ omega V → m = ∅ ∨ ∃ m', m' ∈ omega V ∧ m = succ m' :=
    omega_induction (fun m => m = ∅ ∨ ∃ m', m' ∈ omega V ∧ m = succ m') (by intro Γ x dx; definable)
      (Or.inl rfl) (fun m hm _ => Or.inr ⟨m, hm, rfl⟩)
  let seq := omegaRec (satBase X) step
  let S := un (repl (omega V) (app seq))
  have hmem_step : ∀ {P z : V}, z ∈ step P ↔
      z ∈ satBase X ∨
      (∃ φ, φ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧ z = op (cNeg φ) s ∧ op φ s ∉ P) ∨
      (∃ φ, φ ∈ (fmlSet : V) ∧ ∃ ψ, ψ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧
        z = op (cAnd φ ψ) s ∧ op φ s ∈ P ∧ op ψ s ∈ P) ∨
      (∃ i, i ∈ omega V ∧ ∃ φ, φ ∈ (fmlSet : V) ∧ ∃ s, s ∈ Env ∧
        z = op (cAll i φ) s ∧ ∀ x, x ∈ X → op φ (envUpd s i x) ∈ P) := by
    intro P z; unfold step
    rw [mem_bin, mem_bin, mem_bin, mem_sep (dS1 P), mem_sep (dS2 P), mem_sep (dS3 P)]
    refine or_congr_right (or_congr ?_ (or_congr ?_ ?_))
    · exact ⟨fun h => h.2, fun ⟨φ, hφ, s, hs, hz, hn⟩ =>
        ⟨mem_setProd.mpr ⟨cNeg φ, fmlSet_closed.2.1 φ hφ, s, hs, hz⟩, φ, hφ, s, hs, hz, hn⟩⟩
    · exact ⟨fun h => h.2, fun ⟨φ, hφ, ψ, hψ, s, hs, hz, h1, h2⟩ =>
        ⟨mem_setProd.mpr ⟨cAnd φ ψ, fmlSet_closed.2.2.1 φ hφ ψ hψ, s, hs, hz⟩, φ, hφ, ψ, hψ, s, hs, hz, h1, h2⟩⟩
    · exact ⟨fun h => h.2, fun ⟨i, hi, φ, hφ, s, hs, hz, hall⟩ =>
        ⟨mem_setProd.mpr ⟨cAll i φ, fmlSet_closed.2.2.2 i hi φ hφ, s, hs, hz⟩, i, hi, φ, hφ, s, hs, hz, hall⟩⟩
  have hdisj := fml_ctor_disjoint (V := V)
  have hcoh : ∀ n, n ∈ omega V →
      ∀ φ, φ ∈ app fmlLevel n → ∀ m, m ∈ omega V → n ⊆ m →
        ∀ s, s ∈ Env → (op φ s ∈ app seq n ↔ op φ s ∈ app seq m) := by
    -- Prove by induction on `m` (for fixed `n`), wait: even simpler, prove `satAt n` agreement for all `n, m`
    -- by induction on `k := bin n m` on `app fmlLevel k`!
    have dAgree : D₁ (fun k : V =>
        ∀ φ, φ ∈ app fmlLevel k → ∀ n, n ∈ omega V → k ⊆ n →
          ∀ s, s ∈ Env → (op φ s ∈ app seq k ↔ op φ s ∈ app seq n)) := by
      intro Γ x dx; unfold fmlLevel seq; definable
    have hall : ∀ k, k ∈ omega V →
        ∀ φ, φ ∈ app fmlLevel k → ∀ n, n ∈ omega V → k ⊆ n →
          ∀ s, s ∈ Env → (op φ s ∈ app seq k ↔ op φ s ∈ app seq n) := by
      refine omega_induction _ dAgree ?_ ?_
      · intro φ hφ n hn _ s hs
        unfold fmlLevel at hφ; rw [omegaRec_zero fmlStep_df] at hφ
        obtain ⟨i, hi, j, hj, rfl | rfl⟩ := mem_fmlBase.mp hφ
        · have h0 : op (cEq i j) s ∈ app seq ∅ ↔ app s i = app s j := by
            unfold seq; rw [omegaRec_zero dStep, mem_satBase]
            constructor
            · rintro ⟨i', _, j', _, s', _, ⟨heq, hsij⟩ | ⟨heq, _⟩⟩
              · obtain ⟨hf, rfl⟩ := op_inj heq
                obtain ⟨rfl, rfl⟩ := hdisj.1 _ _ _ _ hf
                exact hsij
              · exact (hdisj.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1).elim
            · intro hsij; exact ⟨i, hi, j, hj, s, hs, Or.inl ⟨rfl, hsij⟩⟩
          have hnm : ∀ m, m ∈ omega V → (op (cEq i j) s ∈ app seq m ↔ app s i = app s j) := by
            intro m hm
            rcases homega_cases m hm with rfl | ⟨m', hm', rfl⟩
            · exact h0
            · unfold seq; rw [omegaRec_succ dStep hm', hmem_step]
              constructor
              · rintro (hb | ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩)
                · rw [mem_satBase] at hb
                  obtain ⟨i', _, j', _, s', _, ⟨heq, hsij⟩ | ⟨heq, _⟩⟩ := hb
                  · obtain ⟨hf, rfl⟩ := op_inj heq
                    obtain ⟨rfl, rfl⟩ := hdisj.1 _ _ _ _ hf; exact hsij
                  · exact (hdisj.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1).elim
                · exact (hdisj.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1).elim
                · exact (hdisj.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1).elim
                · exact (hdisj.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1).elim
              · intro hsij; exact Or.inl (mem_satBase.mpr ⟨i, hi, j, hj, s, hs, Or.inl ⟨rfl, hsij⟩⟩)
          exact h0.trans (hnm n hn).symm
        · have h0 : op (cMem i j) s ∈ app seq ∅ ↔ app s i ∈ app s j := by
            unfold seq; rw [omegaRec_zero dStep, mem_satBase]
            constructor
            · rintro ⟨i', _, j', _, s', _, ⟨heq, _⟩ | ⟨heq, hsij⟩⟩
              · exact (hdisj.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
              · obtain ⟨hf, rfl⟩ := op_inj heq
                obtain ⟨rfl, rfl⟩ := hdisj.2.1 _ _ _ _ hf
                exact hsij
            · intro hsij; exact ⟨i, hi, j, hj, s, hs, Or.inr ⟨rfl, hsij⟩⟩
          have hnm : ∀ m, m ∈ omega V → (op (cMem i j) s ∈ app seq m ↔ app s i ∈ app s j) := by
            intro m hm
            rcases homega_cases m hm with rfl | ⟨m', hm', rfl⟩
            · exact h0
            · unfold seq; rw [omegaRec_succ dStep hm', hmem_step]
              constructor
              · rintro (hb | ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩)
                · rw [mem_satBase] at hb
                  obtain ⟨i', _, j', _, s', _, ⟨heq, _⟩ | ⟨heq, hsij⟩⟩ := hb
                  · exact (hdisj.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
                  · obtain ⟨hf, rfl⟩ := op_inj heq
                    obtain ⟨rfl, rfl⟩ := hdisj.2.1 _ _ _ _ hf; exact hsij
                · exact (hdisj.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1).elim
                · exact (hdisj.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1).elim
                · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1).elim
              · intro hsij; exact Or.inl (mem_satBase.mpr ⟨i, hi, j, hj, s, hs, Or.inr ⟨rfl, hsij⟩⟩)
          exact h0.trans (hnm n hn).symm
      · intro k hk ih φ hφ n hn hskn s hs
        have hn_ne : n ≠ ∅ := by
          intro h0; subst h0; exact not_mem_empty k (hskn k (self_mem_succ k))
        obtain ⟨n', hn', rfl⟩ := (homega_cases n hn).resolve_left hn_ne
        have hkn' : k ⊆ n' := by
          rcases mem_succ.mp (hskn k (self_mem_succ k)) with hk_lt | rfl
          · exact fun z hz => (ord_omega.mem hn').trans k hk_lt z hz
          · exact fun _ h => h
        unfold fmlLevel at hφ; rw [omegaRec_succ fmlStep_df hk] at hφ
        have hsk_step : ∀ {ψ : V}, op ψ s ∈ app seq (succ k) ↔ op ψ s ∈ step (app seq k) := by
          intro ψ; unfold seq; rw [omegaRec_succ dStep hk]
        have hsn_step : ∀ {ψ : V}, op ψ s ∈ app seq (succ n') ↔ op ψ s ∈ step (app seq n') := by
          intro ψ; unfold seq; rw [omegaRec_succ dStep hn']
        rcases mem_fmlStep.mp hφ with hbase | ⟨ψ, hψ, rfl⟩ | ⟨ψ₁, h1, ψ₂, h2, rfl⟩ | ⟨i, hi, ψ, hψ, rfl⟩
        · have h1 := ih φ hbase (succ k) (succ_mem_omega hk) (fun z hz => mem_succ.mpr (.inl hz)) s hs
          have h2 := ih φ hbase (succ n') (succ_mem_omega hn')
            (fun z hz => mem_succ.mpr (.inl (hkn' z hz))) s hs
          exact h1.symm.trans h2
        · have hL : op (cNeg ψ) s ∈ app seq (succ k) ↔ op ψ s ∉ app seq k := by
            rw [hsk_step, hmem_step]
            constructor
            · rintro (hb | ⟨ψ', _, s', _, heq, hnot⟩ | ⟨_, _, _, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩)
              · rw [mem_satBase] at hb
                obtain ⟨_, _, _, _, _, _, ⟨heq, _⟩ | ⟨heq, _⟩⟩ := hb
                · exact (hdisj.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
                · exact (hdisj.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
              · obtain ⟨hf, rfl⟩ := op_inj heq; rw [← hdisj.2.2.1 _ _ hf] at hnot; exact hnot
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1).elim
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1).elim
            · intro hnot; exact Or.inr (Or.inl ⟨ψ, fmlSet_min fmlSet_closed ψ (mem_fmlSet_iff.mpr ⟨k, hk, hψ⟩), s, hs, rfl, hnot⟩)
          have hR : op (cNeg ψ) s ∈ app seq (succ n') ↔ op ψ s ∉ app seq n' := by
            rw [hsn_step, hmem_step]
            constructor
            · rintro (hb | ⟨ψ', _, s', _, heq, hnot⟩ | ⟨_, _, _, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩)
              · rw [mem_satBase] at hb
                obtain ⟨_, _, _, _, _, _, ⟨heq, _⟩ | ⟨heq, _⟩⟩ := hb
                · exact (hdisj.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
                · exact (hdisj.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
              · obtain ⟨hf, rfl⟩ := op_inj heq; rw [← hdisj.2.2.1 _ _ hf] at hnot; exact hnot
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1).elim
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1).elim
            · intro hnot; exact Or.inr (Or.inl ⟨ψ, mem_fmlSet_iff.mpr ⟨k, hk, hψ⟩, s, hs, rfl, hnot⟩)
          exact hL.trans ((not_congr (ih ψ hψ n' hn' hkn' s hs)).trans hR.symm)
        · have hL : op (cAnd ψ₁ ψ₂) s ∈ app seq (succ k) ↔ op ψ₁ s ∈ app seq k ∧ op ψ₂ s ∈ app seq k := by
            rw [hsk_step, hmem_step]
            constructor
            · rintro (hb | ⟨_, _, _, _, heq, _⟩ | ⟨a, _, b, _, s', _, heq, ha, hb⟩ | ⟨_, _, _, _, _, _, heq, _⟩)
              · rw [mem_satBase] at hb
                obtain ⟨_, _, _, _, _, _, ⟨heq, _⟩ | ⟨heq, _⟩⟩ := hb
                · exact (hdisj.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
                · exact (hdisj.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
              · obtain ⟨hf, rfl⟩ := op_inj heq
                obtain ⟨rfl, rfl⟩ := hdisj.2.2.2.1 _ _ _ _ hf
                exact ⟨ha, hb⟩
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ (op_inj heq).1).elim
            · intro ⟨ha, hb⟩
              exact Or.inr (Or.inr (Or.inl ⟨ψ₁, mem_fmlSet_iff.mpr ⟨k, hk, h1⟩, ψ₂, mem_fmlSet_iff.mpr ⟨k, hk, h2⟩, s, hs, rfl, ha, hb⟩))
          have hR : op (cAnd ψ₁ ψ₂) s ∈ app seq (succ n') ↔ op ψ₁ s ∈ app seq n' ∧ op ψ₂ s ∈ app seq n' := by
            rw [hsn_step, hmem_step]
            constructor
            · rintro (hb | ⟨_, _, _, _, heq, _⟩ | ⟨a, _, b, _, s', _, heq, ha, hb⟩ | ⟨_, _, _, _, _, _, heq, _⟩)
              · rw [mem_satBase] at hb
                obtain ⟨_, _, _, _, _, _, ⟨heq, _⟩ | ⟨heq, _⟩⟩ := hb
                · exact (hdisj.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
                · exact (hdisj.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
              · obtain ⟨hf, rfl⟩ := op_inj heq
                obtain ⟨rfl, rfl⟩ := hdisj.2.2.2.1 _ _ _ _ hf
                exact ⟨ha, hb⟩
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ (op_inj heq).1).elim
            · intro ⟨ha, hb⟩
              exact Or.inr (Or.inr (Or.inl ⟨ψ₁, mem_fmlSet_iff.mpr ⟨k, hk, h1⟩, ψ₂, mem_fmlSet_iff.mpr ⟨k, hk, h2⟩, s, hs, rfl, ha, hb⟩))
          exact hL.trans ((and_congr (ih ψ₁ h1 n' hn' hkn' s hs) (ih ψ₂ h2 n' hn' hkn' s hs)).trans hR.symm)
        · have hL : op (cAll i ψ) s ∈ app seq (succ k) ↔ ∀ x, x ∈ X → op ψ (envUpd s i x) ∈ app seq k := by
            rw [hsk_step, hmem_step]
            constructor
            · rintro (hb | ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩ | ⟨i', _, ψ', _, s', _, heq, hall'⟩)
              · rw [mem_satBase] at hb
                obtain ⟨_, _, _, _, _, _, ⟨heq, _⟩ | ⟨heq, _⟩⟩ := hb
                · exact (hdisj.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
                · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ (op_inj heq).1.symm).elim
              · obtain ⟨hf, rfl⟩ := op_inj heq
                obtain ⟨rfl, rfl⟩ := hdisj.2.2.2.2.1 _ _ _ _ hf
                exact hall'
            · intro hall'
              exact Or.inr (Or.inr (Or.inr ⟨i, hi, ψ, mem_fmlSet_iff.mpr ⟨k, hk, hψ⟩, s, hs, rfl, hall'⟩))
          have hR : op (cAll i ψ) s ∈ app seq (succ n') ↔ ∀ x, x ∈ X → op ψ (envUpd s i x) ∈ app seq n' := by
            rw [hsn_step, hmem_step]
            constructor
            · rintro (hb | ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩ | ⟨i', _, ψ', _, s', _, heq, hall'⟩)
              · rw [mem_satBase] at hb
                obtain ⟨_, _, _, _, _, _, ⟨heq, _⟩ | ⟨heq, _⟩⟩ := hb
                · exact (hdisj.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
                · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
              · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ (op_inj heq).1.symm).elim
              · obtain ⟨hf, rfl⟩ := op_inj heq
                obtain ⟨rfl, rfl⟩ := hdisj.2.2.2.2.1 _ _ _ _ hf
                exact hall'
            · intro hall'
              exact Or.inr (Or.inr (Or.inr ⟨i, hi, ψ, mem_fmlSet_iff.mpr ⟨k, hk, hψ⟩, s, hs, rfl, hall'⟩))
          exact hL.trans ((forall_congr' fun x => imp_congr_right fun hx =>
            ih ψ hψ n' hn' hkn' _ (mem_funcs.mpr (envUpd_isFun (mem_funcs.mp hs) hi hx).1)).trans hR.symm)
    exact hall
  -- Now restrict `S` to `fmlSet × Env`:
  let S' := sep (setProd fmlSet Env) (fun z =>
    ∃ n, n ∈ omega V ∧ ∃ φ, φ ∈ app fmlLevel n ∧ ∃ s, s ∈ Env ∧ z = op φ s ∧ z ∈ app seq n)
  have dS' : D₁ (fun z : V =>
      ∃ n, n ∈ omega V ∧ ∃ φ, φ ∈ app fmlLevel n ∧ ∃ s, s ∈ Env ∧ z = op φ s ∧ z ∈ app seq n) := by
    intro Γ x dx; unfold fmlLevel seq; definable
  have hS'_iff : ∀ {n φ s : V}, n ∈ omega V → φ ∈ app fmlLevel n → s ∈ Env →
      (op φ s ∈ S' ↔ op φ s ∈ app seq n) := by
    intro n φ s hn hφ hs
    rw [mem_sep dS']
    constructor
    · rintro ⟨_, m, hm, φ', hφ', s', _, heq, hmem⟩
      obtain ⟨rfl, rfl⟩ := op_inj heq
      rcases (ord_omega.mem hn).trichotomy (ord_omega.mem hm) with hlt | rfl | hgt
      · exact (hcoh n hn φ hφ m hm (fun z hz => (ord_omega.mem hm).mem_trans hlt hz) s hs).mpr hmem
      · exact hmem
      · exact (hcoh m hm φ hφ' n hn (fun z hz => (ord_omega.mem hn).mem_trans hgt hz) s hs).mp hmem
    · intro hmem
      exact ⟨mem_setProd.mpr ⟨φ, mem_fmlSet_iff.mpr ⟨n, hn, hφ⟩, s, hs, rfl⟩,
             n, hn, φ, hφ, s, hs, rfl, hmem⟩
  refine ⟨S', ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨φ, hφ, s, hs, rfl⟩ := mem_setProd.mp ((mem_sep dS').mp hz).1
    exact ⟨φ, hφ, s, hs, rfl⟩
  · intro i hi j hj s hs
    have h0Eq : cEq i j ∈ app fmlLevel (∅ : V) := by
      unfold fmlLevel; rw [omegaRec_zero fmlStep_df]; exact mem_fmlBase.mpr ⟨i, hi, j, hj, Or.inl rfl⟩
    have h0Mem : cMem i j ∈ app fmlLevel (∅ : V) := by
      unfold fmlLevel; rw [omegaRec_zero fmlStep_df]; exact mem_fmlBase.mpr ⟨i, hi, j, hj, Or.inr rfl⟩
    rw [hS'_iff empty_mem_omega h0Eq hs, hS'_iff empty_mem_omega h0Mem hs]
    unfold seq; rw [omegaRec_zero dStep, mem_satBase, mem_satBase]
    constructor
    · constructor
      · rintro ⟨i', _, j', _, s', _, ⟨heq, hsij⟩ | ⟨heq, _⟩⟩
        · obtain ⟨hf, rfl⟩ := op_inj heq; obtain ⟨rfl, rfl⟩ := hdisj.1 _ _ _ _ hf; exact hsij
        · exact (hdisj.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1).elim
      · intro hsij; exact ⟨i, hi, j, hj, s, hs, Or.inl ⟨rfl, hsij⟩⟩
    · constructor
      · rintro ⟨i', _, j', _, s', _, ⟨heq, _⟩ | ⟨heq, hsij⟩⟩
        · exact (hdisj.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
        · obtain ⟨hf, rfl⟩ := op_inj heq; obtain ⟨rfl, rfl⟩ := hdisj.2.1 _ _ _ _ hf; exact hsij
      · intro hsij; exact ⟨i, hi, j, hj, s, hs, Or.inr ⟨rfl, hsij⟩⟩
  · intro φ hφ s hs
    obtain ⟨n, hn, hφn⟩ := mem_fmlSet_iff.mp hφ
    have hneg : cNeg φ ∈ app fmlLevel (succ n) := by
      unfold fmlLevel; rw [omegaRec_succ fmlStep_df hn]
      exact mem_fmlStep.mpr (Or.inr (Or.inl ⟨φ, hφn, rfl⟩))
    rw [hS'_iff (succ_mem_omega hn) hneg hs, hS'_iff hn hφn hs]
    unfold seq; rw [omegaRec_succ dStep hn, hmem_step]
    constructor
    · rintro (hb | ⟨ψ', _, s', _, heq, hnot⟩ | ⟨_, _, _, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩)
      · rw [mem_satBase] at hb
        obtain ⟨_, _, _, _, _, _, ⟨heq, _⟩ | ⟨heq, _⟩⟩ := hb
        · exact (hdisj.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
        · exact (hdisj.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
      · obtain ⟨hf, rfl⟩ := op_inj heq; rw [← hdisj.2.2.1 _ _ hf] at hnot; exact hnot
      · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1).elim
      · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1).elim
    · intro hnot; exact Or.inr (Or.inl ⟨φ, hφ, s, hs, rfl, hnot⟩)
  · intro φ hφ ψ hψ s hs
    obtain ⟨n₁, hn₁, h1⟩ := mem_fmlSet_iff.mp hφ
    obtain ⟨n₂, hn₂, h2⟩ := mem_fmlSet_iff.mp hψ
    obtain ⟨hn, hs1, hs2⟩ := ord_bin_mem171 ord_omega hn₁ hn₂
    let n := bin n₁ n₂
    have h1' : φ ∈ app fmlLevel n := fmlLevel_mono hn₁ hn hs1 φ h1
    have h2' : ψ ∈ app fmlLevel n := fmlLevel_mono hn₂ hn hs2 ψ h2
    have hand : cAnd φ ψ ∈ app fmlLevel (succ n) := by
      unfold fmlLevel; rw [omegaRec_succ fmlStep_df hn]
      exact mem_fmlStep.mpr (Or.inr (Or.inr (Or.inl ⟨φ, h1', ψ, h2', rfl⟩)))
    rw [hS'_iff (succ_mem_omega hn) hand hs, hS'_iff hn h1' hs, hS'_iff hn h2' hs]
    unfold seq; rw [omegaRec_succ dStep hn, hmem_step]
    constructor
    · rintro (hb | ⟨_, _, _, _, heq, _⟩ | ⟨a, _, b, _, s', _, heq, ha, hb⟩ | ⟨_, _, _, _, _, _, heq, _⟩)
      · rw [mem_satBase] at hb
        obtain ⟨_, _, _, _, _, _, ⟨heq, _⟩ | ⟨heq, _⟩⟩ := hb
        · exact (hdisj.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
        · exact (hdisj.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
      · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
      · obtain ⟨hf, rfl⟩ := op_inj heq
        obtain ⟨rfl, rfl⟩ := hdisj.2.2.2.1 _ _ _ _ hf
        exact ⟨ha, hb⟩
      · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ (op_inj heq).1).elim
    · intro ⟨ha, hb⟩; exact Or.inr (Or.inr (Or.inl ⟨φ, hφ, ψ, hψ, s, hs, rfl, ha, hb⟩))
  · intro i hi φ hφ s hs
    obtain ⟨n, hn, hφn⟩ := mem_fmlSet_iff.mp hφ
    have hallF : cAll i φ ∈ app fmlLevel (succ n) := by
      unfold fmlLevel; rw [omegaRec_succ fmlStep_df hn]
      exact mem_fmlStep.mpr (Or.inr (Or.inr (Or.inr ⟨i, hi, φ, hφn, rfl⟩)))
    rw [hS'_iff (succ_mem_omega hn) hallF hs]
    unfold seq; rw [omegaRec_succ dStep hn, hmem_step]
    constructor
    · rintro (hb | ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩ | ⟨i', _, ψ', _, s', _, heq, hall'⟩) x hx
      · rw [mem_satBase] at hb
        obtain ⟨_, _, _, _, _, _, ⟨heq, _⟩ | ⟨heq, _⟩⟩ := hb
        · exact (hdisj.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
        · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ (op_inj heq).1.symm).elim
      · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (op_inj heq).1.symm).elim
      · exact (hdisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ (op_inj heq).1.symm).elim
      · obtain ⟨hf, rfl⟩ := op_inj heq
        obtain ⟨rfl, rfl⟩ := hdisj.2.2.2.2.1 _ _ _ _ hf
        exact (hS'_iff hn hφn (mem_funcs.mpr (envUpd_isFun (mem_funcs.mp hs) hi hx).1)).mpr (hall' x hx)
    · intro hall'
      refine Or.inr (Or.inr (Or.inr ⟨i, hi, φ, hφ, s, hs, rfl, fun x hx => ?_⟩))
      exact (hS'_iff hn hφn (mem_funcs.mpr (envUpd_isFun (mem_funcs.mp hs) hi hx).1)).mp (hall' x hx)

/-! ## Section 2b: `IsSatRelM`, `IsIntElem`, `IsFunM` & Bridge to Metatheoretic `Elementary` -/

/-- Internal Tarski satisfaction relation predicate `IsSatRelM` inside `M`. -/
def IsSatRelM (M om X Fml Env S : V) : Prop :=
  (∀ z, z ∈ S → ∃ φ, φ ∈ Fml ∧ ∃ s, s ∈ Env ∧ z = op φ s) ∧
  (∃ t0, t0 ∈ M ∧ IsTag0M t0 ∧
    ∃ t1, t1 ∈ M ∧ IsTag1M M t1 ∧
    ∀ i, i ∈ om → ∀ j, j ∈ om → ∀ s, s ∈ Env →
      (∃ p, p ∈ M ∧ p = op i j ∧ ∃ φ, φ ∈ M ∧ φ = op t0 p ∧
        ∃ a, a ∈ M ∧ op i a ∈ s ∧ ∃ b, b ∈ M ∧ op j b ∈ s ∧
        ((∃ z, z ∈ M ∧ z = op φ s ∧ z ∈ S) ↔ a = b)) ∧
      (∃ p, p ∈ M ∧ p = op i j ∧ ∃ φ, φ ∈ M ∧ φ = op t1 p ∧
        ∃ a, a ∈ M ∧ op i a ∈ s ∧ ∃ b, b ∈ M ∧ op j b ∈ s ∧
        ((∃ z, z ∈ M ∧ z = op φ s ∧ z ∈ S) ↔ a ∈ b))) ∧
  (∃ t2, t2 ∈ M ∧ IsTag2M M t2 ∧
    ∀ φ, φ ∈ Fml → ∀ s, s ∈ Env →
      ∃ ψ, ψ ∈ M ∧ ψ = op t2 φ ∧
      ((∃ z, z ∈ M ∧ z = op ψ s ∧ z ∈ S) ↔ ¬∃ w, w ∈ M ∧ w = op φ s ∧ w ∈ S)) ∧
  (∃ t3, t3 ∈ M ∧ IsTag3M M t3 ∧
    ∀ φ, φ ∈ Fml → ∀ ψ, ψ ∈ Fml → ∀ s, s ∈ Env →
      ∃ p, p ∈ M ∧ p = op φ ψ ∧ ∃ χ, χ ∈ M ∧ χ = op t3 p ∧
      ((∃ z, z ∈ M ∧ z = op χ s ∧ z ∈ S) ↔
        (∃ w, w ∈ M ∧ w = op φ s ∧ w ∈ S) ∧ (∃ w, w ∈ M ∧ w = op ψ s ∧ w ∈ S))) ∧
  (∃ t4, t4 ∈ M ∧ IsTag4M M t4 ∧
    ∀ i, i ∈ om → ∀ φ, φ ∈ Fml → ∀ s, s ∈ Env →
      ∃ p, p ∈ M ∧ p = op i φ ∧ ∃ χ, χ ∈ M ∧ χ = op t4 p ∧
      ((∃ z, z ∈ M ∧ z = op χ s ∧ z ∈ S) ↔
        ∀ x, x ∈ X → ∃ s', s' ∈ Env ∧ IsEnvUpdM M om s s' i x ∧
          ∃ w, w ∈ M ∧ w = op φ s' ∧ w ∈ S))

/-- Exactness of `IsSatRelM` whenever `M` is a `V`-model containing `vRank (omega V)`, `X`,
    `fmlSet`, `funcs (omega V) X`, and closing `op` on `M`. -/
theorem isSatRelM_iff {M X S : V} (hM : IsVModel M)
    (_hvO_sub : vRank (omega V) ⊆ M) (hX : X ∈ M)
    (hEnv_sub : funcs (omega V) X ⊆ M)
    (hpair_op : ∀ x, x ∈ M → ∀ y, y ∈ M → op x y ∈ M)
    (hfml_sub : (fmlSet : V) ⊆ M) :
    IsSatRelM M (omega V) X fmlSet (funcs (omega V) X) S ↔ IsSatRel X S := by
  have hMtr : TransSet M := isVM_tr171 M hM
  have hom_sub : ∀ n, n ∈ omega V → n ∈ M := fun _ h => isVModel_omega_mem hM h
  have hpair_mem : ∀ {a b R : V}, a ∈ M → b ∈ M →
      ((∃ z, z ∈ M ∧ z = op a b ∧ z ∈ R) ↔ op a b ∈ R) := fun {a b _} ha hb =>
    ⟨fun ⟨_, _, heq, hr⟩ => heq ▸ hr, fun hr => ⟨op a b, hpair_op a ha b hb, rfl, hr⟩⟩
  have htag0 : tagEq ∈ M := hom_sub _ tags_mem_omega.1
  have htag1 : tagMem ∈ M := hom_sub _ tags_mem_omega.2.1
  have htag2 : tagNeg ∈ M := hom_sub _ tags_mem_omega.2.2.1
  have htag3 : tagAnd ∈ M := hom_sub _ tags_mem_omega.2.2.2.1
  have htag4 : tagAll ∈ M := hom_sub _ tags_mem_omega.2.2.2.2
  have happ_mem : ∀ {s i : V}, s ∈ funcs (omega V) X → i ∈ omega V → app s i ∈ M := by
    intro s i hs hi
    exact hMtr X hX _ ((mem_funcs.mp hs).app hi)
  constructor
  · rintro ⟨hsub, ⟨t0, _, ht0, t1, _, ht1, h01⟩, ⟨t2, _, ht2, h2⟩, ⟨t3, _, ht3, h3⟩, ⟨t4, _, ht4, h4⟩⟩
    rw [isTag0M_iff] at ht0; rw [isTag1M_iff hM] at ht1; rw [isTag2M_iff hM] at ht2
    rw [isTag3M_iff hM] at ht3; rw [isTag4M_iff hM] at ht4
    subst ht0; subst ht1; subst ht2; subst ht3; subst ht4
    refine ⟨hsub, fun i hi j hj s hs => ?_, fun φ hφ s hs => ?_,
            fun φ hφ ψ hψ s hs => ?_, fun i hi φ hφ s hs => ?_⟩
    · obtain ⟨⟨_, _, rfl, _, _, rfl, a1, _, ha1, b1, _, hb1, heq⟩,
              ⟨_, _, rfl, _, _, rfl, a2, _, ha2, b2, _, hb2, hmem⟩⟩ := h01 i hi j hj s hs
      have hsf := mem_funcs.mp hs
      have ha1e : a1 = app s i := (hsf.op_mem.mp ha1).2
      have hb1e : b1 = app s j := (hsf.op_mem.mp hb1).2
      have ha2e : a2 = app s i := (hsf.op_mem.mp ha2).2
      have hb2e : b2 = app s j := (hsf.op_mem.mp hb2).2
      subst ha1e; subst hb1e; subst ha2e; subst hb2e
      have hce : cEq i j ∈ M := hpair_op _ htag0 _ (hpair_op _ (hom_sub _ hi) _ (hom_sub _ hj))
      have hcm : cMem i j ∈ M := hpair_op _ htag1 _ (hpair_op _ (hom_sub _ hi) _ (hom_sub _ hj))
      exact ⟨(hpair_mem hce (hEnv_sub s hs)).symm.trans heq,
             (hpair_mem hcm (hEnv_sub s hs)).symm.trans hmem⟩
    · obtain ⟨_, _, rfl, hneg⟩ := h2 φ hφ s hs
      have hcn : cNeg φ ∈ M := hpair_op _ htag2 _ (hfml_sub φ hφ)
      exact (hpair_mem hcn (hEnv_sub s hs)).symm.trans
        (hneg.trans (not_congr (hpair_mem (hfml_sub φ hφ) (hEnv_sub s hs))))
    · obtain ⟨_, _, rfl, _, _, rfl, hand⟩ := h3 φ hφ ψ hψ s hs
      have hca : cAnd φ ψ ∈ M := hpair_op _ htag3 _ (hpair_op _ (hfml_sub φ hφ) _ (hfml_sub ψ hψ))
      exact (hpair_mem hca (hEnv_sub s hs)).symm.trans
        (hand.trans (and_congr (hpair_mem (hfml_sub φ hφ) (hEnv_sub s hs))
                               (hpair_mem (hfml_sub ψ hψ) (hEnv_sub s hs))))
    · obtain ⟨_, _, rfl, _, _, rfl, hall⟩ := h4 i hi φ hφ s hs
      have hcall : cAll i φ ∈ M := hpair_op _ htag4 _ (hpair_op _ (hom_sub _ hi) _ (hfml_sub φ hφ))
      refine (hpair_mem hcall (hEnv_sub s hs)).symm.trans (hall.trans (forall_congr' fun x =>
        imp_congr_right fun hx => ?_))
      constructor
      · rintro ⟨s', hs', hupd, hmem⟩
        obtain ⟨hself, hother⟩ :=
          (isEnvUpdM_iff hM (hEnv_sub s hs) (mem_funcs.mp hs) (mem_funcs.mp hs') hi).mp hupd
        have hs'_eq : s' = envUpd s i x := by
          obtain ⟨hfu, hselfU, hotherU⟩ := envUpd_isFun (mem_funcs.mp hs) hi hx
          refine IsFun.ext (mem_funcs.mp hs') hfu fun j hj => ?_
          by_cases hji : j = i
          · subst hji; rw [hself, hselfU]
          · rw [hother j hj hji, hotherU j hj hji]
        subst hs'_eq
        exact (hpair_mem (hfml_sub φ hφ) (hEnv_sub _ hs')).mp hmem
      · intro hmem
        obtain ⟨hfu, hselfU, hotherU⟩ := envUpd_isFun (mem_funcs.mp hs) hi hx
        have hs' : envUpd s i x ∈ funcs (omega V) X := mem_funcs.mpr hfu
        exact ⟨envUpd s i x, hs',
          (isEnvUpdM_iff hM (hEnv_sub s hs) (mem_funcs.mp hs) hfu hi).mpr ⟨hselfU, hotherU⟩,
          (hpair_mem (hfml_sub φ hφ) (hEnv_sub _ hs')).mpr hmem⟩
  · rintro ⟨hsub, h01, h2, h3, h4⟩
    refine ⟨hsub,
      ⟨tagEq, htag0, rfl, tagMem, htag1, (isTag1M_iff hM _).mpr rfl, fun i hi j hj s hs => ?_⟩,
      ⟨tagNeg, htag2, (isTag2M_iff hM _).mpr rfl, fun φ hφ s hs => ?_⟩,
      ⟨tagAnd, htag3, (isTag3M_iff hM _).mpr rfl, fun φ hφ ψ hψ s hs => ?_⟩,
      ⟨tagAll, htag4, (isTag4M_iff hM _).mpr rfl, fun i hi φ hφ s hs => ?_⟩⟩
    · have hp : op i j ∈ M := hpair_op _ (hom_sub _ hi) _ (hom_sub _ hj)
      have hce : cEq i j ∈ M := hpair_op _ htag0 _ hp
      have hcm : cMem i j ∈ M := hpair_op _ htag1 _ hp
      have hsf := mem_funcs.mp hs
      exact ⟨⟨op i j, hp, rfl, cEq i j, hce, rfl,
               app s i, happ_mem hs hi, hsf.op_mem.mpr ⟨hi, rfl⟩,
               app s j, happ_mem hs hj, hsf.op_mem.mpr ⟨hj, rfl⟩,
               (hpair_mem hce (hEnv_sub s hs)).trans (h01 i hi j hj s hs).1⟩,
             ⟨op i j, hp, rfl, cMem i j, hcm, rfl,
               app s i, happ_mem hs hi, hsf.op_mem.mpr ⟨hi, rfl⟩,
               app s j, happ_mem hs hj, hsf.op_mem.mpr ⟨hj, rfl⟩,
               (hpair_mem hcm (hEnv_sub s hs)).trans (h01 i hi j hj s hs).2⟩⟩
    · have hcn : cNeg φ ∈ M := hpair_op _ htag2 _ (hfml_sub φ hφ)
      exact ⟨cNeg φ, hcn, rfl, (hpair_mem hcn (hEnv_sub s hs)).trans
        ((h2 φ hφ s hs).trans (not_congr (hpair_mem (hfml_sub φ hφ) (hEnv_sub s hs)).symm))⟩
    · have hp : op φ ψ ∈ M := hpair_op _ (hfml_sub φ hφ) _ (hfml_sub ψ hψ)
      have hca : cAnd φ ψ ∈ M := hpair_op _ htag3 _ hp
      exact ⟨op φ ψ, hp, rfl, cAnd φ ψ, hca, rfl, (hpair_mem hca (hEnv_sub s hs)).trans
        ((h3 φ hφ ψ hψ s hs).trans (and_congr (hpair_mem (hfml_sub φ hφ) (hEnv_sub s hs)).symm
                                              (hpair_mem (hfml_sub ψ hψ) (hEnv_sub s hs)).symm))⟩
    · have hp : op i φ ∈ M := hpair_op _ (hom_sub _ hi) _ (hfml_sub φ hφ)
      have hcall : cAll i φ ∈ M := hpair_op _ htag4 _ hp
      refine ⟨op i φ, hp, rfl, cAll i φ, hcall, rfl,
        (hpair_mem hcall (hEnv_sub s hs)).trans ((h4 i hi φ hφ s hs).trans (forall_congr' fun x =>
          imp_congr_right fun hx => ?_))⟩
      constructor
      · intro hmem
        obtain ⟨hfu, hselfU, hotherU⟩ := envUpd_isFun (mem_funcs.mp hs) hi hx
        have hs' : envUpd s i x ∈ funcs (omega V) X := mem_funcs.mpr hfu
        exact ⟨envUpd s i x, hs',
          (isEnvUpdM_iff hM (hEnv_sub s hs) (mem_funcs.mp hs) hfu hi).mpr ⟨hselfU, hotherU⟩,
          (hpair_mem (hfml_sub φ hφ) (hEnv_sub _ hs')).mpr hmem⟩
      · rintro ⟨s', hs', hupd, hmem⟩
        obtain ⟨hself, hother⟩ :=
          (isEnvUpdM_iff hM (hEnv_sub s hs) (mem_funcs.mp hs) (mem_funcs.mp hs') hi).mp hupd
        have hs'_eq : s' = envUpd s i x := by
          obtain ⟨hfu, hselfU, hotherU⟩ := envUpd_isFun (mem_funcs.mp hs) hi hx
          refine IsFun.ext (mem_funcs.mp hs') hfu fun j hj => ?_
          by_cases hji : j = i
          · subst hji; rw [hself, hselfU]
          · rw [hother j hj hji, hotherU j hj hji]
        subst hs'_eq
        exact (hpair_mem (hfml_sub φ hφ) (hEnv_sub _ hs')).mp hmem

/-- Pointwise function composition `j ∘ s` on `omega V`. -/
def funComp (j s : V) : V :=
  graph (omega V) (fun k => app j (app s k))

private theorem funComp_isFun {X j s : V} (hj : IsFun j X X) (hs : IsFun s (omega V) X) :
    IsFun (funComp j s) (omega V) X :=
  isFun_graph (by intro Γ x dx; definable) (fun _ hk => hj.app (hs.app hk))

private theorem app_funComp {j s k : V} (hk : k ∈ omega V) :
    app (funComp j s) k = app j (app s k) := by
  have df : T₁ (fun k => app j (app s k)) := by intro Γ x dx; definable
  exact app_graph df hk

/-- Internal elementarity on a set model `X`: `j : X → X` preserves truth of ALL internal
    formulas `φ ∈ fmlSet` (including nonstandard-depth formulas in nonstandard models of `ZF`). -/
def IsIntElem (X j : V) : Prop :=
  IsFun j X X ∧
  ∃ S, IsSatRel X S ∧
    ∀ φ, φ ∈ (fmlSet : V) → ∀ s, s ∈ funcs (omega V) X →
      (op φ s ∈ S ↔ op φ (funComp j s) ∈ S)

/-- Simple `UP IsVModel` helper: `IsFun f A B` inside a transitive `V`-model. -/
def IsFunM (_M f A B : V) : Prop :=
  (∀ z, z ∈ f → ∃ a, a ∈ A ∧ ∃ b, b ∈ B ∧ z = op a b) ∧
  (∀ a, a ∈ A → ∃ b, b ∈ B ∧ op a b ∈ f ∧ ∀ b', b' ∈ B → op a b' ∈ f → b' = b)

theorem UP.isFunM {Γ : Ctx V} {f A B : V → Γ.I → V}
    (df : UT IsVModel Γ f) (dA : UT IsVModel Γ A) (dB : UT IsVModel Γ B) :
    UP IsVModel Γ (fun M i => IsFunM M (f M i) (A M i) (B M i)) :=
  .and
    (UP.ball isVM_tr171 df
      (UP.bex isVM_tr171 dA.old
        (UP.bex isVM_tr171 dB.old.old
          (UP.isOp isVM_tr171 UT.last.old .last UT.last.old.old))))
    (UP.ball isVM_tr171 dA
      (UP.bex isVM_tr171 dB.old
        (.and (UP.opMem isVM_tr171 UT.last.old .last df.old.old)
              (UP.ball isVM_tr171 dB.old.old
                (.imp (UP.opMem isVM_tr171 UT.last.old.old .last df.old.old.old)
                      (.eq .last UT.last.old))))))

theorem isFunM_iff {M f A B : V} :
    IsFunM M f A B ↔ (∀ z, z ∈ f → ∃ a, a ∈ A ∧ ∃ b, b ∈ B ∧ z = op a b) ∧
      (∀ a, a ∈ A → ∃ b, b ∈ B ∧ op a b ∈ f ∧ ∀ b', b' ∈ B → op a b' ∈ f → b' = b) := Iff.rfl

private def codeVar : Nat → V
  | 0 => ∅
  | n + 1 => succ (codeVar n)

private theorem codeVar_mem_omega : ∀ n : Nat, codeVar n ∈ omega V
  | 0 => empty_mem_omega
  | n + 1 => succ_mem_omega (codeVar_mem_omega n)

private theorem succ_ne_empty' (a : V) : succ a ≠ (∅ : V) := fun h => by
  have ha : a ∈ (∅ : V) := h ▸ mem_succ.mpr (.inr rfl)
  exact not_mem_empty a ha

private theorem succ_inj' {a b : V} (h : succ a = succ b) : a = b := by
  have hab : a ∈ succ b := h ▸ mem_succ.mpr (.inr rfl)
  have hba : b ∈ succ a := h.symm ▸ mem_succ.mpr (.inr rfl)
  rcases mem_succ.mp hab with h1 | h1
  · rcases mem_succ.mp hba with h2 | h2
    · exact (mem_asymm h1 h2).elim
    · exact h2.symm
  · exact h1

private theorem codeVar_inj : ∀ {m n : Nat}, (codeVar m : V) = codeVar n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => (succ_ne_empty' (codeVar n) h.symm).elim
  | m + 1, 0, h => (succ_ne_empty' (codeVar m) h).elim
  | _ + 1, _ + 1, h => congrArg (· + 1) (codeVar_inj (succ_inj' h))

private def optFinEquiv {n : Nat} : Option (Fin n) → Fin (n + 1)
  | none => Fin.last n
  | some i => i.castSucc

private def fmlSize : {α : Type} → Formula α → Nat
  | _, .eq _ _ => 1
  | _, .mem _ _ => 1
  | _, .neg φ => fmlSize φ + 1
  | _, .and φ ψ => fmlSize φ + fmlSize ψ + 1
  | _, .all φ => fmlSize φ + 1

private theorem fmlSize_mapVar : ∀ {α β : Type} (f : α → β) (φ : Formula α),
    fmlSize (φ.mapVar f) = fmlSize φ
  | _, _, _, .eq _ _ => rfl
  | _, _, _, .mem _ _ => rfl
  | _, _, f, .neg φ => by simp [Formula.mapVar, fmlSize, fmlSize_mapVar f φ]
  | _, _, f, .and φ ψ => by simp [Formula.mapVar, fmlSize, fmlSize_mapVar f φ, fmlSize_mapVar f ψ]
  | _, _, f, .all φ => by simp [Formula.mapVar, fmlSize, fmlSize_mapVar _ φ]

private def codeFmlN : {n : Nat} → Formula (Fin n) → V
  | _, .eq i j => cEq (codeVar i.val) (codeVar j.val)
  | _, .mem i j => cMem (codeVar i.val) (codeVar j.val)
  | _, .neg φ => cNeg (codeFmlN φ)
  | _, .and φ ψ => cAnd (codeFmlN φ) (codeFmlN ψ)
  | n, .all φ => cAll (codeVar n) (codeFmlN (φ.mapVar optFinEquiv))
termination_by _ φ => fmlSize φ
decreasing_by
  all_goals simp [fmlSize, fmlSize_mapVar] <;> omega

private theorem codeFmlN_mem_fmlSet : ∀ {n : Nat} (φ : Formula (Fin n)), codeFmlN φ ∈ (fmlSet : V)
  | _, .eq i j => by
    simp only [codeFmlN]
    exact (fmlSet_closed.1 _ (codeVar_mem_omega i.val) _ (codeVar_mem_omega j.val)).1
  | _, .mem i j => by
    simp only [codeFmlN]
    exact (fmlSet_closed.1 _ (codeVar_mem_omega i.val) _ (codeVar_mem_omega j.val)).2
  | _, .neg φ => by
    simp only [codeFmlN]
    exact fmlSet_closed.2.1 _ (codeFmlN_mem_fmlSet φ)
  | _, .and φ ψ => by
    simp only [codeFmlN]
    exact fmlSet_closed.2.2.1 _ (codeFmlN_mem_fmlSet φ) _ (codeFmlN_mem_fmlSet ψ)
  | n, .all φ => by
    simp only [codeFmlN]
    exact fmlSet_closed.2.2.2 _ (codeVar_mem_omega n) _ (codeFmlN_mem_fmlSet (φ.mapVar optFinEquiv))
termination_by _ φ => fmlSize φ
decreasing_by
  all_goals simp [fmlSize, fmlSize_mapVar] <;> omega

private def mkEnv (x₀ : V) : {n : Nat} → (Fin n → V) → V
  | 0, _ => graph (omega V) (fun _ => x₀)
  | n + 1, ρ => envUpd (mkEnv x₀ (fun i => ρ i.castSucc)) (codeVar n) (ρ (Fin.last n))

private theorem mkEnv_isFun {X x₀ : V} (hx₀ : x₀ ∈ X) :
    ∀ {n : Nat} {ρ : Fin n → V}, (∀ i, ρ i ∈ X) → IsFun (mkEnv x₀ ρ) (omega V) X
  | 0, _, _ => isFun_graph (by intro Γ x dx; definable) (fun _ _ => hx₀)
  | n + 1, ρ, hρ =>
    (envUpd_isFun (mkEnv_isFun hx₀ (fun i => hρ i.castSucc)) (codeVar_mem_omega n) (hρ (Fin.last n))).1

private theorem app_mkEnv {X x₀ : V} (hx₀ : x₀ ∈ X) :
    ∀ {n : Nat} {ρ : Fin n → V}, (∀ i, ρ i ∈ X) → ∀ i : Fin n,
      app (mkEnv x₀ ρ) (codeVar i.val) = ρ i
  | 0, _, _, i => i.elim0
  | n + 1, ρ, hρ, i => by
    have hf := mkEnv_isFun hx₀ (fun j : Fin n => hρ j.castSucc)
    obtain ⟨_, hself, hother⟩ := envUpd_isFun hf (codeVar_mem_omega n) (hρ (Fin.last n))
    by_cases h : i.val = n
    · have hi : i = Fin.last n := Fin.ext h
      subst hi; exact hself
    · have hne : (codeVar i.val : V) ≠ codeVar n := fun heq => h (codeVar_inj heq)
      have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) h
      have hcast : (⟨i.val, hlt⟩ : Fin n).castSucc = i := Fin.ext rfl
      exact (hother _ (codeVar_mem_omega i.val) hne).trans
        (by simpa [hcast] using app_mkEnv hx₀ (fun j : Fin n => hρ j.castSucc) ⟨i.val, hlt⟩)

private def finSnoc {n : Nat} (ρ : Fin n → V) (y : V) : Fin (n + 1) → V :=
  fun i => if h : i.val < n then ρ ⟨i.val, h⟩ else y

private theorem mkEnv_snoc {x₀ : V} {n : Nat} (ρ : Fin n → V) (y : V) :
    mkEnv x₀ (finSnoc ρ y) = envUpd (mkEnv x₀ ρ) (codeVar n) y := by
  change envUpd (mkEnv x₀ (fun i : Fin n => finSnoc ρ y i.castSucc)) (codeVar n) (finSnoc ρ y (Fin.last n)) =
    envUpd (mkEnv x₀ ρ) (codeVar n) y
  have h1 : (fun i : Fin n => finSnoc ρ y i.castSucc) = ρ := by
    funext i; unfold finSnoc; exact dif_pos i.isLt
  have h2 : finSnoc ρ y (Fin.last n) = y := by
    unfold finSnoc; exact dif_neg (Nat.lt_irrefl n)
  rw [h1, h2]

private theorem sat_mapVar_optFinEquiv {X : V} {n : Nat} (φ : Formula (Option (Fin n)))
    (ρ : Fin n → V) (y : V) :
    (φ.mapVar optFinEquiv).sat X (finSnoc ρ y) ↔
    φ.sat X (extendEnv ρ y) := by
  rw [Formula.sat_mapVar]
  have hf : (fun i => finSnoc ρ y (optFinEquiv i)) = extendEnv ρ y := by
    funext o
    cases o with
    | none => unfold optFinEquiv finSnoc extendEnv; exact dif_neg (Nat.lt_irrefl n)
    | some i => unfold optFinEquiv finSnoc extendEnv; exact dif_pos i.isLt
  rw [hf]

private theorem sat_codeFmlN_iff {X S x₀ : V} (hS : IsSatRel X S) (hx₀ : x₀ ∈ X) :
    ∀ {n : Nat} (φ : Formula (Fin n)) (ρ : Fin n → V) (_ : ∀ i, ρ i ∈ X),
      (op (codeFmlN φ) (mkEnv x₀ ρ) ∈ S ↔ φ.sat X ρ)
  | _, .eq i j, ρ, hρ => by
    have hs := mem_funcs.mpr (mkEnv_isFun hx₀ hρ)
    simp only [codeFmlN]
    rw [(hS.2.1 _ (codeVar_mem_omega i.val) _ (codeVar_mem_omega j.val) _ hs).1,
        app_mkEnv hx₀ hρ i, app_mkEnv hx₀ hρ j]; rfl
  | _, .mem i j, ρ, hρ => by
    have hs := mem_funcs.mpr (mkEnv_isFun hx₀ hρ)
    simp only [codeFmlN]
    rw [(hS.2.1 _ (codeVar_mem_omega i.val) _ (codeVar_mem_omega j.val) _ hs).2,
        app_mkEnv hx₀ hρ i, app_mkEnv hx₀ hρ j]; rfl
  | _, .neg φ, ρ, hρ => by
    have hs := mem_funcs.mpr (mkEnv_isFun hx₀ hρ)
    simp only [codeFmlN]
    rw [hS.2.2.1 _ (codeFmlN_mem_fmlSet φ) _ hs, sat_codeFmlN_iff hS hx₀ φ ρ hρ]; rfl
  | _, .and φ ψ, ρ, hρ => by
    have hs := mem_funcs.mpr (mkEnv_isFun hx₀ hρ)
    simp only [codeFmlN]
    rw [hS.2.2.2.1 _ (codeFmlN_mem_fmlSet φ) _ (codeFmlN_mem_fmlSet ψ) _ hs,
        sat_codeFmlN_iff hS hx₀ φ ρ hρ, sat_codeFmlN_iff hS hx₀ ψ ρ hρ]; rfl
  | n, .all φ, ρ, hρ => by
    have hs := mem_funcs.mpr (mkEnv_isFun hx₀ hρ)
    simp only [codeFmlN]
    rw [hS.2.2.2.2 _ (codeVar_mem_omega n) _ (codeFmlN_mem_fmlSet (φ.mapVar optFinEquiv)) _ hs]
    have hρ_snoc : ∀ y, y ∈ X → ∀ i : Fin (n + 1), finSnoc ρ y i ∈ X := fun y hy i => by
      unfold finSnoc
      by_cases hlt : i.val < n
      · rw [dif_pos hlt]; exact hρ ⟨i.val, hlt⟩
      · rw [dif_neg hlt]; exact hy
    constructor
    · intro h y hy
      exact (sat_mapVar_optFinEquiv φ ρ y).mp
        ((sat_codeFmlN_iff hS hx₀ (φ.mapVar optFinEquiv) (finSnoc ρ y) (hρ_snoc y hy)).mp
          (by rw [mkEnv_snoc]; exact h y hy))
    · intro h y hy
      rw [← mkEnv_snoc]
      exact (sat_codeFmlN_iff hS hx₀ (φ.mapVar optFinEquiv) (finSnoc ρ y) (hρ_snoc y hy)).mpr
        ((sat_mapVar_optFinEquiv φ ρ y).mpr (h y hy))
termination_by _ φ _ _ => fmlSize φ
decreasing_by
  all_goals simp [fmlSize, fmlSize_mapVar] <;> omega

private theorem funComp_mkEnv {X j x₀ : V} (hj : IsFun j X X) (hx₀ : x₀ ∈ X) :
    ∀ {n : Nat} {ρ : Fin n → V}, (∀ i, ρ i ∈ X) →
      funComp j (mkEnv x₀ ρ) = mkEnv (app j x₀) (fun i => app j (ρ i))
  | 0, ρ, _ => by
    have hs0 := mkEnv_isFun hx₀ (ρ := ρ) (fun i => i.elim0)
    have h1 := funComp_isFun hj hs0
    have h2 := mkEnv_isFun (hj.app hx₀) (ρ := fun i => app j (ρ i)) (fun i => i.elim0)
    refine IsFun.ext h1 h2 fun k hk => ?_
    rw [app_funComp hk]
    have ha1 : app (mkEnv x₀ ρ) k = x₀ := app_graph (by intro Γ x dx; definable) hk
    have ha2 : app (mkEnv (app j x₀) (fun i => app j (ρ i))) k = app j x₀ :=
      app_graph (by intro Γ x dx; definable) hk
    rw [ha1, ha2]
  | n + 1, ρ, hρ => by
    have hsPrev := mkEnv_isFun hx₀ (fun i : Fin n => hρ i.castSucc)
    obtain ⟨hs, hself1, hother1⟩ := envUpd_isFun hsPrev (codeVar_mem_omega n) (hρ (Fin.last n))
    have hsPrev' := mkEnv_isFun (hj.app hx₀) (fun i : Fin n => hj.app (hρ i.castSucc))
    obtain ⟨h2, hself2, hother2⟩ := envUpd_isFun hsPrev' (codeVar_mem_omega n) (hj.app (hρ (Fin.last n)))
    have h1 := funComp_isFun hj hs
    refine IsFun.ext h1 h2 fun k hk => ?_
    rw [app_funComp hk]
    change app j (app (envUpd (mkEnv x₀ (fun i => ρ i.castSucc)) (codeVar n) (ρ (Fin.last n))) k) =
      app (envUpd (mkEnv (app j x₀) (fun i => app j (ρ i.castSucc))) (codeVar n) (app j (ρ (Fin.last n)))) k
    by_cases hkn : k = codeVar n
    · subst hkn
      rw [hself1, hself2]
    · rw [hother1 k hk hkn, hother2 k hk hkn, ← app_funComp hk,
          funComp_mkEnv hj hx₀ (fun i : Fin n => hρ i.castSucc)]

/-- **Metatheoretic Bridge**: Every internal elementary embedding `IsIntElem X j` (with `∅ ∈ X`)
    is a genuine metatheoretic `ElemEmb X X j` (and hence `Elementary X j`). -/
theorem IsIntElem.toElementary {X j : V} (hX0 : (∅ : V) ∈ X) (he : IsIntElem X j) :
    Elementary X j := by
  obtain ⟨hj, S, hS, hpres⟩ := he
  refine ⟨hj, fun {ι} ψ v hv => ?_⟩
  let F := factorFormulaFin ψ
  let L := F.1
  let θ := F.2
  have hsatL : ψ.sat X v ↔ θ.sat X (fun i => v (L.get i)) := factorFormulaFin_sat ψ X v
  have hsatR : ψ.sat X (fun a => app j (v a)) ↔
      θ.sat X (fun i => app j (v (L.get i))) :=
    factorFormulaFin_sat ψ X (fun a => app j (v a))
  rw [hsatL, hsatR]
  let ρ' : Fin L.length → V := fun i => v (L.get i)
  have hρ' : ∀ i, ρ' i ∈ X := fun i => hv (L.get i)
  rw [← sat_codeFmlN_iff hS hX0 θ ρ' hρ',
      ← sat_codeFmlN_iff hS (hj.app hX0) θ (fun i => app j (ρ' i))
        (fun i => hj.app (hρ' i)),
      ← funComp_mkEnv hj hX0 hρ']
  exact hpres _ (codeFmlN_mem_fmlSet θ) _ (mem_funcs.mpr (mkEnv_isFun hX0 hρ'))

/-! ## Section 3: `IsCompM`, `CofinalIntElemM` & `IntFirstOrderTR0` -/

/-- Composition relation `s' = j ∘ s` inside `M`. -/
def IsCompM (M j s s' : V) : Prop :=
  (∀ z, z ∈ s' → ∃ k, k ∈ M ∧ ∃ y, y ∈ M ∧ z = op k y ∧
    ∃ x, x ∈ M ∧ op k x ∈ s ∧ op x y ∈ j) ∧
  (∀ z, z ∈ s → ∃ k, k ∈ M ∧ ∃ x, x ∈ M ∧ z = op k x ∧
    ∃ y, y ∈ M ∧ op x y ∈ j ∧ op k y ∈ s')

/-- Internal elementarity relation inside `M`. -/
def IsIntElemRelM (M X j : V) : Prop :=
  IsFunM M j X X ∧
  ∃ om, om ∈ M ∧ om = omega V ∧
  ∃ Fml, Fml ∈ M ∧ IsFmlSetM M om Fml ∧
  ∃ Env, Env ∈ M ∧ IsFuncsRel M om X Env ∧
  ∃ S, S ∈ M ∧ IsSatRelM M om X Fml Env S ∧
    ∀ φ, φ ∈ Fml → ∀ s, s ∈ Env →
      ∃ s', s' ∈ Env ∧ IsCompM M j s s' ∧
      ((∃ z, z ∈ M ∧ z = op φ s ∧ z ∈ S) ↔ (∃ w, w ∈ M ∧ w = op φ s' ∧ w ∈ S))

/-- Cofinal internal elementarity predicate inside `M`: `t : V_κ → V_κ` restricts to
    an internal elementary embedding on a cofinal sequence of fixed cuts `η ∈ κ`. -/
def CofinalIntElemM (M κ t : V) : Prop :=
  ∃ Vκ, Vκ ∈ M ∧ IsVRankM M κ Vκ ∧ IsFunM M t Vκ Vκ ∧
  ∀ ξ, ξ ∈ κ → ∃ η, η ∈ κ ∧ ξ ∈ η ∧
    op η η ∈ t ∧
    ∃ Vη, Vη ∈ M ∧ IsVRankM M η Vη ∧
    op Vη Vη ∈ t ∧
    ∃ w, w ∈ M ∧ (∀ z, z ∈ w ↔ z ∈ t ∧ ∃ a, a ∈ Vη ∧ ∃ b, b ∈ M ∧ z = op a b) ∧
    IsIntElemRelM M Vη w

/-- Internal first-order transfer / reflection principle `IntFirstOrderTR0 α`:
    for every `z ∈ vRank α`, there exist `q` and `c ∈ α` with `IsIntElem (vRank α) q`,
    `CriticalAt q c`, and `app q z = z`.
    (In standard models of `ZF`, `IsIntElem` coincides with metatheoretic `Elementary`,
    so `IntFirstOrderTR0 α` coincides with `FirstOrderTR0 α`; in nonstandard models it
    strengthens `Elementary` to all internal formulas `φ ∈ fmlSet`.) -/
def IntFirstOrderTR0 (α : V) : Prop :=
  ∀ z, z ∈ vRank α → ∃ q c, IsIntElem (vRank α) q ∧ CriticalAt q c ∧ c ∈ α ∧ app q z = z

/-! ## Section 4: `UP IsVModel` Compilation of `IsSatRelM` / `IsIntElemRelM`, `Elementary` Pushforward, & Unconditional Pure-`ZF` Cliffs -/

private theorem isFun_of_isFunM171 {M f A B : V} (h : IsFunM M f A B) : IsFun f A B := by
  obtain ⟨h1, h2⟩ := isFunM_iff.mp h
  have happ : ∀ a, a ∈ A → ∃ b, b ∈ B ∧ app f a = b ∧ op a b ∈ f := by
    intro a ha
    obtain ⟨b, hb, hab, huniq⟩ := h2 a ha
    have heq : app f a = b := by
      unfold app
      refine desc_eq hab fun b' hb' => ?_
      obtain ⟨a', _, b'', hb'', hop⟩ := h1 _ hb'
      have ⟨_, hbb⟩ := op_inj hop
      exact huniq b' (hbb ▸ hb'') hb'
    exact ⟨b, hb, heq, hab⟩
  refine ⟨ext fun z => ?_, fun a ha => ?_⟩
  · rw [mem_graph (by definable)]
    constructor
    · intro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := h1 z hz
      obtain ⟨b0, _, heq, _⟩ := happ a ha
      obtain ⟨_, _, _, huniq⟩ := h2 a ha
      have hbe : b = app f a := by
        rw [heq]
        obtain ⟨b1, hb1, hab1, huniq1⟩ := h2 a ha
        have h10 : b0 = b1 := by
          obtain ⟨b0', hb0', heq0, hab0⟩ := happ a ha
          have : b0 = b0' := heq.symm.trans heq0
          subst this
          exact huniq1 b0 hb0' hab0
        rw [h10]
        exact huniq1 b hb hz
      exact ⟨a, ha, congrArg (op a) hbe⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, _, heq, hab⟩ := happ a ha
      rwa [heq]
  · obtain ⟨b, hb, heq, _⟩ := happ a ha
    rwa [heq]

private theorem isFunM_of_isFun171 {M f A B : V} (h : IsFun f A B) : IsFunM M f A B := by
  refine isFunM_iff.mpr ⟨fun z hz => ?_, fun a ha => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := h.mem.mp hz
    exact ⟨a, ha, app f a, h.app ha, rfl⟩
  · exact ⟨app f a, h.app ha, h.op_mem.mpr ⟨ha, rfl⟩, fun b' _ hab' => (h.op_mem.mp hab').2⟩

private theorem elem_ord_lt_of_ne171 {H r β : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hβH : β ∈ H) (hne : app r β ≠ β) :
    β ∈ app r β := by
  have oH : Ord H := cH.ord
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hord_all : ∀ γ, γ ∈ H → Ord (app r γ) ∧ app r γ ∈ H := by
    intro γ hγ
    have hγM : γ ∈ vRank H := ord_mem_vRank oH hγ
    have hrγM : app r γ ∈ vRank H := er.1.app hγM
    have ho : Ord (app r γ) := (UP.emb1 (UP.ord isVM_tr171 .last) hMH hMH er.toElemEmb hγM).mp (oH.mem hγ)
    have hnotSelf : ∀ α : V, Ord α → α ∉ vRank α := by
      intro α oα hmem
      have hall : ∀ ξ, ξ ∈ succ α → ξ ∉ vRank ξ := by
        refine oα.succ.induction (fun ξ => ξ ∉ vRank ξ) (by definable) fun δ hδ ih hδv => ?_
        have oδ : Ord δ := oα.succ.mem hδ
        obtain ⟨ζ, hζ, hsub⟩ := (mem_vRank_iff oδ).mp hδv
        exact ih ζ hζ (hsub ζ hζ)
      exact hall α (self_mem_succ α) hmem
    have hrγH : app r γ ∈ H := by
      rcases ho.trichotomy oH with hlt | heq | hgt
      · exact hlt
      · exact (hnotSelf H oH (heq ▸ hrγM)).elim
      · exact (hnotSelf (app r γ) ho (vRank_mono_mem ho hgt _ hrγM)).elim
    exact ⟨ho, hrγH⟩
  have hle : ∀ γ, γ ∈ H → γ ⊆ app r γ := by
    refine oH.induction (fun γ => γ ⊆ app r γ) (by definable) fun δ hδ ih => ?_
    intro x hx
    have hxH : x ∈ H := oH.mem_trans hδ hx
    have hsub_x : x ⊆ app r x := ih x hx
    have hlt_x : app r x ∈ app r δ :=
      (er.toElemEmb.preserves (ord_mem_vRank oH hxH) (ord_mem_vRank oH hδ)).mp hx
    have ox : Ord x := oH.mem hxH
    have orx : Ord (app r x) := (hord_all x hxH).1
    have orδ : Ord (app r δ) := (hord_all δ hδ).1
    rcases (ox.subset_iff orx).mp hsub_x with hlt | heq
    · exact orδ.mem_trans hlt_x hlt
    · rwa [heq]
  have oβ : Ord β := oH.mem hβH
  have orβ : Ord (app r β) := (hord_all β hβH).1
  rcases (oβ.subset_iff orβ).mp (hle β hβH) with hlt | heq
  · exact hlt
  · exact (hne heq.symm).elim

theorem UP.isSatRelM {Γ : Ctx V} {om X Fml Env S : V → Γ.I → V}
    (dom : UT IsVModel Γ om) (dX : UT IsVModel Γ X)
    (dFml : UT IsVModel Γ Fml) (dEnv : UT IsVModel Γ Env) (dS : UT IsVModel Γ S) :
    UP IsVModel Γ (fun M i => IsSatRelM M (om M i) (X M i) (Fml M i) (Env M i) (S M i)) := by
  have dSub : UP IsVModel Γ (fun M i =>
      ∀ z, z ∈ S M i → ∃ φ, φ ∈ Fml M i ∧ ∃ s, s ∈ Env M i ∧ z = op φ s) :=
    UP.ball isVM_tr171 dS
      (UP.bex isVM_tr171 dFml.old
        (UP.bex isVM_tr171 dEnv.old.old (UP.isOp isVM_tr171 UT.last.old .last UT.last.old.old)))
  have d01 : UP IsVModel Γ (fun M i =>
      ∃ t0, t0 ∈ M ∧ IsTag0M t0 ∧
      ∃ t1, t1 ∈ M ∧ IsTag1M M t1 ∧
      ∀ a, a ∈ om M i → ∀ b, b ∈ om M i → ∀ s, s ∈ Env M i →
        (∃ p, p ∈ M ∧ p = op a b ∧ ∃ φ, φ ∈ M ∧ φ = op t0 p ∧
          ∃ u, u ∈ M ∧ op a u ∈ s ∧ ∃ v, v ∈ M ∧ op b v ∈ s ∧
          ((∃ z, z ∈ M ∧ z = op φ s ∧ z ∈ S M i) ↔ u = v)) ∧
        (∃ p, p ∈ M ∧ p = op a b ∧ ∃ φ, φ ∈ M ∧ φ = op t1 p ∧
          ∃ u, u ∈ M ∧ op a u ∈ s ∧ ∃ v, v ∈ M ∧ op b v ∈ s ∧
          ((∃ z, z ∈ M ∧ z = op φ s ∧ z ∈ S M i) ↔ u ∈ v))) :=
    .ex (.and (UP.isTag0M .last)
      (.ex (.and (UP.isTag1M .last)
        (UP.ball isVM_tr171 dom.old.old
          (UP.ball isVM_tr171 dom.old.old.old
            (UP.ball isVM_tr171 dEnv.old.old.old.old
              (.and
                (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old UT.last.old.old .last)
                  (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old.old.old.old UT.last.old .last)
                    (.ex (.and (UP.opMem isVM_tr171 UT.last.old.old.old.old.old .last UT.last.old.old.old)
                      (.ex (.and (UP.opMem isVM_tr171 UT.last.old.old.old.old.old .last UT.last.old.old.old.old)
                        (.iff (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old UT.last.old.old.old.old.old .last)
                                         (.mem .last dS.old.old.old.old.old.old.old.old.old.old)))
                              (.eq UT.last.old .last))))))))))
                (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old UT.last.old.old .last)
                  (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old.old.old UT.last.old .last)
                    (.ex (.and (UP.opMem isVM_tr171 UT.last.old.old.old.old.old .last UT.last.old.old.old)
                      (.ex (.and (UP.opMem isVM_tr171 UT.last.old.old.old.old.old .last UT.last.old.old.old.old)
                        (.iff (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old UT.last.old.old.old.old.old .last)
                                         (.mem .last dS.old.old.old.old.old.old.old.old.old.old)))
                              (.mem UT.last.old .last)))))))))))))))))
  have d2 : UP IsVModel Γ (fun M i =>
      ∃ t2, t2 ∈ M ∧ IsTag2M M t2 ∧
      ∀ φ, φ ∈ Fml M i → ∀ s, s ∈ Env M i →
        ∃ ψ, ψ ∈ M ∧ ψ = op t2 φ ∧
        ((∃ z, z ∈ M ∧ z = op ψ s ∧ z ∈ S M i) ↔ ¬∃ w, w ∈ M ∧ w = op φ s ∧ w ∈ S M i)) :=
    .ex (.and (UP.isTag2M .last)
      (UP.ball isVM_tr171 dFml.old
        (UP.ball isVM_tr171 dEnv.old.old
          (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old UT.last.old.old .last)
            (.iff (.ex (.and (UP.isOp isVM_tr171 UT.last.old UT.last.old.old .last)
                             (.mem .last dS.old.old.old.old.old)))
                  (.neg (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old UT.last.old.old .last)
                                   (.mem .last dS.old.old.old.old.old))))))))))
  have d3 : UP IsVModel Γ (fun M i =>
      ∃ t3, t3 ∈ M ∧ IsTag3M M t3 ∧
      ∀ φ, φ ∈ Fml M i → ∀ ψ, ψ ∈ Fml M i → ∀ s, s ∈ Env M i →
        ∃ p, p ∈ M ∧ p = op φ ψ ∧ ∃ χ, χ ∈ M ∧ χ = op t3 p ∧
        ((∃ z, z ∈ M ∧ z = op χ s ∧ z ∈ S M i) ↔
          (∃ w, w ∈ M ∧ w = op φ s ∧ w ∈ S M i) ∧ (∃ w, w ∈ M ∧ w = op ψ s ∧ w ∈ S M i))) :=
    .ex (.and (UP.isTag3M .last)
      (UP.ball isVM_tr171 dFml.old
        (UP.ball isVM_tr171 dFml.old.old
          (UP.ball isVM_tr171 dEnv.old.old.old
            (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old UT.last.old.old .last)
              (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old.old.old UT.last.old .last)
                (.iff (.ex (.and (UP.isOp isVM_tr171 UT.last.old UT.last.old.old.old .last)
                                 (.mem .last dS.old.old.old.old.old.old.old)))
                      (.and (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old.old.old UT.last.old.old.old .last)
                                       (.mem .last dS.old.old.old.old.old.old.old)))
                            (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old.old UT.last.old.old.old .last)
                                       (.mem .last dS.old.old.old.old.old.old.old)))))))))))))
  have d4 : UP IsVModel Γ (fun M i =>
      ∃ t4, t4 ∈ M ∧ IsTag4M M t4 ∧
      ∀ a, a ∈ om M i → ∀ φ, φ ∈ Fml M i → ∀ s, s ∈ Env M i →
        ∃ p, p ∈ M ∧ p = op a φ ∧ ∃ χ, χ ∈ M ∧ χ = op t4 p ∧
        ((∃ z, z ∈ M ∧ z = op χ s ∧ z ∈ S M i) ↔
          ∀ x, x ∈ X M i → ∃ s', s' ∈ Env M i ∧ IsEnvUpdM M (om M i) s s' a x ∧
            ∃ w, w ∈ M ∧ w = op φ s' ∧ w ∈ S M i)) :=
    .ex (.and (UP.isTag4M .last)
      (UP.ball isVM_tr171 dom.old
        (UP.ball isVM_tr171 dFml.old.old
          (UP.ball isVM_tr171 dEnv.old.old.old
            (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old UT.last.old.old .last)
              (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old.old.old UT.last.old .last)
                (.iff (.ex (.and (UP.isOp isVM_tr171 UT.last.old UT.last.old.old.old .last)
                                 (.mem .last dS.old.old.old.old.old.old.old)))
                      (UP.ball isVM_tr171 dX.old.old.old.old.old.old
                        (UP.bex isVM_tr171 dEnv.old.old.old.old.old.old.old
                          (.and (UP.isEnvUpdM dom.old.old.old.old.old.old.old.old
                                  UT.last.old.old.old.old .last
                                  UT.last.old.old.old.old.old.old UT.last.old)
                                (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old.old.old.old UT.last.old .last)
                                           (.mem .last dS.old.old.old.old.old.old.old.old.old)))))))))))))))
  exact .and dSub (.and d01 (.and d2 (.and d3 d4)))

theorem UP.isCompM {Γ : Ctx V} {j s s' : V → Γ.I → V}
    (dj : UT IsVModel Γ j) (ds : UT IsVModel Γ s) (ds' : UT IsVModel Γ s') :
    UP IsVModel Γ (fun M i => IsCompM M (j M i) (s M i) (s' M i)) :=
  .and
    (UP.ball isVM_tr171 ds'
      (.ex (.ex (.and (UP.isOp isVM_tr171 UT.last.old .last UT.last.old.old)
        (.ex (.and (UP.opMem isVM_tr171 UT.last.old.old .last ds.old.old.old.old)
                   (UP.opMem isVM_tr171 .last UT.last.old dj.old.old.old.old)))))))
    (UP.ball isVM_tr171 ds
      (.ex (.ex (.and (UP.isOp isVM_tr171 UT.last.old .last UT.last.old.old)
        (.ex (.and (UP.opMem isVM_tr171 UT.last.old .last dj.old.old.old.old)
                   (UP.opMem isVM_tr171 UT.last.old.old .last ds'.old.old.old.old)))))))

theorem UP.isIntElemRelM {Γ : Ctx V} {X j : V → Γ.I → V}
    (dX : UT IsVModel Γ X) (dj : UT IsVModel Γ j) :
    UP IsVModel Γ (fun M i => IsIntElemRelM M (X M i) (j M i)) :=
  .and (UP.isFunM dj dX dX)
    (.ex (.and (UP.isOmega isVM_tr171 .last)
      (.ex (.and (UP.isFmlSetM UT.last.old .last)
        (.ex (.and (UP.isFuncsRel isVM_tr171 UT.last.old.old dX.old.old.old .last)
          (.ex (.and (UP.isSatRelM UT.last.old.old.old dX.old.old.old.old UT.last.old.old UT.last.old .last)
            (UP.ball isVM_tr171 UT.last.old.old
              (UP.ball isVM_tr171 UT.last.old.old
                (UP.bex isVM_tr171 UT.last.old.old.old
                  (.and (UP.isCompM dj.old.old.old.old.old.old.old UT.last.old .last)
                    (.iff (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old UT.last.old.old .last)
                                     (.mem .last UT.last.old.old.old.old)))
                          (.ex (.and (UP.isOp isVM_tr171 UT.last.old.old.old UT.last.old .last)
                                     (.mem .last UT.last.old.old.old.old))))))))))))))))

theorem isCompM_iff {M X j s s' : V} (hM : IsVModel M)
    (hX_sub : X ⊆ M) (hj : IsFun j X X)
    (hs : IsFun s (omega V) X) (hs' : IsFun s' (omega V) X) :
    IsCompM M j s s' ↔ s' = funComp j s := by
  have hom_sub : ∀ k, k ∈ omega V → k ∈ M := fun _ h => isVModel_omega_mem hM h
  have hfc : IsFun (funComp j s) (omega V) X := funComp_isFun hj hs
  constructor
  · rintro ⟨h1, _⟩
    refine IsFun.ext hs' hfc fun k hk => ?_
    have hz : op k (app s' k) ∈ s' := hs'.op_mem.mpr ⟨hk, rfl⟩
    obtain ⟨k', _, y', _, hop, x', _, hkx, hxy⟩ := h1 _ hz
    have hke : k = k' := (op_inj hop).1
    have hye : app s' k = y' := (op_inj hop).2
    subst hke; subst hye
    have hxe : x' = app s k := (hs.op_mem.mp hkx).2
    subst hxe
    have hje : app s' k = app j (app s k) := (hj.op_mem.mp hxy).2
    exact hje.trans (app_funComp hk).symm
  · rintro rfl
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := hfc.mem.mp hz
      have hkx : op k (app s k) ∈ s := hs.op_mem.mpr ⟨hk, rfl⟩
      have hxy : op (app s k) (app j (app s k)) ∈ j := hj.op_mem.mpr ⟨hs.app hk, rfl⟩
      exact ⟨k, hom_sub k hk, app (funComp j s) k,
        by rw [app_funComp hk]; exact hX_sub _ (hj.app (hs.app hk)),
        rfl, app s k, hX_sub _ (hs.app hk), hkx, by rw [app_funComp hk]; exact hxy⟩
    · obtain ⟨k, hk, rfl⟩ := hs.mem.mp hz
      exact ⟨k, hom_sub k hk, app s k, hX_sub _ (hs.app hk), rfl,
        app j (app s k), hX_sub _ (hj.app (hs.app hk)),
        hj.op_mem.mpr ⟨hs.app hk, rfl⟩,
        hfc.op_mem.mpr ⟨hk, (app_funComp hk).symm⟩⟩

theorem isIntElemRelM_iff {H κ j : V} (cκ : ClosedRank κ) (cH : ClosedRank H) (hκH : κ ∈ H) :
    IsIntElemRelM (vRank H) (vRank κ) j ↔ IsIntElem (vRank κ) j := by
  have oκ : Ord κ := cκ.ord
  have oH : Ord H := cH.ord
  have hM : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hMtr : TransSet (vRank H) := trans_vRank oH
  have hVκ_H : vRank κ ∈ vRank H := vRank_mem_vRank oH hκH
  have hX_sub : vRank κ ⊆ vRank H := fun _ hx => hMtr _ hVκ_H _ hx
  have hsκ_H : succ κ ∈ H := cH.limit κ hκH
  have hs2κ_H : succ (succ κ) ∈ H := cH.limit (succ κ) hsκ_H
  have hs3κ_H : succ (succ (succ κ)) ∈ H := cH.limit (succ (succ κ)) hs2κ_H
  have hs4κ_H : succ (succ (succ (succ κ))) ∈ H := cH.limit (succ (succ (succ κ))) hs3κ_H
  have hωH : omega V ∈ H := cH.omega_mem
  have hpair_op : ∀ x, x ∈ vRank H → ∀ y, y ∈ vRank H → op x y ∈ vRank H :=
    fun _ hx _ hy => vRank_limit_op oH hωH cH.limit hx hy
  have hfml_sub_Vκ : (fmlSet : V) ⊆ vRank κ := fun f hf =>
    vRank_mono_mem oκ cκ.omega_mem f (fmlSet_sub_vRank_omega f hf)
  have hfml_sub : (fmlSet : V) ⊆ vRank H := fun f hf => hX_sub f (hfml_sub_Vκ f hf)
  have hfml_M : (fmlSet : V) ∈ vRank H :=
    vRank_mono_mem oH hsκ_H fmlSet ((mem_vRank_succ_iff oκ).mpr hfml_sub_Vκ)
  have hEnv_sub_Vsκ : funcs (omega V) (vRank κ) ⊆ vRank (succ κ) := fun s hs => by
    have hsf := mem_funcs.mp hs
    exact (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨k, hk, rfl⟩ := hsf.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit
        (ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem hk)) (hsf.app hk)
  have hEnv_sub : funcs (omega V) (vRank κ) ⊆ vRank H := fun s hs =>
    vRank_mono_mem oH hsκ_H s (hEnv_sub_Vsκ s hs)
  have hEnv_M : funcs (omega V) (vRank κ) ∈ vRank H :=
    vRank_mono_mem oH hs2κ_H _ ((mem_vRank_succ_iff oκ.succ).mpr hEnv_sub_Vsκ)
  have hpair_mem : ∀ {a b R : V}, a ∈ vRank H → b ∈ vRank H →
      ((∃ z, z ∈ vRank H ∧ z = op a b ∧ z ∈ R) ↔ op a b ∈ R) := fun {a b _} ha hb =>
    ⟨fun ⟨_, _, heq, hr⟩ => heq ▸ hr, fun hr => ⟨op a b, hpair_op a ha b hb, rfl, hr⟩⟩
  have hVω_sub : vRank (omega V) ⊆ vRank H := fun x hx => vRank_mono_mem oH hωH x hx
  constructor
  · rintro ⟨hfunM, om, _, rfl, Fml, _, hFmlM, Env, hEnvIn, hEnvRel, S, _, hSatM, hpres⟩
    have hj : IsFun j (vRank κ) (vRank κ) := isFun_of_isFunM171 hfunM
    have hFml_eq : Fml = fmlSet := (isFmlSetM_iff hM hVω_sub hfml_M).mp hFmlM
    subst hFml_eq
    have hEnv_eq : Env = funcs (omega V) (vRank κ) :=
      (isFuncsRel_iff hM.trans hEnvIn hEnv_sub).mp hEnvRel
    subst hEnv_eq
    have hSat : IsSatRel (vRank κ) S :=
      (isSatRelM_iff hM hVω_sub hVκ_H hEnv_sub hpair_op hfml_sub).mp hSatM
    refine ⟨hj, S, hSat, fun φ hφ s hs => ?_⟩
    obtain ⟨s', hs', hcomp, hiff⟩ := hpres φ hφ s hs
    have hs'_eq : s' = funComp j s :=
      (isCompM_iff hM hX_sub hj (mem_funcs.mp hs) (mem_funcs.mp hs')).mp hcomp
    subst hs'_eq
    have h1 := hpair_mem (R := S) (hfml_sub φ hφ) (hEnv_sub s hs)
    have h2 := hpair_mem (R := S) (hfml_sub φ hφ) (hEnv_sub _ hs')
    exact h1.symm.trans (hiff.trans h2)
  · rintro ⟨hj, S, hSat, hpres⟩
    have hS_M : S ∈ vRank H := by
      have hS_sub : S ⊆ vRank (succ (succ (succ κ))) := fun z hz => by
        obtain ⟨φ, hφ, s, hs, rfl⟩ := hSat.1 z hz
        have hup1 : up φ φ ∈ vRank (succ (succ κ)) := by
          have hφ1 : φ ∈ vRank (succ κ) :=
            vRank_mono_mem oκ.succ (self_mem_succ κ) φ (hfml_sub_Vκ φ hφ)
          exact (mem_vRank_succ_iff oκ.succ).mpr fun w hw => by
            rcases mem_up.mp hw with rfl | rfl <;> exact hφ1
        have hup2 : up φ s ∈ vRank (succ (succ κ)) :=
          (mem_vRank_succ_iff oκ.succ).mpr fun w hw => by
            rcases mem_up.mp hw with hw | hw
            · rw [hw]; exact vRank_mono_mem oκ.succ (self_mem_succ κ) φ (hfml_sub_Vκ φ hφ)
            · rw [hw]; exact hEnv_sub_Vsκ s hs
        exact (mem_vRank_succ_iff oκ.succ.succ).mpr fun w hw => by
          rcases mem_up.mp hw with rfl | rfl
          · exact hup1
          · exact hup2
      exact vRank_mono_mem oH hs4κ_H S ((mem_vRank_succ_iff oκ.succ.succ.succ).mpr hS_sub)
    refine ⟨isFunM_of_isFun171 hj,
      omega V, ord_mem_vRank oH hωH, rfl,
      fmlSet, hfml_M, (isFmlSetM_iff hM hVω_sub hfml_M).mpr rfl,
      funcs (omega V) (vRank κ), hEnv_M, (isFuncsRel_iff hM.trans hEnv_M hEnv_sub).mpr rfl,
      S, hS_M, (isSatRelM_iff hM hVω_sub hVκ_H hEnv_sub hpair_op hfml_sub).mpr hSat,
      fun φ hφ s hs => ?_⟩
    have hfc : IsFun (funComp j s) (omega V) (vRank κ) := funComp_isFun hj (mem_funcs.mp hs)
    have hfc_mem : funComp j s ∈ funcs (omega V) (vRank κ) := mem_funcs.mpr hfc
    refine ⟨funComp j s, hfc_mem,
      (isCompM_iff hM hX_sub hj (mem_funcs.mp hs) hfc).mpr rfl, ?_⟩
    have h1 := hpair_mem (R := S) (hfml_sub φ hφ) (hEnv_sub s hs)
    have h2 := hpair_mem (R := S) (hfml_sub φ hφ) (hEnv_sub _ hfc_mem)
    exact h1.trans ((hpres φ hφ s hs).trans h2.symm)

/-- **Pushforward of Full `Elementary (vRank κ) q` Across Any 1-Extendible Witness**:
    For any 1-extendible witness `(κ, H, p)` and any `eq : Elementary (vRank κ) q`,
    `app p q` is a genuine full `Elementary (vRank H) (app p q)`. -/
theorem oneExtendible_push_elementary {κ H p q : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) :
    Elementary (vRank H) (app p q) := by
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hHM : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
  have hvκM : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hqM : q ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨x, hx, rfl⟩ := eq.1.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hx (eq.1.app hx)
  have hp_vκ : app p (vRank κ) = vRank H := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH ep hκM hvκM).mp
      ((isVRankM_iff hMκ oκ hκM hvκM).mpr rfl)
    rw [hpκ] at h1
    exact (isVRankM_iff hMH oH hHM (ep.1.app hvκM)).mp h1
  have hr_fun : IsFun (app p q) (vRank H) (vRank H) := by
    have h1 := (UP.emb3 (p := fun _ f a b => IsFun f a b)
      (UP.isFun isVM_tr171 UT.last.old.old UT.last.old .last)
      hMκ hMH ep hqM hvκM hvκM).mp eq.1
    rwa [hp_vκ] at h1
  have hpres_all : ∀ (k : Nat) (φ : Formula (AddVars k Empty)),
      PreservesFormula k φ (vRank H) (vRank H) (app p q) := by
    intro k φ
    have hsrc : PreservesFormula k φ (vRank κ) (vRank κ) q :=
      (elemEmb_iff_isFun_and_preservesFormula.mp eq.toElemEmb).2 k φ
    have h1 := (UP.emb3 (UP.preservesFormula k φ UT.last.old.old UT.last.old .last)
      hMκ hMH ep hvκM hvκM hqM).mp hsrc
    rwa [hp_vκ] at h1
  exact elemEmb_iff_isFun_and_preservesFormula.mpr ⟨hr_fun, hpres_all⟩

private theorem elem_app_eq_of_mem_vRank {κ H p q x : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (hx : x ∈ vRank κ) :
    app (app p q) x = app q x := by
  obtain ⟨_, _, hfixV, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hqM : q ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨u, hu, rfl⟩ := eq.1.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (eq.1.app hu)
  have hxM : x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) x hx
  have hqxV : app q x ∈ vRank κ := eq.1.app hx
  have hqxM : app q x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) _ hqxV
  have hop := (UP.emb3 (p := fun _ x y f => op x y ∈ f)
    (UP.opMem isVM_tr171 UT.last.old.old UT.last.old .last)
    hMκ hMH ep hxM hqxM hqM).mp (eq.1.op_mem.mpr ⟨hx, rfl⟩)
  rw [hfixV x hx, hfixV (app q x) hqxV] at hop
  have hr := oneExtendible_push_elementary oκ oH ep cp eq
  exact ((hr.1.op_mem.mp hop).2).symm

/-- **Unconditional Pure-`ZF` Theorem A (`oneExtendible_least_intI3_crit_stretches_kappa`)**:
    With **ZERO** `UA`, **ZERO** `AC`, **ZERO** `DC`, and **ZERO** extra hypotheses:
    for ANY 1-extendible witness `(κ, H, p)` and ANY internal elementary embedding
    `q₀` on `V_κ` (`IsIntElem (vRank κ) q₀`) moving the least ordinal `c_min ∈ κ` movable
    by any `IsIntElem (vRank κ) q`, pushing `q₀` across `p` **MUST STRETCH `κ`**:
    `app (app p q₀) κ ≠ κ` and `movedSet q₀ κ ∈ trace p κ κ`! -/
theorem oneExtendible_least_intI3_crit_stretches_kappa {κ H p q₀ c_min : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq₀ : IsIntElem (vRank κ) q₀)
    (hcκ : c_min ∈ κ) (hmov : app q₀ c_min ≠ c_min)
    (hleast : ∀ y, y ∈ c_min → ∀ q, IsIntElem (vRank κ) q → app q y = y) :
    app (app p q₀) κ ≠ κ ∧ movedSet q₀ κ ∈ trace p κ κ := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have h0κ : (∅ : V) ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem empty_mem_omega)
  have eq₀ : Elementary (vRank κ) q₀ := hq₀.toElementary h0κ
  have er₀ : Elementary (vRank H) (app p q₀) := oneExtendible_push_elementary oκ oH ep cp eq₀
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hcM : c_min ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hκH hcκ)
  have hne_κ : app (app p q₀) κ ≠ κ := by
    intro hfixκ
    let PMov : V → V → V → Prop := fun M a x =>
      ∃ Va, Va ∈ M ∧ IsVRankM M a Va ∧
      ∃ q, q ∈ M ∧ IsIntElemRelM M Va q ∧
      ∃ y, y ∈ M ∧ op x y ∈ q ∧ y ≠ x
    have dPMov_gen : ∀ {Γ : Ctx V} {a x : V → Γ.I → V},
        UT IsVModel Γ a → UT IsVModel Γ x →
        UP IsVModel Γ (fun M i => PMov M (a M i) (x M i)) := fun da dx =>
      .ex (.and (UP.isVRankM da.old .last)
        (.ex (.and (UP.isIntElemRelM UT.last.old .last)
          (.ex (.and (UP.opMem isVM_tr171 dx.old.old.old .last UT.last.old)
                     (.neg (.eq .last dx.old.old.old)))))))
    let PLeast : V → V → V → Prop := fun M a x =>
      x ∈ a ∧ PMov M a x ∧ ∀ y, y ∈ x → ¬ PMov M a y
    have dPLeast : UP IsVModel (Ctx.nil V).more.more (fun M i => PLeast M i.1.2 i.2) :=
      .and (.mem .last UT.last.old)
        (.and (dPMov_gen UT.last.old .last)
          (UP.ball isVM_tr171 .last (.neg (dPMov_gen UT.last.old.old .last))))
    have hPMov_iff : ∀ x, x ∈ κ → (PMov (vRank H) κ x ↔ ∃ q, IsIntElem (vRank κ) q ∧ app q x ≠ x) := by
      intro x hx
      constructor
      · rintro ⟨Va, hVaM, hVa, q, _, hqM, y, _, hxy, hyne⟩
        have hVa_eq : Va = vRank κ := (isVRankM_iff hMH oκ hκM hVaM).mp hVa
        subst hVa_eq
        have hq : IsIntElem (vRank κ) q := (isIntElemRelM_iff cκ cH hκH).mp hqM
        have hy_eq : y = app q x := (hq.1.op_mem.mp hxy).2
        exact ⟨q, hq, hy_eq ▸ hyne⟩
      · rintro ⟨q, hq, hqne⟩
        have hq_H : q ∈ vRank H :=
          vRank_mono_mem oH (cH.limit κ hκH) q ((mem_vRank_succ_iff oκ).mpr fun z hz => by
            obtain ⟨u, hu, rfl⟩ := hq.1.mem.mp hz
            exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (hq.1.app hu))
        have hxV : x ∈ vRank κ := ord_mem_vRank oκ hx
        exact ⟨vRank κ, vRank_mem_vRank oH hκH, (isVRankM_iff hMH oκ hκM (vRank_mem_vRank oH hκH)).mpr rfl,
          q, hq_H, (isIntElemRelM_iff cκ cH hκH).mpr hq,
          app q x, (trans_vRank oH) _ (vRank_mem_vRank oH hκH) _ (hq.1.app hxV),
          hq.1.op_mem.mpr ⟨hxV, rfl⟩, hqne⟩
    have hsrc : PLeast (vRank H) κ c_min := by
      refine ⟨hcκ, (hPMov_iff c_min hcκ).mpr ⟨q₀, hq₀, hmov⟩, fun y hy hpy => ?_⟩
      obtain ⟨q, hq, hqne⟩ := (hPMov_iff y (oκ.mem_trans hcκ hy)).mp hpy
      exact hqne (hleast y hy q hq)
    have himg : PLeast (vRank H) κ (app (app p q₀) c_min) := by
      have h := (UP.emb2 dPLeast hMH hMH er₀.toElemEmb hκM hcM).mp hsrc
      rwa [hfixκ] at h
    have hrc_eq : app (app p q₀) c_min = c_min := by
      have oc : Ord c_min := oκ.mem hcκ
      have orc : Ord (app (app p q₀) c_min) := oκ.mem himg.1
      rcases oc.trichotomy orc with hlt | heq | hgt
      · exact (himg.2.2 c_min hlt hsrc.2.1).elim
      · exact heq.symm
      · exact (hsrc.2.2 _ hgt himg.2.1).elim
    have hagree : app (app p q₀) c_min = app q₀ c_min :=
      elem_app_eq_of_mem_vRank oκ oH ep cp eq₀ (ord_mem_vRank oκ hcκ)
    exact hmov (hagree.symm.trans hrc_eq)
  refine ⟨hne_κ, ?_⟩
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMHs : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκMs : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hHMs : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
  have hq₀M : q₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨u, hu, rfl⟩ := eq₀.1.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (eq₀.1.app hu)
  have hmvM : movedSet q₀ κ ∈ vRank (succ κ) :=
    (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (movedSet_sub q₀ κ z hz)
  have hp_moved : app p (movedSet q₀ κ) = movedSet (app p q₀) H := by
    have h1 := (UP.emb3 (UP.isMovedSetM UT.last.old.old UT.last.old .last)
      hMκ hMHs ep hq₀M hκMs hmvM).mp
      ((isMovedSetM_iff hMκ hq₀M hκMs hmvM eq₀.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl)
    rw [hpκ] at h1
    exact (isMovedSetM_iff hMHs (ep.1.app hq₀M) hHMs (ep.1.app hmvM) er₀.1
      (fun _ h => ord_mem_vRank oH h)).mp h1
  refine mem_trace.mpr ⟨movedSet_sub q₀ κ, ?_⟩
  rw [hp_moved]
  exact mem_movedSet.mpr ⟨hκH, elem_ord_lt_of_ne171 cH er₀ hκH hne_κ⟩

/-- **Unconditional Pure-`ZF` Theorem B (`no_1extendible_minRankTrace_intElem_movedSet_in_ideal`)**:
    With **ZERO** `hno_ideal` shortcut, **ZERO** `AC`, and **ZERO** `DC`:
    for ANY 1-extendible witness `(κ, H, p)` whose trace achieves minimal cobounded Ketonen rank
    (`trace p κ κ ∈ minKetonenFiber κ`), **NO** nontrivial internal elementary embedding `q` on `V_κ`
    (`IsIntElem (vRank κ) q`, `∃ x ∈ κ, app q x ≠ x`) can satisfy `movedSet q κ ∈ canonicalKetonenIdeal κ`
    (`⊢ False`)! -/
theorem no_1extendible_minRankTrace_intElem_movedSet_in_ideal {κ H p q x : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (htr_min : trace p κ κ ∈ minKetonenFiber κ)
    (hq : IsIntElem (vRank κ) q) (hxκ : x ∈ κ) (hmov : app q x ≠ x)
    (hideal : movedSet q κ ∈ canonicalKetonenIdeal κ) :
    False := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hFM : canonicalKetonenFilter κ ∈ vRank H :=
    vRank_mono_mem oH (cH.limit (succ κ) (cH.limit κ hκH)) _
      (canonicalKetonenFilter_mem_vRank_succ_succ oκ).1
  let X_id : V := sep κ (fun y => ∃ t, t ∈ vRank (succ κ) ∧ IsIntElem (vRank κ) t ∧
    diff κ (movedSet t κ) ∈ canonicalKetonenFilter κ ∧ app t y ≠ y)
  have dXid : D₁ (fun y => ∃ t, t ∈ vRank (succ κ) ∧ IsIntElem (vRank κ) t ∧
      diff κ (movedSet t κ) ∈ canonicalKetonenFilter κ ∧ app t y ≠ y) := by
    unfold IsIntElem IsSatRel funComp movedSet canonicalKetonenFilter minKetonenFiber
      minKetonenRank nonprincipalKW fmlSet envUpd; definable
  have hq_Vsκ : q ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨u, hu, rfl⟩ := hq.1.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (hq.1.app hu)
  have hX_ne : X_id ≠ ∅ := by
    intro h0
    have hm : x ∈ X_id := (mem_sep dXid).mpr ⟨hxκ, q, hq_Vsκ, hq, (mem_canonicalKetonenIdeal.mp hideal).2, hmov⟩
    rw [h0] at hm
    exact not_mem_empty _ hm
  have hX_sub : X_id ⊆ κ := fun _ h => ((mem_sep dXid).mp h).1
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := oκ.minimal hX_sub hX_ne
  obtain ⟨hx₀κ, q₀, _, hq₀, hdiffF, hmov₀⟩ := (mem_sep dXid).mp hx₀_mem
  have h0κ : (∅ : V) ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem empty_mem_omega)
  have eq₀ : Elementary (vRank κ) q₀ := hq₀.toElementary h0κ
  have er₀ : Elementary (vRank H) (app p q₀) := oneExtendible_push_elementary oκ oH ep cp eq₀
  -- Step 1: `diff κ (movedSet q₀ κ) ∈ F = ⋂ M_0(κ)` + `trace p κ κ ∈ M_0(κ)` forces `app (app p q₀) κ = κ`:
  have hdiff_tr : diff κ (movedSet q₀ κ) ∈ trace p κ κ :=
    (mem_canonicalKetonenFilter.mp hdiffF).2 (trace p κ κ) htr_min
  have hnot_mv_tr : movedSet q₀ κ ∉ trace p κ κ := by
    intro hmv_tr
    have hu : Ultra κ (trace p κ κ) := ultra_of_mem_KW (oneExtendible_trace_mem_KW oκ oH ep cp hκH)
    exact (hu.diff_iff (movedSet_sub q₀ κ)).mp hdiff_tr hmv_tr
  have hfixκ : app (app p q₀) κ = κ := by
    apply Classical.byContradiction; intro hne
    have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
    have hMHs : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
    have hκMs : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
    have hHMs : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
    have hq₀M : q₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨u, hu, rfl⟩ := eq₀.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (eq₀.1.app hu)
    have hmvM : movedSet q₀ κ ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (movedSet_sub q₀ κ z hz)
    have hp_moved : app p (movedSet q₀ κ) = movedSet (app p q₀) H := by
      have h1 := (UP.emb3 (UP.isMovedSetM UT.last.old.old UT.last.old .last)
        hMκ hMHs ep hq₀M hκMs hmvM).mp
        ((isMovedSetM_iff hMκ hq₀M hκMs hmvM eq₀.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl)
      rw [hpκ] at h1
      exact (isMovedSetM_iff hMHs (ep.1.app hq₀M) hHMs (ep.1.app hmvM) er₀.1
        (fun _ h => ord_mem_vRank oH h)).mp h1
    apply hnot_mv_tr
    refine mem_trace.mpr ⟨movedSet_sub q₀ κ, ?_⟩
    rw [hp_moved]
    exact mem_movedSet.mpr ⟨hκH, elem_ord_lt_of_ne171 cH er₀ hκH hne⟩
  -- Step 2: `closedRank_elem_fixes_canonicalKetonenFilter` gives `app (app p q₀) F = F`:
  have hfixF : app (app p q₀) (canonicalKetonenFilter κ) = canonicalKetonenFilter κ :=
    (closedRank_elem_fixes_canonicalKetonenFilter oκ oH ep cp er₀ hfixκ).2.2.2.2.2.1
  -- Step 3: `UP.emb3` preserves `PLeastId (vRank H) κ F x₀`, forcing `app (app p q₀) x₀ = x₀`:
  let PMovId : V → V → V → V → Prop := fun M a F x =>
    ∃ Va, Va ∈ M ∧ IsVRankM M a Va ∧
    ∃ t, t ∈ M ∧ IsIntElemRelM M Va t ∧
    ∃ mv, mv ∈ M ∧ IsMovedSetM M t a mv ∧
    ∃ df, df ∈ M ∧ df = diff a mv ∧ df ∈ F ∧
    ∃ y, y ∈ M ∧ op x y ∈ t ∧ y ≠ x
  have dPMovId_gen : ∀ {Γ : Ctx V} {a F x : V → Γ.I → V},
      UT IsVModel Γ a → UT IsVModel Γ F → UT IsVModel Γ x →
      UP IsVModel Γ (fun M i => PMovId M (a M i) (F M i) (x M i)) := fun da dF dx =>
    .ex (.and (UP.isVRankM da.old .last)
      (.ex (.and (UP.isIntElemRelM UT.last.old .last)
        (.ex (.and (UP.isMovedSetM UT.last.old da.old.old.old .last)
          (.ex (.and (UP.isDiff isVM_tr171 da.old.old.old.old UT.last.old .last)
            (.and (.mem .last dF.old.old.old.old)
              (.ex (.and (UP.opMem isVM_tr171 dx.old.old.old.old.old .last UT.last.old.old.old)
                         (.neg (.eq .last dx.old.old.old.old.old))))))))))))
  let PLeastId : V → V → V → V → Prop := fun M a F x =>
    x ∈ a ∧ PMovId M a F x ∧ ∀ y, y ∈ x → ¬ PMovId M a F y
  have dPLeastId : UP IsVModel (Ctx.nil V).more.more.more (fun M i => PLeastId M i.1.1.2 i.1.2 i.2) :=
    .and (.mem .last UT.last.old.old)
      (.and (dPMovId_gen UT.last.old.old UT.last.old .last)
        (UP.ball isVM_tr171 .last (.neg (dPMovId_gen UT.last.old.old.old UT.last.old.old .last))))
  have hPMovId_iff : ∀ y, y ∈ κ →
      (PMovId (vRank H) κ (canonicalKetonenFilter κ) y ↔ y ∈ X_id) := by
    intro y hy
    rw [mem_sep dXid]
    constructor
    · rintro ⟨Va, hVaM, hVa, t, htH, htM, mv, hmvH, hmvM, df, _, rfl, hdfF, z, _, hyz, hzne⟩
      have hVa_eq : Va = vRank κ := (isVRankM_iff hMH oκ hκM hVaM).mp hVa
      subst hVa_eq
      have ht : IsIntElem (vRank κ) t := (isIntElemRelM_iff cκ cH hκH).mp htM
      have hmv_eq : mv = movedSet t κ :=
        (isMovedSetM_iff hMH htH hκM hmvH ht.1 (fun _ h => ord_mem_vRank oκ h)).mp hmvM
      subst hmv_eq
      have hz_eq : z = app t y := (ht.1.op_mem.mp hyz).2
      have ht_Vsκ : t ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun w hw => by
        obtain ⟨u, hu, rfl⟩ := ht.1.mem.mp hw
        exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (ht.1.app hu)
      exact ⟨hy, t, ht_Vsκ, ht, hdfF, hz_eq ▸ hzne⟩
    · rintro ⟨_, t, ht_Vsκ, ht, hdfF, htne⟩
      have htH : t ∈ vRank H := vRank_mono_mem oH (cH.limit κ hκH) t ht_Vsκ
      have hmvH : movedSet t κ ∈ vRank H :=
        vRank_mono_mem oH (cH.limit κ hκH) _
          ((mem_vRank_succ_iff oκ).mpr fun w hw => ord_mem_vRank oκ (movedSet_sub t κ w hw))
      have hdfH : diff κ (movedSet t κ) ∈ vRank H :=
        vRank_mono_mem oH (cH.limit κ hκH) _
          ((mem_vRank_succ_iff oκ).mpr fun w hw => ord_mem_vRank oκ (mem_diff.mp hw).1)
      have hyV : y ∈ vRank κ := ord_mem_vRank oκ hy
      exact ⟨vRank κ, vRank_mem_vRank oH hκH, (isVRankM_iff hMH oκ hκM (vRank_mem_vRank oH hκH)).mpr rfl,
        t, htH, (isIntElemRelM_iff cκ cH hκH).mpr ht,
        movedSet t κ, hmvH,
        (isMovedSetM_iff hMH htH hκM hmvH ht.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl,
        diff κ (movedSet t κ), hdfH, rfl, hdfF,
        app t y, (trans_vRank oH) _ (vRank_mem_vRank oH hκH) _ (ht.1.app hyV),
        ht.1.op_mem.mpr ⟨hyV, rfl⟩, htne⟩
  have hsrc : PLeastId (vRank H) κ (canonicalKetonenFilter κ) x₀ := by
    refine ⟨hx₀κ, (hPMovId_iff x₀ hx₀κ).mpr hx₀_mem, fun y hy hpy => ?_⟩
    exact mem_not_self y (hx₀_min y ((hPMovId_iff y (oκ.mem_trans hx₀κ hy)).mp hpy) y hy)
  have hx₀M : x₀ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hκH hx₀κ)
  have himg : PLeastId (vRank H) κ (canonicalKetonenFilter κ) (app (app p q₀) x₀) := by
    have h := (UP.emb3 dPLeastId hMH hMH er₀.toElemEmb hκM hFM hx₀M).mp hsrc
    rwa [hfixκ, hfixF] at h
  have hrx₀_eq : app (app p q₀) x₀ = x₀ := by
    have ox₀ : Ord x₀ := oκ.mem hx₀κ
    have orx₀ : Ord (app (app p q₀) x₀) := oκ.mem himg.1
    rcases ox₀.trichotomy orx₀ with hlt | heq | hgt
    · exact (himg.2.2 x₀ hlt hsrc.2.1).elim
    · exact heq.symm
    · exact (hsrc.2.2 _ hgt himg.2.1).elim
  have hagree : app (app p q₀) x₀ = app q₀ x₀ :=
    elem_app_eq_of_mem_vRank oκ oH ep cp eq₀ (ord_mem_vRank oκ hx₀κ)
  exact hmov₀ (hagree.symm.trans hrx₀_eq)

/-- **Theorem C1 (`oneExtendible_dichotomy_forces_non_ua_of_not_ideal`)**:
    Pure `ZF` cliff: for any 1-extendible witness `(κ, H, p)` and any `I_3` embedding
    `q : Elementary (vRank κ) q` with `CriticalAt q c` (`c ∈ κ`), if no `selfLiftFixed κ q N`
    puts `movedSet _ κ` into `canonicalKetonenIdeal κ`, then the minimal-rank Ketonen fiber
    splits into at least two distinct ultrafilters (`∃ u₁ ≠ u₂ ∈ minKetonenFiber κ`). -/
theorem oneExtendible_dichotomy_forces_non_ua_of_not_ideal {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hno_ideal : ∀ N, N ∈ omega V → movedSet (selfLiftFixed κ q N) κ ∉ canonicalKetonenIdeal κ) :
    ∃ u₁ u₂, u₁ ∈ minKetonenFiber κ ∧ u₂ ∈ minKetonenFiber κ ∧ u₁ ≠ u₂ := by
  obtain ⟨M, hMω, hM⟩ :=
    oneExtendible_unconditional_selfLiftFixed_preserves_canonicalKetonenFilter_and_dichotomy
      oκ oH ep cp eq cqc hcκ
  obtain ⟨_, _, _, _, hdic⟩ := hM M hMω (fun _ h => h)
  rcases hdic with ⟨_, _, u₁, u₂, hu₁, hu₂, hne⟩ | hideal
  · exact ⟨u₁, u₂, hu₁, hu₂, hne⟩
  · exact (hno_ideal M hMω hideal).elim

/-- **Theorem C2 (`oneExtendible_dichotomy_refutes_singletonMinFiber_of_not_ideal`)**:
    Pure `ZF` `⊢ False` cliff: under the same hypotheses, `SingletonMinKetonenFiber κ → False`. -/
theorem oneExtendible_dichotomy_refutes_singletonMinFiber_of_not_ideal {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hno_ideal : ∀ N, N ∈ omega V → movedSet (selfLiftFixed κ q N) κ ∉ canonicalKetonenIdeal κ)
    (hsing : SingletonMinKetonenFiber κ) :
    False := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ :=
    oneExtendible_dichotomy_forces_non_ua_of_not_ideal oκ oH ep cp eq cqc hcκ hno_ideal
  exact hne (hsing u₁ u₂ hu₁ hu₂)

/-! ## Section 5: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.oneExtendible_push_elementary
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) q → Elementary (vRank H) (app p q) := by
  letI := m.modelsZF.interface
  intro κ H p q oκ oH ep cp eq
  exact _root_.Bk.oneExtendible_push_elementary oκ oH ep cp eq

theorem ModelsZFAxioms.oneExtendible_least_intI3_crit_stretches_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q₀ c_min : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q₀ → c_min ∈ κ → app q₀ c_min ≠ c_min →
      (∀ y, y ∈ c_min → ∀ q, IsIntElem (vRank κ) q → app q y = y) →
      app (app p q₀) κ ≠ κ ∧ movedSet q₀ κ ∈ trace p κ κ := by
  letI := m.modelsZF.interface
  intro κ H p q₀ c_min oκ oH ep cp hq₀ hcκ hmov hleast
  exact _root_.Bk.oneExtendible_least_intI3_crit_stretches_kappa oκ oH ep cp hq₀ hcκ hmov hleast

theorem ModelsZFAxioms.no_1extendible_minRankTrace_intElem_movedSet_in_ideal
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q x : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      trace p κ κ ∈ minKetonenFiber κ →
      IsIntElem (vRank κ) q → x ∈ κ → app q x ≠ x →
      movedSet q κ ∈ canonicalKetonenIdeal κ → False := by
  letI := m.modelsZF.interface
  intro κ H p q x oκ oH ep cp htr hq hx hmov hideal
  exact _root_.Bk.no_1extendible_minRankTrace_intElem_movedSet_in_ideal
    oκ oH ep cp htr hq hx hmov hideal

theorem ModelsZFAxioms.oneExtendible_dichotomy_forces_non_ua_of_not_ideal
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      (∀ N, N ∈ omega V → movedSet (selfLiftFixed κ q N) κ ∉ canonicalKetonenIdeal κ) →
      ∃ u₁ u₂, u₁ ∈ minKetonenFiber κ ∧ u₂ ∈ minKetonenFiber κ ∧ u₁ ≠ u₂ := by
  letI := m.modelsZF.interface
  intro κ H p q c oκ oH ep cp eq cqc hcκ hno
  exact _root_.Bk.oneExtendible_dichotomy_forces_non_ua_of_not_ideal oκ oH ep cp eq cqc hcκ hno

theorem ModelsZFAxioms.oneExtendible_dichotomy_refutes_singletonMinFiber_of_not_ideal
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      (∀ N, N ∈ omega V → movedSet (selfLiftFixed κ q N) κ ∉ canonicalKetonenIdeal κ) →
      SingletonMinKetonenFiber κ → False := by
  letI := m.modelsZF.interface
  intro κ H p q c oκ oH ep cp eq cqc hcκ hno hsing
  exact _root_.Bk.oneExtendible_dichotomy_refutes_singletonMinFiber_of_not_ideal
    oκ oH ep cp eq cqc hcκ hno hsing

end OneExtendibleMinKetonenUACliff
end
end Bk
