import OneExtendibleTargetRegularityAndCeiling

/-!
# End-to-End First-Order `ZF` Woodin/Solovay Flip-Set Partition $A_q \triangle q^+(A_q) = \mathrm{movedSet}(q, \kappa)$, Exact $2^{\omega^V}$ Real-Trace Collision Law, & Downward `RealColoringTR2` Refutation Cliff (`⊢ False`)

Built directly on top of `OneExtendibleTargetRegularityAndCeiling.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
launching **Wave 50 (`Gen-151`, `v2.46.0-gen151`)** as the **9th `extendible_cliff/` end-to-end
first-order `ZF` module** and closing the `LW-461`..`LW-463` set-theoretic abstraction boundary
**100% end-to-end across every first-order model of `ZF`** (**zero `AC`, zero `DC`**):

1. **`flipSet_fixed_in_both`, `flipSet_moved_flips`, & `flipSet_symDiff_eq_movedSet`
   (Exact Woodin/Solovay Flip-Set Symmetric-Difference Partition Across All of `κ`):**
   For any `cκ : ClosedRank κ` and `eq : Elementary (vRank κ) q`, the transfinite diagonal flip set
   `A_q := flipSet κ q ⊆ κ` and its full cofinal lift `q^+(A_q) := liftFun κ q A_q ⊆ κ` satisfy:
   - **Fixed-Point Double Inclusion (`Fix_κ(q) ⊆ A_q ∩ q^+(A_q)`):** every `x ∈ κ` with `app q x = x`
     lies in **both** `flipSet κ q` (via `app q (cap A_q x) ⊆ app q x = x`) and
     `liftFun κ q (flipSet κ q)` (witnessed at the successor stage `ξ = succ x ∈ κ`!),
   - **Moved-Point Flip:** every `x ∈ movedSet q κ` (`x ∈ app q x`) satisfies
     `x ∈ liftFun κ q (flipSet κ q) ↔ x ∉ flipSet κ q`,
   - **Exact Set Equality in `V`:**
     **`symDiff (flipSet κ q) (liftFun κ q (flipSet κ q)) = movedSet q κ`**!

2. **`ultra_symDiff_iff` & `oneExtendible_realTrace_flipSet_symDiff`
   (Ultrafilter `XOR` Homomorphism, Single-Pair $2^{\omega^V}$ Separation, & Prefix Horizon Push):**
   Every `Ultra a D` acts as an `XOR` homomorphism on subsets `A, B ⊆ a`
   (`symDiff A B ∈ D ↔ (A ∈ D ∧ B ∉ D) ∨ (B ∈ D ∧ A ∉ D)`). At any 1-extendible witness `(κ, H, p)`
   with `s := oneExtSeries κ p : ω^V → KW κ κ` and `realTrace s A := {n ∈ ω^V | A ∈ s(n)}`, every
   nontrivial `q : V_κ ≺ V_κ` (`CriticalAt q c`, `c ∈ κ`) satisfies:
   - **`symDiff (realTrace s (flipSet κ q)) (realTrace s (liftFun κ q (flipSet κ q))) = sep (omega V) (fun n => movedSet q κ ∈ app s n)`**,
   - **`realTrace s (flipSet κ q) ≠ realTrace s (liftFun κ q (flipSet κ q))`** (unconditional single-pair separation in $2^{\omega^V}$),
   - Under `PassPrefix κ s N q` (`N ∈ ω^V`), the two reals agree identically on all `n ∈ N`
     (`cap (realTrace s A_q) N = cap (realTrace s (q^+(A_q))) N`) and disagree at some `n ∈ ω^V`
     with `N ⊆ n`!

3. **`no_1extendible_single_flip_pair_invariance` & `no_1extendible_real_coloring_TR2`
   (Strictly Weaker Downward $2^{\omega^V}$-Coloring Refutation Cliffs `⊢ False`):**
   Refutes both `SingleFlipPairRealInvariance κ p` and `OneExtendible κ ∧ RealColoringTR2 κ`
   (`⊢ False` across all models `Bk.ModelsZFAxioms V` of `ZF`), testing only $2^{\omega^V}$-valued
   colorings `χ : P(κ) → P(ω^V)` at the single diagonal pair `(flipSet κ q, liftFun κ q (flipSet κ q))`!
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

private theorem isVM_tr_local (M : V) (h : IsVModel M) : TransSet M := h.trans

private theorem ElemEmb.v_cap_local {M N e x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hx : x ∈ M) (hy : y ∈ M) (hc : cap x y ∈ M) :
    app e (cap x y) = cap (app e x) (app e y) :=
  (UP.emb3 (p := fun _ a b c => c = cap a b)
    (UP.isCap isVM_tr_local UT.last.old.old UT.last.old .last) hM hN ee hx hy hc).mp rfl

/-! ## 1. Set-Theoretic Symmetric Difference, Diagonal `flipSet`, & $2^{\omega^V}$ `realTrace` -/

/-- Symmetric difference `A △ B := (A \ B) ∪ (B \ A)` in `V`. -/
def symDiff (A B : V) : V :=
  bin (diff A B) (diff B A)

theorem mem_symDiff {A B x : V} :
    x ∈ symDiff A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  unfold symDiff
  rw [mem_bin, mem_diff, mem_diff]

theorem symDiff_sub {a A B : V} (hA : A ⊆ a) (hB : B ⊆ a) :
    symDiff A B ⊆ a := by
  intro x hx
  rcases mem_symDiff.mp hx with ⟨hxA, _⟩ | ⟨hxB, _⟩
  · exact hA x hxA
  · exact hB x hxB

/-- Step functional for the Woodin/Solovay transfinite diagonal flip set `flipSet κ q`. -/
def flipDiagStep (q x g : V) : V :=
  ifSet (x ∈ app q (sep x (fun y => op y (succ ∅) ∈ g))) ∅ (succ ∅)

/-- Transfinite diagonal subset `A_q ⊆ κ` defined by `x ∈ A_q ↔ x ∉ q(A_q ∩ x)` for `x ∈ κ`. -/
def flipSet (κ q : V) : V :=
  sep κ (fun x => app (recGraph κ (fun u v => u ∈ v) (flipDiagStep q)) x = succ ∅)

/-- Real trace `χ_s(A) := {n ∈ ω^V | A ∈ s(n)} ∈ P(ω^V)` of `A` along an ultrafilter sequence `s`. -/
def realTrace (s A : V) : V :=
  sep (omega V) (fun n => A ∈ app s n)

theorem mem_realTrace {s A n : V} :
    n ∈ realTrace s A ↔ n ∈ omega V ∧ A ∈ app s n :=
  mem_sep (by definable)

theorem realTrace_sub_omega (s A : V) : realTrace s A ⊆ omega V :=
  fun _ hn => (mem_realTrace.mp hn).1

/-- First-order function graph `χ_s : P(κ) → P(ω^V)` mapping `A ↦ realTrace s A`. -/
def realColoringGraph (κ s : V) : V :=
  graph (pow κ) (fun A => realTrace s A)

theorem realColoringGraph_isFun (κ s : V) :
    IsFun (realColoringGraph κ s) (pow κ) (pow (omega V)) :=
  isFun_graph (by unfold realTrace; definable)
    fun A _ => mem_pow.mpr (realTrace_sub_omega s A)

theorem app_realColoringGraph {κ s A : V} (hA : A ∈ pow κ) :
    app (realColoringGraph κ s) A = realTrace s A :=
  app_graph (by unfold realTrace; definable) hA

/-- Single-flip-pair real invariance along `oneExtSeries κ p`:
    asserts existence of `q : V_κ ≺ V_κ` (`crit(q) < κ`) whose single diagonal pair
    `(A_q, q^+(A_q))` receives the same `2^{ω^V}` real under `oneExtSeries κ p`. -/
def SingleFlipPairRealInvariance (κ p : V) : Prop :=
  ∃ q c, Elementary (vRank κ) q ∧ CriticalAt q c ∧ c ∈ κ ∧
    realTrace (oneExtSeries κ p) (flipSet κ q) =
      realTrace (oneExtSeries κ p) (liftFun κ q (flipSet κ q))

/-- `2^{ω^V}`-real coloring restriction of `TR_2^-(κ)` (`RealColoringTR2 κ`),
    testing only `χ : P(κ) → P(ω^V)` at the single pair `(flipSet κ q, liftFun κ q (flipSet κ q))`
    rather than preserving an arbitrary subset `S ⊆ P(κ)` across all `A ∈ P(κ)`. -/
def RealColoringTR2 (κ : V) : Prop :=
  ∀ χ, IsFun χ (pow κ) (pow (omega V)) →
    ∃ q c, Elementary (vRank κ) q ∧ CriticalAt q c ∧ c ∈ κ ∧
      app χ (flipSet κ q) = app χ (liftFun κ q (flipSet κ q))

/-! ## 2. Exact Set-Level Woodin/Solovay Flip-Set Decomposition (`A_q △ q^+(A_q) = movedSet(q, κ)`) -/

theorem flipSet_sub (κ q : V) : flipSet κ q ⊆ κ :=
  fun _ hx => ((mem_sep (by unfold flipDiagStep; definable)).mp hx).1

/-- Diagonal recursion equation `x ∈ flipSet κ q ↔ x ∉ app q (cap (flipSet κ q) x)` for all `x ∈ κ`. -/
theorem flipSet_diag {κ q : V} (cκ : ClosedRank κ) :
    ∀ x, x ∈ κ → (x ∈ flipSet κ q ↔ x ∉ app q (cap (flipSet κ q) x)) := by
  have dstep : T₂ (flipDiagStep q) := by unfold flipDiagStep; definable
  let G := recGraph κ (fun u v => u ∈ v) (flipDiagStep q)
  have hA_mem : ∀ x, x ∈ flipSet κ q ↔ x ∈ κ ∧ app G x = succ ∅ :=
    fun _ => mem_sep (by unfold flipDiagStep; definable)
  have hG_rec : ∀ x, x ∈ κ → app G x = flipDiagStep q x G := fun x hx =>
    (mem_wfOn κ).rec_eq (by definable) dstep (fun y hy u v he => by
      have hsep : sep y (fun z => op z (succ ∅) ∈ u) = sep y (fun z => op z (succ ∅) ∈ v) := by
        apply ext; intro z; rw [mem_sep (by definable), mem_sep (by definable)]
        exact and_congr_right fun hzy => he z (cκ.ord.mem_trans hy hzy) hzy (succ ∅)
      dsimp only [flipDiagStep]; rw [hsep]) hx
  have hsep_eq : ∀ x, x ∈ κ → sep x (fun y => op y (succ ∅) ∈ G) = cap (flipSet κ q) x := by
    intro x hx
    have dt : T₁ (recVal κ (fun u v => u ∈ v) (flipDiagStep q)) :=
      defRecVal κ (R := fun u v => u ∈ v) (by definable) dstep
    apply ext; intro y
    rw [mem_sep (by definable), mem_cap, hA_mem]
    constructor
    · rintro ⟨hyx, hop⟩
      have hyκ := cκ.ord.mem_trans hx hyx
      have hval : app G y = succ ∅ := by
        have h1 := ((op_mem_graph dt).mp hop).2
        rw [← app_recGraph (R := fun u v => u ∈ v) (by definable) dstep hyκ] at h1
        exact h1.symm
      exact ⟨⟨hyκ, hval⟩, hyx⟩
    · rintro ⟨⟨hyκ, hval⟩, hyx⟩
      refine ⟨hyx, (op_mem_graph dt).mpr ⟨hyκ, ?_⟩⟩
      rw [← app_recGraph (R := fun u v => u ∈ v) (by definable) dstep hyκ]
      exact hval.symm
  intro x hx
  rw [hA_mem, hG_rec x hx]
  dsimp only [flipDiagStep]
  rw [hsep_eq x hx]
  by_cases h : x ∈ app q (cap (flipSet κ q) x)
  · rw [ifSet_pos h]
    refine ⟨fun ⟨_, heq⟩ => ?_, fun hnot => (hnot h).elim⟩
    exact (not_mem_empty ∅ (heq.symm ▸ self_mem_succ ∅)).elim
  · rw [ifSet_neg h]
    exact ⟨fun _ => h, fun _ => ⟨hx, rfl⟩⟩

/-- **First-Order `ZF` Theorem 1a (`flipSet_fixed_in_both`):**
    Every fixed point `x ∈ κ` (`app q x = x`) belongs to **both** `flipSet κ q` and
    its full cofinal lift `liftFun κ q (flipSet κ q)`:
    `Fix_κ(q) ⊆ A_q ∩ q^+(A_q)` (witnessed at `ξ = succ x ∈ κ`). -/
theorem flipSet_fixed_in_both {κ q x : V}
    (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q)
    (hx : x ∈ κ) (hfix : app q x = x) :
    x ∈ flipSet κ q ∧ x ∈ liftFun κ q (flipSet κ q) := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  let A := flipSet κ q
  have hxM : x ∈ vRank κ := ord_mem_vRank cκ.ord hx
  have hAxM : cap A x ∈ vRank κ :=
    (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hxM (fun _ h => (mem_cap.mp h).2)
  have hqAx_sub : app q (cap A x) ⊆ x := by
    have hsub := (ee.sub_iff hM.trans hM.trans hAxM hxM).mp (fun _ h => (mem_cap.mp h).2)
    rwa [hfix] at hsub
  have hx_not_qAx : x ∉ app q (cap A x) :=
    fun hxin => mem_not_self x (hqAx_sub x hxin)
  have hxA : x ∈ A := (flipSet_diag cκ x hx).mpr hx_not_qAx
  have hsx : succ x ∈ κ := cκ.limit x hx
  have hsxM : succ x ∈ vRank κ := ord_mem_vRank cκ.ord hsx
  have hAsxM : cap A (succ x) ∈ vRank κ :=
    (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hsxM (fun _ h => (mem_cap.mp h).2)
  have hx_cap_sx : x ∈ cap A (succ x) := mem_cap.mpr ⟨hxA, self_mem_succ x⟩
  have hqx_in : app q x ∈ app q (cap A (succ x)) :=
    (ee.preserves hxM hAsxM).mp hx_cap_sx
  rw [hfix] at hqx_in
  exact ⟨hxA, mem_liftFun.mpr ⟨succ x, hsx, hqx_in⟩⟩

/-- **First-Order `ZF` Theorem 1b (`flipSet_moved_flips`):**
    Every moved ordinal `x ∈ movedSet q κ` (`x ∈ κ ∧ x ∈ app q x`) is flipped between
    `flipSet κ q` and `liftFun κ q (flipSet κ q)`. -/
theorem flipSet_moved_flips {κ q x : V}
    (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q)
    (hx : x ∈ movedSet q κ) :
    x ∈ liftFun κ q (flipSet κ q) ↔ x ∉ flipSet κ q := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  have hcap_q : ∀ u v, u ∈ vRank κ → v ∈ vRank κ → app q (cap u v) = cap (app q u) (app q v) :=
    fun u v hu hv => ElemEmb.v_cap_local hM hM ee hu hv (IsClosedV.inBase ⟨κ, cκ, rfl⟩ hu).cap.mem
  let A := flipSet κ q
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
    have h1 : x ∈ cap (app q (cap A ξ)) (app q x) := mem_cap.mpr ⟨hxξ, hxlt⟩
    rw [← hcap_q _ _ hAξM hxM] at h1
    have hsub : cap (cap A ξ) x ⊆ cap A x := fun z hz =>
      mem_cap.mpr ⟨(mem_cap.mp (mem_cap.mp hz).1).1, (mem_cap.mp hz).2⟩
    have hM0 : cap (cap A ξ) x ∈ vRank κ :=
      (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hAxM hsub
    exact (ee.sub_iff hM.trans hM.trans hM0 hAxM).mp hsub x h1
  · intro hxin
    exact ⟨x, hxκ, hxin⟩

/-- **First-Order `ZF` Theorem 1c (`flipSet_symDiff_eq_movedSet`):**
    Exact set equality in `V` across all of `κ`:
    **`symDiff (flipSet κ q) (liftFun κ q (flipSet κ q)) = movedSet q κ`**! -/
theorem flipSet_symDiff_eq_movedSet {κ q : V}
    (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q) :
    symDiff (flipSet κ q) (liftFun κ q (flipSet κ q)) = movedSet q κ := by
  let A := flipSet κ q
  let B := liftFun κ q A
  have hA_sub : A ⊆ κ := flipSet_sub κ q
  have hB_sub : B ⊆ κ := liftFun_sub cκ eq hA_sub
  have hSD_sub : symDiff A B ⊆ κ := symDiff_sub hA_sub hB_sub
  obtain ⟨hinc, _, _⟩ := eq.vRank_props cκ
  apply ext; intro x
  constructor
  · intro hxSD
    have hxκ : x ∈ κ := hSD_sub x hxSD
    rcases (hinc x hxκ).2 with hfix | hlt
    · obtain ⟨hxA, hxB⟩ := flipSet_fixed_in_both cκ eq hxκ hfix.symm
      rcases mem_symDiff.mp hxSD with ⟨_, hnotB⟩ | ⟨_, hnotA⟩
      · exact (hnotB hxB).elim
      · exact (hnotA hxA).elim
    · exact mem_movedSet.mpr ⟨hxκ, hlt⟩
  · intro hxMov
    have hflip := flipSet_moved_flips cκ eq hxMov
    by_cases hxA : x ∈ A
    · exact mem_symDiff.mpr (.inl ⟨hxA, fun hxB => hflip.mp hxB hxA⟩)
    · exact mem_symDiff.mpr (.inr ⟨hflip.mpr hxA, hxA⟩)

/-! ## 3. Ultrafilter Symmetric-Difference `XOR` Homomorphism & Exact Real-Trace Collision Law -/

/-- **First-Order `ZF` Theorem 2 (`ultra_symDiff_iff`):**
    Every ultrafilter `u : Ultra a D` acts as a Boolean `XOR` homomorphism on subsets `A, B ⊆ a`:
    **`symDiff A B ∈ D ↔ (A ∈ D ∧ B ∉ D) ∨ (B ∈ D ∧ A ∉ D)`**! -/
theorem ultra_symDiff_iff {a D A B : V}
    (u : Ultra a D) (hA : A ⊆ a) (hB : B ⊆ a) :
    symDiff A B ∈ D ↔ (A ∈ D ∧ B ∉ D) ∨ (B ∈ D ∧ A ∉ D) := by
  have hSD : symDiff A B ⊆ a := symDiff_sub hA hB
  by_cases hAD : A ∈ D <;> by_cases hBD : B ∈ D
  · constructor
    · intro hsd
      have hcapD : cap (cap A B) (symDiff A B) ∈ D :=
        u.cap_mem (u.cap_mem hAD hBD) hsd
      have hemp : cap (cap A B) (symDiff A B) = ∅ := by
        apply ext; intro x
        refine ⟨fun hx => ?_, fun hx => (not_mem_empty x hx).elim⟩
        obtain ⟨hAB, hsdx⟩ := mem_cap.mp hx
        obtain ⟨hxA, hxB⟩ := mem_cap.mp hAB
        rcases mem_symDiff.mp hsdx with ⟨_, hnotB⟩ | ⟨_, hnotA⟩
        · exact (hnotB hxB).elim
        · exact (hnotA hxA).elim
      exact (u.not_empty (hemp ▸ hcapD)).elim
    · rintro (⟨_, hnotB⟩ | ⟨_, hnotA⟩)
      · exact (hnotB hBD).elim
      · exact (hnotA hAD).elim
  · constructor
    · intro _; exact .inl ⟨hAD, hBD⟩
    · intro _
      have hBc : diff a B ∈ D := (u.diff_iff hB).mpr hBD
      have hABc : cap A (diff a B) ∈ D := u.cap_mem hAD hBc
      refine u.mono hABc (fun x hx => ?_) hSD
      obtain ⟨hxA, hxd⟩ := mem_cap.mp hx
      exact mem_symDiff.mpr (.inl ⟨hxA, (mem_diff.mp hxd).2⟩)
  · constructor
    · intro _; exact .inr ⟨hBD, hAD⟩
    · intro _
      have hAc : diff a A ∈ D := (u.diff_iff hA).mpr hAD
      have hBAc : cap B (diff a A) ∈ D := u.cap_mem hBD hAc
      refine u.mono hBAc (fun x hx => ?_) hSD
      obtain ⟨hxB, hxd⟩ := mem_cap.mp hx
      exact mem_symDiff.mpr (.inr ⟨hxB, (mem_diff.mp hxd).2⟩)
  · constructor
    · intro hsd
      have hAc : diff a A ∈ D := (u.diff_iff hA).mpr hAD
      have hBc : diff a B ∈ D := (u.diff_iff hB).mpr hBD
      have hcapD : cap (cap (diff a A) (diff a B)) (symDiff A B) ∈ D :=
        u.cap_mem (u.cap_mem hAc hBc) hsd
      have hemp : cap (cap (diff a A) (diff a B)) (symDiff A B) = ∅ := by
        apply ext; intro x
        refine ⟨fun hx => ?_, fun hx => (not_mem_empty x hx).elim⟩
        obtain ⟨hABc, hsdx⟩ := mem_cap.mp hx
        obtain ⟨hxAc, hxBc⟩ := mem_cap.mp hABc
        rcases mem_symDiff.mp hsdx with ⟨hxA, _⟩ | ⟨hxB, _⟩
        · exact ((mem_diff.mp hxAc).2 hxA).elim
        · exact ((mem_diff.mp hxBc).2 hxB).elim
      exact (u.not_empty (hemp ▸ hcapD)).elim
    · rintro (⟨hA1, _⟩ | ⟨hB1, _⟩)
      · exact (hAD hA1).elim
      · exact (hBD hB1).elim

/-- Exact real-trace symmetric-difference law for any `ω^V`-sequence `s` of `KW κ κ` ultrafilters:
    **`symDiff (realTrace s A_q) (realTrace s (q^+(A_q))) = sep (omega V) (fun n => movedSet q κ ∈ app s n)`**! -/
theorem realTrace_flipSet_symDiff_eq_collisions {κ q s : V}
    (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q)
    (hs : ∀ n, n ∈ omega V → app s n ∈ KW κ κ) :
    symDiff (realTrace s (flipSet κ q)) (realTrace s (liftFun κ q (flipSet κ q))) =
      sep (omega V) (fun n => movedSet q κ ∈ app s n) := by
  let A := flipSet κ q
  let B := liftFun κ q A
  have hA_sub : A ⊆ κ := flipSet_sub κ q
  have hB_sub : B ⊆ κ := liftFun_sub cκ eq hA_sub
  have hEqMov : symDiff A B = movedSet q κ := flipSet_symDiff_eq_movedSet cκ eq
  have dColl : D₁ (fun n => movedSet q κ ∈ app s n) := by definable
  apply ext; intro n
  rw [mem_symDiff, mem_realTrace, mem_realTrace, mem_sep dColl]
  by_cases hn : n ∈ omega V
  · have uD : Ultra κ (app s n) := ultra_of_mem_KW (hs n hn)
    have hiff := ultra_symDiff_iff uD hA_sub hB_sub
    rw [hEqMov] at hiff
    constructor
    · rintro (⟨⟨_, hAn⟩, hnotBn⟩ | ⟨⟨_, hBn⟩, hnotAn⟩)
      · exact ⟨hn, hiff.mpr (.inl ⟨hAn, fun hBn => hnotBn ⟨hn, hBn⟩⟩)⟩
      · exact ⟨hn, hiff.mpr (.inr ⟨hBn, fun hAn => hnotAn ⟨hn, hAn⟩⟩)⟩
    · rintro ⟨_, hmov⟩
      rcases hiff.mp hmov with ⟨hAn, hnotBn⟩ | ⟨hBn, hnotAn⟩
      · exact .inl ⟨⟨hn, hAn⟩, fun ⟨_, hBn⟩ => hnotBn hBn⟩
      · exact .inr ⟨⟨hn, hBn⟩, fun ⟨_, hAn⟩ => hnotAn hAn⟩
  · constructor
    · rintro (⟨⟨hn1, _⟩, _⟩ | ⟨⟨hn1, _⟩, _⟩) <;> exact (hn hn1).elim
    · rintro ⟨hn1, _⟩; exact (hn hn1).elim

/-- **First-Order `ZF` Theorem 3 (`oneExtendible_realTrace_flipSet_symDiff`):**
    At any 1-extendible witness `(κ, H, p)` and any `q : V_κ ≺ V_κ` with `CriticalAt q c` (`c ∈ κ`),
    letting `s := oneExtSeries κ p`, `A_q := flipSet κ q`, and `B_q := liftFun κ q A_q`:
    1. `symDiff (realTrace s A_q) (realTrace s B_q) = sep (omega V) (fun n => movedSet q κ ∈ app s n)`,
    2. `symDiff (realTrace s A_q) (realTrace s B_q) ≠ ∅` and **`realTrace s A_q ≠ realTrace s B_q`**,
    3. Whenever `PassPrefix κ s N q` (`N ∈ omega V`), the two reals agree identically below `N`
       (`cap (realTrace s A_q) N = cap (realTrace s B_q) N`) and disagree at some `n ∈ omega V`
       with `N ⊆ n`! -/
theorem oneExtendible_realTrace_flipSet_symDiff {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    let s := oneExtSeries κ p
    let rA := realTrace s (flipSet κ q)
    let rB := realTrace s (liftFun κ q (flipSet κ q))
    symDiff rA rB = sep (omega V) (fun n => movedSet q κ ∈ app s n) ∧
    symDiff rA rB ≠ ∅ ∧
    rA ≠ rB ∧
    (∀ N, N ∈ omega V → PassPrefix κ s N q →
      cap rA N = cap rB N ∧
      ∃ n, n ∈ omega V ∧ N ⊆ n ∧ n ∈ symDiff rA rB) := by
  intro s rA rB
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, _, _, _, _, hs_each, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  have dColl : D₁ (fun n => movedSet q κ ∈ app s n) := by definable
  have hSD_eq : symDiff rA rB = sep (omega V) (fun n => movedSet q κ ∈ app s n) :=
    realTrace_flipSet_symDiff_eq_collisions cκ eq hs_each
  have hSD_ne : symDiff rA rB ≠ ∅ := by
    intro hemp
    have hpass : Pass κ s q := by
      intro n hn hmov
      have hmem : n ∈ symDiff rA rB := by
        rw [hSD_eq, mem_sep dColl]
        exact ⟨hn, hmov⟩
      rw [hemp] at hmem
      exact not_mem_empty n hmem
    exact no_1extendible_singleSeq_pass oκ oH ep cp
      (mem_funcs.mpr eq.1) (eq.smallRowGood cκ) hpass hcκ cqc.2.1
  have hr_ne : rA ≠ rB := by
    intro heq
    apply hSD_ne
    apply ext; intro n
    refine ⟨fun hn => ?_, fun hn => (not_mem_empty n hn).elim⟩
    rw [heq] at hn
    rcases mem_symDiff.mp hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (h2 h1).elim
  refine ⟨hSD_eq, hSD_ne, hr_ne, ?_⟩
  intro N hN hPref
  have hcap_eq : cap rA N = cap rB N := by
    apply ext; intro n
    rw [mem_cap, mem_cap]
    constructor
    · rintro ⟨hnA, hnN⟩
      refine ⟨?_, hnN⟩
      apply Classical.byContradiction
      intro hnnotB
      have hsd : n ∈ symDiff rA rB := mem_symDiff.mpr (.inl ⟨hnA, hnnotB⟩)
      rw [hSD_eq, mem_sep dColl] at hsd
      exact hPref n hnN hsd.2
    · rintro ⟨hnB, hnN⟩
      refine ⟨?_, hnN⟩
      apply Classical.byContradiction
      intro hnnotA
      have hsd : n ∈ symDiff rA rB := mem_symDiff.mpr (.inr ⟨hnB, hnnotA⟩)
      rw [hSD_eq, mem_sep dColl] at hsd
      exact hPref n hnN hsd.2
  obtain ⟨n, hnSD⟩ := exists_mem hSD_ne
  have hnSD' : n ∈ sep (omega V) (fun m => movedSet q κ ∈ app s m) := hSD_eq ▸ hnSD
  obtain ⟨hnω, hmov_n⟩ := (mem_sep dColl).mp hnSD'
  have hn_not_N : n ∉ N := fun hnN => hPref n hnN hmov_n
  have hN_sub_n : N ⊆ n := by
    rcases (ord_omega.mem hnω).trichotomy (ord_omega.mem hN) with hlt | heq | hgt
    · exact (hn_not_N hlt).elim
    · rw [heq]; exact fun _ hz => hz
    · exact (ord_omega.mem hnω).mem_subset hgt
  exact ⟨hcap_eq, n, hnω, hN_sub_n, hnSD⟩

/-! ## 4. Downward `⊢ False` Cliffs: `¬ SingleFlipPairRealInvariance κ p` & `¬ (OneExtendible κ ∧ RealColoringTR2 κ)` -/

/-- **Downward Cliff 4 (`no_1extendible_single_flip_pair_invariance`):**
    At any 1-extendible witness `(κ, H, p)`, no `q : V_κ ≺ V_κ` (`crit(q) < κ`) can assign the same
    `2^{ω^V}` real trace along `oneExtSeries κ p` to the single diagonal pair
    `(flipSet κ q, liftFun κ q (flipSet κ q))` (`⊢ False`)! -/
theorem no_1extendible_single_flip_pair_invariance {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ¬ SingleFlipPairRealInvariance κ p := by
  rintro ⟨q, c, eq, cqc, hcκ, heq⟩
  exact (oneExtendible_realTrace_flipSet_symDiff oκ oH ep cp eq cqc hcκ).2.2.1 heq

/-- **Downward Cliff 5 (`no_1extendible_real_coloring_TR2`):**
    In pure `ZF` (**zero `AC`, zero `DC`**), `OneExtendible κ ∧ RealColoringTR2 κ ⊢ False`! -/
theorem no_1extendible_real_coloring_TR2 (κ : V) :
    ¬ (OneExtendible κ ∧ RealColoringTR2 κ) := by
  rintro ⟨⟨oκ, H, p, oH, ep, cp⟩, hRC⟩
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  let s := oneExtSeries κ p
  let χ := realColoringGraph κ s
  obtain ⟨q, c, eq, cqc, hcκ, hχ_eq⟩ := hRC χ (realColoringGraph_isFun κ s)
  have hAq_pow : flipSet κ q ∈ pow κ := mem_pow.mpr (flipSet_sub κ q)
  have hBq_pow : liftFun κ q (flipSet κ q) ∈ pow κ :=
    mem_pow.mpr (liftFun_sub cκ eq (flipSet_sub κ q))
  rw [app_realColoringGraph hAq_pow, app_realColoringGraph hBq_pow] at hχ_eq
  exact no_1extendible_single_flip_pair_invariance oκ oH ep cp ⟨q, c, eq, cqc, hcκ, hχ_eq⟩

end

/-! ## 5. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.flipSet_symDiff_eq_movedSet {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q : V, ClosedRank κ → Elementary (vRank κ) q →
      (∀ x, x ∈ κ → app q x = x → x ∈ flipSet κ q ∧ x ∈ liftFun κ q (flipSet κ q)) ∧
      symDiff (flipSet κ q) (liftFun κ q (flipSet κ q)) = movedSet q κ := by
  letI := m.modelsZF.interface
  intro κ q cκ eq
  exact ⟨fun _ hx hfix => _root_.Bk.flipSet_fixed_in_both cκ eq hx hfix,
         _root_.Bk.flipSet_symDiff_eq_movedSet cκ eq⟩

theorem ModelsZFAxioms.oneExtendible_realTrace_flipSet_symDiff {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      let s := oneExtSeries κ p
      let rA := realTrace s (flipSet κ q)
      let rB := realTrace s (liftFun κ q (flipSet κ q))
      symDiff rA rB = sep (omega V) (fun n => movedSet q κ ∈ app s n) ∧
      symDiff rA rB ≠ ∅ ∧
      rA ≠ rB ∧
      (∀ N, N ∈ omega V → PassPrefix κ s N q →
        cap rA N = cap rB N ∧
        ∃ n, n ∈ omega V ∧ N ⊆ n ∧ n ∈ symDiff rA rB) := by
  letI := m.modelsZF.interface
  intro κ H p q c oκ oH ep cp eq cqc hcκ
  exact _root_.Bk.oneExtendible_realTrace_flipSet_symDiff oκ oH ep cp eq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_real_coloring_TR2 {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V, ¬ (OneExtendible κ ∧ RealColoringTR2 κ) := by
  letI := m.modelsZF.interface
  exact _root_.Bk.no_1extendible_real_coloring_TR2

end Bk
