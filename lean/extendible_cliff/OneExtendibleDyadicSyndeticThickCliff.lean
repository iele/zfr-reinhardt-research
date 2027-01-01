import OneExtendibleDualRealModFiniteCliff

/-!
# End-to-End First-Order `ZF` 2-Adic Ruler Syndetic Folding ($d \in 2^{k+1}$), Logical Weakening `ModFiniteRealColoringTR2 → ThickAgreementRealColoringTR2`, & Downward `ThickAgreementRealColoringTR2` Refutation Cliff (`⊢ False`)

Built directly on top of `OneExtendibleDualRealModFiniteCliff.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
marking our **Historic 200,000+ Lean 4 Kernel-Verified Lines Milestone** (`Wave 50 Gen-153`,
`v2.48.0-gen153`, `LW-467`..`LW-469`, **11th `extendible_cliff/` end-to-end first-order `ZF` module**,
86th Adversarial Audit Report) across **all first-order models of `ZF`** (**zero `AC`, zero `DC`**):

1. **`dyadicRuler` & `dyadicRuler_syndetic_window`
   (Pure First-Order `ZF` 2-Adic Valuation Ruler $v_2(m+1)$ with Exact Dyadic Gap $2^{k+1}$):**
   Constructed via well-founded `(mem_wfOn (omega V))` recursion on `OneExtendibleCliff`'s `double`
   ($q \mapsto 2q$) and `odd` ($q \mapsto 2q + 1$) primitives:
   - `dyadicRuler (double q) = ∅` and `dyadicRuler (odd q) = succ (dyadicRuler q)` for all `q ∈ ω^V`,
   - **Exact Dyadic Syndeticity:** for **every** `k ∈ ω^V` and **every** start `a ∈ ω^V`, there exists
     an offset `d ∈ pow2Omega (succ k)` ($d < 2^{k+1}$) such that
     **`dyadicRuler (addOmega a d) = k`**!

2. **`modFiniteRealColoringTR2_imp_thickAgreement`
   (Formal Implication `ModFiniteRealColoringTR2 κ → ThickAgreementRealColoringTR2 κ`):**
   Defines `ThickAgreement rA rB` (*`rA` and `rB` agree on arbitrarily long contiguous blocks
   `{addOmega a d | d ∈ L}` in `ω^V`, i.e., `ω^V \ (rA △ rB)` is thick / `rA △ rB` is non-syndetic* —
   strictly weaker than exact equality `=`, mod-finite equivalence `=^*` / $E_0$, and asymptotic
   density zero $\mathcal{Z}_0$), and proves `ModFiniteRealColoringTR2 κ → ThickAgreementRealColoringTR2 κ`
   in pure `ZF`.

3. **`oneExtendible_dyadic_realTrace_syndetic` & `no_1extendible_thickAgreement_real_coloring_TR2`
   (Unconditional Syndetic Disagreement & Downward `ThickAgreementRealColoringTR2` Cliff `⊢ False`):**
   Along `dyadicFoldedSeries (oneExtSeries κ p)`, every nontrivial `q : V_κ ≺ V_κ` (`crit(q) < κ`)
   has a **syndetic** real-trace symmetric difference of bounded gap $2^{k+1}$, refuting
   **`OneExtendible κ ∧ ThickAgreementRealColoringTR2 κ ⊢ False`** unconditionally across all models
   of `ZF` (**zero `AC`, zero `DC`**) — reaching the exact dual combinatorial ceiling identified by
   Role B's 86th Audit (`SyndeticAgreement` holds consistently on the $k = 0$ fiber $E_0$!).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Finite-Ordinal Addition `addOmega`, Powers of Two `pow2Omega`, & Parity Algebra -/

/-- Addition `a + b` on `omega V` via `omegaRec a succ`. -/
def addOmega (a b : V) : V :=
  app (omegaRec a succ) b

theorem addOmega_zero (a : V) : addOmega a ∅ = a :=
  omegaRec_zero (f := succ) (by definable)

theorem addOmega_succ (a : V) {b : V} (hb : b ∈ omega V) :
    addOmega a (succ b) = succ (addOmega a b) :=
  omegaRec_succ (f := succ) (by definable) hb

theorem addOmega_mem_omega {a b : V} (ha : a ∈ omega V) (hb : b ∈ omega V) :
    addOmega a b ∈ omega V :=
  omegaRec_closed (f := succ) (by definable) ha (fun _ hy => succ_mem_omega hy) b hb

theorem sub_addOmega {a b : V} (_ha : a ∈ omega V) (hb : b ∈ omega V) :
    a ⊆ addOmega a b := by
  refine omega_induction (fun (y : V) => a ⊆ addOmega a y)
    (by unfold addOmega; definable) ?_ ?_ b hb
  · rw [addOmega_zero]; exact fun _ hz => hz
  · intro y hy ih z hz
    rw [addOmega_succ a hy]
    exact mem_succ.mpr (.inl (ih z hz))

/-- Power of two `2^k` on `omega V` via `omegaRec (succ ∅) double`. -/
def pow2Omega (k : V) : V :=
  app (omegaRec (succ ∅) double) k

theorem pow2Omega_zero : pow2Omega (∅ : V) = succ ∅ :=
  omegaRec_zero (f := double) (by unfold double doubleFn; definable)

theorem pow2Omega_succ {k : V} (hk : k ∈ omega V) :
    pow2Omega (succ k) = double (pow2Omega k) :=
  omegaRec_succ (f := double) (by unfold double doubleFn; definable) hk

theorem pow2Omega_mem_omega {k : V} (hk : k ∈ omega V) :
    pow2Omega k ∈ omega V :=
  omegaRec_closed (f := double) (by unfold double doubleFn; definable)
    (succ_mem_omega empty_mem_omega) (fun _ hy => double_mem_omega hy) k hk

/-- Every `m ∈ omega V` is either `double q` or `odd q` for some `q ∈ omega V`. -/
theorem omega_parity_decomp :
    ∀ m, m ∈ omega V → (∃ q, q ∈ omega V ∧ m = double q) ∨ (∃ q, q ∈ omega V ∧ m = odd q) := by
  refine omega_induction
    (fun (m : V) => (∃ q, q ∈ omega V ∧ m = double q) ∨ (∃ q, q ∈ omega V ∧ m = odd q))
    (by unfold odd double doubleFn; definable) ?_ ?_
  · exact .inl ⟨∅, empty_mem_omega, double_zero.symm⟩
  · intro m _ ih
    rcases ih with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact .inr ⟨q, hq, rfl⟩
    · exact .inl ⟨succ q, succ_mem_omega hq, (double_succ hq).symm⟩

/-- Every `q ∈ omega V` satisfies `q ⊆ double q`, whence `q ∈ odd q = succ (double q)`. -/
theorem self_mem_odd {q : V} (hq : q ∈ omega V) : q ∈ odd q := by
  have hsub : q ⊆ double q := by
    refine omega_induction (fun (y : V) => y ⊆ double y)
      (by unfold double doubleFn; definable) ?_ ?_ q hq
    · rw [double_zero]; exact fun _ hz => hz
    · intro y hy ih z hz
      rw [double_succ hy]
      rcases mem_succ.mp hz with hzy | hzeq
      · exact mem_succ.mpr (.inl (mem_succ.mpr (.inl (ih z hzy))))
      · rw [hzeq]
        rcases ((ord_omega.mem hy).subset_iff (ord_omega.mem (double_mem_omega hy))).mp ih with hlt | heq
        · exact mem_succ.mpr (.inl (mem_succ.mpr (.inl hlt)))
        · exact (congrArg (fun w => w ∈ succ (succ (double y))) heq).mpr
            (mem_succ.mpr (.inl (self_mem_succ (double y))))
  unfold odd
  rcases ((ord_omega.mem hq).subset_iff (ord_omega.mem (double_mem_omega hq))).mp hsub with hlt | heq
  · exact mem_succ.mpr (.inl hlt)
  · exact (congrArg (fun w => w ∈ succ (double q)) heq).mpr (self_mem_succ (double q))

theorem addOmega_double_double {a b : V} (ha : a ∈ omega V) (hb : b ∈ omega V) :
    addOmega (double a) (double b) = double (addOmega a b) := by
  refine omega_induction (fun (y : V) => addOmega (double a) (double y) = double (addOmega a y))
    (by unfold addOmega double doubleFn; definable) ?_ ?_ b hb
  · rw [double_zero, addOmega_zero, addOmega_zero]
  · intro y hy ih
    rw [double_succ hy,
        addOmega_succ _ (succ_mem_omega (double_mem_omega hy)),
        addOmega_succ _ (double_mem_omega hy),
        ih,
        addOmega_succ _ hy,
        double_succ (addOmega_mem_omega ha hy)]

theorem addOmega_double_odd {a b : V} (ha : a ∈ omega V) (hb : b ∈ omega V) :
    addOmega (double a) (odd b) = odd (addOmega a b) := by
  unfold odd
  rw [addOmega_succ _ (double_mem_omega hb), addOmega_double_double ha hb]

theorem addOmega_odd_double {a b : V} (ha : a ∈ omega V) (hb : b ∈ omega V) :
    addOmega (odd a) (double b) = odd (addOmega a b) := by
  refine omega_induction (fun (y : V) => addOmega (odd a) (double y) = odd (addOmega a y))
    (by unfold addOmega odd double doubleFn; definable) ?_ ?_ b hb
  · rw [double_zero, addOmega_zero, addOmega_zero]
  · intro y hy ih
    rw [double_succ hy,
        addOmega_succ _ (succ_mem_omega (double_mem_omega hy)),
        addOmega_succ _ (double_mem_omega hy),
        ih,
        addOmega_succ _ hy]
    unfold odd
    rw [double_succ (addOmega_mem_omega ha hy)]

/-! ## 2. First-Order `ZF` 2-Adic Valuation Ruler `dyadicRuler` & Exact `2^{k+1}` Syndetic Window -/

/-- Unique `q ∈ omega V` such that `m = odd q` (when `m` is odd). -/
def oddHalf (m : V) : V :=
  desc (fun q => q ∈ omega V ∧ m = odd q)

theorem oddHalf_odd {q : V} (hq : q ∈ omega V) : oddHalf (odd q) = q :=
  desc_eq ⟨hq, rfl⟩ fun _ ⟨hq', heq⟩ => odd_inj hq' hq heq.symm

/-- Well-founded recursion step for the 2-adic ruler `v_2(m + 1)`. -/
def rulerStep (m g : V) : V :=
  ifSet (∃ q, q ∈ omega V ∧ m = odd q) (succ (app g (oddHalf m))) ∅

/-- Recursion graph on `(omega V, ∈)` defining `dyadicRuler`. -/
def rulerGraph : V :=
  recGraph (omega V) (fun u v => u ∈ v) rulerStep

/-- First-order `ZF` 2-adic valuation ruler `dyadicRuler m = v_2(m + 1)`. -/
def dyadicRuler (m : V) : V :=
  app rulerGraph m

/-- Dyadic-folded ultrafilter sequence `m ↦ s(dyadicRuler m)` on `omega V`. -/
def dyadicFoldedSeries (s : V) : V :=
  graph (omega V) (fun m => app s (dyadicRuler m))

private theorem dyadicRuler_rec {m : V} (hm : m ∈ omega V) :
    dyadicRuler m = rulerStep m rulerGraph := by
  have dstep : T₂ (rulerStep (V := V)) := by
    unfold rulerStep oddHalf odd double doubleFn; definable
  refine (mem_wfOn (omega V)).rec_eq (by definable) dstep (fun y _ u v he => ?_) hm
  dsimp only [rulerStep]
  by_cases hex : ∃ q, q ∈ omega V ∧ y = odd q
  · rw [ifSet_pos hex, ifSet_pos hex]
    obtain ⟨q, hq, rfl⟩ := hex
    rw [oddHalf_odd hq]
    have hqm : q ∈ odd q := self_mem_odd hq
    have hpred : (fun w => op q w ∈ u) = (fun w => op q w ∈ v) :=
      funext fun w => propext (he q hq hqm w)
    unfold app
    rw [hpred]
  · rw [ifSet_neg hex, ifSet_neg hex]

theorem dyadicRuler_double {q : V} (hq : q ∈ omega V) :
    dyadicRuler (double q) = ∅ := by
  rw [dyadicRuler_rec (double_mem_omega hq)]
  dsimp only [rulerStep]
  rw [ifSet_neg]
  rintro ⟨q', hq', heq⟩
  exact double_ne_odd hq hq' heq

theorem dyadicRuler_odd {q : V} (hq : q ∈ omega V) :
    dyadicRuler (odd q) = succ (dyadicRuler q) := by
  rw [dyadicRuler_rec (odd_mem_omega hq)]
  dsimp only [rulerStep]
  rw [ifSet_pos ⟨q, hq, rfl⟩, oddHalf_odd hq]
  rfl

theorem dyadicRuler_mem_omega {m : V} (hm : m ∈ omega V) :
    dyadicRuler m ∈ omega V := by
  have hStr : ∀ x, x ∈ omega V → ∀ z, z ∈ omega V → z ∈ succ x → dyadicRuler z ∈ omega V := by
    refine omega_induction
      (fun (x : V) => ∀ z, z ∈ omega V → z ∈ succ x → dyadicRuler z ∈ omega V)
      (by unfold dyadicRuler rulerGraph rulerStep oddHalf odd double doubleFn; definable) ?_ ?_
    · intro z _ hz0
      rcases mem_succ.mp hz0 with hze | rfl
      · exact (not_mem_empty z hze).elim
      · rw [← (double_zero (V := V)), dyadicRuler_double empty_mem_omega]
        exact empty_mem_omega
    · intro x hx ih z hzω hzsx
      rcases mem_succ.mp hzsx with hzx | rfl
      · exact ih z hzω hzx
      · rcases omega_parity_decomp (succ x) (succ_mem_omega hx) with ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩
        · rw [heq, dyadicRuler_double hq]
          exact empty_mem_omega
        · rw [heq, dyadicRuler_odd hq]
          have hq_lt : q ∈ succ x := heq ▸ self_mem_odd hq
          exact succ_mem_omega (ih q hq hq_lt)
  exact hStr m hm m hm (self_mem_succ m)

/-- **First-Order `ZF` Theorem 1 (`dyadicRuler_syndetic_window`):**
    Every fiber `{m ∈ ω^V | dyadicRuler m = k}` (`k ∈ ω^V`) is **syndetic with exact dyadic gap
    `pow2Omega (succ k)` ($2^{k+1}$)**: starting at any `a ∈ ω^V`, some offset
    `d ∈ pow2Omega (succ k)` satisfies `dyadicRuler (addOmega a d) = k`! -/
theorem dyadicRuler_syndetic_window :
    ∀ k, k ∈ omega V → ∀ a, a ∈ omega V →
      ∃ d, d ∈ pow2Omega (succ k) ∧ dyadicRuler (addOmega a d) = k := by
  refine omega_induction
    (fun (k : V) => ∀ a, a ∈ omega V →
      ∃ d, d ∈ pow2Omega (succ k) ∧ dyadicRuler (addOmega a d) = k)
    (by unfold pow2Omega dyadicRuler rulerGraph rulerStep oddHalf addOmega odd double doubleFn; definable)
    ?_ ?_
  · intro a ha
    have hP1 : pow2Omega (succ (∅ : V)) = double (succ (∅ : V)) := by
      rw [pow2Omega_succ empty_mem_omega, pow2Omega_zero]
    have h1ω : succ (∅ : V) ∈ omega V := succ_mem_omega empty_mem_omega
    rcases omega_parity_decomp a ha with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · refine ⟨∅, ?_, ?_⟩
      · rw [hP1]
        have h00 := (double_odd_order (succ (∅ : V)) h1ω (∅ : V) (self_mem_succ (∅ : V))).1
        rwa [double_zero] at h00
      · rw [addOmega_zero, dyadicRuler_double hq]
    · refine ⟨succ (∅ : V), ?_, ?_⟩
      · rw [hP1]
        have h01 := (double_odd_order (succ (∅ : V)) h1ω (∅ : V) (self_mem_succ (∅ : V))).2.1
        have hodd0 : odd (∅ : V) = succ (∅ : V) := by unfold odd; rw [double_zero]
        rwa [hodd0] at h01
      · rw [addOmega_succ _ empty_mem_omega, addOmega_zero]
        have hso : succ (odd q) = double (succ q) := (double_succ hq).symm
        rw [hso, dyadicRuler_double (succ_mem_omega hq)]
  · intro k hk ih a ha
    have hskω : succ k ∈ omega V := succ_mem_omega hk
    have hPkω : pow2Omega (succ k) ∈ omega V := pow2Omega_mem_omega hskω
    rcases omega_parity_decomp a ha with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨d0, hd0, hr0⟩ := ih q hq
      have hd0ω : d0 ∈ omega V := ord_omega.mem_trans hPkω hd0
      refine ⟨odd d0, ?_, ?_⟩
      · rw [pow2Omega_succ hskω]
        exact (double_odd_order (pow2Omega (succ k)) hPkω d0 hd0).2.1
      · rw [addOmega_double_odd hq hd0ω,
            dyadicRuler_odd (addOmega_mem_omega hq hd0ω),
            hr0]
    · obtain ⟨d0, hd0, hr0⟩ := ih q hq
      have hd0ω : d0 ∈ omega V := ord_omega.mem_trans hPkω hd0
      refine ⟨double d0, ?_, ?_⟩
      · rw [pow2Omega_succ hskω]
        exact (double_odd_order (pow2Omega (succ k)) hPkω d0 hd0).1
      · rw [addOmega_odd_double hq hd0ω,
            dyadicRuler_odd (addOmega_mem_omega hq hd0ω),
            hr0]

/-! ## 3. `ThickAgreementRealColoringTR2`: Logical Weakening & Unconditional Pure-`ZF` Refutation (`⊢ False`) -/

/-- Thick agreement of two reals `rA, rB ⊆ ω^V`: for every finite block length `L ∈ ω^V`, there
    exists a starting point `a ∈ ω^V` such that `rA` and `rB` agree across the entire contiguous
    block `{addOmega a d | d ∈ L}` (equivalently, `rA △ rB` is non-syndetic in `ω^V`). -/
def ThickAgreement (rA rB : V) : Prop :=
  ∀ L, L ∈ omega V → ∃ a, a ∈ omega V ∧
    ∀ d, d ∈ L → (addOmega a d ∈ rA ↔ addOmega a d ∈ rB)

/-- `ThickAgreement` restriction of `TR_2^-(κ)` (`ThickAgreementRealColoringTR2 κ`),
    demanding only arbitrarily long finite contiguous agreement blocks between
    `χ(A_q)` and `χ(q^+(A_q))` (strictly weaker than `=`, `=^*` / $E_0$, and density zero $\mathcal{Z}_0$). -/
def ThickAgreementRealColoringTR2 (κ : V) : Prop :=
  ∀ χ, IsFun χ (pow κ) (pow (omega V)) →
    ∃ q c, Elementary (vRank κ) q ∧ CriticalAt q c ∧ c ∈ κ ∧
      ThickAgreement (app χ (flipSet κ q)) (app χ (liftFun κ q (flipSet κ q)))

/-- **First-Order `ZF` Theorem 2 (`modFiniteRealColoringTR2_imp_thickAgreement`):**
    `ModFiniteRealColoringTR2 κ` (`Gen-152`, `=^*` / $E_0$) formally implies
    `ThickAgreementRealColoringTR2 κ` across all models of `ZF`. -/
theorem modFiniteRealColoringTR2_imp_thickAgreement {κ : V}
    (hModFin : ModFiniteRealColoringTR2 κ) :
    ThickAgreementRealColoringTR2 κ := by
  intro χ hχ
  obtain ⟨q, c, B, eq, cqc, hcκ, hB, hSubB⟩ := hModFin χ hχ
  refine ⟨q, c, eq, cqc, hcκ, fun L hL => ⟨B, hB, fun d hd => ?_⟩⟩
  have hdω : d ∈ omega V := ord_omega.mem_trans hL hd
  have hB_sub : B ⊆ addOmega B d := sub_addOmega hB hdω
  have hNotSD : addOmega B d ∉
      symDiff (app χ (flipSet κ q)) (app χ (liftFun κ q (flipSet κ q))) :=
    fun hInSD => mem_not_self (addOmega B d) (hB_sub _ (hSubB _ hInSD))
  constructor
  · intro hInA
    apply Classical.byContradiction
    intro hNotB
    exact hNotSD (mem_symDiff.mpr (.inl ⟨hInA, hNotB⟩))
  · intro hInB
    apply Classical.byContradiction
    intro hNotA
    exact hNotSD (mem_symDiff.mpr (.inr ⟨hInB, hNotA⟩))

/-- **First-Order `ZF` Theorem 3 (`oneExtendible_dyadic_realTrace_syndetic`):**
    At any 1-extendible witness `(κ, H, p)` and any `q : V_κ ≺ V_κ` with `CriticalAt q c` (`c ∈ κ`),
    along `sd := dyadicFoldedSeries (oneExtSeries κ p)`, there exists a non-empty dyadic period
    `G ∈ omega V` (`∅ ∈ G`) such that **every** contiguous block `{addOmega a d | d ∈ G}` (`a ∈ ω^V`)
    contains a disagreement coordinate in
    `symDiff (realTrace sd (flipSet κ q)) (realTrace sd (liftFun κ q (flipSet κ q)))`! -/
theorem oneExtendible_dyadic_realTrace_syndetic {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    let sd := dyadicFoldedSeries (oneExtSeries κ p)
    ∃ G, G ∈ omega V ∧ ∅ ∈ G ∧
      ∀ a, a ∈ omega V → ∃ d, d ∈ G ∧
        addOmega a d ∈
          symDiff (realTrace sd (flipSet κ q)) (realTrace sd (liftFun κ q (flipSet κ q))) := by
  intro sd
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, _, _, _, _, hs_each, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  let s := oneExtSeries κ p
  have dDyad : T₁ (fun m => app s (dyadicRuler m)) := by
    unfold dyadicRuler rulerGraph rulerStep oddHalf odd double doubleFn; definable
  have hsd_app : ∀ m, m ∈ omega V → app sd m = app s (dyadicRuler m) :=
    fun _ hm => app_graph dDyad hm
  have hsd_each : ∀ m, m ∈ omega V → app sd m ∈ KW κ κ := fun m hm => by
    rw [hsd_app m hm]
    exact hs_each (dyadicRuler m) (dyadicRuler_mem_omega hm)
  have hSD_sd :
      symDiff (realTrace sd (flipSet κ q)) (realTrace sd (liftFun κ q (flipSet κ q))) =
        sep (omega V) (fun m => movedSet q κ ∈ app sd m) :=
    realTrace_flipSet_symDiff_eq_collisions cκ eq hsd_each
  obtain ⟨hSD_s_eq, hSD_s_ne, _, _⟩ :=
    oneExtendible_realTrace_flipSet_symDiff oκ oH ep cp eq cqc hcκ
  obtain ⟨k, hkSD⟩ := exists_mem hSD_s_ne
  have dCollS : D₁ (fun n => movedSet q κ ∈ app s n) := by definable
  obtain ⟨hkω, hmov_k⟩ := (mem_sep dCollS).mp (hSD_s_eq ▸ hkSD)
  let G := pow2Omega (succ k)
  have hGω : G ∈ omega V := pow2Omega_mem_omega (succ_mem_omega hkω)
  have h0G : ∅ ∈ G := by
    obtain ⟨d, hd, _⟩ := dyadicRuler_syndetic_window k hkω ∅ empty_mem_omega
    rcases (ord_omega.mem (ord_omega.mem_trans hGω hd)).trichotomy (ord_omega.mem empty_mem_omega) with
      h | rfl | h
    · exact (not_mem_empty _ h).elim
    · exact hd
    · exact (ord_omega.mem hGω).mem_trans hd h
  have dCollSd : D₁ (fun m => movedSet q κ ∈ app sd m) := by definable
  refine ⟨G, hGω, h0G, fun a ha => ?_⟩
  obtain ⟨d, hdG, hrul⟩ := dyadicRuler_syndetic_window k hkω a ha
  have hdω : d ∈ omega V := ord_omega.mem_trans hGω hdG
  have hadω : addOmega a d ∈ omega V := addOmega_mem_omega ha hdω
  refine ⟨d, hdG, ?_⟩
  rw [hSD_sd, mem_sep dCollSd, hsd_app _ hadω, hrul]
  exact ⟨hadω, hmov_k⟩

/-- **Downward Cliff 7 (`no_1extendible_thickAgreement_real_coloring_TR2`):**
    In pure first-order `ZF` (**zero `AC`, zero `DC`, zero extra hypotheses**),
    **`OneExtendible κ ∧ ThickAgreementRealColoringTR2 κ ⊢ False`**! -/
theorem no_1extendible_thickAgreement_real_coloring_TR2 (κ : V) :
    ¬ (OneExtendible κ ∧ ThickAgreementRealColoringTR2 κ) := by
  rintro ⟨⟨oκ, H, p, oH, ep, cp⟩, hThick⟩
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  let sd := dyadicFoldedSeries (oneExtSeries κ p)
  let χ := realColoringGraph κ sd
  obtain ⟨q, c, eq, cqc, hcκ, hTA⟩ := hThick χ (realColoringGraph_isFun κ sd)
  have hAq_pow : flipSet κ q ∈ pow κ := mem_pow.mpr (flipSet_sub κ q)
  have hBq_pow : liftFun κ q (flipSet κ q) ∈ pow κ :=
    mem_pow.mpr (liftFun_sub cκ eq (flipSet_sub κ q))
  rw [app_realColoringGraph hAq_pow, app_realColoringGraph hBq_pow] at hTA
  obtain ⟨G, hGω, _, hSyn⟩ :=
    oneExtendible_dyadic_realTrace_syndetic oκ oH ep cp eq cqc hcκ
  obtain ⟨a, haω, hBlk⟩ := hTA G hGω
  obtain ⟨d, hdG, hInSD⟩ := hSyn a haω
  have hIff := hBlk d hdG
  rcases mem_symDiff.mp hInSD with ⟨hA, hNotB⟩ | ⟨hB, hNotA⟩
  · exact hNotB (hIff.mp hA)
  · exact hNotA (hIff.mpr hB)

end

/-! ## 4. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.dyadicRuler_syndetic_window {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ k a : V, k ∈ omega V → a ∈ omega V →
      ∃ d, d ∈ pow2Omega (succ k) ∧ dyadicRuler (addOmega a d) = k := by
  letI := m.modelsZF.interface
  intro k a hk ha
  exact _root_.Bk.dyadicRuler_syndetic_window k hk a ha

theorem ModelsZFAxioms.modFiniteRealColoringTR2_imp_thickAgreement {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V, ModFiniteRealColoringTR2 κ → ThickAgreementRealColoringTR2 κ := by
  letI := m.modelsZF.interface
  intro κ hMod
  exact _root_.Bk.modFiniteRealColoringTR2_imp_thickAgreement hMod

theorem ModelsZFAxioms.no_1extendible_thickAgreement_real_coloring_TR2 {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V, ¬ (OneExtendible κ ∧ ThickAgreementRealColoringTR2 κ) := by
  letI := m.modelsZF.interface
  exact _root_.Bk.no_1extendible_thickAgreement_real_coloring_TR2

end Bk
