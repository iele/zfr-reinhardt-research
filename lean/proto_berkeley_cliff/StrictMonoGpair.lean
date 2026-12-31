import CofinalFixCountableOrd
import CountableOrdBCP

/-!
# End-to-End First-Order `ZF` Strict Monotonicity of Shifted Gödel Pairing (`mem_gPair_succ_left`)
# & `runSet`-Free Implication Chain (`StrictMonoGpair.lean`, `LW-56`)

Proves directly in `[ZF V]` — and lifted across all first-order models `m : ModelsZFAxioms V` of
`ZF` (zero `AC`/`DC`/`KM`, zero `sorry`, zero custom axioms, `-DwarningAsError=true`,
`leanchecker --fresh` verified):

1. **`mem_gPair_succ_left`**: For all ordinals `x, y : V`, `x ∈ gPair (succ x) y`.
2. **Shifted Gödel pairing `sPair x y := gPair (succ x) y` & prefix recursion `sBetaVal μ fSeq`**:
   - Ordinal-valued (`ord_sPair`), injective on ordinals (`sPair_inj` via `gPair_inj` + `Ord.succ_inj`),
     `ClosedLimit`-closed (`sPair_mem_closedLimit`), and `Elementary`-preserved (`Elementary.sPair_map`).
   - Strictly increasing (`sBetaVal_step_lt`, `sBetaVal_strict_mono`): `sBetaVal μ fSeq n ∈ sBetaVal μ fSeq (succ n)`,
     so `repl (omega V) (sBetaVal μ fSeq)` has `OrderTypeOmega` (`sBetaVal_orderTypeOmega`) and belongs
     to `[Ord]^ω` (`sBetaVal_isCountableOrdSet`) **with zero `runSet` arithmetic**.
3. **Unified Common Lower-Bound Cliff (`BoundedCofinalFixCountableOrd δ`)**:
   Restricting to `ω`-sequences `β : ω → τ` whose `sBetaVal`-prefix codes are bounded in `τ`
   (`aboveSet (repl (omega V) (sBetaVal (app β ∅) β)) ∈ τ`), both `BoundedCritCountableOrd δ`
   (via `OrderTypeOmega.pointwise_fixed`, without `runSet`) and `CofinalFixCountableOrd δ` imply
   `BoundedCofinalFixCountableOrd δ`, which is refuted across every first-order model of `ZF`
   (`Bk.ModelsZFAxioms.no_boundedCofinalFixCountableOrd`).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Section 1: Strict Left-Monotonicity `x ∈ gPair (succ x) y` -/

private theorem bin_empty_right (u : V) : bin u ∅ = u :=
  ext fun w => by
    rw [mem_bin]
    exact ⟨fun h => h.resolve_right (not_mem_empty w), .inl⟩

/-- By ordinal induction, `u ⊆ gPair u ∅` for every ordinal `u ∈ x`. -/
theorem ord_subset_gPair_empty {x : V} (ox : Ord x) :
    ∀ u, u ∈ x → u ⊆ gPair u ∅ := by
  refine ox.induction (fun u => u ⊆ gPair u ∅) (by unfold gPair gDom; definable) ?_
  intro u hu ih v hv
  have ou : Ord u := ox.mem hu
  have ov : Ord v := ou.mem hv
  have hv_sub : v ⊆ gPair v ∅ := ih v hv
  let m := succ (bin u ∅)
  have om : Ord m := (ord_bin ou ord_empty).succ
  have hm_eq : m = succ u := by unfold m; rw [bin_empty_right]
  have hvm : v ∈ m := by rw [hm_eq]; exact mem_succ.mpr (.inl hv)
  have hum : u ∈ m := by rw [hm_eq]; exact self_mem_succ u
  have h0m : (∅ : V) ∈ m := by
    rw [hm_eq]
    exact ord_empty.mem_of_subset_ne ou.succ (fun _ w => (not_mem_empty _ w).elim)
      (neEmpty_of_mem (self_mem_succ u)).symm
  have hvp : op v ∅ ∈ gDom m := mem_gDom.mpr ⟨v, hvm, ∅, h0m, rfl⟩
  have hup : op u ∅ ∈ gDom m := mem_gDom.mpr ⟨u, hum, ∅, h0m, rfl⟩
  have hgp_v : gPair v ∅ = app (rank (gDom m) gLt) (op v ∅) :=
    rank_gLt_indep (ord_bin ov ord_empty).succ om (op_mem_gDom_self ov ord_empty) hvp
  have hlt : gLt (op v ∅) (op u ∅) :=
    gLt_op_iff.mpr (.inl (by rw [bin_empty_right, bin_empty_right]; exact hv))
  have hrk_lt : gPair v ∅ ∈ gPair u ∅ := by
    rw [hgp_v]
    exact (wfOn_gLt om).rank_lt gLt_def hvp hup hlt
  have ogv : Ord (gPair v ∅) := ord_gPair ov ord_empty
  have ogu : Ord (gPair u ∅) := ord_gPair ou ord_empty
  rcases (ov.subset_iff ogv).mp hv_sub with hlt' | heq'
  · exact ogu.mem_trans hrk_lt hlt'
  · rwa [heq']

/-- **Theorem 16.1A-1 (`mem_gPair_succ_left`):**
For all ordinals `x, y : V`, `x ∈ gPair (succ x) y`. -/
theorem mem_gPair_succ_left {x y : V} (ox : Ord x) (oy : Ord y) :
    x ∈ gPair (succ x) y := by
  let m := succ (bin (succ x) y)
  have om : Ord m := (ord_bin ox.succ oy).succ
  have hsm : succ x ∈ m :=
    om.subset_mem ox.succ (self_mem_succ _) (fun _ w => mem_bin.mpr (.inl w))
  have hxm : x ∈ m := om.mem_trans hsm (self_mem_succ x)
  have hym : y ∈ m :=
    om.subset_mem oy (self_mem_succ _) (fun _ w => mem_bin.mpr (.inr w))
  have h0m : (∅ : V) ∈ m :=
    ord_empty.mem_of_subset_ne om (fun _ w => (not_mem_empty _ w).elim)
      (neEmpty_of_mem hsm).symm
  have hxp : op x ∅ ∈ gDom m := mem_gDom.mpr ⟨x, hxm, ∅, h0m, rfl⟩
  have hsp : op (succ x) y ∈ gDom m := mem_gDom.mpr ⟨succ x, hsm, y, hym, rfl⟩
  have hgp_x : gPair x ∅ = app (rank (gDom m) gLt) (op x ∅) :=
    rank_gLt_indep (ord_bin ox ord_empty).succ om (op_mem_gDom_self ox ord_empty) hxp
  have hlt : gLt (op x ∅) (op (succ x) y) :=
    gLt_op_iff.mpr (.inl (by rw [bin_empty_right]; exact mem_bin.mpr (.inl (self_mem_succ x))))
  have hrk_lt : gPair x ∅ ∈ gPair (succ x) y := by
    rw [hgp_x]
    exact (wfOn_gLt om).rank_lt gLt_def hxp hsp hlt
  have hx_sub : x ⊆ gPair x ∅ := ord_subset_gPair_empty ox.succ x (self_mem_succ x)
  have ogx : Ord (gPair x ∅) := ord_gPair ox ord_empty
  have ogs : Ord (gPair (succ x) y) := ord_gPair ox.succ oy
  rcases (ox.subset_iff ogx).mp hx_sub with hlt' | heq'
  · exact ogs.mem_trans hrk_lt hlt'
  · exact Eq.subst (motive := fun z => z ∈ gPair (succ x) y) heq'.symm hrk_lt

/-! ## Section 2: Shifted Pairing `sPair` & Strictly Increasing Recursion `sBetaVal` -/

def sPair (x y : V) : V := gPair (succ x) y

theorem ord_sPair {x y : V} (ox : Ord x) (oy : Ord y) : Ord (sPair x y) :=
  ord_gPair ox.succ oy

theorem sPair_inj {x₁ y₁ x₂ y₂ : V}
    (ox₁ : Ord x₁) (oy₁ : Ord y₁) (ox₂ : Ord x₂) (oy₂ : Ord y₂)
    (heq : sPair x₁ y₁ = sPair x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨hs, hy⟩ := gPair_inj ox₁.succ oy₁ ox₂.succ oy₂ heq
  exact ⟨ox₁.succ_inj ox₂ hs, hy⟩

theorem Elementary.sPair_map {ζ j x y : V} (cζ : ClosedLimit ζ) (ej : Elementary (vRank ζ) j)
    (hx : x ∈ vRank ζ) (hy : y ∈ vRank ζ) :
    app j (sPair x y) = sPair (app j x) (app j y) := by
  unfold sPair
  rw [ej.gPair_map cζ (cζ.succ_mem hx) hy, ej.preserves_MT1 (MT.succ_mt cζ) hx]

def sBetaGraph (μ fSeq : V) : V :=
  omegaRec (op ∅ (sPair μ (app fSeq ∅)))
    (fun p => op (succ (gPairFst p)) (sPair (gPairSnd p) (app fSeq (succ (gPairFst p)))))

def sBetaVal (μ fSeq n : V) : V :=
  gPairSnd (app (sBetaGraph μ fSeq) n)

theorem sBetaVal_df (μ fSeq : V) : T₁ (sBetaVal μ fSeq) := by
  unfold sBetaVal sBetaGraph sPair gPairFst gPairSnd gPair gDom; definable

theorem sBetaGraph_fst (μ fSeq : V) :
    ∀ n, n ∈ omega V → gPairFst (app (sBetaGraph μ fSeq) n) = n := by
  have dstep : T₁ (fun p =>
      op (succ (gPairFst p)) (sPair (gPairSnd p) (app fSeq (succ (gPairFst p))))) := by
    unfold sPair gPairFst gPairSnd gPair gDom; definable
  refine omega_induction (fun n => gPairFst (app (sBetaGraph μ fSeq) n) = n) (by definable) ?_ ?_
  · unfold sBetaGraph; rw [omegaRec_zero dstep, gPairFst_op]
  · intro n hn ih
    unfold sBetaGraph
    rw [omegaRec_succ dstep hn, gPairFst_op]
    unfold sBetaGraph at ih
    rw [ih]

theorem sBetaVal_zero (μ fSeq : V) :
    sBetaVal μ fSeq ∅ = sPair μ (app fSeq ∅) := by
  have dstep : T₁ (fun p =>
      op (succ (gPairFst p)) (sPair (gPairSnd p) (app fSeq (succ (gPairFst p))))) := by
    unfold sPair gPairFst gPairSnd gPair gDom; definable
  unfold sBetaVal sBetaGraph
  rw [omegaRec_zero dstep, gPairSnd_op]

theorem sBetaVal_succ (μ fSeq : V) {n : V} (hn : n ∈ omega V) :
    sBetaVal μ fSeq (succ n) = sPair (sBetaVal μ fSeq n) (app fSeq (succ n)) := by
  have dstep : T₁ (fun p =>
      op (succ (gPairFst p)) (sPair (gPairSnd p) (app fSeq (succ (gPairFst p))))) := by
    unfold sPair gPairFst gPairSnd gPair gDom; definable
  have hfst := sBetaGraph_fst μ fSeq n hn
  unfold sBetaVal sBetaGraph at *
  rw [omegaRec_succ dstep hn, gPairSnd_op, hfst]

theorem ord_sBetaVal {μ fSeq : V} (oμ : Ord μ)
    (hord : ∀ n, n ∈ omega V → Ord (app fSeq n)) :
    ∀ n, n ∈ omega V → Ord (sBetaVal μ fSeq n) := by
  refine omega_induction (fun n => Ord (sBetaVal μ fSeq n))
    (fun dx => Ord_df (sBetaVal_df μ fSeq dx)) ?_ ?_
  · rw [sBetaVal_zero]; exact ord_sPair oμ (hord ∅ empty_mem_omega)
  · intro n hn ih
    rw [sBetaVal_succ μ fSeq hn]
    exact ord_sPair ih (hord (succ n) (succ_mem_omega hn))

theorem sBetaVal_step_lt {μ fSeq : V} (oμ : Ord μ)
    (hord : ∀ n, n ∈ omega V → Ord (app fSeq n)) {n : V} (hn : n ∈ omega V) :
    sBetaVal μ fSeq n ∈ sBetaVal μ fSeq (succ n) := by
  rw [sBetaVal_succ μ fSeq hn]
  exact mem_gPair_succ_left (ord_sBetaVal oμ hord n hn) (hord (succ n) (succ_mem_omega hn))

theorem sBetaVal_strict_mono {μ fSeq : V} (oμ : Ord μ)
    (hord : ∀ n, n ∈ omega V → Ord (app fSeq n)) :
    ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      sBetaVal μ fSeq m ∈ sBetaVal μ fSeq n := by
  intro m n hm hn
  refine omega_induction (fun k => m ∈ k → sBetaVal μ fSeq m ∈ sBetaVal μ fSeq k)
    (fun dk => .imp (.mem (.par m) dk) (.mem (.par (sBetaVal μ fSeq m)) (sBetaVal_df μ fSeq dk)))
    (fun h0 => (not_mem_empty m h0).elim) ?_ n hn
  intro k hk ih hmk
  rcases mem_succ.mp hmk with hlt | rfl
  · exact (ord_sBetaVal oμ hord (succ k) (succ_mem_omega hk)).mem_trans
      (sBetaVal_step_lt oμ hord hk) (ih hlt)
  · exact sBetaVal_step_lt oμ hord hm

theorem sBetaVal_orderTypeOmega {μ fSeq : V} (oμ : Ord μ)
    (hord : ∀ n, n ∈ omega V → Ord (app fSeq n)) :
    OrderTypeOmega (repl (omega V) (sBetaVal μ fSeq)) := by
  have dβ : T₁ (sBetaVal μ fSeq) := sBetaVal_df μ fSeq
  refine ⟨graph (omega V) (sBetaVal μ fSeq),
    isFun_graph dβ (fun n hn => (mem_repl dβ).mpr ⟨n, hn, rfl⟩),
    fun n hn => by rw [app_graph dβ hn]; exact ord_sBetaVal oμ hord n hn,
    fun m n hm hn hlt => by
      rw [app_graph dβ hm, app_graph dβ hn]
      exact sBetaVal_strict_mono oμ hord m n hm hn hlt,
    fun y hy => ?_⟩
  obtain ⟨n, hn, rfl⟩ := (mem_repl dβ).mp hy
  exact ⟨n, hn, app_graph dβ hn⟩

theorem sBetaVal_isCountableOrdSet {μ fSeq : V} (oμ : Ord μ)
    (hord : ∀ n, n ∈ omega V → Ord (app fSeq n)) :
    IsCountableOrdSet (repl (omega V) (sBetaVal μ fSeq)) :=
  (sBetaVal_orderTypeOmega oμ hord).isCountableOrdSet

theorem sBetaVal_fixed_downward {ζ j μ fSeq : V} (cζ : ClosedLimit ζ)
    (ej : Elementary (vRank ζ) j)
    (oμ : Ord μ) (hμζ : μ ∈ ζ)
    (hord : ∀ n, n ∈ omega V → Ord (app fSeq n))
    (hmemζ : ∀ n, n ∈ omega V → app fSeq n ∈ ζ)
    (hbζ : ∀ n, n ∈ omega V → sBetaVal μ fSeq n ∈ ζ) :
    ∀ n, n ∈ omega V → app j (sBetaVal μ fSeq n) = sBetaVal μ fSeq n →
      app j μ = μ ∧ ∀ m, m ∈ omega V → m ⊆ n → app j (app fSeq m) = app fSeq m := by
  have hμM : μ ∈ vRank ζ := ord_mem_vRank cζ.ord hμζ
  have dP : D₁ (fun n => app j (sBetaVal μ fSeq n) = sBetaVal μ fSeq n →
      app j μ = μ ∧ ∀ m, m ∈ omega V → m ⊆ n → app j (app fSeq m) = app fSeq m) := by
    intro Γ n dn
    exact .imp (.eq (app_df (.par j) (sBetaVal_df μ fSeq dn)) (sBetaVal_df μ fSeq dn))
      (.and (.eq (.par (app j μ)) (.par μ))
        (DP.all (p := fun i m => m ∈ omega V → m ⊆ n i → app j (app fSeq m) = app fSeq m)
          (.imp (.mem .last (.par (omega V)))
            (.imp (DT.last.sub dn.old)
              (.eq (app_df (.par j) (app_df (.par fSeq) .last)) (app_df (.par fSeq) .last))))))
  refine omega_induction _ dP ?_ ?_
  · intro h0
    have hs0M : app fSeq ∅ ∈ vRank ζ := ord_mem_vRank cζ.ord (hmemζ ∅ empty_mem_omega)
    have ojμ : Ord (app j μ) := (ej.preserves_MP1 (MP.Ord_mp cζ) hμM).mp oμ
    have ojs0 : Ord (app j (app fSeq ∅)) :=
      (ej.preserves_MP1 (MP.Ord_mp cζ) hs0M).mp (hord ∅ empty_mem_omega)
    rw [sBetaVal_zero, ej.sPair_map cζ hμM hs0M] at h0
    obtain ⟨hfixμ, hfix0⟩ := sPair_inj ojμ ojs0 oμ (hord ∅ empty_mem_omega) h0
    refine ⟨hfixμ, fun m _ hm0 => ?_⟩
    have hm_eq : m = ∅ := ext fun z => ⟨fun hz => hm0 z hz, fun hz => (not_mem_empty z hz).elim⟩
    rwa [hm_eq]
  · intro n hn ih hsn
    have hbn_o : Ord (sBetaVal μ fSeq n) := ord_sBetaVal oμ hord n hn
    have hbn_M : sBetaVal μ fSeq n ∈ vRank ζ := ord_mem_vRank cζ.ord (hbζ n hn)
    have hsn1_o : Ord (app fSeq (succ n)) := hord (succ n) (succ_mem_omega hn)
    have hsn1_M : app fSeq (succ n) ∈ vRank ζ :=
      ord_mem_vRank cζ.ord (hmemζ (succ n) (succ_mem_omega hn))
    have ojbn : Ord (app j (sBetaVal μ fSeq n)) :=
      (ej.preserves_MP1 (MP.Ord_mp cζ) hbn_M).mp hbn_o
    have ojsn1 : Ord (app j (app fSeq (succ n))) :=
      (ej.preserves_MP1 (MP.Ord_mp cζ) hsn1_M).mp hsn1_o
    rw [sBetaVal_succ μ fSeq hn, ej.sPair_map cζ hbn_M hsn1_M] at hsn
    obtain ⟨hfix_bn, hfix_sn1⟩ := sPair_inj ojbn ojsn1 hbn_o hsn1_o hsn
    obtain ⟨hfixμ, hprev⟩ := ih hfix_bn
    refine ⟨hfixμ, fun m hm hmsub => ?_⟩
    have om := ord_of_mem_omega hm
    have on := ord_of_mem_omega hn
    rcases (om.subset_iff on.succ).mp hmsub with hlt | rfl
    · rcases mem_succ.mp hlt with hmn | rfl
      · exact hprev m hm (on.mem_subset hmn)
      · exact hprev m hm (fun _ u => u)
    · exact hfix_sn1

/-! ## Section 3: Unified Common Lower-Bound Cliff `BoundedCofinalFixCountableOrd` -/

def BoundedAllFixCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ β τ, ClosedLimit τ → δ ∈ τ → IsFun β (omega V) τ →
    aboveSet (repl (omega V) (sBetaVal (app β ∅) β)) ∈ τ →
    ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      (∀ n, n ∈ omega V → app q (app β n) = app β n)

def BoundedEventualFixCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ β τ, ClosedLimit τ → δ ∈ τ → IsFun β (omega V) τ →
    aboveSet (repl (omega V) (sBetaVal (app β ∅) β)) ∈ τ →
    ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      (∃ N, N ∈ omega V ∧ ∀ n, n ∈ omega V → N ⊆ n → app q (app β n) = app β n)

def BoundedCofinalFixCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ β τ, ClosedLimit τ → δ ∈ τ → IsFun β (omega V) τ →
    aboveSet (repl (omega V) (sBetaVal (app β ∅) β)) ∈ τ →
    ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      (∀ k, k ∈ omega V → ∃ n, n ∈ omega V ∧ k ⊆ n ∧ app q (app β n) = app β n)

theorem CofinalFixCountableOrd.toBoundedCofinalFix {δ : V} (h : CofinalFixCountableOrd δ) :
    BoundedCofinalFixCountableOrd δ :=
  ⟨h.1, fun β τ cτ hδτ hfun _ => h.2 β τ cτ hδτ hfun⟩

theorem BoundedAllFixCountableOrd.toBoundedEventualFix {δ : V}
    (h : BoundedAllFixCountableOrd δ) : BoundedEventualFixCountableOrd δ := by
  refine ⟨h.1, fun β τ cτ hδτ hfun hb => ?_⟩
  obtain ⟨q, eq, hcrit, hall⟩ := h.2 β τ cτ hδτ hfun hb
  exact ⟨q, eq, hcrit, ∅, empty_mem_omega, fun n hn _ => hall n hn⟩

theorem BoundedEventualFixCountableOrd.toBoundedCofinalFix {δ : V}
    (h : BoundedEventualFixCountableOrd δ) : BoundedCofinalFixCountableOrd δ := by
  refine ⟨h.1, fun β τ cτ hδτ hfun hb => ?_⟩
  obtain ⟨q, eq, hcrit, N, hN, htail⟩ := h.2 β τ cτ hδτ hfun hb
  refine ⟨q, eq, hcrit, fun k hk => ?_⟩
  refine ⟨bin k N, mem_bin_ord ord_omega hk hN,
    fun _ u => mem_bin.mpr (.inl u),
    htail (bin k N) (mem_bin_ord ord_omega hk hN) (fun _ u => mem_bin.mpr (.inr u))⟩

/-- Direct `runSet`-free bridge: `BoundedCritCountableOrd δ → BoundedAllFixCountableOrd δ`
using `OrderTypeOmega` of `repl (omega V) (sBetaVal (app β ∅) β)`. -/
theorem BoundedCritCountableOrd.toBoundedAllFix {δ : V} (hb : BoundedCritCountableOrd δ) :
    BoundedAllFixCountableOrd δ := by
  refine ⟨hb.1, fun β τ cτ hδτ hfun hbdd => ?_⟩
  have hβ_ord : ∀ n, n ∈ omega V → Ord (app β n) := fun n hn => cτ.ord.mem (hfun.app hn)
  have oμ : Ord (app β ∅) := hβ_ord ∅ empty_mem_omega
  have hμτ : app β ∅ ∈ τ := hfun.app empty_mem_omega
  let β' := sBetaVal (app β ∅) β
  have dβ' : T₁ β' := sBetaVal_df (app β ∅) β
  let X := repl (omega V) β'
  have hX_ot : OrderTypeOmega X := sBetaVal_orderTypeOmega oμ hβ_ord
  have hX_cnt : IsCountableOrdSet X := hX_ot.isCountableOrdSet
  have hX_sub : X ⊆ aboveSet X := fun y hy => mem_aboveSet (hX_cnt.1 y hy) hy
  have hX_M : X ∈ vRank τ := cτ.sub_mem (ord_mem_vRank cτ.ord hbdd) hX_sub
  obtain ⟨q, eq, hcrit, hqX⟩ := hb.2 X hX_cnt τ cτ hδτ hX_M
  refine ⟨q, eq, hcrit, fun n hn => ?_⟩
  have hf_fun : IsFun (graph (omega V) β') (omega V) X :=
    isFun_graph dβ' (fun k hk => (mem_repl dβ').mpr ⟨k, hk, rfl⟩)
  have hf_ord : ∀ k, k ∈ omega V → Ord (app (graph (omega V) β') k) := fun k hk => by
    rw [app_graph dβ' hk]; exact ord_sBetaVal oμ hβ_ord k hk
  have hf_mono : ∀ k₁ k₂, k₁ ∈ omega V → k₂ ∈ omega V → k₁ ∈ k₂ →
      app (graph (omega V) β') k₁ ∈ app (graph (omega V) β') k₂ := fun k₁ k₂ hk₁ hk₂ hlt => by
    rw [app_graph dβ' hk₁, app_graph dβ' hk₂]
    exact sBetaVal_strict_mono oμ hβ_ord k₁ k₂ hk₁ hk₂ hlt
  have hf_onto : ∀ y, y ∈ X → ∃ k, k ∈ omega V ∧ app (graph (omega V) β') k = y := fun y hy => by
    obtain ⟨k, hk, rfl⟩ := (mem_repl dβ').mp hy
    exact ⟨k, hk, app_graph dβ' hk⟩
  have hb_in_τ : ∀ k, k ∈ omega V → β' k ∈ τ := fun k hk =>
    cτ.ord.mem_trans hbdd (mem_aboveSet (ord_sBetaVal oμ hβ_ord k hk)
      ((mem_repl dβ').mpr ⟨k, hk, rfl⟩))
  have hpt := OrderTypeOmega.pointwise_fixed (trans_vRank cτ.ord) eq hX_M
    hf_fun hf_ord hf_mono hf_onto hqX
  have hfix_n : app q (β' n) = β' n := by
    have h1 := hpt n hn; rwa [app_graph dβ' hn] at h1
  exact (sBetaVal_fixed_downward cτ eq oμ hμτ hβ_ord
    (fun k hk => hfun.app hk) hb_in_τ n hn hfix_n).2 n hn (fun _ w => w)

theorem BoundedCofinalFixCountableOrd.two_maps {δ : V} (pr : BoundedCofinalFixCountableOrd δ) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ Landing h d ∧ Landing h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) := by
  have od : Ord δ := pr.1
  let H := recGraph δ (fun x y => x ∈ y) (nextTest δ (F_land δ))
  have dfF : T₂ (F_land δ) := F_land_df δ
  have dH : T₁ (app H) := by definable
  have hH_rec : ∀ i, i ∈ δ → app H i = nextTest δ (F_land δ) i H := fun i hi =>
    (mem_wfOn δ).rec_eq (by definable) (nextTest_def δ dfF) (nextTest_local od dfF) hi
  have hH_spec : ∀ i, i ∈ δ → Ord (app H i) ∧ Thin (app H i) ∧ δ ∈ app H i ∧
      ∀ x, x ∈ i → ∀ z, z ∈ funcs δ δ → Ord (F_land δ (app H x) z) → F_land δ (app H x) z ∈ app H i := by
    intro i hi
    rw [hH_rec i hi]
    let B := fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)
    have db : T₁ B := by unfold B; definable
    obtain ⟨o, t, cover⟩ := past_spec (fun _ ha => exists_thin_above ha) (bin (up δ δ) (un (repl i B)))
    refine ⟨o, t, cover _ od (mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))), ?_⟩
    intro x hx z hz ofv
    have dz : T₁ (F_land δ (app H x)) := by definable
    exact cover _ ofv (mem_bin.mpr (.inr (mem_un.mpr
      ⟨B x, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩)))
  let θ := aboveSet (repl δ (app H))
  have oθ : Ord θ := ord_aboveSet _
  have hH_in_θ : ∀ i, i ∈ δ → app H i ∈ θ := fun i hi =>
    mem_aboveSet (hH_spec i hi).1 ((mem_repl dH).mpr ⟨i, hi, rfl⟩)
  let β := graph (omega V) (fun _ => δ)
  have dconst : T₁ (fun _ : V => δ) := by definable
  let X1 := repl (omega V) (sBetaVal (app β ∅) β)
  let topOrd := bin (bin (succ θ) (succ δ)) (succ (aboveSet X1))
  have otop : Ord topOrd := ord_bin (ord_bin oθ.succ od.succ) (ord_aboveSet X1).succ
  obtain ⟨ζ, cζ, htopζ, hextra⟩ := exists_closedLimit_above otop
    (extraLand δ) (extraLand_df δ) (fun β _ => ord_extraLand δ β)
  have hM := trans_vRank cζ.ord
  have hθζ : θ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (mem_bin.mpr (.inl (self_mem_succ θ)))))
  have hθM : θ ∈ vRank ζ := ord_mem_vRank cζ.ord hθζ
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (mem_bin.mpr (.inr (self_mem_succ δ)))))
  have hδM : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδζ
  have hX1ζ : aboveSet X1 ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (self_mem_succ _)))
  have hHM : H ∈ vRank ζ := by
    have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
      (by definable) (nextTest_def δ dfF)
    have hfun : IsFun H δ θ := by
      refine ⟨?_, hH_in_θ⟩
      apply ext; intro z; unfold H recGraph
      rw [mem_graph drv, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph drv hx]
    exact hM _ (cζ.funcs_mem hδM hθM) _ (mem_funcs.mpr hfun)
  have hH_op : ∀ x y, op x y ∈ H ↔ x ∈ δ ∧ y = app H x := by
    have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
      (by definable) (nextTest_def δ dfF)
    intro x y; unfold H recGraph; rw [mem_graph drv]
    constructor
    · rintro ⟨u, hu, heq⟩; obtain ⟨rfl, rfl⟩ := op_inj heq
      exact ⟨hu, (app_graph drv hu).symm⟩
    · rintro ⟨hx, rfl⟩; exact ⟨x, hx, by rw [app_graph drv hx]⟩
  have hH_is : IsTestSeqO (vRank ζ) δ H := by
    refine ⟨fun w hw => ?_, fun i hi => ?_⟩
    · have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
        (by definable) (nextTest_def δ dfF)
      obtain ⟨x, hx, rfl⟩ := (mem_graph drv).mp hw
      exact ⟨x, hx, _, (op_parts hM (hM _ hHM _ hw)).2, rfl⟩
    · have hiH := hH_spec i hi
      have hHiM : app H i ∈ vRank ζ := hM _ hθM _ (hH_in_θ i hi)
      let Bi := bin (up δ δ) (un (repl i (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z))))
      have hBi_sub : Bi ⊆ app H i := by
        intro u hu
        rcases mem_bin.mp hu with h1 | h2
        · rcases mem_up.mp h1 with rfl | rfl <;> exact hiH.2.2.1
        · obtain ⟨S, hS, huS⟩ := mem_un.mp h2
          have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
          obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
          have dz : T₁ (F_land δ (app H x)) := by definable
          obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
          exact hiH.2.2.2 x hx z hz (ord_F_land δ (app H x) z)
      have hBiM : Bi ∈ vRank ζ := cζ.sub_mem hHiM hBi_sub
      refine ⟨app H i, hHiM, (hH_op i _).mpr ⟨hi, rfl⟩,
        fun h' _ hh' => ((hH_op i h').mp hh').2, hiH.1, Bi, hBiM, fun u _ => ?_, hH_rec i hi⟩
      unfold Bi; rw [mem_bin, mem_up, mem_un]
      have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
      constructor
      · rintro ((rfl | rfl) | ⟨S, hS, huS⟩)
        · exact .inl rfl
        · exact .inl rfl
        · obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
          have dz : T₁ (F_land δ (app H x)) := by definable
          obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
          have hxδ := od.mem_trans hi hx
          have hfl := IsFLandO_iff_eq cζ (k := F_land δ (app H x) z) hextra (hH_spec x hxδ).1
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)
          exact .inr ⟨x, hx, z, hz, hfl.2.mpr rfl⟩
      · rintro (rfl | ⟨x, hx, z, hz, hfl⟩)
        · exact .inl (.inl rfl)
        · have hxδ := od.mem_trans hi hx
          have heq := (IsFLandO_iff_eq cζ (k := u) hextra (hH_spec x hxδ).1
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)).2.mp hfl
          subst heq
          have dz : T₁ (F_land δ (app H x)) := by definable
          exact .inr ⟨_, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩
  have hH_uniq : ∀ g, g ∈ vRank ζ → IsTestSeqO (vRank ζ) δ g → g = H := by
    intro g hgM ⟨hg_dom, hg_step⟩
    have hval : ∀ i, i ∈ δ → app g i = app H i := by
      refine od.induction (fun i => app g i = app H i) (by definable) ?_
      intro i hi ih
      obtain ⟨h, hhM, hoph, huniq, _, B, hBM, hBspec, hpast⟩ := hg_step i hi
      have hgi_eq : app g i = h := by
        unfold app
        exact desc_eq (x := h) hoph fun w hw => huniq w (op_parts hM (hM _ hgM _ hw)).2 hw
      let Bi := bin (up δ δ) (un (repl i (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z))))
      have hBi_eq : B = Bi := by
        apply ext; intro u
        have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
        have hBi_mem : u ∈ Bi ↔ u = δ ∨ ∃ x, x ∈ i ∧ ∃ z, z ∈ funcs δ δ ∧ u = F_land δ (app H x) z := by
          unfold Bi; rw [mem_bin, mem_up, mem_un]
          constructor
          · rintro ((rfl | rfl) | ⟨S, hS, huS⟩)
            · exact .inl rfl
            · exact .inl rfl
            · obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
              have dz : T₁ (F_land δ (app H x)) := by definable
              obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
              exact .inr ⟨x, hx, z, hz, rfl⟩
          · rintro (rfl | ⟨x, hx, z, hz, rfl⟩)
            · exact .inl (.inl rfl)
            · have dz : T₁ (F_land δ (app H x)) := by definable
              exact .inr ⟨_, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩
        constructor
        · intro huB
          have huM : u ∈ vRank ζ := hM _ hBM _ huB
          rcases (hBspec u huM).mp huB with heq | ⟨x, hx, z, hz, hfl⟩
          · exact hBi_mem.mpr (.inl heq)
          · rw [ih x hx] at hfl
            have hxδ := od.mem_trans hi hx
            have heq := (IsFLandO_iff_eq cζ (k := u) hextra (hH_spec x hxδ).1
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)).2.mp hfl
            exact hBi_mem.mpr (.inr ⟨x, hx, z, hz, heq⟩)
        · intro huBi
          rcases hBi_mem.mp huBi with heq | ⟨x, hx, z, hz, rfl⟩
          · rw [heq]; exact (hBspec δ hδM).mpr (.inl rfl)
          · have hxδ := od.mem_trans hi hx
            have hfl := IsFLandO_iff_eq cζ (k := F_land δ (app H x) z) hextra (hH_spec x hxδ).1
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)
            exact (hBspec _ hfl.1).mpr (.inr ⟨x, hx, z, hz, by rw [ih x hx]; exact hfl.2.mpr rfl⟩)
      rw [hgi_eq, hpast, hBi_eq, hH_rec i hi]
      rfl
    apply ext; intro w
    constructor
    · intro hw
      obtain ⟨i, hi, h, hhM, rfl⟩ := hg_dom w hw
      obtain ⟨h0, _, hoph0, huniq0, _⟩ := hg_step i hi
      have heq1 : h = h0 := huniq0 h hhM hw
      have heq2 : app g i = h0 := desc_eq (x := h0) hoph0
        fun u hu => huniq0 u (op_parts hM (hM _ hgM _ hu)).2 hu
      rw [heq1, ← heq2, hval i hi]
      exact (hH_op i _).mpr ⟨hi, rfl⟩
    · intro hw
      obtain ⟨i, hi, heq⟩ := (mem_graph (@defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
        (by definable) (nextTest_def δ dfF))).mp hw
      have hw' : w = op i (app H i) := by
        rw [heq]; congr 1
        exact (app_graph (@defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
          (by definable) (nextTest_def δ dfF)) hi).symm
      rw [hw', ← hval i hi]
      obtain ⟨h0, _, hoph0, huniq0, _⟩ := hg_step i hi
      have heq2 : app g i = h0 := desc_eq (x := h0) hoph0
        fun u hu => huniq0 u (op_parts hM (hM _ hgM _ hu)).2 hu
      rwa [heq2]
  have hβ_fun : IsFun β (omega V) ζ := isFun_graph dconst (fun _ _ => hδζ)
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, hcof⟩ := pr.2 β ζ cζ hδζ hβ_fun hX1ζ
  obtain ⟨n₀, hn₀, _, hfix_n₀⟩ := hcof ∅ empty_mem_omega
  have hfixδ : app j δ = δ := by rwa [app_graph dconst hn₀] at hfix_n₀
  have hfixH : app j H = H := by
    have h1 := (ej.preserves_MP2 (MP.IsTestSeqO_mp cζ) hδM hHM).mp hH_is
    rw [hfixδ] at h1
    exact hH_uniq (app j H) (ej.1.app hHM) h1
  have actδ := ej.action_of_closedLimit cζ hδM hfixδ
  have hcc : c ∈ app j c := (actδ.increasing od hcδ).resolve_left (Ne.symm cp.2.1)
  obtain ⟨oh, th, dh, _⟩ := hH_spec c hcδ
  have hhM : app H c ∈ vRank ζ := hM _ hθM _ (hH_in_θ c hcδ)
  have pj : Landing (app H c) j := ej.landing_of_closedLimit cζ oh hhM th
  have bad : app j (app H c) ≠ F_land δ (app H c) (graph δ (app j)) := by
    intro heq
    have hev : app H (app j c) = F_land δ (app H c) (graph δ (app j)) := by
      have h1 := ej.preserves_MT2 (MT.app_mt cζ) hHM (hM _ hδM _ hcδ)
      rw [hfixH] at h1
      exact h1.symm.trans heq
    have hz : graph δ (app j) ∈ funcs δ δ :=
      mem_funcs.mpr (isFun_graph (by definable) actδ.ord)
    have all := hH_spec (app j c) (actδ.ord c hcδ)
    have ofv : Ord (F_land δ (app H c) (graph δ (app j))) := hev ▸ all.1
    have hlt := all.2.2.2 c hcc (graph δ (app j)) hz ofv
    rw [← hev] at hlt
    exact mem_not_self _ hlt
  let h := app H c
  have wit : ∃ i : V, Landing h i ∧ graph δ (app i) = graph δ (app j) ∧ app i h ≠ app j h := by
    apply Classical.byContradiction
    intro hn
    apply bad
    symm
    unfold F_land
    apply desc_eq ⟨j, pj, rfl, rfl⟩
    rintro k ⟨i, pi, eq, rfl⟩
    exact Classical.byContradiction fun ne => hn ⟨i, pi, eq, ne⟩
  obtain ⟨i, pi, eq, ne⟩ := wit
  have matchOn : ∀ x, x ∈ δ → app i x = app j x := by
    intro x hx
    have di : T₁ (app i) := by definable
    have dj : T₁ (app j) := by definable
    rw [← app_graph di hx, eq, app_graph dj hx]
  rcases pi.ord.trichotomy pj.ord with lt | same | gt
  · exact ⟨h, i, j, oh, th, dh, pi, pj, lt, matchOn⟩
  · exact (ne same).elim
  · exact ⟨h, j, i, oh, th, dh, pj, pi, gt, fun x hx => (matchOn x hx).symm⟩

theorem BoundedCofinalFixCountableOrd.localWitness {δ h s : V}
    (pr : BoundedCofinalFixCountableOrd δ)
    (oh : Ord h) (th : Thin h) (dh : δ ∈ h) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
  have od : Ord δ := pr.1
  obtain ⟨h', oh', th', hh'⟩ := exists_thin_above oh
  have hbound : IsFun (kRank h h) (KW h h) h' := th.bound oh th' oh' hh'
  have hrk_mem : ∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ h' := fun n hn =>
    hbound.app (each n hn)
  let seqFn : V → V := fun n =>
    ifSet (n = ∅) h (app (kRank h h) (app s (gPred1 n)))
  have dseqFn : T₁ seqFn := by unfold seqFn gPred1; definable
  have hseq0 : seqFn ∅ = h := by unfold seqFn; rw [ifSet_pos rfl]
  have hseqS : ∀ k, k ∈ omega V → seqFn (succ k) = app (kRank h h) (app s k) := by
    intro k hk
    have hne : succ k ≠ ∅ := neEmpty_of_mem (self_mem_succ k)
    unfold seqFn
    rw [ifSet_neg hne, gPred1_succ hk]
  have hseq_mem : ∀ n, n ∈ omega V → seqFn n ∈ h' := by
    refine omega_induction (fun n => seqFn n ∈ h') (by definable) ?_ ?_
    · rw [hseq0]; exact hh'
    · intro k hk _; rw [hseqS k hk]; exact hrk_mem k hk
  let fSeq := graph (omega V) seqFn
  have hfSeq_app0 : app fSeq ∅ = h := by rw [app_graph dseqFn empty_mem_omega, hseq0]
  have hfSeq_appS : ∀ k, k ∈ omega V → app fSeq (succ k) = app (kRank h h) (app s k) := by
    intro k hk; rw [app_graph dseqFn (succ_mem_omega hk), hseqS k hk]
  have hfSeq_mem : ∀ n, n ∈ omega V → app fSeq n ∈ h' := by
    intro n hn; rw [app_graph dseqFn hn]; exact hseq_mem n hn
  have hfSeq_ord : ∀ n, n ∈ omega V → Ord (app fSeq n) :=
    fun n hn => oh'.mem (hfSeq_mem n hn)
  let B := repl (omega V) (sBetaVal h' fSeq)
  have hb_ord : ∀ n, n ∈ omega V → Ord (sBetaVal h' fSeq n) := ord_sBetaVal oh' hfSeq_ord
  let β := graph (omega V) (sBetaVal h' fSeq)
  let X2 := repl (omega V) (sBetaVal (app β ∅) β)
  let topOrd := bin (bin (succ (aboveSet B)) (succ (succ h'))) (succ (aboveSet X2))
  have otop : Ord topOrd := ord_bin (ord_bin (ord_aboveSet B).succ oh'.succ.succ) (ord_aboveSet X2).succ
  obtain ⟨ζ, cζ, htopζ, _⟩ := exists_closedLimit_above otop
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have habvζ : aboveSet B ∈ ζ := cζ.ord.mem_trans htopζ
    (mem_bin.mpr (.inl (mem_bin.mpr (.inl (self_mem_succ _)))))
  have hsh'ζ : succ h' ∈ ζ := cζ.ord.mem_trans htopζ
    (mem_bin.mpr (.inl (mem_bin.mpr (.inr (self_mem_succ _)))))
  have hX2ζ : aboveSet X2 ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (self_mem_succ _)))
  have hh'ζ : h' ∈ ζ := cζ.ord.mem_trans hsh'ζ (self_mem_succ h')
  have hhζ : h ∈ ζ := cζ.ord.mem_trans hh'ζ hh'
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hhζ dh
  have hh'M : h' ∈ vRank ζ := ord_mem_vRank cζ.ord hh'ζ
  have hhM : h ∈ vRank ζ := ord_mem_vRank cζ.ord hhζ
  have hb_in_ζ : ∀ n, n ∈ omega V → sBetaVal h' fSeq n ∈ ζ := fun n hn =>
    cζ.ord.mem_trans habvζ
      (mem_aboveSet (hb_ord n hn) ((mem_repl (sBetaVal_df h' fSeq)).mpr ⟨n, hn, rfl⟩))
  have hfSeq_in_ζ : ∀ n, n ∈ omega V → app fSeq n ∈ ζ := fun n hn =>
    cζ.ord.mem_trans hh'ζ (hfSeq_mem n hn)
  have hβ_fun : IsFun β (omega V) ζ := isFun_graph (sBetaVal_df h' fSeq) hb_in_ζ
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, hcof⟩ := pr.2 β ζ cζ hδζ hβ_fun hX2ζ
  obtain ⟨n₀, hn₀, _, hfix_n₀⟩ := hcof ∅ empty_mem_omega
  rw [app_graph (sBetaVal_df h' fSeq) hn₀] at hfix_n₀
  obtain ⟨hfixh', hfix_at_0⟩ :=
    sBetaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_in_ζ hb_in_ζ n₀ hn₀ hfix_n₀
  have hfixh : app j h = h := by
    have h0 := hfix_at_0 ∅ empty_mem_omega (fun _ u => (not_mem_empty _ u).elim)
    rwa [hfSeq_app0] at h0
  have hfix_rk : ∀ k, k ∈ omega V →
      app j (app (kRank h h) (app s k)) = app (kRank h h) (app s k) := by
    intro k hk
    obtain ⟨n, hn, hkn, hfix_n⟩ := hcof (succ k) (succ_mem_omega hk)
    rw [app_graph (sBetaVal_df h' fSeq) hn] at hfix_n
    have h1 := (sBetaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_in_ζ hb_in_ζ n hn hfix_n).2
      (succ k) (succ_mem_omega hk) hkn
    rwa [hfSeq_appS k hk] at h1
  have hfix_sh' : app j (succ h') = succ h' := by
    rw [ej.preserves_MT1 (MT.succ_mt cζ) hh'M, hfixh']
  have act' := ej.action_of_closedLimit cζ (cζ.succ_mem hh'M) hfix_sh'
  have tst := act'.tests oh'.succ (agree_refl _ _) (mem_succ.mpr (.inl hh')) hfixh
  have hfix_s : app j s = s := by
    apply tst.2 s ls
    intro k hk
    exact tst.fixed oh (th.kwf oh) (each k hk) (mem_succ.mpr (.inl (hrk_mem k hk))) (hfix_rk k hk)
  have hfix_sh : app j (succ h) = succ h := by
    rw [ej.preserves_MT1 (MT.succ_mt cζ) hhM, hfixh]
  have m : LowerMap (succ h) (localRecord (succ h)) j :=
    ej.lowerMap_of_closedLimit cζ oh.succ (cζ.succ_mem hhM) hfix_sh
  let f := graph (arena (succ h)) (app j)
  have d : T₁ (app j) := by definable
  have r : Agree (succ h) j f := fun _ hi => app_graph d hi
  have ht : f ∈ funcs (arena (succ h)) (arena (succ h)) :=
    mem_funcs.mpr (isFun_graph d m.closed)
  have hh := self_mem_succ h
  have live := (m.good oh.succ hh hfixh r).toRowGood oh
  have pass := m.passing oh.succ hh hfixh r (th.kwf oh) ls each hfix_s
  have hch := oh.mem_trans dh hcδ
  have moved : app f c ≠ c := by
    rw [r c (arena_ord oh.succ (oh.succ.mem_trans hh hch))]
    exact cp.2.1
  obtain ⟨mem, le⟩ := row_min oh ls (mem_rowMoves.mpr ⟨hch, f, ht, live, pass, moved⟩)
  obtain ⟨hr, w⟩ := mem_rowMoves.mp mem
  exact ⟨od.subset_mem (oh.mem hr) hcδ le, w⟩

theorem no_boundedCofinalFixCountableOrd : ¬ ∃ δ : V, BoundedCofinalFixCountableOrd δ := by
  rintro ⟨δ, pr⟩
  obtain ⟨h, d, e, oh, th, dh, md, me, kl, agree⟩ := pr.two_maps
  obtain ⟨b, s, w⟩ := build_series md me kl
  obtain ⟨xd, t, ht, g, pass, moved⟩ := pr.localWitness oh th dh w.list w.each
  have xh := oh.mem_trans dh xd
  have keep := w.fixes_move md me kl ht g pass xh
  rw [agree _ xd] at keep
  have val := (me.2.2.2.2.2 t ht g).2.2 _ xh
  have l := g.low _ xh
  have step := l.2.resolve_left (Ne.symm moved)
  have strict := me.2.2.2.1 _ xh _ l.1 step
  rw [val, keep] at strict
  exact mem_not_self _ strict

theorem no_boundedEventualFixCountableOrd : ¬ ∃ δ : V, BoundedEventualFixCountableOrd δ := by
  rintro ⟨δ, h⟩
  exact no_boundedCofinalFixCountableOrd ⟨δ, h.toBoundedCofinalFix⟩

theorem no_boundedAllFixCountableOrd : ¬ ∃ δ : V, BoundedAllFixCountableOrd δ := by
  rintro ⟨δ, h⟩
  exact no_boundedEventualFixCountableOrd ⟨δ, h.toBoundedEventualFix⟩

/-- `runSet`-free pure-`ZF` refutation of `BoundedCritCountableOrd` via `sPair` & `OrderTypeOmega`! -/
theorem no_boundedCritCountableOrd_via_sPair : ¬ ∃ δ : V, BoundedCritCountableOrd δ := by
  rintro ⟨δ, hb⟩
  exact no_boundedAllFixCountableOrd ⟨δ, hb.toBoundedAllFix⟩

end

theorem ModelsZFAxioms.no_boundedCofinalFixCountableOrd {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, BoundedCofinalFixCountableOrd δ := by
  letI := m.modelsZF.interface
  exact Bk.no_boundedCofinalFixCountableOrd

end Bk

#print axioms Bk.mem_gPair_succ_left
#print axioms Bk.sBetaVal_orderTypeOmega
#print axioms Bk.BoundedCritCountableOrd.toBoundedAllFix
#print axioms Bk.no_boundedCofinalFixCountableOrd
#print axioms Bk.ModelsZFAxioms.no_boundedCofinalFixCountableOrd
