import VLambdaPlusThreeCriticalTowerAndClosedRank
import OneExtendibleCanonicalFilterAndTransfiniteDCCliff

/-!
# Goldberg–Schlutzenberg Odd-Rank 2-Step Pullback Reconstruction, `π_2`-Injectivity,
# Suzuki Fixed-Parameter Undefinability Cliff, & Parameter-Rank Cliffs on `V_{λ+3}`
# (`Wave 60 Gen-170`, `LW-518`)

18th `first_order_zf/`-class End-to-End First-Order `ZF` Module.
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`** unless explicitly hypothesized in the Hartogs-`DC` cliff):

1. **Section 1 — Goldberg–Schlutzenberg (`arXiv:2006.01103`) Odd-Rank 2-Step Pullback Reconstruction
   of `j : V_{λ+3} ≺ V_{λ+3}` from `j ↾ V_{λ+2}` & Unconditional `π_2`-Injectivity**:
   - `gStar lam j := graph (vRank lam) (app j) ∈ V_{λ+1}`.
   - `hatLift lam g A := un (repl lam (fun ξ => app g (cap A (vRank ξ))))`.
   - `vLambdaPlusThree_hatLift_gStar_eq_app`: for every `A ∈ V_{λ+1}`,
     `hatLift lam (gStar lam j) A = app j A`.
   - `pullbackCodeFun lam X y := sep (vRank (succ lam)) (fun g => IsFun g (vRank lam) (vRank lam) ∧ sep (vRank (succ lam)) (fun A => hatLift lam g A ∈ y) ∈ X) ∈ V_{λ+2}`.
   - `vLambdaPlusThree_pullbackCode_push`: `app j (pullbackCodeFun lam X y) = pullbackCodeFun lam (app j X) (app j y)`.
   - Lossless rank-preserving flat-graph coding of `j₂ : V_{λ+2} → V_{λ+2}` directly into **`V_{λ+3}`**:
     `tagSub t u := bin (sing (op (succ (succ ∅)) t)) (repl u (op ∅)) ∈ V_{λ+1}`,
     `flatPair2 X Y := bin (repl X (tagSub ∅)) (repl Y (tagSub (succ ∅))) ∈ V_{λ+2}`,
     `flatGraph2 lam f := repl (vRank (succ (succ lam))) (fun X => flatPair2 X (app f X)) ∈ V_{λ+3}`,
     `decodeFlatGraph2 lam G` with `decodeFlatGraph2_flatGraph2`.
   - `vLambdaPlusThree_odd_rank_reconstructs_from_vRank_succ2`:
     `app j X = sep (vRank (succ (succ lam))) (fun y => gStar lam j ∈ app j (pullbackCodeFun lam X y))`
     and equivalently using ONLY the flat-coded restriction `J₂ := flatGraph2 lam (graph (vRank (succ (succ lam))) (app j)) ∈ V_{λ+3}`!
   - `vLambdaPlusThree_pi2_restriction_injective`: if `j, j' : V_{λ+3} ≺ V_{λ+3}` agree on `V_{λ+2}`,
     then `j` and `j'` agree on ALL of `V_{λ+3}`!
   - `vLambdaPlusThree_inner_model_generator_collapse`.
2. **Section 2 — Suzuki Fixed-Parameter Undefinability Cliff & Kunen / Transfinite Hartogs-`DC` Cliffs on `V_{λ+3}`**:
   - `no_vLambdaPlusThree_fixed_param_definable`: no first-order formula `φ(p₀, x, y)` with
     `app j p₀ = p₀` defines `app j x = y` on `V_{λ+3}`.
   - `no_vLambdaPlusThree_wellOrder_vRank_succ`, `no_vLambdaPlusThree_wellOrder_vRank_succ2`,
     `no_vLambdaPlusThree_wellOrder_vRank_succ3`.
   - `no_vLambdaPlusThree_transfiniteTreeDC_hartogs_vRank_succ`.
   - All `Bk.ModelsZFAxioms.*` lifts.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section VLambdaPlusThreePeriodicityAndInnerModelRigidity

variable {V : Type} [ZF V]

/-! ## Section 0: Small First-Order Preservation Helpers -/

private theorem elem_cap_map170 {M j a b : V} (hM : TransSet M) (ej : Elementary M j)
    (ha : a ∈ M) (hb : b ∈ M) (hc : cap a b ∈ M) (hjc : cap (app j a) (app j b) ∈ M) :
    app j (cap a b) = cap (app j a) (app j b) := by
  let v3 : Option Bool → V
    | none => cap a b
    | some true => a
    | some false => b
  have hv3 : ∀ i, v3 i ∈ M
    | none => hc
    | some true => ha
    | some false => hb
  let φ : Formula (Option Bool) :=
    Formula.all ((Formula.mem none (some none)).equiv
      ((Formula.mem none (some (some true))).and (Formula.mem none (some (some false)))))
  have hsat : φ.sat M v3 := by
    simp only [φ, Formula.sat, Formula.sat_equiv, extendEnv, v3]
    intro z _; exact mem_cap
  have hjsat := (ej.2 φ v3 hv3).mp hsat
  simp only [φ, Formula.sat, Formula.sat_equiv, extendEnv, v3] at hjsat
  apply ext; intro z; rw [mem_cap]
  by_cases hz : z ∈ M
  · exact hjsat z hz
  · constructor
    · intro hmem; exact (hz (hM _ (ej.1.app hc) z hmem)).elim
    · intro hmem; exact (hz (hM _ hjc z (mem_cap.mpr hmem))).elim

private theorem elem_op_mem_iff170 {M j x y f : V} (hM : TransSet M) (ej : Elementary M j)
    (hx : x ∈ M) (hy : y ∈ M) (hf : f ∈ M) :
    op x y ∈ f ↔ op (app j x) (app j y) ∈ app j f := by
  have hup := UP.opMem (fun (_ : V) (h : TransSet _) => h)
    (Γ := (Ctx.nil V).more.more.more)
    (x := fun _ i => i.1.1.2) (y := fun _ i => i.1.2) (g := fun _ i => i.2)
    UT.last.old.old UT.last.old UT.last
  let vU : (Ctx.nil V).more.more.more.I → Option Bool → V := fun i o =>
    match o with
    | none => i.2
    | some true => i.1.1.2
    | some false => i.1.2
  have hnU : NamesU vU := ⟨fun w hw => by
    rcases hw with rfl | ⟨w', hw', rfl⟩
    · exact ⟨none, fun _ => rfl⟩
    · rcases hw' with rfl | ⟨w'', hw'', rfl⟩
      · exact ⟨some false, fun _ => rfl⟩
      · rcases hw'' with rfl | ⟨_, hfalse, _⟩
        · exact ⟨some true, fun _ => rfl⟩
        · exact False.elim hfalse⟩
  obtain ⟨φ, hφ⟩ := hup.compile hnU
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more) ((((), x), y), f) :=
    (((InM.nil M ()).more hx).more hy).more hf
  have hiN : InM M (Γ := (Ctx.nil V).more.more.more) ((((), app j x), app j y), app j f) :=
    (((InM.nil M ()).more (ej.1.app hx)).more (ej.1.app hy)).more (ej.1.app hf)
  have hvM : ∀ o : Option Bool, vU ((((), x), y), f) o ∈ M
    | none => hf
    | some true => hx
    | some false => hy
  have hfun : (fun o => app j (vU ((((), x), y), f) o)) =
      vU ((((), app j x), app j y), app j f) := by
    funext o; cases o with | none => rfl | some b => cases b <;> rfl
  rw [← hφ M hM _ hiM, ← hφ M hM _ hiN, ← hfun]
  exact ej.2 φ _ hvM

private theorem ord_le_app_of_elem170 {M j β : V} (hM : TransSet M) (ej : Elementary M j)
    (oβ : Ord β) (hβM : β ∈ M) :
    ∀ ξ, ξ ∈ β → ξ ⊆ app j ξ := by
  refine oβ.induction (fun ξ => ξ ⊆ app j ξ) (by definable) ?_
  intro ξ hξ ih z hz
  have hξM : ξ ∈ M := hM _ hβM ξ hξ
  have hzM : z ∈ M := hM _ hξM z hz
  have oξ : Ord ξ := oβ.mem hξ
  have ojξ : Ord (app j ξ) := (ej.toElemEmb.ord_iff hM hM hξM).mp oξ
  have hz_lt : z ∈ app j z ∨ z = app j z := by
    have oz : Ord z := oξ.mem hz
    have ojz : Ord (app j z) := (ej.toElemEmb.ord_iff hM hM hzM).mp oz
    exact (oz.subset_iff ojz).mp (ih z hz)
  have hjz_lt : app j z ∈ app j ξ := (ej.toElemEmb.preserves hzM hξM).mp hz
  rcases hz_lt with hlt | heq
  · exact ojξ.mem_trans hjz_lt hlt
  · rw [heq]; exact hjz_lt

private theorem ord_crit_lt_app170 {M j κ : V} (hM : TransSet M) (ej : Elementary M j)
    (hκM : κ ∈ M) (cκ : CriticalAt j κ) :
    κ ∈ app j κ := by
  have ojκ : Ord (app j κ) := (ej.toElemEmb.ord_iff hM hM hκM).mp cκ.1
  rcases cκ.1.trichotomy ojκ with hlt | heq | hgt
  · exact hlt
  · exact (cκ.2.1 heq.symm).elim
  · have hfix := cκ.2.2 (app j κ) hgt
    have hinj : app j κ = κ := (ej.2 (Formula.eq true false) (env2 (app j κ) κ)
      (env2_in (ej.1.app hκM) hκM)).mpr hfix
    exact (cκ.2.1 hinj).elim

/-! ## Section 1: Lossless Rank-Preserving Flat-Graph Coding of `j₂ : V_{λ+2} → V_{λ+2}` in `V_{λ+3}` -/

/-- Tagged encoding `tagSub t u := {⟨2, t⟩} ∪ ({0} × u)` mapping `{0, 1} × V_{λ+1} ↪ V_{λ+1}`
    for any limit ordinal `lam > ω`. -/
def tagSub (t u : V) : V :=
  bin (up (op (succ (succ ∅)) t) (op (succ (succ ∅)) t)) (repl u (op ∅))

theorem tagSub_df {Γ : Ctx V} {t u : Γ.I → V} (dt : DT Γ t) (du : DT Γ u) :
    DT Γ (fun i => tagSub (t i) (u i)) := by
  unfold tagSub; definable

private theorem two_ne_zero170 : (succ (succ (∅ : V))) ≠ ∅ :=
  fun h => not_mem_empty ∅ (h ▸ (ord_empty.succ.succ.mem_trans (self_mem_succ (succ ∅)) (self_mem_succ ∅)))

private theorem zero_ne_one170 : (∅ : V) ≠ succ ∅ :=
  fun h => not_mem_empty ∅ (h.symm ▸ self_mem_succ ∅)

private theorem mem_self_up {a x : V} : x ∈ up a a ↔ x = a := by
  rw [mem_up]; exact ⟨fun h => h.elim id id, fun h => Or.inl h⟩

theorem tagSub_mem_vRank_succ {lam t u : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ht : t ∈ vRank lam) (hu : u ∈ vRank (succ lam)) :
    tagSub t u ∈ vRank (succ lam) := by
  have h0 : (∅ : V) ∈ vRank lam := ord_mem_vRank olam (olam.mem_trans hω empty_mem_omega)
  have h2 : succ (succ ∅) ∈ vRank lam :=
    ord_mem_vRank olam (olam.mem_trans hω (succ_mem_omega (succ_mem_omega empty_mem_omega)))
  have hu' : u ⊆ vRank lam := (mem_vRank_succ_iff olam).mp hu
  refine (mem_vRank_succ_iff olam).mpr fun z hz => ?_
  unfold tagSub at hz
  rcases mem_bin.mp hz with hz1 | hz2
  · rw [mem_self_up.mp hz1]
    exact vRank_limit_op olam hω hlim h2 ht
  · obtain ⟨w, hw, rfl⟩ := (mem_repl (by definable)).mp hz2
    exact vRank_limit_op olam hω hlim h0 (hu' w hw)

theorem tagSub_inj {t₁ u₁ t₂ u₂ : V} (h : tagSub t₁ u₁ = tagSub t₂ u₂) :
    t₁ = t₂ ∧ u₁ = u₂ := by
  have ht : t₁ = t₂ := by
    have hmem : op (succ (succ ∅)) t₁ ∈ tagSub t₂ u₂ := by
      rw [← h]; unfold tagSub
      exact mem_bin.mpr (.inl (mem_self_up.mpr rfl))
    unfold tagSub at hmem
    rcases mem_bin.mp hmem with h1 | h2
    · exact (op_inj (mem_self_up.mp h1)).2
    · obtain ⟨_, _, heq⟩ := (mem_repl (by definable)).mp h2
      exact (two_ne_zero170 (op_inj heq).1).elim
  have hu : u₁ = u₂ := by
    apply ext; intro w
    have hiff : op ∅ w ∈ tagSub t₁ u₁ ↔ op ∅ w ∈ tagSub t₂ u₂ := h ▸ Iff.rfl
    constructor
    · intro hw
      have hm : op ∅ w ∈ tagSub t₂ u₂ :=
        hiff.mp (mem_bin.mpr (.inr ((mem_repl (by definable)).mpr ⟨w, hw, rfl⟩)))
      rcases mem_bin.mp hm with h1 | h2
      · exact (two_ne_zero170 (op_inj (mem_self_up.mp h1)).1.symm).elim
      · obtain ⟨w', hw', heq⟩ := (mem_repl (by definable)).mp h2
        exact (op_inj heq).2 ▸ hw'
    · intro hw
      have hm : op ∅ w ∈ tagSub t₁ u₁ :=
        hiff.mpr (mem_bin.mpr (.inr ((mem_repl (by definable)).mpr ⟨w, hw, rfl⟩)))
      rcases mem_bin.mp hm with h1 | h2
      · exact (two_ne_zero170 (op_inj (mem_self_up.mp h1)).1.symm).elim
      · obtain ⟨w', hw', heq⟩ := (mem_repl (by definable)).mp h2
        exact (op_inj heq).2 ▸ hw'
  exact ⟨ht, hu⟩

/-- Rank-preserving flat pair `flatPair2 X Y ∈ V_{λ+2}` for `X, Y ∈ V_{λ+2}`. -/
def flatPair2 (X Y : V) : V :=
  bin (repl X (tagSub ∅)) (repl Y (tagSub (succ ∅)))

theorem flatPair2_df {Γ : Ctx V} {X Y : Γ.I → V} (dX : DT Γ X) (dY : DT Γ Y) :
    DT Γ (fun i => flatPair2 (X i) (Y i)) := by
  unfold flatPair2 tagSub; definable

theorem flatPair2_mem_vRank_succ2 {lam X Y : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (hX : X ∈ vRank (succ (succ lam))) (hY : Y ∈ vRank (succ (succ lam))) :
    flatPair2 X Y ∈ vRank (succ (succ lam)) := by
  have h0 : (∅ : V) ∈ vRank lam := ord_mem_vRank olam (olam.mem_trans hω empty_mem_omega)
  have h1 : succ ∅ ∈ vRank lam :=
    ord_mem_vRank olam (olam.mem_trans hω (succ_mem_omega empty_mem_omega))
  have hX' : X ⊆ vRank (succ lam) := (mem_vRank_succ_iff olam.succ).mp hX
  have hY' : Y ⊆ vRank (succ lam) := (mem_vRank_succ_iff olam.succ).mp hY
  have dt0 : T₁ (tagSub (∅ : V)) := fun dx => tagSub_df (by definable) dx
  have dt1 : T₁ (tagSub (succ (∅ : V))) := fun dx => tagSub_df (by definable) dx
  refine (mem_vRank_succ_iff olam.succ).mpr fun z hz => ?_
  unfold flatPair2 at hz
  rcases mem_bin.mp hz with hL | hR
  · obtain ⟨u, hu, rfl⟩ := (mem_repl dt0).mp hL
    exact tagSub_mem_vRank_succ olam hω hlim h0 (hX' u hu)
  · obtain ⟨v, hv, rfl⟩ := (mem_repl dt1).mp hR
    exact tagSub_mem_vRank_succ olam hω hlim h1 (hY' v hv)

theorem flatPair2_inj {X₁ Y₁ X₂ Y₂ : V} (h : flatPair2 X₁ Y₁ = flatPair2 X₂ Y₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ := by
  have dt0 : T₁ (tagSub (∅ : V)) := fun dx => tagSub_df (by definable) dx
  have dt1 : T₁ (tagSub (succ (∅ : V))) := fun dx => tagSub_df (by definable) dx
  have hX : X₁ = X₂ := by
    apply ext; intro u
    have hiff : tagSub ∅ u ∈ flatPair2 X₁ Y₁ ↔ tagSub ∅ u ∈ flatPair2 X₂ Y₂ := h ▸ Iff.rfl
    constructor
    · intro hu
      have hm : tagSub ∅ u ∈ flatPair2 X₂ Y₂ :=
        hiff.mp (mem_bin.mpr (.inl ((mem_repl dt0).mpr ⟨u, hu, rfl⟩)))
      rcases mem_bin.mp hm with hL | hR
      · obtain ⟨u', hu', heq⟩ := (mem_repl dt0).mp hL
        exact (tagSub_inj heq).2 ▸ hu'
      · obtain ⟨_, _, heq⟩ := (mem_repl dt1).mp hR
        exact (zero_ne_one170 (tagSub_inj heq).1).elim
    · intro hu
      have hm : tagSub ∅ u ∈ flatPair2 X₁ Y₁ :=
        hiff.mpr (mem_bin.mpr (.inl ((mem_repl dt0).mpr ⟨u, hu, rfl⟩)))
      rcases mem_bin.mp hm with hL | hR
      · obtain ⟨u', hu', heq⟩ := (mem_repl dt0).mp hL
        exact (tagSub_inj heq).2 ▸ hu'
      · obtain ⟨_, _, heq⟩ := (mem_repl dt1).mp hR
        exact (zero_ne_one170 (tagSub_inj heq).1).elim
  have hY : Y₁ = Y₂ := by
    apply ext; intro v
    have hiff : tagSub (succ ∅) v ∈ flatPair2 X₁ Y₁ ↔ tagSub (succ ∅) v ∈ flatPair2 X₂ Y₂ :=
      h ▸ Iff.rfl
    constructor
    · intro hv
      have hm : tagSub (succ ∅) v ∈ flatPair2 X₂ Y₂ :=
        hiff.mp (mem_bin.mpr (.inr ((mem_repl dt1).mpr ⟨v, hv, rfl⟩)))
      rcases mem_bin.mp hm with hL | hR
      · obtain ⟨_, _, heq⟩ := (mem_repl dt0).mp hL
        exact (zero_ne_one170 (tagSub_inj heq).1.symm).elim
      · obtain ⟨v', hv', heq⟩ := (mem_repl dt1).mp hR
        exact (tagSub_inj heq).2 ▸ hv'
    · intro hv
      have hm : tagSub (succ ∅) v ∈ flatPair2 X₁ Y₁ :=
        hiff.mpr (mem_bin.mpr (.inr ((mem_repl dt1).mpr ⟨v, hv, rfl⟩)))
      rcases mem_bin.mp hm with hL | hR
      · obtain ⟨_, _, heq⟩ := (mem_repl dt0).mp hL
        exact (zero_ne_one170 (tagSub_inj heq).1.symm).elim
      · obtain ⟨v', hv', heq⟩ := (mem_repl dt1).mp hR
        exact (tagSub_inj heq).2 ▸ hv'
  exact ⟨hX, hY⟩

/-- Lossless rank-preserving flat graph `flatGraph2 lam f ∈ V_{λ+3}` of `f : V_{λ+2} → V_{λ+2}`! -/
def flatGraph2 (lam f : V) : V :=
  repl (vRank (succ (succ lam))) (fun X => flatPair2 X (app f X))

/-- Lossless decoder recovering `f : V_{λ+2} → V_{λ+2}` from `flatGraph2 lam f ∈ V_{λ+3}`. -/
def decodeFlatGraph2 (lam G : V) : V :=
  sep (un (repl (vRank (succ (succ lam))) (fun X =>
    repl (vRank (succ (succ lam))) (fun Y => op X Y))))
    (fun p => ∃ X, X ∈ vRank (succ (succ lam)) ∧ ∃ Y, Y ∈ vRank (succ (succ lam)) ∧
      p = op X Y ∧ flatPair2 X Y ∈ G)

theorem flatGraph2_mem_vRank_succ3 {lam f : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (hf : IsFun f (vRank (succ (succ lam))) (vRank (succ (succ lam)))) :
    flatGraph2 lam f ∈ vRank (succ (succ (succ lam))) := by
  have dfp : T₁ (fun X => flatPair2 X (app f X)) :=
    fun dX => flatPair2_df dX (by definable)
  refine (mem_vRank_succ_iff olam.succ.succ).mpr fun z hz => ?_
  obtain ⟨X, hX, rfl⟩ := (mem_repl dfp).mp hz
  exact flatPair2_mem_vRank_succ2 olam hω hlim hX (hf.2 X hX)

theorem decodeFlatGraph2_flatGraph2 {lam f : V}
    (hf : IsFun f (vRank (succ (succ lam))) (vRank (succ (succ lam)))) :
    decodeFlatGraph2 lam (flatGraph2 lam f) = f := by
  have dfp : T₁ (fun X => flatPair2 X (app f X)) :=
    fun dX => flatPair2_df dX (by definable)
  apply ext; intro p
  unfold decodeFlatGraph2
  rw [mem_sep (by unfold flatPair2 tagSub; definable)]
  constructor
  · rintro ⟨_, X, hX, Y, _, rfl, hG⟩
    obtain ⟨X', hX', heq⟩ := (mem_repl dfp).mp hG
    obtain ⟨rfl, rfl⟩ := flatPair2_inj heq
    exact hf.1.symm ▸ (mem_graph (by definable)).mpr ⟨X, hX, by rw [app_graph (by definable) hX]⟩
  · intro hp
    obtain ⟨X, hX, rfl⟩ := (mem_graph (by definable)).mp (hf.1 ▸ hp)
    refine ⟨mem_un.mpr ⟨repl (vRank (succ (succ lam))) (fun Y => op X Y),
        (mem_repl (by definable)).mpr ⟨X, hX, rfl⟩,
        (mem_repl (by definable)).mpr ⟨app f X, hf.2 X hX, rfl⟩⟩,
      X, hX, app f X, hf.2 X hX, rfl,
      (mem_repl dfp).mpr ⟨X, hX, rfl⟩⟩

/-! ## Section 2: Goldberg–Schlutzenberg (`arXiv:2006.01103`) Odd-Rank 2-Step Pullback Reconstruction
    of `j : V_{λ+3} ≺ V_{λ+3}` from `j ↾ V_{λ+2}` & Unconditional `π_2`-Injectivity -/

/-- `gStar lam j := graph (vRank lam) (app j) ∈ V_{λ+1}`. -/
def gStar (lam j : V) : V :=
  graph (vRank lam) (app j)

/-- 1-rank continuous lift `hatLift lam g A := ⋃_{ξ ∈ lam} g(A ∩ V_ξ)`. -/
def hatLift (lam g A : V) : V :=
  un (repl lam (fun ξ => app g (cap A (vRank ξ))))

theorem hatLift_df {Γ : Ctx V} {lam g A : Γ.I → V}
    (dlam : DT Γ lam) (dg : DT Γ g) (dA : DT Γ A) :
    DT Γ (fun i => hatLift (lam i) (g i) (A i)) := by
  unfold hatLift; definable

/-- Functional-guarded 2nd-rank pullback code for `X ∈ V_{λ+3}` and `y ∈ V_{λ+2}`:
    `pullbackCodeFun lam X y ∈ V_{λ+2}`. -/
def pullbackCodeFun (lam X y : V) : V :=
  sep (vRank (succ lam)) (fun g =>
    IsFun g (vRank lam) (vRank lam) ∧
    sep (vRank (succ lam)) (fun A => hatLift lam g A ∈ y) ∈ X)

theorem pullbackCodeFun_df {Γ : Ctx V} {lam X y : Γ.I → V}
    (dlam : DT Γ lam) (dX : DT Γ X) (dy : DT Γ y) :
    DT Γ (fun i => pullbackCodeFun (lam i) (X i) (y i)) := by
  unfold pullbackCodeFun IsFun hatLift; definable

theorem pullbackCodeFun_mem_vRank_succ2 {lam X y : V} (olam : Ord lam) :
    pullbackCodeFun lam X y ∈ vRank (succ (succ lam)) :=
  (mem_vRank_succ_iff olam.succ).mpr fun _ hg =>
    ((mem_sep (by unfold IsFun hatLift; definable)).mp hg).1

/-- Helper: `vTable ξ ∈ vRank (succ ξ)` for every limit ordinal `ξ`. -/
private theorem vTable_limit_mem_vRank_succ170 {ξ : V} (oξ : Ord ξ)
    (hlim : ∀ η, η ∈ ξ → succ η ∈ ξ) :
    vTable ξ ∈ vRank (succ ξ) := by
  rw [mem_vRank_succ_iff oξ]
  have dt : T₁ (recVal ξ (fun x y => x ∈ y) vStep) :=
    defRecVal _ (by definable) vStep_df
  intro z hz
  obtain ⟨η, hη, rfl⟩ := (mem_graph dt).mp hz
  have hη_eq : recVal ξ (fun x y => x ∈ y) vStep η = vRank η := by
    rw [← app_recGraph (by definable) vStep_df hη]
    exact vTable_agree oξ (oξ.mem hη).succ hη (self_mem_succ η)
  rw [hη_eq]
  have oη : Ord η := oξ.mem hη
  have hs1 : succ η ∈ ξ := hlim η hη
  have hs2 : succ (succ η) ∈ ξ := hlim _ hs1
  have hs3 : succ (succ (succ η)) ∈ ξ := hlim _ hs2
  have hη_in : η ∈ vRank (succ η) := ord_mem_vRank oη.succ (self_mem_succ η)
  have hvη_in : vRank η ∈ vRank (succ η) := vRank_mem_vRank oη.succ (self_mem_succ η)
  have hop_in : op η (vRank η) ∈ vRank (succ (succ (succ η))) := by
    have h1 : up η η ∈ vRank (succ (succ η)) := by
      rw [mem_vRank_succ_iff oη.succ]
      intro w hw; rcases mem_up.mp hw with rfl | rfl <;> exact hη_in
    have h2 : up η (vRank η) ∈ vRank (succ (succ η)) := by
      rw [mem_vRank_succ_iff oη.succ]
      intro w hw; rcases mem_up.mp hw with rfl | rfl
      · exact hη_in
      · exact hvη_in
    rw [mem_vRank_succ_iff oη.succ.succ]
    intro w hw; rcases mem_up.mp hw with rfl | rfl
    · exact h1
    · exact h2
  exact vRank_mono_mem oξ hs3 _ hop_in

/-- Helper: `op η y ∈ vTable ξ ↔ y = vRank η` for `η ∈ ξ`. -/
private theorem op_mem_vTable_iff170 {ξ η y : V} (oξ : Ord ξ) (hη : η ∈ ξ) :
    op η y ∈ vTable ξ ↔ y = vRank η := by
  have dt : T₁ (recVal ξ (fun x y => x ∈ y) vStep) :=
    defRecVal _ (by definable) vStep_df
  constructor
  · intro ho
    obtain ⟨δ, hδ, heq⟩ := (mem_graph dt).mp ho
    obtain ⟨h1, h2⟩ := op_inj heq
    have hδ_eq : δ = η := h1.symm
    rw [hδ_eq] at hδ h2
    have hval : recVal ξ (fun x y => x ∈ y) vStep η = vRank η := by
      rw [← app_recGraph (by definable) vStep_df hδ]
      exact vTable_agree oξ (oξ.mem hδ).succ hδ (self_mem_succ η)
    exact h2.trans hval
  · rintro rfl
    have hmem := (mem_graph dt).mpr ⟨η, hη, rfl⟩
    have heq : recVal ξ (fun x y => x ∈ y) vStep η = vRank η := by
      rw [← app_recGraph (by definable) vStep_df hη]
      exact vTable_agree oξ (oξ.mem hη).succ hη (self_mem_succ η)
    rwa [heq] at hmem

private def IsVTableEq170 (M ξ f : V) : Prop :=
  (∀ η, η ∈ ξ → ∃ y, y ∈ M ∧ op η y ∈ f) ∧
  (∀ η, η ∈ ξ → ∀ y₁, y₁ ∈ M → ∀ y₂, y₂ ∈ M → op η y₁ ∈ f → op η y₂ ∈ f → y₁ = y₂) ∧
  (∀ η, η ∈ ξ → ∀ y, y ∈ M → op η y ∈ f →
    ∀ z, z ∈ M → (z ∈ y ↔ ∃ γ, γ ∈ η ∧ ∃ w, w ∈ M ∧ op γ w ∈ f ∧ z ⊆ w)) ∧
  (∀ p, p ∈ f → ∃ η, η ∈ ξ ∧ ∃ y, y ∈ M ∧ p = op η y)

private theorem UP.isVTableEq170 :
    UP (TransSet (V := V)) (Ctx.nil V).more.more (fun M (((), ξ), f) => IsVTableEq170 M ξ f) := by
  have hC : ∀ M : V, TransSet M → TransSet M := fun _ h => h
  have dξ : UT (TransSet (V := V)) (Ctx.nil V).more.more (fun _ i => i.1.2) := UT.last.old
  have df : UT (TransSet (V := V)) (Ctx.nil V).more.more (fun _ i => i.2) := UT.last
  refine .and ?_ (.and ?_ (.and ?_ ?_))
  · exact UP.ball hC dξ (.ex (UP.opMem hC UT.last.old .last df.old.old))
  · exact UP.ball hC dξ (.all (.all (.imp (UP.opMem hC UT.last.old.old UT.last.old df.old.old.old)
      (.imp (UP.opMem hC UT.last.old.old .last df.old.old.old) (.eq UT.last.old .last)))))
  · exact UP.ball hC dξ (.all (.imp (UP.opMem hC UT.last.old .last df.old.old)
      (.all (.iff (.mem .last UT.last.old)
        (UP.bex hC UT.last.old.old (.ex (.and
          (UP.opMem hC UT.last.old .last df.old.old.old.old.old)
          (UT.sub hC UT.last.old.old .last))))))))
  · exact UP.ball hC df (UP.bex hC dξ.old (.ex (UP.isOp hC UT.last.old .last UT.last.old.old)))

/-- For `Elementary (vRank (succ (succ (succ lam)))) j` with limit `lam > ω`,
    `app j (vTable lam) = vTable lam` AND `∀ ξ ∈ lam, app j (vRank ξ) = vRank (app j ξ)`! -/
private theorem vPlusThree_fixes_vTable_and_maps_vRank {lam j : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j) :
    app j (vTable lam) = vTable lam ∧
    ∀ ξ, ξ ∈ lam → app j (vRank ξ) = vRank (app j ξ) := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hslam_in3 : succ lam ∈ succ (succ (succ lam)) :=
    mem_succ.mpr (.inl (self_mem_succ (succ lam)))
  have hlam_in3 : lam ∈ succ (succ (succ lam)) :=
    o3.mem_trans hslam_in3 (self_mem_succ lam)
  have hlamM : lam ∈ vRank (succ (succ (succ lam))) := ord_mem_vRank o3 hlam_in3
  have htM : vTable lam ∈ vRank (succ (succ (succ lam))) :=
    vRank_mono_sub olam.succ o3 (fun z hz => by
      rcases mem_succ.mp hz with hlt | rfl
      · exact o3.mem_trans hlam_in3 hlt
      · exact hlam_in3) _ (vTable_limit_mem_vRank_succ170 olam hlim)
  obtain ⟨_, _, hlam_fix, _, _, _, _, _, _, _, _, _⟩ :=
    vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej
  have hsrc : IsVTableEq170 (vRank (succ (succ (succ lam)))) lam (vTable lam) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro η hη
      exact ⟨vRank η, vRank_mem_vRank o3 (o3.mem_trans hlam_in3 hη),
        (op_mem_vTable_iff170 olam hη).mpr rfl⟩
    · intro η hη y₁ _ y₂ _ h1 h2
      rw [(op_mem_vTable_iff170 olam hη).mp h1, (op_mem_vTable_iff170 olam hη).mp h2]
    · intro η hη y _ hy z _
      rw [(op_mem_vTable_iff170 olam hη).mp hy, mem_vRank_iff (olam.mem hη)]
      constructor
      · rintro ⟨γ, hγ, hsub⟩
        have hγl : γ ∈ lam := olam.mem_trans hη hγ
        exact ⟨γ, hγ, vRank γ, vRank_mem_vRank o3 (o3.mem_trans hlam_in3 hγl),
          (op_mem_vTable_iff170 olam hγl).mpr rfl, hsub⟩
      · rintro ⟨γ, hγ, w, _, hw, hsub⟩
        rw [(op_mem_vTable_iff170 olam (olam.mem_trans hη hγ)).mp hw] at hsub
        exact ⟨γ, hγ, hsub⟩
    · intro p hp
      have dt : T₁ (recVal lam (fun x y => x ∈ y) vStep) :=
        defRecVal _ (by definable) vStep_df
      obtain ⟨η, hη, rfl⟩ := (mem_graph dt).mp hp
      have hval : recVal lam (fun x y => x ∈ y) vStep η = vRank η := by
        rw [← app_recGraph (by definable) vStep_df hη]
        exact vTable_agree olam (olam.mem hη).succ hη (self_mem_succ η)
      exact ⟨η, hη, vRank η, vRank_mem_vRank o3 (o3.mem_trans hlam_in3 hη), by rw [hval]⟩
  have hdst : IsVTableEq170 (vRank (succ (succ (succ lam)))) (app j lam) (app j (vTable lam)) :=
    (UP.emb2 UP.isVTableEq170 hM hM ej.toElemEmb hlamM htM).mp hsrc
  rw [hlam_fix] at hdst
  have hiff : ∀ η, η ∈ lam → ∀ y, y ∈ vRank (succ (succ (succ lam))) →
      (op η y ∈ app j (vTable lam) ↔ y = vRank η) := by
    refine olam.induction (fun η => ∀ y, y ∈ vRank (succ (succ (succ lam))) →
      (op η y ∈ app j (vTable lam) ↔ y = vRank η)) (by definable) ?_
    intro η hη ih y hyM
    constructor
    · intro ho
      apply ext; intro z
      constructor
      · intro hzy
        have hzM : z ∈ vRank (succ (succ (succ lam))) := hM _ hyM z hzy
        obtain ⟨γ, hγ, w, hwM, hw, hsub⟩ := (hdst.2.2.1 η hη y hyM ho z hzM).mp hzy
        rw [(ih γ hγ w hwM).mp hw] at hsub
        exact (mem_vRank_iff (olam.mem hη)).mpr ⟨γ, hγ, hsub⟩
      · intro hzv
        obtain ⟨γ, hγ, hsub⟩ := (mem_vRank_iff (olam.mem hη)).mp hzv
        have hγl : γ ∈ lam := olam.mem_trans hη hγ
        have hvγM : vRank γ ∈ vRank (succ (succ (succ lam))) :=
          vRank_mem_vRank o3 (o3.mem_trans hlam_in3 hγl)
        have hzM : z ∈ vRank (succ (succ (succ lam))) :=
          hM _ (vRank_mem_vRank o3 (o3.mem_trans hlam_in3 (hlim γ hγl))) z
            ((mem_vRank_succ_iff (olam.mem hγl)).mpr hsub)
        exact (hdst.2.2.1 η hη y hyM ho z hzM).mpr
          ⟨γ, hγ, vRank γ, hvγM, (ih γ hγ _ hvγM).mpr rfl, hsub⟩
    · rintro rfl
      obtain ⟨w, hwM, hw⟩ := hdst.1 η hη
      have hw_eq : w = vRank η := by
        apply ext; intro z
        constructor
        · intro hzw
          have hzM : z ∈ vRank (succ (succ (succ lam))) := hM _ hwM z hzw
          obtain ⟨γ, hγ, u, huM, hu, hsub⟩ := (hdst.2.2.1 η hη w hwM hw z hzM).mp hzw
          rw [(ih γ hγ u huM).mp hu] at hsub
          exact (mem_vRank_iff (olam.mem hη)).mpr ⟨γ, hγ, hsub⟩
        · intro hzv
          obtain ⟨γ, hγ, hsub⟩ := (mem_vRank_iff (olam.mem hη)).mp hzv
          have hγl : γ ∈ lam := olam.mem_trans hη hγ
          have hvγM : vRank γ ∈ vRank (succ (succ (succ lam))) :=
            vRank_mem_vRank o3 (o3.mem_trans hlam_in3 hγl)
          have hzM : z ∈ vRank (succ (succ (succ lam))) :=
            hM _ (vRank_mem_vRank o3 (o3.mem_trans hlam_in3 (hlim γ hγl))) z
              ((mem_vRank_succ_iff (olam.mem hγl)).mpr hsub)
          exact (hdst.2.2.1 η hη w hwM hw z hzM).mpr
            ⟨γ, hγ, vRank γ, hvγM, (ih γ hγ _ hvγM).mpr rfl, hsub⟩
      rwa [← hw_eq]
  have ht_fix : app j (vTable lam) = vTable lam := by
    apply ext; intro p
    constructor
    · intro hp
      obtain ⟨η, hη, y, hyM, rfl⟩ := hdst.2.2.2 p hp
      exact (op_mem_vTable_iff170 olam hη).mpr ((hiff η hη y hyM).mp hp)
    · intro hp
      obtain ⟨η, hη, y, hyM, rfl⟩ := hsrc.2.2.2 p hp
      exact (hiff η hη y hyM).mpr ((op_mem_vTable_iff170 olam hη).mp hp)
  refine ⟨ht_fix, fun ξ hξ => ?_⟩
  have hξM : ξ ∈ vRank (succ (succ (succ lam))) := ord_mem_vRank o3 (o3.mem_trans hlam_in3 hξ)
  have hvξM : vRank ξ ∈ vRank (succ (succ (succ lam))) :=
    vRank_mem_vRank o3 (o3.mem_trans hlam_in3 hξ)
  have hjξl : app j ξ ∈ lam := by
    have h := (ej.toElemEmb.preserves hξM hlamM).mp hξ
    rwa [hlam_fix] at h
  have hop_in : op ξ (vRank ξ) ∈ vTable lam := (op_mem_vTable_iff170 olam hξ).mpr rfl
  have hjop : op (app j ξ) (app j (vRank ξ)) ∈ vTable lam := by
    have h := (elem_op_mem_iff170 hM ej hξM hvξM htM).mp hop_in
    rwa [ht_fix] at h
  exact (op_mem_vTable_iff170 olam hjξl).mp hjop

/-- **Theorem 1.1 (`vLambdaPlusThree_hatLift_gStar_eq_app`)**:
    For every `A ∈ V_{λ+1}`, `hatLift lam (gStar lam j) A = app j A`! -/
theorem vLambdaPlusThree_hatLift_gStar_eq_app {lam j A : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (hA : A ∈ vRank (succ lam)) :
    hatLift lam (gStar lam j) A = app j A := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hslam_in3 : succ lam ∈ succ (succ (succ lam)) :=
    mem_succ.mpr (.inl (self_mem_succ (succ lam)))
  have hlam_in3 : lam ∈ succ (succ (succ lam)) :=
    o3.mem_trans hslam_in3 (self_mem_succ lam)
  have hlamM : lam ∈ vRank (succ (succ (succ lam))) := ord_mem_vRank o3 hlam_in3
  have hv1M : vRank (succ lam) ∈ vRank (succ (succ (succ lam))) := vRank_mem_vRank o3 hslam_in3
  have hAM : A ∈ vRank (succ (succ (succ lam))) := hM _ hv1M A hA
  obtain ⟨_, _, hlam_fix, _, hv1_fix, _, _, _, _, _, _, _⟩ :=
    vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej
  obtain ⟨_, hv_map⟩ := vPlusThree_fixes_vTable_and_maps_vRank olam hω hlim ej
  have hjA_mem : app j A ∈ vRank (succ lam) := by
    have h := (ej.toElemEmb.preserves hAM hv1M).mp hA
    rwa [hv1_fix] at h
  have hjA_sub : app j A ⊆ vRank lam := (mem_vRank_succ_iff olam).mp hjA_mem
  have hterm : ∀ ξ, ξ ∈ lam →
      app (gStar lam j) (cap A (vRank ξ)) = cap (app j A) (vRank (app j ξ)) := by
    intro ξ hξ
    have hcap_in : cap A (vRank ξ) ∈ vRank lam :=
      vRank_mono_mem olam (hlim ξ hξ) _
        ((mem_vRank_succ_iff (olam.mem hξ)).mpr fun z hz => (mem_cap.mp hz).2)
    have hcapM : cap A (vRank ξ) ∈ vRank (succ (succ (succ lam))) :=
      hM _ (vRank_mem_vRank o3 hlam_in3) _ hcap_in
    have hvξM : vRank ξ ∈ vRank (succ (succ (succ lam))) :=
      vRank_mem_vRank o3 (o3.mem_trans hlam_in3 hξ)
    have hjξl : app j ξ ∈ lam := by
      have h := (ej.toElemEmb.preserves (ord_mem_vRank o3 (o3.mem_trans hlam_in3 hξ)) hlamM).mp hξ
      rwa [hlam_fix] at h
    have hjcap_sub : cap (app j A) (vRank (app j ξ)) ⊆ vRank (app j ξ) :=
      fun z hz => (mem_cap.mp hz).2
    have hjcap_in : cap (app j A) (app j (vRank ξ)) ∈ vRank (succ (succ (succ lam))) := by
      rw [hv_map ξ hξ]
      have h1 : cap (app j A) (vRank (app j ξ)) ∈ vRank (succ (app j ξ)) :=
        (mem_vRank_succ_iff (olam.mem hjξl)).mpr hjcap_sub
      exact hM _ (vRank_mem_vRank o3 hlam_in3) _ (vRank_mono_mem olam (hlim (app j ξ) hjξl) _ h1)
    show app (graph (vRank lam) (app j)) (cap A (vRank ξ)) = cap (app j A) (vRank (app j ξ))
    rw [app_graph (by definable) hcap_in, elem_cap_map170 hM ej hAM hvξM hcapM hjcap_in, hv_map ξ hξ]
  apply ext; intro z
  unfold hatLift
  rw [mem_un]
  constructor
  · rintro ⟨w, hw, hzw⟩
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by definable)).mp hw
    rw [hterm ξ hξ] at hzw
    exact (mem_cap.mp hzw).1
  · intro hzjA
    have hzv : z ∈ vRank lam := hjA_sub z hzjA
    obtain ⟨ξ, hξ, hzsub⟩ := (mem_vRank_iff olam).mp hzv
    have hsξ : succ ξ ∈ lam := hlim ξ hξ
    have hjsξ_l : app j (succ ξ) ∈ lam := by
      have h := (ej.toElemEmb.preserves (ord_mem_vRank o3 (o3.mem_trans hlam_in3 hsξ)) hlamM).mp hsξ
      rwa [hlam_fix] at h
    have hle : succ ξ ⊆ app j (succ ξ) :=
      ord_le_app_of_elem170 hM ej olam hlamM (succ ξ) hsξ
    have hz_in : z ∈ vRank (app j (succ ξ)) :=
      vRank_mono_sub (olam.mem hsξ) (olam.mem hjsξ_l) hle z
        ((mem_vRank_succ_iff (olam.mem hξ)).mpr hzsub)
    refine ⟨app (gStar lam j) (cap A (vRank (succ ξ))),
      (mem_repl (by definable)).mpr ⟨succ ξ, hsξ, rfl⟩, ?_⟩
    rw [hterm (succ ξ) hsξ]
    exact mem_cap.mpr ⟨hzjA, hz_in⟩

/-! ### `UP TransSet` Encoding of `pullbackCodeFun` for Elementarity Push -/

private def IsHatLiftM170 (M lam vt g A H : V) : Prop :=
  ∀ z, z ∈ M → (z ∈ H ↔
    ∃ ξ, ξ ∈ lam ∧ ∃ vξ, vξ ∈ M ∧ op ξ vξ ∈ vt ∧
      ∃ c, c ∈ M ∧ (∀ u, u ∈ M → (u ∈ c ↔ u ∈ A ∧ u ∈ vξ)) ∧
        ∃ w, w ∈ M ∧ op c w ∈ g ∧ z ∈ w)

private def IsFunM170 (_ V0 g : V) : Prop :=
  (∀ p, p ∈ g → ∃ x, x ∈ V0 ∧ ∃ y, y ∈ V0 ∧ p = op x y) ∧
  (∀ x, x ∈ V0 → ∃ y, y ∈ V0 ∧ op x y ∈ g) ∧
  (∀ x, x ∈ V0 → ∀ y₁, y₁ ∈ V0 → ∀ y₂, y₂ ∈ V0 → op x y₁ ∈ g → op x y₂ ∈ g → y₁ = y₂)

private def IsPullbackCodeFunM170 (M lam vt V0 V1 X y P : V) : Prop :=
  (∀ g, g ∈ P → g ∈ V1) ∧
  (∀ g, g ∈ V1 → (g ∈ P ↔
    IsFunM170 M V0 g ∧
    ∃ S, S ∈ M ∧
      (∀ A, A ∈ S → A ∈ V1) ∧
      (∀ A, A ∈ V1 → (A ∈ S ↔ ∃ H, H ∈ M ∧ IsHatLiftM170 M lam vt g A H ∧ H ∈ y)) ∧
      S ∈ X))

private theorem UP.isHatLiftM170 {Γ : Ctx V} {lam vt g A H : V → Γ.I → V}
    (dlam : UT (TransSet (V := V)) Γ lam) (dvt : UT (TransSet (V := V)) Γ vt)
    (dg : UT (TransSet (V := V)) Γ g) (dA : UT (TransSet (V := V)) Γ A)
    (dH : UT (TransSet (V := V)) Γ H) :
    UP (TransSet (V := V)) Γ (fun M i => IsHatLiftM170 M (lam M i) (vt M i) (g M i) (A M i) (H M i)) := by
  have hC : ∀ M : V, TransSet M → TransSet M := fun _ h => h
  exact .all (.iff (.mem .last dH.old)
    (UP.bex hC dlam.old (.ex (.and (UP.opMem hC UT.last.old .last dvt.old.old.old)
      (.ex (.and (.all (.iff (.mem .last UT.last.old)
          (.and (.mem .last dA.old.old.old.old.old) (.mem .last UT.last.old.old))))
        (.ex (.and (UP.opMem hC UT.last.old .last dg.old.old.old.old.old)
          (.mem UT.last.old.old.old.old .last)))))))))

private theorem UP.isFunM170 {Γ : Ctx V} {V0 g : V → Γ.I → V}
    (dV0 : UT (TransSet (V := V)) Γ V0) (dg : UT (TransSet (V := V)) Γ g) :
    UP (TransSet (V := V)) Γ (fun M i => IsFunM170 M (V0 M i) (g M i)) := by
  have hC : ∀ M : V, TransSet M → TransSet M := fun _ h => h
  exact .and (UP.ball hC dg (UP.bex hC dV0.old (UP.bex hC dV0.old.old
      (UP.isOp hC UT.last.old .last UT.last.old.old))))
    (.and (UP.ball hC dV0 (UP.bex hC dV0.old (UP.opMem hC UT.last.old .last dg.old.old)))
      (UP.ball hC dV0 (UP.ball hC dV0.old (UP.ball hC dV0.old.old
        (.imp (UP.opMem hC UT.last.old.old UT.last.old dg.old.old.old)
          (.imp (UP.opMem hC UT.last.old.old .last dg.old.old.old)
            (.eq UT.last.old .last)))))))

private theorem UP.isPullbackCodeFunM170 :
    UP (TransSet (V := V)) (Ctx.nil V).more.more.more.more.more.more.more
      (fun M ((((((((), lam), vt), V0), V1), X), y), P) =>
        IsPullbackCodeFunM170 M lam vt V0 V1 X y P) := by
  have hC : ∀ M : V, TransSet M → TransSet M := fun _ h => h
  let Γ := (Ctx.nil V).more.more.more.more.more.more.more
  have dlam : UT (TransSet (V := V)) Γ (fun _ i => i.1.1.1.1.1.1.2) := UT.last.old.old.old.old.old.old
  have dvt : UT (TransSet (V := V)) Γ (fun _ i => i.1.1.1.1.1.2) := UT.last.old.old.old.old.old
  have dV0 : UT (TransSet (V := V)) Γ (fun _ i => i.1.1.1.1.2) := UT.last.old.old.old.old
  have dV1 : UT (TransSet (V := V)) Γ (fun _ i => i.1.1.1.2) := UT.last.old.old.old
  have dX : UT (TransSet (V := V)) Γ (fun _ i => i.1.1.2) := UT.last.old.old
  have dy : UT (TransSet (V := V)) Γ (fun _ i => i.1.2) := UT.last.old
  have dP : UT (TransSet (V := V)) Γ (fun _ i => i.2) := UT.last
  refine .and (UP.ball hC dP (.mem .last dV1.old)) ?_
  exact UP.ball hC dV1 (.iff (.mem .last dP.old)
    (.and (UP.isFunM170 dV0.old .last)
      (.ex (.and (UP.ball hC .last (.mem .last dV1.old.old.old))
        (.and (UP.ball hC dV1.old.old (.iff (.mem .last UT.last.old)
            (.ex (.and (UP.isHatLiftM170 dlam.old.old.old.old dvt.old.old.old.old
                UT.last.old.old.old UT.last.old .last)
              (.mem .last dy.old.old.old.old)))))
          (.mem .last dX.old.old))))))

private theorem isHatLiftM170_iff_of_isFun {lam g A H : V}
    (olam : Ord lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (hHM : H ∈ vRank (succ (succ (succ lam))))
    (hg_fun : IsFun g (vRank lam) (vRank lam)) :
    IsHatLiftM170 (vRank (succ (succ (succ lam)))) lam (vTable lam) g A H ↔
      H = hatLift lam g A := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hlam_in3 : lam ∈ succ (succ (succ lam)) :=
    o3.mem_trans (mem_succ.mpr (.inl (self_mem_succ (succ lam)))) (self_mem_succ lam)
  have hv0M : vRank lam ∈ vRank (succ (succ (succ lam))) := vRank_mem_vRank o3 hlam_in3
  have hRHS : ∀ z, z ∈ vRank (succ (succ (succ lam))) →
      (z ∈ hatLift lam g A ↔
        ∃ ξ, ξ ∈ lam ∧ ∃ vξ, vξ ∈ vRank (succ (succ (succ lam))) ∧ op ξ vξ ∈ vTable lam ∧
          ∃ c, c ∈ vRank (succ (succ (succ lam))) ∧
            (∀ u, u ∈ vRank (succ (succ (succ lam))) → (u ∈ c ↔ u ∈ A ∧ u ∈ vξ)) ∧
          ∃ w, w ∈ vRank (succ (succ (succ lam))) ∧ op c w ∈ g ∧ z ∈ w) := by
    intro z _
    unfold hatLift
    rw [mem_un]
    constructor
    · rintro ⟨w, hw, hzw⟩
      obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by definable)).mp hw
      have hvξM : vRank ξ ∈ vRank (succ (succ (succ lam))) :=
        vRank_mem_vRank o3 (o3.mem_trans hlam_in3 hξ)
      have hcap_in : cap A (vRank ξ) ∈ vRank lam :=
        vRank_mono_mem olam (hlim ξ hξ) _
          ((mem_vRank_succ_iff (olam.mem hξ)).mpr fun u hu => (mem_cap.mp hu).2)
      have hcM : cap A (vRank ξ) ∈ vRank (succ (succ (succ lam))) := hM _ hv0M _ hcap_in
      have hop : op (cap A (vRank ξ)) (app g (cap A (vRank ξ))) ∈ g :=
        hg_fun.1.symm ▸ (mem_graph (by definable)).mpr
          ⟨cap A (vRank ξ), hcap_in, by rw [app_graph (by definable) hcap_in]⟩
      have hwM : app g (cap A (vRank ξ)) ∈ vRank (succ (succ (succ lam))) :=
        hM _ hv0M _ (hg_fun.2 _ hcap_in)
      exact ⟨ξ, hξ, vRank ξ, hvξM, (op_mem_vTable_iff170 olam hξ).mpr rfl,
        cap A (vRank ξ), hcM, fun u _ => mem_cap, app g (cap A (vRank ξ)), hwM, hop, hzw⟩
    · rintro ⟨ξ, hξ, vξ, _, hvξ, c, hcM, hc, w, _, hw, hzw⟩
      have hvξ_eq : vξ = vRank ξ := (op_mem_vTable_iff170 olam hξ).mp hvξ
      subst hvξ_eq
      have hc_eq : c = cap A (vRank ξ) := ext fun u => by
        by_cases hu : u ∈ vRank (succ (succ (succ lam)))
        · rw [hc u hu, mem_cap]
        · constructor
          · intro huc; exact (hu (hM _ hcM u huc)).elim
          · intro hcap; exact (hu (hM _ (vRank_mem_vRank o3 (o3.mem_trans hlam_in3 hξ)) u
              (mem_cap.mp hcap).2)).elim
      subst hc_eq
      obtain ⟨x, _, heq⟩ := (mem_graph (by definable)).mp (hg_fun.1 ▸ hw)
      obtain ⟨rfl, rfl⟩ := op_inj heq
      exact ⟨app g (cap A (vRank ξ)), (mem_repl (by definable)).mpr ⟨ξ, hξ, rfl⟩, hzw⟩
  constructor
  · intro hH
    apply ext; intro z
    by_cases hz : z ∈ vRank (succ (succ (succ lam)))
    · exact (hH z hz).trans (hRHS z hz).symm
    · constructor
      · intro h; exact (hz (hM _ hHM z h)).elim
      · intro h
        unfold hatLift at h
        obtain ⟨w, hw, hzw⟩ := mem_un.mp h
        obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by definable)).mp hw
        have hcap_in : cap A (vRank ξ) ∈ vRank lam :=
          vRank_mono_mem olam (hlim ξ hξ) _
            ((mem_vRank_succ_iff (olam.mem hξ)).mpr fun u hu => (mem_cap.mp hu).2)
        have hwM : app g (cap A (vRank ξ)) ∈ vRank (succ (succ (succ lam))) :=
          hM _ hv0M _ (hg_fun.2 _ hcap_in)
        exact (hz (hM _ hwM z hzw)).elim
  · rintro rfl z hz; exact hRHS z hz

private theorem isFunM170_iff {M V0 g : V} :
    IsFunM170 M V0 g ↔ IsFun g V0 V0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hval : ∀ x, x ∈ V0 → ∀ y, op x y ∈ g ↔ y = app g x := by
      intro x hx y
      obtain ⟨y₀, hy₀, hxy₀⟩ := h2 x hx
      have huniq : ∀ y', op x y' ∈ g → y' = y₀ := by
        intro y' hy'
        have hy'V0 : y' ∈ V0 := by
          obtain ⟨x', _, y'', hy'', heq⟩ := h1 _ hy'
          obtain ⟨_, rfl⟩ := op_inj heq
          exact hy''
        exact h3 x hx y' hy'V0 y₀ hy₀ hy' hxy₀
      have happ : app g x = y₀ := by
        unfold app; exact desc_eq hxy₀ huniq
      rw [happ]
      exact ⟨huniq y, fun h => h ▸ hxy₀⟩
    refine ⟨?_, fun x hx => ?_⟩
    · apply ext; intro p
      rw [mem_graph (by definable)]
      constructor
      · intro hp
        obtain ⟨x, hx, y, _, rfl⟩ := h1 p hp
        exact ⟨x, hx, by rw [(hval x hx y).mp hp]⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hval x hx (app g x)).mpr rfl
    · obtain ⟨y₀, hy₀, hxy₀⟩ := h2 x hx
      rwa [(hval x hx y₀).mp hxy₀] at hy₀
  · intro hf
    refine ⟨fun p hp => ?_, fun x hx => ?_, fun x _ y₁ _ y₂ _ h1 h2 => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (mem_graph (by definable)).mp (hf.1 ▸ hp)
      exact ⟨x, hx, app g x, hf.2 x hx, rfl⟩
    · exact ⟨app g x, hf.2 x hx,
        hf.1.symm ▸ (mem_graph (by definable)).mpr ⟨x, hx, by rw [app_graph (by definable) hx]⟩⟩
    · obtain ⟨x₁, _, he1⟩ := (mem_graph (by definable)).mp (hf.1 ▸ h1)
      obtain ⟨x₂, _, he2⟩ := (mem_graph (by definable)).mp (hf.1 ▸ h2)
      obtain ⟨rfl, rfl⟩ := op_inj he1
      obtain ⟨hx12, rfl⟩ := op_inj he2
      exact congrArg (app g) hx12

private theorem UP.emb7_170 {p : V → V → V → V → V → V → V → V → Prop}
    (hp : UP (TransSet (V := V))
      (Ctx.nil V).more.more.more.more.more.more.more
      (fun M i => p M i.1.1.1.1.1.1.2 i.1.1.1.1.1.2 i.1.1.1.1.2 i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {M j a₁ a₂ a₃ a₄ a₅ a₆ a₇ : V} (hM : TransSet M) (ej : Elementary M j)
    (h1 : a₁ ∈ M) (h2 : a₂ ∈ M) (h3 : a₃ ∈ M) (h4 : a₄ ∈ M) (h5 : a₅ ∈ M) (h6 : a₆ ∈ M) (h7 : a₇ ∈ M) :
    p M a₁ a₂ a₃ a₄ a₅ a₆ a₇ ↔
      p M (app j a₁) (app j a₂) (app j a₃) (app j a₄) (app j a₅) (app j a₆) (app j a₇) := by
  let v : (Ctx.nil V).more.more.more.more.more.more.more.I → Fin 7 → V := fun i k =>
    match k with
    | ⟨0, _⟩ => i.1.1.1.1.1.1.2 | ⟨1, _⟩ => i.1.1.1.1.1.2 | ⟨2, _⟩ => i.1.1.1.1.2
    | ⟨3, _⟩ => i.1.1.1.2 | ⟨4, _⟩ => i.1.1.2 | ⟨5, _⟩ => i.1.2 | ⟨6, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more.more.more.more.more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, b1, rfl⟩)
    · exact ⟨⟨6, by omega⟩, fun _ => rfl⟩
    · rcases b1 with rfl | ⟨_, b2, rfl⟩
      · exact ⟨⟨5, by omega⟩, fun _ => rfl⟩
      · rcases b2 with rfl | ⟨_, b3, rfl⟩
        · exact ⟨⟨4, by omega⟩, fun _ => rfl⟩
        · rcases b3 with rfl | ⟨_, b4, rfl⟩
          · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
          · rcases b4 with rfl | ⟨_, b5, rfl⟩
            · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
            · rcases b5 with rfl | ⟨_, b6, rfl⟩
              · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
              · rcases b6 with rfl | ⟨_, b7, _⟩
                · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
                · exact b7.elim
  obtain ⟨φ, hφ⟩ := hp.compile hn
  have hiM := ((((((InM.nil M ()).more h1).more h2).more h3).more h4).more h5).more h6 |>.more h7
  have hiN := ((((((InM.nil M ()).more (ej.1.app h1)).more (ej.1.app h2)).more (ej.1.app h3)).more
    (ej.1.app h4)).more (ej.1.app h5)).more (ej.1.app h6) |>.more (ej.1.app h7)
  have hvM : ∀ k, v ((((((((), a₁), a₂), a₃), a₄), a₅), a₆), a₇) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => h1 | ⟨1, _⟩ => h2 | ⟨2, _⟩ => h3 | ⟨3, _⟩ => h4
    | ⟨4, _⟩ => h5 | ⟨5, _⟩ => h6 | ⟨6, _⟩ => h7
  have hs := ej.2 φ _ hvM
  have hf : (fun k => app j (v ((((((((), a₁), a₂), a₃), a₄), a₅), a₆), a₇) k)) =
      v ((((((((), app j a₁), app j a₂), app j a₃), app j a₄), app j a₅), app j a₆), app j a₇) := by
    funext k; match k with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl
  rw [hf] at hs
  exact (hφ M hM _ hiM).symm.trans (hs.trans (hφ M hM _ hiN))

private theorem isPullbackCodeFunM170_iff {lam X y P : V}
    (olam : Ord lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam) :
    IsPullbackCodeFunM170 (vRank (succ (succ (succ lam))))
      lam (vTable lam) (vRank lam) (vRank (succ lam)) X y P ↔
      P = pullbackCodeFun lam X y := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hslam_in3 : succ lam ∈ succ (succ (succ lam)) :=
    mem_succ.mpr (.inl (self_mem_succ (succ lam)))
  have hhat_mem : ∀ g A, IsFun g (vRank lam) (vRank lam) →
      hatLift lam g A ∈ vRank (succ lam) := by
    intro g A hg_fun
    refine (mem_vRank_succ_iff olam).mpr fun z hz => ?_
    obtain ⟨w, hw, hzw⟩ := mem_un.mp hz
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by definable)).mp hw
    have hcap_in : cap A (vRank ξ) ∈ vRank lam :=
      vRank_mono_mem olam (hlim ξ hξ) _
        ((mem_vRank_succ_iff (olam.mem hξ)).mpr fun u hu => (mem_cap.mp hu).2)
    exact trans_vRank olam _ (hg_fun.2 _ hcap_in) z hzw
  have hcond_iff : ∀ g, g ∈ vRank (succ lam) →
      ((IsFunM170 (vRank (succ (succ (succ lam)))) (vRank lam) g ∧
        ∃ S, S ∈ vRank (succ (succ (succ lam))) ∧
          (∀ A, A ∈ S → A ∈ vRank (succ lam)) ∧
          (∀ A, A ∈ vRank (succ lam) → (A ∈ S ↔
            ∃ H, H ∈ vRank (succ (succ (succ lam))) ∧
              IsHatLiftM170 (vRank (succ (succ (succ lam)))) lam (vTable lam) g A H ∧ H ∈ y)) ∧
          S ∈ X) ↔
        (IsFun g (vRank lam) (vRank lam) ∧
          sep (vRank (succ lam)) (fun A => hatLift lam g A ∈ y) ∈ X)) := by
    intro g _
    rw [isFunM170_iff]
    constructor
    · rintro ⟨hg_fun, S, _, hS1, hS2, hSX⟩
      have hS_eq : S = sep (vRank (succ lam)) (fun A => hatLift lam g A ∈ y) := by
        apply ext; intro A
        rw [mem_sep (by unfold hatLift; definable)]
        constructor
        · intro hAS
          have hAV1 : A ∈ vRank (succ lam) := hS1 A hAS
          obtain ⟨H, hHM, hH, hHy⟩ := (hS2 A hAV1).mp hAS
          have hHeq : H = hatLift lam g A :=
            (isHatLiftM170_iff_of_isFun olam hlim hHM hg_fun).mp hH
          exact ⟨hAV1, hHeq ▸ hHy⟩
        · rintro ⟨hAV1, hHy⟩
          have hHM : hatLift lam g A ∈ vRank (succ (succ (succ lam))) :=
            hM _ (vRank_mem_vRank o3 hslam_in3) _ (hhat_mem g A hg_fun)
          exact (hS2 A hAV1).mpr ⟨hatLift lam g A, hHM,
            (isHatLiftM170_iff_of_isFun olam hlim hHM hg_fun).mpr rfl, hHy⟩
      exact ⟨hg_fun, hS_eq ▸ hSX⟩
    · rintro ⟨hg_fun, hsepX⟩
      let S := sep (vRank (succ lam)) (fun A => hatLift lam g A ∈ y)
      have hS_mem : S ∈ vRank (succ (succ (succ lam))) :=
        hM _ (vRank_mem_vRank o3 (self_mem_succ (succ (succ lam)))) _
          ((mem_vRank_succ_iff olam.succ).mpr fun A hA =>
            ((mem_sep (by unfold hatLift; definable)).mp hA).1)
      refine ⟨hg_fun, S, hS_mem, fun A hA => ((mem_sep (by unfold hatLift; definable)).mp hA).1,
        fun A hAV1 => ?_, hsepX⟩
      rw [mem_sep (by unfold hatLift; definable)]
      constructor
      · rintro ⟨_, hHy⟩
        have hHM : hatLift lam g A ∈ vRank (succ (succ (succ lam))) :=
          hM _ (vRank_mem_vRank o3 hslam_in3) _ (hhat_mem g A hg_fun)
        exact ⟨hatLift lam g A, hHM,
          (isHatLiftM170_iff_of_isFun olam hlim hHM hg_fun).mpr rfl, hHy⟩
      · rintro ⟨H, hHM, hH, hHy⟩
        have hHeq : H = hatLift lam g A :=
          (isHatLiftM170_iff_of_isFun olam hlim hHM hg_fun).mp hH
        exact ⟨hAV1, hHeq ▸ hHy⟩
  constructor
  · rintro ⟨hP1, hP2⟩
    apply ext; intro g
    unfold pullbackCodeFun
    rw [mem_sep (by unfold IsFun hatLift; definable)]
    constructor
    · intro hgP
      exact ⟨hP1 g hgP, (hcond_iff g (hP1 g hgP)).mp ((hP2 g (hP1 g hgP)).mp hgP)⟩
    · rintro ⟨hgV1, hcond⟩
      exact (hP2 g hgV1).mpr ((hcond_iff g hgV1).mpr hcond)
  · rintro rfl
    refine ⟨fun g hg => ((mem_sep (by unfold IsFun hatLift; definable)).mp hg).1,
      fun g hgV1 => ?_⟩
    unfold pullbackCodeFun
    rw [mem_sep (by unfold IsFun hatLift; definable)]
    exact ⟨fun ⟨_, h⟩ => (hcond_iff g hgV1).mpr h, fun h => ⟨hgV1, (hcond_iff g hgV1).mp h⟩⟩

/-- **Theorem 1.2 (`vLambdaPlusThree_pullbackCode_push`)**:
    `app j (pullbackCodeFun lam X y) = pullbackCodeFun lam (app j X) (app j y)`! -/
theorem vLambdaPlusThree_pullbackCode_push {lam j X y : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (hX : X ∈ vRank (succ (succ (succ lam))))
    (hy : y ∈ vRank (succ (succ lam))) :
    app j (pullbackCodeFun lam X y) = pullbackCodeFun lam (app j X) (app j y) := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hslam_in3 : succ lam ∈ succ (succ (succ lam)) :=
    mem_succ.mpr (.inl (self_mem_succ (succ lam)))
  have hlam_in3 : lam ∈ succ (succ (succ lam)) :=
    o3.mem_trans hslam_in3 (self_mem_succ lam)
  have hlamM : lam ∈ vRank (succ (succ (succ lam))) := ord_mem_vRank o3 hlam_in3
  have htM : vTable lam ∈ vRank (succ (succ (succ lam))) :=
    vRank_mono_sub olam.succ o3 (fun z hz => by
      rcases mem_succ.mp hz with hlt | rfl
      · exact o3.mem_trans hlam_in3 hlt
      · exact hlam_in3) _ (vTable_limit_mem_vRank_succ170 olam hlim)
  have hv0M : vRank lam ∈ vRank (succ (succ (succ lam))) := vRank_mem_vRank o3 hlam_in3
  have hv1M : vRank (succ lam) ∈ vRank (succ (succ (succ lam))) := vRank_mem_vRank o3 hslam_in3
  have hyM : y ∈ vRank (succ (succ (succ lam))) :=
    hM _ (vRank_mem_vRank o3 (self_mem_succ (succ (succ lam)))) y hy
  have hPM : pullbackCodeFun lam X y ∈ vRank (succ (succ (succ lam))) :=
    hM _ (vRank_mem_vRank o3 (self_mem_succ (succ (succ lam)))) _ (pullbackCodeFun_mem_vRank_succ2 olam)
  obtain ⟨_, _, hlam_fix, _, hv1_fix, hv0_fix, _, _, _, _, _, _⟩ :=
    vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej
  obtain ⟨ht_fix, _⟩ := vPlusThree_fixes_vTable_and_maps_vRank olam hω hlim ej
  have hsrc := (isPullbackCodeFunM170_iff (X := X) (y := y) olam hlim).mpr rfl
  have hdst := (UP.emb7_170 UP.isPullbackCodeFunM170 hM ej
    hlamM htM hv0M hv1M hX hyM hPM).mp hsrc
  rw [hlam_fix, ht_fix, hv0_fix, hv1_fix] at hdst
  exact (isPullbackCodeFunM170_iff (X := app j X) (y := app j y) olam hlim).mp hdst

/-- **Theorem 1.3 (`vLambdaPlusThree_odd_rank_reconstructs_from_vRank_succ2`)**:
    Goldberg–Schlutzenberg (`arXiv:2006.01103`) Odd-Rank 2-Step Pullback Reconstruction!
    For every `X ∈ V_{λ+3}`, `app j X` is explicitly recovered from `j ↾ V_{λ+2}` — and equivalently
    from the single lossless flat-coded parameter
    `J₂ := flatGraph2 lam (graph (vRank (succ (succ lam))) (app j)) ∈ V_{λ+3}`! -/
theorem vLambdaPlusThree_odd_rank_reconstructs_from_vRank_succ2 {lam j X : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (hX : X ∈ vRank (succ (succ (succ lam)))) :
    let J₂ := flatGraph2 lam (graph (vRank (succ (succ lam))) (app j))
    gStar lam j ∈ vRank (succ lam) ∧
    J₂ ∈ vRank (succ (succ (succ lam))) ∧
    app j X = sep (vRank (succ (succ lam))) (fun y =>
      gStar lam j ∈ app j (pullbackCodeFun lam X y)) ∧
    app j X = sep (vRank (succ (succ lam))) (fun y =>
      gStar lam j ∈ app (decodeFlatGraph2 lam J₂) (pullbackCodeFun lam X y)) := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hslam_in3 : succ lam ∈ succ (succ (succ lam)) :=
    mem_succ.mpr (.inl (self_mem_succ (succ lam)))
  have hv1M : vRank (succ lam) ∈ vRank (succ (succ (succ lam))) := vRank_mem_vRank o3 hslam_in3
  have hv2M : vRank (succ (succ lam)) ∈ vRank (succ (succ (succ lam))) :=
    vRank_mem_vRank o3 (self_mem_succ (succ (succ lam)))
  obtain ⟨_, _, _, _, _, _, ej2, _, ej0, hg_mem, _, _⟩ :=
    vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej
  let j₂ := graph (vRank (succ (succ lam))) (app j)
  let J₂ := flatGraph2 lam j₂
  have hJ₂_mem : J₂ ∈ vRank (succ (succ (succ lam))) :=
    flatGraph2_mem_vRank_succ3 olam hω hlim ej2.1
  have hdec : decodeFlatGraph2 lam J₂ = j₂ :=
    decodeFlatGraph2_flatGraph2 ej2.1
  have hjX_mem : app j X ∈ vRank (succ (succ (succ lam))) := ej.1.app hX
  have hjX_sub : app j X ⊆ vRank (succ (succ lam)) := (mem_vRank_succ_iff olam.succ.succ).mp hjX_mem
  have hg_fun : IsFun (gStar lam j) (vRank lam) (vRank lam) := ej0.1
  have hiff : ∀ y, y ∈ vRank (succ (succ lam)) →
      (y ∈ app j X ↔ gStar lam j ∈ app j (pullbackCodeFun lam X y)) := by
    intro y hy
    rw [vLambdaPlusThree_pullbackCode_push olam hω hlim ej hX hy]
    unfold pullbackCodeFun
    rw [mem_sep (by unfold IsFun hatLift; definable)]
    have hyM : y ∈ vRank (succ (succ (succ lam))) := hM _ hv2M y hy
    have hsep_eq : sep (vRank (succ lam)) (fun A => hatLift lam (gStar lam j) A ∈ app j y) = y := by
      apply ext; intro A
      rw [mem_sep (by unfold hatLift; definable)]
      constructor
      · rintro ⟨hAV1, hmem⟩
        rw [vLambdaPlusThree_hatLift_gStar_eq_app olam hω hlim ej hAV1] at hmem
        exact (ej.toElemEmb.preserves (hM _ hv1M A hAV1) hyM).mpr hmem
      · intro hAy
        have hAV1 : A ∈ vRank (succ lam) := (mem_vRank_succ_iff olam.succ).mp hy A hAy
        refine ⟨hAV1, ?_⟩
        rw [vLambdaPlusThree_hatLift_gStar_eq_app olam hω hlim ej hAV1]
        exact (ej.toElemEmb.preserves (hM _ hv1M A hAV1) hyM).mp hAy
    rw [hsep_eq]
    exact ⟨fun h => ⟨hg_mem, hg_fun, h⟩, fun ⟨_, _, h⟩ => h⟩
  have heq1 : app j X = sep (vRank (succ (succ lam))) (fun y =>
      gStar lam j ∈ app j (pullbackCodeFun lam X y)) := by
    apply ext; intro y
    rw [mem_sep (by unfold pullbackCodeFun IsFun hatLift; definable)]
    exact ⟨fun hy => ⟨hjX_sub y hy, (hiff y (hjX_sub y hy)).mp hy⟩,
      fun ⟨hy, hg⟩ => (hiff y hy).mpr hg⟩
  have heq2 : app j X = sep (vRank (succ (succ lam))) (fun y =>
      gStar lam j ∈ app (decodeFlatGraph2 lam J₂) (pullbackCodeFun lam X y)) := by
    rw [heq1, hdec]
    apply ext; intro y
    rw [mem_sep (by unfold pullbackCodeFun IsFun hatLift; definable),
        mem_sep (by unfold pullbackCodeFun IsFun hatLift; definable)]
    refine and_congr_right fun _ => ?_
    rw [app_graph (by definable) (pullbackCodeFun_mem_vRank_succ2 olam)]
  exact ⟨hg_mem, hJ₂_mem, heq1, heq2⟩

/-- **Theorem 1.4 (`vLambdaPlusThree_pi2_restriction_injective`)**:
    Unconditional `π_2 : ℰ_3 → ℰ_2` Injectivity (Zero `AC`, Zero `DC`!)
    Any two elementary embeddings `j, j' : V_{λ+3} ≺ V_{λ+3}` agreeing on `V_{λ+2}`
    agree on ALL of `V_{λ+3}`! -/
theorem vLambdaPlusThree_pi2_restriction_injective {lam j j' : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (ej' : Elementary (vRank (succ (succ (succ lam)))) j')
    (hagree : ∀ z, z ∈ vRank (succ (succ lam)) → app j z = app j' z) :
    ∀ X, X ∈ vRank (succ (succ (succ lam))) → app j X = app j' X := by
  have hg_eq : gStar lam j = gStar lam j' := by
    unfold gStar
    apply ext; intro p
    rw [mem_graph (by definable), mem_graph (by definable)]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    have hx2 : x ∈ vRank (succ (succ lam)) :=
      vRank_mono_sub olam olam.succ.succ (fun z hz =>
        olam.succ.succ.mem_trans (self_mem_succ (succ lam))
          (olam.succ.mem_trans (self_mem_succ lam) hz)) x hx
    rw [hagree x hx2]
  intro X hX
  have h1 := (vLambdaPlusThree_odd_rank_reconstructs_from_vRank_succ2 olam hω hlim ej hX).2.2.1
  have h2 := (vLambdaPlusThree_odd_rank_reconstructs_from_vRank_succ2 olam hω hlim ej' hX).2.2.1
  rw [h1, h2, hg_eq]
  apply ext; intro y
  rw [mem_sep (by unfold pullbackCodeFun IsFun hatLift; definable),
      mem_sep (by unfold pullbackCodeFun IsFun hatLift; definable)]
  exact and_congr_right fun _ => by rw [hagree _ (pullbackCodeFun_mem_vRank_succ2 olam)]

/-- **Theorem 1.5 (`vLambdaPlusThree_inner_model_generator_collapse`)**:
    Rung 5 Inner-Model Generator Collapse: every `X ∈ V_{λ+3}` has `app j X` explicitly determined
    by `lam`, `vRank (succ (succ lam))`, `gStar lam j`, and `j₂ := graph (vRank (succ (succ lam))) (app j)`. -/
theorem vLambdaPlusThree_inner_model_generator_collapse {lam j : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j) :
    let g := gStar lam j
    let j₂ := graph (vRank (succ (succ lam))) (app j)
    ∀ X, X ∈ vRank (succ (succ (succ lam))) →
      app j X = sep (vRank (succ (succ lam))) (fun y =>
        g ∈ app j₂ (pullbackCodeFun lam X y)) := by
  intro g j₂ X hX
  have h := (vLambdaPlusThree_odd_rank_reconstructs_from_vRank_succ2 olam hω hlim ej hX).2.2.1
  rw [h]
  apply ext; intro y
  rw [mem_sep (by unfold pullbackCodeFun IsFun hatLift; definable),
      mem_sep (by unfold pullbackCodeFun IsFun hatLift; definable)]
  exact and_congr_right fun _ => by
    rw [app_graph (by definable) (pullbackCodeFun_mem_vRank_succ2 olam)]

/-! ## Section 2: Suzuki Fixed-Parameter Undefinability Cliff & Kunen / Transfinite Hartogs-`DC` Cliffs on `V_{λ+3}` -/

def env3Param (p x y : V) : Option (Option (Option Empty)) → V
  | none => y
  | some none => x
  | some (some none) => p
  | some (some (some e)) => e.elim

/-- **Theorem 2.1 (`no_vLambdaPlusThree_fixed_param_definable`)**:
    Suzuki Fixed-Parameter Undefinability Cliff: no first-order formula `φ(p₀, x, y)` with
    parameter `p₀ ∈ V_{λ+3}` fixed by `j` (`app j p₀ = p₀`) can define `app j x = y` on `V_{λ+3}`! -/
theorem no_vLambdaPlusThree_fixed_param_definable {lam j κ₀ p₀ : V}
    (olam : Ord lam) (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ₀) (hκ₀_lam : κ₀ ∈ lam)
    (hp₀M : p₀ ∈ vRank (succ (succ (succ lam)))) (hp₀_fix : app j p₀ = p₀)
    (φ : Formula (Option (Option (Option Empty)))) :
    ¬ (∀ x y, x ∈ vRank (succ (succ (succ lam))) → y ∈ vRank (succ (succ (succ lam))) →
      (φ.sat (vRank (succ (succ (succ lam)))) (env3Param p₀ x y) ↔ app j x = y)) := by
  intro hdef
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hκM : κ₀ ∈ vRank (succ (succ (succ lam))) :=
    ord_mem_vRank o3 (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl hκ₀_lam))))))
  let diag : Formula (Option (Option Empty)) :=
    Formula.mapVar (fun v => match v with
      | none => none
      | some none => none
      | some (some none) => some none
      | some (some (some e)) => e.elim) φ
  let ψ : Formula Bool :=
    ((ordSatF false).and (.neg (Formula.mapVar (fun v => match v with
      | none => false
      | some none => true
      | some (some e) => e.elim) diag))).and
    (Formula.all (.imp (.mem none (some false))
      (Formula.mapVar (fun v => match v with
        | none => none
        | some none => some true
        | some (some e) => e.elim) diag)))
  have hdiag_sat : ∀ a b, b ∈ vRank (succ (succ (succ lam))) →
      (a = p₀ → (diag.sat (vRank (succ (succ (succ lam)))) (fun v : Option (Option Empty) => match v with
        | none => b | some none => a | some (some e) => e.elim) ↔ app j b = b)) := by
    intro a b hb ha
    subst ha
    rw [Formula.sat_mapVar]
    have hfun : (fun v : Option (Option (Option Empty)) => (fun w : Option (Option Empty) => match w with
        | none => b | some none => a | some (some e) => e.elim)
        (match v with | none => none | some none => none | some (some none) => some none | some (some (some e)) => e.elim)) =
        env3Param a b b := by
      funext v; cases v with
      | none => rfl
      | some o => cases o with
        | none => rfl
        | some o2 => cases o2 with | none => rfl | some e => exact e.elim
    rw [hfun]
    exact hdef b b hb hb
  have hsat : ψ.sat (vRank (succ (succ (succ lam)))) (env2 p₀ κ₀) := by
    simp only [ψ, Formula.sat, Formula.sat_imp, Formula.sat_mapVar, extendEnv, env2]
    refine ⟨⟨(ordSatF_spec hM hκM).mpr cκ.1, ?_⟩, ?_⟩
    · intro h
      have h1 : diag.sat (vRank (succ (succ (succ lam)))) (fun v : Option (Option Empty) => match v with
          | none => κ₀ | some none => p₀ | some (some e) => e.elim) := by
        exact Eq.mp (congrArg (Formula.sat (vRank (succ (succ (succ lam)))) diag)
          (by funext v; cases v with | none => rfl | some o => cases o with | none => rfl | some e => exact e.elim)) h
      exact cκ.2.1 ((hdiag_sat p₀ κ₀ hκM rfl).mp h1)
    · intro ξ hξM hξκ
      have h1 : diag.sat (vRank (succ (succ (succ lam)))) (fun v : Option (Option Empty) => match v with
          | none => ξ | some none => p₀ | some (some e) => e.elim) :=
        (hdiag_sat p₀ ξ hξM rfl).mpr (cκ.2.2 ξ hξκ)
      exact Eq.mpr (congrArg (Formula.sat (vRank (succ (succ (succ lam)))) diag)
        (by funext v; cases v with | none => rfl | some o => cases o with | none => rfl | some e => exact e.elim)) h1
  have hjsat := (ej.2 ψ (env2 p₀ κ₀) (env2_in hp₀M hκM)).mp hsat
  simp only [ψ, Formula.sat, Formula.sat_imp, Formula.sat_mapVar, extendEnv, env2] at hjsat
  have hκ_lt : κ₀ ∈ app j κ₀ := ord_crit_lt_app170 hM ej hκM cκ
  have hfix_at := hjsat.2 κ₀ hκM hκ_lt
  have hfix_at' : diag.sat (vRank (succ (succ (succ lam)))) (fun v : Option (Option Empty) => match v with
      | none => κ₀ | some none => p₀ | some (some e) => e.elim) :=
    Eq.mp (congrArg (Formula.sat (vRank (succ (succ (succ lam)))) diag)
      (by funext v; cases v with | none => rfl | some o => cases o with | none => exact hp₀_fix | some e => exact e.elim)) hfix_at
  exact cκ.2.1 ((hdiag_sat p₀ κ₀ hκM rfl).mp hfix_at')

private theorem restrict_j2_for_kunen {lam j κ₀ : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ₀) (hκ₀_lam : κ₀ ∈ lam) (hsup_eq : lam = rankSup j κ₀) :
    let j₂ := graph (vRank (succ (succ lam))) (app j)
    Elementary (vRank (succ (succ lam))) j₂ ∧
    CriticalAt j₂ κ₀ ∧
    lam = rankSup j₂ κ₀ := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hκ_in2 : κ₀ ∈ vRank (succ (succ lam)) :=
    ord_mem_vRank olam.succ.succ (olam.succ.succ.mem_trans (self_mem_succ (succ lam))
      (olam.succ.mem_trans (self_mem_succ lam) hκ₀_lam))
  obtain ⟨_, _, hlam_fix, _, _, _, ej2, _, _, _, _, _⟩ :=
    vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej
  let j₂ := graph (vRank (succ (succ lam))) (app j)
  have cκ₂ : CriticalAt j₂ κ₀ :=
    ⟨cκ.1,
     by rw [app_graph (by definable) hκ_in2]; exact cκ.2.1,
     fun x hx => by
       have hx2 : x ∈ vRank (succ (succ lam)) :=
         ord_mem_vRank olam.succ.succ (olam.succ.succ.mem_trans (self_mem_succ (succ lam))
           (olam.succ.mem_trans (self_mem_succ lam) (olam.mem_trans hκ₀_lam hx)))
       rw [app_graph (by definable) hx2]; exact cκ.2.2 x hx⟩
  have hseq_eq : ∀ n, n ∈ omega V →
      app (iterOrdSeq j₂ κ₀) n = app (iterOrdSeq j κ₀) n ∧ app (iterOrdSeq j κ₀) n ∈ lam := by
    have dt1 : T₁ (app j) := by definable
    have dt2 : T₁ (app j₂) := by definable
    have hlamM : lam ∈ vRank (succ (succ (succ lam))) :=
      ord_mem_vRank o3 (o3.mem_trans (mem_succ.mpr (.inl (self_mem_succ (succ lam)))) (self_mem_succ lam))
    refine omega_induction _ (by unfold iterOrdSeq; definable) ?_ ?_
    · show app (omegaRec κ₀ (app j₂)) ∅ = app (omegaRec κ₀ (app j)) ∅ ∧ app (omegaRec κ₀ (app j)) ∅ ∈ lam
      rw [omegaRec_zero dt2, omegaRec_zero dt1]
      exact ⟨rfl, hκ₀_lam⟩
    · intro n hn ⟨heq, hnl⟩
      have h1 : app (iterOrdSeq j₂ κ₀) (succ n) = app j₂ (app (iterOrdSeq j₂ κ₀) n) :=
        omegaRec_succ dt2 hn
      have h2 : app (iterOrdSeq j κ₀) (succ n) = app j (app (iterOrdSeq j κ₀) n) :=
        omegaRec_succ dt1 hn
      have hn_v2 : app (iterOrdSeq j κ₀) n ∈ vRank (succ (succ lam)) :=
        ord_mem_vRank olam.succ.succ (olam.succ.succ.mem_trans (self_mem_succ (succ lam))
          (olam.succ.mem_trans (self_mem_succ lam) hnl))
      have hjn_l : app j (app (iterOrdSeq j κ₀) n) ∈ lam := by
        have h := (ej.toElemEmb.preserves (trans_vRank o3 _
          (vRank_mem_vRank o3 (self_mem_succ (succ (succ lam)))) _ hn_v2) hlamM).mp hnl
        rwa [hlam_fix] at h
      exact ⟨by rw [h1, h2, heq, app_graph (by definable) hn_v2], by rw [h2]; exact hjn_l⟩
  have hsup₂ : lam = rankSup j₂ κ₀ := by
    rw [hsup_eq]
    unfold rankSup iterOrdSup
    congr 1
    apply ext; intro x
    rw [mem_repl (by definable), mem_repl (by definable)]
    exact exists_congr fun n => and_congr_right fun hn => by rw [(hseq_eq n hn).1]
  exact ⟨ej2, cκ₂, hsup₂⟩


/-- **Corollary 2.1b (`no_vLambdaPlusThree_sub_crit_param_definable`)**:
    No parameter `p₀ ∈ V_{κ₀}` (`κ₀ = crit(j)`) — including `p₀ = ∅` (0-definable without parameters!) —
    can define `app j x = y` over `V_{λ+3}`! -/
theorem no_vLambdaPlusThree_sub_crit_param_definable {lam j κ₀ p₀ : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ₀) (hκ₀_lam : κ₀ ∈ lam) (hsup_eq : lam = rankSup j κ₀)
    (hp₀_sub : p₀ ∈ vRank κ₀)
    (φ : Formula (Option (Option (Option Empty)))) :
    ¬ (∀ x y, x ∈ vRank (succ (succ (succ lam))) → y ∈ vRank (succ (succ (succ lam))) →
      (φ.sat (vRank (succ (succ (succ lam)))) (env3Param p₀ x y) ↔ app j x = y)) := by
  have hnt : ∃ x, x ∈ vRank (succ (succ (succ lam))) ∧ app j x ≠ x :=
    ⟨κ₀, ord_mem_vRank olam.succ.succ.succ
      (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl hκ₀_lam)))))), cκ.2.1⟩
  have hsup_all : ∀ κ, CriticalAt j κ → iterOrdSup j κ = lam := by
    intro κ cκ'
    have heq : κ = κ₀ := criticalAt_unique cκ' cκ
    subst heq
    exact hsup_eq.symm
  obtain ⟨κ₁, _, cκ₁, hseq1, _, _, _⟩ :=
    vLambdaPlusThree_all_crit_oneExtendible_and_closedRank_lambda olam hω hlim ej hnt hsup_all
  have hκ_eq : κ₁ = κ₀ := criticalAt_unique cκ₁ cκ
  subst hκ_eq
  have dt : T₁ (app j) := by definable
  have h0_eq : app (iterOrdSeq j κ₁) ∅ = κ₁ := omegaRec_zero dt
  have cκ_cr : ClosedRank κ₁ := h0_eq ▸ (hseq1 ∅ empty_mem_omega).2.1
  obtain ⟨ξ, hξ, hsub_ξ⟩ := (mem_vRank_iff cκ₁.1).mp hp₀_sub
  have oξ : Ord ξ := cκ₁.1.mem hξ
  have hsξ_κ : succ ξ ∈ κ₁ := cκ_cr.limit ξ hξ
  have hsξ_lam : succ ξ ∈ lam := olam.mem_trans hκ₀_lam hsξ_κ
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hslam_in3 : succ lam ∈ succ (succ (succ lam)) :=
    mem_succ.mpr (.inl (self_mem_succ (succ lam)))
  have hlam_in3 : lam ∈ succ (succ (succ lam)) := o3.mem_trans hslam_in3 (self_mem_succ lam)
  have hsξ_in3 : succ ξ ∈ succ (succ (succ lam)) := o3.mem_trans hlam_in3 hsξ_lam
  have hVsξ_in3 : vRank (succ ξ) ∈ vRank (succ (succ (succ lam))) := vRank_mem_vRank o3 hsξ_in3
  have hfix_sξ : app j (succ ξ) = succ ξ := cκ₁.2.2 (succ ξ) hsξ_κ
  have hfix_Vsξ : app j (vRank (succ ξ)) = vRank (succ ξ) := by
    rw [(vPlusThree_fixes_vTable_and_maps_vRank olam hω hlim ej).2 (succ ξ) hsξ_lam, hfix_sξ]
  have ej_sξ : Elementary (vRank (succ ξ)) (graph (vRank (succ ξ)) (app j)) :=
    elementary_restrict_submodel (trans_vRank o3) hVsξ_in3 ej hfix_Vsξ
  have hp₀_sξ : p₀ ∈ vRank (succ ξ) := (mem_vRank_succ_iff oξ).mpr hsub_ξ
  have hp₀_fix : app j p₀ = p₀ := by
    have h1 := elementary_vRank_eq_id_of_ord_fixed oξ.succ ej_sξ (fun η hη => by
      rw [app_graph dt (ord_mem_vRank oξ.succ hη)]
      exact cκ₁.2.2 η (cκ₁.1.mem_trans hsξ_κ hη)) p₀ hp₀_sξ
    rwa [app_graph dt hp₀_sξ] at h1
  have hp₀_M : p₀ ∈ vRank (succ (succ (succ lam))) :=
    (trans_vRank o3) _ hVsξ_in3 p₀ hp₀_sξ
  exact no_vLambdaPlusThree_fixed_param_definable olam ej cκ₁ hκ₀_lam hp₀_M hp₀_fix φ

/-- **Theorem 2.2 (`no_vLambdaPlusThree_wellOrder_vRank_succ`)**:
    Refutes `Elementary (vRank (succ (succ (succ lam)))) j + WellOrderable (vRank (succ lam))`. -/
theorem no_vLambdaPlusThree_wellOrder_vRank_succ {lam j κ₀ : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ₀) (hκ₀_lam : κ₀ ∈ lam) (hsup_eq : lam = rankSup j κ₀)
    (hWO : WellOrderable (vRank (succ lam))) : False := by
  obtain ⟨ej2, cκ2, hsup2⟩ := restrict_j2_for_kunen olam hω hlim ej cκ hκ₀_lam hsup_eq
  exact no_i1_rankSup_wellOrder_vRank_succ olam ej2 cκ2 hκ₀_lam hsup2 hWO

/-- **Theorem 2.3 (`no_vLambdaPlusThree_wellOrder_vRank_succ2`)**:
    Refutes `Elementary (vRank (succ (succ (succ lam)))) j + WellOrderable (vRank (succ (succ lam)))`. -/
theorem no_vLambdaPlusThree_wellOrder_vRank_succ2 {lam j κ₀ : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ₀) (hκ₀_lam : κ₀ ∈ lam) (hsup_eq : lam = rankSup j κ₀)
    (hWO : WellOrderable (vRank (succ (succ lam)))) : False :=
  no_vLambdaPlusThree_wellOrder_vRank_succ olam hω hlim ej cκ hκ₀_lam hsup_eq
    (wellOrderable_mono (vRank_mono_sub olam.succ olam.succ.succ (fun _ h =>
      olam.succ.succ.mem_trans (self_mem_succ (succ lam)) h)) hWO)

/-- **Theorem 2.4 (`no_vLambdaPlusThree_wellOrder_vRank_succ3`)**:
    Refutes `Elementary (vRank (succ (succ (succ lam)))) j + WellOrderable (vRank (succ (succ (succ lam))))`. -/
theorem no_vLambdaPlusThree_wellOrder_vRank_succ3 {lam j κ₀ : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ₀) (hκ₀_lam : κ₀ ∈ lam) (hsup_eq : lam = rankSup j κ₀)
    (hWO : WellOrderable (vRank (succ (succ (succ lam))))) : False :=
  no_vLambdaPlusThree_wellOrder_vRank_succ2 olam hω hlim ej cκ hκ₀_lam hsup_eq
    (wellOrderable_mono (vRank_mono_sub olam.succ.succ olam.succ.succ.succ (fun _ h =>
      olam.succ.succ.succ.mem_trans (self_mem_succ (succ (succ lam))) h)) hWO)

/-- **Theorem 2.5 (`no_vLambdaPlusThree_transfiniteTreeDC_hartogs_vRank_succ`)**:
    Refutes `Elementary (vRank (succ (succ (succ lam)))) j + TransfiniteTreeDC (hartogs (vRank (succ lam)))`. -/
theorem no_vLambdaPlusThree_transfiniteTreeDC_hartogs_vRank_succ {lam j κ₀ : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ₀) (hκ₀_lam : κ₀ ∈ lam) (hsup_eq : lam = rankSup j κ₀)
    (hDC : TransfiniteTreeDC (hartogs (vRank (succ lam)))) : False := by
  obtain ⟨ej2, cκ2, hsup2⟩ := restrict_j2_for_kunen olam hω hlim ej cκ hκ₀_lam hsup_eq
  exact no_i1_rankSup_transfiniteTreeDC_hartogs olam ej2 cκ2 hκ₀_lam hsup2 hDC

/-! ## Section 3: End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.vLambdaPlusThree_hatLift_gStar_eq_app
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j A : V, Ord lam → omega V ∈ lam → (∀ γ, γ ∈ lam → succ γ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j → A ∈ vRank (succ lam) →
      hatLift lam (gStar lam j) A = app j A := by
  letI := m.modelsZF.interface
  intro lam j A olam hω hlim ej hA
  exact _root_.Bk.vLambdaPlusThree_hatLift_gStar_eq_app olam hω hlim ej hA

theorem ModelsZFAxioms.vLambdaPlusThree_odd_rank_reconstructs_from_vRank_succ2
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j X : V, Ord lam → omega V ∈ lam → (∀ γ, γ ∈ lam → succ γ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j → X ∈ vRank (succ (succ (succ lam))) →
      let J₂ := flatGraph2 lam (graph (vRank (succ (succ lam))) (app j))
      gStar lam j ∈ vRank (succ lam) ∧
      J₂ ∈ vRank (succ (succ (succ lam))) ∧
      app j X = sep (vRank (succ (succ lam))) (fun y =>
        gStar lam j ∈ app j (pullbackCodeFun lam X y)) ∧
      app j X = sep (vRank (succ (succ lam))) (fun y =>
        gStar lam j ∈ app (decodeFlatGraph2 lam J₂) (pullbackCodeFun lam X y)) := by
  letI := m.modelsZF.interface
  intro lam j X olam hω hlim ej hX
  exact _root_.Bk.vLambdaPlusThree_odd_rank_reconstructs_from_vRank_succ2 olam hω hlim ej hX

theorem ModelsZFAxioms.vLambdaPlusThree_pi2_restriction_injective
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j j' : V, Ord lam → omega V ∈ lam → (∀ γ, γ ∈ lam → succ γ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j →
      Elementary (vRank (succ (succ (succ lam)))) j' →
      (∀ z, z ∈ vRank (succ (succ lam)) → app j z = app j' z) →
      ∀ X, X ∈ vRank (succ (succ (succ lam))) → app j X = app j' X := by
  letI := m.modelsZF.interface
  intro lam j j' olam hω hlim ej ej' hagree
  exact _root_.Bk.vLambdaPlusThree_pi2_restriction_injective olam hω hlim ej ej' hagree

theorem ModelsZFAxioms.no_vLambdaPlusThree_fixed_param_definable
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ₀ p₀ : V, Ord lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ₀ → κ₀ ∈ lam →
      p₀ ∈ vRank (succ (succ (succ lam))) → app j p₀ = p₀ →
      ∀ φ : Formula (Option (Option (Option Empty))),
      ¬ (∀ x y, x ∈ vRank (succ (succ (succ lam))) → y ∈ vRank (succ (succ (succ lam))) →
        (φ.sat (vRank (succ (succ (succ lam)))) (env3Param p₀ x y) ↔ app j x = y)) := by
  letI := m.modelsZF.interface
  intro lam j κ₀ p₀ olam ej cκ hκ₀ hp₀ hfix φ
  exact _root_.Bk.no_vLambdaPlusThree_fixed_param_definable olam ej cκ hκ₀ hp₀ hfix φ

theorem ModelsZFAxioms.no_vLambdaPlusThree_wellOrder_vRank_succ
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ₀ : V, Ord lam → omega V ∈ lam → (∀ γ, γ ∈ lam → succ γ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ₀ → κ₀ ∈ lam → lam = rankSup j κ₀ →
      WellOrderable (vRank (succ lam)) → False := by
  letI := m.modelsZF.interface
  intro lam j κ₀ olam hω hlim ej cκ hκ₀ hsup hWO
  exact _root_.Bk.no_vLambdaPlusThree_wellOrder_vRank_succ olam hω hlim ej cκ hκ₀ hsup hWO

theorem ModelsZFAxioms.no_vLambdaPlusThree_transfiniteTreeDC_hartogs_vRank_succ
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ₀ : V, Ord lam → omega V ∈ lam → (∀ γ, γ ∈ lam → succ γ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ₀ → κ₀ ∈ lam → lam = rankSup j κ₀ →
      TransfiniteTreeDC (hartogs (vRank (succ lam))) → False := by
  letI := m.modelsZF.interface
  intro lam j κ₀ olam hω hlim ej cκ hκ₀ hsup hDC
  exact _root_.Bk.no_vLambdaPlusThree_transfiniteTreeDC_hartogs_vRank_succ olam hω hlim ej cκ hκ₀ hsup hDC


theorem ModelsZFAxioms.vLambdaPlusThree_inner_model_generator_collapse
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j : V, Ord lam → omega V ∈ lam → (∀ γ, γ ∈ lam → succ γ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j →
      let g := gStar lam j
      let j₂ := graph (vRank (succ (succ lam))) (app j)
      ∀ X, X ∈ vRank (succ (succ (succ lam))) →
        app j X = sep (vRank (succ (succ lam))) (fun y =>
          g ∈ app j₂ (pullbackCodeFun lam X y)) := by
  letI := m.modelsZF.interface
  intro lam j olam hω hlim ej
  exact _root_.Bk.vLambdaPlusThree_inner_model_generator_collapse olam hω hlim ej

theorem ModelsZFAxioms.no_vLambdaPlusThree_sub_crit_param_definable
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ₀ p₀ : V, Ord lam → omega V ∈ lam → (∀ γ, γ ∈ lam → succ γ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ₀ → κ₀ ∈ lam → lam = rankSup j κ₀ →
      p₀ ∈ vRank κ₀ →
      ∀ φ : Formula (Option (Option (Option Empty))),
      ¬ (∀ x y, x ∈ vRank (succ (succ (succ lam))) → y ∈ vRank (succ (succ (succ lam))) →
        (φ.sat (vRank (succ (succ (succ lam)))) (env3Param p₀ x y) ↔ app j x = y)) := by
  letI := m.modelsZF.interface
  intro lam j κ₀ p₀ olam hω hlim ej cκ hκ₀ hsup hp₀ φ
  exact _root_.Bk.no_vLambdaPlusThree_sub_crit_param_definable olam hω hlim ej cκ hκ₀ hsup hp₀ φ

end VLambdaPlusThreePeriodicityAndInnerModelRigidity
end
end Bk
