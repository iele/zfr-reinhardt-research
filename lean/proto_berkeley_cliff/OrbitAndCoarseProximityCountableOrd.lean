import InfiniteOverlapCountableOrd

/-!
# Wave 56 Gen-166 (`LW-506`, Rung 1): Zero-1-Step-Overlap Variable-Iterate Orbit Return
# & Zero-Orbit-Hit Coarse Proximity Refutations (`OrbitAndCoarseProximityCountableOrd.lean`)

Lowers `proto_berkeley_cliff/` strictly below `InfiniteOverlapCountableOrd(δ) ⊢ False`
into two strictly weaker regimes in pure first-order `ZF` (`Bk.ModelsZFAxioms`):

1. **Section 1 — Internal Elementarity-Preserving Finite Map Iteration**:
   - `idMap`, `compMap`, `Elementary.id`, `Elementary.comp`
   - `pred1I`, `iterElemStep`, `iterElemSeq`, `iterElem`
   - `iterElem_zero`, `iterElem_succ`, `Formula.sat_df`, `Elementary.iterElem`
   - `elem_iterElem_pos_fix_iff`: for `ClosedLimit ζ`, `Elementary (vRank ζ) q`, `α ∈ ζ`,
     and `n ∈ ω` with `∅ ∈ n`, `α ⊆ q(α) ⊆ q^n(α)`, hence `q^n(α) = α ↔ q(α) = α`.

2. **Section 2 — Zero-1-Step-Overlap Variable-Iterate Orbit Return (`OrbitReturnCountableOrd`)**:
   - `q[A] ∩ A` may be completely empty at step 1, and `n ≥ 1` may vary arbitrarily per point `y ∈ A`.
   - `InfiniteOverlapCountableOrd.toOrbitReturn`
   - `OrbitReturnCountableOrd.cantor_cofinal_fix`, `two_maps`, `localWitness`
   - `Bk.no_orbitReturnCountableOrd`, `Bk.ModelsZFAxioms.no_orbitReturnCountableOrd`.

3. **Section 3 — Zero-Orbit-Hit Coarse Proximity (`CoarseProximityCountableOrd`)**:
   - `∀ n ≥ 1, q^n[A] ∩ A = ∅` permitted; requires only landing in `[a, a + (Δ + 1))` for some `a ∈ A`.
   - `OrbitReturnCountableOrd.toCoarseProximity`
   - Transfinite ordinal left-multiplication `ordMul`, `ordMulG`, `MT.ordMulG_mt`,
     `Elementary.ordMul_map`, `ordMul_mem_closedLimit`, `IsMulClosed`, `IsMulClosed_mp`.
   - Double-`IsMulClosed` gap-scaled encoding `coarseCantorBlock M₁ M₀ β k := M₁·(k+1) + M₀·(β(k)+1)`
     with `ClosedLimit M₀ > succ Δ, B` and `ClosedLimit M₁ > M₀·(B+1)` pinning simultaneously
     `q^n(M₁) = M₁`, `m = k`, `q^n(M₀) = M₀`, `q^n(β k) = β k` — then squeezing back to `q`!
   - `CoarseProximityCountableOrd.coarseCantor_cofinal_fix`, `two_maps`, `localWitness`
   - `Bk.no_coarseProximityCountableOrd`, `Bk.ModelsZFAxioms.no_coarseProximityCountableOrd`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Section 1: Internal Elementarity-Preserving Finite Map Iteration -/

/-- Identity map on `M`. -/
def idMap (M : V) : V := graph M (fun x => x)

/-- Composition map `g ∘ f` on `M`. -/
def compMap (M g f : V) : V := graph M (fun x => app g (app f x))

theorem idMap_app {M x : V} (hx : x ∈ M) : app (idMap M) x = x := by
  unfold idMap; exact app_graph (by definable) hx

theorem compMap_app {M g f x : V} (hx : x ∈ M) : app (compMap M g f) x = app g (app f x) := by
  unfold compMap; exact app_graph (by definable) hx

theorem Elementary.id (M : V) : Elementary M (idMap M) := by
  refine ⟨isFun_graph (by definable) (fun x hx => hx), fun φ v hv => ?_⟩
  have hfn : (fun i => app (idMap M) (v i)) = v := funext fun i => idMap_app (hv i)
  rw [hfn]

theorem Elementary.comp {M g f : V} (eg : Elementary M g) (ef : Elementary M f) :
    Elementary M (compMap M g f) := by
  refine ⟨isFun_graph (by definable) (fun x hx => eg.1.app (ef.1.app hx)), fun φ v hv => ?_⟩
  have hfn : (fun i => app (compMap M g f) (v i)) = (fun i => app g (app f (v i))) :=
    funext fun i => compMap_app (hv i)
  rw [hfn]
  exact (ef.2 φ v hv).trans (eg.2 φ (fun i => app f (v i)) (fun i => ef.1.app (hv i)))

/-- Predecessor selector on `ω` (`pred1I (succ k) = k`). -/
def pred1I (n : V) : V := desc (fun k => n = succ k)

theorem pred1I_df : T₁ (pred1I (V := V)) := by unfold pred1I; definable

theorem pred1I_succ {k : V} (hk : k ∈ omega V) : pred1I (succ k) = k := by
  unfold pred1I
  exact desc_eq rfl (fun w hw => succ_inj_ord
    ((ord_of_mem_omega hk).succ.mem (hw.symm ▸ self_mem_succ w))
    (ord_of_mem_omega hk) hw.symm)

/-- Recursion step for finite iteration of `q` on `M`. -/
def iterElemStep (M q n r : V) : V :=
  ifSet (n = ∅) (idMap M) (compMap M q (app r (pred1I n)))

theorem iterElemStep_df {M q : V} : T₂ (iterElemStep M q) := by
  intro Γ n r dn dr; unfold iterElemStep
  have dcomp : DT Γ (fun i => compMap M q (app (r i) (pred1I (n i)))) := by
    unfold compMap
    exact graph_df (.par M) (app_df (.par q) (app_df (app_df (dr.old) (pred1I_df dn.old)) .last))
  exact ifSet_df (.eq dn (.par ∅)) (.par (idMap M)) dcomp

theorem iterElemStep_local {M q : V} : PredLocal (omega V) (fun u v => u ∈ v) (iterElemStep M q) := by
  intro n hn r1 r2 heq
  unfold iterElemStep
  by_cases h0 : n = ∅
  · rw [ifSet_pos h0, ifSet_pos h0]
  · rw [ifSet_neg h0, ifSet_neg h0]
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · exact (h0 rfl).elim
    · rw [pred1I_succ hk]
      have harg : app r1 k = app r2 k := app_eq_on (heq k hk (self_mem_succ k))
      rw [harg]

/-- Recursion graph of `n ↦ q^n` on `ω`. -/
def iterElemSeq (M q : V) : V :=
  recGraph (omega V) (fun u v => u ∈ v) (iterElemStep M q)

/-- The `n`-th iterate `q^n : M ≺ M` for `n ∈ ω`. -/
def iterElem (M q n : V) : V := app (iterElemSeq M q) n

theorem iterElem_zero (M q : V) : iterElem M q ∅ = idMap M := by
  unfold iterElem iterElemSeq
  rw [(mem_wfOn (omega V)).rec_eq (by definable) iterElemStep_df iterElemStep_local empty_mem_omega]
  unfold iterElemStep; rw [ifSet_pos rfl]

theorem iterElem_succ {M q k : V} (hk : k ∈ omega V) :
    iterElem M q (succ k) = compMap M q (iterElem M q k) := by
  unfold iterElem iterElemSeq
  rw [(mem_wfOn (omega V)).rec_eq (by definable) iterElemStep_df iterElemStep_local (succ_mem_omega hk)]
  unfold iterElemStep
  rw [ifSet_neg (neEmpty_of_mem (self_mem_succ k)), pred1I_succ hk]

theorem iterElem_one (M q : V) : iterElem M q (succ ∅) = compMap M q (idMap M) := by
  rw [iterElem_succ empty_mem_omega, iterElem_zero]

theorem iterElem_one_app {M q x : V} (hx : x ∈ M) : app (iterElem M q (succ ∅)) x = app q x := by
  rw [iterElem_one, compMap_app hx, idMap_app hx]

/-- Every fixed external first-order formula `φ : Formula ι` defines a `DP` predicate
when evaluated in a set model `M` with definable term bindings. -/
theorem Formula.sat_df {M : V} : ∀ {ι : Type} (φ : Formula ι)
    {Γ : Ctx V} (env : ι → Γ.I → V), (∀ k, DT Γ (env k)) →
    DP Γ (fun i => φ.sat M (fun k => env k i))
  | _, .eq a b, _, env, henv => .eq (henv a) (henv b)
  | _, .mem a b, _, env, henv => .mem (henv a) (henv b)
  | _, .neg a, _, env, henv => .neg (Formula.sat_df a env henv)
  | _, .and a b, _, env, henv => .and (Formula.sat_df a env henv) (Formula.sat_df b env henv)
  | _, .all a, Γ, env, henv => by
      have henv' : ∀ k, DT (Γ.more) (fun j => extendEnv (fun l => env l j.1) j.2 k) := by
        intro k; cases k with
        | none => exact .last
        | some l => exact (henv l).old
      exact .all (.imp (.mem .last (.par M)) (Formula.sat_df a _ henv'))

theorem Elementary.iterElem {M q n : V} (eq : Elementary M q) (hn : n ∈ omega V) :
    Elementary M (Bk.iterElem M q n) := by
  have hfun : ∀ m, m ∈ omega V → IsFun (Bk.iterElem M q m) M M := by
    refine omega_induction (fun m => IsFun (Bk.iterElem M q m) M M) (by definable) ?_ ?_
    · rw [iterElem_zero]; exact (Elementary.id M).1
    · intro m hm ih
      rw [iterElem_succ hm]
      exact isFun_graph (by definable) (fun x hx => eq.1.app (ih.app hx))
  refine ⟨hfun n hn, fun φ v hv => ?_⟩
  have hsat : ∀ m, m ∈ omega V →
      ((φ.sat M v → φ.sat M (fun k => app (Bk.iterElem M q m) (v k))) ∧
       (φ.sat M (fun k => app (Bk.iterElem M q m) (v k)) → φ.sat M v)) := by
    have dp : D₁ (fun m =>
        (φ.sat M v → φ.sat M (fun k => app (Bk.iterElem M q m) (v k))) ∧
        (φ.sat M (fun k => app (Bk.iterElem M q m) (v k)) → φ.sat M v)) := by
      intro Γ m dm
      have hl : DP Γ (fun _ => φ.sat M v) :=
        Formula.sat_df φ (fun k _ => v k) (fun k => .par (v k))
      have hr : DP Γ (fun i => φ.sat M (fun k => app (Bk.iterElem M q (m i)) (v k))) :=
        Formula.sat_df φ (fun k i => app (Bk.iterElem M q (m i)) (v k))
          (fun k => app_df (app_df (.par (iterElemSeq M q)) dm) (.par (v k)))
      exact .and (.imp hl hr) (.imp hr hl)
    refine omega_induction _ dp ?_ ?_
    · have hfn : (fun k => app (Bk.iterElem M q ∅) (v k)) = v :=
        funext fun k => by rw [iterElem_zero, idMap_app (hv k)]
      rw [hfn]; exact ⟨fun h => h, fun h => h⟩
    · intro m hm ih
      have hfn : (fun k => app (Bk.iterElem M q (succ m)) (v k)) =
          (fun k => app q (app (Bk.iterElem M q m) (v k))) :=
        funext fun k => by rw [iterElem_succ hm, compMap_app (hv k)]
      rw [hfn]
      have hstep := eq.2 φ (fun k => app (Bk.iterElem M q m) (v k))
        (fun k => (hfun m hm).app (hv k))
      exact ⟨fun h => hstep.mp (ih.1 h), fun h => ih.2 (hstep.mpr h)⟩
  exact ⟨(hsat n hn).1, (hsat n hn).2⟩

theorem elem_ord_mono {ζ q α β : V} (cζ : ClosedLimit ζ)
    (eq : Elementary (vRank ζ) q) (hα : α ∈ ζ) (hβ : β ∈ ζ) (hsub : α ⊆ β) :
    app q α ⊆ app q β := by
  have hαM := ord_mem_vRank cζ.ord hα
  have hβM := ord_mem_vRank cζ.ord hβ
  exact (eq.sub_iff (trans_vRank cζ.ord) hαM hβM).mp hsub

theorem elem_ord_mem_ζ {ζ q α : V} (cζ : ClosedLimit ζ)
    (eq : Elementary (vRank ζ) q) (hα : α ∈ ζ) : app q α ∈ ζ := by
  have hαM := ord_mem_vRank cζ.ord hα
  have oqα : Ord (app q α) := (eq.preserves_MP1 (MP.Ord_mp cζ) hαM).mp (cζ.ord.mem hα)
  exact (cζ.ord_mem_iff oqα).mp (eq.1.app hαM)

theorem elem_iterElem_le_map {ζ q α n : V} (cζ : ClosedLimit ζ)
    (eq : Elementary (vRank ζ) q) (hα : α ∈ ζ) (hn : n ∈ omega V) :
    α ⊆ app (iterElem (vRank ζ) q n) α :=
  elem_ord_le_map cζ (eq.iterElem hn) hα

theorem elem_iterElem_pos_squeeze {ζ q α n : V} (cζ : ClosedLimit ζ)
    (eq : Elementary (vRank ζ) q) (hα : α ∈ ζ) (hn : n ∈ omega V) (hpos : (∅ : V) ∈ n) :
    α ⊆ app q α ∧ app q α ⊆ app (iterElem (vRank ζ) q n) α := by
  refine ⟨elem_ord_le_map cζ eq hα, ?_⟩
  rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
  · exact (not_mem_empty ∅ hpos).elim
  · rw [iterElem_succ hk, compMap_app (ord_mem_vRank cζ.ord hα)]
    have hβ_le : α ⊆ app (iterElem (vRank ζ) q k) α := elem_iterElem_le_map cζ eq hα hk
    have hβ_ζ : app (iterElem (vRank ζ) q k) α ∈ ζ := elem_ord_mem_ζ cζ (eq.iterElem hk) hα
    exact elem_ord_mono cζ eq hα hβ_ζ hβ_le

/-- **Positive-Iterate Ordinal Squeeze (`elem_iterElem_pos_fix_iff`):**
For `ClosedLimit ζ`, `Elementary (vRank ζ) q`, `α ∈ ζ`, and `n ∈ ω` with `∅ ∈ n`,
`q^n(α) = α ↔ q(α) = α`. -/
theorem elem_iterElem_pos_fix_iff {ζ q α n : V} (cζ : ClosedLimit ζ)
    (eq : Elementary (vRank ζ) q) (hα : α ∈ ζ) (hn : n ∈ omega V) (hpos : (∅ : V) ∈ n) :
    app (iterElem (vRank ζ) q n) α = α ↔ app q α = α := by
  constructor
  · intro hfix
    obtain ⟨h1, h2⟩ := elem_iterElem_pos_squeeze cζ eq hα hn hpos
    rw [hfix] at h2
    apply ext; intro z
    exact ⟨fun hz => h2 z hz, fun hz => h1 z hz⟩
  · intro hfix
    refine omega_induction (fun m => app (iterElem (vRank ζ) q m) α = α) (by definable) ?_ ?_ n hn
    · rw [iterElem_zero, idMap_app (ord_mem_vRank cζ.ord hα)]
    · intro m hm ih
      rw [iterElem_succ hm, compMap_app (ord_mem_vRank cζ.ord hα), ih, hfix]

/-! ## Section 2: Zero-1-Step-Overlap Variable-Iterate Orbit Return Refutation -/

/-- **Variable-Iterate Orbit-Return Countable-Ordinal Rank Embeddings:**
`q[A] ∩ A` may be completely empty at step 1, and `n ∈ ω \ {0}` may vary arbitrarily
from point to point `y ∈ A`. -/
def OrbitReturnCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ A, IsCountableOrdSet A → ∀ τ, ClosedLimit τ → δ ∈ τ → A ∈ vRank τ →
    ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      (∀ x, x ∈ A → ∃ y, y ∈ A ∧ x ∈ y ∧
        ∃ n, n ∈ omega V ∧ (∅ : V) ∈ n ∧ app (iterElem (vRank τ) q n) y ∈ A)

/-- `InfiniteOverlapCountableOrd δ → OrbitReturnCountableOrd δ` (taking `n = succ ∅`). -/
theorem InfiniteOverlapCountableOrd.toOrbitReturn {δ : V}
    (io : InfiniteOverlapCountableOrd δ) : OrbitReturnCountableOrd δ := by
  refine ⟨io.1, fun A hA τ cτ hδτ hAM => ?_⟩
  obtain ⟨q, eq, hcrit, hcof⟩ := io.2 A hA τ cτ hδτ hAM
  refine ⟨q, eq, hcrit, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy, hqy⟩ := hcof x hx
  have hyM : y ∈ vRank τ := trans_vRank cτ.ord _ hAM _ hy
  exact ⟨y, hy, hxy, succ ∅, succ_mem_omega empty_mem_omega, self_mem_succ ∅,
    by rw [iterElem_one_app hyM]; exact hqy⟩

theorem OrbitReturnCountableOrd.cantor_cofinal_fix {δ M ζ : V} {β : V → V}
    (orb : OrbitReturnCountableOrd δ)
    (cζ : ClosedLimit ζ) (cM : ClosedLimit M) (hδζ : δ ∈ ζ) (hMζ : M ∈ ζ)
    (dβ : T₁ β)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    (hβ_M : ∀ k, k ∈ omega V → β k ∈ M)
    (habvζ : aboveSet (cantorSet M β) ∈ ζ) :
    ∃ q, Elementary (vRank ζ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      app q M = M ∧
      (∀ K, K ∈ omega V → ∃ k, k ∈ omega V ∧ K ⊆ k ∧ app q (β k) = β k) := by
  have oM : Ord M := cM.ord
  have h0M : (∅ : V) ∈ M := cM.ord.mem_trans cM.omega_mem empty_mem_omega
  have hlimM : ∀ u, u ∈ M → succ u ∈ M := cM.limit
  have hcnt : IsCountableOrdSet (cantorSet M β) :=
    cantorSet_countable dβ oM h0M hlimM hβ_ord hβ_M
  have hsub : cantorSet M β ⊆ aboveSet (cantorSet M β) :=
    fun y hy => mem_aboveSet (hcnt.1 y hy) hy
  have hset_M : cantorSet M β ∈ vRank ζ :=
    cζ.sub_mem (ord_mem_vRank cζ.ord habvζ) hsub
  obtain ⟨q, eq, hcrit, hcof⟩ := orb.2 (cantorSet M β) hcnt ζ cζ hδζ hset_M
  have hx0 : cantorBlock M β ∅ ∈ cantorSet M β :=
    (mem_cantorSet_iff dβ).mpr ⟨∅, empty_mem_omega, rfl⟩
  obtain ⟨y0, hy0, _, n0, hn0, hpos0, hqn0⟩ := hcof _ hx0
  obtain ⟨k0, hk0, rfl⟩ := (mem_cantorSet_iff dβ).mp hy0
  obtain ⟨m0, hm0, hq0_eq⟩ := (mem_cantorSet_iff dβ).mp hqn0
  obtain ⟨hfixM_n0, _, _⟩ :=
    cantorBlock_single_hit_pins cζ cM hMζ hβ_ord hβ_M (eq.iterElem hn0) hk0 hm0 hq0_eq.symm
  have hfixM : app q M = M :=
    (elem_iterElem_pos_fix_iff cζ eq hMζ hn0 hpos0).mp hfixM_n0
  refine ⟨q, eq, hcrit, hfixM, fun K hK => ?_⟩
  have hxK : cantorBlock M β K ∈ cantorSet M β :=
    (mem_cantorSet_iff dβ).mpr ⟨K, hK, rfl⟩
  obtain ⟨y, hy, hxy, n, hn, hpos, hqn⟩ := hcof _ hxK
  obtain ⟨k, hk, rfl⟩ := (mem_cantorSet_iff dβ).mp hy
  obtain ⟨m, hm, hqm⟩ := (mem_cantorSet_iff dβ).mp hqn
  have hKk : K ⊆ k := by
    rcases (ord_of_mem_omega hK).trichotomy (ord_of_mem_omega hk) with hlt | heq | hgt
    · exact (ord_of_mem_omega hk).mem_subset hlt
    · rw [heq]; exact fun _ w => w
    · have h := cantorBlock_strict_mono oM h0M hlimM hβ_ord hβ_M hk hK hgt
      exact (mem_not_self _ ((cantorBlock_ord oM h0M hlimM hβ_ord hK).mem_trans h hxy)).elim
  obtain ⟨_, _, hfixβk_n⟩ :=
    cantorBlock_single_hit_pins cζ cM hMζ hβ_ord hβ_M (eq.iterElem hn) hk hm hqm.symm
  have hβk_ζ : β k ∈ ζ := cζ.ord.mem_trans hMζ (hβ_M k hk)
  have hfixβk : app q (β k) = β k :=
    (elem_iterElem_pos_fix_iff cζ eq hβk_ζ hn hpos).mp hfixβk_n
  exact ⟨k, hk, hKk, hfixβk⟩

theorem OrbitReturnCountableOrd.two_maps {δ : V}
    (orb : OrbitReturnCountableOrd δ) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ Landing h d ∧ Landing h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) := by
  have od : Ord δ := orb.1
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
  obtain ⟨M, cM, hδM, _⟩ := exists_closedLimit_above od.succ
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have hδ_in_M : δ ∈ M := cM.ord.mem_trans hδM (self_mem_succ δ)
  let cβ : V → V := fun _ => δ
  have dcβ : T₁ cβ := by unfold cβ; definable
  let topOrd := bin (succ θ) (bin (succ (aboveSet (cantorSet M cβ))) (succ M))
  have otop : Ord topOrd :=
    ord_bin oθ.succ (ord_bin (ord_aboveSet (cantorSet M cβ)).succ cM.ord.succ)
  obtain ⟨ζ, cζ, htopζ, hextra⟩ := exists_closedLimit_above otop
    (extraLand δ) (extraLand_df δ) (fun β _ => ord_extraLand δ β)
  have hM := trans_vRank cζ.ord
  have hθζ : θ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ θ)))
  have hθM : θ ∈ vRank ζ := ord_mem_vRank cζ.ord hθζ
  have habvζ : aboveSet (cantorSet M cβ) ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inl (self_mem_succ _)))))
  have hMζ : M ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inr (self_mem_succ _)))))
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hMζ hδ_in_M
  have hδ_v : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδζ
  have hHM : H ∈ vRank ζ := by
    have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
      (by definable) (nextTest_def δ dfF)
    have hfun : IsFun H δ θ := by
      refine ⟨?_, hH_in_θ⟩
      apply ext; intro z; unfold H recGraph
      rw [mem_graph drv, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph drv hx]
    exact hM _ (cζ.funcs_mem hδ_v hθM) _ (mem_funcs.mpr hfun)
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
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)
          exact .inr ⟨x, hx, z, hz, hfl.2.mpr rfl⟩
      · rintro (rfl | ⟨x, hx, z, hz, hfl⟩)
        · exact .inl (.inl rfl)
        · have hxδ := od.mem_trans hi hx
          have heq := (IsFLandO_iff_eq cζ (k := u) hextra (hH_spec x hxδ).1
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)).2.mp hfl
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
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)).2.mp hfl
            exact hBi_mem.mpr (.inr ⟨x, hx, z, hz, heq⟩)
        · intro huBi
          rcases hBi_mem.mp huBi with heq | ⟨x, hx, z, hz, rfl⟩
          · rw [heq]; exact (hBspec δ hδ_v).mpr (.inl rfl)
          · have hxδ := od.mem_trans hi hx
            have hfl := IsFLandO_iff_eq cζ (k := F_land δ (app H x) z) hextra (hH_spec x hxδ).1
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)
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
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, _, hcof⟩ :=
    orb.cantor_cofinal_fix cζ cM hδζ hMζ dcβ (fun _ _ => od) (fun _ _ => hδ_in_M) habvζ
  obtain ⟨_, _, _, hfixδ⟩ := hcof ∅ empty_mem_omega
  have hfixH : app j H = H := by
    have h1 := (ej.preserves_MP2 (MP.IsTestSeqO_mp cζ) hδ_v hHM).mp hH_is
    rw [hfixδ] at h1
    exact hH_uniq (app j H) (ej.1.app hHM) h1
  have actδ := ej.action_of_closedLimit cζ hδ_v hfixδ
  have hcc : c ∈ app j c := (actδ.increasing od hcδ).resolve_left (Ne.symm cp.2.1)
  obtain ⟨oh, th, dh, _⟩ := hH_spec c hcδ
  have hhM : app H c ∈ vRank ζ := hM _ hθM _ (hH_in_θ c hcδ)
  have pj : Landing (app H c) j := ej.landing_of_closedLimit cζ oh hhM th
  have bad : app j (app H c) ≠ F_land δ (app H c) (graph δ (app j)) := by
    intro heq
    have hev : app H (app j c) = F_land δ (app H c) (graph δ (app j)) := by
      have h1 := ej.preserves_MT2 (MT.app_mt cζ) hHM (hM _ hδ_v _ hcδ)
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

theorem OrbitReturnCountableOrd.localWitness {δ h s : V}
    (orb : OrbitReturnCountableOrd δ)
    (oh : Ord h) (th : Thin h) (dh : δ ∈ h) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
  have od : Ord δ := orb.1
  obtain ⟨h', oh', th', hh'⟩ := exists_thin_above oh
  have hbound : IsFun (kRank h h) (KW h h) h' := th.bound oh th' oh' hh'
  have hrk_mem : ∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ h' := fun n hn =>
    hbound.app (each n hn)
  let seq : V → V := fun n =>
    ifSet (n = ∅) h (app (kRank h h) (app s (pred1I n)))
  have dseq : T₁ seq := by
    intro Γ n dn; unfold seq
    exact ifSet_df (.eq dn (.par ∅)) (.par h)
      (app_df (.par (kRank h h)) (app_df (.par s) (pred1I_df dn)))
  have hseq0 : seq ∅ = h := by unfold seq; rw [ifSet_pos rfl]
  have hseq_succ : ∀ k, k ∈ omega V → seq (succ k) = app (kRank h h) (app s k) := by
    intro k hk; unfold seq
    rw [ifSet_neg (neEmpty_of_mem (self_mem_succ k)), pred1I_succ hk]
  have hseq_ord : ∀ n, n ∈ omega V → Ord (seq n) := by
    intro n hn
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · rw [hseq0]; exact oh
    · rw [hseq_succ k hk]; exact oh'.mem (hrk_mem k hk)
  let fSeq := graph (omega V) seq
  have hfSeq_ord : ∀ n, n ∈ omega V → Ord (app fSeq n) := by
    intro n hn; rw [app_graph dseq hn]; exact hseq_ord n hn
  let β_fn : V → V := betaVal h' fSeq
  have dβ : T₁ β_fn := betaVal_df h' fSeq
  have hβ_ord : ∀ k, k ∈ omega V → Ord (β_fn k) := ord_betaVal oh' hfSeq_ord
  let B := aboveSet (repl (omega V) β_fn)
  have oB : Ord B := ord_aboveSet _
  obtain ⟨M, cM, hBM, _⟩ := exists_closedLimit_above oB.succ
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have hβ_M : ∀ k, k ∈ omega V → β_fn k ∈ M := fun k hk =>
    cM.ord.mem_trans hBM (oB.succ.mem_trans (self_mem_succ B)
      (mem_aboveSet (hβ_ord k hk) ((mem_repl dβ).mpr ⟨k, hk, rfl⟩)))
  let topOrd := bin (succ (aboveSet (cantorSet M β_fn))) (bin (succ M) (succ (succ h')))
  have otop : Ord topOrd :=
    ord_bin (ord_aboveSet (cantorSet M β_fn)).succ (ord_bin cM.ord.succ oh'.succ.succ)
  obtain ⟨ζ, cζ, htopζ, _⟩ := exists_closedLimit_above otop
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have habvζ : aboveSet (cantorSet M β_fn) ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ _)))
  have hMζ : M ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inl (self_mem_succ _)))))
  have hsh'ζ : succ h' ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inr (self_mem_succ _)))))
  have hh'ζ : h' ∈ ζ := cζ.ord.mem_trans hsh'ζ (self_mem_succ h')
  have hhζ : h ∈ ζ := cζ.ord.mem_trans hh'ζ hh'
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hhζ dh
  have hh'M : h' ∈ vRank ζ := ord_mem_vRank cζ.ord hh'ζ
  have hhM : h ∈ vRank ζ := ord_mem_vRank cζ.ord hhζ
  have hseq_ζ : ∀ n, n ∈ omega V → seq n ∈ ζ := by
    intro n hn
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · rw [hseq0]; exact hhζ
    · rw [hseq_succ k hk]; exact cζ.ord.mem_trans hh'ζ (hrk_mem k hk)
  have hfSeq_ζ : ∀ n, n ∈ omega V → app fSeq n ∈ ζ := by
    intro n hn; rw [app_graph dseq hn]; exact hseq_ζ n hn
  have hβ_ζ : ∀ k, k ∈ omega V → β_fn k ∈ ζ :=
    fun k hk => cζ.ord.mem_trans hMζ (hβ_M k hk)
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, _, hcof⟩ :=
    orb.cantor_cofinal_fix cζ cM hδζ hMζ dβ hβ_ord hβ_M habvζ
  obtain ⟨n0, hn0, _, hfn0⟩ := hcof ∅ empty_mem_omega
  have hfixh' : app j h' = h' :=
    (betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_ζ hβ_ζ n0 hn0 hfn0).1
  have hfix_seq : ∀ m, m ∈ omega V → app j (seq m) = seq m := by
    intro m hm
    obtain ⟨n, hn, hmn, hfn⟩ := hcof m hm
    have hfapp := (betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_ζ hβ_ζ n hn hfn).2 m hm hmn
    rwa [app_graph dseq hm] at hfapp
  have hfixh : app j h = h := by
    have h0 := hfix_seq ∅ empty_mem_omega; rwa [hseq0] at h0
  have hfix_rk : ∀ k, k ∈ omega V →
      app j (app (kRank h h) (app s k)) = app (kRank h h) (app s k) := by
    intro k hk
    have h1 := hfix_seq (succ k) (succ_mem_omega hk); rwa [hseq_succ k hk] at h1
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

/-- **Headline Pure-`ZF` Refutation (`Bk.no_orbitReturnCountableOrd`):** -/
theorem no_orbitReturnCountableOrd : ¬ ∃ δ : V, OrbitReturnCountableOrd δ := by
  rintro ⟨δ, orb⟩
  obtain ⟨h, d, e, oh, th, dh, md, me, kl, agree⟩ := orb.two_maps
  obtain ⟨b, s, w⟩ := build_series md me kl
  obtain ⟨xd, t, ht, g, pass, moved⟩ := orb.localWitness oh th dh w.list w.each
  have xh := oh.mem_trans dh xd
  have keep := w.fixes_move md me kl ht g pass xh
  rw [agree _ xd] at keep
  have val := (me.2.2.2.2.2 t ht g).2.2 _ xh
  have l := g.low _ xh
  have step := l.2.resolve_left (Ne.symm moved)
  have strict := me.2.2.2.1 _ xh _ l.1 step
  rw [val, keep] at strict
  exact mem_not_self _ strict

/-! ## Section 3: Zero-Orbit-Hit Coarse Proximity Refutation (`CoarseProximityCountableOrd`) -/

/-- **Coarse-Proximity Countable-Ordinal Rank Embeddings (`∀ n ≥ 1, q^n[A] ∩ A = ∅` permitted):**
For every gap ordinal `Δ` and every countable ordinal set `A ∈ [Ord]^ω`, inside every
`ClosedLimit τ` containing `δ, Δ` and `A ∈ vRank τ`, there is `q : V_τ ≺ V_τ` with
`crit(q) < δ` mapping cofinally many `y ∈ A` via some variable positive iterate `n ≥ 1`
merely into `[a, a + (Δ + 1))` for some `a ∈ A`. -/
def CoarseProximityCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ Δ, Ord Δ → ∀ A, IsCountableOrdSet A →
    ∀ τ, ClosedLimit τ → δ ∈ τ → Δ ∈ τ → A ∈ vRank τ →
      ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
        (∀ x, x ∈ A → ∃ y, y ∈ A ∧ x ∈ y ∧
          ∃ n, n ∈ omega V ∧ (∅ : V) ∈ n ∧
            ∃ a, a ∈ A ∧ a ⊆ app (iterElem (vRank τ) q n) y ∧
              app (iterElem (vRank τ) q n) y ∈ ordAdd a (succ Δ))

/-- `OrbitReturnCountableOrd δ → CoarseProximityCountableOrd δ` (taking `a = q^n(y)`). -/
theorem OrbitReturnCountableOrd.toCoarseProximity {δ : V}
    (orb : OrbitReturnCountableOrd δ) : CoarseProximityCountableOrd δ := by
  refine ⟨orb.1, fun Δ oΔ A hA τ cτ hδτ _ hAM => ?_⟩
  obtain ⟨q, eq, hcrit, hcof⟩ := orb.2 A hA τ cτ hδτ hAM
  refine ⟨q, eq, hcrit, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy, n, hn, hpos, hqn⟩ := hcof x hx
  have h0_sΔ : (∅ : V) ∈ succ Δ := by
    rcases (ord_empty.subset_iff oΔ.succ).mp (fun _ u => (not_mem_empty _ u).elim) with hlt | heq
    · exact hlt
    · exact (neEmpty_of_mem (self_mem_succ Δ) heq.symm).elim
  have hlt : app (iterElem (vRank τ) q n) y ∈
      ordAdd (app (iterElem (vRank τ) q n) y) (succ Δ) := by
    have h := ordAdd_strict_mono (a := app (iterElem (vRank τ) q n) y) oΔ.succ h0_sΔ
    rwa [ordAdd_zero] at h
  exact ⟨y, hy, hxy, n, hn, hpos, _, hqn, fun _ u => u, hlt⟩

/-! ### 3a. Associativity of `ordAdd` & basic `ordAdd` cancellation helpers -/

theorem ordAdd_range {a b w : V} (ob : Ord b)
    (hw : w ∈ ordAdd a b) : w ∈ a ∨ ∃ y, y ∈ b ∧ w = ordAdd a y := by
  refine ob.succ.induction (fun t => ∀ p, p ∈ ordAdd a t → p ∈ a ∨ ∃ y, y ∈ t ∧ p = ordAdd a y)
    (by definable) ?_ b (self_mem_succ b) w hw
  intro t ht ih p hp
  have ot := ob.succ.mem ht
  rw [ordAdd_eq ot, mem_bin, mem_un] at hp
  rcases hp with hpa | ⟨u, hu, hpu⟩
  · exact .inl hpa
  · have d1 : T₁ (fun y => succ (ordAdd a y)) := by definable
    obtain ⟨y, hy, rfl⟩ := (mem_repl d1).mp hu
    rcases mem_succ.mp hpu with hlt | rfl
    · rcases ih y hy p hlt with hpa | ⟨y', hy', rfl⟩
      · exact .inl hpa
      · exact .inr ⟨y', ot.mem_trans hy hy', rfl⟩
    · exact .inr ⟨y, hy, rfl⟩

theorem ordAdd_assoc {a b c : V} (oa : Ord a) (ob : Ord b) (oc : Ord c) :
    ordAdd (ordAdd a b) c = ordAdd a (ordAdd b c) := by
  refine oc.succ.induction (fun w => ordAdd (ordAdd a b) w = ordAdd a (ordAdd b w))
    (by definable) ?_ c (self_mem_succ c)
  intro w hw ih
  have ow : Ord w := oc.succ.mem hw
  apply ext; intro z
  have d1 : T₁ (fun y => succ (ordAdd (ordAdd a b) y)) := by definable
  have d2 : T₁ (fun y => succ (ordAdd b y)) := by definable
  have d3 : T₁ (fun y => succ (ordAdd a y)) := by definable
  rw [ordAdd_eq ow, mem_bin, mem_un]
  constructor
  · rintro hz
    rcases hz with h1 | ⟨u, hu, hzu⟩
    · rw [ordAdd_eq ob, mem_bin, mem_un] at h1
      rcases h1 with hza | ⟨v, hv, hzv⟩
      · rw [ordAdd_eq (ord_ordAdd ob ow), mem_bin]; exact .inl hza
      · obtain ⟨y, hy, rfl⟩ := (mem_repl d3).mp hv
        have hmem_bw : y ∈ ordAdd b w := ordAdd_le_left ow y hy
        rw [ordAdd_eq (ord_ordAdd ob ow), mem_bin, mem_un]
        exact .inr ⟨succ (ordAdd a y),
          (mem_repl d3).mpr ⟨y, hmem_bw, rfl⟩, hzv⟩
    · obtain ⟨y, hy, rfl⟩ := (mem_repl d1).mp hu
      have hmem_bw : ordAdd b y ∈ ordAdd b w := ordAdd_strict_mono ow hy
      rw [ordAdd_eq (ord_ordAdd ob ow), mem_bin, mem_un]
      refine .inr ⟨succ (ordAdd a (ordAdd b y)),
        (mem_repl d3).mpr ⟨ordAdd b y, hmem_bw, rfl⟩, ?_⟩
      rwa [← ih y hy]
  · intro hz
    rw [ordAdd_eq (ord_ordAdd ob ow), mem_bin, mem_un] at hz
    rcases hz with hza | ⟨u, hu, hzu⟩
    · exact .inl (ordAdd_le_left ob z hza)
    · obtain ⟨t, ht, rfl⟩ := (mem_repl d3).mp hu
      rw [ordAdd_eq ow, mem_bin, mem_un] at ht
      rcases ht with htb | ⟨v, hv, htv⟩
      · refine .inl ?_
        rw [ordAdd_eq ob, mem_bin, mem_un]
        exact .inr ⟨succ (ordAdd a t), (mem_repl d3).mpr ⟨t, htb, rfl⟩, hzu⟩
      · obtain ⟨y, hy, rfl⟩ := (mem_repl d2).mp hv
        have hsub : succ (ordAdd a t) ⊆ succ (ordAdd a (ordAdd b y)) := by
          rcases mem_succ.mp htv with hlt | heq
          · have hmono : ordAdd a t ∈ ordAdd a (ordAdd b y) :=
              ordAdd_strict_mono (ord_ordAdd ob (ow.mem hy)) hlt
            intro p hp
            rcases mem_succ.mp hp with hp' | rfl
            · exact mem_succ.mpr (.inl ((ord_ordAdd oa (ord_ordAdd ob (ow.mem hy))).mem_trans hmono hp'))
            · exact mem_succ.mpr (.inl hmono)
          · rw [heq]; exact fun _ p => p
        exact .inr ⟨succ (ordAdd (ordAdd a b) y), (mem_repl d1).mpr ⟨y, hy, rfl⟩,
          by rw [ih y hy]; exact hsub z hzu⟩

theorem ordAdd_le_left_cancel {a b c : V} (ob : Ord b) (oc : Ord c)
    (h : ordAdd a b ⊆ ordAdd a c) : b ⊆ c := by
  rcases ob.trichotomy oc with hlt | heq | hgt
  · exact oc.mem_subset hlt
  · rw [heq]; exact fun _ w => w
  · have hstrict := ordAdd_strict_mono (a := a) ob hgt
    exact (mem_not_self _ (h _ hstrict)).elim

theorem ordAdd_mem_left_cancel {a b c : V} (oa : Ord a) (ob : Ord b) (oc : Ord c)
    (h : ordAdd a b ∈ ordAdd a c) : b ∈ c := by
  rcases ob.trichotomy oc with hlt | heq | hgt
  · exact hlt
  · rw [heq] at h; exact (mem_not_self _ h).elim
  · have hstrict := ordAdd_strict_mono (a := a) ob hgt
    exact (mem_not_self _ ((ord_ordAdd oa ob).mem_trans hstrict h)).elim

/-! ### 3b. Transfinite Ordinal Left-Multiplication (`ordMul`, `ordMulG`, `MT.ordMulG_mt`) -/

theorem ordAddG_df {Γ : Ctx V} {a b : Γ.I → V} (da : DT Γ a) (db : DT Γ b) :
    DT Γ (fun i => ordAddG (a i) (b i)) := by
  unfold ordAddG ordAddRecG
  have drec : DT Γ (fun i => recGraph (succ (b i)) (fun u v => u ∈ v) (ordAddStep (a i))) :=
    recGraph_df (succ_df db) (.mem DT.last.old .last)
      (ordAddStep_df da.old.old DT.last.old .last)
  exact app_df (ifSet_df (.and (defOrd da) (defOrd db)) drec (.par ∅)) db

/-- Step function for transfinite ordinal left-multiplication `a · b`. -/
def ordMulStep (a x g : V) : V :=
  un (repl x (fun y => ordAddG (app g y) a))

theorem ordMulStep_df {Γ : Ctx V} {a x g : Γ.I → V}
    (da : DT Γ a) (dx : DT Γ x) (dg : DT Γ g) :
    DT Γ (fun i => ordMulStep (a i) (x i) (g i)) := by
  unfold ordMulStep
  exact un_df (repl_df dx (ordAddG_df (app_df dg.old .last) da.old))

theorem ordMulStep_local {a θ : V} (oθ : Ord θ) :
    PredLocal θ (fun u v => u ∈ v) (ordMulStep a) := by
  intro x hx u v heq
  unfold ordMulStep
  congr 1
  apply ext; intro z
  have d1 : T₁ (fun (y : V) => ordAddG (app u y) a) := fun dy =>
    ordAddG_df (app_df (.par u) dy) (.par a)
  have d2 : T₁ (fun (y : V) => ordAddG (app v y) a) := fun dy =>
    ordAddG_df (app_df (.par v) dy) (.par a)
  rw [mem_repl d1, mem_repl d2]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by rw [app_eq_on (heq y (oθ.mem_trans hx hy) hy)]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by rw [app_eq_on (heq y (oθ.mem_trans hx hy) hy)]⟩

/-- Transfinite ordinal left-multiplication `ordMul a b = a · b`. -/
def ordMul (a b : V) : V :=
  app (recGraph (succ b) (fun u v => u ∈ v) (ordMulStep a)) b

theorem ordMul_rec_agree {a α β : V} (oα : Ord α) (oβ : Ord β) {γ : V}
    (hγα : γ ∈ α) (hγβ : γ ∈ β) :
    app (recGraph α (fun u v => u ∈ v) (ordMulStep a)) γ =
    app (recGraph β (fun u v => u ∈ v) (ordMulStep a)) γ := by
  have ds : T₂ (ordMulStep a) := fun dx dg => ordMulStep_df (.par a) dx dg
  have dp : D₁ (fun u => u ∈ β →
      app (recGraph α (fun x y => x ∈ y) (ordMulStep a)) u =
      app (recGraph β (fun x y => x ∈ y) (ordMulStep a)) u) := by
    intro Γ u du
    have d1 : DT Γ (fun _ => recGraph α (fun x y => x ∈ y) (ordMulStep a)) :=
      recGraph_df (.par α) (.mem DT.last.old .last)
        (ordMulStep_df (.par a) DT.last.old .last)
    have d2 : DT Γ (fun _ => recGraph β (fun x y => x ∈ y) (ordMulStep a)) :=
      recGraph_df (.par β) (.mem DT.last.old .last)
        (ordMulStep_df (.par a) DT.last.old .last)
    exact .imp (.mem du (.par β)) (.eq (app_df d1 du) (app_df d2 du))
  refine oα.induction (fun u => u ∈ β →
      app (recGraph α (fun x y => x ∈ y) (ordMulStep a)) u =
      app (recGraph β (fun x y => x ∈ y) (ordMulStep a)) u) dp ?_ γ hγα hγβ
  intro u hu ih huβ
  rw [(mem_wfOn α).rec_eq (by definable) ds (ordMulStep_local oα) hu,
      (mem_wfOn β).rec_eq (by definable) ds (ordMulStep_local oβ) huβ]
  unfold ordMulStep
  congr 1; apply ext; intro z
  have d1 : T₁ (fun (y : V) => ordAddG (app (recGraph α (fun x y => x ∈ y) (ordMulStep a)) y) a) :=
    fun dy => ordAddG_df (app_df (recGraph_df (.par α) (.mem DT.last.old .last)
      (ordMulStep_df (.par a) DT.last.old .last)) dy) (.par a)
  have d2 : T₁ (fun (y : V) => ordAddG (app (recGraph β (fun x y => x ∈ y) (ordMulStep a)) y) a) :=
    fun dy => ordAddG_df (app_df (recGraph_df (.par β) (.mem DT.last.old .last)
      (ordMulStep_df (.par a) DT.last.old .last)) dy) (.par a)
  rw [mem_repl d1, mem_repl d2]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by
      change ordAddG (app (recGraph α (fun x y => x ∈ y) (ordMulStep a)) y) a =
             ordAddG (app (recGraph β (fun x y => x ∈ y) (ordMulStep a)) y) a
      rw [ih y hy (oβ.mem_trans huβ hy)]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by
      change ordAddG (app (recGraph β (fun x y => x ∈ y) (ordMulStep a)) y) a =
             ordAddG (app (recGraph α (fun x y => x ∈ y) (ordMulStep a)) y) a
      rw [ih y hy (oβ.mem_trans huβ hy)]⟩

theorem ordMul_df {Γ : Ctx V} {a b : Γ.I → V} (da : DT Γ a) (db : DT Γ b) :
    DT Γ (fun i => ordMul (a i) (b i)) := by
  unfold ordMul
  have drec : DT Γ (fun i => recGraph (succ (b i)) (fun u v => u ∈ v) (ordMulStep (a i))) :=
    recGraph_df (succ_df db) (.mem DT.last.old .last)
      (ordMulStep_df da.old.old DT.last.old .last)
  exact app_df drec db

theorem ordMul_eq {a b : V} (ob : Ord b) :
    ordMul a b = un (repl b (fun y => ordAddG (ordMul a y) a)) := by
  have ds : T₂ (ordMulStep a) := fun dx dg => ordMulStep_df (.par a) dx dg
  unfold ordMul
  rw [(mem_wfOn (succ b)).rec_eq (by definable) ds (ordMulStep_local ob.succ) (self_mem_succ b)]
  unfold ordMulStep
  congr 1; apply ext; intro z
  have d1 : T₁ (fun (y : V) => ordAddG (app (recGraph (succ b) (fun u v => u ∈ v) (ordMulStep a)) y) a) :=
    fun dy => ordAddG_df (app_df (recGraph_df (.par (succ b)) (.mem DT.last.old .last)
      (ordMulStep_df (.par a) DT.last.old .last)) dy) (.par a)
  have d2 : T₁ (fun (y : V) => ordAddG (app (recGraph (succ y) (fun u v => u ∈ v) (ordMulStep a)) y) a) :=
    fun dy => ordAddG_df (app_df (recGraph_df (succ_df dy) (.mem DT.last.old .last)
      (ordMulStep_df (.par a) DT.last.old .last)) dy) (.par a)
  rw [mem_repl d1, mem_repl d2]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by
      change ordAddG (app (recGraph (succ b) (fun u v => u ∈ v) (ordMulStep a)) y) a =
             ordAddG (app (recGraph (succ y) (fun u v => u ∈ v) (ordMulStep a)) y) a
      rw [ordMul_rec_agree ob.succ (ob.mem hy).succ (mem_succ.mpr (.inl hy)) (self_mem_succ y)]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by
      change ordAddG (app (recGraph (succ y) (fun u v => u ∈ v) (ordMulStep a)) y) a =
             ordAddG (app (recGraph (succ b) (fun u v => u ∈ v) (ordMulStep a)) y) a
      rw [ordMul_rec_agree ob.succ (ob.mem hy).succ (mem_succ.mpr (.inl hy)) (self_mem_succ y)]⟩

theorem ord_ordMul {a b : V} (oa : Ord a) (ob : Ord b) : Ord (ordMul a b) := by
  refine ob.succ.induction (fun y => Ord (ordMul a y))
    (fun dy => defOrd (ordMul_df (.par a) dy)) ?_ b (self_mem_succ b)
  intro y hy ih
  have oy := ob.succ.mem hy
  rw [ordMul_eq oy]
  have drep : T₁ (fun t => ordAddG (ordMul a t) a) := fun dt =>
    ordAddG_df (ordMul_df (.par a) dt) (.par a)
  apply ord_un_of_ord_members
  intro u hu
  obtain ⟨t, ht, rfl⟩ := (mem_repl drep).mp hu
  rw [ordAddG_of_ord (ih t ht) oa]
  exact ord_ordAdd (ih t ht) oa

theorem ordMul_zero (a : V) : ordMul a ∅ = ∅ := by
  rw [ordMul_eq ord_empty]
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨u, hu, _⟩ := mem_un.mp hz
    have drep : T₁ (fun t => ordAddG (ordMul a t) a) := fun dt =>
      ordAddG_df (ordMul_df (.par a) dt) (.par a)
    obtain ⟨t, ht, _⟩ := (mem_repl drep).mp hu
    exact (not_mem_empty t ht).elim
  · exact fun h => (not_mem_empty z h).elim

theorem ordMul_le {a b c : V} (ob : Ord b) (oc : Ord c) (hsub : b ⊆ c) :
    ordMul a b ⊆ ordMul a c := by
  intro z hz
  rw [ordMul_eq ob, mem_un] at hz
  rw [ordMul_eq oc, mem_un]
  have drep : T₁ (fun t => ordAddG (ordMul a t) a) := fun dt =>
    ordAddG_df (ordMul_df (.par a) dt) (.par a)
  obtain ⟨u, hu, hzu⟩ := hz
  obtain ⟨t, ht, rfl⟩ := (mem_repl drep).mp hu
  exact ⟨_, (mem_repl drep).mpr ⟨t, hsub t ht, rfl⟩, hzu⟩

theorem ordMul_succ {a y : V} (oa : Ord a) (oy : Ord y) :
    ordMul a (succ y) = ordAdd (ordMul a y) a := by
  have drep : T₁ (fun t => ordAddG (ordMul a t) a) := fun dt =>
    ordAddG_df (ordMul_df (.par a) dt) (.par a)
  apply ext; intro z
  rw [ordMul_eq oy.succ, mem_un]
  constructor
  · rintro ⟨u, hu, hzu⟩
    obtain ⟨t, ht, rfl⟩ := (mem_repl drep).mp hu
    rw [ordAddG_of_ord (ord_ordMul oa (oy.succ.mem ht)) oa] at hzu
    rcases mem_succ.mp ht with hty | rfl
    · have hsub1 : ordMul a t ⊆ ordMul a y := ordMul_le (oy.mem hty) oy (oy.mem_subset hty)
      have hsub2 : ordAdd (ordMul a t) a ⊆ ordAdd (ordMul a y) a :=
        ordAdd_le_left_arg (ord_ordMul oa (oy.mem hty)) (ord_ordMul oa oy) oa hsub1
      exact hsub2 z hzu
    · exact hzu
  · intro hz
    refine ⟨ordAddG (ordMul a y) a, (mem_repl drep).mpr ⟨y, self_mem_succ y, rfl⟩, ?_⟩
    rwa [ordAddG_of_ord (ord_ordMul oa oy) oa]

theorem ordAdd_zero_left {a : V} (oa : Ord a) : ordAdd ∅ a = a := by
  refine oa.succ.induction (fun w => ordAdd ∅ w = w) (by definable) ?_ a (self_mem_succ a)
  intro w hw ih
  have ow := oa.succ.mem hw
  apply ext; intro p
  have d1 : T₁ (fun (y : V) => succ (ordAdd (∅ : V) y)) := by definable
  rw [ordAdd_eq ow, mem_bin, mem_un]
  constructor
  · rintro (hp | ⟨v, hv, hpv⟩)
    · exact (not_mem_empty p hp).elim
    · obtain ⟨t, ht, rfl⟩ := (mem_repl d1).mp hv
      rw [ih t ht] at hpv
      rcases mem_succ.mp hpv with h | rfl
      · exact ow.mem_trans ht h
      · exact ht
  · intro hp
    exact .inr ⟨succ (ordAdd ∅ p), (mem_repl d1).mpr ⟨p, hp, rfl⟩,
      by rw [ih p hp]; exact self_mem_succ p⟩

theorem ordMul_one {a : V} (oa : Ord a) : ordMul a (succ ∅) = a := by
  rw [ordMul_succ oa ord_empty, ordMul_zero, ordAdd_zero_left oa]

theorem ordMul_strict_mono {a b c : V} (oa : Ord a) (h0a : (∅ : V) ∈ a)
    (ob : Ord b) (oc : Ord c) (hbc : b ∈ c) :
    ordMul a b ∈ ordMul a c := by
  have h1 : ordMul a b ∈ ordAdd (ordMul a b) a := by
    have h := ordAdd_strict_mono (a := ordMul a b) oa h0a
    rwa [ordAdd_zero] at h
  have h2 : ordAdd (ordMul a b) a = ordMul a (succ b) := (ordMul_succ oa ob).symm
  have hsub : succ b ⊆ c := fun u hu => by
    rcases mem_succ.mp hu with h | rfl
    · exact oc.mem_trans hbc h
    · exact hbc
  exact ordMul_le ob.succ oc hsub _ (h2 ▸ h1)

theorem ordAdd_mul_ge_left {a b : V} (oa : Ord a) (ob : Ord b) (h0b : (∅ : V) ∈ b) :
    a ⊆ ordMul a b := by
  have h1 : succ (∅ : V) ⊆ b := fun u hu => by
    rcases mem_succ.mp hu with h | rfl
    · exact ob.mem_trans h0b h
    · exact h0b
  have h2 := ordMul_le (a := a) ord_empty.succ ob h1
  rwa [ordMul_one oa] at h2

theorem ordMul_range {a b w : V} (oa : Ord a) (ob : Ord b) (hw : w ∈ ordMul a b) :
    ∃ y x, y ∈ b ∧ x ∈ a ∧ w = ordAdd (ordMul a y) x := by
  have dp : D₁ (fun t => ∀ p, p ∈ ordMul a t → ∃ y x, y ∈ t ∧ x ∈ a ∧ p = ordAdd (ordMul a y) x) := by
    intro Γ t dt
    exact .all (.imp (.mem .last (ordMul_df (.par a) dt.old))
      (.ex (.ex (.and (.mem DT.last.old dt.old.old.old)
        (.and (.mem .last (.par a))
          (.eq DT.last.old.old (ordAdd_df (ordMul_df (.par a) DT.last.old) .last)))))))
  refine ob.succ.induction
    (fun t => ∀ p, p ∈ ordMul a t → ∃ y x, y ∈ t ∧ x ∈ a ∧ p = ordAdd (ordMul a y) x)
    dp ?_ b (self_mem_succ b) w hw
  intro t ht ih p hp
  have ot := ob.succ.mem ht
  rw [ordMul_eq ot, mem_un] at hp
  have drep : T₁ (fun r => ordAddG (ordMul a r) a) := fun dr =>
    ordAddG_df (ordMul_df (.par a) dr) (.par a)
  obtain ⟨u, hu, hpu⟩ := hp
  obtain ⟨y, hy, rfl⟩ := (mem_repl drep).mp hu
  rw [ordAddG_of_ord (ord_ordMul oa (ot.mem hy)) oa] at hpu
  rcases ordAdd_range oa hpu with hlo | ⟨x, hx, heq⟩
  · obtain ⟨y', x', hy', hx', hpeq⟩ := ih y hy p hlo
    exact ⟨y', x', ot.mem_trans hy hy', hx', hpeq⟩
  · exact ⟨y, x, hy, hx, heq⟩

theorem ordMul_mem_closedLimit {ζ a b : V} (cζ : ClosedLimit ζ)
    (oa : Ord a) (ob : Ord b) (ha : a ∈ ζ) (hb : b ∈ ζ) :
    ordMul a b ∈ ζ := by
  let S := repl b (fun y => repl a (fun x => op y x))
  let P := un S
  have dOP : ∀ y : V, T₁ (fun (x : V) => op y x) := fun _ => by definable
  have dS : T₁ (fun y => repl a (fun x => op y x)) := fun dy =>
    repl_df (.par a) (op_df dy.old .last)
  have hPM : P ∈ vRank ζ := by
    have hsub : P ⊆ pow (pow (bin b a)) := by
      intro z hz
      obtain ⟨T, hT, hzT⟩ := mem_un.mp hz
      obtain ⟨y, hy, rfl⟩ := (mem_repl dS).mp hT
      obtain ⟨x, hx, rfl⟩ := (mem_repl (dOP y)).mp hzT
      exact op_mem_pow (mem_bin.mpr (.inl hy)) (mem_bin.mpr (.inr hx))
    exact cζ.sub_mem (cζ.pow_mem (cζ.pow_mem
      (cζ.bin_mem (ord_mem_vRank cζ.ord hb) (ord_mem_vRank cζ.ord ha)))) hsub
  let fVal : V → V := fun z => ordAdd (ordMul a (pairFst z)) (pairSnd z)
  have dfVal : T₁ fVal := fun dz =>
    ordAdd_df (ordMul_df (.par a) (pairFst_df dz)) (pairSnd_df dz)
  let g := graph P fVal
  have hg_fun : IsFun g P (ordMul a b) := by
    refine isFun_graph dfVal fun z hz => ?_
    obtain ⟨T, hT, hzT⟩ := mem_un.mp hz
    obtain ⟨y, hy, rfl⟩ := (mem_repl dS).mp hT
    obtain ⟨x, hx, rfl⟩ := (mem_repl (dOP y)).mp hzT
    unfold fVal; rw [pairFst_op, pairSnd_op]
    have h1 : ordAdd (ordMul a y) x ∈ ordAdd (ordMul a y) a := ordAdd_strict_mono oa hx
    rw [← ordMul_succ oa (ob.mem hy)] at h1
    have hsub : succ y ⊆ b := fun u hu => by
      rcases mem_succ.mp hu with h | rfl
      · exact ob.mem_trans hy h
      · exact hy
    exact ordMul_le (ob.mem hy).succ ob hsub _ h1
  have honto : Onto g P (ordMul a b) := by
    refine ⟨hg_fun, fun w hw => ?_⟩
    obtain ⟨y, x, hy, hx, rfl⟩ := ordMul_range oa ob hw
    have hzP : op y x ∈ P := mem_un.mpr ⟨_, (mem_repl dS).mpr ⟨y, hy, rfl⟩,
      (mem_repl (dOP y)).mpr ⟨x, hx, rfl⟩⟩
    exact ⟨op y x, hzP, by rw [app_graph dfVal hzP]; unfold fVal; rw [pairFst_op, pairSnd_op]⟩
  have hbound : ordMul a b ⊆ Height.bound P := Height.onto_bound (fun _ u => u) (ord_ordMul oa ob) honto
  exact cζ.ord.subset_mem (ord_ordMul oa ob) (cζ.bound_closed P hPM) hbound

/-! ### 3c. `ordMulG`, `MT.ordMulG_mt`, `Elementary.ordMul_map`, and `IsMulClosed` -/

theorem MT.ordMulStep_mt {ζ : V} (cζ : ClosedLimit ζ) {Γ : Ctx V} {a x g : Γ.I → V}
    (da : MT (vRank ζ) Γ a) (dx : MT (vRank ζ) Γ x) (dg : MT (vRank ζ) Γ g) :
    MT (vRank ζ) Γ (fun i => ordMulStep (a i) (x i) (g i)) := by
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ.more (fun j =>
      ∀ z, z ∈ vRank ζ → (z ∈ j.2 ↔ ∃ y, y ∈ x j.1 ∧ z ∈ ordAddG (app (g j.1) y) (a j.1))) :=
    MP.all (p := fun (j : Γ.more.I) z =>
        z ∈ j.2 ↔ ∃ y, y ∈ x j.1 ∧ z ∈ ordAddG (app (g j.1) y) (a j.1))
      (.iff (.mem .last MT.last.old)
        (MP.bex hM dx.old.old
          (.mem MT.last.old (MT.ordAddG_mt cζ (MT.app_mt cζ dg.old.old.old .last) da.old.old.old))))
  refine MT.unique (p := fun i w =>
      ∀ z, z ∈ vRank ζ → (z ∈ w ↔ ∃ y, y ∈ x i ∧ z ∈ ordAddG (app (g i) y) (a i))) dP ?_
  intro i hi
  have haM := da.inM hi
  have hxM := dx.inM hi
  have hgM := dg.inM hi
  have drep : T₁ (fun y => ordAddG (app (g i) y) (a i)) := fun dy =>
    ordAddG_df (app_df (.par (g i)) dy) (.par (a i))
  have hvalM : ordMulStep (a i) (x i) (g i) ∈ vRank ζ := by
    let B := fun y => ordAddG (app (g i) y) (a i)
    have hmem : ∀ y, y ∈ x i → B y ∈ vRank ζ := fun y hy => by
      have hyM := hM _ hxM _ hy
      have hgyM : app (g i) y ∈ vRank ζ := by
        by_cases hex : ∃ v, ∀ t, op y t ∈ g i ↔ t = v
        · have heq : app (g i) y = Classical.choose hex := by unfold app desc; rw [dif_pos hex]
          have hop : op y (app (g i) y) ∈ g i := by
            rw [heq]; exact (Classical.choose_spec hex _).mpr rfl
          exact (op_parts hM (hM _ hgM _ hop)).2
        · have h0 : app (g i) y = ∅ := by unfold app desc; rw [dif_neg hex]
          rw [h0]; exact cζ.empty_mem
      by_cases hab : Ord (app (g i) y) ∧ Ord (a i)
      · unfold B; rw [ordAddG_of_ord hab.1 hab.2]
        exact ord_mem_vRank cζ.ord (ordAdd_mem_closedLimit cζ hab.1 hab.2
          ((cζ.ord_mem_iff hab.1).mp hgyM) ((cζ.ord_mem_iff hab.2).mp haM))
      · unfold B ordAddG ordAddRecG; rw [ifSet_neg hab]
        have h0 : app (∅ : V) (a i) = ∅ := by
          unfold app desc; rw [dif_neg (by rintro ⟨v, hv⟩; exact not_mem_empty _ ((hv v).mpr rfl))]
        rw [h0]; exact cζ.empty_mem
    have hordAdd_mono_left : ∀ {α₁ α₂ β : V}, Ord α₁ → Ord α₂ → Ord β → α₁ ⊆ α₂ →
        ordAdd α₁ β ⊆ ordAdd α₂ β := by
      intro α₁ α₂ β o1 o2 oβ hsub
      refine oβ.succ.induction (fun w => ordAdd α₁ w ⊆ ordAdd α₂ w)
        (fun dw => .all (.imp (.mem .last (ordAdd_df (.par α₁) dw.old))
          (.mem .last (ordAdd_df (.par α₂) dw.old)))) ?_ β (self_mem_succ β)
      intro w hw ih z hz
      have ow := oβ.succ.mem hw
      have dA1 : T₁ (fun (t : V) => succ (ordAdd α₁ t)) := by definable
      have dA2 : T₁ (fun (t : V) => succ (ordAdd α₂ t)) := by definable
      rw [ordAdd_eq ow, mem_bin, mem_un] at hz ⊢
      rcases hz with hza | ⟨u, hu, hzu⟩
      · exact .inl (hsub z hza)
      · obtain ⟨t, ht, rfl⟩ := (mem_repl dA1).mp hu
        refine .inr ⟨succ (ordAdd α₂ t), (mem_repl dA2).mpr ⟨t, ht, rfl⟩, ?_⟩
        rcases mem_succ.mp hzu with hlt | rfl
        · exact mem_succ.mpr (.inl (ih t ht _ hlt))
        · rcases ((ord_ordAdd o1 (ow.mem ht)).subset_iff (ord_ordAdd o2 (ow.mem ht))).mp (ih t ht) with h | h
          · exact mem_succ.mpr (.inl h)
          · rw [h]; exact self_mem_succ _
    let U := un (un (g i))
    have hUM : U ∈ vRank ζ := cζ.un_mem (cζ.un_mem hgM)
    let U' := un U
    have hU'M : U' ∈ vRank ζ := cζ.un_mem hUM
    let γ := Height.bound U'
    have hγζ : γ ∈ ζ := cζ.bound_closed U' hU'M
    have oγ : Ord γ := Height.ord_bound U'
    have hsub_empty : ∀ (w : V), w ∈ (∅ : V) → w ∈ vRank ζ := fun w hw => (not_mem_empty w hw).elim
    by_cases haO : Ord (a i)
    · have haζ : a i ∈ ζ := (cζ.ord_mem_iff haO).mp haM
      have htopζ : ordAdd γ (a i) ∈ ζ := ordAdd_mem_closedLimit cζ oγ haO hγζ haζ
      have hsub : ordMulStep (a i) (x i) (g i) ⊆ ordAdd γ (a i) := by
        intro z hz; unfold ordMulStep at hz
        obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
        obtain ⟨y, _, rfl⟩ := (mem_repl drep).mp hu
        by_cases hgyO : Ord (app (g i) y)
        · rw [ordAddG_of_ord hgyO haO] at hzu
          have hgy_sub : app (g i) y ⊆ γ := by
            by_cases hex : ∃ v, ∀ t, op y t ∈ g i ↔ t = v
            · have heq : app (g i) y = Classical.choose hex := by unfold app desc; rw [dif_pos hex]
              have hop : op y (app (g i) y) ∈ g i := by
                rw [heq]; exact (Classical.choose_spec hex _).mpr rfl
              have hmemU : app (g i) y ∈ U :=
                mem_un.mpr ⟨up y (app (g i) y), mem_un.mpr ⟨op y (app (g i) y), hop, mem_up.mpr (.inr rfl)⟩,
                  mem_up.mpr (.inr rfl)⟩
              have hsubU' : app (g i) y ⊆ U' := fun w hw => mem_un.mpr ⟨_, hmemU, hw⟩
              have honto_id : Onto (graph (app (g i) y) (fun w => w)) (app (g i) y) (app (g i) y) :=
                ⟨isFun_graph (fun dw => dw) (fun _ hw => hw), fun w hw => ⟨w, hw, by rw [app_graph (fun dw => dw) hw]⟩⟩
              exact Height.onto_bound hsubU' hgyO honto_id
            · have h0 : app (g i) y = ∅ := by unfold app desc; rw [dif_neg hex]
              rw [h0]; exact fun _ w => (not_mem_empty _ w).elim
          exact hordAdd_mono_left hgyO oγ haO hgy_sub z hzu
        · have hab : ¬ (Ord (app (g i) y) ∧ Ord (a i)) := fun h => hgyO h.1
          unfold ordAddG ordAddRecG at hzu; rw [ifSet_neg hab] at hzu
          have h0 : app (∅ : V) (a i) = ∅ := by
            unfold app desc; rw [dif_neg (by rintro ⟨v, hv⟩; exact not_mem_empty _ ((hv v).mpr rfl))]
          rw [h0] at hzu; exact (not_mem_empty z hzu).elim
      exact cζ.sub_mem (ord_mem_vRank cζ.ord htopζ) hsub
    · have hsub : ordMulStep (a i) (x i) (g i) ⊆ (∅ : V) := by
        intro z hz; unfold ordMulStep at hz
        obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
        obtain ⟨y, _, rfl⟩ := (mem_repl drep).mp hu
        have hab : ¬ (Ord (app (g i) y) ∧ Ord (a i)) := fun h => haO h.2
        unfold ordAddG ordAddRecG at hzu; rw [ifSet_neg hab] at hzu
        have h0 : app (∅ : V) (a i) = ∅ := by
          unfold app desc; rw [dif_neg (by rintro ⟨v, hv⟩; exact not_mem_empty _ ((hv v).mpr rfl))]
        rw [h0] at hzu; exact hzu
      exact cζ.sub_mem cζ.empty_mem hsub
  have hspec : ∀ z, z ∈ ordMulStep (a i) (x i) (g i) ↔
      ∃ y, y ∈ x i ∧ z ∈ ordAddG (app (g i) y) (a i) := by
    intro z; unfold ordMulStep; rw [mem_un]
    constructor
    · rintro ⟨u, hu, hzu⟩
      obtain ⟨y, hy, rfl⟩ := (mem_repl drep).mp hu
      exact ⟨y, hy, hzu⟩
    · rintro ⟨y, hy, hzy⟩
      exact ⟨ordAddG (app (g i) y) (a i), (mem_repl drep).mpr ⟨y, hy, rfl⟩, hzy⟩
  refine ⟨hvalM, fun w hwM => ?_⟩
  constructor
  · intro hw
    apply ext; intro z
    exact ⟨fun hz => (hspec z).mpr ((hw z (hM _ hwM _ hz)).mp hz),
           fun hz => (hw z (hM _ hvalM _ hz)).mpr ((hspec z).mp hz)⟩
  · rintro rfl; exact fun z _ => hspec z

theorem ordMulRec_mem_vRank {ζ a b : V} (cζ : ClosedLimit ζ)
    (oa : Ord a) (ob : Ord b) (ha : a ∈ ζ) (hb : b ∈ ζ) :
    recGraph (succ b) (fun u v => u ∈ v) (ordMulStep a) ∈ vRank ζ := by
  have hab : ordMul a b ∈ ζ := ordMul_mem_closedLimit cζ oa ob ha hb
  have ds : T₂ (ordMulStep a) := fun dx dg => ordMulStep_df (.par a) dx dg
  have d := @defRecVal V _ (fun u v => u ∈ v) (ordMulStep a) (succ b) (by definable) ds
  have hfun : IsFun (recGraph (succ b) (fun u v => u ∈ v) (ordMulStep a))
      (succ b) (succ (ordMul a b)) := by
    refine ⟨?_, fun y hy => ?_⟩
    · apply ext; intro z; unfold recGraph
      rw [mem_graph d, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph d hx]
    · have hy_eq : app (recGraph (succ b) (fun u v => u ∈ v) (ordMulStep a)) y = ordMul a y := by
        unfold ordMul
        exact ordMul_rec_agree ob.succ (ob.succ.mem hy).succ hy (self_mem_succ y)
      rw [hy_eq]
      rcases mem_succ.mp hy with hlt | rfl
      · rcases ((ord_ordMul oa (ob.mem hlt)).subset_iff (ord_ordMul oa ob)).mp
            (ordMul_le (ob.mem hlt) ob (ob.mem_subset hlt)) with h1 | h2
        · exact mem_succ.mpr (.inl h1)
        · rw [h2]; exact self_mem_succ _
      · exact self_mem_succ _
  exact trans_vRank cζ.ord _
    (cζ.funcs_mem (cζ.succ_mem (ord_mem_vRank cζ.ord hb))
      (cζ.succ_mem (ord_mem_vRank cζ.ord hab))) _
    (mem_funcs.mpr hfun)

def ordMulRecG (a b : V) : V :=
  ifSet (Ord a ∧ Ord b) (recGraph (succ b) (fun u v => u ∈ v) (ordMulStep a)) ∅

theorem MT.ordMulRecG_mt {ζ : V} (cζ : ClosedLimit ζ) : MT2 (vRank ζ) (ordMulRecG (V := V)) := by
  intro Γ a b da db
  have dP : MP (vRank ζ) Γ.more (fun j =>
      ((Ord (a j.1) ∧ Ord (b j.1)) ∧
        IsRecGraph (vRank ζ) (succ (b j.1)) (ordMulStep (a j.1)) j.2) ∨
      (¬ (Ord (a j.1) ∧ Ord (b j.1)) ∧ j.2 = ∅)) :=
    .or (.and (.and (MP.Ord_mp cζ da.old) (MP.Ord_mp cζ db.old))
          (MT.isRecGraph_mp cζ (MT.succ_mt cζ db.old) .last
            (MT.ordMulStep_mt cζ da.old.old .last MT.last.old)))
      (.and (.neg (.and (MP.Ord_mp cζ da.old) (MP.Ord_mp cζ db.old)))
        (.eq .last (MT.empty_mt cζ)))
  refine MT.unique (p := fun i g =>
      ((Ord (a i) ∧ Ord (b i)) ∧
        IsRecGraph (vRank ζ) (succ (b i)) (ordMulStep (a i)) g) ∨
      (¬ (Ord (a i) ∧ Ord (b i)) ∧ g = ∅)) dP ?_
  intro i hi
  have haM := da.inM hi
  have hbM := db.inM hi
  by_cases hab : Ord (a i) ∧ Ord (b i)
  · unfold ordMulRecG; rw [ifSet_pos hab]
    have haζ := (cζ.ord_mem_iff hab.1).mp haM
    have hbζ := (cζ.ord_mem_iff hab.2).mp hbM
    have hrecM := ordMulRec_mem_vRank cζ hab.1 hab.2 haζ hbζ
    have ds : T₂ (ordMulStep (a i)) := fun dx dg => ordMulStep_df (.par (a i)) dx dg
    refine ⟨hrecM, fun g hgM => ?_⟩
    constructor
    · rintro (⟨_, hrg⟩ | ⟨hno, _⟩)
      · exact (isRecGraph_iff_eq cζ (by definable) ds (mem_wfOn (succ (b i)))
          (ordMulStep_local hab.2.succ) hrecM hgM).mp hrg
      · exact (hno hab).elim
    · rintro rfl
      exact .inl ⟨hab, (isRecGraph_iff_eq cζ (by definable) ds (mem_wfOn (succ (b i)))
        (ordMulStep_local hab.2.succ) hrecM hrecM).mpr rfl⟩
  · unfold ordMulRecG; rw [ifSet_neg hab]
    refine ⟨cζ.empty_mem, fun g _ => ?_⟩
    constructor
    · rintro (⟨ho, _⟩ | ⟨_, rfl⟩)
      · exact (hab ho).elim
      · rfl
    · rintro rfl; exact .inr ⟨hab, rfl⟩

def ordMulG (a b : V) : V := app (ordMulRecG a b) b

theorem ordMulG_of_ord {a b : V} (oa : Ord a) (ob : Ord b) : ordMulG a b = ordMul a b := by
  unfold ordMulG ordMulRecG ordMul; rw [ifSet_pos ⟨oa, ob⟩]

theorem MT.ordMulG_mt {ζ : V} (cζ : ClosedLimit ζ) : MT2 (vRank ζ) (ordMulG (V := V)) := fun da db =>
  MT.app_mt cζ (MT.ordMulRecG_mt cζ da db) db

theorem Elementary.ordMul_map {ζ q a b : V} (cζ : ClosedLimit ζ)
    (eq : Elementary (vRank ζ) q) (oa : Ord a) (ob : Ord b)
    (ha : a ∈ vRank ζ) (hb : b ∈ vRank ζ) :
    app q (ordMul a b) = ordMul (app q a) (app q b) := by
  have oqa : Ord (app q a) := (eq.preserves_MP1 (MP.Ord_mp cζ) ha).mp oa
  have oqb : Ord (app q b) := (eq.preserves_MP1 (MP.Ord_mp cζ) hb).mp ob
  rw [← ordMulG_of_ord oa ob, ← ordMulG_of_ord oqa oqb]
  exact eq.preserves_MT2 (MT.ordMulG_mt cζ) ha hb

/-- Multiplicative (and additive) closure of a nonzero limit ordinal, formulated using
`ordAddG` and `ordMulG` for direct `MP1 (vRank ζ)` preservation. -/
def IsMulClosed (N : V) : Prop :=
  IsAddClosed N ∧ (∀ x, x ∈ N → ∀ y, y ∈ N → ordMulG x y ∈ N)

theorem ClosedLimit.isMulClosed {M : V} (cM : ClosedLimit M) : IsMulClosed M := by
  refine ⟨cM.isAddClosed, fun x hx y hy => ?_⟩
  rw [ordMulG_of_ord (cM.ord.mem hx) (cM.ord.mem hy)]
  exact ordMul_mem_closedLimit cM (cM.ord.mem hx) (cM.ord.mem hy) hx hy

theorem IsMulClosed_mp {ζ : V} (cζ : ClosedLimit ζ) : MP1 (vRank ζ) (IsMulClosed (V := V)) := by
  intro Γ N dN
  unfold IsMulClosed
  have hM := trans_vRank cζ.ord
  exact .and (IsAddClosed_mp cζ dN)
    (MP.ball hM dN (MP.ball hM dN.old
      (.mem (MT.ordMulG_mt cζ MT.last.old .last) dN.old.old)))

/-! ### 3d. Double-`IsMulClosed` Gap-Scaled Encoding (`coarseCantorBlock`) -/

/-- Gap-scaled single-ordinal encoding `M₁ · (k + 1) + M₀ · (β k + 1)`. -/
def coarseCantorBlock (M₁ M₀ : V) (β : V → V) (k : V) : V :=
  ordAdd (app (muBlock M₁) k) (ordMul M₀ (succ (β k)))

theorem coarseCantorBlock_df {M₁ M₀ : V} {β : V → V} (dβ : T₁ β) :
    T₁ (coarseCantorBlock M₁ M₀ β) := by
  intro Γ k dk; unfold coarseCantorBlock
  exact ordAdd_df (app_df (.par (muBlock M₁)) dk)
    (ordMul_df (.par M₀) (succ_df (dβ dk)))

def coarseCantorSet (M₁ M₀ : V) (β : V → V) : V :=
  repl (omega V) (coarseCantorBlock M₁ M₀ β)

theorem mem_coarseCantorSet_iff {M₁ M₀ : V} {β : V → V} (dβ : T₁ β) {y : V} :
    y ∈ coarseCantorSet M₁ M₀ β ↔ ∃ k, k ∈ omega V ∧ coarseCantorBlock M₁ M₀ β k = y :=
  (mem_repl (coarseCantorBlock_df dβ)).trans (exists_congr fun _ => and_congr_right fun _ => eq_comm)

theorem coarseCantorBlock_ord {M₁ M₀ : V} {β : V → V}
    (cM₁ : ClosedLimit M₁) (cM₀ : ClosedLimit M₀)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    {k : V} (hk : k ∈ omega V) : Ord (coarseCantorBlock M₁ M₀ β k) := by
  have h0₁ : (∅ : V) ∈ M₁ := cM₁.ord.mem_trans cM₁.omega_mem empty_mem_omega
  obtain ⟨hB_ord, _, _, _⟩ := muBlock_props cM₁.ord h0₁ cM₁.limit
  exact ord_ordAdd (hB_ord k hk) (ord_ordMul cM₀.ord (hβ_ord k hk).succ)

theorem coarseCantorBlock_strict_mono {M₁ M₀ : V} {β : V → V}
    (cM₁ : ClosedLimit M₁) (cM₀ : ClosedLimit M₀) (hM₀₁ : M₀ ∈ M₁)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    (hβ_M₀ : ∀ k, k ∈ omega V → β k ∈ M₀)
    {k m : V} (hk : k ∈ omega V) (hm : m ∈ omega V) (hkm : k ∈ m) :
    coarseCantorBlock M₁ M₀ β k ∈ coarseCantorBlock M₁ M₀ β m := by
  have h0₁ : (∅ : V) ∈ M₁ := cM₁.ord.mem_trans cM₁.omega_mem empty_mem_omega
  obtain ⟨_, _, _, hB_le⟩ := muBlock_props cM₁.ord h0₁ cM₁.limit
  have hmul_in_M₁ : ordMul M₀ (succ (β k)) ∈ M₁ :=
    ordMul_mem_closedLimit cM₁ cM₀.ord (hβ_ord k hk).succ hM₀₁
      (cM₁.limit _ (cM₁.ord.mem_trans hM₀₁ (hβ_M₀ k hk)))
  have h1 : coarseCantorBlock M₁ M₀ β k ∈ app (muBlock M₁) (succ k) :=
    ordAdd_muBlock_lt_next cM₁.ord h0₁ cM₁.limit hk hmul_in_M₁
  have hsk_le : succ k = m ∨ succ k ∈ m := by
    have hsub : succ k ⊆ m := fun u hu => by
      rcases mem_succ.mp hu with h | rfl
      · exact (ord_of_mem_omega hm).mem_trans hkm h
      · exact hkm
    rcases ((ord_of_mem_omega hk).succ.subset_iff (ord_of_mem_omega hm)).mp hsub with h | h
    · exact .inr h
    · exact .inl h
  have h2 : coarseCantorBlock M₁ M₀ β k ∈ app (muBlock M₁) m :=
    hB_le (succ k) m (succ_mem_omega hk) hm hsk_le _ h1
  exact ordAdd_le_left (ord_ordMul cM₀.ord (hβ_ord m hm).succ) _ h2

theorem coarseCantorSet_countable {M₁ M₀ : V} {β : V → V} (dβ : T₁ β)
    (cM₁ : ClosedLimit M₁) (cM₀ : ClosedLimit M₀) (hM₀₁ : M₀ ∈ M₁)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    (hβ_M₀ : ∀ k, k ∈ omega V → β k ∈ M₀) :
    IsCountableOrdSet (coarseCantorSet M₁ M₀ β) := by
  have df : T₁ (coarseCantorBlock M₁ M₀ β) := coarseCantorBlock_df dβ
  let f := graph (omega V) (coarseCantorBlock M₁ M₀ β)
  refine ⟨fun y hy => ?_, f, ?_, fun k m hk hm heq => ?_, fun y hy => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (mem_coarseCantorSet_iff dβ).mp hy
    exact coarseCantorBlock_ord cM₁ cM₀ hβ_ord hk
  · exact isFun_graph df fun k hk => (mem_coarseCantorSet_iff dβ).mpr ⟨k, hk, rfl⟩
  · rw [app_graph df hk, app_graph df hm] at heq
    rcases (ord_of_mem_omega hk).trichotomy (ord_of_mem_omega hm) with hlt | heq' | hgt
    · have h := coarseCantorBlock_strict_mono cM₁ cM₀ hM₀₁ hβ_ord hβ_M₀ hk hm hlt
      rw [heq] at h; exact (mem_not_self _ h).elim
    · exact heq'
    · have h := coarseCantorBlock_strict_mono cM₁ cM₀ hM₀₁ hβ_ord hβ_M₀ hm hk hgt
      rw [heq] at h; exact (mem_not_self _ h).elim
  · obtain ⟨k, hk, rfl⟩ := (mem_coarseCantorSet_iff dβ).mp hy
    exact ⟨k, hk, app_graph df hk⟩

/-- **Double-`IsMulClosed` Single-Coarse-Hit Full Lock Theorem:**
If `a_m ⊆ q_n(a_k) < a_m + (Δ + 1)` with `succ Δ ∈ M₀ ∈ M₁ ∈ ζ` and `β k ∈ M₀` for all `k ∈ ω`,
then simultaneously `q_n(M₁) = M₁`, `m = k`, `q_n(M₀) = M₀`, and `q_n(β k) = β k`! -/
theorem coarseCantorBlock_single_coarse_hit_pins {ζ qn M₁ M₀ Δ k m : V} {β : V → V}
    (cζ : ClosedLimit ζ) (cM₁ : ClosedLimit M₁) (cM₀ : ClosedLimit M₀)
    (oΔ : Ord Δ) (hsΔM₀ : succ Δ ∈ M₀) (hM₀₁ : M₀ ∈ M₁) (hM₁ζ : M₁ ∈ ζ)
    (hβ_ord : ∀ n, n ∈ omega V → Ord (β n))
    (hβ_M₀ : ∀ n, n ∈ omega V → β n ∈ M₀)
    (eqn : Elementary (vRank ζ) qn)
    (hk : k ∈ omega V) (hm : m ∈ omega V)
    (hlo : coarseCantorBlock M₁ M₀ β m ⊆ app qn (coarseCantorBlock M₁ M₀ β k))
    (hhi : app qn (coarseCantorBlock M₁ M₀ β k) ∈ ordAdd (coarseCantorBlock M₁ M₀ β m) (succ Δ)) :
    app qn M₁ = M₁ ∧ m = k ∧ app qn M₀ = M₀ ∧ app qn (β k) = β k := by
  have oM₁ : Ord M₁ := cM₁.ord
  have oM₀ : Ord M₀ := cM₀.ord
  have h0₁ : (∅ : V) ∈ M₁ := cM₁.ord.mem_trans cM₁.omega_mem empty_mem_omega
  have h0₀ : (∅ : V) ∈ M₀ := cM₀.ord.mem_trans cM₀.omega_mem empty_mem_omega
  have hM₁_v : M₁ ∈ vRank ζ := ord_mem_vRank cζ.ord hM₁ζ
  have hM₀ζ : M₀ ∈ ζ := cζ.ord.mem_trans hM₁ζ hM₀₁
  have hM₀_v : M₀ ∈ vRank ζ := ord_mem_vRank cζ.ord hM₀ζ
  have oqM₁ : Ord (app qn M₁) := (eqn.preserves_MP1 (MP.Ord_mp cζ) hM₁_v).mp oM₁
  have oqM₀ : Ord (app qn M₀) := (eqn.preserves_MP1 (MP.Ord_mp cζ) hM₀_v).mp oM₀
  have hMCqM₁ : IsMulClosed (app qn M₁) :=
    (eqn.preserves_MP1 (IsMulClosed_mp cζ) hM₁_v).mp cM₁.isMulClosed
  have hMCqM₀ : IsMulClosed (app qn M₀) :=
    (eqn.preserves_MP1 (IsMulClosed_mp cζ) hM₀_v).mp cM₀.isMulClosed
  obtain ⟨hB_ord, _, _, hB_le⟩ := muBlock_props oM₁ h0₁ cM₁.limit
  have hB_in_ζ : ∀ n, n ∈ omega V → app (muBlock M₁) n ∈ ζ := by
    refine omega_induction (fun n => app (muBlock M₁) n ∈ ζ) (by definable) ?_ ?_
    · rw [muBlock_zero]; exact hM₁ζ
    · intro n hn ih; rw [muBlock_succ hn]
      exact ordAdd_mem_closedLimit cζ (hB_ord n hn) oM₁ ih hM₁ζ
  have hq_block : ∀ n, n ∈ omega V → app qn (app (muBlock M₁) n) = app (muBlock (app qn M₁)) n := by
    refine omega_induction
      (fun n => app qn (app (muBlock M₁) n) = app (muBlock (app qn M₁)) n) (by definable) ?_ ?_
    · rw [muBlock_zero, muBlock_zero]
    · intro n hn ih
      rw [muBlock_succ hn, muBlock_succ hn,
        eqn.ordAdd_map cζ (hB_ord n hn) oM₁ (ord_mem_vRank cζ.ord (hB_in_ζ n hn)) hM₁_v, ih]
  have hsβk_M₀ : succ (β k) ∈ M₀ := cM₀.limit _ (hβ_M₀ k hk)
  have hsβm_M₀ : succ (β m) ∈ M₀ := cM₀.limit _ (hβ_M₀ m hm)
  have hsβk_v : succ (β k) ∈ vRank ζ := ord_mem_vRank cζ.ord (cζ.ord.mem_trans hM₀ζ hsβk_M₀)
  have hsβk_map : app qn (succ (β k)) = succ (app qn (β k)) :=
    eqn.preserves_MT1 (MT.succ_mt cζ) (ord_mem_vRank cζ.ord (cζ.ord.mem_trans hM₀ζ (hβ_M₀ k hk)))
  have oqβk : Ord (app qn (β k)) :=
    (eqn.preserves_MP1 (MP.Ord_mp cζ) (ord_mem_vRank cζ.ord (cζ.ord.mem_trans hM₀ζ (hβ_M₀ k hk)))).mp
      (hβ_ord k hk)
  have hmulk_M₁ : ordMul M₀ (succ (β k)) ∈ M₁ :=
    ordMul_mem_closedLimit cM₁ oM₀ (hβ_ord k hk).succ hM₀₁ (oM₁.mem_trans hM₀₁ hsβk_M₀)
  have hmulm_M₁ : ordMul M₀ (succ (β m)) ∈ M₁ :=
    ordMul_mem_closedLimit cM₁ oM₀ (hβ_ord m hm).succ hM₀₁ (oM₁.mem_trans hM₀₁ hsβm_M₀)
  have hq_ak : app qn (coarseCantorBlock M₁ M₀ β k) =
      ordAdd (app (muBlock (app qn M₁)) k) (ordMul (app qn M₀) (succ (app qn (β k)))) := by
    unfold coarseCantorBlock
    rw [eqn.ordAdd_map cζ (hB_ord k hk) (ord_ordMul oM₀ (hβ_ord k hk).succ)
      (ord_mem_vRank cζ.ord (hB_in_ζ k hk))
      (ord_mem_vRank cζ.ord (cζ.ord.mem_trans hM₁ζ hmulk_M₁)),
      hq_block k hk,
      eqn.ordMul_map cζ oM₀ (hβ_ord k hk).succ hM₀_v hsβk_v,
      hsβk_map]
  -- Step 1: Pin `app qn M₁ = M₁`
  have hfixM₁ : app qn M₁ = M₁ := by
    rcases (oM₁.subset_iff oqM₁).mp (elem_ord_le_map cζ eqn hM₁ζ) with hlt | heq
    · have hBm_in : app (muBlock M₁) m ∈ app qn M₁ :=
        isAddClosed_muBlock_mem hMCqM₁.1 hlt m hm
      have hmulm_in : ordMul M₀ (succ (β m)) ∈ app qn M₁ := oqM₁.mem_trans hlt hmulm_M₁
      have ham_in : coarseCantorBlock M₁ M₀ β m ∈ app qn M₁ := by
        unfold coarseCantorBlock
        have h := hMCqM₁.1.2.2.2 _ hBm_in _ hmulm_in
        rwa [ordAddG_of_ord (hB_ord m hm) (ord_ordMul oM₀ (hβ_ord m hm).succ)] at h
      have hsΔ_in : succ Δ ∈ app qn M₁ := oqM₁.mem_trans hlt (oM₁.mem_trans hM₀₁ hsΔM₀)
      have htop_in : ordAdd (coarseCantorBlock M₁ M₀ β m) (succ Δ) ∈ app qn M₁ := by
        have h := hMCqM₁.1.2.2.2 _ ham_in _ hsΔ_in
        rwa [ordAddG_of_ord (coarseCantorBlock_ord cM₁ cM₀ hβ_ord hm) oΔ.succ] at h
      have hqM₁_le : app qn M₁ ⊆ app qn (coarseCantorBlock M₁ M₀ β k) := by
        intro w hw; rw [hq_ak]
        exact ordAdd_le_left (ord_ordMul oqM₀ oqβk.succ) _
          (muBlock_ge_base oqM₁ hMCqM₁.1.2.1 hMCqM₁.1.2.2.1 hk w hw)
      have oqak : Ord (app qn (coarseCantorBlock M₁ M₀ β k)) := by
        rw [hq_ak]
        have hBqk : Ord (app (muBlock (app qn M₁)) k) :=
          (muBlock_props oqM₁ hMCqM₁.1.2.1 hMCqM₁.1.2.2.1).1 k hk
        exact ord_ordAdd hBqk (ord_ordMul oqM₀ oqβk.succ)
      exact (mem_not_self _ (oqak.mem_trans (hqM₁_le _ htop_in) hhi)).elim
    · exact heq.symm
  -- Step 2: Pin `m = k`
  have hqM₀_M₁ : app qn M₀ ∈ M₁ := by
    have h1 := (eqn.mem_iff hM₀_v hM₁_v).mp hM₀₁
    rwa [hfixM₁] at h1
  have hqβk_qM₀ : app qn (β k) ∈ app qn M₀ :=
    (eqn.mem_iff (ord_mem_vRank cζ.ord (cζ.ord.mem_trans hM₀ζ (hβ_M₀ k hk))) hM₀_v).mp (hβ_M₀ k hk)
  have hqmulk_M₁ : ordMul (app qn M₀) (succ (app qn (β k))) ∈ M₁ :=
    ordMul_mem_closedLimit cM₁ oqM₀ oqβk.succ hqM₀_M₁
      (cM₁.limit _ (oM₁.mem_trans hqM₀_M₁ hqβk_qM₀))
  have hsΔ_M₁ : succ Δ ∈ M₁ := oM₁.mem_trans hM₀₁ hsΔM₀
  have hsum_m_M₁ : ordAdd (ordMul M₀ (succ (β m))) (succ Δ) ∈ M₁ :=
    ordAdd_mem_closedLimit cM₁ (ord_ordMul oM₀ (hβ_ord m hm).succ) oΔ.succ hmulm_M₁ hsΔ_M₁
  have hy_eq : app qn (coarseCantorBlock M₁ M₀ β k) =
      ordAdd (app (muBlock M₁) k) (ordMul (app qn M₀) (succ (app qn (β k)))) := by
    rw [hq_ak, hfixM₁]
  have htop_eq : ordAdd (coarseCantorBlock M₁ M₀ β m) (succ Δ) =
      ordAdd (app (muBlock M₁) m) (ordAdd (ordMul M₀ (succ (β m))) (succ Δ)) := by
    unfold coarseCantorBlock
    exact ordAdd_assoc (hB_ord m hm) (ord_ordMul oM₀ (hβ_ord m hm).succ) oΔ.succ
  have hmk : m = k := by
    rcases (ord_of_mem_omega hk).trichotomy (ord_of_mem_omega hm) with hkm | heq | hgt
    · have h1 : app qn (coarseCantorBlock M₁ M₀ β k) ∈ app (muBlock M₁) (succ k) := by
        rw [hy_eq]; exact ordAdd_muBlock_lt_next oM₁ h0₁ cM₁.limit hk hqmulk_M₁
      have hsk_le : succ k = m ∨ succ k ∈ m := by
        have hsub : succ k ⊆ m := fun u hu => by
          rcases mem_succ.mp hu with h | rfl
          · exact (ord_of_mem_omega hm).mem_trans hkm h
          · exact hkm
        rcases ((ord_of_mem_omega hk).succ.subset_iff (ord_of_mem_omega hm)).mp hsub with h | h
        · exact .inr h
        · exact .inl h
      have h2 := hB_le (succ k) m (succ_mem_omega hk) hm hsk_le _ h1
      have h3 : app qn (coarseCantorBlock M₁ M₀ β k) ∈ coarseCantorBlock M₁ M₀ β m :=
        ordAdd_le_left (ord_ordMul oM₀ (hβ_ord m hm).succ) _ h2
      exact (mem_not_self _ (hlo _ h3)).elim
    · exact heq.symm
    · have h1 : ordAdd (coarseCantorBlock M₁ M₀ β m) (succ Δ) ∈ app (muBlock M₁) (succ m) := by
        rw [htop_eq]; exact ordAdd_muBlock_lt_next oM₁ h0₁ cM₁.limit hm hsum_m_M₁
      have hsm_le : succ m = k ∨ succ m ∈ k := by
        have hsub : succ m ⊆ k := fun u hu => by
          rcases mem_succ.mp hu with h | rfl
          · exact (ord_of_mem_omega hk).mem_trans hgt h
          · exact hgt
        rcases ((ord_of_mem_omega hm).succ.subset_iff (ord_of_mem_omega hk)).mp hsub with h | h
        · exact .inr h
        · exact .inl h
      have h2 := hB_le (succ m) k (succ_mem_omega hm) hk hsm_le _ h1
      have h3 : ordAdd (coarseCantorBlock M₁ M₀ β m) (succ Δ) ∈ app qn (coarseCantorBlock M₁ M₀ β k) := by
        rw [hy_eq]; exact ordAdd_le_left (ord_ordMul oqM₀ oqβk.succ) _ h2
      have otop_m : Ord (ordAdd (coarseCantorBlock M₁ M₀ β m) (succ Δ)) :=
        ord_ordAdd (coarseCantorBlock_ord cM₁ cM₀ hβ_ord hm) oΔ.succ
      exact (mem_not_self _ (otop_m.mem_trans hhi h3)).elim
  -- Step 3: Cancel `app (muBlock M₁) k`
  rw [hmk] at hlo hhi htop_eq
  have hmul_hi : ordMul (app qn M₀) (succ (app qn (β k))) ∈
      ordAdd (ordMul M₀ (succ (β k))) (succ Δ) := by
    rw [hy_eq, htop_eq] at hhi
    exact ordAdd_mem_left_cancel (hB_ord k hk) (ord_ordMul oqM₀ oqβk.succ)
      (ord_ordAdd (ord_ordMul oM₀ (hβ_ord k hk).succ) oΔ.succ) hhi
  -- Step 4: Pin `app qn M₀ = M₀` (using `IsMulClosed (app qn M₀)`!)
  have hfixM₀ : app qn M₀ = M₀ := by
    rcases (oM₀.subset_iff oqM₀).mp (elem_ord_le_map cζ eqn hM₀ζ) with hlt | heq
    · have hsβk_in : succ (β k) ∈ app qn M₀ := oqM₀.mem_trans hlt hsβk_M₀
      have hmul_in : ordMul M₀ (succ (β k)) ∈ app qn M₀ := by
        have h := hMCqM₀.2 M₀ hlt (succ (β k)) hsβk_in
        rwa [ordMulG_of_ord oM₀ (hβ_ord k hk).succ] at h
      have hsΔ_in : succ Δ ∈ app qn M₀ := oqM₀.mem_trans hlt hsΔM₀
      have htop_in : ordAdd (ordMul M₀ (succ (β k))) (succ Δ) ∈ app qn M₀ := by
        have h := hMCqM₀.1.2.2.2 _ hmul_in _ hsΔ_in
        rwa [ordAddG_of_ord (ord_ordMul oM₀ (hβ_ord k hk).succ) oΔ.succ] at h
      have h0_s : (∅ : V) ∈ succ (app qn (β k)) := by
        rcases (ord_empty.subset_iff oqβk.succ).mp (fun _ u => (not_mem_empty _ u).elim) with h | h
        · exact h
        · exact (neEmpty_of_mem (self_mem_succ _) h.symm).elim
      have hqM₀_le : app qn M₀ ⊆ ordMul (app qn M₀) (succ (app qn (β k))) :=
        ordAdd_mul_ge_left oqM₀ oqβk.succ h0_s
      exact (mem_not_self _ ((ord_ordMul oqM₀ oqβk.succ).mem_trans (hqM₀_le _ htop_in) hmul_hi)).elim
    · exact heq.symm
  -- Step 5: Pin `app qn (β k) = β k`
  rw [hfixM₀] at hmul_hi
  have hβk_ζ : β k ∈ ζ := cζ.ord.mem_trans hM₀ζ (hβ_M₀ k hk)
  have hfixβk : app qn (β k) = β k := by
    rcases ((hβ_ord k hk).subset_iff oqβk).mp (elem_ord_le_map cζ eqn hβk_ζ) with hlt | heq
    · have hss_sub : succ (succ (β k)) ⊆ succ (app qn (β k)) := by
        intro u hu
        rcases mem_succ.mp hu with h1 | rfl
        · rcases mem_succ.mp h1 with h2 | rfl
          · exact mem_succ.mpr (.inl (oqβk.mem_trans hlt h2))
          · exact mem_succ.mpr (.inl hlt)
        · have hs_le : succ (β k) ⊆ app qn (β k) := fun v hv => by
            rcases mem_succ.mp hv with hv' | rfl
            · exact oqβk.mem_trans hlt hv'
            · exact hlt
          rcases ((hβ_ord k hk).succ.subset_iff oqβk).mp hs_le with h1 | h2
          · exact mem_succ.mpr (.inl h1)
          · rw [h2]; exact self_mem_succ _
      have hgap : ordAdd (ordMul M₀ (succ (β k))) (succ Δ) ∈
          ordAdd (ordMul M₀ (succ (β k))) M₀ :=
        ordAdd_strict_mono oM₀ hsΔM₀
      have hgap2 : ordAdd (ordMul M₀ (succ (β k))) M₀ = ordMul M₀ (succ (succ (β k))) :=
        (ordMul_succ oM₀ (hβ_ord k hk).succ).symm
      have hgap3 : ordAdd (ordMul M₀ (succ (β k))) (succ Δ) ∈
          ordMul M₀ (succ (app qn (β k))) :=
        ordMul_le (hβ_ord k hk).succ.succ oqβk.succ hss_sub _ (hgap2 ▸ hgap)
      exact (mem_not_self _
        ((ord_ordMul oM₀ oqβk.succ).mem_trans hgap3 hmul_hi)).elim
    · exact heq.symm
  exact ⟨hfixM₁, hmk, hfixM₀, hfixβk⟩

theorem CoarseProximityCountableOrd.coarseCantor_cofinal_fix {δ M₁ M₀ Δ ζ : V} {β : V → V}
    (cp : CoarseProximityCountableOrd δ)
    (cζ : ClosedLimit ζ) (cM₁ : ClosedLimit M₁) (cM₀ : ClosedLimit M₀)
    (oΔ : Ord Δ) (hsΔM₀ : succ Δ ∈ M₀) (hM₀₁ : M₀ ∈ M₁)
    (hδζ : δ ∈ ζ) (hΔζ : Δ ∈ ζ) (hM₁ζ : M₁ ∈ ζ)
    (dβ : T₁ β)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    (hβ_M₀ : ∀ k, k ∈ omega V → β k ∈ M₀)
    (habvζ : aboveSet (coarseCantorSet M₁ M₀ β) ∈ ζ) :
    ∃ q, Elementary (vRank ζ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      app q M₁ = M₁ ∧ app q M₀ = M₀ ∧
      (∀ K, K ∈ omega V → ∃ k, k ∈ omega V ∧ K ⊆ k ∧ app q (β k) = β k) := by
  have hcnt : IsCountableOrdSet (coarseCantorSet M₁ M₀ β) :=
    coarseCantorSet_countable dβ cM₁ cM₀ hM₀₁ hβ_ord hβ_M₀
  have hsub : coarseCantorSet M₁ M₀ β ⊆ aboveSet (coarseCantorSet M₁ M₀ β) :=
    fun y hy => mem_aboveSet (hcnt.1 y hy) hy
  have hset_M : coarseCantorSet M₁ M₀ β ∈ vRank ζ :=
    cζ.sub_mem (ord_mem_vRank cζ.ord habvζ) hsub
  obtain ⟨q, eq, hcrit, hcof⟩ := cp.2 Δ oΔ (coarseCantorSet M₁ M₀ β) hcnt ζ cζ hδζ hΔζ hset_M
  have hx0 : coarseCantorBlock M₁ M₀ β ∅ ∈ coarseCantorSet M₁ M₀ β :=
    (mem_coarseCantorSet_iff dβ).mpr ⟨∅, empty_mem_omega, rfl⟩
  obtain ⟨y0, hy0, _, n0, hn0, hpos0, a0, ha0, hlo0, hhi0⟩ := hcof _ hx0
  obtain ⟨k0, hk0, rfl⟩ := (mem_coarseCantorSet_iff dβ).mp hy0
  obtain ⟨m0, hm0, rfl⟩ := (mem_coarseCantorSet_iff dβ).mp ha0
  obtain ⟨hfixM₁_n0, _, hfixM₀_n0, _⟩ :=
    coarseCantorBlock_single_coarse_hit_pins cζ cM₁ cM₀ oΔ hsΔM₀ hM₀₁ hM₁ζ
      hβ_ord hβ_M₀ (eq.iterElem hn0) hk0 hm0 hlo0 hhi0
  have hM₀ζ : M₀ ∈ ζ := cζ.ord.mem_trans hM₁ζ hM₀₁
  have hfixM₁ : app q M₁ = M₁ := (elem_iterElem_pos_fix_iff cζ eq hM₁ζ hn0 hpos0).mp hfixM₁_n0
  have hfixM₀ : app q M₀ = M₀ := (elem_iterElem_pos_fix_iff cζ eq hM₀ζ hn0 hpos0).mp hfixM₀_n0
  refine ⟨q, eq, hcrit, hfixM₁, hfixM₀, fun K hK => ?_⟩
  have hxK : coarseCantorBlock M₁ M₀ β K ∈ coarseCantorSet M₁ M₀ β :=
    (mem_coarseCantorSet_iff dβ).mpr ⟨K, hK, rfl⟩
  obtain ⟨y, hy, hxy, n, hn, hpos, a, ha, hlo, hhi⟩ := hcof _ hxK
  obtain ⟨k, hk, rfl⟩ := (mem_coarseCantorSet_iff dβ).mp hy
  obtain ⟨m, hm, rfl⟩ := (mem_coarseCantorSet_iff dβ).mp ha
  have hKk : K ⊆ k := by
    rcases (ord_of_mem_omega hK).trichotomy (ord_of_mem_omega hk) with hlt | heq | hgt
    · exact (ord_of_mem_omega hk).mem_subset hlt
    · rw [heq]; exact fun _ w => w
    · have h := coarseCantorBlock_strict_mono cM₁ cM₀ hM₀₁ hβ_ord hβ_M₀ hk hK hgt
      exact (mem_not_self _ ((coarseCantorBlock_ord cM₁ cM₀ hβ_ord hK).mem_trans h hxy)).elim
  obtain ⟨_, _, _, hfixβk_n⟩ :=
    coarseCantorBlock_single_coarse_hit_pins cζ cM₁ cM₀ oΔ hsΔM₀ hM₀₁ hM₁ζ
      hβ_ord hβ_M₀ (eq.iterElem hn) hk hm hlo hhi
  have hβk_ζ : β k ∈ ζ := cζ.ord.mem_trans hM₀ζ (hβ_M₀ k hk)
  have hfixβk : app q (β k) = β k :=
    (elem_iterElem_pos_fix_iff cζ eq hβk_ζ hn hpos).mp hfixβk_n
  exact ⟨k, hk, hKk, hfixβk⟩

theorem CoarseProximityCountableOrd.two_maps {δ : V}
    (cp : CoarseProximityCountableOrd δ) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ Landing h d ∧ Landing h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) := by
  have od : Ord δ := cp.1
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
  obtain ⟨M₀, cM₀, hδM₀, _⟩ := exists_closedLimit_above od.succ
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have hδ_in_M₀ : δ ∈ M₀ := cM₀.ord.mem_trans hδM₀ (self_mem_succ δ)
  have hs0_M₀ : succ (∅ : V) ∈ M₀ := cM₀.ord.mem_trans cM₀.omega_mem (succ_mem_omega empty_mem_omega)
  obtain ⟨M₁, cM₁, hM₀M₁, _⟩ := exists_closedLimit_above cM₀.ord.succ
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have hM₀₁ : M₀ ∈ M₁ := cM₁.ord.mem_trans hM₀M₁ (self_mem_succ M₀)
  let cβ : V → V := fun _ => δ
  have dcβ : T₁ cβ := by unfold cβ; definable
  let topOrd := bin (succ θ) (bin (succ (aboveSet (coarseCantorSet M₁ M₀ cβ))) (succ M₁))
  have otop : Ord topOrd :=
    ord_bin oθ.succ (ord_bin (ord_aboveSet (coarseCantorSet M₁ M₀ cβ)).succ cM₁.ord.succ)
  obtain ⟨ζ, cζ, htopζ, hextra⟩ := exists_closedLimit_above otop
    (extraLand δ) (extraLand_df δ) (fun β _ => ord_extraLand δ β)
  have hM := trans_vRank cζ.ord
  have hθζ : θ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ θ)))
  have hθM : θ ∈ vRank ζ := ord_mem_vRank cζ.ord hθζ
  have habvζ : aboveSet (coarseCantorSet M₁ M₀ cβ) ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inl (self_mem_succ _)))))
  have hM₁ζ : M₁ ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inr (self_mem_succ _)))))
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hM₁ζ (cM₁.ord.mem_trans hM₀₁ hδ_in_M₀)
  have h0ζ : (∅ : V) ∈ ζ := cζ.ord.mem_trans cζ.omega_mem empty_mem_omega
  have hδ_v : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδζ
  have hHM : H ∈ vRank ζ := by
    have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
      (by definable) (nextTest_def δ dfF)
    have hfun : IsFun H δ θ := by
      refine ⟨?_, hH_in_θ⟩
      apply ext; intro z; unfold H recGraph
      rw [mem_graph drv, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph drv hx]
    exact hM _ (cζ.funcs_mem hδ_v hθM) _ (mem_funcs.mpr hfun)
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
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)
          exact .inr ⟨x, hx, z, hz, hfl.2.mpr rfl⟩
      · rintro (rfl | ⟨x, hx, z, hz, hfl⟩)
        · exact .inl (.inl rfl)
        · have hxδ := od.mem_trans hi hx
          have heq := (IsFLandO_iff_eq cζ (k := u) hextra (hH_spec x hxδ).1
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)).2.mp hfl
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
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)).2.mp hfl
            exact hBi_mem.mpr (.inr ⟨x, hx, z, hz, heq⟩)
        · intro huBi
          rcases hBi_mem.mp huBi with heq | ⟨x, hx, z, hz, rfl⟩
          · rw [heq]; exact (hBspec δ hδ_v).mpr (.inl rfl)
          · have hxδ := od.mem_trans hi hx
            have hfl := IsFLandO_iff_eq cζ (k := F_land δ (app H x) z) hextra (hH_spec x hxδ).1
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)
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
  obtain ⟨j, ej, ⟨c, cpr, hcδ⟩, _, _, hcof⟩ :=
    cp.coarseCantor_cofinal_fix cζ cM₁ cM₀ ord_empty hs0_M₀ hM₀₁ hδζ h0ζ hM₁ζ
      dcβ (fun _ _ => od) (fun _ _ => hδ_in_M₀) habvζ
  obtain ⟨_, _, _, hfixδ⟩ := hcof ∅ empty_mem_omega
  have hfixH : app j H = H := by
    have h1 := (ej.preserves_MP2 (MP.IsTestSeqO_mp cζ) hδ_v hHM).mp hH_is
    rw [hfixδ] at h1
    exact hH_uniq (app j H) (ej.1.app hHM) h1
  have actδ := ej.action_of_closedLimit cζ hδ_v hfixδ
  have hcc : c ∈ app j c := (actδ.increasing od hcδ).resolve_left (Ne.symm cpr.2.1)
  obtain ⟨oh, th, dh, _⟩ := hH_spec c hcδ
  have hhM : app H c ∈ vRank ζ := hM _ hθM _ (hH_in_θ c hcδ)
  have pj : Landing (app H c) j := ej.landing_of_closedLimit cζ oh hhM th
  have bad : app j (app H c) ≠ F_land δ (app H c) (graph δ (app j)) := by
    intro heq
    have hev : app H (app j c) = F_land δ (app H c) (graph δ (app j)) := by
      have h1 := ej.preserves_MT2 (MT.app_mt cζ) hHM (hM _ hδ_v _ hcδ)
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

theorem CoarseProximityCountableOrd.localWitness {δ h s : V}
    (cp : CoarseProximityCountableOrd δ)
    (oh : Ord h) (th : Thin h) (dh : δ ∈ h) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
  have od : Ord δ := cp.1
  obtain ⟨h', oh', th', hh'⟩ := exists_thin_above oh
  have hbound : IsFun (kRank h h) (KW h h) h' := th.bound oh th' oh' hh'
  have hrk_mem : ∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ h' := fun n hn =>
    hbound.app (each n hn)
  let seq : V → V := fun n =>
    ifSet (n = ∅) h (app (kRank h h) (app s (pred1I n)))
  have dseq : T₁ seq := by
    intro Γ n dn; unfold seq
    exact ifSet_df (.eq dn (.par ∅)) (.par h)
      (app_df (.par (kRank h h)) (app_df (.par s) (pred1I_df dn)))
  have hseq0 : seq ∅ = h := by unfold seq; rw [ifSet_pos rfl]
  have hseq_succ : ∀ k, k ∈ omega V → seq (succ k) = app (kRank h h) (app s k) := by
    intro k hk; unfold seq
    rw [ifSet_neg (neEmpty_of_mem (self_mem_succ k)), pred1I_succ hk]
  have hseq_ord : ∀ n, n ∈ omega V → Ord (seq n) := by
    intro n hn
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · rw [hseq0]; exact oh
    · rw [hseq_succ k hk]; exact oh'.mem (hrk_mem k hk)
  let fSeq := graph (omega V) seq
  have hfSeq_ord : ∀ n, n ∈ omega V → Ord (app fSeq n) := by
    intro n hn; rw [app_graph dseq hn]; exact hseq_ord n hn
  let β_fn : V → V := betaVal h' fSeq
  have dβ : T₁ β_fn := betaVal_df h' fSeq
  have hβ_ord : ∀ k, k ∈ omega V → Ord (β_fn k) := ord_betaVal oh' hfSeq_ord
  let B := aboveSet (repl (omega V) β_fn)
  have oB : Ord B := ord_aboveSet _
  obtain ⟨M₀, cM₀, hBM₀, _⟩ := exists_closedLimit_above oB.succ
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have hβ_M₀ : ∀ k, k ∈ omega V → β_fn k ∈ M₀ := fun k hk =>
    cM₀.ord.mem_trans hBM₀ (oB.succ.mem_trans (self_mem_succ B)
      (mem_aboveSet (hβ_ord k hk) ((mem_repl dβ).mpr ⟨k, hk, rfl⟩)))
  have hs0_M₀ : succ (∅ : V) ∈ M₀ := cM₀.ord.mem_trans cM₀.omega_mem (succ_mem_omega empty_mem_omega)
  obtain ⟨M₁, cM₁, hM₀M₁, _⟩ := exists_closedLimit_above cM₀.ord.succ
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have hM₀₁ : M₀ ∈ M₁ := cM₁.ord.mem_trans hM₀M₁ (self_mem_succ M₀)
  let topOrd := bin (succ (aboveSet (coarseCantorSet M₁ M₀ β_fn))) (bin (succ M₁) (succ (succ h')))
  have otop : Ord topOrd :=
    ord_bin (ord_aboveSet (coarseCantorSet M₁ M₀ β_fn)).succ (ord_bin cM₁.ord.succ oh'.succ.succ)
  obtain ⟨ζ, cζ, htopζ, _⟩ := exists_closedLimit_above otop
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have habvζ : aboveSet (coarseCantorSet M₁ M₀ β_fn) ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ _)))
  have hM₁ζ : M₁ ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inl (self_mem_succ _)))))
  have hM₀ζ : M₀ ∈ ζ := cζ.ord.mem_trans hM₁ζ hM₀₁
  have hsh'ζ : succ h' ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inr (self_mem_succ _)))))
  have hh'ζ : h' ∈ ζ := cζ.ord.mem_trans hsh'ζ (self_mem_succ h')
  have hhζ : h ∈ ζ := cζ.ord.mem_trans hh'ζ hh'
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hhζ dh
  have h0ζ : (∅ : V) ∈ ζ := cζ.ord.mem_trans cζ.omega_mem empty_mem_omega
  have hh'M : h' ∈ vRank ζ := ord_mem_vRank cζ.ord hh'ζ
  have hhM : h ∈ vRank ζ := ord_mem_vRank cζ.ord hhζ
  have hseq_ζ : ∀ n, n ∈ omega V → seq n ∈ ζ := by
    intro n hn
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · rw [hseq0]; exact hhζ
    · rw [hseq_succ k hk]; exact cζ.ord.mem_trans hh'ζ (hrk_mem k hk)
  have hfSeq_ζ : ∀ n, n ∈ omega V → app fSeq n ∈ ζ := by
    intro n hn; rw [app_graph dseq hn]; exact hseq_ζ n hn
  have hβ_ζ : ∀ k, k ∈ omega V → β_fn k ∈ ζ :=
    fun k hk => cζ.ord.mem_trans hM₀ζ (hβ_M₀ k hk)
  obtain ⟨j, ej, ⟨c, cpr, hcδ⟩, _, _, hcof⟩ :=
    cp.coarseCantor_cofinal_fix cζ cM₁ cM₀ ord_empty hs0_M₀ hM₀₁ hδζ h0ζ hM₁ζ
      dβ hβ_ord hβ_M₀ habvζ
  obtain ⟨n0, hn0, _, hfn0⟩ := hcof ∅ empty_mem_omega
  have hfixh' : app j h' = h' :=
    (betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_ζ hβ_ζ n0 hn0 hfn0).1
  have hfix_seq : ∀ m, m ∈ omega V → app j (seq m) = seq m := by
    intro m hm
    obtain ⟨n, hn, hmn, hfn⟩ := hcof m hm
    have hfapp := (betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_ζ hβ_ζ n hn hfn).2 m hm hmn
    rwa [app_graph dseq hm] at hfapp
  have hfixh : app j h = h := by
    have h0 := hfix_seq ∅ empty_mem_omega; rwa [hseq0] at h0
  have hfix_rk : ∀ k, k ∈ omega V →
      app j (app (kRank h h) (app s k)) = app (kRank h h) (app s k) := by
    intro k hk
    have h1 := hfix_seq (succ k) (succ_mem_omega hk); rwa [hseq_succ k hk] at h1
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
    exact cpr.2.1
  obtain ⟨mem, le⟩ := row_min oh ls (mem_rowMoves.mpr ⟨hch, f, ht, live, pass, moved⟩)
  obtain ⟨hr, w⟩ := mem_rowMoves.mp mem
  exact ⟨od.subset_mem (oh.mem hr) hcδ le, w⟩

/-- **Headline Pure-`ZF` Refutation (`Bk.no_coarseProximityCountableOrd`):** -/
theorem no_coarseProximityCountableOrd : ¬ ∃ δ : V, CoarseProximityCountableOrd δ := by
  rintro ⟨δ, cp⟩
  obtain ⟨h, d, e, oh, th, dh, md, me, kl, agree⟩ := cp.two_maps
  obtain ⟨b, s, w⟩ := build_series md me kl
  obtain ⟨xd, t, ht, g, pass, moved⟩ := cp.localWitness oh th dh w.list w.each
  have xh := oh.mem_trans dh xd
  have keep := w.fixes_move md me kl ht g pass xh
  rw [agree _ xd] at keep
  have val := (me.2.2.2.2.2 t ht g).2.2 _ xh
  have l := g.low _ xh
  have step := l.2.resolve_left (Ne.symm moved)
  have strict := me.2.2.2.1 _ xh _ l.1 step
  rw [val, keep] at strict
  exact mem_not_self _ strict

end

/-! ## Section 4: First-Order `ZF` Model Lifts (`Bk.ModelsZFAxioms`) -/

theorem ModelsZFAxioms.no_orbitReturnCountableOrd {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, OrbitReturnCountableOrd δ := by
  letI := m.modelsZF.interface
  exact Bk.no_orbitReturnCountableOrd

theorem ModelsZFAxioms.no_coarseProximityCountableOrd {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, CoarseProximityCountableOrd δ := by
  letI := m.modelsZF.interface
  exact Bk.no_coarseProximityCountableOrd

end Bk

#print axioms Bk.Elementary.id
#print axioms Bk.Elementary.comp
#print axioms Bk.Elementary.iterElem
#print axioms Bk.elem_iterElem_pos_fix_iff
#print axioms Bk.InfiniteOverlapCountableOrd.toOrbitReturn
#print axioms Bk.OrbitReturnCountableOrd.cantor_cofinal_fix
#print axioms Bk.no_orbitReturnCountableOrd
#print axioms Bk.ModelsZFAxioms.no_orbitReturnCountableOrd
#print axioms Bk.OrbitReturnCountableOrd.toCoarseProximity
#print axioms Bk.MT.ordMulG_mt
#print axioms Bk.Elementary.ordMul_map
#print axioms Bk.IsMulClosed_mp
#print axioms Bk.coarseCantorBlock_single_coarse_hit_pins
#print axioms Bk.CoarseProximityCountableOrd.coarseCantor_cofinal_fix
#print axioms Bk.no_coarseProximityCountableOrd
#print axioms Bk.ModelsZFAxioms.no_coarseProximityCountableOrd
