import CritStrongInaccessibilityAndPowerSetCliff

/-!
# Self-Application Critical-Point Shift, Embedding-Space Selector Obstruction,
# and Internal Left-Self-Distributivity at `V_{λ+3} ≺ V_{λ+3}`
# (`Wave 77 Gen-187`, `LW-569`, Phase F Track XV, **strictly above `I_0(λ)`**)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `sorry`**) for elementary embeddings
`j : V_{λ+3} ≺ V_{λ+3}` (`Elementary (vRank (succ (succ (succ lam)))) j`) with `ClosedRank lam`,
`CriticalAt j κ`, `κ ∈ lam`, and `app j lam = lam`, acting on an internal embedding
`e ∈ V_{λ+3}` (such as `j ↾ V_{λ+1}` or `j ↾ lam`) with `IsFun e lam lam` and `CriticalAt e α`.

Because `e ∈ V_{λ+3}` lies inside the domain of `j`, `app j e ∈ V_{λ+3}` is a genuine internal
self-application of `j` to its own restriction — strictly beyond `I_0(λ)` and impossible in `ZFC`
by Kunen's inconsistency theorem.

1. **Theorem Family 1 — Pure-`ZF` `V_{λ+3}` Self-Application Critical-Point Shift & Tower Non-Fixation**:
   - `vlambda3_self_app_isFun`: `IsFun (app j e) lam lam`.
   - `vlambda3_self_app_crit_shift`: `IsFun (app j e) lam lam ∧ CriticalAt (app j e) (app j α)`.
   - `vlambda3_self_app_moves_restriction`: `app (app j e) κ = κ ∧ app e κ ≠ κ ∧ app j e ≠ e`.
   - `vlambda3_iterated_self_app_crit_tower`: for all `n : Nat`,
     `natIter j e n ∈ V_{λ+3}`, `IsFun (natIter j e n) lam lam`, and
     `CriticalAt (natIter j e n) (natIter j κ n)`.
   - `vlambda3_self_app_tower_pairwise_distinct`: `m < n → natIter j e m ≠ natIter j e n`.
   - `vlambda3_no_self_app_cycle`: `0 < n → natIter j e n ≠ e` (and `m ≠ n → natIter j e m ≠ natIter j e n`).

2. **Theorem Family 2 — Pure-`ZF` `V_{λ+3}` Embedding-Space Selector & `j`-Fixed Parameter Obstruction**:
   - `vlambda3_no_j_fixed_selector_picking_emb_in_crit_interval`: under `IsCritSup lam j κ`, no
     `j`-fixed selector `S ∈ V_{λ+3}` can uniquely pick from a `j`-fixed set `X ∈ V_{λ+3}` an
     embedding `e ∈ X` (`IsFun e lam lam`) whose critical point `α` lies in `[κ, λ)`.
   - `vlambda3_no_j_fixed_fun_selector_picking_emb_in_crit_interval`: function-form corollary
     (`IsFun S D X`, `X ∈ D`, `app S X = e`).
   - `vlambda3_no_j_fixed_param_defines_self_app_term`: no `j`-fixed parameter `p ∈ V_{λ+3}` and
     first-order formula `φ` can uniquely define `natIter j e n` in `(V_{λ+3}, ∈)` for any `n : Nat`.

3. **Theorem Family 3 — Pure-`ZF` `V_{λ+3}` Internal Left-Self-Distributivity of Self-Application**:
   - `vlambda3_elem_app_left_distributive`: for any `e, A, B ∈ V_{λ+3}` with `IsFun e A B` and `x ∈ A`,
     `app (app j e) (app j x) = app j (app e x)`.
   - `vlambda3_self_app_left_distributive`: for `e ∈ V_{λ+3}` with `IsFun e lam lam` and `α ∈ lam`,
     `app (app j e) (app j α) = app j (app e α)`.

All main theorems are lifted to `Bk.ModelsZFAxioms.*`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section PureZFVLambdaPlusThreeSelfApplicationAndEmbeddingSpaceCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Helpers & First-Order Formulas over Transitive `M` -/

private theorem ord_irrefl_sa {x : V} (_ : Ord x) : x ∉ x := by
  intro hx
  have hne : up x x ≠ ∅ := fun h0 => by
    have : x ∈ up x x := mem_up.mpr (.inl rfl)
    rw [h0] at this
    exact ZF.empty_ax x this
  obtain ⟨y, hy, hm⟩ := foundation hne
  rcases mem_up.mp hy with rfl | rfl <;> exact hm y hx (mem_up.mpr (.inl rfl))

private theorem lam_in_vlambda3_sa {lam : V} (cL : ClosedRank lam) :
    lam ∈ vRank (succ (succ (succ lam))) :=
  ord_mem_vRank cL.ord.succ.succ.succ
    (cL.ord.succ.succ.succ.mem_trans
      (mem_succ.mpr (.inl (self_mem_succ (succ lam))))
      (self_mem_succ lam))

private theorem elem_ord_lt_app_of_ne_sa {M j α : V}
    (hM : TransSet M) (e : Elementary M j) (hαM : α ∈ M) (hα : Ord α)
    (hne : app j α ≠ α) : α ∈ app j α := by
  have hsub : α ⊆ app j α := elemEmb_ord_subset_image hM e hαM hα
  have hjα : Ord (app j α) := elemEmb_app_ord hM e hαM hα
  rcases hα.trichotomy hjα with hlt | heq | hgt
  · exact hlt
  · exact (hne heq.symm).elim
  · exact (ord_irrefl_sa hjα (hsub (app j α) hgt)).elim

private theorem crit_unique_sa {e α β : V} (cα : CriticalAt e α) (cβ : CriticalAt e β) :
    α = β := by
  rcases cα.1.trichotomy cβ.1 with hlt | heq | hgt
  · exact (cα.2.1 (cβ.2.2 α hlt)).elim
  · exact heq
  · exact (cβ.2.1 (cα.2.2 β hgt)).elim

private theorem no_j_fixed_ord_in_crit_interval_sa {lam j κ α : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hjlam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hα : Ord α) (hα_lam : α ∈ lam) (hfix : app j α = α)
    (hnotlt : α ∉ κ) : False := by
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank cL.ord.succ.succ.succ
  have hlamM : lam ∈ vRank (succ (succ (succ lam))) := lam_in_vlambda3_sa cL
  have hmem_lam : ∀ n : Nat, natIter j κ n ∈ lam := by
    intro n
    induction n with
    | zero => exact hκ_lam
    | succ n ih =>
      have hnM : natIter j κ n ∈ vRank (succ (succ (succ lam))) := hM _ hlamM _ ih
      have h := (ej.toElemEmb.preserves hnM hlamM).mp ih
      rwa [hjlam] at h
  have hord_n : ∀ n : Nat, Ord (natIter j κ n) := by
    intro n
    induction n with
    | zero => exact cκ.1
    | succ n ih =>
      exact elemEmb_app_ord hM ej (hM _ hlamM _ (hmem_lam n)) ih
  have hstep : ∀ n : Nat, natIter j κ n ∈ natIter j κ (n + 1) := by
    intro n
    induction n with
    | zero =>
      exact elem_ord_lt_app_of_ne_sa hM ej (hM _ hlamM κ hκ_lam) cκ.1 cκ.2.1
    | succ n ih =>
      have h1 : natIter j κ n ∈ vRank (succ (succ (succ lam))) := hM _ hlamM _ (hmem_lam n)
      have h2 : natIter j κ (n + 1) ∈ vRank (succ (succ (succ lam))) :=
        hM _ hlamM _ (hmem_lam (n + 1))
      exact (ej.toElemEmb.preserves h1 h2).mp ih
  have hlt_all : ∀ n : Nat, natIter j κ n ∈ α := by
    intro n
    induction n with
    | zero =>
      rcases cκ.1.trichotomy hα with hlt | heq | hgt
      · exact hlt
      · exact (cκ.2.1 (heq ▸ hfix)).elim
      · exact (hnotlt hgt).elim
    | succ n ih =>
      have hnM : natIter j κ n ∈ vRank (succ (succ (succ lam))) := hM _ hlamM _ (hmem_lam n)
      have hαM : α ∈ vRank (succ (succ (succ lam))) := hM _ hlamM α hα_lam
      have h := (ej.toElemEmb.preserves hnM hαM).mp ih
      rwa [hfix] at h
  obtain ⟨n, hαn⟩ := hsup α hα_lam
  exact ord_irrefl_sa hα (hα.mem_trans (hlt_all n) hαn)

private def isOrdFormulaSa {ι : Type} (x : ι) : Formula ι :=
  (Formula.all (Formula.all
    (((Formula.mem (some none) (some (some x))).and (Formula.mem none (some none))).imp
      (Formula.mem none (some (some x))))))
  |>.and
  (Formula.all (Formula.all (Formula.all
    (((Formula.mem (some (some none)) (some (some (some x)))).and
      ((Formula.mem (some none) (some (some (some x)))).and
       (Formula.mem none (some (some (some x)))))).imp
      (((Formula.mem (some (some none)) (some none)).and
        (Formula.mem (some none) none)).imp
        (Formula.mem (some (some none)) none))))))

private theorem isOrdFormulaSa_sat {M : V} (hM : TransSet M)
    {ι : Type} (x : ι) (v : ι → V) (hxM : v x ∈ M) :
    (isOrdFormulaSa x).sat M v ↔ Ord (v x) := by
  simp only [isOrdFormulaSa, Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · rintro ⟨htr, hmem⟩
    refine ⟨?_, ?_⟩
    · intro a ha b hb
      have haM : a ∈ M := hM _ hxM a ha
      have hbM : b ∈ M := hM _ haM b hb
      exact htr a haM b hbM ⟨ha, hb⟩
    · intro c hc b hb a ha
      have hcM : c ∈ M := hM _ hxM c hc
      have hbM : b ∈ M := hM _ hcM b hb
      have haM : a ∈ M := hM _ hbM a ha
      have hbX : b ∈ v x := htr c hcM b hbM ⟨hc, hb⟩
      have haX : a ∈ v x := htr b (hM _ hxM b hbX) a haM ⟨hbX, ha⟩
      exact hmem a haM b hbM c hcM ⟨haX, hbX, hc⟩ ⟨ha, hb⟩
  · intro ho
    refine ⟨?_, ?_⟩
    · intro a _ b _ ⟨ha, hb⟩
      exact ho.1 a ha b hb
    · intro a _ b _ c _ ⟨_, _, hc⟩ ⟨ha, hb⟩
      exact (ho.mem hc).1 b hb a ha

private def isCritOfFormulaSa : Formula (AddVars 2 Empty) :=
  (isOrdFormulaSa none).and
    ((Formula.all ((Formula.mem none (some none)).imp
      (opMemFormula (some (some none)) none none))).and
     (Formula.neg (opMemFormula (some none) none none)))

private theorem isCritOfFormulaSa_sat {M k x : V} (hM : TransSet M)
    (hkM : k ∈ M) (hxM : x ∈ M) :
    isCritOfFormulaSa.sat M (env2Add k x) ↔
      Ord x ∧ (∀ β, β ∈ x → op β β ∈ k) ∧ op x x ∉ k := by
  simp only [isCritOfFormulaSa, Formula.sat, Formula.sat_imp,
    isOrdFormulaSa_sat hM none (env2Add k x) hxM,
    opMemFormula_sat hM (some none) none none (env2Add k x) hkM hxM hxM]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h β hβx
    have hβM : β ∈ M := hM _ hxM β hβx
    exact (opMemFormula_sat hM (some (some none)) none none
      (extendEnv (env2Add k x) β) hkM hβM hβM).mp (h β hβM hβx)
  · intro h β hβM hβx
    exact (opMemFormula_sat hM (some (some none)) none none
      (extendEnv (env2Add k x) β) hkM hβM hβM).mpr (h β hβx)

private def isFunFormulaSa {ι : Type} (f a b : ι) : Formula ι :=
  (Formula.all ((Formula.mem none (some f)).imp
    (Formula.ex (Formula.ex (
      (Formula.mem (some none) (some (some (some a)))).and
      ((Formula.mem none (some (some (some b)))).and
       (isOpFormula (some (some none)) (some none) none)))))))
  |>.and
  ((Formula.all ((Formula.mem none (some a)).imp
    (Formula.ex ((Formula.mem none (some (some b))).and
      (opMemFormula (some (some f)) (some none) none)))))
  |>.and
  (Formula.all ((Formula.mem none (some a)).imp
    (Formula.all ((Formula.mem none (some (some b))).imp
      (Formula.all ((Formula.mem none (some (some (some b)))).imp
        (((opMemFormula (some (some (some f))) (some (some none)) (some none)).and
          (opMemFormula (some (some (some f))) (some (some none)) none)).imp
          (Formula.eq (some none) none)))))))))

private theorem isFunFormulaSa_sat {M : V} (hM : TransSet M)
    {ι : Type} (f a b : ι) (v : ι → V)
    (hf : v f ∈ M) (ha : v a ∈ M) (hb : v b ∈ M) :
    (isFunFormulaSa f a b).sat M v ↔ IsFun (v f) (v a) (v b) := by
  simp only [isFunFormulaSa, Formula.sat, Formula.sat_imp, Formula.sat_ex', extendEnv]
  constructor
  · rintro ⟨hmem, htot, huniq⟩
    have hval : ∀ x, x ∈ v a → ∃ y, y ∈ v b ∧ op x y ∈ v f ∧
        ∀ y', y' ∈ v b → op x y' ∈ v f → y' = y := by
      intro x hxa
      have hxM : x ∈ M := hM _ ha x hxa
      obtain ⟨y, hyM, hyb, hopy⟩ := htot x hxM hxa
      have hopy' : op x y ∈ v f :=
        (opMemFormula_sat hM (some (some f)) (some none) none
          (extendEnv (extendEnv v x) y) hf hxM hyM).mp hopy
      refine ⟨y, hyb, hopy', ?_⟩
      intro y' hy'b hopy'mem
      have hy'M : y' ∈ M := hM _ hb y' hy'b
      have hu := huniq x hxM hxa y hyM hyb y' hy'M hy'b
        ⟨(opMemFormula_sat hM (some (some (some f))) (some (some none)) (some none)
            (extendEnv (extendEnv (extendEnv v x) y) y') hf hxM hyM).mpr hopy',
         (opMemFormula_sat hM (some (some (some f))) (some (some none)) none
            (extendEnv (extendEnv (extendEnv v x) y) y') hf hxM hy'M).mpr hopy'mem⟩
      exact hu.symm
    have happ_eq : ∀ x y, x ∈ v a → op x y ∈ v f → app (v f) x = y := by
      intro x y hxa hopy
      have hxM : x ∈ M := hM _ ha x hxa
      have hopyM : op x y ∈ M := hM _ hf _ hopy
      obtain ⟨x', hx'M, y', hy'M, _, hy'b, hpeq⟩ := hmem _ hopyM hopy
      have hpeq' : op x y = op x' y' :=
        (isOpFormula_sat hM (some (some none)) (some none) none
          (extendEnv (extendEnv (extendEnv v (op x y)) x') y') hopyM hx'M hy'M).mp hpeq
      obtain ⟨rfl, rfl⟩ := op_inj hpeq'
      obtain ⟨y0, _, _, hy0u⟩ := hval x hxa
      have hyeq : y = y0 := hy0u y hy'b hopy
      unfold app
      refine desc_eq hopy fun w hw => ?_
      have hwM : op x w ∈ M := hM _ hf (op x w) hw
      obtain ⟨x'', hx''M, y'', hy''M, _, hy''b, hweq⟩ := hmem (op x w) hwM hw
      have hweq' : op x w = op x'' y'' :=
        (isOpFormula_sat hM (some (some none)) (some none) none
          (extendEnv (extendEnv (extendEnv v (op x w)) x'') y'') hwM hx''M hy''M).mp hweq
      obtain ⟨rfl, rfl⟩ := op_inj hweq'
      exact (hy0u w hy''b hw).trans hyeq.symm
    refine ⟨?_, ?_⟩
    · apply ext; intro z
      rw [mem_graph (by definable)]
      constructor
      · intro hzf
        have hzM : z ∈ M := hM _ hf z hzf
        obtain ⟨x, hxM, y, hyM, hxa, _, hpeq⟩ := hmem z hzM hzf
        have hpeq' : z = op x y :=
          (isOpFormula_sat hM (some (some none)) (some none) none
            (extendEnv (extendEnv (extendEnv v z) x) y) hzM hxM hyM).mp hpeq
        subst hpeq'
        exact ⟨x, hxa, by rw [happ_eq x y hxa hzf]⟩
      · rintro ⟨x, hxa, rfl⟩
        obtain ⟨y, _, hopy, _⟩ := hval x hxa
        rwa [happ_eq x y hxa hopy]
    · intro x hxa
      obtain ⟨y, hyb, hopy, _⟩ := hval x hxa
      rwa [happ_eq x y hxa hopy]
  · intro hfun
    refine ⟨?_, ?_, ?_⟩
    · intro z _ hzf
      rw [hfun.1, mem_graph (by definable)] at hzf
      obtain ⟨x, hxa, rfl⟩ := hzf
      have hxM : x ∈ M := hM _ ha x hxa
      have hyM : app (v f) x ∈ M := hM _ hb _ (hfun.2 x hxa)
      exact ⟨x, hxM, app (v f) x, hyM, hxa, hfun.2 x hxa,
        (isOpFormula_sat hM (some (some none)) (some none) none
          (extendEnv (extendEnv (extendEnv v (op x (app (v f) x))) x) (app (v f) x))
          (hM _ hf _ (hfun.op_mem.mpr ⟨hxa, rfl⟩)) hxM hyM).mpr rfl⟩
    · intro x hxM hxa
      have hyb : app (v f) x ∈ v b := hfun.2 x hxa
      have hyM : app (v f) x ∈ M := hM _ hb _ hyb
      exact ⟨app (v f) x, hyM, hyb,
        (opMemFormula_sat hM (some (some f)) (some none) none
          (extendEnv (extendEnv v x) (app (v f) x)) hf hxM hyM).mpr
          (hfun.op_mem.mpr ⟨hxa, rfl⟩)⟩
    · intro x hxM hxa y hyM _ y' hy'M _ ⟨h1, h2⟩
      have hop1 : op x y ∈ v f :=
        (opMemFormula_sat hM (some (some (some f))) (some (some none)) (some none)
          (extendEnv (extendEnv (extendEnv v x) y) y') hf hxM hyM).mp h1
      have hop2 : op x y' ∈ v f :=
        (opMemFormula_sat hM (some (some (some f))) (some (some none)) none
          (extendEnv (extendEnv (extendEnv v x) y) y') hf hxM hy'M).mp h2
      exact (hfun.op_mem.mp hop1).2.trans (hfun.op_mem.mp hop2).2.symm

private def env3Sa (a b c : V) : AddVars 3 Empty → V
  | none => c
  | some none => b
  | some (some none) => a
  | some (some (some e)) => nomatch e

private theorem env3Sa_in {M a b c : V}
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) :
    ∀ i, env3Sa a b c i ∈ M
  | none => hc
  | some none => hb
  | some (some none) => ha
  | some (some (some e)) => nomatch e

private theorem elem_pres_isFun_sa {M j e A B : V}
    (hM : TransSet M) (ej : Elementary M j)
    (heM : e ∈ M) (hAM : A ∈ M) (hBM : B ∈ M)
    (hefun : IsFun e A B) :
    IsFun (app j e) (app j A) (app j B) := by
  have hsat : (isFunFormulaSa (some (some none)) (some none) none).sat M (env3Sa e A B) :=
    (isFunFormulaSa_sat hM (some (some none)) (some none) none (env3Sa e A B) heM hAM hBM).mpr
      hefun
  have himg := (ej.2 (isFunFormulaSa (some (some none)) (some none) none)
    (env3Sa e A B) (env3Sa_in heM hAM hBM)).mp hsat
  have henv : (fun i => app j (env3Sa e A B i)) = env3Sa (app j e) (app j A) (app j B) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => rfl
      | some i =>
        cases i with
        | none => rfl
        | some e' => exact nomatch e'
  rw [henv] at himg
  exact (isFunFormulaSa_sat hM (some (some none)) (some none) none
    (env3Sa (app j e) (app j A) (app j B))
    (ej.1.app heM) (ej.1.app hAM) (ej.1.app hBM)).mp himg

private theorem elem_pres_op_mem_sa {M j x y g : V}
    (hM : TransSet M) (ej : Elementary M j)
    (_ : x ∈ M) (_ : y ∈ M) (hgM : g ∈ M)
    (hop : op x y ∈ g) :
    op (app j x) (app j y) ∈ app j g := by
  have hopM : op x y ∈ M := hM _ hgM _ hop
  have h := ((ej.fragment hM).preserves hopM hgM).mp hop
  rwa [elemEmb_app_op hM ej hopM] at h

/-! ## Section 1: Theorem Family 1 — Self-Application Critical-Point Shift & Tower Non-Fixation -/

/-- **Theorem 1.0 (`vlambda3_self_app_isFun`)**:
If `j : V_{λ+3} ≺ V_{λ+3}` fixes `lam` and `e ∈ V_{λ+3}` satisfies `IsFun e lam lam`,
then `app j e` also satisfies `IsFun (app j e) lam lam`. -/
theorem vlambda3_self_app_isFun {lam j e : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (hjlam : app j lam = lam)
    (heM : e ∈ vRank (succ (succ (succ lam))))
    (hefun : IsFun e lam lam) :
    IsFun (app j e) lam lam := by
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank cL.ord.succ.succ.succ
  have hlamM : lam ∈ vRank (succ (succ (succ lam))) := lam_in_vlambda3_sa cL
  have h := elem_pres_isFun_sa hM ej heM hlamM hlamM hefun
  rwa [hjlam] at h

/-- **Theorem 1.1 (`vlambda3_self_app_crit_shift`)**:
For `j : V_{λ+3} ≺ V_{λ+3}` fixing `lam`, if `e ∈ V_{λ+3}` satisfies `IsFun e lam lam` and
`CriticalAt e α` with `α ∈ lam`, then `IsFun (app j e) lam lam` and
`CriticalAt (app j e) (app j α)`. -/
theorem vlambda3_self_app_crit_shift {lam j e α : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (hjlam : app j lam = lam)
    (heM : e ∈ vRank (succ (succ (succ lam))))
    (hefun : IsFun e lam lam)
    (cα : CriticalAt e α) (hα_lam : α ∈ lam) :
    IsFun (app j e) lam lam ∧ CriticalAt (app j e) (app j α) := by
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank cL.ord.succ.succ.succ
  have hlamM : lam ∈ vRank (succ (succ (succ lam))) := lam_in_vlambda3_sa cL
  have hαM : α ∈ vRank (succ (succ (succ lam))) := hM _ hlamM α hα_lam
  have hjefun : IsFun (app j e) lam lam :=
    vlambda3_self_app_isFun cL ej hjlam heM hefun
  have hsat : isCritOfFormulaSa.sat (vRank (succ (succ (succ lam)))) (env2Add e α) := by
    rw [isCritOfFormulaSa_sat hM heM hαM]
    refine ⟨cα.1, ?_, ?_⟩
    · intro β hβα
      have hβ_lam : β ∈ lam := cL.ord.1 α hα_lam β hβα
      exact hefun.op_mem.mpr ⟨hβ_lam, (cα.2.2 β hβα).symm⟩
    · intro hop
      exact cα.2.1 (hefun.op_mem.mp hop).2.symm
  have himg := (ej.2 isCritOfFormulaSa (env2Add e α) (env2Add_in heM hαM)).mp hsat
  have henv : (fun i => app j (env2Add e α i)) = env2Add (app j e) (app j α) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => rfl
      | some e' => exact nomatch e'
  rw [henv] at himg
  obtain ⟨hjα_ord, hjα_fix, hjα_not⟩ :=
    (isCritOfFormulaSa_sat hM (ej.1.app heM) (ej.1.app hαM)).mp himg
  have hjα_lam : app j α ∈ lam := by
    have h := (ej.toElemEmb.preserves hαM hlamM).mp hα_lam
    rwa [hjlam] at h
  refine ⟨hjefun, hjα_ord, ?_, ?_⟩
  · intro heq
    exact hjα_not (hjefun.op_mem.mpr ⟨hjα_lam, heq.symm⟩)
  · intro β hβ
    have hβ_lam : β ∈ lam := cL.ord.1 (app j α) hjα_lam β hβ
    exact (hjefun.op_mem.mp (hjα_fix β hβ)).2.symm

/-- **Theorem 1.2 (`vlambda3_self_app_moves_restriction`)**:
If `j : V_{λ+3} ≺ V_{λ+3}` has critical point `κ ∈ lam` and fixes `lam`, and `e ∈ V_{λ+3}`
satisfies `IsFun e lam lam` and `CriticalAt e κ` (e.g., `e = j ↾ lam`), then `app j e` fixes `κ`
while `e` moves `κ`, so `app j e ≠ e`. -/
theorem vlambda3_self_app_moves_restriction {lam j κ e : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hjlam : app j lam = lam)
    (heM : e ∈ vRank (succ (succ (succ lam))))
    (hefun : IsFun e lam lam) (cκe : CriticalAt e κ) :
    app (app j e) κ = κ ∧ app e κ ≠ κ ∧ app j e ≠ e := by
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank cL.ord.succ.succ.succ
  have hκM : κ ∈ vRank (succ (succ (succ lam))) := hM _ (lam_in_vlambda3_sa cL) κ hκ_lam
  have hshift := (vlambda3_self_app_crit_shift cL ej hjlam heM hefun cκe hκ_lam).2
  have hκ_lt : κ ∈ app j κ := elem_ord_lt_app_of_ne_sa hM ej hκM cκ.1 cκ.2.1
  have hfix : app (app j e) κ = κ := hshift.2.2 κ hκ_lt
  refine ⟨hfix, cκe.2.1, ?_⟩
  intro heq
  rw [heq] at hfix
  exact cκe.2.1 hfix

/-- **Theorem 1.3 (`vlambda3_iterated_self_app_crit_tower`)**:
For every `n : Nat`, the `n`-fold self-application iterate `natIter j e n` lies in `V_{λ+3}`,
is a function `lam → lam`, and has critical point `natIter j κ n ∈ lam`. -/
theorem vlambda3_iterated_self_app_crit_tower {lam j κ e : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (hκ_lam : κ ∈ lam) (hjlam : app j lam = lam)
    (heM : e ∈ vRank (succ (succ (succ lam))))
    (hefun : IsFun e lam lam) (cκe : CriticalAt e κ) :
    ∀ n : Nat,
      natIter j e n ∈ vRank (succ (succ (succ lam))) ∧
      IsFun (natIter j e n) lam lam ∧
      CriticalAt (natIter j e n) (natIter j κ n) ∧
      natIter j κ n ∈ lam := by
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank cL.ord.succ.succ.succ
  have hlamM : lam ∈ vRank (succ (succ (succ lam))) := lam_in_vlambda3_sa cL
  intro n
  induction n with
  | zero => exact ⟨heM, hefun, cκe, hκ_lam⟩
  | succ n ih =>
    obtain ⟨hnM, hnfun, hncrit, hn_lam⟩ := ih
    have hshift := vlambda3_self_app_crit_shift cL ej hjlam hnM hnfun hncrit hn_lam
    have hnext_lam : app j (natIter j κ n) ∈ lam := by
      have h := (ej.toElemEmb.preserves (hM _ hlamM _ hn_lam) hlamM).mp hn_lam
      rwa [hjlam] at h
    exact ⟨ej.1.app hnM, hshift.1, hshift.2, hnext_lam⟩

private theorem vlambda3_iter_crit_lt_of_lt {lam j κ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hjlam : app j lam = lam) :
    ∀ {m n : Nat}, m < n → natIter j κ m ∈ natIter j κ n := by
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank cL.ord.succ.succ.succ
  have hlamM : lam ∈ vRank (succ (succ (succ lam))) := lam_in_vlambda3_sa cL
  have hmem_lam : ∀ n : Nat, natIter j κ n ∈ lam := by
    intro n
    induction n with
    | zero => exact hκ_lam
    | succ n ih =>
      have h := (ej.toElemEmb.preserves (hM _ hlamM _ ih) hlamM).mp ih
      rwa [hjlam] at h
  have hstep : ∀ n : Nat, natIter j κ n ∈ natIter j κ (n + 1) := by
    intro n
    induction n with
    | zero =>
      exact elem_ord_lt_app_of_ne_sa hM ej (hM _ hlamM κ hκ_lam) cκ.1 cκ.2.1
    | succ n ih =>
      exact (ej.toElemEmb.preserves (hM _ hlamM _ (hmem_lam n))
        (hM _ hlamM _ (hmem_lam (n + 1)))).mp ih
  intro m n hmn
  induction n with
  | zero => exact (Nat.not_lt_zero m hmn).elim
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
    · exact cL.ord.mem (hmem_lam (n + 1)) |>.1 (natIter j κ n) (hstep n) (natIter j κ m) (ih hlt)
    · exact hstep m

/-- **Theorem 1.4 (`vlambda3_self_app_tower_pairwise_distinct`)**:
All iterates `natIter j e n` (`n : Nat`) in the self-application tower are pairwise distinct. -/
theorem vlambda3_self_app_tower_pairwise_distinct {lam j κ e : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hjlam : app j lam = lam)
    (heM : e ∈ vRank (succ (succ (succ lam))))
    (hefun : IsFun e lam lam) (cκe : CriticalAt e κ) :
    ∀ m n : Nat, m < n → natIter j e m ≠ natIter j e n := by
  intro m n hmn heq
  have htow := vlambda3_iterated_self_app_crit_tower cL ej hκ_lam hjlam heM hefun cκe
  have hlt : natIter j κ m ∈ natIter j κ n :=
    vlambda3_iter_crit_lt_of_lt cL ej cκ hκ_lam hjlam hmn
  have hfix : app (natIter j e n) (natIter j κ m) = natIter j κ m :=
    (htow n).2.2.1.2.2 (natIter j κ m) hlt
  rw [← heq] at hfix
  exact (htow m).2.2.1.2.1 hfix

/-- **Theorem 1.5 (`vlambda3_no_self_app_cycle`)**:
No finite self-application cycle exists in `V_{λ+3}`: for any `m ≠ n`,
`natIter j e m ≠ natIter j e n` (in particular, `0 < n → natIter j e n ≠ e`). -/
theorem vlambda3_no_self_app_cycle {lam j κ e : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hjlam : app j lam = lam)
    (heM : e ∈ vRank (succ (succ (succ lam))))
    (hefun : IsFun e lam lam) (cκe : CriticalAt e κ) :
    ∀ m n : Nat, m ≠ n → natIter j e m ≠ natIter j e n := by
  intro m n hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact vlambda3_self_app_tower_pairwise_distinct cL ej cκ hκ_lam hjlam heM hefun cκe m n hlt
  · exact (vlambda3_self_app_tower_pairwise_distinct cL ej cκ hκ_lam hjlam heM hefun cκe n m hgt).symm

/-! ## Section 2: Theorem Family 2 — Embedding-Space Selector & `j`-Fixed Parameter Obstruction -/

/-- **Theorem 2.1 (`vlambda3_no_j_fixed_selector_picking_emb_in_crit_interval`)**:
Under `IsCritSup lam j κ`, no `j`-fixed selector `S ∈ V_{λ+3}` can uniquely pick from a `j`-fixed
set `X ∈ V_{λ+3}` an embedding `e ∈ X` (`IsFun e lam lam`) whose critical point `α` lies in
`[κ, λ)`. -/
theorem vlambda3_no_j_fixed_selector_picking_emb_in_crit_interval {lam j κ S X e α : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hjlam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hSM : S ∈ vRank (succ (succ (succ lam)))) (hSfix : app j S = S)
    (hXM : X ∈ vRank (succ (succ (succ lam)))) (hXfix : app j X = X)
    (heX : e ∈ X) (hpick : op X e ∈ S)
    (huniq : ∀ e', op X e' ∈ S → e' = e)
    (hefun : IsFun e lam lam) (cα : CriticalAt e α) (hα_lam : α ∈ lam)
    (hnotlt : α ∉ κ) : False := by
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank cL.ord.succ.succ.succ
  have heM : e ∈ vRank (succ (succ (succ lam))) := hM _ hXM e heX
  have hop_img : op (app j X) (app j e) ∈ app j S :=
    elem_pres_op_mem_sa hM ej hXM heM hSM hpick
  rw [hXfix, hSfix] at hop_img
  have hefix : app j e = e := huniq (app j e) hop_img
  have hshift := (vlambda3_self_app_crit_shift cL ej hjlam heM hefun cα hα_lam).2
  rw [hefix] at hshift
  have hαfix : app j α = α := crit_unique_sa hshift cα
  exact no_j_fixed_ord_in_crit_interval_sa cL ej cκ hκ_lam hjlam hsup cα.1 hα_lam hαfix hnotlt

/-- **Theorem 2.2 (`vlambda3_no_j_fixed_fun_selector_picking_emb_in_crit_interval`)**:
Function-form corollary of `vlambda3_no_j_fixed_selector_picking_emb_in_crit_interval` for a
`j`-fixed selector function `S ∈ V_{λ+3}` with `IsFun S D X`, `X ∈ D`, and `app S X = e`. -/
theorem vlambda3_no_j_fixed_fun_selector_picking_emb_in_crit_interval {lam j κ S D X e α : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hjlam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hSM : S ∈ vRank (succ (succ (succ lam)))) (hSfix : app j S = S)
    (hXM : X ∈ vRank (succ (succ (succ lam)))) (hXfix : app j X = X)
    (hSfun : IsFun S D X) (hXD : X ∈ D) (happ : app S X = e)
    (hefun : IsFun e lam lam) (cα : CriticalAt e α) (hα_lam : α ∈ lam)
    (hnotlt : α ∉ κ) : False := by
  have hpick : op X e ∈ S := hSfun.op_mem.mpr ⟨hXD, happ.symm⟩
  have huniq : ∀ e', op X e' ∈ S → e' = e := fun e' he' =>
    (hSfun.op_mem.mp he').2.trans happ
  have heX : e ∈ X := happ ▸ hSfun.2 X hXD
  exact vlambda3_no_j_fixed_selector_picking_emb_in_crit_interval
    cL ej cκ hκ_lam hjlam hsup hSM hSfix hXM hXfix heX hpick huniq hefun cα hα_lam hnotlt

/-- **Theorem 2.3 (`vlambda3_no_j_fixed_param_defines_self_app_term`)**:
No `j`-fixed parameter `p ∈ V_{λ+3}` and first-order formula `φ : Formula Bool` can uniquely
define `natIter j e n` in `(V_{λ+3}, ∈)` for any `n : Nat`. -/
theorem vlambda3_no_j_fixed_param_defines_self_app_term {lam j κ e p : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hjlam : app j lam = lam)
    (heM : e ∈ vRank (succ (succ (succ lam))))
    (hefun : IsFun e lam lam) (cκe : CriticalAt e κ)
    (hpM : p ∈ vRank (succ (succ (succ lam)))) (hpfix : app j p = p)
    (n : Nat) (φ : Formula Bool)
    (hsat : φ.sat (vRank (succ (succ (succ lam)))) (env2 p (natIter j e n)))
    (huniq : ∀ y, y ∈ vRank (succ (succ (succ lam))) →
      φ.sat (vRank (succ (succ (succ lam)))) (env2 p y) → y = natIter j e n) :
    False := by
  have htow := vlambda3_iterated_self_app_crit_tower cL ej hκ_lam hjlam heM hefun cκe
  have hnM : natIter j e n ∈ vRank (succ (succ (succ lam))) := (htow n).1
  have himg := (ej.2 φ (env2 p (natIter j e n)) (env2_in hpM hnM)).mp hsat
  have henv : (fun i => app j (env2 p (natIter j e n) i)) =
      env2 p (natIter j e (n + 1)) := by
    funext i
    cases i with
    | false => rfl
    | true => exact hpfix
  rw [henv] at himg
  have heq : natIter j e (n + 1) = natIter j e n :=
    huniq (natIter j e (n + 1)) (htow (n + 1)).1 himg
  exact vlambda3_self_app_tower_pairwise_distinct
    cL ej cκ hκ_lam hjlam heM hefun cκe n (n + 1) (Nat.lt_succ_self n) heq.symm

/-! ## Section 3: Theorem Family 3 — Internal Left-Self-Distributivity of Self-Application -/

/-- **Theorem 3.1 (`vlambda3_elem_app_left_distributive`)**:
General internal left-self-distributivity for any `e, A, B ∈ V_{λ+3}` with `IsFun e A B` and
`x ∈ A`: `app (app j e) (app j x) = app j (app e x)`. -/
theorem vlambda3_elem_app_left_distributive {lam j e A B x : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (heM : e ∈ vRank (succ (succ (succ lam))))
    (hAM : A ∈ vRank (succ (succ (succ lam))))
    (hBM : B ∈ vRank (succ (succ (succ lam))))
    (hefun : IsFun e A B) (hxA : x ∈ A) :
    app (app j e) (app j x) = app j (app e x) := by
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank cL.ord.succ.succ.succ
  have hxM : x ∈ vRank (succ (succ (succ lam))) := hM _ hAM x hxA
  have hyB : app e x ∈ B := hefun.2 x hxA
  have hyM : app e x ∈ vRank (succ (succ (succ lam))) := hM _ hBM _ hyB
  have hjefun : IsFun (app j e) (app j A) (app j B) :=
    elem_pres_isFun_sa hM ej heM hAM hBM hefun
  have hop : op x (app e x) ∈ e := hefun.op_mem.mpr ⟨hxA, rfl⟩
  have hop_img : op (app j x) (app j (app e x)) ∈ app j e :=
    elem_pres_op_mem_sa hM ej hxM hyM heM hop
  exact (hjefun.op_mem.mp hop_img).2.symm

/-- **Theorem 3.2 (`vlambda3_self_app_left_distributive`)**:
For `j : V_{λ+3} ≺ V_{λ+3}`, `e ∈ V_{λ+3}` with `IsFun e lam lam`, and any `α ∈ lam`:
`app (app j e) (app j α) = app j (app e α)`. -/
theorem vlambda3_self_app_left_distributive {lam j e α : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (heM : e ∈ vRank (succ (succ (succ lam))))
    (hefun : IsFun e lam lam) (hα_lam : α ∈ lam) :
    app (app j e) (app j α) = app j (app e α) := by
  have hlamM : lam ∈ vRank (succ (succ (succ lam))) := lam_in_vlambda3_sa cL
  exact vlambda3_elem_app_left_distributive cL ej heM hlamM hlamM hefun hα_lam

end PureZFVLambdaPlusThreeSelfApplicationAndEmbeddingSpaceCliff

/-! ## Section 4: End-to-End `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.vlambda3_self_app_isFun
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j e : V, ClosedRank lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      app j lam = lam →
      e ∈ vRank (succ (succ (succ lam))) →
      IsFun e lam lam →
      IsFun (app j e) lam lam := by
  letI := m.modelsZF.interface
  intro lam j e cL ej hjlam heM hefun
  exact _root_.Bk.vlambda3_self_app_isFun cL ej hjlam heM hefun

theorem ModelsZFAxioms.vlambda3_self_app_crit_shift
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j e α : V, ClosedRank lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      app j lam = lam →
      e ∈ vRank (succ (succ (succ lam))) →
      IsFun e lam lam →
      CriticalAt e α → α ∈ lam →
      IsFun (app j e) lam lam ∧ CriticalAt (app j e) (app j α) := by
  letI := m.modelsZF.interface
  intro lam j e α cL ej hjlam heM hefun cα hα_lam
  exact _root_.Bk.vlambda3_self_app_crit_shift cL ej hjlam heM hefun cα hα_lam

theorem ModelsZFAxioms.vlambda3_self_app_moves_restriction
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ e : V, ClosedRank lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      e ∈ vRank (succ (succ (succ lam))) →
      IsFun e lam lam → CriticalAt e κ →
      app (app j e) κ = κ ∧ app e κ ≠ κ ∧ app j e ≠ e := by
  letI := m.modelsZF.interface
  intro lam j κ e cL ej cκ hκ_lam hjlam heM hefun cκe
  exact _root_.Bk.vlambda3_self_app_moves_restriction cL ej cκ hκ_lam hjlam heM hefun cκe

theorem ModelsZFAxioms.vlambda3_iterated_self_app_crit_tower
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ e : V, ClosedRank lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      κ ∈ lam → app j lam = lam →
      e ∈ vRank (succ (succ (succ lam))) →
      IsFun e lam lam → CriticalAt e κ →
      ∀ n : Nat,
        natIter j e n ∈ vRank (succ (succ (succ lam))) ∧
        IsFun (natIter j e n) lam lam ∧
        CriticalAt (natIter j e n) (natIter j κ n) ∧
        natIter j κ n ∈ lam := by
  letI := m.modelsZF.interface
  intro lam j κ e cL ej hκ_lam hjlam heM hefun cκe
  exact _root_.Bk.vlambda3_iterated_self_app_crit_tower cL ej hκ_lam hjlam heM hefun cκe

theorem ModelsZFAxioms.vlambda3_self_app_tower_pairwise_distinct
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ e : V, ClosedRank lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      e ∈ vRank (succ (succ (succ lam))) →
      IsFun e lam lam → CriticalAt e κ →
      ∀ m n : Nat, m < n → natIter j e m ≠ natIter j e n := by
  letI := m.modelsZF.interface
  intro lam j κ e cL ej cκ hκ_lam hjlam heM hefun cκe
  exact _root_.Bk.vlambda3_self_app_tower_pairwise_distinct cL ej cκ hκ_lam hjlam heM hefun cκe

theorem ModelsZFAxioms.vlambda3_no_self_app_cycle
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ e : V, ClosedRank lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      e ∈ vRank (succ (succ (succ lam))) →
      IsFun e lam lam → CriticalAt e κ →
      ∀ m n : Nat, m ≠ n → natIter j e m ≠ natIter j e n := by
  letI := m.modelsZF.interface
  intro lam j κ e cL ej cκ hκ_lam hjlam heM hefun cκe
  exact _root_.Bk.vlambda3_no_self_app_cycle cL ej cκ hκ_lam hjlam heM hefun cκe

theorem ModelsZFAxioms.vlambda3_no_j_fixed_selector_picking_emb_in_crit_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ S X e α : V, ClosedRank lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      IsCritSup lam j κ →
      S ∈ vRank (succ (succ (succ lam))) → app j S = S →
      X ∈ vRank (succ (succ (succ lam))) → app j X = X →
      e ∈ X → op X e ∈ S →
      (∀ e', op X e' ∈ S → e' = e) →
      IsFun e lam lam → CriticalAt e α → α ∈ lam → α ∉ κ → False := by
  letI := m.modelsZF.interface
  intro lam j κ S X e α cL ej cκ hκ_lam hjlam hsup hSM hSfix hXM hXfix
    heX hpick huniq hefun cα hα_lam hnotlt
  exact _root_.Bk.vlambda3_no_j_fixed_selector_picking_emb_in_crit_interval
    cL ej cκ hκ_lam hjlam hsup hSM hSfix hXM hXfix heX hpick huniq hefun cα hα_lam hnotlt

theorem ModelsZFAxioms.vlambda3_no_j_fixed_fun_selector_picking_emb_in_crit_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ S D X e α : V, ClosedRank lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      IsCritSup lam j κ →
      S ∈ vRank (succ (succ (succ lam))) → app j S = S →
      X ∈ vRank (succ (succ (succ lam))) → app j X = X →
      IsFun S D X → X ∈ D → app S X = e →
      IsFun e lam lam → CriticalAt e α → α ∈ lam → α ∉ κ → False := by
  letI := m.modelsZF.interface
  intro lam j κ S D X e α cL ej cκ hκ_lam hjlam hsup hSM hSfix hXM hXfix
    hSfun hXD happ hefun cα hα_lam hnotlt
  exact _root_.Bk.vlambda3_no_j_fixed_fun_selector_picking_emb_in_crit_interval
    cL ej cκ hκ_lam hjlam hsup hSM hSfix hXM hXfix hSfun hXD happ hefun cα hα_lam hnotlt

theorem ModelsZFAxioms.vlambda3_no_j_fixed_param_defines_self_app_term
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ e p : V, ClosedRank lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      e ∈ vRank (succ (succ (succ lam))) →
      IsFun e lam lam → CriticalAt e κ →
      p ∈ vRank (succ (succ (succ lam))) → app j p = p →
      ∀ (n : Nat) (φ : Formula Bool),
        φ.sat (vRank (succ (succ (succ lam)))) (env2 p (natIter j e n)) →
        (∀ y, y ∈ vRank (succ (succ (succ lam))) →
          φ.sat (vRank (succ (succ (succ lam)))) (env2 p y) → y = natIter j e n) →
        False := by
  letI := m.modelsZF.interface
  intro lam j κ e p cL ej cκ hκ_lam hjlam heM hefun cκe hpM hpfix n φ hsat huniq
  exact _root_.Bk.vlambda3_no_j_fixed_param_defines_self_app_term
    cL ej cκ hκ_lam hjlam heM hefun cκe hpM hpfix n φ hsat huniq

theorem ModelsZFAxioms.vlambda3_elem_app_left_distributive
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j e A B x : V, ClosedRank lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      e ∈ vRank (succ (succ (succ lam))) →
      A ∈ vRank (succ (succ (succ lam))) →
      B ∈ vRank (succ (succ (succ lam))) →
      IsFun e A B → x ∈ A →
      app (app j e) (app j x) = app j (app e x) := by
  letI := m.modelsZF.interface
  intro lam j e A B x cL ej heM hAM hBM hefun hxA
  exact _root_.Bk.vlambda3_elem_app_left_distributive cL ej heM hAM hBM hefun hxA

theorem ModelsZFAxioms.vlambda3_self_app_left_distributive
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j e α : V, ClosedRank lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      e ∈ vRank (succ (succ (succ lam))) →
      IsFun e lam lam → α ∈ lam →
      app (app j e) (app j α) = app j (app e α) := by
  letI := m.modelsZF.interface
  intro lam j e α cL ej heM hefun hα_lam
  exact _root_.Bk.vlambda3_self_app_left_distributive cL ej heM hefun hα_lam

end
end Bk
