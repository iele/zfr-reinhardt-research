import InternalExtenderAndStratificationCliff

/-!
# `j`-Fixed Filter / Ultrafilter Parity-Band Refutations, Regressive Pressing-Down
# Constancy, and Closure-Point Obstructions at `V_{λ+2} ≺ V_{λ+2}`
# (`Wave 73 Gen-183`, `LW-557`, Track XI)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `sorry`**) for an elementary embedding
`j : V_{λ+2} ≺ V_{λ+2}` (`Elementary (vRank (succ (succ lam))) j`) with `ClosedRank lam`,
`CriticalAt j κ` (`κ ∈ lam`), and `app j lam = lam`:

1. **Theorem Family 1 — Pure-`ZF` `j`-Fixed Proper Filter / Ultrafilter Parity-Band Refutations**:
   - `no_j_fixed_filter_with_disjoint_j_image`: if `U ∈ V_{λ+2}` is `j`-fixed, has no disjoint pair
     of members, and contains some `A` disjoint from `app j A`, then `False`.
   - `no_j_fixed_proper_filter_with_disjoint_j_image`: same assuming `U` is closed under binary
     intersections (`inter A B ∈ U`) and `∅ ∉ U`.
   - `elemEmb_app_sdiff`: pure first-order ZF preservation of set difference `app j (sdiff a b) =
     sdiff (app j a) (app j b)` for `a, b ∈ M`.
   - `no_j_fixed_ultrafilter_with_parity_split`: if `U ∈ V_{λ+2}` is `j`-fixed, closed under binary
     intersections, contains no subset of `κ` (`∀ B ∈ U, ¬(B ⊆ κ)`), and decides every
     `A ∈ pow lam` (`A ∈ U ∨ sdiff lam A ∈ U`), and `E ∈ pow lam` satisfies `Disjoint E (app j E)`
     and covers `[κ, λ)` (`∀ α ∈ lam, κ ⊆ α → α ∈ E ∨ α ∈ app j E`), then `False`.
   - `no_j_fixed_filter_deciding_parity_band`: same when `U` only needs to decide `E` and contain
     the tail `sdiff lam κ` (or meet `[κ, λ)` in every member).

2. **Theorem Family 2 — Pure-`ZF` `j`-Fixed Regressive / Pressing-Down Constancy & Refutations**:
   - `j_fixed_fun_commutes_with_j`: for any `j`-fixed `f ∈ V_{λ+2}` with `IsFun f D B` and
     `x ∈ D`, `app j x ∈ D` and `app j (app f x) = app f (app j x)`.
   - `j_fixed_regressive_constant_on_natIter`: if `f ∈ V_{λ+2}` is `j`-fixed with `IsFun f lam lam`
     and regressive at `κ` (`app f κ ∈ κ`), then `∀ n : Nat, app f (natIter j κ n) = app f κ`.
   - `no_j_fixed_regressive_moves_value_on_natIter`: no such `f` satisfies
     `app f (natIter j κ n) ≠ app f κ` for any `n : Nat` (in particular `app f (app j κ) ≠ app f κ`).
   - `no_j_fixed_regressive_injective_on_crit_seq`: no such `f` is injective on
     `{natIter j κ n | n : Nat}`.
   - `j_fixed_fun_value_in_crit_interval_strict_step`: under `IsCritSup lam j κ`, if `f ∈ V_{λ+2}`
     is `j`-fixed with `IsFun f lam lam` and `κ ⊆ app f κ`, then
     `∀ n : Nat, app f (natIter j κ n) ∈ app f (natIter j κ (n + 1))`.
   - `no_j_fixed_fun_value_in_crit_interval_const_on_step`: under `IsCritSup lam j κ`, no such `f`
     with `κ ⊆ app f κ` can satisfy `app f (natIter j κ n) = app f (natIter j κ (n + 1))`
     (in particular `app f (app j κ) = app f κ`).
   - `j_fixed_fun_dichotomy_at_crit`: exact dichotomy at `κ`: either `app f κ ∈ κ` and `f` is
     constant on the critical tower, or `κ ⊆ app f κ` and `f` is strictly increasing along the
     critical tower.

3. **Theorem Family 3 — Pure-`ZF` No `j`-Fixed Closure Point in `[κ, λ)`**:
   - `no_j_fixed_subset_lam_with_min_in_crit_interval`: under `IsCritSup lam j κ`, no `j`-fixed
     `C ∈ V_{λ+2}` with `C ⊆ lam` can have a least element `m ∈ [κ, λ)`.
   - `no_j_fixed_bounded_nonempty_subset_of_crit_interval`: corollary for non-empty `j`-fixed
     `C ⊆ [κ, λ)` bounded below `λ`.
   - `no_j_fixed_operator_unique_fixed_point_in_crit_interval`: under `IsCritSup lam j κ`, no
     `j`-fixed operator `g ∈ V_{λ+2}` (`IsFun g D B`) can have a unique fixed point
     `δ ∈ D ∩ [κ, λ)`.
   - `no_j_fixed_operator_unique_closure_point_in_crit_interval`: under `IsCritSup lam j κ`, no
     `j`-fixed operator `g ∈ V_{λ+2}` (`IsFun g lam lam`) can have a unique closure point
     `δ ∈ [κ, λ)` (where `δ` is a closure point of `g` iff `∀ α ∈ δ, app g α ∈ δ`).

All main theorems are lifted to `Bk.ModelsZFAxioms.*`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section PureZFReinhardtCofinalClubAndUltrapowerObstruction

variable {V : Type} [ZF V]

/-! ## Section 0: Helpers -/

private theorem ord_irrefl'' {x : V} (_ : Ord x) : x ∉ x := by
  intro hx
  have hne : up x x ≠ ∅ := fun h0 => by
    have : x ∈ up x x := mem_up.mpr (.inl rfl)
    rw [h0] at this
    exact ZF.empty_ax x this
  obtain ⟨y, hy, hm⟩ := foundation hne
  rcases mem_up.mp hy with rfl | rfl <;> exact hm y hx (mem_up.mpr (.inl rfl))

private theorem lam_in_vlambda2'' {lam : V} (cL : ClosedRank lam) :
    lam ∈ vRank (succ (succ lam)) :=
  ord_mem_vRank cL.ord.succ.succ (mem_succ.mpr (.inl (self_mem_succ lam)))

private theorem pow_lam_sub_vlambda2 {lam : V} (cL : ClosedRank lam) :
    pow lam ⊆ vRank (succ (succ lam)) := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hlam1 : pow lam ∈ vRank (succ (succ lam)) := by
    have hlam_v : lam ∈ vRank (succ lam) := ord_mem_vRank cL.ord.succ (self_mem_succ lam)
    have : pow lam ⊆ vRank (succ lam) := by
      intro X hXp
      rw [vRank_succ cL.ord, mem_pow]
      intro z hz
      exact ord_mem_vRank cL.ord (mem_pow.mp hXp z hz)
    rw [vRank_succ cL.ord.succ, mem_pow]
    exact this
  exact fun X hXp => hM _ hlam1 X hXp

private theorem natIter_ord3 {lam j κ : V}
    (cL : ClosedRank lam) (ej : Elementary (vRank (succ (succ lam))) j)
    (hκ_ord : Ord κ) (hκ_lam : κ ∈ lam) (hfix_lam : app j lam = lam) :
    ∀ n : Nat, Ord (natIter j κ n) ∧ natIter j κ n ∈ lam
  | 0 => ⟨hκ_ord, hκ_lam⟩
  | n + 1 => by
      have ⟨ho, hmem⟩ := natIter_ord3 cL ej hκ_ord hκ_lam hfix_lam n
      have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
      have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2'' cL
      have hfrag := ej.fragment hM
      have ho' : Ord (app j (natIter j κ n)) :=
        elemEmb_app_ord hM ej (hM _ hlamM _ hmem) ho
      have hmem' : app j (natIter j κ n) ∈ lam := by
        have h := (hfrag.preserves (hM _ hlamM _ hmem) hlamM).mp hmem
        rwa [hfix_lam] at h
      exact ⟨ho', hmem'⟩

end PureZFReinhardtCofinalClubAndUltrapowerObstruction

section FormulasAndHelpers

variable {V : Type} [ZF V]

/-- Helper to evaluate `diff` preservation cleanly using a 3-variable environment. -/
private def env3Sdiff (a b s : V) : Option (Option (Option Empty)) → V
  | some (some (some e)) => nomatch e
  | some (some none) => a
  | some none => b
  | none => s

private theorem env3Sdiff_in {M a b s : V} (ha : a ∈ M) (hb : b ∈ M) (hs : s ∈ M) :
    ∀ i : Option (Option (Option Empty)), env3Sdiff a b s i ∈ M
  | some (some (some e)) => nomatch e
  | some (some none) => ha
  | some none => hb
  | none => hs

private def isDiffF : Formula (Option (Option (Option Empty))) :=
  Formula.all
    (((Formula.mem none (some none)).imp
      ((Formula.mem none (some (some (some none)))).and
       (Formula.neg (Formula.mem none (some (some none)))))).and
     (((Formula.mem none (some (some (some none)))).and
       (Formula.neg (Formula.mem none (some (some none))))).imp
      (Formula.mem none (some none))))

private theorem isDiffF_sat {M a b s : V} (hM : TransSet M)
    (ha : a ∈ M) (_hb : b ∈ M) (hs : s ∈ M) :
    isDiffF.sat M (env3Sdiff a b s) ↔ s = diff a b := by
  simp only [isDiffF, Formula.sat, Formula.sat_imp, extendEnv, env3Sdiff]
  constructor
  · intro h
    apply ext
    intro z
    rw [mem_diff]
    constructor
    · intro hzs
      exact (h z (hM _ hs z hzs)).1 hzs
    · intro ⟨hza, hzb⟩
      exact (h z (hM _ ha z hza)).2 ⟨hza, hzb⟩
  · rintro rfl z _
    exact ⟨mem_diff.mp, mem_diff.mpr⟩

/-- Elementary embedding `j : M ≺ M` preserves set difference `diff a b` when
`a, b, diff a b ∈ M`. -/
theorem elemEmb_app_diff {M j a b : V}
    (hM : TransSet M) (e : Elementary M j)
    (ha : a ∈ M) (hb : b ∈ M) (hs : diff a b ∈ M) :
    app j (diff a b) = diff (app j a) (app j b) := by
  have hsat : isDiffF.sat M (env3Sdiff a b (diff a b)) :=
    (isDiffF_sat hM ha hb hs).mpr rfl
  have himg := (e.2 isDiffF (env3Sdiff a b (diff a b)) (env3Sdiff_in ha hb hs)).mp hsat
  have henv : (fun i => app j (env3Sdiff a b (diff a b) i)) =
      env3Sdiff (app j a) (app j b) (app j (diff a b)) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => rfl
      | some i =>
        cases i with
        | none => rfl
        | some e => exact nomatch e
  rw [henv] at himg
  exact (isDiffF_sat hM (e.1.app ha) (e.1.app hb) (e.1.app hs)).mp himg

/-! ## Section 1: Theorem Family 1 — Pure-`ZF` `j`-Fixed Filter / Ultrafilter Parity-Band Refutations -/

/-- **Theorem 1.1 (`no_j_fixed_filter_with_disjoint_j_image`)**:
If `U ∈ V_{λ+2}` is `j`-fixed (`app j U = U`), has no disjoint pair of members (finite
intersection property), and contains a set `A ∈ U` disjoint from `app j A`, then `False`. -/
theorem no_j_fixed_filter_with_disjoint_j_image {lam j U A : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (hUM : U ∈ vRank (succ (succ lam)))
    (hUFix : app j U = U)
    (hFIP : ∀ X Y, X ∈ U → Y ∈ U → ∃ x, x ∈ X ∧ x ∈ Y)
    (hAU : A ∈ U)
    (hdisj : ∀ x, x ∈ A → x ∈ app j A → False) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hAM : A ∈ vRank (succ (succ lam)) := hM _ hUM A hAU
  have hjAU : app j A ∈ U := by
    have h := ((ej.fragment hM).preserves hAM hUM).mp hAU
    rwa [hUFix] at h
  obtain ⟨x, hxA, hxjA⟩ := hFIP A (app j A) hAU hjAU
  exact hdisj x hxA hxjA

/-- **Theorem 1.2 (`no_j_fixed_proper_filter_with_disjoint_j_image`)**:
Proper-filter variant: if `U ∈ V_{λ+2}` is `j`-fixed, closed under binary intersections,
does not contain `∅`, and contains `A` disjoint from `app j A`, then `False`. -/
theorem no_j_fixed_proper_filter_with_disjoint_j_image {lam j U A : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (hUM : U ∈ vRank (succ (succ lam)))
    (hUFix : app j U = U)
    (hinter : ∀ X Y, X ∈ U → Y ∈ U → cap X Y ∈ U)
    (hproper : (∅ : V) ∉ U)
    (hAU : A ∈ U)
    (hdisj : ∀ x, x ∈ A → x ∈ app j A → False) :
    False := by
  refine no_j_fixed_filter_with_disjoint_j_image cL ej hUM hUFix ?_ hAU hdisj
  intro X Y hX hY
  have hXY : cap X Y ∈ U := hinter X Y hX hY
  refine Classical.byContradiction fun hnone => ?_
  have hemp : cap X Y = ∅ := by
    apply ext
    intro z
    constructor
    · intro hz
      have ⟨h1, h2⟩ := mem_cap.mp hz
      exact (hnone ⟨z, h1, h2⟩).elim
    · intro hz
      exact (ZF.empty_ax z hz).elim
  rw [hemp] at hXY
  exact hproper hXY

/-- **Theorem 1.3 (`no_j_fixed_ultrafilter_with_parity_split`)**:
No `j`-fixed ultrafilter `U ∈ V_{λ+2}` on `lam` (closed under binary intersections, containing
no subset of `κ`, and deciding every `A ∈ pow lam`) can coexist with a parity-alternating set
`E ∈ pow lam` satisfying `Disjoint E (app j E)` and covering `[κ, λ)` via `E ∪ app j E`. -/
theorem no_j_fixed_ultrafilter_with_parity_split {lam j κ U E : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (hfix_lam : app j lam = lam)
    (hUM : U ∈ vRank (succ (succ lam)))
    (hUFix : app j U = U)
    (hinter : ∀ X Y, X ∈ U → Y ∈ U → cap X Y ∈ U)
    (hproper : (∅ : V) ∉ U)
    (hultra : ∀ A, A ∈ pow lam → A ∈ U ∨ diff lam A ∈ U)
    (hnonprinc : ∀ B, B ∈ U → ¬(B ⊆ κ))
    (hEp : E ∈ pow lam)
    (hdisj : ∀ x, x ∈ E → x ∈ app j E → False)
    (hcov : ∀ α, α ∈ lam → κ ⊆ α → α ∈ E ∨ α ∈ app j E)
    (hκ_ord : Ord κ) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2'' cL
  have hEM : E ∈ vRank (succ (succ lam)) := pow_lam_sub_vlambda2 cL E hEp
  rcases hultra E hEp with hEU | hcompU
  · exact no_j_fixed_proper_filter_with_disjoint_j_image cL ej hUM hUFix hinter hproper hEU hdisj
  · have hcompM : diff lam E ∈ vRank (succ (succ lam)) :=
      pow_lam_sub_vlambda2 cL (diff lam E) (mem_pow.mpr fun z hz => (mem_diff.mp hz).1)
    have hjcompU : app j (diff lam E) ∈ U := by
      have h := ((ej.fragment hM).preserves hcompM hUM).mp hcompU
      rwa [hUFix] at h
    rw [elemEmb_app_diff hM ej hlamM hEM hcompM, hfix_lam] at hjcompU
    have hboth : cap (diff lam E) (diff lam (app j E)) ∈ U :=
      hinter _ _ hcompU hjcompU
    refine hnonprinc _ hboth ?_
    intro α hα
    have ⟨hα1, hα2⟩ := mem_cap.mp hα
    have ⟨hα_lam, hα_nE⟩ := mem_diff.mp hα1
    have ⟨_, hα_njE⟩ := mem_diff.mp hα2
    rcases (cL.ord.mem hα_lam).trichotomy hκ_ord with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hκα : κ ⊆ α := fun z hz => heq.symm ▸ hz
      rcases hcov α hα_lam hκα with hE | hjE
      · exact hα_nE hE
      · exact hα_njE hjE
    · exfalso
      have hκα : κ ⊆ α := (cL.ord.mem hα_lam).mem_subset hgt
      rcases hcov α hα_lam hκα with hE | hjE
      · exact hα_nE hE
      · exact hα_njE hjE

/-- **Theorem 1.4 (`no_j_fixed_filter_deciding_parity_band`)**:
Sharpened version: `U ∈ V_{λ+2}` need only decide the single parity-band set `E ∈ pow lam`,
be closed under binary intersections, be proper (`∅ ∉ U`), and contain `diff lam κ`. -/
theorem no_j_fixed_filter_deciding_parity_band {lam j κ U E : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (hfix_lam : app j lam = lam)
    (hUM : U ∈ vRank (succ (succ lam)))
    (hUFix : app j U = U)
    (hinter : ∀ X Y, X ∈ U → Y ∈ U → cap X Y ∈ U)
    (hproper : (∅ : V) ∉ U)
    (hdec : E ∈ U ∨ diff lam E ∈ U)
    (htail : diff lam κ ∈ U)
    (hEp : E ∈ pow lam)
    (hdisj : ∀ x, x ∈ E → x ∈ app j E → False)
    (hcov : ∀ α, α ∈ lam → κ ⊆ α → α ∈ E ∨ α ∈ app j E)
    (hκ_ord : Ord κ) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2'' cL
  have hEM : E ∈ vRank (succ (succ lam)) := pow_lam_sub_vlambda2 cL E hEp
  rcases hdec with hEU | hcompU
  · exact no_j_fixed_proper_filter_with_disjoint_j_image cL ej hUM hUFix hinter hproper hEU hdisj
  · have hcompM : diff lam E ∈ vRank (succ (succ lam)) :=
      pow_lam_sub_vlambda2 cL (diff lam E) (mem_pow.mpr fun z hz => (mem_diff.mp hz).1)
    have hjcompU : app j (diff lam E) ∈ U := by
      have h := ((ej.fragment hM).preserves hcompM hUM).mp hcompU
      rwa [hUFix] at h
    rw [elemEmb_app_diff hM ej hlamM hEM hcompM, hfix_lam] at hjcompU
    have h12 : cap (diff lam E) (diff lam (app j E)) ∈ U :=
      hinter _ _ hcompU hjcompU
    have h123 : cap (cap (diff lam E) (diff lam (app j E))) (diff lam κ) ∈ U :=
      hinter _ _ h12 htail
    have hemp : cap (cap (diff lam E) (diff lam (app j E))) (diff lam κ) = ∅ := by
      apply ext
      intro α
      constructor
      · intro hα
        have ⟨hα12, hαt⟩ := mem_cap.mp hα
        have ⟨hα1, hα2⟩ := mem_cap.mp hα12
        have ⟨hα_lam, hα_nE⟩ := mem_diff.mp hα1
        have ⟨_, hα_njE⟩ := mem_diff.mp hα2
        have ⟨_, hα_nκ⟩ := mem_diff.mp hαt
        have hκα : κ ⊆ α := by
          rcases (cL.ord.mem hα_lam).trichotomy hκ_ord with hlt | heq | hgt
          · exact (hα_nκ hlt).elim
          · intro z hz; exact heq.symm ▸ hz
          · exact (cL.ord.mem hα_lam).mem_subset hgt
        rcases hcov α hα_lam hκα with hE | hjE
        · exact (hα_nE hE).elim
        · exact (hα_njE hjE).elim
      · intro hα
        exact (ZF.empty_ax α hα).elim
    rw [hemp] at h123
    exact hproper h123

/-! ## Section 2: Theorem Family 2 — Pure-`ZF` `j`-Fixed Regressive Pressing-Down Constancy -/

/-- **Theorem 2.1 (`j_fixed_fun_commutes_with_j`)**:
If `f ∈ V_{λ+2}` is `j`-fixed (`app j f = f`) with `IsFun f D B`, then for every `x ∈ D`,
`app j x ∈ D` and `app j (app f x) = app f (app j x)`. -/
theorem j_fixed_fun_commutes_with_j {lam j f D B x : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f D B)
    (hxD : x ∈ D) :
    app j x ∈ D ∧ app j (app f x) = app f (app j x) := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hop : op x (app f x) ∈ f := hfun.op_mem.mpr ⟨hxD, rfl⟩
  have hopM : op x (app f x) ∈ vRank (succ (succ lam)) := hM _ hfM _ hop
  have himg := ((ej.fragment hM).preserves hopM hfM).mp hop
  rw [elemEmb_app_op hM ej hopM, hfFix] at himg
  exact hfun.op_mem.mp himg

/-- **Theorem 2.2 (`j_fixed_regressive_constant_on_natIter`)**:
Pure-`ZF` pressing-down constancy on the critical tower: if `f ∈ V_{λ+2}` is `j`-fixed with
`IsFun f lam lam` and regressive at `κ` (`app f κ ∈ κ`), then
`∀ n : Nat, app f (natIter j κ n) = app f κ`. -/
theorem j_fixed_regressive_constant_on_natIter {lam j κ f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f lam lam)
    (hreg : app f κ ∈ κ) :
    ∀ n : Nat, app f (natIter j κ n) = app f κ
  | 0 => rfl
  | n + 1 => by
      have ih := j_fixed_regressive_constant_on_natIter cL ej cκ hκ_lam hfix_lam hfM hfFix hfun hreg n
      have hmem := (natIter_ord3 cL ej cκ.1 hκ_lam hfix_lam n).2
      have hcomm := (j_fixed_fun_commutes_with_j cL ej hfM hfFix hfun hmem).2
      change app f (app j (natIter j κ n)) = app f κ
      rw [← hcomm, ih]
      exact cκ.2.2 (app f κ) hreg

/-- **Theorem 2.3 (`no_j_fixed_regressive_moves_value_on_natIter`)**:
No `j`-fixed `f : lam → lam` in `V_{λ+2}` with `app f κ ∈ κ` can satisfy
`app f (natIter j κ n) ≠ app f κ` for any `n : Nat`. -/
theorem no_j_fixed_regressive_moves_value_on_natIter {lam j κ f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f lam lam)
    (hreg : app f κ ∈ κ)
    (n : Nat)
    (hne : app f (natIter j κ n) ≠ app f κ) :
    False :=
  hne (j_fixed_regressive_constant_on_natIter cL ej cκ hκ_lam hfix_lam hfM hfFix hfun hreg n)

/-- **Theorem 2.4 (`no_j_fixed_regressive_injective_on_crit_seq`)**:
No `j`-fixed `f : lam → lam` in `V_{λ+2}` with `app f κ ∈ κ` can be injective on
`{natIter j κ n | n : Nat}` (in fact even `app f (app j κ) ≠ app f κ` is impossible). -/
theorem no_j_fixed_regressive_injective_on_crit_seq {lam j κ f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f lam lam)
    (hreg : app f κ ∈ κ)
    (hinj : ∀ m n : Nat, app f (natIter j κ m) = app f (natIter j κ n) → m = n) :
    False := by
  have heq : app f (natIter j κ 1) = app f (natIter j κ 0) :=
    j_fixed_regressive_constant_on_natIter cL ej cκ hκ_lam hfix_lam hfM hfFix hfun hreg 1
  exact Nat.one_ne_zero (hinj 1 0 heq)

/-- **Theorem 2.5 (`j_fixed_fun_value_in_crit_interval_strict_step`)**:
Under `IsCritSup lam j κ`, if `f ∈ V_{λ+2}` is `j`-fixed with `IsFun f lam lam` and
`κ ⊆ app f κ`, then `app f (natIter j κ n)` lies in `[κ, λ)` and strictly increases at every
step: `app f (natIter j κ n) ∈ app f (natIter j κ (n + 1))`. -/
theorem j_fixed_fun_value_in_crit_interval_strict_step {lam j κ f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f lam lam)
    (hge : κ ⊆ app f κ) :
    ∀ n : Nat,
      κ ⊆ app f (natIter j κ n) ∧
      app f (natIter j κ n) ∈ app f (natIter j κ (n + 1))
  | 0 => by
      have hval_lam : app f κ ∈ lam := hfun.app hκ_lam
      have hlt : app f κ ∈ app j (app f κ) :=
        elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup hval_lam hge
      have hcomm := (j_fixed_fun_commutes_with_j cL ej hfM hfFix hfun hκ_lam).2
      rw [hcomm] at hlt
      exact ⟨hge, hlt⟩
  | n + 1 => by
      have ⟨hge_n, hstep_n⟩ :=
        j_fixed_fun_value_in_crit_interval_strict_step cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hge n
      have hn1_lam : natIter j κ (n + 1) ∈ lam :=
        (natIter_ord3 cL ej cκ.1 hκ_lam hfix_lam (n + 1)).2
      have hval_lam : app f (natIter j κ (n + 1)) ∈ lam := hfun.app hn1_lam
      have hval_ord : Ord (app f (natIter j κ (n + 1))) := cL.ord.mem hval_lam
      have hge_n1 : κ ⊆ app f (natIter j κ (n + 1)) := fun z hz =>
        hval_ord.1 _ hstep_n z (hge_n z hz)
      have hlt : app f (natIter j κ (n + 1)) ∈ app j (app f (natIter j κ (n + 1))) :=
        elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup hval_lam hge_n1
      have hcomm := (j_fixed_fun_commutes_with_j cL ej hfM hfFix hfun hn1_lam).2
      rw [hcomm] at hlt
      exact ⟨hge_n1, hlt⟩

/-- **Theorem 2.6 (`no_j_fixed_fun_value_in_crit_interval_const_on_step`)**:
Under `IsCritSup lam j κ`, no `j`-fixed `f : lam → lam` in `V_{λ+2}` with `κ ⊆ app f κ` can
satisfy `app f (natIter j κ n) = app f (natIter j κ (n + 1))` for any `n : Nat`. -/
theorem no_j_fixed_fun_value_in_crit_interval_const_on_step {lam j κ f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f lam lam)
    (hge : κ ⊆ app f κ)
    (n : Nat)
    (heq : app f (natIter j κ n) = app f (natIter j κ (n + 1))) :
    False := by
  have hstep := (j_fixed_fun_value_in_crit_interval_strict_step
    cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hge n).2
  rw [heq] at hstep
  have hn1_lam := (natIter_ord3 cL ej cκ.1 hκ_lam hfix_lam (n + 1)).2
  exact ord_irrefl'' (cL.ord.mem (hfun.app hn1_lam)) hstep

/-- **Theorem 2.7 (`j_fixed_fun_dichotomy_at_crit`)**:
Under `IsCritSup lam j κ`, every `j`-fixed `f : lam → lam` in `V_{λ+2}` obeys a sharp dichotomy:
either `app f κ ∈ κ` and `f` is constant along the entire critical sequence, or `κ ⊆ app f κ`
and `f` is strictly increasing along the entire critical sequence. -/
theorem j_fixed_fun_dichotomy_at_crit {lam j κ f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hfFix : app j f = f)
    (hfun : IsFun f lam lam) :
    (app f κ ∈ κ ∧ ∀ n : Nat, app f (natIter j κ n) = app f κ) ∨
    (κ ⊆ app f κ ∧ ∀ n : Nat, app f (natIter j κ n) ∈ app f (natIter j κ (n + 1))) := by
  have hval_lam : app f κ ∈ lam := hfun.app hκ_lam
  have hval_ord : Ord (app f κ) := cL.ord.mem hval_lam
  rcases hval_ord.trichotomy cκ.1 with hlt | heq | hgt
  · exact .inl ⟨hlt, j_fixed_regressive_constant_on_natIter
      cL ej cκ hκ_lam hfix_lam hfM hfFix hfun hlt⟩
  · have hge : κ ⊆ app f κ := fun z hz => heq.symm ▸ hz
    exact .inr ⟨hge, fun n => (j_fixed_fun_value_in_crit_interval_strict_step
      cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hge n).2⟩
  · have hge : κ ⊆ app f κ := hval_ord.mem_subset hgt
    exact .inr ⟨hge, fun n => (j_fixed_fun_value_in_crit_interval_strict_step
      cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hge n).2⟩

/-! ## Section 3: Theorem Family 3 — Pure-`ZF` No `j`-Fixed Closure Point in `[κ, λ)` -/

/-- **Theorem 3.1 (`no_j_fixed_subset_lam_with_min_in_crit_interval`)**:
Under `IsCritSup lam j κ`, no `j`-fixed `C ∈ V_{λ+2}` with `C ⊆ lam` can have its least element
in `[κ, λ)` (even if `C` is not assumed to be entirely contained in `[κ, λ)` — though of course
having its least element `≥ κ` implies `C ⊆ [κ, λ)`). -/
theorem no_j_fixed_subset_lam_with_min_in_crit_interval {lam j κ C m : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hCM : C ∈ vRank (succ (succ lam)))
    (hCFix : app j C = C)
    (hC_sub : C ⊆ lam)
    (hmC : m ∈ C)
    (hmin : ∀ y, y ∈ C → y ∉ m)
    (hκm : κ ⊆ m) :
    False := by
  have hne : C ≠ ∅ := fun h0 => by rw [h0] at hmC; exact ZF.empty_ax m hmC
  obtain ⟨m', hm'C, hm'_lt_κ, hmin'⟩ :=
    j_fixed_nonempty_ord_subset_min_below_crit cL ej cκ hκ_lam hfix_lam hsup hCM hCFix hC_sub hne
  exact hmin m' hm'C (hκm m' hm'_lt_κ)

/-- **Theorem 3.2 (`no_j_fixed_bounded_nonempty_subset_of_crit_interval`)**:
Under `IsCritSup lam j κ`, no `j`-fixed non-empty `C ∈ V_{λ+2}` bounded below `lam`
(`∃ β ∈ lam, C ⊆ β`) can satisfy `C ⊆ [κ, λ)`. -/
theorem no_j_fixed_bounded_nonempty_subset_of_crit_interval {lam j κ C β : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hCM : C ∈ vRank (succ (succ lam)))
    (hCFix : app j C = C)
    (hβ_lam : β ∈ lam)
    (hC_bdd : C ⊆ β)
    (hC_ge : ∀ α, α ∈ C → κ ⊆ α)
    (hC_ne : C ≠ ∅) :
    False := by
  have hC_sub : C ⊆ lam := fun α hα => cL.ord.1 β hβ_lam α (hC_bdd α hα)
  exact no_j_fixed_nonempty_subset_of_crit_interval
    cL ej cκ hκ_lam hfix_lam hsup hCM hCFix hC_sub hC_ge hC_ne

/-- **Theorem 3.3 (`no_j_fixed_operator_unique_fixed_point_in_crit_interval`)**:
Under `IsCritSup lam j κ`, no `j`-fixed operator `g ∈ V_{λ+2}` (`IsFun g D B`) can have a
unique fixed point `δ ∈ D ∩ [κ, λ)`. -/
theorem no_j_fixed_operator_unique_fixed_point_in_crit_interval {lam j κ g D B δ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hgM : g ∈ vRank (succ (succ lam)))
    (hgFix : app j g = g)
    (hfun : IsFun g D B)
    (hδD : δ ∈ D)
    (hδ_lam : δ ∈ lam)
    (hκδ : κ ⊆ δ)
    (hfp : app g δ = δ)
    (huniq : ∀ α, α ∈ D → α ∈ lam → app g α = α → α = δ) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2'' cL
  have hδM : δ ∈ vRank (succ (succ lam)) := hM _ hlamM δ hδ_lam
  have ⟨hjδD, hcomm⟩ := j_fixed_fun_commutes_with_j cL ej hgM hgFix hfun hδD
  have hjδ_lam : app j δ ∈ lam := by
    have h := ((ej.fragment hM).preserves hδM hlamM).mp hδ_lam
    rwa [hfix_lam] at h
  have hjδ_fp : app g (app j δ) = app j δ := by
    rw [← hcomm, hfp]
  have hjδ_eq : app j δ = δ := huniq (app j δ) hjδD hjδ_lam hjδ_fp
  have hlt : δ ∈ app j δ :=
    elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup hδ_lam hκδ
  rw [hjδ_eq] at hlt
  exact ord_irrefl'' (cL.ord.mem hδ_lam) hlt

/-- Pure first-order formula expressing `∀ α ∈ x, ∀ y, op α y ∈ g → y ∈ x` inside a transitive
set `M` (i.e. `x` is a closure point of the function `g`). -/
private def isClosurePtFormula : Formula (AddVars 2 Empty) :=
  Formula.all ((Formula.mem none (some none)).imp
    (Formula.all ((opMemFormula (some (some (some none))) (some none) none).imp
      (Formula.mem none (some (some none))))))

private theorem isClosurePtFormula_sat {M g x : V} (hM : TransSet M)
    (hgM : g ∈ M) (hxM : x ∈ M) :
    isClosurePtFormula.sat M (env2Add g x) ↔
      ∀ α, α ∈ x → ∀ y, op α y ∈ g → y ∈ x := by
  simp only [isClosurePtFormula, Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · intro h α hαx y hop
    have hαM : α ∈ M := hM _ hxM α hαx
    have hopM : op α y ∈ M := hM _ hgM _ hop
    have hyM : y ∈ M := by
      have h1 : up α y ∈ op α y := mem_up.mpr (.inr rfl)
      have h2 : y ∈ up α y := mem_up.mpr (.inr rfl)
      exact hM _ (hM _ hopM _ h1) y h2
    exact h α hαM hαx y hyM
      ((opMemFormula_sat hM (some (some (some none))) (some none) none
        (extendEnv (extendEnv (env2Add g x) α) y) hgM hαM hyM).mpr hop)
  · intro h α hαM hαx y hyM hop
    exact h α hαx y
      ((opMemFormula_sat hM (some (some (some none))) (some none) none
        (extendEnv (extendEnv (env2Add g x) α) y) hgM hαM hyM).mp hop)

/-- **Theorem 3.4 (`no_j_fixed_operator_unique_closure_point_in_crit_interval`)**:
Under `IsCritSup lam j κ`, no `j`-fixed operator `g ∈ V_{λ+2}` (`IsFun g lam lam`) can have a
unique closure point `δ ∈ [κ, λ)` (where `δ` is a closure point of `g` iff `∀ α ∈ δ, app g α ∈ δ`). -/
theorem no_j_fixed_operator_unique_closure_point_in_crit_interval {lam j κ g δ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hgM : g ∈ vRank (succ (succ lam)))
    (hgFix : app j g = g)
    (hfun : IsFun g lam lam)
    (hδ_lam : δ ∈ lam)
    (hκδ : κ ⊆ δ)
    (hcl : ∀ α, α ∈ δ → app g α ∈ δ)
    (huniq : ∀ γ, γ ∈ lam → (∀ α, α ∈ γ → app g α ∈ γ) → γ = δ) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2'' cL
  have hδM : δ ∈ vRank (succ (succ lam)) := hM _ hlamM δ hδ_lam
  have hsat : isClosurePtFormula.sat (vRank (succ (succ lam))) (env2Add g δ) := by
    rw [isClosurePtFormula_sat hM hgM hδM]
    intro α hαδ y hop
    have heq := (hfun.op_mem.mp hop).2
    rw [heq]
    exact hcl α hαδ
  have himg := (ej.2 isClosurePtFormula (env2Add g δ) (env2Add_in hgM hδM)).mp hsat
  have henv : (fun i => app j (env2Add g δ i)) = env2Add g (app j δ) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => exact hgFix
      | some e => exact nomatch e
  rw [henv] at himg
  have hjδ_lam : app j δ ∈ lam := by
    have h := ((ej.fragment hM).preserves hδM hlamM).mp hδ_lam
    rwa [hfix_lam] at h
  have hjδM : app j δ ∈ vRank (succ (succ lam)) := hM _ hlamM _ hjδ_lam
  have hjδ_cl : ∀ α, α ∈ app j δ → app g α ∈ app j δ := by
    have hraw := (isClosurePtFormula_sat hM hgM hjδM).mp himg
    intro α hα
    have hα_lam : α ∈ lam := cL.ord.1 (app j δ) hjδ_lam α hα
    exact hraw α hα (app g α) (hfun.op_mem.mpr ⟨hα_lam, rfl⟩)
  have hjδ_eq : app j δ = δ := huniq (app j δ) hjδ_lam hjδ_cl
  have hlt : δ ∈ app j δ :=
    elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup hδ_lam hκδ
  rw [hjδ_eq] at hlt
  exact ord_irrefl'' (cL.ord.mem hδ_lam) hlt

end FormulasAndHelpers

/-! ## Section 4: `Bk.ModelsZFAxioms` Lifted Theorems -/

theorem ModelsZFAxioms.no_j_fixed_filter_with_disjoint_j_image
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j U A : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      U ∈ vRank (succ (succ lam)) → app j U = U →
      (∀ X Y, X ∈ U → Y ∈ U → ∃ x, x ∈ X ∧ x ∈ Y) →
      A ∈ U → (∀ x, x ∈ A → x ∈ app j A → False) →
      False := by
  letI := m.modelsZF.interface
  intro lam j U A cL ej hUM hUFix hFIP hAU hdisj
  exact _root_.Bk.no_j_fixed_filter_with_disjoint_j_image cL ej hUM hUFix hFIP hAU hdisj

theorem ModelsZFAxioms.no_j_fixed_proper_filter_with_disjoint_j_image
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j U A : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      U ∈ vRank (succ (succ lam)) → app j U = U →
      (∀ X Y, X ∈ U → Y ∈ U → cap X Y ∈ U) →
      (∅ : V) ∉ U → A ∈ U → (∀ x, x ∈ A → x ∈ app j A → False) →
      False := by
  letI := m.modelsZF.interface
  intro lam j U A cL ej hUM hUFix hinter hproper hAU hdisj
  exact _root_.Bk.no_j_fixed_proper_filter_with_disjoint_j_image
    cL ej hUM hUFix hinter hproper hAU hdisj

theorem ModelsZFAxioms.no_j_fixed_ultrafilter_with_parity_split
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ U E : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      app j lam = lam →
      U ∈ vRank (succ (succ lam)) → app j U = U →
      (∀ X Y, X ∈ U → Y ∈ U → cap X Y ∈ U) →
      (∅ : V) ∉ U →
      (∀ A, A ∈ pow lam → A ∈ U ∨ diff lam A ∈ U) →
      (∀ B, B ∈ U → ¬(B ⊆ κ)) →
      E ∈ pow lam →
      (∀ x, x ∈ E → x ∈ app j E → False) →
      (∀ α, α ∈ lam → κ ⊆ α → α ∈ E ∨ α ∈ app j E) →
      Ord κ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ U E cL ej hfix_lam hUM hUFix hinter hproper hultra hnonprinc hEp hdisj hcov hκ_ord
  exact _root_.Bk.no_j_fixed_ultrafilter_with_parity_split
    cL ej hfix_lam hUM hUFix hinter hproper hultra hnonprinc hEp hdisj hcov hκ_ord

theorem ModelsZFAxioms.no_j_fixed_filter_deciding_parity_band
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ U E : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      app j lam = lam →
      U ∈ vRank (succ (succ lam)) → app j U = U →
      (∀ X Y, X ∈ U → Y ∈ U → cap X Y ∈ U) →
      (∅ : V) ∉ U →
      (E ∈ U ∨ diff lam E ∈ U) →
      diff lam κ ∈ U →
      E ∈ pow lam →
      (∀ x, x ∈ E → x ∈ app j E → False) →
      (∀ α, α ∈ lam → κ ⊆ α → α ∈ E ∨ α ∈ app j E) →
      Ord κ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ U E cL ej hfix_lam hUM hUFix hinter hproper hdec htail hEp hdisj hcov hκ_ord
  exact _root_.Bk.no_j_fixed_filter_deciding_parity_band
    cL ej hfix_lam hUM hUFix hinter hproper hdec htail hEp hdisj hcov hκ_ord

theorem ModelsZFAxioms.j_fixed_regressive_constant_on_natIter
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f lam lam → app f κ ∈ κ →
      ∀ n : Nat, app f (natIter j κ n) = app f κ := by
  letI := m.modelsZF.interface
  intro lam j κ f cL ej cκ hκ_lam hfix_lam hfM hfFix hfun hreg n
  exact _root_.Bk.j_fixed_regressive_constant_on_natIter
    cL ej cκ hκ_lam hfix_lam hfM hfFix hfun hreg n

theorem ModelsZFAxioms.no_j_fixed_regressive_injective_on_crit_seq
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f lam lam → app f κ ∈ κ →
      (∀ m n : Nat, app f (natIter j κ m) = app f (natIter j κ n) → m = n) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ f cL ej cκ hκ_lam hfix_lam hfM hfFix hfun hreg hinj
  exact _root_.Bk.no_j_fixed_regressive_injective_on_crit_seq
    cL ej cκ hκ_lam hfix_lam hfM hfFix hfun hreg hinj

theorem ModelsZFAxioms.j_fixed_fun_value_in_crit_interval_strict_step
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f lam lam → κ ⊆ app f κ →
      ∀ n : Nat,
        κ ⊆ app f (natIter j κ n) ∧
        app f (natIter j κ n) ∈ app f (natIter j κ (n + 1)) := by
  letI := m.modelsZF.interface
  intro lam j κ f cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hge n
  exact _root_.Bk.j_fixed_fun_value_in_crit_interval_strict_step
    cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hge n

theorem ModelsZFAxioms.no_j_fixed_fun_value_in_crit_interval_const_on_step
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f lam lam → κ ⊆ app f κ →
      ∀ n : Nat, app f (natIter j κ n) = app f (natIter j κ (n + 1)) → False := by
  letI := m.modelsZF.interface
  intro lam j κ f cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hge n heq
  exact _root_.Bk.no_j_fixed_fun_value_in_crit_interval_const_on_step
    cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun hge n heq

theorem ModelsZFAxioms.j_fixed_fun_dichotomy_at_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      f ∈ vRank (succ (succ lam)) → app j f = f →
      IsFun f lam lam →
      (app f κ ∈ κ ∧ ∀ n : Nat, app f (natIter j κ n) = app f κ) ∨
      (κ ⊆ app f κ ∧ ∀ n : Nat, app f (natIter j κ n) ∈ app f (natIter j κ (n + 1))) := by
  letI := m.modelsZF.interface
  intro lam j κ f cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun
  exact _root_.Bk.j_fixed_fun_dichotomy_at_crit
    cL ej cκ hκ_lam hfix_lam hsup hfM hfFix hfun

theorem ModelsZFAxioms.no_j_fixed_subset_lam_with_min_in_crit_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ C m₀ : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      C ∈ vRank (succ (succ lam)) → app j C = C →
      C ⊆ lam → m₀ ∈ C → (∀ y, y ∈ C → y ∉ m₀) → κ ⊆ m₀ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ C m₀ cL ej cκ hκ_lam hfix_lam hsup hCM hCFix hC_sub hmC hmin hκm
  exact _root_.Bk.no_j_fixed_subset_lam_with_min_in_crit_interval
    cL ej cκ hκ_lam hfix_lam hsup hCM hCFix hC_sub hmC hmin hκm

theorem ModelsZFAxioms.no_j_fixed_bounded_nonempty_subset_of_crit_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ C β : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      C ∈ vRank (succ (succ lam)) → app j C = C →
      β ∈ lam → C ⊆ β → (∀ α, α ∈ C → κ ⊆ α) → C ≠ ∅ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ C β cL ej cκ hκ_lam hfix_lam hsup hCM hCFix hβ_lam hC_bdd hC_ge hC_ne
  exact _root_.Bk.no_j_fixed_bounded_nonempty_subset_of_crit_interval
    cL ej cκ hκ_lam hfix_lam hsup hCM hCFix hβ_lam hC_bdd hC_ge hC_ne

theorem ModelsZFAxioms.no_j_fixed_operator_unique_fixed_point_in_crit_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ g D B δ : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      g ∈ vRank (succ (succ lam)) → app j g = g →
      IsFun g D B → δ ∈ D → δ ∈ lam → κ ⊆ δ → app g δ = δ →
      (∀ α, α ∈ D → α ∈ lam → app g α = α → α = δ) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ g D B δ cL ej cκ hκ_lam hfix_lam hsup hgM hgFix hfun hδD hδ_lam hκδ hfp huniq
  exact _root_.Bk.no_j_fixed_operator_unique_fixed_point_in_crit_interval
    cL ej cκ hκ_lam hfix_lam hsup hgM hgFix hfun hδD hδ_lam hκδ hfp huniq

theorem ModelsZFAxioms.no_j_fixed_operator_unique_closure_point_in_crit_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ g δ : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      g ∈ vRank (succ (succ lam)) → app j g = g →
      IsFun g lam lam → δ ∈ lam → κ ⊆ δ →
      (∀ α, α ∈ δ → app g α ∈ δ) →
      (∀ γ, γ ∈ lam → (∀ α, α ∈ γ → app g α ∈ γ) → γ = δ) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ g δ cL ej cκ hκ_lam hfix_lam hsup hgM hgFix hfun hδ_lam hκδ hcl huniq
  exact _root_.Bk.no_j_fixed_operator_unique_closure_point_in_crit_interval
    cL ej cκ hκ_lam hfix_lam hsup hgM hgFix hfun hδ_lam hκδ hcl huniq

end
end Bk
