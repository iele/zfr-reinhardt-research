import ChoicelessPartitionAndKunenOmegaSequenceCliff
import LaverCritSpectrumAndVLambdaPlusOneCliff

/-!
# Internal `j`-Fixed Extenders, Choiceless Stratification, and Fixed-Parameter
# Critical-Sequence Obstructions at `V_{λ+2} ≺ V_{λ+2}` (`Wave 72 Gen-182`, `LW-554`, Track X)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `sorry`**) for an elementary embedding
`j : V_{λ+2} ≺ V_{λ+2}` (`Elementary (vRank (succ (succ lam))) j`) with `ClosedRank lam`,
`CriticalAt j κ` (`κ ∈ lam`), and `app j lam = lam`:

1. **Theorem Family 1 — Internal `j`-Fixed Extender / Ultrapower Self-Fixation Cliffs**:
   - `fixed_param_unique_def_is_fixed`: any element of a transitive set `M` uniquely definable
     in `(M, ∈)` from a `j`-fixed parameter `p ∈ M` is fixed by `j`.
   - `no_j_fixed_extender_specifying_moved_ord`: no `j`-fixed `E ∈ V_{λ+2}` uniquely specifies
     an ordinal `α ∈ lam` moved by `j` (`app j α ≠ α`).
   - `no_j_fixed_extender_with_crit_kappa`: no `j`-fixed internal function/extender
     `E ∈ V_{λ+2}` with domain `lam` (fixing ordinals below `κ` and moving `κ`) can have
     critical point `κ`.
   - `no_j_fixed_internal_extender_on_dom`: generalized version for any `j`-fixed domain `D`
     containing `lam` (e.g., `D = vRank (succ lam)`).
   - `no_j_fixed_extender_specifying_crit_in_interval`: under `IsCritSup lam j κ`, no `j`-fixed
     `E ∈ V_{λ+2}` uniquely specifies any ordinal `α ∈ [κ, λ)`.

2. **Theorem Family 2 — Choiceless `j`-Fixed `λ`-Stratification / Covering Cliffs on `V_{λ+1}`**:
   - `no_surjection_to_pow`: pure-`ZF` Cantor diagonalization (`IsFun F A (pow A)` cannot be
     surjective onto `pow A`).
   - `no_injection_pow_to_self`: pure-`ZF` choiceless `desc`-inversion proving no injection
     `G : pow A → A` exists (hence no injection `V_{λ+1} ↪ lam`).
   - `no_injection_vlambda1_to_lam`: corollary refuting any injection `G : V_{λ+1} → lam`.
   - `no_j_fixed_selector_picking_moved_ord`: no `j`-fixed selector/function `S ∈ V_{λ+2}` can
     map a `j`-fixed set `X ∈ V_{λ+2}` to an ordinal moved by `j` (in particular `κ`).
   - `no_j_fixed_selector_on_crit_interval_subset`: under `IsCritSup lam j κ`, no `j`-fixed
     selector `S ∈ V_{λ+2}` can pick an element from any `j`-fixed `X ⊆ [κ, λ)`.
   - `no_j_fixed_omega_seq_cover_hits_crit_on_range`: choiceless `desc`-pullback cliff for
     `j`-fixed `F : (ω^V → lam) → lam` hitting `κ` on any `s : ω^V → j''lam`.

3. **Theorem Family 3 — Fixed-Parameter Definable Critical-Sequence Obstructions**:
   - `no_j_fixed_param_defines_kappa`: no `j`-fixed `p ∈ V_{λ+2}` uniquely defines `κ`.
   - `no_j_fixed_param_defines_natIter`: for every `n : Nat`, no `j`-fixed `p ∈ V_{λ+2}` uniquely
     defines `natIter j κ n` in `(V_{λ+2}, ∈)`.
   - `j_fixed_nonempty_ord_subset_min_fixed`: for any `j`-fixed non-empty `A ⊆ lam` in `V_{λ+2}`,
     its least element `m` is fixed by `j`.
   - `j_fixed_nonempty_ord_subset_min_below_crit`: under `IsCritSup lam j κ`, the least element
     of any `j`-fixed non-empty `A ⊆ lam` in `V_{λ+2}` lies strictly below `κ` (`m ∈ κ`).
   - `no_j_fixed_nonempty_subset_of_crit_interval`: under `IsCritSup lam j κ`, no `j`-fixed
     non-empty `A ∈ V_{λ+2}` satisfies `A ⊆ [κ, λ)`.
   - `no_j_fixed_param_def_nonempty_subset_of_crit_interval`: same when `A` is uniquely defined
     in `(V_{λ+2}, ∈)` from a `j`-fixed parameter `p ∈ V_{λ+2}`.
   - `no_j_fixed_param_def_moved_ord`: under `IsCritSup lam j κ`, no `j`-fixed `p ∈ V_{λ+2}`
     uniquely defines any ordinal `α ∈ [κ, λ)` in `(V_{λ+2}, ∈)`.

All main theorems are lifted to `Bk.ModelsZFAxioms.*`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section Definitions

variable {V : Type} [ZF V]

/-- `lam` is the supremum of the critical sequence `natIter j κ n` (`n : Nat`). -/
def IsCritSup (lam j κ : V) : Prop :=
  ∀ α, α ∈ lam → ∃ n : Nat, α ∈ natIter j κ n

end Definitions

section PureZFInternalExtenderAndStratificationCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Helpers -/

private theorem ord_irrefl' {x : V} (_ : Ord x) : x ∉ x := by
  intro hx
  have hne : up x x ≠ ∅ := fun h0 => by
    have : x ∈ up x x := mem_up.mpr (.inl rfl)
    rw [h0] at this
    exact ZF.empty_ax x this
  obtain ⟨y, hy, hm⟩ := foundation hne
  rcases mem_up.mp hy with rfl | rfl <;> exact hm y hx (mem_up.mpr (.inl rfl))

private theorem lam_in_vlambda2' {lam : V} (cL : ClosedRank lam) :
    lam ∈ vRank (succ (succ lam)) :=
  ord_mem_vRank cL.ord.succ.succ (mem_succ.mpr (.inl (self_mem_succ lam)))

private theorem elem_ord_lt_app_of_ne {M j α : V}
    (hM : TransSet M) (e : Elementary M j) (hαM : α ∈ M) (hα : Ord α)
    (hne : app j α ≠ α) : α ∈ app j α := by
  have hsub : α ⊆ app j α := elemEmb_ord_subset_image hM e hαM hα
  have hjα : Ord (app j α) := elemEmb_app_ord hM e hαM hα
  rcases hα.trichotomy hjα with hlt | heq | hgt
  · exact hlt
  · exact (hne heq.symm).elim
  · exact (ord_irrefl' hjα (hsub (app j α) hgt)).elim

private theorem natIter_ord2 {lam j κ : V}
    (cL : ClosedRank lam) (ej : Elementary (vRank (succ (succ lam))) j)
    (hκ_ord : Ord κ) (hκ_lam : κ ∈ lam) (hfix_lam : app j lam = lam) :
    ∀ n : Nat, Ord (natIter j κ n) ∧ natIter j κ n ∈ lam
  | 0 => ⟨hκ_ord, hκ_lam⟩
  | n + 1 => by
      have ⟨ho, hmem⟩ := natIter_ord2 cL ej hκ_ord hκ_lam hfix_lam n
      have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
      have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2' cL
      have hfrag := ej.fragment hM
      have ho' : Ord (app j (natIter j κ n)) :=
        elemEmb_app_ord hM ej (hM _ hlamM _ hmem) ho
      have hmem' : app j (natIter j κ n) ∈ lam := by
        have h := (hfrag.preserves (hM _ hlamM _ hmem) hlamM).mp hmem
        rwa [hfix_lam] at h
      exact ⟨ho', hmem'⟩

private theorem natIter_strict_step2 {lam j κ : V}
    (cL : ClosedRank lam) (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hfix_lam : app j lam = lam) :
    ∀ n : Nat, natIter j κ n ∈ natIter j κ (n + 1)
  | 0 =>
      elem_ord_lt_app_of_ne (trans_vRank cL.ord.succ.succ) ej
        (trans_vRank cL.ord.succ.succ _ (lam_in_vlambda2' cL) _ hκ_lam) cκ.1 cκ.2.1
  | n + 1 => by
      have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
      have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2' cL
      have hstep := natIter_strict_step2 cL ej cκ hκ_lam hfix_lam n
      have hm1 := (natIter_ord2 cL ej cκ.1 hκ_lam hfix_lam n).2
      have hm2 := (natIter_ord2 cL ej cκ.1 hκ_lam hfix_lam (n + 1)).2
      exact ((ej.fragment hM).preserves (hM _ hlamM _ hm1) (hM _ hlamM _ hm2)).mp hstep

private theorem natIter_moved_by_j {lam j κ : V}
    (cL : ClosedRank lam) (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hfix_lam : app j lam = lam)
    (n : Nat) : app j (natIter j κ n) ≠ natIter j κ n := by
  intro heq
  have hstep : natIter j κ n ∈ natIter j κ (n + 1) :=
    natIter_strict_step2 cL ej cκ hκ_lam hfix_lam n
  change natIter j κ n ∈ app j (natIter j κ n) at hstep
  rw [heq] at hstep
  exact ord_irrefl' (natIter_ord2 cL ej cκ.1 hκ_lam hfix_lam n).1 hstep

/-- Under `IsCritSup lam j κ`, every ordinal `α ∈ lam` with `κ ⊆ α` is strictly moved by `j`:
`α ∈ app j α` (hence `app j α ≠ α`). -/
theorem elemEmb_moves_crit_interval {lam j κ α : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hα_lam : α ∈ lam)
    (hκα : κ ⊆ α) :
    α ∈ app j α := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2' cL
  have hfrag := ej.fragment hM
  have hα_ord : Ord α := cL.ord.mem hα_lam
  have hαM : α ∈ vRank (succ (succ lam)) := hM _ hlamM α hα_lam
  obtain ⟨n, hα_lt_n⟩ := hsup α hα_lam
  -- Prove by induction on `n` that `α ∈ natIter j κ n → α ∈ app j α`.
  suffices h : ∀ n : Nat, α ∈ natIter j κ n → α ∈ app j α from h n hα_lt_n
  intro k
  induction k with
  | zero =>
      intro h0
      exact (ord_irrefl' hα_ord (hκα α h0)).elim
  | succ k ih =>
      intro hsk
      by_cases hk : α ∈ natIter j κ k
      · exact ih hk
      · have hk_ord := (natIter_ord2 cL ej cκ.1 hκ_lam hfix_lam k).1
        have hk_lam := (natIter_ord2 cL ej cκ.1 hκ_lam hfix_lam k).2
        have hkM : natIter j κ k ∈ vRank (succ (succ lam)) := hM _ hlamM _ hk_lam
        have hjk_le_jα : natIter j κ (k + 1) ⊆ app j α := by
          change app j (natIter j κ k) ⊆ app j α
          rcases hk_ord.trichotomy hα_ord with hlt | heq | hgt
          · have himg : app j (natIter j κ k) ∈ app j α :=
              (hfrag.preserves hkM hαM).mp hlt
            exact (elemEmb_app_ord hM ej hαM hα_ord).mem_subset himg
          · rw [heq]; intro z hz; exact hz
          · exact (hk hgt).elim
        exact hjk_le_jα α hsk

/-- Helper: any element `x ∈ M` uniquely definable in `(M, ∈)` from a `j`-fixed parameter
`p ∈ M` is fixed by `j`. -/
theorem fixed_param_unique_def_is_fixed {M j p x : V}
    (e : Elementary M j)
    (hpM : p ∈ M) (hpFix : app j p = p)
    (hxM : x ∈ M)
    (φ : Formula (AddVars 2 Empty))
    (hdef : ∀ y, y ∈ M → (φ.sat M (env2Add p y) ↔ y = x)) :
    app j x = x := by
  have hsat : φ.sat M (env2Add p x) := (hdef x hxM).mpr rfl
  have himg := (e.2 φ (env2Add p x) (env2Add_in hpM hxM)).mp hsat
  have henv : (fun i => app j (env2Add p x i)) = env2Add p (app j x) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => exact hpFix
      | some e => exact nomatch e
  rw [henv] at himg
  exact (hdef (app j x) (e.1.app hxM)).mp himg

/-! ## Section 1: Theorem Family 1 — Internal `j`-Fixed Extender Self-Fixation Cliffs -/

/-- **Theorem 1.1 (`no_j_fixed_extender_specifying_moved_ord`)**:
No `j`-fixed internal object/extender `E ∈ V_{λ+2}` can uniquely specify in `(V_{λ+2}, ∈)`
any ordinal `α ∈ lam` moved by `j` (`app j α ≠ α`). -/
theorem no_j_fixed_extender_specifying_moved_ord {lam j E α : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (hEM : E ∈ vRank (succ (succ lam)))
    (hEFix : app j E = E)
    (hα_lam : α ∈ lam)
    (hα_move : app j α ≠ α)
    (φ : Formula (AddVars 2 Empty))
    (hdef : ∀ x, x ∈ vRank (succ (succ lam)) →
      (φ.sat (vRank (succ (succ lam))) (env2Add E x) ↔ x = α)) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hαM : α ∈ vRank (succ (succ lam)) := hM _ (lam_in_vlambda2' cL) α hα_lam
  exact hα_move (fixed_param_unique_def_is_fixed ej hEM hEFix hαM φ hdef)

/-- Pure first-order formula expressing `Ord x ∧ (∀ β ∈ x, op β β ∈ E) ∧ ¬(op x x ∈ E)`
inside a transitive set `M`. For any total function `E` whose domain contains the ordinals
below `lam`, this uniquely identifies `crit(E)` inside `(M, ∈)`. -/
private def isOrdFormula' {α : Type} (x : α) : Formula α :=
  (Formula.all ((Formula.mem none (some x)).imp
    (Formula.all ((Formula.mem none (some none)).imp (Formula.mem none (some (some x))))))).and
  (Formula.all ((Formula.mem none (some x)).imp
    (Formula.all ((Formula.mem none (some none)).imp
      (Formula.all ((Formula.mem none (some none)).imp (Formula.mem none (some (some none)))))))))

private theorem isOrdFormula'_sat {M : V} (hM : TransSet M)
    {α : Type} (x : α) (v : α → V) (hx : v x ∈ M) :
    (isOrdFormula' x).sat M v ↔ Ord (v x) := by
  simp only [isOrdFormula', Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · rintro ⟨htr, hmem⟩
    refine ⟨?_, ?_⟩
    · intro a ha b hb
      have haM : a ∈ M := hM _ hx a ha
      have hbM : b ∈ M := hM _ haM b hb
      exact htr a haM ha b hbM hb
    · intro a ha b hb c hc
      have haM : a ∈ M := hM _ hx a ha
      have hbM : b ∈ M := hM _ haM b hb
      have hcM : c ∈ M := hM _ hbM c hc
      exact hmem a haM ha b hbM hb c hcM hc
  · intro ho
    refine ⟨?_, ?_⟩
    · intro a _ ha b _ hb
      exact ho.1 a ha b hb
    · intro a _ ha b _ hb c _ hc
      exact (ho.mem ha).1 b hb c hc

private def isCriticalOfFormula : Formula (AddVars 2 Empty) :=
  (isOrdFormula' none).and
    ((Formula.all ((Formula.mem none (some none)).imp
      (opMemFormula (some (some none)) none none))).and
     (Formula.neg (opMemFormula (some none) none none)))

private theorem isCriticalOfFormula_sat {M E x : V} (hM : TransSet M)
    (hEM : E ∈ M) (hxM : x ∈ M) :
    isCriticalOfFormula.sat M (env2Add E x) ↔
      Ord x ∧ (∀ β, β ∈ x → op β β ∈ E) ∧ op x x ∉ E := by
  simp only [isCriticalOfFormula, Formula.sat, Formula.sat_imp,
    isOrdFormula'_sat hM none (env2Add E x) hxM,
    opMemFormula_sat hM (some none) none none (env2Add E x) hEM hxM hxM]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h β hβx
    have hβM : β ∈ M := hM _ hxM β hβx
    exact (opMemFormula_sat hM (some (some none)) none none
      (extendEnv (env2Add E x) β) hEM hβM hβM).mp (h β hβM hβx)
  · intro h β hβM hβx
    exact (opMemFormula_sat hM (some (some none)) none none
      (extendEnv (env2Add E x) β) hEM hβM hβM).mpr (h β hβx)

/-- **Theorem 1.2 (`no_j_fixed_internal_extender_on_dom`)**:
No `j`-fixed internal function/extender `E ∈ V_{λ+2}` with domain `D ⊇ lam` can have
critical point `κ` (or equivalently, satisfy `CriticalAt E κ`). -/
theorem no_j_fixed_internal_extender_on_dom {lam j κ E D B : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hEM : E ∈ vRank (succ (succ lam)))
    (hEFix : app j E = E)
    (hEfun : IsFun E D B)
    (hlam_sub : lam ⊆ D)
    (hEcrit : CriticalAt E κ) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hκM : κ ∈ vRank (succ (succ lam)) := hM _ (lam_in_vlambda2' cL) κ hκ_lam
  have hsat : isCriticalOfFormula.sat (vRank (succ (succ lam))) (env2Add E κ) := by
    rw [isCriticalOfFormula_sat hM hEM hκM]
    refine ⟨cκ.1, ?_, ?_⟩
    · intro β hβκ
      have hβ_lam : β ∈ lam := cL.ord.1 κ hκ_lam β hβκ
      exact hEfun.op_mem.mpr ⟨hlam_sub β hβ_lam, (hEcrit.2.2 β hβκ).symm⟩
    · intro hop
      exact hEcrit.2.1 (hEfun.op_mem.mp hop).2.symm
  have himg := (ej.2 isCriticalOfFormula (env2Add E κ) (env2Add_in hEM hκM)).mp hsat
  have henv : (fun i => app j (env2Add E κ i)) = env2Add E (app j κ) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => exact hEFix
      | some e => exact nomatch e
  rw [henv] at himg
  have hjκ_crit := (isCriticalOfFormula_sat hM hEM (ej.1.app hκM)).mp himg
  -- `j(κ)` is strictly above `κ`, so `j(κ)` cannot fix `κ`!
  have hκ_lt_jκ : κ ∈ app j κ := elem_ord_lt_app_of_ne hM ej hκM cκ.1 cκ.2.1
  have hop_κκ : op κ κ ∈ E := hjκ_crit.2.1 κ hκ_lt_jκ
  exact hEcrit.2.1 (hEfun.op_mem.mp hop_κκ).2.symm

/-- **Theorem 1.3 (`no_j_fixed_extender_with_crit_kappa`)**:
Corollary for an internal `j`-fixed extender/operator `E : lam → lam` in `V_{λ+2}`. -/
theorem no_j_fixed_extender_with_crit_kappa {lam j κ E : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hEM : E ∈ vRank (succ (succ lam)))
    (hEFix : app j E = E)
    (hEfun : IsFun E lam lam)
    (hEcrit : CriticalAt E κ) :
    False :=
  no_j_fixed_internal_extender_on_dom cL ej cκ hκ_lam hEM hEFix hEfun (fun _ h => h) hEcrit

/-- **Theorem 1.4 (`no_j_fixed_extender_specifying_crit_in_interval`)**:
Under `IsCritSup lam j κ`, no `j`-fixed `E ∈ V_{λ+2}` can uniquely specify any ordinal
`α ∈ [κ, λ)` in `(V_{λ+2}, ∈)`. -/
theorem no_j_fixed_extender_specifying_crit_in_interval {lam j κ E α : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hEM : E ∈ vRank (succ (succ lam)))
    (hEFix : app j E = E)
    (hα_lam : α ∈ lam)
    (hκα : κ ⊆ α)
    (φ : Formula (AddVars 2 Empty))
    (hdef : ∀ x, x ∈ vRank (succ (succ lam)) →
      (φ.sat (vRank (succ (succ lam))) (env2Add E x) ↔ x = α)) :
    False := by
  have hlt : α ∈ app j α :=
    elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup hα_lam hκα
  have hne : app j α ≠ α := fun heq => by
    rw [heq] at hlt
    exact ord_irrefl' (cL.ord.mem hα_lam) hlt
  exact no_j_fixed_extender_specifying_moved_ord cL ej hEM hEFix hα_lam hne φ hdef

/-! ## Section 2: Theorem Family 2 — Choiceless Stratification / Covering Cliffs -/

/-- **Theorem 2.1 (`no_surjection_to_pow`)**:
Pure-`ZF` Cantor diagonalization: no function `F : A → pow A` is surjective onto `pow A`. -/
theorem no_surjection_to_pow {A F : V}
    (_hF : IsFun F A (pow A))
    (hsurj : ∀ Y, Y ∈ pow A → ∃ x, x ∈ A ∧ app F x = Y) :
    False := by
  obtain ⟨D, hD⟩ := ZF.separate A (fun x => x ∉ app F x) (by definable)
  have hD_pow : D ∈ pow A := mem_pow.mpr (fun x hx => ((hD x).mp hx).1)
  obtain ⟨x, hxA, hxEq⟩ := hsurj D hD_pow
  have hmem_iff : x ∈ D ↔ x ∉ D := by
    have hD_x := hD x
    rw [hxEq] at hD_x
    exact ⟨fun h => (hD_x.mp h).2, fun h => hD_x.mpr ⟨hxA, h⟩⟩
  by_cases hx : x ∈ D
  · exact hmem_iff.mp hx hx
  · exact hx (hmem_iff.mpr hx)

/-- **Theorem 2.2 (`no_injection_pow_to_self`)**:
Pure-`ZF` choiceless `desc`-inversion: no injective function `G : pow A → A` exists
(zero `AC`, zero `DC`, zero `WO`). -/
theorem no_injection_pow_to_self {A G : V}
    (hG : IsFun G (pow A) A)
    (hinj : ∀ X Y, X ∈ pow A → Y ∈ pow A → app G X = app G Y → X = Y) :
    False := by
  let inv : V → V := fun x =>
    desc (fun X => (X ∈ pow A ∧ app G X = x) ∨
      (X = ∅ ∧ ¬ ∃ Y, Y ∈ pow A ∧ app G Y = x))
  have hinv_df : T₁ inv := by
    intro Γ x dx
    change DT Γ (fun i =>
      desc (fun X => (X ∈ pow A ∧ app G X = x i) ∨
        (X = ∅ ∧ ¬ ∃ Y, Y ∈ pow A ∧ app G Y = x i)))
    definable
  have hinv_pow : ∀ x, x ∈ A → inv x ∈ pow A := by
    intro x _
    by_cases hex : ∃ X, X ∈ pow A ∧ app G X = x
    · obtain ⟨X, hXp, hGx⟩ := hex
      have heq : inv x = X := desc_eq (.inl ⟨hXp, hGx⟩) fun Y hY => by
        rcases hY with ⟨hYp, hGy⟩ | ⟨_, hne⟩
        · exact hinj Y X hYp hXp (hGy.trans hGx.symm)
        · exact (hne ⟨X, hXp, hGx⟩).elim
      rwa [heq]
    · have h0 : inv x = ∅ := desc_eq (.inr ⟨rfl, hex⟩) fun Y hY => by
        rcases hY with ⟨hYp, hGy⟩ | ⟨heq, _⟩
        · exact (hex ⟨Y, hYp, hGy⟩).elim
        · exact heq
      rw [h0, mem_pow]
      intro z hz
      exact (ZF.empty_ax z hz).elim
  let F : V := graph A inv
  have hF_fun : IsFun F A (pow A) := isFun_graph hinv_df hinv_pow
  refine no_surjection_to_pow hF_fun ?_
  intro Y hYp
  refine ⟨app G Y, hG.app hYp, ?_⟩
  rw [app_graph hinv_df (hG.app hYp)]
  exact desc_eq (.inl ⟨hYp, rfl⟩) fun Z hZ => by
    rcases hZ with ⟨hZp, hGz⟩ | ⟨_, hne⟩
    · exact hinj Z Y hZp hYp hGz
    · exact (hne ⟨Y, hYp, rfl⟩).elim

/-- **Theorem 2.3 (`no_injection_vlambda1_to_lam`)**:
In pure `ZF`, there is no injective function `G : V_{λ+1} → lam` (since `pow lam ⊆ V_{λ+1}`). -/
theorem no_injection_vlambda1_to_lam {lam G : V}
    (cL : ClosedRank lam)
    (hG : IsFun G (vRank (succ lam)) lam)
    (hinj : ∀ X Y, X ∈ vRank (succ lam) → Y ∈ vRank (succ lam) → app G X = app G Y → X = Y) :
    False := by
  have hpow_sub : pow lam ⊆ vRank (succ lam) := by
    intro X hXp
    rw [vRank_succ cL.ord, mem_pow]
    intro z hz
    exact ord_mem_vRank cL.ord (mem_pow.mp hXp z hz)
  let G' : V := graph (pow lam) (app G)
  have hG'_fun : IsFun G' (pow lam) lam :=
    isFun_graph (by intro Γ x dx; definable) (fun X hXp => hG.app (hpow_sub X hXp))
  refine no_injection_pow_to_self hG'_fun ?_
  intro X Y hXp hYp heq
  rw [app_graph (by intro Γ x dx; definable) hXp,
      app_graph (by intro Γ x dx; definable) hYp] at heq
  exact hinj X Y (hpow_sub X hXp) (hpow_sub Y hYp) heq

/-- **Theorem 2.4 (`no_j_fixed_selector_picking_moved_ord`)**:
No `j`-fixed selector/function `S ∈ V_{λ+2}` can send a `j`-fixed set `X ∈ D` (with `D` its
domain) to an ordinal `α` moved by `j` (`app j α ≠ α`, in particular `κ`). -/
theorem no_j_fixed_selector_picking_moved_ord {lam j S D B X : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (hSM : S ∈ vRank (succ (succ lam)))
    (hSFix : app j S = S)
    (hSfun : IsFun S D B)
    (hX_dom : X ∈ D)
    (hXFix : app j X = X)
    (hmove : app j (app S X) ≠ app S X) :
    False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hop : op X (app S X) ∈ S := hSfun.op_mem.mpr ⟨hX_dom, rfl⟩
  have hopM : op X (app S X) ∈ vRank (succ (succ lam)) := hM _ hSM _ hop
  have himg := ((ej.fragment hM).preserves hopM hSM).mp hop
  rw [elemEmb_app_op hM ej hopM, hXFix, hSFix] at himg
  exact hmove (hSfun.op_mem.mp himg).2

/-- **Theorem 2.5 (`no_j_fixed_selector_on_crit_interval_subset`)**:
Under `IsCritSup lam j κ`, no `j`-fixed selector `S ∈ V_{λ+2}` (with `IsFun S D lam`) can
select an element of ANY `j`-fixed set `X ∈ D` with `X ⊆ [κ, λ)`. -/
theorem no_j_fixed_selector_on_crit_interval_subset {lam j κ S D X : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hSM : S ∈ vRank (succ (succ lam)))
    (hSFix : app j S = S)
    (hSfun : IsFun S D lam)
    (hX_dom : X ∈ D)
    (hXFix : app j X = X)
    (hX_sub : X ⊆ lam)
    (hX_ge : ∀ α, α ∈ X → κ ⊆ α)
    (hpick : app S X ∈ X) :
    False := by
  have hlt : app S X ∈ app j (app S X) :=
    elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup
      (hX_sub (app S X) hpick) (hX_ge (app S X) hpick)
  have hmove : app j (app S X) ≠ app S X := fun heq => by
    rw [heq] at hlt
    exact ord_irrefl' (cL.ord.mem (hX_sub (app S X) hpick)) hlt
  exact no_j_fixed_selector_picking_moved_ord cL ej hSM hSFix hSfun hX_dom hXFix hmove

/-- **Theorem 2.6 (`no_j_fixed_omega_seq_cover_hits_crit_on_range`)**:
Wrapper connecting choiceless `desc` pullback directly to `j`-fixed covering functions
`F : (ω^V → lam) → lam` in `V_{λ+2}`: no such `F` can hit `κ` on any `s : ω^V → j''lam`. -/
theorem no_j_fixed_omega_seq_cover_hits_crit_on_range {lam j κ F s : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hFM : F ∈ vRank (succ (succ lam)))
    (hF : IsFun F (funcs (omega V) lam) lam)
    (hFFix : app j F = F)
    (hs : IsFun s (omega V) (repl lam (app j)))
    (hhit : app F s = κ) :
    False :=
  no_vlambda2_elem_fixing_hits_crit_on_range
    cL ej cκ hκ_lam hfix_lam hFM hF hFFix hs hhit

/-! ## Section 3: Theorem Family 3 — Fixed-Parameter Critical-Sequence Obstructions -/

/-- **Theorem 3.1 (`no_j_fixed_param_defines_kappa`)**:
No `j`-fixed parameter `p ∈ V_{λ+2}` can uniquely define `κ` in `(V_{λ+2}, ∈)`. -/
theorem no_j_fixed_param_defines_kappa {lam j κ p : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hpM : p ∈ vRank (succ (succ lam)))
    (hpFix : app j p = p)
    (φ : Formula (AddVars 2 Empty))
    (hdef : ∀ x, x ∈ vRank (succ (succ lam)) →
      (φ.sat (vRank (succ (succ lam))) (env2Add p x) ↔ x = κ)) :
    False :=
  no_j_fixed_extender_specifying_moved_ord cL ej hpM hpFix hκ_lam cκ.2.1 φ hdef

/-- **Theorem 3.2 (`no_j_fixed_param_defines_natIter`)**:
For every `n : Nat`, no `j`-fixed parameter `p ∈ V_{λ+2}` can uniquely define `natIter j κ n`
in `(V_{λ+2}, ∈)`. -/
theorem no_j_fixed_param_defines_natIter {lam j κ p : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hpM : p ∈ vRank (succ (succ lam)))
    (hpFix : app j p = p)
    (n : Nat)
    (φ : Formula (AddVars 2 Empty))
    (hdef : ∀ x, x ∈ vRank (succ (succ lam)) →
      (φ.sat (vRank (succ (succ lam))) (env2Add p x) ↔ x = natIter j κ n)) :
    False :=
  no_j_fixed_extender_specifying_moved_ord cL ej hpM hpFix
    (natIter_ord2 cL ej cκ.1 hκ_lam hfix_lam n).2
    (natIter_moved_by_j cL ej cκ hκ_lam hfix_lam n)
    φ hdef

/-- First-order formula expressing `m ∈ A ∧ ∀ y ∈ A, ¬(y ∈ m)` (i.e. `m` is the `∈`-least
element of `A`). -/
private def isLeastInFormula : Formula (AddVars 2 Empty) :=
  (Formula.mem none (some none)).and
    (Formula.all ((Formula.mem none (some (some none))).imp
      (Formula.neg (Formula.mem none (some none)))))

private theorem isLeastInFormula_sat {M A m : V} (hM : TransSet M)
    (hAM : A ∈ M) (_hmM : m ∈ M) :
    isLeastInFormula.sat M (env2Add A m) ↔
      m ∈ A ∧ ∀ y, y ∈ A → y ∉ m := by
  simp only [isLeastInFormula, Formula.sat, Formula.sat_imp]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h y hyA
    exact h y (hM _ hAM y hyA) hyA
  · intro h y _ hyA
    exact h y hyA

/-- **Theorem 3.3 (`j_fixed_nonempty_ord_subset_min_fixed`)**:
For any `j`-fixed non-empty subset `A ⊆ lam` in `V_{λ+2}`, its least element `m` exists,
lies in `A`, and is fixed by `j` (`app j m = m`). -/
theorem j_fixed_nonempty_ord_subset_min_fixed {lam j A : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (hAM : A ∈ vRank (succ (succ lam)))
    (hAFix : app j A = A)
    (hA_sub : A ⊆ lam)
    (hA_ne : A ≠ ∅) :
    ∃ m, m ∈ A ∧ (∀ y, y ∈ A → y ∉ m) ∧ app j m = m := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  obtain ⟨m, hmA, hmin⟩ := cL.ord.minimal hA_sub hA_ne
  have hmM : m ∈ vRank (succ (succ lam)) := hM _ hAM m hmA
  have huniq : ∀ x, x ∈ vRank (succ (succ lam)) →
      (isLeastInFormula.sat (vRank (succ (succ lam))) (env2Add A x) ↔ x = m) := by
    intro x hxM
    rw [isLeastInFormula_sat hM hAM hxM]
    constructor
    · rintro ⟨hxA, hxmin⟩
      rcases (cL.ord.mem (hA_sub x hxA)).trichotomy (cL.ord.mem (hA_sub m hmA))
        with hlt | heq | hgt
      · exact (ord_irrefl' (cL.ord.mem (hA_sub x hxA)) (hmin x hxA x hlt)).elim
      · exact heq
      · exact (hxmin m hmA hgt).elim
    · rintro rfl
      exact ⟨hmA, fun y hyA hlt => ord_irrefl' (cL.ord.mem (hA_sub y hyA)) (hmin y hyA y hlt)⟩
  have hmFix : app j m = m :=
    fixed_param_unique_def_is_fixed ej hAM hAFix hmM isLeastInFormula huniq
  exact ⟨m, hmA, fun y hyA hlt => ord_irrefl' (cL.ord.mem (hA_sub y hyA)) (hmin y hyA y hlt), hmFix⟩

/-- **Theorem 3.4 (`j_fixed_nonempty_ord_subset_min_below_crit`)**:
Under `IsCritSup lam j κ`, the least element of any `j`-fixed non-empty `A ⊆ lam` in `V_{λ+2}`
lies strictly below `κ` (`m ∈ κ`). -/
theorem j_fixed_nonempty_ord_subset_min_below_crit {lam j κ A : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hAM : A ∈ vRank (succ (succ lam)))
    (hAFix : app j A = A)
    (hA_sub : A ⊆ lam)
    (hA_ne : A ≠ ∅) :
    ∃ m, m ∈ A ∧ m ∈ κ ∧ (∀ y, y ∈ A → y ∉ m) := by
  obtain ⟨m, hmA, hmin, hmFix⟩ :=
    j_fixed_nonempty_ord_subset_min_fixed cL ej hAM hAFix hA_sub hA_ne
  have hm_lam : m ∈ lam := hA_sub m hmA
  have hm_ord : Ord m := cL.ord.mem hm_lam
  have hm_lt_κ : m ∈ κ := by
    rcases hm_ord.trichotomy cκ.1 with hlt | heq | hgt
    · exact hlt
    · rw [heq] at hmFix
      exact (cκ.2.1 hmFix).elim
    · have hκm : κ ⊆ m := hm_ord.mem_subset hgt
      have hmove : m ∈ app j m :=
        elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup hm_lam hκm
      rw [hmFix] at hmove
      exact (ord_irrefl' hm_ord hmove).elim
  exact ⟨m, hmA, hm_lt_κ, hmin⟩

/-- **Theorem 3.5 (`no_j_fixed_nonempty_subset_of_crit_interval`)**:
Under `IsCritSup lam j κ`, no `j`-fixed non-empty subset `A ∈ V_{λ+2}` satisfies
`A ⊆ [κ, λ)`. -/
theorem no_j_fixed_nonempty_subset_of_crit_interval {lam j κ A : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hAM : A ∈ vRank (succ (succ lam)))
    (hAFix : app j A = A)
    (hA_sub : A ⊆ lam)
    (hA_ge : ∀ α, α ∈ A → κ ⊆ α)
    (hA_ne : A ≠ ∅) :
    False := by
  obtain ⟨m, hmA, hm_lt_κ, _⟩ :=
    j_fixed_nonempty_ord_subset_min_below_crit cL ej cκ hκ_lam hfix_lam hsup hAM hAFix hA_sub hA_ne
  exact ord_irrefl' (cL.ord.mem (hA_sub m hmA)) (hA_ge m hmA m hm_lt_κ)

/-- **Theorem 3.6 (`no_j_fixed_param_def_nonempty_subset_of_crit_interval`)**:
Under `IsCritSup lam j κ`, no `j`-fixed parameter `p ∈ V_{λ+2}` can uniquely define a
non-empty subset `A ⊆ [κ, λ)` in `(V_{λ+2}, ∈)`. -/
theorem no_j_fixed_param_def_nonempty_subset_of_crit_interval {lam j κ p A : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hpM : p ∈ vRank (succ (succ lam)))
    (hpFix : app j p = p)
    (hAM : A ∈ vRank (succ (succ lam)))
    (φ : Formula (AddVars 2 Empty))
    (hdef : ∀ x, x ∈ vRank (succ (succ lam)) →
      (φ.sat (vRank (succ (succ lam))) (env2Add p x) ↔ x = A))
    (hA_sub : A ⊆ lam)
    (hA_ge : ∀ α, α ∈ A → κ ⊆ α)
    (hA_ne : A ≠ ∅) :
    False := by
  have hAFix : app j A = A := fixed_param_unique_def_is_fixed ej hpM hpFix hAM φ hdef
  exact no_j_fixed_nonempty_subset_of_crit_interval
    cL ej cκ hκ_lam hfix_lam hsup hAM hAFix hA_sub hA_ge hA_ne

/-- **Theorem 3.7 (`no_j_fixed_param_def_moved_ord`)**:
Under `IsCritSup lam j κ`, no `j`-fixed parameter `p ∈ V_{λ+2}` can uniquely define any
ordinal `α ∈ [κ, λ)` in `(V_{λ+2}, ∈)`. -/
theorem no_j_fixed_param_def_moved_ord {lam j κ p α : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ)
    (hpM : p ∈ vRank (succ (succ lam)))
    (hpFix : app j p = p)
    (hα_lam : α ∈ lam)
    (hκα : κ ⊆ α)
    (φ : Formula (AddVars 2 Empty))
    (hdef : ∀ x, x ∈ vRank (succ (succ lam)) →
      (φ.sat (vRank (succ (succ lam))) (env2Add p x) ↔ x = α)) :
    False :=
  no_j_fixed_extender_specifying_crit_in_interval
    cL ej cκ hκ_lam hfix_lam hsup hpM hpFix hα_lam hκα φ hdef

end PureZFInternalExtenderAndStratificationCliff

/-! ## Section 4: First-Order `Bk.ModelsZFAxioms` Lifts -/

theorem ModelsZFAxioms.elemEmb_moves_crit_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ α : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      IsCritSup lam j κ → α ∈ lam → κ ⊆ α →
      α ∈ app j α := by
  letI := m.modelsZF.interface
  intro lam j κ α cL ej cκ hκ_lam hfix_lam hsup hα_lam hκα
  exact _root_.Bk.elemEmb_moves_crit_interval cL ej cκ hκ_lam hfix_lam hsup hα_lam hκα

theorem ModelsZFAxioms.no_j_fixed_extender_specifying_moved_ord
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (lam j E α : V) (φ : Formula (AddVars 2 Empty)), ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      E ∈ vRank (succ (succ lam)) → app j E = E →
      α ∈ lam → app j α ≠ α →
      (∀ x, x ∈ vRank (succ (succ lam)) →
        (φ.sat (vRank (succ (succ lam))) (env2Add E x) ↔ x = α)) →
      False := by
  letI := m.modelsZF.interface
  intro lam j E α φ cL ej hEM hEFix hα_lam hα_move hdef
  exact _root_.Bk.no_j_fixed_extender_specifying_moved_ord cL ej hEM hEFix hα_lam hα_move φ hdef

theorem ModelsZFAxioms.no_j_fixed_internal_extender_on_dom
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ E D B : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam →
      E ∈ vRank (succ (succ lam)) → app j E = E →
      IsFun E D B → lam ⊆ D → CriticalAt E κ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ E D B cL ej cκ hκ_lam hEM hEFix hEfun hlam_sub hEcrit
  exact _root_.Bk.no_j_fixed_internal_extender_on_dom
    cL ej cκ hκ_lam hEM hEFix hEfun hlam_sub hEcrit

theorem ModelsZFAxioms.no_j_fixed_extender_with_crit_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ E : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam →
      E ∈ vRank (succ (succ lam)) → app j E = E →
      IsFun E lam lam → CriticalAt E κ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ E cL ej cκ hκ_lam hEM hEFix hEfun hEcrit
  exact _root_.Bk.no_j_fixed_extender_with_crit_kappa cL ej cκ hκ_lam hEM hEFix hEfun hEcrit

theorem ModelsZFAxioms.no_j_fixed_extender_specifying_crit_in_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (lam j κ E α : V) (φ : Formula (AddVars 2 Empty)), ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      E ∈ vRank (succ (succ lam)) → app j E = E →
      α ∈ lam → κ ⊆ α →
      (∀ x, x ∈ vRank (succ (succ lam)) →
        (φ.sat (vRank (succ (succ lam))) (env2Add E x) ↔ x = α)) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ E α φ cL ej cκ hκ_lam hfix_lam hsup hEM hEFix hα_lam hκα hdef
  exact _root_.Bk.no_j_fixed_extender_specifying_crit_in_interval
    cL ej cκ hκ_lam hfix_lam hsup hEM hEFix hα_lam hκα φ hdef

theorem ModelsZFAxioms.no_surjection_to_pow
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ A F : V, IsFun F A (pow A) →
      (∀ Y, Y ∈ pow A → ∃ x, x ∈ A ∧ app F x = Y) →
      False := by
  letI := m.modelsZF.interface
  intro A F hF hsurj
  exact _root_.Bk.no_surjection_to_pow hF hsurj

theorem ModelsZFAxioms.no_injection_pow_to_self
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ A G : V, IsFun G (pow A) A →
      (∀ X Y, X ∈ pow A → Y ∈ pow A → app G X = app G Y → X = Y) →
      False := by
  letI := m.modelsZF.interface
  intro A G hG hinj
  exact _root_.Bk.no_injection_pow_to_self hG hinj

theorem ModelsZFAxioms.no_injection_vlambda1_to_lam
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam G : V, ClosedRank lam →
      IsFun G (vRank (succ lam)) lam →
      (∀ X Y, X ∈ vRank (succ lam) → Y ∈ vRank (succ lam) → app G X = app G Y → X = Y) →
      False := by
  letI := m.modelsZF.interface
  intro lam G cL hG hinj
  exact _root_.Bk.no_injection_vlambda1_to_lam cL hG hinj

theorem ModelsZFAxioms.no_j_fixed_selector_picking_moved_ord
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j S D B X : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      S ∈ vRank (succ (succ lam)) → app j S = S →
      IsFun S D B → X ∈ D → app j X = X → app j (app S X) ≠ app S X →
      False := by
  letI := m.modelsZF.interface
  intro lam j S D B X cL ej hSM hSFix hSfun hX_dom hXFix hmove
  exact _root_.Bk.no_j_fixed_selector_picking_moved_ord
    cL ej hSM hSFix hSfun hX_dom hXFix hmove

theorem ModelsZFAxioms.no_j_fixed_selector_on_crit_interval_subset
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ S D X : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      S ∈ vRank (succ (succ lam)) → app j S = S →
      IsFun S D lam → X ∈ D → app j X = X →
      X ⊆ lam → (∀ α, α ∈ X → κ ⊆ α) → app S X ∈ X →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ S D X cL ej cκ hκ_lam hfix_lam hsup hSM hSFix hSfun hX_dom hXFix hX_sub hX_ge hpick
  exact _root_.Bk.no_j_fixed_selector_on_crit_interval_subset
    cL ej cκ hκ_lam hfix_lam hsup hSM hSFix hSfun hX_dom hXFix hX_sub hX_ge hpick

theorem ModelsZFAxioms.no_j_fixed_omega_seq_cover_hits_crit_on_range
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ F s : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      F ∈ vRank (succ (succ lam)) →
      IsFun F (funcs (omega V) lam) lam → app j F = F →
      IsFun s (omega V) (repl lam (app j)) → app F s = κ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ F s cL ej cκ hκ_lam hfix_lam hFM hF hFFix hs hhit
  exact _root_.Bk.no_j_fixed_omega_seq_cover_hits_crit_on_range
    cL ej cκ hκ_lam hfix_lam hFM hF hFFix hs hhit

theorem ModelsZFAxioms.no_j_fixed_param_defines_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (lam j κ p : V) (φ : Formula (AddVars 2 Empty)), ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam →
      p ∈ vRank (succ (succ lam)) → app j p = p →
      (∀ x, x ∈ vRank (succ (succ lam)) →
        (φ.sat (vRank (succ (succ lam))) (env2Add p x) ↔ x = κ)) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ p φ cL ej cκ hκ_lam hpM hpFix hdef
  exact _root_.Bk.no_j_fixed_param_defines_kappa cL ej cκ hκ_lam hpM hpFix φ hdef

theorem ModelsZFAxioms.no_j_fixed_param_defines_natIter
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (lam j κ p : V) (n : Nat) (φ : Formula (AddVars 2 Empty)), ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      p ∈ vRank (succ (succ lam)) → app j p = p →
      (∀ x, x ∈ vRank (succ (succ lam)) →
        (φ.sat (vRank (succ (succ lam))) (env2Add p x) ↔ x = natIter j κ n)) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ p n φ cL ej cκ hκ_lam hfix_lam hpM hpFix hdef
  exact _root_.Bk.no_j_fixed_param_defines_natIter cL ej cκ hκ_lam hfix_lam hpM hpFix n φ hdef

theorem ModelsZFAxioms.j_fixed_nonempty_ord_subset_min_fixed
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j A : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      A ∈ vRank (succ (succ lam)) → app j A = A →
      A ⊆ lam → A ≠ ∅ →
      ∃ m, m ∈ A ∧ (∀ y, y ∈ A → y ∉ m) ∧ app j m = m := by
  letI := m.modelsZF.interface
  intro lam j A cL ej hAM hAFix hA_sub hA_ne
  exact _root_.Bk.j_fixed_nonempty_ord_subset_min_fixed cL ej hAM hAFix hA_sub hA_ne

theorem ModelsZFAxioms.j_fixed_nonempty_ord_subset_min_below_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ A : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      A ∈ vRank (succ (succ lam)) → app j A = A →
      A ⊆ lam → A ≠ ∅ →
      ∃ m, m ∈ A ∧ m ∈ κ ∧ (∀ y, y ∈ A → y ∉ m) := by
  letI := m.modelsZF.interface
  intro lam j κ A cL ej cκ hκ_lam hfix_lam hsup hAM hAFix hA_sub hA_ne
  exact _root_.Bk.j_fixed_nonempty_ord_subset_min_below_crit
    cL ej cκ hκ_lam hfix_lam hsup hAM hAFix hA_sub hA_ne

theorem ModelsZFAxioms.no_j_fixed_nonempty_subset_of_crit_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ A : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      A ∈ vRank (succ (succ lam)) → app j A = A →
      A ⊆ lam → (∀ α, α ∈ A → κ ⊆ α) → A ≠ ∅ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ A cL ej cκ hκ_lam hfix_lam hsup hAM hAFix hA_sub hA_ge hA_ne
  exact _root_.Bk.no_j_fixed_nonempty_subset_of_crit_interval
    cL ej cκ hκ_lam hfix_lam hsup hAM hAFix hA_sub hA_ge hA_ne

theorem ModelsZFAxioms.no_j_fixed_param_def_nonempty_subset_of_crit_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (lam j κ p A : V) (φ : Formula (AddVars 2 Empty)), ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      p ∈ vRank (succ (succ lam)) → app j p = p →
      A ∈ vRank (succ (succ lam)) →
      (∀ x, x ∈ vRank (succ (succ lam)) →
        (φ.sat (vRank (succ (succ lam))) (env2Add p x) ↔ x = A)) →
      A ⊆ lam → (∀ α, α ∈ A → κ ⊆ α) → A ≠ ∅ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ p A φ cL ej cκ hκ_lam hfix_lam hsup hpM hpFix hAM hdef hA_sub hA_ge hA_ne
  exact _root_.Bk.no_j_fixed_param_def_nonempty_subset_of_crit_interval
    cL ej cκ hκ_lam hfix_lam hsup hpM hpFix hAM φ hdef hA_sub hA_ge hA_ne

theorem ModelsZFAxioms.no_j_fixed_param_def_moved_ord
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (lam j κ p α : V) (φ : Formula (AddVars 2 Empty)), ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam → IsCritSup lam j κ →
      p ∈ vRank (succ (succ lam)) → app j p = p →
      α ∈ lam → κ ⊆ α →
      (∀ x, x ∈ vRank (succ (succ lam)) →
        (φ.sat (vRank (succ (succ lam))) (env2Add p x) ↔ x = α)) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ p α φ cL ej cκ hκ_lam hfix_lam hsup hpM hpFix hα_lam hκα hdef
  exact _root_.Bk.no_j_fixed_param_def_moved_ord
    cL ej cκ hκ_lam hfix_lam hsup hpM hpFix hα_lam hκα φ hdef

end
end Bk
