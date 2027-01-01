import ReinhardtCofinalClubAndUltrapowerObstruction

/-!
# Commuting Embeddings, `j`-Fixed Critical-Order Cliffs, and Non-Periodicity
# of Iterated Critical Points at `V_{λ+2} ≺ V_{λ+2}`
# (`Wave 74 Gen-184`, `LW-560`, Track XII)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `sorry`**) for elementary embeddings
`j, k : V_{λ+2} ≺ V_{λ+2}` (`Elementary (vRank (succ (succ lam))) j`) with `ClosedRank lam`:

1. **Theorem Family 1 — Pure-`ZF` Commuting Embeddings Fix Entire Critical Tower & Forbid Critical-Tower Hit**:
   - `commuting_emb_fixes_natIter`: if `j` and `k` commute on `lam`
     (`∀ α, α ∈ lam → app j (app k α) = app k (app j α)`), `CriticalAt j κ_j`,
     `CriticalAt k κ_k`, `κ_j ∈ κ_k`, `κ_k ∈ lam`, and `∀ n, natIter j κ_j n ∈ lam`, then
     `∀ n : Nat, app k (natIter j κ_j n) = natIter j κ_j n`.
   - `no_commuting_emb_crit_on_crit_tower`: under the same hypotheses, `κ_k` cannot equal
     `natIter j κ_j n` for any `n : Nat`.
   - `commuting_emb_preserves_crit_bands`: if moreover `k : V_{λ+2} ≺ V_{λ+2}`, then for every
     `n : Nat` and `α ∈ lam` with `α ∈ natIter j κ_j n`, `app k α ∈ natIter j κ_j n`.
   - `commuting_emb_preserves_crit_intervals`: for every `m n : Nat` and `α ∈ lam` with
     `natIter j κ_j m ⊆ α` and `α ∈ natIter j κ_j n`, `natIter j κ_j m ⊆ app k α` and
     `app k α ∈ natIter j κ_j n`.

2. **Theorem Family 2 — Pure-`ZF` `j`-Fixed Embedding Critical-Order Cliff**:
   - `j_fixed_emb_crit_fixed_by_j`: if `j : V_{λ+2} ≺ V_{λ+2}`, `k ∈ V_{λ+2}` satisfies
     `IsFun k lam lam` and `CriticalAt k κ_k` (`κ_k ∈ lam`), and `app j k = k`, then
     `app j κ_k = κ_k`.
   - `no_j_fixed_emb_with_crit_in_crit_interval`: under `IsCritSup lam j κ_j`, no `j`-fixed
     `k ∈ V_{λ+2}` with `IsFun k lam lam` can have `CriticalAt k κ_k` with `κ_j ⊆ κ_k` and
     `κ_k ∈ lam`.
   - `no_j_fixed_emb_with_higher_or_equal_crit`: corollary refuting `κ_j = κ_k ∨ κ_j ∈ κ_k`.
   - `j_fixed_emb_crit_below_j_crit`: under `IsCritSup lam j κ_j`, any `j`-fixed `k ∈ V_{λ+2}`
     with `IsFun k lam lam` and `CriticalAt k κ_k` (`κ_k ∈ lam`) satisfies `κ_k ∈ κ_j`.

3. **Theorem Family 3 — Pure-`ZF` Non-Periodicity & Strict Monotonicity of Iterated Critical Points**:
   - `natIter_strict_mono`: for any `j : V_{λ+2} ≺ V_{λ+2}` with `CriticalAt j κ` (`κ ∈ lam`)
     and `app j lam = lam`, `∀ m n : Nat, m < n → natIter j κ m ∈ natIter j κ n`.
   - `no_periodic_elemEmb_on_crit`: for any `n : Nat` with `0 < n`, `natIter j κ n ≠ κ`.
   - `no_finite_order_elemEmb_on_lam`: no elementary embedding `j : V_{λ+2} ≺ V_{λ+2}` with
     `CriticalAt j κ` (`κ ∈ lam`) and `app j lam = lam` can have finite order `n ≥ 1` on `lam`.

All main theorems are lifted to `Bk.ModelsZFAxioms.*`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section PureZFCommutingEmbeddingsAndCritOrderCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Helpers -/

private theorem ord_irrefl_cliff {x : V} (_ : Ord x) : x ∉ x := by
  intro hx
  have hne : up x x ≠ ∅ := fun h0 => by
    have : x ∈ up x x := mem_up.mpr (.inl rfl)
    rw [h0] at this
    exact ZF.empty_ax x this
  obtain ⟨y, hy, hm⟩ := foundation hne
  rcases mem_up.mp hy with rfl | rfl <;> exact hm y hx (mem_up.mpr (.inl rfl))

private theorem lam_in_vlambda2_cliff {lam : V} (cL : ClosedRank lam) :
    lam ∈ vRank (succ (succ lam)) :=
  ord_mem_vRank cL.ord.succ.succ (mem_succ.mpr (.inl (self_mem_succ lam)))

private theorem elem_ord_lt_app_of_ne_cliff {M j α : V}
    (hM : TransSet M) (e : Elementary M j) (hαM : α ∈ M) (hα : Ord α)
    (hne : app j α ≠ α) : α ∈ app j α := by
  have hsub : α ⊆ app j α := elemEmb_ord_subset_image hM e hαM hα
  have hjα : Ord (app j α) := elemEmb_app_ord hM e hαM hα
  rcases hα.trichotomy hjα with hlt | heq | hgt
  · exact hlt
  · exact (hne heq.symm).elim
  · exact (ord_irrefl_cliff hjα (hsub (app j α) hgt)).elim

private theorem natIter_ord_cliff {lam j κ : V}
    (cL : ClosedRank lam) (ej : Elementary (vRank (succ (succ lam))) j)
    (hκ_ord : Ord κ) (hκ_lam : κ ∈ lam) (hfix_lam : app j lam = lam) :
    ∀ n : Nat, Ord (natIter j κ n) ∧ natIter j κ n ∈ lam
  | 0 => ⟨hκ_ord, hκ_lam⟩
  | n + 1 => by
      have ⟨ho, hmem⟩ := natIter_ord_cliff cL ej hκ_ord hκ_lam hfix_lam n
      have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
      have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2_cliff cL
      have hfrag := ej.fragment hM
      have ho' : Ord (app j (natIter j κ n)) :=
        elemEmb_app_ord hM ej (hM _ hlamM _ hmem) ho
      have hmem' : app j (natIter j κ n) ∈ lam := by
        have h := (hfrag.preserves (hM _ hlamM _ hmem) hlamM).mp hmem
        rwa [hfix_lam] at h
      exact ⟨ho', hmem'⟩

private theorem natIter_strict_step_cliff {lam j κ : V}
    (cL : ClosedRank lam) (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hfix_lam : app j lam = lam) :
    ∀ n : Nat, natIter j κ n ∈ natIter j κ (n + 1)
  | 0 =>
      elem_ord_lt_app_of_ne_cliff (trans_vRank cL.ord.succ.succ) ej
        (trans_vRank cL.ord.succ.succ _ (lam_in_vlambda2_cliff cL) _ hκ_lam) cκ.1 cκ.2.1
  | n + 1 => by
      have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
      have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2_cliff cL
      have hstep := natIter_strict_step_cliff cL ej cκ hκ_lam hfix_lam n
      have hm1 := (natIter_ord_cliff cL ej cκ.1 hκ_lam hfix_lam n).2
      have hm2 := (natIter_ord_cliff cL ej cκ.1 hκ_lam hfix_lam (n + 1)).2
      exact ((ej.fragment hM).preserves (hM _ hlamM _ hm1) (hM _ hlamM _ hm2)).mp hstep

/-! ## Section 1: Theorem Family 1 — Pure-`ZF` Commuting Embeddings Fix Entire Critical Tower -/

/-- **Theorem 1.1 (`commuting_emb_fixes_natIter`)**:
If `j` and `k` commute on `lam` (`∀ α, α ∈ lam → app j (app k α) = app k (app j α)`),
`CriticalAt j κ_j`, `CriticalAt k κ_k`, `κ_j ∈ κ_k`, `κ_k ∈ lam`, and every iterate
`natIter j κ_j n` lies in `lam`, then `k` fixes the entire critical tower of `j`:
`∀ n : Nat, app k (natIter j κ_j n) = natIter j κ_j n`. -/
theorem commuting_emb_fixes_natIter {lam j k κ_j κ_k : V}
    (hcomm : ∀ α, α ∈ lam → app j (app k α) = app k (app j α))
    (_cκj : CriticalAt j κ_j)
    (cκk : CriticalAt k κ_k)
    (hκ_lt : κ_j ∈ κ_k)
    (_hκk_lam : κ_k ∈ lam)
    (hiter_lam : ∀ n : Nat, natIter j κ_j n ∈ lam) :
    ∀ n : Nat, app k (natIter j κ_j n) = natIter j κ_j n
  | 0 => cκk.2.2 κ_j hκ_lt
  | n + 1 => by
      have ih := commuting_emb_fixes_natIter hcomm _cκj cκk hκ_lt _hκk_lam hiter_lam n
      change app k (app j (natIter j κ_j n)) = app j (natIter j κ_j n)
      rw [← hcomm (natIter j κ_j n) (hiter_lam n), ih]

/-- **Theorem 1.2 (`no_commuting_emb_crit_on_crit_tower`)**:
Under the same hypotheses, `κ_k` cannot equal `natIter j κ_j n` for any `n : Nat`. -/
theorem no_commuting_emb_crit_on_crit_tower {lam j k κ_j κ_k : V}
    (hcomm : ∀ α, α ∈ lam → app j (app k α) = app k (app j α))
    (cκj : CriticalAt j κ_j)
    (cκk : CriticalAt k κ_k)
    (hκ_lt : κ_j ∈ κ_k)
    (hκk_lam : κ_k ∈ lam)
    (hiter_lam : ∀ n : Nat, natIter j κ_j n ∈ lam)
    (n : Nat)
    (heq : κ_k = natIter j κ_j n) :
    False := by
  have hfix : app k (natIter j κ_j n) = natIter j κ_j n :=
    commuting_emb_fixes_natIter hcomm cκj cκk hκ_lt hκk_lam hiter_lam n
  rw [← heq] at hfix
  exact cκk.2.1 hfix

/-- **Theorem 1.3 (`commuting_emb_preserves_crit_bands`)**:
If `k : V_{λ+2} ≺ V_{λ+2}` commutes with `j` on `lam` with `κ_j ∈ κ_k ∈ lam`, then for every
`n : Nat` and every `α ∈ lam` with `α ∈ natIter j κ_j n`, `app k α ∈ natIter j κ_j n`. -/
theorem commuting_emb_preserves_crit_bands {lam j k κ_j κ_k : V}
    (cL : ClosedRank lam)
    (ek : Elementary (vRank (succ (succ lam))) k)
    (hcomm : ∀ α, α ∈ lam → app j (app k α) = app k (app j α))
    (cκj : CriticalAt j κ_j)
    (cκk : CriticalAt k κ_k)
    (hκ_lt : κ_j ∈ κ_k)
    (hκk_lam : κ_k ∈ lam)
    (hiter_lam : ∀ n : Nat, natIter j κ_j n ∈ lam)
    (n : Nat) {α : V}
    (hα_lam : α ∈ lam)
    (hα_lt : α ∈ natIter j κ_j n) :
    app k α ∈ natIter j κ_j n := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2_cliff cL
  have hαM : α ∈ vRank (succ (succ lam)) := hM _ hlamM α hα_lam
  have hnM : natIter j κ_j n ∈ vRank (succ (succ lam)) := hM _ hlamM _ (hiter_lam n)
  have himg : app k α ∈ app k (natIter j κ_j n) :=
    ((ek.fragment hM).preserves hαM hnM).mp hα_lt
  rwa [commuting_emb_fixes_natIter hcomm cκj cκk hκ_lt hκk_lam hiter_lam n] at himg

/-- **Theorem 1.4 (`commuting_emb_preserves_crit_intervals`)**:
Strengthening of `commuting_emb_preserves_crit_bands`: `k` maps each critical-tower band
`[natIter j κ_j m, natIter j κ_j n)` into itself. -/
theorem commuting_emb_preserves_crit_intervals {lam j k κ_j κ_k : V}
    (cL : ClosedRank lam)
    (ek : Elementary (vRank (succ (succ lam))) k)
    (hcomm : ∀ α, α ∈ lam → app j (app k α) = app k (app j α))
    (cκj : CriticalAt j κ_j)
    (cκk : CriticalAt k κ_k)
    (hκ_lt : κ_j ∈ κ_k)
    (hκk_lam : κ_k ∈ lam)
    (hiter_lam : ∀ n : Nat, natIter j κ_j n ∈ lam)
    (m n : Nat) {α : V}
    (hα_lam : α ∈ lam)
    (hα_ge : natIter j κ_j m ⊆ α)
    (hα_lt : α ∈ natIter j κ_j n) :
    natIter j κ_j m ⊆ app k α ∧ app k α ∈ natIter j κ_j n := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2_cliff cL
  have hαM : α ∈ vRank (succ (succ lam)) := hM _ hlamM α hα_lam
  have hα_ord : Ord α := cL.ord.mem hα_lam
  have hm_lam : natIter j κ_j m ∈ lam := hiter_lam m
  have hm_ord : Ord (natIter j κ_j m) := cL.ord.mem hm_lam
  have hmM : natIter j κ_j m ∈ vRank (succ (succ lam)) := hM _ hlamM _ hm_lam
  have hkα_ord : Ord (app k α) := elemEmb_app_ord hM ek hαM hα_ord
  have hfix_m : app k (natIter j κ_j m) = natIter j κ_j m :=
    commuting_emb_fixes_natIter hcomm cκj cκk hκ_lt hκk_lam hiter_lam m
  have hge_img : natIter j κ_j m ⊆ app k α := by
    rcases hm_ord.trichotomy hα_ord with hlt | heq | hgt
    · have himg : app k (natIter j κ_j m) ∈ app k α :=
        ((ek.fragment hM).preserves hmM hαM).mp hlt
      rw [hfix_m] at himg
      exact hkα_ord.mem_subset himg
    · rw [heq]; exact elemEmb_ord_subset_image hM ek hαM hα_ord
    · exact (ord_irrefl_cliff hα_ord (hα_ge α hgt)).elim
  exact ⟨hge_img, commuting_emb_preserves_crit_bands
    cL ek hcomm cκj cκk hκ_lt hκk_lam hiter_lam n hα_lam hα_lt⟩

/-! ## Section 2: Theorem Family 2 — Pure-`ZF` `j`-Fixed Embedding Critical-Order Cliff -/

private def isOrdFormulaCliff {α : Type} (x : α) : Formula α :=
  (Formula.all ((Formula.mem none (some x)).imp
    (Formula.all ((Formula.mem none (some none)).imp (Formula.mem none (some (some x))))))).and
  (Formula.all ((Formula.mem none (some x)).imp
    (Formula.all ((Formula.mem none (some none)).imp
      (Formula.all ((Formula.mem none (some none)).imp (Formula.mem none (some (some none)))))))))

private theorem isOrdFormulaCliff_sat {M : V} (hM : TransSet M)
    {α : Type} (x : α) (v : α → V) (hx : v x ∈ M) :
    (isOrdFormulaCliff x).sat M v ↔ Ord (v x) := by
  simp only [isOrdFormulaCliff, Formula.sat, Formula.sat_imp, extendEnv]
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

private def isCritOfFormulaCliff : Formula (AddVars 2 Empty) :=
  (isOrdFormulaCliff none).and
    ((Formula.all ((Formula.mem none (some none)).imp
      (opMemFormula (some (some none)) none none))).and
     (Formula.neg (opMemFormula (some none) none none)))

private theorem isCritOfFormulaCliff_sat {M k x : V} (hM : TransSet M)
    (hkM : k ∈ M) (hxM : x ∈ M) :
    isCritOfFormulaCliff.sat M (env2Add k x) ↔
      Ord x ∧ (∀ β, β ∈ x → op β β ∈ k) ∧ op x x ∉ k := by
  simp only [isCritOfFormulaCliff, Formula.sat, Formula.sat_imp,
    isOrdFormulaCliff_sat hM none (env2Add k x) hxM,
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

/-- **Theorem 2.1 (`j_fixed_emb_crit_fixed_by_j`)**:
If `j : V_{λ+2} ≺ V_{λ+2}` and `k ∈ V_{λ+2}` is a `j`-fixed function on `lam` (`IsFun k lam lam`,
`app j k = k`) with `CriticalAt k κ_k` and `κ_k ∈ lam`, then `app j κ_k = κ_k`. -/
theorem j_fixed_emb_crit_fixed_by_j {lam j k κ_k : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (hkM : k ∈ vRank (succ (succ lam)))
    (hkFix : app j k = k)
    (hkfun : IsFun k lam lam)
    (cκk : CriticalAt k κ_k)
    (hκk_lam : κ_k ∈ lam) :
    app j κ_k = κ_k := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hκM : κ_k ∈ vRank (succ (succ lam)) := hM _ (lam_in_vlambda2_cliff cL) κ_k hκk_lam
  have hsat : isCritOfFormulaCliff.sat (vRank (succ (succ lam))) (env2Add k κ_k) := by
    rw [isCritOfFormulaCliff_sat hM hkM hκM]
    refine ⟨cκk.1, ?_, ?_⟩
    · intro β hβκ
      have hβ_lam : β ∈ lam := cL.ord.1 κ_k hκk_lam β hβκ
      exact hkfun.op_mem.mpr ⟨hβ_lam, (cκk.2.2 β hβκ).symm⟩
    · intro hop
      exact cκk.2.1 (hkfun.op_mem.mp hop).2.symm
  have himg := (ej.2 isCritOfFormulaCliff (env2Add k κ_k) (env2Add_in hkM hκM)).mp hsat
  have henv : (fun i => app j (env2Add k κ_k i)) = env2Add k (app j κ_k) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => exact hkFix
      | some e => exact nomatch e
  rw [henv] at himg
  have hjκ_crit := (isCritOfFormulaCliff_sat hM hkM (ej.1.app hκM)).mp himg
  rcases hjκ_crit.1.trichotomy cκk.1 with hlt | heq | hgt
  · have hβ_lam : app j κ_k ∈ lam := cL.ord.1 κ_k hκk_lam _ hlt
    have hop : op (app j κ_k) (app j κ_k) ∈ k :=
      hkfun.op_mem.mpr ⟨hβ_lam, (cκk.2.2 (app j κ_k) hlt).symm⟩
    exact (hjκ_crit.2.2 hop).elim
  · exact heq
  · have hop : op κ_k κ_k ∈ k := hjκ_crit.2.1 κ_k hgt
    exact (cκk.2.1 (hkfun.op_mem.mp hop).2.symm).elim

/-- **Theorem 2.2 (`no_j_fixed_emb_with_crit_in_crit_interval`)**:
Under `IsCritSup lam j κ_j`, no `j`-fixed `k ∈ V_{λ+2}` with `IsFun k lam lam` can have
`CriticalAt k κ_k` with `κ_j ⊆ κ_k` and `κ_k ∈ lam`. -/
theorem no_j_fixed_emb_with_crit_in_crit_interval {lam j k κ_j κ_k : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκj : CriticalAt j κ_j)
    (hκj_lam : κ_j ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ_j)
    (hkM : k ∈ vRank (succ (succ lam)))
    (hkFix : app j k = k)
    (hkfun : IsFun k lam lam)
    (cκk : CriticalAt k κ_k)
    (hκk_lam : κ_k ∈ lam)
    (hge : κ_j ⊆ κ_k) :
    False := by
  have hfix_κk : app j κ_k = κ_k :=
    j_fixed_emb_crit_fixed_by_j cL ej hkM hkFix hkfun cκk hκk_lam
  have hlt : κ_k ∈ app j κ_k :=
    elemEmb_moves_crit_interval cL ej cκj hκj_lam hfix_lam hsup hκk_lam hge
  rw [hfix_κk] at hlt
  exact ord_irrefl_cliff cκk.1 hlt

/-- **Theorem 2.3 (`no_j_fixed_emb_with_higher_or_equal_crit`)**:
Corollary refuting `κ_j = κ_k ∨ κ_j ∈ κ_k` for any `j`-fixed `k ∈ V_{λ+2}` with
`IsFun k lam lam` and `CriticalAt k κ_k` (`κ_k ∈ lam`). -/
theorem no_j_fixed_emb_with_higher_or_equal_crit {lam j k κ_j κ_k : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκj : CriticalAt j κ_j)
    (hκj_lam : κ_j ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ_j)
    (hkM : k ∈ vRank (succ (succ lam)))
    (hkFix : app j k = k)
    (hkfun : IsFun k lam lam)
    (cκk : CriticalAt k κ_k)
    (hκk_lam : κ_k ∈ lam)
    (hge : κ_j = κ_k ∨ κ_j ∈ κ_k) :
    False := by
  have hsub : κ_j ⊆ κ_k := by
    rcases hge with rfl | hlt
    · intro z hz; exact hz
    · exact cκk.1.mem_subset hlt
  exact no_j_fixed_emb_with_crit_in_crit_interval
    cL ej cκj hκj_lam hfix_lam hsup hkM hkFix hkfun cκk hκk_lam hsub

/-- **Theorem 2.4 (`j_fixed_emb_crit_below_j_crit`)**:
Positive form of the critical-order cliff: any `j`-fixed `k ∈ V_{λ+2}` with `IsFun k lam lam`
and `CriticalAt k κ_k` (`κ_k ∈ lam`) must satisfy `κ_k ∈ κ_j`. -/
theorem j_fixed_emb_crit_below_j_crit {lam j k κ_j κ_k : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκj : CriticalAt j κ_j)
    (hκj_lam : κ_j ∈ lam)
    (hfix_lam : app j lam = lam)
    (hsup : IsCritSup lam j κ_j)
    (hkM : k ∈ vRank (succ (succ lam)))
    (hkFix : app j k = k)
    (hkfun : IsFun k lam lam)
    (cκk : CriticalAt k κ_k)
    (hκk_lam : κ_k ∈ lam) :
    κ_k ∈ κ_j := by
  rcases cκk.1.trichotomy cκj.1 with hlt | heq | hgt
  · exact hlt
  · exact (no_j_fixed_emb_with_higher_or_equal_crit
      cL ej cκj hκj_lam hfix_lam hsup hkM hkFix hkfun cκk hκk_lam (.inl heq.symm)).elim
  · exact (no_j_fixed_emb_with_higher_or_equal_crit
      cL ej cκj hκj_lam hfix_lam hsup hkM hkFix hkfun cκk hκk_lam (.inr hgt)).elim

/-! ## Section 3: Theorem Family 3 — Non-Periodicity & Strict Monotonicity of Iterated Critical Points -/

/-- **Theorem 3.1 (`natIter_strict_mono`)**:
For any `j : V_{λ+2} ≺ V_{λ+2}` with `CriticalAt j κ` (`κ ∈ lam`) and `app j lam = lam`,
the critical sequence is strictly increasing: `m < n → natIter j κ m ∈ natIter j κ n`. -/
theorem natIter_strict_mono {lam j κ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam) :
    ∀ m n : Nat, m < n → natIter j κ m ∈ natIter j κ n := by
  intro m n hmn
  induction n with
  | zero => exact (Nat.not_lt_zero m hmn).elim
  | succ n ih =>
      have hstep : natIter j κ n ∈ natIter j κ (n + 1) :=
        natIter_strict_step_cliff cL ej cκ hκ_lam hfix_lam n
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · have hord_n1 : Ord (natIter j κ (n + 1)) :=
          (natIter_ord_cliff cL ej cκ.1 hκ_lam hfix_lam (n + 1)).1
        exact hord_n1.1 _ hstep _ (ih hlt)
      · exact hstep

/-- **Theorem 3.2 (`no_periodic_elemEmb_on_crit`)**:
For any `n : Nat` with `0 < n`, `natIter j κ n ≠ κ`. -/
theorem no_periodic_elemEmb_on_crit {lam j κ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (n : Nat)
    (hn : 0 < n)
    (hper : natIter j κ n = κ) :
    False := by
  have hlt : κ ∈ natIter j κ n :=
    natIter_strict_mono cL ej cκ hκ_lam hfix_lam 0 n hn
  rw [hper] at hlt
  exact ord_irrefl_cliff cκ.1 hlt

/-- **Theorem 3.3 (`no_finite_order_elemEmb_on_lam`)**:
No elementary embedding `j : V_{λ+2} ≺ V_{λ+2}` with `CriticalAt j κ` (`κ ∈ lam`) and
`app j lam = lam` can have finite order `n ≥ 1` on `lam`. -/
theorem no_finite_order_elemEmb_on_lam {lam j κ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (n : Nat)
    (hn : 0 < n)
    (horder : ∀ α, α ∈ lam → natIter j α n = α) :
    False :=
  no_periodic_elemEmb_on_crit cL ej cκ hκ_lam hfix_lam n hn (horder κ hκ_lam)

end PureZFCommutingEmbeddingsAndCritOrderCliff

/-! ## Section 4: First-Order `Bk.ModelsZFAxioms` Lifted Theorems -/

theorem ModelsZFAxioms.commuting_emb_fixes_natIter
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j k κ_j κ_k : V,
      (∀ α, α ∈ lam → app j (app k α) = app k (app j α)) →
      CriticalAt j κ_j → CriticalAt k κ_k →
      κ_j ∈ κ_k → κ_k ∈ lam →
      (∀ n : Nat, natIter j κ_j n ∈ lam) →
      ∀ n : Nat, app k (natIter j κ_j n) = natIter j κ_j n := by
  letI := m.modelsZF.interface
  intro lam j k κ_j κ_k hcomm cκj cκk hκ_lt hκk_lam hiter_lam n
  exact _root_.Bk.commuting_emb_fixes_natIter hcomm cκj cκk hκ_lt hκk_lam hiter_lam n

theorem ModelsZFAxioms.no_commuting_emb_crit_on_crit_tower
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (lam j k κ_j κ_k : V) (n : Nat),
      (∀ α, α ∈ lam → app j (app k α) = app k (app j α)) →
      CriticalAt j κ_j → CriticalAt k κ_k →
      κ_j ∈ κ_k → κ_k ∈ lam →
      (∀ i : Nat, natIter j κ_j i ∈ lam) →
      κ_k = natIter j κ_j n →
      False := by
  letI := m.modelsZF.interface
  intro lam j k κ_j κ_k n hcomm cκj cκk hκ_lt hκk_lam hiter_lam heq
  exact _root_.Bk.no_commuting_emb_crit_on_crit_tower hcomm cκj cκk hκ_lt hκk_lam hiter_lam n heq

theorem ModelsZFAxioms.commuting_emb_preserves_crit_bands
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (lam j k κ_j κ_k α : V) (n : Nat),
      ClosedRank lam →
      Elementary (vRank (succ (succ lam))) k →
      (∀ β, β ∈ lam → app j (app k β) = app k (app j β)) →
      CriticalAt j κ_j → CriticalAt k κ_k →
      κ_j ∈ κ_k → κ_k ∈ lam →
      (∀ i : Nat, natIter j κ_j i ∈ lam) →
      α ∈ lam → α ∈ natIter j κ_j n →
      app k α ∈ natIter j κ_j n := by
  letI := m.modelsZF.interface
  intro lam j k κ_j κ_k α n cL ek hcomm cκj cκk hκ_lt hκk_lam hiter_lam hα_lam hα_lt
  exact _root_.Bk.commuting_emb_preserves_crit_bands
    cL ek hcomm cκj cκk hκ_lt hκk_lam hiter_lam n hα_lam hα_lt

theorem ModelsZFAxioms.j_fixed_emb_crit_fixed_by_j
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j k κ_k : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      k ∈ vRank (succ (succ lam)) → app j k = k →
      IsFun k lam lam → CriticalAt k κ_k → κ_k ∈ lam →
      app j κ_k = κ_k := by
  letI := m.modelsZF.interface
  intro lam j k κ_k cL ej hkM hkFix hkfun cκk hκk_lam
  exact _root_.Bk.j_fixed_emb_crit_fixed_by_j cL ej hkM hkFix hkfun cκk hκk_lam

theorem ModelsZFAxioms.no_j_fixed_emb_with_crit_in_crit_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j k κ_j κ_k : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ_j → κ_j ∈ lam → app j lam = lam → IsCritSup lam j κ_j →
      k ∈ vRank (succ (succ lam)) → app j k = k →
      IsFun k lam lam → CriticalAt k κ_k → κ_k ∈ lam → κ_j ⊆ κ_k →
      False := by
  letI := m.modelsZF.interface
  intro lam j k κ_j κ_k cL ej cκj hκj_lam hfix_lam hsup hkM hkFix hkfun cκk hκk_lam hge
  exact _root_.Bk.no_j_fixed_emb_with_crit_in_crit_interval
    cL ej cκj hκj_lam hfix_lam hsup hkM hkFix hkfun cκk hκk_lam hge

theorem ModelsZFAxioms.no_j_fixed_emb_with_higher_or_equal_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j k κ_j κ_k : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ_j → κ_j ∈ lam → app j lam = lam → IsCritSup lam j κ_j →
      k ∈ vRank (succ (succ lam)) → app j k = k →
      IsFun k lam lam → CriticalAt k κ_k → κ_k ∈ lam →
      (κ_j = κ_k ∨ κ_j ∈ κ_k) →
      False := by
  letI := m.modelsZF.interface
  intro lam j k κ_j κ_k cL ej cκj hκj_lam hfix_lam hsup hkM hkFix hkfun cκk hκk_lam hge
  exact _root_.Bk.no_j_fixed_emb_with_higher_or_equal_crit
    cL ej cκj hκj_lam hfix_lam hsup hkM hkFix hkfun cκk hκk_lam hge

theorem ModelsZFAxioms.j_fixed_emb_crit_below_j_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j k κ_j κ_k : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ_j → κ_j ∈ lam → app j lam = lam → IsCritSup lam j κ_j →
      k ∈ vRank (succ (succ lam)) → app j k = k →
      IsFun k lam lam → CriticalAt k κ_k → κ_k ∈ lam →
      κ_k ∈ κ_j := by
  letI := m.modelsZF.interface
  intro lam j k κ_j κ_k cL ej cκj hκj_lam hfix_lam hsup hkM hkFix hkfun cκk hκk_lam
  exact _root_.Bk.j_fixed_emb_crit_below_j_crit
    cL ej cκj hκj_lam hfix_lam hsup hkM hkFix hkfun cκk hκk_lam

theorem ModelsZFAxioms.natIter_strict_mono
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      ∀ m n : Nat, m < n → natIter j κ m ∈ natIter j κ n := by
  letI := m.modelsZF.interface
  intro lam j κ cL ej cκ hκ_lam hfix_lam m n hmn
  exact _root_.Bk.natIter_strict_mono cL ej cκ hκ_lam hfix_lam m n hmn

theorem ModelsZFAxioms.no_periodic_elemEmb_on_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (lam j κ : V) (n : Nat), ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      0 < n → natIter j κ n = κ →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ n cL ej cκ hκ_lam hfix_lam hn hper
  exact _root_.Bk.no_periodic_elemEmb_on_crit cL ej cκ hκ_lam hfix_lam n hn hper

theorem ModelsZFAxioms.no_finite_order_elemEmb_on_lam
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (lam j κ : V) (n : Nat), ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      0 < n → (∀ α, α ∈ lam → natIter j α n = α) →
      False := by
  letI := m.modelsZF.interface
  intro lam j κ n cL ej cκ hκ_lam hfix_lam hn horder
  exact _root_.Bk.no_finite_order_elemEmb_on_lam cL ej cκ hκ_lam hfix_lam n hn horder

end
end Bk
