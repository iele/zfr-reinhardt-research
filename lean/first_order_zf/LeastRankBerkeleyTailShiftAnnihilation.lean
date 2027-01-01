import LeastRankBerkeleySelfAppCofinal

/-!
# End-to-End First-Order `ZF` Laver-Push `testMaps(h)` All-Pass Tower & Unconditional Tail-Shift Residual Annihilation

Built directly on top of `LeastRankBerkeleySelfAppCofinal.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
closing the `Wave 48 Gen-144`–`147` set-theoretic abstraction boundary **100% end-to-end across
every first-order model of `ZF`** (including externally nonstandard models with nonstandard
`omega V`, **zero `AC`**, **zero `DC`**):

1. **`laverTestPushSeq` & `laverTestPushSeq_spec`:**
   For any `ClosedLimit τ`, `j : V_τ ≺ V_τ`, and `Ord h` (`h ∈ τ`, `app j h = h`), restricting
   `j` to `arena (succ h)` produces `f_0 := graph (arena (succ h)) (app j) ∈ testMaps h ∈ vRank τ`,
   and pushing inside `vRank τ` via `P := iterCritSeq j f_0 = omegaRec f_0 (app j)` produces a
   single explicit set `P ∈ funcs (omega V) (testMaps h) ⊆ vRank τ` such that for all `n ∈ omega V`:
   - `app P n ∈ testMaps h` and `LocalGood h (app P n)`,
   - whenever `WFOn (KW h h) (KRel h h)` and `s` is a `j`-fixed `KW h h`-sequence (`ListAt h s`),
     **`Pass h s (app P n)`** holds for **every** `n ∈ omega V`, and
   - **Exact Tail-Shift Law:** `app (app j P) n = app P (succ n)`.

2. **`laverTestPushSeq_movedSet_nested` & `laverTestPushSeq_strict_crit_step`:**
   - Across **all** `n ∈ omega V` and **all** of `h` (including above `critSup j κ`):
     `movedSet (app P (succ n)) h ⊆ movedSet (app P n) h` ($A_{n+1} \subseteq A_n$).
   - Whenever `CriticalAt j κ` (`κ ∈ τ`) with `critSup j κ ⊆ h`, at every `n ∈ omega V` the
     iterated critical point `κ_n := app (iterCritSeq j κ) n` satisfies `CriticalAt (app P n) κ_n`
     and `κ_n ∈ movedSet (app P n) h ∧ κ_n ∉ movedSet (app P (succ n)) h` ($A_{n+1} \subsetneq A_n$).

3. **`laver_push_residual_moved_empty` & `ModelsZFAxioms.laver_push_residual_moved_empty`
   (Unconditional First-Order `ZF` Tail-Shift Residual Annihilation $A_\infty = \emptyset$):**
   Even though `app j P ≠ P`, first-step nesting $A_1 \subseteq A_0$ forces
   `residualMoved h (app j P) = residualMoved h P`, whence `MT2` preservation gives
   `app j (residualMoved h P) = residualMoved h P` ($j(A_\infty) = A_\infty$). If $A_\infty \neq \emptyset$,
   its least ordinal `z := first A_∞ ∈ A_∞` satisfies `app j z = app j (first A_∞) = first (app j A_∞) = z`,
   forcing `app f_0 z = app j z = z` (`z ∉ A_0`) — contradiction (`⊢ False`)!
   Hence **`residualMoved h P = ∅`** unconditionally across **all** `h ∈ τ` fixed by `j`, and every
   `x ∈ h` evacuates to a unique least finite stage `firstEvacStage h P x ∈ omega V`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Internal Laver-Push `testMaps(h)` Witness Sequence `P = iterCritSeq j f_0` -/

/-- Base `arena (succ h)` restriction `f_0 = j ↾ arena(h^+)` of an external embedding `j`. -/
def baseTestMap (h j : V) : V :=
  graph (arena (succ h)) (app j)

/-- Internal `ω^V`-indexed Laver-push witness sequence `P = ⟨j^n(j ↾ arena(h^+)) : n ∈ ω^V⟩`. -/
def laverTestPushSeq (h j : V) : V :=
  iterCritSeq j (baseTestMap h j)

/-- The super-critical residual moved set `A_∞(h, P) = {x ∈ h | ∀ n ∈ ω^V, x ∈ movedSet (P(n)) h}`. -/
def residualMoved (h P : V) : V :=
  sep h (fun x => ∀ n, n ∈ omega V → x ∈ movedSet (app P n) h)

/-- The non-empty set `{n ∈ ω^V | x ∉ movedSet (P(n)) h}` of evacuation stages for `x ∈ h`. -/
def evacStages (h P x : V) : V :=
  sep (omega V) (fun n => x ∉ movedSet (app P n) h)

/-- The unique least finite Laver stage `ν_Ord(x) ∈ ω^V` at which `P(k)` fixes `x ∈ h`. -/
def firstEvacStage (h P x : V) : V :=
  first (evacStages h P x)

theorem mem_residualMoved {h P x : V} :
    x ∈ residualMoved h P ↔ x ∈ h ∧ ∀ n, n ∈ omega V → x ∈ movedSet (app P n) h :=
  mem_sep (by definable)

theorem MT.residualMoved_mt {τ : V} (cτ : ClosedLimit τ) :
    MT2 (vRank τ) (residualMoved (V := V)) := by
  intro Γ h P dh dP
  have hM := trans_vRank cτ.ord
  exact MT.sep_mt cτ dh
    (MP.ball hM (MT.omega_mt cτ)
      (.mem MT.last.old (MT.movedSet_mt cτ (MT.app_mt cτ dP.old.old .last) dh.old.old)))
    (fun _ => by definable)

/-- Base `f_0 = baseTestMap h j` lies in `testMaps h`, satisfies `LocalGood h f_0`, and agrees
    with `j` across all of `arena (succ h)`. -/
theorem baseTestMap_good {τ j h : V}
    (cτ : ClosedLimit τ) (ej : Elementary (vRank τ) j)
    (oh : Ord h) (hh : h ∈ τ) (hfixh : app j h = h) :
    baseTestMap h j ∈ testMaps h ∧
    LocalGood h (baseTestMap h j) ∧
    Agree (succ h) j (baseTestMap h j) := by
  have hhM : h ∈ vRank τ := ord_mem_vRank cτ.ord hh
  have hshM : succ h ∈ vRank τ := cτ.succ_mem hhM
  have hfix_sh : app j (succ h) = succ h := by
    rw [ej.preserves_MT1 (MT.succ_mt cτ) hhM, hfixh]
  have m : LowerMap (succ h) (localRecord (succ h)) j :=
    ej.lowerMap_of_closedLimit cτ oh.succ hshM hfix_sh
  have dj : T₁ (app j) := by definable
  have r : Agree (succ h) j (baseTestMap h j) := fun _ hi => app_graph dj hi
  have ht : baseTestMap h j ∈ testMaps h :=
    mem_funcs.mpr (isFun_graph dj m.closed)
  have live : LocalGood h (baseTestMap h j) :=
    (m.good oh.succ (self_mem_succ h) hfixh r).toRowGood oh
  exact ⟨ht, live, r⟩

/-- Specification of the internal Laver-push sequence `P = laverTestPushSeq h j ∈ vRank τ`,
    including `testMaps h` membership, `LocalGood h`, `Pass h s` preservation, and exact
    tail-shift `app (app j P) n = app P (succ n)` across all `n ∈ omega V`. -/
theorem laverTestPushSeq_spec {τ j h : V}
    (cτ : ClosedLimit τ) (ej : Elementary (vRank τ) j)
    (oh : Ord h) (hh : h ∈ τ) (hfixh : app j h = h) :
    let P := laverTestPushSeq h j
    IsFun P (omega V) (testMaps h) ∧
    P ∈ vRank τ ∧
    (∀ n, n ∈ omega V → app P n ∈ testMaps h ∧ LocalGood h (app P n)) ∧
    (∀ s, WFOn (KW h h) (KRel h h) → ListAt h s →
      (∀ m, m ∈ omega V → app s m ∈ KW h h) → app j s = s →
      ∀ n, n ∈ omega V → Pass h s (app P n)) ∧
    IsFun (app j P) (omega V) (testMaps h) ∧
    (∀ n, n ∈ omega V → app (app j P) n = app P (succ n)) := by
  intro P
  have hM := trans_vRank cτ.ord
  have dj : T₁ (app j) := by definable
  have hhM : h ∈ vRank τ := ord_mem_vRank cτ.ord hh
  have htmM : testMaps h ∈ vRank τ :=
    cτ.funcs_mem (cτ.arena_mem (cτ.succ_mem hhM)) (cτ.arena_mem (cτ.succ_mem hhM))
  have hfix_tm : app j (testMaps h) = testMaps h := by
    rw [ej.preserves_MT1 (MT.testMaps_mt cτ) hhM, hfixh]
  obtain ⟨hf0_tm, hf0_lg, hf0_agr⟩ := baseTestMap_good cτ ej oh hh hfixh
  -- 1. Induction across `n ∈ omega V` for `app P n ∈ testMaps h ∧ LocalGood h (app P n)`:
  have dInv : D₁ (fun n => app P n ∈ testMaps h ∧ LocalGood h (app P n)) :=
    fun {_ _} dn => .and (.mem (app_df (.par P) dn) (.par (testMaps h)))
      (LocalGood_df (.par h) (app_df (.par P) dn))
  have hall : ∀ n, n ∈ omega V → app P n ∈ testMaps h ∧ LocalGood h (app P n) := by
    refine omega_induction _ dInv ?_ ?_
    · unfold P laverTestPushSeq iterCritSeq
      rw [omegaRec_zero dj]
      exact ⟨hf0_tm, hf0_lg⟩
    · intro n hn ⟨hfn_tm, hfn_lg⟩
      have hfnM : app P n ∈ vRank τ := hM _ htmM _ hfn_tm
      have hsn : app P (succ n) = app j (app P n) := omegaRec_succ dj hn
      have hj_tm : app j (app P n) ∈ testMaps h := by
        have h1 := (ej.mem_iff hfnM htmM).mp hfn_tm
        rwa [hfix_tm] at h1
      have hj_lgo : LocalGoodO h (app j (app P n)) := by
        have h1 := (ej.preserves_MP2 (MP.LocalGoodO_mp cτ) hhM hfnM).mp
          ((LocalGoodO_iff oh).mpr hfn_lg)
        rwa [hfixh] at h1
      rw [hsn]
      exact ⟨hj_tm, (LocalGoodO_iff oh).mp hj_lgo⟩
  -- 2. `P` is a function `omega V → testMaps h` and `P ∈ vRank τ`:
  have hP_fun : IsFun P (omega V) (testMaps h) := by
    refine ⟨?_, fun n hn => (hall n hn).1⟩
    unfold P laverTestPushSeq iterCritSeq omegaRec recGraph
    apply ext; intro z
    rw [mem_graph (by definable), mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by
      rw [app_graph (by definable) hx]
  have hPM : P ∈ vRank τ :=
    hM _ (cτ.funcs_mem cτ.omega_vRank htmM) _ (mem_funcs.mpr hP_fun)
  -- 3. `Pass h s (app P n)` for every `j`-fixed `KW h h`-sequence `s`:
  have hPass : ∀ s, WFOn (KW h h) (KRel h h) → ListAt h s →
      (∀ m, m ∈ omega V → app s m ∈ KW h h) → app j s = s →
      ∀ n, n ∈ omega V → Pass h s (app P n) := by
    intro s hwf hls heach hfixs
    have hshM : succ h ∈ vRank τ := cτ.succ_mem hhM
    have hfix_sh : app j (succ h) = succ h := by
      rw [ej.preserves_MT1 (MT.succ_mt cτ) hhM, hfixh]
    have mLow : LowerMap (succ h) (localRecord (succ h)) j :=
      ej.lowerMap_of_closedLimit cτ oh.succ hshM hfix_sh
    have hp0 : Pass h s (baseTestMap h j) :=
      mLow.passing oh.succ (self_mem_succ h) hfixh hf0_agr hwf hls heach hfixs
    have hsM : s ∈ vRank τ :=
      hM _ (cτ.funcs_mem cτ.omega_vRank (cτ.pow_mem (cτ.pow_mem hhM))) _ (mem_funcs.mpr hls)
    have dPass : D₁ (fun n => Pass h s (app P n)) := by
      unfold Pass; definable
    refine omega_induction _ dPass ?_ ?_
    · unfold P laverTestPushSeq iterCritSeq
      rw [omegaRec_zero dj]; exact hp0
    · intro n hn hpn
      have hfnM : app P n ∈ vRank τ := hM _ htmM _ (hall n hn).1
      have hsn : app P (succ n) = app j (app P n) := omegaRec_succ dj hn
      have hjp : Pass h s (app j (app P n)) := by
        have h1 := (ej.preserves_MP3 (MP.Pass_mp cτ) hhM hsM hfnM).mp hpn
        rwa [hfixh, hfixs] at h1
      rwa [hsn]
  -- 4. Exact tail-shift `app (app j P) n = app P (succ n)`:
  have hjP_fun : IsFun (app j P) (omega V) (testMaps h) := by
    have h1 := (ej.preserves_MP3 (MP.IsFun_mp cτ) hPM cτ.omega_vRank htmM).mp hP_fun
    rwa [ej.preserves_MT0 (MT.omega_mt cτ), hfix_tm] at h1
  have hTail : ∀ n, n ∈ omega V → app (app j P) n = app P (succ n) := by
    intro n hn
    have hnM : n ∈ vRank τ := hM _ cτ.omega_vRank _ hn
    have h1 : app j (app P n) = app (app j P) (app j n) :=
      ej.preserves_MT2 (MT.app_mt cτ) hPM hnM
    rw [ej.fixes_omega cτ n hn] at h1
    have hsn : app P (succ n) = app j (app P n) := omegaRec_succ dj hn
    exact h1.symm.trans hsn.symm
  exact ⟨hP_fun, hPM, hall, hPass, hjP_fun, hTail⟩

/-! ## 2. Moved-Set Nesting $A_{n+1} \subseteq A_n$ Across All of `h` & Strict Critical Drop -/

/-- On `h`, `LocalGood h t` makes `x ∈ movedSet t h ↔ app t x ≠ x` for every `x ∈ h`. -/
theorem mem_movedSet_iff_ne_of_localGood {h t x : V}
    (lg : LocalGood h t) (hx : x ∈ h) :
    x ∈ movedSet t h ↔ app t x ≠ x := by
  rw [mem_movedSet]
  constructor
  · rintro ⟨_, hlt⟩ heq
    rw [heq] at hlt
    exact mem_not_self x hlt
  · intro hne
    rcases (lg.low x hx).2 with heq | hlt
    · exact (hne heq.symm).elim
    · exact ⟨hx, hlt⟩

/-- **First-Order `ZF` Moved-Set Nesting Theorem (`laverTestPushSeq_movedSet_nested`):**
    Across **every** `n ∈ omega V` and **all** of `h` (even above `critSup j κ`),
    `movedSet (app P (succ n)) h ⊆ movedSet (app P n) h` ($A_{n+1} \subseteq A_n$). -/
theorem laverTestPushSeq_movedSet_nested {τ j h : V}
    (cτ : ClosedLimit τ) (ej : Elementary (vRank τ) j)
    (oh : Ord h) (hh : h ∈ τ) (hfixh : app j h = h) :
    let P := laverTestPushSeq h j
    ∀ n, n ∈ omega V →
      movedSet (app P (succ n)) h ⊆ movedSet (app P n) h := by
  intro P
  have hM := trans_vRank cτ.ord
  have dj : T₁ (app j) := by definable
  have hhM : h ∈ vRank τ := ord_mem_vRank cτ.ord hh
  have htmM : testMaps h ∈ vRank τ :=
    cτ.funcs_mem (cτ.arena_mem (cτ.succ_mem hhM)) (cτ.arena_mem (cτ.succ_mem hhM))
  obtain ⟨_, _, hEach, _, _, _⟩ := laverTestPushSeq_spec cτ ej oh hh hfixh
  obtain ⟨_, _, hf0_agr⟩ := baseTestMap_good cτ ej oh hh hfixh
  -- 1. Base case `n = ∅` (`A_1 ⊆ A_0`): contrapositively, `app f_0 x = x → app f_1 x = x`:
  have hBase : movedSet (app P (succ ∅)) h ⊆ movedSet (app P ∅) h := by
    intro x hx1
    have hxh : x ∈ h := (mem_movedSet.mp hx1).1
    have lg0 : LocalGood h (app P ∅) := (hEach ∅ empty_mem_omega).2
    have lg1 : LocalGood h (app P (succ ∅)) := (hEach (succ ∅) (succ_mem_omega empty_mem_omega)).2
    have hne1 : app (app P (succ ∅)) x ≠ x :=
      (mem_movedSet_iff_ne_of_localGood lg1 hxh).mp hx1
    refine (mem_movedSet_iff_ne_of_localGood lg0 hxh).mpr ?_
    intro hfix0
    have hf0_eq : app P ∅ = baseTestMap h j := omegaRec_zero dj
    have hf1_eq : app P (succ ∅) = app j (app P ∅) := omegaRec_succ dj empty_mem_omega
    have hx_ar : x ∈ arena (succ h) :=
      arena_ord oh.succ (oh.succ.mem_trans (self_mem_succ h) hxh)
    have hjx : app j x = x := by
      have h1 := hf0_agr x hx_ar
      rw [← hf0_eq, hfix0] at h1
      exact h1.symm
    have hf0M : app P ∅ ∈ vRank τ := hM _ htmM _ (hEach ∅ empty_mem_omega).1
    have hxM : x ∈ vRank τ := hM _ hhM _ hxh
    have hpush : app j (app (app P ∅) x) = app (app j (app P ∅)) (app j x) :=
      ej.preserves_MT2 (MT.app_mt cτ) hf0M hxM
    rw [hfix0, hjx, ← hf1_eq] at hpush
    exact hne1 hpush.symm
  -- 2. Inductive step `n → succ n` by pushing the `MP3` formula `movedSet g u ⊆ movedSet f u`:
  let Nest3 : V → V → V → Prop := fun u f g => movedSet g u ⊆ movedSet f u
  have dNest : D₁ (fun n => movedSet (app P (succ n)) h ⊆ movedSet (app P n) h) := by
    unfold movedSet; definable
  have mpNest : MP3 (vRank τ) Nest3 :=
    fun du df dg => MT.sub hM (MT.movedSet_mt cτ dg du) (MT.movedSet_mt cτ df du)
  refine omega_induction _ dNest hBase ?_
  intro n hn ihn
  have hfnM : app P n ∈ vRank τ := hM _ htmM _ (hEach n hn).1
  have hfn1M : app P (succ n) ∈ vRank τ := hM _ htmM _ (hEach (succ n) (succ_mem_omega hn)).1
  have hsn : app P (succ n) = app j (app P n) := omegaRec_succ dj hn
  have hssn : app P (succ (succ n)) = app j (app P (succ n)) :=
    omegaRec_succ dj (succ_mem_omega hn)
  have hjNest : Nest3 (app j h) (app j (app P n)) (app j (app P (succ n))) :=
    (ej.preserves_MP3 mpNest hhM hfnM hfn1M).mp ihn
  change movedSet (app j (app P (succ n))) (app j h) ⊆ movedSet (app j (app P n)) (app j h) at hjNest
  rwa [hfixh, ← hsn, ← hssn] at hjNest

/-- Strict critical-point separation `κ_n ∈ A_n \ A_{n+1}` whenever `critSup j κ ⊆ h`. -/
theorem laverTestPushSeq_strict_crit_step {τ j κ h : V}
    (cτ : ClosedLimit τ) (ej : Elementary (vRank τ) j)
    (cpj : CriticalAt j κ) (hκτ : κ ∈ τ)
    (oh : Ord h) (hh : h ∈ τ) (hfixh : app j h = h)
    (hsup : critSup j κ ⊆ h) :
    let P := laverTestPushSeq h j
    ∀ n, n ∈ omega V →
      let κn := app (iterCritSeq j κ) n
      CriticalAt (app P n) κn ∧
      κn ∈ movedSet (app P n) h ∧
      κn ∉ movedSet (app P (succ n)) h := by
  intro P
  have hM := trans_vRank cτ.ord
  have dj : T₁ (app j) := by definable
  have hhM : h ∈ vRank τ := ord_mem_vRank cτ.ord hh
  have htmM : testMaps h ∈ vRank τ :=
    cτ.funcs_mem (cτ.arena_mem (cτ.succ_mem hhM)) (cτ.arena_mem (cτ.succ_mem hhM))
  obtain ⟨hCritProps, _, hInSup, hκInSup⟩ := iterCritSeq_props cτ ej cpj hκτ
  obtain ⟨_, _, hEach, _, _, _⟩ := laverTestPushSeq_spec cτ ej oh hh hfixh
  obtain ⟨_, _, hf0_agr⟩ := baseTestMap_good cτ ej oh hh hfixh
  -- 1. Prove `CriticalAt (app P n) (app (iterCritSeq j κ) n)` by `omega_induction`:
  have hcp0 : CriticalAt (app P ∅) (app (iterCritSeq j κ) ∅) := by
    have hf0_eq : app P ∅ = baseTestMap h j := omegaRec_zero dj
    have hκ0_eq : app (iterCritSeq j κ) ∅ = κ := omegaRec_zero dj
    rw [hf0_eq, hκ0_eq]
    have hκh : κ ∈ h := hsup κ hκInSup
    have hκ_ar : κ ∈ arena (succ h) :=
      arena_ord oh.succ (oh.succ.mem_trans (self_mem_succ h) hκh)
    refine ⟨cpj.1, ?_, ?_⟩
    · rw [hf0_agr κ hκ_ar]; exact cpj.2.1
    · intro y hy
      have hyh : y ∈ h := oh.mem_trans hκh hy
      have hy_ar : y ∈ arena (succ h) :=
        arena_ord oh.succ (oh.succ.mem_trans (self_mem_succ h) hyh)
      rw [hf0_agr y hy_ar]; exact cpj.2.2 y hy
  have dCp : D₁ (fun n => CriticalAt (app P n) (app (iterCritSeq j κ) n)) :=
    fun {_ _} dn => CriticalAt_df (app_df (.par P) dn) (app_df (.par (iterCritSeq j κ)) dn)
  have hallCp : ∀ n, n ∈ omega V → CriticalAt (app P n) (app (iterCritSeq j κ) n) := by
    refine omega_induction _ dCp hcp0 ?_
    intro n hn ih
    have hfnM : app P n ∈ vRank τ := hM _ htmM _ (hEach n hn).1
    have hκnM : app (iterCritSeq j κ) n ∈ vRank τ :=
      ord_mem_vRank cτ.ord (hCritProps n hn).2.1
    have hsnP : app P (succ n) = app j (app P n) := omegaRec_succ dj hn
    have hsnκ : app (iterCritSeq j κ) (succ n) = app j (app (iterCritSeq j κ) n) :=
      omegaRec_succ dj hn
    rw [hsnP, hsnκ]
    exact (ej.preserves_MP2 (MP.CriticalAt_mp cτ) hfnM hκnM).mp ih
  -- 2. Deduce `κ_n ∈ A_n \ A_{n+1}`:
  intro n hn
  have cpn := hallCp n hn
  have cpn1 := hallCp (succ n) (succ_mem_omega hn)
  have hκnh : app (iterCritSeq j κ) n ∈ h := hsup _ (hInSup n hn)
  have hκn_lt : app (iterCritSeq j κ) n ∈ app (iterCritSeq j κ) (succ n) :=
    (hCritProps n hn).2.2
  have lg_n : LocalGood h (app P n) := (hEach n hn).2
  have lg_n1 : LocalGood h (app P (succ n)) := (hEach (succ n) (succ_mem_omega hn)).2
  have hInAn : app (iterCritSeq j κ) n ∈ movedSet (app P n) h :=
    (mem_movedSet_iff_ne_of_localGood lg_n hκnh).mpr cpn.2.1
  have hNotAn1 : app (iterCritSeq j κ) n ∉ movedSet (app P (succ n)) h := by
    rw [mem_movedSet_iff_ne_of_localGood lg_n1 hκnh]
    intro hne
    exact hne (cpn1.2.2 _ hκn_lt)
  exact ⟨cpn, hInAn, hNotAn1⟩

/-! ## 3. Unconditional First-Order `ZF` Tail-Shift Residual Annihilation ($A_\infty = \emptyset$) -/

/-- **First-Order `ZF` Tail-Shift Residual Annihilation Theorem (`laver_push_residual_moved_empty`):**
    For **any** `ClosedLimit τ`, `j : V_τ ≺ V_τ`, and `Ord h` (`h ∈ τ`, `app j h = h`),
    the super-critical residual moved set `residualMoved h (laverTestPushSeq h j)` is
    **unconditionally empty (`= ∅`)** in pure `ZF` (**zero `AC`, zero `DC`, zero `UA_wf`**),
    and every `x ∈ h` has a unique least finite evacuation stage `firstEvacStage h P x ∈ omega V`! -/
theorem laver_push_residual_moved_empty {τ j h : V}
    (cτ : ClosedLimit τ) (ej : Elementary (vRank τ) j)
    (oh : Ord h) (hh : h ∈ τ) (hfixh : app j h = h) :
    let P := laverTestPushSeq h j
    app j (residualMoved h P) = residualMoved h P ∧
    residualMoved h P = ∅ ∧
    (∀ x, x ∈ h →
      firstEvacStage h P x ∈ omega V ∧
      app (app P (firstEvacStage h P x)) x = x ∧
      (∀ k, k ∈ firstEvacStage h P x → app (app P k) x ≠ x)) := by
  intro P
  have dj : T₁ (app j) := by definable
  have hhM : h ∈ vRank τ := ord_mem_vRank cτ.ord hh
  obtain ⟨_, hPM, hEach, _, _, hTail⟩ := laverTestPushSeq_spec cτ ej oh hh hfixh
  obtain ⟨_, _, hf0_agr⟩ := baseTestMap_good cτ ej oh hh hfixh
  have hNest := laverTestPushSeq_movedSet_nested cτ ej oh hh hfixh
  -- 1. Tail-shift intersection equality `residualMoved h (app j P) = residualMoved h P`:
  have hTailEq : residualMoved h (app j P) = residualMoved h P := by
    apply ext; intro x
    rw [mem_residualMoved, mem_residualMoved]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hShifted k hk
      rcases omega_zero_or_succ hk with rfl | ⟨m, hm, rfl⟩
      · have h1 : x ∈ movedSet (app (app j P) ∅) h := hShifted ∅ empty_mem_omega
        rw [hTail ∅ empty_mem_omega] at h1
        exact hNest ∅ empty_mem_omega x h1
      · have hm1 : x ∈ movedSet (app (app j P) m) h := hShifted m hm
        rwa [hTail m hm] at hm1
    · intro hAll n hn
      rw [hTail n hn]
      exact hAll (succ n) (succ_mem_omega hn)
  -- 2. `j` fixes `A_∞ := residualMoved h P` (`app j A_∞ = A_∞`):
  have hFixRes : app j (residualMoved h P) = residualMoved h P := by
    rw [ej.preserves_MT2 (MT.residualMoved_mt cτ) hhM hPM, hfixh, hTailEq]
  -- 3. Prove `residualMoved h P = ∅` by `first A_∞` fixed-point contradiction:
  have hEmpty : residualMoved h P = ∅ := by
    apply Classical.byContradiction
    intro hne
    let A := residualMoved h P
    have hAsub : A ⊆ h := fun _ hz => (mem_residualMoved.mp hz).1
    have hAM : A ∈ vRank τ := cτ.sub_mem hhM hAsub
    obtain ⟨z, hzA, hmin⟩ := oh.minimal hAsub hne
    have hfirst : first A = z := by
      apply desc_eq (p := fun y => y ∈ A ∧ ∀ u, u ∈ A → y ⊆ u) ⟨hzA, hmin⟩
      intro y hy
      exact ext fun u => ⟨hy.2 z hzA u, hmin y hy.1 u⟩
    have hjz : app j z = z := by
      rw [← hfirst, ej.preserves_MT1 (MT.first_mt cτ) hAM, hFixRes]
    have hzh : z ∈ h := hAsub z hzA
    have hz_ar : z ∈ arena (succ h) :=
      arena_ord oh.succ (oh.succ.mem_trans (self_mem_succ h) hzh)
    have hf0_eq : app P ∅ = baseTestMap h j := omegaRec_zero dj
    have hf0_fix : app (app P ∅) z = z := by
      rw [hf0_eq, hf0_agr z hz_ar, hjz]
    have hz0 : z ∈ movedSet (app P ∅) h :=
      (mem_residualMoved.mp hzA).2 ∅ empty_mem_omega
    have lg0 : LocalGood h (app P ∅) := (hEach ∅ empty_mem_omega).2
    exact ((mem_movedSet_iff_ne_of_localGood lg0 hzh).mp hz0) hf0_fix
  -- 4. Constructive least finite evacuation stage `firstEvacStage h P x ∈ omega V`:
  refine ⟨hFixRes, hEmpty, ?_⟩
  intro x hxh
  have hNotRes : x ∉ residualMoved h P := by
    rw [hEmpty]; exact not_mem_empty x
  have hEx : ∃ n, n ∈ omega V ∧ x ∉ movedSet (app P n) h := by
    apply Classical.byContradiction
    intro hno
    apply hNotRes
    refine mem_residualMoved.mpr ⟨hxh, fun n hn => ?_⟩
    apply Classical.byContradiction
    intro hnotm
    exact hno ⟨n, hn, hnotm⟩
  let E := evacStages h P x
  have hEsub : E ⊆ omega V := fun _ hz => (mem_sep (by definable)).mp hz |>.1
  obtain ⟨n0, hn0ω, hn0not⟩ := hEx
  have hEne : E ≠ ∅ := neEmpty_of_mem ((mem_sep (by definable)).mpr ⟨hn0ω, hn0not⟩)
  obtain ⟨k0, hk0E, hk0min⟩ := ord_omega.minimal hEsub hEne
  have hfk : firstEvacStage h P x = k0 := by
    unfold firstEvacStage
    apply desc_eq (p := fun y => y ∈ E ∧ ∀ u, u ∈ E → y ⊆ u) ⟨hk0E, hk0min⟩
    intro y hy
    exact ext fun u => ⟨hy.2 k0 hk0E u, hk0min y hy.1 u⟩
  rw [hfk]
  obtain ⟨hk0ω, hk0not⟩ := (mem_sep (by definable)).mp hk0E
  have lg_k0 : LocalGood h (app P k0) := (hEach k0 hk0ω).2
  have hfix_k0 : app (app P k0) x = x := by
    apply Classical.byContradiction
    intro hne
    exact hk0not ((mem_movedSet_iff_ne_of_localGood lg_k0 hxh).mpr hne)
  refine ⟨hk0ω, hfix_k0, fun k hklt => ?_⟩
  have hkω : k ∈ omega V := ord_omega.mem_trans hk0ω hklt
  have lg_k : LocalGood h (app P k) := (hEach k hkω).2
  intro hfix_k
  have hkE : k ∈ E := (mem_sep (by definable)).mpr
    ⟨hkω, fun hm => ((mem_movedSet_iff_ne_of_localGood lg_k hxh).mp hm) hfix_k⟩
  exact mem_not_self k (hk0min k hkE k hklt)

/-- Unified first-order `ZF` synthesis under `LeastRankBerkeley lam` (`[ZF V]` level). -/
theorem least_rBC_laver_push_all_pass_evacuation {lam τ j κ h s : V}
    (hl : LeastRankBerkeley lam)
    (cτ : ClosedLimit τ) (hbsτ : betaStar lam ∈ τ) (hlamτ : lam ∈ τ)
    (ej : Elementary (vRank τ) j) (cpj : CriticalAt j κ) (hκlam : κ ∈ lam)
    (hfixlam : app j lam = lam)
    (oh : Ord h) (hlamh : lam ⊆ h) (hh : h ∈ τ) (hfixh : app j h = h)
    (hwf : WFOn (KW h h) (KRel h h)) (hls : ListAt h s)
    (heach : ∀ n, n ∈ omega V → app s n ∈ KW h h) (hfixs : app j s = s) :
    let P := laverTestPushSeq h j
    un (repl (omega V) (app (iterCritSeq j κ))) = lam ∧
    (∀ n, n ∈ omega V →
      app P n ∈ testMaps h ∧
      LocalGood h (app P n) ∧
      Pass h s (app P n) ∧
      CriticalAt (app P n) (app (iterCritSeq j κ) n) ∧
      app (iterCritSeq j κ) n ∈ movedSet (app P n) h ∧
      app (iterCritSeq j κ) n ∉ movedSet (app P (succ n)) h ∧
      movedSet (app P (succ n)) h ⊆ movedSet (app P n) h) ∧
    residualMoved h P = ∅ := by
  obtain ⟨_, _, _, hCof⟩ :=
    least_rBC_cofinality_omega_of_fixing hl cτ hbsτ hlamτ ej cpj hκlam hfixlam
  have hκτ : κ ∈ τ := cτ.ord.mem_trans hlamτ hκlam
  have hsup : critSup j κ ⊆ h := by
    unfold critSup; rw [hCof]; exact hlamh
  obtain ⟨_, _, hEach, hPass, _, _⟩ := laverTestPushSeq_spec cτ ej oh hh hfixh
  have hNest := laverTestPushSeq_movedSet_nested cτ ej oh hh hfixh
  have hCrit := laverTestPushSeq_strict_crit_step cτ ej cpj hκτ oh hh hfixh hsup
  obtain ⟨_, hEmpty, _⟩ := laver_push_residual_moved_empty cτ ej oh hh hfixh
  refine ⟨hCof, fun n hn => ?_, hEmpty⟩
  obtain ⟨hcp, hin, hnotin⟩ := hCrit n hn
  exact ⟨(hEach n hn).1, (hEach n hn).2, hPass s hwf hls heach hfixs n hn,
    hcp, hin, hnotin, hNest n hn⟩

end

/-! ## 4. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.laver_push_residual_moved_empty {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ τ j h : V,
      ClosedLimit τ → Elementary (vRank τ) j →
      Ord h → h ∈ τ → app j h = h →
      let P := laverTestPushSeq h j
      IsFun P (omega V) (testMaps h) ∧
      (∀ n, n ∈ omega V →
        app P n ∈ testMaps h ∧
        LocalGood h (app P n) ∧
        app (app j P) n = app P (succ n) ∧
        movedSet (app P (succ n)) h ⊆ movedSet (app P n) h) ∧
      app j (residualMoved h P) = residualMoved h P ∧
      residualMoved h P = ∅ ∧
      (∀ x, x ∈ h →
        firstEvacStage h P x ∈ omega V ∧
        app (app P (firstEvacStage h P x)) x = x ∧
        (∀ k, k ∈ firstEvacStage h P x → app (app P k) x ≠ x)) := by
  letI := m.modelsZF.interface
  intro τ j h cτ ej oh hh hfixh
  obtain ⟨hPfun, _, hEach, _, _, hTail⟩ := Bk.laverTestPushSeq_spec cτ ej oh hh hfixh
  have hNest := Bk.laverTestPushSeq_movedSet_nested cτ ej oh hh hfixh
  obtain ⟨hFixRes, hEmpty, hStage⟩ := Bk.laver_push_residual_moved_empty cτ ej oh hh hfixh
  exact ⟨hPfun,
    fun n hn => ⟨(hEach n hn).1, (hEach n hn).2, hTail n hn, hNest n hn⟩,
    hFixRes, hEmpty, hStage⟩

theorem ModelsZFAxioms.least_rBC_laver_push_all_pass_evacuation {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam τ j κ h s : V,
      LeastRankBerkeley lam →
      ClosedLimit τ → betaStar lam ∈ τ → lam ∈ τ →
      Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam → app j lam = lam →
      Ord h → lam ⊆ h → h ∈ τ → app j h = h →
      WFOn (KW h h) (KRel h h) → ListAt h s →
      (∀ n, n ∈ omega V → app s n ∈ KW h h) → app j s = s →
      let P := laverTestPushSeq h j
      un (repl (omega V) (app (iterCritSeq j κ))) = lam ∧
      (∀ n, n ∈ omega V →
        app P n ∈ testMaps h ∧
        LocalGood h (app P n) ∧
        Pass h s (app P n) ∧
        CriticalAt (app P n) (app (iterCritSeq j κ) n) ∧
        app (iterCritSeq j κ) n ∈ movedSet (app P n) h ∧
        app (iterCritSeq j κ) n ∉ movedSet (app P (succ n)) h ∧
        movedSet (app P (succ n)) h ⊆ movedSet (app P n) h) ∧
      residualMoved h P = ∅ := by
  letI := m.modelsZF.interface
  intro lam τ j κ h s hl cτ hbsτ hlamτ ej cpj hκlam hfixlam oh hlamh hh hfixh hwf hls heach hfixs
  exact Bk.least_rBC_laver_push_all_pass_evacuation
    hl cτ hbsτ hlamτ ej cpj hκlam hfixlam oh hlamh hh hfixh hwf hls heach hfixs

end Bk
