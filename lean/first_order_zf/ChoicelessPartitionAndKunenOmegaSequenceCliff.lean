import HODDichotomyAndVLambdaPlusTwoRigidity

/-!
# Choiceless Partition and Kunen `ω`-Sequence Obstruction at `V_{λ+2} ≺ V_{λ+2}`
(`Wave 71 Gen-181`, `LW-551`, Track IX)

Pure first-order `ZF` formalization (zero `AC`, zero `DC`, zero `WO`, zero `sorry`)
of the Kunen–Erdős–Hajnal `j`-fixed `ω`-Jónsson / partition obstruction for
elementary embeddings `j : V_{λ+2} ≺ V_{λ+2}` with `CriticalAt j κ` (`κ ∈ λ`)
and `app j lam = lam`.

Key theorems:
- `elemEmb_app_succ`: every `Elementary M j` over a transitive set preserves `succ`.
- `elemEmb_fixes_omega_pointwise`: every `Elementary M j` with `omega V ∈ M`
  fixes every `n ∈ omega V` (no `omega V ⊆ κ` assumption needed).
- `elemEmb_app_omega`: every `Elementary M j` with `omega V ∈ M` fixes `omega V`.
- `range_j_cofinal_in_lam`: `IsCofinalIn (repl lam (app j)) lam`.
- `pullback_omega_seq_in_range`: choiceless `desc`-based pullback of any
  `s : ω^V → j''lam` to `s' : ω^V → lam` with `s' ∈ V_{λ+2}` and `app j s' = s`.
- `no_vlambda2_elem_fixing_hits_crit_on_range`: sharpest pure-`ZF` `⊢ False`
  obstruction — no `j`-fixed `f : (ω^V → lam) → lam` in `V_{λ+2}` can send any
  `s : ω^V → j''lam` to `κ`.
- `no_vlambda2_elem_fixing_omega_jonsson`: no `j`-fixed `ω`-Jónsson function
  exists in `V_{λ+2}`.
- `no_vlambda2_elem_with_param_free_omega_jonsson`: no `ω`-Jónsson function
  uniquely definable in `(V_{λ+2}, ∈)` from a `j`-fixed parameter exists in
  `V_{λ+2}`.

All main theorems are lifted to `Bk.ModelsZFAxioms.*`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section Definitions

variable {V : Type} [ZF V]

/-- `A` is a cofinal subset of `lam`. -/
def IsCofinalIn (A lam : V) : Prop :=
  A ⊆ lam ∧ ∀ α, α ∈ lam → ∃ β, β ∈ A ∧ α ∈ β

/-- `f : (ω^V → lam) → lam` is an `ω`-Jónsson function on `lam`. -/
def IsOmegaJonsson (lam f : V) : Prop :=
  IsFun f (funcs (omega V) lam) lam ∧
  ∀ A, IsCofinalIn A lam → ∀ γ, γ ∈ lam → ∃ s, IsFun s (omega V) A ∧ app f s = γ

end Definitions

section PureZFLemmas

variable {V : Type} [ZF V]

/-- Every set is non-self-membered by foundation. -/
private theorem ord_irrefl {x : V} (_ : Ord x) : x ∉ x := by
  intro hx
  have hne : up x x ≠ ∅ := fun h0 => by
    have : x ∈ up x x := mem_up.mpr (.inl rfl)
    rw [h0] at this
    exact ZF.empty_ax x this
  obtain ⟨y, hy, hm⟩ := foundation hne
  rcases mem_up.mp hy with rfl | rfl <;> exact hm y hx (mem_up.mpr (.inl rfl))

/-- Pure first-order formula expressing `y = succ x` inside a transitive set. -/
private def isSuccFormula {α : Type} (y x : α) : Formula α :=
  Formula.all ((Formula.mem none (some y)).equiv
    ((Formula.mem none (some x)).or (Formula.eq none (some x))))

private theorem isSuccFormula_sat {M : V} (hM : TransSet M)
    {α : Type} (y x : α) (v : α → V) (hy : v y ∈ M) (hx : v x ∈ M) :
    (isSuccFormula y x).sat M v ↔ v y = succ (v x) := by
  simp only [isSuccFormula, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv]
  constructor
  · intro h
    apply ext
    intro z
    rw [mem_succ]
    by_cases hz : z ∈ M
    · exact h z hz
    · constructor
      · intro hzy; exact (hz (hM _ hy z hzy)).elim
      · rintro (hzx | rfl)
        · exact (hz (hM _ hx z hzx)).elim
        · exact (hz hx).elim
  · intro h z _
    rw [h, mem_succ]

/-- Every elementary embedding `j : M ≺ M` on a transitive set preserves `succ`. -/
theorem elemEmb_app_succ {M j x : V}
    (hM : TransSet M) (e : Elementary M j)
    (hxM : x ∈ M) (hsxM : succ x ∈ M) :
    app j (succ x) = succ (app j x) := by
  have hsat : (isSuccFormula false true).sat M (env2 x (succ x)) :=
    (isSuccFormula_sat hM false true (env2 x (succ x)) hsxM hxM).mpr rfl
  have himg := (e.2 (isSuccFormula false true) (env2 x (succ x)) (env2_in hxM hsxM)).mp hsat
  exact (isSuccFormula_sat hM false true (fun i => app j (env2 x (succ x) i))
    (e.1.app hsxM) (e.1.app hxM)).mp himg

/-- Every elementary embedding `j : M ≺ M` on a transitive set with `omega V ∈ M`
fixes every finite ordinal `n ∈ omega V` pointwise (zero `omega V ⊆ κ` assumption). -/
theorem elemEmb_fixes_omega_pointwise {M j : V}
    (hM : TransSet M) (e : Elementary M j) (hωM : omega V ∈ M) :
    ∀ n, n ∈ omega V → app j n = n := by
  refine omega_induction (fun n => app j n = n) (by definable) ?_ ?_
  · exact elemEmb_app_empty hM e (hM _ hωM _ empty_mem_omega)
  · intro n hn ih
    have hsn : succ n ∈ omega V := succ_mem_omega hn
    rw [elemEmb_app_succ hM e (hM _ hωM n hn) (hM _ hωM _ hsn), ih]

/-- First-order formula expressing `Ord x` inside a transitive set. -/
private def isOrdFormula {α : Type} (x : α) : Formula α :=
  (Formula.all ((Formula.mem none (some x)).imp
    (Formula.all ((Formula.mem none (some none)).imp (Formula.mem none (some (some x))))))).and
  (Formula.all ((Formula.mem none (some x)).imp
    (Formula.all ((Formula.mem none (some none)).imp
      (Formula.all ((Formula.mem none (some none)).imp (Formula.mem none (some (some none)))))))))

private theorem isOrdFormula_sat {M : V} (hM : TransSet M)
    {α : Type} (x : α) (v : α → V) (hx : v x ∈ M) :
    (isOrdFormula x).sat M v ↔ Ord (v x) := by
  simp only [isOrdFormula, Formula.sat, Formula.sat_imp, extendEnv]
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

/-- First-order formula expressing `∃ z ∈ M, z ∈ x` (`x ≠ ∅` for `x ∈ M`). -/
private def nonEmptyFormula {α : Type} (x : α) : Formula α :=
  Formula.ex (Formula.mem none (some x))

private theorem nonEmptyFormula_sat {M : V} (hM : TransSet M)
    {α : Type} (x : α) (v : α → V) (hx : v x ∈ M) :
    (nonEmptyFormula x).sat M v ↔ v x ≠ ∅ := by
  simp only [nonEmptyFormula, Formula.sat_ex', Formula.sat, extendEnv]
  constructor
  · rintro ⟨z, _, hz⟩ h0
    rw [h0] at hz
    exact ZF.empty_ax z hz
  · intro hne
    refine Classical.byContradiction fun h => hne ?_
    apply ext
    intro z
    exact ⟨fun hz => (h ⟨z, hM _ hx z hz, hz⟩).elim, fun hz => (ZF.empty_ax z hz).elim⟩

/-- First-order formula expressing that `w` is a limit ordinal. -/
private def isLimitOrdFormula {α : Type} (w : α) : Formula α :=
  (isOrdFormula w).and ((nonEmptyFormula w).and
    (Formula.all ((Formula.mem none (some w)).imp
      (Formula.ex ((Formula.mem none (some (some w))).and (Formula.mem (some none) none))))))

private theorem isLimitOrdFormula_sat {M : V} (hM : TransSet M)
    {α : Type} (w : α) (v : α → V) (hw : v w ∈ M) :
    (isLimitOrdFormula w).sat M v ↔
      Ord (v w) ∧ v w ≠ ∅ ∧ ∀ y, y ∈ v w → ∃ z, z ∈ v w ∧ y ∈ z := by
  simp only [isLimitOrdFormula, Formula.sat, isOrdFormula_sat hM w v hw,
    nonEmptyFormula_sat hM w v hw, Formula.sat_imp, Formula.sat_ex', extendEnv]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h y hy
    obtain ⟨z, _, hzw, hyz⟩ := h y (hM _ hw y hy) hy
    exact ⟨z, hzw, hyz⟩
  · intro h y _ hy
    obtain ⟨z, hzw, hyz⟩ := h y hy
    exact ⟨z, hM _ hw z hzw, hzw, hyz⟩

/-- First-order formula expressing `∀ y ∈ w, y = ∅ ∨ ∃ u, y = succ u`. -/
private def isZeroOrSuccAllFormula {α : Type} (w : α) : Formula α :=
  Formula.all ((Formula.mem none (some w)).imp
    ((Formula.all (Formula.neg (Formula.mem none (some none)))).or
      (Formula.ex (isSuccFormula (some none) none))))

private theorem isZeroOrSuccAllFormula_sat {M : V} (hM : TransSet M)
    {α : Type} (w : α) (v : α → V) (hw : v w ∈ M) :
    (isZeroOrSuccAllFormula w).sat M v ↔
      ∀ y, y ∈ v w → y = ∅ ∨ ∃ u, u ∈ M ∧ y = succ u := by
  simp only [isZeroOrSuccAllFormula, Formula.sat, Formula.sat_imp, Formula.sat_or,
    Formula.sat_ex', extendEnv]
  constructor
  · intro h y hy
    have hyM : y ∈ M := hM _ hw y hy
    rcases h y hyM hy with hz | ⟨u, huM, hs⟩
    · left
      apply ext
      intro t
      exact ⟨fun ht => (hz t (hM _ hyM t ht) ht).elim, fun ht => (ZF.empty_ax t ht).elim⟩
    · right
      exact ⟨u, huM, (isSuccFormula_sat hM (some none) none
        (extendEnv (extendEnv v y) u) hyM huM).mp hs⟩
  · intro h y hyM hy
    rcases h y hy with rfl | ⟨u, huM, hsu⟩
    · exact .inl fun t _ => ZF.empty_ax t
    · exact .inr ⟨u, huM, (isSuccFormula_sat hM (some none) none
        (extendEnv (extendEnv v y) u) hyM huM).mpr hsu⟩

/-- Every elementary embedding `j : M ≺ M` on a transitive set with `omega V ∈ M`
fixes `omega V`. -/
theorem elemEmb_app_omega {M j : V}
    (hM : TransSet M) (e : Elementary M j) (hωM : omega V ∈ M) :
    app j (omega V) = omega V := by
  have hω_lim : Ord (omega V) ∧ omega V ≠ ∅ ∧
      ∀ y, y ∈ omega V → ∃ z, z ∈ omega V ∧ y ∈ z := by
    refine ⟨ord_omega, ?_, fun y hy => ⟨succ y, succ_mem_omega hy, self_mem_succ y⟩⟩
    intro h0
    have := empty_mem_omega (V := V)
    rw [h0] at this
    exact ZF.empty_ax ∅ this
  have hω_zos : ∀ y, y ∈ omega V → y = ∅ ∨ ∃ u, u ∈ M ∧ y = succ u := by
    intro y hy
    rcases omega_zero_or_succ hy with rfl | ⟨u, hu, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨u, hM _ hωM u hu, rfl⟩
  have hjωM : app j (omega V) ∈ M := e.1.app hωM
  have hlim_img := (isLimitOrdFormula_sat hM () (fun _ => app j (omega V)) hjωM).mp
    ((e.2 (isLimitOrdFormula ()) (fun _ => omega V) (fun _ => hωM)).mp
      ((isLimitOrdFormula_sat hM () (fun _ => omega V) hωM).mpr hω_lim))
  have hzos_img := (isZeroOrSuccAllFormula_sat hM () (fun _ => app j (omega V)) hjωM).mp
    ((e.2 (isZeroOrSuccAllFormula ()) (fun _ => omega V) (fun _ => hωM)).mp
      ((isZeroOrSuccAllFormula_sat hM () (fun _ => omega V) hωM).mpr hω_zos))
  have hω_ind : InductiveSet (app j (omega V)) := by
    refine ⟨?_, ?_⟩
    · rcases ord_empty.trichotomy hlim_img.1 with h | h | h
      · exact h
      · exact (hlim_img.2.1 h.symm).elim
      · exact (ZF.empty_ax _ h).elim
    · intro n hn
      obtain ⟨z, hz, hnz⟩ := hlim_img.2.2 n hn
      have hsn_sub : succ n ⊆ z := by
        intro t ht
        rcases mem_succ.mp ht with htn | rfl
        · exact (hlim_img.1.mem hz).1 n hnz t htn
        · exact hnz
      rcases (hlim_img.1.mem hn).succ.trichotomy (hlim_img.1.mem hz) with hlt | heq | hgt
      · exact hlim_img.1.1 z hz (succ n) hlt
      · rwa [heq]
      · exact (ord_irrefl (hlim_img.1.mem hz) (hsn_sub _ hgt)).elim
  have hsub1 : omega V ⊆ app j (omega V) := omega_subset hω_ind
  have hsub2 : app j (omega V) ⊆ omega V := by
    rcases hlim_img.1.trichotomy ord_omega with hlt | heq | hgt
    · exact ord_omega.mem_subset hlt
    · intro z hz; rwa [← heq]
    · rcases hzos_img (omega V) hgt with h0 | ⟨u, _, hsu⟩
      · exact (hω_lim.2.1 h0).elim
      · have huω : u ∈ omega V := by
          have : u ∈ succ u := self_mem_succ u
          rwa [← hsu] at this
        have hsu_ω : succ u ∈ omega V := succ_mem_omega huω
        rw [← hsu] at hsu_ω
        exact (ord_irrefl ord_omega hsu_ω).elim
  exact ext fun z => ⟨fun hz => hsub2 z hz, fun hz => hsub1 z hz⟩

/-- For any elementary embedding `j : M ≺ M` on a transitive set, `j` preserves
ordinals in `M`. -/
theorem elemEmb_app_ord {M j α : V}
    (hM : TransSet M) (e : Elementary M j) (hαM : α ∈ M) (hα : Ord α) :
    Ord (app j α) :=
  (isOrdFormula_sat hM () (fun _ => app j α) (e.1.app hαM)).mp
    ((e.2 (isOrdFormula ()) (fun _ => α) (fun _ => hαM)).mp
      ((isOrdFormula_sat hM () (fun _ => α) hαM).mpr hα))

/-- Every elementary embedding `j : M ≺ M` on a transitive set satisfies
`α ⊆ app j α` for every ordinal `α ∈ M`. -/
theorem elemEmb_ord_subset_image {M j α : V}
    (hM : TransSet M) (e : Elementary M j) (hαM : α ∈ M) (hα : Ord α) :
    α ⊆ app j α := by
  have hfrag := e.fragment hM
  obtain ⟨S, hS⟩ := ZF.separate α (fun β => app j β ∈ β) (by definable)
  have hSempty : S = ∅ := by
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨m, hmS, hmin⟩ := hα.minimal (fun z hz => ((hS z).mp hz).1) hne
    have hmα : m ∈ α := ((hS m).mp hmS).1
    have hjm_lt_m : app j m ∈ m := ((hS m).mp hmS).2
    have hmM : m ∈ M := hM _ hαM m hmα
    have hjmM : app j m ∈ M := e.1.app hmM
    have hjjm_lt_jm : app j (app j m) ∈ app j m :=
      (hfrag.preserves hjmM hmM).mp hjm_lt_m
    have hjm_α : app j m ∈ α := hα.1 m hmα _ hjm_lt_m
    have hjmS : app j m ∈ S := (hS (app j m)).mpr ⟨hjm_α, hjjm_lt_jm⟩
    exact ord_irrefl (hα.mem hjm_α) (hmin (app j m) hjmS (app j m) hjm_lt_m)
  intro β hβα
  have hβM : β ∈ M := hM _ hαM β hβα
  have hjβ_ord : Ord (app j β) := elemEmb_app_ord hM e hβM (hα.mem hβα)
  have hnot_lt : app j β ∉ β := fun hlt => by
    have : β ∈ S := (hS β).mpr ⟨hβα, hlt⟩
    rw [hSempty] at this
    exact ZF.empty_ax β this
  have hjβ_lt_jα : app j β ∈ app j α := (hfrag.preserves hβM hαM).mp hβα
  have hjα_ord : Ord (app j α) := elemEmb_app_ord hM e hαM hα
  rcases (hα.mem hβα).trichotomy hjβ_ord with hlt | heq | hgt
  · exact hjα_ord.1 _ hjβ_lt_jα β hlt
  · rwa [heq]
  · exact (hnot_lt hgt).elim

/-- Helper: `lam ∈ vRank (succ (succ lam))`. -/
private theorem lam_in_vlambda2 {lam : V} (cL : ClosedRank lam) :
    lam ∈ vRank (succ (succ lam)) :=
  ord_mem_vRank cL.ord.succ.succ (mem_succ.mpr (.inl (self_mem_succ lam)))

/-- Helper: `κ ∉ repl lam (app j)` when `CriticalAt j κ`, `κ ∈ lam`, and `j` is elementary on
`vRank (succ (succ lam))`. -/
theorem crit_not_mem_range_j {lam j κ : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam) :
    κ ∉ repl lam (app j) := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2 cL
  intro hmem
  obtain ⟨α, hα_lam, hα_eq⟩ := (mem_repl (by definable)).mp hmem
  have hα_ord : Ord α := cL.ord.mem hα_lam
  have hαM : α ∈ vRank (succ (succ lam)) := hM _ hlamM α hα_lam
  rcases hα_ord.trichotomy cκ.1 with hlt | rfl | hgt
  · have hfix : app j α = α := cκ.2.2 α hlt
    rw [hfix] at hα_eq
    rw [← hα_eq] at hlt
    exact ord_irrefl cκ.1 hlt
  · exact cκ.2.1 hα_eq.symm
  · have hsub : α ⊆ app j α := elemEmb_ord_subset_image hM ej hαM hα_ord
    have hκ_in : κ ∈ app j α := hsub κ hgt
    rw [← hα_eq] at hκ_in
    exact ord_irrefl cκ.1 hκ_in

/-- Helper: `j '' lam` is cofinal in `lam` whenever `app j lam = lam`. -/
theorem range_j_cofinal_in_lam {lam j : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (hfix_lam : app j lam = lam) :
    IsCofinalIn (repl lam (app j)) lam := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2 cL
  have hfrag := ej.fragment hM
  refine ⟨?_, ?_⟩
  · intro β hβ
    obtain ⟨α, hα_lam, rfl⟩ := (mem_repl (by definable)).mp hβ
    have hαM : α ∈ vRank (succ (succ lam)) := hM _ hlamM α hα_lam
    have h := (hfrag.preserves hαM hlamM).mp hα_lam
    rwa [hfix_lam] at h
  · intro α hα_lam
    have hα_ord : Ord α := cL.ord.mem hα_lam
    have hsα_lam : succ α ∈ lam := cL.limit α hα_lam
    have hsαM : succ α ∈ vRank (succ (succ lam)) := hM _ hlamM _ hsα_lam
    refine ⟨app j (succ α), (mem_repl (by definable)).mpr ⟨succ α, hsα_lam, rfl⟩, ?_⟩
    exact elemEmb_ord_subset_image hM ej hsαM hα_ord.succ α (self_mem_succ α)

/-- First-order formula expressing `IsFun f a b` inside a transitive set `M`:
- every `z ∈ f` is `op x y` for some `x ∈ a, y ∈ b`;
- for every `x ∈ a`, there exists `y ∈ b` with `op x y ∈ f`;
- for every `x ∈ a, y1 ∈ b, y2 ∈ b`, `op x y1 ∈ f ∧ op x y2 ∈ f → y1 = y2`. -/
private def isFunFormula {α : Type} (f a b : α) : Formula α :=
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

private theorem isFunFormula_sat {M : V} (hM : TransSet M)
    {α : Type} (f a b : α) (v : α → V)
    (hf : v f ∈ M) (ha : v a ∈ M) (hb : v b ∈ M) :
    (isFunFormula f a b).sat M v ↔ IsFun (v f) (v a) (v b) := by
  simp only [isFunFormula, Formula.sat, Formula.sat_imp, Formula.sat_ex', extendEnv]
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
    · apply ext
      intro z
      rw [mem_graph (by definable)]
      constructor
      · intro hzf
        have hzM : z ∈ M := hM _ hf z hzf
        obtain ⟨x, hxM, y, hyM, hxa, _, hzeq⟩ := hmem z hzM hzf
        have hzeq' : z = op x y :=
          (isOpFormula_sat hM (some (some none)) (some none) none
            (extendEnv (extendEnv (extendEnv v z) x) y) hzM hxM hyM).mp hzeq
        rw [hzeq'] at hzf
        exact ⟨x, hxa, by rw [hzeq', happ_eq x y hxa hzf]⟩
      · rintro ⟨x, hxa, rfl⟩
        obtain ⟨y, _, hopy, _⟩ := hval x hxa
        rwa [happ_eq x y hxa hopy]
    · intro x hxa
      obtain ⟨y, hyb, hopy, _⟩ := hval x hxa
      rwa [happ_eq x y hxa hopy]
  · intro hfun
    refine ⟨?_, ?_, ?_⟩
    · intro z hzM hzf
      obtain ⟨x, hxa, rfl⟩ := hfun.mem.mp hzf
      have hxM : x ∈ M := hM _ ha x hxa
      have hyb : app (v f) x ∈ v b := hfun.app hxa
      have hyM : app (v f) x ∈ M := hM _ hb _ hyb
      exact ⟨x, hxM, app (v f) x, hyM, hxa, hyb,
        (isOpFormula_sat hM (some (some none)) (some none) none
          (extendEnv (extendEnv (extendEnv v (op x (app (v f) x))) x) (app (v f) x))
          hzM hxM hyM).mpr rfl⟩
    · intro x hxM hxa
      have hyb : app (v f) x ∈ v b := hfun.app hxa
      have hyM : app (v f) x ∈ M := hM _ hb _ hyb
      exact ⟨app (v f) x, hyM, hyb,
        (opMemFormula_sat hM (some (some f)) (some none) none
          (extendEnv (extendEnv v x) (app (v f) x)) hf hxM hyM).mpr
          (hfun.op_mem.mpr ⟨hxa, rfl⟩)⟩
    · intro x hxM _ y hyM _ y' hy'M _ ⟨h1, h2⟩
      have h1' : op x y ∈ v f :=
        (opMemFormula_sat hM (some (some (some f))) (some (some none)) (some none)
          (extendEnv (extendEnv (extendEnv v x) y) y') hf hxM hyM).mp h1
      have h2' : op x y' ∈ v f :=
        (opMemFormula_sat hM (some (some (some f))) (some (some none)) none
          (extendEnv (extendEnv (extendEnv v x) y) y') hf hxM hy'M).mp h2
      rw [(hfun.op_mem.mp h1').2, (hfun.op_mem.mp h2').2]

/-- Helper: any function `s : ω^V → lam` belongs to `vRank (succ lam)`. -/
theorem omega_seq_mem_vRank_succ {lam s : V}
    (cL : ClosedRank lam) (hs : IsFun s (omega V) lam) :
    s ∈ vRank (succ lam) := by
  have hcl := vRank_limit_closed cL.ord cL.omega_mem cL.limit
  rw [vRank_succ cL.ord, mem_pow]
  intro z hz
  obtain ⟨n, hn, rfl⟩ := hs.mem.mp hz
  have hn_lam : n ∈ lam := cL.ord.1 (omega V) cL.omega_mem n hn
  have hfn_lam : app s n ∈ lam := hs.app hn
  have hn_V : n ∈ vRank lam := ord_mem_vRank cL.ord hn_lam
  have hfn_V : app s n ∈ vRank lam := ord_mem_vRank cL.ord hfn_lam
  have hup1 : up n n ∈ vRank lam := hcl.2.1 hn_V hn_V
  have hup2 : up n (app s n) ∈ vRank lam := hcl.2.1 hn_V hfn_V
  exact hcl.2.1 hup1 hup2

/-- **Choiceless `desc` Pullback of `ω`-Sequences in `j '' lam`**:
Given `s : ω^V → j '' lam`, define `s'` pointwise by `desc (fun α => α ∈ lam ∧ app j α = app s n)`
(ZERO `AC`, ZERO `DC`, pure uniqueness from injectivity of `j` on `lam`).
Then `IsFun s' (omega V) lam`, `s' ∈ vRank (succ (succ lam))`, and `app j s' = s`. -/
theorem pullback_omega_seq_in_range {lam j s : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (hfix_lam : app j lam = lam)
    (hs : IsFun s (omega V) (repl lam (app j))) :
    ∃ s', IsFun s' (omega V) lam ∧ s' ∈ vRank (succ (succ lam)) ∧ app j s' = s := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hlamM : lam ∈ vRank (succ (succ lam)) := lam_in_vlambda2 cL
  have hωM : omega V ∈ vRank (succ (succ lam)) := hM _ hlamM _ cL.omega_mem
  have hfrag := ej.fragment hM
  let pull : V → V := fun n => desc (fun α => α ∈ lam ∧ app j α = app s n)
  have hpull_df : T₁ pull := by
    intro Γ x dx
    change DT Γ (fun i => desc (fun α => α ∈ lam ∧ app j α = app s (x i)))
    definable
  have hpull_spec : ∀ n, n ∈ omega V → pull n ∈ lam ∧ app j (pull n) = app s n := by
    intro n hn
    have hsn : app s n ∈ repl lam (app j) := hs.app hn
    obtain ⟨α, hα_lam, hα_eq⟩ := (mem_repl (by definable)).mp hsn
    have hαM : α ∈ vRank (succ (succ lam)) := hM _ hlamM α hα_lam
    have hp_eq : pull n = α := desc_eq ⟨hα_lam, hα_eq.symm⟩ fun β ⟨hβ_lam, hβ_eq⟩ => by
      have hβM : β ∈ vRank (succ (succ lam)) := hM _ hlamM β hβ_lam
      exact (hfrag.injective hβM hαM).mpr (hβ_eq.trans hα_eq)
    rw [hp_eq]
    exact ⟨hα_lam, hα_eq.symm⟩
  let s' : V := graph (omega V) pull
  have hs'_fun : IsFun s' (omega V) lam :=
    isFun_graph hpull_df (fun n hn => (hpull_spec n hn).1)
  have hs'_vsucc : s' ∈ vRank (succ lam) := omega_seq_mem_vRank_succ cL hs'_fun
  have hs'_M : s' ∈ vRank (succ (succ lam)) := by
    rw [vRank_succ cL.ord.succ, mem_pow]
    exact (trans_vRank cL.ord.succ) _ hs'_vsucc
  have hω_fix : app j (omega V) = omega V := elemEmb_app_omega hM ej hωM
  have hjs'_fun : IsFun (app j s') (omega V) lam := by
    have hsat : (isFunFormula none (some none) (some (some none))).sat
        (vRank (succ (succ lam))) (env3Add lam (omega V) s') :=
      (isFunFormula_sat hM none (some none) (some (some none))
        (env3Add lam (omega V) s') hs'_M hωM hlamM).mpr hs'_fun
    have himg := (ej.2 (isFunFormula none (some none) (some (some none)))
      (env3Add lam (omega V) s') (env3Add_in hlamM hωM hs'_M)).mp hsat
    have hjs'_M : app j s' ∈ vRank (succ (succ lam)) := ej.1.app hs'_M
    have hres := (isFunFormula_sat hM none (some none) (some (some none))
      (fun i => app j (env3Add lam (omega V) s' i))
      hjs'_M (by change app j (omega V) ∈ _; rwa [hω_fix])
      (by change app j lam ∈ _; rwa [hfix_lam])).mp himg
    change IsFun (app j s') (app j (omega V)) (app j lam) at hres
    rwa [hω_fix, hfix_lam] at hres
  have hs_lam_fun : IsFun s (omega V) lam := by
    have hrcof := range_j_cofinal_in_lam cL ej hfix_lam
    exact ⟨hs.1, fun n hn => hrcof.1 _ (hs.app hn)⟩
  have hjs'_eq : app j s' = s := by
    refine IsFun.ext hjs'_fun hs_lam_fun fun n hn => ?_
    have hpull_n := hpull_spec n hn
    have happs' : app s' n = pull n := app_graph hpull_df hn
    have hop_mem_s' : op n (pull n) ∈ s' := by
      rw [hs'_fun.op_mem]
      exact ⟨hn, happs'.symm⟩
    have hop_M : op n (pull n) ∈ vRank (succ (succ lam)) := hM _ hs'_M _ hop_mem_s'
    have hop_img := (hfrag.preserves hop_M hs'_M).mp hop_mem_s'
    rw [elemEmb_app_op hM ej hop_M] at hop_img
    have hn_fix : app j n = n := elemEmb_fixes_omega_pointwise hM ej hωM n hn
    rw [hn_fix, hpull_n.2] at hop_img
    exact ((hjs'_fun.op_mem.mp hop_img).2).symm
  exact ⟨s', hs'_fun, hs'_M, hjs'_eq⟩

/-- **Sharpest General Pure-`ZF` Obstruction (`⊢ False`)**:
For any `ClosedRank lam`, any `Elementary (vRank (succ (succ lam))) j` with
`CriticalAt j κ` (`κ ∈ lam`) and `app j lam = lam`, and any `j`-fixed function
`f ∈ vRank (succ (succ lam))` with `IsFun f (funcs (omega V) lam) lam`, there is
NO `s : ω^V → j '' lam` such that `app f s = κ`. -/
theorem no_vlambda2_elem_fixing_hits_crit_on_range {lam j κ f s : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hf : IsFun f (funcs (omega V) lam) lam)
    (hfix_f : app j f = f)
    (hs : IsFun s (omega V) (repl lam (app j)))
    (hhit : app f s = κ) : False := by
  have hM : TransSet (vRank (succ (succ lam))) := trans_vRank cL.ord.succ.succ
  have hfrag := ej.fragment hM
  obtain ⟨s', hs'_fun, _, hjs'⟩ := pullback_omega_seq_in_range cL ej hfix_lam hs
  have hs'_dom : s' ∈ funcs (omega V) lam := mem_funcs.mpr hs'_fun
  have hfs'_lam : app f s' ∈ lam := hf.app hs'_dom
  have hop_mem : op s' (app f s') ∈ f := hf.op_mem.mpr ⟨hs'_dom, rfl⟩
  have hop_M : op s' (app f s') ∈ vRank (succ (succ lam)) := hM _ hfM _ hop_mem
  have hop_img := (hfrag.preserves hop_M hfM).mp hop_mem
  rw [elemEmb_app_op hM ej hop_M, hjs', hfix_f] at hop_img
  have hκ_eq : app j (app f s') = κ := (hf.op_mem.mp hop_img).2.trans hhit
  exact crit_not_mem_range_j cL ej cκ hκ_lam
    ((mem_repl (by definable)).mpr ⟨app f s', hfs'_lam, hκ_eq.symm⟩)

/-- **Pure-`ZF` Kunen–Erdős–Hajnal `j`-Fixed `ω`-Jónsson Obstruction (`⊢ False`)**:
No `j`-fixed `ω`-Jónsson function on `lam` exists in `V_{λ+2}`. -/
theorem no_vlambda2_elem_fixing_omega_jonsson {lam j κ f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (hfM : f ∈ vRank (succ (succ lam)))
    (hJ : IsOmegaJonsson lam f)
    (hfix_f : app j f = f) : False := by
  have hcof := range_j_cofinal_in_lam cL ej hfix_lam
  obtain ⟨s, hs, hhit⟩ := hJ.2 (repl lam (app j)) hcof κ hκ_lam
  exact no_vlambda2_elem_fixing_hits_crit_on_range
    cL ej cκ hκ_lam hfix_lam hfM hJ.1 hfix_f hs hhit

/-- **Pure-`ZF` Parameter-Free / `j`-Fixed-Parameter Definable `ω`-Jónsson Obstruction (`⊢ False`)**:
If `f ∈ V_{λ+2}` is the unique element of `V_{λ+2}` satisfying a first-order formula
`φ(a, f)` with a `j`-fixed parameter `a ∈ V_{λ+2}`, and `f` is `ω`-Jónsson on `lam`,
then `False`. -/
theorem no_vlambda2_elem_with_param_free_omega_jonsson {lam j κ a f : V}
    (cL : ClosedRank lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cκ : CriticalAt j κ)
    (hκ_lam : κ ∈ lam)
    (hfix_lam : app j lam = lam)
    (haM : a ∈ vRank (succ (succ lam)))
    (haFix : app j a = a)
    (hfM : f ∈ vRank (succ (succ lam)))
    (φ : Formula (AddVars 2 Empty))
    (hdef : ∀ x, x ∈ vRank (succ (succ lam)) →
      (φ.sat (vRank (succ (succ lam))) (env2Add a x) ↔ x = f))
    (hJ : IsOmegaJonsson lam f) : False := by
  have hsat : φ.sat (vRank (succ (succ lam))) (env2Add a f) := (hdef f hfM).mpr rfl
  have himg := (ej.2 φ (env2Add a f) (env2Add_in haM hfM)).mp hsat
  have henv : (fun i => app j (env2Add a f i)) = env2Add a (app j f) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      cases i with
      | none => exact haFix
      | some e => exact nomatch e
  rw [henv] at himg
  have hfix_f : app j f = f := (hdef (app j f) (ej.1.app hfM)).mp himg
  exact no_vlambda2_elem_fixing_omega_jonsson cL ej cκ hκ_lam hfix_lam hfM hJ hfix_f

end PureZFLemmas

/-! ## First-Order `ModelsZFAxioms` Lifts -/

/-- `j '' lam` is cofinal in `lam`, lifted to `ModelsZFAxioms`. -/
theorem ModelsZFAxioms.range_j_cofinal_in_lam
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      app j lam = lam →
      IsCofinalIn (repl lam (app j)) lam := by
  letI := m.modelsZF.interface
  intro lam j cL ej hfix_lam
  exact Bk.range_j_cofinal_in_lam cL ej hfix_lam

/-- Choiceless pullback of `ω`-sequences in `j '' lam`, lifted to `ModelsZFAxioms`. -/
theorem ModelsZFAxioms.pullback_omega_seq_in_range
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j s : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      app j lam = lam →
      IsFun s (omega V) (repl lam (app j)) →
      ∃ s', IsFun s' (omega V) lam ∧ s' ∈ vRank (succ (succ lam)) ∧ app j s' = s := by
  letI := m.modelsZF.interface
  intro lam j s cL ej hfix_lam hs
  exact Bk.pullback_omega_seq_in_range cL ej hfix_lam hs

/-- Sharpest general pure-`ZF` obstruction (`⊢ False`), lifted to `ModelsZFAxioms`. -/
theorem ModelsZFAxioms.no_vlambda2_elem_fixing_hits_crit_on_range
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ f s : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      f ∈ vRank (succ (succ lam)) →
      IsFun f (funcs (omega V) lam) lam →
      app j f = f →
      IsFun s (omega V) (repl lam (app j)) →
      app f s = κ → False := by
  letI := m.modelsZF.interface
  intro lam j κ f s cL ej cκ hκ_lam hfix_lam hfM hf hfix_f hs hhit
  exact Bk.no_vlambda2_elem_fixing_hits_crit_on_range
    cL ej cκ hκ_lam hfix_lam hfM hf hfix_f hs hhit

/-- Pure-`ZF` Kunen–Erdős–Hajnal `j`-fixed `ω`-Jónsson obstruction, lifted to `ModelsZFAxioms`. -/
theorem ModelsZFAxioms.no_vlambda2_elem_fixing_omega_jonsson
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ f : V, ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      f ∈ vRank (succ (succ lam)) →
      IsOmegaJonsson lam f →
      app j f = f → False := by
  letI := m.modelsZF.interface
  intro lam j κ f cL ej cκ hκ_lam hfix_lam hfM hJ hfix_f
  exact Bk.no_vlambda2_elem_fixing_omega_jonsson cL ej cκ hκ_lam hfix_lam hfM hJ hfix_f

/-- Pure-`ZF` `j`-fixed-parameter definable `ω`-Jónsson obstruction, lifted to `ModelsZFAxioms`. -/
theorem ModelsZFAxioms.no_vlambda2_elem_with_param_free_omega_jonsson
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (lam j κ a f : V) (φ : Formula (AddVars 2 Empty)), ClosedRank lam →
      Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ → κ ∈ lam → app j lam = lam →
      a ∈ vRank (succ (succ lam)) → app j a = a →
      f ∈ vRank (succ (succ lam)) →
      (∀ x, x ∈ vRank (succ (succ lam)) →
        (φ.sat (vRank (succ (succ lam))) (env2Add a x) ↔ x = f)) →
      IsOmegaJonsson lam f → False := by
  letI := m.modelsZF.interface
  intro lam j κ a f φ cL ej cκ hκ_lam hfix_lam haM haFix hfM hdef hJ
  exact Bk.no_vlambda2_elem_with_param_free_omega_jonsson
    cL ej cκ hκ_lam hfix_lam haM haFix hfM φ hdef hJ

end
end Bk
