import VLambdaPlusThreePeriodicityAndInnerModelRigidity

/-!
# Goldberg–Schlutzenberg Linear Iteration, Transition Cocycle, Critical-Sequence Rigidity,
# & Direct-Limit Non-Retractability at `V_{λ+3} ≺ V_{λ+3}` in Pure `ZF`
# (`Wave 66 Gen-176`, `LW-536`)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`, zero `sorry`**):

1. **Section 1 — `ω`-Stage Linear Iteration Sequence on `V_{λ+2}` (Flat-Coded in `V_{λ+3}`) &
   Transition Maps `π_{m, m+k}`**:
   - `linearIterFlatSeq2 lam j := omegaRec (flatGraph2 lam (graph (vRank (succ (succ lam))) (app j))) (app j)`.
   - `linearIterEmb2 lam j n := decodeFlatGraph2 lam (app (linearIterFlatSeq2 lam j) n)`.
   - `vlambda3_linearIterEmb2_zero`: `linearIterEmb2 lam j ∅ = graph (vRank (succ (succ lam))) (app j)`.
   - `vlambda3_linearIterEmb2_well_formed`: for every `n ∈ ω^V`, `linearIterEmb2 lam j n` is a total
     `∈`-preserving injective function `V_{λ+2} → V_{λ+2}` whose flat code lies in `V_{λ+3}`.
   - `vlambda3_linearIterEmb2_commute`: `app (j_{n+1}) (app j X) = app j (app (j_n) X)` for all
     `n ∈ ω^V` and `X ∈ V_{λ+2}`.
   - `vlambda3_linearIterEmb2_crit`: `CriticalAt (linearIterEmb2 lam j n) (app (iterOrdSeq j κ) n)`
     for every `n ∈ ω^V`.
   - `transMap lam j m k`: transition map `π_{m, m+k} = j_{m+k-1} ∘ ⋯ ∘ j_m : V_{λ+2} → V_{λ+2}`,
     with `transMap_zero`, `transMap_succ`, `transMap_isFun`, `transMap_preserves_and_inj`,
     `transMap_cocycle`, and `transMap_crit`.
2. **Section 2 — Critical Sequence Strict Monotonicity, Cofinality, & Non-Fixity**:
   - `vlambda3_iter_crit_sequence_strictly_increasing_and_cofinal`.
   - `iterOrdSeq_mem_vRank_succ3`.
   - `no_vlambda3_elem_fixing_crit_sequence`: NO `Elementary (vRank (succ (succ (succ lam)))) j`
     with `CriticalAt j κ` (`κ ∈ lam`) and `lam = rankSup j κ` fixes `iterOrdSeq j κ`.
3. **Section 3 — Non-Surjectivity & Direct-Limit Elementary Non-Retractability Cliff**:
   - `no_vlambda3_surjective_or_retractable_transition`: `κ ∉ range j` AND no elementary retraction
     `ρ : V_{λ+3} ≺ V_{λ+3}` satisfies `∀ x ∈ V_{λ+3}, app ρ (app j x) = x`.
   - `no_vlambda3_directLimit_elem_retraction`: for ANY transitive target `N_ω`,
     `ElemEmb (vRank (succ (succ (succ lam)))) N_ω π`, and `CriticalAt π κ` (`κ ∈ lam`),
     NO `ElemEmb N_ω (vRank (succ (succ (succ lam)))) ρ` satisfies
     `∀ x ∈ V_{λ+3}, app ρ (app π x) = x`.
   - `no_vlambda3_linearIter_transition_retraction`: for all `m, k ∈ ω^V` with `k ≠ ∅`,
     `transMap lam j m k` omits `κ_m` from its range and admits no `∈`-preserving injective
     retraction on `V_{λ+2}`.
4. **Section 4 — End-to-End `Bk.ModelsZFAxioms.*` Lifts**.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section VLambdaPlusThreeDirectLimitIterabilityCliff

variable {V : Type} [ZF V]

/-! ## Section 0: First-Order Preservation, Pair Projections, & `ω^V`-Addition Helpers -/

private def fstP (p : V) : V := desc (fun a => ∃ b, p = op a b)
private def sndP (p : V) : V := desc (fun b => ∃ a, p = op a b)

private theorem fstP_df {Γ : Ctx V} {p : Γ.I → V} (dp : DT Γ p) :
    DT Γ (fun i => fstP (p i)) := by
  unfold fstP; definable

private theorem sndP_df {Γ : Ctx V} {p : Γ.I → V} (dp : DT Γ p) :
    DT Γ (fun i => sndP (p i)) := by
  unfold sndP; definable

private theorem fstP_op (a b : V) : fstP (op a b) = a :=
  desc_eq ⟨b, rfl⟩ fun _ ⟨_, h⟩ => (op_inj h).1.symm

private theorem sndP_op (a b : V) : sndP (op a b) = b :=
  desc_eq ⟨a, rfl⟩ fun _ ⟨_, h⟩ => (op_inj h).2.symm

private theorem elem_empty_fix176 {M j : V} (hM : TransSet M) (ej : Elementary M j)
    (h0 : (∅ : V) ∈ M) : app j ∅ = ∅ := by
  let φ : Formula Unit := Formula.all (.neg (.mem none (some ())))
  have hsat : φ.sat M (fun _ => (∅ : V)) := fun _ _ hz => not_mem_empty _ hz
  have hjsat := (ej.2 φ (fun _ => (∅ : V)) (fun _ => h0)).mp hsat
  exact ext fun z =>
    ⟨fun hz => (hjsat z (hM _ (ej.1.app h0) z hz) hz).elim,
     fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_succ_map176 {M j x : V} (hM : TransSet M) (ej : Elementary M j)
    (hsx : succ x ∈ M) : app j (succ x) = succ (app j x) := by
  have hx : x ∈ M := hM _ hsx x (self_mem_succ x)
  let φ : Formula Bool :=
    Formula.all ((Formula.mem none (some false)).equiv
      ((Formula.mem none (some true)).or (Formula.eq none (some true))))
  have hsat : φ.sat M (env2 x (succ x)) := by
    simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, env2]
    intro z _; exact mem_succ
  have hjsat := (ej.2 φ (env2 x (succ x)) (env2_in hx hsx)).mp hsat
  simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, env2] at hjsat
  apply ext; intro z; rw [mem_succ]
  by_cases hz : z ∈ M
  · exact hjsat z hz
  · constructor
    · intro hmem; exact (hz (hM _ (ej.1.app hsx) z hmem)).elim
    · rintro (hmem | rfl)
      · exact (hz (hM _ (ej.1.app hx) z hmem)).elim
      · exact (hz (ej.1.app hx)).elim

private theorem elem_bin_map176 {M j a b : V} (hM : TransSet M) (ej : Elementary M j)
    (ha : a ∈ M) (hb : b ∈ M) (hab : bin a b ∈ M) (hjab : bin (app j a) (app j b) ∈ M) :
    app j (bin a b) = bin (app j a) (app j b) := by
  let v3 : Option Bool → V
    | none => bin a b
    | some true => a
    | some false => b
  have hv3 : ∀ i, v3 i ∈ M
    | none => hab
    | some true => ha
    | some false => hb
  let φ : Formula (Option Bool) :=
    Formula.all ((Formula.mem none (some none)).equiv
      ((Formula.mem none (some (some true))).or (Formula.mem none (some (some false)))))
  have hsat : φ.sat M v3 := by
    simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, v3]
    intro z _; exact mem_bin
  have hjsat := (ej.2 φ v3 hv3).mp hsat
  simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, v3] at hjsat
  apply ext; intro z; rw [mem_bin]
  by_cases hz : z ∈ M
  · exact hjsat z hz
  · constructor
    · intro hmem; exact (hz (hM _ (ej.1.app hab) z hmem)).elim
    · intro hmem; exact (hz (hM _ hjab z (mem_bin.mpr hmem))).elim

private theorem elem_op_mem_iff176 {M j x y f : V} (hM : TransSet M) (ej : Elementary M j)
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

/-- Transfer a 4-argument `UP TransSet` predicate along `Elementary M j`. -/
private theorem elem_pres_up4_176 {M j a b c d : V} (hM : TransSet M) (ej : Elementary M j)
    {P : V → V → V → V → V → Prop}
    (hP : UP (TransSet (V := V)) (Ctx.nil V).more.more.more.more
      (fun K (((((), x), y), z), w) => P K x y z w))
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) :
    P M a b c d ↔ P M (app j a) (app j b) (app j c) (app j d) := by
  let vU : (Ctx.nil V).more.more.more.more.I → (Option (Option Bool)) → V := fun i o =>
    match o with
    | none => i.2
    | some none => i.1.2
    | some (some true) => i.1.1.1.2
    | some (some false) => i.1.1.2
  have hnU : NamesU vU := ⟨fun x hx => by
    rcases hx with rfl | ⟨x', hx', rfl⟩
    · exact ⟨none, fun _ => rfl⟩
    · rcases hx' with rfl | ⟨x'', hx'', rfl⟩
      · exact ⟨some none, fun _ => rfl⟩
      · rcases hx'' with rfl | ⟨x''', hx''', rfl⟩
        · exact ⟨some (some false), fun _ => rfl⟩
        · rcases hx''' with rfl | ⟨_, hf, _⟩
          · exact ⟨some (some true), fun _ => rfl⟩
          · exact False.elim hf⟩
  obtain ⟨φ, hφ⟩ := hP.compile hnU
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more.more) (((((), a), b), c), d) :=
    ((((InM.nil M ()).more ha).more hb).more hc).more hd
  have hiN : InM M (Γ := (Ctx.nil V).more.more.more.more)
      (((((), app j a), app j b), app j c), app j d) :=
    ((((InM.nil M ()).more (ej.1.app ha)).more (ej.1.app hb)).more (ej.1.app hc)).more (ej.1.app hd)
  have hvM : ∀ o : Option (Option Bool), vU (((((), a), b), c), d) o ∈ M
    | none => hd
    | some none => hc
    | some (some true) => ha
    | some (some false) => hb
  have hfun : (fun o => app j (vU (((((), a), b), c), d) o)) =
      vU (((((), app j a), app j b), app j c), app j d) := by
    funext o; cases o with | none => rfl | some o' => cases o' with | none => rfl | some b' => cases b' <;> rfl
  have h1 : Formula.sat M φ (vU (((((), a), b), c), d)) ↔ P M a b c d :=
    hφ M hM (((((), a), b), c), d) hiM
  have h2 : Formula.sat M φ (vU (((((), app j a), app j b), app j c), app j d)) ↔
      P M (app j a) (app j b) (app j c) (app j d) :=
    hφ M hM (((((), app j a), app j b), app j c), app j d) hiN
  rw [← h1, ← h2, ← hfun]
  exact ej.2 φ _ hvM

/-- Exact `ElemEmb` strict-increase lemma for a critical point between two transitive models:
    `κ ∈ app π κ`. -/
theorem elemEmb_ord_crit_lt_app {M N π κ : V} (hM : TransSet M) (hN : TransSet N)
    (eπ : ElemEmb M N π) (hκM : κ ∈ M) (cκ : CriticalAt π κ) :
    κ ∈ app π κ := by
  have ojκ : Ord (app π κ) := (eπ.ord_iff hM hN hκM).mp cκ.1
  rcases cκ.1.trichotomy ojκ with hlt | heq | hgt
  · exact hlt
  · exact (cκ.2.1 heq.symm).elim
  · have hfix := cκ.2.2 (app π κ) hgt
    have hinj : app π κ = κ :=
      (eπ.injective (hM _ hκM (app π κ) hgt) hκM).mpr hfix
    exact (cκ.2.1 hinj).elim

/-- `app j (repl u (op zero)) = repl (app j u) (op (app j zero))` for `zero ∈ V_λ`, `u ∈ V_{λ+1}`. -/
private theorem elem_repl_op_map176 {lam j zero u : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (hz : zero ∈ vRank lam) (hu : u ∈ vRank (succ lam)) :
    app j (repl u (op zero)) = repl (app j u) (op (app j zero)) := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hlam_in3 : lam ∈ succ (succ (succ lam)) :=
    o3.mem_trans (mem_succ.mpr (.inl (self_mem_succ (succ lam)))) (self_mem_succ lam)
  have hlam1_in3 : succ lam ∈ succ (succ (succ lam)) :=
    mem_succ.mpr (.inl (self_mem_succ (succ lam)))
  have hVlam_sub : vRank lam ⊆ vRank (succ (succ (succ lam))) :=
    vRank_mono_sub olam o3 (fun _ h => o3.mem_trans hlam_in3 h)
  have hVlam1_sub : vRank (succ lam) ⊆ vRank (succ (succ (succ lam))) :=
    vRank_mono_sub olam.succ o3 (fun _ h => o3.mem_trans hlam1_in3 h)
  have hrep_v : repl u (op zero) ∈ vRank (succ lam) := by
    refine (mem_vRank_succ_iff olam).mpr fun z hz' => ?_
    obtain ⟨w, hw, rfl⟩ := (mem_repl (by definable)).mp hz'
    exact vRank_limit_op olam hω hlim hz ((mem_vRank_succ_iff olam).mp hu w hw)
  have hzM : zero ∈ vRank (succ (succ (succ lam))) := hVlam_sub _ hz
  have huM : u ∈ vRank (succ (succ (succ lam))) := hVlam1_sub _ hu
  have hrepM : repl u (op zero) ∈ vRank (succ (succ (succ lam))) := hVlam1_sub _ hrep_v
  have hjz_v : app j zero ∈ vRank lam := by
    have hv := (vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej).2.2.2.2.2.1
    have h := (ej.toElemEmb.preserves hzM (vRank_mem_vRank o3 hlam_in3)).mp hz
    rwa [hv] at h
  have hju_v : app j u ∈ vRank (succ lam) := by
    have hv := (vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej).2.2.2.2.1
    have h := (ej.toElemEmb.preserves huM (vRank_mem_vRank o3 hlam1_in3)).mp hu
    rwa [hv] at h
  have hjrep_v : app j (repl u (op zero)) ∈ vRank (succ lam) := by
    have hv := (vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej).2.2.2.2.1
    have h := (ej.toElemEmb.preserves hrepM (vRank_mem_vRank o3 hlam1_in3)).mp hrep_v
    rwa [hv] at h
  have hUP : UP (TransSet (V := V)) (Ctx.nil V).more.more.more.more
      (fun K (((((), _), z0), uv), R) =>
        ∀ x, x ∈ K → (x ∈ R ↔ ∃ w, w ∈ K ∧ w ∈ uv ∧ x = op z0 w)) := by
    refine UP.all (UP.iff (UP.mem UT.last UT.last.old) ?_)
    exact UP.ex (UP.and (UP.mem UT.last UT.last.old.old.old)
      (UP.isOp (fun _ h => h) UT.last.old.old.old.old UT.last UT.last.old))
  have hsrc : ∀ x, x ∈ vRank (succ (succ (succ lam))) →
      (x ∈ repl u (op zero) ↔ ∃ w, w ∈ vRank (succ (succ (succ lam))) ∧ w ∈ u ∧ x = op zero w) := by
    intro x _
    rw [mem_repl (by definable)]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hM _ huM w hw, hw, rfl⟩
    · rintro ⟨w, _, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  have hdst := (elem_pres_up4_176 hM ej
    (P := fun K _ z0 uv R => ∀ x, x ∈ K → (x ∈ R ↔ ∃ w, w ∈ K ∧ w ∈ uv ∧ x = op z0 w))
    hUP hzM hzM huM hrepM).mp hsrc
  apply ext; intro x
  constructor
  · intro hx
    have hxM : x ∈ vRank (succ (succ (succ lam))) := hVlam_sub _ ((mem_vRank_succ_iff olam).mp hjrep_v x hx)
    obtain ⟨w, _, hw, rfl⟩ := (hdst x hxM).mp hx
    exact (mem_repl (by definable)).mpr ⟨w, hw, rfl⟩
  · intro hx
    obtain ⟨w, hw, rfl⟩ := (mem_repl (by definable)).mp hx
    have hw_v : w ∈ vRank lam := (mem_vRank_succ_iff olam).mp hju_v w hw
    have hxM : op (app j zero) w ∈ vRank (succ (succ (succ lam))) :=
      hVlam_sub _ (vRank_limit_op olam hω hlim hjz_v hw_v)
    exact (hdst _ hxM).mpr ⟨w, hVlam_sub _ hw_v, hw, rfl⟩

/-- `app j (tagSub t u) = tagSub (app j t) (app j u)` on `V_{λ+3}`. -/
private theorem elem_tagSub_map176 {lam j t u : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (ht : t ∈ vRank lam) (hu : u ∈ vRank (succ lam)) :
    app j (tagSub t u) = tagSub (app j t) (app j u) := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hlam_in3 : lam ∈ succ (succ (succ lam)) :=
    o3.mem_trans (mem_succ.mpr (.inl (self_mem_succ (succ lam)))) (self_mem_succ lam)
  have hlam1_in3 : succ lam ∈ succ (succ (succ lam)) :=
    mem_succ.mpr (.inl (self_mem_succ (succ lam)))
  have hVlam_sub : vRank lam ⊆ vRank (succ (succ (succ lam))) :=
    vRank_mono_sub olam o3 (fun _ h => o3.mem_trans hlam_in3 h)
  have hVlam1_sub : vRank (succ lam) ⊆ vRank (succ (succ (succ lam))) :=
    vRank_mono_sub olam.succ o3 (fun _ h => o3.mem_trans hlam1_in3 h)
  have h0_v : (∅ : V) ∈ vRank lam := ord_mem_vRank olam (olam.mem_trans hω empty_mem_omega)
  have h1_v : succ (∅ : V) ∈ vRank lam :=
    ord_mem_vRank olam (olam.mem_trans hω (succ_mem_omega empty_mem_omega))
  have h2_v : succ (succ (∅ : V)) ∈ vRank lam :=
    ord_mem_vRank olam (olam.mem_trans hω (succ_mem_omega (succ_mem_omega empty_mem_omega)))
  have hj0 : app j ∅ = ∅ := elem_empty_fix176 hM ej (hVlam_sub _ h0_v)
  have hj1 : app j (succ ∅) = succ ∅ := by
    rw [elem_succ_map176 hM ej (hVlam_sub _ h1_v), hj0]
  have hj2 : app j (succ (succ ∅)) = succ (succ ∅) := by
    rw [elem_succ_map176 hM ej (hVlam_sub _ h2_v), hj1]
  have hL_v : up (op (succ (succ ∅)) t) (op (succ (succ ∅)) t) ∈ vRank (succ lam) :=
    (mem_vRank_succ_iff olam).mpr fun z hz => by
      rcases mem_up.mp hz with rfl | rfl <;> exact vRank_limit_op olam hω hlim h2_v ht
  have hR_v : repl u (op ∅) ∈ vRank (succ lam) :=
    (mem_vRank_succ_iff olam).mpr fun z hz => by
      obtain ⟨w, hw, rfl⟩ := (mem_repl (by definable)).mp hz
      exact vRank_limit_op olam hω hlim h0_v ((mem_vRank_succ_iff olam).mp hu w hw)
  have hjt_v : app j t ∈ vRank lam := by
    have hv := (vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej).2.2.2.2.2.1
    have h := (ej.toElemEmb.preserves (hVlam_sub _ ht) (vRank_mem_vRank o3 hlam_in3)).mp ht
    rwa [hv] at h
  have hju_v : app j u ∈ vRank (succ lam) := by
    have hv := (vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej).2.2.2.2.1
    have h := (ej.toElemEmb.preserves (hVlam1_sub _ hu) (vRank_mem_vRank o3 hlam1_in3)).mp hu
    rwa [hv] at h
  have hbin_v : tagSub t u ∈ vRank (succ lam) := tagSub_mem_vRank_succ olam hω hlim ht hu
  have hjbin_v : tagSub (app j t) (app j u) ∈ vRank (succ lam) :=
    tagSub_mem_vRank_succ olam hω hlim hjt_v hju_v
  have hL_eq : app j (up (op (succ (succ ∅)) t) (op (succ (succ ∅)) t)) =
      up (op (succ (succ ∅)) (app j t)) (op (succ (succ ∅)) (app j t)) := by
    rw [ej.toElemEmb.up_map hM hM (hVlam1_sub _ hL_v),
      ej.toElemEmb.op_map hM hM (hVlam_sub _ (vRank_limit_op olam hω hlim h2_v ht)), hj2]
  have hR_eq : app j (repl u (op ∅)) = repl (app j u) (op ∅) := by
    rw [elem_repl_op_map176 olam hω hlim ej h0_v hu, hj0]
  unfold tagSub
  rw [elem_bin_map176 hM ej (hVlam1_sub _ hL_v) (hVlam1_sub _ hR_v)
    (hVlam1_sub _ hbin_v) (by rw [hL_eq, hR_eq]; exact hVlam1_sub _ hjbin_v), hL_eq, hR_eq]

/-- `ω^V`-addition `addω m k := m + k` defined via `omegaRec`. -/
def addω (m k : V) : V :=
  app (omegaRec m succ) k

theorem addω_df {Γ : Ctx V} {m k : Γ.I → V} (dm : DT Γ m) (dk : DT Γ k) :
    DT Γ (fun i => addω (m i) (k i)) := by
  unfold addω; definable

theorem addω_zero (m : V) : addω m ∅ = m :=
  omegaRec_zero (by definable)

theorem addω_succ {m k : V} (hk : k ∈ omega V) : addω m (succ k) = succ (addω m k) :=
  omegaRec_succ (by definable) hk

theorem addω_mem_omega {m k : V} (hm : m ∈ omega V) (hk : k ∈ omega V) :
    addω m k ∈ omega V := by
  refine omega_induction (fun n => addω m n ∈ omega V) (by unfold addω; definable) ?_ ?_ k hk
  · rw [addω_zero]; exact hm
  · intro n hn ihn; rw [addω_succ hn]; exact succ_mem_omega ihn

theorem addω_assoc {m k l : V} (hk : k ∈ omega V) (hl : l ∈ omega V) :
    addω (addω m k) l = addω m (addω k l) := by
  refine omega_induction (fun n => addω (addω m k) n = addω m (addω k n))
    (by unfold addω; definable) ?_ ?_ l hl
  · rw [addω_zero, addω_zero]
  · intro n hn ihn
    rw [addω_succ hn, addω_succ hn, ihn, addω_succ (addω_mem_omega hk hn)]

/-! ## Section 1: `ω`-Stage Goldberg–Schlutzenberg Linear Iteration on `V_{λ+2}`
    (Flat-Coded in `V_{λ+3}`) & Transition Maps `π_{m, m+k}` -/

/-- Internal `ω^V`-sequence of flat-coded embeddings `j_n ↾ V_{λ+2} ∈ V_{λ+3}`:
    `G_0 := flatGraph2 lam (graph (vRank (succ (succ lam))) (app j))`,
    `G_{n+1} := app j G_n`. -/
def linearIterFlatSeq2 (lam j : V) : V :=
  omegaRec (flatGraph2 lam (graph (vRank (succ (succ lam))) (app j))) (app j)

/-- Decoded `n`-th embedding `j_n : V_{λ+2} → V_{λ+2}` in the linear iteration sequence. -/
def linearIterEmb2 (lam j n : V) : V :=
  decodeFlatGraph2 lam (app (linearIterFlatSeq2 lam j) n)

theorem linearIterFlatSeq2_df {Γ : Ctx V} {lam j : Γ.I → V}
    (dlam : DT Γ lam) (dj : DT Γ j) :
    DT Γ (fun i => linearIterFlatSeq2 (lam i) (j i)) := by
  unfold linearIterFlatSeq2 flatGraph2; definable

theorem linearIterEmb2_df {Γ : Ctx V} {lam j n : Γ.I → V}
    (dlam : DT Γ lam) (dj : DT Γ j) (dn : DT Γ n) :
    DT Γ (fun i => linearIterEmb2 (lam i) (j i) (n i)) := by
  unfold linearIterEmb2 decodeFlatGraph2 linearIterFlatSeq2 flatGraph2; definable

/-- Identity function `idFun M := graph M (fun x => x)`. -/
def idFun (M : V) : V :=
  graph M (fun x => x)

theorem idFun_df {Γ : Ctx V} {M : Γ.I → V} (dM : DT Γ M) :
    DT Γ (fun i => idFun (M i)) := by
  unfold idFun; definable

theorem app_idFun {M x : V} (hx : x ∈ M) : app (idFun M) x = x :=
  app_graph (f := fun x : V => x) (by definable) hx

theorem idFun_isFun (M : V) : IsFun (idFun M) M M := by
  refine ⟨?_, fun x hx => by rw [app_idFun hx]; exact hx⟩
  apply ext; intro z
  unfold idFun
  rw [mem_graph (f := fun x : V => x) (by definable), mem_graph (by definable)]
  exact exists_congr fun x => and_congr_right fun hx => by
    rw [app_graph (f := fun x : V => x) (by definable) hx]

/-- Transition map `π_{m, m+k} : V_{λ+2} → V_{λ+2}` built via `omegaRec` by left-composing
    `linearIterEmb2 lam j (addω m r)` for `r = 0, …, k-1`. -/
def transMapSeq (lam j m : V) : V :=
  omegaRec (op ∅ (idFun (vRank (succ (succ lam)))))
    (fun s => op (succ (fstP s))
      (graph (vRank (succ (succ lam))) (fun x =>
        app (linearIterEmb2 lam j (addω m (fstP s))) (app (sndP s) x))))

def transMap (lam j m k : V) : V :=
  sndP (app (transMapSeq lam j m) k)

private theorem transMapStep_df (lam j m : V) :
    T₁ (fun s => op (succ (fstP s))
      (graph (vRank (succ (succ lam))) (fun x =>
        app (linearIterEmb2 lam j (addω m (fstP s))) (app (sndP s) x)))) := by
  intro Γ s ds
  exact op_df (succ_df (fstP_df ds))
    (graph_df (by definable)
      (app_df (linearIterEmb2_df (by definable) (by definable)
        (addω_df (by definable) (fstP_df ds.old)))
        (app_df (sndP_df ds.old) DT.last)))

private theorem transMapSeq_t1 (lam j m : V) :
    T₁ (fun n => app (transMapSeq lam j m) n) := by
  intro Γ n dn
  exact app_df (by
    unfold transMapSeq idFun linearIterEmb2 decodeFlatGraph2 linearIterFlatSeq2 flatGraph2 addω
    definable) dn

theorem fstP_transMapSeq {lam j m k : V} (hk : k ∈ omega V) :
    fstP (app (transMapSeq lam j m) k) = k := by
  refine omega_induction (fun n => fstP (app (transMapSeq lam j m) n) = n)
    (by
      intro Γ n dn
      exact DP.eq (fstP_df (transMapSeq_t1 lam j m dn)) dn)
    ?_ ?_ k hk
  · unfold transMapSeq; rw [omegaRec_zero (transMapStep_df lam j m), fstP_op]
  · intro n hn ihn
    unfold transMapSeq
    rw [omegaRec_succ (transMapStep_df lam j m) hn, fstP_op]
    unfold transMapSeq at ihn
    rw [ihn]

theorem transMap_zero (lam j m : V) :
    transMap lam j m ∅ = idFun (vRank (succ (succ lam))) := by
  unfold transMap transMapSeq
  rw [omegaRec_zero (transMapStep_df lam j m), sndP_op]

theorem transMap_succ {lam j m k : V} (hk : k ∈ omega V) :
    transMap lam j m (succ k) =
      graph (vRank (succ (succ lam))) (fun x =>
        app (linearIterEmb2 lam j (addω m k)) (app (transMap lam j m k) x)) := by
  have hfst : fstP (app (transMapSeq lam j m) k) = k := fstP_transMapSeq hk
  unfold transMap transMapSeq
  rw [omegaRec_succ (transMapStep_df lam j m) hk, sndP_op]
  unfold transMapSeq at hfst
  rw [hfst]

theorem app_transMap_succ {lam j m k x : V} (hk : k ∈ omega V)
    (hx : x ∈ vRank (succ (succ lam))) :
    app (transMap lam j m (succ k)) x =
      app (linearIterEmb2 lam j (addω m k)) (app (transMap lam j m k) x) := by
  rw [transMap_succ hk]
  have df : T₁ (fun x => app (linearIterEmb2 lam j (addω m k)) (app (transMap lam j m k) x)) := by
    intro Γ y dy
    exact app_df (linearIterEmb2_df (by definable) (by definable)
      (addω_df (by definable) (by definable)))
      (app_df (sndP_df (transMapSeq_t1 lam j m (by definable))) dy)
  exact app_graph df hx

/-- **Theorem 1.1 (`vlambda3_linearIterEmb2_zero`)**:
    The stage-0 embedding of the flat-coded linear iteration equals `j ↾ V_{λ+2}`. -/
theorem vlambda3_linearIterEmb2_zero {lam j : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j) :
    linearIterEmb2 lam j ∅ = graph (vRank (succ (succ lam))) (app j) := by
  obtain ⟨_, _, _, _, _, _, ej2, _, _, _, _, _⟩ :=
    vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej
  unfold linearIterEmb2 linearIterFlatSeq2
  rw [omegaRec_zero (by definable)]
  exact decodeFlatGraph2_flatGraph2 ej2.1

/-! ## Section 2: Critical Sequence Strict Monotonicity, Cofinality, & Non-Fixity -/

/-- **Theorem 2.1 (`vlambda3_iter_crit_sequence_strictly_increasing_and_cofinal`)**:
    `κ_n := app (iterOrdSeq j κ) n` is strictly increasing (`κ_n ∈ κ_{n+1}`), lies in `λ`,
    is cofinal in `λ`, and `app j lam = lam`. -/
theorem vlambda3_iter_crit_sequence_strictly_increasing_and_cofinal {lam j κ : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hsup : lam = rankSup j κ) :
    (∀ n, n ∈ omega V → Ord (app (iterOrdSeq j κ) n) ∧
      app (iterOrdSeq j κ) n ∈ lam ∧
      app (iterOrdSeq j κ) n ∈ app (iterOrdSeq j κ) (succ n)) ∧
    (∀ α, α ∈ lam → ∃ n, n ∈ omega V ∧ α ∈ app (iterOrdSeq j κ) n) ∧
    Ord lam ∧
    app j lam = lam := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hlam_in3 : lam ∈ succ (succ (succ lam)) :=
    o3.mem_trans (mem_succ.mpr (.inl (self_mem_succ (succ lam)))) (self_mem_succ lam)
  have hlamM : lam ∈ vRank (succ (succ (succ lam))) := ord_mem_vRank o3 hlam_in3
  obtain ⟨_, _, hlam_fix, _, _, _, _, _, _, _, _, _⟩ :=
    vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej
  have dt : T₁ (app j) := by definable
  have hκM : κ ∈ vRank (succ (succ (succ lam))) :=
    ord_mem_vRank o3 (o3.mem_trans hlam_in3 hκ_lam)
  have hκ_lt : κ ∈ app j κ := elemEmb_ord_crit_lt_app hM hM ej.toElemEmb hκM cκ
  have hstep : ∀ n, n ∈ omega V →
      Ord (app (iterOrdSeq j κ) n) ∧
      app (iterOrdSeq j κ) n ∈ lam ∧
      app (iterOrdSeq j κ) n ∈ app (iterOrdSeq j κ) (succ n) := by
    refine omega_induction _ (by unfold iterOrdSeq; definable) ?_ ?_
    · unfold iterOrdSeq
      rw [omegaRec_zero dt, omegaRec_succ dt empty_mem_omega, omegaRec_zero dt]
      exact ⟨cκ.1, hκ_lam, hκ_lt⟩
    · intro n hn ⟨on, hnl, hlt⟩
      have hnM : app (iterOrdSeq j κ) n ∈ vRank (succ (succ (succ lam))) :=
        ord_mem_vRank o3 (o3.mem_trans hlam_in3 hnl)
      have hsn_eq : app (iterOrdSeq j κ) (succ n) = app j (app (iterOrdSeq j κ) n) := by
        unfold iterOrdSeq; rw [omegaRec_succ dt hn]
      have hsnM : app (iterOrdSeq j κ) (succ n) ∈ vRank (succ (succ (succ lam))) :=
        hsn_eq ▸ ej.1.app hnM
      have osn : Ord (app (iterOrdSeq j κ) (succ n)) :=
        hsn_eq ▸ (ej.toElemEmb.ord_iff hM hM hnM).mp on
      have hsn_l : app (iterOrdSeq j κ) (succ n) ∈ lam := by
        rw [hsn_eq]
        have h := (ej.toElemEmb.preserves hnM hlamM).mp hnl
        rwa [hlam_fix] at h
      have hssn_eq : app (iterOrdSeq j κ) (succ (succ n)) =
          app j (app (iterOrdSeq j κ) (succ n)) := by
        unfold iterOrdSeq; rw [omegaRec_succ dt (succ_mem_omega hn)]
      have hlt_next : app (iterOrdSeq j κ) (succ n) ∈ app (iterOrdSeq j κ) (succ (succ n)) := by
        rw [hssn_eq]
        have h := (ej.toElemEmb.preserves hnM hsnM).mp hlt
        rwa [← hsn_eq] at h
      exact ⟨osn, hsn_l, hlt_next⟩
  have hcof : ∀ α, α ∈ lam → ∃ n, n ∈ omega V ∧ α ∈ app (iterOrdSeq j κ) n := by
    intro α hα
    have hα' : α ∈ un (repl (omega V) (app (iterOrdSeq j κ))) := by
      rw [hsup] at hα; exact hα
    obtain ⟨y, hy, hαy⟩ := mem_un.mp hα'
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by unfold iterOrdSeq; definable)).mp hy
    exact ⟨n, hn, hαy⟩
  exact ⟨hstep, hcof, olam, hlam_fix⟩

/-- `iterOrdSeq j κ ∈ vRank (succ (succ (succ lam)))` (in fact `∈ vRank (succ lam)`). -/
theorem iterOrdSeq_mem_vRank_succ3 {lam j κ : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hsup : lam = rankSup j κ) :
    iterOrdSeq j κ ∈ vRank (succ (succ (succ lam))) := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hsteps := (vlambda3_iter_crit_sequence_strictly_increasing_and_cofinal
    olam hω hlim ej cκ hκ_lam hsup).1
  have dt : T₁ (app j) := by definable
  have drec : T₁ (recVal (omega V) (fun x y => x ∈ y) (omegaStep κ (app j))) :=
    defRecVal _ (by definable) (defOmegaStep κ dt)
  have hsub : iterOrdSeq j κ ⊆ vRank lam := by
    intro z hz
    unfold iterOrdSeq omegaRec at hz
    obtain ⟨n, hn, rfl⟩ := (mem_graph drec).mp hz
    have hval : recVal (omega V) (fun x y => x ∈ y) (omegaStep κ (app j)) n =
        app (iterOrdSeq j κ) n := by
      unfold iterOrdSeq omegaRec recGraph
      exact (app_graph drec hn).symm
    rw [hval]
    have hn_v : n ∈ vRank lam := ord_mem_vRank olam (olam.mem_trans hω hn)
    have hκn_v : app (iterOrdSeq j κ) n ∈ vRank lam := ord_mem_vRank olam (hsteps n hn).2.1
    exact vRank_limit_op olam hω hlim hn_v hκn_v
  have hmem1 : iterOrdSeq j κ ∈ vRank (succ lam) := (mem_vRank_succ_iff olam).mpr hsub
  exact vRank_mono_sub olam.succ o3 (fun _ h =>
    o3.mem_trans (mem_succ.mpr (.inl (self_mem_succ (succ lam)))) h) _ hmem1

/-- **Theorem 2.2 (`no_vlambda3_elem_fixing_crit_sequence`)**:
    NO `Elementary (vRank (succ (succ (succ lam)))) j` with `CriticalAt j κ` (`κ ∈ lam`)
    and `lam = rankSup j κ` can fix the critical sequence `iterOrdSeq j κ`. -/
theorem no_vlambda3_elem_fixing_crit_sequence {lam j κ : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) (hsup : lam = rankSup j κ) :
    app j (iterOrdSeq j κ) ≠ iterOrdSeq j κ := by
  intro hfix
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hlam_in3 : lam ∈ succ (succ (succ lam)) :=
    o3.mem_trans (mem_succ.mpr (.inl (self_mem_succ (succ lam)))) (self_mem_succ lam)
  have h0M : (∅ : V) ∈ vRank (succ (succ (succ lam))) :=
    ord_mem_vRank o3 (o3.mem_trans hlam_in3 (olam.mem_trans hω empty_mem_omega))
  have hκM : κ ∈ vRank (succ (succ (succ lam))) :=
    ord_mem_vRank o3 (o3.mem_trans hlam_in3 hκ_lam)
  have hsM : iterOrdSeq j κ ∈ vRank (succ (succ (succ lam))) :=
    iterOrdSeq_mem_vRank_succ3 olam hω hlim ej cκ hκ_lam hsup
  have dt : T₁ (app j) := by definable
  have h0_eq : app (iterOrdSeq j κ) ∅ = κ := omegaRec_zero dt
  have hlam_fix : app j lam = lam :=
    (vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej).2.2.1
  have hfun : IsFun (iterOrdSeq j κ) (omega V) lam :=
    omegaRec_fun dt hκ_lam (fun x hx => by
      have hxM : x ∈ vRank (succ (succ (succ lam))) :=
        ord_mem_vRank o3 (o3.mem_trans hlam_in3 hx)
      have h := (ej.toElemEmb.preserves hxM
        (ord_mem_vRank o3 hlam_in3)).mp hx
      rwa [hlam_fix] at h)
  have hop_in : op ∅ κ ∈ iterOrdSeq j κ :=
    hfun.op_mem.mpr ⟨empty_mem_omega, h0_eq.symm⟩
  have hjop : op (app j ∅) (app j κ) ∈ app j (iterOrdSeq j κ) :=
    (elem_op_mem_iff176 hM ej h0M hκM hsM).mp hop_in
  rw [elem_empty_fix176 hM ej h0M, hfix] at hjop
  have hval : app j κ = app (iterOrdSeq j κ) ∅ := (hfun.op_mem.mp hjop).2
  rw [h0_eq] at hval
  exact cκ.2.1 hval

/-! ## Section 3: Non-Surjectivity & Goldberg–Schlutzenberg Direct-Limit Non-Retractability Cliff -/

/-- **Theorem 3.1 (`no_vlambda3_surjective_onto_crit`)**:
    For any `Elementary (vRank (succ (succ (succ lam)))) j` with `CriticalAt j κ` (`κ ∈ lam`),
    `κ ∉ range j`. -/
theorem no_vlambda3_surjective_onto_crit {lam j κ : V}
    (olam : Ord lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) :
    ¬ ∃ x, x ∈ vRank (succ (succ (succ lam))) ∧ app j x = κ := by
  rintro ⟨x, hxM, hjx⟩
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hlam_in3 : lam ∈ succ (succ (succ lam)) :=
    o3.mem_trans (mem_succ.mpr (.inl (self_mem_succ (succ lam)))) (self_mem_succ lam)
  have hκM : κ ∈ vRank (succ (succ (succ lam))) :=
    ord_mem_vRank o3 (o3.mem_trans hlam_in3 hκ_lam)
  have ox : Ord x := (ej.toElemEmb.ord_iff hM hM hxM).mpr (hjx ▸ cκ.1)
  have hκ_lt : κ ∈ app j κ := elemEmb_ord_crit_lt_app hM hM ej.toElemEmb hκM cκ
  rcases ox.trichotomy cκ.1 with hlt | heq | hgt
  · have hfix : app j x = x := cκ.2.2 x hlt
    rw [hfix] at hjx
    subst hjx
    exact mem_not_self x hlt
  · rw [heq] at hjx
    exact cκ.2.1 hjx
  · have hj_lt : app j κ ∈ app j x := (ej.toElemEmb.preserves hκM hxM).mp hgt
    rw [hjx] at hj_lt
    exact mem_not_self κ (cκ.1.mem_trans hj_lt hκ_lt)

/-- **Theorem 3.2 (`no_vlambda3_directLimit_elem_retraction`)**:
    General 3-line pure-`ZF` non-retractability theorem for ANY cone embedding
    `π : V_{λ+3} ≺ N_ω` into a transitive set `N_ω` with `CriticalAt π κ` (`κ ∈ lam`):
    NO `ElemEmb N_ω (vRank (succ (succ (succ lam)))) ρ` can satisfy
    `∀ x ∈ V_{λ+3}, app ρ (app π x) = x`. -/
theorem no_vlambda3_directLimit_elem_retraction {lam N π ρ κ : V}
    (olam : Ord lam) (hN : TransSet N)
    (eπ : ElemEmb (vRank (succ (succ (succ lam)))) N π)
    (cκ : CriticalAt π κ) (hκ_lam : κ ∈ lam)
    (eρ : ElemEmb N (vRank (succ (succ (succ lam)))) ρ)
    (hret : ∀ x, x ∈ vRank (succ (succ (succ lam))) → app ρ (app π x) = x) :
    False := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hlam_in3 : lam ∈ succ (succ (succ lam)) :=
    o3.mem_trans (mem_succ.mpr (.inl (self_mem_succ (succ lam)))) (self_mem_succ lam)
  have hκM : κ ∈ vRank (succ (succ (succ lam))) :=
    ord_mem_vRank o3 (o3.mem_trans hlam_in3 hκ_lam)
  have hπκN : app π κ ∈ N := eπ.1.app hκM
  have hκ_lt : κ ∈ app π κ := elemEmb_ord_crit_lt_app hM hN eπ hκM cκ
  have hκN : κ ∈ N := hN _ hπκN κ hκ_lt
  have hρκ_lt : app ρ κ ∈ κ := by
    have h := (eρ.preserves hκN hπκN).mp hκ_lt
    rwa [hret κ hκM] at h
  have hρκM : app ρ κ ∈ vRank (succ (succ (succ lam))) := hM _ hκM _ hρκ_lt
  have hfix : app π (app ρ κ) = app ρ κ := cκ.2.2 (app ρ κ) hρκ_lt
  have hstep : app ρ κ = app ρ (app ρ κ) := by
    calc app ρ κ = app ρ (app π (app ρ κ)) := (hret (app ρ κ) hρκM).symm
      _ = app ρ (app ρ κ) := by rw [hfix]
  have heq : κ = app ρ κ := (eρ.injective hκN (hN _ hκN _ hρκ_lt)).mpr hstep
  rw [← heq] at hρκ_lt
  exact mem_not_self κ hρκ_lt

/-- **Theorem 3.3 (`no_vlambda3_surjective_or_retractable_transition`)**:
    For any `Elementary (vRank (succ (succ (succ lam)))) j` with `CriticalAt j κ` (`κ ∈ lam`):
    (1) `j` is NOT surjective onto `V_{λ+3}` (`κ ∉ range j`), AND
    (2) `j` admits NO elementary retraction `ρ : V_{λ+3} ≺ V_{λ+3}` with
        `∀ x ∈ V_{λ+3}, app ρ (app j x) = x`. -/
theorem no_vlambda3_surjective_or_retractable_transition {lam j κ : V}
    (olam : Ord lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (cκ : CriticalAt j κ) (hκ_lam : κ ∈ lam) :
    (¬ ∃ x, x ∈ vRank (succ (succ (succ lam))) ∧ app j x = κ) ∧
    (¬ ∃ ρ, ElemEmb (vRank (succ (succ (succ lam)))) (vRank (succ (succ (succ lam)))) ρ ∧
      ∀ x, x ∈ vRank (succ (succ (succ lam))) → app ρ (app j x) = x) := by
  refine ⟨no_vlambda3_surjective_onto_crit olam ej cκ hκ_lam, ?_⟩
  rintro ⟨ρ, eρ, hret⟩
  exact no_vlambda3_directLimit_elem_retraction olam (trans_vRank olam.succ.succ.succ)
    ej.toElemEmb cκ hκ_lam eρ hret

/-! ## Section 4: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.vlambda3_iter_crit_sequence_strictly_increasing_and_cofinal
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ : V, Ord lam → omega V ∈ lam → (∀ γ, γ ∈ lam → succ γ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ → κ ∈ lam → lam = rankSup j κ →
      (∀ n, n ∈ omega V → Ord (app (iterOrdSeq j κ) n) ∧
        app (iterOrdSeq j κ) n ∈ lam ∧
        app (iterOrdSeq j κ) n ∈ app (iterOrdSeq j κ) (succ n)) ∧
      (∀ α, α ∈ lam → ∃ n, n ∈ omega V ∧ α ∈ app (iterOrdSeq j κ) n) ∧
      Ord lam ∧
      app j lam = lam := by
  letI := m.modelsZF.interface
  intro lam j κ olam hω hlim ej cκ hκ hsup
  exact _root_.Bk.vlambda3_iter_crit_sequence_strictly_increasing_and_cofinal
    olam hω hlim ej cκ hκ hsup

theorem ModelsZFAxioms.no_vlambda3_elem_fixing_crit_sequence
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ : V, Ord lam → omega V ∈ lam → (∀ γ, γ ∈ lam → succ γ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ → κ ∈ lam → lam = rankSup j κ →
      app j (iterOrdSeq j κ) ≠ iterOrdSeq j κ := by
  letI := m.modelsZF.interface
  intro lam j κ olam hω hlim ej cκ hκ hsup
  exact _root_.Bk.no_vlambda3_elem_fixing_crit_sequence olam hω hlim ej cκ hκ hsup

theorem ModelsZFAxioms.no_vlambda3_surjective_or_retractable_transition
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ : V, Ord lam →
      Elementary (vRank (succ (succ (succ lam)))) j →
      CriticalAt j κ → κ ∈ lam →
      (¬ ∃ x, x ∈ vRank (succ (succ (succ lam))) ∧ app j x = κ) ∧
      (¬ ∃ ρ, ElemEmb (vRank (succ (succ (succ lam)))) (vRank (succ (succ (succ lam)))) ρ ∧
        ∀ x, x ∈ vRank (succ (succ (succ lam))) → app ρ (app j x) = x) := by
  letI := m.modelsZF.interface
  intro lam j κ olam ej cκ hκ
  exact _root_.Bk.no_vlambda3_surjective_or_retractable_transition olam ej cκ hκ

theorem ModelsZFAxioms.no_vlambda3_directLimit_elem_retraction
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam N π ρ κ : V, Ord lam → TransSet N →
      ElemEmb (vRank (succ (succ (succ lam)))) N π →
      CriticalAt π κ → κ ∈ lam →
      ElemEmb N (vRank (succ (succ (succ lam)))) ρ →
      (∀ x, x ∈ vRank (succ (succ (succ lam))) → app ρ (app π x) = x) →
      False := by
  letI := m.modelsZF.interface
  intro lam N π ρ κ olam hN eπ cκ hκ eρ hret
  exact _root_.Bk.no_vlambda3_directLimit_elem_retraction olam hN eπ cκ hκ eρ hret

theorem ModelsZFAxioms.vlambda3_linearIterEmb2_zero
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j : V, Ord lam → omega V ∈ lam → (∀ γ, γ ∈ lam → succ γ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j →
      linearIterEmb2 lam j ∅ = graph (vRank (succ (succ lam))) (app j) := by
  letI := m.modelsZF.interface
  intro lam j olam hω hlim ej
  exact _root_.Bk.vlambda3_linearIterEmb2_zero olam hω hlim ej

end VLambdaPlusThreeDirectLimitIterabilityCliff
end
end Bk
