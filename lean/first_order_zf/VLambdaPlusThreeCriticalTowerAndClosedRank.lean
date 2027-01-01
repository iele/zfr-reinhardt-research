import OneExtendibleAperiodicOrbitAndDedekindInfinitude

/-!
# First-Order `ZF` Theory of Nontrivial $j : V_{\alpha+3} \prec V_{\alpha+3}$ / $V_{\lambda+3} \prec V_{\lambda+3}$:
# Rank-Induction Rigidity, Top-3 Automatic Fixity, Flat-Coded $j \upharpoonright V_{\lambda+1} \in V_{\lambda+2}$,
# Critical Tower, & Unconditional Choiceless `ClosedRank λ` / `Thin λ` (`Wave 55 Gen-165`, `v2.60.0-gen165`, `LW-503`)

**Campaign 3 Phase 1 — Role A Unsealed Frontier Launch (16th `first_order_zf/`-class End-to-End First-Order `ZF` Module).**

Zero Choice (`AC`), zero `DC_ω`, zero `λ-DC`, zero conditional `_of_...` shortcut hypotheses!
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section VLambdaPlusThreeCriticalTowerAndClosedRank
variable {V : Type} [ZF V]

/-! ## Section 0: First-Order Preservation Helpers -/

private theorem ord_succ_inj {a b : V} (oa : Ord a) (ob : Ord b) (h : succ a = succ b) :
    a = b := by
  have ha : a ∈ succ b := h ▸ self_mem_succ a
  have hb : b ∈ succ a := h.symm ▸ self_mem_succ b
  rcases mem_succ.mp ha with hlt | rfl
  · rcases mem_succ.mp hb with hgt | rfl
    · exact (mem_not_self a (oa.mem_trans hgt hlt)).elim
    · rfl
  · rfl

private theorem elem_empty_fix {M j : V} (hM : TransSet M) (ej : Elementary M j)
    (h0 : (∅ : V) ∈ M) : app j ∅ = ∅ := by
  let φ : Formula Unit := Formula.all (.neg (.mem none (some ())))
  have hsat : φ.sat M (fun _ => (∅ : V)) := fun _ _ hz => not_mem_empty _ hz
  have hjsat := (ej.2 φ (fun _ => (∅ : V)) (fun _ => h0)).mp hsat
  exact ext fun z =>
    ⟨fun hz => (hjsat z (hM _ (ej.1.app h0) z hz) hz).elim,
     fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_succ_map {M j x : V} (hM : TransSet M) (ej : Elementary M j)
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

private theorem elem_pow_eq_of_mem {M j x : V} (hM : TransSet M) (ej : Elementary M j)
    (hpx : pow x ∈ M) (hpjx : pow (app j x) ∈ M) : app j (pow x) = pow (app j x) := by
  have hx : x ∈ M := hM _ hpx x (mem_pow.mpr fun _ h => h)
  let φ : Formula Bool :=
    Formula.all ((Formula.mem none (some false)).equiv (subSatF none (some true)))
  have hsat : φ.sat M (env2 x (pow x)) := by
    simp only [φ, Formula.sat, Formula.sat_equiv, extendEnv, env2]
    intro z hz
    rw [subSatF_spec hM (x := none) (y := some true) (v := extendEnv (env2 x (pow x)) z) hz]
    exact mem_pow
  have hjsat := (ej.2 φ (env2 x (pow x)) (env2_in hx hpx)).mp hsat
  simp only [φ, Formula.sat, Formula.sat_equiv, extendEnv, env2] at hjsat
  apply ext; intro z; rw [mem_pow]
  by_cases hz : z ∈ M
  · have h1 := hjsat z hz
    have h2 : Formula.sat M (subSatF none (some true))
        (extendEnv (fun i => app j (env2 x (pow x) i)) z) ↔ z ⊆ app j x :=
      subSatF_spec hM (x := none) (y := some true)
        (v := extendEnv (fun i => app j (env2 x (pow x) i)) z) hz
    exact h1.trans h2
  · constructor
    · intro hmem; exact (hz (hM _ (ej.1.app hpx) z hmem)).elim
    · intro hsub; exact (hz (hM _ hpjx z (mem_pow.mpr hsub))).elim

private theorem elem_fixes_subset {M j a b : V} (hM : TransSet M) (ej : Elementary M j)
    (ha : a ∈ M) (hb : b ∈ M) (hba : b ⊆ a)
    (hja : app j a = a) (hfix : ∀ z, z ∈ a → app j z = z) :
    app j b = b := by
  have hsub : app j b ⊆ app j a := (ej.toElemEmb.sub_iff hM hM hb ha).mp hba
  rw [hja] at hsub
  apply ext; intro z
  constructor
  · intro hzj
    have hza : z ∈ a := hsub z hzj
    have h := (ej.toElemEmb.preserves (hM _ ha z hza) hb).mpr
    rw [hfix z hza] at h
    exact h hzj
  · intro hzb
    have hza : z ∈ a := hba z hzb
    have h := (ej.toElemEmb.preserves (hM _ ha z hza) hb).mp hzb
    rwa [hfix z hza] at h

private def relFormula2 : {α : Type} → Formula α → Formula (Option α)
  | _, .mem a b => .mem (some a) (some b)
  | _, .eq a b => .eq (some a) (some b)
  | _, .neg a => .neg (relFormula2 a)
  | _, .and a b => .and (relFormula2 a) (relFormula2 b)
  | _, .all a => .all (.imp (.mem none (some none))
      (Formula.mapVar (fun o => match o with
        | none => some none
        | some none => none
        | some (some x) => some (some x)) (relFormula2 a)))

private theorem relFormula2_sat {M N : V} (hM : TransSet M) (hNM : N ∈ M) :
    ∀ {α : Type} (ψ : Formula α) (w : α → V), (∀ i, w i ∈ N) →
      (ψ.sat N w ↔ (relFormula2 ψ).sat M (extendEnv w N))
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg a, w, hw => not_congr (relFormula2_sat hM hNM a w hw)
  | _, .and a b, w, hw => and_congr (relFormula2_sat hM hNM a w hw) (relFormula2_sat hM hNM b w hw)
  | _, .all a, w, hw => by
    simp only [relFormula2, Formula.sat, Formula.sat_imp, Formula.sat_mapVar]
    have hfun : ∀ x,
        (fun i => extendEnv (extendEnv w N) x (match i with
          | none => some none
          | some none => none
          | some (some y) => some (some y))) = extendEnv (extendEnv w x) N := by
      intro x; funext i; cases i with
      | none => rfl
      | some o => cases o <;> rfl
    constructor
    · intro h x _ hxN
      rw [hfun x]
      exact (relFormula2_sat hM hNM a (extendEnv w x)
        (fun o => match o with | none => hxN | some i => hw i)).mp (h x hxN)
    · intro h x hxN
      have hs := h x (hM _ hNM x hxN) hxN
      rw [hfun x] at hs
      exact (relFormula2_sat hM hNM a (extendEnv w x)
        (fun o => match o with | none => hxN | some i => hw i)).mpr hs

private theorem elemEmb_restrict_to_mem {M N j : V} (hM : TransSet M)
    (ej : Elementary M j) (hNM : N ∈ M) :
    ElemEmb N (app j N) (graph N (app j)) := by
  have hfun : IsFun (graph N (app j)) N (app j N) := by
    refine ⟨?_, fun x hx => ?_⟩
    · apply ext; intro z
      rw [mem_graph (by definable), mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph (by definable) hx]
    · rw [app_graph (by definable) hx]
      exact (ej.toElemEmb.preserves (hM _ hNM x hx) hNM).mp hx
  refine ⟨hfun, fun {ι} φ v hv => ?_⟩
  have hvM : ∀ o : Option ι, extendEnv v N o ∈ M := fun o =>
    match o with
    | none => hNM
    | some i => hM _ hNM _ (hv i)
  have hvj : ∀ i, app j (v i) ∈ app j N := fun i =>
    (ej.toElemEmb.preserves (hM _ hNM _ (hv i)) hNM).mp (hv i)
  have h1 := relFormula2_sat hM hNM φ v hv
  have h2 := ej.2 (relFormula2 φ) (extendEnv v N) hvM
  have hmap : (fun o => app j (extendEnv v N o)) = extendEnv (fun i => app j (v i)) (app j N) := by
    funext o; cases o with | none => rfl | some i => rfl
  have h3 := relFormula2_sat hM (ej.1.app hNM) φ (fun i => app j (v i)) hvj
  have hfun_eq : (fun i => app (graph N (app j)) (v i)) = fun i => app j (v i) :=
    funext fun i => app_graph (by definable) (hv i)
  rw [hfun_eq, h1, h2, hmap, ← h3]

/-- Direct `ElemEmb` transfer of a 3-argument `UP TransSet` predicate. -/
private theorem elemEmb_pres_up3 {M N p a b c : V} (hM : TransSet M) (hN : TransSet N)
    (ep : ElemEmb M N p)
    {P : V → V → V → V → Prop}
    (hP : UP (TransSet (V := V)) (Ctx.nil V).more.more.more (fun K ((((), x), y), z) => P K x y z))
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) :
    P M a b c ↔ P N (app p a) (app p b) (app p c) := by
  let vU : (Ctx.nil V).more.more.more.I → (Option Bool) → V := fun i o =>
    match o with
    | none => i.2
    | some true => i.1.1.2
    | some false => i.1.2
  have hnU : NamesU vU := ⟨fun x hx => by
    rcases hx with rfl | ⟨x', hx', rfl⟩
    · exact ⟨none, fun _ => rfl⟩
    · rcases hx' with rfl | ⟨x'', hx'', rfl⟩
      · exact ⟨some false, fun _ => rfl⟩
      · rcases hx'' with rfl | ⟨_, hfalse, _⟩
        · exact ⟨some true, fun _ => rfl⟩
        · exact False.elim hfalse⟩
  obtain ⟨φ, hφ⟩ := hP.compile hnU
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more) ((((), a), b), c) :=
    (((InM.nil M ()).more ha).more hb).more hc
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more) ((((), app p a), app p b), app p c) :=
    (((InM.nil N ()).more (ep.1.app ha)).more (ep.1.app hb)).more (ep.1.app hc)
  have h1 : Formula.sat M φ (vU ((((), a), b), c)) ↔ P M a b c :=
    hφ M hM ((((), a), b), c) hiM
  have h2 : Formula.sat N φ (vU ((((), app p a), app p b), app p c)) ↔
      P N (app p a) (app p b) (app p c) :=
    hφ N hN ((((), app p a), app p b), app p c) hiN
  have hvM : ∀ o : Option Bool, vU ((((), a), b), c) o ∈ M := fun o =>
    match o with
    | none => hc
    | some true => ha
    | some false => hb
  have hfun : (fun o => app p (vU ((((), a), b), c) o)) =
      vU ((((), app p a), app p b), app p c) := by
    funext o; cases o with
    | none => rfl
    | some b' => cases b' <;> rfl
  rw [← h1, ← h2, ← hfun]
  exact ep.2 φ _ hvM

/-- Helper: `vTable ξ ∈ vRank (succ ξ)` for every limit ordinal `ξ`. -/
private theorem vTable_limit_mem_vRank_succ {ξ : V} (oξ : Ord ξ)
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

private def IsVTableTriple (M ξ f W : V) : Prop :=
  (∀ η, η ∈ ξ → ∃ y, y ∈ M ∧ op η y ∈ f) ∧
  (∀ η, η ∈ ξ → ∀ y₁, y₁ ∈ M → ∀ y₂, y₂ ∈ M → op η y₁ ∈ f → op η y₂ ∈ f → y₁ = y₂) ∧
  (∀ η, η ∈ ξ → ∀ y, y ∈ M → op η y ∈ f →
    ∀ z, z ∈ M → (z ∈ y ↔ ∃ γ, γ ∈ η ∧ ∃ w, w ∈ M ∧ op γ w ∈ f ∧ z ⊆ w)) ∧
  (∀ z, z ∈ M → (z ∈ W ↔ ∃ η, η ∈ ξ ∧ ∃ y, y ∈ M ∧ op η y ∈ f ∧ z ∈ y))

private theorem UP.isVTableTriple :
    UP (TransSet (V := V)) (Ctx.nil V).more.more.more
      (fun M ((((), ξ), f), W) => IsVTableTriple M ξ f W) := by
  have hC : ∀ M : V, TransSet M → TransSet M := fun _ h => h
  have dξ : UT (TransSet (V := V)) (Ctx.nil V).more.more.more (fun _ i => i.1.1.2) :=
    UT.last.old.old
  have df : UT (TransSet (V := V)) (Ctx.nil V).more.more.more (fun _ i => i.1.2) :=
    UT.last.old
  have dW : UT (TransSet (V := V)) (Ctx.nil V).more.more.more (fun _ i => i.2) :=
    UT.last
  have memOp : ∀ {Γ : Ctx V} {x y f : V → Γ.I → V},
      UT (TransSet (V := V)) Γ x → UT (TransSet (V := V)) Γ y → UT (TransSet (V := V)) Γ f →
      UP (TransSet (V := V)) Γ (fun M i => op (x M i) (y M i) ∈ f M i) := by
    intro Γ x y f dx dy df'
    exact .congr (.ex (p := fun M i u => u ∈ f M i ∧ u = op (x M i) (y M i))
      (.and (.mem .last df'.old) (UP.isOp hC dx.old dy.old .last)))
      (fun M hM i hi => by
        constructor
        · rintro ⟨u, _, huf, rfl⟩; exact huf
        · intro hop; exact ⟨op (x M i) (y M i), hM _ (df'.inM hM hi) _ hop, hop, rfl⟩)
  refine .and ?_ (.and ?_ (.and ?_ ?_))
  · exact UP.ball hC dξ (.ex (memOp UT.last.old .last df.old.old))
  · exact UP.ball hC dξ (.all (.all (.imp (memOp UT.last.old.old UT.last.old df.old.old.old)
      (.imp (memOp UT.last.old.old .last df.old.old.old) (.eq UT.last.old .last)))))
  · exact UP.ball hC dξ (.all (.imp (memOp UT.last.old .last df.old.old)
      (.all (.iff (.mem .last UT.last.old)
        (UP.bex hC UT.last.old.old (.ex (.and
          (memOp UT.last.old .last df.old.old.old.old.old)
          (UT.sub hC UT.last.old.old .last))))))))
  · exact .all (.iff (.mem .last dW.old)
      (UP.bex hC dξ.old (.ex (.and
        (memOp UT.last.old .last df.old.old.old)
        (.mem UT.last.old.old .last)))))

/-- Universal `vRank`-preservation for limit ordinals: for ANY `Elementary (vRank β) j` and ANY
limit ordinal `γ ∈ β`, **`app j (vRank γ) = vRank (app j γ)`**! -/
private theorem elem_maps_vRank_of_limit {β γ j : V} (oβ : Ord β) (oγ : Ord γ)
    (hγβ : γ ∈ β) (hlim : ∀ η, η ∈ γ → succ η ∈ γ)
    (ej : Elementary (vRank β) j) :
    app j (vRank γ) = vRank (app j γ) := by
  have hM : TransSet (vRank β) := trans_vRank oβ
  have hv_mem : ∀ η, η ∈ β → vRank η ∈ vRank β := fun η hη => vRank_mem_vRank oβ hη
  have hγM : γ ∈ vRank β := ord_mem_vRank oβ hγβ
  have hvγM : vRank γ ∈ vRank β := hv_mem γ hγβ
  have ojγ : Ord (app j γ) := (ej.toElemEmb.ord_iff hM hM hγM).mp oγ
  have hjγβ : app j γ ∈ β := ord_of_mem_vRank oβ ojγ (ej.1.app hγM)
  have hlim_j : ∀ η, η ∈ app j γ → succ η ∈ app j γ := by
    intro η hη
    have hηM : η ∈ vRank β := hM _ (ej.1.app hγM) η hη
    have oη : Ord η := ojγ.mem hη
    have hs_sub : succ η ⊆ app j γ := fun z hz => by
      rcases mem_succ.mp hz with hlt | rfl
      · exact ojγ.mem_trans hη hlt
      · exact hη
    rcases oη.succ.trichotomy ojγ with hlt | heq | hgt
    · exact hlt
    · let isSuccF : Formula Unit :=
        Formula.ex ((Formula.mem none (some ())).and
          (Formula.all ((Formula.mem none (some (some ()))).equiv
            ((Formula.mem none (some none)).or (Formula.eq none (some none))))))
      have hj_sat : isSuccF.sat (vRank β) (fun _ => app j γ) := by
        intro h
        exact h η hηM ⟨hη, fun z _ => by
          simp only [Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv]
          rw [← heq]; exact mem_succ⟩
      have h_sat := (ej.2 isSuccF (fun _ => γ) (fun _ => hγM)).mpr hj_sat
      have h_ex : ∃ δ, δ ∈ vRank β ∧
          δ ∈ γ ∧ ∀ z, z ∈ vRank β → (z ∈ γ ↔ z ∈ δ ∨ z = δ) :=
        Classical.byContradiction fun hno => h_sat fun δ hδM hd => by
          simp only [Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv] at hd
          exact hno ⟨δ, hδM, hd⟩
      obtain ⟨δ, _, hδ, hδ_eq⟩ := h_ex
      have hγ_eq : γ = succ δ := ext fun z => by
        by_cases hzM : z ∈ vRank β
        · rw [mem_succ]; exact hδ_eq z hzM
        · constructor
          · intro h; exact (hzM (hM _ hγM z h)).elim
          · intro h; rw [mem_succ] at h
            rcases h with h1 | rfl
            · exact (hzM (hM _ hγM z (oγ.mem_trans hδ h1))).elim
            · exact (hzM (hM _ hγM z hδ)).elim
      have := hlim δ hδ
      rw [← hγ_eq] at this
      exact (mem_not_self γ this).elim
    · exact (mem_not_self (app j γ) (hs_sub _ hgt)).elim
  have htM : vTable γ ∈ vRank β := by
    have ht_in := vTable_limit_mem_vRank_succ oγ hlim
    have hsγ_sub : succ γ ⊆ β := fun z hz => by
      rcases mem_succ.mp hz with hlt | rfl
      · exact oβ.mem_trans hγβ hlt
      · exact hγβ
    exact vRank_mono_sub oγ.succ oβ hsγ_sub _ ht_in
  have hdt : T₁ (recVal γ (fun x y => x ∈ y) vStep) :=
    defRecVal _ (by definable) vStep_df
  have hop_mem : ∀ η, η ∈ γ → ∀ y, op η y ∈ vTable γ ↔ y = vRank η := by
    intro η hη y
    constructor
    · intro ho
      obtain ⟨δ, hδ, heq⟩ := (mem_graph hdt).mp ho
      obtain ⟨h1, h2⟩ := op_inj heq
      have hδ_eq : δ = η := h1.symm
      rw [hδ_eq] at hδ h2
      have hval : recVal γ (fun x y => x ∈ y) vStep η = vRank η := by
        rw [← app_recGraph (by definable) vStep_df hδ]
        exact vTable_agree oγ (oγ.mem hδ).succ hδ (self_mem_succ η)
      exact h2.trans hval
    · rintro rfl
      have hmem := (mem_graph hdt).mpr ⟨η, hη, rfl⟩
      have heq : recVal γ (fun x y => x ∈ y) vStep η = vRank η := by
        rw [← app_recGraph (by definable) vStep_df hη]
        exact vTable_agree oγ (oγ.mem hη).succ hη (self_mem_succ η)
      rwa [heq] at hmem
  have htrip : IsVTableTriple (vRank β) γ (vTable γ) (vRank γ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro η hη
      exact ⟨vRank η, hv_mem η (oβ.mem_trans hγβ hη), (hop_mem η hη _).mpr rfl⟩
    · intro η hη y₁ _ y₂ _ h1 h2
      rw [(hop_mem η hη y₁).mp h1, (hop_mem η hη y₂).mp h2]
    · intro η hη y _ hy z _
      rw [(hop_mem η hη y).mp hy, mem_vRank_iff (oγ.mem hη)]
      constructor
      · rintro ⟨δ, hδ, hsub⟩
        have hδγ : δ ∈ γ := oγ.mem_trans hη hδ
        exact ⟨δ, hδ, vRank δ, hv_mem δ (oβ.mem_trans hγβ hδγ), (hop_mem δ hδγ _).mpr rfl, hsub⟩
      · rintro ⟨δ, hδ, w, _, hw, hsub⟩
        rw [(hop_mem δ (oγ.mem_trans hη hδ) w).mp hw] at hsub
        exact ⟨δ, hδ, hsub⟩
    · intro z _
      rw [mem_vRank_iff oγ]
      constructor
      · rintro ⟨δ, hδ, hsub⟩
        have hz_in : z ∈ vRank (succ δ) := (mem_vRank_succ_iff (oγ.mem hδ)).mpr hsub
        exact ⟨succ δ, hlim δ hδ, vRank (succ δ), hv_mem _ (oβ.mem_trans hγβ (hlim δ hδ)),
          (hop_mem _ (hlim δ hδ) _).mpr rfl, hz_in⟩
      · rintro ⟨η, hη, y, _, hy, hzy⟩
        rw [(hop_mem η hη y).mp hy] at hzy
        obtain ⟨δ, hδ, hsub⟩ := (mem_vRank_iff (oγ.mem hη)).mp hzy
        exact ⟨δ, oγ.mem_trans hη hδ, hsub⟩
  have hjtrip := (elemEmb_pres_up3 hM hM ej.toElemEmb UP.isVTableTriple hγM htM hvγM).mp htrip
  have hjf_eq : ∀ η, η ∈ app j γ → ∀ y, y ∈ vRank β →
      (op η y ∈ app j (vTable γ) ↔ y = vRank η) := by
    refine ojγ.induction (fun η => ∀ y, y ∈ vRank β →
      (op η y ∈ app j (vTable γ) ↔ y = vRank η)) (by definable) ?_
    intro η hη ihη y hyM
    constructor
    · intro hoy
      apply ext; intro z
      constructor
      · intro hzy
        have hzM : z ∈ vRank β := hM _ hyM z hzy
        obtain ⟨δ, hδ, w, hwM, hw, hsub⟩ := (hjtrip.2.2.1 η hη y hyM hoy z hzM).mp hzy
        rw [(ihη δ hδ w hwM).mp hw] at hsub
        exact (mem_vRank_iff (ojγ.mem hη)).mpr ⟨δ, hδ, hsub⟩
      · intro hzv
        obtain ⟨δ, hδ, hsub⟩ := (mem_vRank_iff (ojγ.mem hη)).mp hzv
        have hδjγ : δ ∈ app j γ := ojγ.mem_trans hη hδ
        have hvδM : vRank δ ∈ vRank β := hv_mem δ (oβ.mem_trans hjγβ hδjγ)
        have hzM : z ∈ vRank β :=
          hM _ (hv_mem _ (oβ.mem_trans hjγβ (hlim_j δ hδjγ))) z
            ((mem_vRank_succ_iff (ojγ.mem hδjγ)).mpr hsub)
        exact (hjtrip.2.2.1 η hη y hyM hoy z hzM).mpr
          ⟨δ, hδ, vRank δ, hvδM, (ihη δ hδ (vRank δ) hvδM).mpr rfl, hsub⟩
    · rintro rfl
      obtain ⟨w, hwM, hw⟩ := hjtrip.1 η hη
      have hw_eq : w = vRank η := by
        apply ext; intro z
        constructor
        · intro hzw
          have hzM : z ∈ vRank β := hM _ hwM z hzw
          obtain ⟨δ, hδ, u, huM, hu, hsub⟩ := (hjtrip.2.2.1 η hη w hwM hw z hzM).mp hzw
          rw [(ihη δ hδ u huM).mp hu] at hsub
          exact (mem_vRank_iff (ojγ.mem hη)).mpr ⟨δ, hδ, hsub⟩
        · intro hzv
          obtain ⟨δ, hδ, hsub⟩ := (mem_vRank_iff (ojγ.mem hη)).mp hzv
          have hδjγ : δ ∈ app j γ := ojγ.mem_trans hη hδ
          have hvδM : vRank δ ∈ vRank β := hv_mem δ (oβ.mem_trans hjγβ hδjγ)
          have hzM : z ∈ vRank β :=
            hM _ (hv_mem _ (oβ.mem_trans hjγβ (hlim_j δ hδjγ))) z
              ((mem_vRank_succ_iff (ojγ.mem hδjγ)).mpr hsub)
          exact (hjtrip.2.2.1 η hη w hwM hw z hzM).mpr
            ⟨δ, hδ, vRank δ, hvδM, (ihη δ hδ (vRank δ) hvδM).mpr rfl, hsub⟩
      rwa [← hw_eq]
  apply ext; intro z
  constructor
  · intro hzj
    have hzM : z ∈ vRank β := hM _ (ej.1.app hvγM) z hzj
    obtain ⟨η, hη, y, hyM, hy, hzy⟩ := (hjtrip.2.2.2 z hzM).mp hzj
    rw [(hjf_eq η hη y hyM).mp hy] at hzy
    exact vRank_mono_mem ojγ hη z hzy
  · intro hzv
    have hzM : z ∈ vRank β := hM _ (hv_mem _ hjγβ) z hzv
    obtain ⟨δ, hδ, hsub⟩ := (mem_vRank_iff ojγ).mp hzv
    have hsδ : succ δ ∈ app j γ := hlim_j δ hδ
    exact (hjtrip.2.2.2 z hzM).mpr
      ⟨succ δ, hsδ, vRank (succ δ), hv_mem _ (oβ.mem_trans hjγβ hsδ),
        (hjf_eq _ hsδ _ (hv_mem _ (oβ.mem_trans hjγβ hsδ))).mpr rfl,
        (mem_vRank_succ_iff (ojγ.mem hδ)).mpr hsub⟩

/-! ## Section 1: Theorem 1 — Rank-Induction Rigidity & Existence/Uniqueness of `CriticalAt` -/

theorem criticalAt_unique {j c₁ c₂ : V} (h₁ : CriticalAt j c₁) (h₂ : CriticalAt j c₂) :
    c₁ = c₂ := by
  rcases h₁.1.trichotomy h₂.1 with hlt | heq | hgt
  · exact (h₁.2.1 (h₂.2.2 c₁ hlt)).elim
  · exact heq
  · exact (h₂.2.1 (h₁.2.2 c₂ hgt)).elim

/-- **Theorem 1a (`elementary_vRank_eq_id_of_ord_fixed`)**:
In pure `ZF` (zero `AC`), for ANY ordinal `β` and ANY `Elementary (vRank β) j`:
if `j` fixes every ordinal `ξ ∈ β`, then `j` fixes every set `x ∈ vRank β`! -/
theorem elementary_vRank_eq_id_of_ord_fixed {β j : V} (oβ : Ord β)
    (ej : Elementary (vRank β) j) (hfix : ∀ ξ, ξ ∈ β → app j ξ = ξ) :
    ∀ x, x ∈ vRank β → app j x = x := by
  have hM : TransSet (vRank β) := trans_vRank oβ
  have hv_mem : ∀ η, η ∈ β → vRank η ∈ vRank β := fun η hη => vRank_mem_vRank oβ hη
  have hrank_fix : ∀ ξ, ξ ∈ β → app j (vRank ξ) = vRank ξ ∧ ∀ x, x ∈ vRank ξ → app j x = x := by
    refine oβ.induction (fun ξ => app j (vRank ξ) = vRank ξ ∧ ∀ x, x ∈ vRank ξ → app j x = x)
      (by definable) ?_
    intro ξ hξ ih
    have oξ : Ord ξ := oβ.mem hξ
    have hvξM : vRank ξ ∈ vRank β := hv_mem ξ hξ
    rcases oξ.trichotomy ord_empty with h | h | h
    · exact (not_mem_empty _ h).elim
    · have hve : vRank ξ = ∅ := by
        rw [h]
        exact ext fun z => ⟨fun hz => by
          obtain ⟨γ, hγ, _⟩ := (mem_vRank_iff ord_empty).mp hz
          exact (not_mem_empty _ hγ).elim, fun hz => (not_mem_empty z hz).elim⟩
      refine ⟨?_, fun x hx => (not_mem_empty x (hve ▸ hx)).elim⟩
      rw [hve]; exact elem_empty_fix hM ej (hve ▸ hvξM)
    · by_cases hsucc : ∃ η, η ∈ ξ ∧ ξ = succ η
      · obtain ⟨η, hη, rfl⟩ := hsucc
        have hηβ : η ∈ β := oβ.mem_trans hξ hη
        obtain ⟨hjvη, hfixη⟩ := ih η hη
        have hv_eq : vRank (succ η) = pow (vRank η) := vRank_succ (oβ.mem hηβ)
        have hjv_s : app j (vRank (succ η)) = vRank (succ η) := by
          rw [hv_eq] at hvξM ⊢
          have hp := elem_pow_eq_of_mem hM ej hvξM (by rwa [hjvη])
          rwa [hjvη] at hp
        refine ⟨hjv_s, fun x hx => ?_⟩
        rw [hv_eq] at hx
        exact elem_fixes_subset hM ej (hv_mem η hηβ) (hM _ hvξM x (hv_eq ▸ hx))
          (mem_pow.mp hx) hjvη hfixη
      · have hlim : ∀ η, η ∈ ξ → succ η ∈ ξ := by
          intro η hη
          have hsub : succ η ⊆ ξ := fun z hz => by
            rcases mem_succ.mp hz with hlt | rfl
            · exact oξ.mem_trans hη hlt
            · exact hη
          rcases (oξ.mem hη).succ.trichotomy oξ with hlt | heq | hgt
          · exact hlt
          · exact (hsucc ⟨η, hη, heq.symm⟩).elim
          · exact (mem_not_self ξ (hsub ξ hgt)).elim
        have hfix_ξ : ∀ x, x ∈ vRank ξ → app j x = x := by
          intro x hx
          obtain ⟨η, hη, hxsub⟩ := (mem_vRank_iff oξ).mp hx
          have hx_in : x ∈ vRank (succ η) := (mem_vRank_succ_iff (oξ.mem hη)).mpr hxsub
          exact (ih (succ η) (hlim η hη)).2 x hx_in
        refine ⟨?_, hfix_ξ⟩
        rw [elem_maps_vRank_of_limit oβ oξ hξ hlim ej, hfix ξ hξ]
  intro x hx
  obtain ⟨ξ, hξ, hxsub⟩ := (mem_vRank_iff oβ).mp hx
  exact elem_fixes_subset hM ej (hv_mem ξ hξ) hx hxsub (hrank_fix ξ hξ).1 (hrank_fix ξ hξ).2

/-- **Theorem 1b (`nontrivial_elementary_vRank_exists_criticalAt`)**:
Any nontrivial elementary embedding `j : V_β ≺ V_β` (`∃ x ∈ vRank β, app j x ≠ x`) has a
**unique** critical point `κ ∈ β` with `CriticalAt j κ`! -/
theorem nontrivial_elementary_vRank_exists_criticalAt {β j : V} (oβ : Ord β)
    (ej : Elementary (vRank β) j) (hnt : ∃ x, x ∈ vRank β ∧ app j x ≠ x) :
    ∃ κ, κ ∈ β ∧ CriticalAt j κ ∧ ∀ κ', CriticalAt j κ' → κ' = κ := by
  have hmoved : ∃ ξ, ξ ∈ β ∧ app j ξ ≠ ξ := by
    apply Classical.byContradiction
    intro hno
    have hfix : ∀ ξ, ξ ∈ β → app j ξ = ξ := fun ξ hξ =>
      Classical.byContradiction fun hne => hno ⟨ξ, hξ, hne⟩
    obtain ⟨x, hx, hne⟩ := hnt
    exact hne (elementary_vRank_eq_id_of_ord_fixed oβ ej hfix x hx)
  let S := sep β (fun ξ => app j ξ ≠ ξ)
  have hS_sub : S ⊆ β := fun _ hz => ((mem_sep (by definable)).mp hz).1
  have hS_ne : S ≠ ∅ := by
    obtain ⟨ξ, hξ, hne⟩ := hmoved
    intro he
    have : ξ ∈ S := (mem_sep (by definable)).mpr ⟨hξ, hne⟩
    rw [he] at this
    exact not_mem_empty ξ this
  obtain ⟨κ, hκS, hmin_sub⟩ := oβ.minimal hS_sub hS_ne
  obtain ⟨hκβ, hjκ⟩ := (mem_sep (by definable)).mp hκS
  have hmin : ∀ x, x ∈ κ → app j x = x := by
    intro x hx
    apply Classical.byContradiction
    intro hne
    have hxS : x ∈ S := (mem_sep (by definable)).mpr ⟨oβ.mem_trans hκβ hx, hne⟩
    exact mem_not_self x (hmin_sub x hxS x hx)
  have hcrit : CriticalAt j κ := ⟨oβ.mem hκβ, hjκ, hmin⟩
  exact ⟨κ, hκβ, hcrit, fun κ' h' => criticalAt_unique h' hcrit⟩

/-! ## Section 2: Theorem 2 — Automatic Top-3 Fixity, Restrictions, & Flat-Coded `j₁ ∈ V_{α+2}` -/

private theorem elem_vRank_succ_fixes_top_ord {γ j : V} (oγ : Ord γ)
    (ej : Elementary (vRank (succ γ)) j) : app j γ = γ := by
  have hM : TransSet (vRank (succ γ)) := trans_vRank oγ.succ
  have hγM : γ ∈ vRank (succ γ) := ord_mem_vRank oγ.succ (self_mem_succ γ)
  let maxOrdF : Formula Unit :=
    (ordSatF ()).and (Formula.all ((ordSatF none).imp (subSatF none (some ()))))
  have hmax_sat : maxOrdF.sat (vRank (succ γ)) (fun _ => γ) := by
    simp only [maxOrdF, Formula.sat, Formula.sat_imp]
    refine ⟨(ordSatF_spec hM hγM).mpr oγ, fun y hyM hyo => ?_⟩
    have oy := (ordSatF_spec hM hyM).mp hyo
    have hys : y ∈ succ γ := ord_of_mem_vRank oγ.succ oy hyM
    apply (subSatF_spec hM (x := none) (y := some ()) (v := extendEnv (fun _ => γ) y) hyM).mpr
    rcases mem_succ.mp hys with hlt | rfl
    · exact oγ.mem_subset hlt
    · exact fun _ h => h
  have hpmax := (ej.2 maxOrdF (fun _ => γ) (fun _ => hγM)).mp hmax_sat
  simp only [maxOrdF, Formula.sat, Formula.sat_imp] at hpmax
  have hjγM : app j γ ∈ vRank (succ γ) := ej.1.app hγM
  have ojγ : Ord (app j γ) := (ordSatF_spec hM hjγM).mp hpmax.1
  have hle : app j γ ⊆ γ := by
    rcases mem_succ.mp (ord_of_mem_vRank oγ.succ ojγ hjγM) with hlt | heq
    · exact oγ.mem_subset hlt
    · rw [heq]; exact fun _ h => h
  have hge : γ ⊆ app j γ :=
    (subSatF_spec hM (x := none) (y := some ()) (v := extendEnv (fun _ => app j γ) γ) hγM).mp
      (hpmax.2 γ hγM ((ordSatF_spec hM hγM).mpr oγ))
  exact ext fun z => ⟨hle z, hge z⟩

private theorem elem_fixes_pred_of_fixes_succ {M j η : V} (hM : TransSet M) (ej : Elementary M j)
    (oη : Ord η) (hsηM : succ η ∈ M) (hfix : app j (succ η) = succ η) :
    app j η = η := by
  have h1 : succ (app j η) = succ η := by
    rw [← elem_succ_map hM ej hsηM, hfix]
  have hηM : η ∈ M := hM _ hsηM η (self_mem_succ η)
  have ojη : Ord (app j η) := (ej.toElemEmb.ord_iff hM hM hηM).mp oη
  exact ord_succ_inj ojη oη h1

/-- **Flat-pair coding** of `(X, Y) ∈ V_{α+1} × V_{α+1}` as a single subset `flatPair1 X Y ⊆ V_α`. -/
def flatPair1 (X Y : V) : V :=
  bin (repl X (op ∅)) (repl Y (op (succ ∅)))

theorem flatPair1_df {Γ : Ctx V} {X Y : Γ.I → V} (dX : DT Γ X) (dY : DT Γ Y) :
    DT Γ (fun i => flatPair1 (X i) (Y i)) := by
  unfold flatPair1; definable

theorem flatPair1_fst_iff {X Y u : V} : op ∅ u ∈ flatPair1 X Y ↔ u ∈ X := by
  unfold flatPair1
  rw [mem_bin, mem_repl (by definable), mem_repl (by definable)]
  constructor
  · rintro (⟨u', hu', heq⟩ | ⟨w, _, heq⟩)
    · obtain ⟨_, rfl⟩ := op_inj heq; exact hu'
    · obtain ⟨h0, _⟩ := op_inj heq
      have hmem : (∅ : V) ∈ (∅ : V) := by
        have h := self_mem_succ (∅ : V)
        rwa [← h0] at h
      exact (not_mem_empty ∅ hmem).elim
  · intro hu; exact Or.inl ⟨u, hu, rfl⟩

theorem flatPair1_snd_iff {X Y w : V} : op (succ ∅) w ∈ flatPair1 X Y ↔ w ∈ Y := by
  unfold flatPair1
  rw [mem_bin, mem_repl (by definable), mem_repl (by definable)]
  constructor
  · rintro (⟨u, _, heq⟩ | ⟨w', hw', heq⟩)
    · obtain ⟨h0, _⟩ := op_inj heq
      have hmem : (∅ : V) ∈ (∅ : V) := by
        have h := self_mem_succ (∅ : V)
        rwa [h0] at h
      exact (not_mem_empty ∅ hmem).elim
    · obtain ⟨_, rfl⟩ := op_inj heq; exact hw'
  · intro hw; exact Or.inr ⟨w, hw, rfl⟩

theorem flatPair1_injective {X₁ Y₁ X₂ Y₂ : V} (h : flatPair1 X₁ Y₁ = flatPair1 X₂ Y₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ := by
  refine ⟨ext fun u => ?_, ext fun w => ?_⟩
  · rw [← flatPair1_fst_iff (Y := Y₁), h, flatPair1_fst_iff]
  · rw [← flatPair1_snd_iff (X := X₁), h, flatPair1_snd_iff]

theorem flatPair1_mem_vRank_succ {α X Y : V} (oα : Ord α) (hω : omega V ∈ α)
    (hlim : ∀ γ, γ ∈ α → succ γ ∈ α)
    (hX : X ∈ vRank (succ α)) (hY : Y ∈ vRank (succ α)) :
    flatPair1 X Y ∈ vRank (succ α) := by
  have h0 : (∅ : V) ∈ vRank α := ord_mem_vRank oα (oα.mem_trans hω empty_mem_omega)
  have h1 : succ ∅ ∈ vRank α :=
    ord_mem_vRank oα (oα.mem_trans hω (succ_mem_omega empty_mem_omega))
  rw [mem_vRank_succ_iff oα]
  intro z hz
  unfold flatPair1 at hz
  rw [mem_bin, mem_repl (by definable), mem_repl (by definable)] at hz
  rcases hz with ⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩
  · exact vRank_limit_op oα hω hlim h0 ((mem_vRank_succ_iff oα).mp hX u hu)
  · exact vRank_limit_op oα hω hlim h1 ((mem_vRank_succ_iff oα).mp hY w hw)

/-- First projection decoding of a flat pair `c` relative to `vRank α`. -/
def flatFst1 (α c : V) : V :=
  sep (vRank α) (fun u => op ∅ u ∈ c)

/-- Second projection decoding of a flat pair `c` relative to `vRank α`. -/
def flatSnd1 (α c : V) : V :=
  sep (vRank α) (fun w => op (succ ∅) w ∈ c)

theorem flatFst1_flatPair1 {α X Y : V} (oα : Ord α) (hX : X ∈ vRank (succ α)) :
    flatFst1 α (flatPair1 X Y) = X := by
  apply ext; intro u
  unfold flatFst1
  rw [mem_sep (by definable), flatPair1_fst_iff]
  exact ⟨fun h => h.2, fun hu => ⟨(mem_vRank_succ_iff oα).mp hX u hu, hu⟩⟩

theorem flatSnd1_flatPair1 {α X Y : V} (oα : Ord α) (hY : Y ∈ vRank (succ α)) :
    flatSnd1 α (flatPair1 X Y) = Y := by
  apply ext; intro w
  unfold flatSnd1
  rw [mem_sep (by definable), flatPair1_snd_iff]
  exact ⟨fun h => h.2, fun hw => ⟨(mem_vRank_succ_iff oα).mp hY w hw, hw⟩⟩

/-- **Flat-coded graph** `flatGraph1 α j ∈ V_{α+2}` of `j ↾ V_{α+1}`! -/
def flatGraph1 (α j : V) : V :=
  repl (vRank (succ α)) (fun X => flatPair1 X (app j X))

/-- **Lossless decoder** recovering `graph (vRank (succ α)) (app j)` from `flatGraph1 α j ∈ V_{α+2}`. -/
def decodeFlatGraph1 (α F : V) : V :=
  repl F (fun c => op (flatFst1 α c) (flatSnd1 α c))

theorem decodeFlatGraph1_df {Γ : Ctx V} {α F : Γ.I → V} (dα : DT Γ α) (dF : DT Γ F) :
    DT Γ (fun i => decodeFlatGraph1 (α i) (F i)) := by
  unfold decodeFlatGraph1 flatFst1 flatSnd1; definable

theorem flatGraph1_mem_vRank_succ2 {α j : V} (oα : Ord α) (hω : omega V ∈ α)
    (hlim : ∀ γ, γ ∈ α → succ γ ∈ α)
    (ej : Elementary (vRank (succ (succ (succ α)))) j)
    (hv1 : app j (vRank (succ α)) = vRank (succ α)) :
    flatGraph1 α j ∈ vRank (succ (succ α)) := by
  rw [mem_vRank_succ_iff oα.succ]
  intro c hc
  unfold flatGraph1 at hc
  obtain ⟨X, hX, rfl⟩ := (mem_repl (by definable)).mp hc
  have hv1M : vRank (succ α) ∈ vRank (succ (succ (succ α))) :=
    vRank_mem_vRank oα.succ.succ.succ
      (mem_succ.mpr (.inl (self_mem_succ (succ α))))
  have hXM : X ∈ vRank (succ (succ (succ α))) :=
    trans_vRank oα.succ.succ.succ _ hv1M X hX
  have hjX : app j X ∈ vRank (succ α) := by
    have h := (ej.toElemEmb.preserves hXM hv1M).mp hX
    rwa [hv1] at h
  exact flatPair1_mem_vRank_succ oα hω hlim hX hjX

theorem decodeFlatGraph1_eq_graph {α j : V} (oα : Ord α)
    (ej : Elementary (vRank (succ (succ (succ α)))) j)
    (hv1 : app j (vRank (succ α)) = vRank (succ α)) :
    decodeFlatGraph1 α (flatGraph1 α j) = graph (vRank (succ α)) (app j) := by
  have hv1M : vRank (succ α) ∈ vRank (succ (succ (succ α))) :=
    vRank_mem_vRank oα.succ.succ.succ
      (mem_succ.mpr (.inl (self_mem_succ (succ α))))
  apply ext; intro z
  unfold decodeFlatGraph1 flatGraph1
  rw [mem_repl (by definable), mem_graph (by definable)]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨X, hX, rfl⟩ := (mem_repl (by definable)).mp hc
    have hXM : X ∈ vRank (succ (succ (succ α))) := trans_vRank oα.succ.succ.succ _ hv1M X hX
    have hjX : app j X ∈ vRank (succ α) := by
      have h := (ej.toElemEmb.preserves hXM hv1M).mp hX
      rwa [hv1] at h
    exact ⟨X, hX, by rw [flatFst1_flatPair1 oα hX, flatSnd1_flatPair1 oα hjX]⟩
  · rintro ⟨X, hX, rfl⟩
    have hXM : X ∈ vRank (succ (succ (succ α))) := trans_vRank oα.succ.succ.succ _ hv1M X hX
    have hjX : app j X ∈ vRank (succ α) := by
      have h := (ej.toElemEmb.preserves hXM hv1M).mp hX
      rwa [hv1] at h
    exact ⟨flatPair1 X (app j X), (mem_repl (by definable)).mpr ⟨X, hX, rfl⟩,
      by rw [flatFst1_flatPair1 oα hX, flatSnd1_flatPair1 oα hjX]⟩

/-- **Theorem 2 (`vPlusThree_auto_fixes_top_ranks_and_restricts`)**:
For any uncountable limit ordinal `α` and `Elementary (vRank (succ (succ (succ α)))) j`:
automatically fixes top-3 ordinals and ranks, yields the internal elementary restriction tower
`j₂, j₁, j₀`, places `j₀ ∈ vRank (succ α)`, and codes `j₁` losslessly as `flatGraph1 α j ∈ vRank (succ (succ α))`. -/
theorem vPlusThree_auto_fixes_top_ranks_and_restricts {α j : V}
    (oα : Ord α) (hω : omega V ∈ α) (hlim : ∀ γ, γ ∈ α → succ γ ∈ α)
    (ej : Elementary (vRank (succ (succ (succ α)))) j) :
    app j (succ (succ α)) = succ (succ α) ∧
    app j (succ α) = succ α ∧
    app j α = α ∧
    app j (vRank (succ (succ α))) = vRank (succ (succ α)) ∧
    app j (vRank (succ α)) = vRank (succ α) ∧
    app j (vRank α) = vRank α ∧
    Elementary (vRank (succ (succ α))) (graph (vRank (succ (succ α))) (app j)) ∧
    Elementary (vRank (succ α)) (graph (vRank (succ α)) (app j)) ∧
    Elementary (vRank α) (graph (vRank α) (app j)) ∧
    graph (vRank α) (app j) ∈ vRank (succ α) ∧
    flatGraph1 α j ∈ vRank (succ (succ α)) ∧
    decodeFlatGraph1 α (flatGraph1 α j) = graph (vRank (succ α)) (app j) := by
  have o1 : Ord (succ α) := oα.succ
  have o2 : Ord (succ (succ α)) := o1.succ
  have o3 : Ord (succ (succ (succ α))) := o2.succ
  have hM : TransSet (vRank (succ (succ (succ α)))) := trans_vRank o3
  have hsα_in3 : succ α ∈ succ (succ (succ α)) :=
    mem_succ.mpr (.inl (self_mem_succ (succ α)))
  have hα_in3 : α ∈ succ (succ (succ α)) :=
    o3.mem_trans hsα_in3 (self_mem_succ α)
  have hj_ssα : app j (succ (succ α)) = succ (succ α) :=
    elem_vRank_succ_fixes_top_ord o2 ej
  have hj_sα : app j (succ α) = succ α :=
    elem_fixes_pred_of_fixes_succ hM ej o1 (ord_mem_vRank o3 (self_mem_succ (succ (succ α)))) hj_ssα
  have hj_α : app j α = α :=
    elem_fixes_pred_of_fixes_succ hM ej oα (ord_mem_vRank o3 hsα_in3) hj_sα
  have hvα_fix : app j (vRank α) = vRank α := by
    rw [elem_maps_vRank_of_limit o3 oα hα_in3 hlim ej, hj_α]
  have hv1_in3 : vRank (succ α) ∈ vRank (succ (succ (succ α))) :=
    vRank_mem_vRank o3 hsα_in3
  have hv2_in3 : vRank (succ (succ α)) ∈ vRank (succ (succ (succ α))) :=
    vRank_mem_vRank o3 (self_mem_succ (succ (succ α)))
  have hv1_fix : app j (vRank (succ α)) = vRank (succ α) := by
    have heq : vRank (succ α) = pow (vRank α) := vRank_succ oα
    rw [heq] at hv1_in3 ⊢
    have hp := elem_pow_eq_of_mem hM ej hv1_in3 (by rwa [hvα_fix])
    rwa [hvα_fix] at hp
  have hv2_fix : app j (vRank (succ (succ α))) = vRank (succ (succ α)) := by
    have heq : vRank (succ (succ α)) = pow (vRank (succ α)) := vRank_succ o1
    rw [heq] at hv2_in3 ⊢
    have hp := elem_pow_eq_of_mem hM ej hv2_in3 (by rwa [hv1_fix])
    rwa [hv1_fix] at hp
  have hv0_in3 : vRank α ∈ vRank (succ (succ (succ α))) := vRank_mem_vRank o3 hα_in3
  have ej2 : Elementary (vRank (succ (succ α))) (graph (vRank (succ (succ α))) (app j)) := by
    have h := elemEmb_restrict_to_mem hM ej hv2_in3; rwa [hv2_fix] at h
  have ej1 : Elementary (vRank (succ α)) (graph (vRank (succ α)) (app j)) := by
    have h := elemEmb_restrict_to_mem hM ej hv1_in3; rwa [hv1_fix] at h
  have ej0 : Elementary (vRank α) (graph (vRank α) (app j)) := by
    have h := elemEmb_restrict_to_mem hM ej hv0_in3; rwa [hvα_fix] at h
  have hj0_mem : graph (vRank α) (app j) ∈ vRank (succ α) := by
    rw [mem_vRank_succ_iff oα]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_graph (by definable)).mp hz
    have hjx : app j x ∈ vRank α := by
      have h := (ej.toElemEmb.preserves (hM _ hv0_in3 x hx) hv0_in3).mp hx
      rwa [hvα_fix] at h
    exact vRank_limit_op oα hω hlim hx hjx
  have hflat_mem : flatGraph1 α j ∈ vRank (succ (succ α)) :=
    flatGraph1_mem_vRank_succ2 oα hω hlim ej hv1_fix
  have hdec : decodeFlatGraph1 α (flatGraph1 α j) = graph (vRank (succ α)) (app j) :=
    decodeFlatGraph1_eq_graph oα ej hv1_fix
  exact ⟨hj_ssα, hj_sα, hj_α, hv2_fix, hv1_fix, hvα_fix, ej2, ej1, ej0, hj0_mem, hflat_mem, hdec⟩

/-! ## Section 3: Theorem 3 — Critical Tower & Internal Pushing -/

private theorem vPlusThree_oneExtendible_of_ord_moved {α j γ : V}
    (oα : Ord α) (hω : omega V ∈ α) (hlim : ∀ δ, δ ∈ α → succ δ ∈ α)
    (ej : Elementary (vRank (succ (succ (succ α)))) j)
    (hγα : γ ∈ α) (cγ : CriticalAt j γ) :
    OneExtendible γ ∧ ClosedRank γ ∧ Thin γ := by
  have o1 : Ord (succ α) := oα.succ
  have o2 : Ord (succ (succ α)) := o1.succ
  have o3 : Ord (succ (succ (succ α))) := o2.succ
  have hM : TransSet (vRank (succ (succ (succ α)))) := trans_vRank o3
  have hsα_in3 : succ α ∈ succ (succ (succ α)) := mem_succ.mpr (.inl (self_mem_succ (succ α)))
  have hα_in3 : α ∈ succ (succ (succ α)) := o3.mem_trans hsα_in3 (self_mem_succ α)
  have ⟨_, _, hj_α, _, _, _, _, _, _, _, _, _⟩ :=
    vPlusThree_auto_fixes_top_ranks_and_restricts oα hω hlim ej
  have oγ : Ord γ := cγ.1
  have hγM : γ ∈ vRank (succ (succ (succ α))) := ord_mem_vRank o3 (o3.mem_trans hα_in3 hγα)
  have hαM : α ∈ vRank (succ (succ (succ α))) := ord_mem_vRank o3 hα_in3
  have hjγ_ord : Ord (app j γ) := (ej.toElemEmb.ord_iff hM hM hγM).mp oγ
  have hjγ_α : app j γ ∈ α := by
    have h := (ej.toElemEmb.preserves hγM hαM).mp hγα
    rwa [hj_α] at h
  have h0inγ : (∅ : V) ∈ γ := by
    rcases oγ.trichotomy ord_empty with h | h | h
    · exact (not_mem_empty _ h).elim
    · have hj0 : app j ∅ = ∅ := elem_empty_fix hM ej (h ▸ hγM)
      exact (cγ.2.1 (h ▸ hj0)).elim
    · exact h
  have hγ_lim : ∀ δ, δ ∈ γ → succ δ ∈ γ := by
    intro δ hδ
    have hsub : succ δ ⊆ γ := fun z hz => by
      rcases mem_succ.mp hz with hlt | rfl
      · exact oγ.mem_trans hδ hlt
      · exact hδ
    rcases (oγ.mem hδ).succ.trichotomy oγ with hlt | heq | hgt
    · exact hlt
    · have hs := elem_succ_map hM ej (heq ▸ hγM)
      rw [cγ.2.2 δ hδ, heq] at hs
      exact (cγ.2.1 hs).elim
    · exact (mem_not_self γ (hsub γ hgt)).elim
  have hsγα : succ γ ∈ α := hlim γ hγα
  have hvγ_mem : vRank (succ γ) ∈ vRank (succ (succ (succ α))) :=
    vRank_mem_vRank o3 (o3.mem_trans hα_in3 hsγα)
  have hjvγ0 : app j (vRank γ) = vRank (app j γ) :=
    elem_maps_vRank_of_limit o3 oγ (o3.mem_trans hα_in3 hγα) hγ_lim ej
  have hjvγ_eq : app j (vRank (succ γ)) = vRank (succ (app j γ)) := by
    have hpow_in : pow (vRank γ) ∈ vRank (succ (succ (succ α))) := by rwa [← vRank_succ oγ]
    have hpowj_in : pow (vRank (app j γ)) ∈ vRank (succ (succ (succ α))) := by
      rw [← vRank_succ hjγ_ord]
      exact vRank_mem_vRank o3 (o3.mem_trans hα_in3 (hlim _ hjγ_α))
    rw [vRank_succ oγ, vRank_succ hjγ_ord]
    have hp := elem_pow_eq_of_mem hM ej hpow_in (by rwa [hjvγ0])
    rwa [hjvγ0] at hp
  have h1ext : OneExtendible γ := by
    refine ⟨oγ, app j γ, graph (vRank (succ γ)) (app j), hjγ_ord, ?_, ?_⟩
    · have h := elemEmb_restrict_to_mem hM ej hvγ_mem; rwa [hjvγ_eq] at h
    · refine ⟨oγ, ?_, ?_⟩
      · rw [app_graph (by definable) (ord_mem_vRank oγ.succ (self_mem_succ γ))]; exact cγ.2.1
      · intro x hx
        rw [app_graph (by definable) (ord_mem_vRank oγ.succ (mem_succ.mpr (.inl hx)))]
        exact cγ.2.2 x hx
  obtain ⟨_, H, p, oH, ep, cp⟩ := h1ext
  have hcγ : ClosedRank γ := (OneExtendible.props oγ oH ep cp).2.2.2.1
  exact ⟨⟨oγ, app j γ, graph (vRank (succ γ)) (app j), hjγ_ord,
    (by have h := elemEmb_restrict_to_mem hM ej hvγ_mem; rwa [hjvγ_eq] at h),
    ⟨oγ, by rw [app_graph (by definable) (ord_mem_vRank oγ.succ (self_mem_succ γ))]; exact cγ.2.1,
     fun x hx => by
       rw [app_graph (by definable) (ord_mem_vRank oγ.succ (mem_succ.mpr (.inl hx)))]
       exact cγ.2.2 x hx⟩⟩, hcγ, hcγ.thin⟩

/-- Helper: `iterOrdSeq j κ` is a function `omega V → α` when `app j` maps `α` into `α`. -/
private theorem iterOrdSeq_isFun_and_mem {α j κ : V} (oα : Ord α) (hω : omega V ∈ α)
    (hlim : ∀ γ, γ ∈ α → succ γ ∈ α)
    (hall : ∀ n, n ∈ omega V → app (iterOrdSeq j κ) n ∈ α) :
    IsFun (iterOrdSeq j κ) (omega V) α ∧
    iterOrdSeq j κ ∈ vRank (succ α) := by
  have hfun : IsFun (iterOrdSeq j κ) (omega V) α := by
    refine ⟨?_, hall⟩
    unfold iterOrdSeq omegaRec recGraph
    apply ext; intro z
    rw [mem_graph (by definable), mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by
      rw [app_graph (by definable) hx]
  have hmem : iterOrdSeq j κ ∈ vRank (succ α) := by
    rw [mem_vRank_succ_iff oα]
    intro z hz
    rw [hfun.1] at hz
    obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
    exact vRank_limit_op oα hω hlim (ord_mem_vRank oα (oα.mem_trans hω hn))
      (ord_mem_vRank oα (hall n hn))
  exact ⟨hfun, hmem⟩

/-- Helper: `app j (iterOrdSeq j κ)` maps `n ↦ app (iterOrdSeq j κ) (succ n)`. -/
private theorem elem_iterOrdSeq_op_next {α j κ n : V}
    (oα : Ord α) (hω : omega V ∈ α) (hlim : ∀ γ, γ ∈ α → succ γ ∈ α)
    (ej : Elementary (vRank (succ (succ (succ α)))) j)
    (hcκ : CriticalAt j κ) (hωκ : omega V ∈ κ)
    (hall : ∀ k, k ∈ omega V → app (iterOrdSeq j κ) k ∈ α)
    (hn : n ∈ omega V) :
    op n (app (iterOrdSeq j κ) (succ n)) ∈ app j (iterOrdSeq j κ) := by
  have o3 : Ord (succ (succ (succ α))) := oα.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ α)))) := trans_vRank o3
  have hsα_in3 : succ α ∈ succ (succ (succ α)) := mem_succ.mpr (.inl (self_mem_succ (succ α)))
  have hα_in3 : α ∈ succ (succ (succ α)) := o3.mem_trans hsα_in3 (self_mem_succ α)
  obtain ⟨hcs_fun, hcs_v1⟩ := iterOrdSeq_isFun_and_mem oα hω hlim hall
  have hcs_mem : iterOrdSeq j κ ∈ vRank (succ (succ (succ α))) :=
    hM _ (vRank_mem_vRank o3 hsα_in3) _ hcs_v1
  have hmem_op : op n (app (iterOrdSeq j κ) n) ∈ iterOrdSeq j κ :=
    hcs_fun.op_mem.mpr ⟨hn, rfl⟩
  have hopM : op n (app (iterOrdSeq j κ) n) ∈ vRank (succ (succ (succ α))) :=
    hM _ hcs_mem _ hmem_op
  have hpop : op (app j n) (app j (app (iterOrdSeq j κ) n)) ∈ app j (iterOrdSeq j κ) := by
    rw [← ej.toElemEmb.op_map hM hM hopM]
    exact (ej.toElemEmb.preserves hopM hcs_mem).mp hmem_op
  have hjn : app j n = n := hcκ.2.2 n (hcκ.1.mem_trans hωκ hn)
  have dt : T₁ (app j) := by definable
  have hjv : app j (app (iterOrdSeq j κ) n) = app (iterOrdSeq j κ) (succ n) :=
    (omegaRec_succ dt hn).symm
  rwa [hjn, hjv] at hpop

/-- **Theorem 3 (`vPlusThree_internal_laver_orbit_and_crit_tower`)**:
For any nontrivial `Elementary (vRank (succ (succ (succ α)))) j` (`ω ∈ α`, limit `α`):
1. The unique critical point `κ` satisfies `κ ∈ α`, `OneExtendible κ`, `ClosedRank κ`, `Thin κ`.
2. `critSeq := iterOrdSeq j κ` is strictly increasing in `α` with supremum `λ := iterOrdSup j κ`.
3. `Ord λ`, `λ ⊆ α`, `omega V ∈ λ`, `∀ ξ ∈ λ, succ ξ ∈ λ`, and `app j λ = λ`. -/
theorem vPlusThree_internal_laver_orbit_and_crit_tower {α j : V}
    (oα : Ord α) (hω : omega V ∈ α) (hlim : ∀ γ, γ ∈ α → succ γ ∈ α)
    (ej : Elementary (vRank (succ (succ (succ α)))) j)
    (hnt : ∃ x, x ∈ vRank (succ (succ (succ α))) ∧ app j x ≠ x) :
    ∃ κ, κ ∈ α ∧ CriticalAt j κ ∧ OneExtendible κ ∧ ClosedRank κ ∧ Thin κ ∧
      let critSeq := iterOrdSeq j κ
      let lam := iterOrdSup j κ
      (∀ n, n ∈ omega V → Ord (app critSeq n) ∧ app critSeq n ∈ app critSeq (succ n) ∧
        app critSeq n ∈ lam ∧ app critSeq n ∈ α) ∧
      Ord lam ∧ lam ⊆ α ∧ omega V ∈ lam ∧
      (∀ ξ, ξ ∈ lam → succ ξ ∈ lam) ∧
      app j lam = lam := by
  have o1 : Ord (succ α) := oα.succ
  have o2 : Ord (succ (succ α)) := o1.succ
  have o3 : Ord (succ (succ (succ α))) := o2.succ
  have hM : TransSet (vRank (succ (succ (succ α)))) := trans_vRank o3
  have hsα_in3 : succ α ∈ succ (succ (succ α)) := mem_succ.mpr (.inl (self_mem_succ (succ α)))
  have hα_in3 : α ∈ succ (succ (succ α)) := o3.mem_trans hsα_in3 (self_mem_succ α)
  obtain ⟨hj_ssα, hj_sα, hj_α, _, _, _, _, _, _, _, _, _⟩ :=
    vPlusThree_auto_fixes_top_ranks_and_restricts oα hω hlim ej
  obtain ⟨κ, hκ3, cκ, _⟩ := nontrivial_elementary_vRank_exists_criticalAt o3 ej hnt
  have hκα : κ ∈ α := by
    rcases mem_succ.mp hκ3 with hκ2 | rfl
    · rcases mem_succ.mp hκ2 with hκ1 | rfl
      · rcases mem_succ.mp hκ1 with hlt | rfl
        · exact hlt
        · exact (cκ.2.1 hj_α).elim
      · exact (cκ.2.1 hj_sα).elim
    · exact (cκ.2.1 hj_ssα).elim
  obtain ⟨h1ext, hcκ, hthκ⟩ := vPlusThree_oneExtendible_of_ord_moved oα hω hlim ej hκα cκ
  have oκ : Ord κ := cκ.1
  have hκM : κ ∈ vRank (succ (succ (succ α))) := ord_mem_vRank o3 (o3.mem_trans hα_in3 hκα)
  have hαM : α ∈ vRank (succ (succ (succ α))) := ord_mem_vRank o3 hα_in3
  have hjκ_ord : Ord (app j κ) := (ej.toElemEmb.ord_iff hM hM hκM).mp oκ
  let critSeq := iterOrdSeq j κ
  let lam := iterOrdSup j κ
  have dt : T₁ (app j) := by definable
  have hall_ord_α : ∀ n, n ∈ omega V → Ord (app critSeq n) ∧ app critSeq n ∈ α := by
    refine omega_induction (fun n => Ord (app critSeq n) ∧ app critSeq n ∈ α) (by definable) ?_ ?_
    · change Ord (app (omegaRec κ (app j)) ∅) ∧ app (omegaRec κ (app j)) ∅ ∈ α
      rw [omegaRec_zero dt]; exact ⟨oκ, hκα⟩
    · intro n hn ⟨on, hnα⟩
      change Ord (app (omegaRec κ (app j)) (succ n)) ∧ app (omegaRec κ (app j)) (succ n) ∈ α
      rw [omegaRec_succ dt hn]
      have hnM : app critSeq n ∈ vRank (succ (succ (succ α))) :=
        ord_mem_vRank o3 (o3.mem_trans hα_in3 hnα)
      refine ⟨(ej.toElemEmb.ord_iff hM hM hnM).mp on, ?_⟩
      have h := (ej.toElemEmb.preserves hnM hαM).mp hnα
      rwa [hj_α] at h
  have hstrict : ∀ n, n ∈ omega V → app critSeq n ∈ app critSeq (succ n) := by
    refine omega_induction (fun n => app critSeq n ∈ app critSeq (succ n)) (by definable) ?_ ?_
    · change app (omegaRec κ (app j)) ∅ ∈ app (omegaRec κ (app j)) (succ ∅)
      rw [omegaRec_succ dt empty_mem_omega, omegaRec_zero dt]
      have hκ_sub : κ ⊆ app j κ := fun x hx => by
        have h := (ej.toElemEmb.preserves (hM _ hκM x hx) hκM).mp hx
        rwa [cκ.2.2 x hx] at h
      exact oκ.mem_of_subset_ne hjκ_ord hκ_sub (Ne.symm cκ.2.1)
    · intro n hn ihn
      have h1 : app critSeq (succ n) = app j (app critSeq n) := omegaRec_succ dt hn
      have h2 : app critSeq (succ (succ n)) = app j (app critSeq (succ n)) :=
        omegaRec_succ dt (succ_mem_omega hn)
      have hnM : app critSeq n ∈ vRank (succ (succ (succ α))) :=
        ord_mem_vRank o3 (o3.mem_trans hα_in3 (hall_ord_α n hn).2)
      have hsnM : app critSeq (succ n) ∈ vRank (succ (succ (succ α))) :=
        ord_mem_vRank o3 (o3.mem_trans hα_in3 (hall_ord_α _ (succ_mem_omega hn)).2)
      rw [h2]
      have hp := (ej.toElemEmb.preserves hnM hsnM).mp ihn
      rwa [← h1] at hp
  have hmem_lam : ∀ n, n ∈ omega V → app critSeq n ∈ lam := by
    intro n hn
    apply mem_un.mpr
    refine ⟨app critSeq (succ n), ?_, hstrict n hn⟩
    exact (mem_repl (by definable)).mpr ⟨succ n, succ_mem_omega hn, rfl⟩
  have hlam_sub_α : lam ⊆ α := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
    exact oα.mem_trans (hall_ord_α n hn).2 hxy
  have hlam_ord : Ord lam := by
    refine ⟨?_, ?_⟩
    · intro x hx z hz
      obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
      exact mem_un.mpr ⟨app critSeq n, hy, (hall_ord_α n hn).1.mem_trans hxy hz⟩
    · intro x hx z hz
      obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
      have ox : Ord x := (hall_ord_α n hn).1.mem hxy
      exact ox.1 z hz
  have hω_in_lam : omega V ∈ lam :=
    hlam_ord.mem_trans (hmem_lam ∅ empty_mem_omega) (by
      have heq : app critSeq ∅ = κ := omegaRec_zero dt
      rw [heq]; exact hcκ.omega_mem)
  have hlam_lim : ∀ ξ, ξ ∈ lam → succ ξ ∈ lam := by
    intro ξ hξ
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hξ
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
    have on : Ord (app critSeq n) := (hall_ord_α n hn).1
    have hsn : Ord (app critSeq (succ n)) := (hall_ord_α _ (succ_mem_omega hn)).1
    have hs_in_sn : succ ξ ∈ app critSeq (succ n) := by
      have h1 : succ ξ ⊆ app critSeq n := fun z hz => by
        rcases mem_succ.mp hz with h | rfl
        · exact on.mem_trans hxy h
        · exact hxy
      have h2 : succ ξ ⊆ app critSeq (succ n) :=
        fun z hz => hsn.mem_trans (hstrict n hn) (h1 z hz)
      have hne : succ ξ ≠ app critSeq (succ n) := fun he => by
        have hmem_s : app critSeq n ∈ succ ξ := by rw [he]; exact hstrict n hn
        exact mem_not_self (app critSeq n) (h1 _ hmem_s)
      exact (on.mem hxy).succ.mem_of_subset_ne hsn h2 hne
    exact hlam_ord.mem_trans (hmem_lam (succ n) (succ_mem_omega hn)) hs_in_sn
  have hω_fix : app j (omega V) = omega V := cκ.2.2 (omega V) hcκ.omega_mem
  obtain ⟨hcs_fun, hcs_v1⟩ :=
    iterOrdSeq_isFun_and_mem oα hω hlim (fun n hn => (hall_ord_α n hn).2)
  have hcs_mem : critSeq ∈ vRank (succ (succ (succ α))) :=
    hM _ (vRank_mem_vRank o3 hsα_in3) _ hcs_v1
  have hlam_fix : app j lam = lam := by
    have hlamM : lam ∈ vRank (succ (succ (succ α))) := by
      rcases hlam_ord.trichotomy oα with h | h | h
      · exact ord_mem_vRank o3 (o3.mem_trans hα_in3 h)
      · rw [h]; exact hαM
      · exact (mem_not_self α (hlam_sub_α α h)).elim
    have hωM : omega V ∈ vRank (succ (succ (succ α))) := ord_mem_vRank o3 (o3.mem_trans hα_in3 hω)
    have hdef : ∀ z, z ∈ vRank (succ (succ (succ α))) →
        (z ∈ lam ↔ ∃ n, n ∈ omega V ∧ ∃ y, y ∈ vRank (succ (succ (succ α))) ∧ op n y ∈ critSeq ∧ z ∈ y) := by
      intro z _
      constructor
      · intro hz
        obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
        obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
        exact ⟨n, hn, app critSeq n, ord_mem_vRank o3 (o3.mem_trans hα_in3 (hall_ord_α n hn).2),
          hcs_fun.op_mem.mpr ⟨hn, rfl⟩, hzy⟩
      · rintro ⟨n, hn, y, _, ho, hzy⟩
        have hy_eq : y = app critSeq n := by
          have ho' : op n y ∈ graph (omega V) (app critSeq) := by rwa [← hcs_fun.1]
          obtain ⟨k, _, heq⟩ := (mem_graph (by definable)).mp ho'
          obtain ⟨h1, h2⟩ := op_inj heq
          rw [← h1] at h2; exact h2
        rw [hy_eq] at hzy
        exact hlam_ord.mem_trans (hmem_lam n hn) hzy
    let P : V → V → V → V → Prop := fun M ω' f' L' =>
      (∀ n, n ∈ ω' → ∀ y₁, y₁ ∈ M → ∀ y₂, y₂ ∈ M → op n y₁ ∈ f' → op n y₂ ∈ f' → y₁ = y₂) ∧
      (∀ z, z ∈ M → (z ∈ L' ↔ ∃ n, n ∈ ω' ∧ ∃ y, y ∈ M ∧ op n y ∈ f' ∧ z ∈ y))
    have hP : UP (TransSet (V := V)) (Ctx.nil V).more.more.more
        (fun M ((((), ω'), f'), L') => P M ω' f' L') := by
      have hC : ∀ M : V, TransSet M → TransSet M := fun _ h => h
      have dω' : UT (TransSet (V := V)) (Ctx.nil V).more.more.more (fun _ i => i.1.1.2) := UT.last.old.old
      have df' : UT (TransSet (V := V)) (Ctx.nil V).more.more.more (fun _ i => i.1.2) := UT.last.old
      have dL' : UT (TransSet (V := V)) (Ctx.nil V).more.more.more (fun _ i => i.2) := UT.last
      have memOp : ∀ {Γ : Ctx V} {x y f : V → Γ.I → V},
          UT (TransSet (V := V)) Γ x → UT (TransSet (V := V)) Γ y → UT (TransSet (V := V)) Γ f →
          UP (TransSet (V := V)) Γ (fun M i => op (x M i) (y M i) ∈ f M i) := by
        intro Γ x y f dx dy df'
        exact .congr (.ex (p := fun M i u => u ∈ f M i ∧ u = op (x M i) (y M i))
          (.and (.mem .last df'.old) (UP.isOp hC dx.old dy.old .last)))
          (fun M hM i hi => by
            constructor
            · rintro ⟨u, _, huf, rfl⟩; exact huf
            · intro hop; exact ⟨op (x M i) (y M i), hM _ (df'.inM hM hi) _ hop, hop, rfl⟩)
      refine .and ?_ ?_
      · exact UP.ball hC dω' (.all (.all (.imp (memOp UT.last.old.old UT.last.old df'.old.old.old)
          (.imp (memOp UT.last.old.old .last df'.old.old.old) (.eq UT.last.old .last)))))
      · exact .all (.iff (.mem .last dL'.old)
          (UP.bex hC dω'.old (.ex (.and
            (memOp UT.last.old .last df'.old.old.old)
            (.mem UT.last.old.old .last)))))
    have hpM : P (vRank (succ (succ (succ α)))) (omega V) critSeq lam := by
      refine ⟨fun n _ y₁ _ y₂ _ h1 h2 => ?_, hdef⟩
      have hf1 : y₁ = app critSeq n := by
        have h1' : op n y₁ ∈ graph (omega V) (app critSeq) := by rwa [← hcs_fun.1]
        obtain ⟨k, _, heq⟩ := (mem_graph (by definable)).mp h1'
        obtain ⟨ha, hb⟩ := op_inj heq; rw [← ha] at hb; exact hb
      have hf2 : y₂ = app critSeq n := by
        have h2' : op n y₂ ∈ graph (omega V) (app critSeq) := by rwa [← hcs_fun.1]
        obtain ⟨k, _, heq⟩ := (mem_graph (by definable)).mp h2'
        obtain ⟨ha, hb⟩ := op_inj heq; rw [← ha] at hb; exact hb
      rw [hf1, hf2]
    have hjpM := (elemEmb_pres_up3 hM hM ej.toElemEmb hP hωM hcs_mem hlamM).mp hpM
    rw [hω_fix] at hjpM
    apply ext; intro z
    constructor
    · intro hzj
      have hzM : z ∈ vRank (succ (succ (succ α))) := hM _ (ej.1.app hlamM) z hzj
      obtain ⟨n, hn, y, hyM, ho, hzy⟩ := (hjpM.2 z hzM).mp hzj
      have hsnM : app critSeq (succ n) ∈ vRank (succ (succ (succ α))) :=
        ord_mem_vRank o3 (o3.mem_trans hα_in3 (hall_ord_α _ (succ_mem_omega hn)).2)
      have ho_next := elem_iterOrdSeq_op_next oα hω hlim ej cκ hcκ.omega_mem
        (fun k hk => (hall_ord_α k hk).2) hn
      have hy_eq : y = app critSeq (succ n) := hjpM.1 n hn y hyM _ hsnM ho ho_next
      rw [hy_eq] at hzy
      exact hlam_ord.mem_trans (hmem_lam (succ n) (succ_mem_omega hn)) hzy
    · intro hz
      have hzM : z ∈ vRank (succ (succ (succ α))) := hM _ hlamM z hz
      obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
      have hsnM : app critSeq (succ n) ∈ vRank (succ (succ (succ α))) :=
        ord_mem_vRank o3 (o3.mem_trans hα_in3 (hall_ord_α _ (succ_mem_omega hn)).2)
      have ho_next := elem_iterOrdSeq_op_next oα hω hlim ej cκ hcκ.omega_mem
        (fun k hk => (hall_ord_α k hk).2) hn
      have hlt : z ∈ app critSeq (succ n) :=
        (hall_ord_α _ (succ_mem_omega hn)).1.mem_trans (hstrict n hn) hzy
      exact (hjpM.2 z hzM).mpr ⟨n, hn, app critSeq (succ n), hsnM, ho_next, hlt⟩
  refine ⟨κ, hκα, cκ, h1ext, hcκ, hthκ, fun n hn => ?_, hlam_ord, hlam_sub_α, hω_in_lam, hlam_lim, hlam_fix⟩
  exact ⟨(hall_ord_α n hn).1, hstrict n hn, hmem_lam n hn, (hall_ord_α n hn).2⟩

/-! ## Section 4: Theorem 4 — Every `κ_n` Is 1-Extendible & Unconditional Choiceless `ClosedRank λ` / `Thin λ` -/

/-- Helper: `op x y ∈ vRank (succ (succ (succ lam)))` when `x, y ∈ vRank lam` and `lam` is limit `> ω`. -/
private theorem op_mem_vRank_succ3 {lam x y : V} (olam : Ord lam) (hω : omega V ∈ lam)
    (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (hx : x ∈ vRank lam) (hy : y ∈ vRank lam) :
    op x y ∈ vRank (succ (succ (succ lam))) := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hlam3 : lam ∈ succ (succ (succ lam)) :=
    o3.mem_trans (mem_succ.mpr (.inl (self_mem_succ (succ lam)))) (self_mem_succ lam)
  exact trans_vRank o3 _ (vRank_mem_vRank o3 hlam3) _ (vRank_limit_op olam hω hlim hx hy)

/-- Helper: `app j (vRank (succ η)) = vRank (succ (app j η))` for a limit ordinal `η ∈ lam`. -/
private theorem elem_maps_vRank_succ_of_limit {lam j η : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (hηl : η ∈ lam) (hη_lim : ∀ δ, δ ∈ η → succ δ ∈ η) :
    app j (vRank (succ η)) = vRank (succ (app j η)) := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hslam_in3 : succ lam ∈ succ (succ (succ lam)) := mem_succ.mpr (.inl (self_mem_succ (succ lam)))
  have hlam_in3 : lam ∈ succ (succ (succ lam)) := o3.mem_trans hslam_in3 (self_mem_succ lam)
  have ⟨_, _, hj_lam, _, _, _, _, _, _, _, _, _⟩ :=
    vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej
  have oη : Ord η := olam.mem hηl
  have hηM : η ∈ vRank (succ (succ (succ lam))) := ord_mem_vRank o3 (o3.mem_trans hlam_in3 hηl)
  have hjη_ord : Ord (app j η) := (ej.toElemEmb.ord_iff hM hM hηM).mp oη
  have hjη_lam : app j η ∈ lam := by
    have h := (ej.toElemEmb.preserves hηM (ord_mem_vRank o3 hlam_in3)).mp hηl
    rwa [hj_lam] at h
  have h0 := elem_maps_vRank_of_limit o3 oη (o3.mem_trans hlam_in3 hηl) hη_lim ej
  rw [vRank_succ oη, vRank_succ hjη_ord]
  have hpow_in : pow (vRank η) ∈ vRank (succ (succ (succ lam))) := by
    rw [← vRank_succ oη]; exact vRank_mem_vRank o3 (o3.mem_trans hlam_in3 (hlim η hηl))
  have hpowj_in : pow (vRank (app j η)) ∈ vRank (succ (succ (succ lam))) := by
    rw [← vRank_succ hjη_ord]; exact vRank_mem_vRank o3 (o3.mem_trans hlam_in3 (hlim _ hjη_lam))
  have h := elem_pow_eq_of_mem hM ej hpow_in (by rwa [h0])
  rwa [h0] at h

/-- First-order step for pushing `(IsFun, CriticalAt, p ∈ vRank lam)` forward along `j : V_{λ+3} ≺ V_{λ+3}`. -/
private theorem push_isFun_crit_step {lam j κ₀ κ₁ p : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (hκ₀l : κ₀ ∈ lam) (hκ₁l : κ₁ ∈ lam)
    (hκ₀_lim : ∀ δ, δ ∈ κ₀ → succ δ ∈ κ₀) (hκ₁_lim : ∀ δ, δ ∈ κ₁ → succ δ ∈ κ₁)
    (hfun : IsFun p (vRank (succ κ₀)) (vRank (succ κ₁)))
    (cp : CriticalAt p κ₀) :
    IsFun (app j p) (vRank (succ (app j κ₀))) (vRank (succ (app j κ₁))) ∧
    CriticalAt (app j p) (app j κ₀) ∧
    app j p ∈ vRank lam := by
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hslam_in3 : succ lam ∈ succ (succ (succ lam)) := mem_succ.mpr (.inl (self_mem_succ (succ lam)))
  have hlam_in3 : lam ∈ succ (succ (succ lam)) := o3.mem_trans hslam_in3 (self_mem_succ lam)
  have ⟨_, _, _, _, _, hj_vlam, _, _, _, _, _, _⟩ :=
    vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej
  have o0 : Ord κ₀ := olam.mem hκ₀l
  have hcl := vRank_limit_closed olam hω hlim
  have hV0_in : vRank (succ κ₀) ∈ vRank lam := vRank_mem_vRank olam (hlim κ₀ hκ₀l)
  have hV1_in : vRank (succ κ₁) ∈ vRank lam := vRank_mem_vRank olam (hlim κ₁ hκ₁l)
  have hp_in_vlam : p ∈ vRank lam := by
    have hsub : p ⊆ pow (pow (bin (vRank (succ κ₀)) (vRank (succ κ₁)))) := by
      intro z hz
      have hz' : z ∈ graph (vRank (succ κ₀)) (app p) := by rwa [← hfun.1]
      obtain ⟨x, hx, rfl⟩ := (mem_graph (by definable)).mp hz'
      exact op_mem_pow (mem_bin.mpr (.inl hx)) (mem_bin.mpr (.inr (hfun.app hx)))
    exact hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 (vRank_limit_bin olam hω hlim hV0_in hV1_in))) hsub
  have hvlamM : vRank lam ∈ vRank (succ (succ (succ lam))) := vRank_mem_vRank o3 hlam_in3
  have hpM : p ∈ vRank (succ (succ (succ lam))) := hM _ hvlamM _ hp_in_vlam
  have hjp_in_vlam : app j p ∈ vRank lam := by
    have h := (ej.toElemEmb.preserves hpM hvlamM).mp hp_in_vlam
    rwa [hj_vlam] at h
  have hV0M : vRank (succ κ₀) ∈ vRank (succ (succ (succ lam))) := hM _ hvlamM _ hV0_in
  have hV1M : vRank (succ κ₁) ∈ vRank (succ (succ (succ lam))) := hM _ hvlamM _ hV1_in
  have hκ₀M : κ₀ ∈ vRank (succ (succ (succ lam))) := ord_mem_vRank o3 (o3.mem_trans hlam_in3 hκ₀l)
  have hjκ₀_ord : Ord (app j κ₀) := (ej.toElemEmb.ord_iff hM hM hκ₀M).mp o0
  have hjV0_eq : app j (vRank (succ κ₀)) = vRank (succ (app j κ₀)) :=
    elem_maps_vRank_succ_of_limit olam hω hlim ej hκ₀l hκ₀_lim
  have hjV1_eq : app j (vRank (succ κ₁)) = vRank (succ (app j κ₁)) :=
    elem_maps_vRank_succ_of_limit olam hω hlim ej hκ₁l hκ₁_lim
  have hC : ∀ M : V, TransSet M → TransSet M := fun _ h => h
  have hfun_jp : IsFun (app j p) (vRank (succ (app j κ₀))) (vRank (succ (app j κ₁))) := by
    have hP : UP (TransSet (V := V)) (Ctx.nil V).more.more.more
        (fun _ ((((), a), b), c) => IsFun a b c) :=
      UP.isFun hC UT.last.old.old UT.last.old UT.last
    have := (elemEmb_pres_up3 hM hM ej.toElemEmb hP hpM hV0M hV1M).mp hfun
    rwa [hjV0_eq, hjV1_eq] at this
  have hjp_crit : CriticalAt (app j p) (app j κ₀) := by
    refine ⟨hjκ₀_ord, ?_, ?_⟩
    · have hne_op : ¬ op κ₀ κ₀ ∈ p := fun ho =>
        cp.2.1 (by
          have ho' : op κ₀ κ₀ ∈ graph (vRank (succ κ₀)) (app p) := by rwa [← hfun.1]
          obtain ⟨k, _, heq⟩ := (mem_graph (by definable)).mp ho'
          obtain ⟨ha, hb⟩ := op_inj heq; rw [← ha] at hb; exact hb.symm)
      intro heq
      have hop_in : op (app j κ₀) (app j κ₀) ∈ app j p :=
        hfun_jp.op_mem.mpr ⟨ord_mem_vRank hjκ₀_ord.succ (self_mem_succ (app j κ₀)), heq.symm⟩
      have hop_κ₀ : op κ₀ κ₀ ∈ vRank (succ (succ (succ lam))) :=
        op_mem_vRank_succ3 olam hω hlim (ord_mem_vRank olam hκ₀l) (ord_mem_vRank olam hκ₀l)
      have hmem_back := (ej.toElemEmb.preserves hop_κ₀ hpM).mpr (by
        rw [ej.toElemEmb.op_map hM hM hop_κ₀]
        exact hop_in)
      exact hne_op hmem_back
    · intro x hx
      let Q : V → V → V → V → Prop := fun M c' q' _ =>
        ∀ y, y ∈ c' → ∃ u, u ∈ M ∧ u = op y y ∧ u ∈ q'
      have hQ : UP (TransSet (V := V)) (Ctx.nil V).more.more.more
          (fun M ((((), c'), q'), d) => Q M c' q' d) :=
        UP.ball hC UT.last.old.old (.ex (.and
          (UP.isOp hC UT.last.old UT.last.old .last)
          (.mem .last UT.last.old.old.old)))
      have hqM : Q (vRank (succ (succ (succ lam)))) κ₀ p κ₀ := fun y hy => by
        have hyV : y ∈ vRank (succ κ₀) := ord_mem_vRank o0.succ (mem_succ.mpr (.inl hy))
        have ho : op y y ∈ p := hfun.op_mem.mpr ⟨hyV, (cp.2.2 y hy).symm⟩
        exact ⟨op y y, hM _ hpM _ ho, rfl, ho⟩
      have hjqM := (elemEmb_pres_up3 hM hM ej.toElemEmb hQ hκ₀M hpM hκ₀M).mp hqM
      obtain ⟨u, _, rfl, hu⟩ := hjqM x hx
      have hu' : op x x ∈ graph (vRank (succ (app j κ₀))) (app (app j p)) := by rwa [← hfun_jp.1]
      obtain ⟨k, _, heq⟩ := (mem_graph (by definable)).mp hu'
      obtain ⟨ha, hb⟩ := op_inj heq; rw [← ha] at hb; exact hb.symm
  exact ⟨hfun_jp, hjp_crit, hjp_in_vlam⟩

/-- Relativized `Formula.sat` as a `UP TransSet` predicate! -/
private theorem UP.relSat {Γ : Ctx V} :
    ∀ {α : Type} (φ : Formula α) (N : V → Γ.I → V) (w : α → V → Γ.I → V),
      UT (TransSet (V := V)) Γ N →
      (∀ a, UT (TransSet (V := V)) Γ (w a)) →
      UP (TransSet (V := V)) Γ (fun M i => φ.sat (N M i) (fun a => w a M i))
  | _, .mem a b, _, _, _, hw => .mem (hw a) (hw b)
  | _, .eq a b, _, _, _, hw => .eq (hw a) (hw b)
  | _, .neg a, N, w, hN, hw => .neg (UP.relSat a N w hN hw)
  | _, .and a b, N, w, hN, hw => .and (UP.relSat a N w hN hw) (UP.relSat b N w hN hw)
  | _, .all a, N, w, hN, hw => by
    have hC : ∀ M : V, TransSet M → TransSet M := fun _ h => h
    refine UP.ball hC hN (UP.relSat (Γ := Γ.more) a (fun M i => N M i.1)
      (fun o M i => match o with | none => i.2 | some x => w x M i.1)
      hN.old (fun o => match o with | none => UT.last | some x => (hw x).old))

/-- `ForallVarsBounded` as a `UP TransSet` predicate! -/
private theorem UP.forallVarsBounded_tr :
    ∀ (k : Nat) {α : Type} (φ : Formula (AddVars k α))
      {Γ : Ctx V} {M₀ N₀ p : V → Γ.I → V}
      {vL vR : α → V → Γ.I → V},
      UT (TransSet (V := V)) Γ M₀ → UT (TransSet (V := V)) Γ N₀ → UT (TransSet (V := V)) Γ p →
      (∀ a, UT (TransSet (V := V)) Γ (vL a)) → (∀ a, UT (TransSet (V := V)) Γ (vR a)) →
      UP (TransSet (V := V)) Γ (fun M i =>
        ForallVarsBounded k (M₀ M i) (N₀ M i) (p M i)
          (fun a => vL a M i) (fun a => vR a M i)
          (fun uL uR => φ.sat (M₀ M i) uL ↔ φ.sat (N₀ M i) uR))
  | 0, _, φ, _, _, _, _, _, _, hM₀, hN₀, _, hvL, hvR =>
    .iff (UP.relSat φ _ _ hM₀ hvL) (UP.relSat φ _ _ hN₀ hvR)
  | k + 1, _, φ, _, M₀, N₀, p, vL, vR, hM₀, hN₀, hp, hvL, hvR => by
    have hC : ∀ M : V, TransSet M → TransSet M := fun _ h => h
    have memOp : ∀ {Δ : Ctx V} {x y f : V → Δ.I → V},
        UT (TransSet (V := V)) Δ x → UT (TransSet (V := V)) Δ y → UT (TransSet (V := V)) Δ f →
        UP (TransSet (V := V)) Δ (fun M i => op (x M i) (y M i) ∈ f M i) := by
      intro Δ x y f dx dy df'
      exact .congr (.ex (p := fun M i u => u ∈ f M i ∧ u = op (x M i) (y M i))
        (.and (.mem .last df'.old) (UP.isOp hC dx.old dy.old .last)))
        (fun M hM i hi => by
          constructor
          · rintro ⟨u, _, huf, rfl⟩; exact huf
          · intro hop; exact ⟨op (x M i) (y M i), hM _ (df'.inM hM hi) _ hop, hop, rfl⟩)
    exact UP.ball hC hM₀ (UP.ball hC hN₀.old
      (.imp (memOp UT.last.old UT.last hp.old.old)
        (UP.forallVarsBounded_tr k φ hM₀.old.old hN₀.old.old hp.old.old
          (fun o => match o with | none => UT.last.old | some a => (hvL a).old.old)
          (fun o => match o with | none => UT.last | some a => (hvR a).old.old))))

/-- Relativized `PreservesFormula` transfer under any `Elementary M j` (`TransSet M`). -/
private theorem elemEmb_pres_preservesFormula {M j M₀ N₀ p : V}
    (hM : TransSet M) (ej : Elementary M j)
    (hM₀ : M₀ ∈ M) (hN₀ : N₀ ∈ M) (hp : p ∈ M)
    (k : Nat) (φ : Formula (AddVars k Empty))
    (h : PreservesFormula k φ M₀ N₀ p) :
    PreservesFormula k φ (app j M₀) (app j N₀) (app j p) := by
  have hP : UP (TransSet (V := V)) (Ctx.nil V).more.more.more
      (fun _ ((((), x), y), z) => PreservesFormula k φ x y z) := by
    have h0 := UP.forallVarsBounded_tr k φ (Γ := (Ctx.nil V).more.more.more)
      (vL := fun a _ _ => Empty.elim a) (vR := fun a _ _ => Empty.elim a)
      UT.last.old.old UT.last.old UT.last
      (fun a => Empty.elim a) (fun a => Empty.elim a)
    exact h0.congr (fun _ _ ⟨⟨⟨⟨⟩, _⟩, _⟩, _⟩ _ => Iff.rfl)
  exact (elemEmb_pres_up3 hM hM ej.toElemEmb hP hM₀ hN₀ hp).mp h

/-- **Theorem 4 (`vLambdaPlusThree_all_crit_oneExtendible_and_closedRank_lambda`)**:
For ANY nontrivial `Elementary (vRank (succ (succ (succ lam)))) j` whose critical supremum equals
`lam` (`lam = iterOrdSup j κ`):
1. Every `κ_n := app (iterOrdSeq j κ) n` (`n ∈ ω^V`) satisfies **`OneExtendible κ_n`**,
   **`ClosedRank κ_n`**, and **`Thin κ_n`**!
2. Choiceless cofinal pullback yields **`ClosedRank lam`**, **`Thin lam`**, and
   **`WFOn (KW lam lam) (KRel lam lam)`** unconditionally in pure `ZF`! -/
theorem vLambdaPlusThree_all_crit_oneExtendible_and_closedRank_lambda {lam j : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ γ, γ ∈ lam → succ γ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (hnt : ∃ x, x ∈ vRank (succ (succ (succ lam))) ∧ app j x ≠ x)
    (hsup : ∀ κ, CriticalAt j κ → iterOrdSup j κ = lam) :
    ∃ κ, κ ∈ lam ∧ CriticalAt j κ ∧
      let critSeq := iterOrdSeq j κ
      (∀ n, n ∈ omega V → OneExtendible (app critSeq n) ∧ ClosedRank (app critSeq n) ∧
        Thin (app critSeq n)) ∧
      ClosedRank lam ∧ Thin lam ∧ WFOn (KW lam lam) (KRel lam lam) := by
  obtain ⟨κ, hκl, cκ, _, hc_0, _, hseq, _, _, _, _, _⟩ :=
    vPlusThree_internal_laver_orbit_and_crit_tower olam hω hlim ej hnt
  let critSeq := iterOrdSeq j κ
  have hsup_eq : iterOrdSup j κ = lam := hsup κ cκ
  have dt : T₁ (app j) := by definable
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hslam_in3 : succ lam ∈ succ (succ (succ lam)) := mem_succ.mpr (.inl (self_mem_succ (succ lam)))
  have hlam_in3 : lam ∈ succ (succ (succ lam)) := o3.mem_trans hslam_in3 (self_mem_succ lam)
  let p₀ := graph (vRank (succ κ)) (app j)
  have h0_eq : app critSeq ∅ = κ := omegaRec_zero dt
  have h1_eq : app critSeq (succ ∅) = app j κ := by
    show app (omegaRec κ (app j)) (succ ∅) = app j κ
    rw [omegaRec_succ dt empty_mem_omega]; exact congrArg (app j) h0_eq
  have hv1_0 : app j (vRank (succ κ)) = vRank (succ (app j κ)) :=
    elem_maps_vRank_succ_of_limit olam hω hlim ej hκl hc_0.limit
  have hp0_elem : ElemEmb (vRank (succ κ)) (vRank (succ (app j κ))) p₀ := by
    have h := elemEmb_restrict_to_mem hM ej (vRank_mem_vRank o3 (o3.mem_trans hlam_in3 (hlim κ hκl)))
    rwa [hv1_0] at h
  have hp0_crit : CriticalAt p₀ κ :=
    ⟨cκ.1,
     by rw [app_graph (by definable) (ord_mem_vRank cκ.1.succ (self_mem_succ κ))]; exact cκ.2.1,
     fun x hx => by
       rw [app_graph (by definable) (ord_mem_vRank cκ.1.succ (mem_succ.mpr (.inl hx)))]
       exact cκ.2.2 x hx⟩
  let pSeq := iterOrdSeq j p₀
  have hp0_seq : app pSeq ∅ = p₀ := omegaRec_zero dt
  -- First-order induction 1: every `κ_n` is a limit ordinal.
  have hlim_seq : ∀ n, n ∈ omega V → ∀ δ, δ ∈ app critSeq n → succ δ ∈ app critSeq n := by
    refine omega_induction (fun n => ∀ δ, δ ∈ app critSeq n → succ δ ∈ app critSeq n)
      (by definable) ?_ ?_
    · rw [h0_eq]; exact hc_0.limit
    · intro n hn hlim_n
      have hs_eq : app critSeq (succ n) = app j (app critSeq n) := omegaRec_succ dt hn
      rw [hs_eq]
      intro δ hδ
      have hnl : app critSeq n ∈ lam := (hseq n hn).2.2.2
      have hC : ∀ M : V, TransSet M → TransSet M := fun _ h => h
      let isLimP : V → V → V → V → Prop := fun M a _ _ =>
        ∀ d, d ∈ a → ∃ s, s ∈ M ∧ s = succ d ∧ s ∈ a
      have hLP : UP (TransSet (V := V)) (Ctx.nil V).more.more.more
          (fun M ((((), a), b), c) => isLimP M a b c) :=
        UP.ball hC UT.last.old.old (.ex (.and
          (UP.isSucc hC UT.last.old .last)
          (.mem .last UT.last.old.old.old.old)))
      have haM : app critSeq n ∈ vRank (succ (succ (succ lam))) := ord_mem_vRank o3 (o3.mem_trans hlam_in3 hnl)
      have hM_lim : isLimP (vRank (succ (succ (succ lam)))) (app critSeq n) (app critSeq n) (app critSeq n) :=
        fun d hd => ⟨succ d, ord_mem_vRank o3 (o3.mem_trans hlam_in3 (olam.mem_trans hnl (hlim_n d hd))), rfl, hlim_n d hd⟩
      have hM_jlim := (elemEmb_pres_up3 hM hM ej.toElemEmb hLP haM haM haM).mp hM_lim
      obtain ⟨s, _, rfl, hs⟩ := hM_jlim δ hδ
      exact hs
  -- First-order induction 2: `IsFun (app pSeq n) V_{κ_n+1} V_{κ_{n+1}+1} ∧ CriticalAt (app pSeq n) κ_n`.
  have hfun_crit_seq : ∀ n, n ∈ omega V →
      IsFun (app pSeq n) (vRank (succ (app critSeq n))) (vRank (succ (app critSeq (succ n)))) ∧
      CriticalAt (app pSeq n) (app critSeq n) := by
    refine omega_induction (fun n =>
      IsFun (app pSeq n) (vRank (succ (app critSeq n))) (vRank (succ (app critSeq (succ n)))) ∧
      CriticalAt (app pSeq n) (app critSeq n)) (by definable) ?_ ?_
    · rw [hp0_seq, h0_eq, h1_eq]; exact ⟨hp0_elem.1, hp0_crit⟩
    · intro n hn ⟨hfn, hcn⟩
      have hps : app pSeq (succ n) = app j (app pSeq n) := omegaRec_succ dt hn
      have hcs1 : app critSeq (succ n) = app j (app critSeq n) := omegaRec_succ dt hn
      have hcs2 : app critSeq (succ (succ n)) = app j (app critSeq (succ n)) := omegaRec_succ dt (succ_mem_omega hn)
      have ⟨hjf, hjc, _⟩ := push_isFun_crit_step olam hω hlim ej
        (hseq n hn).2.2.2 (hseq (succ n) (succ_mem_omega hn)).2.2.2
        (hlim_seq n hn) (hlim_seq (succ n) (succ_mem_omega hn)) hfn hcn
      refine ⟨?_, ?_⟩
      · rw [hps, hcs1, hcs2]; exact hjf
      · rw [hps, hcs1]; exact hjc
  -- First-order induction 3 (schema, for each fixed `(k, φ)`): `PreservesFormula k φ V_{κ_n+1} V_{κ_{n+1}+1} (app pSeq n)`.
  have hpres_seq : ∀ (k : Nat) (φ : Formula (AddVars k Empty)) (n : V), n ∈ omega V →
      PreservesFormula k φ (vRank (succ (app critSeq n))) (vRank (succ (app critSeq (succ n)))) (app pSeq n) := by
    intro k φ
    refine omega_induction (fun n =>
      PreservesFormula k φ (vRank (succ (app critSeq n))) (vRank (succ (app critSeq (succ n)))) (app pSeq n))
      (fun hx => preservesFormula_df k φ (by definable) (by definable) (by definable)) ?_ ?_
    · rw [hp0_seq, h0_eq, h1_eq]
      exact (elemEmb_iff_isFun_and_preservesFormula.mp hp0_elem).2 k φ
    · intro n hn hpn
      have hps : app pSeq (succ n) = app j (app pSeq n) := omegaRec_succ dt hn
      have hcs1 : app critSeq (succ n) = app j (app critSeq n) := omegaRec_succ dt hn
      have hcs2 : app critSeq (succ (succ n)) = app j (app critSeq (succ n)) := omegaRec_succ dt (succ_mem_omega hn)
      have hfn := (hfun_crit_seq n hn).1
      have hcl := vRank_limit_closed olam hω hlim
      have hV0_in : vRank (succ (app critSeq n)) ∈ vRank lam :=
        vRank_mem_vRank olam (hlim _ (hseq n hn).2.2.2)
      have hV1_in : vRank (succ (app critSeq (succ n))) ∈ vRank lam :=
        vRank_mem_vRank olam (hlim _ (hseq (succ n) (succ_mem_omega hn)).2.2.2)
      have hp_in_vlam : app pSeq n ∈ vRank lam := by
        have hsub : app pSeq n ⊆ pow (pow (bin (vRank (succ (app critSeq n))) (vRank (succ (app critSeq (succ n)))))) := by
          intro z hz
          have hz' : z ∈ graph (vRank (succ (app critSeq n))) (app (app pSeq n)) := by rwa [← hfn.1]
          obtain ⟨x, hx, rfl⟩ := (mem_graph (by definable)).mp hz'
          exact op_mem_pow (mem_bin.mpr (.inl hx)) (mem_bin.mpr (.inr (hfn.app hx)))
        exact hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 (vRank_limit_bin olam hω hlim hV0_in hV1_in))) hsub
      have hvlamM : vRank lam ∈ vRank (succ (succ (succ lam))) := vRank_mem_vRank o3 hlam_in3
      have hV0M : vRank (succ (app critSeq n)) ∈ vRank (succ (succ (succ lam))) := hM _ hvlamM _ hV0_in
      have hV1M : vRank (succ (app critSeq (succ n))) ∈ vRank (succ (succ (succ lam))) := hM _ hvlamM _ hV1_in
      have hpM : app pSeq n ∈ vRank (succ (succ (succ lam))) := hM _ hvlamM _ hp_in_vlam
      have hjV0_eq := elem_maps_vRank_succ_of_limit olam hω hlim ej (hseq n hn).2.2.2 (hlim_seq n hn)
      have hjV1_eq := elem_maps_vRank_succ_of_limit olam hω hlim ej
        (hseq (succ n) (succ_mem_omega hn)).2.2.2 (hlim_seq (succ n) (succ_mem_omega hn))
      have htr := elemEmb_pres_preservesFormula hM ej hV0M hV1M hpM k φ hpn
      rw [hps, hcs1, hcs2]
      rwa [hjV0_eq, hjV1_eq] at htr
  have hall_1ext : ∀ n, n ∈ omega V →
      OneExtendible (app critSeq n) ∧ ClosedRank (app critSeq n) ∧ Thin (app critSeq n) := by
    intro n hn
    have ⟨hfn, hcn⟩ := hfun_crit_seq n hn
    have ep : ElemEmb (vRank (succ (app critSeq n))) (vRank (succ (app critSeq (succ n)))) (app pSeq n) :=
      elemEmb_iff_isFun_and_preservesFormula.mpr ⟨hfn, fun k φ => hpres_seq k φ n hn⟩
    have on : Ord (app critSeq n) := (hseq n hn).1
    have osn : Ord (app critSeq (succ n)) := (hseq (succ n) (succ_mem_omega hn)).1
    have hc : ClosedRank (app critSeq n) := (OneExtendible.props on osn ep hcn).2.2.2.1
    exact ⟨⟨on, app critSeq (succ n), app pSeq n, osn, ep, hcn⟩, hc, hc.thin⟩
  -- Choiceless cofinal pullback: `ClosedRank lam` from `∀ n ∈ ω^V, ClosedRank κ_n`!
  have hcl_lam : ClosedRank lam := by
    refine ⟨olam, hω, hlim, ?_⟩
    intro x hx s hs g hg
    have hx' : x ∈ vRank (iterOrdSup j κ) := by rwa [hsup_eq]
    have hsup_ord : Ord (iterOrdSup j κ) := by rwa [hsup_eq]
    obtain ⟨γ, hγ, hxsub⟩ := (mem_vRank_iff hsup_ord).mp hx'
    obtain ⟨y, hy, hγy⟩ := mem_un.mp hγ
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
    have hxn : x ∈ vRank (app critSeq n) := by
      have hxs : x ∈ vRank (succ γ) := (mem_vRank_succ_iff (hsup_ord.mem hγ)).mpr hxsub
      have hsub_n : succ γ ⊆ app critSeq n := fun z hz => by
        rcases mem_succ.mp hz with hlt | rfl
        · exact (hseq n hn).1.mem_trans hγy hlt
        · exact hγy
      exact vRank_mono_sub (hsup_ord.mem hγ).succ (hseq n hn).1 hsub_n x hxs
    let s' := sep s (fun z => app g z ∈ app critSeq n)
    have hs'_sub : s' ⊆ x := fun z hz => hs z ((mem_sep (by definable)).mp hz).1
    let g' := graph s' (app g)
    have hg'_onto : Onto g' s' (app critSeq n) := by
      refine ⟨⟨?_, fun z hz => ?_⟩, fun y hy => ?_⟩
      · apply ext; intro w
        rw [mem_graph (by definable), mem_graph (by definable)]
        exact exists_congr fun z => and_congr_right fun hz => by rw [app_graph (by definable) hz]
      · rw [app_graph (by definable) hz]
        exact ((mem_sep (by definable)).mp hz).2
      · have hy_lam : y ∈ lam := olam.mem_trans (hseq n hn).2.2.2 hy
        obtain ⟨z, hzs, hgz⟩ := hg.2 y hy_lam
        have hzs' : z ∈ s' := (mem_sep (by definable)).mpr ⟨hzs, hgz ▸ hy⟩
        exact ⟨z, hzs', by rw [app_graph (by definable) hzs']; exact hgz⟩
    exact (hall_1ext n hn).2.1.no_surj_vRank x hxn s' hs'_sub g' hg'_onto
  exact ⟨κ, hκl, cκ, hall_1ext, hcl_lam, hcl_lam.thin, hcl_lam.thin.kwf olam⟩

end VLambdaPlusThreeCriticalTowerAndClosedRank
end


namespace FlatGraphTransfer
noncomputable section
variable {V : Type} [ZF V]


/-! ## 1. Flat-Pair Coding `V_{α+1} × V_{α+1} ↪ V_{α+1}` -/

/-- Flat-pair coding `(X, Y) ↦ ({∅} × X) ∪ ({succ ∅} × Y)` mapping
    `V_{α+1} × V_{α+1} ↪ V_{α+1}` for any limit ordinal `α > ω`. -/
def flatPairSub (X Y : V) : V :=
  bin (repl X (op ∅)) (repl Y (op (succ ∅)))

theorem flatPairSub_df {Γ : Ctx V} {X Y : Γ.I → V} (dX : DT Γ X) (dY : DT Γ Y) :
    DT Γ (fun i => flatPairSub (X i) (Y i)) := by
  unfold flatPairSub; definable

theorem flatPairSub_mem_vRank_succ {α X Y : V}
    (oα : Ord α) (hω : omega V ∈ α) (hlim : ∀ ξ ∈ α, succ ξ ∈ α)
    (hX : X ∈ vRank (succ α)) (hY : Y ∈ vRank (succ α)) :
    flatPairSub X Y ∈ vRank (succ α) := by
  have h0 : (∅ : V) ∈ vRank α :=
    ord_mem_vRank oα (oα.mem_trans hω empty_mem_omega)
  have h1 : succ ∅ ∈ vRank α :=
    ord_mem_vRank oα (oα.mem_trans hω (succ_mem_omega empty_mem_omega))
  have hX' : X ⊆ vRank α := (mem_vRank_succ_iff oα).mp hX
  have hY' : Y ⊆ vRank α := (mem_vRank_succ_iff oα).mp hY
  refine (mem_vRank_succ_iff oα).mpr fun z hz => ?_
  rcases mem_bin.mp hz with hz0 | hz1
  · obtain ⟨u, hu, rfl⟩ := (mem_repl (by definable)).mp hz0
    exact vRank_limit_op oα hω hlim h0 (hX' u hu)
  · obtain ⟨v, hv, rfl⟩ := (mem_repl (by definable)).mp hz1
    exact vRank_limit_op oα hω hlim h1 (hY' v hv)

theorem flatPairSub_inj {α X₁ Y₁ X₂ Y₂ : V}
    (_hX₁ : X₁ ⊆ vRank α) (_hY₁ : Y₁ ⊆ vRank α)
    (_hX₂ : X₂ ⊆ vRank α) (_hY₂ : Y₂ ⊆ vRank α)
    (h : flatPairSub X₁ Y₁ = flatPairSub X₂ Y₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ := by
  have h0_ne_1 : (∅ : V) ≠ succ ∅ :=
    fun heq => not_mem_empty ∅ (heq.symm ▸ self_mem_succ ∅)
  have hX : X₁ = X₂ := by
    apply ext; intro u
    have hiff : op ∅ u ∈ flatPairSub X₁ Y₁ ↔ op ∅ u ∈ flatPairSub X₂ Y₂ := h ▸ Iff.rfl
    constructor
    · intro hu
      have hm : op ∅ u ∈ flatPairSub X₂ Y₂ :=
        hiff.mp (mem_bin.mpr (.inl ((mem_repl (by definable)).mpr ⟨u, hu, rfl⟩)))
      rcases mem_bin.mp hm with hm0 | hm1
      · obtain ⟨u', hu', he⟩ := (mem_repl (by definable)).mp hm0
        exact (op_inj he).2 ▸ hu'
      · obtain ⟨_, _, he⟩ := (mem_repl (by definable)).mp hm1
        exact (h0_ne_1 (op_inj he).1).elim
    · intro hu
      have hm : op ∅ u ∈ flatPairSub X₁ Y₁ :=
        hiff.mpr (mem_bin.mpr (.inl ((mem_repl (by definable)).mpr ⟨u, hu, rfl⟩)))
      rcases mem_bin.mp hm with hm0 | hm1
      · obtain ⟨u', hu', he⟩ := (mem_repl (by definable)).mp hm0
        exact (op_inj he).2 ▸ hu'
      · obtain ⟨_, _, he⟩ := (mem_repl (by definable)).mp hm1
        exact (h0_ne_1 (op_inj he).1).elim
  have hY : Y₁ = Y₂ := by
    apply ext; intro v
    have hiff : op (succ ∅) v ∈ flatPairSub X₁ Y₁ ↔ op (succ ∅) v ∈ flatPairSub X₂ Y₂ := h ▸ Iff.rfl
    constructor
    · intro hv
      have hm : op (succ ∅) v ∈ flatPairSub X₂ Y₂ :=
        hiff.mp (mem_bin.mpr (.inr ((mem_repl (by definable)).mpr ⟨v, hv, rfl⟩)))
      rcases mem_bin.mp hm with hm0 | hm1
      · obtain ⟨_, _, he⟩ := (mem_repl (by definable)).mp hm0
        exact (h0_ne_1 (op_inj he).1.symm).elim
      · obtain ⟨v', hv', he⟩ := (mem_repl (by definable)).mp hm1
        exact (op_inj he).2 ▸ hv'
    · intro hv
      have hm : op (succ ∅) v ∈ flatPairSub X₁ Y₁ :=
        hiff.mpr (mem_bin.mpr (.inr ((mem_repl (by definable)).mpr ⟨v, hv, rfl⟩)))
      rcases mem_bin.mp hm with hm0 | hm1
      · obtain ⟨_, _, he⟩ := (mem_repl (by definable)).mp hm0
        exact (h0_ne_1 (op_inj he).1.symm).elim
      · obtain ⟨v', hv', he⟩ := (mem_repl (by definable)).mp hm1
        exact (op_inj he).2 ▸ hv'
  exact ⟨hX, hY⟩

/-! ## 2. Flat-Graph Coding `flatGraphSucc` & Decoding `decodeFlatGraphSucc` -/

/-- Flat-pair graph code of `f : V_{α+1} → V_{α+1}` inside `V_{α+2} ∈ V_{α+3}`. -/
def flatGraphSucc (α f : V) : V :=
  repl (vRank (succ α)) (fun X => flatPairSub X (app f X))

/-- Decode a flat-pair graph `G ⊆ V_{α+1}` back into a relation on `V_{α+1} × V_{α+1}`. -/
def decodeFlatGraphSucc (α G : V) : V :=
  sep (un (repl (vRank (succ α)) (fun X => repl (vRank (succ α)) (fun Y => op X Y))))
    (fun p => ∃ X, X ∈ vRank (succ α) ∧ ∃ Y, Y ∈ vRank (succ α) ∧
      p = op X Y ∧ flatPairSub X Y ∈ G)

theorem mem_decodeFlatGraphSucc {α G p : V} :
    p ∈ decodeFlatGraphSucc α G ↔
      ∃ X, X ∈ vRank (succ α) ∧ ∃ Y, Y ∈ vRank (succ α) ∧
        p = op X Y ∧ flatPairSub X Y ∈ G := by
  unfold decodeFlatGraphSucc
  rw [mem_sep (by definable)]
  constructor
  · exact And.right
  · rintro ⟨X, hX, Y, hY, rfl, hG⟩
    refine ⟨?_, ⟨X, hX, Y, hY, rfl, hG⟩⟩
    exact mem_un.mpr ⟨repl (vRank (succ α)) (fun Y => op X Y),
      (mem_repl (by definable)).mpr ⟨X, hX, rfl⟩,
      (mem_repl (by definable)).mpr ⟨Y, hY, rfl⟩⟩

theorem op_mem_decodeFlatGraphSucc {α G X Y : V} :
    op X Y ∈ decodeFlatGraphSucc α G ↔
      X ∈ vRank (succ α) ∧ Y ∈ vRank (succ α) ∧ flatPairSub X Y ∈ G := by
  rw [mem_decodeFlatGraphSucc]
  constructor
  · rintro ⟨X', hX', Y', hY', heq, hG⟩
    obtain ⟨rfl, rfl⟩ := op_inj heq
    exact ⟨hX', hY', hG⟩
  · rintro ⟨hX, hY, hG⟩
    exact ⟨X, hX, Y, hY, rfl, hG⟩

theorem flatGraphSucc_mem_vRank_succ_succ {α f : V}
    (oα : Ord α) (hω : omega V ∈ α) (hlim : ∀ ξ ∈ α, succ ξ ∈ α)
    (hf : IsFun f (vRank (succ α)) (vRank (succ α))) :
    flatGraphSucc α f ∈ vRank (succ (succ α)) := by
  refine (mem_vRank_succ_iff oα.succ).mpr fun z hz => ?_
  obtain ⟨X, hX, rfl⟩ := (mem_repl (by definable)).mp hz
  exact flatPairSub_mem_vRank_succ oα hω hlim hX (hf.2 X hX)

private theorem app_graph_eq {A : V} {g : V → V} (dg : T₁ g) {x : V} (hx : x ∈ A) :
    app (graph A g) x = g x :=
  app_graph dg hx

private theorem isFun_op_mem {f A B X : V} (hf : IsFun f A B) (hX : X ∈ A) :
    op X (app f X) ∈ f := by
  have h1 : f = graph A (app f) := hf.1
  rw [h1]
  exact (mem_graph (by definable)).mpr ⟨X, hX, by rw [app_graph_eq (by definable) hX]⟩

private theorem isFun_mem_inv {f A B X Y : V} (hf : IsFun f A B) (h : op X Y ∈ f) :
    X ∈ A ∧ app f X = Y := by
  have h1 : f = graph A (app f) := hf.1
  have h' : op X Y ∈ graph A (app f) := h1 ▸ h
  obtain ⟨X', hX', heq⟩ := (mem_graph (by definable)).mp h'
  obtain ⟨rfl, rfl⟩ := op_inj heq
  exact ⟨hX', rfl⟩

theorem decodeFlatGraphSucc_flatGraphSucc {α f : V}
    (oα : Ord α)
    (hf : IsFun f (vRank (succ α)) (vRank (succ α))) :
    decodeFlatGraphSucc α (flatGraphSucc α f) = f := by
  apply ext; intro p
  rw [mem_decodeFlatGraphSucc]
  constructor
  · rintro ⟨X, hX, Y, hY, rfl, hG⟩
    obtain ⟨X', hX', heq⟩ := (mem_repl (by definable)).mp hG
    have hXsub : X ⊆ vRank α := (mem_vRank_succ_iff oα).mp hX
    have hYsub : Y ⊆ vRank α := (mem_vRank_succ_iff oα).mp hY
    have hX'sub : X' ⊆ vRank α := (mem_vRank_succ_iff oα).mp hX'
    have hfX'sub : app f X' ⊆ vRank α := (mem_vRank_succ_iff oα).mp (hf.2 X' hX')
    obtain ⟨rfl, rfl⟩ := flatPairSub_inj hXsub hYsub hX'sub hfX'sub heq
    exact isFun_op_mem hf hX
  · intro hp
    have hp' : p ∈ graph (vRank (succ α)) (app f) := hf.1 ▸ hp
    obtain ⟨X, hX, rfl⟩ := (mem_graph (by definable)).mp hp'
    refine ⟨X, hX, app f X, hf.2 X hX, rfl, ?_⟩
    exact (mem_repl (by definable)).mpr ⟨X, hX, rfl⟩

private theorem vRank_empty_local : vRank (∅ : V) = ∅ := by
  apply ext; intro x
  rw [mem_vRank_iff ord_empty]
  exact ⟨fun ⟨β, hβ, _⟩ => (not_mem_empty β hβ).elim, fun hx => (not_mem_empty x hx).elim⟩

private theorem vRank_limit_local {γ : V} (oγ : Ord γ) (hlim : ∀ δ ∈ γ, succ δ ∈ γ) :
    vRank γ = un (repl γ vRank) := by
  apply ext; intro x
  rw [mem_vRank_iff oγ, mem_un]
  constructor
  · rintro ⟨β, hβ, hsub⟩
    exact ⟨vRank (succ β), (mem_repl (by definable)).mpr ⟨succ β, hlim β hβ, rfl⟩,
      (mem_vRank_succ_iff (oγ.mem hβ)).mpr hsub⟩
  · rintro ⟨u, hu, hxu⟩
    obtain ⟨δ, hδ, rfl⟩ := (mem_repl (by definable)).mp hu
    exact (mem_vRank_iff oγ).mp (vRank_mono_mem oγ hδ x hxu)

/-! ## 3. Tiny Conflict-Free Local `Formula` Helpers (`LPred`) -/

private def LPred (M : V) {α : Type} (p : (α → V) → Prop) : Prop :=
  ∃ φ : Formula α, ∀ v : α → V, (∀ a, v a ∈ M) → (φ.sat M v ↔ p v)

private theorem LP_eq {M : V} {α : Type} (a b : α) :
    LPred M (fun v : α → V => v a = v b) :=
  ⟨.eq a b, fun _ _ => Iff.rfl⟩

private theorem LP_mem {M : V} {α : Type} (a b : α) :
    LPred M (fun v : α → V => v a ∈ v b) :=
  ⟨.mem a b, fun _ _ => Iff.rfl⟩

private theorem LP_not {M : V} {α : Type} {p : (α → V) → Prop} (hp : LPred M p) :
    LPred M (fun v => ¬ p v) := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨φ.neg, fun v hv => not_congr (hφ v hv)⟩

private theorem LP_and {M : V} {α : Type} {p q : (α → V) → Prop}
    (hp : LPred M p) (hq : LPred M q) : LPred M (fun v => p v ∧ q v) := by
  obtain ⟨φ, hφ⟩ := hp; obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ.and ψ, fun v hv => and_congr (hφ v hv) (hψ v hv)⟩

private theorem LP_or {M : V} {α : Type} {p q : (α → V) → Prop}
    (hp : LPred M p) (hq : LPred M q) : LPred M (fun v => p v ∨ q v) := by
  obtain ⟨φ, hφ⟩ := hp; obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ.or ψ, fun v hv => Formula.sat_or.trans (or_congr (hφ v hv) (hψ v hv))⟩

private theorem LP_imp {M : V} {α : Type} {p q : (α → V) → Prop}
    (hp : LPred M p) (hq : LPred M q) : LPred M (fun v => p v → q v) := by
  obtain ⟨φ, hφ⟩ := hp; obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ.imp ψ, fun v hv => Formula.sat_imp.trans (imp_congr (hφ v hv) (hψ v hv))⟩

private theorem LP_iff {M : V} {α : Type} {p q : (α → V) → Prop}
    (hp : LPred M p) (hq : LPred M q) : LPred M (fun v => p v ↔ q v) := by
  obtain ⟨φ, hφ⟩ := hp; obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ.equiv ψ, fun v hv => Formula.sat_equiv.trans (iff_congr (hφ v hv) (hψ v hv))⟩

private theorem extEnv_in {M : V} {α : Type} {v : α → V} {x : V}
    (hv : ∀ a, v a ∈ M) (hx : x ∈ M) : ∀ a : Option α, extendEnv v x a ∈ M
  | none => hx
  | some a => hv a

private theorem LP_all {M : V} {α : Type} {p : (Option α → V) → Prop}
    (hp : LPred M p) : LPred M (fun v => ∀ x, x ∈ M → p (extendEnv v x)) := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨.all φ, fun v hv => forall_congr' fun x => imp_congr_right fun hx => hφ _ (extEnv_in hv hx)⟩

private theorem LP_ex {M : V} {α : Type} {p : (Option α → V) → Prop}
    (hp : LPred M p) : LPred M (fun v => ∃ x, x ∈ M ∧ p (extendEnv v x)) := by
  obtain ⟨φ, hφ⟩ := LP_not (LP_all (LP_not hp))
  refine ⟨φ, fun v hv => (hφ v hv).trans ?_⟩
  constructor
  · intro hnot; apply Classical.byContradiction; intro hno
    exact hnot fun x hx hpx => hno ⟨x, hx, hpx⟩
  · rintro ⟨x, hx, hpx⟩ hall; exact hall x hx hpx

private theorem LP_ballT {M : V} (hM : TransSet M) {α : Type} (a : α)
    {p : (Option α → V) → Prop} (hp : LPred M p) :
    LPred M (fun v => ∀ x, x ∈ v a → p (extendEnv v x)) := by
  obtain ⟨φ, hφ⟩ := LP_all (LP_imp (LP_mem none (some a)) hp)
  refine ⟨φ, fun v hv => (hφ v hv).trans ?_⟩
  constructor
  · intro h x hx; exact h x (hM _ (hv a) x hx) hx
  · intro h x _ hx; exact h x hx

private theorem LP_bexT {M : V} (hM : TransSet M) {α : Type} (a : α)
    {p : (Option α → V) → Prop} (hp : LPred M p) :
    LPred M (fun v => ∃ x, x ∈ v a ∧ p (extendEnv v x)) := by
  obtain ⟨φ, hφ⟩ := LP_ex (LP_and (LP_mem none (some a)) hp)
  refine ⟨φ, fun v hv => (hφ v hv).trans ?_⟩
  constructor
  · rintro ⟨x, _, hx, hpx⟩; exact ⟨x, hx, hpx⟩
  · rintro ⟨x, hx, hpx⟩; exact ⟨x, hM _ (hv a) x hx, hx, hpx⟩

private theorem LP_congr {M : V} {α : Type} {p q : (α → V) → Prop}
    (hp : LPred M p) (h : ∀ v : α → V, p v ↔ q v) : LPred M q := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨φ, fun v hv => (hφ v hv).trans (h v)⟩

private theorem LP_pres2 {M j x y : V} (ej : Elementary M j)
    {p : V → V → Prop}
    (hp : LPred M (fun v : Option (Option Empty) → V => p (v (some none)) (v none)))
    (hx : x ∈ M) (hy : y ∈ M) :
    p x y ↔ p (app j x) (app j y) := by
  obtain ⟨φ, hφ⟩ := hp
  let v : Option (Option Empty) → V := extendEnv (extendEnv Empty.elim x) y
  have hv : ∀ a, v a ∈ M := fun | none => hy | some none => hx | some (some a) => a.elim
  have hv' : ∀ a, app j (v a) ∈ M := fun a => ej.1.2 _ (hv a)
  exact (hφ v hv).symm.trans ((ej.2 φ v hv).trans (hφ (fun a => app j (v a)) hv'))

private theorem LP_pres3 {M j x y z : V} (ej : Elementary M j)
    {p : V → V → V → Prop}
    (hp : LPred M (fun v : Option (Option (Option Empty)) → V =>
      p (v (some (some none))) (v (some none)) (v none)))
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    p x y z ↔ p (app j x) (app j y) (app j z) := by
  obtain ⟨φ, hφ⟩ := hp
  let v : Option (Option (Option Empty)) → V :=
    extendEnv (extendEnv (extendEnv Empty.elim x) y) z
  have hv : ∀ a, v a ∈ M := fun
    | none => hz | some none => hy | some (some none) => hx | some (some (some a)) => a.elim
  have hv' : ∀ a, app j (v a) ∈ M := fun a => ej.1.2 _ (hv a)
  exact (hφ v hv).symm.trans ((ej.2 φ v hv).trans (hφ (fun a => app j (v a)) hv'))

/-! ## 4. Relative Predicates & `LPred` Proofs Inside `M := vRank (succ (succ (succ α)))` -/

private def IsEmptyIn (M p : V) : Prop :=
  ∀ z, z ∈ M → z ∉ p

private def IsOneIn (M p : V) : Prop :=
  ∀ z, z ∈ M → (z ∈ p ↔ IsEmptyIn M z)

private def IsSingIn (M x w : V) : Prop :=
  ∀ t, t ∈ M → (t ∈ w ↔ t = x)

private def IsUpIn (M x y w : V) : Prop :=
  ∀ t, t ∈ M → (t ∈ w ↔ t = x ∨ t = y)

private def IsOpIn (M x y q : V) : Prop :=
  (∃ w, w ∈ M ∧ w ∈ q ∧ IsSingIn M x w) ∧
  (∃ w, w ∈ M ∧ w ∈ q ∧ IsUpIn M x y w) ∧
  (∀ w, w ∈ M → (w ∈ q ↔ IsSingIn M x w ∨ IsUpIn M x y w))

private def IsPowIn (M w y : V) : Prop :=
  ∀ z, z ∈ M → (z ∈ y ↔ ∀ t, t ∈ M → t ∈ z → t ∈ w)

private def IsFlatPairIn (M X Y p : V) : Prop :=
  ∀ z, z ∈ M → (z ∈ p ↔
    (∃ e0, e0 ∈ M ∧ IsEmptyIn M e0 ∧ ∃ u, u ∈ M ∧ u ∈ X ∧ IsOpIn M e0 u z) ∨
    (∃ e1, e1 ∈ M ∧ IsOneIn M e1 ∧ ∃ v, v ∈ M ∧ v ∈ Y ∧ IsOpIn M e1 v z))

private def OpMemIn (M r x y : V) : Prop :=
  ∃ q, q ∈ M ∧ q ∈ r ∧ IsOpIn M x y q

private def FlatMemIn (M V₁ G X Y : V) : Prop :=
  X ∈ V₁ ∧ Y ∈ V₁ ∧ ∃ p, p ∈ M ∧ p ∈ G ∧ IsFlatPairIn M X Y p

private theorem LP_isEmptyIn {M : V} {α : Type} (p : α) :
    LPred M (fun v : α → V => IsEmptyIn M (v p)) :=
  LP_all (LP_not (LP_mem none (some p)))

private theorem LP_isOneIn {M : V} {α : Type} (p : α) :
    LPred M (fun v : α → V => IsOneIn M (v p)) :=
  LP_all (LP_iff (LP_mem none (some p)) (LP_isEmptyIn none))

private theorem LP_isSingIn {M : V} {α : Type} (x w : α) :
    LPred M (fun v : α → V => IsSingIn M (v x) (v w)) :=
  LP_all (LP_iff (LP_mem none (some w)) (LP_eq none (some x)))

private theorem LP_isUpIn {M : V} {α : Type} (x y w : α) :
    LPred M (fun v : α → V => IsUpIn M (v x) (v y) (v w)) :=
  LP_all (LP_iff (LP_mem none (some w)) (LP_or (LP_eq none (some x)) (LP_eq none (some y))))

private theorem LP_isOpIn {M : V} {α : Type} (x y q : α) :
    LPred M (fun v : α → V => IsOpIn M (v x) (v y) (v q)) :=
  LP_and
    (LP_ex (LP_and (LP_mem none (some q)) (LP_isSingIn (some x) none)))
    (LP_and
      (LP_ex (LP_and (LP_mem none (some q)) (LP_isUpIn (some x) (some y) none)))
      (LP_all (LP_iff (LP_mem none (some q))
        (LP_or (LP_isSingIn (some x) none) (LP_isUpIn (some x) (some y) none)))))

private theorem LP_isPowIn {M : V} {α : Type} (w y : α) :
    LPred M (fun v : α → V => IsPowIn M (v w) (v y)) :=
  LP_all (LP_iff (LP_mem none (some y))
    (LP_all (LP_imp (LP_mem none (some none)) (LP_mem none (some (some w))))))

private theorem LP_isFlatPairIn {M : V} {α : Type} (X Y p : α) :
    LPred M (fun v : α → V => IsFlatPairIn M (v X) (v Y) (v p)) :=
  LP_all (LP_iff (LP_mem none (some p))
    (LP_or
      (LP_ex (LP_and (LP_isEmptyIn none)
        (LP_ex (LP_and (LP_mem none (some (some (some X))))
          (LP_isOpIn (some none) none (some (some none)))))))
      (LP_ex (LP_and (LP_isOneIn none)
        (LP_ex (LP_and (LP_mem none (some (some (some Y))))
          (LP_isOpIn (some none) none (some (some none)))))))))

private theorem LP_opMemIn {M : V} {α : Type} (r x y : α) :
    LPred M (fun v : α → V => OpMemIn M (v r) (v x) (v y)) :=
  LP_ex (LP_and (LP_mem none (some r)) (LP_isOpIn (some x) (some y) none))

private theorem LP_flatMemIn {M : V} {α : Type} (V₁ G X Y : α) :
    LPred M (fun v : α → V => FlatMemIn M (v V₁) (v G) (v X) (v Y)) :=
  LP_and (LP_mem X V₁)
    (LP_and (LP_mem Y V₁)
      (LP_ex (LP_and (LP_mem none (some G)) (LP_isFlatPairIn (some X) (some Y) none))))

/-! ## 5. Absoluteness of Relative Predicates in Transitive `M` -/

private theorem isEmptyIn_iff {M p : V} (hM : TransSet M) (hp : p ∈ M) :
    IsEmptyIn M p ↔ p = ∅ := by
  constructor
  · intro h; apply ext; intro z
    exact ⟨fun hz => (h z (hM _ hp z hz) hz).elim, fun hz => (not_mem_empty z hz).elim⟩
  · rintro rfl z _ hz; exact not_mem_empty z hz

private theorem isOneIn_iff {M p : V} (hM : TransSet M) (h0M : (∅ : V) ∈ M) (hp : p ∈ M) :
    IsOneIn M p ↔ p = succ ∅ := by
  constructor
  · intro h; apply ext; intro z; constructor
    · intro hz
      have hzM : z ∈ M := hM _ hp z hz
      exact mem_succ.mpr (.inr ((isEmptyIn_iff hM hzM).mp ((h z hzM).mp hz)))
    · intro hz
      have hz0 : z = ∅ := (mem_succ.mp hz).elim (fun h0 => (not_mem_empty z h0).elim) id
      subst hz0
      exact (h ∅ h0M).mpr (fun w _ hw => not_mem_empty w hw)
  · rintro rfl z hzM
    rw [isEmptyIn_iff hM hzM, mem_succ]
    exact ⟨fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id, fun h => .inr h⟩

private theorem isSingIn_iff {M x w : V} (hM : TransSet M) (hx : x ∈ M) (hw : w ∈ M) :
    IsSingIn M x w ↔ w = up x x := by
  constructor
  · intro h; apply ext; intro t; rw [mem_up]; constructor
    · intro ht; exact .inl ((h t (hM _ hw t ht)).mp ht)
    · rintro (ht | ht) <;> (subst ht; exact (h t hx).mpr rfl)
  · rintro rfl t _
    rw [mem_up]
    exact ⟨fun h => h.elim id id, fun h => .inl h⟩

private theorem isUpIn_iff {M x y w : V} (hM : TransSet M) (hx : x ∈ M) (hy : y ∈ M) (hw : w ∈ M) :
    IsUpIn M x y w ↔ w = up x y := by
  constructor
  · intro h; apply ext; intro t; rw [mem_up]; constructor
    · intro ht; exact (h t (hM _ hw t ht)).mp ht
    · rintro (ht | ht)
      · subst ht; exact (h t hx).mpr (.inl rfl)
      · subst ht; exact (h t hy).mpr (.inr rfl)
  · rintro rfl t _
    exact mem_up

private theorem isOpIn_mp {M x y q : V} (hM : TransSet M)
    (hx : x ∈ M) (hy : y ∈ M) (hq : q ∈ M) (h : IsOpIn M x y q) :
    q = op x y := by
  rcases h with ⟨⟨w1, hw1M, hw1q, hs1⟩, ⟨w2, hw2M, hw2q, hu2⟩, hall⟩
  have hw1_eq : w1 = up x x := (isSingIn_iff hM hx hw1M).mp hs1
  have hw2_eq : w2 = up x y := (isUpIn_iff hM hx hy hw2M).mp hu2
  apply ext; intro w; rw [op, mem_up]; constructor
  · intro hw
    have hwM := hM _ hq w hw
    rcases (hall w hwM).mp hw with hs | hu
    · exact .inl ((isSingIn_iff hM hx hwM).mp hs)
    · exact .inr ((isUpIn_iff hM hx hy hwM).mp hu)
  · rintro (rfl | rfl)
    · exact hw1_eq ▸ hw1q
    · exact hw2_eq ▸ hw2q

private theorem isOpIn_mpr {M x y : V} (hM : TransSet M)
    (hx : x ∈ M) (hy : y ∈ M) (hopM : op x y ∈ M) :
    IsOpIn M x y (op x y) := by
  have h1M : up x x ∈ M := hM _ hopM _ (by rw [op]; exact mem_up.mpr (.inl rfl))
  have h2M : up x y ∈ M := hM _ hopM _ (by rw [op]; exact mem_up.mpr (.inr rfl))
  refine ⟨⟨up x x, h1M, by rw [op]; exact mem_up.mpr (.inl rfl),
           (isSingIn_iff hM hx h1M).mpr rfl⟩,
          ⟨up x y, h2M, by rw [op]; exact mem_up.mpr (.inr rfl),
           (isUpIn_iff hM hx hy h2M).mpr rfl⟩, ?_⟩
  intro w hwM
  rw [op, mem_up, isSingIn_iff hM hx hwM, isUpIn_iff hM hx hy hwM]

private theorem isPowIn_iff {M w y : V} (hM : TransSet M) (hy : y ∈ M) (hpowM : pow w ∈ M) :
    IsPowIn M w y ↔ y = pow w := by
  constructor
  · intro h; apply ext; intro z; rw [mem_pow]; constructor
    · intro hz t htz
      have hzM := hM _ hy z hz
      exact (h z hzM).mp hz t (hM _ hzM t htz) htz
    · intro hz
      have hzM : z ∈ M := hM _ hpowM z (mem_pow.mpr hz)
      exact (h z hzM).mpr fun t _ htz => hz t htz
  · rintro rfl z hzM
    rw [mem_pow]
    constructor
    · intro hz t _ htz; exact hz t htz
    · intro hz t htz; exact hz t (hM _ hzM t htz) htz

private theorem isFlatPairIn_iff {α X Y p : V}
    (oα : Ord α) (hω : omega V ∈ α) (hlim : ∀ ξ ∈ α, succ ξ ∈ α)
    (hX : X ∈ vRank (succ α)) (hY : Y ∈ vRank (succ α))
    (hp : p ∈ vRank (succ (succ (succ α)))) :
    IsFlatPairIn (vRank (succ (succ (succ α)))) X Y p ↔ p = flatPairSub X Y := by
  let M := vRank (succ (succ (succ α)))
  have o1 : Ord (succ α) := oα.succ
  have o2 : Ord (succ (succ α)) := o1.succ
  have o3 : Ord (succ (succ (succ α))) := o2.succ
  have hM : TransSet M := trans_vRank o3
  have hsub0 : vRank α ⊆ M :=
    vRank_mono_mem o3 (o3.mem_trans (self_mem_succ _)
      (o2.mem_trans (self_mem_succ _) (self_mem_succ _)))
  have hsub1 : vRank (succ α) ⊆ M :=
    vRank_mono_mem o3 (o3.mem_trans (self_mem_succ _) (self_mem_succ _))
  have h0_v0 : (∅ : V) ∈ vRank α :=
    ord_mem_vRank oα (oα.mem_trans hω empty_mem_omega)
  have h1_v0 : succ ∅ ∈ vRank α :=
    ord_mem_vRank oα (oα.mem_trans hω (succ_mem_omega empty_mem_omega))
  have h0M : (∅ : V) ∈ M := hsub0 ∅ h0_v0
  have h1M : succ ∅ ∈ M := hsub0 (succ ∅) h1_v0
  have hXsub : X ⊆ vRank α := (mem_vRank_succ_iff oα).mp hX
  have hYsub : Y ⊆ vRank α := (mem_vRank_succ_iff oα).mp hY
  have hfp_v1 : flatPairSub X Y ∈ vRank (succ α) :=
    flatPairSub_mem_vRank_succ oα hω hlim hX hY
  have hfpM : flatPairSub X Y ∈ M := hsub1 (flatPairSub X Y) hfp_v1
  have hiff_pt : ∀ z, z ∈ M →
      (((∃ e0, e0 ∈ M ∧ IsEmptyIn M e0 ∧ ∃ u, u ∈ M ∧ u ∈ X ∧ IsOpIn M e0 u z) ∨
        (∃ e1, e1 ∈ M ∧ IsOneIn M e1 ∧ ∃ v, v ∈ M ∧ v ∈ Y ∧ IsOpIn M e1 v z)) ↔
       z ∈ flatPairSub X Y) := by
    intro z hzM
    unfold flatPairSub
    rw [mem_bin]
    constructor
    · rintro (⟨e0, he0M, he0, u, huM, huX, hop⟩ | ⟨e1, he1M, he1, v, hvM, hvY, hop⟩)
      · have he0' : e0 = ∅ := (isEmptyIn_iff hM he0M).mp he0
        subst he0'
        have hz' : z = op ∅ u := isOpIn_mp hM h0M huM hzM hop
        exact .inl ((mem_repl (by definable)).mpr ⟨u, huX, hz'⟩)
      · have he1' : e1 = succ ∅ := (isOneIn_iff hM h0M he1M).mp he1
        subst he1'
        have hz' : z = op (succ ∅) v := isOpIn_mp hM h1M hvM hzM hop
        exact .inr ((mem_repl (by definable)).mpr ⟨v, hvY, hz'⟩)
    · rintro (hz0 | hz1)
      · obtain ⟨u, huX, rfl⟩ := (mem_repl (by definable)).mp hz0
        have huM : u ∈ M := hsub0 u (hXsub u huX)
        exact .inl ⟨∅, h0M, (isEmptyIn_iff hM h0M).mpr rfl, u, huM, huX,
          isOpIn_mpr hM h0M huM hzM⟩
      · obtain ⟨v, hvY, rfl⟩ := (mem_repl (by definable)).mp hz1
        have hvM : v ∈ M := hsub0 v (hYsub v hvY)
        exact .inr ⟨succ ∅, h1M, (isOneIn_iff hM h0M h1M).mpr rfl, v, hvM, hvY,
          isOpIn_mpr hM h1M hvM hzM⟩
  constructor
  · intro h; apply ext; intro z; constructor
    · intro hz; exact (hiff_pt z (hM _ hp z hz)).mp ((h z (hM _ hp z hz)).mp hz)
    · intro hz; exact (h z (hM _ hfpM z hz)).mpr ((hiff_pt z (hM _ hfpM z hz)).mpr hz)
  · rintro rfl z hzM
    exact (hiff_pt z hzM).symm

private theorem flatMemIn_iff {α G X Y : V}
    (oα : Ord α) (hω : omega V ∈ α) (hlim : ∀ ξ ∈ α, succ ξ ∈ α)
    (_hG : G ∈ vRank (succ (succ (succ α)))) :
    FlatMemIn (vRank (succ (succ (succ α)))) (vRank (succ α)) G X Y ↔
      X ∈ vRank (succ α) ∧ Y ∈ vRank (succ α) ∧ flatPairSub X Y ∈ G := by
  let M := vRank (succ (succ (succ α)))
  have o3 : Ord (succ (succ (succ α))) := oα.succ.succ.succ
  have hsub1 : vRank (succ α) ⊆ M :=
    vRank_mono_mem o3 (o3.mem_trans (self_mem_succ _) (self_mem_succ _))
  constructor
  · rintro ⟨hX, hY, p, hpM, hpG, hfp⟩
    have heq := (isFlatPairIn_iff oα hω hlim hX hY hpM).mp hfp
    exact ⟨hX, hY, heq ▸ hpG⟩
  · rintro ⟨hX, hY, hfpG⟩
    have hfpM : flatPairSub X Y ∈ M := hsub1 _ (flatPairSub_mem_vRank_succ oα hω hlim hX hY)
    exact ⟨hX, hY, flatPairSub X Y, hfpM, hfpG,
      (isFlatPairIn_iff oα hω hlim hX hY hfpM).mpr rfl⟩

/-! ## 6. `j` Fixing `vRank (succ α)` Under `Elementary V_{α+3} j` & `app j α = α` -/

private theorem opMemIn_iff {M r x y : V} (hM : TransSet M)
    (hx : x ∈ M) (hy : y ∈ M) (hr : r ∈ M) :
    OpMemIn M r x y ↔ op x y ∈ r := by
  constructor
  · rintro ⟨q, hqM, hqr, hop⟩
    have heq := isOpIn_mp hM hx hy hqM hop
    exact heq ▸ hqr
  · intro h
    exact ⟨op x y, hM _ hr _ h, h, isOpIn_mpr hM hx hy (hM _ hr _ h)⟩

private def IsVRankSeq (M α r : V) : Prop :=
  (∀ γ, γ ∈ α →
    (∃ y, y ∈ M ∧ OpMemIn M r γ y) ∧
    (∀ y1, y1 ∈ M → ∀ y2, y2 ∈ M → OpMemIn M r γ y1 → OpMemIn M r γ y2 → y1 = y2)) ∧
  (∀ γ, γ ∈ α → ∀ y, y ∈ M → OpMemIn M r γ y →
    (IsEmptyIn M γ → IsEmptyIn M y) ∧
    (∀ δ, δ ∈ γ → (∀ ξ, ξ ∈ γ → ξ ∈ δ ∨ ξ = δ) →
      ∀ w, w ∈ M → OpMemIn M r δ w → IsPowIn M w y) ∧
    ((∀ δ, δ ∈ γ → ∃ ξ, ξ ∈ γ ∧ δ ∈ ξ) →
      ∀ z, z ∈ M → (z ∈ y ↔ ∃ δ, δ ∈ γ ∧ ∃ w, w ∈ M ∧ OpMemIn M r δ w ∧ z ∈ w)))

private def IsVRankLim (M α r R : V) : Prop :=
  ∀ z, z ∈ M → (z ∈ R ↔ ∃ γ, γ ∈ α ∧ ∃ w, w ∈ M ∧ OpMemIn M r γ w ∧ z ∈ w)

private theorem vRank_succ_fixed_of_elementary {α j : V}
    (oα : Ord α) (hω : omega V ∈ α) (hlim : ∀ ξ ∈ α, succ ξ ∈ α)
    (ej : Elementary (vRank (succ (succ (succ α)))) j)
    (hjα : app j α = α) :
    app j (vRank (succ α)) = vRank (succ α) := by
  let M := vRank (succ (succ (succ α)))
  have o1 : Ord (succ α) := oα.succ
  have o2 : Ord (succ (succ α)) := o1.succ
  have o3 : Ord (succ (succ (succ α))) := o2.succ
  have hM : TransSet M := trans_vRank o3
  have hsub0 : vRank α ⊆ M :=
    vRank_mono_mem o3 (o3.mem_trans (self_mem_succ _)
      (o2.mem_trans (self_mem_succ _) (self_mem_succ _)))
  have hsub1 : vRank (succ α) ⊆ M :=
    vRank_mono_mem o3 (o3.mem_trans (self_mem_succ _) (self_mem_succ _))
  have hα_v1 : α ∈ vRank (succ α) := ord_mem_vRank o1 (self_mem_succ α)
  have hαM : α ∈ M := hsub1 _ hα_v1
  have hv0_v1 : vRank α ∈ vRank (succ α) := (mem_vRank_succ_iff oα).mpr fun _ h => h
  have hv0M : vRank α ∈ M := hsub1 _ hv0_v1
  have hv1_v2 : vRank (succ α) ∈ vRank (succ (succ α)) := (mem_vRank_succ_iff o1).mpr fun _ h => h
  have hv1M : vRank (succ α) ∈ M := vRank_mono_mem o3 (self_mem_succ _) _ hv1_v2
  let r : V := graph α vRank
  have hr_v1 : r ∈ vRank (succ α) := by
    refine (mem_vRank_succ_iff oα).mpr fun p hp => ?_
    obtain ⟨γ, hγ, rfl⟩ := (mem_graph (by definable)).mp hp
    exact vRank_limit_op oα hω hlim (ord_mem_vRank oα hγ) (vRank_mem_vRank oα hγ)
  have hrM : r ∈ M := hsub1 _ hr_v1
  have hr_op : ∀ γ y, γ ∈ α → y ∈ M → (OpMemIn M r γ y ↔ y = vRank γ) := by
    intro γ y hγ hyM
    rw [opMemIn_iff hM (hsub0 _ (ord_mem_vRank oα hγ)) hyM hrM]
    constructor
    · intro hp
      obtain ⟨γ', _, heq⟩ := (mem_graph (by definable)).mp hp
      obtain ⟨rfl, rfl⟩ := op_inj heq
      rfl
    · rintro rfl
      exact (mem_graph (by definable)).mpr ⟨γ, hγ, rfl⟩
  have hseq_r : IsVRankSeq M α r := by
    refine ⟨?_, ?_⟩
    · intro γ hγ
      have hvrM : vRank γ ∈ M := hsub0 _ (vRank_mem_vRank oα hγ)
      refine ⟨⟨vRank γ, hvrM, (hr_op γ (vRank γ) hγ hvrM).mpr rfl⟩, ?_⟩
      intro y1 hy1 y2 hy2 h1 h2
      rw [(hr_op γ y1 hγ hy1).mp h1, (hr_op γ y2 hγ hy2).mp h2]
    · intro γ hγ y hyM hγy
      have oγ : Ord γ := oα.mem hγ
      have hyv : y = vRank γ := (hr_op γ y hγ hyM).mp hγy
      subst hyv
      refine ⟨?_, ?_, ?_⟩
      · intro hem
        have hγ0 : γ = ∅ := (isEmptyIn_iff hM (hsub0 _ (ord_mem_vRank oα hγ))).mp hem
        subst hγ0
        rw [vRank_empty_local]
        exact fun z _ hz => not_mem_empty z hz
      · intro δ hδ hmax w hwM hδw
        have hδα : δ ∈ α := oα.mem_trans hγ hδ
        have hwv : w = vRank δ := (hr_op δ w hδα hwM).mp hδw
        subst hwv
        have hγeq : γ = succ δ := by
          apply ext; intro ξ; rw [mem_succ]; constructor
          · exact hmax ξ
          · rintro (h | rfl); exact oγ.mem_trans hδ h; exact hδ
        subst hγeq
        have hpowM : pow (vRank δ) ∈ M := by
          rw [← vRank_succ (oα.mem hδα)]; exact hsub0 _ (vRank_mem_vRank oα hγ)
        exact (isPowIn_iff hM (hsub0 _ (vRank_mem_vRank oα hγ)) hpowM).mpr (vRank_succ (oα.mem hδα))
      · intro hlimγ z _
        by_cases hγ0 : γ = ∅
        · subst hγ0
          rw [vRank_empty_local]
          constructor
          · intro hz; exact (not_mem_empty z hz).elim
          · rintro ⟨δ, hδ, _⟩; exact (not_mem_empty δ hδ).elim
        · have hlimγ' : ∀ δ, δ ∈ γ → succ δ ∈ γ := by
            intro δ hδ
            obtain ⟨ξ, hξ, hδξ⟩ := hlimγ δ hδ
            have oξ : Ord ξ := oγ.mem hξ
            have hs_sub : succ δ ⊆ ξ := fun u hu =>
              (mem_succ.mp hu).elim (fun h => oξ.mem_trans hδξ h) (fun h => h ▸ hδξ)
            rcases ((oγ.mem hδ).succ.subset_iff oξ).mp hs_sub with hm | heq
            · exact oγ.mem_trans hξ hm
            · exact heq ▸ hξ
          rw [vRank_limit_local oγ hlimγ', mem_un]
          constructor
          · rintro ⟨u, hu, hzu⟩
            obtain ⟨δ, hδ, rfl⟩ := (mem_repl (by definable)).mp hu
            have hδα : δ ∈ α := oα.mem_trans hγ hδ
            exact ⟨δ, hδ, vRank δ, hsub0 _ (vRank_mem_vRank oα hδα),
              (hr_op δ (vRank δ) hδα (hsub0 _ (vRank_mem_vRank oα hδα))).mpr rfl, hzu⟩
          · rintro ⟨δ, hδ, w, hwM, hδw, hzw⟩
            have hδα : δ ∈ α := oα.mem_trans hγ hδ
            have hwv : w = vRank δ := (hr_op δ w hδα hwM).mp hδw
            subst hwv
            exact ⟨vRank δ, (mem_repl (by definable)).mpr ⟨δ, hδ, rfl⟩, hzw⟩
  have dseq : LPred M (fun v : Option (Option Empty) → V => IsVRankSeq M (v (some none)) (v none)) :=
    LP_congr
      (LP_and
        (LP_ballT hM (some none) (LP_and
          (LP_ex (LP_opMemIn (some (some none)) (some none) none))
          (LP_all (LP_all (LP_imp
            (LP_opMemIn (some (some (some none))) (some (some none)) (some none))
            (LP_imp (LP_opMemIn (some (some (some none))) (some (some none)) none)
              (LP_eq (some none) none)))))))
        (LP_ballT hM (some none) (LP_all (LP_imp
          (LP_opMemIn (some (some none)) (some none) none)
          (LP_and
            (LP_imp (LP_isEmptyIn (some none)) (LP_isEmptyIn none))
            (LP_and
              (LP_ballT hM (some none) (LP_imp
                (LP_ballT hM (some (some none))
                  (LP_or (LP_mem none (some none)) (LP_eq none (some none))))
                (LP_all (LP_imp
                  (LP_opMemIn (some (some (some (some none)))) (some none) none)
                  (LP_isPowIn none (some (some none)))))))
              (LP_imp
                (LP_ballT hM (some none) (LP_bexT hM (some (some none)) (LP_mem (some none) none)))
                (LP_all (LP_iff (LP_mem none (some none))
                  (LP_bexT hM (some (some none))
                    (LP_ex (LP_and
                      (LP_opMemIn (some (some (some (some (some none))))) (some none) none)
                      (LP_mem (some (some none)) none)))))))))))))
      (fun v => by
        dsimp only [IsVRankSeq, extendEnv]
        rfl)
  have hseq_jr : IsVRankSeq M α (app j r) := by
    have := (LP_pres2 ej dseq hαM hrM).mp hseq_r
    rwa [hjα] at this
  have hjr_eq : ∀ γ, γ ∈ α → ∀ y, y ∈ M → (OpMemIn M (app j r) γ y ↔ y = vRank γ) := by
    refine oα.induction (fun γ => ∀ y, y ∈ M → (OpMemIn M (app j r) γ y ↔ y = vRank γ))
      (by unfold OpMemIn IsOpIn IsSingIn IsUpIn; definable) ?_
    intro γ hγ ih
    have oγ : Ord γ := oα.mem hγ
    obtain ⟨⟨y0, hy0M, hγy0⟩, huniq⟩ := hseq_jr.1 γ hγ
    have hy0_eq : y0 = vRank γ := by
      have hprops := hseq_jr.2 γ hγ y0 hy0M hγy0
      by_cases h0 : γ = ∅
      · subst h0
        have hy0_em := hprops.1 ((isEmptyIn_iff hM (hsub0 _ (ord_mem_vRank oα hγ))).mpr rfl)
        rw [vRank_empty_local]
        exact (isEmptyIn_iff hM hy0M).mp hy0_em
      · by_cases hsucc : ∃ δ, δ ∈ γ ∧ γ = succ δ
        · obtain ⟨δ, hδ, rfl⟩ := hsucc
          have hδα : δ ∈ α := oα.mem_trans hγ hδ
          have hvrδM : vRank δ ∈ M := hsub0 _ (vRank_mem_vRank oα hδα)
          have hδw : OpMemIn M (app j r) δ (vRank δ) := (ih δ hδ (vRank δ) hvrδM).mpr rfl
          have hmax : ∀ ξ, ξ ∈ succ δ → ξ ∈ δ ∨ ξ = δ := fun ξ hξ => mem_succ.mp hξ
          have hpow := hprops.2.1 δ hδ hmax (vRank δ) hvrδM hδw
          have hpowM : pow (vRank δ) ∈ M := by
            rw [← vRank_succ (oα.mem hδα)]; exact hsub0 _ (vRank_mem_vRank oα hγ)
          rw [vRank_succ (oα.mem hδα)]
          exact (isPowIn_iff hM hy0M hpowM).mp hpow
        · have hlimγ : ∀ δ, δ ∈ γ → succ δ ∈ γ := by
            intro δ hδ
            have hsγ : succ δ ⊆ γ := fun ξ hξ =>
              (mem_succ.mp hξ).elim (fun h => oγ.mem_trans hδ h) (fun h => h ▸ hδ)
            rcases ((oα.mem (oα.mem_trans hγ hδ)).succ.subset_iff oγ).mp hsγ with hm | heq
            · exact hm
            · exact (hsucc ⟨δ, hδ, heq.symm⟩).elim
          have hcof : ∀ δ, δ ∈ γ → ∃ ξ, ξ ∈ γ ∧ δ ∈ ξ :=
            fun δ hδ => ⟨succ δ, hlimγ δ hδ, self_mem_succ δ⟩
          have hlim_eq := hprops.2.2 hcof
          apply ext; intro z; rw [vRank_limit_local oγ hlimγ, mem_un]; constructor
          · intro hz
            obtain ⟨δ, hδ, w, hwM, hδw, hzw⟩ := (hlim_eq z (hM _ hy0M z hz)).mp hz
            have hwv : w = vRank δ := (ih δ hδ w hwM).mp hδw
            subst hwv
            exact ⟨vRank δ, (mem_repl (by definable)).mpr ⟨δ, hδ, rfl⟩, hzw⟩
          · rintro ⟨u, hu, hzu⟩
            obtain ⟨δ, hδ, rfl⟩ := (mem_repl (by definable)).mp hu
            have hδα : δ ∈ α := oα.mem_trans hγ hδ
            have hvrδM : vRank δ ∈ M := hsub0 _ (vRank_mem_vRank oα hδα)
            have hzM : z ∈ M := hM _ hvrδM z hzu
            exact (hlim_eq z hzM).mpr
              ⟨δ, hδ, vRank δ, hvrδM, (ih δ hδ (vRank δ) hvrδM).mpr rfl, hzu⟩
    intro y hyM
    constructor
    · intro hγy
      exact (huniq y hyM y0 hy0M hγy hγy0).trans hy0_eq
    · rintro rfl
      exact hy0_eq ▸ hγy0
  -- Transfer `vRank α = ⋃_{γ ∈ α} r(γ)`
  have hlim_r : IsVRankLim M α r (vRank α) := by
    intro z _
    rw [vRank_limit_local oα hlim, mem_un]
    constructor
    · rintro ⟨u, hu, hzu⟩
      obtain ⟨γ, hγ, rfl⟩ := (mem_repl (by definable)).mp hu
      have hvrM : vRank γ ∈ M := hsub0 _ (vRank_mem_vRank oα hγ)
      exact ⟨γ, hγ, vRank γ, hvrM, (hr_op γ (vRank γ) hγ hvrM).mpr rfl, hzu⟩
    · rintro ⟨γ, hγ, w, hwM, hγw, hzw⟩
      rw [(hr_op γ w hγ hwM).mp hγw] at hzw
      exact ⟨vRank γ, (mem_repl (by definable)).mpr ⟨γ, hγ, rfl⟩, hzw⟩
  have dlim : LPred M (fun v : Option (Option (Option Empty)) → V =>
      IsVRankLim M (v (some (some none))) (v (some none)) (v none)) :=
    LP_all (LP_iff (LP_mem none (some none))
      (LP_bexT hM (some (some (some none)))
        (LP_ex (LP_and (LP_opMemIn (some (some (some (some none)))) (some none) none)
          (LP_mem (some (some none)) none)))))
  have hlim_jr : IsVRankLim M α (app j r) (app j (vRank α)) := by
    have := (LP_pres3 ej dlim hαM hrM hv0M).mp hlim_r
    rwa [hjα] at this
  have hjv0 : app j (vRank α) = vRank α := by
    have hv0_eq : vRank α = un (repl α vRank) := vRank_limit_local oα hlim
    apply ext; intro z; constructor
    · intro hz
      obtain ⟨γ, hγ, w, hwM, hγw, hzw⟩ := (hlim_jr z (hM _ (ej.1.2 _ hv0M) z hz)).mp hz
      rw [(hjr_eq γ hγ w hwM).mp hγw] at hzw
      rw [hv0_eq, mem_un]
      exact ⟨vRank γ, (mem_repl (by definable)).mpr ⟨γ, hγ, rfl⟩, hzw⟩
    · intro hz
      rw [hv0_eq, mem_un] at hz
      obtain ⟨u, hu, hzu⟩ := hz
      obtain ⟨γ, hγ, rfl⟩ := (mem_repl (by definable)).mp hu
      have hvrM : vRank γ ∈ M := hsub0 _ (vRank_mem_vRank oα hγ)
      exact (hlim_jr z (hM _ hvrM z hzu)).mpr
        ⟨γ, hγ, vRank γ, hvrM, (hjr_eq γ hγ (vRank γ) hvrM).mpr rfl, hzu⟩
  -- Finally `vRank (succ α) = pow (vRank α)`
  have hpowM : pow (vRank α) ∈ M := by rw [← vRank_succ oα]; exact hv1M
  have hpow_r : IsPowIn M (vRank α) (vRank (succ α)) :=
    (isPowIn_iff hM hv1M hpowM).mpr (vRank_succ oα)
  have hpow_jr : IsPowIn M (vRank α) (app j (vRank (succ α))) := by
    have := (LP_pres2 ej (LP_isPowIn (some none) none) hv0M hv1M).mp hpow_r
    rwa [hjv0] at this
  exact ((isPowIn_iff hM (ej.1.2 _ hv1M) hpowM).mp hpow_jr).trans (vRank_succ oα).symm

/-! ## 7. `IsFunFlat`, `PreservesFormulaFlat`, & Elementarity Transfer -/

private def IsFunFlat (M V₁ G : V) : Prop :=
  ∀ X, X ∈ V₁ →
    (∃ Y, Y ∈ V₁ ∧ FlatMemIn M V₁ G X Y) ∧
    (∀ Y1, Y1 ∈ V₁ → ∀ Y2, Y2 ∈ V₁ →
      FlatMemIn M V₁ G X Y1 → FlatMemIn M V₁ G X Y2 → Y1 = Y2)

private theorem LP_isFunFlat {M : V} (hM : TransSet M) :
    LPred M (fun v : Option (Option Empty) → V => IsFunFlat M (v (some none)) (v none)) :=
  LP_ballT hM (some none) (LP_and
    (LP_bexT hM (some (some none)) (LP_flatMemIn (some (some (some none))) (some (some none)) (some none) none))
    (LP_ballT hM (some (some none)) (LP_ballT hM (some (some (some none)))
      (LP_imp (LP_flatMemIn (some (some (some (some none)))) (some (some (some none))) (some (some none)) (some none))
        (LP_imp (LP_flatMemIn (some (some (some (some none)))) (some (some (some none))) (some (some none)) none)
          (LP_eq (some none) none))))))

private theorem LP_sat_bounded {M : V} (hM : TransSet M) :
    ∀ {α β : Type} (ψ : Formula β) (V₁ : α) (u : β → α),
      LPred M (fun v : α → V => ψ.sat (v V₁) (fun a => v (u a)))
  | _, _, .eq a b, _, u => LP_eq (u a) (u b)
  | _, _, .mem a b, _, u => LP_mem (u a) (u b)
  | _, _, .neg a, V₁, u => LP_not (LP_sat_bounded hM a V₁ u)
  | _, _, .and a b, V₁, u => LP_and (LP_sat_bounded hM a V₁ u) (LP_sat_bounded hM b V₁ u)
  | _, _, .all a, V₁, u =>
      LP_congr
        (LP_ballT hM V₁ (LP_sat_bounded hM a (some V₁) (fun | none => none | some c => some (u c))))
        (fun v => forall_congr' fun x => imp_congr_right fun _ => by
          have heq : (fun c => extendEnv v x (match c with | none => none | some c => some (u c))) =
              extendEnv (fun c => v (u c)) x := by
            funext c; cases c <;> rfl
          rw [heq]; rfl)

private def ForallVarsFlat : (k : Nat) → {β : Type} → (M V₁ G : V) →
    (β → V) → (β → V) → ((AddVars k β → V) → (AddVars k β → V) → Prop) → Prop
  | 0, _, _, _, _, uL, uR, K => K uL uR
  | k + 1, _, M, V₁, G, uL, uR, K =>
      ∀ x, x ∈ V₁ → ∀ y, y ∈ V₁ → FlatMemIn M V₁ G x y →
        ForallVarsFlat k M V₁ G (extendEnv uL x) (extendEnv uR y) K

private theorem LP_forallVarsFlat {M : V} (hM : TransSet M) :
    ∀ (k : Nat) {α β : Type} (V₁ G : α)
      (φ : Formula (AddVars k β)) (uL uR : β → α),
      LPred M (fun v : α → V =>
        ForallVarsFlat k M (v V₁) (v G) (fun a => v (uL a)) (fun a => v (uR a))
          (fun wL wR => φ.sat (v V₁) wL ↔ φ.sat (v V₁) wR))
  | 0, _, _, V₁, _, φ, uL, uR =>
      LP_iff (LP_sat_bounded hM φ V₁ uL) (LP_sat_bounded hM φ V₁ uR)
  | k + 1, _, _, V₁, G, φ, uL, uR =>
      LP_congr
        (LP_ballT hM V₁ (LP_ballT hM (some V₁)
          (LP_imp (LP_flatMemIn (some (some V₁)) (some (some G)) (some none) none)
            (LP_forallVarsFlat hM k (some (some V₁)) (some (some G)) φ
              (fun | none => some none | some a => some (some (uL a)))
              (fun | none => none | some a => some (some (uR a)))))))
        (fun v => forall_congr' fun x => imp_congr_right fun _ =>
          forall_congr' fun y => imp_congr_right fun _ =>
            imp_congr_right fun _ => by
              have hL : (fun c => extendEnv (extendEnv v x) y
                  (match c with | none => some none | some a => some (some (uL a)))) =
                  extendEnv (fun a => v (uL a)) x := by
                funext c; cases c <;> rfl
              have hR : (fun c => extendEnv (extendEnv v x) y
                  (match c with | none => none | some a => some (some (uR a)))) =
                  extendEnv (fun a => v (uR a)) y := by
                funext c; cases c <;> rfl
              rw [hL, hR]; rfl)

private def PreservesFormulaFlat (k : Nat) (φ : Formula (AddVars k Empty)) (M V₁ G : V) : Prop :=
  ForallVarsFlat k M V₁ G Empty.elim Empty.elim (fun uL uR => φ.sat V₁ uL ↔ φ.sat V₁ uR)

private theorem forallVarsFlat_iff_bounded {M V₁ G p : V}
    (hflat : ∀ X Y, FlatMemIn M V₁ G X Y ↔ X ∈ V₁ ∧ Y ∈ V₁ ∧ op X Y ∈ p) :
    ∀ (k : Nat) {β : Type} (uL uR : β → V)
      (K : (AddVars k β → V) → (AddVars k β → V) → Prop),
      ForallVarsFlat k M V₁ G uL uR K ↔ ForallVarsBounded k V₁ V₁ p uL uR K
  | 0, _, _, _, _ => Iff.rfl
  | k + 1, _, uL, uR, K => by
      simp only [ForallVarsFlat, ForallVarsBounded]
      refine forall_congr' fun x => imp_congr_right fun hx =>
        forall_congr' fun y => imp_congr_right fun hy => ?_
      rw [hflat x y]
      exact ⟨fun h hop => (forallVarsFlat_iff_bounded hflat k _ _ _).mp (h ⟨hx, hy, hop⟩),
             fun h ⟨_, _, hop⟩ => (forallVarsFlat_iff_bounded hflat k _ _ _).mpr (h hop)⟩

/-- **Main Flat-Graph Elementarity Transfer Theorem:**
    For any limit ordinal `α > ω`, any `j : V_{α+3} ≺ V_{α+3}` fixing `α`, and any
    elementary embedding `f : V_{α+1} ≺ V_{α+1}`, decoding `j(flatGraphSucc α f)` yields
    a genuine metatheoretic elementary embedding `V_{α+1} ≺ V_{α+1}`! -/
theorem elementary_decodeFlatGraphSucc_of_elementary
    {α j f : V}
    (oα : Ord α) (hω : omega V ∈ α) (hlim : ∀ ξ ∈ α, succ ξ ∈ α)
    (ej : Elementary (vRank (succ (succ (succ α)))) j)
    (hjα : app j α = α)
    (hf : IsFun f (vRank (succ α)) (vRank (succ α)))
    (ef : Elementary (vRank (succ α)) f) :
    Elementary (vRank (succ α)) (decodeFlatGraphSucc α (app j (flatGraphSucc α f))) := by
  let M := vRank (succ (succ (succ α)))
  let V₁ := vRank (succ α)
  let G := flatGraphSucc α f
  have o1 : Ord (succ α) := oα.succ
  have o2 : Ord (succ (succ α)) := o1.succ
  have o3 : Ord (succ (succ (succ α))) := o2.succ
  have hM : TransSet M := trans_vRank o3
  have hv1M : V₁ ∈ M :=
    vRank_mono_mem o3 (self_mem_succ _) _ ((mem_vRank_succ_iff o1).mpr fun _ h => h)
  have hGM : G ∈ M :=
    vRank_mono_mem o3 (self_mem_succ _) _ (flatGraphSucc_mem_vRank_succ_succ oα hω hlim hf)
  have hjG_M : app j G ∈ M := ej.1.2 _ hGM
  have hjV₁ : app j V₁ = V₁ := vRank_succ_fixed_of_elementary oα hω hlim ej hjα
  have hflat_G : ∀ X Y, FlatMemIn M V₁ G X Y ↔ X ∈ V₁ ∧ Y ∈ V₁ ∧ op X Y ∈ f := by
    intro X Y
    rw [flatMemIn_iff oα hω hlim hGM, ← op_mem_decodeFlatGraphSucc,
        decodeFlatGraphSucc_flatGraphSucc oα hf]
    constructor
    · intro h
      have hinv := isFun_mem_inv hf h
      exact ⟨hinv.1, hinv.2 ▸ hf.2 X hinv.1, h⟩
    · exact fun h => h.2.2
  have hfun_G : IsFunFlat M V₁ G := by
    intro X hX
    have hfX : op X (app f X) ∈ f := isFun_op_mem hf hX
    refine ⟨⟨app f X, hf.2 X hX, (hflat_G X (app f X)).mpr ⟨hX, hf.2 X hX, hfX⟩⟩, ?_⟩
    intro Y1 _ Y2 _ h1 h2
    have e1 := (isFun_mem_inv hf ((hflat_G X Y1).mp h1).2.2).2
    have e2 := (isFun_mem_inv hf ((hflat_G X Y2).mp h2).2.2).2
    rw [← e1, e2]
  have hfun_jG : IsFunFlat M V₁ (app j G) := by
    have := (LP_pres2 ej (LP_isFunFlat hM) hv1M hGM).mp hfun_G
    rwa [hjV₁] at this
  let f' := decodeFlatGraphSucc α (app j G)
  have hflat_jG : ∀ X Y, FlatMemIn M V₁ (app j G) X Y ↔ X ∈ V₁ ∧ Y ∈ V₁ ∧ op X Y ∈ f' := by
    intro X Y
    rw [flatMemIn_iff oα hω hlim hjG_M, op_mem_decodeFlatGraphSucc]
    exact ⟨fun ⟨hX, hY, h⟩ => ⟨hX, hY, hX, hY, h⟩, fun ⟨hX, hY, _, _, h⟩ => ⟨hX, hY, h⟩⟩
  have hf'_app_eq : ∀ X Y, X ∈ V₁ → Y ∈ V₁ → op X Y ∈ f' → app f' X = Y := by
    intro X Y hX hY hop
    have hXY : FlatMemIn M V₁ (app j G) X Y := (hflat_jG X Y).mpr ⟨hX, hY, hop⟩
    have huniq : ∀ z, op X z ∈ f' ↔ z = Y := fun z => by
      constructor
      · intro hz
        obtain ⟨_, hZ, hzG⟩ := op_mem_decodeFlatGraphSucc.mp hz
        exact (hfun_jG X hX).2 z hZ Y hY
          ((flatMemIn_iff oα hω hlim hjG_M).mpr ⟨hX, hZ, hzG⟩) hXY
      · rintro rfl; exact hop
    exact desc_eq hop (fun z hz => (huniq z).mp hz)
  have hf'_eq : f' = graph V₁ (app f') := by
    apply ext; intro p; constructor
    · intro hp
      obtain ⟨X, hX, Y, hY, rfl, hfpG⟩ := mem_decodeFlatGraphSucc.mp hp
      have happ := hf'_app_eq X Y hX hY hp
      exact (mem_graph (by definable)).mpr ⟨X, hX, by rw [happ]⟩
    · intro hp
      obtain ⟨X, hX, rfl⟩ := (mem_graph (by definable)).mp hp
      obtain ⟨⟨Y, hY, hXY⟩, _⟩ := hfun_jG X hX
      have hmem : op X Y ∈ f' :=
        op_mem_decodeFlatGraphSucc.mpr ((flatMemIn_iff oα hω hlim hjG_M).mp hXY)
      have happ := hf'_app_eq X Y hX hY hmem
      rwa [happ]
  have hf'_fun : IsFun f' V₁ V₁ := by
    refine ⟨hf'_eq, fun X hX => ?_⟩
    obtain ⟨⟨Y, hY, hXY⟩, _⟩ := hfun_jG X hX
    have hmem : op X Y ∈ f' :=
      op_mem_decodeFlatGraphSucc.mpr ((flatMemIn_iff oα hω hlim hjG_M).mp hXY)
    rwa [hf'_app_eq X Y hX hY hmem]
  refine (elemEmb_iff_isFun_and_preservesFormula).mpr ⟨hf'_fun, fun k φ => ?_⟩
  have hpres_f : PreservesFormula k φ V₁ V₁ f :=
    (elemEmb_iff_isFun_and_preservesFormula.mp ef.toElemEmb).2 k φ
  have hpres_G : PreservesFormulaFlat k φ M V₁ G :=
    (forallVarsFlat_iff_bounded hflat_G k Empty.elim Empty.elim _).mpr hpres_f
  have dpres : LPred M (fun v : Option (Option Empty) → V =>
      PreservesFormulaFlat k φ M (v (some none)) (v none)) :=
    LP_congr (LP_forallVarsFlat hM k (some none) none φ Empty.elim Empty.elim)
      (fun v => by
        have he : (fun a : Empty => v a.elim) = Empty.elim := funext fun a => a.elim
        rw [he]; rfl)
  have hpres_jG : PreservesFormulaFlat k φ M V₁ (app j G) := by
    have := (LP_pres2 ej dpres hv1M hGM).mp hpres_G
    rwa [hjV₁] at this
  exact (forallVarsFlat_iff_bounded hflat_jG k Empty.elim Empty.elim _).mp hpres_jG


/-! ## 5. Full `ω^V`-Orbit Closure: `flatLaverOrbit` Elementarity, Critical Climb, & Dedekind-Injectivity -/

theorem decodeFlatGraphSucc_df {Γ : Ctx V} {α G : Γ.I → V} (dα : DT Γ α) (dG : DT Γ G) :
    DT Γ (fun i => decodeFlatGraphSucc (α i) (G i)) := by
  unfold decodeFlatGraphSucc flatPairSub; definable

/-- Under `j : V_{α+3} ≺ V_{α+3}` fixing limit `α > ω`, if `G ∈ V_{α+2}` decodes to a function
    `f := decodeFlatGraphSucc α G : V_{α+1} → V_{α+1}` with `CriticalAt f c` (`c ∈ α`), then
    `app j G ∈ V_{α+2}` and `f' := decodeFlatGraphSucc α (app j G)` satisfies
    `IsFun f' (vRank (succ α)) (vRank (succ α)) → CriticalAt f' (app j c)`. -/
theorem criticalAt_decodeFlatGraphSucc_push
    {α j G c : V}
    (oα : Ord α) (hω : omega V ∈ α) (hlim : ∀ ξ ∈ α, succ ξ ∈ α)
    (ej : Elementary (vRank (succ (succ (succ α)))) j)
    (hjα : app j α = α)
    (hG : G ∈ vRank (succ (succ α)))
    (hc : c ∈ α)
    (hf : IsFun (decodeFlatGraphSucc α G) (vRank (succ α)) (vRank (succ α)))
    (hcrit : CriticalAt (decodeFlatGraphSucc α G) c)
    (hf' : IsFun (decodeFlatGraphSucc α (app j G)) (vRank (succ α)) (vRank (succ α))) :
    CriticalAt (decodeFlatGraphSucc α (app j G)) (app j c) := by
  let M := vRank (succ (succ (succ α)))
  let V₁ := vRank (succ α)
  have o1 : Ord (succ α) := oα.succ
  have o2 : Ord (succ (succ α)) := o1.succ
  have o3 : Ord (succ (succ (succ α))) := o2.succ
  have hM : TransSet M := trans_vRank o3
  have hv1M : V₁ ∈ M :=
    vRank_mono_mem o3 (self_mem_succ _) _ ((mem_vRank_succ_iff o1).mpr fun _ h => h)
  have hGM : G ∈ M := vRank_mono_mem o3 (self_mem_succ _) _ hG
  have hjG_M : app j G ∈ M := ej.1.2 _ hGM
  have hjV₁ : app j V₁ = V₁ := vRank_succ_fixed_of_elementary oα hω hlim ej hjα
  have hαM : α ∈ M :=
    ord_mem_vRank o3 (o3.mem_trans (mem_succ.mpr (.inl (self_mem_succ (succ α)))) (self_mem_succ α))
  have hcM : c ∈ M := hM _ hαM _ hc
  have hjc_α : app j c ∈ α := by
    have := (ej.toElemEmb.preserves hcM hαM).mp hc
    rwa [hjα] at this
  have ho_jc : Ord (app j c) := oα.mem hjc_α
  let CritFlatP : V → V → V → Prop := fun c₀ V₁' G' =>
    (∀ x, x ∈ c₀ → FlatMemIn M V₁' G' x x) ∧ ¬ FlatMemIn M V₁' G' c₀ c₀
  have dCrit : LPred M (fun v : Option (Option (Option Empty)) → V =>
      CritFlatP (v (some (some none))) (v (some none)) (v none)) :=
    LP_and
      (LP_ballT hM (some (some none)) (LP_flatMemIn (some (some none)) (some none) none none))
      (LP_not (LP_flatMemIn (some none) none (some (some none)) (some (some none))))
  have hflat_G : ∀ X Y, FlatMemIn M V₁ G X Y ↔ X ∈ V₁ ∧ Y ∈ V₁ ∧ op X Y ∈ decodeFlatGraphSucc α G := by
    intro X Y
    rw [flatMemIn_iff oα hω hlim hGM, op_mem_decodeFlatGraphSucc]
    exact ⟨fun ⟨hX, hY, h⟩ => ⟨hX, hY, hX, hY, h⟩, fun ⟨hX, hY, _, _, h⟩ => ⟨hX, hY, h⟩⟩
  have hflat_jG : ∀ X Y, FlatMemIn M V₁ (app j G) X Y ↔ X ∈ V₁ ∧ Y ∈ V₁ ∧ op X Y ∈ decodeFlatGraphSucc α (app j G) := by
    intro X Y
    rw [flatMemIn_iff oα hω hlim hjG_M, op_mem_decodeFlatGraphSucc]
    exact ⟨fun ⟨hX, hY, h⟩ => ⟨hX, hY, hX, hY, h⟩, fun ⟨hX, hY, _, _, h⟩ => ⟨hX, hY, h⟩⟩
  have hCrit_in : CritFlatP c V₁ G := by
    refine ⟨fun x hxc => ?_, fun hcc => ?_⟩
    · have hxV₁ : x ∈ V₁ := ord_mem_vRank o1 (mem_succ.mpr (.inl (oα.mem_trans hc hxc)))
      exact (hflat_G x x).mpr ⟨hxV₁, hxV₁, (isFun_op_mem hf hxV₁) |> fun h => by
        rwa [hcrit.2.2 x hxc] at h⟩
    · have hop := ((hflat_G c c).mp hcc).2.2
      exact hcrit.2.1 (isFun_mem_inv hf hop).2
  obtain ⟨ψ, hψ⟩ := dCrit
  let v0 : Option (Option (Option Empty)) → V
    | none => G
    | some none => V₁
    | some (some none) => c
    | some (some (some e)) => e.elim
  have hv0 : ∀ i, v0 i ∈ M
    | none => hGM
    | some none => hv1M
    | some (some none) => hcM
    | some (some (some e)) => e.elim
  have hsat0 : ψ.sat M v0 := (hψ v0 hv0).mpr hCrit_in
  have hsat1 : ψ.sat M (fun i => app j (v0 i)) := (ej.2 ψ v0 hv0).mp hsat0
  have hv1_in : ∀ i, app j (v0 i) ∈ M := fun i => ej.1.2 _ (hv0 i)
  have hCrit_out : CritFlatP (app j c) (app j V₁) (app j G) := (hψ _ hv1_in).mp hsat1
  rw [hjV₁] at hCrit_out
  refine ⟨ho_jc, ?_, fun x hxj => ?_⟩
  · intro heq
    have hjc_V₁ : app j c ∈ V₁ := ord_mem_vRank o1 (mem_succ.mpr (.inl hjc_α))
    have hop : op (app j c) (app j c) ∈ decodeFlatGraphSucc α (app j G) := by
      have h0 := isFun_op_mem hf' hjc_V₁
      rwa [heq] at h0
    exact hCrit_out.2 ((hflat_jG (app j c) (app j c)).mpr ⟨hjc_V₁, hjc_V₁, hop⟩)
  · have hop := ((hflat_jG x x).mp (hCrit_out.1 x hxj)).2.2
    exact (isFun_mem_inv hf' hop).2

/-- **Full Internal Laver Self-Application Orbit Theorem Inside `V_{λ+3}` (`vLambdaPlusThree_flatLaverOrbit_elementary_and_injective`):**
    Under nontrivial `Elementary (vRank (succ (succ (succ lam)))) j` with limit `lam > ω`,
    the flat-coded `ω^V`-orbit `flatLaverOrbit := iterOrdSeq j (flatGraphSucc lam (graph (vRank (succ lam)) (app j)))`
    maps `omega V` into `vRank (succ (succ lam))` (`⊆ V_{λ+3}`), every decoded member `m ∈ omega V` is a
    **genuine full metatheoretic `Elementary (vRank (succ lam))`** (`I_1(λ)` witness!) with strictly
    climbing critical point `CriticalAt _ (app critSeq m)`, and `flatLaverOrbit` is strictly
    Dedekind-injective (`m ≠ n → app flatLaverOrbit m ≠ app flatLaverOrbit n`) with Dedekind proper-subset
    self-shift `app flatLaverOrbit (succ m) ≠ app flatLaverOrbit ∅`! -/
theorem vLambdaPlusThree_flatLaverOrbit_elementary_and_injective
    {lam j : V}
    (olam : Ord lam) (hω : omega V ∈ lam) (hlim : ∀ ξ ∈ lam, succ ξ ∈ lam)
    (ej : Elementary (vRank (succ (succ (succ lam)))) j)
    (hnt : ∃ x, x ∈ vRank (succ (succ (succ lam))) ∧ app j x ≠ x) :
    ∃ κ, κ ∈ lam ∧ CriticalAt j κ ∧
      let j₁ := graph (vRank (succ lam)) (app j)
      let G₀ := flatGraphSucc lam j₁
      let orb := iterOrdSeq j G₀
      let critSeq := iterOrdSeq j κ
      G₀ ∈ vRank (succ (succ lam)) ∧
      IsFun orb (omega V) (vRank (succ (succ lam))) ∧
      (∀ m, m ∈ omega V →
        Elementary (vRank (succ lam)) (decodeFlatGraphSucc lam (app orb m)) ∧
        CriticalAt (decodeFlatGraphSucc lam (app orb m)) (app critSeq m)) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app orb m = app orb n → m = n) ∧
      (∀ m, m ∈ omega V → app orb (succ m) ≠ app orb ∅) := by
  obtain ⟨_, _, hjlam, hjV2, _, _, _, ej₁, _, _, _, _⟩ :=
    _root_.Bk.vPlusThree_auto_fixes_top_ranks_and_restricts olam hω hlim ej
  obtain ⟨κ, hκl, cκ, _, _, _, hseq, _, _, _, _, _⟩ :=
    _root_.Bk.vPlusThree_internal_laver_orbit_and_crit_tower olam hω hlim ej hnt
  let j₁ := graph (vRank (succ lam)) (app j)
  let G₀ := flatGraphSucc lam j₁
  let orb := iterOrdSeq j G₀
  let critSeq := iterOrdSeq j κ
  have hG₀_in : G₀ ∈ vRank (succ (succ lam)) :=
    flatGraphSucc_mem_vRank_succ_succ olam hω hlim ej₁.1
  have o3 : Ord (succ (succ (succ lam))) := olam.succ.succ.succ
  have hV2_M : vRank (succ (succ lam)) ∈ vRank (succ (succ (succ lam))) :=
    vRank_mem_vRank o3 (self_mem_succ (succ (succ lam)))
  have hM : TransSet (vRank (succ (succ (succ lam)))) := trans_vRank o3
  have hj_V2 : ∀ G, G ∈ vRank (succ (succ lam)) → app j G ∈ vRank (succ (succ lam)) := by
    intro G hG
    have hGM : G ∈ vRank (succ (succ (succ lam))) := hM _ hV2_M G hG
    have h1 := (ej.toElemEmb.preserves hGM hV2_M).mp hG
    rwa [hjV2] at h1
  have dj : T₁ (app j) := by definable
  have horb_in : ∀ m, m ∈ omega V → app orb m ∈ vRank (succ (succ lam)) :=
    omegaRec_closed dj hG₀_in hj_V2
  have horb_fun : IsFun orb (omega V) (vRank (succ (succ lam))) :=
    omegaRec_fun dj hG₀_in hj_V2
  have hdec0 : decodeFlatGraphSucc lam (app orb ∅) = j₁ := by
    have h0 : app orb ∅ = G₀ := omegaRec_zero dj
    rw [h0]
    exact decodeFlatGraphSucc_flatGraphSucc olam ej₁.1
  have hcrit0_eq : app critSeq ∅ = κ := omegaRec_zero dj
  have hj₁_crit : CriticalAt j₁ κ :=
    ⟨cκ.1,
     by rw [app_graph (by definable) (ord_mem_vRank olam.succ (mem_succ.mpr (.inl hκl)))]; exact cκ.2.1,
     fun x hx => by
       rw [app_graph (by definable) (ord_mem_vRank olam.succ (mem_succ.mpr (.inl (olam.mem_trans hκl hx))))]
       exact cκ.2.2 x hx⟩
  have horb_isFun : ∀ m, m ∈ omega V →
      IsFun (decodeFlatGraphSucc lam (app orb m)) (vRank (succ lam)) (vRank (succ lam)) := by
    have dF : D₁ (fun m => IsFun (decodeFlatGraphSucc lam (app orb m)) (vRank (succ lam)) (vRank (succ lam))) := by
      unfold IsFun orb iterOrdSeq decodeFlatGraphSucc flatPairSub; definable
    refine omega_induction _ dF ?_ ?_
    · rw [hdec0]; exact ej₁.1
    · intro m hm ih
      have hstep : app orb (succ m) = app j (app orb m) := omegaRec_succ dj hm
      rw [hstep]
      let M := vRank (succ (succ (succ lam)))
      let V₁ := vRank (succ lam)
      let Gm := app orb m
      have hGm_M : Gm ∈ M := hM _ hV2_M _ (horb_in m hm)
      have hjGm_M : app j Gm ∈ M := ej.1.2 _ hGm_M
      have hv1M : V₁ ∈ M :=
        vRank_mono_mem o3 (self_mem_succ _) _ ((mem_vRank_succ_iff olam.succ).mpr fun _ h => h)
      have hjV₁ : app j V₁ = V₁ := vRank_succ_fixed_of_elementary olam hω hlim ej hjlam
      have hfun_Gm : IsFunFlat M V₁ Gm := by
        intro X hX
        have hop : op X (app (decodeFlatGraphSucc lam Gm) X) ∈ decodeFlatGraphSucc lam Gm :=
          isFun_op_mem ih hX
        have hfl := (op_mem_decodeFlatGraphSucc.mp hop).2.2
        refine ⟨⟨app (decodeFlatGraphSucc lam Gm) X, ih.2 X hX,
          (flatMemIn_iff olam hω hlim hGm_M).mpr ⟨hX, ih.2 X hX, hfl⟩⟩, ?_⟩
        intro Y1 _ Y2 _ h1 h2
        have e1 := (isFun_mem_inv ih (op_mem_decodeFlatGraphSucc.mpr ((flatMemIn_iff olam hω hlim hGm_M).mp h1))).2
        have e2 := (isFun_mem_inv ih (op_mem_decodeFlatGraphSucc.mpr ((flatMemIn_iff olam hω hlim hGm_M).mp h2))).2
        rw [← e1, e2]
      have hfun_jGm : IsFunFlat M V₁ (app j Gm) := by
        have := (LP_pres2 ej (LP_isFunFlat hM) hv1M hGm_M).mp hfun_Gm
        rwa [hjV₁] at this
      let f' := decodeFlatGraphSucc lam (app j Gm)
      have hf'_app_eq : ∀ X Y, X ∈ V₁ → Y ∈ V₁ → op X Y ∈ f' → app f' X = Y := by
        intro X Y hX hY hop
        have hXY : FlatMemIn M V₁ (app j Gm) X Y :=
          (flatMemIn_iff olam hω hlim hjGm_M).mpr (op_mem_decodeFlatGraphSucc.mp hop)
        exact desc_eq hop (fun z hz => by
          obtain ⟨_, hZ, hzG⟩ := op_mem_decodeFlatGraphSucc.mp hz
          exact (hfun_jGm X hX).2 z hZ Y hY
            ((flatMemIn_iff olam hω hlim hjGm_M).mpr ⟨hX, hZ, hzG⟩) hXY)
      refine ⟨ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩, fun X hX => ?_⟩
      · obtain ⟨X, hX, Y, hY, rfl, _⟩ := mem_decodeFlatGraphSucc.mp hp
        exact (mem_graph (by definable)).mpr ⟨X, hX, by rw [hf'_app_eq X Y hX hY hp]⟩
      · obtain ⟨X, hX, rfl⟩ := (mem_graph (by definable)).mp hp
        obtain ⟨⟨Y, hY, hXY⟩, _⟩ := hfun_jGm X hX
        have hmem : op X Y ∈ f' :=
          op_mem_decodeFlatGraphSucc.mpr ((flatMemIn_iff olam hω hlim hjGm_M).mp hXY)
        rwa [hf'_app_eq X Y hX hY hmem]
      · obtain ⟨⟨Y, hY, hXY⟩, _⟩ := hfun_jGm X hX
        have hmem : op X Y ∈ f' :=
          op_mem_decodeFlatGraphSucc.mpr ((flatMemIn_iff olam hω hlim hjGm_M).mp hXY)
        rwa [hf'_app_eq X Y hX hY hmem]
  have horb_pres : ∀ (k : Nat) (φ : Formula (AddVars k Empty)),
      ∀ m, m ∈ omega V →
        PreservesFormula k φ (vRank (succ lam)) (vRank (succ lam)) (decodeFlatGraphSucc lam (app orb m)) := by
    intro k φ
    have dP : D₁ (fun m => PreservesFormula k φ (vRank (succ lam)) (vRank (succ lam))
        (decodeFlatGraphSucc lam (app orb m))) := by
      intro Γ x dx
      have d1 : DT Γ (fun i => decodeFlatGraphSucc lam (app orb (x i))) := by
        unfold orb iterOrdSeq; exact decodeFlatGraphSucc_df (by definable) (by definable)
      exact preservesFormula_df k φ (by definable) (by definable) d1
    refine omega_induction _ dP ?_ ?_
    · rw [hdec0]
      exact (elemEmb_iff_isFun_and_preservesFormula.mp ej₁.toElemEmb).2 k φ
    · intro m hm ih
      have hstep : app orb (succ m) = app j (app orb m) := omegaRec_succ dj hm
      rw [hstep]
      let M := vRank (succ (succ (succ lam)))
      let V₁ := vRank (succ lam)
      let Gm := app orb m
      have hGm_M : Gm ∈ M := hM _ hV2_M _ (horb_in m hm)
      have hjGm_M : app j Gm ∈ M := ej.1.2 _ hGm_M
      have hv1M : V₁ ∈ M :=
        vRank_mono_mem o3 (self_mem_succ _) _ ((mem_vRank_succ_iff olam.succ).mpr fun _ h => h)
      have hjV₁ : app j V₁ = V₁ := vRank_succ_fixed_of_elementary olam hω hlim ej hjlam
      have hflat_Gm : ∀ X Y, FlatMemIn M V₁ Gm X Y ↔ X ∈ V₁ ∧ Y ∈ V₁ ∧ op X Y ∈ decodeFlatGraphSucc lam Gm := by
        intro X Y
        rw [flatMemIn_iff olam hω hlim hGm_M, op_mem_decodeFlatGraphSucc]
        exact ⟨fun ⟨hX, hY, h⟩ => ⟨hX, hY, hX, hY, h⟩, fun ⟨hX, hY, _, _, h⟩ => ⟨hX, hY, h⟩⟩
      have hflat_jGm : ∀ X Y, FlatMemIn M V₁ (app j Gm) X Y ↔ X ∈ V₁ ∧ Y ∈ V₁ ∧ op X Y ∈ decodeFlatGraphSucc lam (app j Gm) := by
        intro X Y
        rw [flatMemIn_iff olam hω hlim hjGm_M, op_mem_decodeFlatGraphSucc]
        exact ⟨fun ⟨hX, hY, h⟩ => ⟨hX, hY, hX, hY, h⟩, fun ⟨hX, hY, _, _, h⟩ => ⟨hX, hY, h⟩⟩
      have hpres_G : PreservesFormulaFlat k φ M V₁ Gm :=
        (forallVarsFlat_iff_bounded hflat_Gm k Empty.elim Empty.elim _).mpr ih
      have dpres : LPred M (fun v : Option (Option Empty) → V =>
          PreservesFormulaFlat k φ M (v (some none)) (v none)) :=
        LP_congr (LP_forallVarsFlat hM k (some none) none φ Empty.elim Empty.elim)
          (fun v => by
            have he : (fun a : Empty => v a.elim) = Empty.elim := funext fun a => a.elim
            rw [he]; rfl)
      have hpres_jG : PreservesFormulaFlat k φ M V₁ (app j Gm) := by
        have := (LP_pres2 ej dpres hv1M hGm_M).mp hpres_G
        rwa [hjV₁] at this
      exact (forallVarsFlat_iff_bounded hflat_jGm k Empty.elim Empty.elim _).mp hpres_jG
  have horb_crit : ∀ m, m ∈ omega V →
      CriticalAt (decodeFlatGraphSucc lam (app orb m)) (app critSeq m) := by
    have dC : D₁ (fun m => CriticalAt (decodeFlatGraphSucc lam (app orb m)) (app critSeq m)) := by
      unfold CriticalAt orb critSeq iterOrdSeq decodeFlatGraphSucc flatPairSub; definable
    refine omega_induction _ dC ?_ ?_
    · rw [hdec0, hcrit0_eq]; exact hj₁_crit
    · intro m hm ih
      have hstep1 : app orb (succ m) = app j (app orb m) := omegaRec_succ dj hm
      have hstep2 : app critSeq (succ m) = app j (app critSeq m) := omegaRec_succ dj hm
      have hfn_next : IsFun (decodeFlatGraphSucc lam (app j (app orb m))) (vRank (succ lam)) (vRank (succ lam)) := by
        rw [← hstep1]; exact horb_isFun (succ m) (succ_mem_omega hm)
      rw [hstep1, hstep2]
      exact criticalAt_decodeFlatGraphSucc_push olam hω hlim ej hjlam
        (horb_in m hm) (hseq m hm).2.2.2 (horb_isFun m hm) ih hfn_next
  have horb_elem_all : ∀ m, m ∈ omega V →
      Elementary (vRank (succ lam)) (decodeFlatGraphSucc lam (app orb m)) ∧
      CriticalAt (decodeFlatGraphSucc lam (app orb m)) (app critSeq m) := by
    intro m hm
    exact ⟨elemEmb_iff_isFun_and_preservesFormula.mpr
      ⟨horb_isFun m hm, fun k φ => horb_pres k φ m hm⟩, horb_crit m hm⟩
  have hcrit_mono : ∀ a, a ∈ omega V → ∀ b, b ∈ omega V → a ∈ b →
      app critSeq a ∈ app critSeq b := by
    intro a ha
    apply omega_induction (fun b => a ∈ b → app critSeq a ∈ app critSeq b)
      (by unfold critSeq iterOrdSeq; definable)
    · intro h; exact (not_mem_empty a h).elim
    · intro b hb ih hab
      rcases mem_succ.mp hab with hlt | rfl
      · exact (hseq (succ b) (succ_mem_omega hb)).1.mem_trans (hseq b hb).2.1 (ih hlt)
      · exact (hseq a ha).2.1
  have horb_inj : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app orb m = app orb n → m = n := by
    intro m hm n hn heq
    have hcm := horb_crit m hm
    have hcn : CriticalAt (decodeFlatGraphSucc lam (app orb m)) (app critSeq n) := by
      rw [heq]; exact horb_crit n hn
    have hceq : app critSeq m = app critSeq n := _root_.Bk.criticalAt_unique hcm hcn
    rcases (ord_of_mem_omega hm).trichotomy (ord_of_mem_omega hn) with hlt | h | hgt
    · exact (mem_not_self (app critSeq n) (hceq ▸ hcrit_mono m hm n hn hlt)).elim
    · exact h
    · exact (mem_not_self (app critSeq m) (hceq.symm ▸ hcrit_mono n hn m hm hgt)).elim
  have horb_shift : ∀ m, m ∈ omega V → app orb (succ m) ≠ app orb ∅ := by
    intro m hm heq
    have h := horb_inj (succ m) (succ_mem_omega hm) ∅ empty_mem_omega heq
    exact not_mem_empty m (h ▸ self_mem_succ m)
  exact ⟨κ, hκl, cκ, hG₀_in, horb_fun, horb_elem_all, horb_inj, horb_shift⟩

end
end FlatGraphTransfer

/-! ## Section 5: End-to-End First-Order `ModelsZFAxioms` Lifts -/

theorem ModelsZFAxioms.elementary_vRank_eq_id_of_ord_fixed
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {β j : V}, Ord β → Elementary (vRank β) j →
      (∀ ξ, ξ ∈ β → app j ξ = ξ) → ∀ x, x ∈ vRank β → app j x = x := by
  letI := m.modelsZF.interface
  intro β j oβ ej hfix
  exact _root_.Bk.elementary_vRank_eq_id_of_ord_fixed oβ ej hfix

theorem ModelsZFAxioms.nontrivial_elementary_vRank_exists_criticalAt
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {β j : V}, Ord β → Elementary (vRank β) j →
      (∃ x, x ∈ vRank β ∧ app j x ≠ x) →
      ∃ κ, κ ∈ β ∧ CriticalAt j κ ∧ ∀ κ', CriticalAt j κ' → κ' = κ := by
  letI := m.modelsZF.interface
  intro β j oβ ej hnt
  exact _root_.Bk.nontrivial_elementary_vRank_exists_criticalAt oβ ej hnt

theorem ModelsZFAxioms.vPlusThree_auto_fixes_top_ranks_and_restricts
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {α j : V}, Ord α → omega V ∈ α → (∀ γ, γ ∈ α → succ γ ∈ α) →
      Elementary (vRank (succ (succ (succ α)))) j →
      app j (succ (succ α)) = succ (succ α) ∧
      app j (succ α) = succ α ∧
      app j α = α ∧
      app j (vRank (succ (succ α))) = vRank (succ (succ α)) ∧
      app j (vRank (succ α)) = vRank (succ α) ∧
      app j (vRank α) = vRank α ∧
      Elementary (vRank (succ (succ α))) (graph (vRank (succ (succ α))) (app j)) ∧
      Elementary (vRank (succ α)) (graph (vRank (succ α)) (app j)) ∧
      Elementary (vRank α) (graph (vRank α) (app j)) ∧
      graph (vRank α) (app j) ∈ vRank (succ α) ∧
      flatGraph1 α j ∈ vRank (succ (succ α)) ∧
      decodeFlatGraph1 α (flatGraph1 α j) = graph (vRank (succ α)) (app j) := by
  letI := m.modelsZF.interface
  intro α j oα hω hlim ej
  exact _root_.Bk.vPlusThree_auto_fixes_top_ranks_and_restricts oα hω hlim ej

theorem ModelsZFAxioms.vPlusThree_internal_laver_orbit_and_crit_tower
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {α j : V}, Ord α → omega V ∈ α → (∀ γ, γ ∈ α → succ γ ∈ α) →
      Elementary (vRank (succ (succ (succ α)))) j →
      (∃ x, x ∈ vRank (succ (succ (succ α))) ∧ app j x ≠ x) →
      ∃ κ, κ ∈ α ∧ CriticalAt j κ ∧ OneExtendible κ ∧ ClosedRank κ ∧ Thin κ ∧
        let critSeq := iterOrdSeq j κ
        let lam := iterOrdSup j κ
        (∀ n, n ∈ omega V → Ord (app critSeq n) ∧ app critSeq n ∈ app critSeq (succ n) ∧
          app critSeq n ∈ lam ∧ app critSeq n ∈ α) ∧
        Ord lam ∧ lam ⊆ α ∧ omega V ∈ lam ∧
        (∀ ξ, ξ ∈ lam → succ ξ ∈ lam) ∧
        app j lam = lam := by
  letI := m.modelsZF.interface
  intro α j oα hω hlim ej hnt
  exact _root_.Bk.vPlusThree_internal_laver_orbit_and_crit_tower oα hω hlim ej hnt

theorem ModelsZFAxioms.vLambdaPlusThree_all_crit_oneExtendible_and_closedRank_lambda
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {lam j : V}, Ord lam → omega V ∈ lam → (∀ γ, γ ∈ lam → succ γ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j →
      (∃ x, x ∈ vRank (succ (succ (succ lam))) ∧ app j x ≠ x) →
      (∀ κ, CriticalAt j κ → iterOrdSup j κ = lam) →
      ∃ κ, κ ∈ lam ∧ CriticalAt j κ ∧
        let critSeq := iterOrdSeq j κ
        (∀ n, n ∈ omega V → OneExtendible (app critSeq n) ∧ ClosedRank (app critSeq n) ∧
          Thin (app critSeq n)) ∧
        ClosedRank lam ∧ Thin lam ∧ WFOn (KW lam lam) (KRel lam lam) := by
  letI := m.modelsZF.interface
  intro lam j olam hω hlim ej hnt hsup
  exact _root_.Bk.vLambdaPlusThree_all_crit_oneExtendible_and_closedRank_lambda olam hω hlim ej hnt hsup


theorem ModelsZFAxioms.vLambdaPlusThree_flatLaverOrbit_elementary_and_injective
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {lam j : V}, Ord lam → omega V ∈ lam → (∀ ξ ∈ lam, succ ξ ∈ lam) →
      Elementary (vRank (succ (succ (succ lam)))) j →
      (∃ x, x ∈ vRank (succ (succ (succ lam))) ∧ app j x ≠ x) →
      ∃ κ, κ ∈ lam ∧ CriticalAt j κ ∧
        let j₁ := graph (vRank (succ lam)) (app j)
        let G₀ := FlatGraphTransfer.flatGraphSucc lam j₁
        let orb := iterOrdSeq j G₀
        let critSeq := iterOrdSeq j κ
        G₀ ∈ vRank (succ (succ lam)) ∧
        IsFun orb (omega V) (vRank (succ (succ lam))) ∧
        (∀ m', m' ∈ omega V →
          Elementary (vRank (succ lam)) (FlatGraphTransfer.decodeFlatGraphSucc lam (app orb m')) ∧
          CriticalAt (FlatGraphTransfer.decodeFlatGraphSucc lam (app orb m')) (app critSeq m')) ∧
        (∀ m', m' ∈ omega V → ∀ n', n' ∈ omega V → app orb m' = app orb n' → m' = n') ∧
        (∀ m', m' ∈ omega V → app orb (succ m') ≠ app orb ∅) := by
  letI := m.modelsZF.interface
  intro lam j olam hω hlim ej hnt
  exact _root_.Bk.FlatGraphTransfer.vLambdaPlusThree_flatLaverOrbit_elementary_and_injective
    olam hω hlim ej hnt

end Bk
