import ElemPreserves

/-!
# Preservation of Ketonen ranks, `Action`, `ThinAction`, `ordAdd`, and `past`

Establishes `MP.subst` / `MP.subst2`, unconditional `MT` for `rank a R`,
`KW`, `KRel`, `kRank`, `arena`, `ListAt`, `ordAdd`, `aboveSet`, `past`, and
derives `Elementary.action_of_closedLimit`, `Elementary.thinAction_of_closedLimit`,
`Elementary.ordAdd_map`, and `Elementary.past_map`.
-/

set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

section SubstHelpers
variable {M : V}

theorem MP.subst {Γ : Ctx V} {t : Γ.I → V} {p : Γ.I → V → Prop}
    (dt : MT M Γ t) (dp : MP M Γ.more (fun i => p i.1 i.2)) :
    MP M Γ (fun i => p i (t i)) :=
  MP.congr (MP.ex (p := fun i u => u = t i ∧ p i u) (.and (.eq .last dt.old) dp)) (fun i hi =>
    ⟨fun ⟨_, _, rfl, hp⟩ => hp, fun hp => ⟨t i, dt.inM hi, rfl, hp⟩⟩)

theorem MP.subst2 {Γ : Ctx V} {u v : Γ.I → V} {R : Γ.I → V → V → Prop}
    (du : MT M Γ u) (dv : MT M Γ v)
    (dR : MP M Γ.more.more (fun i => R i.1.1 i.1.2 i.2)) :
    MP M Γ (fun i => R i (u i) (v i)) :=
  MP.subst (p := fun i x => R i x (v i)) du
    (MP.subst (p := fun (j : Γ.more.I) y => R j.1 j.2 y) dv.old dR)

theorem MP.skipM {Γ : Ctx V} {p : Γ.more.I → Prop} (h : MP M Γ.more p) :
    MP M Γ.more.more (fun i => p (i.1.1, i.2)) :=
  h.move (f := fun (i : Γ.more.more.I) => (i.1.1, i.2)) (by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨_, .inr ⟨_, hx, rfl⟩, rfl⟩)

theorem MT.skipM {Γ : Ctx V} {t : Γ.more.I → V} (h : MT M Γ.more t) :
    MT M Γ.more.more (fun i => t (i.1.1, i.2)) :=
  h.move (f := fun (i : Γ.more.more.I) => (i.1.1, i.2)) (by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨_, .inr ⟨_, hx, rfl⟩, rfl⟩)

theorem MP.skip2 {Γ : Ctx V} {p : Γ.more.more.I → Prop} (h : MP M Γ.more.more p) :
    MP M Γ.more.more.more (fun i => p ((i.1.1.1, i.1.2), i.2)) :=
  h.move (f := fun (i : Γ.more.more.more.I) => ((i.1.1.1, i.1.2), i.2)) (by
    rintro _ (rfl | ⟨u, hu, rfl⟩)
    · exact .inl rfl
    · rcases hu with rfl | ⟨x, hx, rfl⟩
      · exact .inr ⟨_, .inl rfl, rfl⟩
      · exact .inr ⟨_, .inr ⟨_, .inr ⟨_, hx, rfl⟩, rfl⟩, rfl⟩)

end SubstHelpers

section KetonenMT
variable {ζ : V} (cζ : ClosedLimit ζ)
include cζ

theorem partialSol_rankStep_bound {a g : V} {R : V → V → Prop} (dR : D₂ R)
    (ha : a ∈ vRank ζ) (hg : PartialSol a R (rankStep a R) g) :
    ∃ g' : V, g' ∈ vRank ζ ∧ PartialSol a R (rankStep a R) g' ∧
      (∀ x y, x ∈ a → (op x y ∈ g' ↔ op x y ∈ g)) ∧
      (∀ x y, op x y ∈ g' → y ∈ Height.bound a) := by
  let g' := sep g (fun z => ∃ x, x ∈ a ∧ ∃ y, z = op x y)
  have hg'_mem : ∀ x y, op x y ∈ g' ↔ x ∈ a ∧ op x y ∈ g := by
    intro x y; unfold g'; rw [mem_sep (by definable)]
    constructor
    · rintro ⟨h1, u, hu, v, heq⟩; obtain ⟨rfl, rfl⟩ := op_inj heq; exact ⟨hu, h1⟩
    · rintro ⟨hx, h1⟩; exact ⟨h1, x, hx, y, rfl⟩
  have hg'_eq : ∀ x y, x ∈ a → (op x y ∈ g' ↔ op x y ∈ g) := fun x y hx =>
    (hg'_mem x y).trans ⟨And.right, fun h => ⟨hx, h⟩⟩
  have hg'_ps : PartialSol a R (rankStep a R) g' := by
    intro x y hxy
    obtain ⟨hx, hxyg⟩ := (hg'_mem x y).mp hxy
    obtain ⟨_, hpred, hy⟩ := hg x y hxyg
    refine ⟨hx, fun z hz hzx => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hpred z hz hzx
      exact ⟨w, (hg'_mem z w).mpr ⟨hz, hw⟩⟩
    · rw [hy]
      exact rankStep_local a dR x hx g g' (fun u hu _ w => (hg'_eq u w hu).symm)
  have hord_val : ∀ x y, op x y ∈ g' → Ord y := by
    let vals := sep (un (un g')) (fun y => (∃ x, x ∈ a ∧ op x y ∈ g') ∧ ¬ Ord y)
    have dvals : D₁ (fun y => (∃ x, x ∈ a ∧ op x y ∈ g') ∧ ¬ Ord y) := by definable
    have hvals_empty : vals = ∅ := by
      apply Classical.byContradiction
      intro hne
      obtain ⟨y, hy, hmin⟩ := foundation hne
      obtain ⟨_, ⟨x, hx, hxy⟩, hnotord⟩ := (mem_sep dvals).mp hy
      have hy_eq : y = rankStep a R x g' := (hg'_ps x y hxy).2.2
      have hmem_y : ∀ b, b ∈ y ↔ ∃ z, z ∈ a ∧ R z x ∧ ∃ w, op z w ∈ g' ∧ (b = w ∨ b ∈ w) := by
        intro b; rw [hy_eq, mem_rankStep dR]
      have hw_ord : ∀ z w, z ∈ a → R z x → op z w ∈ g' → Ord w := by
        intro z w hz hzx hzw
        have hwy : w ∈ y := (hmem_y w).mpr ⟨z, hz, hzx, w, hzw, .inl rfl⟩
        apply Classical.byContradiction
        intro hno
        have hw_un : w ∈ un (un g') :=
          mem_un.mpr ⟨up z w, mem_un.mpr ⟨op z w, hzw, mem_up.mpr (.inr rfl)⟩, mem_up.mpr (.inr rfl)⟩
        exact hmin w hwy ((mem_sep dvals).mpr ⟨hw_un, ⟨z, hz, hzw⟩, hno⟩)
      apply hnotord
      constructor
      · intro b hb c hc
        obtain ⟨z, hz, hzx, w, hzw, rfl | hbw⟩ := (hmem_y b).mp hb
        · exact (hmem_y c).mpr ⟨z, hz, hzx, b, hzw, .inr hc⟩
        · exact (hmem_y c).mpr ⟨z, hz, hzx, w, hzw, .inr ((hw_ord z w hz hzx hzw).mem_trans hbw hc)⟩
      · intro b hb
        obtain ⟨z, hz, hzx, w, hzw, rfl | hbw⟩ := (hmem_y b).mp hb
        · exact (hw_ord z b hz hzx hzw).1
        · exact ((hw_ord z w hz hzx hzw).mem hbw).1
    intro x y hxy
    have hx := (hg'_ps x y hxy).1
    apply Classical.byContradiction
    intro hno
    have hy_un : y ∈ un (un g') :=
      mem_un.mpr ⟨up x y, mem_un.mpr ⟨op x y, hxy, mem_up.mpr (.inr rfl)⟩, mem_up.mpr (.inr rfl)⟩
    have hy_vals : y ∈ vals := (mem_sep dvals).mpr ⟨hy_un, ⟨x, hx, hxy⟩, hno⟩
    rw [hvals_empty] at hy_vals
    exact not_mem_empty y hy_vals
  let dom := sep a (fun x => ∃ y, op x y ∈ g')
  have hdom_mem : ∀ x, x ∈ dom ↔ x ∈ a ∧ ∃ y, op x y ∈ g' := fun _ => mem_sep (by definable)
  let r := sep (pow (pow a)) (fun z => ∃ x, x ∈ dom ∧ ∃ y, y ∈ dom ∧ z = op x y ∧ R x y)
  have hr_mem : ∀ x y, op x y ∈ r ↔ x ∈ dom ∧ y ∈ dom ∧ R x y := by
    intro x y; unfold r; rw [mem_sep (by definable)]
    constructor
    · rintro ⟨_, u, hu, v, hv, heq, hR⟩; obtain ⟨rfl, rfl⟩ := op_inj heq; exact ⟨hu, hv, hR⟩
    · rintro ⟨hx, hy, hR⟩
      exact ⟨op_mem_pow ((hdom_mem x).mp hx).1 ((hdom_mem y).mp hy).1, x, hx, y, hy, rfl, hR⟩
  have hr_pow : r ∈ pow (pow (pow a)) :=
    mem_pow.mpr fun _ hz => ((mem_sep (by definable)).mp hz).1
  let valSet : V → V := fun x => sep (un (un g')) (fun y => op x y ∈ g')
  let μ : V → V := fun x => first (valSet x)
  have dμ : T₁ μ := by unfold μ valSet; definable
  have hμ_mem : ∀ x, x ∈ dom → op x (μ x) ∈ g' ∧ Ord (μ x) := by
    intro x hx
    obtain ⟨_, ⟨y, hy⟩⟩ := (hdom_mem x).mp hx
    have hy_vs : y ∈ valSet x := (mem_sep (by definable)).mpr
      ⟨mem_un.mpr ⟨up x y, mem_un.mpr ⟨op x y, hy, mem_up.mpr (.inr rfl)⟩, mem_up.mpr (.inr rfl)⟩, hy⟩
    have hne : valSet x ≠ ∅ := neEmpty_of_mem hy_vs
    obtain ⟨m, hm, hmin⟩ := foundation hne
    have hm_op : op x m ∈ g' := ((mem_sep (by definable)).mp hm).2
    have om : Ord m := hord_val x m hm_op
    have hle : ∀ u, u ∈ valSet x → m ⊆ u := fun u hu =>
      om.of_not_mem (hord_val x u ((mem_sep (by definable)).mp hu).2) (fun h => hmin u h hu)
    have hμeq : μ x = m := desc_eq (x := m) ⟨hm, hle⟩ fun u ⟨hu, humin⟩ =>
      ext fun z => ⟨humin m hm z, hle u hu z⟩
    rw [hμeq]
    exact ⟨hm_op, om⟩
  have hμ_ord : ∀ x, x ∈ a → Ord (μ x) := by
    intro x _
    by_cases hx : x ∈ dom
    · exact (hμ_mem x hx).2
    · have hemp : valSet x = ∅ := ext fun y =>
        ⟨fun hy => (hx ((hdom_mem x).mpr ⟨(hg'_ps x y ((mem_sep (by definable)).mp hy).2).1,
          y, ((mem_sep (by definable)).mp hy).2⟩)).elim, fun hy => (not_mem_empty y hy).elim⟩
      have hμ0 : μ x = ∅ := by
        unfold μ first desc
        rw [hemp, dif_neg]
        rintro ⟨v, hv⟩
        exact not_mem_empty v ((hv v).mpr rfl).1
      rw [hμ0]; exact ord_empty
  have hwf_r : WFOn a (fun x y => op x y ∈ r) := by
    apply WFOn.of_measure a (fun x y => op x y ∈ r) μ dμ hμ_ord
    intro x _ y _ hrxy
    obtain ⟨hx, hy, hRxy⟩ := (hr_mem x y).mp hrxy
    have hx_op := (hμ_mem x hx).1
    have hy_op := (hμ_mem y hy).1
    rw [(hg'_ps y (μ y) hy_op).2.2, mem_rankStep dR]
    exact ⟨x, ((hdom_mem x).mp hx).1, hRxy, μ x, hx_op, .inl rfl⟩
  have dr_d2 : D₂ (fun x y => op x y ∈ r) := by definable
  have hmatch : ∀ x, x ∈ a → ∀ y, op x y ∈ g' → y = Height.pointRank a r x := by
    apply hwf_r.induction (fun x => ∀ y, op x y ∈ g' → y = Height.pointRank a r x) (by definable)
    intro x hx ih y hxy
    have hxd : x ∈ dom := (hdom_mem x).mpr ⟨hx, y, hxy⟩
    apply ext
    intro b
    rw [(hg'_ps x y hxy).2.2, mem_rankStep dR, Height.pointRank, hwf_r.rank_mem_iff dr_d2 hx]
    constructor
    · rintro ⟨z, hz, hzx, w, hzw, hbw⟩
      have hzd : z ∈ dom := (hdom_mem z).mpr ⟨hz, w, hzw⟩
      have hzr : op z x ∈ r := (hr_mem z x).mpr ⟨hzd, hxd, hzx⟩
      have hweq : w = Height.pointRank a r z := ih z hz hzr w hzw
      rw [Height.pointRank] at hweq
      exact ⟨z, hz, hzr, hweq ▸ hbw⟩
    · rintro ⟨z, hz, hzr, hb⟩
      obtain ⟨hzd, _, hzx⟩ := (hr_mem z x).mp hzr
      obtain ⟨_, ⟨w, hzw⟩⟩ := (hdom_mem z).mp hzd
      have hweq : w = Height.pointRank a r z := ih z hz hzr w hzw
      rw [Height.pointRank] at hweq
      exact ⟨z, hz, hzx, w, hzw, hweq.symm ▸ hb⟩
  have hy_bd : ∀ x y, op x y ∈ g' → y ∈ Height.bound a := by
    intro x y hxy
    have hx := (hg'_ps x y hxy).1
    rw [hmatch x hx y hxy]
    exact Height.pointRank_lt hr_pow hx (hwf_r.rankOrd dr_d2 hx)
  have hg'_sub : g' ⊆ pow (pow (bin a (Height.bound a))) := by
    intro z hz
    obtain ⟨_, x, hx, y, rfl⟩ := (mem_sep (by definable)).mp hz
    exact op_mem_pow (mem_bin.mpr (.inl hx)) (mem_bin.mpr (.inr (hy_bd x y hz)))
  have hg'_M : g' ∈ vRank ζ :=
    cζ.sub_mem (cζ.pow_mem (cζ.pow_mem (cζ.bin_mem ha (ord_mem_vRank cζ.ord (cζ.bound_closed a ha)))))
      hg'_sub
  exact ⟨g', hg'_M, hg'_ps, hg'_eq, hy_bd⟩

theorem MT.rankStep_mt {Γ : Ctx V} {a x g : Γ.I → V} {R : Γ.I → V → V → Prop}
    (da : MT (vRank ζ) Γ a) (dx : MT (vRank ζ) Γ x) (dg : MT (vRank ζ) Γ g)
    (dR : MP (vRank ζ) Γ.more.more (fun i => R i.1.1 i.1.2 i.2))
    (hR_d2 : ∀ i, D₂ (R i)) :
    MT (vRank ζ) Γ (fun i => rankStep (a i) (R i) (x i) (g i)) := by
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ.more (fun j =>
      ∃ z, z ∈ a j.1 ∧ R j.1 z (x j.1) ∧
        ∃ y, y ∈ vRank ζ ∧ op z y ∈ g j.1 ∧ (j.2 = y ∨ j.2 ∈ y)) :=
    MP.bex hM da.old
      (.and (MP.subst2 .last dx.old.old dR.skip2.skip2)
        (MP.ex (p := fun (k : Γ.more.more.I) y => op k.2 y ∈ g k.1.1 ∧ (k.1.2 = y ∨ k.1.2 ∈ y))
          (.and (.mem (MT.op_mt cζ MT.last.old .last) dg.old.old.old)
            (.or (.eq MT.last.old.old .last) (.mem MT.last.old.old .last)))))
  have dP' : MP (vRank ζ) Γ.more (fun j =>
      ∃ z, z ∈ a j.1 ∧ R j.1 z (x j.1) ∧ ∃ y, op z y ∈ g j.1 ∧ (j.2 = y ∨ j.2 ∈ y)) :=
    MP.congr dP (fun j hj => by
      have hgM : g j.1 ∈ vRank ζ := dg.old.inM hj
      exact exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ =>
        ⟨fun ⟨y, _, hy1, hy2⟩ => ⟨y, hy1, hy2⟩,
         fun ⟨y, hy1, hy2⟩ => ⟨y, (op_parts hM (hM _ hgM _ hy1)).2, hy1, hy2⟩⟩)
  exact MT.sep_mt cζ
    (MT.bin_mt cζ (MT.un_mt cζ (MT.un_mt cζ dg)) (MT.un_mt cζ (MT.un_mt cζ (MT.un_mt cζ dg))))
    dP' (fun i Δ u du =>
      DP.ex (.and (.mem .last (.par (a i)))
        (.and (hR_d2 i .last (.par (x i)))
          (DP.ex (.and (.mem (op_df DT.last.old .last) (.par (g i)))
            (.or (.eq du.old.old .last) (.mem du.old.old .last)))))))

theorem MT.rank_mt {Γ : Ctx V} {a : Γ.I → V} {R : Γ.I → V → V → Prop}
    (da : MT (vRank ζ) Γ a)
    (dR : MP (vRank ζ) Γ.more.more (fun i => R i.1.1 i.1.2 i.2))
    (hR_d2 : ∀ i, D₂ (R i)) :
    MT (vRank ζ) Γ (fun i => rank (a i) (R i)) := by
  have hM := trans_vRank cζ.ord
  have dPS : MP (vRank ζ) Γ.more (fun i => PartialSol (a i.1) (R i.1) (rankStep (a i.1) (R i.1)) i.2) := by
    have d1 : MP (vRank ζ) Γ.more (fun i =>
        ∀ x, x ∈ vRank ζ → ∀ y, y ∈ vRank ζ → op x y ∈ i.2 →
          x ∈ a i.1 ∧
          (∀ z, z ∈ a i.1 → R i.1 z x → ∃ w, w ∈ vRank ζ ∧ op z w ∈ i.2) ∧
          y = rankStep (a i.1) (R i.1) x i.2) :=
      MP.all (p := fun (i : Γ.more.I) x => ∀ y, y ∈ vRank ζ → op x y ∈ i.2 →
          x ∈ a i.1 ∧ (∀ z, z ∈ a i.1 → R i.1 z x → ∃ w, w ∈ vRank ζ ∧ op z w ∈ i.2) ∧
          y = rankStep (a i.1) (R i.1) x i.2)
        (MP.all (p := fun (j : Γ.more.more.I) y => op j.2 y ∈ j.1.2 →
            j.2 ∈ a j.1.1 ∧ (∀ z, z ∈ a j.1.1 → R j.1.1 z j.2 → ∃ w, w ∈ vRank ζ ∧ op z w ∈ j.1.2) ∧
            y = rankStep (a j.1.1) (R j.1.1) j.2 j.1.2)
          (.imp (.mem (MT.op_mt cζ MT.last.old .last) MT.last.old.old)
            (.and (.mem MT.last.old da.old.old.old)
              (.and
                (MP.ball hM da.old.old.old
                  (.imp (MP.subst2 .last MT.last.old.old dR.skip2.skip2.skip2.skip2)
                    (MP.ex (p := fun (k : Γ.more.more.more.more.I) w => op k.2 w ∈ k.1.1.1.2)
                      (.mem (MT.op_mt cζ MT.last.old .last) MT.last.old.old.old.old))))
                (.eq .last (MT.rankStep_mt cζ da.old.old.old MT.last.old MT.last.old.old
                  dR.skip2.skip2.skip2 (fun k => hR_d2 k.1.1.1)))))))
    refine MP.congr d1 (fun i hi => ?_)
    have hgM : i.2 ∈ vRank ζ := hi _ (.inl rfl)
    constructor
    · intro h x y hxy
      obtain ⟨hxM, hyM⟩ := op_parts hM (hM _ hgM _ hxy)
      obtain ⟨h1, h2, h3⟩ := h x hxM y hyM hxy
      exact ⟨h1, fun z hz hzx => let ⟨w, _, hw⟩ := h2 z hz hzx; ⟨w, hw⟩, h3⟩
    · intro h x _ y _ hxy
      obtain ⟨h1, h2, h3⟩ := h x y hxy
      exact ⟨h1, fun z hz hzx => let ⟨w, hw⟩ := h2 z hz hzx; ⟨w, (op_parts hM (hM _ hgM _ hw)).2, hw⟩, h3⟩
  have dSV : MP (vRank ζ) Γ.more.more (fun i =>
      ∃ g, g ∈ vRank ζ ∧ PartialSol (a i.1.1) (R i.1.1) (rankStep (a i.1.1) (R i.1.1)) g ∧
        op i.1.2 i.2 ∈ g) :=
    MP.ex (p := fun (j : Γ.more.more.I) g =>
        PartialSol (a j.1.1) (R j.1.1) (rankStep (a j.1.1) (R j.1.1)) g ∧ op j.1.2 j.2 ∈ g)
      (.and dPS.skipM.skipM (.mem (MT.op_mt cζ MT.last.old.old MT.last.old) .last))
  have dRV : MT (vRank ζ) Γ.more (fun i =>
      ifSet (i.2 ∈ a i.1) (recVal (a i.1) (R i.1) (rankStep (a i.1) (R i.1)) i.2) ∅) := by
    let P_u : Γ.more.I → V → Prop := fun j y =>
      (∃ g, g ∈ vRank ζ ∧ PartialSol (a j.1) (R j.1) (rankStep (a j.1) (R j.1)) g ∧ op j.2 y ∈ g) ∧
      ∀ w, w ∈ vRank ζ →
        (∃ g, g ∈ vRank ζ ∧ PartialSol (a j.1) (R j.1) (rankStep (a j.1) (R j.1)) g ∧ op j.2 w ∈ g) →
        w = y
    have dPu : MP (vRank ζ) Γ.more.more (fun k => P_u k.1 k.2) :=
      .and dSV (MP.all (p := fun (k : Γ.more.more.I) w =>
          (∃ g, g ∈ vRank ζ ∧ PartialSol (a k.1.1) (R k.1.1) (rankStep (a k.1.1) (R k.1.1)) g ∧ op k.1.2 w ∈ g) →
          w = k.2)
        (.imp dSV.skipM (.eq .last MT.last.old)))
    have dExu : MP (vRank ζ) Γ.more (fun j => ∃ y, y ∈ vRank ζ ∧ P_u j y) :=
      MP.ex (p := P_u) dPu
    have dBody : MP (vRank ζ) Γ.more.more (fun k =>
        (k.1.2 ∈ a k.1.1 ∧ ((P_u k.1 k.2) ∨ (¬ (∃ y, y ∈ vRank ζ ∧ P_u k.1 y) ∧ k.2 = ∅))) ∨
        (k.1.2 ∉ a k.1.1 ∧ k.2 = ∅)) :=
      .or (.and (.mem MT.last.old da.old.old) (.or dPu (.and dExu.old.neg (.eq .last (MT.empty_mt cζ)))))
        (.and (.neg (.mem MT.last.old da.old.old)) (.eq .last (MT.empty_mt cζ)))
    refine MT.unique (p := fun j y =>
        (j.2 ∈ a j.1 ∧ ((P_u j y) ∨ (¬ (∃ u, u ∈ vRank ζ ∧ P_u j u) ∧ y = ∅))) ∨
        (j.2 ∉ a j.1 ∧ y = ∅)) dBody ?_
    intro j hj
    have haM : a j.1 ∈ vRank ζ := da.old.inM hj
    by_cases hxa : j.2 ∈ a j.1
    · rw [ifSet_pos hxa]
      have hSV_iff : ∀ w, SolVal (a j.1) (R j.1) (rankStep (a j.1) (R j.1)) j.2 w ↔
          ∃ g, g ∈ vRank ζ ∧ PartialSol (a j.1) (R j.1) (rankStep (a j.1) (R j.1)) g ∧ op j.2 w ∈ g := by
        intro w
        constructor
        · rintro ⟨g, hg, hop⟩
          obtain ⟨g', hg'M, hg'ps, hg'eq, _⟩ := partialSol_rankStep_bound cζ (hR_d2 j.1) haM hg
          exact ⟨g', hg'M, hg'ps, (hg'eq j.2 w hxa).mpr hop⟩
        · rintro ⟨g, _, hg, hop⟩; exact ⟨g, hg, hop⟩
      have hSV_inM : ∀ w, SolVal (a j.1) (R j.1) (rankStep (a j.1) (R j.1)) j.2 w → w ∈ vRank ζ := by
        intro w hw
        obtain ⟨g, hgM, _, hop⟩ := (hSV_iff w).mp hw
        exact (op_parts hM (hM g hgM _ hop)).2
      by_cases hex : ∃ u, ∀ w, SolVal (a j.1) (R j.1) (rankStep (a j.1) (R j.1)) j.2 w ↔ w = u
      · obtain ⟨u, hu⟩ := hex
        have huSV : SolVal (a j.1) (R j.1) (rankStep (a j.1) (R j.1)) j.2 u := (hu u).mpr rfl
        have huM : u ∈ vRank ζ := hSV_inM u huSV
        have hreq : recVal (a j.1) (R j.1) (rankStep (a j.1) (R j.1)) j.2 = u :=
          desc_eq huSV (fun w hw => (hu w).mp hw)
        rw [hreq]
        have hPuu : P_u j u := ⟨(hSV_iff u).mp huSV, fun w _ hw => (hu w).mp ((hSV_iff w).mpr hw)⟩
        refine ⟨huM, fun y _ => ?_⟩
        constructor
        · rintro (⟨_, h1 | ⟨hne, _⟩⟩ | ⟨hno, _⟩)
          · exact (hu y).mp ((hSV_iff y).mpr h1.1)
          · exact (hne ⟨u, huM, hPuu⟩).elim
          · exact (hno hxa).elim
        · rintro rfl; exact .inl ⟨hxa, .inl hPuu⟩
      · have hreq : recVal (a j.1) (R j.1) (rankStep (a j.1) (R j.1)) j.2 = ∅ := by
          unfold recVal desc; rw [dif_neg hex]
        rw [hreq]
        have hnoP : ¬ ∃ u, u ∈ vRank ζ ∧ P_u j u := by
          rintro ⟨u, _, hu1, hu2⟩
          apply hex
          exact ⟨u, fun w => ⟨fun hw => hu2 w (hSV_inM w hw) ((hSV_iff w).mp hw),
            fun e => e.symm ▸ (hSV_iff u).mpr hu1⟩⟩
        refine ⟨cζ.empty_mem, fun y _ => ?_⟩
        constructor
        · rintro (⟨_, h1 | ⟨_, rfl⟩⟩ | ⟨hno, _⟩)
          · exact (hnoP ⟨y, (hSV_inM y ((hSV_iff y).mpr h1.1)), h1⟩).elim
          · rfl
          · exact (hno hxa).elim
        · rintro rfl; exact .inl ⟨hxa, .inr ⟨hnoP, rfl⟩⟩
    · rw [ifSet_neg hxa]
      refine ⟨cζ.empty_mem, fun y _ => ?_⟩
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
        · exact (hxa h1).elim
        · rfl
      · rintro rfl; exact .inr ⟨hxa, rfl⟩
  refine MT.unique (p := fun i w =>
      (∀ z, z ∈ w → ∃ x, x ∈ a i ∧ z = op x (ifSet (x ∈ a i) (recVal (a i) (R i) (rankStep (a i) (R i)) x) ∅)) ∧
      (∀ x, x ∈ a i → op x (ifSet (x ∈ a i) (recVal (a i) (R i) (rankStep (a i) (R i)) x) ∅) ∈ w))
    (.and
      (MP.ball hM .last
        (MP.bex hM da.old.old (.eq MT.last.old (MT.op_mt cζ .last dRV.skipM.skipM))))
      (MP.ball hM da.old (.mem (MT.op_mt cζ .last dRV.skipM) MT.last.old))) ?_
  intro i hi
  have haM : a i ∈ vRank ζ := da.inM hi
  have hval_bd : ∀ x, x ∈ a i →
      recVal (a i) (R i) (rankStep (a i) (R i)) x ∈ succ (Height.bound (a i)) := by
    intro x hx
    by_cases hex : ∃ u, ∀ w, SolVal (a i) (R i) (rankStep (a i) (R i)) x w ↔ w = u
    · obtain ⟨u, hu⟩ := hex
      have huSV : SolVal (a i) (R i) (rankStep (a i) (R i)) x u := (hu u).mpr rfl
      have hreq : recVal (a i) (R i) (rankStep (a i) (R i)) x = u :=
        desc_eq huSV (fun w hw => (hu w).mp hw)
      rw [hreq]
      obtain ⟨g, hg, hop⟩ := huSV
      obtain ⟨g', _, _, hg'eq, hg'bd⟩ := partialSol_rankStep_bound cζ (hR_d2 i) haM hg
      exact mem_succ.mpr (.inl (hg'bd x u ((hg'eq x u hx).mpr hop)))
    · have hreq : recVal (a i) (R i) (rankStep (a i) (R i)) x = ∅ := by
        unfold recVal desc; rw [dif_neg hex]
      rw [hreq]
      exact ord_empty.mem_of_subset_ne (Height.ord_bound (a i)).succ
        (fun _ h => (not_mem_empty _ h).elim) (neEmpty_of_mem (self_mem_succ _)).symm
  have drv := @defRecVal V _ (R i) (rankStep (a i) (R i)) (a i) (hR_d2 i) (defRankStep (a i) (hR_d2 i))
  have hrkM : rank (a i) (R i) ∈ vRank ζ :=
    cζ.graph_mem drv haM ⟨succ (Height.bound (a i)),
      cζ.succ_mem (ord_mem_vRank cζ.ord (cζ.bound_closed (a i) haM)), hval_bd⟩
  refine ⟨hrkM, fun w _ => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    apply ext; intro z
    unfold rank recGraph
    rw [mem_graph drv]
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := h1 z hz
      exact ⟨x, hx, by rw [ifSet_pos hx]⟩
    · rintro ⟨x, hx, rfl⟩
      have h := h2 x hx
      rwa [ifSet_pos hx] at h
  · rintro rfl
    unfold rank recGraph
    refine ⟨fun z hz => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (mem_graph drv).mp hz
      exact ⟨x, hx, by rw [ifSet_pos hx]⟩
    · rw [ifSet_pos hx]
      exact (mem_graph drv).mpr ⟨x, hx, rfl⟩

/-! ## 2. `KW`, `KRel`, `kRank`, `ListAt`, `arena`, `Action`, `ThinAction` -/

theorem MT.fRank_mt {Γ : Ctx V} {h a D f : Γ.I → V}
    (dh : MT (vRank ζ) Γ h) (da : MT (vRank ζ) Γ a)
    (dD : MT (vRank ζ) Γ D) (df : MT (vRank ζ) Γ f) :
    MT (vRank ζ) Γ (fun i => fRank (h i) (a i) (D i) (f i)) :=
  MT.app_mt cζ (MT.rank_mt cζ (MT.funcs_mt cζ da dh)
    (.mem (MT.less_mt cζ da.old.old MT.last.old .last) dD.old.old)
    (fun i => fRel_def (a i) (D i))) df

theorem MT.KW_mt : MT2 (vRank ζ) (KW (V := V)) := by
  intro Γ h a dh da
  have hM := trans_vRank cζ.ord
  refine MT.sep_mt cζ (MT.pow_mt cζ (MT.pow_mt cζ da))
    (.and (MP.Ultra_mp cζ da.old .last)
      (.and (MP.WFOn_mp cζ (MT.funcs_mt cζ da.old dh.old)
          (.mem (MT.less_mt cζ da.old.old.old MT.last.old .last) MT.last.old.old))
        (.imp (.mem da.old dh.old)
          (MP.ball hM (MT.funcs_mt cζ da.old dh.old)
            (.mem (MT.fRank_mt cζ dh.old.old da.old.old MT.last.old .last) dh.old.old)))))
    (fun _ => by definable)

theorem MT.kValid_mt : MT3 (vRank ζ) (kValid (V := V)) := by
  intro Γ h a w dh da dw
  exact MT.sep_mt cζ da (.mem (MT.app_mt cζ dw.old .last) (MT.KW_mt cζ dh.old .last))
    (fun _ => by definable)

theorem MT.kPull_mt : MT3 (vRank ζ) (kPull (V := V)) := by
  intro Γ a w A da dw dA
  exact MT.sep_mt cζ da (.mem (MT.cap_mt cζ dA.old .last) (MT.app_mt cζ dw.old .last))
    (fun _ => by definable)

theorem MT.kSum_mt : MT3 (vRank ζ) (kSum (V := V)) := by
  intro Γ a E w da dE dw
  exact MT.sep_mt cζ (MT.pow_mt cζ da)
    (.mem (MT.kPull_mt cζ da.old dw.old .last) dE.old) (fun _ => by definable)

def KRelU (h a D E : V) : Prop := Ultra a E ∧ KRel h a D E

omit cζ in
theorem KRelU_df {Γ : Ctx V} {h a D E : Γ.I → V}
    (dh : DT Γ h) (da : DT Γ a) (dD : DT Γ D) (dE : DT Γ E) :
    DP Γ (fun i => KRelU (h i) (a i) (D i) (E i)) := by
  unfold KRelU; definable

theorem MP.KRelU_mp {Γ : Ctx V} {h a D E : Γ.I → V}
    (dh : MT (vRank ζ) Γ h) (da : MT (vRank ζ) Γ a)
    (dD : MT (vRank ζ) Γ D) (dE : MT (vRank ζ) Γ E) :
    MP (vRank ζ) Γ (fun i => KRelU (h i) (a i) (D i) (E i)) := by
  have dEx : MP (vRank ζ) Γ (fun i =>
      Ultra (a i) (E i) ∧
      ∃ w, w ∈ vRank ζ ∧ kValid (h i) (a i) w ∈ E i ∧ D i = kSum (a i) (E i) w) :=
    .and (MP.Ultra_mp cζ da dE)
      (MP.ex (p := fun i w => kValid (h i) (a i) w ∈ E i ∧ D i = kSum (a i) (E i) w)
        (.and (.mem (MT.kValid_mt cζ dh.old da.old .last) dE.old)
          (.eq dD.old (MT.kSum_mt cζ da.old dE.old .last))))
  refine MP.congr dEx (fun i hi => ?_)
  constructor
  · rintro ⟨hu, w, _, h1, h2⟩; exact ⟨hu, w, h1, h2⟩
  · rintro ⟨hu, w, h1, h2⟩
    have haM := da.inM hi
    let v := kValid (h i) (a i) w
    have hvM : v ∈ vRank ζ := cζ.sub_mem haM (kValid_sub (h i) (a i) w)
    let w' := graph v (app w)
    have dw : T₁ (app w) := by definable
    have hw'_M : w' ∈ vRank ζ := cζ.graph_mem dw hvM
      ⟨pow (pow (un (a i))), cζ.pow_mem (cζ.pow_mem (cζ.un_mem haM)), fun x hx => by
        have hx_mem := mem_kValid.mp hx
        have hsub := (ultra_of_mem_KW hx_mem.2).subset
        exact mem_pow.mpr fun A hA => mem_pow.mpr fun u hu =>
          mem_un.mpr ⟨x, hx_mem.1, mem_pow.mp (hsub A hA) u hu⟩⟩
    have hval_eq : ∀ x, x ∈ v → app w' x = app w x := fun x hx => app_graph dw hx
    have hval_out : ∀ x, x ∉ v → app w' x = ∅ := fun x hx => by
      unfold w' app desc
      rw [dif_neg]
      rintro ⟨y, hy⟩
      exact hx ((op_mem_graph dw).mp ((hy y).mpr rfl)).1
    have hvalid_eq : kValid (h i) (a i) w' = v := by
      apply ext; intro x; rw [mem_kValid]
      constructor
      · rintro ⟨hxa, hkw⟩
        by_cases hxv : x ∈ v
        · exact hxv
        · rw [hval_out x hxv] at hkw
          have hmem : x ∈ (∅ : V) := (ultra_of_mem_KW hkw).full
          exact (not_mem_empty x hmem).elim
      · intro hxv
        rw [hval_eq x hxv]
        exact mem_kValid.mp hxv
    have hsum_eq : kSum (a i) (E i) w' = kSum (a i) (E i) w := by
      apply ext; intro A; rw [mem_kSum, mem_kSum]
      refine and_congr_right fun _ => ?_
      apply hu.iff_of_agree h1 (kPull_sub (a i) w' A) (kPull_sub (a i) w A)
      intro x hxv
      rw [mem_kPull, mem_kPull, hval_eq x hxv]
    exact ⟨hu, w', hw'_M, hvalid_eq.symm ▸ h1, hsum_eq ▸ h2⟩

omit cζ in
theorem rank_congr_rel {a : V} {R R' : V → V → Prop}
    (dR : D₂ R) (dR' : D₂ R')
    (heq : ∀ x y, x ∈ a → y ∈ a → (R x y ↔ R' x y)) :
    rank a R = rank a R' := by
  have hstep : ∀ x, x ∈ a → ∀ g, rankStep a R x g = rankStep a R' x g := by
    intro x hx g
    apply ext; intro b; rw [mem_rankStep dR, mem_rankStep dR']
    exact exists_congr fun z => and_congr_right fun hz =>
      and_congr_left fun _ => heq z x hz hx
  have hps : ∀ g, PartialSol a R (rankStep a R) g ↔ PartialSol a R' (rankStep a R') g := by
    intro g
    constructor <;> intro h x y hxy <;> obtain ⟨hx, hpred, hy⟩ := h x y hxy
    · refine ⟨hx, fun z hz hzx => hpred z hz ((heq z x hz hx).mpr hzx), ?_⟩
      rwa [hstep x hx g] at hy
    · refine ⟨hx, fun z hz hzx => hpred z hz ((heq z x hz hx).mp hzx), ?_⟩
      rwa [← hstep x hx g] at hy
  have hrv : ∀ x, x ∈ a → recVal a R (rankStep a R) x = recVal a R' (rankStep a R') x := by
    intro x _
    unfold recVal SolVal
    exact congrArg desc (funext fun y => propext (exists_congr fun g => and_congr_left fun _ => hps g))
  have d1 := @defRecVal V _ R (rankStep a R) a dR (defRankStep a dR)
  have d2 := @defRecVal V _ R' (rankStep a R') a dR' (defRankStep a dR')
  unfold rank recGraph
  apply ext; intro z; rw [mem_graph d1, mem_graph d2]
  exact exists_congr fun x => and_congr_right fun hx => by rw [hrv x hx]

omit cζ in
theorem kRank_eq_KRelU (h a : V) : kRank h a = rank (KW h a) (KRelU h a) := by
  unfold kRank
  apply rank_congr_rel (by definable) (by unfold KRelU; definable)
  intro D E _ hE
  exact ⟨fun hK => ⟨ultra_of_mem_KW hE, hK⟩, And.right⟩

theorem MT.kRank_mt : MT2 (vRank ζ) (kRank (V := V)) := by
  intro Γ h a dh da
  refine MT.congr
    (MT.rank_mt cζ (MT.KW_mt cζ dh da)
      (MP.KRelU_mp cζ dh.old.old da.old.old MT.last.old .last)
      (fun i => by unfold KRelU; definable))
    (fun i _ => (kRank_eq_KRelU (h i) (a i)).symm)

/-! ## 3. `arena`, `ListAt`, `first`, `graph`, `TraceLaws`, `MoveLaws`, `Tests`, `LocalRows`, `Landing` -/

theorem MT.base_mt : MT1 (vRank ζ) (base (V := V)) := fun da =>
  MT.bin_mt cζ da (MT.omega_mt cζ)

theorem MT.shelf_mt : MT1 (vRank ζ) (shelf (V := V)) := fun da =>
  MT.pow_mt cζ (MT.pow_mt cζ (MT.base_mt cζ da))

theorem MT.arena_mt : MT1 (vRank ζ) (arena (V := V)) := fun da =>
  MT.pow_mt cζ (MT.pow_mt cζ (MT.pow_mt cζ (MT.shelf_mt cζ da)))

theorem MP.ListAt_mp : MP2 (vRank ζ) (ListAt (V := V)) := fun dk ds =>
  MP.IsFun_mp cζ ds (MT.omega_mt cζ) (MT.pow_mt cζ (MT.pow_mt cζ dk))

theorem MT.first_mt : MT1 (vRank ζ) (first (V := V)) := by
  intro Γ a da
  have hM := trans_vRank cζ.ord
  let Q : Γ.I → V → Prop := fun i x => x ∈ a i ∧ ∀ y, y ∈ a i → x ⊆ y
  have dQ : MP (vRank ζ) Γ.more (fun i => Q i.1 i.2) :=
    .and (.mem .last da.old) (MP.ball hM da.old (MT.sub hM MT.last.old .last))
  have dEx : MP (vRank ζ) Γ (fun i => ∃ x, x ∈ vRank ζ ∧ Q i x) := MP.ex (p := Q) dQ
  have dBody : MP (vRank ζ) Γ.more (fun j =>
      Q j.1 j.2 ∨ (¬ (∃ x, x ∈ vRank ζ ∧ Q j.1 x) ∧ j.2 = ∅)) :=
    .or dQ (.and dEx.old.neg (.eq .last (MT.empty_mt cζ)))
  refine MT.unique (p := fun i y => Q i y ∨ (¬ (∃ x, x ∈ vRank ζ ∧ Q i x) ∧ y = ∅)) dBody ?_
  intro i hi
  have haM := da.inM hi
  have huniq : ∀ x y, Q i x → Q i y → x = y := fun x y hx hy =>
    ext fun z => ⟨hx.2 y hy.1 z, hy.2 x hx.1 z⟩
  by_cases hex : ∃ x, Q i x
  · obtain ⟨x, hx⟩ := hex
    have hxM : x ∈ vRank ζ := hM _ haM _ hx.1
    have hfeq : first (a i) = x := desc_eq (x := x) hx (fun y hy => huniq y x hy hx)
    rw [hfeq]
    refine ⟨hxM, fun y _ => ?_⟩
    constructor
    · rintro (hy | ⟨hne, _⟩)
      · exact huniq y x hy hx
      · exact (hne ⟨x, hxM, hx⟩).elim
    · rintro rfl; exact .inl hx
  · have hfeq : first (a i) = ∅ := by
      unfold first desc; rw [dif_neg]
      rintro ⟨x, hx⟩; exact hex ⟨x, (hx x).mpr rfl⟩
    rw [hfeq]
    have hno : ¬ ∃ x, x ∈ vRank ζ ∧ Q i x := fun ⟨x, _, hx⟩ => hex ⟨x, hx⟩
    refine ⟨cζ.empty_mem, fun y _ => ?_⟩
    constructor
    · rintro (hy | ⟨_, rfl⟩)
      · exact (hex ⟨y, hy⟩).elim
      · rfl
    · rintro rfl; exact .inr ⟨hno, rfl⟩

theorem MT.graph_mt {Γ : Ctx V} {A B : Γ.I → V} {F : Γ.more.I → V}
    (dA : MT (vRank ζ) Γ A) (dB : MT (vRank ζ) Γ B) (dF : MT (vRank ζ) Γ.more F)
    (df_def : ∀ i, T₁ (fun x => F (i, x)))
    (hbound : ∀ i, InM (vRank ζ) i → ∀ x, x ∈ A i → F (i, x) ∈ B i) :
    MT (vRank ζ) Γ (fun i => graph (A i) (fun x => F (i, x))) := by
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ.more (fun j =>
      j.2 ∈ funcs (A j.1) (B j.1) ∧ ∀ x, x ∈ A j.1 → app j.2 x = F (j.1, x)) :=
    .and (.mem .last (MT.funcs_mt cζ dA.old dB.old))
      (MP.ball hM dA.old (.eq (MT.app_mt cζ MT.last.old .last) dF.skipM))
  refine MT.unique (p := fun i g =>
      g ∈ funcs (A i) (B i) ∧ ∀ x, x ∈ A i → app g x = F (i, x)) dP ?_
  intro i hi
  have hgM : graph (A i) (fun x => F (i, x)) ∈ vRank ζ :=
    hM _ (cζ.funcs_mem (dA.inM hi) (dB.inM hi)) _
      (mem_funcs.mpr (isFun_graph (df_def i) (hbound i hi)))
  refine ⟨hgM, fun g _ => ?_⟩
  constructor
  · rintro ⟨hgfun, hgeval⟩
    exact IsFun.ext (mem_funcs.mp hgfun) (isFun_graph (df_def i) (hbound i hi))
      (fun x hx => (hgeval x hx).trans (app_graph (f := fun x => F (i, x)) (df_def i) hx).symm)
  · rintro rfl
    exact ⟨mem_funcs.mpr (isFun_graph (df_def i) (hbound i hi)),
      fun x hx => app_graph (f := fun x => F (i, x)) (df_def i) hx⟩

theorem MP.TraceLaws_mp : MP3 (vRank ζ) (TraceLaws (V := V)) := by
  intro Γ e h a de dh da
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ (fun i =>
      Ord (app (e i) (h i)) ∧
      (∀ A, A ∈ pow (a i) → ∀ B, B ∈ pow (a i) →
        app (e i) (cap A B) = cap (app (e i) A) (app (e i) B)) ∧
      (∀ A, A ∈ pow (a i) →
        app (e i) (diff (a i) A) = diff (app (e i) (a i)) (app (e i) A)) ∧
      (∀ f, f ∈ funcs (a i) (h i) → IsFun (app (e i) f) (app (e i) (a i)) (app (e i) (h i))) ∧
      (∀ f, f ∈ funcs (a i) (h i) → ∀ g, g ∈ funcs (a i) (h i) →
        app (e i) (less (a i) f g) = less (app (e i) (a i)) (app (e i) f) (app (e i) g))) :=
    .and (MP.Ord_mp cζ (MT.app_mt cζ de dh))
      (.and (MP.ball hM (MT.pow_mt cζ da) (MP.ball hM (MT.pow_mt cζ da.old)
          (.eq (MT.app_mt cζ de.old.old (MT.cap_mt cζ MT.last.old .last))
            (MT.cap_mt cζ (MT.app_mt cζ de.old.old MT.last.old) (MT.app_mt cζ de.old.old .last)))))
        (.and (MP.ball hM (MT.pow_mt cζ da)
            (.eq (MT.app_mt cζ de.old (MT.diff_mt cζ da.old .last))
              (MT.diff_mt cζ (MT.app_mt cζ de.old da.old) (MT.app_mt cζ de.old .last))))
          (.and (MP.ball hM (MT.funcs_mt cζ da dh)
              (MP.IsFun_mp cζ (MT.app_mt cζ de.old .last)
                (MT.app_mt cζ de.old da.old) (MT.app_mt cζ de.old dh.old)))
            (MP.ball hM (MT.funcs_mt cζ da dh) (MP.ball hM (MT.funcs_mt cζ da.old dh.old)
              (.eq (MT.app_mt cζ de.old.old (MT.less_mt cζ da.old.old MT.last.old .last))
                (MT.less_mt cζ (MT.app_mt cζ de.old.old da.old.old)
                  (MT.app_mt cζ de.old.old MT.last.old) (MT.app_mt cζ de.old.old .last))))))))
  refine MP.congr dP (fun i _ => ?_)
  unfold TraceLaws
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, fun A B hA hB => h2 A (mem_pow.mpr hA) B (mem_pow.mpr hB),
      fun A hA => h3 A (mem_pow.mpr hA),
      fun f hf => h4 f (mem_funcs.mpr hf),
      fun f g hf hg => h5 f (mem_funcs.mpr hf) g (mem_funcs.mpr hg)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, fun A hA B hB => h2 A B (mem_pow.mp hA) (mem_pow.mp hB),
      fun A hA => h3 A (mem_pow.mp hA),
      fun f hf => h4 f (mem_funcs.mp hf),
      fun f hf g hg => h5 f g (mem_funcs.mp hf) (mem_funcs.mp hg)⟩

theorem MP.MoveLaws_mp : MP3 (vRank ζ) (MoveLaws (V := V)) := by
  intro Γ p h D dp dh dD
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ (fun i =>
      app (p i) (h i) = h i ∧
      (∀ x, x ∈ h i → x = app (p i) x ∨ x ∈ app (p i) x) ∧
      (∀ A, A ∈ pow (h i) → ∀ x, x ∈ h i → (x ∈ A ↔ app (p i) x ∈ app (p i) A)) ∧
      (∀ A, A ∈ pow (h i) → app (p i) A ⊆ h i) ∧
      (∀ x, x ∈ h i → TraceLaws (p i) (h i) x) ∧
      (∀ A, A ∈ pow (h i) → ∀ x, x ∈ h i → app (p i) (cap A x) = cap (app (p i) A) (app (p i) x)) ∧
      (∀ A, A ∈ pow (h i) → (A ∈ D i ↔ app (p i) A ∈ app (p i) (D i)))) :=
    .and (.eq (MT.app_mt cζ dp dh) dh)
      (.and (MP.ball hM dh (.or (.eq .last (MT.app_mt cζ dp.old .last)) (.mem .last (MT.app_mt cζ dp.old .last))))
        (.and (MP.ball hM (MT.pow_mt cζ dh) (MP.ball hM dh.old
            (.iff (.mem .last MT.last.old) (.mem (MT.app_mt cζ dp.old.old .last) (MT.app_mt cζ dp.old.old MT.last.old)))))
          (.and (MP.ball hM (MT.pow_mt cζ dh) (MT.sub hM (MT.app_mt cζ dp.old .last) dh.old))
            (.and (MP.ball hM dh (MP.TraceLaws_mp cζ dp.old dh.old .last))
              (.and (MP.ball hM (MT.pow_mt cζ dh) (MP.ball hM dh.old
                  (.eq (MT.app_mt cζ dp.old.old (MT.cap_mt cζ MT.last.old .last))
                    (MT.cap_mt cζ (MT.app_mt cζ dp.old.old MT.last.old) (MT.app_mt cζ dp.old.old .last)))))
                (MP.ball hM (MT.pow_mt cζ dh)
                  (.iff (.mem .last dD.old) (.mem (MT.app_mt cζ dp.old .last) (MT.app_mt cζ dp.old dD.old)))))))))
  refine MP.congr dP (fun i _ => ?_)
  unfold MoveLaws
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, fun A hA => h3 A (mem_pow.mpr hA), fun A hA => h4 A (mem_pow.mpr hA), h5,
      fun A hA => h6 A (mem_pow.mpr hA), fun A hA => h7 A (mem_pow.mpr hA)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, fun A hA => h3 A (mem_pow.mp hA), fun A hA => h4 A (mem_pow.mp hA), h5,
      fun A hA => h6 A (mem_pow.mp hA), fun A hA => h7 A (mem_pow.mp hA)⟩

theorem MP.Tests_mp : MP3 (vRank ζ) (Tests (V := V)) := by
  intro Γ θ k p dθ dk dp
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ (fun i =>
      (∀ D, D ∈ KW (k i) (k i) →
        MoveLaws (p i) (k i) D ∧ app (p i) D ∈ KW (k i) (k i) ∧
        (app (kRank (k i) (k i)) D ∈ θ i →
          app (p i) (app (kRank (k i) (k i)) D) = app (kRank (k i) (k i)) (app (p i) D))) ∧
      (∀ s, s ∈ funcs (omega V) (pow (pow (k i))) →
        (∀ n, n ∈ omega V → app (p i) (app s n) = app s n) → app (p i) s = s)) :=
    .and (MP.ball hM (MT.KW_mt cζ dk dk)
        (.and (MP.MoveLaws_mp cζ dp.old dk.old .last)
          (.and (.mem (MT.app_mt cζ dp.old .last) (MT.KW_mt cζ dk.old dk.old))
            (.imp (.mem (MT.app_mt cζ (MT.kRank_mt cζ dk.old dk.old) .last) dθ.old)
              (.eq (MT.app_mt cζ dp.old (MT.app_mt cζ (MT.kRank_mt cζ dk.old dk.old) .last))
                (MT.app_mt cζ (MT.kRank_mt cζ dk.old dk.old) (MT.app_mt cζ dp.old .last)))))))
      (MP.ball hM (MT.funcs_mt cζ (MT.omega_mt cζ) (MT.pow_mt cζ (MT.pow_mt cζ dk)))
        (.imp (MP.ball hM (MT.omega_mt cζ)
            (.eq (MT.app_mt cζ dp.old.old (MT.app_mt cζ MT.last.old .last))
              (MT.app_mt cζ MT.last.old .last)))
          (.eq (MT.app_mt cζ dp.old .last) .last)))
  refine MP.congr dP (fun i _ => ?_)
  unfold Tests ListAt
  exact and_congr_right fun _ =>
    ⟨fun h s hs => h s (mem_funcs.mpr hs), fun h s hs => h s (mem_funcs.mp hs)⟩

theorem MP.Pass_mp : MP3 (vRank ζ) (Pass (V := V)) := by
  intro Γ h s t dh ds dt
  exact MP.ball (trans_vRank cζ.ord) (MT.omega_mt cζ)
    (MT.notMem (MT.movedSet_mt cζ dt.old dh.old) (MT.app_mt cζ ds.old .last))

theorem MP.LocalRespects_mp : MP3 (vRank ζ) (LocalRespects (V := V)) := by
  intro Γ G k t dG dk dt
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ (fun i =>
      ∀ s, s ∈ funcs (omega V) (pow (pow (k i))) → app (t i) s = s →
        app (app (G i) (k i)) s ∈ k i →
        app (t i) (app (app (G i) (k i)) s) = app (app (G i) (k i)) s) :=
    MP.ball hM (MT.funcs_mt cζ (MT.omega_mt cζ) (MT.pow_mt cζ (MT.pow_mt cζ dk)))
      (.imp (.eq (MT.app_mt cζ dt.old .last) .last)
        (.imp (.mem (MT.app_mt cζ (MT.app_mt cζ dG.old dk.old) .last) dk.old)
          (.eq (MT.app_mt cζ dt.old (MT.app_mt cζ (MT.app_mt cζ dG.old dk.old) .last))
            (MT.app_mt cζ (MT.app_mt cζ dG.old dk.old) .last))))
  refine MP.congr dP (fun _ _ => ?_)
  unfold LocalRespects ListAt
  exact ⟨fun h s hs => h s (mem_funcs.mpr hs), fun h s hs => h s (mem_funcs.mp hs)⟩

theorem MP.RowGood_mp : MP3 (vRank ζ) (RowGood (V := V)) := by
  intro Γ h G t dh dG dt
  have hM := trans_vRank cζ.ord
  exact .and
    (MP.ball hM dh (.and (.mem (MT.app_mt cζ dt.old .last) dh.old)
      (.or (.eq .last (MT.app_mt cζ dt.old .last)) (.mem .last (MT.app_mt cζ dt.old .last)))))
    (MP.ball hM dh (.imp (.eq (MT.app_mt cζ dt.old .last) .last)
      (.and (MP.Tests_mp cζ (MT.succ_mt cζ dh.old) .last dt.old)
        (MP.LocalRespects_mp cζ dG.old .last dt.old))))

theorem MT.rowMoves_mt : MT3 (vRank ζ) (rowMoves (V := V)) := by
  intro Γ h G s dh dG ds
  have hM := trans_vRank cζ.ord
  exact MT.sep_mt cζ dh
    (MP.bex hM (MT.funcs_mt cζ (MT.arena_mt cζ (MT.succ_mt cζ dh.old))
        (MT.arena_mt cζ (MT.succ_mt cζ dh.old)))
      (.and (MP.RowGood_mp cζ dh.old.old dG.old.old .last)
        (.and (MP.Pass_mp cζ dh.old.old ds.old.old .last)
          (MT.ne (MT.app_mt cζ .last MT.last.old) MT.last.old))))
    (fun _ => by definable)

omit cζ in
theorem first_rowMoves_mem (h G s : V) : first (rowMoves h G s) ∈ bin h (succ ∅) := by
  unfold first desc
  by_cases hx : ∃ x, ∀ y, (y ∈ rowMoves h G s ∧ ∀ u, u ∈ rowMoves h G s → y ⊆ u) ↔ y = x
  · rw [dif_pos hx]
    have hmem : Classical.choose hx ∈ rowMoves h G s := ((Classical.choose_spec hx _).mpr rfl).1
    exact mem_bin.mpr (.inl (mem_rowMoves.mp hmem).1)
  · rw [dif_neg hx]
    exact mem_bin.mpr (.inr (self_mem_succ ∅))

theorem MT.localMakeRow_mt : MT2 (vRank ζ) (localMakeRow (V := V)) := by
  intro Γ h G dh dG
  exact MT.graph_mt cζ (MT.arena_mt cζ (MT.succ_mt cζ dh))
    (MT.bin_mt cζ dh (MT.succ_mt cζ (MT.empty_mt cζ)))
    (MT.first_mt cζ (MT.rowMoves_mt cζ dh.old dG.old .last))
    (fun i => by dsimp; definable)
    (fun i _ s _ => first_rowMoves_mem (h i) (G i) s)

omit cζ in
theorem arena_mono {a b : V} (hab : a ⊆ b) : arena a ⊆ arena b := by
  have hb : base a ⊆ base b := fun x hx =>
    mem_bin.mpr ((mem_bin.mp hx).elim (fun h => .inl (hab x h)) .inr)
  exact pow_mono (pow_mono (pow_mono (pow_mono (pow_mono hb))))

theorem localRecord_mem_vRank {θ : V} (oθ : Ord θ) (hθ : θ ∈ vRank ζ) :
    localRecord θ ∈ vRank ζ := by
  let B := pow (pow (pow (bin (arena θ) (bin θ (succ ∅)))))
  have hBM : B ∈ vRank ζ :=
    cζ.pow_mem (cζ.pow_mem (cζ.pow_mem (cζ.bin_mem (cζ.arena_mem hθ)
      (cζ.bin_mem hθ (cζ.succ_mem cζ.empty_mem)))))
  have hval : ∀ h, h ∈ θ → app (localRecord θ) h ∈ B := by
    intro h hh
    rw [localRecord_eq oθ hh]
    have hsub : succ h ⊆ θ := fun u hu => by
      rcases mem_succ.mp hu with hu | rfl
      · exact oθ.mem_trans hh hu
      · exact hh
    have hfun : IsFun (localMakeRow h (localRecord θ)) (arena (succ h)) (bin h (succ ∅)) :=
      isFun_graph (by definable) (fun s _ => first_rowMoves_mem h (localRecord θ) s)
    apply mem_pow.mpr; intro z hz
    obtain ⟨s, hs, rfl⟩ := hfun.mem.mp hz
    have hs' : s ∈ arena θ := arena_mono hsub s hs
    have hy' : app (localMakeRow h (localRecord θ)) s ∈ bin θ (succ ∅) := by
      rcases mem_bin.mp (hfun.app hs) with hy | hy
      · exact mem_bin.mpr (.inl (oθ.mem_trans hh hy))
      · exact mem_bin.mpr (.inr hy)
    exact op_mem_pow (mem_bin.mpr (.inl hs')) (mem_bin.mpr (.inr hy'))
  have d := @defRecVal V _ (fun x y => x ∈ y) localMakeRow θ (by definable) (by definable)
  have hfun_rec : IsFun (localRecord θ) θ B := by
    refine ⟨?_, hval⟩
    apply ext; intro z; unfold localRecord recGraph
    rw [mem_graph d, mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph d hx]
  exact trans_vRank cζ.ord _ (cζ.funcs_mem hθ hBM) _ (mem_funcs.mpr hfun_rec)

def localRecordG (θ : V) : V := ifSet (Ord θ) (localRecord θ) ∅

omit cζ in
theorem localRecordG_of_ord {θ : V} (oθ : Ord θ) : localRecordG θ = localRecord θ :=
  ifSet_pos oθ

theorem MT.localRecordG_mt : MT1 (vRank ζ) (localRecordG (V := V)) := by
  intro Γ θ dθ
  have dP : MP (vRank ζ) Γ.more (fun j =>
      (Ord (θ j.1) ∧ IsRecGraph (vRank ζ) (θ j.1) localMakeRow j.2) ∨
      (¬ Ord (θ j.1) ∧ j.2 = ∅)) :=
    .or (.and (MP.Ord_mp cζ dθ.old)
          (MT.isRecGraph_mp cζ dθ.old .last (MT.localMakeRow_mt cζ .last MT.last.old)))
      (.and (.neg (MP.Ord_mp cζ dθ.old)) (.eq .last (MT.empty_mt cζ)))
  refine MT.unique (p := fun i g =>
      (Ord (θ i) ∧ IsRecGraph (vRank ζ) (θ i) localMakeRow g) ∨
      (¬ Ord (θ i) ∧ g = ∅)) dP ?_
  intro i hi
  have hθM := dθ.inM hi
  by_cases oθ : Ord (θ i)
  · rw [localRecordG_of_ord oθ]
    have hrecM := localRecord_mem_vRank cζ oθ hθM
    refine ⟨hrecM, fun g hgM => ?_⟩
    constructor
    · rintro (⟨_, hrg⟩ | ⟨hno, _⟩)
      · exact (isRecGraph_iff_eq cζ (by definable) (by definable) (mem_wfOn (θ i))
          (localMakeRow_local oθ) hrecM hgM).mp hrg
      · exact (hno oθ).elim
    · rintro rfl
      exact .inl ⟨oθ, (isRecGraph_iff_eq cζ (by definable) (by definable) (mem_wfOn (θ i))
        (localMakeRow_local oθ) hrecM hrecM).mpr rfl⟩
  · unfold localRecordG; rw [ifSet_neg oθ]
    refine ⟨cζ.empty_mem, fun g _ => ?_⟩
    constructor
    · rintro (⟨ho, _⟩ | ⟨_, rfl⟩)
      · exact (oθ ho).elim
      · rfl
    · rintro rfl; exact .inr ⟨oθ, rfl⟩

def LocalGoodO (h t : V) : Prop := Ord h ∧ RowGood h (localRecordG (succ h)) t

omit cζ in
theorem LocalGoodO_iff {h t : V} (oh : Ord h) : LocalGoodO h t ↔ LocalGood h t := by
  unfold LocalGoodO LocalGood
  rw [localRecordG_of_ord oh.succ]
  exact ⟨And.right, fun g => ⟨oh, g⟩⟩

theorem MP.LocalGoodO_mp : MP2 (vRank ζ) (LocalGoodO (V := V)) := fun dh dt =>
  .and (MP.Ord_mp cζ dh) (MP.RowGood_mp cζ dh (MT.localRecordG_mt cζ (MT.succ_mt cζ dh)) dt)

def rowO (h s : V) : V := app (app (localRecordG (succ h)) h) s

omit cζ in
theorem rowO_eq {h s : V} (oh : Ord h) : rowO h s = row h s := by
  unfold rowO row; rw [localRecordG_of_ord oh.succ]

theorem MT.rowO_mt : MT2 (vRank ζ) (rowO (V := V)) := fun dh ds =>
  MT.app_mt cζ (MT.app_mt cζ (MT.localRecordG_mt cζ (MT.succ_mt cζ dh)) dh) ds

theorem MT.testMaps_mt : MT1 (vRank ζ) (testMaps (V := V)) := fun dh =>
  MT.funcs_mt cζ (MT.arena_mt cζ (MT.succ_mt cζ dh)) (MT.arena_mt cζ (MT.succ_mt cζ dh))

def CarryListsO (h j : V) : Prop :=
  (∀ D, D ∈ KW h h → app j D ∈ KW (app j h) (app j h)) ∧
  (∀ s, ListAt h s →
    ListAt (app j h) (app j s) ∧
    (∀ n, n ∈ omega V → app j (app s n) = app (app j s) n) ∧
    app j (rowO h s) = rowO (app j h) (app j s))

def CarryMapsO (h j : V) : Prop :=
  ∀ t, t ∈ testMaps h → LocalGoodO h t →
    LocalGoodO (app j h) (app j t) ∧
    app j (movedSet t h) = movedSet (app j t) (app j h) ∧
    ∀ x, x ∈ h → app j (app t x) = app (app j t) (app j x)

def LandingO (h j : V) : Prop :=
  Ord h ∧ Thin (app j h) ∧ TraceLaws j h h ∧
  (∀ x, x ∈ h → app j x ∈ app j h) ∧
  (∀ x, x ∈ h → ∀ y, y ∈ h → x ∈ y → app j x ∈ app j y) ∧
  CarryListsO h j ∧ CarryMapsO h j

omit cζ in
theorem LandingO_iff {h j : V} (oh : Ord h) : LandingO h j ↔ Landing h j := by
  unfold LandingO Landing CarryListsO CarryLists CarryMapsO CarryMaps
  constructor
  · rintro ⟨_, h1, h2, h3, h4, ⟨hc1, hc2⟩, hm⟩
    have oh' : Ord (app j h) := h2.1
    refine ⟨h1, h2, h3, h4, ⟨hc1, fun s ls => ?_⟩, fun t ht lg => ?_⟩
    · obtain ⟨a, b, c⟩ := hc2 s ls
      rw [rowO_eq oh, rowO_eq oh'] at c
      exact ⟨a, b, c⟩
    · obtain ⟨a, b, c⟩ := hm t ht ((LocalGoodO_iff oh).mpr lg)
      exact ⟨(LocalGoodO_iff oh').mp a, b, c⟩
  · rintro ⟨h1, h2, h3, h4, ⟨hc1, hc2⟩, hm⟩
    have oh' : Ord (app j h) := h2.1
    refine ⟨oh, h1, h2, h3, h4, ⟨hc1, fun s ls => ?_⟩, fun t ht lg => ?_⟩
    · obtain ⟨a, b, c⟩ := hc2 s ls
      rw [rowO_eq oh, rowO_eq oh']
      exact ⟨a, b, c⟩
    · obtain ⟨a, b, c⟩ := hm t ht ((LocalGoodO_iff oh).mp lg)
      exact ⟨(LocalGoodO_iff oh').mpr a, b, c⟩

theorem MP.CarryListsO_mp : MP2 (vRank ζ) (CarryListsO (V := V)) := by
  intro Γ h j dh dj
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ (fun i =>
      (∀ D, D ∈ KW (h i) (h i) → app (j i) D ∈ KW (app (j i) (h i)) (app (j i) (h i))) ∧
      (∀ s, s ∈ funcs (omega V) (pow (pow (h i))) →
        ListAt (app (j i) (h i)) (app (j i) s) ∧
        (∀ n, n ∈ omega V → app (j i) (app s n) = app (app (j i) s) n) ∧
        app (j i) (rowO (h i) s) = rowO (app (j i) (h i)) (app (j i) s))) :=
    .and (MP.ball hM (MT.KW_mt cζ dh dh)
        (.mem (MT.app_mt cζ dj.old .last)
          (MT.KW_mt cζ (MT.app_mt cζ dj.old dh.old) (MT.app_mt cζ dj.old dh.old))))
      (MP.ball hM (MT.funcs_mt cζ (MT.omega_mt cζ) (MT.pow_mt cζ (MT.pow_mt cζ dh)))
        (.and (MP.ListAt_mp cζ (MT.app_mt cζ dj.old dh.old) (MT.app_mt cζ dj.old .last))
          (.and (MP.ball hM (MT.omega_mt cζ)
              (.eq (MT.app_mt cζ dj.old.old (MT.app_mt cζ MT.last.old .last))
                (MT.app_mt cζ (MT.app_mt cζ dj.old.old MT.last.old) .last)))
            (.eq (MT.app_mt cζ dj.old (MT.rowO_mt cζ dh.old .last))
              (MT.rowO_mt cζ (MT.app_mt cζ dj.old dh.old) (MT.app_mt cζ dj.old .last))))))
  refine MP.congr dP (fun _ _ => ?_)
  unfold CarryListsO ListAt
  exact and_congr_right fun _ =>
    ⟨fun h s hs => h s (mem_funcs.mpr hs), fun h s hs => h s (mem_funcs.mp hs)⟩

theorem MP.CarryMapsO_mp : MP2 (vRank ζ) (CarryMapsO (V := V)) := by
  intro Γ h j dh dj
  have hM := trans_vRank cζ.ord
  exact MP.ball hM (MT.testMaps_mt cζ dh)
    (.imp (MP.LocalGoodO_mp cζ dh.old .last)
      (.and (MP.LocalGoodO_mp cζ (MT.app_mt cζ dj.old dh.old) (MT.app_mt cζ dj.old .last))
        (.and (.eq (MT.app_mt cζ dj.old (MT.movedSet_mt cζ .last dh.old))
            (MT.movedSet_mt cζ (MT.app_mt cζ dj.old .last) (MT.app_mt cζ dj.old dh.old)))
          (MP.ball hM dh.old
            (.eq (MT.app_mt cζ dj.old.old (MT.app_mt cζ MT.last.old .last))
              (MT.app_mt cζ (MT.app_mt cζ dj.old.old MT.last.old) (MT.app_mt cζ dj.old.old .last)))))))

theorem MP.LandingO_mp : MP2 (vRank ζ) (LandingO (V := V)) := by
  intro Γ h j dh dj
  have hM := trans_vRank cζ.ord
  exact .and (MP.Ord_mp cζ dh)
    (.and (MP.Thin_mp cζ (MT.app_mt cζ dj dh))
      (.and (MP.TraceLaws_mp cζ dj dh dh)
        (.and (MP.ball hM dh (.mem (MT.app_mt cζ dj.old .last) (MT.app_mt cζ dj.old dh.old)))
          (.and (MP.ball hM dh (MP.ball hM dh.old
              (.imp (.mem MT.last.old .last)
                (.mem (MT.app_mt cζ dj.old.old MT.last.old) (MT.app_mt cζ dj.old.old .last)))))
            (.and (MP.CarryListsO_mp cζ dh dj) (MP.CarryMapsO_mp cζ dh dj))))))

/-! ## 4. `ordAdd`, `aboveSet`, and `past` inside `vRank ζ` -/

theorem ordAdd_mem_closedLimit {a b : V} (oa : Ord a) (ob : Ord b)
    (ha : a ∈ ζ) (hb : b ∈ ζ) : ordAdd a b ∈ ζ := by
  let S := bin (repl a (fun x => op ∅ x)) (repl b (fun y => op (succ ∅) y))
  have d0 : T₁ (fun (x : V) => op (∅ : V) x) := by definable
  have d1 : T₁ (fun (y : V) => op (succ (∅ : V)) y) := by definable
  have hSM : S ∈ vRank ζ := by
    have hsub : S ⊆ pow (pow (bin (succ (succ ∅)) (bin a b))) := by
      intro z hz
      rcases mem_bin.mp hz with h | h
      · obtain ⟨x, hx, rfl⟩ := (mem_repl d0).mp h
        exact op_mem_pow (mem_bin.mpr (.inl (mem_succ.mpr (.inl (self_mem_succ ∅)))))
          (mem_bin.mpr (.inr (mem_bin.mpr (.inl hx))))
      · obtain ⟨y, hy, rfl⟩ := (mem_repl d1).mp h
        exact op_mem_pow (mem_bin.mpr (.inl (self_mem_succ (succ ∅))))
          (mem_bin.mpr (.inr (mem_bin.mpr (.inr hy))))
    exact cζ.sub_mem
      (cζ.pow_mem (cζ.pow_mem (cζ.bin_mem (cζ.succ_mem (cζ.succ_mem cζ.empty_mem))
        (cζ.bin_mem (ord_mem_vRank cζ.ord ha) (ord_mem_vRank cζ.ord hb)))))
      hsub
  let gVal : V → V := fun z =>
    ifSet (∃ x, x ∈ a ∧ z = op ∅ x) (desc (fun x => z = op ∅ x))
      (ordAdd a (desc (fun y => z = op (succ ∅) y)))
  have dgVal : T₁ gVal := by unfold gVal; definable
  let g := graph S gVal
  have hg_zero : ∀ x, x ∈ a → app g (op ∅ x) = x := by
    intro x hx
    have hmem : op ∅ x ∈ S := mem_bin.mpr (.inl ((mem_repl d0).mpr ⟨x, hx, rfl⟩))
    rw [app_graph dgVal hmem]
    unfold gVal
    rw [ifSet_pos ⟨x, hx, rfl⟩]
    exact desc_eq (x := x) rfl fun _ h => (op_inj h).2.symm
  have hg_one : ∀ y, y ∈ b → app g (op (succ ∅) y) = ordAdd a y := by
    intro y hy
    have hmem : op (succ ∅) y ∈ S := mem_bin.mpr (.inr ((mem_repl d1).mpr ⟨y, hy, rfl⟩))
    rw [app_graph dgVal hmem]
    unfold gVal
    rw [ifSet_neg]
    · congr 1
      exact desc_eq (x := y) rfl fun _ h => (op_inj h).2.symm
    · rintro ⟨x, _, heq⟩
      have h01 : succ (∅ : V) = ∅ := (op_inj heq).1
      exact not_mem_empty ∅ (h01 ▸ self_mem_succ ∅)
  have hg_fun : IsFun g S (ordAdd a b) := by
    apply isFun_graph dgVal
    intro z hz
    rcases mem_bin.mp hz with h | h
    · obtain ⟨x, hx, rfl⟩ := (mem_repl d0).mp h
      rw [← app_graph dgVal hz, hg_zero x hx]
      exact ordAdd_le_left ob x hx
    · obtain ⟨y, hy, rfl⟩ := (mem_repl d1).mp h
      rw [← app_graph dgVal hz, hg_one y hy]
      exact ordAdd_strict_mono ob hy
  have hg_onto : Onto g S (ordAdd a b) := by
    refine ⟨hg_fun, fun z hz => ?_⟩
    by_cases hza : z ∈ a
    · exact ⟨op ∅ z, mem_bin.mpr (.inl ((mem_repl d0).mpr ⟨z, hza, rfl⟩)), hg_zero z hza⟩
    · let T := sep b (fun (y : V) => z ∈ succ (ordAdd a y))
      have dT : D₁ (fun (y : V) => z ∈ succ (ordAdd a y)) := by definable
      have hTne : T ≠ ∅ := by
        rw [ordAdd_eq ob, mem_bin] at hz
        obtain ⟨u, hu, hzu⟩ := mem_un.mp (hz.resolve_left hza)
        obtain ⟨y, hy, rfl⟩ := (mem_repl (show T₁ (fun (u : V) => succ (ordAdd a u)) by definable)).mp hu
        exact neEmpty_of_mem ((mem_sep dT).mpr ⟨hy, hzu⟩)
      obtain ⟨m, hmT, hmin⟩ := ob.minimal (fun _ h => ((mem_sep dT).mp h).1) hTne
      obtain ⟨hmb, hzm⟩ := (mem_sep dT).mp hmT
      rcases mem_succ.mp hzm with hlt | rfl
      · rw [ordAdd_eq (ob.mem hmb), mem_bin] at hlt
        obtain ⟨u, hu, hzu⟩ := mem_un.mp (hlt.resolve_left hza)
        obtain ⟨y, hy, rfl⟩ := (mem_repl (show T₁ (fun (u : V) => succ (ordAdd a u)) by definable)).mp hu
        have hyT : y ∈ T := (mem_sep dT).mpr ⟨ob.mem_trans hmb hy, hzu⟩
        exact (mem_not_self y (hmin y hyT y hy)).elim
      · exact ⟨op (succ ∅) m, mem_bin.mpr (.inr ((mem_repl d1).mpr ⟨m, hmb, rfl⟩)), hg_one m hmb⟩
  have hsub := Height.onto_bound (fun _ h => h) (ord_ordAdd oa ob) hg_onto
  have hbd : Height.bound S ∈ ζ := cζ.bound_closed S hSM
  exact cζ.ord.subset_mem (ord_ordAdd oa ob) (cζ.limit _ hbd)
    (fun u hu => mem_succ.mpr (.inl (hsub u hu)))

theorem MT.ordAddStep_mt {Γ : Ctx V} {a x g : Γ.I → V}
    (da : MT (vRank ζ) Γ a) (dx : MT (vRank ζ) Γ x) (dg : MT (vRank ζ) Γ g) :
    MT (vRank ζ) Γ (fun i => ordAddStep (a i) (x i) (g i)) := by
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ.more (fun j =>
      ∀ z, z ∈ vRank ζ → (z ∈ j.2 ↔ z ∈ a j.1 ∨ ∃ y, y ∈ x j.1 ∧ z ∈ succ (app (g j.1) y))) :=
    MP.all (p := fun (j : Γ.more.I) z => z ∈ j.2 ↔ z ∈ a j.1 ∨ ∃ y, y ∈ x j.1 ∧ z ∈ succ (app (g j.1) y))
      (.iff (.mem .last MT.last.old)
        (.or (.mem .last da.old.old)
          (MP.bex hM dx.old.old (.mem MT.last.old (MT.succ_mt cζ (MT.app_mt cζ dg.old.old.old .last))))))
  refine MT.unique (p := fun i w =>
      ∀ z, z ∈ vRank ζ → (z ∈ w ↔ z ∈ a i ∨ ∃ y, y ∈ x i ∧ z ∈ succ (app (g i) y))) dP ?_
  intro i hi
  have haM := da.inM hi
  have hgM := dg.inM hi
  have drep : T₁ (fun (y : V) => succ (app (g i) y)) := by definable
  have hvalM : ordAddStep (a i) (x i) (g i) ∈ vRank ζ := by
    let B := bin (succ (∅ : V)) (bin (un (un (g i))) (un (un (un (g i)))))
    have hBM : B ∈ vRank ζ :=
      cζ.bin_mem (cζ.succ_mem cζ.empty_mem)
        (cζ.bin_mem (cζ.un_mem (cζ.un_mem hgM)) (cζ.un_mem (cζ.un_mem (cζ.un_mem hgM))))
    have hsub : un (repl (x i) (fun y => succ (app (g i) y))) ⊆ B := by
      intro z hz
      obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
      obtain ⟨y, _, rfl⟩ := (mem_repl drep).mp hu
      by_cases hex : ∃ w, ∀ v, op y v ∈ g i ↔ v = w
      · have hw_eq : app (g i) y = Classical.choose hex := by
          unfold app desc; rw [dif_pos hex]
        have hop : op y (app (g i) y) ∈ g i := by
          rw [hw_eq]; exact (Classical.choose_spec hex _).mpr rfl
        have hmem : app (g i) y ∈ un (un (g i)) :=
          mem_un.mpr ⟨up y (app (g i) y), mem_un.mpr ⟨op y (app (g i) y), hop, mem_up.mpr (.inr rfl)⟩,
            mem_up.mpr (.inr rfl)⟩
        rcases mem_succ.mp hzu with hlt | rfl
        · exact mem_bin.mpr (.inr (mem_bin.mpr (.inr (mem_un.mpr ⟨_, hmem, hlt⟩))))
        · exact mem_bin.mpr (.inr (mem_bin.mpr (.inl hmem)))
      · have h0 : app (g i) y = ∅ := by unfold app desc; rw [dif_neg hex]
        rw [h0] at hzu
        exact mem_bin.mpr (.inl hzu)
    exact cζ.bin_mem haM (cζ.sub_mem hBM hsub)
  have hspec : ∀ z, z ∈ ordAddStep (a i) (x i) (g i) ↔
      z ∈ a i ∨ ∃ y, y ∈ x i ∧ z ∈ succ (app (g i) y) := by
    intro z; unfold ordAddStep; rw [mem_bin, mem_un]
    refine or_congr_right ?_
    constructor
    · rintro ⟨u, hu, hzu⟩
      obtain ⟨y, hy, rfl⟩ := (mem_repl drep).mp hu
      exact ⟨y, hy, hzu⟩
    · rintro ⟨y, hy, hzy⟩
      exact ⟨succ (app (g i) y), (mem_repl drep).mpr ⟨y, hy, rfl⟩, hzy⟩
  refine ⟨hvalM, fun w hwM => ?_⟩
  constructor
  · intro hw
    apply ext; intro z
    constructor
    · intro hz; exact (hspec z).mpr ((hw z (hM _ hwM _ hz)).mp hz)
    · intro hz; exact (hw z (hM _ hvalM _ hz)).mpr ((hspec z).mp hz)
  · rintro rfl; exact fun z _ => hspec z

theorem ordAddRec_mem_vRank {a b : V} (oa : Ord a) (ob : Ord b)
    (ha : a ∈ ζ) (hb : b ∈ ζ) :
    recGraph (succ b) (fun u v => u ∈ v) (ordAddStep a) ∈ vRank ζ := by
  have hab : ordAdd a b ∈ ζ := ordAdd_mem_closedLimit cζ oa ob ha hb
  have ds : T₂ (ordAddStep a) := by intro Γ x g dx dg; exact ordAddStep_df (.par a) dx dg
  have d := @defRecVal V _ (fun u v => u ∈ v) (ordAddStep a) (succ b) (by definable) ds
  have hfun : IsFun (recGraph (succ b) (fun u v => u ∈ v) (ordAddStep a))
      (succ b) (succ (ordAdd a b)) := by
    refine ⟨?_, fun y hy => ?_⟩
    · apply ext; intro z; unfold recGraph
      rw [mem_graph d, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph d hx]
    · have hy_eq : app (recGraph (succ b) (fun u v => u ∈ v) (ordAddStep a)) y = ordAdd a y := by
        unfold ordAdd
        exact ordAdd_rec_agree ob.succ (ob.succ.mem hy).succ hy (self_mem_succ y)
      rw [hy_eq]
      rcases mem_succ.mp hy with hlt | rfl
      · exact mem_succ.mpr (.inl (ordAdd_strict_mono ob hlt))
      · exact self_mem_succ _
  exact trans_vRank cζ.ord _
    (cζ.funcs_mem (cζ.succ_mem (ord_mem_vRank cζ.ord hb))
      (cζ.succ_mem (ord_mem_vRank cζ.ord hab))) _
    (mem_funcs.mpr hfun)

def ordAddRecG (a b : V) : V :=
  ifSet (Ord a ∧ Ord b) (recGraph (succ b) (fun u v => u ∈ v) (ordAddStep a)) ∅

theorem MT.ordAddRecG_mt : MT2 (vRank ζ) (ordAddRecG (V := V)) := by
  intro Γ a b da db
  have dP : MP (vRank ζ) Γ.more (fun j =>
      ((Ord (a j.1) ∧ Ord (b j.1)) ∧
        IsRecGraph (vRank ζ) (succ (b j.1)) (ordAddStep (a j.1)) j.2) ∨
      (¬ (Ord (a j.1) ∧ Ord (b j.1)) ∧ j.2 = ∅)) :=
    .or (.and (.and (MP.Ord_mp cζ da.old) (MP.Ord_mp cζ db.old))
          (MT.isRecGraph_mp cζ (MT.succ_mt cζ db.old) .last
            (MT.ordAddStep_mt cζ da.old.old .last MT.last.old)))
      (.and (.neg (.and (MP.Ord_mp cζ da.old) (MP.Ord_mp cζ db.old)))
        (.eq .last (MT.empty_mt cζ)))
  refine MT.unique (p := fun i g =>
      ((Ord (a i) ∧ Ord (b i)) ∧
        IsRecGraph (vRank ζ) (succ (b i)) (ordAddStep (a i)) g) ∨
      (¬ (Ord (a i) ∧ Ord (b i)) ∧ g = ∅)) dP ?_
  intro i hi
  have haM := da.inM hi
  have hbM := db.inM hi
  by_cases hab : Ord (a i) ∧ Ord (b i)
  · unfold ordAddRecG; rw [ifSet_pos hab]
    have haζ := (cζ.ord_mem_iff hab.1).mp haM
    have hbζ := (cζ.ord_mem_iff hab.2).mp hbM
    have hrecM := ordAddRec_mem_vRank cζ hab.1 hab.2 haζ hbζ
    have ds : T₂ (ordAddStep (a i)) := by intro Δ x g dx dg; exact ordAddStep_df (.par (a i)) dx dg
    refine ⟨hrecM, fun g hgM => ?_⟩
    constructor
    · rintro (⟨_, hrg⟩ | ⟨hno, _⟩)
      · exact (isRecGraph_iff_eq cζ (by definable) ds (mem_wfOn (succ (b i)))
          (ordAddStep_local hab.2.succ) hrecM hgM).mp hrg
      · exact (hno hab).elim
    · rintro rfl
      exact .inl ⟨hab, (isRecGraph_iff_eq cζ (by definable) ds (mem_wfOn (succ (b i)))
        (ordAddStep_local hab.2.succ) hrecM hrecM).mpr rfl⟩
  · unfold ordAddRecG; rw [ifSet_neg hab]
    refine ⟨cζ.empty_mem, fun g _ => ?_⟩
    constructor
    · rintro (⟨ho, _⟩ | ⟨_, rfl⟩)
      · exact (hab ho).elim
      · rfl
    · rintro rfl; exact .inr ⟨hab, rfl⟩

def ordAddG (a b : V) : V := app (ordAddRecG a b) b

omit cζ in
theorem ordAddG_of_ord {a b : V} (oa : Ord a) (ob : Ord b) : ordAddG a b = ordAdd a b := by
  unfold ordAddG ordAddRecG ordAdd; rw [ifSet_pos ⟨oa, ob⟩]

theorem MT.ordAddG_mt : MT2 (vRank ζ) (ordAddG (V := V)) := fun da db =>
  MT.app_mt cζ (MT.ordAddRecG_mt cζ da db) db

theorem MT.aboveSet_mt : MT1 (vRank ζ) (aboveSet (V := V)) := fun dA =>
  MT.succ_mt cζ (MT.un_mt cζ (MT.sep_mt cζ dA (MP.Ord_mp cζ .last) (fun _ => defOrd)))

theorem past_mem_closedLimit {A : V} (hA : A ∈ vRank ζ) : past A ∈ ζ := by
  have habvM : aboveSet A ∈ vRank ζ :=
    cζ.succ_mem (cζ.un_mem (cζ.sep_mem defOrd hA))
  have oabv : Ord (aboveSet A) := ord_aboveSet A
  have habvζ : aboveSet A ∈ ζ := (cζ.ord_mem_iff oabv).mp habvM
  let q := past (up (aboveSet A) (aboveSet A))
  have hqζ : q ∈ ζ := cζ.past_closed (aboveSet A) habvζ
  obtain ⟨oq, tq, hq_cov⟩ := past_spec (fun _ ha => exists_thin_above ha) (up (aboveSet A) (aboveSet A))
  have habv_in_q : aboveSet A ∈ q := hq_cov _ oabv (mem_up.mpr (.inl rfl))
  obtain ⟨op, tp, _⟩ := past_spec (fun _ ha => exists_thin_above ha) A
  have hle : past A ⊆ q := by
    have hspec : Ord (past A) ∧ Thin (past A) ∧ aboveSet A ∈ past A ∧
        ∀ x, Ord x → Thin x → aboveSet A ∈ x → past A ⊆ x := by
      obtain ⟨h, oh, th, hi⟩ := exists_thin_above oabv
      let P := fun (b : V) => Thin b ∧ aboveSet A ∈ b
      have dp : D₁ P := by unfold P; definable
      have mh : h ∈ sep (succ h) P := (mem_sep dp).mpr ⟨self_mem_succ _, th, hi⟩
      obtain ⟨m, hm, least⟩ := oh.succ.minimal
        (fun _ hx => ((mem_sep dp).mp hx).1) (neEmpty_of_mem mh)
      obtain ⟨bm, tm, im⟩ := (mem_sep dp).mp hm
      have om := oh.succ.mem bm
      have low : ∀ x, Ord x → Thin x → aboveSet A ∈ x → m ⊆ x := by
        intro x ox tx ix
        by_cases bx : x ∈ succ h
        · exact least x ((mem_sep dp).mpr ⟨bx, tx, ix⟩)
        · exact fun _ z => oh.succ.of_not_mem ox bx _ (oh.succ.mem_trans bm z)
      have eq : past A = m := by
        unfold past
        apply desc_eq ⟨om, tm, im, low⟩
        rintro x ⟨ox, tx, ix, minx⟩
        exact ext fun z => ⟨minx m om tm im z, low x ox tx ix z⟩
      rw [eq]
      exact ⟨om, tm, im, low⟩
    exact hspec.2.2.2 q oq tq habv_in_q
  exact cζ.ord.subset_mem op (cζ.limit q hqζ) (fun u hu => mem_succ.mpr (.inl (hle u hu)))

theorem MT.past_mt : MT1 (vRank ζ) (past (V := V)) := by
  intro Γ A dA
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ.more (fun j =>
      Ord j.2 ∧ Thin j.2 ∧ aboveSet (A j.1) ∈ j.2 ∧
      ∀ x, x ∈ vRank ζ → Ord x → Thin x → aboveSet (A j.1) ∈ x → j.2 ⊆ x) :=
    .and (MP.Ord_mp cζ .last)
      (.and (MP.Thin_mp cζ .last)
        (.and (.mem (MT.aboveSet_mt cζ dA.old) .last)
          (MP.all (p := fun (j : Γ.more.I) x => Ord x → Thin x → aboveSet (A j.1) ∈ x → j.2 ⊆ x)
            (.imp (MP.Ord_mp cζ .last)
              (.imp (MP.Thin_mp cζ .last)
                (.imp (.mem (MT.aboveSet_mt cζ dA.old.old) .last)
                  (MT.sub hM MT.last.old .last)))))))
  refine MT.unique (p := fun i h =>
      Ord h ∧ Thin h ∧ aboveSet (A i) ∈ h ∧
      ∀ x, x ∈ vRank ζ → Ord x → Thin x → aboveSet (A i) ∈ x → h ⊆ x) dP ?_
  intro i hi
  have hAM := dA.inM hi
  have hpζ := past_mem_closedLimit cζ hAM
  have hpM := ord_mem_vRank cζ.ord hpζ
  have hspec : Ord (past (A i)) ∧ Thin (past (A i)) ∧ aboveSet (A i) ∈ past (A i) ∧
      ∀ x, Ord x → Thin x → aboveSet (A i) ∈ x → past (A i) ⊆ x := by
    have oabv := ord_aboveSet (A i)
    obtain ⟨h, oh, th, hi'⟩ := exists_thin_above oabv
    let P := fun (b : V) => Thin b ∧ aboveSet (A i) ∈ b
    have dp : D₁ P := by unfold P; definable
    have mh : h ∈ sep (succ h) P := (mem_sep dp).mpr ⟨self_mem_succ _, th, hi'⟩
    obtain ⟨m, hm, least⟩ := oh.succ.minimal
      (fun _ hx => ((mem_sep dp).mp hx).1) (neEmpty_of_mem mh)
    obtain ⟨bm, tm, im⟩ := (mem_sep dp).mp hm
    have om := oh.succ.mem bm
    have low : ∀ x, Ord x → Thin x → aboveSet (A i) ∈ x → m ⊆ x := by
      intro x ox tx ix
      by_cases bx : x ∈ succ h
      · exact least x ((mem_sep dp).mpr ⟨bx, tx, ix⟩)
      · exact fun _ z => oh.succ.of_not_mem ox bx _ (oh.succ.mem_trans bm z)
    have eq : past (A i) = m := by
      unfold past
      apply desc_eq ⟨om, tm, im, low⟩
      rintro x ⟨ox, tx, ix, minx⟩
      exact ext fun z => ⟨minx m om tm im z, low x ox tx ix z⟩
    rw [eq]
    exact ⟨om, tm, im, low⟩
  refine ⟨hpM, fun y _ => ?_⟩
  constructor
  · rintro ⟨oy, ty, hy, hymin⟩
    exact ext fun z => ⟨hymin _ hpM hspec.1 hspec.2.1 hspec.2.2.1 z, hspec.2.2.2 y oy ty hy z⟩
  · rintro rfl
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, fun x _ ox tx hx => hspec.2.2.2 x ox tx hx⟩

/-! ## 5. Headline preservation theorems for `Elementary (vRank ζ) j` -/

omit cζ in
theorem Elementary.mem_iff {M j x y : V} (e : Elementary M j) (hx : x ∈ M) (hy : y ∈ M) :
    x ∈ y ↔ app j x ∈ app j y := by
  have dp : MP2 M (fun u v => u ∈ v) := fun du dv => .mem du dv
  exact e.preserves_MP2 (p := fun u v => u ∈ v) dp hx hy

omit cζ in
theorem Elementary.sub_iff {M j x y : V} (e : Elementary M j) (hM : TransSet M)
    (hx : x ∈ M) (hy : y ∈ M) : x ⊆ y ↔ app j x ⊆ app j y := by
  have dp : MP2 M (fun u v => u ⊆ v) := fun du dv => MT.sub hM du dv
  exact e.preserves_MP2 (p := fun u v => u ⊆ v) dp hx hy

theorem Elementary.fixes_omega {j : V} (e : Elementary (vRank ζ) j) :
    ∀ x, x ∈ omega V → app j x = x := by
  have hM := trans_vRank cζ.ord
  have h0 : app j ∅ = ∅ := e.preserves_MT0 (MT.empty_mt cζ)
  have hsucc : ∀ x, x ∈ omega V → app j (succ x) = succ (app j x) := fun x hx =>
    e.preserves_MT1 (MT.succ_mt cζ) (hM _ cζ.omega_vRank _ hx)
  exact omega_fixed (by definable) h0 hsucc

theorem Elementary.action_of_closedLimit {j θ : V} (e : Elementary (vRank ζ) j)
    (hθ : θ ∈ vRank ζ) (hfix : app j θ = θ) : Action θ j := by
  have hM := trans_vRank cζ.ord
  have haM : arena θ ∈ vRank ζ := cζ.arena_mem hθ
  have hAfix : app j (arena θ) = arena θ := by
    rw [e.preserves_MT1 (MT.arena_mt cζ) hθ, hfix]
  refine ⟨?_, e.fixes_omega cζ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hfix]
    exact (e.mem_iff (hM _ hθ _ hx) hθ).mp hx
  · intro x hx
    rw [← hAfix]
    exact (e.mem_iff (hM _ haM _ hx) haM).mp hx
  · intro x hx y hy
    exact e.mem_iff (hM _ haM _ hx) (hM _ haM _ hy)
  · intro x hx y hy
    exact e.sub_iff hM (hM _ haM _ hx) (hM _ haM _ hy)
  · intro x hx y hy
    exact e.preserves_MT2 (MT.cap_mt cζ) (hM _ haM _ hx) (hM _ haM _ hy)
  · intro x hx y hy
    exact e.preserves_MT2 (MT.diff_mt cζ) (hM _ haM _ hx) (hM _ haM _ hy)
  · intro x hx y hy
    exact e.preserves_MT2 (MT.app_mt cζ) (hM _ haM _ hx) (hM _ haM _ hy)
  · intro f hf a ha b hb
    exact e.preserves_MP3 (MP.IsFun_mp cζ) (hM _ haM _ hf) (hM _ haM _ ha) (hM _ haM _ hb)
  · intro a ha f hf g hg
    exact e.preserves_MT3 (MT.less_mt cζ) (hM _ haM _ ha) (hM _ haM _ hf) (hM _ haM _ hg)
  · intro k hk D hD
    have hkM := hM _ hθ _ hk
    have hDM := hM _ haM _ hD
    rw [e.mem_iff hDM (cζ.sub_mem (cζ.pow_mem (cζ.pow_mem hkM)) (KW_sub k k)),
      e.preserves_MT2 (MT.KW_mt cζ) hkM hkM]
  · intro k hk D hD
    have hkM := hM _ hθ _ hk
    have hDM := hM _ haM _ hD
    have hkrM : kRank k k ∈ vRank ζ := (MT.kRank_mt cζ (Γ := (Ctx.nil V).more) .last .last).inM
      ((InM.nil (vRank ζ) ()).more hkM)
    rw [e.preserves_MT2 (MT.app_mt cζ) hkrM hDM, e.preserves_MT2 (MT.kRank_mt cζ) hkM hkM]
  · intro k hk s hs
    exact e.preserves_MP2 (MP.ListAt_mp cζ) (hM _ hθ _ hk) (hM _ haM _ hs)

theorem Elementary.thinAction_of_closedLimit {j θ : V} (e : Elementary (vRank ζ) j)
    (hθ : θ ∈ vRank ζ) (hfix : app j θ = θ) : ThinAction θ j := by
  have hM := trans_vRank cζ.ord
  have haM : arena θ ∈ vRank ζ := cζ.arena_mem hθ
  refine ⟨e.action_of_closedLimit cζ hθ hfix, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact e.preserves_MT1 (MT.pow_mt cζ) (hM _ hθ _ hx)
  · intro x hx
    rw [e.preserves_MT1 (MT.pow_mt cζ) (cζ.pow_mem (hM _ hθ _ hx)),
      e.preserves_MT1 (MT.pow_mt cζ) (hM _ hθ _ hx)]
  · intro g hg s hs k hk
    exact e.preserves_MP3 (MP.Onto_mp cζ) (hM _ haM _ hg) (hM _ haM _ hs) (hM _ hθ _ hk)
  · intro k hk
    exact e.preserves_MP1 (MP.Thin_mp cζ) (hM _ hθ _ hk)

theorem Elementary.lowerMap_of_closedLimit {j θ : V} (e : Elementary (vRank ζ) j)
    (oθ : Ord θ) (hθ : θ ∈ vRank ζ) (hfix : app j θ = θ) :
    LowerMap θ (localRecord θ) j := by
  have hM := trans_vRank cζ.ord
  have haM : arena θ ∈ vRank ζ := cζ.arena_mem hθ
  have hrecM : localRecord θ ∈ vRank ζ := localRecord_mem_vRank cζ oθ hθ
  have hrec_fix : app j (localRecord θ) = localRecord θ := by
    rw [← localRecordG_of_ord oθ, e.preserves_MT1 (MT.localRecordG_mt cζ) hθ, hfix]
  refine ⟨e.action_of_closedLimit cζ hθ hfix, ?_⟩
  intro k hk a ha
  have hkM := hM _ hθ _ hk
  have haM' := hM _ haM _ ha
  have happ1M : app (localRecord θ) k ∈ vRank ζ :=
    (MT.app_mt cζ (Γ := (Ctx.nil V).more.more) MT.last.old .last).inM
      (((InM.nil (vRank ζ) ()).more hrecM).more hkM)
  rw [e.preserves_MT2 (MT.app_mt cζ) happ1M haM',
    e.preserves_MT2 (MT.app_mt cζ) hrecM hkM, hrec_fix]

theorem Elementary.landing_of_closedLimit {j h : V} (e : Elementary (vRank ζ) j)
    (oh : Ord h) (hh : h ∈ vRank ζ) (th : Thin h) : Landing h j := by
  have hM := trans_vRank cζ.ord
  have ojh : Ord (app j h) := (e.preserves_MP1 (MP.Ord_mp cζ) hh).mp oh
  have hkwM : KW h h ∈ vRank ζ := cζ.sub_mem (cζ.pow_mem (cζ.pow_mem hh)) (KW_sub h h)
  have htmM : testMaps h ∈ vRank ζ := cζ.funcs_mem (cζ.arena_mem (cζ.succ_mem hh)) (cζ.arena_mem (cζ.succ_mem hh))
  refine ⟨(e.preserves_MP1 (MP.Thin_mp cζ) hh).mp th, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨ojh, ?_, ?_, ?_, ?_⟩
    · intro A B hA hB
      exact e.preserves_MT2 (MT.cap_mt cζ) (cζ.sub_mem hh hA) (cζ.sub_mem hh hB)
    · intro A hA
      exact e.preserves_MT2 (MT.diff_mt cζ) hh (cζ.sub_mem hh hA)
    · intro f hf
      have hfM : f ∈ vRank ζ := hM _ (cζ.funcs_mem hh hh) _ (mem_funcs.mpr hf)
      exact (e.preserves_MP3 (MP.IsFun_mp cζ) hfM hh hh).mp hf
    · intro f g hf hg
      have hfM : f ∈ vRank ζ := hM _ (cζ.funcs_mem hh hh) _ (mem_funcs.mpr hf)
      have hgM : g ∈ vRank ζ := hM _ (cζ.funcs_mem hh hh) _ (mem_funcs.mpr hg)
      exact e.preserves_MT3 (MT.less_mt cζ) hh hfM hgM
  · intro x hx
    exact (e.mem_iff (hM _ hh _ hx) hh).mp hx
  · intro x hx y hy hxy
    exact (e.mem_iff (hM _ hh _ hx) (hM _ hh _ hy)).mp hxy
  · constructor
    · intro D hD
      rw [← e.preserves_MT2 (MT.KW_mt cζ) hh hh]
      exact (e.mem_iff (hM _ hkwM _ hD) hkwM).mp hD
    · intro s ls
      have hsM : s ∈ vRank ζ :=
        hM _ (cζ.funcs_mem cζ.omega_vRank (cζ.pow_mem (cζ.pow_mem hh))) _ (mem_funcs.mpr ls)
      refine ⟨(e.preserves_MP2 (MP.ListAt_mp cζ) hh hsM).mp ls, ?_, ?_⟩
      · intro n hn
        rw [e.preserves_MT2 (MT.app_mt cζ) hsM (hM _ cζ.omega_vRank _ hn),
          e.fixes_omega cζ n hn]
      · rw [← rowO_eq oh, ← rowO_eq ojh]
        exact e.preserves_MT2 (MT.rowO_mt cζ) hh hsM
  · intro t ht lg
    have htM : t ∈ vRank ζ := hM _ htmM _ ht
    refine ⟨(LocalGoodO_iff ojh).mp ((e.preserves_MP2 (MP.LocalGoodO_mp cζ) hh htM).mp ((LocalGoodO_iff oh).mpr lg)),
      e.preserves_MT2 (MT.movedSet_mt cζ) htM hh, ?_⟩
    intro x hx
    exact e.preserves_MT2 (MT.app_mt cζ) htM (hM _ hh _ hx)

theorem Elementary.landing_iff {j h i : V} (e : Elementary (vRank ζ) j)
    (oh : Ord h) (hh : h ∈ vRank ζ) (hi : i ∈ vRank ζ) :
    Landing h i ↔ Landing (app j h) (app j i) := by
  have ojh : Ord (app j h) := (e.preserves_MP1 (MP.Ord_mp cζ) hh).mp oh
  rw [← LandingO_iff oh, ← LandingO_iff ojh]
  exact e.preserves_MP2 (MP.LandingO_mp cζ) hh hi

theorem Elementary.ordAdd_map {j a b : V} (e : Elementary (vRank ζ) j)
    (oa : Ord a) (ob : Ord b) (ha : a ∈ vRank ζ) (hb : b ∈ vRank ζ) :
    app j (ordAdd a b) = ordAdd (app j a) (app j b) := by
  have oja : Ord (app j a) := (e.preserves_MP1 (MP.Ord_mp cζ) ha).mp oa
  have ojb : Ord (app j b) := (e.preserves_MP1 (MP.Ord_mp cζ) hb).mp ob
  rw [← ordAddG_of_ord oa ob, ← ordAddG_of_ord oja ojb]
  exact e.preserves_MT2 (MT.ordAddG_mt cζ) ha hb

theorem Elementary.past_map {j A : V} (e : Elementary (vRank ζ) j) (hA : A ∈ vRank ζ) :
    app j (past A) = past (app j A) :=
  e.preserves_MT1 (MT.past_mt cζ) hA

end KetonenMT

end
end Bk


