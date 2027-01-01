import LeastRankBerkeleyTailShiftAnnihilation

/-!
# Wave 58 Gen-168 (`LW-512`): `RankBerkeley ↔ IntRankBerkeley`, Choiceless `Extendible(κ)`,
# & Mutual Exclusion `ZF ⊢ ¬(ChoicelessExtendible κ ∧ LeastRankBerkeley lam ∧ κ ⊆ lam)`

Built directly on top of `LeastRankBerkeleyTailShiftAnnihilation.lean` in pure first-order `ZF`
(zero `AC`, zero `DC`, zero external axioms beyond `Classical.choice` / `propext` / `Quot.sound`
already inherent in the `Bk` framework).

## Contents
1. **Section 1 — Unconditional Equivalence `RankBerkeley lam ↔ IntRankBerkeley lam`:**
   Generalizes the top-5 rank pinning argument (`b := ordAdd χ (succ β)`, `τTop := b + 5`,
   `ClosedLimit χ` closed under `thetaOrd`) from `LeastRankBerkeley.lean` to prove
   - `RankBerkeley.toIntRankBerkeley`
   - `rankBerkeley_iff_intRankBerkeley`
   - `IntRankBerkeley_df`, `RankBerkeley_df`
   - `RankBerkeley.not_failAt`
   - `exists_leastRankBerkeley_of_rankBerkeley`
2. **Section 2 — Cross-Height `ElemEmbV`, Uniform `ClosedLimit` Compilation (`UT_CL` / `UP_CL`),
   & Choiceless `ChoicelessExtendible κ`:**
   - `ElemEmbV (M N p : V) : Prop`
   - `ChoicelessExtendible (κ : V) : Prop`
   - `UT_CL` / `UP_CL` with `UT_CL.compile` / `UP_CL.compile` producing a single `Bk.Formula`
     uniform across all `ClosedLimit ζ`, culminating in `UP_CL.FailAt_up` and
     `ElemEmbV.preserves_FailAt`
   - `choicelessExtendible_reflects_sigma2` (choiceless $\Sigma_2$ downward reflection)
3. **Section 3 — Headline Cross-Axis Mutual Exclusion (Zero `AC`, Zero `DC`):**
   - `no_choicelessExtendible_le_leastRankBerkeley`
   - `choicelessExtendible_rankBerkeley_reflects_below`
4. **Section 4 — Breakthrough II Ordinal-Coding Obstructions in First-Order `ZF`:**
   - `leastRankBerkeley_fixed_map_misses_moved_singletons`
   - `leastRankBerkeley_no_fixed_surj_onto_pow_lam_of_fixed_dom`
   - `leastRankBerkeley_no_fixed_surj_onto_pow_lam_sub_crit`
5. **Section 5 — `Bk.ModelsZFAxioms.*` Lifts.**
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Unconditional Equivalence `RankBerkeley lam ↔ IntRankBerkeley lam` -/

/-- General top-5 rank pinning: for any `RankBerkeley lam`, any `α ∈ lam`, and any ordinal
`β` with `lam ⊆ β`, there exist a `ClosedLimit χ` strictly above `bin lam β`, an embedding
`j : V_χ ≺ V_χ` fixing `β ∈ χ`, and `κ` with `CriticalAt j κ ∧ α ∈ κ ∧ κ ∈ lam`. -/
theorem RankBerkeley.exists_fixing_embedding {lam α β : V} (hr : RankBerkeley lam)
    (hα : α ∈ lam) (oβ : Ord β) (hlam_sub_β : lam ⊆ β) :
    ∃ χ j κ : V, ClosedLimit χ ∧ lam ∈ χ ∧ β ∈ χ ∧
      Elementary (vRank χ) j ∧ CriticalAt j κ ∧ α ∈ κ ∧ κ ∈ lam ∧ app j β = β := by
  have olam : Ord lam := hr.1
  have h0lam : (∅ : V) ∈ lam := by
    obtain ⟨x, hx⟩ := exists_mem hr.2.1
    rcases ord_empty.trichotomy (olam.mem hx) with hlt | rfl | hgt
    · exact olam.mem_trans hx hlt
    · exact hx
    · exact (not_mem_empty x hgt).elim
  have h0β : (∅ : V) ∈ β := hlam_sub_β ∅ h0lam
  -- 1. Build a `ClosedLimit` cardinal `χ > max(lam, β)` closed under `thetaOrd`.
  obtain ⟨χ, cχ, hbinχ, hθclosed⟩ := exists_closedLimit_above (ord_bin olam oβ)
    thetaOrd thetaOrd_df (fun γ _ => ord_thetaOrd γ)
  have hlamχ : lam ∈ χ :=
    cχ.ord.subset_mem olam hbinχ (fun _ h => mem_bin.mpr (.inl h))
  have hβχ : β ∈ χ :=
    cχ.ord.subset_mem oβ hbinχ (fun _ h => mem_bin.mpr (.inr h))
  have hNoSurjχ : NoSurj χ := noSurj_of_thetaOrd_closed cχ.ord hθclosed
  -- 2. Code `β` inside `V_{b+5}` where `b := ordAdd χ (succ β)`.
  let b := ordAdd χ (succ β)
  have ob : Ord b := ord_ordAdd cχ.ord oβ.succ
  have hχb : χ ∈ b := by
    have h1 := ordAdd_strict_mono (a := χ) oβ.succ (mem_succ.mpr (.inl h0β))
    rwa [ordAdd_zero] at h1
  let b1 := succ b
  let b2 := succ b1
  let b3 := succ b2
  let b4 := succ b3
  let τTop := succ b4
  have ob1 : Ord b1 := ob.succ
  have ob2 : Ord b2 := ob1.succ
  have ob3 : Ord b3 := ob2.succ
  have ob4 : Ord b4 := ob3.succ
  have oTop : Ord τTop := ob4.succ
  have hM := trans_vRank oTop
  have hβb : β ∈ b := ob.mem_trans hχb hβχ
  have hlam_sub_Top : lam ⊆ τTop := fun u hu =>
    mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl
      (mem_succ.mpr (.inl (ob.mem_trans hβb (hlam_sub_β u hu)))))))))))
  -- 3. Obtain `j' : V_{b+5} ≺ V_{b+5}` with `α < crit(j') = κ < lam`.
  obtain ⟨j', ej', κ, cp', hακ, hκlam⟩ := hr.2.2 α hα τTop oTop hlam_sub_Top
  -- 4. Pin `b4, b3, b2, b1, b` as fixed points of `j'`.
  have hb4M : b4 ∈ vRank τTop := ord_mem_vRank oTop (self_mem_succ b4)
  have hb3M : b3 ∈ vRank τTop := ord_mem_vRank oTop (mem_succ.mpr (.inl (self_mem_succ b3)))
  have hb2M : b2 ∈ vRank τTop := ord_mem_vRank oTop (mem_succ.mpr (.inl (mem_succ.mpr (.inl (self_mem_succ b2)))))
  have hb1M : b1 ∈ vRank τTop :=
    ord_mem_vRank oTop (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (self_mem_succ b1)))))))
  have hbM : b ∈ vRank τTop :=
    ord_mem_vRank oTop (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (self_mem_succ b)))))))))
  have hMaxOrd_mp : MP1 (vRank τTop) (fun x => Ord x ∧ ∀ y, y ∈ vRank τTop → Ord y → x ∉ y) := by
    intro Γ x dx
    exact .and (MP.Ord_trans hM dx)
      (MP.all (p := fun (i : Γ.I) y => Ord y → x i ∉ y) (.imp (MP.Ord_trans hM .last) (MT.notMem dx.old .last)))
  have hb4Max : Ord b4 ∧ ∀ y, y ∈ vRank τTop → Ord y → b4 ∉ y := by
    refine ⟨ob4, fun y hyM oy hb4y => ?_⟩
    have hyTop : y ∈ τTop := (ord_mem_vRank_iff oTop oy).mp hyM
    rcases mem_succ.mp hyTop with hlt | rfl
    · exact mem_asymm hb4y hlt
    · exact mem_not_self b4 hb4y
  have hjb4Max := (ej'.preserves_MP1 (p := fun x => Ord x ∧ ∀ y, y ∈ vRank τTop → Ord y → x ∉ y) hMaxOrd_mp hb4M).mp hb4Max
  have hfix_b4 : app j' b4 = b4 := by
    have hjb4Top : app j' b4 ∈ τTop := (ord_mem_vRank_iff oTop hjb4Max.1).mp (ej'.1.app hb4M)
    rcases mem_succ.mp hjb4Top with hlt | heq
    · exact (hjb4Max.2 b4 hb4M ob4 hlt).elim
    · exact heq
  have stepDown : ∀ {x y : V}, Ord x → x ∈ vRank τTop → y ∈ vRank τTop →
      y = succ x → app j' y = y → app j' x = x := by
    intro x y ox hxM hyM hyeq hfixy
    have h1 := (ej'.preserves_MP2 (p := fun a b' => b' = succ a) (MP.IsSucc_trans hM) hxM hyM).mp hyeq
    rw [hfixy, hyeq] at h1
    have ojx : Ord (app j' x) := (ej'.preserves_MP1 (MP.Ord_trans hM) hxM).mp ox
    exact (ox.succ_inj ojx h1).symm
  have hfix_b3 : app j' b3 = b3 := stepDown ob3 hb3M hb4M rfl hfix_b4
  have hfix_b2 : app j' b2 = b2 := stepDown ob2 hb2M hb3M rfl hfix_b3
  have hfix_b1 : app j' b1 = b1 := stepDown ob1 hb1M hb2M rfl hfix_b2
  have hfix_b : app j' b = b := stepDown ob hbM hb1M rfl hfix_b1
  -- 5. Pin `χ` as the unique largest `NoSurjIn (vRank τTop)` ordinal below `b`.
  have hχM : χ ∈ vRank τTop := hM b hbM χ hχb
  have hNoSurjInχ : NoSurjIn (vRank τTop) χ := by
    refine ⟨cχ.ord, fun γ hγ ⟨f, _, hf⟩ => ?_⟩
    obtain ⟨g, hg⟩ := isOntoIn_to_onto hM hχM hf
    exact hNoSurjχ γ hγ g hg
  have hNoneAboveχ : ∀ ξ, ξ ∈ b → χ ∈ ξ → ¬ NoSurjIn (vRank τTop) ξ := by
    intro ξ hξb hχξ hNS
    obtain ⟨G, hGb3, hGonto⟩ := exists_onto_mem_vRank cχ oβ hβχ (ob.mem hξb) hχξ hξb
    have hGM : G ∈ vRank τTop := vRank_sub_of_mem oTop (mem_succ.mpr (.inl (self_mem_succ b3))) G hGb3
    exact hNS.2 χ hχξ ⟨G, hGM, onto_to_isOntoIn hGonto⟩
  let IsMaxNS : V → V → Prop := fun b' γ =>
    γ ∈ b' ∧ NoSurjIn (vRank τTop) γ ∧ ∀ ξ, ξ ∈ b' → γ ∈ ξ → ¬ NoSurjIn (vRank τTop) ξ
  have dMaxNS : MP2 (vRank τTop) IsMaxNS := fun db' dγ =>
    .and (.mem dγ db')
      (.and (MP.NoSurjIn_trans hM dγ)
        (MP.ball hM db' (.imp (.mem dγ.old .last) (.neg (MP.NoSurjIn_trans hM .last)))))
  have hjMaxNS : IsMaxNS b (app j' χ) := by
    have h1 := (ej'.preserves_MP2 (p := IsMaxNS) dMaxNS hbM hχM).mp ⟨hχb, hNoSurjInχ, hNoneAboveχ⟩
    rwa [hfix_b] at h1
  have hfix_χ : app j' χ = χ := by
    rcases cχ.ord.trichotomy hjMaxNS.2.1.1 with hlt | heq | hgt
    · exact (hNoneAboveχ (app j' χ) hjMaxNS.1 hlt hjMaxNS.2.1).elim
    · exact heq.symm
    · exact (hjMaxNS.2.2 χ hχb hgt hNoSurjInχ).elim
  -- 6. Pin `β` via `HasOrdAdd (vRank τTop) χ (succ β) b`.
  have hsβχ : succ β ∈ χ := cχ.limit β hβχ
  have hβM : β ∈ vRank τTop := hM χ hχM β hβχ
  have hsβM : succ β ∈ vRank τTop := hM χ hχM (succ β) hsβχ
  have hj_sβ : app j' (succ β) = succ (app j' β) :=
    (ej'.preserves_MP2 (p := fun a b' => b' = succ a) (MP.IsSucc_trans hM) hβM hsβM).mp rfl
  have ojβ : Ord (app j' β) := (ej'.preserves_MP1 (MP.Ord_trans hM) hβM).mp oβ
  have hHasOA : HasOrdAdd (vRank τTop) χ (succ β) b := by
    let f := graph (succ (succ β)) (ordAdd χ)
    have df : T₁ (ordAdd χ) := by definable
    have hfSub : f ⊆ vRank b3 := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := (mem_graph df).mp hz
      have ou := oβ.succ.succ.mem hu
      have hu_le : u ⊆ succ β := by
        rcases mem_succ.mp hu with hlt | rfl
        · exact oβ.succ.mem_subset hlt
        · exact fun _ w => w
      have hu_in_b : u ∈ b := ob.subset_mem ou (ob.mem_trans hχb hsβχ) hu_le
      have huV : u ∈ vRank b1 := ord_mem_vRank ob1 (mem_succ.mpr (.inl hu_in_b))
      have hv_le : ordAdd χ u ⊆ b := by
        rcases (ou.subset_iff oβ.succ).mp hu_le with hlt | rfl
        · exact ob.mem_subset (ordAdd_strict_mono oβ.succ hlt)
        · exact fun _ w => w
      have hvV : ordAdd χ u ∈ vRank b1 := ord_mem_vRank ob1 (by
        rcases ((ord_ordAdd cχ.ord ou).subset_iff ob).mp hv_le with hlt | heq
        · exact mem_succ.mpr (.inl hlt)
        · rw [heq]; exact self_mem_succ b)
      have h1 : up u u ∈ vRank b2 := by
        rw [vRank_succ ob1, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl <;> exact huV
      have h2 : up u (ordAdd χ u) ∈ vRank b2 := by
        rw [vRank_succ ob1, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl
        · exact huV
        · exact hvV
      rw [vRank_succ ob2, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl
      · exact h1
      · exact h2
    have hfM : f ∈ vRank τTop :=
      vRank_sub_of_mem oTop (self_mem_succ b4) f (by rw [vRank_succ ob3, mem_pow]; exact hfSub)
    refine ⟨f, hfM, fun u _ hu => ?_, ⟨op (succ β) b, (op_mem_graph df).mpr ⟨self_mem_succ _, rfl⟩, rfl⟩⟩
    have hus : u ∈ succ (succ β) := mem_succ.mpr hu
    have ou := oβ.succ.succ.mem hus
    have hvM : ordAdd χ u ∈ vRank τTop := by
      have hu_le : u ⊆ succ β := by
        rcases mem_succ.mp hus with hlt | rfl
        · exact oβ.succ.mem_subset hlt
        · exact fun _ w => w
      rcases (ou.subset_iff oβ.succ).mp hu_le with hlt | rfl
      · exact hM b hbM _ (ordAdd_strict_mono oβ.succ hlt)
      · exact hbM
    refine ⟨ordAdd χ u, hvM, ⟨op u (ordAdd χ u), (op_mem_graph df).mpr ⟨hus, rfl⟩, rfl⟩,
      fun v' _ ⟨p', hp', heq⟩ => ((op_mem_graph df).mp (heq ▸ hp')).2, fun w _ => ?_⟩
    have drep : T₁ (fun t => succ (ordAdd χ t)) := by definable
    rw [ordAdd_eq ou, mem_bin, mem_un]
    constructor
    · rintro (hwχ | ⟨r, hr, hwr⟩)
      · exact .inl hwχ
      · obtain ⟨t, htu, rfl⟩ := (mem_repl drep).mp hr
        have hts : t ∈ succ (succ β) := oβ.succ.succ.mem_trans hus htu
        have htvM : ordAdd χ t ∈ vRank τTop :=
          hM (ordAdd χ u) hvM _ (ordAdd_strict_mono ou htu)
        exact .inr ⟨t, htu, ordAdd χ t, htvM,
          ⟨op t (ordAdd χ t), (op_mem_graph df).mpr ⟨hts, rfl⟩, rfl⟩, mem_succ.mp hwr⟩
    · rintro (hwχ | ⟨t, htu, s, _, ⟨q, hqf, hqeq⟩, hws⟩)
      · exact .inl hwχ
      · have hseq : s = ordAdd χ t := ((op_mem_graph df).mp (hqeq ▸ hqf)).2
        rw [hseq] at hws
        exact .inr ⟨succ (ordAdd χ t), (mem_repl drep).mpr ⟨t, htu, rfl⟩, mem_succ.mpr hws⟩
  have hjHasOA : HasOrdAdd (vRank τTop) χ (succ (app j' β)) b := by
    have h1 := (ej'.preserves_MP3 (MP.HasOrdAdd_trans hM) hχM hsβM hbM).mp hHasOA
    rwa [hfix_χ, hj_sβ, hfix_b] at h1
  have hb_eq_j : b = ordAdd χ (succ (app j' β)) :=
    hasOrdAdd_sound hM cχ.ord ojβ.succ hχM (hj_sβ ▸ ej'.1.app hsβM) hbM hjHasOA
  have hfix_β : app j' β = β :=
    ojβ.succ_inj oβ (ordAdd_left_cancel ojβ.succ oβ.succ hb_eq_j.symm)
  -- 7. Pin `vRank χ` via `HasVRank (vRank τTop) χ (vRank χ)`.
  have hVχM : vRank χ ∈ vRank τTop :=
    vRank_mem_of_mem oTop (oTop.mem_trans
      (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (self_mem_succ b))))))))) hχb)
  have hHasVR : HasVRank (vRank τTop) χ (vRank χ) := by
    let g := graph (succ χ) vRank
    have dg : T₁ (vRank (V := V)) := by definable
    have hgSub : g ⊆ vRank b2 := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := (mem_graph dg).mp hz
      have ou := cχ.ord.succ.mem hu
      have huV : u ∈ vRank b := ord_mem_vRank ob (ob.subset_mem ou hχb (by
        rcases mem_succ.mp hu with hlt | rfl
        · exact cχ.ord.mem_subset hlt
        · exact fun _ w => w))
      have hvV : vRank u ∈ vRank b := by
        rcases mem_succ.mp hu with hlt | rfl
        · exact vRank_mem_of_mem ob (ob.mem_trans hχb hlt)
        · exact vRank_mem_of_mem ob hχb
      have h1 : up u u ∈ vRank b1 := by
        rw [vRank_succ ob, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl <;> exact huV
      have h2 : up u (vRank u) ∈ vRank b1 := by
        rw [vRank_succ ob, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl
        · exact huV
        · exact hvV
      rw [vRank_succ ob1, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl
      · exact h1
      · exact h2
    have hgM : g ∈ vRank τTop :=
      vRank_sub_of_mem oTop (mem_succ.mpr (.inl (self_mem_succ b3))) g (by rw [vRank_succ ob2, mem_pow]; exact hgSub)
    refine ⟨g, hgM, fun u _ hu => ?_, ⟨op χ (vRank χ), (op_mem_graph dg).mpr ⟨self_mem_succ χ, rfl⟩, rfl⟩⟩
    have hus : u ∈ succ χ := mem_succ.mpr hu
    have ou := cχ.ord.succ.mem hus
    have hvM : vRank u ∈ vRank τTop := by
      rcases mem_succ.mp hus with hlt | rfl
      · exact hM _ hVχM _ (vRank_mem_of_mem cχ.ord hlt)
      · exact hVχM
    refine ⟨vRank u, hvM, ⟨op u (vRank u), (op_mem_graph dg).mpr ⟨hus, rfl⟩, rfl⟩,
      fun v' _ ⟨p', hp', heq⟩ => ((op_mem_graph dg).mp (heq ▸ hp')).2, fun w _ => ?_⟩
    rw [mem_vRank_iff ou]
    constructor
    · rintro ⟨t, htu, hwsub⟩
      have hts : t ∈ succ χ := cχ.ord.succ.mem_trans hus htu
      have htvM : vRank t ∈ vRank τTop := hM _ hvM _ (vRank_mem_of_mem ou htu)
      exact ⟨t, htu, vRank t, htvM, ⟨op t (vRank t), (op_mem_graph dg).mpr ⟨hts, rfl⟩, rfl⟩, hwsub⟩
    · rintro ⟨t, htu, s, _, ⟨q, hqg, hqeq⟩, hwsub⟩
      have hseq : s = vRank t := ((op_mem_graph dg).mp (hqeq ▸ hqg)).2
      exact ⟨t, htu, hseq ▸ hwsub⟩
  have hjHasVR : HasVRank (vRank τTop) χ (app j' (vRank χ)) := by
    have h1 := (ej'.preserves_MP2 (MP.HasVRank_trans hM) hχM hVχM).mp hHasVR
    rwa [hfix_χ] at h1
  have hfix_Vχ : app j' (vRank χ) = vRank χ := by
    refine hasVRank_sound hM cχ.ord hχM (ej'.1.app hVχM) (fun u hu w hw => ?_) hjHasVR
    have hsub : vRank u ⊆ vRank χ := vRank_sub_of_sub (cχ.ord.succ.mem hu) cχ.ord (by
      rcases mem_succ.mp hu with hlt | rfl
      · exact cχ.ord.mem_subset hlt
      · exact fun _ z => z)
    exact hM _ hVχM w (hsub w hw)
  -- 8. Restrict `j'` to `vRank χ`.
  let j := graph (vRank χ) (app j')
  have dj' : T₁ (app j') := by definable
  have ej : Elementary (vRank χ) j := ej'.restrict hM (trans_vRank cχ.ord) hVχM hfix_Vχ
  have hκχ : κ ∈ χ := cχ.ord.mem_trans hlamχ hκlam
  have cp : CriticalAt j κ := by
    refine ⟨cp'.1, ?_, ?_⟩
    · rw [app_graph dj' (ord_mem_vRank cχ.ord hκχ)]; exact cp'.2.1
    · intro x hx
      rw [app_graph dj' (ord_mem_vRank cχ.ord (cχ.ord.mem_trans hκχ hx))]
      exact cp'.2.2 x hx
  have hfix_β_j : app j β = β := (app_graph dj' (ord_mem_vRank cχ.ord hβχ)).trans hfix_β
  exact ⟨χ, j, κ, cχ, hlamχ, hβχ, ej, cp, hακ, hκlam, hfix_β_j⟩

/-- **Unconditional `RankBerkeley → IntRankBerkeley` in pure first-order `ZF` (zero `AC`, zero `DC`).** -/
theorem RankBerkeley.toIntRankBerkeley {lam : V} (hr : RankBerkeley lam) : IntRankBerkeley lam := by
  refine ⟨hr.1, hr.2.1, fun α hα β oβ hlam_sub_β => ?_⟩
  obtain ⟨χ, j, κ, cχ, hlamχ, hβχ, ej, cp, hακ, hκlam, hfix_β⟩ :=
    hr.exists_fixing_embedding hα oβ hlam_sub_β
  have hκχ : κ ∈ χ := cχ.ord.mem_trans hlamχ hκlam
  have hint : IntElementary (vRank β) (restrictV j β) :=
    ej.restrictV_intElementary cχ cp hκχ oβ hβχ hfix_β
  have hκβ : κ ∈ β := hlam_sub_β κ hκlam
  have cp_res : CriticalAt (restrictV j β) κ := by
    refine ⟨cp.1, ?_, ?_⟩
    · rw [app_restrictV (ord_mem_vRank oβ hκβ)]; exact cp.2.1
    · intro x hx
      rw [app_restrictV (ord_mem_vRank oβ (oβ.mem_trans hκβ hx))]; exact cp.2.2 x hx
  exact ⟨restrictV j β, hint, κ, cp_res, hακ, hκlam⟩

/-- **Headline Equivalence (Pure First-Order `ZF`):**
`RankBerkeley lam ↔ IntRankBerkeley lam` unconditionally across every model of `ZF`. -/
theorem rankBerkeley_iff_intRankBerkeley {lam : V} : RankBerkeley lam ↔ IntRankBerkeley lam :=
  ⟨RankBerkeley.toIntRankBerkeley, IntRankBerkeley.toRankBerkeley⟩

theorem IntRankBerkeley_df {Γ : Ctx V} {lam : Γ.I → V} (dlam : DT Γ lam) :
    DP Γ (fun i => IntRankBerkeley (lam i)) := by
  unfold IntRankBerkeley
  refine .and (Ord_df dlam) (.and (.neg (.eq dlam (.par (∅ : V)))) ?_)
  apply DP.all
  refine .imp (.mem DT.last dlam.old) ?_
  apply DP.all
  refine .imp (Ord_df DT.last) (.imp (dlam.old.old.sub DT.last) ?_)
  apply DP.ex
  refine .and (IntElementary_df (vRank_df DT.last.old) DT.last) ?_
  apply DP.ex
  exact .and (CriticalAt_df DT.last.old DT.last)
    (.and (.mem DT.last.old.old.old DT.last) (.mem DT.last dlam.old.old.old.old))

theorem RankBerkeley_df {Γ : Ctx V} {lam : Γ.I → V} (dlam : DT Γ lam) :
    DP Γ (fun i => RankBerkeley (lam i)) :=
  (IntRankBerkeley_df dlam).congr (fun _ => rankBerkeley_iff_intRankBerkeley.symm)

theorem RankBerkeley.not_failAt {lam β : V} (hr : RankBerkeley lam) (oβ : Ord β) :
    ¬ FailAt lam β := by
  rintro ⟨_, hsub, α, hα, hno⟩
  exact hno (hr.toIntRankBerkeley.2.2 α hα β oβ hsub)

theorem exists_leastRankBerkeley_of_rankBerkeley {lam : V} (hr : RankBerkeley lam) :
    ∃ lam₀, LeastRankBerkeley lam₀ ∧ lam₀ ⊆ lam := by
  have hex : ∃ γ, Ord γ ∧ RankBerkeley γ := ⟨lam, hr.1, hr⟩
  have hsp := leastOrd_spec (p := RankBerkeley) (fun {_ _} d => RankBerkeley_df d) hex
  refine ⟨leastOrd RankBerkeley, ⟨hsp.2.1, fun γ hγ hrb => ?_⟩, hsp.2.2 lam hr.1 hr⟩
  have hle := hsp.2.2 γ (hsp.1.mem hγ) hrb
  exact mem_not_self γ (hle γ hγ)

/-! ## 2. Cross-Height `ElemEmbV`, Uniform `ClosedLimit` Compilation (`UT_CL` / `UP_CL`),
& Choiceless `ChoicelessExtendible κ` -/

/-- External first-order elementary embedding `p : M ≺ N` between arbitrary sets `M, N`. -/
def ElemEmbV (M N p : V) : Prop :=
  IsFun p M N ∧
  ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
    (φ.sat M v ↔ φ.sat N (fun i => app p (v i)))

/-- Choiceless extendibility: `Ord κ` and for every `ClosedLimit α` with `κ ∈ α`,
there exist `ClosedLimit θ` and `p : vRank α ≺ vRank θ` with `CriticalAt p κ` and `α ∈ app p κ`. -/
def ChoicelessExtendible (κ : V) : Prop :=
  Ord κ ∧ ∀ α, ClosedLimit α → κ ∈ α →
    ∃ θ p, ClosedLimit θ ∧ ElemEmbV (vRank α) (vRank θ) p ∧ CriticalAt p κ ∧ α ∈ app p κ

/-! ### Uniform `ClosedLimit` Definability (`UT_CL` / `UP_CL`) -/

def IsCLRank (M : V) : Prop := ∃ ζ, ClosedLimit ζ ∧ M = vRank ζ

theorem IsCLRank.trans {M : V} (h : IsCLRank M) : TransSet M := by
  obtain ⟨ζ, cζ, rfl⟩ := h; exact trans_vRank cζ.ord

mutual
/-- Parameter-free terms definable uniformly over every `ClosedLimit` rank `M = vRank ζ`. -/
inductive UT_CL : (Γ : Ctx V) → (V → Γ.I → V) → Prop
| var {Γ : Ctx V} {x : Γ.I → V} : Γ.var x → UT_CL Γ (fun _ i => x i)
| unique {Γ : Ctx V} {f : V → Γ.I → V} {p : V → Γ.I → V → Prop} :
    UP_CL Γ.more (fun M i => p M i.1 i.2) →
    (∀ {M}, IsCLRank M → ∀ i, InM M (Γ := Γ) i →
      f M i ∈ M ∧ ∀ y, y ∈ M → (p M i y ↔ y = f M i)) →
    UT_CL Γ f
| congr {Γ : Ctx V} {f g : V → Γ.I → V} :
    UT_CL Γ f → (∀ {M}, IsCLRank M → ∀ i, InM M (Γ := Γ) i → f M i = g M i) → UT_CL Γ g

/-- Parameter-free predicates definable uniformly over every `ClosedLimit` rank `M = vRank ζ`. -/
inductive UP_CL : (Γ : Ctx V) → (V → Γ.I → Prop) → Prop
| mem {Γ : Ctx V} {x y : V → Γ.I → V} : UT_CL Γ x → UT_CL Γ y → UP_CL Γ (fun M i => x M i ∈ y M i)
| eq {Γ : Ctx V} {x y : V → Γ.I → V} : UT_CL Γ x → UT_CL Γ y → UP_CL Γ (fun M i => x M i = y M i)
| neg {Γ : Ctx V} {p} : UP_CL Γ p → UP_CL Γ (fun M i => ¬ p M i)
| and {Γ : Ctx V} {p q} : UP_CL Γ p → UP_CL Γ q → UP_CL Γ (fun M i => p M i ∧ q M i)
| or {Γ : Ctx V} {p q} : UP_CL Γ p → UP_CL Γ q → UP_CL Γ (fun M i => p M i ∨ q M i)
| imp {Γ : Ctx V} {p q} : UP_CL Γ p → UP_CL Γ q → UP_CL Γ (fun M i => p M i → q M i)
| iff {Γ : Ctx V} {p q} : UP_CL Γ p → UP_CL Γ q → UP_CL Γ (fun M i => p M i ↔ q M i)
| all {Γ : Ctx V} {p : V → Γ.I → V → Prop} :
    UP_CL Γ.more (fun M i => p M i.1 i.2) → UP_CL Γ (fun M i => ∀ x, x ∈ M → p M i x)
| ex {Γ : Ctx V} {p : V → Γ.I → V → Prop} :
    UP_CL Γ.more (fun M i => p M i.1 i.2) → UP_CL Γ (fun M i => ∃ x, x ∈ M ∧ p M i x)
| congr {Γ : Ctx V} {p q : V → Γ.I → Prop} :
    UP_CL Γ p → (∀ {M}, IsCLRank M → ∀ i, InM M (Γ := Γ) i → (p M i ↔ q M i)) → UP_CL Γ q
end

def UT_CL0 (c : V) : Prop := ∀ {Γ : Ctx V}, UT_CL Γ (fun _ _ => c)
def UT_CL1 (f : V → V) : Prop := ∀ {Γ : Ctx V} {x}, UT_CL Γ x → UT_CL Γ (fun M i => f (x M i))
def UT_CL2 (f : V → V → V) : Prop :=
  ∀ {Γ : Ctx V} {x y}, UT_CL Γ x → UT_CL Γ y → UT_CL Γ (fun M i => f (x M i) (y M i))
def UT_CL3 (f : V → V → V → V) : Prop :=
  ∀ {Γ : Ctx V} {x y z}, UT_CL Γ x → UT_CL Γ y → UT_CL Γ z →
    UT_CL Γ (fun M i => f (x M i) (y M i) (z M i))
def UP_CL1 (p : V → Prop) : Prop :=
  ∀ {Γ : Ctx V} {x}, UT_CL Γ x → UP_CL Γ (fun M i => p (x M i))
def UP_CL2 (p : V → V → Prop) : Prop :=
  ∀ {Γ : Ctx V} {x y}, UT_CL Γ x → UT_CL Γ y → UP_CL Γ (fun M i => p (x M i) (y M i))
def UP_CL3 (p : V → V → V → Prop) : Prop :=
  ∀ {Γ : Ctx V} {x y z}, UT_CL Γ x → UT_CL Γ y → UT_CL Γ z →
    UP_CL Γ (fun M i => p (x M i) (y M i) (z M i))

mutual
theorem UT_CL.move {Γ : Ctx V} {x : V → Γ.I → V} (hx : UT_CL Γ x)
    {Δ : Ctx V} {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f) :
    UT_CL Δ (fun M i => x M (f i)) :=
  match hx with
  | .var h => .var (hf _ h)
  | .unique h e => .unique (h.move hf.more) (fun hM i hi => e hM (f i) (hi.weaken hf))
  | .congr h e => .congr (h.move hf) (fun hM i hi => e hM (f i) (hi.weaken hf))

theorem UP_CL.move {Γ : Ctx V} {p : V → Γ.I → Prop} (hp : UP_CL Γ p)
    {Δ : Ctx V} {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f) :
    UP_CL Δ (fun M i => p M (f i)) :=
  match hp with
  | .mem a b => .mem (a.move hf) (b.move hf)
  | .eq a b => .eq (a.move hf) (b.move hf)
  | .neg a => .neg (a.move hf)
  | .and a b => .and (a.move hf) (b.move hf)
  | .or a b => .or (a.move hf) (b.move hf)
  | .imp a b => .imp (a.move hf) (b.move hf)
  | .iff a b => .iff (a.move hf) (b.move hf)
  | .all a => .all (a.move hf.more)
  | .ex a => .ex (a.move hf.more)
  | .congr a e => .congr (a.move hf) (fun hM i hi => e hM (f i) (hi.weaken hf))
end

theorem UT_CL.last {Γ : Ctx V} : UT_CL Γ.more (fun _ i => i.2) := .var (.inl rfl)
theorem UT_CL.old {Γ : Ctx V} {x : V → Γ.I → V} (h : UT_CL Γ x) :
    UT_CL Γ.more (fun M i => x M i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun x hx => .inr ⟨x, hx, rfl⟩
theorem UP_CL.old {Γ : Ctx V} {p : V → Γ.I → Prop} (h : UP_CL Γ p) :
    UP_CL Γ.more (fun M i => p M i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun x hx => .inr ⟨x, hx, rfl⟩

theorem UT_CL.inM {M : V} (hM : IsCLRank M) {Γ : Ctx V} {x : V → Γ.I → V} (hx : UT_CL Γ x)
    {i : Γ.I} (hi : InM M (Γ := Γ) i) : x M i ∈ M :=
  match hx with
  | .var h => hi _ h
  | .unique _ e => (e hM i hi).1
  | .congr h e => e hM i hi ▸ h.inM hM hi

theorem UP_CL.ball {Γ : Ctx V} {a : V → Γ.I → V} {p : V → Γ.I → V → Prop}
    (da : UT_CL Γ a) (dp : UP_CL Γ.more (fun M i => p M i.1 i.2)) :
    UP_CL Γ (fun M i => ∀ x, x ∈ a M i → p M i x) :=
  UP_CL.congr (UP_CL.all (p := fun M i x => x ∈ a M i → p M i x) (.imp (.mem .last da.old) dp))
    (fun hM _ hi =>
      ⟨fun h x hx => h x (hM.trans _ (da.inM hM hi) x hx) hx, fun h x _ hx => h x hx⟩)

theorem UP_CL.bex {Γ : Ctx V} {a : V → Γ.I → V} {p : V → Γ.I → V → Prop}
    (da : UT_CL Γ a) (dp : UP_CL Γ.more (fun M i => p M i.1 i.2)) :
    UP_CL Γ (fun M i => ∃ x, x ∈ a M i ∧ p M i x) :=
  UP_CL.congr (UP_CL.ex (p := fun M i x => x ∈ a M i ∧ p M i x) (.and (.mem .last da.old) dp))
    (fun hM _ hi =>
      ⟨fun ⟨x, _, hxa, hp⟩ => ⟨x, hxa, hp⟩,
       fun ⟨x, hxa, hp⟩ => ⟨x, hM.trans _ (da.inM hM hi) x hxa, hxa, hp⟩⟩)

theorem UT_CL.sub {Γ : Ctx V} {a b : V → Γ.I → V} (da : UT_CL Γ a) (db : UT_CL Γ b) :
    UP_CL Γ (fun M i => a M i ⊆ b M i) :=
  UP_CL.ball da (.mem .last db.old)

theorem UT_CL.ne {Γ : Ctx V} {a b : V → Γ.I → V} (da : UT_CL Γ a) (db : UT_CL Γ b) :
    UP_CL Γ (fun M i => a M i ≠ b M i) :=
  .neg (.eq da db)

/-! #### Uniform Compilation (`UT_CL.compile` / `UP_CL.compile`) -/

mutual
theorem UT_CL.compile {Γ : Ctx V} {x : V → Γ.I → V} (d : UT_CL Γ x)
    {α : Type} {v : Γ.I → α → V} (h : NamesM (Γ := Γ) v) :
    ∃ φ : Formula (Option α), ∀ {M}, IsCLRank M → ∀ i, InM M (Γ := Γ) i →
      x M i ∈ M ∧ ∀ y, y ∈ M → (φ.sat M (extendEnv (v i) y) ↔ y = x M i) :=
  match d with
  | .var hx => by
    obtain ⟨a, ha⟩ := h.variableAt _ hx
    exact ⟨.eq none (some a), fun _ i hi =>
      ⟨hi _ hx, fun y _ => by simp [Formula.sat, extendEnv, ha]⟩⟩
  | .unique hp u => by
    obtain ⟨φ, hφ⟩ := hp.compile h.more
    exact ⟨φ, fun hM i hi =>
      ⟨(u hM i hi).1, fun y hy => (hφ hM (i, y) (hi.more hy)).trans ((u hM i hi).2 y hy)⟩⟩
  | .congr hx e => by
    obtain ⟨φ, hφ⟩ := hx.compile h
    exact ⟨φ, fun hM i hi => by
      obtain ⟨hxM, hspec⟩ := hφ hM i hi
      rw [← e hM i hi]
      exact ⟨hxM, hspec⟩⟩

theorem UP_CL.compile {Γ : Ctx V} {p : V → Γ.I → Prop} (d : UP_CL Γ p)
    {α : Type} {v : Γ.I → α → V} (h : NamesM (Γ := Γ) v) :
    ∃ φ : Formula α, ∀ {M}, IsCLRank M → ∀ i, InM M (Γ := Γ) i → (φ.sat M (v i) ↔ p M i) :=
  match d with
  | .mem (x := x) (y := y) hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    refine ⟨Formula.compare a b (.mem (some none) none), fun hM i hi => ?_⟩
    rw [Formula.sat_compare]
    obtain ⟨hxM, ha'⟩ := ha hM i hi
    obtain ⟨hyM, hb'⟩ := hb hM i hi
    constructor
    · rintro ⟨u, huM, w, hwM, hua, hwb, hmem⟩
      rw [ha' u huM] at hua; rw [hb' w hwM] at hwb; subst hua; subst hwb; exact hmem
    · intro hmem
      exact ⟨x _ i, hxM, y _ i, hyM, (ha' _ hxM).mpr rfl, (hb' _ hyM).mpr rfl, hmem⟩
  | .eq (x := x) (y := y) hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    refine ⟨Formula.compare a b (.eq (some none) none), fun hM i hi => ?_⟩
    rw [Formula.sat_compare]
    obtain ⟨hxM, ha'⟩ := ha hM i hi
    obtain ⟨hyM, hb'⟩ := hb hM i hi
    constructor
    · rintro ⟨u, huM, w, hwM, hua, hwb, heq⟩
      rw [ha' u huM] at hua; rw [hb' w hwM] at hwb; subst hua; subst hwb; exact heq
    · intro heq
      exact ⟨x _ i, hxM, y _ i, hyM, (ha' _ hxM).mpr rfl, (hb' _ hyM).mpr rfl, heq⟩
  | .neg hx => by
    obtain ⟨a, ha⟩ := hx.compile h
    exact ⟨a.neg, fun hM i hi => not_congr (ha hM i hi)⟩
  | .and hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    exact ⟨a.and b, fun hM i hi => and_congr (ha hM i hi) (hb hM i hi)⟩
  | .or hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    exact ⟨a.or b, fun hM i hi => Formula.sat_or.trans (or_congr (ha hM i hi) (hb hM i hi))⟩
  | .imp hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    exact ⟨a.imp b, fun hM i hi => Formula.sat_imp.trans (imp_congr (ha hM i hi) (hb hM i hi))⟩
  | .iff hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    exact ⟨a.equiv b, fun hM i hi => Formula.sat_equiv.trans (iff_congr (ha hM i hi) (hb hM i hi))⟩
  | .all hx => by
    obtain ⟨a, ha⟩ := hx.compile h.more
    exact ⟨a.all, fun hM i hi => forall_congr' fun x => imp_congr_right fun hxM => ha hM (i, x) (hi.more hxM)⟩
  | .ex hx => by
    obtain ⟨a, ha⟩ := hx.compile h.more
    exact ⟨a.ex, fun hM i hi => Formula.sat_ex.trans (exists_congr fun x =>
      and_congr_right fun hxM => ha hM (i, x) (hi.more hxM))⟩
  | .congr hp e => by
    obtain ⟨a, ha⟩ := hp.compile h
    exact ⟨a, fun hM i hi => (ha hM i hi).trans (e hM i hi)⟩
end

/-- `ElemEmbV` preserves every `UP_CL2` predicate uniformly across all `ClosedLimit` ranks! -/
theorem ElemEmbV.preserves_UP_CL2 {α θ p : V} {R : V → V → Prop}
    (e : ElemEmbV (vRank α) (vRank θ) p) (cα : ClosedLimit α) (cθ : ClosedLimit θ)
    (dR : UP_CL2 R) {x y : V} (hx : x ∈ vRank α) (hy : y ∈ vRank α) :
    R x y ↔ R (app p x) (app p y) := by
  let Γ := ((Ctx.nil V).more).more
  have d := dR (Γ := Γ) (x := fun _ i => i.1.2) (y := fun _ i => i.2) UT_CL.last.old UT_CL.last
  obtain ⟨φ, hφ⟩ := d.compile (namesM_nil V).more.more
  have hiα : InM (vRank α) (Γ := Γ) (((), x), y) := ((InM.nil _ ()).more hx).more hy
  have hiθ : InM (vRank θ) (Γ := Γ) (((), app p x), app p y) :=
    ((InM.nil _ ()).more (e.1.app hx)).more (e.1.app hy)
  have h1 := hφ ⟨α, cα, rfl⟩ (((), x), y) hiα
  have h2 := hφ ⟨θ, cθ, rfl⟩ (((), app p x), app p y) hiθ
  have hsat := e.2 φ (extendEnv (extendEnv Empty.elim x) y)
    (fun | none => hy | some none => hx | some (some a) => a.elim)
  have heq : (fun a => app p (extendEnv (extendEnv Empty.elim x) y a)) =
      extendEnv (extendEnv Empty.elim (app p x)) (app p y) := by
    funext a; cases a with
    | none => rfl
    | some b => cases b with
      | none => rfl
      | some c => exact c.elim
  rw [heq] at hsat
  exact h1.symm.trans (hsat.trans h2)

/-! #### Basic `UT_CL` / `UP_CL` Combinators (mirroring `ElemPreserves` & `LeastRankBerkeley`) -/

theorem UT_CL.empty_ut : UT_CL0 (∅ : V) := by
  intro Γ
  refine UT_CL.unique (p := fun M _ w => ∀ z, z ∈ M → z ∉ w)
    (UP_CL.all (.neg (.mem .last UT_CL.last.old))) ?_
  intro M ⟨ζ, cζ, hM⟩ _ _
  subst hM
  refine ⟨cζ.empty_mem, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z
    exact ⟨fun hz => (h z (trans_vRank cζ.ord w hw z hz) hz).elim, fun hz => (not_mem_empty z hz).elim⟩
  · rintro rfl z _ hz; exact not_mem_empty z hz

theorem UT_CL.up_ut : UT_CL2 (up (V := V)) := by
  intro Γ x y dx dy
  refine UT_CL.unique (p := fun M i w => ∀ z, z ∈ M → (z ∈ w ↔ z = x M i ∨ z = y M i))
    (UP_CL.all (.iff (.mem .last UT_CL.last.old)
      (.or (.eq .last dx.old.old) (.eq .last dy.old.old)))) ?_
  intro M ⟨ζ, cζ, hM⟩ i hi
  subst hM
  have hx := dx.inM ⟨ζ, cζ, rfl⟩ hi
  have hy := dy.inM ⟨ζ, cζ, rfl⟩ hi
  refine ⟨cζ.up_mem hx hy, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_up]
    exact ⟨fun hz => (h z (trans_vRank cζ.ord w hw z hz)).mp hz,
      fun hz => (h z (by rcases hz with rfl | rfl <;> assumption)).mpr hz⟩
  · rintro rfl z _; exact mem_up

theorem UT_CL.op_ut : UT_CL2 (op (V := V)) := fun dx dy =>
  UT_CL.up_ut (UT_CL.up_ut dx dx) (UT_CL.up_ut dx dy)

theorem UT_CL.un_ut : UT_CL1 (un (V := V)) := by
  intro Γ x dx
  refine UT_CL.unique (p := fun M i w => ∀ z, z ∈ M → (z ∈ w ↔ ∃ u, u ∈ x M i ∧ z ∈ u))
    (UP_CL.all (.iff (.mem .last UT_CL.last.old)
      (UP_CL.bex dx.old.old (.mem UT_CL.last.old .last)))) ?_
  intro M ⟨ζ, cζ, hM⟩ i hi
  subst hM
  have hx := dx.inM ⟨ζ, cζ, rfl⟩ hi
  refine ⟨cζ.un_mem hx, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_un]
    constructor
    · intro hz; exact (h z (trans_vRank cζ.ord w hw z hz)).mp hz
    · rintro ⟨u, hux, hzu⟩
      exact (h z (trans_vRank cζ.ord u (trans_vRank cζ.ord _ hx u hux) z hzu)).mpr ⟨u, hux, hzu⟩
  · rintro rfl z _; exact mem_un

theorem UT_CL.bin_ut : UT_CL2 (bin (V := V)) := fun dx dy =>
  UT_CL.un_ut (UT_CL.up_ut dx dy)

theorem UT_CL.succ_ut : UT_CL1 (succ (V := V)) := fun dx =>
  UT_CL.bin_ut dx (UT_CL.up_ut dx dx)

theorem UT_CL.natV_ut (n : Nat) : UT_CL0 (natV (V := V) n) := by
  induction n with
  | zero => exact UT_CL.empty_ut
  | succ _ ih => intro Γ; exact UT_CL.succ_ut (ih (Γ := Γ))

theorem UT_CL.cap_ut : UT_CL2 (cap (V := V)) := by
  intro Γ x y dx dy
  refine UT_CL.unique (p := fun M i w => ∀ z, z ∈ M → (z ∈ w ↔ z ∈ x M i ∧ z ∈ y M i))
    (UP_CL.all (.iff (.mem .last UT_CL.last.old) (.and (.mem .last dx.old.old) (.mem .last dy.old.old)))) ?_
  intro M ⟨ζ, cζ, hM⟩ i hi
  subst hM
  have hx := dx.inM ⟨ζ, cζ, rfl⟩ hi
  refine ⟨cζ.cap_mem hx, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_cap]
    constructor
    · intro hz; exact (h z (trans_vRank cζ.ord w hw z hz)).mp hz
    · rintro ⟨hzx, hzy⟩; exact (h z (trans_vRank cζ.ord _ hx z hzx)).mpr ⟨hzx, hzy⟩
  · rintro rfl z _; exact mem_cap

theorem UT_CL.diff_ut : UT_CL2 (diff (V := V)) := by
  intro Γ x y dx dy
  refine UT_CL.unique (p := fun M i w => ∀ z, z ∈ M → (z ∈ w ↔ z ∈ x M i ∧ z ∉ y M i))
    (UP_CL.all (.iff (.mem .last UT_CL.last.old) (.and (.mem .last dx.old.old) (.neg (.mem .last dy.old.old))))) ?_
  intro M ⟨ζ, cζ, hM⟩ i hi
  subst hM
  have hx := dx.inM ⟨ζ, cζ, rfl⟩ hi
  refine ⟨cζ.diff_mem hx, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_diff]
    constructor
    · intro hz; exact (h z (trans_vRank cζ.ord w hw z hz)).mp hz
    · rintro ⟨hzx, hzy⟩; exact (h z (trans_vRank cζ.ord _ hx z hzx)).mpr ⟨hzx, hzy⟩
  · rintro rfl z _; exact mem_diff

theorem UT_CL.pow_ut : UT_CL1 (pow (V := V)) := by
  intro Γ x dx
  refine UT_CL.unique (p := fun M i w => ∀ z, z ∈ M → (z ∈ w ↔ z ⊆ x M i))
    (UP_CL.all (.iff (.mem .last UT_CL.last.old) (UT_CL.sub .last dx.old.old))) ?_
  intro M ⟨ζ, cζ, hM⟩ i hi
  subst hM
  have hx := dx.inM ⟨ζ, cζ, rfl⟩ hi
  refine ⟨cζ.pow_mem hx, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_pow]
    constructor
    · intro hz; exact (h z (trans_vRank cζ.ord w hw z hz)).mp hz
    · intro hzx; exact (h z (trans_vRank cζ.ord _ (cζ.pow_mem hx) z (mem_pow.mpr hzx))).mpr hzx
  · rintro rfl z _; exact mem_pow

theorem UP_CL.TransSet_up : UP_CL1 (TransSet (V := V)) := fun dx =>
  UP_CL.ball dx (UT_CL.sub .last dx.old)

theorem UP_CL.Ord_up : UP_CL1 (Ord (V := V)) := fun dx =>
  .and (UP_CL.TransSet_up dx) (UP_CL.ball dx (UP_CL.TransSet_up .last))

theorem UT_CL.omega_ut : UT_CL0 (omega V) := by
  intro Γ
  let Ind : V → Prop := fun a => (∅ : V) ∈ a ∧ ∀ n, n ∈ a → succ n ∈ a
  have dInd : UP_CL1 Ind := fun da =>
    .and (.mem UT_CL.empty_ut da) (UP_CL.ball da (.mem (UT_CL.succ_ut .last) da.old))
  refine UT_CL.unique (p := fun M _ w => Ind w ∧ ∀ a, a ∈ M → Ind a → w ⊆ a)
    (.and (dInd .last) (UP_CL.all (.imp (dInd .last) (UT_CL.sub UT_CL.last.old .last)))) ?_
  intro M ⟨ζ, cζ, hM⟩ _ _
  subst hM
  refine ⟨cζ.omega_vRank, fun w _ => ?_⟩
  constructor
  · rintro ⟨hwI, hwmin⟩
    apply ext; intro z
    exact ⟨fun hz => hwmin (omega V) cζ.omega_vRank (omega_least V).1 z hz,
      fun hz => omega_subset hwI z hz⟩
  · rintro rfl
    exact ⟨(omega_least V).1, fun a _ ha => omega_subset ha⟩

theorem UT_CL.app_ut : UT_CL2 (app (V := V)) := by
  intro Γ g x dg dx
  have dUnique : UP_CL Γ.more (fun M i =>
      op (x M i.1) i.2 ∈ g M i.1 ∧ ∀ w, w ∈ M → op (x M i.1) w ∈ g M i.1 → w = i.2) :=
    .and (.mem (UT_CL.op_ut dx.old .last) dg.old)
      (UP_CL.all (.imp (.mem (UT_CL.op_ut dx.old.old .last) dg.old.old) (.eq .last UT_CL.last.old)))
  have dEx : UP_CL Γ (fun M i =>
      ∃ u, u ∈ M ∧ op (x M i) u ∈ g M i ∧ ∀ w, w ∈ M → op (x M i) w ∈ g M i → w = u) :=
    UP_CL.ex dUnique
  refine UT_CL.unique (p := fun M i y =>
      (op (x M i) y ∈ g M i ∧ ∀ w, w ∈ M → op (x M i) w ∈ g M i → w = y) ∨
      (¬ (∃ u, u ∈ M ∧ op (x M i) u ∈ g M i ∧ ∀ w, w ∈ M → op (x M i) w ∈ g M i → w = u) ∧ y = ∅))
    (.or dUnique (.and dEx.old.neg (.eq .last UT_CL.empty_ut))) ?_
  intro M ⟨ζ, cζ, hM⟩ i hi
  subst hM
  have hg := dg.inM ⟨ζ, cζ, rfl⟩ hi
  have hmem_of_op : ∀ w, op (x (vRank ζ) i) w ∈ g (vRank ζ) i → w ∈ vRank ζ := fun w hw =>
    (op_parts (trans_vRank cζ.ord) (trans_vRank cζ.ord _ hg _ hw)).2
  by_cases hex : ∃ u, ∀ w, op (x (vRank ζ) i) w ∈ g (vRank ζ) i ↔ w = u
  · obtain ⟨u, hu⟩ := hex
    have hu_op := (hu u).mpr rfl
    have huM := hmem_of_op u hu_op
    have happ : app (g (vRank ζ) i) (x (vRank ζ) i) = u := desc_eq hu_op (fun w hw => (hu w).mp hw)
    rw [happ]
    refine ⟨huM, fun y _ => ?_⟩
    constructor
    · rintro (⟨hyop, _⟩ | ⟨hne, _⟩)
      · exact (hu y).mp hyop
      · exact (hne ⟨u, huM, hu_op, fun w _ hw => (hu w).mp hw⟩).elim
    · rintro rfl; exact .inl ⟨hu_op, fun w _ hw => (hu w).mp hw⟩
  · have happ : app (g (vRank ζ) i) (x (vRank ζ) i) = ∅ := by unfold app desc; exact dif_neg (fun h => (hex h).elim)
    rw [happ]
    refine ⟨cζ.empty_mem, fun y _ => ?_⟩
    constructor
    · rintro (⟨hyop, hyuniq⟩ | ⟨_, rfl⟩)
      · exact (hex ⟨y, fun w => ⟨fun hw => hyuniq w (hmem_of_op w hw) hw, fun e => e.symm ▸ hyop⟩⟩).elim
      · rfl
    · rintro rfl
      refine .inr ⟨?_, rfl⟩
      rintro ⟨u, _, huop, huuniq⟩
      exact hex ⟨u, fun w => ⟨fun hw => huuniq w (hmem_of_op w hw) hw, fun e => e.symm ▸ huop⟩⟩

theorem UP_CL.IsFun_up : UP_CL3 (IsFun (V := V)) := by
  intro Γ g a b dg da db
  have dP : UP_CL Γ (fun M i =>
      (∀ z, z ∈ g M i → ∃ x, x ∈ a M i ∧ z = op x (app (g M i) x)) ∧
      (∀ x, x ∈ a M i → op x (app (g M i) x) ∈ g M i) ∧
      (∀ x, x ∈ a M i → app (g M i) x ∈ b M i)) :=
    .and
      (UP_CL.ball dg (UP_CL.bex da.old (.eq UT_CL.last.old (UT_CL.op_ut .last (UT_CL.app_ut dg.old.old .last)))))
      (.and
        (UP_CL.ball da (.mem (UT_CL.op_ut .last (UT_CL.app_ut dg.old .last)) dg.old))
        (UP_CL.ball da (.mem (UT_CL.app_ut dg.old .last) db.old)))
  refine UP_CL.congr dP (fun _ _ _ => ?_)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h3⟩
    apply ext; intro z; rw [mem_graph (by definable)]
    exact ⟨h1 z, fun ⟨x, hx, e⟩ => e ▸ h2 x hx⟩
  · intro hf
    exact ⟨fun z hz => hf.mem.mp hz, fun x hx => hf.op_mem.mpr ⟨hx, rfl⟩, hf.2⟩

theorem UT_CL.funcs_ut : UT_CL2 (funcs (V := V)) := by
  intro Γ a b da db
  refine UT_CL.unique (p := fun M i w => ∀ f, f ∈ M → (f ∈ w ↔ IsFun f (a M i) (b M i)))
    (UP_CL.all (.iff (.mem .last UT_CL.last.old) (UP_CL.IsFun_up .last da.old.old db.old.old))) ?_
  intro M ⟨ζ, cζ, hM⟩ i hi
  subst hM
  have ha := da.inM ⟨ζ, cζ, rfl⟩ hi
  have hb := db.inM ⟨ζ, cζ, rfl⟩ hi
  refine ⟨cζ.funcs_mem ha hb, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro f; rw [mem_funcs]
    constructor
    · intro hf; exact (h f (trans_vRank cζ.ord w hw f hf)).mp hf
    · intro hf; exact (h f (trans_vRank cζ.ord _ (cζ.funcs_mem ha hb) f (mem_funcs.mpr hf))).mpr hf
  · rintro rfl f _; exact mem_funcs

theorem UT_CL.sep_ut {Γ : Ctx V} {a : V → Γ.I → V} {p : V → Γ.I → V → Prop}
    (da : UT_CL Γ a) (dp : UP_CL Γ.more (fun M i => p M i.1 i.2))
    (hdef : ∀ {M}, IsCLRank M → ∀ i, InM M (Γ := Γ) i → D₁ (p M i)) :
    UT_CL Γ (fun M i => sep (a M i) (p M i)) := by
  have wk : Weaken Γ.more Γ.more.more (fun j => (j.1.1, j.2)) := by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨fun j => x j.1, .inr ⟨x, hx, rfl⟩, rfl⟩
  refine UT_CL.unique (p := fun M i w => ∀ z, z ∈ M → (z ∈ w ↔ z ∈ a M i ∧ p M i z))
    (UP_CL.all (.iff (.mem .last UT_CL.last.old) (.and (.mem .last da.old.old) (dp.move wk)))) ?_
  intro M ⟨ζ, cζ, hM⟩ i hi
  subst hM
  have ha := da.inM ⟨ζ, cζ, rfl⟩ hi
  have hd : D₁ (p (vRank ζ) i) := hdef ⟨ζ, cζ, rfl⟩ i hi
  have hsepM : sep (a (vRank ζ) i) (p (vRank ζ) i) ∈ vRank ζ :=
    cζ.sub_mem ha (fun z hz => ((mem_sep hd).mp hz).1)
  refine ⟨hsepM, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_sep hd]
    constructor
    · intro hz; exact (h z (trans_vRank cζ.ord w hw z hz)).mp hz
    · rintro ⟨hza, hpz⟩; exact (h z (trans_vRank cζ.ord _ ha z hza)).mpr ⟨hza, hpz⟩
  · rintro rfl z _; exact mem_sep hd

theorem UP_CL.CriticalAt_up : UP_CL2 (CriticalAt (V := V)) := fun df dc =>
  .and (UP_CL.Ord_up dc)
    (.and (UT_CL.ne (UT_CL.app_ut df dc) dc)
      (UP_CL.ball dc (.eq (UT_CL.app_ut df.old .last) .last)))

theorem UT_CL.compGraph_ut : UT_CL3 (compGraph (V := V)) := by
  intro Γ A g₁ g₂ dA dg₁ dg₂
  have dP : UP_CL Γ.more (fun M j =>
      (∀ z, z ∈ j.2 → ∃ x, x ∈ A M j.1 ∧ z = op x (app (g₁ M j.1) (app (g₂ M j.1) x))) ∧
      (∀ x, x ∈ A M j.1 → op x (app (g₁ M j.1) (app (g₂ M j.1) x)) ∈ j.2)) :=
    .and
      (UP_CL.ball .last (UP_CL.bex dA.old.old
        (.eq UT_CL.last.old (UT_CL.op_ut .last
          (UT_CL.app_ut dg₁.old.old.old (UT_CL.app_ut dg₂.old.old.old .last))))))
      (UP_CL.ball dA.old
        (.mem (UT_CL.op_ut .last (UT_CL.app_ut dg₁.old.old (UT_CL.app_ut dg₂.old.old .last))) UT_CL.last.old))
  refine UT_CL.unique (p := fun M i w =>
      (∀ z, z ∈ w → ∃ x, x ∈ A M i ∧ z = op x (app (g₁ M i) (app (g₂ M i) x))) ∧
      (∀ x, x ∈ A M i → op x (app (g₁ M i) (app (g₂ M i) x)) ∈ w)) dP ?_
  intro M ⟨ζ, cζ, hM⟩ i hi
  subst hM
  have hAM := dA.inM ⟨ζ, cζ, rfl⟩ hi
  have hg1M := dg₁.inM ⟨ζ, cζ, rfl⟩ hi
  let B := bin (un (un (g₁ (vRank ζ) i))) (up ∅ ∅)
  have hBM : B ∈ vRank ζ :=
    cζ.bin_mem (cζ.un_mem (cζ.un_mem hg1M)) (cζ.up_mem cζ.empty_mem cζ.empty_mem)
  have hfun : IsFun (compGraph (A (vRank ζ) i) (g₁ (vRank ζ) i) (g₂ (vRank ζ) i)) (A (vRank ζ) i) B := by
    refine isFun_graph (by definable) (fun x _ => ?_)
    let y := app (g₂ (vRank ζ) i) x
    by_cases hex : ∃ v, ∀ t, op y t ∈ g₁ (vRank ζ) i ↔ t = v
    · have hveq : app (g₁ (vRank ζ) i) y = Classical.choose hex := dif_pos hex
      have hop : op y (app (g₁ (vRank ζ) i) y) ∈ g₁ (vRank ζ) i := by
        rw [hveq]; exact (Classical.choose_spec hex _).mpr rfl
      exact mem_bin.mpr (.inl (mem_un.mpr ⟨up y (app (g₁ (vRank ζ) i) y),
        mem_un.mpr ⟨_, hop, mem_up.mpr (.inr rfl)⟩, mem_up.mpr (.inr rfl)⟩))
    · have h0 : app (g₁ (vRank ζ) i) y = ∅ := dif_neg (fun h => (hex h).elim)
      rw [show app (g₁ (vRank ζ) i) (app (g₂ (vRank ζ) i) x) = ∅ from h0]
      exact mem_bin.mpr (.inr (mem_up.mpr (.inl rfl)))
  have hcgM : compGraph (A (vRank ζ) i) (g₁ (vRank ζ) i) (g₂ (vRank ζ) i) ∈ vRank ζ :=
    trans_vRank cζ.ord _ (cζ.funcs_mem hAM hBM) _ (mem_funcs.mpr hfun)
  refine ⟨hcgM, fun w _ => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    apply ext; intro z; unfold compGraph; rw [mem_graph (by definable)]
    exact ⟨h1 z, fun ⟨x, hx, e⟩ => e ▸ h2 x hx⟩
  · rintro rfl
    exact ⟨fun z hz => (mem_graph (by definable)).mp hz, fun x hx => (mem_graph (by definable)).mpr ⟨x, hx, rfl⟩⟩

theorem UP_CL.isRecGraph_up {Γ : Ctx V} {a g : V → Γ.I → V}
    {F : V → Γ.I → V → V → V}
    (da : UT_CL Γ a) (dg : UT_CL Γ g)
    (dF : UT_CL Γ.more (fun M i => F M i.1 i.2 (g M i.1))) :
    UP_CL Γ (fun M i => IsRecGraph M (a M i) (F M i) (g M i)) :=
  .and
    (UP_CL.ball dg (UP_CL.bex da.old (UP_CL.ex (.eq UT_CL.last.old.old (UT_CL.op_ut UT_CL.last.old .last)))))
    (UP_CL.ball da (UP_CL.ex
      (.and (.mem (UT_CL.op_ut UT_CL.last.old .last) dg.old.old)
        (.and
          (UP_CL.all (.imp (.mem (UT_CL.op_ut UT_CL.last.old.old .last) dg.old.old.old)
            (.eq .last UT_CL.last.old)))
          (.eq .last dF.old)))))

theorem UT_CL.vRankStep_ut : UT_CL2 (vRankStep (V := V)) := by
  intro Γ x g dx dg
  refine UT_CL.unique (p := fun M i w => ∀ z, z ∈ M → (z ∈ w ↔ ∃ u, u ∈ x M i ∧ z ⊆ app (g M i) u))
    (UP_CL.all (.iff (.mem .last UT_CL.last.old)
      (UP_CL.bex dx.old.old (UT_CL.sub UT_CL.last.old (UT_CL.app_ut dg.old.old.old .last))))) ?_
  intro M ⟨ζ, cζ, hM⟩ i hi
  subst hM
  have hgM := dg.inM ⟨ζ, cζ, rfl⟩ hi
  have drep : T₁ (fun (y : V) => pow (app (g (vRank ζ) i) y)) := by definable
  have hvalM : vRankStep (x (vRank ζ) i) (g (vRank ζ) i) ∈ vRank ζ := by
    let B := pow (un (un (un (g (vRank ζ) i))))
    have hBM : B ∈ vRank ζ := cζ.pow_mem (cζ.un_mem (cζ.un_mem (cζ.un_mem hgM)))
    have hsub : vRankStep (x (vRank ζ) i) (g (vRank ζ) i) ⊆ B := by
      intro z hz
      obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
      obtain ⟨y, _, rfl⟩ := (mem_repl drep).mp hu
      have hzsub : z ⊆ app (g (vRank ζ) i) y := mem_pow.mp hzu
      apply mem_pow.mpr; intro w hw
      have hwy : w ∈ app (g (vRank ζ) i) y := hzsub w hw
      by_cases hex : ∃ v, ∀ t, op y t ∈ g (vRank ζ) i ↔ t = v
      · have hveq : app (g (vRank ζ) i) y = Classical.choose hex := dif_pos hex
        have hop : op y (app (g (vRank ζ) i) y) ∈ g (vRank ζ) i := by
          rw [hveq]; exact (Classical.choose_spec hex _).mpr rfl
        exact mem_un.mpr ⟨app (g (vRank ζ) i) y, mem_un.mpr ⟨up y (app (g (vRank ζ) i) y),
          mem_un.mpr ⟨op y (app (g (vRank ζ) i) y), hop, mem_up.mpr (.inr rfl)⟩, mem_up.mpr (.inr rfl)⟩, hwy⟩
      · have h0 : app (g (vRank ζ) i) y = ∅ := dif_neg (fun h => (hex h).elim)
        rw [h0] at hwy; exact (not_mem_empty w hwy).elim
    exact cζ.sub_mem hBM hsub
  have hspec : ∀ z, z ∈ vRankStep (x (vRank ζ) i) (g (vRank ζ) i) ↔
      ∃ y, y ∈ x (vRank ζ) i ∧ z ⊆ app (g (vRank ζ) i) y := by
    intro z; unfold vRankStep; rw [mem_un]
    constructor
    · rintro ⟨u, hu, hzu⟩
      obtain ⟨y, hy, rfl⟩ := (mem_repl drep).mp hu
      exact ⟨y, hy, mem_pow.mp hzu⟩
    · rintro ⟨y, hy, hzsub⟩
      exact ⟨pow (app (g (vRank ζ) i) y), (mem_repl drep).mpr ⟨y, hy, rfl⟩, mem_pow.mpr hzsub⟩
  refine ⟨hvalM, fun w hwM => ?_⟩
  constructor
  · intro hw; apply ext; intro z
    constructor
    · intro hz; exact (hspec z).mpr ((hw z (trans_vRank cζ.ord _ hwM _ hz)).mp hz)
    · intro hz; exact (hw z (trans_vRank cζ.ord _ hvalM _ hz)).mpr ((hspec z).mp hz)
  · rintro rfl; exact fun z _ => hspec z

theorem UT_CL.vRankRecG_ut : UT_CL1 (vRankRecG (V := V)) := by
  intro Γ α dα
  have dP : UP_CL Γ.more (fun M j =>
      (Ord (α M j.1) ∧ IsRecGraph M (succ (α M j.1)) vRankStep j.2) ∨
      (¬ Ord (α M j.1) ∧ j.2 = ∅)) :=
    .or (.and (UP_CL.Ord_up dα.old)
          (UP_CL.isRecGraph_up (UT_CL.succ_ut dα.old) .last
            (UT_CL.vRankStep_ut .last UT_CL.last.old)))
      (.and (.neg (UP_CL.Ord_up dα.old)) (.eq .last UT_CL.empty_ut))
  refine UT_CL.unique (p := fun M i g =>
      (Ord (α M i) ∧ IsRecGraph M (succ (α M i)) vRankStep g) ∨
      (¬ Ord (α M i) ∧ g = ∅)) dP ?_
  intro M ⟨ζ, cζ, hM⟩ i hi
  subst hM
  have hαM := dα.inM ⟨ζ, cζ, rfl⟩ hi
  by_cases oα : Ord (α (vRank ζ) i)
  · unfold vRankRecG; rw [ifSet_pos oα]
    have hαζ := (cζ.ord_mem_iff oα).mp hαM
    have hrecM := vRankRec_mem_vRank cζ oα hαζ
    refine ⟨hrecM, fun g hgM => ?_⟩
    constructor
    · rintro (⟨_, hrg⟩ | ⟨hno, _⟩)
      · exact (isRecGraph_iff_eq cζ (by definable) defVRankStep (mem_wfOn (succ (α (vRank ζ) i)))
          (vRankStep_local oα.succ) hrecM hgM).mp hrg
      · exact (hno oα).elim
    · rintro rfl
      exact .inl ⟨oα, (isRecGraph_iff_eq cζ (by definable) defVRankStep (mem_wfOn (succ (α (vRank ζ) i)))
        (vRankStep_local oα.succ) hrecM hrecM).mpr rfl⟩
  · unfold vRankRecG; rw [ifSet_neg oα]
    refine ⟨cζ.empty_mem, fun g _ => ?_⟩
    constructor
    · rintro (⟨ho, _⟩ | ⟨_, rfl⟩)
      · exact (oα ho).elim
      · rfl
    · rintro rfl; exact .inr ⟨oα, rfl⟩

theorem UT_CL.vRankG_ut : UT_CL1 (vRankG (V := V)) := fun dα =>
  UT_CL.app_ut (UT_CL.vRankRecG_ut dα) dα

theorem UT_CL.formBound_ut : UT_CL0 (formBound V) := fun {_} =>
  UT_CL.pow_ut (UT_CL.pow_ut (UT_CL.bin_ut UT_CL.omega_ut
    (UT_CL.congr (UT_CL.vRankG_ut UT_CL.omega_ut) (fun _ _ _ => vRankG_of_ord ord_omega))))

theorem UT_CL.relBound_ut : UT_CL1 (relBound (V := V)) := fun dM =>
  UT_CL.pow_ut (UT_CL.pow_ut (UT_CL.pow_ut (UT_CL.pow_ut (UT_CL.bin_ut UT_CL.omega_ut dM))))

theorem UT_CL.evalBound_ut : UT_CL1 (evalBound (V := V)) := fun dM =>
  UT_CL.pow_ut (UT_CL.pow_ut (UT_CL.bin_ut UT_CL.formBound_ut (UT_CL.relBound_ut dM)))

theorem UT_CL.evalBase_ut : UT_CL1 (evalBase (V := V)) := by
  intro Γ M dM
  unfold evalBase
  refine UT_CL.sep_ut (UT_CL.evalBound_ut dM) ?_ (fun _ _ _ => by unfold natV; definable)
  exact UP_CL.bex UT_CL.omega_ut
    (UP_CL.bex .last
      (UP_CL.bex UT_CL.last.old
        (.or
          (.eq UT_CL.last.old.old.old
            (UT_CL.op_ut
              (UT_CL.op_ut UT_CL.last.old.old (UT_CL.op_ut (UT_CL.natV_ut 0) (UT_CL.op_ut UT_CL.last.old .last)))
              (UT_CL.sep_ut (UT_CL.funcs_ut UT_CL.last.old.old dM.old.old.old.old)
                (.eq (UT_CL.app_ut .last UT_CL.last.old.old) (UT_CL.app_ut .last UT_CL.last.old))
                (fun _ _ _ => by definable))))
          (.eq UT_CL.last.old.old.old
            (UT_CL.op_ut
              (UT_CL.op_ut UT_CL.last.old.old (UT_CL.op_ut (UT_CL.natV_ut 1) (UT_CL.op_ut UT_CL.last.old .last)))
              (UT_CL.sep_ut (UT_CL.funcs_ut UT_CL.last.old.old dM.old.old.old.old)
                (.mem (UT_CL.app_ut .last UT_CL.last.old.old) (UT_CL.app_ut .last UT_CL.last.old))
                (fun _ _ _ => by definable)))))))

theorem UT_CL.evalStepNew_ut : UT_CL2 (evalStepNew (V := V)) := by
  intro Γ M T dM dT
  unfold evalStepNew
  refine UT_CL.sep_ut (UT_CL.evalBound_ut dM) ?_ (fun _ _ _ => by unfold natV; definable)
  refine UP_CL.bex UT_CL.omega_ut ?_
  have dC2 : UP_CL Γ.more.more (fun N u =>
      ∃ φ R, op (op u.2 φ) R ∈ T N u.1.1 ∧
        u.1.2 = op (op u.2 (op (natV 2) φ)) (diff (funcs u.2 (M N u.1.1)) R)) :=
    UP_CL.congr
      (UP_CL.ex (p := fun N (u : Γ.more.more.I) φ =>
        ∃ R, R ∈ N ∧ op (op u.2 φ) R ∈ T N u.1.1 ∧
          u.1.2 = op (op u.2 (op (natV 2) φ)) (diff (funcs u.2 (M N u.1.1)) R))
        (UP_CL.ex (p := fun N (u : Γ.more.more.more.I) R =>
          op (op u.1.2 u.2) R ∈ T N u.1.1.1 ∧
            u.1.1.2 = op (op u.1.2 (op (natV 2) u.2)) (diff (funcs u.1.2 (M N u.1.1.1)) R))
          (.and (.mem (UT_CL.op_ut (UT_CL.op_ut UT_CL.last.old.old UT_CL.last.old) .last) dT.old.old.old.old)
            (.eq UT_CL.last.old.old.old
              (UT_CL.op_ut (UT_CL.op_ut UT_CL.last.old.old (UT_CL.op_ut (UT_CL.natV_ut 2) UT_CL.last.old))
                (UT_CL.diff_ut (UT_CL.funcs_ut UT_CL.last.old.old dM.old.old.old.old) .last))))))
      (fun hN u hu => by
        have hTN := dT.old.old.inM hN hu
        have htr := hN.trans
        constructor
        · rintro ⟨φ, _, R, _, h1, h2⟩; exact ⟨φ, R, h1, h2⟩
        · rintro ⟨φ, R, h1, h2⟩
          obtain ⟨hkφ, hR⟩ := op_parts htr (htr _ hTN _ h1)
          exact ⟨φ, (op_parts htr hkφ).2, R, hR, h1, h2⟩)
  have dC3 : UP_CL Γ.more.more (fun N u =>
      ∃ φ₁ φ₂ R₁ R₂, op (op u.2 φ₁) R₁ ∈ T N u.1.1 ∧ op (op u.2 φ₂) R₂ ∈ T N u.1.1 ∧
        u.1.2 = op (op u.2 (op (natV 3) (op φ₁ φ₂))) (cap R₁ R₂)) :=
    UP_CL.congr
      (UP_CL.ex (p := fun N (u : Γ.more.more.I) φ₁ =>
        ∃ φ₂, φ₂ ∈ N ∧ ∃ R₁, R₁ ∈ N ∧ ∃ R₂, R₂ ∈ N ∧
          op (op u.2 φ₁) R₁ ∈ T N u.1.1 ∧ op (op u.2 φ₂) R₂ ∈ T N u.1.1 ∧
          u.1.2 = op (op u.2 (op (natV 3) (op φ₁ φ₂))) (cap R₁ R₂))
        (UP_CL.ex (p := fun N (u : Γ.more.more.more.I) φ₂ =>
          ∃ R₁, R₁ ∈ N ∧ ∃ R₂, R₂ ∈ N ∧
            op (op u.1.2 u.2) R₁ ∈ T N u.1.1.1 ∧ op (op u.1.2 φ₂) R₂ ∈ T N u.1.1.1 ∧
            u.1.1.2 = op (op u.1.2 (op (natV 3) (op u.2 φ₂))) (cap R₁ R₂))
          (UP_CL.ex (p := fun N (u : Γ.more.more.more.more.I) R₁ =>
            ∃ R₂, R₂ ∈ N ∧
              op (op u.1.1.2 u.1.2) R₁ ∈ T N u.1.1.1.1 ∧ op (op u.1.1.2 u.2) R₂ ∈ T N u.1.1.1.1 ∧
              u.1.1.1.2 = op (op u.1.1.2 (op (natV 3) (op u.1.2 u.2))) (cap R₁ R₂))
            (UP_CL.ex (p := fun N (u : Γ.more.more.more.more.more.I) R₂ =>
              op (op u.1.1.1.2 u.1.1.2) u.2 ∈ T N u.1.1.1.1.1 ∧ op (op u.1.1.1.2 u.1.2) R₂ ∈ T N u.1.1.1.1.1 ∧
              u.1.1.1.1.2 = op (op u.1.1.1.2 (op (natV 3) (op u.1.1.2 u.1.2))) (cap u.2 R₂))
              (.and (.mem (UT_CL.op_ut (UT_CL.op_ut UT_CL.last.old.old.old.old UT_CL.last.old.old.old) UT_CL.last.old)
                  dT.old.old.old.old.old.old)
                (.and (.mem (UT_CL.op_ut (UT_CL.op_ut UT_CL.last.old.old.old.old UT_CL.last.old.old) .last)
                    dT.old.old.old.old.old.old)
                  (.eq UT_CL.last.old.old.old.old.old
                    (UT_CL.op_ut
                      (UT_CL.op_ut UT_CL.last.old.old.old.old
                        (UT_CL.op_ut (UT_CL.natV_ut 3) (UT_CL.op_ut UT_CL.last.old.old.old UT_CL.last.old.old)))
                      (UT_CL.cap_ut UT_CL.last.old .last)))))))))
      (fun hN u hu => by
        have hTN := dT.old.old.inM hN hu
        have htr := hN.trans
        constructor
        · rintro ⟨φ₁, _, φ₂, _, R₁, _, R₂, _, h1, h2, h3⟩; exact ⟨φ₁, φ₂, R₁, R₂, h1, h2, h3⟩
        · rintro ⟨φ₁, φ₂, R₁, R₂, h1, h2, h3⟩
          obtain ⟨hk1, hR1⟩ := op_parts htr (htr _ hTN _ h1)
          obtain ⟨hk2, hR2⟩ := op_parts htr (htr _ hTN _ h2)
          exact ⟨φ₁, (op_parts htr hk1).2, φ₂, (op_parts htr hk2).2, R₁, hR1, R₂, hR2, h1, h2, h3⟩)
  have dC4 : UP_CL Γ.more.more (fun N u =>
      ∃ φ R, op (op (succ u.2) φ) R ∈ T N u.1.1 ∧
        u.1.2 = op (op u.2 (op (natV 4) φ))
          (sep (funcs u.2 (M N u.1.1)) (fun s => ∃ x, x ∈ M N u.1.1 ∧ bin s (up (op u.2 x) (op u.2 x)) ∈ R))) :=
    UP_CL.congr
      (UP_CL.ex (p := fun N (u : Γ.more.more.I) φ =>
        ∃ R, R ∈ N ∧ op (op (succ u.2) φ) R ∈ T N u.1.1 ∧
          u.1.2 = op (op u.2 (op (natV 4) φ))
            (sep (funcs u.2 (M N u.1.1)) (fun s => ∃ x, x ∈ M N u.1.1 ∧ bin s (up (op u.2 x) (op u.2 x)) ∈ R)))
        (UP_CL.ex (p := fun N (u : Γ.more.more.more.I) R =>
          op (op (succ u.1.2) u.2) R ∈ T N u.1.1.1 ∧
            u.1.1.2 = op (op u.1.2 (op (natV 4) u.2))
              (sep (funcs u.1.2 (M N u.1.1.1)) (fun s => ∃ x, x ∈ M N u.1.1.1 ∧ bin s (up (op u.1.2 x) (op u.1.2 x)) ∈ R)))
          (.and (.mem (UT_CL.op_ut (UT_CL.op_ut (UT_CL.succ_ut UT_CL.last.old.old) UT_CL.last.old) .last)
              dT.old.old.old.old)
            (.eq UT_CL.last.old.old.old
              (UT_CL.op_ut (UT_CL.op_ut UT_CL.last.old.old (UT_CL.op_ut (UT_CL.natV_ut 4) UT_CL.last.old))
                (UT_CL.sep_ut (UT_CL.funcs_ut UT_CL.last.old.old dM.old.old.old.old)
                  (UP_CL.bex dM.old.old.old.old.old
                    (.mem (UT_CL.bin_ut UT_CL.last.old
                      (UT_CL.up_ut (UT_CL.op_ut UT_CL.last.old.old.old.old .last)
                        (UT_CL.op_ut UT_CL.last.old.old.old.old .last)))
                      UT_CL.last.old.old))
                  (fun _ _ _ => by definable)))))))
      (fun hN u hu => by
        have hTN := dT.old.old.inM hN hu
        have htr := hN.trans
        constructor
        · rintro ⟨φ, _, R, _, h1, h2⟩; exact ⟨φ, R, h1, h2⟩
        · rintro ⟨φ, R, h1, h2⟩
          obtain ⟨hkφ, hR⟩ := op_parts htr (htr _ hTN _ h1)
          exact ⟨φ, (op_parts htr hkφ).2, R, hR, h1, h2⟩)
  exact .or dC2 (.or dC3 dC4)

theorem UT_CL.evalStep_ut : UT_CL2 (evalStep (V := V)) := fun dM dT =>
  UT_CL.bin_ut dT (UT_CL.evalStepNew_ut dM dT)

theorem UT_CL.evalStage_ut : UT_CL1 (evalStage (V := V)) := by
  intro Γ M dM
  have dStep : UT_CL Γ.more.more (fun N i =>
      omegaStep (evalBase (M N i.1.1)) (evalStep (M N i.1.1)) i.2 i.1.2) := by
    refine UT_CL.unique (p := fun N i w =>
        (i.2 = ∅ ∧ w = evalBase (M N i.1.1)) ∨
        (i.2 ≠ ∅ ∧ w = evalStep (M N i.1.1) (app i.1.2 (un i.2))))
      (.or (.and (.eq UT_CL.last.old UT_CL.empty_ut) (.eq .last (UT_CL.evalBase_ut dM.old.old.old)))
        (.and (UT_CL.ne UT_CL.last.old UT_CL.empty_ut)
          (.eq .last (UT_CL.evalStep_ut dM.old.old.old
            (UT_CL.app_ut UT_CL.last.old.old (UT_CL.un_ut UT_CL.last.old)))))) ?_
    intro N ⟨ζ, cζ, hN⟩ i hi
    subst hN
    unfold omegaStep
    by_cases h0 : i.2 = ∅
    · rw [ifSet_pos h0]
      refine ⟨(UT_CL.evalBase_ut dM.old.old).inM ⟨ζ, cζ, rfl⟩ hi, fun w _ => ?_⟩
      constructor
      · rintro (⟨_, rfl⟩ | ⟨hne, _⟩)
        · rfl
        · exact (hne h0).elim
      · rintro rfl; exact .inl ⟨h0, rfl⟩
    · rw [ifSet_neg h0]
      have hwM := (UT_CL.evalStep_ut dM.old.old (UT_CL.app_ut UT_CL.last.old (UT_CL.un_ut .last))).inM ⟨ζ, cζ, rfl⟩ hi
      refine ⟨hwM, fun w _ => ?_⟩
      constructor
      · rintro (⟨heq, _⟩ | ⟨_, rfl⟩)
        · exact (h0 heq).elim
        · rfl
      · rintro rfl; exact .inr ⟨h0, rfl⟩
  have dRG := UP_CL.isRecGraph_up (Γ := Γ.more) (a := fun _ _ => omega V)
    (g := fun _ j => j.2) (F := fun N j => omegaStep (evalBase (M N j.1)) (evalStep (M N j.1)))
    UT_CL.omega_ut .last dStep
  refine UT_CL.unique (p := fun N i g =>
      IsRecGraph N (omega V) (omegaStep (evalBase (M N i)) (evalStep (M N i))) g) dRG ?_
  intro N ⟨ζ, cζ, hN⟩ i hi
  subst hN
  have hrecM : evalStage (M (vRank ζ) i) ∈ vRank ζ := evalStage_mem_vRank cζ (dM.inM ⟨ζ, cζ, rfl⟩ hi)
  refine ⟨hrecM, fun g hgM => ?_⟩
  exact isRecGraph_iff_eq cζ (by definable)
    (defOmegaStep (evalBase (M (vRank ζ) i)) (fun {_ _} dT => evalStep_df (.par (M (vRank ζ) i)) dT))
    (mem_wfOn (omega V)) (omegaStep_local (evalBase (M (vRank ζ) i)) (evalStep (M (vRank ζ) i))) hrecM hgM

theorem UT_CL.evalAll_ut : UT_CL1 (evalAll (V := V)) := by
  intro Γ M dM
  have dP : UP_CL Γ.more (fun N u =>
      ∀ z, z ∈ N → (z ∈ u.2 ↔ ∃ n, n ∈ omega V ∧ z ∈ app (evalStage (M N u.1)) n)) :=
    UP_CL.all (.iff (.mem .last UT_CL.last.old)
      (UP_CL.bex UT_CL.omega_ut (.mem UT_CL.last.old (UT_CL.app_ut (UT_CL.evalStage_ut dM.old.old.old) .last))))
  refine UT_CL.unique (p := fun N i w =>
      ∀ z, z ∈ N → (z ∈ w ↔ ∃ n, n ∈ omega V ∧ z ∈ app (evalStage (M N i)) n)) dP ?_
  intro N ⟨ζ, cζ, hN⟩ i hi
  subst hN
  have hEA := evalAll_mem_vRank cζ (dM.inM ⟨ζ, cζ, rfl⟩ hi)
  refine ⟨hEA, fun w hwM => ?_⟩
  constructor
  · intro hw; apply ext; intro z; rw [mem_evalAll_iff]
    constructor
    · intro hz; exact (hw z (trans_vRank cζ.ord _ hwM _ hz)).mp hz
    · intro hz; exact (hw z (trans_vRank cζ.ord _ hEA _ (mem_evalAll_iff.mpr hz))).mpr hz
  · rintro rfl z _; exact mem_evalAll_iff

theorem UP_CL.IntElementary_up : UP_CL2 (IntElementary (V := V)) := by
  intro Γ M j dM dj
  have hvω : UT_CL0 (vRank (omega V)) := fun {_} =>
    UT_CL.congr (UT_CL.vRankG_ut UT_CL.omega_ut) (fun _ _ _ => vRankG_of_ord ord_omega)
  have dP : UP_CL Γ (fun N i =>
      IsFun (j N i) (M N i) (M N i) ∧
      ∀ p, p ∈ evalAll (M N i) → ∀ k, k ∈ omega V →
        ∀ φ, φ ∈ vRank (omega V) → ∀ R, R ∈ relBound (M N i) →
          p = op (op k φ) R → ∀ s, s ∈ funcs k (M N i) →
            (s ∈ R ↔ compGraph k (j N i) s ∈ R)) :=
    .and (UP_CL.IsFun_up dj dM dM)
      (UP_CL.ball (UT_CL.evalAll_ut dM)
        (UP_CL.ball UT_CL.omega_ut
          (UP_CL.ball hvω
            (UP_CL.ball (UT_CL.relBound_ut dM.old.old.old)
              (.imp (.eq UT_CL.last.old.old.old (UT_CL.op_ut (UT_CL.op_ut UT_CL.last.old.old UT_CL.last.old) .last))
                (UP_CL.ball (UT_CL.funcs_ut UT_CL.last.old.old dM.old.old.old.old)
                  (.iff (.mem .last UT_CL.last.old)
                    (.mem (UT_CL.compGraph_ut UT_CL.last.old.old.old dj.old.old.old.old.old .last)
                      UT_CL.last.old))))))))
  refine UP_CL.congr dP (fun _ _ _ => ?_)
  unfold IntElementary
  apply and_congr_right; intro _
  constructor
  · intro h k φ R hk hmem s hs
    obtain ⟨_, _, _, _, heq, _, hφ, hR⟩ := evalAll_shape hmem
    obtain ⟨he1, rfl⟩ := op_inj heq; obtain ⟨rfl, rfl⟩ := op_inj he1
    exact h _ hmem k hk φ hφ R (mem_relBound hk hR) rfl s hs
  · intro h p hp k hk φ _ R _ heq s hs
    exact h k φ R hk (heq ▸ hp) s hs

/-- **Uniform `ClosedLimit` Definability of `FailAt`:**
A single first-order formula defines `FailAt γ β` across ALL `ClosedLimit` ranks `vRank ζ`! -/
theorem UP_CL.FailAt_up : UP_CL2 (FailAt (V := V)) := by
  intro Γ γ β dγ dβ
  have dP : UP_CL Γ (fun N i =>
      Ord (β N i) ∧ γ N i ⊆ β N i ∧ ∃ α, α ∈ γ N i ∧
        ¬ ∃ k, k ∈ funcs (vRankG (β N i)) (vRankG (β N i)) ∧
          IntElementary (vRankG (β N i)) k ∧
          ∃ c, c ∈ γ N i ∧ CriticalAt k c ∧ α ∈ c) :=
    .and (UP_CL.Ord_up dβ)
      (.and (UT_CL.sub dγ dβ)
        (UP_CL.bex dγ
          (.neg (UP_CL.bex (UT_CL.funcs_ut (UT_CL.vRankG_ut dβ.old) (UT_CL.vRankG_ut dβ.old))
            (.and (UP_CL.IntElementary_up (UT_CL.vRankG_ut dβ.old.old) .last)
              (UP_CL.bex dγ.old.old
                (.and (UP_CL.CriticalAt_up UT_CL.last.old .last)
                  (.mem UT_CL.last.old.old .last))))))))
  refine UP_CL.congr dP (fun _ _ _ => ?_)
  unfold FailAt
  apply and_congr_right; intro oβ
  rw [vRankG_of_ord oβ]
  apply and_congr_right; intro _
  apply exists_congr; intro α
  apply and_congr_right; intro _
  apply not_congr
  constructor
  · rintro ⟨k, _, ek, c, hcγ, cp, hαc⟩; exact ⟨k, ek, c, cp, hαc, hcγ⟩
  · rintro ⟨k, ek, c, cp, hαc, hcγ⟩; exact ⟨k, mem_funcs.mpr ek.1, ek, c, hcγ, cp, hαc⟩

/-- **3-line Cross-Height `FailAt` Preservation** via `UP_CL.FailAt_up`! -/
theorem ElemEmbV.preserves_FailAt {α θ p γ β : V}
    (e : ElemEmbV (vRank α) (vRank θ) p) (cα : ClosedLimit α) (cθ : ClosedLimit θ)
    (hγ : γ ∈ vRank α) (hβ : β ∈ vRank α) :
    FailAt γ β ↔ FailAt (app p γ) (app p β) :=
  e.preserves_UP_CL2 cα cθ UP_CL.FailAt_up hγ hβ

/-- **Choiceless Downward Ordinal Reflection (`choicelessExtendible_reflects_sigma2`):**
Under `ChoicelessExtendible κ`, for any ordinal parameter `a ∈ κ` and any `UP_CL2` predicate `Q`,
if there exists an ordinal `γ` with `Q γ a`, then there already exists an ordinal `γ₀ ∈ κ`
with `Q γ₀ a`. (Zero `AC`, zero `DC`.) -/
theorem choicelessExtendible_reflects_sigma2 {κ a : V} {Q : V → V → Prop}
    (he : ChoicelessExtendible κ) (ha : a ∈ κ) (dQ : UP_CL2 Q)
    (hQ_ex : ∃ γ, Ord γ ∧ Q γ a) :
    ∃ γ₀, γ₀ ∈ κ ∧ Q γ₀ a := by
  apply Classical.byContradiction; intro hno
  obtain ⟨γ, oγ, hQγ⟩ := hQ_ex
  obtain ⟨α, cα, hbinα, _⟩ := exists_closedLimit_above (ord_bin he.1 oγ)
    thetaOrd thetaOrd_df (fun δ _ => ord_thetaOrd δ)
  have hκα : κ ∈ α := cα.ord.subset_mem he.1 hbinα (fun _ h => mem_bin.mpr (.inl h))
  have hγα : γ ∈ α := cα.ord.subset_mem oγ hbinα (fun _ h => mem_bin.mpr (.inr h))
  obtain ⟨θ, p, cθ, ep, cp, hαpκ⟩ := he.2 α cα hκα
  have hκM : κ ∈ vRank α := ord_mem_vRank cα.ord hκα
  have haM : a ∈ vRank α := ord_mem_vRank cα.ord (cα.ord.mem_trans hκα ha)
  have hfix_a : app p a = a := cp.2.2 a ha
  let NoneBelow : V → V → Prop := fun k a' => ∀ x, x ∈ k → ¬ Q x a'
  have dNoneBelow : UP_CL2 NoneBelow := fun dk da' =>
    UP_CL.ball dk (.neg (dQ .last da'.old))
  have hNone_κ : NoneBelow κ a := fun x hx hQx => hno ⟨x, hx, hQx⟩
  have hNone_pκ : NoneBelow (app p κ) a := by
    have h := (ep.preserves_UP_CL2 cα cθ dNoneBelow hκM haM).mp hNone_κ
    rwa [hfix_a] at h
  have ojpκ : Ord (app p κ) := by
    let Γ := (Ctx.nil V).more
    obtain ⟨ψ, hψ⟩ := (UP_CL.Ord_up (Γ := Γ) (x := fun _ i => i.2) UT_CL.last).compile
      (namesM_nil V).more
    have hs := ep.2 ψ (extendEnv Empty.elim κ) (fun | none => hκM | some b => b.elim)
    have heq : (fun b => app p (extendEnv Empty.elim κ b)) = extendEnv Empty.elim (app p κ) := by
      funext b; cases b with | none => rfl | some c => exact c.elim
    rw [heq] at hs
    exact (hψ ⟨θ, cθ, rfl⟩ ((), app p κ) ((InM.nil _ ()).more (ep.1.app hκM))).mp
      (hs.mp ((hψ ⟨α, cα, rfl⟩ ((), κ) ((InM.nil _ ()).more hκM)).mpr he.1))
  exact hNone_pκ γ (ojpκ.mem_trans hαpκ hγα) hQγ

/-! ## 3. Headline Cross-Axis Mutual Exclusion (Zero `AC`, Zero `DC`) -/

/-- **Headline Mutual Exclusion (`ZF ⊢ ¬(ChoicelessExtendible κ ∧ LeastRankBerkeley lam ∧ κ ⊆ lam)`):**
Zero `AC`, zero `DC`, valid across every first-order model of `ZF` (including externally
nonstandard models!). -/
theorem no_choicelessExtendible_le_leastRankBerkeley {κ lam : V}
    (he : ChoicelessExtendible κ) (hl : LeastRankBerkeley lam) (hle : κ ⊆ lam) : False := by
  -- 1. Choose a `ClosedLimit α` strictly above `bin (betaStar lam) lam`.
  obtain ⟨α, cα, hbinα, _⟩ := exists_closedLimit_above (ord_bin (ord_betaStar lam) hl.1.1)
    thetaOrd thetaOrd_df (fun γ _ => ord_thetaOrd γ)
  have hbsα : betaStar lam ∈ α :=
    cα.ord.subset_mem (ord_betaStar lam) hbinα (fun _ h => mem_bin.mpr (.inl h))
  have hlamα : lam ∈ α :=
    cα.ord.subset_mem hl.1.1 hbinα (fun _ h => mem_bin.mpr (.inr h))
  have hκα : κ ∈ α := by
    rcases (he.1.subset_iff hl.1.1).mp hle with hlt | rfl
    · exact cα.ord.mem_trans hlamα hlt
    · exact hlamα
  -- 2. Apply `ChoicelessExtendible κ` at `α`.
  obtain ⟨θ, p, cθ, ep, cp, hαpκ⟩ := he.2 α cα hκα
  have hκM : κ ∈ vRank α := ord_mem_vRank cα.ord hκα
  -- 3. Compile `∀ γ ∈ k, γ ≠ ∅ → ∃ β ∈ M, FailAt γ β` uniformly across all `ClosedLimit` ranks!
  have dFailSomeCL : UP_CL (Ctx.nil V).more
      (fun M i => ∀ γ, γ ∈ i.2 → γ ≠ ∅ → ∃ β, β ∈ M ∧ FailAt γ β) :=
    UP_CL.ball UT_CL.last (.imp (UT_CL.ne .last UT_CL.empty_ut)
      (UP_CL.ex (UP_CL.FailAt_up UT_CL.last.old .last)))
  obtain ⟨φ, hφ⟩ := dFailSomeCL.compile (namesM_nil V).more
  have hsatα : ∀ γ, γ ∈ κ → γ ≠ ∅ → ∃ β, β ∈ vRank α ∧ FailAt γ β := by
    intro γ hγκ hne
    have hγlam : γ ∈ lam := hle γ hγκ
    obtain ⟨ofh, hfail, _, hsub_bs⟩ := failHeight_spec_of_least hl hγlam hne
    have hfhα : failHeight γ ∈ α := cα.ord.subset_mem ofh hbsα hsub_bs
    exact ⟨failHeight γ, ord_mem_vRank cα.ord hfhα, hfail⟩
  have htr : φ.sat (vRank α) (extendEnv Empty.elim κ) ↔
      φ.sat (vRank θ) (extendEnv Empty.elim (app p κ)) := by
    have hs := ep.2 φ (extendEnv Empty.elim κ) (fun | none => hκM | some a => a.elim)
    have heq : (fun a => app p (extendEnv Empty.elim κ a)) = extendEnv Empty.elim (app p κ) := by
      funext a; cases a with | none => rfl | some b => exact b.elim
    rwa [heq] at hs
  have hFailAt_pκ : ∀ γ, γ ∈ app p κ → γ ≠ ∅ → ∃ β, β ∈ vRank θ ∧ FailAt γ β :=
    (hφ ⟨θ, cθ, rfl⟩ ((), app p κ) ((InM.nil _ ()).more (ep.1.app hκM))).mp
      (htr.mp ((hφ ⟨α, cα, rfl⟩ ((), κ) ((InM.nil _ ()).more hκM)).mpr hsatα))
  -- 4. Instantiate at `γ = lam ∈ α ∈ app p κ`!
  have ojpκ : Ord (app p κ) := by
    obtain ⟨ψ, hψ⟩ := (UP_CL.Ord_up (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) UT_CL.last).compile
      (namesM_nil V).more
    have hs := ep.2 ψ (extendEnv Empty.elim κ) (fun | none => hκM | some a => a.elim)
    have heq : (fun a => app p (extendEnv Empty.elim κ a)) = extendEnv Empty.elim (app p κ) := by
      funext a; cases a with | none => rfl | some b => exact b.elim
    rw [heq] at hs
    exact (hψ ⟨θ, cθ, rfl⟩ ((), app p κ) ((InM.nil _ ()).more (ep.1.app hκM))).mp
      (hs.mp ((hψ ⟨α, cα, rfl⟩ ((), κ) ((InM.nil _ ()).more hκM)).mpr he.1))
  have hlam_pκ : lam ∈ app p κ := ojpκ.mem_trans hαpκ hlamα
  obtain ⟨βstar, _, hfail_lam⟩ := hFailAt_pκ lam hlam_pκ hl.1.2.1
  exact hl.1.not_failAt hfail_lam.1 hfail_lam

/-- **Headline Reflection Corollary (Zero `AC`, Zero `DC`):**
If there is a choiceless extendible `κ` and ANY rank-Berkeley cardinal `lam`,
then the **least** rank-Berkeley cardinal `lam₀` lies strictly below `κ` (`lam₀ ∈ κ`). -/
theorem choicelessExtendible_rankBerkeley_reflects_below {κ lam : V}
    (he : ChoicelessExtendible κ) (hr : RankBerkeley lam) :
    ∃ lam₀, lam₀ ∈ κ ∧ LeastRankBerkeley lam₀ := by
  obtain ⟨lam₀, hl₀, _⟩ := exists_leastRankBerkeley_of_rankBerkeley hr
  refine ⟨lam₀, ?_, hl₀⟩
  rcases he.1.trichotomy hl₀.1.1 with hlt | heq | hgt
  · exact (no_choicelessExtendible_le_leastRankBerkeley he hl₀ (hl₀.1.1.mem_subset hlt)).elim
  · exact (no_choicelessExtendible_le_leastRankBerkeley he hl₀ (fun _ h => heq ▸ h)).elim
  · exact hgt

/-! ## 4. Breakthrough II Ordinal-Coding Obstructions in First-Order `ZF` -/

/-- For any `j : V_τ ≺ V_τ` (`ClosedLimit τ`) and any `j`-fixed `W ∈ vRank τ`, `W` maps
every `j`-fixed argument `ξ ∈ vRank τ` to a `j`-fixed value `app W ξ`. -/
theorem Elementary.fixed_map_preserves_fixed_pts {τ j W ξ : V} (cτ : ClosedLimit τ)
    (ej : Elementary (vRank τ) j) (hWM : W ∈ vRank τ) (hξM : ξ ∈ vRank τ)
    (hfixW : app j W = W) (hfixξ : app j ξ = ξ) :
    app j (app W ξ) = app W ξ := by
  have h1 := ej.preserves_MT2 (MT.app_mt cτ) hWM hξM
  rw [hfixW, hfixξ] at h1
  exact h1

/-- **Breakthrough II Obstruction 1 (`leastRankBerkeley_fixed_map_misses_moved_singletons`):**
Under `j : V_τ ≺ V_τ` (`ClosedLimit τ`, `lam ∈ τ`) with `CriticalAt j κ` (`κ ∈ lam`),
if `W ∈ vRank τ` is fixed by `j` (`app j W = W`), then for EVERY moved ordinal `γ ∈ lam`
(`app j γ ≠ γ` — in particular, by `least_rBC_universal_floor`, EVERY ordinal `γ` with
`κ ⊆ γ ∈ lam`!), the singleton `{γ} = up γ γ` is NEVER of the form `app W ξ` for any
`j`-fixed `ξ ∈ vRank τ`! -/
theorem leastRankBerkeley_fixed_map_misses_moved_singletons {τ j γ W ξ : V} (cτ : ClosedLimit τ)
    (ej : Elementary (vRank τ) j) (hγτ : γ ∈ τ) (hWM : W ∈ vRank τ) (hξM : ξ ∈ vRank τ)
    (hfixW : app j W = W) (hfixξ : app j ξ = ξ) (hmoved : app j γ ≠ γ) :
    app W ξ ≠ up γ γ := by
  intro heq
  have hγM : γ ∈ vRank τ := ord_mem_vRank cτ.ord (by exact hγτ)
  have hfixVal : app j (app W ξ) = app W ξ :=
    ej.fixed_map_preserves_fixed_pts cτ hWM hξM hfixW hfixξ
  have hj_up : app j (up γ γ) = up (app j γ) (app j γ) :=
    ej.preserves_MT2 (MT.up_mt cτ) hγM hγM
  rw [heq, hj_up] at hfixVal
  have hmem : app j γ ∈ up γ γ := hfixVal ▸ (mem_up.mpr (.inl rfl))
  rcases mem_up.mp hmem with h | h <;> exact hmoved h

/-- **Breakthrough II Obstruction 2 (`leastRankBerkeley_no_fixed_surj_onto_pow_lam_of_fixed_dom`):**
Under `LeastRankBerkeley lam` (`ClosedLimit τ`, `lam ∈ τ`, `j : V_τ ≺ V_τ`, `CriticalAt j κ`,
`κ ∈ lam`), NO `j`-fixed function `W ∈ vRank τ` can surject an ordinal `θ₀` consisting solely
of `j`-fixed ordinals onto `pow lam` (because `{κ} ∈ pow lam` is moved by `j`!). -/
theorem leastRankBerkeley_no_fixed_surj_onto_pow_lam_of_fixed_dom {τ lam j κ θ₀ W : V}
    (cτ : ClosedLimit τ) (_olam : Ord lam) (hlamτ : lam ∈ τ)
    (ej : Elementary (vRank τ) j) (cp : CriticalAt j κ) (hκlam : κ ∈ lam)
    (hWM : W ∈ vRank τ) (hfixW : app j W = W)
    (hθfix : ∀ ξ, ξ ∈ θ₀ → ξ ∈ vRank τ ∧ app j ξ = ξ) :
    ¬ (∀ y, y ∈ pow lam → ∃ ξ, ξ ∈ θ₀ ∧ app W ξ = y) := by
  intro hsurj
  have hκ_sub_lam : up κ κ ∈ pow lam := mem_pow.mpr fun z hz => by
    rcases mem_up.mp hz with rfl | rfl <;> exact hκlam
  obtain ⟨ξ, hξθ, heq⟩ := hsurj (up κ κ) hκ_sub_lam
  obtain ⟨hξM, hfixξ⟩ := hθfix ξ hξθ
  exact leastRankBerkeley_fixed_map_misses_moved_singletons cτ ej
    (cτ.ord.mem_trans hlamτ hκlam) hWM hξM hfixW hfixξ cp.2.1 heq

/-- **Breakthrough II Obstruction 3 (`leastRankBerkeley_no_fixed_surj_onto_pow_lam_sub_crit`):**
Specializing to any ordinal `θ₀ ⊆ κ` below the critical point: no `j`-fixed `W ∈ vRank τ`
surjects `θ₀` onto `pow lam`. -/
theorem leastRankBerkeley_no_fixed_surj_onto_pow_lam_sub_crit {τ lam j κ θ₀ W : V}
    (cτ : ClosedLimit τ) (olam : Ord lam) (hlamτ : lam ∈ τ)
    (ej : Elementary (vRank τ) j) (cp : CriticalAt j κ) (hκlam : κ ∈ lam)
    (hWM : W ∈ vRank τ) (hfixW : app j W = W) (hθsub : θ₀ ⊆ κ) :
    ¬ (∀ y, y ∈ pow lam → ∃ ξ, ξ ∈ θ₀ ∧ app W ξ = y) :=
  leastRankBerkeley_no_fixed_surj_onto_pow_lam_of_fixed_dom cτ olam hlamτ ej cp hκlam hWM hfixW
    (fun ξ hξ => ⟨ord_mem_vRank cτ.ord (cτ.ord.mem_trans (cτ.ord.mem_trans hlamτ hκlam) (hθsub ξ hξ)),
      cp.2.2 ξ (hθsub ξ hξ)⟩)

/-! ## 5. End-to-End First-Order `ModelsZFAxioms` Lifts -/

theorem ModelsZFAxioms.rankBerkeley_iff_intRankBerkeley {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam : V, RankBerkeley lam ↔ IntRankBerkeley lam := by
  letI := m.modelsZF.interface
  intro lam; exact Bk.rankBerkeley_iff_intRankBerkeley

theorem ModelsZFAxioms.no_choicelessExtendible_le_leastRankBerkeley {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ lam : V, ChoicelessExtendible κ → LeastRankBerkeley lam → κ ⊆ lam → False := by
  letI := m.modelsZF.interface
  intro κ lam he hl hle; exact Bk.no_choicelessExtendible_le_leastRankBerkeley he hl hle

theorem ModelsZFAxioms.choicelessExtendible_rankBerkeley_reflects_below {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ lam : V, ChoicelessExtendible κ → RankBerkeley lam →
      ∃ lam₀ : V, lam₀ ∈ κ ∧ LeastRankBerkeley lam₀ := by
  letI := m.modelsZF.interface
  intro κ lam he hr; exact Bk.choicelessExtendible_rankBerkeley_reflects_below he hr

theorem ModelsZFAxioms.leastRankBerkeley_no_fixed_surj_onto_pow_lam_sub_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ τ lam j κ θ₀ W : V,
      ClosedLimit τ → Ord lam → lam ∈ τ →
      Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam →
      W ∈ vRank τ → app j W = W → θ₀ ⊆ κ →
      ¬ (∀ y, y ∈ pow lam → ∃ ξ, ξ ∈ θ₀ ∧ app W ξ = y) := by
  letI := m.modelsZF.interface
  intro τ lam j κ θ₀ W cτ olam hlamτ ej cp hκlam hWM hfixW hθsub
  exact Bk.leastRankBerkeley_no_fixed_surj_onto_pow_lam_sub_crit
    cτ olam hlamτ ej cp hκlam hWM hfixW hθsub

end
end Bk

#print axioms Bk.rankBerkeley_iff_intRankBerkeley
#print axioms Bk.RankBerkeley.not_failAt
#print axioms Bk.ElemEmbV.preserves_FailAt
#print axioms Bk.no_choicelessExtendible_le_leastRankBerkeley
#print axioms Bk.choicelessExtendible_rankBerkeley_reflects_below
#print axioms Bk.leastRankBerkeley_no_fixed_surj_onto_pow_lam_sub_crit
#print axioms Bk.ModelsZFAxioms.rankBerkeley_iff_intRankBerkeley
#print axioms Bk.ModelsZFAxioms.no_choicelessExtendible_le_leastRankBerkeley
#print axioms Bk.ModelsZFAxioms.choicelessExtendible_rankBerkeley_reflects_below
#print axioms Bk.ModelsZFAxioms.leastRankBerkeley_no_fixed_surj_onto_pow_lam_sub_crit

