import CoarseBerkeleyNoGo
import OrbitAndCoarseProximityCountableOrd

/-!
# Wave 57 Gen-167 (`LW-509`, Rung 2): Cofinality-Free Periodic `V_ω`-Cover &
# Countable-Cover Proto-Berkeley Refutations + First-Order `ZF` Survival Walls

1. **Section 1 — Automatic `ω < crit(j)`, `Θ(V_ω) < crit(j)`, & Positive-Iterate Criticality**:
   - `Elementary.omega_mem_crit`
   - `Elementary.thetaV_omega_mem_crit`
   - `CriticalAt.iterElem_pos`

2. **Section 2 — Cofinality-Free Periodic `V_ω`-Cover & Countable-Cover Proto-Berkeley Refutations**:
   - `ProtoVOmegaPeriodicCoarselyBerkeley`
   - `ProtoVOmegaCoarselyBerkeley`
   - `ProtoCountablyCoarselyBerkeley`
   - `VGammaCoarselyBerkeley.to_protoVOmega`, `ProtoVOmegaCoarselyBerkeley.to_periodic`,
     `ProtoCountablyCoarselyBerkeley.to_protoVOmega`
   - `ProtoVOmegaPeriodicCoarselyBerkeley.to_ordOmegaProto`
   - `no_protoVOmegaPeriodicCoarselyBerkeley`, `no_protoVOmegaCoarselyBerkeley`,
     `no_protoCountablyCoarselyBerkeley` and `ModelsZFAxioms.*` lifts.

3. **Section 3 — First-Order `[ZF V]` Survival Wall Theorems Sealing Axis A**:
   - `forwardOrbitCover_survives_in_fixed_subrank` and `ModelsZFAxioms` lift
   - `finiteOrdSet_bcp_survives_under_cofinal_crit` and `ModelsZFAxioms` lift
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Section 1: Automatic `ω < crit(j)`, `Θ(V_ω) < crit(j)`, & Positive-Iterate Criticality -/

theorem Elementary.omega_mem_crit {α j c : V} (cα : ClosedLimit α)
    (e : Elementary (vRank α) j) (cp : CriticalAt j c) (_hcα : c ∈ α) :
    omega V ∈ c := by
  rcases ord_omega.trichotomy cp.1 with hlt | heq | hgt
  · exact hlt
  · have hfixω : app j (omega V) = omega V := e.preserves_MT0 (MT.omega_mt cα)
    rw [heq] at hfixω
    exact (cp.2.1 hfixω).elim
  · exact (cp.2.1 (e.fixes_omega cα c hgt)).elim

theorem Elementary.thetaV_omega_mem_crit {α j c : V} (cα : ClosedLimit α)
    (e : Elementary (vRank α) j) (cp : CriticalAt j c) (hcα : c ∈ α) :
    thetaV (omega V) ∈ c :=
  e.crit_gt_theta cα cp hcα ord_omega (e.omega_mem_crit cα cp hcα)

theorem CriticalAt.iterElem_pos {α j c n : V} (cα : ClosedLimit α)
    (e : Elementary (vRank α) j) (cp : CriticalAt j c) (hcα : c ∈ α)
    (hn : n ∈ omega V) (hpos : (∅ : V) ∈ n) :
    CriticalAt (iterElem (vRank α) j n) c := by
  refine ⟨cp.1, ?_, ?_⟩
  · intro hfix
    exact cp.2.1 ((elem_iterElem_pos_fix_iff cα e hcα hn hpos).mp hfix)
  · intro x hx
    exact (elem_iterElem_pos_fix_iff cα e (cα.ord.mem_trans hcα hx) hn hpos).mpr (cp.2.2 x hx)

/-! ## Section 2: Cofinality-Free Periodic `V_ω`-Cover & Countable-Cover Proto-Berkeley Refutations -/

/-- Cofinality-free, periodic-invariance `V_ω`-cover proto-Berkeley predicate:
NO `∀ η ∈ δ, η ∈ c` cofinality requirement, AND `app j Y = Y` is weakened to
positive-iterate periodic invariance `∃ n ∈ ω, ∅ ∈ n ∧ app (j^n) Y = Y`. -/
def ProtoVOmegaPeriodicCoarselyBerkeley (δ : V) : Prop :=
  Ord δ ∧ ∀ α y, ClosedLimit α → δ ∈ α → y ∈ vRank α →
    ∃ Y, Y ∈ vRank α ∧ y ∈ Y ∧ (∃ f, Onto f (vRank (omega V)) Y) ∧
      ∃ j c, Elementary (vRank α) j ∧ CriticalAt j c ∧ c ∈ δ ∧
        ∃ n, n ∈ omega V ∧ (∅ : V) ∈ n ∧ app (iterElem (vRank α) j n) Y = Y

/-- Cofinality-free 1-step `V_ω`-cover proto-Berkeley predicate. -/
def ProtoVOmegaCoarselyBerkeley (δ : V) : Prop :=
  Ord δ ∧ ∀ α y, ClosedLimit α → δ ∈ α → y ∈ vRank α →
    ∃ Y, Y ∈ vRank α ∧ y ∈ Y ∧ (∃ f, Onto f (vRank (omega V)) Y) ∧
      ∃ j c, Elementary (vRank α) j ∧ CriticalAt j c ∧ c ∈ δ ∧ app j Y = Y

/-- Cofinality-free 1-step countable-cover proto-Berkeley predicate (`Onto f ω Y`). -/
def ProtoCountablyCoarselyBerkeley (δ : V) : Prop :=
  Ord δ ∧ ∀ α y, ClosedLimit α → δ ∈ α → y ∈ vRank α →
    ∃ Y, Y ∈ vRank α ∧ y ∈ Y ∧ (∃ f, Onto f (omega V) Y) ∧
      ∃ j c, Elementary (vRank α) j ∧ CriticalAt j c ∧ c ∈ δ ∧ app j Y = Y

theorem VGammaCoarselyBerkeley.to_protoVOmega {δ : V}
    (h : VGammaCoarselyBerkeley (omega V) δ) (h0δ : (∅ : V) ∈ δ) :
    ProtoVOmegaCoarselyBerkeley δ := by
  refine ⟨h.2.1, fun α y cα hδα hy => ?_⟩
  obtain ⟨Y, hYM, hyY, hsurj, j, c, ej, cp, _, hcδ, hfixY⟩ := h.2.2 α y ∅ cα hδα hy h0δ
  exact ⟨Y, hYM, hyY, hsurj, j, c, ej, cp, hcδ, hfixY⟩

theorem ProtoVOmegaCoarselyBerkeley.to_periodic {δ : V}
    (h : ProtoVOmegaCoarselyBerkeley δ) : ProtoVOmegaPeriodicCoarselyBerkeley δ := by
  refine ⟨h.1, fun α y cα hδα hy => ?_⟩
  obtain ⟨Y, hYM, hyY, hsurj, j, c, ej, cp, hcδ, hfixY⟩ := h.2 α y cα hδα hy
  refine ⟨Y, hYM, hyY, hsurj, j, c, ej, cp, hcδ,
    succ ∅, succ_mem_omega empty_mem_omega, self_mem_succ ∅, ?_⟩
  rw [iterElem_one_app hYM, hfixY]

private theorem onto_vRank_omega_of_onto_omega {f Y y : V}
    (hf : Onto f (omega V) Y) (hy : y ∈ Y) :
    ∃ g, Onto g (vRank (omega V)) Y := by
  let g := graph (vRank (omega V)) (fun w => ifSet (w ∈ omega V) (app f w) y)
  have dg : T₁ (fun w => ifSet (w ∈ omega V) (app f w) y) := by definable
  have hfun : IsFun g (vRank (omega V)) Y := by
    refine isFun_graph dg (fun w _ => ?_)
    by_cases hw : w ∈ omega V
    · rw [ifSet_pos hw]; exact hf.1.app hw
    · rw [ifSet_neg hw]; exact hy
  refine ⟨g, hfun, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hf.2 z hz
  have hwV : w ∈ vRank (omega V) := ord_mem_vRank ord_omega hw
  refine ⟨w, hwV, ?_⟩
  rw [app_graph dg hwV, ifSet_pos hw]

theorem ProtoCountablyCoarselyBerkeley.to_protoVOmega {δ : V}
    (h : ProtoCountablyCoarselyBerkeley δ) : ProtoVOmegaCoarselyBerkeley δ := by
  refine ⟨h.1, fun α y cα hδα hy => ?_⟩
  obtain ⟨Y, hYM, hyY, ⟨f, hf⟩, j, c, ej, cp, hcδ, hfixY⟩ := h.2 α y cα hδα hy
  exact ⟨Y, hYM, hyY, onto_vRank_omega_of_onto_omega hf hyY, j, c, ej, cp, hcδ, hfixY⟩

theorem ProtoVOmegaPeriodicCoarselyBerkeley.to_ordOmegaProto {δ : V}
    (hcb : ProtoVOmegaPeriodicCoarselyBerkeley δ) :
    OrdOmegaProtoRankBerkeley δ := by
  have oγ : Ord (omega V) := ord_omega
  have oδ : Ord δ := hcb.1
  refine ⟨oδ, fun ζ A oζ hδζ hAM _ hAot => ?_⟩
  obtain ⟨fA, hfA_fun, hfA_ord, hfA_mono, hfA_onto⟩ := hAot
  let topOrd := succ (bin ζ δ)
  have otop : Ord topOrd := (ord_bin oζ oδ).succ
  obtain ⟨α, cα, htopα, _⟩ := exists_closedLimit_above otop (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have hMα := trans_vRank cα.ord
  have hζα' : ζ ∈ α := cα.ord.subset_mem oζ htopα
    (fun u hu => mem_succ.mpr (.inl (mem_bin.mpr (.inl hu))))
  have hδα : δ ∈ α := cα.ord.mem_trans hζα' hδζ
  have hζMα : ζ ∈ vRank α := ord_mem_vRank cα.ord hζα'
  have hAMα : A ∈ vRank α := vRank_sub_of_mem cα.ord hζα' A hAM
  have hpairMα : op A ζ ∈ vRank α := cα.op_mem hAMα hζMα
  obtain ⟨Y, hYM, hpairY, ⟨f, hf_onto⟩, j, c, ej, cp, hcδ, n, hn, hpos, hfixY⟩ :=
    hcb.2 α (op A ζ) cα hδα hpairMα
  have hcα : c ∈ α := cα.ord.mem_trans hδα hcδ
  -- Pass to positive iterate `jn := iterElem (vRank α) j n`!
  let jn := iterElem (vRank α) j n
  have ejn : Elementary (vRank α) jn := ej.iterElem hn
  have cpn : CriticalAt jn c := cp.iterElem_pos cα ej hcα hn hpos
  have hωc : omega V ∈ c := ejn.omega_mem_crit cα cpn hcα
  -- 1. Slice `S_ζ`: all ordinal second coordinates of pairs in `Y` -> proves `app jn ζ = ζ`!
  let Sζ := sep (un (un Y)) (fun v => Ord v ∧ ∃ u, op u v ∈ Y)
  have hSζ_mem : ∀ v, v ∈ Sζ ↔ Ord v ∧ ∃ u, op u v ∈ Y := by
    intro v; unfold Sζ; rw [mem_sep (by definable)]
    constructor
    · exact And.right
    · rintro ⟨ov, u, huv⟩
      exact ⟨mem_un.mpr ⟨up u v, mem_un.mpr ⟨op u v, huv, mem_up.mpr (.inr rfl)⟩, mem_up.mpr (.inr rfl)⟩,
        ov, u, huv⟩
  have hSζM : Sζ ∈ vRank α := cα.sep_mem (by definable) (cα.un_mem (cα.un_mem hYM))
  have dSζ_mt : MT1 (vRank α) (fun y => sep (un (un y)) (fun v => Ord v ∧ ∃ u, op u v ∈ y)) := by
    intro Γ y dy
    refine MT.sep_mt cα (MT.un_mt cα (MT.un_mt cα dy))
      (MP.congr (.and (MP.Ord_mp cα .last)
          (MP.ex (p := fun (k : Γ.more.I) u => op u k.2 ∈ y k.1)
            (.mem (MT.op_mt cα .last MT.last.old) dy.old.old)))
        (fun k hk => and_congr_right fun _ =>
          ⟨fun ⟨u, _, hu⟩ => ⟨u, hu⟩,
           fun ⟨u, hu⟩ => ⟨u, (op_parts hMα (hMα _ (dy.old.inM hk) _ hu)).1, hu⟩⟩))
      (fun _ => by definable)
  have hfixSζ : app jn Sζ = Sζ := by
    have h1 := ejn.preserves_MT1 (f := fun y => sep (un (un y)) (fun v => Ord v ∧ ∃ u, op u v ∈ y)) dSζ_mt hYM
    rw [hfixY] at h1
    exact h1
  let Aζ := sep (vRank (omega V)) (fun w => ∃ u v, app f w = op u v ∧ Ord v)
  have hAζ_sub : Aζ ⊆ vRank (omega V) := fun _ h => ((mem_sep (by definable)).mp h).1
  let gζ := graph Aζ (fun w => desc (fun v => ∃ u, app f w = op u v))
  have dgζ : T₁ (fun w => desc (fun v => ∃ u, app f w = op u v)) := by definable
  have hgζ_onto : Onto gζ Aζ Sζ := by
    refine ⟨isFun_graph dgζ (fun w hw => ?_), fun v hv => ?_⟩
    · obtain ⟨_, u, v, heq, ov⟩ := (mem_sep (by definable)).mp hw
      have hdesc : desc (fun t => ∃ a, app f w = op a t) = v :=
        desc_eq (x := v) ⟨u, heq⟩ (fun t ⟨a, ht⟩ => (op_inj (ht.symm.trans heq)).2)
      rw [hdesc]
      have hwV : w ∈ vRank (omega V) := hAζ_sub w hw
      exact (hSζ_mem v).mpr ⟨ov, u, heq ▸ hf_onto.1.app hwV⟩
    · obtain ⟨ov, u, huv⟩ := (hSζ_mem v).mp hv
      obtain ⟨w, hwV, hfw⟩ := hf_onto.2 (op u v) huv
      have hwA : w ∈ Aζ := (mem_sep (by definable)).mpr ⟨hwV, u, v, hfw, ov⟩
      refine ⟨w, hwA, ?_⟩
      rw [app_graph dgζ hwA]
      exact desc_eq (x := v) ⟨u, hfw⟩ (fun t ⟨a, ht⟩ => (op_inj (ht.symm.trans hfw)).2)
  have hfixζ : app jn ζ = ζ :=
    ejn.fixes_ord_set_of_surj cα cpn hcα oγ hωc hSζM (fun v hv => ((hSζ_mem v).mp hv).1) hfixSζ
      hAζ_sub hgζ_onto ζ ((hSζ_mem ζ).mpr ⟨oζ, A, hpairY⟩)
  -- 2. Coordinate slice `S_k` for each `k ∈ ω`: proves `∀ k ∈ ω, app jn (app fA k) = app fA k`!
  let sliceFn : V → V → V := fun y k =>
    sep (un (un (un y))) (fun x =>
      Ord x ∧ ∃ u, ∃ v, op u v ∈ y ∧ (∀ z, z ∈ u → Ord z) ∧ x ∈ u ∧
        app (rank u (fun a b => a ∈ b)) x = k)
  have dslice_mt : MT2 (vRank α) sliceFn := by
    intro Γ y k dy dk
    have drk : MT1 (vRank α) (fun u => rank u (fun a b => a ∈ b)) := fun du =>
      MT.rank_mt cα du (.mem MT.last.old .last) (fun _ => by definable)
    refine MT.sep_mt cα (MT.un_mt cα (MT.un_mt cα (MT.un_mt cα dy)))
      (MP.congr
        (.and (MP.Ord_mp cα .last)
          (MP.ex (p := fun (m : Γ.more.I) u => ∃ v, v ∈ vRank α ∧ op u v ∈ y m.1 ∧
              (∀ z, z ∈ u → Ord z) ∧ m.2 ∈ u ∧ app (rank u (fun a b => a ∈ b)) m.2 = k m.1)
            (MP.ex (p := fun (m : Γ.more.more.I) v => op m.2 v ∈ y m.1.1 ∧
                (∀ z, z ∈ m.2 → Ord z) ∧ m.1.2 ∈ m.2 ∧ app (rank m.2 (fun a b => a ∈ b)) m.1.2 = k m.1.1)
              (.and (.mem (MT.op_mt cα MT.last.old .last) dy.old.old.old)
                (.and (MP.ball hMα MT.last.old (MP.Ord_mp cα .last))
                  (.and (.mem MT.last.old.old MT.last.old)
                    (.eq (MT.app_mt cα (drk MT.last.old) MT.last.old.old) dk.old.old.old)))))))
        (fun m hm => and_congr_right fun _ => by
          have hyM := dy.old.inM hm
          constructor
          · rintro ⟨u, _, v, _, h1, h2, h3, h4⟩; exact ⟨u, v, h1, h2, h3, h4⟩
          · rintro ⟨u, v, h1, h2, h3, h4⟩
            obtain ⟨huM, hvM⟩ := op_parts hMα (hMα _ hyM _ h1)
            exact ⟨u, huM, v, hvM, h1, h2, h3, h4⟩))
      (fun _ => by definable)
  have hfix_elA : ∀ k, k ∈ omega V → app jn (app fA k) = app fA k := by
    intro k hk
    let Sk := sliceFn Y k
    have hSk_mem : ∀ x, x ∈ Sk ↔ Ord x ∧ ∃ u v, op u v ∈ Y ∧ (∀ z, z ∈ u → Ord z) ∧
        x ∈ u ∧ app (rank u (fun a b => a ∈ b)) x = k := by
      intro x; unfold Sk sliceFn; rw [mem_sep (by definable)]
      constructor
      · exact And.right
      · rintro ⟨ox, u, v, huv, huo, hxu, hrk⟩
        have hu_un : u ∈ un (un Y) :=
          mem_un.mpr ⟨up u u, mem_un.mpr ⟨op u v, huv, mem_up.mpr (.inl rfl)⟩, mem_up.mpr (.inl rfl)⟩
        exact ⟨mem_un.mpr ⟨u, hu_un, hxu⟩, ox, u, v, huv, huo, hxu, hrk⟩
    have hSkM : Sk ∈ vRank α := cα.sep_mem (by definable) (cα.un_mem (cα.un_mem (cα.un_mem hYM)))
    have hfixSk : app jn Sk = Sk := by
      rw [ejn.preserves_MT2 dslice_mt hYM (hMα _ cα.omega_vRank _ hk), hfixY, ejn.fixes_omega cα k hk]
    let Ak := sep (vRank (omega V)) (fun w => ∃ u v, app f w = op u v ∧ (∀ z, z ∈ u → Ord z) ∧
      ∃ x, x ∈ u ∧ app (rank u (fun a b => a ∈ b)) x = k)
    have hAk_sub : Ak ⊆ vRank (omega V) := fun _ h => ((mem_sep (by definable)).mp h).1
    let gk := graph Ak (fun w => desc (fun x => ∃ u v, app f w = op u v ∧ x ∈ u ∧
      app (rank u (fun a b => a ∈ b)) x = k))
    have dgk : T₁ (fun w => desc (fun x => ∃ u v, app f w = op u v ∧ x ∈ u ∧
      app (rank u (fun a b => a ∈ b)) x = k)) := by definable
    have hrk_inj : ∀ (u : V), (∀ z, z ∈ u → Ord z) → ∀ x y, x ∈ u → y ∈ u →
        app (rank u (fun a b => a ∈ b)) x = app (rank u (fun a b => a ∈ b)) y → x = y := by
      intro u huo x y hxu hyu heq
      have wfu := mem_wfOn u
      have dmem : D₂ (fun a b : V => a ∈ b) := by definable
      rcases (huo x hxu).trichotomy (huo y hyu) with hlt | rfl | hgt
      · have h := wfu.rank_lt dmem hxu hyu hlt; rw [heq] at h; exact (mem_not_self _ h).elim
      · rfl
      · have h := wfu.rank_lt dmem hyu hxu hgt; rw [heq] at h; exact (mem_not_self _ h).elim
    have hgk_onto : Onto gk Ak Sk := by
      refine ⟨isFun_graph dgk (fun w hw => ?_), fun x hx => ?_⟩
      · obtain ⟨hwV, u, v, heq, huo, x, hxu, hrkx⟩ := (mem_sep (by definable)).mp hw
        have hdesc : desc (fun t => ∃ u' v', app f w = op u' v' ∧ t ∈ u' ∧
            app (rank u' (fun a b => a ∈ b)) t = k) = x := by
          apply desc_eq (x := x) ⟨u, v, heq, hxu, hrkx⟩
          rintro t ⟨u', v', heq', htu', hrkt⟩
          obtain ⟨rfl, _⟩ := op_inj (heq'.symm.trans heq)
          exact hrk_inj u' huo t x htu' hxu (hrkt.trans hrkx.symm)
        rw [hdesc]
        exact (hSk_mem x).mpr ⟨huo x hxu, u, v, heq ▸ hf_onto.1.app hwV, huo, hxu, hrkx⟩
      · obtain ⟨_, u, v, huv, huo, hxu, hrkx⟩ := (hSk_mem x).mp hx
        obtain ⟨w, hwV, hfw⟩ := hf_onto.2 (op u v) huv
        have hwA : w ∈ Ak := (mem_sep (by definable)).mpr ⟨hwV, u, v, hfw, huo, x, hxu, hrkx⟩
        refine ⟨w, hwA, ?_⟩
        rw [app_graph dgk hwA]
        apply desc_eq (x := x) ⟨u, v, hfw, hxu, hrkx⟩
        rintro t ⟨u', v', heq', htu', hrkt⟩
        obtain ⟨rfl, _⟩ := op_inj (heq'.symm.trans hfw)
        exact hrk_inj u' huo t x htu' hxu (hrkt.trans hrkx.symm)
    have hfk_in_Sk : app fA k ∈ Sk := by
      refine (hSk_mem _).mpr ⟨hfA_ord k hk, A, ζ, hpairY, fun z hz => ?_, hfA_fun.app hk,
        rank_mem_orderTypeOmega hfA_fun hfA_ord hfA_mono hfA_onto k hk⟩
      obtain ⟨m, hm, rfl⟩ := hfA_onto z hz
      exact hfA_ord m hm
    exact ejn.fixes_ord_set_of_surj cα cpn hcα oγ hωc hSkM (fun x hx => ((hSk_mem x).mp hx).1) hfixSk
      hAk_sub hgk_onto (app fA k) hfk_in_Sk
  -- 3. Deduce `app jn A = A` and restrict `jn` to `vRank ζ`!
  have hfA_M : fA ∈ vRank α :=
    hMα _ (cα.funcs_mem cα.omega_vRank hAMα) _ (mem_funcs.mpr hfA_fun)
  have hjfA_onto : Onto (app jn fA) (omega V) (app jn A) := by
    have h1 := (ejn.preserves_MP3 (MP.Onto_mp cα) hfA_M cα.omega_vRank hAMα).mp ⟨hfA_fun, hfA_onto⟩
    rwa [ejn.preserves_MT0 (MT.omega_mt cα)] at h1
  have hjfA_val : ∀ k, k ∈ omega V → app (app jn fA) k = app fA k := fun k hk => by
    rw [← ejn.fixes_omega cα k hk, ← ejn.preserves_MT2 (MT.app_mt cα) hfA_M (hMα _ cα.omega_vRank _ hk),
      ejn.fixes_omega cα k hk, hfix_elA k hk]
  have hfixA : app jn A = A := by
    apply ext; intro y
    constructor
    · intro hy
      obtain ⟨k, hk, rfl⟩ := hjfA_onto.2 y hy
      rw [hjfA_val k hk]; exact hfA_fun.app hk
    · intro hy
      obtain ⟨k, hk, rfl⟩ := hfA_onto y hy
      rw [← hjfA_val k hk]; exact hjfA_onto.1.app hk
  have hVζM : vRank ζ ∈ vRank α := vRank_mem_vRank cα oζ hζα'
  have hfixVζ : app jn (vRank ζ) = vRank ζ := by
    rw [ejn.vRank_map cα oζ hζα', hfixζ]
  let j' := graph (vRank ζ) (app jn)
  have dj : T₁ (app jn) := by definable
  have ej' : Elementary (vRank ζ) j' :=
    ejn.restrict hMα (trans_vRank oζ) hVζM hfixVζ
  have hcζ : c ∈ ζ := oζ.mem_trans hδζ hcδ
  have hcVζ : c ∈ vRank ζ := ord_mem_vRank oζ hcζ
  have cp' : CriticalAt j' c := by
    refine ⟨cpn.1, ?_, ?_⟩
    · rw [app_graph dj hcVζ]; exact cpn.2.1
    · intro x hx
      rw [app_graph dj (ord_mem_vRank oζ (oζ.mem_trans hcζ hx))]
      exact cpn.2.2 x hx
  have hfixA' : app j' A = A := (app_graph dj hAM).trans hfixA
  exact ⟨j', c, ej', cp', hcδ, hfixA'⟩

theorem no_protoVOmegaPeriodicCoarselyBerkeley {δ : V}
    (hcb : ProtoVOmegaPeriodicCoarselyBerkeley δ) : False :=
  no_ord_omega_proto_rBC δ hcb.to_ordOmegaProto

theorem no_protoVOmegaCoarselyBerkeley {δ : V}
    (hcb : ProtoVOmegaCoarselyBerkeley δ) : False :=
  no_protoVOmegaPeriodicCoarselyBerkeley hcb.to_periodic

theorem no_protoCountablyCoarselyBerkeley {δ : V}
    (hcb : ProtoCountablyCoarselyBerkeley δ) : False :=
  no_protoVOmegaCoarselyBerkeley hcb.to_protoVOmega

/-! ## Section 3: First-Order `[ZF V]` Survival Wall Theorems Sealing Axis A -/

/-- **Survival Wall 1 (Forward-Orbit Cover):** For any `ClosedLimit α`, any
`Elementary (vRank α) j`, any ordinal `β ∈ α` with `app j β = β`, and any `y ∈ vRank β`,
the forward orbit `Y_plus := {j^n(y) | n ∈ ω}` lies in `vRank α`, contains `y`, is a
surjective image of both `ω` and `V_ω`, and satisfies `app j Y_plus ⊆ Y_plus` (in fact
every `z ∈ Y_plus` satisfies `app j z ∈ Y_plus`). -/
theorem forwardOrbitCover_survives_in_fixed_subrank {α j β y : V}
    (cα : ClosedLimit α) (e : Elementary (vRank α) j)
    (oβ : Ord β) (hβα : β ∈ α) (hfixβ : app j β = β) (hy : y ∈ vRank β) :
    let Yplus := repl (omega V) (fun n => app (iterElem (vRank α) j n) y)
    Yplus ∈ vRank α ∧ y ∈ Yplus ∧
      (∃ f, Onto f (omega V) Yplus) ∧
      (∃ g, Onto g (vRank (omega V)) Yplus) ∧
      (∀ z, z ∈ Yplus → app j z ∈ Yplus) ∧
      app j Yplus ⊆ Yplus := by
  intro Yplus
  have hMα := trans_vRank cα.ord
  have hVβM : vRank β ∈ vRank α := vRank_mem_vRank cα oβ hβα
  have hfixVβ : app j (vRank β) = vRank β := by
    rw [e.vRank_map cα oβ hβα, hfixβ]
  have hj_maps_Vβ : ∀ z, z ∈ vRank β → app j z ∈ vRank β := fun z hz => by
    rw [← hfixVβ]; exact (e.mem_iff (hMα _ hVβM _ hz) hVβM).mp hz
  have hd_orb : T₁ (fun n => app (iterElem (vRank α) j n) y) := by definable
  have horb_in_Vβ : ∀ n, n ∈ omega V → app (iterElem (vRank α) j n) y ∈ vRank β := by
    refine omega_induction (fun n => app (iterElem (vRank α) j n) y ∈ vRank β) (by definable) ?_ ?_
    · rw [iterElem_zero, idMap_app (hMα _ hVβM _ hy)]; exact hy
    · intro k hk ih
      rw [iterElem_succ hk, compMap_app (hMα _ hVβM _ hy)]
      exact hj_maps_Vβ _ ih
  have hY_sub_Vβ : Yplus ⊆ vRank β := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := (mem_repl hd_orb).mp hz
    exact horb_in_Vβ n hn
  have hYM : Yplus ∈ vRank α := cα.sub_mem hVβM hY_sub_Vβ
  have hyY : y ∈ Yplus := by
    refine (mem_repl hd_orb).mpr ⟨∅, empty_mem_omega, ?_⟩
    rw [iterElem_zero, idMap_app (hMα _ hVβM _ hy)]
  let f := graph (omega V) (fun n => app (iterElem (vRank α) j n) y)
  have hf_onto : Onto f (omega V) Yplus := by
    refine ⟨isFun_graph hd_orb (fun n hn => (mem_repl hd_orb).mpr ⟨n, hn, rfl⟩), fun z hz => ?_⟩
    obtain ⟨n, hn, rfl⟩ := (mem_repl hd_orb).mp hz
    exact ⟨n, hn, app_graph hd_orb hn⟩
  have hg_onto : ∃ g, Onto g (vRank (omega V)) Yplus :=
    onto_vRank_omega_of_onto_omega hf_onto hyY
  have hfwd : ∀ z, z ∈ Yplus → app j z ∈ Yplus := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := (mem_repl hd_orb).mp hz
    refine (mem_repl hd_orb).mpr ⟨succ n, succ_mem_omega hn, ?_⟩
    rw [iterElem_succ hn, compMap_app (hMα _ hVβM _ hy)]
  have hjY_sub : app j Yplus ⊆ Yplus := by
    have hfM : f ∈ vRank α :=
      hMα _ (cα.funcs_mem cα.omega_vRank hYM) _ (mem_funcs.mpr hf_onto.1)
    have hjf_onto : Onto (app j f) (omega V) (app j Yplus) := by
      have h1 := (e.preserves_MP3 (MP.Onto_mp cα) hfM cα.omega_vRank hYM).mp hf_onto
      rwa [e.preserves_MT0 (MT.omega_mt cα)] at h1
    intro z hz
    obtain ⟨n, hn, rfl⟩ := hjf_onto.2 z hz
    have hval : app (app j f) n = app j (app f n) := by
      rw [← e.fixes_omega cα n hn, ← e.preserves_MT2 (MT.app_mt cα) hfM (hMα _ cα.omega_vRank _ hn),
        e.fixes_omega cα n hn]
    rw [hval]
    exact hfwd (app f n) (hf_onto.1.app hn)
  exact ⟨hYM, hyY, ⟨f, hf_onto⟩, hg_onto, hfwd, hjY_sub⟩

/-- **Survival Wall 2 (Finite Ordinal Sets under Cofinal Critical Points):**
For any nonzero limit ordinal `δ` with cofinal rank-Berkeley critical points,
every finite set of ordinals `F ⊆ δ` admits a rank-elementary `j : V_α ≺ V_α`
with `crit(j) < δ` fixing `F` pointwise AND setwise (`app j F = F`). -/
theorem finiteOrdSet_bcp_survives_under_cofinal_crit {δ α F K f : V}
    (oδ : Ord δ) (hδ0 : (∅ : V) ∈ δ) (hδlim : ∀ u, u ∈ δ → succ u ∈ δ)
    (hcof : ∀ α' η, ClosedLimit α' → δ ∈ α' → η ∈ δ →
      ∃ j c, Elementary (vRank α') j ∧ CriticalAt j c ∧ η ∈ c ∧ c ∈ δ)
    (cα : ClosedLimit α) (hδα : δ ∈ α)
    (hFord : ∀ x, x ∈ F → Ord x ∧ x ∈ δ)
    (hK : K ∈ omega V) (hf : Onto f K F) :
    ∃ j c, Elementary (vRank α) j ∧ CriticalAt j c ∧ c ∈ δ ∧
      (∀ x, x ∈ F → app j x = x) ∧ app j F = F := by
  have hMα := trans_vRank cα.ord
  have hbound : ∃ η, η ∈ δ ∧ ∀ x, x ∈ F → x ∈ η := by
    have h1 : ∀ i, i ∈ K → Ord (app f i) ∧ app f i ∈ δ := fun i hi => hFord _ (hf.1.app hi)
    -- Use `succ` of each element in the bound so `app f k ∈ η'` holds strictly
    have hstep : ∀ m, m ∈ omega V → ∀ g, (∀ i, i ∈ m → Ord (app g i) ∧ app g i ∈ δ) →
        ∃ η, η ∈ δ ∧ ∀ i, i ∈ m → app g i ∈ η := by
      intro m hm
      refine omega_induction
        (fun t => ∀ g, (∀ i, i ∈ t → Ord (app g i) ∧ app g i ∈ δ) →
          ∃ η, η ∈ δ ∧ ∀ i, i ∈ t → app g i ∈ η)
        (by definable) ?_ ?_ m hm
      · intro _ _; exact ⟨∅, hδ0, fun i hi => (not_mem_empty i hi).elim⟩
      · intro k hk ih g hg
        obtain ⟨η, hηδ, hη⟩ := ih g (fun i hi => hg i (mem_succ.mpr (.inl hi)))
        obtain ⟨ogk, hgkδ⟩ := hg k (self_mem_succ k)
        have oη : Ord η := oδ.mem hηδ
        rcases oη.trichotomy ogk.succ with hlt | heq | hgt
        · refine ⟨succ (app g k), hδlim _ hgkδ, fun i hi => ?_⟩
          rcases mem_succ.mp hi with hi' | rfl
          · exact ogk.succ.mem_trans hlt (hη i hi')
          · exact self_mem_succ _
        · refine ⟨η, hηδ, fun i hi => ?_⟩
          rcases mem_succ.mp hi with hi' | rfl
          · exact hη i hi'
          · rw [heq]; exact self_mem_succ _
        · refine ⟨η, hηδ, fun i hi => ?_⟩
          rcases mem_succ.mp hi with hi' | rfl
          · exact hη i hi'
          · exact oη.mem_trans hgt (self_mem_succ _)
    obtain ⟨η, hηδ, hη⟩ := hstep K hK f h1
    refine ⟨η, hηδ, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := hf.2 x hx
    exact hη i hi
  obtain ⟨η, hηδ, hηF⟩ := hbound
  obtain ⟨j, c, ej, cp, hηc, hcδ⟩ := hcof α η cα hδα hηδ
  have hfix_pt : ∀ x, x ∈ F → app j x = x := fun x hx =>
    cp.2.2 x (cp.1.mem_trans hηc (hηF x hx))
  have hF_sub_δ : F ⊆ δ := fun x hx => (hFord x hx).2
  have hFM : F ∈ vRank α := cα.sub_mem (ord_mem_vRank cα.ord hδα) hF_sub_δ
  have hKM : K ∈ vRank α := hMα _ cα.omega_vRank _ hK
  have hfM : f ∈ vRank α := hMα _ (cα.funcs_mem hKM hFM) _ (mem_funcs.mpr hf.1)
  have hfixK : app j K = K := ej.fixes_omega cα K hK
  have hjf_onto : Onto (app j f) K (app j F) := by
    have h1 := (ej.preserves_MP3 (MP.Onto_mp cα) hfM hKM hFM).mp hf
    rwa [hfixK] at h1
  have hfixF : app j F = F := by
    apply ext; intro y
    constructor
    · intro hy
      obtain ⟨i, hiK, rfl⟩ := hjf_onto.2 y hy
      have hiω : i ∈ omega V := ord_omega.mem_trans hK hiK
      have hval : app (app j f) i = app j (app f i) := by
        rw [← ej.fixes_omega cα i hiω, ← ej.preserves_MT2 (MT.app_mt cα) hfM (hMα _ hKM _ hiK),
          ej.fixes_omega cα i hiω]
      rw [hval, hfix_pt (app f i) (hf.1.app hiK)]
      exact hf.1.app hiK
    · intro hy
      have hyM : y ∈ vRank α := hMα _ hFM _ hy
      have h1 : app j y ∈ app j F := (ej.mem_iff hyM hFM).mp hy
      rwa [hfix_pt y hy] at h1
  exact ⟨j, c, ej, cp, hcδ, hfix_pt, hfixF⟩

end

/-! ## `ModelsZFAxioms` Lifts -/

theorem ModelsZFAxioms.no_protoVOmegaPeriodicCoarselyBerkeley {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ : V, ¬ ProtoVOmegaPeriodicCoarselyBerkeley δ := by
  letI := m.modelsZF.interface
  intro δ hcb
  exact Bk.no_protoVOmegaPeriodicCoarselyBerkeley hcb

theorem ModelsZFAxioms.no_protoVOmegaCoarselyBerkeley {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ : V, ¬ ProtoVOmegaCoarselyBerkeley δ := by
  letI := m.modelsZF.interface
  intro δ hcb
  exact Bk.no_protoVOmegaCoarselyBerkeley hcb

theorem ModelsZFAxioms.no_protoCountablyCoarselyBerkeley {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ : V, ¬ ProtoCountablyCoarselyBerkeley δ := by
  letI := m.modelsZF.interface
  intro δ hcb
  exact Bk.no_protoCountablyCoarselyBerkeley hcb

theorem ModelsZFAxioms.forwardOrbitCover_survives_in_fixed_subrank {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ α j β y : V, ClosedLimit α → Elementary (vRank α) j →
      Ord β → β ∈ α → app j β = β → y ∈ vRank β →
      let Yplus := repl (omega V) (fun n => app (iterElem (vRank α) j n) y)
      Yplus ∈ vRank α ∧ y ∈ Yplus ∧
        (∃ f, Onto f (omega V) Yplus) ∧
        (∃ g, Onto g (vRank (omega V)) Yplus) ∧
        (∀ z, z ∈ Yplus → app j z ∈ Yplus) ∧
        app j Yplus ⊆ Yplus := by
  letI := m.modelsZF.interface
  intro α j β y cα e oβ hβα hfixβ hy
  exact Bk.forwardOrbitCover_survives_in_fixed_subrank cα e oβ hβα hfixβ hy

theorem ModelsZFAxioms.finiteOrdSet_bcp_survives_under_cofinal_crit {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ α F K f : V, Ord δ → (∅ : V) ∈ δ → (∀ u, u ∈ δ → succ u ∈ δ) →
      (∀ α' η, ClosedLimit α' → δ ∈ α' → η ∈ δ →
        ∃ j c, Elementary (vRank α') j ∧ CriticalAt j c ∧ η ∈ c ∧ c ∈ δ) →
      ClosedLimit α → δ ∈ α →
      (∀ x, x ∈ F → Ord x ∧ x ∈ δ) →
      K ∈ omega V → Onto f K F →
      ∃ j c, Elementary (vRank α) j ∧ CriticalAt j c ∧ c ∈ δ ∧
        (∀ x, x ∈ F → app j x = x) ∧ app j F = F := by
  letI := m.modelsZF.interface
  intro δ α F K f oδ hδ0 hδlim hcof cα hδα hFord hK hf
  exact Bk.finiteOrdSet_bcp_survives_under_cofinal_crit oδ hδ0 hδlim hcof cα hδα hFord hK hf

end Bk

#print axioms Bk.Elementary.omega_mem_crit
#print axioms Bk.Elementary.thetaV_omega_mem_crit
#print axioms Bk.CriticalAt.iterElem_pos
#print axioms Bk.no_protoVOmegaPeriodicCoarselyBerkeley
#print axioms Bk.no_protoVOmegaCoarselyBerkeley
#print axioms Bk.no_protoCountablyCoarselyBerkeley
#print axioms Bk.forwardOrbitCover_survives_in_fixed_subrank
#print axioms Bk.finiteOrdSet_bcp_survives_under_cofinal_crit
#print axioms Bk.ModelsZFAxioms.no_protoVOmegaPeriodicCoarselyBerkeley
#print axioms Bk.ModelsZFAxioms.no_protoVOmegaCoarselyBerkeley
#print axioms Bk.ModelsZFAxioms.no_protoCountablyCoarselyBerkeley
#print axioms Bk.ModelsZFAxioms.forwardOrbitCover_survives_in_fixed_subrank
#print axioms Bk.ModelsZFAxioms.finiteOrdSet_bcp_survives_under_cofinal_crit
