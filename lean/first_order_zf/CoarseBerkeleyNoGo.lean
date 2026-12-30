import OrdOmegaProtoBerkeley

/-!
# First-Order ZF Formalization of Lemma 4B-0 and Theorem 4B-1A

Built directly on top of `OrdOmegaR4_1.lean` (zero additional axioms, zero `sorry`):

1. **Lemma 4B-0** (`Elementary.crit_gt_surj_ord` & `Elementary.crit_gt_theta` &
   `ModelsZFAxioms.crit_gt_theta`):
   For any `ClosedLimit ζ`, any elementary `j : V_ζ ≺ V_ζ` with `crit(j) = κ < ζ`,
   and any ordinal `γ < κ`, we have `Θ(V_γ) < κ` — every ordinal `β` admitting a
   surjection from a subset of `V_γ` satisfies `β < κ`, and in fact `thetaV γ < κ`.

2. **Theorem 4B-1A** (`no_vgamma_coarse_berkeley_above_gamma` &
   `ModelsZFAxioms.no_vgamma_coarse_berkeley_above_gamma`):
   Pure first-order `ZF` refutes EVERY ordinal `δ > γ` being `V_γ`-coarsely Berkeley
   (sharpening Auditor Theorem B-1 from `δ > Θ(V_γ)` all the way down to `δ > γ`),
   by reducing `VGammaCoarselyBerkeley γ δ ∧ γ ∈ δ` directly to
   `OrdOmegaProtoRankBerkeley δ` and invoking Theorem R4-1 (`no_ord_omega_proto_rBC`).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Internal preservation of `vRank` and pointwise fixation of `V_{crit(j)}` -/

section VRankMT
variable {ζ : V} (cζ : ClosedLimit ζ)
include cζ

theorem MT.vRankStep_mt {Γ : Ctx V} {x g : Γ.I → V}
    (dx : MT (vRank ζ) Γ x) (dg : MT (vRank ζ) Γ g) :
    MT (vRank ζ) Γ (fun i => vRankStep (x i) (g i)) := by
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ.more (fun j =>
      ∀ z, z ∈ vRank ζ → (z ∈ j.2 ↔ ∃ y, y ∈ x j.1 ∧ z ⊆ app (g j.1) y)) :=
    MP.all (p := fun (j : Γ.more.I) z => z ∈ j.2 ↔ ∃ y, y ∈ x j.1 ∧ z ⊆ app (g j.1) y)
      (.iff (.mem .last MT.last.old)
        (MP.bex hM dx.old.old (MT.sub hM MT.last.old (MT.app_mt cζ dg.old.old.old .last))))
  refine MT.unique (p := fun i w =>
      ∀ z, z ∈ vRank ζ → (z ∈ w ↔ ∃ y, y ∈ x i ∧ z ⊆ app (g i) y)) dP ?_
  intro i hi
  have hgM := dg.inM hi
  have drep : T₁ (fun (y : V) => pow (app (g i) y)) := by definable
  have hvalM : vRankStep (x i) (g i) ∈ vRank ζ := by
    let B := pow (un (un (un (g i))))
    have hBM : B ∈ vRank ζ := cζ.pow_mem (cζ.un_mem (cζ.un_mem (cζ.un_mem hgM)))
    have hsub : vRankStep (x i) (g i) ⊆ B := by
      intro z hz
      obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
      obtain ⟨y, _, rfl⟩ := (mem_repl drep).mp hu
      have hzsub : z ⊆ app (g i) y := mem_pow.mp hzu
      apply mem_pow.mpr
      intro w hw
      have hwy : w ∈ app (g i) y := hzsub w hw
      by_cases hex : ∃ v, ∀ t, op y t ∈ g i ↔ t = v
      · have hveq : app (g i) y = Classical.choose hex := by unfold app desc; rw [dif_pos hex]
        have hop : op y (app (g i) y) ∈ g i := by
          rw [hveq]; exact (Classical.choose_spec hex _).mpr rfl
        have hmem : app (g i) y ∈ un (un (g i)) :=
          mem_un.mpr ⟨up y (app (g i) y), mem_un.mpr ⟨op y (app (g i) y), hop, mem_up.mpr (.inr rfl)⟩,
            mem_up.mpr (.inr rfl)⟩
        exact mem_un.mpr ⟨app (g i) y, hmem, hwy⟩
      · have h0 : app (g i) y = ∅ := by unfold app desc; rw [dif_neg hex]
        rw [h0] at hwy
        exact (not_mem_empty w hwy).elim
    exact cζ.sub_mem hBM hsub
  have hspec : ∀ z, z ∈ vRankStep (x i) (g i) ↔ ∃ y, y ∈ x i ∧ z ⊆ app (g i) y := by
    intro z; unfold vRankStep; rw [mem_un]
    constructor
    · rintro ⟨u, hu, hzu⟩
      obtain ⟨y, hy, rfl⟩ := (mem_repl drep).mp hu
      exact ⟨y, hy, mem_pow.mp hzu⟩
    · rintro ⟨y, hy, hzsub⟩
      exact ⟨pow (app (g i) y), (mem_repl drep).mpr ⟨y, hy, rfl⟩, mem_pow.mpr hzsub⟩
  refine ⟨hvalM, fun w hwM => ?_⟩
  constructor
  · intro hw
    apply ext; intro z
    constructor
    · intro hz; exact (hspec z).mpr ((hw z (hM _ hwM _ hz)).mp hz)
    · intro hz; exact (hw z (hM _ hvalM _ hz)).mpr ((hspec z).mp hz)
  · rintro rfl; exact fun z _ => hspec z

theorem vRank_mem_vRank {α : V} (_oα : Ord α) (hα : α ∈ ζ) : vRank α ∈ vRank ζ :=
  (mem_vRank_iff cζ.ord).mpr ⟨α, hα, fun _ u => u⟩

theorem vRankRec_mem_vRank {α : V} (oα : Ord α) (hα : α ∈ ζ) :
    recGraph (succ α) (fun u v => u ∈ v) vRankStep ∈ vRank ζ := by
  have d := @defRecVal V _ (fun u v => u ∈ v) vRankStep (succ α) (by definable) defVRankStep
  have hfun : IsFun (recGraph (succ α) (fun u v => u ∈ v) vRankStep) (succ α) (vRank (succ α)) := by
    refine ⟨?_, fun y hy => ?_⟩
    · apply ext; intro z; unfold recGraph
      rw [mem_graph d, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph d hx]
    · have hy_eq : app (recGraph (succ α) (fun u v => u ∈ v) vRankStep) y = vRank y := by
        unfold vRank
        exact vRank_rec_agree oα.succ (oα.succ.mem hy).succ hy (self_mem_succ y)
      rw [hy_eq]
      exact (mem_vRank_iff oα.succ).mpr ⟨y, hy, fun _ u => u⟩
  exact trans_vRank cζ.ord _
    (cζ.funcs_mem (cζ.succ_mem (ord_mem_vRank cζ.ord hα))
      (vRank_mem_vRank cζ oα.succ (cζ.limit α hα))) _
    (mem_funcs.mpr hfun)

def vRankRecG (α : V) : V :=
  ifSet (Ord α) (recGraph (succ α) (fun u v => u ∈ v) vRankStep) ∅

theorem MT.vRankRecG_mt : MT1 (vRank ζ) (vRankRecG (V := V)) := by
  intro Γ α dα
  have dP : MP (vRank ζ) Γ.more (fun j =>
      (Ord (α j.1) ∧ IsRecGraph (vRank ζ) (succ (α j.1)) vRankStep j.2) ∨
      (¬ Ord (α j.1) ∧ j.2 = ∅)) :=
    .or (.and (MP.Ord_mp cζ dα.old)
          (MT.isRecGraph_mp cζ (MT.succ_mt cζ dα.old) .last
            (MT.vRankStep_mt cζ .last MT.last.old)))
      (.and (.neg (MP.Ord_mp cζ dα.old)) (.eq .last (MT.empty_mt cζ)))
  refine MT.unique (p := fun i g =>
      (Ord (α i) ∧ IsRecGraph (vRank ζ) (succ (α i)) vRankStep g) ∨
      (¬ Ord (α i) ∧ g = ∅)) dP ?_
  intro i hi
  have hαM := dα.inM hi
  by_cases oα : Ord (α i)
  · unfold vRankRecG; rw [ifSet_pos oα]
    have hαζ := (cζ.ord_mem_iff oα).mp hαM
    have hrecM := vRankRec_mem_vRank cζ oα hαζ
    refine ⟨hrecM, fun g hgM => ?_⟩
    constructor
    · rintro (⟨_, hrg⟩ | ⟨hno, _⟩)
      · exact (isRecGraph_iff_eq cζ (by definable) defVRankStep (mem_wfOn (succ (α i)))
          (vRankStep_local oα.succ) hrecM hgM).mp hrg
      · exact (hno oα).elim
    · rintro rfl
      exact .inl ⟨oα, (isRecGraph_iff_eq cζ (by definable) defVRankStep (mem_wfOn (succ (α i)))
        (vRankStep_local oα.succ) hrecM hrecM).mpr rfl⟩
  · unfold vRankRecG; rw [ifSet_neg oα]
    refine ⟨cζ.empty_mem, fun g _ => ?_⟩
    constructor
    · rintro (⟨ho, _⟩ | ⟨_, rfl⟩)
      · exact (oα ho).elim
      · rfl
    · rintro rfl; exact .inr ⟨oα, rfl⟩

def vRankG (α : V) : V := app (vRankRecG α) α

omit cζ in
theorem vRankG_of_ord {α : V} (oα : Ord α) : vRankG α = vRank α := by
  unfold vRankG vRankRecG vRank; rw [ifSet_pos oα]

theorem MT.vRankG_mt : MT1 (vRank ζ) (vRankG (V := V)) := fun dα =>
  MT.app_mt cζ (MT.vRankRecG_mt cζ dα) dα

theorem Elementary.vRank_map {j α : V} (e : Elementary (vRank ζ) j)
    (oα : Ord α) (hα : α ∈ ζ) : app j (vRank α) = vRank (app j α) := by
  have hαM := ord_mem_vRank cζ.ord hα
  have ojα : Ord (app j α) := (e.preserves_MP1 (MP.Ord_mp cζ) hαM).mp oα
  rw [← vRankG_of_ord oα, ← vRankG_of_ord ojα]
  exact e.preserves_MT1 (MT.vRankG_mt cζ) hαM

theorem Elementary.crit_limit {j κ : V} (e : Elementary (vRank ζ) j)
    (cp : CriticalAt j κ) (hκ : κ ∈ ζ) :
    ∀ γ, γ ∈ κ → succ γ ∈ κ := by
  intro γ hγ
  have oγ := cp.1.mem hγ
  have hγζ := cζ.ord.mem_trans hκ hγ
  have hsγ_le : succ γ ⊆ κ := fun u hu => by
    rcases mem_succ.mp hu with h | rfl
    · exact cp.1.mem_trans hγ h
    · exact hγ
  rcases (oγ.succ.subset_iff cp.1).mp hsγ_le with hlt | heq
  · exact hlt
  · exfalso
    have hfix : app j (succ γ) = succ γ := by
      rw [e.preserves_MT1 (MT.succ_mt cζ) (ord_mem_vRank cζ.ord hγζ), cp.2.2 γ hγ]
    rw [heq] at hfix
    exact cp.2.1 hfix

theorem Elementary.fixes_vRank_below_crit {j κ : V} (e : Elementary (vRank ζ) j)
    (cp : CriticalAt j κ) (hκ : κ ∈ ζ) :
    ∀ x, x ∈ vRank κ → app j x = x := by
  have hM := trans_vRank cζ.ord
  have hby_ord : ∀ β, β ∈ κ → ∀ x, x ∈ vRank β → app j x = x := by
    refine cp.1.induction (fun β => ∀ x, x ∈ vRank β → app j x = x) (by definable) ?_
    intro β hβ ih x hx
    have oβ := cp.1.mem hβ
    obtain ⟨η, hηβ, hxsub⟩ := (mem_vRank_iff oβ).mp hx
    have hηκ := cp.1.mem_trans hβ hηβ
    have hηζ := cζ.ord.mem_trans hκ hηκ
    have hVηM : vRank η ∈ vRank ζ := vRank_mem_vRank cζ (cp.1.mem hηκ) hηζ
    have hfixVη : app j (vRank η) = vRank η := by
      rw [e.vRank_map cζ (cp.1.mem hηκ) hηζ, cp.2.2 η hηκ]
    have hxM : x ∈ vRank ζ := vRank_sub_of_mem cζ.ord (cζ.ord.mem_trans hκ hβ) x hx
    have hjxsub : app j x ⊆ vRank η := by
      rw [← hfixVη]
      exact (e.sub_iff hM hxM hVηM).mp hxsub
    apply ext; intro u
    constructor
    · intro hu
      have huη : u ∈ vRank η := hjxsub u hu
      have hfixu : app j u = u := ih η hηβ u huη
      have huM : u ∈ vRank ζ := hM _ hVηM u huη
      exact (e.mem_iff huM hxM).mpr (hfixu.symm ▸ hu)
    · intro hu
      have huη : u ∈ vRank η := hxsub u hu
      have hfixu : app j u = u := ih η hηβ u huη
      have huM : u ∈ vRank ζ := hM _ hVηM u huη
      have h1 := (e.mem_iff huM hxM).mp hu
      rwa [hfixu] at h1
  intro x hx
  obtain ⟨β, hβκ, hxsub⟩ := (mem_vRank_iff cp.1).mp hx
  have hsβκ : succ β ∈ κ := e.crit_limit cζ cp hκ β hβκ
  have hx' : x ∈ vRank (succ β) := (mem_vRank_iff (cp.1.mem hβκ).succ).mpr ⟨β, self_mem_succ β, hxsub⟩
  exact hby_ord (succ β) hsβκ x hx'

/-! ## 2. Lemma 4B-0: `∀ γ < crit(j), Θ(V_γ) < crit(j)` in pure ZF -/

/-- The exact Lindenbaum–Hartogs ordinal `Θ(V_γ)`: the set of all ordinals admitting
a surjection from a subset of `V_γ`. -/
def thetaV (γ : V) : V :=
  sep (succ (Height.bound (vRank γ))) (fun β => Ord β ∧ ∃ A, A ⊆ vRank γ ∧ ∃ f, Onto f A β)

omit cζ in
theorem mem_thetaV {γ β : V} :
    β ∈ thetaV γ ↔ Ord β ∧ ∃ A, A ⊆ vRank γ ∧ ∃ f, Onto f A β := by
  unfold thetaV
  rw [mem_sep (by definable)]
  constructor
  · exact And.right
  · rintro ⟨oβ, A, hA, f, hf⟩
    have hsub := Height.onto_bound hA oβ hf
    refine ⟨?_, oβ, A, hA, f, hf⟩
    rcases (oβ.subset_iff (Height.ord_bound (vRank γ))).mp hsub with hlt | rfl
    · exact mem_succ.mpr (.inl hlt)
    · exact self_mem_succ _

omit cζ in
theorem ord_thetaV (γ : V) : Ord (thetaV γ) := by
  constructor
  · intro β hβ η hη
    obtain ⟨oβ, A, hA, f, hf⟩ := mem_thetaV.mp hβ
    have oη := oβ.mem hη
    let A' := sep A (fun u => app f u ∈ η)
    have hA'_sub_A : A' ⊆ A := fun _ hu => ((mem_sep (by definable)).mp hu).1
    have hA'_sub : A' ⊆ vRank γ := fun u hu => hA u (hA'_sub_A u hu)
    let f' := graph A' (app f)
    have df' : T₁ (app f) := by definable
    have hf'_fun : IsFun f' A' η :=
      isFun_graph df' (fun u hu => ((mem_sep (by definable)).mp hu).2)
    have hf'_onto : Onto f' A' η := by
      refine ⟨hf'_fun, fun y hy => ?_⟩
      obtain ⟨u, huA, rfl⟩ := hf.2 y (oβ.mem_trans hη hy)
      have huA' : u ∈ A' := (mem_sep (by definable)).mpr ⟨huA, hy⟩
      exact ⟨u, huA', app_graph df' huA'⟩
    exact mem_thetaV.mpr ⟨oη, A', hA'_sub, f', hf'_onto⟩
  · intro β hβ
    exact (mem_thetaV.mp hβ).1.1

theorem Elementary.crit_gt_surj_ord {j κ γ A f β : V} (e : Elementary (vRank ζ) j)
    (cp : CriticalAt j κ) (hκ : κ ∈ ζ) (oγ : Ord γ) (hγκ : γ ∈ κ)
    (hA : A ⊆ vRank γ) (oβ : Ord β) (hf : Onto f A β) :
    β ∈ κ := by
  have hM := trans_vRank cζ.ord
  have hγζ : γ ∈ ζ := cζ.ord.mem_trans hκ hγκ
  have hVγM : vRank γ ∈ vRank ζ := vRank_mem_vRank cζ oγ hγζ
  have hbdζ : Height.bound (vRank γ) ∈ ζ := cζ.bound_closed (vRank γ) hVγM
  have hβ_sub_bd : β ⊆ Height.bound (vRank γ) := Height.onto_bound hA oβ hf
  have hβζ : β ∈ ζ := cζ.ord.subset_mem oβ (cζ.limit _ hbdζ)
    (fun u hu => mem_succ.mpr (.inl (hβ_sub_bd u hu)))
  have hβM : β ∈ vRank ζ := ord_mem_vRank cζ.ord hβζ
  -- Pull back the ordinal order on `β` to a relation `R ⊆ V_γ × V_γ` inside `V_κ`!
  let R := Height.pull (vRank γ) A f
  have hR_mem : ∀ u v, op u v ∈ R ↔ u ∈ A ∧ v ∈ A ∧ app f u ∈ app f v :=
    fun _ _ => Height.mem_pull hA
  have hR_sub : R ⊆ pow (pow (vRank γ)) := fun _ hz => ((mem_sep (by definable)).mp hz).1
  have hsγ1 : succ γ ∈ κ := e.crit_limit cζ cp hκ γ hγκ
  have hsγ2 : succ (succ γ) ∈ κ := e.crit_limit cζ cp hκ (succ γ) hsγ1
  have hA_in_Vκ : A ∈ vRank κ := (mem_vRank_iff cp.1).mpr ⟨γ, hγκ, hA⟩
  have hR_in_Vκ : R ∈ vRank κ := by
    have h1 : R ⊆ vRank (succ (succ γ)) := by
      rw [vRank_succ oγ.succ, vRank_succ oγ]; exact hR_sub
    exact (mem_vRank_iff cp.1).mpr ⟨succ (succ γ), hsγ2, h1⟩
  have hfixA : app j A = A := e.fixes_vRank_below_crit cζ cp hκ A hA_in_Vκ
  have hfixR : app j R = R := e.fixes_vRank_below_crit cζ cp hκ R hR_in_Vκ
  have hAM : A ∈ vRank ζ := vRank_sub_of_mem cζ.ord hκ A hA_in_Vκ
  have hRM : R ∈ vRank ζ := vRank_sub_of_mem cζ.ord hκ R hR_in_Vκ
  -- Show `rank A (fun u v => op u v ∈ R) = f`!
  let rk := rank A (fun u v => op u v ∈ R)
  have dR : D₂ (fun u v => op u v ∈ R) := by definable
  have hwf : WFOn A (fun u v => op u v ∈ R) :=
    (Height.wf_pull hA oβ hf.1).sub hA (fun _ _ _ _ h => h)
  have hrk_eq_f : ∀ u, u ∈ A → app rk u = app f u := by
    apply hwf.induction (fun u => app rk u = app f u) (by definable)
    intro u hu ih
    apply ext; intro b
    rw [hwf.rank_mem_iff dR hu]
    constructor
    · rintro ⟨v, hv, hvu, hbv⟩
      have hvlt : app f v ∈ app f u := ((hR_mem v u).mp hvu).2.2
      rw [ih v hv hvu] at hbv
      rcases hbv with rfl | hlt
      · exact hvlt
      · exact (oβ.mem (hf.1.app hu)).mem_trans hvlt hlt
    · intro hb
      have hbβ : b ∈ β := oβ.mem_trans (hf.1.app hu) hb
      obtain ⟨v, hvA, hv_eq⟩ := hf.2 b hbβ
      have hvu : op v u ∈ R := (hR_mem v u).mpr ⟨hvA, hu, hv_eq.symm ▸ hb⟩
      exact ⟨v, hvA, hvu, .inl (hv_eq.symm.trans (ih v hvA hvu).symm)⟩
  have hfeq_rk : f = rk := by
    have hfun_rk : IsFun rk A β := by
      refine ⟨?_, fun u hu => by rw [hrk_eq_f u hu]; exact hf.1.app hu⟩
      apply ext; intro z
      rw [mem_rank_graph dR, mem_graph (by definable)]
    exact hf.1.ext hfun_rk (fun u hu => (hrk_eq_f u hu).symm)
  -- `rank` is `MT2 (vRank ζ)` in `(A, R)`, so `app j f = f`!
  have drk_mt : MT2 (vRank ζ) (fun a r => rank a (fun u v => op u v ∈ r)) := fun da dr =>
    MT.rank_mt cζ da (.mem (MT.op_mt cζ MT.last.old .last) dr.old.old) (fun _ => by definable)
  have hfixf : app j f = f := by
    have h1 := e.preserves_MT2 (f := fun a r => rank a (fun u v => op u v ∈ r)) drk_mt hAM hRM
    rw [hfixA, hfixR] at h1
    rw [hfeq_rk]
    exact h1
  have hfM : f ∈ vRank ζ := hM _ (cζ.funcs_mem hAM hβM) _ (mem_funcs.mpr hf.1)
  -- Therefore `j` fixes EVERY `y ∈ β` AND fixes `β` itself!
  have hfix_el : ∀ y, y ∈ β → app j y = y := by
    intro y hy
    obtain ⟨u, huA, rfl⟩ := hf.2 y hy
    have huκ : u ∈ vRank κ := trans_vRank cp.1 A hA_in_Vκ u huA
    have huM : u ∈ vRank ζ := hM A hAM u huA
    rw [e.preserves_MT2 (MT.app_mt cζ) hfM huM, hfixf, e.fixes_vRank_below_crit cζ cp hκ u huκ]
  have hfixβ : app j β = β := by
    have dOnto : MP3 (vRank ζ) (fun g a b => Onto g a b) := MP.Onto_mp cζ
    have hjOnto : Onto f A (app j β) := by
      have h1 := (e.preserves_MP3 (p := Onto) dOnto hfM hAM hβM).mp hf
      rwa [hfixf, hfixA] at h1
    apply ext; intro y
    constructor
    · intro hy
      obtain ⟨u, huA, rfl⟩ := hjOnto.2 y hy
      exact hf.1.app huA
    · intro hy
      obtain ⟨u, huA, rfl⟩ := hf.2 y hy
      exact hjOnto.1.app huA
  rcases oβ.trichotomy cp.1 with hlt | rfl | hgt
  · exact hlt
  · exact (cp.2.1 hfixβ).elim
  · exact (cp.2.1 (hfix_el κ hgt)).elim

theorem Elementary.crit_gt_theta {j κ γ : V} (e : Elementary (vRank ζ) j)
    (cp : CriticalAt j κ) (hκ : κ ∈ ζ) (oγ : Ord γ) (hγκ : γ ∈ κ) :
    thetaV γ ∈ κ := by
  have hM := trans_vRank cζ.ord
  have hγζ : γ ∈ ζ := cζ.ord.mem_trans hκ hγκ
  have hth_sub_κ : thetaV γ ⊆ κ := by
    intro β hβ
    obtain ⟨oβ, A, hA, f, hf⟩ := mem_thetaV.mp hβ
    exact e.crit_gt_surj_ord cζ cp hκ oγ hγκ hA oβ hf
  have hthM : thetaV γ ∈ vRank ζ :=
    cζ.sub_mem (ord_mem_vRank cζ.ord hκ) hth_sub_κ
  -- `thetaV γ` is definable from `γ` inside `vRank ζ`!
  let Pth : V → V → Prop := fun g t =>
    ∀ β, β ∈ vRank ζ → (β ∈ t ↔ Ord β ∧
      ∃ A, A ∈ pow (vRankG g) ∧ ∃ f, f ∈ funcs A β ∧ Onto f A β)
  have dP : MP2 (vRank ζ) Pth := by
    intro Γ g t dg dt
    exact MP.all (p := fun j β => β ∈ t j ↔ Ord β ∧
        ∃ A, A ∈ pow (vRankG (g j)) ∧ ∃ f, f ∈ funcs A β ∧ Onto f A β)
      (.iff (.mem .last dt.old)
        (.and (MP.Ord_mp cζ .last)
          (MP.bex hM (MT.pow_mt cζ (MT.vRankG_mt cζ dg.old))
            (MP.bex hM (MT.funcs_mt cζ .last MT.last.old)
              (MP.Onto_mp cζ .last MT.last.old MT.last.old.old)))))
  have hth_sat : Pth γ (thetaV γ) := by
    intro β _
    rw [mem_thetaV, vRankG_of_ord oγ]
    constructor
    · rintro ⟨oβ, A, hA, f, hf⟩
      exact ⟨oβ, A, mem_pow.mpr hA, f, mem_funcs.mpr hf.1, hf⟩
    · rintro ⟨oβ, A, hA, f, _, hf⟩
      exact ⟨oβ, A, mem_pow.mp hA, f, hf⟩
  have hjth_sat : Pth (app j γ) (app j (thetaV γ)) :=
    (e.preserves_MP2 (p := Pth) dP (ord_mem_vRank cζ.ord hγζ) hthM).mp hth_sat
  rw [cp.2.2 γ hγκ] at hjth_sat
  have hfix_th : app j (thetaV γ) = thetaV γ := by
    apply ext; intro β
    have hjthM : app j (thetaV γ) ∈ vRank ζ := e.1.app hthM
    constructor
    · intro hβ
      have hβM : β ∈ vRank ζ := hM _ hjthM _ hβ
      exact (hth_sat β hβM).mpr ((hjth_sat β hβM).mp hβ)
    · intro hβ
      have hβM : β ∈ vRank ζ := hM _ hthM _ hβ
      exact (hjth_sat β hβM).mpr ((hth_sat β hβM).mp hβ)
  rcases ((ord_thetaV γ).subset_iff cp.1).mp hth_sub_κ with hlt | heq
  · exact hlt
  · exact (cp.2.1 (heq ▸ hfix_th)).elim

theorem Elementary.fixes_ord_set_of_surj {j κ γ S A f : V} (e : Elementary (vRank ζ) j)
    (cp : CriticalAt j κ) (hκ : κ ∈ ζ) (oγ : Ord γ) (hγκ : γ ∈ κ)
    (hSM : S ∈ vRank ζ) (hSord : ∀ x, x ∈ S → Ord x) (hfixS : app j S = S)
    (hA : A ⊆ vRank γ) (hf : Onto f A S) :
    ∀ x, x ∈ S → app j x = x := by
  have hM := trans_vRank cζ.ord
  let rkS := rank S (fun u v => u ∈ v)
  have wfS : WFOn S (fun u v => u ∈ v) := mem_wfOn S
  have dmem : D₂ (fun u v : V => u ∈ v) := by definable
  have hrk_ord : ∀ x, x ∈ S → Ord (app rkS x) := fun x hx => wfS.rankOrd dmem hx
  have hrk_mono : ∀ x y, x ∈ S → y ∈ S → x ∈ y → app rkS x ∈ app rkS y := fun x y hx hy hxy =>
    wfS.rank_lt dmem hx hy hxy
  have hrk_down : ∀ x, x ∈ S → ∀ ξ, ξ ∈ app rkS x → ∃ z, z ∈ S ∧ app rkS z = ξ := by
    apply wfS.induction (fun x => ∀ ξ, ξ ∈ app rkS x → ∃ z, z ∈ S ∧ app rkS z = ξ) (by definable)
    intro x hx ih ξ hξ
    obtain ⟨z, hz, hzx, hξz⟩ := (wfS.rank_mem_iff dmem hx).mp hξ
    rcases hξz with rfl | hlt
    · exact ⟨z, hz, rfl⟩
    · exact ih z hz hzx ξ hlt
  let β := un (repl S (fun x => succ (app rkS x)))
  have dβr : T₁ (fun x => succ (app rkS x)) := by definable
  have oβ : Ord β := by
    apply ord_un_of_ord_members; intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_repl dβr).mp hy
    exact (hrk_ord x hx).succ
  let g := graph A (fun u => app rkS (app f u))
  have dg : T₁ (fun u => app rkS (app f u)) := by definable
  have hg_onto : Onto g A β := by
    refine ⟨isFun_graph dg (fun u hu => ?_), fun ξ hξ => ?_⟩
    · exact mem_un.mpr ⟨succ (app rkS (app f u)),
        (mem_repl dβr).mpr ⟨app f u, hf.1.app hu, rfl⟩, self_mem_succ _⟩
    · obtain ⟨y, hy, hξy⟩ := mem_un.mp hξ
      obtain ⟨x, hxS, rfl⟩ := (mem_repl dβr).mp hy
      rcases mem_succ.mp hξy with hlt | rfl
      · obtain ⟨z, hzS, rfl⟩ := hrk_down x hxS ξ hlt
        obtain ⟨u, huA, rfl⟩ := hf.2 z hzS
        exact ⟨u, huA, app_graph dg huA⟩
      · obtain ⟨u, huA, rfl⟩ := hf.2 x hxS
        exact ⟨u, huA, app_graph dg huA⟩
  have hβκ : β ∈ κ := e.crit_gt_surj_ord cζ cp hκ oγ hγκ hA oβ hg_onto
  have drk_mt : MT1 (vRank ζ) (fun s => rank s (fun u v => u ∈ v)) := fun ds =>
    MT.rank_mt cζ ds (.mem MT.last.old .last) (fun _ => by definable)
  have hrkM : rkS ∈ vRank ζ := (drk_mt (Γ := (Ctx.nil V).more) .last).inM ((InM.nil (vRank ζ) ()).more hSM)
  have hfix_rk : app j rkS = rkS := by
    have h1 := e.preserves_MT1 (f := fun s => rank s (fun u v => u ∈ v)) drk_mt hSM
    rw [hfixS] at h1
    exact h1
  intro x hxS
  have hxM : x ∈ vRank ζ := hM S hSM x hxS
  have hjxS : app j x ∈ S := by
    rw [← hfixS]; exact (e.mem_iff hxM hSM).mp hxS
  have hrkx_in_β : app rkS x ∈ β :=
    mem_un.mpr ⟨succ (app rkS x), (mem_repl dβr).mpr ⟨x, hxS, rfl⟩, self_mem_succ _⟩
  have hfix_rkx : app j (app rkS x) = app rkS x := cp.2.2 _ (cp.1.mem_trans hβκ hrkx_in_β)
  have heq : app rkS (app j x) = app rkS x := by
    have h1 := e.preserves_MT2 (MT.app_mt cζ) hrkM hxM
    rw [hfix_rk, hfix_rkx] at h1
    exact h1.symm
  rcases (hSord (app j x) hjxS).trichotomy (hSord x hxS) with hlt | heq' | hgt
  · have h := hrk_mono (app j x) x hjxS hxS hlt
    rw [heq] at h; exact (mem_not_self _ h).elim
  · exact heq'
  · have h := hrk_mono x (app j x) hxS hjxS hgt
    rw [heq] at h; exact (mem_not_self _ h).elim

end VRankMT

/-! ## 3. Relativization and `Elementary.restrict` -/

def swapTop {ι : Type} : Option (Option ι) → Option (Option ι)
  | none => some none
  | some none => none
  | some (some i) => some (some i)

def Formula.rel : {ι : Type} → Formula ι → Formula (Option ι)
  | _, .mem a b => .mem (some a) (some b)
  | _, .eq a b => .eq (some a) (some b)
  | _, .neg φ => .neg φ.rel
  | _, .and φ ψ => .and φ.rel ψ.rel
  | _, .all φ => .all (.imp (.mem none (some none)) (φ.rel.ren swapTop))

theorem Formula.sat_rel {M N : V} (hM : TransSet M) (hMN : M ∈ N) (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.rel.sat N (extendEnv v M) ↔ φ.sat M v)
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel hM hMN hN φ v hv) (Formula.sat_rel hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel, Formula.sat, Formula.sat_imp, Formula.sat_ren]
      constructor
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := h x hxN hxM
        have heq : (fun a => extendEnv (extendEnv v M) x (swapTop a)) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel hM hMN hN φ (extendEnv v x) (fun | none => hxM | some i => hv i)).mp h1
      · intro h x _ hxM
        have heq : (fun a => extendEnv (extendEnv v M) x (swapTop a)) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel hM hMN hN φ (extendEnv v x) (fun | none => hxM | some i => hv i)).mpr (h x hxM)

theorem Elementary.restrict {N M j : V} (hN : TransSet N) (hM : TransSet M)
    (hMN : M ∈ N) (e : Elementary N j) (hfixM : app j M = M) :
    Elementary M (graph M (app j)) := by
  have dj : T₁ (app j) := by definable
  have hmaps : ∀ x, x ∈ M → app j x ∈ M := fun x hx =>
    hfixM ▸ (e.mem_iff (hN M hMN x hx) hMN).mp hx
  have hfun : IsFun (graph M (app j)) M M := isFun_graph dj hmaps
  refine ⟨hfun, fun φ v hv => ?_⟩
  have h1 := Formula.sat_rel hM hMN hN φ v hv
  have h2 := e.2 φ.rel (extendEnv v M) (fun | none => hMN | some i => hN M hMN _ (hv i))
  have heq : (fun a => app j (extendEnv v M a)) = extendEnv (fun i => app (graph M (app j)) (v i)) M := by
    funext a; cases a with
    | none => exact hfixM
    | some i => exact (app_graph dj (hv i)).symm
  rw [heq] at h2
  have h3 := Formula.sat_rel hM hMN hN φ (fun i => app (graph M (app j)) (v i))
    (fun i => hfun.app (hv i))
  exact h1.symm.trans (h2.trans h3)

/-! ## 4. Theorem 4B-1A: `ZF ⊢ ¬(V_γ-coarsely Berkeley for δ > γ)` -/

/-- `δ` is `V_γ`-coarsely Berkeley at `ClosedLimit` heights (strictly weaker hypothesis than
requiring all limit ordinals, hence strictly stronger when refuted): for every `ClosedLimit α`
above `δ`, every `y ∈ V_α`, and every `η < δ`, there exists a cover `Y ∈ V_α` with `y ∈ Y` and
a surjection `f : V_γ ↠ Y`, and an elementary embedding `j : (V_α, Y) ≺ (V_α, Y)` with
`η < crit(j) < δ` (`app j Y = Y`). -/
def VGammaCoarselyBerkeley (γ δ : V) : Prop :=
  Ord γ ∧ Ord δ ∧ ∀ α y η, ClosedLimit α → δ ∈ α → y ∈ vRank α → η ∈ δ →
    ∃ Y, Y ∈ vRank α ∧ y ∈ Y ∧ (∃ f, Onto f (vRank γ) Y) ∧
      ∃ j c, Elementary (vRank α) j ∧ CriticalAt j c ∧ η ∈ c ∧ c ∈ δ ∧ app j Y = Y

/-- Full limit-ordinal `V_γ`-coarsely Berkeley predicate (`α > δ` limit, `Y ∈ V_α`). -/
def VGammaCoarselyBerkeleyLimit (γ δ : V) : Prop :=
  Ord γ ∧ Ord δ ∧ ∀ α y η, Ord α → (∀ β, β ∈ α → succ β ∈ α) → δ ∈ α → y ∈ vRank α → η ∈ δ →
    ∃ Y, Y ∈ vRank α ∧ y ∈ Y ∧ (∃ f, Onto f (vRank γ) Y) ∧
      ∃ j c, Elementary (vRank α) j ∧ CriticalAt j c ∧ η ∈ c ∧ c ∈ δ ∧ app j Y = Y

theorem VGammaCoarselyBerkeleyLimit.to_closed {γ δ : V}
    (h : VGammaCoarselyBerkeleyLimit γ δ) : VGammaCoarselyBerkeley γ δ :=
  ⟨h.1, h.2.1, fun α y η cα => h.2.2 α y η cα.ord cα.limit⟩

/-- Non-vacuity witness for the cover clause: for every `ClosedLimit α`, every `y ∈ V_α`,
and every nonzero ordinal `γ` (`∅ ∈ γ`), `Y = {y}` genuinely lies in `V_α`, contains `y`,
and is a surjective image of `V_γ`. -/
theorem cover_clause_nonvacuous {α γ y : V}
    (cα : ClosedLimit α) (oγ : Ord γ) (hγ : (∅ : V) ∈ γ) (hy : y ∈ vRank α) :
    ∃ Y, Y ∈ vRank α ∧ y ∈ Y ∧ ∃ f, Onto f (vRank γ) Y := by
  let Y := up y y
  have hYM : Y ∈ vRank α := cα.up_mem hy hy
  have hyY : y ∈ Y := mem_up.mpr (.inl rfl)
  let f := graph (vRank γ) (fun _ => y)
  have df : T₁ (fun _ : V => y) := by definable
  have hfun : IsFun f (vRank γ) Y := isFun_graph df (fun _ _ => hyY)
  have h0V : (∅ : V) ∈ vRank γ := ord_mem_vRank oγ hγ
  refine ⟨Y, hYM, hyY, f, hfun, fun z hz => ?_⟩
  have hzy : z = y := (mem_up.mp hz).elim id id
  exact ⟨∅, h0V, (app_graph df h0V).trans hzy.symm⟩

theorem rank_mem_orderTypeOmega {A f : V}
    (hf : IsFun f (omega V) A)
    (_ho : ∀ n, n ∈ omega V → Ord (app f n))
    (hmono : ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n → app f m ∈ app f n)
    (honto : ∀ y, y ∈ A → ∃ n, n ∈ omega V ∧ app f n = y) :
    ∀ n, n ∈ omega V → app (rank A (fun u v => u ∈ v)) (app f n) = n := by
  have wfA : WFOn A (fun u v => u ∈ v) := mem_wfOn A
  have dmem : D₂ (fun u v : V => u ∈ v) := by definable
  refine omega_induction (fun n => app (rank A (fun u v => u ∈ v)) (app f n) = n) (by definable) ?_ ?_
  · apply ext; intro b
    rw [wfA.rank_mem_iff dmem (hf.app empty_mem_omega)]
    constructor
    · rintro ⟨z, hzA, hz0, _⟩
      obtain ⟨k, hk, rfl⟩ := honto z hzA
      rcases (ord_of_mem_omega hk).trichotomy ord_empty with hlt | rfl | hgt
      · exact (not_mem_empty k hlt).elim
      · exact (mem_not_self _ hz0).elim
      · exact (mem_asymm hz0 (hmono ∅ k empty_mem_omega hk hgt)).elim
    · intro hb; exact (not_mem_empty b hb).elim
  · intro n hn ih
    apply ext; intro b
    rw [wfA.rank_mem_iff dmem (hf.app (succ_mem_omega hn)), mem_succ]
    constructor
    · rintro ⟨z, hzA, hzsn, hbz⟩
      obtain ⟨k, hk, rfl⟩ := honto z hzA
      have hksn : k ∈ succ n := by
        rcases (ord_of_mem_omega hk).trichotomy (ord_of_mem_omega (succ_mem_omega hn)) with h | rfl | h
        · exact h
        · exact (mem_not_self _ hzsn).elim
        · exact (mem_asymm hzsn (hmono (succ n) k (succ_mem_omega hn) hk h)).elim
      have hkn : k ∈ n ∨ k = n := mem_succ.mp hksn
      rcases hkn with hlt | rfl
      · have hlt' := wfA.rank_lt dmem (hf.app hk) (hf.app hn) (hmono k n hk hn hlt)
        rw [ih] at hlt'
        rcases hbz with rfl | hlt2
        · exact .inl hlt'
        · exact .inl ((ord_of_mem_omega hn).mem_trans hlt' hlt2)
      · rw [ih] at hbz
        exact hbz.symm
    · rintro (hbn | heq)
      · exact ⟨app f n, hf.app hn, hmono n (succ n) hn (succ_mem_omega hn) (self_mem_succ n),
          .inr (ih.symm ▸ hbn)⟩
      · exact ⟨app f n, hf.app hn, hmono n (succ n) hn (succ_mem_omega hn) (self_mem_succ n),
          .inl (heq.trans ih.symm)⟩

theorem VGammaCoarselyBerkeley.to_ordOmegaProto {γ δ : V}
    (hcb : VGammaCoarselyBerkeley γ δ) (hγδ : γ ∈ δ) :
    OrdOmegaProtoRankBerkeley δ := by
  have oγ := hcb.1
  have oδ := hcb.2.1
  refine ⟨oδ, fun ζ A oζ hδζ hAM _ hAot => ?_⟩
  obtain ⟨fA, hfA_fun, hfA_ord, hfA_mono, hfA_onto⟩ := hAot
  -- Pick `ClosedLimit α` strictly above `succ (bin ζ δ)`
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
  -- Apply `VGammaCoarselyBerkeley γ δ` to `(α, op A ζ, γ)`!
  obtain ⟨Y, hYM, hpairY, ⟨f, hf_onto⟩, j, c, ej, cp, hγc, hcδ, hfixY⟩ :=
    hcb.2.2 α (op A ζ) γ cα hδα hpairMα hγδ
  have hcα : c ∈ α := cα.ord.mem_trans hδα hcδ
  -- 1. Slice `S_ζ`: all ordinal second coordinates of pairs in `Y` -> proves `app j ζ = ζ`!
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
  have hfixSζ : app j Sζ = Sζ := by
    have h1 := ej.preserves_MT1 (f := fun y => sep (un (un y)) (fun v => Ord v ∧ ∃ u, op u v ∈ y)) dSζ_mt hYM
    rw [hfixY] at h1
    exact h1
  let Aζ := sep (vRank γ) (fun w => ∃ u v, app f w = op u v ∧ Ord v)
  have hAζ_sub : Aζ ⊆ vRank γ := fun _ h => ((mem_sep (by definable)).mp h).1
  let gζ := graph Aζ (fun w => desc (fun v => ∃ u, app f w = op u v))
  have dgζ : T₁ (fun w => desc (fun v => ∃ u, app f w = op u v)) := by definable
  have hgζ_onto : Onto gζ Aζ Sζ := by
    refine ⟨isFun_graph dgζ (fun w hw => ?_), fun v hv => ?_⟩
    · obtain ⟨_, u, v, heq, ov⟩ := (mem_sep (by definable)).mp hw
      have hdesc : desc (fun t => ∃ a, app f w = op a t) = v :=
        desc_eq (x := v) ⟨u, heq⟩ (fun t ⟨a, ht⟩ => (op_inj (ht.symm.trans heq)).2)
      rw [hdesc]
      have hwV : w ∈ vRank γ := hAζ_sub w hw
      exact (hSζ_mem v).mpr ⟨ov, u, heq ▸ hf_onto.1.app hwV⟩
    · obtain ⟨ov, u, huv⟩ := (hSζ_mem v).mp hv
      obtain ⟨w, hwV, hfw⟩ := hf_onto.2 (op u v) huv
      have hwA : w ∈ Aζ := (mem_sep (by definable)).mpr ⟨hwV, u, v, hfw, ov⟩
      refine ⟨w, hwA, ?_⟩
      rw [app_graph dgζ hwA]
      exact desc_eq (x := v) ⟨u, hfw⟩ (fun t ⟨a, ht⟩ => (op_inj (ht.symm.trans hfw)).2)
  have hfixζ : app j ζ = ζ :=
    ej.fixes_ord_set_of_surj cα cp hcα oγ hγc hSζM (fun v hv => ((hSζ_mem v).mp hv).1) hfixSζ
      hAζ_sub hgζ_onto ζ ((hSζ_mem ζ).mpr ⟨oζ, A, hpairY⟩)
  -- 2. Coordinate slice `S_n` for each `n ∈ ω`: proves `∀ n ∈ ω, app j (app fA n) = app fA n`!
  let sliceFn : V → V → V := fun y n =>
    sep (un (un (un y))) (fun x =>
      Ord x ∧ ∃ u, ∃ v, op u v ∈ y ∧ (∀ z, z ∈ u → Ord z) ∧ x ∈ u ∧
        app (rank u (fun a b => a ∈ b)) x = n)
  have dslice_mt : MT2 (vRank α) sliceFn := by
    intro Γ y n dy dn
    have drk : MT1 (vRank α) (fun u => rank u (fun a b => a ∈ b)) := fun du =>
      MT.rank_mt cα du (.mem MT.last.old .last) (fun _ => by definable)
    refine MT.sep_mt cα (MT.un_mt cα (MT.un_mt cα (MT.un_mt cα dy)))
      (MP.congr
        (.and (MP.Ord_mp cα .last)
          (MP.ex (p := fun (k : Γ.more.I) u => ∃ v, v ∈ vRank α ∧ op u v ∈ y k.1 ∧
              (∀ z, z ∈ u → Ord z) ∧ k.2 ∈ u ∧ app (rank u (fun a b => a ∈ b)) k.2 = n k.1)
            (MP.ex (p := fun (k : Γ.more.more.I) v => op k.2 v ∈ y k.1.1 ∧
                (∀ z, z ∈ k.2 → Ord z) ∧ k.1.2 ∈ k.2 ∧ app (rank k.2 (fun a b => a ∈ b)) k.1.2 = n k.1.1)
              (.and (.mem (MT.op_mt cα MT.last.old .last) dy.old.old.old)
                (.and (MP.ball hMα MT.last.old (MP.Ord_mp cα .last))
                  (.and (.mem MT.last.old.old MT.last.old)
                    (.eq (MT.app_mt cα (drk MT.last.old) MT.last.old.old) dn.old.old.old)))))))
        (fun k hk => and_congr_right fun _ => by
          have hyM := dy.old.inM hk
          constructor
          · rintro ⟨u, _, v, _, h1, h2, h3, h4⟩; exact ⟨u, v, h1, h2, h3, h4⟩
          · rintro ⟨u, v, h1, h2, h3, h4⟩
            obtain ⟨huM, hvM⟩ := op_parts hMα (hMα _ hyM _ h1)
            exact ⟨u, huM, v, hvM, h1, h2, h3, h4⟩))
      (fun _ => by definable)
  have hfix_elA : ∀ n, n ∈ omega V → app j (app fA n) = app fA n := by
    intro n hn
    let Sn := sliceFn Y n
    have hSn_mem : ∀ x, x ∈ Sn ↔ Ord x ∧ ∃ u v, op u v ∈ Y ∧ (∀ z, z ∈ u → Ord z) ∧
        x ∈ u ∧ app (rank u (fun a b => a ∈ b)) x = n := by
      intro x; unfold Sn sliceFn; rw [mem_sep (by definable)]
      constructor
      · exact And.right
      · rintro ⟨ox, u, v, huv, huo, hxu, hrk⟩
        have hu_un : u ∈ un (un Y) :=
          mem_un.mpr ⟨up u u, mem_un.mpr ⟨op u v, huv, mem_up.mpr (.inl rfl)⟩, mem_up.mpr (.inl rfl)⟩
        exact ⟨mem_un.mpr ⟨u, hu_un, hxu⟩, ox, u, v, huv, huo, hxu, hrk⟩
    have hSnM : Sn ∈ vRank α := cα.sep_mem (by definable) (cα.un_mem (cα.un_mem (cα.un_mem hYM)))
    have hfixSn : app j Sn = Sn := by
      rw [ej.preserves_MT2 dslice_mt hYM (hMα _ cα.omega_vRank _ hn), hfixY, ej.fixes_omega cα n hn]
    -- Show `Sn` is a surjective image of a subset `An ⊆ vRank γ`
    let An := sep (vRank γ) (fun w => ∃ u v, app f w = op u v ∧ (∀ z, z ∈ u → Ord z) ∧
      ∃ x, x ∈ u ∧ app (rank u (fun a b => a ∈ b)) x = n)
    have hAn_sub : An ⊆ vRank γ := fun _ h => ((mem_sep (by definable)).mp h).1
    let gn := graph An (fun w => desc (fun x => ∃ u v, app f w = op u v ∧ x ∈ u ∧
      app (rank u (fun a b => a ∈ b)) x = n))
    have dgn : T₁ (fun w => desc (fun x => ∃ u v, app f w = op u v ∧ x ∈ u ∧
      app (rank u (fun a b => a ∈ b)) x = n)) := by definable
    have hrk_inj : ∀ (u : V), (∀ z, z ∈ u → Ord z) → ∀ x y, x ∈ u → y ∈ u →
        app (rank u (fun a b => a ∈ b)) x = app (rank u (fun a b => a ∈ b)) y → x = y := by
      intro u huo x y hxu hyu heq
      have wfu := mem_wfOn u
      have dmem : D₂ (fun a b : V => a ∈ b) := by definable
      rcases (huo x hxu).trichotomy (huo y hyu) with hlt | rfl | hgt
      · have h := wfu.rank_lt dmem hxu hyu hlt; rw [heq] at h; exact (mem_not_self _ h).elim
      · rfl
      · have h := wfu.rank_lt dmem hyu hxu hgt; rw [heq] at h; exact (mem_not_self _ h).elim
    have hgn_onto : Onto gn An Sn := by
      refine ⟨isFun_graph dgn (fun w hw => ?_), fun x hx => ?_⟩
      · obtain ⟨hwV, u, v, heq, huo, x, hxu, hrkx⟩ := (mem_sep (by definable)).mp hw
        have hdesc : desc (fun t => ∃ u' v', app f w = op u' v' ∧ t ∈ u' ∧
            app (rank u' (fun a b => a ∈ b)) t = n) = x := by
          apply desc_eq (x := x) ⟨u, v, heq, hxu, hrkx⟩
          rintro t ⟨u', v', heq', htu', hrkt⟩
          obtain ⟨rfl, _⟩ := op_inj (heq'.symm.trans heq)
          exact hrk_inj u' huo t x htu' hxu (hrkt.trans hrkx.symm)
        rw [hdesc]
        exact (hSn_mem x).mpr ⟨huo x hxu, u, v, heq ▸ hf_onto.1.app hwV, huo, hxu, hrkx⟩
      · obtain ⟨_, u, v, huv, huo, hxu, hrkx⟩ := (hSn_mem x).mp hx
        obtain ⟨w, hwV, hfw⟩ := hf_onto.2 (op u v) huv
        have hwA : w ∈ An := (mem_sep (by definable)).mpr ⟨hwV, u, v, hfw, huo, x, hxu, hrkx⟩
        refine ⟨w, hwA, ?_⟩
        rw [app_graph dgn hwA]
        apply desc_eq (x := x) ⟨u, v, hfw, hxu, hrkx⟩
        rintro t ⟨u', v', heq', htu', hrkt⟩
        obtain ⟨rfl, _⟩ := op_inj (heq'.symm.trans hfw)
        exact hrk_inj u' huo t x htu' hxu (hrkt.trans hrkx.symm)
    have hfn_in_Sn : app fA n ∈ Sn := by
      refine (hSn_mem _).mpr ⟨hfA_ord n hn, A, ζ, hpairY, fun z hz => ?_, hfA_fun.app hn,
        rank_mem_orderTypeOmega hfA_fun hfA_ord hfA_mono hfA_onto n hn⟩
      obtain ⟨k, hk, rfl⟩ := hfA_onto z hz
      exact hfA_ord k hk
    exact ej.fixes_ord_set_of_surj cα cp hcα oγ hγc hSnM (fun x hx => ((hSn_mem x).mp hx).1) hfixSn
      hAn_sub hgn_onto (app fA n) hfn_in_Sn
  -- 3. Deduce `app j A = A` and restrict `j` to `vRank ζ`!
  have hfA_M : fA ∈ vRank α :=
    hMα _ (cα.funcs_mem cα.omega_vRank hAMα) _ (mem_funcs.mpr hfA_fun)
  have hjfA_onto : Onto (app j fA) (omega V) (app j A) := by
    have h1 := (ej.preserves_MP3 (MP.Onto_mp cα) hfA_M cα.omega_vRank hAMα).mp ⟨hfA_fun, hfA_onto⟩
    rwa [ej.preserves_MT0 (MT.omega_mt cα)] at h1
  have hjfA_val : ∀ n, n ∈ omega V → app (app j fA) n = app fA n := fun n hn => by
    rw [← ej.fixes_omega cα n hn, ← ej.preserves_MT2 (MT.app_mt cα) hfA_M (hMα _ cα.omega_vRank _ hn),
      ej.fixes_omega cα n hn, hfix_elA n hn]
  have hfixA : app j A = A := by
    apply ext; intro y
    constructor
    · intro hy
      obtain ⟨n, hn, rfl⟩ := hjfA_onto.2 y hy
      rw [hjfA_val n hn]; exact hfA_fun.app hn
    · intro hy
      obtain ⟨n, hn, rfl⟩ := hfA_onto y hy
      rw [← hjfA_val n hn]; exact hjfA_onto.1.app hn
  -- Restrict `j` to `vRank ζ`!
  have hVζM : vRank ζ ∈ vRank α := vRank_mem_vRank cα oζ hζα'
  have hfixVζ : app j (vRank ζ) = vRank ζ := by
    rw [ej.vRank_map cα oζ hζα', hfixζ]
  let j' := graph (vRank ζ) (app j)
  have dj : T₁ (app j) := by definable
  have ej' : Elementary (vRank ζ) j' :=
    ej.restrict hMα (trans_vRank oζ) hVζM hfixVζ
  have hcζ : c ∈ ζ := oζ.mem_trans hδζ hcδ
  have hcVζ : c ∈ vRank ζ := ord_mem_vRank oζ hcζ
  have cp' : CriticalAt j' c := by
    refine ⟨cp.1, ?_, ?_⟩
    · rw [app_graph dj hcVζ]; exact cp.2.1
    · intro x hx
      rw [app_graph dj (ord_mem_vRank oζ (oζ.mem_trans hcζ hx))]
      exact cp.2.2 x hx
  have hfixA' : app j' A = A := (app_graph dj hAM).trans hfixA
  exact ⟨j', c, ej', cp', hcδ, hfixA'⟩

theorem no_vgamma_coarse_berkeley_above_gamma {γ δ : V}
    (hcb : VGammaCoarselyBerkeley γ δ) (hγδ : γ ∈ δ) : False :=
  no_ord_omega_proto_rBC δ (hcb.to_ordOmegaProto hγδ)

end

/-- First-order ZF theorem (Lemma 4B-0): in every model `m : ModelsZFAxioms V` of ZF,
every critical point `κ < ζ` of `j : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) satisfies `Θ(V_γ) < κ`
for every ordinal `γ < κ`. -/
theorem ModelsZFAxioms.crit_gt_theta {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ ζ j κ γ : V, ClosedLimit ζ → Elementary (vRank ζ) j →
      CriticalAt j κ → κ ∈ ζ → Ord γ → γ ∈ κ → thetaV γ ∈ κ := by
  letI := m.modelsZF.interface
  intro ζ j κ γ cζ e cp hκ oγ hγκ
  exact e.crit_gt_theta cζ cp hκ oγ hγκ

/-- First-order ZF theorem (Theorem 4B-1A, `ClosedLimit` form): in every model
`m : ModelsZFAxioms V` of ZF, no ordinal `δ > γ` is `V_γ`-coarsely Berkeley at `ClosedLimit`
heights. -/
theorem ModelsZFAxioms.no_vgamma_coarse_berkeley_above_gamma {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ γ δ : V, γ ∈ δ → ¬ VGammaCoarselyBerkeley γ δ := by
  letI := m.modelsZF.interface
  intro γ δ hγδ hcb
  exact Bk.no_vgamma_coarse_berkeley_above_gamma hcb hγδ

/-- First-order ZF theorem (Theorem 4B-1A, full limit-ordinal form): in every model
`m : ModelsZFAxioms V` of ZF, no ordinal `δ > γ` is `V_γ`-coarsely Berkeley across all limit
ordinals `α > δ`. -/
theorem ModelsZFAxioms.no_vgamma_coarse_berkeley_limit_above_gamma {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ γ δ : V, γ ∈ δ → ¬ VGammaCoarselyBerkeleyLimit γ δ := by
  letI := m.modelsZF.interface
  intro γ δ hγδ hcb
  exact Bk.no_vgamma_coarse_berkeley_above_gamma hcb.to_closed hγδ

end Bk

#print axioms Bk.cover_clause_nonvacuous
#print axioms Bk.Elementary.crit_gt_surj_ord
#print axioms Bk.Elementary.crit_gt_theta
#print axioms Bk.no_vgamma_coarse_berkeley_above_gamma
#print axioms Bk.ModelsZFAxioms.crit_gt_theta
#print axioms Bk.ModelsZFAxioms.no_vgamma_coarse_berkeley_above_gamma
#print axioms Bk.ModelsZFAxioms.no_vgamma_coarse_berkeley_limit_above_gamma
