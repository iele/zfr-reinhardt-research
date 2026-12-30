import Landings
import TransitiveHull
import DefTac

/-!
# Cumulative hierarchy, ordinal addition, and parameter-free internal definability

Built directly on top of the first-order ZF interface (`Bk.ZF`) without
modifying any file in the original Berkeley formalization.
-/

set_option autoImplicit false
open Lean Meta Elab Tactic

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Cumulative hierarchy `vRank` (`V_α`) -/

def vRankStep (_α g : V) : V :=
  un (repl _α (fun β => pow (app g β)))

theorem vRankStep_df {Γ : Ctx V} {a g : Γ.I → V} (da : DT Γ a) (dg : DT Γ g) :
    DT Γ (fun i => vRankStep (a i) (g i)) := by
  unfold vRankStep
  definable

theorem defVRankStep : T₂ (vRankStep (V := V)) := by
  intro Γ a g da dg
  exact vRankStep_df da dg

theorem vRankStep_local {θ : V} (oθ : Ord θ) :
    PredLocal θ (fun x y => x ∈ y) (vRankStep (V := V)) := by
  intro α hα u v heq
  unfold vRankStep
  congr 1
  apply ext
  intro z
  have du : T₁ (fun β => pow (app u β)) := by definable
  have dv : T₁ (fun β => pow (app v β)) := by definable
  rw [mem_repl du, mem_repl dv]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β, hβ, ?_⟩
    rw [app_eq_on (heq β (oθ.mem_trans hα hβ) hβ)]
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β, hβ, ?_⟩
    rw [app_eq_on (heq β (oθ.mem_trans hα hβ) hβ)]

def vRank (α : V) : V :=
  app (recGraph (succ α) (fun x y => x ∈ y) vRankStep) α

theorem vRank_df {Γ : Ctx V} {a : Γ.I → V} (da : DT Γ a) :
    DT Γ (fun i => vRank (a i)) := by
  unfold vRank
  definable

theorem defVRank : T₁ (vRank (V := V)) := by
  intro Γ a da
  exact vRank_df da

theorem vRank_rec_agree {α β : V} (oα : Ord α) (oβ : Ord β) {γ : V}
    (hγα : γ ∈ α) (hγβ : γ ∈ β) :
    app (recGraph α (fun x y => x ∈ y) vRankStep) γ =
    app (recGraph β (fun x y => x ∈ y) vRankStep) γ := by
  refine oα.induction
    (fun u => u ∈ β →
      app (recGraph α (fun x y => x ∈ y) vRankStep) u =
      app (recGraph β (fun x y => x ∈ y) vRankStep) u)
    (by definable) ?_ γ hγα hγβ
  intro u hu ih huβ
  rw [(mem_wfOn α).rec_eq (by definable) defVRankStep (vRankStep_local oα) hu,
      (mem_wfOn β).rec_eq (by definable) defVRankStep (vRankStep_local oβ) huβ]
  change un (repl u (fun x => pow (app (recGraph α (fun x y => x ∈ y) vRankStep) x))) =
    un (repl u (fun x => pow (app (recGraph β (fun x y => x ∈ y) vRankStep) x)))
  congr 1
  apply ext
  intro z
  have d1 : T₁ (fun (x : V) => pow (app (recGraph α (fun x y => x ∈ y) vRankStep) x)) := by
    definable
  have d2 : T₁ (fun (x : V) => pow (app (recGraph β (fun x y => x ∈ y) vRankStep) x)) := by
    definable
  rw [mem_repl d1, mem_repl d2]
  constructor
  · rintro ⟨x, hxu, rfl⟩
    exact ⟨x, hxu, congrArg pow (ih x hxu (oβ.mem_trans huβ hxu))⟩
  · rintro ⟨x, hxu, rfl⟩
    exact ⟨x, hxu, congrArg pow (ih x hxu (oβ.mem_trans huβ hxu)).symm⟩

theorem vRank_eq {α : V} (oα : Ord α) :
    vRank α = un (repl α (fun β => pow (vRank β))) := by
  unfold vRank
  rw [(mem_wfOn (succ α)).rec_eq (by definable) defVRankStep (vRankStep_local oα.succ)
      (self_mem_succ α)]
  change un (repl α (fun β => pow (app (recGraph (succ α) (fun x y => x ∈ y) vRankStep) β))) =
    un (repl α (fun β => pow (app (recGraph (succ β) (fun x y => x ∈ y) vRankStep) β)))
  congr 1
  apply ext
  intro z
  have d1 : T₁ (fun (β : V) => pow (app (recGraph (succ α) (fun x y => x ∈ y) vRankStep) β)) := by
    definable
  have d2 : T₁ (fun (β : V) => pow (app (recGraph (succ β) (fun x y => x ∈ y) vRankStep) β)) := by
    definable
  rw [mem_repl d1, mem_repl d2]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β, hβ, ?_⟩
    exact congrArg pow (vRank_rec_agree oα.succ (oα.mem hβ).succ
      (mem_succ.mpr (.inl hβ)) (self_mem_succ β))
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β, hβ, ?_⟩
    exact congrArg pow (vRank_rec_agree oα.succ (oα.mem hβ).succ
      (mem_succ.mpr (.inl hβ)) (self_mem_succ β)).symm

theorem mem_vRank_iff {α x : V} (oα : Ord α) :
    x ∈ vRank α ↔ ∃ β, β ∈ α ∧ x ⊆ vRank β := by
  rw [vRank_eq oα, mem_un]
  have d : T₁ (fun (β : V) => pow (vRank β)) := by definable
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨β, hβ, rfl⟩ := (mem_repl d).mp hy
    exact ⟨β, hβ, mem_pow.mp hxy⟩
  · rintro ⟨β, hβ, hsub⟩
    exact ⟨pow (vRank β), (mem_repl d).mpr ⟨β, hβ, rfl⟩, mem_pow.mpr hsub⟩

theorem vRank_sub_of_mem {α β : V} (oβ : Ord β) (h : α ∈ β) :
    vRank α ⊆ vRank β := by
  intro x hx
  obtain ⟨γ, hγ, hsub⟩ := (mem_vRank_iff (oβ.mem h)).mp hx
  exact (mem_vRank_iff oβ).mpr ⟨γ, oβ.mem_trans h hγ, hsub⟩

theorem vRank_sub_of_sub {α β : V} (oα : Ord α) (oβ : Ord β) (h : α ⊆ β) :
    vRank α ⊆ vRank β := by
  rcases (oα.subset_iff oβ).mp h with hlt | rfl
  · exact vRank_sub_of_mem oβ hlt
  · exact fun _ hx => hx

theorem vRank_mem_of_mem {α β : V} (oβ : Ord β) (h : α ∈ β) :
    vRank α ∈ vRank β :=
  (mem_vRank_iff oβ).mpr ⟨α, h, fun _ hx => hx⟩

theorem trans_vRank {α : V} (oα : Ord α) : TransSet (vRank α) := by
  refine oα.succ.induction (fun γ => TransSet (vRank γ)) (by definable) ?_ α (self_mem_succ α)
  intro γ hγ _ x hx y hy
  have oγ := oα.succ.mem hγ
  obtain ⟨β, hβ, hsub⟩ := (mem_vRank_iff oγ).mp hx
  exact vRank_sub_of_mem oγ hβ y (hsub y hy)

theorem ord_mem_vRank {α β : V} (oα : Ord α) (h : β ∈ α) : β ∈ vRank α := by
  have base : ∀ γ, γ ∈ α → γ ∈ vRank (succ γ) := by
    apply oα.induction (fun γ => γ ∈ vRank (succ γ)) (by definable)
    intro γ hγ ih
    have oγ := oα.mem hγ
    refine (mem_vRank_iff oγ.succ).mpr ⟨γ, self_mem_succ γ, ?_⟩
    intro δ hδ
    have oδ := oγ.mem hδ
    exact vRank_sub_of_sub oδ.succ oγ
      (fun u hu => by
        rcases mem_succ.mp hu with hu | rfl
        · exact oγ.mem_trans hδ hu
        · exact hδ)
      δ (ih δ hδ)
  have oβ := oα.mem h
  exact vRank_sub_of_sub oβ.succ oα
    (fun u hu => by
      rcases mem_succ.mp hu with hu | rfl
      · exact oα.mem_trans h hu
      · exact h)
    β (base β h)

theorem ord_not_mem_vRank_self {α : V} (oα : Ord α) : α ∉ vRank α := by
  refine oα.succ.induction (fun γ => γ ∉ vRank γ) (by definable) ?_ α (self_mem_succ α)
  intro γ hγ ih hmem
  have oγ := oα.succ.mem hγ
  obtain ⟨δ, hδ, hdsub⟩ := (mem_vRank_iff oγ).mp hmem
  exact ih δ hδ (hdsub δ hδ)

theorem exists_vRank (x : V) : ∃ α : V, Ord α ∧ x ∈ vRank α := by
  let T := hull x
  have hT : TransSet T := trans_hull x
  have hxT : x ∈ T := mem_own_hull x
  have wf : WFOn T (fun u v => u ∈ v) := mem_wfOn T
  have dr : D₂ (fun u v : V => u ∈ v) := by definable
  let r := rank T (fun u v => u ∈ v)
  have hall : ∀ y, y ∈ T → y ∈ vRank (succ (app r y)) := by
    apply wf.induction (fun y => y ∈ vRank (succ (app r y))) (by definable)
    intro y hy ih
    have ory : Ord (app r y) := wf.rankOrd dr hy
    refine (mem_vRank_iff ory.succ).mpr ⟨app r y, self_mem_succ _, ?_⟩
    intro z hz
    have hzT : z ∈ T := hT y hy z hz
    have hlt : app r z ∈ app r y := wf.rank_lt dr hzT hy hz
    have hsub : succ (app r z) ⊆ app r y := by
      intro u hu
      rcases mem_succ.mp hu with hu | rfl
      · exact ory.mem_trans hlt hu
      · exact hlt
    exact vRank_sub_of_sub (wf.rankOrd dr hzT).succ ory hsub z (ih z hzT hz)
  exact ⟨succ (app r x), (wf.rankOrd dr hxT).succ, hall x hxT⟩

theorem vRank_succ {α : V} (oα : Ord α) : vRank (succ α) = pow (vRank α) := by
  apply ext
  intro x
  rw [mem_vRank_iff oα.succ, mem_pow]
  constructor
  · rintro ⟨β, hβ, hsub⟩
    rcases mem_succ.mp hβ with hβ | rfl
    · exact fun y hy => vRank_sub_of_mem oα hβ y (hsub y hy)
    · exact hsub
  · intro hsub
    exact ⟨α, self_mem_succ α, hsub⟩

/-- Least ordinal `α` such that `x ∈ vRank α`. -/
def setRank (x : V) : V :=
  desc (fun α => Ord α ∧ x ∈ vRank α ∧ ∀ β, Ord β → x ∈ vRank β → α ⊆ β)

theorem setRank_df {Γ : Ctx V} {x : Γ.I → V} (dx : DT Γ x) :
    DT Γ (fun i => setRank (x i)) := by
  unfold setRank
  definable

theorem setRank_spec (x : V) :
    Ord (setRank x) ∧ x ∈ vRank (setRank x) ∧
    ∀ β, Ord β → x ∈ vRank β → setRank x ⊆ β := by
  obtain ⟨α, oα, hxα⟩ := exists_vRank x
  let S := sep (succ α) (fun (γ : V) => x ∈ vRank γ)
  have dS : D₁ (fun (γ : V) => x ∈ vRank γ) := by definable
  have hαS : α ∈ S := (mem_sep dS).mpr ⟨self_mem_succ α, hxα⟩
  obtain ⟨m, hmS, hmin⟩ := oα.succ.minimal (fun _ h => ((mem_sep dS).mp h).1) (neEmpty_of_mem hαS)
  obtain ⟨hmα, hxm⟩ := (mem_sep dS).mp hmS
  have om := oα.succ.mem hmα
  have hle : ∀ β, Ord β → x ∈ vRank β → m ⊆ β := by
    intro β oβ hxβ
    by_cases hβα : β ∈ succ α
    · exact hmin β ((mem_sep dS).mpr ⟨hβα, hxβ⟩)
    · exact fun u hu => oα.succ.of_not_mem oβ hβα u (oα.succ.mem_trans hmα hu)
  have eq : setRank x = m := by
    unfold setRank
    apply desc_eq ⟨om, hxm, hle⟩
    rintro γ ⟨oγ, hxγ, hγmin⟩
    exact ext fun u => ⟨hγmin m om hxm u, hle γ oγ hxγ u⟩
  rw [eq]
  exact ⟨om, hxm, hle⟩

theorem ord_bin {α β : V} (oα : Ord α) (oβ : Ord β) : Ord (bin α β) := by
  apply ord_un_of_ord_members
  intro x hx
  rcases mem_up.mp hx with rfl | rfl <;> assumption

theorem mem_bin_ord {α β γ : V} (oγ : Ord γ) (hα : α ∈ γ) (hβ : β ∈ γ) : bin α β ∈ γ := by
  rcases (oγ.mem hα).trichotomy (oγ.mem hβ) with h | rfl | h
  · have : bin α β = β := ext fun z => ⟨fun hz => (mem_bin.mp hz).elim ((oγ.mem hβ).mem_trans h) id,
      fun hz => mem_bin.mpr (.inr hz)⟩
    rw [this]; exact hβ
  · have : bin α α = α := ext fun z => ⟨fun hz => (mem_bin.mp hz).elim id id,
      fun hz => mem_bin.mpr (.inl hz)⟩
    rw [this]; exact hα
  · have : bin α β = α := ext fun z => ⟨fun hz => (mem_bin.mp hz).elim id ((oγ.mem hα).mem_trans h),
      fun hz => mem_bin.mpr (.inl hz)⟩
    rw [this]; exact hα

/-! ## 2. `ClosedLimit` ordinals and closure properties -/

/-- A limit ordinal above `ω` closed under `Height.bound` and `past`. -/
structure ClosedLimit (ζ : V) : Prop where
  ord : Ord ζ
  omega_mem : omega V ∈ ζ
  limit : ∀ α, α ∈ ζ → succ α ∈ ζ
  bound_closed : ∀ x, x ∈ vRank ζ → Height.bound x ∈ ζ
  past_closed : ∀ α, α ∈ ζ → past (up α α) ∈ ζ

section ClosedLimitProps
variable {ζ : V}

theorem ClosedLimit.pow_mem (cζ : ClosedLimit ζ) {x : V} (hx : x ∈ vRank ζ) : pow x ∈ vRank ζ := by
  obtain ⟨α, hα, hsub⟩ := (mem_vRank_iff cζ.ord).mp hx
  have h1 : pow x ⊆ vRank (succ α) := by
    intro y hy
    rw [vRank_succ (cζ.ord.mem hα), mem_pow]
    exact fun z hz => hsub z (mem_pow.mp hy z hz)
  exact (mem_vRank_iff cζ.ord).mpr ⟨succ α, cζ.limit α hα, h1⟩

theorem ClosedLimit.sub_mem (cζ : ClosedLimit ζ) {x y : V} (hx : x ∈ vRank ζ) (hsub : y ⊆ x) :
    y ∈ vRank ζ :=
  trans_vRank cζ.ord _ (cζ.pow_mem hx) _ (mem_pow.mpr hsub)

theorem ClosedLimit.empty_mem (cζ : ClosedLimit ζ) : (∅ : V) ∈ vRank ζ :=
  ord_mem_vRank cζ.ord (cζ.ord.mem_trans cζ.omega_mem empty_mem_omega)

theorem ClosedLimit.omega_vRank (cζ : ClosedLimit ζ) : omega V ∈ vRank ζ :=
  ord_mem_vRank cζ.ord cζ.omega_mem

theorem ClosedLimit.un_mem (cζ : ClosedLimit ζ) {x : V} (hx : x ∈ vRank ζ) : un x ∈ vRank ζ := by
  obtain ⟨α, hα, hsub⟩ := (mem_vRank_iff cζ.ord).mp hx
  refine (mem_vRank_iff cζ.ord).mpr ⟨α, hα, ?_⟩
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
  exact trans_vRank (cζ.ord.mem hα) y (hsub y hy) z hzy

theorem ClosedLimit.up_mem (cζ : ClosedLimit ζ) {x y : V} (hx : x ∈ vRank ζ) (hy : y ∈ vRank ζ) :
    up x y ∈ vRank ζ := by
  obtain ⟨α, hα, hsubα⟩ := (mem_vRank_iff cζ.ord).mp hx
  obtain ⟨β, hβ, hsubβ⟩ := (mem_vRank_iff cζ.ord).mp hy
  have oα := cζ.ord.mem hα
  have oβ := cζ.ord.mem hβ
  let γ := bin α β
  have hγ : γ ∈ ζ := mem_bin_ord cζ.ord hα hβ
  have oγ := cζ.ord.mem hγ
  refine (mem_vRank_iff cζ.ord).mpr ⟨succ γ, cζ.limit γ hγ, ?_⟩
  intro z hz
  rw [vRank_succ oγ, mem_pow]
  rcases mem_up.mp hz with rfl | rfl
  · exact fun u hu => vRank_sub_of_sub oα oγ (fun _ w => mem_bin.mpr (.inl w)) u (hsubα u hu)
  · exact fun u hu => vRank_sub_of_sub oβ oγ (fun _ w => mem_bin.mpr (.inr w)) u (hsubβ u hu)

theorem ClosedLimit.op_mem (cζ : ClosedLimit ζ) {x y : V} (hx : x ∈ vRank ζ) (hy : y ∈ vRank ζ) :
    op x y ∈ vRank ζ :=
  cζ.up_mem (cζ.up_mem hx hx) (cζ.up_mem hx hy)

theorem ClosedLimit.bin_mem (cζ : ClosedLimit ζ) {x y : V} (hx : x ∈ vRank ζ) (hy : y ∈ vRank ζ) :
    bin x y ∈ vRank ζ :=
  cζ.un_mem (cζ.up_mem hx hy)

theorem ClosedLimit.succ_mem (cζ : ClosedLimit ζ) {x : V} (hx : x ∈ vRank ζ) : succ x ∈ vRank ζ :=
  cζ.un_mem (cζ.up_mem hx (cζ.up_mem hx hx))

theorem ClosedLimit.sep_mem (cζ : ClosedLimit ζ) {a : V} {p : V → Prop} (dp : D₁ p)
    (ha : a ∈ vRank ζ) : sep a p ∈ vRank ζ :=
  cζ.sub_mem ha (fun _ hx => ((mem_sep dp).mp hx).1)

theorem ClosedLimit.cap_mem (cζ : ClosedLimit ζ) {a b : V} (ha : a ∈ vRank ζ) :
    cap a b ∈ vRank ζ :=
  cζ.sep_mem (by definable) ha

theorem ClosedLimit.diff_mem (cζ : ClosedLimit ζ) {a b : V} (ha : a ∈ vRank ζ) :
    diff a b ∈ vRank ζ :=
  cζ.sep_mem (by definable) ha

theorem ClosedLimit.funcs_mem (cζ : ClosedLimit ζ) {a b : V} (ha : a ∈ vRank ζ) (hb : b ∈ vRank ζ) :
    funcs a b ∈ vRank ζ :=
  cζ.sep_mem (by definable) (cζ.pow_mem (cζ.pow_mem (cζ.pow_mem (cζ.bin_mem ha hb))))

theorem ClosedLimit.graph_mem (cζ : ClosedLimit ζ) {a : V} {f : V → V} (df : T₁ f)
    (ha : a ∈ vRank ζ) (hb : ∃ b, b ∈ vRank ζ ∧ ∀ x, x ∈ a → f x ∈ b) :
    graph a f ∈ vRank ζ := by
  obtain ⟨b, hbM, hfb⟩ := hb
  have hf : graph a f ∈ funcs a b := mem_funcs.mpr (isFun_graph df hfb)
  exact trans_vRank cζ.ord _ (cζ.funcs_mem ha hbM) _ hf

theorem ClosedLimit.arena_mem (cζ : ClosedLimit ζ) {θ : V} (hθ : θ ∈ vRank ζ) :
    arena θ ∈ vRank ζ :=
  cζ.pow_mem (cζ.pow_mem (cζ.pow_mem (cζ.pow_mem (cζ.pow_mem (cζ.bin_mem hθ cζ.omega_vRank)))))

theorem ClosedLimit.ord_mem_iff (cζ : ClosedLimit ζ) {α : V} (oα : Ord α) :
    α ∈ vRank ζ ↔ α ∈ ζ := by
  constructor
  · intro h
    obtain ⟨β, hβ, hsub⟩ := (mem_vRank_iff cζ.ord).mp h
    rcases oα.trichotomy cζ.ord with hlt | rfl | hgt
    · exact hlt
    · exact (ord_not_mem_vRank_self cζ.ord h).elim
    · exact (ord_not_mem_vRank_self (cζ.ord.mem hβ) (hsub β (oα.mem_trans hgt hβ))).elim
  · exact ord_mem_vRank cζ.ord

theorem ClosedLimit.rank_mem_wf (cζ : ClosedLimit ζ) {a : V} {R : V → V → Prop} (dR : D₂ R)
    (wf : WFOn a R) (ha : a ∈ vRank ζ) : rank a R ∈ vRank ζ := by
  let r := sep (pow (pow a)) (fun z => ∃ x, x ∈ a ∧ ∃ y, y ∈ a ∧ z = op x y ∧ R x y)
  have dr_mem : ∀ x y, x ∈ a → y ∈ a → (op x y ∈ r ↔ R x y) := by
    intro x y hx hy
    unfold r
    rw [mem_sep (by definable)]
    constructor
    · rintro ⟨_, u, _, v, _, heq, hR⟩
      obtain ⟨rfl, rfl⟩ := op_inj heq
      exact hR
    · intro hR
      exact ⟨op_mem_pow hx hy, x, hx, y, hy, rfl, hR⟩
  have hr : r ∈ pow (pow (pow a)) :=
    mem_pow.mpr fun _ hz => ((mem_sep (by definable)).mp hz).1
  have eq_rk : rank a R = rank a (fun x y => op x y ∈ r) := by
    have wfr : WFOn a (fun x y => op x y ∈ r) :=
      wf.sub (fun _ h => h) (fun x hx y hy h => (dr_mem x y hx hy).mp h)
    have dRr : D₂ (fun x y => op x y ∈ r) := by definable
    have hval : ∀ x, x ∈ a → app (rank a R) x = app (rank a (fun u v => op u v ∈ r)) x := by
      apply wf.induction (fun x => app (rank a R) x = app (rank a (fun u v => op u v ∈ r)) x)
        (by definable)
      intro x hx ih
      apply ext
      intro b
      rw [wf.rank_mem_iff dR hx, wfr.rank_mem_iff dRr hx]
      constructor
      · rintro ⟨z, hz, hzx, hb⟩
        exact ⟨z, hz, (dr_mem z x hz hx).mpr hzx, ih z hz hzx ▸ hb⟩
      · rintro ⟨z, hz, hzx, hb⟩
        have hzx' := (dr_mem z x hz hx).mp hzx
        exact ⟨z, hz, hzx', (ih z hz hzx').symm ▸ hb⟩
    have hf1 : IsFun (rank a R) a (Height.bound a) := by
      refine ⟨?_, fun x hx => ?_⟩
      · apply ext
        intro z
        rw [mem_rank_graph dR, mem_graph (by definable)]
      · rw [hval x hx]
        have ho : Ord (Height.pointRank a r x) := by
          rw [Height.pointRank, ← hval x hx]
          exact wf.rankOrd dR hx
        exact Height.pointRank_lt hr hx ho
    have hf2 : IsFun (rank a (fun x y => op x y ∈ r)) a (Height.bound a) := by
      refine ⟨?_, fun x hx => ?_⟩
      · apply ext
        intro z
        rw [mem_rank_graph dRr, mem_graph (by definable)]
      · have ho : Ord (Height.pointRank a r x) := wfr.rankOrd dRr hx
        exact Height.pointRank_lt hr hx ho
    exact hf1.ext hf2 hval
  have hf : IsFun (rank a R) a (Height.bound a) := by
    refine ⟨?_, fun x hx => ?_⟩
    · apply ext
      intro z
      rw [mem_rank_graph dR, mem_graph (by definable)]
    · rw [eq_rk]
      have wfr : WFOn a (fun x y => op x y ∈ r) :=
        wf.sub (fun _ h => h) (fun x hx y hy h => (dr_mem x y hx hy).mp h)
      exact Height.pointRank_lt hr hx (wfr.rankOrd (by definable) hx)
  exact trans_vRank cζ.ord _
    (cζ.funcs_mem ha (ord_mem_vRank cζ.ord (cζ.bound_closed a ha))) _ (mem_funcs.mpr hf)

/-- Build a `ClosedLimit` ordinal strictly above `a` (and also closed under an extra definable
ordinal step `extra`). -/
theorem exists_closedLimit_above {a : V} (oa : Ord a)
    (extra : V → V) (dextra : T₁ extra) (oextra : ∀ β, Ord β → Ord (extra β)) :
    ∃ ζ : V, ClosedLimit ζ ∧ a ∈ ζ ∧ ∀ β, β ∈ ζ → extra β ∈ ζ := by
  let base0 := succ (bin a (omega V))
  have ob0 : Ord base0 := (ord_bin oa ord_omega).succ
  let step : V → V := fun β =>
    succ (bin (bin (bin β (un (repl β extra))) (past (up β β)))
      (un (repl (vRank β) Height.bound)))
  have dstep : T₁ step := by unfold step; definable
  have oextra_un : ∀ β, Ord β → Ord (un (repl β extra)) := by
    intro β oβ
    apply ord_un_of_ord_members
    intro y hy
    obtain ⟨γ, hγ, rfl⟩ := (mem_repl dextra).mp hy
    exact oextra γ (oβ.mem hγ)
  have obnd_un : ∀ (β : V), Ord (un (repl (vRank β) Height.bound)) := by
    intro β
    apply ord_un_of_ord_members
    intro y hy
    obtain ⟨x, _, rfl⟩ := (mem_repl (show T₁ (Height.bound (V := V)) by definable)).mp hy
    exact Height.ord_bound x
  have ostep : ∀ β, Ord β → Ord (step β) := by
    intro β oβ
    have opast : Ord (past (up β β)) :=
      (past_spec (fun _ h => exists_thin_above h) (up β β)).1
    exact (ord_bin (ord_bin (ord_bin oβ (oextra_un β oβ)) opast) (obnd_un β)).succ
  let f := omegaRec base0 step
  let ζ := un (repl (omega V) (app f))
  have df : T₁ (app f) := by definable
  have h0 : app f ∅ = base0 := omegaRec_zero dstep
  have hs : ∀ n, n ∈ omega V → app f (succ n) = step (app f n) :=
    fun _ hn => omegaRec_succ dstep hn
  have ho : ∀ n, n ∈ omega V → Ord (app f n) := by
    apply omega_induction (fun n => Ord (app f n)) (by definable)
    · rw [h0]; exact ob0
    · intro n hn ih; rw [hs n hn]; exact ostep _ ih
  have oζ : Ord ζ := by
    apply ord_un_of_ord_members
    intro x hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl df).mp hx
    exact ho n hn
  have sub_ζ : ∀ n, n ∈ omega V → app f n ⊆ ζ :=
    fun n hn x hx => mem_un.mpr ⟨app f n, (mem_repl df).mpr ⟨n, hn, rfl⟩, hx⟩
  have mem_step_self : ∀ β, Ord β → β ∈ step β := fun β oβ =>
    (ostep β oβ).subset_mem oβ (self_mem_succ _)
      (fun u hu => mem_bin.mpr (.inl (mem_bin.mpr (.inl (mem_bin.mpr (.inl hu))))))
  have fn_mem : ∀ n, n ∈ omega V → app f n ∈ ζ := fun n hn =>
    sub_ζ (succ n) (succ_mem_omega hn) _ (by rw [hs n hn]; exact mem_step_self _ (ho n hn))
  have base0_sub : base0 ⊆ ζ := h0 ▸ sub_ζ ∅ empty_mem_omega
  have haζ : a ∈ ζ := base0_sub a
    (ob0.subset_mem oa (self_mem_succ _) (fun u hu => mem_bin.mpr (.inl hu)))
  have hωζ : omega V ∈ ζ := base0_sub (omega V)
    (ob0.subset_mem ord_omega (self_mem_succ _) (fun u hu => mem_bin.mpr (.inr hu)))
  have hlim : ∀ α, α ∈ ζ → succ α ∈ ζ := by
    intro α hα
    obtain ⟨y, hy, hαy⟩ := mem_un.mp hα
    obtain ⟨n, hn, rfl⟩ := (mem_repl df).mp hy
    have hsucc : succ α ⊆ app f n := fun u hu => by
      rcases mem_succ.mp hu with hu | rfl
      · exact (ho n hn).mem_trans hαy hu
      · exact hαy
    exact oζ.subset_mem (oζ.mem hα).succ (fn_mem n hn) hsucc
  have hbound : ∀ x, x ∈ vRank ζ → Height.bound x ∈ ζ := by
    intro x hx
    obtain ⟨β, hβ, hsub⟩ := (mem_vRank_iff oζ).mp hx
    obtain ⟨y, hy, hβy⟩ := mem_un.mp hβ
    obtain ⟨n, hn, rfl⟩ := (mem_repl df).mp hy
    have hxv : x ∈ vRank (app f n) := (mem_vRank_iff (ho n hn)).mpr ⟨β, hβy, hsub⟩
    have hmem : Height.bound x ∈ app f (succ n) := by
      rw [hs n hn]
      have h1 : Height.bound x ⊆ un (repl (vRank (app f n)) Height.bound) := fun u hu =>
        mem_un.mpr ⟨Height.bound x, (mem_repl (by definable)).mpr ⟨x, hxv, rfl⟩, hu⟩
      exact (ostep _ (ho n hn)).subset_mem (Height.ord_bound x) (self_mem_succ _)
        (fun u hu => mem_bin.mpr (.inr (h1 u hu)))
    exact sub_ζ (succ n) (succ_mem_omega hn) _ hmem
  have hpast : ∀ α, α ∈ ζ → past (up α α) ∈ ζ := by
    intro α hα
    obtain ⟨y, hy, hαy⟩ := mem_un.mp hα
    obtain ⟨n, hn, rfl⟩ := (mem_repl df).mp hy
    have pα := past_spec (fun _ h => exists_thin_above h) (up α α)
    have pfn := past_spec (fun _ h => exists_thin_above h) (up (app f n) (app f n))
    have hle : past (up α α) ⊆ past (up (app f n) (app f n)) := by
      have hab : aboveSet (up α α) ∈ past (up (app f n) (app f n)) := by
        have oα := oζ.mem hα
        have hsub : aboveSet (up α α) ⊆ app f n := by
          intro u hu
          rcases mem_succ.mp hu with hu | rfl
          · obtain ⟨w, hw, huw⟩ := mem_un.mp hu
            have hw1 := ((mem_sep defOrd).mp hw).1
            rcases mem_up.mp hw1 with rfl | rfl <;> exact (ho n hn).mem_trans hαy huw
          · have : un (sep (up α α) Ord) = α := ext fun z => by
              rw [mem_un]
              constructor
              · rintro ⟨w, hw, hzw⟩
                rcases mem_up.mp ((mem_sep defOrd).mp hw).1 with rfl | rfl <;> exact hzw
              · intro hz
                exact ⟨α, (mem_sep defOrd).mpr ⟨mem_up.mpr (.inl rfl), oα⟩, hz⟩
            rw [this]; exact hαy
        exact pfn.1.subset_mem (ord_aboveSet _)
          (pfn.2.2 _ (ho n hn) (mem_up.mpr (.inl rfl))) hsub
      have hmin : ∀ (x : V), Ord x → Thin x → aboveSet (up α α) ∈ x → past (up α α) ⊆ x := by
        have hspec : ∃ (m : V), Ord m ∧ Thin m ∧ aboveSet (up α α) ∈ m ∧
            ∀ (x : V), Ord x → Thin x → aboveSet (up α α) ∈ x → m ⊆ x := by
          obtain ⟨h, oh, th, hi⟩ := exists_thin_above (ord_aboveSet (up α α))
          let P := fun (b : V) => Thin b ∧ aboveSet (up α α) ∈ b
          have dp : D₁ P := by unfold P; definable
          have mh : h ∈ sep (succ h) P := (mem_sep dp).mpr ⟨self_mem_succ _, th, hi⟩
          obtain ⟨m, hm, least⟩ := oh.succ.minimal
            (fun _ hx => ((mem_sep dp).mp hx).1) (neEmpty_of_mem mh)
          obtain ⟨bm, tm, im⟩ := (mem_sep dp).mp hm
          have om := oh.succ.mem bm
          refine ⟨m, om, tm, im, fun x ox tx ix => ?_⟩
          by_cases bx : x ∈ succ h
          · exact least x ((mem_sep dp).mpr ⟨bx, tx, ix⟩)
          · exact fun _ z => oh.succ.of_not_mem ox bx _ (oh.succ.mem_trans bm z)
        obtain ⟨m, hm⟩ := hspec
        have eq : past (up α α) = m := by
          unfold past
          exact desc_eq (x := m) hm (fun x ⟨ox, tx, ix, minx⟩ =>
            ext fun z => ⟨minx m hm.1 hm.2.1 hm.2.2.1 z, hm.2.2.2 x ox tx ix z⟩)
        rw [eq]; exact hm.2.2.2
      exact hmin _ pfn.1 pfn.2.1 hab
    have hmem : past (up (app f n) (app f n)) ∈ app f (succ n) := by
      rw [hs n hn]
      exact (ostep _ (ho n hn)).subset_mem pfn.1 (self_mem_succ _)
        (fun u hu => mem_bin.mpr (.inl (mem_bin.mpr (.inr hu))))
    exact sub_ζ (succ n) (succ_mem_omega hn) _
      ((ho (succ n) (succ_mem_omega hn)).subset_mem pα.1 hmem hle)
  have hextra : ∀ β, β ∈ ζ → extra β ∈ ζ := by
    intro β hβ
    obtain ⟨y, hy, hβy⟩ := mem_un.mp hβ
    obtain ⟨n, hn, rfl⟩ := (mem_repl df).mp hy
    have hmem : extra β ∈ app f (succ n) := by
      rw [hs n hn]
      have h1 : extra β ⊆ un (repl (app f n) extra) := fun u hu =>
        mem_un.mpr ⟨extra β, (mem_repl dextra).mpr ⟨β, hβy, rfl⟩, hu⟩
      exact (ostep _ (ho n hn)).subset_mem (oextra β (oζ.mem hβ)) (self_mem_succ _)
        (fun u hu => mem_bin.mpr (.inl (mem_bin.mpr (.inl (mem_bin.mpr (.inr (h1 u hu)))))))
    exact sub_ζ (succ n) (succ_mem_omega hn) _ hmem
  exact ⟨ζ, ⟨oζ, hωζ, hlim, hbound, hpast⟩, haζ, hextra⟩

end ClosedLimitProps

end
end Bk
