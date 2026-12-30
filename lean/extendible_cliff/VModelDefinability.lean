import VRankEmbeddings
import Ketonen
import Thin
import Action

/-!
# Uniform First-Order Definability on `V_κ` and `V_{κ+1}` (`IsVModel`)

This module develops the closure properties of `V_κ` and `V_{κ+1}` under `ClosedRank κ`,
and a reusable library of uniform `UP IsVModel` predicates for:
`∅`, `succ`, `cap`, `diff`, `omega`, `op x y ∈ g`, `funcs`, `less`, `Ultra`, `WFOn`,
`rank`, `KW`, `KRel`, `kRank`, `Thin`, `vRank`, `ClosedRank`, `TraceLaws`, `MoveLaws`,
`ListAt`, `movedSet`, and `Pass`.

Because `IsVModel M` covers BOTH `M = vRank κ` (`IsClosedV`) and `M = vRank (succ κ)`
(`IsClosedVSucc`), every `UP IsVModel` theorem transfers simultaneously across:
1. `q : vRank κ ≺ vRank κ` (used to verify `SmallRowGood` on witnesses from `TR2Minus κ`), and
2. `p : vRank (succ κ) ≺ vRank (succ H)` (the 1-extendible embedding).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

variable {V : Type} [ZF V]

/-! ## Section 1: `ClosedRank.rank_mem_vRank` and `IsVModel` Closure -/

theorem cap_left_sub (x y : V) : cap x y ⊆ x := fun _ h => (mem_cap.mp h).1

theorem ClosedRank.rank_mem_vRank {κ a : V} {R : V → V → Prop}
    (cκ : ClosedRank κ) (ha : a ∈ vRank κ) (d : D₂ R) (wf : WFOn a R) :
    rank a R ∈ vRank κ ∧ IsFun (rank a R) a κ := by
  have hfun : IsFun (rank a R) a κ :=
    wf.isFun_rank_bound d cκ.ord (fun s hs g hg hsurj =>
      cκ.no_surj_vRank a ha s hs g ⟨hg, hsurj⟩)
  have hsurj_pred : ∀ x, x ∈ a → ∀ y, y ∈ app (rank a R) x →
      ∃ z, z ∈ a ∧ app (rank a R) z = y := by
    refine wf.induction (fun x => ∀ y, y ∈ app (rank a R) x → ∃ z, z ∈ a ∧ app (rank a R) z = y)
      (by definable) ?_
    intro x hx ih y hy
    obtain ⟨z, hz, hrzx, rfl | hyz⟩ := (wf.rank_mem_iff d hx).mp hy
    · exact ⟨z, hz, rfl⟩
    · exact ih z hz hrzx y hyz
  let γ := un (repl a (fun x => succ (app (rank a R) x)))
  have hγ_mem : ∀ y, y ∈ γ ↔ ∃ x, x ∈ a ∧ (y = app (rank a R) x ∨ y ∈ app (rank a R) x) := by
    intro y
    rw [mem_un]
    constructor
    · rintro ⟨w, hw, hyw⟩
      obtain ⟨x, hx, rfl⟩ := (mem_repl (by definable)).mp hw
      exact ⟨x, hx, (mem_succ.mp hyw).symm⟩
    · rintro ⟨x, hx, h⟩
      refine ⟨succ (app (rank a R) x), (mem_repl (by definable)).mpr ⟨x, hx, rfl⟩,
        mem_succ.mpr h.symm⟩
  have hγ_surj : ∀ y, y ∈ γ → ∃ x, x ∈ a ∧ app (rank a R) x = y := by
    intro y hy
    obtain ⟨x, hx, rfl | hyx⟩ := (hγ_mem y).mp hy
    · exact ⟨x, hx, rfl⟩
    · exact hsurj_pred x hx y hyx
  have hγ_sub : γ ⊆ κ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hγ_surj y hy
    exact hfun.app hx
  have oγ : Ord γ := by
    refine ⟨?_, ?_⟩
    · intro y hy z hz
      obtain ⟨x, hx, rfl⟩ := hγ_surj y hy
      exact (hγ_mem z).mpr ⟨x, hx, .inr hz⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hγ_surj y hy
      exact (wf.rankOrd d hx).1
  have hfunγ : IsFun (rank a R) a γ :=
    ⟨hfun.1, fun x hx => (hγ_mem _).mpr ⟨x, hx, .inl rfl⟩⟩
  have hγ_ne : γ ≠ κ := by
    intro heq
    rw [heq] at hγ_surj
    exact cκ.no_surj_vRank a ha a (fun _ h => h) (rank a R) ⟨hfun, hγ_surj⟩
  have hγ_in : γ ∈ κ := oγ.mem_of_subset_ne cκ.ord hγ_sub hγ_ne
  have hcl := vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit
  have hγV : γ ∈ vRank κ := ord_mem_vRank cκ.ord hγ_in
  have hbinV : bin a γ ∈ vRank κ := vRank_limit_bin cκ.ord cκ.omega_mem cκ.limit ha hγV
  have hsub : rank a R ⊆ pow (pow (bin a γ)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hfunγ.mem.mp hz
    exact op_mem_pow (mem_bin.mpr (.inl hx)) (mem_bin.mpr (.inr (hfunγ.app hx)))
  exact ⟨hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hbinV)) hsub, hfun⟩

def IsClosedV (M : V) : Prop := ∃ κ, ClosedRank κ ∧ M = vRank κ
def IsClosedVSucc (M : V) : Prop := ∃ κ, ClosedRank κ ∧ M = vRank (succ κ)
def IsVModel (M : V) : Prop := IsClosedV M ∨ IsClosedVSucc M

def InBase (M x : V) : Prop :=
  ∃ κ, ClosedRank κ ∧ (M = vRank κ ∨ M = vRank (succ κ)) ∧ x ∈ vRank κ

theorem IsClosedV.toVModel {M : V} (h : IsClosedV M) : IsVModel M := .inl h
theorem IsClosedVSucc.toVModel {M : V} (h : IsClosedVSucc M) : IsVModel M := .inr h

theorem IsVModel.trans {M : V} (h : IsVModel M) : TransSet M := by
  rcases h with ⟨κ, cκ, rfl⟩ | ⟨κ, cκ, rfl⟩
  · exact trans_vRank cκ.ord
  · exact trans_vRank cκ.ord.succ

theorem IsVModel.sub_closed {M x y : V} (h : IsVModel M) (hx : x ∈ M) (hyx : y ⊆ x) : y ∈ M := by
  rcases h with ⟨κ, cκ, rfl⟩ | ⟨κ, cκ, rfl⟩
  · exact (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hx hyx
  · exact (mem_vRank_succ_iff cκ.ord).mpr fun z hz => ((mem_vRank_succ_iff cκ.ord).mp hx) z (hyx z hz)

theorem InBase.mem {M x : V} (h : InBase M x) : x ∈ M := by
  obtain ⟨κ, cκ, rfl | rfl, hx⟩ := h
  · exact hx
  · exact vRank_mono_mem cκ.ord.succ (self_mem_succ κ) x hx

theorem IsClosedV.inBase {M x : V} (h : IsClosedV M) (hx : x ∈ M) : InBase M x := by
  obtain ⟨κ, cκ, rfl⟩ := h
  exact ⟨κ, cκ, .inl rfl, hx⟩

theorem InBase.of_mem {M x y : V} (hM : IsVModel M) (hy : y ∈ M) (hxy : x ∈ y) : InBase M x := by
  rcases hM with ⟨κ, cκ, rfl⟩ | ⟨κ, cκ, rfl⟩
  · exact ⟨κ, cκ, .inl rfl, trans_vRank cκ.ord y hy x hxy⟩
  · exact ⟨κ, cκ, .inr rfl, ((mem_vRank_succ_iff cκ.ord).mp hy) x hxy⟩

theorem InBase.unique_rank {M x y : V} (hx : InBase M x) (hy : InBase M y) :
    ∃ κ, ClosedRank κ ∧ (M = vRank κ ∨ M = vRank (succ κ)) ∧ x ∈ vRank κ ∧ y ∈ vRank κ := by
  obtain ⟨κ₁, c₁, hM₁, hx₁⟩ := hx
  obtain ⟨κ₂, c₂, hM₂, hy₂⟩ := hy
  have hSame : κ₁ = κ₂ := by
    have hVeq : ∀ a b : V, Ord a → Ord b → vRank a = vRank b → a = b := by
      intro a b oa ob heq
      rcases oa.trichotomy ob with h | h | h
      · have hm := vRank_mem_vRank ob h; rw [heq] at hm; exact (mem_not_self _ hm).elim
      · exact h
      · have hm := vRank_mem_vRank oa h; rw [← heq] at hm; exact (mem_not_self _ hm).elim
    rcases hM₁ with rfl | rfl <;> rcases hM₂ with h | h
    · exact hVeq κ₁ κ₂ c₁.ord c₂.ord h
    · have := hVeq κ₁ (succ κ₂) c₁.ord c₂.ord.succ h
      exact (mem_not_self κ₁ (this ▸ c₁.limit κ₂ (this ▸ self_mem_succ κ₂))).elim
    · have := hVeq (succ κ₁) κ₂ c₁.ord.succ c₂.ord h
      exact (mem_not_self κ₂ (this.symm ▸ c₂.limit κ₁ (this.symm ▸ self_mem_succ κ₁))).elim
    · have hs := hVeq (succ κ₁) (succ κ₂) c₁.ord.succ c₂.ord.succ h
      rcases c₁.ord.trichotomy c₂.ord with h1 | h1 | h1
      · have hm : κ₂ ∈ succ κ₁ := hs ▸ self_mem_succ κ₂
        rcases mem_succ.mp hm with h2 | h2
        · exact (mem_not_self κ₁ (c₁.ord.mem_trans h2 h1)).elim
        · exact (mem_not_self κ₁ (h2 ▸ h1)).elim
      · exact h1
      · have hm : κ₁ ∈ succ κ₂ := hs.symm ▸ self_mem_succ κ₁
        rcases mem_succ.mp hm with h2 | h2
        · exact (mem_not_self κ₂ (c₂.ord.mem_trans h2 h1)).elim
        · exact (mem_not_self κ₂ (h2 ▸ h1)).elim
  subst hSame
  exact ⟨κ₁, c₁, hM₁, hx₁, hy₂⟩

theorem InBase.empty {M : V} (hM : IsVModel M) : InBase M ∅ := by
  rcases hM with ⟨κ, cκ, rfl⟩ | ⟨κ, cκ, rfl⟩
  · exact ⟨κ, cκ, .inl rfl, (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).1⟩
  · exact ⟨κ, cκ, .inr rfl, (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).1⟩

theorem InBase.omega {M : V} (hM : IsVModel M) : InBase M (omega V) := by
  rcases hM with ⟨κ, cκ, rfl⟩ | ⟨κ, cκ, rfl⟩
  · exact ⟨κ, cκ, .inl rfl, ord_mem_vRank cκ.ord cκ.omega_mem⟩
  · exact ⟨κ, cκ, .inr rfl, ord_mem_vRank cκ.ord cκ.omega_mem⟩

theorem InBase.pow {M x : V} (hx : InBase M x) : InBase M (pow x) := by
  obtain ⟨κ, cκ, hM, hxV⟩ := hx
  exact ⟨κ, cκ, hM, (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.1 hxV⟩

theorem InBase.up {M x y : V} (hx : InBase M x) (hy : InBase M y) : InBase M (up x y) := by
  obtain ⟨κ, cκ, hM, hxV, hyV⟩ := InBase.unique_rank hx hy
  exact ⟨κ, cκ, hM, (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.1 hxV hyV⟩

theorem InBase.op {M x y : V} (hx : InBase M x) (hy : InBase M y) : InBase M (op x y) := by
  obtain ⟨κ, cκ, hM, hxV, hyV⟩ := InBase.unique_rank hx hy
  exact ⟨κ, cκ, hM, vRank_limit_op cκ.ord cκ.omega_mem cκ.limit hxV hyV⟩

theorem InBase.un {M x : V} (hx : InBase M x) : InBase M (un x) := by
  obtain ⟨κ, cκ, hM, hxV⟩ := hx
  exact ⟨κ, cκ, hM, (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.1 hxV⟩

theorem InBase.bin {M x y : V} (hx : InBase M x) (hy : InBase M y) : InBase M (bin x y) := by
  obtain ⟨κ, cκ, hM, hxV, hyV⟩ := InBase.unique_rank hx hy
  exact ⟨κ, cκ, hM, vRank_limit_bin cκ.ord cκ.omega_mem cκ.limit hxV hyV⟩

theorem InBase.succ {M x : V} (hx : InBase M x) : InBase M (succ x) :=
  hx.bin (hx.up hx)

theorem InBase.sub {M x y : V} (hx : InBase M x) (hyx : y ⊆ x) : InBase M y := by
  obtain ⟨κ, cκ, hM, hxV⟩ := hx
  exact ⟨κ, cκ, hM, (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hxV hyx⟩

theorem InBase.cap {M x y : V} (hx : InBase M x) : InBase M (cap x y) :=
  hx.sub (cap_left_sub x y)

theorem InBase.diff {M x y : V} (hx : InBase M x) : InBase M (diff x y) :=
  hx.sub (fun _ h => (mem_diff.mp h).1)

theorem InBase.funcs {M a b : V} (ha : InBase M a) (hb : InBase M b) : InBase M (funcs a b) := by
  obtain ⟨κ, cκ, hM, haV, hbV⟩ := InBase.unique_rank ha hb
  exact ⟨κ, cκ, hM, vRank_limit_funcs cκ.ord cκ.omega_mem cκ.limit haV hbV⟩

theorem InBase.vRank_of_ord {M α : V} (hα : InBase M α) (oα : Ord α) : InBase M (vRank α) := by
  obtain ⟨κ, cκ, hM, hαV⟩ := hα
  exact ⟨κ, cκ, hM, vRank_mem_vRank cκ.ord (ord_of_mem_vRank cκ.ord oα hαV)⟩

theorem InBase.rank_of_wf {M a : V} {R : V → V → Prop}
    (ha : InBase M a) (d : D₂ R) (wf : WFOn a R) : InBase M (rank a R) := by
  obtain ⟨κ, cκ, hM, haV⟩ := ha
  exact ⟨κ, cκ, hM, (cκ.rank_mem_vRank haV d wf).1⟩

theorem InBase.fun_inBase {M f a b : V} (ha : InBase M a) (hb : InBase M b)
    (hf : IsFun f a b) : InBase M f :=
  (ha.bin hb).pow.pow.sub fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hf.mem.mp hz
    exact op_mem_pow (mem_bin.mpr (.inl hx)) (mem_bin.mpr (.inr (hf.app hx)))

theorem IsVModel.val_mem {M g x y : V} (hM : IsVModel M) (hg : g ∈ M) (hop : op x y ∈ g) : y ∈ M :=
  hM.trans _ (hM.trans _ (hM.trans _ hg _ hop) _ (mem_up.mpr (.inr rfl))) _ (mem_up.mpr (.inr rfl))

/-! ## Section 2: 3-Variable `UP.emb3` and Basic Relational `UP` LEGO Bricks -/

theorem UP.emb3 {C : V → Prop} {p : V → V → V → V → Prop}
    (hp : UP C (Ctx.nil V).more.more.more (fun M i => p M i.1.1.2 i.1.2 i.2))
    {M N e x y z : V} (hCM : C M) (hCN : C N) (ee : ElemEmb M N e)
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    p M x y z ↔ p N (app e x) (app e y) (app e z) := by
  let v : (Ctx.nil V).more.more.more.I → Fin 3 → V := fun i k =>
    match k with | ⟨0, _⟩ => i.1.1.2 | ⟨1, _⟩ => i.1.2 | ⟨2, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, h1, rfl⟩)
    · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
    · rcases h1 with rfl | ⟨_, h2, rfl⟩
      · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
      · rcases h2 with rfl | ⟨_, h3, _⟩
        · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
        · exact h3.elim
  obtain ⟨φ, hφ⟩ := hp.compile hn
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more) ((((), x), y), z) :=
    (((InM.nil M ()).more hx).more hy).more hz
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more) ((((), app e x), app e y), app e z) :=
    (((InM.nil N ()).more (ee.1.app hx)).more (ee.1.app hy)).more (ee.1.app hz)
  have h1 := hφ M hCM ((((), x), y), z) hiM
  have h2 := hφ N hCN ((((), app e x), app e y), app e z) hiN
  have hvM : ∀ k, v ((((), x), y), z) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz
  have h3 := ee.2 φ (v ((((), x), y), z)) hvM
  have hfun : (fun k => app e (v ((((), x), y), z) k)) = v ((((), app e x), app e y), app e z) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

theorem UP.isEmpty {C : V → Prop} (hCT : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {z : V → Γ.I → V} (dz : UT C Γ z) :
    UP C Γ (fun M i => z M i = ∅) :=
  .congr (.all (p := fun M i w => w ∉ z M i) (.neg (.mem .last dz.old))) (fun M hM i hi => by
    constructor
    · intro h; apply ext; intro w
      exact ⟨fun hw => (h w (hCT M hM _ (dz.inM hM hi) w hw) hw).elim,
             fun hw => (not_mem_empty w hw).elim⟩
    · intro heq w _ hw; exact not_mem_empty w (heq ▸ hw))

theorem UP.isSucc {C : V → Prop} (hCT : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {x z : V → Γ.I → V} (dx : UT C Γ x) (dz : UT C Γ z) :
    UP C Γ (fun M i => z M i = succ (x M i)) :=
  .congr (.all (.iff (.mem .last dz.old) (.or (.mem .last dx.old) (.eq .last dx.old))))
    (fun M hM i hi => by
      have hxM := dx.inM hM hi
      have hzM := dz.inM hM hi
      constructor
      · intro h; apply ext; intro w; rw [mem_succ]
        by_cases hwM : w ∈ M
        · exact h w hwM
        · constructor
          · intro hwz; exact (hwM (hCT M hM _ hzM w hwz)).elim
          · rintro (hwx | rfl)
            · exact (hwM (hCT M hM _ hxM w hwx)).elim
            · exact (hwM hxM).elim
      · intro heq w _; rw [heq]; exact mem_succ)

theorem UP.isCap {C : V → Prop} (hCT : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {x y z : V → Γ.I → V}
    (dx : UT C Γ x) (dy : UT C Γ y) (dz : UT C Γ z) :
    UP C Γ (fun M i => z M i = cap (x M i) (y M i)) :=
  .congr (.all (.iff (.mem .last dz.old) (.and (.mem .last dx.old) (.mem .last dy.old))))
    (fun M hM i hi => by
      have hxM := dx.inM hM hi
      have hzM := dz.inM hM hi
      constructor
      · intro h; apply ext; intro w; rw [mem_cap]
        by_cases hwM : w ∈ M
        · exact h w hwM
        · constructor
          · intro hwz; exact (hwM (hCT M hM _ hzM w hwz)).elim
          · rintro ⟨hwx, _⟩; exact (hwM (hCT M hM _ hxM w hwx)).elim
      · intro heq w _; rw [heq]; exact mem_cap)

theorem UP.isDiff {C : V → Prop} (hCT : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {x y z : V → Γ.I → V}
    (dx : UT C Γ x) (dy : UT C Γ y) (dz : UT C Γ z) :
    UP C Γ (fun M i => z M i = diff (x M i) (y M i)) :=
  .congr (.all (.iff (.mem .last dz.old) (.and (.mem .last dx.old) (.neg (.mem .last dy.old)))))
    (fun M hM i hi => by
      have hxM := dx.inM hM hi
      have hzM := dz.inM hM hi
      constructor
      · intro h; apply ext; intro w; rw [mem_diff]
        by_cases hwM : w ∈ M
        · exact h w hwM
        · constructor
          · intro hwz; exact (hwM (hCT M hM _ hzM w hwz)).elim
          · rintro ⟨hwx, _⟩; exact (hwM (hCT M hM _ hxM w hwx)).elim
      · intro heq w _; rw [heq]; exact mem_diff)

theorem UP.opMem {C : V → Prop} (hCT : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {x y g : V → Γ.I → V}
    (dx : UT C Γ x) (dy : UT C Γ y) (dg : UT C Γ g) :
    UP C Γ (fun M i => op (x M i) (y M i) ∈ g M i) := by
  have dP : UP C Γ (fun M i => ∃ p, p ∈ g M i ∧ p = op (x M i) (y M i)) :=
    UP.bex hCT dg (UP.isOp hCT dx.old dy.old .last)
  exact .congr dP (fun _ _ _ _ => ⟨fun ⟨_, hp, h⟩ => h ▸ hp, fun h => ⟨_, h, rfl⟩⟩)

theorem UP.isOmega {C : V → Prop} (hCT : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {z : V → Γ.I → V} (dz : UT C Γ z) :
    UP C Γ (fun M i => z M i = omega V) := by
  let P : V → Γ.I → Prop := fun M i =>
    Ord (z M i) ∧
    (∃ e, e ∈ z M i ∧ e = ∅) ∧
    (∀ n, n ∈ z M i → ∃ s, s ∈ z M i ∧ s = succ n) ∧
    (∀ n, n ∈ z M i → n = ∅ ∨ ∃ m, m ∈ z M i ∧ n = succ m)
  have dP : UP C Γ P :=
    .and (UP.ord hCT dz)
      (.and (UP.bex hCT dz (UP.isEmpty hCT .last))
        (.and (UP.ball hCT dz (UP.bex hCT dz.old (UP.isSucc hCT UT.last.old .last)))
          (UP.ball hCT dz (.or (UP.isEmpty hCT .last)
            (UP.bex hCT dz.old (UP.isSucc hCT .last UT.last.old))))))
  refine .congr dP (fun M _ i _ => ?_)
  constructor
  · rintro ⟨oz, ⟨_, hez, rfl⟩, hsucc, hpred⟩
    have hω_sub : omega V ⊆ z M i :=
      omega_induction (fun n => n ∈ z M i) (by definable) hez fun n _ hn => by
        obtain ⟨_, hs, rfl⟩ := hsucc n hn; exact hs
    rcases oz.trichotomy ord_omega with hlt | heq | hgt
    · exact (mem_not_self (z M i) (hω_sub (z M i) hlt)).elim
    · exact heq
    · rcases hpred (omega V) hgt with h0 | ⟨m, hm, hmeq⟩
      · exact (not_mem_empty ∅ (h0 ▸ empty_mem_omega)).elim
      · have hmω : m ∈ omega V := hmeq ▸ self_mem_succ m
        exact (mem_not_self (omega V) (hmeq ▸ succ_mem_omega hmω)).elim
  · intro heq; dsimp only [P]; rw [heq]
    refine ⟨ord_omega, ⟨∅, empty_mem_omega, rfl⟩,
      fun n hn => ⟨succ n, succ_mem_omega hn, rfl⟩,
      fun n hn => ?_⟩
    rcases omega_zero_or_succ hn with rfl | ⟨m, hm, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨m, hm, rfl⟩

/-- Relational `funcs`: `∀ f ∈ M, f ∈ z ↔ IsFun f a b`. Exact whenever `funcs a b ⊆ M`. -/
def IsFuncsRel (M a b z : V) : Prop :=
  ∀ f, f ∈ M → (f ∈ z ↔ IsFun f a b)

theorem UP.isFuncsRel {C : V → Prop} (hCT : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {a b z : V → Γ.I → V}
    (da : UT C Γ a) (db : UT C Γ b) (dz : UT C Γ z) :
    UP C Γ (fun M i => IsFuncsRel M (a M i) (b M i) (z M i)) :=
  .all (.iff (.mem .last dz.old) (UP.isFun hCT .last da.old db.old))

theorem isFuncsRel_iff {M a b z : V} (hM : TransSet M) (hz : z ∈ M)
    (hsub : funcs a b ⊆ M) : IsFuncsRel M a b z ↔ z = funcs a b := by
  constructor
  · intro h; apply ext; intro f; rw [mem_funcs]
    by_cases hfM : f ∈ M
    · exact h f hfM
    · exact ⟨fun hfz => (hfM (hM z hz f hfz)).elim,
             fun hfun => (hfM (hsub f (mem_funcs.mpr hfun))).elim⟩
  · rintro rfl f _; exact mem_funcs

/-- Relational `less a f g`: exact whenever `IsFun f a b` and `IsFun g a b`. -/
def IsLessRel (M a f g z : V) : Prop :=
  ∀ x, x ∈ M → (x ∈ z ↔ x ∈ a ∧ ∃ u, u ∈ M ∧ ∃ v, v ∈ M ∧ op x u ∈ f ∧ op x v ∈ g ∧ u ∈ v)

theorem UP.isLessRel {C : V → Prop} (hCT : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {a f g z : V → Γ.I → V}
    (da : UT C Γ a) (df : UT C Γ f) (dg : UT C Γ g) (dz : UT C Γ z) :
    UP C Γ (fun M i => IsLessRel M (a M i) (f M i) (g M i) (z M i)) :=
  .all (.iff (.mem .last dz.old)
    (.and (.mem .last da.old)
      (.ex (.ex (.and (UP.opMem hCT UT.last.old.old UT.last.old df.old.old.old)
        (.and (UP.opMem hCT UT.last.old.old .last dg.old.old.old)
          (.mem UT.last.old .last)))))))

theorem isLessRel_iff {M a b f g z : V} (hM : TransSet M)
    (ha : a ∈ M) (hfM : f ∈ M) (hgM : g ∈ M) (hz : z ∈ M)
    (hf : IsFun f a b) (hg : IsFun g a b) :
    IsLessRel M a f g z ↔ z = less a f g := by
  have hvalM : ∀ {h x y : V}, h ∈ M → op x y ∈ h → y ∈ M := fun hh hop =>
    hM _ (hM _ (hM _ hh _ hop) _ (mem_up.mpr (.inr rfl))) _ (mem_up.mpr (.inr rfl))
  constructor
  · intro h; apply ext; intro x; rw [mem_less]
    by_cases hxM : x ∈ M
    · rw [h x hxM]
      constructor
      · rintro ⟨hxa, u, _, v, _, hfu, hgv, huv⟩
        have hu : u = app f x := (hf.op_mem.mp hfu).2
        have hv : v = app g x := (hg.op_mem.mp hgv).2
        exact ⟨hxa, hu ▸ hv ▸ huv⟩
      · rintro ⟨hxa, hlt⟩
        have hfu : op x (app f x) ∈ f := hf.op_mem.mpr ⟨hxa, rfl⟩
        have hgv : op x (app g x) ∈ g := hg.op_mem.mpr ⟨hxa, rfl⟩
        exact ⟨hxa, app f x, hvalM hfM hfu, app g x, hvalM hgM hgv, hfu, hgv, hlt⟩
    · exact ⟨fun hxz => (hxM (hM z hz x hxz)).elim,
             fun ⟨hxa, _⟩ => (hxM (hM a ha x hxa)).elim⟩
  · rintro rfl x _
    rw [mem_less]
    constructor
    · rintro ⟨hxa, hlt⟩
      have hfu : op x (app f x) ∈ f := hf.op_mem.mpr ⟨hxa, rfl⟩
      have hgv : op x (app g x) ∈ g := hg.op_mem.mpr ⟨hxa, rfl⟩
      exact ⟨hxa, app f x, hvalM hfM hfu, app g x, hvalM hgM hgv, hfu, hgv, hlt⟩
    · rintro ⟨hxa, u, _, v, _, hfu, hgv, huv⟩
      have hu : u = app f x := (hf.op_mem.mp hfu).2
      have hv : v = app g x := (hg.op_mem.mp hgv).2
      exact ⟨hxa, hu ▸ hv ▸ huv⟩

/-- Relational `Ultra a D`: exact on any transitive subset-closed `M` with `a ∈ M`. -/
def UltraM (M a D : V) : Prop :=
  (∀ A, A ∈ D → A ⊆ a) ∧
  a ∈ D ∧
  (∀ A, A ∈ M → A ⊆ a → ∀ B, B ∈ M → B ⊆ a → ∀ C, C ∈ M → C = cap A B → (C ∈ D ↔ A ∈ D ∧ B ∈ D)) ∧
  (∀ A, A ∈ M → A ⊆ a → ∀ C, C ∈ M → C = diff a A → (C ∈ D ↔ A ∉ D))

theorem UP.ultraM {C : V → Prop} (hCT : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {a D : V → Γ.I → V} (da : UT C Γ a) (dD : UT C Γ D) :
    UP C Γ (fun M i => UltraM M (a M i) (D M i)) :=
  .and (UP.ball hCT dD (UT.sub hCT .last da.old))
    (.and (.mem da dD)
      (.and (.all (.imp (UT.sub hCT .last da.old)
        (.all (.imp (UT.sub hCT .last da.old.old)
          (.all (.imp (UP.isCap hCT UT.last.old.old UT.last.old .last)
            (.iff (.mem .last dD.old.old.old)
              (.and (.mem UT.last.old.old dD.old.old.old) (.mem UT.last.old dD.old.old.old)))))))))
        (.all (.imp (UT.sub hCT .last da.old)
          (.all (.imp (UP.isDiff hCT da.old.old UT.last.old .last)
            (.iff (.mem .last dD.old.old) (.neg (.mem UT.last.old dD.old.old)))))))))

theorem ultraM_iff {M a D : V} (hM : IsVModel M) (ha : a ∈ M) :
    UltraM M a D ↔ Ultra a D := by
  constructor
  · rintro ⟨hsub, hfull, hcap, hdiff⟩
    refine ⟨fun A hA => mem_pow.mpr (hsub A hA), hfull, ?_, ?_⟩
    · intro A B hA hB
      exact hcap A (hM.sub_closed ha hA) hA B (hM.sub_closed ha hB) hB
        (cap A B) (hM.sub_closed ha (fun z hz => hA z (mem_cap.mp hz).1)) rfl
    · intro A hA
      exact hdiff A (hM.sub_closed ha hA) hA
        (diff a A) (hM.sub_closed ha (fun z hz => (mem_diff.mp hz).1)) rfl
  · intro u
    refine ⟨fun A hA => u.sub_of_mem hA, u.full, ?_, ?_⟩
    · intro A _ hA B _ hB C _ hC; rw [hC]; exact u.cap_iff hA hB
    · intro A _ hA C _ hC; rw [hC]; exact u.diff_iff hA

/-- `WFOn a R` inside `M`: exact on any transitive subset-closed `M` with `a ∈ M`. -/
theorem UP.wfOn {C : V → Prop} (hCT : ∀ M, C M → TransSet M)
    (hCS : ∀ M, C M → ∀ x y, x ∈ M → y ⊆ x → y ∈ M)
    {Γ : Ctx V} {a : V → Γ.I → V} {R : V → Γ.I → V → V → Prop}
    (da : UT C Γ a)
    (dR : UP C Γ.more.more (fun M i => R M i.1.1 i.1.2 i.2)) :
    UP C Γ (fun M i => WFOn (a M i) (R M i)) := by
  let P : V → Γ.I → Prop := fun M i =>
    ∀ Y, Y ∈ M → Y ⊆ a M i → (∃ x, x ∈ Y ∧ x = x) →
      ∃ m, m ∈ Y ∧ ∀ y, y ∈ Y → ¬ R M i y m
  have dR' : UP C Γ.more.more.more (fun M i => R M i.1.1.1 i.2 i.1.2) :=
    dR.move (f := fun i : Γ.more.more.more.I => ((i.1.1.1, i.2), i.1.2))
      (by rintro _ (rfl | ⟨_, h, rfl⟩)
          · exact .inr ⟨_, .inl rfl, rfl⟩
          · rcases h with rfl | ⟨_, h2, rfl⟩
            · exact .inl rfl
            · exact .inr ⟨_, .inr ⟨_, .inr ⟨_, h2, rfl⟩, rfl⟩, rfl⟩)
  have dP : UP C Γ P :=
    .all (.imp (UT.sub hCT .last da.old)
      (.imp (UP.bex hCT .last (.eq .last .last))
        (UP.bex hCT .last (UP.ball hCT UT.last.old (.neg dR')))))
  refine .congr dP (fun M hM i hi => ?_)
  constructor
  · intro h Y hYa hne
    obtain ⟨x, hx⟩ := exists_mem hne
    exact h Y (hCS M hM _ Y (da.inM hM hi) hYa) hYa ⟨x, hx, rfl⟩
  · intro h Y _ hYa ⟨x, hx, _⟩
    exact h Y hYa (neEmpty_of_mem hx)

/-- Relational rank function equation `IsRankFunM M a R g`. -/
def IsRankFunM (M a : V) (R : V → V → Prop) (g : V) : Prop :=
  (∀ z, z ∈ g → ∃ x, x ∈ a ∧ ∃ y, y ∈ M ∧ z = op x y) ∧
  (∀ x, x ∈ a → ∃ y, y ∈ M ∧ op x y ∈ g ∧ ∀ y', y' ∈ M → op x y' ∈ g → y' = y) ∧
  (∀ x, x ∈ a → ∀ y, y ∈ M → op x y ∈ g →
    ∀ b, b ∈ M → (b ∈ y ↔ ∃ z, z ∈ a ∧ R z x ∧ ∃ w, w ∈ M ∧ op z w ∈ g ∧ (b = w ∨ b ∈ w)))

theorem UP.isRankFunM {C : V → Prop} (hCT : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {a g : V → Γ.I → V} {R : V → Γ.I → V → V → Prop}
    (da : UT C Γ a) (dg : UT C Γ g)
    (dR : UP C Γ.more.more (fun M i => R M i.1.1 i.1.2 i.2)) :
    UP C Γ (fun M i => IsRankFunM M (a M i) (R M i) (g M i)) := by
  have d1 : UP C Γ (fun M i => ∀ z, z ∈ g M i → ∃ x, x ∈ a M i ∧ ∃ y, y ∈ M ∧ z = op x y) :=
    UP.ball hCT dg (UP.bex hCT da.old (.ex (UP.isOp hCT UT.last.old .last UT.last.old.old)))
  have d2 : UP C Γ (fun M i => ∀ x, x ∈ a M i → ∃ y, y ∈ M ∧ op x y ∈ g M i ∧
      ∀ y', y' ∈ M → op x y' ∈ g M i → y' = y) :=
    UP.ball hCT da (.ex (.and (UP.opMem hCT UT.last.old .last dg.old.old)
      (.all (.imp (UP.opMem hCT UT.last.old.old .last dg.old.old.old) (.eq .last UT.last.old)))))
  have dR' : UP C Γ.more.more.more.more (fun M i => R M i.1.1.1.1 i.2 i.1.1.1.2) :=
    dR.move (f := fun i : Γ.more.more.more.more.I => ((i.1.1.1.1, i.2), i.1.1.1.2))
      (by rintro _ (rfl | ⟨_, h, rfl⟩)
          · exact .inr ⟨_, .inr ⟨_, .inr ⟨_, .inl rfl, rfl⟩, rfl⟩, rfl⟩
          · rcases h with rfl | ⟨_, h2, rfl⟩
            · exact .inl rfl
            · exact .inr ⟨_, .inr ⟨_, .inr ⟨_, .inr ⟨_, h2, rfl⟩, rfl⟩, rfl⟩, rfl⟩)
  have d3 : UP C Γ (fun M i => ∀ x, x ∈ a M i → ∀ y, y ∈ M → op x y ∈ g M i →
      ∀ b, b ∈ M → (b ∈ y ↔ ∃ z, z ∈ a M i ∧ R M i z x ∧
        ∃ w, w ∈ M ∧ op z w ∈ g M i ∧ (b = w ∨ b ∈ w))) :=
    UP.ball hCT da (.all (.imp (UP.opMem hCT UT.last.old .last dg.old.old)
      (.all (.iff (.mem .last UT.last.old)
        (UP.bex hCT da.old.old.old (.and dR'
          (.ex (.and (UP.opMem hCT UT.last.old .last dg.old.old.old.old.old)
            (.or (.eq UT.last.old.old .last) (.mem UT.last.old.old .last))))))))))
  exact .and d1 (.and d2 d3)

theorem isRankFunM_iff {M a g : V} {R : V → V → Prop}
    (hM : TransSet M) (_ha : a ∈ M) (hg : g ∈ M)
    (d : D₂ R) (wf : WFOn a R) (hrM : rank a R ∈ M) :
    IsRankFunM M a R g ↔ g = rank a R := by
  have hvalM : ∀ {h x y : V}, h ∈ M → op x y ∈ h → y ∈ M := fun hh hop =>
    hM _ (hM _ (hM _ hh _ hop) _ (mem_up.mpr (.inr rfl))) _ (mem_up.mpr (.inr rfl))
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hEq : ∀ x, x ∈ a → ∀ y, y ∈ M → op x y ∈ g → y = app (rank a R) x := by
      refine wf.induction (fun x => ∀ y, y ∈ M → op x y ∈ g → y = app (rank a R) x)
        (by definable) ?_
      intro x hx ih y hyM hxy
      apply ext; intro b
      rw [wf.rank_mem_iff d hx]
      by_cases hbM : b ∈ M
      · rw [h3 x hx y hyM hxy b hbM]
        constructor
        · rintro ⟨z, hz, hrzx, w, hwM, hzw, hbw⟩
          have hw_eq := ih z hz hrzx w hwM hzw
          exact ⟨z, hz, hrzx, hw_eq ▸ hbw⟩
        · rintro ⟨z, hz, hrzx, hbw⟩
          obtain ⟨w, hwM, hzw, _⟩ := h2 z hz
          have hw_eq := ih z hz hrzx w hwM hzw
          exact ⟨z, hz, hrzx, w, hwM, hzw, hw_eq.symm ▸ hbw⟩
      · constructor
        · intro hby; exact (hbM (hM y hyM b hby)).elim
        · rintro ⟨z, hz, _, hbw⟩
          have hrzM : app (rank a R) z ∈ M := hvalM hrM ((op_mem_rank d).mpr ⟨hz, rfl⟩)
          rcases hbw with rfl | hb
          · exact (hbM hrzM).elim
          · exact (hbM (hM _ hrzM b hb)).elim
    apply ext; intro z
    rw [mem_rank_graph d]
    constructor
    · intro hzg
      obtain ⟨x, hx, y, hyM, rfl⟩ := h1 z hzg
      exact ⟨x, hx, congrArg (op x) (hEq x hx y hyM hzg)⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hyM, hxy, _⟩ := h2 x hx
      rw [← hEq x hx y hyM hxy]; exact hxy
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := (mem_rank_graph d).mp hz
      exact ⟨x, hx, app (rank a R) x, hvalM hrM hz, rfl⟩
    · intro x hx
      have hop : op x (app (rank a R) x) ∈ rank a R := (op_mem_rank d).mpr ⟨hx, rfl⟩
      refine ⟨app (rank a R) x, hvalM hrM hop, hop, fun y' _ hy' => ((op_mem_rank d).mp hy').2⟩
    · intro x hx y _ hxy b _
      have hy_eq : y = app (rank a R) x := ((op_mem_rank d).mp hxy).2
      rw [hy_eq, wf.rank_mem_iff d hx]
      constructor
      · rintro ⟨z, hz, hrzx, hbw⟩
        have hop : op z (app (rank a R) z) ∈ rank a R := (op_mem_rank d).mpr ⟨hz, rfl⟩
        exact ⟨z, hz, hrzx, app (rank a R) z, hvalM hrM hop, hop, hbw⟩
      · rintro ⟨z, hz, hrzx, w, _, hzw, hbw⟩
        have hw_eq : w = app (rank a R) z := ((op_mem_rank d).mp hzw).2
        exact ⟨z, hz, hrzx, hw_eq ▸ hbw⟩

/-! ## Section 3: `KW`, `KRel`, `kRank`, `Thin`, `vRank`, `ClosedRank` in `UP IsVModel` -/

/-- Uniform relational predicate for `D ∈ KW h a` (exact when `InBase M h`, `InBase M a`). -/
def InKWM (M h a D : V) : Prop :=
  UltraM M a D ∧
  ∃ F, F ∈ M ∧ IsFuncsRel M a h F ∧
    WFOn F (fun f g => ∃ L, L ∈ M ∧ IsLessRel M a f g L ∧ L ∈ D) ∧
    (a ∈ h → ∃ rk, rk ∈ M ∧
      IsRankFunM M F (fun f g => ∃ L, L ∈ M ∧ IsLessRel M a f g L ∧ L ∈ D) rk ∧
      ∀ f, f ∈ F → ∀ r, r ∈ M → op f r ∈ rk → r ∈ h)

theorem UP.inKWM {Γ : Ctx V} {h a D : V → Γ.I → V}
    (dh : UT IsVModel Γ h) (da : UT IsVModel Γ a) (dD : UT IsVModel Γ D) :
    UP IsVModel Γ (fun M i => InKWM M (h M i) (a M i) (D M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  have hCS : ∀ M : V, IsVModel M → ∀ x y : V, x ∈ M → y ⊆ x → y ∈ M := fun _ m _ _ => m.sub_closed
  let fRelM : V → Γ.more.I → V → V → Prop := fun M i f g =>
    ∃ L, L ∈ M ∧ IsLessRel M (a M i.1) f g L ∧ L ∈ D M i.1
  have dfRel : UP IsVModel Γ.more.more.more (fun M i => fRelM M i.1.1 i.1.2 i.2) :=
    .ex (.and (UP.isLessRel hCT da.old.old.old.old UT.last.old.old UT.last.old .last)
      (.mem .last dD.old.old.old.old))
  have dWF : UP IsVModel Γ.more (fun M i => WFOn i.2 (fRelM M i)) :=
    UP.wfOn hCT hCS .last dfRel
  have dBound : UP IsVModel Γ.more (fun M i => a M i.1 ∈ h M i.1 →
      ∃ rk, rk ∈ M ∧ IsRankFunM M i.2 (fRelM M i) rk ∧
        ∀ f, f ∈ i.2 → ∀ r, r ∈ M → op f r ∈ rk → r ∈ h M i.1) :=
    .imp (.mem da.old dh.old)
      (.ex (.and (UP.isRankFunM hCT UT.last.old .last (dfRel.move
          (f := fun i : Γ.more.more.more.more.I => ((i.1.1.1, i.1.2), i.2))
          (by rintro _ (rfl | ⟨_, h1, rfl⟩)
              · exact .inl rfl
              · rcases h1 with rfl | ⟨_, h2, rfl⟩
                · exact .inr ⟨_, .inl rfl, rfl⟩
                · exact .inr ⟨_, .inr ⟨_, .inr ⟨_, h2, rfl⟩, rfl⟩, rfl⟩)))
        (UP.ball hCT UT.last.old (.all (.imp
          (UP.opMem hCT UT.last.old .last UT.last.old.old)
          (.mem .last dh.old.old.old.old))))))
  exact .and (UP.ultraM hCT da dD)
    (.ex (.and (UP.isFuncsRel hCT da.old dh.old .last) (.and dWF dBound)))

theorem inKWM_iff {M h a D : V} (hM : IsVModel M)
    (hhB : InBase M h) (haB : InBase M a) :
    InKWM M h a D ↔ D ∈ KW h a := by
  have hFB : InBase M (funcs a h) := haB.funcs hhB
  have hF_sub : funcs a h ⊆ M := fun f hf => hM.trans _ hFB.mem f hf
  have hfRel_eq : ∀ f g, f ∈ funcs a h → g ∈ funcs a h →
      ((∃ L, L ∈ M ∧ IsLessRel M a f g L ∧ L ∈ D) ↔ fRel a D f g) := by
    intro f g hf hg
    have hfM : f ∈ M := hF_sub f hf
    have hgM : g ∈ M := hF_sub g hg
    constructor
    · rintro ⟨L, hLM, hL, hLD⟩
      rw [(isLessRel_iff hM.trans haB.mem hfM hgM hLM (mem_funcs.mp hf) (mem_funcs.mp hg)).mp hL] at hLD
      exact hLD
    · intro hfg
      have hLM : less a f g ∈ M := hM.sub_closed haB.mem (fun _ h => (mem_less.mp h).1)
      exact ⟨less a f g, hLM,
        (isLessRel_iff hM.trans haB.mem hfM hgM hLM (mem_funcs.mp hf) (mem_funcs.mp hg)).mpr rfl,
        hfg⟩
  have hWF_eq : WFOn (funcs a h) (fun f g => ∃ L, L ∈ M ∧ IsLessRel M a f g L ∧ L ∈ D) ↔
      WFOn (funcs a h) (fRel a D) := by
    constructor
    · intro hw Y hY hne
      obtain ⟨m, hm, hmin⟩ := hw Y hY hne
      exact ⟨m, hm, fun y hy h => hmin y hy ((hfRel_eq y m (hY y hy) (hY m hm)).mpr h)⟩
    · intro hw Y hY hne
      obtain ⟨m, hm, hmin⟩ := hw Y hY hne
      exact ⟨m, hm, fun y hy h => hmin y hy ((hfRel_eq y m (hY y hy) (hY m hm)).mp h)⟩
  rw [mem_KW]
  constructor
  · rintro ⟨huM, F, hFM, hFrel, hwfM, hbdM⟩
    have hFeq : F = funcs a h := (isFuncsRel_iff hM.trans hFM hF_sub).mp hFrel
    subst hFeq
    have hu : Ultra a D := (ultraM_iff hM haB.mem).mp huM
    have hwf : WFOn (funcs a h) (fRel a D) := hWF_eq.mp hwfM
    refine ⟨hu, hwf, fun ha_in f hf => ?_⟩
    obtain ⟨rk, hrkM, hrkFun, hrkBd⟩ := hbdM ha_in
    have hrk_real : rank (funcs a h) (fRel a D) ∈ M := (hFB.rank_of_wf (fRel_def a D) hwf).mem
    have hrkFun' : IsRankFunM M (funcs a h) (fRel a D) rk := by
      refine ⟨hrkFun.1, hrkFun.2.1, fun x hx y hy hxy b hb => ?_⟩
      rw [hrkFun.2.2 x hx y hy hxy b hb]
      constructor
      · rintro ⟨z, hz, hrz, w, hw, hzw, hbw⟩
        exact ⟨z, hz, (hfRel_eq z x hz hx).mp hrz, w, hw, hzw, hbw⟩
      · rintro ⟨z, hz, hrz, w, hw, hzw, hbw⟩
        exact ⟨z, hz, (hfRel_eq z x hz hx).mpr hrz, w, hw, hzw, hbw⟩
    have hrk_eq : rk = rank (funcs a h) (fRel a D) :=
      (isRankFunM_iff hM.trans hFB.mem hrkM (fRel_def a D) hwf hrk_real).mp hrkFun'
    subst hrk_eq
    have hop : op f (fRank h a D f) ∈ rank (funcs a h) (fRel a D) :=
      (op_mem_rank (fRel_def a D)).mpr ⟨hf, rfl⟩
    exact hrkBd f hf (fRank h a D f) (hM.val_mem hrk_real hop) hop
  · rintro ⟨hu, hwf, hbd⟩
    refine ⟨(ultraM_iff hM haB.mem).mpr hu, funcs a h, hFB.mem,
      (isFuncsRel_iff hM.trans hFB.mem hF_sub).mpr rfl, hWF_eq.mpr hwf, fun ha_in => ?_⟩
    have hrk_real : rank (funcs a h) (fRel a D) ∈ M := (hFB.rank_of_wf (fRel_def a D) hwf).mem
    have hrkFun := (isRankFunM_iff hM.trans hFB.mem hrk_real (fRel_def a D) hwf hrk_real).mpr rfl
    refine ⟨rank (funcs a h) (fRel a D), hrk_real, ?_, ?_⟩
    · refine ⟨hrkFun.1, hrkFun.2.1, fun x hx y hy hxy b hb => ?_⟩
      rw [hrkFun.2.2 x hx y hy hxy b hb]
      constructor
      · rintro ⟨z, hz, hrz, w, hw, hzw, hbw⟩
        exact ⟨z, hz, (hfRel_eq z x hz hx).mpr hrz, w, hw, hzw, hbw⟩
      · rintro ⟨z, hz, hrz, w, hw, hzw, hbw⟩
        exact ⟨z, hz, (hfRel_eq z x hz hx).mp hrz, w, hw, hzw, hbw⟩
    · intro f hf r _ hop
      have heq : r = fRank h a D f := ((op_mem_rank (fRel_def a D)).mp hop).2
      exact heq ▸ hbd ha_in f hf

/-- Uniform relational predicate for `KRel h a D E`, restricting `w` to a function on `a`. -/
def KRelM (M h a D E : V) : Prop :=
  ∃ w, w ∈ M ∧
    (∀ z, z ∈ w → ∃ x, x ∈ a ∧ ∃ u, u ∈ M ∧ z = op x u) ∧
    (∀ x, x ∈ a → ∃ u, u ∈ M ∧ op x u ∈ w ∧ ∀ u', u' ∈ M → op x u' ∈ w → u' = u) ∧
    (∃ Vset, Vset ∈ M ∧
      (∀ x, x ∈ M → (x ∈ Vset ↔ x ∈ a ∧ ∃ u, u ∈ M ∧ op x u ∈ w ∧ InKWM M h x u)) ∧
      Vset ∈ E) ∧
    (∀ A, A ∈ M → A ⊆ a →
      (A ∈ D ↔ ∃ P, P ∈ M ∧
        (∀ x, x ∈ M → (x ∈ P ↔ x ∈ a ∧ ∃ u, u ∈ M ∧ op x u ∈ w ∧
          ∃ C, C ∈ M ∧ C = cap A x ∧ C ∈ u)) ∧
        P ∈ E))

theorem UP.kRelM {Γ : Ctx V} {h a D E : V → Γ.I → V}
    (dh : UT IsVModel Γ h) (da : UT IsVModel Γ a)
    (dD : UT IsVModel Γ D) (dE : UT IsVModel Γ E) :
    UP IsVModel Γ (fun M i => KRelM M (h M i) (a M i) (D M i) (E M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  have dw1 : UP IsVModel Γ.more (fun M i => ∀ z, z ∈ i.2 → ∃ x, x ∈ a M i.1 ∧ ∃ u, u ∈ M ∧ z = op x u) :=
    UP.ball hCT .last (UP.bex hCT da.old.old (.ex (UP.isOp hCT UT.last.old .last UT.last.old.old)))
  have dw2 : UP IsVModel Γ.more (fun M i => ∀ x, x ∈ a M i.1 → ∃ u, u ∈ M ∧ op x u ∈ i.2 ∧
      ∀ u', u' ∈ M → op x u' ∈ i.2 → u' = u) :=
    UP.ball hCT da.old (.ex (.and (UP.opMem hCT UT.last.old .last UT.last.old.old)
      (.all (.imp (UP.opMem hCT UT.last.old.old .last UT.last.old.old.old) (.eq .last UT.last.old)))))
  have dValid : UP IsVModel Γ.more (fun M i => ∃ Vset, Vset ∈ M ∧
      (∀ x, x ∈ M → (x ∈ Vset ↔ x ∈ a M i.1 ∧ ∃ u, u ∈ M ∧ op x u ∈ i.2 ∧ InKWM M (h M i.1) x u)) ∧
      Vset ∈ E M i.1) :=
    .ex (.and (.all (.iff (.mem .last UT.last.old)
        (.and (.mem .last da.old.old.old)
          (.ex (.and (UP.opMem hCT UT.last.old .last UT.last.old.old.old)
            (UP.inKWM dh.old.old.old.old UT.last.old .last))))))
      (.mem .last dE.old.old))
  have dSum : UP IsVModel Γ.more (fun M i => ∀ A, A ∈ M → A ⊆ a M i.1 →
      (A ∈ D M i.1 ↔ ∃ P, P ∈ M ∧
        (∀ x, x ∈ M → (x ∈ P ↔ x ∈ a M i.1 ∧ ∃ u, u ∈ M ∧ op x u ∈ i.2 ∧
          ∃ C, C ∈ M ∧ C = cap A x ∧ C ∈ u)) ∧
        P ∈ E M i.1)) :=
    .all (.imp (UT.sub hCT .last da.old.old)
      (.iff (.mem .last dD.old.old)
        (.ex (.and (.all (.iff (.mem .last UT.last.old)
            (.and (.mem .last da.old.old.old.old)
              (.ex (.and (UP.opMem hCT UT.last.old .last UT.last.old.old.old.old)
                (.ex (.and (UP.isCap hCT UT.last.old.old.old.old UT.last.old.old .last)
                  (.mem .last UT.last.old))))))))
          (.mem .last dE.old.old.old)))))
  exact .ex (.and dw1 (.and dw2 (.and dValid dSum)))

theorem kRelM_iff {M h a D E : V} (hM : IsVModel M)
    (hhB : InBase M h) (haB : InBase M a) (oa : Ord a)
    (hD : D ∈ KW h a) (hE : E ∈ KW h a) :
    KRelM M h a D E ↔ KRel h a D E := by
  have uD := ultra_of_mem_KW hD
  have uE := ultra_of_mem_KW hE
  constructor
  · rintro ⟨w, hwM, hw1, hw2, ⟨Vset, hVM, hVdef, hVE⟩, hSum⟩
    have hw_app : ∀ x, x ∈ a → ∀ u, u ∈ M → op x u ∈ w → u = app w x := by
      intro x hx u huM hxu
      obtain ⟨u0, hu0M, hxu0, huniq⟩ := hw2 x hx
      have heq0 : app w x = u0 := by
        unfold app
        refine desc_eq hxu0 fun y hy => ?_
        obtain ⟨x', _, u', hu'M, hop⟩ := hw1 _ hy
        obtain ⟨_, heq⟩ := op_inj hop
        exact huniq y (heq.symm ▸ hu'M) hy
      rw [heq0]; exact huniq u huM hxu
    have hVeq : Vset = kValid h a w := by
      apply ext; intro x; rw [mem_kValid]
      by_cases hxM : x ∈ M
      · rw [hVdef x hxM]
        constructor
        · rintro ⟨hxa, u, huM, hxu, hkw⟩
          have hxB : InBase M x := InBase.of_mem hM haB.mem hxa
          rw [hw_app x hxa u huM hxu] at hkw
          exact ⟨hxa, (inKWM_iff hM hhB hxB).mp hkw⟩
        · rintro ⟨hxa, hkw⟩
          have hxB : InBase M x := InBase.of_mem hM haB.mem hxa
          obtain ⟨u, huM, hxu, _⟩ := hw2 x hxa
          exact ⟨hxa, u, huM, hxu, (inKWM_iff hM hhB hxB).mpr (hw_app x hxa u huM hxu ▸ hkw)⟩
      · exact ⟨fun h => (hxM (hM.trans _ hVM x h)).elim,
               fun ⟨hxa, _⟩ => (hxM (hM.trans _ haB.mem x hxa)).elim⟩
    refine ⟨w, hVeq ▸ hVE, ?_⟩
    apply uD.ext_iff (kSum_ultra oa uE (hVeq ▸ hVE))
    intro A hA
    rw [mem_kSum]
    have hAM : A ∈ M := hM.sub_closed haB.mem hA
    rw [hSum A hAM hA]
    constructor
    · rintro ⟨P, hPM, hPdef, hPE⟩
      have hPeq : P = kPull a w A := by
        apply ext; intro x; rw [mem_kPull]
        by_cases hxM : x ∈ M
        · rw [hPdef x hxM]
          constructor
          · rintro ⟨hxa, u, huM, hxu, C, _, hC, hCu⟩
            rw [hw_app x hxa u huM hxu] at hCu
            exact ⟨hxa, hC ▸ hCu⟩
          · rintro ⟨hxa, hcap⟩
            obtain ⟨u, huM, hxu, _⟩ := hw2 x hxa
            have hCM : cap A x ∈ M := hM.sub_closed hAM (cap_left_sub A x)
            exact ⟨hxa, u, huM, hxu, cap A x, hCM, rfl, (hw_app x hxa u huM hxu).symm ▸ hcap⟩
        · exact ⟨fun h => (hxM (hM.trans _ hPM x h)).elim,
                 fun ⟨hxa, _⟩ => (hxM (hM.trans _ haB.mem x hxa)).elim⟩
      exact ⟨hA, hPeq ▸ hPE⟩
    · rintro ⟨_, hPE⟩
      have hPM : kPull a w A ∈ M := hM.sub_closed haB.mem (kPull_sub a w A)
      refine ⟨kPull a w A, hPM, ?_, hPE⟩
      intro x _
      rw [mem_kPull]
      constructor
      · rintro ⟨hxa, hcap⟩
        obtain ⟨u, huM, hxu, _⟩ := hw2 x hxa
        have hCM : cap A x ∈ M := hM.sub_closed hAM (cap_left_sub A x)
        exact ⟨hxa, u, huM, hxu, cap A x, hCM, rfl, (hw_app x hxa u huM hxu).symm ▸ hcap⟩
      · rintro ⟨hxa, u, huM, hxu, C, _, hC, hCu⟩
        rw [hw_app x hxa u huM hxu] at hCu
        exact ⟨hxa, hC ▸ hCu⟩
  · rintro ⟨w, hval, hDeq⟩
    let F : V → V := fun x => ifSet (app w x ∈ KW h x) (app w x) ∅
    have dF : T₁ F := by unfold F; definable
    let w' := graph a F
    let B := bin (pow (pow a)) (up ∅ ∅)
    have hBB : InBase M B := haB.pow.pow.bin ((InBase.empty hM).up (InBase.empty hM))
    have hfun : IsFun w' a B := by
      refine isFun_graph dF fun x hx => ?_
      dsimp only [F]
      by_cases hkw : app w x ∈ KW h x
      · rw [ifSet_pos hkw]
        refine mem_bin.mpr (.inl (mem_pow.mpr fun A hA => mem_pow.mpr fun z hz => ?_))
        exact oa.mem_subset hx z ((ultra_of_mem_KW hkw).sub_of_mem hA z hz)
      · rw [ifSet_neg hkw]
        exact mem_bin.mpr (.inr (mem_up.mpr (.inl rfl)))
    have hw'M : w' ∈ M := (haB.fun_inBase hBB hfun).mem
    have hkw_eq : ∀ x, x ∈ a → (app w' x ∈ KW h x ↔ app w x ∈ KW h x) := by
      intro x hx
      rw [app_graph dF hx]; dsimp only [F]
      by_cases hkw : app w x ∈ KW h x
      · rw [ifSet_pos hkw]
      · rw [ifSet_neg hkw]
        refine ⟨fun h => ?_, fun h => (hkw h).elim⟩
        exact (not_mem_empty x (ultra_of_mem_KW h).full).elim
    have hval_eq : kValid h a w' = kValid h a w := by
      apply ext; intro x; rw [mem_kValid, mem_kValid]
      exact and_congr_right (hkw_eq x)
    have hval' : kValid h a w' ∈ E := hval_eq.symm ▸ hval
    have hVM : kValid h a w' ∈ M := hM.sub_closed haB.mem (kValid_sub h a w')
    refine ⟨w', hw'M, ?_, ?_, ⟨kValid h a w', hVM, ?_, hval'⟩, ?_⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := hfun.mem.mp hz
      exact ⟨x, hx, app w' x, hM.val_mem hw'M hz, rfl⟩
    · intro x hx
      have hop : op x (app w' x) ∈ w' := hfun.op_mem.mpr ⟨hx, rfl⟩
      exact ⟨app w' x, hM.val_mem hw'M hop, hop, fun u' _ hu' => (hfun.op_mem.mp hu').2⟩
    · intro x _
      rw [mem_kValid]
      constructor
      · rintro ⟨hxa, hkw⟩
        have hxB : InBase M x := InBase.of_mem hM haB.mem hxa
        have hop : op x (app w' x) ∈ w' := hfun.op_mem.mpr ⟨hxa, rfl⟩
        exact ⟨hxa, app w' x, hM.val_mem hw'M hop, hop, (inKWM_iff hM hhB hxB).mpr hkw⟩
      · rintro ⟨hxa, u, _, hxu, hkw⟩
        have hxB : InBase M x := InBase.of_mem hM haB.mem hxa
        have hu_eq : u = app w' x := (hfun.op_mem.mp hxu).2
        exact ⟨hxa, hu_eq ▸ (inKWM_iff hM hhB hxB).mp hkw⟩
    · intro A hAM hA
      have hpull_iff : kPull a w' A ∈ E ↔ kPull a w A ∈ E := by
        refine uE.iff_of_agree hval' (kPull_sub a w' A) (kPull_sub a w A) fun x hx => ?_
        obtain ⟨hxa, hkw'⟩ := mem_kValid.mp hx
        have hkw := (hkw_eq x hxa).mp hkw'
        have heq : app w' x = app w x := by rw [app_graph dF hxa]; exact ifSet_pos hkw
        rw [mem_kPull, mem_kPull, heq]
      have hAD : A ∈ D ↔ kPull a w' A ∈ E := by
        rw [hDeq, mem_kSum, hpull_iff]; exact ⟨And.right, fun h => ⟨hA, h⟩⟩
      rw [hAD]
      constructor
      · intro hPE
        have hPM : kPull a w' A ∈ M := hM.sub_closed haB.mem (kPull_sub a w' A)
        refine ⟨kPull a w' A, hPM, ?_, hPE⟩
        intro x _
        rw [mem_kPull]
        constructor
        · rintro ⟨hxa, hcap⟩
          have hop : op x (app w' x) ∈ w' := hfun.op_mem.mpr ⟨hxa, rfl⟩
          exact ⟨hxa, app w' x, hM.val_mem hw'M hop, hop,
            cap A x, hM.sub_closed hAM (cap_left_sub A x), rfl, hcap⟩
        · rintro ⟨hxa, u, _, hxu, C, _, hC, hCu⟩
          have hu_eq : u = app w' x := (hfun.op_mem.mp hxu).2
          exact ⟨hxa, hu_eq ▸ hC ▸ hCu⟩
      · rintro ⟨P, hPM, hPdef, hPE⟩
        have hPeq : P = kPull a w' A := by
          apply ext; intro x; rw [mem_kPull]
          by_cases hxM : x ∈ M
          · rw [hPdef x hxM]
            constructor
            · rintro ⟨hxa, u, _, hxu, C, _, hC, hCu⟩
              have hu_eq : u = app w' x := (hfun.op_mem.mp hxu).2
              exact ⟨hxa, hu_eq ▸ hC ▸ hCu⟩
            · rintro ⟨hxa, hcap⟩
              have hop : op x (app w' x) ∈ w' := hfun.op_mem.mpr ⟨hxa, rfl⟩
              exact ⟨hxa, app w' x, hM.val_mem hw'M hop, hop,
                cap A x, hM.sub_closed hAM (cap_left_sub A x), rfl, hcap⟩
          · exact ⟨fun h => (hxM (hM.trans _ hPM x h)).elim,
                   fun ⟨hxa, _⟩ => (hxM (hM.trans _ haB.mem x hxa)).elim⟩
        exact hPeq ▸ hPE

/-- Uniform relational predicate for `g = kRank k k` (exact when `InBase M k`, `Ord k`, `Thin k`). -/
def IsKRankM (M k g : V) : Prop :=
  ∃ K, K ∈ M ∧ (∀ D, D ∈ M → (D ∈ K ↔ InKWM M k k D)) ∧
    IsRankFunM M K (fun D E => KRelM M k k D E) g

theorem UP.isKRankM {Γ : Ctx V} {k g : V → Γ.I → V}
    (dk : UT IsVModel Γ k) (dg : UT IsVModel Γ g) :
    UP IsVModel Γ (fun M i => IsKRankM M (k M i) (g M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  have dKRel : UP IsVModel Γ.more.more.more (fun M i => KRelM M (k M i.1.1.1) (k M i.1.1.1) i.1.2 i.2) :=
    UP.kRelM dk.old.old.old dk.old.old.old UT.last.old .last
  exact .ex (.and (.all (.iff (.mem .last UT.last.old) (UP.inKWM dk.old.old dk.old.old .last)))
    (UP.isRankFunM hCT .last dg.old dKRel))

theorem isKRankM_iff {M k g : V} (hM : IsVModel M)
    (hkB : InBase M k) (ok : Ord k) (th : Thin k) (hgM : g ∈ M) :
    IsKRankM M k g ↔ g = kRank k k := by
  have hKWB : InBase M (KW k k) := hkB.pow.pow.sub (KW_sub k k)
  have hwf : WFOn (KW k k) (KRel k k) := th.kwf ok
  have hkrM : kRank k k ∈ M := (hKWB.rank_of_wf (KRel_def k k) hwf).mem
  have hKeq : ∀ K, K ∈ M → ((∀ D, D ∈ M → (D ∈ K ↔ InKWM M k k D)) ↔ K = KW k k) := by
    intro K hKM
    constructor
    · intro h; apply ext; intro D
      by_cases hDM : D ∈ M
      · exact (h D hDM).trans (inKWM_iff hM hkB hkB)
      · exact ⟨fun hDK => (hDM (hM.trans _ hKM D hDK)).elim,
               fun hDK => (hDM (hM.trans _ hKWB.mem D hDK)).elim⟩
    · rintro rfl D _; exact (inKWM_iff hM hkB hkB).symm
  constructor
  · rintro ⟨K, hKM, hKdef, hrk⟩
    have hK : K = KW k k := (hKeq K hKM).mp hKdef
    subst hK
    have hrk' : IsRankFunM M (KW k k) (KRel k k) g := by
      refine ⟨hrk.1, hrk.2.1, fun x hx y hy hxy b hb => ?_⟩
      rw [hrk.2.2 x hx y hy hxy b hb]
      constructor
      · rintro ⟨z, hz, hrz, w, hw, hzw, hbw⟩
        exact ⟨z, hz, (kRelM_iff hM hkB hkB ok hz hx).mp hrz, w, hw, hzw, hbw⟩
      · rintro ⟨z, hz, hrz, w, hw, hzw, hbw⟩
        exact ⟨z, hz, (kRelM_iff hM hkB hkB ok hz hx).mpr hrz, w, hw, hzw, hbw⟩
    exact (isRankFunM_iff hM.trans hKWB.mem hgM (KRel_def k k) hwf hkrM).mp hrk'
  · rintro rfl
    have hrk := (isRankFunM_iff hM.trans hKWB.mem hkrM (KRel_def k k) hwf hkrM).mpr rfl
    refine ⟨KW k k, hKWB.mem, (hKeq _ hKWB.mem).mpr rfl, hrk.1, hrk.2.1, fun x hx y hy hxy b hb => ?_⟩
    rw [hrk.2.2 x hx y hy hxy b hb]
    constructor
    · rintro ⟨z, hz, hrz, w, hw, hzw, hbw⟩
      exact ⟨z, hz, (kRelM_iff hM hkB hkB ok hz hx).mpr hrz, w, hw, hzw, hbw⟩
    · rintro ⟨z, hz, hrz, w, hw, hzw, hbw⟩
      exact ⟨z, hz, (kRelM_iff hM hkB hkB ok hz hx).mp hrz, w, hw, hzw, hbw⟩

/-- Uniform relational predicate for `Thin k` (exact when `InBase M k` and `Ord k`). -/
def ThinM (M k : V) : Prop :=
  ∀ a, a ∈ k → ∀ p1, p1 ∈ M → p1 = pow a → ∀ p2, p2 ∈ M → p2 = pow p1 →
    ∀ s, s ∈ M → s ⊆ p2 → ∀ g, g ∈ M → ¬ Onto g s k

theorem UP.thinM {Γ : Ctx V} {k : V → Γ.I → V} (dk : UT IsVModel Γ k) :
    UP IsVModel Γ (fun M i => ThinM M (k M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  have hCS : ∀ M : V, IsVModel M → ∀ x y : V, x ∈ M → y ⊆ x → y ∈ M := fun _ m _ _ => m.sub_closed
  exact UP.ball hCT dk (.all (.imp (UP.isPow hCT hCS UT.last.old .last)
    (.all (.imp (UP.isPow hCT hCS UT.last.old .last)
      (.all (.imp (UT.sub hCT .last UT.last.old)
        (.all (.neg (UP.isOnto hCT .last UT.last.old dk.old.old.old.old.old)))))))))

theorem thinM_iff {M k : V} (hM : IsVModel M) (hkB : InBase M k) :
    ThinM M k ↔ Thin k := by
  constructor
  · intro h a ha s hs g hg
    have haB : InBase M a := InBase.of_mem hM hkB.mem ha
    have hp1B := haB.pow
    have hp2B := hp1B.pow
    have hsB : InBase M s := hp2B.sub hs
    have hgB : InBase M g := hsB.fun_inBase hkB hg.1
    exact h a ha (pow a) hp1B.mem rfl (pow (pow a)) hp2B.mem rfl s hsB.mem hs g hgB.mem hg
  · intro th a ha p1 _ hp1 p2 _ hp2 s _ hs g _ hg
    rw [hp2, hp1] at hs
    exact th a ha s hs g hg

/-- Uniform relational predicate for `w = vRank α` on `IsVModel M` (works for ALL `Ord α` with `α, w ∈ M`). -/
def VTablePred (M α w : V) : Prop :=
  ∃ sα, sα ∈ M ∧ sα = succ α ∧
  ∃ t, t ∈ M ∧
    (∀ β, β ∈ sα → ∃ u, u ∈ M ∧ op β u ∈ t) ∧
    op α w ∈ t ∧
    (∀ β, β ∈ sα → ∀ u, u ∈ M → op β u ∈ t →
      ∀ z, z ∈ M → (z ∈ u ↔ ∃ γ, γ ∈ β ∧ ∃ v, v ∈ M ∧ op γ v ∈ t ∧ z ⊆ v))

def IsVRankM (M α w : V) : Prop :=
  ((∃ β, β ∈ M ∧ Ord β ∧ α ∈ β) ∧ VTablePred M α w) ∨
  ((¬ ∃ β, β ∈ M ∧ Ord β ∧ α ∈ β) ∧ ∀ z, z ∈ M → z ⊆ w)

theorem UP.vTablePred {Γ : Ctx V} {α w : V → Γ.I → V}
    (dα : UT IsVModel Γ α) (dw : UT IsVModel Γ w) :
    UP IsVModel Γ (fun M i => VTablePred M (α M i) (w M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  exact .ex (.and (UP.isSucc hCT dα.old .last)
    (.ex (.and (UP.ball hCT UT.last.old (.ex (UP.opMem hCT UT.last.old .last UT.last.old.old)))
      (.and (UP.opMem hCT dα.old.old dw.old.old .last)
        (UP.ball hCT UT.last.old (.all (.imp (UP.opMem hCT UT.last.old .last UT.last.old.old)
          (.all (.iff (.mem .last UT.last.old)
            (UP.bex hCT UT.last.old.old (.ex (.and
              (UP.opMem hCT UT.last.old .last UT.last.old.old.old.old.old)
              (UT.sub hCT UT.last.old.old .last)))))))))))))

theorem UP.isVRankM {Γ : Ctx V} {α w : V → Γ.I → V}
    (dα : UT IsVModel Γ α) (dw : UT IsVModel Γ w) :
    UP IsVModel Γ (fun M i => IsVRankM M (α M i) (w M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  have hEx : UP IsVModel Γ (fun M i => ∃ β, β ∈ M ∧ Ord β ∧ α M i ∈ β) :=
    .ex (.and (UP.ord hCT .last) (.mem dα.old .last))
  exact .or (.and hEx (UP.vTablePred dα dw))
    (.and (.neg hEx) (.all (UT.sub hCT .last dw.old)))

theorem vTablePred_iff {M κ α w : V} (cκ : ClosedRank κ)
    (hM : M = vRank κ ∨ M = vRank (succ κ)) (hα : α ∈ κ) (hwM : w ∈ M) :
    VTablePred M α w ↔ w = vRank α := by
  have hVM : IsVModel M := hM.elim (fun e => .inl ⟨κ, cκ, e⟩) (fun e => .inr ⟨κ, cκ, e⟩)
  have hMT : TransSet M := hVM.trans
  have hInM : ∀ x, x ∈ vRank κ → x ∈ M := fun x hx =>
    hM.elim (fun e => e ▸ hx) (fun e => e ▸ vRank_mono_mem cκ.ord.succ (self_mem_succ κ) x hx)
  constructor
  · rintro ⟨sα, _, rfl, t, _, htot, hαw, hrec⟩
    have hind : ∀ β, β ∈ succ α → ∀ u, u ∈ M → op β u ∈ t → u = vRank β := by
      refine (cκ.ord.mem hα).succ.induction (fun β => ∀ u, u ∈ M → op β u ∈ t → u = vRank β)
        (by definable) ?_
      intro β hβ ih u huM hβu
      have oβ := (cκ.ord.mem hα).succ.mem hβ
      have hu_iff := hrec β hβ u huM hβu
      apply ext; intro z
      rw [mem_vRank_iff oβ]
      constructor
      · intro hzu
        obtain ⟨γ, hγβ, v, hvM, hγv, hzv⟩ := (hu_iff z (hMT u huM z hzu)).mp hzu
        exact ⟨γ, hγβ, ih γ hγβ v hvM hγv ▸ hzv⟩
      · rintro ⟨γ, hγβ, hzv⟩
        have hγs : γ ∈ succ α := (cκ.ord.mem hα).succ.mem_trans hβ hγβ
        obtain ⟨v, hvM, hγv⟩ := htot γ hγs
        have hv_eq : v = vRank γ := ih γ hγβ v hvM hγv
        have hγκ : γ ∈ κ := by
          rcases mem_succ.mp hβ with h1 | rfl
          · exact cκ.ord.mem_trans hα ((cκ.ord.mem hα).mem_trans h1 hγβ)
          · exact cκ.ord.mem_trans hα hγβ
        have hzM : z ∈ M := hVM.sub_closed (hInM _ (vRank_mem_vRank cκ.ord hγκ)) hzv
        exact (hu_iff z hzM).mpr ⟨γ, hγβ, v, hvM, hγv, hv_eq.symm ▸ hzv⟩
    exact hind α (self_mem_succ α) w hwM hαw
  · rintro rfl
    have hsακ : succ α ∈ κ := cκ.limit α hα
    have hsαM : succ α ∈ M := hInM _ (ord_mem_vRank cκ.ord hsακ)
    have htM : vTable (succ α) ∈ M := hInM _ (vRank_limit_vTable cκ.ord cκ.omega_mem cκ.limit hα)
    have dt : T₁ (recVal (succ α) (fun x y => x ∈ y) vStep) := defRecVal _ (by definable) vStep_df
    have hop_iff : ∀ β u, op β u ∈ vTable (succ α) ↔ β ∈ succ α ∧ u = vRank β := by
      intro β u
      rw [vTable, recGraph, op_mem_graph dt]
      refine and_congr_right fun hβ => ?_
      rw [← app_recGraph (by definable) vStep_df hβ]
      have hagr := vTable_agree (cκ.ord.mem hsακ) (cκ.ord.mem (cκ.ord.mem_trans hsακ hβ)).succ hβ (self_mem_succ β)
      change u = app (vTable (succ α)) β ↔ _
      rw [hagr]; rfl
    refine ⟨succ α, hsαM, rfl, vTable (succ α), htM, ?_, ?_, ?_⟩
    · intro β hβ
      exact ⟨vRank β, hInM _ (vRank_mem_vRank cκ.ord (cκ.ord.mem_trans hsακ hβ)),
        (hop_iff β (vRank β)).mpr ⟨hβ, rfl⟩⟩
    · exact (hop_iff α (vRank α)).mpr ⟨self_mem_succ α, rfl⟩
    · intro β hβ u _ hβu z _
      have hu_eq : u = vRank β := ((hop_iff β u).mp hβu).2
      rw [hu_eq, mem_vRank_iff ((cκ.ord.mem hsακ).mem hβ)]
      constructor
      · rintro ⟨γ, hγβ, hzv⟩
        have hγs : γ ∈ succ α := (cκ.ord.mem hsακ).mem_trans hβ hγβ
        exact ⟨γ, hγβ, vRank γ, hInM _ (vRank_mem_vRank cκ.ord (cκ.ord.mem_trans hsακ hγs)),
          (hop_iff γ (vRank γ)).mpr ⟨hγs, rfl⟩, hzv⟩
      · rintro ⟨γ, hγβ, v, _, hγv, hzv⟩
        exact ⟨γ, hγβ, ((hop_iff γ v).mp hγv).2 ▸ hzv⟩

theorem isVRankM_iff {M α w : V} (hM : IsVModel M)
    (oα : Ord α) (hαM : α ∈ M) (hwM : w ∈ M) :
    IsVRankM M α w ↔ w = vRank α := by
  rcases hM with ⟨κ, cκ, rfl⟩ | ⟨κ, cκ, rfl⟩
  · have hακ : α ∈ κ := ord_of_mem_vRank cκ.ord oα hαM
    have hEx : ∃ β, β ∈ vRank κ ∧ Ord β ∧ α ∈ β :=
      ⟨succ α, ord_mem_vRank cκ.ord (cκ.limit α hακ), oα.succ, self_mem_succ α⟩
    unfold IsVRankM
    constructor
    · rintro (⟨_, hvt⟩ | ⟨hno, _⟩)
      · exact (vTablePred_iff cκ (.inl rfl) hακ hwM).mp hvt
      · exact (hno hEx).elim
    · intro heq
      exact .inl ⟨hEx, (vTablePred_iff cκ (.inl rfl) hακ hwM).mpr heq⟩
  · have hαs : α ∈ succ κ := ord_of_mem_vRank cκ.ord.succ oα hαM
    rcases mem_succ.mp hαs with hακ | hαeq
    · have hEx : ∃ β, β ∈ vRank (succ κ) ∧ Ord β ∧ α ∈ β :=
        ⟨κ, ord_mem_vRank cκ.ord.succ (self_mem_succ κ), cκ.ord, hακ⟩
      unfold IsVRankM
      constructor
      · rintro (⟨_, hvt⟩ | ⟨hno, _⟩)
        · exact (vTablePred_iff cκ (.inr rfl) hακ hwM).mp hvt
        · exact (hno hEx).elim
      · intro heq
        exact .inl ⟨hEx, (vTablePred_iff cκ (.inr rfl) hακ hwM).mpr heq⟩
    · rw [hαeq]
      have hNo : ¬ ∃ β, β ∈ vRank (succ κ) ∧ Ord β ∧ κ ∈ β := by
        rintro ⟨β, hβM, oβ, hκβ⟩
        rcases mem_succ.mp (ord_of_mem_vRank cκ.ord.succ oβ hβM) with hβκ | hβeq
        · exact mem_not_self κ (cκ.ord.mem_trans hβκ hκβ)
        · exact mem_not_self κ (hβeq ▸ hκβ)
      unfold IsVRankM
      constructor
      · rintro (⟨hEx, _⟩ | ⟨_, hmax⟩)
        · exact (hNo hEx).elim
        · have hvκM : vRank κ ∈ vRank (succ κ) := (mem_vRank_succ_iff cκ.ord).mpr fun _ h => h
          have h1 : w ⊆ vRank κ := (mem_vRank_succ_iff cκ.ord).mp hwM
          have h2 : vRank κ ⊆ w := hmax (vRank κ) hvκM
          exact ext fun z => ⟨h1 z, h2 z⟩
      · rintro rfl
        exact .inr ⟨hNo, fun z hz => (mem_vRank_succ_iff cκ.ord).mp hz⟩

/-- Uniform relational predicate for `ClosedRank h` (exact for ALL `h ∈ M` in `IsVModel M`). -/
def ClosedRankM (M h : V) : Prop :=
  Ord h ∧
  (∃ ω, ω ∈ M ∧ ω = omega V ∧ ω ∈ h) ∧
  (∀ α, α ∈ h → ∃ s, s ∈ M ∧ s = succ α ∧ s ∈ h) ∧
  (∀ Vh, Vh ∈ M → IsVRankM M h Vh → ∀ x, x ∈ Vh → ∀ s, s ∈ M → s ⊆ x → ∀ g, g ∈ M → ¬ Onto g s h)

theorem UP.closedRankM {Γ : Ctx V} {h : V → Γ.I → V} (dh : UT IsVModel Γ h) :
    UP IsVModel Γ (fun M i => ClosedRankM M (h M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  exact .and (UP.ord hCT dh)
    (.and (.ex (.and (UP.isOmega hCT .last) (.mem .last dh.old)))
      (.and (UP.ball hCT dh (.ex (.and (UP.isSucc hCT UT.last.old .last) (.mem .last dh.old.old))))
        (.all (.imp (UP.isVRankM dh.old .last)
          (UP.ball hCT .last (.all (.imp (UT.sub hCT .last UT.last.old)
            (.all (.neg (UP.isOnto hCT .last UT.last.old dh.old.old.old.old))))))))))

theorem closedRankM_iff {M h : V} (hM : IsVModel M) (hhM : h ∈ M) :
    ClosedRankM M h ↔ ClosedRank h := by
  have hvM : Ord h → vRank h ∈ M := fun oh => by
    rcases hM with ⟨κ, cκ, rfl⟩ | ⟨κ, cκ, rfl⟩
    · exact vRank_mem_vRank cκ.ord (ord_of_mem_vRank cκ.ord oh hhM)
    · rcases mem_succ.mp (ord_of_mem_vRank cκ.ord.succ oh hhM) with hlt | rfl
      · exact vRank_mem_vRank cκ.ord.succ (mem_succ.mpr (.inl hlt))
      · exact (mem_vRank_succ_iff cκ.ord).mpr fun _ h => h
  constructor
  · rintro ⟨oh, ⟨_, _, rfl, hω⟩, hlim, hnosurj⟩
    have hlim' : ∀ α, α ∈ h → succ α ∈ h := fun α hα => by
      obtain ⟨_, _, rfl, hs⟩ := hlim α hα; exact hs
    refine ⟨oh, hω, hlim', fun x hx s hs g hg => ?_⟩
    have hvhM : vRank h ∈ M := hvM oh
    have hsM : s ∈ M := hM.sub_closed (hM.trans _ hvhM x hx) hs
    have hgM : g ∈ M := by
      rcases hM with ⟨κ, cκ, rfl⟩ | ⟨κ, cκ, rfl⟩
      · exact ((IsClosedV.inBase ⟨κ, cκ, rfl⟩ hsM).fun_inBase (IsClosedV.inBase ⟨κ, cκ, rfl⟩ hhM) hg.1).mem
      · refine (mem_vRank_succ_iff cκ.ord).mpr fun z hz => ?_
        obtain ⟨u, hus, rfl⟩ := hg.1.mem.mp hz
        have huV : u ∈ vRank κ := ((mem_vRank_succ_iff cκ.ord).mp hsM) u hus
        have hguV : app g u ∈ vRank κ := ((mem_vRank_succ_iff cκ.ord).mp hhM) _ (hg.1.app hus)
        exact vRank_limit_op cκ.ord cκ.omega_mem cκ.limit huV hguV
    exact hnosurj (vRank h) hvhM ((isVRankM_iff hM oh hhM hvhM).mpr rfl) x hx s hsM hs g hgM hg
  · intro ch
    refine ⟨ch.ord, ⟨omega V, (InBase.omega hM).mem, rfl, ch.omega_mem⟩,
      fun α hα => ⟨succ α, hM.trans _ hhM _ (ch.limit α hα), rfl, ch.limit α hα⟩,
      fun Vh hVhM hVr x hx s _ hs g _ hg => ?_⟩
    rw [(isVRankM_iff hM ch.ord hhM hVhM).mp hVr] at hx
    exact ch.no_surj_vRank x hx s hs g hg

/-! ## Section 4: `TraceLawsM`, `MoveLawsM`, `ListAtM`, `IsMovedSetM`, `PassM` -/

/-- Relational `TraceLaws e h a` (exact when `IsFun e D D` and `h, a, pow a, funcs a h ⊆ D`). -/
def TraceLawsM (M e h a : V) : Prop :=
  (∀ eh, eh ∈ M → op h eh ∈ e → Ord eh) ∧
  (∀ A, A ∈ M → A ⊆ a → ∀ B, B ∈ M → B ⊆ a →
    ∀ C, C ∈ M → C = cap A B →
    ∀ eA, eA ∈ M → op A eA ∈ e → ∀ eB, eB ∈ M → op B eB ∈ e →
    ∀ eC, eC ∈ M → op C eC ∈ e → eC = cap eA eB) ∧
  (∀ A, A ∈ M → A ⊆ a → ∀ D, D ∈ M → D = diff a A →
    ∀ ea, ea ∈ M → op a ea ∈ e → ∀ eA, eA ∈ M → op A eA ∈ e →
    ∀ eD, eD ∈ M → op D eD ∈ e → eD = diff ea eA) ∧
  (∀ f, f ∈ M → IsFun f a h →
    ∀ ea, ea ∈ M → op a ea ∈ e → ∀ eh, eh ∈ M → op h eh ∈ e →
    ∀ ef, ef ∈ M → op f ef ∈ e → IsFun ef ea eh) ∧
  (∀ f, f ∈ M → IsFun f a h → ∀ g, g ∈ M → IsFun g a h →
    ∀ L, L ∈ M → IsLessRel M a f g L →
    ∀ ea, ea ∈ M → op a ea ∈ e → ∀ ef, ef ∈ M → op f ef ∈ e →
    ∀ eg, eg ∈ M → op g eg ∈ e → ∀ eL, eL ∈ M → op L eL ∈ e →
    IsLessRel M ea ef eg eL)

theorem UP.traceLawsM {Γ : Ctx V} {e h a : V → Γ.I → V}
    (de : UT IsVModel Γ e) (dh : UT IsVModel Γ h) (da : UT IsVModel Γ a) :
    UP IsVModel Γ (fun M i => TraceLawsM M (e M i) (h M i) (a M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  have d1 : UP IsVModel Γ (fun M i => ∀ eh, eh ∈ M → op (h M i) eh ∈ e M i → Ord eh) :=
    .all (.imp (UP.opMem hCT dh.old .last de.old) (UP.ord hCT .last))
  have d2 : UP IsVModel Γ (fun M i => ∀ A, A ∈ M → A ⊆ a M i → ∀ B, B ∈ M → B ⊆ a M i →
      ∀ C, C ∈ M → C = cap A B →
      ∀ eA, eA ∈ M → op A eA ∈ e M i → ∀ eB, eB ∈ M → op B eB ∈ e M i →
      ∀ eC, eC ∈ M → op C eC ∈ e M i → eC = cap eA eB) :=
    .all (.imp (UT.sub hCT .last da.old)
      (.all (.imp (UT.sub hCT .last da.old.old)
        (.all (.imp (UP.isCap hCT UT.last.old.old UT.last.old .last)
          (.all (.imp (UP.opMem hCT UT.last.old.old.old .last de.old.old.old.old)
            (.all (.imp (UP.opMem hCT UT.last.old.old.old .last de.old.old.old.old.old)
              (.all (.imp (UP.opMem hCT UT.last.old.old.old .last de.old.old.old.old.old.old)
                (UP.isCap hCT UT.last.old.old UT.last.old .last))))))))))))
  have d3 : UP IsVModel Γ (fun M i => ∀ A, A ∈ M → A ⊆ a M i → ∀ D, D ∈ M → D = diff (a M i) A →
      ∀ ea, ea ∈ M → op (a M i) ea ∈ e M i → ∀ eA, eA ∈ M → op A eA ∈ e M i →
      ∀ eD, eD ∈ M → op D eD ∈ e M i → eD = diff ea eA) :=
    .all (.imp (UT.sub hCT .last da.old)
      (.all (.imp (UP.isDiff hCT da.old.old UT.last.old .last)
        (.all (.imp (UP.opMem hCT da.old.old.old .last de.old.old.old)
          (.all (.imp (UP.opMem hCT UT.last.old.old.old .last de.old.old.old.old)
            (.all (.imp (UP.opMem hCT UT.last.old.old.old .last de.old.old.old.old.old)
              (UP.isDiff hCT UT.last.old.old UT.last.old .last))))))))))
  have d4 : UP IsVModel Γ (fun M i => ∀ f, f ∈ M → IsFun f (a M i) (h M i) →
      ∀ ea, ea ∈ M → op (a M i) ea ∈ e M i → ∀ eh, eh ∈ M → op (h M i) eh ∈ e M i →
      ∀ ef, ef ∈ M → op f ef ∈ e M i → IsFun ef ea eh) :=
    .all (.imp (UP.isFun hCT .last da.old dh.old)
      (.all (.imp (UP.opMem hCT da.old.old .last de.old.old)
        (.all (.imp (UP.opMem hCT dh.old.old.old .last de.old.old.old)
          (.all (.imp (UP.opMem hCT UT.last.old.old.old .last de.old.old.old.old)
            (UP.isFun hCT .last UT.last.old.old UT.last.old))))))))
  have d5 : UP IsVModel Γ (fun M i => ∀ f, f ∈ M → IsFun f (a M i) (h M i) →
      ∀ g, g ∈ M → IsFun g (a M i) (h M i) →
      ∀ L, L ∈ M → IsLessRel M (a M i) f g L →
      ∀ ea, ea ∈ M → op (a M i) ea ∈ e M i → ∀ ef, ef ∈ M → op f ef ∈ e M i →
      ∀ eg, eg ∈ M → op g eg ∈ e M i → ∀ eL, eL ∈ M → op L eL ∈ e M i →
      IsLessRel M ea ef eg eL) :=
    .all (.imp (UP.isFun hCT .last da.old dh.old)
      (.all (.imp (UP.isFun hCT .last da.old.old dh.old.old)
        (.all (.imp (UP.isLessRel hCT da.old.old.old UT.last.old.old UT.last.old .last)
          (.all (.imp (UP.opMem hCT da.old.old.old.old .last de.old.old.old.old)
            (.all (.imp (UP.opMem hCT UT.last.old.old.old.old .last de.old.old.old.old.old)
              (.all (.imp (UP.opMem hCT UT.last.old.old.old.old .last de.old.old.old.old.old.old)
                (.all (.imp (UP.opMem hCT UT.last.old.old.old.old .last de.old.old.old.old.old.old.old)
                  (UP.isLessRel hCT UT.last.old.old.old UT.last.old.old UT.last.old .last))))))))))))))
  exact .and d1 (.and d2 (.and d3 (.and d4 d5)))

theorem traceLawsM_iff {M e h a D : V} (hM : IsVModel M)
    (heM : e ∈ M) (hhB : InBase M h) (haB : InBase M a)
    (he : IsFun e D D) (hhD : h ∈ D) (haD : a ∈ D)
    (hpowD : pow a ⊆ D) (hfunD : funcs a h ⊆ D) :
    TraceLawsM M e h a ↔ TraceLaws e h a := by
  have hop : ∀ u, u ∈ D → op u (app e u) ∈ e ∧ app e u ∈ M := fun u hu => by
    have h1 := he.op_mem.mpr ⟨hu, rfl⟩
    exact ⟨h1, hM.val_mem heM h1⟩
  have heq : ∀ u v, op u v ∈ e → v = app e u := fun u v huv => (he.op_mem.mp huv).2
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have ho : Ord (app e h) := h1 _ (hop h hhD).2 (hop h hhD).1
    have hcap : ∀ A B, A ⊆ a → B ⊆ a → app e (cap A B) = cap (app e A) (app e B) := by
      intro A B hA hB
      have hAB : cap A B ⊆ a := fun z hz => hA z (mem_cap.mp hz).1
      exact h2 A (hM.sub_closed haB.mem hA) hA B (hM.sub_closed haB.mem hB) hB
        (cap A B) (hM.sub_closed haB.mem hAB) rfl
        _ (hop A (hpowD A (mem_pow.mpr hA))).2 (hop A (hpowD A (mem_pow.mpr hA))).1
        _ (hop B (hpowD B (mem_pow.mpr hB))).2 (hop B (hpowD B (mem_pow.mpr hB))).1
        _ (hop _ (hpowD _ (mem_pow.mpr hAB))).2 (hop _ (hpowD _ (mem_pow.mpr hAB))).1
    have hdiff : ∀ A, A ⊆ a → app e (diff a A) = diff (app e a) (app e A) := by
      intro A hA
      have hda : diff a A ⊆ a := fun z hz => (mem_diff.mp hz).1
      exact h3 A (hM.sub_closed haB.mem hA) hA (diff a A) (hM.sub_closed haB.mem hda) rfl
        _ (hop a haD).2 (hop a haD).1
        _ (hop A (hpowD A (mem_pow.mpr hA))).2 (hop A (hpowD A (mem_pow.mpr hA))).1
        _ (hop _ (hpowD _ (mem_pow.mpr hda))).2 (hop _ (hpowD _ (mem_pow.mpr hda))).1
    have hfun : ∀ f, IsFun f a h → IsFun (app e f) (app e a) (app e h) := fun f hf =>
      h4 f (haB.fun_inBase hhB hf).mem hf
        _ (hop a haD).2 (hop a haD).1 _ (hop h hhD).2 (hop h hhD).1
        _ (hop f (hfunD f (mem_funcs.mpr hf))).2 (hop f (hfunD f (mem_funcs.mpr hf))).1
    have hless : ∀ f g, IsFun f a h → IsFun g a h →
        app e (less a f g) = less (app e a) (app e f) (app e g) := by
      intro f g hf hg
      have hfM := (haB.fun_inBase hhB hf).mem
      have hgM := (haB.fun_inBase hhB hg).mem
      have hLsub : less a f g ⊆ a := fun z hz => (mem_less.mp hz).1
      have hLM := hM.sub_closed haB.mem hLsub
      have hLr := (isLessRel_iff hM.trans haB.mem hfM hgM hLM hf hg).mpr rfl
      have hrel := h5 f hfM hf g hgM hg (less a f g) hLM hLr
        _ (hop a haD).2 (hop a haD).1
        _ (hop f (hfunD f (mem_funcs.mpr hf))).2 (hop f (hfunD f (mem_funcs.mpr hf))).1
        _ (hop g (hfunD g (mem_funcs.mpr hg))).2 (hop g (hfunD g (mem_funcs.mpr hg))).1
        _ (hop _ (hpowD _ (mem_pow.mpr hLsub))).2 (hop _ (hpowD _ (mem_pow.mpr hLsub))).1
      exact (isLessRel_iff hM.trans (hop a haD).2 (hop f (hfunD f (mem_funcs.mpr hf))).2
        (hop g (hfunD g (mem_funcs.mpr hg))).2 (hop _ (hpowD _ (mem_pow.mpr hLsub))).2
        (hfun f hf) (hfun g hg)).mp hrel
    exact ⟨ho, hcap, hdiff, hfun, hless⟩
  · rintro ⟨ho, hcap, hdiff, hfun, hless⟩
    refine ⟨fun eh _ heh => (heq h eh heh).symm ▸ ho, ?_, ?_, ?_, ?_⟩
    · intro A _ hA B _ hB C _ hC eA _ heA eB _ heB eC _ heC
      rw [heq C eC heC, heq A eA heA, heq B eB heB, hC]; exact hcap A B hA hB
    · intro A _ hA C _ hC ea _ hea eA _ heA eC _ heC
      rw [heq C eC heC, heq a ea hea, heq A eA heA, hC]; exact hdiff A hA
    · intro f _ hf ea _ hea eh _ heh ef _ hef
      rw [heq f ef hef, heq a ea hea, heq h eh heh]; exact hfun f hf
    · intro f hfM hf g hgM hg L hLM hL ea heaM hea ef hefM hef eg hegM heg eL heLM heL
      have hLeq : L = less a f g := (isLessRel_iff hM.trans haB.mem hfM hgM hLM hf hg).mp hL
      rw [heq L eL heL, heq a ea hea, heq f ef hef, heq g eg heg, hLeq, hless f g hf hg]
      have h1 : app e a ∈ M := heq a ea hea ▸ heaM
      have h2 : app e f ∈ M := heq f ef hef ▸ hefM
      have h3 : app e g ∈ M := heq g eg heg ▸ hegM
      have h4 : less (app e a) (app e f) (app e g) ∈ M :=
        hM.sub_closed h1 (fun _ hz => (mem_less.mp hz).1)
      exact (isLessRel_iff hM.trans h1 h2 h3 h4 (hfun f hf) (hfun g hg)).mpr rfl

/-- Relational `MoveLaws p k D` (exact when `IsFun p (vRank θ) (vRank θ)`, `ClosedRank θ`, `k ∈ θ`). -/
def MoveLawsM (M p k D : V) : Prop :=
  op k k ∈ p ∧
  (∀ x, x ∈ k → ∀ px, px ∈ M → op x px ∈ p → x = px ∨ x ∈ px) ∧
  (∀ A, A ∈ M → A ⊆ k → ∀ pA, pA ∈ M → op A pA ∈ p →
    ∀ x, x ∈ k → ∀ px, px ∈ M → op x px ∈ p → (x ∈ A ↔ px ∈ pA)) ∧
  (∀ A, A ∈ M → A ⊆ k → ∀ pA, pA ∈ M → op A pA ∈ p → pA ⊆ k) ∧
  (∀ x, x ∈ k → TraceLawsM M p k x) ∧
  (∀ A, A ∈ M → A ⊆ k → ∀ x, x ∈ k → ∀ C, C ∈ M → C = cap A x →
    ∀ pA, pA ∈ M → op A pA ∈ p → ∀ px, px ∈ M → op x px ∈ p →
    ∀ pC, pC ∈ M → op C pC ∈ p → pC = cap pA px) ∧
  (∀ A, A ∈ M → A ⊆ k → ∀ pA, pA ∈ M → op A pA ∈ p →
    ∀ pD, pD ∈ M → op D pD ∈ p → (A ∈ D ↔ pA ∈ pD))

theorem UP.moveLawsM {Γ : Ctx V} {p k D : V → Γ.I → V}
    (dp : UT IsVModel Γ p) (dk : UT IsVModel Γ k) (dD : UT IsVModel Γ D) :
    UP IsVModel Γ (fun M i => MoveLawsM M (p M i) (k M i) (D M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  have d1 := UP.opMem hCT dk dk dp
  have d2 : UP IsVModel Γ (fun M i => ∀ x, x ∈ k M i → ∀ px, px ∈ M → op x px ∈ p M i → x = px ∨ x ∈ px) :=
    UP.ball hCT dk (.all (.imp (UP.opMem hCT UT.last.old .last dp.old.old)
      (.or (.eq UT.last.old .last) (.mem UT.last.old .last))))
  have d3 : UP IsVModel Γ (fun M i => ∀ A, A ∈ M → A ⊆ k M i → ∀ pA, pA ∈ M → op A pA ∈ p M i →
      ∀ x, x ∈ k M i → ∀ px, px ∈ M → op x px ∈ p M i → (x ∈ A ↔ px ∈ pA)) :=
    .all (.imp (UT.sub hCT .last dk.old)
      (.all (.imp (UP.opMem hCT UT.last.old .last dp.old.old)
        (UP.ball hCT dk.old.old (.all (.imp (UP.opMem hCT UT.last.old .last dp.old.old.old.old)
          (.iff (.mem UT.last.old UT.last.old.old.old) (.mem .last UT.last.old.old))))))))
  have d4 : UP IsVModel Γ (fun M i => ∀ A, A ∈ M → A ⊆ k M i → ∀ pA, pA ∈ M → op A pA ∈ p M i → pA ⊆ k M i) :=
    .all (.imp (UT.sub hCT .last dk.old)
      (.all (.imp (UP.opMem hCT UT.last.old .last dp.old.old) (UT.sub hCT .last dk.old.old))))
  have d5 : UP IsVModel Γ (fun M i => ∀ x, x ∈ k M i → TraceLawsM M (p M i) (k M i) x) :=
    UP.ball hCT dk (UP.traceLawsM dp.old dk.old .last)
  have d6 : UP IsVModel Γ (fun M i => ∀ A, A ∈ M → A ⊆ k M i → ∀ x, x ∈ k M i →
      ∀ C, C ∈ M → C = cap A x →
      ∀ pA, pA ∈ M → op A pA ∈ p M i → ∀ px, px ∈ M → op x px ∈ p M i →
      ∀ pC, pC ∈ M → op C pC ∈ p M i → pC = cap pA px) :=
    .all (.imp (UT.sub hCT .last dk.old)
      (UP.ball hCT dk.old (.all (.imp (UP.isCap hCT UT.last.old.old UT.last.old .last)
        (.all (.imp (UP.opMem hCT UT.last.old.old.old .last dp.old.old.old.old)
          (.all (.imp (UP.opMem hCT UT.last.old.old.old .last dp.old.old.old.old.old)
            (.all (.imp (UP.opMem hCT UT.last.old.old.old .last dp.old.old.old.old.old.old)
              (UP.isCap hCT UT.last.old.old UT.last.old .last)))))))))))
  have d7 : UP IsVModel Γ (fun M i => ∀ A, A ∈ M → A ⊆ k M i → ∀ pA, pA ∈ M → op A pA ∈ p M i →
      ∀ pD, pD ∈ M → op (D M i) pD ∈ p M i → (A ∈ D M i ↔ pA ∈ pD)) :=
    .all (.imp (UT.sub hCT .last dk.old)
      (.all (.imp (UP.opMem hCT UT.last.old .last dp.old.old)
        (.all (.imp (UP.opMem hCT dD.old.old.old .last dp.old.old.old)
          (.iff (.mem UT.last.old.old dD.old.old.old) (.mem UT.last.old .last)))))))
  exact .and d1 (.and d2 (.and d3 (.and d4 (.and d5 (.and d6 d7)))))

theorem moveLawsM_iff {M p k D θ : V} (hM : IsVModel M) (hpM : p ∈ M)
    (cθ : ClosedRank θ) (hkθ : k ∈ θ) (hkB : InBase M k) (hD : D ∈ KW k k)
    (hp : IsFun p (vRank θ) (vRank θ)) :
    MoveLawsM M p k D ↔ MoveLaws p k D := by
  have hcl := vRank_limit_closed cθ.ord cθ.omega_mem cθ.limit
  have hkV : k ∈ vRank θ := ord_mem_vRank cθ.ord hkθ
  have hpkV : pow k ∈ vRank θ := hcl.2.2.2.1 hkV
  have hp2V : pow (pow k) ∈ vRank θ := hcl.2.2.2.1 hpkV
  have hDV : D ∈ vRank θ := trans_vRank cθ.ord _ hp2V D (KW_sub k k D hD)
  have hpowD : ∀ x, x ∈ k → pow x ⊆ vRank θ := fun x hx A hA =>
    hcl.2.2.2.2 hkV (fun z hz => (cθ.ord.mem hkθ).mem_subset hx z ((mem_pow.mp hA) z hz))
  have hfunD : ∀ x, x ∈ k → funcs x k ⊆ vRank θ := fun x hx f hf =>
    trans_vRank cθ.ord _ (vRank_limit_funcs cθ.ord cθ.omega_mem cθ.limit
      (ord_mem_vRank cθ.ord (cθ.ord.mem_trans hkθ hx)) hkV) f hf
  have hop : ∀ u, u ∈ vRank θ → op u (app p u) ∈ p ∧ app p u ∈ M := fun u hu => by
    have h1 := hp.op_mem.mpr ⟨hu, rfl⟩
    exact ⟨h1, hM.val_mem hpM h1⟩
  have heq : ∀ u v, op u v ∈ p → v = app p u := fun u v huv => (hp.op_mem.mp huv).2
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨(heq k k h1).symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hxV : x ∈ vRank θ := ord_mem_vRank cθ.ord (cθ.ord.mem_trans hkθ hx)
      exact h2 x hx _ (hop x hxV).2 (hop x hxV).1
    · intro A hA x hx
      have hAV : A ∈ vRank θ := hcl.2.2.2.2 hkV hA
      have hxV : x ∈ vRank θ := ord_mem_vRank cθ.ord (cθ.ord.mem_trans hkθ hx)
      exact h3 A (hM.sub_closed hkB.mem hA) hA _ (hop A hAV).2 (hop A hAV).1
        x hx _ (hop x hxV).2 (hop x hxV).1
    · intro A hA
      have hAV : A ∈ vRank θ := hcl.2.2.2.2 hkV hA
      exact h4 A (hM.sub_closed hkB.mem hA) hA _ (hop A hAV).2 (hop A hAV).1
    · intro x hx
      have hxB : InBase M x := InBase.of_mem hM hkB.mem hx
      have hxV : x ∈ vRank θ := ord_mem_vRank cθ.ord (cθ.ord.mem_trans hkθ hx)
      exact (traceLawsM_iff hM hpM hkB hxB hp hkV hxV (hpowD x hx) (hfunD x hx)).mp (h5 x hx)
    · intro A hA x hx
      have hAV : A ∈ vRank θ := hcl.2.2.2.2 hkV hA
      have hxV : x ∈ vRank θ := ord_mem_vRank cθ.ord (cθ.ord.mem_trans hkθ hx)
      have hCV : cap A x ∈ vRank θ := hcl.2.2.2.2 hAV (cap_left_sub A x)
      exact h6 A (hM.sub_closed hkB.mem hA) hA x hx (cap A x) (hM.sub_closed hkB.mem (fun z hz => hA z (mem_cap.mp hz).1)) rfl
        _ (hop A hAV).2 (hop A hAV).1 _ (hop x hxV).2 (hop x hxV).1 _ (hop _ hCV).2 (hop _ hCV).1
    · intro A hA
      have hAV : A ∈ vRank θ := hcl.2.2.2.2 hkV hA
      exact h7 A (hM.sub_closed hkB.mem hA) hA _ (hop A hAV).2 (hop A hAV).1 _ (hop D hDV).2 (hop D hDV).1
  · rintro ⟨hfix, hmono, hpt, himg, htr, hcap, hd⟩
    refine ⟨hp.op_mem.mpr ⟨hkV, hfix.symm⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx px _ hpx; rw [heq x px hpx]; exact hmono x hx
    · intro A _ hA pA _ hpA x hx px _ hpx
      rw [heq A pA hpA, heq x px hpx]; exact hpt A hA x hx
    · intro A _ hA pA _ hpA; rw [heq A pA hpA]; exact himg A hA
    · intro x hx
      have hxB : InBase M x := InBase.of_mem hM hkB.mem hx
      have hxV : x ∈ vRank θ := ord_mem_vRank cθ.ord (cθ.ord.mem_trans hkθ hx)
      exact (traceLawsM_iff hM hpM hkB hxB hp hkV hxV (hpowD x hx) (hfunD x hx)).mpr (htr x hx)
    · intro A _ hA x hx C _ hC pA _ hpA px _ hpx pC _ hpC
      rw [heq C pC hpC, heq A pA hpA, heq x px hpx, hC]; exact hcap A hA x hx
    · intro A _ hA pA _ hpA pD _ hpD
      rw [heq A pA hpA, heq D pD hpD]; exact hd A hA

/-- Uniform relational predicate for `ListAt k s` (exact when `InBase M k`). -/
def ListAtM (M k s : V) : Prop :=
  ∃ ω, ω ∈ M ∧ ω = omega V ∧
  ∃ p1, p1 ∈ M ∧ p1 = pow k ∧
  ∃ p2, p2 ∈ M ∧ p2 = pow p1 ∧ IsFun s ω p2

theorem UP.listAtM {Γ : Ctx V} {k s : V → Γ.I → V}
    (dk : UT IsVModel Γ k) (ds : UT IsVModel Γ s) :
    UP IsVModel Γ (fun M i => ListAtM M (k M i) (s M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  have hCS : ∀ M : V, IsVModel M → ∀ x y : V, x ∈ M → y ⊆ x → y ∈ M := fun _ m _ _ => m.sub_closed
  exact .ex (.and (UP.isOmega hCT .last)
    (.ex (.and (UP.isPow hCT hCS dk.old.old .last)
      (.ex (.and (UP.isPow hCT hCS UT.last.old .last)
        (UP.isFun hCT ds.old.old.old UT.last.old.old .last))))))

theorem listAtM_iff {M k s : V} (hM : IsVModel M) (hkB : InBase M k) :
    ListAtM M k s ↔ ListAt k s := by
  constructor
  · rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, hf⟩; exact hf
  · intro hf
    exact ⟨omega V, (InBase.omega hM).mem, rfl, pow k, hkB.pow.mem, rfl,
      pow (pow k), hkB.pow.pow.mem, rfl, hf⟩

/-- Uniform relational predicate for `Z = movedSet t h` (exact when `IsFun t D D` and `h ⊆ D`). -/
def IsMovedSetM (M t h Z : V) : Prop :=
  ∀ x, x ∈ M → (x ∈ Z ↔ x ∈ h ∧ ∃ y, y ∈ M ∧ op x y ∈ t ∧ x ∈ y)

theorem UP.isMovedSetM {Γ : Ctx V} {t h Z : V → Γ.I → V}
    (dt : UT IsVModel Γ t) (dh : UT IsVModel Γ h) (dZ : UT IsVModel Γ Z) :
    UP IsVModel Γ (fun M i => IsMovedSetM M (t M i) (h M i) (Z M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  exact .all (.iff (.mem .last dZ.old)
    (.and (.mem .last dh.old)
      (.ex (.and (UP.opMem hCT UT.last.old .last dt.old.old) (.mem UT.last.old .last)))))

theorem isMovedSetM_iff {M t h Z D : V} (hM : IsVModel M)
    (htM : t ∈ M) (hhM : h ∈ M) (hZM : Z ∈ M)
    (ht : IsFun t D D) (hhD : h ⊆ D) :
    IsMovedSetM M t h Z ↔ Z = movedSet t h := by
  constructor
  · intro h; apply ext; intro x; rw [mem_movedSet]
    by_cases hxM : x ∈ M
    · rw [h x hxM]
      constructor
      · rintro ⟨hxh, y, _, hxy, hlt⟩
        have hy : y = app t x := (ht.op_mem.mp hxy).2
        exact ⟨hxh, hy ▸ hlt⟩
      · rintro ⟨hxh, hlt⟩
        have hop : op x (app t x) ∈ t := ht.op_mem.mpr ⟨hhD x hxh, rfl⟩
        exact ⟨hxh, app t x, hM.val_mem htM hop, hop, hlt⟩
    · exact ⟨fun hZ => (hxM (hM.trans _ hZM x hZ)).elim,
             fun ⟨hxh, _⟩ => (hxM (hM.trans _ hhM x hxh)).elim⟩
  · rintro rfl x _
    rw [mem_movedSet]
    constructor
    · rintro ⟨hxh, hlt⟩
      have hop : op x (app t x) ∈ t := ht.op_mem.mpr ⟨hhD x hxh, rfl⟩
      exact ⟨hxh, app t x, hM.val_mem htM hop, hop, hlt⟩
    · rintro ⟨hxh, y, _, hxy, hlt⟩
      have hy : y = app t x := (ht.op_mem.mp hxy).2
      exact ⟨hxh, hy ▸ hlt⟩

/-- Uniform relational predicate for `Pass h s t` (exact when `ListAt h s` and `IsFun t D D`, `h ⊆ D`). -/
def PassM (M h s t : V) : Prop :=
  ∃ Z, Z ∈ M ∧ IsMovedSetM M t h Z ∧
  ∃ ω, ω ∈ M ∧ ω = omega V ∧
  ∀ n, n ∈ ω → ∀ D, D ∈ M → op n D ∈ s → Z ∉ D

theorem UP.passM {Γ : Ctx V} {h s t : V → Γ.I → V}
    (dh : UT IsVModel Γ h) (ds : UT IsVModel Γ s) (dt : UT IsVModel Γ t) :
    UP IsVModel Γ (fun M i => PassM M (h M i) (s M i) (t M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  exact .ex (.and (UP.isMovedSetM dt.old dh.old .last)
    (.ex (.and (UP.isOmega hCT .last)
      (UP.ball hCT .last (.all (.imp (UP.opMem hCT UT.last.old .last ds.old.old.old.old)
        (.neg (.mem UT.last.old.old.old .last))))))))

theorem passM_iff {M h s t D : V} (hM : IsVModel M)
    (hhM : h ∈ M) (hsM : s ∈ M) (htM : t ∈ M)
    (hs : ListAt h s) (ht : IsFun t D D) (hhD : h ⊆ D) :
    PassM M h s t ↔ Pass h s t := by
  have hZM : movedSet t h ∈ M := hM.sub_closed hhM (movedSet_sub t h)
  constructor
  · rintro ⟨Z, hZin, hZdef, _, _, rfl, hpass⟩ n hn
    have hZeq : Z = movedSet t h := (isMovedSetM_iff hM htM hhM hZin ht hhD).mp hZdef
    subst hZeq
    have hop : op n (app s n) ∈ s := hs.op_mem.mpr ⟨hn, rfl⟩
    exact hpass n hn (app s n) (hM.val_mem hsM hop) hop
  · intro hpass
    refine ⟨movedSet t h, hZM, (isMovedSetM_iff hM htM hhM hZM ht hhD).mpr rfl,
      omega V, (InBase.omega hM).mem, rfl, fun n hn U _ hU => ?_⟩
    have hUeq : U = app s n := (hs.op_mem.mp hU).2
    exact hUeq.symm ▸ hpass n hn

end
end Bk
