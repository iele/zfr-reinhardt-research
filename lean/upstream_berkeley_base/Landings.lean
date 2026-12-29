import Escape
import ThinHeights
import LocalRows

/-!
# Transport tests at a variable height

The definition of Landing only asks for a fixed finite collection of
laws at h. It makes no reference to the auxiliary ordinal θ used to
obtain them. This independence is what lets us apply Replacement to
images predicted from a restriction, even when θ varies.
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def testMaps (h : V) : V := funcs (arena (succ h)) (arena (succ h))

def CarryLists (h j : V) : Prop :=
  (∀ D, D ∈ KW h h → app j D ∈ KW (app j h) (app j h)) ∧
  (∀ s, ListAt h s →
    ListAt (app j h) (app j s) ∧
    (∀ n, n ∈ omega V → app j (app s n) = app (app j s) n) ∧
    app j (row h s) = row (app j h) (app j s))

def CarryMaps (h j : V) : Prop :=
  ∀ t, t ∈ testMaps h → LocalGood h t →
    LocalGood (app j h) (app j t) ∧
    app j (movedSet t h) = movedSet (app j t) (app j h) ∧
    ∀ x, x ∈ h → app j (app t x) = app (app j t) (app j x)

def Landing (h j : V) : Prop :=
  Thin (app j h) ∧ TraceLaws j h h ∧
  (∀ x, x ∈ h → app j x ∈ app j h) ∧
  (∀ x, x ∈ h → ∀ y, y ∈ h → x ∈ y → app j x ∈ app j y) ∧
  CarryLists h j ∧ CarryMaps h j

section Formulas
variable {Γ : Ctx V} {u v : Γ.I → V}

theorem testMaps_df (du : DT Γ u) : DT Γ (fun i => testMaps (u i)) := by
  unfold testMaps
  definable

theorem CarryLists_df (du : DT Γ u) (dv : DT Γ v) :
    DP Γ (fun i => CarryLists (u i) (v i)) := by
  unfold CarryLists
  definable

theorem CarryMaps_df (du : DT Γ u) (dv : DT Γ v) :
    DP Γ (fun i => CarryMaps (u i) (v i)) := by
  unfold CarryMaps
  definable

theorem landing_def : D₂ (Landing (V := V)) := by
  unfold Landing
  definable

end Formulas

variable {h j θ x δ : V}

theorem Landing.ord (m : Landing h j) : Ord (app j h) := m.2.1.1

theorem Landing.kw (m : Landing h j) {D : V} (hd : D ∈ KW h h) :
    app j D ∈ KW (app j h) (app j h) := m.2.2.2.2.1.1 D hd

theorem Landing.trace (m : Landing h j) (hx : x ∈ app j h) :
    Bk.trace j h x ∈ KW h h :=
  trace_mem_KW m.2.1 hx (fun bad => (mem_not_self _ bad).elim)

theorem control_carryMaps (ot : Ord θ) :
    Control (fun j => ∀ h, h ∈ θ → CarryMaps h j) := by
  let M := un (repl θ testMaps)
  have i : ∀ h, h ∈ θ → testMaps h ⊆ M := fun h hh _ ht =>
    mem_un.mpr ⟨_,(mem_repl (show T₁ testMaps by definable)).mpr ⟨h,hh,rfl⟩,ht⟩
  have c := (control_pred2 θ M LocalGood (by definable)).and
    ((control_op2 M θ movedSet (by definable)).and (control_op2 M θ app (by definable)))
  apply c.imply
  rintro j ⟨good,moves,ev⟩ h hh t ht g
  have it := i h hh t ht
  exact ⟨(good _ hh _ it).mp g, moves _ it _ hh,fun _ hx => ev _ it _ (ot.mem_trans hh hx)⟩

theorem control_landing (θ : V) (ot : Ord θ) :
    Control (fun j => ∀ h, h ∈ θ → Thin h → Landing h j) := by
  have c := ((control_thinAction θ).and
    (control_op2 θ (arena θ) row (by definable))).and (control_carryMaps ot)
  apply c.imply
  rintro j ⟨⟨m,rows⟩,maps⟩ h hh th
  have bh := ot.mem_subset hh
  have ar : ∀ x, x ∈ h → x ∈ arena θ :=
    fun _ hx => arena_ord ot (ot.mem_trans hh hx)
  refine ⟨(m.thin _ hh).mp th, m.traceLaws ot (agree_refl _ _) hh hh,
    fun _ hx => (m.mem _ (ar _ hx) _ (arena_ord ot hh)).mp hx,
    fun _ hx _ hy => (m.mem _ (ar _ hx) _ (ar _ hy)).mp,
    ⟨fun _ hd => (m.kw _ hh _ (arena_ultra ot bh hd)).mp hd,?_⟩,maps _ hh⟩
  intro s ls
  have hs := arena_countable ot bh ls
  refine ⟨(m.lists _ hh _ hs).mp ls,?_,rows _ hh _ hs⟩
  intro n hn
  rw [m.eval _ hs _ (arena_num ot hn),m.num _ hn]

theorem WeakProto.two_maps (pr : WeakProto δ) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ Landing h d ∧ Landing h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) :=
  pr.fork (fun _ ha => exists_thin_above ha) landing_def control_landing
    (fun _ _ m => m.ord)

end
end Bk
