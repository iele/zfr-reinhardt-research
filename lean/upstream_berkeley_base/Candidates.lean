import Thin

/-!
# Finite tests replacing a satisfaction predicate

For each h, G(h)(s) records the least ordinal moved by an admissible map
passing the list s, if there is one. At h we demand respect only for the
previous rows of G. The resulting recursion is on a set of ordinals in
the given model. This avoids coding the model's satisfaction relation.
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def Pass (h s t : V) : Prop :=
  ∀ n, n ∈ omega V → movedSet t h ∉ app s n

def Respects (θ G k t : V) : Prop :=
  ∀ s, s ∈ arena θ → app t s = s → app (app G k) s ∈ k →
    app t (app (app G k) s) = app (app G k) s

def Good (θ G h t : V) : Prop :=
  (∀ x, x ∈ h → app t x ∈ h ∧ (x = app t x ∨ x ∈ app t x)) ∧
  (∀ k, k ∈ h → app t k = k → Tests θ k t ∧ Respects θ G k t)

def witnesses (θ G h s : V) : V :=
  sep h (fun x => ∃ t, t ∈ funcs (arena θ) (arena θ) ∧
    Good θ G h t ∧ Pass h s t ∧ app t x ≠ x)

def first (a : V) : V := desc (fun x => x ∈ a ∧ ∀ y, y ∈ a → x ⊆ y)

def makeRow (θ h G : V) : V :=
  graph (arena θ) (fun s => first (witnesses θ G h s))

def record (θ : V) : V := recGraph θ (fun x y => x ∈ y) (makeRow θ)

section Formulas
variable {Γ : Ctx V} {a h s t G : Γ.I → V}
theorem Pass_df (dh : DT Γ h) (ds : DT Γ s) (dt : DT Γ t) :
    DP Γ (fun i => Pass (h i) (s i) (t i)) := by
  unfold Pass
  definable

theorem base_df (da : DT Γ a) : DT Γ (fun i => base (a i)) := by
  unfold base
  definable
theorem shelf_df (da : DT Γ a) : DT Γ (fun i => shelf (a i)) := by
  unfold shelf
  definable
theorem arena_df (da : DT Γ a) : DT Γ (fun i => arena (a i)) := by
  unfold arena
  definable

theorem Respects_df (da : DT Γ a) (dG : DT Γ G) (dh : DT Γ h) (dt : DT Γ t) :
    DP Γ (fun i => Respects (a i) (G i) (h i) (t i)) := by
  unfold Respects
  definable

theorem Good_df (da : DT Γ a) (dG : DT Γ G) (dh : DT Γ h) (dt : DT Γ t) :
    DP Γ (fun i => Good (a i) (G i) (h i) (t i)) := by
  unfold Good
  definable

theorem witnesses_df (da : DT Γ a) (dG : DT Γ G) (dh : DT Γ h) (ds : DT Γ s) :
    DT Γ (fun i => witnesses (a i) (G i) (h i) (s i)) := by
  unfold witnesses
  definable

theorem first_df (da : DT Γ a) : DT Γ (fun i => first (a i)) := by
  unfold first
  definable

theorem makeRow_df (da : DT Γ a) (dh : DT Γ h) (dG : DT Γ G) :
    DT Γ (fun i => makeRow (a i) (h i) (G i)) := by
  unfold makeRow
  definable
end Formulas

variable {θ G H h k s t x y a : V}

theorem mem_witnesses : x ∈ witnesses θ G h s ↔ x ∈ h ∧
    ∃ t, t ∈ funcs (arena θ) (arena θ) ∧ Good θ G h t ∧ Pass h s t ∧ app t x ≠ x :=
  mem_sep (by definable)

theorem first_mem (oh : Ord h) (sub : a ⊆ h) (hn : a ≠ ∅) : first a ∈ a := by
  obtain ⟨z,hz,hmin⟩ := oh.minimal sub hn
  have eq : first a = z := by
    apply desc_eq (p := fun x => x ∈ a ∧ ∀ y, y ∈ a → x ⊆ y) ⟨hz,hmin⟩
    intro w hw
    exact ext fun u => ⟨hw.2 z hz u,hmin w hw.1 u⟩
  rw [eq]
  exact hz

theorem app_eq_on {u v y : V} (he : ∀ z, op y z ∈ u ↔ op y z ∈ v) :
    app u y = app v y := by
  unfold app
  exact congrArg desc (funext fun z => propext (he z))

theorem Good.agree (he : ∀ k, k ∈ h → app G k = app H k)
    (hg : Good θ G h t) : Good θ H h t := by
  refine ⟨hg.1,?_⟩
  intro k hk e
  have r := hg.2 k hk e
  refine ⟨r.1,?_⟩
  unfold Respects
  rw [←he _ hk]
  exact r.2

theorem makeRow_local (ot : Ord θ) : PredLocal θ (fun x y => x ∈ y) (makeRow θ) := by
  intro h hh u v he
  have r : ∀ k, k ∈ h → app u k = app v k :=
    fun k hk => app_eq_on (he k (ot.mem_trans hh hk) hk)
  have eq : ∀ s, witnesses θ u h s = witnesses θ v h s := by
    intro s
    apply ext
    intro x
    rw [mem_witnesses,mem_witnesses]
    constructor
    · rintro ⟨hx,t,ht,g,p,m⟩
      exact ⟨hx,t,ht,Good.agree r g,p,m⟩
    · rintro ⟨hx,t,ht,g,p,m⟩
      exact ⟨hx,t,ht,Good.agree (fun k hk => (r k hk).symm) g,p,m⟩
  exact congrArg (graph (arena θ)) (funext fun s => congrArg first (eq s))

theorem record_spec (ot : Ord θ) (hh : h ∈ θ) (hs : s ∈ arena θ) :
    app (app (record θ) h) s = first (witnesses θ (record θ) h s) := by
  have he : app (record θ) h = makeRow θ h (record θ) :=
    (mem_wfOn θ).rec_eq (by definable) (by definable) (makeRow_local ot) hh
  rw [he,makeRow,app_graph (by definable) hs]

theorem record_witness (ot : Ord θ) (hh : h ∈ θ) (hs : s ∈ arena θ)
    (hn : witnesses θ (record θ) h s ≠ ∅) :
    app (app (record θ) h) s ∈ witnesses θ (record θ) h s := by
  rw [record_spec ot hh hs]
  exact first_mem (ot.mem hh) (fun _ hx => (mem_witnesses.mp hx).1) hn

end
end Bk
