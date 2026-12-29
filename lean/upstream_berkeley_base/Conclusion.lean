import Upper

/-!
# At most one Berkeley cardinal

Everything below is uniform in a model of first-order ZF.
The obstruction already holds for the four-formula fragment.
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V] {δ θ C : V}

/-- Even the weakened Berkeley property excludes every lower
proto-Berkeley ordinal with the same finite fragment. -/
theorem obstruction (large : WeakBerkeley θ) (small : WeakProto δ)
    (lt : δ ∈ θ) : False := by
  have ot := large.1
  obtain ⟨e,h,cp,hh,dh,u⟩ :=
    (large.2.2 δ lt).obtain_control (control_upper θ (record θ))
  have th := (u.bounds ot hh cp).2.1
  obtain ⟨b,s,w⟩ := u.series ot hh cp
  have yes := small.gives_move ot hh (cp.1.mem_subset dh)
    (th.kwf cp.1) w.list w.each (record θ)
  exact yes (u.no_move ot hh cp w)

/-- Uniqueness even for the finite fragment. -/
theorem weak_unique (a : WeakBerkeley δ) (b : WeakBerkeley θ) : δ = θ := by
  rcases a.1.trichotomy b.1 with h|h|h
  · exact (obstruction b a.proto h).elim
  · exact h
  · exact (obstruction a b.proto h).elim

theorem no_smaller_proto (large : Berkeley θ) (small : ProtoBerkeley δ)
    (lt : δ ∈ θ) : False := obstruction large.weak small.weak lt

theorem berkeley_unique (a : Berkeley δ) (b : Berkeley θ) : δ = θ :=
  weak_unique a.weak b.weak

/-- Initial ordinals, characterized by the absence of surjections from
strictly smaller ordinals. -/
def Cardinal (δ : V) : Prop :=
  Ord δ ∧ ∀ x, x ∈ δ → ∀ g, ¬ Onto g x δ

def BerkeleyCardinal (δ : V) := Cardinal δ ∧ Berkeley δ

theorem at_most_one_berkeley_cardinal (a : BerkeleyCardinal δ)
    (b : BerkeleyCardinal θ) : δ = θ := berkeley_unique a.2 b.2

def Unbounded (δ C : V) : Prop :=
  ∀ x, x ∈ δ → ∃ y, y ∈ C ∧ x ∈ y

def ClubAt (δ C : V) : Prop :=
  C ⊆ δ ∧ Unbounded δ C ∧
  ∀ α, α ∈ δ → α ≠ ∅ → Unbounded α (cap C α) → α ∈ C

def RegularUncountable (δ : V) : Prop :=
  Cardinal δ ∧ omega V ∈ δ ∧ Unbounded δ δ ∧
  ∀ a, a ∈ δ → ∀ g, IsFun g a δ →
    ∃ b, b ∈ δ ∧ ∀ x, x ∈ a → app g x ∈ b

def ClubBerkeley (δ : V) : Prop :=
  RegularUncountable δ ∧ ∀ M, TransSet M → δ ∈ M → ∀ C, ClubAt δ C →
    ∃ j c, Elementary M j ∧ CriticalAt j c ∧ c ∈ C

def LimitClubBerkeley (δ : V) : Prop :=
  ClubBerkeley δ ∧ ∀ η, η ∈ δ → ∃ x, x ∈ δ ∧ η ∈ x ∧ BerkeleyCardinal x

theorem club_tail (o : Ord δ) (lim : Unbounded δ δ) {η : V} (he : η ∈ δ) :
    ClubAt δ (sep δ (fun y => η ∈ y)) := by
  have eq : ∀ y, y ∈ sep δ (fun y => η ∈ y) ↔ y ∈ δ ∧ η ∈ y :=
    fun _ => mem_sep (by definable)
  refine ⟨fun _ h => ((eq _).mp h).1,?_,?_⟩
  · intro x hx
    rcases (o.mem he).trichotomy (o.mem hx) with l|e|r
    · obtain ⟨y,hy,hxy⟩ := lim _ hx
      exact ⟨y,(eq _).mpr ⟨hy,(o.mem hy).mem_trans hxy l⟩,hxy⟩
    · obtain ⟨y,hy,hxy⟩ := lim _ hx
      exact ⟨y,(eq _).mpr ⟨hy,e.symm ▸ hxy⟩,hxy⟩
    · obtain ⟨y,hy,hey⟩ := lim _ he
      exact ⟨y,(eq _).mpr ⟨hy,hey⟩,(o.mem hy).mem_trans hey r⟩
  · intro α ha hn hu
    obtain ⟨x,hx⟩ := exists_mem hn
    obtain ⟨y,hy,_⟩ := hu x hx
    obtain ⟨hc,hya⟩ := mem_cap.mp hy
    exact (eq _).mpr ⟨ha,(o.mem ha).mem_trans hya ((eq _).mp hc).2⟩

theorem ClubBerkeley.berkeley (c : ClubBerkeley δ) : BerkeleyCardinal δ := by
  have o := c.1.1.1
  refine ⟨c.1.1,o,neEmpty_of_mem c.1.2.1,?_⟩
  intro M tr d η he
  obtain ⟨j,k,s,cp,hk⟩ := c.2 M tr d _ (club_tail o c.1.2.2.1 he)
  obtain ⟨hd,hi⟩ := (mem_sep (by definable)).mp hk
  exact ⟨j,k,s,cp,hi,hd⟩

/-- No limit club Berkeley cardinal exists. This does not rule out an
individual club Berkeley cardinal. -/
theorem no_limit_club_berkeley : ¬ ∃ δ : V, LimitClubBerkeley δ := by
  rintro ⟨d,c,lim⟩
  obtain ⟨x,hx,_,small⟩ := lim _ c.1.2.1
  have e := at_most_one_berkeley_cardinal small c.berkeley
  exact mem_not_self d (e ▸ hx)

end
end Bk

#print axioms Bk.obstruction
#print axioms Bk.at_most_one_berkeley_cardinal
#print axioms Bk.no_limit_club_berkeley
