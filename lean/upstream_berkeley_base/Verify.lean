import Derivation
import FiniteNames

/-!
# The Berkeley obstruction from the first-order axioms of ZF
-/
set_option autoImplicit false
namespace Bk

theorem zf_entails_obstruction : ZFEntails Test.sentence :=
  fun _ _ m => m.modelsZF.obstruction

theorem zf_entails_no_proto : ZFEntails Test.singleSentence :=
  fun _ _ m => m.modelsZF.single_obstruction

/-- A derivation in the finite tableau calculus, using only first-order ZF. -/
theorem zf_proves_no_proto : ZFProves Test.singleSentence :=
  zf_entails_no_proto.complete

theorem zf_proves_obstruction : ZFProves Test.sentence :=
  zf_entails_obstruction.complete

variable {V : Type} [Membership V V]

theorem ModelsZFAxioms.no_proto (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, ProtoBerkeley δ := by
  letI := m.modelsZF.interface
  exact fun ⟨δ,p⟩ => no_proto_berkeley δ p

theorem ModelsZFAxioms.no_berkeley (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, BerkeleyCardinal δ := by
  letI := m.modelsZF.interface
  exact no_berkeley_cardinal

theorem ModelsZFAxioms.no_club (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, ClubBerkeley δ := by
  letI := m.modelsZF.interface
  exact no_club_berkeley

theorem ModelsZFAxioms.at_most_one (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ θ : V, BerkeleyCardinal δ → BerkeleyCardinal θ → δ = θ := by
  letI := m.modelsZF.interface
  exact fun _ _ => at_most_one_berkeley_cardinal

theorem ModelsZFAxioms.no_limit_club_berkeley (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, LimitClubBerkeley δ := m.modelsZF.no_limit

end Bk

#check Bk.zf_proves_no_proto
#print axioms Bk.zf_proves_no_proto
#print axioms Bk.zf_proves_obstruction
#print axioms Bk.zf_completeness
#check Bk.zf_entails_no_proto
#print axioms Bk.zf_entails_no_proto
#print axioms Bk.ModelsZFAxioms.no_proto
#print axioms Bk.ModelsZFAxioms.no_berkeley
#print axioms Bk.ModelsZFAxioms.no_club
#check Bk.zf_entails_obstruction
#print axioms Bk.zf_entails_obstruction
#print axioms Bk.ModelsZFAxioms.at_most_one
#print axioms Bk.ModelsZFAxioms.no_limit_club_berkeley
#print axioms Bk.Audit.finite_iff_ZF
#print axioms Bk.Audit.finite_iff_elementary
#print axioms Bk.Audit.finite_iff_proto
#print axioms Bk.Audit.reduction_rel
#print axioms Bk.Audit.finiteZF_no_relFour
#print axioms Bk.Audit.finiteZF_no_proto
