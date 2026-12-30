import Verify
import DownwardBarrierCore
import OneExtendibleCliff

/-!
# Team 8-A Kernel Verification Audit (`Bk.ModelsZFAxioms`)

Lifts all headline downward-push theorems of Team 8-A directly to first-order models
of `ZF` (`Bk.ModelsZFAxioms V`), along with explicit non-vacuity and non-degeneracy
audits, and prints exact axiom dependencies for kernel replay (`leanchecker --fresh`).
-/

set_option autoImplicit false

namespace Bk

variable {V : Type} [Membership V V]

theorem ModelsZFAxioms.no_twoCall_proto (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, TwoCallProto δ := by
  letI := m.modelsZF.interface
  exact _root_.Bk.no_twoCall_proto

theorem ModelsZFAxioms.twinSeries_infinite_aperiodic_orbit (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {δ h d e b s : V},
      Ord δ → Ord h → Thin h → δ ∈ h →
      Landing h d → Landing h e → app d h ∈ app e h →
      (∀ z, z ∈ δ → app d z = app e z) → TwinSeries h d e b s →
      ∃ p_low : V,
        (∀ {M q : V}, TransSet M → Fragment M q → p_low ∈ M → app q p_low = p_low →
          LowerMap (succ h) (localRecord (succ h)) q) ∧
        ∀ {M q c : V}, TransSet M → Fragment M q →
          p_low ∈ M → app q p_low = p_low →
          h ∈ M → app q h = h → s ∈ M →
          c ∈ δ → app q c ≠ c →
          ∀ k1 k2 : Nat, k1 ≠ k2 → iterApp q k1 s ≠ iterApp q k2 s := by
  letI := m.modelsZF.interface
  intro δ h d e b s od oh th dh md me kl agree w
  exact _root_.Bk.twinSeries_infinite_aperiodic_orbit od oh th dh md me kl agree w

theorem ModelsZFAxioms.no_omegaClosed_proto_berkeley (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ ρ : V, CofGtOmega ρ → ¬ ∃ δ : V, OmegaClosedProtoBerkeley δ := by
  letI := m.modelsZF.interface
  exact fun _ hρ => _root_.Bk.no_omegaClosed_proto_berkeley hρ

theorem ModelsZFAxioms.no_iterSucc_proto_berkeley (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ n : Nat, ¬ ∃ δ : V, IterSuccProtoBerkeley n δ := by
  letI := m.modelsZF.interface
  exact _root_.Bk.no_iterSucc_proto_berkeley

theorem ModelsZFAxioms.no_1extendible_TR2 (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V, ¬ (OneExtendible κ ∧ TR2Minus κ) := by
  letI := m.modelsZF.interface
  exact _root_.Bk.no_1extendible_TR2

theorem ModelsZFAxioms.no_1extendible_P2_fixing (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V, ¬ (OneExtendible κ ∧ P2Fixing κ) := by
  letI := m.modelsZF.interface
  exact _root_.Bk.no_1extendible_P2_fixing

theorem ModelsZFAxioms.nonvacuity_and_nondegeneracy_audit_8A (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    (∀ δ p ρ : V, CofGtOmega ρ →
      let M := omegaPinHull δ p ρ
      TransSet M ∧ δ ∈ M ∧ OmegaClosed M ∧ Elementary M (graph M (fun x => x))) ∧
    (∀ κ : V, OneExtendible κ →
      ClosedRank κ ∧ Thin κ ∧ Cardinal κ ∧ omega V ∈ κ) ∧
    (∀ κ q c : V, ClosedRank κ → Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      omega V ∈ c ∧ (∀ x, x ∈ c → succ x ∈ c) ∧ Cardinal c) := by
  letI := m.modelsZF.interface
  exact ⟨fun _ _ _ hρ => _root_.Bk.omegaClosed_nonvacuity hρ,
         fun _ h => _root_.Bk.oneExtendible_nondegeneracy h,
         fun _ _ _ cκ eq cqc hc => _root_.Bk.TR2Minus_crit_cardinal cκ eq cqc hc⟩

end Bk

#print axioms Bk.ModelsZFAxioms.no_twoCall_proto
#print axioms Bk.ModelsZFAxioms.twinSeries_infinite_aperiodic_orbit
#print axioms Bk.ModelsZFAxioms.no_omegaClosed_proto_berkeley
#print axioms Bk.ModelsZFAxioms.no_iterSucc_proto_berkeley
#print axioms Bk.ModelsZFAxioms.no_1extendible_TR2
#print axioms Bk.ModelsZFAxioms.no_1extendible_P2_fixing
#print axioms Bk.ModelsZFAxioms.nonvacuity_and_nondegeneracy_audit_8A
