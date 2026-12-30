import Verify
import DownwardBarrierCore
import OneExtendibleCliff
import ProtoBerkeleyCore

/-!
# Team 9-A Verification Module: Pure-`ZF` Refutations of `L_ω(A)`, `V_ω(A)`, and `V_α(A)`-Proto-Berkeley,
# Empty-Pass Obstructions (`Z(κ, s) = ∅`, `Z(h, s) = ∅`), Countable-Ordinal-Sequence Cliffs (ZERO `UA_wf`),
# Infinite Aperiodic Orbit Intersection, and Finite-vs-Infinite Ultrafilter Union Barrier

Every theorem below is lifted directly to `Bk.ModelsZFAxioms V` (arbitrary first-order models of `ZF`),
compiled with `-DwarningAsError=true`, audited via `#print axioms` (expecting only
`[propext, Classical.choice, Quot.sound]`), and replayed with `leanchecker --fresh Verify9A`.
-/

set_option autoImplicit false

namespace Bk

variable {V : Type} [Membership V V]

/-! ## Target 1: `L_ω(A)`-Proto-Berkeley, `V_ω(A)`-Proto-Berkeley, `V_α(A)`-Proto-Berkeley, and Rank-`κ+ω` Above `V_{κ+1}` -/

/-- **Theorem 1A (`L_ω(A)`-Proto-Berkeley Refuted Unconditionally in Pure `ZF`):**
No ordinal `δ` satisfies `∀ transitive A ∋ δ, ∃ q : L_ω(A) ≺ L_ω(A), crit(q) < δ`.
Requires ZERO `CofGtOmega` and uses full textbook internal Gödel definability `gDef`. -/
theorem ModelsZFAxioms.no_lOmega_proto_berkeley (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, LOmegaProtoBerkeley δ := by
  letI := m.modelsZF.interface
  exact Bk.no_lOmega_proto_berkeley

/-- **Theorem 1B (`V_ω(A)`-Proto-Berkeley Refuted Unconditionally in Pure `ZF`):**
No ordinal `δ` satisfies `∀ transitive A ∋ δ, ∃ q : V_ω(A) ≺ V_ω(A), crit(q) < δ`. -/
theorem ModelsZFAxioms.no_vOmega_proto_berkeley (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, VOmegaProtoBerkeley δ := by
  letI := m.modelsZF.interface
  exact Bk.no_vOmega_proto_berkeley

/-- **Theorem 1C (`V_α(A)`-Proto-Berkeley Refuted for EVERY Nonzero Limit Ordinal `α` in Pure `ZF`):**
For every nonzero limit ordinal `α`, no ordinal `δ` satisfies
`∀ transitive A ∋ δ, ∃ q : V_α(A) ≺ V_α(A), crit(q) < δ`. -/
theorem ModelsZFAxioms.no_vLevel_limit_proto_berkeley (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ α : V, LimOrd α → ¬ ∃ δ : V, VLevelProtoBerkeley α δ := by
  letI := m.modelsZF.interface
  exact fun _ hα => Bk.no_vLevel_limit_proto_berkeley hα

/-- **Theorem 1D-L (Sharp Rank-`κ + ω` Refutation Above `V_{κ+1}` for `L_ω(A')`):**
At every 1-extendible cardinal `κ` (`p : V_{κ+1} ≺ V_{H+1}`, `crit(p) = κ`), the minimal transitive
singleton-tower extension `A' = V_{κ+1} ∪ {singIter S* n : n ∈ ω}` (strictly inside `V_{κ + ω}`)
admits NO non-trivial `Elementary (lOmega A') q` with `crit(q) < κ` (without assuming `q(κ) = κ`). -/
theorem ModelsZFAxioms.no_1extendible_lOmega_above_Vkp1 (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      ¬ ∃ q c, Elementary (lOmega (oneExtSingBase κ p)) q ∧ CriticalAt q c ∧ c ∈ κ := by
  letI := m.modelsZF.interface
  exact fun _ _ _ oκ oH ep cp => Bk.no_1extendible_lOmega_above_Vkp1 oκ oH ep cp

/-- **Theorem 1D-V (Sharp Rank-`κ + ω` Refutation Above `V_{κ+1}` for `V_ω(A')`):** -/
theorem ModelsZFAxioms.no_1extendible_vOmega_above_Vkp1 (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      ¬ ∃ q c, Elementary (vOmega (oneExtSingBase κ p)) q ∧ CriticalAt q c ∧ c ∈ κ := by
  letI := m.modelsZF.interface
  exact fun _ _ _ oκ oH ep cp => Bk.no_1extendible_vOmega_above_Vkp1 oκ oH ep cp

/-! ## Target 2: Empty-Pass Obstructions, Countable-Ordinal-Sequence Cliffs (ZERO `UA_wf`), Orbit Intersection, and Finite-Perm Barrier -/

/-- **Theorem 2A (1-Extendible Empty-Pass Obstruction `Z(κ, s) = ∅` in Pure `ZF`):**
Clean export of the empty-pass obstruction: at every 1-extendible witness `p : V_{κ+1} ≺ V_{H+1}`,
no `q : V_κ ≺ V_κ` with `crit(q) < κ` can satisfy `Pass κ (oneExtSeries κ p) q`. -/
theorem ModelsZFAxioms.oneExtendible_empty_pass_obstruction (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      ¬ ∃ q c, Elementary (vRank κ) q ∧ CriticalAt q c ∧ c ∈ κ ∧
        Pass κ (oneExtSeries κ p) q := by
  letI := m.modelsZF.interface
  exact fun _ _ _ oκ oH ep cp => Bk.oneExtendible_empty_pass_obstruction oκ oH ep cp

/-- **Theorem 2B (General `TwoMaps` Empty-Pass Obstruction `Z(h, s) = ∅` in Pure `ZF`):**
For every `TwoMaps` fork `(h, d, e)` at `δ` and every `TwinSeries h d e b s`, no `t ∈ testMaps h`
with `LocalGood h t` moving an ordinal below `δ` satisfies `Pass h s t`. -/
theorem ModelsZFAxioms.twoMaps_empty_pass_obstruction (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ h d e b s : V, Ord δ → Ord h → δ ∈ h →
      Landing h d → Landing h e → app d h ∈ app e h →
      (∀ z, z ∈ δ → app d z = app e z) → TwinSeries h d e b s →
      ¬ ∃ t x, t ∈ testMaps h ∧ LocalGood h t ∧ Pass h s t ∧ x ∈ δ ∧ app t x ≠ x := by
  letI := m.modelsZF.interface
  exact fun _ _ _ _ _ _ od oh dh md me kl agree w =>
    Bk.twoMaps_empty_pass_obstruction od oh dh md me kl agree w

/-- **Theorem 2C (1-Extendible Countable-Seed-Fixing Refutation — ZERO `UA_wf`, ZERO `P²(κ)`):**
For every 1-extendible witness `p : V_{κ+1} ≺ V_{H+1}`, no `q : V_H ≺ V_H` with `crit(q) < κ`
can fix every ordinal in the countable seed sequence `oneExtSeed κ p : ω → H`. -/
theorem ModelsZFAxioms.oneExtendible_no_seed_fixing (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      ¬ ∃ q c, Elementary (vRank H) q ∧ CriticalAt q c ∧ c ∈ κ ∧
        ∀ n, n ∈ omega V → app q (app (oneExtSeed κ p) n) = app (oneExtSeed κ p) n := by
  letI := m.modelsZF.interface
  exact fun _ _ _ oκ oH ep cp => Bk.oneExtendible_no_seed_fixing oκ oH ep cp

/-- **Theorem 2C' (Refutation of `OneExtendible κ ∧ OrdSeqFixing κ` in Pure `ZF` — ZERO `UA_wf`):** -/
theorem ModelsZFAxioms.no_1extendible_OrdSeqFixing (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V, ¬ (OneExtendible κ ∧ OrdSeqFixing κ) := by
  letI := m.modelsZF.interface
  exact Bk.no_1extendible_OrdSeqFixing

/-- **Theorem 2D (Lexicographic-Minimization Obstruction for `DC` / `OD` Series Selection):**
No 1-extendible witness `p : V_{κ+1} ≺ V_{H+1}` can realize a Ketonen-rank sequence `r : ω → H`
fixed (along with `κ`) by any `q : V_H ≺ V_H` with `crit(q) < κ`. -/
theorem ModelsZFAxioms.no_lex_min_oneExtSeries (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p r q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      (∀ n, n ∈ omega V → app (kRank κ κ) (app (oneExtSeries κ p) n) = app r n) →
      Elementary (vRank H) q → CriticalAt q c → c ∈ κ → app q κ = κ →
      (∀ n, n ∈ omega V → app q (app r n) = app r n) → False := by
  letI := m.modelsZF.interface
  exact fun _ _ _ _ _ _ oκ oH ep cp hreal eq cqc hcκ hqκ hqr =>
    Bk.no_lex_min_oneExtSeries oκ oH ep cp hreal eq cqc hcκ hqκ hqr

/-- **Theorem 2E (`TwoMaps` Countable-Ordinal-Sequence Cliff — ZERO `OneExtendible`, ZERO `UA_wf`):** -/
theorem ModelsZFAxioms.twoMaps_no_rank_seq_fixing (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ h d e b s θ q x : V, Ord δ → Ord h → Thin h → δ ∈ h →
      Landing h d → Landing h e → app d h ∈ app e h →
      (∀ z, z ∈ δ → app d z = app e z) → TwinSeries h d e b s →
      Ord θ → h ∈ θ → (∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ θ) →
      Action θ q → LowerMap (succ h) (localRecord (succ h)) q →
      app q h = h → x ∈ δ → app q x ≠ x →
      ¬ ∀ n, n ∈ omega V → app q (app (kRank h h) (app s n)) = app (kRank h h) (app s n) := by
  letI := m.modelsZF.interface
  exact fun _ _ _ _ _ _ _ _ _ od oh th dh md me kl agree w oθ hhθ hbnd act lm eqh hx hmove =>
    Bk.twoMaps_no_rank_seq_fixing od oh th dh md me kl agree w oθ hhθ hbnd act lm eqh hx hmove

/-- **Theorem 2E' (Pure-`ZF` Refutation of `Call1Holds δ ∧ OrdSeqCall2 δ` — ZERO `OneExtendible`, ZERO `UA_wf`):** -/
theorem ModelsZFAxioms.no_twoCall_ordSeq (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, Call1Holds δ ∧ OrdSeqCall2 δ := by
  letI := m.modelsZF.interface
  exact Bk.no_twoCall_ordSeq

/-- **Theorem 2F (Orbit Propagation, Infinite Aperiodicity, and Universal Orbit Intersection Containment):** -/
theorem ModelsZFAxioms.oneExtendible_orbit_intersection_and_aperiodic (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ τ κ H p k c : V, ClosedRank τ → H ∈ τ →
      Elementary (vRank τ) k → CriticalAt k c → c ∈ κ → app k κ = κ →
      Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      (∀ m : Nat, iterApp k m H ∈ τ ∧ Ord (iterApp k m H) ∧
        ElemEmb (vRank (succ κ)) (vRank (succ (iterApp k m H))) (iterApp k m p) ∧
        CriticalAt (iterApp k m p) κ ∧
        oneExtSeries κ (iterApp k m p) = iterApp k m (oneExtSeries κ p)) ∧
      (∀ m n : Nat, m ≠ n → iterApp k m (oneExtSeries κ p) ≠ iterApp k n (oneExtSeries κ p)) ∧
      (∀ q x, Elementary (vRank κ) q → x ∈ κ → app q x ≠ x →
        ∀ m : Nat, ∃ n, n ∈ omega V ∧ movedSet q κ ∈ app (iterApp k m (oneExtSeries κ p)) n) := by
  letI := m.modelsZF.interface
  exact fun _ _ _ _ _ _ cτ hHτ ek ck hcκ hkκ oκ oH ep cp =>
    Bk.oneExtendible_orbit_intersection_and_aperiodic cτ hHτ ek ck hcκ hkκ oκ oH ep cp

/-- **Theorem 2G (Exact Finite-vs-Infinite Ultrafilter Union Barrier):** -/
theorem ModelsZFAxioms.finite_perm_ultra_union_rejects_movedSet (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (κ q : V), ClosedRank κ → Elementary (vRank κ) q →
      ∀ (k : Nat) (U : Fin k → V) (σ : Fin k → Fin k),
        (∀ i, U i ∈ KW κ κ) →
        (∀ i j, σ i = σ j → i = j) →
        (∀ i A, A ∈ pow κ → (A ∈ U i ↔ liftFun κ q A ∈ U (σ i))) →
        ∀ i : Fin k, movedSet q κ ∉ U i := by
  letI := m.modelsZF.interface
  exact fun _ _ cκ eq _ U σ hU hσ hperm =>
    Bk.finite_perm_ultra_union_rejects_movedSet cκ eq U σ hU hσ hperm

/-! ## Non-Vacuity & Non-Degeneracy Audit -/

theorem ModelsZFAxioms.nonvacuity_and_nondegeneracy_audit_9A (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ p : V,
      (∀ (X : V) (k : Nat) (φ : Formula (Option (Fin k))) (v : Fin k → V),
        (∀ i, v i ∈ X) → sep X (fun z => φ.sat X (extendEnv v z)) ∈ gDef X) ∧
      (TransSet (lOmega (singPinHull δ p)) ∧ δ ∈ lOmega (singPinHull δ p) ∧
        Elementary (lOmega (singPinHull δ p)) (graph (lOmega (singPinHull δ p)) (fun x => x))) ∧
      (TransSet (vOmega (singPinHull δ p)) ∧ δ ∈ vOmega (singPinHull δ p) ∧
        Elementary (vOmega (singPinHull δ p)) (graph (vOmega (singPinHull δ p)) (fun x => x))) ∧
      (∀ (α : V), LimOrd α →
        TransSet (vLevel α (cumPinHull α δ p)) ∧ δ ∈ vLevel α (cumPinHull α δ p) ∧
        (∀ x, x ∈ vLevel α (cumPinHull α δ p) → pow x ∈ vLevel α (cumPinHull α δ p)) ∧
        Elementary (vLevel α (cumPinHull α δ p)) (graph (vLevel α (cumPinHull α δ p)) (fun x => x))) ∧
      (∀ (α A q c : V), LimOrd α → TransSet A → omega V ∈ A →
        Elementary (vLevel α A) q → CriticalAt q c → c ∈ vLevel α A →
        omega V ∈ c ∧ (∀ x, x ∈ c → succ x ∈ c) ∧ Cardinal c) := by
  letI := m.modelsZF.interface
  exact Bk.nonvacuity_and_nondegeneracy_audit_9A

end Bk

#print axioms Bk.ModelsZFAxioms.no_lOmega_proto_berkeley
#print axioms Bk.ModelsZFAxioms.no_vOmega_proto_berkeley
#print axioms Bk.ModelsZFAxioms.no_vLevel_limit_proto_berkeley
#print axioms Bk.ModelsZFAxioms.no_1extendible_lOmega_above_Vkp1
#print axioms Bk.ModelsZFAxioms.no_1extendible_vOmega_above_Vkp1
#print axioms Bk.ModelsZFAxioms.oneExtendible_empty_pass_obstruction
#print axioms Bk.ModelsZFAxioms.twoMaps_empty_pass_obstruction
#print axioms Bk.ModelsZFAxioms.oneExtendible_no_seed_fixing
#print axioms Bk.ModelsZFAxioms.no_1extendible_OrdSeqFixing
#print axioms Bk.ModelsZFAxioms.no_lex_min_oneExtSeries
#print axioms Bk.ModelsZFAxioms.twoMaps_no_rank_seq_fixing
#print axioms Bk.ModelsZFAxioms.no_twoCall_ordSeq
#print axioms Bk.ModelsZFAxioms.oneExtendible_orbit_intersection_and_aperiodic
#print axioms Bk.ModelsZFAxioms.finite_perm_ultra_union_rejects_movedSet
#print axioms Bk.ModelsZFAxioms.nonvacuity_and_nondegeneracy_audit_9A
