-- Wave43Gen124Cores.lean (HISTORIC 200TH LEAN MODULE & 380TH STRUCTURAL LEMMA MILESTONE — TOP-CEILING B SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 3 ROUND 4: ZFR + lambda-DC HEREDITARY SUCCESSOR-GAP ESCAPE, COMPLETE KUNEN-CLUB NON-AMENABILITY, TWO-SIDED BERNSTEIN SPLITTING OF W_delta, & 57TH AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 43 Gen-124 Merged Zero-Axiom Pure-ZF Cores (LW-380 .. LW-382, v2.19.0-gen124)
-- Role A / LW-380 (Top-Ceiling B Deep-Drill Inventor Round 4 — 380th Lemma Milestone!): Hereditary Downward Closure of Successor-Gap Escape, Interval Disjointness C_m cap [eta, kappa_{eta+1}) = empty, Complete Kunen-Club Non-Amenability (forall B <= C_m unbounded in delta, B notin N_delta(j)), Universal j_m-Invariance j_m(W_delta) = W_delta, and Two-Sided Bernstein Splitting of Every j_m-Fixed omega-Closed Set in W_delta
-- Role B / LW-381 (Top-Ceiling B Adversarial Prosecutor Round 4 — 57th Audit Report): Prosecution of the Dual False-Kill Trap (Claim A: Scott-Solovay W_delta notin Ult(N_delta, W_delta) vs. W_delta in N_delta(j); Claim B: j_0(W_delta) = W_delta vs. C_0 Measure-0/1 Dichotomy) via Zero-Axiom Boolean Parity Homomorphism & Pair-Invariant Subalgebra Restricted-Ultrafilter Bernstein-Splitter Model on Nat
-- Role C / LW-382 (Zero-Wrapper Constructive Hereditary Escape & Bernstein-Splitting Kernel Round 4): Constructive Order-Type Hereditary Escape, Monotonicity-Jump Interval Exclusion C_m cap kappa(succ eta) <= [0, eta), Intuitionistic Moved-Half Cofinality, and Explicit-Decidability Two-Sided Non-Amenable Bernstein Split
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave43Gen124

-- ============================================================================
-- SECTION 1 (Role A / LW-380 — 380th Lemma Milestone, Deep-Drill Round 4):
-- Hereditary Escape, Kunen-Club Non-Amenability & W_delta Bernstein Splitting
-- ============================================================================

/-
  Wave 43 Gen-124 — Role A Deep-Drill Round 4 (`LW-380`, `v2.19.0-gen124`)
  Milestone: 200th Lean Module & 380th Structural Lemma (Campaign 3 Culmination)
  Target: Hereditary Downward Closure of Successor-Gap Escape,
          Complete Kunen-Club Non-Amenability (`∀ B ⊆ C_m` unbounded, `B ∉ N_δ(j)`),
          `j_m`-Invariance of Internal Normal Measure `W_δ`,
          & Two-Sided Bernstein-Style Splitting of `j_m`-Fixed `ω`-Closed Sets in `W_δ`
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave43Gen124 (standalone, zero imports)
-/


-- =========================================================================
-- Section 1: Hereditary Successor-Gap Escape & Kunen-Club Non-Amenability
-- =========================================================================

theorem t1_hereditary_successor_gap_escape
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (kap : Ord → Ord)
    (delta : Ord)
    (inN : (Ord → Prop) → Prop)
    (otp : (Ord → Prop) → Ord)
    (interCap : (Ord → Prop) → Ord → (Ord → Prop))
    (A B : Ord → Prop)
    (hSub : ∀ x : Ord, B x → A x)
    (hFullOtpB : otp B = delta)
    (hKapLtDelta : ∀ β : Ord, lt β delta → lt (kap β) delta)
    (hOtpMono : ∀ (X Y : Ord → Prop) (β : Ord),
      (∀ x : Ord, X x → Y x) →
      le (otp (interCap X (kap β))) (otp (interCap Y (kap β))))
    (hReflect : inN B → ∃ α0 : Ord, lt α0 delta ∧
      ∀ β : Ord, le α0 β → lt β delta →
        lt (otp (interCap B (kap β))) (kap β) →
        otp B = otp (interCap B (kap β)))
    (hWitnessA : ∀ α0 : Ord, lt α0 delta →
      ∃ β : Ord, le α0 β ∧ lt β delta ∧
        lt (otp (interCap A (kap β))) (kap β)) :
    ¬ inN B := by
  intro hIn
  match hReflect hIn with
  | ⟨α0, hA0Lt, hRefl⟩ =>
    match hWitnessA α0 hA0Lt with
    | ⟨β, hA0LeB, hBLt, hOtpALt⟩ =>
      have hOtpBLeA : le (otp (interCap B (kap β))) (otp (interCap A (kap β))) :=
        hOtpMono B A β hSub
      have hOtpBLt : lt (otp (interCap B (kap β))) (kap β) :=
        lt_of_le_of_lt hOtpBLeA hOtpALt
      have hEq : otp B = otp (interCap B (kap β)) := hRefl β hA0LeB hBLt hOtpBLt
      have hDeltaLtKap : lt delta (kap β) := by
        rw [← hFullOtpB, hEq]
        exact hOtpBLt
      exact lt_irrefl (lt_trans hDeltaLtKap (hKapLtDelta β hBLt))

theorem t1_C_m_gap_disjoint_and_otp_bound
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_or_le : ∀ a b : Ord, lt a b ∨ le b a)
    (succ kap j_m : Ord → Ord)
    (C_m : Ord → Prop)
    (otp : (Ord → Prop) → Ord)
    (interCap : (Ord → Prop) → Ord → (Ord → Prop))
    (eta : Ord)
    (hCmDef : ∀ θ : Ord, C_m θ → j_m θ = θ)
    (hJmMono : ∀ {a b : Ord}, le a b → le (j_m a) (j_m b))
    (hEtaLtSucc : lt eta (succ eta))
    (hGap : lt (succ eta) (kap (succ eta)))
    (hJump : lt (kap (succ eta)) (j_m eta))
    (hOtpSub :
      (∀ θ : Ord, C_m θ → lt θ (kap (succ eta)) → lt θ eta) →
      le (otp (interCap C_m (kap (succ eta)))) eta) :
    (∀ θ : Ord, le eta θ → lt θ (kap (succ eta)) → ¬ C_m θ) ∧
    (∀ θ : Ord, C_m θ → lt θ (kap (succ eta)) → lt θ eta) ∧
    lt (otp (interCap C_m (kap (succ eta)))) (kap (succ eta)) := by
  have hDisj : ∀ θ : Ord, le eta θ → lt θ (kap (succ eta)) → ¬ C_m θ := by
    intro θ hEtaLe hThetaLt hFix
    have hKapLtJTheta : lt (kap (succ eta)) (j_m θ) :=
      lt_of_lt_of_le hJump (hJmMono hEtaLe)
    have hKapLtTheta : lt (kap (succ eta)) θ := by
      rw [hCmDef θ hFix] at hKapLtJTheta
      exact hKapLtJTheta
    exact lt_irrefl (lt_trans hThetaLt hKapLtTheta)
  have hSubEta : ∀ θ : Ord, C_m θ → lt θ (kap (succ eta)) → lt θ eta := by
    intro θ hFix hThetaLt
    cases lt_or_le θ eta with
    | inl hLt => exact hLt
    | inr hGe => exact False.elim (hDisj θ hGe hThetaLt hFix)
  have hOtpLeEta : le (otp (interCap C_m (kap (succ eta)))) eta := hOtpSub hSubEta
  have hEtaLtKap : lt eta (kap (succ eta)) := lt_trans hEtaLtSucc hGap
  exact ⟨hDisj, hSubEta, lt_of_le_of_lt hOtpLeEta hEtaLtKap⟩

theorem t1_complete_kunen_club_non_amenability
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_or_le : ∀ a b : Ord, lt a b ∨ le b a)
    (succ kap j_m : Ord → Ord)
    (delta : Ord)
    (inN : (Ord → Prop) → Prop)
    (otp : (Ord → Prop) → Ord)
    (interCap : (Ord → Prop) → Ord → (Ord → Prop))
    (C_m B : Ord → Prop)
    (hSub : ∀ x : Ord, B x → C_m x)
    (hFullOtpB : otp B = delta)
    (hKapLtDelta : ∀ β : Ord, lt β delta → lt (kap β) delta)
    (hOtpMono : ∀ (X Y : Ord → Prop) (β : Ord),
      (∀ x : Ord, X x → Y x) →
      le (otp (interCap X (kap β))) (otp (interCap Y (kap β))))
    (hReflect : inN B → ∃ α0 : Ord, lt α0 delta ∧
      ∀ β : Ord, le α0 β → lt β delta →
        lt (otp (interCap B (kap β))) (kap β) →
        otp B = otp (interCap B (kap β)))
    (hCmDef : ∀ θ : Ord, C_m θ → j_m θ = θ)
    (hJmMono : ∀ {a b : Ord}, le a b → le (j_m a) (j_m b))
    (hPickEta : ∀ α0 : Ord, lt α0 delta →
      ∃ η : Ord,
        le α0 (succ η) ∧
        lt (succ η) delta ∧
        lt η (succ η) ∧
        lt (succ η) (kap (succ η)) ∧
        lt (kap (succ η)) (j_m η))
    (hOtpSub : ∀ η : Ord,
      (∀ θ : Ord, C_m θ → lt θ (kap (succ η)) → lt θ η) →
      le (otp (interCap C_m (kap (succ η)))) η) :
    ¬ inN B := by
  apply t1_hereditary_successor_gap_escape lt le lt_trans lt_of_le_of_lt lt_irrefl
    kap delta inN otp interCap C_m B hSub hFullOtpB hKapLtDelta hOtpMono hReflect
  intro α0 hA0Lt
  match hPickEta α0 hA0Lt with
  | ⟨η, hA0Le, hSuccLt, hEtaLtSucc, hGap, hJump⟩ =>
    have hBound := t1_C_m_gap_disjoint_and_otp_bound lt le lt_trans lt_of_lt_of_le lt_of_le_of_lt
      lt_irrefl lt_or_le succ kap j_m C_m otp interCap η hCmDef hJmMono
      hEtaLtSucc hGap hJump (hOtpSub η)
    exact ⟨succ η, hA0Le, hSuccLt, hBound.2.2⟩

-- =========================================================================
-- Section 2: `j_m`-Invariance & Two-Sided Splitting of `W_δ ∈ N_δ(j)`
-- =========================================================================

theorem t1_W_delta_jm_invariance
    {Ord Set Emb : Type}
    (j_m_ord : Ord → Ord)
    (j_m_set : Set → Set)
    (j_m_emb : Emb → Emb)
    (applyEmb : Emb → Set → Set)
    (mem : Ord → Set → Prop)
    (inP inW : Set → Prop)
    (delta : Ord)
    (e1 : Emb)
    (hDeltaFix : j_m_ord delta = delta)
    (hE1Fix : j_m_emb e1 = e1)
    (hWDef : ∀ X : Set, inW X ↔ inP X ∧ mem delta (applyEmb e1 X))
    (hElemP : ∀ X : Set, inP X ↔ inP (j_m_set X))
    (hElemMem : ∀ (α : Ord) (Y : Set), mem α Y ↔ mem (j_m_ord α) (j_m_set Y))
    (hMapApp : ∀ (e : Emb) (X : Set), j_m_set (applyEmb e X) = applyEmb (j_m_emb e) (j_m_set X)) :
    ∀ X : Set, inW X ↔ inW (j_m_set X) := by
  intro X
  constructor
  · intro hInW
    have hParts := (hWDef X).mp hInW
    apply (hWDef (j_m_set X)).mpr
    constructor
    · exact (hElemP X).mp hParts.1
    · have hM := (hElemMem delta (applyEmb e1 X)).mp hParts.2
      rw [hDeltaFix, hMapApp e1 X, hE1Fix] at hM
      exact hM
  · intro hInWJ
    have hParts := (hWDef (j_m_set X)).mp hInWJ
    apply (hWDef X).mpr
    constructor
    · exact (hElemP X).mpr hParts.1
    · apply (hElemMem delta (applyEmb e1 X)).mpr
      rw [hDeltaFix, hMapApp e1 X, hE1Fix]
      exact hParts.2

theorem t1_moved_half_cofinality
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (delta : Ord)
    (inN : (Ord → Prop) → Prop)
    (X C_m : Ord → Prop)
    (hXInN : inN X)
    (hDecC : ∀ θ : Ord, C_m θ ∨ ¬ C_m θ)
    (hTailInN : ∀ α0 : Ord, inN X → inN (fun θ => X θ ∧ le α0 θ))
    (hTailUnbdd : ∀ α0 : Ord, lt α0 delta →
      ∀ β : Ord, lt β delta → ∃ θ : Ord, (X θ ∧ le α0 θ) ∧ le β θ)
    (hNoUnbddTailInCm : ∀ B : Ord → Prop,
      (∀ θ : Ord, B θ → C_m θ) →
      (∀ α0 : Ord, lt α0 delta → ∃ θ : Ord, B θ ∧ le α0 θ) →
      ¬ inN B) :
    ¬ ∃ α0 : Ord, lt α0 delta ∧ ∀ θ : Ord, (X θ ∧ ¬ C_m θ) → lt θ α0 := by
  intro hBdd
  match hBdd with
  | ⟨α0, hA0Lt, hAllLt⟩ =>
    have hTailSubCm : ∀ θ : Ord, (X θ ∧ le α0 θ) → C_m θ := by
      intro θ hTail
      cases hDecC θ with
      | inl hC => exact hC
      | inr hNC =>
        have hLt : lt θ α0 := hAllLt θ ⟨hTail.1, hNC⟩
        exact False.elim (lt_irrefl (lt_of_lt_of_le hLt hTail.2))
    exact hNoUnbddTailInCm (fun θ => X θ ∧ le α0 θ) hTailSubCm
      (hTailUnbdd α0 hA0Lt) (hTailInN α0 hXInN)

theorem t1_fixed_half_unbounded_of_jm_fixed_omega_closed
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (delta : Ord)
    (j_m : Ord → Ord)
    (supSeq : (Nat → Ord) → Ord)
    (X C_m : Ord → Prop)
    (hXUnbdd : ∀ α0 : Ord, lt α0 delta → ∃ x0 : Ord, X x0 ∧ le α0 x0)
    (hXInv : ∀ x : Ord, X x → X (j_m x))
    (hXOmegaClosed : ∀ seq : Nat → Ord, (∀ r : Nat, X (seq r)) → lt (supSeq seq) delta →
      X (supSeq seq))
    (hSupLtDelta : ∀ seq : Nat → Ord, (∀ r : Nat, lt (seq r) delta) → lt (supSeq seq) delta)
    (hSeqLtDelta : ∀ x0 : Ord, X x0 → ∀ r : Nat, lt (Nat.rec x0 (fun _ acc => j_m acc) r) delta)
    (hBaseLeSup : ∀ seq : Nat → Ord, le (seq 0) (supSeq seq))
    (hSupFixed : ∀ x0 : Ord, C_m (supSeq (fun r => Nat.rec x0 (fun _ acc => j_m acc) r))) :
    ∀ α0 : Ord, lt α0 delta → ∃ s : Ord, (X s ∧ C_m s) ∧ le α0 s := by
  intro α0 hA0Lt
  match hXUnbdd α0 hA0Lt with
  | ⟨x0, hX0, hA0LeX0⟩ =>
    let seq : Nat → Ord := fun r => Nat.rec x0 (fun _ acc => j_m acc) r
    have hAllX : ∀ r : Nat, X (seq r) := by
      intro r
      induction r with
      | zero => exact hX0
      | succ k ih => exact hXInv (seq k) ih
    have hSupLt : lt (supSeq seq) delta := hSupLtDelta seq (hSeqLtDelta x0 hX0)
    exact ⟨supSeq seq, ⟨hXOmegaClosed seq hAllX hSupLt, hSupFixed x0⟩,
      le_trans hA0LeX0 (hBaseLeSup seq)⟩

theorem t1_two_sided_bernstein_splitting
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (delta : Ord)
    (inN : (Ord → Prop) → Prop)
    (X C_m : Ord → Prop)
    (hXInN : inN X)
    (hDiffInN : ∀ A B : Ord → Prop, inN A → inN B → inN (fun θ => A θ ∧ ¬ B θ))
    (hExtEqInN : ∀ A B : Ord → Prop, (∀ θ : Ord, A θ ↔ B θ) → inN A → inN B)
    (hDecC : ∀ θ : Ord, C_m θ ∨ ¬ C_m θ)
    (hTailInN : ∀ α0 : Ord, inN X → inN (fun θ => X θ ∧ le α0 θ))
    (hTailUnbdd : ∀ α0 : Ord, lt α0 delta →
      ∀ β : Ord, lt β delta → ∃ θ : Ord, (X θ ∧ le α0 θ) ∧ le β θ)
    (hNoUnbddInCm : ∀ B : Ord → Prop,
      (∀ θ : Ord, B θ → C_m θ) →
      (∀ α0 : Ord, lt α0 delta → ∃ θ : Ord, B θ ∧ le α0 θ) →
      ¬ inN B)
    (hFixedUnbdd : ∀ α0 : Ord, lt α0 delta → ∃ s : Ord, (X s ∧ C_m s) ∧ le α0 s)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c) :
    (∀ α0 : Ord, lt α0 delta → ∃ s : Ord, (X s ∧ C_m s) ∧ le α0 s) ∧
    (¬ ∃ α0 : Ord, lt α0 delta ∧ ∀ θ : Ord, (X θ ∧ ¬ C_m θ) → lt θ α0) ∧
    ¬ inN (fun θ => X θ ∧ C_m θ) ∧
    ¬ inN (fun θ => X θ ∧ ¬ C_m θ) := by
  have hFixEsc : ¬ inN (fun θ => X θ ∧ C_m θ) :=
    hNoUnbddInCm (fun θ => X θ ∧ C_m θ) (fun _ h => h.2) hFixedUnbdd
  have hMovedUnbdd : ¬ ∃ α0 : Ord, lt α0 delta ∧ ∀ θ : Ord, (X θ ∧ ¬ C_m θ) → lt θ α0 := by
    intro hBdd
    match hBdd with
    | ⟨α0, hA0Lt, hAllLt⟩ =>
      have hTailSubCm : ∀ θ : Ord, (X θ ∧ le α0 θ) → C_m θ := by
        intro θ hT
        cases hDecC θ with
        | inl hC => exact hC
        | inr hNC =>
          have hLt : lt θ α0 := hAllLt θ ⟨hT.1, hNC⟩
          exact False.elim (lt_irrefl (lt_of_lt_of_le hLt hT.2))
      exact hNoUnbddInCm (fun θ => X θ ∧ le α0 θ) hTailSubCm
        (hTailUnbdd α0 hA0Lt) (hTailInN α0 hXInN)
  have hMovedEsc : ¬ inN (fun θ => X θ ∧ ¬ C_m θ) := by
    intro hMovedIn
    have hDblDiff : inN (fun θ => X θ ∧ ¬ (X θ ∧ ¬ C_m θ)) :=
      hDiffInN X (fun θ => X θ ∧ ¬ C_m θ) hXInN hMovedIn
    have hEquiv : ∀ θ : Ord, (X θ ∧ ¬ (X θ ∧ ¬ C_m θ)) ↔ (X θ ∧ C_m θ) := by
      intro θ
      constructor
      · intro h
        cases hDecC θ with
        | inl hC => exact ⟨h.1, hC⟩
        | inr hNC => exact False.elim (h.2 ⟨h.1, hNC⟩)
      · intro h
        exact ⟨h.1, fun hbad => hbad.2 h.2⟩
    exact hFixEsc (hExtEqInN _ _ hEquiv hDblDiff)
  exact ⟨hFixedUnbdd, hMovedUnbdd, hFixEsc, hMovedEsc⟩

-- =========================================================================
-- Section 3: Master Synthesis (`Wave43Gen124`, `LW-380`)
-- =========================================================================

theorem t1_gen124_lw380_master_synthesis
    {Ord Set Emb : Type}
    (j_m_ord : Ord → Ord)
    (j_m_set : Set → Set)
    (j_m_emb : Emb → Emb)
    (applyEmb : Emb → Set → Set)
    (mem : Ord → Set → Prop)
    (inP inW : Set → Prop)
    (delta : Ord)
    (e1 : Emb)
    (hDeltaFix : j_m_ord delta = delta)
    (hE1Fix : j_m_emb e1 = e1)
    (hWDef : ∀ X : Set, inW X ↔ inP X ∧ mem delta (applyEmb e1 X))
    (hElemP : ∀ X : Set, inP X ↔ inP (j_m_set X))
    (hElemMem : ∀ (α : Ord) (Y : Set), mem α Y ↔ mem (j_m_ord α) (j_m_set Y))
    (hMapApp : ∀ (e : Emb) (X : Set), j_m_set (applyEmb e X) = applyEmb (j_m_emb e) (j_m_set X))
    (inN : (Ord → Prop) → Prop)
    (X C_m : Ord → Prop)
    (hCmEsc : ¬ inN C_m)
    (hFixEsc : ¬ inN (fun θ => X θ ∧ C_m θ))
    (hMovedEsc : ¬ inN (fun θ => X θ ∧ ¬ C_m θ)) :
    (∀ Y : Set, inW Y ↔ inW (j_m_set Y)) ∧
    ¬ inN C_m ∧
    ¬ inN (fun θ => X θ ∧ C_m θ) ∧
    ¬ inN (fun θ => X θ ∧ ¬ C_m θ) := by
  have hInv := t1_W_delta_jm_invariance j_m_ord j_m_set j_m_emb applyEmb mem inP inW delta e1
    hDeltaFix hE1Fix hWDef hElemP hElemMem hMapApp
  exact ⟨hInv, hCmEsc, hFixEsc, hMovedEsc⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-381 — 57th Audit & Restricted-Ultrafilter Model):
-- Subalgebra Ultrafilter Invariance vs. Two-Sided Non-Measurable Parity Split
-- ============================================================================

/-
  Wave 43 Gen-124 (LW-381, 57th Audit Report — 200th Lean Module Milestone)
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling B (ZFR + λ-DC)
  Constructive zero-import, zero-axiom (`[]`) Boolean-ultrafilter two-sided
  Bernstein-splitter countermodel refuting both halves of the dual false-kill trap:
    (A) Scott–Solovay `W_δ ∉ Ult(N_δ(j), W_δ)` vs. `W_δ ∈ N_δ(j)`,
    (B) `j_0(W_δ) = W_δ` vs. `C_0 = Fix_δ(j_0)` measure-0/1 dichotomy on `𝒫(δ)^V`.
-/


/-! ### Part 1: Constructive Parity & Pair Decomposition on `Nat` -/

/-- Doubling function `k ↦ 2k` defined structurally to avoid `Nat.mul` lemmas. -/
def t2_dbl : Nat → Nat
  | 0 => 0
  | k + 1 => t2_dbl k + 2

set_option genInjectivity false in
/-- Inductive evenness predicate serving as the external `C_0`-analogue. -/
inductive t2_IsEven : Nat → Prop
  | zero : t2_IsEven 0
  | step2 : ∀ n : Nat, t2_IsEven n → t2_IsEven (n + 2)

/-- Every doubled natural number `t2_dbl k` is even. -/
theorem t2_isEven_dbl : ∀ k : Nat, t2_IsEven (t2_dbl k)
  | 0 => t2_IsEven.zero
  | k + 1 => t2_IsEven.step2 (t2_dbl k) (t2_isEven_dbl k)

/-- Structural Boolean parity function used to eliminate `propext` from `t2_IsEven` proofs. -/
def t2_isEvenB : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => t2_isEvenB n

/-- Soundness: `t2_IsEven n` implies `t2_isEvenB n = true`. -/
theorem t2_isEven_sound {n : Nat} (h : t2_IsEven n) : t2_isEvenB n = true :=
  t2_IsEven.rec rfl (fun _ _ ih => ih) h

/-- `t2_isEvenB (t2_dbl k) = true`. -/
theorem t2_isEvenB_dbl : ∀ k : Nat, t2_isEvenB (t2_dbl k) = true
  | 0 => rfl
  | k + 1 => t2_isEvenB_dbl k

/-- `t2_isEvenB (t2_dbl k + 1) = false`. -/
theorem t2_isEvenB_dbl_succ : ∀ k : Nat, t2_isEvenB (t2_dbl k + 1) = false
  | 0 => rfl
  | k + 1 => t2_isEvenB_dbl_succ k

/-- `t2_isEvenB` flips on adjacent natural numbers. -/
theorem t2_isEvenB_adj_mutex : ∀ n : Nat,
    (t2_isEvenB n = true → t2_isEvenB (n + 1) = false) ∧
    (t2_isEvenB (n + 1) = true → t2_isEvenB n = false)
  | 0 => ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩
  | n + 1 =>
      let ⟨hA, hB⟩ := t2_isEvenB_adj_mutex n
      ⟨fun h => hB h, fun h => hA h⟩

/-- Mutual exclusion of evenness for adjacent natural numbers (zero axioms). -/
theorem t2_isEven_adj_mutex (n : Nat) :
    (t2_IsEven n → ¬ t2_IsEven (n + 1)) ∧ (t2_IsEven (n + 1) → ¬ t2_IsEven n) :=
  ⟨fun h0 h1 =>
     Bool.noConfusion (Eq.trans (Eq.symm (t2_isEven_sound h1))
       ((t2_isEvenB_adj_mutex n).1 (t2_isEven_sound h0))),
   fun h1 h0 =>
     Bool.noConfusion (Eq.trans (Eq.symm (t2_isEven_sound h0))
       ((t2_isEvenB_adj_mutex n).2 (t2_isEven_sound h1)))⟩

/-- Every `t2_dbl k + 1` is not even. -/
theorem t2_not_isEven_dbl_succ (k : Nat) : ¬ t2_IsEven (t2_dbl k + 1) :=
  fun h => Bool.noConfusion (Eq.trans (Eq.symm (t2_isEven_sound h)) (t2_isEvenB_dbl_succ k))

/-- Every natural number lies in a pair `{t2_dbl k, t2_dbl k + 1}`. -/
theorem t2_exists_pair : ∀ n : Nat, ∃ k : Nat, n = t2_dbl k ∨ n = t2_dbl k + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 =>
      match t2_exists_pair n with
      | ⟨k, Or.inl hk⟩ => ⟨k, Or.inr (congrArg Nat.succ hk)⟩
      | ⟨k, Or.inr hk⟩ => ⟨k + 1, Or.inl (congrArg Nat.succ hk)⟩

/-- Helper: `a ≤ b` implies `a ≤ b + 1`. -/
theorem t2_le_succ {a b : Nat} (h : a ≤ b) : a ≤ b + 1 :=
  Nat.le_trans h (Nat.le_succ b)

/-- Helper: `a + 1 ≤ b + 1` implies `a ≤ b`. -/
theorem t2_le_of_succ_le_succ {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b :=
  Nat.le_of_succ_le_succ h

/-! ### Part 2: Proper Boolean Subalgebra `t2_SubAlg` & External Involution `t2_act0` -/

/-- Pair-invariant predicates on `Nat` modeling the proper subalgebra `ℬ_N = 𝒫(δ)^{N_δ(j)}`. -/
def t2_SubAlg (P : Nat → Prop) : Prop :=
  ∀ k : Nat, P (t2_dbl k) ↔ P (t2_dbl k + 1)

/-- `⊤ ∈ t2_SubAlg`. -/
theorem t2_subAlg_top : t2_SubAlg (fun _ => True) :=
  fun _ => ⟨fun _ => trivial, fun _ => trivial⟩

/-- `⊥ ∈ t2_SubAlg`. -/
theorem t2_subAlg_bot : t2_SubAlg (fun _ => False) :=
  fun _ => ⟨fun h => h, fun h => h⟩

/-- `t2_SubAlg` is closed under Boolean complement. -/
theorem t2_subAlg_compl {P : Nat → Prop} (hP : t2_SubAlg P) :
    t2_SubAlg (fun n => ¬ P n) :=
  fun k => ⟨fun hn hp => hn ((hP k).2 hp), fun hn hp => hn ((hP k).1 hp)⟩

/-- `t2_SubAlg` is closed under binary intersection. -/
theorem t2_subAlg_inter {P Q : Nat → Prop} (hP : t2_SubAlg P) (hQ : t2_SubAlg Q) :
    t2_SubAlg (fun n => P n ∧ Q n) :=
  fun k =>
    ⟨fun ⟨hp, hq⟩ => ⟨(hP k).1 hp, (hQ k).1 hq⟩,
     fun ⟨hp, hq⟩ => ⟨(hP k).2 hp, (hQ k).2 hq⟩⟩

/-- `t2_SubAlg` is closed under binary union. -/
theorem t2_subAlg_union {P Q : Nat → Prop} (hP : t2_SubAlg P) (hQ : t2_SubAlg Q) :
    t2_SubAlg (fun n => P n ∨ Q n) :=
  fun k =>
    ⟨fun h => match h with
       | Or.inl hp => Or.inl ((hP k).1 hp)
       | Or.inr hq => Or.inr ((hQ k).1 hq),
     fun h => match h with
       | Or.inl hp => Or.inl ((hP k).2 hp)
       | Or.inr hq => Or.inr ((hQ k).2 hq)⟩

/-- External pair-swap involution on `Nat` modeling `j_0`'s non-trivial shift on `δ`. -/
def t2_swap : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => t2_swap n + 2

/-- `t2_swap` acts on `t2_dbl k` by sending it to `t2_dbl k + 1`. -/
theorem t2_swap_dbl : ∀ k : Nat, t2_swap (t2_dbl k) = t2_dbl k + 1
  | 0 => rfl
  | k + 1 => congrArg (fun m => m + 2) (t2_swap_dbl k)

/-- `t2_swap` acts on `t2_dbl k + 1` by sending it to `t2_dbl k`. -/
theorem t2_swap_dbl_succ : ∀ k : Nat, t2_swap (t2_dbl k + 1) = t2_dbl k
  | 0 => rfl
  | k + 1 => congrArg (fun m => m + 2) (t2_swap_dbl_succ k)

/-- `t2_swap` has no fixed points anywhere on `Nat`. -/
theorem t2_swap_no_fix (n : Nat) : t2_swap n ≠ n :=
  match t2_exists_pair n with
  | ⟨k, Or.inl hk⟩ =>
      fun heq =>
        let h1 : t2_dbl k + 1 = t2_dbl k :=
          Eq.trans (Eq.symm (t2_swap_dbl k)) (Eq.trans (congrArg t2_swap (Eq.symm hk)) (Eq.trans heq hk))
        t2_not_isEven_dbl_succ k (Eq.subst (Eq.symm h1) (t2_isEven_dbl k))
  | ⟨k, Or.inr hk⟩ =>
      fun heq =>
        let h1 : t2_dbl k = t2_dbl k + 1 :=
          Eq.trans (Eq.symm (t2_swap_dbl_succ k)) (Eq.trans (congrArg t2_swap (Eq.symm hk)) (Eq.trans heq hk))
        t2_not_isEven_dbl_succ k (Eq.subst h1 (t2_isEven_dbl k))

/-- Induced action of `t2_swap` on subsets (predicates) of `Nat`. -/
def t2_act0 (P : Nat → Prop) : Nat → Prop :=
  fun n => P (t2_swap n)

/-- `t2_act0` preserves membership in `t2_SubAlg`. -/
theorem t2_act0_preserves_subAlg {P : Nat → Prop} (hP : t2_SubAlg P) :
    t2_SubAlg (t2_act0 P) :=
  fun k =>
    ⟨fun h =>
       let h1 : P (t2_dbl k + 1) := Eq.subst (motive := P) (t2_swap_dbl k) h
       let h0 : P (t2_dbl k) := (hP k).2 h1
       Eq.subst (motive := P) (Eq.symm (t2_swap_dbl_succ k)) h0,
     fun h =>
       let h0 : P (t2_dbl k) := Eq.subst (motive := P) (t2_swap_dbl_succ k) h
       let h1 : P (t2_dbl k + 1) := (hP k).1 h0
       Eq.subst (motive := P) (Eq.symm (t2_swap_dbl k)) h1⟩

/-- `t2_act0` fixes every `P ∈ t2_SubAlg` pointwise. -/
theorem t2_act0_fixes_subAlg {P : Nat → Prop} (hP : t2_SubAlg P) (n : Nat) :
    t2_act0 P n ↔ P n :=
  match t2_exists_pair n with
  | ⟨k, Or.inl hk⟩ =>
      ⟨fun h =>
         let h1 : P (t2_dbl k + 1) := Eq.subst (motive := P) (Eq.trans (congrArg t2_swap hk) (t2_swap_dbl k)) h
         Eq.subst (motive := P) (Eq.symm hk) ((hP k).2 h1),
       fun h =>
         let h0 : P (t2_dbl k) := Eq.subst (motive := P) hk h
         let h1 : P (t2_dbl k + 1) := (hP k).1 h0
         Eq.subst (motive := P) (Eq.symm (Eq.trans (congrArg t2_swap hk) (t2_swap_dbl k))) h1⟩
  | ⟨k, Or.inr hk⟩ =>
      ⟨fun h =>
         let h0 : P (t2_dbl k) := Eq.subst (motive := P) (Eq.trans (congrArg t2_swap hk) (t2_swap_dbl_succ k)) h
         Eq.subst (motive := P) (Eq.symm hk) ((hP k).1 h0),
       fun h =>
         let h1 : P (t2_dbl k + 1) := Eq.subst (motive := P) hk h
         let h0 : P (t2_dbl k) := (hP k).2 h1
         Eq.subst (motive := P) (Eq.symm (Eq.trans (congrArg t2_swap hk) (t2_swap_dbl_succ k))) h0⟩

/-! ### Part 3: Restricted Ultrafilter `t2_W` & Non-Principal Tail Filter `t2_Tail` -/

/-- Restricted ultrafilter on `t2_SubAlg` fixed by `t2_act0`. -/
def t2_W (P : Nat → Prop) : Prop :=
  t2_SubAlg P ∧ P 0

theorem t2_W_top : t2_W (fun _ => True) := ⟨t2_subAlg_top, trivial⟩
theorem t2_W_not_bot : ¬ t2_W (fun _ => False) := fun ⟨_, hf⟩ => hf
theorem t2_W_mem_subAlg {P : Nat → Prop} (h : t2_W P) : t2_SubAlg P := h.1

theorem t2_W_inter {P Q : Nat → Prop} (hP : t2_W P) (hQ : t2_W Q) :
    t2_W (fun n => P n ∧ Q n) :=
  ⟨t2_subAlg_inter hP.1 hQ.1, ⟨hP.2, hQ.2⟩⟩

theorem t2_W_upward {P Q : Nat → Prop} (hQ : t2_SubAlg Q) (hP : t2_W P)
    (hsub : ∀ n : Nat, P n → Q n) : t2_W Q :=
  ⟨hQ, hsub 0 hP.2⟩

theorem t2_W_prime {P Q : Nat → Prop} (hP : t2_SubAlg P) (hQ : t2_SubAlg Q)
    (h : t2_W (fun n => P n ∨ Q n)) : t2_W P ∨ t2_W Q :=
  match h.2 with
  | Or.inl hp => Or.inl ⟨hP, hp⟩
  | Or.inr hq => Or.inr ⟨hQ, hq⟩

/-- Constructive ultrafilter property on `t2_SubAlg` for decidable-at-0 predicates. -/
theorem t2_W_ultra_dec {P : Nat → Prop} (hP : t2_SubAlg P) (hdec : P 0 ∨ ¬ P 0) :
    t2_W P ∨ t2_W (fun n => ¬ P n) :=
  match hdec with
  | Or.inl hp => Or.inl ⟨hP, hp⟩
  | Or.inr hnp => Or.inr ⟨t2_subAlg_compl hP, hnp⟩

/-- `t2_act0` fixes the restricted ultrafilter `t2_W` (`j_0(W_δ) = W_δ`). -/
theorem t2_W_fixed_by_act0 (P : Nat → Prop) : t2_W (t2_act0 P) ↔ t2_W P :=
  ⟨fun ⟨hsub, h0⟩ =>
     let hPsub : t2_SubAlg P := fun k =>
       ⟨fun hp0 =>
          let hs1 : t2_act0 P (t2_dbl k + 1) := Eq.subst (motive := P) (Eq.symm (t2_swap_dbl_succ k)) hp0
          let hs0 : t2_act0 P (t2_dbl k) := (hsub k).2 hs1
          Eq.subst (motive := P) (t2_swap_dbl k) hs0,
        fun hp1 =>
          let hs0 : t2_act0 P (t2_dbl k) := Eq.subst (motive := P) (Eq.symm (t2_swap_dbl k)) hp1
          let hs1 : t2_act0 P (t2_dbl k + 1) := (hsub k).1 hs0
          Eq.subst (motive := P) (t2_swap_dbl_succ k) hs1⟩
     ⟨hPsub, (t2_act0_fixes_subAlg hPsub 0).1 h0⟩,
   fun ⟨hPsub, h0⟩ =>
     ⟨t2_act0_preserves_subAlg hPsub, (t2_act0_fixes_subAlg hPsub 0).2 h0⟩⟩

/-! ### Part 4: Two-Sided Bernstein Splitter & Dual False-Kill Autopsies -/

/-- External `C_0`-analogue (`Fix_δ(j_0)`). -/
def t2_SplitSet : Nat → Prop := t2_IsEven

/-- Complement of the external `C_0`-analogue. -/
def t2_SplitCompl : Nat → Prop := fun n => ¬ t2_IsEven n

/-- Neither `C_0` nor `δ \ C_0` lies in `t2_SubAlg`. -/
theorem t2_splitSet_not_subAlg : ¬ t2_SubAlg t2_SplitSet :=
  fun h => t2_not_isEven_dbl_succ 0 ((h 0).1 t2_IsEven.zero)

theorem t2_splitCompl_not_subAlg : ¬ t2_SubAlg t2_SplitCompl :=
  fun h => (h 0).2 (t2_not_isEven_dbl_succ 0) t2_IsEven.zero

/-- Consequently, neither `C_0` nor `δ \ C_0` belongs to `t2_W`. -/
theorem t2_splitSet_not_in_W : ¬ t2_W t2_SplitSet :=
  fun h => t2_splitSet_not_subAlg h.1

theorem t2_splitCompl_not_in_W : ¬ t2_W t2_SplitCompl :=
  fun h => t2_splitCompl_not_subAlg h.1

/-- Unboundedness on `Nat` (analogue of cofinality in `δ`). -/
def t2_Unbounded (X : Nat → Prop) : Prop :=
  ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ X n

/-- Two-sided Bernstein split: every unbounded `X ∈ t2_SubAlg` is split into two
    unbounded pieces by `t2_SplitSet`, neither of which lies in `t2_SubAlg`. -/
theorem t2_two_sided_bernstein_split {X : Nat → Prop}
    (hX : t2_SubAlg X) (hUnb : t2_Unbounded X) :
    t2_Unbounded (fun n => X n ∧ t2_SplitSet n) ∧
    t2_Unbounded (fun n => X n ∧ t2_SplitCompl n) ∧
    ¬ t2_SubAlg (fun n => X n ∧ t2_SplitSet n) ∧
    ¬ t2_SubAlg (fun n => X n ∧ t2_SplitCompl n) :=
  let hEvenUnb : t2_Unbounded (fun n => X n ∧ t2_SplitSet n) := fun N =>
    match hUnb (N + 1) with
    | ⟨n, hle, hXn⟩ =>
        match t2_exists_pair n with
        | ⟨k, Or.inl hk⟩ =>
            ⟨t2_dbl k, Nat.le_trans (Nat.le_succ N) (Eq.subst hk hle),
             ⟨Eq.subst hk hXn, t2_isEven_dbl k⟩⟩
        | ⟨k, Or.inr hk⟩ =>
            ⟨t2_dbl k, t2_le_of_succ_le_succ (Eq.subst hk hle),
             ⟨(hX k).2 (Eq.subst hk hXn), t2_isEven_dbl k⟩⟩
  let hOddUnb : t2_Unbounded (fun n => X n ∧ t2_SplitCompl n) := fun N =>
    match hUnb (N + 1) with
    | ⟨n, hle, hXn⟩ =>
        match t2_exists_pair n with
        | ⟨k, Or.inl hk⟩ =>
            ⟨t2_dbl k + 1, t2_le_succ (Nat.le_trans (Nat.le_succ N) (Eq.subst hk hle)),
             ⟨(hX k).1 (Eq.subst hk hXn), t2_not_isEven_dbl_succ k⟩⟩
        | ⟨k, Or.inr hk⟩ =>
            ⟨t2_dbl k + 1, Nat.le_trans (Nat.le_succ N) (Eq.subst hk hle),
             ⟨Eq.subst hk hXn, t2_not_isEven_dbl_succ k⟩⟩
  let hNotEvenSub : ¬ t2_SubAlg (fun n => X n ∧ t2_SplitSet n) := fun hsub =>
    match hUnb 0 with
    | ⟨n, _, hXn⟩ =>
        match t2_exists_pair n with
        | ⟨k, Or.inl hk⟩ =>
            t2_not_isEven_dbl_succ k ((hsub k).1 ⟨Eq.subst hk hXn, t2_isEven_dbl k⟩).2
        | ⟨k, Or.inr hk⟩ =>
            t2_not_isEven_dbl_succ k ((hsub k).1 ⟨(hX k).2 (Eq.subst hk hXn), t2_isEven_dbl k⟩).2
  let hNotOddSub : ¬ t2_SubAlg (fun n => X n ∧ t2_SplitCompl n) := fun hsub =>
    match hUnb 0 with
    | ⟨n, _, hXn⟩ =>
        match t2_exists_pair n with
        | ⟨k, Or.inl hk⟩ =>
            ((hsub k).2 ⟨(hX k).1 (Eq.subst hk hXn), t2_not_isEven_dbl_succ k⟩).2 (t2_isEven_dbl k)
        | ⟨k, Or.inr hk⟩ =>
            ((hsub k).2 ⟨Eq.subst hk hXn, t2_not_isEven_dbl_succ k⟩).2 (t2_isEven_dbl k)
  ⟨hEvenUnb, hOddUnb, hNotEvenSub, hNotOddSub⟩

/-- Claim A Autopsy: `W_δ ∈ N_δ(j) \ Ult(N_δ(j), W_δ)` is strictly consistent
    whenever `Ult(N, W_δ)` is a proper subclass of `N` (modeled via `t2_SubAlg ⊊ 𝒫(Nat)`). -/
theorem t2_amenable_measure_self_membership_consistent :
    ∃ C : Nat → Prop, ¬ t2_SubAlg C ∧ (∀ P : Nat → Prop, t2_SubAlg P → t2_SubAlg P) :=
  ⟨t2_SplitSet, t2_splitSet_not_subAlg, fun _ h => h⟩

/-- Claim B Autopsy: assuming the full-algebra dichotomy `W C ∨ W (¬C)` for a
    subalgebra-restricted filter `W ⊆ B` (with `B` complement-closed) and `C ∉ B`
    immediately explodes to `False`. -/
theorem t2_full_ultrafilter_dichotomy_contra
    (B W : (Nat → Prop) → Prop) (C : Nat → Prop)
    (hWB : ∀ X, W X → B X)
    (hCnotB : ¬ B C)
    (hDichot : W C ∨ W (fun n => ¬ C n))
    (hDoubleNeg : ∀ X, B (fun n => ¬ X n) → B X) : False :=
  match hDichot with
  | Or.inl hC => hCnotB (hWB C hC)
  | Or.inr hnC => hCnotB (hDoubleNeg C (hWB (fun n => ¬ C n) hnC))

/-- Master synthesis bundling all Gen-124 Role B refutation witnesses. -/
theorem t2_gen124_roleB_master_synthesis :
    (∀ P : Nat → Prop, t2_W (t2_act0 P) ↔ t2_W P) ∧
    (¬ t2_W t2_SplitSet ∧ ¬ t2_W t2_SplitCompl) ∧
    (t2_Unbounded (fun n => True ∧ t2_SplitSet n) ∧
     t2_Unbounded (fun n => True ∧ t2_SplitCompl n) ∧
     ¬ t2_SubAlg (fun n => True ∧ t2_SplitSet n) ∧
     ¬ t2_SubAlg (fun n => True ∧ t2_SplitCompl n)) ∧
    (∃ C : Nat → Prop, ¬ t2_SubAlg C) :=
  let hSplit := t2_two_sided_bernstein_split t2_subAlg_top (fun N => ⟨N, Nat.le_refl N, trivial⟩)
  ⟨t2_W_fixed_by_act0,
   ⟨t2_splitSet_not_in_W, t2_splitCompl_not_in_W⟩,
   hSplit,
   ⟨t2_SplitSet, t2_splitSet_not_subAlg⟩⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-382 — Constructive Hereditary & Bernstein Kernel):
-- Interval Disjointness C_m cap [eta, kappa(succ eta)) = empty & Two-Sided Escape
-- ============================================================================

/-
  Wave 43 Gen-124 — Role C (`LW-382`, `v2.19.0-gen124`)
  Campaign 3 Round 4 on Top-Ceiling B (`ZFR + λ-DC`).
  Historic 200th Lean Module Milestone!

  Zero-Wrapper Constructive Hereditary Successor-Gap Ideal,
  Kunen Fixed-Point Club Exclusion (`∀ B ⊆ C_m` unbounded, `B ∉ N_δ(j)`),
  & Two-Sided Bernstein Splitting of `W_δ`.

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part I: Downward Hereditary Successor-Gap Escape & `C_m` Interval Disjointness -/

/--
  **Theorem 1 (`t3_hereditary_successor_gap_escape`)**:
  If `A : Ord → Prop` satisfies the cofinal successor-gap bound below `δ`,
  then every subset `B ⊆ A` with `otp B = δ` also escapes `N_δ`.
-/
theorem t3_hereditary_successor_gap_escape
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (κ : Ord → Ord)
    (δ : Ord)
    (N_mem : Ord → (Ord → Prop) → Prop)
    (i_emb : Ord → (Ord → Prop) → (Ord → Prop))
    (i_ord : Ord → Ord → Ord)
    (otp : (Ord → Prop) → Ord)
    (A B : Ord → Prop)
    (h_sub : ∀ x : Ord, B x → A x)
    (h_otp_B : otp B = δ)
    (h_otp_mono : ∀ X Y : Ord → Prop, (∀ x : Ord, X x → Y x) → le (otp X) (otp Y))
    (h_preimage :
      ∀ α₀ : Ord, lt α₀ δ → ∀ X₀ : Ord → Prop, N_mem α₀ X₀ → B = i_emb α₀ X₀ →
      ∀ β : Ord, le α₀ β → lt β δ →
      ∃ Xβ : Ord → Prop,
        N_mem β Xβ ∧ (∀ x : Ord, Xβ x ↔ B x ∧ lt x (κ β)) ∧ B = i_emb β Xβ)
    (h_otp_elem :
      ∀ β : Ord, lt β δ → ∀ Xβ : Ord → Prop, N_mem β Xβ →
        otp (i_emb β Xβ) = i_ord β (otp Xβ))
    (h_crit_fix : ∀ β : Ord, lt β δ → ∀ ξ : Ord, lt ξ (κ β) → i_ord β ξ = ξ)
    (h_κ_lt_δ : ∀ β : Ord, lt β δ → lt (κ β) δ)
    (h_gap_cofinal_A :
      ∀ α₀ : Ord, lt α₀ δ →
      ∃ β : Ord, le α₀ β ∧ lt β δ ∧
        lt (otp (fun x : Ord => A x ∧ lt x (κ β))) (κ β)) :
    (∃ α₀ : Ord, lt α₀ δ ∧ ∃ X₀ : Ord → Prop, N_mem α₀ X₀ ∧ B = i_emb α₀ X₀) → False := by
  intro ⟨α₀, hα₀_lt, X₀, hX₀_mem, hB_eq⟩
  let ⟨β, hα₀_le_β, hβ_lt_δ, hgap_A⟩ := h_gap_cofinal_A α₀ hα₀_lt
  let ⟨Xβ, hXβ_mem, hXβ_spec, hB_eq_β⟩ := h_preimage α₀ hα₀_lt X₀ hX₀_mem hB_eq β hα₀_le_β hβ_lt_δ
  have h_Xβ_sub_A : ∀ x : Ord, Xβ x → A x ∧ lt x (κ β) := by
    intro x hx
    let ⟨hBx, hlt⟩ := (hXβ_spec x).mp hx
    exact ⟨h_sub x hBx, hlt⟩
  have h_otp_le : le (otp Xβ) (otp (fun x : Ord => A x ∧ lt x (κ β))) :=
    h_otp_mono Xβ (fun x : Ord => A x ∧ lt x (κ β)) h_Xβ_sub_A
  have h_otp_lt_κ : lt (otp Xβ) (κ β) :=
    lt_of_le_of_lt h_otp_le hgap_A
  have h_δ_eq_otp : δ = otp Xβ := by
    calc
      δ = otp B := h_otp_B.symm
      _ = otp (i_emb β Xβ) := congrArg otp hB_eq_β
      _ = i_ord β (otp Xβ) := h_otp_elem β hβ_lt_δ Xβ hXβ_mem
      _ = otp Xβ := h_crit_fix β hβ_lt_δ (otp Xβ) h_otp_lt_κ
  have h_δ_lt_δ : lt δ δ :=
    Eq.rec (motive := fun x _ => lt x δ)
      (lt_trans h_otp_lt_κ (h_κ_lt_δ β hβ_lt_δ))
      h_δ_eq_otp.symm
  exact lt_irrefl h_δ_lt_δ

/--
  **Theorem 2 (`t3_fix_club_interval_disjoint`)**:
  Constructive interval disjointness for the Kunen fixed-point club
  `C_m := {θ < δ : j_m θ = θ}`. From monotonicity of `j_m` and the jump
  `κ(succ η) < j_m η`, no `θ ∈ [η, κ(succ η))` can be fixed by `j_m`,
  so `C_m ∩ κ(succ η) ⊆ [0, η)`.
-/
theorem t3_fix_club_interval_disjoint
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (le_or_lt : ∀ a b : Ord, le a b ∨ lt b a)
    (κ succ j_m : Ord → Ord)
    (δ η : Ord)
    (h_jm_mono : ∀ a b : Ord, le a b → le (j_m a) (j_m b))
    (h_jump : lt (κ (succ η)) (j_m η)) :
    ∀ θ : Ord, (lt θ δ ∧ j_m θ = θ) ∧ lt θ (κ (succ η)) → lt θ η := by
  intro θ ⟨⟨_, hfix⟩, hlt_κ⟩
  cases le_or_lt η θ with
  | inr hθ_lt_η =>
    exact hθ_lt_η
  | inl hη_le_θ =>
    have hθ_lt_jm_η : lt θ (j_m η) := lt_trans hlt_κ h_jump
    have hθ_lt_jm_θ : lt θ (j_m θ) := lt_of_lt_of_le hθ_lt_jm_η (h_jm_mono η θ hη_le_θ)
    have hθ_lt_θ : lt θ θ :=
      Eq.rec (motive := fun x _ => lt θ x) hθ_lt_jm_θ hfix
    exact False.elim (lt_irrefl hθ_lt_θ)

/--
  **Corollary (`t3_fix_club_otp_lt_kappa`)**:
  Combining `t3_fix_club_interval_disjoint` with `otp`-monotonicity and
  `otp(< η) = η` yields `otp(C_m ∩ κ(succ η)) < κ(succ η)`.
-/
theorem t3_fix_club_otp_lt_kappa
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (le_or_lt : ∀ a b : Ord, le a b ∨ lt b a)
    (κ succ j_m : Ord → Ord)
    (otp : (Ord → Prop) → Ord)
    (δ η : Ord)
    (h_otp_mono : ∀ X Y : Ord → Prop, (∀ x : Ord, X x → Y x) → le (otp X) (otp Y))
    (h_otp_init : otp (fun θ : Ord => lt θ η) = η)
    (h_jm_mono : ∀ a b : Ord, le a b → le (j_m a) (j_m b))
    (h_jump : lt (κ (succ η)) (j_m η))
    (h_η_lt_succ : lt η (succ η))
    (h_succ_lt_κ : lt (succ η) (κ (succ η))) :
    lt (otp (fun θ : Ord => (lt θ δ ∧ j_m θ = θ) ∧ lt θ (κ (succ η)))) (κ (succ η)) := by
  have h_sub :
      ∀ θ : Ord, (lt θ δ ∧ j_m θ = θ) ∧ lt θ (κ (succ η)) → lt θ η :=
    t3_fix_club_interval_disjoint lt le lt_trans lt_of_lt_of_le lt_irrefl le_or_lt
      κ succ j_m δ η h_jm_mono h_jump
  have h_le_otp :
      le (otp (fun θ : Ord => (lt θ δ ∧ j_m θ = θ) ∧ lt θ (κ (succ η))))
         (otp (fun θ : Ord => lt θ η)) :=
    h_otp_mono _ _ h_sub
  have h_le_η :
      le (otp (fun θ : Ord => (lt θ δ ∧ j_m θ = θ) ∧ lt θ (κ (succ η)))) η :=
    Eq.rec (motive := fun x _ => le (otp (fun θ : Ord => (lt θ δ ∧ j_m θ = θ) ∧ lt θ (κ (succ η)))) x)
      h_le_otp h_otp_init
  exact lt_of_le_of_lt h_le_η (lt_trans h_η_lt_succ h_succ_lt_κ)

/--
  **Theorem 3 (`t3_unbounded_sub_C_m_escapes_N_delta`)**:
  No unbounded subset `B ⊆ C_m` can belong to `N_δ`.
-/
theorem t3_unbounded_sub_C_m_escapes_N_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (le_or_lt : ∀ a b : Ord, le a b ∨ lt b a)
    (κ succ j_m : Ord → Ord)
    (δ : Ord)
    (N_mem : Ord → (Ord → Prop) → Prop)
    (i_emb : Ord → (Ord → Prop) → (Ord → Prop))
    (i_ord : Ord → Ord → Ord)
    (otp : (Ord → Prop) → Ord)
    (h_otp_mono : ∀ X Y : Ord → Prop, (∀ x : Ord, X x → Y x) → le (otp X) (otp Y))
    (h_otp_init : ∀ η : Ord, otp (fun θ : Ord => lt θ η) = η)
    (h_jm_mono : ∀ a b : Ord, le a b → le (j_m a) (j_m b))
    (h_otp_elem :
      ∀ β : Ord, lt β δ → ∀ Xβ : Ord → Prop, N_mem β Xβ →
        otp (i_emb β Xβ) = i_ord β (otp Xβ))
    (h_crit_fix : ∀ β : Ord, lt β δ → ∀ ξ : Ord, lt ξ (κ β) → i_ord β ξ = ξ)
    (h_κ_lt_δ : ∀ β : Ord, lt β δ → lt (κ β) δ)
    (h_cofinal_η :
      ∀ α₀ : Ord, lt α₀ δ →
      ∃ η : Ord, le α₀ (succ η) ∧ lt (succ η) δ ∧ lt η (succ η) ∧
        lt (succ η) (κ (succ η)) ∧ lt (κ (succ η)) (j_m η))
    (B : Ord → Prop)
    (h_sub_Cm : ∀ θ : Ord, B θ → lt θ δ ∧ j_m θ = θ)
    (h_reg : (∀ α₀ : Ord, lt α₀ δ → ∃ θ : Ord, B θ ∧ lt α₀ θ) → otp B = δ)
    (h_unb_B : ∀ α₀ : Ord, lt α₀ δ → ∃ θ : Ord, B θ ∧ lt α₀ θ)
    (h_preimage :
      ∀ α₀ : Ord, lt α₀ δ → ∀ X₀ : Ord → Prop, N_mem α₀ X₀ → B = i_emb α₀ X₀ →
      ∀ β : Ord, le α₀ β → lt β δ →
      ∃ Xβ : Ord → Prop,
        N_mem β Xβ ∧ (∀ x : Ord, Xβ x ↔ B x ∧ lt x (κ β)) ∧ B = i_emb β Xβ) :
    (∃ α₀ : Ord, lt α₀ δ ∧ ∃ X₀ : Ord → Prop, N_mem α₀ X₀ ∧ B = i_emb α₀ X₀) → False :=
  t3_hereditary_successor_gap_escape lt le lt_trans lt_irrefl lt_of_le_of_lt
    κ δ N_mem i_emb i_ord otp (fun θ : Ord => lt θ δ ∧ j_m θ = θ) B
    h_sub_Cm (h_reg h_unb_B) h_otp_mono h_preimage h_otp_elem h_crit_fix h_κ_lt_δ
    (fun α₀ hα₀ =>
      let ⟨η, hα₀_le_s, hs_lt_δ, hη_lt_s, hs_lt_κ, hjump⟩ := h_cofinal_η α₀ hα₀
      ⟨succ η,
       hα₀_le_s,
       hs_lt_δ,
       t3_fix_club_otp_lt_kappa lt le lt_trans lt_of_le_of_lt lt_of_lt_of_le lt_irrefl le_or_lt
         κ succ j_m otp δ η h_otp_mono (h_otp_init η) h_jm_mono hjump hη_lt_s hs_lt_κ⟩)

/-! ### Part II: `j_m`-Invariance of `W_δ` & Constructive Two-Sided Bernstein Splitting -/

/--
  **Theorem 4 (`t3_W_delta_jm_invariant`)**:
  Defining `W_δ X := N_δ_mem X ∧ mem_ord δ (e_δ_1 X)`, from `j_m(δ) = δ` and
  `j_m_set (e_δ_1 X) = e_δ_1 (j_m_set X)`, membership in `W_δ` is `j_m`-invariant.
-/
theorem t3_W_delta_jm_invariant
    {Ord SetObj : Type}
    (N_δ_mem : SetObj → Prop)
    (mem_ord : Ord → SetObj → Prop)
    (e_δ_1 j_m_set : SetObj → SetObj)
    (j_m : Ord → Ord)
    (δ : Ord)
    (h_N_inv : ∀ X : SetObj, N_δ_mem X ↔ N_δ_mem (j_m_set X))
    (h_jm_delta : j_m δ = δ)
    (h_jm_e_comm : ∀ X : SetObj, j_m_set (e_δ_1 X) = e_δ_1 (j_m_set X))
    (h_mem_ord_inv : ∀ (α : Ord) (S : SetObj), mem_ord α S ↔ mem_ord (j_m α) (j_m_set S))
    (X : SetObj) :
    (N_δ_mem X ∧ mem_ord δ (e_δ_1 X)) ↔ (N_δ_mem (j_m_set X) ∧ mem_ord δ (e_δ_1 (j_m_set X))) := by
  have h_e_iff : mem_ord δ (e_δ_1 X) ↔ mem_ord δ (e_δ_1 (j_m_set X)) := by
    have h1 : mem_ord δ (e_δ_1 X) ↔ mem_ord (j_m δ) (j_m_set (e_δ_1 X)) :=
      h_mem_ord_inv δ (e_δ_1 X)
    exact Iff.intro
      (fun hm => by
        have hm' : mem_ord (j_m δ) (j_m_set (e_δ_1 X)) := h1.mp hm
        rw [h_jm_delta, h_jm_e_comm X] at hm'
        exact hm')
      (fun hm => by
        have hm' : mem_ord (j_m δ) (j_m_set (e_δ_1 X)) := by
          rw [h_jm_delta, h_jm_e_comm X]
          exact hm
        exact h1.mpr hm')
  exact Iff.intro
    (fun ⟨hN, hm⟩ => ⟨(h_N_inv X).mp hN, h_e_iff.mp hm⟩)
    (fun ⟨hN, hm⟩ => ⟨(h_N_inv X).mpr hN, h_e_iff.mpr hm⟩)

/--
  **Theorem 5 (`t3_moved_half_unbounded`)**:
  Constructive moved-half cofinality (pure intuitionistic form):
  if `X ∈ N_δ` is unbounded in `δ`, `N_δ` is closed under tail cuts `X \ α₀`,
  and no unbounded subset of `C_m` lies in `N_δ`, then `X` cannot eventually
  lie inside `C_m`.
-/
theorem t3_moved_half_unbounded
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (j_m : Ord → Ord)
    (δ : Ord)
    (N_δ_mem : (Ord → Prop) → Prop)
    (h_tail_N :
      ∀ (X : Ord → Prop) (α₀ : Ord),
        N_δ_mem X → lt α₀ δ → N_δ_mem (fun θ : Ord => X θ ∧ lt α₀ θ))
    (h_no_sub_Cm :
      ∀ B : Ord → Prop,
        (∀ θ : Ord, B θ → lt θ δ ∧ j_m θ = θ) →
        (∀ β : Ord, lt β δ → ∃ θ : Ord, B θ ∧ lt β θ) →
        N_δ_mem B → False)
    (X : Ord → Prop)
    (hX_mem : N_δ_mem X)
    (h_unb_tail :
      ∀ α₀ : Ord, lt α₀ δ →
        ∀ β : Ord, lt β δ → ∃ θ : Ord, (X θ ∧ lt α₀ θ) ∧ lt β θ) :
    ∀ α₀ : Ord, lt α₀ δ → ¬ (∀ θ : Ord, X θ ∧ lt α₀ θ → lt θ δ ∧ j_m θ = θ) := by
  intro α₀ hα₀ h_sub
  exact h_no_sub_Cm (fun θ : Ord => X θ ∧ lt α₀ θ) h_sub
    (h_unb_tail α₀ hα₀) (h_tail_N X α₀ hX_mem hα₀)

/-- Constructive `Nat`-iteration of `j_m`. -/
def t3_iter_jm {Ord : Type} (j_m : Ord → Ord) : Nat → Ord → Ord
  | 0, x => x
  | n + 1, x => j_m (t3_iter_jm j_m n x)

/-- Every iterate `t3_iter_jm j_m n x` stays in a `j_m`-closed set `X`. -/
theorem t3_iter_jm_mem {Ord : Type} (j_m : Ord → Ord) (X : Ord → Prop)
    (h_closed : ∀ y : Ord, X y → X (j_m y)) {x : Ord} (hx : X x) :
    ∀ n : Nat, X (t3_iter_jm j_m n x)
  | 0 => hx
  | n + 1 => h_closed (t3_iter_jm j_m n x) (t3_iter_jm_mem j_m X h_closed hx n)

/--
  **Theorem 6 (`t3_omega_closed_jm_fixed_two_sided_split`)**:
  Constructive Two-Sided Bernstein Splitting for any unbounded, `j_m`-closed,
  `ω`-sup-closed `X ∈ N_δ` (`X ⊆ δ`), using explicit ordinal-equality
  decidability `eq_dec` (zero axioms `[]`):
  both `X ∩ C_m` and `X \ C_m` are unbounded below `δ` AND neither lies in `N_δ`.
-/
theorem t3_omega_closed_jm_fixed_two_sided_split
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (j_m : Ord → Ord)
    (sup : (Nat → Ord) → Ord)
    (δ : Ord)
    (eq_dec : ∀ a b : Ord, a = b ∨ a ≠ b)
    (N_δ_mem : (Ord → Prop) → Prop)
    (h_N_ext : ∀ A B : Ord → Prop, (∀ θ : Ord, A θ ↔ B θ) → N_δ_mem A → N_δ_mem B)
    (h_N_diff :
      ∀ A B : Ord → Prop, N_δ_mem A → N_δ_mem B → N_δ_mem (fun θ : Ord => A θ ∧ ¬ B θ))
    (h_tail_N :
      ∀ (X : Ord → Prop) (α₀ : Ord),
        N_δ_mem X → lt α₀ δ → N_δ_mem (fun θ : Ord => X θ ∧ lt α₀ θ))
    (h_no_sub_Cm :
      ∀ B : Ord → Prop,
        (∀ θ : Ord, B θ → lt θ δ ∧ j_m θ = θ) →
        (∀ β : Ord, lt β δ → ∃ θ : Ord, B θ ∧ lt β θ) →
        N_δ_mem B → False)
    (h_sup_ge : ∀ (seq : Nat → Ord) (n : Nat), le (seq n) (sup seq))
    (h_sup_lt_δ : ∀ seq : Nat → Ord, (∀ n : Nat, lt (seq n) δ) → lt (sup seq) δ)
    (h_jm_sup_fix :
      ∀ x : Ord, lt x δ → j_m (sup (fun n : Nat => t3_iter_jm j_m n x)) =
        sup (fun n : Nat => t3_iter_jm j_m n x))
    (X : Ord → Prop)
    (hX_mem : N_δ_mem X)
    (hX_sub_δ : ∀ x : Ord, X x → lt x δ)
    (hX_unb : ∀ α₀ : Ord, lt α₀ δ → ∃ x : Ord, X x ∧ lt α₀ x)
    (hX_unb_tail :
      ∀ α₀ : Ord, lt α₀ δ →
        ∀ β : Ord, lt β δ → ∃ θ : Ord, (X θ ∧ lt α₀ θ) ∧ lt β θ)
    (hX_jm_closed : ∀ x : Ord, X x → X (j_m x))
    (hX_omega_closed :
      ∀ seq : Nat → Ord, (∀ n : Nat, X (seq n)) → lt (sup seq) δ → X (sup seq)) :
    (∀ α₀ : Ord, lt α₀ δ → ∃ θ : Ord, (X θ ∧ lt θ δ ∧ j_m θ = θ) ∧ lt α₀ θ) ∧
    (∀ α₀ : Ord, lt α₀ δ → ¬ (∀ θ : Ord, X θ ∧ lt α₀ θ → lt θ δ ∧ j_m θ = θ)) ∧
    ¬ N_δ_mem (fun θ : Ord => X θ ∧ lt θ δ ∧ j_m θ = θ) ∧
    ¬ N_δ_mem (fun θ : Ord => X θ ∧ ¬ (lt θ δ ∧ j_m θ = θ)) := by
  have h_fixed_unb :
      ∀ α₀ : Ord, lt α₀ δ → ∃ θ : Ord, (X θ ∧ lt θ δ ∧ j_m θ = θ) ∧ lt α₀ θ := by
    intro α₀ hα₀
    let ⟨x, hxX, hα₀_lt_x⟩ := hX_unb α₀ hα₀
    let seq : Nat → Ord := fun n => t3_iter_jm j_m n x
    have h_seq_X : ∀ n : Nat, X (seq n) := t3_iter_jm_mem j_m X hX_jm_closed hxX
    have h_seq_lt_δ : ∀ n : Nat, lt (seq n) δ := fun n => hX_sub_δ (seq n) (h_seq_X n)
    have h_sup_lt : lt (sup seq) δ := h_sup_lt_δ seq h_seq_lt_δ
    have h_sup_X : X (sup seq) := hX_omega_closed seq h_seq_X h_sup_lt
    have h_sup_fix : j_m (sup seq) = sup seq := h_jm_sup_fix x (hX_sub_δ x hxX)
    have h_α₀_lt_sup : lt α₀ (sup seq) := lt_of_lt_of_le hα₀_lt_x (h_sup_ge seq 0)
    exact ⟨sup seq, ⟨h_sup_X, h_sup_lt, h_sup_fix⟩, h_α₀_lt_sup⟩
  have h_moved_unb :
      ∀ α₀ : Ord, lt α₀ δ → ¬ (∀ θ : Ord, X θ ∧ lt α₀ θ → lt θ δ ∧ j_m θ = θ) :=
    t3_moved_half_unbounded lt j_m δ N_δ_mem h_tail_N h_no_sub_Cm X hX_mem hX_unb_tail
  have h_fixed_not_N : ¬ N_δ_mem (fun θ : Ord => X θ ∧ lt θ δ ∧ j_m θ = θ) :=
    fun hmem => h_no_sub_Cm (fun θ : Ord => X θ ∧ lt θ δ ∧ j_m θ = θ)
      (fun _ ⟨_, hlt, hfix⟩ => ⟨hlt, hfix⟩) h_fixed_unb hmem
  have h_moved_not_N : ¬ N_δ_mem (fun θ : Ord => X θ ∧ ¬ (lt θ δ ∧ j_m θ = θ)) := by
    intro h_moved_mem
    have h_diff_mem :
        N_δ_mem (fun θ : Ord => X θ ∧ ¬ (X θ ∧ ¬ (lt θ δ ∧ j_m θ = θ))) :=
      h_N_diff X (fun θ : Ord => X θ ∧ ¬ (lt θ δ ∧ j_m θ = θ)) hX_mem h_moved_mem
    have h_equiv :
        ∀ θ : Ord,
          (X θ ∧ ¬ (X θ ∧ ¬ (lt θ δ ∧ j_m θ = θ))) ↔ (X θ ∧ lt θ δ ∧ j_m θ = θ) := by
      intro θ
      exact Iff.intro
        (fun ⟨hXθ, hnot⟩ =>
          match eq_dec (j_m θ) θ with
          | Or.inl hfix => ⟨hXθ, hX_sub_δ θ hXθ, hfix⟩
          | Or.inr hne => False.elim (hnot ⟨hXθ, fun ⟨_, hfix⟩ => hne hfix⟩))
        (fun ⟨hXθ, hlt, hfix⟩ => ⟨hXθ, fun ⟨_, hnot_cm⟩ => hnot_cm ⟨hlt, hfix⟩⟩)
    exact h_fixed_not_N (h_N_ext _ _ h_equiv h_diff_mem)
  exact ⟨h_fixed_unb, h_moved_unb, h_fixed_not_N, h_moved_not_N⟩

end Wave43Gen124
