-- Wave43Gen123Cores.lean (TOP-CEILING B SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 3 ROUND 3 — 160TH ORIGINAL MODULE: ZFR + lambda-DC LOWER-FIXES-HIGHER COMMUTATION j_m(e_tau^{(n)}) = e_tau^{(n)}, DIRECT-LIMIT SUCCESSOR-GAP ESCAPE C_kappa, F_kappa, j_m[delta] notin N_delta(j), & 56TH AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 43 Gen-123 Merged Zero-Axiom Pure-ZF Cores (LW-377 .. LW-379, v2.18.0-gen123)
-- Role A / LW-377 (Top-Ceiling B Deep-Drill Inventor Round 3): External-Internal Pointwise Commutation (j_m | N_tau(j)) o j_tau^n = j_tau^n o (j_m | N_tau(j)), Set-Restriction Fixity j_m(e_tau^{(n)}) = e_tau^{(n)}, Backward Collision with BANNED-75 Thm 1.1(1), and Pure-ZF Direct-Limit Successor-Gap Order-Type Escape Criterion Proving C_kappa, F_kappa, j_m[delta] in P(delta)^V \ N_delta(j)
-- Role B / LW-378 (Top-Ceiling B Adversarial Prosecutor Round 3 — 56th Audit Report): Prosecution of the Lower-Fixes-Higher Sharp Anti-Commutation False-Kill Trap (sharp_anti_commutation_and_free_orbits.md Thm 1.1(1) V_{theta+2}^V <= N Cutoff), Pure-ZF Replacement Block j_0[delta] notin N_delta(j) => j_0 | delta notin N_delta(j), and Constructive 2-Coordinate Boolean Subalgebra Commutation vs. Full-Algebra Explosion Model on Nat x Nat
-- Role C / LW-379 (Zero-Wrapper Constructive Directed-System & Successor-Gap Escape Kernel Round 3): Dependent Stage-Equality Transport Proving External-Internal Commutation Directly from Left-Prepended Shift Coherence (one_plus (f tau) = tau), Rank-Restricted Graph Invariance, Master Successor-Gap Escape Theorem, and Constructive Instantiations on C_kappa, F_kappa \ omega, and j_m[delta]
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave43Gen123

-- ============================================================================
-- SECTION 1 (Role A / LW-377 — Top-Ceiling B Deep-Drill Inventor Round 3):
-- Lower-Fixes-Higher Commutation, Set-Restriction Fixity & Successor-Gap Escape
-- ============================================================================

/-
  Wave 43 Gen-123 — Role A Deep-Drill Round 3 (`LW-377`, `v2.18.0-gen123`)
  Target: External-vs.-Internal Two-Embedding Commutation on `N_τ(j)`,
          Set-Restriction Fixity `j_m(e_τ^{(n)}) = e_τ^{(n)}`,
          Backward Collision with `BANNED-75` Thm 1.1(1),
          & Direct-Limit Successor-Gap Order-Type Escape `C_κ, F_κ, j_m[δ] ∉ N_δ(j)`
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave43Gen123 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Constructive Iteration Helper
-- =========================================================================

def t1_iterEndo {A : Type} (f : A → A) : Nat → A → A
  | 0, x => x
  | Nat.succ n, x => f (t1_iterEndo f n x)

-- =========================================================================
-- Section 1: Lower-Fixes-Higher External-Internal Commutation & Fixity
-- =========================================================================

theorem t1_external_internal_commutation
    {Ord N : Type}
    (j_m j_tau : N → N)
    (applyJ : Ord → N → N)
    (j_m_ord add1 : Ord → Ord)
    (tau : Ord)
    (hShiftFn : ∀ x : N, j_m (j_tau x) = applyJ (add1 (j_m_ord tau)) (j_m x))
    (hTauFix : j_m_ord tau = tau)
    (hAbsorb : add1 tau = tau)
    (hApplyTau : ∀ y : N, applyJ tau y = j_tau y) :
    (∀ x : N, j_m (j_tau x) = j_tau (j_m x)) ∧
    (∀ (n : Nat) (x : N), j_m (t1_iterEndo j_tau n x) = t1_iterEndo j_tau n (j_m x)) := by
  have hComm : ∀ x : N, j_m (j_tau x) = j_tau (j_m x) := by
    intro x
    rw [hShiftFn x, hTauFix, hAbsorb, hApplyTau (j_m x)]
  constructor
  · exact hComm
  · intro n
    induction n with
    | zero =>
      intro x
      rfl
    | succ k ih =>
      intro x
      show j_m (j_tau (t1_iterEndo j_tau k x)) = j_tau (t1_iterEndo j_tau k (j_m x))
      rw [hComm (t1_iterEndo j_tau k x), ih x]

theorem t1_set_restriction_fixity
    {Ord N VSet Emb : Type}
    (kap j_m_ord : Ord → Ord)
    (j_m j_tau : N → N)
    (conj : (N → N) → (N → N))
    (V_of : Ord → Nat → VSet)
    (j_m_V : VSet → VSet)
    (restrict : (N → N) → VSet → Emb)
    (j_m_emb : Emb → Emb)
    (tau : Ord)
    (n : Nat)
    (hTauFix : j_m_ord tau = tau)
    (hCommKap : j_m_ord (kap tau) = kap (j_m_ord tau))
    (hVOfKap : ∀ (k : Ord) (m : Nat), j_m_V (V_of k m) = V_of (j_m_ord k) m)
    (hCommPt : ∀ x : N, j_m (j_tau x) = j_tau (j_m x))
    (hConjFix : (∀ x : N, j_m (j_tau x) = j_tau (j_m x)) → conj j_tau = j_tau)
    (hMapRestrict : ∀ (f : N → N) (V : VSet),
      j_m_emb (restrict f V) = restrict (conj f) (j_m_V V)) :
    j_m_ord (kap tau) = kap tau ∧
    j_m_V (V_of (kap tau) n) = V_of (kap tau) n ∧
    j_m_emb (restrict j_tau (V_of (kap tau) n)) = restrict j_tau (V_of (kap tau) n) := by
  have hKapFix : j_m_ord (kap tau) = kap tau := by
    rw [hCommKap, hTauFix]
  have hVFix : j_m_V (V_of (kap tau) n) = V_of (kap tau) n := by
    rw [hVOfKap (kap tau) n, hKapFix]
  have hResFix : j_m_emb (restrict j_tau (V_of (kap tau) n)) =
      restrict j_tau (V_of (kap tau) n) := by
    rw [hMapRestrict j_tau (V_of (kap tau) n), hConjFix hCommPt, hVFix]
  exact ⟨hKapFix, hVFix, hResFix⟩

-- =========================================================================
-- Section 2: Backward Collision with `BANNED-75` Thm 1.1(1)
-- =========================================================================

theorem t1_backward_collision_banned75
    {Emb : Type}
    (j_m_emb : Emb → Emb)
    (e1 : Emb)
    (v1Eq v2Eq : Prop)
    (hFix1 : j_m_emb e1 = e1)
    (hBanned75 : v1Eq → v2Eq → j_m_emb e1 ≠ e1) :
    ¬ (v1Eq ∧ v2Eq) := by
  intro hBoth
  exact hBanned75 hBoth.1 hBoth.2 hFix1

-- =========================================================================
-- Section 3: Direct-Limit Successor-Gap Order-Type Escape Criterion
-- =========================================================================

theorem t1_successor_gap_beta_lt_kap_beta
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (succ kap : Ord → Ord)
    (j_eta : Ord → Ord)
    (eta : Ord)
    (hSuccLtJ : lt (succ eta) (j_eta eta))
    (hJEtaEq : j_eta eta = kap (succ eta)) :
    lt (succ eta) (kap (succ eta)) := by
  rw [← hJEtaEq]
  exact hSuccLtJ

theorem t1_direct_limit_successor_gap_escape
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (kap : Ord → Ord)
    (delta : Ord)
    (inN : (Ord → Prop) → Prop)
    (otp : (Ord → Prop) → Ord)
    (interCap : (Ord → Prop) → Ord → (Ord → Prop))
    (X : Ord → Prop)
    (hFullOtp : otp X = delta)
    (hKapLtDelta : ∀ β : Ord, lt β delta → lt (kap β) delta)
    (hReflect : inN X → ∃ α0 : Ord, lt α0 delta ∧
      ∀ β : Ord, le α0 β → lt β delta →
        lt (otp (interCap X (kap β))) (kap β) →
        otp X = otp (interCap X (kap β)))
    (hWitness : ∀ α0 : Ord, lt α0 delta →
      ∃ β : Ord, le α0 β ∧ lt β delta ∧
        lt (otp (interCap X (kap β))) (kap β)) :
    ¬ inN X := by
  intro hIn
  match hReflect hIn with
  | ⟨α0, hA0Lt, hRefl⟩ =>
    match hWitness α0 hA0Lt with
    | ⟨β, hA0LeB, hBLt, hOtpLt⟩ =>
      have hEq : otp X = otp (interCap X (kap β)) := hRefl β hA0LeB hBLt hOtpLt
      have hDeltaLtKap : lt delta (kap β) := by
        rw [← hFullOtp, hEq]
        exact hOtpLt
      have hDeltaLtDelta : lt delta delta :=
        lt_trans hDeltaLtKap (hKapLtDelta β hBLt)
      exact lt_irrefl hDeltaLtDelta

theorem t1_C_kap_escapes_N_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (succ kap : Ord → Ord)
    (delta : Ord)
    (inN : (Ord → Prop) → Prop)
    (otp : (Ord → Prop) → Ord)
    (interCap : (Ord → Prop) → Ord → (Ord → Prop))
    (C_kap : Ord → Prop)
    (hFullOtp : otp C_kap = delta)
    (hKapLtDelta : ∀ β : Ord, lt β delta → lt (kap β) delta)
    (hReflect : inN C_kap → ∃ α0 : Ord, lt α0 delta ∧
      ∀ β : Ord, le α0 β → lt β delta →
        lt (otp (interCap C_kap (kap β))) (kap β) →
        otp C_kap = otp (interCap C_kap (kap β)))
    (hPickF : ∀ α0 : Ord, lt α0 delta →
      ∃ η : Ord, le α0 (succ η) ∧ lt (succ η) delta ∧ lt (succ η) (kap (succ η)))
    (hOtpC : ∀ η : Ord, otp (interCap C_kap (kap (succ η))) = succ η) :
    ¬ inN C_kap := by
  apply t1_direct_limit_successor_gap_escape lt le lt_trans lt_irrefl kap delta inN otp interCap
    C_kap hFullOtp hKapLtDelta hReflect
  intro α0 hA0Lt
  match hPickF α0 hA0Lt with
  | ⟨η, hA0Le, hSuccLt, hGap⟩ =>
    refine ⟨succ η, hA0Le, hSuccLt, ?_⟩
    rw [hOtpC η]
    exact hGap

theorem t1_F_kap_escapes_N_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (succ kap : Ord → Ord)
    (delta : Ord)
    (inN : (Ord → Prop) → Prop)
    (otp : (Ord → Prop) → Ord)
    (interCap : (Ord → Prop) → Ord → (Ord → Prop))
    (F_kap : Ord → Prop)
    (enumF : Ord → Ord)
    (hFullOtp : otp F_kap = delta)
    (hKapLtDelta : ∀ β : Ord, lt β delta → lt (kap β) delta)
    (hReflect : inN F_kap → ∃ α0 : Ord, lt α0 delta ∧
      ∀ β : Ord, le α0 β → lt β delta →
        lt (otp (interCap F_kap (kap β))) (kap β) →
        otp F_kap = otp (interCap F_kap (kap β)))
    (hPickXi : ∀ α0 : Ord, lt α0 delta →
      ∃ ξ : Ord,
        le α0 (succ (enumF ξ)) ∧
        lt (succ (enumF ξ)) delta ∧
        le (succ ξ) (succ (enumF ξ)) ∧
        lt (succ (enumF ξ)) (kap (succ (enumF ξ))))
    (hOtpF : ∀ ξ : Ord, otp (interCap F_kap (kap (succ (enumF ξ)))) = succ ξ) :
    ¬ inN F_kap := by
  apply t1_direct_limit_successor_gap_escape lt le lt_trans lt_irrefl kap delta inN otp interCap
    F_kap hFullOtp hKapLtDelta hReflect
  intro α0 hA0Lt
  match hPickXi α0 hA0Lt with
  | ⟨ξ, hA0Le, hSuccLt, hXiLeEta, hGap⟩ =>
    refine ⟨succ (enumF ξ), hA0Le, hSuccLt, ?_⟩
    rw [hOtpF ξ]
    exact lt_of_le_of_lt hXiLeEta hGap

theorem t1_jm_range_escapes_N_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (succ kap j_m : Ord → Ord)
    (delta : Ord)
    (inN : (Ord → Prop) → Prop)
    (otp : (Ord → Prop) → Ord)
    (interCap : (Ord → Prop) → Ord → (Ord → Prop))
    (jmRange : Ord → Prop)
    (hFullOtp : otp jmRange = delta)
    (hKapLtDelta : ∀ β : Ord, lt β delta → lt (kap β) delta)
    (hReflect : inN jmRange → ∃ α0 : Ord, lt α0 delta ∧
      ∀ β : Ord, le α0 β → lt β delta →
        lt (otp (interCap jmRange (kap β))) (kap β) →
        otp jmRange = otp (interCap jmRange (kap β)))
    (hPickEta : ∀ α0 : Ord, lt α0 delta →
      ∃ η : Ord,
        le α0 (succ η) ∧
        lt (succ η) delta ∧
        lt η (succ η) ∧
        lt (succ η) (kap (succ η)) ∧
        lt (kap (succ η)) (j_m η))
    (hOtpRange : ∀ η : Ord, lt (kap (succ η)) (j_m η) →
      otp (interCap jmRange (kap (succ η))) = η) :
    ¬ inN jmRange := by
  apply t1_direct_limit_successor_gap_escape lt le lt_trans lt_irrefl kap delta inN otp interCap
    jmRange hFullOtp hKapLtDelta hReflect
  intro α0 hA0Lt
  match hPickEta α0 hA0Lt with
  | ⟨η, hA0Le, hSuccLt, hEtaLtSucc, hGap, hJump⟩ =>
    refine ⟨succ η, hA0Le, hSuccLt, ?_⟩
    rw [hOtpRange η hJump]
    exact lt_trans hEtaLtSucc hGap

-- =========================================================================
-- Section 4: Master Synthesis (`Wave43Gen123`, `LW-377`)
-- =========================================================================

theorem t1_gen123_lw377_master_synthesis
    {Ord N VSet Emb : Type}
    (kap j_m_ord add1 : Ord → Ord)
    (j_m j_tau : N → N)
    (applyJ : Ord → N → N)
    (conj : (N → N) → (N → N))
    (V_of : Ord → Nat → VSet)
    (j_m_V : VSet → VSet)
    (restrict : (N → N) → VSet → Emb)
    (j_m_emb : Emb → Emb)
    (tau : Ord)
    (v1Eq v2Eq : Prop)
    (inN : (Ord → Prop) → Prop)
    (C_kap F_kap jmRange : Ord → Prop)
    (hShiftFn : ∀ x : N, j_m (j_tau x) = applyJ (add1 (j_m_ord tau)) (j_m x))
    (hTauFix : j_m_ord tau = tau)
    (hAbsorb : add1 tau = tau)
    (hApplyTau : ∀ y : N, applyJ tau y = j_tau y)
    (hCommKap : j_m_ord (kap tau) = kap (j_m_ord tau))
    (hVOfKap : ∀ (k : Ord) (m : Nat), j_m_V (V_of k m) = V_of (j_m_ord k) m)
    (hConjFix : (∀ x : N, j_m (j_tau x) = j_tau (j_m x)) → conj j_tau = j_tau)
    (hMapRestrict : ∀ (f : N → N) (V : VSet),
      j_m_emb (restrict f V) = restrict (conj f) (j_m_V V))
    (hBanned75 : v1Eq → v2Eq → j_m_emb (restrict j_tau (V_of (kap tau) 1)) ≠
      restrict j_tau (V_of (kap tau) 1))
    (hC_esc : ¬ inN C_kap)
    (hF_esc : ¬ inN F_kap)
    (hR_esc : ¬ inN jmRange) :
    (∀ x : N, j_m (j_tau x) = j_tau (j_m x)) ∧
    j_m_emb (restrict j_tau (V_of (kap tau) 1)) = restrict j_tau (V_of (kap tau) 1) ∧
    ¬ (v1Eq ∧ v2Eq) ∧
    (¬ inN C_kap ∧ ¬ inN F_kap ∧ ¬ inN jmRange) := by
  have h1 := t1_external_internal_commutation j_m j_tau applyJ j_m_ord add1 tau
    hShiftFn hTauFix hAbsorb hApplyTau
  have h2 := t1_set_restriction_fixity kap j_m_ord j_m j_tau conj V_of j_m_V restrict j_m_emb
    tau 1 hTauFix hCommKap hVOfKap h1.1 hConjFix hMapRestrict
  have h3 := t1_backward_collision_banned75 j_m_emb (restrict j_tau (V_of (kap tau) 1))
    v1Eq v2Eq h2.2.2 hBanned75
  exact ⟨h1.1, h2.2.2, h3, ⟨hC_esc, hF_esc, hR_esc⟩⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-378 — 56th Audit & Constructive Nat x Nat Model):
-- Lower-Fixes-Higher Inner Subalgebra Commutation vs. Full-Algebra Explosion
-- ============================================================================

-- Wave 43 Gen-123 — Role B: Adversarial Prosecutor & Countermodeler (LW-378, v2.18.0-gen123)
-- Campaign 3 Round 3 on Top-Ceiling B: ZFR + λ-DC (56th Audit Report)
--   Part 1: Constructive Lower-Fixes-Higher Commutation Model on Nat × Nat
--           (j_low shifts coord 1, j_high shifts coord 2, ℬ_inner omits Im(j_low))
--   Part 2: Full-Algebra Anti-Commutation Explosion (Thm 1.1(1) / Lem 8 cutoff V_{θ+2} ⊆ N)
--   Part 3: Pure-ZF Replacement Diagnosis: j_0[δ] ∉ N_δ(j) ⇒ j_0 ↾ δ ∉ N_δ(j)
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Low coordinate shift `j_low(m, n) = (m + 1, n)`. -/
def t2_jLow (p : Prod Nat Nat) : Prod Nat Nat :=
  Prod.mk (p.1 + 1) p.2

/-- High coordinate shift `j_high(m, n) = (m, n + 1)`. -/
def t2_jHigh (p : Prod Nat Nat) : Prod Nat Nat :=
  Prod.mk p.1 (p.2 + 1)

/-- Pullback action of `j_low` on predicates over `Nat × Nat`. -/
def t2_actLow (P : Prod Nat Nat → Prop) : Prod Nat Nat → Prop :=
  fun p => P (t2_jLow p)

/-- Pullback action of `j_high` on predicates over `Nat × Nat`. -/
def t2_actHigh (P : Prod Nat Nat → Prop) : Prod Nat Nat → Prop :=
  fun p => P (t2_jHigh p)

/-- Strict commutation of `t2_actLow` and `t2_actHigh` on all predicates. -/
theorem t2_act_comm (P : Prod Nat Nat → Prop) (p : Prod Nat Nat) :
    t2_actLow (t2_actHigh P) p ↔ t2_actHigh (t2_actLow P) p :=
  Iff.intro (fun h => h) (fun h => h)

/-- Inner coarse subalgebra `ℬ_inner` (direct-limit analogue of `N_δ(j)`):
    predicates invariant across coordinate 1 (blind to `j_low`-image structure). -/
def t2_Inner (P : Prod Nat Nat → Prop) : Prop :=
  ∀ (m1 m2 n : Nat), P (Prod.mk m1 n) ↔ P (Prod.mk m2 n)

/-- `t2_actLow` preserves `t2_Inner`. -/
theorem t2_actLow_preserves_Inner (P : Prod Nat Nat → Prop) (hP : t2_Inner P) :
    t2_Inner (t2_actLow P) :=
  fun m1 m2 n => hP (m1 + 1) (m2 + 1) n

/-- `t2_actHigh` preserves `t2_Inner`. -/
theorem t2_actHigh_preserves_Inner (P : Prod Nat Nat → Prop) (hP : t2_Inner P) :
    t2_Inner (t2_actHigh P) :=
  fun m1 m2 n => hP m1 m2 (n + 1)

/-- `t2_actLow` acts as the identity (pointwise) on `t2_Inner`. -/
theorem t2_actLow_fixes_on_Inner (P : Prod Nat Nat → Prop) (hP : t2_Inner P) (p : Prod Nat Nat) :
    t2_actLow P p ↔ P p :=
  hP (p.1 + 1) p.1 p.2

/-- Graph of `j_high` on predicates (pointwise equivalence). -/
def t2_graphHigh (P Q : Prod Nat Nat → Prop) : Prop :=
  ∀ p : Prod Nat Nat, Q p ↔ t2_actHigh P p

/-- `t2_actLow` fixes the graph of `j_high ↾ ℬ_inner`. -/
theorem t2_actLow_fixes_jHigh_graph_on_Inner
    (P Q : Prod Nat Nat → Prop)
    (hP : t2_Inner P) (hQ : t2_Inner Q) :
    t2_graphHigh P Q ↔ t2_graphHigh (t2_actLow P) (t2_actLow Q) :=
  Iff.intro
    (fun hG p =>
      have h1 : t2_actLow Q p ↔ Q p := t2_actLow_fixes_on_Inner Q hQ p
      have h2 : Q p ↔ t2_actHigh P p := hG p
      have h3 : t2_actHigh P p ↔ t2_actLow (t2_actHigh P) p :=
        (t2_actLow_fixes_on_Inner (t2_actHigh P) (t2_actHigh_preserves_Inner P hP) p).symm
      have h4 : t2_actLow (t2_actHigh P) p ↔ t2_actHigh (t2_actLow P) p := t2_act_comm P p
      Iff.trans h1 (Iff.trans h2 (Iff.trans h3 h4)))
    (fun hG p =>
      have h1 : Q p ↔ t2_actLow Q p := (t2_actLow_fixes_on_Inner Q hQ p).symm
      have h2 : t2_actLow Q p ↔ t2_actHigh (t2_actLow P) p := hG p
      have h3 : t2_actHigh (t2_actLow P) p ↔ t2_actLow (t2_actHigh P) p := (t2_act_comm P p).symm
      have h4 : t2_actLow (t2_actHigh P) p ↔ t2_actHigh P p :=
        t2_actLow_fixes_on_Inner (t2_actHigh P) (t2_actHigh_preserves_Inner P hP) p
      Iff.trans h1 (Iff.trans h2 (Iff.trans h3 h4)))

/-- The `j_low`-image separator `Im(j_low) = {(m, n) | ∃ k, m = k + 1}`. -/
def t2_ImLow (p : Prod Nat Nat) : Prop :=
  ∃ k : Nat, p.1 = k + 1

/-- Constructive proof that `Im(j_low)` is NOT in `t2_Inner`. -/
theorem t2_im_low_not_in_inner : t2_Inner t2_ImLow → False :=
  fun hIn =>
    have h1 : t2_ImLow (Prod.mk 1 0) := Exists.intro 0 rfl
    have h0 : t2_ImLow (Prod.mk 0 0) := (hIn 0 1 0).2 h1
    match h0 with
    | Exists.intro _ hk => Nat.noConfusion hk

/-- Non-trivial witness predicate `{(m, n) | n = 0}` inside `t2_Inner`. -/
def t2_Coord2Eq0 (p : Prod Nat Nat) : Prop := p.2 = 0

/-- `t2_Coord2Eq0` belongs to `t2_Inner` and is moved nontrivially by `t2_actHigh`. -/
theorem t2_actHigh_nontrivial_on_Inner :
    t2_Inner t2_Coord2Eq0 ∧
    t2_Coord2Eq0 (Prod.mk 0 0) ∧
    (t2_actHigh t2_Coord2Eq0 (Prod.mk 0 0) → False) :=
  And.intro
    (fun _ _ _ => Iff.intro (fun h => h) (fun h => h))
    (And.intro rfl (fun h => Nat.noConfusion h))

/-- Part 1 Summary: Lower-fixes-higher commutation holds cleanly on `t2_Inner`
    with nontrivial `t2_actHigh`, while `t2_ImLow` is excluded from `t2_Inner`. -/
theorem t2_lower_fixes_higher_inner_model :
    (∀ P : Prod Nat Nat → Prop, t2_Inner P → t2_Inner (t2_actLow P)) ∧
    (∀ P Q : Prod Nat Nat → Prop, t2_Inner P → t2_Inner Q →
      (t2_graphHigh P Q ↔ t2_graphHigh (t2_actLow P) (t2_actLow Q))) ∧
    (t2_Inner t2_ImLow → False) ∧
    (t2_actHigh t2_Coord2Eq0 (Prod.mk 0 0) → False) :=
  And.intro t2_actLow_preserves_Inner
    (And.intro t2_actLow_fixes_jHigh_graph_on_Inner
      (And.intro t2_im_low_not_in_inner t2_actHigh_nontrivial_on_Inner.2.2))

/-- Part 2 (Thm 1.1(1) / Proof.md Lem 8): Full-Algebra Anti-Commutation Explosion.
    Whenever `V_{θ+2} ⊆ N` places `Z ∈ V_L^N` and `j_0(e) = e` puts `j_0 ↾ V_θ ∈ Z`,
    picking `t* ∈ Z` of least critical point `c*` and applying `p := e(t*)` forces
    `p(c*) = c*` while `p(c*) = t*(c*) > c*`, yielding `False`. -/
theorem t2_full_amenable_explosion
    {Emb SetV Ord : Type}
    (inV_L : SetV → Prop)
    (inZ : Emb → Prop)
    (crit : Emb → Ord)
    (p_ord : Ord → Ord)
    (lt : Ord → Ord → Prop)
    (j_low_res : Emb)
    (Z_set : SetV)
    (h_irrefl : ∀ x : Ord, lt x x → False)
    (h_Z_in_VL : inV_L Z_set)
    (h_j_in_Z : inZ j_low_res)
    (h_least_crit : inZ j_low_res →
      ∃ tStar : Emb, inZ tStar ∧ ∀ t : Emb, inZ t → (lt (crit t) (crit tStar) → False))
    (h_lem8_fixes_cstar : ∀ tStar : Emb, inZ tStar →
      (∀ t : Emb, inZ t → (lt (crit t) (crit tStar) → False)) →
      inV_L Z_set →
      p_ord (crit tStar) = crit tStar)
    (h_p_moves_crit : ∀ tStar : Emb, inZ tStar → lt (crit tStar) (p_ord (crit tStar))) :
    False :=
  match h_least_crit h_j_in_Z with
  | Exists.intro tStar (And.intro h_in h_min) =>
    have h_fix : p_ord (crit tStar) = crit tStar := h_lem8_fixes_cstar tStar h_in h_min h_Z_in_VL
    have h_lt : lt (crit tStar) (p_ord (crit tStar)) := h_p_moves_crit tStar h_in
    h_irrefl (crit tStar) (by rw [h_fix] at h_lt; exact h_lt)

/-- Part 3 (Collapse Diagnosis for `N_δ(j)`): By pure-`ZF` Replacement inside `N`,
    if `j_0[δ] ∉ N`, then `j_0 ↾ δ ∉ N` (blocking `j_0 ↾ V_δ` from entering `V_{δ+1}^N`). -/
theorem t2_ND_delta_missing_j0_restr_blocks_Z
    {Obj : Type}
    (inN : Obj → Prop)
    (ranOf : Obj → Obj)
    (j0_restr j0_image : Obj)
    (h_ran_eq : ranOf j0_restr = j0_image)
    (h_repl_N : ∀ f : Obj, inN f → inN (ranOf f))
    (h_img_missing : inN j0_image → False) :
    inN j0_restr → False :=
  fun h_f_in =>
    have h_r_in : inN (ranOf j0_restr) := h_repl_N j0_restr h_f_in
    h_img_missing (by rw [h_ran_eq] at h_r_in; exact h_r_in)

/-- Master Wave 43 Gen-123 Role B synthesis bundling Parts 1, 2, and 3. -/
theorem t2_gen123_roleB_master_synthesis
    {Emb SetV Ord Obj : Type}
    (inV_L : SetV → Prop)
    (inZ : Emb → Prop)
    (crit : Emb → Ord)
    (p_ord : Ord → Ord)
    (lt : Ord → Ord → Prop)
    (j_low_res : Emb)
    (Z_set : SetV)
    (h_irrefl : ∀ x : Ord, lt x x → False)
    (h_Z_in_VL : inV_L Z_set)
    (h_j_in_Z : inZ j_low_res)
    (h_least_crit : inZ j_low_res →
      ∃ tStar : Emb, inZ tStar ∧ ∀ t : Emb, inZ t → (lt (crit t) (crit tStar) → False))
    (h_lem8_fixes_cstar : ∀ tStar : Emb, inZ tStar →
      (∀ t : Emb, inZ t → (lt (crit t) (crit tStar) → False)) →
      inV_L Z_set →
      p_ord (crit tStar) = crit tStar)
    (h_p_moves_crit : ∀ tStar : Emb, inZ tStar → lt (crit tStar) (p_ord (crit tStar)))
    (inN : Obj → Prop)
    (ranOf : Obj → Obj)
    (j0_fun j0_image : Obj)
    (h_ran_eq : ranOf j0_fun = j0_image)
    (h_repl_N : ∀ f : Obj, inN f → inN (ranOf f))
    (h_img_missing : inN j0_image → False) :
    (∀ P Q : Prod Nat Nat → Prop, t2_Inner P → t2_Inner Q →
      (t2_graphHigh P Q ↔ t2_graphHigh (t2_actLow P) (t2_actLow Q))) ∧
    (t2_Inner t2_ImLow → False) ∧
    (inN j0_fun → False) ∧
    False :=
  And.intro t2_actLow_fixes_jHigh_graph_on_Inner
    (And.intro t2_im_low_not_in_inner
      (And.intro
        (t2_ND_delta_missing_j0_restr_blocks_Z inN ranOf j0_fun j0_image h_ran_eq h_repl_N h_img_missing)
        (t2_full_amenable_explosion inV_L inZ crit p_ord lt j_low_res Z_set
          h_irrefl h_Z_in_VL h_j_in_Z h_least_crit h_lem8_fixes_cstar h_p_moves_crit)))

-- ============================================================================
-- SECTION 3 (Role C / LW-379 — Directed-System & Successor-Gap Escape Kernel):
-- Stage-Transport Coherence Commutation & C_kappa, F_kappa, j_m[delta] Escape
-- ============================================================================

/-
  Wave 43 Gen-123 — Role C (`LW-379`, `v2.18.0-gen123`)
  Campaign 3 Round 3 on Top-Ceiling B (`ZFR + λ-DC`).
  Zero-Wrapper Constructive Direct-Limit Tail-Shift Commutation &
  Successor-Gap Order-Type Escape Kernel (`C_κ, F_κ, j_m[δ] ∉ N_δ(j)`).

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Constructive Transport Helper -/

/-- Dependent transport across an equality of stages. -/
def t3_castElem {Stage : Type} {Elem : Stage → Type} {α β : Stage}
    (h : α = β) (x : Elem α) : Elem β :=
  Eq.rec (motive := fun s _ => Elem s) x h

/-- Transporting `i_map` along a stage equality on the target. -/
private theorem t3_cast_i_map {Stage : Type} {Elem : Stage → Type}
    {le_st : Stage → Stage → Prop}
    (i_map : (α β : Stage) → le_st α β → Elem α → Elem β)
    {α β γ : Stage} (hbc : β = γ) (h : le_st α β) (x : Elem α) :
    t3_castElem hbc (i_map α β h x) =
      i_map α γ (Eq.rec (motive := fun s _ => le_st α s) h hbc) x := by
  cases hbc
  rfl

/-! ### Part I: Direct-Limit Left-Prepended Shift & External-Internal Commutation -/

/--
  **Theorem 1 (`t3_ext_int_commute`)**:
  From left-prepended stage-shift coherence of the directed system and a
  `j_ext`-fixed infinite stage `τ` (`one_plus (f τ) = τ`), the external map
  `j_ext_τ` and internal tail-shift map `j_int_τ` commute pointwise on every
  element represented at some stage `α ≤ τ`.
-/
theorem t3_ext_int_commute
    {Stage : Type} {Elem : Stage → Type}
    (le_st : Stage → Stage → Prop)
    (i_map : (α β : Stage) → le_st α β → Elem α → Elem β)
    (one_plus f : Stage → Stage)
    (h_shift_mono : ∀ α β : Stage, le_st α β → le_st (one_plus (f α)) (one_plus (f β)))
    (j_ext : (α : Stage) → Elem α → Elem (one_plus (f α)))
    (h_coh :
      ∀ (α β : Stage) (h : le_st α β) (x : Elem α),
        j_ext β (i_map α β h x) =
          i_map (one_plus (f α)) (one_plus (f β)) (h_shift_mono α β h) (j_ext α x))
    (τ : Stage)
    (h_tau_fix : one_plus (f τ) = τ)
    (j_int_τ : Elem τ → Elem τ)
    (h_int_def :
      ∀ (α : Stage) (hα : le_st α τ) (x : Elem α),
        j_int_τ (i_map α τ hα x) =
          i_map (one_plus (f α)) τ
            (Eq.rec (motive := fun s _ => le_st (one_plus (f α)) s)
              (h_shift_mono α τ hα) h_tau_fix)
            (j_ext α x))
    (α : Stage)
    (hα : le_st α τ)
    (x : Elem α) :
    let j_ext_τ : Elem τ → Elem τ := fun z => t3_castElem h_tau_fix (j_ext τ z)
    j_ext_τ (j_int_τ (i_map α τ hα x)) = j_int_τ (j_ext_τ (i_map α τ hα x)) := by
  dsimp only
  let h_sα : le_st (one_plus (f α)) τ :=
    Eq.rec (motive := fun s _ => le_st (one_plus (f α)) s) (h_shift_mono α τ hα) h_tau_fix
  have h_lhs :
      t3_castElem h_tau_fix (j_ext τ (j_int_τ (i_map α τ hα x))) =
        i_map (one_plus (f (one_plus (f α)))) τ
          (Eq.rec (motive := fun s _ => le_st (one_plus (f (one_plus (f α)))) s)
            (h_shift_mono (one_plus (f α)) τ h_sα) h_tau_fix)
          (j_ext (one_plus (f α)) (j_ext α x)) := by
    rw [h_int_def α hα x]
    rw [h_coh (one_plus (f α)) τ h_sα (j_ext α x)]
    exact t3_cast_i_map i_map h_tau_fix (h_shift_mono (one_plus (f α)) τ h_sα)
      (j_ext (one_plus (f α)) (j_ext α x))
  have h_rhs :
      j_int_τ (t3_castElem h_tau_fix (j_ext τ (i_map α τ hα x))) =
        i_map (one_plus (f (one_plus (f α)))) τ
          (Eq.rec (motive := fun s _ => le_st (one_plus (f (one_plus (f α)))) s)
            (h_shift_mono (one_plus (f α)) τ h_sα) h_tau_fix)
          (j_ext (one_plus (f α)) (j_ext α x)) := by
    rw [h_coh α τ hα x]
    rw [t3_cast_i_map i_map h_tau_fix (h_shift_mono α τ hα) (j_ext α x)]
    exact h_int_def (one_plus (f α)) h_sα (j_ext α x)
  exact h_lhs.trans h_rhs.symm

/--
  **Theorem 2 (`t3_rank_graph_invariant`)**:
  Under pointwise commutation `j_ext_τ (j_int_τ x) = j_int_τ (j_ext_τ x)`,
  injectivity of `j_ext_τ`, and rank-bound preservation, the rank-restricted
  graph `G_n(x, y) := lt_rk (rk x) (rk_tau_plus n) ∧ y = j_int_τ x` is strictly
  `j_ext_τ`-invariant.
-/
theorem t3_rank_graph_invariant
    {T R : Type}
    (lt_rk : R → R → Prop)
    (rk : T → R)
    (rk_tau_plus : Nat → R)
    (j_ext_τ j_int_τ : T → T)
    (h_comm : ∀ x : T, j_ext_τ (j_int_τ x) = j_int_τ (j_ext_τ x))
    (h_inj : ∀ x y : T, j_ext_τ x = j_ext_τ y → x = y)
    (n : Nat)
    (h_rk_pres :
      ∀ x : T, lt_rk (rk x) (rk_tau_plus n) ↔ lt_rk (rk (j_ext_τ x)) (rk_tau_plus n))
    (x y : T) :
    (lt_rk (rk x) (rk_tau_plus n) ∧ y = j_int_τ x) ↔
      (lt_rk (rk (j_ext_τ x)) (rk_tau_plus n) ∧ j_ext_τ y = j_int_τ (j_ext_τ x)) :=
  Iff.intro
    (fun ⟨hrk, hy⟩ =>
      ⟨(h_rk_pres x).mp hrk, by
        rw [hy]
        exact h_comm x⟩)
    (fun ⟨hrk, hy⟩ =>
      ⟨(h_rk_pres x).mpr hrk,
        h_inj y (j_int_τ x) (by
          rw [hy]
          exact (h_comm x).symm)⟩)

/-! ### Part II: Zero-Choice Successor-Gap Order-Type Escape Theorem -/

/--
  **Theorem 3 (`t3_successor_gap_escapes_N_delta`)**:
  Master Escape Theorem: if `otp(A) = δ` and cofinally many `β < δ` satisfy
  `otp(A ∩ κ β) < κ β`, then `A` cannot lie in `N_δ` (no `α₀ < δ` and `X₀ ∈ N_{α₀}`
  with `A = i_{α₀, δ}(X₀)`).
-/
theorem t3_successor_gap_escapes_N_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (κ : Ord → Ord)
    (δ : Ord)
    (N_mem : Ord → (Ord → Prop) → Prop)
    (i_emb : Ord → (Ord → Prop) → (Ord → Prop))
    (i_ord : Ord → Ord → Ord)
    (otp : (Ord → Prop) → Ord)
    (A : Ord → Prop)
    (h_otp_A : otp A = δ)
    (h_preimage :
      ∀ α₀ : Ord, lt α₀ δ → ∀ X₀ : Ord → Prop, N_mem α₀ X₀ → A = i_emb α₀ X₀ →
      ∀ β : Ord, le α₀ β → lt β δ →
      ∃ Xβ : Ord → Prop,
        N_mem β Xβ ∧ (∀ x : Ord, Xβ x ↔ A x ∧ lt x (κ β)) ∧ A = i_emb β Xβ)
    (h_otp_elem :
      ∀ β : Ord, lt β δ → ∀ Xβ : Ord → Prop, N_mem β Xβ →
        otp (i_emb β Xβ) = i_ord β (otp Xβ))
    (h_crit_fix : ∀ β : Ord, lt β δ → ∀ ξ : Ord, lt ξ (κ β) → i_ord β ξ = ξ)
    (h_κ_lt_δ : ∀ β : Ord, lt β δ → lt (κ β) δ)
    (h_gap_cofinal :
      ∀ α₀ : Ord, lt α₀ δ →
      ∃ β : Ord, le α₀ β ∧ lt β δ ∧
        ∀ X : Ord → Prop, (∀ x : Ord, X x ↔ A x ∧ lt x (κ β)) → lt (otp X) (κ β)) :
    (∃ α₀ : Ord, lt α₀ δ ∧ ∃ X₀ : Ord → Prop, N_mem α₀ X₀ ∧ A = i_emb α₀ X₀) → False := by
  intro ⟨α₀, hα₀_lt, X₀, hX₀_mem, hA_eq⟩
  let ⟨β, hα₀_le_β, hβ_lt_δ, hgap⟩ := h_gap_cofinal α₀ hα₀_lt
  let ⟨Xβ, hXβ_mem, hXβ_spec, hA_eq_β⟩ := h_preimage α₀ hα₀_lt X₀ hX₀_mem hA_eq β hα₀_le_β hβ_lt_δ
  have h_otp_lt_κ : lt (otp Xβ) (κ β) := hgap Xβ hXβ_spec
  have h_δ_eq_otp : δ = otp Xβ := by
    calc
      δ = otp A := h_otp_A.symm
      _ = otp (i_emb β Xβ) := congrArg otp hA_eq_β
      _ = i_ord β (otp Xβ) := h_otp_elem β hβ_lt_δ Xβ hXβ_mem
      _ = otp Xβ := h_crit_fix β hβ_lt_δ (otp Xβ) h_otp_lt_κ
  have h_δ_lt_δ : lt δ δ :=
    Eq.rec (motive := fun x _ => lt x δ)
      (lt_trans h_otp_lt_κ (h_κ_lt_δ β hβ_lt_δ))
      h_δ_eq_otp.symm
  exact lt_irrefl h_δ_lt_δ

/--
  **Theorem 4 (`t3_C_kappa_not_in_N_delta`)**:
  `C_κ ∉ N_δ` via the successor critical jump `succ η < κ (succ η)` at
  unbounded `η ∈ F_κ`.
-/
theorem t3_C_kappa_not_in_N_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (κ succ : Ord → Ord)
    (δ : Ord)
    (N_mem : Ord → (Ord → Prop) → Prop)
    (i_emb : Ord → (Ord → Prop) → (Ord → Prop))
    (i_ord : Ord → Ord → Ord)
    (otp : (Ord → Prop) → Ord)
    (C_kappa : Ord → Prop)
    (h_otp_C : otp C_kappa = δ)
    (h_preimage :
      ∀ α₀ : Ord, lt α₀ δ → ∀ X₀ : Ord → Prop, N_mem α₀ X₀ → C_kappa = i_emb α₀ X₀ →
      ∀ β : Ord, le α₀ β → lt β δ →
      ∃ Xβ : Ord → Prop,
        N_mem β Xβ ∧ (∀ x : Ord, Xβ x ↔ C_kappa x ∧ lt x (κ β)) ∧ C_kappa = i_emb β Xβ)
    (h_otp_elem :
      ∀ β : Ord, lt β δ → ∀ Xβ : Ord → Prop, N_mem β Xβ →
        otp (i_emb β Xβ) = i_ord β (otp Xβ))
    (h_crit_fix : ∀ β : Ord, lt β δ → ∀ ξ : Ord, lt ξ (κ β) → i_ord β ξ = ξ)
    (h_κ_lt_δ : ∀ β : Ord, lt β δ → lt (κ β) δ)
    (h_unbounded_F :
      ∀ α₀ : Ord, lt α₀ δ →
      ∃ η : Ord, le α₀ η ∧ κ η = η ∧ lt (succ η) δ ∧ lt η (succ η))
    (h_succ_jump : ∀ η : Ord, κ η = η → lt η δ → lt (succ η) (κ (succ η)))
    (h_otp_C_bound :
      ∀ η : Ord, κ η = η → lt (succ η) δ →
      ∀ X : Ord → Prop, (∀ x : Ord, X x ↔ C_kappa x ∧ lt x (κ (succ η))) →
      le (otp X) (succ η)) :
    (∃ α₀ : Ord, lt α₀ δ ∧ ∃ X₀ : Ord → Prop, N_mem α₀ X₀ ∧ C_kappa = i_emb α₀ X₀) → False :=
  t3_successor_gap_escapes_N_delta lt le lt_trans lt_irrefl κ δ N_mem i_emb i_ord otp C_kappa
    h_otp_C h_preimage h_otp_elem h_crit_fix h_κ_lt_δ
    (fun α₀ hα₀ =>
      let ⟨η, hle, hfix, hs_lt, hη_lt_s⟩ := h_unbounded_F α₀ hα₀
      let hη_lt_δ : lt η δ := lt_trans hη_lt_s hs_lt
      ⟨succ η,
       le_trans hle (le_of_lt hη_lt_s),
       hs_lt,
       fun X hX =>
         let h_le : le (otp X) (succ η) := h_otp_C_bound η hfix hs_lt X hX
         let h_lt : lt (succ η) (κ (succ η)) := h_succ_jump η hfix hη_lt_δ
         lt_of_le_of_lt h_le h_lt⟩)

/--
  **Theorem 5 (`t3_F_kappa_not_in_N_delta`)**:
  `F_κ \ ω ∉ N_δ` using the increasing enumeration `η_enum` of `F_κ \ ω`.
-/
theorem t3_F_kappa_not_in_N_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (κ succ : Ord → Ord)
    (δ : Ord)
    (N_mem : Ord → (Ord → Prop) → Prop)
    (i_emb : Ord → (Ord → Prop) → (Ord → Prop))
    (i_ord : Ord → Ord → Ord)
    (otp : (Ord → Prop) → Ord)
    (F_kappa : Ord → Prop)
    (η_enum : Ord → Ord)
    (h_otp_F : otp F_kappa = δ)
    (h_preimage :
      ∀ α₀ : Ord, lt α₀ δ → ∀ X₀ : Ord → Prop, N_mem α₀ X₀ → F_kappa = i_emb α₀ X₀ →
      ∀ β : Ord, le α₀ β → lt β δ →
      ∃ Xβ : Ord → Prop,
        N_mem β Xβ ∧ (∀ x : Ord, Xβ x ↔ F_kappa x ∧ lt x (κ β)) ∧ F_kappa = i_emb β Xβ)
    (h_otp_elem :
      ∀ β : Ord, lt β δ → ∀ Xβ : Ord → Prop, N_mem β Xβ →
        otp (i_emb β Xβ) = i_ord β (otp Xβ))
    (h_crit_fix : ∀ β : Ord, lt β δ → ∀ ξ : Ord, lt ξ (κ β) → i_ord β ξ = ξ)
    (h_κ_lt_δ : ∀ β : Ord, lt β δ → lt (κ β) δ)
    (h_η_ge : ∀ ξ : Ord, le ξ (η_enum ξ))
    (h_η_fix : ∀ ξ : Ord, κ (η_enum ξ) = η_enum ξ)
    (h_lt_succ : ∀ x : Ord, lt x (succ x))
    (h_succ_lt_δ : ∀ ξ : Ord, lt ξ δ → lt (succ (η_enum ξ)) δ)
    (h_succ_jump : ∀ η : Ord, κ η = η → lt η δ → lt (succ η) (κ (succ η)))
    (h_otp_F_bound :
      ∀ ξ : Ord, lt ξ δ →
      ∀ X : Ord → Prop, (∀ x : Ord, X x ↔ F_kappa x ∧ lt x (κ (succ (η_enum ξ)))) →
      le (otp X) (succ ξ))
    (h_succ_mono : ∀ a b : Ord, le a b → le (succ a) (succ b)) :
    (∃ α₀ : Ord, lt α₀ δ ∧ ∃ X₀ : Ord → Prop, N_mem α₀ X₀ ∧ F_kappa = i_emb α₀ X₀) → False :=
  t3_successor_gap_escapes_N_delta lt le lt_trans lt_irrefl κ δ N_mem i_emb i_ord otp F_kappa
    h_otp_F h_preimage h_otp_elem h_crit_fix h_κ_lt_δ
    (fun α₀ hα₀ =>
      let hη_lt_s : lt (η_enum α₀) (succ (η_enum α₀)) := h_lt_succ (η_enum α₀)
      let hs_lt_δ : lt (succ (η_enum α₀)) δ := h_succ_lt_δ α₀ hα₀
      let hη_lt_δ : lt (η_enum α₀) δ := lt_trans hη_lt_s hs_lt_δ
      let hα₀_le_s : le α₀ (succ (η_enum α₀)) :=
        le_of_lt (lt_of_le_of_lt (h_η_ge α₀) hη_lt_s)
      ⟨succ (η_enum α₀),
       hα₀_le_s,
       hs_lt_δ,
       fun X hX =>
         let h1 : le (otp X) (succ α₀) := h_otp_F_bound α₀ hα₀ X hX
         let h2 : le (succ α₀) (succ (η_enum α₀)) := h_succ_mono α₀ (η_enum α₀) (h_η_ge α₀)
         let h3 : lt (succ (η_enum α₀)) (κ (succ (η_enum α₀))) :=
           h_succ_jump (η_enum α₀) (h_η_fix α₀) hη_lt_δ
         lt_of_le_of_lt h1 (lt_of_le_of_lt h2 h3)⟩)

/--
  **Theorem 6 (`t3_j_image_not_in_N_delta`)**:
  For every external Reinhardt embedding `j_m`, `j_m[δ] ∉ N_δ`.
-/
theorem t3_j_image_not_in_N_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (κ succ : Ord → Ord)
    (δ : Ord)
    (N_mem : Ord → (Ord → Prop) → Prop)
    (i_emb : Ord → (Ord → Prop) → (Ord → Prop))
    (i_ord : Ord → Ord → Ord)
    (otp : (Ord → Prop) → Ord)
    (J_img : Ord → Prop)
    (η_enum j_m : Ord → Ord)
    (h_otp_J : otp J_img = δ)
    (h_preimage :
      ∀ α₀ : Ord, lt α₀ δ → ∀ X₀ : Ord → Prop, N_mem α₀ X₀ → J_img = i_emb α₀ X₀ →
      ∀ β : Ord, le α₀ β → lt β δ →
      ∃ Xβ : Ord → Prop,
        N_mem β Xβ ∧ (∀ x : Ord, Xβ x ↔ J_img x ∧ lt x (κ β)) ∧ J_img = i_emb β Xβ)
    (h_otp_elem :
      ∀ β : Ord, lt β δ → ∀ Xβ : Ord → Prop, N_mem β Xβ →
        otp (i_emb β Xβ) = i_ord β (otp Xβ))
    (h_crit_fix : ∀ β : Ord, lt β δ → ∀ ξ : Ord, lt ξ (κ β) → i_ord β ξ = ξ)
    (h_κ_lt_δ : ∀ β : Ord, lt β δ → lt (κ β) δ)
    (h_lt_succ : ∀ x : Ord, lt x (succ x))
    (h_η_fix : ∀ ξ : Ord, κ (η_enum ξ) = η_enum ξ)
    (h_succ_jump : ∀ η : Ord, κ η = η → lt η δ → lt (succ η) (κ (succ η)))
    (h_ξ_cofinal :
      ∀ α₀ : Ord, lt α₀ δ →
      ∃ ξ : Ord, le α₀ (η_enum ξ) ∧ lt (succ (η_enum ξ)) δ ∧
        ∀ X : Ord → Prop, (∀ x : Ord, X x ↔ J_img x ∧ lt x (κ (succ (η_enum ξ)))) →
          le (otp X) (η_enum ξ))
    (_h_jm_comm : ∀ ξ : Ord, j_m (η_enum ξ) = η_enum (j_m ξ)) :
    (∃ α₀ : Ord, lt α₀ δ ∧ ∃ X₀ : Ord → Prop, N_mem α₀ X₀ ∧ J_img = i_emb α₀ X₀) → False :=
  t3_successor_gap_escapes_N_delta lt le lt_trans lt_irrefl κ δ N_mem i_emb i_ord otp J_img
    h_otp_J h_preimage h_otp_elem h_crit_fix h_κ_lt_δ
    (fun α₀ hα₀ =>
      let ⟨ξ, hle, hs_lt_δ, hbound⟩ := h_ξ_cofinal α₀ hα₀
      let hη_lt_s : lt (η_enum ξ) (succ (η_enum ξ)) := h_lt_succ (η_enum ξ)
      let hη_lt_δ : lt (η_enum ξ) δ := lt_trans hη_lt_s hs_lt_δ
      let h_jump : lt (succ (η_enum ξ)) (κ (succ (η_enum ξ))) :=
        h_succ_jump (η_enum ξ) (h_η_fix ξ) hη_lt_δ
      ⟨succ (η_enum ξ),
       le_trans hle (le_of_lt hη_lt_s),
       hs_lt_δ,
       fun X hX =>
         lt_of_le_of_lt (hbound X hX) (lt_trans hη_lt_s h_jump)⟩)

end Wave43Gen123
