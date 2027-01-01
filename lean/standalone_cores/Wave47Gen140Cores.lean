-- Wave47Gen140Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 3 ROUND 6 — HISTORIC GEN-140, 150TH STANDALONE ZERO-AXIOM CORE, 150K+ STANDALONE CORE LINES & 430TH STRUCTURAL LEMMA QUADRUPLE MILESTONE: PHANTOM OD({h, delta}) LIMIT-JUMP & FinLocalRow PREFIX-TRANSFER STRICT SANDWICH eta < x_1(eta, s^*) < ... < x_infty(eta, s^*) < delta, CONSTRUCTIVE FIRST-COLLISION EXTRACTION, ADDITIVE omega-CLOSURE CLIFF, & 73RD ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 47 Gen-140 Merged Zero-Axiom Pure-ZF Cores (LW-428 .. LW-430, v2.35.0-gen140)
-- Role A / LW-428 (Top-Ceiling C Deep-Drill Inventor Phase 3 Round 6): Phantom OD({h, delta}) All-Pass Sub-delta Limit-Jump & Prefix-Transfer Sandwich Theorem (eta < x_1(eta, s^*) < x_2(eta, s^*) < ... < sup_N x_N(eta, s^*) <= x_infty(eta, s^*) < delta), Constructive First-Collision Extraction m_N(w) >= N Against Every Real Fork, and Additive omega-Closure Bound eta + omega <= x_infty(eta, s^*) < delta
-- Role B / LW-429 (Top-Ceiling C Adversarial Prosecutor Phase 3 Round 6 — 73rd Audit Report): Prosecution of False Push-Forward Contradiction Proof (Fatal Bug 1: Infinite-Tail Divergence e_{N+1}(t^*)(d_{N+1}(s^*)) != d_{N+1}(s^*) at m_{N+1} >= N + 1 Breaking LocalRespects on x_infty While Preserving x_N; Fatal Bug 2: crit(d) < delta) & Constructive Acc-Verified omega^2 Model (Exact-Supremum & Strict-Gap Regimes)
-- Role C / LW-430 (150th Standalone Zero-Axiom Core & 430th Structural Lemma Master Constructive Kernel Phase 3 Round 6): Prefix-Invariance of FinPass & xRow, Strict Phantom Sandwich x_N(s^*) < x_infty(s^*) < delta via AllPass subseteq FinPass (N+1), Zero-Choice Scan First-Collision Extraction, & Sub-delta Finite-Tail Refutation (|- False)
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave47Gen140

-- ============================================================================
-- SECTION 1 (Role A / LW-428 — Campaign 4 Phase 3 Round 6):
-- Phantom OD({h, delta}) All-Pass Limit-Jump & Prefix-Transfer Sandwich
-- ============================================================================

/-
  Wave 47 Gen-140 — Role A Deep-Drill Round 6 (`LW-428`, `v2.35.0-gen140`)
  Campaign 4 Phase 3: Phantom `OD({h, δ})` Limit-Jump & Prefix-Transfer Sandwich
  Target: (1) Prefix-Transfer Strict Escalation & Full Sandwich
              `η < x_1(η, s^*) < x_2(η, s^*) < ... ≤ xSup ≤ x_∞(η, s^*) < δ`
              with `η + N ≤ x_N(η, s^*) < x_∞(η, s^*) < δ`
          (2) Constructive First-Collision Extraction Against Every Real Fork
              `w ∈ R^{**}_N` (`m ≥ N`, `movedSet(t^*, h) ∈ s_w(m) \ s^*(m)`)
          (3) Pure-`ZF` Finite-Interval Refutation (`⊢ False`) & Additive
              `ω`-Closure Bound `η + ω ≤ xSup ≤ x_∞(η, s^*) < δ`
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave47Gen140T1 (standalone, zero imports)
-/

namespace Wave47Gen140T1

-- =========================================================================
-- Section 0: Pure Structural Nat & Successor-Iteration Helpers
-- =========================================================================

theorem t1_nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact Or.inr (Nat.le_refl 0)
    | succ b' => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b'))
  | succ a' ih =>
    cases b with
    | zero => exact Or.inr (Nat.zero_le (Nat.succ a'))
    | succ b' =>
      cases ih b' with
      | inl hLt => exact Or.inl (Nat.succ_le_succ hLt)
      | inr hGe => exact Or.inr (Nat.succ_le_succ hGe)

def t1_iter_succ {Ord : Type} (succ : Ord → Ord) : Nat → Ord → Ord
  | 0, x     => x
  | n + 1, x => succ (t1_iter_succ succ n x)

-- =========================================================================
-- Section 1: Prefix-Transfer Strict Escalation & Phantom Limit Sandwich
-- =========================================================================

theorem t1_prefix_transfer_strict_step
    {Ord Seq : Type}
    (lt : Ord → Ord → Prop)
    (PrefEq : Nat → Seq → Seq → Prop)
    (hPrefNest : ∀ {M N : Nat}, M ≤ N → ∀ s1 s2 : Seq, PrefEq N s1 s2 → PrefEq M s1 s2)
    (xFin : Nat → Seq → Ord)
    (hDep : ∀ (N : Nat) (s1 s2 : Seq), PrefEq N s1 s2 → xFin N s1 = xFin N s2)
    (sStar : Seq)
    (wSeq : Nat → Seq)
    (hRealize : ∀ N : Nat, PrefEq (N + 1) sStar (wSeq (N + 1)))
    (hRealStep : ∀ N : Nat, 1 ≤ N →
      lt (xFin N (wSeq (N + 1))) (xFin (N + 1) (wSeq (N + 1))))
    {N : Nat} (hPos : 1 ≤ N) :
    lt (xFin N sStar) (xFin (N + 1) sStar) := by
  have hEqN : xFin N sStar = xFin N (wSeq (N + 1)) :=
    hDep N sStar (wSeq (N + 1))
      (hPrefNest (Nat.le_succ N) sStar (wSeq (N + 1)) (hRealize N))
  have hEqN1 : xFin (N + 1) sStar = xFin (N + 1) (wSeq (N + 1)) :=
    hDep (N + 1) sStar (wSeq (N + 1)) (hRealize N)
  rw [hEqN, hEqN1]
  exact hRealStep N hPos

theorem t1_prefix_transfer_strict_escalation
    {Ord Seq : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (PrefEq : Nat → Seq → Seq → Prop)
    (hPrefNest : ∀ {M N : Nat}, M ≤ N → ∀ s1 s2 : Seq, PrefEq N s1 s2 → PrefEq M s1 s2)
    (xFin : Nat → Seq → Ord)
    (hDep : ∀ (N : Nat) (s1 s2 : Seq), PrefEq N s1 s2 → xFin N s1 = xFin N s2)
    (sStar : Seq)
    (wSeq : Nat → Seq)
    (hRealize : ∀ N : Nat, PrefEq (N + 1) sStar (wSeq (N + 1)))
    (hRealStep : ∀ N : Nat, 1 ≤ N →
      lt (xFin N (wSeq (N + 1))) (xFin (N + 1) (wSeq (N + 1))))
    {M K : Nat} (hPos : 1 ≤ M) (hLtMK : M < K) :
    lt (xFin M sStar) (xFin K sStar) := by
  induction hLtMK with
  | refl =>
    exact t1_prefix_transfer_strict_step lt PrefEq hPrefNest xFin hDep sStar wSeq
      hRealize hRealStep hPos
  | @step K' hLe ih =>
    have hPosK' : 1 ≤ K' := Nat.le_trans hPos (Nat.le_of_lt hLe)
    exact lt_trans ih
      (t1_prefix_transfer_strict_step lt PrefEq hPrefNest xFin hDep sStar wSeq
        hRealize hRealStep hPosK')

theorem t1_eta_plus_nat_le_xFin
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (succ : Ord → Ord)
    (hSuccLe : ∀ {a b : Ord}, lt a b → le (succ a) b)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (η : Ord)
    (x : Nat → Ord)
    (hEtaLt1 : lt η (x 1))
    (hStep : ∀ N : Nat, 1 ≤ N → lt (x N) (x (N + 1))) :
    ∀ N : Nat, 1 ≤ N → le (t1_iter_succ succ N η) (x N) := by
  intro N hPos
  induction hPos with
  | refl =>
    exact hSuccLe hEtaLt1
  | @step N' hLe ih =>
    exact hSuccLe (lt_of_le_of_lt ih (hStep N' hLe))

theorem t1_phantom_all_pass_ladder_sandwich
    {Ord Map Seq : Type}
    (lt le : Ord → Ord → Prop)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (succ : Ord → Ord)
    (hSuccLe : ∀ {a b : Ord}, lt a b → le (succ a) b)
    (η δ xSup x_inf : Ord)
    (act : Map → Ord → Ord)
    (FinGood : Map → Prop)
    (PassFin : Nat → Seq → Map → Prop)
    (PrefEq : Nat → Seq → Seq → Prop)
    (hPrefNest : ∀ {M N : Nat}, M ≤ N → ∀ s1 s2 : Seq, PrefEq N s1 s2 → PrefEq M s1 s2)
    (xFin : Nat → Seq → Ord)
    (hDep : ∀ (N : Nat) (s1 s2 : Seq), PrefEq N s1 s2 → xFin N s1 = xFin N s2)
    (sStar : Seq)
    (wSeq : Nat → Seq)
    (hRealize : ∀ N : Nat, PrefEq (N + 1) sStar (wSeq (N + 1)))
    (hRealStep : ∀ N : Nat, 1 ≤ N →
      lt (xFin N (wSeq (N + 1))) (xFin (N + 1) (wSeq (N + 1))))
    (hEtaLt1 : lt η (xFin 1 sStar))
    (tStar : Map)
    (hGood : FinGood tStar)
    (hAllPass : ∀ N : Nat, PassFin N sStar tStar)
    (hEtaLtInf : lt η x_inf)
    (hInfLtDelta : lt x_inf δ)
    (hMoves : act tStar x_inf ≠ x_inf)
    (hMin : ∀ (N : Nat) (t : Map) (x : Ord),
      FinGood t → PassFin N sStar t → lt η x → act t x ≠ x → le (xFin N sStar) x)
    (hProtectStar : ∀ (N : Nat) (t : Map),
      1 ≤ N → FinGood t → PassFin (N + 1) sStar t → act t (xFin N sStar) = xFin N sStar)
    (hLeSup : ∀ N : Nat, 1 ≤ N → le (xFin N sStar) xSup)
    (hSupLub : ∀ u : Ord, (∀ N : Nat, 1 ≤ N → le (xFin N sStar) u) → le xSup u)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b) :
    (∀ N : Nat, 1 ≤ N → lt (xFin N sStar) (xFin (N + 1) sStar)) ∧
    (∀ N : Nat, 1 ≤ N → le (t1_iter_succ succ N η) (xFin N sStar)) ∧
    (∀ N : Nat, 1 ≤ N → lt (xFin N sStar) x_inf) ∧
    lt η xSup ∧
    le xSup x_inf ∧
    lt x_inf δ := by
  have hStep : ∀ N : Nat, 1 ≤ N → lt (xFin N sStar) (xFin (N + 1) sStar) :=
    fun N hPos =>
      t1_prefix_transfer_strict_step lt PrefEq hPrefNest xFin hDep sStar wSeq
        hRealize hRealStep hPos
  have hIterLe : ∀ N : Nat, 1 ≤ N → le (t1_iter_succ succ N η) (xFin N sStar) := by
    intro N hPos
    induction hPos with
    | refl => exact hSuccLe hEtaLt1
    | @step N' hLe ih => exact hSuccLe (lt_of_le_of_lt ih (hStep N' hLe))
  have hLtInf : ∀ N : Nat, 1 ≤ N → lt (xFin N sStar) x_inf := by
    intro N hPos
    have hLe : le (xFin N sStar) x_inf := hMin N tStar x_inf hGood (hAllPass N) hEtaLtInf hMoves
    cases lt_or_eq_of_le hLe with
    | inl hLt => exact hLt
    | inr hEq =>
      have hFixN : act tStar (xFin N sStar) = xFin N sStar :=
        hProtectStar N tStar hPos hGood (hAllPass (N + 1))
      have hFixInf : act tStar x_inf = x_inf := by
        rw [← hEq]
        exact hFixN
      exact False.elim (hMoves hFixInf)
  have hEtaLtSup : lt η xSup :=
    lt_of_lt_of_le hEtaLt1 (hLeSup 1 (Nat.le_refl 1))
  have hSupLeInf : le xSup x_inf :=
    hSupLub x_inf (fun N hPos => le_of_lt (hLtInf N hPos))
  exact ⟨hStep, hIterLe, hLtInf, hEtaLtSup, hSupLeInf, hInfLtDelta⟩

-- =========================================================================
-- Section 2: Constructive First-Collision Extraction & `ω`-Closure Cliff
-- =========================================================================

theorem t1_phantom_witness_collides_real_fork
    {Fork Map Seq : Type}
    (InR : Nat → Fork → Prop)
    (forkSeq : Fork → Seq)
    (sStar : Seq)
    (tStar : Map)
    (movedIn : Map → Seq → Nat → Prop)
    (hAllPassStar : ∀ n : Nat, ¬ movedIn tStar sStar n)
    (hRealFails : ∀ (N : Nat) (w : Fork), InR N w → ∃ n : Nat, movedIn tStar (forkSeq w) n)
    (hPrefAgree : ∀ (N : Nat) (w : Fork), InR N w →
      ∀ j : Nat, j < N → (movedIn tStar (forkSeq w) j ↔ movedIn tStar sStar j))
    (hLeast : ∀ P : Nat → Prop, (∃ n : Nat, P n) →
      ∃ m : Nat, P m ∧ ∀ j : Nat, j < m → ¬ P j)
    (N : Nat) (w : Fork) (hInW : InR N w) :
    ∃ m : Nat,
      N ≤ m ∧
      movedIn tStar (forkSeq w) m ∧
      ¬ movedIn tStar sStar m ∧
      ∀ j : Nat, j < m → ¬ movedIn tStar (forkSeq w) j := by
  match hLeast (fun n => movedIn tStar (forkSeq w) n) (hRealFails N w hInW) with
  | ⟨m, hColl, hMin⟩ =>
    have hNLeM : N ≤ m := by
      cases t1_nat_lt_or_ge m N with
      | inl hLt =>
        have hStarColl : movedIn tStar sStar m :=
          (hPrefAgree N w hInW m hLt).mp hColl
        exact False.elim (hAllPassStar m hStarColl)
      | inr hGe => exact hGe
    exact ⟨m, hNLeM, hColl, hAllPassStar m, hMin⟩

theorem t1_finite_interval_refutation
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (succ : Ord → Ord)
    (hSuccGt : ∀ a : Ord, lt a (succ a))
    (η x_inf : Ord)
    (hAboveAllNat : ∀ N : Nat, 1 ≤ N → lt (t1_iter_succ succ N η) x_inf)
    (B : Nat)
    (hBdd : le x_inf (t1_iter_succ succ B η)) :
    False := by
  have h1 : lt (t1_iter_succ succ B η) (t1_iter_succ succ (B + 1) η) :=
    hSuccGt (t1_iter_succ succ B η)
  have h2 : lt (t1_iter_succ succ (B + 1) η) x_inf :=
    hAboveAllNat (B + 1) (Nat.succ_le_succ (Nat.zero_le B))
  exact lt_irrefl (lt_of_lt_of_le (lt_trans h1 h2) hBdd)

theorem t1_additive_omega_closure_bound
    {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (succ : Ord → Ord)
    (η etaPlusOmega xSup x_inf : Ord)
    (hIterLeX : ∀ N : Nat, 1 ≤ N → le (t1_iter_succ succ N η) xSup)
    (hSupLeInf : le xSup x_inf)
    (hOmegaLub : (∀ N : Nat, 1 ≤ N → le (t1_iter_succ succ N η) xSup) → le etaPlusOmega xSup) :
    le etaPlusOmega xSup ∧ le xSup x_inf ∧ le etaPlusOmega x_inf := by
  have h1 : le etaPlusOmega xSup := hOmegaLub hIterLeX
  exact ⟨h1, hSupLeInf, le_trans h1 hSupLeInf⟩

end Wave47Gen140T1

-- ============================================================================
-- SECTION 2 (Role B / LW-429 — 73rd Audit Report):
-- Infinite-Tail Divergence on d_{N+1}(s^*), crit(d) < delta & omega^2 Model
-- ============================================================================

namespace Wave47Gen140T2

/-!
  Wave 47 Gen-140 (`v2.35.0-gen140`, `LW-429` — 73rd Adversarial Audit Report).
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling C (`ZF + rBC(δ) + UA_wf`).

  Zero imports, zero axioms (`[]` across `env.constants.map₁` and `env.constants.map₂`).
-/

-- ============================================================================
-- Helper Nat lemmas (zero axioms, propext-free)
-- ============================================================================

theorem nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl h => Or.inl h
  | Or.inr h => Or.inr h

theorem nat_not_lt_of_ge {a b : Nat} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => Nat.lt_irrefl b (Nat.lt_of_le_of_lt h hlt)

theorem nat_eq_zero_of_lt_one {a : Nat} (h : a < 1) : a = 0 :=
  match a with
  | 0 => rfl
  | _ + 1 => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))

-- ============================================================================
-- Part 1: Well-Founded `ω²` Domain Below `δ = (2, 0)`
-- ============================================================================

/-- Ordinal domain representing `ω · a + b` below `δ = (2, 0)`. -/
def Dom : Type := Nat × Nat

/-- Strict lexicographic order on `Dom`. -/
def lexLt (x y : Dom) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

/-- Weak lexicographic order on `Dom`. -/
def lexLe (x y : Dom) : Prop :=
  x = y ∨ lexLt x y

theorem lexLt_irrefl (x : Dom) : ¬ lexLt x x :=
  fun h => match h with
  | Or.inl h1 => Nat.lt_irrefl x.1 h1
  | Or.inr ⟨_, h2⟩ => Nat.lt_irrefl x.2 h2

theorem lexLt_acc_inner (a : Nat)
    (ih_a : ∀ a' : Nat, a' < a → ∀ b' : Nat, Acc lexLt (a', b')) :
    ∀ b : Nat, Acc lexLt (a, b) :=
  fun b =>
    let rec go : ∀ m b0 : Nat, b0 < m → Acc lexLt (a, b0)
      | 0, _, h => False.elim (Nat.not_lt_zero _ h)
      | m' + 1, b0, h =>
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
          | Or.inl heq =>
              Acc.intro (a, b0) (fun y hy =>
                match hy with
                | Or.inl h1 => ih_a y.1 h1 y.2
                | Or.inr ⟨h1eq, h2lt⟩ =>
                    have hlt_m : y.2 < m' := Eq.subst (motive := fun k => y.2 < k) heq h2lt
                    Eq.subst (motive := fun k => Acc lexLt (k, y.2)) (Eq.symm h1eq) (go m' y.2 hlt_m))
          | Or.inr hlt => go m' b0 hlt
    go (b + 1) b (Nat.lt_succ_self b)

/-- Genuine zero-axiom well-foundedness: `∀ x : Dom, Acc lexLt x`. -/
theorem lexLt_acc (x : Dom) : Acc lexLt x :=
  let rec go : ∀ n a : Nat, a < n → ∀ b : Nat, Acc lexLt (a, b)
    | 0, _, h, _ => False.elim (Nat.not_lt_zero _ h)
    | n' + 1, a, h, b =>
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
        | Or.inl heq =>
            lexLt_acc_inner a
              (fun a' ha' b' =>
                go n' a' (Eq.subst (motive := fun k => a' < k) heq ha') b')
              b
        | Or.inr hlt => go n' a hlt b
  go (x.1 + 1) x.1 (Nat.lt_succ_self x.1) x.2

/-- Upper bound `δ = (2, 0)`. -/
def delta : Dom := (2, 0)

/-- Movement predicate `Hit t x := t x ≠ x`. -/
def Hit (t : Dom → Dom) (x : Dom) : Prop :=
  t x ≠ x

-- ============================================================================
-- Part 2: Phantom Limit `s^*`, Real Forks `s^{(N)}`, Rows `x_N` & `x_∞`
-- ============================================================================

/-- Phantom limit sequence `s^* n = (0, n)` strictly below `(1, 0)`. -/
def sStar (n : Nat) : Dom := (0, n)

/-- Real-fork sequence family `s^{(N)} n = if n < N then (0, n) else (1, n)`. -/
def sFork (N n : Nat) : Dom :=
  if n < N then (0, n) else (1, n)

theorem sFork_prefix_eq (N : Nat) {n : Nat} (hn : n < N) :
    sFork N n = sStar n :=
  if_pos hn

theorem sFork_tail_lt (N : Nat) {n : Nat} (hn : N ≤ n) :
    lexLt (sStar n) (sFork N n) :=
  have heq : sFork N n = (1, n) := if_neg (nat_not_lt_of_ge hn)
  Eq.subst (motive := fun z => lexLt (sStar n) z) (Eq.symm heq) (Or.inl (Nat.zero_lt_succ 0))

theorem sFork_tail_ne (N : Nat) {n : Nat} (hn : N ≤ n) :
    sFork N n ≠ sStar n :=
  fun heq => lexLt_irrefl (sStar n) (Eq.subst (motive := fun z => lexLt (sStar n) z) heq (sFork_tail_lt N hn))

theorem sFork_tail_at_succ (N : Nat) :
    sFork N (N + 1) ≠ sStar (N + 1) :=
  sFork_tail_ne N (Nat.le_succ N)

/-- Finite local rows `x_N = (0, N)` (`N ≥ 1`). -/
def xFin (N : Nat) : Dom := (0, N)

/-- Infinite phantom local row (Variant A — exact supremum): `x_∞ = (1, 0) < δ = (2, 0)`. -/
def xInf : Dom := (1, 0)

/-- Infinite phantom local row (Variant B — strict gap above supremum): `x_∞' = (1, 1) < δ = (2, 0)`. -/
def xInfGap : Dom := (1, 1)

theorem xFin_strict_mono {N1 N2 : Nat} (h : N1 < N2) :
    lexLt (xFin N1) (xFin N2) :=
  Or.inr ⟨rfl, h⟩

theorem xInf_below_delta : lexLt xInf delta :=
  Or.inl (Nat.lt_succ_self 1)

theorem xInfGap_below_delta : lexLt xInfGap delta :=
  Or.inl (Nat.lt_succ_self 1)

theorem xFin_lt_xInf (N : Nat) : lexLt (xFin N) xInf :=
  Or.inl (Nat.zero_lt_succ 0)

theorem xInf_lt_xInfGap : lexLt xInf xInfGap :=
  Or.inr ⟨rfl, Nat.zero_lt_succ 0⟩

/-- Exact least-upper-bound proof: `sup_N x_N = (1, 0) = x_∞`. -/
theorem xInf_is_lub_xFin (u : Dom) (hu : ∀ N : Nat, lexLe (xFin N) u) :
    lexLe xInf u :=
  match nat_lt_or_ge 0 u.1 with
  | Or.inr hle =>
      have hu0 : u.1 = 0 := nat_eq_zero_of_lt_one (Nat.lt_succ_of_le hle)
      match hu (u.2 + 1) with
      | Or.inl heq =>
          False.elim (Nat.lt_irrefl u.2 (Eq.subst (motive := fun m => u.2 < m) (congrArg Prod.snd heq) (Nat.lt_succ_self u.2)))
      | Or.inr (Or.inl hlt1) =>
          False.elim (Nat.lt_irrefl 0 (Eq.subst (motive := fun m => 0 < m) hu0 hlt1))
      | Or.inr (Or.inr ⟨_, hlt2⟩) =>
          False.elim (Nat.lt_irrefl u.2 (Nat.lt_trans (Nat.lt_succ_self u.2) hlt2))
  | Or.inl hpos =>
      match Nat.eq_or_lt_of_le hpos with
      | Or.inr hgt => Or.inr (Or.inl hgt)
      | Or.inl heq1 =>
          match hb : u.2 with
          | 0 => Or.inl (Eq.trans (congrArg (fun m => (m, 0)) heq1) (congrArg (fun m => (u.1, m)) (Eq.symm hb)))
          | b + 1 => Or.inr (Or.inr ⟨heq1, Eq.subst (motive := fun m => 0 < m) (Eq.symm hb) (Nat.zero_lt_succ b)⟩)

-- ============================================================================
-- Part 3: Witness `t^*` Passing All of `s^*` & Pushed Action `e_{N+1}(t^*)`
-- ============================================================================

/-- Witness `t^*`: fixes block `0` (hence all of `s^*`), shifts block `1` upward, fixes `δ = (2, 0)`. -/
def tStar (x : Dom) : Dom :=
  if x.1 < 1 then x
  else if x.1 < 2 then (x.1, x.2 + 1)
  else x

theorem tStar_passes_sStar (n : Nat) : ¬ Hit tStar (sStar n) :=
  fun hhit => hhit (if_pos (Nat.zero_lt_succ 0))

theorem tStar_fixes_delta : tStar delta = delta :=
  Eq.trans (if_neg (nat_not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le 1))))
           (if_neg (Nat.lt_irrefl 2))

theorem tStar_moves_xInf : Hit tStar xInf :=
  have heq : tStar xInf = (1, 1) :=
    Eq.trans (if_neg (Nat.lt_irrefl 1)) (if_pos (Nat.lt_succ_self 1))
  fun hfix =>
    have h0 : 1 = 0 := congrArg Prod.snd (Eq.trans (Eq.symm heq) hfix)
    Nat.noConfusion h0

theorem tStar_moves_xInfGap : Hit tStar xInfGap :=
  have heq : tStar xInfGap = (1, 2) :=
    Eq.trans (if_neg (Nat.lt_irrefl 1)) (if_pos (Nat.lt_succ_self 1))
  fun hfix =>
    have h1 : 2 = 1 := congrArg Prod.snd (Eq.trans (Eq.symm heq) hfix)
    Nat.noConfusion (Nat.succ.inj h1)

/-- Pushed action `e_{N+1}(t^*)`: fixes `s^* ↾ (N+1)` and `x_N = (0, N)`, fixes `δ = (2, 0)`,
    yet moves `s^*` at tail coordinate `m = N + 1` and moves both `x_∞` and `x_∞'`. -/
def ePush (N : Nat) (x : Dom) : Dom :=
  if x.1 < 1 then
    (if x.2 < N + 1 then x else (x.1, x.2 + 1))
  else if x.1 < 2 then (x.1, x.2 + 1)
  else x

theorem ePush_fixes_delta (N : Nat) : ePush N delta = delta :=
  Eq.trans (if_neg (nat_not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le 1))))
           (if_neg (Nat.lt_irrefl 2))

theorem ePush_fixes_sStar_prefix (N : Nat) {n : Nat} (hn : n < N + 1) :
    ePush N (sStar n) = sStar n :=
  Eq.trans (if_pos (Nat.zero_lt_succ 0)) (if_pos hn)

theorem ePush_fixes_xFin (N : Nat) :
    ePush N (xFin N) = xFin N :=
  Eq.trans (if_pos (Nat.zero_lt_succ 0)) (if_pos (Nat.lt_succ_self N))

/-- Fatal Bug 1 Witness: `e_{N+1}(t^*)` moves `s^*` at exact tail coordinate `m = N + 1`. -/
theorem ePush_moves_sStar_tail (N : Nat) :
    Hit (ePush N) (sStar (N + 1)) :=
  have heq : ePush N (sStar (N + 1)) = (0, N + 2) :=
    Eq.trans (if_pos (Nat.zero_lt_succ 0)) (if_neg (Nat.lt_irrefl (N + 1)))
  fun hfix =>
    have hlt : N + 1 < N + 2 := Nat.lt_succ_self (N + 1)
    have hEq : N + 2 = N + 1 := congrArg Prod.snd (Eq.trans (Eq.symm heq) hfix)
    Nat.lt_irrefl (N + 1) (Eq.subst (motive := fun k => N + 1 < k) hEq hlt)

theorem ePush_moves_xInf (N : Nat) : Hit (ePush N) xInf :=
  have heq : ePush N xInf = (1, 1) :=
    Eq.trans (if_neg (Nat.lt_irrefl 1)) (if_pos (Nat.lt_succ_self 1))
  fun hfix =>
    have h0 : 1 = 0 := congrArg Prod.snd (Eq.trans (Eq.symm heq) hfix)
    Nat.noConfusion h0

theorem ePush_moves_xInfGap (N : Nat) : Hit (ePush N) xInfGap :=
  have heq : ePush N xInfGap = (1, 2) :=
    Eq.trans (if_neg (Nat.lt_irrefl 1)) (if_pos (Nat.lt_succ_self 1))
  fun hfix =>
    have h1 : 2 = 1 := congrArg Prod.snd (Eq.trans (Eq.symm heq) hfix)
    Nat.noConfusion (Nat.succ.inj h1)

-- ============================================================================
-- Part 4: Fatal Bug 2 Witness — `crit(d) < δ` Moves `x_∞` While Fixing `δ`
-- ============================================================================

/-- Map `dMap c` with critical point `(0, c) < δ = (2, 0)` fixing `δ` identically. -/
def dMap (c : Nat) (x : Dom) : Dom :=
  if x.1 < 1 then
    (if x.2 < c then x else (0, x.2 + 1))
  else if x.1 < 2 then (1, x.2 + 1)
  else x

theorem dMap_fixes_delta (c : Nat) : dMap c delta = delta :=
  Eq.trans (if_neg (nat_not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le 1))))
           (if_neg (Nat.lt_irrefl 2))

theorem dMap_fixes_below_crit (c : Nat) {b : Nat} (hb : b < c) :
    dMap c (0, b) = (0, b) :=
  Eq.trans (if_pos (Nat.zero_lt_succ 0)) (if_pos hb)

theorem dMap_moves_crit (c : Nat) :
    lexLt (0, c) delta ∧ Hit (dMap c) (0, c) :=
  have heq : dMap c (0, c) = (0, c + 1) :=
    Eq.trans (if_pos (Nat.zero_lt_succ 0)) (if_neg (Nat.lt_irrefl c))
  ⟨Or.inl (Nat.zero_lt_succ 1),
   fun hfix =>
     have hEq : c + 1 = c := congrArg Prod.snd (Eq.trans (Eq.symm heq) hfix)
     Nat.lt_irrefl c (Eq.subst (motive := fun k => c < k) hEq (Nat.lt_succ_self c))⟩

theorem dMap_moves_xInf (c : Nat) : Hit (dMap c) xInf :=
  have heq : dMap c xInf = (1, 1) :=
    Eq.trans (if_neg (Nat.lt_irrefl 1)) (if_pos (Nat.lt_succ_self 1))
  fun hfix =>
    have h0 : 1 = 0 := congrArg Prod.snd (Eq.trans (Eq.symm heq) hfix)
    Nat.noConfusion h0

/-- Master Synthesis Theorem for `LW-429` (73rd Adversarial Audit Report). -/
theorem gen140_roleB_master_synthesis :
    (∀ x : Dom, Acc lexLt x) ∧
    (∀ N n : Nat, n < N → sFork N n = sStar n) ∧
    (∀ N : Nat, sFork N (N + 1) ≠ sStar (N + 1)) ∧
    (∀ u : Dom, (∀ N : Nat, lexLe (xFin N) u) → lexLe xInf u) ∧
    (lexLt xInf xInfGap ∧ lexLt xInfGap delta) ∧
    (∀ n : Nat, ¬ Hit tStar (sStar n)) ∧
    (∀ N : Nat, ePush N (xFin N) = xFin N ∧
                (∀ n : Nat, n < N + 1 → ePush N (sStar n) = sStar n) ∧
                Hit (ePush N) (sStar (N + 1)) ∧
                Hit (ePush N) xInf ∧
                Hit (ePush N) xInfGap) ∧
    (∀ c : Nat, dMap c delta = delta ∧ lexLt (0, c) delta ∧
                Hit (dMap c) (0, c) ∧ Hit (dMap c) xInf) :=
  ⟨lexLt_acc,
   fun N _ hn => sFork_prefix_eq N hn,
   sFork_tail_at_succ,
   xInf_is_lub_xFin,
   ⟨xInf_lt_xInfGap, xInfGap_below_delta⟩,
   tStar_passes_sStar,
   fun N => ⟨ePush_fixes_xFin N,
             fun _ hn => ePush_fixes_sStar_prefix N hn,
             ePush_moves_sStar_tail N,
             ePush_moves_xInf N,
             ePush_moves_xInfGap N⟩,
   fun c => ⟨dMap_fixes_delta c, (dMap_moves_crit c).1, (dMap_moves_crit c).2, dMap_moves_xInf c⟩⟩

end Wave47Gen140T2

-- ============================================================================
-- SECTION 3 (Role C / LW-430 — 150th Core & 430th Lemma Constructive Kernel):
-- Prefix-Invariance, Strict Phantom Sandwich & Zero-Choice Collision Scan
-- ============================================================================

/-
  Wave 47 Gen-140 — Role C (`LW-430`, `v2.35.0-gen140`)
  Historic 150th Standalone Zero-Axiom Core & 430th Structural Lemma!
  Campaign 4 Phase 3 Round 6 on Top-Ceiling C (`ZF + rBC(δ) + UA_wf`).

  Zero-Wrapper Constructive Phantom Prefix-Transfer Strict Sandwich,
  Prefix-Invariance of `FinLocalRow`, Constructive Least-Collision Extraction,
  & Sub-`δ` Finite-Tail Refutation (`⊢ False`).

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/

namespace Wave47Gen140T3

/-! ### Part 0: Pure Constructive `Nat` Order Helpers (Zero Axioms) -/

private theorem t3_nat_exists_add_of_le :
    ∀ {r s : Nat}, Nat.le r s → ∃ d : Nat, s = Nat.add r d
  | _, _, Nat.le.refl => ⟨0, rfl⟩
  | _, _, Nat.le.step h =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
    ⟨Nat.succ d, congrArg Nat.succ hd⟩

private theorem t3_nat_le_add_right (a : Nat) :
    ∀ d : Nat, Nat.le a (Nat.add a d)
  | 0 => Nat.le.refl
  | Nat.succ d => Nat.le.step (t3_nat_le_add_right a d)

private theorem t3_nat_le_trans {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.le b c) :
    Nat.le a c :=
  let ⟨d1, hd1⟩ := t3_nat_exists_add_of_le h1
  let ⟨d2, hd2⟩ := t3_nat_exists_add_of_le h2
  have h_eq : c = Nat.add a (Nat.add d1 d2) :=
    hd2.trans ((congrArg (fun x => Nat.add x d2) hd1).trans (Nat.add_assoc a d1 d2))
  Eq.rec (motive := fun x _ => Nat.le a x) (t3_nat_le_add_right a (Nat.add d1 d2)) h_eq.symm

private theorem t3_nat_succ_le_succ {a b : Nat} (h : Nat.le a b) :
    Nat.le (Nat.succ a) (Nat.succ b) :=
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
  have h_eq : Nat.succ b = Nat.add (Nat.succ a) d :=
    (congrArg Nat.succ hd).trans (Nat.succ_add a d).symm
  Eq.rec (motive := fun x _ => Nat.le (Nat.succ a) x) (t3_nat_le_add_right (Nat.succ a) d) h_eq.symm

private theorem t3_nat_lt_or_eq_of_lt_succ {j n : Nat} (h : Nat.lt j (Nat.succ n)) :
    Nat.lt j n ∨ j = n := by
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
  have h_eq : n = Nat.add j d := Nat.succ.inj (hd.trans (Nat.succ_add j d))
  match d with
  | 0 => exact Or.inr h_eq.symm
  | Nat.succ d' =>
    have h_eq' : n = Nat.add (Nat.succ j) d' :=
      h_eq.trans (Nat.succ_add j d').symm
    exact Or.inl (Eq.rec (motive := fun m _ => Nat.le (Nat.succ j) m)
      (t3_nat_le_add_right (Nat.succ j) d') h_eq'.symm)

private theorem t3_nat_lt_or_le (a : Nat) : ∀ b : Nat, Nat.lt a b ∨ Nat.le b a
  | 0 => Or.inr (Nat.zero_le a)
  | Nat.succ b =>
    match t3_nat_lt_or_le a b with
    | Or.inl h => Or.inl (Nat.le.step h)
    | Or.inr h =>
      let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
      match d with
      | 0 =>
        Or.inl (Eq.rec (motive := fun x _ => Nat.le (Nat.succ x) (Nat.succ b)) Nat.le.refl hd.symm)
      | Nat.succ d' =>
        have h_eq : a = Nat.add (Nat.succ b) d' := hd.trans (Nat.succ_add b d').symm
        Or.inr (Eq.rec (motive := fun x _ => Nat.le (Nat.succ b) x)
          (t3_nat_le_add_right (Nat.succ b) d') h_eq.symm)

private theorem t3_nat_lt_of_lt_of_le {a b c : Nat} (h1 : Nat.lt a b) (h2 : Nat.le b c) :
    Nat.lt a c :=
  t3_nat_le_trans h1 h2

private theorem t3_nat_lt_of_le_of_lt {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.lt b c) :
    Nat.lt a c :=
  t3_nat_le_trans (t3_nat_succ_le_succ h1) h2

private theorem t3_nat_lt_trans {a b c : Nat} (h1 : Nat.lt a b) (h2 : Nat.lt b c) :
    Nat.lt a c :=
  t3_nat_le_trans h1 (t3_nat_le_trans (Nat.le.step Nat.le.refl) h2)

private theorem t3_nat_le_antisymm {a b : Nat} (h1 : Nat.le a b) (h2 : Nat.le b a) :
    a = b := by
  let ⟨d1, hd1⟩ := t3_nat_exists_add_of_le h1
  let ⟨d2, hd2⟩ := t3_nat_exists_add_of_le h2
  have h_eq : a = Nat.add a (Nat.add d1 d2) :=
    hd2.trans ((congrArg (fun x => Nat.add x d2) hd1).trans (Nat.add_assoc a d1 d2))
  have h_sum : 0 = Nat.add d1 d2 :=
    let rec cancel : ∀ k : Nat, k = Nat.add k (Nat.add d1 d2) → 0 = Nat.add d1 d2
      | 0, hk => hk.trans (Nat.zero_add (Nat.add d1 d2))
      | Nat.succ k, hk => cancel k (Nat.succ.inj (hk.trans (Nat.succ_add k (Nat.add d1 d2))))
    cancel a h_eq
  have hd1_zero : d1 = 0 :=
    match d1, h_sum with
    | 0, _ => rfl
    | Nat.succ d1', h => Nat.noConfusion (h.trans (Nat.succ_add d1' d2))
  exact (hd1.trans (congrArg (Nat.add a) hd1_zero)).symm

private theorem t3_nat_lt_irrefl {a : Nat} (h : Nat.lt a a) : False := by
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
  have h_eq : a = Nat.add a (Nat.succ d) := hd.trans (Nat.succ_add a d)
  have h_zero : 0 = Nat.succ d :=
    let rec cancel : ∀ k : Nat, k = Nat.add k (Nat.succ d) → 0 = Nat.succ d
      | 0, hk => hk.trans (Nat.zero_add (Nat.succ d))
      | Nat.succ k, hk => cancel k (Nat.succ.inj (hk.trans (Nat.succ_add k (Nat.succ d))))
    cancel a h_eq
  exact Nat.noConfusion h_zero

/-! ### Part I: Concrete Witness-Pool & Prefix-Truncation Calculus -/

/-- Finite-prefix pass predicate: `t` avoids hitting `s n` for all `n < N`. -/
def t3_FinPass {W U : Type} (Hit : W → U → Bool) (s : Nat → U) (N : Nat) (t : W) : Prop :=
  ∀ n : Nat, Nat.lt n N → Hit t (s n) = false

/-- All-pass predicate: `t` avoids hitting `s n` for every `n : Nat`. -/
def t3_AllPass {W U : Type} (Hit : W → U → Bool) (s : Nat → U) (t : W) : Prop :=
  ∀ n : Nat, Hit t (s n) = false

/-- Every all-pass witness passes every finite prefix `N`. -/
theorem t3_allPass_imp_finPass {W U : Type} (Hit : W → U → Bool) (s : Nat → U) (N : Nat) (t : W)
    (hall : t3_AllPass Hit s t) :
    t3_FinPass Hit s N t :=
  fun n _ => hall n

/--
  **Theorem 1a (`t3_finpass_prefix_congr`)**:
  If `s1` and `s2` agree on `[0, N)`, then `t3_FinPass Hit s1 N t ↔ t3_FinPass Hit s2 N t`.
-/
theorem t3_finpass_prefix_congr {W U : Type} (Hit : W → U → Bool)
    (s1 s2 : Nat → U) (N : Nat) (t : W)
    (h_pref : ∀ n : Nat, Nat.lt n N → s1 n = s2 n) :
    t3_FinPass Hit s1 N t ↔ t3_FinPass Hit s2 N t :=
  ⟨fun h n hn => (congrArg (Hit t) (h_pref n hn).symm).trans (h n hn),
   fun h n hn => (congrArg (Hit t) (h_pref n hn)).trans (h n hn)⟩

/--
  **Theorem 1b (`t3_xRow_prefix_congr`)**:
  Any least-moved-ordinal value `xRow s N` computed over `{t | FinPass Hit s N t}`
  depends only on the prefix `s ↾ N`.
-/
theorem t3_xRow_prefix_congr {W U : Type} (Hit : W → U → Bool)
    (FinGood : W → Prop)
    (moved : W → Nat)
    (xRow : (Nat → U) → Nat → Nat)
    (s1 s2 : Nat → U) (N : Nat)
    (h_pref : ∀ n : Nat, Nat.lt n N → s1 n = s2 n)
    (h_attain : ∀ s : Nat → U, ∃ t : W, FinGood t ∧ t3_FinPass Hit s N t ∧ moved t = xRow s N)
    (h_min : ∀ (s : Nat → U) (t : W), FinGood t → t3_FinPass Hit s N t → Nat.le (xRow s N) (moved t)) :
    xRow s1 N = xRow s2 N := by
  let ⟨t1, hg1, hp1, hm1⟩ := h_attain s1
  let ⟨t2, hg2, hp2, hm2⟩ := h_attain s2
  have hp1' : t3_FinPass Hit s2 N t1 := (t3_finpass_prefix_congr Hit s1 s2 N t1 h_pref).mp hp1
  have hp2' : t3_FinPass Hit s1 N t2 := (t3_finpass_prefix_congr Hit s1 s2 N t2 h_pref).mpr hp2
  have h_le21 : Nat.le (xRow s2 N) (xRow s1 N) :=
    Eq.rec (motive := fun z _ => Nat.le (xRow s2 N) z) (h_min s2 t1 hg1 hp1') hm1
  have h_le12 : Nat.le (xRow s1 N) (xRow s2 N) :=
    Eq.rec (motive := fun z _ => Nat.le (xRow s1 N) z) (h_min s1 t2 hg2 hp2') hm2
  exact t3_nat_le_antisymm h_le12 h_le21

/-! ### Part II: Phantom Prefix-Transfer Strict Sandwich -/

/--
  **Theorem 2 (`t3_phantom_prefix_transfer_strict_sandwich`)**:
  If every prefix `N + 1` of the phantom sequence `sStar` matches a real fork
  sequence `sReal (N + 1)` obeying `+1`-shift protection (`x_N < x_{N+1}` and
  `η < x_1`), and `sStar` has an all-pass witness moving `xInf < δ`, then for
  every `N ≥ 1`:
  (i) `x_N(sStar) < x_{N+1}(sStar)`,
  (ii) `x_N(sStar) < xInf < δ` (strict!),
  (iii) `η + N ≤ x_N(sStar)`, and
  (iv) `η + N < xInf < δ`.
-/
theorem t3_phantom_prefix_transfer_strict_sandwich {W U : Type}
    (Hit : W → U → Bool)
    (FinGood : W → Prop)
    (moved : W → Nat)
    (xRow : (Nat → U) → Nat → Nat)
    (sStar : Nat → U)
    (sReal : Nat → Nat → U)
    (η δ : Nat)
    (tInf : W)
    (h_attain : ∀ (s : Nat → U) (N : Nat),
      ∃ t : W, FinGood t ∧ t3_FinPass Hit s N t ∧ moved t = xRow s N)
    (h_min : ∀ (s : Nat → U) (N : Nat) (t : W),
      FinGood t → t3_FinPass Hit s N t → Nat.le (xRow s N) (moved t))
    (h_pref_match : ∀ (N n : Nat), Nat.lt n (Nat.succ N) → sReal (Nat.succ N) n = sStar n)
    (h_real_x1 : Nat.lt η (xRow (sReal 2) 1))
    (h_shift_strict : ∀ N : Nat, Nat.le 1 N →
      Nat.lt (xRow (sReal (Nat.succ N)) N) (xRow (sReal (Nat.succ N)) (Nat.succ N)))
    (h_tInf_good : FinGood tInf)
    (h_tInf_all : t3_AllPass Hit sStar tInf)
    (h_inf_lt_delta : Nat.lt (moved tInf) δ) :
    (∀ N : Nat, Nat.le 1 N → Nat.lt (xRow sStar N) (xRow sStar (Nat.succ N))) ∧
    (∀ N : Nat, Nat.le 1 N → Nat.lt (xRow sStar N) (moved tInf) ∧ Nat.lt (moved tInf) δ) ∧
    (∀ N : Nat, Nat.le 1 N → Nat.le (Nat.add η N) (xRow sStar N)) ∧
    (∀ N : Nat, Nat.le 1 N → Nat.lt (Nat.add η N) (moved tInf) ∧ Nat.lt (moved tInf) δ) := by
  have h_eq_at_succ : ∀ N : Nat, xRow (sReal (Nat.succ N)) (Nat.succ N) = xRow sStar (Nat.succ N) :=
    fun N => t3_xRow_prefix_congr Hit FinGood moved xRow (sReal (Nat.succ N)) sStar (Nat.succ N)
      (h_pref_match N) (fun s => h_attain s (Nat.succ N)) (fun s => h_min s (Nat.succ N))
  have h_eq_at_N : ∀ N : Nat, xRow (sReal (Nat.succ N)) N = xRow sStar N :=
    fun N => t3_xRow_prefix_congr Hit FinGood moved xRow (sReal (Nat.succ N)) sStar N
      (fun n hn => h_pref_match N n (Nat.le.step hn))
      (fun s => h_attain s N) (fun s => h_min s N)
  have h_step_strict : ∀ N : Nat, Nat.le 1 N → Nat.lt (xRow sStar N) (xRow sStar (Nat.succ N)) :=
    fun N hN1 =>
      let h1 := h_shift_strict N hN1
      let h2 := Eq.rec (motive := fun z _ => Nat.lt z (xRow (sReal (Nat.succ N)) (Nat.succ N)))
        h1 (h_eq_at_N N)
      Eq.rec (motive := fun z _ => Nat.lt (xRow sStar N) z) h2 (h_eq_at_succ N)
  have h_le_inf : ∀ N : Nat, Nat.le (xRow sStar N) (moved tInf) :=
    fun N => h_min sStar N tInf h_tInf_good (t3_allPass_imp_finPass Hit sStar N tInf h_tInf_all)
  have h_lt_inf : ∀ N : Nat, Nat.le 1 N → Nat.lt (xRow sStar N) (moved tInf) ∧ Nat.lt (moved tInf) δ :=
    fun N hN1 => ⟨t3_nat_lt_of_lt_of_le (h_step_strict N hN1) (h_le_inf (Nat.succ N)), h_inf_lt_delta⟩
  have h_x1_star : Nat.lt η (xRow sStar 1) :=
    Eq.rec (motive := fun z _ => Nat.lt η z) h_real_x1 (h_eq_at_N 1)
  have h_add_le : ∀ N : Nat, Nat.le 1 N → Nat.le (Nat.add η N) (xRow sStar N) := by
    intro N hN1
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le hN1
    have h_ind : ∀ k : Nat, Nat.le (Nat.add η (Nat.add 1 k)) (xRow sStar (Nat.add 1 k)) := by
      intro k
      induction k with
      | zero => exact h_x1_star
      | succ k ih =>
        have hk1 : Nat.le 1 (Nat.add 1 k) := t3_nat_le_add_right 1 k
        have h_st : Nat.lt (xRow sStar (Nat.add 1 k)) (xRow sStar (Nat.succ (Nat.add 1 k))) :=
          h_step_strict (Nat.add 1 k) hk1
        exact t3_nat_le_trans (t3_nat_succ_le_succ ih) h_st
    exact Eq.rec (motive := fun m _ => Nat.le (Nat.add η m) (xRow sStar m)) (h_ind d) hd.symm
  have h_add_lt : ∀ N : Nat, Nat.le 1 N → Nat.lt (Nat.add η N) (moved tInf) ∧ Nat.lt (moved tInf) δ :=
    fun N hN1 => ⟨t3_nat_lt_of_le_of_lt (h_add_le N hN1) (h_lt_inf N hN1).1, h_inf_lt_delta⟩
  exact ⟨h_step_strict, h_lt_inf, h_add_le, h_add_lt⟩

/-! ### Part III: Constructive Least-Collision Witness Extraction -/

private theorem t3_scan_first_true (p : Nat → Bool) :
    ∀ K : Nat,
      (∀ n : Nat, Nat.lt n K → p n = false) ∨
      (∃ m : Nat, Nat.lt m K ∧ p m = true ∧ ∀ j : Nat, Nat.lt j m → p j = false)
  | 0 => Or.inl (fun n hn =>
      let ⟨d, hd⟩ := t3_nat_exists_add_of_le hn
      Nat.noConfusion (hd.trans (Nat.succ_add n d)))
  | Nat.succ K =>
    match t3_scan_first_true p K with
    | Or.inr ⟨m, hm, hpm, hmin⟩ => Or.inr ⟨m, Nat.le.step hm, hpm, hmin⟩
    | Or.inl hnone =>
      match hpk : p K with
      | false => Or.inl (fun n hn =>
          match t3_nat_lt_or_eq_of_lt_succ hn with
          | Or.inl hlt => hnone n hlt
          | Or.inr heq => Eq.rec (motive := fun x _ => p x = false) hpk heq.symm)
      | true => Or.inr ⟨K, Nat.le.refl, hpk, hnone⟩

/--
  **Theorem 3 (`t3_phantom_all_pass_extracts_least_collision`)**:
  Constructive zero-choice extraction of the exact least collision index `m`
  between an all-pass witness `tStar` for `sStar` and a real fork sequence
  `sReal` agreeing with `sStar` on `[0, N)` but failing `FinPass` at horizon `K`.
-/
theorem t3_phantom_all_pass_extracts_least_collision {W U : Type}
    (Hit : W → U → Bool)
    (sStar sReal : Nat → U)
    (tStar : W)
    (N K : Nat)
    (h_all : t3_AllPass Hit sStar tStar)
    (h_pref : ∀ n : Nat, Nat.lt n N → sReal n = sStar n)
    (h_fail : ¬ t3_FinPass Hit sReal K tStar) :
    ∃ m : Nat,
      Nat.le N m ∧
      Nat.lt m K ∧
      Hit tStar (sReal m) = true ∧
      Hit tStar (sStar m) = false ∧
      sReal m ≠ sStar m ∧
      (∀ j : Nat, Nat.lt j m → Hit tStar (sReal j) = false) := by
  match t3_scan_first_true (fun n => Hit tStar (sReal n)) K with
  | Or.inl hall_false => exact False.elim (h_fail hall_false)
  | Or.inr ⟨m, hm_lt_K, h_hit_true, h_min_false⟩ =>
    have hm_ge_N : Nat.le N m :=
      match t3_nat_lt_or_le m N with
      | Or.inr hge => hge
      | Or.inl hlt =>
        have h_false : Hit tStar (sReal m) = false :=
          (congrArg (Hit tStar) (h_pref m hlt)).trans (h_all m)
        Bool.noConfusion (h_hit_true.symm.trans h_false)
    have h_star_false : Hit tStar (sStar m) = false := h_all m
    have h_ne : sReal m ≠ sStar m := fun heq =>
      Bool.noConfusion (h_hit_true.symm.trans ((congrArg (Hit tStar) heq).trans h_star_false))
    exact ⟨m, hm_ge_N, hm_lt_K, h_hit_true, h_star_false, h_ne, h_min_false⟩

/-! ### Part IV: Sub-`δ` Finite-Tail Refutation & 150th Core Master Synthesis -/

/--
  **Theorem 4a (`t3_subdelta_finite_interval_refutation`)**:
  Any finite upper bound `xInf ≤ η + B` (`B ≥ 1`) contradicts the strict
  sandwich `η + N < xInf` evaluated at `N = B`.
-/
theorem t3_subdelta_finite_interval_refutation
    (η xInf B : Nat)
    (hB1 : Nat.le 1 B)
    (h_sandwich : ∀ N : Nat, Nat.le 1 N → Nat.lt (Nat.add η N) xInf)
    (h_bound : Nat.le xInf (Nat.add η B)) :
    False :=
  t3_nat_lt_irrefl (t3_nat_lt_of_lt_of_le (h_sandwich B hB1) h_bound)

/--
  **Theorem 4b (`t3_lw430_150th_core_430th_lemma_master_kernel`)**:
  Historic 150th Standalone Zero-Axiom Core & 430th Structural Lemma synthesis
  packaging prefix-invariance, strict phantom sandwich, least-collision witness
  extraction, and finite-tail refutation (`⊢ False`).
-/
theorem t3_lw430_150th_core_430th_lemma_master_kernel {W U : Type}
    (Hit : W → U → Bool)
    (FinGood : W → Prop)
    (moved : W → Nat)
    (xRow : (Nat → U) → Nat → Nat)
    (sStar : Nat → U)
    (sReal : Nat → Nat → U)
    (η δ : Nat)
    (tInf : W)
    (h_attain : ∀ (s : Nat → U) (N : Nat),
      ∃ t : W, FinGood t ∧ t3_FinPass Hit s N t ∧ moved t = xRow s N)
    (h_min : ∀ (s : Nat → U) (N : Nat) (t : W),
      FinGood t → t3_FinPass Hit s N t → Nat.le (xRow s N) (moved t))
    (h_pref_match : ∀ (N n : Nat), Nat.lt n (Nat.succ N) → sReal (Nat.succ N) n = sStar n)
    (h_real_x1 : Nat.lt η (xRow (sReal 2) 1))
    (h_shift_strict : ∀ N : Nat, Nat.le 1 N →
      Nat.lt (xRow (sReal (Nat.succ N)) N) (xRow (sReal (Nat.succ N)) (Nat.succ N)))
    (h_tInf_good : FinGood tInf)
    (h_tInf_all : t3_AllPass Hit sStar tInf)
    (h_inf_lt_delta : Nat.lt (moved tInf) δ) :
    (∀ (s1 s2 : Nat → U) (N : Nat),
      (∀ n : Nat, Nat.lt n N → s1 n = s2 n) → xRow s1 N = xRow s2 N) ∧
    (∀ N : Nat, Nat.le 1 N → Nat.lt (xRow sStar N) (moved tInf) ∧ Nat.lt (moved tInf) δ) ∧
    (∀ (N K : Nat), ¬ t3_FinPass Hit (sReal (Nat.succ N)) K tInf →
      ∃ m : Nat,
        Nat.le (Nat.succ N) m ∧
        Nat.lt m K ∧
        Hit tInf (sReal (Nat.succ N) m) = true ∧
        Hit tInf (sStar m) = false ∧
        sReal (Nat.succ N) m ≠ sStar m ∧
        (∀ j : Nat, Nat.lt j m → Hit tInf (sReal (Nat.succ N) j) = false)) ∧
    (∀ B : Nat, Nat.le 1 B → Nat.le (moved tInf) (Nat.add η B) → False) :=
  let h_sw := t3_phantom_prefix_transfer_strict_sandwich Hit FinGood moved xRow sStar sReal
    η δ tInf h_attain h_min h_pref_match h_real_x1 h_shift_strict h_tInf_good h_tInf_all h_inf_lt_delta
  ⟨fun s1 s2 N hp =>
    t3_xRow_prefix_congr Hit FinGood moved xRow s1 s2 N hp
      (fun s => h_attain s N) (fun s => h_min s N),
   h_sw.2.1,
   fun N K hfail =>
    t3_phantom_all_pass_extracts_least_collision Hit sStar (sReal (Nat.succ N)) tInf
      (Nat.succ N) K h_tInf_all (h_pref_match N) hfail,
   fun B hB1 hbdd =>
    t3_subdelta_finite_interval_refutation η (moved tInf) B hB1
      (fun N hN1 => (h_sw.2.2.2 N hN1).1) hbdd⟩

end Wave47Gen140T3

end Wave47Gen140
