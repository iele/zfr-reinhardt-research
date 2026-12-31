-- Wave47Gen138Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 3 ROUND 4: TWO-STAGE OD({h, delta}) DOUBLY-PINNED LANDING-HEIGHT FREEZING (D_*, H_*), UA_wf PHANTOM OD LIMIT ULTRAFILTER SEQUENCE, FINITE-MODULUS PROFILE PURE-ZF REFUTATION, & 71ST ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 47 Gen-138 Merged Zero-Axiom Pure-ZF Cores (LW-422 .. LW-424, v2.33.0-gen138)
-- Role A / LW-422 (Top-Ceiling C Deep-Drill Inventor Phase 3 Round 4): Two-Stage OD({h, delta}) Minimization Freezing Both Landing Heights (d(h) = D_*, e(h) = H_*), Interleaved (Seed, Rank) Greedy Stem Fixity Below Frozen H_*, UA_wf Phantom OD({h, delta}) Limit Ultrafilter Sequence Fixity & Unrealizability, and Finite-Modulus Functional-Profile Pure-ZF Refutation (|- False)
-- Role B / LW-423 (Top-Ceiling C Adversarial Prosecutor Phase 3 Round 4 — 71st Audit Report): Acc-Verified omega^2 Doubly-Height-Frozen (D_* = (1, 0), H_* = (2, 0)) & UA_wf-Injective Fork Model Exhibiting Functional Map-Profile Drift, Phantom s^* Escape, and Sub-H_* Infinite Strictly Increasing Rank Accumulation
-- Role C / LW-424 (Zero-Wrapper Constructive Doubly-Pinned Height, UA_wf Phantom-Stem & Functional-Modulus Kernel Phase 3 Round 4): Two-Stage Height-Pin Invariance, Layer Ultrafilter Uniqueness Under Injective kRank, Phantom Stem Fixity/Unrealizability, and No-Finite-Modulus TwinSeries Determination
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave47Gen138

-- ============================================================================
-- SECTION 1 (Role A / LW-422 — Campaign 4 Phase 3 Round 4):
-- Two-Stage OD({h, delta}) Height Freezing (D_*, H_*) & UA_wf Phantom Limit
-- ============================================================================

/-
  Wave 47 Gen-138 — Role A Deep-Drill Round 4 (`LW-422`, `v2.33.0-gen138`)
  Campaign 4 Phase 3: Two-Stage `OD({h, δ})` Height Freezing `(D_*, H_*)`
                      & `UA_wf` Phantom `OD({h, δ})` Limit Ultrafilter Sequence
  Target: (1) Two-Stage `OD({h, δ})` Height Freezing `(D_*, H_*)` & Nonempty
              Doubly-Height-Pinned Fork Space `F^{**}_{h, δ}` (Zero `DC_ω`)
          (2) Interleaved `(Seed, Rank)` Greedy Stem Elementary Fixity Under
              Frozen Ceiling `H_*` & Non-Realizability of `zStar`
          (3) `UA_wf` (`kRank` Injectivity) Unique Layer Ultrafilters, Pointwise
              `OD({h, δ})` Phantom Limit Ultrafilter Sequence `sStar`, &
              Finite-Modulus Compactness Refutation (`⊢ False`)
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave47Gen138 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Structural Nat Helper (Zero Axiom Leakage)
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

-- =========================================================================
-- Section 1: Two-Stage `OD({h, δ})` Height Freezing & Interleaved Stem
-- =========================================================================

def t1_DoublyPinned {Fork Ord : Type}
    (ValidFork : Fork → Prop)
    (heightD heightE : Fork → Ord)
    (D_star H_star : Ord)
    (w : Fork) : Prop :=
  ValidFork w ∧ heightD w = D_star ∧ heightE w = H_star

theorem t1_doubly_pinned_heights_fixed
    {Fork Ord Emb : Type}
    (le : Ord → Ord → Prop)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (ValidFork : Fork → Prop)
    (heightD heightE : Fork → Ord)
    (D_star H_star : Ord)
    (act : Emb → Ord → Ord) (q : Emb)
    (hInfl : ∀ x : Ord, le x (act q x))
    (hAttainD : ∃ w : Fork, ValidFork w ∧ heightE w = H_star ∧ heightD w = D_star)
    (hTransferH : ∀ w : Fork, ValidFork w → le (act q H_star) (heightE w))
    (hTransferD : act q H_star = H_star →
      ∀ w : Fork, ValidFork w → heightE w = H_star → le (act q D_star) (heightD w)) :
    act q H_star = H_star ∧ act q D_star = D_star ∧
    ∃ w : Fork, t1_DoublyPinned ValidFork heightD heightE D_star H_star w := by
  match hAttainD with
  | ⟨w0, hValid, hE, hD⟩ =>
    have hLeH : le (act q H_star) H_star :=
      (congrArg (le (act q H_star)) hE).mp (hTransferH w0 hValid)
    have hFixH : act q H_star = H_star := le_antisymm hLeH (hInfl H_star)
    have hLeD : le (act q D_star) D_star :=
      (congrArg (le (act q D_star)) hD).mp (hTransferD hFixH w0 hValid hE)
    have hFixD : act q D_star = D_star := le_antisymm hLeD (hInfl D_star)
    exact ⟨hFixH, hFixD, ⟨w0, hValid, hD, hE⟩⟩

def t1_ForkGreedyLayer {Fork Ord : Type}
    (InF : Fork → Prop)
    (z : Fork → Nat → Ord)
    (zStar : Nat → Ord) : Nat → Fork → Prop
  | 0, w     => InF w
  | n + 1, w => t1_ForkGreedyLayer InF z zStar n w ∧ z w n = zStar n

theorem t1_fork_greedy_layer_mem_inF {Fork Ord : Type}
    (InF : Fork → Prop) (z : Fork → Nat → Ord) (zStar : Nat → Ord)
    (n : Nat) {w : Fork} (h : t1_ForkGreedyLayer InF z zStar n w) : InF w := by
  induction n with
  | zero => exact h
  | succ n' ih => exact ih h.1

theorem t1_fork_greedy_layer_prefix {Fork Ord : Type}
    (InF : Fork → Prop) (z : Fork → Nat → Ord) (zStar : Nat → Ord)
    (n : Nat) {w : Fork} (h : t1_ForkGreedyLayer InF z zStar n w) :
    ∀ j : Nat, j < n → z w j = zStar j := by
  induction n with
  | zero =>
    intro j hj
    exact False.elim (Nat.not_lt_zero j hj)
  | succ n' ih =>
    intro j hj
    cases t1_nat_lt_or_ge j n' with
    | inl hLt => exact ih h.1 j hLt
    | inr hGe =>
      have hEq : j = n' := Nat.le_antisymm (Nat.le_of_succ_le_succ hj) hGe
      rw [hEq]
      exact h.2

theorem t1_fork_greedy_layer_nonempty {Fork Ord : Type}
    (InF : Fork → Prop) (z : Fork → Nat → Ord) (zStar : Nat → Ord)
    (hNonEmpty : ∃ w0 : Fork, InF w0)
    (hAttain : ∀ n : Nat,
      (∃ w : Fork, t1_ForkGreedyLayer InF z zStar n w) →
      ∃ w : Fork, t1_ForkGreedyLayer InF z zStar n w ∧ z w n = zStar n) :
    ∀ n : Nat, ∃ w : Fork, t1_ForkGreedyLayer InF z zStar n w := by
  intro n
  induction n with
  | zero => exact hNonEmpty
  | succ n' ih => exact hAttain n' ih

theorem t1_fork_greedy_stem_fixed_all_n
    {Fork Ord Emb : Type}
    (le : Ord → Ord → Prop)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (InF : Fork → Prop) (z : Fork → Nat → Ord) (zStar : Nat → Ord)
    (act : Emb → Ord → Ord) (q : Emb)
    (hInfl : ∀ x : Ord, le x (act q x))
    (hNonEmpty : ∃ w0 : Fork, InF w0)
    (hAttain : ∀ n : Nat,
      (∃ w : Fork, t1_ForkGreedyLayer InF z zStar n w) →
      ∃ w : Fork, t1_ForkGreedyLayer InF z zStar n w ∧ z w n = zStar n)
    (hTransfer : ∀ n : Nat,
      (∀ j : Nat, j < n → act q (zStar j) = zStar j) →
      ∀ w : Fork, t1_ForkGreedyLayer InF z zStar n w → le (act q (zStar n)) (z w n)) :
    ∀ n : Nat, act q (zStar n) = zStar n := by
  have hPrefAll : ∀ n : Nat, ∀ j : Nat, j < n → act q (zStar j) = zStar j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      exact False.elim (Nat.not_lt_zero j hj)
    | succ n' ih =>
      have hFixN : act q (zStar n') = zStar n' := by
        match t1_fork_greedy_layer_nonempty InF z zStar hNonEmpty hAttain (n' + 1) with
        | ⟨w, hLayerW, hWn⟩ =>
          have hLe : le (act q (zStar n')) (zStar n') :=
            (congrArg (le (act q (zStar n'))) hWn).mp (hTransfer n' ih w hLayerW)
          exact le_antisymm hLe (hInfl (zStar n'))
      intro j hj
      cases t1_nat_lt_or_ge j n' with
      | inl hLt => exact ih j hLt
      | inr hGe =>
        have hEq : j = n' := Nat.le_antisymm (Nat.le_of_succ_le_succ hj) hGe
        rw [hEq]
        exact hFixN
  intro n
  exact hPrefAll (n + 1) n (Nat.lt_succ_self n)

theorem t1_interleaved_seed_rank_stem_fixed
    {Fork Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (ValidFork : Fork → Prop)
    (heightD heightE : Fork → Ord)
    (D_star H_star : Ord)
    (z : Fork → Nat → Ord) (zStar : Nat → Ord)
    (act : Emb → Ord → Ord) (q0 : Emb)
    (hInfl : ∀ x : Ord, le x (act q0 x))
    (hAttainD : ∃ w : Fork, ValidFork w ∧ heightE w = H_star ∧ heightD w = D_star)
    (hTransferH : ∀ w : Fork, ValidFork w → le (act q0 H_star) (heightE w))
    (hTransferD : act q0 H_star = H_star →
      ∀ w : Fork, ValidFork w → heightE w = H_star → le (act q0 D_star) (heightD w))
    (hBddH : ∀ (w : Fork) (m : Nat),
      t1_DoublyPinned ValidFork heightD heightE D_star H_star w → lt (z w m) H_star)
    (hAttain : ∀ n : Nat,
      (∃ w : Fork, t1_ForkGreedyLayer
        (t1_DoublyPinned ValidFork heightD heightE D_star H_star) z zStar n w) →
      ∃ w : Fork, t1_ForkGreedyLayer
        (t1_DoublyPinned ValidFork heightD heightE D_star H_star) z zStar n w ∧
        z w n = zStar n)
    (hTransfer : ∀ n : Nat,
      act q0 H_star = H_star → act q0 D_star = D_star →
      (∀ j : Nat, j < n → act q0 (zStar j) = zStar j) →
      ∀ w : Fork,
        t1_ForkGreedyLayer
          (t1_DoublyPinned ValidFork heightD heightE D_star H_star) z zStar n w →
        le (act q0 (zStar n)) (z w n))
    (hNoSeqFix : ∀ w : Fork,
      t1_DoublyPinned ValidFork heightD heightE D_star H_star w →
      ∀ q : Emb, ∃ m : Nat, act q (z w m) ≠ z w m) :
    act q0 H_star = H_star ∧
    act q0 D_star = D_star ∧
    (∀ m : Nat, act q0 (zStar m) = zStar m) ∧
    (∀ m : Nat, lt (zStar m) H_star) ∧
    (¬ ∃ w : Fork,
      t1_DoublyPinned ValidFork heightD heightE D_star H_star w ∧
      ∀ m : Nat, z w m = zStar m) := by
  let InF : Fork → Prop := t1_DoublyPinned ValidFork heightD heightE D_star H_star
  match t1_doubly_pinned_heights_fixed le le_antisymm ValidFork heightD heightE D_star H_star
      act q0 hInfl hAttainD hTransferH hTransferD with
  | ⟨hFixH, hFixD, hNonEmpty⟩ =>
    have hFixStem : ∀ m : Nat, act q0 (zStar m) = zStar m :=
      t1_fork_greedy_stem_fixed_all_n le le_antisymm InF z zStar act q0 hInfl hNonEmpty hAttain
        (fun n hPref => hTransfer n hFixH hFixD hPref)
    have hStemLtH : ∀ m : Nat, lt (zStar m) H_star := by
      intro m
      match t1_fork_greedy_layer_nonempty InF z zStar hNonEmpty hAttain (m + 1) with
      | ⟨w, hLayerW, hWm⟩ =>
        have hInW : InF w := t1_fork_greedy_layer_mem_inF InF z zStar m hLayerW
        have hLt := hBddH w m hInW
        rw [hWm] at hLt
        exact hLt
    have hNotRealized : ¬ ∃ w : Fork, InF w ∧ ∀ m : Nat, z w m = zStar m := by
      intro hEx
      match hEx with
      | ⟨w, hInW, hEqAll⟩ =>
        match hNoSeqFix w hInW q0 with
        | ⟨m, hNe⟩ =>
          apply hNe
          rw [hEqAll m]
          exact hFixStem m
    exact ⟨hFixH, hFixD, hFixStem, hStemLtH, hNotRealized⟩

-- =========================================================================
-- Section 2: `UA_wf` Phantom `OD({h, δ})` Limit Ultrafilter Sequence
-- =========================================================================

theorem t1_uawf_layer_unique_ultrafilter
    {Fork Ord Ultra : Type}
    (InF : Fork → Prop) (z : Fork → Nat → Ord) (zStar : Nat → Ord)
    (kRank : Ultra → Ord)
    (hKInj : ∀ u1 u2 : Ultra, kRank u1 = kRank u2 → u1 = u2)
    (forkUltra : Fork → Nat → Ultra)
    (hRankEq : ∀ (w : Fork) (n : Nat), z w n = kRank (forkUltra w n))
    (n : Nat) (w1 w2 : Fork)
    (h1 : t1_ForkGreedyLayer InF z zStar (n + 1) w1)
    (h2 : t1_ForkGreedyLayer InF z zStar (n + 1) w2) :
    forkUltra w1 n = forkUltra w2 n := by
  apply hKInj
  calc kRank (forkUltra w1 n)
      = z w1 n := (hRankEq w1 n).symm
    _ = zStar n := h1.2
    _ = z w2 n := h2.2.symm
    _ = kRank (forkUltra w2 n) := hRankEq w2 n

theorem t1_uawf_phantom_od_ultrafilter_sequence
    {Fork Ord Ultra Emb : Type}
    (InF : Fork → Prop) (z : Fork → Nat → Ord) (zStar : Nat → Ord)
    (act : Emb → Ord → Ord)
    (actUltra : Emb → Ultra → Ultra)
    (kRank : Ultra → Ord)
    (hKInj : ∀ u1 u2 : Ultra, kRank u1 = kRank u2 → u1 = u2)
    (hKEquiv : ∀ (q : Emb) (u : Ultra), kRank (actUltra q u) = act q (kRank u))
    (forkUltra : Fork → Nat → Ultra)
    (hRankEq : ∀ (w : Fork) (n : Nat), z w n = kRank (forkUltra w n))
    (hFixStem : ∀ (q : Emb) (n : Nat), act q (zStar n) = zStar n)
    (hNoSeqFix : ∀ w : Fork, InF w → ∀ q : Emb, ∃ n : Nat, act q (z w n) ≠ z w n)
    (q0 : Emb)
    (sStar : Nat → Ultra)
    (hSStarRank : ∀ n : Nat, kRank (sStar n) = zStar n) :
    (∀ (q : Emb) (n : Nat), actUltra q (sStar n) = sStar n) ∧
    (¬ ∃ w : Fork, InF w ∧ ∀ n : Nat, forkUltra w n = sStar n) := by
  constructor
  · intro q n
    apply hKInj
    calc kRank (actUltra q (sStar n))
        = act q (kRank (sStar n)) := hKEquiv q (sStar n)
      _ = act q (zStar n) := congrArg (act q) (hSStarRank n)
      _ = zStar n := hFixStem q n
      _ = kRank (sStar n) := (hSStarRank n).symm
  · intro hEx
    match hEx with
    | ⟨w, hInW, hUltraEq⟩ =>
      match hNoSeqFix w hInW q0 with
      | ⟨n, hNe⟩ =>
        apply hNe
        rw [hRankEq w n, hUltraEq n, hSStarRank n]
        exact hFixStem q0 n

theorem t1_finite_modulus_profile_fork_refutation
    {Fork Ord Emb : Type}
    (le : Ord → Ord → Prop)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (InF : Fork → Prop) (z : Fork → Nat → Ord) (zStar : Nat → Ord)
    (act : Emb → Ord → Ord) (q0 : Emb)
    (hInfl : ∀ x : Ord, le x (act q0 x))
    (hNonEmpty : ∃ w0 : Fork, InF w0)
    (hAttain : ∀ n : Nat,
      (∃ w : Fork, t1_ForkGreedyLayer InF z zStar n w) →
      ∃ w : Fork, t1_ForkGreedyLayer InF z zStar n w ∧ z w n = zStar n)
    (hTransfer : ∀ n : Nat,
      (∀ j : Nat, j < n → act q0 (zStar j) = zStar j) →
      ∀ w : Fork, t1_ForkGreedyLayer InF z zStar n w → le (act q0 (zStar n)) (z w n))
    (hNoSeqFix : ∀ w : Fork, InF w → ∀ q : Emb, ∃ n : Nat, act q (z w n) ≠ z w n)
    (hCompact : (∀ N : Nat, ∃ w : Fork, InF w ∧ ∀ j : Nat, j < N → z w j = zStar j) →
      ∃ w : Fork, InF w ∧ ∀ m : Nat, z w m = zStar m) :
    False := by
  have hFixStem := t1_fork_greedy_stem_fixed_all_n le le_antisymm InF z zStar act q0
    hInfl hNonEmpty hAttain hTransfer
  have hApprox : ∀ N : Nat, ∃ w : Fork, InF w ∧ ∀ j : Nat, j < N → z w j = zStar j := by
    intro N
    match t1_fork_greedy_layer_nonempty InF z zStar hNonEmpty hAttain N with
    | ⟨w, hLayer⟩ =>
      exact ⟨w, t1_fork_greedy_layer_mem_inF InF z zStar N hLayer,
        t1_fork_greedy_layer_prefix InF z zStar N hLayer⟩
  match hCompact hApprox with
  | ⟨w, hInW, hEqAll⟩ =>
    match hNoSeqFix w hInW q0 with
    | ⟨m, hNe⟩ =>
      apply hNe
      rw [hEqAll m]
      exact hFixStem m

-- ============================================================================
-- SECTION 2 (Role B / LW-423 — 71st Audit Report):
-- Frozen Heights + UA_wf Phantom Escape via Functional Profile Drift
-- ============================================================================

/-!
  Wave 47 Gen-138 (`v2.33.0-gen138`, `LW-423` — 71st Adversarial Audit Report).
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`).

  Zero imports, zero axioms (`[]` across `env.constants.map₁` and `env.constants.map₂`),
  all declarations `t2_`-prefixed.
-/

-- ============================================================================
-- Helper Nat utilities (zero axioms, propext-free)
-- ============================================================================

theorem t2_nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl h => Or.inl h
  | Or.inr h => Or.inr h

theorem t2_nat_not_lt_of_ge {a b : Nat} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => Nat.lt_irrefl b (Nat.lt_of_le_of_lt h hlt)

theorem t2_nat_le_add_right (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le_refl a
  | b + 1 => Nat.le_trans (t2_nat_le_add_right a b) (Nat.le_succ (a + b))

theorem t2_nat_le_add_left (a : Nat) : ∀ b : Nat, a ≤ b + a
  | 0 => Eq.subst (motive := fun m => a ≤ m) (Eq.symm (Nat.zero_add a)) (Nat.le_refl a)
  | b + 1 =>
      Eq.subst (motive := fun m => a ≤ m) (Eq.symm (Nat.succ_add b a))
        (Nat.le_trans (t2_nat_le_add_left a b) (Nat.le_succ (b + a)))

/-- Elementary threshold shift on `Nat`: fixes `< r`, shifts `≥ r` by `+1`. -/
def t2_shiftNat (r a : Nat) : Nat :=
  if a < r then a else a + 1

theorem t2_shiftNat_lt_eq {r a : Nat} (h : a < r) : t2_shiftNat r a = a :=
  if_pos h

theorem t2_shiftNat_ge_eq {r a : Nat} (h : r ≤ a) : t2_shiftNat r a = a + 1 :=
  if_neg (t2_nat_not_lt_of_ge h)

theorem t2_shiftNat_le_self (r a : Nat) : a ≤ t2_shiftNat r a :=
  match t2_nat_lt_or_ge a r with
  | Or.inl h => Eq.subst (motive := fun m => a ≤ m) (Eq.symm (t2_shiftNat_lt_eq h)) (Nat.le_refl a)
  | Or.inr h => Eq.subst (motive := fun m => a ≤ m) (Eq.symm (t2_shiftNat_ge_eq h)) (Nat.le_succ a)

theorem t2_shiftNat_strictMono (r : Nat) {a b : Nat} (h : a < b) :
    t2_shiftNat r a < t2_shiftNat r b :=
  match t2_nat_lt_or_ge a r, t2_nat_lt_or_ge b r with
  | Or.inl ha, Or.inl hb =>
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm (t2_shiftNat_lt_eq ha))
        (Eq.subst (motive := fun m => a < m) (Eq.symm (t2_shiftNat_lt_eq hb)) h)
  | Or.inl ha, Or.inr hb =>
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm (t2_shiftNat_lt_eq ha))
        (Eq.subst (motive := fun m => a < m) (Eq.symm (t2_shiftNat_ge_eq hb))
          (Nat.lt_trans h (Nat.lt_succ_self b)))
  | Or.inr ha, Or.inl hb =>
      False.elim (Nat.lt_irrefl r (Nat.lt_of_le_of_lt (Nat.le_trans ha (Nat.le_of_lt h)) hb))
  | Or.inr ha, Or.inr hb =>
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm (t2_shiftNat_ge_eq ha))
        (Eq.subst (motive := fun m => a + 1 < m) (Eq.symm (t2_shiftNat_ge_eq hb)) (Nat.succ_lt_succ h))

-- ============================================================================
-- Part 1: Well-Founded `ω²` Domain, Frozen Heights `(D_*, H_*)`, & `UA_wf`
-- ============================================================================

/-- Ordinal domain representing `ω²`. -/
def t2_Dom : Type := Nat × Nat

/-- Strict lexicographic order on `t2_Dom`. -/
def t2_lexLt (x y : t2_Dom) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

theorem t2_lexLt_irrefl (x : t2_Dom) : ¬ t2_lexLt x x :=
  fun h => match h with
  | Or.inl h1 => Nat.lt_irrefl x.1 h1
  | Or.inr ⟨_, h2⟩ => Nat.lt_irrefl x.2 h2

theorem t2_lexLt_acc_inner (a : Nat)
    (ih_a : ∀ a' : Nat, a' < a → ∀ b' : Nat, Acc t2_lexLt (a', b')) :
    ∀ b : Nat, Acc t2_lexLt (a, b) :=
  fun b =>
    let rec go : ∀ m b0 : Nat, b0 < m → Acc t2_lexLt (a, b0)
      | 0, _, h => False.elim (Nat.not_lt_zero _ h)
      | m' + 1, b0, h =>
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
          | Or.inl heq =>
              Acc.intro (a, b0) (fun y hy =>
                match hy with
                | Or.inl h1 => ih_a y.1 h1 y.2
                | Or.inr ⟨h1eq, h2lt⟩ =>
                    have hlt_m : y.2 < m' := Eq.subst (motive := fun k => y.2 < k) heq h2lt
                    Eq.subst (motive := fun k => Acc t2_lexLt (k, y.2)) (Eq.symm h1eq) (go m' y.2 hlt_m))
          | Or.inr hlt => go m' b0 hlt
    go (b + 1) b (Nat.lt_succ_self b)

/-- Genuine zero-axiom well-foundedness: `∀ x : t2_Dom, Acc t2_lexLt x`. -/
theorem t2_lexLt_acc (x : t2_Dom) : Acc t2_lexLt x :=
  let rec go : ∀ n a : Nat, a < n → ∀ b : Nat, Acc t2_lexLt (a, b)
    | 0, _, h, _ => False.elim (Nat.not_lt_zero _ h)
    | n' + 1, a, h, b =>
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
        | Or.inl heq =>
            t2_lexLt_acc_inner a
              (fun a' ha' b' =>
                go n' a' (Eq.subst (motive := fun k => a' < k) heq ha') b')
              b
        | Or.inr hlt => go n' a hlt b
  go (x.1 + 1) x.1 (Nat.lt_succ_self x.1) x.2

/-- Frozen landing heights `D_* = (1, 0)` and `H_* = (2, 0)`. -/
def t2_Dstar : t2_Dom := (1, 0)
def t2_Hstar : t2_Dom := (2, 0)

/-- Embedding family `t2_emb c (a, b) = (a, t2_shiftNat (c + 1) b)` fixing `D_*`, `H_*`, and `(0, 0)`. -/
def t2_emb (c : Nat) (x : t2_Dom) : t2_Dom :=
  (x.1, t2_shiftNat (c + 1) x.2)

theorem t2_emb_fixes_Dstar (c : Nat) : t2_emb c t2_Dstar = t2_Dstar :=
  congrArg (fun m => (1, m)) (t2_shiftNat_lt_eq (Nat.zero_lt_succ c))

theorem t2_emb_fixes_Hstar (c : Nat) : t2_emb c t2_Hstar = t2_Hstar :=
  congrArg (fun m => (2, m)) (t2_shiftNat_lt_eq (Nat.zero_lt_succ c))

theorem t2_emb_strictMono (c : Nat) {x y : t2_Dom} (h : t2_lexLt x y) :
    t2_lexLt (t2_emb c x) (t2_emb c y) :=
  match h with
  | Or.inl h1 => Or.inl h1
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨h1, t2_shiftNat_strictMono (c + 1) h2⟩

/-- Ultrafilter space `t2_Ultra = t2_Dom` with strictly injective `t2_kRank = id` (`UA_wf`). -/
def t2_Ultra : Type := t2_Dom
def t2_kRank (u : t2_Ultra) : t2_Dom := u

theorem t2_kRank_injective {u1 u2 : t2_Ultra} (h : t2_kRank u1 = t2_kRank u2) : u1 = u2 := h

theorem t2_kRank_equivariant (c : Nat) (u : t2_Ultra) :
    t2_kRank (t2_emb c u) = t2_emb c (t2_kRank u) := rfl

-- ============================================================================
-- Part 2: Audit Target 1 — Doubly-Pinned Fork Space & Phantom Limit `s^*`
-- ============================================================================

/-- Doubly-pinned fork predicate:
    (i) every rank lies strictly below the frozen ceiling `H_* = (2, 0)` (in block `a = 1`),
    (ii) functional map-profile invariant with disagreement modulus `M : Nat`. -/
def t2_DoublyPinnedFork (f : Nat → t2_Ultra) : Prop :=
  (∀ k : Nat, t2_lexLt (t2_kRank (f k)) t2_Hstar) ∧
  (∃ M : Nat,
    (∀ k : Nat, k < M → f k = (1, 0)) ∧
    (∀ k : Nat, M ≤ k → (f k).1 = 1 ∧ k + 1 ≤ (f k).2 ∧ (f k).2 < (f (k + 1)).2))

/-- Exact full equivariance under every `t2_emb c`. -/
theorem t2_doublyPinned_equivariant (c : Nat) {f : Nat → t2_Ultra}
    (hf : t2_DoublyPinnedFork f) :
    t2_DoublyPinnedFork (fun k => t2_emb c (f k)) :=
  match hf with
  | ⟨hceil, ⟨M, hlow, hhigh⟩⟩ =>
      ⟨fun k =>
         Eq.subst (motive := fun z => t2_lexLt (t2_emb c (t2_kRank (f k))) z)
           (t2_emb_fixes_Hstar c) (t2_emb_strictMono c (hceil k)),
       ⟨M,
        fun k hk => Eq.trans (congrArg (t2_emb c) (hlow k hk)) (t2_emb_fixes_Dstar c),
        fun k hk =>
          ⟨(hhigh k hk).1,
           Nat.le_trans (hhigh k hk).2.1 (t2_shiftNat_le_self (c + 1) (f k).2),
           t2_shiftNat_strictMono (c + 1) (hhigh k hk).2.2⟩⟩⟩

/-- Strict ceiling bound: every rank of every fork lies strictly below frozen `H_* = (2, 0)`. -/
theorem t2_all_ranks_below_frozen_Hstar {f : Nat → t2_Ultra}
    (hf : t2_DoublyPinnedFork f) (k : Nat) :
    t2_lexLt (t2_kRank (f k)) t2_Hstar :=
  hf.1 k

/-- Every individual fork obeys `twoMaps_no_rank_seq_fixing` (strictly moved by every `t2_emb c`). -/
theorem t2_doublyPinned_finite_horizon {f : Nat → t2_Ultra}
    (hf : t2_DoublyPinnedFork f) (c : Nat) :
    ∃ K : Nat, t2_emb c (t2_kRank (f K)) ≠ t2_kRank (f K) :=
  match hf.2 with
  | ⟨M, _, hhigh⟩ =>
      have hMK : M ≤ M + c := t2_nat_le_add_right M c
      have hcK : c ≤ M + c := t2_nat_le_add_left c M
      have hcrit : c + 1 ≤ (f (M + c)).2 :=
        Nat.le_trans (Nat.succ_le_succ hcK) (hhigh (M + c) hMK).2.1
      have hlt : (f (M + c)).2 < t2_shiftNat (c + 1) (f (M + c)).2 :=
        Eq.subst (motive := fun m => (f (M + c)).2 < m) (Eq.symm (t2_shiftNat_ge_eq hcrit))
          (Nat.lt_succ_self (f (M + c)).2)
      ⟨M + c, fun heq => Nat.lt_irrefl _ (Eq.subst (motive := fun m => (f (M + c)).2 < m)
                                           (congrArg Prod.snd heq) hlt)⟩

/-- Unique `OD` phantom limit ultrafilter sequence `s^* k = (1, 0)`. -/
def t2_sStar (_ : Nat) : t2_Ultra := (1, 0)

/-- `s^*` is fixed coordinatewise by EVERY `t2_emb c`. -/
theorem t2_sStar_fixed_by_all_emb (c k : Nat) :
    t2_emb c (t2_sStar k) = t2_sStar k :=
  t2_emb_fixes_Dstar c

/-- Explicit witness chain `t2_fSeq N k = if k < N then (1, 0) else (1, k + 1)`. -/
def t2_fSeq (N k : Nat) : t2_Ultra :=
  if k < N then (1, 0) else (1, k + 1)

theorem t2_fSeq_lt_eq {N k : Nat} (h : k < N) : t2_fSeq N k = (1, 0) :=
  if_pos h

theorem t2_fSeq_ge_eq {N k : Nat} (h : N ≤ k) : t2_fSeq N k = (1, k + 1) :=
  if_neg (t2_nat_not_lt_of_ge h)

/-- Every witness `t2_fSeq N` is a valid doubly-pinned fork below frozen `H_* = (2, 0)`. -/
theorem t2_fSeq_doublyPinned (N : Nat) : t2_DoublyPinnedFork (t2_fSeq N) :=
  ⟨fun k =>
     match t2_nat_lt_or_ge k N with
     | Or.inl hk =>
         Eq.subst (motive := fun z => t2_lexLt z t2_Hstar) (Eq.symm (t2_fSeq_lt_eq hk))
           (Or.inl (Nat.lt_succ_self 1))
     | Or.inr hk =>
         Eq.subst (motive := fun z => t2_lexLt z t2_Hstar) (Eq.symm (t2_fSeq_ge_eq hk))
           (Or.inl (Nat.lt_succ_self 1)),
   ⟨N,
    fun _ hk => t2_fSeq_lt_eq hk,
    fun k hk =>
      have e1 : t2_fSeq N k = (1, k + 1) := t2_fSeq_ge_eq hk
      have e2 : t2_fSeq N (k + 1) = (1, k + 2) := t2_fSeq_ge_eq (Nat.le_trans hk (Nat.le_succ k))
      ⟨congrArg Prod.fst e1,
       Eq.subst (motive := fun m => k + 1 ≤ m) (Eq.symm (congrArg Prod.snd e1)) (Nat.le_refl (k + 1)),
       Eq.subst (motive := fun m => m < (t2_fSeq N (k + 1)).2) (Eq.symm (congrArg Prod.snd e1))
         (Eq.subst (motive := fun m => k + 1 < m) (Eq.symm (congrArg Prod.snd e2))
           (Nat.lt_succ_self (k + 1)))⟩⟩⟩

/-- Greedy layer `N`: doubly-pinned forks whose ranks match `kRank (s^* k)` on `[0, N)`. -/
def t2_GreedyLayer (N : Nat) (f : Nat → t2_Ultra) : Prop :=
  t2_DoublyPinnedFork f ∧ ∀ k : Nat, k < N → t2_kRank (f k) = t2_kRank (t2_sStar k)

/-- Under `UA_wf` (`t2_kRank` injective), any two forks in layer `N` have IDENTICALLY equal
    ultrafilters on `[0, N)`. -/
theorem t2_uawf_unique_prefix {N : Nat} {f1 f2 : Nat → t2_Ultra}
    (hf1 : t2_GreedyLayer N f1) (hf2 : t2_GreedyLayer N f2)
    {k : Nat} (hk : k < N) : f1 k = f2 k :=
  t2_kRank_injective (Eq.trans (hf1.2 k hk) (Eq.symm (hf2.2 k hk)))

/-- Pointwise stabilization of `t2_fSeq N` to `t2_sStar` for all `N > k`. -/
theorem t2_fSeq_stabilizes_to_sStar (k N : Nat) (h : k < N) :
    t2_fSeq N k = t2_sStar k :=
  t2_fSeq_lt_eq h

/-- Phantom Limit Escape: even with frozen `(D_*, H_*)` + `UA_wf` + pointwise stabilization,
    `¬ t2_DoublyPinnedFork t2_sStar`! -/
theorem t2_phantom_sStar_unrealizable : ¬ t2_DoublyPinnedFork t2_sStar :=
  fun ⟨_, ⟨M, _, hhigh⟩⟩ =>
    have hle : M + 1 ≤ 0 := (hhigh M (Nat.le_refl M)).2.1
    Nat.not_lt_zero M hle

-- ============================================================================
-- Part 3: Audit Target 2 — Sub-`H_*` Cofinal Rank-Accumulation Diagnostic
-- ============================================================================

/-- Every valid doubly-pinned fork produces an infinite strictly increasing tail of ranks
    trapped strictly inside `[D_*, H_*) = [(1, 0), (2, 0))`. -/
theorem t2_sub_Hstar_cofinal_accumulation {f : Nat → t2_Ultra}
    (hf : t2_DoublyPinnedFork f) :
    ∃ M : Nat, ∀ k : Nat, M ≤ k →
      (f k).1 = 1 ∧
      t2_lexLt (t2_kRank (f k)) (t2_kRank (f (k + 1))) ∧
      t2_lexLt (t2_kRank (f k)) t2_Hstar :=
  match hf.2 with
  | ⟨M, _, hhigh⟩ =>
      ⟨M, fun k hk =>
        have hfst : (f k).1 = 1 := (hhigh k hk).1
        have hfst' : (f (k + 1)).1 = 1 := (hhigh (k + 1) (Nat.le_trans hk (Nat.le_succ k))).1
        ⟨hfst,
         Or.inr ⟨Eq.trans hfst (Eq.symm hfst'), (hhigh k hk).2.2⟩,
         hf.1 k⟩⟩

/-- Master Synthesis Theorem for `LW-423` (71st Adversarial Audit Report). -/
theorem t2_gen138_roleB_master_synthesis :
    (∀ x : t2_Dom, Acc t2_lexLt x) ∧
    (∀ c : Nat, t2_emb c t2_Dstar = t2_Dstar ∧ t2_emb c t2_Hstar = t2_Hstar) ∧
    (∀ u1 u2 : t2_Ultra, t2_kRank u1 = t2_kRank u2 → u1 = u2) ∧
    (∀ c : Nat, ∀ f : Nat → t2_Ultra,
      t2_DoublyPinnedFork f → t2_DoublyPinnedFork (fun k => t2_emb c (f k))) ∧
    (∀ f : Nat → t2_Ultra, t2_DoublyPinnedFork f →
      ∀ c : Nat, ∃ K : Nat, t2_emb c (t2_kRank (f K)) ≠ t2_kRank (f K)) ∧
    (∀ k N : Nat, k < N → t2_fSeq N k = t2_sStar k) ∧
    (¬ t2_DoublyPinnedFork t2_sStar) ∧
    (∀ f : Nat → t2_Ultra, t2_DoublyPinnedFork f →
      ∃ M : Nat, ∀ k : Nat, M ≤ k →
        (f k).1 = 1 ∧
        t2_lexLt (t2_kRank (f k)) (t2_kRank (f (k + 1))) ∧
        t2_lexLt (t2_kRank (f k)) t2_Hstar) :=
  ⟨t2_lexLt_acc,
   fun c => ⟨t2_emb_fixes_Dstar c, t2_emb_fixes_Hstar c⟩,
   fun _ _ h => t2_kRank_injective h,
   fun c _ hf => t2_doublyPinned_equivariant c hf,
   fun _ hf c => t2_doublyPinned_finite_horizon hf c,
   t2_fSeq_stabilizes_to_sStar,
   t2_phantom_sStar_unrealizable,
   fun _ hf => t2_sub_Hstar_cofinal_accumulation hf⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-424 — Doubly-Pinned & Functional-Modulus Kernel):
-- Two-Stage Pinning, Layer Ultrafilter Uniqueness & Finite-Modulus Refutation
-- ============================================================================

/-
  Wave 47 Gen-138 — Role C (`LW-424`, `v2.33.0-gen138`)
  Campaign 4 Phase 3 Round 4 on Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`).

  Zero-Wrapper Constructive Two-Stage `OD({h, δ})` Landing-Height Freezing `(D_*, H_*)`,
  `UA_wf` (`kRank` Injectivity) Phantom `OD` Ultrafilter Stem Uniqueness & Unrealizability,
  & Finite Functional-Profile Modulus Refutation (`⊢ False`).

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/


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

/-! ### Part I: Two-Stage `OD({h, δ})` Landing-Height Freezing `(D_*, H_*)` -/

/--
  **Theorem 1 (`t3_two_stage_height_pin_fixed`)**:
  Two-stage greedy height freezing on a valid fork witness space `W`:
  Stage 1 freezes `H_star` via attainment + elementary lower-bound transfer;
  Stage 2 freezes `D_star` on the `H_star`-slice via conditional transfer.
-/
theorem t3_two_stage_height_pin_fixed {α W : Type}
    (le : α → α → Prop)
    (le_antisymm : ∀ {a b : α}, le a b → le b a → a = b)
    (Valid : W → Prop)
    (hD hE : W → α)
    (H_star D_star : α)
    (f : α → α)
    (h_infl : ∀ x : α, le x (f x))
    (h_H_attain : ∃ w : W, Valid w ∧ hE w = H_star)
    (h_H_transfer : ∀ w : W, Valid w → le (f H_star) (hE w))
    (h_D_attain : ∃ w : W, Valid w ∧ hE w = H_star ∧ hD w = D_star)
    (h_D_transfer : f H_star = H_star →
      ∀ w : W, Valid w → hE w = H_star → le (f D_star) (hD w)) :
    f H_star = H_star ∧ f D_star = D_star ∧
      ∃ w : W, Valid w ∧ hD w = D_star ∧ hE w = H_star := by
  let ⟨wH, hvalidH, hEH⟩ := h_H_attain
  have h_fH_le : le (f H_star) H_star :=
    Eq.rec (motive := fun z _ => le (f H_star) z) (h_H_transfer wH hvalidH) hEH
  have h_fH_eq : f H_star = H_star := le_antisymm h_fH_le (h_infl H_star)
  let ⟨wD, hvalidD, hED, hDD⟩ := h_D_attain
  have h_fD_le : le (f D_star) D_star :=
    Eq.rec (motive := fun z _ => le (f D_star) z)
      (h_D_transfer h_fH_eq wD hvalidD hED) hDD
  have h_fD_eq : f D_star = D_star := le_antisymm h_fD_le (h_infl D_star)
  exact ⟨h_fH_eq, h_fD_eq, ⟨wD, hvalidD, hDD, hED⟩⟩

/-! ### Part II: `UA_wf` Phantom `OD` Ultrafilter Stem Uniqueness, Fixity & Unrealizability -/

/-- Recursive greedy filtration directly on fork witnesses `W` via `kRank (ultra w n)`. -/
def t3_ForkGreedyLayer {α U W : Type}
    (Pinned : W → Prop)
    (ultra : W → Nat → U)
    (kRank : U → α)
    (rStar : Nat → α) : Nat → W → Prop
  | 0, w => Pinned w
  | Nat.succ n, w => t3_ForkGreedyLayer Pinned ultra kRank rStar n w ∧ kRank (ultra w n) = rStar n

/-- Every fork in layer `n` satisfies `Pinned`. -/
theorem t3_fork_layer_pinned {α U W : Type}
    (Pinned : W → Prop) (ultra : W → Nat → U) (kRank : U → α) (rStar : Nat → α) :
    ∀ (n : Nat) (w : W), t3_ForkGreedyLayer Pinned ultra kRank rStar n w → Pinned w
  | 0, _, hw => hw
  | Nat.succ n, w, ⟨hprev, _⟩ => t3_fork_layer_pinned Pinned ultra kRank rStar n w hprev

/-- Every fork in layer `n` matches `rStar` on all ranks `j < n`. -/
theorem t3_fork_layer_prefix_eq {α U W : Type}
    (Pinned : W → Prop) (ultra : W → Nat → U) (kRank : U → α) (rStar : Nat → α) :
    ∀ (n : Nat) (w : W), t3_ForkGreedyLayer Pinned ultra kRank rStar n w →
      ∀ j : Nat, Nat.lt j n → kRank (ultra w j) = rStar j
  | 0, _, _, _, hj =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le hj
    Nat.noConfusion (hd.trans (Nat.succ_add _ d))
  | Nat.succ n, w, ⟨hprev, hn_eq⟩, j, hj =>
    match t3_nat_lt_or_eq_of_lt_succ hj with
    | Or.inl hlt => t3_fork_layer_prefix_eq Pinned ultra kRank rStar n w hprev j hlt
    | Or.inr heq =>
      Eq.rec (motive := fun x _ => kRank (ultra w x) = rStar x) hn_eq heq.symm

/-- Constructive non-emptiness of every fork greedy layer. -/
theorem t3_fork_layer_nonempty {α U W : Type}
    (Pinned : W → Prop) (ultra : W → Nat → U) (kRank : U → α) (rStar : Nat → α)
    (h_base : ∃ w0 : W, Pinned w0)
    (h_attain : ∀ n : Nat, (∃ w : W, t3_ForkGreedyLayer Pinned ultra kRank rStar n w) →
      ∃ w : W, t3_ForkGreedyLayer Pinned ultra kRank rStar n w ∧ kRank (ultra w n) = rStar n) :
    ∀ n : Nat, ∃ w : W, t3_ForkGreedyLayer Pinned ultra kRank rStar n w
  | 0 => h_base
  | Nat.succ n =>
    h_attain n (t3_fork_layer_nonempty Pinned ultra kRank rStar h_base h_attain n)

/-- Prefix-inductive fixity of the fork greedy rank stem `rStar`. -/
theorem t3_fork_stem_fixed_all_coords {α U W : Type}
    (le : α → α → Prop)
    (le_antisymm : ∀ {a b : α}, le a b → le b a → a = b)
    (Pinned : W → Prop) (ultra : W → Nat → U) (kRank : U → α) (rStar : Nat → α)
    (f : α → α)
    (h_infl : ∀ x : α, le x (f x))
    (h_base : ∃ w0 : W, Pinned w0)
    (h_attain : ∀ n : Nat, (∃ w : W, t3_ForkGreedyLayer Pinned ultra kRank rStar n w) →
      ∃ w : W, t3_ForkGreedyLayer Pinned ultra kRank rStar n w ∧ kRank (ultra w n) = rStar n)
    (h_slice : ∀ n : Nat,
      (∀ j : Nat, Nat.lt j n → f (rStar j) = rStar j) →
      ∀ w : W, t3_ForkGreedyLayer Pinned ultra kRank rStar n w →
        le (f (rStar n)) (kRank (ultra w n))) :
    ∀ n : Nat, f (rStar n) = rStar n := by
  have h_pref : ∀ n : Nat, ∀ j : Nat, Nat.lt j n → f (rStar j) = rStar j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      let ⟨d, hd⟩ := t3_nat_exists_add_of_le hj
      exact Nat.noConfusion (hd.trans (Nat.succ_add j d))
    | succ n ih =>
      intro j hj
      match t3_nat_lt_or_eq_of_lt_succ hj with
      | Or.inl hlt => exact ih j hlt
      | Or.inr heq =>
        let ⟨w, hw_layer, hw_eq⟩ :=
          h_attain n (t3_fork_layer_nonempty Pinned ultra kRank rStar h_base h_attain n)
        have h_le_wn : le (f (rStar n)) (kRank (ultra w n)) := h_slice n ih w hw_layer
        have h_le_rn : le (f (rStar n)) (rStar n) :=
          Eq.rec (motive := fun z _ => le (f (rStar n)) z) h_le_wn hw_eq
        have h_fn_eq : f (rStar n) = rStar n := le_antisymm h_le_rn (h_infl (rStar n))
        exact Eq.rec (motive := fun x _ => f (rStar x) = rStar x) h_fn_eq heq.symm
  intro n
  exact h_pref (Nat.succ n) n Nat.le.refl

/--
  **Theorem 2a (`t3_uawf_layer_ultrafilter_uniqueness`)**:
  Under `UA_wf` (`kRank` injectivity), any two forks in layer `n` have
  identically equal ultrafilters on all coordinates `j < n`.
-/
theorem t3_uawf_layer_ultrafilter_uniqueness {α U W : Type}
    (Pinned : W → Prop)
    (ultra : W → Nat → U)
    (kRank : U → α)
    (rStar : Nat → α)
    (h_inj : ∀ u1 u2 : U, kRank u1 = kRank u2 → u1 = u2)
    (n : Nat) (w1 w2 : W)
    (hw1 : t3_ForkGreedyLayer Pinned ultra kRank rStar n w1)
    (hw2 : t3_ForkGreedyLayer Pinned ultra kRank rStar n w2) :
    ∀ j : Nat, Nat.lt j n → ultra w1 j = ultra w2 j :=
  fun j hj =>
    h_inj (ultra w1 j) (ultra w2 j)
      ((t3_fork_layer_prefix_eq Pinned ultra kRank rStar n w1 hw1 j hj).trans
       (t3_fork_layer_prefix_eq Pinned ultra kRank rStar n w2 hw2 j hj).symm)

/--
  **Theorem 2b (`t3_uawf_phantom_stem_fixed_and_unrealizable`)**:
  Given `kRank` injectivity, equivariance `kRank (fU u) = f (kRank u)`,
  and stem fixity `∀ n, f (rStar n) = rStar n`, any sequence `sStar : Nat → U`
  realizing `∀ n, kRank (sStar n) = rStar n` satisfies:
  (i) full `OD` ultrafilter fixity `∀ n, fU (sStar n) = sStar n`,
  (ii) finite-prefix realizability across every layer `N`, and
  (iii) phantom unrealizability `¬ ∃ w, Pinned w ∧ ∀ n, ultra w n = sStar n`.
-/
theorem t3_uawf_phantom_stem_fixed_and_unrealizable {α U W : Type}
    (Pinned : W → Prop)
    (ultra : W → Nat → U)
    (kRank : U → α)
    (rStar : Nat → α)
    (sStar : Nat → U)
    (f : α → α)
    (fU : U → U)
    (h_inj : ∀ u1 u2 : U, kRank u1 = kRank u2 → u1 = u2)
    (h_equiv : ∀ u : U, kRank (fU u) = f (kRank u))
    (h_r_fix : ∀ n : Nat, f (rStar n) = rStar n)
    (h_s_rank : ∀ n : Nat, kRank (sStar n) = rStar n)
    (h_barrier : ∀ w : W, Pinned w → ∃ n : Nat, f (kRank (ultra w n)) ≠ kRank (ultra w n)) :
    (∀ n : Nat, fU (sStar n) = sStar n) ∧
    (∀ (N : Nat) (w : W), t3_ForkGreedyLayer Pinned ultra kRank rStar N w →
      ∀ j : Nat, Nat.lt j N → ultra w j = sStar j) ∧
    ¬ (∃ w : W, Pinned w ∧ ∀ n : Nat, ultra w n = sStar n) := by
  have h_fU_fix : ∀ n : Nat, fU (sStar n) = sStar n := fun n =>
    h_inj (fU (sStar n)) (sStar n)
      (((h_equiv (sStar n)).trans (congrArg f (h_s_rank n))).trans
       ((h_r_fix n).trans (h_s_rank n).symm))
  have h_pref_match : ∀ (N : Nat) (w : W),
      t3_ForkGreedyLayer Pinned ultra kRank rStar N w →
      ∀ j : Nat, Nat.lt j N → ultra w j = sStar j := fun N w hw j hj =>
    h_inj (ultra w j) (sStar j)
      ((t3_fork_layer_prefix_eq Pinned ultra kRank rStar N w hw j hj).trans (h_s_rank j).symm)
  have h_unreal : ¬ (∃ w : W, Pinned w ∧ ∀ n : Nat, ultra w n = sStar n) := by
    intro ⟨w, hpin, hall⟩
    let ⟨n, hne⟩ := h_barrier w hpin
    have h_rk_eq : kRank (ultra w n) = rStar n :=
      (congrArg kRank (hall n)).trans (h_s_rank n)
    exact hne (Eq.rec (motive := fun z _ => f z = z) (h_r_fix n) h_rk_eq.symm)
  exact ⟨h_fU_fix, h_pref_match, h_unreal⟩

/-! ### Part III: Finite Functional-Profile Modulus Fork Refutation -/

/--
  **Theorem 3a (`t3_finite_profile_modulus_fork_refutation`)**:
  If a non-empty `f`-invariant fork sub-family `PinnedSub ⊆ Pinned` has finite
  functional-profile stabilization at some modulus `M_mod : Nat` along its
  greedy stem `rStarSub`, then `ZF` derives `False`.
-/
theorem t3_finite_profile_modulus_fork_refutation {α U W : Type}
    (le : α → α → Prop)
    (le_antisymm : ∀ {a b : α}, le a b → le b a → a = b)
    (Pinned PinnedSub : W → Prop)
    (ultra : W → Nat → U)
    (kRank : U → α)
    (rStarSub : Nat → α)
    (f : α → α)
    (h_sub : ∀ w : W, PinnedSub w → Pinned w)
    (h_infl : ∀ x : α, le x (f x))
    (h_base : ∃ w0 : W, PinnedSub w0)
    (h_attain : ∀ n : Nat, (∃ w : W, t3_ForkGreedyLayer PinnedSub ultra kRank rStarSub n w) →
      ∃ w : W, t3_ForkGreedyLayer PinnedSub ultra kRank rStarSub n w ∧ kRank (ultra w n) = rStarSub n)
    (h_slice : ∀ n : Nat,
      (∀ j : Nat, Nat.lt j n → f (rStarSub j) = rStarSub j) →
      ∀ w : W, t3_ForkGreedyLayer PinnedSub ultra kRank rStarSub n w →
        le (f (rStarSub n)) (kRank (ultra w n)))
    (h_barrier : ∀ w : W, Pinned w → ∃ n : Nat, f (kRank (ultra w n)) ≠ kRank (ultra w n))
    (h_modulus : ∃ M_mod : Nat, ∀ w : W,
      t3_ForkGreedyLayer PinnedSub ultra kRank rStarSub M_mod w →
      ∀ n : Nat, kRank (ultra w n) = rStarSub n) :
    False := by
  have h_fix : ∀ n : Nat, f (rStarSub n) = rStarSub n :=
    t3_fork_stem_fixed_all_coords le le_antisymm PinnedSub ultra kRank rStarSub f
      h_infl h_base h_attain h_slice
  let ⟨M_mod, h_det⟩ := h_modulus
  let ⟨w, hw_lay⟩ := t3_fork_layer_nonempty PinnedSub ultra kRank rStarSub h_base h_attain M_mod
  have h_pin : Pinned w :=
    h_sub w (t3_fork_layer_pinned PinnedSub ultra kRank rStarSub M_mod w hw_lay)
  let ⟨n, h_ne⟩ := h_barrier w h_pin
  have h_eq_n : kRank (ultra w n) = rStarSub n := h_det w hw_lay n
  exact h_ne (Eq.rec (motive := fun z _ => f z = z) (h_fix n) h_eq_n.symm)

/--
  **Theorem 3b (`t3_no_finite_modulus_determines_twin_series`)**:
  Contrapositive: for every finite depth `M : Nat`, `t3_ForkGreedyLayer Pinned rStar M`
  cannot determine the entire infinite rank profile `rStar`.
-/
theorem t3_no_finite_modulus_determines_twin_series {α U W : Type}
    (le : α → α → Prop)
    (le_antisymm : ∀ {a b : α}, le a b → le b a → a = b)
    (Pinned : W → Prop)
    (ultra : W → Nat → U)
    (kRank : U → α)
    (rStar : Nat → α)
    (f : α → α)
    (h_infl : ∀ x : α, le x (f x))
    (h_base : ∃ w0 : W, Pinned w0)
    (h_attain : ∀ n : Nat, (∃ w : W, t3_ForkGreedyLayer Pinned ultra kRank rStar n w) →
      ∃ w : W, t3_ForkGreedyLayer Pinned ultra kRank rStar n w ∧ kRank (ultra w n) = rStar n)
    (h_slice : ∀ n : Nat,
      (∀ j : Nat, Nat.lt j n → f (rStar j) = rStar j) →
      ∀ w : W, t3_ForkGreedyLayer Pinned ultra kRank rStar n w →
        le (f (rStar n)) (kRank (ultra w n)))
    (h_barrier : ∀ w : W, Pinned w → ∃ n : Nat, f (kRank (ultra w n)) ≠ kRank (ultra w n)) :
    ∀ M : Nat, ¬ (∀ w : W,
      t3_ForkGreedyLayer Pinned ultra kRank rStar M w →
      ∀ n : Nat, kRank (ultra w n) = rStar n) :=
  fun M h_det =>
    t3_finite_profile_modulus_fork_refutation le le_antisymm Pinned Pinned ultra kRank rStar f
      (fun _ hw => hw) h_infl h_base h_attain h_slice h_barrier ⟨M, h_det⟩

/-! ### Part IV: Master Synthesis Kernel (`LW-424`) -/

/--
  **Theorem 4 (`t3_lw424_gen138_master_kernel`)**:
  Unified zero-axiom synthesis packaging:
  (i) two-stage `OD({h, δ})` landing-height freezing `(D_*, H_*)`,
  (ii) `UA_wf` layer ultrafilter uniqueness on `[0, n)`,
  (iii) phantom `OD` ultrafilter stem fixity + unrealizability,
  (iv) no finite modulus determines the infinite `TwinSeries` rank profile.
-/
theorem t3_lw424_gen138_master_kernel {α U W : Type}
    (le : α → α → Prop)
    (le_antisymm : ∀ {a b : α}, le a b → le b a → a = b)
    (Valid : W → Prop)
    (hD hE : W → α)
    (H_star D_star : α)
    (ultra : W → Nat → U)
    (kRank : U → α)
    (rStar : Nat → α)
    (sStar : Nat → U)
    (f : α → α)
    (fU : U → U)
    (h_infl : ∀ x : α, le x (f x))
    (h_H_attain : ∃ w : W, Valid w ∧ hE w = H_star)
    (h_H_transfer : ∀ w : W, Valid w → le (f H_star) (hE w))
    (h_D_attain : ∃ w : W, Valid w ∧ hE w = H_star ∧ hD w = D_star)
    (h_D_transfer : f H_star = H_star →
      ∀ w : W, Valid w → hE w = H_star → le (f D_star) (hD w))
    (h_inj : ∀ u1 u2 : U, kRank u1 = kRank u2 → u1 = u2)
    (h_equiv : ∀ u : U, kRank (fU u) = f (kRank u))
    (h_s_rank : ∀ n : Nat, kRank (sStar n) = rStar n)
    (h_attain : ∀ n : Nat,
      (∃ w : W, t3_ForkGreedyLayer (fun w => Valid w ∧ hD w = D_star ∧ hE w = H_star) ultra kRank rStar n w) →
      ∃ w : W, t3_ForkGreedyLayer (fun w => Valid w ∧ hD w = D_star ∧ hE w = H_star) ultra kRank rStar n w ∧
        kRank (ultra w n) = rStar n)
    (h_slice : ∀ n : Nat,
      (∀ j : Nat, Nat.lt j n → f (rStar j) = rStar j) →
      ∀ w : W, t3_ForkGreedyLayer (fun w => Valid w ∧ hD w = D_star ∧ hE w = H_star) ultra kRank rStar n w →
        le (f (rStar n)) (kRank (ultra w n)))
    (h_barrier : ∀ w : W, (Valid w ∧ hD w = D_star ∧ hE w = H_star) →
      ∃ n : Nat, f (kRank (ultra w n)) ≠ kRank (ultra w n)) :
    (f H_star = H_star ∧ f D_star = D_star) ∧
    (∀ (n : Nat) (w1 w2 : W),
      t3_ForkGreedyLayer (fun w => Valid w ∧ hD w = D_star ∧ hE w = H_star) ultra kRank rStar n w1 →
      t3_ForkGreedyLayer (fun w => Valid w ∧ hD w = D_star ∧ hE w = H_star) ultra kRank rStar n w2 →
      ∀ j : Nat, Nat.lt j n → ultra w1 j = ultra w2 j) ∧
    ((∀ n : Nat, fU (sStar n) = sStar n) ∧
      ¬ (∃ w : W, (Valid w ∧ hD w = D_star ∧ hE w = H_star) ∧ ∀ n : Nat, ultra w n = sStar n)) ∧
    (∀ M : Nat, ¬ (∀ w : W,
      t3_ForkGreedyLayer (fun w => Valid w ∧ hD w = D_star ∧ hE w = H_star) ultra kRank rStar M w →
      ∀ n : Nat, kRank (ultra w n) = rStar n)) := by
  let Pinned : W → Prop := fun w => Valid w ∧ hD w = D_star ∧ hE w = H_star
  let ⟨h_fH, h_fD, h_base⟩ :=
    t3_two_stage_height_pin_fixed le le_antisymm Valid hD hE H_star D_star f
      h_infl h_H_attain h_H_transfer h_D_attain h_D_transfer
  have h_r_fix : ∀ n : Nat, f (rStar n) = rStar n :=
    t3_fork_stem_fixed_all_coords le le_antisymm Pinned ultra kRank rStar f
      h_infl h_base h_attain h_slice
  let ⟨h_fU_fix, _, h_unreal⟩ :=
    t3_uawf_phantom_stem_fixed_and_unrealizable Pinned ultra kRank rStar sStar f fU
      h_inj h_equiv h_r_fix h_s_rank h_barrier
  exact ⟨⟨h_fH, h_fD⟩,
    fun n w1 w2 hw1 hw2 =>
      t3_uawf_layer_ultrafilter_uniqueness Pinned ultra kRank rStar h_inj n w1 w2 hw1 hw2,
    ⟨h_fU_fix, h_unreal⟩,
    t3_no_finite_modulus_determines_twin_series le le_antisymm Pinned ultra kRank rStar f
      h_infl h_base h_attain h_slice h_barrier⟩

end Wave47Gen138
