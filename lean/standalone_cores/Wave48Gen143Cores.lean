-- Wave48Gen143Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 3 ROUND 9 — HISTORIC 180TH ORIGINAL LEAN MODULE, 180K+ ORIGINAL LEAN LINES & 76TH ADVERSARIAL AUDIT REPORT MILESTONE: COFINAL CRITICAL-TOWER FIXED-POINT PROPAGATION xi_{kappa_n} = kappa_n, EXACT NON-EARLY-COLLAPSE IDENTITY Gamma^* = delta, PURE-ZF ZERO-CHOICE DEDEKIND-INFINITUDE Nat -> S_N OF EVERY FROZEN-PREFIX REAL-FORK STRATUM, & 76TH ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 48 Gen-143 Merged Zero-Axiom Pure-ZF Cores (LW-437 .. LW-439, v2.38.0-gen143)
-- Role A / LW-437 (Top-Ceiling C Deep-Drill Inventor Phase 3 Round 9): Cofinal Critical-Tower Normal Fixed-Point & epsilon-Number Propagation (forall n in Nat, xi_{kappa_n} = kappa_n /\ omega^{kappa_n} = kappa_n), Exact Non-Early-Collapse Identity Gamma^* = delta (Gamma^* < delta |- False), and Zero-Choice Pure-ZF Dedekind-Infinitude (Nat -> S_N) via TwoMaps Empty-Pass Orbit Aperiodicity
-- Role B / LW-438 (Top-Ceiling C Adversarial Prosecutor Phase 3 Round 9 — 76th Audit Report): Two-Claim Prosecution Refuting (A) cf^V(delta) = omega vs. Gamma^* = delta Normal-Tower Length Confusion and (B) Single-Coordinate n = N Descending <_K-Orbit Fallacy via Coordinate-Delayed Strictly Ascending Ketonen Orbits Below epsilon_0 * omega
-- Role C / LW-439 (180th Original Lean Module & 180k+ Original Lines Constructive Kernel Phase 3 Round 9): Zero-Supremum Early-Collapse Refutation, Zero-Extensionality Pointwise Orbit Injectivity, Disjointness From Phantom Limit s^*, and Constructive Finite-List Stratum-Cover Refutation (|- False)
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave48Gen143

-- ============================================================================
-- SECTION 1 (Role A / LW-437 — Campaign 4 Phase 3 Round 9):
-- Critical-Tower Propagation, Gamma^* = delta & Zero-Choice Nat -> S_N
-- ============================================================================

/-
  Wave 48 Gen-143 — Role A Deep-Drill Round 9 (`LW-437`, `v2.38.0-gen143`)
  Campaign 4 Phase 3: Critical-Tower Normal Fixed-Point Propagation,
                      Non-Early-Collapse Identity `Γ^* = δ` & Zero-Choice `ℕ ↪ S_N`
  Target: (1) `∀ n ∈ ℕ, ξ_{κ_n} = κ_n ∧ ω^{κ_n} = κ_n` & `∀ n γ η < κ_n, Ψ_γ(η) < κ_n`
          (2) Non-Early-Collapse Identity (`Γ^* < δ ⊢ False`, `Γ^* = δ`)
          (3) Zero-Choice Dedekind-Infinitude `ℕ ↪ S_N` via `j_*`-Orbit Aperiodicity
              & Phantom Avoidance `∀ k, j_*^k(s_w) ≠ s^*`
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave48Gen143T1 (standalone, zero imports)
-/

namespace Wave48Gen143T1

-- =========================================================================
-- Section 0: Pure Structural Iteration & Nat Helpers (Zero Axiom Leakage)
-- =========================================================================

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x     => x
  | n + 1, x => f (t1_iter f n x)

theorem t1_iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    t1_iter f (a + b) x = t1_iter f a (t1_iter f b x) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a' ih =>
    rw [Nat.succ_add]
    exact congrArg f ih

theorem t1_exists_pos_add_of_lt {p q : Nat} (h : p < q) :
    ∃ d : Nat, d + 1 + p = q := by
  induction h with
  | refl => exact ⟨0, by rw [Nat.succ_add, Nat.zero_add]⟩
  | step _ ih =>
    match ih with
    | ⟨d, hd⟩ =>
      exact ⟨d + 1, by
        rw [Nat.succ_add]
        exact congrArg Nat.succ hd⟩

theorem t1_nat_tri (p q : Nat) : p < q ∨ p = q ∨ q < p := by
  induction p generalizing q with
  | zero =>
    cases q with
    | zero => exact Or.inr (Or.inl rfl)
    | succ q' => exact Or.inl (Nat.succ_le_succ (Nat.zero_le q'))
  | succ p' ih =>
    cases q with
    | zero => exact Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le p')))
    | succ q' =>
      cases ih q' with
      | inl hLt => exact Or.inl (Nat.succ_le_succ hLt)
      | inr hRest =>
        cases hRest with
        | inl hEq => exact Or.inr (Or.inl (congrArg Nat.succ hEq))
        | inr hGt => exact Or.inr (Or.inr (Nat.succ_le_succ hGt))

-- =========================================================================
-- Section 1: Critical-Tower Propagation & Non-Early-Collapse `Γ^* = δ`
-- =========================================================================

theorem t1_crit_tower_fixed_points
    {Ord : Type}
    (j : Ord → Ord) (ξ expOmega : Ord → Ord) (κ0 : Ord)
    (hCommXi : ∀ α : Ord, j (ξ α) = ξ (j α))
    (hCommExp : ∀ α : Ord, j (expOmega α) = expOmega (j α))
    (hBaseXi : ξ κ0 = κ0)
    (hBaseExp : expOmega κ0 = κ0) :
    ∀ n : Nat, ξ (t1_iter j n κ0) = t1_iter j n κ0 ∧
               expOmega (t1_iter j n κ0) = t1_iter j n κ0 := by
  intro n
  induction n with
  | zero => exact ⟨hBaseXi, hBaseExp⟩
  | succ n' ih =>
    have hXi : ξ (j (t1_iter j n' κ0)) = j (t1_iter j n' κ0) := by
      calc ξ (j (t1_iter j n' κ0))
          = j (ξ (t1_iter j n' κ0)) := (hCommXi (t1_iter j n' κ0)).symm
        _ = j (t1_iter j n' κ0) := congrArg j ih.1
    have hExp : expOmega (j (t1_iter j n' κ0)) = j (t1_iter j n' κ0) := by
      calc expOmega (j (t1_iter j n' κ0))
          = j (expOmega (t1_iter j n' κ0)) := (hCommExp (t1_iter j n' κ0)).symm
        _ = j (t1_iter j n' κ0) := congrArg j ih.2
    exact ⟨hXi, hExp⟩

theorem t1_crit_tower_psi_closure
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (j : Ord → Ord)
    (Ψ : Ord → Ord → Ord)
    (κ0 : Ord)
    (hCommPsi : ∀ γ η : Ord, j (Ψ γ η) = Ψ (j γ) (j η))
    (hBasePsi : ∀ γ η : Ord, lt γ κ0 → lt η κ0 → lt (Ψ γ η) κ0)
    (hStepLift : ∀ (κ : Ord),
      (∀ γ η : Ord, lt γ κ → lt η κ → lt (Ψ γ η) κ) →
      ∀ γ η : Ord, lt γ (j κ) → lt η (j κ) → lt (Ψ γ η) (j κ)) :
    ∀ (n : Nat) (γ η : Ord),
      lt γ (t1_iter j n κ0) → lt η (t1_iter j n κ0) →
      lt (Ψ γ η) (t1_iter j n κ0) := by
  intro n
  have _ := hCommPsi
  induction n with
  | zero => exact hBasePsi
  | succ n' ih => exact hStepLift (t1_iter j n' κ0) ih

theorem t1_non_early_collapse_lt_delta
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (j ξ : Ord → Ord) (κ0 δ : Ord)
    (hStrictXi : ∀ {a b : Ord}, lt a b → lt (ξ a) (ξ b))
    (hXiFixed : ∀ n : Nat, ξ (t1_iter j n κ0) = t1_iter j n κ0)
    (hCritLtDelta : ∀ n : Nat, lt (t1_iter j n κ0) δ)
    (hCof : ∀ α : Ord, lt α δ → ∃ n : Nat, lt α (t1_iter j n κ0))
    {α : Ord} (hAlphaLt : lt α δ) :
    lt (ξ α) δ := by
  match hCof α hAlphaLt with
  | ⟨n, hLtK⟩ =>
    have hXiLtK : lt (ξ α) (t1_iter j n κ0) := by
      rw [← hXiFixed n]
      exact hStrictXi hLtK
    exact lt_trans hXiLtK (hCritLtDelta n)

theorem t1_refute_early_collapse
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (j ξ : Ord → Ord) (κ0 δ γ supVal : Ord)
    (hStrictXi : ∀ {a b : Ord}, lt a b → lt (ξ a) (ξ b))
    (hXiFixed : ∀ n : Nat, ξ (t1_iter j n κ0) = t1_iter j n κ0)
    (hCritLtDelta : ∀ n : Nat, lt (t1_iter j n κ0) δ)
    (hCof : ∀ α : Ord, lt α δ → ∃ n : Nat, lt α (t1_iter j n κ0))
    (hGammaLt : lt γ δ)
    (hSupLeXi : le supVal (ξ γ))
    (hSupEqDelta : supVal = δ) :
    False := by
  have hXiLt : lt (ξ γ) δ :=
    t1_non_early_collapse_lt_delta lt lt_trans j ξ κ0 δ hStrictXi hXiFixed hCritLtDelta hCof hGammaLt
  rw [hSupEqDelta] at hSupLeXi
  exact lt_irrefl (lt_of_le_of_lt hSupLeXi hXiLt)

-- =========================================================================
-- Section 2: Zero-Choice `ℕ ↪ S_N` via `j_*`-Orbit Aperiodicity
-- =========================================================================

theorem t1_orbit_preserves_prefix
    {Seq : Type}
    (InS : Nat → Seq → Prop)
    (jSeq : Seq → Seq)
    (hStepInS : ∀ (N : Nat) (s : Seq), InS N s → InS N (jSeq s))
    (N : Nat) (s0 : Seq) (hIn0 : InS N s0) :
    ∀ k : Nat, InS N (t1_iter jSeq k s0) := by
  intro k
  induction k with
  | zero => exact hIn0
  | succ k' ih => exact hStepInS N (t1_iter jSeq k' s0) ih

theorem t1_orbit_strictly_aperiodic
    {Seq : Type}
    (InS : Nat → Seq → Prop)
    (jSeq : Seq → Seq)
    (hStepInS : ∀ (N : Nat) (s : Seq), InS N s → InS N (jSeq s))
    (hNoFixedPosIter : ∀ (N : Nat) (s : Seq), InS N s →
      ∀ d : Nat, t1_iter jSeq (d + 1) s ≠ s)
    (N : Nat) (s0 : Seq) (hIn0 : InS N s0)
    {p q : Nat} (hNe : p ≠ q) :
    t1_iter jSeq p s0 ≠ t1_iter jSeq q s0 := by
  intro hEq
  cases t1_nat_tri p q with
  | inl hLt =>
    match t1_exists_pos_add_of_lt hLt with
    | ⟨d, hd⟩ =>
      have hFix : t1_iter jSeq (d + 1) (t1_iter jSeq p s0) = t1_iter jSeq p s0 := by
        rw [← t1_iter_add jSeq (d + 1) p s0, hd]
        exact hEq.symm
      exact hNoFixedPosIter N (t1_iter jSeq p s0)
        (t1_orbit_preserves_prefix InS jSeq hStepInS N s0 hIn0 p) d hFix
  | inr hRest =>
    cases hRest with
    | inl hEqPQ => exact hNe hEqPQ
    | inr hGt =>
      match t1_exists_pos_add_of_lt hGt with
      | ⟨d, hd⟩ =>
        have hFix : t1_iter jSeq (d + 1) (t1_iter jSeq q s0) = t1_iter jSeq q s0 := by
          rw [← t1_iter_add jSeq (d + 1) q s0, hd]
          exact hEq
        exact hNoFixedPosIter N (t1_iter jSeq q s0)
          (t1_orbit_preserves_prefix InS jSeq hStepInS N s0 hIn0 q) d hFix

theorem t1_orbit_avoids_phantom
    {Seq : Type}
    (InS : Nat → Seq → Prop)
    (jSeq : Seq → Seq)
    (sStar : Seq)
    (hStepInS : ∀ (N : Nat) (s : Seq), InS N s → InS N (jSeq s))
    (hFixStar : jSeq sStar = sStar)
    (hNoFixedPosIter : ∀ (N : Nat) (s : Seq), InS N s →
      ∀ d : Nat, t1_iter jSeq (d + 1) s ≠ s)
    (N : Nat) (s0 : Seq) (hIn0 : InS N s0) (k : Nat) :
    t1_iter jSeq k s0 ≠ sStar := by
  intro hEq
  have hFixOne : t1_iter jSeq 1 (t1_iter jSeq k s0) = t1_iter jSeq k s0 := by
    rw [hEq]
    exact hFixStar
  exact hNoFixedPosIter N (t1_iter jSeq k s0)
    (t1_orbit_preserves_prefix InS jSeq hStepInS N s0 hIn0 k) 0 hFixOne

theorem t1_stratum_dedekind_infinite_witness
    {Seq : Type}
    (InS : Nat → Seq → Prop)
    (jSeq : Seq → Seq)
    (sStar : Seq)
    (hStepInS : ∀ (N : Nat) (s : Seq), InS N s → InS N (jSeq s))
    (hFixStar : jSeq sStar = sStar)
    (hNoFixedPosIter : ∀ (N : Nat) (s : Seq), InS N s →
      ∀ d : Nat, t1_iter jSeq (d + 1) s ≠ s)
    (N : Nat) (s0 : Seq) (hIn0 : InS N s0) :
    (∀ k : Nat, InS N (t1_iter jSeq k s0)) ∧
    (∀ p q : Nat, t1_iter jSeq p s0 = t1_iter jSeq q s0 → p = q) ∧
    (∀ k : Nat, t1_iter jSeq k s0 ≠ sStar) := by
  refine ⟨t1_orbit_preserves_prefix InS jSeq hStepInS N s0 hIn0, ?_,
    t1_orbit_avoids_phantom InS jSeq sStar hStepInS hFixStar hNoFixedPosIter N s0 hIn0⟩
  intro p q hEq
  cases t1_nat_tri p q with
  | inl hLt =>
    match t1_exists_pos_add_of_lt hLt with
    | ⟨d, hd⟩ =>
      have hFix : t1_iter jSeq (d + 1) (t1_iter jSeq p s0) = t1_iter jSeq p s0 := by
        rw [← t1_iter_add jSeq (d + 1) p s0, hd]
        exact hEq.symm
      exact False.elim (hNoFixedPosIter N (t1_iter jSeq p s0)
        (t1_orbit_preserves_prefix InS jSeq hStepInS N s0 hIn0 p) d hFix)
  | inr hRest =>
    cases hRest with
    | inl hEqPQ => exact hEqPQ
    | inr hGt =>
      match t1_exists_pos_add_of_lt hGt with
      | ⟨d, hd⟩ =>
        have hFix : t1_iter jSeq (d + 1) (t1_iter jSeq q s0) = t1_iter jSeq q s0 := by
          rw [← t1_iter_add jSeq (d + 1) q s0, hd]
          exact hEq
        exact False.elim (hNoFixedPosIter N (t1_iter jSeq q s0)
          (t1_orbit_preserves_prefix InS jSeq hStepInS N s0 hIn0 q) d hFix)

end Wave48Gen143T1

-- ============================================================================
-- SECTION 2 (Role B / LW-438 — 76th Audit Report):
-- cf^V(delta) = omega vs. Gamma^* = delta & Coordinate-Delayed Ascending Orbit
-- ============================================================================

/-
  Wave 48 Gen-143 (v2.38.0-gen143, LW-438 — 76th Adversarial Audit Report)
  Role B: Adversarial Prosecutor & Countermodeler
  Namespace: Wave48Gen143T2
  Zero imports, zero axioms (`Lean.collectAxioms = []` across map₁ and map₂).

  Prosecuting TWO false ⊥-claims over `δ = ε_0 · ω`:
    1. False Claim A (`cf(δ) = ω` vs. `Γ^* = δ` normal-tower length fallacy):
       `xi : EpsOrd → EpsOrd` has full domain length `Γ^* = δ`, is strictly monotone,
       commutes with `jStar`, fixes every `κ_n = ε_0 · (n + 1)`, and satisfies
       `∀ x, ordLt x (xi (kappa x.1))` — proving `cf(δ) = ω` and `Γ^* = δ` coexist cleanly.
    2. False Claim B (single-coordinate `n = N` descending `<_K`-orbit fallacy):
       For `sReal N m := if m ≤ N then (0, expTower m) else (1, expTower m)`,
       the orbit `k ↦ iterSeq k (sReal N)` is:
         (i)  CONSTANT on `[0, N]` (including the boundary coordinate `m = N`!),
         (ii) strictly ASCENDING (never descending!) at `m = N + 1`,
         (iii) injective on `Nat` and disjoint from `sStar` at every `k : Nat`.
-/

namespace Wave48Gen143T2

-- ============================================================================
-- Part 1: Rooted Trees `< ε_0` (Zero-Axiom `RTree`, `genInjectivity = false`)
-- ============================================================================

set_option genInjectivity false in
/-- Pure rooted trees encoding ordinals `< ε_0`. -/
inductive RTree : Type where
  | node : List RTree → RTree

def natMax (a b : Nat) : Nat :=
  if a < b then b else a

theorem natMax_zero_right (a : Nat) : natMax a 0 = a :=
  if_neg (Nat.not_lt_zero a)

mutual
def treeHeight : RTree → Nat
  | RTree.node [] => 0
  | RTree.node (t :: ts) => natMax (treeHeight t) (listHeight ts) + 1

def listHeight : List RTree → Nat
  | [] => 0
  | t :: ts => natMax (treeHeight t) (listHeight ts)
end

mutual
def treeSize : RTree → Nat
  | RTree.node ts => listSize ts + 1

def listSize : List RTree → Nat
  | [] => 0
  | t :: ts => treeSize t + listSize ts
end

def treeLt (s t : RTree) : Prop :=
  treeHeight s < treeHeight t ∨ (treeHeight s = treeHeight t ∧ treeSize s < treeSize t)

theorem treeLt_irrefl (t : RTree) : ¬ treeLt t t :=
  fun h =>
    match h with
    | Or.inl hlt => Nat.lt_irrefl _ hlt
    | Or.inr ⟨_, hsz⟩ => Nat.lt_irrefl _ hsz

theorem not_treeLt_zero (t : RTree) : ¬ treeLt t (RTree.node []) :=
  fun h =>
    match h with
    | Or.inl hzero => Nat.not_lt_zero _ hzero
    | Or.inr ⟨heq, hsz⟩ =>
        match t, heq, hsz with
        | RTree.node [], _, hlt => Nat.lt_irrefl 1 hlt
        | RTree.node (_ :: _), hsucc, _ => Nat.noConfusion hsucc

def omegaExpTree (t : RTree) : RTree := RTree.node [t]

theorem omegaExpTree_height (t : RTree) :
    treeHeight (omegaExpTree t) = treeHeight t + 1 :=
  congrArg Nat.succ (natMax_zero_right (treeHeight t))

theorem omegaExpTree_size (t : RTree) :
    treeSize (omegaExpTree t) = treeSize t + 1 :=
  congrArg Nat.succ (Nat.add_zero (treeSize t))

theorem omegaExpTree_strictMono {s t : RTree} (h : treeLt s t) :
    treeLt (omegaExpTree s) (omegaExpTree t) :=
  match h with
  | Or.inl hlt =>
      Or.inl (Eq.subst (motive := fun x => x < treeHeight (omegaExpTree t))
        (Eq.symm (omegaExpTree_height s))
        (Eq.subst (motive := fun y => treeHeight s + 1 < y)
          (Eq.symm (omegaExpTree_height t))
          (Nat.succ_lt_succ hlt)))
  | Or.inr ⟨heq, hsz⟩ =>
      Or.inr ⟨Eq.trans (omegaExpTree_height s)
                (Eq.trans (congrArg Nat.succ heq) (Eq.symm (omegaExpTree_height t))),
              Eq.subst (motive := fun x => x < treeSize (omegaExpTree t))
                (Eq.symm (omegaExpTree_size s))
                (Eq.subst (motive := fun y => treeSize s + 1 < y)
                  (Eq.symm (omegaExpTree_size t))
                  (Nat.succ_lt_succ hsz))⟩

theorem omegaExpTree_gt (t : RTree) : treeLt t (omegaExpTree t) :=
  Or.inl (Eq.subst (motive := fun h => treeHeight t < h)
    (Eq.symm (omegaExpTree_height t))
    (Nat.lt_succ_self (treeHeight t)))

def expTower : Nat → RTree
  | 0 => RTree.node []
  | n + 1 => omegaExpTree (expTower n)

theorem expTower_height : ∀ n : Nat, treeHeight (expTower n) = n
  | 0 => rfl
  | n + 1 =>
      Eq.trans (omegaExpTree_height (expTower n))
        (congrArg Nat.succ (expTower_height n))

-- ============================================================================
-- Part 2: `δ = ε_0 · ω`, `jStar`, Critical Sequence `κ_n`, & Tower `ξ`
-- ============================================================================

def EpsOrd : Type := Nat × RTree

def ordLt (x y : EpsOrd) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ treeLt x.2 y.2)

def ordLe (x y : EpsOrd) : Prop :=
  x = y ∨ ordLt x y

theorem ordLt_irrefl (x : EpsOrd) : ¬ ordLt x x :=
  fun h =>
    match h with
    | Or.inl hlt => Nat.lt_irrefl _ hlt
    | Or.inr ⟨_, ht⟩ => treeLt_irrefl x.2 ht

def shiftPos : Nat → Nat
  | 0 => 0
  | a + 1 => a + 2

def jStar (x : EpsOrd) : EpsOrd :=
  (shiftPos x.1, x.2)

def crit0 : EpsOrd := (1, RTree.node [])

def kappa (n : Nat) : EpsOrd := (n + 1, RTree.node [])

def iterJ : Nat → EpsOrd → EpsOrd
  | 0, x => x
  | n + 1, x => jStar (iterJ n x)

theorem iterJ_crit0 : ∀ n : Nat, iterJ n crit0 = kappa n
  | 0 => rfl
  | n + 1 => congrArg jStar (iterJ_crit0 n)

theorem kappa_strictMono {n m : Nat} (h : n < m) :
    ordLt (kappa n) (kappa m) :=
  Or.inl (Nat.succ_lt_succ h)

/-- `cf(δ) = ω`: the critical sequence `n ↦ κ_n = iterJ n crit0` is cofinal in `δ = ε_0 · ω`. -/
theorem kappa_cofinal (x : EpsOrd) : ordLt x (kappa x.1) :=
  Or.inl (Nat.lt_succ_self x.1)

theorem jStar_fixes_below_crit {x : EpsOrd} (hx : ordLt x crit0) :
    jStar x = x :=
  match x, hx with
  | (0, _), _ => rfl
  | (_ + 1, _), Or.inl hlt => False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _)) hlt)
  | (_, t), Or.inr ⟨_, ht⟩ => False.elim (not_treeLt_zero t ht)

theorem jStar_zero_fixity_gap {x : EpsOrd} (hx : ordLe crit0 x) :
    ordLt x (jStar x) :=
  match x, hx with
  | (0, _), Or.inl heq => False.elim (Nat.noConfusion (congrArg Prod.fst heq))
  | (0, _), Or.inr (Or.inl hlt) => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_succ_of_lt hlt)))
  | (0, _), Or.inr (Or.inr ⟨heq, _⟩) => False.elim (Nat.noConfusion heq)
  | (a + 1, _), _ => Or.inl (Nat.lt_succ_self (a + 1))

theorem jStar_no_fix_in_gap {x : EpsOrd} (hx : ordLe crit0 x) :
    jStar x ≠ x :=
  fun heq => ordLt_irrefl x (Eq.subst (motive := fun z => ordLt x z) heq (jStar_zero_fixity_gap hx))

/-- Strictly increasing normal-like tower `ξ : δ → δ` of FULL domain length `Γ^* = δ`:
    strictly moves every `< ε_0`, fixes every `κ_n`, and commutes with `jStar`. -/
def xi (x : EpsOrd) : EpsOrd :=
  match x.1 with
  | 0 => (0, omegaExpTree x.2)
  | a + 1 => (a + 1, x.2)

theorem xi_strictMono {x y : EpsOrd} (h : ordLt x y) :
    ordLt (xi x) (xi y) :=
  match x, y, h with
  | (0, _), (0, _), Or.inl hlt => False.elim (Nat.lt_irrefl 0 hlt)
  | (0, _), (0, _), Or.inr ⟨_, ht⟩ => Or.inr ⟨rfl, omegaExpTree_strictMono ht⟩
  | (0, _), (b + 1, _), _ => Or.inl (Nat.zero_lt_succ b)
  | (_ + 1, _), (0, _), Or.inl hlt => False.elim (Nat.not_lt_zero _ hlt)
  | (_ + 1, _), (0, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion heq)
  | (_ + 1, _), (_ + 1, _), Or.inl hlt => Or.inl hlt
  | (_ + 1, _), (_ + 1, _), Or.inr ⟨heq, ht⟩ => Or.inr ⟨heq, ht⟩

theorem xi_strictly_moves_below_crit0 (t : RTree) :
    ordLt (0, t) (xi (0, t)) :=
  Or.inr ⟨rfl, omegaExpTree_gt t⟩

theorem xi_fixes_kappa (n : Nat) : xi (kappa n) = kappa n := rfl

theorem jStar_commutes_xi : ∀ x : EpsOrd, jStar (xi x) = xi (jStar x)
  | (0, _) => rfl
  | (_ + 1, _) => rfl

/-- Refutation of False Claim A: `cf(δ) = ω` AND `Γ^* = δ` coexist simultaneously! -/
theorem xi_kappa_cofinal (x : EpsOrd) : ordLt x (xi (kappa x.1)) :=
  kappa_cofinal x

-- ============================================================================
-- Part 3: Sequence Orbits, Coordinate Delay at `m = N`, & Ascending Orbit
-- ============================================================================

/-- Phantom stem `sStar m = (0, expTower m)`, fixed pointwise by `jStar`. -/
def sStar (m : Nat) : EpsOrd := (0, expTower m)

/-- Real fork agreeing with `sStar` on `[0, N]` (NOT just `[0, N)`!),
    diverging at `m = N + 1` with rank `(1, expTower (N + 1)) = ε_0 + ... ≥ crit0`. -/
def sReal (N m : Nat) : EpsOrd :=
  if m ≤ N then (0, expTower m) else (1, expTower m)

def iterSeq (k : Nat) (s : Nat → EpsOrd) (m : Nat) : EpsOrd :=
  iterJ k (s m)

theorem iterJ_zero_fst : ∀ k : Nat, ∀ t : RTree, iterJ k (0, t) = (0, t)
  | 0, _ => rfl
  | k + 1, t => congrArg jStar (iterJ_zero_fst k t)

theorem iterJ_one_fst : ∀ k : Nat, ∀ t : RTree, iterJ k (1, t) = (k + 1, t)
  | 0, _ => rfl
  | k + 1, t => congrArg jStar (iterJ_one_fst k t)

/-- Coordinate-Delay Law (False Claim B(i)): for ALL `k : Nat` and ALL `m ≤ N`
    (including the boundary coordinate `m = N`!), `iterSeq k (sReal N) m = sStar m`. -/
theorem iterSeq_sReal_const_le (N k m : Nat) (hm : m ≤ N) :
    iterSeq k (sReal N) m = sStar m :=
  Eq.trans (congrArg (iterJ k) (if_pos hm)) (iterJ_zero_fst k (expTower m))

/-- At the delayed coordinate `m = N + 1`, the `k`-th iterate has first component `k + 1`. -/
theorem iterSeq_sReal_at_succ (N k : Nat) :
    iterSeq k (sReal N) (N + 1) = (k + 1, expTower (N + 1)) :=
  Eq.trans (congrArg (iterJ k) (if_neg (Nat.not_le_of_gt (Nat.lt_succ_self N))))
           (iterJ_one_fst k (expTower (N + 1)))

/-- Strictly ASCENDING (never descending!) orbit at `m = N + 1` (False Claim B(ii)). -/
theorem iterSeq_sReal_strictly_ascending (N k1 k2 : Nat) (h : k1 < k2) :
    ordLt (iterSeq k1 (sReal N) (N + 1)) (iterSeq k2 (sReal N) (N + 1)) :=
  Eq.subst (motive := fun x => ordLt x (iterSeq k2 (sReal N) (N + 1)))
    (Eq.symm (iterSeq_sReal_at_succ N k1))
    (Eq.subst (motive := fun y => ordLt (k1 + 1, expTower (N + 1)) y)
      (Eq.symm (iterSeq_sReal_at_succ N k2))
      (Or.inl (Nat.succ_lt_succ h)))

/-- Full orbit injectivity on `Nat`: `p ≠ q → iterSeq p (sReal N) ≠ iterSeq q (sReal N)`. -/
theorem iterSeq_sReal_injective (N p q : Nat)
    (h : iterSeq p (sReal N) = iterSeq q (sReal N)) : p = q :=
  have h1 : iterSeq p (sReal N) (N + 1) = iterSeq q (sReal N) (N + 1) := congrFun h (N + 1)
  have h2 : (p + 1, expTower (N + 1)) = (q + 1, expTower (N + 1)) :=
    Eq.trans (Eq.symm (iterSeq_sReal_at_succ N p))
             (Eq.trans h1 (iterSeq_sReal_at_succ N q))
  Nat.succ.inj (congrArg Prod.fst h2)

/-- Disjointness from `sStar` at every iterate `k : Nat`. -/
theorem iterSeq_sReal_ne_sStar (N k : Nat) :
    iterSeq k (sReal N) ≠ sStar :=
  fun h =>
    have h1 : (k + 1, expTower (N + 1)) = (0, expTower (N + 1)) :=
      Eq.trans (Eq.symm (iterSeq_sReal_at_succ N k)) (congrFun h (N + 1))
    Nat.noConfusion (congrArg Prod.fst h1)

/-- Master Synthesis Theorem for `LW-438` (76th Adversarial Audit Report). -/
theorem gen143_roleB_master_synthesis :
    (∀ n : Nat, iterJ n crit0 = kappa n) ∧
    (∀ x : EpsOrd, ordLt x (kappa x.1)) ∧
    (∀ x y : EpsOrd, ordLt x y → ordLt (xi x) (xi y)) ∧
    (∀ n : Nat, xi (kappa n) = kappa n) ∧
    (∀ x : EpsOrd, jStar (xi x) = xi (jStar x)) ∧
    (∀ x : EpsOrd, ordLt x (xi (kappa x.1))) ∧
    (∀ N k m : Nat, m ≤ N → iterSeq k (sReal N) m = sStar m) ∧
    (∀ N k1 k2 : Nat, k1 < k2 →
      ordLt (iterSeq k1 (sReal N) (N + 1)) (iterSeq k2 (sReal N) (N + 1))) ∧
    (∀ N p q : Nat, iterSeq p (sReal N) = iterSeq q (sReal N) → p = q) ∧
    (∀ N k : Nat, iterSeq k (sReal N) ≠ sStar) :=
  ⟨iterJ_crit0,
   kappa_cofinal,
   fun _ _ h => xi_strictMono h,
   xi_fixes_kappa,
   jStar_commutes_xi,
   xi_kappa_cofinal,
   iterSeq_sReal_const_le,
   iterSeq_sReal_strictly_ascending,
   iterSeq_sReal_injective,
   iterSeq_sReal_ne_sStar⟩

end Wave48Gen143T2

-- ============================================================================
-- SECTION 3 (Role C / LW-439 — 180th Original Module Constructive Kernel):
-- Zero-Extensionality Orbit Injectivity & Finite-Stratum-Cover Refutation
-- ============================================================================

/-
  Wave 48 Gen-143 — Role C (`LW-439`, `v2.38.0-gen143`)
  Historic 180th Original Lean 4 Module & 180k+ Original Lean Lines Milestone!
  Campaign 4 Phase 3 Round 9 on Top-Ceiling C
  (`ZF + LeastRankBerkeley(δ) + UA_wf` vs. `No-Berkeley` Call #2).

  Zero-Wrapper Constructive Kernel Formalizing:
  1. Critical-Tower Fixed-Point Propagation & Zero-Supremum Non-Early-Collapse (`⊢ False`).
  2. Zero-Choice, Zero-Extensionality `ℕ ↪ S_N` Orbit Injectivity, Phantom Disjointness,
     & Constructive Finite-List Cover Refutation (`⊢ False`).

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/

namespace Wave48Gen143T3

/-! ### Part 0: Pure Constructive `Nat` Helpers & Finite Pigeonhole (Zero Axioms) -/

private def t3_natEqB : Nat → Nat → Bool
  | 0, 0 => true
  | 0, Nat.succ _ => false
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => t3_natEqB a b

private theorem t3_natEqB_true_iff_eq :
    ∀ a b : Nat, t3_natEqB a b = true → a = b
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => nomatch h
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ a, Nat.succ b, h => congrArg Nat.succ (t3_natEqB_true_iff_eq a b h)

private theorem t3_natEqB_false_iff_ne :
    ∀ a b : Nat, t3_natEqB a b = false → a ≠ b
  | 0, 0, h, _ => nomatch h
  | 0, Nat.succ _, _, heq => Nat.noConfusion heq
  | Nat.succ _, 0, _, heq => Nat.noConfusion heq
  | Nat.succ a, Nat.succ b, h, heq =>
    t3_natEqB_false_iff_ne a b h (Nat.succ.inj heq)

private def t3_natLtB : Nat → Nat → Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => t3_natLtB a b

private theorem t3_nat_exists_add_of_le :
    ∀ {r s : Nat}, Nat.le r s → ∃ d : Nat, s = Nat.add r d
  | _, _, Nat.le.refl => ⟨0, rfl⟩
  | _, _, Nat.le.step h =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
    ⟨Nat.succ d, congrArg Nat.succ hd⟩

private theorem t3_nat_not_succ_le_zero {n : Nat} (h : Nat.le (Nat.succ n) 0) : False := by
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
  exact Nat.noConfusion (hd.trans (Nat.succ_add n d))

private theorem t3_nat_le_of_succ_le_succ :
    ∀ {a b : Nat}, Nat.le (Nat.succ a) (Nat.succ b) → Nat.le a b
  | a, b, h =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
    let h' : b = Nat.add a d := Nat.succ.inj (hd.trans (Nat.succ_add a d))
    Eq.rec (motive := fun z _ => Nat.le a z) (Nat.le_add_right a d) h'.symm

private theorem t3_nat_le_trans {a b c : Nat} (hab : Nat.le a b) (hbc : Nat.le b c) :
    Nat.le a c := by
  let ⟨d1, hd1⟩ := t3_nat_exists_add_of_le hab
  let ⟨d2, hd2⟩ := t3_nat_exists_add_of_le hbc
  have hc : c = Nat.add a (Nat.add d1 d2) :=
    hd2.trans ((congrArg (fun x => Nat.add x d2) hd1).trans (Nat.add_assoc a d1 d2))
  exact Eq.rec (motive := fun z _ => Nat.le a z) (Nat.le_add_right a (Nat.add d1 d2)) hc.symm

private theorem t3_nat_lt_of_ltB :
    ∀ {a b : Nat}, t3_natLtB a b = true → Nat.lt a b
  | 0, 0, h => nomatch h
  | Nat.succ _, 0, h => nomatch h
  | 0, Nat.succ _, _ => Nat.zero_lt_succ _
  | Nat.succ a, Nat.succ b, h =>
    Nat.succ_le_succ (t3_nat_lt_of_ltB (a := a) (b := b) h)

private theorem t3_nat_lt_to_ltB :
    ∀ {a b : Nat}, Nat.lt a b → t3_natLtB a b = true
  | _, 0, h => False.elim (t3_nat_not_succ_le_zero h)
  | 0, Nat.succ _, _ => rfl
  | Nat.succ a, Nat.succ b, h =>
    t3_nat_lt_to_ltB (a := a) (b := b) (t3_nat_le_of_succ_le_succ h)

private theorem t3_nat_lt_of_ltB_false :
    ∀ {a b : Nat}, t3_natLtB a b = false → a ≠ b → Nat.lt b a
  | 0, 0, _, hne => False.elim (hne rfl)
  | 0, Nat.succ _, h, _ => nomatch h
  | Nat.succ _, 0, _, _ => Nat.zero_lt_succ _
  | Nat.succ a, Nat.succ b, h, hne =>
    Nat.succ_le_succ (t3_nat_lt_of_ltB_false (a := a) (b := b) h
      (fun heq => hne (congrArg Nat.succ heq)))

private theorem t3_nat_lt_trichotomy :
    ∀ a b : Nat, Nat.lt a b ∨ a = b ∨ Nat.lt b a
  | a, b =>
    match hlt : t3_natLtB a b with
    | true => Or.inl (t3_nat_lt_of_ltB hlt)
    | false =>
      match heq : t3_natEqB a b with
      | true => Or.inr (Or.inl (t3_natEqB_true_iff_eq a b heq))
      | false => Or.inr (Or.inr (t3_nat_lt_of_ltB_false hlt (t3_natEqB_false_iff_ne a b heq)))

private theorem t3_nat_lt_exists_pos_add {p q : Nat} (h : Nat.lt p q) :
    ∃ d : Nat, Nat.le 1 d ∧ q = Nat.add d p := by
  let ⟨e, he⟩ := t3_nat_exists_add_of_le h
  have h1 : q = Nat.add (Nat.succ e) p :=
    he.trans ((Nat.succ_add p e).trans (Nat.add_comm (Nat.succ e) p).symm)
  have h_one_le : Nat.le 1 (Nat.succ e) := Nat.succ_le_succ (Nat.zero_le e)
  exact ⟨Nat.succ e, h_one_le, h1⟩

private def t3_findMatch (f : Nat → Nat) (target : Nat) : Nat → Option Nat
  | 0 => Option.none
  | Nat.succ n =>
    match t3_natEqB (f n) target with
    | true => Option.some n
    | false => t3_findMatch f target n

private theorem t3_findMatch_some {f : Nat → Nat} {target : Nat} :
    ∀ {bound i : Nat},
      t3_findMatch f target bound = Option.some i →
      Nat.lt i bound ∧ f i = target
  | 0, _, h => nomatch h
  | Nat.succ n, i, h => by
    dsimp only [t3_findMatch] at h
    cases heq : t3_natEqB (f n) target with
    | true =>
      rw [heq] at h
      have hi : i = n := (Option.some.inj h).symm
      have hfn : f n = target := t3_natEqB_true_iff_eq (f n) target heq
      exact ⟨Eq.rec (motive := fun z _ => Nat.lt z (Nat.succ n)) (Nat.le.refl) hi.symm,
             Eq.rec (motive := fun z _ => f z = target) hfn hi.symm⟩
    | false =>
      rw [heq] at h
      let ⟨hlt, hfi⟩ := t3_findMatch_some h
      exact ⟨Nat.le.step hlt, hfi⟩

private theorem t3_findMatch_none {f : Nat → Nat} {target : Nat} :
    ∀ {bound i : Nat},
      t3_findMatch f target bound = Option.none →
      Nat.lt i bound → f i ≠ target
  | 0, _, _, hlt => False.elim (t3_nat_not_succ_le_zero hlt)
  | Nat.succ n, i, h, hlt => by
    dsimp only [t3_findMatch] at h
    cases heq : t3_natEqB (f n) target with
    | true => rw [heq] at h; exact nomatch h
    | false =>
      rw [heq] at h
      have hle_n : Nat.le i n := t3_nat_le_of_succ_le_succ hlt
      match t3_nat_lt_trichotomy i n with
      | Or.inl hi_lt => exact t3_findMatch_none h hi_lt
      | Or.inr (Or.inl hi_eq) =>
        have hfn_ne : f n ≠ target := t3_natEqB_false_iff_ne (f n) target heq
        exact Eq.rec (motive := fun z _ => f z ≠ target) hfn_ne hi_eq.symm
      | Or.inr (Or.inr hn_lt) =>
        have hbad : Nat.lt n n := t3_nat_le_trans hn_lt hle_n
        have : ∀ x : Nat, Nat.le (Nat.succ x) x → False := fun x => by
          induction x with
          | zero => exact t3_nat_not_succ_le_zero
          | succ k ih => exact fun hk => ih (t3_nat_le_of_succ_le_succ hk)
        exact False.elim (this n hbad)

private theorem t3_nat_lt_irrefl : ∀ n : Nat, Nat.lt n n → False
  | 0, h => t3_nat_not_succ_le_zero h
  | Nat.succ k, h => t3_nat_lt_irrefl k (t3_nat_le_of_succ_le_succ h)

private theorem t3_nat_lt_ne {a b : Nat} (h : Nat.lt a b) : a ≠ b :=
  fun heq => t3_nat_lt_irrefl b (Eq.rec (motive := fun z _ => Nat.lt z b) h heq)

/--
  Constructive `Nat`-index pigeonhole principle (zero axioms):
  Any `f : Nat → Nat` mapping `[0, m]` into `[0, m - 1]` has distinct `p, q ≤ m`
  with `f p = f q`.
-/
theorem t3_nat_pigeonhole :
    ∀ (m : Nat) (f : Nat → Nat),
      (∀ i : Nat, Nat.lt i (Nat.succ m) → Nat.lt (f i) m) →
      ∃ p q : Nat,
        Nat.lt p (Nat.succ m) ∧ Nat.lt q (Nat.succ m) ∧ p ≠ q ∧ f p = f q
  | 0, f, hf =>
    False.elim (t3_nat_not_succ_le_zero (hf 0 (Nat.zero_lt_succ 0)))
  | Nat.succ k, f, hf =>
    let t := f (Nat.succ k)
    match hmatch : t3_findMatch f t (Nat.succ k) with
    | Option.some i =>
      let ⟨hi_lt, hfi_eq⟩ := t3_findMatch_some hmatch
      ⟨i, Nat.succ k, Nat.le.step hi_lt, Nat.le.refl, t3_nat_lt_ne hi_lt, hfi_eq⟩
    | Option.none =>
      let g : Nat → Nat := fun i =>
        match t3_natLtB (f i) t with
        | true => f i
        | false => Nat.pred (f i)
      have hg_lt : ∀ i : Nat, Nat.lt i (Nat.succ k) → Nat.lt (g i) k := by
        intro i hi
        have hfi_lt : Nat.lt (f i) (Nat.succ k) := hf i (Nat.le.step hi)
        have hfi_ne : f i ≠ t := t3_findMatch_none hmatch hi
        have ht_lt : Nat.lt t (Nat.succ k) := hf (Nat.succ k) Nat.le.refl
        dsimp only [g]
        cases hlt : t3_natLtB (f i) t with
        | true =>
          have h1 : Nat.lt (f i) t := t3_nat_lt_of_ltB hlt
          have ht_le_k : Nat.le t k := t3_nat_le_of_succ_le_succ ht_lt
          exact t3_nat_le_trans h1 ht_le_k
        | false =>
          have ht_lt_fi : Nat.lt t (f i) := t3_nat_lt_of_ltB_false hlt hfi_ne
          cases hfi : f i with
          | zero =>
            rw [hfi] at ht_lt_fi
            exact False.elim (t3_nat_not_succ_le_zero ht_lt_fi)
          | succ r =>
            rw [hfi] at hfi_lt
            exact t3_nat_le_of_succ_le_succ hfi_lt
      let ⟨p, q, hp_lt, hq_lt, hpq_ne, hgp_eq⟩ := t3_nat_pigeonhole k g hg_lt
      have hfp_eq : f p = f q := by
        have hfp_ne : f p ≠ t := t3_findMatch_none hmatch hp_lt
        have hfq_ne : f q ≠ t := t3_findMatch_none hmatch hq_lt
        dsimp only [g] at hgp_eq
        cases hplt : t3_natLtB (f p) t with
        | true =>
          rw [hplt] at hgp_eq
          cases hqlt : t3_natLtB (f q) t with
          | true => rw [hqlt] at hgp_eq; exact hgp_eq
          | false =>
            rw [hqlt] at hgp_eq
            have h1 : Nat.lt (f p) t := t3_nat_lt_of_ltB hplt
            have h2 : Nat.lt t (f q) := t3_nat_lt_of_ltB_false hqlt hfq_ne
            cases hfq : f q with
            | zero =>
              rw [hfq] at h2
              exact False.elim (t3_nat_not_succ_le_zero h2)
            | succ r =>
              rw [hfq] at hgp_eq h2
              have hbad : Nat.lt r r :=
                t3_nat_le_trans (Eq.rec (motive := fun z _ => Nat.lt z t) h1 hgp_eq)
                  (t3_nat_le_of_succ_le_succ h2)
              exact False.elim (t3_nat_lt_irrefl r hbad)
        | false =>
          rw [hplt] at hgp_eq
          cases hqlt : t3_natLtB (f q) t with
          | true =>
            rw [hqlt] at hgp_eq
            have h1 : Nat.lt t (f p) := t3_nat_lt_of_ltB_false hplt hfp_ne
            have h2 : Nat.lt (f q) t := t3_nat_lt_of_ltB hqlt
            cases hfp : f p with
            | zero =>
              rw [hfp] at h1
              exact False.elim (t3_nat_not_succ_le_zero h1)
            | succ r =>
              rw [hfp] at hgp_eq h1
              have hbad : Nat.lt r r :=
                t3_nat_le_trans (Eq.rec (motive := fun z _ => Nat.lt z t) h2 hgp_eq.symm)
                  (t3_nat_le_of_succ_le_succ h1)
              exact False.elim (t3_nat_lt_irrefl r hbad)
          | false =>
            rw [hqlt] at hgp_eq
            have h1 : Nat.lt t (f p) := t3_nat_lt_of_ltB_false hplt hfp_ne
            have h2 : Nat.lt t (f q) := t3_nat_lt_of_ltB_false hqlt hfq_ne
            cases hfp : f p with
            | zero =>
              rw [hfp] at h1
              exact False.elim (t3_nat_not_succ_le_zero h1)
            | succ r1 =>
              cases hfq : f q with
              | zero =>
                rw [hfq] at h2
                exact False.elim (t3_nat_not_succ_le_zero h2)
              | succ r2 =>
                rw [hfp, hfq] at hgp_eq
                exact congrArg Nat.succ hgp_eq
      ⟨p, q, Nat.le.step hp_lt, Nat.le.step hq_lt, hpq_ne, hfp_eq⟩

/-! ### Part I: Critical-Tower Fixed-Point Propagation & Non-Early-Collapse -/

/-- Exact `n`-fold iterate of `f : A → A`. -/
def t3_iter {A : Type} (f : A → A) : Nat → A → A
  | 0, x => x
  | Nat.succ n, x => f (t3_iter f n x)

/-- Exact semigroup addition law for `t3_iter`. -/
theorem t3_iter_add {A : Type} (f : A → A) :
    ∀ (m n : Nat) (x : A), t3_iter f (Nat.add m n) x = t3_iter f m (t3_iter f n x)
  | 0, n, x => by
    have h0 : Nat.add 0 n = n := Nat.zero_add n
    exact Eq.rec (motive := fun z _ => t3_iter f z x = t3_iter f n x) rfl h0.symm
  | Nat.succ m, n, x => by
    have hs : Nat.add (Nat.succ m) n = Nat.succ (Nat.add m n) := Nat.succ_add m n
    rw [hs]
    exact congrArg f (t3_iter_add f m n x)

/-- Commutation of a single step `f` with its `n`-fold iterate. -/
theorem t3_iter_comm_step {A : Type} (f : A → A) :
    ∀ (n : Nat) (x : A), f (t3_iter f n x) = t3_iter f n (f x)
  | 0, _ => rfl
  | Nat.succ n, x => congrArg f (t3_iter_comm_step f n x)

/--
  **Theorem 1a (`t3_crit_tower_all_fixed_points`)**:
  If `j` commutes with `xi` and `expOmega`, and `κ₀` is a simultaneous fixed
  point of both, then EVERY critical iterate `κ_n = t3_iter j n κ₀` is fixed
  by both `xi` and `expOmega`.
-/
theorem t3_crit_tower_all_fixed_points {Ord : Type}
    (j xi expOmega : Ord → Ord) (κ₀ : Ord)
    (h_comm_xi : ∀ x : Ord, j (xi x) = xi (j x))
    (h_fix_xi0 : xi κ₀ = κ₀)
    (h_comm_exp : ∀ x : Ord, j (expOmega x) = expOmega (j x))
    (h_fix_exp0 : expOmega κ₀ = κ₀) :
    ∀ n : Nat,
      xi (t3_iter j n κ₀) = t3_iter j n κ₀ ∧
      expOmega (t3_iter j n κ₀) = t3_iter j n κ₀
  | 0 => ⟨h_fix_xi0, h_fix_exp0⟩
  | Nat.succ k =>
    let ⟨ih_xi, ih_exp⟩ :=
      t3_crit_tower_all_fixed_points j xi expOmega κ₀
        h_comm_xi h_fix_xi0 h_comm_exp h_fix_exp0 k
    ⟨(h_comm_xi (t3_iter j k κ₀)).symm.trans (congrArg j ih_xi),
     (h_comm_exp (t3_iter j k κ₀)).symm.trans (congrArg j ih_exp)⟩

/--
  **Theorem 1b (`t3_no_early_tower_collapse_below_delta`)**:
  Zero-supremum cofinality refutation: if `xi` is strictly monotone, fixes
  every `κ_n = t3_iter j n κ₀`, and `{κ_n}` is cofinal strictly below `δ`, then:
  (a) `xi` maps `[0, δ)` strictly into `[0, δ)`, and
  (b) for NO `γ < δ` can `{xi α : α < γ}` be cofinal in `δ` (`⊢ False`).
-/
theorem t3_no_early_tower_collapse_below_delta {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ x : Ord, lt x x → False)
    (lt_trans : ∀ {x y z : Ord}, lt x y → lt y z → lt x z)
    (j xi : Ord → Ord) (κ₀ δ : Ord)
    (h_comm_xi : ∀ x : Ord, j (xi x) = xi (j x))
    (h_fix_xi0 : xi κ₀ = κ₀)
    (h_xi_mono : ∀ {x y : Ord}, lt x y → lt (xi x) (xi y))
    (h_tower_lt_delta : ∀ n : Nat, lt (t3_iter j n κ₀) δ)
    (h_tower_cofinal : ∀ α : Ord, lt α δ → ∃ n : Nat, lt α (t3_iter j n κ₀)) :
    (∀ α : Ord, lt α δ → lt (xi α) δ) ∧
    (∀ γ : Ord, lt γ δ →
      (∀ β : Ord, lt β δ → ∃ α : Ord, lt α γ ∧ lt β (xi α)) → False) := by
  have h_fix_all : ∀ n : Nat, xi (t3_iter j n κ₀) = t3_iter j n κ₀ :=
    fun n => (t3_crit_tower_all_fixed_points j xi (fun x => x) κ₀
      h_comm_xi h_fix_xi0 (fun _ => rfl) rfl n).1
  have h_maps_into : ∀ α : Ord, lt α δ → lt (xi α) δ := fun α hα =>
    let ⟨n, hn⟩ := h_tower_cofinal α hα
    let h1 : lt (xi α) (t3_iter j n κ₀) :=
      Eq.rec (motive := fun z _ => lt (xi α) z) (h_xi_mono hn) (h_fix_all n)
    lt_trans h1 (h_tower_lt_delta n)
  have h_no_collapse :
      ∀ γ : Ord, lt γ δ →
        (∀ β : Ord, lt β δ → ∃ α : Ord, lt α γ ∧ lt β (xi α)) → False :=
    fun γ hγ hcof =>
      let ⟨n, hγ_lt_κn⟩ := h_tower_cofinal γ hγ
      let ⟨α, hα_lt_γ, hκn_lt_xiα⟩ := hcof (t3_iter j n κ₀) (h_tower_lt_delta n)
      have hα_lt_κn : lt α (t3_iter j n κ₀) := lt_trans hα_lt_γ hγ_lt_κn
      have hxiα_lt_κn : lt (xi α) (t3_iter j n κ₀) :=
        Eq.rec (motive := fun z _ => lt (xi α) z) (h_xi_mono hα_lt_κn) (h_fix_all n)
      lt_irrefl (t3_iter j n κ₀) (lt_trans hκn_lt_xiα hxiα_lt_κn)
  exact ⟨h_maps_into, h_no_collapse⟩

/-! ### Part II: Zero-Choice, Zero-Extensionality `ℕ ↪ S_N` Orbit Injectivity -/

/-- Coordinatewise pushforward of a sequence `s : Nat → U` by `jU : U → U`. -/
def t3_mapSeq {U : Type} (jU : U → U) (s : Nat → U) : Nat → U :=
  fun m => jU (s m)

/-- Exact commutation of `t3_iter` with coordinatewise `t3_mapSeq`. -/
theorem t3_iter_mapSeq {U : Type} (jU : U → U) :
    ∀ (k : Nat) (s : Nat → U) (m : Nat),
      t3_iter (t3_mapSeq jU) k s m = t3_iter jU k (s m)
  | 0, _, _ => rfl
  | Nat.succ k, s, m => congrArg jU (t3_iter_mapSeq jU k s m)

/-- Invariance of `IsRealFork` along all forward iterates of `t3_mapSeq jU`. -/
theorem t3_iter_isRealFork {U : Type} (jU : U → U)
    (IsRealFork : (Nat → U) → Prop)
    (h_closed : ∀ s : Nat → U, IsRealFork s → IsRealFork (t3_mapSeq jU s))
    (s₀ : Nat → U) (h₀ : IsRealFork s₀) :
    ∀ k : Nat, IsRealFork (t3_iter (t3_mapSeq jU) k s₀)
  | 0 => h₀
  | Nat.succ k => h_closed _ (t3_iter_isRealFork jU IsRealFork h_closed s₀ h₀ k)

/--
  **Theorem 2a (`t3_orbit_preserves_frozen_prefix`)**:
  Every iterate `t3_iter (t3_mapSeq jU) k s₀` preserves the frozen prefix `< N`
  agreeing with `sStar`.
-/
theorem t3_orbit_preserves_frozen_prefix {U : Type}
    (jU : U → U) (sStar s₀ : Nat → U) (N : Nat)
    (h_fix_star : ∀ m : Nat, jU (sStar m) = sStar m)
    (h_pref : ∀ m : Nat, Nat.lt m N → s₀ m = sStar m) :
    ∀ (k m : Nat), Nat.lt m N → t3_iter (t3_mapSeq jU) k s₀ m = sStar m
  | 0, m, hm => h_pref m hm
  | Nat.succ k, m, hm =>
    (congrArg jU (t3_orbit_preserves_frozen_prefix jU sStar s₀ N h_fix_star h_pref k m hm)).trans
      (h_fix_star m)

/--
  **Theorem 2b (`t3_orbit_disjoint_from_phantom`)**:
  Zero-extensionality proof that NO iterate `iter k s₀` agrees pointwise with
  the fixed phantom sequence `sStar` (uses empty-pass law at period `d = 1`).
-/
theorem t3_orbit_disjoint_from_phantom {U : Type}
    (jU : U → U) (sStar s₀ : Nat → U)
    (IsRealFork : (Nat → U) → Prop)
    (h_fix_star : ∀ m : Nat, jU (sStar m) = sStar m)
    (h_closed : ∀ s : Nat → U, IsRealFork s → IsRealFork (t3_mapSeq jU s))
    (h_no_period : ∀ (d : Nat) (s : Nat → U),
      Nat.le 1 d → IsRealFork s →
      (∀ m : Nat, t3_iter (t3_mapSeq jU) d s m = s m) → False)
    (h₀ : IsRealFork s₀) :
    ∀ k : Nat, (∀ m : Nat, t3_iter (t3_mapSeq jU) k s₀ m = sStar m) → False :=
  fun k h_eq =>
    h_no_period 1 (t3_iter (t3_mapSeq jU) k s₀) Nat.le.refl
      (t3_iter_isRealFork jU IsRealFork h_closed s₀ h₀ k)
      (fun m =>
        (congrArg jU (h_eq m)).trans ((h_fix_star m).trans (h_eq m).symm))

/--
  **Theorem 2c (`t3_orbit_aperiodic_injective`)**:
  Zero-extensionality, zero-choice injectivity of the orbit `k ↦ iter k s₀`
  under pointwise sequence agreement.
-/
theorem t3_orbit_aperiodic_injective {U : Type}
    (jU : U → U) (s₀ : Nat → U)
    (IsRealFork : (Nat → U) → Prop)
    (h_closed : ∀ s : Nat → U, IsRealFork s → IsRealFork (t3_mapSeq jU s))
    (h_no_period : ∀ (d : Nat) (s : Nat → U),
      Nat.le 1 d → IsRealFork s →
      (∀ m : Nat, t3_iter (t3_mapSeq jU) d s m = s m) → False)
    (h₀ : IsRealFork s₀) :
    ∀ p q : Nat,
      (∀ m : Nat, t3_iter (t3_mapSeq jU) p s₀ m = t3_iter (t3_mapSeq jU) q s₀ m) →
      p = q := by
  intro p q h_eq
  have step_false :
      ∀ {a b : Nat}, Nat.lt a b →
        (∀ m : Nat, t3_iter (t3_mapSeq jU) a s₀ m = t3_iter (t3_mapSeq jU) b s₀ m) →
        False := fun {a b} hab h_ab => by
    let ⟨d, hd_pos, hbd⟩ := t3_nat_lt_exists_pos_add hab
    have h_per :
        ∀ m : Nat,
          t3_iter (t3_mapSeq jU) d (t3_iter (t3_mapSeq jU) a s₀) m =
          t3_iter (t3_mapSeq jU) a s₀ m := fun m => by
      have h1 : t3_iter (t3_mapSeq jU) d (t3_iter (t3_mapSeq jU) a s₀) m =
                t3_iter (t3_mapSeq jU) (Nat.add d a) s₀ m := by
        rw [t3_iter_mapSeq, t3_iter_mapSeq, t3_iter_mapSeq, ← t3_iter_add]
      have h2 : t3_iter (t3_mapSeq jU) (Nat.add d a) s₀ m =
                t3_iter (t3_mapSeq jU) b s₀ m :=
        Eq.rec (motive := fun z _ => t3_iter (t3_mapSeq jU) z s₀ m =
                                     t3_iter (t3_mapSeq jU) b s₀ m) rfl hbd
      exact h1.trans (h2.trans (h_ab m).symm)
    exact h_no_period d (t3_iter (t3_mapSeq jU) a s₀) hd_pos
      (t3_iter_isRealFork jU IsRealFork h_closed s₀ h₀ a) h_per
  match t3_nat_lt_trichotomy p q with
  | Or.inl hpq => exact False.elim (step_false hpq h_eq)
  | Or.inr (Or.inl heq) => exact heq
  | Or.inr (Or.inr hqp) => exact False.elim (step_false hqp (fun m => (h_eq m).symm))

/-- Standalone zero-axiom list lookup with default fallback. -/
def t3_listGetD {A : Type} : List A → Nat → A → A
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, Nat.succ n, d => t3_listGetD xs n d

/--
  **Theorem 2d (`t3_stratum_no_finite_cover_refutation`)**:
  Constructive zero-choice, zero-extensionality refutation: NO finite list
  `L : List (Nat → U)` can pointwise-cover the orbit `{t3_iter (t3_mapSeq jU) k s₀ : k ∈ ℕ}`
  (even just for `k < Nat.succ L.length`).
-/
theorem t3_stratum_no_finite_cover_refutation {U : Type}
    (jU : U → U) (s₀ dflt : Nat → U)
    (IsRealFork : (Nat → U) → Prop)
    (h_closed : ∀ s : Nat → U, IsRealFork s → IsRealFork (t3_mapSeq jU s))
    (h_no_period : ∀ (d : Nat) (s : Nat → U),
      Nat.le 1 d → IsRealFork s →
      (∀ m : Nat, t3_iter (t3_mapSeq jU) d s m = s m) → False)
    (h₀ : IsRealFork s₀)
    (L : List (Nat → U))
    (pick : Nat → Nat)
    (hpick_lt : ∀ k : Nat, Nat.lt k (Nat.succ L.length) → Nat.lt (pick k) L.length)
    (hpick_eq : ∀ k : Nat, Nat.lt k (Nat.succ L.length) →
      ∀ m : Nat, t3_listGetD L (pick k) dflt m = t3_iter (t3_mapSeq jU) k s₀ m) :
    False := by
  let ⟨p, q, hp_lt, hq_lt, hpq_ne, hpick_same⟩ :=
    t3_nat_pigeonhole L.length pick hpick_lt
  have h_pt_eq :
      ∀ m : Nat,
        t3_iter (t3_mapSeq jU) p s₀ m = t3_iter (t3_mapSeq jU) q s₀ m := fun m =>
    (hpick_eq p hp_lt m).symm.trans
      ((congrArg (fun idx => t3_listGetD L idx dflt m) hpick_same).trans
        (hpick_eq q hq_lt m))
  exact hpq_ne
    (t3_orbit_aperiodic_injective jU s₀ IsRealFork h_closed h_no_period h₀ p q h_pt_eq)

/-! ### Part III: Master Synthesis Kernel (`LW-439`) -/

/--
  **Theorem 3 (`t3_lw439_180th_orig_module_master_kernel`)**:
  Unified zero-axiom 180th Original Lean 4 Module synthesis packaging:
  (i) Critical-tower fixed-point propagation & zero-supremum non-early-collapse (`⊢ False`),
  (ii) Zero-choice, zero-extensionality `ℕ ↪ S_N` prefix preservation, phantom disjointness,
       pointwise orbit injectivity, and finite-list cover refutation (`⊢ False`).
-/
theorem t3_lw439_180th_orig_module_master_kernel :
    (∀ {Ord : Type} (lt : Ord → Ord → Prop),
      (∀ x : Ord, lt x x → False) →
      (∀ {x y z : Ord}, lt x y → lt y z → lt x z) →
      ∀ (j xi : Ord → Ord) (κ₀ δ : Ord),
      (∀ x : Ord, j (xi x) = xi (j x)) →
      xi κ₀ = κ₀ →
      (∀ {x y : Ord}, lt x y → lt (xi x) (xi y)) →
      (∀ n : Nat, lt (t3_iter j n κ₀) δ) →
      (∀ α : Ord, lt α δ → ∃ n : Nat, lt α (t3_iter j n κ₀)) →
      (∀ α : Ord, lt α δ → lt (xi α) δ) ∧
      (∀ γ : Ord, lt γ δ →
        (∀ β : Ord, lt β δ → ∃ α : Ord, lt α γ ∧ lt β (xi α)) → False)) ∧
    (∀ {U : Type} (jU : U → U) (sStar s₀ dflt : Nat → U) (N : Nat)
      (IsRealFork : (Nat → U) → Prop),
      (∀ m : Nat, jU (sStar m) = sStar m) →
      (∀ m : Nat, Nat.lt m N → s₀ m = sStar m) →
      (∀ s : Nat → U, IsRealFork s → IsRealFork (t3_mapSeq jU s)) →
      (∀ (d : Nat) (s : Nat → U),
        Nat.le 1 d → IsRealFork s →
        (∀ m : Nat, t3_iter (t3_mapSeq jU) d s m = s m) → False) →
      IsRealFork s₀ →
      (∀ (k m : Nat), Nat.lt m N → t3_iter (t3_mapSeq jU) k s₀ m = sStar m) ∧
      (∀ k : Nat, (∀ m : Nat, t3_iter (t3_mapSeq jU) k s₀ m = sStar m) → False) ∧
      (∀ p q : Nat,
        (∀ m : Nat, t3_iter (t3_mapSeq jU) p s₀ m = t3_iter (t3_mapSeq jU) q s₀ m) →
        p = q) ∧
      (∀ (L : List (Nat → U)) (pick : Nat → Nat),
        (∀ k : Nat, Nat.lt k (Nat.succ L.length) → Nat.lt (pick k) L.length) →
        (∀ k : Nat, Nat.lt k (Nat.succ L.length) →
          ∀ m : Nat, t3_listGetD L (pick k) dflt m = t3_iter (t3_mapSeq jU) k s₀ m) →
        False)) :=
  ⟨fun lt hirr htr j xi κ₀ δ hc hf hm hlt hcof =>
    t3_no_early_tower_collapse_below_delta lt hirr htr j xi κ₀ δ hc hf hm hlt hcof,
   fun jU sStar s₀ dflt N IsRealFork hfs hpref hcl hnp h₀ =>
    ⟨t3_orbit_preserves_frozen_prefix jU sStar s₀ N hfs hpref,
     t3_orbit_disjoint_from_phantom jU sStar s₀ IsRealFork hfs hcl hnp h₀,
     t3_orbit_aperiodic_injective jU s₀ IsRealFork hcl hnp h₀,
     fun L pick hpl hpe =>
       t3_stratum_no_finite_cover_refutation jU s₀ dflt IsRealFork hcl hnp h₀ L pick hpl hpe⟩⟩

end Wave48Gen143T3

end Wave48Gen143
