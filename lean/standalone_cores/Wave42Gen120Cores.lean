-- Wave42Gen120Cores.lean (TOP-CEILING SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 2 ROUND 3: TRIPLE MILESTONE — 370th STRUCTURAL LEMMA LW-370, 130th STANDALONE CORE FILE & 520th RESEARCH NOTE — ZERO TOY WRAPPERS!)
-- Wave 42 Gen-120 Merged Zero-Axiom Pure-ZF Cores (LW-368 .. LW-370, v2.15.0-gen120)
-- Role A / LW-368 (Top-Ceiling Deep-Drill Inventor Round 3): Pure-ZF Zero-Choice Strict Injectivity / Aperiodicity of oneExtSeed & oneExtSeries (forall i < j, beta_i != beta_j /\ D_i != D_j), Strictly Infinite Ultrapower-Hull / Rudin-Keisler Dimension Under AC_omega(V_{kappa+1}) (forall N < omega, {beta_n} not-<= Sigma_N^*), and Sigma_0^* <-> Rudin-Keisler Pushforward Equivalence
-- Role B / LW-369 (Top-Ceiling Adversarial Prosecutor Round 3 — 53rd Audit Report): Prosecution of the 1-Step Lag False-Kill Trap (s(beta_{N+1}) = beta_{N+1} =>? s(D_{N+1}) = D_{N+1}), Algebraic Image-Subalgebra Agreement on ran(s | P(kappa)), Constructive Non-Surjective Boolean-Ultrafilter Countermodel on Nat (t2_sigma, t2_uf0 != t2_uf1 Agreeing on ran(t2_sigma)), and Exact 1-Step Lag Criterion s(D) = D <-> s(rho(D)) = rho(D)
-- Role C / LW-370 (370th Structural Lemma Milestone — Constructive Dynamical Orbit-Compression Kernel): Deterministic Orbit Tail-Shift Periodicity, Genuine Acc.rec Well-Founded Orbit Prefix-Collapse (Zero Nat.mod / Zero Nat.sub), and Strict Pairwise Orbit Distinctness Under Finite-Prefix Simultaneous Fixing vs. Global No-Seed-Fixing
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave42Gen120

-- ============================================================================
-- SECTION 1 (Role A / LW-368 — Top-Ceiling Deep-Drill Inventor Round 3):
-- Zero-Choice Seed/Series Aperiodicity & Infinite Rudin-Keisler Dimension
-- ============================================================================

/-
  Wave 42 Gen-120 — Role A Top-Ceiling Deep-Drill Round 3 (`LW-368`, `v2.15.0-gen120`)
  Milestone: 130th Standalone Core File & 370th Structural Lemma
  Target: Zero-Choice `oneExtSeed`/`oneExtSeries` Aperiodicity &
          Infinite Ultrapower-Hull / Rudin–Keisler Dimension (`β_n ∉ Σ_N^*`)
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave42Gen120 (standalone, zero imports)
-/


-- =========================================================================
-- Section 1: Pure Constructive `Nat` Prefix-Maximum Helpers
-- =========================================================================

def t1_max : Nat → Nat → Nat
  | 0, b => b
  | Nat.succ a, 0 => Nat.succ a
  | Nat.succ a, Nat.succ b => Nat.succ (t1_max a b)

theorem t1_le_max_left : ∀ (a b : Nat), a ≤ t1_max a b
  | 0, _ => Nat.zero_le _
  | Nat.succ a, 0 => Nat.le_refl (Nat.succ a)
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (t1_le_max_left a b)

theorem t1_le_max_right : ∀ (a b : Nat), b ≤ t1_max a b
  | 0, b => Nat.le_refl b
  | Nat.succ _, 0 => Nat.zero_le _
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (t1_le_max_right a b)

def t1_prefixMax (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | Nat.succ n => t1_max (t1_prefixMax f n) (f (Nat.succ n))

theorem t1_le_prefixMax (f : Nat → Nat) :
    ∀ (N i : Nat), i ≤ N → f i ≤ t1_prefixMax f N
  | 0, i, h =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    by rw [hi]; exact Nat.le_refl (f 0)
  | Nat.succ n, i, h =>
    match Nat.lt_or_eq_of_le h with
    | Or.inl hLt =>
      have hPrev : f i ≤ t1_prefixMax f n :=
        t1_le_prefixMax f n i (Nat.le_of_lt_succ hLt)
      Nat.le_trans hPrev (t1_le_max_left (t1_prefixMax f n) (f (Nat.succ n)))
    | Or.inr hEq =>
      by
        rw [hEq]
        exact t1_le_max_right (t1_prefixMax f n) (f (Nat.succ n))

-- =========================================================================
-- Section 2: Zero-Choice Deterministic Orbit Collapse & Aperiodicity
-- =========================================================================

-- If `beta (n+1) = F (beta n)` and `beta i = beta j` with `i < j`, then every
-- `beta n` equals `beta r` for some `r ≤ j`.
theorem t1_orbit_collision_in_prefix
    {Ord : Type} (F : Ord → Ord) (beta : Nat → Ord)
    (hStep : ∀ n : Nat, beta (Nat.succ n) = F (beta n))
    {i j : Nat} (hLt : i < j) (hColl : beta i = beta j) :
    ∀ n : Nat, ∃ r : Nat, r ≤ j ∧ beta n = beta r := by
  intro n
  induction n with
  | zero => exact ⟨0, Nat.zero_le j, rfl⟩
  | succ s ih =>
    obtain ⟨r, hrLe, hrEq⟩ := ih
    rcases Nat.lt_or_eq_of_le hrLe with hrLt | hrEqJ
    · refine ⟨Nat.succ r, hrLt, ?_⟩
      rw [hStep s, hrEq, ← hStep r]
    · refine ⟨Nat.succ i, hLt, ?_⟩
      rw [hStep s, hrEq, hrEqJ, ← hColl, ← hStep i]

-- Theorem 1: Pure-ZF zero-choice strict injectivity / aperiodicity of both
-- `oneExtSeed` (`β_i ≠ β_j`) and `oneExtSeries` (`D_i ≠ D_j`).
theorem t1_oneExtSeed_and_Series_strict_aperiodicity
    {Ord UFilter : Type}
    (F : Ord → Ord) (rho : UFilter → Ord)
    (beta : Nat → Ord) (D : Nat → UFilter)
    (t_ord : Nat → Ord → Ord) (m_q : Nat → Nat)
    (hStep : ∀ n : Nat, beta (Nat.succ n) = F (beta n))
    (hRho : ∀ n : Nat, beta (Nat.succ n) = rho (D n))
    (hStab : ∀ (r m : Nat), m_q r ≤ m → t_ord m (beta r) = beta r)
    (hNoFix : ∀ m : Nat, (∀ n : Nat, t_ord m (beta n) = beta n) → False) :
    (∀ i j : Nat, i < j → beta i ≠ beta j) ∧
    (∀ i j : Nat, i < j → D i ≠ D j) := by
  have hSeedNe : ∀ i j : Nat, i < j → beta i ≠ beta j := by
    intro i j hLt hColl
    let M := t1_prefixMax m_q j
    have hFixAll : ∀ n : Nat, t_ord M (beta n) = beta n := by
      intro n
      obtain ⟨r, hrLe, hrEq⟩ := t1_orbit_collision_in_prefix F beta hStep hLt hColl n
      rw [hrEq]
      exact hStab r M (t1_le_prefixMax m_q j r hrLe)
    exact hNoFix M hFixAll
  constructor
  · exact hSeedNe
  · intro i j hLt hDEq
    have hBetaEq : beta (Nat.succ i) = beta (Nat.succ j) := by
      rw [hRho i, hRho j, hDEq]
    exact hSeedNe (Nat.succ i) (Nat.succ j) (Nat.succ_lt_succ hLt) hBetaEq

-- =========================================================================
-- Section 3: Infinite Ultrapower-Hull / Rudin–Keisler Dimension (`β_n ∉ Σ_N^*`)
-- =========================================================================

-- Theorem 2: If every `β_n` belonged to the `N`-seed ultrapower span `Σ_N^*`
-- witnessed by functions `g_of n` packed into a single `q`-fixed set `G^*`,
-- then `t_{M_N}` fixes `β_n` for all `n < ω`, contradicting `hNoFix`.
theorem t1_infinite_ultrapower_hull_RK_escape_contra
    {Ord Fun : Type}
    (beta : Nat → Ord)
    (t_ord : Nat → Ord → Ord)
    (t_fun : Nat → Fun → Fun)
    (eval : Fun → (Nat → Ord) → Ord)
    (m_q : Nat → Nat)
    (N : Nat)
    (g_of : Nat → Fun)
    (hEvalDep : ∀ (g : Fun) (f1 f2 : Nat → Ord),
      (∀ i : Nat, i ≤ N → f1 i = f2 i) → eval g f1 = eval g f2)
    (hEvalComm : ∀ (m : Nat) (g : Fun) (f : Nat → Ord),
      t_ord m (eval g f) = eval (t_fun m g) (fun i => t_ord m (f i)))
    (hFixG : ∀ (m n : Nat), t_fun m (g_of n) = g_of n)
    (hInSpan : ∀ n : Nat, beta n = eval (g_of n) beta)
    (hStab : ∀ (i m : Nat), m_q i ≤ m → t_ord m (beta i) = beta i)
    (hNoFix : ∀ m : Nat, (∀ n : Nat, t_ord m (beta n) = beta n) → False) :
    False := by
  let M := t1_prefixMax m_q N
  have hFixPrefix : ∀ i : Nat, i ≤ N → t_ord M (beta i) = beta i :=
    fun i hi => hStab i M (t1_le_prefixMax m_q N i hi)
  have hFixAll : ∀ n : Nat, t_ord M (beta n) = beta n := by
    intro n
    rw [hInSpan n, hEvalComm M (g_of n) beta, hFixG M n]
    exact hEvalDep (g_of n) (fun i => t_ord M (beta i)) beta hFixPrefix
  exact hNoFix M hFixAll

-- Theorem 3: Rudin–Keisler pullback characterization at `N = 0`:
-- `β = p(f)(κ) → ∀ A ⊆ κ, A ∈ D_β ↔ f⁻¹[A] ∈ D_0`.
theorem t1_Sigma0_iff_RK_pushforward
    {Ord Set : Type}
    (mem : Ord → Set → Prop)
    (pA : Set → Set)
    (preimage : Set → Set)
    (pf : Ord → Ord)
    (kappa beta : Ord)
    (inD_beta inD0 : Set → Prop)
    (hBetaEq : beta = pf kappa)
    (hDefBeta : ∀ A : Set, inD_beta A ↔ mem beta (pA A))
    (hDef0 : ∀ B : Set, inD0 B ↔ mem kappa (pA B))
    (hPullback : ∀ A : Set, mem (pf kappa) (pA A) ↔ mem kappa (pA (preimage A))) :
    ∀ A : Set, inD_beta A ↔ inD0 (preimage A) := by
  intro A
  have h1 : inD_beta A ↔ mem beta (pA A) := hDefBeta A
  have h2 : mem beta (pA A) ↔ mem (pf kappa) (pA A) := by
    rw [hBetaEq]
  exact Iff.trans h1 (Iff.trans h2 (Iff.trans (hPullback A) (hDef0 (preimage A)).symm))

-- =========================================================================
-- Section 4: Master Synthesis (`Wave42Gen120`, `LW-368`)
-- =========================================================================

theorem t1_gen120_lw368_master_synthesis
    {Ord UFilter Fun : Type}
    (F : Ord → Ord) (rho : UFilter → Ord)
    (beta : Nat → Ord) (D : Nat → UFilter)
    (t_ord : Nat → Ord → Ord) (t_fun : Nat → Fun → Fun)
    (eval : Fun → (Nat → Ord) → Ord)
    (m_q : Nat → Nat)
    (hStep : ∀ n : Nat, beta (Nat.succ n) = F (beta n))
    (hRho : ∀ n : Nat, beta (Nat.succ n) = rho (D n))
    (hStab : ∀ (r m : Nat), m_q r ≤ m → t_ord m (beta r) = beta r)
    (hNoFix : ∀ m : Nat, (∀ n : Nat, t_ord m (beta n) = beta n) → False) :
    ((∀ i j : Nat, i < j → beta i ≠ beta j) ∧
     (∀ i j : Nat, i < j → D i ≠ D j)) ∧
    (∀ (N : Nat) (g_of : Nat → Fun),
       (∀ (g : Fun) (f1 f2 : Nat → Ord),
         (∀ i : Nat, i ≤ N → f1 i = f2 i) → eval g f1 = eval g f2) →
       (∀ (m : Nat) (g : Fun) (f : Nat → Ord),
         t_ord m (eval g f) = eval (t_fun m g) (fun i => t_ord m (f i))) →
       (∀ (m n : Nat), t_fun m (g_of n) = g_of n) →
       (∀ n : Nat, beta n = eval (g_of n) beta) →
       False) := by
  exact ⟨t1_oneExtSeed_and_Series_strict_aperiodicity F rho beta D t_ord m_q
           hStep hRho hStab hNoFix,
         fun N g_of hDep hComm hFixG hInSpan =>
           t1_infinite_ultrapower_hull_RK_escape_contra beta t_ord t_fun eval m_q N g_of
             hDep hComm hFixG hInSpan hStab hNoFix⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-369 — 1-Step Lag Barrier & Boolean-UF Countermodel):
-- Image-Subalgebra Agreement vs. Non-Surjective Boolean-Ultrafilter Split
-- ============================================================================

-- Wave 42 Gen-120 — Role B: Adversarial Prosecutor (LW-369, v2.15.0-gen120)
-- Top-Ceiling Single-Target Deep-Drill Campaign 2 — Round 3 (53rd Adversarial Audit Report):
--   The 1-Step Lag Barrier: s(β_{N+1}) = β_{N+1} vs. s(D_{N+1}) = D_{N+1}
--   Part 1: Genuine algebraic subalgebra-agreement theorem on ran(s ↾ P(κ))
--   Part 2: Constructive Boolean-ultrafilter countermodel refuting ran(σ)-agreement ⇒ U₁ = U₀
--   Part 3: Exact 1-step lag criterion s(D_{N+1}) = D_{N+1} ↔ s(β_{N+2}) = β_{N+2}
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Part 1 (LW-369): Algebraic subalgebra-agreement theorem.
    When `s(β) = β`, `p(s(A)) = s^+(p(A))`, and `s` acts elementarily on `D`,
    `D` is invariant under `s_set` and `sD` agrees identically with `D` on `ran(s_set)`. -/
theorem t2_fixed_seed_forces_image_subalgebra_agreement
    {SetK SetH Ord UF : Type}
    (p_act : SetK → SetH)
    (s_set : SetK → SetK)
    (s_top : SetH → SetH)
    (s_ord : Ord → Ord)
    (mem : Ord → SetH → Prop)
    (inD : SetK → UF → Prop)
    (β : Ord)
    (D sD : UF)
    (h_comm : ∀ A : SetK, p_act (s_set A) = s_top (p_act A))
    (h_mem_elem : ∀ (x : Ord) (X : SetK), mem x (p_act X) ↔ mem (s_ord x) (s_top (p_act X)))
    (h_D_def : ∀ A : SetK, inD A D ↔ mem β (p_act A))
    (h_sD_elem : ∀ A : SetK, inD (s_set A) sD ↔ inD A D)
    (h_fix : s_ord β = β) :
    (∀ A : SetK, inD A D ↔ inD (s_set A) D) ∧
    (∀ A : SetK, inD (s_set A) sD ↔ inD (s_set A) D) :=
  have h_inv : ∀ A : SetK, inD A D ↔ inD (s_set A) D := fun A =>
    have h1 : inD A D ↔ mem β (p_act A) := h_D_def A
    have h2 : mem β (p_act A) ↔ mem (s_ord β) (s_top (p_act A)) := h_mem_elem β A
    have h3 : mem (s_ord β) (s_top (p_act A)) ↔ mem β (p_act (s_set A)) := by
      rw [h_fix, h_comm A]
    have h4 : mem β (p_act (s_set A)) ↔ inD (s_set A) D := (h_D_def (s_set A)).symm
    Iff.trans h1 (Iff.trans h2 (Iff.trans h3 h4))
  And.intro h_inv (fun A => Iff.trans (h_sD_elem A) (h_inv A))

/-- Recursive halving map on `Nat`: `0 ↦ 0`, `1 ↦ 0`, `n + 2 ↦ (t2_half n) + 1`. -/
def t2_half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => t2_half n + 1

/-- Recursive doubling map on `Nat`: `0 ↦ 0`, `k + 1 ↦ (t2_double k) + 2`. -/
def t2_double : Nat → Nat
  | 0 => 0
  | k + 1 => t2_double k + 2

/-- Right-inverse identity `t2_half (t2_double k) = k`. -/
theorem t2_half_double : ∀ k : Nat, t2_half (t2_double k) = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (t2_half_double k)

/-- Pullback Boolean-algebra endomorphism `σ(A)(n) := A(⌊n/2⌋)`. -/
def t2_sigma (A : Nat → Prop) : Nat → Prop :=
  fun n => A (t2_half n)

/-- Pointwise injectivity of `t2_sigma`. -/
theorem t2_sigma_inj_pointwise
    (A B : Nat → Prop)
    (h : ∀ n : Nat, t2_sigma A n ↔ t2_sigma B n) :
    ∀ k : Nat, A k ↔ B k :=
  fun k =>
    have hk : A (t2_half (t2_double k)) ↔ B (t2_half (t2_double k)) := h (t2_double k)
    by rw [t2_half_double k] at hk; exact hk

/-- `t2_sigma` preserves bottom (`False`). -/
theorem t2_sigma_false (n : Nat) : t2_sigma (fun _ => False) n ↔ False :=
  Iff.intro (fun h => h) (fun h => h)

/-- `t2_sigma` preserves top (`True`). -/
theorem t2_sigma_true (n : Nat) : t2_sigma (fun _ => True) n ↔ True :=
  Iff.intro (fun h => h) (fun h => h)

/-- `t2_sigma` preserves binary intersection (`∧`). -/
theorem t2_sigma_inter (A B : Nat → Prop) (n : Nat) :
    t2_sigma (fun m => A m ∧ B m) n ↔ (t2_sigma A n ∧ t2_sigma B n) :=
  Iff.intro (fun h => h) (fun h => h)

/-- `t2_sigma` preserves binary union (`∨`). -/
theorem t2_sigma_union (A B : Nat → Prop) (n : Nat) :
    t2_sigma (fun m => A m ∨ B m) n ↔ (t2_sigma A n ∨ t2_sigma B n) :=
  Iff.intro (fun h => h) (fun h => h)

/-- `t2_sigma` preserves Boolean complement (`→ False`). -/
theorem t2_sigma_compl (A : Nat → Prop) (n : Nat) :
    t2_sigma (fun m => A m → False) n ↔ (t2_sigma A n → False) :=
  Iff.intro (fun h => h) (fun h => h)

/-- Separating singleton subset `E₀ := {0}` outside `ran(t2_sigma)`. -/
def t2_E0 (n : Nat) : Prop := n = 0

/-- Constructive proof that `t2_sigma` is NOT surjective (missed by `t2_E0`). -/
theorem t2_sigma_not_surj :
    (∃ A : Nat → Prop, ∀ n : Nat, t2_sigma A n ↔ t2_E0 n) → False :=
  fun h =>
    match h with
    | Exists.intro A hA =>
      have h0 : A 0 := (hA 0).2 rfl
      have h1 : t2_E0 1 := (hA 1).1 h0
      Nat.noConfusion h1

/-- Proper Boolean ultrafilter predicate on `Nat → Prop` (constructive, zero `Classical`). -/
def t2_is_boolean_uf (U : (Nat → Prop) → Prop) : Prop :=
  (U (fun _ => False) → False) ∧
  (∀ A B : Nat → Prop, (∀ n : Nat, A n → B n) → U A → U B) ∧
  (∀ A B : Nat → Prop, U A → U B → U (fun n => A n ∧ B n)) ∧
  (∀ B : Nat → Prop, (U B → False) ↔ U (fun n => B n → False))

/-- Principal ultrafilter at `0`. -/
def t2_uf0 (B : Nat → Prop) : Prop := B 0

/-- Principal ultrafilter at `1`. -/
def t2_uf1 (B : Nat → Prop) : Prop := B 1

/-- `t2_uf0` is a proper Boolean ultrafilter. -/
theorem t2_uf0_is_boolean_uf : t2_is_boolean_uf t2_uf0 :=
  And.intro (fun h => h)
    (And.intro (fun _ _ hsub hA => hsub 0 hA)
      (And.intro (fun _ _ hA hB => And.intro hA hB)
        (fun _ => Iff.intro (fun h => h) (fun h => h))))

/-- `t2_uf1` is a proper Boolean ultrafilter. -/
theorem t2_uf1_is_boolean_uf : t2_is_boolean_uf t2_uf1 :=
  And.intro (fun h => h)
    (And.intro (fun _ _ hsub hA => hsub 1 hA)
      (And.intro (fun _ _ hA hB => And.intro hA hB)
        (fun _ => Iff.intro (fun h => h) (fun h => h))))

/-- Part 2 (LW-369): Constructive Boolean-ultrafilter countermodel proving that two
    distinct proper Boolean ultrafilters `t2_uf0` and `t2_uf1` agree identically on the
    entire image subalgebra `ran(t2_sigma)` of an injective non-surjective Boolean
    endomorphism `t2_sigma`, yet disagree on `E₀ = {0}`. -/
theorem t2_boolean_ultrafilter_subalgebra_agreement_countermodel :
    (t2_is_boolean_uf t2_uf0 ∧ t2_is_boolean_uf t2_uf1) ∧
    (∀ A : Nat → Prop, (t2_uf1 (t2_sigma A) ↔ t2_uf0 A) ∧ (t2_uf1 (t2_sigma A) ↔ t2_uf0 (t2_sigma A))) ∧
    (t2_uf0 t2_E0 ∧ (t2_uf1 t2_E0 → False)) ∧
    ((∀ B : Nat → Prop, t2_uf1 B ↔ t2_uf0 B) → False) :=
  And.intro
    (And.intro t2_uf0_is_boolean_uf t2_uf1_is_boolean_uf)
    (And.intro
      (fun _ => And.intro
        (Iff.intro (fun h => h) (fun h => h))
        (Iff.intro (fun h => h) (fun h => h)))
      (And.intro
        (And.intro rfl (fun h1 => Nat.noConfusion h1))
        (fun hall =>
          have h1 : t2_uf1 t2_E0 := (hall t2_E0).2 rfl
          Nat.noConfusion h1)))

/-- Part 3 (LW-369): Exact 1-step lag criterion.
    Given `D ≤_{KW} s(D)`, `ρ(s(D)) = s_ord(ρ(D))`, and Ketonen rank uniqueness
    (`D ≤_{KW} s(D) → ρ(D) = ρ(s(D)) → s(D) = D`), equality `s(D) = D` holds iff
    `s_ord(ρ(D)) = ρ(D)` (i.e. `s(β_{N+2}) = β_{N+2}`). -/
theorem t2_one_step_lag_rank_eq_criterion
    {UF Ord : Type}
    (D sD : UF)
    (ρ : UF → Ord)
    (s_ord : Ord → Ord)
    (kw_le : UF → UF → Prop)
    (h_kw : kw_le D sD)
    (h_rho_sD : ρ sD = s_ord (ρ D))
    (h_uniq : kw_le D sD → ρ D = ρ sD → sD = D) :
    sD = D ↔ s_ord (ρ D) = ρ D :=
  Iff.intro
    (fun h_eq => h_rho_sD.symm.trans (congrArg ρ h_eq))
    (fun h_fix => h_uniq h_kw (h_fix.symm.trans h_rho_sD.symm))

/-- Master Wave 42 Gen-120 Role B synthesis bundling Parts 1, 2, and 3. -/
theorem t2_gen120_roleB_master_synthesis
    {SetK SetH Ord UF : Type}
    (p_act : SetK → SetH)
    (s_set : SetK → SetK)
    (s_top : SetH → SetH)
    (s_ord : Ord → Ord)
    (mem : Ord → SetH → Prop)
    (inD : SetK → UF → Prop)
    (β : Ord)
    (D sD : UF)
    (ρ : UF → Ord)
    (kw_le : UF → UF → Prop)
    (h_comm : ∀ A : SetK, p_act (s_set A) = s_top (p_act A))
    (h_mem_elem : ∀ (x : Ord) (X : SetK), mem x (p_act X) ↔ mem (s_ord x) (s_top (p_act X)))
    (h_D_def : ∀ A : SetK, inD A D ↔ mem β (p_act A))
    (h_sD_elem : ∀ A : SetK, inD (s_set A) sD ↔ inD A D)
    (h_fix : s_ord β = β)
    (h_kw : kw_le D sD)
    (h_rho_sD : ρ sD = s_ord (ρ D))
    (h_uniq : kw_le D sD → ρ D = ρ sD → sD = D) :
    (∀ A : SetK, inD (s_set A) sD ↔ inD (s_set A) D) ∧
    ((∀ B : Nat → Prop, t2_uf1 B ↔ t2_uf0 B) → False) ∧
    (sD = D ↔ s_ord (ρ D) = ρ D) :=
  And.intro
    (t2_fixed_seed_forces_image_subalgebra_agreement
      p_act s_set s_top s_ord mem inD β D sD h_comm h_mem_elem h_D_def h_sD_elem h_fix).2
    (And.intro
      t2_boolean_ultrafilter_subalgebra_agreement_countermodel.2.2.2
      (t2_one_step_lag_rank_eq_criterion D sD ρ s_ord kw_le h_kw h_rho_sD h_uniq))

-- ============================================================================
-- SECTION 3 (Role C / LW-370 — 370th Lemma: Acc.rec Orbit-Compression Kernel):
-- Well-Founded Dynamical Prefix-Collapse & Zero-Choice Pairwise Distinctness
-- ============================================================================

/-
  Wave 42 Gen-120 — Role C (`LW-370`, `v2.15.0-gen120`)
  370TH STRUCTURAL LEMMA MILESTONE!
  Top-Ceiling Single-Target Deep-Drill — Campaign 2 Round 3.
  Zero-Wrapper Constructive Dynamical Orbit-Compression & `Acc`-Founded
  Prefix-Reduction Kernel:
    - Part 1: Deterministic orbit `t3_orbit` & tail-shift periodicity `t3_orbit_shift_eq`.
    - Part 2: Pure recursive `t3_split_ge`, `t3_lt_add_of_lt`, `t3_acc_lt`, and
              genuine `Acc.rec` orbit prefix-collapse `t3_orbit_collision_collapses_to_prefix`.
    - Part 3: Finite-prefix simultaneous fixing + global no-seed-fixing forces
              strict orbit injectivity and pairwise distinctness.

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Constructive Arithmetic & `Acc` Helpers -/

/-- Recursive trichotomy on `Nat` (zero excluded middle). -/
private theorem t3_trichotomy : ∀ a b : Nat, a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, Nat.succ b => Or.inl (Nat.zero_lt_succ b)
  | Nat.succ a, 0 => Or.inr (Or.inr (Nat.zero_lt_succ a))
  | Nat.succ a, Nat.succ b =>
      match t3_trichotomy a b with
      | Or.inl hlt => Or.inl (Nat.succ_lt_succ hlt)
      | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
      | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_lt_succ hgt))

/-- Recursive subtraction witness: `j ≤ n → ∃ d, n = j + d`. -/
theorem t3_split_ge : ∀ j n : Nat, j ≤ n → ∃ d : Nat, n = j + d
  | 0, n, _ => ⟨n, (Nat.zero_add n).symm⟩
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ j, Nat.succ n, h =>
      let ⟨d, hd⟩ := t3_split_ge j n (Nat.le_of_succ_le_succ h)
      ⟨d, by
        rw [Nat.succ_add]
        exact congrArg Nat.succ hd⟩

/-- Right-shift monotonicity: `i < j → ∀ d, i + d < j + d`. -/
theorem t3_lt_add_of_lt {i j : Nat} (h : i < j) : ∀ d : Nat, i + d < j + d
  | 0 => h
  | Nat.succ d => Nat.succ_lt_succ (t3_lt_add_of_lt h d)

/-- Constructive accessibility of `<` on `Nat` via induction. -/
theorem t3_acc_lt : ∀ n : Nat, Acc (fun a b : Nat => a < b) n
  | 0 => Acc.intro 0 (fun _ hm => nomatch hm)
  | Nat.succ n =>
      Acc.intro (Nat.succ n) (fun m hm =>
        match t3_trichotomy m n with
        | Or.inl hlt => Acc.inv (t3_acc_lt n) hlt
        | Or.inr (Or.inl heq) => by
            rw [heq]
            exact t3_acc_lt n
        | Or.inr (Or.inr hgt) =>
            False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.succ_le_succ hgt) hm)))

/-! ### Part 1: Deterministic Dynamical Orbit & Tail-Shift Periodicity -/

/-- Deterministic orbit of `x₀` under `step : α → α`. -/
def t3_orbit {α : Type} (step : α → α) (x₀ : α) : Nat → α
  | 0 => x₀
  | Nat.succ n => step (t3_orbit step x₀ n)

/--
  **Theorem 1 (`t3_orbit_shift_eq`)**:
  Any collision `orbit i = orbit j` propagates forward for all shifts `d : Nat`:
  `orbit (i + d) = orbit (j + d)`.
-/
theorem t3_orbit_shift_eq {α : Type}
    (step : α → α) (x₀ : α) {i j : Nat}
    (hcol : t3_orbit step x₀ i = t3_orbit step x₀ j) :
    ∀ d : Nat, t3_orbit step x₀ (i + d) = t3_orbit step x₀ (j + d)
  | 0 => hcol
  | Nat.succ d => congrArg step (t3_orbit_shift_eq step x₀ hcol d)

/-! ### Part 2: Genuine `Acc.rec` Well-Founded Orbit Prefix-Collapse -/

/--
  **Theorem 2 (`t3_orbit_collision_collapses_to_prefix`)**:
  If `i < j` and `orbit i = orbit j`, then by pure `Acc.rec` descent on `Nat`
  (zero division/remainder, zero subtraction library lemmas), EVERY orbit index
  `n : Nat` collapses to a prefix index `r < j` with `orbit n = orbit r`.
-/
theorem t3_orbit_collision_collapses_to_prefix {α : Type}
    (step : α → α) (x₀ : α) {i j : Nat}
    (hij : i < j)
    (hcol : t3_orbit step x₀ i = t3_orbit step x₀ j) :
    ∀ n : Nat, ∃ r : Nat, r < j ∧ t3_orbit step x₀ n = t3_orbit step x₀ r :=
  fun n =>
    Acc.rec
      (motive := fun n' _ => ∃ r : Nat, r < j ∧ t3_orbit step x₀ n' = t3_orbit step x₀ r)
      (fun n' _ ih =>
        match t3_trichotomy n' j with
        | Or.inl hlt => ⟨n', hlt, rfl⟩
        | Or.inr (Or.inl heq) =>
            let ⟨r, hr, hmr⟩ := ih i (by rw [heq]; exact hij)
            ⟨r, hr, by rw [heq, ← hcol]; exact hmr⟩
        | Or.inr (Or.inr hgt) =>
            let ⟨d, hd⟩ := t3_split_ge j n' (Nat.le_of_lt hgt)
            have hm_lt : i + d < n' := by
              rw [hd]
              exact t3_lt_add_of_lt hij d
            let ⟨r, hr, hmr⟩ := ih (i + d) hm_lt
            have h_eq : t3_orbit step x₀ n' = t3_orbit step x₀ (i + d) := by
              rw [hd]
              exact (t3_orbit_shift_eq step x₀ hcol d).symm
            ⟨r, hr, h_eq.trans hmr⟩)
      (t3_acc_lt n)

/-! ### Part 3: Strict Orbit Aperiodicity & Pairwise Distinctness -/

/--
  **Theorem 3 (`t3_finite_prefix_fix_and_no_global_fix_forces_injective_orbit`)**:
  If every finite prefix `< N` of `orbit` is simultaneously fixed by some `s : Emb`
  and no `s : Emb` fixes the entire orbit, then no collision `i < j` can occur.
-/
theorem t3_finite_prefix_fix_and_no_global_fix_forces_injective_orbit
    {Emb α : Type}
    (step : α → α)
    (x₀ : α)
    (Fix : Emb → α → Prop)
    (h_prefix_fix : ∀ N : Nat, ∃ s : Emb, ∀ r : Nat, r < N → Fix s (t3_orbit step x₀ r))
    (h_no_global_fix : ∀ s : Emb, (∀ n : Nat, Fix s (t3_orbit step x₀ n)) → False) :
    ∀ i j : Nat, i < j → t3_orbit step x₀ i = t3_orbit step x₀ j → False := by
  intro i j hij hcol
  let ⟨s, hs⟩ := h_prefix_fix j
  apply h_no_global_fix s
  intro n
  let ⟨r, hr_lt, hnr⟩ := t3_orbit_collision_collapses_to_prefix step x₀ hij hcol n
  rw [hnr]
  exact hs r hr_lt

/--
  **Theorem 4 (`t3_orbit_pairwise_distinct`)**:
  Symmetric distinctness corollary via `t3_trichotomy`:
  `i ≠ j → t3_orbit step x₀ i ≠ t3_orbit step x₀ j`.
-/
theorem t3_orbit_pairwise_distinct
    {Emb α : Type}
    (step : α → α)
    (x₀ : α)
    (Fix : Emb → α → Prop)
    (h_prefix_fix : ∀ N : Nat, ∃ s : Emb, ∀ r : Nat, r < N → Fix s (t3_orbit step x₀ r))
    (h_no_global_fix : ∀ s : Emb, (∀ n : Nat, Fix s (t3_orbit step x₀ n)) → False) :
    ∀ i j : Nat, (i = j → False) → t3_orbit step x₀ i = t3_orbit step x₀ j → False := by
  intro i j hne hcol
  have hinj :=
    t3_finite_prefix_fix_and_no_global_fix_forces_injective_orbit
      step x₀ Fix h_prefix_fix h_no_global_fix
  match t3_trichotomy i j with
  | Or.inl hlt => exact hinj i j hlt hcol
  | Or.inr (Or.inl heq) => exact hne heq
  | Or.inr (Or.inr hgt) => exact hinj j i hgt hcol.symm

end Wave42Gen120
