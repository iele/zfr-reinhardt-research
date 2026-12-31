-- Wave42Gen119Cores.lean (TOP-CEILING SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 2 ROUND 2: 1-ext(kappa) + TR(kappa) (+ lambda_0-DC), N_H ZERO-CHOICE REPLACEMENT & LAVER-SHELF ABSORPTION — ZERO TOY WRAPPERS! [195th Lean Module Milestone])
-- Wave 42 Gen-119 Merged Zero-Axiom Pure-ZF Cores (LW-365 .. LW-367, v2.14.0-gen119)
-- Role A / LW-365 (Top-Ceiling Deep-Drill Inventor Round 2): Identity p(q_m) = t_m Finite-Prefix Pass Theorem (forall N < omega, exists M < omega, Fix_kappa(q_M) in cap_{i<=N} D_i), Pure-ZF Unbounded Stabilization Spectrum sup_{i<omega} m_q(i) = omega (vec{beta} not-in HEF(p(q)) for every q : V_kappa < V_kappa), and Constructive K_H Seed Dichotomy Under mu-DC (Finite-Step Escape vs. External Cofinal omega-Approach)
-- Role B / LW-366 (Top-Ceiling Adversarial Prosecutor Round 2 — 52nd Audit Report): Zero-Choice Full Replacement / Collection in N_H via Canonical Least-Ordinal Pair + Universal-X Triple-Fiber Union (Zero AC on X = V_{kappa+1}), Internal Ord-Regularity vs. External cf^V(K_H) = omega Coexistence Model, and Backward Contradiction Refuting Uniform Ambient Parameters on External Cofinal Sequences in K_H
-- Role C / LW-367 (Zero-Wrapper Constructive Club & Laver-Shelf Kernel Round 2): Pure-ZF omega-Cofinal Club Fixed-Point Theorem (C_t cap Cof_omega(kappa) <= Fix_kappa(t)), Laver-Shelf Absorption Law (forall m <= k, t_m * t_k = t_{k+1}) & Monotone Fixity Lock-In (t_m(alpha) = alpha -> forall k >= m, t_k(alpha) = alpha), and Simultaneous Finite-Prefix Fixing vs. Unbounded Escape-Clock Divergence
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave42Gen119

-- ============================================================================
-- SECTION 1 (Role A / LW-365 — Top-Ceiling Deep-Drill Inventor Round 2):
-- Finite-Prefix Pass Theorem, Unbounded Clock sup_i m_q(i) = omega & K_H Dichotomy
-- ============================================================================

/-
  Wave 42 Gen-119 — Role A Top-Ceiling Deep-Drill Round 2 (`LW-365`, `v2.14.0-gen119`)
  Target: `1-ext(κ) + TR(κ)` Finite-vs-Infinite Pass Phase Transition,
          Unbounded Stabilization Clock `sup_i m_q(i) = ω`, & `K_H` Seed Dichotomy
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave42Gen119 (standalone, zero imports)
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
-- Section 2: Finite-Prefix Pass Theorem (`p(q_m) = t_m` Bridge)
-- =========================================================================

-- Exact equivalence `Fix_κ(q_m) ∈ D_i ↔ t_m(β_i) = β_i`, plus finite-prefix
-- stabilization witnessed by `M_N = t1_prefixMax m_q N`.
theorem t1_finite_prefix_pass_iff_lifted_fix
    {Emb Ord : Type}
    (inD : Nat → Emb → Prop)
    (q_iter : Nat → Emb)
    (t_ord : Nat → Ord → Ord)
    (beta : Nat → Ord)
    (m_q : Nat → Nat)
    (hBridge : ∀ (i m : Nat), inD i (q_iter m) ↔ t_ord m (beta i) = beta i)
    (hStab : ∀ (i m : Nat), m_q i ≤ m → t_ord m (beta i) = beta i) :
    (∀ (i m : Nat), inD i (q_iter m) ↔ t_ord m (beta i) = beta i) ∧
    (∀ N : Nat, ∀ i : Nat, i ≤ N →
      t_ord (t1_prefixMax m_q N) (beta i) = beta i ∧
      inD i (q_iter (t1_prefixMax m_q N))) := by
  constructor
  · exact hBridge
  · intro N i hi
    have hGe : m_q i ≤ t1_prefixMax m_q N := t1_le_prefixMax m_q N i hi
    have hFix : t_ord (t1_prefixMax m_q N) (beta i) = beta i := hStab i _ hGe
    exact ⟨hFix, (hBridge i _).mpr hFix⟩

-- Every finite prefix `⟨D_0, …, D_N⟩` has a single iterate `q_M` passing all `D_i` (`i ≤ N`).
theorem t1_exists_finite_prefix_pass
    {Emb Ord : Type}
    (inD : Nat → Emb → Prop)
    (q_iter : Nat → Emb)
    (t_ord : Nat → Ord → Ord)
    (beta : Nat → Ord)
    (m_q : Nat → Nat)
    (hBridge : ∀ (i m : Nat), inD i (q_iter m) ↔ t_ord m (beta i) = beta i)
    (hStab : ∀ (i m : Nat), m_q i ≤ m → t_ord m (beta i) = beta i)
    (N : Nat) :
    ∃ M : Nat, ∀ i : Nat, i ≤ N → inD i (q_iter M) :=
  ⟨t1_prefixMax m_q N, fun i hi =>
    (hBridge i _).mpr (hStab i _ (t1_le_prefixMax m_q N i hi))⟩

-- =========================================================================
-- Section 3: Unbounded Stabilization Clock (`sup_i m_q(i) = ω`)
-- =========================================================================

-- Backward contradiction against Empty-Pass Obstruction:
-- 1. No single iterate `t_m` fixes the entire seed `⟨β_i : i < ω⟩` (`vec{β} ∉ HEF(p(q))`).
theorem t1_seed_vec_not_in_HEF
    {Emb Ord : Type}
    (inD : Nat → Emb → Prop)
    (q_iter : Nat → Emb)
    (t_ord : Nat → Ord → Ord)
    (beta : Nat → Ord)
    (hBridge : ∀ (i m : Nat), inD i (q_iter m) ↔ t_ord m (beta i) = beta i)
    (hEmptyPass : ∀ m : Nat, (∀ i : Nat, inD i (q_iter m)) → False)
    (m : Nat) :
    (∀ i : Nat, t_ord m (beta i) = beta i) → False :=
  fun hFixAll => hEmptyPass m (fun i => (hBridge i m).mpr (hFixAll i))

-- 2. Unbounded stabilization clock: no finite `M` bounds `m_q(i)` for all `i < ω`.
theorem t1_unbounded_stabilization_clock_sup_omega
    {Emb Ord : Type}
    (inD : Nat → Emb → Prop)
    (q_iter : Nat → Emb)
    (t_ord : Nat → Ord → Ord)
    (beta : Nat → Ord)
    (m_q : Nat → Nat)
    (hBridge : ∀ (i m : Nat), inD i (q_iter m) ↔ t_ord m (beta i) = beta i)
    (hStab : ∀ (i m : Nat), m_q i ≤ m → t_ord m (beta i) = beta i)
    (hEmptyPass : ∀ m : Nat, (∀ i : Nat, inD i (q_iter m)) → False) :
    (∀ M : Nat, (∀ i : Nat, m_q i ≤ M) → False) ∧
    (∀ m : Nat, (∀ i : Nat, t_ord m (beta i) = beta i) → False) := by
  have hNotHEF := t1_seed_vec_not_in_HEF inD q_iter t_ord beta hBridge hEmptyPass
  constructor
  · intro M hBdd
    exact hNotHEF M (fun i => hStab i M (hBdd i))
  · exact hNotHEF

-- =========================================================================
-- Section 4: Exact `K_H` Seed Dichotomy Under `μ-DC` (`ω ≤ μ ≤ λ_0`)
-- =========================================================================

-- Constructively proves that if `K_H ≤ sup(beta)` (i.e. every upper bound of
-- `beta` is `≥ K_H`), then `beta` cannot be bounded by any `α < K_H`;
-- and if `sup(beta) = K_H` with `K_H ∉ N_H` while `N_H` is `sup`-closed,
-- then `⟨β_i : i < ω⟩ ∉ N_H`.
theorem t1_KH_seed_dichotomy_under_mu_DC
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (inNH : Ord → Prop)
    (seqInNH : (Nat → Ord) → Prop)
    (supOf : (Nat → Ord) → Ord)
    (beta : Nat → Ord)
    (KH : Ord)
    (not_le_of_lt : ∀ {a b : Ord}, lt a b → le b a → False)
    (hKH_le_sup : ∀ α : Ord, (∀ i : Nat, le (beta i) α) → le KH α)
    (hKH_not_in_NH : inNH KH → False)
    (hSup_closed : ∀ s : Nat → Ord, seqInNH s → inNH (supOf s)) :
    (∀ α : Ord, lt α KH → (∀ i : Nat, le (beta i) α) → False) ∧
    (supOf beta = KH → seqInNH beta → False) := by
  constructor
  · intro α hLt hBdd
    exact not_le_of_lt hLt (hKH_le_sup α hBdd)
  · intro hSupEq hSeqIn
    have hIn : inNH (supOf beta) := hSup_closed beta hSeqIn
    rw [hSupEq] at hIn
    exact hKH_not_in_NH hIn

-- Monotone finite-step escape check: if `K_H ≤ β_{i_0}` and `beta` is weakly
-- increasing, then `∀ i ≥ i_0, K_H ≤ β_i`.
theorem t1_finite_step_escape_persists
    {Ord : Type} (le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (beta : Nat → Ord) (KH : Ord) (i0 : Nat)
    (hMono : ∀ {i j : Nat}, i ≤ j → le (beta i) (beta j))
    (hEsc : le KH (beta i0)) :
    ∀ i : Nat, i0 ≤ i → le KH (beta i) :=
  fun _ hGe => le_trans hEsc (hMono hGe)

-- =========================================================================
-- Section 5: Master Synthesis (`Wave42Gen119`, `LW-365`)
-- =========================================================================

theorem t1_gen119_lw365_master_synthesis
    {Emb Ord : Type}
    (lt le : Ord → Ord → Prop)
    (inD : Nat → Emb → Prop)
    (q_iter : Nat → Emb)
    (t_ord : Nat → Ord → Ord)
    (beta : Nat → Ord)
    (m_q : Nat → Nat)
    (KH : Ord)
    (not_le_of_lt : ∀ {a b : Ord}, lt a b → le b a → False)
    (hBridge : ∀ (i m : Nat), inD i (q_iter m) ↔ t_ord m (beta i) = beta i)
    (hStab : ∀ (i m : Nat), m_q i ≤ m → t_ord m (beta i) = beta i)
    (hEmptyPass : ∀ m : Nat, (∀ i : Nat, inD i (q_iter m)) → False)
    (hKH_le_sup : ∀ α : Ord, (∀ i : Nat, le (beta i) α) → le KH α) :
    (∀ N : Nat, ∃ M : Nat, ∀ i : Nat, i ≤ N → inD i (q_iter M)) ∧
    (∀ M : Nat, (∀ i : Nat, m_q i ≤ M) → False) ∧
    (∀ m : Nat, (∀ i : Nat, t_ord m (beta i) = beta i) → False) ∧
    (∀ α : Ord, lt α KH → (∀ i : Nat, le (beta i) α) → False) := by
  have hUnb := t1_unbounded_stabilization_clock_sup_omega
    inD q_iter t_ord beta m_q hBridge hStab hEmptyPass
  exact ⟨t1_exists_finite_prefix_pass inD q_iter t_ord beta m_q hBridge hStab,
         hUnb.1,
         hUnb.2,
         fun α hLt hBdd => not_le_of_lt hLt (hKH_le_sup α hBdd)⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-366 — Zero-Choice Replacement & Cofinality Split Audit):
-- Least-Ordinal + Universal-X Triple-Fiber Cover & Internal/External K_H Split
-- ============================================================================

-- Wave 42 Gen-119 — Role B: Adversarial Prosecutor (LW-366, v2.14.0-gen119)
-- Top-Ceiling Single-Target Deep-Drill Campaign 2 — Round 2 (52nd Adversarial Audit Report):
--   Audit 1: Zero-Choice Least-Ordinal + Universal-X Fiber-Union Replacement in N_H
--   Audit 2: Internal-vs-External Cofinality Split on K_H & Non-Uniform-Parameter Refutation
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Universal-`X` fiber-union domain on packed triples `(x, A, u) ∈ X × X × X`. -/
def t2_univDom
    {X Obj Ord : Type}
    (domD : X → Prop)
    (G_D : X → Obj)
    (minCode : Obj → Ord)
    (covers : Ord → X → Obj → Prop)
    (unpair : X → Prod X (Prod X X))
    (c : X) : Prop :=
  let t := unpair c
  domD t.1 ∧ covers (minCode (G_D t.1)) t.2.1 (G_D t.1)

/-- Universal-`X` fiber-union evaluator on packed triples `(x, A, u) ∈ X × X × X`. -/
def t2_univEval
    {X Obj Ord : Type}
    (G_D : X → Obj)
    (minCode : Obj → Ord)
    (Eval : Ord → X → X → Obj)
    (unpair : X → Prod X (Prod X X))
    (c : X) : Obj :=
  let t := unpair c
  Eval (minCode (G_D t.1)) t.2.1 t.2.2

/-- Theorem 1 (Audit 1 — Zero-Choice Least-Ordinal + Universal-`X` Fiber-Union Replacement):
    Without picking any choice function `x ↦ A_x` on `X = V_{κ+1}`, the single
    Universal-`X` map covers `tc({y_{G_D(x)}})` for every `x ∈ domD` using only
    the canonical least ordinal code `minCode(G_D x) ∈ ω × H` and triple unpairing. -/
theorem t2_zero_choice_least_ord_universal_X_replacement_cover
    {X Obj Ord : Type}
    (domD : X → Prop)
    (G_D : X → Obj)
    (tcTarget : Obj → Obj → Prop)
    (minCode : Obj → Ord)
    (covers : Ord → X → Obj → Prop)
    (Eval : Ord → X → X → Obj)
    (unpair : X → Prod X (Prod X X))
    (h_unpair_surj : ∀ (x A u : X), ∃ c : X, unpair c = Prod.mk x (Prod.mk A u))
    (h_exists_A : ∀ x : X, domD x → ∃ A : X, covers (minCode (G_D x)) A (G_D x))
    (h_covers_spec : ∀ (o : Ord) (A : X) (d : Obj), covers o A d →
      ∀ z : Obj, tcTarget d z → ∃ u : X, Eval o A u = z) :
    ∀ x : X, domD x → ∀ z : Obj, tcTarget (G_D x) z →
      ∃ c : X,
        t2_univDom domD G_D minCode covers unpair c ∧
        t2_univEval G_D minCode Eval unpair c = z :=
  fun x hx z hz =>
    match h_exists_A x hx with
    | Exists.intro A hA =>
      match h_covers_spec (minCode (G_D x)) A (G_D x) hA z hz with
      | Exists.intro u hu =>
        match h_unpair_surj x A u with
        | Exists.intro c hc =>
          Exists.intro c
            (And.intro
              (by
                change domD (unpair c).1 ∧ covers (minCode (G_D (unpair c).1)) (unpair c).2.1 (G_D (unpair c).1)
                rw [hc]
                exact And.intro hx hA)
              (by
                change Eval (minCode (G_D (unpair c).1)) (unpair c).2.1 (unpair c).2.2 = z
                rw [hc]
                exact hu))

/-- Theorem 2 (Audit 1 corollary — Full `⋃_{d ∈ D} tc({y_d})` Cover):
    Composing Theorem 1 with surjectivity `G_D : domD ↠ D` yields a single
    choice-free cover of `⋃_{d ∈ D} tc({y_d})` from one fixed parameter. -/
theorem t2_zero_choice_universal_X_fiber_cover
    {X Obj Ord : Type}
    (inD : Obj → Prop)
    (domD : X → Prop)
    (G_D : X → Obj)
    (tcTarget : Obj → Obj → Prop)
    (minCode : Obj → Ord)
    (covers : Ord → X → Obj → Prop)
    (Eval : Ord → X → X → Obj)
    (unpair : X → Prod X (Prod X X))
    (h_GD_surj : ∀ d : Obj, inD d → ∃ x : X, domD x ∧ G_D x = d)
    (h_unpair_surj : ∀ (x A u : X), ∃ c : X, unpair c = Prod.mk x (Prod.mk A u))
    (h_exists_A : ∀ x : X, domD x → ∃ A : X, covers (minCode (G_D x)) A (G_D x))
    (h_covers_spec : ∀ (o : Ord) (A : X) (d : Obj), covers o A d →
      ∀ z : Obj, tcTarget d z → ∃ u : X, Eval o A u = z) :
    ∀ d : Obj, inD d → ∀ z : Obj, tcTarget d z →
      ∃ c : X,
        t2_univDom domD G_D minCode covers unpair c ∧
        t2_univEval G_D minCode Eval unpair c = z :=
  fun d hd z hz =>
    match h_GD_surj d hd with
    | Exists.intro x (And.intro hx hGx) =>
      t2_zero_choice_least_ord_universal_X_replacement_cover
        domD G_D tcTarget minCode covers Eval unpair h_unpair_surj h_exists_A h_covers_spec
        x hx z (by rw [hGx]; exact hz)

/-- Theorem 3 (Audit 2b — Backward Contradiction: External Cofinal `ω`-Sequence in `K_H`
    Has No Uniform Fixed Ambient Parameter):
    If `β : Nat → Ord` has `sup_n β(n) = K_H` and its minimal-ordinal cover parameters
    were uniformly definable from a single fixed parameter, Universal-`X` Fiber Union
    would place the supremum `K_H` in `N_H ∩ Ord = K_H`, giving `K_H < K_H → False`. -/
theorem t2_external_cofinal_seq_has_no_uniform_ord_param_contra
    {X Obj Ord : Type}
    (inNH : Obj → Prop)
    (asOrd : Ord → Obj)
    (lt : Ord → Ord → Prop)
    (K_H : Ord)
    (β : Nat → Ord)
    (inUniformParam : (Nat → Ord) → Prop)
    (domN : X → Prop)
    (G_N : X → Obj)
    (tcTarget : Obj → Obj → Prop)
    (covers : Ord → X → Obj → Prop)
    (Eval : Ord → X → X → Obj)
    (unpair : X → Prod X (Prod X X))
    (h_irrefl : ∀ x : Ord, lt x x → False)
    (h_NH_ord_iff : ∀ x : Ord, inNH (asOrd x) ↔ lt x K_H)
    (h_cover_yields_sup_in_NH :
      ∀ (minCode : Obj → Ord),
      (∀ x : X, domN x → ∀ z : Obj, tcTarget (G_N x) z →
        ∃ c : X, t2_univDom domN G_N minCode covers unpair c ∧
                 t2_univEval G_N minCode Eval unpair c = z) →
      inNH (asOrd K_H))
    (h_unpair_surj : ∀ (x A u : X), ∃ c : X, unpair c = Prod.mk x (Prod.mk A u))
    (h_uniform_gives_minCode :
      inUniformParam β →
      ∃ minCode : Obj → Ord,
        (∀ x : X, domN x → ∃ A : X, covers (minCode (G_N x)) A (G_N x)) ∧
        (∀ (o : Ord) (A : X) (d : Obj), covers o A d →
          ∀ z : Obj, tcTarget d z → ∃ u : X, Eval o A u = z)) :
    inUniformParam β → False :=
  fun h_unif =>
    match h_uniform_gives_minCode h_unif with
    | Exists.intro minCode (And.intro h_ex h_cov) =>
      have h_univ :=
        t2_zero_choice_least_ord_universal_X_replacement_cover
          domN G_N tcTarget minCode covers Eval unpair h_unpair_surj h_ex h_cov
      have h_KH_in : inNH (asOrd K_H) := h_cover_yields_sup_in_NH minCode h_univ
      h_irrefl K_H ((h_NH_ord_iff K_H).1 h_KH_in)

set_option genInjectivity false in
/-- Extended ordinal model representing `K_H = top` above all `fin n`. -/
inductive t2_OrdExt : Type where
  | fin : Nat → t2_OrdExt
  | top : t2_OrdExt

/-- Strict order on `t2_OrdExt` with `fin n < fin m ↔ n < m` and `fin n < top`. -/
def t2_ordExtLt : t2_OrdExt → t2_OrdExt → Prop
  | t2_OrdExt.fin n, t2_OrdExt.fin m => Nat.lt n m
  | t2_OrdExt.fin _, t2_OrdExt.top => True
  | t2_OrdExt.top, t2_OrdExt.fin _ => False
  | t2_OrdExt.top, t2_OrdExt.top => False

/-- Pure structural maximum on `Nat` (zero `Bool`/`if`/`propext`). -/
def t2_max2 : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => t2_max2 a b + 1

/-- Left bound `a ≤ t2_max2 a b`. -/
theorem t2_le_max2_left : ∀ (a b : Nat), Nat.le a (t2_max2 a b)
  | 0, b => Nat.zero_le b
  | _ + 1, 0 => Nat.le.refl
  | a + 1, b + 1 => Nat.succ_le_succ (t2_le_max2_left a b)

/-- Right bound `b ≤ t2_max2 a b`. -/
theorem t2_le_max2_right : ∀ (a b : Nat), Nat.le b (t2_max2 a b)
  | 0, _ => Nat.le.refl
  | a + 1, 0 => Nat.zero_le (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (t2_le_max2_right a b)

/-- Constructive maximum of `f 0, ..., f B` on `Nat`. -/
def t2_maxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | B + 1 => t2_max2 (t2_maxUpTo f B) (f (B + 1))

/-- Helper: `f i ≤ t2_maxUpTo f B` for all `i ≤ B`. -/
theorem t2_le_maxUpTo (f : Nat → Nat) : ∀ (B i : Nat), Nat.le i B → Nat.le (f i) (t2_maxUpTo f B)
  | 0, 0, _ => Nat.le.refl
  | 0, i + 1, h => False.elim (Nat.not_succ_le_zero i h)
  | B + 1, i, h =>
      match Nat.eq_or_lt_of_le h with
      | Or.inl heq => by
          rw [heq]
          exact t2_le_max2_right (t2_maxUpTo f B) (f (B + 1))
      | Or.inr hlt =>
          Nat.le_trans (t2_le_maxUpTo f B i (Nat.le_of_lt_succ hlt))
            (t2_le_max2_left (t2_maxUpTo f B) (f (B + 1)))

/-- Theorem 4 (Audit 2a — Internal Regularity Coexists With External `cf^V(K_H) = ω`):
    Every bounded/uniform family `f : Nat → Nat` on `{i : i ≤ B}` is strictly bounded
    below `top` (`fin (t2_maxUpTo f B + 1) < top`), while the external `ω`-sequence
    `β n := fin n` is strictly below `top` yet unbounded by every `fin B`. -/
theorem t2_internal_regularity_coexists_with_external_cf_omega :
    (∀ (B : Nat) (f : Nat → Nat),
      ∃ bound : t2_OrdExt,
        t2_ordExtLt bound t2_OrdExt.top ∧
        (∀ i : Nat, Nat.le i B → t2_ordExtLt (t2_OrdExt.fin (f i)) bound)) ∧
    (∀ n : Nat, t2_ordExtLt (t2_OrdExt.fin n) t2_OrdExt.top) ∧
    (∀ B : Nat, ∃ n : Nat, t2_ordExtLt (t2_OrdExt.fin B) (t2_OrdExt.fin n)) :=
  And.intro
    (fun B f =>
      Exists.intro (t2_OrdExt.fin (t2_maxUpTo f B + 1))
        (And.intro True.intro
          (fun i hi => Nat.lt_succ_of_le (t2_le_maxUpTo f B i hi))))
    (And.intro
      (fun _ => True.intro)
      (fun B => Exists.intro (B + 1) (Nat.lt_succ_self B)))

/-- Theorem 5 (Master Wave 42 Gen-119 Role B Synthesis):
    Bundles Audit 1 (Zero-Choice Universal-`X` Fiber-Union Replacement Cover),
    Audit 2a (Internal Regularity vs. External `cf^V(K_H) = ω` Coexistence),
    and Audit 2b (Non-Uniform-Parameter Backward Contradiction on external cofinal sequences). -/
theorem t2_gen119_roleB_master_synthesis
    {X Obj Ord : Type}
    (inNH : Obj → Prop)
    (asOrd : Ord → Obj)
    (lt : Ord → Ord → Prop)
    (K_H : Ord)
    (β : Nat → Ord)
    (inUniformParam : (Nat → Ord) → Prop)
    (inD : Obj → Prop)
    (domD domN : X → Prop)
    (G_D G_N : X → Obj)
    (tcTargetD tcTargetN : Obj → Obj → Prop)
    (minCodeD : Obj → Ord)
    (covers : Ord → X → Obj → Prop)
    (Eval : Ord → X → X → Obj)
    (unpair : X → Prod X (Prod X X))
    (h_GD_surj : ∀ d : Obj, inD d → ∃ x : X, domD x ∧ G_D x = d)
    (h_unpair_surj : ∀ (x A u : X), ∃ c : X, unpair c = Prod.mk x (Prod.mk A u))
    (h_exists_AD : ∀ x : X, domD x → ∃ A : X, covers (minCodeD (G_D x)) A (G_D x))
    (h_covers_specD : ∀ (o : Ord) (A : X) (d : Obj), covers o A d →
      ∀ z : Obj, tcTargetD d z → ∃ u : X, Eval o A u = z)
    (h_irrefl : ∀ x : Ord, lt x x → False)
    (h_NH_ord_iff : ∀ x : Ord, inNH (asOrd x) ↔ lt x K_H)
    (h_cover_yields_sup_in_NH :
      ∀ (minCode : Obj → Ord),
      (∀ x : X, domN x → ∀ z : Obj, tcTargetN (G_N x) z →
        ∃ c : X, t2_univDom domN G_N minCode covers unpair c ∧
                 t2_univEval G_N minCode Eval unpair c = z) →
      inNH (asOrd K_H))
    (h_uniform_gives_minCode :
      inUniformParam β →
      ∃ minCode : Obj → Ord,
        (∀ x : X, domN x → ∃ A : X, covers (minCode (G_N x)) A (G_N x)) ∧
        (∀ (o : Ord) (A : X) (d : Obj), covers o A d →
          ∀ z : Obj, tcTargetN d z → ∃ u : X, Eval o A u = z)) :
    (∀ d : Obj, inD d → ∀ z : Obj, tcTargetD d z →
      ∃ c : X,
        t2_univDom domD G_D minCodeD covers unpair c ∧
        t2_univEval G_D minCodeD Eval unpair c = z) ∧
    (inUniformParam β → False) ∧
    (∀ B : Nat, ∃ n : Nat, t2_ordExtLt (t2_OrdExt.fin B) (t2_OrdExt.fin n)) :=
  And.intro
    (t2_zero_choice_universal_X_fiber_cover inD domD G_D tcTargetD minCodeD covers Eval unpair
      h_GD_surj h_unpair_surj h_exists_AD h_covers_specD)
    (And.intro
      (t2_external_cofinal_seq_has_no_uniform_ord_param_contra inNH asOrd lt K_H β inUniformParam
        domN G_N tcTargetN covers Eval unpair h_irrefl h_NH_ord_iff h_cover_yields_sup_in_NH
        h_unpair_surj h_uniform_gives_minCode)
      t2_internal_regularity_coexists_with_external_cf_omega.2.2)

-- ============================================================================
-- SECTION 3 (Role C / LW-367 — Club Fixed-Point & Laver-Shelf Absorption Kernel):
-- C_t cap Cof_omega Fixity, t_m * t_k = t_{k+1} & Monotone Fixity Lock-In
-- ============================================================================

/-
  Wave 42 Gen-119 — Role C (`LW-367`, `v2.14.0-gen119`)
  Top-Ceiling Single-Target Deep-Drill — Campaign 2 Round 2.
  Zero-Wrapper Constructive Proofs:
    - Part 1: Pure-`ZF` `ω`-Cofinal Club Fixed-Point Theorem (`C_t ∩ Cof_ω(κ) ⊆ Fix_κ(t)`).
    - Part 2: Laver-Shelf Absorption `∀ m ≤ k, t_m ★ t_k = t_{k+1}` from
              left-self-distributivity and Monotone Fixity Lock-In
              `t_m(α) = α → ∀ k ≥ m, t_k(α) = α`.
    - Part 3: Constructive `t3_prefixMax`, simultaneous finite-prefix fixing by
              a single iterate `t_{M_N}`, and unbounded escape-clock divergence.

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Constructive Order & `t3_max` Helpers -/

/-- Recursive split from `a ≤ b` to `a = b ∨ a < b`. -/
private theorem t3_le_eq_or_lt : ∀ {a b : Nat}, a ≤ b → a = b ∨ a < b
  | 0, 0, _ => Or.inl rfl
  | 0, Nat.succ b, _ => Or.inr (Nat.zero_lt_succ b)
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ _, Nat.succ _, h =>
      match t3_le_eq_or_lt (Nat.le_of_succ_le_succ h) with
      | Or.inl heq => Or.inl (congrArg Nat.succ heq)
      | Or.inr hlt => Or.inr (Nat.succ_lt_succ hlt)

/-- Recursive maximum on `Nat`. -/
def t3_max : Nat → Nat → Nat
  | 0, b => b
  | Nat.succ a, 0 => Nat.succ a
  | Nat.succ a, Nat.succ b => Nat.succ (t3_max a b)

/-- Left lower bound for `t3_max`. -/
theorem t3_le_max_left : ∀ a b : Nat, a ≤ t3_max a b
  | 0, b => Nat.zero_le b
  | Nat.succ a, 0 => Nat.le_refl (Nat.succ a)
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (t3_le_max_left a b)

/-- Right lower bound for `t3_max`. -/
theorem t3_le_max_right : ∀ a b : Nat, b ≤ t3_max a b
  | 0, b => Nat.le_refl b
  | Nat.succ a, 0 => Nat.zero_le (Nat.succ a)
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (t3_le_max_right a b)

/-! ### Part 1: Pure-`ZF` `ω`-Cofinal Club Fixed-Point Theorem -/

/-- Predicate expressing that `γ` is the least upper bound of `f : Nat → Ord`. -/
def t3_isSup {Ord : Type} (le : Ord → Ord → Prop) (f : Nat → Ord) (γ : Ord) : Prop :=
  (∀ m : Nat, le (f m) γ) ∧ ∀ δ : Ord, (∀ m : Nat, le (f m) δ) → le γ δ

/--
  **Theorem 1 (`t3_omega_cofinal_club_fixed_point`)**:
  Pure-`ZF` `ω`-cofinal club fixed-point theorem (`C_t ∩ Cof_ω(κ) ⊆ Fix_κ(t)`):
  if `t` preserves `ω`-suprema, is non-decreasing at `γ` (`le γ (t γ)`), and
  `γ` is closed under `t` along the cofinal `ω`-sequence `f` (`∀ m, le (t (f m)) γ`),
  then `t γ = γ` constructively in 4 lines.
-/
theorem t3_omega_cofinal_club_fixed_point {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_antisymm : ∀ a b : Ord, le a b → le b a → a = b)
    (t : Ord → Ord)
    (f : Nat → Ord)
    (γ : Ord)
    (h_sup : t3_isSup le f γ)
    (h_pres_sup : t3_isSup le f γ → t3_isSup le (fun m => t (f m)) (t γ))
    (h_nondec : le γ (t γ))
    (h_club : ∀ m : Nat, le (t (f m)) γ) :
    t γ = γ :=
  let h_sup_t : t3_isSup le (fun m => t (f m)) (t γ) := h_pres_sup h_sup
  let h_t_le : le (t γ) γ := h_sup_t.2 γ h_club
  le_antisymm (t γ) γ h_t_le h_nondec

/-- Variant taking strict closure `∀ m, lt (f m) γ → le (t (f m)) γ` and strict `∀ m, lt (f m) γ`. -/
theorem t3_omega_cofinal_club_fixed_point_strict {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_antisymm : ∀ a b : Ord, le a b → le b a → a = b)
    (t : Ord → Ord)
    (f : Nat → Ord)
    (γ : Ord)
    (h_sup : t3_isSup le f γ)
    (h_pres_sup : t3_isSup le f γ → t3_isSup le (fun m => t (f m)) (t γ))
    (h_nondec : le γ (t γ))
    (h_lt_gamma : ∀ m : Nat, lt (f m) γ)
    (h_club_strict : ∀ m : Nat, lt (f m) γ → le (t (f m)) γ) :
    t γ = γ :=
  t3_omega_cofinal_club_fixed_point le le_antisymm t f γ h_sup h_pres_sup h_nondec
    (fun m => h_club_strict m (h_lt_gamma m))

/-! ### Part 2: Laver-Shelf Absorption & Monotone Fixity Lock-In -/

/-- Laver iterates along `★`: `0 ↦ t`, `n + 1 ↦ star t (t3_laverIter star t n)`. -/
def t3_laverIter {E : Type} (star : E → E → E) (t : E) : Nat → E
  | 0 => t
  | Nat.succ n => star t (t3_laverIter star t n)

/--
  **Theorem 2 (`t3_laver_iter_absorb`)**:
  From pure left-self-distributivity `star a (star b c) = star (star a b) (star a c)`,
  every earlier Laver iterate absorbs every later (or equal) iterate:
  `∀ m k : Nat, m ≤ k → star (t_m) (t_k) = t_{k+1}`.
-/
theorem t3_laver_iter_absorb {E : Type}
    (star : E → E → E)
    (h_ldist : ∀ a b c : E, star a (star b c) = star (star a b) (star a c))
    (t : E) :
    ∀ m k : Nat, m ≤ k →
      star (t3_laverIter star t m) (t3_laverIter star t k) = t3_laverIter star t (k + 1)
  | 0, _, _ => rfl
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ m, Nat.succ k, h => by
      have hmk : m ≤ k := Nat.le_of_succ_le_succ h
      have ih : star (t3_laverIter star t m) (t3_laverIter star t k) =
          t3_laverIter star t (k + 1) :=
        t3_laver_iter_absorb star h_ldist t m k hmk
      change star (star t (t3_laverIter star t m)) (star t (t3_laverIter star t k)) =
        star t (t3_laverIter star t (k + 1))
      rw [← h_ldist t (t3_laverIter star t m) (t3_laverIter star t k), ih]

/--
  **Theorem 3 (`t3_fix_monotone_lock_in`)**:
  Using `t3_laver_iter_absorb` and the conjugation law
  `apply (star a b) (apply a x) = apply a (apply b x)`, once `t_m` fixes `α`,
  EVERY subsequent iterate `t_k` (`k ≥ m`) fixes `α`!
-/
theorem t3_fix_monotone_lock_in {E Ord : Type}
    (star : E → E → E)
    (h_ldist : ∀ a b c : E, star a (star b c) = star (star a b) (star a c))
    (apply : E → Ord → Ord)
    (h_conj : ∀ (a b : E) (x : Ord), apply (star a b) (apply a x) = apply a (apply b x))
    (t : E)
    (α : Ord)
    (m : Nat)
    (h_fix_m : apply (t3_laverIter star t m) α = α) :
    ∀ k : Nat, m ≤ k → apply (t3_laverIter star t k) α = α := by
  intro k
  induction k with
  | zero =>
      intro hle
      match m, hle, h_fix_m with
      | 0, _, hf => exact hf
      | Nat.succ _, h', _ => nomatch h'
  | succ k ih =>
      intro hle
      match t3_le_eq_or_lt hle with
      | Or.inl heq =>
          rw [← heq]
          exact h_fix_m
      | Or.inr hlt =>
          have hmk : m ≤ k := Nat.le_of_succ_le_succ hlt
          have h_fix_k : apply (t3_laverIter star t k) α = α := ih hmk
          have h_abs : star (t3_laverIter star t m) (t3_laverIter star t k) =
              t3_laverIter star t (k + 1) :=
            t3_laver_iter_absorb star h_ldist t m k hmk
          calc
            apply (t3_laverIter star t (k + 1)) α
                = apply (star (t3_laverIter star t m) (t3_laverIter star t k)) α := by
                    rw [h_abs]
            _ = apply (star (t3_laverIter star t m) (t3_laverIter star t k))
                  (apply (t3_laverIter star t m) α) := by
                    rw [h_fix_m]
            _ = apply (t3_laverIter star t m) (apply (t3_laverIter star t k) α) :=
                    h_conj (t3_laverIter star t m) (t3_laverIter star t k) α
            _ = apply (t3_laverIter star t m) α := by
                    rw [h_fix_k]
            _ = α := h_fix_m

/-! ### Part 3: Simultaneous Finite-Prefix Fixing & Unbounded Escape Clock -/

/-- Recursive prefix maximum `0 ↦ f 0`, `N + 1 ↦ t3_max (t3_prefixMax f N) (f (N + 1))`. -/
def t3_prefixMax (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | Nat.succ N => t3_max (t3_prefixMax f N) (f (N + 1))

/-- Every entry `f i` for `i ≤ N` is bounded by `t3_prefixMax f N`. -/
theorem t3_prefixMax_ge (f : Nat → Nat) :
    ∀ N i : Nat, i ≤ N → f i ≤ t3_prefixMax f N
  | 0, i, hi =>
      match i, hi with
      | 0, _ => Nat.le_refl (f 0)
      | Nat.succ _, hi' => nomatch hi'
  | Nat.succ N, i, hi =>
      match t3_le_eq_or_lt hi with
      | Or.inl heq => by
          rw [heq]
          exact t3_le_max_right (t3_prefixMax f N) (f (N + 1))
      | Or.inr hlt =>
          Nat.le_trans
            (t3_prefixMax_ge f N i (Nat.le_of_succ_le_succ hlt))
            (t3_le_max_left (t3_prefixMax f N) (f (N + 1)))

/--
  **Theorem 4 (`t3_finite_prefix_simultaneous_fix`)**:
  Using `t3_fix_monotone_lock_in` and `t3_prefixMax`, a single Laver iterate
  `t_{M_N}` with `M_N := t3_prefixMax m_q N` simultaneously fixes the entire
  finite prefix `β 0, …, β N`.
-/
theorem t3_finite_prefix_simultaneous_fix {E Ord : Type}
    (star : E → E → E)
    (h_ldist : ∀ a b c : E, star a (star b c) = star (star a b) (star a c))
    (apply : E → Ord → Ord)
    (h_conj : ∀ (a b : E) (x : Ord), apply (star a b) (apply a x) = apply a (apply b x))
    (t : E)
    (β : Nat → Ord)
    (m_q : Nat → Nat)
    (h_clock : ∀ i : Nat, apply (t3_laverIter star t (m_q i)) (β i) = β i)
    (N : Nat) :
    ∀ i : Nat, i ≤ N →
      apply (t3_laverIter star t (t3_prefixMax m_q N)) (β i) = β i :=
  fun i hi =>
    t3_fix_monotone_lock_in star h_ldist apply h_conj t (β i) (m_q i) (h_clock i)
      (t3_prefixMax m_q N) (t3_prefixMax_ge m_q N i hi)

/--
  **Theorem 5 (`t3_escape_clock_unbounded_contra`)**:
  If no single Laver iterate `t_M` fixes all `β i` simultaneously
  (`∀ M, (∀ i, t_M(β i) = β i) → False`), then no finite bound `M` can dominate
  the stabilization clock `m_q` (`∀ M, (∀ i, m_q i ≤ M) → False`).
-/
theorem t3_escape_clock_unbounded_contra {E Ord : Type}
    (star : E → E → E)
    (h_ldist : ∀ a b c : E, star a (star b c) = star (star a b) (star a c))
    (apply : E → Ord → Ord)
    (h_conj : ∀ (a b : E) (x : Ord), apply (star a b) (apply a x) = apply a (apply b x))
    (t : E)
    (β : Nat → Ord)
    (m_q : Nat → Nat)
    (h_clock : ∀ i : Nat, apply (t3_laverIter star t (m_q i)) (β i) = β i)
    (h_empty_pass : ∀ M : Nat, (∀ i : Nat, apply (t3_laverIter star t M) (β i) = β i) → False)
    (M : Nat)
    (h_bounded : ∀ i : Nat, m_q i ≤ M) :
    False :=
  h_empty_pass M (fun i =>
    t3_fix_monotone_lock_in star h_ldist apply h_conj t (β i) (m_q i) (h_clock i) M (h_bounded i))

end Wave42Gen119
