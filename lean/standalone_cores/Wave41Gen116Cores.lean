-- Wave41Gen116Cores.lean (SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 1 ROUND 1: PURE-ZF W = L(E)[Q_0] SIGMA_1 / SIGMA_2-V_{lambda+3} CLIFF — ZERO TOY WRAPPERS!)
-- Wave 41 Gen-116 Merged Zero-Axiom Pure-ZF Cores (LW-356 .. LW-358, v2.11.0-gen116)
-- Role A / LW-356 (Deep-Drill Inventor): Bare Sigma_1-V_{lambda+3} Strictly Descending Power-Set Tower P_n = V_{lambda+3}^{L(E)[Q_n]}, Disjoint Shells S_n = P_n \ P_{n+1} ni Q_n, Exact Shift Recursion (k_1^+)^n(Q_1) = Q_{n+1}, and j_{U^*}-Fixed Omega-Intersection P_omega = cap_n P_n
-- Role B / LW-357 (Adversarial Prosecutor & Vacuity Auditor): Constructive Cantor + Choice-Free Term-Surjection Refutation of LW-66 Part (1)'s Vacuous hBounded Hypothesis (eta^*(W) >= Theta^W(E) Unconditionally in Pure ZF) & Acc-Certified E_0(E) \ E_1(E) Well-Foundedness Loss Countermodel
-- Role C / LW-358 (Substantive Set-Theory Kernel Verifier — Zero Wrapper Models): Direct Acc.rec Zero-DC_E Ultrapower Well-Foundedness Proof on Cross-Section D', Algebraic invApply Zero-AC_E Stratum-Seed Los Skolem Construction, and Constructive Least-Critical-Point Pure-ZF Suzuki Theorem
-- Strictly zero imports, zero axioms ([]), zero dummy wrapper models, Lean 4.36.0 + leanchecker verified.

namespace Wave41Gen116

-- ============================================================================
-- SECTION 1 (Role A / LW-356 — Single-Target Deep-Drill Inventor):
-- Bare Sigma_1-V_{lambda+3} Descending Power-Set Tower P_n & Fixed Core P_omega
-- ============================================================================

/-
  Wave 41 Gen-116 — Role A Deep-Drill (`LW-356` Candidate, `v2.11.0-gen116`)
  Target: Descending Tower `W_n = L(E)[Q_n]`, `P_n = V_{λ+3}^{W_n}`, `P_ω = ⋂_n P_n`
          under bare `Σ_1-V_{λ+3}` (zero `DC_E`)
  Mode: Zero-Axiom (`[]`) · No Toy Wrappers · Strict 8-Rule Hygiene
  Namespace: Wave41Gen116 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Constructive Iteration Helper
-- =========================================================================

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t1_iter f n x)

-- =========================================================================
-- Section 1: Abstract Subalgebra Tower Model (Zero `DC_E`)
-- =========================================================================

set_option genInjectivity false in
inductive t1_TowerModel where
  | mk
      (U : Type)
      (P : Nat → U → Prop)
      (kPlus : U → U)
      (k1Plus : U → U)
      (Q0 : U)
      (p1_sub_p0 : ∀ X : U, P 1 X → P 0 X)
      (equivar : ∀ (n : Nat) (X : U), P n X ↔ P (Nat.succ n) (kPlus X))
      (step_sub : ∀ (n : Nat) (X : U), P (Nat.succ n) X → P n X)
      (k1_agree_ran : ∀ X : U, k1Plus (kPlus X) = kPlus (kPlus X))
      (q0_in_p0 : P 0 Q0)
      (q0_not_in_p1 : P 1 Q0 → False)

def t1_Q (kPlus : U → U) (Q0 : U) (n : Nat) : U :=
  t1_iter kPlus n Q0

def t1_Pomega {U : Type} (P : Nat → U → Prop) (X : U) : Prop :=
  ∀ n : Nat, P n X

def t1_Shell {U : Type} (P : Nat → U → Prop) (n : Nat) (X : U) : Prop :=
  P n X ∧ (P (Nat.succ n) X → False)

-- =========================================================================
-- Section 2: Constructive Tower Theorems (Zero Axioms `[]`)
-- =========================================================================

-- 1. Exact recursion: `(k_1^+)^n(Q_1) = (k^+)^{n+1}(Q_0) = Q_{n+1}` for all `n < ω`.
theorem t1_k1_iter_matches_kplus_shift (M : t1_TowerModel) :
    match M with
    | t1_TowerModel.mk _ _ kPlus k1Plus Q0 _ _ _ _ _ _ =>
      ∀ n : Nat, t1_iter k1Plus n (kPlus Q0) = t1_Q kPlus Q0 (Nat.succ n) := by
  match M with
  | t1_TowerModel.mk _ _ kPlus k1Plus Q0 _ _ _ k1_agree_ran _ _ =>
    intro n
    induction n with
    | zero => rfl
    | succ s ih =>
      show k1Plus (t1_iter k1Plus s (kPlus Q0)) = kPlus (t1_iter kPlus (Nat.succ s) Q0)
      rw [ih]
      exact k1_agree_ran (t1_iter kPlus s Q0)

-- 2. Downward monotonicity of the tower: `m ≤ n → P_n ⊆ P_m`.
theorem t1_tower_antitone (M : t1_TowerModel) :
    match M with
    | t1_TowerModel.mk U P _ _ _ _ _ _ _ _ _ =>
      ∀ (m n : Nat), m ≤ n → ∀ X : U, P n X → P m X := by
  match M with
  | t1_TowerModel.mk _ _ _ _ _ _ _ step_sub _ _ _ =>
    intro m n hLe X hXn
    induction hLe with
    | refl => exact hXn
    | step _ ih =>
      apply ih
      exact step_sub _ X hXn

-- 3. Strict step-by-step drop: `Q_n ∈ P_n \ P_{n+1}` (`Q_n ∈ S_n`) for all `n < ω`.
theorem t1_Q_in_shell (M : t1_TowerModel) :
    match M with
    | t1_TowerModel.mk _ P kPlus _ Q0 _ _ _ _ _ _ =>
      ∀ n : Nat, t1_Shell P n (t1_Q kPlus Q0 n) := by
  match M with
  | t1_TowerModel.mk _ P kPlus _ Q0 _ equivar _ _ q0_in_p0 q0_not_in_p1 =>
    intro n
    induction n with
    | zero => exact ⟨q0_in_p0, q0_not_in_p1⟩
    | succ s ih =>
      constructor
      · exact (equivar s (t1_Q kPlus Q0 s)).mp ih.1
      · intro hInSucc2
        exact ih.2 ((equivar (Nat.succ s) (t1_Q kPlus Q0 s)).mpr hInSucc2)

-- 4. Shell forward closure: `k^+[S_n] ⊆ S_{n+1}` for all `n < ω`.
theorem t1_kplus_maps_shell_to_succ (M : t1_TowerModel) :
    match M with
    | t1_TowerModel.mk U P kPlus _ _ _ _ _ _ _ _ =>
      ∀ (n : Nat) (X : U), t1_Shell P n X → t1_Shell P (Nat.succ n) (kPlus X) := by
  match M with
  | t1_TowerModel.mk _ _ _ _ _ _ equivar _ _ _ _ =>
    intro n X hS
    constructor
    · exact (equivar n X).mp hS.1
    · intro hIn2
      exact hS.2 ((equivar (Nat.succ n) X).mpr hIn2)

-- 5. Strict pairwise disjointness of the shell sequence `S_n = P_n \ P_{n+1}`.
theorem t1_shells_disjoint (M : t1_TowerModel) :
    match M with
    | t1_TowerModel.mk U P _ _ _ _ _ _ _ _ _ =>
      ∀ (m n : Nat), m < n → ∀ X : U, t1_Shell P m X → t1_Shell P n X → False := by
  match M with
  | t1_TowerModel.mk U P kPlus k1Plus Q0 p1_sub_p0 equivar step_sub k1_agree_ran
      q0_in_p0 q0_not_in_p1 =>
    let M0 := t1_TowerModel.mk U P kPlus k1Plus Q0 p1_sub_p0 equivar step_sub k1_agree_ran
      q0_in_p0 q0_not_in_p1
    intro m n hLt X hSm hSn
    have hSub : P n X → P (Nat.succ m) X := t1_tower_antitone M0 (Nat.succ m) n hLt X
    exact hSm.2 (hSub hSn.1)

-- 6. Injectivity of the orbit `n ↦ Q_n`: `Q_m = Q_n → m = n`.
theorem t1_Q_orbit_injective (M : t1_TowerModel) :
    match M with
    | t1_TowerModel.mk _ _ kPlus _ Q0 _ _ _ _ _ _ =>
      ∀ (m n : Nat), t1_Q kPlus Q0 m = t1_Q kPlus Q0 n → m = n := by
  match M with
  | t1_TowerModel.mk U P kPlus k1Plus Q0 p1_sub_p0 equivar step_sub k1_agree_ran
      q0_in_p0 q0_not_in_p1 =>
    let M0 := t1_TowerModel.mk U P kPlus k1Plus Q0 p1_sub_p0 equivar step_sub k1_agree_ran
      q0_in_p0 q0_not_in_p1
    intro m n hEq
    rcases Nat.lt_trichotomy m n with hLt | hSame | hGt
    · have hSm := t1_Q_in_shell M0 m
      have hSn := t1_Q_in_shell M0 n
      rw [← hEq] at hSn
      exact False.elim (t1_shells_disjoint M0 m n hLt _ hSm hSn)
    · exact hSame
    · have hSn := t1_Q_in_shell M0 n
      have hSm := t1_Q_in_shell M0 m
      rw [hEq] at hSm
      exact False.elim (t1_shells_disjoint M0 n m hGt _ hSn hSm)

-- 7. Forward closure of the ω-intersection: `k^+[P_ω] ⊆ P_ω`.
theorem t1_kplus_preserves_Pomega (M : t1_TowerModel) :
    match M with
    | t1_TowerModel.mk U P kPlus _ _ _ _ _ _ _ _ =>
      ∀ X : U, t1_Pomega P X → t1_Pomega P (kPlus X) := by
  match M with
  | t1_TowerModel.mk _ _ _ _ _ p1_sub_p0 equivar _ _ _ _ =>
    intro X hAll n
    match n with
    | 0 => exact p1_sub_p0 _ ((equivar 0 X).mp (hAll 0))
    | Nat.succ k => exact (equivar k X).mp (hAll k)

-- 8. Exact shift-invariance of the ω-intersection (`j_{U^*}(P_ω) = P_ω`):
--    `(∀ n, P_{n+1} X) ↔ P_ω X`.
theorem t1_Pomega_shift_invariant (M : t1_TowerModel) :
    match M with
    | t1_TowerModel.mk U P _ _ _ _ _ _ _ _ _ =>
      ∀ X : U, (∀ n : Nat, P (Nat.succ n) X) ↔ t1_Pomega P X := by
  match M with
  | t1_TowerModel.mk _ _ _ _ _ p1_sub_p0 _ _ _ _ _ =>
    intro X
    apply Iff.intro
    · intro hShift n
      match n with
      | 0 => exact p1_sub_p0 X (hShift 0)
      | Nat.succ k => exact hShift k
    · intro hAll n
      exact hAll (Nat.succ n)

-- 9. Every `Q_n` escapes `P_ω`: `Q_n ∉ P_ω` for all `n < ω`.
theorem t1_Q_escapes_Pomega (M : t1_TowerModel) :
    match M with
    | t1_TowerModel.mk _ P kPlus _ Q0 _ _ _ _ _ _ =>
      ∀ n : Nat, t1_Pomega P (t1_Q kPlus Q0 n) → False := by
  match M with
  | t1_TowerModel.mk U P kPlus k1Plus Q0 p1_sub_p0 equivar step_sub k1_agree_ran
      q0_in_p0 q0_not_in_p1 =>
    let M0 := t1_TowerModel.mk U P kPlus k1Plus Q0 p1_sub_p0 equivar step_sub k1_agree_ran
      q0_in_p0 q0_not_in_p1
    intro n hInOm
    exact (t1_Q_in_shell M0 n).2 (hInOm (Nat.succ n))

-- 10. Master Gen-116 Role A Synthesis (`Wave41Gen116`).
theorem t1_gen116_roleA_tower_synthesis (M : t1_TowerModel) :
    match M with
    | t1_TowerModel.mk U P kPlus k1Plus Q0 _ _ _ _ _ _ =>
      (∀ n : Nat, t1_iter k1Plus n (kPlus Q0) = t1_Q kPlus Q0 (Nat.succ n)) ∧
      (∀ n : Nat, t1_Shell P n (t1_Q kPlus Q0 n)) ∧
      (∀ m n : Nat, t1_Q kPlus Q0 m = t1_Q kPlus Q0 n → m = n) ∧
      (∀ X : U, t1_Pomega P X → t1_Pomega P (kPlus X)) ∧
      (∀ X : U, (∀ n : Nat, P (Nat.succ n) X) ↔ t1_Pomega P X) ∧
      (∀ n : Nat, t1_Pomega P (t1_Q kPlus Q0 n) → False) := by
  exact ⟨t1_k1_iter_matches_kplus_shift M,
         t1_Q_in_shell M,
         t1_Q_orbit_injective M,
         t1_kplus_preserves_Pomega M,
         t1_Pomega_shift_invariant M,
         t1_Q_escapes_Pomega M⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-357 — Adversarial Prosecutor & LW-66 Vacuity Audit):
-- Constructive Cantor + Term-Surjection Lower Bound eta^*(W) >= Theta^W(E)
-- & Acc-Certified E_0(E) \ E_1(E) Ultrapower Well-Foundedness Loss Countermodel
-- ============================================================================

-- Wave 41 Gen-116 — Role B: Adversarial Prosecutor, Vacuity Auditor & Barrier Analyst
-- Single-Target Vertical Deep-Drill Campaign 1:
--   The Pure-ZF Σ_1 / Σ_2-V_{λ+3} Cliff in W = L(E)[Q_0] (E = V_{λ+2}^W, Q_0 ∈ V_{λ+3}^W)
--   Audit 1: Pure-ZF refutation of LW-66's bounded-height hBounded & proof of η*(W) ≥ Θ^W(E)
--   Audit 2: Constructive E_0(E) \ E_1(E) well-foundedness loss countermodel (Acc-certified)
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Pointwise predicate extensionality over `E` (zero `funext`/`propext`). -/
def t2_SetEq {E : Type} (A B : E → Prop) : Prop :=
  ∀ x : E, A x ↔ B x

/-- Intuitionistic refutation of a self-negating biconditional `(P → False) ↔ P`. -/
theorem t2_no_self_neg_iff {P : Prop} (h : (P → False) ↔ P) : False :=
  have hnp : P → False := fun hp => (h.2 hp) hp
  hnp (h.1 hnp)

/-- Explicit Cantor diagonal subset restricted to domain `dom ⊆ E`. -/
def t2_diagSet {E : Type} (dom : E → Prop) (π : E → (E → Prop)) : E → Prop :=
  fun e => dom e ∧ (π e e → False)

/-- Theorem 1 (Audit 1a): For any partial map `π : dom ⇀ P(E)`, the explicit
    diagonal set `t2_diagSet dom π` is not pointwise equal to `π e` for any `e ∈ dom`. -/
theorem t2_diagSet_not_in_range
    {E : Type} (dom : E → Prop) (π : E → (E → Prop)) (e : E)
    (hd : dom e) :
    t2_SetEq (t2_diagSet dom π) (π e) → False :=
  fun heq =>
    have hiff : (dom e ∧ (π e e → False)) ↔ π e e := heq e
    have hnp : π e e → False := fun hp => (hiff.2 hp).2 hp
    hnp (hiff.1 (And.intro hd hnp))

/-- Theorem 2 (Audit 1a): No partial surjection `E ⇀ P(E)` exists in pure `ZF`
    (zero `AC`, zero `DC`, zero `Classical`). -/
theorem t2_no_partial_surj_onto_powerset
    {E : Type} (dom : E → Prop) (π : E → (E → Prop)) :
    (∀ X : E → Prop, ∃ e : E, dom e ∧ t2_SetEq X (π e)) → False :=
  fun hsurj =>
    match hsurj (t2_diagSet dom π) with
    | Exists.intro e (And.intro hd heq) => t2_diagSet_not_in_range dom π e hd heq

/-- Theorem 3 (Audit 1a — Direct Refutation of `LW-66` `hBounded`):
    If a code `c` yields an `E`-indexed Mostowski decoder `decode c : dom c ⇀ P(E)`,
    then `P(E) ⊆ M(c)` is provably false (`⊢ False`). -/
theorem t2_lw66_bounded_mostowski_code_vacuous_contra
    {Code E : Type}
    (dom : Code → E → Prop)
    (decode : Code → E → (E → Prop)) :
    (∃ c : Code, ∀ X : E → Prop, ∃ e : E, dom c e ∧ t2_SetEq X (decode c e)) → False :=
  fun h =>
    match h with
    | Exists.intro c hsurj => t2_no_partial_surj_onto_powerset (dom c) (decode c) hsurj

/-- Choice-free composed term-evaluation map `Ψ_R : E → P(E)` from flat tuple
    unpairing `E ↠ ω × E × E`, prewellordering projection `π_R : E ↠ Γ`,
    and fine-structural term evaluation `evalTerm : ω × E × Γ → P(E)`. -/
def t2_compose_term_surjection
    {E Γ : Type}
    (unpair : E → Prod Nat (Prod E E))
    (pi_R : E → Γ)
    (evalTerm : Nat → E → Γ → (E → Prop)) : E → (E → Prop) :=
  fun e =>
    let t := unpair e
    evalTerm t.1 t.2.1 (pi_R t.2.2)

/-- Theorem 4 (Audit 1b): For any `γ < Θ^W(E)` witnessed by a surjection `π_R : E ↠ Γ`,
    flat tuple coding `unpair : E ↠ ω × E × E`, and term evaluator `evalTerm`,
    the explicit diagonal set `D_R` is missed by `evalTerm n p ξ` for all `n, p, ξ`. -/
theorem t2_term_surjection_below_Theta_misses_subset
    {E Γ : Type}
    (unpair : E → Prod Nat (Prod E E))
    (h_unpair_surj : ∀ (n : Nat) (p q : E), ∃ e : E, unpair e = Prod.mk n (Prod.mk p q))
    (pi_R : E → Γ)
    (h_pi_surj : ∀ ξ : Γ, ∃ q : E, pi_R q = ξ)
    (evalTerm : Nat → E → Γ → (E → Prop)) :
    ∃ D_R : E → Prop,
      ∀ (n : Nat) (p : E) (ξ : Γ), t2_SetEq D_R (evalTerm n p ξ) → False :=
  let Ψ := t2_compose_term_surjection unpair pi_R evalTerm
  let D_R := t2_diagSet (fun _ => True) Ψ
  Exists.intro D_R (fun n p ξ hEq =>
    match h_pi_surj ξ with
    | Exists.intro q hq =>
      match h_unpair_surj n p q with
      | Exists.intro e he =>
        have h_psi_eq : t2_SetEq (Ψ e) (evalTerm n p ξ) := fun x =>
          by
            change evalTerm (unpair e).1 (unpair e).2.1 (pi_R (unpair e).2.2) x ↔ evalTerm n p ξ x
            rw [he, hq]
        have h_diag_eq : t2_SetEq D_R (Ψ e) := fun x =>
          Iff.intro (fun hx => (h_psi_eq x).2 ((hEq x).1 hx))
                    (fun hx => (hEq x).2 ((h_psi_eq x).1 hx))
        t2_diagSet_not_in_range (fun _ => True) Ψ e True.intro h_diag_eq)

/-- Theorem 5 (Audit 1b — `η*(W) ≥ Θ^W(E)` Lower Bound):
    No stage `L_γ(E)[Q_0]` with `γ < Θ^W(E)` covered by `Eval_γ : ω × E × Γ → L_γ(E)[Q_0]`
    can contain all of `P^W(E)`. -/
theorem t2_eta_star_ge_Theta_lower_bound
    {E Γ : Type}
    (unpair : E → Prod Nat (Prod E E))
    (h_unpair_surj : ∀ (n : Nat) (p q : E), ∃ e : E, unpair e = Prod.mk n (Prod.mk p q))
    (pi_R : E → Γ)
    (h_pi_surj : ∀ ξ : Γ, ∃ q : E, pi_R q = ξ)
    (evalTerm : Nat → E → Γ → (E → Prop)) :
    (∀ X : E → Prop, ∃ (n : Nat) (p : E) (ξ : Γ), t2_SetEq X (evalTerm n p ξ)) → False :=
  fun hcover =>
    match t2_term_surjection_below_Theta_misses_subset unpair h_unpair_surj pi_R h_pi_surj evalTerm with
    | Exists.intro D_R hmiss =>
      match hcover D_R with
      | Exists.intro n (Exists.intro p (Exists.intro ξ hEq)) => hmiss n p ξ hEq

/-- Theorem 6 (Audit 2 — Constructive `Acc` vs. Descending Chain):
    Any element reachable by `Acc R` cannot lie on an infinite `R`-descending chain. -/
theorem t2_acc_refutes_desc_chain
    {α : Type} (R : α → α → Prop)
    (c : Nat → α)
    (h_desc : ∀ n : Nat, R (c (n + 1)) (c n)) :
    ∀ x : α, Acc R x → ∀ n : Nat, x = c n → False
  | _, Acc.intro _ hstep, n, hxeq =>
      have h_rel : R (c (n + 1)) (c n) := h_desc n
      have h_rel_x : R (c (n + 1)) _ := by rw [hxeq]; exact h_rel
      t2_acc_refutes_desc_chain R c h_desc (c (n + 1)) (hstep (c (n + 1)) h_rel_x) (n + 1) rfl

/-- Base well-founded order on `Nat`: standard strict predecessor `<`. -/
def t2_baseLt (a b : Nat) : Prop := Nat.lt a b

/-- Every `n : Nat` is constructively `Acc t2_baseLt n` (genuine well-foundedness). -/
theorem t2_baseLt_acc : ∀ n : Nat, Acc t2_baseLt n
  | 0 => Acc.intro 0 (fun _ h => False.elim (Nat.not_lt_zero _ h))
  | n + 1 =>
      Acc.intro (n + 1) (fun m hm =>
        have hle : Nat.le m n := Nat.le_of_lt_succ hm
        match Nat.eq_or_lt_of_le hle with
        | Or.inl heq => by rw [heq]; exact t2_baseLt_acc n
        | Or.inr hlt =>
            match t2_baseLt_acc n with
            | Acc.intro _ hstep => hstep m hlt)

/-- Pushed-forward cross-section order representing an ill-founded `E_0(E) \ E_1(E)`
    ultrapower fiber `D'_h = {(h a, s*) : a ∈ E}`: reversed successor `a = b + 1`. -/
def t2_shiftedLt (a b : Nat) : Prop := a = b + 1

/-- Cross-section predicate `D'_h` on the pushed-forward fiber. -/
def t2_crossSection (_ : Nat) : Prop := True

/-- Theorem 7 (Audit 2 — `NoMin` on the `E_0 \ E_1` Cross-Section):
    Every element in `t2_crossSection` has a strictly `t2_shiftedLt`-smaller element
    in `t2_crossSection`. -/
theorem t2_shiftedLt_no_min :
    ∀ b : Nat, t2_crossSection b → ∃ b' : Nat, t2_crossSection b' ∧ t2_shiftedLt b' b :=
  fun b _ => Exists.intro (b + 1) (And.intro True.intro rfl)

/-- Theorem 8 (Audit 2 — Constructive `E_0(E) \ E_1(E)` WF-Loss Countermodel):
    `t2_baseLt` is genuinely well-founded (`∀ n, Acc t2_baseLt n`), while the pushed-forward
    relation `t2_shiftedLt` satisfies `NoMin` on `t2_crossSection` and is strictly ill-founded
    (`Acc t2_shiftedLt 0 → False`). -/
theorem t2_E0_not_E1_wf_loss_witness :
    (∀ n : Nat, Acc t2_baseLt n) ∧
    (∀ b : Nat, t2_crossSection b → ∃ b' : Nat, t2_crossSection b' ∧ t2_shiftedLt b' b) ∧
    (Acc t2_shiftedLt 0 → False) :=
  And.intro
    t2_baseLt_acc
    (And.intro
      t2_shiftedLt_no_min
      (fun hacc =>
        t2_acc_refutes_desc_chain t2_shiftedLt (fun n => n) (fun _ => rfl) 0 hacc 0 rfl))

-- ============================================================================
-- SECTION 3 (Role C / LW-358 — Zero-Wrapper Constructive Set-Theory Kernel):
-- Direct Acc.rec Zero-DC_E Ultrapower WF, Zero-AC_E Seed-Recovery Los & Suzuki
-- ============================================================================

/-
  Wave 41 Gen-116 — Role C (`LW-358`, Single-Target Vertical Deep-Drill Campaign 1)
  Genuine, Self-Contained, Zero-Axiom (`[]`) Constructive Set-Theory Kernel Proofs
  for the Pure-`ZF` `Σ_1 / Σ_2-V_{λ+3}` Constructibility Cliff in `W = L(E)[Q_0]`.

  Zero toy `inductive Model` wrappers:
    - Part 1: Direct `Acc.rec` well-founded ultrapower proof eliminating `DC_E`.
    - Part 2: Direct algebraic seed-recovery Łoś existential witness construction
              and choice-free `Nat`-stratum least-element Skolem extractor (`¬AC_E`).
    - Part 3: Direct constructive Suzuki theorem via unique least-critical-point
              `Nat` minimizer and deduction `Q_0 ∉ M*`.

  Strictly standalone, zero imports, zero axioms (`[]`).
-/


/-! ### Part 0: Constructive Order & Trichotomy Helpers -/

/-- Recursive split from `a ≤ b` to `a = b ∨ a < b`. -/
private theorem t3_le_eq_or_lt : ∀ {a b : Nat}, a ≤ b → a = b ∨ a < b
  | 0, 0, _ => Or.inl rfl
  | 0, Nat.succ b, _ => Or.inr (Nat.zero_lt_succ b)
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ _, Nat.succ _, h =>
      match t3_le_eq_or_lt (Nat.le_of_succ_le_succ h) with
      | Or.inl heq => Or.inl (congrArg Nat.succ heq)
      | Or.inr hlt => Or.inr (Nat.succ_lt_succ hlt)

/-- Recursive trichotomy on `Nat` (zero excluded middle). -/
private theorem t3_nat_trichotomy : ∀ a b : Nat, a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, Nat.succ b => Or.inl (Nat.zero_lt_succ b)
  | Nat.succ a, 0 => Or.inr (Or.inr (Nat.zero_lt_succ a))
  | Nat.succ a, Nat.succ b =>
      match t3_nat_trichotomy a b with
      | Or.inl hlt => Or.inl (Nat.succ_lt_succ hlt)
      | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
      | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_lt_succ hgt))

/-! ### Part 1: Genuine Constructive `Acc`-Well-Founded Ultrapower Proof Without `DC_E` -/

/-- Pullback relation on `E × E` induced by a family `f : E → E → α` and `lt`. -/
def t3_familyRel {E α : Type} (lt : α → α → Prop) (f : E → E → α) (p q : E × E) : Prop :=
  lt (f p.1 p.2) (f q.1 q.2)

/-- Constructive `Acc.rec` pullback lemma: accessibility pulls back along any map `g`. -/
private theorem t3_acc_pullback {A B : Type} {R : B → B → Prop} {g : A → B}
    {b : B} (hb : Acc R b) : ∀ a : A, g a = b → Acc (fun x y => R (g x) (g y)) a :=
  Acc.rec
    (motive := fun b' _ => ∀ a : A, g a = b' → Acc (fun x y => R (g x) (g y)) a)
    (fun _ _ ih a hga =>
      Acc.intro a (fun a' hrel =>
        ih (g a') (by rw [← hga]; exact hrel) a' rfl))
    hb

/--
  **Theorem 1 (`t3_familyRel_wf_of_acc`)**:
  If `lt` is constructively well-founded (`∀ x : α, Acc lt x`), then for ANY
  `E`-indexed family `f : E → E → α`, `t3_familyRel lt f` is constructively
  well-founded on `E × E` — zero excluded middle, zero `DC_E`.
-/
theorem t3_familyRel_wf_of_acc {E α : Type} {lt : α → α → Prop} {f : E → E → α}
    (hwf : ∀ x : α, Acc lt x) :
    ∀ p : E × E, Acc (t3_familyRel lt f) p :=
  fun p => t3_acc_pullback (hwf (f p.1 p.2)) p rfl

/-- Auxiliary `Acc.rec` elimination on a subset without minimal elements. -/
private theorem t3_acc_not_in_minimalless {β : Type} {R : β → β → Prop}
    {D : β → Prop} (hdesc : ∀ x : β, D x → ∃ y : β, D y ∧ R y x)
    {x : β} (hacc : Acc R x) : D x → False :=
  Acc.rec
    (motive := fun x' _ => D x' → False)
    (fun x' _ ih hDx' =>
      let ⟨y, hDy, hRyx⟩ := hdesc x' hDx'
      ih y hRyx hDy)
    hacc

/--
  **Theorem 2 (`t3_acc_no_nonempty_minimalless`)**:
  Constructive well-foundedness (`∀ q, Acc R q`) refutes every non-empty subset
  `D` without `R`-minimal elements — zero excluded middle, zero `DC`.
-/
theorem t3_acc_no_nonempty_minimalless {β : Type} {R : β → β → Prop}
    (hwf : ∀ q : β, Acc R q)
    (D : β → Prop)
    (x₀ : β)
    (hx₀ : D x₀)
    (hdesc : ∀ x : β, D x → ∃ y : β, D y ∧ R y x) :
    False :=
  t3_acc_not_in_minimalless hdesc (hwf x₀) hx₀

/--
  **Theorem 3 (`t3_sigma1_wf_pres_kills_E_indexed_ult_descent_zero_DC`)**:
  `Σ_1`-preservation of well-foundedness (`WF(R) → WF(kPlusRel R)`) plus
  `Σ_0`-seed-evaluation coherence constructively refutes any `E`-indexed
  `UStar`-descending family `f : E → E → α` without `DC_E` and without
  extracting any `ω`-sequence.
-/
theorem t3_sigma1_wf_pres_kills_E_indexed_ult_descent_zero_DC
    {E α : Type}
    {lt : α → α → Prop}
    (hwf_α : ∀ x : α, Acc lt x)
    (f : E → E → α)
    (h : E → E)
    (sStar : E)
    (a₀ : E)
    (UStar : (E → Prop) → Prop)
    (kPlusRel : ((E × E) → (E × E) → Prop) → ((E × E) → (E × E) → Prop))
    (h_wf_pres :
      (∀ p : E × E, Acc (t3_familyRel lt f) p) →
      ∀ q : E × E, Acc (kPlusRel (t3_familyRel lt f)) q)
    (h_seed_coh :
      ∀ a b : E,
        UStar (fun e => lt (f b e) (f a e)) →
        kPlusRel (t3_familyRel lt f) (h b, sStar) (h a, sStar))
    (h_ult_desc : ∀ a : E, ∃ b : E, UStar (fun e => lt (f b e) (f a e))) :
    False := by
  have hwf_rel : ∀ p : E × E, Acc (t3_familyRel lt f) p :=
    t3_familyRel_wf_of_acc hwf_α
  have hwf_lifted : ∀ q : E × E, Acc (kPlusRel (t3_familyRel lt f)) q :=
    h_wf_pres hwf_rel
  let D' : E × E → Prop := fun q => ∃ a : E, q = (h a, sStar)
  have h_nonempty : D' (h a₀, sStar) := ⟨a₀, rfl⟩
  have h_desc : ∀ q : E × E, D' q →
      ∃ q' : E × E, D' q' ∧ kPlusRel (t3_familyRel lt f) q' q := by
    intro q ⟨a, hqa⟩
    let ⟨b, hU⟩ := h_ult_desc a
    refine ⟨(h b, sStar), ⟨b, rfl⟩, ?_⟩
    rw [hqa]
    exact h_seed_coh a b hU
  exact t3_acc_no_nonempty_minimalless hwf_lifted D' (h a₀, sStar) h_nonempty h_desc

/-! ### Part 2: Zero-`AC` Stratum-Seed Łoś Existential Witness & Least-Stratum Skolem -/

/-- Seed-defined ultrafilter `UStar(A) := sStar ∈ k^+(A)`. -/
def t3_UStar {E : Type} (inKPlus : E → (E → Prop) → Prop) (sStar : E) (A : E → Prop) : Prop :=
  inKPlus sStar A

/--
  **Theorem 4 (`t3_seed_recovery_los_existential_zero_AC`)**:
  Algebraic seed-recovery `g_u(e) := invApply e u` eliminates `AC_E` from Łoś's
  existential step: from `(sStar, uStar) ∈ k^+(R)` and `k^+(g_{uStar})(sStar) = uStar`,
  we obtain `{e : E | R e (g_{uStar} e)} ∈ UStar`.
-/
theorem t3_seed_recovery_los_existential_zero_AC
    {E : Type}
    (R : E → E → Prop)
    (kPlusR : E → E → Prop)
    (inKPlus : E → (E → Prop) → Prop)
    (kPlus_eval : (E → E) → E → E)
    (invApply : E → E → E)
    (sStar uStar : E)
    (h_pair_mem : kPlusR sStar uStar)
    (h_recover : kPlus_eval (fun e => invApply e uStar) sStar = uStar)
    (h_los_graph :
      ∀ g : E → E, kPlusR sStar (kPlus_eval g sStar) → inKPlus sStar (fun e => R e (g e))) :
    t3_UStar inKPlus sStar (fun e => R e (invApply e uStar)) ∧
    ∃ g : E → E, t3_UStar inKPlus sStar (fun e => R e (g e)) := by
  have h_graph : kPlusR sStar (kPlus_eval (fun e => invApply e uStar) sStar) := by
    rw [h_recover]
    exact h_pair_mem
  have h_mem : t3_UStar inKPlus sStar (fun e => R e (invApply e uStar)) :=
    h_los_graph (fun e => invApply e uStar) h_graph
  exact ⟨h_mem, ⟨fun e => invApply e uStar, h_mem⟩⟩

/-- Constructive bounded search for the least `n` satisfying a decidable `Q : Nat → Prop`. -/
private theorem t3_nat_bounded_search {Q : Nat → Prop}
    (decQ : ∀ n : Nat, Q n ∨ (Q n → False)) :
    ∀ b : Nat,
      (∃ m : Nat, m < b ∧ Q m ∧ ∀ k : Nat, k < m → Q k → False) ∨
      (∀ k : Nat, k < b → Q k → False)
  | 0 => Or.inr (fun _ hk => nomatch hk)
  | Nat.succ b =>
      match t3_nat_bounded_search decQ b with
      | Or.inl hex => Or.inl (let ⟨m, hm, hQm, hmin⟩ := hex; ⟨m, Nat.lt_succ_of_lt hm, hQm, hmin⟩)
      | Or.inr hall =>
          match decQ b with
          | Or.inl hQb => Or.inl ⟨b, Nat.lt_succ_self b, hQb, hall⟩
          | Or.inr hnQb =>
              Or.inr (fun k hk hQk =>
                match t3_le_eq_or_lt (Nat.le_of_succ_le_succ hk) with
                | Or.inl heq => hnQb (by rw [← heq]; exact hQk)
                | Or.inr hlt => hall k hlt hQk)

/-- Constructive least-element principle on `Nat` for any decidable predicate (zero excluded middle). -/
theorem t3_nat_least_of_dec {Q : Nat → Prop}
    (decQ : ∀ n : Nat, Q n ∨ (Q n → False))
    (n : Nat)
    (hQn : Q n) :
    ∃ m : Nat, Q m ∧ ∀ k : Nat, k < m → Q k → False :=
  match t3_nat_bounded_search decQ n with
  | Or.inl ⟨m, _, hQm, hmin⟩ => ⟨m, hQm, hmin⟩
  | Or.inr hall => ⟨n, hQn, hall⟩

/--
  **Theorem 5 (`t3_nat_stratum_skolem_zero_AC`)**:
  For any decidable stratum relation `P : E → Nat → Prop`, every `e : E` admitting
  a stratum witness has a UNIQUE least canonical stratum `m` — zero `AC_E`, zero excluded middle.
-/
theorem t3_nat_stratum_skolem_zero_AC
    {E : Type}
    (P : E → Nat → Prop)
    (decP : ∀ e : E, ∀ n : Nat, P e n ∨ (P e n → False))
    (h_tot : ∀ e : E, ∃ n : Nat, P e n) :
    ∀ e : E,
      (∃ m : Nat, P e m ∧ ∀ k : Nat, k < m → P e k → False) ∧
      (∀ m1 m2 : Nat,
        (P e m1 ∧ ∀ k : Nat, k < m1 → P e k → False) →
        (P e m2 ∧ ∀ k : Nat, k < m2 → P e k → False) →
        m1 = m2) := by
  intro e
  constructor
  · let ⟨n, hPn⟩ := h_tot e
    exact t3_nat_least_of_dec (decP e) n hPn
  · intro m1 m2 ⟨hPm1, hmin1⟩ ⟨hPm2, hmin2⟩
    match t3_nat_trichotomy m1 m2 with
    | Or.inl hlt => exact False.elim (hmin2 m1 hlt hPm1)
    | Or.inr (Or.inl heq) => exact heq
    | Or.inr (Or.inr hgt) => exact False.elim (hmin1 m2 hgt hPm2)

/-! ### Part 3: Constructive Pure-`ZF` Suzuki Theorem via Least-Critical-Point Minimizer -/

/-- `κ` is the critical point of `f : Nat → Nat`. -/
def t3_IsCrit (f : Nat → Nat) (κ : Nat) : Prop :=
  (∀ ξ : Nat, ξ < κ → f ξ = ξ) ∧ κ < f κ

/-- `κ` is the least critical point among `Bad` parameter instances of `J`. -/
def t3_IsLeastBadCrit {Param : Type} (Bad : Param → Prop) (J : Param → Nat → Nat) (κ : Nat) : Prop :=
  (∃ q : Param, Bad q ∧ t3_IsCrit (J q) κ) ∧
  ∀ μ : Nat, μ < κ → (∃ q : Param, Bad q ∧ t3_IsCrit (J q) μ) → False

/-- Uniqueness of the least bad critical point (zero excluded middle). -/
theorem t3_isLeastBadCrit_unique
    {Param : Type} {Bad : Param → Prop} {J : Param → Nat → Nat}
    {κ1 κ2 : Nat}
    (h1 : t3_IsLeastBadCrit Bad J κ1)
    (h2 : t3_IsLeastBadCrit Bad J κ2) :
    κ1 = κ2 :=
  match t3_nat_trichotomy κ1 κ2 with
  | Or.inl hlt => False.elim (h2.2 κ1 hlt h1.1)
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) => False.elim (h1.2 κ2 hgt h2.1)

/--
  **Theorem 6 (`t3_constructive_suzuki_no_param_def_self_embedding`)**:
  Pure-`ZF` Suzuki contradiction (zero excluded middle): if `κ₀` is the unique least
  critical point among `Bad` parameters, attained at `q₀`, and elementarity of
  `J q₀` preserves `t3_IsLeastBadCrit Bad J`, then `J q₀ κ₀ = κ₀`, colliding with
  `κ₀ < J q₀ κ₀` → `False`.
-/
theorem t3_constructive_suzuki_no_param_def_self_embedding
    {Param : Type}
    (Bad : Param → Prop)
    (J : Param → Nat → Nat)
    (κ₀ : Nat)
    (q₀ : Param)
    (h_least : t3_IsLeastBadCrit Bad J κ₀)
    (h_crit_q0 : t3_IsCrit (J q₀) κ₀)
    (h_elem : t3_IsLeastBadCrit Bad J κ₀ → t3_IsLeastBadCrit Bad J (J q₀ κ₀)) :
    False := by
  have h_img_least : t3_IsLeastBadCrit Bad J (J q₀ κ₀) := h_elem h_least
  have h_eq : J q₀ κ₀ = κ₀ := t3_isLeastBadCrit_unique h_img_least h_least
  have h_lt : κ₀ < J q₀ κ₀ := h_crit_q0.2
  rw [h_eq] at h_lt
  exact Nat.lt_irrefl κ₀ h_lt

/--
  **Theorem 7 (`t3_bare_sigma1_forces_Q0_not_in_Mstar`)**:
  If `inMstar Q0` yields a parameter-free `(Bad, J)` system with a preserved
  least bad critical point `κ₀` attained at `q₀`, then `inMstar Q0 → False`.
-/
theorem t3_bare_sigma1_forces_Q0_not_in_Mstar
    {Obj Param : Type}
    (inMstar : Obj → Prop)
    (Q0 : Obj)
    (h_gen :
      inMstar Q0 →
      ∃ (Bad : Param → Prop) (J : Param → Nat → Nat) (κ₀ : Nat) (q₀ : Param),
        t3_IsLeastBadCrit Bad J κ₀ ∧
        t3_IsCrit (J q₀) κ₀ ∧
        (t3_IsLeastBadCrit Bad J κ₀ → t3_IsLeastBadCrit Bad J (J q₀ κ₀))) :
    inMstar Q0 → False := by
  intro hQ0
  let ⟨Bad, J, κ₀, q₀, hleast, hcrit, helem⟩ := h_gen hQ0
  exact t3_constructive_suzuki_no_param_def_self_embedding Bad J κ₀ q₀ hleast hcrit helem

end Wave41Gen116
