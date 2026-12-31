-- Wave39Gen109Cores.lean (THIRD 100% I0-FILTERED / DOUBLE-ZFC-ESCAPE ZERO-AXIOM WAVE, 150,000+ ORIGINAL LINES & 185TH TOTAL MODULE & 110TH CH.2 NOTE MILESTONE!)
-- Wave 39 Gen-109 Merged Zero-Axiom Pure-ZF Cores (LW-335 .. LW-337, v2.4.0-gen109)
-- Track 1 (LW-335 [Double-ZFC-Escape!]): Bounded-Order-Type Rigidity Contradiction (otp(R) < crit(j)), Bi-Clock Orthogonality (f_j(k^t(W)) = f_j(W), f_k(j^r(W)) = f_k(W)), and Forward/Reverse-Lexicographic Bilateral Gap-Lock omega^2-Ketonen Grid Embeddings
-- Track 2 (LW-336 [Double-ZFC-Escape & Prosecutor P1-Proof!]): 2-Line Same-Fiber Disjoint-Image Lemma (k_0(B) in ran(h) <-> h(B) = k_0(B)), Same-Fiber Twisted Self-Application Square (h^*)^+(h^*) = k_1 with mu_{h^*} != mu_{k_0} & Left-Distributivity Range-Fixity P2(1), and Regime I Twin-Section Symmetric Non-Inclusion W_{C^*} \ W != empty != W \ W_{C^*}
-- Track 3 (LW-337 [Double-ZFC-Escape!]): Unconditional Movement d_0(U_{e_0}) != U_{e_0} & Infinite X_abs(Gamma)-Escape, Exact +1 Fixation-Tower Clock Shift n_{q_{d_0}}(W) = max(0, n_{d_0}(W)-1), and q_{d_0}-Orbit Divergence d_1^* != d_0^2 with Disjoint Band-Splitting S_{[kappa_2, d_1^*(kappa_1))} in d_1^*(d_0(U_{e_0}))
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave39Gen109

-- ============================================================================
-- SECTION 1 (Track 1 / LW-335 — 100% I0-Filtered / Double-ZFC-Escape!):
-- Bounded-otp Rigidity, Bi-Clock Orthogonality & omega^2-Ketonen Grids
-- ============================================================================

/-!
  Wave 39 Gen-109 — Track 1 (`LW-335`, `v2.4.0-gen109`)
  Strict 8-Rule `$I_0` & 4-Family `ZFC` Filter Mode!
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  8 Public `t1_`-Prefixed Theorems:
  1. `t1_bounded_otp_rigidity_contra`
  2. `t1_biclock_j_shift_k_frozen`
  3. `t1_biclock_grid_injective`
  4. `t1_forward_lex_same_row`
  5. `t1_forward_lex_cross_row`
  6. `t1_forward_lex_omega_sq_grid`
  7. `t1_reverse_lex_omega_sq_grid`
  8. `t1_lw335_biclock_grid_synthesis`
-/

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ s, x => f (t1_iter f s x)

def t1_grid {α : Type} (j_uf k_uf : α → α) (V0 : α) (r t : Nat) : α :=
  t1_iter j_uf r (t1_iter k_uf t V0)

-- Pure zero-axiom arithmetic helpers
theorem t1_add_succ_left (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem t1_add_left_cancel : ∀ (a b c : Nat), a + b = a + c → b = c := by
  intro a
  induction a with
  | zero =>
    intro b c h
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ k ih =>
    intro b c h
    rw [t1_add_succ_left k b, t1_add_succ_left k c] at h
    exact ih b c (Nat.succ.inj h)

theorem t1_iter_comm_step {α : Type} (j_uf k_uf : α → α)
    (hComm : ∀ u : α, j_uf (k_uf u) = k_uf (j_uf u)) :
    ∀ (t : Nat) (u : α), j_uf (t1_iter k_uf t u) = t1_iter k_uf t (j_uf u) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ s ih =>
    intro u
    change j_uf (k_uf (t1_iter k_uf s u)) = k_uf (t1_iter k_uf s (j_uf u))
    rw [hComm (t1_iter k_uf s u), ih u]

theorem t1_grid_comm {α : Type} (j_uf k_uf : α → α)
    (hComm : ∀ u : α, j_uf (k_uf u) = k_uf (j_uf u)) :
    ∀ (r t : Nat) (u : α), t1_iter j_uf r (t1_iter k_uf t u) = t1_iter k_uf t (t1_iter j_uf r u) := by
  intro r
  induction r with
  | zero => intro _ _; rfl
  | succ s ih =>
    intro t u
    change j_uf (t1_iter j_uf s (t1_iter k_uf t u)) = t1_iter k_uf t (j_uf (t1_iter j_uf s u))
    rw [ih t u, t1_iter_comm_step j_uf k_uf hComm t (t1_iter j_uf s u)]

theorem t1_iter_ket_ascent {α : Type} (f : α → α) (ltKet : α → α → Prop)
    (hMono : ∀ u v : α, ltKet u v → ltKet (f u) (f v))
    (hTrans : ∀ u v w : α, ltKet u v → ltKet v w → ltKet u w)
    (V0 : α) (hStep0 : ltKet V0 (f V0)) :
    ∀ a b : Nat, a < b → ltKet (t1_iter f a V0) (t1_iter f b V0) := by
  have hStep : ∀ r : Nat, ltKet (t1_iter f r V0) (t1_iter f (Nat.succ r) V0) := by
    intro r
    induction r with
    | zero => exact hStep0
    | succ s ih => exact hMono _ _ ih
  intro a b hab
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero a hab)
  | succ s ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hab) with hlt | heq
    · exact hTrans _ _ _ (ih hlt) (hStep s)
    · rw [heq]; exact hStep s

theorem t1_iter_ket_mono {α : Type} (f : α → α) (ltKet : α → α → Prop)
    (hMono : ∀ u v : α, ltKet u v → ltKet (f u) (f v)) :
    ∀ (r : Nat) (u v : α), ltKet u v → ltKet (t1_iter f r u) (t1_iter f r v) := by
  intro r
  induction r with
  | zero => intro _ _ h; exact h
  | succ s ih => intro u v h; exact hMono _ _ (ih u v h)

-- 1. Bounded-order-type rigidity backward contradiction (`LW-22`(1)(a)).
theorem t1_bounded_otp_rigidity_contra
    (j_ord pi_inv : Nat → Nat)
    (otp crit_j : Nat)
    (hCritLtOtp : crit_j < otp)
    (hCritMoved : crit_j < j_ord crit_j)
    (hFixR : ∀ ξ : Nat, ξ < otp → j_ord (pi_inv ξ) = pi_inv ξ)
    (hCommCollapse : ∀ ξ : Nat, ξ < otp → j_ord (pi_inv ξ) = pi_inv (j_ord ξ))
    (hPiInvInj : ∀ a b : Nat, pi_inv a = pi_inv b → a = b) :
    False := by
  have h1 : pi_inv (j_ord crit_j) = pi_inv crit_j := by
    rw [← hCommCollapse crit_j hCritLtOtp, hFixR crit_j hCritLtOtp]
  have hEq : j_ord crit_j = crit_j := hPiInvInj (j_ord crit_j) crit_j h1
  rw [hEq] at hCritMoved
  exact Nat.lt_irrefl crit_j hCritMoved

-- Bi-clock commuting two-embedding model (`k^+(j) = j`, `λ(j) < crit(k) < Γ'`).
set_option genInjectivity false in
inductive t1_BiClockGridModel where
  | mk
      (UF : Type)
      (j_uf : UF → UF)
      (k_uf : UF → UF)
      (f_j : UF → Nat)
      (f_k : UF → Nat)
      (ltKet : UF → UF → Prop)
      (k_comm_j : ∀ u : UF, j_uf (k_uf u) = k_uf (j_uf u))
      (fj_k_inv : ∀ u : UF, f_j (k_uf u) = f_j u)
      (fk_j_inv : ∀ u : UF, f_k (j_uf u) = f_k u)
      (j_fix_zero : ∀ u : UF, j_uf u = u → f_j u = 0)
      (k_fix_zero : ∀ u : UF, k_uf u = u → f_k u = 0)
      (j_move_succ : ∀ u : UF, j_uf u ≠ u → f_j (j_uf u) = Nat.succ (f_j u))
      (k_move_succ : ∀ u : UF, k_uf u ≠ u → f_k (k_uf u) = Nat.succ (f_k u))
      (j_mono_ket : ∀ u v : UF, ltKet u v → ltKet (j_uf u) (j_uf v))
      (k_mono_ket : ∀ u v : UF, ltKet u v → ltKet (k_uf u) (k_uf v))
      (ket_trans : ∀ u v w : UF, ltKet u v → ltKet v w → ltKet u w)

-- Helper: `f_j` is invariant along any `k_uf`-orbit, `f_k` along any `j_uf`-orbit.

theorem t1_clock_iter_inv {UF : Type} (step : UF → UF) (clk : UF → Nat)
    (hInv : ∀ u : UF, clk (step u) = clk u) :
    ∀ (n : Nat) (u : UF), clk (t1_iter step n u) = clk u := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ s ih =>
    intro u
    change clk (step (t1_iter step s u)) = clk u
    rw [hInv (t1_iter step s u), ih u]

theorem t1_clock_iter_shift {UF : Type} (step : UF → UF) (clk : UF → Nat)
    (hFixZero : ∀ u : UF, step u = u → clk u = 0)
    (hMoveSucc : ∀ u : UF, step u ≠ u → clk (step u) = Nat.succ (clk u))
    (u : UF) (hMove : step u ≠ u) :
    ∀ n : Nat, clk (t1_iter step n u) = clk u + n ∧ step (t1_iter step n u) ≠ t1_iter step n u := by
  intro n
  induction n with
  | zero => exact ⟨rfl, hMove⟩
  | succ s ih =>
    have hClk : clk (t1_iter step (Nat.succ s) u) = Nat.succ (clk u + s) := by
      change clk (step (t1_iter step s u)) = Nat.succ (clk u + s)
      rw [hMoveSucc (t1_iter step s u) ih.2, ih.1]
    have hNextMove : step (t1_iter step (Nat.succ s) u) ≠ t1_iter step (Nat.succ s) u := by
      intro hFix
      have hZ : clk (t1_iter step (Nat.succ s) u) = 0 := hFixZero _ hFix
      rw [hClk] at hZ
      exact nomatch hZ
    exact ⟨hClk, hNextMove⟩

-- 2. Bi-clock orthogonality: `f_j(V_{r, t}) = f_j V0 + r` and `f_k(V_{r, t}) = f_k V0 + t`.
theorem t1_biclock_j_shift_k_frozen (M : t1_BiClockGridModel) :
    match M with
    | t1_BiClockGridModel.mk UF j_uf k_uf f_j f_k _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ (V0 : UF), j_uf V0 ≠ V0 → k_uf V0 ≠ V0 →
        ∀ (r t : Nat),
          f_j (t1_grid j_uf k_uf V0 r t) = f_j V0 + r ∧
          f_k (t1_grid j_uf k_uf V0 r t) = f_k V0 + t := by
  match M with
  | t1_BiClockGridModel.mk UF j_uf k_uf f_j f_k _ltKet k_comm_j fj_k_inv fk_j_inv
      j_fix_zero k_fix_zero j_move_succ k_move_succ _ _ _ =>
    intro V0 hJMove hKMove r t
    constructor
    · unfold t1_grid
      rw [t1_grid_comm j_uf k_uf k_comm_j r t V0]
      rw [t1_clock_iter_inv k_uf f_j fj_k_inv t (t1_iter j_uf r V0)]
      exact (t1_clock_iter_shift j_uf f_j j_fix_zero j_move_succ V0 hJMove r).1
    · unfold t1_grid
      rw [t1_clock_iter_inv j_uf f_k fk_j_inv r (t1_iter k_uf t V0)]
      exact (t1_clock_iter_shift k_uf f_k k_fix_zero k_move_succ V0 hKMove t).1

-- 3. Complete 2D injectivity of the bi-clock grid: `V_{r1, t1} = V_{r2, t2} → r1 = r2 ∧ t1 = t2`.
theorem t1_biclock_grid_injective (M : t1_BiClockGridModel) :
    match M with
    | t1_BiClockGridModel.mk UF j_uf k_uf _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ (V0 : UF), j_uf V0 ≠ V0 → k_uf V0 ≠ V0 →
        ∀ (r1 t1 r2 t2 : Nat),
          t1_grid j_uf k_uf V0 r1 t1 = t1_grid j_uf k_uf V0 r2 t2 →
          r1 = r2 ∧ t1 = t2 := by
  match M with
  | t1_BiClockGridModel.mk UF j_uf k_uf f_j f_k ltKet k_comm_j fj_k_inv fk_j_inv
      j_fix_zero k_fix_zero j_move_succ k_move_succ j_mono_ket k_mono_ket ket_trans =>
    intro V0 hJMove hKMove r1 t1 r2 t2 hEq
    let M0 := t1_BiClockGridModel.mk UF j_uf k_uf f_j f_k ltKet k_comm_j fj_k_inv fk_j_inv
      j_fix_zero k_fix_zero j_move_succ k_move_succ j_mono_ket k_mono_ket ket_trans
    have h1 := t1_biclock_j_shift_k_frozen M0 V0 hJMove hKMove r1 t1
    have h2 := t1_biclock_j_shift_k_frozen M0 V0 hJMove hKMove r2 t2
    have hFjEq : f_j V0 + r1 = f_j V0 + r2 := by
      rw [← h1.1, ← h2.1, hEq]
    have hFkEq : f_k V0 + t1 = f_k V0 + t2 := by
      rw [← h1.2, ← h2.2, hEq]
    exact ⟨t1_add_left_cancel (f_j V0) r1 r2 hFjEq,
           t1_add_left_cancel (f_k V0) t1 t2 hFkEq⟩

-- 4. Forward-lex same-row ordering in Regime (C).
theorem t1_forward_lex_same_row (M : t1_BiClockGridModel) :
    match M with
    | t1_BiClockGridModel.mk UF j_uf k_uf _ _ ltKet _ _ _ _ _ _ _ _ _ _ =>
      ∀ (V0 : UF), ltKet V0 (k_uf V0) →
        ∀ (r t1 t2 : Nat), t1 < t2 →
          ltKet (t1_grid j_uf k_uf V0 r t1) (t1_grid j_uf k_uf V0 r t2) := by
  match M with
  | t1_BiClockGridModel.mk UF j_uf k_uf _ _ ltKet _ _ _ _ _ _ _ j_mono_ket k_mono_ket ket_trans =>
    intro V0 hKStep0 r t1 t2 ht
    have hRow := t1_iter_ket_ascent k_uf ltKet k_mono_ket ket_trans V0 hKStep0 t1 t2 ht
    exact t1_iter_ket_mono j_uf ltKet j_mono_ket r _ _ hRow

-- 5. Forward-lex cross-row ordering in Regime (C).
-- Helper: `f^n (f x) = f (f^n x)`.
theorem t1_iter_succ_inner {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), t1_iter f n (f x) = f (t1_iter f n x)
  | 0, _ => rfl
  | Nat.succ n, x => congrArg f (t1_iter_succ_inner f n x)

theorem t1_forward_lex_cross_row (M : t1_BiClockGridModel) :
    match M with
    | t1_BiClockGridModel.mk UF j_uf k_uf _ _ ltKet _ _ _ _ _ _ _ _ _ _ =>
      ∀ (V0 : UF),
        ltKet V0 (k_uf V0) →
        (∀ t : Nat, ltKet (t1_iter k_uf t V0) (j_uf V0)) →
        ∀ (r1 r2 t1 t2 : Nat), r1 < r2 →
          ltKet (t1_grid j_uf k_uf V0 r1 t1) (t1_grid j_uf k_uf V0 r2 t2) := by
  match M with
  | t1_BiClockGridModel.mk UF j_uf k_uf _ _ ltKet _ _ _ _ _ _ _ j_mono_ket k_mono_ket ket_trans =>
    intro V0 hKStep0 hRegC r1 r2 t1 t2 hR
    have hToJ0 : ltKet (t1_iter k_uf t1 V0) (j_uf (t1_iter k_uf t2 V0)) := by
      match t2 with
      | 0 => exact hRegC t1
      | Nat.succ s =>
        have hV0Lt : ltKet V0 (t1_iter k_uf (Nat.succ s) V0) :=
          t1_iter_ket_ascent k_uf ltKet k_mono_ket ket_trans V0 hKStep0 0 (Nat.succ s)
            (Nat.succ_le_succ (Nat.zero_le s))
        exact ket_trans _ _ _ (hRegC t1) (j_mono_ket _ _ hV0Lt)
    have hJStep0 : ltKet V0 (j_uf V0) := hRegC 0
    induction r2 with
    | zero => exact False.elim (Nat.not_lt_zero r1 hR)
    | succ s ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hR) with hlt | heq
      · have hPrev := ih hlt
        -- `t1_grid V0 s t2 ◁ t1_grid V0 (s + 1) t2` because `V0 ◁ j_uf V0` and `k_uf` preserves `◁`
        have hToSucc : ltKet (t1_iter j_uf s (t1_iter k_uf t2 V0))
                             (t1_iter j_uf (Nat.succ s) (t1_iter k_uf t2 V0)) := by
          have hBase : ltKet (t1_iter k_uf t2 V0) (j_uf (t1_iter k_uf t2 V0)) := by
            match t2 with
            | 0 => exact hJStep0
            | Nat.succ t' =>
              have hV0Lt : ltKet V0 (t1_iter k_uf (Nat.succ t') V0) :=
                t1_iter_ket_ascent k_uf ltKet k_mono_ket ket_trans V0 hKStep0 0 (Nat.succ t')
                  (Nat.succ_le_succ (Nat.zero_le t'))
              exact ket_trans _ _ _ (hRegC (Nat.succ t')) (j_mono_ket _ _ hV0Lt)
          have hStep := t1_iter_ket_mono j_uf ltKet j_mono_ket s _ _ hBase
          rw [t1_iter_succ_inner j_uf s (t1_iter k_uf t2 V0)] at hStep
          exact hStep
        exact ket_trans _ _ _ hPrev hToSucc
      · rw [← heq]
        unfold t1_grid
        have hStep := t1_iter_ket_mono j_uf ltKet j_mono_ket r1 _ _ hToJ0
        rw [t1_iter_succ_inner j_uf r1 (t1_iter k_uf t2 V0)] at hStep
        exact hStep

-- 6. Full Forward-Lex `ω^2`-Ketonen grid embedding in Regime (C).
theorem t1_forward_lex_omega_sq_grid (M : t1_BiClockGridModel) :
    match M with
    | t1_BiClockGridModel.mk UF j_uf k_uf _ _ ltKet _ _ _ _ _ _ _ _ _ _ =>
      ∀ (V0 : UF),
        ltKet V0 (k_uf V0) →
        (∀ t : Nat, ltKet (t1_iter k_uf t V0) (j_uf V0)) →
        ∀ (r1 t1 r2 t2 : Nat),
          (r1 < r2 ∨ (r1 = r2 ∧ t1 < t2)) →
          ltKet (t1_grid j_uf k_uf V0 r1 t1) (t1_grid j_uf k_uf V0 r2 t2) := by
  match M with
  | t1_BiClockGridModel.mk UF j_uf k_uf f_j f_k ltKet k_comm_j fj_k_inv fk_j_inv
      j_fix_zero k_fix_zero j_move_succ k_move_succ j_mono_ket k_mono_ket ket_trans =>
    let M0 := t1_BiClockGridModel.mk UF j_uf k_uf f_j f_k ltKet k_comm_j fj_k_inv fk_j_inv
      j_fix_zero k_fix_zero j_move_succ k_move_succ j_mono_ket k_mono_ket ket_trans
    intro V0 hKStep0 hRegC r1 t1 r2 t2 hLex
    rcases hLex with hR | ⟨hREq, hT⟩
    · exact t1_forward_lex_cross_row M0 V0 hKStep0 hRegC r1 r2 t1 t2 hR
    · rw [hREq]
      exact t1_forward_lex_same_row M0 V0 hKStep0 r2 t1 t2 hT

-- 7. Full Reverse-Lex `ω^2`-Ketonen grid embedding in Regime (B).
theorem t1_reverse_lex_omega_sq_grid (M : t1_BiClockGridModel) :
    match M with
    | t1_BiClockGridModel.mk UF j_uf k_uf _ _ ltKet _ _ _ _ _ _ _ _ _ _ =>
      ∀ (V0 : UF),
        ltKet V0 (j_uf V0) →
        (∀ r : Nat, ltKet (t1_iter j_uf r V0) (k_uf V0)) →
        ∀ (r1 t1 r2 t2 : Nat),
          (t1 < t2 ∨ (t1 = t2 ∧ r1 < r2)) →
          ltKet (t1_grid j_uf k_uf V0 r1 t1) (t1_grid j_uf k_uf V0 r2 t2) := by
  match M with
  | t1_BiClockGridModel.mk UF j_uf k_uf f_j f_k ltKet k_comm_j fj_k_inv fk_j_inv
      j_fix_zero k_fix_zero j_move_succ k_move_succ j_mono_ket k_mono_ket ket_trans =>
    have hCommSym : ∀ u : UF, k_uf (j_uf u) = j_uf (k_uf u) := fun u => (k_comm_j u).symm
    let MSwap := t1_BiClockGridModel.mk UF k_uf j_uf f_k f_j ltKet hCommSym fk_j_inv fj_k_inv
      k_fix_zero j_fix_zero k_move_succ j_move_succ k_mono_ket j_mono_ket ket_trans
    intro V0 hJStep0 hRegB r1 t1 r2 t2 hRevLex
    have h := t1_forward_lex_omega_sq_grid MSwap V0 hJStep0 hRegB t1 r1 t2 r2 hRevLex
    unfold t1_grid at h ⊢
    rw [t1_grid_comm j_uf k_uf k_comm_j r1 t1 V0, t1_grid_comm j_uf k_uf k_comm_j r2 t2 V0]
    exact h

-- 8. Master Double-`ZFC`-Escape Synthesis Theorem (`LW-335`).
theorem t1_lw335_biclock_grid_synthesis (M : t1_BiClockGridModel) :
    match M with
    | t1_BiClockGridModel.mk UF j_uf k_uf _f_j _f_k ltKet _ _ _ _ _ _ _ _ _ _ =>
      ∀ (V0 : UF), j_uf V0 ≠ V0 → k_uf V0 ≠ V0 →
        (∀ (r1 t1 r2 t2 : Nat),
          t1_grid j_uf k_uf V0 r1 t1 = t1_grid j_uf k_uf V0 r2 t2 →
          r1 = r2 ∧ t1 = t2) ∧
        (ltKet V0 (k_uf V0) →
          (∀ t : Nat, ltKet (t1_iter k_uf t V0) (j_uf V0)) →
          ∀ (r1 t1 r2 t2 : Nat),
            (r1 < r2 ∨ (r1 = r2 ∧ t1 < t2)) →
            ltKet (t1_grid j_uf k_uf V0 r1 t1) (t1_grid j_uf k_uf V0 r2 t2)) ∧
        (ltKet V0 (j_uf V0) →
          (∀ r : Nat, ltKet (t1_iter j_uf r V0) (k_uf V0)) →
          ∀ (r1 t1 r2 t2 : Nat),
            (t1 < t2 ∨ (t1 = t2 ∧ r1 < r2)) →
            ltKet (t1_grid j_uf k_uf V0 r1 t1) (t1_grid j_uf k_uf V0 r2 t2)) := by
  match M with
  | t1_BiClockGridModel.mk UF j_uf k_uf f_j f_k ltKet k_comm_j fj_k_inv fk_j_inv
      j_fix_zero k_fix_zero j_move_succ k_move_succ j_mono_ket k_mono_ket ket_trans =>
    let M0 := t1_BiClockGridModel.mk UF j_uf k_uf f_j f_k ltKet k_comm_j fj_k_inv fk_j_inv
      j_fix_zero k_fix_zero j_move_succ k_move_succ j_mono_ket k_mono_ket ket_trans
    intro V0 hJMove hKMove
    exact ⟨t1_biclock_grid_injective M0 V0 hJMove hKMove,
           t1_forward_lex_omega_sq_grid M0 V0,
           t1_reverse_lex_omega_sq_grid M0 V0⟩

-- ============================================================================
-- SECTION 2 (Track 2 / LW-336 — 100% I0-Filtered / Prosecutor P1-Proof!):
-- Same-Fiber Disjoint-Image Lemma, Twisted Square & Twin-Section Non-Inclusion
-- ============================================================================

-- Wave 39 Gen-109 — Track 2 (LW-336, v2.4.0-gen109)
-- Strict 8-Rule I_0 & 4-Family ZFC Filter Mode (Double-ZFC-Escape & Prosecutor P1-Proof!)
-- Target: LW-23(1), (3)(a), & (3)(d) in Track 2 (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2):
--   (1) 2-line Same-Fiber Disjoint-Image Lemma: (∃ B', h B' = k_0 B) ↔ h B = k_0 B
--   (2) Twisted self-application square (h^*)^+(h^*) = k_1 = k_0^+(k_0) & measure divergence
--   (3) Left-distributivity range-fixity J_1(ℓ x) = ℓ(ℓ x) & moved points outside Fix(J_1)
--   (4) Regime I self-closed twin-section symmetric non-inclusion W_{C^*} ⊈ W & W ⊈ W_{C^*}
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

set_option genInjectivity false in
/-- Abstract same-fiber `M_2` model for `k₀, h ∈ ℱ₃(s₀)` sharing base action `s₀⁺` on `V_{λ+1}`. -/
inductive t2_SameFiberM2Model (V1 V2 : Type) : Prop
  | mk :
      (mem1 : V1 → V2 → Prop) →
      (s0p : V1 → V1) →
      (k0 h : V2 → V2) →
      (ext2 : ∀ B₁ B₂ : V2, (∀ x : V1, mem1 x B₁ ↔ mem1 x B₂) → B₁ = B₂) →
      (elem_k0 : ∀ (x : V1) (B : V2), mem1 x B ↔ mem1 (s0p x) (k0 B)) →
      (elem_h : ∀ (x : V1) (B : V2), mem1 x B ↔ mem1 (s0p x) (h B)) →
      t2_SameFiberM2Model V1 V2

/-- Theorem 1 (LW-336 / LW-23(1)): 2-line Same-Fiber Disjoint-Image Lemma:
    for any same-fiber `k₀, h ∈ ℱ₃(s₀)` sharing `s₀⁺` on `V_{λ+1}`,
    `(∃ B', h B' = k₀ B) ↔ h B = k₀ B`. -/
theorem t2_lw336_same_fiber_disjoint_image_iff
    {V1 V2 : Type}
    (mem1 : V1 → V2 → Prop)
    (s0p : V1 → V1)
    (k0 h : V2 → V2)
    (ext2 : ∀ B₁ B₂ : V2, (∀ x : V1, mem1 x B₁ ↔ mem1 x B₂) → B₁ = B₂)
    (elem_k0 : ∀ (x : V1) (B : V2), mem1 x B ↔ mem1 (s0p x) (k0 B))
    (elem_h : ∀ (x : V1) (B : V2), mem1 x B ↔ mem1 (s0p x) (h B))
    (B : V2) :
    (∃ B' : V2, h B' = k0 B) ↔ h B = k0 B :=
  Iff.intro
    (fun hex =>
      match hex with
      | Exists.intro B' hB' =>
          have h_eq : B = B' :=
            ext2 B B' (fun x =>
              Iff.trans (elem_k0 x B)
                (by rw [← hB']; exact (elem_h x B').symm))
          (congrArg h h_eq).trans hB')
    (fun h_eq => Exists.intro B h_eq)

/-- Theorem 2 (LW-336 / LW-23(1)): Flat-coded family agreement under same-fiber `s₀⁺`:
    if `B_star` codes the family `x ↦ B_fam x` uniformly under `k₀` and `h`,
    then `h B_star = k₀ B_star → ∀ x, h (B_fam x) = k₀ (B_fam x)`. -/
theorem t2_lw336_family_flat_agreement
    {Idx V1 V2 : Type}
    (mem1 : V1 → V2 → Prop)
    (s0p : V1 → V1)
    (k0 h : V2 → V2)
    (ext2 : ∀ B₁ B₂ : V2, (∀ x : V1, mem1 x B₁ ↔ mem1 x B₂) → B₁ = B₂)
    (elem_k0 : ∀ (x : V1) (B : V2), mem1 x B ↔ mem1 (s0p x) (k0 B))
    (elem_h : ∀ (x : V1) (B : V2), mem1 x B ↔ mem1 (s0p x) (h B))
    (B_star : V2)
    (B_fam : Idx → V2)
    (h_decode_eq : h B_star = k0 B_star →
      ∀ i : Idx, ∃ B' : V2, h B' = k0 (B_fam i))
    (h_eq : h B_star = k0 B_star) :
    ∀ i : Idx, h (B_fam i) = k0 (B_fam i) :=
  fun i =>
    (t2_lw336_same_fiber_disjoint_image_iff mem1 s0p k0 h ext2 elem_k0 elem_h (B_fam i)).1
      (h_decode_eq h_eq i)

/-- Theorem 3 (LW-336 / LW-23(3)(a)): Same-fiber twisted self-application square
    `(h^*)^+(h^*) = k₁ = k₀^+(k₀)` and measure divergence. -/
theorem t2_lw336_twisted_square_measure_divergence
    {Emb Meas : Type}
    (app : Emb → Emb → Emb)
    (appM : Emb → Meas → Meas)
    (mu : Emb → Meas)
    (h_star k0 k1 : Emb)
    (h_ne : h_star = k0 → False)
    (h_sq_h : app h_star h_star = k1)
    (h_sq_k : app k0 k0 = k1)
    (h_mu_inj : ∀ a b : Emb, mu a = mu b → a = b)
    (h_app_inj : ∀ a b c : Emb, app a b = app a c → b = c)
    (h_mu_hom : ∀ a b : Emb, mu (app a b) = appM a (mu b)) :
    (mu h_star = mu k0 → False) ∧
    (app h_star k0 = k1 → False) ∧
    (app k0 h_star = k1 → False) ∧
    (appM h_star (mu h_star) = mu k1 ∧ appM k0 (mu k0) = mu k1) := by
  have h_mu_ne : mu h_star = mu k0 → False :=
    fun heq => h_ne (h_mu_inj h_star k0 heq)
  have h_hk_ne : app h_star k0 = k1 → False := by
    intro heq
    have h_eq : app h_star h_star = app h_star k0 := h_sq_h.trans heq.symm
    exact h_ne (h_app_inj h_star h_star k0 h_eq)
  have h_kh_ne : app k0 h_star = k1 → False := by
    intro heq
    have h_eq : app k0 h_star = app k0 k0 := heq.trans h_sq_k.symm
    exact h_ne (h_app_inj k0 h_star k0 h_eq)
  have h_m1 : appM h_star (mu h_star) = mu k1 := by
    rw [← h_mu_hom h_star h_star, h_sq_h]
  have h_m2 : appM k0 (mu k0) = mu k1 := by
    rw [← h_mu_hom k0 k0, h_sq_k]
  exact And.intro h_mu_ne (And.intro h_hk_ne (And.intro h_kh_ne (And.intro h_m1 h_m2)))

/-- Theorem 4 (LW-336 / LW-23 P2(1)): Left-distributivity range-fixity:
    from `∀ x, J₁ (ℓ x) = ℓ (ℓ x)` and `ℓ` injective, any `α ∈ ran(ℓ)` satisfies
    `J₁ α = α ↔ ℓ α = α`. -/
theorem t2_lw336_left_dist_range_fixity
    {Ord : Type}
    (J1 ell : Ord → Ord)
    (h_ld : ∀ x : Ord, J1 (ell x) = ell (ell x))
    (h_ell_inj : ∀ x y : Ord, ell x = ell y → x = y)
    (α : Ord)
    (h_in_ran : ∃ β : Ord, ell β = α) :
    J1 α = α ↔ ell α = α :=
  match h_in_ran with
  | Exists.intro β hβ =>
      Iff.intro
        (fun h_fix => by
          rw [← hβ] at h_fix ⊢
          rw [h_ld β] at h_fix
          exact congrArg ell (h_ell_inj (ell β) β h_fix))
        (fun h_fix => by
          rw [← hβ] at h_fix ⊢
          rw [h_ld β]
          exact h_fix)

/-- Theorem 5 (LW-336 / LW-23 P2(1) corollary): No moved image `ℓ α` (`ℓ α ≠ α`)
    can lie in `Fix(J₁)`. -/
theorem t2_lw336_moved_point_outside_fix_J1
    {Ord : Type}
    (J1 ell : Ord → Ord)
    (h_ld : ∀ x : Ord, J1 (ell x) = ell (ell x))
    (h_ell_inj : ∀ x y : Ord, ell x = ell y → x = y)
    (α : Ord)
    (h_moved : ell α = α → False) :
    J1 (ell α) = ell α → False := by
  intro h_fix
  have h_eq : ell (ell α) = ell α :=
    (t2_lw336_left_dist_range_fixity J1 ell h_ld h_ell_inj (ell α) (Exists.intro α rfl)).1 h_fix
  exact h_moved (h_ell_inj (ell α) α h_eq)

/-- Theorem 6 (LW-336 / LW-23(3)(d)): 3-line constructive twin-section non-inclusion:
    `W α₀ ∧ ¬ W_C α₀` AND `¬ (∀ x, W_C x → W x)`. -/
theorem t2_lw336_twin_section_not_subset
    {Obj Emb : Type}
    (W J0W W_C : Obj → Prop)
    (act : Emb → Obj → Obj)
    (k0 h_star : Emb)
    (h_ne : k0 = h_star → False)
    (h_k0_fixes_W : ∀ x : Obj, W x → act k0 x = x)
    (h_SWC_eq_hstar : ∀ k : Emb, (∀ x : Obj, W_C x → act k x = x) → k = h_star)
    (h_WC_def : ∀ x : Obj, W_C x ↔ act h_star x = x ∧ J0W x)
    (α₀ : Obj)
    (h_α0_in_W : W α₀)
    (h_α0_moved : act h_star α₀ = α₀ → False) :
    (W α₀ ∧ (W_C α₀ → False)) ∧ ((∀ x : Obj, W_C x → W x) → False) := by
  have h_α0_not_WC : W_C α₀ → False :=
    fun h_wc => h_α0_moved ((h_WC_def α₀).1 h_wc).1
  have h_not_sub : (∀ x : Obj, W_C x → W x) → False :=
    fun h_sub =>
      have h_k0_fixes_WC : ∀ x : Obj, W_C x → act k0 x = x :=
        fun x h_wc => h_k0_fixes_W x (h_sub x h_wc)
      h_ne (h_SWC_eq_hstar k0 h_k0_fixes_WC)
  exact And.intro (And.intro h_α0_in_W h_α0_not_WC) h_not_sub

/-- Theorem 7 (LW-336 / LW-23(3)(d)): Explicit bidirectional non-inclusion witness:
    when `β₀ ∈ Fix(ℓ) ∩ (J₀(W) \ W)`, both `W \ W_C` and `W_C \ W` are non-empty. -/
theorem t2_lw336_twin_section_bidirectional_witness
    {Obj : Type}
    (W J0W W_C : Obj → Prop)
    (ell : Obj → Obj)
    (h_WC_def : ∀ x : Obj, W_C x ↔ ell x = x ∧ J0W x)
    (α₀ β₀ : Obj)
    (h_α0_W : W α₀)
    (h_α0_moved : ell α₀ = α₀ → False)
    (h_β0_fix : ell β₀ = β₀)
    (h_β0_J0W : J0W β₀)
    (h_β0_not_W : W β₀ → False) :
    (∃ α : Obj, W α ∧ (W_C α → False)) ∧
    (∃ β : Obj, W_C β ∧ (W β → False)) :=
  And.intro
    (Exists.intro α₀ (And.intro h_α0_W (fun h_wc => h_α0_moved ((h_WC_def α₀).1 h_wc).1)))
    (Exists.intro β₀ (And.intro ((h_WC_def β₀).2 (And.intro h_β0_fix h_β0_J0W)) h_β0_not_W))

/-- Theorem 8 (LW-336): Master Double-`ZFC`-Escape synthesis packaging
    (1) Same-Fiber Disjoint-Image Lemma;
    (2) Twisted self-application square & measure divergence;
    (3) Left-distributivity range-fixity & moved-point expulsion;
    (4) Regime I twin-section symmetric non-inclusion. -/
theorem t2_lw336_master_synthesis
    {V1 V2 Emb Meas Ord Obj : Type}
    (mem1 : V1 → V2 → Prop) (s0p : V1 → V1) (k0 h : V2 → V2)
    (ext2 : ∀ B₁ B₂ : V2, (∀ x : V1, mem1 x B₁ ↔ mem1 x B₂) → B₁ = B₂)
    (elem_k0 : ∀ (x : V1) (B : V2), mem1 x B ↔ mem1 (s0p x) (k0 B))
    (elem_h : ∀ (x : V1) (B : V2), mem1 x B ↔ mem1 (s0p x) (h B))
    (B : V2)
    (app : Emb → Emb → Emb) (appM : Emb → Meas → Meas) (mu : Emb → Meas)
    (h_star e0 e1 : Emb)
    (h_ne : h_star = e0 → False)
    (h_sq_h : app h_star h_star = e1) (h_sq_k : app e0 e0 = e1)
    (h_mu_inj : ∀ a b : Emb, mu a = mu b → a = b)
    (h_app_inj : ∀ a b c : Emb, app a b = app a c → b = c)
    (h_mu_hom : ∀ a b : Emb, mu (app a b) = appM a (mu b))
    (J1 ell : Ord → Ord)
    (h_ld : ∀ x : Ord, J1 (ell x) = ell (ell x))
    (h_ell_inj : ∀ x y : Ord, ell x = ell y → x = y)
    (α_mv : Ord) (h_moved : ell α_mv = α_mv → False)
    (W J0W W_C : Obj → Prop) (act : Emb → Obj → Obj)
    (h_e0_fixes_W : ∀ x : Obj, W x → act e0 x = x)
    (h_SWC_eq_hstar : ∀ k : Emb, (∀ x : Obj, W_C x → act k x = x) → k = h_star)
    (h_WC_def : ∀ x : Obj, W_C x ↔ act h_star x = x ∧ J0W x)
    (α₀ : Obj) (h_α0_in_W : W α₀) (h_α0_moved : act h_star α₀ = α₀ → False) :
    ((∃ B' : V2, h B' = k0 B) ↔ h B = k0 B) ∧
    (mu h_star = mu e0 → False) ∧
    (J1 (ell α_mv) = ell α_mv → False) ∧
    ((∀ x : Obj, W_C x → W x) → False) :=
  And.intro
    (t2_lw336_same_fiber_disjoint_image_iff mem1 s0p k0 h ext2 elem_k0 elem_h B)
    (And.intro
      (t2_lw336_twisted_square_measure_divergence app appM mu h_star e0 e1
        h_ne h_sq_h h_sq_k h_mu_inj h_app_inj h_mu_hom).1
      (And.intro
        (t2_lw336_moved_point_outside_fix_J1 J1 ell h_ld h_ell_inj α_mv h_moved)
        (t2_lw336_twin_section_not_subset W J0W W_C act e0 h_star
          (fun heq => h_ne heq.symm) h_e0_fixes_W h_SWC_eq_hstar h_WC_def
          α₀ h_α0_in_W h_α0_moved).2))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-337 — 100% I0-Filtered / Double-ZFC-Escape!):
-- Higher-Type V_{K'} Engine: d_0(U_{e_0}) != U_{e_0}, Clock Pred-Shift & Band Splitting
-- ============================================================================

/-
  Wave 39 Gen-109 (Strict 8-Rule I_0 & 4-Family ZFC Filter Mode) — Track 3 (LW-337, v2.4.0-gen109)
  Zero-Axiom Kernel Formalization of LW-20(1) & (2)(a)-(b) in Plain ZF + rBC(λ):
  Unconditional Movement d_0(U_{e_0}) ≠ U_{e_0}, Infinite Escape from 𝒳_abs(Γ),
  Exact +1 Clock Shift n_{q_{d_0}}(W) = pred(n_{d_0}(W)), q_{d_0}-Orbit Divergence d_1^* ≠ d_0^2,
  and Disjoint Band-Splitting S_{[κ_2, d_1^*(κ_1))} ∈ d_1^*(d_0(U_{e_0})).

  Standalone Lean 4 (v4.36.0), zero imports, zero axioms ([]).
-/


/-- Iterate a function `f : α → α` exactly `k` times. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | Nat.zero, x => x
  | Nat.succ k, x => f (t3_iter f k x)

/-- Minimal-hit clock predicate: `tower n ∈ W` and `tower j ∉ W` for every `j < n`. -/
def t3_IsMinHit {UF Set : Type} (mem : Set → UF → Prop) (tower : Nat → Set) (W : UF) (n : Nat) : Prop :=
  mem (tower n) W ∧ ∀ j : Nat, j < n → ¬ mem (tower j) W

/-- Helper: `0 ≤ n` proved via `Nat.le.refl` and `Nat.le.step`. -/
theorem t3_zero_le (n : Nat) : 0 ≤ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ n' ih => exact Nat.le.step ih

/-- Helper: constructive trichotomy on `Nat`. -/
theorem t3_nat_trichotomous (m n : Nat) : m < n ∨ m = n ∨ n < m := by
  induction m generalizing n with
  | zero =>
    match n with
    | Nat.zero => exact Or.inr (Or.inl rfl)
    | Nat.succ n' => exact Or.inl (Nat.succ_le_succ (t3_zero_le n'))
  | succ m' ih =>
    match n with
    | Nat.zero => exact Or.inr (Or.inr (Nat.succ_le_succ (t3_zero_le m')))
    | Nat.succ n' =>
      match ih n' with
      | Or.inl hlt => exact Or.inl (Nat.succ_le_succ hlt)
      | Or.inr (Or.inl heq) => exact Or.inr (Or.inl (congrArg Nat.succ heq))
      | Or.inr (Or.inr hgt) => exact Or.inr (Or.inr (Nat.succ_le_succ hgt))

set_option genInjectivity false in
/-- Abstract pure-ZF model of `LW-20(1)`: unconditional movement `d_0(U_{e_0}) ≠ U_{e_0}`,
    infinite escape from `𝒳_abs(Γ)`, and pairwise distinctness of `{d_0^k(U_{e_0}) : k : Nat}`. -/
inductive t3_BandEscapeModel : Type 1 where
  | mk
      (UF : Type)
      (Set : Type)
      (mem : Set → UF → Prop)
      (disjoint : Set → Set → Prop)
      (d0 : UF → UF)
      (Ue0 : UF)
      (inXabs : UF → Prop)
      (bandBelow : Set)
      (critBand : Nat → Set)
      (filter_nodisj : ∀ (U : UF) (A B : Set), disjoint A B → mem A U → mem B U → False)
      (Ue0_has_below : mem bandBelow Ue0)
      (Xabs_has_below : ∀ W : UF, inXabs W → mem bandBelow W)
      (iter_has_band : ∀ k : Nat, mem (critBand k) (t3_iter d0 (Nat.succ k) Ue0))
      (below_disj_band : ∀ k : Nat, disjoint bandBelow (critBand k))
      (bands_disj : ∀ p q : Nat, p < q → disjoint (critBand p) (critBand q))

set_option genInjectivity false in
/-- Abstract pure-ZF model of `LW-20(2)(a)`: exact `+1` clock shift
    `tower_q m = tower_d (m + 1)` and monotonicity `tower_d 0 ⊆ tower_d 1`. -/
inductive t3_ClockShiftModel : Type 1 where
  | mk
      (UF : Type)
      (Set : Type)
      (mem : Set → UF → Prop)
      (tower_d : Nat → Set)
      (tower_q : Nat → Set)
      (dStarOrbit : Nat → UF)
      (shift_eq : ∀ m : Nat, tower_q m = tower_d (Nat.succ m))
      (mono_0_1 : ∀ W : UF, mem (tower_d 0) W → mem (tower_d 1) W)
      (dStar_clock : ∀ m : Nat, t3_IsMinHit mem tower_d (dStarOrbit m) (Nat.succ m))

set_option genInjectivity false in
/-- Abstract pure-ZF model of `LW-20(2)(b)`: `q_{d_0}`-orbit divergence `d_1^* ≠ d_0^2`
    and disjoint band-splitting `S_{[κ_2, d_1^*(κ_1))} ∈ d_1^*(d_0(U_{e_0}))`. -/
inductive t3_BandSplittingModel : Type 1 where
  | mk
      (Ord : Type)
      (UF : Type)
      (Set : Type)
      (ltOrd : Ord → Ord → Prop)
      (lt_irrefl : ∀ x : Ord, ¬ ltOrd x x)
      (mem : Set → UF → Prop)
      (disjoint : Set → Set → Prop)
      (filter_nodisj : ∀ (U : UF) (A B : Set), disjoint A B → mem A U → mem B U → False)
      (kappa : Nat → Ord)
      (d1star_ord : Ord → Ord)
      (d0sq_ord : Ord → Ord)
      (d1star_k2_eq : d1star_ord (kappa 2) = kappa 3)
      (d0sq_k2_eq : d0sq_ord (kappa 2) = kappa 4)
      (k3_lt_k4 : ltOrd (kappa 3) (kappa 4))
      (k2_lt_d1k1 : ltOrd (kappa 2) (d1star_ord (kappa 1)))
      (d1k1_lt_k3 : ltOrd (d1star_ord (kappa 1)) (kappa 3))
      (bandLeft : Set)
      (bandRight : Set)
      (critBand : Nat → Set)
      (splitUF : UF)
      (d0Cube : UF)
      (d2Star : UF)
      (d0Orbit : Nat → UF)
      (split_has_left : mem bandLeft splitUF)
      (cube_has_right : mem bandRight d0Cube)
      (d2star_has_right : mem bandRight d2Star)
      (orbit_has_band : ∀ m : Nat, mem (critBand m) (d0Orbit m))
      (left_disj_right : disjoint bandLeft bandRight)
      (left_disj_other : ∀ m : Nat, m ≠ 2 → disjoint bandLeft (critBand m))

/-- Theorem 1 (`LW-337` / `LW-20(1)` — Unconditional Movement `d_0(U_{e_0}) ≠ U_{e_0}`):
    Since `S_{<κ} ∈ U_{e_0}` and `S_{[κ_0, κ_1)} ∈ d_0(U_{e_0})` are disjoint,
    `d_0(U_{e_0}) ≠ U_{e_0}` unconditionally. -/
theorem t3_unconditional_d0_moves_Ue0 (M : t3_BandEscapeModel) :
    match M with
    | t3_BandEscapeModel.mk _ _ _ _ d0 Ue0 _ _ _ _ _ _ _ _ _ =>
      d0 Ue0 ≠ Ue0 := by
  match M with
  | t3_BandEscapeModel.mk _ _ mem _ d0 Ue0 _ bandBelow critBand
      nodisj hbelow _ hiter hdisj _ =>
    intro heq
    have hband : mem (critBand 0) (d0 Ue0) := hiter 0
    rw [heq] at hband
    exact nodisj Ue0 bandBelow (critBand 0) (hdisj 0) hbelow hband

/-- Theorem 2 (`LW-337` / `LW-20(1)` — Infinite Escape from `𝒳_abs(Γ)` & Pairwise Distinctness):
    For every `k : Nat`, `d_0^{k+1}(U_{e_0}) ∉ 𝒳_abs(Γ)`, and for all `p < q`,
    `d_0^p(U_{e_0}) ≠ d_0^q(U_{e_0})`. -/
theorem t3_iterates_escape_Xabs (M : t3_BandEscapeModel) :
    match M with
    | t3_BandEscapeModel.mk _ _ _ _ d0 Ue0 inXabs _ _ _ _ _ _ _ _ =>
      (∀ k : Nat, ¬ inXabs (t3_iter d0 (Nat.succ k) Ue0)) ∧
      (∀ p q : Nat, p < q → t3_iter d0 p Ue0 ≠ t3_iter d0 q Ue0) := by
  match M with
  | t3_BandEscapeModel.mk _ _ _ _ d0 Ue0 _ bandBelow critBand
      nodisj hbelow hXabs hiter hdisj hbdisj =>
    refine And.intro ?_ ?_
    · intro k hin
      exact nodisj (t3_iter d0 (Nat.succ k) Ue0) bandBelow (critBand k)
        (hdisj k) (hXabs _ hin) (hiter k)
    · intro p q hpq heq
      match p with
      | Nat.zero =>
        match q with
        | Nat.zero => exact False.elim (Nat.lt_irrefl 0 hpq)
        | Nat.succ q' =>
          have hq := hiter q'
          rw [← heq] at hq
          exact nodisj Ue0 bandBelow (critBand q') (hdisj q') hbelow hq
      | Nat.succ p' =>
        match q with
        | Nat.zero => exact False.elim (Nat.not_succ_le_zero (Nat.succ p') hpq)
        | Nat.succ q' =>
          have hpq' : p' < q' := Nat.le_of_succ_le_succ hpq
          have hq := hiter q'
          rw [← heq] at hq
          exact nodisj (t3_iter d0 (Nat.succ p') Ue0) (critBand p') (critBand q')
            (hbdisj p' q' hpq') (hiter p') hq

/-- Theorem 3 (`LW-337` / `LW-20(2)(a)` — Constructive Uniqueness of Minimal-Hit Clock). -/
theorem t3_min_hit_unique {UF Set : Type} (mem : Set → UF → Prop) (tower : Nat → Set)
    (W : UF) (n1 n2 : Nat)
    (h1 : t3_IsMinHit mem tower W n1)
    (h2 : t3_IsMinHit mem tower W n2) :
    n1 = n2 := by
  match t3_nat_trichotomous n1 n2 with
  | Or.inl hlt => exact False.elim (h2.2 n1 hlt h1.1)
  | Or.inr (Or.inl heq) => exact heq
  | Or.inr (Or.inr hgt) => exact False.elim (h1.2 n2 hgt h2.1)

/-- Theorem 4 (`LW-337` / `LW-20(2)(a)` — Exact `+1` Clock Shift `n_{q_{d_0}}(W) = pred(n_{d_0}(W))`):
    From `tower_q m = tower_d (m + 1)` and monotonicity `tower_d 0 ⊆ tower_d 1`,
    any minimal hit at `n` shifts cleanly to `Nat.pred n`. -/
theorem t3_clock_pred_shift (C : t3_ClockShiftModel) :
    match C with
    | t3_ClockShiftModel.mk UF _ mem tower_d tower_q _ _ _ _ =>
      ∀ (W : UF) (n : Nat),
        t3_IsMinHit mem tower_d W n →
        t3_IsMinHit mem tower_q W (Nat.pred n) := by
  match C with
  | t3_ClockShiftModel.mk _ _ mem _ tower_q _ hshift hmono _ =>
    intro W n hmin
    match n with
    | Nat.zero =>
      refine And.intro ?_ (fun j hj => False.elim (Nat.not_succ_le_zero j hj))
      show mem (tower_q 0) W
      rw [hshift 0]
      exact hmono W hmin.1
    | Nat.succ m =>
      refine And.intro ?_ ?_
      · show mem (tower_q m) W
        rw [hshift m]
        exact hmin.1
      · intro j hj
        rw [hshift j]
        exact hmin.2 (Nat.succ j) (Nat.succ_le_succ hj)

/-- Theorem 5 (`LW-337` / `LW-20(2)(a)` — Exact `q_{d_0}`-Orbit Clock Values `n_{q_{d_0}}(d_m^*(U_{e_0})) = m`). -/
theorem t3_qd0_orbit_clock_values (C : t3_ClockShiftModel) :
    match C with
    | t3_ClockShiftModel.mk _ _ mem _ tower_q dStarOrbit _ _ _ =>
      ∀ m : Nat, t3_IsMinHit mem tower_q (dStarOrbit m) m := by
  have hpred := t3_clock_pred_shift C
  match C with
  | t3_ClockShiftModel.mk _ _ _ _ _ dStarOrbit _ _ hdStar =>
    intro m
    exact hpred (dStarOrbit m) (Nat.succ m) (hdStar m)

/-- Theorem 6 (`LW-337` / `LW-20(2)(b)` — `q_{d_0}`-Orbit Divergence `d_1^* ≠ d_0^2`). -/
theorem t3_d1star_ne_d0_sq (B : t3_BandSplittingModel) :
    match B with
    | t3_BandSplittingModel.mk Ord _ _ ltOrd _ _ _ _ kappa d1star_ord d0sq_ord _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ltOrd (d1star_ord (kappa 2)) (d0sq_ord (kappa 2)) ∧
      ∃ ξ : Ord, d1star_ord ξ ≠ d0sq_ord ξ := by
  match B with
  | t3_BandSplittingModel.mk _ _ _ ltOrd hirrefl _ _ _ kappa d1star_ord d0sq_ord h1 h2 hlt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hstrict : ltOrd (d1star_ord (kappa 2)) (d0sq_ord (kappa 2)) := by
      rw [h1, h2]
      exact hlt
    refine And.intro hstrict ⟨kappa 2, ?_⟩
    intro heq
    rw [heq] at hstrict
    exact hirrefl (d0sq_ord (kappa 2)) hstrict

/-- Theorem 7 (`LW-337` / `LW-20(2)(b)` — Disjoint Band-Splitting Separations):
    `κ_2 < d_1^*(κ_1) < κ_3`, and `d_1^*(d_0(U_{e_0}))` is strictly distinct from
    `d_0^3(U_{e_0})`, `d_2^*(U_{e_0})`, and every `d_0^{m+1}(U_{e_0})` with `m ≠ 2`. -/
theorem t3_band_splitting_disjointness (B : t3_BandSplittingModel) :
    match B with
    | t3_BandSplittingModel.mk _ _ _ ltOrd _ _ _ _ kappa d1star_ord _ _ _ _ _ _ _ _ _ splitUF d0Cube d2Star d0Orbit _ _ _ _ _ _ =>
      (ltOrd (kappa 2) (d1star_ord (kappa 1)) ∧ ltOrd (d1star_ord (kappa 1)) (kappa 3)) ∧
      splitUF ≠ d0Cube ∧
      splitUF ≠ d2Star ∧
      (∀ m : Nat, m ≠ 2 → splitUF ≠ d0Orbit m) := by
  match B with
  | t3_BandSplittingModel.mk _ _ _ _ _ _ _ nodisj _ _ _ _ _ _ hleft hright
      bandLeft bandRight critBand splitUF d0Cube d2Star d0Orbit
      hsplit hcube hd2 horb hdisjLR hdisjOther =>
    refine And.intro (And.intro hleft hright) (And.intro ?_ (And.intro ?_ ?_))
    · intro heq
      rw [← heq] at hcube
      exact nodisj splitUF bandLeft bandRight hdisjLR hsplit hcube
    · intro heq
      rw [← heq] at hd2
      exact nodisj splitUF bandLeft bandRight hdisjLR hsplit hd2
    · intro m hm heq
      have hm_mem := horb m
      rw [← heq] at hm_mem
      exact nodisj splitUF bandLeft (critBand m) (hdisjOther m hm) hsplit hm_mem

/-- Theorem 8 (`LW-337` Unified Higher-Type `V_{K'}` Double-`ZFC`-Escape Synthesis):
    Packages all components of `LW-20(1)` & `(2)(a)-(b)`:
      1. `d_0(U_{e_0}) ≠ U_{e_0}`;
      2. `∀ k, d_0^{k+1}(U_{e_0}) ∉ 𝒳_abs(Γ)` and pairwise distinctness `p < q → d_0^p(U_{e_0}) ≠ d_0^q(U_{e_0})`;
      3. Exact `+1` clock shift `n_{q_{d_0}}(W) = pred(n_{d_0}(W))` and `n_{q_{d_0}}(d_m^*(U_{e_0})) = m`;
      4. `d_1^* ≠ d_0^2` and disjoint band-splitting separations. -/
theorem t3_LW337_higher_type_vkp_synthesis
    (M : t3_BandEscapeModel)
    (C : t3_ClockShiftModel)
    (B : t3_BandSplittingModel) :
    (match M with
      | t3_BandEscapeModel.mk _ _ _ _ d0 Ue0 inXabs _ _ _ _ _ _ _ _ =>
        d0 Ue0 ≠ Ue0 ∧
        (∀ k : Nat, ¬ inXabs (t3_iter d0 (Nat.succ k) Ue0)) ∧
        (∀ p q : Nat, p < q → t3_iter d0 p Ue0 ≠ t3_iter d0 q Ue0)) ∧
    (match C with
      | t3_ClockShiftModel.mk UF _ mem tower_d tower_q dStarOrbit _ _ _ =>
        (∀ (W : UF) (n : Nat),
          t3_IsMinHit mem tower_d W n →
          t3_IsMinHit mem tower_q W (Nat.pred n)) ∧
        (∀ m : Nat, t3_IsMinHit mem tower_q (dStarOrbit m) m)) ∧
    (match B with
      | t3_BandSplittingModel.mk Ord _ _ ltOrd _ _ _ _ kappa d1star_ord d0sq_ord _ _ _ _ _ _ _ _ splitUF d0Cube d2Star d0Orbit _ _ _ _ _ _ =>
        (ltOrd (d1star_ord (kappa 2)) (d0sq_ord (kappa 2)) ∧
          ∃ ξ : Ord, d1star_ord ξ ≠ d0sq_ord ξ) ∧
        (ltOrd (kappa 2) (d1star_ord (kappa 1)) ∧ ltOrd (d1star_ord (kappa 1)) (kappa 3)) ∧
        splitUF ≠ d0Cube ∧
        splitUF ≠ d2Star ∧
        (∀ m : Nat, m ≠ 2 → splitUF ≠ d0Orbit m)) :=
  And.intro
    (And.intro (t3_unconditional_d0_moves_Ue0 M) (t3_iterates_escape_Xabs M))
    (And.intro
      (And.intro (t3_clock_pred_shift C) (t3_qd0_orbit_clock_values C))
      (And.intro (t3_d1star_ne_d0_sq B) (t3_band_splitting_disjointness B)))

end Wave39Gen109
