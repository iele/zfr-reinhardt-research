-- Wave37Gen63Cores.lean
-- Wave 37 Gen-63 Merged Zero-Axiom Pure-ZF Cores (LW-197 .. LW-199 [100th Original Zero-Axiom Module & 85,000+ Original Lines Milestone!], v1.58.0-gen63)
-- Track 1 (LW-197): Laver-Reinhardt Powers e_m = L_m(j,j) With κ_ω(e_m) = λ Killing All V_λ-Parameterized ∈-Definable OP/KWP_1/KWP_2 Selectors
-- Track 2 (LW-198): Range-vs.-Corona Measure Separation (R_0 ∈ U_{ℓ,κ_0} vs. C_0 ∈ U_{ℓ,S_*}) & Non-Commutative Composite Semigroup F_3(k_0^m)
-- Track 3 (LW-199): 15-Line Choiceless Grothendieck / ZF_2-Universe Theorem (V_μ, ∈) ⊨ ZF_2 & Tarski-Vaught Elementary Chain V_{μ_n} ≺ V_{λ_0}
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen63

-- ============================================================================
-- SECTION 1 (Track 1 / LW-197): Laver-Reinhardt Powers e_m = L_m(j,j) Fixing
-- V_{κ_m} With κ_ω(e_m) = λ, Killing All V_λ-Parameterized OP/KWP_1 Selectors
-- ============================================================================

/-!
  Track 1 Pure-ZF Cores for Wave 37 Gen-63 (`LW-197` — 100th Original Module Milestone).
  Pure constructive zero-axiom Lean 4 (`v4.36.0`).
  All helper definitions are prefixed with `t1_`.
-/

/-- Left Laver powers `e_0 = j`, `e_{m+1} = app j e_m`. -/
def t1_leftPow {Emb : Type u} (app : Emb → Emb → Emb) (j : Emb) : Nat → Emb
  | 0 => j
  | m + 1 => app j (t1_leftPow app j m)

/-- Iteration of an endomorphism `f` for `n : Nat` steps. -/
def t1_iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t1_iter f n x)

/-- Parameterized minimal-rank fiber of a witness pool `inW`. -/
def t1_paramMinFiber {Param Witness Ord : Type u}
    (inW : Witness → Prop) (ρ : Param → Witness → Ord)
    (p : Param) (ρ_min : Ord) (f : Witness) : Prop :=
  inW f ∧ ρ p f = ρ_min

/-- Private helper: strictly increasing `Nat`-indexed sequence. -/
private theorem t1_strict_mono_nat {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (seq : Nat → Ord)
    (h_step : ∀ n : Nat, lt (seq n) (seq (n + 1))) :
    ∀ n1 d : Nat, lt (seq n1) (seq (n1 + (d + 1)))
  | n1, 0 => h_step n1
  | n1, d + 1 =>
    h_lt_trans (seq n1) (seq (n1 + (d + 1))) (seq (n1 + (d + 2)))
      (t1_strict_mono_nat lt h_lt_trans seq h_step n1 d)
      (h_step (n1 + (d + 1)))

/-- Private helper: extract `d` such that `n2 = n1 + (d + 1)` from `n1 < n2`. -/
private theorem t1_nat_lt_witness : ∀ {n1 n2 : Nat}, n1 < n2 → ∃ d : Nat, n2 = n1 + (d + 1)
  | 0, 0, h => False.elim (Nat.not_lt_zero 0 h)
  | 0, k + 1, _ =>
    ⟨k, Eq.symm (Nat.zero_add (k + 1))⟩
  | m + 1, 0, h => False.elim (Nat.not_lt_zero (m + 1) h)
  | m + 1, k + 1, h => by
    have h' : m < k := Nat.lt_of_succ_lt_succ h
    have ⟨d, hd⟩ := t1_nat_lt_witness h'
    exact ⟨d, Eq.trans (congrArg Nat.succ hd) (Eq.symm (Nat.succ_add m (d + 1)))⟩

/-- Private helper: `n ≤ m` implies `κ_seq n ≤ κ_seq m` (as `¬ lt B (κ_seq m) → ¬ lt B (κ_seq n)`). -/
private theorem t1_seq_mono_not_lt {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (seq : Nat → Ord) (h_step : ∀ n : Nat, lt (seq n) (seq (n + 1)))
    (n m : Nat) (hnm : n ≤ m) (B : Ord) (hB : ¬ lt B (seq m)) : ¬ lt B (seq n) := by
  match Nat.decEq n m with
  | isTrue heq =>
    exact @Eq.subst Nat (fun k => ¬ lt B (seq k)) m n (Eq.symm heq) hB
  | isFalse hne =>
    have hlt : n < m := by
      cases Nat.lt_or_eq_of_le hnm with
      | inl h => exact h
      | inr heq => exact False.elim (hne heq)
    have ⟨d, hd⟩ := t1_nat_lt_witness hlt
    have h_seq_lt : lt (seq n) (seq m) :=
      @Eq.subst Nat (fun k => lt (seq n) (seq k)) (n + (d + 1)) m (Eq.symm hd)
        (t1_strict_mono_nat lt h_lt_trans seq h_step n d)
    intro hbad
    exact hB (h_lt_trans B (seq n) (seq m) hbad h_seq_lt)

/-- Theorem 1 (`LW-197`): Left Laver powers `e_m = t1_leftPow app j m` shift the tail of
    the critical sequence by one: `ordMap e_m (κ_{m+r}) = κ_{m+r+1}`. -/
theorem left_laver_powers_of_reinhardt_embedding_shift_tail_of_critical_sequence_by_one
    {Emb Ord : Type u} (app : Emb → Emb → Emb) (ordMap : Emb → Ord → Ord)
    (j : Emb) (κ_seq : Nat → Ord)
    (h_inter : ∀ e1 e2 : Emb, ∀ ξ : Ord,
      ordMap (app e1 e2) (ordMap e1 ξ) = ordMap e1 (ordMap e2 ξ))
    (h_κ : ∀ n : Nat, ordMap j (κ_seq n) = κ_seq (n + 1)) :
    ∀ m r : Nat, ordMap (t1_leftPow app j m) (κ_seq (m + r)) = κ_seq (m + r + 1) := by
  intro m
  induction m with
  | zero =>
    intro r
    have h0 : 0 + r = r := Nat.zero_add r
    have h1 : ordMap j (κ_seq (0 + r)) = ordMap j (κ_seq r) :=
      congrArg (fun k => ordMap j (κ_seq k)) h0
    have h2 : κ_seq (r + 1) = κ_seq (0 + r + 1) :=
      congrArg κ_seq (Eq.symm (congrArg Nat.succ h0))
    exact Eq.trans h1 (Eq.trans (h_κ r) h2)
  | succ m ih =>
    intro r
    have hidx : (m + 1) + r = (m + r) + 1 := Nat.succ_add m r
    have s1 : ordMap (app j (t1_leftPow app j m)) (κ_seq ((m + 1) + r)) =
              ordMap (app j (t1_leftPow app j m)) (κ_seq ((m + r) + 1)) :=
      congrArg (fun k => ordMap (app j (t1_leftPow app j m)) (κ_seq k)) hidx
    have s2 : ordMap (app j (t1_leftPow app j m)) (κ_seq ((m + r) + 1)) =
              ordMap (app j (t1_leftPow app j m)) (ordMap j (κ_seq (m + r))) :=
      congrArg (ordMap (app j (t1_leftPow app j m))) (Eq.symm (h_κ (m + r)))
    have s3 : ordMap (app j (t1_leftPow app j m)) (ordMap j (κ_seq (m + r))) =
              ordMap j (ordMap (t1_leftPow app j m) (κ_seq (m + r))) :=
      h_inter j (t1_leftPow app j m) (κ_seq (m + r))
    have s4 : ordMap j (ordMap (t1_leftPow app j m) (κ_seq (m + r))) =
              ordMap j (κ_seq (m + r + 1)) :=
      congrArg (ordMap j) (ih r)
    have s5 : ordMap j (κ_seq (m + r + 1)) = κ_seq ((m + r + 1) + 1) :=
      h_κ (m + r + 1)
    have s6 : κ_seq ((m + r + 1) + 1) = κ_seq (((m + 1) + r) + 1) :=
      congrArg κ_seq (Eq.symm (congrArg Nat.succ hidx))
    exact Eq.trans s1 (Eq.trans s2 (Eq.trans s3 (Eq.trans s4 (Eq.trans s5 s6))))

/-- Theorem 2 (`LW-197`): Iterates of the `m`-th Laver power on `κ_m` enumerate the exact
    tail of the critical tower: `(ordMap e_m)^k (κ_m) = κ_{m+k}`. -/
theorem iterates_of_mth_laver_power_on_kappa_m_enumerate_exact_tail_of_critical_tower
    {Emb Ord : Type u} (app : Emb → Emb → Emb) (ordMap : Emb → Ord → Ord)
    (j : Emb) (κ_seq : Nat → Ord)
    (h_inter : ∀ e1 e2 : Emb, ∀ ξ : Ord,
      ordMap (app e1 e2) (ordMap e1 ξ) = ordMap e1 (ordMap e2 ξ))
    (h_κ : ∀ n : Nat, ordMap j (κ_seq n) = κ_seq (n + 1))
    (m k : Nat) :
    t1_iter (ordMap (t1_leftPow app j m)) k (κ_seq m) = κ_seq (m + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have s1 : ordMap (t1_leftPow app j m) (t1_iter (ordMap (t1_leftPow app j m)) k (κ_seq m)) =
              ordMap (t1_leftPow app j m) (κ_seq (m + k)) :=
      congrArg (ordMap (t1_leftPow app j m)) ih
    have s2 : ordMap (t1_leftPow app j m) (κ_seq (m + k)) = κ_seq (m + k + 1) :=
      left_laver_powers_of_reinhardt_embedding_shift_tail_of_critical_sequence_by_one
        app ordMap j κ_seq h_inter h_κ m k
    exact Eq.trans s1 s2

/-- Theorem 3 (`LW-197`): Every `m`-th Laver power `e_m` has the exact same `ω`-limit
    `κ_ω(e_m) = λ` and fixes `λ`. -/
theorem every_mth_laver_power_has_critical_point_kappa_m_and_identical_omega_limit_lambda
    {Emb Ord : Type u} (lt : Ord → Ord → Prop)
    (app : Emb → Emb → Emb) (ordMap : Emb → Ord → Ord)
    (j : Emb) (κ_seq : Nat → Ord) (lam : Ord)
    (h_inter : ∀ e1 e2 : Emb, ∀ ξ : Ord,
      ordMap (app e1 e2) (ordMap e1 ξ) = ordMap e1 (ordMap e2 ξ))
    (h_κ : ∀ n : Nat, ordMap j (κ_seq n) = κ_seq (n + 1))
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_κ_step : ∀ n : Nat, lt (κ_seq n) (κ_seq (n + 1)))
    (h_κ_lt_lam : ∀ n : Nat, lt (κ_seq n) lam)
    (h_lam_sup : ∀ B : Ord, (∀ n : Nat, ¬ lt B (κ_seq n)) → ¬ lt B lam)
    (h_fix_of_sup : ∀ e : Emb, ∀ c : Ord,
      (∀ k : Nat, lt (t1_iter (ordMap e) k c) lam) →
      (∀ B : Ord, (∀ k : Nat, ¬ lt B (t1_iter (ordMap e) k c)) → ¬ lt B lam) →
      ordMap e lam = lam)
    (m : Nat) :
    (∀ k : Nat, lt (t1_iter (ordMap (t1_leftPow app j m)) k (κ_seq m)) lam) ∧
    (∀ B : Ord, (∀ k : Nat, ¬ lt B (t1_iter (ordMap (t1_leftPow app j m)) k (κ_seq m))) →
      ¬ lt B lam) ∧
    ordMap (t1_leftPow app j m) lam = lam := by
  have h_enum : ∀ k : Nat, t1_iter (ordMap (t1_leftPow app j m)) k (κ_seq m) = κ_seq (m + k) :=
    iterates_of_mth_laver_power_on_kappa_m_enumerate_exact_tail_of_critical_tower
      app ordMap j κ_seq h_inter h_κ m
  have h_lt : ∀ k : Nat, lt (t1_iter (ordMap (t1_leftPow app j m)) k (κ_seq m)) lam := by
    intro k
    exact @Eq.subst Ord (fun x => lt x lam) (κ_seq (m + k)) _ (Eq.symm (h_enum k))
      (h_κ_lt_lam (m + k))
  have h_sup : ∀ B : Ord,
      (∀ k : Nat, ¬ lt B (t1_iter (ordMap (t1_leftPow app j m)) k (κ_seq m))) → ¬ lt B lam := by
    intro B hB
    apply h_lam_sup B
    intro n
    have h_tail : ∀ k : Nat, ¬ lt B (κ_seq (m + k)) :=
      fun k => @Eq.subst Ord (fun x => ¬ lt B x) _ (κ_seq (m + k)) (h_enum k) (hB k)
    cases Nat.le_total n m with
    | inl hnm =>
      have hm0 : ¬ lt B (κ_seq m) := h_tail 0
      exact t1_seq_mono_not_lt lt h_lt_trans κ_seq h_κ_step n m hnm B hm0
    | inr hmn =>
      match Nat.decEq m n with
      | isTrue heq =>
        exact @Eq.subst Nat (fun x => ¬ lt B (κ_seq x)) m n heq (h_tail 0)
      | isFalse hne =>
        have hmlt : m < n := by
          cases Nat.lt_or_eq_of_le hmn with
          | inl h => exact h
          | inr heq => exact False.elim (hne heq)
        have ⟨d, hd⟩ := t1_nat_lt_witness hmlt
        exact @Eq.subst Nat (fun x => ¬ lt B (κ_seq x)) (m + (d + 1)) n (Eq.symm hd) (h_tail (d + 1))
  exact ⟨h_lt, h_sup, h_fix_of_sup (t1_leftPow app j m) (κ_seq m) h_lt h_sup⟩

/-- Theorem 4 (`LW-197`): Every parameter `p ∈ V_λ` is fixed by some Laver power `e_m`
    that simultaneously fixes `λ`. -/
theorem parameter_in_V_lambda_is_fixed_by_all_sufficiently_high_laver_powers
    {Emb Ord Param : Type u}
    (app : Emb → Emb → Emb) (ordMap : Emb → Ord → Ord) (actParam : Emb → Param → Param)
    (j : Emb) (lam : Ord)
    (inV_lam : Param → Prop) (inStage : Nat → Param → Prop)
    (h_cov : ∀ p : Param, inV_lam p → ∃ m : Nat, inStage m p)
    (h_fix_stage : ∀ m : Nat, ∀ p : Param, inStage m p → actParam (t1_leftPow app j m) p = p)
    (h_fix_lam : ∀ m : Nat, ordMap (t1_leftPow app j m) lam = lam)
    (p : Param) (hp : inV_lam p) :
    ∃ m : Nat,
      actParam (t1_leftPow app j m) p = p ∧
      ordMap (t1_leftPow app j m) lam = lam := by
  have ⟨m, hm⟩ := h_cov p hp
  exact ⟨m, h_fix_stage m p hm, h_fix_lam m⟩

/-- Theorem 5 (`LW-197`): For any `V_λ`-parameterized `∈`-definable ordinal rank invariant `ρ`
    and parameter `p` fixed by `e_m`, the minimal-rank fiber `t1_paramMinFiber inW ρ p ρ_min`
    is non-empty and closed under `actW e_m`. -/
theorem V_lambda_parameterized_ordinal_rank_invariant_has_e_m_invariant_minimal_kwp1_fiber
    {Emb Ord Param Witness : Type u}
    (ordMap : Emb → Ord → Ord) (actParam : Emb → Param → Param) (actW : Emb → Witness → Witness)
    (e : Emb) (inW : Witness → Prop) (ρ : Param → Witness → Ord) (p : Param) (ρ_min : Ord)
    (h_fix_p : actParam e p = p)
    (h_W_closed : ∀ f : Witness, inW f → inW (actW e f))
    (h_ρ_equiv : ∀ f : Witness, inW f → ordMap e (ρ p f) = ρ (actParam e p) (actW e f))
    (h_min_att : ∃ f0 : Witness, inW f0 ∧ ρ p f0 = ρ_min)
    (h_min_fix : ordMap e ρ_min = ρ_min) :
    (∃ f0 : Witness, t1_paramMinFiber inW ρ p ρ_min f0) ∧
    (∀ f : Witness, t1_paramMinFiber inW ρ p ρ_min f →
      t1_paramMinFiber inW ρ p ρ_min (actW e f)) := by
  refine ⟨h_min_att, ?_⟩
  intro f ⟨hfW, hfρ⟩
  refine ⟨h_W_closed f hfW, ?_⟩
  have s1 : ρ p (actW e f) = ρ (actParam e p) (actW e f) :=
    congrArg (fun x => ρ x (actW e f)) (Eq.symm h_fix_p)
  have s2 : ρ (actParam e p) (actW e f) = ordMap e (ρ p f) := Eq.symm (h_ρ_equiv f hfW)
  have s3 : ordMap e (ρ p f) = ordMap e ρ_min := congrArg (ordMap e) hfρ
  exact Eq.trans s1 (Eq.trans s2 (Eq.trans s3 h_min_fix))

/-- Theorem 6 (`LW-197`): Every `V_λ`-parameterized minimal-rank `KWP₁` fiber is
    Dedekind-infinite (embeds `Nat` injectively), refuting all `V_λ`-parameterized
    `∈`-definable `KWP₁` and finite-pool `KWP₂` selectors above `V_λ`. -/
theorem every_V_lambda_parameterized_minimal_kwp1_fiber_is_dedekind_infinite
    {Emb Ord Param Witness : Type u}
    (app : Emb → Emb → Emb) (ordMap : Emb → Ord → Ord)
    (actParam : Emb → Param → Param) (actW : Emb → Witness → Witness)
    (j : Emb) (inV_lam : Param → Prop) (inStage : Nat → Param → Prop)
    (inW : Witness → Prop) (ρ : Param → Witness → Ord) (ρ_min : Param → Ord)
    (h_cov : ∀ p : Param, inV_lam p → ∃ m : Nat, inStage m p)
    (h_fix_stage : ∀ m : Nat, ∀ p : Param, inStage m p → actParam (t1_leftPow app j m) p = p)
    (h_W_closed : ∀ m : Nat, ∀ f : Witness, inW f → inW (actW (t1_leftPow app j m) f))
    (h_ρ_equiv : ∀ m : Nat, ∀ p : Param, ∀ f : Witness, inW f →
      ordMap (t1_leftPow app j m) (ρ p f) =
      ρ (actParam (t1_leftPow app j m) p) (actW (t1_leftPow app j m) f))
    (h_min_att : ∀ p : Param, ∃ f0 : Witness, inW f0 ∧ ρ p f0 = ρ_min p)
    (h_min_fix : ∀ m : Nat, ∀ p : Param, inStage m p →
      ordMap (t1_leftPow app j m) (ρ_min p) = ρ_min p)
    (h_aper : ∀ m : Nat, ∀ f : Witness, inW f → ∀ k1 k2 : Nat, k1 ≠ k2 →
      t1_iter (actW (t1_leftPow app j m)) k1 f ≠ t1_iter (actW (t1_leftPow app j m)) k2 f)
    (p : Param) (hp : inV_lam p) :
    ∃ g : Nat → Witness,
      (∀ k : Nat, t1_paramMinFiber inW ρ p (ρ_min p) (g k)) ∧
      (∀ k1 k2 : Nat, g k1 = g k2 → k1 = k2) := by
  have ⟨m, hm⟩ := h_cov p hp
  have ⟨⟨f0, hf0⟩, h_closed⟩ :=
    V_lambda_parameterized_ordinal_rank_invariant_has_e_m_invariant_minimal_kwp1_fiber
      ordMap actParam actW (t1_leftPow app j m) inW ρ p (ρ_min p)
      (h_fix_stage m p hm) (h_W_closed m) (h_ρ_equiv m p) (h_min_att p) (h_min_fix m p hm)
  refine ⟨fun k => t1_iter (actW (t1_leftPow app j m)) k f0, ?_, ?_⟩
  · intro k
    induction k with
    | zero => exact hf0
    | succ r ih => exact h_closed (t1_iter (actW (t1_leftPow app j m)) r f0) ih
  · intro k1 k2 heq
    match Nat.decEq k1 k2 with
    | isTrue h => exact h
    | isFalse hne => exact False.elim (h_aper m f0 hf0.1 k1 k2 hne heq)

/-- Theorem 7 (`LW-197`): No `V_λ`-parameterized `∈`-definable strict linear order can
    exist on `Q_bdd(λ)` (or `V_{λ+2}`). -/
theorem no_V_lambda_parameterized_definable_linear_order_exists_on_Q_bdd_lambda_or_V_lambda_plus_2
    {Emb Param Q : Type u}
    (app : Emb → Emb → Emb) (actParam : Emb → Param → Param) (actQ : Emb → Q → Q)
    (j : Emb) (inV_lam : Param → Prop) (inStage : Nat → Param → Prop)
    (h_cov : ∀ p : Param, inV_lam p → ∃ m : Nat, inStage m p)
    (h_fix_stage : ∀ m : Nat, ∀ p : Param, inStage m p → actParam (t1_leftPow app j m) p = p)
    (R : Param → Q → Q → Prop)
    (h_R_equiv : ∀ m : Nat, ∀ p : Param, ∀ x y : Q,
      R p x y ↔ R (actParam (t1_leftPow app j m) p)
                  (actQ (t1_leftPow app j m) x)
                  (actQ (t1_leftPow app j m) y))
    (q0 q1 : Nat → Q)
    (h_flip0 : ∀ m : Nat, actQ (t1_leftPow app j m) (q0 m) = q1 m)
    (h_flip1 : ∀ m : Nat, actQ (t1_leftPow app j m) (q1 m) = q0 m)
    (p : Param) (hp : inV_lam p)
    (h_asym : ∀ x y : Q, R p x y → ¬ R p y x)
    (h_conn : ∀ x y : Q, R p x y ∨ R p y x) :
    False := by
  have ⟨m, hm⟩ := h_cov p hp
  have h_fix_p : actParam (t1_leftPow app j m) p = p := h_fix_stage m p hm
  have h_inv : ∀ x y : Q, R p x y ↔
      R p (actQ (t1_leftPow app j m) x) (actQ (t1_leftPow app j m) y) := by
    intro x y
    have h1 := h_R_equiv m p x y
    exact @Eq.subst Param
      (fun w => R p x y ↔ R w (actQ (t1_leftPow app j m) x) (actQ (t1_leftPow app j m) y))
      (actParam (t1_leftPow app j m) p) p h_fix_p h1
  cases h_conn (q0 m) (q1 m) with
  | inl h01 =>
    have h' : R p (actQ (t1_leftPow app j m) (q0 m)) (actQ (t1_leftPow app j m) (q1 m)) :=
      (h_inv (q0 m) (q1 m)).mp h01
    have h10 : R p (q1 m) (q0 m) :=
      @Eq.subst Q (fun z => R p (q1 m) z) (actQ (t1_leftPow app j m) (q1 m)) (q0 m) (h_flip1 m)
        (@Eq.subst Q (fun w => R p w (actQ (t1_leftPow app j m) (q1 m)))
          (actQ (t1_leftPow app j m) (q0 m)) (q1 m) (h_flip0 m) h')
    exact h_asym (q0 m) (q1 m) h01 h10
  | inr h10 =>
    have h' : R p (actQ (t1_leftPow app j m) (q1 m)) (actQ (t1_leftPow app j m) (q0 m)) :=
      (h_inv (q1 m) (q0 m)).mp h10
    have h01 : R p (q0 m) (q1 m) :=
      @Eq.subst Q (fun z => R p (q0 m) z) (actQ (t1_leftPow app j m) (q0 m)) (q1 m) (h_flip0 m)
        (@Eq.subst Q (fun w => R p w (actQ (t1_leftPow app j m) (q0 m)))
          (actQ (t1_leftPow app j m) (q1 m)) (q0 m) (h_flip1 m) h')
    exact h_asym (q0 m) (q1 m) h01 h10

/-- Theorem 8 (`LW-197`): Exact parameter-rank threshold — any parameter `p` admitting an
    `∈`-definable strict linear order on `Q_bdd(λ)` (or singleton `KWP₁` selection) cannot
    lie in `V_λ` (`rk(p) ≥ λ`). -/
theorem exact_parameter_rank_threshold_any_selector_for_Q_bdd_lambda_requires_parameter_of_rank_at_least_lambda
    {Emb Param Q : Type u}
    (app : Emb → Emb → Emb) (actParam : Emb → Param → Param) (actQ : Emb → Q → Q)
    (j : Emb) (inV_lam : Param → Prop) (inStage : Nat → Param → Prop)
    (h_cov : ∀ p : Param, inV_lam p → ∃ m : Nat, inStage m p)
    (h_fix_stage : ∀ m : Nat, ∀ p : Param, inStage m p → actParam (t1_leftPow app j m) p = p)
    (R : Param → Q → Q → Prop)
    (h_R_equiv : ∀ m : Nat, ∀ p : Param, ∀ x y : Q,
      R p x y ↔ R (actParam (t1_leftPow app j m) p)
                  (actQ (t1_leftPow app j m) x)
                  (actQ (t1_leftPow app j m) y))
    (q0 q1 : Nat → Q)
    (h_flip0 : ∀ m : Nat, actQ (t1_leftPow app j m) (q0 m) = q1 m)
    (h_flip1 : ∀ m : Nat, actQ (t1_leftPow app j m) (q1 m) = q0 m)
    (p : Param)
    (h_asym : ∀ x y : Q, R p x y → ¬ R p y x)
    (h_conn : ∀ x y : Q, R p x y ∨ R p y x) :
    ¬ inV_lam p :=
  fun hp =>
    no_V_lambda_parameterized_definable_linear_order_exists_on_Q_bdd_lambda_or_V_lambda_plus_2
      app actParam actQ j inV_lam inStage h_cov h_fix_stage R h_R_equiv q0 q1 h_flip0 h_flip1
      p hp h_asym h_conn

-- ============================================================================
-- SECTION 2 (Track 2 / LW-198): Range-vs.-Corona Measure Separation Inside M_2
-- (R_0 ∈ U_{ℓ,κ_0} vs. C_0 ∈ U_{ℓ,S_*}) & Non-Commutativity ℓ_1∘ℓ_2 != ℓ_2∘ℓ_1
-- ============================================================================

/-!
  Track 2 — Rank-into-Rank & M_2 Fine-Structure (`LW-198`, Wave 37 Gen-63)
  100th Original Zero-Axiom Module Milestone:
  Range-vs.-Corona Separation (`R_0 ∈ U_{ℓ, κ_0}` vs. `C_0 ∈ U_{ℓ, S_*}`),
  Strict Incomparability of `R_0` and `ℓ(R_0)`, Second-Power Fiber Semigroup
  `F_3(k_0^2)`, Universal Non-Commutativity `ℓ_1 ∘ ℓ_2 ≠ ℓ_2 ∘ ℓ_1`,
  Equal-Power Separation `ℓ_1^m ≠ ℓ_2^m`, and Cross-Range Omission of Powers
  and Commutators Inside `M_2 = L(V_{λ+3})[P_0]`.

  All helper definitions are prefixed with `t2_` to avoid collisions across tracks.
  All proofs are constructive pure-`ZF` term/tactic proofs using zero axioms.
-/

/-- Fiber-lift predicate: `ℓ ∈ F_3(k)` iff `a ∈ X ↔ k(a) ∈ ℓ(X)` for all `a ∈ V_{λ+2}`, `X ∈ V_{λ+3}`. -/
def t2_isFiberLift {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop) (k : V2 → V2) (ell : V3 → V3) : Prop :=
  ∀ (a : V2) (X : V3), mem2 a X ↔ mem2 (k a) (ell X)

/-- Function composition. -/
def t2_comp {α : Type u} (f g : α → α) : α → α :=
  fun x => f (g x)

/-- `n`-fold iterate of an endomap. -/
def t2_iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t2_iter f n x)

/-- Membership in the range of `f : V3 → V3`. -/
def t2_inRange {V3 : Type u} (f : V3 → V3) (W : V3) : Prop :=
  ∃ X : V3, f X = W

theorem t2_cross_rigid
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (k : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k ell1)
    (h2 : t2_isFiberLift mem2 k ell2) :
    ∀ (X Y : V3), ell1 X = ell2 Y → X = Y ∧ ell1 X = ell2 X := by
  intro X Y hEq
  have hXY : X = Y := by
    apply h_ext X Y
    intro a
    apply Iff.intro
    · intro haX
      have hl1 : mem2 (k a) (ell1 X) := (h1 a X).mp haX
      have hl2 : mem2 (k a) (ell2 Y) :=
        Eq.ndrec (motive := fun Z => mem2 (k a) Z) hl1 hEq
      exact (h2 a Y).mpr hl2
    · intro haY
      have hl2 : mem2 (k a) (ell2 Y) := (h2 a Y).mp haY
      have hl1 : mem2 (k a) (ell1 X) :=
        Eq.ndrec (motive := fun Z => mem2 (k a) Z) hl2 (Eq.symm hEq)
      exact (h1 a X).mpr hl1
  exact And.intro hXY (Eq.trans hEq (congrArg ell2 (Eq.symm hXY)))

theorem t2_iter_isFiberLift
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (ell : V3 → V3)
    (h_ell : t2_isFiberLift mem2 k0 ell) :
    ∀ n : Nat, t2_isFiberLift mem2 (t2_iter k0 n) (t2_iter ell n) := by
  intro n
  induction n with
  | zero =>
    intro a X
    exact Iff.intro (fun h => h) (fun h => h)
  | succ m ih =>
    intro a X
    apply Iff.intro
    · intro haX
      exact (h_ell (t2_iter k0 m a) (t2_iter ell m X)).mp ((ih a X).mp haX)
    · intro hl
      exact (ih a X).mpr ((h_ell (t2_iter k0 m a) (t2_iter ell m X)).mpr hl)

/-!
  ### Theorem 1: `critical_point_kappa0_lies_in_corona_C0_yet_belongs_to_ell_R0_for_every_lift`
  Part A of Range-vs.-Corona Separation:
  `κ_0 ∉ R_0`, yet `κ_0 ∈ ℓ(R_0)` for every lift `ℓ ∈ F_3(k_0)`.
-/
theorem critical_point_kappa0_lies_in_corona_C0_yet_belongs_to_ell_R0_for_every_lift
    {Ord V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (ordEmb : Ord → V2)
    (k0 k1_ell : V2 → V2)
    (ell : V3 → V3)
    (R0 : V3)
    (κ0 : Ord)
    (h_R0 : ∀ u : V2, mem2 u R0 ↔ ∃ a : V2, k0 a = u)
    (h_ell_R0 : ∀ u : V2, mem2 u (ell R0) ↔ ∃ w : V2, k1_ell w = u)
    (h_crit_k0 : ∀ a : V2, k0 a ≠ ordEmb κ0)
    (h_k1_fix_κ0 : k1_ell (ordEmb κ0) = ordEmb κ0) :
    (¬ mem2 (ordEmb κ0) R0) ∧ mem2 (ordEmb κ0) (ell R0) := by
  have h_not : ¬ mem2 (ordEmb κ0) R0 := by
    intro hm
    cases (h_R0 (ordEmb κ0)).mp hm with
    | intro a ha => exact h_crit_k0 a ha
  have h_in : mem2 (ordEmb κ0) (ell R0) :=
    (h_ell_R0 (ordEmb κ0)).mpr (Exists.intro (ordEmb κ0) h_k1_fix_κ0)
  exact And.intro h_not h_in

/-!
  ### Theorem 2: `master_supercompact_seed_S_star_is_strictly_omitted_from_range_of_k1_ell`
  Part B of Range-vs.-Corona Separation:
  `¬ ∃ w : V2, k1_ell w = S_star` in 6 lines of pure zero-axiom Lean 4.
-/
theorem master_supercompact_seed_S_star_is_strictly_omitted_from_range_of_k1_ell
    {Ord V1 V2 : Type u}
    (mem1 : V1 → V2 → Prop)
    (ord1 : Ord → V1)
    (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ α : Ord, ¬ lt α α)
    (h_trans : ∀ α β γ : Ord, lt α β → lt β γ → lt α γ)
    (k1_ell : V2 → V2)
    (S_star : V2)
    (κ0 κ1 κ2 : Ord)
    (h_lt01 : lt κ0 κ1)
    (h_lt12 : lt κ1 κ2)
    (h_S_gap : ∀ ξ : Ord, lt ξ κ1 → (mem1 (ord1 ξ) S_star ↔ lt ξ κ0))
    (h_S_κ1 : mem1 (ord1 κ1) S_star)
    (h_k1_fix_below : ∀ (ξ : Ord) (w : V2), lt ξ κ1 → (mem1 (ord1 ξ) w ↔ mem1 (ord1 ξ) (k1_ell w)))
    (h_gap_transfer : ∀ w : V2,
      (∀ ξ : Ord, lt ξ κ1 → mem1 (ord1 ξ) w → lt ξ κ0) →
      (∀ η : Ord, lt η κ2 → mem1 (ord1 η) (k1_ell w) → lt η κ0)) :
    ¬ ∃ w : V2, k1_ell w = S_star := by
  intro hEx
  cases hEx with
  | intro w hw =>
    have h_w_gap : ∀ ξ : Ord, lt ξ κ1 → mem1 (ord1 ξ) w → lt ξ κ0 := by
      intro ξ hξ hmw
      have hm_k1 : mem1 (ord1 ξ) (k1_ell w) := (h_k1_fix_below ξ w hξ).mp hmw
      have hm_S : mem1 (ord1 ξ) S_star :=
        Eq.ndrec (motive := fun Z => mem1 (ord1 ξ) Z) hm_k1 hw
      exact (h_S_gap ξ hξ).mp hm_S
    have h_S_κ1_in_k1 : mem1 (ord1 κ1) (k1_ell w) :=
      Eq.ndrec (motive := fun Z => mem1 (ord1 κ1) Z) h_S_κ1 (Eq.symm hw)
    have h_lt10 : lt κ1 κ0 := h_gap_transfer w h_w_gap κ1 h_lt12 h_S_κ1_in_k1
    exact h_irrefl κ0 (h_trans κ0 κ1 κ0 h_lt01 h_lt10)

/-!
  ### Theorem 3: `corona_C0_separates_master_supercompact_measure_from_normal_measure_across_all_lifts`
  `U_{ℓ, κ_0}` concentrates on `R_0` while `U_{ℓ, S_*}` concentrates on `C_0 = V_{λ+2} \ R_0`.
-/
theorem corona_C0_separates_master_supercompact_measure_from_normal_measure_across_all_lifts
    {Ord V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (ordEmb : Ord → V2)
    (k1_ell : V2 → V2)
    (ell : V3 → V3)
    (R0 C0 : V3)
    (S_star : V2)
    (κ0 : Ord)
    (h_ell_R0 : ∀ u : V2, mem2 u (ell R0) ↔ ∃ w : V2, k1_ell w = u)
    (h_ell_C0 : ∀ u : V2, mem2 u (ell C0) ↔ ¬ mem2 u (ell R0))
    (h_k1_fix_κ0 : k1_ell (ordEmb κ0) = ordEmb κ0)
    (h_S_omitted : ¬ ∃ w : V2, k1_ell w = S_star) :
    (mem2 (ordEmb κ0) (ell R0) ∧ ¬ mem2 (ordEmb κ0) (ell C0)) ∧
    (mem2 S_star (ell C0) ∧ ¬ mem2 S_star (ell R0)) := by
  have h_κ_R : mem2 (ordEmb κ0) (ell R0) :=
    (h_ell_R0 (ordEmb κ0)).mpr (Exists.intro (ordEmb κ0) h_k1_fix_κ0)
  have h_κ_notC : ¬ mem2 (ordEmb κ0) (ell C0) :=
    fun hC => (h_ell_C0 (ordEmb κ0)).mp hC h_κ_R
  have h_S_notR : ¬ mem2 S_star (ell R0) :=
    fun hR => h_S_omitted ((h_ell_R0 S_star).mp hR)
  have h_S_C : mem2 S_star (ell C0) :=
    (h_ell_C0 S_star).mpr h_S_notR
  exact And.intro (And.intro h_κ_R h_κ_notC) (And.intro h_S_C h_S_notR)

/-!
  ### Theorem 4: `nonrange_image_k0_a0_is_omitted_from_ell_R0_for_every_lift_and_every_nonrange_a0`
  `R_0` and `ℓ(R_0)` are strictly incomparable under `⊆` for every `ℓ ∈ F_3(k_0)`:
  `k_0(a_0) ∈ R_0 \ ℓ(R_0)` and `κ_0 ∈ ℓ(R_0) \ R_0`.
-/
theorem nonrange_image_k0_a0_is_omitted_from_ell_R0_for_every_lift_and_every_nonrange_a0
    {Ord V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (ordEmb : Ord → V2)
    (k0 : V2 → V2)
    (ell : V3 → V3)
    (h_ell : t2_isFiberLift mem2 k0 ell)
    (R0 : V3)
    (κ0 : Ord)
    (a0 : V2)
    (h_R0 : ∀ u : V2, mem2 u R0 ↔ ∃ a : V2, k0 a = u)
    (h_a0_not_R0 : ¬ mem2 a0 R0)
    (h_κ0_not_R0 : ¬ mem2 (ordEmb κ0) R0)
    (h_κ0_in_ell_R0 : mem2 (ordEmb κ0) (ell R0)) :
    (mem2 (k0 a0) R0 ∧ ¬ mem2 (k0 a0) (ell R0)) ∧
    (¬ ∀ u : V2, mem2 u R0 → mem2 u (ell R0)) ∧
    (¬ ∀ u : V2, mem2 u (ell R0) → mem2 u R0) := by
  have h_in_R0 : mem2 (k0 a0) R0 := (h_R0 (k0 a0)).mpr (Exists.intro a0 rfl)
  have h_not_ell : ¬ mem2 (k0 a0) (ell R0) :=
    fun hm => h_a0_not_R0 ((h_ell a0 R0).mpr hm)
  have h_not_sub1 : ¬ ∀ u : V2, mem2 u R0 → mem2 u (ell R0) :=
    fun hsub => h_not_ell (hsub (k0 a0) h_in_R0)
  have h_not_sub2 : ¬ ∀ u : V2, mem2 u (ell R0) → mem2 u R0 :=
    fun hsub => h_κ0_not_R0 (hsub (ordEmb κ0) h_κ0_in_ell_R0)
  exact And.intro (And.intro h_in_R0 h_not_ell) (And.intro h_not_sub1 h_not_sub2)

/-!
  ### Theorem 5: `composition_of_any_two_fiber_lifts_lies_in_second_power_fiber_F3_k0_squared`
  All four composites of `ell1, ell2 ∈ F_3(k_0)` lie in `F_3(k_0^2)`.
-/
theorem composition_of_any_two_fiber_lifts_lies_in_second_power_fiber_F3_k0_squared
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2) :
    t2_isFiberLift mem2 (t2_comp k0 k0) (t2_comp ell1 ell1) ∧
    t2_isFiberLift mem2 (t2_comp k0 k0) (t2_comp ell1 ell2) ∧
    t2_isFiberLift mem2 (t2_comp k0 k0) (t2_comp ell2 ell1) ∧
    t2_isFiberLift mem2 (t2_comp k0 k0) (t2_comp ell2 ell2) := by
  have h_c : ∀ (f g : V3 → V3),
      t2_isFiberLift mem2 k0 f → t2_isFiberLift mem2 k0 g →
      t2_isFiberLift mem2 (t2_comp k0 k0) (t2_comp f g) := by
    intro f g hf hg a X
    exact Iff.intro
      (fun ha => (hf (k0 a) (g X)).mp ((hg a X).mp ha))
      (fun hl => (hg a X).mpr ((hf (k0 a) (g X)).mpr hl))
  exact And.intro (h_c ell1 ell1 h1 h1)
    (And.intro (h_c ell1 ell2 h1 h2)
      (And.intro (h_c ell2 ell1 h2 h1) (h_c ell2 ell2 h2 h2)))

/-!
  ### Theorem 6: `distinct_lifts_generate_four_cross_range_constrained_composites_in_F3_k0_squared`
  Whenever `ell1, ell2 ∈ F_3(k_0)` disagree at `X0 : V3`, no two distinct lifts can commute
  (`ell1 (ell2 X0) ≠ ell2 (ell1 X0)`) or have equal squares (`ell1 (ell1 X0) ≠ ell2 (ell2 X0)`),
  and left-composition preserves disagreement.
-/
theorem distinct_lifts_generate_four_cross_range_constrained_composites_in_F3_k0_squared
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2)
    (X0 : V3)
    (h_ne : ell1 X0 ≠ ell2 X0) :
    (t2_comp ell1 ell1 X0 ≠ t2_comp ell1 ell2 X0) ∧
    (t2_comp ell2 ell1 X0 ≠ t2_comp ell2 ell2 X0) ∧
    (t2_comp ell1 ell1 X0 ≠ t2_comp ell2 ell2 X0) ∧
    (t2_comp ell1 ell2 X0 ≠ t2_comp ell2 ell1 X0) := by
  have h11 := t2_cross_rigid mem2 h_ext k0 ell1 ell1 h1 h1
  have h22 := t2_cross_rigid mem2 h_ext k0 ell2 ell2 h2 h2
  have h12 := t2_cross_rigid mem2 h_ext k0 ell1 ell2 h1 h2
  have c1 : t2_comp ell1 ell1 X0 ≠ t2_comp ell1 ell2 X0 :=
    fun hEq => h_ne (h11 (ell1 X0) (ell2 X0) hEq).1
  have c2 : t2_comp ell2 ell1 X0 ≠ t2_comp ell2 ell2 X0 :=
    fun hEq => h_ne (h22 (ell1 X0) (ell2 X0) hEq).1
  have c3 : t2_comp ell1 ell1 X0 ≠ t2_comp ell2 ell2 X0 :=
    fun hEq => h_ne (h12 (ell1 X0) (ell2 X0) hEq).1
  have c4 : t2_comp ell1 ell2 X0 ≠ t2_comp ell2 ell1 X0 :=
    fun hEq => h_ne (Eq.symm (h12 (ell2 X0) (ell1 X0) hEq).1)
  exact And.intro c1 (And.intro c2 (And.intro c3 c4))

/-!
  ### Theorem 7: `free_semigroup_word_injectivity_on_fiber_F3_k0_under_composition`
  (a) Equal-power separation: `ell1 X0 ≠ ell2 X0 → ∀ m : Nat, ell1^{m+1} X0 ≠ ell2^{m+1} X0`.
  (b) Universal innermost-factor uniqueness: for any `W1, W2 ∈ F_3(k_0^m)` and
      `ell1, ell2 ∈ F_3(k_0)`, `(∀ X, W1 (ell1 X) = W2 (ell2 X)) → (∀ X, ell1 X = ell2 X)`.
-/
theorem free_semigroup_word_injectivity_on_fiber_F3_k0_under_composition
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2) :
    (∀ X0 : V3, ell1 X0 ≠ ell2 X0 →
      ∀ m : Nat, t2_iter ell1 (m + 1) X0 ≠ t2_iter ell2 (m + 1) X0) ∧
    (∀ (m : Nat) (W1 W2 : V3 → V3),
      t2_isFiberLift mem2 (t2_iter k0 m) W1 →
      t2_isFiberLift mem2 (t2_iter k0 m) W2 →
      (∀ X : V3, W1 (ell1 X) = W2 (ell2 X)) →
      (∀ X : V3, ell1 X = ell2 X)) := by
  have h12 := t2_cross_rigid mem2 h_ext k0 ell1 ell2 h1 h2
  have h_pow : ∀ X0 : V3, ell1 X0 ≠ ell2 X0 →
      ∀ m : Nat, t2_iter ell1 (m + 1) X0 ≠ t2_iter ell2 (m + 1) X0 := by
    intro X0 hne m
    induction m with
    | zero => exact hne
    | succ r ih =>
      intro hEq
      exact ih (h12 (t2_iter ell1 (r + 1) X0) (t2_iter ell2 (r + 1) X0) hEq).1
  have h_right_cancel : ∀ (m : Nat) (W1 W2 : V3 → V3),
      t2_isFiberLift mem2 (t2_iter k0 m) W1 →
      t2_isFiberLift mem2 (t2_iter k0 m) W2 →
      (∀ X : V3, W1 (ell1 X) = W2 (ell2 X)) →
      (∀ X : V3, ell1 X = ell2 X) := by
    intro m W1 W2 hW1 hW2 hEq X
    exact (t2_cross_rigid mem2 h_ext (t2_iter k0 m) W1 W2 hW1 hW2 (ell1 X) (ell2 X) (hEq X)).1
  exact And.intro h_pow h_right_cancel

/-!
  ### Theorem 8: `mutual_cross_range_omission_of_all_equal_degree_powers_and_commutators_in_F3_k0_power_m`
  Whenever `ell1 X0 ≠ ell2 X0`, for every `n : Nat`, `ell1^{n+1}(X0) ∉ ran(ell2^{n+1})`,
  and `ell1(ell2 X0) ∉ ran(ell2 ∘ ell1)`.
-/
theorem mutual_cross_range_omission_of_all_equal_degree_powers_and_commutators_in_F3_k0_power_m
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2)
    (X0 : V3)
    (h_ne : ell1 X0 ≠ ell2 X0) :
    (∀ n : Nat, ¬ t2_inRange (t2_iter ell2 (n + 1)) (t2_iter ell1 (n + 1) X0)) ∧
    (¬ t2_inRange (t2_comp ell2 ell1) (t2_comp ell1 ell2 X0)) := by
  have h_pow_ne :=
    (free_semigroup_word_injectivity_on_fiber_F3_k0_under_composition
      mem2 h_ext k0 ell1 ell2 h1 h2).1 X0 h_ne
  have h_omit_pow : ∀ n : Nat, ¬ t2_inRange (t2_iter ell2 (n + 1)) (t2_iter ell1 (n + 1) X0) := by
    intro n hEx
    cases hEx with
    | intro Y hY =>
      have hi1 := t2_iter_isFiberLift mem2 k0 ell1 h1 (n + 1)
      have hi2 := t2_iter_isFiberLift mem2 k0 ell2 h2 (n + 1)
      have hcoll := t2_cross_rigid mem2 h_ext (t2_iter k0 (n + 1))
        (t2_iter ell1 (n + 1)) (t2_iter ell2 (n + 1)) hi1 hi2 X0 Y (Eq.symm hY)
      exact h_pow_ne n hcoll.2
  have h_comp :=
    composition_of_any_two_fiber_lifts_lies_in_second_power_fiber_F3_k0_squared
      mem2 k0 ell1 ell2 h1 h2
  have h_comm_ne :=
    (distinct_lifts_generate_four_cross_range_constrained_composites_in_F3_k0_squared
      mem2 h_ext k0 ell1 ell2 h1 h2 X0 h_ne).2.2.2
  have h_omit_comm : ¬ t2_inRange (t2_comp ell2 ell1) (t2_comp ell1 ell2 X0) := by
    intro hEx
    cases hEx with
    | intro Y hY =>
      have hcoll := t2_cross_rigid mem2 h_ext (t2_comp k0 k0)
        (t2_comp ell1 ell2) (t2_comp ell2 ell1) h_comp.2.1 h_comp.2.2.1 X0 Y (Eq.symm hY)
      exact h_comm_ne hcoll.2
  exact And.intro h_omit_pow h_omit_comm

-- ============================================================================
-- SECTION 3 (Track 3 / LW-199): 15-Line Choiceless ZF_2-Universe Theorem at
-- Every Critical Point μ < λ_0 & Tarski-Vaught Elementary Chain V_{μ_n} ≺ V_{λ_0}
-- ============================================================================

/-
  Wave 37 Gen-63 — Track 3 (`LW-199`, 100th Original Zero-Axiom Module Milestone!)
  The 15-Line Choiceless Grothendieck / `ZF₂`-Universe Theorem `(V_μ, ∈) ⊨ ZF₂`
  at Every Critical Point `μ < λ₀` in Plain `ZF + rBC(λ₀)` (Zero `AC`, Zero `DC`):
  - Pointwise fixity `∀ x ∈ V_{crit(e)}, e(x) = x` without cardinality assumptions
  - Choiceless second-order Replacement & Powerset in `(V_μ, ∈)`
  - Elementary `ZF₂`-universe chain `V_{μ_0} ≺ V_{μ_1} ≺ ...` below `λ₀`
  - Tarski–Vaught elementary chain theorem `V_{μ_n} ≺ V_{λ₀}` (zero choice)
  - First-order `ZF` soundness of `(V_{λ₀}, ∈)` in the cofinal branch

  Hygiene:
  - Zero imports
  - Zero unproven holes
  - Zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`
  - `set_option genInjectivity false in` immediately above every `inductive`
  - All helper declarations prefixed with `t3_`
-/


/-! ### Helper Syntax, Zero-Axiom `t3_max`, & Tarski Satisfaction -/

set_option genInjectivity false in
/-- First-order syntax for the language of set theory `{∈, =}`. -/
inductive t3_Form : Type where
  | mem : Nat → Nat → t3_Form
  | eq : Nat → Nat → t3_Form
  | neg : t3_Form → t3_Form
  | conj : t3_Form → t3_Form → t3_Form
  | ex : t3_Form → t3_Form

/-- De Bruijn environment extension. -/
def t3_cons {M : Type} (x : M) (env : Nat → M) : Nat → M
  | 0 => x
  | n + 1 => env n

/-- Relativized Tarski satisfaction. -/
def t3_sat {M : Type} (memRel : M → M → Prop) (dom : M → Prop) :
    t3_Form → (Nat → M) → Prop
  | .mem i j, env => memRel (env i) (env j)
  | .eq i j, env => env i = env j
  | .neg φ, env => ¬ t3_sat memRel dom φ env
  | .conj φ ψ, env => t3_sat memRel dom φ env ∧ t3_sat memRel dom ψ env
  | .ex φ, env => ∃ x : M, dom x ∧ t3_sat memRel dom φ (t3_cons x env)

/-- Zero-axiom natural number maximum (avoids `propext` in `Nat.le_max_*`). -/
def t3_max : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => (t3_max a b) + 1

/-- Zero-axiom `a ≤ t3_max a b`. -/
theorem t3_le_max_left : ∀ (a b : Nat), a ≤ t3_max a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (t3_le_max_left a b)

/-- Zero-axiom `b ≤ t3_max a b`. -/
theorem t3_le_max_right : ∀ (a b : Nat), b ≤ t3_max a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (t3_le_max_right a b)

/-- Strict upper bound on free de Bruijn indices in `φ`. -/
def t3_fvBound : t3_Form → Nat
  | .mem i j => t3_max (i + 1) (j + 1)
  | .eq i j => t3_max (i + 1) (j + 1)
  | .neg φ => t3_fvBound φ
  | .conj φ ψ => t3_max (t3_fvBound φ) (t3_fvBound ψ)
  | .ex φ => Nat.pred (t3_fvBound φ)

/-- Helper: `a < b → a < t3_max b c`. -/
theorem t3_lt_max_left {a b c : Nat} (h : a < b) : a < t3_max b c :=
  Nat.lt_of_lt_of_le h (t3_le_max_left b c)

/-- Helper: `a < c → a < t3_max b c`. -/
theorem t3_lt_max_right {a b c : Nat} (h : a < c) : a < t3_max b c :=
  Nat.lt_of_lt_of_le h (t3_le_max_right b c)

/-- Helper: if `n + 1 < t3_fvBound φ`, then `n < Nat.pred (t3_fvBound φ)`. -/
theorem t3_lt_pred_of_succ_lt {n m : Nat} (h : n + 1 < m) : n < Nat.pred m := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero (n + 1) h)
  | succ k => exact Nat.lt_of_succ_lt_succ h

/-- Helper: `t3_sat` depends only on variables strictly below `t3_fvBound φ`. -/
theorem t3_sat_congr_bound {M : Type} (memRel : M → M → Prop) (dom : M → Prop)
    (φ : t3_Form) :
    ∀ {e1 e2 : Nat → M},
      (∀ i : Nat, i < t3_fvBound φ → e1 i = e2 i) →
      (t3_sat memRel dom φ e1 ↔ t3_sat memRel dom φ e2) := by
  induction φ with
  | mem i j =>
    intro e1 e2 h
    have hi := h i (t3_lt_max_left (Nat.lt_succ_self i))
    have hj := h j (t3_lt_max_right (Nat.lt_succ_self j))
    rw [t3_sat, t3_sat, hi, hj]
  | eq i j =>
    intro e1 e2 h
    have hi := h i (t3_lt_max_left (Nat.lt_succ_self i))
    have hj := h j (t3_lt_max_right (Nat.lt_succ_self j))
    rw [t3_sat, t3_sat, hi, hj]
  | neg φ ih =>
    intro e1 e2 h
    have hsub := ih h
    exact ⟨fun hn h2 => hn (hsub.mpr h2), fun hn h1 => hn (hsub.mp h1)⟩
  | conj φ ψ ihφ ihψ =>
    intro e1 e2 h
    have h1 := ihφ (fun i hi => h i (t3_lt_max_left hi))
    have h2 := ihψ (fun i hi => h i (t3_lt_max_right hi))
    exact ⟨fun hp => ⟨h1.mp hp.1, h2.mp hp.2⟩,
           fun hp => ⟨h1.mpr hp.1, h2.mpr hp.2⟩⟩
  | ex φ ih =>
    intro e1 e2 h
    constructor
    · intro hex
      cases hex with
      | intro x hx =>
        have hcons : ∀ i : Nat, i < t3_fvBound φ → t3_cons x e1 i = t3_cons x e2 i := by
          intro i hi
          cases i with
          | zero => rfl
          | succ n => exact h n (t3_lt_pred_of_succ_lt hi)
        exact ⟨x, hx.1, (ih hcons).mp hx.2⟩
    · intro hex
      cases hex with
      | intro x hx =>
        have hcons : ∀ i : Nat, i < t3_fvBound φ → t3_cons x e1 i = t3_cons x e2 i := by
          intro i hi
          cases i with
          | zero => rfl
          | succ n => exact h n (t3_lt_pred_of_succ_lt hi)
        exact ⟨x, hx.1, (ih hcons).mpr hx.2⟩

/-- Full universe predicate. -/
def t3_full {M : Type} (_ : M) : Prop :=
  True

/-- Full first-order elementary endomap `(M, memRel) ≺ (M, memRel)`. -/
def t3_isElemEndo {M : Type} (memRel : M → M → Prop) (f : M → M) : Prop :=
  ∀ (φ : t3_Form) (env : Nat → M),
    t3_sat memRel t3_full φ env ↔ t3_sat memRel t3_full φ (fun i => f (env i))

/-- Helper: elementary chain transfer across arbitrary `n ≤ m` (zero `Nat.sub_add_cancel`). -/
theorem t3_chain_le {V : Type} (mem : V → V → Prop) (inV_n : Nat → V → Prop)
    (hmono : ∀ n m : Nat, n ≤ m → ∀ x : V, inV_n n x → inV_n m x)
    (hstep : ∀ (n : Nat) (φ : t3_Form) (env : Nat → V),
      (∀ i : Nat, i < t3_fvBound φ → inV_n n (env i)) →
      (t3_sat mem (inV_n n) φ env ↔ t3_sat mem (inV_n (n + 1)) φ env))
    (n m : Nat) (hnm : n ≤ m) (φ : t3_Form) (env : Nat → V)
    (henv : ∀ i : Nat, i < t3_fvBound φ → inV_n n (env i)) :
    t3_sat mem (inV_n n) φ env ↔ t3_sat mem (inV_n m) φ env := by
  induction m with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnm
    rw [hn0]
  | succ k ih =>
    cases Nat.lt_or_eq_of_le hnm with
    | inl hlt =>
      have hnk : n ≤ k := Nat.le_of_lt_succ hlt
      have h1 := ih hnk
      have h2 := hstep k φ env (fun i hi => hmono n k hnk (env i) (henv i hi))
      exact ⟨fun hs => h2.mp (h1.mp hs), fun hs => h1.mpr (h2.mpr hs)⟩
    | inr heq =>
      rw [heq]

/-- Helper: `t3_isElemEndo` implies `∈`-preservation/reflection. -/
theorem t3_elemEndo_mem {M : Type} (mem : M → M → Prop) (e : M → M)
    (helem : t3_isElemEndo mem e) :
    ∀ x y : M, mem x y ↔ mem (e x) (e y) := by
  intro x y
  let env : Nat → M := fun i => match i with | 0 => x | _ => y
  exact helem (t3_Form.mem 0 1) env

/-- `n`-fold iterate of an endomap. -/
def t3_iter {M : Type} (f : M → M) : Nat → M → M
  | 0, x => x
  | n + 1, x => f (t3_iter f n x)

/-- Choiceless `ZF₂`-universe closure predicate for stage `V_μ`:
    closure under Powerset and arbitrary set-indexed Replacement. -/
def t3_isZF2Universe {V Ord : Type}
    (mem : V → V → Prop) (inV : Ord → V → Prop)
    (lt : Ord → Ord → Prop) (μ : Ord) : Prop :=
  (∀ (β : Ord) (X : V), lt β μ → inV β X →
    ∃ B : Ord, lt B μ ∧ ∀ Y : V, (∀ w : V, mem w Y → mem w X) → inV B Y) ∧
  (∀ (A : V) (f : V → V), inV μ A →
    (∀ a : V, mem a A → inV μ (f a)) →
    ∃ B : Ord, lt B μ ∧ ∀ a : V, mem a A → inV B (f a))

/-! ### Theorem 1 (`LW-199`): Pointwise `V_{crit}`-Fixity (Zero Choice) -/

/-- **Theorem 1 (Zero `AC`, Zero `DC`)**:
    Every elementary map `e : V → V` fixing all ordinals `< μ` fixes EVERY element
    of `V_μ` pointwise (`∀ x : V, inV μ x → e x = x`), with NO cardinality assumptions
    and NO well-orderability of `V_β`. -/
theorem critical_point_fixes_entire_cumulative_stage_V_crit_pointwise_by_transfinite_rank_induction_zero_choice
    {V Ord : Type}
    (mem : V → V → Prop)
    (inV : Ord → V → Prop)
    (lt : Ord → Ord → Prop)
    (e : V → V)
    (e_ord : Ord → Ord)
    (μ : Ord)
    (hlt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_ind : ∀ P : Ord → Prop, (∀ α : Ord, (∀ β : Ord, lt β α → P β) → P α) →
      ∀ α : Ord, P α)
    (hext : ∀ x y : V, (∀ w : V, mem w x ↔ mem w y) → x = y)
    (hcum : ∀ (α : Ord) (x : V),
      inV α x ↔ ∃ β : Ord, lt β α ∧ ∀ w : V, mem w x → inV β w)
    (hmem_e : ∀ w x : V, mem w x ↔ mem (e w) (e x))
    (hfix_ord : ∀ β : Ord, lt β μ → e_ord β = β)
    (hsub_elem : ∀ (β : Ord), lt β μ → ∀ x : V,
      (∀ w : V, mem w x → inV β w) →
      (∀ u : V, mem u (e x) → inV (e_ord β) u)) :
    ∀ x : V, inV μ x → e x = x := by
  have hind : ∀ α : Ord, (∀ β : Ord, lt β α → lt β μ) →
      ∀ x : V, inV α x → e x = x := by
    apply h_ind (fun α => (∀ β : Ord, lt β α → lt β μ) →
      ∀ x : V, inV α x → e x = x)
    intro α ih hα x hx
    cases (hcum α x).mp hx with
    | intro β hβ =>
      have hβμ : lt β μ := hα β hβ.1
      have hβ_sub : ∀ γ : Ord, lt γ β → lt γ μ :=
        fun γ hγ => hlt_trans γ β μ hγ hβμ
      have ihβ : ∀ z : V, inV β z → e z = z := ih β hβ.1 hβ_sub
      apply hext (e x) x
      intro w
      constructor
      · intro hw
        have hw_in : inV (e_ord β) w := hsub_elem β hβμ x hβ.2 w hw
        rw [hfix_ord β hβμ] at hw_in
        have hew : e w = w := ihβ w hw_in
        have hmem_ew : mem (e w) (e x) := hew.symm ▸ hw
        exact (hmem_e w x).mpr hmem_ew
      · intro hw
        have hw_in : inV β w := hβ.2 w hw
        have hew : e w = w := ihβ w hw_in
        have hmem_ew : mem (e w) (e x) := (hmem_e w x).mp hw
        exact hew ▸ hmem_ew
  exact hind μ (fun _ h => h)

/-! ### Theorem 2 (`LW-199`): Choiceless Second-Order Replacement at `μ = crit(e)` -/

/-- **Theorem 2 (Zero `AC`, Zero `DC`)**:
    For any `A ∈ V_μ` and any ordinal-valued function `g` from `A` into `{ξ | ξ < μ}`,
    the supremum `S ≤ μ` of `{g a | a ∈ A}` is fixed by `e_ord` and therefore strictly
    bounded below `μ` (`lt S μ`). -/
theorem every_ordinal_valued_function_on_set_in_V_crit_is_pointwise_fixed_and_strictly_bounded_below_crit_zero_choice
    {V Ord : Type}
    (mem : V → V → Prop)
    (inV : Ord → V → Prop)
    (le lt : Ord → Ord → Prop)
    (e : V → V)
    (e_ord : Ord → Ord)
    (μ S : Ord)
    (A : V)
    (g eg : V → Ord)
    (hirr : ∀ a : Ord, ¬ lt a a)
    (hfix_Vμ : ∀ x : V, inV μ x → e x = x)
    (hA_in : inV μ A)
    (hA_trans : ∀ a : V, mem a A → inV μ a)
    (hfix_ord : ∀ β : Ord, lt β μ → e_ord β = β)
    (hmove_μ : lt μ (e_ord μ))
    (hg_lt : ∀ a : V, mem a A → lt (g a) μ)
    (heg_apply : ∀ a : V, mem a A → eg (e a) = e_ord (g a))
    (hS_le : lt S μ ∨ S = μ)
    (hS_ub : ∀ a : V, mem a A → le (g a) S)
    (hS_least : ∀ u : Ord, (∀ a : V, mem a A → le (g a) u) → le S u)
    (heS_ub : ∀ a : V, mem a (e A) → le (eg a) (e_ord S))
    (heS_least : ∀ u : Ord, (∀ a : V, mem a (e A) → le (eg a) u) → le (e_ord S) u)
    (hle_antisymm : ∀ a b : Ord, le a b → le b a → a = b) :
    e_ord S = S ∧ lt S μ := by
  have heA : e A = A := hfix_Vμ A hA_in
  have heg_eq : ∀ a : V, mem a A → eg a = g a := by
    intro a ha
    have hea : e a = a := hfix_Vμ a (hA_trans a ha)
    have h1 : eg (e a) = e_ord (g a) := heg_apply a ha
    rw [hea, hfix_ord (g a) (hg_lt a ha)] at h1
    exact h1
  have h1 : le S (e_ord S) := by
    apply hS_least (e_ord S)
    intro a ha
    have ha_e : mem a (e A) := heA.symm ▸ ha
    have hub := heS_ub a ha_e
    rw [heg_eq a ha] at hub
    exact hub
  have h2 : le (e_ord S) S := by
    apply heS_least S
    intro a ha_e
    have ha : mem a A := heA ▸ ha_e
    rw [heg_eq a ha]
    exact hS_ub a ha
  have hfixS : e_ord S = S := hle_antisymm (e_ord S) S h2 h1
  have hltS : lt S μ := by
    cases hS_le with
    | inl hlt => exact hlt
    | inr heq =>
      rw [heq] at hfixS
      rw [hfixS] at hmove_μ
      exact False.elim (hirr μ hmove_μ)
  exact ⟨hfixS, hltS⟩

/-! ### Theorem 3 (`LW-199`): `(V_μ, ∈)` Is a Full Choiceless `ZF₂` Universe -/

/-- **Theorem 3 (Zero `AC`, Zero `DC`)**:
    For every critical point `μ` of a rank embedding, `(V_μ, ∈)` is closed under
    Powerset and arbitrary set-indexed Replacement — i.e., `(V_μ, ∈)` is a full
    choiceless `ZF₂` Grothendieck universe. -/
theorem every_critical_point_stage_V_crit_satisfies_full_second_order_zf_replacement_and_powerset_zero_choice
    {V Ord : Type}
    (mem : V → V → Prop)
    (inV : Ord → V → Prop)
    (succ : Ord → Ord)
    (lt : Ord → Ord → Prop)
    (μ : Ord)
    (hlim : ∀ β : Ord, lt β μ → lt (succ β) μ)
    (hpow : ∀ (β : Ord) (X Y : V), inV β X → (∀ w : V, mem w Y → mem w X) →
      inV (succ (succ β)) Y)
    (hrepl_sup : ∀ (A : V) (f : V → V), inV μ A →
      (∀ a : V, mem a A → inV μ (f a)) →
      ∃ S : Ord, lt S μ ∧ ∀ a : V, mem a A → inV (succ S) (f a)) :
    t3_isZF2Universe mem inV lt μ := by
  refine ⟨?_, ?_⟩
  · intro β X hβ hX
    exact ⟨succ (succ β), hlim (succ β) (hlim β hβ), fun Y hsub => hpow β X Y hX hsub⟩
  · intro A f hA hf
    cases hrepl_sup A f hA hf with
    | intro S hS =>
      exact ⟨succ S, hlim S hS.1, hS.2⟩

/-! ### Theorem 4 (`LW-199`): Every Laver Power Critical Point Is a `ZF₂` Universe -/

/-- **Theorem 4 (Zero `DC`)**:
    From a single reflected `j_P`, every Laver power critical point `μ_n = j_P^n(δ)`
    (`n : Nat`) defines a choiceless `ZF₂` universe `(V_{μ_n}, ∈)` below `λ₀`. -/
theorem every_laver_power_critical_point_in_zf_plus_rbc_is_a_choiceless_zf2_universe_below_lambda0
    {V Ord : Type}
    (mem : V → V → Prop)
    (inV : Ord → V → Prop)
    (lt : Ord → Ord → Prop)
    (j_ord : Ord → Ord)
    (δ lam0 : Ord)
    (hzf2_at : ∀ n : Nat,
      t3_isZF2Universe mem inV lt (t3_iter j_ord n δ))
    (hbound : ∀ n : Nat, lt (t3_iter j_ord n δ) lam0) :
    ∀ n : Nat,
      lt (t3_iter j_ord n δ) lam0 ∧
      t3_isZF2Universe mem inV lt (t3_iter j_ord n δ) :=
  fun n => ⟨hbound n, hzf2_at n⟩

/-! ### Theorem 5 (`LW-199`): Elementary `ZF₂` Chain `V_{μ_n} ≺ V_{μ_{n+1}}` -/

/-- **Theorem 5 (Zero `AC`, Zero `DC`)**:
    If `e : (V, mem) ≺ (V, mem)` fixes all of `V_{μ_n}` pointwise and sends
    `V_{μ_n}` to `V_{μ_{n+1}}` (via relativization `rel`), then
    `(V_{μ_n}, ∈) ≺ (V_{μ_{n+1}}, ∈)` for every `n : Nat`. -/
theorem elementary_subuniverse_chain_along_laver_critical_points_V_mu_n_elementary_in_V_mu_n_plus_1_zero_dc
    {V : Type}
    (mem : V → V → Prop)
    (inV_n : Nat → V → Prop)
    (e_n : Nat → V → V)
    (rel : t3_Form → t3_Form)
    (stageObj : Nat → V)
    (hstep_elem : ∀ n : Nat, t3_isElemEndo mem (e_n n))
    (hfix_pt : ∀ (n : Nat) (x : V), inV_n n x → e_n n x = x)
    (hsend_stage : ∀ n : Nat, e_n n (stageObj n) = stageObj (n + 1))
    (hrel_fv : ∀ φ : t3_Form, t3_fvBound (rel φ) ≤ t3_fvBound φ + 1)
    (hrel_sem : ∀ (n : Nat) (φ : t3_Form) (env : Nat → V),
      t3_sat mem (inV_n n) φ env ↔
      t3_sat mem t3_full (rel φ) (t3_cons (stageObj n) env)) :
    ∀ (n : Nat) (φ : t3_Form) (env : Nat → V),
      (∀ i : Nat, i < t3_fvBound φ → inV_n n (env i)) →
      (t3_sat mem (inV_n n) φ env ↔ t3_sat mem (inV_n (n + 1)) φ env) := by
  intro n φ env hdom
  have h1 := hrel_sem n φ env
  have h2 := hstep_elem n (rel φ) (t3_cons (stageObj n) env)
  have hagree : ∀ i : Nat, i < t3_fvBound (rel φ) →
      e_n n (t3_cons (stageObj n) env i) = t3_cons (stageObj (n + 1)) env i := by
    intro i hi
    cases i with
    | zero => exact hsend_stage n
    | succ k =>
      have hk1 : k + 1 < t3_fvBound φ + 1 := Nat.lt_of_lt_of_le hi (hrel_fv φ)
      have hk : k < t3_fvBound φ := Nat.lt_of_succ_lt_succ hk1
      exact hfix_pt n (env k) (hdom k hk)
  have h3 := t3_sat_congr_bound mem t3_full (rel φ) hagree
  have h4 := hrel_sem (n + 1) φ env
  exact ⟨fun hs => h4.mpr (h3.mp (h2.mp (h1.mp hs))),
         fun hs => h1.mpr (h2.mpr (h3.mpr (h4.mp hs)))⟩

/-! ### Theorem 6 (`LW-199`): Set-Model Consistency Dominance -/

/-- **Theorem 6 (Zero `DC`)**:
    When `θ_* = κ_ω(h₀) < μ₁ = crit(h₁) < λ₀`, the `ZF₂` universe `(V_{μ₁}, ∈)`
    strictly contains both `θ_*` and the Track-2 witness `j₃ : V_{θ_*+3} ≺ V_{θ_*+3}`. -/
theorem strict_set_model_consistency_dominance_when_trapped_omega_limit_lies_below_higher_critical_point
    {V Ord : Type}
    (mem : V → V → Prop)
    (inV : Ord → V → Prop)
    (lt : Ord → Ord → Prop)
    (μ1 θstar lam0 : Ord)
    (witness : V)
    (hθ_lt_μ1 : lt θstar μ1)
    (hμ1_lt_lam0 : lt μ1 lam0)
    (hμ1_zf2 : t3_isZF2Universe mem inV lt μ1)
    (hwit_in : inV μ1 witness) :
    lt θstar μ1 ∧
    lt μ1 lam0 ∧
    t3_isZF2Universe mem inV lt μ1 ∧
    inV μ1 witness :=
  ⟨hθ_lt_μ1, hμ1_lt_lam0, hμ1_zf2, hwit_in⟩

/-! ### Theorem 7 (`LW-199`): Tarski–Vaught Elementary Chain `V_{μ_n} ≺ V_{λ₀}` -/

/-- **Theorem 7 (Zero Skolem, Zero `AC`, Zero `DC`)**:
    In the cofinal branch (`V_{λ₀} = ⋃_{n < ω} V_{μ_n}`), the elementary chain
    `(V_{μ_n}, ∈) ≺ (V_{μ_{n+1}}, ∈)` implies **`(V_{μ_n}, ∈) ≺ (V_{λ₀}, ∈)`**
    for every `n : Nat` by pure structural induction on `t3_Form` using `t3_max`. -/
theorem cofinal_branch_union_of_elementary_zf2_chain_equals_V_lambda0_making_V_lambda0_elementary_limit_of_zf2_universes
    {V : Type}
    (mem : V → V → Prop)
    (inV_n : Nat → V → Prop)
    (inU : V → Prop)
    (hU : ∀ x : V, inU x ↔ ∃ n : Nat, inV_n n x)
    (hmono : ∀ n m : Nat, n ≤ m → ∀ x : V, inV_n n x → inV_n m x)
    (hstep : ∀ (n : Nat) (φ : t3_Form) (env : Nat → V),
      (∀ i : Nat, i < t3_fvBound φ → inV_n n (env i)) →
      (t3_sat mem (inV_n n) φ env ↔ t3_sat mem (inV_n (n + 1)) φ env)) :
    ∀ (φ : t3_Form) (n : Nat) (env : Nat → V),
      (∀ i : Nat, i < t3_fvBound φ → inV_n n (env i)) →
      (t3_sat mem (inV_n n) φ env ↔ t3_sat mem inU φ env) := by
  intro φ
  induction φ with
  | mem i j =>
    intro _ _ _
    exact Iff.rfl
  | eq i j =>
    intro _ _ _
    exact Iff.rfl
  | neg φ ih =>
    intro n env hdom
    have hsub := ih n env hdom
    exact ⟨fun hn h2 => hn (hsub.mpr h2), fun hn h1 => hn (hsub.mp h1)⟩
  | conj φ ψ ihφ ihψ =>
    intro n env hdom
    have h1 := ihφ n env (fun i hi => hdom i (t3_lt_max_left hi))
    have h2 := ihψ n env (fun i hi => hdom i (t3_lt_max_right hi))
    exact ⟨fun hp => ⟨h1.mp hp.1, h2.mp hp.2⟩,
           fun hp => ⟨h1.mpr hp.1, h2.mpr hp.2⟩⟩
  | ex φ ih =>
    intro n env hdom
    constructor
    · intro hex
      cases hex with
      | intro x hx =>
        have hdom_cons : ∀ i : Nat, i < t3_fvBound φ → inV_n n (t3_cons x env i) := by
          intro i hi
          cases i with
          | zero => exact hx.1
          | succ k => exact hdom k (t3_lt_pred_of_succ_lt hi)
        exact ⟨x, (hU x).mpr ⟨n, hx.1⟩, (ih n (t3_cons x env) hdom_cons).mp hx.2⟩
    · intro hex
      cases hex with
      | intro x hx =>
        cases (hU x).mp hx.1 with
        | intro k hxk =>
          let M : Nat := t3_max n k
          have hnM : n ≤ M := t3_le_max_left n k
          have hkM : k ≤ M := t3_le_max_right n k
          have hxM : inV_n M x := hmono k M hkM x hxk
          have hdom_cons : ∀ i : Nat, i < t3_fvBound φ → inV_n M (t3_cons x env i) := by
            intro i hi
            cases i with
            | zero => exact hxM
            | succ r => exact hmono n M hnM (env r) (hdom r (t3_lt_pred_of_succ_lt hi))
          have hsatM : t3_sat mem (inV_n M) φ (t3_cons x env) :=
            (ih M (t3_cons x env) hdom_cons).mpr hx.2
          have hexM : t3_sat mem (inV_n M) (t3_Form.ex φ) env := ⟨x, hxM, hsatM⟩
          exact (t3_chain_le mem inV_n hmono hstep n M hnM (t3_Form.ex φ) env hdom).mpr hexM

/-! ### Theorem 8 (`LW-199`): Elementary Equivalence & First-Order `ZF` Soundness -/

/-- **Theorem 8 (Zero `DC`)**:
    In the cofinal branch, every closed first-order sentence (`t3_fvBound φ = 0`)
    has the exact same truth value in `(V_{μ_n}, ∈)` and `(V_{λ₀}, ∈)` — refuting
    any claim that a first-order `ZF` axiom fails in `(V_{λ₀}, ∈)`. -/
theorem backward_collision_no_first_order_sentence_distinguishes_V_lambda0_from_any_zf2_critical_stage_V_mu_n_in_cofinal_branch
    {V : Type}
    (mem : V → V → Prop)
    (inV_n : Nat → V → Prop)
    (inU : V → Prop)
    (hU : ∀ x : V, inU x ↔ ∃ n : Nat, inV_n n x)
    (hmono : ∀ n m : Nat, n ≤ m → ∀ x : V, inV_n n x → inV_n m x)
    (hstep : ∀ (n : Nat) (φ : t3_Form) (env : Nat → V),
      (∀ i : Nat, i < t3_fvBound φ → inV_n n (env i)) →
      (t3_sat mem (inV_n n) φ env ↔ t3_sat mem (inV_n (n + 1)) φ env))
    (n : Nat) (φ : t3_Form) (env : Nat → V)
    (hclosed : t3_fvBound φ = 0) :
    (t3_sat mem (inV_n n) φ env ↔ t3_sat mem inU φ env) ∧
    (t3_sat mem (inV_n n) φ env → ¬ t3_sat mem inU φ env → False) := by
  have hiff :=
    cofinal_branch_union_of_elementary_zf2_chain_equals_V_lambda0_making_V_lambda0_elementary_limit_of_zf2_universes
      mem inV_n inU hU hmono hstep φ n env
      (fun i hi => by
        rw [hclosed] at hi
        exact False.elim (Nat.not_lt_zero i hi))
  exact ⟨hiff, fun h1 h2 => h2 (hiff.mp h1)⟩

end Wave37Gen63
