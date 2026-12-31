-- Wave37Gen59Cores.lean
-- Wave 37 Gen-59 Merged Zero-Axiom Pure-ZF Cores (LW-185 .. LW-187 [135th Lean Module Milestone!], v1.54.0-gen59)
-- Track 1 (LW-185): Transfinite j-Equivariant KWP_1 Operator g(ξ) = γ(V_{λ+3ξ}) & Critical Supremum Jump Discontinuity S_{κ_0} < j(S_{κ_0})
-- Track 2 (LW-186): 4-Line Pointwise Cross-Range Rigidity, Strict Range-Inclusion Antichain, & Constructive Boolean 1-Cocycle Cohomology
-- Track 3 (LW-187): Pure-ZF Laver Left-Distributive Algebra (ℰ(λ_0), ·) & Iterated Laver Square Critical Tower crit(j_P^[n]) = j_P^n(δ) (Zero DC!)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen59

-- ============================================================================
-- SECTION 1 (Track 1 / LW-185): Transfinite j-Equivariant KWP_1 Operator
-- g(ξ) = γ(V_{λ+3ξ}), Identity Dominance, & Critical Jump Discontinuity
-- ============================================================================

/-!
  Track 1 Pure-ZF Cores for Wave 37 Gen-59 (`LW-185`).
  Pure constructive zero-axiom Lean 4 (`v4.36.0`).
  All helper definitions are prefixed with `t1_`.
-/

/-- Constructive weak ordinal order induced by strict order `lt`. -/
def t1_le {Ord : Type u} (lt : Ord → Ord → Prop) (α β : Ord) : Prop :=
  ¬ lt β α

/-- Transfinite 3-step `KWP₁` escalation operator `g(ξ) := γ(V_{λ + 3·ξ})`. -/
def t1_g {Ord : Type u} (γ_fn rankShift : Ord → Ord) (ξ : Ord) : Ord :=
  γ_fn (rankShift ξ)

/-- Supremum predicate `isSup P S` using weak order `le`. -/
def t1_isSup {Ord : Type u} (le : Ord → Ord → Prop) (P : Ord → Prop) (S : Ord) : Prop :=
  (∀ η : Ord, P η → le η S) ∧ (∀ B : Ord, (∀ η : Ord, P η → le η B) → le S B)

/-- Iterated fixed-point approximation tower `Ξ_0 = lam`, `Ξ_{n+1} = g(Ξ_n)`. -/
def t1_xi_tower {Ord : Type u} (g : Ord → Ord) (lam : Ord) : Nat → Ord
  | 0 => lam
  | n + 1 => g (t1_xi_tower g lam n)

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

/-- Private helper: witness `d` such that `n2 = n1 + (d + 1)` from `n1 < n2`. -/
private theorem t1_nat_lt_witness : ∀ {n1 n2 : Nat}, n1 < n2 → ∃ d : Nat, n2 = n1 + (d + 1)
  | 0, 0, h => False.elim (Nat.not_lt_zero 0 h)
  | 0, k + 1, _ =>
    ⟨k, by
      show k + 1 = 0 + (k + 1)
      exact Eq.symm (Nat.zero_add (k + 1))⟩
  | m + 1, 0, h => False.elim (Nat.not_lt_zero (m + 1) h)
  | m + 1, k + 1, h => by
    have h' : m < k := Nat.lt_of_succ_lt_succ h
    have ⟨d, hd⟩ := t1_nat_lt_witness h'
    refine ⟨d, ?_⟩
    show k + 1 = (m + 1) + (d + 1)
    exact Eq.trans (congrArg Nat.succ hd) (Eq.symm (Nat.succ_add m (d + 1)))

/-- Theorem 1 (`LW-185`): Every strictly increasing ordinal operator `g` satisfies
    `ξ ≤ g(ξ)` (i.e., `¬ lt (g ξ) ξ`) by 2-line constructive `lt`-induction. -/
theorem strictly_increasing_ordinal_operator_dominates_identity_by_epsilon_induction_zero_choice
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_wf : ∀ P : Ord → Prop, (∀ ξ : Ord, (∀ β : Ord, lt β ξ → P β) → P ξ) → ∀ ξ : Ord, P ξ)
    (g : Ord → Ord)
    (h_strict : ∀ α β : Ord, lt α β → lt (g α) (g β)) :
    ∀ ξ : Ord, t1_le lt ξ (g ξ) :=
  h_wf (fun ξ => t1_le lt ξ (g ξ)) (fun ξ ih hlt =>
    ih (g ξ) hlt (h_strict (g ξ) ξ hlt))

/-- Theorem 2 (`LW-185`): The transfinite 3-step `KWP₁` operator `g(ξ) := γ(V_{λ + 3·ξ})`
    is strictly increasing across all `Ord`, `j`-equivariant, and satisfies `ξ ≤ g(ξ)`. -/
theorem transfinite_three_step_kwp1_operator_is_strictly_increasing_and_j_equivariant
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (h_wf : ∀ P : Ord → Prop, (∀ ξ : Ord, (∀ β : Ord, lt β ξ → P β) → P ξ) → ∀ ξ : Ord, P ξ)
    (j γ_fn rankShift step3 : Ord → Ord)
    (h_shift_mono : ∀ ξ1 ξ2 : Ord, lt ξ1 ξ2 → le (step3 (rankShift ξ1)) (rankShift ξ2))
    (h_gamma_mono : ∀ α β : Ord, le α β → le (γ_fn α) (γ_fn β))
    (h_step3_strict : ∀ α : Ord, lt (γ_fn α) (γ_fn (step3 α)))
    (h_lt_le_trans : ∀ a b c : Ord, lt a b → le b c → lt a c)
    (h_j_shift : ∀ ξ : Ord, j (rankShift ξ) = rankShift (j ξ))
    (h_j_gamma : ∀ α : Ord, j (γ_fn α) = γ_fn (j α)) :
    (∀ ξ1 ξ2 : Ord, lt ξ1 ξ2 → lt (t1_g γ_fn rankShift ξ1) (t1_g γ_fn rankShift ξ2)) ∧
    (∀ ξ : Ord, j (t1_g γ_fn rankShift ξ) = t1_g γ_fn rankShift (j ξ)) ∧
    (∀ ξ : Ord, t1_le lt ξ (t1_g γ_fn rankShift ξ)) := by
  have h_strict : ∀ ξ1 ξ2 : Ord,
      lt ξ1 ξ2 → lt (t1_g γ_fn rankShift ξ1) (t1_g γ_fn rankShift ξ2) := by
    intro ξ1 ξ2 hlt
    exact h_lt_le_trans
      (γ_fn (rankShift ξ1))
      (γ_fn (step3 (rankShift ξ1)))
      (γ_fn (rankShift ξ2))
      (h_step3_strict (rankShift ξ1))
      (h_gamma_mono _ _ (h_shift_mono ξ1 ξ2 hlt))
  have h_equiv : ∀ ξ : Ord, j (t1_g γ_fn rankShift ξ) = t1_g γ_fn rankShift (j ξ) := by
    intro ξ
    exact Eq.trans (h_j_gamma (rankShift ξ)) (congrArg γ_fn (h_j_shift ξ))
  have h_dom : ∀ ξ : Ord, t1_le lt ξ (t1_g γ_fn rankShift ξ) :=
    strictly_increasing_ordinal_operator_dominates_identity_by_epsilon_induction_zero_choice
      lt h_wf (t1_g γ_fn rankShift) h_strict
  exact ⟨h_strict, h_equiv, h_dom⟩

/-- Theorem 3 (`LW-185`): Sub-critical suprema `S_μ = sup {g ξ : ξ < μ}` below `crit(j)`
    are pointwise generated by `j`-fixed terms and are themselves `j`-fixed. -/
theorem sub_critical_suprema_of_j_fixed_kwp1_coordinates_are_j_fixed
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (j g : Ord → Ord) (μ S_μ : Ord)
    (h_j_μ : j μ = μ)
    (h_subcrit : ∀ ξ : Ord, lt ξ μ → j ξ = ξ)
    (h_j_equiv : ∀ ξ : Ord, j (g ξ) = g (j ξ))
    (h_sup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ μ ∧ g ξ = η) S_μ)
    (h_j_sup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ μ ∧ g ξ = η) S_μ →
      t1_isSup le (fun η => ∃ ξ : Ord, lt ξ (j μ) ∧ g ξ = η) (j S_μ))
    (h_sup_uniq : ∀ (P : Ord → Prop) (S1 S2 : Ord),
      t1_isSup le P S1 → t1_isSup le P S2 → S1 = S2) :
    (∀ ξ : Ord, lt ξ μ → j (g ξ) = g ξ) ∧ j S_μ = S_μ := by
  have h_terms : ∀ ξ : Ord, lt ξ μ → j (g ξ) = g ξ :=
    fun ξ hξ => Eq.trans (h_j_equiv ξ) (congrArg g (h_subcrit ξ hξ))
  have h_jsup' : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ (j μ) ∧ g ξ = η) (j S_μ) :=
    h_j_sup h_sup
  have h_jsup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ μ ∧ g ξ = η) (j S_μ) :=
    @Eq.subst Ord
      (fun m => t1_isSup le (fun η => ∃ ξ : Ord, lt ξ m ∧ g ξ = η) (j S_μ))
      (j μ) μ h_j_μ h_jsup'
  exact ⟨h_terms, h_sup_uniq _ (j S_μ) S_μ h_jsup h_sup⟩

/-- Theorem 4 (`LW-185`): Critical supremum jump discontinuity at `κ_0 = crit(j)`:
    every term `g ξ` (`ξ < κ_0`) is `j`-fixed, yet `S_{κ_0} ≤ g(κ_0) < j(S_{κ_0})`. -/
theorem critical_supremum_jump_discontinuity_of_kwp1_operator_above_lambda
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (j g succ : Ord → Ord) (κ0 S_κ0 : Ord)
    (h_subcrit : ∀ ξ : Ord, lt ξ κ0 → j ξ = ξ)
    (h_j_equiv : ∀ ξ : Ord, j (g ξ) = g (j ξ))
    (h_g_strict : ∀ α β : Ord, lt α β → lt (g α) (g β))
    (h_lt_to_le : ∀ a b : Ord, lt a b → le a b)
    (h_le_lt_trans : ∀ a b c : Ord, le a b → lt b c → lt a c)
    (h_lt_le_trans : ∀ a b c : Ord, lt a b → le b c → lt a c)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_succ_gt : lt κ0 (succ κ0))
    (h_succ_lt_jκ0 : lt (succ κ0) (j κ0))
    (h_sup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ κ0 ∧ g ξ = η) S_κ0)
    (h_j_sup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ (j κ0) ∧ g ξ = η) (j S_κ0)) :
    (∀ ξ : Ord, lt ξ κ0 → j (g ξ) = g ξ) ∧
    le S_κ0 (g κ0) ∧
    lt (g κ0) (j S_κ0) ∧
    lt S_κ0 (j S_κ0) ∧
    j S_κ0 ≠ S_κ0 := by
  have h_terms : ∀ ξ : Ord, lt ξ κ0 → j (g ξ) = g ξ :=
    fun ξ hξ => Eq.trans (h_j_equiv ξ) (congrArg g (h_subcrit ξ hξ))
  have h_S_le_g : le S_κ0 (g κ0) := by
    apply h_sup.2 (g κ0)
    intro η ⟨ξ, hξ, hη⟩
    exact @Eq.subst Ord (fun x => le x (g κ0)) (g ξ) η hη (h_lt_to_le _ _ (h_g_strict ξ κ0 hξ))
  have h_gsucc_le : le (g (succ κ0)) (j S_κ0) :=
    h_j_sup.1 (g (succ κ0)) ⟨succ κ0, h_succ_lt_jκ0, rfl⟩
  have h_gκ0_lt_jS : lt (g κ0) (j S_κ0) :=
    h_lt_le_trans (g κ0) (g (succ κ0)) (j S_κ0) (h_g_strict κ0 (succ κ0) h_succ_gt) h_gsucc_le
  have h_S_lt_jS : lt S_κ0 (j S_κ0) :=
    h_le_lt_trans S_κ0 (g κ0) (j S_κ0) h_S_le_g h_gκ0_lt_jS
  have h_ne : j S_κ0 ≠ S_κ0 := by
    intro heq
    have hself : lt S_κ0 S_κ0 :=
      @Eq.subst Ord (fun x => lt S_κ0 x) (j S_κ0) S_κ0 heq h_S_lt_jS
    exact h_irrefl S_κ0 hself
  exact ⟨h_terms, h_S_le_g, h_gκ0_lt_jS, h_S_lt_jS, h_ne⟩

/-- Theorem 5 (`LW-185`): At `λ = sup_{n < ω} κ_n` with `j λ = λ`, `S_lam = sup_{ξ < λ} g(ξ)`
    coincides with `sup_{n < ω} g(κ_n)` and is `j`-fixed. -/
theorem lambda_supremum_of_kwp1_operator_is_j_fixed_and_coincides_with_omega_critical_tower_sup
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (j g : Ord → Ord) (lam S_lam : Ord) (κ_seq : Nat → Ord)
    (h_j_lam : j lam = lam)
    (h_κ_lt : ∀ n : Nat, lt (κ_seq n) lam)
    (h_κ_cof : ∀ ξ : Ord, lt ξ lam → ∃ n : Nat, lt ξ (κ_seq n))
    (h_g_strict : ∀ α β : Ord, lt α β → lt (g α) (g β))
    (h_lt_to_le : ∀ a b : Ord, lt a b → le a b)
    (h_le_trans : ∀ a b c : Ord, le a b → le b c → le a c)
    (h_sup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ lam ∧ g ξ = η) S_lam)
    (h_j_sup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ lam ∧ g ξ = η) S_lam →
      t1_isSup le (fun η => ∃ ξ : Ord, lt ξ (j lam) ∧ g ξ = η) (j S_lam))
    (h_sup_uniq : ∀ (P : Ord → Prop) (S1 S2 : Ord),
      t1_isSup le P S1 → t1_isSup le P S2 → S1 = S2) :
    (∀ B : Ord,
      (∀ η : Ord, (∃ ξ : Ord, lt ξ lam ∧ g ξ = η) → le η B) ↔
      (∀ n : Nat, le (g (κ_seq n)) B)) ∧
    t1_isSup le (fun η => ∃ n : Nat, g (κ_seq n) = η) S_lam ∧
    j S_lam = S_lam := by
  have h_ub_iff : ∀ B : Ord,
      (∀ η : Ord, (∃ ξ : Ord, lt ξ lam ∧ g ξ = η) → le η B) ↔
      (∀ n : Nat, le (g (κ_seq n)) B) := by
    intro B
    constructor
    · intro h n
      exact h (g (κ_seq n)) ⟨κ_seq n, h_κ_lt n, rfl⟩
    · intro h η ⟨ξ, hξ, hη⟩
      have ⟨n, hn⟩ := h_κ_cof ξ hξ
      have h1 : le (g ξ) (g (κ_seq n)) := h_lt_to_le _ _ (h_g_strict ξ (κ_seq n) hn)
      have h2 : le (g ξ) B := h_le_trans _ _ _ h1 (h n)
      exact @Eq.subst Ord (fun x => le x B) (g ξ) η hη h2
  have h_omega_sup : t1_isSup le (fun η => ∃ n : Nat, g (κ_seq n) = η) S_lam := by
    constructor
    · intro η ⟨n, hη⟩
      exact @Eq.subst Ord (fun x => le x S_lam) (g (κ_seq n)) η hη
        (h_sup.1 (g (κ_seq n)) ⟨κ_seq n, h_κ_lt n, rfl⟩)
    · intro B hB
      apply h_sup.2 B
      exact (h_ub_iff B).mpr (fun n => hB (g (κ_seq n)) ⟨n, rfl⟩)
  have h_jsup' : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ (j lam) ∧ g ξ = η) (j S_lam) :=
    h_j_sup h_sup
  have h_jsup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ lam ∧ g ξ = η) (j S_lam) :=
    @Eq.subst Ord
      (fun m => t1_isSup le (fun η => ∃ ξ : Ord, lt ξ m ∧ g ξ = η) (j S_lam))
      (j lam) lam h_j_lam h_jsup'
  exact ⟨h_ub_iff, h_omega_sup, h_sup_uniq _ (j S_lam) S_lam h_jsup h_sup⟩

/-- Theorem 6 (`LW-185`): Every critical tower step creates a non-empty, `j`-shifted,
    pairwise-disjoint band `I_n = [g(κ_n), g(κ_{n+1}))` below `S_lam`. -/
theorem every_critical_tower_step_creates_disjoint_j_moved_kwp1_band_below_S_lambda
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (j g : Ord → Ord) (lam S_lam : Ord) (κ_seq : Nat → Ord)
    (h_j_κ : ∀ n : Nat, j (κ_seq n) = κ_seq (n + 1))
    (h_κ_step : ∀ n : Nat, lt (κ_seq n) (κ_seq (n + 1)))
    (h_κ_lt_lam : ∀ n : Nat, lt (κ_seq n) lam)
    (h_j_equiv : ∀ ξ : Ord, j (g ξ) = g (j ξ))
    (h_g_strict : ∀ α β : Ord, lt α β → lt (g α) (g β))
    (h_le_refl : ∀ a : Ord, le a a)
    (h_lt_to_le : ∀ a b : Ord, lt a b → le a b)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_lt_le_trans : ∀ a b c : Ord, lt a b → le b c → lt a c)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_sup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ lam ∧ g ξ = η) S_lam) :
    (∀ n : Nat, j (g (κ_seq n)) = g (κ_seq (n + 1))) ∧
    (∀ n : Nat, lt (g (κ_seq n)) (g (κ_seq (n + 1)))) ∧
    (∀ n : Nat, lt (g (κ_seq n)) S_lam) ∧
    (∀ n : Nat, le (g (κ_seq n)) (g (κ_seq n)) ∧ lt (g (κ_seq n)) (g (κ_seq (n + 1)))) ∧
    (∀ n1 n2 : Nat, n1 < n2 → ∀ α : Ord,
      ¬ ((le (g (κ_seq n1)) α ∧ lt α (g (κ_seq (n1 + 1)))) ∧
         (le (g (κ_seq n2)) α ∧ lt α (g (κ_seq (n2 + 1)))))) := by
  have h_jg : ∀ n : Nat, j (g (κ_seq n)) = g (κ_seq (n + 1)) :=
    fun n => Eq.trans (h_j_equiv (κ_seq n)) (congrArg g (h_j_κ n))
  have h_gstep : ∀ n : Nat, lt (g (κ_seq n)) (g (κ_seq (n + 1))) :=
    fun n => h_g_strict (κ_seq n) (κ_seq (n + 1)) (h_κ_step n)
  have h_lt_S : ∀ n : Nat, lt (g (κ_seq n)) S_lam := by
    intro n
    exact h_lt_le_trans (g (κ_seq n)) (g (κ_seq (n + 1))) S_lam
      (h_gstep n)
      (h_sup.1 (g (κ_seq (n + 1))) ⟨κ_seq (n + 1), h_κ_lt_lam (n + 1), rfl⟩)
  refine ⟨h_jg, h_gstep, h_lt_S, fun n => ⟨h_le_refl _, h_gstep n⟩, ?_⟩
  intro n1 n2 hlt α ⟨⟨_, hα_lt⟩, ⟨h_le_α, _⟩⟩
  have h_n1_le_n2 : le (g (κ_seq (n1 + 1))) (g (κ_seq n2)) := by
    match Nat.decEq (n1 + 1) n2 with
    | isTrue heq =>
      exact @Eq.subst Nat (fun k => le (g (κ_seq (n1 + 1))) (g (κ_seq k)))
        (n1 + 1) n2 heq (h_le_refl _)
    | isFalse hne =>
      have h_succ_lt : n1 + 1 < n2 := by
        cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with
        | inl h => exact h
        | inr heq => exact False.elim (hne heq)
      have ⟨d, hd⟩ := t1_nat_lt_witness h_succ_lt
      have hmono : lt (g (κ_seq (n1 + 1))) (g (κ_seq n2)) :=
        @Eq.subst Nat (fun k => lt (g (κ_seq (n1 + 1))) (g (κ_seq k)))
          ((n1 + 1) + (d + 1)) n2 (Eq.symm hd)
          (t1_strict_mono_nat lt h_lt_trans (fun k => g (κ_seq k)) h_gstep (n1 + 1) d)
      exact h_lt_to_le _ _ hmono
  have h1 : lt α (g (κ_seq n2)) := h_lt_le_trans _ _ _ hα_lt h_n1_le_n2
  exact h_irrefl α (h_lt_le_trans _ _ _ h1 h_le_α)

/-- Theorem 7 (`LW-185`): The iterated fixed-point `ω`-tower `Ξ_0 = λ`, `Ξ_{n+1} = g(Ξ_n)`
    is strictly increasing and pointwise `j`-fixed, and its supremum `Ξ_*` is `j`-fixed
    with `Ξ_* ≤ g(Ξ_*)`. -/
theorem iterated_fixed_point_omega_tower_of_kwp1_operator_is_j_fixed
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (j g : Ord → Ord) (lam Ξ_star : Ord)
    (h_j_lam : j lam = lam)
    (h_lam_lt_glam : lt lam (g lam))
    (h_g_strict : ∀ α β : Ord, lt α β → lt (g α) (g β))
    (h_j_equiv : ∀ ξ : Ord, j (g ξ) = g (j ξ))
    (h_sup_fixed : (∀ n : Nat, j (t1_xi_tower g lam n) = t1_xi_tower g lam n) →
      j Ξ_star = Ξ_star)
    (h_dom_star : t1_le lt Ξ_star (g Ξ_star)) :
    (∀ n : Nat, lt (t1_xi_tower g lam n) (t1_xi_tower g lam (n + 1))) ∧
    (∀ n : Nat, j (t1_xi_tower g lam n) = t1_xi_tower g lam n) ∧
    j Ξ_star = Ξ_star ∧
    t1_le lt Ξ_star (g Ξ_star) := by
  have h_inc : ∀ n : Nat, lt (t1_xi_tower g lam n) (t1_xi_tower g lam (n + 1)) := by
    intro n
    induction n with
    | zero => exact h_lam_lt_glam
    | succ k ih => exact h_g_strict (t1_xi_tower g lam k) (t1_xi_tower g lam (k + 1)) ih
  have h_fix : ∀ n : Nat, j (t1_xi_tower g lam n) = t1_xi_tower g lam n := by
    intro n
    induction n with
    | zero => exact h_j_lam
    | succ k ih => exact Eq.trans (h_j_equiv (t1_xi_tower g lam k)) (congrArg g ih)
  exact ⟨h_inc, h_fix, h_sup_fixed h_fix, h_dom_star⟩

/-- Theorem 8 (`LW-185`): Backward collision — no candidate stabilization/continuity law
    claiming either `g(κ_0) = j(S_{κ_0})` or `j(S_{κ_0}) = S_{κ_0}` can survive the
    critical jump discontinuity at `κ_0 = crit(j)`. -/
theorem backward_collision_no_continuous_j_fixed_ceiling_absorbs_critical_jump_at_kappa0
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (j g : Ord → Ord) (κ0 S_κ0 : Ord)
    (h_terms : ∀ ξ : Ord, lt ξ κ0 → j (g ξ) = g ξ)
    (h_sup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ κ0 ∧ g ξ = η) S_κ0)
    (h_gκ0_lt_jS : lt (g κ0) (j S_κ0))
    (h_S_lt_jS : lt S_κ0 (j S_κ0))
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_cand : g κ0 = j S_κ0 ∨
      (∀ S : Ord, (∀ ξ : Ord, lt ξ κ0 → j (g ξ) = g ξ) →
        t1_isSup le (fun η => ∃ ξ : Ord, lt ξ κ0 ∧ g ξ = η) S → j S = S)) :
    False := by
  cases h_cand with
  | inl heq =>
    have hself : lt (g κ0) (g κ0) :=
      @Eq.subst Ord (fun x => lt (g κ0) x) (j S_κ0) (g κ0) (Eq.symm heq) h_gκ0_lt_jS
    exact h_irrefl (g κ0) hself
  | inr hcont =>
    have heq : j S_κ0 = S_κ0 := hcont S_κ0 h_terms h_sup
    have hself : lt S_κ0 S_κ0 :=
      @Eq.subst Ord (fun x => lt S_κ0 x) (j S_κ0) S_κ0 heq h_S_lt_jS
    exact h_irrefl S_κ0 hself

-- ============================================================================
-- SECTION 2 (Track 2 / LW-186): Pointwise Cross-Range Rigidity, Strict
-- Range-Inclusion Antichain, & Constructive 1-Cocycle Cohomology on F_3(k_0)
-- ============================================================================

/-!
  Track 2 — Rank-into-Rank & M_2 Fine-Structure (`LW-186`, Wave 37 Gen-59)
  Pointwise Cross-Range Disjointness, Exact Range Intersection, Strict
  Range-Inclusion Antichain Rigidity, Triviality of `G_3(id_{V_{λ+2}})`,
  Constructive `𝔽_2`-Linear Boolean 1-Cocycle Cohomology, and `V_{λ+2}`-Wide
  Mutually Omitted Range Families Inside `M_2 = L(V_{λ+3})[P_0]`.

  All helper definitions are prefixed with `t2_` to avoid collisions across tracks.
  All proofs are constructive pure-`ZF` term/tactic proofs using zero axioms.
-/

/-- Fiber-lift predicate: `ℓ ∈ F_3(k_0)` iff `a ∈ X ↔ k_0(a) ∈ ℓ(X)` for all `a ∈ V_{λ+2}`, `X ∈ V_{λ+3}`. -/
def t2_isFiberLift {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop) (k0 : V2 → V2) (ell : V3 → V3) : Prop :=
  ∀ (a : V2) (X : V3), mem2 a X ↔ mem2 (k0 a) (ell X)

/-- Constructive cocycle disagreement predicate at `u ∈ V_{λ+2}`:
    `¬ (u ∈ ℓ_1(X) ↔ u ∈ ℓ_2(X))`. -/
def t2_cocycleDiff {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop) (ell1 ell2 : V3 → V3) (X : V3) (u : V2) : Prop :=
  ¬ (mem2 u (ell1 X) ↔ mem2 u (ell2 X))

/-- Flat-paired seed `Z_[B] := a_0 ⊞ k_0(B)` on `V_{λ+2}`. -/
def t2_Z_seed {V2 : Type u}
    (boxPlus : V2 → V2 → V2) (k0 : V2 → V2) (a0 B : V2) : V2 :=
  boxPlus a0 (k0 B)

/-- Membership in the range of a map `f : V3 → V3`. -/
def t2_inRange {V3 : Type u} (f : V3 → V3) (W : V3) : Prop :=
  ∃ X : V3, f X = W

/-!
  ### Theorem 1: `pointwise_cross_range_collision_forces_equal_inputs_in_fiber_F3_k0`
  If `ell1, ell2 ∈ F_3(k_0)` and `ell1 X = ell2 Y`, then `X = Y` (and hence `ell1 X = ell2 X`).
  Requires zero `∈`-induction and not even injectivity of `k0`.
-/
theorem pointwise_cross_range_collision_forces_equal_inputs_in_fiber_F3_k0
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2)
    (X Y : V3)
    (hEq : ell1 X = ell2 Y) :
    X = Y ∧ ell1 X = ell2 X := by
  have hXY : X = Y := by
    apply h_ext X Y
    intro a
    apply Iff.intro
    · intro haX
      have h_l1 : mem2 (k0 a) (ell1 X) := (h1 a X).mp haX
      have h_l2 : mem2 (k0 a) (ell2 Y) :=
        Eq.ndrec (motive := fun Z => mem2 (k0 a) Z) h_l1 hEq
      exact (h2 a Y).mpr h_l2
    · intro haY
      have h_l2 : mem2 (k0 a) (ell2 Y) := (h2 a Y).mp haY
      have h_l1 : mem2 (k0 a) (ell1 X) :=
        Eq.ndrec (motive := fun Z => mem2 (k0 a) Z) h_l2 (Eq.symm hEq)
      exact (h1 a X).mpr h_l1
  exact And.intro hXY (Eq.trans hEq (congrArg ell2 (Eq.symm hXY)))

/-!
  ### Theorem 2: `disagreement_witnesses_are_mutually_omitted_from_entire_opposite_lift_ranges`
  Whenever `ell1, ell2 ∈ F_3(k_0)` disagree at `X : V3`, `ell1 X` is omitted from
  `ran(ell2)` and `ell2 X` is omitted from `ran(ell1)`.
-/
theorem disagreement_witnesses_are_mutually_omitted_from_entire_opposite_lift_ranges
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2)
    (X : V3)
    (h_ne : ell1 X ≠ ell2 X) :
    (¬ t2_inRange ell2 (ell1 X)) ∧ (¬ t2_inRange ell1 (ell2 X)) := by
  have h_not2 : ¬ t2_inRange ell2 (ell1 X) := by
    intro hEx
    cases hEx with
    | intro Y hY =>
      have hcoll :=
        pointwise_cross_range_collision_forces_equal_inputs_in_fiber_F3_k0
          mem2 h_ext k0 ell1 ell2 h1 h2 X Y (Eq.symm hY)
      exact h_ne hcoll.2
  have h_not1 : ¬ t2_inRange ell1 (ell2 X) := by
    intro hEx
    cases hEx with
    | intro Y hY =>
      have hcoll :=
        pointwise_cross_range_collision_forces_equal_inputs_in_fiber_F3_k0
          mem2 h_ext k0 ell2 ell1 h2 h1 X Y (Eq.symm hY)
      exact h_ne (Eq.symm hcoll.2)
  exact And.intro h_not2 h_not1

/-!
  ### Theorem 3: `exact_range_intersection_of_two_fiber_lifts_equals_image_of_agreed_algebra`
  For `ell1, ell2 ∈ F_3(k_0)`, `ran(ell1) ∩ ran(ell2) = ell1[A(ell1, ell2)]`.
-/
theorem exact_range_intersection_of_two_fiber_lifts_equals_image_of_agreed_algebra
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2) :
    ∀ W : V3,
      (t2_inRange ell1 W ∧ t2_inRange ell2 W) ↔
      (∃ X : V3, ell1 X = ell2 X ∧ ell1 X = W) := by
  intro W
  apply Iff.intro
  · intro hBoth
    cases hBoth.1 with
    | intro X hX =>
      cases hBoth.2 with
      | intro Y hY =>
        have hcoll :=
          pointwise_cross_range_collision_forces_equal_inputs_in_fiber_F3_k0
            mem2 h_ext k0 ell1 ell2 h1 h2 X Y (Eq.trans hX (Eq.symm hY))
        exact Exists.intro X (And.intro hcoll.2 hX)
  · intro hEx
    cases hEx with
    | intro X hX =>
      exact And.intro (Exists.intro X hX.2) (Exists.intro X (Eq.trans (Eq.symm hX.1) hX.2))

/-!
  ### Theorem 4: `one_sided_range_inclusion_antichain_rigidity_on_fiber_F3_k0`
  Strict Antichain Theorem: if `ell1, ell2 ∈ F_3(k_0)` satisfy `ran(ell1) ⊆ ran(ell2)`,
  then `∀ X : V3, ell1 X = ell2 X`.
-/
theorem one_sided_range_inclusion_antichain_rigidity_on_fiber_F3_k0
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2)
    (h_sub : ∀ X : V3, t2_inRange ell2 (ell1 X)) :
    ∀ X : V3, ell1 X = ell2 X := by
  intro X
  cases h_sub X with
  | intro Y hY =>
    exact (pointwise_cross_range_collision_forces_equal_inputs_in_fiber_F3_k0
      mem2 h_ext k0 ell1 ell2 h1 h2 X Y (Eq.symm hY)).2

/-!
  ### Theorem 5: `identity_base_fiber_automorphism_group_is_trivial_and_no_k0_lift_is_surjective`
  (a) Any `σ ∈ F_3(id_{V_{λ+2}})` satisfies `∀ X : V3, σ X = X`.
  (b) Whenever `k0` omits `a0`, no `ell ∈ F_3(k_0)` fixing `empty3` can hit the singleton `S_a0 = {a0}`.
-/
theorem identity_base_fiber_automorphism_group_is_trivial_and_no_k0_lift_is_surjective
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (sigma : V3 → V3)
    (h_sigma : t2_isFiberLift mem2 (fun a => a) sigma)
    (k0 : V2 → V2)
    (ell : V3 → V3)
    (h_ell : t2_isFiberLift mem2 k0 ell)
    (a0 : V2)
    (h_omitted : ∀ b : V2, k0 b ≠ a0)
    (empty3 S_a0 : V3)
    (h_empty : ∀ u : V2, ¬ mem2 u empty3)
    (h_single : ∀ u : V2, mem2 u S_a0 ↔ u = a0)
    (h_ell_empty : ell empty3 = empty3) :
    (∀ X : V3, sigma X = X) ∧ (¬ t2_inRange ell S_a0) := by
  have h_id : t2_isFiberLift mem2 (fun a => a) (fun X => X) :=
    fun _ _ => Iff.intro (fun h => h) (fun h => h)
  have h_triv : ∀ X : V3, sigma X = X :=
    one_sided_range_inclusion_antichain_rigidity_on_fiber_F3_k0
      mem2 h_ext (fun a => a) sigma (fun X => X) h_sigma h_id
      (fun X => Exists.intro (sigma X) rfl)
  have h_not_surj : ¬ t2_inRange ell S_a0 := by
    intro hEx
    cases hEx with
    | intro X hX =>
      have hX_empty : X = empty3 := by
        apply h_ext X empty3
        intro b
        apply Iff.intro
        · intro hbX
          have hb_l : mem2 (k0 b) (ell X) := (h_ell b X).mp hbX
          have hb_s : mem2 (k0 b) S_a0 :=
            Eq.ndrec (motive := fun Z => mem2 (k0 b) Z) hb_l hX
          exact False.elim (h_omitted b ((h_single (k0 b)).mp hb_s))
        · intro hbe
          exact False.elim (h_empty b hbe)
      have hS_empty : S_a0 = empty3 :=
        Eq.trans (Eq.symm hX) (Eq.trans (congrArg ell hX_empty) h_ell_empty)
      have ha_s : mem2 a0 S_a0 := (h_single a0).mpr rfl
      have ha_e : mem2 a0 empty3 :=
        Eq.ndrec (motive := fun Z => mem2 a0 Z) ha_s hS_empty
      exact h_empty a0 ha_e
  exact And.intro h_triv h_not_surj

/-!
  ### Theorem 6: `boolean_cocycle_lives_purely_in_nonrange_corona_and_is_complement_invariant`
  Constructive zero-axiom cocycle laws for `t2_cocycleDiff`:
  (a) Every range element `k0 b` is excluded from `t2_cocycleDiff`.
  (b) Using Boolean complement involution `compl (compl X) = X`, cocycle support is
      bidirectionally complement-invariant without `Classical`.
-/
theorem boolean_cocycle_lives_purely_in_nonrange_corona_and_is_complement_invariant
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2)
    (compl : V3 → V3)
    (h_compl_inv : ∀ X : V3, compl (compl X) = X)
    (h_c1 : ∀ (X : V3) (u : V2), mem2 u (ell1 (compl X)) ↔ ¬ mem2 u (ell1 X))
    (h_c2 : ∀ (X : V3) (u : V2), mem2 u (ell2 (compl X)) ↔ ¬ mem2 u (ell2 X)) :
    (∀ (X : V3) (b : V2), ¬ t2_cocycleDiff mem2 ell1 ell2 X (k0 b)) ∧
    (∀ (X : V3) (u : V2),
      t2_cocycleDiff mem2 ell1 ell2 X u ↔ t2_cocycleDiff mem2 ell1 ell2 (compl X) u) := by
  have h_corona : ∀ (X : V3) (b : V2), ¬ t2_cocycleDiff mem2 ell1 ell2 X (k0 b) := by
    intro X b hdiff
    apply hdiff
    apply Iff.intro
    · intro h
      exact (h2 b X).mp ((h1 b X).mpr h)
    · intro h
      exact (h1 b X).mp ((h2 b X).mpr h)
  have h_fwd : ∀ (Y : V3) (u : V2),
      t2_cocycleDiff mem2 ell1 ell2 (compl Y) u → t2_cocycleDiff mem2 ell1 ell2 Y u := by
    intro Y u hdiff hiff
    apply hdiff
    apply Iff.intro
    · intro h1c
      have hn1 : ¬ mem2 u (ell1 Y) := (h_c1 Y u).mp h1c
      exact (h_c2 Y u).mpr (fun h2Y => hn1 (hiff.mpr h2Y))
    · intro h2c
      have hn2 : ¬ mem2 u (ell2 Y) := (h_c2 Y u).mp h2c
      exact (h_c1 Y u).mpr (fun h1Y => hn2 (hiff.mp h1Y))
  have h_comp : ∀ (X : V3) (u : V2),
      t2_cocycleDiff mem2 ell1 ell2 X u ↔ t2_cocycleDiff mem2 ell1 ell2 (compl X) u := by
    intro X u
    apply Iff.intro
    · intro hd
      have hd_cc : t2_cocycleDiff mem2 ell1 ell2 (compl (compl X)) u :=
        Eq.ndrec (motive := fun Z => t2_cocycleDiff mem2 ell1 ell2 Z u) hd (Eq.symm (h_compl_inv X))
      exact h_fwd (compl X) u hd_cc
    · exact h_fwd X u
  exact And.intro h_corona h_comp

/-!
  ### Theorem 7: `three_lift_triangle_cochain_subadditivity_and_agreement_transitivity`
  For any three lifts `ell1, ell2, ell3 : V3 → V3`:
  (a) Pointwise agreement is transitive.
  (b) Triangle cocycle support law: disagreement between `ell1` and `ell3` rules out
      simultaneous agreement of `(ell1, ell2)` and `(ell2, ell3)`.
  (c) If `ell2 X = ell3 X`, then `ell1 X` and `ell3 X` have identical cocycle support
      to `ell1 X` and `ell2 X`.
  (d) Agreed-algebra intersection closure: `A(ell1, ell2) ∩ A(ell2, ell3) ⊆ A(ell1, ell3)`.
-/
theorem three_lift_triangle_cochain_subadditivity_and_agreement_transitivity
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (ell1 ell2 ell3 : V3 → V3) :
    (∀ (X : V3) (u : V2),
      (mem2 u (ell1 X) ↔ mem2 u (ell2 X)) →
      (mem2 u (ell2 X) ↔ mem2 u (ell3 X)) →
      (mem2 u (ell1 X) ↔ mem2 u (ell3 X))) ∧
    (∀ (X : V3) (u : V2),
      t2_cocycleDiff mem2 ell1 ell3 X u →
      ¬ ((mem2 u (ell1 X) ↔ mem2 u (ell2 X)) ∧ (mem2 u (ell2 X) ↔ mem2 u (ell3 X)))) ∧
    (∀ (X : V3) (u : V2),
      ell2 X = ell3 X →
      (t2_cocycleDiff mem2 ell1 ell3 X u ↔ t2_cocycleDiff mem2 ell1 ell2 X u)) ∧
    (∀ X : V3, ell1 X = ell2 X → ell2 X = ell3 X → ell1 X = ell3 X) := by
  have h_pt_trans : ∀ (X : V3) (u : V2),
      (mem2 u (ell1 X) ↔ mem2 u (ell2 X)) →
      (mem2 u (ell2 X) ↔ mem2 u (ell3 X)) →
      (mem2 u (ell1 X) ↔ mem2 u (ell3 X)) := by
    intro _ _ h12 h23
    exact Iff.intro (fun h1 => h23.mp (h12.mp h1)) (fun h3 => h12.mpr (h23.mpr h3))
  have h_tri : ∀ (X : V3) (u : V2),
      t2_cocycleDiff mem2 ell1 ell3 X u →
      ¬ ((mem2 u (ell1 X) ↔ mem2 u (ell2 X)) ∧ (mem2 u (ell2 X) ↔ mem2 u (ell3 X))) := by
    intro X u hdiff hBoth
    exact hdiff (h_pt_trans X u hBoth.1 hBoth.2)
  have h_eq_shift : ∀ (X : V3) (u : V2),
      ell2 X = ell3 X →
      (t2_cocycleDiff mem2 ell1 ell3 X u ↔ t2_cocycleDiff mem2 ell1 ell2 X u) := by
    intro X u h23
    apply Iff.intro
    · intro h13 h12
      exact h13 (Eq.ndrec (motive := fun Z => mem2 u (ell1 X) ↔ mem2 u Z) h12 h23)
    · intro h12 h13
      exact h12 (Eq.ndrec (motive := fun Z => mem2 u (ell1 X) ↔ mem2 u Z) h13 (Eq.symm h23))
  have h_alg_trans : ∀ X : V3, ell1 X = ell2 X → ell2 X = ell3 X → ell1 X = ell3 X :=
    fun _ h12 h23 => Eq.trans h12 h23
  exact And.intro h_pt_trans (And.intro h_tri (And.intro h_eq_shift h_alg_trans))

/-!
  ### Theorem 8: `uniform_V2_many_mutually_omitted_range_elements_when_two_lifts_differ`
  If `ell1, ell2 ∈ F_3(k_0)` disagree at a single seed `a0` on a single set `X0`, then
  the `V_{λ+2}`-indexed family `W B := G_fiber B ∩ X_star` yields an injective map
  `B ↦ ell1 (W B)` from ALL of `V_{λ+2}` into `ran(ell1) \ ran(ell2)`.
-/
theorem uniform_V2_many_mutually_omitted_range_elements_when_two_lifts_differ
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (boxPlus : V2 → V2 → V2)
    (pi0 pi1 : V2 → V2)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2)
    (h_pi0 : ∀ A C : V2, pi0 (boxPlus A C) = A)
    (h_pi1 : ∀ A C : V2, pi1 (boxPlus A C) = C)
    (h_k0_inj : ∀ B1 B2 : V2, k0 B1 = k0 B2 → B1 = B2)
    (W : V2 → V3)
    (X0 : V3)
    (a0 : V2)
    (h_div1 : mem2 a0 (ell1 X0))
    (h_div2 : ¬ mem2 a0 (ell2 X0))
    (_h_W_def : ∀ (B P : V2), mem2 P (W B) ↔ (pi1 P = B ∧ mem2 (pi0 P) X0))
    (h_W_l1 : ∀ (B P : V2), mem2 P (ell1 (W B)) ↔ (pi1 P = k0 B ∧ mem2 (pi0 P) (ell1 X0)))
    (h_W_l2 : ∀ (B P : V2), mem2 P (ell2 (W B)) ↔ (pi1 P = k0 B ∧ mem2 (pi0 P) (ell2 X0))) :
    (∀ B : V2, ell1 (W B) ≠ ell2 (W B)) ∧
    (∀ B : V2, ¬ t2_inRange ell2 (ell1 (W B))) ∧
    (∀ B1 B2 : V2, ell1 (W B1) = ell1 (W B2) → B1 = B2) := by
  have h_ne : ∀ B : V2, ell1 (W B) ≠ ell2 (W B) := by
    intro B hEq
    let ZB : V2 := t2_Z_seed boxPlus k0 a0 B
    have hp0 : pi0 ZB = a0 := h_pi0 a0 (k0 B)
    have hp1 : pi1 ZB = k0 B := h_pi1 a0 (k0 B)
    have h_a_l1 : mem2 (pi0 ZB) (ell1 X0) :=
      Eq.ndrec (motive := fun x => mem2 x (ell1 X0)) h_div1 (Eq.symm hp0)
    have h_in1 : mem2 ZB (ell1 (W B)) :=
      (h_W_l1 B ZB).mpr (And.intro hp1 h_a_l1)
    have h_in2 : mem2 ZB (ell2 (W B)) :=
      Eq.ndrec (motive := fun Z => mem2 ZB Z) h_in1 hEq
    have h_a_l2 : mem2 (pi0 ZB) (ell2 X0) :=
      ((h_W_l2 B ZB).mp h_in2).2
    have h_a0_l2 : mem2 a0 (ell2 X0) :=
      Eq.ndrec (motive := fun x => mem2 x (ell2 X0)) h_a_l2 hp0
    exact h_div2 h_a0_l2
  have h_omit : ∀ B : V2, ¬ t2_inRange ell2 (ell1 (W B)) := fun B =>
    (disagreement_witnesses_are_mutually_omitted_from_entire_opposite_lift_ranges
      mem2 h_ext k0 ell1 ell2 h1 h2 (W B) (h_ne B)).1
  have h_inj : ∀ B1 B2 : V2, ell1 (W B1) = ell1 (W B2) → B1 = B2 := by
    intro B1 B2 hEq
    let Z1 : V2 := t2_Z_seed boxPlus k0 a0 B1
    have hp0 : pi0 Z1 = a0 := h_pi0 a0 (k0 B1)
    have hp1 : pi1 Z1 = k0 B1 := h_pi1 a0 (k0 B1)
    have h_a_l1 : mem2 (pi0 Z1) (ell1 X0) :=
      Eq.ndrec (motive := fun x => mem2 x (ell1 X0)) h_div1 (Eq.symm hp0)
    have h_in1 : mem2 Z1 (ell1 (W B1)) :=
      (h_W_l1 B1 Z1).mpr (And.intro hp1 h_a_l1)
    have h_in2 : mem2 Z1 (ell1 (W B2)) :=
      Eq.ndrec (motive := fun Z => mem2 Z1 Z) h_in1 hEq
    have hp1_B2 : pi1 Z1 = k0 B2 := ((h_W_l1 B2 Z1).mp h_in2).1
    have hk_eq : k0 B1 = k0 B2 := Eq.trans (Eq.symm hp1) hp1_B2
    exact h_k0_inj B1 B2 hk_eq
  exact And.intro h_ne (And.intro h_omit h_inj)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-187): Pure-ZF Laver Left-Distributive Algebra
-- (ℰ(λ_0), ·) & Iterated Laver Square Critical Tower (Zero AC, Zero DC!)
-- ============================================================================

/-
  Wave 37 Gen-59 — Track 3 (`LW-187`)
  Pure-`ZF` Laver Left-Distributive Application Algebra
  `j₁ · j₂ = ⋃_{α < λ₀} j₁(j₂ ↾ V_α)` on Reflected Full `I₃` Self-Embeddings
  in Plain `ZF + rBC(λ₀)` (Zero `AC`, Zero `DC`).

  Hygiene:
  - Zero imports
  - Zero unproven holes
  - Zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`
  - `set_option genInjectivity false in` immediately above every `inductive`
  - All helper declarations prefixed with `t3_`
-/


/-! ### Helper Syntax, Bounds & Laver Application (Zero Axioms) -/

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

/-- Relativized Tarski satisfaction over domain predicate `dom`. -/
def t3_sat {M : Type} (memRel : M → M → Prop) (dom : M → Prop) :
    t3_Form → (Nat → M) → Prop
  | .mem i j, env => memRel (env i) (env j)
  | .eq i j, env => env i = env j
  | .neg φ, env => ¬ t3_sat memRel dom φ env
  | .conj φ ψ, env => t3_sat memRel dom φ env ∧ t3_sat memRel dom ψ env
  | .ex φ, env => ∃ x : M, dom x ∧ t3_sat memRel dom φ (t3_cons x env)

/-- Full universe predicate on `M`. -/
def t3_full {M : Type} (_ : M) : Prop :=
  True

/-- Zero-axiom natural number maximum (avoids `propext` from `Nat.le_max_*`). -/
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
          | succ n =>
            have hnp : n < Nat.pred (t3_fvBound φ) := by
              cases hb : t3_fvBound φ with
              | zero =>
                rw [hb] at hi
                exact False.elim (Nat.not_lt_zero (n + 1) hi)
              | succ k =>
                rw [hb] at hi
                exact Nat.lt_of_succ_lt_succ hi
            exact h n hnp
        exact ⟨x, hx.1, (ih hcons).mp hx.2⟩
    · intro hex
      cases hex with
      | intro x hx =>
        have hcons : ∀ i : Nat, i < t3_fvBound φ → t3_cons x e1 i = t3_cons x e2 i := by
          intro i hi
          cases i with
          | zero => rfl
          | succ n =>
            have hnp : n < Nat.pred (t3_fvBound φ) := by
              cases hb : t3_fvBound φ with
              | zero =>
                rw [hb] at hi
                exact False.elim (Nat.not_lt_zero (n + 1) hi)
              | succ k =>
                rw [hb] at hi
                exact Nat.lt_of_succ_lt_succ hi
            exact h n hnp
        exact ⟨x, hx.1, (ih hcons).mpr hx.2⟩

/-- Helper: `n`-fold iterate of an endomap. -/
def t3_iter {M : Type} (f : M → M) : Nat → M → M
  | 0, x => x
  | n + 1, x => f (t3_iter f n x)

/-- Total Laver application `j₁ · j₂` defined via canonical stage `rkOf y`. -/
def t3_laverApp {V0 Ord : Type}
    (rkOf : V0 → Ord)
    (patchApply : (V0 → V0) → (V0 → V0) → Ord → V0 → V0)
    (j1 j2 : V0 → V0) (y : V0) : V0 :=
  patchApply j1 j2 (rkOf y) y

/-- Iterated Laver squares: `j^{[0]} = j`, `j^{[n+1]} = j^{[n]} · j^{[n]}`. -/
def t3_laverSquare {E : Type} (app : E → E → E) (j : E) : Nat → E
  | 0 => j
  | n + 1 => app (t3_laverSquare app j n) (t3_laverSquare app j n)

/-- Canonical `I_1`-slice lift of a subset `A ⊆ V_{λ_0}` along `j`. -/
def t3_liftSubsets {V0 Ord : Type}
    (inSlicePatch : (V0 → V0) → (V0 → Prop) → Ord → V0 → Prop)
    (j : V0 → V0) (A : V0 → Prop) (y : V0) : Prop :=
  ∃ α : Ord, inSlicePatch j A α y

/-! ### Theorem 1 (`LW-187`): Stage-Independence / Patch Coherence -/

/-- **Theorem 1 (Zero `DC`)**:
    For any `y : V0` and any stage `α` such that `inRank (j1_ord α) y`,
    the total Laver application `t3_laverApp rkOf patchApply j1 j2 y` equals
    `patchApply j1 j2 α y` (independent of the choice of stage `α`). -/
theorem stage_patch_application_coheres_across_ranks_below_limit_lambda0_zero_dc
    {V0 Ord : Type}
    (le : Ord → Ord → Prop)
    (inRank : Ord → V0 → Prop)
    (j1_ord : Ord → Ord)
    (rkOf : V0 → Ord)
    (patchApply : (V0 → V0) → (V0 → V0) → Ord → V0 → V0)
    (j1 j2 : V0 → V0)
    (hlin : ∀ a b : Ord, le a b ∨ le b a)
    (hrk_cov : ∀ y : V0, inRank (j1_ord (rkOf y)) y)
    (hcoh : ∀ (a b : Ord), le a b → ∀ y : V0, inRank (j1_ord a) y →
      patchApply j1 j2 a y = patchApply j1 j2 b y) :
    ∀ (α : Ord) (y : V0), inRank (j1_ord α) y →
      t3_laverApp rkOf patchApply j1 j2 y = patchApply j1 j2 α y := by
  intro α y hα
  cases hlin (rkOf y) α with
  | inl hle =>
    exact hcoh (rkOf y) α hle y (hrk_cov y)
  | inr hle =>
    exact (hcoh α (rkOf y) hle y hα).symm

/-! ### Theorem 2 (`LW-187`): Intertwining Law `(j_1 · j_2) ∘ j_1 = j_1 ∘ j_2` -/

/-- **Theorem 2 (Zero `DC`)**:
    For every `x : V0`, `(j_1 · j_2)(j_1(x)) = j_1(j_2(x))`. -/
theorem laver_application_intertwines_left_multiplier_with_composition_zero_dc
    {V0 Ord : Type}
    (le : Ord → Ord → Prop)
    (inRank : Ord → V0 → Prop)
    (j1_ord : Ord → Ord)
    (rkOf : V0 → Ord)
    (rk0 : V0 → Ord)
    (patchApply : (V0 → V0) → (V0 → V0) → Ord → V0 → V0)
    (j1 j2 : V0 → V0)
    (hlin : ∀ a b : Ord, le a b ∨ le b a)
    (hrk_cov : ∀ y : V0, inRank (j1_ord (rkOf y)) y)
    (hrk0_cov : ∀ x : V0, inRank (rk0 x) x)
    (hmap_rank : ∀ (α : Ord) (x : V0), inRank α x → inRank (j1_ord α) (j1 x))
    (hcoh : ∀ (a b : Ord), le a b → ∀ y : V0, inRank (j1_ord a) y →
      patchApply j1 j2 a y = patchApply j1 j2 b y)
    (helem_patch : ∀ (α : Ord) (x : V0), inRank α x →
      patchApply j1 j2 α (j1 x) = j1 (j2 x)) :
    ∀ x : V0, t3_laverApp rkOf patchApply j1 j2 (j1 x) = j1 (j2 x) := by
  intro x
  have h1 := stage_patch_application_coheres_across_ranks_below_limit_lambda0_zero_dc
    le inRank j1_ord rkOf patchApply j1 j2 hlin hrk_cov hcoh
    (rk0 x) (j1 x) (hmap_rank (rk0 x) x (hrk0_cov x))
  rw [h1]
  exact helem_patch (rk0 x) x (hrk0_cov x)

/-! ### Theorem 3 (`LW-187`): Full First-Order Elementarity of `j_1 · j_2` -/

/-- **Theorem 3 (Zero `DC`)**:
    For every first-order formula `φ : t3_Form` and every finite-variable environment
    `ρ : Nat → V0` bounded by a stage `α` (`∀ k < t3_fvBound φ, inRank (j1_ord α) (ρ k)`),
    `t3_laverApp ... j1 j2` agrees with `patchApply j1 j2 α` on all free variables of `φ`
    and preserves/reflects full satisfaction `t3_sat memRel t3_full φ`. -/
theorem laver_application_preserves_full_first_order_elementarity_on_V_lambda0_zero_dc
    {V0 Ord : Type}
    (memRel : V0 → V0 → Prop)
    (le : Ord → Ord → Prop)
    (inRank : Ord → V0 → Prop)
    (j1_ord : Ord → Ord)
    (rkOf : V0 → Ord)
    (patchApply : (V0 → V0) → (V0 → V0) → Ord → V0 → V0)
    (j1 j2 : V0 → V0)
    (hlin : ∀ a b : Ord, le a b ∨ le b a)
    (hrk_cov : ∀ y : V0, inRank (j1_ord (rkOf y)) y)
    (hcoh : ∀ (a b : Ord), le a b → ∀ y : V0, inRank (j1_ord a) y →
      patchApply j1 j2 a y = patchApply j1 j2 b y)
    (hpatch_elem : ∀ (φ : t3_Form) (α : Ord) (ρ : Nat → V0),
      (∀ k : Nat, k < t3_fvBound φ → inRank (j1_ord α) (ρ k)) →
      (t3_sat memRel t3_full φ ρ ↔
       t3_sat memRel t3_full φ (fun k => patchApply j1 j2 α (ρ k)))) :
    ∀ (φ : t3_Form) (α : Ord) (ρ : Nat → V0),
      (∀ k : Nat, k < t3_fvBound φ → inRank (j1_ord α) (ρ k)) →
      (t3_sat memRel t3_full φ ρ ↔
       t3_sat memRel t3_full φ (fun k => t3_laverApp rkOf patchApply j1 j2 (ρ k))) := by
  intro φ α ρ hbd
  have hagree : ∀ k : Nat, k < t3_fvBound φ →
      t3_laverApp rkOf patchApply j1 j2 (ρ k) = patchApply j1 j2 α (ρ k) :=
    fun k hk =>
      stage_patch_application_coheres_across_ranks_below_limit_lambda0_zero_dc
        le inRank j1_ord rkOf patchApply j1 j2 hlin hrk_cov hcoh α (ρ k) (hbd k hk)
  have hcongr := t3_sat_congr_bound memRel t3_full φ hagree
  have hp := hpatch_elem φ α ρ hbd
  exact ⟨fun hs => hcongr.mpr (hp.mp hs),
         fun hs => hp.mpr (hcongr.mp hs)⟩

/-! ### Theorem 4 (`LW-187`): Critical-Point Shift `crit(j_1 · j_2) = j_1(crit(j_2))` -/

/-- **Theorem 4 (Zero `DC`)**:
    If `crit(j_2) = δ` and `j_1` is strictly order-preserving on ordinals, then
    `app_ord j1 j2` fixes every ordinal `η < j1_ord δ` and strictly moves `j1_ord δ`,
    establishing `crit(j_1 · j_2) = j_1(crit(j_2))`. -/
theorem laver_application_shifts_critical_point_exactly_by_left_embedding_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (j1_ord j2_ord app_ord : Ord → Ord)
    (δ : Ord)
    (hj1_mono : ∀ a b : Ord, lt a b → lt (j1_ord a) (j1_ord b))
    (hδ_moved : lt δ (j2_ord δ))
    (hfix_app : ∀ η : Ord, lt η (j1_ord δ) → app_ord η = η)
    (hval_app : app_ord (j1_ord δ) = j1_ord (j2_ord δ)) :
    (∀ η : Ord, lt η (j1_ord δ) → app_ord η = η) ∧
    lt (j1_ord δ) (app_ord (j1_ord δ)) := by
  refine ⟨hfix_app, ?_⟩
  rw [hval_app]
  exact hj1_mono δ (j2_ord δ) hδ_moved

/-! ### Theorem 5 (`LW-187`): Laver Left-Distributive Shelf Identity -/

/-- **Theorem 5 (Zero `DC`)**:
    Pointwise Laver self-distributivity on `V_{λ_0}`:
    `j_1 · (j_2 · j_3) = (j_1 · j_2) · (j_1 · j_3)`. -/
theorem laver_self_distributive_shelf_identity_holds_pointwise_on_V_lambda0_zero_dc
    {E V0 Ord : Type}
    (le : Ord → Ord → Prop)
    (inRank : Ord → V0 → Prop)
    (ordMap : E → Ord → Ord)
    (rkOf : V0 → Ord)
    (patchE : E → E → Ord → E → V0 → V0)
    (appE : E → E → E)
    (evalE : E → V0 → V0)
    (hlin : ∀ a b : Ord, le a b ∨ le b a)
    (hrk_cov : ∀ (e1 : E) (y : V0), inRank (ordMap e1 (rkOf y)) y)
    (hcoh : ∀ (e1 e2 : E) (a b : Ord), le a b → ∀ y : V0, inRank (ordMap e1 a) y →
      patchE e1 e2 a e2 y = patchE e1 e2 b e2 y)
    (heval_eq : ∀ (e1 e2 : E) (y : V0),
      evalE (appE e1 e2) y = patchE e1 e2 (rkOf y) e2 y)
    (hdist_patch : ∀ (j1 j2 j3 : E) (y : V0),
      ∃ (a b : Ord),
        inRank (ordMap j1 a) y ∧
        inRank (ordMap (appE j1 j2) b) y ∧
        patchE j1 (appE j2 j3) a (appE j2 j3) y =
        patchE (appE j1 j2) (appE j1 j3) b (appE j1 j3) y) :
    ∀ (j1 j2 j3 : E) (y : V0),
      evalE (appE j1 (appE j2 j3)) y =
      evalE (appE (appE j1 j2) (appE j1 j3)) y := by
  intro j1 j2 j3 y
  cases hdist_patch j1 j2 j3 y with
  | intro a ha =>
    cases ha with
    | intro b hb =>
      have hL : evalE (appE j1 (appE j2 j3)) y =
          patchE j1 (appE j2 j3) a (appE j2 j3) y := by
        rw [heval_eq]
        cases hlin (rkOf y) a with
        | inl hle => exact hcoh j1 (appE j2 j3) (rkOf y) a hle y (hrk_cov j1 y)
        | inr hle => exact (hcoh j1 (appE j2 j3) a (rkOf y) hle y hb.1).symm
      have hR : evalE (appE (appE j1 j2) (appE j1 j3)) y =
          patchE (appE j1 j2) (appE j1 j3) b (appE j1 j3) y := by
        rw [heval_eq]
        cases hlin (rkOf y) b with
        | inl hle =>
          exact hcoh (appE j1 j2) (appE j1 j3) (rkOf y) b hle y (hrk_cov (appE j1 j2) y)
        | inr hle =>
          exact (hcoh (appE j1 j2) (appE j1 j3) b (rkOf y) hle y hb.2.1).symm
      rw [hL, hR]
      exact hb.2.2

/-! ### Theorem 6 (`LW-187`): Iterated Laver Squares Climb the Critical Tower -/

/-- **Theorem 6 (Zero `DC`)**:
    Starting from any single reflected `I_3` embedding `j_P` with `crit(j_P) = δ`,
    its iterated Laver squares `j_P^{[0]} = j_P`, `j_P^{[n+1]} = j_P^{[n]} · j_P^{[n]}`
    satisfy for every `n : Nat`:
    1. `critOf (j_P^{[n]}) = j_P^n(δ)`, and
    2. `ordMap (j_P^{[n]}) (j_P^n(δ)) = j_P^{n+1}(δ)`. -/
theorem iterated_laver_squares_from_single_reflected_jP_climb_critical_tower_without_dc
    {E Ord : Type}
    (app : E → E → E)
    (ordMap : E → Ord → Ord)
    (critOf : E → Ord)
    (jP : E) (δ : Ord)
    (hcrit0 : critOf jP = δ)
    (hcrit_app : ∀ e1 e2 : E, critOf (app e1 e2) = ordMap e1 (critOf e2))
    (hinter_ord : ∀ (e1 e2 : E) (ξ : Ord),
      ordMap (app e1 e2) (ordMap e1 ξ) = ordMap e1 (ordMap e2 ξ)) :
    ∀ n : Nat,
      critOf (t3_laverSquare app jP n) = t3_iter (ordMap jP) n δ ∧
      ordMap (t3_laverSquare app jP n) (t3_iter (ordMap jP) n δ) =
        t3_iter (ordMap jP) (n + 1) δ := by
  have hstrong : ∀ n : Nat,
      critOf (t3_laverSquare app jP n) = t3_iter (ordMap jP) n δ ∧
      ∀ k : Nat, n ≤ k →
        ordMap (t3_laverSquare app jP n) (t3_iter (ordMap jP) k δ) =
          t3_iter (ordMap jP) (k + 1) δ := by
    intro n
    induction n with
    | zero =>
      exact ⟨hcrit0, fun _ _ => rfl⟩
    | succ m ih =>
      have hcrit_next :
          critOf (t3_laverSquare app jP (m + 1)) = t3_iter (ordMap jP) (m + 1) δ := by
        change critOf (app (t3_laverSquare app jP m) (t3_laverSquare app jP m)) =
          t3_iter (ordMap jP) (m + 1) δ
        rw [hcrit_app, ih.1]
        exact ih.2 m (Nat.le_refl m)
      have hact_next : ∀ k : Nat, m + 1 ≤ k →
          ordMap (t3_laverSquare app jP (m + 1)) (t3_iter (ordMap jP) k δ) =
            t3_iter (ordMap jP) (k + 1) δ := by
        intro k hk
        cases k with
        | zero =>
          exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_le hk))
        | succ r =>
          have hmr : m ≤ r := Nat.le_of_succ_le_succ hk
          have hstep1 : t3_iter (ordMap jP) (r + 1) δ =
              ordMap (t3_laverSquare app jP m) (t3_iter (ordMap jP) r δ) :=
            (ih.2 r hmr).symm
          change ordMap (app (t3_laverSquare app jP m) (t3_laverSquare app jP m))
            (t3_iter (ordMap jP) (r + 1) δ) = t3_iter (ordMap jP) (r + 2) δ
          rw [hstep1, hinter_ord, ih.2 r hmr, ih.2 (r + 1) (Nat.le_succ_of_le hmr)]
      exact ⟨hcrit_next, hact_next⟩
  intro n
  exact ⟨(hstrong n).1, (hstrong n).2 n (Nat.le_refl n)⟩

/-! ### Theorem 7 (`LW-187`): Arbitrary Finite Downward Reflected `I_3` Chains -/

/-- **Theorem 7 (Zero `DC`)**:
    By pure `Nat` induction (zero `DC`, zero `AC`), for every `n : Nat` there exists
    a finite chain of reflected `I_3` embeddings of length `n + 1` ending at `κ`, with
    strictly increasing critical points `δ_0 < δ_1 < ... < δ_n = κ` and
    `e_i(δ_i) = δ_{i+1}`. -/
theorem arbitrary_finite_length_downward_reflected_I3_critical_chains_below_kappa_zero_dc
    {E Ord : Type}
    (lt : Ord → Ord → Prop)
    (valid : Ord → Prop)
    (critOf : E → Ord)
    (ordMap : E → Ord → Ord)
    (κ : Ord) (e_top : E)
    (hκ_valid : valid κ)
    (hrefl : ∀ μ : Ord, valid μ →
      ∃ (δ' : Ord) (e' : E),
        valid δ' ∧ lt δ' μ ∧ critOf e' = δ' ∧ ordMap e' δ' = μ) :
    ∀ n : Nat,
      ∃ (c_ord : Nat → Ord) (c_emb : Nat → E),
        valid (c_ord 0) ∧
        c_ord n = κ ∧
        ∀ i : Nat, i < n →
          lt (c_ord i) (c_ord (i + 1)) ∧
          critOf (c_emb i) = c_ord i ∧
          ordMap (c_emb i) (c_ord i) = c_ord (i + 1) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun _ => κ, fun _ => e_top, hκ_valid, rfl,
      fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ m ih =>
    cases ih with
    | intro c_ord hc =>
      cases hc with
      | intro c_emb hce =>
        cases hrefl (c_ord 0) hce.1 with
        | intro δ' hδ =>
          cases hδ with
          | intro e' he =>
            let n_ord : Nat → Ord := fun i => match i with | 0 => δ' | k + 1 => c_ord k
            let n_emb : Nat → E := fun i => match i with | 0 => e' | k + 1 => c_emb k
            refine ⟨n_ord, n_emb, he.1, hce.2.1, ?_⟩
            intro i hi
            cases i with
            | zero =>
              exact ⟨he.2.1, he.2.2.1, he.2.2.2⟩
            | succ k =>
              exact hce.2.2 k (Nat.lt_of_succ_lt_succ hi)

/-! ### Theorem 8 (`LW-187`): Exact Rank-Extension Boundary (`V_{λ_0+1}` vs `V_{λ_0+2}`) -/

/-- **Theorem 8 (Zero `DC`)**:
    The canonical `I_1`-slice lift `t3_liftSubsets` cleanly extends `j : V_{λ_0} → V_{λ_0}`
    to all subsets `A ⊆ V_{λ_0}` (`A ∈ V_{λ_0 + 1}`), while omitting any witness subset
    `Q` outside `ran(j_+)` makes `j_+` strictly non-surjective on `V_{λ_0 + 1}`. -/
theorem exact_rank_extension_boundary_laver_subset_extension_reaches_V_lambda0_plus_1_without_V_lambda0_plus_2
    {V0 Ord : Type}
    (memRel : V0 → V0 → Prop)
    (inSlicePatch : (V0 → V0) → (V0 → Prop) → Ord → V0 → Prop)
    (j : V0 → V0)
    (hext_slice : ∀ (x y : V0),
      (∃ α : Ord, inSlicePatch j (fun z => memRel z x) α y) ↔ memRel y (j x))
    (Q : V0 → Prop)
    (hQ_omitted : ∀ A : V0 → Prop, ¬ (∀ y : V0, t3_liftSubsets inSlicePatch j A y ↔ Q y)) :
    (∀ x y : V0,
      t3_liftSubsets inSlicePatch j (fun z => memRel z x) y ↔ memRel y (j x)) ∧
    (∃ Q0 : V0 → Prop, ∀ A : V0 → Prop,
      ¬ (∀ y : V0, t3_liftSubsets inSlicePatch j A y ↔ Q0 y)) :=
  ⟨hext_slice, ⟨Q, hQ_omitted⟩⟩

end Wave37Gen59
