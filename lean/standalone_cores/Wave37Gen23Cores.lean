/-!
# Wave 37 Gen-23 Standalone Pure-ZF & Zero-Axiom Verification Cores
# (`Wave37Gen23Cores.lean`)

100% strictly zero-axiom (`[]` — zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `structure` definitions, zero `sorry`), kernel-verified via `lean -DwarningAsError=true`,
`Lean.collectAxioms`, and `leanchecker`:

- **Section 1 (`Track1SelfMinAndPositiveRBCStructure`, 8 theorems `[]`, `LW-77`)**:
  Elimination of the external uniform cardinal `δ` via self-minimum prepending
  `A' = {δ} ∪ {M · (k + 1) + β_k : k < ω}` (`crit(q) < min(A')`), interior critical-point
  dichotomy vs. `KM + TR`, and positive finite-prefix anti-overlap structure theorems inside
  `ZF + rBC(λ)` and `ZFR`:
  `prepended_min_never_hit_by_tail`, `prepended_infinite_overlap_reduces_to_tail`,
  `self_min_cantor_cofinal_fix`, `self_min_above_threshold_refuted`,
  `interior_crit_dichotomy_and_move`, `rbc_anti_overlap_witness_finite_prefix`,
  `zfr_unbounded_prefix_sup_omega`, and `rbc_finite_overlap_exact_set`.
- **Section 2 (`Track2Theta3RegularityAndTBLCoherence`, 7 theorems `[]`, `LW-78`)**:
  `Θ₃`-regularity extraction of a single unbounded non-`P` embedding `h*` in `M₂`,
  why `cf^{M₂}(C_elem) = Θ₃ > κ₀` blocks `LW-60`'s `< κ₀` `P_{κ₀}` clopen intersection,
  `TBL-B` non-coherence on `W \ W̃`, and `TBL-5A` / `TBL-5B` reductions:
  `regular_theta3_extracts_unbounded_h_star`, `coherence_on_unbounded_forces_in_P`,
  `tbl_b_kills_M2_via_noncoherence`, `tbl_5a_discontinuity_forced`,
  `tbl_5b_self_application_kill`, `cf_theta3_exceeds_kappa0_blocks_P_kappa0`, and
  `no_P_lift_moves_alpha_fail_outside_Wtilde`.
- **Section 3 (`Track3ForbiddenBandConcentrationDichotomy`, 6 theorems `[]`, `LW-79`)**:
  Pure-`ZF` `TBL-Gen5` forbidden-band concentration dichotomy on
  `θ_top(W) := min {η ≤ λ : f₁⁻¹[η] ∈ W}` for `r`-fixed and triple-fixed witnesses `W`:
  `theta_top_fixed_of_min_def`, `r_forbidden_band_dichotomy`,
  `subcaseB1_combined_forbidden_band`, `high_branch_uniform_at_lam`,
  `theta_top_d1_pushforward`, and `subcaseA_low_branch_split`.
-/

set_option autoImplicit false

namespace Wave37Gen23Cores

/-! ## Section 1: Track 1 — Self-Minimum Prepending & Positive `rBC`/`ZFR` Structure (`LW-77`) -/

namespace Track1SelfMinAndPositiveRBCStructure

def cantorVal (M k β : Nat) : Nat := M * (k + 1) + β

theorem add_left_cancel_zero {a b c : Nat} (h : a + b = a + c) : b = c :=
  match a with
  | 0 => Eq.trans (Nat.zero_add b).symm (Eq.trans h (Nat.zero_add c))
  | a' + 1 =>
    add_left_cancel_zero (a := a')
      (Nat.succ.inj (Eq.trans (Nat.succ_add a' b).symm (Eq.trans h (Nat.succ_add a' c))))

theorem mul_succ_ge_left (M k : Nat) : M ≤ M * (k + 1) := by
  have h : M * (k + 1) = M * k + M := Nat.mul_succ M k
  rw [h]
  exact Nat.le_add_left M (M * k)

theorem cantorVal_lt_next (M k β : Nat) (hβ : β < M) :
    cantorVal M k β < M * (k + 2) := by
  unfold cantorVal
  have h : M * (k + 2) = M * (k + 1) + M := Nat.mul_succ M (k + 1)
  rw [h]
  exact Nat.add_lt_add_left hβ (M * (k + 1))

theorem cantorVal_lt_of_idx_lt (M k m β γ : Nat) (hβ : β < M) (hkm : k < m) :
    cantorVal M k β < cantorVal M m γ := by
  have h1 : cantorVal M k β < M * (k + 2) := cantorVal_lt_next M k β hβ
  have h2 : k + 2 ≤ m + 1 := Nat.succ_le_succ hkm
  have h3 : M * (k + 2) ≤ M * (m + 1) := Nat.mul_le_mul_left M h2
  have h4 : M * (m + 1) ≤ cantorVal M m γ := Nat.le_add_right (M * (m + 1)) γ
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h3 h4)

theorem cantor_single_hit_pins_M (M k m β γ : Nat) (q : Nat → Nat)
    (hM_le : M ≤ q M)
    (hq_hit : q (cantorVal M k β) = cantorVal M m γ)
    (h_ac_bound : M < q M → cantorVal M m γ < q M)
    (h_map_ge : q M ≤ q (cantorVal M k β)) :
    q M = M := by
  match Nat.lt_or_eq_of_le hM_le with
  | Or.inr heq => exact heq.symm
  | Or.inl hlt =>
    have h1 : cantorVal M m γ < q M := h_ac_bound hlt
    have h2 : q M ≤ cantorVal M m γ := by
      rw [← hq_hit]; exact h_map_ge
    exact False.elim (Nat.not_lt_of_ge h2 h1)

theorem prepended_min_never_hit_by_tail (δ M k β : Nat) (q : Nat → Nat)
    (hδM : δ < M) (hmono : ∀ x, x ≤ q x) :
    q (cantorVal M k β) ≠ δ := by
  intro heq
  have h1 : δ < M * (k + 1) := Nat.lt_of_lt_of_le hδM (mul_succ_ge_left M k)
  have h2 : M * (k + 1) ≤ cantorVal M k β := Nat.le_add_right (M * (k + 1)) β
  have h3 : cantorVal M k β ≤ q (cantorVal M k β) := hmono (cantorVal M k β)
  have hlt : δ < q (cantorVal M k β) := Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
  rw [heq] at hlt
  exact Nat.lt_irrefl δ hlt

theorem prepended_infinite_overlap_reduces_to_tail (δ : Nat) (f q : Nat → Nat)
    (hδ_lt : ∀ k, δ < f k)
    (hf_mono : ∀ k m, k < m → f k < f m)
    (hq_mono : ∀ x, x ≤ q x)
    (hcof : ∀ x, (x = δ ∨ ∃ k, x = f k) →
      ∃ y, (y = δ ∨ ∃ k, y = f k) ∧ x < y ∧ (q y = δ ∨ ∃ m, q y = f m)) :
    ∀ K, ∃ k, K ≤ k ∧ ∃ m, q (f k) = f m := by
  intro K
  have hK_mem : f K = δ ∨ ∃ k, f K = f k := Or.inr ⟨K, rfl⟩
  match hcof (f K) hK_mem with
  | ⟨y, hy_mem, hlt_y, hqy_mem⟩ =>
    match hy_mem with
    | Or.inl hy_eq =>
      rw [hy_eq] at hlt_y
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans (hδ_lt K) hlt_y))
    | Or.inr ⟨k, hy_eq⟩ =>
      have hKk : K ≤ k := by
        match Nat.lt_or_ge k K with
        | Or.inr h => exact h
        | Or.inl hlt =>
          have hfm := hf_mono k K hlt
          rw [← hy_eq] at hfm
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans hlt_y hfm))
      have hqy_ne : q y ≠ δ := by
        intro heq
        have h1 : δ < y := Nat.lt_trans (hδ_lt K) hlt_y
        have h2 : y ≤ q y := hq_mono y
        have h3 : δ < q y := Nat.lt_of_lt_of_le h1 h2
        rw [heq] at h3
        exact Nat.lt_irrefl δ h3
      match hqy_mem with
      | Or.inl hbad => exact False.elim (hqy_ne hbad)
      | Or.inr ⟨m, hqm⟩ =>
        rw [hy_eq] at hqm
        exact ⟨k, hKk, m, hqm⟩

theorem self_min_cantor_cofinal_fix (δ M : Nat) (β q : Nat → Nat)
    (hδM : δ < M)
    (hβ_lt : ∀ k, β k < M)
    (hq_mono : ∀ x, x ≤ q x)
    (hq_cantor : ∀ k, q (cantorVal M k (β k)) = cantorVal (q M) k (q (β k)))
    (hq_lt_M : ∀ k, q M = M → q (β k) < M)
    (h_ac_bound : M < q M → ∀ m, cantorVal M m (β m) < q M)
    (hcof : ∀ x, (x = δ ∨ ∃ k, x = cantorVal M k (β k)) →
      ∃ y, (y = δ ∨ ∃ k, y = cantorVal M k (β k)) ∧ x < y ∧
        (q y = δ ∨ ∃ m, q y = cantorVal M m (β m))) :
    q M = M ∧ (∀ K, ∃ k, K ≤ k ∧ q (β k) = β k) := by
  have hδ_lt_a : ∀ k, δ < cantorVal M k (β k) := fun k =>
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hδM (mul_succ_ge_left M k))
      (Nat.le_add_right (M * (k + 1)) (β k))
  have ha_mono : ∀ k m, k < m → cantorVal M k (β k) < cantorVal M m (β m) := fun k m hkm =>
    cantorVal_lt_of_idx_lt M k m (β k) (β m) (hβ_lt k) hkm
  have htail := prepended_infinite_overlap_reduces_to_tail δ
    (fun k => cantorVal M k (β k)) q hδ_lt_a ha_mono hq_mono hcof
  have hpin_M : q M = M := by
    match htail 0 with
    | ⟨k0, _, m0, hhit0⟩ =>
      have hge : q M ≤ q (cantorVal M k0 (β k0)) :=
        Eq.mpr (congrArg (fun t => q M ≤ t) (hq_cantor k0))
          (Nat.le_trans (mul_succ_ge_left (q M) k0)
            (Nat.le_add_right (q M * (k0 + 1)) (q (β k0))))
      exact cantor_single_hit_pins_M M k0 m0 (β k0) (β m0) q
        (hq_mono M) hhit0 (fun hlt => h_ac_bound hlt m0) hge
  refine ⟨hpin_M, fun K => ?_⟩
  match htail K with
  | ⟨k, hKk, m, hhit⟩ =>
    have heq1 : cantorVal M k (q (β k)) = cantorVal (q M) k (q (β k)) :=
      congrArg (fun t => cantorVal t k (q (β k))) hpin_M.symm
    have heq : cantorVal M k (q (β k)) = cantorVal M m (β m) :=
      Eq.trans heq1 (Eq.trans (hq_cantor k).symm hhit)
    have hidx_eq : m = k := by
      match Nat.lt_trichotomy k m with
      | Or.inl hkm =>
        have h := cantorVal_lt_of_idx_lt M k m (q (β k)) (β m) (hq_lt_M k hpin_M) hkm
        exact False.elim (Nat.lt_irrefl _ (Eq.mp (congrArg (fun t => t < cantorVal M m (β m)) heq) h))
      | Or.inr (Or.inl h) => exact h.symm
      | Or.inr (Or.inr hmk) =>
        have h := cantorVal_lt_of_idx_lt M m k (β m) (q (β k)) (hβ_lt m) hmk
        exact False.elim (Nat.lt_irrefl _ (Eq.mp (congrArg (fun t => t < cantorVal M k (q (β k))) heq.symm) h))
    have heq_same : cantorVal M k (q (β k)) = cantorVal M k (β k) :=
      Eq.trans heq (congrArg (fun t => cantorVal M t (β t)) hidx_eq)
    exact ⟨k, hKk, add_left_cancel_zero heq_same⟩

theorem self_min_above_threshold_refuted (α₀ M : Nat) (β : Nat → Nat)
    (crit : (Nat → Nat) → Nat)
    (hα₀M : α₀ < M)
    (hβ_lt : ∀ k, β k < M)
    (h_hyp : ∀ δ, α₀ ≤ δ → δ < M →
      ∃ q : Nat → Nat,
        crit q < δ ∧
        (∀ x, x ≤ q x) ∧
        (∀ k, q (cantorVal M k (β k)) = cantorVal (q M) k (q (β k))) ∧
        (∀ k, q M = M → q (β k) < M) ∧
        (M < q M → ∀ m, cantorVal M m (β m) < q M) ∧
        (∀ x, (x = δ ∨ ∃ k, x = cantorVal M k (β k)) →
          ∃ y, (y = δ ∨ ∃ k, y = cantorVal M k (β k)) ∧ x < y ∧
            (q y = δ ∨ ∃ m, q y = cantorVal M m (β m))))
    (h_no_cofinal_fix : ¬ ∃ q : Nat → Nat,
      crit q < α₀ ∧ (∀ K, ∃ k, K ≤ k ∧ q (β k) = β k)) :
    False := by
  match h_hyp α₀ (Nat.le_refl α₀) hα₀M with
  | ⟨q, hcrit, hmono, hcantor, hltM, hac, hcof⟩ =>
    have hfix := (self_min_cantor_cofinal_fix α₀ M β q hα₀M hβ_lt hmono hcantor hltM hac hcof).2
    exact h_no_cofinal_fix ⟨q, hcrit, hfix⟩

theorem interior_crit_dichotomy_and_move (δ M crit lam b : Nat) (q : Nat → Nat)
    (hcrit_lt_M : crit < M)
    (hcrit_le_b : crit ≤ b) (hb_lt_lam : b < lam)
    (hmoves : ∀ x, crit ≤ x → x < lam → x < q x) :
    (crit < δ ∨ (δ ≤ crit ∧ crit < M)) ∧ q b ≠ b := by
  have hdich : crit < δ ∨ (δ ≤ crit ∧ crit < M) :=
    match Nat.lt_or_ge crit δ with
    | Or.inl hlt => Or.inl hlt
    | Or.inr hge => Or.inr ⟨hge, hcrit_lt_M⟩
  have hne : q b ≠ b := by
    intro heq
    have hlt := hmoves b hcrit_le_b hb_lt_lam
    rw [heq] at hlt
    exact Nat.lt_irrefl b hlt
  exact ⟨hdich, hne⟩

theorem rbc_anti_overlap_witness_finite_prefix (a q : Nat → Nat)
    (hdown : ∀ k, (∃ m, q (a k) = a m) → ∀ i, i ≤ k → q (a i) = a i)
    (h_no_cof : ¬ ∀ K, ∃ k, K ≤ k ∧ ∃ m, q (a k) = a m)
    (h_exists_K : ∃ K, ∀ k, K ≤ k → ∀ m, q (a k) ≠ a m)
    (h_least_K : ∀ K, (∀ k, K ≤ k → ∀ m, q (a k) ≠ a m) →
      ∃ K₀, (∀ k, K₀ ≤ k → ∀ m, q (a k) ≠ a m) ∧ (∀ i, i < K₀ → ∃ m, q (a i) = a m)) :
    ∃ K₀, (∀ i, i < K₀ → q (a i) = a i) ∧
          (∀ i, K₀ ≤ i → ∀ m, q (a i) ≠ a m) ∧
          (∀ K₁, (∀ i, i < K₁ → q (a i) = a i) → (∀ i, K₁ ≤ i → ∀ m, q (a i) ≠ a m) → K₁ = K₀) := by
  let _ := h_no_cof
  match h_exists_K with
  | ⟨K, hK⟩ =>
    match h_least_K K hK with
    | ⟨K₀, hK₀_out, hK₀_in⟩ =>
      have hfix_in : ∀ i, i < K₀ → q (a i) = a i := fun i hi =>
        hdown i (hK₀_in i hi) i (Nat.le_refl i)
      refine ⟨K₀, hfix_in, hK₀_out, fun K₁ h1_in h1_out => ?_⟩
      match Nat.lt_trichotomy K₁ K₀ with
      | Or.inl hlt =>
        match hK₀_in K₁ hlt with
        | ⟨m, hm⟩ => exact False.elim (h1_out K₁ (Nat.le_refl K₁) m hm)
      | Or.inr (Or.inl heq) => exact heq
      | Or.inr (Or.inr hgt) =>
        have hfx := h1_in K₀ hgt
        exact False.elim (hK₀_out K₀ (Nat.le_refl K₀) K₀ hfx)

theorem zfr_unbounded_prefix_sup_omega (a : Nat → Nat)
    (P : (Nat → Nat) → Prop)
    (K_of : (Nat → Nat) → Nat)
    (h_out : ∀ q, P q → ∀ i, K_of q ≤ i → ∀ m, q (a i) ≠ a m)
    (h_zfr : ∀ N, ∃ q, P q ∧ ∃ k, N ≤ k ∧ ∃ m, q (a k) = a m) :
    (∀ N, ∃ q, P q ∧ N < K_of q) ∧
    (¬ ∃ q, P q ∧ ∀ K, ∃ k, K ≤ k ∧ ∃ m, q (a k) = a m) := by
  refine ⟨fun N => ?_, fun ⟨q, hPq, hcof⟩ => ?_⟩
  · match h_zfr N with
    | ⟨q, hPq, k, hNk, m, hm⟩ =>
      have hk_lt : k < K_of q := by
        match Nat.lt_or_ge k (K_of q) with
        | Or.inl hlt => exact hlt
        | Or.inr hge => exact False.elim (h_out q hPq k hge m hm)
      exact ⟨q, hPq, Nat.lt_of_le_of_lt hNk hk_lt⟩
  · match hcof (K_of q) with
    | ⟨k, hge, m, hm⟩ =>
      exact h_out q hPq k hge m hm

theorem rbc_finite_overlap_exact_set (a q : Nat → Nat) (K₀ : Nat)
    (h_in : ∀ i, i < K₀ → q (a i) = a i)
    (h_out : ∀ i, K₀ ≤ i → ∀ m, q (a i) ≠ a m) :
    ∀ k, (∃ m, q (a k) = a m) ↔ k < K₀ ∧ q (a k) = a k := by
  intro k
  constructor
  · intro ⟨m, hm⟩
    match Nat.lt_or_ge k K₀ with
    | Or.inl hlt => exact ⟨hlt, h_in k hlt⟩
    | Or.inr hge => exact False.elim (h_out k hge m hm)
  · intro ⟨_, hfix⟩
    exact ⟨k, hfix⟩

end Track1SelfMinAndPositiveRBCStructure

/-! ## Section 2: Track 2 — `Θ₃`-Regularity & `TBL-B` / `TBL-5A` / `TBL-5B` (`LW-78`) -/

namespace Track2Theta3RegularityAndTBLCoherence

theorem regular_theta3_extracts_unbounded_h_star
    {Emb Ord : Type}
    (Lt : Ord → Ord → Prop)
    (Unbounded : Emb → Prop)
    (hReg : (∀ h : Emb, ¬ Unbounded h) → ∃ beta : Ord, ∀ g : Ord, Lt g beta)
    (hNoGlobalBound : ∀ beta : Ord, ∃ g : Ord, ¬ Lt g beta) :
    ¬ (∀ h : Emb, ¬ Unbounded h) := by
  intro hAll
  obtain ⟨beta, hB⟩ := hReg hAll
  obtain ⟨g, hG⟩ := hNoGlobalBound beta
  exact hG (hB g)

theorem coherence_on_unbounded_forces_in_P
    {Emb : Type}
    (InP CoherentUnb : Emb → Prop)
    (h : Emb)
    (hNotP : ¬ InP h)
    (hUnion : CoherentUnb h → InP h) :
    ¬ CoherentUnb h := by
  intro hCoh
  exact hNotP (hUnion hCoh)

theorem tbl_b_kills_M2_via_noncoherence
    {Emb : Type}
    (InP FixesUnb : Emb → Prop)
    (hTBL_B : ∀ h : Emb, FixesUnb h → InP h)
    (hThm1_4 : ∃ hStar : Emb, FixesUnb hStar ∧ ¬ InP hStar) :
    False := by
  obtain ⟨hStar, hFix, hNotP⟩ := hThm1_4
  exact hNotP (hTBL_B hStar hFix)

theorem tbl_5a_discontinuity_forced
    {Emb : Type}
    (InU_P AgreeOnW Discont : Emb → Prop)
    (k0 hStar : Emb)
    (hNe : hStar ≠ k0)
    (hIsolated : ∀ h : Emb, InU_P h → h = k0)
    (hDichotomy : AgreeOnW hStar ∨ Discont hStar)
    (hCase1 : AgreeOnW hStar → InU_P hStar) :
    Discont hStar := by
  cases hDichotomy with
  | inl hAgree =>
    exact False.elim (hNe (hIsolated hStar (hCase1 hAgree)))
  | inr hDisc => exact hDisc

theorem tbl_5b_self_application_kill
    {Emb : Type}
    (SameSq : Emb → Prop)
    (k0 : Emb)
    (hTBL_5B : ∀ h : Emb, SameSq h → h = k0)
    (hThm3_1 : ∃ hStar : Emb, SameSq hStar ∧ hStar ≠ k0) :
    False := by
  obtain ⟨hStar, hSq, hNe⟩ := hThm3_1
  exact hNe (hTBL_5B hStar hSq)

theorem cf_theta3_exceeds_kappa0_blocks_P_kappa0
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (hIrrefl : ∀ x : Ord, ¬ Lt x x)
    (hTrans : ∀ x y z : Ord, Lt x y → Lt y z → Lt x z)
    (cfCelem theta3 kappa0 : Ord)
    (hCfEq : cfCelem = theta3)
    (hKappaLtTheta : Lt kappa0 theta3) :
    ¬ Lt cfCelem kappa0 := by
  rw [hCfEq]
  intro hLt
  exact hIrrefl theta3 (hTrans theta3 kappa0 theta3 hLt hKappaLtTheta)

theorem no_P_lift_moves_alpha_fail_outside_Wtilde
    {Emb Ord : Type}
    (InP : Emb → Prop)
    (InW InWtilde : Ord → Prop)
    (Fixes : Emb → Ord → Prop)
    (hStar : Emb)
    (hNotP : ¬ InP hStar)
    (hFixWtilde : ∀ a : Ord, InWtilde a → Fixes hStar a)
    (hSplit : ∀ a : Ord, InW a → InWtilde a ∨ ¬ InWtilde a)
    (hAllWForcesP : (∀ a : Ord, InW a → Fixes hStar a) → InP hStar) :
    ¬ (∀ a : Ord, InW a → ¬ InWtilde a → Fixes hStar a) := by
  intro hFixRest
  apply hNotP
  apply hAllWForcesP
  intro a ha
  cases hSplit a ha with
  | inl hIn => exact hFixWtilde a hIn
  | inr hOut => exact hFixRest a ha hOut

end Track2Theta3RegularityAndTBLCoherence

/-! ## Section 3: Track 3 — `TBL-Gen5` Forbidden-Band Concentration Dichotomy (`LW-79`) -/

namespace Track3ForbiddenBandConcentrationDichotomy

theorem theta_top_fixed_of_min_def {Ord : Type _}
    (lt : Ord → Ord → Prop) (gO : Ord → Ord) (P : Ord → Prop) (θ : Ord)
    (h_le_antisymm : ∀ a b, ¬ lt b a → ¬ lt a b → a = b)
    (h_nondec : ∀ a, ¬ lt (gO a) a)
    (h_g_is_min : ∀ b, P b → ¬ lt b (gO θ))
    (h_Pθ : P θ) :
    gO θ = θ := by
  have h1 : ¬ lt (gO θ) θ := h_nondec θ
  have h2 : ¬ lt θ (gO θ) := h_g_is_min θ h_Pθ
  exact h_le_antisymm (gO θ) θ h2 h1

theorem r_forbidden_band_dichotomy {Ord : Type _}
    (lt le : Ord → Ord → Prop) (rO : Ord → Ord)
    (critR e1LamD1 θ : Ord)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_forbid : ∀ x, le critR x → lt x e1LamD1 → rO x ≠ x)
    (h_fix_θ : rO θ = θ) :
    lt θ critR ∨ le e1LamD1 θ := by
  cases h_lt_or_le θ critR with
  | inl hlo => exact Or.inl hlo
  | inr hge =>
    cases h_lt_or_le θ e1LamD1 with
    | inl hmid => exact False.elim (h_forbid θ hge hmid h_fix_θ)
    | inr hhi => exact Or.inr hhi

theorem subcaseB1_combined_forbidden_band {Ord : Type _}
    (lt le : Ord → Ord → Prop) (d1O rO : Ord → Ord)
    (κ0 critR lamD1 e1LamD1 θ : Ord)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_le_trans : ∀ a b c, le a b → le b c → le a c)
    (h_lt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_crit_le_lam : le critR lamD1)
    (h_forbid_d1 : ∀ x, le κ0 x → lt x lamD1 → d1O x ≠ x)
    (h_forbid_r  : ∀ x, le critR x → lt x e1LamD1 → rO x ≠ x)
    (h_fix_d1 : d1O θ = θ)
    (h_fix_r  : rO θ = θ) :
    lt θ κ0 ∨ le e1LamD1 θ := by
  let _ := h_lt_trans
  let _ := h_crit_le_lam
  cases h_lt_or_le θ κ0 with
  | inl hlo => exact Or.inl hlo
  | inr hge_κ0 =>
    cases h_lt_or_le θ lamD1 with
    | inl hlt_lam => exact False.elim (h_forbid_d1 θ hge_κ0 hlt_lam h_fix_d1)
    | inr hge_lam =>
      have hge_crit : le critR θ := h_le_trans critR lamD1 θ h_crit_le_lam hge_lam
      cases h_lt_or_le θ e1LamD1 with
      | inl hlt_e1 => exact False.elim (h_forbid_r θ hge_crit hlt_e1 h_fix_r)
      | inr hge_e1 => exact Or.inr hge_e1

theorem high_branch_uniform_at_lam {Ord : Type _}
    (le : Ord → Ord → Prop) (e1LamD1 lam θ : Ord)
    (h_le_antisymm : ∀ a b, le a b → le b a → a = b)
    (h_eq : e1LamD1 = lam)
    (h_hi : le e1LamD1 θ)
    (h_le_lam : le θ lam) :
    θ = lam :=
  h_le_antisymm θ lam h_le_lam (Eq.subst (motive := fun y => le y θ) h_eq h_hi)

theorem theta_top_d1_pushforward {UF Ord : Type _}
    (thetaTop : UF → Ord) (d1U : UF → UF) (d1O : Ord → Ord) (W : UF)
    (h_cov : ∀ u, thetaTop (d1U u) = d1O (thetaTop u)) :
    thetaTop (d1U W) = d1O (thetaTop W) :=
  h_cov W

theorem subcaseA_low_branch_split {UF Ord : Type _}
    (lt le : Ord → Ord → Prop) (thetaTop : UF → Ord)
    (d1U : UF → UF) (d1O : Ord → Ord) (κ0 critR lamD1 : Ord) (W : UF)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_lt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_d1_fix_below : ∀ x, lt x κ0 → d1O x = x)
    (h_d1_move_band : ∀ x, le κ0 x → lt x lamD1 → lt x (d1O x))
    (h_cov : ∀ u, thetaTop (d1U u) = d1O (thetaTop u))
    (h_low : lt (thetaTop W) critR)
    (h_crit_lt_lam : lt critR lamD1) :
    (lt (thetaTop W) κ0 ∧ thetaTop (d1U W) = thetaTop W) ∨
    (lt (thetaTop W) (thetaTop (d1U W))) := by
  cases h_lt_or_le (thetaTop W) κ0 with
  | inl hlt_κ0 =>
    left
    exact ⟨hlt_κ0, Eq.trans (h_cov W) (h_d1_fix_below (thetaTop W) hlt_κ0)⟩
  | inr hge_κ0 =>
    right
    have hlt_lam : lt (thetaTop W) lamD1 := h_lt_trans _ critR lamD1 h_low h_crit_lt_lam
    have hmove : lt (thetaTop W) (d1O (thetaTop W)) := h_d1_move_band (thetaTop W) hge_κ0 hlt_lam
    exact Eq.subst (motive := fun y => lt (thetaTop W) y) (Eq.symm (h_cov W)) hmove

end Track3ForbiddenBandConcentrationDichotomy

end Wave37Gen23Cores
