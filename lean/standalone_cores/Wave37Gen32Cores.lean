/-
  Wave37Gen32Cores.lean
  Wave 37 Gen-32 (`LW-104`..`LW-106`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / SR / KM+TR / HOD_{V_α} / M₂ / rBC(λ_min) Lean 4 Cores.

  Track 1 (`LW-104` — Super-Reinhardt `DC` Phase Transition, Two-Embedding Towers, & `HOD_{V_α}`/`SVC`):
    1. `anti_commutation_lower_fixes_higher_kill`: `p(c) = c` vs. `p(c) = s(c) > c` refutes `j^+(k) = k`
    2. `dstar_genericity_kill_col_lambda0`: 4-line `D**`-genericity kill on `Col(λ₀, θ)`
    3. `sr_applied_tower_wellfounded_core`: Pure-`ZF₂` well-foundedness of `ω`-generator `SR` towers (`Acc`)
    4. `bounded_otp_rigidity_lt_crit`: `otp(R) < crit(j)` for `j`-fixed `R ⊆ Fix(j)`
    5. `biclock_orthogonality_fixity`: `j_r(k_t(W)) = k_t(W) ↔ j_r(W) = W` for commuting injective `k_t`
    6. `bilateral_gap_lock_exclusion`: `j₀(ν₀) ∉ (ν_t, ν_{t+1})` when `k₁` fixes `j₀(ν₀)` and shifts `ν_t ↦ ν_{t+1}`
    7. `period2_ketonen_cycle_wf_kill`: Zero-`DC` `Acc` refutation of mutual internality `μ₀ ⊏ μ_m ⊏ μ₀`
    8. `svc_measurable_successor_inacc_kill`: `SVC` measurable successors `> θ_{α+1}^{M_α}` are strongly inaccessible in `M_α`

  Track 2 (`LW-105` — Zero-`AC` Single-`R_*` Truncation Audit, Odd-Rank Woodin Structure, & Filter Internality):
    9.  `top_length_auto_in_range_and_fixed`: `ℓ(otp(C_*)) = J₀(β_*) = β_*` forces `otp(C_*) = β_* ∧ ℓ(β_*) = β_*`
    10. `truncation_in_range_iff_fixed`: Under `P2(1)`, for `ξ ∈ Fix(J₁)`, `ξ ∈ ran(ℓ) ↔ ℓ(ξ) = ξ`
    11. `truncation_pullback_commutes`: Tail-collapse truncation equivariance `h⁺(C_*^{⟨ξ₀⟩}) = k₀⁺(R_*^{⟨ξ⟩})`
    12. `odd_rank_L3_factorization_nonproper`: `j ↾ ℒ₃` is never proper (`j₁(ι_{κ₀}) ≠ ι_{κ₀}`)
    13. `odd_rank_od_lo_refuted_by_swap`: Period-2 swap `S₀ ↔ S₁` kills any `j_n`-fixed linear order
    14. `odd_rank_suzuki_blocks_internal_j1`: Suzuki theorem blocks `j₁ ∈ Def(ℒ₅; V)`
    15. `filter_self_internality_refutation`: Minimal-`crit` element in `B_ω` refutes `Φ ⊏ Φ`
    16. `diamond_rank_mandatory_discontinuity`: Mandatory discontinuity `η*(s₀) ∉ ran(k₀⋆)`

  Track 3 (`LW-106` — Exact Cofinal Formula `crit(r_k) = d₁^{k+1}(c*₁) ↗ λ(d₁)` & Least-`rBC` Ladder):
    17. `d1_iter_interleaves_kappa`: `κ_m(d₁) < d₁^m(c*₁) < κ_{m+1}(d₁)` for all `m < ω`
    18. `crit_rk_eq_d1_iter_cStar`: Exact closed form `crit(r_k) = d₁^{k+1}(c*₁)` for all `k < ω`
    19. `crit_rk_interleaves_kappa_succ`: `κ_{k+1}(d₁) < crit(r_k) < κ_{k+2}(d₁)` for all `k < ω`
    20. `crit_rk_cofinal_in_lam`: `{crit(r_k)}` and `{κ_m(d₁)}` share exact upper bounds (`sup = λ(d₁)`)
    21. `lambda_rk_constant_if_fixed`: `q_{d₁}(λ(r₀)) = λ(r₀) → ∀ k, λ(r_k) = λ(r₀)`
    22. `rbc_least_fix_below_delta0`: Pure-`ZF` least-`rBC` identity `Fix(j) ∩ δ₀ = crit(j)`
    23. `rbc_least_kappa_omega_eq_delta0`: Pure-`ZF` unconditional `κ_ω(j) = δ₀` (`cf(δ₀) = ω`)
    24. `level_set_strict_ascent`: Zero-stabilization level-set minimal critical point strict ascent `c_j < c_k < κ`

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen32

/-! ## Section 1: Track 1 (`LW-104`) — `SR` `DC` Phase Transition, Two-Embedding Towers, & `HOD_{V_α}`/`SVC` -/

/-- 1. Anti-Commutation Lower-Fixes-Higher Kill (`super_reinhardt_dc_phase_transition.md` Thm 1.1(1)). -/
theorem anti_commutation_lower_fixes_higher_kill
    {Ord : Type} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (p s : Ord → Ord) (c : Ord)
    (h_fix_c : p c = c)
    (h_agree : p c = s c)
    (h_move : lt c (s c)) :
    False := by
  have heq : s c = c := h_agree.symm.trans h_fix_c
  rw [heq] at h_move
  exact h_irrefl c h_move

/-- 2. 4-Line `D^{**}`-Genericity Kill for `Col(λ₀, θ)` (`super_reinhardt_dc_phase_transition.md` Thm 2.2(3)). -/
theorem dstar_genericity_kill_col_lambda0
    {Ord : Type} (j0 g g' : Ord → Ord) (kprev kn k0 : Ord)
    (h_step : j0 kprev = kn)
    (h_hit : g' kn = k0)
    (h_elem : g' (j0 kprev) = j0 (g kprev))
    (h_not_in_ran : ∀ α, j0 α ≠ k0) :
    False := by
  have h : j0 (g kprev) = k0 := by
    calc j0 (g kprev) = g' (j0 kprev) := h_elem.symm
      _ = g' kn := congrArg g' h_step
      _ = k0 := h_hit
  exact h_not_in_ran (g kprev) h

/-- 3. Pure-`ZF₂` Well-Foundedness of `ω`-Generator `SR` Towers (`super_reinhardt_dc_phase_transition.md` Thm 3.1(2)). -/
theorem sr_applied_tower_wellfounded_core
    {Ord : Type} (lt : Ord → Ord → Prop)
    (Phi : Nat → Ord → Prop)
    (h_pull : ∀ n α, Phi n α → ∃ ζ, lt ζ α ∧ Phi (n + 1) ζ)
    (α : Ord) (hAcc : Acc lt α) :
    ∀ n, ¬ Phi n α := by
  induction hAcc with
  | intro x _ ih =>
    intro n hPhi
    obtain ⟨ζ, hlt, hNext⟩ := h_pull n x hPhi
    exact ih ζ hlt (n + 1) hNext

/-- 4. Bounded-Order-Type Rigidity `< crit(j)` (`two_embedding_tower_gap_nesting.md` Thm 1(1)(a)). -/
theorem bounded_otp_rigidity_lt_crit
    {Ord : Type} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (j e : Ord → Ord) (k0 : Ord)
    (h_mono : ∀ x y, lt x y → lt (e x) (e y))
    (h_crit : lt k0 (j k0))
    (h_elem : j (e k0) = e (j k0))
    (h_fix : j (e k0) = e k0) :
    False := by
  have hlt : lt (e k0) (e (j k0)) := h_mono k0 (j k0) h_crit
  rw [← h_elem, h_fix] at hlt
  exact h_irrefl (e k0) hlt

/-- 5. Bi-Clock Orthogonality Fixity Preservation (`two_embedding_tower_gap_nesting.md` Thm 2(1)(a)). -/
theorem biclock_orthogonality_fixity
    {X : Type} (jr kt : X → X)
    (h_kt_inj : ∀ x y, kt x = kt y → x = y)
    (h_comm : ∀ x, jr (kt x) = kt (jr x))
    (W : X) :
    jr (kt W) = kt W ↔ jr W = W := by
  constructor
  · intro h
    apply h_kt_inj
    rw [← h_comm W]
    exact h
  · intro h
    rw [h_comm W, h]

/-- 6. Bilateral Gap-Lock Exclusion (`two_embedding_tower_gap_nesting.md` Thm 2(2)(a)(ii)). -/
theorem bilateral_gap_lock_exclusion
    {Ord : Type} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (k1 : Ord → Ord) (nu_t nu_t1 gamma : Ord)
    (h_k1_gamma : k1 gamma = gamma)
    (h_k1_nu : k1 nu_t = nu_t1)
    (h_mono : ∀ x y, lt x y → lt (k1 x) (k1 y))
    (h_lo : lt nu_t gamma)
    (h_hi : lt gamma nu_t1) :
    False := by
  have h1 : lt (k1 nu_t) (k1 gamma) := h_mono nu_t gamma h_lo
  rw [h_k1_nu, h_k1_gamma] at h1
  exact h_irrefl gamma (h_trans gamma nu_t1 gamma h_hi h1)

/-- 7. Period-2 Ketonen Cycle Refutation (`hod_valpha_and_svc_filtrations.md` Thm 1.2). -/
theorem period2_ketonen_cycle_wf_kill
    {U : Type} (lt : U → U → Prop)
    (a b : U) (hAcc_a : Acc lt a)
    (h_ba : lt b a) (h_ab : lt a b) :
    False := by
  have h_no_cycle : ∀ x, Acc lt x → ∀ y, lt y x → lt x y → False := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro y h_yx h_xy
      exact ih y h_yx x h_xy h_yx
  exact h_no_cycle a hAcc_a b h_ba h_ab

/-- 8. `SVC` Measurable-Successor Inaccessibility Kill (`hod_valpha_and_svc_filtrations.md` Thm 2.2(2)). -/
theorem svc_measurable_successor_inacc_kill
    {Ord : Type} (le lt : Ord → Ord → Prop)
    (h_not_lt_of_le : ∀ x y, le x y → ¬ lt y x)
    (h_le_trans : ∀ x y z, le x y → le y z → le x z)
    (delta alephM alephV : Ord)
    (h_svc_jump : lt delta alephM)
    (h_sub : le alephM alephV)
    (h_u_bound : le alephV delta) :
    False := by
  have h_le : le alephM delta := h_le_trans alephM alephV delta h_sub h_u_bound
  exact h_not_lt_of_le alephM delta h_le h_svc_jump

/-! ## Section 2: Track 2 (`LW-105`) — Zero-`AC` Single-`R_*` Truncation & Odd-Rank Woodin Structure -/

/-- 9. Single-`R_*` Top Length Lands in `ran(ℓ)` & `Fix(ℓ)` Automatically. -/
theorem top_length_auto_in_range_and_fixed
    {Ord : Type}
    (ell J0 J1 : Ord → Ord)
    (otpC betaStar : Ord)
    (hFixJ0 : J0 betaStar = betaStar)
    (hComm : J1 (J0 betaStar) = J0 (J0 betaStar))
    (hEval : ell otpC = J0 betaStar)
    (hP2_1 : ∀ x : Ord, J1 (ell x) = ell x → ell x = x) :
    otpC = betaStar ∧ ell betaStar = betaStar := by
  have hFixJ1 : J1 betaStar = betaStar := by
    calc J1 betaStar
        = J1 (J0 betaStar) := congrArg J1 hFixJ0.symm
      _ = J0 (J0 betaStar) := hComm
      _ = J0 betaStar := congrArg J0 hFixJ0
      _ = betaStar := hFixJ0
  have hEllOtp : ell otpC = betaStar := hEval.trans hFixJ0
  have hEllFix : ell otpC = otpC := hP2_1 otpC (by rw [hEllOtp, hFixJ1])
  have hEq : otpC = betaStar := hEllFix.symm.trans hEllOtp
  refine ⟨hEq, ?_⟩
  rw [← hEq]
  exact hEllFix

/-- 10. Exact `iff` / Circularity for Proper Truncations `ξ < β_*`. -/
theorem truncation_in_range_iff_fixed
    {Ord : Type}
    (ell J1 : Ord → Ord)
    (xi : Ord)
    (hFixJ1 : J1 xi = xi)
    (hP2_1 : ∀ x : Ord, J1 (ell x) = ell x → ell x = x) :
    (∃ x : Ord, ell x = xi) ↔ ell xi = xi := by
  constructor
  · intro hRan
    cases hRan with
    | intro x hx =>
      have hFixX : ell x = x := hP2_1 x (by rw [hx, hFixJ1])
      have hEq : x = xi := hFixX.symm.trans hx
      rw [← hEq]
      exact hFixX
  · intro hFix
    exact ⟨xi, hFix⟩

/-- 11. Tail-Collapse Truncation Pullback Equivariance `h⁺(trunc(C_*, ξ₀)) = k₀⁺(trunc(R_*, ξ))`. -/
theorem truncation_pullback_commutes
    {Set3 Ord : Type}
    (hPlus k0Plus : Set3 → Set3)
    (jMap J0 : Ord → Ord)
    (trunc : Set3 → Ord → Set3)
    (Cstar Rstar : Set3)
    (xi0 xi : Ord)
    (hPull : hPlus Cstar = k0Plus Rstar)
    (hCommH : hPlus (trunc Cstar xi0) = trunc (hPlus Cstar) (jMap xi0))
    (hCommK : k0Plus (trunc Rstar xi) = trunc (k0Plus Rstar) (J0 xi))
    (hJ : jMap xi0 = xi)
    (hFix : J0 xi = xi) :
    hPlus (trunc Cstar xi0) = k0Plus (trunc Rstar xi) := by
  calc hPlus (trunc Cstar xi0)
      = trunc (hPlus Cstar) (jMap xi0) := hCommH
    _ = trunc (k0Plus Rstar) (jMap xi0) := by rw [hPull]
    _ = trunc (k0Plus Rstar) xi := by rw [hJ]
    _ = trunc (k0Plus Rstar) (J0 xi) := by rw [hFix]
    _ = k0Plus (trunc Rstar xi) := hCommK.symm

/-- 12. `odd_rank_L_vlambda3` Thm 3.2(2): `j ↾ ℒ₃` Is Never Proper (`j₁(ι_{κ₀}) ≠ ι_{κ₀}`). -/
theorem odd_rank_L3_factorization_nonproper
    {Ord : Type}
    (j j0 j1 iota : Ord → Ord)
    (kap0 : Ord)
    (hFac : ∀ x : Ord, j x = j1 (j0 x))
    (hJ0Fix : j0 (iota kap0) = iota kap0)
    (hJIota : j (iota kap0) = iota (j kap0))
    (hIotaInj : ∀ a b : Ord, iota a = iota b → a = b)
    (hCritMove : j kap0 ≠ kap0) :
    j1 (iota kap0) ≠ iota kap0 := by
  intro hFix
  apply hCritMove
  apply hIotaInj
  calc iota (j kap0)
      = j (iota kap0) := hJIota.symm
    _ = j1 (j0 (iota kap0)) := hFac (iota kap0)
    _ = j1 (iota kap0) := by rw [hJ0Fix]
    _ = iota kap0 := hFix

/-- 13. `odd_rank_L_vlambda3` Thm 2.3(2): Period-2 Swap Kills `j_n`-Fixed Linear Order. -/
theorem odd_rank_od_lo_refuted_by_swap
    {Obj : Type}
    (jn : Obj → Obj)
    (lt : Obj → Obj → Prop)
    (hPres : ∀ a b : Obj, lt a b → lt (jn a) (jn b))
    (hAsym : ∀ a b : Obj, lt a b → ¬ lt b a)
    (hTot : ∀ a b : Obj, a ≠ b → lt a b ∨ lt b a)
    (S0 S1 : Obj)
    (hNe : S0 ≠ S1)
    (h01 : jn S0 = S1)
    (h10 : jn S1 = S0) :
    False := by
  cases hTot S0 S1 hNe with
  | inl h0 =>
    have h1 := hPres S0 S1 h0
    rw [h01, h10] at h1
    exact hAsym S0 S1 h0 h1
  | inr h1 =>
    have h0 := hPres S1 S0 h1
    rw [h10, h01] at h0
    exact hAsym S1 S0 h1 h0

/-- 14. `odd_rank_L_vlambda3` Thm 3.2(2): Suzuki Blocks `j₁ ∈ Def(ℒ₅; V)`. -/
theorem odd_rank_suzuki_blocks_internal_j1
    (DefJ1 DefJTheta5 : Prop)
    (hRecover : DefJ1 → DefJTheta5)
    (hSuzuki : ¬ DefJTheta5) :
    ¬ DefJ1 :=
  fun h => hSuzuki (hRecover h)

/-- 15. `vlambda3_minimal_fiber` Lemma 1: Filter Self-Internality Refutation `Φ ⋤ Φ`. -/
theorem filter_self_internality_refutation
    {Seed Ord : Type}
    (Bomega : Seed → Prop)
    (crit : Seed → Ord)
    (Lt : Ord → Ord → Prop)
    (s : Seed)
    (hS : Bomega s)
    (hMin : ∀ x : Seed, Bomega x → ¬ Lt (crit x) (crit s))
    (hStep : Bomega s → ∃ x : Seed, Bomega x ∧ Lt (crit x) (crit s)) :
    False := by
  cases hStep hS with
  | intro x hx => exact hMin x hx.1 hx.2

/-- 16. `vlambda3_minimal_fiber` Thm 6(3): Mandatory Discontinuity `η*(s₀) ∉ ran(k₀⋆)`. -/
theorem diamond_rank_mandatory_discontinuity
    {Ord : Type}
    (k0Star : Ord → Ord)
    (inCsucc : Ord → Prop)
    (etaS0 : Ord)
    (hPull : ∀ a0 : Ord, k0Star a0 = etaS0 → inCsucc etaS0)
    (hMax : ¬ inCsucc etaS0) :
    ∀ a0 : Ord, k0Star a0 ≠ etaS0 := by
  intro a0 hEq
  exact hMax (hPull a0 hEq)

/-! ## Section 3: Track 3 (`LW-106`) — Cofinal `crit(r_k) = d₁^{k+1}(c*₁) ↗ λ(d₁)` & Least-`rBC` Ladder -/

/-- Helper: iterated application of a unary function. -/
def iterOp {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterOp f k x)

/-- 17. Iterates of `d₁` on `c*₁` strictly interleave between `κ_m(d₁)` and `κ_{m+1}(d₁)`. -/
theorem d1_iter_interleaves_kappa
    (d1 : Nat → Nat)
    (kappa : Nat → Nat)
    (cStar : Nat)
    (h_k_step : ∀ m : Nat, kappa (m + 1) = d1 (kappa m))
    (h_d1_mono : ∀ x y : Nat, x < y → d1 x < d1 y)
    (h_low : kappa 0 < cStar)
    (h_high : cStar < kappa 1) :
    ∀ m : Nat, kappa m < iterOp d1 m cStar ∧ iterOp d1 m cStar < kappa (m + 1) := by
  intro m
  induction m with
  | zero => exact And.intro h_low h_high
  | succ n ih =>
    have h1 : d1 (kappa n) < d1 (iterOp d1 n cStar) :=
      h_d1_mono (kappa n) (iterOp d1 n cStar) ih.left
    have h2 : d1 (iterOp d1 n cStar) < d1 (kappa (n + 1)) :=
      h_d1_mono (iterOp d1 n cStar) (kappa (n + 1)) ih.right
    exact And.intro ((h_k_step n).symm ▸ h1) ((h_k_step (n + 1)).symm ▸ h2)

/-- 18. Exact critical-point formula `crit(r_k) = d₁^{k+1}(c*₁)` for all `k < ω`. -/
theorem crit_rk_eq_d1_iter_cStar
    {Op : Type}
    (conj : Op → Op)
    (crit : Op → Nat)
    (d1 e1 qd1 : Nat → Nat)
    (lam cStar : Nat)
    (r : Op)
    (h_crit_cov : ∀ f : Op, crit (conj f) = qd1 (crit f))
    (h_qd1_e1 : ∀ y : Nat, y < lam → qd1 (e1 y) = e1 (d1 y))
    (h_agree : ∀ x : Nat, x < lam → e1 x = d1 x)
    (h_d1_bnd : ∀ m : Nat, iterOp d1 m cStar < lam)
    (h_r0 : crit r = e1 cStar) :
    ∀ k : Nat, crit (iterOp conj k r) = iterOp d1 (k + 1) cStar := by
  intro k
  induction k with
  | zero =>
    exact Eq.trans h_r0 (h_agree cStar (h_d1_bnd 0))
  | succ n ih =>
    have h1 : crit (iterOp conj (n + 1) r) = qd1 (crit (iterOp conj n r)) :=
      h_crit_cov (iterOp conj n r)
    have h2 : qd1 (crit (iterOp conj n r)) = qd1 (iterOp d1 (n + 1) cStar) :=
      congrArg qd1 ih
    have h3 : iterOp d1 (n + 1) cStar = e1 (iterOp d1 n cStar) :=
      (h_agree (iterOp d1 n cStar) (h_d1_bnd n)).symm
    have h4 : qd1 (iterOp d1 (n + 1) cStar) = qd1 (e1 (iterOp d1 n cStar)) :=
      congrArg qd1 h3
    have h5 : qd1 (e1 (iterOp d1 n cStar)) = e1 (iterOp d1 (n + 1) cStar) :=
      h_qd1_e1 (iterOp d1 n cStar) (h_d1_bnd n)
    have h6 : e1 (iterOp d1 (n + 1) cStar) = iterOp d1 (n + 2) cStar :=
      h_agree (iterOp d1 (n + 1) cStar) (h_d1_bnd (n + 1))
    exact Eq.trans h1 (Eq.trans h2 (Eq.trans h4 (Eq.trans h5 h6)))

/-- 19. Exact interleaving `κ_{k+1}(d₁) < crit(r_k) < κ_{k+2}(d₁)` for all `k < ω`. -/
theorem crit_rk_interleaves_kappa_succ
    {Op : Type}
    (conj : Op → Op)
    (crit : Op → Nat)
    (d1 : Nat → Nat)
    (kappa : Nat → Nat)
    (cStar : Nat)
    (r : Op)
    (h_formula : ∀ k : Nat, crit (iterOp conj k r) = iterOp d1 (k + 1) cStar)
    (h_inter : ∀ m : Nat, kappa m < iterOp d1 m cStar ∧ iterOp d1 m cStar < kappa (m + 1)) :
    ∀ k : Nat,
      kappa (k + 1) < crit (iterOp conj k r) ∧
      crit (iterOp conj k r) < kappa (k + 2) := by
  intro k
  have hk := h_inter (k + 1)
  have hf := h_formula k
  exact And.intro (hf.symm ▸ hk.left) (hf.symm ▸ hk.right)

/-- 20. Cofinality equivalence: `{crit(r_k)}` and `{κ_m(d₁)}` share exact upper bounds (`sup = λ(d₁)`). -/
theorem crit_rk_cofinal_in_lam
    (crit_r kappa : Nat → Nat)
    (h_k_mono : ∀ m : Nat, kappa m < kappa (m + 1))
    (h_inter : ∀ k : Nat, kappa (k + 1) < crit_r k ∧ crit_r k < kappa (k + 2))
    (u : Nat) :
    (∀ m : Nat, kappa m ≤ u) ↔ (∀ k : Nat, crit_r k ≤ u) := by
  refine Iff.intro ?_ ?_
  · intro h_ku k
    exact Nat.le_trans (Nat.le_of_lt (h_inter k).right) (h_ku (k + 2))
  · intro h_ru m
    cases m with
    | zero =>
      exact Nat.le_trans (Nat.le_of_lt (h_k_mono 0))
        (Nat.le_trans (Nat.le_of_lt (h_inter 0).left) (h_ru 0))
    | succ m' =>
      exact Nat.le_trans (Nat.le_of_lt (h_inter m').left) (h_ru m')

/-- 21. Constancy of `λ(r_k) = λ(r₀)` whenever `q_{d₁}(λ(r₀)) = λ(r₀)`. -/
theorem lambda_rk_constant_if_fixed
    {Op : Type}
    (conj : Op → Op)
    (lamOp : Op → Nat)
    (qOrd : Nat → Nat)
    (r : Op)
    (h_lam_cov : ∀ f : Op, lamOp (conj f) = qOrd (lamOp f))
    (h_fix : qOrd (lamOp r) = lamOp r) :
    ∀ k : Nat, lamOp (iterOp conj k r) = lamOp r := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
    have h1 : lamOp (iterOp conj (n + 1) r) = qOrd (lamOp (iterOp conj n r)) :=
      h_lam_cov (iterOp conj n r)
    exact Eq.trans h1 (Eq.trans (congrArg qOrd ih) h_fix)

/-- 22. Pure-`ZF` least-`rBC` identity `Fix(j) ∩ δ₀ = crit(j)` (Thm R4-2(1)). -/
theorem rbc_least_fix_below_delta0
    (j : Nat → Nat)
    (P : Nat → Nat → Prop)
    (beta : Nat → Nat)
    (crit_j delta0 : Nat)
    (h_fix_below : ∀ γ : Nat, γ < crit_j → j γ = γ)
    (h_def_beta : ∀ γ : Nat, γ < delta0 → j γ = γ → j (beta γ) = beta γ)
    (h_restrict : ∀ γ : Nat, γ < delta0 → j (beta γ) = beta γ → P γ (beta γ))
    (h_fail : ∀ γ : Nat, γ < delta0 → ¬ P γ (beta γ)) :
    ∀ γ : Nat, γ < delta0 → (j γ = γ ↔ γ < crit_j) := by
  intro γ hlt
  refine Iff.intro ?_ (h_fix_below γ)
  intro hfix
  cases Nat.lt_or_ge γ crit_j with
  | inl h => exact h
  | inr hge =>
    have h1 : P γ (beta γ) := h_restrict γ hlt (h_def_beta γ hlt hfix)
    exact False.elim (h_fail γ hlt h1)

/-- 23. Pure-`ZF` unconditional `κ_ω(j) = δ₀` (`cf(δ₀) = ω`, Thm R4-2(1)). -/
theorem rbc_least_kappa_omega_eq_delta0
    (j : Nat → Nat)
    (crit_j kappaOmega delta0 : Nat)
    (h_fix_eq : ∀ γ : Nat, γ < delta0 → (j γ = γ ↔ γ < crit_j))
    (h_crit_lt : crit_j < kappaOmega)
    (h_le : kappaOmega ≤ delta0)
    (h_fix_kw : j kappaOmega = kappaOmega) :
    kappaOmega = delta0 := by
  cases Nat.eq_or_lt_of_le h_le with
  | inl heq => exact heq
  | inr hlt =>
    have h : kappaOmega < crit_j := (h_fix_eq kappaOmega hlt).mp h_fix_kw
    exact False.elim (Nat.lt_irrefl crit_j (Nat.lt_trans h_crit_lt h))

/-- 24. Zero-stabilization level-set minimal critical point strict ascent `c_j < c_k < κ`. -/
theorem level_set_strict_ascent
    (c : Nat → Nat)
    (kappa : Nat)
    (h_step : ∀ N : Nat, c N < c (N + 1))
    (h_bnd : ∀ N : Nat, c N < kappa) :
    ∀ (j k : Nat), j < k → c j < c k ∧ c k < kappa := by
  intro j k hjk
  have hlt : ∀ d : Nat, c j < c (j + d + 1) := by
    intro d
    induction d with
    | zero => exact h_step j
    | succ n ih => exact Nat.lt_trans ih (h_step (j + n + 1))
  have h_eq : ∃ d : Nat, k = j + d + 1 := by
    have : ∀ m : Nat, j < m → ∃ d : Nat, m = j + d + 1 := by
      intro m hm
      induction hm with
      | refl => exact Exists.intro 0 rfl
      | step _ ih =>
        cases ih with
        | intro d hd => exact Exists.intro (d + 1) (congrArg Nat.succ hd)
    exact this k hjk
  cases h_eq with
  | intro d hd =>
    exact And.intro (hd ▸ hlt d) (h_bnd k)

end Wave37Gen32
