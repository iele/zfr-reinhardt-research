/-
  Wave37Gen31Cores.lean
  Wave 37 Gen-31 (`LW-101`..`LW-103`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / KM+TR / HOD[j] / M₂ / rBC(λ_min) Lean 4 Cores.

  Track 1 (`LW-101` — `KM + TR` Second-Order Cliff, Set Exhaustion, & `HOD[j]` Inner-Model Shadows):
    1. `tr_strict_drop_sigma11`: Downward `Σ¹₁`-elementarity + strict drop refutes `KM + TR_{Σ¹₁}`
    2. `k_class_lt_crit`: `e(K_a) = K_a ∧ K_a ≤ θ ∧ θ < e(θ) → K_a < θ`
    3. `global_disagreement_cutoff_kill`: Chain `e'(c) = d(c) = r(d(c)) = r(e'(c)) = e'(t(c))` kills `e'(c) < e'(t(c))`
    4. `empty_intersection_hef_escape`: Universal `γ(s) ∉ HEF` locks `E ∩ HEF = ∅`
    5. `sr_excludes_truncated_F_ge_theta`: Monotonicity + `e(α) = α` excludes `θ ∈ SR(F_{<α})` for `α ≥ θ`
    6. `jr_not_in_ef_at_mu`: `j_t(j_r(κ_t)) = κ_{t+2} ≠ κ_{t+1} = j_r(κ_t)` proves `j_r ↾ V_μ ∉ EF(j)`
    7. `small_forcing_omega_jonsson_k_img_not_in_M`: `ω`-Jónsson extraction kills `k[μ] ∈ M`
    8. `no_fix_j_set_in_H1`: Reduces `A ⊆ Fix(j)` (`A ∈ H₁`) with `j(otp(A)) = otp(A)` to `j[γ] ∈ H₁`

  Track 2 (`LW-102` — Paired `(G_S, B)` Rank-`λ+3` Pullback Up to `< θ_{λ+2}` & Stone-Density Pruning):
    9.  `paired_GS_B_fiber_pullback`: `h(B) = k₀(B)` + `h⁺(C_S*) = k₀⁺(G_S)` pulls back `k₀⁺(R_ξ)` WITHOUT `h(u) = k₀(u)`
    10. `paired_GS_B_rep_independent`: Pulled-back slice `(C_S*)_u` depends only on `|u|_B = ξ`, not representative `u`
    11. `no_B_in_V2_reaches_theta2`: Definition of `θ_{λ+2}` blocks `otp(B) = θ_{λ+2}` for every `B ∈ V_{λ+2}`
    12. `min_crit_ascent_excludes_fixed_crit`: Strict min-crit ascent `β_ξ < crit(k)` (`ξ* ≤ λ`)
    13. `self_exclusion_witness_ne_k`: Self-exclusion `k ∉ J'_k(P)` forces witness `k' ≠ k`
    14. `W_proper_growth_from_self_exclusion`: `k ∈ P = S(W)` and `k ∉ J'_k(P)` force `J'_k(W) ≠ W`
    15. `otp_W_not_lt_theta2`: Unbounded sharp budgets `< θ_{λ+2}` force `¬(otp(W) < θ_{λ+2})`
    16. `alpha_D_diag_dichotomy`: Exact dichotomy `γ < κ ↔ D_diag ∉ μ_k` (given `γ ≤ κ`)

  Track 3 (`LW-103` — `q_{d₁}`-Conjugate Stabilizer Tower `r_k ∈ Stab(W)`, `+m`-Shift Tower, & Closed Hulls):
    17. `r_conj_tower_fixes_W`: `r(W) = W ∧ q_{d₁}(W) = W` puts every `r_k := q_{d₁}^k(r)` inside `Stab(W)`
    18. `r_conj_tower_crit_strict_mono`: Strictly increasing critical points `crit(r_k) < crit(r_{k+1}) < λ(q_{d₁})`
    19. `r_conj_tower_pairwise_distinct`: Pairwise distinct stabilizer operators `r_j ≠ r_k` (`j < k`)
    20. `subcaseB1_qd1_split`: Honest Subcase B1 split into `r_k ∈ Stab(W)` tower vs. `q_{d₁}(W) ≠ W ∧ n_{q_{d₁}}(q_{d₁}(W)) ≥ 1`
    21. `qshift_m_fixed_implies_nd1_le_m`: `+m`-shift operator fixity `q^{(m)}(W) = W` pins `n_{d₁}(W) ≤ m`
    22. `moving_d1_chain_breaks_qshift_m`: Moving `d₁`-chains break `q^{(m)}`-fixity for all `k ≥ m + 1`
    23. `closed_hull_sandwich_interaction`: `W ∈ X_abs(Γ₁)` forces all three clocks zero and `θ_top(W) < κ₀(d₁)`
    24. `lw01_free_action_in_stab`: `LW-01` free action proves `d₁(r_k) ≠ r_k` across the entire `r_k` tower

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen31

/-! ## Section 1: Track 1 (`LW-101`) — `KM + TR` Cliff, Set Exhaustion, & `HOD[j]` Shadows -/

/-- 1. Strict-Drop Lemma (`km_tr_cliff_and_countable_ord_bcp.md` Thm B1(1)). -/
theorem tr_strict_drop_sigma11
    {Ord : Type} (lt : Ord → Ord → Prop)
    (e : Ord → Ord) (Theta : Ord → Prop)
    (kappa : Ord)
    (hTheta_e : Theta (e kappa))
    (hDown : Theta (e kappa) → Theta kappa)
    (hStrictDrop : ∀ α, Theta α → ∃ β, lt β α ∧ Theta β)
    (hMin : ∀ β, Theta β → ¬ lt β kappa) :
    False := by
  have hK : Theta kappa := hDown hTheta_e
  obtain ⟨β, hlt, hB⟩ := hStrictDrop kappa hK
  exact hMin β hB hlt

/-- 2. `K`-Class Fixed-Point Cutoff (`km_tr_cliff_and_countable_ord_bcp.md` §1 & Thm A3). -/
theorem k_class_lt_crit
    {Ord : Type} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (e : Ord → Ord) (Ka theta : Ord)
    (hFix : e Ka = Ka)
    (hLe : lt Ka theta ∨ Ka = theta)
    (hCrit : lt theta (e theta)) :
    lt Ka theta := by
  cases hLe with
  | inl hlt => exact hlt
  | inr heq =>
    subst heq
    rw [hFix] at hCrit
    exact False.elim (h_irrefl Ka hCrit)

/-- 3. Global Disagreement Cutoff (`km_tr_cliff_and_countable_ord_bcp.md` Thm A1(1)). -/
theorem global_disagreement_cutoff_kill
    {Ord : Type} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (d e' r t : Ord → Ord) (c : Ord)
    (h1 : d c = r (d c))
    (h2 : d c = e' c)
    (h3 : r (e' c) = e' (t c))
    (h4 : lt (e' c) (e' (t c))) :
    False := by
  have heq : e' c = e' (t c) := by
    calc e' c = d c := h2.symm
      _ = r (d c) := h1
      _ = r (e' c) := congrArg r h2
      _ = e' (t c) := h3
  rw [heq] at h4
  exact h_irrefl (e' (t c)) h4

/-- 4. Empty-Intersection Lock via `HEF` Escape (`km_tr_cliff_and_countable_ord_bcp.md` Thm A2). -/
theorem empty_intersection_hef_escape
    {S G : Type} (E : S → Prop) (HEF : G → Prop) (gamma : S → G)
    (hEscape : ∀ s, E s → ¬ HEF (gamma s)) :
    ¬ ∃ s, E s ∧ HEF (gamma s) := by
  intro ⟨s, hE, hH⟩
  exact hEscape s hE hH

/-- 5. `SR` Exclusion of Truncated `F_{<α}` (`km_tr_set_exhaustion_and_stage0_fixity.md` Thm T2-3(1)(b)). -/
theorem sr_excludes_truncated_F_ge_theta
    {Ord : Type} (le lt : Ord → Ord → Prop)
    (h_not_lt_of_le : ∀ x y, le x y → ¬ lt y x)
    (e : Ord → Ord) (theta alpha : Ord)
    (h_le : le theta alpha)
    (h_mono : ∀ x y, le x y → le (e x) (e y))
    (h_fix_alpha : e alpha = alpha)
    (h_jump : lt alpha (e theta)) :
    False := by
  have h1 : le (e theta) (e alpha) := h_mono theta alpha h_le
  rw [h_fix_alpha] at h1
  exact h_not_lt_of_le (e theta) alpha h1 h_jump

/-- 6. Non-Membership of `j_r ↾ V_μ` in `EF(j)` (`km_tr_set_exhaustion_and_stage0_fixity.md` Thm T2-5(2)(b)). -/
theorem jr_not_in_ef_at_mu
    {Ord : Type} (kappa : Nat → Ord)
    (h_inj : ∀ m n, kappa m = kappa n → m = n)
    (jr jt : Ord → Ord) (t : Nat)
    (h_jr : jr (kappa t) = kappa (t + 1))
    (h_jt : jt (jr (kappa t)) = kappa (t + 2))
    (h_fix : jt (jr (kappa t)) = jr (kappa t)) :
    False := by
  have heq : kappa (t + 2) = kappa (t + 1) := by
    calc kappa (t + 2) = jt (jr (kappa t)) := h_jt.symm
      _ = jr (kappa t) := h_fix
      _ = kappa (t + 1) := h_jr
  have hnat : t + 2 = t + 1 := h_inj (t + 2) (t + 1) heq
  have hsucc_ne : ∀ n : Nat, n + 1 = n → False := by
    intro n
    induction n with
    | zero => intro h; exact Nat.noConfusion h
    | succ k ih => intro h; exact ih (Nat.succ.inj h)
  exact hsucc_ne (t + 1) hnat

/-- 7. `ω`-Jónsson Extraction Kills `k[μ] ∈ M` (`hod_j_and_zfc_inner_model_shadow.md` Prop 3(1)). -/
theorem small_forcing_omega_jonsson_k_img_not_in_M
    {Seq Ord : Type} (k_ord : Ord → Ord) (k_seq : Seq → Seq)
    (f : Seq → Ord) (kf : Seq → Ord) (t : Seq) (kappa0 : Ord)
    (h_elem : kf (k_seq t) = k_ord (f t))
    (h_hit : kf (k_seq t) = kappa0)
    (h_not_in_ran : ∀ α, k_ord α ≠ kappa0) :
    False := by
  have : k_ord (f t) = kappa0 := by
    calc k_ord (f t) = kf (k_seq t) := h_elem.symm
      _ = kappa0 := h_hit
  exact h_not_in_ran (f t) this

/-- 8. No `Fix(j)`-Set of Fixed Order-Type in `H₁` (`hod_j_and_zfc_inner_model_shadow.md` Prop 3(2)). -/
theorem no_fix_j_set_in_H1
    {Ord : Type} (j : Ord → Ord) (piA jpiA : Ord → Ord)
    (Gamma : Ord → Prop) (A : Ord → Prop)
    (h_jpiA_inj : ∀ x y, jpiA x = jpiA y → x = y)
    (h_elem : ∀ ξ, Gamma ξ → jpiA (j ξ) = j (piA ξ))
    (h_fixA : ∀ ξ, Gamma ξ → j (piA ξ) = piA ξ)
    (h_surjA : ∀ a, A a → ∃ ξ, Gamma ξ ∧ piA ξ = a)
    (h_memA : ∀ ξ, Gamma ξ → A (piA ξ))
    (ζ : Ord) :
    A (jpiA ζ) ↔ ∃ ξ, Gamma ξ ∧ j ξ = ζ := by
  constructor
  · intro hA
    obtain ⟨ξ, hG, hEq⟩ := h_surjA (jpiA ζ) hA
    refine ⟨ξ, hG, ?_⟩
    apply h_jpiA_inj
    calc jpiA (j ξ) = j (piA ξ) := h_elem ξ hG
      _ = piA ξ := h_fixA ξ hG
      _ = jpiA ζ := hEq
  · intro ⟨ξ, hG, hEq⟩
    subst hEq
    rw [h_elem ξ hG, h_fixA ξ hG]
    exact h_memA ξ hG

/-! ## Section 2: Track 2 (`LW-102`) — Paired `(G_S, B)` Pullback & Stone-Density Pruning -/

/-- 9. Paired `(G_S, B)` Rank-Fiber Pullback Without `h(u) = k₀(u)`. -/
theorem paired_GS_B_fiber_pullback
    {Elem Ord Set3 : Type}
    (hElem : Elem → Elem)
    (hOrd J0 : Ord → Ord)
    (hPlus k0Plus : Set3 → Set3)
    (rkB rkKB : Elem → Ord)
    (slice : Set3 → Elem → Set3)
    (CS GS Rxi : Set3)
    (u : Elem) (xi : Ord)
    (hRkU : rkB u = xi)
    (hRkComm : ∀ v : Elem, rkKB (hElem v) = hOrd (rkB v))
    (hOrdAgree : hOrd xi = J0 xi)
    (hFixXi : J0 xi = xi)
    (hPull : hPlus CS = k0Plus GS)
    (hSliceComm : ∀ X : Set3, ∀ v : Elem, hPlus (slice X v) = slice (hPlus X) (hElem v))
    (hFiberConst : ∀ w : Elem, rkKB w = xi → slice (k0Plus GS) w = k0Plus Rxi) :
    hPlus (slice CS u) = k0Plus Rxi := by
  have hRkHU : rkKB (hElem u) = xi := by
    calc rkKB (hElem u)
        = hOrd (rkB u) := hRkComm u
      _ = hOrd xi := by rw [hRkU]
      _ = J0 xi := hOrdAgree
      _ = xi := hFixXi
  calc hPlus (slice CS u)
      = slice (hPlus CS) (hElem u) := hSliceComm CS u
    _ = slice (k0Plus GS) (hElem u) := by rw [hPull]
    _ = k0Plus Rxi := hFiberConst (hElem u) hRkHU

/-- 10. Representative Independence of `(C_S*)_{ξ, B}`. -/
theorem paired_GS_B_rep_independent
    {Elem Set3 : Type}
    (hPlus : Set3 → Set3)
    (hInj : ∀ x y : Set3, hPlus x = hPlus y → x = y)
    (sliceCS : Elem → Set3)
    (target : Set3)
    (u1 u2 : Elem)
    (h1 : hPlus (sliceCS u1) = target)
    (h2 : hPlus (sliceCS u2) = target) :
    sliceCS u1 = sliceCS u2 :=
  hInj (sliceCS u1) (sliceCS u2) (h1.trans h2.symm)

/-- 11. Definition of `θ_{λ+2}` Blocks `otp(B) = θ_{λ+2}` for Every `B ∈ V_{λ+2}`. -/
theorem no_B_in_V2_reaches_theta2
    {Set2 Ord : Type}
    (Lt : Ord → Ord → Prop)
    (hIrrefl : ∀ a : Ord, ¬ Lt a a)
    (otp : Set2 → Ord)
    (theta2 : Ord)
    (hAllLt : ∀ B : Set2, Lt (otp B) theta2) :
    ∀ B : Set2, otp B ≠ theta2 := by
  intro B hEq
  have h := hAllLt B
  rw [hEq] at h
  exact hIrrefl theta2 h

/-- 12. `M2_theta3_stone_density_pruning` Thm 2(1): Strict Min-Crit Ascent `β_ξ < crit(k)`. -/
theorem min_crit_ascent_excludes_fixed_crit
    {Ord : Type}
    (Le Lt : Ord → Ord → Prop)
    (hDich : ∀ a b : Ord, Le a b ∨ Lt b a)
    (critK betaXi kBetaXi : Ord)
    (hGeImg : Le kBetaXi critK)
    (hMove : Le critK betaXi → Lt betaXi kBetaXi)
    (hNoCycle : ∀ a b c : Ord, Lt a b → Le b c → Le c a → False) :
    Lt betaXi critK := by
  cases hDich critK betaXi with
  | inl hLe => exact False.elim (hNoCycle betaXi kBetaXi critK (hMove hLe) hGeImg hLe)
  | inr hLt => exact hLt

/-- 13. `M2_theta3_stone_density_pruning` Thm 3(3): Self-Exclusion Forces Witness `k' ≠ k`. -/
theorem self_exclusion_witness_ne_k
    {Emb : Type}
    (JkP_s0 : Emb → Prop)
    (k : Emb)
    (hSelfExcl : ¬ JkP_s0 k)
    (hWitness : ∃ k' : Emb, JkP_s0 k') :
    ∃ k' : Emb, JkP_s0 k' ∧ k' ≠ k := by
  cases hWitness with
  | intro k' hk' =>
    refine ⟨k', hk', ?_⟩
    intro hEq
    exact hSelfExcl (by rw [← hEq]; exact hk')

/-- 14. `M2_theta3_stone_density_pruning` Thm 4(2): Self-Exclusion Forces Proper Growth `J'_k(W) ≠ W`. -/
theorem W_proper_growth_from_self_exclusion
    {Emb SetW : Type}
    (S : SetW → Emb → Prop)
    (P JkP : Emb → Prop)
    (W JkW : SetW)
    (k : Emb)
    (hP : ∀ h : Emb, P h ↔ S W h)
    (hJkP : ∀ h : Emb, JkP h ↔ S JkW h)
    (hInP : P k)
    (hNotInJkP : ¬ JkP k) :
    JkW ≠ W := by
  intro hEq
  apply hNotInJkP
  apply (hJkP k).mpr
  rw [hEq]
  exact (hP k).mp hInP

/-- 15. `M2_second_order_cliff` Thm 1(3): Unbounded Sharp Budgets Force `¬(otp(W) < θ_{λ+2})`. -/
theorem otp_W_not_lt_theta2
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (hIrrefl : ∀ a : Ord, ¬ Lt a a)
    (otpW theta2 : Ord)
    (hUnb : ∀ a : Ord, Lt a theta2 → Lt a otpW) :
    ¬ Lt otpW theta2 := by
  intro hLt
  exact hIrrefl otpW (hUnb otpW hLt)

/-- 16. `M2_second_order_cliff` Thm 3(1): Exact `γ < κ ↔ D_diag ∉ μ_k` Dichotomy. -/
theorem alpha_D_diag_dichotomy
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (DdiagInMu : Prop)
    (gam kap : Ord)
    (hLeOrEq : Lt gam kap ∨ gam = kap)
    (hNotLtEq : Lt gam kap → gam ≠ kap)
    (hDiagIff : DdiagInMu ↔ gam = kap) :
    Lt gam kap ↔ ¬ DdiagInMu := by
  constructor
  · intro hLt hIn
    exact hNotLtEq hLt (hDiagIff.mp hIn)
  · intro hNotIn
    cases hLeOrEq with
    | inl hLt => exact hLt
    | inr hEq => exact False.elim (hNotIn (hDiagIff.mpr hEq))

/-! ## Section 3: Track 3 (`LW-103`) — `q_{d₁}`-Conjugate Stabilizer Tower & Closed-Hull Ketonen -/

/-- Helper: strict transitivity on `Nat`. -/
theorem nat_lt_trans : ∀ {a b c : Nat}, a < b → b < c → a < c :=
  fun h1 h2 => Nat.lt_trans h1 h2

/-- Helper: `a < b → a ≠ b` without `propext`. -/
theorem nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => by
    subst heq
    exact Nat.lt_irrefl a h

/-- Helper: `a ≤ b → b < c → a < c`. -/
theorem nat_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Nat.lt_of_le_of_lt h1 h2

/-- Helper: `a < b → b ≤ c → a < c`. -/
theorem nat_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Nat.lt_of_lt_of_le h1 h2

/-- Helper: iterated application of a unary function. -/
def iterOp {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterOp f k x)

/-- 17. Iterated `q_{d₁}`-conjugate tower `r_k := q_{d₁}^k(r)` lies inside `Stab(W)`. -/
theorem r_conj_tower_fixes_W
    {Op Obj : Type}
    (applyOp : Op → Obj → Obj)
    (q : Obj → Obj)
    (conj : Op → Op)
    (h_cov : ∀ (f : Op) (u : Obj), applyOp (conj f) (q u) = q (applyOp f u))
    (r : Op) (W : Obj)
    (hr : applyOp r W = W)
    (hq : q W = W) :
    ∀ k : Nat, applyOp (iterOp conj k r) W = W := by
  intro k
  induction k with
  | zero => exact hr
  | succ n ih =>
    have h1 : applyOp (conj (iterOp conj n r)) (q W) = q (applyOp (iterOp conj n r) W) :=
      h_cov (iterOp conj n r) W
    have h2 : applyOp (conj (iterOp conj n r)) W = q W :=
      Eq.trans (Eq.symm (congrArg (applyOp (conj (iterOp conj n r))) hq))
        (Eq.trans h1 (congrArg q ih))
    exact Eq.trans h2 hq

/-- 18. Strictly increasing critical points `crit(r_k) < crit(r_{k+1}) < λ(q_{d₁})`. -/
theorem r_conj_tower_crit_strict_mono
    {Op : Type}
    (conj : Op → Op)
    (crit : Op → Nat)
    (qOrd : Nat → Nat)
    (lam : Nat)
    (h_crit_cov : ∀ f : Op, crit (conj f) = qOrd (crit f))
    (h_q_inc : ∀ x : Nat, x < lam → x < qOrd x)
    (h_q_bnd : ∀ x : Nat, x < lam → qOrd x < lam)
    (r : Op)
    (h0 : crit r < lam) :
    ∀ k : Nat,
      crit (iterOp conj k r) < lam ∧
      crit (iterOp conj k r) < crit (iterOp conj (k + 1) r) := by
  have h_bnd : ∀ k : Nat, crit (iterOp conj k r) < lam := by
    intro k
    induction k with
    | zero => exact h0
    | succ n ih =>
      have heq : crit (iterOp conj (n + 1) r) = qOrd (crit (iterOp conj n r)) :=
        h_crit_cov (iterOp conj n r)
      exact heq ▸ h_q_bnd (crit (iterOp conj n r)) ih
  intro k
  refine And.intro (h_bnd k) ?_
  have heq : crit (iterOp conj (k + 1) r) = qOrd (crit (iterOp conj k r)) :=
    h_crit_cov (iterOp conj k r)
  exact heq ▸ h_q_inc (crit (iterOp conj k r)) (h_bnd k)

/-- 19. Pairwise distinct stabilizer operators `r_j ≠ r_k` (`j < k`). -/
theorem r_conj_tower_pairwise_distinct
    {Op : Type}
    (conj : Op → Op)
    (crit : Op → Nat)
    (r : Op)
    (h_step : ∀ k : Nat, crit (iterOp conj k r) < crit (iterOp conj (k + 1) r)) :
    ∀ (j k : Nat), j < k →
      crit (iterOp conj j r) < crit (iterOp conj k r) ∧
      iterOp conj j r ≠ iterOp conj k r := by
  intro j k hjk
  have hlt : ∀ d : Nat, crit (iterOp conj j r) < crit (iterOp conj (j + d + 1) r) := by
    intro d
    induction d with
    | zero => exact h_step j
    | succ n ih =>
      exact nat_lt_trans ih (h_step (j + n + 1))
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
    have hcrit : crit (iterOp conj j r) < crit (iterOp conj k r) :=
      hd ▸ hlt d
    exact And.intro hcrit (fun heq => nat_ne_of_lt hcrit (congrArg crit heq))

/-- 20. Honest Subcase B1 split under `q_{d₁}`: `r_k ∈ Stab(W)` tower vs. `q_{d₁}(W) ≠ W`. -/
theorem subcaseB1_qd1_split
    {Op Obj : Type}
    (applyOp : Op → Obj → Obj)
    (n_d1 n_q : Obj → Nat)
    (conj : Op → Op)
    (qOp r : Op) (W : Obj)
    (h_fix_zero : ∀ u : Obj, n_d1 u = 0 → n_q u = 0)
    (h_nd1_zero : n_d1 W = 0)
    (h_moved_clock : applyOp qOp W ≠ W → 1 ≤ n_q (applyOp qOp W))
    (h_cov : ∀ (f : Op) (u : Obj), applyOp (conj f) (applyOp qOp u) = applyOp qOp (applyOp f u))
    (hr : applyOp r W = W)
    (h_dec : applyOp qOp W = W ∨ applyOp qOp W ≠ W) :
    n_q W = 0 ∧
      ((∀ k : Nat, applyOp (iterOp conj k r) W = W) ∨
       (applyOp qOp W ≠ W ∧ 1 ≤ n_q (applyOp qOp W))) := by
  refine And.intro (h_fix_zero W h_nd1_zero) ?_
  cases h_dec with
  | inl hq =>
    exact Or.inl (r_conj_tower_fixes_W applyOp (applyOp qOp) conj h_cov r W hr hq)
  | inr hne =>
    exact Or.inr (And.intro hne (h_moved_clock hne))

/-- 21. Generalized `+m`-shift clock law: `q^{(m)}(W) = W → n_{d₁}(W) ≤ m`. -/
theorem qshift_m_fixed_implies_nd1_le_m
    {Obj : Type}
    (n_d1 n_qm : Obj → Nat)
    (qm : Obj → Obj)
    (m : Nat)
    (h_shift : ∀ u : Obj, n_qm u = n_d1 u - m)
    (h_clock : ∀ u : Obj, qm u = u → n_qm u = 0)
    (W : Obj)
    (hfix : qm W = W) :
    n_d1 W ≤ m := by
  have hz : n_d1 W - m = 0 := Eq.trans (Eq.symm (h_shift W)) (h_clock W hfix)
  exact Nat.le_of_sub_eq_zero hz

/-- 22. Moving `d₁`-chains break `q^{(m)}`-fixity for every `k ≥ m + 1`. -/
theorem moving_d1_chain_breaks_qshift_m
    {Obj : Type}
    (d1 qm : Obj → Obj)
    (n_d1 n_qm : Obj → Nat)
    (n0 m : Nat) (W : Obj)
    (h_shift : ∀ u : Obj, n_qm u = n_d1 u - m)
    (h_clock : ∀ u : Obj, qm u = u → n_qm u = 0)
    (h_chain : ∀ k : Nat, n_d1 (iterOp d1 k W) = n0 + k) :
    ∀ k : Nat, m + 1 ≤ k →
      1 ≤ n_qm (iterOp d1 k W) ∧ qm (iterOp d1 k W) ≠ iterOp d1 k W := by
  intro k hk
  have h1 : m + 1 ≤ n0 + k :=
    Nat.le_trans hk (Nat.le_add_left k n0)
  have h2 : m + 1 ≤ n_d1 (iterOp d1 k W) :=
    (h_chain k).symm ▸ h1
  have h_sub_pos : ∀ {x y : Nat}, y + 1 ≤ x → 1 ≤ x - y := by
    intro x y
    induction y generalizing x with
    | zero =>
      intro h
      exact h
    | succ y' ih =>
      intro h
      cases x with
      | zero => exact False.elim (Nat.not_succ_le_zero _ h)
      | succ x' =>
        have h' : y' + 1 ≤ x' := Nat.le_of_succ_le_succ h
        exact (Nat.succ_sub_succ x' y').symm ▸ ih h'
  have hpos : 1 ≤ n_d1 (iterOp d1 k W) - m := h_sub_pos h2
  have hqm_pos : 1 ≤ n_qm (iterOp d1 k W) :=
    (h_shift (iterOp d1 k W)).symm ▸ hpos
  have hne : qm (iterOp d1 k W) ≠ iterOp d1 k W := by
    intro hfix
    have hz : n_qm (iterOp d1 k W) = 0 := h_clock (iterOp d1 k W) hfix
    have h10 : 1 ≤ 0 := hz ▸ hqm_pos
    exact Nat.not_succ_le_zero 0 h10
  exact And.intro hqm_pos hne

/-- 23. Closed-hull sandwich interaction (`W ∈ X_abs(Γ₁)` forces all three clocks zero and `θ_top < κ₀`). -/
theorem closed_hull_sandwich_interaction
    {Obj : Type}
    (d1 r q : Obj → Obj)
    (n_d1 n_r n_q : Obj → Nat)
    (thetaTop : Obj → Nat)
    (kappa0 : Nat)
    (W : Obj)
    (hd1 : d1 W = W) (hr : r W = W) (hq : q W = W)
    (h_cd1 : ∀ u : Obj, d1 u = u → n_d1 u = 0)
    (h_cr : ∀ u : Obj, r u = u → n_r u = 0)
    (h_cq : ∀ u : Obj, q u = u → n_q u = 0)
    (h_low : ∀ u : Obj, d1 u = u → thetaTop u < kappa0) :
    n_d1 W = 0 ∧ n_r W = 0 ∧ n_q W = 0 ∧ thetaTop W < kappa0 :=
  And.intro (h_cd1 W hd1)
    (And.intro (h_cr W hr)
      (And.intro (h_cq W hq)
        (h_low W hd1)))

/-- 24. `LW-01` free action inside `Stab(W)`: `d₁(r_k) ≠ r_k` for every `k < ω`. -/
theorem lw01_free_action_in_stab
    {Op : Type}
    (actOnOp : Op → Op → Op)
    (conj : Op → Op)
    (crit lam : Op → Nat)
    (d1 r : Op)
    (h_crit_le_lam : ∀ f : Op, crit f ≤ lam f)
    (h_lw01 : ∀ (j f : Op), actOnOp j f = f → lam f < crit j)
    (h_d1_lt_r : crit d1 < crit r)
    (h_mono : ∀ k : Nat, crit r ≤ crit (iterOp conj k r)) :
    ∀ k : Nat, actOnOp d1 (iterOp conj k r) ≠ iterOp conj k r := by
  intro k hfix
  have h1 : lam (iterOp conj k r) < crit d1 :=
    h_lw01 d1 (iterOp conj k r) hfix
  have h2 : crit (iterOp conj k r) < crit d1 :=
    nat_lt_of_le_of_lt (h_crit_le_lam (iterOp conj k r)) h1
  have h3 : crit d1 < crit (iterOp conj k r) :=
    nat_lt_of_lt_of_le h_d1_lt_r (h_mono k)
  exact Nat.lt_irrefl (crit (iterOp conj k r)) (nat_lt_trans h2 h3)

end Wave37Gen31
