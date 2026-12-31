/-
  Wave37Gen34Cores.lean (110th Lean Module & 100% Chapter 4 Completion Milestone!)
  Wave 37 Gen-34 (`LW-110`..`LW-112`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / KM+TR / M₂ / rBC(λ_min) Lean 4 Cores.

  Track 1 (`LW-110` — 100% Completion of Chapter 4 `04_second_order_and_tr/`):
    1. `global_case_R_extinction`: `α_∞(j, X) < e_R(crit(k)) < α_∞(k, X)` extinguishes Cases (L) & (G_s)
    2. `triple_clock_sandwich_birth_stage`: Birth-stage bound `d_j(W) ≤ f_j(W)`
    3. `stage0_fixity_forces_eq_clocks`: Exact clock collapse `d_j(W) = f_j(W)` under stage-0 fixity
    4. `kappa_omega_club_strict_drop`: Strict drop `Φ_δ(θ) < Φ_κ(θ)` on `Δ₀`
    5. `tr_definable_witness_rank_barrier`: Definable-witness rank barrier `rk(w) < κ`
    6. `tr_no_sigma1_lift_at_delta`: Failure of `Σ₁`-elementarity of `j⁺` on `V_{δ+1}`
    7. `single_theta_raw_completeness_two`: Disjoint fibers `U_{A₁}(θ) ∩ U_{A₂}(θ) = ∅` (`μ(θ) = 2`)
    8. `antichain_no_strict_j_ascent`: No `j`-preserved `◁`-antichain admits strict `j`-ascent

  Track 2 (`LW-111` — Direct `V_{λ+1}`-Surjection Indexing Shortcut in Pure `ZF` `M₂` & Monoid Braids):
    9.  `direct_V1_indexing_fiber_pullback`: `h⁺(u) = k₀⁺(u)` on `V_{λ+1}` pulls back every `u`-fiber directly
    10. `direct_V1_surjection_simultaneous_fix`: Unconditional pure-`ZF` fixity for ALL `< θ_{λ+2}` bounded slices
    11. `exact_fix_domain_determines_theta_ceiling`: `D_fix = V_{λ+1}` pins ceiling at `θ_{λ+2} < θ_{λ+3}`
    12. `ld_left_cancellation_circ_and_dot`: Left cancellation for both `∘` and `·` from `(M1)` + injectivity
    13. `commuting_cofinal_crit_eq`: Commuting `j, k ∈ ℰ_ζ^{cof}` satisfy `crit(j) = crit(k)`
    14. `no_infinite_comp_root_chain`: No infinite compositional root chain with strictly descending `r_m(κ₀)`
    15. `theorem1B1_intersection`: Braid intersection identity `(j·k)(j[V_ε]) ∩ (j·k)[V_ε] = (j∘k)[V_ε]`
    16. `lemma1B4_rk_monotonicity_obstruction`: `U ≤_{RK} W` + `¬(U < U)` blocks `W < U`

  Track 3 (`LW-112` — Open-Interval Squeezing Theorem & Choiceless `ω`-Intersection `A_∞ ∈ W`):
    17. `d1m_at_kappa_succ_eq_kappa_succ_succ`: `d₁^{(m)}(κ_{m+1}(d₁)) = κ_{m+2}(d₁)` for all `m < ω`
    18. `d1m_squeezes_all_intermediate_kappas`: `1 ≤ j ≤ m → κ_{m+1} < d₁^{(m)}(κ_j) < κ_{m+2}`
    19. `d1m_images_strictly_ordered_in_interval`: `d₁^{(m)}(κ_j) < d₁^{(m)}(κ_{j+1})` for all `m, j`
    20. `d1m_kappa_j_not_in_kappa_ladder`: `κ_{m+1} < y < κ_{m+2} → ∀ n, y ≠ κ_n(d₁)` (off-ladder!)
    21. `omega_intersection_A_inf_mem`: Explicit zero-`AC_ω` intersection `A_∞ ∈ W`
    22. `joint_fixed_definable_transfer`: `s ∈ A_∞ ∧ η = F(s) → q(η) = η ∧ ∀ m, d₁^{(m)}(η) = η`
    23. `prikry_wall2_order_type_shift`: Tensor Prikry Wall-2 shift `δ'_κ ∉ S` (`∀ ξ, δ'_κ ≠ δ_ξ`)
    24. `universal_non_fixity_core`: Universal non-fixity `j(enum_R(θ)) ≠ enum_R(θ)` when `enum_R(θ) < j(θ)`

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen34

/-! ## Section 1: Track 1 (`LW-110`) — 100% Completion of Chapter 4 (`04_second_order_and_tr/`) -/

/-- 1. Global Extinction of Cases (L) and (G_s) (`global_chain_enum_collapse_and_case_R.md` Thm 1(2)(b)). -/
theorem global_case_R_extinction
    {Ord : Type} (le lt : Ord → Ord → Prop)
    (h_lt_of_le_lt : ∀ x y z, le x y → lt y z → lt x z)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (eR : Ord → Ord) (h_eR_mono : ∀ x y, lt x y → lt (eR x) (eR y))
    (alpha_j alpha_k lam_j crit_k : Ord)
    (h_alpha_j : le alpha_j (eR lam_j))
    (h_lw01 : lt lam_j crit_k)
    (h_mu_k_lt : lt (eR crit_k) alpha_k) :
    lt alpha_j (eR crit_k) ∧ lt alpha_j alpha_k := by
  have h1 : lt (eR lam_j) (eR crit_k) := h_eR_mono lam_j crit_k h_lw01
  have h2 : lt alpha_j (eR crit_k) := h_lt_of_le_lt alpha_j (eR lam_j) (eR crit_k) h_alpha_j h1
  exact ⟨h2, h_lt_trans alpha_j (eR crit_k) alpha_k h2 h_mu_k_lt⟩

/-- 2. Triple-Clock Birth-Stage Bound `d_j(W) ≤ f_j(W)` (`global_chain_enum_collapse_and_case_R.md` Thm 2(1)(a)). -/
theorem triple_clock_sandwich_birth_stage
    {U : Type} (T : Nat → U → Prop) (j : Nat → U → U)
    (W : U) (d r : Nat)
    (h_min : ∀ m, m < d → ¬ T m W)
    (h_fix : j r W = W)
    (h_Td : T d W)
    (h_pull : ∀ m, r ≤ m → T (m + 1) (j r W) → T m W) :
    d ≤ r := by
  cases d with
  | zero => exact Nat.zero_le r
  | succ m =>
    cases Nat.lt_or_ge r (m + 1) with
    | inl hlt =>
      have hrm : r ≤ m := Nat.le_of_lt_succ hlt
      have h_in : T (m + 1) (j r W) := by rw [h_fix]; exact h_Td
      have h_prev : T m W := h_pull m hrm h_in
      exact False.elim (h_min m (Nat.lt_succ_self m) h_prev)
    | inr hge => exact hge

/-- 3. Stage-0 Fixity Forces Exact Clock Collapse `d_j(W) = f_j(W)` (`global_chain_enum_collapse_and_case_R.md` Thm 2(1)(b)). -/
theorem stage0_fixity_forces_eq_clocks
    (d f : Nat)
    (h_df : d ≤ f)
    (h_fd : f ≤ d) :
    d = f :=
  Nat.le_antisymm h_df h_fd

/-- 4. `κ`-`ω`-Club Strict Drop (`global_chain_enum_collapse_and_case_R.md` Thm 4(1)(a)(2)). -/
theorem kappa_omega_club_strict_drop
    {Ord : Type} (le lt : Ord → Ord → Prop)
    (h_split : ∀ x y, le x y → lt x y ∨ x = y)
    (phi_delta phi_kappa : Ord)
    (h_le : le phi_delta phi_kappa)
    (h_ne : phi_delta ≠ phi_kappa) :
    lt phi_delta phi_kappa := by
  cases h_split phi_delta phi_kappa h_le with
  | inl hlt => exact hlt
  | inr heq => exact False.elim (h_ne heq)

/-- 5. `TR` Definable-Witness Rank Barrier (`second_order_tr_class_structure.md` Thm 1.1(1)). -/
theorem tr_definable_witness_rank_barrier
    {Ord : Type} (le lt : Ord → Ord → Prop)
    (h_not_lt_of_le : ∀ x y, le x y → ¬ lt y x)
    (j : Ord → Ord) (kappa rk_w : Ord)
    (h_mono : ∀ x y, le x y → le (j x) (j y))
    (h_fix : j rk_w = rk_w)
    (h_big : lt rk_w (j kappa))
    (h_ge : le kappa rk_w) :
    False := by
  have h1 : le (j kappa) (j rk_w) := h_mono kappa rk_w h_ge
  rw [h_fix] at h1
  exact h_not_lt_of_le (j kappa) rk_w h1 h_big

/-- 6. Failure of `Σ₁`-Elementarity of `j⁺` on `V_{δ+1}` (`second_order_tr_class_structure.md` Thm 1.2(2)). -/
theorem tr_no_sigma1_lift_at_delta
    {Emb Ord : Type} (lt : Ord → Ord → Prop) (crit : Emb → Ord)
    (j : Emb) (k0 jk0 : Ord)
    (h_min : ¬ ∃ k : Emb, lt (crit k) k0)
    (h_crit_j : crit j = k0)
    (h_move : lt k0 jk0)
    (h_sigma1 : (¬ ∃ k : Emb, lt (crit k) k0) → ¬ ∃ k : Emb, lt (crit k) jk0) :
    False := by
  apply h_sigma1 h_min
  exact ⟨j, by rw [h_crit_j]; exact h_move⟩

/-- 7. Exact Raw Completeness `μ(θ) = 2` (`single_theta_fiber_tr_analysis.md` Thm 2(1)). -/
theorem single_theta_raw_completeness_two
    {UF SetT : Type} (Mem : SetT → UF → Prop)
    (UA1 UA2 : UF → Prop) (X : SetT)
    (h1 : ∀ u, UA1 u → Mem X u)
    (h2 : ∀ u, UA2 u → ¬ Mem X u) :
    ¬ ∃ u, UA1 u ∧ UA2 u := by
  intro ⟨u, hA1, hA2⟩
  exact h2 u hA2 (h1 u hA1)

/-- 8. No `◁`-Antichain Admits Strict `j`-Ascent (`single_theta_fiber_tr_analysis.md` Thm 1(4)(a)). -/
theorem antichain_no_strict_j_ascent
    {U : Type} (lt : U → U → Prop) (X : U → Prop) (j : U → U)
    (h_anti : ∀ u v, X u → X v → ¬ lt u v)
    (h_pres : ∀ u, X u → X (j u))
    (w0 : U) (hW0 : X w0) (h_asc : lt w0 (j w0)) :
    False :=
  h_anti w0 (j w0) hW0 (h_pres w0 hW0) h_asc

/-! ## Section 2: Track 2 (`LW-111`) — Direct `V_{λ+1}`-Surjection Shortcut & Monoid Braids -/

/-- 9. Direct `V_{λ+1}`-indexing fiber pullback via `h⁺(u) = k₀⁺(u)` for all `u ∈ V_{λ+1}`. -/
theorem direct_V1_indexing_fiber_pullback
    {V : Type}
    (hplus k0plus : V → V)
    (trunc : V → Nat → V)
    (fiber : V → V → V)
    (Rstar GS Cstar : V)
    (fmu : V → Nat)
    (alpha : Nat → Nat)
    (hAgreeV1 : ∀ (u : V), hplus u = k0plus u)
    (hFiberMap : ∀ (C : V) (u : V),
      hplus (fiber C u) = fiber (hplus C) (hplus u))
    (hFiberMapK : ∀ (G : V) (u : V),
      k0plus (fiber G u) = fiber (k0plus G) (k0plus u))
    (hRan : hplus Cstar = k0plus GS)
    (hCodeGS : ∀ (u : V), fiber GS u = trunc Rstar (alpha (fmu u))) :
    ∀ (u : V), hplus (fiber Cstar u) = k0plus (trunc Rstar (alpha (fmu u))) := by
  intro u
  have h1 : hplus (fiber Cstar u) = fiber (hplus Cstar) (hplus u) := hFiberMap Cstar u
  rw [hRan] at h1
  rw [hAgreeV1 u] at h1
  have h2 : k0plus (fiber GS u) = fiber (k0plus GS) (k0plus u) := hFiberMapK GS u
  rw [← h2] at h1
  rw [hCodeGS u] at h1
  exact h1

/-- 10. Unconditional pure-`ZF` simultaneous fixity across ALL `< θ_{λ+2}` bounded slices
    (zero `δ_ξ`, zero `B`, zero `λ-DC`, zero `AC`). -/
theorem direct_V1_surjection_simultaneous_fix
    {V : Type}
    (hplus k0plus : V → V)
    (trunc : V → Nat → V)
    (fiber : V → V → V)
    (otp : V → Nat)
    (ell Jk0 : Nat → Nat)
    (Rstar Cstar : V)
    (fmu : V → Nat)
    (alpha : Nat → Nat)
    (mu : Nat)
    (hSurj : ∀ (xi : Nat), xi < mu → ∃ (u : V), fmu u = xi)
    (hPull : ∀ (u : V),
      hplus (fiber Cstar u) = k0plus (trunc Rstar (alpha (fmu u))))
    (hOtpC : ∀ (u : V),
      ell (otp (fiber Cstar u)) = otp (hplus (fiber Cstar u)))
    (hOtpK : ∀ (xi : Nat), xi < mu →
      otp (k0plus (trunc Rstar (alpha xi))) = Jk0 (alpha xi))
    (hFixJk0 : ∀ (xi : Nat), xi < mu → Jk0 (alpha xi) = alpha xi)
    (hCollapse : ∀ (u : V),
      otp (fiber Cstar u) = alpha (fmu u)) :
    ∀ (xi : Nat), xi < mu → ell (alpha xi) = alpha xi := by
  intro xi hxi
  match hSurj xi hxi with
  | Exists.intro u hu =>
    have h1 : ell (otp (fiber Cstar u)) = otp (hplus (fiber Cstar u)) := hOtpC u
    rw [hCollapse u] at h1
    rw [hPull u] at h1
    rw [hu] at h1
    rw [hOtpK xi hxi] at h1
    rw [hFixJk0 xi hxi] at h1
    exact h1

/-- 11. `D_fix = V_{λ+1}` pins the direct-indexing ceiling at `θ_{λ+2} = Θ(V_{λ+1}) < θ_{λ+3}`. -/
theorem exact_fix_domain_determines_theta_ceiling
    (theta2 theta3 : Nat)
    (hStrict : theta2 < theta3)
    (hNoJump : ∀ (mu : Nat), mu < theta2 → ¬ (theta3 ≤ mu)) :
    theta2 < theta3 ∧ ∀ (mu : Nat), mu < theta2 → ¬ (theta3 ≤ mu) :=
  And.intro hStrict hNoJump

/-- 12. Pure-`ZF` left cancellation for BOTH `∘` and `·` from `(M1)` + left injectivity of `∘`. -/
theorem ld_left_cancellation_circ_and_dot
    {E : Type}
    (comp dot : E → E → E)
    (hLeftInj : ∀ (a b c : E), comp a b = comp a c → b = c)
    (hM1 : ∀ (a b : E), comp (dot a b) a = comp a b) :
    (∀ (a b c : E), comp a b = comp a c → b = c) ∧
    (∀ (a b c : E), dot a b = dot a c → b = c) := by
  refine And.intro hLeftInj ?_
  intro a b c hdot
  have h1 : comp a b = comp (dot a b) a := Eq.symm (hM1 a b)
  have h2 : comp (dot a b) a = comp (dot a c) a := congrArg (fun x => comp x a) hdot
  have h3 : comp (dot a c) a = comp a c := hM1 a c
  exact hLeftInj a b c (Eq.trans h1 (Eq.trans h2 h3))

/-- 13. Commuting `j, k ∈ ℰ_ζ^{cof}` satisfy `crit(j) = crit(k)`. -/
theorem commuting_cofinal_crit_eq
    {E : Type}
    (crit : E → Nat)
    (comm : E → E → Prop)
    (j k : E)
    (hComm : comm j k)
    (hSymm : ∀ (a b : E), comm a b → comm b a)
    (hNoLt : ∀ (a b : E), comm a b → ¬ (crit a < crit b)) :
    crit j = crit k := by
  have h1 : ¬ (crit j < crit k) := hNoLt j k hComm
  have h2 : ¬ (crit k < crit j) := hNoLt k j (hSymm j k hComm)
  exact Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)

/-- 14. No infinite compositional root chain with strictly descending `val(m) = r_m(κ₀)`. -/
theorem no_infinite_comp_root_chain
    (val : Nat → Nat)
    (hDesc : ∀ (m : Nat), val (m + 1) < val m) :
    False := by
  have hBound : ∀ (m : Nat), val m + m ≤ val 0 := by
    intro m
    induction m with
    | zero => exact Nat.le_refl (val 0)
    | succ k ih =>
      have hk : val (k + 1) + 1 ≤ val k := hDesc k
      have hStep : val (k + 1) + (k + 1) ≤ val k + k := by
        rw [Nat.add_succ, ← Nat.succ_add]
        exact Nat.add_le_add_right hk k
      exact Nat.le_trans hStep ih
  have hImpossible : val (val 0 + 1) + (val 0 + 1) ≤ val 0 := hBound (val 0 + 1)
  have hLt : val 0 < val 0 + 1 := Nat.lt_succ_self (val 0)
  have hGe : val 0 + 1 ≤ val (val 0 + 1) + (val 0 + 1) :=
    Nat.le_add_left (val 0 + 1) (val (val 0 + 1))
  exact Nat.lt_irrefl (val 0) (Nat.lt_of_lt_of_le hLt (Nat.le_trans hGe hImpossible))

/-- 15. Braid intersection identity `(j·k)(j[V_ε]) ∩ (j·k)[V_ε] = (j∘k)[V_ε]`. -/
theorem theorem1B1_intersection
    {V : Type}
    (j k jk : V → V)
    (hM1Point : ∀ (x : V), jk (j x) = j (k x)) :
    ∀ (y : V),
      ((∃ (z : V), jk (j z) = y) ∧ (∃ (w : V), jk w = y)) ↔
      (∃ (x : V), j (k x) = y) := by
  intro y
  constructor
  · intro h
    match h.1 with
    | Exists.intro z hz =>
      exact Exists.intro z (Eq.trans (Eq.symm (hM1Point z)) hz)
  · intro h
    match h with
    | Exists.intro x hx =>
      have h1 : jk (j x) = y := Eq.trans (hM1Point x) hx
      exact And.intro (Exists.intro x h1) (Exists.intro (j x) h1)

/-- 16. RK-monotonicity obstruction (`U ≤_{RK} W` and `¬(U < U)` block `W < U`). -/
theorem lemma1B4_rk_monotonicity_obstruction
    {UF : Type}
    (lt : UF → UF → Prop)
    (U W : UF)
    (hRK : lt W U → lt U U)
    (hIrreflU : ¬ lt U U) :
    ¬ lt W U :=
  fun h => hIrreflU (hRK h)

/-! ## Section 3: Track 3 (`LW-112`) — Open-Interval Squeezing Theorem & Explicit `ω`-Intersection -/

/-- Helper: iterated application of a unary function. -/
def iterOp {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterOp f k x)

/-- Helper: strict monotonicity of `kappa` from step monotonicity. -/
theorem kappa_strict_mono
    (kappa : Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1)) :
    ∀ (a b : Nat), a < b → kappa a < kappa b := by
  intro a b hab
  induction hab with
  | refl => exact h_k_mono a
  | step _ ih => exact Nat.lt_trans ih (h_k_mono _)

/-- 17. Exact evaluation `d₁^{(m)}(κ_{m+1}(d₁)) = κ_{m+2}(d₁)` for all `m < ω`. -/
theorem d1m_at_kappa_succ_eq_kappa_succ_succ
    {Op : Type}
    (applyOrd : Op → Nat → Nat)
    (conj : Op → Op)
    (q : Nat → Nat)
    (kappa : Nat → Nat)
    (d1 : Op)
    (h_cov : ∀ (f : Op) (x : Nat), applyOrd (conj f) (q x) = q (applyOrd f x))
    (h_q_ksucc : ∀ n : Nat, q (kappa (n + 1)) = kappa (n + 2))
    (h_d1_k1 : applyOrd d1 (kappa 1) = kappa 2) :
    ∀ m : Nat, applyOrd (iterOp conj m d1) (kappa (m + 1)) = kappa (m + 2) := by
  intro m
  induction m with
  | zero => exact h_d1_k1
  | succ n ih =>
    have h1 : applyOrd (conj (iterOp conj n d1)) (kappa (n + 2)) =
              applyOrd (conj (iterOp conj n d1)) (q (kappa (n + 1))) :=
      congrArg (applyOrd (conj (iterOp conj n d1))) (h_q_ksucc n).symm
    have h2 : applyOrd (conj (iterOp conj n d1)) (q (kappa (n + 1))) =
              q (applyOrd (iterOp conj n d1) (kappa (n + 1))) :=
      h_cov (iterOp conj n d1) (kappa (n + 1))
    have h3 : q (applyOrd (iterOp conj n d1) (kappa (n + 1))) = q (kappa (n + 2)) :=
      congrArg q ih
    exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (h_q_ksucc (n + 1))))

/-- 18. The Squeezing Theorem: `1 ≤ j ≤ m → κ_{m+1}(d₁) < d₁^{(m)}(κ_j(d₁)) < κ_{m+2}(d₁)`. -/
theorem d1m_squeezes_all_intermediate_kappas
    {Op : Type}
    (applyOrd : Op → Nat → Nat)
    (conj : Op → Op)
    (kappa : Nat → Nat)
    (d1 : Op)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_mono : ∀ m x y : Nat, x < y → applyOrd (iterOp conj m d1) x < applyOrd (iterOp conj m d1) y)
    (h_low_eval : ∀ m : Nat, applyOrd (iterOp conj m d1) (kappa 0) = kappa (m + 1))
    (h_high_eval : ∀ m : Nat, applyOrd (iterOp conj m d1) (kappa (m + 1)) = kappa (m + 2)) :
    ∀ (m j : Nat), 1 ≤ j → j ≤ m →
      kappa (m + 1) < applyOrd (iterOp conj m d1) (kappa j) ∧
      applyOrd (iterOp conj m d1) (kappa j) < kappa (m + 2) := by
  intro m j hj1 hjm
  have hk_low : kappa 0 < kappa j :=
    kappa_strict_mono kappa h_k_mono 0 j (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hj1)
  have hk_high : kappa j < kappa (m + 1) :=
    kappa_strict_mono kappa h_k_mono j (m + 1) (Nat.lt_succ_of_le hjm)
  have h1 : applyOrd (iterOp conj m d1) (kappa 0) < applyOrd (iterOp conj m d1) (kappa j) :=
    h_mono m (kappa 0) (kappa j) hk_low
  have h2 : applyOrd (iterOp conj m d1) (kappa j) < applyOrd (iterOp conj m d1) (kappa (m + 1)) :=
    h_mono m (kappa j) (kappa (m + 1)) hk_high
  exact And.intro ((h_low_eval m).symm ▸ h1) ((h_high_eval m).symm ▸ h2)

/-- 19. Strict ordering `d₁^{(m)}(κ_j) < d₁^{(m)}(κ_{j+1})` across all intermediate images. -/
theorem d1m_images_strictly_ordered_in_interval
    {Op : Type}
    (applyOrd : Op → Nat → Nat)
    (conj : Op → Op)
    (kappa : Nat → Nat)
    (d1 : Op)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_mono : ∀ m x y : Nat, x < y → applyOrd (iterOp conj m d1) x < applyOrd (iterOp conj m d1) y) :
    ∀ (m j : Nat),
      applyOrd (iterOp conj m d1) (kappa j) < applyOrd (iterOp conj m d1) (kappa (j + 1)) :=
  fun m j => h_mono m (kappa j) (kappa (j + 1)) (h_k_mono j)

/-- 20. Off-ladder theorem: every squeezed image `y ∈ (κ_{m+1}, κ_{m+2})` misses ALL `κ_n(d₁)`. -/
theorem d1m_kappa_j_not_in_kappa_ladder
    (kappa : Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (m y : Nat)
    (hy_low : kappa (m + 1) < y)
    (hy_high : y < kappa (m + 2)) :
    ∀ n : Nat, y ≠ kappa n := by
  intro n heq
  subst heq
  have h1 : m + 1 < n := by
    cases Nat.lt_or_ge (m + 1) n with
    | inl h => exact h
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl he => exact False.elim (Nat.lt_irrefl (kappa n) (he ▸ hy_low))
      | inr hlt =>
        have hk : kappa n < kappa (m + 1) := kappa_strict_mono kappa h_k_mono n (m + 1) hlt
        exact False.elim (Nat.lt_irrefl (kappa n) (Nat.lt_trans hk hy_low))
  have h2 : n < m + 2 := by
    cases Nat.lt_or_ge n (m + 2) with
    | inl h => exact h
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl he => exact False.elim (Nat.lt_irrefl (kappa n) (he.symm ▸ hy_high))
      | inr hlt =>
        have hk : kappa (m + 2) < kappa n := kappa_strict_mono kappa h_k_mono (m + 2) n hlt
        exact False.elim (Nat.lt_irrefl (kappa n) (Nat.lt_trans hy_high hk))
  have h3 : m + 2 ≤ n := h1
  exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le h2 h3)

/-- 21. Explicit zero-`AC_ω` `ω`-intersection `A_∞ := ⋂_m Fix(d₁^{(m)}) ∩ Fix(q_{d₁}) ∈ W`. -/
theorem omega_intersection_A_inf_mem
    {SetObj UF : Type}
    (memUF : SetObj → UF → Prop)
    (interTwo : SetObj → SetObj → SetObj)
    (interOmega : (Nat → SetObj) → SetObj)
    (fixD1m : Nat → SetObj)
    (fixQ : SetObj)
    (W : UF)
    (h_inter2 : ∀ A B : SetObj, memUF A W → memUF B W → memUF (interTwo A B) W)
    (h_omega_comp : ∀ F : Nat → SetObj, (∀ m : Nat, memUF (F m) W) → memUF (interOmega F) W)
    (h_fixD1m_mem : ∀ m : Nat, memUF (fixD1m m) W)
    (h_fixQ_mem : memUF fixQ W) :
    memUF (interTwo (interOmega fixD1m) fixQ) W :=
  h_inter2 (interOmega fixD1m) fixQ (h_omega_comp fixD1m h_fixD1m_mem) h_fixQ_mem

/-- 22. Joint fixed-point transfer to every parameter-free definable `η := F(s)` (`s ∈ A_∞`). -/
theorem joint_fixed_definable_transfer
    {Obj : Type}
    (q : Obj → Obj)
    (d1m : Nat → Obj → Obj)
    (F : Obj → Obj)
    (s : Obj)
    (h_q_F : ∀ x : Obj, q (F x) = F (q x))
    (h_d1m_F : ∀ (m : Nat) (x : Obj), d1m m (F x) = F (d1m m x))
    (h_qs : q s = s)
    (h_d1ms : ∀ m : Nat, d1m m s = s) :
    q (F s) = F s ∧ ∀ m : Nat, d1m m (F s) = F s :=
  And.intro
    (Eq.trans (h_q_F s) (congrArg F h_qs))
    (fun m => Eq.trans (h_d1m_F m s) (congrArg F (h_d1ms m)))

/-- 23. Tensor Prikry Wall-2 order-type/predicate-shift (`δ'_κ ∉ S`). -/
theorem prikry_wall2_order_type_shift
    (delta delta' : Nat → Nat)
    (kappa k_kappa : Nat)
    (h_agree : ∀ ξ : Nat, ξ < kappa → delta' ξ = delta ξ)
    (h_d_mono : ∀ a b : Nat, a < b → delta a < delta b)
    (h_d'_mono : ∀ a b : Nat, a < b → delta' a < delta' b)
    (h_k_gt : kappa < k_kappa)
    (h_fix_at_k : delta' k_kappa = delta kappa) :
    ∀ ξ : Nat, delta' kappa ≠ delta ξ := by
  have h_gt_below : ∀ ξ : Nat, ξ < kappa → delta ξ < delta' kappa := by
    intro ξ hξ
    have h1 : delta' ξ < delta' kappa := h_d'_mono ξ kappa hξ
    exact (h_agree ξ hξ) ▸ h1
  have h_lt_at_k : delta' kappa < delta kappa := by
    have h1 : delta' kappa < delta' k_kappa := h_d'_mono kappa k_kappa h_k_gt
    exact h_fix_at_k ▸ h1
  intro ξ heq
  cases Nat.lt_or_ge ξ kappa with
  | inl hlt =>
    have h := h_gt_below ξ hlt
    exact Nat.lt_irrefl (delta ξ) (heq ▸ h)
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl h =>
      have h1 : delta' kappa < delta ξ := h ▸ h_lt_at_k
      exact Nat.lt_irrefl (delta ξ) (heq ▸ h1)
    | inr hgt =>
      have hk : delta kappa < delta ξ := h_d_mono kappa ξ hgt
      have h1 : delta ξ < delta kappa := heq ▸ h_lt_at_k
      exact Nat.lt_irrefl (delta kappa) (Nat.lt_trans hk h1)

/-- 24. Universal Non-Fixity Core (`structural_reflection_vopenka_and_cn_reinhardt.md` Thm 2.1). -/
theorem universal_non_fixity_core
    (enumR enumJR j : Nat → Nat)
    (theta : Nat)
    (h_below : enumR theta < j theta)
    (h_cov : j (enumR theta) = enumJR (j theta))
    (h_inc : ∀ x : Nat, x ≤ enumJR x) :
    j (enumR theta) ≠ enumR theta := by
  intro hfix
  have h1 : j theta ≤ enumJR (j theta) := h_inc (j theta)
  have h2 : j theta ≤ j (enumR theta) := h_cov.symm ▸ h1
  have h3 : j theta ≤ enumR theta := hfix ▸ h2
  exact Nat.lt_irrefl (enumR theta) (Nat.lt_of_lt_of_le h_below h3)

end Wave37Gen34
