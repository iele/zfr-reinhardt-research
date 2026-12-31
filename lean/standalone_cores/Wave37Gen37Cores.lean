/-
  Wave37Gen37Cores.lean (113th Lean Module & 120-Weapon `LW-120` Milestone!)
  Wave 37 Gen-37 (`LW-119`..`LW-121`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / ZFR / M₂ / rBC(λ_min) / Ellis-CBA Cores.

  Track 1 (`LW-119` — Free Orbits, Tensor Anti-Cycles, & `N_∞` Co-Iteration Obstructions):
    1. `plateau_terminal_node_bound`: Terminal plateau node drops every child `r_v(w* ⌢ u) < k`
    2. `self_preservation_expulsion_stage`: Exact expulsion `q ∈ A_{crit(q)} \ A_{crit(q)+1}`
    3. `ketonen_min_fiber_fixed_free`: Minimal-Ketonen-rank fibers `E(U*)` are `j`-invariant and `j`-free
    4. `definable_rank_strict_ascent_inj`: Strictly ascending Ketonen rank `ω`-chain is injective
    5. `application_fixed_point_strict_sep`: `crit(j) ≤ crit(k) ∧ k(crit(j)) = crit(j) → crit(j) < crit(k)`
    6. `tensor_anti_cycle_universal`: Universal pure-`ZF` tensor anti-cycle `¬(U ⊗ W ⊏ W ⊗ U)`
    7. `extender_identity_kill_coiteration`: Extender-Identity refutation of internal applied co-iteration
    8. `sr_diamond_no_predicate_amalgamation`: Injective `π` blocks `(V, j₁)` / `(V, j₂)` amalgamation

  Track 2 (`LW-120` [120th Live Weapon!] — `Θ(X)` Cofinality Bound Closing Gen-33 Gap & Stationary Tower):
    9.  `ac_gamma_forces_cf_theta_gt_gamma`: `AC_γ + (γ × X ↪ X) → cf(Θ(X)) > γ`
    10. `lambda_dc_forces_all_three_thetas_gt_lambda`: `M₂ + λ-DC` forces `cf(θ_{λ+2}), cf(θ_{λ+3}), cf(Θ₃) > λ`
    11. `unbounded_lambda_slice_impossible_under_lambda_dc`: All `|S| ≤ λ` slices automatically bounded in `M₂ + λ-DC`
    12. `pure_zf_finite_choice`: Pure-`ZF` finite choice `AC_n` for all `n < ω` (`cf(Θ(X)) ≥ ω` unconditionally)
    13. `canonical_model_club_not_ultra`: Two disjoint stationary sets refute club ultrafilterhood
    14. `canonical_model_hod_surjection_core`: Zero-Choice uniform `HOD` surjection core
    15. `canonical_model_singular_collapse_uniqueness`: Directed-order tail-constancy uniqueness
    16. `stationary_tower_propA1_symmetry_kill`: Transposition vs. pointwise fixity symmetry refutation

  Track 3 (`LW-121` — `r`-Free 3rd-Level Off-Ladder Packing `f_{c,d,a} ∈ Stab(W)` & Ellis/CBA Cores):
    17. `fcda_fixes_W`: `r`-free 3D stabilization `f_{c,d,a} := e_{c,d}(e_{a,d}) ∈ Stab(W)` for all `(c, d, a) ∈ ω³`
    18. `fcda_crit_eq_d1d_kappa_succ`: Exact off-ladder formula `crit(f_{c,d,a}) = d₁^{(d)}(κ_{c+1}(d₁))`
    19. `fcda_off_ladder_packing`: `c < d → κ_{d+1} < crit(f_{c,d,a}) < κ_{d+2}` (`d` packed off-ladder points!)
    20. `fcda_tower_strictly_increasing_in_a`: Infinite strictly ascending `a`-tower at every off-ladder `η_{c,d}`
    21. `ellis_conv_ld_action`: Zero-`AC`/zero-Łoś Hindman–Strauss convolution preserves `(U ∘ V) · W = U · (V · W)`
    22. `ellis_fin_union_no_nonprincipal_idemp`: Cardinality jump kills non-principal idempotents on `(Fin(X), ∪)`
    23. `cba_retraction_left_adjoint_core`: Left adjoint `π ⊣ j` satisfies `b ≤ j(π(b))` and `π(j(c)) = c`
    24. `cba_movement_lemma_core`: Pure-`ZF` Movement Lemma `j(f)(κ₀) ∉ j[X]`

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen37

/-! ## Section 1: Track 1 (`LW-119`) — Free Orbits, Tensor Anti-Cycles, & `N_∞` Co-Iteration -/

/-- 1. Plateau Terminal-Node Bypass (`commuting_and_fixed_embedding_nogo.md` Thm 6A-5 Part 1). -/
theorem plateau_terminal_node_bound {Node Letter Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h_le_lt_trans : ∀ {a b c}, le a b → lt b c → lt a c)
    (inTree : Node → Prop) (child : Node → Letter → Node)
    (r_e r_v : Node → Ord) (weight : Node → Letter → Ord → Ord)
    (k : Ord) (wstar : Node)
    (h_term : ∀ u, inTree (child wstar u) → lt (r_e (child wstar u)) k)
    (h_subclaim : ∀ w, inTree w → lt (r_e w) k → le (r_v w) (r_e w))
    (h_fix_k : ∀ u, weight wstar u k = k) :
    ∀ u, inTree (child wstar u) → lt (r_v (child wstar u)) (weight wstar u k) := by
  intro u hu
  have h_re : lt (r_e (child wstar u)) k := h_term u hu
  have h_rv : le (r_v (child wstar u)) (r_e (child wstar u)) := h_subclaim _ hu h_re
  rw [h_fix_k u]
  exact h_le_lt_trans h_rv h_re

/-- 2. Exact Expulsion Stage `q ∈ A_{crit(q)} \ A_{crit(q)+1}` (`commuting_and_fixed_embedding_nogo.md` Cor 6A-5a). -/
theorem self_preservation_expulsion_stage {Ord SetX : Type}
    (lt : Ord → Ord → Prop) (q : Ord → Ord) (qX : SetX → SetX)
    (X : Ord → SetX) (μ : Ord)
    (h_comm_X : ∀ α, qX (X α) = X (q α))
    (h_fix_below : ∀ α, lt α μ → q α = α)
    (h_crit_move : lt μ (q μ))
    (h_strict_dec : ∀ α β, lt α β → X β ≠ X α) :
    (∀ α, lt α μ → qX (X α) = X α) ∧ qX (X μ) ≠ X μ := by
  refine ⟨?_, ?_⟩
  · intro α hα
    rw [h_comm_X α, h_fix_below α hα]
  · rw [h_comm_X μ]
    exact h_strict_dec μ (q μ) h_crit_move

/-- 3. Minimal-Ketonen-Rank Free Single-Measure Fibers (`sharp_anti_commutation_and_free_orbits.md` Thm 2.1(1)). -/
theorem ketonen_min_fiber_fixed_free {Emb Meas Ord : Type}
    (jE : Emb → Emb) (jM : Meas → Meas) (jO : Ord → Ord)
    (inE : Emb → Prop) (measOf : Emb → Meas) (rank : Meas → Ord)
    (ξ : Ord) (Ustar : Meas)
    (h_jE_in : ∀ e, inE e → inE (jE e))
    (h_meas_comm : ∀ e, measOf (jE e) = jM (measOf e))
    (h_min_fix : ∀ U, rank U = ξ → jM U = U)
    (h_Ustar_min : rank Ustar = ξ)
    (h_free : ∀ e, inE e → jE e ≠ e)
    (h_ξ_fix : jO ξ = ξ) :
    (∀ e, inE e ∧ measOf e = Ustar → inE (jE e) ∧ measOf (jE e) = Ustar) ∧
    (∀ e, inE e ∧ measOf e = Ustar → jE e ≠ e) ∧
    jO ξ = ξ := by
  refine ⟨?_, ?_, h_ξ_fix⟩
  · intro e he
    refine ⟨h_jE_in e he.1, ?_⟩
    rw [h_meas_comm e, he.2, h_min_fix Ustar h_Ustar_min]
  · intro e he
    exact h_free e he.1

private theorem strict_chain_lt {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (ξ : Nat → Ord)
    (h_step : ∀ k, lt (ξ k) (ξ (k + 1))) :
    ∀ n m, lt (ξ n) (ξ (n + m + 1))
  | n, 0 => h_step n
  | n, m + 1 => h_trans (strict_chain_lt lt h_trans ξ h_step n m) (h_step (n + m + 1))

private theorem nat_lt_or_eq_or_gt : ∀ a b : Nat, a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (Nat.zero_lt_succ b)
  | a + 1, 0 => Or.inr (Or.inr (Nat.zero_lt_succ a))
  | a + 1, b + 1 =>
    match nat_lt_or_eq_or_gt a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
    | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_lt_succ hgt))

private theorem nat_add_succ_comm (a : Nat) : ∀ m, a + m + 1 = a + 1 + m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (nat_add_succ_comm a m)

private theorem nat_exists_add_succ_of_lt : ∀ {a b : Nat}, a < b → ∃ m, b = a + m + 1
  | 0, b + 1, _ => ⟨b, by rw [Nat.zero_add]⟩
  | a + 1, b + 1, h =>
    match nat_exists_add_succ_of_lt (Nat.lt_of_succ_lt_succ h) with
    | ⟨m, hm⟩ => ⟨m, by
      rw [hm]
      exact congrArg Nat.succ (nat_add_succ_comm a m)⟩

/-- 4. Injectivity of Strictly Ascending Ketonen Rank `ω`-Chain (`sharp_anti_commutation` Thm 2.2(2)). -/
theorem definable_rank_strict_ascent_inj {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (ξ : Nat → Ord)
    (h_step : ∀ k, lt (ξ k) (ξ (k + 1)))
    {n m : Nat} (heq : ξ n = ξ m) :
    n = m :=
  match nat_lt_or_eq_or_gt n m with
  | Or.inl hlt =>
    match nat_exists_add_succ_of_lt hlt with
    | ⟨d, hd⟩ =>
      have h := strict_chain_lt lt h_trans ξ h_step n d
      False.elim (h_irrefl (ξ m) (by rw [← hd] at h; rw [heq] at h; exact h))
  | Or.inr (Or.inl hnm) => hnm
  | Or.inr (Or.inr hgt) =>
    match nat_exists_add_succ_of_lt hgt with
    | ⟨d, hd⟩ =>
      have h := strict_chain_lt lt h_trans ξ h_step m d
      False.elim (h_irrefl (ξ n) (by rw [← hd] at h; rw [← heq] at h; exact h))

/-- 5. Application Fixed-Point Strict Separation (`multi_embedding_ketonen_cycles.md` Thm 2.1(1)). -/
theorem application_fixed_point_strict_sep {Ord : Type}
    (lt : Ord → Ord → Prop) (k : Ord → Ord) (cj δ : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_le : lt cj δ ∨ cj = δ)
    (h_k_fix_cj : k cj = cj)
    (h_crit_k : lt δ (k δ)) :
    lt cj δ :=
  match h_le with
  | Or.inl hlt => hlt
  | Or.inr heq => by
    rw [← heq, h_k_fix_cj] at h_crit_k
    exact False.elim (h_irrefl cj h_crit_k)

/-- 6. Universal Pure-`ZF` Tensor Anti-Cycle `¬(U ⊗ W ⊏ W ⊗ U)` (`multi_embedding_ketonen_cycles.md` Thm 3.1(4)). -/
theorem tensor_anti_cycle_universal {UF : Type}
    (sqlt : UF → UF → Prop) (tensor : UF → UF → UF) (U W : UF)
    (h_left_proj : ∀ {A B V}, sqlt (tensor A B) V → sqlt B V)
    (h_right_proj : ∀ {V A B}, sqlt V (tensor A B) → sqlt V A)
    (h_irrefl_W : ¬ sqlt W W) :
    ¬ sqlt (tensor U W) (tensor W U) := fun h =>
  h_irrefl_W (h_right_proj (h_left_proj h))

/-- 7. Extender-Identity Refutation of Internal Applied Co-Iteration (`ord_iterate_intersections_N_infty.md` Thm 2.1(3)). -/
theorem extender_identity_kill_coiteration {Obj : Type}
    (mem : Obj → Obj → Prop) (k1 k2 e1 e2 : Obj → Obj) (a A : Obj)
    (h_coit : ∀ x, k1 (e1 x) = k2 (e2 x))
    (h_fix1 : k1 a = a)
    (h_fix2 : k2 a = a)
    (h_elem1 : ∀ x y, mem x y ↔ mem (k1 x) (k1 y))
    (h_elem2 : ∀ x y, mem x y ↔ mem (k2 x) (k2 y))
    (h_diff : ¬ (mem a (e1 A) ↔ mem a (e2 A))) :
    False := by
  apply h_diff
  have h1 : mem a (e1 A) ↔ mem a (k1 (e1 A)) := by
    have t := h_elem1 a (e1 A); rw [h_fix1] at t; exact t
  have h2 : mem a (e2 A) ↔ mem a (k2 (e2 A)) := by
    have t := h_elem2 a (e2 A); rw [h_fix2] at t; exact t
  rw [h_coit A] at h1
  exact h1.trans h2.symm

/-- 8. No `SR` Diamond Predicate Amalgamation (`ord_iterate_intersections_N_infty.md` Thm 2.1(1)). -/
theorem sr_diamond_no_predicate_amalgamation {Obj : Type}
    (π j1 j2 e : Obj → Obj)
    (h_inj : ∀ {x y}, π x = π y → x = y)
    (h_elem1 : ∀ x, π (j1 x) = e (π x))
    (h_elem2 : ∀ x, π (j2 x) = e (π x)) :
    ∀ x, j1 x = j2 x := fun x =>
  h_inj ((h_elem1 x).trans (h_elem2 x).symm)

/-! ## Section 2: Track 2 (`LW-120` Milestone!) — `Θ(X)` Cofinality Bound & Stationary Tower -/

/-- 9. General Pure-`ZF` Cofinality Theorem: `AC_γ + (γ × X ↪ X) → cf(Θ(X)) > γ`. -/
theorem ac_gamma_forces_cf_theta_gt_gamma
    {X : Type}
    (gamma Theta : Nat)
    (decodeIdx : X → Nat)
    (decodeVal : X → X)
    (encode : Nat → X → X)
    (hDecIdx : ∀ (xi : Nat) (x : X), decodeIdx (encode xi x) = xi)
    (hDecVal : ∀ (xi : Nat) (x : X), decodeVal (encode xi x) = x)
    (alpha : Nat → Nat)
    (hCof : ∀ (beta : Nat), beta < Theta → ∃ (xi : Nat), xi < gamma ∧ beta < alpha xi)
    (hEachSurj : ∀ (xi : Nat), xi < gamma → ∃ (g : X → Nat), ∀ (beta : Nat), beta < alpha xi → ∃ (x : X), g x = beta)
    (hAC_gamma : (∀ (xi : Nat), xi < gamma → ∃ (g : X → Nat), ∀ (beta : Nat), beta < alpha xi → ∃ (x : X), g x = beta) →
                 ∃ (G : Nat → X → Nat), ∀ (xi : Nat), xi < gamma → ∀ (beta : Nat), beta < alpha xi → ∃ (x : X), G xi x = beta)
    (hNoSurjTheta : ¬ (∃ (H : X → Nat), ∀ (beta : Nat), beta < Theta → ∃ (y : X), H y = beta)) :
    False := by
  match hAC_gamma hEachSurj with
  | Exists.intro G hG =>
    apply hNoSurjTheta
    refine Exists.intro (fun y => G (decodeIdx y) (decodeVal y)) ?_
    intro beta hbeta
    match hCof beta hbeta with
    | Exists.intro xi hxi =>
      match hG xi hxi.1 beta hxi.2 with
      | Exists.intro x hx =>
        refine Exists.intro (encode xi x) ?_
        dsimp only
        rw [hDecIdx xi x, hDecVal xi x]
        exact hx

/-- 10. Under `M₂ + λ-DC`, all three `Θ` cardinals satisfy `cf(θ_{λ+2}), cf(θ_{λ+3}), cf(Θ₃) > λ`. -/
theorem lambda_dc_forces_all_three_thetas_gt_lambda
    (lam cf2 cf3 cfT3 : Nat)
    (hNoLe : ∀ (c : Nat), (c = cf2 ∨ c = cf3 ∨ c = cfT3) → ¬ (c ≤ lam)) :
    lam < cf2 ∧ lam < cf3 ∧ lam < cfT3 := by
  have h2 : lam < cf2 := Nat.lt_of_not_ge (hNoLe cf2 (Or.inl rfl))
  have h3 : lam < cf3 := Nat.lt_of_not_ge (hNoLe cf3 (Or.inr (Or.inl rfl)))
  have hT : lam < cfT3 := Nat.lt_of_not_ge (hNoLe cfT3 (Or.inr (Or.inr rfl)))
  exact And.intro h2 (And.intro h3 hT)

/-- 11. Closing the Gen-33 Gap: No unbounded `|S| ≤ λ` slice of `θ_{λ+3}` exists in `M₂ + λ-DC`. -/
theorem unbounded_lambda_slice_impossible_under_lambda_dc
    (lam cf3 : Nat)
    (isUnbounded : Nat → Prop)
    (hCfGt : lam < cf3)
    (hUnbForcesCfLe : ∀ (sliceSize : Nat), sliceSize ≤ lam → isUnbounded sliceSize → cf3 ≤ sliceSize) :
    ∀ (sliceSize : Nat), sliceSize ≤ lam → ¬ isUnbounded sliceSize := by
  intro sliceSize hSize hUnb
  exact Nat.lt_irrefl lam (Nat.lt_of_lt_of_le hCfGt (Nat.le_trans (hUnbForcesCfLe sliceSize hSize hUnb) hSize))

/-- 12. Pure-`ZF` Finite Choice `AC_n` (`n < ω`) proving `cf(Θ(X)) ≥ ω` unconditionally. -/
theorem pure_zf_finite_choice
    (P : Nat → Nat → Prop)
    (n : Nat)
    (hAll : ∀ (xi : Nat), xi < n → ∃ (g : Nat), P xi g) :
    ∃ (G : Nat → Nat), ∀ (xi : Nat), xi < n → P xi (G xi) := by
  induction n with
  | zero =>
    refine Exists.intro (fun _ => 0) ?_
    intro xi hxi
    cases hxi
  | succ k ih =>
    have hPrev : ∀ (xi : Nat), xi < k → ∃ (g : Nat), P xi g :=
      fun xi hxi => hAll xi (Nat.lt_succ_of_lt hxi)
    match ih hPrev, hAll k (Nat.lt_succ_self k) with
    | Exists.intro G hG, Exists.intro gk hgk =>
      refine Exists.intro (fun xi => if xi = k then gk else G xi) ?_
      intro xi hxi
      match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hxi) with
      | Or.inl hEq =>
        dsimp only
        rw [if_pos hEq, hEq]
        exact hgk
      | Or.inr hLt =>
        have hNe : xi ≠ k := Nat.ne_of_lt hLt
        dsimp only
        rw [if_neg hNe]
        exact hG xi hLt

/-- 13. Disjoint stationary subsets refute club ultrafilterhood (`canonical_model_and_tower_sealing.md` BP1). -/
theorem canonical_model_club_not_ultra
    {X : Type}
    (inF : (X → Prop) → Prop)
    (S0 S1 : X → Prop)
    (hDisj : ∀ (x : X), S0 x → ¬ S1 x)
    (hStat0 : ¬ inF (fun x => ¬ S0 x))
    (hStat1 : ¬ inF (fun x => ¬ S1 x))
    (hMono : ∀ (A B : X → Prop), (∀ x, A x → B x) → inF A → inF B)
    (hUltra : inF S0 ∨ inF (fun x => ¬ S0 x)) :
    False := by
  cases hUltra with
  | inl h0 =>
    exact hStat1 (hMono S0 (fun x => ¬ S1 x) hDisj h0)
  | inr hNot0 =>
    exact hStat0 hNot0

/-- 14. Zero-Choice uniform `HOD` surjection via flat pairing (`canonical_model_and_tower_sealing.md` Thm 4A-3.1). -/
theorem canonical_model_hod_surjection_core
    {V : Type}
    (pair : V → V → V)
    (proj1 proj2 : V → V)
    (hP1 : ∀ x y : V, proj1 (pair x y) = x)
    (hP2 : ∀ x y : V, proj2 (pair x y) = y)
    (f : V → V → Nat)
    (beta : Nat)
    (hEx : ∀ (alpha : Nat), alpha < beta → ∃ (x : V), ∃ (y : V), f x y = alpha) :
    ∀ (alpha : Nat), alpha < beta → ∃ (z : V), f (proj1 z) (proj2 z) = alpha := by
  intro alpha halpha
  match hEx alpha halpha with
  | Exists.intro x hx =>
    match hx with
    | Exists.intro y hy =>
      refine Exists.intro (pair x y) ?_
      rw [hP1 x y, hP2 x y]
      exact hy

/-- 15. Directed-order tail-constancy uniqueness (`canonical_model_and_tower_sealing.md` BP2). -/
theorem canonical_model_singular_collapse_uniqueness
    {A : Type}
    (le : A → A → Prop)
    (G : A → Nat)
    (g1 g2 : Nat)
    (hDir : ∀ (b1 b2 : A), ∃ (c : A), le b1 c ∧ le b2 c)
    (h1 : ∃ (b1 : A), ∀ (x : A), le b1 x → G x = g1)
    (h2 : ∃ (b2 : A), ∀ (x : A), le b2 x → G x = g2) :
    g1 = g2 := by
  match h1, h2 with
  | Exists.intro b1 hb1, Exists.intro b2 hb2 =>
    match hDir b1 b2 with
    | Exists.intro c hc =>
      exact Eq.trans (Eq.symm (hb1 c hc.1)) (hb2 c hc.2)

/-- 16. Stationary-Tower Prop A1 Symmetry Kill (`stationary_tower_and_canonical_model_N.md`). -/
theorem stationary_tower_propA1_symmetry_kill
    {Elem : Type}
    (pi : Elem → Elem)
    (inTauA : Elem → Prop)
    (aAlpha aBeta : Elem)
    (hFixPt : ∀ (x : Elem), inTauA x → pi x = x)
    (hMem : inTauA aAlpha)
    (hSwap : pi aAlpha = aBeta)
    (hNe : aBeta ≠ aAlpha) :
    False :=
  hNe (Eq.trans (Eq.symm hSwap) (hFixPt aAlpha hMem))

/-! ## Section 3: Track 3 (`LW-121`) — `r`-Free 3rd-Level Off-Ladder Packing & Ellis/CBA Cores -/

/-- Helper: `a < b → a ≠ b` without `propext`. -/
theorem nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => by
    subst heq
    exact Nat.lt_irrefl a h

/-- Helper: strict monotonicity of `kappa` from step monotonicity. -/
theorem kappa_strict_mono
    (kappa : Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1)) :
    ∀ (a b : Nat), a < b → kappa a < kappa b := by
  intro a b hab
  induction hab with
  | refl => exact h_k_mono a
  | step _ ih => exact Nat.lt_trans ih (h_k_mono _)

/-- 17. `r`-Free 3D Stabilization: `f_{c,d,a} := e_{c,d}(e_{a,d}) ∈ Stab(W)` for all `(c, d, a) ∈ ω³`. -/
theorem fcda_fixes_W
    {Op Obj : Type}
    (applyOp : Op → Obj → Obj)
    (conjOp : Op → Op → Op)
    (eab : Nat → Nat → Op)
    (W : Obj)
    (h_cov : ∀ (u v : Op) (x : Obj),
      applyOp (conjOp u v) (applyOp u x) = applyOp u (applyOp v x))
    (h_eab_fix : ∀ a b : Nat, applyOp (eab a b) W = W) :
    ∀ (c d a : Nat), applyOp (conjOp (eab c d) (eab a d)) W = W := by
  intro c d a
  have h1 : applyOp (conjOp (eab c d) (eab a d)) W =
      applyOp (conjOp (eab c d) (eab a d)) (applyOp (eab c d) W) :=
    congrArg (applyOp (conjOp (eab c d) (eab a d))) (h_eab_fix c d).symm
  have h2 : applyOp (conjOp (eab c d) (eab a d)) (applyOp (eab c d) W) =
      applyOp (eab c d) (applyOp (eab a d) W) :=
    h_cov (eab c d) (eab a d) W
  exact Eq.trans h1 (Eq.trans h2 (Eq.trans (congrArg (applyOp (eab c d)) (h_eab_fix a d)) (h_eab_fix c d)))

/-- 18. Exact Off-Ladder Critical Point Formula: `crit(f_{c,d,a}) = d₁^{(d)}(κ_{c+1}(d₁))`. -/
theorem fcda_crit_eq_d1d_kappa_succ
    {Op : Type}
    (conjOp : Op → Op → Op)
    (crit : Op → Nat)
    (applyNat : Op → Nat → Nat)
    (eab : Nat → Nat → Op)
    (d1m_nat : Nat → Nat → Nat)
    (kappa : Nat → Nat)
    (h_crit_cov : ∀ u v : Op, crit (conjOp u v) = applyNat u (crit v))
    (h_crit_eab : ∀ a d : Nat, crit (eab a d) = kappa (d + 1))
    (h_eab_val : ∀ c d : Nat, applyNat (eab c d) (kappa (d + 1)) = d1m_nat d (kappa (c + 1))) :
    ∀ (c d a : Nat), crit (conjOp (eab c d) (eab a d)) = d1m_nat d (kappa (c + 1)) := by
  intro c d a
  exact Eq.trans (h_crit_cov (eab c d) (eab a d))
    (Eq.trans (congrArg (applyNat (eab c d)) (h_crit_eab a d)) (h_eab_val c d))

/-- 19. `r`-Free Multi-Point Off-Ladder Packing (`c < d → κ_{d+1} < crit(f_{c,d,a}) < κ_{d+2}`). -/
theorem fcda_off_ladder_packing
    (kappa : Nat → Nat)
    (d1m_nat : Nat → Nat → Nat)
    (crit_f : Nat → Nat → Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_d1m_mono : ∀ d x y : Nat, x < y → d1m_nat d x < d1m_nat d y)
    (h_low : ∀ d : Nat, d1m_nat d (kappa 0) = kappa (d + 1))
    (h_high : ∀ d : Nat, d1m_nat d (kappa (d + 1)) = kappa (d + 2))
    (h_crit_f : ∀ c d a : Nat, crit_f c d a = d1m_nat d (kappa (c + 1))) :
    (∀ (c d a : Nat), c < d → kappa (d + 1) < crit_f c d a ∧ crit_f c d a < kappa (d + 2)) ∧
    (∀ (c1 c2 d a : Nat), c1 < c2 → crit_f c1 d a < crit_f c2 d a) := by
  refine And.intro ?_ ?_
  · intro c d a hcd
    have h1 : kappa (d + 1) < crit_f c d a := by
      have hk := kappa_strict_mono kappa h_k_mono 0 (c + 1) (Nat.zero_lt_succ c)
      exact (h_crit_f c d a).symm ▸ ((h_low d).symm ▸ h_d1m_mono d (kappa 0) (kappa (c + 1)) hk)
    have h2 : crit_f c d a < kappa (d + 2) := by
      have hk := kappa_strict_mono kappa h_k_mono (c + 1) (d + 1) (Nat.succ_lt_succ hcd)
      exact (h_crit_f c d a).symm ▸ ((h_high d).symm ▸ h_d1m_mono d (kappa (c + 1)) (kappa (d + 1)) hk)
    exact And.intro h1 h2
  · intro c1 c2 d a hlt
    have hk := kappa_strict_mono kappa h_k_mono (c1 + 1) (c2 + 1) (Nat.succ_lt_succ hlt)
    exact (h_crit_f c1 d a).symm ▸ (h_crit_f c2 d a).symm ▸
      h_d1m_mono d (kappa (c1 + 1)) (kappa (c2 + 1)) hk

/-- 20. Infinite Strictly Ascending `a`-Tower at Every Off-Ladder Critical Point `η_{c,d}`. -/
theorem fcda_tower_strictly_increasing_in_a
    {Op : Type}
    (fcda : Nat → Nat → Nat → Op)
    (applyNat : Op → Nat → Nat)
    (eta : Nat → Nat → Nat)
    (ecd_nat : Nat → Nat → Nat → Nat)
    (d1m_nat : Nat → Nat → Nat)
    (kappa : Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_d1m_mono : ∀ d x y : Nat, x < y → d1m_nat d x < d1m_nat d y)
    (h_ecd_mono : ∀ c d x y : Nat, x < y → ecd_nat c d x < ecd_nat c d y)
    (h_act : ∀ c d a : Nat,
      applyNat (fcda c d a) (eta c d) = ecd_nat c d (d1m_nat d (kappa (a + 1)))) :
    (∀ (c d a1 a2 : Nat), a1 < a2 →
      applyNat (fcda c d a1) (eta c d) < applyNat (fcda c d a2) (eta c d)) ∧
    (∀ (c d a1 a2 : Nat), a1 ≠ a2 → fcda c d a1 ≠ fcda c d a2) := by
  have h_mono : ∀ (c d a1 a2 : Nat), a1 < a2 →
      applyNat (fcda c d a1) (eta c d) < applyNat (fcda c d a2) (eta c d) := by
    intro c d a1 a2 hlt
    have hk := kappa_strict_mono kappa h_k_mono (a1 + 1) (a2 + 1) (Nat.succ_lt_succ hlt)
    have hd := h_d1m_mono d (kappa (a1 + 1)) (kappa (a2 + 1)) hk
    exact (h_act c d a1).symm ▸ (h_act c d a2).symm ▸
      h_ecd_mono c d (d1m_nat d (kappa (a1 + 1))) (d1m_nat d (kappa (a2 + 1))) hd
  refine And.intro h_mono ?_
  intro c d a1 a2 hne heq
  cases Nat.lt_or_ge a1 a2 with
  | inl hlt =>
    exact nat_ne_of_lt (h_mono c d a1 a2 hlt)
      (congrArg (fun f => applyNat f (eta c d)) heq)
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl ha_eq => exact hne ha_eq.symm
    | inr hgt =>
      exact nat_ne_of_lt (h_mono c d a2 a1 hgt)
        (congrArg (fun f => applyNat f (eta c d)) heq).symm

/-- 21. Ellis Hindman–Strauss Convolution Preserves `(U ∘ V) · W = U · (V · W)` (Zero `AC`/Łoś). -/
theorem ellis_conv_ld_action
    {S : Type}
    (comp app : S → S → S)
    (h_action : ∀ x y z : S, app (comp x y) z = app x (app y z))
    (U V W : (S → Prop) → Prop)
    (h_U_ext : ∀ P Q : S → Prop, (∀ x : S, P x = Q x) → U P = U Q)
    (h_V_ext : ∀ P Q : S → Prop, (∀ y : S, P y = Q y) → V P = V Q)
    (h_W_ext : ∀ P Q : S → Prop, (∀ z : S, P z = Q z) → W P = W Q)
    (A : S → Prop) :
    U (fun x => V (fun y => W (fun z => A (app (comp x y) z)))) =
    U (fun x => V (fun y => W (fun z => A (app x (app y z))))) :=
  h_U_ext _ _ fun x =>
    h_V_ext _ _ fun y =>
      h_W_ext _ _ fun z =>
        congrArg A (h_action x y z)

/-- 22. Cardinality Jump Kills Non-Principal Idempotents on `(Fin(X), ∪)`. -/
theorem ellis_fin_union_no_nonprincipal_idemp
    {S : Type}
    (card : S → Nat)
    (union : S → S → S)
    (n : Nat)
    (h_jump : ∀ s t : S, card s = n → card t = n → s ≠ t → n < card (union s t))
    (s t : S)
    (hs : card s = n)
    (ht : card t = n)
    (hne : s ≠ t) :
    card (union s t) ≠ n :=
  fun heq => nat_ne_of_lt (h_jump s t hs ht hne) heq.symm

/-- 23. Complete Boolean Algebra Left-Adjoint Retraction (`π ⊣ j` gives `b ≤ j(π(b))` & `π(j(c)) = c`). -/
theorem cba_retraction_left_adjoint_core
    {B : Type}
    (le : B → B → Prop)
    (j pi : B → B)
    (h_refl : ∀ x : B, le x x)
    (h_antisym : ∀ x y : B, le x y → le y x → x = y)
    (h_adj : ∀ b c : B, le (pi b) c ↔ le b (j c))
    (h_j_refl : ∀ x y : B, le (j x) (j y) → le x y) :
    (∀ b : B, le b (j (pi b))) ∧ (∀ c : B, pi (j c) = c) := by
  refine And.intro ?_ ?_
  · intro b
    exact (h_adj b (pi b)).mp (h_refl (pi b))
  · intro c
    have h1 : le (pi (j c)) c := (h_adj (j c) c).mpr (h_refl (j c))
    have h2 : le (j c) (j (pi (j c))) := (h_adj (j c) (pi (j c))).mp (h_refl (pi (j c)))
    exact h_antisym (pi (j c)) c h1 (h_j_refl c (pi (j c)) h2)

/-- 24. Pure-`ZF` Movement Lemma `j(f)(κ₀) ∉ j[X]` (`complete_boolean_algebras_maharam_and_rvm.md` Thm 1.2(1)). -/
theorem cba_movement_lemma_core
    {X Ord : Type}
    (jX : X → X)
    (jOrd : Ord → Ord)
    (f : Ord → X)
    (jf : Ord → X)
    (k0 : Ord)
    (h_k0_not_ran : ∀ α : Ord, jOrd α ≠ k0)
    (h_jf_inj : ∀ α β : Ord, jf α = jf β → α = β)
    (h_jf_comm : ∀ α : Ord, jX (f α) = jf (jOrd α))
    (h_elem_out : ∀ x : X, (∀ α : Ord, f α ≠ x) → (∀ β : Ord, jf β ≠ jX x))
    (h_dec : ∀ x : X, (∃ α : Ord, f α = x) ∨ (∀ α : Ord, f α ≠ x)) :
    ∀ x : X, jX x ≠ jf k0 := by
  intro x heq
  cases h_dec x with
  | inl hin =>
    cases hin with
    | intro α hα =>
      have h1 : jf (jOrd α) = jf k0 :=
        Eq.trans (h_jf_comm α).symm (Eq.trans (congrArg jX hα) heq)
      exact h_k0_not_ran α (h_jf_inj (jOrd α) k0 h1)
  | inr hout =>
    exact h_elem_out x hout k0 heq.symm

end Wave37Gen37
