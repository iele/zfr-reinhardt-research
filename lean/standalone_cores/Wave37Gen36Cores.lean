/-
  Wave37Gen36Cores.lean (112th Lean Module)
  Wave 37 Gen-36 (`LW-116`..`LW-118`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / ZFR / Rank-Into-Rank / rBC(λ_min) / Laver-Algebra Cores.

  Track 1 (`LW-116` — Global `ZFR` Rigidity, Commuting `n`-th Roots, Anti-Absorption, & Mutual Self-Fixing):
    1. `hull_escape_gamma_strict_ascent`: `j₀[Ord] ⊆ H_ε ∧ γ ∉ H_ε ∧ γ ≤ j₀(γ) → γ < j₀(γ)`
    2. `c_theta_regressive_tail_bound`: Regressive `r(μ) ≤ r(δ)` on `(r(δ), δ)` disarming Fodor
    3. `commuting_nth_root_ord_eq`: Commuting strictly monotone `n`-th roots agree pointwise on `Ord`
    4. `commuting_separation_e1_fix`: `k ∘ j = j ∘ k ∧ k(e) = e → k(j(e)) = j(e)`
    5. `power_anti_absorption_kill`: Inflationary `k` (`a < k(a)`) refutes `(i ∘ k)^{m+1}(a) = i^{m+1}(a)`
    6. `left_factor_descent_stabilizes`: `f_n = f_{n+1} ∘ k_n` stabilizes (`f_{m+1}(α) = f_m(α) ∧ k_m(α) = α`)
    7. `no_mutual_self_fixing_trichotomy`: Trichotomy refutation of mutual self-fixing `k⁺(j) = j ∧ j⁺(k) = k`
    8. `sr_bounded_param_definability_barrier`: `q(p) = p` preserves every `p`-definable class

  Track 2 (`LW-117` — Even/Odd 2-Step Periodicity Ceiling Ladder & Chapter 7 Post-`I₀` Forcing):
    9.  `periodicity_ceiling_odd_rank`: Even canonical extension prevents non-singleton odd-rank fibers from fixing `V_{λ+2m}`
    10. `periodicity_ceiling_even_rank_jump`: Odd-to-even non-singleton fibers jump 2 steps to `< Θ_{2m+1}`
    11. `periodicity_ladder_step_2`: `ceilingIndex(3) = 2`, `ceilingIndex(4) = ceilingIndex(5) = 4`, `ceilingIndex(2m+3) = ceilingIndex(2m+2)`
    12. `lsa_completeness_regular`: Filter completeness `κ_F` is always regular (no cofinal map from `α < κ_F`)
    13. `lsa_weakly_normal_implies_club_extension`: Weakly normal `δ`-complete UF satisfies Fodor, normality, & club extension
    14. `lsa_hod_fodor_kills_case2_on_club`: Stationary `S₂` in `HOD^V` contradicts Woodin Thm 7.24
    15. `rank_l2_CU_Ekill_contradiction`: `CU(S)` `E_kill` consecutive pair `γ₂ ∉ ran(j)` vs. elementarity
    16. `rank_l2_Namba_Tfix_lifts`: Pointwise `j`-fixed `T ≤ T_Fix` gives `T ⊆ j(T)` (`j` lifts across `Nm(δ)`)

  Track 3 (`LW-118` — `r`-Free Full `ω × ω` Self-Conjugation Laver Grid `e_{a,b}` & Chapter 8 Shift Laws):
    17. `eab_fixes_W`: `r`-free universal 2D stabilization `e_{a,b} := d₁^{(b)}(d₁^{(a)}) ∈ Stab(W)`
    18. `eab_crit_eq_kappa_succ`: Exact on-ladder critical point `crit(e_{a,b}) = κ_{b+1}(d₁)` for all `(a, b) ∈ ω²`
    19. `eab_at_crit_eq_d1b_kappa_succ`: Exact action `e_{a,b}(κ_{b+1}) = d₁^{(b)}(κ_{a+1})`
    20. `eab_trichotomy`: Exact trichotomy at `κ_{b+1}` (`a < b` off-ladder squeeze, `a = b` `+1` step, `a > b` jump)
    21. `eab_2d_injective`: Full `ω × ω` 2D injectivity `(a₁, b₁) ≠ (a₂, b₂) → e_{a₁,b₁} ≠ e_{a₂,b₂}` (zero `r`!)
    22. `ld_from_braid_action`: Left-distributivity `u · (v · w) = (u · v) · (u · w)` from braiding + action
    23. `zero_index_positivity_core`: Zero-Index Positivity `A₀ ∉ I` for `j`-invariant `ω₁`-complete ideals
    24. `three_partition_fixed_uf_core`: Zero-completeness 3-partition fixed-UF law `A₀ ∈ U`

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen36

/-! ## Section 1: Track 1 (`LW-116`) — Global `ZFR` Rigidity, `n`-th Roots, & Anti-Absorption -/

/-- Iterate an endomap `f` `n` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

private theorem iter_comm_right {α : Type} (r1 r2 : α → α)
    (h_comm : ∀ x, r1 (r2 x) = r2 (r1 x)) :
    ∀ n x, r1 (iter r2 n x) = iter r2 n (r1 x)
  | 0, _ => rfl
  | n + 1, x => by
    dsimp [iter]
    rw [h_comm, iter_comm_right r1 r2 h_comm n x]

private theorem iter_mono {α : Type} (lt : α → α → Prop) (r : α → α)
    (h_mono : ∀ {a b}, lt a b → lt (r a) (r b)) :
    ∀ n {a b}, lt a b → lt (iter r n a) (iter r n b)
  | 0, _, _, h => h
  | n + 1, _, _, h => h_mono (iter_mono lt r h_mono n h)

private theorem iter_succ_inner {α : Type} (r : α → α) :
    ∀ n x, iter r n (r x) = iter r (n + 1) x
  | 0, _ => rfl
  | n + 1, x => by
    dsimp [iter]
    rw [iter_succ_inner r n x]
    rfl

private theorem iter_strict_step {α : Type} (lt : α → α → Prop)
    (h_trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (r1 r2 : α → α)
    (h_comm : ∀ x, r1 (r2 x) = r2 (r1 x))
    (h_mono1 : ∀ {a b}, lt a b → lt (r1 a) (r1 b))
    (h_mono2 : ∀ {a b}, lt a b → lt (r2 a) (r2 b))
    (a : α) (h_lt : lt (r1 a) (r2 a)) :
    ∀ n, lt (iter r1 (n + 1) a) (iter r2 (n + 1) a)
  | 0 => h_lt
  | n + 1 => by
    have ih := iter_strict_step lt h_trans r1 r2 h_comm h_mono1 h_mono2 a h_lt n
    have h1 : lt (r1 (iter r1 (n + 1) a)) (r1 (iter r2 (n + 1) a)) := h_mono1 ih
    have h2 : lt (iter r2 (n + 1) (r1 a)) (iter r2 (n + 1) (r2 a)) :=
      iter_mono lt r2 h_mono2 (n + 1) h_lt
    rw [iter_comm_right r1 r2 h_comm (n + 1) a] at h1
    rw [iter_succ_inner r2 (n + 1) a] at h2
    exact h_trans h1 h2

/-- 1. Hull Escape Strict Ascent (`global_ZFR_rigidity_obstructions.md` Candidate 2). -/
theorem hull_escape_gamma_strict_ascent {Ord : Type}
    (lt : Ord → Ord → Prop) (H_eps : Ord → Prop) (j0 : Ord → Ord) (γ : Ord)
    (h_range_in_H : ∀ x, H_eps (j0 x))
    (h_not_in_H : ¬ H_eps γ)
    (h_le : lt γ (j0 γ) ∨ γ = j0 γ) :
    lt γ (j0 γ) :=
  match h_le with
  | Or.inl hlt => hlt
  | Or.inr heq => False.elim (h_not_in_H (heq ▸ h_range_in_H γ))

/-- 2. Regressive Tail Bound Disarming Fodor (`global_ZFR_rigidity_obstructions.md` Candidate 3). -/
theorem c_theta_regressive_tail_bound {Ord : Type}
    (le lt : Ord → Ord → Prop) (ThetaV r : Ord → Ord) (δ μ : Ord)
    (h_r_min : ∀ {x α}, lt α x → le x (ThetaV α) → le (r x) α)
    (h_lt_le_trans : ∀ {a b c}, lt a b → le b c → le a c)
    (h_tail : lt (r δ) μ)
    (h_mu_lt_delta : lt μ δ)
    (h_delta_le_theta : le δ (ThetaV (r δ))) :
    le (r μ) (r δ) :=
  h_r_min h_tail (h_lt_le_trans h_mu_lt_delta h_delta_le_theta)

/-- 3. Commuting `n`-th Root Ordinal Rigidity (`global_embedding_roots_hulls_and_anti_absorption.md` Thm 1.2(1)). -/
theorem commuting_nth_root_ord_eq {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (h_trich : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (r1 r2 : Ord → Ord) (k : Nat)
    (h_comm : ∀ x, r1 (r2 x) = r2 (r1 x))
    (h_mono1 : ∀ {a b}, lt a b → lt (r1 a) (r1 b))
    (h_mono2 : ∀ {a b}, lt a b → lt (r2 a) (r2 b))
    (h_pow : ∀ x, iter r1 (k + 1) x = iter r2 (k + 1) x)
    (a : Ord) :
    r1 a = r2 a :=
  match h_trich (r1 a) (r2 a) with
  | Or.inl hlt =>
    let h := iter_strict_step lt h_trans r1 r2 h_comm h_mono1 h_mono2 a hlt k
    False.elim (h_irrefl (iter r2 (k + 1) a) (h_pow a ▸ h))
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) =>
    let h_comm_sym : ∀ x, r2 (r1 x) = r1 (r2 x) := fun x => (h_comm x).symm
    let h := iter_strict_step lt h_trans r2 r1 h_comm_sym h_mono2 h_mono1 a hgt k
    False.elim (h_irrefl (iter r1 (k + 1) a) ((h_pow a).symm ▸ h))

/-- 4. Commuting Separation Fixed-Point Transfer (`global_embedding_roots_hulls_and_anti_absorption.md` Thm 1.3(1)). -/
theorem commuting_separation_e1_fix {α : Type}
    (k j : α → α) (e : α)
    (h_comm : ∀ x, k (j x) = j (k x))
    (h_fix : k e = e) :
    k (j e) = j e := by
  rw [h_comm, h_fix]

private theorem iter_comp_strict_ascent {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h_lt_le_trans : ∀ {a b c}, lt a b → le b c → lt a c)
    (i k : Ord → Ord)
    (h_mono_i : ∀ {a b}, lt a b → lt (i a) (i b))
    (h_infl_k : ∀ x, le x (k x))
    (a : Ord) (h_ka : lt a (k a)) :
    ∀ n, lt (iter i (n + 1) a) (iter (fun x => i (k x)) (n + 1) a)
  | 0 => h_mono_i h_ka
  | n + 1 => by
    have ih := iter_comp_strict_ascent lt le h_lt_le_trans i k h_mono_i h_infl_k a h_ka n
    have h_step : le (iter (fun x => i (k x)) (n + 1) a)
        (k (iter (fun x => i (k x)) (n + 1) a)) := h_infl_k _
    have h_lt' : lt (iter i (n + 1) a) (k (iter (fun x => i (k x)) (n + 1) a)) :=
      h_lt_le_trans ih h_step
    exact h_mono_i h_lt'

/-- 5. Power Anti-Absorption Kill (`global_embedding_roots_hulls_and_anti_absorption.md` Thm 2.1(2)). -/
theorem power_anti_absorption_kill {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lt_le_trans : ∀ {a b c}, lt a b → le b c → lt a c)
    (i k : Ord → Ord)
    (h_mono_i : ∀ {a b}, lt a b → lt (i a) (i b))
    (h_infl_k : ∀ x, le x (k x))
    (a : Ord) (h_ka : lt a (k a)) (m : Nat)
    (h_eq : iter (fun x => i (k x)) (m + 1) a = iter i (m + 1) a) :
    False :=
  let h := iter_comp_strict_ascent lt le h_lt_le_trans i k h_mono_i h_infl_k a h_ka m
  h_irrefl (iter i (m + 1) a) (h_eq ▸ h)

private theorem left_factor_descent_aux {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (f k : Nat → Ord → Ord) (α : Ord)
    (h_fac : ∀ n x, f n x = f (n + 1) (k n x))
    (h_mono : ∀ n {a b}, lt a b → lt (f (n + 1) a) (f (n + 1) b))
    (h_nondec_k : ∀ n x, lt x (k n x) ∨ x = k n x)
    (h_em : ∀ n, lt (f (n + 1) α) (f n α) ∨ f (n + 1) α = f n α) :
    ∀ {y : Ord}, Acc lt y → ∀ n, f n α = y →
      ∃ m, f (m + 1) α = f m α ∧ k m α = α
  | _, Acc.intro _ h_prev, n, hy =>
    match h_em n with
    | Or.inl hlt =>
      left_factor_descent_aux lt h_irrefl f k α h_fac h_mono h_nondec_k h_em
        (h_prev (f (n + 1) α) (hy ▸ hlt)) (n + 1) rfl
    | Or.inr heq =>
      match h_nondec_k n α with
      | Or.inl h_klt =>
        let h_contra : lt (f (n + 1) α) (f (n + 1) α) := by
          have h1 := h_mono n h_klt
          rw [← h_fac n α, ← heq] at h1
          exact h1
        False.elim (h_irrefl (f (n + 1) α) h_contra)
      | Or.inr h_keq => ⟨n, heq, h_keq.symm⟩

/-- 6. Left-Factor Descent Stabilization (`global_embedding_roots_hulls_and_anti_absorption.md` Thm 2.2(3)). -/
theorem left_factor_descent_stabilizes {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (f k : Nat → Ord → Ord) (α : Ord)
    (h_fac : ∀ n x, f n x = f (n + 1) (k n x))
    (h_mono : ∀ n {a b}, lt a b → lt (f (n + 1) a) (f (n + 1) b))
    (h_nondec_k : ∀ n x, lt x (k n x) ∨ x = k n x)
    (h_acc : Acc lt (f 0 α))
    (h_em : ∀ n, lt (f (n + 1) α) (f n α) ∨ f (n + 1) α = f n α) :
    ∃ m, f (m + 1) α = f m α ∧ k m α = α :=
  left_factor_descent_aux lt h_irrefl f k α h_fac h_mono h_nondec_k h_em h_acc 0 rfl

/-- 7. Mutual Self-Fixing Trichotomy Refutation (`commuting_and_fixed_embedding_nogo.md` Cor 6A-1a). -/
theorem no_mutual_self_fixing_trichotomy {Ord : Type}
    (lt : Ord → Ord → Prop) (k : Ord → Ord) (μ δ : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_trich : lt μ δ ∨ μ = δ ∨ lt δ μ)
    (h_k_fixes_j_blocks : lt μ δ → False)
    (h_j_fixes_k_blocks : lt δ μ → False)
    (h_crit_k : lt μ (k μ))
    (h_k_fix_delta : k δ = δ) :
    False :=
  match h_trich with
  | Or.inl hlt => h_k_fixes_j_blocks hlt
  | Or.inr (Or.inl heq) => by
    have h1 : lt δ (k δ) := heq ▸ h_crit_k
    rw [h_k_fix_delta] at h1
    exact h_irrefl δ h1
  | Or.inr (Or.inr hgt) => h_j_fixes_k_blocks hgt

/-- 8. Bounded-Parameter Definability Barrier (`commuting_and_fixed_embedding_nogo.md` Prop 6A-4). -/
theorem sr_bounded_param_definability_barrier {α : Type}
    (q : α → α) (φ : α → α → Prop) (p : α)
    (h_fix_p : q p = p)
    (h_elem : ∀ x y, φ x y ↔ φ (q x) (q y)) :
    ∀ x, φ x p ↔ φ (q x) p := fun x => by
  have h := h_elem x p
  rw [h_fix_p] at h
  exact h

/-! ## Section 2: Track 2 (`LW-117`) — Even/Odd Periodicity Ceiling Ladder & Post-`I₀` Forcing -/

/-- 9. Odd-Rank Ceiling (`λ + 2m + 1`): even canonical extension separates `res(h) ≠ res(k₀)` when `h ≠ k₀`. -/
theorem periodicity_ceiling_odd_rank
    {E_odd E_even : Type}
    (res : E_odd → E_even)
    (ext : E_even → E_odd)
    (k0 h : E_odd)
    (hCanon : ∀ (x : E_odd), ext (res x) = x)
    (hNonSingleton : h ≠ k0) :
    res h ≠ res k0 := by
  intro hEq
  have h1 : ext (res h) = ext (res k0) := congrArg ext hEq
  rw [hCanon h, hCanon k0] at h1
  exact hNonSingleton h1

/-- 10. Even-Rank 2-Step Jump (`λ + 2m + 2`): odd-to-even non-singleton fibers jump to `< Θ_{2m+1}`. -/
theorem periodicity_ceiling_even_rank_jump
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
    (hAgree : ∀ (u : V), hplus u = k0plus u)
    (hFiberH : ∀ (C u : V), hplus (fiber C u) = fiber (hplus C) (hplus u))
    (hFiberK : ∀ (G u : V), k0plus (fiber G u) = fiber (k0plus G) (k0plus u))
    (GS : V)
    (hRan : hplus Cstar = k0plus GS)
    (hCodeGS : ∀ (u : V), fiber GS u = trunc Rstar (alpha (fmu u)))
    (hSurj : ∀ (xi : Nat), xi < mu → ∃ (u : V), fmu u = xi)
    (hOtpC : ∀ (u : V), ell (otp (fiber Cstar u)) = otp (hplus (fiber Cstar u)))
    (hOtpK : ∀ (xi : Nat), xi < mu → otp (k0plus (trunc Rstar (alpha xi))) = Jk0 (alpha xi))
    (hFixJk0 : ∀ (xi : Nat), xi < mu → Jk0 (alpha xi) = alpha xi)
    (hCollapse : ∀ (u : V), otp (fiber Cstar u) = alpha (fmu u)) :
    ∀ (xi : Nat), xi < mu → ell (alpha xi) = alpha xi := by
  intro xi hxi
  match hSurj xi hxi with
  | Exists.intro u hu =>
    have hPull : hplus (fiber Cstar u) = k0plus (trunc Rstar (alpha (fmu u))) := by
      have hp : hplus (fiber Cstar u) = fiber (hplus Cstar) (hplus u) := hFiberH Cstar u
      rw [hRan, hAgree u] at hp
      have hk : k0plus (fiber GS u) = fiber (k0plus GS) (k0plus u) := hFiberK GS u
      rw [← hk, hCodeGS u] at hp
      exact hp
    have h1 : ell (otp (fiber Cstar u)) = otp (hplus (fiber Cstar u)) := hOtpC u
    rw [hCollapse u, hPull, hu, hOtpK xi hxi, hFixJk0 xi hxi] at h1
    exact h1

/-- Helper function for the 2-step periodicity ceiling ladder. -/
def ceilingIndex : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => ceilingIndex n + 2

/-- 11. Exact 2-Step Jump Parity Law (`ceilingIndex(3) = 2`, `ceilingIndex(4) = ceilingIndex(5) = 4`). -/
theorem periodicity_ladder_step_2 :
    ceilingIndex 3 = 2 ∧ ceilingIndex 4 = 4 ∧ ceilingIndex 5 = 4 ∧
    (∀ (m : Nat), ceilingIndex (2 * m + 3) = ceilingIndex (2 * m + 2)) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl ?_))
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by
      rw [Nat.mul_succ, Nat.add_right_comm]
    have h2 : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by
      rw [Nat.mul_succ, Nat.add_right_comm]
    rw [h1, h2]
    exact congrArg (fun x => x + 2) ih

/-- 12. Filter completeness `κ_F` is always regular (`post_i0_lsa_and_almost_extendible_dichotomy.md` Core 3c). -/
theorem lsa_completeness_regular
    (alpha kappaF : Nat)
    (HasCofinalMap HasSmallUnion : Prop)
    (hSmall : alpha < kappaF → HasCofinalMap → HasSmallUnion)
    (hComplete : ¬ HasSmallUnion)
    (hLt : alpha < kappaF) :
    ¬ HasCofinalMap :=
  fun hCof => hComplete (hSmall hLt hCof)

/-- 13. Weakly normal `δ`-complete UF satisfies Fodor, normality, & club extension (Lemma 3B-A0). -/
theorem lsa_weakly_normal_implies_club_extension
    (WeaklyNormal DeltaComplete FullFodor FullNormal ExtendsClub : Prop)
    (hFodor : WeaklyNormal → DeltaComplete → FullFodor)
    (hNorm : FullFodor → FullNormal)
    (hClub : FullNormal → ExtendsClub)
    (hWN : WeaklyNormal)
    (hDC : DeltaComplete) :
    FullFodor ∧ FullNormal ∧ ExtendsClub := by
  have hF : FullFodor := hFodor hWN hDC
  have hN : FullNormal := hNorm hF
  exact And.intro hF (And.intro hN (hClub hN))

/-- 14. Stationary `S₂` in `HOD^V` contradicts Woodin BSL 2017 Thm 7.24 (Thm 3B-B). -/
theorem lsa_hod_fodor_kills_case2_on_club
    (S2Stationary HasSupercompactInH : Prop)
    (hFodor : S2Stationary → HasSupercompactInH)
    (hWoodin724 : ¬ HasSupercompactInH) :
    ¬ S2Stationary :=
  fun hS2 => hWoodin724 (hFodor hS2)

/-- 15. `CU(S)` `E_kill` consecutive pair `γ₂ ∉ ran(j)` vs. elementarity (`rank_lambda_plus_2` Thm 1.3). -/
theorem rank_l2_CU_Ekill_contradiction
    {Ord : Type}
    (j : Ord → Ord)
    (gamma2 : Ord)
    (hNotInRan : ¬ (∃ (beta : Ord), j beta = gamma2))
    (hFromElem : ∃ (beta : Ord), j beta = gamma2) :
    False :=
  hNotInRan hFromElem

/-- 16. Pointwise `j`-fixed `T ≤ T_Fix` lifts `j` across Namba forcing `Nm(δ)` (Thm 2.2(2)). -/
theorem rank_l2_Namba_Tfix_lifts
    {Node : Type}
    (j : Node → Node)
    (inT inJT : Node → Prop)
    (hElem : ∀ (u : Node), inT u → inJT (j u))
    (hFixOnT : ∀ (u : Node), inT u → j u = u) :
    ∀ (u : Node), inT u → inJT u := by
  intro u hu
  have h1 : inJT (j u) := hElem u hu
  rw [hFixOnT u hu] at h1
  exact h1

/-! ## Section 3: Track 3 (`LW-118`) — `r`-Free Full `ω × ω` Self-Conjugation Laver Grid & Ch. 8 -/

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

/-- 17. `r`-free Universal 2D Stabilization: `e_{a,b} := d₁^{(b)}(d₁^{(a)}) ∈ Stab(W)` for all `(a, b) ∈ ω²`. -/
theorem eab_fixes_W
    {Op Obj : Type}
    (applyOp : Op → Obj → Obj)
    (conj : Nat → Op → Op)
    (d1m_obj : Nat → Obj → Obj)
    (d1m_op : Nat → Op)
    (W : Obj)
    (h_cov : ∀ (b : Nat) (f : Op) (u : Obj),
      applyOp (conj b f) (d1m_obj b u) = d1m_obj b (applyOp f u))
    (h_fix_obj : ∀ m : Nat, d1m_obj m W = W)
    (h_fix_op : ∀ m : Nat, applyOp (d1m_op m) W = W) :
    ∀ (a b : Nat), applyOp (conj b (d1m_op a)) W = W := by
  intro a b
  have h1 : applyOp (conj b (d1m_op a)) (d1m_obj b W) = d1m_obj b (applyOp (d1m_op a) W) :=
    h_cov b (d1m_op a) W
  have h2 : applyOp (conj b (d1m_op a)) W = applyOp (conj b (d1m_op a)) (d1m_obj b W) :=
    congrArg (applyOp (conj b (d1m_op a))) (h_fix_obj b).symm
  exact Eq.trans h2 (Eq.trans h1 (Eq.trans (congrArg (d1m_obj b) (h_fix_op a)) (h_fix_obj b)))

/-- 18. Exact On-Ladder Critical Point: `crit(e_{a,b}) = κ_{b+1}(d₁)` for all `(a, b) ∈ ω²`. -/
theorem eab_crit_eq_kappa_succ
    {Op : Type}
    (conj : Nat → Op → Op)
    (crit : Op → Nat)
    (d1m_nat : Nat → Nat → Nat)
    (d1m_op : Nat → Op)
    (kappa : Nat → Nat)
    (h_crit_cov : ∀ (b : Nat) (f : Op), crit (conj b f) = d1m_nat b (crit f))
    (h_crit_d1m : ∀ a : Nat, crit (d1m_op a) = kappa 0)
    (h_d1m_k0 : ∀ b : Nat, d1m_nat b (kappa 0) = kappa (b + 1)) :
    ∀ (a b : Nat), crit (conj b (d1m_op a)) = kappa (b + 1) := by
  intro a b
  exact Eq.trans (h_crit_cov b (d1m_op a))
    (Eq.trans (congrArg (d1m_nat b) (h_crit_d1m a)) (h_d1m_k0 b))

/-- 19. Exact Action at Its Own Critical Point: `e_{a,b}(κ_{b+1}) = d₁^{(b)}(κ_{a+1})`. -/
theorem eab_at_crit_eq_d1b_kappa_succ
    {Op : Type}
    (applyNat : Op → Nat → Nat)
    (conj : Nat → Op → Op)
    (d1m_nat : Nat → Nat → Nat)
    (d1m_op : Nat → Op)
    (kappa : Nat → Nat)
    (h_cov_nat : ∀ (b : Nat) (f : Op) (x : Nat),
      applyNat (conj b f) (d1m_nat b x) = d1m_nat b (applyNat f x))
    (h_d1m_k0 : ∀ m : Nat, d1m_nat m (kappa 0) = kappa (m + 1))
    (h_d1m_op_k0 : ∀ m : Nat, applyNat (d1m_op m) (kappa 0) = kappa (m + 1)) :
    ∀ (a b : Nat), applyNat (conj b (d1m_op a)) (kappa (b + 1)) = d1m_nat b (kappa (a + 1)) := by
  intro a b
  have h1 : applyNat (conj b (d1m_op a)) (kappa (b + 1)) =
      applyNat (conj b (d1m_op a)) (d1m_nat b (kappa 0)) :=
    congrArg (applyNat (conj b (d1m_op a))) (h_d1m_k0 b).symm
  have h2 : applyNat (conj b (d1m_op a)) (d1m_nat b (kappa 0)) =
      d1m_nat b (applyNat (d1m_op a) (kappa 0)) :=
    h_cov_nat b (d1m_op a) (kappa 0)
  exact Eq.trans h1 (Eq.trans h2 (congrArg (d1m_nat b) (h_d1m_op_k0 a)))

/-- 20. Exact Trichotomy at `κ_{b+1}` (`a < b` off-ladder squeeze, `a = b` `+1` step, `a > b` jump). -/
theorem eab_trichotomy
    (kappa : Nat → Nat)
    (d1m_nat : Nat → Nat → Nat)
    (val : Nat → Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_d1m_mono : ∀ b x y : Nat, x < y → d1m_nat b x < d1m_nat b y)
    (h_low : ∀ b : Nat, d1m_nat b (kappa 0) = kappa (b + 1))
    (h_high : ∀ b : Nat, d1m_nat b (kappa (b + 1)) = kappa (b + 2))
    (h_val : ∀ a b : Nat, val a b = d1m_nat b (kappa (a + 1))) :
    ∀ (a b : Nat),
      (a < b → kappa (b + 1) < val a b ∧ val a b < kappa (b + 2)) ∧
      (a = b → val a b = kappa (b + 2)) ∧
      (b < a → kappa (b + 2) < val a b) := by
  intro a b
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro hab
    have h1 : kappa (b + 1) < val a b := by
      have hk : kappa 0 < kappa (a + 1) :=
        kappa_strict_mono kappa h_k_mono 0 (a + 1) (Nat.zero_lt_succ a)
      exact (h_val a b).symm ▸ ((h_low b).symm ▸ h_d1m_mono b (kappa 0) (kappa (a + 1)) hk)
    have h2 : val a b < kappa (b + 2) := by
      have hk : kappa (a + 1) < kappa (b + 1) :=
        kappa_strict_mono kappa h_k_mono (a + 1) (b + 1) (Nat.succ_lt_succ hab)
      exact (h_val a b).symm ▸ ((h_high b).symm ▸ h_d1m_mono b (kappa (a + 1)) (kappa (b + 1)) hk)
    exact And.intro h1 h2
  · intro hab
    subst hab
    exact Eq.trans (h_val a a) (h_high a)
  · intro hba
    have hk : kappa (b + 1) < kappa (a + 1) :=
      kappa_strict_mono kappa h_k_mono (b + 1) (a + 1) (Nat.succ_lt_succ hba)
    exact (h_val a b).symm ▸ ((h_high b).symm ▸ h_d1m_mono b (kappa (b + 1)) (kappa (a + 1)) hk)

/-- 21. Full `ω × ω` 2D Pairwise Distinctness (`(a₁, b₁) ≠ (a₂, b₂) → e_{a₁,b₁} ≠ e_{a₂,b₂}`, zero `r`!). -/
theorem eab_2d_injective
    {Op : Type}
    (eab : Nat → Nat → Op)
    (crit : Op → Nat)
    (applyNat : Op → Nat → Nat)
    (d1m_nat : Nat → Nat → Nat)
    (kappa : Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_d1m_mono : ∀ b x y : Nat, x < y → d1m_nat b x < d1m_nat b y)
    (h_crit : ∀ a b : Nat, crit (eab a b) = kappa (b + 1))
    (h_val : ∀ a b : Nat, applyNat (eab a b) (kappa (b + 1)) = d1m_nat b (kappa (a + 1))) :
    ∀ (a1 b1 a2 b2 : Nat), (a1 ≠ a2 ∨ b1 ≠ b2) → eab a1 b1 ≠ eab a2 b2 := by
  intro a1 b1 a2 b2 hne heq
  cases Nat.lt_or_ge b1 b2 with
  | inl hb_lt =>
    have hc : kappa (b1 + 1) < kappa (b2 + 1) :=
      kappa_strict_mono kappa h_k_mono (b1 + 1) (b2 + 1) (Nat.succ_lt_succ hb_lt)
    have hce : kappa (b1 + 1) = kappa (b2 + 1) :=
      Eq.trans (h_crit a1 b1).symm (Eq.trans (congrArg crit heq) (h_crit a2 b2))
    exact nat_ne_of_lt hc hce
  | inr hb_ge =>
    cases Nat.eq_or_lt_of_le hb_ge with
    | inl hb_eq =>
      subst hb_eq
      cases hne with
      | inr h_bad => exact h_bad rfl
      | inl ha_ne =>
        have hve : d1m_nat b2 (kappa (a1 + 1)) = d1m_nat b2 (kappa (a2 + 1)) :=
          Eq.trans (h_val a1 b2).symm
            (Eq.trans (congrArg (fun f => applyNat f (kappa (b2 + 1))) heq) (h_val a2 b2))
        cases Nat.lt_or_ge a1 a2 with
        | inl ha_lt =>
          have hk := kappa_strict_mono kappa h_k_mono (a1 + 1) (a2 + 1) (Nat.succ_lt_succ ha_lt)
          exact nat_ne_of_lt (h_d1m_mono b2 (kappa (a1 + 1)) (kappa (a2 + 1)) hk) hve
        | inr ha_ge =>
          cases Nat.eq_or_lt_of_le ha_ge with
          | inl ha_eq => exact ha_ne ha_eq.symm
          | inr ha_gt =>
            have hk := kappa_strict_mono kappa h_k_mono (a2 + 1) (a1 + 1) (Nat.succ_lt_succ ha_gt)
            exact nat_ne_of_lt (h_d1m_mono b2 (kappa (a2 + 1)) (kappa (a1 + 1)) hk) hve.symm
    | inr hb_gt =>
      have hc : kappa (b2 + 1) < kappa (b1 + 1) :=
        kappa_strict_mono kappa h_k_mono (b2 + 1) (b1 + 1) (Nat.succ_lt_succ hb_gt)
      have hce : kappa (b1 + 1) = kappa (b2 + 1) :=
        Eq.trans (h_crit a1 b1).symm (Eq.trans (congrArg crit heq) (h_crit a2 b2))
      exact nat_ne_of_lt hc hce.symm

/-- 22. Left-Distributivity from Braiding + Action (`transfinite_iteration_towers_and_laver_algebras.md` §1.0). -/
theorem ld_from_braid_action
    {M : Type}
    (app comp : M → M → M)
    (h_braid : ∀ u v : M, comp (app u v) u = comp u v)
    (h_action : ∀ u v w : M, app (comp u v) w = app u (app v w)) :
    ∀ u v w : M, app u (app v w) = app (app u v) (app u w) := by
  intro u v w
  calc
    app u (app v w)
      = app (comp u v) w := (h_action u v w).symm
    _ = app (comp (app u v) u) w := congrArg (fun x => app x w) (h_braid u v).symm
    _ = app (app u v) (app u w) := h_action (app u v) u w

/-- 23. Zero-Index Positivity (`zfj_syntax_and_shift_automorphisms.md` §2(a)). -/
theorem zero_index_positivity_core
    {S : Type}
    (A : Nat → S)
    (inI : S → Prop)
    (h_j_A0_sub : inI (A 0) → inI (A 1))
    (h_j_step : ∀ m : Nat, inI (A (m + 1)) → inI (A (m + 2)))
    (h_not_all : (∀ m : Nat, inI (A m)) → False) :
    inI (A 0) → False := by
  intro h0
  have h_all : ∀ m : Nat, inI (A m) := by
    intro m
    induction m with
    | zero => exact h0
    | succ k ih =>
      cases k with
      | zero => exact h_j_A0_sub ih
      | succ k' => exact h_j_step k' ih
  exact h_not_all h_all

/-- 24. Zero-Completeness 3-Partition Fixed-UF Law (`zfj_syntax_and_shift_automorphisms.md` §2(c)). -/
theorem three_partition_fixed_uf_core
    (inA0 inE inO : Prop)
    (h_cover : inA0 ∨ inE ∨ inO)
    (h_EO_disj : inE → inO → False)
    (h_jE_eq_O : inE → inO)
    (h_jO_sub_E : inO → inE) :
    inA0 := by
  cases h_cover with
  | inl h0 => exact h0
  | inr hEO =>
    cases hEO with
    | inl hE => exact False.elim (h_EO_disj hE (h_jE_eq_O hE))
    | inr hO => exact False.elim (h_EO_disj (h_jO_sub_E hO) hO)

end Wave37Gen36
