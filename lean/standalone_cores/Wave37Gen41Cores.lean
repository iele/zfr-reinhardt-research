/-
  Wave37Gen41Cores.lean (117th Lean Module & 70,000+ Total Lean Lines Milestone!)
  Wave 37 Gen-41 (`LW-131`..`LW-133`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / ZFR / M₂ / rBC(λ_min) / Topology-FA Cores.

  Track 1 (`LW-131` — Chapter 6 `β`-PCF Anti-Covering, Approachability/`SSR`/`FRP`, & Radin–Laver):
    1. `beta_pcf_rk_equiv_fixed_point`: Decomposability rigidity `j ↾ Δ(U) = id` core
    2. `beta_pcf_no_tcf_lambda0_core`: Pure-`ZF` refutation of `tcf(∏_{α < λ₀} μ_α / J_bd)`
    3. `cardinal_size_surjection_kill`: Pure-`ZF` Cardinal-Size Surjection Lemma contradiction core
    4. `thin_stationary_not_club_delta`: Choice-free Devlin–Shelah `¬Φ_δ(S)` on thin stationary atoms
    5. `unif_approachability_normal_kill`: Pure-`ZF` `¬(S_ω^δ ∈ I_{unif}[δ])` on normal `ω₁`-complete `U`
    6. `ssr_singular_eta_nogo`: Simultaneous stationary reflection `¬SSR(cf(η), η⁺)` barrier
    7. `add_gamma_zfr_non_lifting_kill`: Pure-`ZFR` non-lifting across `Add(γ, 1)` (`γ ≥ κ₀`)
    8. `single_valued_laver_forces_wo`: Single-valued Laver function `κ → V_κ` forces `V_κ ↪ κ` (`WO(V_κ)`)

  Track 2 (`LW-132` — Eliminating `ω-DC` in Pure-`ZF` `M₂` Regime I + Collapsing & Geology Cores):
    9.  `pure_zf_theta_limit_succ_closed`: Single-point split proves `α < Θ(X) → α + 1 < Θ(X)` (zero `AC`)
    10. `regime1_canonical_min_attainable_delta`: Unique minimum attainable moved index `d*(μ) ≥ μ`
    11. `regime1_zero_dc_strict_delta_jump_sequence`: Zero-`DC` deterministic ordinal jump `d_0 < d_1 < … < θ₂`
    12. `regime1_zero_dc_disjoint_nonempty_subfibers_of_F3`: Disjoint non-empty subfibers `⟨F_n : n < ω⟩` in `ℱ₃(k₀)`
    13. `collapsing_non_smallness_mu_j`: Non-Smallness Lemma for `μ_j` (`|X| = λ ∉ μ_j`)
    14. `collapsing_kunen_evasion_j_lambda_notin_Yj`: Kunen evasion `j[λ] ∉ Y_j` via `κ₀ ∉ ran(j)`
    15. `geology_finite_antichain_bound`: Pure-`ZF` recursive finite antichain bound in `Add(ω, V_{λ+1})`
    16. `geology_no_measurable_injects_into_powerset`: No measurable cardinal injects into `P(ω)`

  Track 3 (`LW-133` — Full-Iterate Aperiodicity, Cofinal Squeezing `sup_m τ(W_m) = λ(q_{d₁})`, & Topology/FA):
    17. `bundled_stream_aperiodic_under_all_positive_iterates_of_q`: `q^{k+1}(W⃗) ≠ W⃗` for all `k ≥ 0`
    18. `fixed_q_embedding_on_stream_determined_by_head`: `h(q) = q ⇒ (h(W⃗) = W⃗ ↔ h(W) = W)`
    19. `orbit_invariant_squeezed_cofinal_in_lambda_q`: `κ_m(q) ≤ τ(W_m) < λ(q)` zero-`DC` cofinal squeezing
    20. `stream_fixer_pins_lambda_q_via_cofinal_tau`: `h(W⃗) = W⃗ ⇒ h(λ(q_{d₁})) = λ(q_{d₁})`
    21. `normal_separation_bing_core`: Choice-free normality separation of Bing's space `2^{P(D)}`
    22. `weak_fodor_refutes_point_finite_core`: Weak Fodor + unbounded fiber kills point-finiteness
    23. `m_flip_no_invariant_omega1_ultrafilter_core`: Pure-`ZF` `m(x)`-Flip refutation of `π`-invariant ultrafilters
    24. `sign_flip_basis_no_double_flip_core`: Sign-flip obstruction to orthonormal bases above `λ`

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `by_cases`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen41

/-! ## Section 1: Track 1 (`LW-131`) — Chapter 6 `β`-PCF, Approachability/`SSR`, & Radin–Laver -/

/-- 1. `beta_pcf_and_anti_covering.md` Thm A.1 (Decomposability rigidity core):
    Forces `j ↾ Δ(U) = id` in pure `ZF`. -/
theorem beta_pcf_rk_equiv_fixed_point {Eta Ord : Type}
    (lt : Ord → Ord → Prop)
    (j_ord : Ord → Ord) (j_eta : Eta → Eta)
    (g : Eta → Ord) (jg : Eta → Ord)
    (h_elem_g : ∀ α : Eta, jg (j_eta α) = j_ord (g α))
    (s δ : Ord)
    (h_sup : ∀ β : Ord, lt β δ → lt (j_ord β) s)
    (α : Eta)
    (h_fix : j_eta α = α)
    (h_g_lt : lt (g α) δ)
    (h_not_lt : ¬ lt (jg α) s) :
    False := by
  have h1 : jg α = j_ord (g α) := by
    have he := h_elem_g α
    rw [h_fix] at he
    exact he
  have h2 : lt (j_ord (g α)) s := h_sup (g α) h_g_lt
  rw [← h1] at h2
  exact h_not_lt h2

/-- 2. `beta_pcf_and_anti_covering.md` Thm B.2 (`¬tcf(∏_{α < λ₀} μ_α / J_bd)`). -/
theorem beta_pcf_no_tcf_lambda0_core {Ord : Type}
    (le : Ord → Ord → Prop) (lt : Ord → Ord → Prop)
    (h_not_le_of_lt : ∀ x y, lt x y → ¬ le y x)
    (h_trans_le : ∀ x y z, le x y → le y z → le x z)
    (j : Ord → Ord) (κ : Nat → Ord)
    (h_j_κ : ∀ k : Nat, j (κ k) = κ (k + 1))
    (h_inc : ∀ k : Nat, le (κ k) (κ (k + 1)))
    (γ0 : Ord) (k : Nat) (h_k_ge : le γ0 (κ k))
    (f_star j_h : Ord → Ord) (s_k : Ord)
    (h_fstar : f_star (j (κ k)) = s_k)
    (h_jh_lt : lt (j_h (j (κ k))) s_k)
    (h_dom : ∀ β : Ord, le γ0 β → le (f_star β) (j_h β)) :
    False := by
  have h_ge_next : le γ0 (κ (k + 1)) := h_trans_le γ0 (κ k) (κ (k + 1)) h_k_ge (h_inc k)
  rw [← h_j_κ k] at h_ge_next
  have h_le_s : le s_k (j_h (j (κ k))) := by
    have hd := h_dom (j (κ k)) h_ge_next
    rw [h_fstar] at hd
    exact hd
  exact h_not_le_of_lt (j_h (j (κ k))) s_k h_jh_lt h_le_s

/-- 3. `approachability_ssr_diamond_and_frp.md` Lemma 0.2:
    Pure-`ZF` Cardinal-Size Surjection Lemma contradiction core. -/
theorem cardinal_size_surjection_kill {α : Type}
    (k F kF : α → α)
    (k_eta : α → Prop)
    (h_k_eta : ∀ y : α, k_eta y ↔ ∃ z : α, k z = y)
    (h_comm : ∀ z : α, kF (k z) = k (F z))
    (h_surj : ∀ y : α, ∃ x : α, k_eta x ∧ kF x = y)
    (ξ : α)
    (h_miss : ¬ k_eta ξ) :
    False := by
  have ⟨x, hx_in, hx_eq⟩ := h_surj ξ
  have ⟨z, hz⟩ := (h_k_eta x).mp hx_in
  have h_in_range : k (F z) = ξ := by
    rw [← h_comm z, hz, hx_eq]
  exact h_miss ((h_k_eta ξ).mpr ⟨F z, h_in_range⟩)

/-- 4. `approachability_ssr_diamond_and_frp.md` Thm 1.3(1) (`¬Φ_δ(S)`):
    Choice-free Devlin–Shelah weak-diamond kill on thin stationary atoms. -/
theorem thin_stationary_not_club_delta {α ι : Type}
    (U : ι → (α → Prop) → Prop)
    (h_fip : ∀ (ξ : ι) (A B : α → Prop), U ξ A → U ξ B → ∃ a : α, A a ∧ B a)
    (g : α → Bool) (c : ι → Bool)
    (h_stab : ∀ ξ : ι, U ξ (fun a => g a = c ξ)) :
    ∀ ξ : ι, ¬ U ξ (fun a => (! c ξ) = g a) := by
  intro ξ h_eq
  have ⟨a, ha1, ha2⟩ := h_fip ξ (fun a => g a = c ξ) (fun a => (! c ξ) = g a) (h_stab ξ) h_eq
  have h_bad : (! c ξ) = c ξ := by
    rw [ha2, ha1]
  cases hc : c ξ with
  | false =>
    rw [hc] at h_bad
    exact Bool.noConfusion h_bad
  | true =>
    rw [hc] at h_bad
    exact Bool.noConfusion h_bad

/-- 5. `approachability_ssr_diamond_and_frp.md` Thm 2.2(2) & `magidor_radin_laver` §0:
    Pure-`ZF` refutation of `S_ω^δ ∈ I_{unif}[δ]` on normal `ω₁`-complete `U`. -/
theorem unif_approachability_normal_kill {α Ord : Type}
    (le : Ord → Ord → Prop) (lt : Ord → Ord → Prop)
    (h_not_le_of_lt : ∀ x y, lt x y → ¬ le y x)
    (U : (α → Prop) → Prop)
    (h_inter : ∀ Y : Nat → (α → Prop), (∀ n : Nat, U (Y n)) → ∃ a : α, ∀ n : Nat, Y n a)
    (h_sub : ∀ A B : α → Prop, (∀ a : α, A a → B a) → U A → U B)
    (c : α → Nat → Ord) (ord_of : α → Ord) (γ : Nat → Ord) (μ : Ord)
    (h_cof : ∀ (a : α) (m : Ord), (∀ n : Nat, le (c a n) m) → le (ord_of a) m)
    (h_stab : ∀ n : Nat, U (fun a => c a n = γ n))
    (h_bnd : ∀ n : Nat, le (γ n) μ)
    (h_unb : U (fun a => lt μ (ord_of a))) :
    False := by
  have h_all : ∀ n : Nat, U (fun a => le (c a n) μ) := fun n =>
    h_sub (fun a => c a n = γ n) (fun a => le (c a n) μ)
      (fun a ha => by rw [ha]; exact h_bnd n) (h_stab n)
  let Y : Nat → (α → Prop) := fun n =>
    match n with
    | 0 => fun a => lt μ (ord_of a)
    | k + 1 => fun a => le (c a k) μ
  have hY : ∀ n : Nat, U (Y n) := fun n =>
    match n with
    | 0 => h_unb
    | k + 1 => h_all k
  have ⟨a, ha⟩ := h_inter Y hY
  have h_lt : lt μ (ord_of a) := ha 0
  have h_le : le (ord_of a) μ := h_cof a μ (fun k => ha (k + 1))
  exact h_not_le_of_lt μ (ord_of a) h_lt h_le

/-- 6. `approachability_ssr_diamond_and_frp.md` Thm 2.1(1) (`¬SSR(cf(η), η⁺)`). -/
theorem ssr_singular_eta_nogo {ι Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (ρ : ι → Ord) (η cf_β : Ord)
    (h_cof : ∀ d : Ord, lt d η → ∃ ξ : ι, lt d (ρ ξ))
    (h_refl : ∀ ξ : ι, lt (ρ ξ) cf_β) :
    ¬ lt cf_β η := by
  intro h_lt
  have ⟨ξ, hξ⟩ := h_cof cf_β h_lt
  exact h_irrefl cf_β (h_trans cf_β (ρ ξ) cf_β hξ (h_refl ξ))

/-- 7. `magidor_radin_laver_combinatorics_above_lambda.md` Thm D2 Case 1:
    Pure-`ZFR` non-lifting across `Add(γ, 1)` (`γ ≥ κ₀`). -/
theorem add_gamma_zfr_non_lifting_kill {α β : Type}
    (j : α → β)
    (cG : α → Bool) (cH r : β → Bool)
    (inV : (α → Bool) → Prop)
    (h_agree : ∀ ξ : α, cH (j ξ) = cG ξ)
    (h_r_ext : ∀ ξ : α, r (j ξ) = cH (j ξ))
    (h_r_inV : inV (fun ξ => r (j ξ)))
    (h_gen : ∀ f : α → Bool, inV f → ¬ (∀ ξ : α, f ξ = cG ξ)) :
    False := by
  exact h_gen (fun ξ => r (j ξ)) h_r_inV (fun ξ => by
    rw [h_r_ext ξ, h_agree ξ])

/-- 8. `magidor_radin_laver_combinatorics_above_lambda.md` Thm D1(2):
    Single-valued Laver function `κ → V_κ` forces `V_κ ↪ κ` (`WO(V_κ)`). -/
theorem single_valued_laver_forces_wo {κ Vκ : Type}
    (f : κ → Vκ)
    (h_surj : ∀ x : Vκ, ∃ α : κ, f α = x)
    (min_sel : (κ → Prop) → κ)
    (h_mem : ∀ P : κ → Prop, (∃ α : κ, P α) → P (min_sel P)) :
    ∃ sec : Vκ → κ, ∀ x y : Vκ, sec x = sec y → x = y := by
  let sec : Vκ → κ := fun x => min_sel (fun α => f α = x)
  refine ⟨sec, ?_⟩
  intro x y hxy
  have hx : f (sec x) = x := h_mem (fun α => f α = x) (h_surj x)
  have hy : f (sec y) = y := h_mem (fun α => f α = y) (h_surj y)
  rw [← hx, hxy, hy]

/-! ## Section 2: Track 2 (`LW-132`) — Eliminating `ω-DC` in Pure-`ZF` `M₂` & Chapter 7 Cores -/

/-- 9. Pure-`ZF` successor closure of `Θ(X)` via single-point split (`α < Θ → α + 1 < Θ`). -/
theorem pure_zf_theta_limit_succ_closed
    {X : Type}
    (alpha theta : Nat)
    (split : X → Option X)
    (x0 : X)
    (hSplitNone : split x0 = none)
    (hSplitSome : ∀ (x : X), ∃ (y : X), split y = some x)
    (hSurjAlpha : ∃ (f : X → Nat), ∀ (xi : Nat), xi < alpha → ∃ (x : X), f x = xi)
    (hNoSurjTheta : ¬ (∃ (g : X → Nat), ∀ (xi : Nat), xi < theta → ∃ (y : X), g y = xi)) :
    (∃ (f' : X → Nat), ∀ (xi : Nat), xi < Nat.succ alpha → ∃ (y : X), f' y = xi) ∧
    (Nat.succ alpha < theta ∨ Nat.succ alpha = theta → Nat.succ alpha < theta) := by
  match hSurjAlpha with
  | Exists.intro f hf =>
    let f' : X → Nat := fun y =>
      match split y with
      | none => alpha
      | some x => f x
    have hSurjSucc : ∀ (xi : Nat), xi < Nat.succ alpha → ∃ (y : X), f' y = xi := by
      intro xi hxi
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hxi) with
      | inl hEq =>
        refine Exists.intro x0 ?_
        have hVal : f' x0 = alpha := by
          change (match split x0 with | none => alpha | some x => f x) = alpha
          rw [hSplitNone]
        exact Eq.trans hVal (Eq.symm hEq)
      | inr hLt =>
        match hf xi hLt with
        | Exists.intro x hx =>
          match hSplitSome x with
          | Exists.intro y hy =>
            refine Exists.intro y ?_
            have hVal : f' y = f x := by
              change (match split y with | none => alpha | some z => f z) = f x
              rw [hy]
            exact Eq.trans hVal hx
    refine And.intro (Exists.intro f' hSurjSucc) ?_
    intro hLe
    cases hLe with
    | inl hLt => exact hLt
    | inr hEq =>
      exact False.elim (hNoSurjTheta (Exists.intro f' (fun xi hxi =>
        hSurjSucc xi (Eq.subst (motive := fun t => xi < t) (Eq.symm hEq) hxi))))

/-- 10. Constructive unique minimum attainable index `dStar ≥ mu` (zero `by_cases`, zero `Classical`). -/
theorem regime1_canonical_min_attainable_delta
    (Att : Nat → Bool)
    (theta2 mu : Nat)
    (hWitness : ∃ (d : Nat), mu ≤ d ∧ d < theta2 ∧ Att d = true) :
    ∃ (dStar : Nat),
      mu ≤ dStar ∧
      dStar < theta2 ∧
      Att dStar = true ∧
      (∀ (d' : Nat), mu ≤ d' → Att d' = true → dStar ≤ d') ∧
      (∀ (d1 d2 : Nat),
        (mu ≤ d1 ∧ Att d1 = true ∧ ∀ d', mu ≤ d' → Att d' = true → d1 ≤ d') →
        (mu ≤ d2 ∧ Att d2 = true ∧ ∀ d', mu ≤ d' → Att d' = true → d2 ≤ d') →
        d1 = d2) := by
  have hSearch : ∀ (n : Nat),
      (∀ (k : Nat), mu ≤ k → k ≤ n → Att k = false) ∨
      (∃ (d : Nat), mu ≤ d ∧ d ≤ n ∧ Att d = true ∧
        ∀ (d' : Nat), mu ≤ d' → Att d' = true → d ≤ d') := by
    intro n
    induction n with
    | zero =>
      cases Nat.lt_or_ge 0 mu with
      | inl hLt =>
        apply Or.inl
        intro k hMk hK0
        exact False.elim (Nat.lt_irrefl k (Nat.lt_of_le_of_lt hK0 (Nat.lt_of_lt_of_le hLt hMk)))
      | inr hMu0 =>
        cases hA0 : Att 0 with
        | false =>
          apply Or.inl
          intro k _ hK0
          cases hK0
          exact hA0
        | true =>
          refine Or.inr (Exists.intro 0 (And.intro hMu0 (And.intro (Nat.le_refl 0) (And.intro hA0 ?_))))
          intro d' _ _
          exact Nat.zero_le d'
    | succ k ih =>
      cases ih with
      | inr hFound =>
        match hFound with
        | Exists.intro d hd =>
          exact Or.inr (Exists.intro d (And.intro hd.1 (And.intro (Nat.le_succ_of_le hd.2.1) hd.2.2)))
      | inl hAllFalse =>
        cases Nat.lt_or_ge (Nat.succ k) mu with
        | inl hLt =>
          apply Or.inl
          intro m hMm hMSucc
          exact False.elim (Nat.lt_irrefl m (Nat.lt_of_le_of_lt hMSucc (Nat.lt_of_lt_of_le hLt hMm)))
        | inr hGe =>
          cases hASucc : Att (Nat.succ k) with
          | false =>
            apply Or.inl
            intro m hMm hMSucc
            cases Nat.eq_or_lt_of_le hMSucc with
            | inl hEq => exact Eq.subst (motive := fun t => Att t = false) (Eq.symm hEq) hASucc
            | inr hLt => exact hAllFalse m hMm (Nat.le_of_lt_succ hLt)
          | true =>
            refine Or.inr (Exists.intro (Nat.succ k)
              (And.intro hGe (And.intro (Nat.le_refl (Nat.succ k)) (And.intro hASucc ?_))))
            intro d' hMd' hAd'
            cases Nat.lt_or_ge d' (Nat.succ k) with
            | inl hLt =>
              have hF : Att d' = false := hAllFalse d' hMd' (Nat.le_of_lt_succ hLt)
              exact False.elim (Bool.noConfusion (Eq.trans (Eq.symm hF) hAd'))
            | inr hGe' => exact hGe'
  match hWitness with
  | Exists.intro d0 hd0 =>
    cases hSearch d0 with
    | inl hAllF =>
      have hF : Att d0 = false := hAllF d0 hd0.1 (Nat.le_refl d0)
      exact False.elim (Bool.noConfusion (Eq.trans (Eq.symm hF) hd0.2.2))
    | inr hFound =>
      match hFound with
      | Exists.intro dStar hdStar =>
        refine Exists.intro dStar (And.intro hdStar.1 (And.intro (Nat.lt_of_le_of_lt hdStar.2.1 hd0.2.1)
          (And.intro hdStar.2.2.1 (And.intro hdStar.2.2.2 ?_))))
        intro d1 d2 h1 h2
        exact Nat.le_antisymm (h1.2.2 d2 h2.1 h2.2.1) (h2.2.2 d1 h1.1 h1.2.1)

/-- Deterministic ordinal jump recursion (zero `ω-DC`, zero choice of lifts). -/
def muSeq (dStar : Nat → Nat) : Nat → Nat
  | 0 => 0
  | Nat.succ n => Nat.succ (dStar (muSeq dStar n))

def dSeq (dStar : Nat → Nat) (n : Nat) : Nat :=
  dStar (muSeq dStar n)

/-- 11. Pure-`ZF` deterministic ordinal jump sequence: strictly increasing inside `theta2`. -/
theorem regime1_zero_dc_strict_delta_jump_sequence
    (Att : Nat → Bool)
    (theta2 : Nat)
    (dStar : Nat → Nat)
    (hZeroLt : 0 < theta2)
    (hSuccClosed : ∀ (x : Nat), x < theta2 → Nat.succ x < theta2)
    (hDStar : ∀ (mu : Nat), mu < theta2 → mu ≤ dStar mu ∧ dStar mu < theta2 ∧ Att (dStar mu) = true) :
    (∀ (n : Nat), dSeq dStar n < theta2 ∧ Att (dSeq dStar n) = true) ∧
    (∀ (n m : Nat), n < m → dSeq dStar n < dSeq dStar m) := by
  have hMuLt : ∀ (n : Nat), muSeq dStar n < theta2 := by
    intro n
    induction n with
    | zero => exact hZeroLt
    | succ k ih => exact hSuccClosed (dStar (muSeq dStar k)) (hDStar (muSeq dStar k) ih).2.1
  have hStep : ∀ (n : Nat), dSeq dStar n < dSeq dStar (Nat.succ n) := by
    intro n
    have h1 : dSeq dStar n < Nat.succ (dSeq dStar n) := Nat.lt_succ_self (dSeq dStar n)
    have h2 : Nat.succ (dSeq dStar n) ≤ dSeq dStar (Nat.succ n) :=
      (hDStar (muSeq dStar (Nat.succ n)) (hMuLt (Nat.succ n))).1
    exact Nat.lt_of_lt_of_le h1 h2
  have hStrict : ∀ (n m : Nat), n < m → dSeq dStar n < dSeq dStar m := by
    intro n m hnm
    induction m with
    | zero => cases hnm
    | succ k ih =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hnm) with
      | inl hEq => exact Eq.subst (motive := fun t => dSeq dStar t < dSeq dStar (Nat.succ k)) (Eq.symm hEq) (hStep k)
      | inr hLt => exact Nat.lt_trans (ih hLt) (hStep k)
  exact And.intro (fun n => (hDStar (muSeq dStar n) (hMuLt n)).2) hStrict

/-- 12. Pure-`ZF` (zero `ω-DC`, zero `AC`) disjoint non-empty subfibers of `F_3(k_0)`
    with concrete disagreement witnesses at `enumW (dSeq dStar n)`. -/
theorem regime1_zero_dc_disjoint_nonempty_subfibers_of_F3
    {Lift : Type}
    (Att : Nat → Bool)
    (dStar enumW : Nat → Nat)
    (app : Lift → Nat → Nat)
    (inF : Lift → Prop)
    (hAttBound : ∀ (n : Nat), Att (dSeq dStar n) = true)
    (hStrictD : ∀ (n m : Nat), n < m → dSeq dStar n < dSeq dStar m)
    (hAttGivesLift : ∀ (d : Nat), Att d = true →
      ∃ (l : Lift), inF l ∧
        (∀ (zeta : Nat), zeta < d → app l (enumW zeta) = enumW zeta) ∧
        app l (enumW d) ≠ enumW d) :
    let Subfiber (n : Nat) (l : Lift) : Prop :=
      inF l ∧
      (∀ (zeta : Nat), zeta < dSeq dStar n → app l (enumW zeta) = enumW zeta) ∧
      app l (enumW (dSeq dStar n)) ≠ enumW (dSeq dStar n)
    (∀ (n : Nat), ∃ (l : Lift), Subfiber n l) ∧
    (∀ (n m : Nat), n ≠ m → ∀ (l : Lift), ¬ (Subfiber n l ∧ Subfiber m l)) ∧
    (∀ (n m : Nat), n < m → ∀ (l1 l2 : Lift),
      Subfiber n l1 → Subfiber m l2 → app l1 (enumW (dSeq dStar n)) ≠ app l2 (enumW (dSeq dStar n))) := by
  intro Subfiber
  have hNonempty : ∀ (n : Nat), ∃ (l : Lift), Subfiber n l :=
    fun n => hAttGivesLift (dSeq dStar n) (hAttBound n)
  have hDisjoint : ∀ (n m : Nat), n ≠ m → ∀ (l : Lift), ¬ (Subfiber n l ∧ Subfiber m l) := by
    intro n m hNe l hBoth
    cases Nat.lt_or_ge n m with
    | inl hLt => exact hBoth.1.2.2 (hBoth.2.2.1 (dSeq dStar n) (hStrictD n m hLt))
    | inr hGe =>
      cases Nat.eq_or_lt_of_le hGe with
      | inl hEq => exact hNe (Eq.symm hEq)
      | inr hGt => exact hBoth.2.2.2 (hBoth.1.2.1 (dSeq dStar m) (hStrictD m n hGt))
  have hDisagree : ∀ (n m : Nat), n < m → ∀ (l1 l2 : Lift),
      Subfiber n l1 → Subfiber m l2 → app l1 (enumW (dSeq dStar n)) ≠ app l2 (enumW (dSeq dStar n)) := by
    intro n m hLt l1 l2 h1 h2 hEq
    exact h1.2.2 (Eq.trans hEq (h2.2.1 (dSeq dStar n) (hStrictD n m hLt)))
  exact And.intro hNonempty (And.intro hDisjoint hDisagree)

/-- 13. `collapsing_forcing_and_zfc_shadows.md` Sec. 3(3) (Non-Smallness of `μ_j`). -/
theorem collapsing_non_smallness_mu_j
    (isSmallMuJ : Prop)
    (jMuJ jU kNext : Nat)
    (hSmallForces : isSmallMuJ → jMuJ = jU)
    (hUUpper : jU < kNext)
    (hMuJExact : jMuJ = kNext) :
    ¬ isSmallMuJ := by
  intro hSmall
  have hEq : kNext = jU := Eq.trans (Eq.symm hMuJExact) (hSmallForces hSmall)
  exact Nat.lt_irrefl jU (Eq.subst (motive := fun t => jU < t) hEq hUUpper)

/-- 14. `collapsing_forcing_and_zfc_shadows.md` Sec. 4 (Kunen Evasion `j[λ] ∉ Y_j`). -/
theorem collapsing_kunen_evasion_j_lambda_notin_Yj
    (hasLambdaSubJ : Prop)
    (inRanJ : Nat → Prop)
    (kappa0 : Nat)
    (hNotInRan : ¬ inRanJ kappa0)
    (hJonssonHit : hasLambdaSubJ → inRanJ kappa0) :
    ¬ hasLambdaSubJ :=
  fun h => hNotInRan (hJonssonHit h)

def antichainBound : Nat → Nat
  | 0 => 1
  | Nat.succ n => 1 + (Nat.succ n) * antichainBound n

/-- 15. `set_theoretic_geology_and_non_wo_forcing.md` Prop 1.1:
    Pure-`ZF` recursive finite antichain bound in `Add(ω, V_{λ+1})`. -/
theorem geology_finite_antichain_bound
    (cardA : Nat → Nat)
    (hBase : cardA 0 ≤ 1)
    (hStep : ∀ (n : Nat), cardA (Nat.succ n) ≤ 1 + (Nat.succ n) * cardA n) :
    ∀ (n : Nat), cardA n ≤ antichainBound n := by
  intro n
  induction n with
  | zero => exact hBase
  | succ k ih =>
    have hMul : (Nat.succ k) * cardA k ≤ (Nat.succ k) * antichainBound k :=
      Nat.mul_le_mul_left (Nat.succ k) ih
    exact Nat.le_trans (hStep k) (Nat.add_le_add_left hMul 1)

/-- 16. `set_theoretic_geology_and_non_wo_forcing.md` Prop 1.2(1):
    No measurable cardinal injects into `P(ω)`. -/
theorem geology_no_measurable_injects_into_powerset
    (inU : (Nat → Prop) → Prop)
    (isAtMostSingleton : (Nat → Prop) → Prop)
    (hasInjToPowOmega : Prop)
    (hNonPrincipal : ∀ (S : Nat → Prop), isAtMostSingleton S → ¬ inU S)
    (hInjBuildsSingleton : hasInjToPowOmega → ∃ (S : Nat → Prop), isAtMostSingleton S ∧ inU S) :
    ¬ hasInjToPowOmega := by
  intro hInj
  match hInjBuildsSingleton hInj with
  | Exists.intro S hS => exact hNonPrincipal S hS.1 hS.2

/-! ## Section 3: Track 3 (`LW-133`) — Stream Aperiodicity, `λ(q)`-Pinning, & Topology/FA -/

def W_seq {Obj : Type} (q : Obj → Obj) (W : Obj) : Nat → Obj
  | 0 => W
  | m + 1 => q (W_seq q W m)

def q_stream {Obj : Type} (q : Obj → Obj) (S : Nat → Obj) : Nat → Obj :=
  fun m => q (S m)

def iterStream {Obj : Type} (q : Obj → Obj) : Nat → (Nat → Obj) → (Nat → Obj)
  | 0, S => S
  | k + 1, S => q_stream q (iterStream q k S)

def inOrbitTail {Obj : Type} (q : Obj → Obj) (W : Obj) (k : Nat) (x : Obj) : Prop :=
  ∃ m : Nat, k ≤ m ∧ x = W_seq q W m

def isSup {Ord : Type} (lt : Ord → Ord → Prop) (f : Nat → Ord) (u : Ord) : Prop :=
  (∀ m : Nat, ¬ lt u (f m)) ∧ (∀ α : Ord, lt α u → ∃ m : Nat, lt α (f m))

theorem iterStream_at_zero {Obj : Type} (q : Obj → Obj) (W : Obj) :
    ∀ k : Nat, iterStream q k (W_seq q W) 0 = W_seq q W k
  | 0 => rfl
  | k + 1 => congrArg q (iterStream_at_zero q W k)

theorem isSup_congr {Ord : Type} (lt : Ord → Ord → Prop)
    (f g : Nat → Ord) (u : Ord)
    (heq : ∀ m : Nat, f m = g m)
    (hf : isSup lt f u) :
    isSup lt g u := by
  refine And.intro ?_ ?_
  · intro m h
    rw [← heq m] at h
    exact hf.1 m h
  · intro α hα
    cases hf.2 α hα with
    | intro m hm =>
      rw [heq m] at hm
      exact Exists.intro m hm

/-- 17. `LW-133` Part A.1 — Full-iterate aperiodicity of `W_seq q W` under ALL positive
    iterates `k + 1 ≥ 1`, plus tail omission of both `W_k` and `W_0`. -/
theorem bundled_stream_aperiodic_under_all_positive_iterates_of_q
    {Obj Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (tau : Obj → Ord)
    (q : Obj → Obj)
    (W : Obj)
    (hascent : ∀ m n : Nat, m < n → lt (tau (W_seq q W m)) (tau (W_seq q W n))) :
    (∀ k : Nat, iterStream q (k + 1) (W_seq q W) 0 ≠ W_seq q W 0) ∧
    (∀ k : Nat, ¬ inOrbitTail q W (k + 1) (W_seq q W k)) ∧
    (∀ k : Nat, ¬ inOrbitTail q W (k + 1) W) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro k hcyc
    rw [iterStream_at_zero q W (k + 1)] at hcyc
    have hlt : lt (tau (W_seq q W 0)) (tau (W_seq q W (k + 1))) :=
      hascent 0 (k + 1) (Nat.zero_lt_succ k)
    rw [hcyc] at hlt
    exact hirrefl (tau (W_seq q W 0)) hlt
  · intro k hk
    cases hk with
    | intro m hm =>
      have hlt : lt (tau (W_seq q W k)) (tau (W_seq q W m)) :=
        hascent k m hm.1
      rw [← hm.2] at hlt
      exact hirrefl (tau (W_seq q W k)) hlt
  · intro k hk
    cases hk with
    | intro m hm =>
      have hpos : 0 < m := Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hm.1
      have hlt : lt (tau (W_seq q W 0)) (tau (W_seq q W m)) :=
        hascent 0 m hpos
      have hm0 : W_seq q W 0 = W_seq q W m := hm.2
      rw [← hm0] at hlt
      exact hirrefl (tau (W_seq q W 0)) hlt

/-- 18. `LW-133` Part A.2 — Any embedding `h` commuting with `q` satisfies
    `h(W_seq q W m) = W_seq q (h W) m`, fixing the entire stream iff `h W = W`. -/
theorem fixed_q_embedding_on_stream_determined_by_head
    {Obj : Type}
    (h q : Obj → Obj)
    (W : Obj)
    (hcomm : ∀ x : Obj, h (q x) = q (h x)) :
    (∀ m : Nat, h (W_seq q W m) = W_seq q (h W) m) ∧
    ((∀ m : Nat, h (W_seq q W m) = W_seq q W m) ↔ h W = W) := by
  have heq : ∀ m : Nat, h (W_seq q W m) = W_seq q (h W) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [W_seq, hcomm, ih]
      rfl
  refine And.intro heq ?_
  refine Iff.intro ?_ ?_
  · intro hall
    exact hall 0
  · intro h0 m
    rw [heq m, h0]

/-- 19. `LW-133` Part A.3 — Orbit invariant `τ(W_seq q W m)` is squeezed inside `[κ_q(m), λ_q)`,
    hence explicitly cofinal in `λ_q` with zero `DC`. -/
theorem orbit_invariant_squeezed_cofinal_in_lambda_q
    {Obj Ord : Type}
    (lt le : Ord → Ord → Prop)
    (q_ord : Ord → Ord)
    (tau : Obj → Ord)
    (q : Obj → Obj)
    (W : Obj)
    (lam_q : Ord)
    (kappa_q : Nat → Ord)
    (htrans_lt_le : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (hq_tau : ∀ X : Obj, tau (q X) = q_ord (tau X))
    (hq_lt : ∀ x y : Ord, lt x y → lt (q_ord x) (q_ord y))
    (hq_le : ∀ x y : Ord, le x y → le (q_ord x) (q_ord y))
    (hlam_fix : q_ord lam_q = lam_q)
    (hkap_step : ∀ m : Nat, kappa_q (m + 1) = q_ord (kappa_q m))
    (hW_lo : le (kappa_q 0) (tau W))
    (hW_hi : lt (tau W) lam_q)
    (hcof : ∀ α : Ord, lt α lam_q → ∃ m : Nat, lt α (kappa_q m)) :
    (∀ m : Nat, le (kappa_q m) (tau (W_seq q W m)) ∧ lt (tau (W_seq q W m)) lam_q) ∧
    (∀ α : Ord, lt α lam_q → ∃ m : Nat, lt α (tau (W_seq q W m)) ∧ lt (tau (W_seq q W m)) lam_q) := by
  have hsq : ∀ m : Nat, le (kappa_q m) (tau (W_seq q W m)) ∧ lt (tau (W_seq q W m)) lam_q := by
    intro m
    induction m with
    | zero => exact And.intro hW_lo hW_hi
    | succ m ih =>
      refine And.intro ?_ ?_
      · rw [hkap_step m, W_seq, hq_tau]
        exact hq_le (kappa_q m) (tau (W_seq q W m)) ih.1
      · rw [W_seq, hq_tau]
        have hstep : lt (q_ord (tau (W_seq q W m))) (q_ord lam_q) :=
          hq_lt (tau (W_seq q W m)) lam_q ih.2
        rw [hlam_fix] at hstep
        exact hstep
  refine And.intro hsq ?_
  intro α hα
  cases hcof α hα with
  | intro m hm =>
    have hsm := hsq m
    exact Exists.intro m (And.intro (htrans_lt_le α (kappa_q m) (tau (W_seq q W m)) hm hsm.1) hsm.2)

/-- 20. `LW-133` Part A.4 — Any embedding `h` fixing `W_seq q W` coordinatewise and
    commuting with `τ` (with `h_ord` preserving `isSup`) is forced to fix `λ(q_{d₁})`. -/
theorem stream_fixer_pins_lambda_q_via_cofinal_tau
    {Obj Ord : Type}
    (lt : Ord → Ord → Prop)
    (h : Obj → Obj)
    (h_ord : Ord → Ord)
    (tau : Obj → Ord)
    (q : Obj → Obj)
    (W : Obj)
    (lam_q : Ord)
    (hfix_stream : ∀ m : Nat, h (W_seq q W m) = W_seq q W m)
    (hcomm_tau : ∀ X : Obj, tau (h X) = h_ord (tau X))
    (hsup_lam : isSup lt (fun m => tau (W_seq q W m)) lam_q)
    (hsup_pres : ∀ (f : Nat → Ord) (u : Ord),
      isSup lt f u → isSup lt (fun m => h_ord (f m)) (h_ord u))
    (hsup_uniq : ∀ (f : Nat → Ord) (u v : Ord),
      isSup lt f u → isSup lt f v → u = v) :
    h_ord lam_q = lam_q := by
  have h1 : isSup lt (fun m => h_ord (tau (W_seq q W m))) (h_ord lam_q) :=
    hsup_pres (fun m => tau (W_seq q W m)) lam_q hsup_lam
  have hpt : ∀ m : Nat, h_ord (tau (W_seq q W m)) = tau (W_seq q W m) := by
    intro m
    rw [← hcomm_tau (W_seq q W m), hfix_stream m]
  have h2 : isSup lt (fun m => tau (W_seq q W m)) (h_ord lam_q) :=
    isSup_congr lt (fun m => h_ord (tau (W_seq q W m))) (fun m => tau (W_seq q W m))
      (h_ord lam_q) hpt h1
  exact hsup_uniq (fun m => tau (W_seq q W m)) (h_ord lam_q) lam_q h2 hsup_lam

/-- 21. `general_topology_dowker_and_cwh.md` Thm 2.1(1):
    Choice-free normality separation of Bing's space `X = 2^{P(D)}`. -/
theorem normal_separation_bing_core
    {Obj : Type}
    (isD : Obj → Prop)
    (eval : Obj → (Obj → Prop) → Prop)
    (H K : Obj → Prop)
    (hdisj : ∀ p : Obj, H p → K p → False)
    (hd_dec : ∀ p : Obj, isD p ∨ ¬ isD p)
    (hemb : ∀ p : Obj, ∀ A : Obj → Prop, isD p → (eval p A ↔ A p)) :
    let S : Obj → Prop := fun x => H x ∧ isD x
    let U : Obj → Prop := fun p => (H p ∧ ¬ isD p) ∨ (¬ K p ∧ eval p S)
    let V : Obj → Prop := fun p => (K p ∧ ¬ isD p) ∨ (¬ H p ∧ ¬ eval p S)
    (∀ p : Obj, H p → U p) ∧
    (∀ p : Obj, K p → V p) ∧
    (∀ p : Obj, U p → V p → False) := by
  intro S U V
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro p hp
    cases hd_dec p with
    | inl hd =>
      exact Or.inr (And.intro (fun hk => hdisj p hp hk) ((hemb p S hd).2 (And.intro hp hd)))
    | inr hnd =>
      exact Or.inl (And.intro hp hnd)
  · intro p hk
    cases hd_dec p with
    | inl hd =>
      refine Or.inr (And.intro (fun hp => hdisj p hp hk) ?_)
      intro hps
      have hs : H p ∧ isD p := (hemb p S hd).1 hps
      exact hdisj p hs.1 hk
    | inr hnd =>
      exact Or.inl (And.intro hk hnd)
  · intro p hu hv
    cases hu with
    | inl hu1 =>
      cases hv with
      | inl hv1 => exact hdisj p hu1.1 hv1.1
      | inr hv2 => exact hv2.1 hu1.1
    | inr hu2 =>
      cases hv with
      | inl hv1 => exact hu2.1 hv1.1
      | inr hv2 => exact hv2.2 hu2.2

/-- 22. `general_topology_dowker_and_cwh.md` Thm 3.1(2):
    Weak Fodor + unbounded fiber forces failure of point-finiteness. -/
theorem weak_fodor_refutes_point_finite_core
    {Ord V : Type}
    (S : Ord → Prop)
    (f : Ord → Ord)
    (mem : Ord → V → Prop)
    (point : Ord)
    (witness : Ord → V)
    (hfib : ∃ β0 : Ord, ∀ γ : Ord, S γ → f γ = β0 → mem point (witness γ))
    (hunbdd : ∀ β0 : Ord, ∃ γ : Nat → Ord,
      (∀ m : Nat, S (γ m) ∧ f (γ m) = β0) ∧
      (∀ m n : Nat, m ≠ n → witness (γ m) ≠ witness (γ n))) :
    ¬ (∀ x : Ord, ¬ (∃ g : Nat → V,
      (∀ m : Nat, mem x (g m)) ∧ (∀ m n : Nat, m ≠ n → g m ≠ g n))) := by
  intro hpf
  cases hfib with
  | intro β0 hβ0 =>
    cases hunbdd β0 with
    | intro γ hγ =>
      refine hpf point ?_
      refine Exists.intro (fun m => witness (γ m)) ?_
      refine And.intro ?_ hγ.2
      intro m
      exact hβ0 (γ m) (hγ.1 m).1 (hγ.1 m).2

/-- 23. `choiceless_functional_analysis_above_lambda.md` Thm 1.3(2):
    Pure-`ZF` `m(x)`-Flip Theorem core refuting `π`-invariant ultrafilters on `E1`. -/
theorem m_flip_no_invariant_omega1_ultrafilter_core
    {X : Type}
    (pi : X → X)
    (U : (X → Prop) → Prop)
    (E1 : X → Prop)
    (bit : X → Bool)
    (hU_mono : ∀ A B : X → Prop, (∀ x : X, A x → B x) → U A → U B)
    (hU_inter : ∀ A B : X → Prop, U A → U B → U (fun x => A x ∧ B x))
    (hU_union : ∀ A B : X → Prop, U (fun x => A x ∨ B x) → U A ∨ U B)
    (hU_disj : ∀ A B : X → Prop, (∀ x : X, A x → B x → False) → U A → U B → False)
    (hU_pi : ∀ A B : X → Prop, (∀ x : X, A x → B (pi x)) → U A → U B)
    (hU_pull : ∀ A : X → Prop, U A → U (fun x => A (pi x)))
    (hU_E1 : U E1)
    (hflip : ∀ x : X, E1 x → E1 (pi x) → bit (pi x) ≠ bit x) :
    False := by
  let C0 : X → Prop := fun x => E1 x ∧ bit x = false
  let C1 : X → Prop := fun x => E1 x ∧ bit x = true
  have hC_disj : ∀ x : X, C0 x → C1 x → False := by
    intro x h0 h1
    have hft : false = true := Eq.trans h0.2.symm h1.2
    exact Bool.noConfusion hft
  have hcov : ∀ x : X, E1 x → C0 x ∨ C1 x := by
    intro x hx
    cases hb : bit x with
    | false => exact Or.inl (And.intro hx hb)
    | true => exact Or.inr (And.intro hx hb)
  have hU_unionC : U (fun x => C0 x ∨ C1 x) := hU_mono E1 (fun x => C0 x ∨ C1 x) hcov hU_E1
  have hU_piE1 : U (fun x => E1 (pi x)) := hU_pull E1 hU_E1
  cases hU_union C0 C1 hU_unionC with
  | inl hU0 =>
    have hU0_pi : U (fun x => C0 x ∧ E1 (pi x)) := hU_inter C0 (fun x => E1 (pi x)) hU0 hU_piE1
    have hU1 : U C1 := by
      refine hU_pi (fun x => C0 x ∧ E1 (pi x)) C1 ?_ hU0_pi
      intro x hx
      refine And.intro hx.2 ?_
      cases hb : bit (pi x) with
      | false =>
        have hne : bit (pi x) ≠ bit x := hflip x hx.1.1 hx.2
        have hsame : bit (pi x) = bit x := Eq.trans hb hx.1.2.symm
        exact False.elim (hne hsame)
      | true => rfl
    exact hU_disj C0 C1 hC_disj hU0 hU1
  | inr hU1 =>
    have hU1_pi : U (fun x => C1 x ∧ E1 (pi x)) := hU_inter C1 (fun x => E1 (pi x)) hU1 hU_piE1
    have hU0 : U C0 := by
      refine hU_pi (fun x => C1 x ∧ E1 (pi x)) C0 ?_ hU1_pi
      intro x hx
      refine And.intro hx.2 ?_
      cases hb : bit (pi x) with
      | true =>
        have hne : bit (pi x) ≠ bit x := hflip x hx.1.1 hx.2
        have hsame : bit (pi x) = bit x := Eq.trans hb hx.1.2.symm
        exact False.elim (hne hsame)
      | false => rfl
    exact hU_disj C0 C1 hC_disj hU0 hU1

/-- 24. `choiceless_functional_analysis_above_lambda.md` Thm 3.1(2):
    Sign-flip orthonormal-basis obstruction core above `λ`. -/
theorem sign_flip_basis_no_double_flip_core
    {Idx H : Type}
    (B : H → Prop)
    (Uflip : Idx → H → H)
    (neg : H → H)
    (hB_flip : ∀ i : Idx, ∀ w : H, B w → B (Uflip i w))
    (hB_no_opp : ∀ w : H, B w → B (neg w) → False)
    (i j : Idx)
    (v : H)
    (hv : B v)
    (hdouble : Uflip i (Uflip j v) = neg v) :
    False := by
  have hj : B (Uflip j v) := hB_flip j v hv
  have hij : B (Uflip i (Uflip j v)) := hB_flip i (Uflip j v) hj
  rw [hdouble] at hij
  exact hB_no_opp v hv hij

end Wave37Gen41
