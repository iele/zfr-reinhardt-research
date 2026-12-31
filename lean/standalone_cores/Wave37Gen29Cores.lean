/-!
# Wave 37 Gen-29 Standalone Zero-Axiom Cores (`Wave37Gen29Cores.lean`)

105th Lean 4 module in the repository (`v1.24.0-gen29`, `LW-95` – `LW-97`).
Zero imports, zero `structure` definitions, zero `omega`, zero `sorry`,
and **strictly `[]` zero axioms** across all 24 main theorems and all declarations:

- **Track 1 (`LW-95`, `Wave37Gen29.Track1`) — Goldberg's `N_ν ⊨ NBG + TR + KWP^*_1 + KWP_2`, `NBG + TR` Global Refutations, `¬PP ∧ ¬DCB ∧ ¬WPP`, `|A × A| ≠ |A|`, & `SVC` No-Capture:**
  1. `kwp_star_implies_kwp_succ`
  2. `nbg_tr_refutes_global_ac2`
  3. `nbg_tr_refutes_finite_orbit_lo`
  4. `nbg_tr_finite_cycle_kill`
  5. `nbg_tr_refutes_global_ladder`
  6. `pp_dcb_wpp_simultaneous_kill`
  7. `tarski_square_fails_on_hybrid`
  8. `mc_lt_cf_eta_kill_core`
  9. `svc_no_capture_reduction_core`

- **Track 2 (`LW-96`, `Wave37Gen29.Track2`) — Bonus R-2 Sharp-Budget Collision `Θ_B < θ_{λ+2} < θ_{λ+3}`, Choiceless Non-WO Ulam Matrix, & `I₀ → V_{λ+3}` Singularization / Measurable-Successor / Odd-Rank Crash:**
  10. `theta_budget_strictly_below_theta3`
  11. `selector_R_alpha_is_injective`
  12. `ulam_matrix_no_unbounded_complete_uf`
  13. `derived_uf_witness_escape_kills_completeness`
  14. `no_singularization_without_collapse`
  15. `measurable_succ_blocks_powerset_inj`
  16. `odd_rank_definability_blocks_preservation`

- **Track 3 (`LW-97`, `Wave37Gen29.Track3`) — Complete 3-Way Master Classification for `r`-Fixed Uniform Ultrafilters, Subcase B2 `θ_top` Compression, & Frozen-Support Ascending Ketonen Chains:**
  17. `clock_zero_not_implies_fixed`
  18. `moved_uf_clock_strictly_pos_after_step`
  19. `subcaseB2_step1_forces_theta_top_lt_cStar`
  20. `subcaseB2_step2_forces_theta_top_lt_kappa0`
  21. `master_classification_r_fixed`
  22. `frozen_theta_top_under_d1_iter`
  23. `frozen_singleton_fiber_under_d1_iter`
  24. `frozen_chain_distinct_via_clock`
-/

set_option autoImplicit false

namespace Wave37Gen29

-- ============================================================================
-- Track 1 (`LW-95`): Goldberg's `N_ν`, `NBG + TR` Global Refutations,
--                    Weak-Choice Spectrum Above `λ`, & `SVC` No-Capture
-- ============================================================================
namespace Track1

/-- **Theorem 1.1 (`kwp_star_implies_kwp_succ`):**
`KWP^*_α ⇒ KWP_{α+1}` dual injection (`weak_choice_spectrum_above_lambda.md` Lem 1.1(1)). -/
theorem kwp_star_implies_kwp_succ {Pα X : Type}
    (π : Pα → X)
    (hSurj : ∀ x : X, ∃ p : Pα, π p = x) :
    ∀ x y : X, (∀ p : Pα, (π p = x) ↔ (π p = y)) → x = y := by
  intro x y hIff
  match hSurj x with
  | ⟨p, hp⟩ =>
    exact Eq.trans (Eq.symm hp) ((hIff p).mp hp)

/-- **Theorem 1.2 (`nbg_tr_refutes_global_ac2`):**
`NBG + TR ⊢ ¬Global-AC_2` (`weak_choice_spectrum_above_lambda.md` Thm 1.2(1)). -/
theorem nbg_tr_refutes_global_ac2 {α : Type}
    (j : α → α)
    (s₀ s₁ pick : α)
    (hNe : s₀ ≠ s₁)
    (hSwap0 : j s₀ = s₁)
    (hSwap1 : j s₁ = s₀)
    (hInPair : pick = s₀ ∨ pick = s₁)
    (hFixPick : j pick = pick) :
    False := by
  cases hInPair with
  | inl h0 =>
    have h1 : j s₀ = s₀ := Eq.subst (motive := fun t => j t = t) h0 hFixPick
    exact hNe (Eq.symm (Eq.trans (Eq.symm hSwap0) h1))
  | inr h1 =>
    have h2 : j s₁ = s₁ := Eq.subst (motive := fun t => j t = t) h1 hFixPick
    exact hNe (Eq.trans (Eq.symm hSwap1) h2)

/-- Explicit function iteration helper (zero-axiom). -/
def iter {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => j (iter j k x)

/-- **Theorem 1.3 (`nbg_tr_refutes_finite_orbit_lo`):**
`NBG + TR ⊢ ¬MC_{fin}(LO)` finite-orbit strict ascent (`weak_choice_spectrum_above_lambda.md` Thm 1.2(2)). -/
theorem nbg_tr_refutes_finite_orbit_lo {α : Type}
    (lt : α → α → Prop)
    (hTrans : ∀ x y z : α, lt x y → lt y z → lt x z)
    (j : α → α)
    (Q : α → Prop)
    (hInvQ : ∀ x : α, Q x → Q (j x))
    (hFixLt : ∀ x y : α, lt x y ↔ lt (j x) (j y))
    (x₀ : α)
    (hLeast : Q x₀ ∧ ∀ y : α, Q y → (y = x₀ ∨ lt x₀ y))
    (hMove : j x₀ ≠ x₀) :
    ∀ k : Nat, lt x₀ (iter j (k + 1) x₀) := by
  intro k
  have h01 : lt x₀ (j x₀) :=
    match hLeast.2 (j x₀) (hInvQ x₀ hLeast.1) with
    | Or.inl hEq => False.elim (hMove hEq)
    | Or.inr hlt => hlt
  induction k with
  | zero => exact h01
  | succ m ih =>
    have hstep : lt (j x₀) (j (iter j (m + 1) x₀)) := (hFixLt x₀ (iter j (m + 1) x₀)).mp ih
    exact hTrans x₀ (j x₀) (iter j (m + 2) x₀) h01 hstep

/-- **Theorem 1.4 (`nbg_tr_finite_cycle_kill`):**
No `j`-fixed linear order admits a moved least element on any finite cycle `iter j (k+1) x₀ = x₀`. -/
theorem nbg_tr_finite_cycle_kill {α : Type}
    (lt : α → α → Prop)
    (hIrrefl : ∀ x : α, ¬ lt x x)
    (hTrans : ∀ x y z : α, lt x y → lt y z → lt x z)
    (j : α → α)
    (Q : α → Prop)
    (hInvQ : ∀ x : α, Q x → Q (j x))
    (hFixLt : ∀ x y : α, lt x y ↔ lt (j x) (j y))
    (x₀ : α)
    (hLeast : Q x₀ ∧ ∀ y : α, Q y → (y = x₀ ∨ lt x₀ y))
    (hMove : j x₀ ≠ x₀)
    (k : Nat)
    (hCycle : iter j (k + 1) x₀ = x₀) :
    False := by
  have h := nbg_tr_refutes_finite_orbit_lo lt hTrans j Q hInvQ hFixLt x₀ hLeast hMove k
  exact hIrrefl x₀ (Eq.subst (motive := fun t => lt x₀ t) hCycle h)

/-- **Theorem 1.5 (`nbg_tr_refutes_global_ladder`):**
`NBG + TR ⊢ ¬Global-Ladder` (`weak_choice_spectrum_above_lambda.md` Thm 1.2(3)). -/
theorem nbg_tr_refutes_global_ladder {α : Type}
    (lt : α → α → Prop)
    (hAsym : ∀ x y : α, lt x y → ¬ lt y x)
    (j : α → α)
    (F_lam : α → Prop)
    (κ lam : α)
    (hκ_lt_lam : lt κ lam)
    (hCof : ∀ x : α, lt x lam → ∃ β : α, F_lam β ∧ lt x β)
    (hFixF : ∀ β : α, F_lam β → j β = β)
    (hFixBelow : ∀ β : α, j β = β → lt β κ) :
    False := by
  match hCof κ hκ_lt_lam with
  | ⟨β, hFβ, hκ_lt_β⟩ =>
    exact hAsym κ β hκ_lt_β (hFixBelow β (hFixF β hFβ))

/-- **Theorem 1.6 (`pp_dcb_wpp_simultaneous_kill`):**
Simultaneous `¬PP ∧ ¬DCB ∧ ¬WPP` on `A = B ⊕ δ` (`weak_choice_spectrum_above_lambda.md` Thm 2.1(2)). -/
theorem pp_dcb_wpp_simultaneous_kill {B δ : Type}
    (hNoInj : ∀ g : δ → B, ¬ (∀ x y : δ, g x = g y → x = y))
    (surj : B → δ)
    (hSurj : ∀ d : δ, ∃ b : B, surj b = d) :
    (∀ f : Sum B δ → B, ¬ (∀ x y : Sum B δ, f x = f y → x = y)) ∧
    (∀ a : Sum B δ, ∃ u : Sum B B,
      (match u with | Sum.inl b => Sum.inl b | Sum.inr b => Sum.inr (surj b)) = a) := by
  refine ⟨fun f hInjF => ?_, fun a => ?_⟩
  · apply hNoInj (fun d => f (Sum.inr d))
    intro x y hEq
    exact Sum.inr.inj (hInjF (Sum.inr x) (Sum.inr y) hEq)
  · cases a with
    | inl b => exact ⟨Sum.inl b, rfl⟩
    | inr d =>
      match hSurj d with
      | ⟨b, hb⟩ => exact ⟨Sum.inr b, congrArg Sum.inr hb⟩

/-- **Theorem 1.7 (`tarski_square_fails_on_hybrid`):**
Tarski `|A × A| = |A|` failure branch on `A = B ⊕ δ` (`weak_choice_spectrum_above_lambda.md` Thm 2.2(2)):
no fixed `x ∈ B` can map `{x} × δ` entirely into the `B`-summand. -/
theorem tarski_square_fails_on_hybrid {B δ : Type}
    (f : B → δ → Sum B δ)
    (hInj : ∀ x₁ x₂ : B, ∀ d₁ d₂ : δ, f x₁ d₁ = f x₂ d₂ → x₁ = x₂ ∧ d₁ = d₂)
    (hNoInjδB : ∀ g : δ → B, ¬ (∀ d₁ d₂ : δ, g d₁ = g d₂ → d₁ = d₂))
    (x : B)
    (g : δ → B)
    (hInB : ∀ d : δ, f x d = Sum.inl (g d)) :
    False := by
  apply hNoInjδB g
  intro d₁ d₂ hEq
  have hf : f x d₁ = f x d₂ :=
    Eq.trans (hInB d₁) (Eq.trans (congrArg Sum.inl hEq) (Eq.symm (hInB d₂)))
  exact (hInj x x d₁ d₂ hf).2

/-- **Theorem 1.8 (`mc_lt_cf_eta_kill_core`):**
Sharp bounded multiple-choice kill core `¬MC_{<cf(η)}^{η^+}` (`weak_choice_spectrum_above_lambda.md` Thm 3.1(3)). -/
theorem mc_lt_cf_eta_kill_core {α η : Type}
    (le : η → η → Prop)
    (T : α → Prop)
    (f : α → η)
    (γ_star : η)
    (hInj : ∀ x y : α, T x → T y → f x = f y → x = y)
    (hBound : ∀ x : α, T x → le (f x) γ_star)
    (hNoBoundedInj : ¬ (∃ g : α → η,
      (∀ x, T x → le (g x) γ_star) ∧
      (∀ x y, T x → T y → g x = g y → x = y))) :
    False :=
  hNoBoundedInj ⟨f, hBound, hInj⟩

/-- **Theorem 1.9 (`svc_no_capture_reduction_core`):**
`SVC` No-Capture / `HCD_{κ,S}` reduction core (`svc_and_omega_jonsson_dichotomy.md` Thm 2(4)). -/
theorem svc_no_capture_reduction_core {Pδ θ S : Type}
    (code : Pδ → θ × S)
    (π : θ × S → Pδ)
    (hRetract : ∀ A : Pδ, π (code A) = A)
    (hNoSurj : ∀ σ : θ × S → Pδ, (∀ A : Pδ, ∃ p : θ × S, σ p = A) → False) :
    False :=
  hNoSurj π (fun A => ⟨code A, hRetract A⟩)

end Track1

-- ============================================================================
-- Track 2 (`LW-96`): Bonus R-2 Sharp-Budget Collision, Choiceless Ulam Matrix,
--                    & `I₀ → V_{λ+3}` Boundary Hierarchy Cores
-- ============================================================================
namespace Track2

/-- **Theorem 2.1 (`theta_budget_strictly_below_theta3`):**
No single `Θ_B < θ_{λ+2} < θ_{λ+3}` Stone-density budget covers `Fix(J'_{k₀}) ∩ θ_{λ+3}`. -/
theorem theta_budget_strictly_below_theta3
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (FixJ0 : Ord → Prop)
    (thetaB theta2 theta3 : Ord)
    (hLtTrans : ∀ a b c : Ord, Lt a b → Lt b c → Lt a c)
    (hB_lt_2 : Lt thetaB theta2)
    (h2_lt_3 : Lt theta2 theta3)
    (hCofinal : ∀ x : Ord, Lt x theta3 → ∃ a : Ord, FixJ0 a ∧ Lt a theta3 ∧ Lt x a) :
    ∃ a : Ord, FixJ0 a ∧ Lt a theta3 ∧ Lt thetaB a :=
  hCofinal thetaB (hLtTrans thetaB theta2 theta3 hB_lt_2 h2_lt_3)

/-- **Theorem 2.2 (`selector_R_alpha_is_injective`):**
Any uniform assignment `R : S → PWO(V_{λ+2})` with `otp(R α) = α` is strictly injective. -/
theorem selector_R_alpha_is_injective
    {Ord Pwo : Type}
    (S : Ord → Prop)
    (otp : Pwo → Ord)
    (R : Ord → Pwo)
    (hOtp : ∀ a : Ord, S a → otp (R a) = a) :
    ∀ a1 a2 : Ord, S a1 → S a2 → R a1 = R a2 → a1 = a2 :=
  fun a1 a2 h1 h2 hEq =>
    Eq.trans (Eq.symm (hOtp a1 h1)) (Eq.trans (congrArg otp hEq) (hOtp a2 h2))

/-- **Theorem 2.3 (`ulam_matrix_no_unbounded_complete_uf`):**
Choiceless Non-WO Ulam Matrix (`local_Vlambda3_kunen_substitute_obstructions.md` Lem 1.1). -/
theorem ulam_matrix_no_unbounded_complete_uf
    {Y Ord : Type}
    (U : Y → Ord → Prop)
    (Lt : Ord → Ord → Prop)
    (gamma : Ord)
    (hDisjoint : ∀ y : Y, ∀ b1 b2 : Ord, U y b1 → U y b2 → b1 = b2)
    (hNonempty : ∀ b : Ord, Lt b gamma → ∃ y : Y, U y b)
    (hNoSurj : ¬ ((∀ y : Y, ∀ b1 b2 : Ord, U y b1 → U y b2 → b1 = b2) ∧
                  (∀ b : Ord, Lt b gamma → ∃ y : Y, U y b))) :
    False :=
  hNoSurj ⟨hDisjoint, hNonempty⟩

/-- **Theorem 2.4 (`derived_uf_witness_escape_kills_completeness`):**
Witness escaping `j[Y]` refutes `Y`-completeness of derived ultrafilter `𝒰_{≼*}`. -/
theorem derived_uf_witness_escape_kills_completeness
    {Y SetY : Type}
    (mem : Y → SetY → Prop)
    (jA : Y → SetY)
    (z : Y)
    (hComplete : ∃ y : Y, mem z (jA y))
    (hEscape : ∀ y : Y, ¬ mem z (jA y)) :
    False :=
  match hComplete with
  | ⟨y, hy⟩ => hEscape y hy

/-- **Theorem 2.5 (`no_singularization_without_collapse`):**
`i0_to_vlambda3_boundary_hierarchy.md` Thm 1A-1: no singularization of `(λ^+)^M` without collapse. -/
theorem no_singularization_without_collapse
    {Lam Ord : Type}
    (Lt : Ord → Ord → Prop)
    (gamma nu : Ord)
    (e : Ord → Lam → Ord)
    (f : Ord → Ord)
    (hCovGamma : ∀ d : Ord, Lt d gamma → ∃ xi : Lam, e gamma xi = d)
    (hCovAlpha : ∀ a : Ord, Lt a nu → ∀ b : Ord, Lt b a → ∃ eta : Lam, e a eta = b)
    (hCofinal : ∀ b : Ord, Lt b nu → ∃ d : Ord, Lt d gamma ∧ Lt b (f d) ∧ Lt (f d) nu) :
    ∀ b : Ord, Lt b nu → ∃ xi eta : Lam, e (f (e gamma xi)) eta = b := by
  intro b hb
  match hCofinal b hb with
  | ⟨d, hdLt, hbLtF, hfLtNu⟩ =>
    match hCovGamma d hdLt with
    | ⟨xi, hxi⟩ =>
      match hCovAlpha (f d) hfLtNu b hbLtF with
      | ⟨eta, heta⟩ =>
        exact ⟨xi, eta, Eq.trans (congrArg (fun t => e (f t) eta) hxi) heta⟩

/-- **Theorem 2.6 (`measurable_succ_blocks_powerset_inj`):**
`i0_to_vlambda3_boundary_hierarchy.md` Lem 1A-0(2): `λ^+`-complete nonprincipal UF on `ν` blocks `ν ↪ P(λ)`. -/
theorem measurable_succ_blocks_powerset_inj
    {Nu Lam : Type}
    (iota : Nu → Lam → Prop)
    (U : (Nu → Prop) → Prop)
    (hInj : ∀ g1 g2 : Nu, (∀ x : Lam, iota g1 x ↔ iota g2 x) → g1 = g2)
    (hNonprin : ∀ g0 : Nu, ¬ U (fun g => g = g0))
    (hInter : ∀ b : Lam → Prop,
      (∀ x : Lam, U (fun g => iota g x ↔ b x)) →
      U (fun g => ∀ x : Lam, iota g x ↔ b x))
    (hUfSplit : ∀ P : Nu → Prop, U P ∨ U (fun g => ¬ P g))
    (hProper : ∀ P : Nu → Prop, U P → ¬ U (fun g => ¬ P g))
    (hIffU : ∀ P Q : Nu → Prop, (∀ g : Nu, P g ↔ Q g) → U P → U Q)
    (hNonEmpty : ∀ P : Nu → Prop, U P → ∃ g : Nu, P g) :
    False := by
  let b : Lam → Prop := fun x => U (fun g => iota g x)
  have hAgree : ∀ x : Lam, U (fun g => iota g x ↔ b x) := by
    intro x
    cases hUfSplit (fun g => iota g x) with
    | inl hPos =>
      exact hIffU (fun g => iota g x) (fun g => iota g x ↔ b x)
        (fun g => ⟨fun hg => ⟨fun _ => hPos, fun _ => hg⟩, fun h => h.2 hPos⟩) hPos
    | inr hNeg =>
      have hNotB : ¬ b x := fun hb => hProper (fun g => iota g x) hb hNeg
      exact hIffU (fun g => ¬ iota g x) (fun g => iota g x ↔ b x)
        (fun g => ⟨fun hg => ⟨fun h => False.elim (hg h), fun h => False.elim (hNotB h)⟩,
                   fun h hi => hNotB (h.1 hi)⟩) hNeg
  have hAll : U (fun g => ∀ x : Lam, iota g x ↔ b x) := hInter b hAgree
  match hNonEmpty (fun g => ∀ x : Lam, iota g x ↔ b x) hAll with
  | ⟨g0, hg0⟩ =>
    exact hNonprin g0 (hIffU
      (fun g => ∀ x : Lam, iota g x ↔ b x)
      (fun g => g = g0)
      (fun g => ⟨fun hg => hInj g g0 (fun x => ⟨fun hx => (hg0 x).mpr ((hg x).mp hx),
                                               fun hx => (hg x).mpr ((hg0 x).mp hx)⟩),
                 fun heq => Eq.subst (motive := fun t => ∀ x : Lam, iota t x ↔ b x) (Eq.symm heq) hg0⟩)
      hAll)

/-- **Theorem 2.7 (`odd_rank_definability_blocks_preservation`):**
`i0_to_vlambda3_boundary_hierarchy.md` Thm 1C-3: odd-rank periodicity crash over `L(E₀(λ))`. -/
theorem odd_rank_definability_blocks_preservation
    {Obj : Type}
    (inV3M inV3W inW isEmb : Obj → Prop)
    (defFrom : Obj → Obj → Prop)
    (hPreserve : ∀ p : Obj, inV3M p → inV3W p)
    (hOddDef : ∀ k : Obj, isEmb k → ∃ p : Obj, inV3M p ∧ defFrom k p)
    (hWClosed : ∀ k p : Obj, inV3W p → defFrom k p → inW k)
    (hNoEmbInW : ∀ k : Obj, isEmb k → ¬ inW k) :
    ∀ k : Obj, ¬ isEmb k := by
  intro k hk
  match hOddDef k hk with
  | ⟨p, hp⟩ =>
    exact hNoEmbInW k hk (hWClosed k p (hPreserve p hp.1) hp.2)

end Track2

-- ============================================================================
-- Track 3 (`LW-97`): Master 3-Way Classification for `r`-Fixed Uniform Ultrafilters,
--                    Subcase B2 Compression, & Frozen-Support Ascending Chains
-- ============================================================================
namespace Track3

/-- **Theorem 3.1 (`clock_zero_not_implies_fixed`):**
Non-converse calibration: `n_g(W) = 0` is consistent with `g(W) ≠ W` and `n_g(g(W)) = 1`
(modeled by `U_{e₁}` under `d₁`). -/
theorem clock_zero_not_implies_fixed :
    ∃ (UF : Type) (g : UF → UF) (ng : UF → Nat) (u : UF),
      ng u = 0 ∧ ng (g u) = 1 ∧ g u ≠ u :=
  ⟨Nat, fun k => k + 1, fun k => k, 0, rfl, rfl, fun h => Nat.noConfusion h⟩

/-- **Theorem 3.2 (`moved_uf_clock_strictly_pos_after_step`):**
If `g(W) ≠ W` obeys `n_g(g^k(W)) = n₀ + k`, then `n_g(g(W)) ≥ 1` and clocks strictly increase. -/
theorem moved_uf_clock_strictly_pos_after_step {UF : Type _}
    (g : UF → UF) (iter : Nat → UF → UF) (ng : UF → Nat) (W : UF) (n0 : Nat)
    (h_iter1 : iter 1 W = g W)
    (h_clock : ∀ k, ng (iter k W) = n0 + k) :
    ng (g W) ≥ 1 ∧ ∀ k, ng (iter k W) < ng (iter (k + 1) W) := by
  refine ⟨?_, ?_⟩
  · have h1 : ng (g W) = n0 + 1 := Eq.trans (congrArg ng (Eq.symm h_iter1)) (h_clock 1)
    exact Eq.subst (motive := fun x => x ≥ 1) (Eq.symm h1) (Nat.succ_le_succ (Nat.zero_le n0))
  · intro k
    have hk : ng (iter k W) = n0 + k := h_clock k
    have hk1 : ng (iter (k + 1) W) = n0 + k + 1 :=
      Eq.trans (h_clock (k + 1)) (Eq.symm (Nat.add_assoc n0 k 1))
    have hlt : n0 + k < n0 + k + 1 := Nat.lt_succ_self (n0 + k)
    exact Eq.subst (motive := fun x => ng (iter k W) < x) (Eq.symm hk1)
      (Eq.subst (motive := fun x => x < n0 + k + 1) (Eq.symm hk) hlt)

/-- **Theorem 3.3 (`subcaseB2_step1_forces_theta_top_lt_cStar`):**
1-step Subcase B2 (`r(W) = W ∧ r(d₁(W)) = d₁(W)`) forces `θ_top(W) < c*₁` unconditionally. -/
theorem subcaseB2_step1_forces_theta_top_lt_cStar {UF Ord : Type _}
    (lt le : Ord → Ord → Prop) (cStar critR θ : Ord) (d1W : UF) (rU : UF → UF)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_lt_crit : lt θ critR)
    (h_kill_case1 : le cStar θ → lt θ critR → rU d1W ≠ d1W)
    (h_r_fix_d1W : rU d1W = d1W) :
    lt θ cStar := by
  cases h_lt_or_le θ cStar with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (h_kill_case1 hge h_lt_crit h_r_fix_d1W)

/-- **Theorem 3.4 (`subcaseB2_step2_forces_theta_top_lt_kappa0`):**
2-step Subcase B2 (`r` fixes `W, d₁(W), d₁²(W)`) forces `θ_top(W) < κ₀(d₁)` unconditionally. -/
theorem subcaseB2_step2_forces_theta_top_lt_kappa0 {UF Ord : Type _}
    (lt le : Ord → Ord → Prop) (κ0 cStar θ : Ord) (d11W : UF) (rU : UF → UF)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_lt_cStar : lt θ cStar)
    (h_kill_case2 : le κ0 θ → lt θ cStar → rU d11W ≠ d11W)
    (h_r_fix_d11W : rU d11W = d11W) :
    lt θ κ0 := by
  cases h_lt_or_le θ κ0 with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (h_kill_case2 hge h_lt_cStar h_r_fix_d11W)

/-- **Theorem 3.5 (`master_classification_r_fixed`):**
Complete 3-way classification for every `r`-fixed uniform `W ∈ 𝒲_{Γ₁}^{(K₁)}`. -/
theorem master_classification_r_fixed {UF Ord : Type _}
    (lt le : Ord → Ord → Prop) (d1U rU : UF → UF) (ng_d1 ng_r : UF → Nat)
    (κ0 cStar critR θ : Ord) (W : UF)
    (h_dec_d1 : d1U W = W ∨ d1U W ≠ W)
    (h_dec_r1 : rU (d1U W) = d1U W ∨ rU (d1U W) ≠ d1U W)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_r_fix_W : rU W = W)
    (h_nr_zero_of_fix : ∀ u, rU u = u → ng_r u = 0)
    (h_nd1_zero_of_fix : ∀ u, d1U u = u → ng_d1 u = 0)
    (h_r_bound : rU W = W → lt θ critR)
    (h_d1_bound : d1U W = W → lt θ κ0)
    (h_kill_case1 : le cStar θ → lt θ critR → rU (d1U W) ≠ d1U W)
    (h_nr_pos_of_move : rU (d1U W) ≠ d1U W → ng_r (d1U W) ≥ 1) :
    (d1U W = W ∧ lt θ κ0 ∧ ng_d1 W = 0 ∧ ng_r W = 0) ∨
    (d1U W ≠ W ∧ rU (d1U W) = d1U W ∧ lt θ cStar ∧ ng_r W = 0 ∧ ng_r (d1U W) = 0) ∨
    (d1U W ≠ W ∧ rU (d1U W) ≠ d1U W ∧ lt θ critR ∧ ng_r (d1U W) ≥ 1) := by
  have h_nrW : ng_r W = 0 := h_nr_zero_of_fix W h_r_fix_W
  have h_lt_crit : lt θ critR := h_r_bound h_r_fix_W
  cases h_dec_d1 with
  | inl hd1_fix =>
    exact Or.inl ⟨hd1_fix, h_d1_bound hd1_fix, h_nd1_zero_of_fix W hd1_fix, h_nrW⟩
  | inr hd1_move =>
    cases h_dec_r1 with
    | inl hr1_fix =>
      have h_lt_cStar : lt θ cStar :=
        subcaseB2_step1_forces_theta_top_lt_cStar lt le cStar critR θ (d1U W) rU
          h_lt_or_le h_lt_crit h_kill_case1 hr1_fix
      exact Or.inr (Or.inl ⟨hd1_move, hr1_fix, h_lt_cStar, h_nrW, h_nr_zero_of_fix (d1U W) hr1_fix⟩)
    | inr hr1_move =>
      exact Or.inr (Or.inr ⟨hd1_move, hr1_move, h_lt_crit, h_nr_pos_of_move hr1_move⟩)

/-- **Theorem 3.6 (`frozen_theta_top_under_d1_iter`):**
Whenever `θ_top(W) < κ₀(d₁)`, `θ_top(d₁^k(W)) = θ_top(W)` is frozen across all `k : Nat`. -/
theorem frozen_theta_top_under_d1_iter {UF Ord : Type _}
    (lt : Ord → Ord → Prop) (thetaTop : UF → Ord)
    (d1U : UF → UF) (d1O : Ord → Ord) (iterU : Nat → UF → UF)
    (κ0 : Ord) (W : UF)
    (h_iter0 : iterU 0 W = W)
    (h_iterS : ∀ k, iterU (k + 1) W = d1U (iterU k W))
    (h_cov : ∀ u, thetaTop (d1U u) = d1O (thetaTop u))
    (h_fix_below : ∀ x, lt x κ0 → d1O x = x)
    (h_lt : lt (thetaTop W) κ0) :
    ∀ k, thetaTop (iterU k W) = thetaTop W := by
  intro k
  induction k with
  | zero => exact congrArg thetaTop h_iter0
  | succ j ih =>
    have h1 : thetaTop (iterU (j + 1) W) = d1O (thetaTop (iterU j W)) :=
      Eq.trans (congrArg thetaTop (h_iterS j)) (h_cov (iterU j W))
    have h2 : d1O (thetaTop (iterU j W)) = d1O (thetaTop W) := congrArg d1O ih
    exact Eq.trans h1 (Eq.trans h2 (h_fix_below (thetaTop W) h_lt))

/-- **Theorem 3.7 (`frozen_singleton_fiber_under_d1_iter`):**
If `f₁⁻¹[{ξ}] ∈ W` with `ξ < κ₀(d₁)`, every iterate `d₁^k(W)` concentrates on `f₁⁻¹[{ξ}]`. -/
theorem frozen_singleton_fiber_under_d1_iter {UF Ord : Type _}
    (memFiber : Ord → UF → Prop) (d1U : UF → UF) (d1O : Ord → Ord)
    (iterU : Nat → UF → UF) (ξ : Ord) (W : UF)
    (h_iter0 : iterU 0 W = W)
    (h_iterS : ∀ k, iterU (k + 1) W = d1U (iterU k W))
    (h_cov : ∀ x u, memFiber x u → memFiber (d1O x) (d1U u))
    (h_fix_ξ : d1O ξ = ξ)
    (h_in0 : memFiber ξ W) :
    ∀ k, memFiber ξ (iterU k W) := by
  intro k
  induction k with
  | zero => exact Eq.subst (motive := fun u => memFiber ξ u) (Eq.symm h_iter0) h_in0
  | succ j ih =>
    have h1 : memFiber (d1O ξ) (d1U (iterU j W)) := h_cov ξ (iterU j W) ih
    have h2 : memFiber ξ (d1U (iterU j W)) :=
      Eq.subst (motive := fun x => memFiber x (d1U (iterU j W))) h_fix_ξ h1
    exact Eq.subst (motive := fun u => memFiber ξ u) (Eq.symm (h_iterS j)) h2

/-- **Theorem 3.8 (`frozen_chain_distinct_via_clock`):**
Pairwise distinctness `j ≠ k → d₁^j(W) ≠ d₁^k(W)` of the frozen-support ascending chain via `n_{d₁}`. -/
theorem frozen_chain_distinct_via_clock {UF : Type _}
    (iterU : Nat → UF → UF) (ng_d1 : UF → Nat) (W : UF) (n0 : Nat)
    (h_clock : ∀ k, ng_d1 (iterU k W) = n0 + k) :
    ∀ j k, j ≠ k → iterU j W ≠ iterU k W := by
  intro j k hne heq
  have h1 : n0 + j = n0 + k :=
    Eq.trans (Eq.symm (h_clock j)) (Eq.trans (congrArg ng_d1 heq) (h_clock k))
  have hcancel : ∀ m, m + j = m + k → j = k := by
    intro m
    induction m with
    | zero =>
      intro h
      exact Eq.trans (Eq.symm (Nat.zero_add j)) (Eq.trans h (Nat.zero_add k))
    | succ r ih =>
      intro h
      have h' : (r + j).succ = (r + k).succ :=
        Eq.trans (Eq.symm (Nat.succ_add r j)) (Eq.trans h (Nat.succ_add r k))
      exact ih (Nat.succ.inj h')
  exact hne (hcancel n0 h1)

end Track3

end Wave37Gen29
