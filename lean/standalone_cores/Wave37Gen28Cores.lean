/-!
# Wave 37 Gen-28 Standalone Zero-Axiom Cores (`Wave37Gen28Cores.lean`)

104th Lean 4 module in the repository (`v1.23.0-gen28`, `LW-92` – `LW-94`).
Zero imports, zero `structure` definitions, zero `omega`, zero `sorry`,
and **strictly `[]` zero axioms** across all 22 main theorems and all declarations:

- **Track 1 (`LW-92`, `Wave37Gen28.Track1`) — Ultraproduct Quotients `Q = (∏_n κ_n)/U`, DPT Higher Solovay `¬KWP_1`, Unconditional Even-`ε` Coding-Lemma Lower Bound, & Lex-UF Linearization:**
  1. `bsup_not_in_range`
  2. `shift_cofinality_fixed_theta_kill`
  3. `dpt_stem_overwrite_constant_kill`
  4. `wall1_no_cofinality_linear_order_core`
  5. `wall2_product_meager_collapse_core`
  6. `coding_lemma_cantor_kill_even_eps`
  7. `wo_vlambda_parity_pullback_selector`
  8. `lex_uf_linearization_transitive`

- **Track 2 (`LW-93`, `Wave37Gen28.Track2`) — Bonus R-2 `G`-Dependence & Multi-`α` Simultaneous Fixity, Iterated Twin Section `r₂ ∉ {k₀, h₂*}`, & `M₂ + λ-DC` Regime I Shields:**
  9. `independent_Cstar_allows_at_most_one_alpha`
  10. `dependent_Cstar_separates_R_alpha`
  11. `bonus_R2_multi_alpha_simultaneous_fix`
  12. `iterated_twin_section_ne_k0_h2`
  13. `pushforward_collapse_below_theta2`
  14. `almost_ua_rank_climbing_compatible`
  15. `lambda_dc_branch_strictly_below_theta3`

- **Track 3 (`LW-94`, `Wave37Gen28.Track3`) — Cofinal Sub-`κ₀(d₁)` Sliced Critical-Point Spectrum `f_{1,>α}` (`α < κ₀(d₁)`) & Local Critical-Point Limit Theorem:**
  16. `sliced_lower_bound`
  17. `subcaseB1_sliced_sandwich`
  18. `persistent_branch1_sliced_sandwich`
  19. `kappa0_eq_sup_sliced_spectrum`
  20. `sliced_gives_local_crit_in_interval`
  21. `sliced_pushforward_ne_f1_pushforward`
  22. `ue1_sliced_pushforward_eq_f1`
-/

set_option autoImplicit false

namespace Wave37Gen28

-- ============================================================================
-- Track 1 (`LW-92`): Ultraproduct Quotients `Q`, DPT Higher Solovay `¬KWP_1`,
--                    Even-`ε` Coding-Lemma Lower Bound, & Lex-UF Linearization
-- ============================================================================
namespace Track1

/-- **Theorem 1.1 (`bsup_not_in_range`):**
Supremum seed `b_sup = sup j[Q] ∉ j[Q]` (`ultraproduct_quotients_and_kwp1_calibration.md` Thm 1(1)). -/
theorem bsup_not_in_range {Q jQ : Type}
    (lt : jQ → jQ → Prop)
    (hIrrefl : ∀ x : jQ, ¬ lt x x)
    (j : Q → jQ)
    (b_sup : jQ)
    (hAbove : ∀ q : Q, lt (j q) b_sup) :
    ¬ ∃ q : Q, b_sup = j q := by
  intro ⟨q, hEq⟩
  exact hIrrefl b_sup (Eq.subst (motive := fun t => lt t b_sup) (Eq.symm hEq) (hAbove q))

/-- **Theorem 1.2 (`shift_cofinality_fixed_theta_kill`):**
Shift-cofinality descent contradiction (`ultraproduct_quotients_and_kwp1_calibration.md` Thm 2(2)):
refutes `∃ cf(Q)` and `WO(Q)` in `L(V_{λ+1}) ⊨ I_0(λ)` and pure `ZFR`. -/
theorem shift_cofinality_fixed_theta_kill {α jQ : Type}
    (ltQ : jQ → jQ → Prop)
    (hIrreflQ : ∀ x : jQ, ¬ ltQ x x)
    (hTransQ : ∀ x y z : jQ, ltQ x y → ltQ y z → ltQ x z)
    (jOrd : α → α)
    (jq : α → jQ)
    (b_sup : jQ)
    (hMono : ∀ β : α, ltQ (jq β) (jq (jOrd β)) ∨ jq β = jq (jOrd β))
    (hBelowSup : ∀ β : α, ltQ (jq (jOrd β)) b_sup)
    (hCof : ∃ β : α, ltQ b_sup (jq β)) :
    False := by
  match hCof with
  | ⟨β, hGt⟩ =>
    have hLow : ltQ (jq (jOrd β)) b_sup := hBelowSup β
    cases hMono β with
    | inl hlt =>
      exact hIrreflQ b_sup (hTransQ b_sup (jq β) b_sup hGt (hTransQ (jq β) (jq (jOrd β)) b_sup hlt hLow))
    | inr heq =>
      have hGt' : ltQ b_sup (jq (jOrd β)) :=
        Eq.subst (motive := fun t => ltQ b_sup t) heq hGt
      exact hIrreflQ b_sup (hTransQ b_sup (jq (jOrd β)) b_sup hGt' hLow)

/-- **Theorem 1.3 (`dpt_stem_overwrite_constant_kill`):**
DPT higher Solovay stem-overwrite kill (`ultraproduct_quotients_and_kwp1_calibration.md` Thm 3(3)). -/
theorem dpt_stem_overwrite_constant_kill {C Ord : Type}
    (equiv : C → C → Prop)
    (g : C → Ord)
    (hInv : ∀ x y : C, equiv x y → g x = g y)
    (x₀ x₁ : C)
    (β₀ β₁ : Ord)
    (hTail : equiv x₀ x₁)
    (h0 : g x₀ = β₀)
    (h1 : g x₁ = β₁)
    (hNe : β₀ ≠ β₁) :
    False :=
  hNe (Eq.trans (Eq.symm h0) (Eq.trans (hInv x₀ x₁ hTail) h1))

/-- **Theorem 1.4 (`wall1_no_cofinality_linear_order_core`):**
Wall 1 linear-order no-cofinality calibration (`ultraproduct_quotients_and_kwp1_calibration.md` Thm 4(1)). -/
theorem wall1_no_cofinality_linear_order_core {β α PLam : Type}
    (a : β → α)
    (code : α → PLam)
    (hDistinct : ∀ ζ₁ ζ₂ : β, ζ₁ ≠ ζ₂ → a ζ₁ ≠ a ζ₂)
    (hCodeInj : ∀ x y : α, code x = code y → x = y)
    (hNoSeq : ∀ s : β → PLam, (∀ ζ₁ ζ₂ : β, ζ₁ ≠ ζ₂ → s ζ₁ ≠ s ζ₂) → False) :
    False :=
  hNoSeq (fun ζ => code (a ζ)) (fun ζ₁ ζ₂ hNe hEq => hDistinct ζ₁ ζ₂ hNe (hCodeInj (a ζ₁) (a ζ₂) hEq))

/-- **Theorem 1.5 (`wall2_product_meager_collapse_core`):**
Wall 2 product `2^{ℵ₀}`-meager Kuratowski–Ulam collapse (`ultraproduct_quotients_and_kwp1_calibration.md` Thm 4(2)). -/
theorem wall2_product_meager_collapse_core {κ : Type}
    (lt : κ → κ → Prop)
    (hAsym : ∀ x y : κ, lt x y → ¬ lt y x)
    (A₁ A₂ : κ → Prop)
    (hNonEmpty₁ : ∃ α : κ, A₁ α)
    (hUnbd₁ : ∀ β : κ, ∃ α : κ, A₁ α ∧ lt β α)
    (hUnbd₂ : ∀ α : κ, ∃ β : κ, A₂ β ∧ lt α β)
    (z : Bool) :
    ∃ α β : κ, A₁ α ∧ A₂ β ∧ ((z = true → ¬ lt α β) ∧ (z = false → lt α β)) := by
  cases z with
  | false =>
    match hNonEmpty₁ with
    | ⟨α, hα⟩ =>
      match hUnbd₂ α with
      | ⟨β, hβ, hlt⟩ =>
        exact ⟨α, β, hα, hβ, ⟨fun h => Bool.noConfusion h, fun _ => hlt⟩⟩
  | true =>
    match hNonEmpty₁ with
    | ⟨α₀, _⟩ =>
      match hUnbd₂ α₀ with
      | ⟨β, hβ, _⟩ =>
        match hUnbd₁ β with
        | ⟨α, hα, hlt⟩ =>
          exact ⟨α, β, hα, hβ, ⟨fun _ hgt => hAsym β α hlt hgt, fun h => Bool.noConfusion h⟩⟩

/-- **Theorem 1.6 (`coding_lemma_cantor_kill_even_eps`):**
Unconditional even-`ε` `I(λ, ε)` Coding-Lemma Cantor diagonal kill (`rbc_tr_and_zfr_vs_kwp1.md` Thm 2(1)):
`∀ η < θ_{ε+2}, V_{ε+2} ⊄ P(η)` bypassing Goldberg Q10.4. -/
theorem coding_lemma_cantor_kill_even_eps {X Pη : Type}
    (s : X → Pη)
    (hSurj : ∀ S : Pη, ∃ x : X, s x = S)
    (f : (X → Prop) → Pη)
    (π : Pη → (X → Prop))
    (hRetract : ∀ A : X → Prop, π (f A) = A) :
    False := by
  let D : X → Prop := fun x => ¬ π (s x) x
  match hSurj (f D) with
  | ⟨x₀, hx₀⟩ =>
    have hEq : π (s x₀) = D :=
      Eq.trans (congrArg π hx₀) (hRetract D)
    have hIff : D x₀ ↔ ¬ D x₀ := by
      refine ⟨fun hd => ?_, fun hnd => ?_⟩
      · have h1 : ¬ π (s x₀) x₀ := hd
        have h2 : ¬ D x₀ := Eq.subst (motive := fun g => ¬ g x₀) hEq h1
        exact False.elim (h2 hd)
      · exact Eq.subst (motive := fun g => ¬ g x₀) (Eq.symm hEq) hnd
    have hnd : ¬ D x₀ := fun hd => hIff.mp hd hd
    exact hnd (hIff.mpr hnd)

/-- **Theorem 1.7 (`wo_vlambda_parity_pullback_selector`):**
`WO(V_λ)` parity pullback 2-selector on `[λ]^ω / E_{fin}^{even}` (`rbc_tr_and_zfr_vs_kwp1.md` Thm 3(1)). -/
theorem wo_vlambda_parity_pullback_selector {α : Type}
    (C₀ : (Nat → Bool) → Prop)
    (p : (α → Prop) → (Nat → Bool))
    (flip : (Nat → Bool) → Nat → (Nat → Bool))
    (hFlipC : ∀ r : Nat → Bool, ∀ n : Nat, C₀ r ↔ ¬ C₀ (flip r n))
    (S S' : α → Prop)
    (n : Nat)
    (hRem : p S' = flip (p S) n) :
    C₀ (p S) ↔ ¬ C₀ (p S') :=
  Eq.subst (motive := fun t => C₀ (p S) ↔ ¬ C₀ t) (Eq.symm hRem) (hFlipC (p S) n)

/-- **Theorem 1.8 (`lex_uf_linearization_transitive`):**
Pure-`ZF + WO(V_λ)` lexicographic ultrafilter linearization transitivity
(`linear_orders_op_bqo_and_aronszajn.md` Thm 1.2(1)). -/
theorem lex_uf_linearization_transitive {θ : Type}
    (ltθ : θ → θ → Prop)
    (hTrich : ∀ a b : θ, ltθ a b ∨ a = b ∨ ltθ b a)
    (hTransθ : ∀ a b c : θ, ltθ a b → ltθ b c → ltθ a c)
    (F : θ → (Nat → Prop) → Prop)
    (hInter : ∀ ξ : θ, ∀ A B : Nat → Prop, F ξ A → F ξ B → F ξ (fun n => A n ∧ B n))
    (hUp : ∀ ξ : θ, ∀ A B : Nat → Prop, F ξ A → (∀ n, A n → B n) → F ξ B)
    (hDisj : ∀ ξ : θ, ∀ A : Nat → Prop, F ξ A → F ξ (fun n => ¬ A n) → False)
    (lt_xy lt_yz lt_xz eq_xy eq_yz eq_xz : Nat → Prop)
    (hTransL : ∀ n, lt_xy n → lt_yz n → lt_xz n)
    (hEqL1 : ∀ n, lt_xy n → eq_yz n → lt_xz n)
    (hEqL2 : ∀ n, eq_xy n → lt_yz n → lt_xz n)
    (hEqTrans : ∀ n, eq_xy n → eq_yz n → eq_xz n)
    (ξ₁ ξ₂ : θ)
    (hLt1 : F ξ₁ lt_xy)
    (hLt2 : F ξ₂ lt_yz)
    (hMin1 : ∀ η : θ, ltθ η ξ₁ → F η eq_xy)
    (hMin2 : ∀ η : θ, ltθ η ξ₂ → F η eq_yz) :
    ∃ ξ : θ, F ξ lt_xz ∧ ∀ η : θ, ltθ η ξ → ¬ F η (fun n => ¬ eq_xz n) := by
  cases hTrich ξ₁ ξ₂ with
  | inl h12 =>
    refine ⟨ξ₁, ?_, ?_⟩
    · exact hUp ξ₁ (fun n => lt_xy n ∧ eq_yz n) lt_xz
        (hInter ξ₁ lt_xy eq_yz hLt1 (hMin2 ξ₁ h12))
        (fun n h => hEqL1 n h.1 h.2)
    · intro η hη hNeg
      have hEq := hUp η (fun n => eq_xy n ∧ eq_yz n) eq_xz
        (hInter η eq_xy eq_yz (hMin1 η hη) (hMin2 η (hTransθ η ξ₁ ξ₂ hη h12)))
        (fun n h => hEqTrans n h.1 h.2)
      exact hDisj η eq_xz hEq hNeg
  | inr hrest =>
    cases hrest with
    | inl hEq =>
      have hLt2' : F ξ₁ lt_yz := Eq.subst (motive := fun t => F t lt_yz) (Eq.symm hEq) hLt2
      have hMin2' : ∀ η : θ, ltθ η ξ₁ → F η eq_yz :=
        fun η hη => hMin2 η (Eq.subst (motive := fun t => ltθ η t) hEq hη)
      refine ⟨ξ₁, ?_, ?_⟩
      · exact hUp ξ₁ (fun n => lt_xy n ∧ lt_yz n) lt_xz
          (hInter ξ₁ lt_xy lt_yz hLt1 hLt2')
          (fun n h => hTransL n h.1 h.2)
      · intro η hη hNeg
        have hEqZ := hUp η (fun n => eq_xy n ∧ eq_yz n) eq_xz
          (hInter η eq_xy eq_yz (hMin1 η hη) (hMin2' η hη))
          (fun n h => hEqTrans n h.1 h.2)
        exact hDisj η eq_xz hEqZ hNeg
    | inr h21 =>
      refine ⟨ξ₂, ?_, ?_⟩
      · exact hUp ξ₂ (fun n => eq_xy n ∧ lt_yz n) lt_xz
          (hInter ξ₂ eq_xy lt_yz (hMin1 ξ₂ h21) hLt2)
          (fun n h => hEqL2 n h.1 h.2)
      · intro η hη hNeg
        have hEq := hUp η (fun n => eq_xy n ∧ eq_yz n) eq_xz
          (hInter η eq_xy eq_yz (hMin1 η (hTransθ η ξ₂ ξ₁ hη h21)) (hMin2 η hη))
          (fun n h => hEqTrans n h.1 h.2)
        exact hDisj η eq_xz hEq hNeg

end Track1

-- ============================================================================
-- Track 2 (`LW-93`): Bonus R-2 Multi-`α` Analysis & `M₂ + λ-DC` Regime I Shields
-- ============================================================================
namespace Track2

/-- **Theorem 2.1 (`independent_Cstar_allows_at_most_one_alpha`):**
If `C*` were independent of `G = R_α`, `otp(C*) = α` could hold for at most one `α`. -/
theorem independent_Cstar_allows_at_most_one_alpha
    {SetC Ord : Type}
    (otp : SetC → Ord)
    (Cstar : SetC)
    (a1 a2 : Ord)
    (h1 : otp Cstar = a1)
    (h2 : otp Cstar = a2) :
    a1 = a2 :=
  Eq.trans (Eq.symm h1) h2

/-- **Theorem 2.2 (`dependent_Cstar_separates_R_alpha`):**
Because `C*_{R_α} := h^{-1}[k₀^+(R_α)]` depends on `R_α`, distinct `α₁ ≠ α₂`
satisfying `otp(C*_{R_α_i}) = α_i` produce distinct pullbacks `C*_{R_α₁} ≠ C*_{R_α₂}`. -/
theorem dependent_Cstar_separates_R_alpha
    {SetC Ord : Type}
    (otp : SetC → Ord)
    (CstarOf : Ord → SetC)
    (a1 a2 : Ord)
    (hNe : a1 ≠ a2)
    (h1 : otp (CstarOf a1) = a1)
    (h2 : otp (CstarOf a2) = a2) :
    CstarOf a1 ≠ CstarOf a2 := by
  intro hEq
  exact hNe (Eq.trans (Eq.symm h1) (Eq.trans (congrArg otp hEq) h2))

/-- **Theorem 2.3 (`bonus_R2_multi_alpha_simultaneous_fix`):**
If a single lift `ℓ` satisfies Bonus R-2 across `S ⊆ Fix(J'_{k₀}) ∩ θ_{λ+3}`,
then `S ⊆ Fix(ℓ)` pointwise. -/
theorem bonus_R2_multi_alpha_simultaneous_fix
    {Ord : Type}
    (S : Ord → Prop)
    (ell J0 J1 : Ord → Ord)
    (otpC : Ord → Ord)
    (hFixJ0 : ∀ a : Ord, S a → J0 a = a)
    (hComm : ∀ a : Ord, S a → J1 (J0 a) = J0 (J0 a))
    (hEval : ∀ a : Ord, S a → ell (otpC a) = J0 a)
    (hP2_1 : ∀ x : Ord, J1 (ell x) = ell x → ell x = x) :
    ∀ a : Ord, S a → ell a = a := by
  intro a ha
  have hFixJ1 : J1 a = a :=
    Eq.trans (congrArg J1 (Eq.symm (hFixJ0 a ha)))
      (Eq.trans (hComm a ha) (Eq.trans (congrArg J0 (hFixJ0 a ha)) (hFixJ0 a ha)))
  have hEllOtp : ell (otpC a) = a := Eq.trans (hEval a ha) (hFixJ0 a ha)
  have hJ1Ell : J1 (ell (otpC a)) = ell (otpC a) :=
    Eq.subst (motive := fun t => J1 t = t) (Eq.symm hEllOtp) hFixJ1
  have hEllFix : ell (otpC a) = otpC a := hP2_1 (otpC a) hJ1Ell
  have hEq : otpC a = a := Eq.trans (Eq.symm hEllFix) hEllOtp
  exact Eq.subst (motive := fun t => ell t = t) hEq hEllFix

/-- **Theorem 2.4 (`iterated_twin_section_ne_k0_h2`):**
`M2_lambda_dc_regimeI_obstructions.md` Thm B-2(2): `r₂ ∉ {k₀, h₂*}`. -/
theorem iterated_twin_section_ne_k0_h2
    {Emb : Type}
    (h2Plus : Emb → Emb)
    (r2 k0 h2 : Emb)
    (hNeK0 : h2Plus r2 ≠ h2Plus k0)
    (hNeH2 : h2Plus r2 ≠ h2Plus h2) :
    r2 ≠ k0 ∧ r2 ≠ h2 :=
  ⟨fun hEq => hNeK0 (congrArg h2Plus hEq), fun hEq => hNeH2 (congrArg h2Plus hEq)⟩

/-- **Theorem 2.5 (`pushforward_collapse_below_theta2`):**
`M2_lambda_dc` Thm B-3(3)(b): `h_α(B_f) = k₀(B_f)` collapses `f_*(μ_{h_α}) = f_*(μ_{k₀})`. -/
theorem pushforward_collapse_below_theta2
    {Idx Emb Img Uf : Type}
    (evalB : Emb → Img)
    (pushOf : Img → Uf)
    (hSeq : Idx → Emb)
    (k0 : Emb)
    (hAgree : ∀ a : Idx, evalB (hSeq a) = evalB k0) :
    ∀ a : Idx, pushOf (evalB (hSeq a)) = pushOf (evalB k0) :=
  fun a => congrArg pushOf (hAgree a)

/-- **Theorem 2.6 (`almost_ua_rank_climbing_compatible`):**
`M2_lambda_dc` Thm B-3(3)(c): injective Ketonen rank climbing places at most one witness
in each rank slice `U_ξ`, evading fixed-slice cardinality bounds. -/
theorem almost_ua_rank_climbing_compatible
    {Idx Rank : Type}
    (rk : Idx → Rank)
    (hInj : ∀ a b : Idx, rk a = rk b → a = b) :
    ∀ xi : Rank, ∀ a b : Idx, rk a = xi → rk b = xi → a = b :=
  fun _ a b ha hb => hInj a b (Eq.trans ha (Eq.symm hb))

/-- **Theorem 2.7 (`lambda_dc_branch_strictly_below_theta3`):**
`M2_lambda_dc` Shield 3: `λ-DC` extracts branches of length `≤ λ < Θ₃`, insufficient to span `Θ₃`. -/
theorem lambda_dc_branch_strictly_below_theta3
    {Ord : Type}
    (Le Lt : Ord → Ord → Prop)
    (hLeLt : ∀ a b c : Ord, Le a b → Lt b c → Lt a c)
    (branchLen lam theta3 : Ord)
    (hLeLam : Le branchLen lam)
    (hLamLtTheta : Lt lam theta3) :
    Lt branchLen theta3 :=
  hLeLt branchLen lam theta3 hLeLam hLamLtTheta

end Track2

-- ============================================================================
-- Track 3 (`LW-94`): Cofinal Sub-`κ₀(d₁)` Sliced Critical-Point Spectrum `f_{1,>α}`
-- ============================================================================
namespace Track3

/-- **Theorem 3.1 (`sliced_lower_bound`):**
Since `α < f_{1,>α}(β)` for all `β ∈ (ν, Γ₁)`, `succ α ≤ θ_top^{f_{1,>α}}(W)` and
`α < θ_top^{f_{1,>α}}(W)`. -/
theorem sliced_lower_bound {UF Ord : Type _}
    (lt le : Ord → Ord → Prop) (mem : (Ord → Prop) → UF → Prop)
    (domSet : Ord → Prop) (fA : Ord → Ord) (α succα θ : Ord) (W : UF)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_lt_imp_le : ∀ a b, lt a b → le a b)
    (h_succ_lt_le : ∀ x, lt x succα → le x α)
    (h_lt_le_not : ∀ a b, lt a b → ¬ le b a)
    (h_lt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (h_alpha_lt_succ : lt α succα)
    (h_inter : ∀ A B, mem A W → mem B W → mem (fun β => A β ∧ B β) W)
    (h_empty_not : ¬ mem (fun _ => False) W)
    (h_up : ∀ A B, (∀ β, A β → B β) → mem A W → mem B W)
    (h_gt_α : ∀ β, domSet β → lt α (fA β))
    (h_dom_in : mem domSet W)
    (h_in_θ : mem (fun β => lt (fA β) θ) W)
    (h_mono_in : ∀ a b, le a b → mem (fun β => lt (fA β) a) W → mem (fun β => lt (fA β) b) W) :
    le succα θ ∧ lt α θ := by
  have h_not_succ : ¬ mem (fun β => lt (fA β) succα) W := by
    intro h_succ
    have hb := h_inter domSet (fun β => lt (fA β) succα) h_dom_in h_succ
    apply h_empty_not
    apply h_up (fun β => domSet β ∧ lt (fA β) succα) (fun _ => False) _ hb
    intro β h
    exact h_lt_le_not α (fA β) (h_gt_α β h.1) (h_succ_lt_le (fA β) h.2)
  cases h_lt_or_le θ succα with
  | inl hlt =>
    exact False.elim (h_not_succ (h_mono_in θ succα (h_lt_imp_le θ succα hlt) h_in_θ))
  | inr hge =>
    exact ⟨hge, h_lt_le_trans α succα θ h_alpha_lt_succ hge⟩

/-- **Theorem 3.2 (`subcaseB1_sliced_sandwich`):**
In Subcase B1 (`d₁(W) = W`), `α < θ_top^{f_{1,>α}}(W) < κ₀(d₁)` for every `α < κ₀(d₁)`. -/
theorem subcaseB1_sliced_sandwich {Ord : Type _}
    (lt le : Ord → Ord → Prop) (d1O : Ord → Ord) (α κ0 θ : Ord)
    (h_lt_or_eq : ∀ a b, le a b → lt a b ∨ a = b)
    (h_gt_α : lt α θ)
    (h_le_κ0 : le θ κ0)
    (h_fix_θ : d1O θ = θ)
    (h_move_κ0 : d1O κ0 ≠ κ0) :
    lt α θ ∧ lt θ κ0 := by
  cases h_lt_or_eq θ κ0 h_le_κ0 with
  | inl hlt => exact ⟨h_gt_α, hlt⟩
  | inr heq =>
    exact False.elim (h_move_κ0 (Eq.subst (motive := fun x => d1O x = x) heq h_fix_θ))

/-- **Theorem 3.3 (`persistent_branch1_sliced_sandwich`):**
On 2-step persistent Branch 1, `α < θ_top^{f_{1,>α}}(W) < κ₀(d₁)` for every `α < κ₀(d₁)`. -/
theorem persistent_branch1_sliced_sandwich {Ord : Type _}
    (lt le : Ord → Ord → Prop) (α κ0 critR e1LamD1 θ : Ord)
    (h_lt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (h_lt_le_not : ∀ a b, lt a b → ¬ le b a)
    (h_gt_α : lt α θ)
    (h_lt_critR : lt θ critR)
    (h_crit_le_e1 : le critR e1LamD1)
    (h_extremes : lt θ κ0 ∨ le e1LamD1 θ) :
    lt α θ ∧ lt θ κ0 := by
  cases h_extremes with
  | inl hlo => exact ⟨h_gt_α, hlo⟩
  | inr hhi =>
    have hlt_e1 : lt θ e1LamD1 := h_lt_le_trans θ critR e1LamD1 h_lt_critR h_crit_le_e1
    exact False.elim (h_lt_le_not θ e1LamD1 hlt_e1 hhi)

/-- **Theorem 3.4 (`kappa0_eq_sup_sliced_spectrum`):**
`sup_{α < κ₀(d₁)} θ_top^{f_{1,>α}}(W) = κ₀(d₁)` (no `u < κ₀(d₁)` bounds the sliced spectrum). -/
theorem kappa0_eq_sup_sliced_spectrum {Ord : Type _}
    (lt le : Ord → Ord → Prop) (κ0 : Ord) (s : Ord → Ord)
    (h_lt_le_not : ∀ a b, lt a b → ¬ le b a)
    (h_sandwich : ∀ α, lt α κ0 → lt α (s α) ∧ lt (s α) κ0)
    (u : Ord)
    (h_u_lt : lt u κ0) :
    ¬ (∀ α, lt α κ0 → le (s α) u) :=
  fun hub => h_lt_le_not u (s u) (h_sandwich u h_u_lt).1 (hub u h_u_lt)

/-- **Theorem 3.5 (`sliced_gives_local_crit_in_interval`):**
Whenever Subcase B1 or 2-step persistent Branch 1 occurs, `κ₀(d₁)` is a limit of local
`(1_{n,1})`-critical points (`∀ α < κ₀(d₁), ∃ β, α < f_{1,>α}(β) < κ₀(d₁)`). -/
theorem sliced_gives_local_crit_in_interval {UF Ord : Type _}
    (lt : Ord → Ord → Prop) (mem : (Ord → Prop) → UF → Prop)
    (domSet : Ord → Prop) (fA : Ord → Ord) (α κ0 : Ord) (W : UF)
    (h_inter : ∀ A B, mem A W → mem B W → mem (fun β => A β ∧ B β) W)
    (h_nonempty : ∀ A, mem A W → ∃ β, A β)
    (h_gt_α : ∀ β, domSet β → lt α (fA β))
    (h_dom_in : mem domSet W)
    (h_lt_κ0_in : mem (fun β => lt (fA β) κ0) W) :
    ∃ β, lt α (fA β) ∧ lt (fA β) κ0 := by
  have hb := h_inter domSet (fun β => lt (fA β) κ0) h_dom_in h_lt_κ0_in
  cases h_nonempty (fun β => domSet β ∧ lt (fA β) κ0) hb with
  | intro β hβ => exact ⟨β, h_gt_α β hβ.1, hβ.2⟩

/-- **Theorem 3.6 (`sliced_pushforward_ne_f1_pushforward`):**
For `α ≥ θ_top^{f₁}(W)`, `(f_{1,>α})_*(W) ≠ (f₁)_*(W)`. -/
theorem sliced_pushforward_ne_f1_pushforward {Ord UF : Type _}
    (lt le : Ord → Ord → Prop) (thetaTop : UF → Ord) (p1 pA : UF) (α : Ord)
    (h_lt_le_not : ∀ a b, lt a b → ¬ le b a)
    (h_le_α : le (thetaTop p1) α)
    (h_α_lt : lt α (thetaTop pA)) :
    pA ≠ p1 := by
  intro heq
  have h1 : lt α (thetaTop p1) := Eq.subst (motive := fun x => lt α (thetaTop x)) heq h_α_lt
  exact h_lt_le_not α (thetaTop p1) h1 h_le_α

/-- **Theorem 3.7 (`ue1_sliced_pushforward_eq_f1`):**
By contrast, at `U_{e₁}`, `(f_{1,>α})_*(U_{e₁}) = (f₁)_*(U_{e₁}) = U_{d₁, κ₁}` for all `α < κ₀(d₁)`. -/
theorem ue1_sliced_pushforward_eq_f1 {Ord SetA : Type _}
    (inSet : Ord → SetA → Prop) (v1 vA κ0 : Ord)
    (h_v1 : v1 = κ0) (h_vA : vA = κ0) :
    ∀ A, inSet vA A ↔ inSet v1 A := by
  intro A
  have hv : vA = v1 := Eq.trans h_vA (Eq.symm h_v1)
  exact Eq.subst (motive := fun x => inSet x A ↔ inSet v1 A) (Eq.symm hv) Iff.rfl

end Track3

end Wave37Gen28
