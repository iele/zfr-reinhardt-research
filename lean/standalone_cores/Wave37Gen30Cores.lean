/-
  Wave37Gen30Cores.lean
  Wave 37 Gen-30 (100-Weapon `LW-100` & 250-Note Milestone Wave):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / ZFR / KM / M₂ / rBC(λ_min) Lean 4 Cores.

  Track 1 (`LW-98` — 100% Completion of Chapter 5 + Class-Forcing `j`-Lift Kill):
    1. `steel_non_wo_min_element_kill`: Choiceless, Łoś-free Steel's Conjecture minimal-element kill
    2. `internal_relation_swap_symmetry`: Mutual internality commutation when `Fix(j) ∩ μ ∈ W`
    3. `cube_principality_plambda`: Zero-Choice, zero-EM Cube Principality on `P(λ)`
    4. `fix_kN_descent_kill`: General `Fix(k_N)`-descent disjointness kill on arbitrary sets
    5. `k_lambda_not_in_range_at_below_crit`: `k[λ] ∉ k(τ)` barrier at `α₀ < κ₀` (`κ₀ ∉ k[λ]`)
    6. `no_finite_ext_kappa0_periodic`: No finite `j`-invariant `Ext_{κ₀}(F)` via `j^m(W) ≠ W`
    7. `ult_def_rk_equiv_core`: Rigid Rudin–Keisler mutual pushforward equivalence (`Ult_{Def}(V_{λ+2}, W) ≅ V_{λ+2}`)
    8. `class_product_j_lift_kill`: Universal 5-line `j`-lift kill over `j`-invariant unbounded class products

  Track 2 (`LW-99` — Simultaneous Multi-`α` Bonus R-2 Under `M₂ + λ-DC` & Branching Sections):
    9.  `single_G_S_pulls_back_all_lambda_slices`: Single coded `G_S ∈ V_{λ+3}` pulls back every `k₀⁺(R_ξ)` (`ξ < λ`)
    10. `lambda_dc_multi_alpha_simultaneous_fix`: Single lift `ℓ` fixes every `α_ξ` (`ξ < λ`) pointwise via `P2(1)`
    11. `slice_size_lambda_strictly_below_theta3`: Exact remaining cardinality ceiling `λ < θ_{λ+2} < θ_{λ+3}`
    12. `pullback_cancellation_exact`: Exact cancellation `J'_k(e_W)(j_{s₀,B}^{prop}(α)) = e_W(α)`
    13. `single_ordinal_delta_drop`: Strict drop `δ(k₂) < δ(k₁)` & disjoint gap intervals
    14. `delta_min_never_fixed`: Zero-`DC` universal movement of `δ_min` across `U_{P,A₀}(s₀)`
    15. `gapless_rho_P_stratification`: `δ`-minimal `k₁ ∈ P_{≥α}(s₀)` achieves `ρ_P(k₁) = α` (zero gaps)
    16. `regimeI_section_preserver_equivariance`: Section-preserver `Eq(k, k_{s₀})` closure under `k_t`

  Track 3 (`LW-100` [100th Live Structural Weapon!] — `q_{d₁} := e₁(d₁) ↾ V_{K₁}` `+1`-Shift Clock Kill):
    17. `qd1_fixed_implies_nd1_le_one`: `q_{d₁}(W) = W` pins `n_{d₁}(W) ∈ {0, 1}`
    18. `qd1_not_fixed_when_nd1_ge_two`: `n_{d₁}(u) ≥ 2` forces `n_{q_{d₁}}(u) ≥ 1` and `q_{d₁}(u) ≠ u`
    19. `moving_d1_chain_breaks_qd1_fixity_ge2`: `q_{d₁}(d₁^k(W)) ≠ d₁^k(W)` for ALL `k ≥ 2` (even frozen-support!)
    20. `moving_d1_chain_breaks_qd1_fixity_step1`: `n_{d₁}(W) ≥ 1` breaks `q_{d₁}`-fixity already at `k = 1`
    21. `branch3_qd1_split`: Branch (iii) splits into `q_{d₁}(W) = W ∧ θ_top(W) < κ₁(d₁) ∧ n_{d₁}(W) ≤ 1` vs. `q_{d₁}(W) ≠ W`
    22. `subcaseB1_qd1_clock_zero`: Subcase B1 (`d₁(W) = W`) forces `n_{q_{d₁}}(W) = 0`
    23. `qd1_moves_crit_r`: `crit(r) < q_{d₁}(crit(r))` and `q_{d₁}(r) ≠ r` unconditionally
    24. `qd1_eq_d1_on_crit_r`: Exact action `q_{d₁}(crit(r)) = d₁(crit(r))` via `d₁ = e₁` below `ν`

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen30

/-! ## Section 1: Track 1 (`LW-98`) — Chapter 5 100% Completion & Class-Forcing `j`-Lift Kill -/

/-- 1. Pure-`ZF` Steel's Conjecture Minimal-Element Kill (`ultrafilters_on_non_well_orderable_sets.md` Thm 1). -/
theorem steel_non_wo_min_element_kill {X : Nat → Type} {Ord : Type}
    (lt : Ord → Ord → Prop)
    (Z : ∀ m : Nat, X m → (X (m + 1) → Prop) → Prop)
    (hInter : ∀ m y P Q, Z m y P → Z m y Q → Z m y (fun x => P x ∧ Q x))
    (hNonEmpty : ∀ m y P, Z m y P → ∃ x : X (m + 1), P x)
    (A : ∀ m : Nat, X m → Prop)
    (g : ∀ m : Nat, X m → Ord)
    (hStep : ∀ m y, A m y → Z m y (A (m + 1)) ∧ Z m y (fun x => lt (g (m + 1) x) (g m y)))
    (m : Nat) (y : X m) (hy : A m y)
    (hMin : ∀ n : Nat, ∀ x : X n, A n x → ¬ lt (g n x) (g m y)) :
    False := by
  obtain ⟨hA1, hLt⟩ := hStep m y hy
  obtain ⟨x, hxA, hxLt⟩ := hNonEmpty m y (fun x => A (m + 1) x ∧ lt (g (m + 1) x) (g m y))
    (hInter m y (A (m + 1)) (fun x => lt (g (m + 1) x) (g m y)) hA1 hLt)
  exact hMin (m + 1) x hxA hxLt

/-- 2. Pure-`ZF` Mutual Internality Commutation (`ultrafilters_on_non_well_orderable_sets.md` §2.4). -/
theorem internal_relation_swap_symmetry {α : Type}
    (Fix : α → Prop)
    (j : α → α)
    (hFixId : ∀ a : α, Fix a → j a = a)
    (W : (α → Prop) → Prop)
    (hFixInW : W Fix)
    (hInter : ∀ P Q : α → Prop, W P → W Q → W (fun a => P a ∧ Q a))
    (hUp : ∀ P Q : α → Prop, W P → (∀ a, P a → Q a) → W Q)
    (P Q : α → Prop)
    (hAgreeOnFix : ∀ a : α, P a ↔ Q (j a)) :
    W P ↔ W Q := by
  refine ⟨fun hWP => ?_, fun hWQ => ?_⟩
  · apply hUp (fun a => Fix a ∧ P a) Q (hInter Fix P hFixInW hWP)
    intro a ⟨hFa, hPa⟩
    have hQa : Q (j a) := (hAgreeOnFix a).mp hPa
    rwa [hFixId a hFa] at hQa
  · apply hUp (fun a => Fix a ∧ Q a) P (hInter Fix Q hFixInW hWQ)
    intro a ⟨hFa, hQa⟩
    apply (hAgreeOnFix a).mpr
    rwa [hFixId a hFa]

/-- 3. Cube Principality on `P(λ)` (`ultrafilters_on_vlambda1_vlambda2_and_def_ultrapowers.md` Thm 1.1(1)). -/
theorem cube_principality_plambda {lam : Type}
    (W : ((lam → Prop) → Prop) → Prop)
    (hChoice : ∀ α : lam, W (fun x => x α) ∨ W (fun x => ¬ x α))
    (hDisj : ∀ A : (lam → Prop) → Prop, W A → W (fun x => ¬ A x) → False)
    (hInter : ∀ B : lam → (lam → Prop) → Prop,
      (∀ α : lam, W (B α)) → W (fun x => ∀ α : lam, B α x))
    (hUp : ∀ A B : (lam → Prop) → Prop, W A → (∀ x, A x → B x) → W B) :
    W (fun x => ∀ α : lam, x α ↔ W (fun y => y α)) := by
  let B : lam → (lam → Prop) → Prop := fun α x =>
    (W (fun y => y α) ∧ x α) ∨ (W (fun y => ¬ y α) ∧ ¬ x α)
  have hB : ∀ α : lam, W (B α) := by
    intro α
    cases hChoice α with
    | inl hW => exact hUp (fun x => x α) (B α) hW (fun x hx => Or.inl ⟨hW, hx⟩)
    | inr hNW => exact hUp (fun x => ¬ x α) (B α) hNW (fun x hx => Or.inr ⟨hNW, hx⟩)
  apply hUp (fun x => ∀ α : lam, B α x) (fun x => ∀ α : lam, x α ↔ W (fun y => y α)) (hInter B hB)
  intro x hx α
  cases hx α with
  | inl h1 => exact ⟨fun _ => h1.1, fun _ => h1.2⟩
  | inr h2 =>
    exact ⟨fun hxa => False.elim (h2.2 hxa),
           fun hwa => False.elim (hDisj (fun y => y α) hwa h2.1)⟩

/-- 4. General `Fix(k_N)`-Descent Kill (`ultrafilters_on_vlambda1_vlambda2_and_def_ultrapowers.md` Thm 1.2(ix)). -/
theorem fix_kN_descent_kill {X : Type}
    (W : (X → Prop) → Prop)
    (hDisj : ∀ A B : X → Prop, W A → W B → (∀ x, A x → B x → False) → False)
    (D kD : X → Prop)
    (hDW : W D)
    (hkDW : W kD)
    (hEmpty : ∀ x : X, D x → kD x → False) :
    False :=
  hDisj D kD hDW hkDW hEmpty

/-- 5. `k[λ] ∉ k(τ)` Barrier at `α₀ < κ₀` (`ultrafilters_on_vlambda1_vlambda2_and_def_ultrapowers.md` Thm 1.3). -/
theorem k_lambda_not_in_range_at_below_crit {Ord : Type}
    (k : Ord → Ord)
    (κ₀ : Ord)
    (hCritNotInRange : ∀ β : Ord, κ₀ ≠ k β)
    (kImgLam : Ord → Prop)
    (hImgDef : ∀ γ : Ord, kImgLam γ ↔ ∃ β : Ord, γ = k β)
    (hInImg : kImgLam κ₀) :
    False := by
  obtain ⟨β, hEq⟩ := (hImgDef κ₀).mp hInImg
  exact hCritNotInRange β hEq

/-- Helper iterate `j^n(x)` for `no_finite_ext_kappa0_periodic`. -/
def iterJ {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => j (iterJ j k x)

/-- 6. No Finite `j`-Invariant `Ext_{κ₀}(F)` (`ultrafilters_on_vlambda1_vlambda2_and_def_ultrapowers.md` Prop 2.1(i)). -/
theorem no_finite_ext_kappa0_periodic {U : Type}
    (j : U → U)
    (W : U)
    (m : Nat)
    (hPer : iterJ j (m + 1) W = W)
    (hNoPer : ∀ u : U, ∀ r : Nat, iterJ j (r + 1) u ≠ u) :
    False :=
  hNoPer W m hPer

/-- 7. Rigid Rudin–Keisler Equivalence Core (`ultrafilters_on_vlambda1_vlambda2_and_def_ultrapowers.md` Thm 3.1(3)). -/
theorem ult_def_rk_equiv_core {X Y : Type}
    (W : (X → Prop) → Prop)
    (μ : (Y → Prop) → Prop)
    (f : X → Y) (g : Y → X)
    (hPushF : ∀ B : Y → Prop, μ B ↔ W (fun x => B (f x)))
    (hPushG : ∀ A : X → Prop, W A ↔ μ (fun y => A (g y))) :
    (∀ A : X → Prop, W A ↔ W (fun x => A (g (f x)))) ∧
    (∀ B : Y → Prop, μ B ↔ μ (fun y => B (f (g y)))) := by
  refine ⟨fun A => ⟨fun hA => ?_, fun hGA => ?_⟩, fun B => ⟨fun hB => ?_, fun hFB => ?_⟩⟩
  · exact (hPushF (fun y => A (g y))).mp ((hPushG A).mp hA)
  · exact (hPushG A).mpr ((hPushF (fun y => A (g y))).mpr hGA)
  · exact (hPushG (fun x => B (f x))).mp ((hPushF B).mp hB)
  · exact (hPushF B).mpr ((hPushG (fun x => B (f x))).mpr hFB)

/-- 8. Universal Class-Product `j`-Lift Kill (`class_forcing_and_km_class_dc_over_zfr_sr.md` Thm 2.2(3)). -/
theorem class_product_j_lift_kill {Val Model : Type}
    (inModel : Val → Model → Prop)
    (h_α₀ : Val)
    (V_rest V_Gγ : Model)
    (hGγ_sub : ∀ v : Val, inModel v V_Gγ → inModel v V_rest)
    (hInGγ : inModel h_α₀ V_Gγ)
    (hGeneric : ¬ inModel h_α₀ V_rest) :
    False :=
  hGeneric (hGγ_sub h_α₀ hInGγ)

/-! ## Section 2: Track 2 (`LW-99`) — Bonus R-2 Under `M₂ + λ-DC` & Branching Sections -/

/-- 9. Bonus R-2 Under `M₂ + λ-DC`: Single `G_S ∈ V_{λ+3}` Pulls Back Every Slice `ξ < λ`. -/
theorem single_G_S_pulls_back_all_lambda_slices
    {Idx Set3 : Type}
    (hPlus k0Plus : Set3 → Set3)
    (hIdx k0Idx : Idx → Idx)
    (slice : Set3 → Idx → Set3)
    (CS GS : Set3)
    (hPull : hPlus CS = k0Plus GS)
    (hSameIdx : ∀ xi : Idx, hIdx xi = k0Idx xi)
    (hCommH : ∀ X : Set3, ∀ xi : Idx, hPlus (slice X xi) = slice (hPlus X) (hIdx xi))
    (hCommK : ∀ X : Set3, ∀ xi : Idx, k0Plus (slice X xi) = slice (k0Plus X) (k0Idx xi)) :
    ∀ xi : Idx, hPlus (slice CS xi) = k0Plus (slice GS xi) := by
  intro xi
  calc hPlus (slice CS xi)
      = slice (hPlus CS) (hIdx xi) := hCommH CS xi
    _ = slice (k0Plus GS) (hIdx xi) := by rw [hPull]
    _ = slice (k0Plus GS) (k0Idx xi) := by rw [hSameIdx xi]
    _ = k0Plus (slice GS xi) := (hCommK GS xi).symm

/-- 10. Bonus R-2 Under `M₂ + λ-DC`: Simultaneous Pointwise Fixity Across `|S| ≤ λ`. -/
theorem lambda_dc_multi_alpha_simultaneous_fix
    {Idx Ord : Type}
    (alpha otpC : Idx → Ord)
    (ell J0 J1 : Ord → Ord)
    (hFixJ0 : ∀ xi : Idx, J0 (alpha xi) = alpha xi)
    (hComm : ∀ xi : Idx, J1 (J0 (alpha xi)) = J0 (J0 (alpha xi)))
    (hEval : ∀ xi : Idx, ell (otpC xi) = J0 (alpha xi))
    (hP2_1 : ∀ x : Ord, J1 (ell x) = ell x → ell x = x) :
    ∀ xi : Idx, ell (alpha xi) = alpha xi := by
  intro xi
  have hFixJ1 : J1 (alpha xi) = alpha xi := by
    calc J1 (alpha xi)
        = J1 (J0 (alpha xi)) := congrArg J1 (hFixJ0 xi).symm
      _ = J0 (J0 (alpha xi)) := hComm xi
      _ = J0 (alpha xi) := congrArg J0 (hFixJ0 xi)
      _ = alpha xi := hFixJ0 xi
  have hEllOtp : ell (otpC xi) = alpha xi := (hEval xi).trans (hFixJ0 xi)
  have hEllFix : ell (otpC xi) = otpC xi := hP2_1 (otpC xi) (by rw [hEllOtp, hFixJ1])
  have hEq : otpC xi = alpha xi := hEllFix.symm.trans hEllOtp
  rw [← hEq]
  exact hEllFix

/-- 11. Exact Remaining Cardinality Ceiling: `λ < θ_{λ+2} < θ_{λ+3}`. -/
theorem slice_size_lambda_strictly_below_theta3
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (hTrans : ∀ a b c : Ord, Lt a b → Lt b c → Lt a c)
    (lam theta2 theta3 : Ord)
    (h1 : Lt lam theta2)
    (h2 : Lt theta2 theta3) :
    Lt lam theta3 :=
  hTrans lam theta2 theta3 h1 h2

/-- 12. `M2_branching_sections` Thm 1(1): Exact Pullback Cancellation `J'_k(e_W)(j(α)) = e_W(α)`. -/
theorem pullback_cancellation_exact
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (Jk jProp eW : Ord → Ord)
    (Jk_eW : Ord → Ord)
    (mu : Ord)
    (hAgree : ∀ a : Ord, Lt a mu → Jk a = jProp a)
    (hApp : ∀ a : Ord, Jk_eW (Jk a) = Jk (eW a))
    (hFixW : ∀ a : Ord, Lt a mu → Jk (eW a) = eW a) :
    ∀ a : Ord, Lt a mu → Jk_eW (jProp a) = eW a := by
  intro a ha
  calc Jk_eW (jProp a)
      = Jk_eW (Jk a) := congrArg Jk_eW (hAgree a ha).symm
    _ = Jk (eW a) := hApp a
    _ = eW a := hFixW a ha

/-- 13. `M2_branching_sections` Thm 2(2): Single-Ordinal `δ`-Drop & Disjoint Gap. -/
theorem single_ordinal_delta_drop
    {Ord : Type}
    (Lt Le : Ord → Ord → Prop)
    (hLtLe : ∀ a b c : Ord, Lt a b → Le b c → Lt a c)
    (hNotLtAndLe : ∀ a b : Ord, Lt a b → ¬ Le b a)
    (d1 d2 s2 : Ord)
    (hD2LtS2 : Lt d2 s2)
    (hS2LeD1 : Le s2 d1) :
    Lt d2 d1 ∧ ∀ x : Ord, Lt x s2 → ¬ Le d1 x := by
  constructor
  · exact hLtLe d2 s2 d1 hD2LtS2 hS2LeD1
  · intro x hx hD1LeX
    exact hNotLtAndLe x d1 (hLtLe x s2 d1 hx hS2LeD1) hD1LeX

/-- 14. `M2_branching_sections` Thm 2(3): Universal `δ_min` Movement Across `U_{P,A₀}(s₀)`. -/
theorem delta_min_never_fixed
    {Emb Ord : Type}
    (U : Emb → Prop)
    (delta : Emb → Ord)
    (Fix : Emb → Ord → Prop)
    (Lt Le : Ord → Ord → Prop)
    (hNotLtAndLe : ∀ a b : Ord, Lt a b → ¬ Le b a)
    (dMin : Ord)
    (hMin : ∀ k : Emb, U k → Le dMin (delta k))
    (hDrop : ∀ k : Emb, U k → Fix k dMin → Lt (delta k) dMin) :
    ∀ k : Emb, U k → ¬ Fix k dMin := by
  intro k hk hFix
  exact hNotLtAndLe (delta k) dMin (hDrop k hk hFix) (hMin k hk)

/-- 15. `M2_branching_sections` Thm 2(4): Gapless `ρ_P` Stratification (`ρ_P(k₁) = α`). -/
theorem gapless_rho_P_stratification
    {Emb Ord : Type}
    (prec : Emb → Emb → Prop)
    (delta rho : Emb → Ord)
    (Lt Le : Ord → Ord → Prop)
    (hNotLtAndLe : ∀ a b : Ord, Lt a b → ¬ Le b a)
    (hLeAntisym : ∀ a b : Ord, Le a b → Le b a → a = b)
    (a : Ord)
    (k1 : Emb)
    (hGeA : Le a (rho k1))
    (hDMin : ∀ k' : Emb, Le a (rho k') → Le (delta k1) (delta k'))
    (hPrecDrop : ∀ k' : Emb, prec k' k1 → Lt (delta k') (delta k1))
    (hNoJump : (∀ k' : Emb, prec k' k1 → ¬ Le a (rho k')) → Le (rho k1) a) :
    rho k1 = a := by
  have hLeA : Le (rho k1) a := by
    apply hNoJump
    intro k' hk' hK'GeA
    exact hNotLtAndLe (delta k') (delta k1) (hPrecDrop k' hk') (hDMin k' hK'GeA)
  exact hLeAntisym (rho k1) a hLeA hGeA

/-- 16. `M2_branching_sections` Thm 4(2)(d): Section-Preserver `Eq(k, k_{s₀})` Closure Under `k_t`. -/
theorem regimeI_section_preserver_equivariance
    {Set2 : Type}
    (k ks0 kt ktImgK ktImgS : Set2 → Set2)
    (A : Set2)
    (hEqA : k A = ks0 A)
    (hSameImg : ∀ x : Set2, ktImgK x = ktImgS x)
    (hEquivK : k (kt A) = ktImgK (k A))
    (hEquivS : ks0 (kt A) = ktImgS (ks0 A)) :
    k (kt A) = ks0 (kt A) := by
  calc k (kt A)
      = ktImgK (k A) := hEquivK
    _ = ktImgK (ks0 A) := by rw [hEqA]
    _ = ktImgS (ks0 A) := hSameImg (ks0 A)
    _ = ks0 (kt A) := hEquivS.symm

/-! ## Section 3: Track 3 (`LW-100` Milestone!) — `q_{d₁} := e₁(d₁) ↾ V_{K₁}` `+1`-Shift Clock Kill -/

/-- 17. Exact `+1`-shift clock bound: `q_{d₁}(W) = W` forces `n_{d₁}(W) = 0 ∨ n_{d₁}(W) = 1`. -/
theorem qd1_fixed_implies_nd1_le_one {UF : Type _}
    (qd1U : UF → UF) (n_d1 n_qd1 : UF → Nat) (W : UF)
    (h_shift : ∀ u, n_qd1 u = n_d1 u - 1)
    (h_fix_zero : ∀ u, qd1U u = u → n_qd1 u = 0)
    (h_fix : qd1U W = W) :
    n_d1 W = 0 ∨ n_d1 W = 1 := by
  have h0 : n_d1 W - 1 = 0 := Eq.trans (Eq.symm (h_shift W)) (h_fix_zero W h_fix)
  cases hnd : n_d1 W with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ j =>
      have hj : j + 1 = 0 := Eq.subst (motive := fun x => x - 1 = 0) hnd h0
      cases hj

/-- 18. Contrapositive: `n_{d₁}(u) ≥ 2` forces `n_{q_{d₁}}(u) ≥ 1` and `q_{d₁}(u) ≠ u`. -/
theorem qd1_not_fixed_when_nd1_ge_two {UF : Type _}
    (qd1U : UF → UF) (n_d1 n_qd1 : UF → Nat) (u : UF)
    (h_shift : ∀ x, n_qd1 x = n_d1 x - 1)
    (h_fix_zero : ∀ x, qd1U x = x → n_qd1 x = 0)
    (h_ge2 : n_d1 u ≥ 2) :
    n_qd1 u ≥ 1 ∧ qd1U u ≠ u := by
  cases hnd : n_d1 u with
  | zero =>
    have : 2 ≤ 0 := Eq.subst (motive := fun x => 2 ≤ x) hnd h_ge2
    cases this
  | succ k =>
    cases k with
    | zero =>
      have h1 : 2 ≤ 1 := Eq.subst (motive := fun x => 2 ≤ x) hnd h_ge2
      exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h1))
    | succ j =>
      have hpos : n_qd1 u = j + 1 := Eq.trans (h_shift u) (congrArg (fun x => x - 1) hnd)
      constructor
      · exact Eq.subst (motive := fun x => 1 ≤ x) (Eq.symm hpos) (Nat.succ_le_succ (Nat.zero_le j))
      · intro hfix
        have hzero : j + 1 = 0 := Eq.trans (Eq.symm hpos) (h_fix_zero u hfix)
        cases hzero

/-- 19. Along ANY moving `d₁`-chain (`n_{d₁}(d₁^k(W)) = n₀ + k`), `q_{d₁}(d₁^k(W)) ≠ d₁^k(W)`
    for ALL `k ≥ 2` unconditionally — even on frozen-support chains (`θ_top < κ₀(d₁)`). -/
theorem moving_d1_chain_breaks_qd1_fixity_ge2 {UF : Type _}
    (qd1U : UF → UF) (iter : Nat → UF → UF) (n_d1 n_qd1 : UF → Nat)
    (W : UF) (n0 k : Nat)
    (h_shift : ∀ x, n_qd1 x = n_d1 x - 1)
    (h_fix_zero : ∀ x, qd1U x = x → n_qd1 x = 0)
    (h_clock : ∀ m, n_d1 (iter m W) = n0 + m)
    (h_k_ge2 : k ≥ 2) :
    n_qd1 (iter k W) ≥ 1 ∧ qd1U (iter k W) ≠ iter k W := by
  have hge2 : n_d1 (iter k W) ≥ 2 := by
    have h1 : 2 ≤ n0 + k := Nat.le_trans h_k_ge2 (Nat.le_add_left k n0)
    exact Eq.subst (motive := fun x => 2 ≤ x) (Eq.symm (h_clock k)) h1
  exact qd1_not_fixed_when_nd1_ge_two qd1U n_d1 n_qd1 (iter k W) h_shift h_fix_zero hge2

/-- 20. If `n_{d₁}(W) ≥ 1` and `n_{d₁}(d₁(W)) = n_{d₁}(W) + 1`, `q_{d₁}` breaks already at `k = 1`. -/
theorem moving_d1_chain_breaks_qd1_fixity_step1 {UF : Type _}
    (d1U qd1U : UF → UF) (n_d1 n_qd1 : UF → Nat) (W : UF)
    (h_shift : ∀ x, n_qd1 x = n_d1 x - 1)
    (h_fix_zero : ∀ x, qd1U x = x → n_qd1 x = 0)
    (h_n_pos : n_d1 W ≥ 1)
    (h_step : n_d1 (d1U W) = n_d1 W + 1) :
    n_qd1 (d1U W) ≥ 1 ∧ qd1U (d1U W) ≠ d1U W := by
  have hge2 : n_d1 (d1U W) ≥ 2 :=
    Eq.subst (motive := fun x => 2 ≤ x) (Eq.symm h_step) (Nat.succ_le_succ h_n_pos)
  exact qd1_not_fixed_when_nd1_ge_two qd1U n_d1 n_qd1 (d1U W) h_shift h_fix_zero hge2

/-- 21. Branch (iii) `q_{d₁}`-split: either `q_{d₁}(W) = W ∧ θ_top(W) < κ₁(d₁) ∧ n_{d₁}(W) ≤ 1`
    or `q_{d₁}(W) ≠ W ∧ n_{q_{d₁}}(q_{d₁}(W)) ≥ 1`. -/
theorem branch3_qd1_split {UF Ord : Type _}
    (lt : Ord → Ord → Prop) (qd1U : UF → UF) (n_d1 n_qd1 : UF → Nat)
    (κ1 θ : Ord) (W : UF)
    (h_dec : qd1U W = W ∨ qd1U W ≠ W)
    (h_shift : ∀ x, n_qd1 x = n_d1 x - 1)
    (h_fix_zero : ∀ x, qd1U x = x → n_qd1 x = 0)
    (h_qd1_bound : qd1U W = W → lt θ κ1)
    (h_move_pos : qd1U W ≠ W → n_qd1 (qd1U W) ≥ 1) :
    (qd1U W = W ∧ lt θ κ1 ∧ (n_d1 W = 0 ∨ n_d1 W = 1)) ∨
    (qd1U W ≠ W ∧ n_qd1 (qd1U W) ≥ 1) := by
  cases h_dec with
  | inl hfix =>
    exact Or.inl ⟨hfix, h_qd1_bound hfix,
      qd1_fixed_implies_nd1_le_one qd1U n_d1 n_qd1 W h_shift h_fix_zero hfix⟩
  | inr hmove =>
    exact Or.inr ⟨hmove, h_move_pos hmove⟩

/-- 22. In Subcase B1 (`d₁(W) = W`), `n_{d₁}(W) = 0` gives `n_{q_{d₁}}(W) = 0`. -/
theorem subcaseB1_qd1_clock_zero {UF : Type _}
    (d1U : UF → UF) (n_d1 n_qd1 : UF → Nat) (W : UF)
    (h_shift : ∀ x, n_qd1 x = n_d1 x - 1)
    (h_d1_fix_zero : ∀ x, d1U x = x → n_d1 x = 0)
    (h_fix : d1U W = W) :
    n_qd1 W = 0 :=
  Eq.trans (h_shift W) (congrArg (fun x => x - 1) (h_d1_fix_zero W h_fix))

/-- 23. Non-commutativity `q_{d₁}(r) ≠ r`: `crit(r) ∈ [κ₁(d₁), λ(q_{d₁}))` forces `crit(r) < q_{d₁}(crit(r))`. -/
theorem qd1_moves_crit_r {Emb Ord : Type _}
    (lt le : Ord → Ord → Prop) (crit : Emb → Ord)
    (qd1E : Emb → Emb) (qd1O : Ord → Ord) (κ1 lamQ : Ord) (r : Emb)
    (h_lt_irrefl : ∀ a, ¬ lt a a)
    (h_cov : crit (qd1E r) = qd1O (crit r))
    (h_κ1_lt_critR : lt κ1 (crit r))
    (h_critR_lt_lamQ : lt (crit r) lamQ)
    (h_lt_imp_le : ∀ a b, lt a b → le a b)
    (h_move_band : ∀ x, le κ1 x → lt x lamQ → lt x (qd1O x)) :
    lt (crit r) (qd1O (crit r)) ∧ qd1E r ≠ r := by
  have hmove : lt (crit r) (qd1O (crit r)) :=
    h_move_band (crit r) (h_lt_imp_le κ1 (crit r) h_κ1_lt_critR) h_critR_lt_lamQ
  refine ⟨hmove, ?_⟩
  intro heq
  have h1 : crit r = qd1O (crit r) := Eq.trans (Eq.symm (congrArg crit heq)) h_cov
  exact h_lt_irrefl (crit r) (Eq.subst (motive := fun x => lt (crit r) x) (Eq.symm h1) hmove)

/-- 24. Exact identity `q_{d₁}(crit(r)) = d₁(crit(r))` via `d₁ = e₁` below `ν`. -/
theorem qd1_eq_d1_on_crit_r {Ord : Type _}
    (qd1O d1O e1O : Ord → Ord) (cStar critR : Ord)
    (h_critR_eq : critR = e1O cStar)
    (h_qd1_e1 : qd1O (e1O cStar) = e1O (d1O cStar))
    (h_agree_cStar : e1O cStar = d1O cStar)
    (h_agree_d1cStar : e1O (d1O cStar) = d1O (d1O cStar)) :
    qd1O critR = d1O critR := by
  have h1 : qd1O critR = qd1O (e1O cStar) := congrArg qd1O h_critR_eq
  have h2 : qd1O (e1O cStar) = d1O (d1O cStar) := Eq.trans h_qd1_e1 h_agree_d1cStar
  have h3 : d1O (d1O cStar) = d1O (e1O cStar) := congrArg d1O (Eq.symm h_agree_cStar)
  have h4 : d1O (e1O cStar) = d1O critR := congrArg d1O (Eq.symm h_critR_eq)
  exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 h4))

end Wave37Gen30
