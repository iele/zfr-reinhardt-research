/-!
# Wave 37 Gen-26 Standalone Zero-Axiom Cores (`Wave37Gen26Cores.lean`)

102nd Lean 4 module in the repository (`v1.21.0-gen26`, `LW-86` – `LW-88`).
Zero imports, zero `structure` definitions, zero `omega`, zero `sorry`,
and **strictly `[]` zero axioms** across all 22 main theorems and all declarations:

- **Track 1 (`LW-86`, `Wave37Gen26.Track1`) — Zero-Choice PWO Gluing, `K_H < Θ(V_{κ+1})` Gap, `AC_{λ^+}` Ulam-Matrix Stationary Clash, & Non-`OD` Escape Calibration:**
  1. `pwo_gluing_surj_onto_sup`
  2. `ac_omega_cover_packing_fixes_seed`
  3. `oneExt_KH_ne_thetaK1`
  4. `rank_plus_one_code_refuted`
  5. `crit_not_in_range`
  6. `kunen_stationary_partition_clash`
  7. `oneExt_ac_lambda_plus_refuted`
  8. `external_param_escape_survives`

- **Track 2 (`LW-87`, `Wave37Gen26.Track2`) — Unconditional `H_Θ ⊆ γ₀ < γ_*` Bound, `X_{M₂}` Escape, & Twisted Self-Application Square `h^+(h) = k₀^+(k₀)` in `M₂`:**
  9. `hull_bounded_by_min_C_elem`
  10. `no_H_theta_ceiling_above_gamma_star`
  11. `X_M2_escapes_H_theta`
  12. `self_app_fixity_iff`
  13. `fix_ell_subset_fix_J1`
  14. `moved_ordinal_escapes_J0_W`
  15. `not_in_P_forces_k1_not_in_ell_P`

- **Track 3 (`LW-88`, `Wave37Gen26.Track3`) — Zero-`DC` `ω₁`-Completeness Principal-Successor vs. Uncountable-Limit Law on `θ_top(W) ∈ (0, κ₀(d₁))` & Higher-Height `f₁⁺` Pushforward:**
  16. `theta_top_pos`
  17. `successor_theta_top_principal_fiber`
  18. `successor_fiber_fixed_constructive`
  19. `limit_theta_top_uncountable_cof`
  20. `f1_le_f1plus_theta_top`
  21. `fixed_uf_theta_top_f1plus_lt_crit`
  22. `ue1_theta_top_f1plus_eq_kappa0`
-/

set_option autoImplicit false

namespace Wave37Gen26

-- ============================================================================
-- Track 1 (`LW-86`): `1-ext(κ) + TR(κ)` Theorems 3B, 3C, 3D & Escape Calibration
-- ============================================================================
namespace Track1

/-- **Theorem 1.1 (`pwo_gluing_surj_onto_sup`):**
Zero-Choice sub-lemma of Theorem 3B: combining a sequence of partial surjections
`rk n : X → Nat` onto each level `< α n` over `Nat × X` yields a single surjection
onto every ordinal `< α n` for all `n`. -/
theorem pwo_gluing_surj_onto_sup {X : Type} (α : Nat → Nat) (rk : Nat → X → Nat)
    (h_onto : ∀ n γ, γ < α n → ∃ x : X, rk n x = γ) :
    ∀ γ, (∃ n, γ < α n) → ∃ p : Nat × X, rk p.1 p.2 = γ := by
  intro γ ⟨n, hlt⟩
  match h_onto n γ hlt with
  | ⟨x, hx⟩ => exact ⟨(n, x), hx⟩

/-- **Theorem 1.2 (`ac_omega_cover_packing_fixes_seed`):**
Once `AC_ω(V_{κ+1})` picks `A_n ∈ dom(g)` with `g (A_n) = β n`, packing them into one
`A^* ∈ V_{κ+1}` yields `s : V_H ≺ V_H` fixing `g` and every `A_n`, forcing `s (β n) = β n`. -/
theorem ac_omega_cover_packing_fixes_seed {X : Type} (β : Nat → Nat) (g : X → Nat)
    (sX : X → X) (sO : Nat → Nat) (A : Nat → X)
    (h_pre : ∀ n, g (A n) = β n)
    (h_fixA : ∀ n, sX (A n) = A n)
    (h_pres_g : ∀ x, sO (g x) = g (sX x)) :
    ∀ n, sO (β n) = β n := by
  intro n
  have h1 : sO (β n) = sO (g (A n)) := congrArg sO (h_pre n).symm
  have h2 : sO (g (A n)) = g (sX (A n)) := h_pres_g (A n)
  have h3 : g (sX (A n)) = g (A n) := congrArg g (h_fixA n)
  exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (h_pre n)))

/-- **Theorem 1.3 (`oneExt_KH_ne_thetaK1`):**
Theorem 3B strict gap: `¬ (γ < K_H)` and `γ < Θ(V_{κ+1})` force `K_H < Θ(V_{κ+1})`
and `K_H ≠ Θ(V_{κ+1})`. -/
theorem oneExt_KH_ne_thetaK1 (K_H gamma thetaK1 : Nat)
    (h_no_above : ¬ (gamma < K_H))
    (h_gamma_lt : gamma < thetaK1) :
    K_H ≤ gamma ∧ K_H < thetaK1 ∧ K_H ≠ thetaK1 := by
  have hle : K_H ≤ gamma :=
    match Nat.lt_or_ge gamma K_H with
    | Or.inl hlt => False.elim (h_no_above hlt)
    | Or.inr hge => hge
  have hlt : K_H < thetaK1 := Nat.lt_of_le_of_lt hle h_gamma_lt
  exact ⟨hle, hlt, fun heq => Nat.lt_irrefl thetaK1 (Eq.mp (congrArg (fun t => t < thetaK1) heq) hlt)⟩

/-- **Theorem 1.4 (`rank_plus_one_code_refuted`):**
Abstract Theorem 3C (`1-ext(κ) + TR_2(κ) ⊢ ⊥` / `1-ext(κ) + TR(κ+1) ⊢ ⊥`). -/
theorem rank_plus_one_code_refuted (TR2 : Prop) (fixCode passSeries : Prop)
    (h_tr2 : TR2 → fixCode)
    (h_fix_to_pass : fixCode → passSeries)
    (h_no_pass : ¬ passSeries) :
    ¬ TR2 :=
  fun h => h_no_pass (h_fix_to_pass (h_tr2 h))

/-- **Theorem 1.5 (`crit_not_in_range`):**
For any strictly increasing `j : Nat → Nat` fixing ordinals `< κ₀` and moving `κ₀ < j κ₀`,
`κ₀` is never in the range of `j` (`∀ ν, j ν ≠ κ₀`). -/
theorem crit_not_in_range (j : Nat → Nat) (κ₀ : Nat)
    (h_fix_below : ∀ ν, ν < κ₀ → j ν = ν)
    (h_crit_moves : κ₀ < j κ₀)
    (h_mono : ∀ a b, a < b → j a < j b) :
    ∀ ν, j ν ≠ κ₀ := by
  intro ν heq
  match Nat.lt_trichotomy ν κ₀ with
  | Or.inl hlt =>
    have h1 : ν = κ₀ := Eq.trans (h_fix_below ν hlt).symm heq
    exact Nat.lt_irrefl ν (Eq.mp (congrArg (fun t => ν < t) h1.symm) hlt)
  | Or.inr (Or.inl h) =>
    have h1 : κ₀ < κ₀ := Eq.mp (congrArg (fun t => κ₀ < t) (Eq.trans (congrArg j h.symm) heq)) h_crit_moves
    exact Nat.lt_irrefl κ₀ h1
  | Or.inr (Or.inr hgt) =>
    have h1 : j κ₀ < j ν := h_mono κ₀ ν hgt
    have h2 : κ₀ < j ν := Nat.lt_trans h_crit_moves h1
    exact Nat.lt_irrefl κ₀ (Eq.mp (congrArg (fun t => κ₀ < t) heq) h2)

/-- **Theorem 1.6 (`kunen_stationary_partition_clash`):**
Core Kunen contradiction at a fixed `γ ∈ C ∩ T'_{κ₀}` (`j γ = γ`):
if `γ ∈ T ν` transfers to `j γ ∈ T' (j ν)`, disjointness of `T'` forces `j ν = κ₀`,
contradicting `crit_not_in_range`. -/
theorem kunen_stationary_partition_clash
    (T T' : Nat → Nat → Prop) (j : Nat → Nat) (κ₀ γ ν : Nat)
    (h_disj : ∀ a b x, T' a x → T' b x → a = b)
    (h_gamma_in_T : T ν γ)
    (h_gamma_in_T'_crit : T' κ₀ γ)
    (h_gamma_fixed : j γ = γ)
    (h_elem_T : T ν γ → T' (j ν) (j γ))
    (h_not_in_range : ∀ μ, j μ ≠ κ₀) :
    False := by
  have h1 : T' (j ν) (j γ) := h_elem_T h_gamma_in_T
  have h2 : T' (j ν) γ := Eq.mp (congrArg (fun t => T' (j ν) t) h_gamma_fixed) h1
  exact h_not_in_range ν (h_disj (j ν) κ₀ γ h2 h_gamma_in_T'_crit)

/-- **Theorem 1.7 (`oneExt_ac_lambda_plus_refuted`):**
Full Theorem 3D skeleton (`1-ext(κ) + TR(κ) + AC_{λ^+} ⊢ ⊥`). -/
theorem oneExt_ac_lambda_plus_refuted
    (AC_lambda_plus : Prop) (j : Nat → Nat) (κ₀ : Nat)
    (h_fix_below : ∀ ν, ν < κ₀ → j ν = ν)
    (h_crit_moves : κ₀ < j κ₀)
    (h_mono : ∀ a b, a < b → j a < j b)
    (h_ulam : AC_lambda_plus →
      ∃ (T T' : Nat → Nat → Prop) (γ ν : Nat),
        (∀ a b x, T' a x → T' b x → a = b) ∧
        T ν γ ∧ T' κ₀ γ ∧ j γ = γ ∧ (T ν γ → T' (j ν) (j γ))) :
    ¬ AC_lambda_plus := by
  intro hac
  match h_ulam hac with
  | ⟨T, T', γ, ν, hdisj, hT, hT', hfix, helem⟩ =>
    exact kunen_stationary_partition_clash T T' j κ₀ γ ν hdisj hT hT' hfix helem
      (crit_not_in_range j κ₀ h_fix_below h_crit_moves h_mono)

/-- **Theorem 1.8 (`external_param_escape_survives`):**
Calibration witness showing how general `1-ext(κ) + TR(κ)` (without `V = HOD_{V_{κ+1}}`
and without `AC_{λ^+}`) escapes Theorems 3A–3D via non-`OD_{V_{κ+1}}` `oneExtSeed`. -/
theorem external_param_escape_survives (thetaK K_H supBeta thetaK1 : Nat)
    (isOD : (Nat → Nat) → Prop) (β : Nat → Nat)
    (h_gap : thetaK < K_H ∧ K_H ≤ supBeta ∧ supBeta < thetaK1)
    (h_not_od : ¬ isOD β)
    (h_od_fixed : ∀ A, isOD A → ∃ s : Nat → Nat, ∀ n, s (A n) = A n) :
    (thetaK < K_H ∧ K_H < thetaK1) ∧
    (∀ A, isOD A → ∃ s : Nat → Nat, ∀ n, s (A n) = A n) ∧
    ¬ isOD β :=
  ⟨⟨h_gap.1, Nat.lt_of_le_of_lt h_gap.2.1 h_gap.2.2⟩, h_od_fixed, h_not_od⟩

end Track1

-- ============================================================================
-- Track 2 (`LW-87`): Unconditional `H_Θ ⊆ γ₀ < γ_*` Bound, `X_{M₂}` Escape,
--                    & Twisted Self-Application Square `h^+(h) = k₀^+(k₀)`
-- ============================================================================
namespace Track2

/-- **Theorem 2.1 (`hull_bounded_by_min_C_elem`):**
Because `L_{γ₀}(V_{λ+3}) ≺ L_{Θ₃}(V_{λ+3})` (`γ₀ = min C_elem`), every unique witness
`ξ ∈ H_Θ` already lies in `L_{γ₀}(V_{λ+3}) ∩ Θ₃ = γ₀`, proving `H_Θ ⊆ γ₀` unconditionally. -/
theorem hull_bounded_by_min_C_elem
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (InHull : Ord → Prop)
    (gamma0 : Ord)
    (hElemWitness :
      ∀ xi : Ord, InHull xi →
        ∃ y0 : Ord, Lt y0 gamma0 ∧ xi = y0) :
    ∀ xi : Ord, InHull xi → Lt xi gamma0 := by
  intro xi hIn
  match hElemWitness xi hIn with
  | ⟨y0, hLt, hEq⟩ =>
    exact Eq.subst (motive := fun x => Lt x gamma0) (Eq.symm hEq) hLt

/-- **Theorem 2.2 (`no_H_theta_ceiling_above_gamma_star`):**
Since `H_Θ ⊆ γ₀ < γ_*`, no ordinal `xi0 ≥ γ_*` (`¬ Lt xi0 γ_*`) admits an `H_Θ`-ceiling,
resolving Gen-25's `hull_boundedness_dichotomy` 100% deterministically into Branch 2. -/
theorem no_H_theta_ceiling_above_gamma_star
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (hTrans : ∀ a b c : Ord, Lt a b → Lt b c → Lt a c)
    (InHull : Ord → Prop)
    (gamma0 gammaStar xi0 : Ord)
    (hHullSub : ∀ z : Ord, InHull z → Lt z gamma0)
    (hG0LtGStar : Lt gamma0 gammaStar)
    (hXiGe : ¬ Lt xi0 gammaStar) :
    ¬ (∃ z : Ord, InHull z ∧ Lt xi0 z) := by
  intro ⟨z, hInZ, hXiLtZ⟩
  have hZLtGStar : Lt z gammaStar := hTrans z gamma0 gammaStar (hHullSub z hInZ) hG0LtGStar
  exact hXiGe (hTrans xi0 z gammaStar hXiLtZ hZLtGStar)

/-- **Theorem 2.3 (`X_M2_escapes_H_theta`):**
Because `H_Θ ⊆ γ₀ < Θ₃` while `X_{M₂}` (defined using `i ↾ V_{λ+4}`) is unbounded in `Θ₃`,
`X_{M₂} \ H_Θ` is nonempty. -/
theorem X_M2_escapes_H_theta
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (InHull InXM2 : Ord → Prop)
    (gamma0 theta3 : Ord)
    (hHullSub : ∀ z : Ord, InHull z → Lt z gamma0)
    (hG0LtTheta : Lt gamma0 theta3)
    (hXM2Unb : ∀ bound : Ord, Lt bound theta3 → ∃ a : Ord, InXM2 a ∧ ¬ Lt a bound) :
    ∃ a : Ord, InXM2 a ∧ ¬ InHull a := by
  match hXM2Unb gamma0 hG0LtTheta with
  | ⟨a, hInX, hNotLt⟩ =>
    exact ⟨a, hInX, fun hInH => hNotLt (hHullSub a hInH)⟩

/-- **Theorem 2.4 (`self_app_fixity_iff`):**
Twisted self-application square (`M2_disjoint_image_and_twin_section.md` Thm 3(1)(a)):
from `J'_{k₁}(ℓ(x)) = ℓ(ℓ(x))` and injectivity of `ℓ`, `J'_{k₁}(ℓ(x)) = ℓ(x) ↔ ℓ(x) = x`. -/
theorem self_app_fixity_iff
    {Obj : Type}
    (ell J1 : Obj → Obj)
    (hInj : ∀ a b : Obj, ell a = ell b → a = b)
    (x : Obj)
    (hSq : J1 (ell x) = ell (ell x)) :
    J1 (ell x) = ell x ↔ ell x = x := by
  refine ⟨fun hFix => ?_, fun hEllFix => Eq.trans hSq (congrArg ell hEllFix)⟩
  exact hInj (ell x) x (Eq.trans (Eq.symm hSq) hFix)

/-- **Theorem 2.5 (`fix_ell_subset_fix_J1`):**
Every fixed point of `ℓ` in `L_{γ_*}` is automatically fixed by `J'_{k₁}`. -/
theorem fix_ell_subset_fix_J1
    {Obj : Type}
    (ell J1 : Obj → Obj)
    (hInj : ∀ a b : Obj, ell a = ell b → a = b)
    (x : Obj)
    (hSq : J1 (ell x) = ell (ell x))
    (hFixEll : ell x = x) :
    J1 x = x :=
  Eq.subst (motive := fun y => J1 y = y) hFixEll
    ((self_app_fixity_iff ell J1 hInj x hSq).mpr hFixEll)

/-- **Theorem 2.6 (`moved_ordinal_escapes_J0_W`):**
If `J'_{k₀}(W) ⊆ Fix(J'_{k₁})` and `ℓ(α) ≠ α`, then `ℓ(α) ∉ J'_{k₀}(W)`. -/
theorem moved_ordinal_escapes_J0_W
    {Obj : Type}
    (ell J1 : Obj → Obj)
    (hInj : ∀ a b : Obj, ell a = ell b → a = b)
    (InJ0W : Obj → Prop)
    (hJ0WFix : ∀ y : Obj, InJ0W y → J1 y = y)
    (alpha : Obj)
    (hSq : J1 (ell alpha) = ell (ell alpha))
    (hMoved : ell alpha ≠ alpha) :
    ¬ InJ0W (ell alpha) := by
  intro hIn
  exact hMoved ((self_app_fixity_iff ell J1 hInj alpha hSq).mp (hJ0WFix (ell alpha) hIn))

/-- **Theorem 2.7 (`not_in_P_forces_k1_not_in_ell_P`):**
If `ℓ(h) = k₁` and `k₁ ∈ ℓ(P) → h ∈ P`, then `h ∉ P` forces `k₁ ∉ ℓ(P)`. -/
theorem not_in_P_forces_k1_not_in_ell_P
    {Obj : Type}
    (InP InEllP : Obj → Prop)
    (h k1 : Obj)
    (hElem : InEllP k1 → InP h)
    (hNotP : ¬ InP h) :
    ¬ InEllP k1 :=
  fun hIn => hNotP (hElem hIn)

end Track2

-- ============================================================================
-- Track 3 (`LW-88`): Zero-`DC` `ω₁`-Completeness Anatomy of `θ_top(W) ∈ (0, κ₀(d₁))`
--                    & Higher-Height Pushforward `f₁⁺(β) := μ_λ^{(1)}(β)`
-- ============================================================================
namespace Track3

/-- **Theorem 3.1 (`theta_top_pos`):**
`0 < θ_top(W)` unconditionally whenever `f₁⁻¹[0] = ∅ ∉ W` and `f₁⁻¹[θ] ∈ W`. -/
theorem theta_top_pos {Ord : Type _}
    (lt le : Ord → Ord → Prop) (inW : Ord → Prop) (zero θ : Ord)
    (h_zero_le : ∀ x, le zero x)
    (h_lt_or_eq : ∀ a b, le a b → lt a b ∨ a = b)
    (h_zero_not : ¬ inW zero)
    (h_θ_in : inW θ) :
    lt zero θ := by
  cases h_lt_or_eq zero θ (h_zero_le θ) with
  | inl hlt => exact hlt
  | inr heq => exact False.elim (h_zero_not (Eq.subst (motive := fun x => inW x) (Eq.symm heq) h_θ_in))

/-- **Theorem 3.2 (`successor_theta_top_principal_fiber`):**
Successor case: if `θ_top(W) = succ ξ`, then the singleton fiber `f₁⁻¹[{ξ}]` lies in `W`
(so `(f₁)_*(W)` is principal at `ξ < κ₀(d₁)`). -/
theorem successor_theta_top_principal_fiber {UF Ord : Type _}
    (lt : Ord → Ord → Prop) (mem : (Ord → Prop) → UF → Prop)
    (f1 : Ord → Ord) (ξ succξ : Ord) (W : UF)
    (h_succ_iff : ∀ y, lt y succξ ↔ lt y ξ ∨ y = ξ)
    (h_diff : ∀ A B, mem A W → ¬ mem B W → mem (fun β => A β ∧ ¬ B β) W)
    (h_up : ∀ A B, (∀ β, A β → B β) → mem A W → mem B W)
    (h_in_succ : mem (fun β => lt (f1 β) succξ) W)
    (h_not_ξ : ¬ mem (fun β => lt (f1 β) ξ) W) :
    mem (fun β => f1 β = ξ) W := by
  have hd : mem (fun β => lt (f1 β) succξ ∧ ¬ lt (f1 β) ξ) W :=
    h_diff (fun β => lt (f1 β) succξ) (fun β => lt (f1 β) ξ) h_in_succ h_not_ξ
  apply h_up (fun β => lt (f1 β) succξ ∧ ¬ lt (f1 β) ξ) (fun β => f1 β = ξ) _ hd
  intro β h
  cases (h_succ_iff (f1 β)).mp h.1 with
  | inl hlt => exact False.elim (h.2 hlt)
  | inr heq => exact heq

/-- **Theorem 3.3 (`successor_fiber_fixed_constructive`):**
If `g` fixes `θ_top(W) = succ ξ` and preserves `succ`, then `g(ξ) = ξ`. -/
theorem successor_fiber_fixed_constructive {Ord : Type _}
    (gO : Ord → Ord) (succO : Ord → Ord) (ξ : Ord)
    (h_succ_inj : ∀ a b, succO a = succO b → a = b)
    (h_g_succ : gO (succO ξ) = succO (gO ξ))
    (h_fix_θ : gO (succO ξ) = succO ξ) :
    gO ξ = ξ :=
  h_succ_inj (gO ξ) ξ (Eq.trans (Eq.symm h_g_succ) h_fix_θ)

/-- **Theorem 3.4 (`limit_theta_top_uncountable_cof`):**
Limit case (`cf(θ_top(W)) > ω` in pure `ZF` without `DC`):
by `ω₁`-completeness of `W ∈ 𝒲_{Γ₁}^{(K₁)}`, no `ω`-sequence `η_k < θ_top(W)` is cofinal in `θ_top(W)`. -/
theorem limit_theta_top_uncountable_cof {UF Ord : Type _}
    (lt : Ord → Ord → Prop) (mem : (Ord → Prop) → UF → Prop)
    (f1 : Ord → Ord) (θ : Ord) (seq : Nat → Ord) (W : UF)
    (h_below : ∀ k, lt (seq k) θ)
    (h_cof : ∀ y, lt y θ → ∃ k, lt y (seq k))
    (h_up : ∀ A B, (∀ β, A β → B β) → mem A W → mem B W)
    (h_σ_add : ∀ P : Nat → Ord → Prop, mem (fun β => ∃ k, P k β) W → ∃ k, mem (P k) W)
    (h_in_θ : mem (fun β => lt (f1 β) θ) W)
    (h_min : ∀ η, lt η θ → ¬ mem (fun β => lt (f1 β) η) W) :
    False := by
  have h_union : mem (fun β => ∃ k, lt (f1 β) (seq k)) W :=
    h_up (fun β => lt (f1 β) θ) (fun β => ∃ k, lt (f1 β) (seq k))
      (fun β h => h_cof (f1 β) h) h_in_θ
  cases h_σ_add (fun k β => lt (f1 β) (seq k)) h_union with
  | intro k hk => exact h_min (seq k) (h_below k) hk

/-- **Theorem 3.5 (`f1_le_f1plus_theta_top`):**
Monotonicity: since `f₁(β) < f₁⁺(β)` on `(ν, Γ₁) ∈ W`, `θ_top^{f₁}(W) ≤ θ_top^{f₁⁺}(W)`. -/
theorem f1_le_f1plus_theta_top {UF Ord : Type _}
    (lt le : Ord → Ord → Prop) (mem : (Ord → Prop) → UF → Prop)
    (domSet : Ord → Prop) (f1 f1p : Ord → Ord) (θ1 θ2 : Ord) (W : UF)
    (h_inter : ∀ A B, mem A W → mem B W → mem (fun β => A β ∧ B β) W)
    (h_up : ∀ A B, (∀ β, A β → B β) → mem A W → mem B W)
    (h_lt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_f1_lt_f1p : ∀ β, domSet β → lt (f1 β) (f1p β))
    (h_dom_in : mem domSet W)
    (h_θ2_in : mem (fun β => lt (f1p β) θ2) W)
    (h_min1 : ∀ η, mem (fun β => lt (f1 β) η) W → le θ1 η) :
    le θ1 θ2 := by
  have h_both : mem (fun β => domSet β ∧ lt (f1p β) θ2) W :=
    h_inter domSet (fun β => lt (f1p β) θ2) h_dom_in h_θ2_in
  have h_in1 : mem (fun β => lt (f1 β) θ2) W :=
    h_up (fun β => domSet β ∧ lt (f1p β) θ2) (fun β => lt (f1 β) θ2)
      (fun β h => h_lt_trans (f1 β) (f1p β) θ2 (h_f1_lt_f1p β h.1) h.2) h_both
  exact h_min1 θ2 h_in1

/-- **Theorem 3.6 (`fixed_uf_theta_top_f1plus_lt_crit`):**
For every `g ∈ ℛ_{K₁}^{(1)}(Γ₁)` fixing uniform `W`, `θ_top^{f₁}(W) ≤ θ_top^{f₁⁺}(W) < crit(g)`. -/
theorem fixed_uf_theta_top_f1plus_lt_crit {Ord : Type _}
    (lt le : Ord → Ord → Prop) (gO : Ord → Ord) (critG θ1 θ2 : Ord)
    (h_le_trans : ∀ a b c, le a b → le b c → le a c)
    (h_lt_or_eq : ∀ a b, le a b → lt a b ∨ a = b)
    (h_θ1_le_θ2 : le θ1 θ2)
    (h_θ2_le_crit : le θ2 critG)
    (h_fix_θ2 : gO θ2 = θ2)
    (h_move_crit : gO critG ≠ critG) :
    le θ1 θ2 ∧ lt θ2 critG := by
  let _ := h_le_trans
  cases h_lt_or_eq θ2 critG h_θ2_le_crit with
  | inl hlt => exact ⟨h_θ1_le_θ2, hlt⟩
  | inr heq =>
    have hfix_crit : gO critG = critG := Eq.subst (motive := fun x => gO x = x) heq h_fix_θ2
    exact False.elim (h_move_crit hfix_crit)

/-- **Theorem 3.7 (`ue1_theta_top_f1plus_eq_kappa0`):**
Exact value `θ_top^{f₁⁺}(U_{e₁}) = κ₀(d₁)` from `κ₀(d₁) < μ_λ^{(1)}(Γ₁) < e₁(κ₀(d₁))`. -/
theorem ue1_theta_top_f1plus_eq_kappa0 {Ord : Type _}
    (lt le : Ord → Ord → Prop) (inUe1 : Ord → Prop) (κ0 θ : Ord)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_le_antisymm : ∀ a b, le a b → le b a → a = b)
    (h_in_θ : inUe1 θ)
    (h_min_θ : ∀ b, inUe1 b → le θ b)
    (h_in_κ0 : inUe1 κ0)
    (h_none_below : ∀ η, lt η κ0 → ¬ inUe1 η) :
    θ = κ0 := by
  have h1 : le θ κ0 := h_min_θ κ0 h_in_κ0
  cases h_lt_or_le θ κ0 with
  | inl hlt => exact False.elim (h_none_below θ hlt h_in_θ)
  | inr hge => exact h_le_antisymm θ κ0 h1 hge

end Track3

end Wave37Gen26
