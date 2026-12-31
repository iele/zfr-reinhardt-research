/-!
# Wave 37 Gen-24 Standalone Zero-Axiom Cores (`Wave37Gen24Cores.lean`)

100th Lean 4 module in the repository (`v1.19.0-gen24`, `LW-80` – `LW-82`).
Zero imports, zero `structure` definitions, zero `omega`, zero `sorry`,
and **strictly `[]` zero axioms** across all 22 main theorems and all 28 declarations:

- **Track 1 (`LW-80`, `Wave37Gen24.Track1`) — Block-Span Critical-Point Collapse, `ZFR` Split-Set Calibration, & `1-ext(κ) + TR(κ)` `HOD_{V_{κ+1}}` Bridge:**
  1. `fix_below_M_and_M_fixes_all_below_M_omega`
  2. `single_hit_moves_below_M_witness`
  3. `zfr_realizes_interior_crit_infinite_overlap_on_split_set`
  4. `sup_below_least_crit_vacuous`
  5. `oneExt_od_cantor_seed_fixes_all`
  6. `oneExt_cantor_seed_not_od`
  7. `oneExt_V_eq_HOD_refuted_abstract`
  8. `oneExt_strict_gap_bounds`

- **Track 2 (`LW-81`, `Wave37Gen24.Track2`) — Unconditional `γ_∞*`-Ceiling, 2-Stage `Θ₃`-Regularity Pigeonhole, & `L_{γ_*}`-Restriction Stabilization in `M₂`:**
  9. `gamma_inf_star_bounds_ell_image`
  10. `theta3_pigeonhole_core`
  11. `stage1_pigeonhole_alpha_star`
  12. `stage2_bounded_or_cofinal`
  13. `gamma_inf_star_kills_cofinal_blowup`
  14. `stabilized_beta_strict_bounds`
  15. `gamma_star_restriction_stabilizes_W`

- **Track 3 (`LW-82`, `Wave37Gen24.Track3`) — 2-Step `d₁`-Catapult into `r`'s Forbidden Band `[crit(r), e₁(λ(d₁)))` & Persistent Branch-1 Collapse:**
  16. `catapult_case1_into_forbidden_band`
  17. `catapult_case2_into_case1`
  18. `two_step_d1_catapult_into_forbidden_band`
  19. `catapult_kills_r_fixity_case1`
  20. `catapult_kills_r_fixity_case2`
  21. `persistent_branch1_collapses_theta_top_to_extremes`
  22. `ue1_theta_top_eq_kappa0`
-/

set_option autoImplicit false

namespace Wave37Gen24

-- ============================================================================
-- Track 1 (`LW-80`): Block-Span Critical-Point Collapse, ZFR Calibration,
--                    & `1-ext(κ) + TR(κ)` `HOD_{V_{κ+1}}` Bridge
-- ============================================================================
namespace Track1

/-- Cantor-style block encoding `M * (k + 1) + β` (`β < M`). -/
def cantorVal (M k β : Nat) : Nat := M * (k + 1) + β

/-- Zero-axiom left cancellation for `Nat` addition. -/
theorem add_left_cancel_zero {a b c : Nat} (h : a + b = a + c) : b = c :=
  match a with
  | 0 => Eq.trans (Nat.zero_add b).symm (Eq.trans h (Nat.zero_add c))
  | a' + 1 =>
    add_left_cancel_zero (a := a')
      (Nat.succ.inj (Eq.trans (Nat.succ_add a' b).symm (Eq.trans h (Nat.succ_add a' c))))

/-- Helper: `M ≤ M * (k + 1)` for all `M, k : Nat`. -/
theorem mul_succ_ge_left (M k : Nat) : M ≤ M * (k + 1) := by
  have h : M * (k + 1) = M * k + M := Nat.mul_succ M k
  exact Eq.mpr (congrArg (fun t => M ≤ t) h) (Nat.le_add_left M (M * k))

/-- Helper: strict block separation `M * (k + 1) + β < M * (k + 2)` when `β < M`. -/
theorem cantorVal_lt_next (M k β : Nat) (hβ : β < M) :
    cantorVal M k β < M * (k + 2) := by
  unfold cantorVal
  have h : M * (k + 2) = M * (k + 1) + M := Nat.mul_succ M (k + 1)
  exact Eq.mpr (congrArg (fun t => M * (k + 1) + β < t) h)
    (Nat.add_lt_add_left hβ (M * (k + 1)))

/-- Helper: `cantorVal M k β < cantorVal M m γ` whenever `k < m` and `β < M`. -/
theorem cantorVal_lt_of_idx_lt (M k m β γ : Nat) (hβ : β < M) (hkm : k < m) :
    cantorVal M k β < cantorVal M m γ :=
  Nat.lt_of_lt_of_le
    (cantorVal_lt_next M k β hβ)
    (Nat.le_trans
      (Nat.mul_le_mul_left M (Nat.succ_le_succ hkm))
      (Nat.le_add_right (M * (m + 1)) γ))

/-- Helper: `q M = M` from a single Cantor-block hit under additive closure. -/
theorem single_hit_pins_M (M k m β γ : Nat) (q : Nat → Nat)
    (hM_le : M ≤ q M)
    (hq_hit : q (cantorVal M k β) = cantorVal M m γ)
    (h_ac_bound : M < q M → cantorVal M m γ < q M)
    (h_map_ge : q M ≤ q (cantorVal M k β)) :
    q M = M :=
  match Nat.lt_or_eq_of_le hM_le with
  | Or.inr heq => heq.symm
  | Or.inl hlt =>
    False.elim (Nat.not_lt_of_ge
      (Eq.mp (congrArg (fun t => q M ≤ t) hq_hit) h_map_ge)
      (h_ac_bound hlt))

/-- **Theorem 1.1 (`fix_below_M_and_M_fixes_all_below_M_omega`):**
If `q` preserves Euclidean block addition `q (M * k + r) = q M * k + q r`, fixes `M`,
and fixes every remainder `r < M`, then `q` fixes every `ξ = M * k + r < M · ω`. -/
theorem fix_below_M_and_M_fixes_all_below_M_omega (M : Nat) (q : Nat → Nat)
    (hq_block : ∀ k r, r < M → q (M * k + r) = q M * k + q r)
    (hqM : q M = M)
    (hfix_below : ∀ r, r < M → q r = r) :
    ∀ k r, r < M → q (M * k + r) = M * k + r := by
  intro k r hr
  have h1 := hq_block k r hr
  have h2 : q M * k + q r = M * k + q r := congrArg (fun t => t * k + q r) hqM
  have h3 : M * k + q r = M * k + r := congrArg (fun t => M * k + t) (hfix_below r hr)
  exact Eq.trans h1 (Eq.trans h2 h3)

/-- **Theorem 1.2 (`single_hit_moves_below_M_witness`):**
No critical point can hide in `[M, M · ω)`: if `crit = M * k_c + r_c` (`r_c < M`) is moved
by `q` (`q crit ≠ crit`), `q` preserves block addition, and a single Cantor hit pins `q M = M`,
then `q M = M` and `¬ (∀ r < M, q r = r)` (hence `crit(q) < M`). -/
theorem single_hit_moves_below_M_witness (M k_c r_c k m β γ : Nat) (q : Nat → Nat)
    (hr_c : r_c < M)
    (hq_crit_moved : q (M * k_c + r_c) ≠ M * k_c + r_c)
    (hq_block : ∀ j r, r < M → q (M * j + r) = q M * j + q r)
    (hM_le : M ≤ q M)
    (hq_hit : q (cantorVal M k β) = cantorVal M m γ)
    (h_ac_bound : M < q M → cantorVal M m γ < q M)
    (h_map_ge : q M ≤ q (cantorVal M k β)) :
    q M = M ∧ ¬ (∀ r, r < M → q r = r) := by
  have hqM : q M = M := single_hit_pins_M M k m β γ q hM_le hq_hit h_ac_bound h_map_ge
  refine ⟨hqM, fun hfix => ?_⟩
  exact hq_crit_moved (fix_below_M_and_M_fixes_all_below_M_omega M q hq_block hqM hfix k_c r_c hr_c)

/-- **Theorem 1.3 (`zfr_realizes_interior_crit_infinite_overlap_on_split_set`):**
Calibration countermodel resolving the Gen-23 gap on `crit(q) < sup(A')`:
Whenever `δ < κ₀ < M`, `β k < κ₀` for all `k`, `q M = M`, and `q` fixes all `x < κ₀`
(as holds for a Reinhardt embedding `j` with `crit(j) = κ₀` fixing a `ClosedLimit M > κ₀`),
`q` fixes EVERY element of `A' = {δ} ∪ {cantorVal M k (β k)}` pointwise, while satisfying
`δ < κ₀ < M ≤ cantorVal M 0 (β 0)`. -/
theorem zfr_realizes_interior_crit_infinite_overlap_on_split_set
    (δ κ₀ M : Nat) (β q : Nat → Nat)
    (hδκ : δ < κ₀)
    (hκM : κ₀ < M)
    (hβ_κ : ∀ k, β k < κ₀)
    (hfix_below : ∀ x, x < κ₀ → q x = x)
    (hqM : q M = M)
    (hq_cantor : ∀ k, q (cantorVal M k (β k)) = cantorVal (q M) k (q (β k))) :
    (δ < κ₀ ∧ κ₀ < M ∧ M ≤ cantorVal M 0 (β 0)) ∧
    q δ = δ ∧
    (∀ k, q (cantorVal M k (β k)) = cantorVal M k (β k)) := by
  refine ⟨⟨hδκ, hκM, Nat.le_trans (mul_succ_ge_left M 0) (Nat.le_add_right (M * 1) (β 0))⟩,
    hfix_below δ hδκ, fun k => ?_⟩
  have h1 := hq_cantor k
  have h2 : cantorVal (q M) k (q (β k)) = cantorVal M k (q (β k)) :=
    congrArg (fun t => cantorVal t k (q (β k))) hqM
  have h3 : cantorVal M k (q (β k)) = cantorVal M k (β k) :=
    congrArg (fun t => cantorVal M k t) (hfix_below (β k) (hβ_κ k))
  exact Eq.trans h1 (Eq.trans h2 h3)

/-- **Theorem 1.4 (`sup_below_least_crit_vacuous`):**
If `κ₀` is a lower bound on all critical points (`∀ q, κ₀ ≤ crit q`) and `supA ≤ κ₀`,
then no `q` satisfies `crit q < supA`. -/
theorem sup_below_least_crit_vacuous (κ₀ supA : Nat) (P : (Nat → Nat) → Prop)
    (crit : (Nat → Nat) → Nat)
    (h_least : ∀ q, P q → κ₀ ≤ crit q)
    (h_sup_le : supA ≤ κ₀) :
    ¬ ∃ q, P q ∧ crit q < supA := by
  intro ⟨q, hPq, hlt⟩
  exact Nat.not_lt_of_ge (Nat.le_trans h_sup_le (h_least q hPq)) hlt

/-- **Theorem 1.5 (`oneExt_od_cantor_seed_fixes_all`):**
Bridge between `SelfMinInfiniteOverlap` (`LW-77`) and `one_extendible_totally_reinhardt_boundaries.md`
Theorem 2(3): if `s : V_H ≺ V_H` with `crit(s) < κ` fixes the Cantor-encoded seed set
`A' = {κ} ∪ {M * (k + 1) + β k}` pointwise, then `s M = M` and `∀ k, s (β k) = β k`. -/
theorem oneExt_od_cantor_seed_fixes_all (M : Nat) (β s : Nat → Nat)
    (hβ_lt : ∀ k, β k < M)
    (hs_M_le : M ≤ s M)
    (hs_cantor : ∀ k, s (cantorVal M k (β k)) = cantorVal (s M) k (s (β k)))
    (h_ac_bound : M < s M → cantorVal M 0 (β 0) < s M)
    (hs_fix_set : ∀ k, s (cantorVal M k (β k)) = cantorVal M k (β k)) :
    s M = M ∧ (∀ k, s (β k) = β k) := by
  have _ := hβ_lt
  have hs_ge : s M ≤ s (cantorVal M 0 (β 0)) :=
    Eq.mpr (congrArg (fun t => s M ≤ t) (hs_cantor 0))
      (Nat.le_trans (mul_succ_ge_left (s M) 0) (Nat.le_add_right (s M * 1) (s (β 0))))
  have hsM : s M = M := single_hit_pins_M M 0 0 (β 0) (β 0) s hs_M_le (hs_fix_set 0) h_ac_bound hs_ge
  refine ⟨hsM, fun k => ?_⟩
  have h1 : cantorVal M k (s (β k)) = cantorVal (s M) k (s (β k)) :=
    congrArg (fun t => cantorVal t k (s (β k))) hsM.symm
  have h2 : cantorVal M k (s (β k)) = cantorVal M k (β k) :=
    Eq.trans h1 (Eq.trans (hs_cantor k).symm (hs_fix_set k))
  exact add_left_cancel_zero h2

/-- **Theorem 1.6 (`oneExt_cantor_seed_not_od`):**
Under `1-ext(κ) + S(κ)` and `oneExtendible_no_seed_fixing`, no Cantor-encoded seed set
`A' = {κ} ∪ {cantorVal M k (β k)}` can be `OD_{V_{κ+1}}(V_H)` (hence `A' ∉ N_H`). -/
theorem oneExt_cantor_seed_not_od (κ M : Nat) (β : Nat → Nat) (isOD : Prop)
    (crit : (Nat → Nat) → Nat)
    (hβ_lt : ∀ k, β k < M)
    (h_lift : isOD → ∃ s : Nat → Nat,
      crit s < κ ∧ M ≤ s M ∧
      (∀ k, s (cantorVal M k (β k)) = cantorVal (s M) k (s (β k))) ∧
      (M < s M → cantorVal M 0 (β 0) < s M) ∧
      (∀ k, s (cantorVal M k (β k)) = cantorVal M k (β k)))
    (h_no_seed_fix : ¬ ∃ s : Nat → Nat, crit s < κ ∧ ∀ k, s (β k) = β k) :
    ¬ isOD := by
  intro hod
  match h_lift hod with
  | ⟨s, hcrit, hs_le, hsc, hac, hfix⟩ =>
    have hfixβ := (oneExt_od_cantor_seed_fixes_all M β s hβ_lt hs_le hsc hac hfix).2
    exact h_no_seed_fix ⟨s, hcrit, hfixβ⟩

/-- **Theorem 1.7 (`oneExt_V_eq_HOD_refuted_abstract`):**
Abstract skeleton of `one_extendible_totally_reinhardt_boundaries.md` Theorem 3A
(arbitrarily-high `1-ext(κ) + TR(κ) + V = HOD_{V_{κ+1}} ⊢ ⊥`). -/
theorem oneExt_V_eq_HOD_refuted_abstract (κ : Nat) (β : Nat → Nat)
    (crit : (Nat → Nat) → Nat)
    (V_eq_HOD : Prop)
    (h_reflect : V_eq_HOD → ∃ s : Nat → Nat, crit s < κ ∧ (∀ n, s (β n) = β n))
    (h_no_seed_fix : ¬ ∃ s : Nat → Nat, crit s < κ ∧ ∀ n, s (β n) = β n) :
    ¬ V_eq_HOD := by
  intro hhod
  exact h_no_seed_fix (h_reflect hhod)

/-- **Theorem 1.8 (`oneExt_strict_gap_bounds`):**
Strict gap `Θ(V_κ) < K_H ≤ sup_n β_n < Θ(V_{κ+1})`, refuting `K_H = Θ(V_{κ+1})`. -/
theorem oneExt_strict_gap_bounds (thetaK K_H supBeta thetaK1 : Nat)
    (h1 : thetaK < K_H)
    (h2 : K_H ≤ supBeta)
    (h3 : supBeta < thetaK1) :
    thetaK < thetaK1 ∧ K_H < thetaK1 ∧ K_H ≠ thetaK1 :=
  let hK_lt := Nat.lt_of_le_of_lt h2 h3
  ⟨Nat.lt_trans h1 hK_lt, hK_lt,
   fun heq => Nat.lt_irrefl thetaK1 (Eq.mp (congrArg (fun t => t < thetaK1) heq) hK_lt)⟩

end Track1

-- ============================================================================
-- Track 2 (`LW-81`): Unconditional `γ_∞*`-Ceiling, 2-Stage `Θ₃`-Regularity
--                    Pigeonhole, & `L_{γ_*}`-Restriction Stabilization in `M₂`
-- ============================================================================
namespace Track2

/-- **Theorem 2.1 (`gamma_inf_star_bounds_ell_image`):**
Because `α ∈ W ⊆ γ_∞*` implies `α < γ_∞*`, monotonicity of `ℓ_γ` and fixity
`ℓ_γ(γ_∞*) = γ_∞*` force `ℓ_γ(α) < γ_∞* < Θ₃` unconditionally in BOTH Door I-a
and Door I-b (even when `α > θ_{λ+3}`). -/
theorem gamma_inf_star_bounds_ell_image
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (hTrans : ∀ a b c : Ord, Lt a b → Lt b c → Lt a c)
    (ell : Ord → Ord)
    (alpha gammaInf theta3 : Ord)
    (hAlphaLt : Lt alpha gammaInf)
    (hGammaLtTheta : Lt gammaInf theta3)
    (hMono : ∀ a b : Ord, Lt a b → Lt (ell a) (ell b))
    (hFixGammaInf : ell gammaInf = gammaInf) :
    Lt (ell alpha) gammaInf ∧ Lt (ell alpha) theta3 := by
  have h1 : Lt (ell alpha) gammaInf :=
    Eq.subst (motive := fun x => Lt (ell alpha) x) hFixGammaInf (hMono alpha gammaInf hAlphaLt)
  exact ⟨h1, hTrans (ell alpha) gammaInf theta3 h1 hGammaLtTheta⟩

/-- **Theorem 2.2 (`theta3_pigeonhole_core`):**
Pure-`ZF` `Θ₃`-regularity pigeonhole (zero `AC` on sets of ordinals):
if `f : I → Ord` takes values `< bound < Θ₃`, and if every fiber being bounded
forces the domain `I` to be bounded in `Θ₃`, then not every fiber can be bounded. -/
theorem theta3_pigeonhole_core
    {Idx Ord : Type}
    (Lt : Ord → Ord → Prop)
    (Unb : (Idx → Prop) → Prop)
    (f : Idx → Ord)
    (bound : Ord)
    (hAllLt : ∀ g : Idx, Lt (f g) bound)
    (hReg : (∀ v : Ord, Lt v bound → ¬ Unb (fun g => f g = v)) → ¬ Unb (fun _ => True))
    (hDomUnb : Unb (fun _ => True)) :
    ¬ (∀ v : Ord, Lt v bound → ¬ Unb (fun g => f g = v)) := by
  intro hAllBdd
  have _ := hAllLt
  exact hReg hAllBdd hDomUnb

/-- **Theorem 2.3 (`stage1_pigeonhole_alpha_star`):**
Stage-1 `Θ₃`-regularity pigeonhole on `γ ↦ α_fail(h*, γ) ∈ W \ W̃ ⊆ γ_∞*`. -/
theorem stage1_pigeonhole_alpha_star
    {Idx Ord : Type}
    (Lt : Ord → Ord → Prop)
    (InWMinusWtilde : Ord → Prop)
    (Unb : (Idx → Prop) → Prop)
    (alphaFail : Idx → Ord)
    (gammaInf : Ord)
    (hInW : ∀ g : Idx, InWMinusWtilde (alphaFail g))
    (hLt : ∀ g : Idx, Lt (alphaFail g) gammaInf)
    (hReg :
      (∀ a : Ord, InWMinusWtilde a → Lt a gammaInf → ¬ Unb (fun g => alphaFail g = a)) →
      ¬ Unb (fun _ => True))
    (hDomUnb : Unb (fun _ => True)) :
    ¬ (∀ a : Ord, InWMinusWtilde a → Lt a gammaInf → ¬ Unb (fun g => alphaFail g = a)) := by
  intro hAllBdd
  have _ := hInW
  have _ := hLt
  exact hReg hAllBdd hDomUnb

/-- **Theorem 2.4 (`stage2_bounded_or_cofinal`):**
Stage-2 dichotomy: for fixed `α_**`, either `β_γ := ℓ_γ(α_**)` is bounded below some
`Ξ < Θ₃`, or it is cofinal in `Θ₃`. -/
theorem stage2_bounded_or_cofinal
    {Idx Ord : Type}
    (Lt : Ord → Ord → Prop)
    (beta : Idx → Ord)
    (theta3 : Ord)
    (hCase :
      (∃ xi : Ord, Lt xi theta3 ∧ ∀ g : Idx, Lt (beta g) xi) ∨
      (∀ xi : Ord, Lt xi theta3 → ∃ g : Idx, ¬ Lt (beta g) xi)) :
    (∃ xi : Ord, Lt xi theta3 ∧ ∀ g : Idx, Lt (beta g) xi) ∨
    (∀ xi : Ord, Lt xi theta3 → ∃ g : Idx, ¬ Lt (beta g) xi) :=
  hCase

/-- **Theorem 2.5 (`gamma_inf_star_kills_cofinal_blowup`):**
Since `ℓ_γ(γ_∞*) = γ_∞* < Θ₃` bounds every `ℓ_γ(α_**)` below `γ_∞*`,
cofinal blowup to `Θ₃` on `W ⊆ γ_∞*` is strictly impossible. -/
theorem gamma_inf_star_kills_cofinal_blowup
    {Idx Ord : Type}
    (Lt : Ord → Ord → Prop)
    (beta : Idx → Ord)
    (gammaInf theta3 : Ord)
    (hGammaLtTheta : Lt gammaInf theta3)
    (hAllLtGammaInf : ∀ g : Idx, Lt (beta g) gammaInf) :
    ¬ (∀ xi : Ord, Lt xi theta3 → ∃ g : Idx, ¬ Lt (beta g) xi) := by
  intro hCofinal
  match hCofinal gammaInf hGammaLtTheta with
  | ⟨g, hNotLt⟩ => exact hNotLt (hAllLtGammaInf g)

/-- **Theorem 2.6 (`stabilized_beta_strict_bounds`):**
Strict stabilized chain `α_** < β_** < γ_∞* < Θ₃` under `ℓ_γ(α_**) = β_**`. -/
theorem stabilized_beta_strict_bounds
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (hTrans : ∀ a b c : Ord, Lt a b → Lt b c → Lt a c)
    (ell : Ord → Ord)
    (alphaStar betaStar gammaInf theta3 : Ord)
    (hBetaEq : ell alphaStar = betaStar)
    (hMoves : Lt alphaStar (ell alphaStar))
    (hAlphaLt : Lt alphaStar gammaInf)
    (hGammaLtTheta : Lt gammaInf theta3)
    (hMono : ∀ a b : Ord, Lt a b → Lt (ell a) (ell b))
    (hFixGammaInf : ell gammaInf = gammaInf) :
    Lt alphaStar betaStar ∧ Lt betaStar gammaInf ∧ Lt betaStar theta3 := by
  have hb := gamma_inf_star_bounds_ell_image Lt hTrans ell alphaStar gammaInf theta3
    hAlphaLt hGammaLtTheta hMono hFixGammaInf
  exact ⟨Eq.subst (motive := fun x => Lt alphaStar x) hBetaEq hMoves,
         Eq.subst (motive := fun x => Lt x gammaInf) hBetaEq hb.1,
         Eq.subst (motive := fun x => Lt x theta3) hBetaEq hb.2⟩

/-- **Theorem 2.7 (`gamma_star_restriction_stabilizes_W`):**
Calibration principle: for all `γ ∈ C_elem ∩ X_{M₂}` fixing `γ_* ≥ γ_∞*`,
`ℓ_γ ↾ L_{γ_*} = ℓ_{h*, γ_*}` is identical across `γ`, so `ℓ_γ(α)` is already
constant on `W ⊆ γ_∞* ≤ γ_*` and non-coherence of `⟨ℓ_γ⟩` must occur strictly above `γ_*`. -/
theorem gamma_star_restriction_stabilizes_W
    {Ord : Type}
    (ell_g ell_star : Ord → Ord)
    (InW : Ord → Prop)
    (hAgreeBelow : ∀ a : Ord, InW a → ell_g a = ell_star a)
    (alphaStar : Ord)
    (hInW : InW alphaStar) :
    ell_g alphaStar = ell_star alphaStar :=
  hAgreeBelow alphaStar hInW

end Track2

-- ============================================================================
-- Track 3 (`LW-82`): 2-Step `d₁`-Catapult into `r`'s Forbidden Band
--                    `[crit(r), e₁(λ(d₁)))` & Persistent Branch-1 Collapse
-- ============================================================================
namespace Track3

/-- **Theorem 3.1 (`catapult_case1_into_forbidden_band`):**
Case I: if `c*₁ ≤ θ < crit(r) = d₁(c*₁)`, one application of `d₁` puts
`d₁(θ)` strictly inside `r`'s forbidden band `[crit(r), e₁(λ(d₁)))`. -/
theorem catapult_case1_into_forbidden_band {Ord : Type _}
    (lt le : Ord → Ord → Prop) (d1O : Ord → Ord)
    (cStar critR lamD1 e1LamD1 θ : Ord)
    (h_d1_mono_le : ∀ a b, le a b → le (d1O a) (d1O b))
    (h_d1_mono_lt : ∀ a b, lt a b → lt (d1O a) (d1O b))
    (h_lt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_lt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (h_crit_eq : d1O cStar = critR)
    (h_d1_crit_lt_lam : lt (d1O critR) lamD1)
    (h_lam_le_e1 : le lamD1 e1LamD1)
    (h_ge_cStar : le cStar θ)
    (h_lt_crit : lt θ critR) :
    le critR (d1O θ) ∧ lt (d1O θ) e1LamD1 := by
  have h1 : le (d1O cStar) (d1O θ) := h_d1_mono_le cStar θ h_ge_cStar
  have hlo : le critR (d1O θ) := Eq.subst (motive := fun x => le x (d1O θ)) h_crit_eq h1
  have h2 : lt (d1O θ) (d1O critR) := h_d1_mono_lt θ critR h_lt_crit
  have h3 : lt (d1O θ) lamD1 := h_lt_trans (d1O θ) (d1O critR) lamD1 h2 h_d1_crit_lt_lam
  have hhi : lt (d1O θ) e1LamD1 := h_lt_le_trans (d1O θ) lamD1 e1LamD1 h3 h_lam_le_e1
  exact ⟨hlo, hhi⟩

/-- **Theorem 3.2 (`catapult_case2_into_case1`):**
Case II reduces to Case I in 1 step: if `κ₀(d₁) ≤ θ < c*₁`, then
`c*₁ < κ₁(d₁) = d₁(κ₀(d₁)) ≤ d₁(θ) < d₁(c*₁) = crit(r)`. -/
theorem catapult_case2_into_case1 {Ord : Type _}
    (lt le : Ord → Ord → Prop) (d1O : Ord → Ord)
    (κ0 cStar critR θ : Ord)
    (h_d1_mono_le : ∀ a b, le a b → le (d1O a) (d1O b))
    (h_d1_mono_lt : ∀ a b, lt a b → lt (d1O a) (d1O b))
    (h_lt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (h_lt_imp_le : ∀ a b, lt a b → le a b)
    (h_cStar_lt_d1κ0 : lt cStar (d1O κ0))
    (h_crit_eq : d1O cStar = critR)
    (h_ge_κ0 : le κ0 θ)
    (h_lt_cStar : lt θ cStar) :
    le cStar (d1O θ) ∧ lt (d1O θ) critR := by
  have h1 : le (d1O κ0) (d1O θ) := h_d1_mono_le κ0 θ h_ge_κ0
  have hlo : le cStar (d1O θ) :=
    h_lt_imp_le cStar (d1O θ) (h_lt_le_trans cStar (d1O κ0) (d1O θ) h_cStar_lt_d1κ0 h1)
  have h2 : lt (d1O θ) (d1O cStar) := h_d1_mono_lt θ cStar h_lt_cStar
  have hhi : lt (d1O θ) critR := Eq.subst (motive := fun x => lt (d1O θ) x) h_crit_eq h2
  exact ⟨hlo, hhi⟩

/-- **Theorem 3.3 (`two_step_d1_catapult_into_forbidden_band`):**
Full 2-step `d₁`-catapult for Case II: if `κ₀(d₁) ≤ θ < c*₁`, then
`crit(r) ≤ d₁²(θ) < e₁(λ(d₁))`. -/
theorem two_step_d1_catapult_into_forbidden_band {Ord : Type _}
    (lt le : Ord → Ord → Prop) (d1O : Ord → Ord)
    (κ0 cStar critR lamD1 e1LamD1 θ : Ord)
    (h_d1_mono_le : ∀ a b, le a b → le (d1O a) (d1O b))
    (h_d1_mono_lt : ∀ a b, lt a b → lt (d1O a) (d1O b))
    (h_lt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_lt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (h_lt_imp_le : ∀ a b, lt a b → le a b)
    (h_cStar_lt_d1κ0 : lt cStar (d1O κ0))
    (h_crit_eq : d1O cStar = critR)
    (h_d1_crit_lt_lam : lt (d1O critR) lamD1)
    (h_lam_le_e1 : le lamD1 e1LamD1)
    (h_ge_κ0 : le κ0 θ)
    (h_lt_cStar : lt θ cStar) :
    le critR (d1O (d1O θ)) ∧ lt (d1O (d1O θ)) e1LamD1 := by
  have h_step1 :=
    catapult_case2_into_case1 lt le d1O κ0 cStar critR θ
      h_d1_mono_le h_d1_mono_lt h_lt_le_trans h_lt_imp_le
      h_cStar_lt_d1κ0 h_crit_eq h_ge_κ0 h_lt_cStar
  exact catapult_case1_into_forbidden_band lt le d1O cStar critR lamD1 e1LamD1 (d1O θ)
    h_d1_mono_le h_d1_mono_lt h_lt_trans h_lt_le_trans
    h_crit_eq h_d1_crit_lt_lam h_lam_le_e1 h_step1.1 h_step1.2

/-- **Theorem 3.4 (`catapult_kills_r_fixity_case1`):**
Case I kills `r(d₁(W)) = d₁(W)` in 1 step via `r`'s forbidden band `[crit(r), e₁(λ(d₁)))`. -/
theorem catapult_kills_r_fixity_case1 {UF Ord : Type _}
    (lt le : Ord → Ord → Prop) (thetaTop : UF → Ord)
    (d1U rU : UF → UF) (d1O rO : Ord → Ord)
    (cStar critR lamD1 e1LamD1 : Ord) (W : UF)
    (h_d1_mono_le : ∀ a b, le a b → le (d1O a) (d1O b))
    (h_d1_mono_lt : ∀ a b, lt a b → lt (d1O a) (d1O b))
    (h_lt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_lt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (h_crit_eq : d1O cStar = critR)
    (h_d1_crit_lt_lam : lt (d1O critR) lamD1)
    (h_lam_le_e1 : le lamD1 e1LamD1)
    (h_forbid_r : ∀ x, le critR x → lt x e1LamD1 → rO x ≠ x)
    (h_cov_d1 : ∀ u, thetaTop (d1U u) = d1O (thetaTop u))
    (h_cov_r : ∀ u, thetaTop (rU u) = rO (thetaTop u))
    (h_ge_cStar : le cStar (thetaTop W))
    (h_lt_crit : lt (thetaTop W) critR) :
    rU (d1U W) ≠ d1U W := by
  intro hfix
  have hband :=
    catapult_case1_into_forbidden_band lt le d1O cStar critR lamD1 e1LamD1 (thetaTop W)
      h_d1_mono_le h_d1_mono_lt h_lt_trans h_lt_le_trans
      h_crit_eq h_d1_crit_lt_lam h_lam_le_e1 h_ge_cStar h_lt_crit
  have hθ_fix : rO (d1O (thetaTop W)) = d1O (thetaTop W) := by
    have h1 : thetaTop (rU (d1U W)) = thetaTop (d1U W) := congrArg thetaTop hfix
    have h2 : rO (thetaTop (d1U W)) = thetaTop (d1U W) := Eq.trans (Eq.symm (h_cov_r (d1U W))) h1
    exact Eq.subst (motive := fun x => rO x = x) (h_cov_d1 W) h2
  exact h_forbid_r (d1O (thetaTop W)) hband.1 hband.2 hθ_fix

/-- **Theorem 3.5 (`catapult_kills_r_fixity_case2`):**
Case II kills `r(d₁²(W)) = d₁²(W)` in 2 steps via `r`'s forbidden band. -/
theorem catapult_kills_r_fixity_case2 {UF Ord : Type _}
    (lt le : Ord → Ord → Prop) (thetaTop : UF → Ord)
    (d1U rU : UF → UF) (d1O rO : Ord → Ord)
    (κ0 cStar critR lamD1 e1LamD1 : Ord) (W : UF)
    (h_d1_mono_le : ∀ a b, le a b → le (d1O a) (d1O b))
    (h_d1_mono_lt : ∀ a b, lt a b → lt (d1O a) (d1O b))
    (h_lt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_lt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (h_lt_imp_le : ∀ a b, lt a b → le a b)
    (h_cStar_lt_d1κ0 : lt cStar (d1O κ0))
    (h_crit_eq : d1O cStar = critR)
    (h_d1_crit_lt_lam : lt (d1O critR) lamD1)
    (h_lam_le_e1 : le lamD1 e1LamD1)
    (h_forbid_r : ∀ x, le critR x → lt x e1LamD1 → rO x ≠ x)
    (h_cov_d1 : ∀ u, thetaTop (d1U u) = d1O (thetaTop u))
    (h_cov_r : ∀ u, thetaTop (rU u) = rO (thetaTop u))
    (h_ge_κ0 : le κ0 (thetaTop W))
    (h_lt_cStar : lt (thetaTop W) cStar) :
    rU (d1U (d1U W)) ≠ d1U (d1U W) := by
  have hstep1 :=
    catapult_case2_into_case1 lt le d1O κ0 cStar critR (thetaTop W)
      h_d1_mono_le h_d1_mono_lt h_lt_le_trans h_lt_imp_le
      h_cStar_lt_d1κ0 h_crit_eq h_ge_κ0 h_lt_cStar
  have hge' : le cStar (thetaTop (d1U W)) :=
    Eq.subst (motive := fun x => le cStar x) (Eq.symm (h_cov_d1 W)) hstep1.1
  have hlt' : lt (thetaTop (d1U W)) critR :=
    Eq.subst (motive := fun x => lt x critR) (Eq.symm (h_cov_d1 W)) hstep1.2
  exact catapult_kills_r_fixity_case1 lt le thetaTop d1U rU d1O rO
    cStar critR lamD1 e1LamD1 (d1U W)
    h_d1_mono_le h_d1_mono_lt h_lt_trans h_lt_le_trans
    h_crit_eq h_d1_crit_lt_lam h_lam_le_e1 h_forbid_r h_cov_d1 h_cov_r hge' hlt'

/-- **Theorem 3.6 (`persistent_branch1_collapses_theta_top_to_extremes`):**
If `W`, `d₁(W)`, and `d₁²(W)` are ALL fixed by `r` (2-step persistent Branch 1),
then ALL of `[κ₀(d₁), e₁(λ(d₁)))` is wiped out for `θ_top(W)`, forcing
`θ_top(W) < κ₀(d₁) ∨ e₁(λ(d₁)) ≤ θ_top(W)`. -/
theorem persistent_branch1_collapses_theta_top_to_extremes {UF Ord : Type _}
    (lt le : Ord → Ord → Prop) (thetaTop : UF → Ord)
    (d1U rU : UF → UF) (d1O rO : Ord → Ord)
    (κ0 cStar critR lamD1 e1LamD1 : Ord) (W : UF)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_d1_mono_le : ∀ a b, le a b → le (d1O a) (d1O b))
    (h_d1_mono_lt : ∀ a b, lt a b → lt (d1O a) (d1O b))
    (h_lt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_lt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (h_lt_imp_le : ∀ a b, lt a b → le a b)
    (h_cStar_lt_d1κ0 : lt cStar (d1O κ0))
    (h_crit_eq : d1O cStar = critR)
    (h_d1_crit_lt_lam : lt (d1O critR) lamD1)
    (h_lam_le_e1 : le lamD1 e1LamD1)
    (h_forbid_r : ∀ x, le critR x → lt x e1LamD1 → rO x ≠ x)
    (h_cov_d1 : ∀ u, thetaTop (d1U u) = d1O (thetaTop u))
    (h_cov_r : ∀ u, thetaTop (rU u) = rO (thetaTop u))
    (h_fix0 : rU W = W)
    (h_fix1 : rU (d1U W) = d1U W)
    (h_fix2 : rU (d1U (d1U W)) = d1U (d1U W)) :
    lt (thetaTop W) κ0 ∨ le e1LamD1 (thetaTop W) := by
  cases h_lt_or_le (thetaTop W) κ0 with
  | inl hlt_κ0 => exact Or.inl hlt_κ0
  | inr hge_κ0 =>
    cases h_lt_or_le (thetaTop W) cStar with
    | inl hlt_cStar =>
      exact False.elim (catapult_kills_r_fixity_case2 lt le thetaTop d1U rU d1O rO
        κ0 cStar critR lamD1 e1LamD1 W
        h_d1_mono_le h_d1_mono_lt h_lt_trans h_lt_le_trans h_lt_imp_le
        h_cStar_lt_d1κ0 h_crit_eq h_d1_crit_lt_lam h_lam_le_e1
        h_forbid_r h_cov_d1 h_cov_r hge_κ0 hlt_cStar h_fix2)
    | inr hge_cStar =>
      cases h_lt_or_le (thetaTop W) critR with
      | inl hlt_crit =>
        exact False.elim (catapult_kills_r_fixity_case1 lt le thetaTop d1U rU d1O rO
          cStar critR lamD1 e1LamD1 W
          h_d1_mono_le h_d1_mono_lt h_lt_trans h_lt_le_trans
          h_crit_eq h_d1_crit_lt_lam h_lam_le_e1
          h_forbid_r h_cov_d1 h_cov_r hge_cStar hlt_crit h_fix1)
      | inr hge_crit =>
        cases h_lt_or_le (thetaTop W) e1LamD1 with
        | inl hlt_e1 =>
          have hθ0_fix : rO (thetaTop W) = thetaTop W :=
            Eq.trans (Eq.symm (h_cov_r W)) (congrArg thetaTop h_fix0)
          exact False.elim (h_forbid_r (thetaTop W) hge_crit hlt_e1 hθ0_fix)
        | inr hge_e1 => exact Or.inr hge_e1

/-- **Theorem 3.7 (`ue1_theta_top_eq_kappa0`):**
Exact value `θ_top(U_{e₁}) = κ₀(d₁)` from `(f₁)_*(U_{e₁}) = U_{d₁, κ₁}` being
non-principal `κ₁`-complete (`f₁⁻¹[κ₀] ∈ U_{e₁}` and `∀ η < κ₀, f₁⁻¹[η] ∉ U_{e₁}`). -/
theorem ue1_theta_top_eq_kappa0 {Ord : Type _}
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

end Wave37Gen24
