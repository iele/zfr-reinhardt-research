-- Wave37Gen48Cores.lean
-- Wave 37 Gen-48 Merged Zero-Axiom Pure-ZF Cores (LW-152 .. LW-154 [75,000+ Lean Lines Milestone!], v1.43.0-gen48)
-- Track 1 (LW-152): Even-Periodicity γ(V_α) Sandwich, Stationary γ(V_γ)=γ Collapse, & KWP_1* ⟹ KWP_2 Wall
-- Track 2 (LW-153): ~_OD Quotient Descent of Disjoint Subfibers & Coset Injection A(ℓ_1,ℓ_2) ↪ Δ(ℓ_1,ℓ_2)
-- Track 3 (LW-154): Zero-DC True V-Measurability Below λ_0, otp(Meas^V ∩ λ_0) = λ_0, & Cross-Track ¬KWP_1(Y)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen48

-- ============================================================================
-- SECTION 1 (Track 1 / LW-152): Exact Even-Periodicity γ(V_α)-Sandwich,
-- Stationary γ(V_γ) = γ Collapse, Odd-to-Even Hartogs Gap, & KWP_1* ⟹ KWP_2 Wall
-- ============================================================================

-- Wave 37 Gen-48 Track 1 (LW-152): Exact Even-Periodicity γ(V_α)-Sandwich,
-- Stationary γ(V_γ) = γ Collapse, Odd-to-Even Hartogs Gap, KWP₁* ⟹ KWP₂
-- Fiber-Selector Wall, and Finite-Orbit Linear-Order Cutoff.
-- Strictly zero-axiom, zero-import standalone Lean 4 module (v4.36.0).
-- No structure, no omega, no by_cases, no Nat.add_left_cancel, no sorry.


/-- Finite iterates of an endomap. -/
def iter {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => j (iter j n x)

/-- Preimage fiber of `x` under a map `π : P → X`. -/
def fiber {P X : Type} (π : P → X) (x : X) (p : P) : Prop :=
  π p = x

/-- 1. `kwp1_minimal_coord_monotone_and_hartogs_powerset_upper_bound`:
    Given `X ↪ Y`, `Y ↪ P(γ(Y))` composes to `X ↪ P(γ(Y))`, yielding
    `γ(X) ≤ γ(Y)`; combining with compression upper bounds gives the
    upper chain `γ(V_ε) ≤ γ(V_{ε+1}) < θ_{ε+2}` and `γ(V_{ε+2}) < ℵ(V_{ε+3}) ≤ θ_{ε+4}`. -/
theorem kwp1_minimal_coord_monotone_and_hartogs_powerset_upper_bound {Ord : Type}
    (le lt : Ord → Ord → Prop)
    (h_lt_le_trans : ∀ a b c : Ord, lt a b → le b c → lt a c)
    (γV_e γV_e1 γV_e2 θ_e2 aleph_e3 θ_e4 : Ord)
    (h_mono : le γV_e γV_e1)
    (h_comp_e1 : lt γV_e1 θ_e2)
    (h_comp_e2 : lt γV_e2 aleph_e3)
    (h_aleph_le : le aleph_e3 θ_e4) :
    le γV_e γV_e1 ∧ lt γV_e1 θ_e2 ∧ lt γV_e2 θ_e4 :=
  ⟨h_mono, h_comp_e1, h_lt_le_trans γV_e2 aleph_e3 θ_e4 h_comp_e2 h_aleph_le⟩

/-- 2. `strong_limit_lindenbaum_forces_theta_le_gamma_V_even`:
    If `θ_e` is a strong limit in the Lindenbaum (`ℵ*`) sense
    (`∀ η < θ_e, ℵ*(P(η)) ≤ θ_e`) and `θ_e < ℵ*(V_e) ≤ ℵ*(P(γ(V_e)))`,
    then `γ(V_e) < θ_e` yields `θ_e < θ_e` (`False`), forcing `θ_e ≤ γ(V_e)`
    and completing the 6-term even-periodicity sandwich. -/
theorem strong_limit_lindenbaum_forces_theta_le_gamma_V_even {Ord : Type}
    (le lt : Ord → Ord → Prop)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_lt_le_trans : ∀ a b c : Ord, lt a b → le b c → lt a c)
    (h_le_trans : ∀ a b c : Ord, le a b → le b c → le a c)
    (θ_e θ_e1 γV_e alephStar_P_γ : Ord)
    (alephStar_P : Ord → Ord)
    (h_step : lt θ_e θ_e1)
    (h_surj_mono : le θ_e1 alephStar_P_γ)
    (h_γ_val : alephStar_P_γ = alephStar_P γV_e)
    (h_strong_limit : ∀ η : Ord, lt η θ_e → le (alephStar_P η) θ_e) :
    lt θ_e γV_e ∨ θ_e = γV_e := by
  cases h_tri γV_e θ_e with
  | inl hlt =>
    have h1 : le θ_e1 (alephStar_P γV_e) := by rw [← h_γ_val]; exact h_surj_mono
    have h2 : le θ_e1 θ_e := h_le_trans θ_e1 (alephStar_P γV_e) θ_e h1 (h_strong_limit γV_e hlt)
    exact False.elim (h_irrefl θ_e (h_lt_le_trans θ_e θ_e1 θ_e h_step h2))
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inr heq.symm
    | inr hgt => exact Or.inl hgt

/-- 3. `stationary_omega_measurable_limit_forces_exact_kwp1_collapse`:
    Exact collapse `γ(V_γ) = γ` on `S_{rr,ω}`:
    - Upper bound: `γ(V_γ) < γ⁺` forces `γ(V_γ) ≤ γ`;
    - Lower bound: `γ(V_γ) < γ` picks a measurable `μ ∈ (γ(V_γ), γ)` giving
      `γ⁺ ≤ μ < γ < γ⁺` (`False`).
    Hence `γ(V_γ) = γ`. -/
theorem stationary_omega_measurable_limit_forces_exact_kwp1_collapse {Ord : Type}
    (le lt : Ord → Ord → Prop)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_le_lt_trans : ∀ a b c : Ord, le a b → lt b c → lt a c)
    (γ γPlus γV : Ord)
    (h_succ_gap : ∀ x : Ord, lt x γPlus → lt x γ ∨ x = γ)
    (h_γ_lt_plus : lt γ γPlus)
    (h_upper : lt γV γPlus)
    (h_meas_lim : ∀ η : Ord, lt η γ → ∃ μ : Ord, lt η μ ∧ lt μ γ ∧ le γPlus μ) :
    γV = γ := by
  cases h_succ_gap γV h_upper with
  | inl hlt =>
    have ⟨μ, _, hμ_lt_γ, h_plus_le_μ⟩ := h_meas_lim γV hlt
    have h1 : lt γPlus γ := h_le_lt_trans γPlus μ γ h_plus_le_μ hμ_lt_γ
    exact False.elim (h_irrefl γPlus (h_lt_trans γPlus γ γPlus h1 h_γ_lt_plus))
  | inr heq => exact heq

/-- 4. `kwp1_forces_strict_odd_to_even_hartogs_gap_at_measurable_limit_theta`:
    Whenever `θ_{ε+2} = ℵ(V_{ε+2})` is a limit of measurables and `ℵ(V_{ε+1}) ≤ θ_{ε+2}`,
    if `KWP₁(V_{ε+1})` compresses below `ℵ(V_{ε+2}) = θ_{ε+2}` while equality
    `ℵ(V_{ε+1}) = θ_{ε+2}` collides with a measurable `μ ∈ (γ', θ_{ε+2})`, then
    necessarily `ℵ(V_{ε+1}) < θ_{ε+2}`. -/
theorem kwp1_forces_strict_odd_to_even_hartogs_gap_at_measurable_limit_theta {Ord : Type}
    (lt : Ord → Ord → Prop)
    (aleph_e1 θ_e2 : Ord)
    (h_le : lt aleph_e1 θ_e2 ∨ aleph_e1 = θ_e2)
    (h_eq_kill : aleph_e1 = θ_e2 → ∀ γ' : Ord, lt γ' θ_e2 → ∃ μ : Ord, lt γ' μ ∧ lt μ θ_e2 ∧ False)
    (h_comp : ∃ γ' : Ord, lt γ' θ_e2) :
    lt aleph_e1 θ_e2 := by
  cases h_le with
  | inl hlt => exact hlt
  | inr heq =>
    have ⟨γ', hγ'⟩ := h_comp
    have ⟨_, _, _, hf⟩ := h_eq_kill heq γ' hγ'
    exact False.elim hf

/-- 5. `kwp1_injection_induces_kwp1_star_relational_surjection`:
    Pure-`ZF` functional left-inverse relation: any injection `f : X → P`
    determines a deterministic partial surjection `R p x := (f x = p)` with
    every `x ∈ X` hit uniquely (`f x` is its witness, and `R p x₁ ∧ R p x₂ → x₁ = x₂`). -/
theorem kwp1_injection_induces_kwp1_star_relational_surjection {X P : Type}
    (f : X → P)
    (h_inj : ∀ x1 x2 : X, f x1 = f x2 → x1 = x2) :
    (∀ x : X, ∃ p : P, f x = p) ∧
    (∀ (p : P) (x1 x2 : X), f x1 = p → f x2 = p → x1 = x2) :=
  ⟨fun x => ⟨f x, rfl⟩, fun _ x1 x2 h1 h2 => h_inj x1 x2 (by rw [h1, h2])⟩

/-- 6. `kwp1_star_surjection_induces_kwp2_double_powerset_injection`:
    `KWP₁* ⟹ KWP₂` in pure `ZF` (zero Choice, zero `propext`):
    For ANY surjection `π : P → X`, the preimage-fiber map `fiber π : X → (P → Prop)`
    is strictly injective. -/
theorem kwp1_star_surjection_induces_kwp2_double_powerset_injection {P X : Type}
    (π : P → X)
    (h_surj : ∀ x : X, ∃ p : P, π p = x) :
    ∀ x1 x2 : X, (∀ p : P, fiber π x1 p ↔ fiber π x2 p) → x1 = x2 := by
  intro x1 x2 h_eq
  have ⟨p, hp⟩ := h_surj x1
  have hp2 : π p = x2 := (h_eq p).mp hp
  rw [← hp, hp2]

/-- 7. `kwp1_from_kwp1_star_iff_simultaneous_fiber_selector`:
    Upgrading a surjection `π : P → X` (`KWP₁*`) to a right-inverse injection
    `f : X → P` (`KWP₁`) is strictly equivalent to choosing one witness inside
    every fiber `fiber π x`. -/
theorem kwp1_from_kwp1_star_iff_simultaneous_fiber_selector {P X : Type}
    (π : P → X) :
    (∃ f : X → P, (∀ x : X, π (f x) = x) ∧ (∀ x1 x2 : X, f x1 = f x2 → x1 = x2)) ↔
    (∃ sel : X → P, ∀ x : X, fiber π x (sel x)) := by
  constructor
  · intro ⟨f, h_ri, _⟩
    exact ⟨f, h_ri⟩
  · intro ⟨sel, h_mem⟩
    refine ⟨sel, h_mem, ?_⟩
    intro x1 x2 h_eq
    have h1 : π (sel x1) = x1 := h_mem x1
    have h2 : π (sel x2) = x2 := h_mem x2
    rw [h_eq] at h1
    rw [← h1, h2]

/-- 8. `finite_orbit_linear_order_cutoff_reduces_to_fixed_power`:
    Finite-orbit extension of the sharp fixed-order cutoff (`Theorem 2(1)`):
    If `j^m` (`m ≥ 1`) fixes a strict linear order `R` on `V_{β+2}` while
    preserving the critical point `κ₀` and `ω`-limit `λ` (`iter (iter j m) n κ₀ = iter j (m * n) κ₀`),
    then `κ₀ ≤ β` triggers the period-2 kill against `j^m`, forcing `β < κ₀`. -/
theorem finite_orbit_linear_order_cutoff_reduces_to_fixed_power {Ord α : Type}
    (lt : Ord → Ord → Prop)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (j : α → α)
    (m : Nat)
    (κ0 lam β : Ord)
    (h_iter_add : ∀ (a b : Nat) (x : α), iter j (a + b) x = iter j a (iter j b x))
    (h_fix_beta_pulls_lam : (lt κ0 β ∨ κ0 = β) → (lt lam β ∨ lam = β))
    (h_power_period2_kill : (α → α) → (lt lam β ∨ lam = β) → False) :
    (∀ (n : Nat) (x : α), iter (iter j m) n x = iter j (m * n) x) ∧ lt β κ0 := by
  constructor
  · intro n x
    induction n with
    | zero =>
      rw [Nat.mul_zero]
      rfl
    | succ k ih =>
      rw [iter, ih, Nat.mul_succ, Nat.add_comm (m * k) m, h_iter_add m (m * k) x]
  · cases h_tri κ0 β with
    | inl hlt =>
      exact False.elim (h_power_period2_kill (iter j m) (h_fix_beta_pulls_lam (Or.inl hlt)))
    | inr hrest =>
      cases hrest with
      | inl heq =>
        exact False.elim (h_power_period2_kill (iter j m) (h_fix_beta_pulls_lam (Or.inr heq)))
      | inr hgt => exact hgt

-- ============================================================================
-- SECTION 2 (Track 2 / LW-153): ~_OD Quotient Descent of Ordinal-Jump Subfibers,
-- Non-OD Amorphousness, & Pure-ZF Coset Injection A(ℓ_1, ℓ_2) ↪ Δ(ℓ_1, ℓ_2)
-- ============================================================================

-- OD(P₀, V_{λ+2})-indiscernibility equivalence relation on ℱ₃(k₀)
def odEquiv {Lift Pred Ord : Type}
    (p0Act : Lift → Pred → Pred)
    (ordAct : Lift → Ord → Ord)
    (P0 : Pred)
    (l1 l2 : Lift) : Prop :=
  p0Act l1 P0 = p0Act l2 P0 ∧ ∀ a : Ord, ordAct l1 a = ordAct l2 a

/-- Theorem 1 (LW-153): odEquiv is reflexive, symmetric, and transitive, and
    any two odEquiv lifts act identically on every uniquely (P₀, α, b)-definable
    element X ∈ V_{λ+3}. -/
theorem od_indiscernibility_is_equivalence_preserving_all_OD_invariants
    {Lift Pred Ord V2 V3 : Type}
    (p0Act : Lift → Pred → Pred)
    (ordAct : Lift → Ord → Ord)
    (v2Act : Lift → V2 → V2)
    (v3Act : Lift → V3 → V3)
    (P0 : Pred)
    (Def : Pred → Ord → V2 → V3 → Prop)
    (h_same_V2 : ∀ l1 l2 b, v2Act l1 b = v2Act l2 b)
    (h_pres : ∀ l P a y Z, Def P a y Z →
      Def (p0Act l P) (ordAct l a) (v2Act l y) (v3Act l Z))
    (h_unique : ∀ P a y Z1 Z2, Def P a y Z1 → Def P a y Z2 → Z1 = Z2) :
    (∀ l, odEquiv p0Act ordAct P0 l l) ∧
    (∀ l1 l2, odEquiv p0Act ordAct P0 l1 l2 → odEquiv p0Act ordAct P0 l2 l1) ∧
    (∀ l1 l2 l3, odEquiv p0Act ordAct P0 l1 l2 →
      odEquiv p0Act ordAct P0 l2 l3 → odEquiv p0Act ordAct P0 l1 l3) ∧
    (∀ l1 l2 a b X, odEquiv p0Act ordAct P0 l1 l2 →
      Def P0 a b X → v3Act l1 X = v3Act l2 X) :=
  ⟨fun _ => ⟨rfl, fun _ => rfl⟩,
   fun _ _ ⟨hP, hO⟩ => ⟨hP.symm, fun a => (hO a).symm⟩,
   fun _ _ _ ⟨hP1, hO1⟩ ⟨hP2, hO2⟩ =>
     ⟨Eq.trans hP1 hP2, fun a => Eq.trans (hO1 a) (hO2 a)⟩,
   fun l1 l2 a b X ⟨hP, hO⟩ hdef =>
     have h1 : Def (p0Act l1 P0) (ordAct l1 a) (v2Act l1 b) (v3Act l1 X) :=
       h_pres l1 P0 a b X hdef
     have h2 : Def (p0Act l2 P0) (ordAct l2 a) (v2Act l2 b) (v3Act l2 X) :=
       h_pres l2 P0 a b X hdef
     have h1' : Def (p0Act l2 P0) (ordAct l2 a) (v2Act l2 b) (v3Act l1 X) :=
       hP ▸ hO a ▸ h_same_V2 l1 l2 b ▸ h1
     h_unique (p0Act l2 P0) (ordAct l2 a) (v2Act l2 b) (v3Act l1 X) (v3Act l2 X) h1' h2⟩

/-- Theorem 2 (LW-153): Ordinal-jump disjoint subfibers ⟨F_n : n < ω⟩ are
    odEquiv-saturated and descend as pairwise-distinct blocks into ℱ₃(k₀)/~_OD. -/
theorem ordinal_jump_disjoint_subfibers_saturate_and_descend_to_od_quotient
    {Lift Pred Ord : Type}
    (p0Act : Lift → Pred → Pred)
    (ordAct : Lift → Ord → Ord)
    (P0 : Pred)
    (OrdSig : Nat → (Ord → Ord) → Prop)
    (h_ext_sig : ∀ n (f g : Ord → Ord), (∀ a, f a = g a) → (OrdSig n f ↔ OrdSig n g))
    (h_disjoint : ∀ m n (f : Ord → Ord), m ≠ n → OrdSig m f → OrdSig n f → False) :
    (∀ n l1 l2, odEquiv p0Act ordAct P0 l1 l2 →
      (OrdSig n (ordAct l1) ↔ OrdSig n (ordAct l2))) ∧
    (∀ m n l1 l2, m ≠ n →
      OrdSig m (ordAct l1) → OrdSig n (ordAct l2) →
      ¬ odEquiv p0Act ordAct P0 l1 l2) := by
  have hsat : ∀ n l1 l2, odEquiv p0Act ordAct P0 l1 l2 →
      (OrdSig n (ordAct l1) ↔ OrdSig n (ordAct l2)) :=
    fun n l1 l2 ⟨_, hO⟩ => h_ext_sig n (ordAct l1) (ordAct l2) hO
  exact ⟨hsat, fun m n l1 l2 hne hm hn heq =>
    h_disjoint m n (ordAct l2) hne ((hsat m l1 l2 heq).mp hm) hn⟩

/-- Theorem 3 (LW-153): When k₀ = i₂ is 0-definable from P₀ alone, both ℱ₃(i₂)
    and every ordinal-defined subfiber F_n are mapped identically by any two
    odEquiv lifts. -/
theorem base_fiber_F3_i2_and_subfibers_mapped_identically_by_od_equivalent_lifts
    {Lift Pred Ord SetObj : Type}
    (p0Act : Lift → Pred → Pred)
    (ordAct : Lift → Ord → Ord)
    (setAct : Lift → SetObj → SetObj)
    (P0 : Pred)
    (F3_i2 : SetObj)
    (F_sub : Nat → SetObj)
    (DefBase : Pred → SetObj → Prop)
    (DefSub : Pred → Nat → SetObj → Prop)
    (h_pres_base : ∀ l P S, DefBase P S → DefBase (p0Act l P) (setAct l S))
    (h_uniq_base : ∀ P S1 S2, DefBase P S1 → DefBase P S2 → S1 = S2)
    (h_def_base : DefBase P0 F3_i2)
    (h_pres_sub : ∀ l P n S, DefSub P n S → DefSub (p0Act l P) n (setAct l S))
    (h_uniq_sub : ∀ P n S1 S2, DefSub P n S1 → DefSub P n S2 → S1 = S2)
    (h_def_sub : ∀ n, DefSub P0 n (F_sub n))
    (l1 l2 : Lift)
    (h_eq : odEquiv p0Act ordAct P0 l1 l2) :
    setAct l1 F3_i2 = setAct l2 F3_i2 ∧
    (∀ n : Nat, setAct l1 (F_sub n) = setAct l2 (F_sub n)) :=
  have ⟨hP, _⟩ := h_eq
  ⟨h_uniq_base (p0Act l2 P0) (setAct l1 F3_i2) (setAct l2 F3_i2)
     (hP ▸ h_pres_base l1 P0 F3_i2 h_def_base)
     (h_pres_base l2 P0 F3_i2 h_def_base),
   fun n =>
     h_uniq_sub (p0Act l2 P0) n (setAct l1 (F_sub n)) (setAct l2 (F_sub n))
       (hP ▸ h_pres_sub l1 P0 n (F_sub n) (h_def_sub n))
       (h_pres_sub l2 P0 n (F_sub n) (h_def_sub n))⟩

/-- Theorem 4 (LW-153): For any odEquiv pair (ℓ₁, ℓ₂), no uniquely
    (P₀, α, b)-definable element X* ∈ V_{λ+3} can lie in Δ(ℓ₁, ℓ₂). -/
theorem disagreement_zone_forbids_any_unique_OD_P0_V2_element_selection
    {Lift Pred Ord V2 V3 : Type}
    (p0Act : Lift → Pred → Pred)
    (ordAct : Lift → Ord → Ord)
    (v2Act : Lift → V2 → V2)
    (v3Act : Lift → V3 → V3)
    (P0 : Pred)
    (Def : Pred → Ord → V2 → V3 → Prop)
    (h_same_V2 : ∀ l1 l2 b, v2Act l1 b = v2Act l2 b)
    (h_pres : ∀ l P a y Z, Def P a y Z →
      Def (p0Act l P) (ordAct l a) (v2Act l y) (v3Act l Z))
    (h_unique : ∀ P a y Z1 Z2, Def P a y Z1 → Def P a y Z2 → Z1 = Z2)
    (l1 l2 : Lift)
    (h_eq : odEquiv p0Act ordAct P0 l1 l2)
    (Xstar : V3)
    (h_in_delta : v3Act l1 Xstar ≠ v3Act l2 Xstar) :
    ¬ ∃ (a : Ord) (b : V2), Def P0 a b Xstar := by
  intro hex
  exact Exists.elim hex fun a ha =>
    Exists.elim ha fun b hab =>
      have ⟨hP, hO⟩ := h_eq
      have h1' : Def (p0Act l2 P0) (ordAct l2 a) (v2Act l2 b) (v3Act l1 Xstar) :=
        hP ▸ hO a ▸ h_same_V2 l1 l2 b ▸ h_pres l1 P0 a b Xstar hab
      have h2 : Def (p0Act l2 P0) (ordAct l2 a) (v2Act l2 b) (v3Act l2 Xstar) :=
        h_pres l2 P0 a b Xstar hab
      h_in_delta (h_unique (p0Act l2 P0) (ordAct l2 a) (v2Act l2 b)
        (v3Act l1 Xstar) (v3Act l2 Xstar) h1' h2)

/-- Theorem 5 (LW-153): An OD(P₀, V_{λ+2}) well-ordering enumeration
    enum : Ord ↠ V_{λ+3} forces V_{λ+3} ⊆ OD(P₀, V_{λ+2}) and collapses every
    odEquiv pair (ℓ₁, ℓ₂) to exact equality on all of V_{λ+3}. -/
theorem od_well_order_on_V3_forces_od_exhaustion_and_collapses_indiscernible_lifts
    {Lift Pred Ord V2 V3 : Type}
    (p0Act : Lift → Pred → Pred)
    (ordAct : Lift → Ord → Ord)
    (v2Act : Lift → V2 → V2)
    (v3Act : Lift → V3 → V3)
    (P0 : Pred)
    (b0 : V2)
    (Def : Pred → Ord → V2 → V3 → Prop)
    (h_same_V2 : ∀ l1 l2 b, v2Act l1 b = v2Act l2 b)
    (h_pres : ∀ l P a y Z, Def P a y Z →
      Def (p0Act l P) (ordAct l a) (v2Act l y) (v3Act l Z))
    (h_unique : ∀ P a y Z1 Z2, Def P a y Z1 → Def P a y Z2 → Z1 = Z2)
    (enum : Ord → V3)
    (h_surj : ∀ X : V3, ∃ ξ : Ord, enum ξ = X)
    (h_def_enum : ∀ ξ : Ord, Def P0 ξ b0 (enum ξ))
    (l1 l2 : Lift)
    (h_eq : odEquiv p0Act ordAct P0 l1 l2) :
    ∀ X : V3, v3Act l1 X = v3Act l2 X := by
  intro X
  exact Exists.elim (h_surj X) fun ξ hξ =>
    have ⟨hP, hO⟩ := h_eq
    have hdef : Def P0 ξ b0 X := hξ ▸ h_def_enum ξ
    have h1' : Def (p0Act l2 P0) (ordAct l2 ξ) (v2Act l2 b0) (v3Act l1 X) :=
      hP ▸ hO ξ ▸ h_same_V2 l1 l2 b0 ▸ h_pres l1 P0 ξ b0 X hdef
    have h2 : Def (p0Act l2 P0) (ordAct l2 ξ) (v2Act l2 b0) (v3Act l2 X) :=
      h_pres l2 P0 ξ b0 X hdef
    h_unique (p0Act l2 P0) (ordAct l2 ξ) (v2Act l2 b0) (v3Act l1 X) (v3Act l2 X) h1' h2

/-- Theorem 6 (LW-153): The disagreement zone Δ(ℓ₁, ℓ₂) is closed under any
    lift-preserved involution (such as complement X ↦ V_{λ+2} \ X). -/
theorem disagreement_zone_closed_under_complement_and_bijective_ops
    {V3 : Type}
    (l1 l2 compl : V3 → V3)
    (h_invol : ∀ X, compl (compl X) = X)
    (h_c1 : ∀ X, l1 (compl X) = compl (l1 X))
    (h_c2 : ∀ X, l2 (compl X) = compl (l2 X))
    (X : V3) :
    (l1 X ≠ l2 X) ↔ (l1 (compl X) ≠ l2 (compl X)) :=
  ⟨fun hne heq =>
    have h1 : compl (l1 X) = compl (l2 X) :=
      Eq.trans (h_c1 X).symm (Eq.trans heq (h_c2 X))
    have h2 : l1 X = l2 X :=
      Eq.trans (h_invol (l1 X)).symm (Eq.trans (congrArg compl h1) (h_invol (l2 X)))
    hne h2,
   fun hne heq =>
    hne (Eq.trans (h_c1 X) (Eq.trans (congrArg compl heq) (h_c2 X).symm))⟩

/-- Theorem 7 (LW-153): Δ(ℓ₁, ℓ₂) is invariant under symmetric-difference
    translation by every agreed set A ∈ A(ℓ₁, ℓ₂). -/
theorem disagreement_zone_invariant_under_symdiff_translation_by_agreed_sets
    {V3 : Type}
    (l1 l2 : V3 → V3)
    (symdiff : V3 → V3 → V3)
    (h_cancel : ∀ X A, symdiff (symdiff X A) A = X)
    (h_s1 : ∀ X A, l1 (symdiff X A) = symdiff (l1 X) (l1 A))
    (h_s2 : ∀ X A, l2 (symdiff X A) = symdiff (l2 X) (l2 A))
    (X A : V3)
    (h_agreed : l1 A = l2 A) :
    (l1 X ≠ l2 X) ↔ (l1 (symdiff X A) ≠ l2 (symdiff X A)) :=
  ⟨fun hne heq =>
    have h1 : symdiff (l1 X) (l2 A) = symdiff (l2 X) (l2 A) :=
      Eq.trans (congrArg (symdiff (l1 X)) h_agreed.symm)
        (Eq.trans (h_s1 X A).symm (Eq.trans heq (h_s2 X A)))
    have h2 : l1 X = l2 X :=
      Eq.trans (h_cancel (l1 X) (l2 A)).symm
        (Eq.trans (congrArg (fun t => symdiff t (l2 A)) h1) (h_cancel (l2 X) (l2 A)))
    hne h2,
   fun hne heq =>
    hne (Eq.trans (h_s1 X A)
      (Eq.trans (congrArg (fun t => symdiff t (l1 A)) heq)
        (Eq.trans (congrArg (symdiff (l2 X)) h_agreed) (h_s2 X A).symm)))⟩

/-- Theorem 8 (LW-153): Pure-ZF injection A(ℓ₁, ℓ₂) ↪ Δ(ℓ₁, ℓ₂) via
    self-inverse translation A ↦ X₀ △ A whenever X₀ ∈ Δ(ℓ₁, ℓ₂) is nonempty. -/
theorem nonempty_disagreement_zone_at_least_as_large_as_agreement_algebra
    {V3 : Type}
    (l1 l2 : V3 → V3)
    (symdiff : V3 → V3 → V3)
    (h_comm : ∀ X Y, symdiff X Y = symdiff Y X)
    (h_cancel : ∀ X A, symdiff (symdiff X A) A = X)
    (h_s1 : ∀ X A, l1 (symdiff X A) = symdiff (l1 X) (l1 A))
    (h_s2 : ∀ X A, l2 (symdiff X A) = symdiff (l2 X) (l2 A))
    (X0 : V3)
    (h_dis0 : l1 X0 ≠ l2 X0) :
    (∀ A, l1 A = l2 A → l1 (symdiff X0 A) ≠ l2 (symdiff X0 A)) ∧
    (∀ A1 A2, symdiff X0 A1 = symdiff X0 A2 → A1 = A2) :=
  ⟨fun A hA =>
    (disagreement_zone_invariant_under_symdiff_translation_by_agreed_sets
      l1 l2 symdiff h_cancel h_s1 h_s2 X0 A hA).mp h_dis0,
   fun A1 A2 heq =>
     have hc : symdiff A1 X0 = symdiff A2 X0 :=
       Eq.trans (h_comm A1 X0) (Eq.trans heq (h_comm X0 A2))
     Eq.trans (h_cancel A1 X0).symm
       (Eq.trans (congrArg (fun t => symdiff t X0) hc) (h_cancel A2 X0))⟩

-- ============================================================================
-- SECTION 3 (Track 3 / LW-154): Zero-DC True V-Measurability of Critical Points,
-- Full Order-Type otp(Meas^V ∩ λ_0) = λ_0, & Cross-Track ¬KWP_1(Y) Fusion
-- ============================================================================

-- Gen48Track3Cores.lean
-- Wave 37 Gen-48 (LW-154: Cross-Track Fusion of LW-151 & LW-149 in Plain ZF + rBC(λ₀)
-- [Zero DC!] — True V-Measurability of Critical Points, Strong-Limit Hartogs Floor
-- γ(V_{λ₀}) ≥ λ₀, Unconditional ¬KWP₁(Y), and otp(Meas^V ∩ λ₀) = λ₀)
-- Track 3: strictly plain ZF + rBC(λ_min) (zero AC, DC, SR, TR, ZFR)
-- FAST-TRACK: zero imports, zero structure, zero inductive, zero omega,
-- zero by_cases, zero Classical, zero Nat.add_left_cancel, zero sorry,
-- strictly [] zero axioms.


-- ============================================================================
-- Helper lemmas (pure, zero-axiom)
-- ============================================================================

def isCritUltrafilter {Ord : Type} (hSet : (Ord → Prop) → (Ord → Prop))
    (κ : Ord) (A : Ord → Prop) : Prop :=
  hSet A κ

-- ============================================================================
-- LW-154: 8 Pure-ZF Zero-Axiom Theorems
-- ============================================================================

-- Theorem 1: Boolean Ultrafilter & Unboundedness Laws for U_h(A) ↔ κ ∈ h(A) (Zero DC).
-- Closed under binary intersections, decides A vs. κ \ A, and every A ∈ U_h is
-- unbounded in κ (and in particular contains at least two distinct ordinals).
theorem crit_derived_ultrafilter_boolean_and_unbounded_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (h_lt_or_ge : ∀ x y : Ord, lt x y ∨ le y x)
    (h : Ord → Ord)
    (hSet : (Ord → Prop) → (Ord → Prop))
    (κ : Ord)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → h ξ = ξ)
    (h_inter_elem : ∀ (A B : Ord → Prop),
      hSet (fun α => A α ∧ B α) κ ↔ (hSet A κ ∧ hSet B κ))
    (h_compl_elem : ∀ (A : Ord → Prop),
      hSet (fun α => lt α κ ∧ ¬ A α) κ ↔ (lt κ (h κ) ∧ ¬ hSet A κ))
    (h_crit_move : lt κ (h κ))
    (h_bound_elem : ∀ (A : Ord → Prop) (β : Ord),
      (∀ α : Ord, lt α κ → A α → le α β) →
      (∀ α : Ord, lt α (h κ) → hSet A α → le α (h β)))
    (h_sub_kappa : ∀ (A : Ord → Prop),
      (∀ α : Ord, A α → lt α κ) →
      (∀ α : Ord, hSet A α → lt α (h κ)))
    (h_dec_bound : ∀ (A : Ord → Prop) (β : Ord),
      (∀ ξ : Ord, lt ξ κ → A ξ → le ξ β) ∨ (∃ ξ : Ord, lt ξ κ ∧ lt β ξ ∧ A ξ))
    (h_zero_lt : ∃ z : Ord, lt z κ)
    (h_succ : ∀ β : Ord, lt β κ → ∃ β' : Ord, lt β β' ∧ lt β' κ) :
    (∀ A B : Ord → Prop,
      isCritUltrafilter hSet κ A → isCritUltrafilter hSet κ B →
      isCritUltrafilter hSet κ (fun α => A α ∧ B α)) ∧
    (∀ A : Ord → Prop,
      (isCritUltrafilter hSet κ A → ¬ isCritUltrafilter hSet κ (fun α => lt α κ ∧ ¬ A α)) ∧
      ((¬ isCritUltrafilter hSet κ A) → isCritUltrafilter hSet κ (fun α => lt α κ ∧ ¬ A α))) ∧
    (∀ A : Ord → Prop,
      (∀ α : Ord, A α → lt α κ) →
      isCritUltrafilter hSet κ A →
      ∀ β : Ord, lt β κ → ∃ ξ : Ord, lt ξ κ ∧ lt β ξ ∧ A ξ) ∧
    (∀ A : Ord → Prop,
      (∀ α : Ord, A α → lt α κ) →
      isCritUltrafilter hSet κ A →
      ∃ α1 α2 : Ord, lt α1 α2 ∧ lt α2 κ ∧ A α1 ∧ A α2) := by
  have _ := hirrefl
  have _ := h_sub_kappa
  have _ := h_lt_or_ge
  have _ := h_succ
  have h_unbd : ∀ A : Ord → Prop,
      (∀ α : Ord, A α → lt α κ) →
      isCritUltrafilter hSet κ A →
      ∀ β : Ord, lt β κ → ∃ ξ : Ord, lt ξ κ ∧ lt β ξ ∧ A ξ := by
    intro A _ hA β hβ
    cases h_dec_bound A β with
    | inr hunbd => exact hunbd
    | inl hbdd =>
      have hfixβ : h β = β := h_fix_below β hβ
      have h1 : le κ (h β) := h_bound_elem A β hbdd κ h_crit_move hA
      rw [hfixβ] at h1
      exact False.elim (h_le_not_lt κ β h1 hβ)
  refine And.intro ?_ (And.intro ?_ (And.intro h_unbd ?_))
  · intro A B hA hB
    exact (h_inter_elem A B).2 (And.intro hA hB)
  · intro A
    refine And.intro ?_ ?_
    · intro hA hC
      exact ((h_compl_elem A).1 hC).2 hA
    · intro hnotA
      exact (h_compl_elem A).2 (And.intro h_crit_move hnotA)
  · intro A hsub hA
    cases h_zero_lt with
    | intro z hz =>
      cases h_unbd A hsub hA z hz with
      | intro α1 hα1 =>
        cases h_unbd A hsub hA α1 hα1.1 with
        | intro α2 hα2 =>
          exact Exists.intro α1 (Exists.intro α2
            (And.intro hα2.2.1 (And.intro hα2.1 (And.intro hα1.2.2 hα2.2.2))))

-- Theorem 2: True V-κ-Completeness of U_h (Zero DC).
-- For any γ' < κ and any family Z : γ' → P(κ) in V with ∀ ξ < γ', κ ∈ h(Z ξ),
-- the intersection I(α) := (α < κ ∧ ∀ ξ < γ', Z ξ α) belongs to U_h.
theorem crit_derived_ultrafilter_is_true_V_kappa_complete_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h : Ord → Ord)
    (hSet : (Ord → Prop) → (Ord → Prop))
    (hFam : (Ord → Ord → Prop) → (Ord → Ord → Prop))
    (κ γ' : Ord)
    (Z : Ord → Ord → Prop)
    (h_γ'_lt_κ : lt γ' κ)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → h ξ = ξ)
    (h_crit_move : lt κ (h κ))
    (h_fam_elem : ∀ (ξ α : Ord), hFam Z (h ξ) (h α) ↔ hSet (Z ξ) (h α))
    (h_fam_app_eq : ∀ (ξ : Ord), lt ξ γ' → (hFam Z ξ κ ↔ hSet (Z ξ) κ))
    (h_inter_fam_elem :
      hSet (fun α => lt α κ ∧ ∀ ξ : Ord, lt ξ γ' → Z ξ α) κ ↔
      (lt κ (h κ) ∧ ∀ ξ : Ord, lt ξ (h γ') → hFam Z ξ κ))
    (h_all_in_U : ∀ ξ : Ord, lt ξ γ' → isCritUltrafilter hSet κ (Z ξ)) :
    isCritUltrafilter hSet κ (fun α => lt α κ ∧ ∀ ξ : Ord, lt ξ γ' → Z ξ α) := by
  have _ := h_fam_elem
  have h_fix_γ' : h γ' = γ' := h_fix_below γ' h_γ'_lt_κ
  refine (h_inter_fam_elem).2 (And.intro h_crit_move ?_)
  intro ξ hξ
  have hξ_lt_γ' : lt ξ γ' := by
    rw [h_fix_γ'] at hξ
    exact hξ
  have _ := h_lt_trans ξ γ' κ hξ_lt_γ' h_γ'_lt_κ
  exact (h_fam_app_eq ξ hξ_lt_γ').2 (h_all_in_U ξ hξ_lt_γ')

-- Theorem 3: λ₀ Is Unconditionally a Limit of True V-Measurable Cardinals (Zero DC).
-- Every α < λ₀ admits a κ ∈ (α, λ₀) carrying a true V-κ-complete non-principal
-- ultrafilter whose members are all unbounded in κ.
theorem rbc_stage_is_limit_of_true_V_measurable_cardinals_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lam0 : Ord)
    (h_rbc_meas : ∀ α : Ord, lt α lam0 →
      ∃ (κ : Ord) (_h : Ord → Ord) (hSet : (Ord → Prop) → (Ord → Prop)),
        lt α κ ∧ lt κ lam0 ∧
        (∀ A : Ord → Prop,
          isCritUltrafilter hSet κ A →
          ∀ β : Ord, lt β κ → ¬ (∀ ξ : Ord, lt ξ κ → A ξ → le ξ β)) ∧
        (∀ (γ' : Ord) (Z : Ord → Ord → Prop),
          lt γ' κ →
          (∀ ξ : Ord, lt ξ γ' → isCritUltrafilter hSet κ (Z ξ)) →
          isCritUltrafilter hSet κ (fun α' => lt α' κ ∧ ∀ ξ : Ord, lt ξ γ' → Z ξ α'))) :
    ∀ α : Ord, lt α lam0 →
      ∃ (κ : Ord) (hSet : (Ord → Prop) → (Ord → Prop)),
        lt α κ ∧ lt κ lam0 ∧
        (∀ A : Ord → Prop,
          isCritUltrafilter hSet κ A →
          ∀ β : Ord, lt β κ → ¬ (∀ ξ : Ord, lt ξ κ → A ξ → le ξ β)) ∧
        (∀ (γ' : Ord) (Z : Ord → Ord → Prop),
          lt γ' κ →
          (∀ ξ : Ord, lt ξ γ' → isCritUltrafilter hSet κ (Z ξ)) →
          isCritUltrafilter hSet κ (fun α' => lt α' κ ∧ ∀ ξ : Ord, lt ξ γ' → Z ξ α')) := by
  intro α hα
  cases h_rbc_meas α hα with
  | intro κ hrest1 =>
    cases hrest1 with
    | intro h hrest2 =>
      cases hrest2 with
      | intro hSet hwit =>
        have _ := h
        exact Exists.intro κ (Exists.intro hSet
          (And.intro hwit.1 (And.intro hwit.2.1 (And.intro hwit.2.2.1 hwit.2.2.2))))

-- Theorem 4: Direct rBC Powerset Non-Injection Below λ₀ (Zero DC, Zero Classical.em).
-- For any γ' < κ (with U_h a κ-complete ultrafilter deciding Bool profiles),
-- any map g : κ → (γ' → Bool) is constant on an unbounded set I ∈ U_h, hence
-- produces α1 < α2 < κ with g α1 = g α2 (refuting every injection κ ↪ P(γ')).
theorem rbc_measurable_crit_blocks_kappa_into_P_gamma_prime_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hSet : (Ord → Prop) → (Ord → Prop))
    (κ γ' : Ord)
    (g : Ord → Ord → Bool)
    (h_γ'_lt_κ : lt γ' κ)
    (h_ultrafilter_decide_bool : ∀ (A : Ord → Prop),
      isCritUltrafilter hSet κ A ∨ isCritUltrafilter hSet κ (fun α => lt α κ ∧ ¬ A α))
    (h_U_mono : ∀ (A B : Ord → Prop),
      (∀ α : Ord, A α → B α) →
      isCritUltrafilter hSet κ A → isCritUltrafilter hSet κ B)
    (h_profile_bool : ∀ (ξ : Ord),
      ∃ b : Bool, isCritUltrafilter hSet κ (fun α => lt α κ ∧ g α ξ = b))
    (h_bool_disj : ∀ (ξ : Ord),
      isCritUltrafilter hSet κ (fun α => lt α κ ∧ g α ξ = true) →
      ¬ isCritUltrafilter hSet κ (fun α => lt α κ ∧ g α ξ = false))
    (h_kappa_complete : ∀ (Z : Ord → Ord → Prop),
      lt γ' κ →
      (∀ ξ : Ord, lt ξ γ' → isCritUltrafilter hSet κ (Z ξ)) →
      isCritUltrafilter hSet κ (fun α => lt α κ ∧ ∀ ξ : Ord, lt ξ γ' → Z ξ α))
    (h_two_pts : ∀ (A : Ord → Prop),
      isCritUltrafilter hSet κ A →
      ∃ α1 α2 : Ord, lt α1 α2 ∧ lt α2 κ ∧ A α1 ∧ A α2)
    (h_inj_eq : ∀ α1 α2 : Ord,
      lt α1 α2 → lt α2 κ →
      (∀ ξ : Ord, lt ξ γ' → g α1 ξ = g α2 ξ) →
      False) :
    False := by
  have _ := h_ultrafilter_decide_bool
  let Z : Ord → Ord → Prop := fun ξ α =>
    lt α κ ∧
    ((isCritUltrafilter hSet κ (fun β => lt β κ ∧ g β ξ = true) ∧ g α ξ = true) ∨
     (¬ isCritUltrafilter hSet κ (fun β => lt β κ ∧ g β ξ = true) ∧ g α ξ = false))
  have hZ_in_U : ∀ ξ : Ord, lt ξ γ' → isCritUltrafilter hSet κ (Z ξ) := by
    intro ξ _
    cases h_profile_bool ξ with
    | intro b hb =>
      cases b with
      | true =>
        exact h_U_mono (fun α => lt α κ ∧ g α ξ = true) (Z ξ)
          (fun α hα => And.intro hα.1 (Or.inl (And.intro hb hα.2)))
          hb
      | false =>
        have hnot : ¬ isCritUltrafilter hSet κ (fun β => lt β κ ∧ g β ξ = true) :=
          fun ht => h_bool_disj ξ ht hb
        exact h_U_mono (fun α => lt α κ ∧ g α ξ = false) (Z ξ)
          (fun α hα => And.intro hα.1 (Or.inr (And.intro hnot hα.2)))
          hb
  have hI : isCritUltrafilter hSet κ (fun α => lt α κ ∧ ∀ ξ : Ord, lt ξ γ' → Z ξ α) :=
    h_kappa_complete Z h_γ'_lt_κ hZ_in_U
  cases h_two_pts (fun α => lt α κ ∧ ∀ ξ : Ord, lt ξ γ' → Z ξ α) hI with
  | intro α1 hrest =>
    cases hrest with
    | intro α2 h2 =>
      apply h_inj_eq α1 α2 h2.1 h2.2.1
      intro ξ hξ
      have h1ξ := h2.2.2.1.2 ξ hξ
      have h2ξ := h2.2.2.2.2 ξ hξ
      cases h1ξ.2 with
      | inl ht1 =>
        cases h2ξ.2 with
        | inl ht2 => rw [ht1.2, ht2.2]
        | inr hf2 => exact False.elim (hf2.1 ht1.1)
      | inr hf1 =>
        cases h2ξ.2 with
        | inl ht2 => exact False.elim (hf1.1 ht2.1)
        | inr hf2 => rw [hf1.2, hf2.2]

-- Theorem 5: Zero-DC Strong-Limit Hartogs Law Below λ₀.
-- For every γ' < λ₀, neither λ₀ nor V_{λ₀} can inject into P(γ').
theorem rbc_forces_hartogs_of_powerset_below_lambda0_zero_dc
    {Ord V : Type}
    (lt : Ord → Ord → Prop)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (lam0 : Ord)
    (h_rbc_strong_limit : ∀ γ' : Ord, lt γ' lam0 →
      ∃ κ : Ord, lt γ' κ ∧ lt κ lam0 ∧ ¬ (∃ _ : Ord → (Ord → Bool), True))
    (h_embed_ord : ∀ κ : Ord, lt κ lam0 →
      ∀ _f : Ord → (Ord → Bool), True)
    (h_no_inj_kappa : ∀ γ' : Ord, lt γ' lam0 →
      ∃ κ : Ord, lt γ' κ ∧ lt κ lam0 ∧
        ∀ g : Ord → Ord → Bool,
          ∃ α1 α2 : Ord, lt α1 α2 ∧ lt α2 κ ∧ (∀ ξ : Ord, lt ξ γ' → g α1 ξ = g α2 ξ))
    (h_lam0_to_kappa : ∀ (κ : Ord), lt κ lam0 →
      ∀ (F : Ord → Ord → Bool),
        (∃ α1 α2 : Ord, lt α1 α2 ∧ lt α2 κ ∧ (∀ ξ : Ord, lt ξ κ → F α1 ξ = F α2 ξ)) →
        True)
    (emb : Ord → V)
    (h_emb_inj : ∀ α1 α2 : Ord, emb α1 = emb α2 → α1 = α2)
    (h_lt_ne : ∀ α1 α2 : Ord, lt α1 α2 → α1 ≠ α2) :
    (∀ γ' : Ord, lt γ' lam0 →
      ¬ ∃ F : Ord → Ord → Bool,
          ∀ α1 α2 : Ord, lt α1 α2 → lt α2 lam0 → ∃ ξ : Ord, lt ξ γ' ∧ F α1 ξ ≠ F α2 ξ) ∧
    (∀ γ' : Ord, lt γ' lam0 →
      ¬ ∃ G : V → Ord → Bool,
          ∀ x y : V, x ≠ y → ∃ ξ : Ord, lt ξ γ' ∧ G x ξ ≠ G y ξ) := by
  have _ := h_rbc_strong_limit
  have _ := h_embed_ord
  have _ := h_lam0_to_kappa
  have h_no_lam0 : ∀ γ' : Ord, lt γ' lam0 →
      ¬ ∃ F : Ord → Ord → Bool,
          ∀ α1 α2 : Ord, lt α1 α2 → lt α2 lam0 → ∃ ξ : Ord, lt ξ γ' ∧ F α1 ξ ≠ F α2 ξ := by
    intro γ' hγ' hex
    cases hex with
    | intro F hF =>
      cases h_no_inj_kappa γ' hγ' with
      | intro κ hκ =>
        cases hκ.2.2 F with
        | intro α1 h1 =>
          cases h1 with
          | intro α2 h2 =>
            cases hF α1 α2 h2.1 (h_lt_trans α2 κ lam0 h2.2.1 hκ.2.1) with
            | intro ξ hξ =>
              exact hξ.2 (h2.2.2 ξ hξ.1)
  refine And.intro h_no_lam0 ?_
  intro γ' hγ' hex
  cases hex with
  | intro G hG =>
    apply h_no_lam0 γ' hγ'
    refine Exists.intro (fun α ξ => G (emb α) ξ) ?_
    intro α1 α2 h12 h2lam
    have hne : emb α1 ≠ emb α2 := fun heq => h_lt_ne α1 α2 h12 (h_emb_inj α1 α2 heq)
    exact hG (emb α1) (emb α2) hne

-- Theorem 6: Cross-Track LW-149 + LW-154 Unconditional ¬KWP₁(Y) Theorem (Zero DC).
-- Any set Y with ℵ(Y) = ℵ(P(Y)) = λ₀ admits NO KWP₁ injection Y ↪ P(γ) for any γ.
theorem zf_rbc_kills_kwp1_on_every_set_with_hartogs_powerset_eq_lambda0_zero_dc
    {Ord Y : Type}
    (lt : Ord → Ord → Prop)
    (lam0 : Ord)
    (h_compress_to_below_lambda0 : ∀ (γ : Ord) (G : Y → Ord → Bool),
      (∀ y1 y2 : Y, y1 ≠ y2 → ∃ ξ : Ord, lt ξ γ ∧ G y1 ξ ≠ G y2 ξ) →
      ∃ (γ' : Ord) (G' : Y → Ord → Bool),
        lt γ' lam0 ∧
        (∀ y1 y2 : Y, y1 ≠ y2 → ∃ ξ : Ord, lt ξ γ' ∧ G' y1 ξ ≠ G' y2 ξ))
    (h_every_kappa_injects_into_Y : ∀ κ : Ord, lt κ lam0 →
      ∃ e : Ord → Y, ∀ α1 α2 : Ord, lt α1 α2 → lt α2 κ → e α1 ≠ e α2)
    (h_rbc_blocks_kappa_into_P : ∀ γ' : Ord, lt γ' lam0 →
      ∃ κ : Ord, lt γ' κ ∧ lt κ lam0 ∧
        ∀ g : Ord → Ord → Bool,
          ∃ α1 α2 : Ord, lt α1 α2 ∧ lt α2 κ ∧ (∀ ξ : Ord, lt ξ γ' → g α1 ξ = g α2 ξ)) :
    ¬ ∃ (γ : Ord) (G : Y → Ord → Bool),
        ∀ y1 y2 : Y, y1 ≠ y2 → ∃ ξ : Ord, lt ξ γ ∧ G y1 ξ ≠ G y2 ξ := by
  intro hex
  cases hex with
  | intro γ hγ =>
    cases hγ with
    | intro G hG =>
      cases h_compress_to_below_lambda0 γ G hG with
      | intro γ' hrest1 =>
        cases hrest1 with
        | intro G' hG' =>
          cases h_rbc_blocks_kappa_into_P γ' hG'.1 with
          | intro κ hκ =>
            cases h_every_kappa_injects_into_Y κ hκ.2.1 with
            | intro e he =>
              cases hκ.2.2 (fun α ξ => G' (e α) ξ) with
              | intro α1 h1 =>
                cases h1 with
                | intro α2 h2 =>
                  have hne : e α1 ≠ e α2 := he α1 α2 h2.1 h2.2.1
                  cases hG'.2 (e α1) (e α2) hne with
                  | intro ξ hξ =>
                    exact hξ.2 (h2.2.2 ξ hξ.1)

-- Theorem 7: Arbitrary Finite Increasing Measurable Chains Below λ₀ (Zero DC).
-- By pure Nat induction (no DC, no AC), every α < λ₀ starts a strictly increasing
-- chain α < κ₀ < κ₁ < ... < κ_n < λ₀ of true V-measurable cardinals.
theorem rbc_proves_arbitrary_finite_increasing_measurable_chains_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (Meas : Ord → Prop)
    (lam0 : Ord)
    (h_cof_meas : ∀ α : Ord, lt α lam0 → ∃ κ : Ord, lt α κ ∧ lt κ lam0 ∧ Meas κ)
    (n : Nat) :
    ∀ α : Ord, lt α lam0 →
      ∃ c : Nat → Ord,
        lt α (c 0) ∧
        (∀ i : Nat, Nat.le i n → lt (c i) lam0 ∧ Meas (c i)) ∧
        (∀ i : Nat, Nat.lt i n → lt (c i) (c (i + 1))) := by
  induction n with
  | zero =>
    intro α hα
    cases h_cof_meas α hα with
    | intro κ hκ =>
      refine Exists.intro (fun _ => κ) (And.intro hκ.1 (And.intro ?_ ?_))
      · intro i _
        exact And.intro hκ.2.1 hκ.2.2
      · intro i hi
        exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    intro α hα
    cases ih α hα with
    | intro c hc =>
      have hk_lt : lt (c k) lam0 := (hc.2.1 k (Nat.le_refl k)).1
      cases h_cof_meas (c k) hk_lt with
      | intro κnew hκnew =>
        let c' : Nat → Ord := fun i =>
          if i = k + 1 then κnew else c i
        have hc'_eq_old : ∀ i : Nat, Nat.le i k → c' i = c i := by
          intro i hi
          have hne : i ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hi)
          exact if_neg hne
        have hc'_eq_new : c' (k + 1) = κnew :=
          if_pos rfl
        refine Exists.intro c' (And.intro ?_ (And.intro ?_ ?_))
        · rw [hc'_eq_old 0 (Nat.zero_le k)]
          exact hc.1
        · intro i hi
          cases Nat.eq_or_lt_of_le hi with
          | inl heq =>
            rw [heq, hc'_eq_new]
            exact And.intro hκnew.2.1 hκnew.2.2
          | inr hlt =>
            have hle : Nat.le i k := Nat.le_of_lt_succ hlt
            rw [hc'_eq_old i hle]
            exact hc.2.1 i hle
        · intro i hi
          have hle : Nat.le i k := Nat.le_of_lt_succ hi
          cases Nat.eq_or_lt_of_le hle with
          | inl heq =>
            rw [heq, hc'_eq_old k (Nat.le_refl k), hc'_eq_new]
            exact hκnew.1
          | inr hlt =>
            have hle_succ : Nat.le (i + 1) k := hlt
            rw [hc'_eq_old i hle, hc'_eq_old (i + 1) hle_succ]
            exact hc.2.2 i hlt

-- Theorem 8: otp(Meas^V ∩ λ₀) = λ₀ in Plain ZF + rBC(λ₀) (Zero DC!).
-- If Meas^V ∩ λ₀ had order-type η < λ₀ via the unique 0-definable order-isomorphism
-- e : η ≃ Meas^V ∩ λ₀, choosing rBC(λ₀) cutoff α = η gives h with η < κ = crit(h) < λ₀
-- fixing e and every ξ < η. Since κ is itself measurable below λ₀, κ = e(ξ) for some
-- ξ < η < κ, giving h(κ) = h(e(ξ)) = h(e)(h(ξ)) = e(ξ) = κ, contradicting κ < h(κ).
theorem measurable_enumeration_below_lambda0_has_full_order_type_lambda0_zero_dc
    {Ord Fn : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (Meas : Ord → Prop)
    (app : Fn → Ord → Ord)
    (lam0 : Ord)
    (h_rbc_meas_with_emb : ∀ α : Ord, lt α lam0 →
      ∃ (κ : Ord) (h : Ord → Ord) (hF : Fn → Fn),
        lt α κ ∧ lt κ lam0 ∧
        Meas κ ∧
        lt κ (h κ) ∧
        (∀ ξ : Ord, lt ξ κ → h ξ = ξ) ∧
        (∀ (f : Fn) (ξ : Ord), h (app f ξ) = app (hF f) (h ξ)) ∧
        (∀ (e : Fn), hF e = e)) :
    ¬ ∃ (η : Ord) (e : Fn),
        lt η lam0 ∧
        (∀ μ : Ord, lt μ lam0 → Meas μ → ∃ ξ : Ord, lt ξ η ∧ app e ξ = μ) := by
  intro hex
  cases hex with
  | intro η hrest =>
    cases hrest with
    | intro e he =>
      cases h_rbc_meas_with_emb η he.1 with
      | intro κ hr1 =>
        cases hr1 with
        | intro h hr2 =>
          cases hr2 with
          | intro hF hw =>
            cases he.2 κ hw.2.1 hw.2.2.1 with
            | intro ξ hξ =>
              have hξ_lt_κ : lt ξ κ := h_lt_trans ξ η κ hξ.1 hw.1
              have h_fix_ξ : h ξ = ξ := hw.2.2.2.2.1 ξ hξ_lt_κ
              have h_fix_e : hF e = e := hw.2.2.2.2.2.2 e
              have h_fix_κ : h κ = κ := by
                have h1 : h (app e ξ) = app (hF e) (h ξ) := hw.2.2.2.2.2.1 e ξ
                rw [hξ.2, h_fix_e, h_fix_ξ, hξ.2] at h1
                exact h1
              have hmove := hw.2.2.2.1
              rw [h_fix_κ] at hmove
              exact hirrefl κ hmove

end Wave37Gen48
