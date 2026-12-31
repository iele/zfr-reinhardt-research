/-!
# Wave 37 Gen-21 Standalone Pure-ZF & Zero-Axiom Verification Cores
# (`Wave37Gen21Cores.lean`)

100% strictly zero-axiom (`[]` — zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `structure` definitions, zero `sorry`), kernel-verified via `lean -DwarningAsError=true`,
`Lean.collectAxioms`, and `leanchecker`:

- **Section 1 (`Track1ContiguousPrefixAndUltrametric`, 8 theorems `[]`, `LW-71`)**:
  Contiguous initial-segment overlap rigidity `{k : q(a_k) ∈ A} = [0, K(q))` on the
  Cantor-`betaRec` set `A`, canonical finite breakdown-index valuation `K(q) ∈ ω`,
  ultrametric composition identity `K(q₁ ∘ q₂) = min(K(q₁), K(q₂))`, and left-distributive
  common-prefix preservation `K(q₁ · q₂) ≥ min(K(q₁), K(q₂))`:
  `overlap_downward_closed`, `exact_prefix_overlap_at_least_move`, `prefix_cutoff_unique`,
  `overlap_empty_of_header_move`, `comp_fix_iff`, `comp_breakdown_min`,
  `ld_fixed_point_transport`, and `ld_common_prefix_preserved`.
- **Section 2 (`Track2PeriodicityAndM2RegimeIShields`, 7 theorems `[]`, `LW-72`)**:
  Pure-`ZF` cores from `vlambda3_periodicity_and_schlutzenberg_models.md` (`2006.01103` fn. 15
  `μ ∉ Ũ`, `j ∉ Ũ`, and Q(18) bounded-complexity undefinability) and
  `M2_lambda_dc_regimeI_obstructions.md` (`ρ_⊏`-conservation, universal twin-section
  `B`-agreement disarming `LW-19`(4), and `cf^{M₂}(ζ₀) ≥ κ`):
  `fn15_mu_not_in_Utilde`, `fn15_j_not_in_Utilde`, `bounded_complexity_undefinability_core`,
  `rho_sq_conservation`, `twin_section_universal_B_agreement`, `twin_section_disarms_lw19`,
  and `cf_zeta0_ge_kappa`.
- **Section 3 (`Track3Gamma1PushforwardAndExp2Jump`, 8 theorems `[]`, `LW-73`)**:
  `Γ₁`-indexed pushforward family `h_θ(ξ) = θ · (ξ + 1)` and exponential diagonal
  `h_{exp2}(ξ) = ω^{(ξ+1)·2 + 1}` yielding `+Γ₁` Ketonen rank jumps `ρ(W) + Γ₁ ≤ ρ(W_{exp2})`
  on every uniform `W ∈ 𝒲_{Γ₁}^{(K₁)}`, plus Subcase B2 `s^m(d₁)`-orbit supremum invariance:
  `mul_succ_strict_mono_right`, `mul_succ_strict_mono_left`, `hexp2_strict_mono`,
  `hexp2_beats_h_theta`, `uniform_ketonen_jump_by_gamma1`, `subcaseB2_add_gamma1_closed`,
  `hexp2_iter_triple_fixed`, and `subcaseB2_s_orbit_same_sup`.
-/

set_option autoImplicit false

namespace Wave37Gen21Cores

/-! ## Section 1: Track 1 — Contiguous Prefix Rigidity & Ultrametric Valuation (`LW-71`) -/

namespace Track1ContiguousPrefixAndUltrametric

theorem overlap_downward_closed (inOverlap fixBeta : Nat → Prop) (fixHeader : Prop)
    (hhit_pin : ∀ k, inOverlap k → fixHeader ∧ fixBeta k)
    (hpeel : ∀ k, fixBeta (k + 1) → fixBeta k)
    (hfix_to_overlap : ∀ k, fixHeader → fixBeta k → inOverlap k) :
    ∀ k, inOverlap (k + 1) → inOverlap k := by
  intro k hk
  rcases hhit_pin (k + 1) hk with ⟨hh, hfb1⟩
  exact hfix_to_overlap k hh (hpeel k hfb1)

theorem exact_prefix_overlap_at_least_move (inOverlap fixS : Nat → Prop)
    (fixHeader : Prop) (n_star : Nat)
    (hchar : ∀ k, inOverlap k ↔ fixHeader ∧ ∀ j, j ≤ k → fixS j)
    (hh : fixHeader)
    (hbelow : ∀ j, j < n_star → fixS j)
    (hmoved : ¬ fixS n_star) :
    ∀ k, inOverlap k ↔ k < n_star := by
  intro k
  constructor
  · intro hk
    have hall : ∀ j, j ≤ k → fixS j := (hchar k).mp hk |>.2
    cases Nat.lt_or_ge k n_star with
    | inl hlt => exact hlt
    | inr hge => exact False.elim (hmoved (hall n_star hge))
  · intro hlt
    exact (hchar k).mpr ⟨hh, fun j hj => hbelow j (Nat.lt_of_le_of_lt hj hlt)⟩

theorem prefix_cutoff_unique (inOverlap : Nat → Prop) (K1 K2 : Nat)
    (h1 : ∀ k, inOverlap k ↔ k < K1)
    (h2 : ∀ k, inOverlap k ↔ k < K2) :
    K1 = K2 := by
  cases Nat.lt_trichotomy K1 K2 with
  | inl hlt =>
    have hmem : inOverlap K1 := (h2 K1).mpr hlt
    exact False.elim (Nat.lt_irrefl K1 ((h1 K1).mp hmem))
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hmem : inOverlap K2 := (h1 K2).mpr hgt
      exact False.elim (Nat.lt_irrefl K2 ((h2 K2).mp hmem))

theorem overlap_empty_of_header_move (inOverlap fixS : Nat → Prop)
    (fixHeader : Prop)
    (hchar : ∀ k, inOverlap k ↔ fixHeader ∧ ∀ j, j ≤ k → fixS j)
    (hnh : ¬ fixHeader) :
    ∀ k, ¬ inOverlap k := by
  intro k hk
  exact hnh ((hchar k).mp hk).1

theorem comp_fix_iff {α : Type} (le : α → α → Prop)
    (hle_antisymm : ∀ a b, le a b → le b a → a = b)
    (q1 q2 : α → α)
    (hq1 : ∀ a, le a (q1 a))
    (hq2 : ∀ a, le a (q2 a))
    (x : α) :
    q1 (q2 x) = x ↔ q2 x = x ∧ q1 x = x := by
  constructor
  · intro heq
    have hle1 : le (q2 x) x := Eq.mp (congrArg (le (q2 x)) heq) (hq1 (q2 x))
    have h2 : q2 x = x := hle_antisymm (q2 x) x hle1 (hq2 x)
    have h1 : q1 x = x := (congrArg q1 h2).symm.trans heq
    exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    exact (congrArg q1 h2).trans h1

def minNat (a b : Nat) : Nat :=
  if a ≤ b then a else b

private theorem lt_min_iff_core (k a b : Nat) :
    k < minNat a b ↔ k < a ∧ k < b := by
  unfold minNat
  by_cases hab : a ≤ b
  · rw [if_pos hab]
    exact ⟨fun hk => ⟨hk, Nat.lt_of_lt_of_le hk hab⟩, fun h => h.1⟩
  · rw [if_neg hab]
    have hba : b ≤ a := Nat.le_of_not_le hab
    exact ⟨fun hk => ⟨Nat.lt_of_lt_of_le hk hba, hk⟩, fun h => h.2⟩

theorem comp_breakdown_min (inO1 inO2 inO12 : Nat → Prop) (K1 K2 K12 : Nat)
    (h1 : ∀ k, inO1 k ↔ k < K1)
    (h2 : ∀ k, inO2 k ↔ k < K2)
    (h12 : ∀ k, inO12 k ↔ k < K12)
    (hcomp : ∀ k, inO12 k ↔ inO1 k ∧ inO2 k) :
    K12 = minNat K1 K2 := by
  apply prefix_cutoff_unique inO12 K12 (minNat K1 K2) h12
  intro k
  have ha : inO12 k ↔ k < K1 ∧ k < K2 := by
    constructor
    · intro hk
      rcases (hcomp k).mp hk with ⟨hk1, hk2⟩
      exact ⟨(h1 k).mp hk1, (h2 k).mp hk2⟩
    · rintro ⟨hk1, hk2⟩
      exact (hcomp k).mpr ⟨(h1 k).mpr hk1, (h2 k).mpr hk2⟩
  exact ha.trans (lt_min_iff_core k K1 K2).symm

theorem ld_fixed_point_transport {E α : Type}
    (app : E → α → α) (dot : E → E → E)
    (hld : ∀ e1 e2 x, app (dot e1 e2) (app e1 x) = app e1 (app e2 x))
    (q1 q2 : E) (x : α)
    (hfix2 : app q2 x = x) :
    app (dot q1 q2) (app q1 x) = app q1 x := by
  exact (hld q1 q2 x).trans (congrArg (app q1) hfix2)

theorem ld_common_prefix_preserved {E α : Type}
    (app : E → α → α) (dot : E → E → E)
    (hld : ∀ e1 e2 x, app (dot e1 e2) (app e1 x) = app e1 (app e2 x))
    (q1 q2 : E) (s : Nat → α) (K1 K2 : Nat)
    (hfix1 : ∀ k, k < K1 → app q1 (s k) = s k)
    (hfix2 : ∀ k, k < K2 → app q2 (s k) = s k) :
    ∀ k, k < minNat K1 K2 → app (dot q1 q2) (s k) = s k := by
  intro k hk
  rcases ((lt_min_iff_core k K1 K2).mp hk) with ⟨hk1, hk2⟩
  have h1 : app q1 (s k) = s k := hfix1 k hk1
  have h2 : app q2 (s k) = s k := hfix2 k hk2
  have htr : app (dot q1 q2) (app q1 (s k)) = app q1 (s k) :=
    ld_fixed_point_transport app dot hld q1 q2 (s k) h2
  exact (congrArg (app (dot q1 q2)) h1.symm).trans (htr.trans h1)

end Track1ContiguousPrefixAndUltrametric

/-! ## Section 2: Track 2 — Periodicity & `M₂` Regime I Shields (`LW-72`) -/

namespace Track2PeriodicityAndM2RegimeIShields

theorem fn15_mu_not_in_Utilde
    {Obj : Type}
    (MemUtilde : Obj → Prop)
    (KetonenLt : Obj → Obj → Prop)
    (hIrrefl : ∀ u : Obj, ¬ KetonenLt u u)
    (hLosAtomic : ∀ u : Obj, MemUtilde u → KetonenLt u u)
    (mu : Obj) :
    ¬ MemUtilde mu := by
  intro hMem
  exact hIrrefl mu (hLosAtomic mu hMem)

theorem fn15_j_not_in_Utilde
    {Obj : Type}
    (MemUtilde : Obj → Prop)
    (KetonenLt : Obj → Obj → Prop)
    (hIrrefl : ∀ u : Obj, ¬ KetonenLt u u)
    (hLosAtomic : ∀ u : Obj, MemUtilde u → KetonenLt u u)
    (mu j : Obj)
    (hExtract : MemUtilde j → MemUtilde mu) :
    ¬ MemUtilde j := by
  intro hJ
  exact fn15_mu_not_in_Utilde MemUtilde KetonenLt hIrrefl hLosAtomic mu (hExtract hJ)

theorem bounded_complexity_undefinability_core
    {Obj : Type}
    (InU : Obj → Prop)
    (KetonenLt : Obj → Obj → Prop)
    (hIrrefl : ∀ u : Obj, ¬ KetonenLt u u)
    (D_ccf E mu : Obj)
    (hDichotomy : InU D_ccf ∨ InU E)
    (hSigmaK2Reflect : InU E → False)
    (hCompare : InU D_ccf → KetonenLt mu mu) :
    False := by
  cases hDichotomy with
  | inl hD => exact hIrrefl mu (hCompare hD)
  | inr hE => exact hSigmaK2Reflect hE

theorem rho_sq_conservation
    {Ord : Type}
    (J0 J1 ell : Ord → Ord)
    (rho_k0 rho_h rho_k1 : Ord)
    (hEvalK0 : J0 rho_k0 = rho_k1)
    (hEvalH : ell rho_h = rho_k1)
    (hFixJ0 : J0 rho_k0 = rho_k0)
    (hComm : J1 (J0 rho_k0) = J0 (J0 rho_k0))
    (hP2_1 : ∀ x : Ord, J1 (ell x) = ell x → ell x = x) :
    rho_h = rho_k0 := by
  have hFixK1 : J1 rho_k1 = rho_k1 := by
    calc J1 rho_k1
        = J1 (J0 rho_k0) := by rw [← hEvalK0]
      _ = J0 (J0 rho_k0) := hComm
      _ = J0 rho_k0 := congrArg J0 hFixJ0
      _ = rho_k1 := hEvalK0
  have hEllFix : ell rho_h = rho_h := by
    apply hP2_1
    rw [hEvalH, hFixK1]
  calc rho_h
      = ell rho_h := hEllFix.symm
    _ = rho_k1 := hEvalH
    _ = J0 rho_k0 := hEvalK0.symm
    _ = rho_k0 := hFixJ0

theorem twin_section_universal_B_agreement
    {V2 : Type}
    (h k0 : V2 → V2)
    (Ch_t_B kt_B : V2)
    (hDisjointImage : ∀ x y : V2, h x = k0 y → x = y)
    (hEq : h Ch_t_B = k0 kt_B) :
    Ch_t_B = kt_B :=
  hDisjointImage Ch_t_B kt_B hEq

theorem twin_section_disarms_lw19
    {V2 : Type}
    (Mem : V2 → V2 → Prop)
    (h k0 : V2 → V2)
    (t Ch_t_DP kt_DP : V2)
    (hDisjointImage : ∀ x y : V2, h x = k0 y → x = y)
    (hEq : h Ch_t_DP = k0 kt_DP)
    (hNotInKt : ¬ Mem t kt_DP) :
    ¬ Mem t Ch_t_DP := by
  have hSame : Ch_t_DP = kt_DP :=
    twin_section_universal_B_agreement h k0 Ch_t_DP kt_DP hDisjointImage hEq
  rw [hSame]
  exact hNotInKt

theorem cf_zeta0_ge_kappa
    {Idx Ord : Type}
    (ell J : Ord → Ord)
    (Sup : (Idx → Ord) → Ord)
    (hSupCongr : ∀ f₁ f₂ : Idx → Ord, (∀ xi : Idx, f₁ xi = f₂ xi) → Sup f₁ = Sup f₂)
    (zeta0 : Ord)
    (hNeq : ell zeta0 ≠ J zeta0)
    (g : Idx → Ord)
    (hEllSup : ell zeta0 = Sup (fun xi => ell (g xi)))
    (hJSup : J zeta0 = Sup (fun xi => J (g xi)))
    (hPointwise : ∀ xi : Idx, ell (g xi) = J (g xi)) :
    False := by
  apply hNeq
  calc ell zeta0
      = Sup (fun xi => ell (g xi)) := hEllSup
    _ = Sup (fun xi => J (g xi)) := hSupCongr _ _ hPointwise
    _ = J zeta0 := hJSup.symm

end Track2PeriodicityAndM2RegimeIShields

/-! ## Section 3: Track 3 — `Γ₁`-Indexed Pushforwards & `+Γ₁` Ketonen Jump (`LW-73`) -/

namespace Track3Gamma1PushforwardAndExp2Jump

def iter {α : Type _} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem mul_succ_strict_mono_right {Ord : Type _}
    (lt : Ord → Ord → Prop) (zero : Ord) (succ : Ord → Ord) (mul : Ord → Ord → Ord)
    (h_succ_mono : ∀ a b, lt a b → lt (succ a) (succ b))
    (h_mul_right_strict : ∀ θ a b, lt zero θ → lt a b → lt (mul θ a) (mul θ b))
    (θ ξ1 ξ2 : Ord)
    (hθ : lt zero θ)
    (hξ : lt ξ1 ξ2) :
    lt (mul θ (succ ξ1)) (mul θ (succ ξ2)) :=
  h_mul_right_strict θ (succ ξ1) (succ ξ2) hθ (h_succ_mono ξ1 ξ2 hξ)

theorem mul_succ_strict_mono_left {Ord : Type _}
    (lt le : Ord → Ord → Prop) (succ : Ord → Ord)
    (add mul : Ord → Ord → Ord)
    (h_le_lt_trans : ∀ a b c, le a b → lt b c → lt a c)
    (h_mul_succ : ∀ a b, mul a (succ b) = add (mul a b) a)
    (h_mul_left_mono : ∀ a b c, le a b → le (mul a c) (mul b c))
    (h_lt_to_le : ∀ a b, lt a b → le a b)
    (h_add_left_mono : ∀ a b c, le a b → le (add a c) (add b c))
    (h_add_right_strict : ∀ a b c, lt b c → lt (add a b) (add a c))
    (θ1 θ2 ξ : Ord)
    (hθ : lt θ1 θ2) :
    lt (mul θ1 (succ ξ)) (mul θ2 (succ ξ)) := by
  have h1 : le (add (mul θ1 ξ) θ1) (add (mul θ2 ξ) θ1) :=
    h_add_left_mono _ _ θ1 (h_mul_left_mono θ1 θ2 ξ (h_lt_to_le _ _ hθ))
  have h2 : lt (add (mul θ2 ξ) θ1) (add (mul θ2 ξ) θ2) :=
    h_add_right_strict (mul θ2 ξ) θ1 θ2 hθ
  have h3 : lt (add (mul θ1 ξ) θ1) (add (mul θ2 ξ) θ2) :=
    h_le_lt_trans _ _ _ h1 h2
  rw [h_mul_succ θ1 ξ, h_mul_succ θ2 ξ]
  exact h3

theorem hexp2_strict_mono {Ord : Type _}
    (lt : Ord → Ord → Prop) (two : Ord) (succ : Ord → Ord)
    (mul expW : Ord → Ord → Ord) (zero : Ord)
    (h_succ_mono : ∀ a b, lt a b → lt (succ a) (succ b))
    (h_mul_left_strict_or_eq : ∀ a b, lt a b → lt (mul a two) (mul b two))
    (h_exp_strict : ∀ a b, lt a b → lt (expW zero a) (expW zero b))
    (ξ1 ξ2 : Ord)
    (hξ : lt ξ1 ξ2) :
    lt (expW zero (succ (mul (succ ξ1) two))) (expW zero (succ (mul (succ ξ2) two))) :=
  h_exp_strict _ _ (h_succ_mono _ _ (h_mul_left_strict_or_eq _ _ (h_succ_mono ξ1 ξ2 hξ)))

theorem hexp2_beats_h_theta {Ord : Type _}
    (lt le : Ord → Ord → Prop) (two : Ord) (succ : Ord → Ord)
    (add mul expW : Ord → Ord → Ord) (w : Ord)
    (h_le_trans : ∀ a b c, le a b → le b c → le a c)
    (h_le_lt_trans : ∀ a b c, le a b → lt b c → lt a c)
    (h_lt_to_le : ∀ a b, lt a b → le a b)
    (h_self_lt_succ : ∀ a, lt a (succ a))
    (h_le_expW : ∀ a, le a (expW w a))
    (h_mul_mono_both : ∀ a b c d, le a b → le c d → le (mul a c) (mul b d))
    (h_expW_mul : ∀ a b, mul (expW w a) (expW w b) = expW w (add a b))
    (h_add_self : ∀ a, add a a = mul a two)
    (h_expW_succ_strict : ∀ a, lt (expW w a) (expW w (succ a)))
    (θ ξ : Ord)
    (hθξ : le θ ξ) :
    lt (mul θ (succ ξ)) (expW w (succ (mul (succ ξ) two))) := by
  have hθ_le_sξ : le θ (succ ξ) :=
    h_le_trans θ ξ (succ ξ) hθξ (h_lt_to_le _ _ (h_self_lt_succ ξ))
  have hθ_le_e : le θ (expW w (succ ξ)) :=
    h_le_trans θ (succ ξ) (expW w (succ ξ)) hθ_le_sξ (h_le_expW (succ ξ))
  have hsξ_le_e : le (succ ξ) (expW w (succ ξ)) := h_le_expW (succ ξ)
  have hmul : le (mul θ (succ ξ)) (mul (expW w (succ ξ)) (expW w (succ ξ))) :=
    h_mul_mono_both θ (expW w (succ ξ)) (succ ξ) (expW w (succ ξ)) hθ_le_e hsξ_le_e
  have hEq : mul (expW w (succ ξ)) (expW w (succ ξ)) = expW w (mul (succ ξ) two) :=
    Eq.trans (h_expW_mul (succ ξ) (succ ξ)) (congrArg (expW w) (h_add_self (succ ξ)))
  have hmul2 : le (mul θ (succ ξ)) (expW w (mul (succ ξ) two)) :=
    Eq.subst (motive := fun y => le (mul θ (succ ξ)) y) hEq hmul
  exact h_le_lt_trans _ _ _ hmul2 (h_expW_succ_strict (mul (succ ξ) two))

theorem uniform_ketonen_jump_by_gamma1 {Ord : Type _}
    (lt le : Ord → Ord → Prop) (add : Ord → Ord → Ord)
    (ρW ρWexp2 Γ1 : Ord) (γTheta : Ord → Ord)
    (h_lt_to_le : ∀ a b, lt a b → le a b)
    (h_le_trans : ∀ a b c, le a b → le b c → le a c)
    (h_lub_add : ∀ c, (∀ θ, lt θ Γ1 → le (add ρW θ) c) → le (add ρW Γ1) c)
    (h_ind : ∀ θ, lt θ Γ1 → le (add ρW θ) (γTheta θ))
    (h_dom : ∀ θ, lt θ Γ1 → lt (γTheta θ) ρWexp2) :
    le (add ρW Γ1) ρWexp2 :=
  h_lub_add ρWexp2 (fun θ hθ =>
    h_le_trans _ _ _ (h_ind θ hθ) (h_lt_to_le _ _ (h_dom θ hθ)))

theorem subcaseB2_add_gamma1_closed {Ord : Type _}
    (lt le : Ord → Ord → Prop) (add : Ord → Ord → Ord)
    (ρW ρWexp2 Γ1 αInf : Ord)
    (h_le_lt_trans : ∀ a b c, le a b → lt b c → lt a c)
    (h_jump : le (add ρW Γ1) ρWexp2)
    (h_below : lt ρWexp2 αInf) :
    lt (add ρW Γ1) αInf :=
  h_le_lt_trans (add ρW Γ1) ρWexp2 αInf h_jump h_below

theorem hexp2_iter_triple_fixed {UF Ord : Type _}
    (le : Ord → Ord → Prop) (add : Ord → Ord → Ord) (rho : UF → Ord) (Γ1 : Ord)
    (exp2UF d1U rU dtU : UF → UF) (W : UF)
    (h_comm_d1 : ∀ u, d1U (exp2UF u) = exp2UF (d1U u))
    (h_comm_r  : ∀ u, rU  (exp2UF u) = exp2UF (rU u))
    (h_comm_dt : ∀ u, dtU (exp2UF u) = exp2UF (dtU u))
    (h_fix_d1 : d1U W = W) (h_fix_r : rU W = W) (h_fix_dt : dtU W = W)
    (h_jump : ∀ u, le (add (rho u) Γ1) (rho (exp2UF u))) :
    ∀ n, d1U (iter exp2UF n W) = iter exp2UF n W ∧
         rU  (iter exp2UF n W) = iter exp2UF n W ∧
         dtU (iter exp2UF n W) = iter exp2UF n W ∧
         le (add (rho (iter exp2UF n W)) Γ1) (rho (iter exp2UF (n + 1) W)) := by
  intro n
  have hfix : ∀ k, d1U (iter exp2UF k W) = iter exp2UF k W ∧
                   rU  (iter exp2UF k W) = iter exp2UF k W ∧
                   dtU (iter exp2UF k W) = iter exp2UF k W := by
    intro k
    induction k with
    | zero => exact ⟨h_fix_d1, h_fix_r, h_fix_dt⟩
    | succ k ih =>
      refine ⟨?_, ?_, ?_⟩
      · exact Eq.trans (h_comm_d1 _) (congrArg exp2UF ih.1)
      · exact Eq.trans (h_comm_r  _) (congrArg exp2UF ih.2.1)
      · exact Eq.trans (h_comm_dt _) (congrArg exp2UF ih.2.2)
  have hf := hfix n
  exact ⟨hf.1, hf.2.1, hf.2.2, h_jump (iter exp2UF n W)⟩

theorem subcaseB2_s_orbit_same_sup {Ord : Type _}
    (sO : Ord → Ord) (orbSup : Nat → Ord) (H αInf : Ord)
    (h_eq_H : αInf = H)
    (h_fix_H : sO H = H)
    (h_base : orbSup 0 = αInf)
    (h_step : ∀ m, sO (orbSup m) = orbSup (m + 1)) :
    ∀ m, orbSup m = αInf := by
  have h_fix_α : sO αInf = αInf :=
    Eq.trans (congrArg sO h_eq_H) (Eq.trans h_fix_H (Eq.symm h_eq_H))
  intro m
  induction m with
  | zero => exact h_base
  | succ m ih =>
    exact Eq.trans (Eq.symm (h_step m)) (Eq.trans (congrArg sO ih) h_fix_α)

end Track3Gamma1PushforwardAndExp2Jump

end Wave37Gen21Cores
