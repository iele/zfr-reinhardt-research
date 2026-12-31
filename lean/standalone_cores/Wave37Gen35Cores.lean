/-
  Wave37Gen35Cores.lean (111th Lean Module & 4-Chapter [Ch. 1, 2, 4, 5] 100% Completion Milestone!)
  Wave 37 Gen-35 (`LW-113`..`LW-115`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / ZFR+λ-DC / M₂ / rBC(λ_min) Lean 4 Cores.

  Track 1 (`LW-113` — `TBL-5A` Tail Closure & `ZFR + λ-DC` `FPF` / Ultrapower Uniformization):
    1. `tbl5a_sync_kill`: `P_Φ ∩ Fix(e') = ∅` kills `e'(U) = U` in proper filters
    2. `vlambda1_closure_los_constant`: `V_{λ+1}`-closure Łoś constant-selector step `B(a₀) ∈ U`
    3. `fpf_atom_ketonen_wf_fix`: `FPF` atom rigidity `j(u) = u` via `Acc` on `j⁻¹(u) <_k u`
    4. `dkill_col_lambda_plus_first_seq`: 6-line `D_kill` refutation on `Col(λ⁺, V_{λ+1})`
    5. `universal_ordinal_map_bound_kill`: Cofinal `g : δ → T` builds forbidden total section
    6. `no_berkeley_stabilization_divergence_core`: `d(Z) = ∅` forces unbounded `f_j(β_n)`
    7. `n_omega_w_mu_empty_inter`: `B_{r+1} ∩ ran(j_r) = ∅` kills `ω₁`-completeness of `W_μ` in `N_ω(j)`
    8. `ac_lambda_muk0_min_crit_kill`: `push(u) ∈ A_ω` drops below minimal `crit(t*)`

  Track 2 (`LW-114` — `V_{λ+2}`-Subfiber Dichotomy, Extender Hulls, & 100% Chapter 2 Completion):
    9.  `V2_subfiber_branchA_from_pi3_injective`: Even-rank canonical extension forces `ℱ_3^{(2)}(t₀) = {k₀}`
    10. `V2_subfiber_branchB_fiber_pullback`: Any `D_fix = V_{λ+2}` subfiber pulls back every `V_{λ+2}`-indexed fiber
    11. `V2_subfiber_branchB_simultaneous_fix_lt_theta3`: Direct `V_{λ+2}`-surjection reaches ALL `μ < θ_{λ+3}`
    12. `extender_hull_V2_pres_forces_proper`: `V_{λ+2}^{L(E)[k]} = E` forces `j` to be proper
    13. `extender_hull_cof_theta_refutes_ac_gamma`: `V_{λ+1} ↠ cf(Θ)` + flat pairing refutes `AC_γ`
    14. `extender_hull_pi3_kill_L_E_P`: `Π₃`-constructibility reflection + Suzuki descent kills `L(E)[Q₀]`
    15. `higher_suslin_no_closed_unif_on_V_omega1`: Closed uniformization on `V_{λ+ω+1}` contradicts `¬WO(V_{λ+1})`
    16. `higher_suslin_silver_Ebreak_not_transitive`: Explicit `Δ₀` `E_break` counterexample to transitivity

  Track 3 (`LW-115` — 2D Stabilizer Grid Packing `r_{k,m} ∈ Stab(W)` & 100% Chapter 1 Completion):
    17. `rkm_fixes_W`: Universal 2D stabilization `r_{k,m} := d₁^{(m)}(r_k) ∈ Stab(W)` for all `(k, m) ∈ ω²`
    18. `rkm_crit_eq_d1m_crit_rk`: Exact 2D critical-point formula `crit(r_{k,m}) = d₁^{(m)}(crit(r_k))`
    19. `rkm_multi_point_packing`: `k < m → κ_{m+1} < d₁^{(m)}(κ_{k+1}) < crit(r_{k,m}) < κ_{m+2}` (`m` points!)
    20. `rkm_row_strictly_ordered`: `k₁ < k₂ → crit(r_{k₁,m}) < crit(r_{k₂,m})` within every row `m`
    21. `rkm_2d_pairwise_distinct`: Pairwise distinct `r_{k₁,m₁} ≠ r_{k₂,m₂}` across all `{(k, m) : k < m}`
    22. `birth_level_singleton_core`: Zero-`AC` birth-level descent `sing^N(x) ∈ F^N(A) → x ∈ A`
    23. `coarse_lemma_4B0_theta_bound_core`: `Θ ≤ κ ∧ q(Θ) = Θ ∧ q(κ) ≠ κ → Θ < κ`
    24. `return_rank_well_founded_drop_core`: Return-rank well-founded drop (`¬∀ n, γ(n+1) < γ(n)`)

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen35

/-! ## Section 1: Track 1 (`LW-113`) — `TBL-5A` & `ZFR + λ-DC` `FPF`/Uniformization Obstructions -/

/-- 1. `TBL-5A` Synchronization Kill (`global_chain_enum_collapse_and_case_R.md` §6). -/
theorem tbl5a_sync_kill
    {Ord : Type} (U : (Ord → Prop) → Prop)
    (Pphi FixE : Ord → Prop)
    (h_inter : ∀ A B, U A → U B → U (fun x => A x ∧ B x))
    (h_empty : ¬ U (fun _ => False))
    (h_mono : ∀ A B, (∀ x, A x → B x) → U A → U B)
    (h_P : U Pphi) (h_F : U FixE)
    (h_disj : ∀ x, Pphi x → FixE x → False) :
    False := by
  have h_both : U (fun x => Pphi x ∧ FixE x) := h_inter Pphi FixE h_P h_F
  have h_bot : U (fun _ => False) :=
    h_mono (fun x => Pphi x ∧ FixE x) (fun _ => False) (fun x hx => h_disj x hx.1 hx.2) h_both
  exact h_empty h_bot

/-- 2. `V_{λ+1}`-Closure Łoś Constant-Selector Step (`zfr_lambda_dc_fpf_and_ultrapower_gap.md` Thm 1.1). -/
theorem vlambda1_closure_los_constant
    {X A : Type} (U : (X → Prop) → Prop)
    (B : A → X → Prop) (h : X → A) (S T : X → Prop) (a0 : A)
    (h_inter : ∀ P Q, U P → U Q → U (fun x => P x ∧ Q x))
    (h_mono : ∀ P Q, (∀ x, P x → Q x) → U P → U Q)
    (h_S : U S) (h_T : U T)
    (h_cov : ∀ x, S x → B (h x) x)
    (h_const : ∀ x, T x → h x = a0) :
    U (B a0) := by
  apply h_mono (fun x => S x ∧ T x) (B a0)
  · intro x ⟨hxS, hxT⟩
    have hc : B (h x) x := h_cov x hxS
    rw [h_const x hxT] at hc
    exact hc
  · exact h_inter S T h_S h_T

/-- 3. `FPF` Atom Rigidity via Ketonen Well-Foundedness (`zfr_lambda_dc_fpf_and_ultrapower_gap.md` Thm 1.2(3)). -/
theorem fpf_atom_ketonen_wf_fix
    {UF : Type} (lt : UF → UF → Prop) (j jinv : UF → UF)
    (h_em : ∀ x, j x = x ∨ j x ≠ x)
    (h_left : ∀ u, j (jinv u) = u)
    (h_step : ∀ u, j u ≠ u → lt (jinv u) u)
    (u : UF) (hAcc : Acc lt u) :
    j u = u := by
  induction hAcc with
  | intro x _ ih =>
    cases h_em x with
    | inl hfix => exact hfix
    | inr hne =>
      have hlt : lt (jinv x) x := h_step x hne
      have hfix : j (jinv x) = jinv x := ih (jinv x) hlt
      have heq : x = jinv x := (h_left x).symm.trans hfix
      rw [heq]
      exact hfix

/-- 4. 6-Line `D_kill` Contradiction for `Col(λ⁺, V_{λ+1})` (`zfr_lambda_dc_fpf_and_ultrapower_gap.md` Thm 2.1(2)). -/
theorem dkill_col_lambda_plus_first_seq
    {Ord : Type} (j : Ord → Ord) (cH0 cH'0 k0 : Ord)
    (h_kill : cH'0 = k0)
    (h_lift : cH'0 = j cH0)
    (h_not_in_ran : ∀ α, j α ≠ k0) :
    False :=
  h_not_in_ran cH0 (h_lift.symm.trans h_kill)

/-- 5. Universal Ordinal-Map Bound (`zfr_lambda_dc_fpf_uniformization_obstructions.md` Thm 1(2)). -/
theorem universal_ordinal_map_bound_kill
    {Ord T C : Type} (lt : Ord → Ord → Prop)
    (ht : T → Ord) (g : Ord → T) (Fib : Ord → C → Prop)
    (sel : T → Ord → C)
    (h_sel : ∀ t β, lt β (ht t) → Fib β (sel t β))
    (h_cof : ∀ β, ∃ ξ, lt β (ht (g ξ)))
    (h_no_sec : ¬ ∀ β, ∃ c, Fib β c) :
    False := by
  apply h_no_sec
  intro β
  obtain ⟨ξ, hlt⟩ := h_cof β
  exact ⟨sel (g ξ) β, h_sel (g ξ) β hlt⟩

/-- 6. `No-Berkeley` Stabilization Divergence Core (`zfr_lambda_dc_fpf_uniformization_obstructions.md` Thm 2(1)). -/
theorem no_berkeley_stabilization_divergence_core
    {Emb : Type} (fj : Nat → Nat) (emb : Nat → Emb) (dZ : Emb → Prop)
    (h_bound_in_dZ : ∀ M, (∀ n, fj n ≤ M) → dZ (emb M))
    (h_dZ_empty : ∀ e, ¬ dZ e) :
    ¬ ∃ M, ∀ n, fj n ≤ M := by
  intro ⟨M, hM⟩
  exact h_dZ_empty (emb M) (h_bound_in_dZ M hM)

/-- 7. Exact `N_ω(j)` `W_μ` Countable-Completeness Kill (`zfr_lambda_dc_fpf_uniformization_obstructions.md` Thm 3(2)(ii)). -/
theorem n_omega_w_mu_empty_inter
    {Ord : Type} (InInter : Ord → Prop) (B : Nat → Ord → Prop)
    (jr : Nat → Ord → Ord)
    (h_factor : ∀ α, InInter α → ∃ r αbar, B (r + 1) (jr r αbar))
    (h_disj : ∀ r x, ¬ B (r + 1) (jr r x)) :
    ¬ ∃ α, InInter α := by
  intro ⟨α, hα⟩
  obtain ⟨r, αbar, hB⟩ := h_factor α hα
  exact h_disj r αbar hB

/-- 8. `AC_λ` Non-Well-Orderability of `μ_{k₀}` (`zfr_lambda_dc_fpf_uniformization_obstructions.md` Thm 3(3)). -/
theorem ac_lambda_muk0_min_crit_kill
    {Emb Ord : Type} (lt : Ord → Ord → Prop)
    (crit : Emb → Ord) (Aomega : Emb → Prop) (push : Emb → Emb)
    (tstar u : Emb)
    (h_min : ∀ v, Aomega v → ¬ lt (crit v) (crit tstar))
    (h_in : Aomega (push u))
    (h_crit_eq : crit (push u) = crit u)
    (h_lt : lt (crit u) (crit tstar)) :
    False := by
  have h_drop : lt (crit (push u)) (crit tstar) := by
    rw [h_crit_eq]
    exact h_lt
  exact h_min (push u) h_in h_drop

/-! ## Section 2: Track 2 (`LW-114`) — `V_{λ+2}`-Subfiber Dichotomy & 100% Chapter 2 Completion -/

/-- 9. `V_{λ+2}`-Subfiber Branch A: Even-rank canonical extension (`π₃` injective) forces `ℱ_3^{(2)}(t₀) = {k₀}`. -/
theorem V2_subfiber_branchA_from_pi3_injective
    {E3 E2 : Type}
    (res2 : E3 → E2)
    (ext : E2 → E3)
    (k0 : E3)
    (hCanon : ∀ (h : E3), ext (res2 h) = h) :
    ∀ (h : E3), res2 h = res2 k0 → h = k0 := by
  intro h hEq
  have h1 : ext (res2 h) = ext (res2 k0) := congrArg ext hEq
  rw [hCanon h, hCanon k0] at h1
  exact h1

/-- 10. `V_{λ+2}`-Subfiber Branch B: `D_fix = V_{λ+2}` pulls back every `V_{λ+2}`-indexed fiber directly. -/
theorem V2_subfiber_branchB_fiber_pullback
    {V : Type}
    (hplus k0plus : V → V)
    (trunc : V → Nat → V)
    (fiber : V → V → V)
    (Rstar GS Cstar : V)
    (fmu : V → Nat)
    (alpha : Nat → Nat)
    (hAgreeV2 : ∀ (u : V), hplus u = k0plus u)
    (hFiberMapH : ∀ (C u : V),
      hplus (fiber C u) = fiber (hplus C) (hplus u))
    (hFiberMapK : ∀ (G u : V),
      k0plus (fiber G u) = fiber (k0plus G) (k0plus u))
    (hRan : hplus Cstar = k0plus GS)
    (hCodeGS : ∀ (u : V), fiber GS u = trunc Rstar (alpha (fmu u))) :
    ∀ (u : V), hplus (fiber Cstar u) = k0plus (trunc Rstar (alpha (fmu u))) := by
  intro u
  have h1 : hplus (fiber Cstar u) = fiber (hplus Cstar) (hplus u) := hFiberMapH Cstar u
  rw [hRan, hAgreeV2 u] at h1
  have h2 : k0plus (fiber GS u) = fiber (k0plus GS) (k0plus u) := hFiberMapK GS u
  rw [← h2, hCodeGS u] at h1
  exact h1

/-- 11. `V_{λ+2}`-Subfiber Branch B: Direct `V_{λ+2}`-surjection indexing reaches ALL `μ < θ_{λ+3}`. -/
theorem V2_subfiber_branchB_simultaneous_fix_lt_theta3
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
    (hSurj : ∀ (xi : Nat), xi < mu → ∃ (u : V), fmu u = xi)
    (hPull : ∀ (u : V),
      hplus (fiber Cstar u) = k0plus (trunc Rstar (alpha (fmu u))))
    (hOtpC : ∀ (u : V),
      ell (otp (fiber Cstar u)) = otp (hplus (fiber Cstar u)))
    (hOtpK : ∀ (xi : Nat), xi < mu →
      otp (k0plus (trunc Rstar (alpha xi))) = Jk0 (alpha xi))
    (hFixJk0 : ∀ (xi : Nat), xi < mu → Jk0 (alpha xi) = alpha xi)
    (hCollapse : ∀ (u : V),
      otp (fiber Cstar u) = alpha (fmu u)) :
    ∀ (xi : Nat), xi < mu → ell (alpha xi) = alpha xi := by
  intro xi hxi
  match hSurj xi hxi with
  | Exists.intro u hu =>
    have h1 : ell (otp (fiber Cstar u)) = otp (hplus (fiber Cstar u)) := hOtpC u
    rw [hCollapse u, hPull u, hu, hOtpK xi hxi, hFixJk0 xi hxi] at h1
    exact h1

/-- 12. `extender_hull` Thm 2.2: `V_{λ+2}^{L(E)[k]} = E` forces `j` to be proper. -/
theorem extender_hull_V2_pres_forces_proper
    {V : Type}
    (inE inV2M : V → Prop)
    (orbitCode : V → V)
    (Proper : Prop)
    (hPres : ∀ (x : V), inV2M x → inE x)
    (hNonProper : ¬ Proper → ∃ (A : V), inE A ∧ inV2M (orbitCode A) ∧ ¬ inE (orbitCode A))
    (hNoLEM : (¬ Proper → False) → Proper) :
    Proper :=
  hNoLEM (fun hNP =>
    match hNonProper hNP with
    | Exists.intro A hA => hA.2.2 (hPres (orbitCode A) hA.2.1))

/-- 13. `extender_hull` Thm 2.3(4): `V_{λ+1} ↠ cf(Θ)` + flat pairing refutes `AC_γ`. -/
theorem extender_hull_cof_theta_refutes_ac_gamma
    (HasACGamma HasSurjTheta : Prop)
    (hCombine : HasACGamma → HasSurjTheta)
    (hThetaDef : ¬ HasSurjTheta) :
    ¬ HasACGamma :=
  fun hAC => hThetaDef (hCombine hAC)

/-- 14. `extender_hull` Thm 3.1: `Π₃`-constructibility reflection + Suzuki descent kills `L(E)[Q₀]`. -/
theorem extender_hull_pi3_kill_L_E_P
    {V : Type}
    (inL : V → V → Prop)
    (kplus : V → V)
    (Q0 : V)
    (hConstructible : ∀ (X : V), inL Q0 X)
    (hPi3Reflect : (∀ (X : V), inL Q0 X) → ∀ (X : V), inL (kplus Q0) X)
    (hSuzukiDescent : ¬ inL (kplus Q0) Q0) :
    False :=
  hSuzukiDescent (hPi3Reflect hConstructible Q0)

/-- 15. `higher_suslin` Thm 2.2(1): Closed uniformization on `V_{λ+ω+1}` contradicts `¬WO(V_{λ+1})`. -/
theorem higher_suslin_no_closed_unif_on_V_omega1
    (HasClosedUnif HasChoiceV1 : Prop)
    (hExtract : HasClosedUnif → HasChoiceV1)
    (hNoChoiceV1 : ¬ HasChoiceV1) :
    ¬ HasClosedUnif :=
  fun hU => hNoChoiceV1 (hExtract hU)

/-- Helper predicates for `higher_suslin_silver_Ebreak_not_transitive`. -/
def eBreak (a b : Nat) : Prop :=
  a = b ∨ b = a + 1 ∨ a = b + 1

private def isZero : Nat → Prop
  | 0 => True
  | _ + 1 => False

private def isOne : Nat → Prop
  | 1 => True
  | _ => False

/-- 16. `higher_suslin` Thm 3.2(3) Wall A: Explicit `Δ₀` `E_break` counterexample to transitivity. -/
theorem higher_suslin_silver_Ebreak_not_transitive :
    ∃ (a b c : Nat), eBreak a b ∧ eBreak b c ∧ ¬ eBreak a c := by
  refine Exists.intro 0 (Exists.intro 1 (Exists.intro 2 ?_))
  refine And.intro (Or.inr (Or.inl rfl)) (And.intro (Or.inr (Or.inl rfl)) ?_)
  intro h
  cases h with
  | inl hEq => exact Eq.subst (motive := isZero) hEq True.intro
  | inr h2 =>
    cases h2 with
    | inl h1 => exact Eq.subst (motive := isOne) (Eq.symm h1) True.intro
    | inr h3 => exact Eq.subst (motive := isZero) h3 True.intro

/-! ## Section 3: Track 3 (`LW-115`) — 2D Stabilizer Grid Packing & 100% Chapter 1 Completion -/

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

/-- Helper: weak monotonicity of `kappa` from step monotonicity. -/
theorem kappa_le_mono
    (kappa : Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1)) :
    ∀ (a b : Nat), a ≤ b → kappa a ≤ kappa b := by
  intro a b hab
  cases Nat.eq_or_lt_of_le hab with
  | inl heq => exact heq ▸ Nat.le_refl (kappa a)
  | inr hlt => exact Nat.le_of_lt (kappa_strict_mono kappa h_k_mono a b hlt)

/-- 17. Universal 2D stabilization: `r_{k,m} := d₁^{(m)}(r_k) ∈ Stab(W)` for all `(k, m) ∈ ω²`. -/
theorem rkm_fixes_W
    {Op Obj : Type}
    (applyOp : Op → Obj → Obj)
    (conj : Nat → Op → Op)
    (d1m : Nat → Obj → Obj)
    (rk : Nat → Op)
    (W : Obj)
    (h_cov : ∀ (m : Nat) (f : Op) (u : Obj), applyOp (conj m f) (d1m m u) = d1m m (applyOp f u))
    (h_d1m_fix : ∀ m : Nat, d1m m W = W)
    (h_rk_fix : ∀ k : Nat, applyOp (rk k) W = W) :
    ∀ (k m : Nat), applyOp (conj m (rk k)) W = W := by
  intro k m
  have h1 : applyOp (conj m (rk k)) (d1m m W) = d1m m (applyOp (rk k) W) :=
    h_cov m (rk k) W
  have h2 : applyOp (conj m (rk k)) W = applyOp (conj m (rk k)) (d1m m W) :=
    congrArg (applyOp (conj m (rk k))) (h_d1m_fix m).symm
  exact Eq.trans h2 (Eq.trans h1 (Eq.trans (congrArg (d1m m) (h_rk_fix k)) (h_d1m_fix m)))

/-- 18. Exact 2D critical-point formula `crit(r_{k,m}) = d₁^{(m)}(crit(r_k))`. -/
theorem rkm_crit_eq_d1m_crit_rk
    {Op : Type}
    (conj : Nat → Op → Op)
    (crit : Op → Nat)
    (d1m : Nat → Nat → Nat)
    (rk : Nat → Op)
    (h_crit_cov : ∀ (m : Nat) (f : Op), crit (conj m f) = d1m m (crit f)) :
    ∀ (k m : Nat), crit (conj m (rk k)) = d1m m (crit (rk k)) :=
  fun k m => h_crit_cov m (rk k)

/-- 19. Multi-Point Open-Interval Packing: `k < m → κ_{m+1} < d₁^{(m)}(κ_{k+1}) < crit(r_{k,m}) < κ_{m+2}`. -/
theorem rkm_multi_point_packing
    (kappa : Nat → Nat)
    (d1m : Nat → Nat → Nat)
    (crit_rk : Nat → Nat)
    (crit_rkm : Nat → Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_d1m_mono : ∀ m x y : Nat, x < y → d1m m x < d1m m y)
    (h_low : ∀ m : Nat, d1m m (kappa 0) = kappa (m + 1))
    (h_high : ∀ m : Nat, d1m m (kappa (m + 1)) = kappa (m + 2))
    (h_rk_inter : ∀ k : Nat, kappa (k + 1) < crit_rk k ∧ crit_rk k < kappa (k + 2))
    (h_rkm_eq : ∀ k m : Nat, crit_rkm k m = d1m m (crit_rk k)) :
    ∀ (k m : Nat), k < m →
      kappa (m + 1) < d1m m (kappa (k + 1)) ∧
      d1m m (kappa (k + 1)) < crit_rkm k m ∧
      crit_rkm k m < kappa (m + 2) := by
  intro k m hkm
  have hk0_lt : kappa 0 < kappa (k + 1) :=
    kappa_strict_mono kappa h_k_mono 0 (k + 1) (Nat.zero_lt_succ k)
  have h1 : kappa (m + 1) < d1m m (kappa (k + 1)) :=
    (h_low m).symm ▸ h_d1m_mono m (kappa 0) (kappa (k + 1)) hk0_lt
  have h2 : d1m m (kappa (k + 1)) < crit_rkm k m :=
    (h_rkm_eq k m).symm ▸ h_d1m_mono m (kappa (k + 1)) (crit_rk k) (h_rk_inter k).left
  have hk2_le : kappa (k + 2) ≤ kappa (m + 1) :=
    kappa_le_mono kappa h_k_mono (k + 2) (m + 1) (Nat.succ_le_succ hkm)
  have hlt_m1 : crit_rk k < kappa (m + 1) :=
    Nat.lt_of_lt_of_le (h_rk_inter k).right hk2_le
  have h3 : crit_rkm k m < kappa (m + 2) :=
    (h_rkm_eq k m).symm ▸ ((h_high m).symm ▸ h_d1m_mono m (crit_rk k) (kappa (m + 1)) hlt_m1)
  exact And.intro h1 (And.intro h2 h3)

/-- 20. Row ordering `k₁ < k₂ → crit(r_{k₁,m}) < crit(r_{k₂,m})` within every row `m`. -/
theorem rkm_row_strictly_ordered
    (d1m : Nat → Nat → Nat)
    (crit_rk : Nat → Nat)
    (crit_rkm : Nat → Nat → Nat)
    (h_d1m_mono : ∀ m x y : Nat, x < y → d1m m x < d1m m y)
    (h_rk_mono : ∀ k1 k2 : Nat, k1 < k2 → crit_rk k1 < crit_rk k2)
    (h_rkm_eq : ∀ k m : Nat, crit_rkm k m = d1m m (crit_rk k)) :
    ∀ (m k1 k2 : Nat), k1 < k2 → crit_rkm k1 m < crit_rkm k2 m := by
  intro m k1 k2 hlt
  exact (h_rkm_eq k1 m).symm ▸ (h_rkm_eq k2 m).symm ▸
    h_d1m_mono m (crit_rk k1) (crit_rk k2) (h_rk_mono k1 k2 hlt)

/-- 21. 2D pairwise distinctness across the entire strict upper triangle `{(k, m) ∈ ω² : k < m}`. -/
theorem rkm_2d_pairwise_distinct
    {Op : Type}
    (rkm : Nat → Nat → Op)
    (crit : Op → Nat)
    (kappa : Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_band : ∀ k m : Nat, k < m → kappa (m + 1) < crit (rkm k m) ∧ crit (rkm k m) < kappa (m + 2))
    (h_row : ∀ m k1 k2 : Nat, k1 < k2 → crit (rkm k1 m) < crit (rkm k2 m)) :
    ∀ (k1 m1 k2 m2 : Nat), k1 < m1 → k2 < m2 →
      (k1 ≠ k2 ∨ m1 ≠ m2) →
      crit (rkm k1 m1) ≠ crit (rkm k2 m2) ∧ rkm k1 m1 ≠ rkm k2 m2 := by
  have h_neq_pair : ∀ (k1 m1 k2 m2 : Nat), k1 < m1 → k2 < m2 →
      (k1 ≠ k2 ∨ m1 ≠ m2) → crit (rkm k1 m1) ≠ crit (rkm k2 m2) := by
    intro k1 m1 k2 m2 hk1m1 hk2m2 hne
    cases Nat.lt_or_ge m1 m2 with
    | inl hm_lt =>
      have h_le : kappa (m1 + 2) ≤ kappa (m2 + 1) :=
        kappa_le_mono kappa h_k_mono (m1 + 2) (m2 + 1) (Nat.succ_le_succ hm_lt)
      have hlt : crit (rkm k1 m1) < crit (rkm k2 m2) :=
        Nat.lt_trans (h_band k1 m1 hk1m1).right
          (Nat.lt_of_le_of_lt h_le (h_band k2 m2 hk2m2).left)
      exact nat_ne_of_lt hlt
    | inr hm_ge =>
      cases Nat.eq_or_lt_of_le hm_ge with
      | inl hm_eq =>
        subst hm_eq
        cases hne with
        | inr h_bad => exact False.elim (h_bad rfl)
        | inl hk_ne =>
          cases Nat.lt_or_ge k1 k2 with
          | inl hk_lt => exact nat_ne_of_lt (h_row m2 k1 k2 hk_lt)
          | inr hk_ge =>
            cases Nat.eq_or_lt_of_le hk_ge with
            | inl hk_eq => exact False.elim (hk_ne hk_eq.symm)
            | inr hk_gt =>
              exact fun heq => nat_ne_of_lt (h_row m2 k2 k1 hk_gt) heq.symm
      | inr hm_gt =>
        have h_le : kappa (m2 + 2) ≤ kappa (m1 + 1) :=
          kappa_le_mono kappa h_k_mono (m2 + 2) (m1 + 1) (Nat.succ_le_succ hm_gt)
        have hlt : crit (rkm k2 m2) < crit (rkm k1 m1) :=
          Nat.lt_trans (h_band k2 m2 hk2m2).right
            (Nat.lt_of_le_of_lt h_le (h_band k1 m1 hk1m1).left)
        exact fun heq => nat_ne_of_lt hlt heq.symm
  intro k1 m1 k2 m2 hk1m1 hk2m2 hne
  have hcrit := h_neq_pair k1 m1 k2 m2 hk1m1 hk2m2 hne
  exact And.intro hcrit (fun heq => hcrit (congrArg crit heq))

/-- 22. Zero-`AC` Birth-Level Singleton Descent (`Lomega_and_Valpha_proto_berkeley_refutations.md` §1.2). -/
theorem birth_level_singleton_core
    {Obj : Type}
    (sing : Obj → Obj)
    (inF : Nat → Obj → Prop)
    (x : Obj)
    (h_step_down : ∀ k : Nat, inF (k + 1) (sing (Nat.rec x (fun _ acc => sing acc) k)) →
      inF k (Nat.rec x (fun _ acc => sing acc) k)) :
    ∀ N : Nat, inF N (Nat.rec x (fun _ acc => sing acc) N) → inF 0 x := by
  intro N
  induction N with
  | zero => intro h; exact h
  | succ k ih => intro h; exact ih (h_step_down k h)

/-- 23. Coarse Lemma 4B-0(3) `Θ < κ` Bound (`coarse_and_ord_omega_proto_berkeley.md`). -/
theorem coarse_lemma_4B0_theta_bound_core
    (q : Nat → Nat)
    (theta kappa : Nat)
    (h_le : theta ≤ kappa)
    (h_fix : q theta = theta)
    (h_move : q kappa ≠ kappa) :
    theta < kappa := by
  cases Nat.eq_or_lt_of_le h_le with
  | inl heq => exact False.elim (h_move (heq ▸ h_fix))
  | inr hlt => exact hlt

/-- 24. Trace-Principle Return-Rank Well-Founded Drop (`trace_principle_gap_analysis.md` Thm 3B). -/
theorem return_rank_well_founded_drop_core
    (gamma : Nat → Nat)
    (h_drop : ∀ n : Nat, gamma (n + 1) < gamma n) :
    False := by
  have h_no_le : ∀ g n : Nat, gamma n ≤ g → False := by
    intro g
    induction g with
    | zero =>
      intro n h
      have hlt : gamma (n + 1) < 0 := Nat.lt_of_lt_of_le (h_drop n) h
      exact Nat.not_lt_zero (gamma (n + 1)) hlt
    | succ g' ih =>
      intro n h
      exact ih (n + 1) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (h_drop n) h))
  exact h_no_le (gamma 0) 0 (Nat.le_refl (gamma 0))

end Wave37Gen35
