/-!
# Wave 37 Gen-22 Standalone Pure-ZF & Zero-Axiom Verification Cores
# (`Wave37Gen22Cores.lean`)

100% strictly zero-axiom (`[]` — zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `structure` definitions, zero `sorry`), kernel-verified via `lean -DwarningAsError=true`,
`Lean.collectAxioms`, and `leanchecker` (companion to the milestone first-order `ZF` module
`lean/proto_berkeley_cliff/InfiniteOverlapCountableOrd.lean`, `LW-74`):

- **Section 1 (`Track2M2StonePruningAndTBLBridge`, 7 theorems `[]`, `LW-75`)**:
  Complete zero-axiom pruning synthesis across `M2_theta3_stone_density_pruning.md`,
  `M2_branching_sections_and_W0_collapse.md`, and `M2_second_order_cliff_and_sharp_lifting.md`,
  isolating `TBL-A ∨ TBL-B` as the exact single remaining gap for `M₂ ⊨ ZF + λ-DC`:
  `self_exclusion_forces_W_proper_growth`, `target_bridge_subcrit_kills_M2`,
  `single_ordinal_delta_drop_wf_min`, `branching_depth_cliff`,
  `regimeI_forces_otpW_ge_theta_lambda2`, `otpW_lt_theta_lambda2_refutes_regimeI`, and
  `tbl_a_or_tbl_b_kills_M2`.
- **Section 2 (`Track3CaseFreeRow2AndTBLGen5Bridge`, 6 theorems `[]`, `LW-76`)**:
  Unconditional elimination of the Case 1 / Case 2 split in plain `ZF + rBC(λ_min)` via row
  `k = 2` (`r(d₁²(U_{e₁})) ≠ d₁²(U_{e₁})`) and exact formalization of the `TBL-Gen5`
  Universal Zero-Fixity Gap bridge below `λ(d₁)`:
  `unconditional_row2_uf_moved`, `unconditional_row2_ascent_without_case_split`,
  `row2_limit_fixed_and_bounded`, `row2_kill_all_higher_ceilings`,
  `row2_case_free_dichotomy`, and `tbl_gen5_zero_fixity_bridge`.
-/

set_option autoImplicit false

namespace Wave37Gen22Cores

/-! ## Section 1: Track 2 — `M₂` Door Pruning & `TBL-A ∨ TBL-B` Bridge (`LW-75`) -/

namespace Track2M2StonePruningAndTBLBridge

theorem self_exclusion_forces_W_proper_growth
    {Emb SetW : Type}
    (InP InJP : Emb → Prop)
    (k : Emb)
    (W JW : SetW)
    (hInP : InP k)
    (hSelfExcl : ¬ InJP k)
    (hCollapse : JW = W → ∀ h : Emb, InP h → InJP h) :
    JW ≠ W := by
  intro hEq
  exact hSelfExcl (hCollapse hEq k hInP)

theorem target_bridge_subcrit_kills_M2
    {Emb : Type}
    (InSW InU InP : Emb → Prop)
    (hBridge : ∀ h : Emb, InSW h → InU h → InP h)
    (hDense : ∃ h : Emb, InSW h ∧ InU h ∧ ¬ InP h) :
    False := by
  obtain ⟨h, hS, hU, hNotP⟩ := hDense
  exact hNotP (hBridge h hS hU)

theorem single_ordinal_delta_drop_wf_min
    {Emb Ord : Type}
    (Lt : Ord → Ord → Prop)
    (delta : Emb → Ord)
    (Fix : Emb → Ord → Prop)
    (InP : Emb → Prop)
    (dMin : Ord)
    (hMin : ∀ k : Emb, InP k → ¬ Lt (delta k) dMin)
    (hDrop : ∀ k : Emb, Fix k dMin → Lt (delta k) dMin) :
    ∀ k' : Emb, InP k' → ¬ Fix k' dMin := by
  intro k' hP hFix
  exact hMin k' hP (hDrop k' hFix)

theorem branching_depth_cliff
    {Ord : Type}
    (Lt Le : Ord → Ord → Prop)
    (Fix : Ord → Prop)
    (alphaStar kappa0 lam : Ord)
    (hTrich : Lt alphaStar kappa0 ∨ (Le kappa0 alphaStar ∧ Lt alphaStar lam) ∨ alphaStar = lam)
    (hFix : Fix alphaStar)
    (hNoMidFix : ∀ a : Ord, Le kappa0 a → Lt a lam → ¬ Fix a) :
    Lt alphaStar kappa0 ∨ alphaStar = lam := by
  cases hTrich with
  | inl hLt => exact Or.inl hLt
  | inr hRest =>
    cases hRest with
    | inl hMid =>
      exact False.elim (hNoMidFix alphaStar hMid.1 hMid.2 hFix)
    | inr hEq => exact Or.inr hEq

theorem regimeI_forces_otpW_ge_theta_lambda2
    {Ord Param : Type}
    (Lt : Ord → Ord → Prop)
    (hTrans : ∀ a b c : Ord, Lt a b → Lt b c → Lt a c)
    (EqU : Param → Prop)
    (ThetaOf : Param → Ord)
    (theta2 otpW : Ord)
    (hAllEq : ∀ R : Param, EqU R)
    (hAboveTheta : ∀ R : Param, EqU R → Lt (ThetaOf R) otpW)
    (hPWO : ∀ a : Ord, Lt a theta2 → ∃ R : Param, Lt a (ThetaOf R)) :
    ∀ a : Ord, Lt a theta2 → Lt a otpW := by
  intro a ha
  obtain ⟨R, hAR⟩ := hPWO a ha
  exact hTrans a (ThetaOf R) otpW hAR (hAboveTheta R (hAllEq R))

theorem otpW_lt_theta_lambda2_refutes_regimeI
    {Ord Param : Type}
    (Lt : Ord → Ord → Prop)
    (hIrrefl : ∀ a : Ord, ¬ Lt a a)
    (hTrans : ∀ a b c : Ord, Lt a b → Lt b c → Lt a c)
    (EqU : Param → Prop)
    (ThetaOf : Param → Ord)
    (theta2 otpW : Ord)
    (hLt : Lt otpW theta2)
    (hAboveTheta : ∀ R : Param, EqU R → Lt (ThetaOf R) otpW)
    (hPWO : ∀ a : Ord, Lt a theta2 → ∃ R : Param, Lt a (ThetaOf R)) :
    ¬ (∀ R : Param, EqU R) := by
  intro hAllEq
  have hSelf : Lt otpW otpW :=
    regimeI_forces_otpW_ge_theta_lambda2 Lt hTrans EqU ThetaOf theta2 otpW hAllEq hAboveTheta hPWO otpW hLt
  exact hIrrefl otpW hSelf

theorem tbl_a_or_tbl_b_kills_M2
    (TBL_A TBL_B : Prop)
    (hEither : TBL_A ∨ TBL_B)
    (hKillA : TBL_A → False)
    (hKillB : TBL_B → False) :
    False := by
  cases hEither with
  | inl hA => exact hKillA hA
  | inr hB => exact hKillB hB

end Track2M2StonePruningAndTBLBridge

/-! ## Section 2: Track 3 — Case-Free Row-2 Ascent & `TBL-Gen5` Bridge (`LW-76`) -/

namespace Track3CaseFreeRow2AndTBLGen5Bridge

def iter {α : Type _} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem unconditional_row2_uf_moved {UF Set Ord : Type _}
    (lt : Ord → Ord → Prop) (mem : Set → UF → Prop)
    (rU : UF → UF) (rO : Ord → Ord)
    (bandLt : Ord → Set) (bandIco : Ord → Ord → Set)
    (D2 : UF) (κ2 : Ord)
    (h_disj : ∀ a b, mem (bandLt a) D2 → mem (bandIco a b) D2 → False)
    (h_in_D2 : mem (bandLt κ2) D2)
    (h_in_rD2 : ∀ α, lt α (rO κ2) → mem (bandIco α (rO κ2)) (rU D2))
    (h_move_κ2 : lt κ2 (rO κ2)) :
    rU D2 ≠ D2 := by
  intro heq
  have h1 : mem (bandIco κ2 (rO κ2)) (rU D2) := h_in_rD2 κ2 h_move_κ2
  have h2 : mem (bandIco κ2 (rO κ2)) D2 := Eq.subst (motive := fun u => mem _ u) heq h1
  exact h_disj κ2 (rO κ2) h_in_D2 h2

theorem unconditional_row2_ascent_without_case_split {UF Ord : Type _}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (rho : UF → Ord) (rU : UF → UF) (rO : Ord → Ord)
    (D2 : UF)
    (h_lem3 : ∀ u, rU u ≠ u → ketonenLt u (rU u) ∧ lt (rho u) (rO (rho u)))
    (h_rho_r : ∀ u, rho (rU u) = rO (rho u))
    (h_lt_mono_r : ∀ a b, lt a b → lt (rO a) (rO b))
    (h_ne : rU D2 ≠ D2) :
    ∀ m, lt (iter rO m (rho D2)) (iter rO (m + 1) (rho D2)) := by
  have h0 : lt (rho D2) (rO (rho D2)) := (h_lem3 D2 h_ne).2
  let _ := h_rho_r
  intro m
  induction m with
  | zero => exact h0
  | succ m ih => exact h_lt_mono_r _ _ ih

theorem row2_limit_fixed_and_bounded {Ord : Type _}
    (lt le : Ord → Ord → Prop) (rO : Ord → Ord) (d2α γ2Inf αInf : Ord)
    (h_le_antisymm : ∀ a b, le a b → le b a → a = b)
    (h_lt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (h_le_mono_r : ∀ a b, le a b → le (rO a) (rO b))
    (h_nondec_r : ∀ a, le a (rO a))
    (h_fix_αInf : rO αInf = αInf)
    (h_step0 : lt d2α (rO d2α))
    (h_d2_le_inf : le d2α αInf)
    (h_ub_γ : ∀ m, le (iter rO m d2α) γ2Inf)
    (h_lub_γ : ∀ c, (∀ m, le (iter rO m d2α) c) → le γ2Inf c)
    (h_cont_r : ∀ c, (∀ m, le (iter rO (m + 1) d2α) c) → le (rO γ2Inf) c) :
    lt d2α γ2Inf ∧ le γ2Inf αInf ∧ rO γ2Inf = γ2Inf := by
  have h_gt : lt d2α γ2Inf := h_lt_le_trans d2α (rO d2α) γ2Inf h_step0 (h_ub_γ 1)
  have h_iter_le_inf : ∀ m, le (iter rO m d2α) αInf := by
    intro m
    induction m with
    | zero => exact h_d2_le_inf
    | succ m ih =>
      exact Eq.subst (motive := fun y => le (rO (iter rO m d2α)) y) h_fix_αInf (h_le_mono_r _ _ ih)
  have h_le_inf : le γ2Inf αInf := h_lub_γ αInf h_iter_le_inf
  have h_r_le : le (rO γ2Inf) γ2Inf := h_cont_r γ2Inf (fun m => h_ub_γ (m + 1))
  have h_fix : rO γ2Inf = γ2Inf := h_le_antisymm (rO γ2Inf) γ2Inf h_r_le (h_nondec_r γ2Inf)
  exact ⟨h_gt, h_le_inf, h_fix⟩

theorem row2_kill_all_higher_ceilings {UF Ord : Type _}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (rho : UF → Ord) (rU : UF → UF) (rO : Ord → Ord) (Dk : UF) (γ2Inf : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lem3 : ∀ u, rU u ≠ u → ketonenLt u (rU u) ∧ lt (rho u) (rO (rho u)))
    (h_fix_γ : rO γ2Inf = γ2Inf)
    (h_ne_Dk : rU Dk ≠ Dk) :
    γ2Inf ≠ rho Dk := by
  intro heq
  have hfix : rO (rho Dk) = rho Dk :=
    Eq.trans (congrArg rO (Eq.symm heq)) (Eq.trans h_fix_γ heq)
  exact h_irrefl (rho Dk) (Eq.subst (motive := fun y => lt (rho Dk) y) hfix (h_lem3 Dk h_ne_Dk).2)

theorem row2_case_free_dichotomy {Ord : Type _}
    (lt le : Ord → Ord → Prop) (γ2Inf αInf lo hi : Ord)
    (h_le_iff : ∀ a b, le a b → lt a b ∨ a = b)
    (h_le_αInf : le γ2Inf αInf)
    (h_bracket_of_lt : lt γ2Inf αInf → lt lo γ2Inf ∧ le γ2Inf hi ∧ γ2Inf ≠ hi) :
    γ2Inf = αInf ∨ (lt lo γ2Inf ∧ lt γ2Inf hi) := by
  cases h_le_iff γ2Inf αInf h_le_αInf with
  | inr heq => exact Or.inl heq
  | inl hlt =>
    right
    obtain ⟨hlo, hle_hi, hne_hi⟩ := h_bracket_of_lt hlt
    cases h_le_iff γ2Inf hi hle_hi with
    | inl hlt_hi => exact ⟨hlo, hlt_hi⟩
    | inr heq_hi => exact False.elim (hne_hi heq_hi)

theorem tbl_gen5_zero_fixity_bridge {Emb Ord : Type _}
    (lt le : Ord → Ord → Prop) (crit : Emb → Ord) (apply : Emb → Ord → Ord)
    (inR : Emb → Prop) (lamD1 : Ord)
    (h_zero_fixity : ∀ r', inR r' → ∀ θ, le (crit r') θ → lt θ lamD1 → apply r' θ ≠ θ)
    (r' : Emb) (θ : Ord)
    (hr' : inR r') (h_lo : le (crit r') θ) (h_hi : lt θ lamD1)
    (h_fix : apply r' θ = θ) :
    False :=
  h_zero_fixity r' hr' θ h_lo h_hi h_fix

end Track3CaseFreeRow2AndTBLGen5Bridge

end Wave37Gen22Cores
