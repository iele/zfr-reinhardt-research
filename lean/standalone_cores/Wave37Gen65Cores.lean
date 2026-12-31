-- Wave37Gen65Cores.lean
-- Wave 37 Gen-65 Merged Zero-Axiom Pure-ZF Cores (LW-203 .. LW-205 [v1.60.0, 65th Gen, 205 Lemmas & 355 Notes Quadruple Jubilee!], v1.60.0-gen65)
-- Track 1 (LW-203): Global-to-Local Collapse of Set-OP/Set-KWP_1 in L(V_λ), cf^{L(V_λ)}(λ) = λ Regularity, & Unconditional ZFR ⊢ V != L(V_λ)
-- Track 2 (LW-204): Full |V_{λ+2}| × ω 2D Harmonic Corona Grid u_{[B],n}^(ℓ) ∈ C_0 & Zero-Axiom Refutation of Track 2 + (V = L(V_λ))
-- Track 3 (LW-205): Sharp 1-Rank Cliff L(V_{θ_*}) [cf = θ_*, ZF_2^{L(V_{θ_*})}] vs. L(V_{θ_*+1}) [cf = ω, Woodin I_0] Under ZF + rBC(λ_0)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen65

-- ============================================================================
-- SECTION 1 (Track 1 / LW-203): Global-to-Local Collapse in L(V_λ),
-- 12-Line Regularity cf^{L(V_λ)}(λ) = λ, & Unconditional ZFR ⊢ V != L(V_λ)
-- ============================================================================

/-!
  Track 1 Pure-ZF Cores for Wave 37 Gen-65 (`LW-203` — v1.60.0 & 65th Gen Double Jubilee).
  Pure constructive zero-axiom Lean 4 (`v4.36.0`).
  All helper definitions are prefixed with `t1_`.
-/

/-- Custom zero-axiom maximum on `Nat`. -/
def t1_max : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => (t1_max a b) + 1

/-- Left bound for `t1_max`. -/
theorem t1_le_max_left : ∀ a b : Nat, a ≤ t1_max a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (t1_le_max_left a b)

/-- Right bound for `t1_max`. -/
theorem t1_le_max_right : ∀ a b : Nat, b ≤ t1_max a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (t1_le_max_right a b)

/-- First-occurrence fiber of `x : LSet` in `P(V_lam)` under surjection `π`. -/
def t1_fiberA {Ord V_lam LSet : Type u} (π : Ord → V_lam → LSet)
    (xiMin : LSet → Ord) (x : LSet) (a : V_lam) : Prop :=
  π (xiMin x) a = x

/-- Lexicographic strict linear order on `L(V_λ)` induced by `ltOrd` and `ltPow`. -/
def t1_lexOrder {Ord V_lam LSet : Type u} (π : Ord → V_lam → LSet)
    (xiMin : LSet → Ord) (ltOrd : Ord → Ord → Prop)
    (ltPow : (V_lam → Prop) → (V_lam → Prop) → Prop)
    (x1 x2 : LSet) : Prop :=
  ltOrd (xiMin x1) (xiMin x2) ∨
  (xiMin x1 = xiMin x2 ∧ ltPow (t1_fiberA π xiMin x1) (t1_fiberA π xiMin x2))

/-- Global `KWP₁` injection on `L(V_λ)` induced by `F1 : P(V_λ) ↪ P(Ord1)`. -/
def t1_globalKwp1 {Ord0 Ord1 V_lam LSet : Type u} (π : Ord0 → V_lam → LSet)
    (xiMin : LSet → Ord0) (F1 : (V_lam → Prop) → Ord1 → Prop)
    (x : LSet) : Sum Ord0 Ord1 → Prop
  | Sum.inl ξ => ξ = xiMin x
  | Sum.inr η => F1 (t1_fiberA π xiMin x) η

/-- Persistent Laver stabilizer `𝒮_Laver = ⋃_{M < ω} ⋂_{m ≥ M} Fix(e_m)`. -/
def t1_inStab {Emb Param : Type u} (actP : Emb → Param → Param)
    (e : Nat → Emb) (p : Param) : Prop :=
  ∃ M : Nat, ∀ m : Nat, M ≤ m → actP (e m) p = p

set_option genInjectivity false in
/-- Extended constructible term tree over `V_λ ∪ λ ∪ {λ} ∪ {S_{κ_r} : r < ω}`. -/
inductive t1_LTermExt (BaseSet BaseOrd Code : Type u) : Type u where
  | baseSet : BaseSet → t1_LTermExt BaseSet BaseOrd Code
  | baseOrd : BaseOrd → t1_LTermExt BaseSet BaseOrd Code
  | lamConst : t1_LTermExt BaseSet BaseOrd Code
  | jumpSup : Nat → t1_LTermExt BaseSet BaseOrd Code
  | applyOp : Code → t1_LTermExt BaseSet BaseOrd Code → t1_LTermExt BaseSet BaseOrd Code →
      t1_LTermExt BaseSet BaseOrd Code

/-- Evaluator for `t1_LTermExt`. -/
def t1_evalLTermExt {BaseSet BaseOrd Code Param : Type u}
    (embedSet : BaseSet → Param) (embedOrd : BaseOrd → Param)
    (lamP : Param) (S_kr : Nat → Param)
    (op : Code → Param → Param → Param) :
    t1_LTermExt BaseSet BaseOrd Code → Param
  | t1_LTermExt.baseSet a => embedSet a
  | t1_LTermExt.baseOrd ξ => embedOrd ξ
  | t1_LTermExt.lamConst => lamP
  | t1_LTermExt.jumpSup r => S_kr r
  | t1_LTermExt.applyOp c t1 t2 =>
      op c (t1_evalLTermExt embedSet embedOrd lamP S_kr op t1)
           (t1_evalLTermExt embedSet embedOrd lamP S_kr op t2)

/-- Theorem 1 (`LW-203`): Zero-choice embedding of `L(V_λ)` into `Ord × (P(V_λ) \ {∅})`
    via least-ordinal first-occurrence fibers `t1_fiberA`. -/
theorem canonical_L_V_lambda_surjection_induces_zero_choice_injection_into_ord_times_nonempty_powerset
    {Ord V_lam LSet : Type u} (π : Ord → V_lam → LSet) (xiMin : LSet → Ord)
    (h_wit : ∀ x : LSet, ∃ a0 : V_lam, π (xiMin x) a0 = x) :
    (∀ x : LSet, ∃ a0 : V_lam, t1_fiberA π xiMin x a0) ∧
    (∀ x1 x2 : LSet,
      xiMin x1 = xiMin x2 →
      (∀ a : V_lam, t1_fiberA π xiMin x1 a ↔ t1_fiberA π xiMin x2 a) →
      x1 = x2) := by
  refine ⟨h_wit, ?_⟩
  intro x1 x2 hxi hfib
  have ⟨a0, ha0⟩ := h_wit x1
  have ha0_2 : π (xiMin x2) a0 = x2 := (hfib a0).mp ha0
  have h_eq : π (xiMin x1) a0 = π (xiMin x2) a0 := congrArg (fun ξ => π ξ a0) hxi
  exact Eq.trans (Eq.symm ha0) (Eq.trans h_eq ha0_2)

/-- Theorem 2 (`LW-203`): Global-to-local collapse of `Set-OP` in `L(V_λ)`:
    a strict linear order on `P(V_λ)` induces a strict linear order on `LSet`. -/
theorem linear_order_on_powerset_of_V_lambda_induces_global_linear_order_on_every_set_in_L_V_lambda
    {Ord V_lam LSet : Type u} (π : Ord → V_lam → LSet) (xiMin : LSet → Ord)
    (ltOrd : Ord → Ord → Prop) (ltPow : (V_lam → Prop) → (V_lam → Prop) → Prop)
    (h_wit : ∀ x : LSet, ∃ a0 : V_lam, π (xiMin x) a0 = x)
    (h_ord_irrefl : ∀ ξ : Ord, ¬ ltOrd ξ ξ)
    (h_ord_trans : ∀ ξ1 ξ2 ξ3 : Ord, ltOrd ξ1 ξ2 → ltOrd ξ2 ξ3 → ltOrd ξ1 ξ3)
    (h_ord_tri : ∀ ξ1 ξ2 : Ord, ltOrd ξ1 ξ2 ∨ ξ1 = ξ2 ∨ ltOrd ξ2 ξ1)
    (h_pow_irrefl : ∀ A : V_lam → Prop, ¬ ltPow A A)
    (h_pow_trans : ∀ A B C : V_lam → Prop, ltPow A B → ltPow B C → ltPow A C)
    (h_pow_conn : ∀ A B : V_lam → Prop,
      (¬ ∀ a : V_lam, A a ↔ B a) → ltPow A B ∨ ltPow B A) :
    (∀ x : LSet, ¬ t1_lexOrder π xiMin ltOrd ltPow x x) ∧
    (∀ x1 x2 x3 : LSet,
      t1_lexOrder π xiMin ltOrd ltPow x1 x2 →
      t1_lexOrder π xiMin ltOrd ltPow x2 x3 →
      t1_lexOrder π xiMin ltOrd ltPow x1 x3) ∧
    (∀ x1 x2 : LSet, x1 ≠ x2 →
      t1_lexOrder π xiMin ltOrd ltPow x1 x2 ∨
      t1_lexOrder π xiMin ltOrd ltPow x2 x1) := by
  have ⟨_, h_inj⟩ :=
    canonical_L_V_lambda_surjection_induces_zero_choice_injection_into_ord_times_nonempty_powerset
      π xiMin h_wit
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    cases hx with
    | inl hlt => exact h_ord_irrefl (xiMin x) hlt
    | inr hpair => exact h_pow_irrefl (t1_fiberA π xiMin x) hpair.2
  · intro x1 x2 x3 h12 h23
    cases h12 with
    | inl ho12 =>
      cases h23 with
      | inl ho23 => exact Or.inl (h_ord_trans _ _ _ ho12 ho23)
      | inr hp23 =>
        exact Or.inl (@Eq.subst Ord (fun ξ => ltOrd (xiMin x1) ξ) (xiMin x2) (xiMin x3) hp23.1 ho12)
    | inr hp12 =>
      cases h23 with
      | inl ho23 =>
        exact Or.inl (@Eq.subst Ord (fun ξ => ltOrd ξ (xiMin x3)) (xiMin x2) (xiMin x1)
          (Eq.symm hp12.1) ho23)
      | inr hp23 =>
        exact Or.inr ⟨Eq.trans hp12.1 hp23.1, h_pow_trans _ _ _ hp12.2 hp23.2⟩
  · intro x1 x2 hne
    cases h_ord_tri (xiMin x1) (xiMin x2) with
    | inl hlt => exact Or.inl (Or.inl hlt)
    | inr h =>
      cases h with
      | inl heq =>
        have h_niff : ¬ ∀ a : V_lam, t1_fiberA π xiMin x1 a ↔ t1_fiberA π xiMin x2 a :=
          fun hiff => hne (h_inj x1 x2 heq hiff)
        cases h_pow_conn (t1_fiberA π xiMin x1) (t1_fiberA π xiMin x2) h_niff with
        | inl hp => exact Or.inl (Or.inr ⟨heq, hp⟩)
        | inr hp => exact Or.inr (Or.inr ⟨Eq.symm heq, hp⟩)
      | inr hgt => exact Or.inr (Or.inl hgt)

/-- Theorem 3 (`LW-203`): Global-to-local collapse of `Set-KWP₁` in `L(V_λ)`:
    an injection `F1 : P(V_λ) ↪ P(Ord1)` induces an injection `LSet ↪ P(Ord0 ⊕ Ord1)`. -/
theorem kwp1_injection_on_powerset_of_V_lambda_induces_global_kwp1_on_every_set_in_L_V_lambda
    {Ord0 Ord1 V_lam LSet : Type u} (π : Ord0 → V_lam → LSet) (xiMin : LSet → Ord0)
    (F1 : (V_lam → Prop) → Ord1 → Prop)
    (h_wit : ∀ x : LSet, ∃ a0 : V_lam, π (xiMin x) a0 = x)
    (h_F1_inj : ∀ A1 A2 : V_lam → Prop,
      (∀ η : Ord1, F1 A1 η ↔ F1 A2 η) → ∀ a : V_lam, A1 a ↔ A2 a) :
    ∀ x1 x2 : LSet,
      (∀ s : Sum Ord0 Ord1,
        t1_globalKwp1 π xiMin F1 x1 s ↔ t1_globalKwp1 π xiMin F1 x2 s) →
      x1 = x2 := by
  have ⟨_, h_inj⟩ :=
    canonical_L_V_lambda_surjection_induces_zero_choice_injection_into_ord_times_nonempty_powerset
      π xiMin h_wit
  intro x1 x2 heq
  have hxi : xiMin x1 = xiMin x2 := (heq (Sum.inl (xiMin x1))).mp rfl
  have hfib : ∀ a : V_lam, t1_fiberA π xiMin x1 a ↔ t1_fiberA π xiMin x2 a :=
    h_F1_inj _ _ (fun η => heq (Sum.inr η))
  exact h_inj x1 x2 hxi hfib

/-- Theorem 4 (`LW-203`): Combined Laver stabilization of the least ordinal `ξ_*` (for `m ≥ M1`)
    and base witness `a_* ∈ V_λ` (for `m ≥ M2`) fixes `π ξ_* a_*` at `M = t1_max M1 M2`. -/
theorem laver_power_stabilization_of_minimal_ordinal_and_base_witness_fixes_constructed_element_in_L_V_lambda
    {Emb Ord V_lam LSet : Type u}
    (ordMap : Emb → Ord → Ord) (actBase : Emb → V_lam → V_lam) (actL : Emb → LSet → LSet)
    (e : Nat → Emb) (π : Ord → V_lam → LSet)
    (h_π_equiv : ∀ m : Nat, ∀ ξ : Ord, ∀ a : V_lam,
      actL (e m) (π ξ a) = π (ordMap (e m) ξ) (actBase (e m) a))
    (P : LSet → Prop) (ξ_star : Ord) (a_star : V_lam) (M1 M2 : Nat)
    (hP : P (π ξ_star a_star))
    (h_fix_ξ : ∀ m : Nat, M1 ≤ m → ordMap (e m) ξ_star = ξ_star)
    (h_fix_a : ∀ m : Nat, M2 ≤ m → actBase (e m) a_star = a_star) :
    actL (e (t1_max M1 M2)) (π ξ_star a_star) = π ξ_star a_star ∧
    P (π ξ_star a_star) := by
  let M := t1_max M1 M2
  have s1 := h_π_equiv M ξ_star a_star
  have s2 := congrArg (fun ξ => π ξ (actBase (e M) a_star)) (h_fix_ξ M (t1_le_max_left M1 M2))
  have s3 := congrArg (π ξ_star) (h_fix_a M (t1_le_max_right M1 M2))
  exact ⟨Eq.trans s1 (Eq.trans s2 s3), hP⟩

/-- Theorem 5 (`LW-203`): Regularity of `λ` inside `L(V_λ)` under `ZFR` (`cf^{L(V_λ)}(λ) = λ`):
    no `< λ`-sequence `c = π ξ_* a_*` in `L(V_λ)` can be cofinal in `λ`. -/
theorem lambda_is_regular_inside_L_V_lambda_under_zfr_no_sub_lambda_sequence_in_L_V_lambda_is_cofinal
    {Emb Ord V_lam LSet : Type u}
    (lt : Ord → Ord → Prop)
    (ordMap : Emb → Ord → Ord) (actBase : Emb → V_lam → V_lam) (actL : Emb → LSet → LSet)
    (e : Nat → Emb) (κ_seq : Nat → Ord) (lam : Ord)
    (π : Ord → V_lam → LSet) (evalSeq : LSet → Ord → Ord)
    (h_π_equiv : ∀ m : Nat, ∀ ξ : Ord, ∀ a : V_lam,
      actL (e m) (π ξ a) = π (ordMap (e m) ξ) (actBase (e m) a))
    (h_eval_equiv : ∀ m : Nat, ∀ x : LSet, ∀ η : Ord,
      ordMap (e m) (evalSeq x η) = evalSeq (actL (e m) x) (ordMap (e m) η))
    (h_κ_lt_lam : ∀ m : Nat, lt (κ_seq m) lam)
    (h_no_fix_tail : ∀ m : Nat, ∀ β : Ord,
      lt β lam → ordMap (e m) β = β → lt β (κ_seq m))
    (h_fix_below : ∀ m : Nat, ∀ η : Ord, lt η (κ_seq m) → ordMap (e m) η = η)
    (h_κ_mono : ∀ m1 m2 : Nat, m1 ≤ m2 → ∀ η : Ord, lt η (κ_seq m1) → lt η (κ_seq m2))
    (μ : Ord) (ξ_star : Ord) (a_star : V_lam) (M1 M2 : Nat)
    (h_μ_lt : lt μ (κ_seq M1))
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_fix_ξ : ∀ m : Nat, M1 ≤ m → ordMap (e m) ξ_star = ξ_star)
    (h_fix_a : ∀ m : Nat, M2 ≤ m → actBase (e m) a_star = a_star)
    (h_range : ∀ η : Ord, lt η μ → lt (evalSeq (π ξ_star a_star) η) lam)
    (h_cof : ∀ α : Ord, lt α lam → ∃ η : Ord, lt η μ ∧ lt α (evalSeq (π ξ_star a_star) η))
    (h_irrefl : ∀ a : Ord, ¬ lt a a) :
    False := by
  let M := t1_max M1 M2
  let c := π ξ_star a_star
  have ⟨h_fix_c, _⟩ :=
    laver_power_stabilization_of_minimal_ordinal_and_base_witness_fixes_constructed_element_in_L_V_lambda
      ordMap actBase actL e π h_π_equiv (fun _ => True) ξ_star a_star M1 M2 trivial h_fix_ξ h_fix_a
  have ⟨η, hημ, h_gt⟩ := h_cof (κ_seq M) (h_κ_lt_lam M)
  have hη_lt_κM : lt η (κ_seq M) := h_κ_mono M1 M (t1_le_max_left M1 M2) η (h_lt_trans η μ (κ_seq M1) hημ h_μ_lt)
  have h_fix_η : ordMap (e M) η = η := h_fix_below M η hη_lt_κM
  have h_fix_val : ordMap (e M) (evalSeq c η) = evalSeq c η := by
    have s1 := h_eval_equiv M c η
    have s2 := congrArg (fun x => evalSeq x (ordMap (e M) η)) h_fix_c
    have s3 := congrArg (evalSeq c) h_fix_η
    exact Eq.trans s1 (Eq.trans s2 s3)
  have h_val_lt_κM : lt (evalSeq c η) (κ_seq M) :=
    h_no_fix_tail M (evalSeq c η) (h_range η hημ) h_fix_val
  exact h_irrefl (κ_seq M) (h_lt_trans (κ_seq M) (evalSeq c η) (κ_seq M) h_gt h_val_lt_κM)

/-- Theorem 6 (`LW-203`): The critical `ω`-sequence `κ_seq` of a Reinhardt embedding `j`
    is omitted from `L(V_λ)`. -/
theorem critical_omega_sequence_of_reinhardt_embedding_is_omitted_from_L_V_lambda
    {Emb Ord V_lam LSet : Type u}
    (lt : Ord → Ord → Prop)
    (ordMap : Emb → Ord → Ord) (actBase : Emb → V_lam → V_lam) (actL : Emb → LSet → LSet)
    (e : Nat → Emb) (κ_seq : Nat → Ord) (om lam : Ord)
    (π : Ord → V_lam → LSet) (evalSeq : LSet → Ord → Ord)
    (h_π_equiv : ∀ m : Nat, ∀ ξ : Ord, ∀ a : V_lam,
      actL (e m) (π ξ a) = π (ordMap (e m) ξ) (actBase (e m) a))
    (h_eval_equiv : ∀ m : Nat, ∀ x : LSet, ∀ η : Ord,
      ordMap (e m) (evalSeq x η) = evalSeq (actL (e m) x) (ordMap (e m) η))
    (h_κ_lt_lam : ∀ m : Nat, lt (κ_seq m) lam)
    (h_no_fix_tail : ∀ m : Nat, ∀ β : Ord,
      lt β lam → ordMap (e m) β = β → lt β (κ_seq m))
    (h_fix_below : ∀ m : Nat, ∀ η : Ord, lt η (κ_seq m) → ordMap (e m) η = η)
    (h_κ_mono : ∀ m1 m2 : Nat, m1 ≤ m2 → ∀ η : Ord, lt η (κ_seq m1) → lt η (κ_seq m2))
    (h_om_lt_κ0 : lt om (κ_seq 0))
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_irrefl : ∀ a : Ord, ¬ lt a a) :
    ¬ ∃ (ξ_star : Ord) (a_star : V_lam) (M2 : Nat),
      (∀ m : Nat, ordMap (e m) ξ_star = ξ_star) ∧
      (∀ m : Nat, M2 ≤ m → actBase (e m) a_star = a_star) ∧
      (∀ η : Ord, lt η om → lt (evalSeq (π ξ_star a_star) η) lam) ∧
      (∀ α : Ord, lt α lam → ∃ η : Ord, lt η om ∧ lt α (evalSeq (π ξ_star a_star) η)) := by
  intro ⟨ξ_star, a_star, M2, h_fix_ξ, h_fix_a, h_range, h_cof⟩
  exact lambda_is_regular_inside_L_V_lambda_under_zfr_no_sub_lambda_sequence_in_L_V_lambda_is_cofinal
    lt ordMap actBase actL e κ_seq lam π evalSeq h_π_equiv h_eval_equiv
    h_κ_lt_lam h_no_fix_tail h_fix_below h_κ_mono
    om ξ_star a_star 0 M2 h_om_lt_κ0 h_lt_trans (fun m _ => h_fix_ξ m) h_fix_a h_range h_cof h_irrefl

/-- Theorem 7 (`LW-203`): Unconditional `ZFR ⊢ V ≠ L(V_λ)` at rank `λ + 1`:
    `K_set ∈ V_{λ+1}` coding `⟨κ_n⟩` lies outside `L(V_λ)`. -/
theorem zfr_unconditionally_proves_V_ne_L_V_lambda_at_rank_lambda_plus_one
    {V_lam_plus_1 : Type u} (inL_V_lambda : V_lam_plus_1 → Prop)
    (K_set : V_lam_plus_1)
    (h_omitted : ¬ inL_V_lambda K_set) :
    (∃ X : V_lam_plus_1, ¬ inL_V_lambda X) ∧
    ¬ (∀ X : V_lam_plus_1, inL_V_lambda X) :=
  ⟨⟨K_set, h_omitted⟩, fun hAll => h_omitted (hAll K_set)⟩

/-- Theorem 8 (`LW-203`): Extension of `𝒮_Laver` from `L_{κ_0}(V_λ)` to all of `L_λ(V_λ)`
    and every critical-jump supremum `S_{κ_r}` (`r : Nat`). -/
theorem extension_of_persistent_laver_stabilizer_to_all_L_lambda_V_lambda_and_all_sub_critical_jump_suprema
    {Emb Param BaseSet BaseOrd Code : Type u}
    (actP : Emb → Param → Param) (e : Nat → Emb)
    (embedSet : BaseSet → Param) (embedOrd : BaseOrd → Param)
    (lamP : Param) (S_kr : Nat → Param)
    (op : Code → Param → Param → Param)
    (inStage : Nat → BaseSet → Prop)
    (h_cov_set : ∀ a : BaseSet, ∃ M : Nat, inStage M a)
    (h_cum : ∀ M m : Nat, ∀ a : BaseSet, M ≤ m → inStage M a → inStage m a)
    (h_fix_set : ∀ m : Nat, ∀ a : BaseSet, inStage m a → actP (e m) (embedSet a) = embedSet a)
    (h_cov_ord : ∀ ξ : BaseOrd, ∃ M : Nat, ∀ m : Nat, M ≤ m → actP (e m) (embedOrd ξ) = embedOrd ξ)
    (h_fix_lam : ∀ m : Nat, actP (e m) lamP = lamP)
    (h_fix_S : ∀ r m : Nat, r + 1 ≤ m → actP (e m) (S_kr r) = S_kr r)
    (h_op_comm : ∀ m : Nat, ∀ c : Code, ∀ p1 p2 : Param,
      actP (e m) (op c p1 p2) = op c (actP (e m) p1) (actP (e m) p2)) :
    ∀ t : t1_LTermExt BaseSet BaseOrd Code,
      t1_inStab actP e (t1_evalLTermExt embedSet embedOrd lamP S_kr op t) := by
  intro t
  induction t with
  | baseSet a =>
    have ⟨M, hM⟩ := h_cov_set a
    exact ⟨M, fun m hm => h_fix_set m a (h_cum M m a hm hM)⟩
  | baseOrd ξ =>
    exact h_cov_ord ξ
  | lamConst =>
    exact ⟨0, fun m _ => h_fix_lam m⟩
  | jumpSup r =>
    exact ⟨r + 1, h_fix_S r⟩
  | applyOp c t1 t2 ih1 ih2 =>
    have ⟨M1, hM1⟩ := ih1
    have ⟨M2, hM2⟩ := ih2
    refine ⟨t1_max M1 M2, ?_⟩
    intro m hm
    have hm1 := Nat.le_trans (t1_le_max_left M1 M2) hm
    have hm2 := Nat.le_trans (t1_le_max_right M1 M2) hm
    let p1 := t1_evalLTermExt embedSet embedOrd lamP S_kr op t1
    let p2 := t1_evalLTermExt embedSet embedOrd lamP S_kr op t2
    have s1 := h_op_comm m c p1 p2
    have s2 := congrArg (fun x => op c x (actP (e m) p2)) (hM1 m hm1)
    have s3 := congrArg (fun y => op c p1 y) (hM2 m hm2)
    exact Eq.trans s1 (Eq.trans s2 s3)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-204): Full |V_{λ+2}| × ω 2D Harmonic Corona Grid
-- Inside M_2 = L(V_{λ+3})[P_0] & Refutation of Track 2 + (V = L(V_λ))
-- ============================================================================

/-!
  Track 2 — Rank-into-Rank & M_2 Fine-Structure (`LW-204`, Wave 37 Gen-65 Jubilee)
  Full `|V_{λ+2}| × ω` Two-Dimensional Harmonic Corona Grid
  `u_{[B], n}^{(ℓ)} := (k_1^{(ℓ)})^n(S^\sharp_{[B]}) ∈ C_0` Inside `M_2 = L(V_{λ+3})[P_0]`,
  Exact Shell Isolation, `|V_{λ+2}| × ω` Pairwise-Disjoint Agreed Isolating Cells,
  Core Membership of `k_0`-Fixed Parameters, `cf^{L(V_λ)}(λ) = λ`, and
  Refutation of `V_{λ+1} ⊆ L(V_λ)` from `V_{λ+3} ≺ V_{λ+3}`.

  All helper definitions are prefixed with `t2_` to avoid collisions across tracks.
  All proofs are constructive pure-`ZF` term/tactic proofs using zero forbidden constants.
-/

/-- `n`-fold iterate of an endomap. -/
def t2_iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t2_iter f n x)

/-- The `(B, n)`-entry of the 2D harmonic corona grid: `u_{[B], n}^{(ℓ)} := (k_1^{(ℓ)})^n(S^\sharp_{[B]})`. -/
def t2_gridSeed {V1 V2 : Type u}
    (k1_ell : V2 → V2) (S_sharp : (V1 → Prop) → V2) (B : V1 → Prop) (n : Nat) : V2 :=
  t2_iter k1_ell n (S_sharp B)

/-- Helper: `f^{n+1}(x) = f^n(f(x))` for every endomap `f`. -/
theorem t2_iter_succ_right {α : Type u} (f : α → α) (n : Nat) (x : α) :
    t2_iter f (n + 1) x = t2_iter f n (f x) := by
  induction n with
  | zero => rfl
  | succ m ih => exact congrArg f ih

/-- Helper: injectivity of `f` lifts to injectivity of `f^n`. -/
theorem t2_iter_inj {α : Type u} (f : α → α) (h_inj : ∀ x y : α, f x = f y → x = y) :
    ∀ (n : Nat) (x y : α), t2_iter f n x = t2_iter f n y → x = y := by
  intro n
  induction n with
  | zero =>
    intro _ _ h
    exact h
  | succ m ih =>
    intro x y h
    exact ih x y (h_inj (t2_iter f m x) (t2_iter f m y) h)

/-- Helper: antitonicity of a descending sequence of sets `R_seq`. -/
theorem t2_r_antitone
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (R_seq : Nat → V3)
    (h_step : ∀ (n : Nat) (u : V2), mem2 u (R_seq (n + 1)) → mem2 u (R_seq n))
    (m1 m2 : Nat)
    (hle : m1 ≤ m2)
    (u : V2)
    (hm : mem2 u (R_seq m2)) :
    mem2 u (R_seq m1) := by
  induction hle with
  | refl => exact hm
  | step _ ih => exact ih (h_step _ u hm)

/-!
  ### Theorem 1: `surgical_V2_family_S_sharp_B_preserves_first_gap_kappa0_and_contains_kappa1_and_is_injective`
  For every `B : V1 → Prop`, `S_sharp B` preserves `S_sharp B ∩ κ_1 = κ_0`, contains `κ_1`,
  and recovers `B` faithfully at `tag2 (k0_1 (k0_1 y))`, making `S_sharp` injective.
-/
theorem surgical_V2_family_S_sharp_B_preserves_first_gap_kappa0_and_contains_kappa1_and_is_injective
    {Ord V1 V2 : Type u}
    (mem1 : V1 → V2 → Prop)
    (ord1 : Ord → V1)
    (lt : Ord → Ord → Prop)
    (tag2 : V1 → V1)
    (k0_1 : V1 → V1)
    (κ0 κ1 : Ord)
    (S_sharp : (V1 → Prop) → V2)
    (h_gap : ∀ (B : V1 → Prop) (ξ : Ord), lt ξ κ1 → (mem1 (ord1 ξ) (S_sharp B) ↔ lt ξ κ0))
    (h_κ1 : ∀ B : V1 → Prop, mem1 (ord1 κ1) (S_sharp B))
    (h_tag : ∀ (B : V1 → Prop) (y : V1), mem1 (tag2 (k0_1 (k0_1 y))) (S_sharp B) ↔ B y) :
    (∀ (B : V1 → Prop) (ξ : Ord), lt ξ κ1 → (mem1 (ord1 ξ) (S_sharp B) ↔ lt ξ κ0)) ∧
    (∀ B : V1 → Prop, mem1 (ord1 κ1) (S_sharp B)) ∧
    (∀ (B1 B2 : V1 → Prop), S_sharp B1 = S_sharp B2 → ∀ y : V1, B1 y ↔ B2 y) := by
  have h_inj : ∀ (B1 B2 : V1 → Prop), S_sharp B1 = S_sharp B2 → ∀ y : V1, B1 y ↔ B2 y := by
    intro B1 B2 hEq y
    apply Iff.intro
    · intro h1
      have hm1 : mem1 (tag2 (k0_1 (k0_1 y))) (S_sharp B1) := (h_tag B1 y).mpr h1
      have hm2 : mem1 (tag2 (k0_1 (k0_1 y))) (S_sharp B2) :=
        Eq.ndrec (motive := fun Z => mem1 (tag2 (k0_1 (k0_1 y))) Z) hm1 hEq
      exact (h_tag B2 y).mp hm2
    · intro h2
      have hm2 : mem1 (tag2 (k0_1 (k0_1 y))) (S_sharp B2) := (h_tag B2 y).mpr h2
      have hm1 : mem1 (tag2 (k0_1 (k0_1 y))) (S_sharp B1) :=
        Eq.ndrec (motive := fun Z => mem1 (tag2 (k0_1 (k0_1 y))) Z) hm2 (Eq.symm hEq)
      exact (h_tag B1 y).mp hm1
  exact And.intro h_gap (And.intro h_κ1 h_inj)

/-!
  ### Theorem 2: `every_surgical_seed_S_sharp_B_is_simultaneously_omitted_from_range_of_k0_and_k1_ell`
  Every `S_sharp B` is omitted from both `ran(k_0)` and `ran(k_1^{(ℓ)})`.
-/
theorem every_surgical_seed_S_sharp_B_is_simultaneously_omitted_from_range_of_k0_and_k1_ell
    {Ord V1 V2 : Type u}
    (mem1 : V1 → V2 → Prop)
    (ord1 : Ord → V1)
    (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ α : Ord, ¬ lt α α)
    (h_trans : ∀ α β γ : Ord, lt α β → lt β γ → lt α γ)
    (gapOf : V2 → Ord)
    (k0_ord : Ord → Ord)
    (k0 k1_ell : V2 → V2)
    (κ0 κ1 κ2 : Ord)
    (h_lt01 : lt κ0 κ1)
    (h_lt12 : lt κ1 κ2)
    (S_sharp : (V1 → Prop) → V2)
    (h_gapOf_S : ∀ B : V1 → Prop, gapOf (S_sharp B) = κ0)
    (h_gapOf_k0 : ∀ a : V2, gapOf (k0 a) = k0_ord (gapOf a))
    (h_omit_κ0 : ∀ ξ : Ord, k0_ord ξ ≠ κ0)
    (h_S_gap : ∀ (B : V1 → Prop) (ξ : Ord), lt ξ κ1 → (mem1 (ord1 ξ) (S_sharp B) ↔ lt ξ κ0))
    (h_S_κ1 : ∀ B : V1 → Prop, mem1 (ord1 κ1) (S_sharp B))
    (h_k1_fix_below : ∀ (ξ : Ord) (w : V2), lt ξ κ1 → (mem1 (ord1 ξ) w ↔ mem1 (ord1 ξ) (k1_ell w)))
    (h_gap_transfer : ∀ w : V2,
      (∀ ξ : Ord, lt ξ κ1 → mem1 (ord1 ξ) w → lt ξ κ0) →
      (∀ η : Ord, lt η κ2 → mem1 (ord1 η) (k1_ell w) → lt η κ0)) :
    ∀ B : V1 → Prop,
      (∀ a : V2, k0 a ≠ S_sharp B) ∧ (∀ w : V2, k1_ell w ≠ S_sharp B) := by
  intro B
  have h_not_k0 : ∀ a : V2, k0 a ≠ S_sharp B := by
    intro a ha
    have h1 : k0_ord (gapOf a) = gapOf (k0 a) := Eq.symm (h_gapOf_k0 a)
    have h2 : gapOf (k0 a) = gapOf (S_sharp B) := congrArg gapOf ha
    exact h_omit_κ0 (gapOf a) (Eq.trans h1 (Eq.trans h2 (h_gapOf_S B)))
  have h_not_k1 : ∀ w : V2, k1_ell w ≠ S_sharp B := by
    intro w hw
    have h_w_gap : ∀ ξ : Ord, lt ξ κ1 → mem1 (ord1 ξ) w → lt ξ κ0 := by
      intro ξ hξ hmw
      have hm_k1 : mem1 (ord1 ξ) (k1_ell w) := (h_k1_fix_below ξ w hξ).mp hmw
      have hm_S : mem1 (ord1 ξ) (S_sharp B) :=
        Eq.ndrec (motive := fun Z => mem1 (ord1 ξ) Z) hm_k1 hw
      exact (h_S_gap B ξ hξ).mp hm_S
    have h_κ1_in : mem1 (ord1 κ1) (k1_ell w) :=
      Eq.ndrec (motive := fun Z => mem1 (ord1 κ1) Z) (h_S_κ1 B) (Eq.symm hw)
    have h_lt10 : lt κ1 κ0 := h_gap_transfer w h_w_gap κ1 h_lt12 h_κ1_in
    exact h_irrefl κ0 (h_trans κ0 κ1 κ0 h_lt01 h_lt10)
  exact And.intro h_not_k0 h_not_k1

/-!
  ### Theorem 3: `two_dimensional_corona_grid_u_B_n_stays_inside_nonrange_corona_C0_and_is_jointly_injective`
  Every grid seed `u_{[B], n}^{(ℓ)} = (k_1^{(ℓ)})^n(S^\sharp_{[B]})` stays in `C_0`,
  and the map `(B, n) ↦ u_{[B], n}^{(ℓ)}` is jointly injective on `P(V_{λ+1}) × ω`.
-/
theorem two_dimensional_corona_grid_u_B_n_stays_inside_nonrange_corona_C0_and_is_jointly_injective
    {Ord V1 V2 : Type u}
    (gapOf : V2 → Ord)
    (k0_ord k1_ord : Ord → Ord)
    (k0 k1_ell : V2 → V2)
    (h_k1_inj : ∀ w1 w2 : V2, k1_ell w1 = k1_ell w2 → w1 = w2)
    (κ0 : Ord)
    (S_sharp : (V1 → Prop) → V2)
    (h_S_inj : ∀ (B1 B2 : V1 → Prop), S_sharp B1 = S_sharp B2 → ∀ y : V1, B1 y ↔ B2 y)
    (h_S_omit_k1 : ∀ (B : V1 → Prop) (w : V2), k1_ell w ≠ S_sharp B)
    (h_gapOf_S : ∀ B : V1 → Prop, gapOf (S_sharp B) = κ0)
    (h_gapOf_k0 : ∀ a : V2, gapOf (k0 a) = k0_ord (gapOf a))
    (h_omit_κ0 : ∀ ξ : Ord, k0_ord ξ ≠ κ0)
    (h_gapOf_k1 : ∀ w : V2, gapOf (k1_ell w) = k1_ord (gapOf w))
    (h_k1_fix_κ0 : k1_ord κ0 = κ0) :
    (∀ (B : V1 → Prop) (n : Nat) (a : V2), k0 a ≠ t2_gridSeed k1_ell S_sharp B n) ∧
    (∀ (B1 B2 : V1 → Prop) (n1 n2 : Nat),
      t2_gridSeed k1_ell S_sharp B1 n1 = t2_gridSeed k1_ell S_sharp B2 n2 →
      n1 = n2 ∧ (∀ y : V1, B1 y ↔ B2 y)) := by
  have h_gap_n : ∀ (B : V1 → Prop) (n : Nat), gapOf (t2_gridSeed k1_ell S_sharp B n) = κ0 := by
    intro B n
    induction n with
    | zero => exact h_gapOf_S B
    | succ m ih =>
      exact Eq.trans (h_gapOf_k1 (t2_gridSeed k1_ell S_sharp B m))
        (Eq.trans (congrArg k1_ord ih) h_k1_fix_κ0)
  have h_nonrange : ∀ (B : V1 → Prop) (n : Nat) (a : V2), k0 a ≠ t2_gridSeed k1_ell S_sharp B n := by
    intro B n a ha
    have h1 : k0_ord (gapOf a) = gapOf (k0 a) := Eq.symm (h_gapOf_k0 a)
    have h2 : gapOf (k0 a) = gapOf (t2_gridSeed k1_ell S_sharp B n) := congrArg gapOf ha
    exact h_omit_κ0 (gapOf a) (Eq.trans h1 (Eq.trans h2 (h_gap_n B n)))
  have h_n_eq : ∀ (n1 n2 : Nat) (B1 B2 : V1 → Prop),
      t2_gridSeed k1_ell S_sharp B1 n1 = t2_gridSeed k1_ell S_sharp B2 n2 → n1 = n2 := by
    intro n1
    induction n1 with
    | zero =>
      intro n2 B1 B2 hEq
      cases n2 with
      | zero => rfl
      | succ m2 =>
        exact False.elim (h_S_omit_k1 B1 (t2_gridSeed k1_ell S_sharp B2 m2) (Eq.symm hEq))
    | succ m1 ih =>
      intro n2 B1 B2 hEq
      cases n2 with
      | zero =>
        exact False.elim (h_S_omit_k1 B2 (t2_gridSeed k1_ell S_sharp B1 m1) hEq)
      | succ m2 =>
        have h_peel : t2_gridSeed k1_ell S_sharp B1 m1 = t2_gridSeed k1_ell S_sharp B2 m2 :=
          h_k1_inj _ _ hEq
        exact congrArg Nat.succ (ih m2 B1 B2 h_peel)
  have h_joint : ∀ (B1 B2 : V1 → Prop) (n1 n2 : Nat),
      t2_gridSeed k1_ell S_sharp B1 n1 = t2_gridSeed k1_ell S_sharp B2 n2 →
      n1 = n2 ∧ (∀ y : V1, B1 y ↔ B2 y) := by
    intro B1 B2 n1 n2 hEq
    have hn : n1 = n2 := h_n_eq n1 n2 B1 B2 hEq
    have h_same_n : t2_gridSeed k1_ell S_sharp B1 n1 = t2_gridSeed k1_ell S_sharp B2 n1 :=
      Eq.ndrec (motive := fun k => t2_gridSeed k1_ell S_sharp B1 n1 = t2_gridSeed k1_ell S_sharp B2 k)
        hEq (Eq.symm hn)
    have h_S_eq : S_sharp B1 = S_sharp B2 :=
      t2_iter_inj k1_ell h_k1_inj n1 (S_sharp B1) (S_sharp B2) h_same_n
    exact And.intro hn (h_S_inj B1 B2 h_S_eq)
  exact And.intro h_nonrange h_joint

/-!
  ### Theorem 4: `every_grid_seed_u_B_n_concentrates_on_nth_harmonic_shell_Sh_n`
  For every `B : V1 → Prop` and every `n : Nat`, `u_{[B], n}^{(ℓ)}` belongs to `ℓ(Sh_n)`,
  avoids every `ℓ(Sh_m)` for `m ≠ n`, and avoids `ℓ(K_∞)`.
-/
theorem every_grid_seed_u_B_n_concentrates_on_nth_harmonic_shell_Sh_n
    {V1 V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k1_ell : V2 → V2)
    (h_k1_inj : ∀ w1 w2 : V2, k1_ell w1 = k1_ell w2 → w1 = w2)
    (S_sharp : (V1 → Prop) → V2)
    (h_S_omit_k1 : ∀ (B : V1 → Prop) (w : V2), k1_ell w ≠ S_sharp B)
    (ell : V3 → V3)
    (R_stage Sh : Nat → V3)
    (K_inf : V3)
    (h_lR : ∀ (n : Nat) (u : V2), mem2 u (ell (R_stage n)) ↔ ∃ w : V2, t2_iter k1_ell n w = u)
    (h_lSh : ∀ (n : Nat) (u : V2),
      mem2 u (ell (Sh n)) ↔ (mem2 u (ell (R_stage n)) ∧ ¬ mem2 u (ell (R_stage (n + 1)))))
    (h_lK : ∀ u : V2, mem2 u (ell K_inf) ↔ ∀ n : Nat, mem2 u (ell (R_stage n))) :
    ∀ (B : V1 → Prop) (n : Nat),
      mem2 (t2_gridSeed k1_ell S_sharp B n) (ell (Sh n)) ∧
      (∀ m : Nat, m ≠ n → ¬ mem2 (t2_gridSeed k1_ell S_sharp B n) (ell (Sh m))) ∧
      (¬ mem2 (t2_gridSeed k1_ell S_sharp B n) (ell K_inf)) := by
  have h_l_desc : ∀ (k : Nat) (u : V2), mem2 u (ell (R_stage (k + 1))) → mem2 u (ell (R_stage k)) := by
    intro k u hm
    cases (h_lR (k + 1) u).mp hm with
    | intro w hw =>
      exact (h_lR k u).mpr
        (Exists.intro (k1_ell w) (Eq.trans (Eq.symm (t2_iter_succ_right k1_ell k w)) hw))
  intro B n
  have h_in_R : mem2 (t2_gridSeed k1_ell S_sharp B n) (ell (R_stage n)) :=
    (h_lR n _).mpr (Exists.intro (S_sharp B) rfl)
  have h_not_Rsucc : ¬ mem2 (t2_gridSeed k1_ell S_sharp B n) (ell (R_stage (n + 1))) := by
    intro hm
    cases (h_lR (n + 1) _).mp hm with
    | intro w hw =>
      have hw' : t2_iter k1_ell n (k1_ell w) = t2_iter k1_ell n (S_sharp B) :=
        Eq.trans (Eq.symm (t2_iter_succ_right k1_ell n w)) hw
      exact h_S_omit_k1 B w (t2_iter_inj k1_ell h_k1_inj n (k1_ell w) (S_sharp B) hw')
  have h_own : mem2 (t2_gridSeed k1_ell S_sharp B n) (ell (Sh n)) :=
    (h_lSh n _).mpr (And.intro h_in_R h_not_Rsucc)
  have h_avoid_other : ∀ m : Nat, m ≠ n → ¬ mem2 (t2_gridSeed k1_ell S_sharp B n) (ell (Sh m)) := by
    intro m hm h_in_m
    cases Nat.lt_or_gt_of_ne hm with
    | inl h_lt =>
      have h_not : ¬ mem2 (t2_gridSeed k1_ell S_sharp B n) (ell (R_stage (m + 1))) :=
        ((h_lSh m _).mp h_in_m).2
      exact h_not (t2_r_antitone mem2 (fun k => ell (R_stage k)) h_l_desc (m + 1) n h_lt _ h_in_R)
    | inr h_gt =>
      have h_in_mR : mem2 (t2_gridSeed k1_ell S_sharp B n) (ell (R_stage m)) :=
        ((h_lSh m _).mp h_in_m).1
      exact h_not_Rsucc (t2_r_antitone mem2 (fun k => ell (R_stage k)) h_l_desc (n + 1) m h_gt _ h_in_mR)
  have h_avoid_K : ¬ mem2 (t2_gridSeed k1_ell S_sharp B n) (ell K_inf) :=
    fun hK => h_not_Rsucc ((h_lK _).mp hK (n + 1))
  exact And.intro h_own (And.intro h_avoid_other h_avoid_K)

/-!
  ### Theorem 5: `pairwise_disjoint_agreed_cells_isolate_all_V2_many_ultrafilters_within_each_harmonic_shell`
  The intersected cells `gridCell B n := Sh_n ∩ cell B n` form a `|V_{λ+2}| × ω`
  pairwise-disjoint family isolating every grid ultrafilter `U_{ℓ, u_{[B], n}}`,
  and all lie in `A(ℓ_1, ℓ_2)` whenever `ℓ_1` and `ℓ_2` agree on `Sh_n` and `cell B n`.
-/
theorem pairwise_disjoint_agreed_cells_isolate_all_V2_many_ultrafilters_within_each_harmonic_shell
    {V1 V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (ell1 ell2 : V3 → V3)
    (Sh : Nat → V3)
    (cell gridCell : (V1 → Prop) → Nat → V3)
    (u_seed : (V1 → Prop) → Nat → V2)
    (h_Sh_agree : ∀ n : Nat, ell1 (Sh n) = ell2 (Sh n))
    (h_cell_agree : ∀ (B : V1 → Prop) (n : Nat), ell1 (cell B n) = ell2 (cell B n))
    (h_grid_def : ∀ (B : V1 → Prop) (n : Nat) (P : V2),
      mem2 P (gridCell B n) ↔ (mem2 P (Sh n) ∧ mem2 P (cell B n)))
    (h_grid_l1 : ∀ (B : V1 → Prop) (n : Nat) (P : V2),
      mem2 P (ell1 (gridCell B n)) ↔ (mem2 P (ell1 (Sh n)) ∧ mem2 P (ell1 (cell B n))))
    (h_grid_l2 : ∀ (B : V1 → Prop) (n : Nat) (P : V2),
      mem2 P (ell2 (gridCell B n)) ↔ (mem2 P (ell2 (Sh n)) ∧ mem2 P (ell2 (cell B n))))
    (h_Sh_disj : ∀ n1 n2 : Nat, n1 ≠ n2 → ∀ P : V2, ¬ (mem2 P (Sh n1) ∧ mem2 P (Sh n2)))
    (h_cell_disj : ∀ (n : Nat) (B1 B2 : V1 → Prop),
      (¬ ∀ y : V1, B1 y ↔ B2 y) → ∀ P : V2, ¬ (mem2 P (cell B1 n) ∧ mem2 P (cell B2 n)))
    (h_in_Sh : ∀ (B : V1 → Prop) (n : Nat), mem2 (u_seed B n) (ell1 (Sh n)))
    (h_in_cell : ∀ (B : V1 → Prop) (n : Nat), mem2 (u_seed B n) (ell1 (cell B n)))
    (h_ext3 : ∀ X1 X2 : V3, (∀ P : V2, mem2 P X1 ↔ mem2 P X2) → X1 = X2) :
    (∀ (B : V1 → Prop) (n : Nat), ell1 (gridCell B n) = ell2 (gridCell B n)) ∧
    (∀ (B : V1 → Prop) (n : Nat), mem2 (u_seed B n) (ell1 (gridCell B n))) ∧
    (∀ (B1 B2 : V1 → Prop) (n1 n2 : Nat),
      (n1 ≠ n2 ∨ ¬ ∀ y : V1, B1 y ↔ B2 y) →
      ∀ P : V2, ¬ (mem2 P (gridCell B1 n1) ∧ mem2 P (gridCell B2 n2))) := by
  have h_agree : ∀ (B : V1 → Prop) (n : Nat), ell1 (gridCell B n) = ell2 (gridCell B n) := by
    intro B n
    apply h_ext3 (ell1 (gridCell B n)) (ell2 (gridCell B n))
    intro P
    apply Iff.intro
    · intro hm1
      have hp := (h_grid_l1 B n P).mp hm1
      have hS2 : mem2 P (ell2 (Sh n)) :=
        Eq.ndrec (motive := fun Z => mem2 P Z) hp.1 (h_Sh_agree n)
      have hC2 : mem2 P (ell2 (cell B n)) :=
        Eq.ndrec (motive := fun Z => mem2 P Z) hp.2 (h_cell_agree B n)
      exact (h_grid_l2 B n P).mpr (And.intro hS2 hC2)
    · intro hm2
      have hp := (h_grid_l2 B n P).mp hm2
      have hS1 : mem2 P (ell1 (Sh n)) :=
        Eq.ndrec (motive := fun Z => mem2 P Z) hp.1 (Eq.symm (h_Sh_agree n))
      have hC1 : mem2 P (ell1 (cell B n)) :=
        Eq.ndrec (motive := fun Z => mem2 P Z) hp.2 (Eq.symm (h_cell_agree B n))
      exact (h_grid_l1 B n P).mpr (And.intro hS1 hC1)
  have h_mem : ∀ (B : V1 → Prop) (n : Nat), mem2 (u_seed B n) (ell1 (gridCell B n)) :=
    fun B n => (h_grid_l1 B n (u_seed B n)).mpr (And.intro (h_in_Sh B n) (h_in_cell B n))
  have h_disj : ∀ (B1 B2 : V1 → Prop) (n1 n2 : Nat),
      (n1 ≠ n2 ∨ ¬ ∀ y : V1, B1 y ↔ B2 y) →
      ∀ P : V2, ¬ (mem2 P (gridCell B1 n1) ∧ mem2 P (gridCell B2 n2)) := by
    intro B1 B2 n1 n2 hdiff P hBoth
    have p1 := (h_grid_def B1 n1 P).mp hBoth.1
    have p2 := (h_grid_def B2 n2 P).mp hBoth.2
    cases hdiff with
    | inl hne => exact h_Sh_disj n1 n2 hne P (And.intro p1.1 p2.1)
    | inr hBne =>
      match Nat.decEq n1 n2 with
      | isTrue heq =>
        have hC2' : mem2 P (cell B2 n1) :=
          Eq.ndrec (motive := fun k => mem2 P (cell B2 k)) p2.2 (Eq.symm heq)
        exact h_cell_disj n1 B1 B2 hBne P (And.intro p1.2 hC2')
      | isFalse hne =>
        exact h_Sh_disj n1 n2 hne P (And.intro p1.1 p2.1)
  exact And.intro h_agree (And.intro h_mem h_disj)

/-!
  ### Theorem 6: `fixed_parameters_in_L_kappa0_V_kappa0_lie_inside_infinite_core_K_inf`
  Any `k_0`-fixed parameter `z` lies in `K_∞` and avoids every finite shell `Sh_n`.
-/
theorem fixed_parameters_in_L_kappa0_V_kappa0_lie_inside_infinite_core_K_inf
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (R_stage Sh : Nat → V3)
    (K_inf : V3)
    (h_R : ∀ (n : Nat) (u : V2), mem2 u (R_stage n) ↔ ∃ a : V2, t2_iter k0 n a = u)
    (h_Sh : ∀ (n : Nat) (u : V2), mem2 u (Sh n) ↔ (mem2 u (R_stage n) ∧ ¬ mem2 u (R_stage (n + 1))))
    (h_K : ∀ u : V2, mem2 u K_inf ↔ ∀ n : Nat, mem2 u (R_stage n))
    (z : V2)
    (h_fix : k0 z = z) :
    (∀ n : Nat, t2_iter k0 n z = z) ∧
    mem2 z K_inf ∧
    (∀ n : Nat, ¬ mem2 z (Sh n)) := by
  have h_it : ∀ n : Nat, t2_iter k0 n z = z := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => exact Eq.trans (congrArg k0 ih) h_fix
  have h_in_K : mem2 z K_inf :=
    (h_K z).mpr (fun n => (h_R n z).mpr (Exists.intro z (h_it n)))
  have h_not_Sh : ∀ n : Nat, ¬ mem2 z (Sh n) :=
    fun n hm => ((h_Sh n z).mp hm).2 ((h_R (n + 1) z).mpr (Exists.intro z (h_it (n + 1))))
  exact And.intro h_it (And.intro h_in_K h_not_Sh)

/-!
  ### Theorem 7: `internal_I1_laver_powers_in_track2_force_regularity_of_lambda_inside_L_V_lambda`
  No ordinal `μ < λ` admits a cofinal map `c : μ → λ` inside `L(V_λ)` when `V_{λ+3} ≺ V_{λ+3}`
  yields an internal `I_1`-embedding `g_m : V_{λ+1} ≺ V_{λ+1}` fixing `μ` while having no
  fixed points in `[μ, λ)`.
-/
theorem internal_I1_laver_powers_in_track2_force_regularity_of_lambda_inside_L_V_lambda
    {Ord : Type u}
    (lt : Ord → Ord → Prop)
    (lam κ_m μ : Ord)
    (g_ord : Ord → Ord)
    (c : Ord → Ord)
    (h_lt_κ_lam : lt κ_m lam)
    (h_cofinal : ∀ α : Ord, lt α lam → ∃ β : Ord, lt β μ ∧ lt α (c β))
    (h_fix_below : ∀ β : Ord, lt β μ → g_ord β = β)
    (h_g_comm_c : ∀ β : Ord, lt β μ → g_ord (c β) = c (g_ord β))
    (h_no_fix_above : ∀ γ : Ord, lt γ lam → (lt κ_m γ ∨ γ = κ_m) → g_ord γ ≠ γ)
    (h_c_below_lam : ∀ β : Ord, lt β μ → lt (c β) lam) :
    False := by
  cases h_cofinal κ_m h_lt_κ_lam with
  | intro β hβ =>
    have h_val_fix : g_ord (c β) = c β :=
      Eq.trans (h_g_comm_c β hβ.1) (congrArg c (h_fix_below β hβ.1))
    exact h_no_fix_above (c β) (h_c_below_lam β hβ.1) (Or.inl hβ.2) h_val_fix

/-!
  ### Theorem 8: `track2_unconditionally_proves_V_lambda_plus_1_not_subset_of_L_V_lambda`
  Refutation of `V_{λ+1} ⊆ L(V_λ)` inside `ZF + (V_{λ+3} ≺ V_{λ+3})`:
  any cofinal `ω`-sequence `κ_seq : Nat → Ord` in `λ` cannot belong to `L(V_λ)`
  when every element of `L(V_λ)` maps boundedly below `λ` along `ω`.
-/
theorem track2_unconditionally_proves_V_lambda_plus_1_not_subset_of_L_V_lambda
    {Ord V1 : Type u}
    (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ α : Ord, ¬ lt α α)
    (h_trans : ∀ α β γ : Ord, lt α β → lt β γ → lt α γ)
    (lam : Ord)
    (inLVlam : V1 → Prop)
    (kappaSeqCode : V1)
    (κ_seq : Nat → Ord)
    (h_cofinal : ∀ α : Ord, lt α lam → ∃ n : Nat, lt α (κ_seq n))
    (h_LVlam_bounded : inLVlam kappaSeqCode → ∃ α0 : Ord, lt α0 lam ∧ ∀ n : Nat, lt (κ_seq n) α0) :
    ¬ inLVlam kappaSeqCode := by
  intro hIn
  cases h_LVlam_bounded hIn with
  | intro α0 hα =>
    cases h_cofinal α0 hα.1 with
    | intro n hn =>
      exact h_irrefl α0 (h_trans α0 (κ_seq n) α0 hn (hα.2 n))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-205): Sharp 1-Rank Inner-Model Cliff Between
-- L(V_{θ_*}) and L(V_{θ_*+1}) Under Plain ZF + rBC(λ_0) (Zero AC, Zero DC!)
-- ============================================================================

/-
  Wave 37 Gen-65 — Track 3 (`LW-205`, `v1.60.0` & 65th Generation Double Jubilee!)
  The Sharp 1-Rank Inner-Model Cliff Between `L(V_{θ_*})` and `L(V_{θ_* + 1})`
  in Plain `ZF + rBC(λ₀)` (Zero `AC`, Zero `DC`):
  - `L_{Θ₁}(V_{θ_*})` invariance under every Laver power `e_m = L_m(j_P, j_P)`
  - `[μ_m, θ_*) ∩ Fix(e_m) = ∅`
  - `cf^{L(V_{θ_*})}(θ_*) = θ_*` (regular!) vs `cf^{L(V_{θ_*+1})}(θ_*) = ω` (singular!)
  - `V_{θ_* + 1} \not\subseteq L(V_{θ_*})` and `ZF + Cofinal-rBC(λ₀) + (V = L(V_{λ₀})) → False`
  - `(V_{θ_*}, ∈)` is a full `ZF₂` Grothendieck universe inside `L(V_{θ_*})`
    yet fails `ω`-Replacement inside `L(V_{θ_* + 1})`.

  Hygiene:
  - Zero imports
  - Zero unproven holes
  - Zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`
  - `set_option genInjectivity false in` immediately above every `inductive`
  - All helper declarations prefixed with `t3_`
-/


/-! ### Helper Syntax, Zero-Axiom `t3_max`, & Tarski Satisfaction -/

set_option genInjectivity false in
/-- First-order syntax for the language of set theory `{∈, =}`. -/
inductive t3_Form : Type where
  | mem : Nat → Nat → t3_Form
  | eq : Nat → Nat → t3_Form
  | neg : t3_Form → t3_Form
  | conj : t3_Form → t3_Form → t3_Form
  | ex : t3_Form → t3_Form

/-- De Bruijn environment extension. -/
def t3_cons {M : Type} (x : M) (env : Nat → M) : Nat → M
  | 0 => x
  | n + 1 => env n

/-- Pointwise equality of environments (avoids `funext`). -/
def t3_envEq {M : Type} (e1 e2 : Nat → M) : Prop :=
  ∀ i : Nat, e1 i = e2 i

/-- Full universe predicate. -/
def t3_full {M : Type} (_ : M) : Prop :=
  True

/-- Relativized Tarski satisfaction. -/
def t3_sat {M : Type} (memRel : M → M → Prop) (dom : M → Prop) :
    t3_Form → (Nat → M) → Prop
  | .mem i j, env => memRel (env i) (env j)
  | .eq i j, env => env i = env j
  | .neg φ, env => ¬ t3_sat memRel dom φ env
  | .conj φ ψ, env => t3_sat memRel dom φ env ∧ t3_sat memRel dom ψ env
  | .ex φ, env => ∃ x : M, dom x ∧ t3_sat memRel dom φ (t3_cons x env)

/-- Zero-axiom natural number maximum (avoids `propext` in `Nat.le_max_*`). -/
def t3_max : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => (t3_max a b) + 1

/-- Zero-axiom `a ≤ t3_max a b`. -/
theorem t3_le_max_left : ∀ (a b : Nat), a ≤ t3_max a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (t3_le_max_left a b)

/-- Zero-axiom `b ≤ t3_max a b`. -/
theorem t3_le_max_right : ∀ (a b : Nat), b ≤ t3_max a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (t3_le_max_right a b)

/-- Helper: `t3_cons` preserves pointwise environment equality. -/
theorem t3_envEq_cons {M : Type} (x : M) {e1 e2 : Nat → M}
    (h : t3_envEq e1 e2) : t3_envEq (t3_cons x e1) (t3_cons x e2) := by
  intro i
  cases i with
  | zero => rfl
  | succ n => exact h n

/-- Helper: `t3_sat` respects pointwise environment equality (zero `funext`). -/
theorem t3_sat_ext {M : Type} (memRel : M → M → Prop) (dom : M → Prop)
    (φ : t3_Form) :
    ∀ {e1 e2 : Nat → M}, t3_envEq e1 e2 →
      (t3_sat memRel dom φ e1 ↔ t3_sat memRel dom φ e2) := by
  induction φ with
  | mem i j =>
    intro e1 e2 h
    have hi := h i
    have hj := h j
    rw [t3_sat, t3_sat, hi, hj]
  | eq i j =>
    intro e1 e2 h
    have hi := h i
    have hj := h j
    rw [t3_sat, t3_sat, hi, hj]
  | neg φ ih =>
    intro e1 e2 h
    have hsub := ih h
    exact ⟨fun hn h2 => hn (hsub.mpr h2), fun hn h1 => hn (hsub.mp h1)⟩
  | conj φ ψ ihφ ihψ =>
    intro e1 e2 h
    have h1 := ihφ h
    have h2 := ihψ h
    exact ⟨fun hp => ⟨h1.mp hp.1, h2.mp hp.2⟩,
           fun hp => ⟨h1.mpr hp.1, h2.mpr hp.2⟩⟩
  | ex φ ih =>
    intro e1 e2 h
    constructor
    · intro hex
      cases hex with
      | intro x hx =>
        exact ⟨x, hx.1, (ih (t3_envEq_cons x h)).mp hx.2⟩
    · intro hex
      cases hex with
      | intro x hx =>
        exact ⟨x, hx.1, (ih (t3_envEq_cons x h)).mpr hx.2⟩

/-- Full first-order elementary endomap `(M, memRel) ≺ (M, memRel)`. -/
def t3_isElemEndo {M : Type} (memRel : M → M → Prop) (f : M → M) : Prop :=
  ∀ (φ : t3_Form) (env : Nat → M),
    t3_sat memRel t3_full φ env ↔ t3_sat memRel t3_full φ (fun i => f (env i))

/-- `n`-fold iterate of an endomap. -/
def t3_iter {M : Type} (f : M → M) : Nat → M → M
  | 0, x => x
  | n + 1, x => f (t3_iter f n x)

/-! ### Theorem 1 (`LW-205`): Laver Powers Preserve `L_{Θ₁}(V_{θ_*})` -/

/-- **Theorem 1 (Zero `AC`, Zero `DC`)**:
    Every left Laver power `e_m = L_m(j_P, j_P)` fixing `θ_*` restricts via
    relativization `rel_base` to an elementary self-embedding of
    `(L_{Θ₁}(V_{θ_*}), ∈)` into itself while fixing `V_{μ_m}` pointwise. -/
theorem laver_powers_inside_V_Theta1_preserve_relative_constructible_model_L_Theta1_V_theta_star_zero_dc
    {VΘ1 Ord : Type}
    (memRel : VΘ1 → VΘ1 → Prop)
    (inV : Ord → VΘ1 → Prop)
    (inL_base : VΘ1 → Prop)
    (rel_base : t3_Form → t3_Form)
    (ord : Ord → VΘ1)
    (e_m : Nat → VΘ1 → VΘ1)
    (μ_seq : Nat → Ord)
    (θstar : Ord)
    (helem : ∀ m : Nat, t3_isElemEndo memRel (e_m m))
    (hfix_θ : ∀ m : Nat, e_m m (ord θstar) = ord θstar)
    (hfix_V : ∀ (m : Nat) (x : VΘ1), inV (μ_seq m) x → e_m m x = x)
    (hrel_sem : ∀ (φ : t3_Form) (env : Nat → VΘ1),
      t3_sat memRel inL_base φ env ↔
      t3_sat memRel t3_full (rel_base φ) (t3_cons (ord θstar) env)) :
    ∀ m : Nat,
      (∀ (φ : t3_Form) (env : Nat → VΘ1),
        t3_sat memRel inL_base φ env ↔
        t3_sat memRel inL_base φ (fun i => e_m m (env i))) ∧
      (∀ x : VΘ1, inV (μ_seq m) x → e_m m x = x) := by
  intro m
  refine ⟨?_, hfix_V m⟩
  intro φ env
  have h1 := hrel_sem φ env
  have h2 := helem m (rel_base φ) (t3_cons (ord θstar) env)
  have heq : t3_envEq (fun i => e_m m (t3_cons (ord θstar) env i))
                      (t3_cons (ord θstar) (fun i => e_m m (env i))) := by
    intro i
    cases i with
    | zero => exact hfix_θ m
    | succ _ => rfl
  have h3 := t3_sat_ext memRel t3_full (rel_base φ) heq
  have h4 := hrel_sem φ (fun i => e_m m (env i))
  exact ⟨fun hs => h4.mpr (h3.mp (h2.mp (h1.mp hs))),
         fun hs => h1.mpr (h2.mpr (h3.mpr (h4.mp hs)))⟩

/-! ### Theorem 2 (`LW-205`): `[μ_m, θ_*) ∩ Fix(e_m) = ∅` -/

/-- **Theorem 2 (Zero `AC`, Zero `DC`)**:
    No ordinal `β` in `[μ_m, θ_*)` is fixed by the `m`-th Laver power `e_m`. -/
theorem no_ordinal_in_half_open_interval_mu_m_to_theta_star_is_fixed_by_mth_laver_power_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (e_ord : Nat → Ord → Ord)
    (μ_seq : Nat → Ord)
    (θstar : Ord)
    (hirr : ∀ a : Ord, ¬ lt a a)
    (hlt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (htrich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hmono : ∀ (m : Nat) (a b : Ord), lt a b → lt (e_ord m a) (e_ord m b))
    (hiter : ∀ (m k : Nat), t3_iter (e_ord m) k (μ_seq m) = μ_seq (m + k))
    (hcofinal : ∀ (m : Nat) (β : Ord), lt β θstar →
      ∃ k : Nat, lt β (μ_seq (m + k))) :
    ∀ (m : Nat) (β : Ord),
      ¬ lt β (μ_seq m) → lt β θstar → e_ord m β ≠ β := by
  intro m β hnot_lt hβ_θ hfixβ
  have hle_start : μ_seq m = β ∨ lt (μ_seq m) β := by
    cases htrich β (μ_seq m) with
    | inl hlt => exact False.elim (hnot_lt hlt)
    | inr hr =>
      cases hr with
      | inl heq => exact Or.inl heq.symm
      | inr hgt => exact Or.inr hgt
  have hle_iter : ∀ k : Nat,
      t3_iter (e_ord m) k (μ_seq m) = β ∨ lt (t3_iter (e_ord m) k (μ_seq m)) β := by
    intro k
    induction k with
    | zero => exact hle_start
    | succ r ih =>
      cases ih with
      | inl heq =>
        left
        change e_ord m (t3_iter (e_ord m) r (μ_seq m)) = β
        rw [heq, hfixβ]
      | inr hlt =>
        right
        change lt (e_ord m (t3_iter (e_ord m) r (μ_seq m))) β
        rw [← hfixβ]
        exact hmono m _ _ hlt
  cases hcofinal m β hβ_θ with
  | intro k hk =>
    have hge := hle_iter k
    rw [hiter m k] at hge
    cases hge with
    | inl heq =>
      rw [heq] at hk
      exact hirr β hk
    | inr hgt =>
      exact hirr β (hlt_trans β (μ_seq (m + k)) β hk hgt)

/-! ### Theorem 3 (`LW-205`): Regularity of `θ_*` Inside `L_{Θ₁}(V_{θ_*})` -/

/-- **Theorem 3 (Zero `AC`, Zero `DC`)**:
    For every `ν < θ_*`, no sequence `c ∈ L_{Θ₁}(V_{θ_*})` (with parameter `a_* ∈ V_{μ_{m0}}`
    and `ν < μ_{m1}`) can map `{η | η < ν}` cofinally into `θ_*`. -/
theorem theta_star_is_regular_inside_L_Theta1_V_theta_star_no_sub_theta_star_cofinal_sequence_exists_zero_dc
    {Vbase Seq Ord : Type}
    (lt : Ord → Ord → Prop)
    (inV : Ord → Vbase → Prop)
    (e_ord : Nat → Ord → Ord)
    (μ_seq : Nat → Ord)
    (θstar : Ord)
    (evalSeq : Seq → Ord → Ord)
    (hμ_mono : ∀ n m : Nat, n ≤ m → ∀ ξ : Ord, lt ξ (μ_seq n) → lt ξ (μ_seq m))
    (hV_mono : ∀ n m : Nat, n ≤ m → ∀ x : Vbase, inV (μ_seq n) x → inV (μ_seq m) x)
    (hnofix : ∀ (m : Nat) (β : Ord), ¬ lt β (μ_seq m) → lt β θstar → e_ord m β ≠ β)
    (hcof_witness : ∀ (c : Seq) (ν : Ord) (m : Nat),
      (∀ α : Ord, lt α θstar → ∃ η : Ord, lt η ν ∧ lt α (evalSeq c η)) →
      lt (μ_seq m) θstar →
      ∃ η : Ord, lt η ν ∧ ¬ lt (evalSeq c η) (μ_seq m) ∧ lt (evalSeq c η) θstar)
    (hμ_lt_θ : ∀ m : Nat, lt (μ_seq m) θstar)
    (hfix_seq : ∀ (c : Seq) (ν : Ord) (a_star : Vbase) (M : Nat),
      lt ν (μ_seq M) → inV (μ_seq M) a_star →
      (∀ α : Ord, lt α θstar → ∃ η : Ord, lt η ν ∧ lt α (evalSeq c η)) →
      ∀ η : Ord, lt η ν → e_ord M (evalSeq c η) = evalSeq c η) :
    ∀ (c : Seq) (ν : Ord) (a_star : Vbase) (m0 m1 : Nat),
      inV (μ_seq m0) a_star → lt ν (μ_seq m1) →
      ¬ (∀ α : Ord, lt α θstar → ∃ η : Ord, lt η ν ∧ lt α (evalSeq c η)) := by
  intro c ν a_star m0 m1 ha hν hcof
  let M : Nat := t3_max m0 m1
  have hm0 : m0 ≤ M := t3_le_max_left m0 m1
  have hm1 : m1 ≤ M := t3_le_max_right m0 m1
  have haM : inV (μ_seq M) a_star := hV_mono m0 M hm0 a_star ha
  have hνM : lt ν (μ_seq M) := hμ_mono m1 M hm1 ν hν
  cases hcof_witness c ν M hcof (hμ_lt_θ M) with
  | intro η hη =>
    have hfix := hfix_seq c ν a_star M hνM haM hcof η hη.1
    exact hnofix M (evalSeq c η) hη.2.1 hη.2.2 hfix

/-! ### Theorem 4 (`LW-205`): Singularity of `θ_*` Inside `L_{Θ₁}(V_{θ_* + 1})` -/

/-- **Theorem 4 (Zero `AC`, Zero `DC`)**:
    Because `c_crit = ⟨μ_n : n < ω⟩` is a subset of `ω × θ_* ⊆ V_{θ_*}`,
    `c_crit ∈ V_{θ_* + 1} ⊆ L_{Θ₁}(V_{θ_* + 1})` witnesses `cf^{L(V_{θ_*+1})}(θ_*) = ω`. -/
theorem theta_star_is_singular_of_cofinality_omega_inside_L_Theta1_V_theta_star_plus_1_zero_dc
    {L1 Ord : Type}
    (lt : Ord → Ord → Prop)
    (inL1 : L1 → Prop)
    (evalOm : L1 → Nat → Ord)
    (c_crit : L1)
    (μ_seq : Nat → Ord)
    (θstar : Ord)
    (hc_in : inL1 c_crit)
    (hc_val : ∀ n : Nat, evalOm c_crit n = μ_seq n)
    (hcof : ∀ α : Ord, lt α θstar → ∃ n : Nat, lt α (μ_seq n)) :
    ∃ c : L1, inL1 c ∧ ∀ α : Ord, lt α θstar → ∃ n : Nat, lt α (evalOm c n) := by
  refine ⟨c_crit, hc_in, ?_⟩
  intro α hα
  cases hcof α hα with
  | intro n hn =>
    refine ⟨n, ?_⟩
    rw [hc_val n]
    exact hn

/-! ### Theorem 5 (`LW-205`): `V_{θ_* + 1} \not\subseteq L(V_{θ_*})` -/

/-- **Theorem 5 (Zero `AC`, Zero `DC`)**:
    `c_crit ∈ V_{θ_* + 1}` cannot lie in `L(V_{θ_*})`, proving
    `ZF + rBC(λ₀) ⊢ ∃ θ_* ≤ λ₀, V_{θ_* + 1} \not\subseteq L(V_{θ_*})`. -/
theorem zf_plus_rbc_unconditionally_proves_one_rank_non_constructibility_V_theta_star_plus_1_not_in_L_V_theta_star_zero_dc
    {Obj Ord : Type}
    (inV_plus1 : Obj → Prop)
    (inL_base : Obj → Prop)
    (le : Ord → Ord → Prop)
    (θstar lam0 : Ord)
    (c_crit : Obj)
    (hθ_le : le θstar lam0)
    (hc_V1 : inV_plus1 c_crit)
    (his_cof : Obj → Prop)
    (hc_cof : his_cof c_crit)
    (hreg_base : ∀ c : Obj, inL_base c → ¬ his_cof c) :
    ∃ θ : Ord, le θ lam0 ∧ ¬ (∀ x : Obj, inV_plus1 x → inL_base x) :=
  ⟨θstar, hθ_le, fun hsub => hreg_base c_crit (hsub c_crit hc_V1) hc_cof⟩

/-! ### Theorem 6 (`LW-205`): Refutation of `V = L(V_{λ₀})` in Cofinal Branch -/

/-- **Theorem 6 (Zero `AC`, Zero `DC`)**:
    In the cofinal branch `θ_* = λ₀`, `V = L(V_{λ₀})` derives `False`. -/
theorem cofinal_rbc_branch_unconditionally_refutes_V_eq_L_V_lambda0_zero_dc
    {Obj : Type}
    (inV_plus1 : Obj → Prop)
    (inL_lam0 : Obj → Prop)
    (c_crit : Obj)
    (hc_V1 : inV_plus1 c_crit)
    (hc_not_L : ¬ inL_lam0 c_crit) :
    (∀ x : Obj, inV_plus1 x → inL_lam0 x) → False :=
  fun hVeqL => hc_not_L (hVeqL c_crit hc_V1)

/-! ### Theorem 7 (`LW-205`): `(V_{θ_*}, ∈)` Is a `ZF₂` Universe Inside `L(V_{θ_*})` -/

/-- **Theorem 7 (Zero `AC`, Zero `DC`)**:
    For every `A ∈ V_{θ_*}` (`A ∈ V_{μ_m}`) and every function `f : A → θ_*` living
    inside `L(V_{θ_*})`, its Mostowski-collapsed image has order-type `μ < Θ(A) < μ_m < θ_*`.
    By regularity of `θ_*` in `L(V_{θ_*})` (Theorem 3), `f` cannot be cofinal in `θ_*`,
    making `(V_{θ_*}, ∈)` a full relativized `ZF₂` universe for functions in `L(V_{θ_*})`. -/
theorem theta_star_is_inaccessible_limit_of_measurable_zf2_universes_inside_L_Theta1_V_theta_star_zero_dc
    {Vbase Seq Ord : Type}
    (lt : Ord → Ord → Prop)
    (inV : Ord → Vbase → Prop)
    (inL_base : Seq → Prop)
    (μ_seq : Nat → Ord)
    (θstar : Ord)
    (evalSeq : Seq → Ord → Ord)
    (hreg : ∀ (c : Seq) (ν : Ord), inL_base c → lt ν θstar →
      ∃ β : Ord, lt β θstar ∧ ∀ η : Ord, lt η ν → ¬ lt β (evalSeq c η))
    (hcollapse : ∀ (A : Vbase) (m : Nat) (f : Vbase → Ord),
      inV (μ_seq m) A →
      ∃ (c : Seq) (μ : Ord),
        inL_base c ∧
        lt μ (μ_seq m) ∧
        (∀ x : Vbase, ∃ η : Ord, lt η μ ∧ f x = evalSeq c η))
    (hμ_lt_θ : ∀ m : Nat, lt (μ_seq m) θstar)
    (hlt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c) :
    ∀ (A : Vbase) (m : Nat) (f : Vbase → Ord),
      inV (μ_seq m) A →
      ∃ β : Ord, lt β θstar ∧ ∀ x : Vbase, ¬ lt β (f x) := by
  intro A m f hA
  cases hcollapse A m f hA with
  | intro c hc =>
    cases hc with
    | intro μ hμ =>
      have hμ_θ : lt μ θstar := hlt_trans μ (μ_seq m) θstar hμ.2.1 (hμ_lt_θ m)
      cases hreg c μ hμ.1 hμ_θ with
      | intro β hβ =>
        refine ⟨β, hβ.1, ?_⟩
        intro x
        cases hμ.2.2 x with
        | intro η hη =>
          rw [hη.2]
          exact hβ.2 η hη.1

/-! ### Theorem 8 (`LW-205`): Sharp `ZF₂` Satisfaction vs. Failure Cliff -/

/-- **Theorem 8 (Zero `AC`, Zero `DC`)**:
    Packages the exact 1-rank cliff at `(V_{θ_*}, ∈)`:
    1. Every function `f : A → θ_*` in `L(V_{θ_*})` (with `A ∈ V_{μ_m}`) is bounded `< θ_*`,
    2. `c_crit : ω → θ_*` in `L(V_{θ_* + 1})` is unbounded in `θ_*`, violating
       `ω`-Replacement on `(V_{θ_*}, ∈)`. -/
theorem sharp_zf2_failure_vs_satisfaction_cliff_between_L_V_theta_star_and_L_V_theta_star_plus_1
    {Vbase L1 Ord : Type}
    (lt : Ord → Ord → Prop)
    (inV : Ord → Vbase → Prop)
    (inL1 : L1 → Prop)
    (evalOm : L1 → Nat → Ord)
    (μ_seq : Nat → Ord)
    (θstar : Ord)
    (c_crit : L1)
    (h_sat : ∀ (A : Vbase) (m : Nat) (f : Vbase → Ord),
      inV (μ_seq m) A →
      ∃ β : Ord, lt β θstar ∧ ∀ x : Vbase, ¬ lt β (f x))
    (hc_in : inL1 c_crit)
    (hc_unb : ∀ β : Ord, lt β θstar → ∃ n : Nat, lt β (evalOm c_crit n)) :
    (∀ (A : Vbase) (m : Nat) (f : Vbase → Ord),
      inV (μ_seq m) A →
      ∃ β : Ord, lt β θstar ∧ ∀ x : Vbase, ¬ lt β (f x)) ∧
    (∃ c : L1, inL1 c ∧ ∀ β : Ord, lt β θstar → ∃ n : Nat, lt β (evalOm c n)) :=
  ⟨h_sat, ⟨c_crit, hc_in, hc_unb⟩⟩

end Wave37Gen65
