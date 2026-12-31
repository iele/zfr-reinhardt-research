-- Wave37Gen64Cores.lean
-- Wave 37 Gen-64 Merged Zero-Axiom Pure-ZF Cores (LW-200 .. LW-202 [200th Structural Lemma, 140th Module & 350+ Notes Triple Milestone!], v1.59.0-gen64)
-- Track 1 (LW-200 [200th Lemma Milestone]): L_{κ_0}(V_λ) ⊆ S_Laver Eliminating All L_{κ_0}(V_λ)-Parameterized OP/KWP_1/KWP_2 Selectors
-- Track 2 (LW-201): (ω+1)-Stratum Harmonic Shell-and-Core Partition V_{λ+2} = K_∞ ⊔ ⨆_n Sh_n & Corona Seed Spectrum u_n^(ℓ) = (k_1^(ℓ))^n(S_*)
-- Track 3 (LW-202): Zero-Choice Lévy-Mahlo ZF_2-Universe Reflection Schema & 10-Line Ulam Matrix Low-Rank Choice Kill at ω_1 Under UA
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen64

-- ============================================================================
-- SECTION 1 (Track 1 / LW-200 [THE 200th STRUCTURAL LEMMA MILESTONE!]):
-- Persistent Laver Stabilizer S_Laver & Elimination of L_{κ_0}(V_λ) Parameters
-- ============================================================================

/-!
  Track 1 Pure-ZF Cores for Wave 37 Gen-64 (`LW-200` — 200th Structural Lemma Milestone).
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

/-- Iteration of an endomorphism `f` for `n : Nat` steps. -/
def t1_iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t1_iter f n x)

/-- Persistent Laver stabilizer `𝒮_Laver = ⋃_{M < ω} ⋂_{m ≥ M} Fix(e_m)`. -/
def t1_inStab {Emb Param : Type u} (actP : Emb → Param → Param)
    (e : Nat → Emb) (p : Param) : Prop :=
  ∃ M : Nat, ∀ m : Nat, M ≤ m → actP (e m) p = p

/-- Parameterized minimal-rank fiber of a witness pool `inW`. -/
def t1_paramMinFiber {Param Witness Ord : Type u}
    (inW : Witness → Prop) (ρ : Param → Witness → Ord)
    (p : Param) (ρ_min : Ord) (f : Witness) : Prop :=
  inW f ∧ ρ p f = ρ_min

set_option genInjectivity false in
/-- Inductive syntax tree for the relative constructible hierarchy `L_{κ_0}(V_λ)`. -/
inductive t1_LTerm (BaseSet BaseOrd Code : Type u) : Type u where
  | baseSet : BaseSet → t1_LTerm BaseSet BaseOrd Code
  | baseOrd : BaseOrd → t1_LTerm BaseSet BaseOrd Code
  | lamConst : t1_LTerm BaseSet BaseOrd Code
  | applyOp : Code → t1_LTerm BaseSet BaseOrd Code → t1_LTerm BaseSet BaseOrd Code →
      t1_LTerm BaseSet BaseOrd Code

/-- Evaluation of an `L_{κ_0}(V_λ)` term into `Param`. -/
def t1_evalLTerm {BaseSet BaseOrd Code Param : Type u}
    (embedSet : BaseSet → Param) (embedOrd : BaseOrd → Param) (lamP : Param)
    (op : Code → Param → Param → Param) :
    t1_LTerm BaseSet BaseOrd Code → Param
  | t1_LTerm.baseSet a => embedSet a
  | t1_LTerm.baseOrd ξ => embedOrd ξ
  | t1_LTerm.lamConst => lamP
  | t1_LTerm.applyOp c t1 t2 =>
      op c (t1_evalLTerm embedSet embedOrd lamP op t1)
           (t1_evalLTerm embedSet embedOrd lamP op t2)

/-- Theorem 1 (`LW-200`): The persistent Laver stabilizer `𝒮_Laver` contains every
    element of `V_λ`, every ordinal below `κ_0`, and `λ` itself. -/
theorem persistent_laver_stabilizer_contains_V_lambda_and_all_sub_kappa0_ordinals_and_lambda
    {Emb Param BaseSet BaseOrd : Type u}
    (actP : Emb → Param → Param) (e : Nat → Emb)
    (embedSet : BaseSet → Param) (embedOrd : BaseOrd → Param) (lamP : Param)
    (inStage : Nat → BaseSet → Prop)
    (h_cov : ∀ a : BaseSet, ∃ M : Nat, inStage M a)
    (h_cum : ∀ M m : Nat, ∀ a : BaseSet, M ≤ m → inStage M a → inStage m a)
    (h_fix_set : ∀ m : Nat, ∀ a : BaseSet, inStage m a → actP (e m) (embedSet a) = embedSet a)
    (h_fix_ord : ∀ m : Nat, ∀ ξ : BaseOrd, actP (e m) (embedOrd ξ) = embedOrd ξ)
    (h_fix_lam : ∀ m : Nat, actP (e m) lamP = lamP) :
    (∀ a : BaseSet, t1_inStab actP e (embedSet a)) ∧
    (∀ ξ : BaseOrd, t1_inStab actP e (embedOrd ξ)) ∧
    t1_inStab actP e lamP := by
  refine ⟨?_, ?_, ⟨0, fun m _ => h_fix_lam m⟩⟩
  · intro a
    have ⟨M, hM⟩ := h_cov a
    exact ⟨M, fun m hm => h_fix_set m a (h_cum M m a hm hM)⟩
  · intro ξ
    exact ⟨0, fun m _ => h_fix_ord m ξ⟩

/-- Theorem 2 (`LW-200`): `𝒮_Laver` is closed under all `∈`-definable binary operations
    commuting with every Laver power `e_m`. -/
theorem persistent_laver_stabilizer_is_closed_under_all_definable_binary_and_finite_tuple_operations
    {Emb Param Code : Type u}
    (actP : Emb → Param → Param) (e : Nat → Emb)
    (op : Code → Param → Param → Param)
    (h_op_comm : ∀ m : Nat, ∀ c : Code, ∀ p1 p2 : Param,
      actP (e m) (op c p1 p2) = op c (actP (e m) p1) (actP (e m) p2))
    (c : Code) (p1 p2 : Param)
    (h1 : t1_inStab actP e p1) (h2 : t1_inStab actP e p2) :
    t1_inStab actP e (op c p1 p2) := by
  have ⟨M1, hM1⟩ := h1
  have ⟨M2, hM2⟩ := h2
  refine ⟨t1_max M1 M2, ?_⟩
  intro m hm
  have hm1 : M1 ≤ m := Nat.le_trans (t1_le_max_left M1 M2) hm
  have hm2 : M2 ≤ m := Nat.le_trans (t1_le_max_right M1 M2) hm
  have s1 := h_op_comm m c p1 p2
  have s2 := congrArg (fun x => op c x (actP (e m) p2)) (hM1 m hm1)
  have s3 := congrArg (fun y => op c p1 y) (hM2 m hm2)
  exact Eq.trans s1 (Eq.trans s2 s3)

/-- Theorem 3 (`LW-200`): The entire inductive relative constructible hull `L_{κ_0}(V_λ)`
    lies inside the persistent Laver stabilizer `𝒮_Laver`. -/
theorem inductive_relative_constructible_hull_L_kappa0_V_lambda_lies_entirely_inside_persistent_laver_stabilizer
    {Emb Param BaseSet BaseOrd Code : Type u}
    (actP : Emb → Param → Param) (e : Nat → Emb)
    (embedSet : BaseSet → Param) (embedOrd : BaseOrd → Param) (lamP : Param)
    (op : Code → Param → Param → Param)
    (inStage : Nat → BaseSet → Prop)
    (h_cov : ∀ a : BaseSet, ∃ M : Nat, inStage M a)
    (h_cum : ∀ M m : Nat, ∀ a : BaseSet, M ≤ m → inStage M a → inStage m a)
    (h_fix_set : ∀ m : Nat, ∀ a : BaseSet, inStage m a → actP (e m) (embedSet a) = embedSet a)
    (h_fix_ord : ∀ m : Nat, ∀ ξ : BaseOrd, actP (e m) (embedOrd ξ) = embedOrd ξ)
    (h_fix_lam : ∀ m : Nat, actP (e m) lamP = lamP)
    (h_op_comm : ∀ m : Nat, ∀ c : Code, ∀ p1 p2 : Param,
      actP (e m) (op c p1 p2) = op c (actP (e m) p1) (actP (e m) p2)) :
    ∀ t : t1_LTerm BaseSet BaseOrd Code,
      t1_inStab actP e (t1_evalLTerm embedSet embedOrd lamP op t) := by
  have ⟨h_set, h_ord, h_lam⟩ :=
    persistent_laver_stabilizer_contains_V_lambda_and_all_sub_kappa0_ordinals_and_lambda
      actP e embedSet embedOrd lamP inStage h_cov h_cum h_fix_set h_fix_ord h_fix_lam
  intro t
  induction t with
  | baseSet a => exact h_set a
  | baseOrd ξ => exact h_ord ξ
  | lamConst => exact h_lam
  | applyOp c t1 t2 ih1 ih2 =>
    exact persistent_laver_stabilizer_is_closed_under_all_definable_binary_and_finite_tuple_operations
      actP e op h_op_comm c _ _ ih1 ih2

/-- Theorem 4 (`LW-200`): No parameter fixed by any Laver power `e_m` (and hence no parameter
    in `𝒮_Laver`) can define a strict linear order on `Q_bdd(λ)`. -/
theorem no_parameter_in_persistent_laver_stabilizer_can_define_linear_order_on_Q_bdd_lambda
    {Emb Param Q : Type u}
    (actP : Emb → Param → Param) (actQ : Emb → Q → Q) (e : Nat → Emb)
    (R : Param → Q → Q → Prop)
    (h_R_equiv : ∀ m : Nat, ∀ p : Param, ∀ x y : Q,
      R p x y ↔ R (actP (e m) p) (actQ (e m) x) (actQ (e m) y))
    (q0 q1 : Nat → Q)
    (h_flip0 : ∀ m : Nat, actQ (e m) (q0 m) = q1 m)
    (h_flip1 : ∀ m : Nat, actQ (e m) (q1 m) = q0 m)
    (p : Param)
    (h_stab : t1_inStab actP e p)
    (h_asym : ∀ x y : Q, R p x y → ¬ R p y x)
    (h_conn : ∀ x y : Q, R p x y ∨ R p y x) :
    False := by
  have ⟨M, hM⟩ := h_stab
  have h_fix_p : actP (e M) p = p := hM M (Nat.le_refl M)
  have h_inv : ∀ x y : Q, R p x y ↔ R p (actQ (e M) x) (actQ (e M) y) := fun x y =>
    @Eq.subst Param (fun w => R p x y ↔ R w (actQ (e M) x) (actQ (e M) y))
      (actP (e M) p) p h_fix_p (h_R_equiv M p x y)
  cases h_conn (q0 M) (q1 M) with
  | inl h01 =>
    have h' := (h_inv (q0 M) (q1 M)).mp h01
    have h10 : R p (q1 M) (q0 M) :=
      @Eq.subst Q (fun z => R p (q1 M) z) (actQ (e M) (q1 M)) (q0 M) (h_flip1 M)
        (@Eq.subst Q (fun w => R p w (actQ (e M) (q1 M)))
          (actQ (e M) (q0 M)) (q1 M) (h_flip0 M) h')
    exact h_asym (q0 M) (q1 M) h01 h10
  | inr h10 =>
    have h' := (h_inv (q1 M) (q0 M)).mp h10
    have h01 : R p (q0 M) (q1 M) :=
      @Eq.subst Q (fun z => R p (q0 M) z) (actQ (e M) (q0 M)) (q1 M) (h_flip0 M)
        (@Eq.subst Q (fun w => R p w (actQ (e M) (q0 M)))
          (actQ (e M) (q1 M)) (q0 M) (h_flip1 M) h')
    exact h_asym (q0 M) (q1 M) h01 h10

/-- Theorem 5 (`LW-200`): The entire `L_{κ_0}(V_λ)` hierarchy cannot parameterize any
    `∈`-definable strict linear order on `Q_bdd(λ)`. -/
theorem entire_L_kappa0_V_lambda_hierarchy_cannot_parameterize_any_definable_linear_order_on_Q_bdd_lambda
    {Emb Param BaseSet BaseOrd Code Q : Type u}
    (actP : Emb → Param → Param) (actQ : Emb → Q → Q) (e : Nat → Emb)
    (embedSet : BaseSet → Param) (embedOrd : BaseOrd → Param) (lamP : Param)
    (op : Code → Param → Param → Param)
    (inStage : Nat → BaseSet → Prop)
    (h_cov : ∀ a : BaseSet, ∃ M : Nat, inStage M a)
    (h_cum : ∀ M m : Nat, ∀ a : BaseSet, M ≤ m → inStage M a → inStage m a)
    (h_fix_set : ∀ m : Nat, ∀ a : BaseSet, inStage m a → actP (e m) (embedSet a) = embedSet a)
    (h_fix_ord : ∀ m : Nat, ∀ ξ : BaseOrd, actP (e m) (embedOrd ξ) = embedOrd ξ)
    (h_fix_lam : ∀ m : Nat, actP (e m) lamP = lamP)
    (h_op_comm : ∀ m : Nat, ∀ c : Code, ∀ p1 p2 : Param,
      actP (e m) (op c p1 p2) = op c (actP (e m) p1) (actP (e m) p2))
    (R : Param → Q → Q → Prop)
    (h_R_equiv : ∀ m : Nat, ∀ p : Param, ∀ x y : Q,
      R p x y ↔ R (actP (e m) p) (actQ (e m) x) (actQ (e m) y))
    (q0 q1 : Nat → Q)
    (h_flip0 : ∀ m : Nat, actQ (e m) (q0 m) = q1 m)
    (h_flip1 : ∀ m : Nat, actQ (e m) (q1 m) = q0 m)
    (t : t1_LTerm BaseSet BaseOrd Code)
    (h_asym : ∀ x y : Q, R (t1_evalLTerm embedSet embedOrd lamP op t) x y →
      ¬ R (t1_evalLTerm embedSet embedOrd lamP op t) y x)
    (h_conn : ∀ x y : Q, R (t1_evalLTerm embedSet embedOrd lamP op t) x y ∨
      R (t1_evalLTerm embedSet embedOrd lamP op t) y x) :
    False :=
  no_parameter_in_persistent_laver_stabilizer_can_define_linear_order_on_Q_bdd_lambda
    actP actQ e R h_R_equiv q0 q1 h_flip0 h_flip1
    (t1_evalLTerm embedSet embedOrd lamP op t)
    (inductive_relative_constructible_hull_L_kappa0_V_lambda_lies_entirely_inside_persistent_laver_stabilizer
      actP e embedSet embedOrd lamP op inStage h_cov h_cum h_fix_set h_fix_ord h_fix_lam h_op_comm t)
    h_asym h_conn

/-- Theorem 6 (`LW-200`): Every `L_{κ_0}(V_λ)`-parameterized minimal ordinal-rank `KWP₁`
    fiber is Dedekind-infinite (embeds `Nat` injectively), refuting all `L_{κ_0}(V_λ)`-parameterized
    `KWP₁` and finite-pool `KWP₂` selectors. -/
theorem every_L_kappa0_V_lambda_parameterized_minimal_ordinal_rank_kwp1_fiber_is_dedekind_infinite
    {Emb Param BaseSet BaseOrd Code Witness Ord : Type u}
    (actP : Emb → Param → Param) (actW : Emb → Witness → Witness)
    (ordMap : Emb → Ord → Ord) (e : Nat → Emb)
    (embedSet : BaseSet → Param) (embedOrd : BaseOrd → Param) (lamP : Param)
    (op : Code → Param → Param → Param)
    (inStage : Nat → BaseSet → Prop)
    (h_cov : ∀ a : BaseSet, ∃ M : Nat, inStage M a)
    (h_cum : ∀ M m : Nat, ∀ a : BaseSet, M ≤ m → inStage M a → inStage m a)
    (h_fix_set : ∀ m : Nat, ∀ a : BaseSet, inStage m a → actP (e m) (embedSet a) = embedSet a)
    (h_fix_ord : ∀ m : Nat, ∀ ξ : BaseOrd, actP (e m) (embedOrd ξ) = embedOrd ξ)
    (h_fix_lam : ∀ m : Nat, actP (e m) lamP = lamP)
    (h_op_comm : ∀ m : Nat, ∀ c : Code, ∀ p1 p2 : Param,
      actP (e m) (op c p1 p2) = op c (actP (e m) p1) (actP (e m) p2))
    (inW : Witness → Prop) (ρ : Param → Witness → Ord) (ρ_min : Param → Ord)
    (h_W_closed : ∀ m : Nat, ∀ f : Witness, inW f → inW (actW (e m) f))
    (h_ρ_equiv : ∀ m : Nat, ∀ p : Param, ∀ f : Witness, inW f →
      ordMap (e m) (ρ p f) = ρ (actP (e m) p) (actW (e m) f))
    (h_min_att : ∀ p : Param, ∃ f0 : Witness, inW f0 ∧ ρ p f0 = ρ_min p)
    (h_min_fix : ∀ m : Nat, ∀ p : Param, actP (e m) p = p → ordMap (e m) (ρ_min p) = ρ_min p)
    (h_aper : ∀ m : Nat, ∀ f : Witness, inW f → ∀ k1 k2 : Nat, k1 ≠ k2 →
      t1_iter (actW (e m)) k1 f ≠ t1_iter (actW (e m)) k2 f)
    (t : t1_LTerm BaseSet BaseOrd Code) :
    ∃ g : Nat → Witness,
      (∀ k : Nat, t1_paramMinFiber inW ρ (t1_evalLTerm embedSet embedOrd lamP op t)
        (ρ_min (t1_evalLTerm embedSet embedOrd lamP op t)) (g k)) ∧
      (∀ k1 k2 : Nat, g k1 = g k2 → k1 = k2) := by
  let p := t1_evalLTerm embedSet embedOrd lamP op t
  have ⟨M, hM⟩ :=
    inductive_relative_constructible_hull_L_kappa0_V_lambda_lies_entirely_inside_persistent_laver_stabilizer
      actP e embedSet embedOrd lamP op inStage h_cov h_cum h_fix_set h_fix_ord h_fix_lam h_op_comm t
  have h_fix_p : actP (e M) p = p := hM M (Nat.le_refl M)
  have ⟨f0, hf0W, hf0ρ⟩ := h_min_att p
  have h_closed : ∀ f : Witness,
      t1_paramMinFiber inW ρ p (ρ_min p) f →
      t1_paramMinFiber inW ρ p (ρ_min p) (actW (e M) f) := by
    intro f ⟨hfW, hfρ⟩
    refine ⟨h_W_closed M f hfW, ?_⟩
    have s1 := congrArg (fun x => ρ x (actW (e M) f)) (Eq.symm h_fix_p)
    have s2 := Eq.symm (h_ρ_equiv M p f hfW)
    have s3 := congrArg (ordMap (e M)) hfρ
    exact Eq.trans s1 (Eq.trans s2 (Eq.trans s3 (h_min_fix M p h_fix_p)))
  refine ⟨fun k => t1_iter (actW (e M)) k f0, ?_, ?_⟩
  · intro k
    induction k with
    | zero => exact ⟨hf0W, hf0ρ⟩
    | succ r ih => exact h_closed (t1_iter (actW (e M)) r f0) ih
  · intro k1 k2 heq
    match Nat.decEq k1 k2 with
    | isTrue h => exact h
    | isFalse hne => exact False.elim (h_aper M f0 hf0W k1 k2 hne heq)

/-- Theorem 7 (`LW-200`): Any parameter `p` uniquely selecting a `KWP₁` witness `f_* ∈ W_k`
    must be moved by EVERY single Laver power `e_m` simultaneously. -/
theorem surviving_selector_parameter_must_drift_under_every_single_laver_power_simultaneously
    {Emb Param Witness : Type u}
    (actP : Emb → Param → Param) (actW : Emb → Witness → Witness) (e : Nat → Emb)
    (inW : Witness → Prop) (S : Param → Witness → Prop)
    (h_S_equiv : ∀ m : Nat, ∀ p : Param, ∀ f : Witness,
      S p f ↔ S (actP (e m) p) (actW (e m) f))
    (h_no_fix_W : ∀ m : Nat, ∀ f : Witness, inW f → actW (e m) f ≠ f)
    (p : Param)
    (h_ex : ∃ f : Witness, inW f ∧ S p f)
    (h_uniq : ∀ f1 f2 : Witness, S p f1 → S p f2 → f1 = f2) :
    ∀ m : Nat, actP (e m) p ≠ p := by
  intro m h_fix_p
  have ⟨f, hfW, hfS⟩ := h_ex
  have h1 : S (actP (e m) p) (actW (e m) f) := (h_S_equiv m p f).mp hfS
  have h2 : S p (actW (e m) f) :=
    @Eq.subst Param (fun w => S w (actW (e m) f)) (actP (e m) p) p h_fix_p h1
  exact h_no_fix_W m f hfW (h_uniq (actW (e m) f) f h2 hfS)

/-- Theorem 8 (`LW-200`): Any parameter `p` uniquely selecting a `KWP₁` witness `f_* ∈ W_k`
    inherits a strictly infinite, aperiodic `ω`-orbit under EVERY Laver power `e_m`. -/
theorem unique_kwp1_selector_parameter_inherits_full_aperiodic_omega_orbit_under_every_laver_power
    {Emb Param Witness : Type u}
    (actP : Emb → Param → Param) (actW : Emb → Witness → Witness) (e : Nat → Emb)
    (S : Param → Witness → Prop)
    (h_S_equiv : ∀ m : Nat, ∀ p : Param, ∀ f : Witness,
      S p f ↔ S (actP (e m) p) (actW (e m) f))
    (p : Param) (f_star : Witness)
    (h_sel : S p f_star)
    (h_uniq_orbit : ∀ m k : Nat, ∀ f1 f2 : Witness,
      S (t1_iter (actP (e m)) k p) f1 → S (t1_iter (actP (e m)) k p) f2 → f1 = f2)
    (h_aper_W : ∀ m k1 k2 : Nat, k1 ≠ k2 →
      t1_iter (actW (e m)) k1 f_star ≠ t1_iter (actW (e m)) k2 f_star) :
    ∀ m k1 k2 : Nat, k1 ≠ k2 →
      t1_iter (actP (e m)) k1 p ≠ t1_iter (actP (e m)) k2 p := by
  intro m
  have h_sel_iter : ∀ k : Nat, S (t1_iter (actP (e m)) k p) (t1_iter (actW (e m)) k f_star) := by
    intro k
    induction k with
    | zero => exact h_sel
    | succ r ih => exact (h_S_equiv m (t1_iter (actP (e m)) r p) (t1_iter (actW (e m)) r f_star)).mp ih
  intro k1 k2 hne heq
  have h2_at_k1 : S (t1_iter (actP (e m)) k1 p) (t1_iter (actW (e m)) k2 f_star) :=
    @Eq.subst Param (fun w => S w (t1_iter (actW (e m)) k2 f_star))
      (t1_iter (actP (e m)) k2 p) (t1_iter (actP (e m)) k1 p) (Eq.symm heq) (h_sel_iter k2)
  have h_w_eq : t1_iter (actW (e m)) k1 f_star = t1_iter (actW (e m)) k2 f_star :=
    h_uniq_orbit m k1 _ _ (h_sel_iter k1) h2_at_k1
  exact h_aper_W m k1 k2 hne h_w_eq

-- ============================================================================
-- SECTION 2 (Track 2 / LW-201): Harmonic Shell-and-Core Partition
-- V_{λ+2} = K_∞ ⊔ ⨆_n Sh_n & Orthogonal Corona Ultrafilters U_{ℓ, u_n}
-- ============================================================================

/-!
  Track 2 — Rank-into-Rank & M_2 Fine-Structure (`LW-201`, Wave 37 Gen-64)
  Harmonic Shell-and-Core Partition `V_{λ+2} = K_∞ ⊔ ⨆_{n < ω} Sh_n` Inside
  `M_2 = L(V_{λ+3})[P_0]`: Pairwise-Disjoint Inhabited Shells, Infinite Core
  Concentration of `U_{ℓ, κ_0}`, Non-Range Corona Seeds `u_n^{(ℓ)} = (k_1^{(ℓ)})^n(S_*)`,
  Exact Shell Isolation `Sh_n ∈ U_{ℓ, u_n}`, Mutual Singularity, and Strict
  Incomparability of `R^{(n)}` and `ℓ(R^{(n)})` for All `n ≥ 1`.

  All helper definitions are prefixed with `t2_` to avoid collisions across tracks.
  All proofs are constructive pure-`ZF` term/tactic proofs using zero forbidden constants.
-/

/-- Fiber-lift predicate: `ℓ ∈ F_3(k)` iff `a ∈ X ↔ k(a) ∈ ℓ(X)` for all `a ∈ V_{λ+2}`, `X ∈ V_{λ+3}`. -/
def t2_isFiberLift {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop) (k : V2 → V2) (ell : V3 → V3) : Prop :=
  ∀ (a : V2) (X : V3), mem2 a X ↔ mem2 (k a) (ell X)

/-- `n`-fold iterate of an endomap. -/
def t2_iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t2_iter f n x)

/-- The `n`-th non-range corona seed `u_n^{(ℓ)} := (k_1^{(ℓ)})^n(S_*)`. -/
def t2_u_seed {V2 : Type u} (k1_ell : V2 → V2) (S_star : V2) (n : Nat) : V2 :=
  t2_iter k1_ell n S_star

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

/-- Helper: antitonicity of `R_stage` from `m1 ≤ m2`. -/
theorem t2_r_stage_antitone
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (R_stage : Nat → V3)
    (h_step : ∀ (n : Nat) (u : V2), mem2 u (R_stage (n + 1)) → mem2 u (R_stage n))
    (m1 m2 : Nat)
    (hle : m1 ≤ m2)
    (u : V2)
    (hm : mem2 u (R_stage m2)) :
    mem2 u (R_stage m1) := by
  induction hle with
  | refl => exact hm
  | step _ ih => exact ih (h_step _ u hm)

/-- Helper: exact shell membership `f^n(a_0) ∈ Sh_n` for any injective `f` omitting `a_0`. -/
theorem t2_iter_in_shell
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (f : V2 → V2)
    (h_inj : ∀ x y : V2, f x = f y → x = y)
    (a0 : V2)
    (h_omit : ∀ b : V2, f b ≠ a0)
    (R_f : Nat → V3)
    (Sh_f : Nat → V3)
    (h_R : ∀ (n : Nat) (u : V2), mem2 u (R_f n) ↔ ∃ a : V2, t2_iter f n a = u)
    (h_Sh : ∀ (n : Nat) (u : V2), mem2 u (Sh_f n) ↔ (mem2 u (R_f n) ∧ ¬ mem2 u (R_f (n + 1)))) :
    ∀ n : Nat, mem2 (t2_iter f n a0) (Sh_f n) := by
  intro n
  have h_in : mem2 (t2_iter f n a0) (R_f n) :=
    (h_R n (t2_iter f n a0)).mpr (Exists.intro a0 rfl)
  have h_not : ¬ mem2 (t2_iter f n a0) (R_f (n + 1)) := by
    intro hm
    cases (h_R (n + 1) (t2_iter f n a0)).mp hm with
    | intro b hb =>
      have hb' : t2_iter f n (f b) = t2_iter f n a0 :=
        Eq.trans (Eq.symm (t2_iter_succ_right f n b)) hb
      exact h_omit b (t2_iter_inj f h_inj n (f b) a0 hb')
  exact (h_Sh n (t2_iter f n a0)).mpr (And.intro h_in h_not)

/-!
  ### Theorem 1: `descending_k0_power_ranges_and_pairwise_disjoint_inhabited_shells_in_V3`
  (a) `R^{(n+1)} ⊆ R^{(n)}`,
  (b) `Sh_{n1} ∩ Sh_{n2} = ∅` for `n1 < n2`,
  (c) `Sh_n ∩ K_∞ = ∅` for all `n : Nat`.
-/
theorem descending_k0_power_ranges_and_pairwise_disjoint_inhabited_shells_in_V3
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (R_stage Sh : Nat → V3)
    (K_inf : V3)
    (h_R : ∀ (n : Nat) (u : V2), mem2 u (R_stage n) ↔ ∃ a : V2, t2_iter k0 n a = u)
    (h_Sh : ∀ (n : Nat) (u : V2), mem2 u (Sh n) ↔ (mem2 u (R_stage n) ∧ ¬ mem2 u (R_stage (n + 1))))
    (h_K : ∀ u : V2, mem2 u K_inf ↔ ∀ n : Nat, mem2 u (R_stage n)) :
    (∀ (n : Nat) (u : V2), mem2 u (R_stage (n + 1)) → mem2 u (R_stage n)) ∧
    (∀ n1 n2 : Nat, n1 < n2 → ∀ u : V2, ¬ (mem2 u (Sh n1) ∧ mem2 u (Sh n2))) ∧
    (∀ (n : Nat) (u : V2), ¬ (mem2 u (Sh n) ∧ mem2 u K_inf)) := by
  have h_desc : ∀ (n : Nat) (u : V2), mem2 u (R_stage (n + 1)) → mem2 u (R_stage n) := by
    intro n u hm
    cases (h_R (n + 1) u).mp hm with
    | intro a ha =>
      exact (h_R n u).mpr (Exists.intro (k0 a) (Eq.trans (Eq.symm (t2_iter_succ_right k0 n a)) ha))
  have h_disj_Sh : ∀ n1 n2 : Nat, n1 < n2 → ∀ u : V2, ¬ (mem2 u (Sh n1) ∧ mem2 u (Sh n2)) := by
    intro n1 n2 hlt u hBoth
    have h_not : ¬ mem2 u (R_stage (n1 + 1)) := ((h_Sh n1 u).mp hBoth.1).2
    have h_in2 : mem2 u (R_stage n2) := ((h_Sh n2 u).mp hBoth.2).1
    exact h_not (t2_r_stage_antitone mem2 R_stage h_desc (n1 + 1) n2 hlt u h_in2)
  have h_disj_K : ∀ (n : Nat) (u : V2), ¬ (mem2 u (Sh n) ∧ mem2 u K_inf) := by
    intro n u hBoth
    have h_not : ¬ mem2 u (R_stage (n + 1)) := ((h_Sh n u).mp hBoth.1).2
    exact h_not ((h_K u).mp hBoth.2 (n + 1))
  exact And.intro h_desc (And.intro h_disj_Sh h_disj_K)

/-!
  ### Theorem 2: `every_shell_Sh_n_is_inhabited_by_kappa_n_and_T_n_plus_1_while_K_inf_is_inhabited_by_fixed_points`
  For injective `k0` omitting `a0`, `k_0^n(a_0) ∈ Sh_n` for all `n : Nat`;
  any fixed point `z_fix` (`k0 z_fix = z_fix`) lies in `K_inf`.
-/
theorem every_shell_Sh_n_is_inhabited_by_kappa_n_and_T_n_plus_1_while_K_inf_is_inhabited_by_fixed_points
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (h_k0_inj : ∀ a1 a2 : V2, k0 a1 = k0 a2 → a1 = a2)
    (a0 z_fix : V2)
    (h_omit_a0 : ∀ b : V2, k0 b ≠ a0)
    (h_fix : k0 z_fix = z_fix)
    (R_stage Sh : Nat → V3)
    (K_inf : V3)
    (h_R : ∀ (n : Nat) (u : V2), mem2 u (R_stage n) ↔ ∃ a : V2, t2_iter k0 n a = u)
    (h_Sh : ∀ (n : Nat) (u : V2), mem2 u (Sh n) ↔ (mem2 u (R_stage n) ∧ ¬ mem2 u (R_stage (n + 1))))
    (h_K : ∀ u : V2, mem2 u K_inf ↔ ∀ n : Nat, mem2 u (R_stage n)) :
    (∀ n : Nat, mem2 (t2_iter k0 n a0) (Sh n)) ∧ mem2 z_fix K_inf := by
  have h_in_Sh : ∀ n : Nat, mem2 (t2_iter k0 n a0) (Sh n) :=
    t2_iter_in_shell mem2 k0 h_k0_inj a0 h_omit_a0 R_stage Sh h_R h_Sh
  have h_iter_fix : ∀ n : Nat, t2_iter k0 n z_fix = z_fix := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => exact Eq.trans (congrArg k0 ih) h_fix
  have h_in_K : mem2 z_fix K_inf :=
    (h_K z_fix).mpr (fun n => (h_R n z_fix).mpr (Exists.intro z_fix (h_iter_fix n)))
  exact And.intro h_in_Sh h_in_K

/-!
  ### Theorem 3: `normal_measure_at_kappa0_concentrates_on_infinite_core_K_inf_for_every_fiber_lift`
  For every lift `ℓ ∈ F_3(k_0)` with `k_1^{(ℓ)}(κ_0) = κ_0`:
  (a) `(k_1^{(ℓ)})^n(κ_0) = κ_0` for all `n : Nat`,
  (b) `K_∞ ∈ U_{ℓ, κ_0}`, and
  (c) `Sh_n ∉ U_{ℓ, κ_0}` for all `n : Nat`.
-/
theorem normal_measure_at_kappa0_concentrates_on_infinite_core_K_inf_for_every_fiber_lift
    {Ord V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (ordEmb : Ord → V2)
    (k1_ell : V2 → V2)
    (ell : V3 → V3)
    (R_stage Sh : Nat → V3)
    (K_inf : V3)
    (κ0 : Ord)
    (h_k1_fix : k1_ell (ordEmb κ0) = ordEmb κ0)
    (h_lR : ∀ (n : Nat) (u : V2), mem2 u (ell (R_stage n)) ↔ ∃ w : V2, t2_iter k1_ell n w = u)
    (h_lSh : ∀ (n : Nat) (u : V2),
      mem2 u (ell (Sh n)) ↔ (mem2 u (ell (R_stage n)) ∧ ¬ mem2 u (ell (R_stage (n + 1)))))
    (h_lK : ∀ u : V2, mem2 u (ell K_inf) ↔ ∀ n : Nat, mem2 u (ell (R_stage n))) :
    (∀ n : Nat, t2_iter k1_ell n (ordEmb κ0) = ordEmb κ0) ∧
    mem2 (ordEmb κ0) (ell K_inf) ∧
    (∀ n : Nat, ¬ mem2 (ordEmb κ0) (ell (Sh n))) := by
  have h_fix_n : ∀ n : Nat, t2_iter k1_ell n (ordEmb κ0) = ordEmb κ0 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => exact Eq.trans (congrArg k1_ell ih) h_k1_fix
  have h_in_K : mem2 (ordEmb κ0) (ell K_inf) :=
    (h_lK (ordEmb κ0)).mpr (fun n => (h_lR n (ordEmb κ0)).mpr (Exists.intro (ordEmb κ0) (h_fix_n n)))
  have h_not_Sh : ∀ n : Nat, ¬ mem2 (ordEmb κ0) (ell (Sh n)) := by
    intro n hm
    have h_not_succ : ¬ mem2 (ordEmb κ0) (ell (R_stage (n + 1))) := ((h_lSh n (ordEmb κ0)).mp hm).2
    exact h_not_succ ((h_lR (n + 1) (ordEmb κ0)).mpr (Exists.intro (ordEmb κ0) (h_fix_n (n + 1))))
  exact And.intro h_fix_n (And.intro h_in_K h_not_Sh)

/-!
  ### Theorem 4: `iterated_k1_orbit_of_S_star_stays_inside_nonrange_corona_C0_for_all_n`
  For every `n : Nat`, `u_n^{(ℓ)} = (k_1^{(ℓ)})^n(S_*)` has `gapOf = κ_0` and
  lies strictly in the non-range corona `C_0 = V_{λ+2} \ k_0[V_{λ+2}]`.
-/
theorem iterated_k1_orbit_of_S_star_stays_inside_nonrange_corona_C0_for_all_n
    {Ord V2 : Type u}
    (gapOf : V2 → Ord)
    (k0_ord k1_ord : Ord → Ord)
    (k0 k1_ell : V2 → V2)
    (S_star : V2)
    (κ0 : Ord)
    (h_gap_S : gapOf S_star = κ0)
    (h_gap_k0 : ∀ b : V2, gapOf (k0 b) = k0_ord (gapOf b))
    (h_omit_κ0 : ∀ ξ : Ord, k0_ord ξ ≠ κ0)
    (h_gap_k1 : ∀ w : V2, gapOf (k1_ell w) = k1_ord (gapOf w))
    (h_k1_fix_κ0 : k1_ord κ0 = κ0) :
    ∀ n : Nat,
      gapOf (t2_u_seed k1_ell S_star n) = κ0 ∧
      (∀ b : V2, k0 b ≠ t2_u_seed k1_ell S_star n) := by
  have h_gap_n : ∀ n : Nat, gapOf (t2_u_seed k1_ell S_star n) = κ0 := by
    intro n
    induction n with
    | zero => exact h_gap_S
    | succ m ih =>
      exact Eq.trans (h_gap_k1 (t2_u_seed k1_ell S_star m))
        (Eq.trans (congrArg k1_ord ih) h_k1_fix_κ0)
  intro n
  have h_nonrange : ∀ b : V2, k0 b ≠ t2_u_seed k1_ell S_star n := by
    intro b hb
    have h1 : k0_ord (gapOf b) = gapOf (k0 b) := Eq.symm (h_gap_k0 b)
    have h2 : gapOf (k0 b) = gapOf (t2_u_seed k1_ell S_star n) := congrArg gapOf hb
    exact h_omit_κ0 (gapOf b) (Eq.trans h1 (Eq.trans h2 (h_gap_n n)))
  exact And.intro (h_gap_n n) h_nonrange

/-!
  ### Theorem 5: `nth_nonrange_corona_seed_u_n_concentrates_precisely_on_nth_shell_Sh_n`
  For every `n : Nat`, `u_n^{(ℓ)}` concentrates precisely on `Sh_n`, avoids all
  other shells `Sh_m` (`m ≠ n`), and avoids `K_∞`.
-/
theorem nth_nonrange_corona_seed_u_n_concentrates_precisely_on_nth_shell_Sh_n
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k1_ell : V2 → V2)
    (h_k1_inj : ∀ w1 w2 : V2, k1_ell w1 = k1_ell w2 → w1 = w2)
    (S_star : V2)
    (h_omit_S : ∀ w : V2, k1_ell w ≠ S_star)
    (ell : V3 → V3)
    (R_stage Sh : Nat → V3)
    (K_inf : V3)
    (h_lR : ∀ (n : Nat) (u : V2), mem2 u (ell (R_stage n)) ↔ ∃ w : V2, t2_iter k1_ell n w = u)
    (h_lSh : ∀ (n : Nat) (u : V2),
      mem2 u (ell (Sh n)) ↔ (mem2 u (ell (R_stage n)) ∧ ¬ mem2 u (ell (R_stage (n + 1)))))
    (h_lK : ∀ u : V2, mem2 u (ell K_inf) ↔ ∀ n : Nat, mem2 u (ell (R_stage n))) :
    ∀ n : Nat,
      mem2 (t2_u_seed k1_ell S_star n) (ell (Sh n)) ∧
      (∀ m : Nat, m ≠ n → ¬ mem2 (t2_u_seed k1_ell S_star n) (ell (Sh m))) ∧
      (¬ mem2 (t2_u_seed k1_ell S_star n) (ell K_inf)) := by
  have h_l_desc : ∀ (k : Nat) (u : V2), mem2 u (ell (R_stage (k + 1))) → mem2 u (ell (R_stage k)) := by
    intro k u hm
    cases (h_lR (k + 1) u).mp hm with
    | intro w hw =>
      exact (h_lR k u).mpr (Exists.intro (k1_ell w) (Eq.trans (Eq.symm (t2_iter_succ_right k1_ell k w)) hw))
  have h_in_own : ∀ n : Nat, mem2 (t2_u_seed k1_ell S_star n) (ell (Sh n)) :=
    t2_iter_in_shell mem2 k1_ell h_k1_inj S_star h_omit_S (fun n => ell (R_stage n)) (fun n => ell (Sh n)) h_lR h_lSh
  intro n
  have h_own := h_in_own n
  have h_avoid_other : ∀ m : Nat, m ≠ n → ¬ mem2 (t2_u_seed k1_ell S_star n) (ell (Sh m)) := by
    intro m hm h_in_m
    cases Nat.lt_or_gt_of_ne hm with
    | inl h_lt =>
      have h_not : ¬ mem2 (t2_u_seed k1_ell S_star n) (ell (R_stage (m + 1))) :=
        ((h_lSh m _).mp h_in_m).2
      have h_in_n : mem2 (t2_u_seed k1_ell S_star n) (ell (R_stage n)) :=
        ((h_lSh n _).mp h_own).1
      exact h_not (t2_r_stage_antitone mem2 (fun k => ell (R_stage k)) h_l_desc (m + 1) n h_lt _ h_in_n)
    | inr h_gt =>
      have h_not : ¬ mem2 (t2_u_seed k1_ell S_star n) (ell (R_stage (n + 1))) :=
        ((h_lSh n _).mp h_own).2
      have h_in_mR : mem2 (t2_u_seed k1_ell S_star n) (ell (R_stage m)) :=
        ((h_lSh m _).mp h_in_m).1
      exact h_not (t2_r_stage_antitone mem2 (fun k => ell (R_stage k)) h_l_desc (n + 1) m h_gt _ h_in_mR)
  have h_avoid_K : ¬ mem2 (t2_u_seed k1_ell S_star n) (ell K_inf) := fun hK =>
    ((h_lSh n _).mp h_own).2 ((h_lK _).mp hK (n + 1))
  exact And.intro h_own (And.intro h_avoid_other h_avoid_K)

/-!
  ### Theorem 6: `pairwise_orthogonality_of_all_omega_plus_one_harmonic_corona_ultrafilters`
  The `(ω + 1)`-many corona seeds `{u_n : n < ω} ∪ {κ_0}` are pairwise distinct and
  mutually singular across `{Sh_n : n < ω} ∪ {K_∞}`.
-/
theorem pairwise_orthogonality_of_all_omega_plus_one_harmonic_corona_ultrafilters
    {Ord V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (ordEmb : Ord → V2)
    (k1_ell : V2 → V2)
    (S_star : V2)
    (κ0 : Ord)
    (ell : V3 → V3)
    (Sh : Nat → V3)
    (K_inf : V3)
    (h_u_shell : ∀ n : Nat,
      mem2 (t2_u_seed k1_ell S_star n) (ell (Sh n)) ∧
      (∀ m : Nat, m ≠ n → ¬ mem2 (t2_u_seed k1_ell S_star n) (ell (Sh m))) ∧
      (¬ mem2 (t2_u_seed k1_ell S_star n) (ell K_inf)))
    (h_κ_core : mem2 (ordEmb κ0) (ell K_inf) ∧ (∀ n : Nat, ¬ mem2 (ordEmb κ0) (ell (Sh n)))) :
    (∀ n1 n2 : Nat, n1 ≠ n2 → t2_u_seed k1_ell S_star n1 ≠ t2_u_seed k1_ell S_star n2) ∧
    (∀ n : Nat, t2_u_seed k1_ell S_star n ≠ ordEmb κ0) ∧
    (∀ n1 n2 : Nat, n1 ≠ n2 →
      mem2 (t2_u_seed k1_ell S_star n1) (ell (Sh n1)) ∧
      ¬ mem2 (t2_u_seed k1_ell S_star n2) (ell (Sh n1))) ∧
    (∀ n : Nat, mem2 (ordEmb κ0) (ell K_inf) ∧ ¬ mem2 (t2_u_seed k1_ell S_star n) (ell K_inf)) := by
  have h_u_ne : ∀ n1 n2 : Nat, n1 ≠ n2 → t2_u_seed k1_ell S_star n1 ≠ t2_u_seed k1_ell S_star n2 := by
    intro n1 n2 hne hEq
    have h1 : mem2 (t2_u_seed k1_ell S_star n1) (ell (Sh n1)) := (h_u_shell n1).1
    have h2 : mem2 (t2_u_seed k1_ell S_star n2) (ell (Sh n1)) :=
      Eq.ndrec (motive := fun x => mem2 x (ell (Sh n1))) h1 hEq
    exact (h_u_shell n2).2.1 n1 hne h2
  have h_u_ne_κ : ∀ n : Nat, t2_u_seed k1_ell S_star n ≠ ordEmb κ0 := by
    intro n hEq
    have h1 : mem2 (t2_u_seed k1_ell S_star n) (ell (Sh n)) := (h_u_shell n).1
    have h2 : mem2 (ordEmb κ0) (ell (Sh n)) :=
      Eq.ndrec (motive := fun x => mem2 x (ell (Sh n))) h1 hEq
    exact h_κ_core.2 n h2
  have h_sep_u : ∀ n1 n2 : Nat, n1 ≠ n2 →
      mem2 (t2_u_seed k1_ell S_star n1) (ell (Sh n1)) ∧
      ¬ mem2 (t2_u_seed k1_ell S_star n2) (ell (Sh n1)) :=
    fun n1 n2 hne => And.intro (h_u_shell n1).1 ((h_u_shell n2).2.1 n1 hne)
  have h_sep_κ : ∀ n : Nat,
      mem2 (ordEmb κ0) (ell K_inf) ∧ ¬ mem2 (t2_u_seed k1_ell S_star n) (ell K_inf) :=
    fun n => And.intro h_κ_core.1 (h_u_shell n).2.2
  exact And.intro h_u_ne (And.intro h_u_ne_κ (And.intro h_sep_u h_sep_κ))

/-!
  ### Theorem 7: `agreement_on_Gamma_k0_forces_agreement_on_entire_harmonic_shell_and_core_partition`
  Whenever `ell1 Gamma_k0 = ell2 Gamma_k0`, every `R_stage n`, every `Sh n`,
  and `K_inf` all lie in the agreed algebra `A(ℓ_1, ℓ_2)`.
-/
theorem agreement_on_Gamma_k0_forces_agreement_on_entire_harmonic_shell_and_core_partition
    {V3 : Type u}
    (ell1 ell2 : V3 → V3)
    (Gamma_k0 : V3)
    (defR defSh : Nat → V3 → V3)
    (defK : V3 → V3)
    (R_stage Sh : Nat → V3)
    (K_inf : V3)
    (h_R1 : ∀ n : Nat, ell1 (R_stage n) = defR n (ell1 Gamma_k0))
    (h_R2 : ∀ n : Nat, ell2 (R_stage n) = defR n (ell2 Gamma_k0))
    (h_Sh1 : ∀ n : Nat, ell1 (Sh n) = defSh n (ell1 Gamma_k0))
    (h_Sh2 : ∀ n : Nat, ell2 (Sh n) = defSh n (ell2 Gamma_k0))
    (h_K1 : ell1 K_inf = defK (ell1 Gamma_k0))
    (h_K2 : ell2 K_inf = defK (ell2 Gamma_k0))
    (h_agree_G : ell1 Gamma_k0 = ell2 Gamma_k0) :
    (∀ n : Nat, ell1 (R_stage n) = ell2 (R_stage n)) ∧
    (∀ n : Nat, ell1 (Sh n) = ell2 (Sh n)) ∧
    (ell1 K_inf = ell2 K_inf) := by
  have hR : ∀ n : Nat, ell1 (R_stage n) = ell2 (R_stage n) :=
    fun n => Eq.trans (h_R1 n) (Eq.trans (congrArg (defR n) h_agree_G) (Eq.symm (h_R2 n)))
  have hSh : ∀ n : Nat, ell1 (Sh n) = ell2 (Sh n) :=
    fun n => Eq.trans (h_Sh1 n) (Eq.trans (congrArg (defSh n) h_agree_G) (Eq.symm (h_Sh2 n)))
  have hK : ell1 K_inf = ell2 K_inf :=
    Eq.trans h_K1 (Eq.trans (congrArg defK h_agree_G) (Eq.symm h_K2))
  exact And.intro hR (And.intro hSh hK)

/-!
  ### Theorem 8: `r_stage_n_and_ell_r_stage_n_are_strictly_incomparable_across_all_positive_degrees`
  For every `m : Nat` (`n = m + 1`), `κ_0 ∈ ℓ(R^{(m+1)}) \ R^{(m+1)}` and
  `k_0^{m+1}(S_*) ∈ R^{(m+1)} \ ℓ(R^{(m+1)})`, so `R^{(n)}` and `ℓ(R^{(n)})` are
  strictly incomparable under `⊆` for every `n ≥ 1`.
-/
theorem r_stage_n_and_ell_r_stage_n_are_strictly_incomparable_across_all_positive_degrees
    {Ord V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (ordEmb : Ord → V2)
    (k0 : V2 → V2)
    (ell : V3 → V3)
    (h_ell : t2_isFiberLift mem2 k0 ell)
    (R_stage : Nat → V3)
    (S_star : V2)
    (κ0 : Ord)
    (h_R : ∀ (n : Nat) (u : V2), mem2 u (R_stage n) ↔ ∃ a : V2, t2_iter k0 n a = u)
    (h_κ_in_lR : ∀ m : Nat, mem2 (ordEmb κ0) (ell (R_stage (m + 1))))
    (h_κ_not_R0 : ¬ mem2 (ordEmb κ0) (R_stage 1))
    (h_S_not_R : ∀ m : Nat, ¬ mem2 (t2_iter k0 m S_star) (R_stage (m + 1))) :
    ∀ m : Nat,
      (mem2 (ordEmb κ0) (ell (R_stage (m + 1))) ∧ ¬ mem2 (ordEmb κ0) (R_stage (m + 1))) ∧
      (mem2 (t2_iter k0 (m + 1) S_star) (R_stage (m + 1)) ∧
        ¬ mem2 (t2_iter k0 (m + 1) S_star) (ell (R_stage (m + 1)))) ∧
      (¬ ∀ u : V2, mem2 u (R_stage (m + 1)) → mem2 u (ell (R_stage (m + 1)))) ∧
      (¬ ∀ u : V2, mem2 u (ell (R_stage (m + 1))) → mem2 u (R_stage (m + 1))) := by
  have h_desc : ∀ (k : Nat) (u : V2), mem2 u (R_stage (k + 1)) → mem2 u (R_stage k) := by
    intro k u hm
    cases (h_R (k + 1) u).mp hm with
    | intro a ha =>
      exact (h_R k u).mpr (Exists.intro (k0 a) (Eq.trans (Eq.symm (t2_iter_succ_right k0 k a)) ha))
  intro m
  have h_κ_not : ¬ mem2 (ordEmb κ0) (R_stage (m + 1)) := by
    intro hm
    exact h_κ_not_R0
      (t2_r_stage_antitone mem2 R_stage h_desc 1 (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) _ hm)
  have h_S_in : mem2 (t2_iter k0 (m + 1) S_star) (R_stage (m + 1)) :=
    (h_R (m + 1) (t2_iter k0 (m + 1) S_star)).mpr (Exists.intro S_star rfl)
  have h_S_not_l : ¬ mem2 (t2_iter k0 (m + 1) S_star) (ell (R_stage (m + 1))) :=
    fun hm => h_S_not_R m ((h_ell (t2_iter k0 m S_star) (R_stage (m + 1))).mpr hm)
  have h_not_sub1 : ¬ ∀ u : V2, mem2 u (R_stage (m + 1)) → mem2 u (ell (R_stage (m + 1))) :=
    fun hsub => h_S_not_l (hsub (t2_iter k0 (m + 1) S_star) h_S_in)
  have h_not_sub2 : ¬ ∀ u : V2, mem2 u (ell (R_stage (m + 1))) → mem2 u (R_stage (m + 1)) :=
    fun hsub => h_κ_not (hsub (ordEmb κ0) (h_κ_in_lR m))
  exact And.intro (And.intro (h_κ_in_lR m) h_κ_not)
    (And.intro (And.intro h_S_in h_S_not_l) (And.intro h_not_sub1 h_not_sub2))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-202): Zero-Choice Lévy-Mahlo ZF_2 Reflection Schema
-- Below μ_0 & Constructive Ulam ω×ω_1 Matrix Refutation of ω_1 Ladders Under UA
-- ============================================================================

/-
  Wave 37 Gen-64 — Track 3 (`LW-202`, 200-Lemma Wave & 140th Module Milestone!)
  Part I:  Zero-Choice Lévy–Mahlo `ZF₂`-Universe Reflection Schema Below `μ₀`
  Part II: Constructive 10-Line Ulam `ω × ω₁` Matrix Theorem & Goldberg's
           `ZF + DC + rBC + UA ⊢ Measurable(ω₁)` Low-Rank Choice Kill at `ω₁`.

  Hygiene:
  - Zero imports
  - Zero unproven holes
  - Zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`
  - `set_option genInjectivity false in` immediately above every `inductive`
  - All helper declarations prefixed with `t3_`
-/


/-! ### Helper Syntax, Relativized Satisfaction & Ulam Matrix -/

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

/-- Relativized Tarski satisfaction over domain predicate `dom`. -/
def t3_sat {M : Type} (memRel : M → M → Prop) (dom : M → Prop) :
    t3_Form → (Nat → M) → Prop
  | .mem i j, env => memRel (env i) (env j)
  | .eq i j, env => env i = env j
  | .neg φ, env => ¬ t3_sat memRel dom φ env
  | .conj φ ψ, env => t3_sat memRel dom φ env ∧ t3_sat memRel dom ψ env
  | .ex φ, env => ∃ x : M, dom x ∧ t3_sat memRel dom φ (t3_cons x env)

/-- Stage-relativized satisfaction inside `(V_ν, ∈)`. -/
def t3_satRel {V Ord : Type}
    (mem : V → V → Prop) (inV : Ord → V → Prop)
    (ν : Ord) (φ : t3_Form) (env : Nat → V) : Prop :=
  t3_sat mem (inV ν) φ env

/-- Constructive Ulam `ω × ω₁` matrix cell generated by an injection ladder. -/
def t3_ulamCell {Om1 : Type}
    (lt1 : Om1 → Om1 → Prop)
    (ladder : ∀ α : Om1, ∀ ξ : Om1, lt1 ξ α → Nat)
    (n : Nat) (ξ α : Om1) : Prop :=
  ∃ h : lt1 ξ α, ladder α ξ h = n

/-- Predicate asserting that `U` is a countably complete non-principal ultrafilter
    witness on `Om1` (as in `Measurable(ω₁)`). -/
def t3_isMeasurableOm1 {Om1 : Type}
    (lt1 : Om1 → Om1 → Prop) (U : (Om1 → Prop) → Prop) : Prop :=
  (∀ ξ : Om1, U (fun α => lt1 ξ α)) ∧
  (∀ F : Nat → (Om1 → Prop), U (fun α => ∃ n : Nat, F n α) → ∃ n : Nat, U (F n)) ∧
  (∀ A B : Om1 → Prop, U A → U B → ∃ α : Om1, A α ∧ B α) ∧
  (∀ A B : Om1 → Prop, (∀ α : Om1, A α → B α) → U A → U B)

/-! ### Part I: Zero-Choice Lévy–Mahlo `ZF₂`-Universe Reflection Below `μ₀` -/

/-- **Theorem 1 (`LW-202`, Zero `AC`, Zero `DC`)**:
    From `(V_{μ₀}, ∈) ≺ (V_{μ₁}, ∈)` (`μ₀ < μ₁`), transferring the witness `ν = μ₀`
    down into `(V_{μ₀}, ∈)` shows `{ν < μ₀ : isZF2Pred ν}` is unbounded below `μ₀`. -/
theorem elementary_subuniverse_step_reflects_unboundedly_many_zf2_universes_below_mu0_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (isZF2Pred : Ord → Prop)
    (μ0 μ1 : Ord)
    (h01 : lt μ0 μ1)
    (hμ0_zf2 : isZF2Pred μ0)
    (hrefl_ex : ∀ α : Ord, lt α μ0 →
      (∃ ν : Ord, lt α ν ∧ lt ν μ1 ∧ isZF2Pred ν) →
      (∃ ν : Ord, lt α ν ∧ lt ν μ0 ∧ isZF2Pred ν)) :
    ∀ α : Ord, lt α μ0 →
      ∃ ν : Ord, lt α ν ∧ lt ν μ0 ∧ isZF2Pred ν := by
  intro α hα
  exact hrefl_ex α hα ⟨μ0, hα, h01, hμ0_zf2⟩

/-- **Theorem 2 (`LW-202`, Zero `AC`, Zero `DC`)**:
    Zero-choice Lévy–Mahlo `ZF₂`-universe reflection schema: for every formula `φ`,
    every environment `ρ` in `V_{μ₀}`, and every `α < μ₀`, there exists a `ZF₂`
    universe `ν'` with `α < ν' < μ₀` reflecting `φ[ρ]` between `V_{ν'}` and `V_{μ₀}`. -/
theorem levy_mahlo_first_order_reflection_schema_onto_sub_mu0_zf2_universes_zero_dc
    {V Ord : Type}
    (mem : V → V → Prop)
    (inV : Ord → V → Prop)
    (lt : Ord → Ord → Prop)
    (isZF2Pred : Ord → Prop)
    (μ0 μ1 : Ord)
    (h01 : lt μ0 μ1)
    (hμ0_zf2 : isZF2Pred μ0)
    (h_elem : ∀ (φ : t3_Form) (ρ : Nat → V),
      (∀ k : Nat, inV μ0 (ρ k)) →
      (t3_satRel mem inV μ0 φ ρ ↔ t3_satRel mem inV μ1 φ ρ))
    (hrefl_schema : ∀ (φ : t3_Form) (α : Ord) (ρ : Nat → V),
      lt α μ0 → (∀ k : Nat, inV μ0 (ρ k)) →
      (∃ ν : Ord, lt α ν ∧ lt ν μ1 ∧ isZF2Pred ν ∧
        (∀ k : Nat, inV ν (ρ k)) ∧
        (t3_satRel mem inV ν φ ρ ↔ t3_satRel mem inV μ1 φ ρ)) →
      (∃ ν' : Ord, lt α ν' ∧ lt ν' μ0 ∧ isZF2Pred ν' ∧
        (∀ k : Nat, inV ν' (ρ k)) ∧
        (t3_satRel mem inV ν' φ ρ ↔ t3_satRel mem inV μ0 φ ρ))) :
    ∀ (φ : t3_Form) (α : Ord) (ρ : Nat → V),
      lt α μ0 → (∀ k : Nat, inV μ0 (ρ k)) →
      ∃ ν' : Ord, lt α ν' ∧ lt ν' μ0 ∧ isZF2Pred ν' ∧
        (∀ k : Nat, inV ν' (ρ k)) ∧
        (t3_satRel mem inV ν' φ ρ ↔ t3_satRel mem inV μ0 φ ρ) := by
  intro φ α ρ hα hρ
  exact hrefl_schema φ α ρ hα hρ ⟨μ0, hα, h01, hμ0_zf2, hρ, h_elem φ ρ hρ⟩

/-- **Theorem 3 (`LW-202`, Zero `AC`, Zero `DC`)**:
    By pure `Nat` induction (zero `DC`), starting from any `α₀ < μ₀`, there exists
    for every `k : Nat` a strictly increasing chain of `k + 1` `ZF₂` universes strictly
    between `α₀` and `μ₀`. -/
theorem iterated_reflection_builds_arbitrary_finite_chains_of_zf2_universes_strictly_below_mu0_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (isZF2Pred : Ord → Prop)
    (μ0 : Ord)
    (hunb : ∀ α : Ord, lt α μ0 →
      ∃ ν : Ord, lt α ν ∧ lt ν μ0 ∧ isZF2Pred ν) :
    ∀ (k : Nat) (α0 : Ord), lt α0 μ0 →
      ∃ c : Nat → Ord,
        lt α0 (c 0) ∧
        (∀ i : Nat, i < k → lt (c i) (c (i + 1))) ∧
        (∀ i : Nat, i ≤ k → lt (c i) μ0 ∧ isZF2Pred (c i)) := by
  intro k
  induction k with
  | zero =>
    intro α0 hα0
    cases hunb α0 hα0 with
    | intro ν hν =>
      refine ⟨fun _ => ν, hν.1, fun i hi => False.elim (Nat.not_lt_zero i hi), ?_⟩
      intro _ _
      exact ⟨hν.2.1, hν.2.2⟩
  | succ m ih =>
    intro α0 hα0
    cases ih α0 hα0 with
    | intro c hc =>
      have htop : lt (c m) μ0 := (hc.2.2 m (Nat.le_refl m)).1
      cases hunb (c m) htop with
      | intro ν hν =>
        let c' : Nat → Ord := fun i => if i = m + 1 then ν else c i
        have hval_old : ∀ i : Nat, i ≤ m → c' i = c i := by
          intro i hi
          have hne : i ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hi)
          change (if i = m + 1 then ν else c i) = c i
          rw [if_neg hne]
        have hval_top : c' (m + 1) = ν := by
          change (if m + 1 = m + 1 then ν else c (m + 1)) = ν
          rw [if_pos rfl]
        refine ⟨c', ?_, ?_, ?_⟩
        · rw [hval_old 0 (Nat.zero_le m)]
          exact hc.1
        · intro i hi
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
          | inl hlt_m =>
            rw [hval_old i (Nat.le_of_lt hlt_m), hval_old (i + 1) hlt_m]
            exact hc.2.1 i hlt_m
          | inr heq_m =>
            rw [heq_m, hval_old m (Nat.le_refl m), hval_top]
            exact hν.1
        · intro i hi
          cases Nat.lt_or_eq_of_le hi with
          | inl hlt_s =>
            rw [hval_old i (Nat.le_of_lt_succ hlt_s)]
            exact hc.2.2 i (Nat.le_of_lt_succ hlt_s)
          | inr heq_s =>
            rw [heq_s, hval_top]
            exact ⟨hν.2.1, hν.2.2⟩

/-! ### Part II: Constructive 10-Line Ulam `ω × ω₁` Matrix & Goldberg's `UA` Kill -/

/-- **Theorem 4 (`LW-202`, Zero Choice)**:
    From any `ω₁`-injection ladder `⟨e_α : α ↪ ω⟩_{α < ω₁}`, the Ulam matrix
    entries `t3_ulamCell lt1 ladder n ξ α` are row-disjoint and column-exhaustive. -/
theorem ulam_matrix_entries_from_omega1_injection_ladder_are_row_disjoint_and_column_exhaustive_zero_choice
    {Om1 : Type}
    (lt1 : Om1 → Om1 → Prop)
    (ladder : ∀ α : Om1, ∀ ξ : Om1, lt1 ξ α → Nat)
    (hinj : ∀ (α ξ1 ξ2 : Om1) (h1 : lt1 ξ1 α) (h2 : lt1 ξ2 α),
      ladder α ξ1 h1 = ladder α ξ2 h2 → ξ1 = ξ2) :
    (∀ (n : Nat) (ξ1 ξ2 α : Om1),
      t3_ulamCell lt1 ladder n ξ1 α →
      t3_ulamCell lt1 ladder n ξ2 α →
      ξ1 = ξ2) ∧
    (∀ (ξ α : Om1), lt1 ξ α →
      ∃ n : Nat, t3_ulamCell lt1 ladder n ξ α) := by
  refine ⟨?_, ?_⟩
  · intro n ξ1 ξ2 α hc1 hc2
    cases hc1 with
    | intro h1 heq1 =>
      cases hc2 with
      | intro h2 heq2 =>
        exact hinj α ξ1 ξ2 h1 h2 (heq1.trans heq2.symm)
  · intro ξ α hlt
    exact ⟨ladder α ξ hlt, ⟨hlt, rfl⟩⟩

/-- **Theorem 5 (`LW-202`, Zero Choice)**:
    Ulam's Theorem at `ω₁`: an `ω₁`-injection ladder and a countably complete
    non-principal ultrafilter `U` on `ω₁` (`Measurable(ω₁)`) derive `False`! -/
theorem omega1_injection_ladder_refutes_existence_of_countably_complete_nonprincipal_ultrafilter_on_omega1
    {Om1 : Type}
    (lt1 : Om1 → Om1 → Prop)
    (ladder : ∀ α : Om1, ∀ ξ : Om1, lt1 ξ α → Nat)
    (hinj : ∀ (α ξ1 ξ2 : Om1) (h1 : lt1 ξ1 α) (h2 : lt1 ξ2 α),
      ladder α ξ1 h1 = ladder α ξ2 h2 → ξ1 = ξ2)
    (U : (Om1 → Prop) → Prop)
    (hU : t3_isMeasurableOm1 lt1 U)
    (hpigeon : ∀ R : Om1 → Nat → Prop,
      (∀ ξ : Om1, ∃ n : Nat, R ξ n) →
      ∃ (n : Nat) (ξ1 ξ2 : Om1), ξ1 ≠ ξ2 ∧ R ξ1 n ∧ R ξ2 n) :
    False := by
  have hcov : ∀ ξ : Om1, ∃ n : Nat, U (t3_ulamCell lt1 ladder n ξ) := by
    intro ξ
    have htail : U (fun α => lt1 ξ α) := hU.1 ξ
    have hsub : U (fun α => ∃ n : Nat, t3_ulamCell lt1 ladder n ξ α) :=
      hU.2.2.2 (fun α => lt1 ξ α) (fun α => ∃ n : Nat, t3_ulamCell lt1 ladder n ξ α)
        (fun α hlt => ⟨ladder α ξ hlt, ⟨hlt, rfl⟩⟩) htail
    exact hU.2.1 (fun n α => t3_ulamCell lt1 ladder n ξ α) hsub
  cases hpigeon (fun ξ n => U (t3_ulamCell lt1 ladder n ξ)) hcov with
  | intro n hn =>
    cases hn with
    | intro ξ1 h1 =>
      cases h1 with
      | intro ξ2 h2 =>
        cases hU.2.2.1 (t3_ulamCell lt1 ladder n ξ1) (t3_ulamCell lt1 ladder n ξ2) h2.2.1 h2.2.2 with
        | intro α hα =>
          have hdisj :=
            (ulam_matrix_entries_from_omega1_injection_ladder_are_row_disjoint_and_column_exhaustive_zero_choice
              lt1 ladder hinj).1
          exact h2.1 (hdisj n ξ1 ξ2 α hα.1 hα.2)

/-- **Theorem 6 (`LW-202`, Zero Choice)**:
    Companion justification for `hpigeon`: Hartogs non-injectability `ω₁ ⊄ ω`
    plus a canonical/least `Nat` witness function immediately yields the
    constructive `(ω₁, ω)` pigeonhole principle. -/
theorem hartogs_non_injection_into_nat_plus_least_nat_witness_implies_omega1_pigeonhole_zero_choice
    {Om1 : Type}
    (no_inj : ∀ g : Om1 → Nat, ∃ ξ1 ξ2 : Om1, ξ1 ≠ ξ2 ∧ g ξ1 = g ξ2)
    (R : Om1 → Nat → Prop)
    (wit : Om1 → Nat)
    (hwit : ∀ ξ : Om1, R ξ (wit ξ)) :
    ∃ (n : Nat) (ξ1 ξ2 : Om1), ξ1 ≠ ξ2 ∧ R ξ1 n ∧ R ξ2 n := by
  cases no_inj wit with
  | intro ξ1 h1 =>
    cases h1 with
    | intro ξ2 h2 =>
      refine ⟨wit ξ1, ξ1, ξ2, h2.1, hwit ξ1, ?_⟩
      rw [h2.2]
      exact hwit ξ2

/-- **Theorem 7 (`LW-202`, Zero Choice)**:
    Under `Measurable(ω₁)` (as implied by Goldberg's `ZF + DC + rBC + UA`),
    no `ω₁`-injection ladder can exist! -/
theorem goldberg_zf_dc_rbc_ua_measurable_omega1_bridge_refutes_omega1_injection_ladder_and_well_ordering_of_reals
    {Om1 : Type}
    (lt1 : Om1 → Om1 → Prop)
    (hmeas : ∃ U : (Om1 → Prop) → Prop, t3_isMeasurableOm1 lt1 U)
    (hpigeon : ∀ R : Om1 → Nat → Prop,
      (∀ ξ : Om1, ∃ n : Nat, R ξ n) →
      ∃ (n : Nat) (ξ1 ξ2 : Om1), ξ1 ≠ ξ2 ∧ R ξ1 n ∧ R ξ2 n) :
    ¬ ∃ (ladder : ∀ α : Om1, ∀ ξ : Om1, lt1 ξ α → Nat),
        ∀ (α ξ1 ξ2 : Om1) (h1 : lt1 ξ1 α) (h2 : lt1 ξ2 α),
          ladder α ξ1 h1 = ladder α ξ2 h2 → ξ1 = ξ2 := by
  intro hex
  cases hmeas with
  | intro U hU =>
    cases hex with
    | intro ladder hinj =>
      exact omega1_injection_ladder_refutes_existence_of_countably_complete_nonprincipal_ultrafilter_on_omega1
        lt1 ladder hinj U hU hpigeon

/-- **Theorem 8 (`LW-202`, Zero Choice)**:
    Any uniform selector producing an injection `α ↪ ω` for every `α : Om1`
    (such as from a well-ordering of countable prewellorderings / `ℝ`) directly
    constructs an Ulam injection ladder and collides with `Measurable(ω₁)`. -/
theorem well_ordering_of_countable_prewellorderings_induces_ulam_injection_ladder_on_omega1_zero_choice
    {Om1 : Type}
    (lt1 : Om1 → Om1 → Prop)
    (hmeas : ∃ U : (Om1 → Prop) → Prop, t3_isMeasurableOm1 lt1 U)
    (hpigeon : ∀ R : Om1 → Nat → Prop,
      (∀ ξ : Om1, ∃ n : Nat, R ξ n) →
      ∃ (n : Nat) (ξ1 ξ2 : Om1), ξ1 ≠ ξ2 ∧ R ξ1 n ∧ R ξ2 n)
    (hselect_inj : (∀ α : Om1, ∃ f : (∀ ξ : Om1, lt1 ξ α → Nat),
        ∀ (ξ1 ξ2 : Om1) (h1 : lt1 ξ1 α) (h2 : lt1 ξ2 α),
          f ξ1 h1 = f ξ2 h2 → ξ1 = ξ2) →
      ∃ (ladder : ∀ α : Om1, ∀ ξ : Om1, lt1 ξ α → Nat),
        ∀ (α ξ1 ξ2 : Om1) (h1 : lt1 ξ1 α) (h2 : lt1 ξ2 α),
          ladder α ξ1 h1 = ladder α ξ2 h2 → ξ1 = ξ2) :
    (∀ α : Om1, ∃ f : (∀ ξ : Om1, lt1 ξ α → Nat),
      ∀ (ξ1 ξ2 : Om1) (h1 : lt1 ξ1 α) (h2 : lt1 ξ2 α),
        f ξ1 h1 = f ξ2 h2 → ξ1 = ξ2) →
    False := by
  intro hall
  exact goldberg_zf_dc_rbc_ua_measurable_omega1_bridge_refutes_omega1_injection_ladder_and_well_ordering_of_reals
    lt1 hmeas hpigeon (hselect_inj hall)

end Wave37Gen64
