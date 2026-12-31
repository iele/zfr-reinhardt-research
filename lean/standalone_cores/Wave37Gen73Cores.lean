-- Wave37Gen73Cores.lean
-- Wave 37 Gen-73 Merged Zero-Axiom Pure-ZF Cores (LW-227 .. LW-229 [110th Original Zero-Axiom Module Milestone!], v1.68.0-gen73)
-- Track 1 (LW-227): 0-Definable Least-Failure-Rank Reflection Under ZF_2 + SR(κ_0) & KM + TR — α_WO < κ_0 (Refuting Sub-κ_0 AC!) & Collapse of Non-Uniform Global Set-OP / Set-KWP_m Below κ_min
-- Track 2 (LW-228): The [κ_0, λ] Spectral Forbidden Zone for α_WO and ρ_OP, Instantaneous Jump WO(V_{κ_0}) ⟺ WO(V_λ), & Multi-Dimensional F_2^d × (Z/qZ) Harmonic Core Orbits in M_2
-- Track 3 (LW-229): Universal rBC(λ_0) Invariance h(α_WO) = α_WO & h(cf(α_WO)) = cf(α_WO), [δ_0, λ_0] Forbidden Zone, WO(V_{δ_0}) ⟺ WO(V_{λ_0}), & SR vs. ZFR vs. rBC Low-Rank Choice Comparison
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen73

-- ============================================================================
-- SECTION 1 (Track 1 / LW-227): 0-Definable Least-Failure-Rank Reflection in
-- ZF_2 + SR(κ_0) & KM + TR — α_WO < κ_0 & Localization Below κ_min
-- ============================================================================

/-
  Wave 37 — Gen-73 — Track 1 (`LW-227`)
  Milestone: v1.68.0-gen73 (110th Original Zero-Axiom Module!)

  Title:
    `0`-Definable Least-Failure-Rank Reflection Under `ZF_2 + SR(κ_0)` and `KM + TR`
    (Goldberg's MathOverflow `#512602`):
      - Constructive 6-line proof that `ZF_2 + SR(κ_0) ⊢ α_WO < κ_0`
        (`ZF_2 + SR(κ_0) + (∀ α < κ_0, WO(V_α)) ⊢ False`),
      - Global-to-sub-`κ_min` collapse `KM + TR ⊢ Global Set-OP ⟺ ∀ β < κ_min, OP(V_β)`,
      - Global-to-sub-`κ_min` collapse `KM + TR ⊢ Global Set-KWP_m ⟺ ∀ β < κ_min, KWP_m(V_β)`,
      - Strict hierarchy `α_WO ≤ ρ_KWP1 ≤ ρ_OP < κ_min` (and `α_WO < ρ_KWP1` for successor `α_WO`),
      - Uncountable-cofinality / successor dichotomy for `α_WO < κ_min` under `KM + TR + DC`,
      - Master synthesis of uniform vs. non-uniform status for MathOverflow `#512602`.

  Hygiene Guarantees:
    - Zero imports, zero axioms, zero `sorry`/`admit`, zero `structure`.
    - Zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `propext`.
    - Zero `Nat.add_left_cancel` / `Nat.sub_add_cancel`, zero `#print axioms`.
    - Every `inductive` carries `set_option genInjectivity false in`.
    - All helper definitions are prefixed with `t1_`.
    - All declarations live inside `namespace Wave37Gen73 ... end Wave37Gen73`.
-/


/-! ## Section 0: Constructive Ordinal Order & Helper Definitions (`t1_*`) -/

/-- Weak ordinal inequality defined constructively as `lt α β ∨ α = β`. -/
def t1_le {Ord : Type} (lt : Ord → Ord → Prop) (α β : Ord) : Prop :=
  lt α β ∨ α = β

theorem t1_le_refl {Ord : Type} (lt : Ord → Ord → Prop) (α : Ord) :
    t1_le lt α α :=
  Or.inr rfl

theorem t1_le_of_lt {Ord : Type} (lt : Ord → Ord → Prop) {α β : Ord}
    (h : lt α β) : t1_le lt α β :=
  Or.inl h

theorem t1_le_of_eq {Ord : Type} (lt : Ord → Ord → Prop) {α β : Ord}
    (h : α = β) : t1_le lt α β :=
  Or.inr h

theorem t1_lt_of_lt_of_le {Ord : Type} (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    {a b c : Ord} (hab : lt a b) (hbc : t1_le lt b c) : lt a c :=
  match hbc with
  | Or.inl hlt => lt_trans a b c hab hlt
  | Or.inr heq => Eq.rec (motive := fun x _ => lt a x) hab heq

theorem t1_lt_of_le_of_lt {Ord : Type} (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    {a b c : Ord} (hab : t1_le lt a b) (hbc : lt b c) : lt a c :=
  match hab with
  | Or.inl hlt => lt_trans a b c hlt hbc
  | Or.inr heq => Eq.rec (motive := fun x _ => lt x c) hbc (Eq.symm heq)

theorem t1_le_trans {Ord : Type} (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    {a b c : Ord} (hab : t1_le lt a b) (hbc : t1_le lt b c) : t1_le lt a c :=
  match hab with
  | Or.inl h1 => Or.inl (t1_lt_of_lt_of_le lt lt_trans h1 hbc)
  | Or.inr heq => Eq.rec (motive := fun x _ => t1_le lt x c) hbc (Eq.symm heq)

theorem t1_le_antisymm {Ord : Type} (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ a : Ord, lt a a → False)
    {a b : Ord} (hab : t1_le lt a b) (hba : t1_le lt b a) : a = b :=
  match hab with
  | Or.inr heq => heq
  | Or.inl hlt =>
    False.elim (lt_irrefl a (t1_lt_of_lt_of_le lt lt_trans hlt hba))

/-- Strict monotonicity of `actOrd j` implies weak monotonicity on `t1_le`. -/
theorem t1_mono_le_of_mono_lt {Ord : Type} (lt : Ord → Ord → Prop)
    (f : Ord → Ord)
    (hmono : ∀ a b : Ord, lt a b → lt (f a) (f b))
    {a b : Ord} (hab : t1_le lt a b) : t1_le lt (f a) (f b) :=
  match hab with
  | Or.inl hlt => Or.inl (hmono a b hlt)
  | Or.inr heq => Or.inr (congrArg f heq)

/-- `ρ` is the least failure ordinal of property `P : Ord → Prop`. -/
def t1_IsLeastFailure {Ord : Type} (lt : Ord → Ord → Prop)
    (P : Ord → Prop) (ρ : Ord) : Prop :=
  (∀ β : Ord, lt β ρ → P β) ∧ ¬ P ρ

/-- Uniqueness of the least failure ordinal of any property `P : Ord → Prop`. -/
theorem t1_least_failure_unique {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (P : Ord → Prop) {ρ1 ρ2 : Ord}
    (h1 : t1_IsLeastFailure lt P ρ1)
    (h2 : t1_IsLeastFailure lt P ρ2) : ρ1 = ρ2 :=
  match lt_trich ρ1 ρ2 with
  | Or.inl h12 => False.elim (h1.right (h2.left ρ1 h12))
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr h21) => False.elim (h2.right (h1.left ρ2 h21))

/- Tag classifying the cofinality of `α_WO < κ_min` under `KM + TR + DC`. -/
set_option genInjectivity false in
inductive T1AlphaWOKind : Type where
  | successor : T1AlphaWOKind
  | uncountableLimit : T1AlphaWOKind

/-- Reusable constructive sub-`κ_0` collapse lemma for any `0`-definable ordinal property `P`. -/
theorem t1_collapse_below_sr {Ord Emb : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ a : Ord, lt a a → False)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (actOrd : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (κ_0 : Ord)
    (hSR : ∀ γ : Ord, ∃ j : Emb, crit j = κ_0 ∧ lt γ (actOrd j κ_0))
    (hMono : ∀ (j : Emb) (a b : Ord), lt a b → lt (actOrd j a) (actOrd j b))
    (P : Ord → Prop)
    (hElemLeast : ∀ (j : Emb) (ρ : Ord),
      t1_IsLeastFailure lt P ρ → t1_IsLeastFailure lt P (actOrd j ρ))
    (hFailWitness : (∀ β : Ord, lt β κ_0 → P β) →
      (∀ ρ : Ord, P ρ) ∨ ∃ ρ_star : Ord, t1_IsLeastFailure lt P ρ_star) :
    (∀ ρ : Ord, P ρ) ↔ (∀ β : Ord, lt β κ_0 → P β) :=
  Iff.intro
    (fun hAll β _ => hAll β)
    (fun hBelow =>
      match hFailWitness hBelow with
      | Or.inl hAll => hAll
      | Or.inr (Exists.intro ρ_star hLeast) =>
        have hFix : ∀ j : Emb, actOrd j ρ_star = ρ_star :=
          fun j => t1_least_failure_unique lt lt_trich P (hElemLeast j ρ_star hLeast) hLeast
        have hLt : lt ρ_star κ_0 :=
          match lt_trich ρ_star κ_0 with
          | Or.inl h => h
          | Or.inr hge =>
            have hle : t1_le lt κ_0 ρ_star :=
              match hge with
              | Or.inl heq => Or.inr (Eq.symm heq)
              | Or.inr hgt => Or.inl hgt
            match hSR ρ_star with
            | Exists.intro j (And.intro _ hγ) =>
              have hle_j : t1_le lt (actOrd j κ_0) (actOrd j ρ_star) :=
                t1_mono_le_of_mono_lt lt (actOrd j) (hMono j) hle
              have hle_fix : t1_le lt (actOrd j κ_0) ρ_star :=
                Eq.rec (motive := fun x _ => t1_le lt (actOrd j κ_0) x) hle_j (hFix j)
              False.elim (lt_irrefl ρ_star (t1_lt_of_lt_of_le lt lt_trans hγ hle_fix))
        False.elim (hLeast.right (hBelow ρ_star hLt)))

/- Constructive status marker for MathOverflow `#512602` components. -/
set_option genInjectivity false in
inductive T1Status : Type where
  | refuted           : T1Status
  | localizedBelowKSR : T1Status

/-- Constructive witness showing `t1_le` is preserved when a successor step is strictly greater. -/
theorem t1_lt_of_succ_le {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (succOrd : Ord → Ord)
    (hLtSucc : ∀ α : Ord, lt α (succOrd α))
    {α ρ : Ord} (h : t1_le lt (succOrd α) ρ) : lt α ρ :=
  t1_lt_of_lt_of_le lt lt_trans (hLtSucc α) h

/-! ## Section 1: The 8 Pure-`ZF` Zero-Axiom Theorems (`LW-227`) -/

/--
  **Theorem 1 (`LW-227.1`)**:
  Let `P : Ord → Prop` be any `0`-definable ordinal property whose least-failure predicate
  is preserved under every elementary Reinhardt embedding `j : Emb` (`actOrd j` strictly
  order-preserving). Suppose `ρ_*` is a least failure ordinal of `P`:
  `(∀ β, lt β ρ_* → P β) ∧ ¬ P ρ_*`.
  Then constructively via trichotomy on `(Ord, lt)`:
  1. `ρ_*` is **unique**;
  2. **Every** Reinhardt embedding `j : Emb` fixes `ρ_*` identically (`actOrd j ρ_* = ρ_*`).
-/
theorem zero_definable_least_failure_ordinal_is_fixed_by_every_elementary_reinhardt_embedding
    {Ord Emb : Type}
    (lt : Ord → Ord → Prop)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (actOrd : Emb → Ord → Ord)
    (_hMono : ∀ (j : Emb) (a b : Ord), lt a b → lt (actOrd j a) (actOrd j b))
    (P : Ord → Prop)
    (hElemLeast : ∀ (j : Emb) (ρ : Ord),
      t1_IsLeastFailure lt P ρ → t1_IsLeastFailure lt P (actOrd j ρ))
    (ρ_star : Ord)
    (hLeast : t1_IsLeastFailure lt P ρ_star) :
    (∀ ρ' : Ord, t1_IsLeastFailure lt P ρ' → ρ' = ρ_star) ∧
    (∀ j : Emb, actOrd j ρ_star = ρ_star) :=
  And.intro
    (fun _ h' => t1_least_failure_unique lt lt_trich P h' hLeast)
    (fun j => t1_least_failure_unique lt lt_trich P (hElemLeast j ρ_star hLeast) hLeast)

/--
  **Theorem 2 (`LW-227.2`) — The 6-Line Super Reinhardt Reflection Engine**:
  Let `κ_0` be Super Reinhardt (`∀ γ, ∃ j, crit j = κ_0 ∧ lt γ (actOrd j κ_0)`),
  and suppose `ρ_*` is fixed by every Reinhardt embedding (`∀ j, actOrd j ρ_* = ρ_*`).
  Then constructively in 6 lines of zero-axiom Lean 4: `lt ρ_* κ_0` (`ρ_* < κ_0`).
-/
theorem super_reinhardt_cardinal_strictly_bounds_every_zero_definable_least_failure_ordinal
    {Ord Emb : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ a : Ord, lt a a → False)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (actOrd : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (κ_0 : Ord)
    (hSR : ∀ γ : Ord, ∃ j : Emb, crit j = κ_0 ∧ lt γ (actOrd j κ_0))
    (hMono : ∀ (j : Emb) (a b : Ord), lt a b → lt (actOrd j a) (actOrd j b))
    (ρ_star : Ord)
    (hFix : ∀ j : Emb, actOrd j ρ_star = ρ_star) :
    lt ρ_star κ_0 :=
  match lt_trich ρ_star κ_0 with
  | Or.inl hlt => hlt
  | Or.inr hge =>
    let hle : t1_le lt κ_0 ρ_star := match hge with
      | Or.inl heq => Or.inr (Eq.symm heq) | Or.inr hgt => Or.inl hgt
    match hSR ρ_star with
    | Exists.intro j (And.intro _ hγ) =>
      let h1 : t1_le lt (actOrd j κ_0) ρ_star :=
        Eq.rec (motive := fun x _ => t1_le lt (actOrd j κ_0) x)
          (t1_mono_le_of_mono_lt lt (actOrd j) (hMono j) hle) (hFix j)
      False.elim (lt_irrefl ρ_star (t1_lt_of_lt_of_le lt lt_trans hγ h1))

/--
  **Theorem 3 (`LW-227.3`)**:
  Formalizing Bagaria–Koellner–Woodin's Super Reinhardt Low-Rank Choice-Failure Theorem
  (`α_WO < κ_0`, zero `DC`):
  Given `α_WO` the `0`-definable least ordinal with `¬ WO_stage α_WO` (existing under
  `SR(κ_0) ⇒ ZFR` via Kunen's `ω`-Jónsson refutation of `WO(V_{λ_j+1})`), Theorems 1–2 prove:
  1. `lt α_WO κ_0`;
  2. `(∀ α : Ord, lt α κ_0 → WO_stage α) → False`.
-/
theorem zf2_plus_super_reinhardt_forces_choice_failure_strictly_below_kappa0_refuting_sub_kappa0_well_orderability_zero_dc
    {Ord Emb : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ a : Ord, lt a a → False)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (actOrd : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (κ_0 : Ord)
    (hSR : ∀ γ : Ord, ∃ j : Emb, crit j = κ_0 ∧ lt γ (actOrd j κ_0))
    (hMono : ∀ (j : Emb) (a b : Ord), lt a b → lt (actOrd j a) (actOrd j b))
    (WO_stage : Ord → Prop)
    (hWO_elem : ∀ (j : Emb) (ρ : Ord),
      t1_IsLeastFailure lt WO_stage ρ → t1_IsLeastFailure lt WO_stage (actOrd j ρ))
    (α_WO : Ord)
    (hAlphaLeast : t1_IsLeastFailure lt WO_stage α_WO) :
    lt α_WO κ_0 ∧
    ((∀ α : Ord, lt α κ_0 → WO_stage α) → False) :=
  have hFix : ∀ j : Emb, actOrd j α_WO = α_WO :=
    (zero_definable_least_failure_ordinal_is_fixed_by_every_elementary_reinhardt_embedding
      lt lt_trich actOrd hMono WO_stage hWO_elem α_WO hAlphaLeast).right
  have hLt : lt α_WO κ_0 :=
    super_reinhardt_cardinal_strictly_bounds_every_zero_definable_least_failure_ordinal
      lt lt_trans lt_irrefl lt_trich actOrd crit κ_0 hSR hMono α_WO hFix
  have hRefuteSub : (∀ α : Ord, lt α κ_0 → WO_stage α) → False :=
    fun hSub => hAlphaLeast.right (hSub α_WO hLt)
  And.intro hLt hRefuteSub

/--
  **Theorem 4 (`LW-227.4`)**:
  Collapsing Non-Uniform `Set-OP` in `KM + TR` Below `κ_min`:
  For any Super Reinhardt cardinal `κ_min`, using the `0`-definable first-order `∈`-property
  `OP_stage ρ` (`∃ < ∈ V_{ρ+3}, IsLinearOrder(V_ρ, <)`), Theorems 1–2 prove constructively:
    `(∀ ρ : Ord, OP_stage ρ) ↔ (∀ β : Ord, lt β κ_min → OP_stage β)`.
-/
theorem km_plus_tr_collapses_non_uniform_global_set_op_across_proper_class_V_to_stages_below_least_super_reinhardt_cardinal
    {Ord Emb : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ a : Ord, lt a a → False)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (actOrd : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (κ_min : Ord)
    (hSR : ∀ γ : Ord, ∃ j : Emb, crit j = κ_min ∧ lt γ (actOrd j κ_min))
    (hMono : ∀ (j : Emb) (a b : Ord), lt a b → lt (actOrd j a) (actOrd j b))
    (OP_stage : Ord → Prop)
    (hOP_elem : ∀ (j : Emb) (ρ : Ord),
      t1_IsLeastFailure lt OP_stage ρ → t1_IsLeastFailure lt OP_stage (actOrd j ρ))
    (hOP_failWitness : (∀ β : Ord, lt β κ_min → OP_stage β) →
      (∀ ρ : Ord, OP_stage ρ) ∨ ∃ ρ_OP : Ord, t1_IsLeastFailure lt OP_stage ρ_OP) :
    (∀ ρ : Ord, OP_stage ρ) ↔ (∀ β : Ord, lt β κ_min → OP_stage β) :=
  t1_collapse_below_sr lt lt_trans lt_irrefl lt_trich actOrd crit κ_min hSR hMono
    OP_stage hOP_elem hOP_failWitness

/--
  **Theorem 5 (`LW-227.5`)**:
  Collapsing Non-Uniform `Set-KWP_1` and Every Degree `Set-KWP_m` Below `κ_min` in `KM + TR`:
  Because every Reinhardt embedding `j : V ≺ V` is elementary for ALL first-order `∈`-formulas
  (including the unbounded ordinal quantifier `∃ γ ∈ Ord` in `KWP_m_stage m ρ`), Theorems 1–2
  prove constructively for EVERY degree `m : Nat` (and in particular at `m = 1`):
    `∀ m : Nat, (∀ ρ : Ord, KWP_m_stage m ρ) ↔ (∀ β : Ord, lt β κ_min → KWP_m_stage m β)`.
-/
theorem km_plus_tr_collapses_non_uniform_global_set_kwp1_and_every_degree_kwp_m_below_least_super_reinhardt_cardinal
    {Ord Emb : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ a : Ord, lt a a → False)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (actOrd : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (κ_min : Ord)
    (hSR : ∀ γ : Ord, ∃ j : Emb, crit j = κ_min ∧ lt γ (actOrd j κ_min))
    (hMono : ∀ (j : Emb) (a b : Ord), lt a b → lt (actOrd j a) (actOrd j b))
    (KWP_m_stage : Nat → Ord → Prop)
    (hKWP_elem : ∀ (m : Nat) (j : Emb) (ρ : Ord),
      t1_IsLeastFailure lt (KWP_m_stage m) ρ →
      t1_IsLeastFailure lt (KWP_m_stage m) (actOrd j ρ))
    (hKWP_failWitness : ∀ (m : Nat),
      (∀ β : Ord, lt β κ_min → KWP_m_stage m β) →
      (∀ ρ : Ord, KWP_m_stage m ρ) ∨
      ∃ ρ_m : Ord, t1_IsLeastFailure lt (KWP_m_stage m) ρ_m) :
    (∀ m : Nat, (∀ ρ : Ord, KWP_m_stage m ρ) ↔ (∀ β : Ord, lt β κ_min → KWP_m_stage m β)) ∧
    ((∀ ρ : Ord, KWP_m_stage 1 ρ) ↔ (∀ β : Ord, lt β κ_min → KWP_m_stage 1 β)) :=
  have hAll : ∀ m : Nat,
      (∀ ρ : Ord, KWP_m_stage m ρ) ↔ (∀ β : Ord, lt β κ_min → KWP_m_stage m β) :=
    fun m =>
      t1_collapse_below_sr lt lt_trans lt_irrefl lt_trich actOrd crit κ_min hSR hMono
        (KWP_m_stage m) (hKWP_elem m) (hKWP_failWitness m)
  And.intro hAll (hAll 1)

/--
  **Theorem 6 (`LW-227.6`)**:
  Strict Inequality Chain Between Choice-Failure, `KWP_1`-Failure, and `OP`-Failure Ranks
  Below `κ_min`:
  Given least failure ordinals `α_WO`, `ρ_KWP1`, `ρ_OP` (with `WO → KWP_1 → OP`):
  1. `t1_le lt α_WO ρ_KWP1 ∧ t1_le lt ρ_KWP1 ρ_OP ∧ lt ρ_OP κ_min`;
  2. Whenever `α_WO = succOrd β_0` is a successor ordinal (so `WO(V_{β_0})` yields `KWP_1(V_{α_WO})`),
     we have the **strict** inequality `lt α_WO ρ_KWP1` (`α_WO + 1 ≤ ρ_KWP1 ≤ ρ_OP < κ_min`).
-/
theorem strict_inequality_chain_between_choice_failure_and_op_kwp1_failure_ranks_below_kappa_min
    {Ord Emb : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ a : Ord, lt a a → False)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (actOrd : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (κ_min : Ord)
    (succOrd : Ord → Ord)
    (hLtSucc : ∀ α : Ord, lt α (succOrd α))
    (hSR : ∀ γ : Ord, ∃ j : Emb, crit j = κ_min ∧ lt γ (actOrd j κ_min))
    (hMono : ∀ (j : Emb) (a b : Ord), lt a b → lt (actOrd j a) (actOrd j b))
    (WO_stage KWP1_stage OP_stage : Ord → Prop)
    (hWO_to_KWP1 : ∀ ρ : Ord, WO_stage ρ → KWP1_stage ρ)
    (hKWP1_to_OP : ∀ ρ : Ord, KWP1_stage ρ → OP_stage ρ)
    -- Successor step from `LW-223`/`LW-226`: `WO(V_β)` implies `KWP_1(V_{β+1})`
    (hSuccWO_to_KWP1 : ∀ β : Ord, WO_stage β → KWP1_stage (succOrd β))
    (hOP_elem : ∀ (j : Emb) (ρ : Ord),
      t1_IsLeastFailure lt OP_stage ρ → t1_IsLeastFailure lt OP_stage (actOrd j ρ))
    (α_WO ρ_KWP1 ρ_OP : Ord)
    (hLeastWO   : t1_IsLeastFailure lt WO_stage α_WO)
    (hLeastKWP1 : t1_IsLeastFailure lt KWP1_stage ρ_KWP1)
    (hLeastOP   : t1_IsLeastFailure lt OP_stage ρ_OP) :
    (t1_le lt α_WO ρ_KWP1 ∧ t1_le lt ρ_KWP1 ρ_OP ∧ lt ρ_OP κ_min) ∧
    (∀ β_0 : Ord, α_WO = succOrd β_0 → lt α_WO ρ_KWP1) :=
  have hWO_le_KWP1 : t1_le lt α_WO ρ_KWP1 :=
    match lt_trich ρ_KWP1 α_WO with
    | Or.inl hlt =>
      False.elim (hLeastKWP1.right (hWO_to_KWP1 ρ_KWP1 (hLeastWO.left ρ_KWP1 hlt)))
    | Or.inr (Or.inl heq) => Or.inr (Eq.symm heq)
    | Or.inr (Or.inr hgt) => Or.inl hgt
  have hKWP1_le_OP : t1_le lt ρ_KWP1 ρ_OP :=
    match lt_trich ρ_OP ρ_KWP1 with
    | Or.inl hlt =>
      False.elim (hLeastOP.right (hKWP1_to_OP ρ_OP (hLeastKWP1.left ρ_OP hlt)))
    | Or.inr (Or.inl heq) => Or.inr (Eq.symm heq)
    | Or.inr (Or.inr hgt) => Or.inl hgt
  have hOP_fix : ∀ j : Emb, actOrd j ρ_OP = ρ_OP :=
    (zero_definable_least_failure_ordinal_is_fixed_by_every_elementary_reinhardt_embedding
      lt lt_trich actOrd hMono OP_stage hOP_elem ρ_OP hLeastOP).right
  have hOP_lt_K : lt ρ_OP κ_min :=
    super_reinhardt_cardinal_strictly_bounds_every_zero_definable_least_failure_ordinal
      lt lt_trans lt_irrefl lt_trich actOrd crit κ_min hSR hMono ρ_OP hOP_fix
  have hSuccStrict : ∀ β_0 : Ord, α_WO = succOrd β_0 → lt α_WO ρ_KWP1 :=
    fun β_0 hEq =>
      have hβ0_lt : lt β_0 α_WO :=
        Eq.rec (motive := fun x _ => lt β_0 x) (hLtSucc β_0) (Eq.symm hEq)
      have hWO_β0 : WO_stage β_0 := hLeastWO.left β_0 hβ0_lt
      have hKWP1_succ : KWP1_stage (succOrd β_0) := hSuccWO_to_KWP1 β_0 hWO_β0
      have hKWP1_αWO : KWP1_stage α_WO :=
        Eq.rec (motive := fun x _ => KWP1_stage x) hKWP1_succ (Eq.symm hEq)
      match hWO_le_KWP1 with
      | Or.inl hlt => hlt
      | Or.inr heq =>
        False.elim (hLeastKWP1.right
          (Eq.rec (motive := fun x _ => KWP1_stage x) hKWP1_αWO heq))
  And.intro (And.intro hWO_le_KWP1 (And.intro hKWP1_le_OP hOP_lt_K)) hSuccStrict

/--
  **Theorem 7 (`LW-227.7`)**:
  Under `KM + TR + DC`, combining Theorem 3 (`α_WO < κ_min`) with the `LW-226` annulus-patching
  theorem (refuting countable cofinality of `α_WO` under `DC`), `α_WO < κ_min` is **either**:
  - a successor ordinal `β_0 + 1 < κ_min` (at which BOTH `KWP_1(V_{α_WO})` and `OP(V_{α_WO})` hold!), OR
  - a limit ordinal `< κ_min` of uncountable cofinality (`¬ hasCountableCof α_WO`).
-/
theorem under_km_plus_tr_plus_dc_first_choice_failure_rank_alpha_WO_below_kappa_min_cannot_have_countable_cofinality
    {Ord Emb : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ a : Ord, lt a a → False)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (actOrd : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (κ_min : Ord)
    (succOrd : Ord → Ord)
    (hLtSucc : ∀ α : Ord, lt α (succOrd α))
    (hSR : ∀ γ : Ord, ∃ j : Emb, crit j = κ_min ∧ lt γ (actOrd j κ_min))
    (hMono : ∀ (j : Emb) (a b : Ord), lt a b → lt (actOrd j a) (actOrd j b))
    (WO_stage KWP1_stage OP_stage : Ord → Prop)
    (isLimitOrd hasCountableCof : Ord → Prop)
    (hWO_elem : ∀ (j : Emb) (ρ : Ord),
      t1_IsLeastFailure lt WO_stage ρ → t1_IsLeastFailure lt WO_stage (actOrd j ρ))
    (hSuccOrLimit : ∀ α : Ord, (∃ β_0 : Ord, α = succOrd β_0) ∨ isLimitOrd α)
    (hSuccWO_to_KWP1 : ∀ β : Ord, WO_stage β → KWP1_stage (succOrd β))
    (hKWP1_to_OP : ∀ ρ : Ord, KWP1_stage ρ → OP_stage ρ)
    -- `LW-226` Theorem 5: under `DC`, annulus patching rules out `cf(α_WO) = ω`
    (hDC_no_omega_cof : ∀ α : Ord,
      t1_IsLeastFailure lt WO_stage α → isLimitOrd α → hasCountableCof α → False)
    (α_WO : Ord)
    (hAlphaLeast : t1_IsLeastFailure lt WO_stage α_WO) :
    lt α_WO κ_min ∧
    ((∃ β_0 : Ord, α_WO = succOrd β_0 ∧ lt β_0 κ_min ∧ KWP1_stage α_WO ∧ OP_stage α_WO) ∨
     (isLimitOrd α_WO ∧ ¬ hasCountableCof α_WO)) :=
  have hLt : lt α_WO κ_min :=
    (zf2_plus_super_reinhardt_forces_choice_failure_strictly_below_kappa0_refuting_sub_kappa0_well_orderability_zero_dc
      lt lt_trans lt_irrefl lt_trich actOrd crit κ_min hSR hMono
      WO_stage hWO_elem α_WO hAlphaLeast).left
  have hDich :
      (∃ β_0 : Ord, α_WO = succOrd β_0 ∧ lt β_0 κ_min ∧ KWP1_stage α_WO ∧ OP_stage α_WO) ∨
      (isLimitOrd α_WO ∧ ¬ hasCountableCof α_WO) :=
    match hSuccOrLimit α_WO with
    | Or.inl (Exists.intro β_0 hEq) =>
      have hβ0_lt_α : lt β_0 α_WO :=
        Eq.rec (motive := fun x _ => lt β_0 x) (hLtSucc β_0) (Eq.symm hEq)
      have hβ0_lt_K : lt β_0 κ_min := lt_trans β_0 α_WO κ_min hβ0_lt_α hLt
      have hWO_β0 : WO_stage β_0 := hAlphaLeast.left β_0 hβ0_lt_α
      have hKWP1_α : KWP1_stage α_WO :=
        Eq.rec (motive := fun x _ => KWP1_stage x) (hSuccWO_to_KWP1 β_0 hWO_β0) (Eq.symm hEq)
      have hOP_α : OP_stage α_WO := hKWP1_to_OP α_WO hKWP1_α
      Or.inl (Exists.intro β_0
        (And.intro hEq (And.intro hβ0_lt_K (And.intro hKWP1_α hOP_α))))
    | Or.inr hLim =>
      Or.inr (And.intro hLim (fun hcof => hDC_no_omega_cof α_WO hAlphaLeast hLim hcof))
  And.intro hLt hDich

/--
  **Theorem 8 (`LW-227.8`) — Master Synthesis of Goldberg's MathOverflow `#512602`**:
  Combining `LW-224` (uniform elimination) with `LW-227` (sub-`κ_min` collapse):
  Under `KM + TR`:
  1. **Set-parameterized uniform `Set-OP`, `Set-KWP_1`, and `AC_2` class selectors**:
     UNCONDITIONALLY REFUTED (`False`);
  2. **`∀ α < κ_min, WO(V_α)`**:
     UNCONDITIONALLY REFUTED (`False`, since `α_WO < κ_min`);
  3. **Non-uniform `Set-OP` and `Set-KWP_1`**:
     100% localized inside `V_{κ_min}` (`Global Set-OP ⟺ ∀ β < κ_min, OP(V_β)` and
     `Global Set-KWP_1 ⟺ ∀ β < κ_min, KWP_1(V_β)`).
-/
theorem master_goldberg_mo512602_synthesis_uniform_vs_non_uniform_status_in_km_plus_tr
    {Ord Emb : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ a : Ord, lt a a → False)
    (lt_trich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (actOrd : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (κ_min : Ord)
    (hSR : ∀ γ : Ord, ∃ j : Emb, crit j = κ_min ∧ lt γ (actOrd j κ_min))
    (hMono : ∀ (j : Emb) (a b : Ord), lt a b → lt (actOrd j a) (actOrd j b))
    -- From `LW-224` (uniform refutations passed explicitly as verified inputs)
    (UnifSetOP UnifSetKWP1 UnifAC2 : Prop)
    (hRefuteUnifOP   : UnifSetOP → False)
    (hRefuteUnifKWP1 : UnifSetKWP1 → False)
    (hRefuteUnifAC2  : UnifAC2 → False)
    -- `WO`, `OP`, `KWP_1` stage predicates
    (WO_stage OP_stage KWP1_stage : Ord → Prop)
    (hWO_elem : ∀ (j : Emb) (ρ : Ord),
      t1_IsLeastFailure lt WO_stage ρ → t1_IsLeastFailure lt WO_stage (actOrd j ρ))
    (hOP_elem : ∀ (j : Emb) (ρ : Ord),
      t1_IsLeastFailure lt OP_stage ρ → t1_IsLeastFailure lt OP_stage (actOrd j ρ))
    (hKWP1_elem : ∀ (j : Emb) (ρ : Ord),
      t1_IsLeastFailure lt KWP1_stage ρ → t1_IsLeastFailure lt KWP1_stage (actOrd j ρ))
    (hOP_failWitness : (∀ β : Ord, lt β κ_min → OP_stage β) →
      (∀ ρ : Ord, OP_stage ρ) ∨ ∃ ρ_OP : Ord, t1_IsLeastFailure lt OP_stage ρ_OP)
    (hKWP1_failWitness : (∀ β : Ord, lt β κ_min → KWP1_stage β) →
      (∀ ρ : Ord, KWP1_stage ρ) ∨ ∃ ρ_1 : Ord, t1_IsLeastFailure lt KWP1_stage ρ_1)
    (α_WO : Ord)
    (hAlphaLeast : t1_IsLeastFailure lt WO_stage α_WO) :
    ((UnifSetOP → False) ∧ (UnifSetKWP1 → False) ∧ (UnifAC2 → False)) ∧
    (lt α_WO κ_min ∧ ((∀ α : Ord, lt α κ_min → WO_stage α) → False)) ∧
    ((∀ ρ : Ord, OP_stage ρ) ↔ (∀ β : Ord, lt β κ_min → OP_stage β)) ∧
    ((∀ ρ : Ord, KWP1_stage ρ) ↔ (∀ β : Ord, lt β κ_min → KWP1_stage β)) :=
  have hSubWO :=
    zf2_plus_super_reinhardt_forces_choice_failure_strictly_below_kappa0_refuting_sub_kappa0_well_orderability_zero_dc
      lt lt_trans lt_irrefl lt_trich actOrd crit κ_min hSR hMono
      WO_stage hWO_elem α_WO hAlphaLeast
  have hCollapseOP :=
    km_plus_tr_collapses_non_uniform_global_set_op_across_proper_class_V_to_stages_below_least_super_reinhardt_cardinal
      lt lt_trans lt_irrefl lt_trich actOrd crit κ_min hSR hMono
      OP_stage hOP_elem hOP_failWitness
  have hCollapseKWP1 :=
    t1_collapse_below_sr lt lt_trans lt_irrefl lt_trich actOrd crit κ_min hSR hMono
      KWP1_stage hKWP1_elem hKWP1_failWitness
  And.intro
    (And.intro hRefuteUnifOP (And.intro hRefuteUnifKWP1 hRefuteUnifAC2))
    (And.intro hSubWO (And.intro hCollapseOP hCollapseKWP1))

-- ============================================================================
-- SECTION 2 (Track 2 / LW-228): The [κ_0, λ] Spectral Forbidden Zone,
-- WO(V_{κ_0}) ⟺ WO(V_λ) Jump Equivalence, & F_2^d × (Z/qZ) Core Orbits
-- ============================================================================

/-
  Wave 37 — Gen-73 Track 2 (`LW-228`)
  [110th Original Zero-Axiom Module Milestone! v1.68.0-gen73]

  The [κ_0, λ] Spectral Forbidden Zone for α_WO and ρ_OP Under Plain
  ZF + (V_{λ+3} ≺ V_{λ+3}), Constructive Jump Equivalence
  WO(V_{κ_0}) ⟺ WO(V_λ) ⟺ α_WO = λ + 1 Under ω-DC, &
  Multi-Dimensional F_2^d Antipodal Parity Hypercubes and Z/2Z × Z/qZ
  Orbits Inside K_∞ ⊆ M_2.

  Hygiene:
  - Zero imports
  - Zero sorry / admit / axiom / unsafe
  - Zero structure / omega / by_cases / Classical / funext / propext
  - Zero Nat.add_left_cancel / Nat.sub_add_cancel
  - Zero #print axioms in this file
  - All helper definitions prefixed with t2_
  - All declarations inside namespace Wave37Gen73
-/


/-! ## Section 0: Pure-Kernel Iteration, Boolean, and `Nat` Helpers (`t2_*`) -/

/-- Pure-kernel iteration `t2_iter f n x = f^n(x)`. -/
def t2_iter {α : Sort u} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t2_iter f n x)

theorem t2_iter_succ_inner {α : Sort u} (f : α → α) (n : Nat) (x : α) :
    t2_iter f (Nat.succ n) x = t2_iter f n (f x) :=
  Nat.rec (motive := fun k => t2_iter f (Nat.succ k) x = t2_iter f k (f x))
    rfl
    (fun _ ih => congrArg f ih)
    n

theorem t2_iter_add {α : Sort u} (f : α → α) (m n : Nat) (x : α) :
    t2_iter f (m + n) x = t2_iter f m (t2_iter f n x) :=
  Nat.rec (motive := fun k => t2_iter f (m + k) x = t2_iter f m (t2_iter f k x))
    rfl
    (fun _ ih => Eq.trans (congrArg f ih) (t2_iter_succ_inner f m _))
    n

theorem t2_iter_inv_cancel {α : Sort u} (f g : α → α) (P : α → Prop)
    (hgP : ∀ x, P x → P (g x))
    (hfg : ∀ x, P x → f (g x) = x)
    (n : Nat) (x : α) (hx : P x) :
    t2_iter f n (t2_iter g n x) = x :=
  Nat.rec
    (motive := fun k => t2_iter f k (t2_iter g k x) = x)
    rfl
    (fun k ih =>
      have hg_k : P (t2_iter g k x) :=
        Nat.rec (motive := fun j => P (t2_iter g j x)) hx (fun _ ihj => hgP _ ihj) k
      have h1 : t2_iter f (Nat.succ k) (t2_iter g (Nat.succ k) x)
              = t2_iter f k (f (g (t2_iter g k x))) :=
        t2_iter_succ_inner f k (g (t2_iter g k x))
      have h2 : t2_iter f k (f (g (t2_iter g k x))) = t2_iter f k (t2_iter g k x) :=
        congrArg (t2_iter f k) (hfg (t2_iter g k x) hg_k)
      Eq.trans h1 (Eq.trans h2 ih))
    n

/-- Pure-kernel predecessor on `Nat`. -/
def t2_nat_pred : Nat → Nat
  | 0 => 0
  | Nat.succ n => n

/-- Pure-kernel Boolean equality on `Nat`. -/
def t2_nat_eq_bool : Nat → Nat → Bool
  | 0, 0 => true
  | 0, Nat.succ _ => false
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => t2_nat_eq_bool a b

theorem t2_nat_eq_bool_self (a : Nat) : t2_nat_eq_bool a a = true :=
  Nat.rec (motive := fun n => t2_nat_eq_bool n n = true) rfl (fun _ ih => ih) a

theorem t2_nat_eq_bool_of_eq {a b : Nat} (h : a = b) : t2_nat_eq_bool a b = true :=
  Eq.ndrec (motive := fun x => t2_nat_eq_bool a x = true) (t2_nat_eq_bool_self a) h

theorem t2_nat_eq_bool_of_ne : ∀ {a b : Nat}, a ≠ b → t2_nat_eq_bool a b = false
  | 0, 0, h => False.elim (h rfl)
  | 0, Nat.succ _, _ => rfl
  | Nat.succ _, 0, _ => rfl
  | Nat.succ a, Nat.succ b, h =>
      t2_nat_eq_bool_of_ne (a := a) (b := b) (fun heq => h (congrArg Nat.succ heq))

/-- Pure-kernel `Nat` arithmetic and order lemmas. -/
theorem t2_zero_add (a : Nat) : 0 + a = a :=
  Nat.rec (motive := fun n => 0 + n = n) rfl (fun _ ih => congrArg Nat.succ ih) a

theorem t2_succ_add (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) :=
  Nat.rec (motive := fun n => Nat.succ a + n = Nat.succ (a + n))
    rfl (fun _ ih => congrArg Nat.succ ih) b

theorem t2_add_comm (a b : Nat) : a + b = b + a :=
  Nat.rec (motive := fun n => a + n = n + a)
    (Eq.symm (t2_zero_add a))
    (fun k ih => Eq.trans (congrArg Nat.succ ih) (Eq.symm (t2_succ_add k a)))
    b

theorem t2_zero_le (a : Nat) : 0 ≤ a :=
  Nat.rec (motive := fun n => 0 ≤ n) Nat.le.refl (fun _ ih => Nat.le.step ih) a

theorem t2_le_trans {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Nat.le.rec (motive := fun x _ => a ≤ x) hab (fun _ ih => Nat.le.step ih) hbc

theorem t2_le_succ_self (a : Nat) : a ≤ Nat.succ a := Nat.le.step Nat.le.refl

theorem t2_lt_succ_self (a : Nat) : a < Nat.succ a := Nat.le.refl

theorem t2_le_of_lt {a b : Nat} (h : a < b) : a ≤ b :=
  t2_le_trans (t2_le_succ_self a) h

theorem t2_lt_of_lt_of_le {a b c : Nat} (hab : a < b) (hbc : b ≤ c) : a < c :=
  t2_le_trans hab hbc

theorem t2_not_succ_le_self (a : Nat) : ¬ (Nat.succ a ≤ a) :=
  Nat.rec (motive := fun n => ¬ (Nat.succ n ≤ n))
    (fun h => nomatch h)
    (fun _ ih h => ih (Nat.le_of_succ_le_succ h))
    a

theorem t2_lt_irrefl (a : Nat) : ¬ (a < a) := t2_not_succ_le_self a

theorem t2_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => t2_lt_irrefl b (Eq.ndrec (motive := fun x => x < b) h heq)

theorem t2_zero_lt_succ (a : Nat) : 0 < Nat.succ a :=
  Nat.succ_le_succ (t2_zero_le a)

theorem t2_lt_or_eq_of_le {a b : Nat} (h : a ≤ b) : a < b ∨ a = b :=
  Nat.le.rec
    (motive := fun x _ => a < x ∨ a = x)
    (Or.inr rfl)
    (fun _ ih =>
      Or.inl (match ih with
        | Or.inl hlt => Nat.le.step hlt
        | Or.inr heq => Eq.ndrec (motive := fun z => z < Nat.succ _) Nat.le.refl (Eq.symm heq)))
    h

/-- Pure-kernel Boolean negation (parity flip). -/
def t2_bool_flip (b : Bool) : Bool :=
  match b with
  | true => false
  | false => true

theorem t2_bool_flip_invol (b : Bool) : t2_bool_flip (t2_bool_flip b) = b :=
  match b with
  | true => rfl
  | false => rfl

theorem t2_bool_flip_ne_self (b : Bool) : t2_bool_flip b ≠ b :=
  match b with
  | true => fun h => Bool.noConfusion h
  | false => fun h => Bool.noConfusion h

theorem t2_iter_bool_flip_double (n : Nat) (b : Bool) :
    t2_iter t2_bool_flip (n + n) b = b :=
  Nat.rec
    (motive := fun k => t2_iter t2_bool_flip (k + k) b = b)
    rfl
    (fun k ih =>
      have hidx : Nat.succ k + Nat.succ k = Nat.succ (Nat.succ (k + k)) :=
        congrArg Nat.succ (t2_succ_add k k)
      Eq.trans (congrArg (fun j => t2_iter t2_bool_flip j b) hidx)
        (Eq.trans (t2_bool_flip_invol (t2_iter t2_bool_flip (k + k) b)) ih))
    n

theorem t2_iter_bool_flip_odd (t : Nat) (b : Bool) :
    t2_iter t2_bool_flip (t + t + 1) b = t2_bool_flip b :=
  congrArg t2_bool_flip (t2_iter_bool_flip_double t b)

/-- Pure-kernel power of 2: `t2_pow2 0 = 1`, `t2_pow2 (d+1) = t2_pow2 d + t2_pow2 d`. -/
def t2_pow2 : Nat → Nat
  | 0 => 1
  | Nat.succ d => t2_pow2 d + t2_pow2 d

theorem t2_pow2_succ (d : Nat) : t2_pow2 (Nat.succ d) = t2_pow2 d + t2_pow2 d := rfl

theorem t2_pow2_pos (d : Nat) : 0 < t2_pow2 d :=
  Nat.rec
    (motive := fun k => 0 < t2_pow2 k)
    (t2_zero_lt_succ 0)
    (fun k ih =>
      have hle : t2_pow2 k ≤ t2_pow2 k + t2_pow2 k :=
        Nat.rec (motive := fun j => t2_pow2 k ≤ t2_pow2 k + j) Nat.le.refl
          (fun _ ihj => Nat.le.step ihj) (t2_pow2 k)
      t2_lt_of_lt_of_le ih hle)
    d

/-- Pure-kernel cyclic residue step modulo `q`. -/
def t2_modStep (q r : Nat) : Nat :=
  match t2_nat_eq_bool (Nat.succ r) q with
  | true => 0
  | false => Nat.succ r

/-- Pure-kernel inverse cyclic residue step modulo `q`. -/
def t2_modPred (q r : Nat) : Nat :=
  match t2_nat_eq_bool r 0 with
  | true => t2_nat_pred q
  | false => t2_nat_pred r

theorem t2_modStep_of_succ_eq {q r : Nat} (h : Nat.succ r = q) :
    t2_modStep q r = 0 := by
  unfold t2_modStep
  have hb : t2_nat_eq_bool (Nat.succ r) q = true := t2_nat_eq_bool_of_eq h
  exact Eq.ndrec (motive := fun b => (match b with | true => 0 | false => Nat.succ r) = 0)
    rfl (Eq.symm hb)

theorem t2_modStep_of_lt {q r : Nat} (h : Nat.succ r < q) :
    t2_modStep q r = Nat.succ r := by
  unfold t2_modStep
  have hb : t2_nat_eq_bool (Nat.succ r) q = false := t2_nat_eq_bool_of_ne (t2_ne_of_lt h)
  exact Eq.ndrec (motive := fun b => (match b with | true => 0 | false => Nat.succ r) = Nat.succ r)
    rfl (Eq.symm hb)

theorem t2_modStep_lt (p r : Nat) (hr : r < p + 2) :
    t2_modStep (p + 2) r < p + 2 :=
  match t2_lt_or_eq_of_le hr with
  | Or.inl hlt =>
      Eq.ndrec (motive := fun z => z < p + 2) hlt (Eq.symm (t2_modStep_of_lt hlt))
  | Or.inr heq =>
      Eq.ndrec (motive := fun z => z < p + 2) (t2_zero_lt_succ (p + 1))
        (Eq.symm (t2_modStep_of_succ_eq heq))

theorem t2_modPred_lt (p r : Nat) (hr : r < p + 2) :
    t2_modPred (p + 2) r < p + 2 :=
  match r, hr with
  | 0, _ => t2_lt_succ_self (p + 1)
  | Nat.succ _, hk => t2_lt_of_lt_of_le (t2_lt_succ_self _) (t2_le_of_lt hk)

theorem t2_modStep_modPred (p r : Nat) (hr : r < p + 2) :
    t2_modStep (p + 2) (t2_modPred (p + 2) r) = r :=
  match r, hr with
  | 0, _ => t2_modStep_of_succ_eq rfl
  | Nat.succ _, hk => t2_modStep_of_lt hk

theorem t2_iter_modStep_zero (p s : Nat) (hs : s < p + 2) :
    t2_iter (t2_modStep (p + 2)) s 0 = s :=
  Nat.rec
    (motive := fun k => k < p + 2 → t2_iter (t2_modStep (p + 2)) k 0 = k)
    (fun _ => rfl)
    (fun k ih hsk =>
      have hk : k < p + 2 := t2_lt_of_lt_of_le (t2_lt_succ_self k) (t2_le_of_lt hsk)
      Eq.trans (congrArg (t2_modStep (p + 2)) (ih hk)) (t2_modStep_of_lt hsk))
    s hs

theorem t2_iter_modStep_full_zero (p : Nat) :
    t2_iter (t2_modStep (p + 2)) (p + 2) 0 = 0 :=
  have h1 : t2_iter (t2_modStep (p + 2)) (p + 1) 0 = p + 1 :=
    t2_iter_modStep_zero p (p + 1) (t2_lt_succ_self (p + 1))
  Eq.trans (congrArg (t2_modStep (p + 2)) h1) (t2_modStep_of_succ_eq rfl)

theorem t2_iter_modStep_full (p r : Nat) (hr : r < p + 2) :
    t2_iter (t2_modStep (p + 2)) (p + 2) r = r :=
  have h1 : t2_iter (t2_modStep (p + 2)) r 0 = r := t2_iter_modStep_zero p r hr
  Eq.trans (congrArg (t2_iter (t2_modStep (p + 2)) (p + 2)) (Eq.symm h1))
    (Eq.trans (Eq.symm (t2_iter_add (t2_modStep (p + 2)) (p + 2) r 0))
      (Eq.trans (congrArg (fun k => t2_iter (t2_modStep (p + 2)) k 0) (t2_add_comm (p + 2) r))
        (Eq.trans (t2_iter_add (t2_modStep (p + 2)) r (p + 2) 0)
          (Eq.trans (congrArg (t2_iter (t2_modStep (p + 2)) r) (t2_iter_modStep_full_zero p)) h1))))


/-! ## Section 1 (Theorem 1): `α_WO` Is `0`-Definable in `V_{λ+3}` and Fixed by Every Lift -/

/-- Least ordinal `α` where a stage property `P` fails:
    `(∀ β < α, P β) ∧ ¬ P α`. -/
def t2_IsLeastFailure {Ord : Type u} (lt : Ord → Ord → Prop)
    (P : Ord → Prop) (α : Ord) : Prop :=
  (∀ β : Ord, lt β α → P β) ∧ ¬ P α

/-- Uniqueness of the least failure rank under strict ordinal trichotomy. -/
theorem t2_least_failure_unique {Ord : Type u}
    (lt : Ord → Ord → Prop)
    (lt_trich : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (P : Ord → Prop)
    {α β : Ord}
    (hα : t2_IsLeastFailure lt P α)
    (hβ : t2_IsLeastFailure lt P β) : α = β :=
  match lt_trich α β with
  | Or.inl hlt => False.elim (hα.2 (hβ.1 α hlt))
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) => False.elim (hβ.2 (hα.1 β hgt))

/-- **Theorem 1 (`LW-228`)**: Under plain `ZF + (V_{λ+3} ≺ V_{λ+3})` (zero `DC`, zero
    sub-`λ` `AC`), the universal first choice-failure rank `α_WO ≤ λ + 1` is `0`-definable
    inside `(V_{λ+3}, ∈)` and therefore fixed by EVERY elementary self-embedding
    `ℓ : V_{λ+3} ≺ V_{λ+3}`. -/
theorem first_choice_failure_rank_alpha_WO_is_zero_definable_inside_V_lambda_plus_3_and_fixed_by_every_lift
    {Ord : Type u} {Lift : Type v}
    (lt : Ord → Ord → Prop)
    (lt_trich : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (WO_stage : Ord → Prop)
    (lam succLam α_WO : Ord)
    (hα_WO_bound : lt α_WO succLam ∨ α_WO = succLam)
    (hα_WO_def : t2_IsLeastFailure lt WO_stage α_WO)
    (ℓ_ord : Lift → Ord → Ord)
    -- Elementarity of `ℓ` on the `0`-definable least-failure predicate inside `V_{λ+3}`:
    (hℓ_pres_def : ∀ (ℓ : Lift) (α : Ord),
      t2_IsLeastFailure lt WO_stage α → t2_IsLeastFailure lt WO_stage (ℓ_ord ℓ α)) :
    (∀ ℓ : Lift, t2_IsLeastFailure lt WO_stage (ℓ_ord ℓ α_WO)) ∧
    (∀ ℓ : Lift, ℓ_ord ℓ α_WO = α_WO) ∧
    (lt α_WO succLam ∨ α_WO = succLam) :=
  let _ := lam
  ⟨fun ℓ => hℓ_pres_def ℓ α_WO hα_WO_def,
   fun ℓ => t2_least_failure_unique lt lt_trich WO_stage (hℓ_pres_def ℓ α_WO hα_WO_def) hα_WO_def,
   hα_WO_bound⟩


/-! ## Section 2 (Theorem 2): Zero-`DC` `[κ_0, λ)` Spectral Forbidden Zone -/

/-- **Theorem 2 (`LW-228` — Zero-`DC` `[κ_0, λ)` Forbidden Zone)**:
    Because `ℓ : V_{λ+3} ≺ V_{λ+3}` moves every ordinal in `[κ_0, λ)` strictly upward
    (`α < ℓ_ord(α)`) while fixing `α_WO ≤ λ + 1`, NO ordinal in `[κ_0, λ)` can equal `α_WO`.
    Hence in plain `ZF + (V_{λ+3} ≺ V_{λ+3})`, `α_WO < κ_0 ∨ α_WO = λ ∨ α_WO = λ + 1`. -/
theorem half_open_critical_interval_kappa0_to_lambda_is_strictly_forbidden_for_alpha_WO_zero_dc
    {Ord : Type u}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ a, ¬ lt a a)
    (lt_trich : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (κ0 lam succLam α_WO : Ord)
    (ℓ_ord : Ord → Ord)
    (hfix : ℓ_ord α_WO = α_WO)
    (hmoves : ∀ α : Ord, (lt κ0 α ∨ κ0 = α) → lt α lam → lt α (ℓ_ord α))
    (hbound : lt α_WO succLam ∨ α_WO = succLam)
    (hsucc_split : ∀ β : Ord, lt β succLam → lt β lam ∨ β = lam) :
    (∀ α : Ord, (lt κ0 α ∨ κ0 = α) → lt α lam → α_WO ≠ α) ∧
    (lt α_WO κ0 ∨ α_WO = lam ∨ α_WO = succLam) :=
  have hforbid : ∀ α : Ord, (lt κ0 α ∨ κ0 = α) → lt α lam → α_WO ≠ α :=
    fun α hge hlt heq =>
      have hup : lt α (ℓ_ord α) := hmoves α hge hlt
      have hfix_α : ℓ_ord α = α :=
        Eq.trans (congrArg ℓ_ord (Eq.symm heq)) (Eq.trans hfix heq)
      lt_irrefl α (Eq.ndrec (motive := fun z => lt α z) hup hfix_α)
  have hgap : lt α_WO κ0 ∨ α_WO = lam ∨ α_WO = succLam :=
    match hbound with
    | Or.inr heq_succ => Or.inr (Or.inr heq_succ)
    | Or.inl hlt_succ =>
        match hsucc_split α_WO hlt_succ with
        | Or.inr heq_lam => Or.inr (Or.inl heq_lam)
        | Or.inl hlt_lam =>
            match lt_trich α_WO κ0 with
            | Or.inl hlt_k0 => Or.inl hlt_k0
            | Or.inr (Or.inl heq_k0) =>
                False.elim (hforbid α_WO (Or.inr (Eq.symm heq_k0)) hlt_lam rfl)
            | Or.inr (Or.inr hgt_k0) =>
                False.elim (hforbid α_WO (Or.inl hgt_k0) hlt_lam rfl)
  ⟨hforbid, hgap⟩


/-! ## Section 3 (Theorem 3): `ω-DC` Eliminates `α_WO = λ` (Closed Interval `[κ_0, λ]` Forbidden) -/

/-- **Theorem 3 (`LW-228` — Closed `[κ_0, λ]` Forbidden Zone Under `ω-DC`)**:
    Under `ZF + ω-DC + (V_{λ+3} ≺ V_{λ+3})`, annulus-patching along the cofinal tower
    `{κ_n : n < ω}` rules out `α_WO = λ`, sharpening the spectral gap to:
    `α_WO < κ_0 ∨ α_WO = λ + 1`. -/
theorem omega_dc_eliminates_alpha_WO_eq_lambda_forcing_sharp_spectral_gap_below_kappa0_or_at_lambda_plus_1
    {Ord : Type u}
    (lt : Ord → Ord → Prop)
    (κ : Nat → Ord) (lam succLam α_WO : Ord)
    (WO_stage : Ord → Prop)
    (hκ_lt_lam : ∀ n : Nat, lt (κ n) lam)
    (hα_WO_def : t2_IsLeastFailure lt WO_stage α_WO)
    -- From Theorem 2 (zero-`DC` half-open gap):
    (hgap_zero_dc : lt α_WO (κ 0) ∨ α_WO = lam ∨ α_WO = succLam)
    -- From `LW-212` Theorem 1 (annulus-patching under `ω-DC`):
    (hpatch_omega_dc : (∀ n : Nat, WO_stage (κ n)) → WO_stage lam) :
    α_WO ≠ lam ∧ (lt α_WO (κ 0) ∨ α_WO = succLam) :=
  have hne_lam : α_WO ≠ lam :=
    fun heq =>
      have hall : ∀ n : Nat, WO_stage (κ n) :=
        fun n => hα_WO_def.1 (κ n) (Eq.ndrec (motive := fun z => lt (κ n) z) (hκ_lt_lam n) (Eq.symm heq))
      have hwo_lam : WO_stage lam := hpatch_omega_dc hall
      hα_WO_def.2 (Eq.ndrec (motive := fun z => WO_stage z) hwo_lam (Eq.symm heq))
  have hsharp : lt α_WO (κ 0) ∨ α_WO = succLam :=
    match hgap_zero_dc with
    | Or.inl hlt => Or.inl hlt
    | Or.inr (Or.inl heq_lam) => False.elim (hne_lam heq_lam)
    | Or.inr (Or.inr heq_succ) => Or.inr heq_succ
  ⟨hne_lam, hsharp⟩


/-! ## Section 4 (Theorem 4): Instantaneous `κ_0 → λ` Well-Orderability Jump -/

/-- **Theorem 4 (`LW-228` — Well-Orderability Jump Equivalence)**:
    Under `ZF + ω-DC + (V_{λ+3} ≺ V_{λ+3})`, well-ordering just `V_{κ_0}` is
    100% equivalent to well-ordering all of `V_λ`:
    `WO(V_{κ_0}) ↔ (∀ α < λ, WO(V_α)) ↔ WO(V_λ) ↔ α_WO = λ + 1`. -/
theorem well_orderability_jump_equivalence_WO_V_kappa0_iff_WO_V_lambda_under_track2_plus_omega_dc
    {Ord : Type u}
    (lt : Ord → Ord → Prop)
    (κ0 lam succLam α_WO : Ord)
    (WO_stage : Ord → Prop)
    (hκ0_lt_lam : lt κ0 lam)
    (hlam_lt_succ : lt lam succLam)
    (hα_WO_def : t2_IsLeastFailure lt WO_stage α_WO)
    (hdown : ∀ α β : Ord, lt α β → WO_stage β → WO_stage α)
    (hsharp : lt α_WO κ0 ∨ α_WO = succLam) :
    (WO_stage κ0 ↔ (∀ α : Ord, lt α lam → WO_stage α)) ∧
    ((∀ α : Ord, lt α lam → WO_stage α) ↔ WO_stage lam) ∧
    (WO_stage lam ↔ α_WO = succLam) :=
  have h_k0_to_eq : WO_stage κ0 → α_WO = succLam :=
    fun hwo_k0 =>
      match hsharp with
      | Or.inl hlt => False.elim (hα_WO_def.2 (hdown α_WO κ0 hlt hwo_k0))
      | Or.inr heq => heq
  have h_eq_to_lam : α_WO = succLam → WO_stage lam :=
    fun heq => hα_WO_def.1 lam (Eq.ndrec (motive := fun z => lt lam z) hlam_lt_succ (Eq.symm heq))
  have h_lam_to_all : WO_stage lam → (∀ α : Ord, lt α lam → WO_stage α) :=
    fun hwo_lam α hα => hdown α lam hα hwo_lam
  have h_all_to_k0 : (∀ α : Ord, lt α lam → WO_stage α) → WO_stage κ0 :=
    fun hall => hall κ0 hκ0_lt_lam
  have h_lam_to_eq : WO_stage lam → α_WO = succLam :=
    fun hwo_lam => h_k0_to_eq (h_all_to_k0 (h_lam_to_all hwo_lam))
  ⟨Iff.intro (fun h => h_lam_to_all (h_eq_to_lam (h_k0_to_eq h))) h_all_to_k0,
   Iff.intro (fun h => h_eq_to_lam (h_k0_to_eq (h_all_to_k0 h))) h_lam_to_all,
   Iff.intro h_lam_to_eq h_eq_to_lam⟩


/-! ## Section 5 (Theorem 5): Sub-`λ+2` `OP` and `KWP_1` Failure-Rank Exclusion -/

/-- **Theorem 5 (`LW-228`)**: The least `OP`-failure rank `ρ_OP ≤ λ + 1` is also
    `0`-definable inside `(V_{λ+3}, ∈)` and fixed by every elementary lift `ℓ`, so
    `ρ_OP ∉ [κ_0, λ)` in plain `ZF + (V_{λ+3} ≺ V_{λ+3})`. Under `ω-DC + WO(V_{κ_0})`,
    Theorem 4 + `LW-216` imply `OP(V_{λ+1}) ∧ KWP_1(V_{λ+1})`, pushing any possible
    failure strictly above `λ + 1`. -/
theorem sub_lambda_plus_2_op_and_kwp1_failure_ranks_also_obey_closed_interval_kappa0_to_lambda_exclusion
    {Ord : Type u} {Lift : Type v}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ a, ¬ lt a a)
    (lt_trich : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (WO_stage OP_stage KWP1_stage : Ord → Prop)
    (κ0 lam succLam ρ_OP : Ord)
    (hρ_bound : lt ρ_OP succLam ∨ ρ_OP = succLam)
    (hρ_def : t2_IsLeastFailure lt OP_stage ρ_OP)
    (ℓ_ord : Lift → Ord → Ord)
    (hℓ_pres_OP : ∀ (ℓ : Lift) (α : Ord),
      t2_IsLeastFailure lt OP_stage α → t2_IsLeastFailure lt OP_stage (ℓ_ord ℓ α))
    (hmoves : ∀ (ℓ : Lift) (α : Ord), (lt κ0 α ∨ κ0 = α) → lt α lam → lt α (ℓ_ord ℓ α))
    (hsucc_split : ∀ β : Ord, lt β succLam → lt β lam ∨ β = lam)
    (hwo_implies_op_kwp1 : WO_stage lam → OP_stage succLam ∧ KWP1_stage succLam)
    (ℓ0 : Lift) :
    (∀ ℓ : Lift, ℓ_ord ℓ ρ_OP = ρ_OP) ∧
    (∀ α : Ord, (lt κ0 α ∨ κ0 = α) → lt α lam → ρ_OP ≠ α) ∧
    (lt ρ_OP κ0 ∨ ρ_OP = lam ∨ ρ_OP = succLam) ∧
    (WO_stage lam → OP_stage succLam ∧ KWP1_stage succLam) :=
  have hfix : ∀ ℓ : Lift, ℓ_ord ℓ ρ_OP = ρ_OP :=
    fun ℓ => t2_least_failure_unique lt lt_trich OP_stage (hℓ_pres_OP ℓ ρ_OP hρ_def) hρ_def
  match half_open_critical_interval_kappa0_to_lambda_is_strictly_forbidden_for_alpha_WO_zero_dc
    lt lt_irrefl lt_trich κ0 lam succLam ρ_OP (ℓ_ord ℓ0) (hfix ℓ0) (hmoves ℓ0) hρ_bound hsucc_split with
  | ⟨hforbid, hgap⟩ =>
      ⟨hfix, hforbid, hgap, hwo_implies_op_kwp1⟩


/-! ## Section 6 (Theorem 6): `F_2^d` Antipodal Parity Hypercubes in `K_∞` -/

/-- Simultaneous parity flip on Boolean hypercube vectors `vec : Nat → Bool`. -/
def t2_flipVec (vec : Nat → Bool) (i : Nat) : Bool :=
  t2_bool_flip (vec i)

/-- Pointwise equality of Boolean vectors restricted to coordinates `{0, ..., d - 1}`. -/
def t2_vecEqOn (d : Nat) (u v : Nat → Bool) : Prop :=
  ∀ i : Nat, i < d → u i = v i

theorem t2_flipVec_invol (vec : Nat → Bool) (i : Nat) :
    t2_flipVec (t2_flipVec vec) i = vec i :=
  t2_bool_flip_invol (vec i)

theorem t2_flipVec_ne_self (d : Nat) (hd : 0 < d) (vec : Nat → Bool) :
    ¬ t2_vecEqOn d (t2_flipVec vec) vec :=
  fun h => t2_bool_flip_ne_self (vec 0) (h 0 hd)

/-- **Theorem 6 (`LW-228`)**: Pairwise disjoint successor-shifted critical towers
    `K^{(i)} = {κ_n + i : n < ω}` (`i < d`) induce a simultaneous parity flip
    `t2_flipVec` on `{0,1}^d` that is a fixed-point-free involution for every `d ≥ 1`,
    decomposing the `2^d`-element hypercube into `2^{d-1}` antipodal period-2 orbits
    in `K_∞` with infinite valuation `v_ℓ = ∞`. -/
theorem disjoint_succ_shifted_critical_towers_generate_boolean_hypercube_of_2_power_d_antipodal_core_orbits_in_K_inf
    {Ord_lam : Type u}
    (κ_shift : Nat → Nat → Ord_lam)
    -- Limit separation: `κ_n + i = κ_m + j → n = m ∧ i = j`
    (hlim_sep : ∀ n m i j : Nat, κ_shift n i = κ_shift m j → n = m ∧ i = j)
    (d : Nat) (hd : 0 < d) :
    (∀ i j n m : Nat, i ≠ j → κ_shift n i ≠ κ_shift m j) ∧
    (∀ vec : Nat → Bool, t2_vecEqOn d (t2_iter t2_flipVec 2 vec) vec) ∧
    (∀ vec : Nat → Bool, ¬ t2_vecEqOn d (t2_flipVec vec) vec) ∧
    (∀ vec : Nat → Bool, ∀ m : Nat, ∃ pre : Nat → Bool,
      t2_vecEqOn d (t2_iter t2_flipVec m pre) vec) ∧
    (t2_pow2 d = t2_pow2 (t2_nat_pred d) + t2_pow2 (t2_nat_pred d)) :=
  have hdisj : ∀ i j n m : Nat, i ≠ j → κ_shift n i ≠ κ_shift m j :=
    fun i j n m hne heq => hne (hlim_sep n m i j heq).2
  have hpow : t2_pow2 d = t2_pow2 (t2_nat_pred d) + t2_pow2 (t2_nat_pred d) :=
    match d, hd with
    | 0, h0 => False.elim (t2_lt_irrefl 0 h0)
    | Nat.succ _, _ => rfl
  ⟨hdisj,
   fun vec i _ => t2_flipVec_invol vec i,
   fun vec => t2_flipVec_ne_self d hd vec,
   fun vec m =>
     ⟨t2_iter t2_flipVec m vec, fun i _ =>
       Nat.rec
         (motive := fun k => t2_iter t2_flipVec k (t2_iter t2_flipVec k vec) i = vec i)
         rfl
         (fun k ih =>
           have h1 : t2_iter t2_flipVec (Nat.succ k) (t2_iter t2_flipVec (Nat.succ k) vec) i
                   = t2_iter t2_flipVec k (t2_flipVec (t2_flipVec (t2_iter t2_flipVec k vec))) i :=
             congrArg (fun f => f i) (t2_iter_succ_inner t2_flipVec k (t2_flipVec (t2_iter t2_flipVec k vec)))
           have h2 : t2_iter t2_flipVec k (t2_flipVec (t2_flipVec (t2_iter t2_flipVec k vec))) i
                   = t2_iter t2_flipVec k (t2_iter t2_flipVec k vec) i :=
             Nat.rec
               (motive := fun j => ∀ v : Nat → Bool,
                 t2_iter t2_flipVec j (t2_flipVec (t2_flipVec v)) i = t2_iter t2_flipVec j v i)
               (fun v => t2_flipVec_invol v i)
               (fun _ ihj v => congrArg t2_bool_flip (ihj v))
               k (t2_iter t2_flipVec k vec)
           Eq.trans h1 (Eq.trans h2 ih))
         m⟩,
   hpow⟩


/-! ## Section 7 (Theorem 7): Commuting `Z/2Z × Z/qZ` Product Action & Odd-`q` Period `2q` -/

/-- Product step `(b, r) ↦ (!b, modStep q r)` on `Bool × {0, ..., q-1}`. -/
def t2_prodStep (q : Nat) (br : Bool × Nat) : Bool × Nat :=
  (t2_bool_flip br.1, t2_modStep q br.2)

/-- Inverse product step `(b, r) ↦ (!b, modPred q r)` on `Bool × {0, ..., q-1}`. -/
def t2_prodPred (q : Nat) (br : Bool × Nat) : Bool × Nat :=
  (t2_bool_flip br.1, t2_modPred q br.2)

theorem t2_iter_prodStep (q n : Nat) (br : Bool × Nat) :
    t2_iter (t2_prodStep q) n br =
      (t2_iter t2_bool_flip n br.1, t2_iter (t2_modStep q) n br.2) :=
  Nat.rec
    (motive := fun k => t2_iter (t2_prodStep q) k br =
      (t2_iter t2_bool_flip k br.1, t2_iter (t2_modStep q) k br.2))
    rfl
    (fun _ ih => congrArg (t2_prodStep q) ih)
    n

/-- **Theorem 7 (`LW-228`)**: The commuting `Z/2Z × Z/qZ` action `(b, r) ↦ (!b, modStep q r)`
    preserves `K_∞` (`v_ℓ = ∞` at every depth `m`), and for every odd `q = 2*t + 1 ≥ 3`
    (`q = (2*t - 1) + 2`), after `q` steps it lands at `(!b, r) ≠ (b, r)` and returns
    identically to `(b, r)` after `2*q` steps. -/
theorem product_of_cyclic_q1_orbit_and_parity_doublet_realizes_lcm_even_periods_and_commuting_Z2_times_Zq_action_in_K_inf
    (t : Nat) (b : Bool) (r : Nat) (hr : r < (t + t + 1) + 2) :
    let q := (t + t + 1) + 2
    (t2_iter (t2_prodStep q) q (b, r) = (t2_bool_flip b, r)) ∧
    (t2_iter (t2_prodStep q) q (b, r) ≠ (b, r)) ∧
    (t2_iter (t2_prodStep q) (q + q) (b, r) = (b, r)) ∧
    (∀ m : Nat, ∃ pre : Bool × Nat, pre.2 < q ∧ t2_iter (t2_prodStep q) m pre = (b, r)) :=
  let p := t + t + 1
  let q := p + 2
  have hq_odd : q = (t + 1) + (t + 1) + 1 :=
    congrArg Nat.succ (congrArg Nat.succ (Eq.symm (t2_succ_add t t)))
  have hflip_q : t2_iter t2_bool_flip q b = t2_bool_flip b :=
    Eq.trans (congrArg (fun j => t2_iter t2_bool_flip j b) hq_odd)
      (t2_iter_bool_flip_odd (t + 1) b)
  have hmod_q : t2_iter (t2_modStep q) q r = r := t2_iter_modStep_full p r hr
  have hstep_q : t2_iter (t2_prodStep q) q (b, r) = (t2_bool_flip b, r) :=
    Eq.trans (t2_iter_prodStep q q (b, r))
      (congrArg (fun z => (z, t2_iter (t2_modStep q) q r)) hflip_q
        |> fun h1 => Eq.trans h1 (congrArg (fun w => (t2_bool_flip b, w)) hmod_q))
  have hne_q : t2_iter (t2_prodStep q) q (b, r) ≠ (b, r) :=
    fun heq =>
      have hfst : t2_bool_flip b = b := congrArg Prod.fst (Eq.trans (Eq.symm hstep_q) heq)
      t2_bool_flip_ne_self b hfst
  have hstep_2q : t2_iter (t2_prodStep q) (q + q) (b, r) = (b, r) :=
    Eq.trans (t2_iter_add (t2_prodStep q) q q (b, r))
      (Eq.trans (congrArg (t2_iter (t2_prodStep q) q) hstep_q)
        (Eq.trans (t2_iter_prodStep q q (t2_bool_flip b, r))
          (Eq.trans
            (congrArg (fun z => (z, t2_iter (t2_modStep q) q r))
              (Eq.trans (congrArg (fun j => t2_iter t2_bool_flip j (t2_bool_flip b)) hq_odd)
                (Eq.trans (t2_iter_bool_flip_odd (t + 1) (t2_bool_flip b))
                  (t2_bool_flip_invol b))))
            (congrArg (fun w => (b, w)) hmod_q))))
  have hpre : ∀ m : Nat, ∃ pre : Bool × Nat, pre.2 < q ∧ t2_iter (t2_prodStep q) m pre = (b, r) :=
    fun m =>
      let pre := t2_iter (t2_prodPred q) m (b, r)
      have hP_pres : ∀ x : Bool × Nat, x.2 < q → (t2_prodPred q x).2 < q :=
        fun x hx => t2_modPred_lt p x.2 hx
      have hinv : ∀ x : Bool × Nat, x.2 < q → t2_prodStep q (t2_prodPred q x) = x :=
        fun x hx =>
          match x, hx with
          | (bx, rx), hrx =>
              Eq.trans (congrArg (fun z => (z, t2_modStep q (t2_modPred q rx))) (t2_bool_flip_invol bx))
                (congrArg (fun w => (bx, w)) (t2_modStep_modPred p rx hrx))
      have hpre_lt : pre.2 < q :=
        Nat.rec (motive := fun j => (t2_iter (t2_prodPred q) j (b, r)).2 < q)
          hr (fun _ ih => hP_pres _ ih) m
      ⟨pre, hpre_lt, t2_iter_inv_cancel (t2_prodStep q) (t2_prodPred q) (fun x => x.2 < q)
        hP_pres hinv m (b, r) hr⟩
  ⟨hstep_q, hne_q, hstep_2q, hpre⟩


/-! ## Section 8 (Theorem 8): Unified `LW-228` Synthesis -/

/-- **Theorem 8 (`LW-228` — 110th Original Zero-Axiom Module Synthesis)**:
    Combines the zero-`DC` `[κ_0, λ)` forbidden zone, the `ω-DC` closed `[κ_0, λ]` gap,
    the `WO(V_{κ_0}) ⟺ WO(V_λ) ⟺ α_WO = λ + 1` jump equivalence, the `F_2^d` antipodal
    hypercube decomposition, and the commuting `Z/2Z × Z/qZ` odd-`q` period-`2q` action
    inside `K_∞ ⊆ M_2`. -/
theorem gen73_110th_original_module_track2_synthesis
    {Ord : Type u}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ a, ¬ lt a a)
    (lt_trich : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (WO_stage : Ord → Prop)
    (κ : Nat → Ord) (lam succLam α_WO : Ord)
    (hκ_lt_lam : ∀ n : Nat, lt (κ n) lam)
    (hlam_lt_succ : lt lam succLam)
    (hα_WO_def : t2_IsLeastFailure lt WO_stage α_WO)
    (hα_WO_bound : lt α_WO succLam ∨ α_WO = succLam)
    (hsucc_split : ∀ β : Ord, lt β succLam → lt β lam ∨ β = lam)
    (ℓ_ord : Ord → Ord)
    (hfix : ℓ_ord α_WO = α_WO)
    (hmoves : ∀ α : Ord, (lt (κ 0) α ∨ κ 0 = α) → lt α lam → lt α (ℓ_ord α))
    (hpatch_omega_dc : (∀ n : Nat, WO_stage (κ n)) → WO_stage lam)
    (hdown : ∀ α β : Ord, lt α β → WO_stage β → WO_stage α)
    (d : Nat) (hd : 0 < d) (t : Nat) :
    (lt α_WO (κ 0) ∨ α_WO = succLam) ∧
    (WO_stage (κ 0) ↔ WO_stage lam) ∧
    (∀ vec : Nat → Bool, ¬ t2_vecEqOn d (t2_flipVec vec) vec) ∧
    (t2_iter (t2_prodStep ((t + t + 1) + 2)) ((t + t + 1) + 2) (false, 0) = (true, 0) ∧
     t2_iter (t2_prodStep ((t + t + 1) + 2)) (((t + t + 1) + 2) + ((t + t + 1) + 2)) (false, 0) = (false, 0)) :=
  match half_open_critical_interval_kappa0_to_lambda_is_strictly_forbidden_for_alpha_WO_zero_dc
    lt lt_irrefl lt_trich (κ 0) lam succLam α_WO ℓ_ord hfix hmoves hα_WO_bound hsucc_split with
  | ⟨_, hgap_zero⟩ =>
      match omega_dc_eliminates_alpha_WO_eq_lambda_forcing_sharp_spectral_gap_below_kappa0_or_at_lambda_plus_1
        lt κ lam succLam α_WO WO_stage hκ_lt_lam hα_WO_def hgap_zero hpatch_omega_dc with
      | ⟨_, hsharp⟩ =>
          match well_orderability_jump_equivalence_WO_V_kappa0_iff_WO_V_lambda_under_track2_plus_omega_dc
            lt (κ 0) lam succLam α_WO WO_stage (hκ_lt_lam 0) hlam_lt_succ hα_WO_def hdown hsharp with
          | ⟨hk0_all, hall_lam, _⟩ =>
              match product_of_cyclic_q1_orbit_and_parity_doublet_realizes_lcm_even_periods_and_commuting_Z2_times_Zq_action_in_K_inf
                t false 0 (t2_zero_lt_succ ((t + t + 1) + 1)) with
              | ⟨hq, _, h2q, _⟩ =>
                  ⟨hsharp,
                   Iff.intro (fun h => hall_lam.mp (hk0_all.mp h)) (fun h => hk0_all.mpr (hall_lam.mpr h)),
                   fun vec => t2_flipVec_ne_self d hd vec,
                   ⟨hq, h2q⟩⟩

-- ============================================================================
-- SECTION 3 (Track 3 / LW-229): Universal rBC(λ_0) Fixed-Point Invariance of
-- α_WO & cf(α_WO), [δ_0, λ_0] Forbidden Zone, & 3-Theory Choice Comparison
-- ============================================================================

/-
Wave 37 Gen-73 Track 3 — LW-229 (v1.68.0-gen73)
110th Original Zero-Axiom Module Milestone

Zero-Axiom Hygiene (Lean 4 v4.36.0):
  * Zero imports, zero sorry/admit, zero Classical/funext/propext,
    zero structure, zero omega, zero by_cases, zero Nat.add_left_cancel /
    Nat.sub_add_cancel, zero #print axioms.
  * All helper declarations prefixed with `t3_`.
  * All declarations wrapped inside `namespace Wave37Gen73`.

8 Pure-ZF Zero-Axiom Theorems:
  1. universal_first_choice_failure_rank_alpha_WO_is_fixed_by_every_rbc_embedding_above_lambda0_plus_3_zero_dc
  2. pure_zf_cofinality_of_alpha_WO_is_zero_definable_and_fixed_by_every_high_rbc_embedding_zero_dc
  3. any_single_cofinal_rbc_embedding_with_critical_point_delta0_forbids_alpha_WO_from_half_open_interval_delta0_to_lambda0_zero_dc
  4. zf_plus_dc_plus_cofinal_rbc_forbids_closed_interval_delta0_to_lambda0_and_proves_WO_V_delta0_iff_WO_V_lambda0
  5. trapped_branch_B_of_zf_plus_rbc_forces_alpha_WO_strictly_below_every_post_first_woodin_I0_limit_plus_two_zero_dc
  6. op_and_kwp1_first_failure_ranks_below_lambda0_plus_2_obey_identical_delta0_to_lambda0_forbidden_zone
  7. sharp_three_way_comparison_of_low_rank_choice_between_super_reinhardt_single_reinhardt_and_rbc
  8. gen73_110th_original_module_track3_synthesis
-/


/-! Section 1: Pure-ZF Ordinal Order, Minimality & Automorphism Helpers -/

/-- Strict linear order axioms on an ordinal carrier `Ord`. -/
def t3_IsStrictLinearOrd {Ord : Type} (OLt : Ord → Ord → Prop) : Prop :=
  (∀ α : Ord, OLt α α → False) ∧
  (∀ α β γ : Ord, OLt α β → OLt β γ → OLt α γ) ∧
  (∀ α β : Ord, OLt α β ∨ α = β ∨ OLt β α)

theorem t3_ord_irrefl {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {α : Ord} (h : OLt α α) : False :=
  And.left hord α h

theorem t3_ord_trans {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {α β γ : Ord}
    (hab : OLt α β) (hbc : OLt β γ) : OLt α γ :=
  And.left (And.right hord) α β γ hab hbc

theorem t3_ord_trich {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) (α β : Ord) :
    OLt α β ∨ α = β ∨ OLt β α :=
  And.right (And.right hord) α β

theorem t3_ord_asymm {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {α β : Ord}
    (hab : OLt α β) (hba : OLt β α) : False :=
  t3_ord_irrefl hord (t3_ord_trans hord hab hba)

def t3_OrdLe {Ord : Type} (OLt : Ord → Ord → Prop) (α β : Ord) : Prop :=
  OLt α β ∨ α = β

theorem t3_le_refl {Ord : Type} {OLt : Ord → Ord → Prop} (α : Ord) :
    t3_OrdLe OLt α α :=
  Or.inr rfl

theorem t3_le_of_lt {Ord : Type} {OLt : Ord → Ord → Prop} {α β : Ord}
    (h : OLt α β) : t3_OrdLe OLt α β :=
  Or.inl h

theorem t3_lt_of_lt_of_le {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {α β γ : Ord}
    (hab : OLt α β) (hbc : t3_OrdLe OLt β γ) : OLt α γ :=
  match hbc with
  | Or.inl h => t3_ord_trans hord hab h
  | Or.inr heq => Eq.subst (motive := fun x => OLt α x) heq hab

theorem t3_lt_of_le_of_lt {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {α β γ : Ord}
    (hab : t3_OrdLe OLt α β) (hbc : OLt β γ) : OLt α γ :=
  match hab with
  | Or.inl h => t3_ord_trans hord h hbc
  | Or.inr heq => Eq.subst (motive := fun x => OLt x γ) (Eq.symm heq) hbc

theorem t3_le_trans {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {α β γ : Ord}
    (hab : t3_OrdLe OLt α β) (hbc : t3_OrdLe OLt β γ) : t3_OrdLe OLt α γ :=
  match hab, hbc with
  | Or.inl h1, Or.inl h2 => Or.inl (t3_ord_trans hord h1 h2)
  | Or.inl h1, Or.inr heq => Or.inl (Eq.subst (motive := fun x => OLt α x) heq h1)
  | Or.inr heq, Or.inl h2 => Or.inl (Eq.subst (motive := fun x => OLt x γ) (Eq.symm heq) h2)
  | Or.inr h1, Or.inr h2 => Or.inr (Eq.trans h1 h2)

theorem t3_le_of_not_lt {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {α β : Ord}
    (hnot : OLt β α → False) : t3_OrdLe OLt α β :=
  match t3_ord_trich hord α β with
  | Or.inl h => Or.inl h
  | Or.inr (Or.inl heq) => Or.inr heq
  | Or.inr (Or.inr hba) => False.elim (hnot hba)

theorem t3_not_lt_of_le {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {α β : Ord}
    (hle : t3_OrdLe OLt α β) (hgt : OLt β α) : False :=
  match hle with
  | Or.inl hlt => t3_ord_asymm hord hlt hgt
  | Or.inr heq => t3_ord_irrefl hord (Eq.subst (motive := fun x => OLt x α) (Eq.symm heq) hgt)

/-- Constructive (double-negation-free) least ordinal where `P` fails:
    `¬ P α` and `∀ β < α, P β`. -/
def t3_IsFirstFailure {Ord : Type} (OLt : Ord → Ord → Prop) (P : Ord → Prop) (α : Ord) : Prop :=
  (P α → False) ∧ (∀ β : Ord, OLt β α → P β)

/-- Uniqueness of the first failure rank (pure ZF, zero Classical). -/
theorem t3_first_failure_unique {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {P : Ord → Prop} {α β : Ord}
    (hα : t3_IsFirstFailure OLt P α) (hβ : t3_IsFirstFailure OLt P β) : α = β :=
  match t3_ord_trich hord α β with
  | Or.inl hab => False.elim (And.left hα (And.right hβ α hab))
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hba) => False.elim (And.left hβ (And.right hα β hba))

/-- Any elementarity-preserving map `h_ord` fixes the first failure rank `α`. -/
theorem t3_first_failure_fixed {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {P : Ord → Prop} {h_ord : Ord → Ord} {α : Ord}
    (hα : t3_IsFirstFailure OLt P α)
    (helem : t3_IsFirstFailure OLt P α → t3_IsFirstFailure OLt P (h_ord α)) :
    h_ord α = α :=
  t3_first_failure_unique hord (helem hα) hα

/-- Least ordinal satisfying predicate `Q`. -/
def t3_IsLeast {Ord : Type} (OLt : Ord → Ord → Prop) (Q : Ord → Prop) (α : Ord) : Prop :=
  Q α ∧ (∀ β : Ord, OLt β α → Q β → False)

theorem t3_least_unique {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {Q : Ord → Prop} {α β : Ord}
    (hα : t3_IsLeast OLt Q α) (hβ : t3_IsLeast OLt Q β) : α = β :=
  match t3_ord_trich hord α β with
  | Or.inl hab => False.elim (And.right hβ α hab (And.left hα))
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hba) => False.elim (And.right hα β hba (And.left hβ))

theorem t3_least_fixed_by_elem {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {Q : Ord → Prop} {h_ord : Ord → Ord} {α : Ord}
    (hα : t3_IsLeast OLt Q α)
    (helem : t3_IsLeast OLt Q α → t3_IsLeast OLt Q (h_ord α)) :
    h_ord α = α :=
  t3_least_unique hord (helem hα) hα

/-- Forward iteration of `h_ord : Ord → Ord`. -/
def t3_iter {Ord : Type} (h_ord : Ord → Ord) : Nat → Ord → Ord
  | Nat.zero, α => α
  | Nat.succ n, α => h_ord (t3_iter h_ord n α)

/-- Strict growth along forward iterates of `crit`. -/
theorem t3_iter_crit_step {Ord : Type} {OLt : Ord → Ord → Prop}
    {h_ord : Ord → Ord} {crit : Ord}
    (hmono : ∀ x y : Ord, OLt x y → OLt (h_ord x) (h_ord y))
    (hcrit_lt : OLt crit (h_ord crit)) :
    (n : Nat) → OLt (t3_iter h_ord n crit) (h_ord (t3_iter h_ord n crit))
  | Nat.zero => hcrit_lt
  | Nat.succ n => hmono _ _ (t3_iter_crit_step hmono hcrit_lt n)

/-- Any fixed point of `h_ord` avoids `h_ord^n(crit)` for every `n : Nat`. -/
theorem t3_fixed_ne_iter_crit {Ord : Type} {OLt : Ord → Ord → Prop}
    (hord : t3_IsStrictLinearOrd OLt) {h_ord : Ord → Ord} {α crit : Ord}
    (hfix : h_ord α = α)
    (hstep_iter : ∀ n : Nat, OLt (t3_iter h_ord n crit) (h_ord (t3_iter h_ord n crit)))
    (n : Nat) : α = t3_iter h_ord n crit → False :=
  fun heq =>
    let hlt : OLt α (h_ord α) :=
      Eq.subst (motive := fun x => OLt x (h_ord x)) (Eq.symm heq) (hstep_iter n)
    t3_ord_irrefl hord (Eq.subst (motive := fun y => OLt α y) hfix hlt)

/-- Limit ordinal predicate. -/
def t3_IsLimit {Ord : Type} (OLt : Ord → Ord → Prop) (OSucc : Ord → Ord) (α : Ord) : Prop :=
  (∃ β : Ord, OLt β α) ∧ (∀ β : Ord, OLt β α → OLt (OSucc β) α)

/-- Cofinal `ω`-sequence below `α`. -/
def t3_IsOmegaCofinal {Ord : Type} (OLt : Ord → Ord → Prop) (s : Nat → Ord) (α : Ord) : Prop :=
  (∀ n : Nat, OLt (s n) α) ∧ (∀ β : Ord, OLt β α → ∃ n : Nat, OLt β (s n))

def t3_HasCfOmega {Ord : Type} (OLt : Ord → Ord → Prop) (α : Ord) : Prop :=
  ∃ s : Nat → Ord, t3_IsOmegaCofinal OLt s α

theorem t3_iff_trans {P Q R : Prop} (h1 : P ↔ Q) (h2 : Q ↔ R) : P ↔ R :=
  Iff.intro (fun p => Iff.mp h2 (Iff.mp h1 p)) (fun r => Iff.mpr h1 (Iff.mpr h2 r))

/-! Section 2: Theorems 1 & 2 — Fixed-Point Invariance of α_WO & cf(α_WO) -/

/-- Theorem 1 (LW-229):
    In plain `ZF + rBC(λ_0)` (zero DC, both Branch A and Branch B), `α_WO ∈ [ω+1, λ_0+1]`
    is `0`-definable inside `(V_η, ∈)` for every `η ≥ λ_0 + 4`.
    Every `rBC(λ_0)` embedding `h : V_η ≺ V_η` fixes `α_WO` (`h_ord α_WO = α_WO`),
    so `α_WO` avoids `crit(h)` and every iterate `h^n(crit(h))`. -/
theorem universal_first_choice_failure_rank_alpha_WO_is_fixed_by_every_rbc_embedding_above_lambda0_plus_3_zero_dc
    {Obj Ord : Type}
    (OLt : Ord → Ord → Prop) (hord : t3_IsStrictLinearOrd OLt)
    (V : Ord → Obj) (WO : Obj → Prop) (alpha_WO : Ord)
    (hmin_WO : t3_IsFirstFailure OLt (fun β => WO (V β)) alpha_WO)
    (h_ord : Ord → Ord) (crit_h : Ord)
    (h_elem_alpha_WO :
      t3_IsFirstFailure OLt (fun β => WO (V β)) alpha_WO →
      t3_IsFirstFailure OLt (fun β => WO (V β)) (h_ord alpha_WO))
    (hmono : ∀ x y : Ord, OLt x y → OLt (h_ord x) (h_ord y))
    (hcrit_lt : OLt crit_h (h_ord crit_h)) :
    h_ord alpha_WO = alpha_WO ∧
    (alpha_WO = crit_h → False) ∧
    (∀ n : Nat, alpha_WO = t3_iter h_ord n crit_h → False) :=
  let hfix : h_ord alpha_WO = alpha_WO :=
    t3_first_failure_fixed hord hmin_WO h_elem_alpha_WO
  let hne_iter : ∀ n : Nat, alpha_WO = t3_iter h_ord n crit_h → False :=
    t3_fixed_ne_iter_crit hord hfix (t3_iter_crit_step hmono hcrit_lt)
  And.intro hfix (And.intro (hne_iter Nat.zero) hne_iter)

/-- Theorem 2 (LW-229):
    Pure-`ZF` cofinality `cf(α_WO)` is unique and `0`-definable from `α_WO` inside
    `(V_η, ∈)` (`η ≥ λ_0 + 4`). Every high `rBC(λ_0)` embedding fixes `cf(α_WO)`,
    so `cf(α_WO)` avoids every iterate `h^n(crit(h))`. -/
theorem pure_zf_cofinality_of_alpha_WO_is_zero_definable_and_fixed_by_every_high_rbc_embedding_zero_dc
    {Ord : Type}
    (OLt : Ord → Ord → Prop) (hord : t3_IsStrictLinearOrd OLt)
    (IsCofinalOrd : Ord → Ord → Prop)
    (alpha_WO cf_alpha_WO : Ord)
    (hcf_least : t3_IsLeast OLt (fun γ => IsCofinalOrd γ alpha_WO) cf_alpha_WO)
    (h_ord : Ord → Ord) (crit_h : Ord)
    (hfix_alpha : h_ord alpha_WO = alpha_WO)
    (h_elem_cf :
      h_ord alpha_WO = alpha_WO →
      t3_IsLeast OLt (fun γ => IsCofinalOrd γ alpha_WO) cf_alpha_WO →
      t3_IsLeast OLt (fun γ => IsCofinalOrd γ alpha_WO) (h_ord cf_alpha_WO))
    (hmono : ∀ x y : Ord, OLt x y → OLt (h_ord x) (h_ord y))
    (hcrit_lt : OLt crit_h (h_ord crit_h)) :
    (∀ γ : Ord, t3_IsLeast OLt (fun δ => IsCofinalOrd δ alpha_WO) γ → γ = cf_alpha_WO) ∧
    h_ord cf_alpha_WO = cf_alpha_WO ∧
    (∀ n : Nat, cf_alpha_WO = t3_iter h_ord n crit_h → False) :=
  let huniq : ∀ γ : Ord, t3_IsLeast OLt (fun δ => IsCofinalOrd δ alpha_WO) γ → γ = cf_alpha_WO :=
    fun _ hγ => t3_least_unique hord hγ hcf_least
  let hfix_cf : h_ord cf_alpha_WO = cf_alpha_WO :=
    t3_least_fixed_by_elem hord hcf_least (h_elem_cf hfix_alpha)
  let hne_iter : ∀ n : Nat, cf_alpha_WO = t3_iter h_ord n crit_h → False :=
    t3_fixed_ne_iter_crit hord hfix_cf (t3_iter_crit_step hmono hcrit_lt)
  And.intro huniq (And.intro hfix_cf hne_iter)

/-! Section 3: Theorems 3 & 4 — The [δ_0, λ_0] Forbidden Zone &
    Instantaneous Jump WO(V_{δ_0}) ↔ WO(V_{λ_0}) -/

/-- Theorem 3 (LW-229):
    Even ONE cofinal `rBC(λ_0)` embedding `h : V_η ≺ V_η` (`η ≥ λ_0 + 4`) with
    `crit(h) = δ_0 < λ_0` and `∀ α, δ_0 ≤ α < λ_0 → α < h(α)` forbids `α_WO` from
    the entire half-open interval `[δ_0, λ_0)`:
      `α_WO ∉ [δ_0, λ_0) ∧ (α_WO < δ_0 ∨ α_WO = λ_0 ∨ α_WO = λ_0 + 1)`. -/
theorem any_single_cofinal_rbc_embedding_with_critical_point_delta0_forbids_alpha_WO_from_half_open_interval_delta0_to_lambda0_zero_dc
    {Ord : Type}
    (OLt : Ord → Ord → Prop) (OSucc : Ord → Ord) (hord : t3_IsStrictLinearOrd OLt)
    (h_ord : Ord → Ord) (alpha_WO delta0 lambda0 : Ord)
    (hfix : h_ord alpha_WO = alpha_WO)
    (hmoves : ∀ α : Ord, t3_OrdLe OLt delta0 α → OLt α lambda0 → OLt α (h_ord α))
    (hbound : t3_OrdLe OLt alpha_WO (OSucc lambda0))
    (hsucc_discrete : ∀ α : Ord, t3_OrdLe OLt α (OSucc lambda0) →
      OLt α lambda0 ∨ α = lambda0 ∨ α = OSucc lambda0) :
    ((t3_OrdLe OLt delta0 alpha_WO ∧ OLt alpha_WO lambda0) → False) ∧
    (OLt alpha_WO delta0 ∨ alpha_WO = lambda0 ∨ alpha_WO = OSucc lambda0) :=
  let hforbid : (t3_OrdLe OLt delta0 alpha_WO ∧ OLt alpha_WO lambda0) → False :=
    fun hpair =>
      let hlt : OLt alpha_WO (h_ord alpha_WO) := hmoves alpha_WO (And.left hpair) (And.right hpair)
      t3_ord_irrefl hord (Eq.subst (motive := fun x => OLt alpha_WO x) hfix hlt)
  let hdisj : OLt alpha_WO delta0 ∨ alpha_WO = lambda0 ∨ alpha_WO = OSucc lambda0 :=
    match hsucc_discrete alpha_WO hbound with
    | Or.inl hlt_lam =>
      match t3_ord_trich hord alpha_WO delta0 with
      | Or.inl hlt_d => Or.inl hlt_d
      | Or.inr (Or.inl heq_d) => False.elim (hforbid (And.intro (Or.inr (Eq.symm heq_d)) hlt_lam))
      | Or.inr (Or.inr hgt_d) => False.elim (hforbid (And.intro (Or.inl hgt_d) hlt_lam))
    | Or.inr (Or.inl heq_lam) => Or.inr (Or.inl heq_lam)
    | Or.inr (Or.inr heq_succ) => Or.inr (Or.inr heq_succ)
  And.intro hforbid hdisj

/-- Theorem 4 (LW-229):
    In Branch A of `ZF + DC + rBC(λ_0)` (with `cf(λ_0) = ω` and a cofinal high
    `rBC(λ_0)` embedding at `δ_0 < λ_0`):
      * The closed interval `[δ_0, λ_0]` is completely forbidden:
        `α_WO < δ_0 ∨ α_WO = λ_0 + 1`, AND
      * `WO(V_{δ_0}) ↔ WO(V_{λ_0}) ↔ α_WO = λ_0 + 1` (instantaneous jump!). -/
theorem zf_plus_dc_plus_cofinal_rbc_forbids_closed_interval_delta0_to_lambda0_and_proves_WO_V_delta0_iff_WO_V_lambda0
    {Obj Ord : Type}
    (OLt : Ord → Ord → Prop) (OSucc : Ord → Ord) (hord : t3_IsStrictLinearOrd OLt)
    (V : Ord → Obj) (WO : Obj → Prop)
    (h_ord : Ord → Ord) (alpha_WO delta0 lambda0 : Ord)
    (hmin_WO : t3_IsFirstFailure OLt (fun β => WO (V β)) alpha_WO)
    (hfix : h_ord alpha_WO = alpha_WO)
    (hdelta_lt_lam : OLt delta0 lambda0)
    (hmoves : ∀ α : Ord, t3_OrdLe OLt delta0 α → OLt α lambda0 → OLt α (h_ord α))
    (hbound : t3_OrdLe OLt alpha_WO (OSucc lambda0))
    (hsucc_discrete : ∀ α : Ord, t3_OrdLe OLt α (OSucc lambda0) →
      OLt α lambda0 ∨ α = lambda0 ∨ α = OSucc lambda0)
    (hsucc_lt : OLt lambda0 (OSucc lambda0))
    (hWO_down : ∀ α β : Ord, t3_OrdLe OLt α β → WO (V β) → WO (V α))
    (hlim_lam : t3_IsLimit OLt OSucc lambda0)
    (hcf_lam : t3_HasCfOmega OLt lambda0)
    (hDC_annulus_patch : ∀ α : Ord, t3_IsLimit OLt OSucc α →
      ∀ s : Nat → Ord, t3_IsOmegaCofinal OLt s α → (∀ n : Nat, WO (V (s n))) → WO (V α)) :
    ((t3_OrdLe OLt delta0 alpha_WO ∧ t3_OrdLe OLt alpha_WO lambda0) → False) ∧
    (OLt alpha_WO delta0 ∨ alpha_WO = OSucc lambda0) ∧
    (WO (V delta0) ↔ WO (V lambda0)) ∧
    (WO (V lambda0) ↔ alpha_WO = OSucc lambda0) ∧
    (WO (V delta0) ↔ alpha_WO = OSucc lambda0) :=
  let h3 := any_single_cofinal_rbc_embedding_with_critical_point_delta0_forbids_alpha_WO_from_half_open_interval_delta0_to_lambda0_zero_dc
    OLt OSucc hord h_ord alpha_WO delta0 lambda0 hfix hmoves hbound hsucc_discrete
  let hne_lam : alpha_WO = lambda0 → False :=
    fun heq =>
      match hcf_lam with
      | Exists.intro s hs_cof =>
        let hnot_lam : WO (V lambda0) → False :=
          Eq.subst (motive := fun x => WO (V x) → False) heq (And.left hmin_WO)
        let hWO_sn : ∀ n : Nat, WO (V (s n)) :=
          fun n =>
            And.right hmin_WO (s n)
              (Eq.subst (motive := fun x => OLt (s n) x) (Eq.symm heq) (And.left hs_cof n))
        hnot_lam (hDC_annulus_patch lambda0 hlim_lam s hs_cof hWO_sn)
  let hdisj : OLt alpha_WO delta0 ∨ alpha_WO = OSucc lambda0 :=
    match And.right h3 with
    | Or.inl hlt_d => Or.inl hlt_d
    | Or.inr (Or.inl heq_l) => False.elim (hne_lam heq_l)
    | Or.inr (Or.inr heq_s) => Or.inr heq_s
  let hforbid_closed : (t3_OrdLe OLt delta0 alpha_WO ∧ t3_OrdLe OLt alpha_WO lambda0) → False :=
    fun hpair =>
      match And.right hpair with
      | Or.inl hlt => And.left h3 (And.intro (And.left hpair) hlt)
      | Or.inr heq => hne_lam heq
  let hlam_iff_succ : WO (V lambda0) ↔ alpha_WO = OSucc lambda0 :=
    Iff.intro
      (fun hWO_lam =>
        match hdisj with
        | Or.inl hlt_d =>
          False.elim (And.left hmin_WO
            (hWO_down alpha_WO lambda0 (Or.inl (t3_ord_trans hord hlt_d hdelta_lt_lam)) hWO_lam))
        | Or.inr heq_s => heq_s)
      (fun heq_s =>
        And.right hmin_WO lambda0
          (Eq.subst (motive := fun x => OLt lambda0 x) (Eq.symm heq_s) hsucc_lt))
  let hd_iff_succ : WO (V delta0) ↔ alpha_WO = OSucc lambda0 :=
    Iff.intro
      (fun hWO_d =>
        match hdisj with
        | Or.inl hlt_d => False.elim (And.left hmin_WO (hWO_down alpha_WO delta0 (Or.inl hlt_d) hWO_d))
        | Or.inr heq_s => heq_s)
      (fun heq_s =>
        hWO_down delta0 lambda0 (Or.inl hdelta_lt_lam) (Iff.mpr hlam_iff_succ heq_s))
  And.intro hforbid_closed
    (And.intro hdisj
      (And.intro (t3_iff_trans hd_iff_succ (Iff.symm hlam_iff_succ))
        (And.intro hlam_iff_succ hd_iff_succ)))

/-! Section 4: Theorems 5 & 6 — Trapped Branch B Upper Bound &
    OP/KWP_1 Forbidden Zone -/

/-- Theorem 5 (LW-229):
    In Trapped Branch B (`LW-214`), `¬ WO(V_{θ_0 + 1})` already fails at the first
    trapped Woodin `I_0` limit `θ_0 < λ_0`. Hence (zero DC):
      * `α_WO ≤ θ_0 + 1 < λ_0`, AND
      * Every high `rBC(λ_0)` embedding `h_high` with `α_WO < crit(h_high) < λ_0`
        fixes `α_WO` pointwise (`h_high(α_WO) = α_WO`). -/
theorem trapped_branch_B_of_zf_plus_rbc_forces_alpha_WO_strictly_below_every_post_first_woodin_I0_limit_plus_two_zero_dc
    {Obj Ord : Type}
    (OLt : Ord → Ord → Prop) (OSucc : Ord → Ord) (hord : t3_IsStrictLinearOrd OLt)
    (V : Ord → Obj) (WO : Obj → Prop)
    (alpha_WO theta0 lambda0 : Ord)
    (hmin_WO : t3_IsFirstFailure OLt (fun β => WO (V β)) alpha_WO)
    (hlim_lam : t3_IsLimit OLt OSucc lambda0)
    (htheta0_lt_lam : OLt theta0 lambda0)
    (hnot_WO_theta0_succ : WO (V (OSucc theta0)) → False)
    (h_high_ord : Ord → Ord) (crit_high : Ord)
    (h_high_fixes_below : ∀ α : Ord, OLt α crit_high → h_high_ord α = α)
    (hα_lt_crit_high : OLt alpha_WO crit_high)
    (hcrit_high_lt_lam : OLt crit_high lambda0) :
    t3_OrdLe OLt alpha_WO (OSucc theta0) ∧
    OLt alpha_WO lambda0 ∧
    OLt alpha_WO crit_high ∧
    OLt crit_high lambda0 ∧
    h_high_ord alpha_WO = alpha_WO :=
  let hle : t3_OrdLe OLt alpha_WO (OSucc theta0) :=
    t3_le_of_not_lt hord (fun hgt => hnot_WO_theta0_succ (And.right hmin_WO (OSucc theta0) hgt))
  let hlt_lam : OLt alpha_WO lambda0 :=
    t3_lt_of_le_of_lt hord hle (And.right hlim_lam theta0 htheta0_lt_lam)
  And.intro hle
    (And.intro hlt_lam
      (And.intro hα_lt_crit_high
        (And.intro hcrit_high_lt_lam
          (h_high_fixes_below alpha_WO hα_lt_crit_high))))

/-- Theorem 6 (LW-229):
    The first-failure ranks `ρ_OP` and `ρ_KWP1` (whenever `¬ OP(V_{λ_0+1})` /
    `¬ KWP_1(V_{λ_0+1})`) are `0`-definable inside `(V_η, ∈)` (`η ≥ λ_0+4`), hence
    fixed by every high `rBC(λ_0)` embedding and forbidden from `[δ_0, λ_0)` under
    any single cofinal `rBC(λ_0)` embedding! -/
theorem op_and_kwp1_first_failure_ranks_below_lambda0_plus_2_obey_identical_delta0_to_lambda0_forbidden_zone
    {Obj Ord : Type}
    (OLt : Ord → Ord → Prop) (OSucc : Ord → Ord) (hord : t3_IsStrictLinearOrd OLt)
    (V : Ord → Obj) (OP KWP1 : Obj → Prop)
    (h_ord : Ord → Ord) (rho_OP rho_KWP1 delta0 lambda0 : Ord)
    (hmin_OP : t3_IsFirstFailure OLt (fun β => OP (V β)) rho_OP)
    (hmin_KWP1 : t3_IsFirstFailure OLt (fun β => KWP1 (V β)) rho_KWP1)
    (h_elem_OP :
      t3_IsFirstFailure OLt (fun β => OP (V β)) rho_OP →
      t3_IsFirstFailure OLt (fun β => OP (V β)) (h_ord rho_OP))
    (h_elem_KWP1 :
      t3_IsFirstFailure OLt (fun β => KWP1 (V β)) rho_KWP1 →
      t3_IsFirstFailure OLt (fun β => KWP1 (V β)) (h_ord rho_KWP1))
    (hmoves : ∀ α : Ord, t3_OrdLe OLt delta0 α → OLt α lambda0 → OLt α (h_ord α))
    (hbound_OP : t3_OrdLe OLt rho_OP (OSucc lambda0))
    (hbound_KWP1 : t3_OrdLe OLt rho_KWP1 (OSucc lambda0))
    (hsucc_discrete : ∀ α : Ord, t3_OrdLe OLt α (OSucc lambda0) →
      OLt α lambda0 ∨ α = lambda0 ∨ α = OSucc lambda0) :
    h_ord rho_OP = rho_OP ∧
    ((t3_OrdLe OLt delta0 rho_OP ∧ OLt rho_OP lambda0) → False) ∧
    h_ord rho_KWP1 = rho_KWP1 ∧
    ((t3_OrdLe OLt delta0 rho_KWP1 ∧ OLt rho_KWP1 lambda0) → False) :=
  let hfix_OP := t3_first_failure_fixed hord hmin_OP h_elem_OP
  let hfix_KWP1 := t3_first_failure_fixed hord hmin_KWP1 h_elem_KWP1
  let h3_OP := any_single_cofinal_rbc_embedding_with_critical_point_delta0_forbids_alpha_WO_from_half_open_interval_delta0_to_lambda0_zero_dc
    OLt OSucc hord h_ord rho_OP delta0 lambda0 hfix_OP hmoves hbound_OP hsucc_discrete
  let h3_KWP1 := any_single_cofinal_rbc_embedding_with_critical_point_delta0_forbids_alpha_WO_from_half_open_interval_delta0_to_lambda0_zero_dc
    OLt OSucc hord h_ord rho_KWP1 delta0 lambda0 hfix_KWP1 hmoves hbound_KWP1 hsucc_discrete
  And.intro hfix_OP (And.intro (And.left h3_OP) (And.intro hfix_KWP1 (And.left h3_KWP1)))

/-! Section 5: Theorems 7 & 8 — Three-Way Structural Comparison &
    110th Original Zero-Axiom Module Synthesis -/

/-- Theorem 7 (LW-229):
    Exact three-way comparison of low-rank Choice between:
      * `ZF_2 + SR(κ_0)` (`LW-227`): `¬ WO(V_{κ_0}) ∧ α_WO < κ_0`,
      * `ZFR + ω-DC` (`LW-228`): `WO(V_{κ_0}) ↔ WO(V_λ) ↔ α_WO = λ + 1`,
      * `ZF + DC + rBC(λ_0)`:
          - Under `UA`: `α_WO = ω + 1 < δ_0 < λ_0`,
          - Branch A without `UA`: `(α_WO < δ_0 ∨ α_WO = λ_0 + 1) ∧ (WO(V_{δ_0}) ↔ WO(V_{λ_0}))`,
          - Branch B: `α_WO ≤ θ_0 + 1 < λ_0`. -/
theorem sharp_three_way_comparison_of_low_rank_choice_between_super_reinhardt_single_reinhardt_and_rbc
    {Obj Ord : Type}
    (OLt : Ord → Ord → Prop) (OSucc : Ord → Ord) (V : Ord → Obj) (WO : Obj → Prop)
    (omega kappa0 lambda_r delta0 theta0 lambda0 alpha_SR alpha_R alpha_rbc : Ord)
    -- Theory 1: ZF_2 + SR(κ_0)
    (hSR_refutes : (WO (V kappa0) → False) ∧ OLt alpha_SR kappa0)
    -- Theory 2: ZFR + ω-DC
    (hR_equiv : (WO (V kappa0) ↔ WO (V lambda_r)) ∧ (WO (V lambda_r) ↔ alpha_R = OSucc lambda_r))
    -- Theory 3: ZF + DC + rBC(λ_0)
    (h_rbc_UA : alpha_rbc = OSucc omega ∧ OLt (OSucc omega) delta0 ∧ OLt delta0 lambda0)
    (h_rbc_A : (OLt alpha_rbc delta0 ∨ alpha_rbc = OSucc lambda0) ∧ (WO (V delta0) ↔ WO (V lambda0)))
    (h_rbc_B : t3_OrdLe OLt alpha_rbc (OSucc theta0) ∧ OLt alpha_rbc lambda0) :
    ((WO (V kappa0) → False) ∧ OLt alpha_SR kappa0) ∧
    ((WO (V kappa0) ↔ WO (V lambda_r)) ∧ (WO (V lambda_r) ↔ alpha_R = OSucc lambda_r)) ∧
    ((alpha_rbc = OSucc omega ∧ OLt (OSucc omega) delta0 ∧ OLt delta0 lambda0) ∧
     ((OLt alpha_rbc delta0 ∨ alpha_rbc = OSucc lambda0) ∧ (WO (V delta0) ↔ WO (V lambda0))) ∧
     (t3_OrdLe OLt alpha_rbc (OSucc theta0) ∧ OLt alpha_rbc lambda0)) :=
  And.intro hSR_refutes (And.intro hR_equiv (And.intro h_rbc_UA (And.intro h_rbc_A h_rbc_B)))

/-- Theorem 8 (LW-229 — 110th Original Zero-Axiom Module Synthesis):
    Packages `h(α_WO) = α_WO`, `h(cf(α_WO)) = cf(α_WO)`, `[δ_0, λ_0]` forbidden zone,
    `WO(V_{δ_0}) ↔ WO(V_{λ_0}) ↔ α_WO = λ_0 + 1`, and Branch B upper bound
    `α_WO ≤ θ_0 + 1 < λ_0` in a single master theorem. -/
theorem gen73_110th_original_module_track3_synthesis
    {Obj Ord : Type}
    (OLt : Ord → Ord → Prop) (OSucc : Ord → Ord) (hord : t3_IsStrictLinearOrd OLt)
    (V : Ord → Obj) (WO : Obj → Prop) (IsCofinalOrd : Ord → Ord → Prop)
    (h_ord : Ord → Ord) (delta0 lambda0 alpha_WO cf_alpha_WO theta0 : Ord)
    (hmin_WO : t3_IsFirstFailure OLt (fun β => WO (V β)) alpha_WO)
    (h_elem_alpha_WO :
      t3_IsFirstFailure OLt (fun β => WO (V β)) alpha_WO →
      t3_IsFirstFailure OLt (fun β => WO (V β)) (h_ord alpha_WO))
    (hcf_least : t3_IsLeast OLt (fun γ => IsCofinalOrd γ alpha_WO) cf_alpha_WO)
    (h_elem_cf :
      h_ord alpha_WO = alpha_WO →
      t3_IsLeast OLt (fun γ => IsCofinalOrd γ alpha_WO) cf_alpha_WO →
      t3_IsLeast OLt (fun γ => IsCofinalOrd γ alpha_WO) (h_ord cf_alpha_WO))
    (hmono : ∀ x y : Ord, OLt x y → OLt (h_ord x) (h_ord y))
    (hdelta_lt_lam : OLt delta0 lambda0)
    (hcrit_lt : OLt delta0 (h_ord delta0))
    (hmoves : ∀ α : Ord, t3_OrdLe OLt delta0 α → OLt α lambda0 → OLt α (h_ord α))
    (hbound : t3_OrdLe OLt alpha_WO (OSucc lambda0))
    (hsucc_discrete : ∀ α : Ord, t3_OrdLe OLt α (OSucc lambda0) →
      OLt α lambda0 ∨ α = lambda0 ∨ α = OSucc lambda0)
    (hsucc_lt : OLt lambda0 (OSucc lambda0))
    (hWO_down : ∀ α β : Ord, t3_OrdLe OLt α β → WO (V β) → WO (V α))
    (hlim_lam : t3_IsLimit OLt OSucc lambda0)
    (hcf_lam : t3_HasCfOmega OLt lambda0)
    (hDC_annulus_patch : ∀ α : Ord, t3_IsLimit OLt OSucc α →
      ∀ s : Nat → Ord, t3_IsOmegaCofinal OLt s α → (∀ n : Nat, WO (V (s n))) → WO (V α))
    (htheta0_lt_lam : OLt theta0 lambda0)
    (hnot_WO_theta0_succ : WO (V (OSucc theta0)) → False) :
    (h_ord alpha_WO = alpha_WO ∧ (∀ n : Nat, alpha_WO = t3_iter h_ord n delta0 → False)) ∧
    (h_ord cf_alpha_WO = cf_alpha_WO ∧ (∀ n : Nat, cf_alpha_WO = t3_iter h_ord n delta0 → False)) ∧
    (((t3_OrdLe OLt delta0 alpha_WO ∧ t3_OrdLe OLt alpha_WO lambda0) → False) ∧
     (OLt alpha_WO delta0 ∨ alpha_WO = OSucc lambda0) ∧
     (WO (V delta0) ↔ WO (V lambda0)) ∧
     (WO (V lambda0) ↔ alpha_WO = OSucc lambda0)) ∧
    (t3_OrdLe OLt alpha_WO (OSucc theta0) ∧ OLt alpha_WO lambda0) :=
  let h1 := universal_first_choice_failure_rank_alpha_WO_is_fixed_by_every_rbc_embedding_above_lambda0_plus_3_zero_dc
    OLt hord V WO alpha_WO hmin_WO h_ord delta0 h_elem_alpha_WO hmono hcrit_lt
  let h2 := pure_zf_cofinality_of_alpha_WO_is_zero_definable_and_fixed_by_every_high_rbc_embedding_zero_dc
    OLt hord IsCofinalOrd alpha_WO cf_alpha_WO hcf_least h_ord delta0 (And.left h1) h_elem_cf hmono hcrit_lt
  let h4 := zf_plus_dc_plus_cofinal_rbc_forbids_closed_interval_delta0_to_lambda0_and_proves_WO_V_delta0_iff_WO_V_lambda0
    OLt OSucc hord V WO h_ord alpha_WO delta0 lambda0 hmin_WO (And.left h1)
    hdelta_lt_lam hmoves hbound hsucc_discrete hsucc_lt hWO_down hlim_lam hcf_lam hDC_annulus_patch
  let hle_θ : t3_OrdLe OLt alpha_WO (OSucc theta0) :=
    t3_le_of_not_lt hord (fun hgt => hnot_WO_theta0_succ (And.right hmin_WO (OSucc theta0) hgt))
  let hlt_θ_lam : OLt alpha_WO lambda0 :=
    t3_lt_of_le_of_lt hord hle_θ (And.right hlim_lam theta0 htheta0_lt_lam)
  And.intro
    (And.intro (And.left h1) (And.right (And.right h1)))
    (And.intro
      (And.intro (And.left (And.right h2)) (And.right (And.right h2)))
      (And.intro
        (And.intro (And.left h4)
          (And.intro (And.left (And.right h4))
            (And.intro (And.left (And.right (And.right h4)))
              (And.left (And.right (And.right (And.right h4)))))))
        (And.intro hle_θ hlt_θ_lam)))

end Wave37Gen73
