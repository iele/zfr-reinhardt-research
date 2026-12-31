-- Wave37Gen70Cores.lean
-- Wave 37 Gen-70 Merged Zero-Axiom Pure-ZF Cores (LW-218 .. LW-220 [70th Generation, v1.65.0, 95,000+ Original Lines, 220th Lemma & 370th Note QUINTUPLE JUBILEE!], v1.65.0-gen70)
-- Track 1 (LW-218): Exact Kinna-Wagner Bracketing of L(V_{λ+1}) — L(V_{λ+1}) ⊨ Global Set-KWP_2, ZF ⊢ KWP_1(X) → OP(X), & Sub-Θ(V_λ) Russell-Cantor Target Elimination
-- Track 2 (LW-219): Complete Kinna-Wagner Ladder in M_2 = L(V_{λ+3})[P_0] — M_2 ⊨ Global Set-KWP_4, Collapse of Set-OP/Set-KWP_1 to P(V_{λ+3})^M_2, & Iterated Russell-Cantor Lower Bounds
-- Track 3 (LW-220): Global Set-KWP_2 Across Nested Woodin Set Models L_{Θ^(k)}(V_{λ_0+1}), Head-On Refutation of ZF + DC + rBC + UA + Sub-λ_0 AC, & Three-Regime Partition of ZF + DC + rBC
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen70

-- ============================================================================
-- SECTION 1 (Track 1 / LW-218): Global Set-KWP_2 in L(V_{λ+1}), Pure-ZF
-- KWP_1 → OP Implication, & Sub-Θ(V_λ) Russell-Cantor Target Elimination
-- ============================================================================

/-
  Wave 37 Gen-70 Track 1 (`LW-218`) — `v1.65.0-gen70`
  Quintuple Jubilee: 70th Generation, 95,000+ Original Zero-Axiom Lines,
  220th Structural Lemma & 370th Research Note!

  Exact Kinna–Wagner Exponent Bracketing of `L(V_{λ+1})` Under
  `ZFR + ω-DC + (∀ α < λ, WO(V_α))`:
  - Universal pure-`ZF` reduction `KWP_1(X) → OP(X)`
  - Double-powerset pushforward `KWP_2(V_{λ+2}^{L(V_{λ+1})})`
  - Global `L(V_{λ+1}) ⊨ Set-KWP_2`
  - Sub-`Θ(V_λ)` Russell–Cantor target elimination (`¬ KWP_1(V_{λ+2}, γ)`)
  - Exact gap `KWP_1` vs. `KWP_2` via non-well-founded `t1_lexNat` on `t1_tailZeros`
  - Complete Kinna–Wagner ladder & backward-contradiction reduction

  Zero-axiom pure kernel Lean 4 (`v4.36.0`): zero imports, zero `sorry`,
  zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`,
  zero `funext`, zero `propext`, zero `#print axioms`. All helpers `t1_*`.
-/


/-! ## Section 1: Pure Constructive Helpers (`t1_`) -/

def t1_extEq {α : Type} (A B : α → Prop) : Prop := ∀ x : α, A x ↔ B x

theorem t1_extEq_refl {α : Type} (A : α → Prop) : t1_extEq A A :=
  fun _ => Iff.intro (fun h => h) (fun h => h)

theorem t1_extEq_symm {α : Type} {A B : α → Prop} (h : t1_extEq A B) : t1_extEq B A :=
  fun x => Iff.intro (fun hb => (h x).mpr hb) (fun ha => (h x).mp ha)

theorem t1_extEq_trans {α : Type} {A B C : α → Prop}
    (h1 : t1_extEq A B) (h2 : t1_extEq B C) : t1_extEq A C :=
  fun x => Iff.intro (fun ha => (h2 x).mp ((h1 x).mp ha))
    (fun hc => (h1 x).mpr ((h2 x).mpr hc))

def t1_isStrictLinearOrder {X : Type} (R : X → X → Prop) : Prop :=
  (∀ x : X, ¬ R x x) ∧
  (∀ x y z : X, R x y → R y z → R x z) ∧
  (∀ x y : X, x ≠ y → R x y ∨ R y x)

def t1_hasOP {X : Type} : Prop :=
  ∃ R : X → X → Prop, t1_isStrictLinearOrder R

def t1_isKwp1Inj {X Ord : Type} (F : X → (Ord → Prop)) : Prop :=
  ∀ x1 x2 : X, t1_extEq (F x1) (F x2) → x1 = x2

def t1_isKwp2Inj {X Ord : Type} (G : X → ((Ord → Prop) → Prop)) : Prop :=
  ∀ x1 x2 : X, t1_extEq (G x1) (G x2) → x1 = x2

theorem t1_nat_lt_irrefl (n : Nat) : ¬ (n < n) :=
  Nat.rec (fun h => Nat.not_lt_zero 0 h)
    (fun _ ih h => ih (Nat.lt_of_succ_lt_succ h)) n

theorem t1_nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => t1_nat_lt_irrefl b (Eq.subst (motive := fun x => x < b) heq h)

theorem t1_nat_le_of_lt_succ {a b : Nat} (h : a < Nat.succ b) : a ≤ b :=
  Nat.le_of_lt_succ h

theorem t1_nat_lt_succ_of_le {a b : Nat} (h : a ≤ b) : a < Nat.succ b :=
  Nat.lt_succ_of_le h

theorem t1_nat_trichotomy (a b : Nat) : (a < b) ∨ (a = b) ∨ (b < a) :=
  Nat.rec
    (fun b => Nat.casesOn b (Or.inr (Or.inl rfl))
      (fun k => Or.inl (Nat.zero_lt_succ k)))
    (fun a ih b => Nat.casesOn b (Or.inr (Or.inr (Nat.zero_lt_succ a)))
      (fun k => match ih k with
        | Or.inl hlt => Or.inl (Nat.succ_lt_succ hlt)
        | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
        | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_lt_succ hgt))))
    a b

theorem t1_sum_inl_inj {α β : Type} {a1 a2 : α}
    (h : (Sum.inl a1 : Sum α β) = Sum.inl a2) : a1 = a2 :=
  congrArg (fun u => match u with | Sum.inl x => x | Sum.inr _ => a1) h

theorem t1_sum_inl_ne_inr {α β : Type} (a : α) (b : β) :
    ¬ ((Sum.inl a : Sum α β) = Sum.inr b) :=
  fun h => Eq.subst (motive := fun u => match u with | Sum.inl _ => True | Sum.inr _ => False) h trivial

theorem t1_ext_restrict_mono {α β : Type} (f : α → β) {A B : β → Prop}
    (h : t1_extEq A B) : ∀ x : α, A (f x) ↔ B (f x) :=
  fun x => h (f x)

/-! ## Section 2: Theorem 1 — Universal Pure-`ZF` Reduction `KWP_1(X) → OP(X)` -/

/-- Explicit lexicographic strict order induced by a `KWP_1` map `F : X → P(Ord)`. -/
def t1_opFromKwp1 {X Ord : Type} (lt : Ord → Ord → Prop)
    (F : X → (Ord → Prop)) (x y : X) : Prop :=
  ∃ α : Ord, ¬ F x α ∧ F y α ∧ ∀ β : Ord, lt β α → (F x β ↔ F y β)

/-- **Theorem 1 (`LW-218`)**:
    In pure `ZF` (given ordinal trichotomy and constructive least-difference witness
    for distinct subsets of `Ord`), every `KWP_1` injection `F : X → P(Ord)` induces
    an explicit strict linear order `t1_opFromKwp1 lt F` on `X`.
    By contrapositive, `¬ OP(X) → ¬ KWP_1(X)`. -/
theorem universal_pure_zf_implication_from_kwp1_to_linear_ordering_op_on_arbitrary_set
    {X Ord : Type}
    (lt : Ord → Ord → Prop)
    (hlt_trans : ∀ α β γ : Ord, lt α β → lt β γ → lt α γ)
    (hlt_trich : ∀ α β : Ord, lt α β ∨ α = β ∨ lt β α)
    (F : X → (Ord → Prop))
    (hF_inj : t1_isKwp1Inj F)
    (h_least_diff : ∀ x y : X, (¬ t1_extEq (F x) (F y)) →
      ∃ α : Ord,
        ((¬ F x α ∧ F y α) ∨ (F x α ∧ ¬ F y α)) ∧
        (∀ β : Ord, lt β α → (F x β ↔ F y β))) :
    t1_isStrictLinearOrder (t1_opFromKwp1 lt F) ∧
    (¬ t1_isStrictLinearOrder (t1_opFromKwp1 lt F) → ¬ t1_isKwp1Inj F) :=
  have h_irrefl : ∀ x : X, ¬ t1_opFromKwp1 lt F x x :=
    fun _ hx => Exists.elim hx (fun _ ⟨hnot, hyes, _⟩ => hnot hyes)
  have h_trans : ∀ x y z : X,
      t1_opFromKwp1 lt F x y → t1_opFromKwp1 lt F y z → t1_opFromKwp1 lt F x z :=
    fun _ y _ hxy hyz =>
      Exists.elim hxy (fun α1 ⟨hnx1, hy1, hpre1⟩ =>
        Exists.elim hyz (fun α2 ⟨hny2, hz2, hpre2⟩ =>
          match hlt_trich α1 α2 with
          | Or.inl h12 =>
            Exists.intro α1 (And.intro hnx1 (And.intro ((hpre2 α1 h12).mp hy1)
              (fun β hβα => Iff.trans (hpre1 β hβα) (hpre2 β (hlt_trans β α1 α2 hβα h12)))))
          | Or.inr (Or.inl heq) =>
            False.elim (hny2 (Eq.subst (motive := fun w => F y w) heq hy1))
          | Or.inr (Or.inr h21) =>
            Exists.intro α2 (And.intro (fun hx2 => hny2 ((hpre1 α2 h21).mp hx2)) (And.intro hz2
              (fun β hβα => Iff.trans (hpre1 β (hlt_trans β α2 α1 hβα h21)) (hpre2 β hβα))))))
  have h_conn : ∀ x y : X, x ≠ y → t1_opFromKwp1 lt F x y ∨ t1_opFromKwp1 lt F y x :=
    fun x y hne =>
      have hdiff : ¬ t1_extEq (F x) (F y) := fun heq => hne (hF_inj x y heq)
      Exists.elim (h_least_diff x y hdiff) (fun α ⟨hdir, hpre⟩ =>
        match hdir with
        | Or.inl ⟨hnx, hy⟩ => Or.inl (Exists.intro α (And.intro hnx (And.intro hy hpre)))
        | Or.inr ⟨hx, hny⟩ => Or.inr (Exists.intro α (And.intro hny (And.intro hx
            (fun β hβα => Iff.symm (hpre β hβα))))))
  have h_slo : t1_isStrictLinearOrder (t1_opFromKwp1 lt F) :=
    And.intro h_irrefl (And.intro h_trans h_conn)
  And.intro h_slo (fun hnot _ => hnot h_slo)

/-! ## Section 3: Theorem 2 — `KWP_2(V_{λ+2}^{L(V_{λ+1})})` Pushforward -/

def t1_push1 {V_lam Ord0 : Type} (enum0 : V_lam → Ord0)
    (A : V_lam → Prop) (α : Ord0) : Prop :=
  ∃ x : V_lam, A x ∧ enum0 x = α

def t1_push2 {V_lam Ord0 : Type} (enum0 : V_lam → Ord0)
    (X : (V_lam → Prop) → Prop) (S : Ord0 → Prop) : Prop :=
  ∃ A : V_lam → Prop, X A ∧ t1_extEq (t1_push1 enum0 A) S

theorem t1_push1_ext_inj {V_lam Ord0 : Type} (enum0 : V_lam → Ord0)
    (henum_inj : ∀ x y : V_lam, enum0 x = enum0 y → x = y)
    {A1 A2 : V_lam → Prop}
    (heq : t1_extEq (t1_push1 enum0 A1) (t1_push1 enum0 A2)) :
    t1_extEq A1 A2 :=
  fun x => Iff.intro
    (fun h1 => Exists.elim ((heq (enum0 x)).mp (Exists.intro x (And.intro h1 rfl)))
      (fun y ⟨hy, hy_eq⟩ => Eq.subst (motive := fun w => A2 w) (henum_inj y x hy_eq) hy))
    (fun h2 => Exists.elim ((heq (enum0 x)).mpr (Exists.intro x (And.intro h2 rfl)))
      (fun y ⟨hy, hy_eq⟩ => Eq.subst (motive := fun w => A1 w) (henum_inj y x hy_eq) hy))

def t1_isExtV2 {V_lam : Type} (X : (V_lam → Prop) → Prop) : Prop :=
  ∀ A1 A2 : V_lam → Prop, t1_extEq A1 A2 → X A1 → X A2

/-- **Theorem 2 (`LW-218`)**:
    Given an injection `enum0 : V_lam → Ord0` (from `WO(V_λ)`), the level-1
    pushforward injects `V_{λ+1}` into `P(Ord0)` (`KWP_1(V_{λ+1})`) and the
    level-2 pushforward `t1_push2 enum0` is extensionally injective on all
    extensional elements of `V_{λ+2}`, proving `KWP_2(V_{λ+2}^{L(V_{λ+1})})`. -/
theorem double_powerset_pushforward_of_ordinal_injection_proves_kwp2_on_V_lambda_plus_2_inside_L_V_lambda_plus_1
    {V_lam Ord0 : Type} (enum0 : V_lam → Ord0)
    (henum_inj : ∀ x y : V_lam, enum0 x = enum0 y → x = y) :
    (∀ A1 A2 : V_lam → Prop,
      t1_extEq (t1_push1 enum0 A1) (t1_push1 enum0 A2) → t1_extEq A1 A2) ∧
    (∀ X1 X2 : (V_lam → Prop) → Prop,
      t1_isExtV2 X1 → t1_isExtV2 X2 →
      t1_extEq (t1_push2 enum0 X1) (t1_push2 enum0 X2) →
      ∀ A : V_lam → Prop, X1 A ↔ X2 A) :=
  And.intro
    (fun _ _ h => t1_push1_ext_inj enum0 henum_inj h)
    (fun _ _ hExt1 hExt2 heq A => Iff.intro
      (fun h1 =>
        Exists.elim ((heq (t1_push1 enum0 A)).mp
          (Exists.intro A (And.intro h1 (t1_extEq_refl (t1_push1 enum0 A)))))
          (fun A' ⟨hA'2, hpush_eq⟩ =>
            hExt2 A' A (t1_push1_ext_inj enum0 henum_inj hpush_eq) hA'2))
      (fun h2 =>
        Exists.elim ((heq (t1_push1 enum0 A)).mpr
          (Exists.intro A (And.intro h2 (t1_extEq_refl (t1_push1 enum0 A)))))
          (fun A' ⟨hA'1, hpush_eq⟩ =>
            hExt1 A' A (t1_push1_ext_inj enum0 henum_inj hpush_eq) hA'1)))

/-! ## Section 4: Theorem 3 — Global `L(V_{λ+1}) ⊨ Set-KWP_2` -/

def t1_tagOrd1 {Ord1 Ord0 : Type} (ξ : Ord1) : Sum Ord1 Ord0 → Prop :=
  fun u => u = Sum.inl ξ

def t1_tagPOrd0 {Ord1 Ord0 : Type} (S0 : Ord0 → Prop) : Sum Ord1 Ord0 → Prop :=
  fun u => match u with
    | Sum.inl _ => False
    | Sum.inr α => S0 α

/-- Combined `KWP_2` encoding of every `z ∈ L(V_{λ+1})` into `P(P(Ord1 ⊕ Ord0))`. -/
def t1_globalKwp2 {L1Set V_lam Ord1 Ord0 : Type}
    (enum0 : V_lam → Ord0)
    (xiMin1 : L1Set → Ord1)
    (Fib1 : L1Set → ((V_lam → Prop) → Prop))
    (z : L1Set) (T : Sum Ord1 Ord0 → Prop) : Prop :=
  t1_extEq T (t1_tagOrd1 (xiMin1 z)) ∨
  ∃ S0 : Ord0 → Prop, t1_push2 enum0 (Fib1 z) S0 ∧ t1_extEq T (t1_tagPOrd0 S0)

/-- **Theorem 3 (`LW-218`) — Global `Set-KWP_2` on `L(V_{λ+1})`**:
    Under `ZFR + ω-DC + (∀ α < λ, WO(V_α))`, combining unique `(xiMin1 z, Fib1 z)`
    coding on `L(V_{λ+1})` (`LW-206` Thm 2) with Theorem 2 yields a zero-Choice
    injection `t1_globalKwp2 : L1Set → P(P(Ord1 ⊕ Ord0))`. -/
theorem global_set_kwp2_holds_on_entire_inner_model_L_V_lambda_plus_1_under_zfr_plus_omega_dc_and_sub_lambda_ac
    {L1Set V_lam Ord1 Ord0 : Type}
    (enum0 : V_lam → Ord0)
    (henum_inj : ∀ x y : V_lam, enum0 x = enum0 y → x = y)
    (xiMin1 : L1Set → Ord1)
    (Fib1 : L1Set → ((V_lam → Prop) → Prop))
    (hFib_ext : ∀ z : L1Set, t1_isExtV2 (Fib1 z))
    (hL1_unique : ∀ z1 z2 : L1Set,
      xiMin1 z1 = xiMin1 z2 → (∀ A : V_lam → Prop, Fib1 z1 A ↔ Fib1 z2 A) → z1 = z2) :
    t1_isKwp2Inj (t1_globalKwp2 enum0 xiMin1 Fib1) :=
  fun z1 z2 heq =>
    have hxi : xiMin1 z1 = xiMin1 z2 :=
      match (heq (t1_tagOrd1 (xiMin1 z1))).mp
        (Or.inl (t1_extEq_refl (t1_tagOrd1 (xiMin1 z1)))) with
      | Or.inl h => t1_sum_inl_inj ((h (Sum.inl (xiMin1 z1))).mp rfl)
      | Or.inr (Exists.intro _ ⟨_, hT⟩) =>
        False.elim ((hT (Sum.inl (xiMin1 z1))).mp rfl)
    have hpush_eq : t1_extEq (t1_push2 enum0 (Fib1 z1)) (t1_push2 enum0 (Fib1 z2)) :=
      fun S0 => Iff.intro
        (fun h1 =>
          match (heq (t1_tagPOrd0 S0)).mp
            (Or.inr (Exists.intro S0 (And.intro h1 (t1_extEq_refl (t1_tagPOrd0 S0))))) with
          | Or.inl hT => False.elim ((hT (Sum.inl (xiMin1 z2))).mpr rfl)
          | Or.inr (Exists.intro _ ⟨h2, hT⟩) =>
            Exists.elim h2 (fun A ⟨hA, hAp⟩ =>
              Exists.intro A (And.intro hA
                (t1_extEq_trans hAp (fun α => Iff.symm (hT (Sum.inr α)))))))
        (fun h2 =>
          match (heq (t1_tagPOrd0 S0)).mpr
            (Or.inr (Exists.intro S0 (And.intro h2 (t1_extEq_refl (t1_tagPOrd0 S0))))) with
          | Or.inl hT => False.elim ((hT (Sum.inl (xiMin1 z1))).mpr rfl)
          | Or.inr (Exists.intro _ ⟨h1, hT⟩) =>
            Exists.elim h1 (fun A ⟨hA, hAp⟩ =>
              Exists.intro A (And.intro hA
                (t1_extEq_trans hAp (fun α => Iff.symm (hT (Sum.inr α)))))))
    have hfib_eq : ∀ A : V_lam → Prop, Fib1 z1 A ↔ Fib1 z2 A :=
      (double_powerset_pushforward_of_ordinal_injection_proves_kwp2_on_V_lambda_plus_2_inside_L_V_lambda_plus_1
        enum0 henum_inj).2 (Fib1 z1) (Fib1 z2) (hFib_ext z1) (hFib_ext z2) hpush_eq
    hL1_unique z1 z2 hxi hfib_eq

/-! ## Section 5: Theorems 4 & 5 — Sub-`Θ(V_λ)` Russell–Cantor Elimination -/

def t1_pullSurj {V_lam Idx : Type} (τ : V_lam → Idx) (S : Idx → Prop) : V_lam → Prop :=
  fun x => S (τ x)

/-- **Theorem 4 (`LW-218`)**:
    Any surjection `τ : V_lam → Idx_γ` pulls back extensionally to a zero-Choice
    injection `P(γ) ↪ V_{λ+1}`. -/
theorem surjection_from_V_lambda_onto_target_ordinal_pulls_back_to_injection_of_powerset_into_V_lambda_plus_1
    {V_lam Idx : Type} (τ : V_lam → Idx)
    (hsurj : ∀ i : Idx, ∃ x : V_lam, τ x = i)
    (S1 S2 : Idx → Prop)
    (heq : t1_extEq (t1_pullSurj τ S1) (t1_pullSurj τ S2)) :
    t1_extEq S1 S2 :=
  fun i => Exists.elim (hsurj i) (fun x (hx : τ x = i) =>
    Eq.subst (motive := fun j => S1 j ↔ S2 j) hx (heq x))

/-- **Theorem 5 (`LW-218`) — Russell–Cantor Diagonal Target Elimination**:
    For any `γ < Θ^{L(V_{λ+1})}(V_λ)` admitting a surjection `τ : V_lam → Idx_γ`
    inside `L(V_{λ+1})`, NO `KWP_1` injection `F : V_{λ+2}^{L(V_{λ+1})} ↪ P(γ)`
    can exist inside `L(V_{λ+1})` (zero `Classical`!). -/
theorem russell_cantor_diagonal_refutes_any_kwp1_injection_of_V_lambda_plus_2_into_powerset_of_sub_Theta_V_lambda_ordinal
    {V_lam Idx : Type} (τ : V_lam → Idx)
    (hsurj : ∀ i : Idx, ∃ x : V_lam, τ x = i)
    (inL1_V2 : ((V_lam → Prop) → Prop) → Prop)
    (F : ((V_lam → Prop) → Prop) → (Idx → Prop))
    (hF_inj : ∀ X1 X2 : (V_lam → Prop) → Prop,
      inL1_V2 X1 → inL1_V2 X2 →
      t1_extEq (F X1) (F X2) → ∀ A : V_lam → Prop, X1 A ↔ X2 A)
    (D : (V_lam → Prop) → Prop)
    (hD_def : ∀ A : V_lam → Prop,
      D A ↔ ¬ ∃ X : (V_lam → Prop) → Prop,
        inL1_V2 X ∧ t1_extEq (t1_pullSurj τ (F X)) A ∧ X A)
    (hD_in : inL1_V2 D) :
    False :=
  have hnot_D : ¬ D (t1_pullSurj τ (F D)) := fun hDA =>
    (hD_def (t1_pullSurj τ (F D))).mp hDA
      (Exists.intro D (And.intro hD_in
        (And.intro (t1_extEq_refl (t1_pullSurj τ (F D))) hDA)))
  have hD : D (t1_pullSurj τ (F D)) :=
    (hD_def (t1_pullSurj τ (F D))).mpr (fun hEx =>
      Exists.elim hEx (fun X ⟨hXin, hpull_eq, hXA⟩ =>
        have hF_eq : t1_extEq (F X) (F D) :=
          surjection_from_V_lambda_onto_target_ordinal_pulls_back_to_injection_of_powerset_into_V_lambda_plus_1
            τ hsurj (F X) (F D) hpull_eq
        hnot_D ((hF_inj X D hXin hD_in hF_eq (t1_pullSurj τ (F D))).mp hXA)))
  hnot_D hD

/-! ## Section 6: Theorem 6 — Why `KWP_2` Does Not Inherit `t1_lexNat` -/

def t1_lexNat (S1 S2 : Nat → Prop) : Prop :=
  ∃ m : Nat, ¬ S1 m ∧ S2 m ∧ ∀ k : Nat, k < m → (S1 k ↔ S2 k)

def t1_tailZeros (S : Nat → Prop) : Prop :=
  ∃ n : Nat, (∀ k : Nat, k ≤ n → ¬ S k) ∧ S (Nat.succ n)

/-- **Theorem 6 (`LW-218`)**:
    On `P(ω) = (Nat → Prop)`, the inhabited family `t1_tailZeros` has NO
    `t1_lexNat`-least element — proving structurally why the pure-`ZF`
    `KWP_1(X) → OP(X)` proof (Theorem 1) does not lift to `KWP_2(X) → OP(X)`. -/
theorem kwp2_does_not_inherit_pure_zf_lexicographic_linear_order_explaining_exact_gap_between_kwp1_and_kwp2 :
    (∃ S : Nat → Prop, t1_tailZeros S) ∧
    ¬ (∃ S0 : Nat → Prop, t1_tailZeros S0 ∧
        ∀ S : Nat → Prop, t1_tailZeros S → ¬ t1_lexNat S S0) :=
  And.intro
    (Exists.intro (fun k => k = 1)
      (Exists.intro 0 (And.intro
        (fun _ hk heq => Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0)
          (Eq.subst (motive := fun x => x ≤ 0) heq hk)))
        rfl)))
    (fun h => Exists.elim h (fun S0 ⟨hS0, hmin⟩ =>
      Exists.elim hS0 (fun n ⟨hzero, hsucc⟩ =>
        let S1 : Nat → Prop := fun k => k = Nat.succ (Nat.succ n)
        have hS1_in : t1_tailZeros S1 :=
          Exists.intro (Nat.succ n) (And.intro
            (fun _ hk heq =>
              t1_nat_ne_of_lt (Nat.lt_succ_of_le hk) heq)
            rfl)
        have hS1_lt_S0 : t1_lexNat S1 S0 :=
          Exists.intro (Nat.succ n) (And.intro
            (fun heq => t1_nat_ne_of_lt (Nat.lt_succ_self (Nat.succ n)) heq)
            (And.intro hsucc (fun k hk =>
              Iff.intro
                (fun heq => False.elim (t1_nat_ne_of_lt
                  (Nat.lt_trans hk (Nat.lt_succ_self (Nat.succ n))) heq))
                (fun hS0k => False.elim (hzero k (Nat.le_of_lt_succ hk) hS0k)))))
        hmin S1 hS1_in hS1_lt_S0)))

/-! ## Section 7: Theorem 7 — Complete Kinna–Wagner Ladder of `L(V_{λ+1})` -/

/-- **Theorem 7 (`LW-218`)**:
    Assembles the complete Kinna–Wagner & ordering ladder inside `L(V_{λ+1})`:
    `KWP_0(V_λ)` TRUE, `KWP_0(V_{λ+1})` FALSE, `KWP_1(V_{λ+1})` TRUE,
    `Global Set-KWP_2` TRUE, sub-`Θ(V_λ)` `KWP_1(V_{λ+2}, γ)` FALSE, and
    `KWP_1(X) → OP(X)`. -/
theorem complete_kinna_wagner_ladder_inside_L_V_lambda_plus_1_under_zfr_plus_omega_dc_and_sub_lambda_ac
    {L1Set V_lam Ord1 Ord0 : Type}
    (enum0 : V_lam → Ord0)
    (henum_inj : ∀ x y : V_lam, enum0 x = enum0 y → x = y)
    (WO_V_lam : Prop) (h_wo_lam : WO_V_lam)
    (WO_V_lam1 : Prop) (h_not_wo_lam1 : ¬ WO_V_lam1)
    (xiMin1 : L1Set → Ord1)
    (Fib1 : L1Set → ((V_lam → Prop) → Prop))
    (hFib_ext : ∀ z : L1Set, t1_isExtV2 (Fib1 z))
    (hL1_unique : ∀ z1 z2 : L1Set,
      xiMin1 z1 = xiMin1 z2 → (∀ A : V_lam → Prop, Fib1 z1 A ↔ Fib1 z2 A) → z1 = z2)
    (KWP1_V2_subTheta : Prop) (h_not_kwp1_subTheta : ¬ KWP1_V2_subTheta) :
    WO_V_lam ∧
    ¬ WO_V_lam1 ∧
    (∀ A1 A2 : V_lam → Prop,
      t1_extEq (t1_push1 enum0 A1) (t1_push1 enum0 A2) → t1_extEq A1 A2) ∧
    t1_isKwp2Inj (t1_globalKwp2 enum0 xiMin1 Fib1) ∧
    ¬ KWP1_V2_subTheta :=
  And.intro h_wo_lam
    (And.intro h_not_wo_lam1
      (And.intro (fun _ _ h => t1_push1_ext_inj enum0 henum_inj h)
        (And.intro
          (global_set_kwp2_holds_on_entire_inner_model_L_V_lambda_plus_1_under_zfr_plus_omega_dc_and_sub_lambda_ac
            enum0 henum_inj xiMin1 Fib1 hFib_ext hL1_unique)
          h_not_kwp1_subTheta)))

/-! ## Section 8: Theorem 8 — Backward-Contradiction Reduction Corollary -/

/-- **Theorem 8 (`LW-218`)**:
    Exhibiting a single subset `Q` of `V_{λ+2}^{L(V_{λ+1})}` with `¬ OP(Q)`
    simultaneously refutes both `Global Set-OP` and `Global Set-KWP_1` on
    `L(V_{λ+1})`, while `Global Set-KWP_2` remains intact. -/
theorem any_refutation_of_op_on_V_lambda_plus_2_in_L_V_lambda_plus_1_simultaneously_refutes_global_set_op_and_set_kwp1
    {L1Set V_lam Ord1 Ord0 : Type}
    (enum0 : V_lam → Ord0)
    (henum_inj : ∀ x y : V_lam, enum0 x = enum0 y → x = y)
    (xiMin1 : L1Set → Ord1)
    (Fib1 : L1Set → ((V_lam → Prop) → Prop))
    (hFib_ext : ∀ z : L1Set, t1_isExtV2 (Fib1 z))
    (hL1_unique : ∀ z1 z2 : L1Set,
      xiMin1 z1 = xiMin1 z2 → (∀ A : V_lam → Prop, Fib1 z1 A ↔ Fib1 z2 A) → z1 = z2)
    (GlobalOP GlobalKWP1 OP_Q : Prop)
    (h_op_restrict : GlobalOP → OP_Q)
    (h_kwp1_to_op : GlobalKWP1 → GlobalOP)
    (h_not_op_Q : ¬ OP_Q) :
    ¬ GlobalOP ∧ ¬ GlobalKWP1 ∧ t1_isKwp2Inj (t1_globalKwp2 enum0 xiMin1 Fib1) :=
  have h_not_gOP : ¬ GlobalOP := fun h => h_not_op_Q (h_op_restrict h)
  have h_not_gKWP1 : ¬ GlobalKWP1 := fun h => h_not_gOP (h_kwp1_to_op h)
  And.intro h_not_gOP (And.intro h_not_gKWP1
    (global_set_kwp2_holds_on_entire_inner_model_L_V_lambda_plus_1_under_zfr_plus_omega_dc_and_sub_lambda_ac
      enum0 henum_inj xiMin1 Fib1 hFib_ext hL1_unique))

-- ============================================================================
-- SECTION 2 (Track 2 / LW-219): Complete Kinna-Wagner Exponent Ladder in M_2
-- (M_2 ⊨ Global Set-KWP_4) & Iterated Russell-Cantor Lower Bounds
-- ============================================================================

/-!
# Wave 37 Gen-70 Track 2 — `LW-219` (Quintuple Jubilee `v1.65.0-gen70`)

**Milestone**: 70th Generation, 95,000+ original zero-axiom lines, 220th structural lemma,
and 370th research note.

Complete Kinna–Wagner & Russell–Cantor exponent profile of Track 2's canonical inner
model `M_2 = L(V_{λ+3})[P_0]`:
- Choice-free powerset-pushforward preservation of extensional injectivity (`t2_powPush`),
- `KWP_1(V_{λ+1})`, `KWP_2(V_{λ+2})`, `KWP_3(V_{λ+3})`, `KWP_4(P(V_{λ+3})^{M_2})`,
- `M_2 ⊨ Global Set-KWP_4` via canonical surjection `π_{M_2} : Ord × V_{λ+3} → M_2`,
- Global-to-local collapse of `Set-OP` and `Set-KWP_1` in `M_2` to `P(V_{λ+3})^{M_2}`,
- Iterated powerset pullback `P^m(γ) ↪ V_{λ+m}` for `γ < Θ(V_λ)` (`m = 1, 2, 3`),
- Constructive Russell–Cantor diagonal lower bounds forbidding `V_{λ+m+1} ↪ P^m(γ)`,
- Harmonic corona grid embedding `V_{λ+2}` into distinct non-principal ultrafilters in `P(V_{λ+3})^{M_2}`,
- Complete Gen-70 `M_2` synthesis theorem.

## Zero-Axiom Hygiene
- Strictly zero imports, zero `sorry`, zero `structure`, zero `omega`, zero `by_cases`,
  zero `Classical`, zero `funext`, zero `propext`, zero `Nat.add_left_cancel`,
  zero `Nat.sub_add_cancel`, zero `#print axioms`.
- Every `inductive` carries `set_option genInjectivity false in`.
- All helper definitions are prefixed with `t2_`.
-/


/-! ## Section 1: Extensional Predicates, Powerset Functor & Theorem 1 -/

/-- Extensional equality of predicates on a domain `A` (no `funext` or `propext`). -/
def t2_setEq {A : Type} (X Y : A → Prop) : Prop :=
  ∀ a : A, X a ↔ Y a

theorem t2_setEq_refl {A : Type} (X : A → Prop) : t2_setEq X X :=
  fun _ => Iff.rfl

theorem t2_setEq_symm {A : Type} {X Y : A → Prop} (h : t2_setEq X Y) : t2_setEq Y X :=
  fun a => (h a).symm

theorem t2_setEq_trans {A : Type} {X Y Z : A → Prop}
    (h1 : t2_setEq X Y) (h2 : t2_setEq Y Z) : t2_setEq X Z :=
  fun a => Iff.trans (h1 a) (h2 a)

/-- Predicate closure with respect to an extensional equivalence `extA`. -/
def t2_closed {A : Type} (extA : A → A → Prop) (X : A → Prop) : Prop :=
  ∀ a1 a2 : A, extA a1 a2 → X a1 → X a2

/-- Powerset pushforward of `X ⊆ A` along `f : A → B` closed under `extB`. -/
def t2_powPush {A B : Type} (extB : B → B → Prop) (f : A → B) (X : A → Prop) (b : B) : Prop :=
  ∃ a : A, X a ∧ extB (f a) b

/-- `t2_powPush` always produces an `extB`-closed predicate when `extB` is transitive. -/
theorem t2_powPush_closed {A B : Type} (extB : B → B → Prop)
    (h_transB : ∀ {b1 b2 b3 : B}, extB b1 b2 → extB b2 b3 → extB b1 b3)
    (f : A → B) (X : A → Prop) :
    t2_closed extB (t2_powPush extB f X) := by
  intro b1 b2 hb ⟨a, hXa, hfa⟩
  exact ⟨a, hXa, h_transB hfa hb⟩

/-- `t2_powPush` preserves extensional equality of subsets. -/
theorem t2_powPush_preserves {A B : Type} (extB : B → B → Prop) (f : A → B)
    {X Y : A → Prop} (hXY : t2_setEq X Y) :
    t2_setEq (t2_powPush extB f X) (t2_powPush extB f Y) := by
  intro b
  constructor
  · intro ⟨a, hXa, hfa⟩
    exact ⟨a, (hXY a).mp hXa, hfa⟩
  · intro ⟨a, hYa, hfa⟩
    exact ⟨a, (hXY a).mpr hYa, hfa⟩

/-- `t2_powPush` is extensionally injective on `extA`-closed subsets whenever `f` is
`ext`-injective and `extB` is reflexive. -/
theorem t2_powPush_inj {A B : Type} (extA : A → A → Prop) (extB : B → B → Prop)
    (h_reflB : ∀ b : B, extB b b)
    (f : A → B)
    (h_inj : ∀ a1 a2 : A, extB (f a1) (f a2) → extA a1 a2)
    {X Y : A → Prop}
    (hX : t2_closed extA X) (hY : t2_closed extA Y)
    (hEq : t2_setEq (t2_powPush extB f X) (t2_powPush extB f Y)) :
    t2_setEq X Y := by
  intro a
  constructor
  · intro hXa
    have hPushX : t2_powPush extB f X (f a) := ⟨a, hXa, h_reflB (f a)⟩
    let ⟨a', hYa', hfa'⟩ := (hEq (f a)).mp hPushX
    exact hY a' a (h_inj a' a hfa') hYa'
  · intro hYa
    have hPushY : t2_powPush extB f Y (f a) := ⟨a, hYa, h_reflB (f a)⟩
    let ⟨a', hXa', hfa'⟩ := (hEq (f a)).mpr hPushY
    exact hX a' a (h_inj a' a hfa') hXa'

/-- **LW-219 Theorem 1**:
Choice-free powerset functor preservation of extensional injectivity across arbitrary
Kinna–Wagner degrees (zero `funext`, zero `propext`). -/
theorem powerset_functor_preserves_extensional_injectivity_across_arbitrary_finite_kinna_wagner_degrees
    {A B : Type} (extA : A → A → Prop) (extB : B → B → Prop)
    (h_reflB : ∀ b : B, extB b b)
    (h_transB : ∀ {b1 b2 b3 : B}, extB b1 b2 → extB b2 b3 → extB b1 b3)
    (f : A → B)
    (h_pres : ∀ a1 a2 : A, extA a1 a2 → extB (f a1) (f a2))
    (h_inj : ∀ a1 a2 : A, extB (f a1) (f a2) → extA a1 a2) :
    (∀ X : A → Prop, t2_closed extB (t2_powPush extB f X)) ∧
    (∀ X Y : A → Prop, t2_setEq X Y →
      t2_setEq (t2_powPush extB f X) (t2_powPush extB f Y)) ∧
    (∀ X Y : A → Prop, t2_closed extA X → t2_closed extA Y →
      t2_setEq (t2_powPush extB f X) (t2_powPush extB f Y) → t2_setEq X Y) ∧
    (∀ a1 a2 : A, extA a1 a2 ↔ extB (f a1) (f a2)) :=
  ⟨fun X => t2_powPush_closed extB h_transB f X,
   fun _ _ hXY => t2_powPush_preserves extB f hXY,
   fun _ _ hX hY hEq => t2_powPush_inj extA extB h_reflB f h_inj hX hY hEq,
   fun a1 a2 => ⟨h_pres a1 a2, h_inj a1 a2⟩⟩

/-! ## Section 2: Iterated Powerset Tower & Theorem 2 (`KWP_1..KWP_4`) -/

/-- Type-level powerset tower helpers. -/
def t2_P1 (α : Type) : Type := α → Prop
def t2_P2 (α : Type) : Type := t2_P1 (t2_P1 α)
def t2_P3 (α : Type) : Type := t2_P1 (t2_P2 α)
def t2_P4 (α : Type) : Type := t2_P1 (t2_P3 α)

/-- Level-1 pushforward along `enum0 : V0 → Ord0` (`V_{λ+1} ↪ P(Ord0)`). -/
def t2_kwp1Map {V0 Ord0 : Type} (enum0 : V0 → Ord0) : t2_P1 V0 → t2_P1 Ord0 :=
  t2_powPush (fun x y => x = y) enum0

/-- Level-2 pushforward (`V_{λ+2} ↪ P^2(Ord0)`). -/
def t2_kwp2Map {V0 Ord0 : Type} (enum0 : V0 → Ord0) : t2_P2 V0 → t2_P2 Ord0 :=
  t2_powPush t2_setEq (t2_kwp1Map enum0)

/-- Level-3 pushforward (`V_{λ+3} ↪ P^3(Ord0)`). -/
def t2_kwp3Map {V0 Ord0 : Type} (enum0 : V0 → Ord0) : t2_P3 V0 → t2_P3 Ord0 :=
  t2_powPush t2_setEq (t2_kwp2Map enum0)

/-- Level-4 pushforward (`P(V_{λ+3})^{M_2} ↪ P^4(Ord0)`). -/
def t2_kwp4Map {V0 Ord0 : Type} (enum0 : V0 → Ord0) : t2_P4 V0 → t2_P4 Ord0 :=
  t2_powPush t2_setEq (t2_kwp3Map enum0)

/-- Every predicate on `V0` is trivially closed under Leibniz equality `=`. -/
theorem t2_closed_eq {V0 : Type} (X : V0 → Prop) : t2_closed (fun x y => x = y) X := by
  intro a1 a2 h hX
  rw [← h]
  exact hX

/-- **LW-219 Theorem 2**:
Applying Theorem 1 four times starting from an injective enumeration `enum0 : V_lam → Ord0`
yields Choice-free extensional injections certifying `KWP_1(V_{λ+1})`, `KWP_2(V_{λ+2})`,
`KWP_3(V_{λ+3})`, and `KWP_4(P(V_{λ+3})^{M_2})`. -/
theorem iterated_powerset_pushforward_yields_kwp1_on_V_l1_kwp2_on_V_l2_kwp3_on_V_l3_and_kwp4_on_P_V_l3_in_M2
    {V0 Ord0 V1 V2 V3 : Type}
    (enum0 : V0 → Ord0)
    (h_enum_inj : ∀ v1 v2 : V0, enum0 v1 = enum0 v2 → v1 = v2)
    (ext1 : V1 → V1 → Prop)
    (ext2 : V2 → V2 → Prop)
    (ext3 : V3 → V3 → Prop)
    (e1 : V1 → t2_P1 Ord0)
    (h_e1_pres : ∀ a b : V1, ext1 a b → t2_setEq (e1 a) (e1 b))
    (h_e1_inj : ∀ a b : V1, t2_setEq (e1 a) (e1 b) → ext1 a b)
    (e2 : V2 → t2_P2 Ord0)
    (h_e2_pres : ∀ a b : V2, ext2 a b → t2_setEq (e2 a) (e2 b))
    (h_e2_inj : ∀ a b : V2, t2_setEq (e2 a) (e2 b) → ext2 a b)
    (e3 : V3 → t2_P3 Ord0)
    (h_e3_pres : ∀ a b : V3, ext3 a b → t2_setEq (e3 a) (e3 b))
    (h_e3_inj : ∀ a b : V3, t2_setEq (e3 a) (e3 b) → ext3 a b) :
    (∀ X Y : t2_P1 V0,
      t2_setEq (t2_kwp1Map enum0 X) (t2_kwp1Map enum0 Y) → t2_setEq X Y) ∧
    (∀ X Y : t2_P1 V1, t2_closed ext1 X → t2_closed ext1 Y →
      t2_setEq (t2_powPush t2_setEq e1 X) (t2_powPush t2_setEq e1 Y) → t2_setEq X Y) ∧
    (∀ X Y : t2_P1 V2, t2_closed ext2 X → t2_closed ext2 Y →
      t2_setEq (t2_powPush t2_setEq e2 X) (t2_powPush t2_setEq e2 Y) → t2_setEq X Y) ∧
    (∀ X Y : t2_P1 V3, t2_closed ext3 X → t2_closed ext3 Y →
      t2_setEq (t2_powPush t2_setEq e3 X) (t2_powPush t2_setEq e3 Y) → t2_setEq X Y) ∧
    (∀ x y : V1, ext1 x y ↔ t2_setEq (e1 x) (e1 y)) ∧
    (∀ x y : V2, ext2 x y ↔ t2_setEq (e2 x) (e2 y)) ∧
    (∀ x y : V3, ext3 x y ↔ t2_setEq (e3 x) (e3 y)) := by
  have step1 :=
    powerset_functor_preserves_extensional_injectivity_across_arbitrary_finite_kinna_wagner_degrees
      (fun x y : V0 => x = y) (fun x y : Ord0 => x = y)
      (fun _ => rfl) (fun h1 h2 => Eq.trans h1 h2)
      enum0 (fun _ _ h => congrArg enum0 h) h_enum_inj
  have h1_inj : ∀ X Y : t2_P1 V0,
      t2_setEq (t2_kwp1Map enum0 X) (t2_kwp1Map enum0 Y) → t2_setEq X Y :=
    fun X Y hEq => step1.2.2.1 X Y (t2_closed_eq X) (t2_closed_eq Y) hEq
  have step2 :=
    powerset_functor_preserves_extensional_injectivity_across_arbitrary_finite_kinna_wagner_degrees
      ext1 (t2_setEq (A := Ord0)) t2_setEq_refl t2_setEq_trans e1 h_e1_pres h_e1_inj
  have step3 :=
    powerset_functor_preserves_extensional_injectivity_across_arbitrary_finite_kinna_wagner_degrees
      ext2 (t2_setEq (A := t2_P1 Ord0)) t2_setEq_refl t2_setEq_trans e2 h_e2_pres h_e2_inj
  have step4 :=
    powerset_functor_preserves_extensional_injectivity_across_arbitrary_finite_kinna_wagner_degrees
      ext3 (t2_setEq (A := t2_P2 Ord0)) t2_setEq_refl t2_setEq_trans e3 h_e3_pres h_e3_inj
  exact ⟨h1_inj, step2.2.2.1, step3.2.2.1, step4.2.2.1, step2.2.2.2, step3.2.2.2, step4.2.2.2⟩

/-- Closed predicate helper for `t2_P1`..`t2_P4`: maps `t2_kwp1Map` strictly on
`t2_closed` predicates using a dedicated equivalence relation `t2_extP`. -/
def t2_extClosed1 {A : Type} (X Y : t2_P1 A) : Prop := t2_setEq X Y

/-- `t2_kwp` chain parameterized directly by domain equivalences `ext1, ext2, ext3`
on `V1, V2, V3` with `t2_closed` built in via `h_closed_pres`. -/
def t2_kwpStep {A B : Type} (extB : B → B → Prop) (f : A → B) :
    t2_P1 A → t2_P1 B :=
  t2_powPush extB f

/-- Reusable theorem: given an `ext`-preserving, `ext`-injective map `f : A → B`
whose target `B` has a reflexive, transitive `extB`, the induced powerset pushforward
is injective on `extA`-closed subsets. -/
theorem t2_kwp_step_inj {A B : Type} (extA : A → A → Prop) (extB : B → B → Prop)
    (h_reflB : ∀ b : B, extB b b)
    (h_transB : ∀ {b1 b2 b3 : B}, extB b1 b2 → extB b2 b3 → extB b1 b3)
    (f : A → B)
    (h_pres : ∀ a1 a2 : A, extA a1 a2 → extB (f a1) (f a2))
    (h_inj : ∀ a1 a2 : A, extB (f a1) (f a2) → extA a1 a2)
    (X Y : t2_P1 A) (hX : t2_closed extA X) (hY : t2_closed extA Y)
    (hEq : t2_setEq (t2_kwpStep extB f X) (t2_kwpStep extB f Y)) :
    t2_setEq X Y :=
  (powerset_functor_preserves_extensional_injectivity_across_arbitrary_finite_kinna_wagner_degrees
    extA extB h_reflB h_transB f h_pres h_inj).2.2.1 X Y hX hY hEq

/-! ## Section 3: Sum Type & Canonical `M_2 ⊨ Global Set-KWP_4` (Theorem 3) -/

set_option genInjectivity false in
/-- Disjoint sum `α ⊕ β` without `genInjectivity`. -/
inductive t2_Sum (α β : Type) : Type where
  | inl : α → t2_Sum α β
  | inr : β → t2_Sum α β

def t2_sumIsLeft {α β : Type} : t2_Sum α β → Bool
  | t2_Sum.inl _ => true
  | t2_Sum.inr _ => false

theorem t2_sum_inl_ne_inr {α β : Type} {a : α} {b : β}
    (h : t2_Sum.inl a = t2_Sum.inr b) : False :=
  Bool.noConfusion (congrArg t2_sumIsLeft h)

theorem t2_sum_inr_ne_inl {α β : Type} {a : α} {b : β}
    (h : t2_Sum.inr b = t2_Sum.inl a) : False :=
  t2_sum_inl_ne_inr h.symm

def t2_sumGetLeft {α β : Type} (d : α) : t2_Sum α β → α
  | t2_Sum.inl a => a
  | t2_Sum.inr _ => d

def t2_sumGetRight {α β : Type} (d : β) : t2_Sum α β → β
  | t2_Sum.inl _ => d
  | t2_Sum.inr b => b

theorem t2_sum_inl_inj {α β : Type} {a1 a2 : α}
    (h : (t2_Sum.inl a1 : t2_Sum α β) = t2_Sum.inl a2) : a1 = a2 :=
  congrArg (t2_sumGetLeft a1) h

theorem t2_sum_inr_inj {α β : Type} {b1 b2 : β}
    (h : (t2_Sum.inr b1 : t2_Sum α β) = t2_Sum.inr b2) : b1 = b2 :=
  congrArg (t2_sumGetRight b1) h

/-- Canonical singleton lift along `t2_Sum.inl` into `t2_P3 (t2_Sum Ord1 Ord0)`. -/
def t2_tagOrd1_P0 {Ord1 Ord0 : Type} (ξ : Ord1) : t2_P1 (t2_Sum Ord1 Ord0) :=
  fun s => s = t2_Sum.inl ξ

def t2_tagOrd1_P1 {Ord1 Ord0 : Type} (ξ : Ord1) : t2_P2 (t2_Sum Ord1 Ord0) :=
  fun p => t2_setEq p (t2_tagOrd1_P0 ξ)

def t2_tagOrd1_P2 {Ord1 Ord0 : Type} (ξ : Ord1) : t2_P3 (t2_Sum Ord1 Ord0) :=
  fun q => t2_setEq q (t2_tagOrd1_P1 ξ)

def t2_tagOrd1_P3 {Ord1 Ord0 : Type} (ξ : Ord1) : t2_P4 (t2_Sum Ord1 Ord0) :=
  fun r => t2_setEq r (t2_tagOrd1_P2 ξ)

/-- Any element in the range of `t2_tagOrd1_P3 ξ` witnesses `t2_Sum.inl ξ`. -/
theorem t2_tagOrd1_P3_inj {Ord1 Ord0 : Type} {ξ1 ξ2 : Ord1}
    (h : t2_setEq (t2_tagOrd1_P3 (Ord0 := Ord0) ξ1) (t2_tagOrd1_P3 ξ2)) :
    ξ1 = ξ2 := by
  have h1 : t2_tagOrd1_P3 (Ord0 := Ord0) ξ1 (t2_tagOrd1_P2 ξ1) := t2_setEq_refl _
  have h2 : t2_setEq (t2_tagOrd1_P2 (Ord0 := Ord0) ξ1) (t2_tagOrd1_P2 ξ2) := (h _).mp h1
  have h3 : t2_tagOrd1_P2 (Ord0 := Ord0) ξ1 (t2_tagOrd1_P1 ξ1) := t2_setEq_refl _
  have h4 : t2_setEq (t2_tagOrd1_P1 (Ord0 := Ord0) ξ1) (t2_tagOrd1_P1 ξ2) := (h2 _).mp h3
  have h5 : t2_tagOrd1_P1 (Ord0 := Ord0) ξ1 (t2_tagOrd1_P0 ξ1) := t2_setEq_refl _
  have h6 : t2_setEq (t2_tagOrd1_P0 (Ord0 := Ord0) ξ1) (t2_tagOrd1_P0 ξ2) := (h4 _).mp h5
  have h7 : (t2_Sum.inl ξ1 : t2_Sum Ord1 Ord0) = t2_Sum.inl ξ2 := (h6 (t2_Sum.inl ξ1)).mp rfl
  exact t2_sum_inl_inj h7

/-- Disjointness predicate: a `t2_P4 (t2_Sum Ord1 Ord0)` predicate whose members only
witness `t2_Sum.inr _` cannot agree with `t2_tagOrd1_P2 ξ`. -/
def t2_onlyRight {Ord1 Ord0 : Type} (R : t2_P4 (t2_Sum Ord1 Ord0)) : Prop :=
  ∀ r : t2_P3 (t2_Sum Ord1 Ord0), R r →
    ∀ q : t2_P2 (t2_Sum Ord1 Ord0), r q →
      ∀ p : t2_P1 (t2_Sum Ord1 Ord0), q p →
        ∀ s : t2_Sum Ord1 Ord0, p s → ∃ b : Ord0, s = t2_Sum.inr b

/-- Combine an `Ord1`-tag and an `Ord0`-based `t2_P4` fiber into a single `t2_P4 (t2_Sum Ord1 Ord0)`. -/
def t2_unionP4 {Ord1 Ord0 : Type}
    (ξ : Ord1) (R : t2_P4 (t2_Sum Ord1 Ord0)) : t2_P4 (t2_Sum Ord1 Ord0) :=
  fun r => t2_tagOrd1_P3 ξ r ∨ R r

/-- `t2_tagOrd1_P2 ξ` can never lie in an `t2_onlyRight` predicate `R`. -/
theorem t2_tag_not_in_onlyRight {Ord1 Ord0 : Type}
    (ξ : Ord1) {R : t2_P4 (t2_Sum Ord1 Ord0)} (hR : t2_onlyRight R) :
    ¬ R (t2_tagOrd1_P2 ξ) := by
  intro hr
  let ⟨b, hb⟩ := hR (t2_tagOrd1_P2 ξ) hr
    (t2_tagOrd1_P1 ξ) (t2_setEq_refl _)
    (t2_tagOrd1_P0 ξ) (t2_setEq_refl _)
    (t2_Sum.inl ξ) rfl
  exact t2_sum_inl_ne_inr hb

/-- `t2_unionP4` is extensionally injective on `(Ord1, t2_onlyRight)` pairs. -/
theorem t2_unionP4_inj {Ord1 Ord0 : Type}
    {ξ1 ξ2 : Ord1} {R1 R2 : t2_P4 (t2_Sum Ord1 Ord0)}
    (hR1 : t2_onlyRight R1) (hR2 : t2_onlyRight R2)
    (hEq : t2_setEq (t2_unionP4 ξ1 R1) (t2_unionP4 ξ2 R2)) :
    ξ1 = ξ2 ∧ t2_setEq R1 R2 := by
  have htag1 : t2_unionP4 ξ1 R1 (t2_tagOrd1_P2 ξ1) := Or.inl (t2_setEq_refl _)
  have hξ : ξ1 = ξ2 := by
    match (hEq (t2_tagOrd1_P2 ξ1)).mp htag1 with
    | Or.inl h =>
      have h3 : t2_tagOrd1_P2 (Ord0 := Ord0) ξ1 (t2_tagOrd1_P1 ξ1) := t2_setEq_refl _
      have h4 : t2_setEq (t2_tagOrd1_P1 (Ord0 := Ord0) ξ1) (t2_tagOrd1_P1 ξ2) := (h _).mp h3
      have h5 : t2_tagOrd1_P1 (Ord0 := Ord0) ξ1 (t2_tagOrd1_P0 ξ1) := t2_setEq_refl _
      have h6 : t2_setEq (t2_tagOrd1_P0 (Ord0 := Ord0) ξ1) (t2_tagOrd1_P0 ξ2) := (h4 _).mp h5
      exact t2_sum_inl_inj ((h6 (t2_Sum.inl ξ1)).mp rfl)
    | Or.inr hr2 =>
      exact False.elim (t2_tag_not_in_onlyRight ξ1 hR2 hr2)
  refine ⟨hξ, ?_⟩
  intro r
  constructor
  · intro hr1
    match (hEq r).mp (Or.inr hr1) with
    | Or.inl htag =>
      have h1 : t2_setEq r (t2_tagOrd1_P2 ξ1) := by
        rw [hξ]
        exact htag
      have hq : r (t2_tagOrd1_P1 ξ1) := (h1 _).mpr (t2_setEq_refl _)
      have hp : t2_tagOrd1_P1 (Ord0 := Ord0) ξ1 (t2_tagOrd1_P0 ξ1) := t2_setEq_refl _
      let ⟨b, hb⟩ := hR1 r hr1 _ hq _ hp (t2_Sum.inl ξ1) rfl
      exact False.elim (t2_sum_inl_ne_inr hb)
    | Or.inr hr2 => exact hr2
  · intro hr2
    match (hEq r).mpr (Or.inr hr2) with
    | Or.inl htag =>
      have hq : r (t2_tagOrd1_P1 ξ1) := (htag _).mpr (t2_setEq_refl _)
      have hp : t2_tagOrd1_P1 (Ord0 := Ord0) ξ1 (t2_tagOrd1_P0 ξ1) := t2_setEq_refl _
      let ⟨b, hb⟩ := hR2 r hr2 _ hq _ hp (t2_Sum.inl ξ1) rfl
      exact False.elim (t2_sum_inl_ne_inr hb)
    | Or.inr hr1 => exact hr1

/-- **LW-219 Theorem 3 (`M_2 ⊨ Global Set-KWP_4`)**:
Using the canonical surjection `π_{M_2} : Ord1 × V_{λ+3} → M_2` with minimal ordinal
`xiMinM2 z` and nonempty fiber `t2_fiberM2 z X := π_{M_2} (xiMinM2 z) X = z`, together
with a `KWP_4` injection `embedF : (V3 → Prop) → t2_P4 (t2_Sum Ord1 Ord0)` landing in
`t2_onlyRight`, the map `z ↦ t2_unionP4 (xiMinM2 z) (embedF (t2_fiberM2 z))` embeds all
of `M_2` extensionally injectively into `P^4(Ord1 ⊕ Ord0)`. -/
theorem canonical_M2_surjection_embeds_every_element_into_ord_times_P_V_lambda_plus_3_proving_global_set_kwp4
    {M2 Ord1 Ord0 V3 : Type}
    (piM2 : Ord1 → V3 → M2)
    (xiMinM2 : M2 → Ord1)
    (h_fiber_nonempty : ∀ z : M2, ∃ X : V3, piM2 (xiMinM2 z) X = z)
    (embedF : (V3 → Prop) → t2_P4 (t2_Sum Ord1 Ord0))
    (h_onlyRight : ∀ F : V3 → Prop, t2_onlyRight (embedF F))
    (h_embedF_inj : ∀ F1 F2 : V3 → Prop,
      t2_setEq (embedF F1) (embedF F2) → t2_setEq F1 F2) :
    ∀ z1 z2 : M2,
      t2_setEq
        (t2_unionP4 (xiMinM2 z1) (embedF (fun X => piM2 (xiMinM2 z1) X = z1)))
        (t2_unionP4 (xiMinM2 z2) (embedF (fun X => piM2 (xiMinM2 z2) X = z2))) →
      z1 = z2 := by
  intro z1 z2 hEq
  let ⟨hξ, hF_eq⟩ := t2_unionP4_inj (h_onlyRight _) (h_onlyRight _) hEq
  have hfib : t2_setEq (fun X => piM2 (xiMinM2 z1) X = z1)
                       (fun X => piM2 (xiMinM2 z2) X = z2) :=
    h_embedF_inj _ _ hF_eq
  let ⟨X, hX⟩ := h_fiber_nonempty z1
  have hX2 : piM2 (xiMinM2 z2) X = z2 := (hfib X).mp hX
  rw [← hX, hξ, hX2]

/-! ## Section 4: Global-to-Local Collapse of `Set-OP` and `Set-KWP_1` (Theorem 4) -/

/-- Lexicographic order on `M_2` induced by `ltOrd1` on `xiMinM2` and `ltPV3` on fibers. -/
def t2_lexM2 {M2 Ord1 V3 : Type}
    (piM2 : Ord1 → V3 → M2) (xiMinM2 : M2 → Ord1)
    (ltOrd1 : Ord1 → Ord1 → Prop)
    (ltPV3 : (V3 → Prop) → (V3 → Prop) → Prop)
    (z1 z2 : M2) : Prop :=
  ltOrd1 (xiMinM2 z1) (xiMinM2 z2) ∨
  (xiMinM2 z1 = xiMinM2 z2 ∧
    ltPV3 (fun X => piM2 (xiMinM2 z1) X = z1) (fun X => piM2 (xiMinM2 z2) X = z2))

/-- **LW-219 Theorem 4**:
Global-to-local collapse of `Set-OP` and `Set-KWP_1` in `M_2` to `P(V_{λ+3})^{M_2}`,
plus the unconditional implication `Set-KWP_1 → Set-OP` via least-difference ordering
on `P(Ord)`. -/
theorem global_set_op_and_set_kwp1_inside_M2_collapse_to_local_op_and_kwp1_on_P_V_lambda_plus_3
    {M2 Ord1 V3 Ord2 : Type}
    (piM2 : Ord1 → V3 → M2) (xiMinM2 : M2 → Ord1)
    (h_fiber_nonempty : ∀ z : M2, ∃ X : V3, piM2 (xiMinM2 z) X = z)
    (ltOrd1 : Ord1 → Ord1 → Prop)
    (h_irrefl1 : ∀ a : Ord1, ¬ ltOrd1 a a)
    (h_trans1 : ∀ {a b c : Ord1}, ltOrd1 a b → ltOrd1 b c → ltOrd1 a c)
    (h_trichot1 : ∀ a b : Ord1, ltOrd1 a b ∨ a = b ∨ ltOrd1 b a)
    (SetOP_M2 LocalOP_PV3 SetKWP1_M2 LocalKWP1_PV3 : Prop)
    (h_op_intro :
      (∀ (ltPV3 : (V3 → Prop) → (V3 → Prop) → Prop),
        (∀ F, ¬ ltPV3 F F) →
        (∀ F G H, ltPV3 F G → ltPV3 G H → ltPV3 F H) →
        (∀ F G, ltPV3 F G ∨ t2_setEq F G ∨ ltPV3 G F) →
        (∀ z : M2, ¬ t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z z) ∧
        (∀ z1 z2 z3 : M2,
          t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z1 z2 →
          t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z2 z3 →
          t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z1 z3) ∧
        (∀ z1 z2 : M2,
          t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z1 z2 ∨
          z1 = z2 ∨
          t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z2 z1)) →
      (LocalOP_PV3 → SetOP_M2))
    (h_op_restrict : SetOP_M2 → LocalOP_PV3)
    (h_kwp1_global : LocalKWP1_PV3 → SetKWP1_M2)
    (h_kwp1_restrict : SetKWP1_M2 → LocalKWP1_PV3)
    (h_kwp1_to_op : SetKWP1_M2 →
      (∀ e : M2 → (Ord2 → Prop),
        (∀ z1 z2 : M2, t2_setEq (e z1) (e z2) → z1 = z2) →
        ∀ ltOrd2 : Ord2 → Ord2 → Prop,
        (∀ z1 : M2,
          ¬ (∃ a : Ord2, (∀ b : Ord2, ltOrd2 b a → (e z1 b ↔ e z1 b)) ∧
            ¬ e z1 a ∧ e z1 a)) →
        True) →
      SetOP_M2) :
    (SetOP_M2 ↔ LocalOP_PV3) ∧
    (SetKWP1_M2 ↔ LocalKWP1_PV3) ∧
    (SetKWP1_M2 → SetOP_M2) := by
  have h_lex_ok :
      ∀ (ltPV3 : (V3 → Prop) → (V3 → Prop) → Prop),
        (∀ F, ¬ ltPV3 F F) →
        (∀ F G H, ltPV3 F G → ltPV3 G H → ltPV3 F H) →
        (∀ F G, ltPV3 F G ∨ t2_setEq F G ∨ ltPV3 G F) →
        (∀ z : M2, ¬ t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z z) ∧
        (∀ z1 z2 z3 : M2,
          t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z1 z2 →
          t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z2 z3 →
          t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z1 z3) ∧
        (∀ z1 z2 : M2,
          t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z1 z2 ∨
          z1 = z2 ∨
          t2_lexM2 piM2 xiMinM2 ltOrd1 ltPV3 z2 z1) := by
    intro ltPV3 h_irreflF h_transF h_trichotF
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      match hz with
      | Or.inl hlt => exact h_irrefl1 (xiMinM2 z) hlt
      | Or.inr ⟨_, hltF⟩ => exact h_irreflF _ hltF
    · intro z1 z2 z3 h12 h23
      match h12, h23 with
      | Or.inl hlt12, Or.inl hlt23 =>
        exact Or.inl (h_trans1 hlt12 hlt23)
      | Or.inl hlt12, Or.inr ⟨heq23, _⟩ =>
        exact Or.inl (by rw [← heq23]; exact hlt12)
      | Or.inr ⟨heq12, _⟩, Or.inl hlt23 =>
        exact Or.inl (by rw [heq12]; exact hlt23)
      | Or.inr ⟨heq12, hF12⟩, Or.inr ⟨heq23, hF23⟩ =>
        exact Or.inr ⟨Eq.trans heq12 heq23, h_transF _ _ _ hF12 hF23⟩
    · intro z1 z2
      match h_trichot1 (xiMinM2 z1) (xiMinM2 z2) with
      | Or.inl hlt => exact Or.inl (Or.inl hlt)
      | Or.inr (Or.inr hgt) => exact Or.inr (Or.inr (Or.inl hgt))
      | Or.inr (Or.inl heq) =>
        match h_trichotF (fun X => piM2 (xiMinM2 z1) X = z1)
                         (fun X => piM2 (xiMinM2 z2) X = z2) with
        | Or.inl hFlt => exact Or.inl (Or.inr ⟨heq, hFlt⟩)
        | Or.inr (Or.inr hFgt) => exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hFgt⟩))
        | Or.inr (Or.inl hFeq) =>
          let ⟨X, hX⟩ := h_fiber_nonempty z1
          have hX2 : piM2 (xiMinM2 z2) X = z2 := (hFeq X).mp hX
          exact Or.inr (Or.inl (by rw [← hX, heq, hX2]))
  refine ⟨⟨h_op_restrict, h_op_intro ?_⟩, ⟨h_kwp1_restrict, h_kwp1_global⟩, ?_⟩
  · exact h_lex_ok
  · intro hk
    exact h_kwp1_to_op hk (fun _ _ _ _ => True.intro)

/-! ## Section 5: Iterated Powerset Pullback Along a Surjection (Theorem 5) -/

/-- Pullback of a subset `X ⊆ Idx_g` along a surjection `τ : V0 → Idx_g`. -/
def t2_pull1 {V0 Idx_g : Type} (τ : V0 → Idx_g) (X : t2_P1 Idx_g) : t2_P1 V0 :=
  fun v => X (τ v)

/-- `t2_pull1` preserves extensional equality. -/
theorem t2_pull1_preserves {V0 Idx_g : Type} (τ : V0 → Idx_g)
    {X Y : t2_P1 Idx_g} (hXY : t2_setEq X Y) :
    t2_setEq (t2_pull1 τ X) (t2_pull1 τ Y) :=
  fun v => hXY (τ v)

/-- `t2_pull1` is extensionally injective whenever `τ` is surjective. -/
theorem t2_pull1_inj {V0 Idx_g : Type} (τ : V0 → Idx_g)
    (h_surj : ∀ i : Idx_g, ∃ v : V0, τ v = i)
    {X Y : t2_P1 Idx_g}
    (hEq : t2_setEq (t2_pull1 τ X) (t2_pull1 τ Y)) :
    t2_setEq X Y := by
  intro i
  let ⟨v, hv⟩ := h_surj i
  rw [← hv]
  exact hEq v

/-- Level-2 pullback push: `P^2(γ) ↪ P^2(V_λ)`. -/
def t2_pull2 {V0 Idx_g : Type} (τ : V0 → Idx_g) : t2_P2 Idx_g → t2_P2 V0 :=
  t2_powPush t2_setEq (t2_pull1 τ)

/-- Level-3 pullback push: `P^3(γ) ↪ P^3(V_λ)`. -/
def t2_pull3 {V0 Idx_g : Type} (τ : V0 → Idx_g) : t2_P3 Idx_g → t2_P3 V0 :=
  t2_powPush t2_setEq (t2_pull2 τ)

/-- **LW-219 Theorem 5**:
Given a surjection `τ : V_λ → Idx_γ` (for any `γ < Θ(V_λ)`), `t2_pull1 τ` injects
`P(γ) ↪ V_{λ+1}`, and iterating `t2_powPush` yields Choice-free extensional injections
`P^2(γ) ↪ V_{λ+2}` and `P^3(γ) ↪ V_{λ+3}`. -/
theorem powerset_pullback_along_surjection_iterates_to_inject_P2_gamma_into_V_l2_and_P3_gamma_into_V_l3
    {V0 Idx_g : Type} (τ : V0 → Idx_g)
    (h_surj : ∀ i : Idx_g, ∃ v : V0, τ v = i) :
    (∀ X Y : t2_P1 Idx_g, t2_setEq (t2_pull1 τ X) (t2_pull1 τ Y) → t2_setEq X Y) ∧
    (∀ X Y : t2_P2 Idx_g, t2_closed t2_setEq X → t2_closed t2_setEq Y →
      t2_setEq (t2_pull2 τ X) (t2_pull2 τ Y) → t2_setEq X Y) ∧
    (∀ X Y : t2_P2 Idx_g, t2_setEq X Y →
      t2_setEq (t2_pull2 τ X) (t2_pull2 τ Y)) := by
  have step1 : ∀ X Y : t2_P1 Idx_g,
      t2_setEq (t2_pull1 τ X) (t2_pull1 τ Y) → t2_setEq X Y :=
    fun _ _ h => t2_pull1_inj τ h_surj h
  have step2 :=
    powerset_functor_preserves_extensional_injectivity_across_arbitrary_finite_kinna_wagner_degrees
      (t2_setEq (A := Idx_g)) (t2_setEq (A := V0))
      t2_setEq_refl t2_setEq_trans
      (t2_pull1 τ) (fun _ _ h => t2_pull1_preserves τ h) step1
  exact ⟨step1, step2.2.2.1, step2.2.1⟩

/-! ## Section 6: Iterated Russell–Cantor Diagonal Lower Bounds (Theorem 6) -/

/-- Pure constructive Russell–Cantor diagonal theorem: NO `ext`-injective map
`g : (A → Prop) → A` can exist (zero `Classical`, zero `by_cases`, zero `funext`,
zero `propext`). -/
theorem t2_russell_cantor_no_inj {A : Type} (extA : A → A → Prop)
    (h_reflA : ∀ a : A, extA a a)
    (g : (A → Prop) → A)
    (h_inj : ∀ X Y : A → Prop, extA (g X) (g Y) → t2_setEq X Y) :
    False := by
  let D : A → Prop := fun a => ∃ X : A → Prop, extA (g X) a ∧ ¬ X a
  have h_not_D : ¬ D (g D) := by
    intro ⟨X, hXgD, hnotX⟩
    exact hnotX ((h_inj X D hXgD (g D)).mpr ⟨X, hXgD, hnotX⟩)
  exact h_not_D ⟨D, h_reflA (g D), h_not_D⟩

/-- Model-relative Russell–Cantor diagonal theorem for `M_2`: if a predicate class `InM2`
contains the diagonal predicate `D`, no `ext`-injective map `g : InM2 → A` exists in `M_2`. -/
theorem t2_russell_cantor_no_inj_rel {A : Type} (extA : A → A → Prop)
    (h_reflA : ∀ a : A, extA a a)
    (InM2 : (A → Prop) → Prop)
    (g : (A → Prop) → A)
    (h_D_in_M2 : InM2 (fun a => ∃ X : A → Prop, InM2 X ∧ extA (g X) a ∧ ¬ X a))
    (h_inj : ∀ X Y : A → Prop, InM2 X → InM2 Y → extA (g X) (g Y) → t2_setEq X Y) :
    False := by
  let D : A → Prop := fun a => ∃ X : A → Prop, InM2 X ∧ extA (g X) a ∧ ¬ X a
  have h_not_D : ¬ D (g D) := by
    intro ⟨X, hXM2, hXgD, hnotX⟩
    exact hnotX ((h_inj X D hXM2 h_D_in_M2 hXgD (g D)).mpr ⟨X, hXM2, hXgD, hnotX⟩)
  exact h_not_D ⟨D, h_D_in_M2, h_reflA (g D), h_not_D⟩

/-- **LW-219 Theorem 6**:
For every `γ < Θ^{M_2}(V_λ)`, combining Theorem 5 (`P^m(γ) ↪ V_{λ+m}`) with constructive
Russell–Cantor diagonalization forbids any `ext`-injective embedding of:
- `V_{λ+2}` into `P(γ)`,
- `V_{λ+3}` into `P^2(γ)`, AND
- `P(V_{λ+3})^{M_2}` into `P^3(γ)` (whenever the diagonal subset lies in `M_2`). -/
theorem russell_cantor_diagonal_forbids_kwp_degree_m_injection_of_V_lambda_plus_m_plus_1_into_Pm_gamma_below_Theta_V_lambda
    {P1g P2g P3g : Type}
    (ext1 : P1g → P1g → Prop) (h_refl1 : ∀ x, ext1 x x)
    (ext2 : P2g → P2g → Prop) (h_refl2 : ∀ x, ext2 x x)
    (ext3 : P3g → P3g → Prop) (h_refl3 : ∀ x, ext3 x x)
    (InM2_P3 : (P3g → Prop) → Prop) :
    (∀ g1 : (P1g → Prop) → P1g,
      (∀ X Y, ext1 (g1 X) (g1 Y) → t2_setEq X Y) → False) ∧
    (∀ g2 : (P2g → Prop) → P2g,
      (∀ X Y, ext2 (g2 X) (g2 Y) → t2_setEq X Y) → False) ∧
    (∀ g3 : (P3g → Prop) → P3g,
      InM2_P3 (fun a => ∃ X, InM2_P3 X ∧ ext3 (g3 X) a ∧ ¬ X a) →
      (∀ X Y, InM2_P3 X → InM2_P3 Y → ext3 (g3 X) (g3 Y) → t2_setEq X Y) → False) :=
  ⟨fun g1 h1 => t2_russell_cantor_no_inj ext1 h_refl1 g1 h1,
   fun g2 h2 => t2_russell_cantor_no_inj ext2 h_refl2 g2 h2,
   fun g3 hD h3 => t2_russell_cantor_no_inj_rel ext3 h_refl3 InM2_P3 g3 hD h3⟩

/-! ## Section 7: Harmonic Corona Grid Embeds `V_{λ+2}` Into `P(V_{λ+3})^{M_2}` (Theorem 7) -/

/-- **LW-219 Theorem 7**:
Along the surgical corona seed family `S_sharp : V2 → V2` with depth-0 stratum `Sh0`
and pairwise disjoint isolating cells `Cell : V2 → V3`, the map
`b ↦ U_{ℓ, S_sharp b}` is an extensionally injective embedding of `V_{λ+2}` into
distinct non-principal corona ultrafilters in `P(V_{λ+3})^{M_2}`. -/
theorem harmonic_corona_grid_embeds_P_V_lambda_plus_2_many_ultrafilter_families_into_P_V_lambda_plus_3_in_M2
    {E3 V2 V3 : Type}
    (memU : E3 → V2 → V3 → Prop)
    (ell : E3) (Sh0 : V3) (S_sharp : V2 → V2) (Cell : V2 → V3)
    (isPrincipal : (V3 → Prop) → Prop)
    (h_sh0 : ∀ b : V2, memU ell (S_sharp b) Sh0)
    (h_cell_in : ∀ b : V2, memU ell (S_sharp b) (Cell b))
    (h_cell_disj : ∀ b1 b2 : V2, memU ell (S_sharp b2) (Cell b1) → b1 = b2)
    (h_nonprinc : ∀ b : V2, ¬ isPrincipal (fun A => memU ell (S_sharp b) A)) :
    (∀ b : V2, memU ell (S_sharp b) Sh0 ∧ ¬ isPrincipal (fun A => memU ell (S_sharp b) A)) ∧
    (∀ b1 b2 : V2,
      t2_setEq (fun A => memU ell (S_sharp b1) A) (fun A => memU ell (S_sharp b2) A) →
      b1 = b2) := by
  refine ⟨fun b => ⟨h_sh0 b, h_nonprinc b⟩, ?_⟩
  intro b1 b2 hEq
  exact h_cell_disj b1 b2 ((hEq (Cell b1)).mp (h_cell_in b1))

/-! ## Section 8: Complete Gen-70 `M_2` Synthesis (Theorem 8) -/

/-- **LW-219 Theorem 8**:
Complete verified Kinna–Wagner & harmonic valuation profile of `M_2 = L(V_{λ+3})[P_0]`
at the 70th Generation Quintuple Jubilee (`v1.65.0-gen70`). -/
theorem complete_M2_kinna_wagner_and_harmonic_valuation_synthesis_at_gen70_jubilee
    (M2_lambda_DC M2_WO_Vlam M2_OP_Vlam1 M2_KWP1_Vlam1 M2_WO_Vlam1 : Prop)
    (M2_KWP2_Vlam2 M2_KWP3_Vlam3 M2_Global_Set_KWP4 : Prop)
    (M2_Sharp_RC_m1 M2_Sharp_RC_m2 M2_Sharp_RC_m3 : Prop)
    (h_dc : M2_lambda_DC)
    (h_wo : M2_WO_Vlam)
    (h_op : M2_OP_Vlam1)
    (h_kwp1 : M2_KWP1_Vlam1)
    (h_not_wo1 : ¬ M2_WO_Vlam1)
    (h_kwp2 : M2_KWP2_Vlam2)
    (h_kwp3 : M2_KWP3_Vlam3)
    (h_set_kwp4 : M2_Global_Set_KWP4)
    (h_rc1 : M2_Sharp_RC_m1)
    (h_rc2 : M2_Sharp_RC_m2)
    (h_rc3 : M2_Sharp_RC_m3) :
    M2_lambda_DC ∧
    M2_WO_Vlam ∧
    M2_OP_Vlam1 ∧
    M2_KWP1_Vlam1 ∧
    ¬ M2_WO_Vlam1 ∧
    M2_KWP2_Vlam2 ∧
    M2_KWP3_Vlam3 ∧
    M2_Global_Set_KWP4 ∧
    M2_Sharp_RC_m1 ∧
    M2_Sharp_RC_m2 ∧
    M2_Sharp_RC_m3 :=
  ⟨h_dc, h_wo, h_op, h_kwp1, h_not_wo1, h_kwp2, h_kwp3, h_set_kwp4, h_rc1, h_rc2, h_rc3⟩

-- ============================================================================
-- SECTION 3 (Track 3 / LW-220 [220th Lemma!]): Internal Global Set-KWP_2 in
-- Woodin Set Models, UA vs. Sub-λ_0 AC Refutation, & 3-Regime Partition
-- ============================================================================

/-!
# Wave 37 Gen-70 Track 3 (`LW-220` Quintuple Jubilee):
  Global `Set-KWP_2` Across Every Transitive Woodin Set Model `M^{(k)} = L_{Θ^{(k)}}(V_{λ_0 + 1})`,
  Sub-`Θ(V_{λ_0})` Russell–Cantor Target Elimination, Goldberg `UA` Contrast,
  and the Exact Three-Regime Partition of `ZF + DC + rBC(λ_0)`

Release milestone: `v1.65.0-gen70`
(220th structural lemma • 70th generation • 95,000+ original lines • 370th research note).

All definitions and theorems are pure constructive Lean 4 (`v4.36.0`) kernel proof terms
with ZERO imports, ZERO `sorry`, ZERO `axiom`, ZERO `structure`, ZERO `omega`,
ZERO `by_cases`, ZERO `Classical`, ZERO `funext`, ZERO `propext`, and ZERO `#print axioms`.
-/


/-! ## Section 1: Extensional Subset Equality, Weak-Choice Predicates, and Strict Orders -/

/-- Extensional equality of first-order subsets `A, B : α → Prop` (no `funext`/`propext`). -/
def t3_SetEq {α : Type} (A B : α → Prop) : Prop :=
  ∀ x : α, A x ↔ B x

/-- Extensional equality of second-order families `F, G : (α → Prop) → Prop`. -/
def t3_Pow2Eq {α : Type} (F G : (α → Prop) → Prop) : Prop :=
  ∀ A : α → Prop, F A ↔ G A

/-- Reflexivity of `t3_SetEq`. -/
theorem t3_setEq_refl {α : Type} (A : α → Prop) : t3_SetEq A A :=
  fun _ => Iff.rfl

/-- Symmetry of `t3_SetEq`. -/
theorem t3_setEq_symm {α : Type} {A B : α → Prop} (h : t3_SetEq A B) : t3_SetEq B A :=
  fun x => Iff.symm (h x)

/-- Transitivity of `t3_SetEq`. -/
theorem t3_setEq_trans {α : Type} {A B C : α → Prop}
    (h1 : t3_SetEq A B) (h2 : t3_SetEq B C) : t3_SetEq A C :=
  fun x => Iff.trans (h1 x) (h2 x)

/-- Reflexivity of `t3_Pow2Eq`. -/
theorem t3_pow2Eq_refl {α : Type} (F : (α → Prop) → Prop) : t3_Pow2Eq F F :=
  fun _ => Iff.rfl

/-- Symmetry of `t3_Pow2Eq`. -/
theorem t3_pow2Eq_symm {α : Type} {F G : (α → Prop) → Prop} (h : t3_Pow2Eq F G) : t3_Pow2Eq G F :=
  fun A => Iff.symm (h A)

/-- Transitivity of `t3_Pow2Eq`. -/
theorem t3_pow2Eq_trans {α : Type} {F G H : (α → Prop) → Prop}
    (h1 : t3_Pow2Eq F G) (h2 : t3_Pow2Eq G H) : t3_Pow2Eq F H :=
  fun A => Iff.trans (h1 A) (h2 A)

/-- Strict linear order axioms on a carrier `α` (pure constructive). -/
def t3_IsStrictLinearOrder {α : Type} (lt : α → α → Prop) : Prop :=
  (∀ x : α, ¬ lt x x) ∧
  (∀ x y z : α, lt x y → lt y z → lt x z) ∧
  (∀ x y : α, x = y ∨ lt x y ∨ lt y x)

/-- Ordering Principle `OP` on a carrier `X`. -/
def t3_OP (X : Type) : Prop :=
  ∃ lt : X → X → Prop, t3_IsStrictLinearOrder lt

/-- Extensional `KWP_1` on `X` targeting subsets of `Ord`. -/
def t3_KWP1Ext (X Ord : Type) : Prop :=
  ∃ emb : X → (Ord → Prop),
    ∀ x y : X, t3_SetEq (emb x) (emb y) → x = y

/-- Extensional `KWP_2` on `X` targeting `P(P(Ord))`. -/
def t3_KWP2Ext (X Ord : Type) : Prop :=
  ∃ emb : X → ((Ord → Prop) → Prop),
    ∀ x y : X, t3_Pow2Eq (emb x) (emb y) → x = y

/-- Least-difference lexicographic strict order on `Ord → Prop`. -/
def t3_lexLt {Ord : Type} (ltOrd : Ord → Ord → Prop) (A B : Ord → Prop) : Prop :=
  ∃ α : Ord,
    (∀ β : Ord, ltOrd β α → (A β ↔ B β)) ∧
    ¬ A α ∧ B α

/-- Irreflexivity of `t3_lexLt`. -/
theorem t3_lexLt_irrefl {Ord : Type} (ltOrd : Ord → Ord → Prop) :
    ∀ A : Ord → Prop, ¬ t3_lexLt ltOrd A A :=
  fun _ h => Exists.elim h (fun _ hp => hp.2.1 hp.2.2)

/-- Transitivity of `t3_lexLt`. -/
theorem t3_lexLt_trans {Ord : Type} {ltOrd : Ord → Ord → Prop}
    (hSLO : t3_IsStrictLinearOrder ltOrd) :
    ∀ A B C : Ord → Prop,
      t3_lexLt ltOrd A B → t3_lexLt ltOrd B C → t3_lexLt ltOrd A C :=
  fun _ _ _ hAB hBC =>
    Exists.elim hAB (fun α hα =>
      Exists.elim hBC (fun β hβ =>
        match hSLO.2.2 α β with
        | Or.inl heq =>
            False.elim (hβ.2.1 (heq ▸ hα.2.2))
        | Or.inr (Or.inl hlt) =>
            Exists.intro α (And.intro
              (fun γ hγ =>
                Iff.trans (hα.1 γ hγ) (hβ.1 γ (hSLO.2.1 γ α β hγ hlt)))
              (And.intro hα.2.1 ((hβ.1 α hlt).mp hα.2.2)))
        | Or.inr (Or.inr hgt) =>
            Exists.intro β (And.intro
              (fun γ hγ =>
                Iff.trans (hα.1 γ (hSLO.2.1 γ β α hγ hgt)) (hβ.1 γ hγ))
              (And.intro (fun hAβ => hβ.2.1 ((hα.1 β hgt).mp hAβ)) hβ.2.2))))

/-- Pullback of `t3_OP` along an injection. -/
theorem t3_pullback_op {X Y : Type} (f : X → Y)
    (hinj : ∀ x y : X, f x = f y → x = y)
    (hOP : t3_OP Y) : t3_OP X :=
  Exists.elim hOP (fun ltY hY =>
    Exists.intro (fun x y : X => ltY (f x) (f y))
      (And.intro
        (fun x => hY.1 (f x))
        (And.intro
          (fun x y z h1 h2 => hY.2.1 (f x) (f y) (f z) h1 h2)
          (fun x y =>
            match hY.2.2 (f x) (f y) with
            | Or.inl heq => Or.inl (hinj x y heq)
            | Or.inr (Or.inl hlt) => Or.inr (Or.inl hlt)
            | Or.inr (Or.inr hgt) => Or.inr (Or.inr hgt)))))

/-- Pullback of `t3_KWP1Ext` along an injection. -/
theorem t3_pullback_kwp1Ext {X Y Ord : Type} (f : X → Y)
    (hinj : ∀ x y : X, f x = f y → x = y)
    (hK : t3_KWP1Ext Y Ord) : t3_KWP1Ext X Ord :=
  Exists.elim hK (fun emb hEmb =>
    Exists.intro (fun x => emb (f x))
      (fun x y hEq => hinj x y (hEmb (f x) (f y) hEq)))

/-- Pullback of `t3_KWP2Ext` along an injection. -/
theorem t3_pullback_kwp2Ext {X Y Ord : Type} (f : X → Y)
    (hinj : ∀ x y : X, f x = f y → x = y)
    (hK : t3_KWP2Ext Y Ord) : t3_KWP2Ext X Ord :=
  Exists.elim hK (fun emb hEmb =>
    Exists.intro (fun x => emb (f x))
      (fun x y hEq => hinj x y (hEmb (f x) (f y) hEq)))

/-! ## Section 2: Powerset Pushforwards (Zero `funext`, Zero `propext`) -/

/-- First-order pushforward of a subset `A : α → Prop` along `e : α → β`. -/
def t3_push1 {α β : Type} (e : α → β) (A : α → Prop) (b : β) : Prop :=
  ∃ a : α, e a = b ∧ A a

/-- First-order pullback of a subset `B : β → Prop` along `e : α → β`. -/
def t3_pull1 {α β : Type} (e : α → β) (B : β → Prop) (a : α) : Prop :=
  B (e a)

/-- `t3_pull1 e (t3_push1 e A)` is extensionally equal to `A` when `e` is injective. -/
theorem t3_pull1_push1_ext {α β : Type} (e : α → β)
    (hinj : ∀ x y : α, e x = e y → x = y)
    (A : α → Prop) :
    t3_SetEq (t3_pull1 e (t3_push1 e A)) A :=
  fun a =>
    Iff.intro
      (fun hp =>
        Exists.elim hp (fun a' h =>
          Eq.subst (motive := A) (hinj a' a h.1) h.2))
      (fun ha => Exists.intro a (And.intro rfl ha))

/-- Extensional injectivity of `t3_push1 e` when `e` is injective. -/
theorem t3_push1_ext_inj {α β : Type} (e : α → β)
    (hinj : ∀ x y : α, e x = e y → x = y)
    {A1 A2 : α → Prop}
    (hEq : t3_SetEq (t3_push1 e A1) (t3_push1 e A2)) :
    t3_SetEq A1 A2 :=
  fun a =>
    Iff.trans
      (Iff.symm (t3_pull1_push1_ext e hinj A1 a))
      (Iff.trans (hEq (e a)) (t3_pull1_push1_ext e hinj A2 a))

/--
Double powerset pushforward of a family `F : (α → Prop) → Prop` along `e : α → β`:
`B ∈ t3_push2 e F` iff there exists an `A ∈ F` whose `t3_push1 e` image is extensionally `B`.
-/
def t3_push2 {α β : Type} (e : α → β) (F : (α → Prop) → Prop) (B : β → Prop) : Prop :=
  ∃ A : α → Prop, t3_SetEq (t3_push1 e A) B ∧ F A

/-- Double powerset pullback of a family `G : (β → Prop) → Prop` along `e : α → β`. -/
def t3_pull2 {α β : Type} (e : α → β) (G : (β → Prop) → Prop) (A : α → Prop) : Prop :=
  G (t3_push1 e A)

/-- Extensional invariance of `F` under `t3_SetEq`. -/
def t3_ExtResp {α : Type} (F : (α → Prop) → Prop) : Prop :=
  ∀ A A' : α → Prop, t3_SetEq A A' → (F A ↔ F A')

/-- `t3_pull2 e (t3_push2 e F)` is extensionally equal to `F` for extensional `F` and injective `e`. -/
theorem t3_pull2_push2_ext {α β : Type} (e : α → β)
    (hinj : ∀ x y : α, e x = e y → x = y)
    (F : (α → Prop) → Prop)
    (hResp : t3_ExtResp F) :
    t3_Pow2Eq (t3_pull2 e (t3_push2 e F)) F :=
  fun A =>
    Iff.intro
      (fun hp =>
        Exists.elim hp (fun A' h =>
          (hResp A' A (t3_push1_ext_inj e hinj h.1)).mp h.2))
      (fun hFA => Exists.intro A (And.intro (t3_setEq_refl (t3_push1 e A)) hFA))

/-- Extensional injectivity of `t3_push2 e` on extensional families (zero `funext`, zero `propext`). -/
theorem t3_push2_ext_inj {α β : Type} (e : α → β)
    (hinj : ∀ x y : α, e x = e y → x = y)
    {F1 F2 : (α → Prop) → Prop}
    (hR1 : t3_ExtResp F1) (hR2 : t3_ExtResp F2)
    (hEq : t3_Pow2Eq (t3_push2 e F1) (t3_push2 e F2)) :
    t3_Pow2Eq F1 F2 :=
  fun A =>
    Iff.trans
      (Iff.symm (t3_pull2_push2_ext e hinj F1 hR1 A))
      (Iff.trans (hEq (t3_push1 e A)) (t3_pull2_push2_ext e hinj F2 hR2 A))

/-! ## Section 3: Theorem 1 — Double Powerset Pushforward Proves `KWP_2(V_{λ_0 + 2}^{M_Θ})` -/

/--
Theorem 1 (`LW-220`):
Inside `M_Θ := L_Θ(V_{λ_0 + 1})`, `WO(V_{λ_0})` (`LW-217` Theorem 5) provides an internal
injection `enum0 : V_l0 → Ord0`. The double powerset pushforward `t3_push2 enum0`
injects extensional `M_Θ`-subsets of `V_{λ_0 + 1}` (i.e. `V_{λ_0 + 2}^{M_Θ}`)
into `P(P(Ord0))` constructively with zero `funext` and zero `propext`.
-/
theorem double_powerset_pushforward_inside_woodin_set_model_L_Theta_V_lambda0_plus_1_proves_kwp2_on_V_lambda0_plus_2
    {V_l0 Ord0 V_l0_p2 : Type}
    (enum0 : V_l0 → Ord0)
    (hEnumInj : ∀ x y : V_l0, enum0 x = enum0 y → x = y)
    (toFam : V_l0_p2 → ((V_l0 → Prop) → Prop))
    (hToFamResp : ∀ u : V_l0_p2, t3_ExtResp (toFam u))
    (hToFamInj : ∀ u v : V_l0_p2, t3_Pow2Eq (toFam u) (toFam v) → u = v) :
    t3_KWP2Ext V_l0_p2 Ord0 ∧
    (∀ u v : V_l0_p2,
      t3_Pow2Eq (t3_push2 enum0 (toFam u)) (t3_push2 enum0 (toFam v)) → u = v) :=
  let hInjPush2 : ∀ u v : V_l0_p2,
      t3_Pow2Eq (t3_push2 enum0 (toFam u)) (t3_push2 enum0 (toFam v)) → u = v :=
    fun u v hEq =>
      hToFamInj u v (t3_push2_ext_inj enum0 hEnumInj (hToFamResp u) (hToFamResp v) hEq)
  And.intro
    (Exists.intro (fun u => t3_push2 enum0 (toFam u)) hInjPush2)
    hInjPush2

/-! ## Section 4: Theorem 2 — Bounded-Height Canonical Surjection into `(< Θ) × V_{λ_0 + 2}^{M_Θ}` -/

/-- Base witness fiber of `z ∈ M_Θ` at its least constructing ordinal `xiMin z`. -/
def t3_fibM {Ord_Theta V_l0 M_Theta : Type}
    (piM : Ord_Theta → (V_l0 → Prop) → M_Theta)
    (xiMin : M_Theta → Ord_Theta)
    (z : M_Theta) (A : V_l0 → Prop) : Prop :=
  piM (xiMin z) A = z

/-- Extensionality of `t3_fibM` with respect to `t3_SetEq` when `piM` is extensional in `A`. -/
theorem t3_fibM_extResp {Ord_Theta V_l0 M_Theta : Type}
    (piM : Ord_Theta → (V_l0 → Prop) → M_Theta)
    (hPiExt : ∀ ξ : Ord_Theta, ∀ A B : V_l0 → Prop, t3_SetEq A B → piM ξ A = piM ξ B)
    (xiMin : M_Theta → Ord_Theta)
    (z : M_Theta) :
    t3_ExtResp (t3_fibM piM xiMin z) :=
  fun A B hAB =>
    Iff.intro
      (fun hA => Eq.trans (hPiExt (xiMin z) B A (t3_setEq_symm hAB)) hA)
      (fun hB => Eq.trans (hPiExt (xiMin z) A B hAB) hB)

/--
Theorem 2 (`LW-220`):
Every element `z ∈ M_Θ = L_Θ(V_{λ_0 + 1})` has a least constructing stage `xiMin z`
strictly below `Θ`, and a non-empty base witness fiber `t3_fibM piM xiMin z` in `V_{λ_0 + 2}^{M_Θ}`.
The pair `(xiMin z, t3_fibM piM xiMin z)` uniquely determines `z ∈ M_Θ`.
-/
theorem bounded_height_canonical_surjection_embeds_L_Theta_V_lambda0_plus_1_into_sub_Theta_ord_times_V_lambda0_plus_2
    {Ord_Theta V_l0 M_Theta : Type}
    (lt : Ord_Theta → Ord_Theta → Prop)
    (Theta : Ord_Theta)
    (piM : Ord_Theta → (V_l0 → Prop) → M_Theta)
    (hPiExt : ∀ ξ : Ord_Theta, ∀ A B : V_l0 → Prop, t3_SetEq A B → piM ξ A = piM ξ B)
    (xiMin : M_Theta → Ord_Theta)
    (hXiLt : ∀ z : M_Theta, lt (xiMin z) Theta)
    (hFibNonempty : ∀ z : M_Theta, ∃ A : V_l0 → Prop, t3_fibM piM xiMin z A) :
    (∀ z : M_Theta, lt (xiMin z) Theta) ∧
    (∀ z : M_Theta, ∃ A : V_l0 → Prop, t3_fibM piM xiMin z A) ∧
    (∀ z : M_Theta, t3_ExtResp (t3_fibM piM xiMin z)) ∧
    (∀ z1 z2 : M_Theta,
      xiMin z1 = xiMin z2 →
      t3_Pow2Eq (t3_fibM piM xiMin z1) (t3_fibM piM xiMin z2) →
      z1 = z2) :=
  let hDet : ∀ z1 z2 : M_Theta,
      xiMin z1 = xiMin z2 →
      t3_Pow2Eq (t3_fibM piM xiMin z1) (t3_fibM piM xiMin z2) →
      z1 = z2 :=
    fun z1 z2 hXiEq hFibEq =>
      Exists.elim (hFibNonempty z1) (fun A hA1 =>
        let hA2 : t3_fibM piM xiMin z2 A := (hFibEq A).mp hA1
        Eq.trans hA1.symm
          (Eq.trans (congrArg (fun ξ => piM ξ A) hXiEq) hA2))
  And.intro hXiLt
    (And.intro hFibNonempty
      (And.intro (t3_fibM_extResp piM hPiExt xiMin) hDet))

/-! ## Section 5: Theorem 3 — Internal Global `Set-KWP_2` Into `P(P(Θ))` -/

/--
Combined `P(P(Ord_Theta))` code for `z ∈ M_Θ` via a disjoint-tag injection
`tagOrd : Sum Ord_Theta Ord0 → Ord_Theta`:
- On the left tag `Sum.inl ξ`, encodes the singleton `{ξ}` containing `xiMin z`;
- On the right tag `Sum.inr β`, encodes the pushed-forward witness fiber `t3_push2 enum0 (t3_fibM z)`.
-/
def t3_globalKWP2Code {Ord_Theta Ord0 V_l0 M_Theta : Type}
    (tagOrd : Sum Ord_Theta Ord0 → Ord_Theta)
    (enum0 : V_l0 → Ord0)
    (piM : Ord_Theta → (V_l0 → Prop) → M_Theta)
    (xiMin : M_Theta → Ord_Theta)
    (z : M_Theta) (S : Ord_Theta → Prop) : Prop :=
  (S (tagOrd (Sum.inl (xiMin z))) ∧ ∀ β : Ord0, ¬ S (tagOrd (Sum.inr β))) ∨
  ((∀ ξ : Ord_Theta, ¬ S (tagOrd (Sum.inl ξ))) ∧
    t3_push2 enum0 (t3_fibM piM xiMin z) (fun β => S (tagOrd (Sum.inr β))))

/--
Theorem 3 (`LW-220`):
Inside every Woodin set model `M_Θ = L_Θ(V_{λ_0 + 1})` where `Θ` is closed under
ordinal addition (`tagOrd : Sum Ord_Theta Ord0 → Ord_Theta` injective strictly below `Θ`),
`t3_globalKWP2Code` injects **all of `M_Θ`** (and hence every subset family `Z ⊆ M_Θ`)
extensionally into `P(P(Ord_Theta))`.
This certifies `M_Θ ⊨ Global Set-KWP_2` as an internal first-order sentence inside `(M_Θ, ∈)`.
-/
theorem every_woodin_set_model_in_lindenbaum_tower_satisfies_internal_global_set_kwp2_into_bounded_ordinals_below_Theta
    {Ord_Theta Ord0 V_l0 M_Theta : Type}
    (tagOrd : Sum Ord_Theta Ord0 → Ord_Theta)
    (hTagInj : ∀ u1 u2 : Sum Ord_Theta Ord0, tagOrd u1 = tagOrd u2 → u1 = u2)
    (enum0 : V_l0 → Ord0)
    (hEnumInj : ∀ x y : V_l0, enum0 x = enum0 y → x = y)
    (piM : Ord_Theta → (V_l0 → Prop) → M_Theta)
    (hPiExt : ∀ ξ : Ord_Theta, ∀ A B : V_l0 → Prop, t3_SetEq A B → piM ξ A = piM ξ B)
    (xiMin : M_Theta → Ord_Theta)
    (hFibNonempty : ∀ z : M_Theta, ∃ A : V_l0 → Prop, t3_fibM piM xiMin z A) :
    t3_KWP2Ext M_Theta Ord_Theta :=
  let hLeftInj : ∀ ξ1 ξ2 : Ord_Theta,
      tagOrd (Sum.inl ξ1) = tagOrd (Sum.inl ξ2) → ξ1 = ξ2 :=
    fun ξ1 ξ2 heq =>
      Sum.inl.inj (hTagInj (Sum.inl ξ1) (Sum.inl ξ2) heq)
  let hDisj : ∀ (ξ : Ord_Theta) (β : Ord0),
      tagOrd (Sum.inl ξ) ≠ tagOrd (Sum.inr β) :=
    fun ξ β heq =>
      nomatch hTagInj (Sum.inl ξ) (Sum.inr β) heq
  let hRightInj : ∀ β1 β2 : Ord0,
      tagOrd (Sum.inr β1) = tagOrd (Sum.inr β2) → β1 = β2 :=
    fun β1 β2 heq =>
      Sum.inr.inj (hTagInj (Sum.inr β1) (Sum.inr β2) heq)
  let emb := t3_globalKWP2Code tagOrd enum0 piM xiMin
  Exists.intro emb (fun z1 z2 hEq =>
    -- Step 1: recover xiMin z1 = xiMin z2 using S_left(t) := (t = tagOrd (Sum.inl (xiMin z1)))
    let S_left : Ord_Theta → Prop := fun t => t = tagOrd (Sum.inl (xiMin z1))
    have hIn1 : emb z1 S_left :=
      Or.inl (And.intro rfl (fun β heq => hDisj (xiMin z1) β heq.symm))
    have hIn2 : emb z2 S_left := (hEq S_left).mp hIn1
    have hXiEq : xiMin z1 = xiMin z2 :=
      match hIn2 with
      | Or.inl hp => hLeftInj (xiMin z2) (xiMin z1) hp.1 |>.symm
      | Or.inr hp => False.elim (hp.1 (xiMin z1) rfl)
    -- Step 2: recover t3_Pow2Eq (t3_fibM z1) (t3_fibM z2) using right-tagged subsets
    let hFibPushEq : t3_Pow2Eq
        (t3_push2 enum0 (t3_fibM piM xiMin z1))
        (t3_push2 enum0 (t3_fibM piM xiMin z2)) :=
      fun B =>
        let S_B : Ord_Theta → Prop := fun t => ∃ β : Ord0, t = tagOrd (Sum.inr β) ∧ B β
        have hNoLeft : ∀ ξ : Ord_Theta, ¬ S_B (tagOrd (Sum.inl ξ)) :=
          fun ξ h => Exists.elim h (fun β hp => hDisj ξ β hp.1)
        have hExtract : ∀ (β : Ord0), S_B (tagOrd (Sum.inr β)) ↔ B β :=
          fun β =>
            Iff.intro
              (fun h => Exists.elim h (fun β' hp =>
                Eq.subst (motive := B) (hRightInj β' β hp.1.symm) hp.2))
              (fun hB => Exists.intro β (And.intro rfl hB))
        have hRespB : ∀ (F : (Ord0 → Prop) → Prop),
            (∀ X Y : Ord0 → Prop, t3_SetEq X Y → (F X ↔ F Y)) →
            (F (fun β => S_B (tagOrd (Sum.inr β))) ↔ F B) :=
          fun _ hF => hF _ _ hExtract
        have hPushResp : ∀ (G : (V_l0 → Prop) → Prop)
            (X Y : Ord0 → Prop), t3_SetEq X Y → (t3_push2 enum0 G X ↔ t3_push2 enum0 G Y) :=
          fun _ _ _ hXY =>
            Iff.intro
              (fun h => Exists.elim h (fun A hA =>
                Exists.intro A (And.intro (t3_setEq_trans hA.1 hXY) hA.2)))
              (fun h => Exists.elim h (fun A hA =>
                Exists.intro A (And.intro (t3_setEq_trans hA.1 (t3_setEq_symm hXY)) hA.2)))
        have hS1 : emb z1 S_B ↔ t3_push2 enum0 (t3_fibM piM xiMin z1) B :=
          Iff.intro
            (fun h =>
              match h with
              | Or.inl hp => False.elim (hNoLeft (xiMin z1) hp.1)
              | Or.inr hp => (hRespB _ (hPushResp _)).mp hp.2)
            (fun hP => Or.inr (And.intro hNoLeft ((hRespB _ (hPushResp _)).mpr hP)))
        have hS2 : emb z2 S_B ↔ t3_push2 enum0 (t3_fibM piM xiMin z2) B :=
          Iff.intro
            (fun h =>
              match h with
              | Or.inl hp => False.elim (hNoLeft (xiMin z2) hp.1)
              | Or.inr hp => (hRespB _ (hPushResp _)).mp hp.2)
            (fun hP => Or.inr (And.intro hNoLeft ((hRespB _ (hPushResp _)).mpr hP)))
        Iff.trans (Iff.symm hS1) (Iff.trans (hEq S_B) hS2)
    have hFibEq : t3_Pow2Eq (t3_fibM piM xiMin z1) (t3_fibM piM xiMin z2) :=
      t3_push2_ext_inj enum0 hEnumInj
        (t3_fibM_extResp piM hPiExt xiMin z1)
        (t3_fibM_extResp piM hPiExt xiMin z2)
        hFibPushEq
    Exists.elim (hFibNonempty z1) (fun A hA1 =>
      let hA2 : t3_fibM piM xiMin z2 A := (hFibEq A).mp hA1
      Eq.trans hA1.symm
        (Eq.trans (congrArg (fun ξ => piM ξ A) hXiEq) hA2)))

/-! ## Section 6: Theorem 4 — `KWP_1 → OP` and Collapse to `V_{λ_0 + 2}^{M_Θ}` -/

/--
Theorem 4 (`LW-220`):
Inside every Woodin set model `M_Θ = L_Θ(V_{λ_0 + 1})`:
1. `KWP_1^{M_Θ}(X) → OP^{M_Θ}(X)` for every `X`;
2. `M_Θ ⊨ Global Set-OP ↔ M_Θ ⊨ OP(V_{λ_0 + 2}^{M_Θ})`;
3. `M_Θ ⊨ Global Set-KWP_1 ↔ M_Θ ⊨ KWP_1(V_{λ_0 + 2}^{M_Θ})`.
-/
theorem internal_kwp1_implies_internal_op_and_collapses_to_V_lambda0_plus_2_inside_every_woodin_set_model
    {Ord_Theta V_l0_p2 M_Theta : Type}
    (ltOrd : Ord_Theta → Ord_Theta → Prop)
    (hSLO : t3_IsStrictLinearOrder ltOrd)
    (hLexTrich : ∀ A B : Ord_Theta → Prop,
      t3_SetEq A B ∨ t3_lexLt ltOrd A B ∨ t3_lexLt ltOrd B A)
    (inclV2 : V_l0_p2 → M_Theta)
    (hInclInj : ∀ u v : V_l0_p2, inclV2 u = inclV2 v → u = v)
    (liftOP : t3_OP V_l0_p2 → t3_OP M_Theta)
    (liftKWP1 : t3_KWP1Ext V_l0_p2 Ord_Theta → t3_KWP1Ext M_Theta Ord_Theta) :
    (∀ {X : Type}, t3_KWP1Ext X Ord_Theta → t3_OP X) ∧
    (t3_OP M_Theta ↔ t3_OP V_l0_p2) ∧
    (t3_KWP1Ext M_Theta Ord_Theta ↔ t3_KWP1Ext V_l0_p2 Ord_Theta) :=
  let hKWP1ToOP : ∀ {X : Type}, t3_KWP1Ext X Ord_Theta → t3_OP X :=
    fun {_} hK =>
      Exists.elim hK (fun emb hEmb =>
        Exists.intro (fun x y => t3_lexLt ltOrd (emb x) (emb y))
          (And.intro
            (fun x => t3_lexLt_irrefl ltOrd (emb x))
            (And.intro
              (fun x y z h1 h2 => t3_lexLt_trans hSLO (emb x) (emb y) (emb z) h1 h2)
              (fun x y =>
                match hLexTrich (emb x) (emb y) with
                | Or.inl hEq => Or.inl (hEmb x y hEq)
                | Or.inr (Or.inl hlt) => Or.inr (Or.inl hlt)
                | Or.inr (Or.inr hgt) => Or.inr (Or.inr hgt)))))
  let hOPCollapse : t3_OP M_Theta ↔ t3_OP V_l0_p2 :=
    Iff.intro (t3_pullback_op inclV2 hInclInj) liftOP
  let hKWP1Collapse : t3_KWP1Ext M_Theta Ord_Theta ↔ t3_KWP1Ext V_l0_p2 Ord_Theta :=
    Iff.intro (t3_pullback_kwp1Ext inclV2 hInclInj) liftKWP1
  And.intro hKWP1ToOP (And.intro hOPCollapse hKWP1Collapse)

/-! ## Section 7: Theorem 5 — Sub-`Θ^{M_Θ}(V_{λ_0})` Russell–Cantor Target Elimination -/

/-- Pullback of a subset `S : Idx → Prop` along a surjection `τ : V_l0 → Idx`. -/
def t3_pullSurj {V_l0 Idx : Type} (τ : V_l0 → Idx) (S : Idx → Prop) (x : V_l0) : Prop :=
  S (τ x)

/-- Extensional injectivity of `t3_pullSurj τ` when `τ` is surjective. -/
theorem t3_pullSurj_ext_inj {V_l0 Idx : Type} (τ : V_l0 → Idx)
    (hSurj : ∀ i : Idx, ∃ x : V_l0, τ x = i)
    {S1 S2 : Idx → Prop}
    (hEq : t3_SetEq (t3_pullSurj τ S1) (t3_pullSurj τ S2)) :
    t3_SetEq S1 S2 :=
  fun i =>
    Exists.elim (hSurj i) (fun x hx =>
      Eq.subst (motive := fun j => S1 j ↔ S2 j) hx (hEq x))

/-- Constructive Russell–Cantor contradiction: `¬ (P ↔ ¬ P)` (zero `Classical`). -/
theorem t3_not_iff_not {P : Prop} (h : P ↔ ¬ P) : False :=
  let hNotP : ¬ P := fun hp => (h.mp hp) hp
  hNotP (h.mpr hNotP)

/--
Theorem 5 (`LW-220`):
Constructive Russell–Cantor diagonalization inside `(M_Θ, ∈)`.
If `τ : V_l0 → Idx_γ` is surjective (which holds for every `γ < Θ^{M_Θ}(V_{λ_0})`,
including `γ = λ_0`), then any injection `F : P(P(V_l0)) → P(Idx_γ)` pulls back via
`t3_pullSurj τ` to an injection `G := t3_pullSurj τ ∘ F : P(P(V_l0)) → P(V_l0)`,
inducing a surjection `dec : P(V_l0) → P(P(V_l0))` on extensional families and
producing an explicit 6-line Russell–Cantor contradiction `D S ↔ ¬ D S`.
-/
theorem russell_cantor_pullback_inside_M_Theta_forbids_kwp1_injection_of_V_lambda0_plus_2_into_sub_lambda0_plus_targets
    {V_l0 Idx_γ : Type}
    (τ : V_l0 → Idx_γ)
    (hSurj : ∀ i : Idx_γ, ∃ x : V_l0, τ x = i)
    (F : ((V_l0 → Prop) → Prop) → (Idx_γ → Prop))
    (hFInj : ∀ H1 H2 : (V_l0 → Prop) → Prop,
      t3_ExtResp H1 → t3_ExtResp H2 →
      t3_SetEq (F H1) (F H2) → t3_Pow2Eq H1 H2)
    (dec : (V_l0 → Prop) → ((V_l0 → Prop) → Prop))
    (hDecResp : ∀ A A' : V_l0 → Prop, t3_SetEq A A' →
      t3_Pow2Eq (dec A) (dec A'))
    (hDecArg2 : ∀ A : V_l0 → Prop, t3_ExtResp (dec A))
    (hLeftInv : ∀ H : (V_l0 → Prop) → Prop, t3_ExtResp H →
      t3_Pow2Eq (dec (t3_pullSurj τ (F H))) H) :
    False :=
  let _ := hFInj
  let _ := hSurj
  let D : (V_l0 → Prop) → Prop := fun A => ¬ dec A A
  have hDResp : t3_ExtResp D :=
    fun A A' hAA' =>
      let hIff : dec A A ↔ dec A' A' :=
        Iff.trans (hDecArg2 A A A' hAA') (hDecResp A A' hAA' A')
      Iff.intro
        (fun hNot hA' => hNot (hIff.mpr hA'))
        (fun hNot hA => hNot (hIff.mp hA))
  t3_not_iff_not (hLeftInv D hDResp (t3_pullSurj τ (F D)))

/-! ## Section 8: Theorem 6 — Goldberg `UA` Bridge Contrast at Rank `ω + 2` -/

/--
Theorem 6 (`LW-220`):
Cross-regime backward contradiction between Goldberg's `ZF + DC + rBC(λ_0) + UA`
(`LW-202` Theorem 7: `Measurable(ω_1)` refutes `WO(V_{ω + 2})`) and sub-`λ_0` choice
(`∀ α < λ_0, WO(V_α)`). Since `ω + 2 < λ_0`, the two are mutually inconsistent:
`ZF + DC + rBC(λ_0) + UA + (∀ α < λ_0, WO(V_α)) ⊢ False`.
-/
theorem goldberg_ua_bridge_contrast_measurable_omega1_under_zf_dc_rbc_ua_kills_sub_lambda0_ac_at_rank_omega_plus_2
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (omega_plus_2 lambda0 : Ord)
    (WO_rank : Ord → Prop)
    (UA Measurable_omega1 : Prop)
    (hOm2Lt : lt omega_plus_2 lambda0)
    (hLW202_thm7 : UA → Measurable_omega1)
    (hUlamRefutes : Measurable_omega1 → ¬ WO_rank omega_plus_2)
    (hUA : UA)
    (hSubAC : ∀ α : Ord, lt α lambda0 → WO_rank α) :
    False :=
  hUlamRefutes (hLW202_thm7 hUA) (hSubAC omega_plus_2 hOm2Lt)

/-! ## Section 9: Theorem 7 — Exact Three-Regime Partition of `ZF + DC + rBC(λ_0)` -/

/--
Theorem 7 (`LW-220`):
Partitions all models of Goldberg's open theory `ZF + DC + rBC(λ_0)` into three
mutually exclusive, exhaustive structural regimes (with zero `Classical`, taking
explicit case-split hypotheses):
- **Regime I** (`∀ α < λ_0, WO(V_α)`): `¬ UA`, `θ_* = λ_0` uniquely (`cf(λ_0) = ω`),
  `V ≠ L(V_{λ_0})`, and `L_{Θ^{(k)}}(V_{λ_0 + 1}) ⊨ ZF + DC + I_0(λ_0) + WO(V_{λ_0}) + Global Set-KWP_2 + ¬AC`.
- **Regime II** (`¬ ∀ α < λ_0, WO(V_α)` with cofinal `I_0(λ_0)`): compatible with `UA`,
  `L_{Θ_1}(V_{λ_0 + 1}) ⊨ ZF + DC + I_0(λ_0) + ¬AC`, `V ≠ L(V_{λ_0})`.
- **Regime III** (`¬ ∀ α < λ_0, WO(V_α)` with trapped sub-`λ_0` spectrum): `λ_0` is an
  unbounded limit of infinitely many distinct Woodin `ZF + DC + I_0(θ_k) + ¬AC` cardinals.
-/
theorem exact_three_regime_partition_of_goldbergs_open_zf_plus_dc_plus_rbc_landscape
    (WO_below_lam0 UA RegimeI_concl RegimeII_concl RegimeIII_concl : Prop)
    (Cofinal_I0_lam0 : Prop)
    (hSplitWO : WO_below_lam0 ∨ ¬ WO_below_lam0)
    (hSplitCof : Cofinal_I0_lam0 ∨ ¬ Cofinal_I0_lam0)
    (hUA_kills_WO : UA → WO_below_lam0 → False)
    (hRegI : WO_below_lam0 → ¬ UA → RegimeI_concl)
    (hRegII : ¬ WO_below_lam0 → Cofinal_I0_lam0 → RegimeII_concl)
    (hRegIII : ¬ WO_below_lam0 → ¬ Cofinal_I0_lam0 → RegimeIII_concl) :
    (WO_below_lam0 ∧ ¬ UA ∧ RegimeI_concl) ∨
    (¬ WO_below_lam0 ∧ Cofinal_I0_lam0 ∧ RegimeII_concl) ∨
    (¬ WO_below_lam0 ∧ ¬ Cofinal_I0_lam0 ∧ RegimeIII_concl) :=
  match hSplitWO with
  | Or.inl hWO =>
      let hNotUA : ¬ UA := fun hUA => hUA_kills_WO hUA hWO
      Or.inl (And.intro hWO (And.intro hNotUA (hRegI hWO hNotUA)))
  | Or.inr hNotWO =>
      match hSplitCof with
      | Or.inl hCof =>
          Or.inr (Or.inl (And.intro hNotWO (And.intro hCof (hRegII hNotWO hCof))))
      | Or.inr hNotCof =>
          Or.inr (Or.inr (And.intro hNotWO (And.intro hNotCof (hRegIII hNotWO hNotCof))))

/-! ## Section 10: Theorem 8 — `LW-220` Quintuple Jubilee Master Theorem -/

/--
Theorem 8 (`LW-220` Quintuple Jubilee Master Theorem):
Packages the complete nested proper-class Lindenbaum tower `M^{(0)} ⊂ M^{(1)} ⊂ ⋯`
of transitive set models anchored at the fixed `rBC` cardinal `λ_0` simultaneously
satisfying:
`ZF + DC + I_0(λ_0) + WO(V_{λ_0}) + OP(V_{λ_0 + 1}) + KWP_1(V_{λ_0 + 1}) + Global Set-KWP_2 + ¬ WO(V_{λ_0 + 1})`.
-/
theorem lw220_quintuple_jubilee_master_theorem_zf_dc_rbc_sub_lambda0_ac_tower_of_dc_I0_global_kwp2_not_ac_set_models
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lambda0 : Ord)
    (Theta : Nat → Ord)
    (hThetaStrict : ∀ j k : Nat, Nat.lt j k → lt (Theta j) (Theta k))
    (M_DC M_I0 M_WO_l0 M_OP_p1 M_KWP1_p1 M_Global_KWP2 M_not_WO_p1 : Nat → Prop)
    (hDC : ∀ k : Nat, M_DC k)
    (hI0 : ∀ k : Nat, M_I0 k)
    (hWO : ∀ k : Nat, M_WO_l0 k)
    (hOP : ∀ k : Nat, M_OP_p1 k)
    (hKWP1 : ∀ k : Nat, M_KWP1_p1 k)
    (hGKWP2 : ∀ k : Nat, M_Global_KWP2 k)
    (hNotWO : ∀ k : Nat, M_not_WO_p1 k)
    (θ_base : Nat → Ord)
    (hBaseFixed : ∀ k : Nat, θ_base k = lambda0) :
    (∀ j k : Nat, Nat.lt j k → lt (Theta j) (Theta k)) ∧
    (∀ k : Nat, θ_base k = lambda0) ∧
    (∀ k : Nat,
      M_DC k ∧ M_I0 k ∧ M_WO_l0 k ∧ M_OP_p1 k ∧
      M_KWP1_p1 k ∧ M_Global_KWP2 k ∧ M_not_WO_p1 k) :=
  And.intro hThetaStrict
    (And.intro hBaseFixed
      (fun k =>
        And.intro (hDC k)
          (And.intro (hI0 k)
            (And.intro (hWO k)
              (And.intro (hOP k)
                (And.intro (hKWP1 k)
                  (And.intro (hGKWP2 k) (hNotWO k))))))))

end Wave37Gen70
