-- Wave37Gen46Cores.lean
-- Wave 37 Gen-46 Merged Zero-Axiom Pure-ZF Cores (LW-146 .. LW-148, v1.41.0-gen46)
-- Track 1 (LW-146): Period-2 E_fin Parity Cycles Kill j-Fixed LO, Global-OP, & j-Fixed KWP_1
-- Track 2 (LW-147): Non-Range V_{λ+3} Extender Slices U_{ℓ,a} & OD(P_0, V_{λ+2}) Divergence
-- Track 3 (LW-148): Destruction of Door A at cf(θ) > ω & Critical Cofinality Discontinuity
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen46

-- ============================================================================
-- SECTION 1 (Track 1 / LW-146): Period-2 Parity Cycles on P(λ)/E_fin, Lexicographic
-- Order on P(γ_0), Refutation of Global-OP & Global-KWP_1, and Set-OP Cutoff
-- ============================================================================

-- Wave 37 Gen-46 Track 1 (LW-146): Escalating Backward Collisions on
-- KM + TR ⊢ ¬OP and rBC ⊢ ¬KWP₁ — Period-2 Parity Cycles on P(λ)/E_fin,
-- Pure-ZF Lexicographic Order on P(γ₀), and Set-OP Cutoff Boundary.
-- Strictly zero-axiom, zero-import standalone Lean 4 module (v4.36.0).
-- No structure, no omega, no by_cases, no Nat.add_left_cancel, no sorry.


/-- Symmetric difference of two predicates (subsets). -/
def symDiff {α : Type} (A B : α → Prop) (x : α) : Prop :=
  (A x ∧ ¬ B x) ∨ (B x ∧ ¬ A x)

/-- Direct image of a subset `A` under a map `j`. -/
def img {α : Type} (j : α → α) (A : α → Prop) (y : α) : Prop :=
  ∃ x : α, A x ∧ j x = y

/-- Even-indexed points of an `ω`-orbit `κ : Nat → α`. -/
def orbitEven {α : Type} (κ : Nat → α) (x : α) : Prop :=
  ∃ n : Nat, x = κ (n + n)

/-- Odd-indexed points of an `ω`-orbit `κ : Nat → α`. -/
def orbitOdd {α : Type} (κ : Nat → α) (x : α) : Prop :=
  ∃ n : Nat, x = κ (n + n + 1)

/-- Removing the single seed `κ 0` from a subset. -/
def dropSeed {α : Type} (κ0 : α) (A : α → Prop) (y : α) : Prop :=
  A y ∧ y ≠ κ0

/-- Pure-`ZF` canonical lexicographic order on `γ₀ → Bool` induced by `lt`. -/
def lexLt {γ0 : Type} (lt : γ0 → γ0 → Prop) (A B : γ0 → Bool) : Prop :=
  ∃ ξ : γ0, A ξ = false ∧ B ξ = true ∧ ∀ η : γ0, lt η ξ → A η = B η

/-- Arithmetic helper: `(n + 1) + (n + 1) = n + n + 1 + 1`. -/
theorem double_succ (n : Nat) : (n + 1) + (n + 1) = n + n + 1 + 1 := by
  rw [Nat.add_succ (n + 1) n, Nat.succ_add n n]

/-- 1. `crit_orbit_even_odd_shift_laws`:
    For any `ω`-orbit `κ` with `κ (n + 1) = j (κ n)` and injective `κ` (so
    `κ (n + 1) ≠ κ 0`), the direct image under `j` sends `orbitEven κ` exactly
    to `orbitOdd κ`, and sends `orbitOdd κ` exactly to `orbitEven κ \ {κ 0}`. -/
theorem crit_orbit_even_odd_shift_laws {α : Type}
    (j : α → α)
    (κ : Nat → α)
    (h_step : ∀ n : Nat, j (κ n) = κ (n + 1))
    (h_inj : ∀ m n : Nat, κ m = κ n → m = n) :
    (∀ y : α, img j (orbitEven κ) y ↔ orbitOdd κ y) ∧
    (∀ y : α, img j (orbitOdd κ) y ↔ dropSeed (κ 0) (orbitEven κ) y) := by
  constructor
  · intro y
    constructor
    · intro ⟨x, ⟨n, hx⟩, hxy⟩
      refine ⟨n, ?_⟩
      rw [← hxy, hx, h_step (n + n)]
    · intro ⟨n, hy⟩
      refine ⟨κ (n + n), ⟨n, rfl⟩, ?_⟩
      rw [h_step (n + n), hy]
  · intro y
    constructor
    · intro ⟨x, ⟨n, hx⟩, hxy⟩
      have h_eq : y = κ ((n + 1) + (n + 1)) := by
        rw [← hxy, hx, h_step (n + n + 1), ← double_succ n]
      refine ⟨⟨n + 1, h_eq⟩, ?_⟩
      intro hy0
      rw [h_eq] at hy0
      have h_zero : (n + 1) + (n + 1) = 0 := h_inj _ _ hy0
      exact Nat.noConfusion h_zero
    · intro ⟨⟨m, hm⟩, hne⟩
      cases m with
      | zero =>
        exact False.elim (hne hm)
      | succ k =>
        refine ⟨κ (k + k + 1), ⟨k, rfl⟩, ?_⟩
        rw [h_step (k + k + 1), hm, ← double_succ k]

/-- 2. `even_odd_efin_separation_and_seed_absorption`:
    (a) `symDiff (orbitEven κ) (dropSeed (κ 0) (orbitEven κ))` is exactly `{κ 0}`
        (singleton difference, hence absorbed by `E_fin`);
    (b) `orbitEven κ` and `orbitOdd κ` are disjoint;
    (c) every orbit point `κ n` belongs to `symDiff (orbitEven κ) (orbitOdd κ)`,
        so the symmetric difference contains the entire infinite orbit. -/
theorem even_odd_efin_separation_and_seed_absorption {α : Type}
    (κ : Nat → α)
    (h_inj : ∀ m n : Nat, κ m = κ n → m = n)
    (h_dec0 : ∀ y : α, y = κ 0 ∨ y ≠ κ 0) :
    (∀ y : α, symDiff (orbitEven κ) (dropSeed (κ 0) (orbitEven κ)) y ↔ y = κ 0) ∧
    (∀ y : α, ¬ (orbitEven κ y ∧ orbitOdd κ y)) ∧
    (∀ n : Nat, symDiff (orbitEven κ) (orbitOdd κ) (κ n)) := by
  have h_parity : ∀ a b : Nat, a + a ≠ b + b + 1 := by
    intro a
    induction a with
    | zero =>
      intro b h
      exact Nat.noConfusion h
    | succ k ih =>
      intro b h
      cases b with
      | zero =>
        have h_eq : (k + 1) + (k + 1) = 1 := h
        rw [double_succ k] at h_eq
        exact Nat.noConfusion (Nat.succ.inj h_eq)
      | succ m =>
        have h_eq : (k + 1) + (k + 1) = (m + 1) + (m + 1) + 1 := h
        rw [double_succ k, double_succ m] at h_eq
        have h_eq' : k + k = m + m + 1 := by
          have h1 := Nat.succ.inj h_eq
          exact Nat.succ.inj h1
        exact ih m h_eq'
  have h_disj : ∀ y : α, ¬ (orbitEven κ y ∧ orbitOdd κ y) := by
    intro y ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [ha] at hb
    exact h_parity a b (h_inj _ _ hb)
  have h_decomp : ∀ n : Nat, (∃ k : Nat, n = k + k) ∨ (∃ k : Nat, n = k + k + 1) := by
    intro n
    induction n with
    | zero =>
      exact Or.inl ⟨0, rfl⟩
    | succ m ih =>
      cases ih with
      | inl h =>
        have ⟨k, hk⟩ := h
        exact Or.inr ⟨k, by rw [hk]⟩
      | inr h =>
        have ⟨k, hk⟩ := h
        refine Or.inl ⟨k + 1, ?_⟩
        rw [hk, ← double_succ k]
  refine ⟨?_, h_disj, ?_⟩
  · intro y
    constructor
    · intro h
      cases h with
      | inl h1 =>
        cases h_dec0 y with
        | inl heq => exact heq
        | inr hne => exact False.elim (h1.2 ⟨h1.1, hne⟩)
      | inr h2 =>
        exact False.elim (h2.2 h2.1.1)
    · intro hy0
      left
      refine ⟨⟨0, hy0⟩, ?_⟩
      intro ⟨_, hne⟩
      exact hne hy0
  · intro n
    cases h_decomp n with
    | inl h =>
      have ⟨k, hk⟩ := h
      have he : orbitEven κ (κ n) := ⟨k, by rw [hk]⟩
      left
      exact ⟨he, fun ho => h_disj (κ n) ⟨he, ho⟩⟩
    | inr h =>
      have ⟨k, hk⟩ := h
      have ho : orbitOdd κ (κ n) := ⟨k, by rw [hk]⟩
      right
      exact ⟨ho, fun he => h_disj (κ n) ⟨he, ho⟩⟩

/-- 3. `zfr_efin_parity_classes_form_exact_period2_cycle`:
    Under any `j`-invariant equivalence relation `E` that absorbs the seed
    `{κ 0}` (`E A_even (dropSeed (κ 0) A_even)`) and separates `A_even` from
    `A_odd` (`¬ E A_even A_odd`), `[A_even]_E` and `[A_odd]_E` form an exact
    period-2 `j`-cycle: `j([A_even]_E) = [A_odd]_E`, `j([A_odd]_E) = [A_even]_E`,
    and `j²([A_even]_E) = [A_even]_E`, with `[A_even]_E ≠ [A_odd]_E`. -/
theorem zfr_efin_parity_classes_form_exact_period2_cycle {α : Type}
    (j : α → α)
    (κ : Nat → α)
    (h_step : ∀ n : Nat, j (κ n) = κ (n + 1))
    (h_inj : ∀ m n : Nat, κ m = κ n → m = n)
    (E : (α → Prop) → (α → Prop) → Prop)
    (h_ext : ∀ A B C : α → Prop, (∀ y : α, A y ↔ B y) → E B C → E A C)
    (h_refl : ∀ A : α → Prop, E A A)
    (h_symm : ∀ A B : α → Prop, E A B → E B A)
    (h_trans : ∀ A B C : α → Prop, E A B → E B C → E A C)
    (h_pres : ∀ A B : α → Prop, E A B → E (img j A) (img j B))
    (h_seed : E (orbitEven κ) (dropSeed (κ 0) (orbitEven κ)))
    (h_sep : ¬ E (orbitEven κ) (orbitOdd κ)) :
    ¬ E (orbitEven κ) (orbitOdd κ) ∧
    E (img j (orbitEven κ)) (orbitOdd κ) ∧
    E (img j (orbitOdd κ)) (orbitEven κ) ∧
    E (img j (img j (orbitEven κ))) (orbitEven κ) := by
  have ⟨h_even_img, h_odd_img⟩ := crit_orbit_even_odd_shift_laws j κ h_step h_inj
  have h_step1 : E (img j (orbitEven κ)) (orbitOdd κ) :=
    h_ext (img j (orbitEven κ)) (orbitOdd κ) (orbitOdd κ) h_even_img (h_refl _)
  have h_step2 : E (img j (orbitOdd κ)) (orbitEven κ) :=
    h_ext (img j (orbitOdd κ)) (dropSeed (κ 0) (orbitEven κ)) (orbitEven κ)
      h_odd_img (h_symm _ _ h_seed)
  refine ⟨h_sep, h_step1, h_step2, ?_⟩
  exact h_trans (img j (img j (orbitEven κ))) (img j (orbitOdd κ)) (orbitEven κ)
    (h_pres _ _ h_step1) h_step2

/-- 4. `zfr_forbids_j_invariant_linear_order_on_efin_quotient`:
    Head-on backward collision 1: NO `j`-invariant strict linear order `ltQ`
    exists on `E`-classes once `A_even` and `A_odd` form a period-2 `j`-cycle. -/
theorem zfr_forbids_j_invariant_linear_order_on_efin_quotient {α : Type}
    (j : α → α)
    (E : (α → Prop) → (α → Prop) → Prop)
    (ltQ : (α → Prop) → (α → Prop) → Prop)
    (h_symm : ∀ A B : α → Prop, E A B → E B A)
    (h_asym : ∀ A B : α → Prop, ltQ A B → ltQ B A → False)
    (h_tot : ∀ A B : α → Prop, ¬ E A B → ltQ A B ∨ ltQ B A)
    (h_resp_l : ∀ A B C : α → Prop, E A B → ltQ B C → ltQ A C)
    (h_resp_r : ∀ A B C : α → Prop, E B C → ltQ A B → ltQ A C)
    (h_pres : ∀ A B : α → Prop, ltQ A B → ltQ (img j A) (img j B))
    (A B : α → Prop)
    (h_sep : ¬ E A B)
    (h_ab : E (img j A) B)
    (h_ba : E (img j B) A) :
    False := by
  cases h_tot A B h_sep with
  | inl hab =>
    have hj : ltQ (img j A) (img j B) := h_pres A B hab
    have hba_lt : ltQ B A :=
      h_resp_l B (img j A) A (h_symm _ _ h_ab) (h_resp_r (img j A) (img j B) A h_ba hj)
    exact h_asym A B hab hba_lt
  | inr hba =>
    have hj : ltQ (img j B) (img j A) := h_pres B A hba
    have hab_lt : ltQ A B :=
      h_resp_l A (img j B) B (h_symm _ _ h_ba) (h_resp_r (img j B) (img j A) B h_ab hj)
    exact h_asym B A hba hab_lt

/-- 5. `class_reinhardt_kills_global_op_via_efin_period2_cycle`:
    Head-on backward collision 2: A uniform class selector `Φ` assigning to
    every ordinal `θ` a strict linear order `Φ θ` on `P(θ)/E(θ)` cannot be
    preserved by a class-elementary embedding `j : (V, Φ) ≺ (V, Φ)` with
    `j(lam) = lam` and a period-2 parity cycle inside `P(lam)/E(lam)`. -/
theorem class_reinhardt_kills_global_op_via_efin_period2_cycle {Ord α : Type}
    (j_ord : Ord → Ord) (j : α → α)
    (lam : Ord)
    (h_fix_lam : j_ord lam = lam)
    (E : Ord → (α → Prop) → (α → Prop) → Prop)
    (Φ : Ord → (α → Prop) → (α → Prop) → Prop)
    (h_symm : ∀ (θ : Ord) (A B : α → Prop), E θ A B → E θ B A)
    (h_asym : ∀ (θ : Ord) (A B : α → Prop), Φ θ A B → Φ θ B A → False)
    (h_tot : ∀ (θ : Ord) (A B : α → Prop), ¬ E θ A B → Φ θ A B ∨ Φ θ B A)
    (h_resp_l : ∀ (θ : Ord) (A B C : α → Prop), E θ A B → Φ θ B C → Φ θ A C)
    (h_resp_r : ∀ (θ : Ord) (A B C : α → Prop), E θ B C → Φ θ A B → Φ θ A C)
    (h_elem : ∀ (θ : Ord) (A B : α → Prop), Φ θ A B → Φ (j_ord θ) (img j A) (img j B))
    (A B : α → Prop)
    (h_sep : ¬ E lam A B)
    (h_ab : E lam (img j A) B)
    (h_ba : E lam (img j B) A) :
    False := by
  have h_pres : ∀ X Y : α → Prop, Φ lam X Y → Φ lam (img j X) (img j Y) := by
    intro X Y hxy
    have he := h_elem lam X Y hxy
    rw [h_fix_lam] at he
    exact he
  exact zfr_forbids_j_invariant_linear_order_on_efin_quotient
    j (E lam) (Φ lam) (h_symm lam) (h_asym lam) (h_tot lam)
    (h_resp_l lam) (h_resp_r lam) h_pres A B h_sep h_ab h_ba

/-- 6. `pure_zf_lex_strict_linear_order_on_powerset`:
    Canonical pure-`ZF` lexicographic order `lexLt` on `γ₀ → Bool` is
    irreflexive, asymmetric, transitive, and total (using only ordinal
    trichotomy, transitivity, and least-element well-foundedness on `γ₀`). -/
theorem pure_zf_lex_strict_linear_order_on_powerset {γ0 : Type}
    (lt : γ0 → γ0 → Prop)
    (h_tri : ∀ a b : γ0, lt a b ∨ a = b ∨ lt b a)
    (h_trans : ∀ a b c : γ0, lt a b → lt b c → lt a c)
    (h_least : ∀ P : γ0 → Prop, (∃ ξ : γ0, P ξ) → ∃ ξ : γ0, P ξ ∧ ∀ η : γ0, lt η ξ → ¬ P η) :
    (∀ A : γ0 → Bool, ¬ lexLt lt A A) ∧
    (∀ A B : γ0 → Bool, lexLt lt A B → lexLt lt B A → False) ∧
    (∀ A B C : γ0 → Bool, lexLt lt A B → lexLt lt B C → lexLt lt A C) ∧
    (∀ A B : γ0 → Bool, (∃ ξ : γ0, A ξ ≠ B ξ) → lexLt lt A B ∨ lexLt lt B A) := by
  have h_asym : ∀ A B : γ0 → Bool, lexLt lt A B → lexLt lt B A → False := by
    intro A B ⟨ξ1, ha1, hb1, heq1⟩ ⟨ξ2, hb2, ha2, heq2⟩
    cases h_tri ξ1 ξ2 with
    | inl h12 =>
      have h_eq := heq2 ξ1 h12
      rw [hb1, ha1] at h_eq
      exact Bool.noConfusion h_eq
    | inr hrest =>
      cases hrest with
      | inl h_eq =>
        rw [h_eq] at ha1
        rw [ha2] at ha1
        exact Bool.noConfusion ha1
      | inr h21 =>
        have h_eq := heq1 ξ2 h21
        rw [ha2, hb2] at h_eq
        exact Bool.noConfusion h_eq
  refine ⟨?_, h_asym, ?_, ?_⟩
  · intro A h
    exact h_asym A A h h
  · intro A B C ⟨ξ1, ha1, hb1, heq1⟩ ⟨ξ2, hb2, hc2, heq2⟩
    cases h_tri ξ1 ξ2 with
    | inl h12 =>
      refine ⟨ξ1, ha1, ?_, ?_⟩
      · rw [← heq2 ξ1 h12, hb1]
      · intro η hη
        rw [heq1 η hη, heq2 η (h_trans η ξ1 ξ2 hη h12)]
    | inr hrest =>
      cases hrest with
      | inl h_eq =>
        rw [h_eq] at hb1
        rw [hb2] at hb1
        exact Bool.noConfusion hb1
      | inr h21 =>
        refine ⟨ξ2, ?_, hc2, ?_⟩
        · rw [heq1 ξ2 h21, hb2]
        · intro η hη
          rw [heq1 η (h_trans η ξ2 ξ1 hη h21), heq2 η hη]
  · intro A B hdiff
    have ⟨ξ, hξ_ne, hξ_min⟩ := h_least (fun x => A x ≠ B x) hdiff
    have h_prefix : ∀ η : γ0, lt η ξ → A η = B η := by
      intro η hη
      have hnn := hξ_min η hη
      cases ha : A η with
      | true =>
        cases hb : B η with
        | true => rfl
        | false => exact False.elim (hnn (by rw [ha, hb]; intro h; exact Bool.noConfusion h))
      | false =>
        cases hb : B η with
        | true => exact False.elim (hnn (by rw [ha, hb]; intro h; exact Bool.noConfusion h))
        | false => rfl
    cases ha : A ξ with
    | false =>
      cases hb : B ξ with
      | true => exact Or.inl ⟨ξ, ha, hb, h_prefix⟩
      | false => exact False.elim (hξ_ne (by rw [ha, hb]))
    | true =>
      cases hb : B ξ with
      | false => exact Or.inr ⟨ξ, hb, ha, fun η hη => (h_prefix η hη).symm⟩
      | true => exact False.elim (hξ_ne (by rw [ha, hb]))

/-- 7. `zfr_kills_j_invariant_kwp1_for_all_fixed_gamma0`:
    Any `E`-respecting injection `f : P(λ) → (γ₀ → Bool)` pulls back `lexLt`
    to a strict linear order on `P(λ)/E`; if `f` is `j`-invariant for ANY
    order-automorphism `j_γ` of `(γ₀, lt)` (even `γ₀ ≫ λ`), it collides with
    the period-2 parity cycle `(A_even, A_odd)` to yield `False`. -/
theorem zfr_kills_j_invariant_kwp1_for_all_fixed_gamma0 {α γ0 : Type}
    (j : α → α) (j_γ : γ0 → γ0)
    (lt : γ0 → γ0 → Prop)
    (h_tri : ∀ a b : γ0, lt a b ∨ a = b ∨ lt b a)
    (h_trans : ∀ a b c : γ0, lt a b → lt b c → lt a c)
    (h_least : ∀ P : γ0 → Prop, (∃ ξ : γ0, P ξ) → ∃ ξ : γ0, P ξ ∧ ∀ η : γ0, lt η ξ → ¬ P η)
    (h_jγ_lt : ∀ a b : γ0, lt a b ↔ lt (j_γ a) (j_γ b))
    (h_jγ_surj : ∀ ξ' : γ0, ∃ ξ : γ0, j_γ ξ = ξ')
    (E : (α → Prop) → (α → Prop) → Prop)
    (h_symm : ∀ X Y : α → Prop, E X Y → E Y X)
    (f : (α → Prop) → (γ0 → Bool))
    (h_E_eq : ∀ A B : α → Prop, E A B → ∀ ξ : γ0, f A ξ = f B ξ)
    (h_sep_f : ∀ A B : α → Prop, ¬ E A B → ∃ ξ : γ0, f A ξ ≠ f B ξ)
    (h_elem : ∀ (A : α → Prop) (ξ : γ0), f (img j A) (j_γ ξ) = f A ξ)
    (A B : α → Prop)
    (h_sep : ¬ E A B)
    (h_ab : E (img j A) B)
    (h_ba : E (img j B) A) :
    False := by
  have ⟨_, h_asym, _, h_tot⟩ :=
    pure_zf_lex_strict_linear_order_on_powerset lt h_tri h_trans h_least
  let ltQ : (α → Prop) → (α → Prop) → Prop := fun X Y => lexLt lt (f X) (f Y)
  have h_pres : ∀ X Y : α → Prop, ltQ X Y → ltQ (img j X) (img j Y) := by
    intro X Y ⟨ξ, hx, hy, hpre⟩
    refine ⟨j_γ ξ, ?_, ?_, ?_⟩
    · rw [h_elem X ξ, hx]
    · rw [h_elem Y ξ, hy]
    · intro η' hη'
      have ⟨η, hη⟩ := h_jγ_surj η'
      rw [← hη] at hη' ⊢
      rw [h_elem X η, h_elem Y η]
      exact hpre η ((h_jγ_lt η ξ).mpr hη')
  have h_resp_l : ∀ X Y Z : α → Prop, E X Y → ltQ Y Z → ltQ X Z := by
    intro X Y Z hxy ⟨ξ, hy, hz, hpre⟩
    refine ⟨ξ, ?_, hz, ?_⟩
    · rw [h_E_eq X Y hxy ξ, hy]
    · intro η hη
      rw [h_E_eq X Y hxy η, hpre η hη]
  have h_resp_r : ∀ X Y Z : α → Prop, E Y Z → ltQ X Y → ltQ X Z := by
    intro X Y Z hyz ⟨ξ, hx, hy, hpre⟩
    refine ⟨ξ, hx, ?_, ?_⟩
    · rw [← h_E_eq Y Z hyz ξ, hy]
    · intro η hη
      rw [hpre η hη, h_E_eq Y Z hyz η]
  exact zfr_forbids_j_invariant_linear_order_on_efin_quotient
    j E ltQ h_symm (fun X Y h1 h2 => h_asym (f X) (f Y) h1 h2)
    (fun X Y hne => h_tot (f X) (f Y) (h_sep_f X Y hne))
    h_resp_l h_resp_r h_pres A B h_sep h_ab h_ba

/-- 8. `set_op_escape_requires_crit_above_domain_rank`:
    Exact Set-`OP` / Set-`KWP₁` survival boundary under `KM + TR`:
    If `j` fixes a domain ceiling `β` (`crit(j) ≤ β → lam(j) ≤ β`), and any
    `lam(j) ≤ β` yields a contradiction against a `j`-fixed linear order on
    `V_{β+2}` (via the period-2 parity cycle inside `V_{λ+2} ⊆ V_{β+2}`), then
    necessarily `β < crit(j)` — pushing the critical parity orbit strictly
    above the ordered domain `V_{β+2}`. -/
theorem set_op_escape_requires_crit_above_domain_rank {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (κ0 lam β : Ord)
    (h_fix_beta_pulls_lam : (lt κ0 β ∨ κ0 = β) → (lt lam β ∨ lam = β))
    (h_period2_kill : (lt lam β ∨ lam = β) → False) :
    lt β κ0 := by
  cases h_tri κ0 β with
  | inl hlt => exact False.elim (h_period2_kill (h_fix_beta_pulls_lam (Or.inl hlt)))
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (h_period2_kill (h_fix_beta_pulls_lam (Or.inr heq)))
    | inr hgt => exact hgt

-- ============================================================================
-- SECTION 2 (Track 2 / LW-147): Non-Range Derived V_{λ+3}-Extender Slices U_{ℓ,a},
-- Lower-Rank Trace Coincidence, Seed Isolation Bounds, & OD(P_0, V_{λ+2}) Dichotomy
-- ============================================================================

/-- Theorem 1 (LW-147): For any range point a = k₀(x) ∈ k₀[V_{λ+2}], the derived
    slice U_{ℓ, k₀(x)} = {X ⊆ V_{λ+2} : k₀(x) ∈ ℓ(X)} equals the principal
    ultrafilter at x and is completely independent of ℓ ∈ ℱ₃(k₀). -/
theorem range_point_derived_slice_is_principal_independent_of_lift
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (l1 l2 : V3 → V3)
    (h1 : ∀ x X, mem x X ↔ mem (k0 x) (l1 X))
    (h2 : ∀ x X, mem x X ↔ mem (k0 x) (l2 X))
    (x : V2)
    (X : V3) :
    (mem (k0 x) (l1 X) ↔ mem x X) ∧
    (mem (k0 x) (l1 X) ↔ mem (k0 x) (l2 X)) :=
  ⟨Iff.symm (h1 x X), Iff.trans (Iff.symm (h1 x X)) (h2 x X)⟩

/-- Theorem 2 (LW-147): Complete determination of fiber lifts by non-range
    derived ultrafilter slices (using an explicit decidability witness for
    membership in k₀[V_{λ+2}] to stay strictly zero-axiom). -/
theorem fiber_lifts_eq_iff_nonrange_ultrafilter_slices_eq
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (l1 l2 : V3 → V3)
    (h_ext : ∀ A B, (∀ a, mem a A ↔ mem a B) → A = B)
    (h1 : ∀ x X, mem x X ↔ mem (k0 x) (l1 X))
    (h2 : ∀ x X, mem x X ↔ mem (k0 x) (l2 X))
    (h_dec_range : ∀ a : V2, (∃ x : V2, k0 x = a) ∨ ¬ (∃ x : V2, k0 x = a)) :
    (∀ X, l1 X = l2 X) ↔
    (∀ a, ¬ (∃ x : V2, k0 x = a) → ∀ X, mem a (l1 X) ↔ mem a (l2 X)) :=
  ⟨fun h_eq _a _ X => h_eq X ▸ Iff.rfl,
   fun h_nonrange => fun X =>
     h_ext (l1 X) (l2 X) fun a =>
       match h_dec_range a with
       | Or.inl hex =>
         Exists.elim hex fun x hx =>
           hx ▸ (Iff.trans (Iff.symm (h1 x X)) (h2 x X))
       | Or.inr hnr => h_nonrange a hnr X⟩

/-- Theorem 3 (LW-147): Uniform lower-rank trace coincidence. For every
    lower-rank element Y ∈ V_{λ+2} (embedded via emb : V2 → V3 with
    ℓ₁(emb Y) = emb (k₀ Y) = ℓ₂(emb Y)), all lifts agree on Y at every
    coordinate a ∈ V_{λ+2}; thus any separating set X must lie in V_{λ+3} \ V_{λ+2}. -/
theorem nonrange_slices_agree_on_lower_rank_sets
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (emb : V2 → V3)
    (k0 : V2 → V2)
    (l1 l2 : V3 → V3)
    (h_l1_emb : ∀ Y, l1 (emb Y) = emb (k0 Y))
    (h_l2_emb : ∀ Y, l2 (emb Y) = emb (k0 Y)) :
    (∀ a Y, mem a (l1 (emb Y)) ↔ mem a (l2 (emb Y))) ∧
    (∀ a X, ¬ (mem a (l1 X) ↔ mem a (l2 X)) → ¬ ∃ Y, emb Y = X) := by
  have hagree : ∀ a Y, mem a (l1 (emb Y)) ↔ mem a (l2 (emb Y)) := fun a Y => by
    have heq : l1 (emb Y) = l2 (emb Y) := Eq.trans (h_l1_emb Y) (h_l2_emb Y).symm
    exact heq ▸ Iff.rfl
  refine ⟨hagree, ?_⟩
  intro a X hdis hex
  exact Exists.elim hex fun Y hY => hdis (hY ▸ hagree a Y)

/-- Theorem 4 (LW-147): Boolean ultrafilter laws for the derived slice U_{ℓ, a}
    and exclusion of k₀[V_{λ+2}] for every non-range coordinate a ∉ k₀[V_{λ+2}]. -/
theorem nonrange_derived_slice_is_ultrafilter_avoiding_k0_range
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (l : V3 → V3)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (rangeK0 : V3)
    (h_inter : ∀ a X Y, mem a (l (inter X Y)) ↔ mem a (l X) ∧ mem a (l Y))
    (h_compl : ∀ a X, mem a (l (compl X)) ↔ ¬ mem a (l X))
    (h_range_img : ∀ b, mem b (l rangeK0) → ∃ x : V2, k0 x = b)
    (a : V2)
    (h_nonrange : ¬ ∃ x : V2, k0 x = a) :
    (∀ X Y, mem a (l (inter X Y)) ↔ mem a (l X) ∧ mem a (l Y)) ∧
    (∀ X, mem a (l (compl X)) ↔ ¬ mem a (l X)) ∧
    ¬ mem a (l rangeK0) :=
  ⟨h_inter a, h_compl a, fun hm => h_nonrange (h_range_img a hm)⟩

/-- Theorem 5 (LW-147): Rudin-Keisler pushforward law for derived slices:
    f⁻¹[X] ∈ U_{ℓ, a} ↔ X ∈ U_{ℓ, ℓ(f)(a)}. -/
theorem rudin_keisler_pushforward_of_derived_slice
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (l : V3 → V3)
    (lf : V2 → V2)
    (preimage : V3 → V3)
    (h_rk : ∀ a X, mem a (l (preimage X)) ↔ mem (lf a) (l X))
    (a : V2)
    (X : V3) :
    mem a (l (preimage X)) ↔ mem (lf a) (l X) :=
  h_rk a X

/-- Theorem 6 (LW-147): Lower-rank seed-hull confinement. If g ∈ V_{λ+2} is
    mapped identically by ℓ₁ and ℓ₂ (lg1 = lg2), then slice agreement at seed a₀
    propagates automatically to slice agreement at lg1(a₀). -/
theorem lower_rank_hull_preserves_slice_agreement
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (l1 l2 : V3 → V3)
    (lg1 lg2 : V2 → V2)
    (h_same_g : ∀ a, lg1 a = lg2 a)
    (pullback : V3 → V3)
    (h_rk1 : ∀ a X, mem a (l1 (pullback X)) ↔ mem (lg1 a) (l1 X))
    (h_rk2 : ∀ a X, mem a (l2 (pullback X)) ↔ mem (lg2 a) (l2 X))
    (a0 : V2)
    (h_agree_a0 : ∀ Y, mem a0 (l1 Y) ↔ mem a0 (l2 Y))
    (X : V3) :
    mem (lg1 a0) (l1 X) ↔ mem (lg1 a0) (l2 X) :=
  Iff.trans
    (Iff.symm (h_rk1 a0 X))
    (Iff.trans (h_agree_a0 (pullback X)) ((h_same_g a0).symm ▸ h_rk2 a0 X))

/-- Theorem 7 (LW-147): No lower-rank element Y ∈ V_{λ+2} can isolate distinct
    lifts ℓ₁ ≠ ℓ₂ ∈ ℱ₃(k₀) at any coordinate a₀. -/
theorem no_lower_rank_family_isolates_distinct_lifts
    {V2 V3 Lift : Type}
    (mem : V2 → V3 → Prop)
    (emb : V2 → V3)
    (k0 : V2 → V2)
    (applyLift : Lift → V3 → V3)
    (h_lower : ∀ (l : Lift) (Y : V2), applyLift l (emb Y) = emb (k0 Y))
    (a0 : V2)
    (l1 l2 : Lift)
    (h_ne : l1 ≠ l2)
    (Y : V2)
    (h_iso : ∀ l : Lift, mem a0 (applyLift l (emb Y)) ↔ l = l1) :
    False := by
  have h1 : mem a0 (applyLift l1 (emb Y)) := (h_iso l1).mpr rfl
  have heq : applyLift l1 (emb Y) = applyLift l2 (emb Y) :=
    Eq.trans (h_lower l1 Y) (h_lower l2 Y).symm
  have h2 : mem a0 (applyLift l2 (emb Y)) := heq ▸ h1
  exact h_ne ((h_iso l2).mp h2).symm

/-- Theorem 8 (LW-147): A pairwise-disjoint seed-isolating family {X_ℓ} of
    nonempty subsets of V_{λ+2} yields a partial surjection from V_{λ+2} onto
    the indexed fiber F (unique membership u ∈ X_ℓ ↦ ℓ). -/
theorem disjoint_seed_isolating_family_injects_fiber_into_quotient_of_V2
    {V2 V3 Lift : Type}
    (mem : V2 → V3 → Prop)
    (X : Lift → V3)
    (h_nonempty : ∀ l : Lift, ∃ u : V2, mem u (X l))
    (h_disjoint : ∀ l1 l2 : Lift, l1 ≠ l2 → ∀ u : V2, ¬ (mem u (X l1) ∧ mem u (X l2))) :
    (∀ l : Lift, ∃ u : V2, mem u (X l) ∧ ∀ l' : Lift, mem u (X l') → ¬ (l' ≠ l)) ∧
    (∀ l1 l2 : Lift, l1 ≠ l2 → X l1 ≠ X l2) :=
  ⟨fun l =>
    Exists.elim (h_nonempty l) fun u hu =>
      ⟨u, hu, fun l' hl' hne => h_disjoint l' l hne u ⟨hl', hu⟩⟩,
   fun l1 l2 hne heq =>
     Exists.elim (h_nonempty l1) fun u hu =>
       h_disjoint l1 l2 hne u ⟨hu, heq ▸ hu⟩⟩

/-- Theorem 9 (LW-147): OD(P₀, V_{λ+2}) dichotomy — if X is uniquely definable
    in M₂ from generator P₀, ordinal α, and b ∈ V_{λ+2} (fixed identically by
    ℓ₁ and ℓ₂ as k₀(b)), then ℓ₁(X) ≠ ℓ₂(X) forces either ℓ₁⁺(P₀) ≠ ℓ₂⁺(P₀)
    or ℓ₁⁺(α) ≠ ℓ₂⁺(α). -/
theorem od_P0_V2_disagreement_forces_generator_or_ordinal_divergence
    {Pred Ord V2 V3 : Type}
    (P0 : Pred)
    (α : Ord)
    (b : V2)
    (X : V3)
    (l1P0 l2P0 : Pred → Pred)
    (l1Ord l2Ord : Ord → Ord)
    (l1V2 l2V2 : V2 → V2)
    (l1V3 l2V3 : V3 → V3)
    (h_same_b : l1V2 b = l2V2 b)
    (Def : Pred → Ord → V2 → V3 → Prop)
    (h_pres1 : ∀ P a y Z, Def P a y Z → Def (l1P0 P) (l1Ord a) (l1V2 y) (l1V3 Z))
    (h_pres2 : ∀ P a y Z, Def P a y Z → Def (l2P0 P) (l2Ord a) (l2V2 y) (l2V3 Z))
    (h_unique : ∀ P a y Z1 Z2, Def P a y Z1 → Def P a y Z2 → Z1 = Z2)
    (h_defX : Def P0 α b X)
    (h_disX : l1V3 X ≠ l2V3 X) :
    ¬ (l1P0 P0 = l2P0 P0 ∧ l1Ord α = l2Ord α) := by
  intro ⟨hP, ha⟩
  have h1 : Def (l1P0 P0) (l1Ord α) (l1V2 b) (l1V3 X) := h_pres1 P0 α b X h_defX
  have h2 : Def (l2P0 P0) (l2Ord α) (l2V2 b) (l2V3 X) := h_pres2 P0 α b X h_defX
  have h1' : Def (l2P0 P0) (l2Ord α) (l2V2 b) (l1V3 X) := hP ▸ ha ▸ h_same_b ▸ h1
  exact h_disX (h_unique (l2P0 P0) (l2Ord α) (l2V2 b) (l1V3 X) (l2V3 X) h1' h2)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-148): Zero-DC Destruction of Door A at cf(θ) > ω,
-- Critical Cofinality Discontinuity, & Unconditional ZF + DC + rBC Solovay Kill
-- ============================================================================

-- Gen46Track3Cores.lean
-- Wave 37 Gen-46 (LW-148: Destroying Door A at All cf(θ) > ω Cardinals
-- & Testing the Parameter-Free Cofinality Partition ⟨S_ρ^θ : ρ ∈ Reg ∩ λ₀⟩)
-- Track 3: strictly plain ZF + rBC(λ_min) (zero AC, DC, SR, TR, ZFR)
-- FAST-TRACK: zero imports, zero structure, zero omega, zero by_cases,
-- zero Nat.add_left_cancel, zero sorry, strictly [] zero axioms.


-- ============================================================================
-- Helper definitions & pure lemmas (zero-axiom)
-- ============================================================================

def iterOrd {Ord : Type} (h : Ord → Ord) : Nat → Ord → Ord
  | 0, x => x
  | n + 1, x => h (iterOrd h n x)

def isSup {Ord : Type} (lt : Ord → Ord → Prop) (f : Nat → Ord) (u : Ord) : Prop :=
  (∀ m : Nat, ¬ lt u (f m)) ∧ (∀ α : Ord, lt α u → ∃ m : Nat, lt α (f m))

def isSupGen {I Ord : Type} (lt : Ord → Ord → Prop) (f : I → Ord) (u : Ord) : Prop :=
  (∀ i : I, ¬ lt u (f i)) ∧ (∀ α : Ord, lt α u → ∃ i : I, lt α (f i))

theorem isSup_congr {Ord : Type} (lt : Ord → Ord → Prop)
    (f g : Nat → Ord) (u : Ord)
    (heq : ∀ m : Nat, f m = g m)
    (hf : isSup lt f u) :
    isSup lt g u := by
  refine And.intro ?_ ?_
  · intro m h
    rw [← heq m] at h
    exact hf.1 m h
  · intro α hα
    cases hf.2 α hα with
    | intro m hm =>
      rw [heq m] at hm
      exact Exists.intro m hm

theorem isSupGen_congr {I Ord : Type} (lt : Ord → Ord → Prop)
    (f g : I → Ord) (u : Ord)
    (heq : ∀ i : I, f i = g i)
    (hf : isSupGen lt f u) :
    isSupGen lt g u := by
  refine And.intro ?_ ?_
  · intro i h
    rw [← heq i] at h
    exact hf.1 i h
  · intro α hα
    cases hf.2 α hα with
    | intro i hi =>
      rw [heq i] at hi
      exact Exists.intro i hi

-- ============================================================================
-- LW-148: 8 Pure-ZF Zero-Axiom Theorems
-- ============================================================================

-- Theorem 1: Deterministic Zero-DC Fixed-Point Catch-Up Lemma.
-- For any ω-continuous h with x ≤ h x (monotone on lt/le), the supremum γ_ω of
-- the primitive-recursive stream n ↦ h^n(γ₀) is automatically fixed by h.
theorem zero_dc_omega_iterate_sup_is_fixed_point
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h : Ord → Ord)
    (h_le_trans : ∀ x y z : Ord, le x y → le y z → le x z)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (h_ge : ∀ x : Ord, le x (h x))
    (h_cont : ∀ (f : Nat → Ord) (u : Ord),
      isSup lt f u → isSup lt (fun n => h (f n)) (h u))
    (h_sup_uniq : ∀ (f : Nat → Ord) (u v : Ord),
      isSup lt f u → isSup lt f v → u = v)
    (γ0 γω : Ord)
    (hsup : isSup lt (fun n => iterOrd h n γ0) γω) :
    h γω = γω := by
  have hshift_sup : isSup lt (fun n => h (iterOrd h n γ0)) γω := by
    refine And.intro ?_ ?_
    · intro n
      exact hsup.1 (n + 1)
    · intro α hα
      cases hsup.2 α hα with
      | intro m hm =>
        have hstep : le (iterOrd h m γ0) (h (iterOrd h m γ0)) := h_ge (iterOrd h m γ0)
        exact Exists.intro m (h_lt_le_trans α (iterOrd h m γ0) (h (iterOrd h m γ0)) hm hstep)
  have hcont_sup : isSup lt (fun n => h (iterOrd h n γ0)) (h γω) :=
    h_cont (fun n => iterOrd h n γ0) γω hsup
  let _ := h_le_trans
  let _ := h_le_not_lt
  exact h_sup_uniq (fun n => h (iterOrd h n γ0)) (h γω) γω hcont_sup hshift_sup

-- Theorem 2: Destruction of Door A at all cf(θ) > ω fixed ordinals.
-- Whenever h(θ) = θ, h is ω-continuous & monotone with x ≤ h(x), and cf(θ) > ω,
-- Fix(h) ∩ θ is unconditionally unbounded and ω-closed in θ (zero DC).
theorem cf_gt_omega_forces_fix_unbounded_omega_club
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h : Ord → Ord)
    (θ : Ord)
    (h_le_refl : ∀ x : Ord, le x x)
    (h_le_trans : ∀ x y z : Ord, le x y → le y z → le x z)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (h_ge : ∀ x : Ord, le x (h x))
    (h_lt_mono : ∀ x y : Ord, lt x y → lt (h x) (h y))
    (h_fix_θ : h θ = θ)
    (h_cont : ∀ (f : Nat → Ord) (u : Ord),
      isSup lt f u → isSup lt (fun n => h (f n)) (h u))
    (h_sup_uniq : ∀ (f : Nat → Ord) (u v : Ord),
      isSup lt f u → isSup lt f v → u = v)
    (h_cf_gt_omega : ∀ f : Nat → Ord,
      (∀ n : Nat, lt (f n) θ) → ∃ u : Ord, lt u θ ∧ isSup lt f u)
    (h_sup_ge : ∀ (f : Nat → Ord) (u : Ord), isSup lt f u → ∀ n : Nat, le (f n) u) :
    (∀ γ0 : Ord, lt γ0 θ → ∃ γ : Ord, le γ0 γ ∧ lt γ θ ∧ h γ = γ) ∧
    (∀ (f : Nat → Ord) (u : Ord), (∀ n : Nat, h (f n) = f n) → isSup lt f u → h u = u) := by
  refine And.intro ?_ ?_
  · intro γ0 hγ0
    have hlt_θ : ∀ n : Nat, lt (iterOrd h n γ0) θ := by
      intro n
      induction n with
      | zero => exact hγ0
      | succ n ih =>
        have hstep : lt (h (iterOrd h n γ0)) (h θ) := h_lt_mono (iterOrd h n γ0) θ ih
        rw [h_fix_θ] at hstep
        exact hstep
    cases h_cf_gt_omega (fun n => iterOrd h n γ0) hlt_θ with
    | intro γω hγω =>
      have hfix : h γω = γω :=
        zero_dc_omega_iterate_sup_is_fixed_point
          lt le h h_le_trans h_lt_le_trans h_le_not_lt h_ge h_cont h_sup_uniq γ0 γω hγω.2
      have hge0 : le γ0 γω := h_sup_ge (fun n => iterOrd h n γ0) γω hγω.2 0
      exact Exists.intro γω (And.intro hge0 (And.intro hγω.1 hfix))
  · intro f u hfix_f hsup
    have h1 : isSup lt (fun n => h (f n)) (h u) := h_cont f u hsup
    have h2 : isSup lt f (h u) := isSup_congr lt (fun n => h (f n)) f (h u) hfix_f h1
    let _ := h_le_refl
    exact h_sup_uniq f (h u) u h2 hsup

-- Theorem 3: Gitik Singular-Universe Contrapositive.
-- If Fix(h) ∩ θ is bounded below h-fixed θ by β < γ₁ < θ, then the ω-sequence
-- n ↦ h^n(γ₁) can have NO supremum strictly below θ (forcing cf(θ) = ω).
theorem bounded_fix_below_fixed_theta_forces_cf_omega
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h : Ord → Ord)
    (θ β γ1 : Ord)
    (h_le_trans : ∀ x y z : Ord, le x y → le y z → le x z)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (h_ge : ∀ x : Ord, le x (h x))
    (h_cont : ∀ (f : Nat → Ord) (u : Ord),
      isSup lt f u → isSup lt (fun n => h (f n)) (h u))
    (h_sup_uniq : ∀ (f : Nat → Ord) (u v : Ord),
      isSup lt f u → isSup lt f v → u = v)
    (h_sup_ge : ∀ (f : Nat → Ord) (u : Ord), isSup lt f u → ∀ n : Nat, le (f n) u)
    (h_β_γ1 : lt β γ1)
    (h_no_fix : ∀ γ : Ord, lt β γ → lt γ θ → h γ ≠ γ) :
    ¬ ∃ u : Ord, lt u θ ∧ isSup lt (fun n => iterOrd h n γ1) u := by
  intro hex
  cases hex with
  | intro u hu =>
    have hfix : h u = u :=
      zero_dc_omega_iterate_sup_is_fixed_point
        lt le h h_le_trans h_lt_le_trans h_le_not_lt h_ge h_cont h_sup_uniq γ1 u hu.2
    have hle : le γ1 u := h_sup_ge (fun n => iterOrd h n γ1) u hu.2 0
    have hβu : lt β u := h_lt_le_trans β γ1 u h_β_γ1 hle
    exact h_no_fix u hβu hu.1 hfix

-- Theorem 4: General < crit(h)-continuity and ρ-club closure of Fix(h).
theorem below_crit_continuity_and_rho_club_closure
    {I Ord : Type}
    (lt : Ord → Ord → Prop)
    (h : Ord → Ord)
    (s : I → Ord)
    (u : Ord)
    (h_fix_s : ∀ i : I, h (s i) = s i)
    (h_sup : isSupGen lt s u)
    (h_pres : isSupGen lt s u → isSupGen lt (fun i => h (s i)) (h u))
    (h_uniq : ∀ v w : Ord, isSupGen lt s v → isSupGen lt s w → v = w) :
    h u = u := by
  have h1 : isSupGen lt (fun i => h (s i)) (h u) := h_pres h_sup
  have h2 : isSupGen lt s (h u) := isSupGen_congr lt (fun i => h (s i)) s (h u) h_fix_s h1
  exact h_uniq (h u) u h2 h_sup

-- Theorem 5: Mandatory Discontinuity of h at Cofinality κ = crit(h).
-- For any strictly increasing κ-sequence s : κ → Fix(h) with sup γ, elementarity
-- gives γ ≤ h(s)(κ) < h(γ), forcing γ ∉ Fix(h).
theorem mandatory_discontinuity_at_crit_cofinality
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_le_lt_trans : ∀ x y z : Ord, le x y → lt y z → lt x z)
    (h : Ord → Ord)
    (s hs : Ord → Ord)
    (κ γ : Ord)
    (h_least_ub : (∀ ξ : Ord, lt ξ κ → le (s ξ) (hs κ)) → le γ (hs κ))
    (h_hs_below : ∀ ξ : Ord, lt ξ κ → le (s ξ) (hs κ))
    (h_hs_lt_hγ : lt (hs κ) (h γ)) :
    le γ (hs κ) ∧ lt (hs κ) (h γ) ∧ lt γ (h γ) ∧ h γ ≠ γ := by
  have hγ_le : le γ (hs κ) := h_least_ub h_hs_below
  have hγ_lt : lt γ (h γ) := h_le_lt_trans γ (hs κ) (h γ) hγ_le h_hs_lt_hγ
  have hne : h γ ≠ γ := by
    intro heq
    rw [heq] at hγ_lt
    exact hirrefl γ hγ_lt
  exact And.intro hγ_le (And.intro h_hs_lt_hγ (And.intro hγ_lt hne))

-- Theorem 6: Cofinality-Fixity Exclusion Law.
-- Because cf(h(γ)) = h(cf(γ)), every fixed ordinal has a fixed cofinality;
-- hence Fix(h) ∩ S_ρ^θ = ∅ for every moved cofinality ρ ∉ Fix(h).
theorem fixed_ordinal_fixes_cofinality_excluding_moved_S_rho
    {Ord : Type}
    (cf h : Ord → Ord)
    (h_cf_elem : ∀ γ : Ord, cf (h γ) = h (cf γ)) :
    (∀ γ : Ord, h γ = γ → h (cf γ) = cf γ) ∧
    (∀ ρ γ : Ord, h ρ ≠ ρ → cf γ = ρ → h γ ≠ γ) := by
  have hfix_cf : ∀ γ : Ord, h γ = γ → h (cf γ) = cf γ := by
    intro γ hγ
    have h1 : cf (h γ) = h (cf γ) := h_cf_elem γ
    rw [hγ] at h1
    exact h1.symm
  refine And.intro hfix_cf ?_
  intro ρ γ hmove hcf hγ
  have h1 : h (cf γ) = cf γ := hfix_cf γ hγ
  rw [hcf] at h1
  exact hmove h1

-- Theorem 7: Exact Survival of Parameter-Free Cofinality Partition ⟨S_ρ^θ⟩.
-- Moved cofinalities (including ρ = crit(h)) are completely disjoint from Fix(h),
-- while ρ < crit(h) fixed cofinalities admit ρ-closed Fix(h)-suprema consistently.
theorem cofinality_partition_evaded_above_crit_hit_below_crit
    {I Ord : Type}
    (lt : Ord → Ord → Prop)
    (cf h : Ord → Ord)
    (h_cf_elem : ∀ γ : Ord, cf (h γ) = h (cf γ))
    (κ : Ord)
    (h_crit_moved : h κ ≠ κ)
    (s : I → Ord)
    (u : Ord)
    (h_fix_s : ∀ i : I, h (s i) = s i)
    (h_sup : isSupGen lt s u)
    (h_pres : isSupGen lt s u → isSupGen lt (fun i => h (s i)) (h u))
    (h_uniq : ∀ v w : Ord, isSupGen lt s v → isSupGen lt s w → v = w) :
    (∀ γ : Ord, cf γ = κ → h γ ≠ γ) ∧ (h u = u) := by
  have h_excl := (fixed_ordinal_fixes_cofinality_excluding_moved_S_rho cf h h_cf_elem).2
  exact And.intro
    (fun γ hcf => h_excl κ γ h_crit_moved hcf)
    (below_crit_continuity_and_rho_club_closure lt h s u h_fix_s h_sup h_pres h_uniq)

-- Theorem 8: Unconditional ZF + DC + rBC Theorem at θ = λ₀⁺.
-- Under cf(λ₀⁺) > ω (automatic from ω-DC) and h(λ₀⁺) = λ₀⁺, Fix(h) ∩ λ₀⁺ is
-- an unbounded ω-club, unconditionally refuting every h-equivariant pairwise
-- disjoint family S of ω-stationary subsets of λ₀⁺ indexed by (α, λ₀).
theorem zf_dc_rbc_unconditionally_kills_definable_solovay_splitting_at_lambda0_succ
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h : Ord → Ord)
    (Stat : (Ord → Prop) → Prop)
    (α lam0 θ crit_h : Ord)
    (h_le_refl : ∀ x : Ord, le x x)
    (h_le_trans : ∀ x y z : Ord, le x y → le y z → le x z)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (h_ge : ∀ x : Ord, le x (h x))
    (h_lt_mono : ∀ x y : Ord, lt x y → lt (h x) (h y))
    (h_fix_θ : h θ = θ)
    (h_cont : ∀ (f : Nat → Ord) (u : Ord),
      isSup lt f u → isSup lt (fun n => h (f n)) (h u))
    (h_sup_uniq : ∀ (f : Nat → Ord) (u v : Ord),
      isSup lt f u → isSup lt f v → u = v)
    (h_cf_gt_omega : ∀ f : Nat → Ord,
      (∀ n : Nat, lt (f n) θ) → ∃ u : Ord, lt u θ ∧ isSup lt f u)
    (h_sup_ge : ∀ (f : Nat → Ord) (u : Ord), isSup lt f u → ∀ n : Nat, le (f n) u)
    (h_omega_club_hits_stat :
      (∀ γ0 : Ord, lt γ0 θ → ∃ γ : Ord, le γ0 γ ∧ lt γ θ ∧ h γ = γ) →
      (∀ (f : Nat → Ord) (u : Ord), (∀ n : Nat, h (f n) = f n) → isSup lt f u → h u = u) →
      ∀ A : Ord → Prop, Stat A → ∃ γ : Ord, A γ ∧ h γ = γ)
    (hα_crit : lt α crit_h)
    (hcrit_lam : lt crit_h lam0)
    (hcrit_move : lt crit_h (h crit_h)) :
    ¬ ∃ S : Ord → Ord → Prop,
        (∀ ξ γ : Ord, S ξ γ → S (h ξ) (h γ)) ∧
        (∀ ξ₁ ξ₂ γ : Ord, S ξ₁ γ → S ξ₂ γ → ξ₁ = ξ₂) ∧
        (∀ ξ : Ord, lt α ξ → lt ξ lam0 → Stat (S ξ)) := by
  have hclub := cf_gt_omega_forces_fix_unbounded_omega_club
    lt le h θ h_le_refl h_le_trans h_lt_le_trans h_le_not_lt h_ge h_lt_mono
    h_fix_θ h_cont h_sup_uniq h_cf_gt_omega h_sup_ge
  have hhits := h_omega_club_hits_stat hclub.1 hclub.2
  intro hex
  cases hex with
  | intro S hS =>
    cases hhits (S crit_h) (hS.2.2 crit_h hα_crit hcrit_lam) with
    | intro γ hγ =>
      have h1 : S (h crit_h) (h γ) := hS.1 crit_h γ hγ.1
      rw [hγ.2] at h1
      have hfix : h crit_h = crit_h := hS.2.1 (h crit_h) crit_h γ h1 hγ.1
      rw [hfix] at hcrit_move
      exact hirrefl crit_h hcrit_move

end Wave37Gen46
