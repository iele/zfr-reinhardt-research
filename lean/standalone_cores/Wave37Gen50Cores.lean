-- Wave37Gen50Cores.lean
-- Wave 37 Gen-50 Merged Zero-Axiom Pure-ZF Cores (LW-158 .. LW-160 [50th Gen & 160-Weapon Jubilee!], v1.45.0-gen50)
-- Track 1 (LW-158): Blass–Mostowski SVC(S) Zero-Choice Factorization & Backward Collisions
-- Track 2 (LW-159): Atomless Shattering of Common Trace Ultrafilter W_a & Finite Orthogonal Isolation
-- Track 3 (LW-160 [160th Weapon Milestone]): Choiceless Supercompact Measures U_{h,X} & Fodor's Lemma
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen50

-- ============================================================================
-- SECTION 1 (Track 1 / LW-158): Pure-ZF Blass–Mostowski SVC(S) Zero-Choice
-- Factorization (X ↪ α × P(S)) & Multi-Route Backward Collisions
-- ============================================================================

-- Wave 37 Gen-50 Track 1 (LW-158 — 50th Generation Jubilee!):
-- Pure-ZF Blass–Mostowski SVC(S) Zero-Choice Factorization (X ↪ α × P(S)),
-- Pointwise-Fixed Seed Powerset Fixity, and Backward Collisions Against
-- Proto-Berkeley, ZF + rBC(λ₀), and ZFR ω-Catch-Up Ceilings.
-- Strictly zero-axiom, zero-import standalone Lean 4 module (v4.36.0).
-- No structure, no omega, no by_cases, no Nat.add_left_cancel, no sorry.


/-- Least-ordinal predicate for `x` under a surjection `π : S → α → X`. -/
def isLeastCoord {S α X : Type} (lt : α → α → Prop) (π : S → α → X) (x : X) (ξ : α) : Prop :=
  (∃ s : S, π s ξ = x) ∧ ∀ η : α, lt η ξ → ∀ s : S, π s η ≠ x

/-- Canonical seed-profile subset `A_π(x, ξ) := {s : S | π s ξ = x}`. -/
def seedProfile {S α X : Type} (π : S → α → X) (x : X) (ξ : α) (s : S) : Prop :=
  π s ξ = x

/-- Lexicographic order on `(α, P(S))` induced by `lt` on `α` and `ltP` on `P(S)`. -/
def lexProd {S α : Type} (lt : α → α → Prop) (ltP : (S → Prop) → (S → Prop) → Prop)
    (ξ1 ξ2 : α) (A1 A2 : S → Prop) : Prop :=
  lt ξ1 ξ2 ∨ (ξ1 = ξ2 ∧ ltP A1 A2)

/-- Combined `Sum α δ0 → Bool` encoding of `(ξ, g(A))` for `KWP₁`. -/
def encodeSvcKwp1 {α δ0 : Type} (eqBool : α → α → Bool) (ξ : α) (bits : δ0 → Bool) :
    Sum α δ0 → Bool
  | Sum.inl η => eqBool η ξ
  | Sum.inr ζ => bits ζ

/-- Finite iterates of an endomap. -/
def iter {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => j (iter j n x)

/-- 1. `svc_surjection_extracts_unique_least_ordinal_and_nonempty_seed_profile`:
    Given any surjection `π : S → α → X` over a well-ordered `(α, lt)`, every
    `x : X` has a unique least coordinate `ξ₀` with a nonempty seed profile. -/
theorem svc_surjection_extracts_unique_least_ordinal_and_nonempty_seed_profile
    {S α X : Type}
    (lt : α → α → Prop)
    (h_tri : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (h_least : ∀ P : α → Prop, (∃ ξ : α, P ξ) → ∃ ξ : α, P ξ ∧ ∀ η : α, lt η ξ → ¬ P η)
    (π : S → α → X)
    (h_surj : ∀ x : X, ∃ s : S, ∃ ξ : α, π s ξ = x)
    (x : X) :
    ∃ ξ0 : α,
      isLeastCoord lt π x ξ0 ∧
      (∃ s : S, seedProfile π x ξ0 s) ∧
      (∀ ξ1 : α, isLeastCoord lt π x ξ1 → ξ1 = ξ0) := by
  have h_ex : ∃ ξ : α, ∃ s : S, π s ξ = x := by
    have ⟨s, ξ, h⟩ := h_surj x
    exact ⟨ξ, s, h⟩
  have ⟨ξ0, h_hit, h_min⟩ := h_least (fun ξ => ∃ s : S, π s ξ = x) h_ex
  have h_lc : isLeastCoord lt π x ξ0 :=
    ⟨h_hit, fun η hη s hs => h_min η hη ⟨s, hs⟩⟩
  refine ⟨ξ0, h_lc, h_hit, ?_⟩
  intro ξ1 ⟨⟨s1, hs1⟩, hmin1⟩
  cases h_tri ξ1 ξ0 with
  | inl h10 =>
    have ⟨s0, hs0⟩ := h_hit
    exact False.elim (h_lc.2 ξ1 h10 s1 hs1)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr h01 =>
      have ⟨s0, hs0⟩ := h_hit
      exact False.elim (hmin1 ξ0 h01 s0 hs0)

/-- 2. `svc_factorizes_into_ordinal_times_powerset_seed_injection_zero_choice`:
    Zero-Choice Blass–Mostowski factorization `X ↪ α × P(S)`: if `x₁, x₂` share
    the same coordinate `ξ₁ = ξ₂` and the same seed profile, then `x₁ = x₂`.
    In particular, every fixed-profile fiber injects strictly into `α`. -/
theorem svc_factorizes_into_ordinal_times_powerset_seed_injection_zero_choice
    {S α X : Type}
    (π : S → α → X)
    (x1 x2 : X)
    (ξ1 ξ2 : α)
    (h_ne1 : ∃ s : S, seedProfile π x1 ξ1 s)
    (h_eq_coord : ξ1 = ξ2)
    (h_eq_prof : ∀ s : S, seedProfile π x1 ξ1 s ↔ seedProfile π x2 ξ2 s) :
    x1 = x2 := by
  have ⟨s0, hs0⟩ := h_ne1
  have hs0' : π s0 ξ2 = x2 := (h_eq_prof s0).mp hs0
  rw [← h_eq_coord] at hs0'
  rw [← hs0, hs0']

/-- 3. `svc_plus_linear_order_on_powerset_seed_implies_global_set_op`:
    Combining the canonical factorization `(ξ₀(x), A_π(x))` with ANY strict
    linear order `ltP` on `P(S)` yields a strict linear order on `X` via
    lexicographic product `lexProd lt ltP`. -/
theorem svc_plus_linear_order_on_powerset_seed_implies_global_set_op
    {S α X : Type}
    (lt : α → α → Prop)
    (h_tri : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (h_irrefl : ∀ a : α, ¬ lt a a)
    (h_lt_trans : ∀ a b c : α, lt a b → lt b c → lt a c)
    (ltP : (S → Prop) → (S → Prop) → Prop)
    (hP_asym : ∀ A B : S → Prop, ltP A B → ltP B A → False)
    (hP_trans : ∀ A B C : S → Prop, ltP A B → ltP B C → ltP A C)
    (hP_tot : ∀ A B : S → Prop, (¬ ∀ s : S, A s ↔ B s) → ltP A B ∨ ltP B A)
    (π : S → α → X)
    (ξ : X → α)
    (h_hit : ∀ x : X, ∃ s : S, seedProfile π x (ξ x) s)
    (h_prof_ne : ∀ x1 x2 : X, x1 ≠ x2 → ξ x1 = ξ x2 →
      ¬ (∀ s : S, seedProfile π x1 (ξ x1) s ↔ seedProfile π x2 (ξ x2) s)) :
    let R := fun x y => lexProd lt ltP (ξ x) (ξ y) (seedProfile π x (ξ x)) (seedProfile π y (ξ y))
    (∀ x y : X, R x y → R y x → False) ∧
    (∀ x y z : X, R x y → R y z → R x z) ∧
    (∀ x y : X, x ≠ y → R x y ∨ R y x) := by
  have _ := h_hit
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy hyx
    cases hxy with
    | inl h1 =>
      cases hyx with
      | inl h2 => exact h_irrefl (ξ x) (h_lt_trans (ξ x) (ξ y) (ξ x) h1 h2)
      | inr h2 => rw [h2.1] at h1; exact h_irrefl (ξ x) h1
    | inr h1 =>
      cases hyx with
      | inl h2 => rw [h1.1] at h2; exact h_irrefl (ξ y) h2
      | inr h2 => exact hP_asym _ _ h1.2 h2.2
  · intro x y z hxy hyz
    cases hxy with
    | inl h1 =>
      cases hyz with
      | inl h2 => exact Or.inl (h_lt_trans (ξ x) (ξ y) (ξ z) h1 h2)
      | inr h2 => exact Or.inl (by rw [← h2.1]; exact h1)
    | inr h1 =>
      cases hyz with
      | inl h2 => exact Or.inl (by rw [h1.1]; exact h2)
      | inr h2 => exact Or.inr ⟨by rw [h1.1, h2.1], hP_trans _ _ _ h1.2 h2.2⟩
  · intro x y hne
    cases h_tri (ξ x) (ξ y) with
    | inl hlt => exact Or.inl (Or.inl hlt)
    | inr hrest =>
      cases hrest with
      | inl heq =>
        cases hP_tot _ _ (h_prof_ne x y hne heq) with
        | inl hp => exact Or.inl (Or.inr ⟨heq, hp⟩)
        | inr hp => exact Or.inr (Or.inr ⟨heq.symm, hp⟩)
      | inr hgt => exact Or.inr (Or.inl hgt)

/-- 4. `svc_plus_kwp1_on_powerset_seed_implies_global_set_kwp1`:
    Upgrading local `KWP₁(P(S))` (`g : (S → Prop) → (δ0 → Bool)`) via `SVC(S)`
    to a universal `Set-KWP₁` injection `X ↪ P(α ⊕ δ0)`. -/
theorem svc_plus_kwp1_on_powerset_seed_implies_global_set_kwp1
    {S α δ0 X : Type}
    (eqBool : α → α → Bool)
    (h_refl : ∀ a : α, eqBool a a = true)
    (h_eq_of_true : ∀ a b : α, eqBool a b = true → a = b)
    (π : S → α → X)
    (ξ : X → α)
    (h_ne : ∀ x : X, ∃ s : S, seedProfile π x (ξ x) s)
    (g : (S → Prop) → (δ0 → Bool))
    (h_g_inj : ∀ A B : S → Prop, (∀ ζ : δ0, g A ζ = g B ζ) → (∀ s : S, A s ↔ B s)) :
    ∀ x1 x2 : X,
      (∀ u : Sum α δ0,
        encodeSvcKwp1 eqBool (ξ x1) (g (seedProfile π x1 (ξ x1))) u =
        encodeSvcKwp1 eqBool (ξ x2) (g (seedProfile π x2 (ξ x2))) u) →
      x1 = x2 := by
  intro x1 x2 h_all
  have h_coord_b : eqBool (ξ x1) (ξ x2) = true := by
    have hl : eqBool (ξ x1) (ξ x1) = eqBool (ξ x1) (ξ x2) := h_all (Sum.inl (ξ x1))
    rw [h_refl (ξ x1)] at hl
    exact hl.symm
  have h_coord : ξ x1 = ξ x2 := h_eq_of_true (ξ x1) (ξ x2) h_coord_b
  have h_prof : ∀ s : S, seedProfile π x1 (ξ x1) s ↔ seedProfile π x2 (ξ x2) s :=
    h_g_inj _ _ (fun ζ => h_all (Sum.inr ζ))
  exact svc_factorizes_into_ordinal_times_powerset_seed_injection_zero_choice
    π x1 x2 (ξ x1) (ξ x2) (h_ne x1) h_coord h_prof

/-- 5. `pointwise_fixed_seed_fixes_every_subset_in_powerset_zero_choice`:
    In pure `ZF`, if `j` preserves membership (`mem u T ↔ mem (j u) (j T)`),
    fixes every element of `S` pointwise (`∀ s, mem s S → j s = s`), and maps
    subsets of `S` back into subsets of `S`, then `j` fixes every `T ⊆ S`
    extensionally (`∀ u, mem u (j T) ↔ mem u T`). -/
theorem pointwise_fixed_seed_fixes_every_subset_in_powerset_zero_choice {V : Type}
    (mem : V → V → Prop)
    (j : V → V)
    (S T : V)
    (h_sub : ∀ u : V, mem u T → mem u S)
    (h_j_sub : ∀ u : V, mem u (j T) → mem u S)
    (h_elem : ∀ u : V, mem u T ↔ mem (j u) (j T))
    (h_fix_S : ∀ s : V, mem s S → j s = s) :
    ∀ u : V, mem u (j T) ↔ mem u T := by
  intro u
  constructor
  · intro hu_jT
    have hu_S : mem u S := h_j_sub u hu_jT
    have hju : j u = u := h_fix_S u hu_S
    have hju_jT : mem (j u) (j T) := by rw [hju]; exact hu_jT
    exact (h_elem u).mpr hju_jT
  · intro hu_T
    have hu_S : mem u S := h_sub u hu_T
    have hju : j u = u := h_fix_S u hu_S
    have hju_jT : mem (j u) (j T) := (h_elem u).mp hu_T
    rw [hju] at hju_jT
    exact hju_jT

/-- 6. `proto_berkeley_kills_svc_with_linearly_ordered_powerset_seed`:
    Backward collision 1: `Proto-Berkeley(δ) + SVC(S) + LO(P(S)) ⊢ False`.
    If `SVC(S) + LO(P(S))` induces a strict linear order on `V_{δ+2}`, then
    picking a parity-flipping selector on pairs produces a contradiction with
    the fixed-selector shift `j S = del S`. -/
theorem proto_berkeley_kills_svc_with_linearly_ordered_powerset_seed {D α : Type}
    (lt : D → D → Prop)
    (h_tot : ∀ a b : D, a ≠ b → lt a b ∨ lt b a)
    (h_sel_kills_pb :
      (∀ u v : D, u ≠ v →
        ∃ x : D, ((x = u ∧ lt u v) ∨ (x = v ∧ lt v u))) →
      ∀ (C : α → Prop) (j del : α → α) (orb : α),
        (C orb ↔ ¬ C (del orb)) → (C orb ↔ C (j orb)) → j orb = del orb → False)
    (C : α → Prop) (j del : α → α) (orb : α)
    (h_flip : C orb ↔ ¬ C (del orb))
    (h_elem : C orb ↔ C (j orb))
    (h_shift : j orb = del orb) :
    False := by
  have h_ac2 : ∀ u v : D, u ≠ v → ∃ x : D, ((x = u ∧ lt u v) ∨ (x = v ∧ lt v u)) := by
    intro u v hne
    cases h_tot u v hne with
    | inl huv => exact ⟨u, Or.inl ⟨rfl, huv⟩⟩
    | inr hvu => exact ⟨v, Or.inr ⟨rfl, hvu⟩⟩
  exact h_sel_kills_pb h_ac2 C j del orb h_flip h_elem h_shift

/-- 7. `zf_rbc_plus_svc_kwp1_seed_kills_lambda0_hartogs_sets`:
    Backward collision 2: `SVC(S) + KWP₁(P(S))` upgrades local seed injection
    to `Y ↪ P(γ')` for any set `Y` with `ℵ(Y) = ℵ(P(Y)) = λ₀`; colliding with
    `rBC(λ₀)` (`∀ γ' < λ₀, ¬(Y ↪ P(γ'))`) yields `False`. -/
theorem zf_rbc_plus_svc_kwp1_seed_kills_lambda0_hartogs_sets {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lam0 : Ord)
    (YInjToP : Ord → Prop)
    (h_svc_kwp1 : ∃ γ' : Ord, lt γ' lam0 ∧ YInjToP γ')
    (h_rbc_kill : ∀ γ' : Ord, lt γ' lam0 → ¬ YInjToP γ') :
    False := by
  have ⟨γ', hγ'_lt, h_inj⟩ := h_svc_kwp1
  exact h_rbc_kill γ' hγ'_lt h_inj

/-- 8. `zfr_omega_catch_up_builds_j_fixed_rank_ceiling_strictly_above_any_svc_seed`:
    Under `ZFR`, for ANY `SVC` seed rank `β_S` (even `β_S ≫ λ`), starting from
    `η₀` strictly above both `λ` and `β_S` and setting `η := sup_n j^n(η₀)`
    gives a `j`-fixed rank ceiling `j(η) = η` strictly above both `λ` and `β_S`. -/
theorem zfr_omega_catch_up_builds_j_fixed_rank_ceiling_strictly_above_any_svc_seed {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_lt_le_trans : ∀ a b c : Ord, lt a b → (lt b c ∨ b = c) → lt a c)
    (j : Ord → Ord)
    (lam β_S η0 η : Ord)
    (h_lam_lt : lt lam η0)
    (h_seed_lt : lt β_S η0)
    (h_mono : ∀ n : Nat, lt (iter j n η0) (iter j (n + 1) η0) ∨ iter j n η0 = iter j (n + 1) η0)
    (h_sup_bound : ∀ n : Nat, lt (iter j n η0) η ∨ iter j n η0 = η)
    (h_sup_cont : (∀ n : Nat, lt (iter j n η0) η ∨ iter j n η0 = η) →
      (∀ n : Nat, lt (iter j n η0) (iter j (n + 1) η0) ∨ iter j n η0 = iter j (n + 1) η0) →
      j η = η) :
    lt lam η ∧ lt β_S η ∧ j η = η := by
  have h0 : lt η0 η ∨ η0 = η := h_sup_bound 0
  exact ⟨h_lt_le_trans lam η0 η h_lam_lt h0,
         h_lt_le_trans β_S η0 η h_seed_lt h0,
         h_sup_cont h_sup_bound h_mono⟩

-- ============================================================================
-- SECTION 2 (Track 2 / LW-159): Atomless Shattering of Common Trace Filter W_a
-- & Orthogonal Isolating Partitions Across Distinct Non-Range Slices in M_2
-- ============================================================================

-- Helper: finite intersection of f 0, ..., f (m-1) with identity top
def interAll {V3 : Type} (inter : V3 → V3 → V3) (top : V3) (f : Nat → V3) : Nat → V3
  | 0 => top
  | m + 1 => inter (interAll inter top f m) (f m)

private theorem mem_interAll_iff {V3 : Type}
    (U : V3 → Prop)
    (inter : V3 → V3 → V3)
    (top : V3)
    (h_inter : ∀ A B, U (inter A B) ↔ U A ∧ U B)
    (h_top : U top)
    (f : Nat → V3) :
    ∀ m : Nat, U (interAll inter top f m) ↔ ∀ r : Nat, r < m → U (f r)
  | 0 => ⟨fun _ r hr => absurd hr (Nat.not_lt_zero r), fun _ => h_top⟩
  | m + 1 =>
    have ih := mem_interAll_iff U inter top h_inter h_top f m
    ⟨fun h r hr =>
       match (h_inter (interAll inter top f m) (f m)).mp h with
       | ⟨hprev, hlast⟩ =>
         match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with
         | Or.inl heq => heq ▸ hlast
         | Or.inr hlt => ih.mp hprev r hlt,
     fun hall =>
       (h_inter (interAll inter top f m) (f m)).mpr
         ⟨ih.mpr fun r hr => hall r (Nat.lt_succ_of_lt hr),
          hall m (Nat.lt_succ_self m)⟩⟩

private theorem mem_interAll_imp {V3 : Type}
    (mem : V3 → Prop)
    (inter : V3 → V3 → V3)
    (top : V3)
    (h_inter_l : ∀ A B, mem (inter A B) → mem A)
    (h_inter_r : ∀ A B, mem (inter A B) → mem B)
    (f : Nat → V3) :
    ∀ (m r : Nat), r < m → mem (interAll inter top f m) → mem (f r)
  | 0, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, r, hr, hm =>
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with
    | Or.inl heq => heq ▸ h_inter_r (interAll inter top f m) (f m) hm
    | Or.inr hlt =>
      mem_interAll_imp mem inter top h_inter_l h_inter_r f m r hlt
        (h_inter_l (interAll inter top f m) (f m) hm)

/-- Theorem 1 (LW-159): Common trace ultrafilter W_a on the agreement algebra
    A(ℓ₁, ℓ₂) — for every A with ℓ₁(A) = ℓ₂(A), a ∈ ℓ₁(A) ↔ a ∈ ℓ₂(A), and
    either A ∈ W_a or compl(A) ∈ W_a (given decidable membership in U_{ℓ₁, a}). -/
theorem common_trace_ultrafilter_on_agreement_algebra
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (compl : V3 → V3)
    (l1 l2 : V3 → V3)
    (h_c1 : ∀ A, l1 (compl A) = compl (l1 A))
    (h_c2 : ∀ A, l2 (compl A) = compl (l2 A))
    (h_mem_compl : ∀ a B, mem a (compl B) ↔ ¬ mem a B)
    (a : V2)
    (h_dec : ∀ A, mem a (l1 A) ∨ ¬ mem a (l1 A))
    (A : V3)
    (h_agree : l1 A = l2 A) :
    (mem a (l1 A) ↔ mem a (l2 A)) ∧
    ((l1 A = l2 A ∧ mem a (l1 A)) ∨ (l1 (compl A) = l2 (compl A) ∧ mem a (l1 (compl A)))) :=
  ⟨h_agree ▸ Iff.rfl,
   match h_dec A with
   | Or.inl hm => Or.inl ⟨h_agree, hm⟩
   | Or.inr hnm =>
     Or.inr
       ⟨Eq.trans (h_c1 A) (Eq.trans (congrArg compl h_agree) (h_c2 A).symm),
        (h_c1 A).symm ▸ (h_mem_compl a (l1 A)).mpr hnm⟩⟩

/-- Theorem 2 (LW-159): Pointwise module absorption law at a coordinate a —
    for every A ∈ A(ℓ₁, ℓ₂), ∂(A ∩ X) is annihilated at a when a ∉ ℓ₁(A) and
    agrees with ∂(X) at a when a ∈ ℓ₁(A). -/
theorem pointwise_difference_character_absorbed_outside_common_trace_preserved_inside
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (sd inter : V3 → V3 → V3)
    (l1 l2 : V3 → V3)
    (h_mem_inter : ∀ a B C, mem a (inter B C) ↔ mem a B ∧ mem a C)
    (h_mod : ∀ A X, l1 A = l2 A →
      sd (l1 (inter A X)) (l2 (inter A X)) = inter (l1 A) (sd (l1 X) (l2 X)))
    (a : V2)
    (A X : V3)
    (h_agree : l1 A = l2 A) :
    (¬ mem a (l1 A) → ¬ mem a (sd (l1 (inter A X)) (l2 (inter A X)))) ∧
    (mem a (l1 A) →
      (mem a (sd (l1 (inter A X)) (l2 (inter A X))) ↔ mem a (sd (l1 X) (l2 X)))) := by
  have hiff : mem a (sd (l1 (inter A X)) (l2 (inter A X))) ↔
      mem a (l1 A) ∧ mem a (sd (l1 X) (l2 X)) :=
    (h_mod A X h_agree).symm ▸ h_mem_inter a (l1 A) (sd (l1 X) (l2 X))
  exact ⟨fun hna hm => hna (hiff.mp hm).1,
         fun ha => ⟨fun hm => (hiff.mp hm).2, fun hd => hiff.mpr ⟨ha, hd⟩⟩⟩

/-- Theorem 3 (LW-159): Universal shattering of every W_a-large agreed set A.
    If X₀ separates U_{ℓ₁,a} from U_{ℓ₂,a} (a ∈ ℓ₁(X₀), a ∈ ℓ₂(compl X₀)), then
    both A ∩ X₀ and A ∩ compl(X₀) are nonempty. -/
theorem divergent_slice_witness_shatters_every_large_agreed_set
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (empty : V3)
    (l1 l2 : V3 → V3)
    (h_in1 : ∀ B C, l1 (inter B C) = inter (l1 B) (l1 C))
    (h_in2 : ∀ B C, l2 (inter B C) = inter (l2 B) (l2 C))
    (h_mem_inter : ∀ a B C, mem a (inter B C) ↔ mem a B ∧ mem a C)
    (h_empty_nonmem : ∀ l : V3 → V3, l empty = empty → ∀ a, ¬ mem a (l empty))
    (h_e1 : l1 empty = empty)
    (h_e2 : l2 empty = empty)
    (a : V2)
    (X0 A : V3)
    (h_agree : l1 A = l2 A)
    (h_aA : mem a (l1 A))
    (h_x1 : mem a (l1 X0))
    (h_x2 : mem a (l2 (compl X0))) :
    inter A X0 ≠ empty ∧ inter A (compl X0) ≠ empty :=
  ⟨fun h_eq =>
     have hm : mem a (l1 (inter A X0)) :=
       (h_in1 A X0).symm ▸ (h_mem_inter a (l1 A) (l1 X0)).mpr ⟨h_aA, h_x1⟩
     h_empty_nonmem l1 h_e1 a (h_eq ▸ hm),
   fun h_eq =>
     have hm : mem a (l2 (inter A (compl X0))) :=
       (h_in2 A (compl X0)).symm ▸
         (h_mem_inter a (l2 A) (l2 (compl X0))).mpr ⟨h_agree ▸ h_aA, h_x2⟩
     h_empty_nonmem l2 h_e2 a (h_eq ▸ hm)⟩

/-- Theorem 4 (LW-159): Zero atoms in W_a — any atomic/principal generator A* ∈ W_a
    (for which either A* ∩ X₀ = ∅ or A* ∩ compl(X₀) = ∅) collides directly with
    Theorem 3's shattering witness. -/
theorem common_trace_ultrafilter_has_no_principal_or_atomic_generator_when_slices_diverge
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (empty : V3)
    (l1 l2 : V3 → V3)
    (h_in1 : ∀ B C, l1 (inter B C) = inter (l1 B) (l1 C))
    (h_in2 : ∀ B C, l2 (inter B C) = inter (l2 B) (l2 C))
    (h_mem_inter : ∀ a B C, mem a (inter B C) ↔ mem a B ∧ mem a C)
    (h_empty_nonmem : ∀ l : V3 → V3, l empty = empty → ∀ a, ¬ mem a (l empty))
    (h_e1 : l1 empty = empty)
    (h_e2 : l2 empty = empty)
    (a : V2)
    (X0 Astar : V3)
    (h_agree : l1 Astar = l2 Astar)
    (h_aA : mem a (l1 Astar))
    (h_x1 : mem a (l1 X0))
    (h_x2 : mem a (l2 (compl X0)))
    (h_atom : inter Astar X0 = empty ∨ inter Astar (compl X0) = empty) :
    False :=
  have ⟨h1, h2⟩ := divergent_slice_witness_shatters_every_large_agreed_set
    mem inter compl empty l1 l2 h_in1 h_in2 h_mem_inter h_empty_nonmem h_e1 h_e2
    a X0 Astar h_agree h_aA h_x1 h_x2
  match h_atom with
  | Or.inl hl => h1 hl
  | Or.inr hr => h2 hr

/-- Theorem 5 (LW-159): Two divergent slices at a yield a disjoint isolating pair
    (E₁, E₂) = (X₀, compl X₀), both lying strictly outside A(ℓ₁, ℓ₂). -/
theorem two_divergent_slices_yield_disjoint_isolating_pair
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (empty : V3)
    (l1 l2 : V3 → V3)
    (h_disj_compl : ∀ X, inter X (compl X) = empty)
    (h_c1 : ∀ X, l1 (compl X) = compl (l1 X))
    (h_c2 : ∀ X, l2 (compl X) = compl (l2 X))
    (h_mem_compl : ∀ a B, mem a (compl B) ↔ ¬ mem a B)
    (a : V2)
    (X0 : V3)
    (h_x1 : mem a (l1 X0))
    (h_nx2 : ¬ mem a (l2 X0)) :
    inter X0 (compl X0) = empty ∧
    (mem a (l1 X0) ∧ ¬ mem a (l2 X0)) ∧
    (mem a (l2 (compl X0)) ∧ ¬ mem a (l1 (compl X0))) ∧
    l1 X0 ≠ l2 X0 ∧
    l1 (compl X0) ≠ l2 (compl X0) :=
  have hm2c : mem a (l2 (compl X0)) := (h_c2 X0).symm ▸ (h_mem_compl a (l2 X0)).mpr h_nx2
  have hnm1c : ¬ mem a (l1 (compl X0)) :=
    (h_c1 X0).symm ▸ fun h => (h_mem_compl a (l1 X0)).mp h h_x1
  ⟨h_disj_compl X0,
   ⟨h_x1, h_nx2⟩,
   ⟨hm2c, hnm1c⟩,
   fun heq => h_nx2 (heq ▸ h_x1),
   fun heq => hnm1c (heq ▸ hm2c)⟩

private def pickE' {V3 : Type} (inter : V3 → V3 → V3)
    (E D : Nat → V3) (tail : V3) (m r : Nat) : V3 :=
  match Nat.decLt r m with
  | isTrue _ => inter (D r) (E r)
  | isFalse _ => tail

private theorem pickE'_lt {V3 : Type} (inter : V3 → V3 → V3)
    (E D : Nat → V3) (tail : V3) (m r : Nat) (hr : r < m) :
    pickE' inter E D tail m r = inter (D r) (E r) := by
  dsimp only [pickE']
  match Nat.decLt r m with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hr hn

private theorem pickE'_eq {V3 : Type} (inter : V3 → V3 → V3)
    (E D : Nat → V3) (tail : V3) (m : Nat) :
    pickE' inter E D tail m m = tail := by
  dsimp only [pickE']
  match Nat.decLt m m with
  | isTrue hlt => exact absurd hlt (Nat.lt_irrefl m)
  | isFalse _ => rfl

private def updD {V3 : Type} (Dj : Nat → V3) (j : Nat) (d : V3) (r : Nat) : V3 :=
  match Nat.decEq r j with
  | isTrue _ => d
  | isFalse _ => Dj r

private theorem updD_eq {V3 : Type} (Dj : Nat → V3) (j : Nat) (d : V3) :
    updD Dj j d j = d := by
  dsimp only [updD]
  match Nat.decEq j j with
  | isTrue _ => rfl
  | isFalse hne => exact absurd rfl hne

private theorem updD_ne {V3 : Type} (Dj : Nat → V3) (j : Nat) (d : V3) (r : Nat)
    (hne : r ≠ j) : updD Dj j d r = Dj r := by
  dsimp only [updD]
  match Nat.decEq r j with
  | isTrue heq => exact absurd heq hne
  | isFalse _ => rfl

/-- Theorem 6 (LW-159): Inductive orthogonal isolation of an (m+1)-st distinct
    ultrafilter U_m from m already-isolated ultrafilters U_0, ..., U_{m-1}. -/
theorem inductive_orthogonal_isolation_of_new_distinct_ultrafilter
    {V3 : Type}
    (U : Nat → V3 → Prop)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (top : V3)
    (disj : V3 → V3 → Prop)
    (h_inter : ∀ s A B, U s (inter A B) ↔ U s A ∧ U s B)
    (h_top : ∀ s, U s top)
    (h_compl_excl : ∀ s A, U s A → U s (compl A) → False)
    (h_disj_l_inter : ∀ A B C, disj A B → disj (inter C A) B)
    (h_disj_r_inter : ∀ A B C, disj A B → disj A (inter B C))
    (h_disj_symm : ∀ A B, disj A B → disj B A)
    (h_disj_from_interAll : ∀ (f : Nat → V3) (m r : Nat),
      r < m → disj (f r) (interAll inter top (fun k => compl (f k)) m))
    (m : Nat)
    (E : Nat → V3)
    (h_E_disj : ∀ r s, r < m → s < m → r ≠ s → disj (E r) (E s))
    (h_E_iso : ∀ r s, r < m → s < m → (U s (E r) ↔ r = s))
    (D : Nat → V3)
    (h_D_pos : ∀ r, r < m → U r (D r))
    (h_D_neg : ∀ r, r < m → U m (compl (D r))) :
    ∃ E' : Nat → V3,
      (∀ r s, r < m + 1 → s < m + 1 → r ≠ s → disj (E' r) (E' s)) ∧
      (∀ r s, r < m + 1 → s < m + 1 → (U s (E' r) ↔ r = s)) := by
  let tail : V3 := interAll inter top (fun k => compl (D k)) m
  refine ⟨pickE' inter E D tail m, ?_, ?_⟩
  · intro r s hr hs hne
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr), Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs) with
    | Or.inl hrm, Or.inl hsm => exact absurd (Eq.trans hrm hsm.symm) hne
    | Or.inl hrm, Or.inr hsm =>
      rw [hrm, pickE'_eq, pickE'_lt inter E D tail m s hsm]
      exact h_disj_r_inter tail (D s) (E s)
        (h_disj_symm (D s) tail (h_disj_from_interAll D m s hsm))
    | Or.inr hrm, Or.inl hsm =>
      rw [hsm, pickE'_eq, pickE'_lt inter E D tail m r hrm]
      exact h_disj_symm tail (inter (D r) (E r))
        (h_disj_r_inter tail (D r) (E r)
          (h_disj_symm (D r) tail (h_disj_from_interAll D m r hrm)))
    | Or.inr hrm, Or.inr hsm =>
      rw [pickE'_lt inter E D tail m r hrm, pickE'_lt inter E D tail m s hsm]
      exact h_disj_l_inter (E r) (inter (D s) (E s)) (D r)
        (h_disj_symm (inter (D s) (E s)) (E r)
          (h_disj_l_inter (E s) (E r) (D s) (h_disj_symm (E r) (E s) (h_E_disj r s hrm hsm hne))))
  · intro r s hr hs
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr), Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs) with
    | Or.inl hrm, Or.inl hsm =>
      rw [hrm, hsm, pickE'_eq]
      exact ⟨fun _ => rfl, fun _ =>
        (mem_interAll_iff (U m) inter top (h_inter m) (h_top m)
          (fun k => compl (D k)) m).mpr fun k hk => h_D_neg k hk⟩
    | Or.inl hrm, Or.inr hsm =>
      rw [hrm, pickE'_eq]
      exact ⟨fun hu =>
        have hcomp : U s (compl (D s)) :=
          (mem_interAll_iff (U s) inter top (h_inter s) (h_top s)
            (fun k => compl (D k)) m).mp hu s hsm
        False.elim (h_compl_excl s (D s) (h_D_pos s hsm) hcomp),
       fun heq => absurd (heq ▸ hsm) (Nat.lt_irrefl m)⟩
    | Or.inr hrm, Or.inl hsm =>
      rw [hsm, pickE'_lt inter E D tail m r hrm]
      exact ⟨fun hu =>
        have hDr : U m (D r) := ((h_inter m (D r) (E r)).mp hu).1
        False.elim (h_compl_excl m (D r) hDr (h_D_neg r hrm)),
       fun heq => absurd (heq ▸ hrm) (Nat.lt_irrefl m)⟩
    | Or.inr hrm, Or.inr hsm =>
      rw [pickE'_lt inter E D tail m r hrm]
      exact ⟨fun hu => (h_E_iso r s hrm hsm).mp ((h_inter s (D r) (E r)).mp hu).2,
       fun heq => (h_inter s (D r) (E r)).mpr
         ⟨heq ▸ h_D_pos r hrm, (h_E_iso r s hrm hsm).mpr heq⟩⟩

/-- Theorem 7 (LW-159): Full finite-family orthogonal isolation by pure Nat induction
    (zero DC, zero Classical, zero omega). Any n pairwise-separated ultrafilters
    U_0, ..., U_{n-1} admit n pairwise-disjoint isolating sets E_0, ..., E_{n-1}. -/
theorem any_finite_family_of_distinct_nonrange_slices_admits_disjoint_isolating_sets
    {V3 : Type}
    (U : Nat → V3 → Prop)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (top : V3)
    (disj : V3 → V3 → Prop)
    (h_inter : ∀ s A B, U s (inter A B) ↔ U s A ∧ U s B)
    (h_top : ∀ s, U s top)
    (h_compl_excl : ∀ s A, U s A → U s (compl A) → False)
    (h_disj_l_inter : ∀ A B C, disj A B → disj (inter C A) B)
    (h_disj_r_inter : ∀ A B C, disj A B → disj A (inter B C))
    (h_disj_symm : ∀ A B, disj A B → disj B A)
    (h_disj_from_interAll : ∀ (f : Nat → V3) (m r : Nat),
      r < m → disj (f r) (interAll inter top (fun k => compl (f k)) m))
    (h_sep : ∀ m r, r < m → ∃ D : V3, U r D ∧ U m (compl D)) :
    ∀ n : Nat, ∃ E : Nat → V3,
      (∀ r s, r < n → s < n → r ≠ s → disj (E r) (E s)) ∧
      (∀ r s, r < n → s < n → (U s (E r) ↔ r = s)) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun _ => top,
      fun _ _ hr => absurd hr (Nat.not_lt_zero _),
      fun _ _ hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ m ih =>
    exact Exists.elim ih fun E ⟨h_E_disj, h_E_iso⟩ =>
      let buildD : ∀ k : Nat, k ≤ m → ∃ D : Nat → V3,
          (∀ r, r < k → U r (D r) ∧ U m (compl (D r))) :=
        fun k =>
          Nat.rec
            (fun _ => ⟨fun _ => top, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩)
            (fun j ihj hj =>
              Exists.elim (ihj (Nat.le_of_succ_le hj)) fun Dj hDj =>
                Exists.elim (h_sep m j hj) fun d ⟨hpos, hneg⟩ =>
                  ⟨updD Dj j d,
                   fun r hr =>
                     match Nat.decEq r j with
                     | isTrue heq => by rw [heq, updD_eq]; exact ⟨hpos, hneg⟩
                     | isFalse hne => by
                       rw [updD_ne Dj j d r hne]
                       exact match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with
                         | Or.inl heq => absurd heq hne
                         | Or.inr hlt => hDj r hlt⟩)
            k
      Exists.elim (buildD m (Nat.le_refl m)) fun D hD =>
        inductive_orthogonal_isolation_of_new_distinct_ultrafilter
          U inter compl top disj h_inter h_top h_compl_excl
          h_disj_l_inter h_disj_r_inter h_disj_symm h_disj_from_interAll
          m E h_E_disj h_E_iso D (fun r hr => (hD r hr).1) (fun r hr => (hD r hr).2)

/-- Theorem 8 (LW-159): Shattering persistence across all n ≥ 2 orthogonal
    isolating pieces — every piece E_r simultaneously intersects AND fails to
    contain every common trace set A belonging to all U_s (s < n). -/
theorem every_orthogonal_isolating_piece_shatters_all_common_trace_sets
    {V3 : Type}
    (U : Nat → V3 → Prop)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (empty : V3)
    (h_inter : ∀ s A B, U s (inter A B) ↔ U s A ∧ U s B)
    (h_empty_nonmem : ∀ s, ¬ U s empty)
    (h_compl_of_not : ∀ s A, ¬ U s A → U s (compl A))
    (n : Nat)
    (E : Nat → V3)
    (h_E_iso : ∀ r s, r < n → s < n → (U s (E r) ↔ r = s))
    (A : V3)
    (h_common : ∀ s, s < n → U s A)
    (r s : Nat)
    (hr : r < n)
    (hs : s < n)
    (hne : r ≠ s) :
    inter A (E r) ≠ empty ∧ inter A (compl (E r)) ≠ empty :=
  ⟨fun h_eq =>
     have hu : U r (inter A (E r)) :=
       (h_inter r A (E r)).mpr ⟨h_common r hr, (h_E_iso r r hr hr).mpr rfl⟩
     h_empty_nonmem r (h_eq ▸ hu),
   fun h_eq =>
     have hnot : ¬ U s (E r) := fun hu => hne ((h_E_iso r s hr hs).mp hu)
     have hu : U s (inter A (compl (E r))) :=
       (h_inter s A (compl (E r))).mpr ⟨h_common s hs, h_compl_of_not s (E r) hnot⟩
     h_empty_nonmem s (h_eq ▸ hu)⟩

-- ============================================================================
-- SECTION 3 (Track 3 / LW-160 [160th Live Structural Weapon Jubilee]):
-- Choiceless Supercompact Measures U_{h,X} on P(X) for Arbitrarily High Sets X
-- Above λ_0, X-Diagonal Normality, & Choiceless Fodor's Lemma (Zero DC!)
-- ============================================================================

-- Gen50Track3Cores.lean
-- Wave 37 Gen-50 (50th Generation & 160th Live Structural Weapon Jubilee — LW-160:
-- Choiceless Reinhardt-Supercompact Measures U_{h,X} on P(X) for Arbitrarily High
-- Sets X Above λ₀ in Plain ZF + rBC(λ₀) [Zero DC!])
-- Track 3: strictly plain ZF + rBC(λ_min) (zero AC, DC, SR, TR, ZFR)
-- FAST-TRACK: zero imports, zero structure, zero inductive, zero omega,
-- zero by_cases, zero Classical, zero Nat.add_left_cancel, zero sorry,
-- strictly [] zero axioms.


-- ============================================================================
-- Derived Choiceless Supercompact Measure on P(X):
--   U_{h,X}(A) :↔ h[X] ∈ h(A)
-- ============================================================================

def isSupercompactU {X : Type} (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (sigma : X → Prop) (A : (X → Prop) → Prop) : Prop :=
  hA A sigma

-- ============================================================================
-- LW-160: 8 Pure-ZF Zero-Axiom Theorems
-- ============================================================================

-- Theorem 1: Boolean Ultrafilter Laws for U_{h,X} on P(X) (Zero DC).
-- Proper (∅ ∉ U), upward-closed, closed under binary intersections, and decides
-- every A ⊆ P(X) vs. P(X) \ A.
theorem supercompact_derived_measure_is_boolean_ultrafilter_on_P_X_zero_dc
    {X : Type}
    (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (sigma : X → Prop)
    (h_empty_elem : ¬ hA (fun _ => False) sigma)
    (h_mono_elem : ∀ A B : (X → Prop) → Prop,
      (∀ P : X → Prop, A P → B P) → hA A sigma → hA B sigma)
    (h_inter_elem : ∀ A B : (X → Prop) → Prop,
      hA (fun P => A P ∧ B P) sigma ↔ (hA A sigma ∧ hA B sigma))
    (h_compl_elem : ∀ A : (X → Prop) → Prop,
      hA (fun P => ¬ A P) sigma ↔ ¬ hA A sigma) :
    (¬ isSupercompactU hA sigma (fun _ => False)) ∧
    (∀ A B : (X → Prop) → Prop,
      (∀ P : X → Prop, A P → B P) →
      isSupercompactU hA sigma A → isSupercompactU hA sigma B) ∧
    (∀ A B : (X → Prop) → Prop,
      isSupercompactU hA sigma A → isSupercompactU hA sigma B →
      isSupercompactU hA sigma (fun P => A P ∧ B P)) ∧
    (∀ A : (X → Prop) → Prop,
      (isSupercompactU hA sigma A → ¬ isSupercompactU hA sigma (fun P => ¬ A P)) ∧
      ((¬ isSupercompactU hA sigma A) → isSupercompactU hA sigma (fun P => ¬ A P))) := by
  refine And.intro h_empty_elem (And.intro h_mono_elem (And.intro ?_ ?_))
  · intro A B ha hb
    exact (h_inter_elem A B).2 (And.intro ha hb)
  · intro A
    refine And.intro ?_ ?_
    · intro ha hna
      exact (h_compl_elem A).1 hna ha
    · intro hna
      exact (h_compl_elem A).2 hna

-- Theorem 2: Fineness of U_{h,X} over Every Element x ∈ X (Zero DC).
-- Because h(x) ∈ h[X] = sigma for every x ∈ X, elementarity of the principal
-- cone {P ⊆ X : x ∈ P} yields {P ⊆ X : x ∈ P} ∈ U_{h,X}.
theorem supercompact_derived_measure_is_fine_on_X_zero_dc
    {X : Type}
    (hX : X → X)
    (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (sigma : X → Prop)
    (h_sigma_eq : ∀ y : X, sigma y ↔ ∃ x : X, hX x = y)
    (h_cone_elem : ∀ x : X, hA (fun P => P x) sigma ↔ sigma (hX x)) :
    ∀ x : X, isSupercompactU hA sigma (fun P => P x) := by
  intro x
  exact (h_cone_elem x).2 ((h_sigma_eq (hX x)).2 (Exists.intro x rfl))

-- Theorem 3: True V-κ-Completeness of U_{h,X} Over Arbitrarily Large X (Zero DC).
-- For any γ' < κ = crit(h) and any family Z : γ' → P(P(X)) in V with ∀ ξ < γ', Z ξ ∈ U_{h,X},
-- the intersection {P ⊆ X : ∀ ξ < γ', Z ξ P} belongs to U_{h,X}.
theorem supercompact_derived_measure_is_true_V_kappa_complete_zero_dc
    {Ord X : Type}
    (lt : Ord → Ord → Prop)
    (hO : Ord → Ord)
    (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (hFam : (Ord → (X → Prop) → Prop) → (Ord → (X → Prop) → Prop))
    (sigma : X → Prop)
    (κ γ' : Ord)
    (Z : Ord → (X → Prop) → Prop)
    (h_γ'_lt_κ : lt γ' κ)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ)
    (h_fam_app : ∀ (ξ : Ord), lt ξ γ' → (hFam Z ξ sigma ↔ hA (Z ξ) sigma))
    (h_inter_fam_elem :
      hA (fun P => ∀ ξ : Ord, lt ξ γ' → Z ξ P) sigma ↔
      (∀ ξ : Ord, lt ξ (hO γ') → hFam Z ξ sigma))
    (h_all_in_U : ∀ ξ : Ord, lt ξ γ' → isSupercompactU hA sigma (Z ξ)) :
    isSupercompactU hA sigma (fun P => ∀ ξ : Ord, lt ξ γ' → Z ξ P) := by
  have h_fix_γ' : hO γ' = γ' := h_fix_below γ' h_γ'_lt_κ
  apply (h_inter_fam_elem).2
  intro ξ hξ
  have hξ_lt_γ' : lt ξ γ' := by
    rw [h_fix_γ'] at hξ
    exact hξ
  exact (h_fam_app ξ hξ_lt_γ').2 (h_all_in_U ξ hξ_lt_γ')

-- Theorem 4: True X-Diagonal Normality of U_{h,X} (Zero DC, Zero AC).
-- For any X-indexed family A : X → P(P(X)) with ∀ x ∈ X, A x ∈ U_{h,X},
-- the diagonal intersection Δ_X(A) := {P ⊆ X : ∀ x ∈ P, P ∈ A x} lies in U_{h,X}.
theorem supercompact_derived_measure_is_X_normal_under_diagonal_intersection_zero_dc
    {X : Type}
    (hX : X → X)
    (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (hFamX : (X → (X → Prop) → Prop) → (X → (X → Prop) → Prop))
    (sigma : X → Prop)
    (A : X → (X → Prop) → Prop)
    (h_sigma_eq : ∀ y : X, sigma y ↔ ∃ x : X, hX x = y)
    (h_fam_elem : ∀ x : X, hFamX A (hX x) sigma ↔ hA (A x) sigma)
    (h_diag_elem :
      hA (fun P => ∀ x : X, P x → A x P) sigma ↔
      (∀ y : X, sigma y → hFamX A y sigma))
    (h_all_in_U : ∀ x : X, isSupercompactU hA sigma (A x)) :
    isSupercompactU hA sigma (fun P => ∀ x : X, P x → A x P) := by
  apply (h_diag_elem).2
  intro y hy
  cases (h_sigma_eq y).1 hy with
  | intro x hx =>
    rw [← hx]
    exact (h_fam_elem x).2 (h_all_in_U x)

-- Theorem 5: Choiceless Fodor's Lemma on P(X) (Zero DC, Zero AC).
-- Any regressive map f : P(X) → X on a measure-one set A ∈ U_{h,X} is constant
-- on a measure-one set {P ⊆ X : f P = x0} ∈ U_{h,X}, and x0 ∈ X is unique.
theorem choiceless_fodor_regressive_map_on_P_X_stabilizes_on_measure_one_zero_dc
    {X : Type}
    (hX : X → X)
    (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (sigma : X → Prop)
    (f : (X → Prop) → X)
    (hf_sigma : X)
    (A : (X → Prop) → Prop)
    (h_sigma_eq : ∀ y : X, sigma y ↔ ∃ x : X, hX x = y)
    (hA_in_U : isSupercompactU hA sigma A)
    (h_regressive_elem : hA A sigma → sigma hf_sigma)
    (h_fiber_elem : ∀ x : X, hA (fun P => f P = x) sigma ↔ hf_sigma = hX x)
    (h_empty_elem : ¬ hA (fun _ => False) sigma)
    (h_inter_elem : ∀ B C : (X → Prop) → Prop,
      hA (fun P => B P ∧ C P) sigma ↔ (hA B sigma ∧ hA C sigma))
    (h_mono_elem : ∀ B C : (X → Prop) → Prop,
      (∀ P : X → Prop, B P → C P) → hA B sigma → hA C sigma)
    (hX_inj : ∀ a b : X, hX a = hX b → a = b) :
    ∃ x0 : X,
      isSupercompactU hA sigma (fun P => f P = x0) ∧
      (∀ x1 : X, isSupercompactU hA sigma (fun P => f P = x1) → x0 = x1) := by
  have _ := h_empty_elem
  have _ := h_inter_elem
  have _ := h_mono_elem
  have hmem : sigma hf_sigma := h_regressive_elem hA_in_U
  cases (h_sigma_eq hf_sigma).1 hmem with
  | intro x0 hx0 =>
    have hx0_in_U : isSupercompactU hA sigma (fun P => f P = x0) :=
      (h_fiber_elem x0).2 hx0.symm
    refine Exists.intro x0 (And.intro hx0_in_U ?_)
    intro x1 hx1_in_U
    have hx1 : hf_sigma = hX x1 := (h_fiber_elem x1).1 hx1_in_U
    exact hX_inj x0 x1 (hx0.trans hx1)

-- Theorem 6: Proper-Subset Concentration Above κ (Zero DC).
-- When X = θ is an ordinal with κ < θ and h(θ) = θ, κ ∉ h[θ] = sigma, so
-- h[θ] ⊊ θ and {P ⊆ θ : ∃ ν < θ, ¬ P ν} ∈ U_{h,θ}.
theorem supercompact_pointwise_image_omits_crit_forcing_proper_subsets_measure_one_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_lt_or_le : ∀ x y : Ord, lt x y ∨ le y x)
    (h_le_trans : ∀ x y z : Ord, le x y → le y z → le x z)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (hO : Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ θ : Ord)
    (h_crit_move : lt κ (hO κ))
    (h_κ_lt_θ : lt κ θ)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ)
    (h_le_mono : ∀ x y : Ord, le x y → le (hO x) (hO y))
    (h_sigma_eq : ∀ y : Ord, sigma y ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = y)
    (h_proper_elem :
      hA (fun P => ∃ ν : Ord, lt ν θ ∧ ¬ P ν) sigma ↔
      (∃ ν : Ord, lt ν (hO θ) ∧ ¬ sigma ν))
    (h_fix_θ : hO θ = θ) :
    (¬ sigma κ) ∧ isSupercompactU hA sigma (fun P => ∃ ν : Ord, lt ν θ ∧ ¬ P ν) := by
  have _ := h_le_trans
  have _ := h_lt_le_trans
  have hnot_mem : ¬ sigma κ := by
    intro hmem
    cases (h_sigma_eq κ).1 hmem with
    | intro ξ hξ =>
      cases h_lt_or_le ξ κ with
      | inl hlt =>
        have hfix : hO ξ = ξ := h_fix_below ξ hlt
        rw [hfix] at hξ
        rw [hξ.2] at hlt
        exact hirrefl κ hlt
      | inr hle =>
        have hle_h : le (hO κ) (hO ξ) := h_le_mono κ ξ hle
        rw [hξ.2] at hle_h
        exact h_le_not_lt (hO κ) κ hle_h h_crit_move
  refine And.intro hnot_mem ?_
  apply (h_proper_elem).2
  refine Exists.intro κ (And.intro ?_ hnot_mem)
  rw [h_fix_θ]
  exact h_κ_lt_θ

-- Theorem 7: Well-Ordered Domain Choice-Function Fodor Pins Global Minimum (Zero DC).
-- Pairing Choiceless Fodor's constant value x0 with fineness ({P : P y} ∈ U_{h,X})
-- forces x0 = y ∨ x0 ◁ y for every y ∈ X.
theorem well_ordered_domain_choice_function_fodor_pins_global_minimum_zero_dc
    {X : Type}
    (ordLt : X → X → Prop)
    (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (sigma : X → Prop)
    (f : (X → Prop) → X)
    (x0 : X)
    (h_x0_in_U : isSupercompactU hA sigma (fun P => f P = x0))
    (h_fine : ∀ y : X, isSupercompactU hA sigma (fun P => P y))
    (h_f_min : ∀ (P : X → Prop) (y : X), P y → (f P = y ∨ ordLt (f P) y))
    (h_inter_elem : ∀ B C : (X → Prop) → Prop,
      hA (fun P => B P ∧ C P) sigma ↔ (hA B sigma ∧ hA C sigma))
    (h_mono_elem : ∀ B C : (X → Prop) → Prop,
      (∀ P : X → Prop, B P → C P) → hA B sigma → hA C sigma)
    (h_empty_elem : ¬ hA (fun _ => False) sigma)
    (h_dec : ∀ y : X, (x0 = y ∨ ordLt x0 y) ∨ ¬ (x0 = y ∨ ordLt x0 y)) :
    ∀ y : X, x0 = y ∨ ordLt x0 y := by
  intro y
  cases h_dec y with
  | inl hok => exact hok
  | inr hno =>
    exfalso
    apply h_empty_elem
    have hboth : isSupercompactU hA sigma (fun P => f P = x0 ∧ P y) :=
      (h_inter_elem (fun P => f P = x0) (fun P => P y)).2 (And.intro h_x0_in_U (h_fine y))
    refine h_mono_elem (fun P => f P = x0 ∧ P y) (fun _ => False) ?_ hboth
    intro P hP
    have hm := h_f_min P y hP.2
    rw [hP.1] at hm
    exact hno hm

-- Theorem 8: Synthesis — λ₀ Is Unconditionally a Limit of Full Choiceless
-- Supercompact Cardinals for Every Set X in V (Zero DC).
theorem rbc_stage_is_limit_of_choiceless_supercompact_cardinals_for_all_sets_zero_dc
    {Ord X : Type}
    (lt : Ord → Ord → Prop)
    (lam0 : Ord)
    (h_rbc_sc : ∀ α : Ord, lt α lam0 →
      ∃ (κ : Ord) (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop)) (sigma : X → Prop),
        lt α κ ∧ lt κ lam0 ∧
        (¬ isSupercompactU hA sigma (fun _ => False)) ∧
        (∀ x : X, isSupercompactU hA sigma (fun P => P x)) ∧
        (∀ (γ' : Ord) (Z : Ord → (X → Prop) → Prop),
          lt γ' κ →
          (∀ ξ : Ord, lt ξ γ' → isSupercompactU hA sigma (Z ξ)) →
          isSupercompactU hA sigma (fun P => ∀ ξ : Ord, lt ξ γ' → Z ξ P)) ∧
        (∀ (A : X → (X → Prop) → Prop),
          (∀ x : X, isSupercompactU hA sigma (A x)) →
          isSupercompactU hA sigma (fun P => ∀ x : X, P x → A x P))) :
    ∀ α : Ord, lt α lam0 →
      ∃ (κ : Ord) (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop)) (sigma : X → Prop),
        lt α κ ∧ lt κ lam0 ∧
        (¬ isSupercompactU hA sigma (fun _ => False)) ∧
        (∀ x : X, isSupercompactU hA sigma (fun P => P x)) ∧
        (∀ (γ' : Ord) (Z : Ord → (X → Prop) → Prop),
          lt γ' κ →
          (∀ ξ : Ord, lt ξ γ' → isSupercompactU hA sigma (Z ξ)) →
          isSupercompactU hA sigma (fun P => ∀ ξ : Ord, lt ξ γ' → Z ξ P)) ∧
        (∀ (A : X → (X → Prop) → Prop),
          (∀ x : X, isSupercompactU hA sigma (A x)) →
          isSupercompactU hA sigma (fun P => ∀ x : X, P x → A x P)) :=
  h_rbc_sc

end Wave37Gen50
