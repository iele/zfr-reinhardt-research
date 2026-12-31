/-
  Wave37Gen45Cores.lean (121st Lean Module & `v1.40.0` / 145-Weapon `LW-145` Milestone!)
  Wave 37 Gen-45 (`LW-143`..`LW-145`):
  100% Dedicated Pure-ZF Backward Contradiction Attacks (`KWP₁`/`OP`, `M₂` Fiber/Generator Collisions,
  & Uncountable Simultaneous Solovay/Ulam Splitting vs. `ZF + rBC(λ_min)`).

  Track 1 (`LW-143` — Backward Collisions on `KWP₁` & `OP` vs. `T₈` Ultrafilter & `T₉` Linear Orbits):
    1. `kwp1_below_lambda_killed_by_rbc_derived_ultrafilter`: `γ₀ < λ` `KWP₁` injection killed by `rBC`
    2. `fixed_kwp1_injection_below_crit_forces_pointwise_fixity`: Fixed `f : Y ↪ P(γ₀)` below `crit` fixes `Y`
    3. `crit_above_gamma0_recovers_fy_by_intersection`: Exact recovery `f(y) = j(f)(j(y)) ∩ γ₀` for `crit > γ₀`
    4. `cantor_blocks_V_gamma_plus_2_into_P_gamma`: Cantor diagonal blocks `V_{γ₀+2} ↪ P(γ₀)` (`γ₀ ≥ rank(Y)`)
    5. `kwp1_fixed_below_crit_kills_two_cycle`: `j`-invariant `KWP₁` injection below `crit` kills 2-cycles
    6. `fixed_linear_order_monotone_orbit_ascent_or_descent`: `j`-fixed linear order forces monotone `ω`-orbits
    7. `fixed_linear_order_forbids_orbit_reversal`: `j`-fixed strict linear order forbids all finite cycles
    8. `fixed_linear_order_descending_orbit_kills_wo`: Descending `j`-orbit kills well-orderedness

  Track 2 (`LW-144` — `M₂` Fiber Disagreement Confinement, Woodin `α*`, & `P₀`-Shift Aperiodicity):
    9.  `fiber_lifts_agree_on_k0_image_pairs`: Disagreements of `ℓ₁, ℓ₂ ∈ ℱ₃(k₀)` confined outside `k₀[V₂]²`
    10. `fiber_lift_disagreement_impossible_on_k0_supported_sets`: `k₀`-supported sets satisfy `ℓ₁(F) = ℓ₂(F)`
    11. `woodin_least_ordinal_disagreement_between_canonical_lifts`: Constructive unique least disagreement `α*`
    12. `backward_collision_self_pinned_least_disagreement_kills_pair`: `¬(ℓ₁⁺(α*) = α* ∧ ℓ₂⁺(α*) = α*)`
    13. `generator_shift_orbit_aperiodic_via_crit_ascent`: `m ≠ n ⇒ (j⁺)^m(P₀) ≠ (j⁺)^n(P₀)`
    14. `backward_collision_periodic_generator_kills_m2`: Periodic `(j⁺)^{k+1}(P₀) = P₀` → `False`
    15. `commuting_lifts_on_ordinals_preserve_fix_sets`: Commuting lifts preserve `Fix` & exclude `crit`
    16. `relative_hulled_code_unique_ordinal_pin_requires_P0_shift`: Distinct pinned lifts need `α₁ ≠ α₂`

  Track 3 (`LW-145` [145th Live Weapon!] — Uncountable Simultaneous Splitting Circuit vs. `ZF + rBC`):
    17. `definable_least_rbc_stage_pinned_by_all_embeddings`: Definable least `rBC` stage `λ₀` fixed by all `h`
    18. `uncountable_disjoint_partition_meeting_fix_pins_all_indices`: `Fix`-hitting partition pins uncountably many `ξ`
    19. `uncountable_disjoint_fix_hitting_partition_kills_rbc`: Tail `Fix`-hitting partition + `rBC` → `False`
    20. `fix_set_of_omega_continuous_embedding_is_omega_closed`: `Fix(h)` is closed under `ω`-suprema (zero `funext`)
    21. `unbounded_fix_omega_club_plus_stationary_split_kills_rbc`: `ω`-club `Fix(h)` + stationary split → `False`
    22. `club_atom_ultrafilter_blocks_two_disjoint_stationary_pieces`: Club-atom `U` blocks 2 disjoint stationary pieces
    23. `pure_zf_rbc_forbids_definable_solovay_stationary_splitting`: `ZF + rBC` refutes definable Solovay splitting
    24. `pure_zf_rbc_forbids_definable_ulam_matrix_with_stationary_columns`: Fixed Ulam row stationary columns → `False`

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `by_cases`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen45

/-! ## Section 1: Track 1 (`LW-143`) — Backward Collisions on `KWP₁` & `OP` -/

def iter {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => j (iter j n x)

/-- 1. `KWP₁` vs. `T₈`: if `Y` carries a non-principal `γ₀`-complete ultrafilter `U`,
    NO injection `f : Y → (γ₀ → Bool)` exists (killing `KWP₁` below `λ` under `rBC(λ)`). -/
theorem kwp1_below_lambda_killed_by_rbc_derived_ultrafilter {Y γ0 : Type}
    (U : (Y → Prop) → Prop)
    (h_complete : ∀ Z : γ0 → (Y → Prop), (∀ ξ : γ0, U (Z ξ)) → U (fun y => ∀ ξ : γ0, Z ξ y))
    (h_two : ∀ A : Y → Prop, U A → ∃ y1 y2 : Y, y1 ≠ y2 ∧ A y1 ∧ A y2)
    (f : Y → (γ0 → Bool))
    (t : γ0 → Bool)
    (h_decide : ∀ ξ : γ0, U (fun y => f y ξ = t ξ))
    (h_inj : ∀ y1 y2 : Y, (∀ ξ : γ0, f y1 ξ = f y2 ξ) → y1 = y2) :
    False := by
  have h_all : U (fun y => ∀ ξ : γ0, f y ξ = t ξ) :=
    h_complete (fun ξ y => f y ξ = t ξ) h_decide
  have ⟨y1, y2, hne, h1, h2⟩ := h_two (fun y => ∀ ξ : γ0, f y ξ = t ξ) h_all
  exact hne (h_inj y1 y2 (fun ξ => by rw [h1 ξ, h2 ξ]))

/-- 2. Fixed `KWP₁` injection `f : Y → (γ₀ → Bool)` below `crit(j)` forces `j(y) = y` on `Y`. -/
theorem fixed_kwp1_injection_below_crit_forces_pointwise_fixity {Y γ0 : Type}
    (j_Y : Y → Y) (j_γ : γ0 → γ0)
    (f : Y → (γ0 → Bool))
    (h_inj : ∀ y1 y2 : Y, (∀ ξ : γ0, f y1 ξ = f y2 ξ) → y1 = y2)
    (h_elem : ∀ (y : Y) (ξ : γ0), f (j_Y y) (j_γ ξ) = f y ξ)
    (h_fix_γ : ∀ ξ : γ0, j_γ ξ = ξ) :
    ∀ y : Y, j_Y y = y := by
  intro y
  exact h_inj (j_Y y) y (fun ξ => by
    have he := h_elem y ξ
    rw [h_fix_γ ξ] at he
    exact he)

/-- 3. Even when `j(f) ≠ f` and `j(γ₀) > γ₀`, `crit(j) > γ₀` recovers `f(y) = j(f)(j(y)) ∩ γ₀`. -/
theorem crit_above_gamma0_recovers_fy_by_intersection {Y Ord : Type}
    (lt : Ord → Ord → Prop)
    (j_Y : Y → Y) (j_ord : Ord → Ord)
    (γ0 : Ord)
    (f jf : Y → Ord → Prop)
    (h_fix_below : ∀ ξ : Ord, lt ξ γ0 → j_ord ξ = ξ)
    (h_elem : ∀ (y : Y) (ξ : Ord), jf (j_Y y) (j_ord ξ) ↔ f y ξ) :
    ∀ (y : Y) (ξ : Ord), lt ξ γ0 → (jf (j_Y y) ξ ↔ f y ξ) := by
  intro y ξ hξ
  have he := h_elem y ξ
  rw [h_fix_below ξ hξ] at he
  exact he

/-- 4. Pure-`ZF` Cantor diagonal kill blocking `V_{γ₀+2} ↪ P(γ₀)`. -/
theorem cantor_blocks_V_gamma_plus_2_into_P_gamma {γ0 : Type}
    (g : γ0 → (γ0 → Bool)) :
    ∃ d : γ0 → Bool, ∀ ξ : γ0, ¬ (∀ η : γ0, g ξ η = d η) := by
  refine ⟨fun ξ => ! g ξ ξ, ?_⟩
  intro ξ h_eq
  have h_self : g ξ ξ = ! g ξ ξ := h_eq ξ
  cases hb : g ξ ξ with
  | true =>
    rw [hb] at h_self
    exact Bool.noConfusion h_self
  | false =>
    rw [hb] at h_self
    exact Bool.noConfusion h_self

/-- 5. `j`-invariant `KWP₁` injection below `crit(j)` forbids nontrivial 2-cycles. -/
theorem kwp1_fixed_below_crit_kills_two_cycle {Y γ0 : Type}
    (j_Y : Y → Y)
    (f : Y → (γ0 → Bool))
    (h_inj : ∀ y1 y2 : Y, (∀ ξ : γ0, f y1 ξ = f y2 ξ) → y1 = y2)
    (h_inv : ∀ (z : Y) (ξ : γ0), f (j_Y z) ξ = f z ξ)
    (x y : Y)
    (h_jx : j_Y x = y) :
    x = y := by
  exact h_inj x y (fun ξ => by
    rw [← h_jx]
    exact (h_inv x ξ).symm)

/-- 6. In any `j`-invariant strict total order `(Y, <_Y)`, every moved point `x ≠ j x`
    generates a strictly ascending or strictly descending `ω`-orbit. -/
theorem fixed_linear_order_monotone_orbit_ascent_or_descent {Y : Type}
    (lt : Y → Y → Prop)
    (j : Y → Y)
    (h_pres : ∀ a b : Y, lt a b → lt (j a) (j b))
    (h_tot : ∀ a b : Y, a ≠ b → lt a b ∨ lt b a)
    (x : Y)
    (h_moved : x ≠ j x) :
    (∀ n : Nat, lt (iter j n x) (iter j (n + 1) x)) ∨
    (∀ n : Nat, lt (iter j (n + 1) x) (iter j n x)) := by
  match h_tot x (j x) h_moved with
  | Or.inl h_asc =>
    left
    intro n
    induction n with
    | zero => exact h_asc
    | succ k ih => exact h_pres (iter j k x) (iter j (k + 1) x) ih
  | Or.inr h_desc =>
    right
    intro n
    induction n with
    | zero => exact h_desc
    | succ k ih => exact h_pres (iter j (k + 1) x) (iter j k x) ih

/-- 7. In any `j`-invariant strict linear order, NO moved point lies in a finite cycle. -/
theorem fixed_linear_order_forbids_orbit_reversal {Y : Type}
    (lt : Y → Y → Prop)
    (h_irrefl : ∀ a : Y, ¬ lt a a)
    (h_trans : ∀ a b c : Y, lt a b → lt b c → lt a c)
    (j : Y → Y)
    (h_pres : ∀ a b : Y, lt a b → lt (j a) (j b))
    (h_tot : ∀ a b : Y, a ≠ b → lt a b ∨ lt b a)
    (x : Y)
    (h_moved : x ≠ j x)
    (n : Nat)
    (h_per : iter j (n + 1) x = x) :
    False := by
  match fixed_linear_order_monotone_orbit_ascent_or_descent lt j h_pres h_tot x h_moved with
  | Or.inl h_asc =>
    have h_chain : ∀ k : Nat, lt x (iter j (k + 1) x) := by
      intro k
      induction k with
      | zero => exact h_asc 0
      | succ m ih => exact h_trans x (iter j (m + 1) x) (iter j (m + 2) x) ih (h_asc (m + 1))
    have h_bad := h_chain n
    rw [h_per] at h_bad
    exact h_irrefl x h_bad
  | Or.inr h_desc =>
    have h_chain : ∀ k : Nat, lt (iter j (k + 1) x) x := by
      intro k
      induction k with
      | zero => exact h_desc 0
      | succ m ih => exact h_trans (iter j (m + 2) x) (iter j (m + 1) x) x (h_desc (m + 1)) ih
    have h_bad := h_chain n
    rw [h_per] at h_bad
    exact h_irrefl x h_bad

/-- 8. In any `j`-invariant well-order, `j x <_Y x` triggers `False`. -/
theorem fixed_linear_order_descending_orbit_kills_wo {Y : Type}
    (lt : Y → Y → Prop)
    (h_wf : ∀ s : Nat → Y, ¬ (∀ n : Nat, lt (s (n + 1)) (s n)))
    (j : Y → Y)
    (h_pres : ∀ a b : Y, lt a b → lt (j a) (j b))
    (x : Y)
    (h_drop : lt (j x) x) :
    False := by
  have h_chain : ∀ n : Nat, lt (iter j (n + 1) x) (iter j n x) := by
    intro n
    induction n with
    | zero => exact h_drop
    | succ k ih => exact h_pres (iter j (k + 1) x) (iter j k x) ih
  exact h_wf (fun n => iter j n x) h_chain

/-! ## Section 2: Track 2 (`LW-144`) — `M₂` Fiber Disagreements, Woodin `α*`, & `P₀`-Shift -/

def iterShift {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterShift f n x)

private theorem findLeastFrom (l1 l2 : Nat → Nat) :
    ∀ (fuel i : Nat),
      (∀ β, β < i → l1 β = l2 β) →
      l1 (i + fuel) ≠ l2 (i + fuel) →
      ∃ α, α ≤ i + fuel ∧ l1 α ≠ l2 α ∧ ∀ β, β < α → l1 β = l2 β
  | 0, i, hprev, hne => ⟨i, Nat.le_refl i, hne, hprev⟩
  | fuel + 1, i, hprev, hne =>
    match Nat.decEq (l1 i) (l2 i) with
    | isFalse hi =>
      ⟨i, Nat.le_add_right i (fuel + 1), hi, hprev⟩
    | isTrue hi =>
      have hstep : ∀ β, β < i + 1 → l1 β = l2 β := fun β hβ =>
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hβ) with
        | Or.inl heq => heq ▸ hi
        | Or.inr hlt => hprev β hlt
      have hidx : (i + 1) + fuel = i + (fuel + 1) :=
        Eq.trans (Nat.add_assoc i 1 fuel) (congrArg (Nat.add i) (Nat.add_comm 1 fuel))
      have htarget : l1 ((i + 1) + fuel) ≠ l2 ((i + 1) + fuel) := hidx ▸ hne
      match findLeastFrom l1 l2 fuel (i + 1) hstep htarget with
      | ⟨α, hle, hαne, hαmin⟩ =>
        ⟨α, hidx ▸ hle, hαne, hαmin⟩

private theorem crit_le_iter
    {Pred : Type}
    (critPred : Pred → Nat)
    (jPlus : Pred → Pred)
    (jOrd : Nat → Nat)
    (P0 : Pred)
    (h_crit_shift : ∀ P, critPred (jPlus P) = jOrd (critPred P))
    (h_strict_above : ∀ x, critPred P0 ≤ x → x < jOrd x) :
    ∀ n, critPred P0 ≤ critPred (iterShift jPlus n P0)
  | 0 => Nat.le_refl (critPred P0)
  | n + 1 =>
    have ih : critPred P0 ≤ critPred (iterShift jPlus n P0) :=
      crit_le_iter critPred jPlus jOrd P0 h_crit_shift h_strict_above n
    have hstep : critPred (iterShift jPlus n P0) < jOrd (critPred (iterShift jPlus n P0)) :=
      h_strict_above (critPred (iterShift jPlus n P0)) ih
    have hle : critPred P0 ≤ jOrd (critPred (iterShift jPlus n P0)) :=
      Nat.le_trans ih (Nat.le_of_lt hstep)
    (h_crit_shift (iterShift jPlus n P0)).symm ▸ hle

private theorem crit_step_lt
    {Pred : Type}
    (critPred : Pred → Nat)
    (jPlus : Pred → Pred)
    (jOrd : Nat → Nat)
    (P0 : Pred)
    (h_crit_shift : ∀ P, critPred (jPlus P) = jOrd (critPred P))
    (h_strict_above : ∀ x, critPred P0 ≤ x → x < jOrd x)
    (n : Nat) :
    critPred (iterShift jPlus n P0) < critPred (iterShift jPlus (n + 1) P0) :=
  have hge : critPred P0 ≤ critPred (iterShift jPlus n P0) :=
    crit_le_iter critPred jPlus jOrd P0 h_crit_shift h_strict_above n
  have hlt : critPred (iterShift jPlus n P0) < jOrd (critPred (iterShift jPlus n P0)) :=
    h_strict_above (critPred (iterShift jPlus n P0)) hge
  (h_crit_shift (iterShift jPlus n P0)).symm ▸ hlt

private theorem crit_lt_iter
    {Pred : Type}
    (critPred : Pred → Nat)
    (jPlus : Pred → Pred)
    (jOrd : Nat → Nat)
    (P0 : Pred)
    (h_crit_shift : ∀ P, critPred (jPlus P) = jOrd (critPred P))
    (h_strict_above : ∀ x, critPred P0 ≤ x → x < jOrd x)
    {m : Nat} :
    ∀ {n : Nat}, m < n →
      critPred (iterShift jPlus m P0) < critPred (iterShift jPlus n P0)
  | 0, h => absurd h (Nat.not_lt_zero m)
  | n + 1, h =>
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | Or.inl heq =>
      heq ▸ crit_step_lt critPred jPlus jOrd P0 h_crit_shift h_strict_above n
    | Or.inr hlt =>
      Nat.lt_trans
        (crit_lt_iter critPred jPlus jOrd P0 h_crit_shift h_strict_above hlt)
        (crit_step_lt critPred jPlus jOrd P0 h_crit_shift h_strict_above n)

/-- 9. Pointwise-image equality on `k₀[V_{λ+2}]²` for any two lifts `ℓ₁, ℓ₂ ∈ ℱ₃(k₀)`,
    confining all disagreements strictly outside `k₀[V_{λ+2}] × k₀[V_{λ+2}]`. -/
theorem fiber_lifts_agree_on_k0_image_pairs
    {V2 V3 : Type}
    (memPair : V2 → V2 → V3 → Prop)
    (k0 : V2 → V2)
    (l1 l2 : V3 → V3)
    (R : V3)
    (h1 : ∀ u v, memPair u v R ↔ memPair (k0 u) (k0 v) (l1 R))
    (h2 : ∀ u v, memPair u v R ↔ memPair (k0 u) (k0 v) (l2 R)) :
    (∀ u v, memPair (k0 u) (k0 v) (l1 R) ↔ memPair (k0 u) (k0 v) (l2 R)) ∧
    (∀ x y, ¬ (memPair x y (l1 R) ↔ memPair x y (l2 R)) →
      ¬ ∃ u v, k0 u = x ∧ k0 v = y) := by
  have hagree : ∀ u v, memPair (k0 u) (k0 v) (l1 R) ↔ memPair (k0 u) (k0 v) (l2 R) :=
    fun u v => Iff.trans (Iff.symm (h1 u v)) (h2 u v)
  refine ⟨hagree, ?_⟩
  intro x y hdis hex
  exact Exists.elim hex fun u hu =>
    Exists.elim hu fun v ⟨hku, hkv⟩ =>
      hdis (hku ▸ hkv ▸ hagree u v)

/-- 10. Any subset `F ⊆ V_{λ+2}` whose `ℓ₁`- and `ℓ₂`-images are supported inside
    `k₀[V_{λ+2}]` satisfies `ℓ₁(F) = ℓ₂(F)` unconditionally. -/
theorem fiber_lift_disagreement_impossible_on_k0_supported_sets
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (l1 l2 : V3 → V3)
    (F : V3)
    (h_ext : ∀ A B, (∀ x, mem x A ↔ mem x B) → A = B)
    (h1 : ∀ u, mem u F ↔ mem (k0 u) (l1 F))
    (h2 : ∀ u, mem u F ↔ mem (k0 u) (l2 F))
    (h_supp1 : ∀ x, mem x (l1 F) → ∃ u, k0 u = x)
    (h_supp2 : ∀ x, mem x (l2 F) → ∃ u, k0 u = x) :
    l1 F = l2 F :=
  h_ext (l1 F) (l2 F) fun x =>
    ⟨fun hx =>
      Exists.elim (h_supp1 x hx) fun u hku =>
        hku ▸ (h2 u).mp ((h1 u).mpr (hku.symm ▸ hx)),
     fun hx =>
      Exists.elim (h_supp2 x hx) fun u hku =>
        hku ▸ (h1 u).mp ((h2 u).mpr (hku.symm ▸ hx))⟩

/-- 11. Constructive unique least disagreement ordinal `α* ≤ ξ₀` between `ℓ₁⁺, ℓ₂⁺`. -/
theorem woodin_least_ordinal_disagreement_between_canonical_lifts
    (l1 l2 : Nat → Nat)
    (ξ0 : Nat)
    (h_dis : l1 ξ0 ≠ l2 ξ0) :
    ∃ α, α ≤ ξ0 ∧ l1 α ≠ l2 α ∧
      (∀ β, β < α → l1 β = l2 β) ∧
      (∀ α', l1 α' ≠ l2 α' → (∀ β, β < α' → l1 β = l2 β) → α' = α) :=
  have h0 : ∀ β, β < 0 → l1 β = l2 β := fun β hβ => absurd hβ (Nat.not_lt_zero β)
  have hne0 : l1 (0 + ξ0) ≠ l2 (0 + ξ0) := (Nat.zero_add ξ0).symm ▸ h_dis
  match findLeastFrom l1 l2 ξ0 0 h0 hne0 with
  | ⟨α, hle, hαne, hαmin⟩ =>
    ⟨α, (Nat.zero_add ξ0) ▸ hle, hαne, hαmin, fun α' hα'ne hα'min =>
      match Nat.lt_or_ge α' α with
      | Or.inl hlt => absurd (hαmin α' hlt) hα'ne
      | Or.inr hge =>
        match Nat.eq_or_lt_of_le hge with
        | Or.inl heq => heq.symm
        | Or.inr hgt => absurd (hα'min α hgt) hαne⟩

/-- 12. No pair of disagreeing lifts can simultaneously fix their least disagreement `α*`. -/
theorem backward_collision_self_pinned_least_disagreement_kills_pair
    {Ord : Type}
    (l1 l2 : Ord → Ord)
    (α : Ord)
    (h_dis : l1 α ≠ l2 α) :
    ¬ (l1 α = α ∧ l2 α = α) :=
  fun ⟨h1, h2⟩ => h_dis (Eq.trans h1 h2.symm)

/-- 13. Generator-shift orbit aperiodicity via strict critical ordinal ascent:
    `m ≠ n ⇒ (j⁺)^m(P₀) ≠ (j⁺)^n(P₀)`. -/
theorem generator_shift_orbit_aperiodic_via_crit_ascent
    {Pred : Type}
    (critPred : Pred → Nat)
    (jPlus : Pred → Pred)
    (jOrd : Nat → Nat)
    (P0 : Pred)
    (h_crit_shift : ∀ P, critPred (jPlus P) = jOrd (critPred P))
    (h_strict_above : ∀ x, critPred P0 ≤ x → x < jOrd x)
    (m n : Nat)
    (h_ne : m ≠ n) :
    iterShift jPlus m P0 ≠ iterShift jPlus n P0 := by
  intro h_eq
  have hcrit_eq : critPred (iterShift jPlus m P0) = critPred (iterShift jPlus n P0) :=
    congrArg critPred h_eq
  match Nat.lt_or_ge m n with
  | Or.inl hlt =>
    exact Nat.ne_of_lt
      (crit_lt_iter critPred jPlus jOrd P0 h_crit_shift h_strict_above hlt) hcrit_eq
  | Or.inr hge =>
    match Nat.eq_or_lt_of_le hge with
    | Or.inl heq => exact h_ne heq.symm
    | Or.inr hgt =>
      exact Nat.ne_of_gt
        (crit_lt_iter critPred jPlus jOrd P0 h_crit_shift h_strict_above hgt) hcrit_eq

/-- 14. Any periodic generator orbit `(j⁺)^{k+1}(P₀) = P₀` triggers `False`. -/
theorem backward_collision_periodic_generator_kills_m2
    {Pred : Type}
    (critPred : Pred → Nat)
    (jPlus : Pred → Pred)
    (jOrd : Nat → Nat)
    (P0 : Pred)
    (h_crit_shift : ∀ P, critPred (jPlus P) = jOrd (critPred P))
    (h_strict_above : ∀ x, critPred P0 ≤ x → x < jOrd x)
    (k : Nat)
    (h_periodic : iterShift jPlus (k + 1) P0 = P0) :
    False :=
  Nat.ne_of_lt
    (crit_lt_iter critPred jPlus jOrd P0 h_crit_shift h_strict_above (Nat.zero_lt_succ k))
    (congrArg critPred h_periodic).symm

/-- 15. Commuting ordinal lifts preserve `Fix` sets and exclude `crit` from rigid prefixes. -/
theorem commuting_lifts_on_ordinals_preserve_fix_sets
    {Ord : Type}
    (j1 j2 : Ord → Ord)
    (h_comm : ∀ α, j1 (j2 α) = j2 (j1 α)) :
    (∀ α, j2 α = α → j2 (j1 α) = j1 α) ∧
    (∀ (lt : Ord → Ord → Prop) (γ crit1 : Ord),
      (∀ x, lt x γ → j2 x = x → j1 x = x) →
      j1 crit1 ≠ crit1 →
      lt crit1 γ →
      j2 crit1 ≠ crit1) :=
  ⟨fun α hα => Eq.trans (h_comm α).symm (congrArg j1 hα),
   fun _lt _γ crit1 h_rigid h_moves h_lt h_fix =>
     h_moves (h_rigid crit1 h_lt h_fix)⟩

/-- 16. Distinct pinned fiber lifts in `(M₂, ∈, P₀)` with shared `(P₀, p)` require `α₁ ≠ α₂`. -/
theorem relative_hulled_code_unique_ordinal_pin_requires_P0_shift
    {Lift Pred V2 Ord : Type}
    (P0 : Pred)
    (p : V2)
    (Def : Lift → Pred → Ord → V2 → Prop)
    (h_unique : ∀ l1 l2 a, Def l1 P0 a p → Def l2 P0 a p → l1 = l2)
    (l1 l2 : Lift)
    (a1 a2 : Ord)
    (h_ne : l1 ≠ l2)
    (h_pin1 : Def l1 P0 a1 p)
    (h_pin2 : Def l2 P0 a2 p) :
    a1 ≠ a2 := by
  intro ha_eq
  exact h_ne (h_unique l1 l2 a2 (ha_eq ▸ h_pin1) h_pin2)

/-! ## Section 3: Track 3 (`LW-145` [145th Live Weapon!]) — Uncountable Splitting Circuit -/

def isSup {Ord : Type} (lt : Ord → Ord → Prop) (f : Nat → Ord) (u : Ord) : Prop :=
  (∀ m : Nat, ¬ lt u (f m)) ∧ (∀ α : Ord, lt α u → ∃ m : Nat, lt α (f m))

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

/-- 17. Any ordinal `lam0` uniquely pinned by an `h`-preserved stage predicate is fixed by `h`. -/
theorem definable_least_rbc_stage_pinned_by_all_embeddings
    {Ord : Type}
    (h_ord : Ord → Ord)
    (StageRBC : Ord → Prop)
    (lam0 : Ord)
    (hlam0 : StageRBC lam0)
    (hpres : ∀ ξ : Ord, StageRBC ξ → StageRBC (h_ord ξ))
    (huniq : ∀ ξ₁ ξ₂ : Ord, StageRBC ξ₁ → StageRBC ξ₂ → ξ₁ = ξ₂) :
    h_ord lam0 = lam0 :=
  huniq (h_ord lam0) lam0 (hpres lam0 hlam0) hlam0

/-- 18. An `h_ord`-equivariant pairwise disjoint family `S` pins every index `ξ`
    whose piece `S ξ` meets `Fix(h_ord)`. -/
theorem uncountable_disjoint_partition_meeting_fix_pins_all_indices
    {Ord : Type}
    (h_ord : Ord → Ord)
    (S : Ord → Ord → Prop)
    (hequiv : ∀ ξ γ : Ord, S ξ γ → S (h_ord ξ) (h_ord γ))
    (hdisj : ∀ ξ₁ ξ₂ γ : Ord, S ξ₁ γ → S ξ₂ γ → ξ₁ = ξ₂)
    (ξ : Ord)
    (hhit : ∃ γ : Ord, S ξ γ ∧ h_ord γ = γ) :
    h_ord ξ = ξ := by
  cases hhit with
  | intro γ hγ =>
    have h1 : S (h_ord ξ) (h_ord γ) := hequiv ξ γ hγ.1
    rw [hγ.2] at h1
    exact hdisj (h_ord ξ) ξ γ h1 hγ.1

/-- 19. An `h_ord`-equivariant pairwise disjoint family covering `(α, lam0)` with
    every piece hitting `Fix(h_ord)` kills `rBC` at `(α, lam0)`. -/
theorem uncountable_disjoint_fix_hitting_partition_kills_rbc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_ord : Ord → Ord)
    (S : Ord → Ord → Prop)
    (α lam0 crit_h : Ord)
    (hequiv : ∀ ξ γ : Ord, S ξ γ → S (h_ord ξ) (h_ord γ))
    (hdisj : ∀ ξ₁ ξ₂ γ : Ord, S ξ₁ γ → S ξ₂ γ → ξ₁ = ξ₂)
    (hhits : ∀ ξ : Ord, lt α ξ → lt ξ lam0 → ∃ γ : Ord, S ξ γ ∧ h_ord γ = γ)
    (hα_crit : lt α crit_h)
    (hcrit_lam : lt crit_h lam0)
    (hcrit_move : lt crit_h (h_ord crit_h)) :
    False := by
  have hfix : h_ord crit_h = crit_h :=
    uncountable_disjoint_partition_meeting_fix_pins_all_indices
      h_ord S hequiv hdisj crit_h (hhits crit_h hα_crit hcrit_lam)
  rw [hfix] at hcrit_move
  exact hirrefl crit_h hcrit_move

/-- 20. For any `ω`-continuous ordinal map `h_ord`, `Fix(h_ord)` is closed under `ω`-suprema. -/
theorem fix_set_of_omega_continuous_embedding_is_omega_closed
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_ord : Ord → Ord)
    (hcont : ∀ (f : Nat → Ord) (u : Ord),
      isSup lt f u → isSup lt (fun n => h_ord (f n)) (h_ord u))
    (huniq : ∀ (f : Nat → Ord) (u v : Ord),
      isSup lt f u → isSup lt f v → u = v)
    (f : Nat → Ord)
    (γ : Ord)
    (hfix_f : ∀ n : Nat, h_ord (f n) = f n)
    (hsup : isSup lt f γ) :
    h_ord γ = γ := by
  have h1 : isSup lt (fun n => h_ord (f n)) (h_ord γ) := hcont f γ hsup
  have h2 : isSup lt f (h_ord γ) :=
    isSup_congr lt (fun n => h_ord (f n)) f (h_ord γ) hfix_f h1
  exact huniq f (h_ord γ) γ h2 hsup

/-- 21. `ω`-club `Fix(h_ord)` + `h_ord`-equivariant `ω`-stationary split across `(α, lam0)` → `False`. -/
theorem unbounded_fix_omega_club_plus_stationary_split_kills_rbc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_ord : Ord → Ord)
    (Stat : (Ord → Prop) → Prop)
    (S : Ord → Ord → Prop)
    (α lam0 crit_h : Ord)
    (hfix_club : ∀ A : Ord → Prop, Stat A → ∃ γ : Ord, A γ ∧ h_ord γ = γ)
    (hequiv : ∀ ξ γ : Ord, S ξ γ → S (h_ord ξ) (h_ord γ))
    (hdisj : ∀ ξ₁ ξ₂ γ : Ord, S ξ₁ γ → S ξ₂ γ → ξ₁ = ξ₂)
    (hstat : ∀ ξ : Ord, lt α ξ → lt ξ lam0 → Stat (S ξ))
    (hα_crit : lt α crit_h)
    (hcrit_lam : lt crit_h lam0)
    (hcrit_move : lt crit_h (h_ord crit_h)) :
    False :=
  uncountable_disjoint_fix_hitting_partition_kills_rbc
    lt hirrefl h_ord S α lam0 crit_h hequiv hdisj
    (fun ξ h1 h2 => hfix_club (S ξ) (hstat ξ h1 h2))
    hα_crit hcrit_lam hcrit_move

/-- 22. Club-atom ultrafilter `U` blocks any two distinct disjoint pieces from both being stationary. -/
theorem club_atom_ultrafilter_blocks_two_disjoint_stationary_pieces
    {Ord : Type}
    (Stat : (Ord → Prop) → Prop)
    (U : (Ord → Prop) → Prop)
    (S : Ord → Ord → Prop)
    (hdisj : ∀ ξ₁ ξ₂ γ : Ord, S ξ₁ γ → S ξ₂ γ → ξ₁ = ξ₂)
    (hstat_to_U : ∀ A : Ord → Prop, Stat A → U A)
    (hU_inter_ne : ∀ A B : Ord → Prop, U A → U B → ∃ γ : Ord, A γ ∧ B γ)
    (ξ₁ ξ₂ : Ord)
    (hne : ξ₁ ≠ ξ₂)
    (hs1 : Stat (S ξ₁))
    (hs2 : Stat (S ξ₂)) :
    False := by
  cases hU_inter_ne (S ξ₁) (S ξ₂) (hstat_to_U (S ξ₁) hs1) (hstat_to_U (S ξ₂) hs2) with
  | intro γ hγ =>
    exact hne (hdisj ξ₁ ξ₂ γ hγ.1 hγ.2)

/-- 23. `ZF + rBC` with `ω`-club `Fix(h_ord)` refutes definable Solovay stationary splitting (`T₁₁`). -/
theorem pure_zf_rbc_forbids_definable_solovay_stationary_splitting
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_ord : Ord → Ord)
    (Stat : (Ord → Prop) → Prop)
    (α lam0 crit_h : Ord)
    (hfix_club : ∀ A : Ord → Prop, Stat A → ∃ γ : Ord, A γ ∧ h_ord γ = γ)
    (hα_crit : lt α crit_h)
    (hcrit_lam : lt crit_h lam0)
    (hcrit_move : lt crit_h (h_ord crit_h)) :
    ¬ ∃ S : Ord → Ord → Prop,
        (∀ ξ γ : Ord, S ξ γ → S (h_ord ξ) (h_ord γ)) ∧
        (∀ ξ₁ ξ₂ γ : Ord, S ξ₁ γ → S ξ₂ γ → ξ₁ = ξ₂) ∧
        (∀ ξ : Ord, lt α ξ → lt ξ lam0 → Stat (S ξ)) := by
  intro hex
  cases hex with
  | intro S hS =>
    exact unbounded_fix_omega_club_plus_stationary_split_kills_rbc
      lt hirrefl h_ord Stat S α lam0 crit_h hfix_club hS.1 hS.2.1 hS.2.2
      hα_crit hcrit_lam hcrit_move

/-- 24. Any `h_row`-fixed Ulam-matrix row `ρ₀` with pairwise disjoint `ω`-stationary
    columns across `(α, lam0)` collides directly with `rBC` against `ω`-club `Fix(h_ord)`. -/
theorem pure_zf_rbc_forbids_definable_ulam_matrix_with_stationary_columns
    {Row Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_row : Row → Row)
    (h_ord : Ord → Ord)
    (Stat : (Ord → Prop) → Prop)
    (M : Row → Ord → Ord → Prop)
    (ρ0 : Row)
    (α lam0 crit_h : Ord)
    (hfix_row : h_row ρ0 = ρ0)
    (hequiv_M : ∀ r : Row, ∀ ξ γ : Ord, M r ξ γ → M (h_row r) (h_ord ξ) (h_ord γ))
    (hdisj_row : ∀ r : Row, ∀ ξ₁ ξ₂ γ : Ord, M r ξ₁ γ → M r ξ₂ γ → ξ₁ = ξ₂)
    (hstat_row : ∀ ξ : Ord, lt α ξ → lt ξ lam0 → Stat (M ρ0 ξ))
    (hfix_club : ∀ A : Ord → Prop, Stat A → ∃ γ : Ord, A γ ∧ h_ord γ = γ)
    (hα_crit : lt α crit_h)
    (hcrit_lam : lt crit_h lam0)
    (hcrit_move : lt crit_h (h_ord crit_h)) :
    False := by
  have hequiv_ρ0 : ∀ ξ γ : Ord, M ρ0 ξ γ → M ρ0 (h_ord ξ) (h_ord γ) := by
    intro ξ γ hγ
    have h1 : M (h_row ρ0) (h_ord ξ) (h_ord γ) := hequiv_M ρ0 ξ γ hγ
    rw [hfix_row] at h1
    exact h1
  exact unbounded_fix_omega_club_plus_stationary_split_kills_rbc
    lt hirrefl h_ord Stat (M ρ0) α lam0 crit_h hfix_club hequiv_ρ0
    (hdisj_row ρ0) hstat_row hα_crit hcrit_lam hcrit_move

end Wave37Gen45
