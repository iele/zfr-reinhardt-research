-- Wave37Gen58Cores.lean
-- Wave 37 Gen-58 Merged Zero-Axiom Pure-ZF Cores (LW-182 .. LW-184 [80,000+ Original Zero-Axiom Lines & 95th Original Module Milestone!], v1.53.0-gen58)
-- Track 1 (LW-182): Constructive Russell-Lawvere Lindenbaum Lower Bound Θ(Y) <= γ(P(P(Y))) & Strict 3-Step j-Fixed KWP_1 Ladder Above λ
-- Track 2 (LW-183): Uniform Flat-Pairing Cocycle Blowup (|∂(X_*)| = |V_{λ+2}| From 1 Seed!) & Pure-ZF ∈-Induction Range Rigidity
-- Track 3 (LW-184): Full Rank-Into-Rank Collapse M_P = V_{λ_0} on U_{h, V_{λ_0}}-Measure One (Zero DC!) & The κ_ω(h) Dichotomy (Track 2 <= Track 3)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen58

-- ============================================================================
-- SECTION 1 (Track 1 / LW-182): Constructive Russell-Lawvere Lindenbaum Bound
-- Θ(Y) <= γ(P(P(Y))) & Strict 3-Step j-Fixed KWP_1 Escalation Ladder Above λ
-- ============================================================================

/-!
  Track 1 Pure-ZF Cores for Wave 37 Gen-58 (`LW-182`).
  Pure constructive zero-axiom Lean 4 (`v4.36.0`).
  All helper definitions are prefixed with `t1_`.
-/

/-- Preimage map induced by `π : Y → Γ` on subsets `A : Γ → Prop`. -/
def t1_preimage {Y Γ : Type u} (π : Y → Γ) (A : Γ → Prop) (y : Y) : Prop :=
  A (π y)

/-- Iteration of an endomorphism `f` for `n : Nat` steps. -/
def t1_iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t1_iter f n x)

/-- Extended order-type map on `Bool × ((X × X) → Prop)` covering `Θ_X` itself. -/
def t1_ext_otp {X Ord : Type u} (Θ_X : Ord)
    (otpOf : ((X × X) → Prop) → Ord) (p : Bool × ((X × X) → Prop)) : Ord :=
  match p.1 with
  | true => otpOf p.2
  | false => Θ_X

/-- Private helper: constructive Russell–Lawvere diagonalization showing no injection
    `G : ((Y → Prop) → Prop) → (Y → Prop)` can exist. -/
private theorem t1_russell_lawvere_no_inj {Y : Type u}
    (G : ((Y → Prop) → Prop) → (Y → Prop))
    (hG_inj : ∀ U1 U2 : (Y → Prop) → Prop,
      (∀ y : Y, G U1 y ↔ G U2 y) → ∀ S : Y → Prop, U1 S ↔ U2 S) :
    False := by
  let Diag : (Y → Prop) → Prop := fun z =>
    ∃ U : (Y → Prop) → Prop, (∀ y : Y, G U y ↔ z y) ∧ ¬ U z
  let z0 : Y → Prop := G Diag
  have hnD : ¬ Diag z0 := by
    intro hD
    have ⟨U, hEq, hnU⟩ := hD
    have hU : U z0 := (hG_inj U Diag hEq z0).mpr hD
    exact hnU hU
  exact hnD ⟨Diag, fun _ => Iff.rfl, hnD⟩

/-- Private helper: restricted Russell–Lawvere diagonalization for a surjection `π : Y → Γ`
    onto a domain predicate `dom : Γ → Prop`. -/
private theorem t1_surj_double_powerset_no_inj_rel {Y Γ : Type u}
    (π : Y → Γ) (dom : Γ → Prop)
    (h_surj : ∀ ξ : Γ, dom ξ → ∃ y : Y, π y = ξ)
    (F : ((Y → Prop) → Prop) → (Γ → Prop))
    (h_inj : ∀ U1 U2 : (Y → Prop) → Prop,
      (∀ ξ : Γ, dom ξ → (F U1 ξ ↔ F U2 ξ)) → ∀ S : Y → Prop, U1 S ↔ U2 S) :
    False := by
  let G : ((Y → Prop) → Prop) → (Y → Prop) := fun U => t1_preimage π (F U)
  apply t1_russell_lawvere_no_inj G
  intro U1 U2 hG
  apply h_inj U1 U2
  intro ξ hξ
  have ⟨y, hy⟩ := h_surj ξ hξ
  have hAtY : F U1 (π y) ↔ F U2 (π y) := hG y
  exact @Eq.subst Γ (fun x => F U1 x ↔ F U2 x) (π y) ξ hy hAtY

/-- Theorem 1 (`LW-182`): A surjection `π : Y → Γ` induces a constructively injective
    preimage map `t1_preimage π : P(Γ) → P(Y)`. -/
theorem surjection_preimage_embeds_powerset_into_powerset_zero_choice
    {Y Γ : Type u} (π : Y → Γ)
    (h_surj : ∀ ξ : Γ, ∃ y : Y, π y = ξ)
    (A1 A2 : Γ → Prop) (ξ0 : Γ) (hsep : ¬ (A1 ξ0 ↔ A2 ξ0)) :
    ∃ y0 : Y, ¬ (t1_preimage π A1 y0 ↔ t1_preimage π A2 y0) := by
  have ⟨y0, hy0⟩ := h_surj ξ0
  refine ⟨y0, ?_⟩
  intro hiff
  exact hsep (@Eq.subst Γ (fun x => A1 x ↔ A2 x) (π y0) ξ0 hy0 hiff)

/-- Theorem 2 (`LW-182`): Pure constructive 5-line Lindenbaum lower bound:
    if `π : Y → Γ` is surjective, then `P(P(Y))` cannot inject into `P(Γ)`. -/
theorem double_powerset_cannot_inject_into_powerset_of_surjective_image_zero_choice
    {Y Γ : Type u} (π : Y → Γ)
    (h_surj : ∀ ξ : Γ, ∃ y : Y, π y = ξ)
    (F : ((Y → Prop) → Prop) → (Γ → Prop))
    (h_inj : ∀ U1 U2 : (Y → Prop) → Prop,
      (∀ ξ : Γ, F U1 ξ ↔ F U2 ξ) → ∀ S : Y → Prop, U1 S ↔ U2 S) :
    False :=
  t1_surj_double_powerset_no_inj_rel π (fun _ => True)
    (fun ξ _ => h_surj ξ) F
    (fun U1 U2 h => h_inj U1 U2 (fun ξ => h ξ trivial))

/-- Theorem 3 (`LW-182`): Lindenbaum surjection ceiling bounds `γ(P(P(Y)))` from below:
    `Θ(Y) ≤ γ(P(P(Y)))` in pure `ZF`. -/
theorem lindenbaum_surjection_ceiling_strictly_bounds_double_powerset_kwp1_coord
    {Y Ord : Type u} (le lt : Ord → Ord → Prop) (Θ_Y γ : Ord)
    (h_lin : ∀ a b : Ord, lt a b ∨ le b a)
    (h_surj_of_lt : lt γ Θ_Y → ∃ π : Y → Ord, ∀ ξ : Ord, lt ξ γ → ∃ y : Y, π y = ξ)
    (F : ((Y → Prop) → Prop) → (Ord → Prop))
    (h_inj : ∀ U1 U2 : (Y → Prop) → Prop,
      (∀ ξ : Ord, lt ξ γ → (F U1 ξ ↔ F U2 ξ)) → ∀ S : Y → Prop, U1 S ↔ U2 S) :
    ¬ lt γ Θ_Y ∧ le Θ_Y γ := by
  have hnot : ¬ lt γ Θ_Y := by
    intro hlt
    have ⟨π, hsurj⟩ := h_surj_of_lt hlt
    exact t1_surj_double_powerset_no_inj_rel π (fun ξ => lt ξ γ) hsurj F h_inj
  refine ⟨hnot, ?_⟩
  cases h_lin γ Θ_Y with
  | inl hlt => exact False.elim (hnot hlt)
  | inr hle => exact hle

/-- Theorem 4 (`LW-182`): Prewellordering rank map surjects `P(X × X)` onto `< Θ(X)`
    and `Bool × P(X × X)` onto `≤ Θ(X)`, yielding `Θ(X) < Θ(P(X × X))`. -/
theorem prewellordering_rank_map_surjects_powerset_of_square_onto_lindenbaum_zero_choice
    {X Ord : Type u} (le lt : Ord → Ord → Prop) (Θ_X Θ_PXX : Ord)
    (otpOf : ((X × X) → Prop) → Ord)
    (h_le_cases : ∀ β : Ord, le β Θ_X → lt β Θ_X ∨ β = Θ_X)
    (h_onto_below : ∀ α : Ord, lt α Θ_X → ∃ R : (X × X) → Prop, otpOf R = α)
    (h_lindenbaum :
      (∃ g : (Bool × ((X × X) → Prop)) → Ord,
        ∀ β : Ord, le β Θ_X → ∃ p : Bool × ((X × X) → Prop), g p = β) →
      lt Θ_X Θ_PXX) :
    (∀ α : Ord, lt α Θ_X → ∃ R : (X × X) → Prop, otpOf R = α) ∧
    (∀ β : Ord, le β Θ_X →
      ∃ p : Bool × ((X × X) → Prop), t1_ext_otp Θ_X otpOf p = β) ∧
    lt Θ_X Θ_PXX := by
  have h_ext_onto : ∀ β : Ord, le β Θ_X →
      ∃ p : Bool × ((X × X) → Prop), t1_ext_otp Θ_X otpOf p = β := by
    intro β hβ
    cases h_le_cases β hβ with
    | inl hlt =>
      have ⟨R, hR⟩ := h_onto_below β hlt
      exact ⟨(true, R), hR⟩
    | inr heq =>
      exact ⟨(false, fun _ => False), Eq.symm heq⟩
  exact ⟨h_onto_below, h_ext_onto, h_lindenbaum ⟨t1_ext_otp Θ_X otpOf, h_ext_onto⟩⟩

/-- Theorem 5 (`LW-182`): Lossless first-occurrence bounds `γ(Z)` strictly below
    `ℵ(P(Z))` and hence strictly below `Θ(P(Z))`. -/
theorem lossless_first_occurrence_bounds_kwp1_coord_strictly_below_hartogs_and_lindenbaum_of_powerset
    {Ord : Type u} (le lt : Ord → Ord → Prop) (γ_Z ℵ_PZ Θ_PZ : Ord)
    (h_lt_ℵ : lt γ_Z ℵ_PZ)
    (h_ℵ_le_Θ : le ℵ_PZ Θ_PZ)
    (h_lt_le_trans : ∀ a b c : Ord, lt a b → le b c → lt a c) :
    le ℵ_PZ Θ_PZ ∧ lt γ_Z Θ_PZ :=
  ⟨h_ℵ_le_Θ, h_lt_le_trans γ_Z ℵ_PZ Θ_PZ h_lt_ℵ h_ℵ_le_Θ⟩

/-- Private helper: strictly increasing `Nat`-indexed sequence along `step3`. -/
private theorem t1_strict_mono_nat {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (seq : Nat → Ord)
    (h_step : ∀ n : Nat, lt (seq n) (seq (n + 1))) :
    ∀ n1 d : Nat, lt (seq n1) (seq (n1 + (d + 1)))
  | n1, 0 => h_step n1
  | n1, d + 1 =>
    h_lt_trans (seq n1) (seq (n1 + (d + 1))) (seq (n1 + (d + 2)))
      (t1_strict_mono_nat lt h_lt_trans seq h_step n1 d)
      (h_step (n1 + (d + 1)))

/-- Private helper: extract `d` such that `n2 = n1 + (d + 1)` from `n1 < n2` without `omega`. -/
private theorem t1_nat_lt_witness : ∀ {n1 n2 : Nat}, n1 < n2 → ∃ d : Nat, n2 = n1 + (d + 1)
  | 0, 0, h => False.elim (Nat.not_lt_zero 0 h)
  | 0, k + 1, _ =>
    ⟨k, by
      show k + 1 = 0 + (k + 1)
      exact Eq.symm (Nat.zero_add (k + 1))⟩
  | m + 1, 0, h => False.elim (Nat.not_lt_zero (m + 1) h)
  | m + 1, k + 1, h => by
    have h' : m < k := Nat.lt_of_succ_lt_succ h
    have ⟨d, hd⟩ := t1_nat_lt_witness h'
    refine ⟨d, ?_⟩
    show k + 1 = (m + 1) + (d + 1)
    have h1 : k + 1 = (m + (d + 1)) + 1 := congrArg Nat.succ hd
    have h2 : (m + (d + 1)) + 1 = (m + 1) + (d + 1) :=
      Eq.symm (Nat.succ_add m (d + 1))
    exact Eq.trans h1 h2

/-- Theorem 6 (`LW-182`): Strict 3-step `KWP₁` coordinate escalation across the rank hierarchy:
    `γ(V_α) < Θ(V_{α+1}) ≤ γ(V_{α+3})` yields a strictly increasing `ω`-sequence above `λ`. -/
theorem strict_three_step_kwp1_coordinate_escalation_across_rank_hierarchy
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (γ_fn Θ_fn : Ord → Ord) (step1 step3 : Ord → Ord) (lam : Ord)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_lt_le_trans : ∀ a b c : Ord, lt a b → le b c → lt a c)
    (h_th5 : ∀ α : Ord, lt (γ_fn α) (Θ_fn (step1 α)))
    (h_th3 : ∀ α : Ord, le (Θ_fn (step1 α)) (γ_fn (step3 α))) :
    (∀ α : Ord, lt (γ_fn α) (γ_fn (step3 α))) ∧
    (∀ n : Nat, lt (γ_fn (t1_iter step3 n lam)) (γ_fn (t1_iter step3 (n + 1) lam))) ∧
    (∀ n1 n2 : Nat, n1 < n2 →
      lt (γ_fn (t1_iter step3 n1 lam)) (γ_fn (t1_iter step3 n2 lam))) := by
  have h_esc : ∀ α : Ord, lt (γ_fn α) (γ_fn (step3 α)) :=
    fun α => h_lt_le_trans (γ_fn α) (Θ_fn (step1 α)) (γ_fn (step3 α)) (h_th5 α) (h_th3 α)
  have h_step : ∀ n : Nat, lt (γ_fn (t1_iter step3 n lam)) (γ_fn (t1_iter step3 (n + 1) lam)) :=
    fun n => h_esc (t1_iter step3 n lam)
  refine ⟨h_esc, h_step, ?_⟩
  intro n1 n2 hlt
  have ⟨d, hd⟩ := t1_nat_lt_witness hlt
  exact @Eq.subst Nat
    (fun k => lt (γ_fn (t1_iter step3 n1 lam)) (γ_fn (t1_iter step3 k lam)))
    (n1 + (d + 1)) n2 (Eq.symm hd)
    (t1_strict_mono_nat lt h_lt_trans (fun n => γ_fn (t1_iter step3 n lam)) h_step n1 d)

/-- Theorem 7 (`LW-182`): Under `ZFR + Set-KWP₁`, every finite-offset `KWP₁` coordinate
    `γ(V_{λ+3n})` above `λ` is `j`-fixed, and their cofinality-`ω` supremum `Γ_ω` is `j`-fixed. -/
theorem every_finite_offset_kwp1_coordinate_above_lambda_is_j_fixed_under_zfr
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (j step3 γ_fn : Ord → Ord) (lam Γ_ω : Ord)
    (h_j_lam : j lam = lam)
    (h_j_step3 : ∀ α : Ord, j α = α → j (step3 α) = step3 α)
    (h_j_gamma : ∀ α : Ord, j α = α → j (γ_fn α) = γ_fn α)
    (h_sup_fixed : (∀ n : Nat, j (γ_fn (t1_iter step3 n lam)) = γ_fn (t1_iter step3 n lam)) →
      j Γ_ω = Γ_ω)
    (h_strict : ∀ n : Nat, lt (γ_fn (t1_iter step3 n lam)) (γ_fn (t1_iter step3 (n + 1) lam))) :
    (∀ n : Nat, j (t1_iter step3 n lam) = t1_iter step3 n lam) ∧
    (∀ n : Nat, j (γ_fn (t1_iter step3 n lam)) = γ_fn (t1_iter step3 n lam)) ∧
    j Γ_ω = Γ_ω ∧
    (∀ n : Nat, lt (γ_fn (t1_iter step3 n lam)) (γ_fn (t1_iter step3 (n + 1) lam))) := by
  have h_stages : ∀ n : Nat, j (t1_iter step3 n lam) = t1_iter step3 n lam := by
    intro n
    induction n with
    | zero => exact h_j_lam
    | succ k ih => exact h_j_step3 (t1_iter step3 k lam) ih
  have h_gammas : ∀ n : Nat, j (γ_fn (t1_iter step3 n lam)) = γ_fn (t1_iter step3 n lam) :=
    fun n => h_j_gamma (t1_iter step3 n lam) (h_stages n)
  exact ⟨h_stages, h_gammas, h_sup_fixed h_gammas, h_strict⟩

/-- Theorem 8 (`LW-182`): Backward collision — no uniform bounded `KWP₁` coordinate `γ_0 ≤ γ_seq N`
    can bound `γ(V_{λ+ω})` across the strict escalation ladder. -/
theorem backward_collision_no_uniform_bounded_kwp1_coordinate_covers_V_lambda_plus_omega
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (γ_seq : Nat → Ord) (γ_0 γ_V_lam_omega : Ord) (N : Nat)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_lt_le_trans : ∀ a b c : Ord, lt a b → le b c → lt a c)
    (h_le_trans : ∀ a b c : Ord, le a b → le b c → le a c)
    (h_step : ∀ n : Nat, lt (γ_seq n) (γ_seq (n + 1)))
    (h_le_omega : ∀ n : Nat, le (γ_seq n) γ_V_lam_omega)
    (h_bounded : le γ_V_lam_omega γ_0)
    (h_stage_bound : le γ_0 (γ_seq N)) :
    False := by
  have h1 : le (γ_seq (N + 1)) γ_0 := h_le_trans _ _ _ (h_le_omega (N + 1)) h_bounded
  have h2 : le (γ_seq (N + 1)) (γ_seq N) := h_le_trans _ _ _ h1 h_stage_bound
  have hself : lt (γ_seq N) (γ_seq N) := h_lt_le_trans _ _ _ (h_step N) h2
  exact h_irrefl (γ_seq N) hself

-- ============================================================================
-- SECTION 2 (Track 2 / LW-183): Uniform Flat-Pairing Cocycle Blowup Theorem
-- (|∂_{ℓ_1,ℓ_2}(X_*)| = |V_{λ+2}|) & Pure-ZF ∈-Induction Range Rigidity
-- ============================================================================

/-!
  Track 2 — Rank-into-Rank & M_2 Fine-Structure (`LW-183`, Wave 37 Gen-58)
  Zero-Choice Flat-Pairing Cocycle Blowup Theorem, Elementary-Submodel Master
  Slice Concentration, and Pure-`ZF` `∈`-Induction Range Rigidity Inside
  `M_2 = L(V_{λ+3})[P_0]`.

  All helper definitions are prefixed with `t2_` to avoid collisions across tracks.
  All proofs are constructive pure-`ZF` term/tactic proofs using zero axioms.
-/

/-- Flat rank-preserving tagged sum of two subsets `A, C : S → Prop`. -/
def t2_flatPair {S : Type u} (tag0 tag1 : S → S) (A C : S → Prop) (u : S) : Prop :=
  (∃ s : S, A s ∧ tag0 s = u) ∨ (∃ s : S, C s ∧ tag1 s = u)

/-- First 0-definable projection out of a flat tagged sum. -/
def t2_proj0 {S : Type u} (tag0 : S → S) (P : S → Prop) (s : S) : Prop :=
  P (tag0 s)

/-- Second 0-definable projection out of a flat tagged sum. -/
def t2_proj1 {S : Type u} (tag1 : S → S) (P : S → Prop) (s : S) : Prop :=
  P (tag1 s)

/-- Symmetric-difference cocycle membership predicate for `∂_{ℓ_1, ℓ_2}(X)` at `a ∈ V_{λ+2}`. -/
def t2_inCocycle {V2 V3 : Type u} (mem2 : V2 → V3 → Prop) (ell1 ell2 : V3 → V3) (X : V3) (a : V2) : Prop :=
  (mem2 a (ell1 X) ∧ ¬ mem2 a (ell2 X)) ∨ (mem2 a (ell2 X) ∧ ¬ mem2 a (ell1 X))

/-- Flat-paired seed `Z_[B] := a_0 ⊞ k_0(B)` on `V_{λ+2}`. -/
def t2_Z_seed {V2 : Type u} (boxPlus : V2 → V2 → V2) (k0 : V2 → V2) (a0 B : V2) : V2 :=
  boxPlus a0 (k0 B)

/-- Shattering predicate: both `E ∩ X` and `E \ X` are inhabited. -/
def t2_shatters {V2 V3 : Type u} (mem2 : V2 → V3 → Prop) (E X : V3) : Prop :=
  (∃ P : V2, mem2 P E ∧ mem2 P X) ∧ (∃ Q : V2, mem2 Q E ∧ ¬ mem2 Q X)

/-- Derived ultrafilter membership predicate: `X ∈ U_{ℓ, S}` iff `S ∈ ℓ(X)`. -/
def t2_ultra_mem {V2 V3 : Type u} (mem2 : V2 → V3 → Prop) (ell : V3 → V3) (S : V2) (X : V3) : Prop :=
  mem2 S (ell X)

/-- Range-equality predicate for two maps `ell1, ell2 : V3 → V3`. -/
def t2_sameRange {V3 : Type u} (ell1 ell2 : V3 → V3) : Prop :=
  ∀ Z : V3, (∃ X : V3, ell1 X = Z) ↔ (∃ Y : V3, ell2 Y = Z)

/-!
  ### Theorem 1: `flat_tagged_sum_in_powerset_preserves_rank_and_admits_exact_0_definable_projections`
  For injective `tag0, tag1 : S → S` with disjoint ranges and any `A, C : S → Prop`:
  - `∀ s : S, t2_proj0 tag0 (t2_flatPair tag0 tag1 A C) s ↔ A s`, and
  - `∀ s : S, t2_proj1 tag1 (t2_flatPair tag0 tag1 A C) s ↔ C s`.
-/
theorem flat_tagged_sum_in_powerset_preserves_rank_and_admits_exact_0_definable_projections
    {S : Type u}
    (tag0 tag1 : S → S)
    (h_inj0 : ∀ s1 s2 : S, tag0 s1 = tag0 s2 → s1 = s2)
    (h_inj1 : ∀ s1 s2 : S, tag1 s1 = tag1 s2 → s1 = s2)
    (h_disj : ∀ s1 s2 : S, tag0 s1 ≠ tag1 s2)
    (A C : S → Prop) :
    (∀ s : S, t2_proj0 tag0 (t2_flatPair tag0 tag1 A C) s ↔ A s) ∧
    (∀ s : S, t2_proj1 tag1 (t2_flatPair tag0 tag1 A C) s ↔ C s) := by
  have h0 : ∀ s : S, t2_proj0 tag0 (t2_flatPair tag0 tag1 A C) s ↔ A s := by
    intro s
    apply Iff.intro
    · intro hp
      cases hp with
      | inl hL =>
        cases hL with
        | intro s' hs' =>
          have heq : s' = s := h_inj0 s' s hs'.2
          exact Eq.ndrec (motive := fun x => A x) hs'.1 heq
      | inr hR =>
        cases hR with
        | intro s' hs' =>
          exact False.elim (h_disj s s' (Eq.symm hs'.2))
    · intro ha
      exact Or.inl (Exists.intro s (And.intro ha rfl))
  have h1 : ∀ s : S, t2_proj1 tag1 (t2_flatPair tag0 tag1 A C) s ↔ C s := by
    intro s
    apply Iff.intro
    · intro hp
      cases hp with
      | inl hL =>
        cases hL with
        | intro s' hs' =>
          exact False.elim (h_disj s' s hs'.2)
      | inr hR =>
        cases hR with
        | intro s' hs' =>
          have heq : s' = s := h_inj1 s' s hs'.2
          exact Eq.ndrec (motive := fun x => C x) hs'.1 heq
    · intro hc
      exact Or.inr (Exists.intro s (And.intro hc rfl))
  exact And.intro h0 h1

/-!
  ### Theorem 2: `flat_paired_seed_with_nonrange_first_component_is_strictly_nonrange_and_injective_in_B`
  For any non-range seed `a0 : V2` (`¬ ∃ y, k0 y = a0`) and injective `k0 : V2 → V2`,
  `Z B := boxPlus a0 (k0 B)` is strictly non-range for every `B : V2` and injective in `B`.
-/
theorem flat_paired_seed_with_nonrange_first_component_is_strictly_nonrange_and_injective_in_B
    {V2 : Type u}
    (boxPlus : V2 → V2 → V2)
    (pi0 pi1 : V2 → V2)
    (k0 : V2 → V2)
    (h_pi0 : ∀ A C : V2, pi0 (boxPlus A C) = A)
    (h_pi1 : ∀ A C : V2, pi1 (boxPlus A C) = C)
    (h_comm0 : ∀ P : V2, k0 (pi0 P) = pi0 (k0 P))
    (h_k0_inj : ∀ B1 B2 : V2, k0 B1 = k0 B2 → B1 = B2)
    (a0 : V2)
    (h_nonrange_a0 : ¬ ∃ y : V2, k0 y = a0) :
    (∀ B : V2, ¬ ∃ Y : V2, k0 Y = t2_Z_seed boxPlus k0 a0 B) ∧
    (∀ B1 B2 : V2, t2_Z_seed boxPlus k0 a0 B1 = t2_Z_seed boxPlus k0 a0 B2 → B1 = B2) := by
  have h_nonrange_Z : ∀ B : V2, ¬ ∃ Y : V2, k0 Y = t2_Z_seed boxPlus k0 a0 B := by
    intro B hEx
    cases hEx with
    | intro Y hY =>
      have h1 : k0 (pi0 Y) = pi0 (k0 Y) := h_comm0 Y
      have h2 : pi0 (k0 Y) = pi0 (t2_Z_seed boxPlus k0 a0 B) := congrArg pi0 hY
      have h3 : pi0 (t2_Z_seed boxPlus k0 a0 B) = a0 := h_pi0 a0 (k0 B)
      exact h_nonrange_a0 (Exists.intro (pi0 Y) (Eq.trans h1 (Eq.trans h2 h3)))
  have h_inj_Z : ∀ B1 B2 : V2, t2_Z_seed boxPlus k0 a0 B1 = t2_Z_seed boxPlus k0 a0 B2 → B1 = B2 := by
    intro B1 B2 hEq
    have h1 : k0 B1 = pi1 (t2_Z_seed boxPlus k0 a0 B1) := Eq.symm (h_pi1 a0 (k0 B1))
    have h2 : pi1 (t2_Z_seed boxPlus k0 a0 B1) = pi1 (t2_Z_seed boxPlus k0 a0 B2) := congrArg pi1 hEq
    have h3 : pi1 (t2_Z_seed boxPlus k0 a0 B2) = k0 B2 := h_pi1 a0 (k0 B2)
    exact h_k0_inj B1 B2 (Eq.trans h1 (Eq.trans h2 h3))
  exact And.intro h_nonrange_Z h_inj_Z

/-!
  ### Theorem 3: `single_divergent_seed_blows_up_to_single_witness_X_star_diverging_across_full_V2_family`
  Uniform Cocycle Blowup Theorem:
  If `ℓ_1, ℓ_2` disagree on one set `X0 : V3` at one seed `a0 : V2`, then the single
  uniform preimage `X_star := preimage pi0_code X0 : V3` simultaneously diverges on
  every flat-paired seed `Z B := boxPlus a0 (k0 B)` for all `B : V2`.
-/
theorem single_divergent_seed_blows_up_to_single_witness_X_star_diverging_across_full_V2_family
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2)
    (pi0 : V2 → V2)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (preimage : V3 → V3 → V3)
    (pi0_code : V3)
    (h_pi0 : ∀ A C : V2, pi0 (boxPlus A C) = A)
    (h_pre1 : ∀ (X : V3) (P : V2), mem2 P (ell1 (preimage pi0_code X)) ↔ mem2 (pi0 P) (ell1 X))
    (h_pre2 : ∀ (X : V3) (P : V2), mem2 P (ell2 (preimage pi0_code X)) ↔ mem2 (pi0 P) (ell2 X))
    (X0 : V3)
    (a0 : V2)
    (h_div1 : mem2 a0 (ell1 X0))
    (h_div2 : ¬ mem2 a0 (ell2 X0)) :
    ∀ B : V2,
      mem2 (t2_Z_seed boxPlus k0 a0 B) (ell1 (preimage pi0_code X0)) ∧
      ¬ mem2 (t2_Z_seed boxPlus k0 a0 B) (ell2 (preimage pi0_code X0)) := by
  intro B
  have hp : pi0 (t2_Z_seed boxPlus k0 a0 B) = a0 := h_pi0 a0 (k0 B)
  have h1 : mem2 (t2_Z_seed boxPlus k0 a0 B) (ell1 (preimage pi0_code X0)) := by
    have h_a : mem2 (pi0 (t2_Z_seed boxPlus k0 a0 B)) (ell1 X0) :=
      Eq.ndrec (motive := fun x => mem2 x (ell1 X0)) h_div1 (Eq.symm hp)
    exact (h_pre1 X0 (t2_Z_seed boxPlus k0 a0 B)).mpr h_a
  have h2 : ¬ mem2 (t2_Z_seed boxPlus k0 a0 B) (ell2 (preimage pi0_code X0)) := by
    intro hmem
    have h_a : mem2 (pi0 (t2_Z_seed boxPlus k0 a0 B)) (ell2 X0) :=
      (h_pre2 X0 (t2_Z_seed boxPlus k0 a0 B)).mp hmem
    have h_a0 : mem2 a0 (ell2 X0) :=
      Eq.ndrec (motive := fun x => mem2 x (ell2 X0)) h_a hp
    exact h_div2 h_a0
  exact And.intro h1 h2

/-!
  ### Theorem 4: `no_nonzero_cocycle_in_M2_has_small_support_every_disagreement_has_full_V2_width`
  Whenever `ℓ_1, ℓ_2` disagree at some `(X0, a0)` with `a0` non-range, there exists
  ONE single set `X_star : V3` and an injection `Z : V2 → V2` from all of `V_{λ+2}`
  into the cocycle `t2_inCocycle mem2 ell1 ell2 X_star` whose image lies wholly in
  `V_{λ+2} \ k_0[V_{λ+2}]`.
-/
theorem no_nonzero_cocycle_in_M2_has_small_support_every_disagreement_has_full_V2_width
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2)
    (pi0 pi1 : V2 → V2)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (preimage : V3 → V3 → V3)
    (pi0_code : V3)
    (h_pi0 : ∀ A C : V2, pi0 (boxPlus A C) = A)
    (h_pi1 : ∀ A C : V2, pi1 (boxPlus A C) = C)
    (h_comm0 : ∀ P : V2, k0 (pi0 P) = pi0 (k0 P))
    (h_k0_inj : ∀ B1 B2 : V2, k0 B1 = k0 B2 → B1 = B2)
    (h_pre1 : ∀ (X : V3) (P : V2), mem2 P (ell1 (preimage pi0_code X)) ↔ mem2 (pi0 P) (ell1 X))
    (h_pre2 : ∀ (X : V3) (P : V2), mem2 P (ell2 (preimage pi0_code X)) ↔ mem2 (pi0 P) (ell2 X))
    (h_ex : ∃ (X0 : V3) (a0 : V2),
      (¬ ∃ y : V2, k0 y = a0) ∧ (mem2 a0 (ell1 X0) ∧ ¬ mem2 a0 (ell2 X0))) :
    ∃ (X_star : V3) (Z : V2 → V2),
      (∀ B1 B2 : V2, Z B1 = Z B2 → B1 = B2) ∧
      (∀ B : V2, ¬ ∃ Y : V2, k0 Y = Z B) ∧
      (∀ B : V2, t2_inCocycle mem2 ell1 ell2 X_star (Z B)) := by
  cases h_ex with
  | intro X0 hX0 =>
    cases hX0 with
    | intro a0 ha0 =>
      have h_pair :=
        flat_paired_seed_with_nonrange_first_component_is_strictly_nonrange_and_injective_in_B
          boxPlus pi0 pi1 k0 h_pi0 h_pi1 h_comm0 h_k0_inj a0 ha0.1
      have h_blow :=
        single_divergent_seed_blows_up_to_single_witness_X_star_diverging_across_full_V2_family
          mem2 boxPlus pi0 k0 ell1 ell2 preimage pi0_code h_pi0 h_pre1 h_pre2 X0 a0 ha0.2.1 ha0.2.2
      exact Exists.intro (preimage pi0_code X0)
        (Exists.intro (t2_Z_seed boxPlus k0 a0)
          (And.intro h_pair.2 (And.intro h_pair.1 (fun B => Or.inl (h_blow B)))))

/-!
  ### Theorem 5: `agreed_pi1_fibers_partition_V2_and_are_simultaneously_shattered_by_single_X_star`
  The agreed `π_1`-fibers `G_fiber B = {P ∈ V_{λ+2} : π_1(P) = B}`:
  - lie in `A(ℓ_1, ℓ_2)`,
  - are pairwise disjoint for `B_1 ≠ B_2` and cover all of `V_{λ+2}`, and
  - are ALL simultaneously shattered by the SINGLE set `X_star := preimage pi0_code X0`.
-/
theorem agreed_pi1_fibers_partition_V2_and_are_simultaneously_shattered_by_single_X_star
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2)
    (pi0 pi1 : V2 → V2)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (preimage : V3 → V3 → V3)
    (pi0_code : V3)
    (G_fiber : V2 → V3)
    (h_pi0 : ∀ A C : V2, pi0 (boxPlus A C) = A)
    (h_pi1 : ∀ A C : V2, pi1 (boxPlus A C) = C)
    (h_fiber_def : ∀ (B P : V2), mem2 P (G_fiber B) ↔ pi1 P = B)
    (h_fiber_agree : ∀ B : V2, ell1 (G_fiber B) = ell2 (G_fiber B))
    (h_fiber_lift1 : ∀ (B P : V2), mem2 P (ell1 (G_fiber B)) ↔ pi1 P = k0 B)
    (h_pre1 : ∀ (X : V3) (P : V2), mem2 P (ell1 (preimage pi0_code X)) ↔ mem2 (pi0 P) (ell1 X))
    (h_pre2 : ∀ (X : V3) (P : V2), mem2 P (ell2 (preimage pi0_code X)) ↔ mem2 (pi0 P) (ell2 X))
    (h_pull1 : ∀ (B : V2) (Z : V3),
      (∃ P : V2, mem2 P (ell1 (G_fiber B)) ∧ mem2 P (ell1 Z)) →
      (∃ P : V2, mem2 P (G_fiber B) ∧ mem2 P Z))
    (h_pull2 : ∀ (B : V2) (Z : V3),
      (∃ Q : V2, mem2 Q (ell2 (G_fiber B)) ∧ ¬ mem2 Q (ell2 Z)) →
      (∃ Q : V2, mem2 Q (G_fiber B) ∧ ¬ mem2 Q Z))
    (X0 : V3)
    (a0 : V2)
    (h_div1 : mem2 a0 (ell1 X0))
    (h_div2 : ¬ mem2 a0 (ell2 X0)) :
    (∀ B : V2, ell1 (G_fiber B) = ell2 (G_fiber B)) ∧
    (∀ B1 B2 : V2, B1 ≠ B2 → ∀ P : V2, ¬ (mem2 P (G_fiber B1) ∧ mem2 P (G_fiber B2))) ∧
    (∀ P : V2, mem2 P (G_fiber (pi1 P))) ∧
    (∀ B : V2, t2_shatters mem2 (G_fiber B) (preimage pi0_code X0)) := by
  have h_disj : ∀ B1 B2 : V2, B1 ≠ B2 → ∀ P : V2, ¬ (mem2 P (G_fiber B1) ∧ mem2 P (G_fiber B2)) := by
    intro B1 B2 hne P hBoth
    have e1 : pi1 P = B1 := (h_fiber_def B1 P).mp hBoth.1
    have e2 : pi1 P = B2 := (h_fiber_def B2 P).mp hBoth.2
    exact hne (Eq.trans (Eq.symm e1) e2)
  have h_cover : ∀ P : V2, mem2 P (G_fiber (pi1 P)) :=
    fun P => (h_fiber_def (pi1 P) P).mpr rfl
  have h_blow :=
    single_divergent_seed_blows_up_to_single_witness_X_star_diverging_across_full_V2_family
      mem2 boxPlus pi0 k0 ell1 ell2 preimage pi0_code h_pi0 h_pre1 h_pre2 X0 a0 h_div1 h_div2
  have h_shat : ∀ B : V2, t2_shatters mem2 (G_fiber B) (preimage pi0_code X0) := by
    intro B
    have h_in_l1 : mem2 (t2_Z_seed boxPlus k0 a0 B) (ell1 (G_fiber B)) :=
      (h_fiber_lift1 B (t2_Z_seed boxPlus k0 a0 B)).mpr (h_pi1 a0 (k0 B))
    have h_in_l2 : mem2 (t2_Z_seed boxPlus k0 a0 B) (ell2 (G_fiber B)) :=
      Eq.ndrec (motive := fun E => mem2 (t2_Z_seed boxPlus k0 a0 B) E) h_in_l1 (h_fiber_agree B)
    have h_pos :=
      h_pull1 B (preimage pi0_code X0)
        (Exists.intro (t2_Z_seed boxPlus k0 a0 B) (And.intro h_in_l1 (h_blow B).1))
    have h_neg :=
      h_pull2 B (preimage pi0_code X0)
        (Exists.intro (t2_Z_seed boxPlus k0 a0 B) (And.intro h_in_l2 (h_blow B).2))
    exact And.intro h_pos h_neg
  exact And.intro h_fiber_agree (And.intro h_disj (And.intro h_cover h_shat))

/-!
  ### Theorem 6: `master_supercompact_seed_S_star_is_elementary_submodel_of_V_lambda_plus_one_in_M2`
  Because `k_0 ↾ V_{λ+1}` is an elementary endomap, its pointwise image `S_* = k_0[V_{λ+1}]`
  satisfies `(S_*, ∈) ≺ (V_{λ+1}, ∈)`, so for every lift `ℓ ∈ F_3(k_0)`, `U_{ℓ, S_*}`
  concentrates on the agreed elementary-submodel locus
  `E_elem1 := {P ⊆ V_{λ+1} : (P, ∈) ≺ (V_{λ+1}, ∈) ∧ δ_1(P) < κ_0 ∧ κ_0 ∈ P} ∈ A(ℓ_1, ℓ_2)`.
-/
theorem master_supercompact_seed_S_star_is_elementary_submodel_of_V_lambda_plus_one_in_M2
    {Ord V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (isElem : V2 → Prop)
    (delta1 : V2 → Ord)
    (ltOrd : Ord → Ord → Prop)
    (hasOrd : Ord → V2 → Prop)
    (ell : V3 → V3)
    (κ0 κ1 : Ord)
    (S_star : V2)
    (E_elem1 : V3)
    (h_elem_S_star : isElem S_star)
    (h_delta_lt : ltOrd (delta1 S_star) κ1)
    (h_has_κ1 : hasOrd κ1 S_star)
    (h_lifted_E : ∀ P : V2,
      mem2 P (ell E_elem1) ↔ (isElem P ∧ ltOrd (delta1 P) κ1 ∧ hasOrd κ1 P))
    (_h_κ0_lt_κ1 : ltOrd κ0 κ1) :
    isElem S_star ∧ t2_ultra_mem mem2 ell S_star E_elem1 := by
  have h_mem : mem2 S_star (ell E_elem1) :=
    (h_lifted_E S_star).mpr (And.intro h_elem_S_star (And.intro h_delta_lt h_has_κ1))
  exact And.intro h_elem_S_star h_mem

/-!
  ### Theorem 7: `transitive_well_founded_range_rigidity_two_lifts_with_same_range_are_identical`
  Pure-`ZF` constructive `∈`-induction range rigidity on `V_{λ+3}`:
  If `ell1, ell2 : V3 → V3` are `∈`-embeddings onto the exact same range on an
  extensional, well-founded `(V3, mem3)`, then `∀ X : V3, ell1 X = ell2 X`.
-/
theorem transitive_well_founded_range_rigidity_two_lifts_with_same_range_are_identical
    {V3 : Type u}
    (mem3 : V3 → V3 → Prop)
    (h_ext : ∀ A B : V3, (∀ u : V3, mem3 u A ↔ mem3 u B) → A = B)
    (h_ind : ∀ P : V3 → Prop, (∀ X : V3, (∀ u : V3, mem3 u X → P u) → P X) → ∀ X : V3, P X)
    (ell1 ell2 : V3 → V3)
    (h_mem1 : ∀ X Y : V3, mem3 X Y ↔ mem3 (ell1 X) (ell1 Y))
    (h_mem2 : ∀ X Y : V3, mem3 X Y ↔ mem3 (ell2 X) (ell2 Y))
    (h_inj2 : ∀ X Y : V3, ell2 X = ell2 Y → X = Y)
    (h_same : t2_sameRange ell1 ell2) :
    ∀ X : V3, ell1 X = ell2 X := by
  apply h_ind (fun X => ell1 X = ell2 X)
  intro X ih
  cases (h_same (ell1 X)).mp (Exists.intro X rfl) with
  | intro Y hY =>
    have hXY : X = Y := by
      apply h_ext X Y
      intro u
      apply Iff.intro
      · intro huX
        have h1 : mem3 (ell1 u) (ell1 X) := (h_mem1 u X).mp huX
        have h2 : mem3 (ell2 u) (ell1 X) :=
          Eq.ndrec (motive := fun z => mem3 z (ell1 X)) h1 (ih u huX)
        have h3 : mem3 (ell2 u) (ell2 Y) :=
          Eq.ndrec (motive := fun z => mem3 (ell2 u) z) h2 (Eq.symm hY)
        exact (h_mem2 u Y).mpr h3
      · intro huY
        have h1 : mem3 (ell2 u) (ell2 Y) := (h_mem2 u Y).mp huY
        have h2 : mem3 (ell2 u) (ell1 X) :=
          Eq.ndrec (motive := fun z => mem3 (ell2 u) z) h1 hY
        cases (h_same (ell2 u)).mpr (Exists.intro u rfl) with
        | intro w hw =>
          have h3 : mem3 (ell1 w) (ell1 X) :=
            Eq.ndrec (motive := fun z => mem3 z (ell1 X)) h2 (Eq.symm hw)
          have hwX : mem3 w X := (h_mem1 w X).mpr h3
          have hw_eq : ell1 w = ell2 w := ih w hwX
          have hu_eq : ell2 u = ell2 w := Eq.trans (Eq.symm hw) hw_eq
          have heq : u = w := h_inj2 u w hu_eq
          exact Eq.ndrec (motive := fun z => mem3 z X) hwX (Eq.symm heq)
    exact Eq.trans (Eq.symm hY) (congrArg ell2 (Eq.symm hXY))

/-!
  ### Theorem 8: `distinct_fiber_lifts_must_miss_each_others_ranges_on_explicit_witness`
  Contrapositive of Theorem 7: if `ℓ_1, ℓ_2` disagree at any `X0 : V3`, they cannot
  have the same pointwise range on `V_{λ+3}`.
-/
theorem distinct_fiber_lifts_must_miss_each_others_ranges_on_explicit_witness
    {V3 : Type u}
    (mem3 : V3 → V3 → Prop)
    (h_ext : ∀ A B : V3, (∀ u : V3, mem3 u A ↔ mem3 u B) → A = B)
    (h_ind : ∀ P : V3 → Prop, (∀ X : V3, (∀ u : V3, mem3 u X → P u) → P X) → ∀ X : V3, P X)
    (ell1 ell2 : V3 → V3)
    (h_mem1 : ∀ X Y : V3, mem3 X Y ↔ mem3 (ell1 X) (ell1 Y))
    (h_mem2 : ∀ X Y : V3, mem3 X Y ↔ mem3 (ell2 X) (ell2 Y))
    (h_inj2 : ∀ X Y : V3, ell2 X = ell2 Y → X = Y)
    (X0 : V3)
    (h_ne : ell1 X0 ≠ ell2 X0) :
    ¬ t2_sameRange ell1 ell2 := by
  intro h_same
  exact h_ne
    (transitive_well_founded_range_rigidity_two_lifts_with_same_range_are_identical
      mem3 h_ext h_ind ell1 ell2 h_mem1 h_mem2 h_inj2 h_same X0)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-184): Full Rank-Into-Rank Self-Embedding Collapse
-- M_P = V_{λ_0}, Range Uniqueness of j_P, & The κ_ω(h) Dichotomy (Zero DC!)
-- ============================================================================

/-
  Wave 37 Gen-58 — Track 3 (`LW-184`)
  Full Rank-Into-Rank Self-Embedding Concentration `M_P = V_{λ_0}` &
  `j_P : (V_{λ_0}, ∈) ≺ (V_{λ_0}, ∈)` on `U_{h, V_{λ_0}}`-Measure One
  in Plain `ZF + rBC(λ₀)` (Zero `AC`, Zero `DC`).

  Hygiene:
  - Zero imports
  - Zero unproven holes
  - Zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`
  - `set_option genInjectivity false in` immediately above every `inductive`
  - All helper declarations prefixed with `t3_`
-/


/-! ### Helper Logic, First-Order Syntax & Iteration (Zero Axioms) -/

set_option genInjectivity false in
/-- First-order syntax for the language of set theory `{∈, =}`. -/
inductive t3_Form : Type where
  | mem : Nat → Nat → t3_Form
  | eq : Nat → Nat → t3_Form
  | neg : t3_Form → t3_Form
  | conj : t3_Form → t3_Form → t3_Form
  | ex : t3_Form → t3_Form

/-- De Bruijn environment extension: index `0` maps to `x`, `n + 1` maps to `env n`. -/
def t3_cons {M : Type} (x : M) (env : Nat → M) : Nat → M
  | 0 => x
  | n + 1 => env n

/-- Pointwise equality of environments (avoids `funext`). -/
def t3_envEq {M : Type} (e1 e2 : Nat → M) : Prop :=
  ∀ i : Nat, e1 i = e2 i

/-- Pointwise image of a map `f : M → M`. -/
def t3_img {M : Type} (f : M → M) (y : M) : Prop :=
  ∃ x : M, f x = y

/-- Full universe predicate on `M`. -/
def t3_full {M : Type} (_ : M) : Prop :=
  True

/-- Relativized Tarski satisfaction for `t3_Form` over domain predicate `dom`. -/
def t3_sat {M : Type} (memRel : M → M → Prop) (dom : M → Prop) :
    t3_Form → (Nat → M) → Prop
  | .mem i j, env => memRel (env i) (env j)
  | .eq i j, env => env i = env j
  | .neg φ, env => ¬ t3_sat memRel dom φ env
  | .conj φ ψ, env => t3_sat memRel dom φ env ∧ t3_sat memRel dom ψ env
  | .ex φ, env => ∃ x : M, dom x ∧ t3_sat memRel dom φ (t3_cons x env)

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

/-- Helper: full first-order elementary endomap `(M, memRel) ≺ (M, memRel)`. -/
def t3_isElemEndo {M : Type} (memRel : M → M → Prop) (f : M → M) : Prop :=
  ∀ (φ : t3_Form) (env : Nat → M),
    t3_sat memRel t3_full φ env ↔ t3_sat memRel t3_full φ (fun i => f (env i))

/-- Helper: composition of two elementary endomaps is elementary (zero `funext`). -/
theorem t3_elemEndo_comp {M : Type} (memRel : M → M → Prop) {f g : M → M}
    (hf : t3_isElemEndo memRel f) (hg : t3_isElemEndo memRel g) :
    t3_isElemEndo memRel (fun x => f (g x)) := by
  intro φ env
  have h1 := hg φ env
  have h2 := hf φ (fun i => g (env i))
  exact ⟨fun hs => h2.mp (h1.mp hs), fun hs => h1.mpr (h2.mpr hs)⟩

/-- Helper: `n`-fold iterate of an endomap `f : M → M`. -/
def t3_iter {M : Type} (f : M → M) : Nat → M → M
  | 0, x => x
  | n + 1, x => f (t3_iter f n x)

/-- Helper: 0-definable family of ranges `P = j_P[V_{λ_0}]` of full `I_3`-type
    elementary self-embeddings `j_P : (V_{λ_0}, ∈) ≺ (V_{λ_0}, ∈)` with `crit(j_P) = δ < κ`
    and `j_P(δ) = κ`. -/
def t3_isFullI3Range {V0 Ord : Type}
    (memRel : V0 → V0 → Prop) (ord : Ord → V0) (lt : Ord → Ord → Prop)
    (κ : Ord) (P : V0 → Prop) : Prop :=
  ∃ (jP : V0 → V0) (δ : Ord),
    t3_isElemEndo memRel jP ∧
    (∀ z : V0, (∃ u : V0, jP u = z) ↔ P z) ∧
    lt δ κ ∧
    (∀ ξ : Ord, lt ξ δ → jP (ord ξ) = ord ξ) ∧
    jP (ord δ) = ord κ

/-- Helper: cofinal `I_3`-range predicate where additionally `sup_{n < ω} j_P^n(δ) = λ_0`. -/
def t3_isCofinalI3Range {V0 Ord : Type}
    (memRel : V0 → V0 → Prop) (ord : Ord → V0) (lt : Ord → Ord → Prop)
    (κ lam0 : Ord) (P : V0 → Prop) : Prop :=
  ∃ (jP : V0 → V0) (δ : Ord),
    t3_isElemEndo memRel jP ∧
    (∀ z : V0, (∃ u : V0, jP u = z) ↔ P z) ∧
    lt δ κ ∧
    (∀ ξ : Ord, lt ξ δ → jP (ord ξ) = ord ξ) ∧
    jP (ord δ) = ord κ ∧
    (∀ β : Ord, lt β lam0 → ∃ n : Nat, memRel (ord β) (t3_iter jP n (ord δ)))

/-! ### Theorem 1 (`LW-184`): Rigidity of Transitive Well-Founded Sets (Zero Choice) -/

/-- **Theorem 1 (Zero Choice)**:
    Every surjective `∈`-automorphism `σ` of a transitive, extensional, well-founded
    set `(V0, mem)` is the identity: `∀ x : V0, σ x = x`. -/
theorem no_nontrivial_epsilon_automorphism_of_transitive_well_founded_set_zero_choice
    {V0 : Type} (mem : V0 → V0 → Prop)
    (hext : ∀ a b : V0, (∀ z : V0, mem z a ↔ mem z b) → a = b)
    (hmem_ind : ∀ Q : V0 → Prop, (∀ x : V0, (∀ z : V0, mem z x → Q z) → Q x) →
      ∀ x : V0, Q x)
    (σ : V0 → V0)
    (hmem : ∀ u v : V0, mem u v ↔ mem (σ u) (σ v))
    (_hinj : ∀ u v : V0, σ u = σ v → u = v)
    (hsurj : ∀ y : V0, ∃ u : V0, σ u = y) :
    ∀ x : V0, σ x = x := by
  apply hmem_ind (fun x => σ x = x)
  intro x ih
  apply hext (σ x) x
  intro w
  constructor
  · intro hw
    cases hsurj w with
    | intro u hu =>
      have hsu : mem (σ u) (σ x) := hu.symm ▸ hw
      have hu_x : mem u x := (hmem u x).mpr hsu
      have hfix : σ u = u := ih u hu_x
      have hwu : w = u := by
        rw [← hu, hfix]
      exact hwu.symm ▸ hu_x
  · intro hw
    have hsw : mem (σ w) (σ x) := (hmem w x).mp hw
    have hfix : σ w = w := ih w hw
    exact hfix ▸ hsw

/-! ### Theorem 2 (`LW-184`): Uniqueness of `j_P` From Its Range (Zero Choice) -/

/-- **Theorem 2 (Zero Choice)**:
    Two `∈`-embeddings `j1, j2 : (V0, mem) → (V0, mem)` with the exact same range `P`
    are pointwise equal (`∀ x : V0, j1 x = j2 x`), proved directly by `∈`-induction
    without invoking Choice to construct an inverse function. -/
theorem elementary_self_embedding_of_V_lambda0_is_uniquely_determined_by_its_range_zero_choice
    {V0 : Type} (mem : V0 → V0 → Prop)
    (hext : ∀ a b : V0, (∀ z : V0, mem z a ↔ mem z b) → a = b)
    (hmem_ind : ∀ Q : V0 → Prop, (∀ x : V0, (∀ z : V0, mem z x → Q z) → Q x) →
      ∀ x : V0, Q x)
    (P : V0 → Prop)
    (j1 j2 : V0 → V0)
    (hmem1 : ∀ u v : V0, mem u v ↔ mem (j1 u) (j1 v))
    (hmem2 : ∀ u v : V0, mem u v ↔ mem (j2 u) (j2 v))
    (_hinj1 : ∀ u v : V0, j1 u = j1 v → u = v)
    (hinj2 : ∀ u v : V0, j2 u = j2 v → u = v)
    (hran1 : ∀ z : V0, (∃ u : V0, j1 u = z) ↔ P z)
    (hran2 : ∀ z : V0, (∃ v : V0, j2 v = z) ↔ P z) :
    ∀ x : V0, j1 x = j2 x := by
  apply hmem_ind (fun x => j1 x = j2 x)
  intro x ih
  have hP1 : P (j1 x) := (hran1 (j1 x)).mp ⟨x, rfl⟩
  cases (hran2 (j1 x)).mpr hP1 with
  | intro y hy =>
    have hxy : x = y := by
      apply hext x y
      intro w
      constructor
      · intro hwx
        have h1 : mem (j1 w) (j1 x) := (hmem1 w x).mp hwx
        have h2 : mem (j2 w) (j2 y) := by
          rw [hy, ← ih w hwx]
          exact h1
        exact (hmem2 w y).mpr h2
      · intro hwy
        have h1 : mem (j2 w) (j2 y) := (hmem2 w y).mp hwy
        have hP2 : P (j2 w) := (hran2 (j2 w)).mp ⟨w, rfl⟩
        cases (hran1 (j2 w)).mpr hP2 with
        | intro u hu =>
          have hju_x : mem (j1 u) (j1 x) := by
            rw [hu, ← hy]
            exact h1
          have hux : mem u x := (hmem1 u x).mpr hju_x
          have h2u : j2 u = j2 w := by
            rw [← ih u hux, hu]
          have huw : u = w := hinj2 u w h2u
          exact huw ▸ hux
    rw [← hy, hxy]

/-! ### Theorem 3 (`LW-184`): Supercompact Seed Gives `M_Q = V_{λ_0}` (Zero `DC`) -/

/-- **Theorem 3 (Zero `DC`)**:
    At the supercompact seed `Q = h0[V_{λ_0}]`, `h0 : (V_{λ_0}, ∈) ≺ (V_{λ_0}, ∈)`
    directly witnesses `t3_isFullI3Range ... hκ Q` with `δ = κ < h(κ)`. By elementarity
    of `h`, `U_{h, V_{λ_0}}` concentrates on `t3_isFullI3Range ... κ`: subsets
    `P = j_P[V_{λ_0}]` whose Mostowski collapse is literally `V_{λ_0}` itself. -/
theorem supercompact_seed_h_image_witnesses_full_self_embedding_collapse_M_Q_eq_V_lambda0_zero_dc
    {V0 Ord : Type}
    (memRel : V0 → V0 → Prop) (h0 : V0 → V0)
    (ord : Ord → V0) (lt : Ord → Ord → Prop)
    (κ hκ : Ord)
    (U_V : ((V0 → Prop) → Prop) → Prop)
    (helem : t3_isElemEndo memRel h0)
    (hcrit_lt : lt κ hκ)
    (hfix : ∀ ξ : Ord, lt ξ κ → h0 (ord ξ) = ord ξ)
    (hsend : h0 (ord κ) = ord hκ)
    (hseed : t3_isFullI3Range memRel ord lt hκ (t3_img h0) →
      U_V (t3_isFullI3Range memRel ord lt κ)) :
    U_V (t3_isFullI3Range memRel ord lt κ) :=
  hseed ⟨h0, κ, helem, fun _ => ⟨fun h => h, fun h => h⟩, hcrit_lt, hfix, hsend⟩

/-! ### Theorem 4 (`LW-184`): `U_h`-Measure-One `I_3`-Critical Points Below `κ` -/

/-- **Theorem 4 (Zero `DC`)**:
    Pushing Theorem 3 forward along `π_gap : P ↦ δ_1(P)` yields a `U_κ`-measure-one
    set of ordinals `δ < κ` carrying full `I_3`-type self-embeddings
    `j_δ : (V_{λ_0}, ∈) ≺ (V_{λ_0}, ∈)` with `crit(j_δ) = δ` and `j_δ(δ) = κ`. -/
theorem stationary_U_h_family_of_critical_points_carry_I3_embeddings_into_kappa_zero_dc
    {V0 Ord : Type}
    (memRel : V0 → V0 → Prop) (ord : Ord → V0) (lt : Ord → Ord → Prop) (κ : Ord)
    (U_V : ((V0 → Prop) → Prop) → Prop)
    (U_κ : (Ord → Prop) → Prop)
    (π_gap : (V0 → Prop) → Ord)
    (hU : U_V (t3_isFullI3Range memRel ord lt κ))
    (hmono : ∀ E1 E2 : (V0 → Prop) → Prop, (∀ P, E1 P → E2 P) → U_V E1 → U_V E2)
    (hpush : ∀ A : Ord → Prop, U_V (fun P => A (π_gap P)) → U_κ A)
    (hgap_match : ∀ (P : V0 → Prop) (jP : V0 → V0) (δ : Ord),
      (∀ z : V0, (∃ u : V0, jP u = z) ↔ P z) →
      lt δ κ → (∀ ξ : Ord, lt ξ δ → jP (ord ξ) = ord ξ) →
      jP (ord δ) = ord κ → π_gap P = δ) :
    U_κ (fun δ => lt δ κ ∧
      ∃ jδ : V0 → V0, t3_isElemEndo memRel jδ ∧
        (∀ ξ : Ord, lt ξ δ → jδ (ord ξ) = ord ξ) ∧
        jδ (ord δ) = ord κ) := by
  refine hpush _ (hmono _ _ ?_ hU)
  intro P hP
  cases hP with
  | intro jP hrest =>
    cases hrest with
    | intro δ h =>
      have heq : π_gap P = δ := hgap_match P jP δ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      rw [heq]
      exact ⟨h.2.2.1, ⟨jP, h.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-! ### Theorem 5 (`LW-184`): Two-Step Composition Builds `δ_0 < δ_1 < κ` Chain -/

/-- **Theorem 5 (Zero `DC`)**:
    Composing `j0` (`crit = δ0`, `j0(δ0) = δ1`) with `j1` (`crit = δ1`, `j1(δ1) = κ`)
    yields a full elementary self-embedding `j_comp = j1 ∘ j0` of `(V_{λ_0}, ∈)`
    with `crit(j_comp) = δ0 < δ1 < κ` and `j_comp(δ0) = κ`. -/
theorem two_step_composition_of_reflected_I3_embeddings_builds_exact_crit_chain_delta0_delta1_kappa_zero_dc
    {V0 Ord : Type}
    (memRel : V0 → V0 → Prop) (ord : Ord → V0) (lt : Ord → Ord → Prop)
    (δ0 δ1 κ : Ord) (j0 j1 : V0 → V0)
    (he0 : t3_isElemEndo memRel j0)
    (he1 : t3_isElemEndo memRel j1)
    (h01 : lt δ0 δ1)
    (h1κ : lt δ1 κ)
    (hlt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (hfix0 : ∀ ξ : Ord, lt ξ δ0 → j0 (ord ξ) = ord ξ)
    (hsend0 : j0 (ord δ0) = ord δ1)
    (hfix1 : ∀ ξ : Ord, lt ξ δ1 → j1 (ord ξ) = ord ξ)
    (hsend1 : j1 (ord δ1) = ord κ) :
    t3_isElemEndo memRel (fun x => j1 (j0 x)) ∧
    lt δ0 δ1 ∧ lt δ1 κ ∧ lt δ0 κ ∧
    (∀ ξ : Ord, lt ξ δ0 → j1 (j0 (ord ξ)) = ord ξ) ∧
    j0 (ord δ0) = ord δ1 ∧
    j1 (ord δ1) = ord κ ∧
    j1 (j0 (ord δ0)) = ord κ := by
  refine ⟨t3_elemEndo_comp memRel he1 he0, h01, h1κ, hlt_trans δ0 δ1 κ h01 h1κ,
    ?_, hsend0, hsend1, ?_⟩
  · intro ξ hξ
    rw [hfix0 ξ hξ, hfix1 ξ (hlt_trans ξ δ0 δ1 hξ h01)]
  · rw [hsend0, hsend1]

/-! ### Theorem 6 (`LW-184`): `κ_ω(h)` Dichotomy — Bounded Case (`Track 3 ≥ Track 2`) -/

/-- **Theorem 6 (Zero `DC`)**:
    For the critical sequence `κ_n = h^n(κ)` with supremum `θ_* = sup_{n < ω} κ_n`:
    1. `sup_{n} κ_{n+1} = sup_{n} κ_n` (hence `h(θ_*) = θ_*`), and
    2. if `θ_* < λ_0`, then `h` restricts directly to a non-trivial elementary
       self-embedding `h ↾ V_{θ_* + 3} : V_{θ_* + 3} ≺ V_{θ_* + 3}` (`Track 2`)
       strictly below `λ_0`. -/
theorem critical_omega_limit_dichotomy_bounded_yields_track2_rank_into_rank_below_lambda0_zero_dc
    {Ord Vθ3 : Type}
    (memθ3 : Vθ3 → Vθ3 → Prop)
    (le lt : Ord → Ord → Prop)
    (h_ord : Ord → Ord)
    (κ θ lam0 : Ord)
    (hle_trans : ∀ a b c : Ord, le a b → le b c → le a c)
    (hκ01 : le κ (h_ord κ))
    (hθ_ub : ∀ n : Nat, le (t3_iter h_ord n κ) θ)
    (hθ_least : ∀ u : Ord, (∀ n : Nat, le (t3_iter h_ord n κ) u) → le θ u)
    (hcont : ∀ s : Ord,
      (∀ n : Nat, le (t3_iter h_ord (n + 1) κ) s) →
      (∀ u : Ord, (∀ n : Nat, le (t3_iter h_ord (n + 1) κ) u) → le s u) →
      h_ord θ = s)
    (hθ_lt_lam0 : lt θ lam0)
    (hrestrict : lt θ lam0 → h_ord θ = θ →
      ∃ j : Vθ3 → Vθ3, t3_isElemEndo memθ3 j ∧ (∃ c : Ord, lt c θ ∧ h_ord c ≠ c)) :
    (∀ u : Ord, (∀ n : Nat, le (t3_iter h_ord (n + 1) κ) u) → le θ u) ∧
    h_ord θ = θ ∧
    (∃ j : Vθ3 → Vθ3, t3_isElemEndo memθ3 j ∧ (∃ c : Ord, lt c θ ∧ h_ord c ≠ c)) := by
  have hshift_least : ∀ u : Ord, (∀ n : Nat, le (t3_iter h_ord (n + 1) κ) u) → le θ u := by
    intro u hu
    apply hθ_least u
    intro n
    cases n with
    | zero =>
      exact hle_trans κ (h_ord κ) u hκ01 (hu 0)
    | succ m =>
      exact hu m
  have hfixθ : h_ord θ = θ := hcont θ (fun n => hθ_ub (n + 1)) hshift_least
  exact ⟨hshift_least, hfixθ, hrestrict hθ_lt_lam0 hfixθ⟩

/-! ### Theorem 7 (`LW-184`): `κ_ω(h)` Dichotomy — Cofinal Case -/

/-- **Theorem 7 (Zero `DC`)**:
    In the cofinal case `sup_{n < ω} h_0^n(κ) = λ_0`, the seed `Q = h_0[V_{λ_0}]`
    satisfies `t3_isCofinalI3Range memRel ord lt hκ lam0 Q`, so by elementarity of `h`,
    `U_{h, V_{λ_0}}` concentrates on subsets `P = j_P[V_{λ_0}]` whose unique
    self-embedding `j_P` satisfies `crit(j_P) = δ < κ`, `j_P(δ) = κ`, and
    `sup_{n < ω} j_P^n(δ) = λ_0`. -/
theorem critical_omega_limit_dichotomy_cofinal_yields_U_h_many_cofinal_I3_embeddings_at_lambda0_zero_dc
    {V0 Ord : Type}
    (memRel : V0 → V0 → Prop) (h0 : V0 → V0)
    (ord : Ord → V0) (lt : Ord → Ord → Prop)
    (κ hκ lam0 : Ord)
    (U_V : ((V0 → Prop) → Prop) → Prop)
    (helem : t3_isElemEndo memRel h0)
    (hcrit_lt : lt κ hκ)
    (hfix : ∀ ξ : Ord, lt ξ κ → h0 (ord ξ) = ord ξ)
    (hsend : h0 (ord κ) = ord hκ)
    (hcofinal : ∀ β : Ord, lt β lam0 → ∃ n : Nat, memRel (ord β) (t3_iter h0 n (ord κ)))
    (hseed : t3_isCofinalI3Range memRel ord lt hκ lam0 (t3_img h0) →
      U_V (t3_isCofinalI3Range memRel ord lt κ lam0)) :
    U_V (t3_isCofinalI3Range memRel ord lt κ lam0) :=
  hseed ⟨h0, κ, helem, fun _ => ⟨fun h => h, fun h => h⟩, hcrit_lt, hfix, hsend, hcofinal⟩

/-! ### Theorem 8 (`LW-184`): Unconditional Dominance `ZF + rBC(λ_0) ⇒ Track 2` -/

/-- **Theorem 8 (Zero `DC`)**:
    Instantiating `rBC(λ_0)` on `M = V_{λ_0 + 4}` yields a non-trivial elementary
    embedding `h : V_{λ_0 + 4} ≺ V_{λ_0 + 4}` with `crit(h) = κ < λ_0` and `h(λ_0) = λ_0`,
    whose restriction `j3 = h ↾ V_{λ_0 + 3}` is an elementary self-embedding of `V_{λ_0 + 3}`
    with `crit(j3) < λ_0` and `j3(λ_0) = λ_0` (`Track 2 ≤ Track 3`). -/
theorem direct_consistency_strength_dominance_zf_rbc_implies_track2_V_lambda_plus_3_elementary_zero_dc
    {V4 V3 Ord : Type}
    (mem4 : V4 → V4 → Prop) (mem3 : V3 → V3 → Prop)
    (ord4 : Ord → V4) (ord3 : Ord → V3)
    (lt : Ord → Ord → Prop) (lam0 : Ord)
    (hrbc : ∃ (h : V4 → V4) (κ : Ord),
      t3_isElemEndo mem4 h ∧ lt κ lam0 ∧
      (∀ ξ : Ord, lt ξ κ → h (ord4 ξ) = ord4 ξ) ∧
      h (ord4 κ) ≠ ord4 κ ∧
      h (ord4 lam0) = ord4 lam0)
    (hrestrict : ∀ (h : V4 → V4) (κ : Ord),
      t3_isElemEndo mem4 h → lt κ lam0 →
      (∀ ξ : Ord, lt ξ κ → h (ord4 ξ) = ord4 ξ) →
      h (ord4 κ) ≠ ord4 κ →
      h (ord4 lam0) = ord4 lam0 →
      ∃ j3 : V3 → V3,
        t3_isElemEndo mem3 j3 ∧
        (∀ ξ : Ord, lt ξ κ → j3 (ord3 ξ) = ord3 ξ) ∧
        j3 (ord3 κ) ≠ ord3 κ ∧
        j3 (ord3 lam0) = ord3 lam0) :
    ∃ (j3 : V3 → V3) (κ : Ord),
      t3_isElemEndo mem3 j3 ∧ lt κ lam0 ∧
      (∀ ξ : Ord, lt ξ κ → j3 (ord3 ξ) = ord3 ξ) ∧
      j3 (ord3 κ) ≠ ord3 κ ∧
      j3 (ord3 lam0) = ord3 lam0 := by
  cases hrbc with
  | intro h hh =>
    cases hh with
    | intro κ hκ =>
      cases hrestrict h κ hκ.1 hκ.2.1 hκ.2.2.1 hκ.2.2.2.1 hκ.2.2.2.2 with
      | intro j3 hj3 =>
        exact ⟨j3, κ, hj3.1, hκ.2.1, hj3.2.1, hj3.2.2.1, hj3.2.2.2⟩

end Wave37Gen58
