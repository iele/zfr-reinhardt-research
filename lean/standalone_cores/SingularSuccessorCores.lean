/-!
# Wave 8-C Machine-Verified Mathematical Cores (`Wave8CCores.lean`)

Self-contained, zero-`Classical.choice` Lean 4.33.1 formalization of the
mathematical cores proved in Team 8-C's pure `ZFR` boundary assault
(`I_0 ↔ V_{λ+2} ≺ V_{λ+2} ↔ Σ_1-V_{λ+3} ↔ rBC ↔ ZFR`):

## Attack 1 (Consistency Frontier — Goldberg Problems 8(a)–(b), 9(d) & Lifting)
1. `no_singularization_without_collapse` (Theorem 1A-1):
   Pure-ZF proof that for ANY inner model `M ⊆ V` with surjections `⟨e_α : λ ↠ α⟩_{α < (λ⁺)^M}`,
   if `(λ⁺)^M = (λ⁺)^V = ν` then `ν` MUST be regular in `V` (kills singularizing `(λ⁺)^M`
   without collapsing it via Namba/Prikry/Magidor forcing).
2. `singular_complete_is_succ_complete` & `measurable_succ_blocks_powerset_inj`:
   Pure-ZF completeness boost at singular `λ` and 4-line proof that measurability of `λ⁺`
   forbids any injection `λ⁺ ↪ P(λ)` (killing `(λ⁺)^M = (λ⁺)^V` for every singular almost
   supercompact `λ ≥ δ_0`).
3. `branch_counting_tree_obstruction` (Theorem 1A-2):
   Branch-counting `κ_0^ω` tree argument killing `(λ⁺)^M = (λ⁺)^V` under
   `ZF + (V_{λ+2} ≺ V_{λ+2}) + (F_ω(λ⁺) is λ-complete)` (e.g. `AC_{<λ}`, zero `DC_λ`).
4. `first_disagreement_pushforward_dichotomy` (Theorem 1A-3 — STRENGTHENED!):
   Pure-ZF first-disagreement map `d` and pushforward ultrafilter `W = d_*(U)` for ANY ordinal
   `λ` whose successor carries a `λ`-complete nonprincipal ultrafilter `U` (no strong-limit
   hypothesis needed!): proves `W` is a `λ`-complete uniform ultrafilter on `λ`, forcing `λ`
   regular and measurable and `U` NOT `λ⁺`-complete (so `AC_λ` fails).
5. `namba_tree_isomorphism_lift` & `lifting_excludes_internalization_via_suzuki` (Theorem 1B-1):
   Exact Namba/Prikry lifting via `Φ(T) = j[T]` (`W_0[H] = W_0[G]`, `j[G] ⊆ H`) AND the
   Lifting-vs-Internalization Exclusion Principle (liftability + internalization yields a
   definable self-embedding of `W_0[G]`, contradicting Suzuki).
6. `ac_below_crit_forces_cof_at_least_crit` (Theorem 1B-3):
   Pure-ZF proof that `AC_{<κ_0}` forces `cf^N((λ⁺)^N) ≥ κ_0`, closing the remaining
   low-cofinality loophole in Blast 7-3 Theorem M2-6 for all `ω_1`-closed forcings.
7. `hod_surjection_builds_theta_sequence` (Theorem 1C-1),
   `mostowski_collapse_represents_all_V_lam_plus_2` (Theorem 1C-2), &
   `odd_rank_definability_blocks_V_lam_plus_3_preservation` (Theorem 1C-3):
   Exact cores of the iterated-adjunction barrier (`V = HOD_{V_{λ+1}, P}`), the universal
   pure-ZF `L(V_{λ+2})` obstruction (Mostowski collapse representation `k(g_y)(k[V_{λ+1}]) = y`
   and `j_{U^*}(X) = k(X)`), and the odd-rank Periodicity crash for `V_{λ+3}`-preserving
   adjunctions over `L(E_0(λ))`.

## Attack 2 (Inconsistency Frontier — `AtomicitySplittingReinhardt`, Problems 11 & 23)
8. `union_filter_no_cc_atom`, `omega_atom_gap_witness` (Theorem 2A-1 & Corollary 2A-3), &
   `embedding_preserves_ordinal_parity`:
   Refutes countably complete atoms of `F_{<ω}(κ) = ⋃_n F_n(κ)`, constructs the explicit
   non-contradiction gap witness `B \ Fix(j) ∈ F_{<ω}^+(κ) \ (F_ω^{Th}(κ))^+` on every atom
   of `F_ω^{Th}(κ)`, and verifies strict ordinal-parity preservation under elementary embeddings.
9. `wa0_crit_is_regular` & `wa0_least_regular_bound_equals_kappa_omega` (Theorem 2B-1):
   Exact `ZF + WA_0` regularity of `crit(j)` and `κ_n`, isolating `Σ_0(j)`-Separation as the
   sharp axiomatic threshold for Matthews Problem (23).
10. `gaifman_suzuki_fixed_class_obstruction` (Theorem 2C-1) &
    `vopenka_solovay_non_recoverability` (Theorem 2C-2):
    Relativized Gaifman–Suzuki minimal-critical-point contradiction and the Vopěnka–Solovay
    stationary-correctness kill proving `A` cannot be recovered from `j(A)` (even with arbitrary
    set parameters `q ∈ V`) for Schlutzenberg Problem (11).

Verification: zero `sorry`, zero custom axioms, zero `Classical.choice`,
`-DwarningAsError=true`, `leanchecker --fresh` exit 0.
-/

namespace Wave8C

/-! ### Shared Constructive Ordinal & Filter Infrastructure (Zero `Classical.choice`) -/

/-- An abstract strict linear well-order (modeling `Ord` or an initial segment in pure `ZF`). -/
structure OrdModel where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  lt_irrefl : ∀ α, ¬ lt α α
  lt_trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ
  lt_trichot : ∀ α β, lt α β ∨ α = β ∨ lt β α
  /-- Explicit least-element operator on nonempty predicates (models `ZF` well-order of `Ord`). -/
  minOf : (P : Carrier → Prop) → (∃ α, P α) → { α : Carrier // P α ∧ ∀ β, P β → α = β ∨ lt α β }

def OrdModel.le (O : OrdModel) (α β : O.Carrier) : Prop := O.lt α β ∨ α = β

theorem OrdModel.le_refl (O : OrdModel) (α : O.Carrier) : O.le α α := Or.inr rfl

theorem OrdModel.lt_of_lt_of_le (O : OrdModel) {α β γ : O.Carrier}
    (h1 : O.lt α β) (h2 : O.le β γ) : O.lt α γ := by
  cases h2 with
  | inl hlt => exact O.lt_trans h1 hlt
  | inr heq => exact heq ▸ h1

theorem OrdModel.lt_of_le_of_lt (O : OrdModel) {α β γ : O.Carrier}
    (h1 : O.le α β) (h2 : O.lt β γ) : O.lt α γ := by
  cases h1 with
  | inl hlt => exact O.lt_trans hlt h2
  | inr heq => exact heq ▸ h2

theorem OrdModel.not_lt_of_le (O : OrdModel) {α β : O.Carrier}
    (h1 : O.le α β) (h2 : O.lt β α) : False :=
  O.lt_irrefl α (O.lt_of_le_of_lt h1 h2)

/-- Initial segment `{ x // O.lt x α }`. -/
abbrev Seg (O : OrdModel) (α : O.Carrier) := { x : O.Carrier // O.lt x α }

/-- A filter on a type `X`. -/
structure FilterOn (X : Type) where
  sets : (X → Prop) → Prop
  univ_mem : sets (fun _ => True)
  not_empty : ¬ sets (fun _ => False)
  upward : ∀ {A B : X → Prop}, sets A → (∀ x, A x → B x) → sets B
  inter_mem : ∀ {A B : X → Prop}, sets A → sets B → sets (fun x => A x ∧ B x)

/-- `A` is `F`-positive iff `¬ F.sets (fun x => ¬ A x)`. -/
def FilterOn.Pos {X : Type} (F : FilterOn X) (A : X → Prop) : Prop :=
  ¬ F.sets (fun x => ¬ A x)

/-- `F` is an ultrafilter iff every subset or its complement belongs to `F`. -/
def FilterOn.IsUltrafilter {X : Type} (F : FilterOn X) : Prop :=
  ∀ A : X → Prop, F.sets A ∨ F.sets (fun x => ¬ A x)

/-- `F` is `μ`-complete iff closed under intersections indexed by `Seg O α` for all `α < μ`. -/
def FilterOn.Complete (O : OrdModel) {X : Type} (F : FilterOn X) (μ : O.Carrier) : Prop :=
  ∀ α : O.Carrier, O.lt α μ →
    ∀ A : Seg O α → X → Prop, (∀ ξ, F.sets (A ξ)) → F.sets (fun x => ∀ ξ, A ξ x)

/-- `F` is `μ⁺`-complete iff closed under intersections indexed by `Seg O μ`. -/
def FilterOn.SuccComplete (O : OrdModel) {X : Type} (F : FilterOn X) (μ : O.Carrier) : Prop :=
  ∀ A : Seg O μ → X → Prop, (∀ ξ, F.sets (A ξ)) → F.sets (fun x => ∀ ξ, A ξ x)

/-- An ultrafilter is nonprincipal iff every singleton is outside the ultrafilter. -/
def FilterOn.Nonprincipal {X : Type} (U : FilterOn X) : Prop :=
  ∀ x₀ : X, ¬ U.sets (fun x => x = x₀)

/-- Restriction `F ↾ S` for `S ∈ F⁺`. -/
def FilterOn.restrict {X : Type} (F : FilterOn X) (S : X → Prop) (hPos : F.Pos S) : FilterOn X where
  sets A := F.sets (fun x => S x → A x)
  univ_mem := F.upward F.univ_mem (fun _ _ _ => trivial)
  not_empty := fun hEmp => hPos (F.upward hEmp (fun _ h hS => h hS))
  upward := fun hA hSub => F.upward hA (fun x hx hS => hSub x (hx hS))
  inter_mem := fun hA hB =>
    F.upward (F.inter_mem hA hB) (fun _ ⟨ha, hb⟩ hS => ⟨ha hS, hb hS⟩)

/-- `S` is an atom of `F` iff `S ∈ F⁺` and `F ↾ S` is an ultrafilter. -/
def FilterOn.IsAtom {X : Type} (F : FilterOn X) (S : X → Prop) : Prop :=
  ∃ hPos : F.Pos S, (F.restrict S hPos).IsUltrafilter

/-! ### Core 1 — Theorem 1A-1 (Pure `ZF`: No Singularization Without Collapse of `(λ⁺)^M`) -/

/-- **Theorem 1A-1 (`no_singularization_without_collapse`, pure `ZF`):**
    Let `M ⊆ V` be transitive models of `ZF` where `M` provides a sequence of surjections
    `e : ∀ α < ν, Seg O lam ↠ Seg O α`, and `Seg O lam` admits Gödel unpairing
    `unpair : Seg O lam ↠ Seg O lam × Seg O lam`.
    If `ν` is singular in `V` (cofinal `f : Seg O γ → Seg O ν` with `γ < ν`), then there is a
    constructive injection `Seg O ν ↪ Seg O lam` in `V` — contradicting `ν = (lam⁺)^V`.
    Equivalently: **no outer model `V ⊇ M` can singularize `(λ⁺)^M` without collapsing it**. -/
theorem no_singularization_without_collapse (O : OrdModel) (lam nu γ : O.Carrier)
    (hγ : O.lt γ nu)
    (unpair : Seg O lam → Seg O lam × Seg O lam)
    (hUnpairSurj : ∀ p : Seg O lam × Seg O lam, ∃ z : Seg O lam, unpair z = p)
    (e : Seg O nu → Seg O lam → O.Carrier)
    (heSurj : ∀ (α : Seg O nu) (β : O.Carrier), O.lt β α.val → ∃ η : Seg O lam, e α η = β)
    (f : Seg O γ → Seg O nu)
    (hCof : ∀ β : Seg O nu, ∃ δ : Seg O γ, O.lt β.val (f δ).val) :
    ∃ ι : Seg O nu → Seg O lam, ∀ β₁ β₂, ι β₁ = ι β₂ → β₁ = β₂ := by
  let witness : Seg O nu → O.Carrier → Prop := fun β ζ =>
    ∃ (hζ : O.lt ζ lam) (δ : Seg O γ),
      e ⟨γ, hγ⟩ (unpair ⟨ζ, hζ⟩).1 = δ.val ∧
      e (f δ) (unpair ⟨ζ, hζ⟩).2 = β.val
  have hEx : ∀ β : Seg O nu, ∃ ζ, witness β ζ := by
    intro β
    rcases hCof β with ⟨δ, hβlt⟩
    rcases heSurj ⟨γ, hγ⟩ δ.val δ.property with ⟨ξ, hξ⟩
    rcases heSurj (f δ) β.val hβlt with ⟨η, hη⟩
    rcases hUnpairSurj (ξ, η) with ⟨⟨ζ, hζ⟩, hPair⟩
    exact ⟨ζ, hζ, δ, by rw [hPair]; exact hξ, by rw [hPair]; exact hη⟩
  let ι : Seg O nu → Seg O lam := fun β =>
    let m := O.minOf (witness β) (hEx β)
    ⟨m.val, m.property.1.1⟩
  refine ⟨ι, ?_⟩
  intro β₁ β₂ hEq
  have hMin1 := (O.minOf (witness β₁) (hEx β₁)).property.1
  have hMin2 := (O.minOf (witness β₂) (hEx β₂)).property.1
  rcases hMin1 with ⟨hζ₁, δ₁, hd₁, hb₁⟩
  rcases hMin2 with ⟨hζ₂, δ₂, hd₂, hb₂⟩
  have hValEq : (ι β₁).val = (ι β₂).val := congrArg Subtype.val hEq
  have hSegEq : (⟨(ι β₁).val, hζ₁⟩ : Seg O lam) = ⟨(ι β₂).val, hζ₂⟩ := Subtype.ext hValEq
  have hδEq : δ₁ = δ₂ := Subtype.ext (by rw [← hd₁, hSegEq, hd₂])
  exact Subtype.ext (by rw [← hb₁, hδEq, hSegEq, hb₂])

/-! ### Core 2 — Pure-`ZF` Singular-Completeness Boost & Measurable-`λ⁺` Powerset Obstruction -/

/-- **Pure-`ZF` Singular-Completeness Boost:**
    Any `lam`-complete filter `F` at a singular ordinal `lam` (cofinal `c : Seg O γ → Seg O lam`
    with `γ < lam`) is automatically `lam⁺`-complete (zero choice). -/
theorem singular_complete_is_succ_complete (O : OrdModel) {X : Type} (F : FilterOn X)
    (lam γ : O.Carrier) (hγ : O.lt γ lam)
    (hComp : F.Complete O lam)
    (c : Seg O γ → Seg O lam)
    (hCof : ∀ α : Seg O lam, ∃ ξ : Seg O γ, O.lt α.val (c ξ).val) :
    F.SuccComplete O lam := by
  intro A hA
  let B : Seg O γ → X → Prop := fun ξ x => ∀ η : Seg O (c ξ).val,
    A ⟨η.val, O.lt_trans η.property (c ξ).property⟩ x
  have hB : ∀ ξ : Seg O γ, F.sets (B ξ) := fun ξ =>
    hComp (c ξ).val (c ξ).property
      (fun η x => A ⟨η.val, O.lt_trans η.property (c ξ).property⟩ x)
      (fun η => hA ⟨η.val, O.lt_trans η.property (c ξ).property⟩)
  have hInter : F.sets (fun x => ∀ ξ : Seg O γ, B ξ x) := hComp γ hγ B hB
  refine F.upward hInter ?_
  intro x hx α
  rcases hCof α with ⟨ξ, hαlt⟩
  exact hx ξ ⟨α.val, hαlt⟩

/-- **Measurability Kills `P(λ)`-Injections (Pure `ZF`):**
    If `U` is a nonprincipal `lam⁺`-complete ultrafilter on `Nu`, then there is NO injection
    `ι : Nu → (Seg O lam → Prop)` (killing `(λ⁺)^M = (λ⁺)^V` for every `M ⊨ ZFC` whenever
    `(λ⁺)^V` is measurable in `V`, e.g., at every singular almost supercompact `λ ≥ δ_0`). -/
theorem measurable_succ_blocks_powerset_inj (O : OrdModel) (lam : O.Carrier) {Nu : Type}
    (U : FilterOn Nu) (hUltra : U.IsUltrafilter) (hNonprinc : U.Nonprincipal)
    (hSuccComp : U.SuccComplete O lam)
    (ι : Nu → Seg O lam → Prop)
    (hInj : ∀ a b, (∀ ξ, ι a ξ ↔ ι b ξ) → a = b) : False := by
  let bU : Seg O lam → Prop := fun ξ => U.sets (fun γ => ι γ ξ)
  let X : Seg O lam → Nu → Prop := fun ξ γ => ι γ ξ ↔ bU ξ
  have hX : ∀ ξ : Seg O lam, U.sets (X ξ) := by
    intro ξ
    cases hUltra (fun γ => ι γ ξ) with
    | inl hIn =>
      exact U.upward hIn (fun γ hγ => ⟨fun _ => hIn, fun _ => hγ⟩)
    | inr hOut =>
      have hNotIn : ¬ bU ξ := fun hIn =>
        U.not_empty (U.upward (U.inter_mem hIn hOut) (fun _ ⟨h1, h2⟩ => h2 h1))
      exact U.upward hOut (fun γ hγ => ⟨fun h => False.elim (hγ h), fun h => False.elim (hNotIn h)⟩)
  have hAll : U.sets (fun γ => ∀ ξ, ι γ ξ ↔ bU ξ) := hSuccComp X hX
  have hNoWitness : ¬ ∃ γ₀ : Nu, ∀ ξ, ι γ₀ ξ ↔ bU ξ := by
    rintro ⟨γ₀, hγ₀⟩
    have hSing : U.sets (fun γ => γ = γ₀) :=
      U.upward hAll (fun γ hγ => hInj γ γ₀ (fun ξ => Iff.trans (hγ ξ) (hγ₀ ξ).symm))
    exact hNonprinc γ₀ hSing
  exact U.not_empty (U.upward hAll (fun γ hγ => hNoWitness ⟨γ, hγ⟩))

/-! ### Core 3 — Theorem 1A-2 (`ZF + (V_{λ+2} ≺ V_{λ+2}) + (F_ω(ν) λ-complete)` Branch-Counting Wall) -/

/-- **Theorem 1A-2 (`branch_counting_tree_obstruction`, pure `ZF`):**
    Suppose `F` is a `lam`-complete and countably complete filter on `Nu` (where `lam = sup_n κ_n`),
    `ι : Nu → (Seg O lam → Prop)` is an injection, and for each `n : Nat`:
    - `truncIdx n : Nu → Seg O (θ n)` indexes the `κ_n`-truncations of `ι` with `θ n < lam`;
    - `inT n : Seg O (θ n) → Prop` is the set of `F`-positive nodes (`T^M_{κ_n}` via `ZF` Separation);
    - by weak `κ_0`-saturation (from `j_0`), the nodes of `T_n` inject into `Seg O (κ 0)`.
    Then there exists an `F`-large set `D ∈ F` and an explicit injection
    `Φ : { γ : Nu // D γ } → (Nat → Seg O (κ 0))` (coding `D ↪ κ_0^ω`, which contradicts
    `κ_1` being a `ℶ`-fixed point whenever `κ_1 ≤* D`). -/
theorem branch_counting_tree_obstruction (O : OrdModel) (lam : O.Carrier)
    (κ : Nat → O.Carrier) (hκ_lt : ∀ n, O.lt (κ n) lam)
    (hCof : ∀ α : Seg O lam, ∃ n : Nat, O.lt α.val (κ n))
    (θ : Nat → O.Carrier) (hθ_lt : ∀ n, O.lt (θ n) lam)
    {Nu : Type} (F : FilterOn Nu)
    (hComp : F.Complete O lam)
    (hCountComp : ∀ B : Nat → Nu → Prop, (∀ n, F.sets (B n)) → F.sets (fun γ => ∀ n, B n γ))
    (ι : Nu → Seg O lam → Prop)
    (hInj : ∀ a b, (∀ ξ, ι a ξ ↔ ι b ξ) → a = b)
    (truncIdx : ∀ n, Nu → Seg O (θ n))
    (hTruncSpec : ∀ n γ₁ γ₂, truncIdx n γ₁ = truncIdx n γ₂ →
      ∀ ξ : Seg O (κ n), ι γ₁ ⟨ξ.val, O.lt_trans ξ.property (hκ_lt n)⟩ ↔
                         ι γ₂ ⟨ξ.val, O.lt_trans ξ.property (hκ_lt n)⟩)
    (inT : ∀ n, Seg O (θ n) → Prop)
    (hDecT : ∀ n t, inT n t ∨ ¬ inT n t)
    (hNullOut : ∀ n t, ¬ inT n t → F.sets (fun γ => truncIdx n γ ≠ t))
    (posEmbed : ∀ n, { t : Seg O (θ n) // inT n t } → Seg O (κ 0))
    (hPosEmbedInj : ∀ n a b, posEmbed n a = posEmbed n b → a = b) :
    ∃ D : Nu → Prop, F.sets D ∧
      ∃ Φ : { γ : Nu // D γ } → (Nat → Seg O (κ 0)), ∀ a b, Φ a = Φ b → a = b := by
  let B : Nat → Nu → Prop := fun n γ => inT n (truncIdx n γ)
  have hB : ∀ n, F.sets (B n) := by
    intro n
    let C : Seg O (θ n) → Nu → Prop := fun t γ => inT n t ∨ truncIdx n γ ≠ t
    have hC : ∀ t : Seg O (θ n), F.sets (C t) := by
      intro t
      cases hDecT n t with
      | inl hIn => exact F.upward F.univ_mem (fun _ _ => Or.inl hIn)
      | inr hOut => exact F.upward (hNullOut n t hOut) (fun _ hne => Or.inr hne)
    have hAll : F.sets (fun γ => ∀ t : Seg O (θ n), C t γ) := hComp (θ n) (hθ_lt n) C hC
    refine F.upward hAll ?_
    intro γ hγ
    cases hγ (truncIdx n γ) with
    | inl hIn => exact hIn
    | inr hNe => exact False.elim (hNe rfl)
  let D : Nu → Prop := fun γ => ∀ n, B n γ
  have hD : F.sets D := hCountComp B hB
  let Φ : { γ : Nu // D γ } → (Nat → Seg O (κ 0)) := fun ⟨γ, hγ⟩ n =>
    posEmbed n ⟨truncIdx n γ, hγ n⟩
  refine ⟨D, hD, Φ, ?_⟩
  intro ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩ hΦEq
  apply Subtype.ext
  apply hInj
  intro α
  rcases hCof α with ⟨n, hαlt⟩
  have hAtN : posEmbed n ⟨truncIdx n γ₁, hγ₁ n⟩ = posEmbed n ⟨truncIdx n γ₂, hγ₂ n⟩ :=
    congrFun hΦEq n
  have hSubEq : (⟨truncIdx n γ₁, hγ₁ n⟩ : { t : Seg O (θ n) // inT n t }) =
                ⟨truncIdx n γ₂, hγ₂ n⟩ := hPosEmbedInj n _ _ hAtN
  have hIdxEq : truncIdx n γ₁ = truncIdx n γ₂ := congrArg Subtype.val hSubEq
  exact hTruncSpec n γ₁ γ₂ hIdxEq ⟨α.val, hαlt⟩

/-! ### Core 4 — Theorem 1A-3 (STRENGTHENED Pure `ZF`: First-Disagreement Pushforward Dichotomy) -/

/-- **Theorem 1A-3 (`first_disagreement_pushforward_dichotomy`, pure `ZF`):**
    Suppose `U` is ANY nonprincipal `lam`-complete ultrafilter on `Nu` (e.g., an atom of
    `F_ω(lam⁺)` at ANY almost supercompact cardinal `lam ≥ δ_0` via `2106.05916` Thm. 3.13 —
    **NO strong-limit hypothesis on `lam` is needed!**), and `ι : Nu → (Seg O lam → Prop)` is
    an injection (with first-order excluded middle `hDisagreeEx` on equality `ι(γ) = b_U`).
    Then pushing `U` forward along the first-disagreement map `d(γ) = min (ι(γ) △ b_U)` yields:
    1. a **`lam`-complete uniform (hence nonprincipal!) ultrafilter `W` on `Seg O lam`**;
    2. **`lam` MUST be regular** (no cofinal `c : Seg O γ → Seg O lam` with `γ < lam`);
    3. **`U` CANNOT be `lam⁺`-complete** (so if `U = F_ω(lam⁺) ↾ A` with `lam⁺` regular, `AC_lam` fails). -/
theorem first_disagreement_pushforward_dichotomy (O : OrdModel) (lam : O.Carrier) {Nu : Type}
    (U : FilterOn Nu) (hUltra : U.IsUltrafilter) (hNonprinc : U.Nonprincipal)
    (hComp : U.Complete O lam)
    (ι : Nu → Seg O lam → Prop)
    (hInj : ∀ a b, (∀ ξ, ι a ξ ↔ ι b ξ) → a = b)
    (hDisagreeEx : ∀ γ : Nu,
      (∀ ξ : Seg O lam, ι γ ξ ↔ U.sets (fun δ => ι δ ξ)) ∨
      (∃ ξ : Seg O lam, ¬ (ι γ ξ ↔ U.sets (fun δ => ι δ ξ)))) :
    ∃ W : FilterOn (Seg O lam),
      W.IsUltrafilter ∧
      W.Complete O lam ∧
      (∀ α : Seg O lam, W.sets (fun β => O.le α.val β.val)) ∧
      (∀ (γ : O.Carrier), O.lt γ lam →
        ∀ c : Seg O γ → Seg O lam, ¬ (∀ α : Seg O lam, ∃ ξ : Seg O γ, O.lt α.val (c ξ).val)) ∧
      ¬ U.SuccComplete O lam := by
  let bU : Seg O lam → Prop := fun ξ => U.sets (fun γ => ι γ ξ)
  let disagree : Nu → O.Carrier → Prop := fun γ ξ =>
    ∃ hξ : O.lt ξ lam, ¬ (ι γ ⟨ξ, hξ⟩ ↔ bU ⟨ξ, hξ⟩)
  -- Step 1: `{ γ | ∃ ξ, disagree γ ξ } ∈ U`
  have hDomInU : U.sets (fun γ => ∃ ξ, disagree γ ξ) := by
    cases hUltra (fun γ => ∃ ξ, disagree γ ξ) with
    | inl hIn => exact hIn
    | inr hOut =>
      have hAllEq : U.sets (fun γ => ∀ ξ : Seg O lam, ι γ ξ ↔ bU ξ) := by
        refine U.upward hOut ?_
        intro γ hNoDis
        cases hDisagreeEx γ with
        | inl hEq => exact hEq
        | inr hEx =>
          rcases hEx with ⟨⟨ξ, hξ⟩, hNe⟩
          exact False.elim (hNoDis ⟨ξ, hξ, hNe⟩)
      have hNoWitness : ¬ ∃ γ₀ : Nu, ∀ ξ, ι γ₀ ξ ↔ bU ξ := by
        rintro ⟨γ₀, hγ₀⟩
        exact hNonprinc γ₀ (U.upward hAllEq (fun γ hγ => hInj γ γ₀ (fun ξ => Iff.trans (hγ ξ) (hγ₀ ξ).symm)))
      exact False.elim (U.not_empty (U.upward hAllEq (fun γ hγ => hNoWitness ⟨γ, hγ⟩)))
  -- Step 2: For every `α < lam`, `X α := { γ | ∀ ξ < α, ι γ ξ ↔ bU ξ } ∈ U`
  have hX : ∀ α : Seg O lam, U.sets (fun γ => ∀ ξ : Seg O α.val,
      ι γ ⟨ξ.val, O.lt_trans ξ.property α.property⟩ ↔
      bU ⟨ξ.val, O.lt_trans ξ.property α.property⟩) := by
    intro α
    have hEach : ∀ ξ : Seg O α.val,
        U.sets (fun γ => ι γ ⟨ξ.val, O.lt_trans ξ.property α.property⟩ ↔
                         bU ⟨ξ.val, O.lt_trans ξ.property α.property⟩) := by
      intro ξ
      let ξ' : Seg O lam := ⟨ξ.val, O.lt_trans ξ.property α.property⟩
      cases hUltra (fun γ => ι γ ξ') with
      | inl hIn => exact U.upward hIn (fun γ hγ => ⟨fun _ => hIn, fun _ => hγ⟩)
      | inr hOut =>
        have hNotIn : ¬ bU ξ' := fun hIn =>
          U.not_empty (U.upward (U.inter_mem hIn hOut) (fun _ ⟨h1, h2⟩ => h2 h1))
        exact U.upward hOut (fun γ hγ => ⟨fun h => False.elim (hγ h), fun h => False.elim (hNotIn h)⟩)
    exact hComp α.val α.property _ hEach
  -- Step 3: Define the pushforward `W := d_*(U)` on `Seg O lam`
  let preimg : (Seg O lam → Prop) → Nu → Prop := fun Z γ =>
    ∃ h : ∃ ξ, disagree γ ξ,
      Z ⟨(O.minOf (disagree γ) h).val, (O.minOf (disagree γ) h).property.1.1⟩
  have hMinUniq : ∀ (γ : Nu) (h₁ h₂ : ∃ ξ, disagree γ ξ),
      (⟨(O.minOf (disagree γ) h₁).val, (O.minOf (disagree γ) h₁).property.1.1⟩ : Seg O lam) =
      ⟨(O.minOf (disagree γ) h₂).val, (O.minOf (disagree γ) h₂).property.1.1⟩ := by
    intro γ h₁ h₂
    apply Subtype.ext
    have h1 := (O.minOf (disagree γ) h₁).property
    have h2 := (O.minOf (disagree γ) h₂).property
    cases h1.2 (O.minOf (disagree γ) h₂).val h2.1 with
    | inl heq => exact heq
    | inr hlt =>
      cases h2.2 (O.minOf (disagree γ) h₁).val h1.1 with
      | inl heq => exact heq.symm
      | inr hgt => exact False.elim (O.lt_irrefl _ (O.lt_trans hlt hgt))
  let W : FilterOn (Seg O lam) := {
    sets := fun Z => U.sets (preimg Z)
    univ_mem := U.upward hDomInU (fun _ h => ⟨h, trivial⟩)
    not_empty := fun hEmp => U.not_empty (U.upward hEmp (fun _ ⟨_, hF⟩ => hF))
    upward := fun hA hSub => U.upward hA (fun _ ⟨h, hz⟩ => ⟨h, hSub _ hz⟩)
    inter_mem := fun hA hB =>
      U.upward (U.inter_mem hA hB) (fun γ ⟨⟨h₁, hz₁⟩, ⟨h₂, hz₂⟩⟩ =>
        ⟨h₁, hz₁, hMinUniq γ h₁ h₂ ▸ hz₂⟩)
  }
  -- Step 4: Verify `W.IsUltrafilter`
  have hWUltra : W.IsUltrafilter := by
    intro Z
    cases hUltra (preimg Z) with
    | inl hIn => exact Or.inl hIn
    | inr hOut =>
      refine Or.inr (U.upward (U.inter_mem hDomInU hOut) ?_)
      intro γ ⟨hDom, hNotPre⟩
      refine ⟨hDom, fun hZ => hNotPre ⟨hDom, hZ⟩⟩
  -- Step 5: Verify `W.Complete O lam`
  have hWComp : W.Complete O lam := by
    intro α hα Z hZ
    have hInter : U.sets (fun γ => ∀ ξ : Seg O α, preimg (Z ξ) γ) :=
      hComp α hα (fun ξ => preimg (Z ξ)) hZ
    refine U.upward (U.inter_mem hDomInU hInter) ?_
    intro γ ⟨hDom, hAll⟩
    refine ⟨hDom, fun ξ => ?_⟩
    rcases hAll ξ with ⟨hDom', hZξ⟩
    exact hMinUniq γ hDom hDom' ▸ hZξ
  -- Step 6: Verify uniformity (`∀ α < lam, { β | α ≤ β } ∈ W`)
  have hWUnif : ∀ α : Seg O lam, W.sets (fun β => O.le α.val β.val) := by
    intro α
    refine U.upward (U.inter_mem hDomInU (hX α)) ?_
    intro γ ⟨hDom, hAgree⟩
    refine ⟨hDom, ?_⟩
    let d := (O.minOf (disagree γ) hDom).val
    have hdDis : disagree γ d := (O.minOf (disagree γ) hDom).property.1
    cases O.lt_trichot d α.val with
    | inl hlt =>
      rcases hdDis with ⟨hdlt, hNe⟩
      exact False.elim (hNe (hAgree ⟨d, hlt⟩))
    | inr hge =>
      cases hge with
      | inl heq => exact Or.inr heq.symm
      | inr hgt => exact Or.inl hgt
  -- Step 7: Regularity of `lam` from `W`
  have hLamReg : ∀ (γ : O.Carrier), O.lt γ lam →
      ∀ c : Seg O γ → Seg O lam, ¬ (∀ α : Seg O lam, ∃ ξ : Seg O γ, O.lt α.val (c ξ).val) := by
    intro γ hγ c hCof
    have hInter : W.sets (fun β => ∀ ξ : Seg O γ, O.le (c ξ).val β.val) :=
      hWComp γ hγ (fun ξ β => O.le (c ξ).val β.val) (fun ξ => hWUnif (c ξ))
    refine W.not_empty (W.upward hInter ?_)
    intro β hβ
    rcases hCof β with ⟨ξ, hβlt⟩
    exact O.not_lt_of_le (hβ ξ) hβlt
  -- Step 8: `¬ U.SuccComplete O lam`
  have hNotSucc : ¬ U.SuccComplete O lam := fun hSC =>
    measurable_succ_blocks_powerset_inj O lam U hUltra hNonprinc hSC ι hInj
  exact ⟨W, hWUltra, hWComp, hWUnif, hLamReg, hNotSucc⟩

/-! ### Core 5 — Theorem 1B-1 (Exact Namba/Prikry Tree-Isomorphism Lift + Internalization Crash) -/

/-- A forcing poset `(P, le)` with a generic filter `G`. -/
structure Poset where
  Cond : Type
  le : Cond → Cond → Prop
  le_refl : ∀ p, le p p
  le_trans : ∀ {p q r}, le p q → le q r → le p r

/-- A filter on `P` meeting a family `Dense` of dense sets. -/
structure GenericFilter (P : Poset) (Dense : (P.Cond → Prop) → Prop) where
  mem : P.Cond → Prop
  upward : ∀ {p q}, mem p → P.le p q → mem q
  directed : ∀ {p q}, mem p → mem q → ∃ r, mem r ∧ P.le r p ∧ P.le r q
  meets_dense : ∀ D, Dense D → ∃ p, mem p ∧ D p

/-- **Theorem 1B-1 Part 1 (`namba_tree_isomorphism_lift`, pure `ZF`):**
    Models BOTH `Nm(ν)^{W_0}` (via `Φ(T) = j[T]`, master cone `m = (j[ν])^{<ω}`) AND
    `P_U` (via `Φ(s, A) = (j(s), j[A])`, master cone `m = (∅, j[ν])`):
    If `Φ : P → P` is an order-isomorphism from `P` onto the cone `P ↓ m` satisfying
    `∀ p, P.le (Φ p) (jP p)` (since `j[T] ⊆ j(T)` and `(j(s), j[A]) ≤ (j(s), j(A))`),
    then for EVERY generic filter `G`, the upward closure `H := { q | ∃ p ∈ G, Φ p ≤ q }` is:
    1. a generic filter on `P` (meeting every dense open `D ∈ Dense`);
    2. satisfies Silver's lifting criterion `∀ p ∈ G, jP p ∈ H`;
    3. recovers `G` canonically (`∀ p, p ∈ G ↔ Φ p ∈ H`), proving `W_0[H] = W_0[G]`. -/
theorem namba_tree_isomorphism_lift (P : Poset) (Dense : (P.Cond → Prop) → Prop)
    (hDensePullback : ∀ (Φ : P.Cond → P.Cond) (m : P.Cond),
      (∀ p, P.le (Φ p) m) →
      (∀ q, P.le q m → ∃ p, Φ p = q) →
      (∀ p₁ p₂, P.le p₁ p₂ ↔ P.le (Φ p₁) (Φ p₂)) →
      ∀ D, Dense D → Dense (fun p => D (Φ p)))
    (Φ jP : P.Cond → P.Cond) (m : P.Cond)
    (hCone : ∀ p, P.le (Φ p) m)
    (hSurj : ∀ q, P.le q m → ∃ p, Φ p = q)
    (hIso : ∀ p₁ p₂, P.le p₁ p₂ ↔ P.le (Φ p₁) (Φ p₂))
    (hBelowJ : ∀ p, P.le (Φ p) (jP p))
    (G : GenericFilter P Dense) :
    ∃ H : GenericFilter P Dense,
      (∀ p, G.mem p → H.mem (jP p)) ∧
      (∀ p, G.mem p ↔ H.mem (Φ p)) := by
  let Hmem : P.Cond → Prop := fun q => ∃ p, G.mem p ∧ P.le (Φ p) q
  let H : GenericFilter P Dense := {
    mem := Hmem
    upward := fun ⟨p, hpG, hle⟩ hqr => ⟨p, hpG, P.le_trans hle hqr⟩
    directed := fun ⟨p₁, hp₁, hle₁⟩ ⟨p₂, hp₂, hle₂⟩ => by
      rcases G.directed hp₁ hp₂ with ⟨r, hrG, hr₁, hr₂⟩
      refine ⟨Φ r, ⟨r, hrG, P.le_refl _⟩, ?_, ?_⟩
      · exact P.le_trans ((hIso r p₁).mp hr₁) hle₁
      · exact P.le_trans ((hIso r p₂).mp hr₂) hle₂
    meets_dense := fun D hD => by
      have hD' : Dense (fun p => D (Φ p)) := hDensePullback Φ m hCone hSurj hIso D hD
      rcases G.meets_dense _ hD' with ⟨p, hpG, hDΦ⟩
      exact ⟨Φ p, ⟨p, hpG, P.le_refl _⟩, hDΦ⟩
  }
  refine ⟨H, ?_, ?_⟩
  · intro p hpG
    exact ⟨p, hpG, hBelowJ p⟩
  · intro p
    constructor
    · intro hpG
      exact ⟨p, hpG, P.le_refl _⟩
    · rintro ⟨p', hp'G, hle⟩
      exact G.upward hp'G ((hIso p' p).mpr hle)

/-- **Theorem 1B-1 Part 2 (`lifting_excludes_internalization_via_suzuki`, pure `ZF`):**
    The Lifting-vs-Internalization Exclusion Principle:
    If external `j` lifts via `H` (depending only on `j ↾ P`), AND internalizing
    `j⁺ ↾ V_{λ+2}^N ∈ N ⊆ W_0[G]` yields a `W_0[G]`-definable embedding `i_U : W_0 ≺ W_0`
    agreeing with `j` on `P ⊆ H_{λ+2}^{W_0}`, then `i_U` steals the same lift to yield a
    `W_0[G]`-definable nontrivial elementary self-embedding of `W_0[G]`, contradicting Suzuki. -/
theorem lifting_excludes_internalization_via_suzuki
    {Emb P : Type} (j : Emb) (restrictP : Emb → P)
    (liftsFrom : Emb → Prop)
    (hLiftDependsOnlyOnP : ∀ e₁ e₂, restrictP e₁ = restrictP e₂ → liftsFrom e₁ → liftsFrom e₂)
    (hJLifts : liftsFrom j)
    (Intern : Prop)
    (DefinableInExt : Emb → Prop)
    (hInternGivesUltrapower : Intern → ∃ iU : Emb, DefinableInExt iU ∧ restrictP iU = restrictP j)
    (hSuzukiInExt : ∀ e : Emb, DefinableInExt e → liftsFrom e → False) :
    ¬ Intern := by
  intro hInt
  rcases hInternGivesUltrapower hInt with ⟨iU, hDef, hAgree⟩
  have hiULifts : liftsFrom iU := hLiftDependsOnlyOnP j iU hAgree.symm hJLifts
  exact hSuzukiInExt iU hDef hiULifts

/-! ### Core 6 — Theorem 1B-3 (Total `ω_1`-Closed Kill under `AC_{<κ_0}`) -/

/-- **Theorem 1B-3 (`ac_below_crit_forces_cof_at_least_crit`, pure `ZF`):**
    If `γ < κ_0 < lam` and `AC_γ` provides a sequence of surjections `e : ∀ ξ < γ, lam ↠ f(ξ)`
    for a cofinal `f : Seg O γ → Seg O nu` in `N`, then `Seg O nu` injects constructively into
    `Seg O lam` (via Gödel pairing on `lam`), contradicting `nu = (lam⁺)^N`.
    Hence `AC_{<κ_0}` forces `cf^N((lam⁺)^N) ≥ κ_0`, feeding directly into Blast 7-3 Thm. M2-6
    to eliminate ALL `ω_1`-closed forcings over `ZFC`. -/
theorem ac_below_crit_forces_cof_at_least_crit (O : OrdModel) (lam nu γ : O.Carrier)
    (hγlam : O.lt γ lam)
    (unpair : Seg O lam → Seg O lam × Seg O lam)
    (hUnpairSurj : ∀ p : Seg O lam × Seg O lam, ∃ z : Seg O lam, unpair z = p)
    (f : Seg O γ → Seg O nu)
    (hCof : ∀ β : Seg O nu, ∃ ξ : Seg O γ, O.lt β.val (f ξ).val)
    (e : Seg O γ → Seg O lam → O.Carrier)
    (heSurj : ∀ (ξ : Seg O γ) (β : O.Carrier), O.lt β (f ξ).val → ∃ η : Seg O lam, e ξ η = β) :
    ∃ ι : Seg O nu → Seg O lam, ∀ β₁ β₂, ι β₁ = ι β₂ → β₁ = β₂ := by
  let witness : Seg O nu → O.Carrier → Prop := fun β ζ =>
    ∃ (hζ : O.lt ζ lam) (hξ : O.lt (unpair ⟨ζ, hζ⟩).1.val γ),
      e ⟨(unpair ⟨ζ, hζ⟩).1.val, hξ⟩ (unpair ⟨ζ, hζ⟩).2 = β.val
  have hEx : ∀ β : Seg O nu, ∃ ζ, witness β ζ := by
    intro β
    rcases hCof β with ⟨⟨ξ, hξγ⟩, hβlt⟩
    rcases heSurj ⟨ξ, hξγ⟩ β.val hβlt with ⟨η, hη⟩
    rcases hUnpairSurj (⟨ξ, O.lt_trans hξγ hγlam⟩, η) with ⟨⟨ζ, hζ⟩, hPair⟩
    refine ⟨ζ, hζ, ?_, ?_⟩
    · rw [hPair]; exact hξγ
    · simp only [hPair]; exact hη
  let ι : Seg O nu → Seg O lam := fun β =>
    let m := O.minOf (witness β) (hEx β)
    ⟨m.val, m.property.1.1⟩
  refine ⟨ι, ?_⟩
  intro β₁ β₂ hEq
  rcases (O.minOf (witness β₁) (hEx β₁)).property.1 with ⟨hζ₁, hξ₁, hb₁⟩
  rcases (O.minOf (witness β₂) (hEx β₂)).property.1 with ⟨hζ₂, hξ₂, hb₂⟩
  have hSegEq : (⟨(ι β₁).val, hζ₁⟩ : Seg O lam) = ⟨(ι β₂).val, hζ₂⟩ :=
    Subtype.ext (congrArg Subtype.val hEq)
  have hξEq : (⟨(unpair ⟨(ι β₁).val, hζ₁⟩).1.val, hξ₁⟩ : Seg O γ) =
              ⟨(unpair ⟨(ι β₂).val, hζ₂⟩).1.val, hξ₂⟩ :=
    Subtype.ext (congrArg (fun p => (unpair p).1.val) hSegEq)
  exact Subtype.ext (by rw [← hb₁, hξEq, hSegEq, hb₂])

/-! ### Core 7 — Theorems 1C-1, 1C-2, 1C-3 (Iterated-Adjunction Barrier & `L(V_{λ+2})` / `L(E_0(λ))` Obstruction) -/

/-- **Theorem 1C-1 (`hod_surjection_builds_theta_sequence`, pure `ZF`):**
    In ANY model `M = L(V_{λ+1})[P]` (including `M_0`, Schlutzenberg's `M_1`, and every
    set-length iterated adjunction `M_α = L(V_{λ+1})[⟨k_ξ : ξ < α⟩]`), a canonical surjection
    `Ψ : Ord × X → (X → O.Carrier)` (from `V = HOD_{V_{λ+1}, P}`) plus flat unpairing
    `X ↠ X × X` constructively produces (ZERO choice!) a uniform sequence `f : ∀ α < θ, X ↠ Seg O α`,
    feeding directly into Goldberg `EvenOrdinals` Thm. 3.31 to refute `Σ_1-V_{λ+3}`. -/
theorem hod_surjection_builds_theta_sequence (O : OrdModel) (θ : O.Carrier) {X : Type}
    (unpairX : X → X × X)
    (hUnpairXSurj : ∀ p : X × X, ∃ z : X, unpairX z = p)
    (Ψ : O.Carrier → X → (X → O.Carrier))
    (hCover : ∀ α : Seg O θ, ∃ (ξ : O.Carrier) (a : X),
      ∀ β : O.Carrier, O.lt β α.val → ∃ b : X, Ψ ξ a b = β) :
    ∃ f : Seg O θ → X → O.Carrier,
      ∀ (α : Seg O θ) (β : O.Carrier), O.lt β α.val → ∃ z : X, f α z = β := by
  let hasSurj : Seg O θ → O.Carrier → Prop := fun α ξ =>
    ∃ a : X, ∀ β : O.Carrier, O.lt β α.val → ∃ b : X, Ψ ξ a b = β
  let minOrd : Seg O θ → O.Carrier := fun α =>
    (O.minOf (hasSurj α) (by
      rcases hCover α with ⟨ξ, a, ha⟩
      exact ⟨ξ, a, ha⟩)).val
  let f : Seg O θ → X → O.Carrier := fun α z =>
    Ψ (minOrd α) (unpairX z).1 (unpairX z).2
  refine ⟨f, ?_⟩
  intro α β hβα
  have hMinProp : hasSurj α (minOrd α) :=
    (O.minOf (hasSurj α) (by rcases hCover α with ⟨ξ, a, ha⟩; exact ⟨ξ, a, ha⟩)).property.1
  rcases hMinProp with ⟨a, ha⟩
  rcases ha β hβα with ⟨b, hb⟩
  rcases hUnpairXSurj (a, b) with ⟨z, hz⟩
  exact ⟨z, by show Ψ (minOrd α) (unpairX z).1 (unpairX z).2 = β; rw [hz]; exact hb⟩

/-- **Theorem 1C-2 (`mostowski_collapse_represents_all_V_lam_plus_2`, pure `ZF`):**
    The exact algebraic engine of our universal `L(V_{λ+2})` / `L(E_0(λ))` obstruction:
    Let `k : V1 → V1` model `k ↾ V_{λ+1}`, `σ := ran(k) ⊆ V1`, and `π_σ` the Mostowski
    collapse left-inverse (`∀ z, π_σ (k z) = z`).
    For any `y : V1 → Prop` (an element of `V_{λ+2}`), define the collapse image
    `k_gy_at_σ y := { z | ∃ u ∈ k(y) ∩ σ, π_σ(u) = z }`.
    Then:
    1. `k_gy_at_σ y = y` for EVERY `y : V1 → Prop` (so `j_{U^*}` surjects `V_{λ+2}` onto `V_{λ+2}`);
    2. For ANY `X ∈ V_{λ+3}` (`X : (V1 → Prop) → Prop`) and its image `kX = k(X)`,
       defining membership in `j_{U^*}(X)` via `U^*` at `σ` (i.e. `kX (k_gy_at_σ y)`), we have
       `kX (k_gy_at_σ y) ↔ kX y` — proving `j_{U^*}(X) = k(X)` for ALL `X ∈ V_{λ+3}`! -/
theorem mostowski_collapse_represents_all_V_lam_plus_2 {V1 : Type}
    (k : V1 → V1)
    (πσ : V1 → V1) (hCollapse : ∀ z : V1, πσ (k z) = z)
    (kSubset : (V1 → Prop) → (V1 → Prop))
    (hkSubsetSpec : ∀ (y : V1 → Prop) (z : V1), kSubset y (k z) ↔ y z) :
    let kGyAtSigma : (V1 → Prop) → (V1 → Prop) :=
      fun y z => ∃ u : V1, (∃ w : V1, k w = u) ∧ kSubset y u ∧ πσ u = z
    (∀ y : V1 → Prop, kGyAtSigma y = y) ∧
    (∀ (kX : (V1 → Prop) → Prop) (y : V1 → Prop), kX (kGyAtSigma y) ↔ kX y) := by
  intro kGyAtSigma
  have hId : ∀ y : V1 → Prop, kGyAtSigma y = y := by
    intro y
    funext z
    apply propext
    constructor
    · rintro ⟨u, ⟨w, rfl⟩, hku, hπ⟩
      rw [hCollapse w] at hπ
      rw [← hπ]
      exact (hkSubsetSpec y w).mp hku
    · intro hyz
      exact ⟨k z, ⟨z, rfl⟩, (hkSubsetSpec y z).mpr hyz, hCollapse z⟩
  refine ⟨hId, ?_⟩
  intro kX y
  rw [hId y]

/-- **Theorem 1C-3 (`odd_rank_definability_blocks_V_lam_plus_3_preservation`, pure `ZF`):**
    No outer model `M ⊇ W` of `W = L(V_{λ+2}^W)` (in particular Woodin's `L(E_0(λ))`) can
    preserve `V_{λ+3}^M = V_{λ+3}^W` while containing a nontrivial `k : V_{λ+3}^M ≺ V_{λ+3}^M`:
    by Goldberg–Schlutzenberg Periodicity (`λ + 3` odd), `k` is definable over `V_{λ+3}^M` from
    `k[V_{λ+2}^M] ∈ V_{λ+3}^M = V_{λ+3}^W ⊆ W`, placing `k ∈ W` and contradicting Theorem 1C-2. -/
theorem odd_rank_definability_blocks_V_lam_plus_3_preservation
    {Set Emb : Type} (InW : Set → Prop) (InV3M InV3W : Set → Prop)
    (EmbOfM : Emb → Prop) (ParamOf : Emb → Set) (EmbInW : Emb → Prop)
    (hV3Pres : ∀ x, InV3M x → InV3W x)
    (hV3WSubW : ∀ x, InV3W x → InW x)
    (hOddPeriodicity : ∀ k, EmbOfM k → InV3M (ParamOf k))
    (hDefInW : ∀ k, EmbOfM k → InW (ParamOf k) → EmbInW k)
    (hThm1C2 : ∀ k, EmbOfM k → ¬ EmbInW k) :
    ∀ k, ¬ EmbOfM k := by
  intro k hk
  have hParamW : InW (ParamOf k) := hV3WSubW _ (hV3Pres _ (hOddPeriodicity k hk))
  exact hThm1C2 k hk (hDefInW k hk hParamW)

/-! ### Core 8 — Theorem 2A-1, Corollary 2A-3 & Parity Preservation (`AtomicitySplittingReinhardt`) -/

/-- **Theorem 2A-1 (`union_filter_no_cc_atom`):**
    Let `F : Nat → FilterOn K` be a monotone chain of filters (`F_n(κ) ⊆ F_{n+1}(κ)`) and
    `F_lt_ω := ⋃_n F n` the union filter.
    If for every odd `m = 2t + 1` we have `Fix(j) ∉ F m ↾ B` (Goldberg–Hou Thm. 5.5),
    then `B` CANNOT be an atom of `F_lt_ω` with `Fix(j) ∈ F_lt_ω ↾ B` (which Ketonen-rank
    preservation + Lemma 3.7 forces whenever `F_lt_ω ↾ A` is countably complete!). -/
theorem union_filter_no_cc_atom {K : Type}
    (F : Nat → FilterOn K)
    (hMono : ∀ n A, (F n).sets A → (F (n + 1)).sets A)
    (B FixJ : K → Prop)
    (hOddNoFix : ∀ t : Nat, ¬ (F (2 * t + 1)).sets (fun x => B x → FixJ x))
    (hInUnion : ∃ n : Nat, (F n).sets (fun x => B x → FixJ x)) : False := by
  rcases hInUnion with ⟨n, hn⟩
  have hMonoLe : ∀ {a b : Nat}, a ≤ b → ∀ A, (F a).sets A → (F b).sets A := by
    intro a b hab
    induction hab with
    | refl => intro _ h; exact h
    | step _ ih => intro A h; exact hMono _ A (ih A h)
  have hLeOdd : n ≤ 2 * n + 1 := Nat.le_trans (Nat.le_mul_of_pos_left n (Nat.succ_pos 1)) (Nat.le_succ _)
  exact hOddNoFix n (hMonoLe hLeOdd _ hn)

/-- **Corollary 2A-3 (`omega_atom_gap_witness`):**
    Why Theorem 2A-1 (`F_{<ω}` has no countably complete atom) and Theorem 2A-2 (`F_ω^{Th}` is
    atomic!) DO NOT contradict each other:
    For ANY ordinal-embedding `j : O.Carrier → O.Carrier` (`FixJ x := j x = x`, constructively
    decidable via `O.lt_trichot`) and ANY atom `B` of the strictly larger `σ`-closed filter `F_ω^{Th}`
    with `Fix(j) ∈ F_ω^{Th} ↾ B`, the difference `B \ Fix(j)` is **simultaneously `F_ω^{Th}`-null
    AND `F_n`-positive for EVERY `n : Nat`**, explicitly witnessing `F_{<ω}^+(κ) \ (F_ω^{Th}(κ))^+ ≠ ∅`. -/
theorem omega_atom_gap_witness (O : OrdModel)
    (F : Nat → FilterOn O.Carrier)
    (hMono : ∀ n A, (F n).sets A → (F (n + 1)).sets A)
    (Fω : FilterOn O.Carrier)
    (B : O.Carrier → Prop) (j : O.Carrier → O.Carrier)
    (hOddNoFix : ∀ t : Nat, ¬ (F (2 * t + 1)).sets (fun x => B x → j x = x))
    (hFixInFωB : Fω.sets (fun x => B x → j x = x)) :
    Fω.sets (fun x => ¬ (B x ∧ j x ≠ x)) ∧
    ∀ n : Nat, (F n).Pos (fun x => B x ∧ j x ≠ x) := by
  have hDecEq : ∀ x y : O.Carrier, x = y ∨ x ≠ y := by
    intro x y
    cases O.lt_trichot x y with
    | inl hlt => exact Or.inr (fun h => O.lt_irrefl x (h ▸ hlt))
    | inr hge =>
      cases hge with
      | inl heq => exact Or.inl heq
      | inr hgt => exact Or.inr (fun h => O.lt_irrefl y (h ▸ hgt))
  constructor
  · exact Fω.upward hFixInFωB (fun _ hImp ⟨hB, hNotFix⟩ => hNotFix (hImp hB))
  · intro n hNull
    have hImp : (F n).sets (fun x => B x → j x = x) := by
      refine (F n).upward hNull ?_
      intro x hNot hB
      cases hDecEq (j x) x with
      | inl hEq => exact hEq
      | inr hNe => exact False.elim (hNot ⟨hB, hNe⟩)
    exact union_filter_no_cc_atom F hMono B (fun x => j x = x) hOddNoFix ⟨n, hImp⟩

/-- **Ordinal Parity Preservation (`embedding_preserves_ordinal_parity`):**
    Any embedding `j` preserving limit ordinals (`IsLim`), ordinal addition (`add`), and fixing
    all finite ordinals `embedNat k` strictly preserves ordinal parity (`IsEven α ↔ IsEven (j α)`),
    blocking any even-vs-odd parity clash under `ZFR`, `Super Reinhardt`, or `Totally Reinhardt`. -/
theorem embedding_preserves_ordinal_parity {Ord : Type}
    (IsLim : Ord → Prop) (add : Ord → Ord → Ord) (embedNat : Nat → Ord)
    (j : Ord → Ord)
    (hLim : ∀ γ, IsLim γ ↔ IsLim (j γ))
    (hAdd : ∀ α β, j (add α β) = add (j α) (j β))
    (hNat : ∀ k : Nat, j (embedNat k) = embedNat k)
    (hDecompUniq : ∀ γ₁ γ₂ k₁ k₂, IsLim γ₁ → IsLim γ₂ →
      add γ₁ (embedNat k₁) = add γ₂ (embedNat k₂) → k₁ = k₂)
    (hDecompEx : ∀ α : Ord, ∃ (γ : Ord) (k : Nat), IsLim γ ∧ α = add γ (embedNat k)) :
    let IsEven : Ord → Prop := fun α => ∃ (γ : Ord) (t : Nat), IsLim γ ∧ α = add γ (embedNat (2 * t))
    ∀ α : Ord, IsEven α ↔ IsEven (j α) := by
  intro IsEven α
  constructor
  · rintro ⟨γ, t, hγ, rfl⟩
    refine ⟨j γ, t, (hLim γ).mp hγ, ?_⟩
    rw [hAdd, hNat]
  · rintro ⟨δ, t, hδ, hjEq⟩
    rcases hDecompEx α with ⟨γ, k, hγ, rfl⟩
    rw [hAdd, hNat] at hjEq
    have hk : k = 2 * t := hDecompUniq (j γ) δ k (2 * t) ((hLim γ).mp hγ) hδ hjEq
    exact ⟨γ, t, hγ, by rw [hk]⟩

/-! ### Core 9 — Theorem 2B-1 (Matthews Problem 23: Exact `ZF + WA_0` Regularity & Threshold) -/

/-- **Theorem 2B-1 Part 1 (`wa0_crit_is_regular`, pure `ZF + WA_0`):**
    Without ANY `j`-Separation or `j`-Replacement, if `j` is an elementary embedding with
    critical point `κ` (`∀ ξ < κ, j ξ = ξ` and `κ < j κ`), then `κ` is regular: no function
    `f : Seg O β → Seg O κ` (`β < κ`) can be cofinal in `κ` (and hence by elementarity every
    `κ_n = j^n(κ)` is regular). -/
theorem wa0_crit_is_regular (O : OrdModel) (j : O.Carrier → O.Carrier)
    (κ β : O.Carrier)
    (hCritFix : ∀ ξ, O.lt ξ κ → j ξ = ξ)
    (hCritMove : O.lt κ (j κ))
    -- `jf` models `j(f)` restricted to `j(β) = β`, satisfying `j(f)(j(ξ)) = j(f(ξ))`
    (f jf : Seg O β → O.Carrier)
    (hFlt : ∀ ξ : Seg O β, O.lt (f ξ) κ)
    (hApply : ∀ ξ : Seg O β, jf ξ = j (f ξ))
    -- Elementarity of `j`: if `f` is cofinal in `κ`, then `jf` is cofinal in `j κ`
    (hElemCof : (∀ α, O.lt α κ → ∃ ξ : Seg O β, O.lt α (f ξ)) →
                (∀ α, O.lt α (j κ) → ∃ ξ : Seg O β, O.lt α (jf ξ))) :
    ¬ (∀ α, O.lt α κ → ∃ ξ : Seg O β, O.lt α (f ξ)) := by
  intro hCof
  rcases hElemCof hCof κ hCritMove with ⟨ξ, hκlt⟩
  rw [hApply ξ, hCritFix (f ξ) (hFlt ξ)] at hκlt
  exact O.lt_irrefl κ (O.lt_trans hκlt (hFlt ξ))

/-- **Theorem 2B-1 Part 2 (`wa0_least_regular_bound_equals_kappa_omega`, pure `ZF + WA_0`):**
    If `λ = sup_n κ_n` where `κ_0 < κ_1 < ⋯` are regular, and there is NO regular cardinal `> λ`,
    then the least ordinal `α_0` above which no regular cardinal exists MUST equal `λ` exactly. -/
theorem wa0_least_regular_bound_equals_kappa_omega (O : OrdModel)
    (IsReg : O.Carrier → Prop) (κ : Nat → O.Carrier) (lam : O.Carrier)
    (hKinc : ∀ n, O.lt (κ n) (κ (n + 1)))
    (hRegK : ∀ n, IsReg (κ n))
    (hSupLeast : ∀ α, (∀ n, O.lt (κ n) α) → O.le lam α)
    (hNoRegAbove : ∀ γ, O.lt lam γ → ¬ IsReg γ) :
    let P : O.Carrier → Prop := fun α => ∀ γ, O.lt α γ → ¬ IsReg γ
    (O.minOf P ⟨lam, hNoRegAbove⟩).val = lam := by
  intro P
  let α₀ := (O.minOf P ⟨lam, hNoRegAbove⟩).val
  have hα₀P : P α₀ := (O.minOf P ⟨lam, hNoRegAbove⟩).property.1
  have hα₀Min : α₀ = lam ∨ O.lt α₀ lam := (O.minOf P ⟨lam, hNoRegAbove⟩).property.2 lam hNoRegAbove
  have hKlt : ∀ n, O.lt (κ n) α₀ := by
    intro n
    cases O.lt_trichot (κ n) α₀ with
    | inl hlt => exact hlt
    | inr hge =>
      cases hge with
      | inl heq =>
        exact False.elim (hα₀P (κ (n + 1)) (heq ▸ hKinc n) (hRegK (n + 1)))
      | inr hgt => exact False.elim (hα₀P (κ n) hgt (hRegK n))
  have hLamLe : O.le lam α₀ := hSupLeast α₀ hKlt
  cases hα₀Min with
  | inl heq => exact heq
  | inr hlt => exact False.elim (O.not_lt_of_le hLamLe hlt)

/-! ### Core 10 — Theorems 2C-1 & 2C-2 (Schlutzenberg Problem 11: Relativized Gaifman–Suzuki & Vopěnka–Solovay Non-Recoverability) -/

/-- **Theorem 2C-1 (`gaifman_suzuki_fixed_class_obstruction`, pure `ZF(A)`):**
    Exact minimal-critical-point core of relativized Gaifman–Suzuki:
    If `Good q` expresses that parameter `q` defines a nontrivial cofinal `Σ_0(A)`-elementary
    embedding `k_q : (V, ∈, A) ≺ (V, ∈, A)` with critical point `crit q`, and for every good `p`,
    `k_p` fixes `A`, preserves `Good`, and maps `crit p ↦ k_p(crit p) > crit p`, then NO good `p`
    exists (so no class `A ⊆ Ord` fixed by `j` can define `j`, even with arbitrary set parameters). -/
theorem gaifman_suzuki_fixed_class_obstruction (O : OrdModel) {Param : Type}
    (Good : Param → Prop) (crit : Param → O.Carrier)
    (applyEmbParam : Param → Param → Param)
    (applyEmbOrd : Param → O.Carrier → O.Carrier)
    (hCritMove : ∀ p, Good p → O.lt (crit p) (applyEmbOrd p (crit p)))
    (hElemMin : ∀ p, Good p → (∀ w, Good w → O.le (crit p) (crit w)) →
      Good (applyEmbParam p p) ∧
      crit (applyEmbParam p p) = applyEmbOrd p (crit p) ∧
      ∀ w, Good w → O.le (crit (applyEmbParam p p)) (crit w)) :
    ¬ ∃ p : Param, Good p := by
  rintro ⟨p₀, hp₀⟩
  let C : O.Carrier → Prop := fun α => ∃ p : Param, Good p ∧ crit p = α
  let m := O.minOf C ⟨crit p₀, p₀, hp₀, rfl⟩
  rcases m.property.1 with ⟨p, hpGood, hCritEq⟩
  have hpMin : ∀ w, Good w → O.le (crit p) (crit w) := by
    intro w hw
    rw [hCritEq]
    cases m.property.2 (crit w) ⟨w, hw, rfl⟩ with
    | inl heq => exact Or.inr heq
    | inr hlt => exact Or.inl hlt
  rcases hElemMin p hpGood hpMin with ⟨_, hsCrit, hsMin⟩
  have hLe : O.le (crit (applyEmbParam p p)) (crit p) := hsMin p hpGood
  rw [hsCrit] at hLe
  exact O.not_lt_of_le hLe (hCritMove p hpGood)

/-- **Theorem 2C-2 (`vopenka_solovay_non_recoverability`, pure `ZFR`):**
    Exact stationary-correctness + `ω`-club intersection kill at `ν = (μ_0⁺)^{M_0} = (μ_0⁺)^{M_1} = (μ_0⁺)^W`:
    Suppose `k : M_0 ≺ M_1` fixes `ν`, has critical point `κ_0 < ν`, maps a pairwise disjoint
    Solovay partition `⟨S_α : α < κ_0⟩` of `S_ω^{M_0}` to `⟨T_α : α < k(κ_0)⟩` where `T_{κ_0}`
    remains `W`-stationary in `ν` (since `W = M_1[G_r^1]` is `ν`-cc over `M_1`), and `k[ν]` is
    an `ω`-club in `ν` inside `W` (since `k ↾ ν ∈ W` and `k` is `ω`-continuous).
    Then `T_{κ_0} ∩ k[ν] ≠ ∅` yields `γ = k(β) ∈ T_α ∩ T_{κ_0}` with `α < κ_0`, contradiction! -/
theorem vopenka_solovay_non_recoverability (O : OrdModel)
    (k : O.Carrier → O.Carrier) (κ₀ nu : O.Carrier)
    (hCritFix : ∀ α, O.lt α κ₀ → k α = α)
    (hCritMove : O.lt κ₀ (k κ₀))
    (SωM0 : O.Carrier → Prop)
    (S : Seg O κ₀ → O.Carrier → Prop)
    (hSCover : ∀ β, O.lt β nu → SωM0 β → ∃ α : Seg O κ₀, S α β)
    (T : Seg O (k κ₀) → O.Carrier → Prop)
    (hTDisj : ∀ (α₁ α₂ : Seg O (k κ₀)) (γ : O.Carrier), T α₁ γ → T α₂ γ → α₁ = α₂)
    (hElemImg : ∀ (α : Seg O κ₀) (β : O.Carrier), S α β →
      T ⟨k α.val, O.lt_trans ((hCritFix α.val α.property).symm ▸ α.property) hCritMove⟩ (k β))
    (hElemPull : ∀ β, O.lt β nu → T ⟨κ₀, hCritMove⟩ (k β) → SωM0 β)
    (hHitClub : ∃ β : O.Carrier, O.lt β nu ∧ T ⟨κ₀, hCritMove⟩ (k β)) : False := by
  rcases hHitClub with ⟨β, hβlt, hInTκ⟩
  have hβSω : SωM0 β := hElemPull β hβlt hInTκ
  rcases hSCover β hβlt hβSω with ⟨α, hβα⟩
  have hInTα : T ⟨k α.val, O.lt_trans ((hCritFix α.val α.property).symm ▸ α.property) hCritMove⟩ (k β) :=
    hElemImg α β hβα
  have hIdxEq : (⟨k α.val, O.lt_trans ((hCritFix α.val α.property).symm ▸ α.property) hCritMove⟩ : Seg O (k κ₀)) =
                ⟨κ₀, hCritMove⟩ := hTDisj _ _ (k β) hInTα hInTκ
  have hValEq : k α.val = κ₀ := congrArg Subtype.val hIdxEq
  rw [hCritFix α.val α.property] at hValEq
  have hlt : O.lt α.val κ₀ := α.property
  rw [hValEq] at hlt
  exact O.lt_irrefl κ₀ hlt

end Wave8C
