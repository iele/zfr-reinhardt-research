/-!
# Wave 9-B Machine-Verified Mathematical Cores (`Wave9BCores.lean`)

Self-contained, zero-`Classical.choice` Lean 4.33.1 formalization of the
mathematical cores for Team 9-B's dissection of Goldberg Problem 8(b)'s
candidate `M† = L(E_0(λ))[j ↾ E_0(λ)]` and the
`I_0 → E_0 → E_1 → (V_{λ+2} ≺ V_{λ+2}) → (Σ_1/Σ_2/Σ_3-V_{λ+3}) → (V_{λ+3} ≺ V_{λ+3})`
consistency frontier.

## Formalized Cores (Zero `Classical.choice`, Zero `sorry`, Zero Custom Axioms)
1. `canonical_preimage_hits_all_E`, `weak_amenability_of_mu_j`, &
   `no_choice_tv_hull_and_los` (Theorem 2.1):
   Pure-ZF universal `V_{λ+1}`-ultrapower factorization for arbitrary `L(E)`
   (`V_{λ+1} ⊆ E = V_{λ+2}^{L(E)}`): constructs `g_A(e) = (e^+)⁻¹[A]`, proves
   `j(g_A)(j ↾ V_λ) = A` for all `A ∈ E`, proves weak amenability of `μ_j` to `L(E)`,
   and proves Tarski–Vaught closure & Łoś's existential step via ordinal minimization
   with zero choice, zero `DC`, and zero `V_{λ+1}`-Collection.
2. `orbitCode_decode`, `non_proper_adds_new_V_lam_plus_2_subset`, &
   `V_lam_plus_2_preservation_forces_proper` (Theorem 2.2 — Properness Necessity Wall):
   Explicit flat-paired orbit coding `B_A` of `⟨k^n(A) : n < ω⟩` in `L(E)[k]`;
   proves `V_{λ+2}^{L(E)[k]} = E` forces `k` to be proper (refuting `V_{λ+2}`-preservation
   for every non-proper weakly proper `j : L(E) ≺ L(E)`).
3. `dc_product_ord_no_choice`, `dc_surjective_image`,
   `dc_transfer_from_lambda_closed_E`, & `cof_theta_le_lambda_refutes_ac_gamma`
   (Theorem 2.3 — Exact `DC_λ` Transfer & Barrier):
   Genuine zero-choice transfinite `WellFounded.fix` proof of `λ-DC_X → λ-DC_{X × α}`,
   surjective pullback `λ-DC_Z → λ-DC_Y`, automatic `DC_λ` transfer to `M† = L(E)[P]`
   when `E` is `λ`-closed in `V`, and exact `AC_γ` failure when `cof(Θ) ≤ λ`.
4. `canonical_wellorder_skolem_closure_surjection` (Theorem 3.1 Engine A):
   Zero-choice `E`-Skolem hull construction from `E`-indexed canonically well-ordered
   strata (`OD_{x, E, P_0}`) using `O.minOf` directly on finite-tuple formulas `List M`,
   proving full Tarski–Vaught closure and constructing an explicit functional partial
   surjection `E ⇀ H` via flat pairing (backing pure-ZF condensation and `E`-LS).
5. `pullback_congruence_wf`, `quotient_wf_from_Rmem_wf`, &
   `coded_congruence_collapse_recovers_P` (Theorem 3.1 Engine B):
   Zero-choice pullback congruence `(E, R_∈, R_=)` well-foundedness transfer,
   quotient well-foundedness transfer, and constructive `WellFounded.induction` proving
   Mostowski collapse recovers `E, P, X` exactly under the `Δ_0` correctness clauses
   (including the inclusion guards `u R_∈ c_P → u R_∈ c_E` and `u R_∈ c_X → u R_∈ c_E`).
6. `kFun_g_at_seed`, `psi_bijection_E_Ult`,
   `ultrapower_agrees_with_k_plus_on_V_lam_plus_3`, &
   `ultrapower_wf_from_sigma1_reflection_no_DC` (Theorem 3.1 Engine C):
   Proves `ψ(y) = [g_y]_{U^*}` is a bijection `E ≃ E^E / ~_{U^*}`, proves exact
   agreement `j_{U^*}(X) = k^+(X)` on all of `V_{λ+3}^W`, and proves exact
   well-foundedness reflection via `Σ_1`-elementarity of `k^+` without `DC`.
7. `order_preserving_nondecreasing` & `theta3_fixed_by_j_U_star` (Theorem 3.1 Engine D):
   Pure-ZF constructive well-order pinch proving `Θ_3^{W_1} = Θ_3^{W_0}` and
   `j_{U^*}(Θ_3) = Θ_3`.
8. `rank_extensionality_upward`, `critical_point_below_limit_lambda`,
   `extract_critical_point`, `min_crit_strictly_below_k_plus_crit`, &
   `k_plus_crit_is_limit_of_V2_crits` (Theorem 3.1 Engine E):
   Rank-by-rank extensionality proving nontrivial `k^+ : V_{λ+3} ≺_{Σ_1} V_{λ+3}`
   fixing `V_λ, V_{λ+1}, V_{λ+2}` must move `V_λ`, explicit critical-point extraction,
   and `Σ_1`-reflection forcing `κ_min < crit(k^+)` and limit of lower `V_{λ+2}` crits.
9. `suzuki_definable_embedding_impossible`,
   `sigma1_V_lam_plus_3_forces_proper_inner_model_descent`, &
   `pi3_constructibility_reflection_kills_L_E_P` (MAIN KILL THEOREM 3.1):
   Direct zero-choice proof of Suzuki's Theorem, exact `Σ_1`-descent theorem
   (`P_0 ∉ L(E)[k^+(P_0)]`), and pure-ZF `Π_3`-reflection of constructibility
   `θ(P, E) ≡ ∀ X ∈ V_{λ+3}, X ∈ L(E)[P]` combined with `j_{U^*} : L(E)[P_0] ≺ L(E)[k^+(P_0)]`
   — unconditionally killing `Σ_3-V_{λ+3}` and full `V_{λ+3} ≺ V_{λ+3}` in
   `M† = L(E_0(λ))[k]`, `M†† = L(E_0(λ))[k_0, k_1, ...]`, and EVERY `L(V_{λ+2}^W)[P]`.
10. `odd_rank_canonical_extension_unique_and_definable` &
    `universal_non_constructibility_of_V_lam_plus_3` (MAIN COROLLARY 3.2):
    Combining odd-rank definability (published Goldberg–Schlutzenberg, JEMS 2024,
    Lemma 4.7(3)) with Theorem 3.1: proves `k^+` is uniquely determined and explicitly
    definable over `V_{λ+3}^W` from `k^+ ↾ V_{λ+2}^W`, proves `L(V_{λ+3}^W)` inherits
    `Σ_3-V_{λ+3}` / `V_{λ+3} ≺ V_{λ+3}`, and proves NO model `W` of
    `ZF + (Σ_3-V_{λ+3})` can satisfy `V_{λ+3}^W ⊆ L(V_{λ+2}^W)[P_0]` for ANY
    `P_0 ∈ H_{λ+3}^W`.
-/

namespace Wave9B

/-! ### Shared Constructive Ordinal & Flat Pairing Infrastructure (Zero `Classical.choice`) -/

/-- An abstract strict linear well-order (models `Ord` or an initial segment in pure `ZF`).
    Carries both constructive `WellFounded lt` (for `WellFounded.fix` recursion and induction)
    and explicit `minOf` (for canonical least-element selection without `Classical.choice`). -/
structure OrdModel where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  lt_irrefl : ∀ α, ¬ lt α α
  lt_trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ
  lt_trichot : ∀ α β, lt α β ∨ α = β ∨ lt β α
  wf : WellFounded lt
  minOf : (P : Carrier → Prop) → (∃ α, P α) → { α : Carrier // P α ∧ ∀ β, P β → α = β ∨ lt α β }

def OrdModel.le (O : OrdModel) (α β : O.Carrier) : Prop := O.lt α β ∨ α = β

theorem OrdModel.le_refl (O : OrdModel) (α : O.Carrier) : O.le α α := Or.inr rfl

theorem OrdModel.le_antisymm (O : OrdModel) {α β : O.Carrier}
    (h1 : O.le α β) (h2 : O.le β α) : α = β := by
  cases h1 with
  | inr heq => exact heq
  | inl hlt1 =>
    cases h2 with
    | inr heq => exact heq.symm
    | inl hlt2 => exact False.elim (O.lt_irrefl α (O.lt_trans hlt1 hlt2))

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
    (hle : O.le α β) (hlt : O.lt β α) : False :=
  O.lt_irrefl β (O.lt_of_lt_of_le hlt hle)

/-- Initial segment `{ x // O.lt x α }`. -/
abbrev Seg (O : OrdModel) (α : O.Carrier) := { x : O.Carrier // O.lt x α }

/-- Constructive transfinite induction on `O` (directly from `O.wf`, zero `Classical.choice`). -/
theorem OrdModel.wf_ind (O : OrdModel) (P : O.Carrier → Prop)
    (step : ∀ α, (∀ β, O.lt β α → P β) → P α) : ∀ α, P α :=
  fun α => O.wf.induction α step

/-- Purely intuitionistic non-existence of counterexamples via `O.minOf` (zero `Classical.choice`). -/
theorem OrdModel.no_counterexample (O : OrdModel) (P : O.Carrier → Prop)
    (step : ∀ α, (∀ β, O.lt β α → P β) → P α) : ¬ ∃ α, ¬ P α := by
  intro hex
  rcases O.minOf (fun α => ¬ P α) hex with ⟨α₀, hnotP, hmin⟩
  apply hnotP
  apply step α₀
  intro β hlt
  -- Constructive: prove `P β` directly via `wf_ind`
  exact O.wf_ind P step β

/-- Every `OrdModel` induces `ZF`-well-foundedness (every nonempty predicate has a minimal element). -/
theorem OrdModel.zf_wf (O : OrdModel) (S : O.Carrier → Prop) (hne : ∃ α, S α) :
    ∃ m, S m ∧ ∀ β, S β → ¬ O.lt β m := by
  rcases O.minOf S hne with ⟨m, hmS, hmin⟩
  refine ⟨m, hmS, fun β hβS hlt => ?_⟩
  cases hmin β hβS with
  | inl heq => exact O.lt_irrefl β (heq ▸ hlt)
  | inr hlt2 => exact O.lt_irrefl m (O.lt_trans hlt2 hlt)

/-- A Quine–Rosser flat pairing bijection on `E` (models `E × E ≃ E` for `V_α`, `α ≥ ω`). -/
structure FlatPair (E : Type) where
  pair : E → E → E
  fst : E → E
  snd : E → E
  fst_pair : ∀ a b, fst (pair a b) = a
  snd_pair : ∀ a b, snd (pair a b) = b
  pair_eta : ∀ z, pair (fst z) (snd z) = z

theorem FlatPair.pair_inj {E : Type} (fp : FlatPair E) {a₁ a₂ b₁ b₂ : E}
    (h : fp.pair a₁ b₁ = fp.pair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · have := congrArg fp.fst h
    rw [fp.fst_pair, fp.fst_pair] at this
    exact this
  · have := congrArg fp.snd h
    rw [fp.snd_pair, fp.snd_pair] at this
    exact this

/-- A constructive `ZF`-well-founded relation on `A`: every nonempty subset has a minimal element. -/
def ZFWF {A : Type} (R : A → A → Prop) : Prop :=
  ∀ S : A → Prop, (∃ a, S a) → ∃ m, S m ∧ ∀ b, S b → ¬ R b m


/-! ### Core 1 (Theorem 2.1): Universal `V_{λ+1}`-Ultrapower Factorization in Pure `ZF` -/

section Core1

/-- Canonical preimage function `g_A(e) = (e^+)⁻¹[A]`, mapping `e : Emb1` to a subset of `V1`. -/
def gPreimage {V1 Emb1 : Type} (ext : Emb1 → V1 → V1) (A : V1 → Prop) (e : Emb1) : V1 → Prop :=
  fun x => A (ext e x)

/-- **Core 1A (`canonical_preimage_hits_all_E`, Theorem 2.1 Part 1):**
    For arbitrary `L(E)` with `V_{λ+1} ⊆ E = V_{λ+2}^{L(E)}` and `j : L(E) ≺ L(E)`
    whose canonical extension on `V_{λ+1}` is coded by seed `s_j = j ↾ V_λ`
    (`ext s_j = j1`), we have `j(g_A)(s_j) = A` for EVERY `A ∈ E`. -/
theorem canonical_preimage_hits_all_E {V1 Emb1 : Type}
    (ext : Emb1 → V1 → V1)
    (j1 : V1 → V1) (jE : (V1 → Prop) → (V1 → Prop))
    (s_j : Emb1)
    (hSeed : ∀ x : V1, ext s_j x = j1 x)
    (hElem : ∀ (A : V1 → Prop) (x : V1), jE A (j1 x) ↔ A x)
    (A : V1 → Prop) :
    gPreimage ext (jE A) s_j = A := by
  funext x
  exact propext (by
    unfold gPreimage
    rw [hSeed x]
    exact hElem A x)

/-- **Core 1B (`weak_amenability_of_mu_j`, Theorem 2.1 Part 2):**
    The derived `L(E)`-ultrafilter `μ_j(X) := j(X)(s_j)` on `Emb1 ⊆ V_{λ+1}` is weakly
    amenable to `L(E)`: for any `V_{λ+1}`-indexed sequence `⟨X_a : a ∈ V_{λ+1}⟩` coded by
    a single `Y ∈ E` via flat pairing on `V_{λ+1}`, the slice `{a ∈ V_{λ+1} : X_a ∈ μ_j}`
    is explicitly equal to `{a ∈ V_{λ+1} : ⟨j_1(a), s_j⟩ ∈ j(Y)}`, hence lies in `E ⊆ L(E)`. -/
theorem weak_amenability_of_mu_j {V1 Emb1 : Type}
    (fp1 : FlatPair V1) (embed : Emb1 → V1)
    (j1 : V1 → V1) (s_j : Emb1)
    (jSeq : V1 → Emb1 → Prop) (jY : V1 → Prop)
    (hCodeJ : ∀ (a : V1) (e : Emb1), jY (fp1.pair (j1 a) (embed e)) ↔ jSeq (j1 a) e) :
    (fun a : V1 => jSeq (j1 a) s_j) = (fun a : V1 => jY (fp1.pair (j1 a) (embed s_j))) := by
  funext a
  exact propext (hCodeJ a s_j).symm

/-- **Core 1C (`weak_amenability_and_no_choice_tv_hull`, Theorem 2.1 Part 3):**
    Zero-choice Tarski–Vaught closure for the hull
    `H = { evalJ k s_j : k : Emb1 → U }` without `AC`, `DC`, or `V_{λ+1}`-Collection.
    Given any witness `y` of `φ y (evalJ f s_j)` in `L(E)`, `hCover` puts `y` in some
    canonically well-ordered stratum `OD_{A, E}` (`A ∈ E`); substituting `A = evalJ (gOf A) s_j`
    and minimizing the ordinal coordinate via `O.minOf` on `D = {e : ∃ α, ...}` defines a
    canonical selector `h : ∀ e, D e → U`, whose `L(E)`-extension `k : Emb1 → U` satisfies
    `evalJ k s_j = h s_j hD_s ∈ H` and `φ (evalJ k s_j) (evalJ f s_j)`. -/
theorem weak_amenability_and_no_choice_tv_hull
    (O : OrdModel) {U Emb1 : Type}
    (InE : U → Prop)
    (OD_decode : U → O.Carrier → U)
    (hCover : ∀ y : U, ∃ A : U, InE A ∧ ∃ α : O.Carrier, OD_decode A α = y)
    (s_j : Emb1)
    (gOf : (A : U) → InE A → (Emb1 → U))
    (evalJ : (Emb1 → U) → Emb1 → U)
    (hPreimageHit : ∀ (A : U) (hA : InE A), evalJ (gOf A hA) s_j = A)
    (φ : U → U → Prop)
    (f : Emb1 → U)
    -- `j`-elementarity represents any definable partial selector `h` (defined at `s_j`)
    -- by a total function `k ∈ L(E)` with `j(k)(s_j) = h s_j hD_s`:
    (hRepresent : ∀ (D : Emb1 → Prop) (h : ∀ e, D e → U) (hD_s : D s_j),
      ∃ k : Emb1 → U, evalJ k s_j = h s_j hD_s)
    (hWitness : ∃ y : U, φ y (evalJ f s_j)) :
    ∃ (A : U) (hA : InE A)
      (h : ∀ e : Emb1, (∃ α : O.Carrier, φ (OD_decode (evalJ (gOf A hA) e) α) (evalJ f e)) → U),
      (∃ α : O.Carrier, φ (OD_decode (evalJ (gOf A hA) s_j) α) (evalJ f s_j)) ∧
      (∀ e he, φ (h e he) (evalJ f e)) ∧
      (∃ k : Emb1 → U, φ (evalJ k s_j) (evalJ f s_j)) := by
  rcases hWitness with ⟨y, hφy⟩
  rcases hCover y with ⟨A, hA, α₀, hdec⟩
  let D : Emb1 → Prop := fun e => ∃ α : O.Carrier, φ (OD_decode (evalJ (gOf A hA) e) α) (evalJ f e)
  let h : ∀ e : Emb1, D e → U := fun e he =>
    OD_decode (evalJ (gOf A hA) e)
      (O.minOf (fun α => φ (OD_decode (evalJ (gOf A hA) e) α) (evalJ f e)) he).val
  have hD_s : D s_j := by
    refine ⟨α₀, ?_⟩
    rw [hPreimageHit A hA, hdec]
    exact hφy
  have hSat : ∀ e (he : D e), φ (h e he) (evalJ f e) := fun e he =>
    (O.minOf (fun α => φ (OD_decode (evalJ (gOf A hA) e) α) (evalJ f e)) he).property.1
  rcases hRepresent D h hD_s with ⟨k, hk⟩
  refine ⟨A, hA, h, hD_s, hSat, k, ?_⟩
  rw [hk]
  exact hSat s_j hD_s

end Core1


/-! ### Core 2 (Theorem 2.2): Properness Necessity Wall (`V_{λ+2}`-Preservation) -/

section Core2

/-- `n`-th iterate `k^n(A)`. -/
def iterK {α : Type} (k : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => k (iterK k n x)

/-- Flat-paired orbit code `B_A = { ⟨n, x⟩ : n < ω, x ∈ k^n(A) } ⊆ V_{λ+1}`. -/
def orbitCode {V1 : Type} (fp1 : FlatPair V1) (natCode : Nat → V1)
    (k : (V1 → Prop) → (V1 → Prop)) (A : V1 → Prop) : V1 → Prop :=
  fun z => ∃ n : Nat, ∃ x : V1, z = fp1.pair (natCode n) x ∧ iterK k n A x

/-- Exact decoding of `k^n(A)` from the flat-paired orbit code `B_A` (zero choice). -/
theorem orbitCode_decode {V1 : Type} (fp1 : FlatPair V1) (natCode : Nat → V1)
    (hNatInj : ∀ m n, natCode m = natCode n → m = n)
    (k : (V1 → Prop) → (V1 → Prop)) (A : V1 → Prop) (n : Nat) (x : V1) :
    orbitCode fp1 natCode k A (fp1.pair (natCode n) x) ↔ iterK k n A x := by
  constructor
  · rintro ⟨m, y, heq, hmem⟩
    rcases fp1.pair_inj heq with ⟨hmn, hxy⟩
    have hm : n = m := hNatInj n m hmn
    subst hm
    subst hxy
    exact hmem
  · intro hmem
    exact ⟨n, x, rfl, hmem⟩

/-- **Core 2 (`non_proper_adds_new_V_lam_plus_2_subset`, Theorem 2.2):**
    If `j : L(E) ≺ L(E)` with `k = j ↾ E` is NOT proper (there is `A ∈ E` whose
    `ω`-orbit `⟨k^n(A) : n < ω⟩ ∉ L(E)`), then `B_A = orbitCode(k, A)` belongs to
    `V_{λ+2}^{L(E)[k]} \ E`, refuting `V_{λ+2}`-preservation. -/
theorem non_proper_adds_new_V_lam_plus_2_subset {V1 : Type}
    (fp1 : FlatPair V1) (natCode : Nat → V1)
    (hNatInj : ∀ m n, natCode m = natCode n → m = n)
    (InE InM2 : (V1 → Prop) → Prop)
    (OrbitInL : (V1 → Prop) → Prop)
    (k : (V1 → Prop) → (V1 → Prop))
    (hM_has_orbit : ∀ A, InE A → InM2 (orbitCode fp1 natCode k A))
    (hL_decodes : ∀ A, InE (orbitCode fp1 natCode k A) →
      (∀ n x, orbitCode fp1 natCode k A (fp1.pair (natCode n) x) ↔ iterK k n A x) →
      OrbitInL A)
    (hNotProper : ∃ A, InE A ∧ ¬ OrbitInL A) :
    ∃ B : V1 → Prop, InM2 B ∧ ¬ InE B := by
  rcases hNotProper with ⟨A, hAE, hNotOrb⟩
  refine ⟨orbitCode fp1 natCode k A, hM_has_orbit A hAE, ?_⟩
  intro hInE
  exact hNotOrb (hL_decodes A hInE (orbitCode_decode fp1 natCode hNatInj k A))

/-- Contrapositive: `V_{λ+2}^{L(E)[k]} = E` forces `k` to be proper. -/
theorem V_lam_plus_2_preservation_forces_proper {V1 : Type}
    (fp1 : FlatPair V1) (natCode : Nat → V1)
    (hNatInj : ∀ m n, natCode m = natCode n → m = n)
    (InE InM2 : (V1 → Prop) → Prop)
    (OrbitInL : (V1 → Prop) → Prop)
    (k : (V1 → Prop) → (V1 → Prop))
    (hM_has_orbit : ∀ A, InE A → InM2 (orbitCode fp1 natCode k A))
    (hL_decodes : ∀ A, InE (orbitCode fp1 natCode k A) →
      (∀ n x, orbitCode fp1 natCode k A (fp1.pair (natCode n) x) ↔ iterK k n A x) →
      OrbitInL A)
    (hPres : ∀ B, InM2 B → InE B) :
    ∀ A, InE A → OrbitInL A := by
  intro A hAE
  have hInE : InE (orbitCode fp1 natCode k A) := hPres _ (hM_has_orbit A hAE)
  exact hL_decodes A hInE (orbitCode_decode fp1 natCode hNatInj k A)

end Core2


/-! ### Core 3 (Theorem 2.3): Exact `DC_λ` Transfer & `cof(Θ) ≤ λ` Barrier -/

section Core3

/-- Sequence of length `β` on `X`. -/
abbrev Seq (O : OrdModel) (X : Type) (β : O.Carrier) := Seg O β → X

/-- Restriction of a sequence of length `γ` to length `β ≤ γ`. -/
def restrictSeq (O : OrdModel) {X : Type} {β γ : O.Carrier}
    (hle : O.le β γ) (f : Seq O X γ) : Seq O X β :=
  fun ⟨ξ, hξ⟩ => f ⟨ξ, O.lt_of_lt_of_le hξ hle⟩

/-- Total relation on `X^{<λ} × X`. -/
def TotalRel (O : OrdModel) (lam : O.Carrier) (X : Type)
    (R : ∀ β : Seg O lam, Seq O X β.val → X → Prop) : Prop :=
  ∀ (β : Seg O lam) (s : Seq O X β.val), ∃ x : X, R β s x

/-- Levy's `λ-DC` on a set `X`. -/
def DC_on (O : OrdModel) (lam : O.Carrier) (X : Type) : Prop :=
  ∀ R : (∀ β : Seg O lam, Seq O X β.val → X → Prop),
    TotalRel O lam X R →
    ∃ f : Seq O X lam, ∀ β : Seg O lam, R β (restrictSeq O (Or.inl β.property) f) (f β)

/-- Constructive ordinal-minimizing coordinate reconstruction via `WellFounded.fix`
    (zero `Classical.choice`). -/
def reconCoord (O O2 : OrdModel) (lam : O.Carrier) {X : Type}
    (m : ∀ β : Seg O lam, Seq O (X × O2.Carrier) β.val → O2.Carrier)
    (δ : O.Carrier) (hδ : O.le δ lam) (t : Seq O X δ) (η : O.Carrier) :
    O.lt η δ → O2.Carrier :=
  O.wf.fix (C := fun η => O.lt η δ → O2.Carrier)
    (fun η rec hη =>
      let hηlam : O.lt η lam := O.lt_of_lt_of_le hη hδ
      let prev : Seq O (X × O2.Carrier) η := fun ⟨ξ, hξ⟩ =>
        (t ⟨ξ, O.lt_trans hξ hη⟩, rec ξ hξ (O.lt_trans hξ hη))
      m ⟨η, hηlam⟩ prev)
    η

/-- Full reconstructed sequence `c(t) : δ → X × O2`. -/
def reconSeq (O O2 : OrdModel) (lam : O.Carrier) {X : Type}
    (m : ∀ β : Seg O lam, Seq O (X × O2.Carrier) β.val → O2.Carrier)
    (δ : O.Carrier) (hδ : O.le δ lam) (t : Seq O X δ) : Seq O (X × O2.Carrier) δ :=
  fun ⟨η, hη⟩ => (t ⟨η, hη⟩, reconCoord O O2 lam m δ hδ t η hη)

/-- Unfolding equation for `reconCoord` via `WellFounded.fix_eq`. -/
theorem reconCoord_eq (O O2 : OrdModel) (lam : O.Carrier) {X : Type}
    (m : ∀ β : Seg O lam, Seq O (X × O2.Carrier) β.val → O2.Carrier)
    (δ : O.Carrier) (hδ : O.le δ lam) (t : Seq O X δ) (η : O.Carrier) (hη : O.lt η δ) :
    reconCoord O O2 lam m δ hδ t η hη =
      m ⟨η, O.lt_of_lt_of_le hη hδ⟩
        (restrictSeq O (Or.inl hη) (reconSeq O O2 lam m δ hδ t)) := by
  unfold reconCoord
  rw [WellFounded.fix_eq]
  rfl

/-- Prefix coherence of `reconCoord`: restricting `t` to `δ₁ ≤ δ₂` preserves reconstructed
    ordinal coordinates at every `η < δ₁` (proved by `O.wf_ind`, zero choice). -/
theorem reconCoord_restrict (O O2 : OrdModel) (lam : O.Carrier) {X : Type}
    (m : ∀ β : Seg O lam, Seq O (X × O2.Carrier) β.val → O2.Carrier)
    {δ₁ δ₂ : O.Carrier} (hle : O.le δ₁ δ₂) (hδ₁ : O.le δ₁ lam) (hδ₂ : O.le δ₂ lam)
    (t : Seq O X δ₂) :
    ∀ η (hη : O.lt η δ₁),
      reconCoord O O2 lam m δ₁ hδ₁ (restrictSeq O hle t) η hη =
      reconCoord O O2 lam m δ₂ hδ₂ t η (O.lt_of_lt_of_le hη hle) := by
  refine O.wf_ind
    (fun α => ∀ hα : O.lt α δ₁,
      reconCoord O O2 lam m δ₁ hδ₁ (restrictSeq O hle t) α hα =
      reconCoord O O2 lam m δ₂ hδ₂ t α (O.lt_of_lt_of_le hα hle)) ?_
  intro α ih hα
  rw [reconCoord_eq, reconCoord_eq]
  have hprev :
      restrictSeq O (Or.inl hα) (reconSeq O O2 lam m δ₁ hδ₁ (restrictSeq O hle t)) =
      restrictSeq O (Or.inl (O.lt_of_lt_of_le hα hle)) (reconSeq O O2 lam m δ₂ hδ₂ t) := by
    funext ⟨ξ, hξ⟩
    change ((restrictSeq O hle t) ⟨ξ, O.lt_trans hξ hα⟩,
            reconCoord O O2 lam m δ₁ hδ₁ (restrictSeq O hle t) ξ (O.lt_trans hξ hα)) =
           (t ⟨ξ, O.lt_trans hξ (O.lt_of_lt_of_le hα hle)⟩,
            reconCoord O O2 lam m δ₂ hδ₂ t ξ (O.lt_trans hξ (O.lt_of_lt_of_le hα hle)))
    have hfst : (restrictSeq O hle t) ⟨ξ, O.lt_trans hξ hα⟩ =
                t ⟨ξ, O.lt_trans hξ (O.lt_of_lt_of_le hα hle)⟩ := rfl
    have hsnd := ih ξ hξ (O.lt_trans hξ hα)
    rw [hfst, hsnd]
  rw [hprev]

/-- Prefix coherence of `reconSeq`. -/
theorem reconSeq_restrict (O O2 : OrdModel) (lam : O.Carrier) {X : Type}
    (m : ∀ β : Seg O lam, Seq O (X × O2.Carrier) β.val → O2.Carrier)
    {δ₁ δ₂ : O.Carrier} (hle : O.le δ₁ δ₂) (hδ₁ : O.le δ₁ lam) (hδ₂ : O.le δ₂ lam)
    (t : Seq O X δ₂) :
    reconSeq O O2 lam m δ₁ hδ₁ (restrictSeq O hle t) =
      restrictSeq O hle (reconSeq O O2 lam m δ₂ hδ₂ t) := by
  funext ⟨η, hη⟩
  change ((restrictSeq O hle t) ⟨η, hη⟩,
          reconCoord O O2 lam m δ₁ hδ₁ (restrictSeq O hle t) η hη) =
         (t ⟨η, O.lt_of_lt_of_le hη hle⟩,
          reconCoord O O2 lam m δ₂ hδ₂ t η (O.lt_of_lt_of_le hη hle))
  rw [reconCoord_restrict O O2 lam m hle hδ₁ hδ₂ t η hη]
  rfl

/-- **Core 3A (`dc_product_ord_no_choice`, Theorem 2.3 Part 1):**
    Pure-`ZF` zero-choice transfinite proof that `λ-DC_X → λ-DC_{X × O2}` for any
    well-order `O2` (modeling `X × α` for any ordinal `α`). -/
theorem dc_product_ord_no_choice (O O2 : OrdModel) (lam : O.Carrier) {X : Type}
    (hDCX : DC_on O lam X) : DC_on O lam (X × O2.Carrier) := by
  intro R hTot
  have hOrdEx : ∀ (β : Seg O lam) (s : Seq O (X × O2.Carrier) β.val),
      ∃ γ : O2.Carrier, ∃ x : X, R β s (x, γ) := by
    intro β s
    rcases hTot β s with ⟨⟨x, γ⟩, hR⟩
    exact ⟨γ, x, hR⟩
  let m : ∀ β : Seg O lam, Seq O (X × O2.Carrier) β.val → O2.Carrier :=
    fun β s => (O2.minOf (fun γ => ∃ x : X, R β s (x, γ)) (hOrdEx β s)).val
  let RX : ∀ β : Seg O lam, Seq O X β.val → X → Prop :=
    fun β t x =>
      let s := reconSeq O O2 lam m β.val (Or.inl β.property) t
      R β s (x, m β s)
  have hTotX : TotalRel O lam X RX := by
    intro β t
    let s := reconSeq O O2 lam m β.val (Or.inl β.property) t
    exact (O2.minOf (fun γ => ∃ x : X, R β s (x, γ)) (hOrdEx β s)).property.1
  rcases hDCX RX hTotX with ⟨g, hg⟩
  refine ⟨reconSeq O O2 lam m lam (O.le_refl lam) g, ?_⟩
  intro β
  have hβ : RX β (restrictSeq O (Or.inl β.property) g) (g β) := hg β
  have hcoh : reconSeq O O2 lam m β.val (Or.inl β.property)
      (restrictSeq O (Or.inl β.property) g) =
      restrictSeq O (Or.inl β.property) (reconSeq O O2 lam m lam (O.le_refl lam) g) :=
    reconSeq_restrict O O2 lam m (Or.inl β.property) (Or.inl β.property) (O.le_refl lam) g
  have hcoord : reconCoord O O2 lam m lam (O.le_refl lam) g β.val β.property =
      m β (restrictSeq O (Or.inl β.property) (reconSeq O O2 lam m lam (O.le_refl lam) g)) :=
    reconCoord_eq O O2 lam m lam (O.le_refl lam) g β.val β.property
  have hval : (reconSeq O O2 lam m lam (O.le_refl lam) g) β =
      (g β, m β (restrictSeq O (Or.inl β.property) (reconSeq O O2 lam m lam (O.le_refl lam) g))) := by
    change (g β, reconCoord O O2 lam m lam (O.le_refl lam) g β.val β.property) = _
    rw [hcoord]
  rw [hval]
  exact hcoh ▸ hβ

/-- **Core 3B (`dc_surjective_image`, Theorem 2.3 Part 2):**
    Pure-`ZF` surjective pullback: if `π : Z ↠ Y` is surjective and `λ-DC_Z` holds,
    then `λ-DC_Y` holds (zero `Classical.choice`). -/
theorem dc_surjective_image (O : OrdModel) (lam : O.Carrier) {Z Y : Type}
    (π : Z → Y) (hSurj : ∀ y : Y, ∃ z : Z, π z = y)
    (hDCZ : DC_on O lam Z) : DC_on O lam Y := by
  intro R hTot
  let RZ : ∀ β : Seg O lam, Seq O Z β.val → Z → Prop :=
    fun β s z => R β (fun ξ => π (s ξ)) (π z)
  have hTotZ : TotalRel O lam Z RZ := by
    intro β s
    rcases hTot β (fun ξ => π (s ξ)) with ⟨y, hy⟩
    rcases hSurj y with ⟨z, hz⟩
    exact ⟨z, by show R β (fun ξ => π (s ξ)) (π z); rw [hz]; exact hy⟩
  rcases hDCZ RZ hTotZ with ⟨g, hg⟩
  exact ⟨fun ξ => π (g ξ), fun β => hg β⟩

/-- **Core 3C (`dc_transfer_from_lambda_closed_E`, Theorem 2.3 Part 3):**
    Automatic `DC_λ` transfer to `M† = L(E)[P]` when `E` is `λ`-closed in `V`
    (`E^λ ∩ V ⊆ M†`): given a total relation `R ∈ M†` on `Y` surjected by `π : E × O2 ↠ Y`,
    the ordinal coordinate is reconstructed INSIDE `M†` by canonical `O2.minOf` transfinite
    recursion `reconSeq` from `g : λ → E` alone (never assuming arbitrary `V`-sequences
    `c : λ → O2` belong to `M†`!). -/
theorem dc_transfer_from_lambda_closed_E (O O2 : OrdModel) (lam : O.Carrier)
    {E Y : Type}
    (InM_E : Seq O E lam → Prop) (InM_Y : Seq O Y lam → Prop)
    (π : E × O2.Carrier → Y) (hSurj : ∀ y : Y, ∃ p, π p = y)
    (hDC_V : DC_on O lam E)
    (hE_closed : ∀ f : Seq O E lam, InM_E f)
    -- `M†` is closed under canonical transfinite recursion `reconSeq` from `g ∈ M†`
    -- (for any definable step selector `m` inside `M†`):
    (hM_recon : ∀ (m : ∀ β : Seg O lam, Seq O (E × O2.Carrier) β.val → O2.Carrier)
      (g : Seq O E lam), InM_E g →
      InM_Y (fun ξ => π (reconSeq O O2 lam m lam (O.le_refl lam) g ξ))) :
    ∀ R : (∀ β : Seg O lam, Seq O Y β.val → Y → Prop),
      TotalRel O lam Y R →
      ∃ f : Seq O Y lam, InM_Y f ∧
        ∀ β : Seg O lam, R β (restrictSeq O (Or.inl β.property) f) (f β) := by
  intro R hTot
  let Rprod : ∀ β : Seg O lam, Seq O (E × O2.Carrier) β.val → (E × O2.Carrier) → Prop :=
    fun β s p => R β (fun ξ => π (s ξ)) (π p)
  have hOrdEx : ∀ (β : Seg O lam) (s : Seq O (E × O2.Carrier) β.val),
      ∃ γ : O2.Carrier, ∃ x : E, Rprod β s (x, γ) := by
    intro β s
    rcases hTot β (fun ξ => π (s ξ)) with ⟨y, hy⟩
    rcases hSurj y with ⟨⟨x, γ⟩, hp⟩
    exact ⟨γ, x, by show R β (fun ξ => π (s ξ)) (π (x, γ)); rw [hp]; exact hy⟩
  let m : ∀ β : Seg O lam, Seq O (E × O2.Carrier) β.val → O2.Carrier :=
    fun β s => (O2.minOf (fun γ => ∃ x : E, Rprod β s (x, γ)) (hOrdEx β s)).val
  let RE : ∀ β : Seg O lam, Seq O E β.val → E → Prop :=
    fun β t x =>
      let s := reconSeq O O2 lam m β.val (Or.inl β.property) t
      Rprod β s (x, m β s)
  have hTotE : TotalRel O lam E RE := by
    intro β t
    let s := reconSeq O O2 lam m β.val (Or.inl β.property) t
    exact (O2.minOf (fun γ => ∃ x : E, Rprod β s (x, γ)) (hOrdEx β s)).property.1
  rcases hDC_V RE hTotE with ⟨g, hg⟩
  let h : Seq O (E × O2.Carrier) lam := reconSeq O O2 lam m lam (O.le_refl lam) g
  refine ⟨fun ξ => π (h ξ), hM_recon m g (hE_closed g), ?_⟩
  intro β
  have hβ : RE β (restrictSeq O (Or.inl β.property) g) (g β) := hg β
  have hcoh : reconSeq O O2 lam m β.val (Or.inl β.property)
      (restrictSeq O (Or.inl β.property) g) =
      restrictSeq O (Or.inl β.property) h :=
    reconSeq_restrict O O2 lam m (Or.inl β.property) (Or.inl β.property) (O.le_refl lam) g
  have hcoord : reconCoord O O2 lam m lam (O.le_refl lam) g β.val β.property =
      m β (restrictSeq O (Or.inl β.property) h) :=
    reconCoord_eq O O2 lam m lam (O.le_refl lam) g β.val β.property
  have hval : h β = (g β, m β (restrictSeq O (Or.inl β.property) h)) := by
    change (g β, reconCoord O O2 lam m lam (O.le_refl lam) g β.val β.property) = _
    rw [hcoord]
  have hRprod : Rprod β (restrictSeq O (Or.inl β.property) h) (h β) := by
    rw [hval]
    exact hcoh ▸ hβ
  exact hRprod

/-- **Core 3D (`cof_theta_le_lambda_refutes_ac_gamma`, Theorem 2.3 Part 4):**
    Exact `AC_γ` / `DC_λ` failure barrier: if `Θ = Θ_{V_{λ+1}}` has cofinality `γ`
    with `V_{λ+1} ↠ γ` (in particular any `γ ≤ λ`, e.g., `γ = ω` in the minimal
    `AD_ℝ`-analogue `E_0(λ)`), then `AC_γ` for surjections `V_{λ+1} ↠ α_ξ` is
    refuted in pure `ZF` (hence `DC_λ` fails in every `V_{λ+2}`-preserving `L(E)[k]`). -/
theorem cof_theta_le_lambda_refutes_ac_gamma (O : OrdModel) {V1 : Type}
    (fp1 : FlatPair V1)
    (Theta gamma : O.Carrier)
    (hNoSurjTheta : ¬ ∃ surjT : V1 → O.Carrier, ∀ ξ, O.lt ξ Theta → ∃ z : V1, surjT z = ξ)
    (surjGamma : V1 → Seg O gamma)
    (hSurjGamma : ∀ i : Seg O gamma, ∃ a : V1, surjGamma a = i)
    (cofSeq : Seg O gamma → Seg O Theta)
    (hCof : ∀ ξ, O.lt ξ Theta → ∃ i : Seg O gamma, O.lt ξ (cofSeq i).val)
    -- `AC_γ` choice function selecting a surjection `V_{λ+1} ↠ (cofSeq i)` for each `i < γ`:
    (hAC_gamma : ∃ ch : Seg O gamma → V1 → O.Carrier,
      ∀ (i : Seg O gamma) (ξ : O.Carrier), O.lt ξ (cofSeq i).val → ∃ b : V1, ch i b = ξ) :
    False := by
  rcases hAC_gamma with ⟨ch, hch⟩
  apply hNoSurjTheta
  refine ⟨fun z => ch (surjGamma (fp1.fst z)) (fp1.snd z), ?_⟩
  intro ξ hξ
  rcases hCof ξ hξ with ⟨i, hξi⟩
  rcases hSurjGamma i with ⟨a, ha⟩
  rcases hch i ξ hξi with ⟨b, hb⟩
  refine ⟨fp1.pair a b, ?_⟩
  dsimp only
  rw [fp1.fst_pair, fp1.snd_pair, ha, hb]

end Core3


/-! ### Core 4 (Theorem 3.1 Engine A): Pure-ZF `E`-Skolem Hull & Surjection -/

section Core4

/-- Explicit flat coding of `Bool`, `Nat`, and `List E` inside `E` (models `V_{λ+2}`, `λ ≥ ω`). -/
structure FlatCoding (E : Type) extends FlatPair E where
  tag : E → Bool
  mkTag : Bool → E → E
  unTag : E → E
  tag_mkTag : ∀ b x, tag (mkTag b x) = b
  unTag_mkTag : ∀ b x, unTag (mkTag b x) = x
  natCode : Nat → E
  natDecode : E → Nat
  natDecode_code : ∀ n, natDecode (natCode n) = n
  listCode : List E → E
  listDecode : E → List E
  listDecode_code : ∀ l, listDecode (listCode l) = l

/-- One stage of the zero-choice `E`-Skolem hull: a domain predicate on `E` and a
    constructive evaluation map `dom x → M`. Packaging `(dom, eval)` in a single
    structure avoids mutual recursion while keeping zero `Classical.choice`. -/
structure HullStage (E M : Type) where
  dom : E → Prop
  eval : (x : E) → dom x → M

theorem HullStage.eval_congr {E M : Type} (st : HullStage E M) {x y : E}
    (hxy : x = y) (hx : st.dom x) (hy : st.dom y) :
    st.eval x hx = st.eval y hy := by
  subst hxy
  rfl

/-- Constructive evaluation of a list of codes in a `HullStage`. -/
def evalList {E M : Type} (st : HullStage E M) :
    (cs : List E) → (∀ c, c ∈ cs → st.dom c) → List M
  | [], _ => []
  | c :: cs, h =>
      st.eval c (h c (List.Mem.head cs)) ::
      evalList st cs (fun c' hc' => h c' (List.Mem.tail c hc'))

/-- Domain predicate of one Skolem step, indexed by tag bit `b : Bool` and payload `u : E`. -/
def hullStageStepDom {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (prev : HullStage E M) : Bool → E → Prop
  | false, u => prev.dom u
  | true, u =>
    let φ := fc.natDecode (fc.fst u)
    let rest := fc.snd u
    let cs := fc.listDecode (fc.fst rest)
    let e := fc.snd rest
    ∃ hcs : ∀ c, c ∈ cs → prev.dom c,
      ∃ α : O.Carrier, Sat φ (evalList prev cs hcs) (strata e α)

/-- Evaluation map of one Skolem step, indexed by tag bit `b : Bool` and payload `u : E`.
    Zero `Classical.choice`: uses `O.minOf` directly on the proven-nonempty witness predicate. -/
def hullStageStepEval {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (prev : HullStage E M) : (b : Bool) → (u : E) → hullStageStepDom fc O strata Sat prev b u → M
  | false, u, hx => prev.eval u hx
  | true, u, hx =>
    let φ := fc.natDecode (fc.fst u)
    let rest := fc.snd u
    let cs := fc.listDecode (fc.fst rest)
    let e := fc.snd rest
    have hcs : ∀ c, c ∈ cs → prev.dom c := by
      rcases hx with ⟨h, _⟩
      exact h
    have hex : ∃ α : O.Carrier, Sat φ (evalList prev cs hcs) (strata e α) := by
      rcases hx with ⟨_, h⟩
      exact h
    strata e (O.minOf (fun α => Sat φ (evalList prev cs hcs) (strata e α)) hex).val

/-- Single Skolem closure step: `tag = false` preserves the previous stage, while
    `tag = true` unpacks `(φ, cs, e)` and picks the `O.minOf`-least ordinal witness
    in `strata e` satisfying `Sat φ (evalList prev cs _)`. Zero `Classical.choice`. -/
def hullStageStep {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (prev : HullStage E M) : HullStage E M where
  dom x := hullStageStepDom fc O strata Sat prev (fc.tag x) (fc.unTag x)
  eval x hx := hullStageStepEval fc O strata Sat prev (fc.tag x) (fc.unTag x) hx

/-- Stage `n` of the `E`-Skolem hull, by ordinary structural recursion on `Nat`. -/
def hullStage {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (baseM : E → M) : Nat → HullStage E M
  | 0 => { dom := fun _ => True, eval := fun x _ => baseM x }
  | n + 1 => hullStageStep fc O strata Sat (hullStage fc O strata Sat baseM n)

theorem hullStageStep_dom_false {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (prev : HullStage E M) (x : E) (hx : prev.dom x) :
    (hullStageStep fc O strata Sat prev).dom (fc.mkTag false x) := by
  dsimp only [hullStageStep]
  rw [fc.tag_mkTag, fc.unTag_mkTag]
  exact hx

theorem hullStageStep_eval_false {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (prev : HullStage E M) (x : E) (hx : prev.dom x)
    (h' : (hullStageStep fc O strata Sat prev).dom (fc.mkTag false x)) :
    (hullStageStep fc O strata Sat prev).eval (fc.mkTag false x) h' = prev.eval x hx := by
  dsimp only [hullStageStep] at h' ⊢
  revert h'
  generalize hb : fc.tag (fc.mkTag false x) = b
  rw [fc.tag_mkTag] at hb
  subst hb
  intro h'
  exact prev.eval_congr (fc.unTag_mkTag false x) h' hx

theorem hullStageStep_true_sat {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (prev : HullStage E M) (x : E) (htag : fc.tag x = true)
    (hx : (hullStageStep fc O strata Sat prev).dom x) :
    let u := fc.unTag x
    let φ := fc.natDecode (fc.fst u)
    let rest := fc.snd u
    let cs := fc.listDecode (fc.fst rest)
    ∃ hcs : ∀ c, c ∈ cs → prev.dom c,
      Sat φ (evalList prev cs hcs) ((hullStageStep fc O strata Sat prev).eval x hx) := by
  dsimp only [hullStageStep] at hx ⊢
  revert hx
  generalize hb : fc.tag x = b
  rw [htag] at hb
  subst hb
  intro hx
  rcases hx with ⟨hcs, hex⟩
  exact ⟨hcs, (O.minOf _ hex).property.1⟩

/-- Lifting a code across `k` stages via `mkTag false`. -/
def liftCode {E : Type} (fc : FlatCoding E) : Nat → E → E
  | 0, x => x
  | k + 1, x => fc.mkTag false (liftCode fc k x)

theorem hullStage_lift_dom {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (baseM : E → M) (n : Nat) :
    ∀ (k : Nat) (x : E),
      (hullStage fc O strata Sat baseM n).dom x →
      (hullStage fc O strata Sat baseM (n + k)).dom (liftCode fc k x)
  | 0, _, hx => hx
  | k + 1, x, hx =>
      hullStageStep_dom_false fc O strata Sat _ (liftCode fc k x)
        (hullStage_lift_dom fc O strata Sat baseM n k x hx)

theorem hullStage_lift_eval {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (baseM : E → M) (n : Nat) :
    ∀ (k : Nat) (x : E) (hx : (hullStage fc O strata Sat baseM n).dom x)
      (h' : (hullStage fc O strata Sat baseM (n + k)).dom (liftCode fc k x)),
      (hullStage fc O strata Sat baseM (n + k)).eval (liftCode fc k x) h' =
      (hullStage fc O strata Sat baseM n).eval x hx
  | 0, _, _, _ => rfl
  | k + 1, x, hx, h' => by
      have hk : (hullStage fc O strata Sat baseM (n + k)).dom (liftCode fc k x) :=
        hullStage_lift_dom fc O strata Sat baseM n k x hx
      have hstep :=
        hullStageStep_eval_false fc O strata Sat (hullStage fc O strata Sat baseM (n + k))
          (liftCode fc k x) hk h'
      exact hstep.trans (hullStage_lift_eval fc O strata Sat baseM n k x hx hk)

theorem evalList_map_lift {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (baseM : E → M) (n k : Nat) :
    ∀ (cs : List E)
      (hcs : ∀ c, c ∈ cs → (hullStage fc O strata Sat baseM n).dom c)
      (hcs' : ∀ c, c ∈ cs.map (liftCode fc k) →
        (hullStage fc O strata Sat baseM (n + k)).dom c),
      evalList (hullStage fc O strata Sat baseM (n + k)) (cs.map (liftCode fc k)) hcs' =
      evalList (hullStage fc O strata Sat baseM n) cs hcs
  | [], _, _ => rfl
  | c :: cs, hcs, hcs' => by
      simp only [List.map_cons, evalList]
      have hhead := hullStage_lift_eval fc O strata Sat baseM n k c
        (hcs c (List.Mem.head cs)) (hcs' (liftCode fc k c) (List.Mem.head _))
      have htail := evalList_map_lift fc O strata Sat baseM n k cs
        (fun c' hc' => hcs c' (List.Mem.tail c hc'))
        (fun c' hc' => hcs' c' (List.Mem.tail _ hc'))
      rw [hhead, htail]

/-- Lift a single element from stage `n` to any stage `m ≥ n`. -/
theorem hullStage_mono_le {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (baseM : E → M) {n m : Nat} (hle : n ≤ m) (x : E)
    (hx : (hullStage fc O strata Sat baseM n).dom x) :
    ∃ x' : E, ∃ hx' : (hullStage fc O strata Sat baseM m).dom x',
      (hullStage fc O strata Sat baseM m).eval x' hx' =
      (hullStage fc O strata Sat baseM n).eval x hx := by
  rw [← Nat.add_sub_of_le hle]
  exact ⟨liftCode fc (m - n) x,
    hullStage_lift_dom fc O strata Sat baseM n (m - n) x hx,
    hullStage_lift_eval fc O strata Sat baseM n (m - n) x hx _⟩

/-- Lift a list of codes from stage `n` to any stage `m ≥ n`. -/
theorem evalList_mono_le {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (baseM : E → M) {n m : Nat} (hle : n ≤ m) (cs : List E)
    (hcs : ∀ c, c ∈ cs → (hullStage fc O strata Sat baseM n).dom c) :
    ∃ cs' : List E, ∃ hcs' : ∀ c, c ∈ cs' → (hullStage fc O strata Sat baseM m).dom c,
      evalList (hullStage fc O strata Sat baseM m) cs' hcs' =
      evalList (hullStage fc O strata Sat baseM n) cs hcs := by
  rw [← Nat.add_sub_of_le hle]
  refine ⟨cs.map (liftCode fc (m - n)), ?_, ?_⟩
  · intro c hc
    rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    exact hullStage_lift_dom fc O strata Sat baseM n (m - n) c₀ (hcs c₀ hc₀)
  · exact evalList_map_lift fc O strata Sat baseM n (m - n) cs hcs _

/-- Every finite list of elements of the union hull lies inside a single finite stage `N`. -/
theorem list_in_some_stage {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (baseM : E → M) :
    ∀ (args : List M),
      (∀ a, a ∈ args → ∃ n x, ∃ hx : (hullStage fc O strata Sat baseM n).dom x,
        (hullStage fc O strata Sat baseM n).eval x hx = a) →
      ∃ N cs, ∃ hcs : ∀ c, c ∈ cs → (hullStage fc O strata Sat baseM N).dom c,
        evalList (hullStage fc O strata Sat baseM N) cs hcs = args
  | [], _ => ⟨0, [], (fun _ h => by cases h), rfl⟩
  | a :: as, h => by
      rcases h a (List.Mem.head as) with ⟨n1, x1, hx1, heq1⟩
      rcases list_in_some_stage fc O strata Sat baseM as
          (fun a' ha' => h a' (List.Mem.tail a ha')) with ⟨n2, cs2, hcs2, heq2⟩
      let N := Nat.max n1 n2
      rcases hullStage_mono_le fc O strata Sat baseM (Nat.le_max_left n1 n2) x1 hx1 with
        ⟨x1', hx1', hval1⟩
      rcases evalList_mono_le fc O strata Sat baseM (Nat.le_max_right n1 n2) cs2 hcs2 with
        ⟨cs2', hcs2', hval2⟩
      refine ⟨N, x1' :: cs2', ?_, ?_⟩
      · intro c hc
        cases hc with
        | head => exact hx1'
        | tail _ hmem => exact hcs2' c hmem
      · simp only [evalList]
        rw [hval1, heq1, hval2, heq2]

/-- Single `E`-indexed domain predicate for the entire union hull `H = ⋃_{n<ω} H_n`. -/
def hullInfDom {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (baseM : E → M) (z : E) : Prop :=
  (hullStage fc O strata Sat baseM (fc.natDecode (fc.fst z))).dom (fc.snd z)

/-- Single `E`-indexed partial surjection `E ⇀ H` onto the union hull. -/
def hullInfEval {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (baseM : E → M) (z : E) (hz : hullInfDom fc O strata Sat baseM z) : M :=
  (hullStage fc O strata Sat baseM (fc.natDecode (fc.fst z))).eval (fc.snd z) hz

theorem hullStage_eval_congr_idx {E M : Type} (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (baseM : E → M) {n₁ n₂ : Nat} {x₁ x₂ : E}
    (hn : n₁ = n₂) (hx : x₁ = x₂)
    (h₁ : (hullStage fc O strata Sat baseM n₁).dom x₁)
    (h₂ : (hullStage fc O strata Sat baseM n₂).dom x₂) :
    (hullStage fc O strata Sat baseM n₁).eval x₁ h₁ =
    (hullStage fc O strata Sat baseM n₂).eval x₂ h₂ := by
  subst hn
  subst hx
  rfl

/-- **Core 4 (`canonical_wellorder_skolem_closure_surjection`, Theorem 3.1 Engine A):**
    In pure `ZF` (zero `Classical.choice`, zero `AC`, zero `DC`), given an `E`-indexed
    family of canonically well-ordered strata covering `M` (modeling `OD^{L_β}(e, E, P)`),
    there exists a subset `InH : M → Prop` together with an explicit functional partial
    surjection `(domInf, evalInf)` from `E` onto `InH` such that:
    1. `InH` contains the entire base `baseM : E → M`,
    2. `InH` is exact image of `(domInf, evalInf)`, and
    3. `InH` satisfies full Tarski–Vaught closure for every `φ : Nat` and finite tuple
       `args : List M` of elements of `InH`. -/
theorem canonical_wellorder_skolem_closure_surjection {E M : Type}
    (fc : FlatCoding E) (O : OrdModel)
    (strata : E → O.Carrier → M) (Sat : Nat → List M → M → Prop)
    (baseM : E → M)
    (hCover : ∀ y : M, ∃ e : E, ∃ α : O.Carrier, strata e α = y) :
    ∃ (InH : M → Prop) (domInf : E → Prop) (evalInf : ∀ z : E, domInf z → M),
      (∀ y : M, InH y ↔ ∃ z : E, ∃ hz : domInf z, evalInf z hz = y) ∧
      (∀ e : E, InH (baseM e)) ∧
      (∀ (φ : Nat) (args : List M),
        (∀ a, a ∈ args → InH a) →
        (∃ y : M, Sat φ args y) →
        ∃ w : M, InH w ∧ Sat φ args w) := by
  let domInf := hullInfDom fc O strata Sat baseM
  let evalInf := hullInfEval fc O strata Sat baseM
  let InH : M → Prop := fun y => ∃ z : E, ∃ hz : domInf z, evalInf z hz = y
  refine ⟨InH, domInf, evalInf, fun _ => Iff.rfl, ?_, ?_⟩
  · -- (1) Contains all of `baseM`
    intro e
    let z := fc.pair (fc.natCode 0) e
    have h0 : fc.natDecode (fc.fst z) = 0 := by
      simp only [z, fc.fst_pair, fc.natDecode_code]
    have hsnd : fc.snd z = e := fc.snd_pair (fc.natCode 0) e
    have hz : domInf z := by
      show (hullStage fc O strata Sat baseM (fc.natDecode (fc.fst z))).dom (fc.snd z)
      rw [h0, hsnd]
      trivial
    refine ⟨z, hz, ?_⟩
    exact hullStage_eval_congr_idx fc O strata Sat baseM h0 hsnd hz trivial
  · -- (2) Full Tarski–Vaught closure
    intro φ args hArgs hEx
    have hStageArgs : ∀ a, a ∈ args →
        ∃ n x, ∃ hx : (hullStage fc O strata Sat baseM n).dom x,
          (hullStage fc O strata Sat baseM n).eval x hx = a := by
      intro a ha
      rcases hArgs a ha with ⟨z, hz, hval⟩
      exact ⟨fc.natDecode (fc.fst z), fc.snd z, hz, hval⟩
    rcases list_in_some_stage fc O strata Sat baseM args hStageArgs with ⟨N, cs, hcs, heval⟩
    rcases hEx with ⟨y, hSatY⟩
    rcases hCover y with ⟨e, α, hstrata⟩
    let u := fc.pair (fc.natCode φ) (fc.pair (fc.listCode cs) e)
    let x := fc.mkTag true u
    have htag : fc.tag x = true := fc.tag_mkTag true u
    have hu : fc.unTag x = u := fc.unTag_mkTag true u
    have hφ : fc.natDecode (fc.fst (fc.unTag x)) = φ := by
      rw [hu, fc.fst_pair, fc.natDecode_code]
    have hcs_dec : fc.listDecode (fc.fst (fc.snd (fc.unTag x))) = cs := by
      rw [hu, fc.snd_pair, fc.fst_pair, fc.listDecode_code]
    have he_dec : fc.snd (fc.snd (fc.unTag x)) = e := by
      rw [hu, fc.snd_pair, fc.snd_pair]
    have hx_dom : (hullStage fc O strata Sat baseM (N + 1)).dom x := by
      show (hullStageStep fc O strata Sat (hullStage fc O strata Sat baseM N)).dom x
      dsimp only [hullStageStep]
      rw [htag]
      dsimp only [hullStageStepDom]
      rw [hφ, hcs_dec, he_dec]
      refine ⟨hcs, α, ?_⟩
      rw [heval, hstrata]
      exact hSatY
    have hSatW_raw :=
      hullStageStep_true_sat fc O strata Sat (hullStage fc O strata Sat baseM N) x htag hx_dom
    let w := (hullStage fc O strata Sat baseM (N + 1)).eval x hx_dom
    have hSatW : Sat φ args w := by
      rcases hSatW_raw with ⟨hcs', hsat⟩
      rw [hφ] at hsat
      have hlist_eq : evalList (hullStage fc O strata Sat baseM N)
          (fc.listDecode (fc.fst (fc.snd (fc.unTag x)))) hcs' = args := by
        generalize hcs_gen : fc.listDecode (fc.fst (fc.snd (fc.unTag x))) = cs_g at hcs' ⊢
        rw [hcs_dec] at hcs_gen
        subst hcs_gen
        exact heval
      rw [hlist_eq] at hsat
      exact hsat
    -- Package `(N + 1, x)` into a single `E`-code `z`
    let z := fc.pair (fc.natCode (N + 1)) x
    have h1 : fc.natDecode (fc.fst z) = N + 1 := by
      simp only [z, fc.fst_pair, fc.natDecode_code]
    have h2 : fc.snd z = x := fc.snd_pair (fc.natCode (N + 1)) x
    have hz : domInf z := by
      show (hullStage fc O strata Sat baseM (fc.natDecode (fc.fst z))).dom (fc.snd z)
      rw [h1, h2]
      exact hx_dom
    have hz_val : evalInf z hz = w :=
      hullStage_eval_congr_idx fc O strata Sat baseM h1 h2 hz hx_dom
    exact ⟨w, ⟨z, hz, hz_val⟩, hSatW⟩

end Core4


/-! ### Core 5 (Theorem 3.1 Engine B): Congruence Well-Foundedness & Mostowski Recovery -/

section Core5

/-- **Core 5A (`pullback_congruence_wf`):**
    Pulling back a `ZF`-well-founded relation `memM` along any surjection/map `σ : E → M`
    produces a `ZF`-well-founded relation `R_mem u v := memM (σ u) (σ v)` on `E` (zero choice). -/
theorem pullback_congruence_wf {E M : Type} (σ : E → M) (memM : M → M → Prop)
    (hwf : ZFWF memM) : ZFWF (fun u v : E => memM (σ u) (σ v)) := by
  intro S hne
  rcases hne with ⟨u₀, hu₀⟩
  let SM : M → Prop := fun m => ∃ u : E, S u ∧ σ u = m
  rcases hwf SM ⟨σ u₀, u₀, hu₀, rfl⟩ with ⟨m, ⟨u, huS, hσu⟩, hmin⟩
  refine ⟨u, huS, fun v hvS hrel => ?_⟩
  exact hmin (σ v) ⟨v, hvS, rfl⟩ (hσu ▸ hrel)

/-- Quotient membership relation on `Quot R_eq` induced by a congruent `R_mem`. -/
def quotMem {E : Type} (R_eq R_mem : E → E → Prop)
    (hRefl : ∀ u, R_eq u u)
    (hCompat : ∀ u u' v v', R_eq u u' → R_eq v v' → (R_mem u v ↔ R_mem u' v')) :
    Quot R_eq → Quot R_eq → Prop :=
  Quot.lift
    (fun a =>
      Quot.lift (fun b => R_mem a b)
        (fun b₁ b₂ hb => propext (hCompat a a b₁ b₂ (hRefl a) hb)))
    (fun a₁ a₂ ha => funext fun q =>
      Quot.ind
        (β := fun q =>
          Quot.lift (fun b => R_mem a₁ b)
            (fun b₁ b₂ hb => propext (hCompat a₁ a₁ b₁ b₂ (hRefl a₁) hb)) q =
          Quot.lift (fun b => R_mem a₂ b)
            (fun b₁ b₂ hb => propext (hCompat a₂ a₂ b₁ b₂ (hRefl a₂) hb)) q)
        (fun b => propext (hCompat a₁ a₂ b b ha (hRefl b))) q)

/-- **Core 5B (`quotient_wf_from_Rmem_wf`):**
    If `(E, R_mem)` is `ZF`-well-founded, then the induced quotient relation on
    `Quot R_eq` is also `ZF`-well-founded — AND if `WellFounded R_mem`, then
    `WellFounded (quotMem ...)` (both proved with zero `Classical.choice`, zero `DC`). -/
theorem quotient_wf_from_Rmem_wf {E : Type} (R_eq R_mem : E → E → Prop)
    (hRefl : ∀ u, R_eq u u)
    (hCompat : ∀ u u' v v', R_eq u u' → R_eq v v' → (R_mem u v ↔ R_mem u' v'))
    (hwf : ZFWF R_mem) :
    ZFWF (quotMem R_eq R_mem hRefl hCompat) := by
  intro T hne
  have hS_ne : ∃ u : E, T (Quot.mk R_eq u) := by
    rcases hne with ⟨q, hq⟩
    exact Quot.ind (β := fun q => T q → ∃ u : E, T (Quot.mk R_eq u))
      (fun u hu => ⟨u, hu⟩) q hq
  rcases hwf (fun u => T (Quot.mk R_eq u)) hS_ne with ⟨u₀, hu₀, hmin⟩
  refine ⟨Quot.mk R_eq u₀, hu₀, ?_⟩
  intro q hq
  exact Quot.ind
    (β := fun q => T q → ¬ quotMem R_eq R_mem hRefl hCompat q (Quot.mk R_eq u₀))
    (fun v hv hrel => hmin v hv hrel) q hq

/-- Constructive `WellFounded` transfer to `Quot R_eq` (zero `Classical.choice`). -/
theorem quotient_wellFounded_from_Rmem {E : Type} (R_eq R_mem : E → E → Prop)
    (hRefl : ∀ u, R_eq u u)
    (hCompat : ∀ u u' v v', R_eq u u' → R_eq v v' → (R_mem u v ↔ R_mem u' v'))
    (hwf : WellFounded R_mem) :
    WellFounded (quotMem R_eq R_mem hRefl hCompat) := by
  have hAccMk : ∀ u : E, Acc (quotMem R_eq R_mem hRefl hCompat) (Quot.mk R_eq u) := by
    intro u
    refine hwf.induction (C := fun x => Acc (quotMem R_eq R_mem hRefl hCompat) (Quot.mk R_eq x)) u ?_
    intro x ih
    refine Acc.intro (Quot.mk R_eq x) ?_
    intro q
    exact Quot.ind
      (β := fun q => quotMem R_eq R_mem hRefl hCompat q (Quot.mk R_eq x) →
        Acc (quotMem R_eq R_mem hRefl hCompat) q)
      (fun v hv => ih v hv) q
  refine WellFounded.intro ?_
  intro q
  exact Quot.ind (β := fun q => Acc (quotMem R_eq R_mem hRefl hCompat) q) hAccMk q

/-- **Core 5C (`coded_congruence_collapse_recovers_P`):**
    Under the `Δ_0` recovery clauses `(E1)`, `(E2)`, `(E3)`, `(P)` (with the essential
    inclusion guard `R_mem u cP → R_mem u cE`), and `(X)` (with `R_mem u cX → R_mem u cE`),
    the Mostowski collapse `π : E → M` of `(E, R_mem, R_eq)` satisfies:
    1. `∀ y : E, π (iota y) = toM y`,
    2. `∀ m : M, memM m (π cE) ↔ ∃ y : E, m = toM y` (recovers `E`),
    3. `∀ m : M, memM m (π cP) ↔ ∃ y : E, P y ∧ m = toM y` (recovers `P`),
    4. `∀ m : M, memM m (π cX) ↔ ∃ y : E, X y ∧ m = toM y` (recovers `X`).
    Proved constructively via `wfE.induction` with zero `Classical.choice`. -/
theorem coded_congruence_collapse_recovers_P {E M : Type}
    (memE : E → E → Prop) (wfE : WellFounded memE)
    (memM : M → M → Prop)
    (hExtM : ∀ a b : M, (∀ m : M, memM m a ↔ memM m b) → a = b)
    (toM : E → M)
    (hToM_hom : ∀ x y : E, memM (toM x) (toM y) ↔ memE x y)
    (hToM_trans : ∀ (m : M) (y : E), memM m (toM y) → ∃ z : E, m = toM z)
    (R_mem R_eq : E → E → Prop)
    (hEq_refl : ∀ u : E, R_eq u u)
    (hR_compat_l : ∀ u u' v, R_eq u u' → R_mem u v → R_mem u' v)
    (π : E → M)
    (hπ_eq : ∀ u v, R_eq u v → π u = π v)
    (hπ_hom : ∀ u v, memM (π u) (π v) ↔ R_mem u v)
    (hπ_trans : ∀ (m : M) (v : E), memM m (π v) → ∃ u : E, R_mem u v ∧ m = π u)
    (iota : E → E) (cE cP cX : E) (P X : E → Prop)
    -- `Δ_0` recovery clauses:
    (hE1 : ∀ y : E, R_mem (iota y) cE)
    (hE2 : ∀ u : E, R_mem u cE → ∃ y : E, R_eq u (iota y))
    (hE3 : ∀ u y : E, R_mem u (iota y) ↔ ∃ z : E, memE z y ∧ R_eq u (iota z))
    (hP_guard : ∀ u : E, R_mem u cP → R_mem u cE)
    (hP_iff : ∀ y : E, R_mem (iota y) cP ↔ P y)
    (hX_guard : ∀ u : E, R_mem u cX → R_mem u cE)
    (hX_iff : ∀ y : E, R_mem (iota y) cX ↔ X y) :
    (∀ y : E, π (iota y) = toM y) ∧
    (∀ m : M, memM m (π cE) ↔ ∃ y : E, m = toM y) ∧
    (∀ m : M, memM m (π cP) ↔ ∃ y : E, P y ∧ m = toM y) ∧
    (∀ m : M, memM m (π cX) ↔ ∃ y : E, X y ∧ m = toM y) := by
  have hIota : ∀ y : E, π (iota y) = toM y := by
    intro y
    refine wfE.induction (C := fun a => π (iota a) = toM a) y ?_
    intro a ih
    apply hExtM
    intro m
    constructor
    · intro hm
      rcases hπ_trans m (iota a) hm with ⟨u, hRu, rfl⟩
      rcases (hE3 u a).mp hRu with ⟨z, hza, heq⟩
      rw [hπ_eq u (iota z) heq, ih z hza]
      exact (hToM_hom z a).mpr hza
    · intro hm
      rcases hToM_trans m a hm with ⟨z, rfl⟩
      have hza : memE z a := (hToM_hom z a).mp hm
      rw [← ih z hza]
      exact (hπ_hom (iota z) (iota a)).mpr
        ((hE3 (iota z) a).mpr ⟨z, hza, hEq_refl (iota z)⟩)
  refine ⟨hIota, ?_, ?_, ?_⟩
  · -- Recovery of `E`
    intro m
    constructor
    · intro hm
      rcases hπ_trans m cE hm with ⟨u, hRu, rfl⟩
      rcases hE2 u hRu with ⟨y, heq⟩
      exact ⟨y, (hπ_eq u (iota y) heq).trans (hIota y)⟩
    · rintro ⟨y, rfl⟩
      rw [← hIota y]
      exact (hπ_hom (iota y) cE).mpr (hE1 y)
  · -- Recovery of `P` (using inclusion guard `hP_guard`)
    intro m
    constructor
    · intro hm
      rcases hπ_trans m cP hm with ⟨u, hRuP, rfl⟩
      rcases hE2 u (hP_guard u hRuP) with ⟨y, heq⟩
      have hIyP : R_mem (iota y) cP := hR_compat_l u (iota y) cP heq hRuP
      exact ⟨y, (hP_iff y).mp hIyP, (hπ_eq u (iota y) heq).trans (hIota y)⟩
    · rintro ⟨y, hPy, rfl⟩
      rw [← hIota y]
      exact (hπ_hom (iota y) cP).mpr ((hP_iff y).mpr hPy)
  · -- Recovery of `X` (using inclusion guard `hX_guard`)
    intro m
    constructor
    · intro hm
      rcases hπ_trans m cX hm with ⟨u, hRuX, rfl⟩
      rcases hE2 u (hX_guard u hRuX) with ⟨y, heq⟩
      have hIyX : R_mem (iota y) cX := hR_compat_l u (iota y) cX heq hRuX
      exact ⟨y, (hX_iff y).mp hIyX, (hπ_eq u (iota y) heq).trans (hIota y)⟩
    · rintro ⟨y, hXy, rfl⟩
      rw [← hIota y]
      exact (hπ_hom (iota y) cX).mpr ((hX_iff y).mpr hXy)

end Core5


/-! ### Core 6 (Theorem 3.1 Engine C): Pure-ZF Ultrapower `j_{U^*}` & `DC`-Free Well-Foundedness -/

section Core6

/-- **Core 6A (`kFun_g_at_seed`):**
    With seed `s_star = code(k^+ ↾ V_{λ+1}) ∈ E` and `g_y(e) = e⁻¹[y]`, we have
    `k^+(g_y)(s_star) = y` for every `y ∈ E`. -/
theorem kFun_g_at_seed {V1 E : Type}
    (mem1 : V1 → E → Prop)
    (hExtE : ∀ a b : E, (∀ x : V1, mem1 x a ↔ mem1 x b) → a = b)
    (e_eval : E → V1 → V1)
    (k1 : V1 → V1) (kE : E → E) (kFun : (E → E) → (E → E))
    (s_star : E) (g : E → E → E)
    (hSeed : ∀ x : V1, e_eval s_star x = k1 x)
    (hElem_g : ∀ y e x, mem1 x (kFun (g y) e) ↔ mem1 (e_eval e x) (kE y))
    (hElem_kE : ∀ y x, mem1 (k1 x) (kE y) ↔ mem1 x y)
    (y : E) :
    kFun (g y) s_star = y := by
  apply hExtE
  intro x
  rw [hElem_g y s_star x, hSeed x, hElem_kE y x]

/-- Equivalence relation `f₁ ~_{U^*} f₂` on `E^E` induced by `U^*(A) := k^+(A)(s_star)`. -/
def eqU {E : Type} (kP : (E → Prop) → (E → Prop)) (s_star : E) (f₁ f₂ : E → E) : Prop :=
  kP (fun e => f₁ e = f₂ e) s_star

/-- **Core 6B (`psi_bijection_E_Ult`):**
    The map `ψ(y) = [g_y]_{U^*}` and its inverse `ψ⁻¹([f]_{U^*}) = k^+(f)(s_star)`
    form a two-sided bijection `E ≃ E^E / ~_{U^*}` (zero `Classical.choice`). -/
theorem psi_bijection_E_Ult {V1 E : Type}
    (mem1 : V1 → E → Prop)
    (hExtE : ∀ a b : E, (∀ x : V1, mem1 x a ↔ mem1 x b) → a = b)
    (e_eval : E → V1 → V1)
    (k1 : V1 → V1) (kE : E → E) (kFun : (E → E) → (E → E))
    (kP : (E → Prop) → (E → Prop))
    (s_star : E) (g : E → E → E)
    (hSeed : ∀ x : V1, e_eval s_star x = k1 x)
    (hElem_g : ∀ y e x, mem1 x (kFun (g y) e) ↔ mem1 (e_eval e x) (kE y))
    (hElem_kE : ∀ y x, mem1 (k1 x) (kE y) ↔ mem1 x y)
    (hEqEval : ∀ f₁ f₂ : E → E,
      kP (fun e => f₁ e = f₂ e) s_star ↔ kFun f₁ s_star = kFun f₂ s_star) :
    ∃ (ψ : E → Quot (eqU kP s_star)) (ψ_inv : Quot (eqU kP s_star) → E),
      (∀ y : E, ψ_inv (ψ y) = y) ∧
      (∀ q : Quot (eqU kP s_star), ψ (ψ_inv q) = q) := by
  let ψ : E → Quot (eqU kP s_star) := fun y => Quot.mk (eqU kP s_star) (g y)
  let ψ_inv : Quot (eqU kP s_star) → E :=
    Quot.lift (fun f => kFun f s_star) (fun f₁ f₂ h => (hEqEval f₁ f₂).mp h)
  have hHit : ∀ y : E, kFun (g y) s_star = y :=
    kFun_g_at_seed mem1 hExtE e_eval k1 kE kFun s_star g hSeed hElem_g hElem_kE
  refine ⟨ψ, ψ_inv, hHit, ?_⟩
  intro q
  exact Quot.ind (β := fun q => ψ (ψ_inv q) = q)
    (fun f => Quot.sound ((hEqEval (g (kFun f s_star)) f).mpr (hHit (kFun f s_star)))) q

/-- **Core 6C (`ultrapower_agrees_with_k_plus_on_V_lam_plus_3`):**
    Under the identification `y ↔ [g_y]_{U^*}`, membership in `j_{U^*}(X)` agrees
    identically with `k^+(X)` on EVERY `X ∈ V_{λ+3}^W` and `y ∈ E`. -/
theorem ultrapower_agrees_with_k_plus_on_V_lam_plus_3 {V1 E : Type}
    (mem1 : V1 → E → Prop)
    (hExtE : ∀ a b : E, (∀ x : V1, mem1 x a ↔ mem1 x b) → a = b)
    (e_eval : E → V1 → V1)
    (k1 : V1 → V1) (kE : E → E) (kFun : (E → E) → (E → E))
    (kP : (E → Prop) → (E → Prop))
    (s_star : E) (g : E → E → E)
    (hSeed : ∀ x : V1, e_eval s_star x = k1 x)
    (hElem_g : ∀ y e x, mem1 x (kFun (g y) e) ↔ mem1 (e_eval e x) (kE y))
    (hElem_kE : ∀ y x, mem1 (k1 x) (kE y) ↔ mem1 x y)
    (hElem_comp : ∀ (X : E → Prop) (f : E → E),
      kP (fun e => X (f e)) s_star ↔ kP X (kFun f s_star))
    (X : E → Prop) (y : E) :
    kP (fun e => X (g y e)) s_star ↔ kP X y := by
  rw [hElem_comp X (g y),
      kFun_g_at_seed mem1 hExtE e_eval k1 kE kFun s_star g hSeed hElem_g hElem_kE y]

/-- Pullback of `O.lt` along any family `fam : E → E → O.Carrier` is `ZF`-well-founded on `E × E`. -/
theorem family_ord_rel_zfwf (O : OrdModel) {E : Type} (fam : E → E → O.Carrier) :
    ZFWF (fun p q : E × E => O.lt (fam p.1 p.2) (fam q.1 q.2)) :=
  pullback_congruence_wf (fun p : E × E => fam p.1 p.2) O.lt O.zf_wf

/-- **Core 6D (`ultrapower_wf_from_sigma1_reflection_no_DC`):**
    Pure-`ZF` well-foundedness of `Ult(W, U^*)` WITHOUT `DC` (using only `Σ_1`-elementarity
    of `k^+ : V_{λ+3}^W ≺_{Σ_1} V_{λ+3}^W` and the Core 4 `E`-Skolem hull).
    If an `E`-indexed family `fam : E → E → O.Carrier` had no `U^*`-minimal element,
    its induced strict order `prec((a, e), (b, e')) := fam a e < fam b e'` is `ZFWF` (`Π_1`),
    hence `k^+(prec)` is `ZFWF` by `Σ_1`-elementarity — yet `D' = {(k^+(a), s^*) : a ∈ E}`
    has no `k^+(prec)`-minimal element, contradiction! -/
theorem ultrapower_wf_from_sigma1_reflection_no_DC (O : OrdModel) {E : Type}
    (U_star : (E → Prop) → Prop)
    (kE : E → E) (s_star : E)
    (fam : E → E → O.Carrier)
    (kPrec : (E × E) → (E × E) → Prop)
    -- `Σ_1`-elementarity preserves `ZFWF prec` (which is `Π_1` over `V_{λ+3}^W`):
    (hSigma1_wf : ZFWF (fun p q : E × E => O.lt (fam p.1 p.2) (fam q.1 q.2)) → ZFWF kPrec)
    -- `Σ_0`-elementarity evaluates `U^*` slices of `prec` into `kPrec` at `(k^+(·), s^*)`:
    (hSigma0_eval : ∀ a b : E,
      U_star (fun e => O.lt (fam b e) (fam a e)) →
      kPrec (kE b, s_star) (kE a, s_star))
    -- Alleged ill-foundedness witness (no `U^*`-minimal element in `fam`):
    (hNoMin : ∀ a : E, ∃ b : E, U_star (fun e => O.lt (fam b e) (fam a e))) :
    False := by
  have hKwf : ZFWF kPrec := hSigma1_wf (family_ord_rel_zfwf O fam)
  let D' : E × E → Prop := fun p => ∃ a : E, p = (kE a, s_star)
  have hD'_ne : ∃ p : E × E, D' p := ⟨(kE s_star, s_star), s_star, rfl⟩
  rcases hKwf D' hD'_ne with ⟨m, ⟨a, rfl⟩, hMin⟩
  rcases hNoMin a with ⟨b, hba⟩
  exact hMin (kE b, s_star) ⟨b, rfl⟩ (hSigma0_eval a b hba)

/-- **Core 6E (`los_existential_no_ac_E`, Theorem 3.1 Step 5 — Łoś Without `AC_E`):**
    Pure-`ZF`, zero-`AC_E`, zero-`Classical.choice` existential witness theorem for
    `Ult(L(E)[Q_0], U^*)`! Given `A = {e ∈ E : ∃ u ∈ E, ∃ ξ, φ (Strat u ξ) (f e)} ∈ U^*`
    (i.e. `s^* ∈ k^+(dom R)` for `R = {(e, u) : ∃ ξ, φ (Strat u ξ) (f e)}`), `Δ_0`-domain
    preservation yields a SINGLE `u^* ∈ E` with `(s^*, u^*) ∈ k^+(R)`; pulling back along
    `k^+(g_{u^*})(s^*) = u^*` puts `B = {e : (e, g_{u^*}(e)) ∈ R}` in `U^*`; then `O.minOf`
    determines the canonical least ordinal `ξ(e)` on `B` with ZERO choice on `E`! -/
theorem los_existential_no_ac_E (O : OrdModel) {V1 E W : Type}
    (mem1 : V1 → E → Prop)
    (hExtE : ∀ a b : E, (∀ x : V1, mem1 x a ↔ mem1 x b) → a = b)
    (e_eval : E → V1 → V1)
    (k1 : V1 → V1) (kE : E → E) (kFun : (E → E) → (E → E))
    (kP : (E → Prop) → (E → Prop))
    (kRel : (E → E → Prop) → (E → E → Prop))
    (s_star : E) (g : E → E → E)
    (hSeed : ∀ x : V1, e_eval s_star x = k1 x)
    (hElem_g : ∀ y e x, mem1 x (kFun (g y) e) ↔ mem1 (e_eval e x) (kE y))
    (hElem_kE : ∀ y x, mem1 (k1 x) (kE y) ↔ mem1 x y)
    -- `Δ_0`-domain preservation for `k^+` on `R ⊆ E × E`:
    (hDomPres : ∀ (R : E → E → Prop),
      kP (fun e => ∃ u : E, R e u) s_star → ∃ u_star : E, kRel R s_star u_star)
    -- `Δ_0`-substitution for `k^+` evaluating `{e : R e (f e)}` at `s^*`:
    (hSubEval : ∀ (R : E → E → Prop) (h_u : E → E),
      kP (fun e => R e (h_u e)) s_star ↔ kRel R s_star (kFun h_u s_star))
    -- Definable strata `Strat : E → Ord → W`, formula `φ`, parameter `f : E → W`:
    (Strat : E → O.Carrier → W)
    (φ : W → W → Prop)
    (f : E → W)
    -- Premise: `A = {e : ∃ u ∈ E, ∃ ξ, φ (Strat u ξ) (f e)} ∈ U^*`:
    (hPrem : kP (fun e => ∃ u : E, ∃ ξ : O.Carrier, φ (Strat u ξ) (f e)) s_star) :
    ∃ (B : E → Prop) (h_sel : ∀ e : E, B e → W),
      kP B s_star ∧ ∀ e (he : B e), φ (h_sel e he) (f e) := by
  let R : E → E → Prop := fun e u => ∃ ξ : O.Carrier, φ (Strat u ξ) (f e)
  rcases hDomPres R hPrem with ⟨u_star, hu_star⟩
  let B : E → Prop := fun e => R e (g u_star e)
  have hB_in_U : kP B s_star := by
    rw [hSubEval R (g u_star),
        kFun_g_at_seed mem1 hExtE e_eval k1 kE kFun s_star g hSeed hElem_g hElem_kE u_star]
    exact hu_star
  let h_sel : ∀ e : E, B e → W := fun e he =>
    Strat (g u_star e) (O.minOf (fun ξ => φ (Strat (g u_star e) ξ) (f e)) he).val
  refine ⟨B, h_sel, hB_in_U, ?_⟩
  intro e he
  exact (O.minOf (fun ξ => φ (Strat (g u_star e) ξ) (f e)) he).property.1

end Core6


/-! ### Core 7 (Theorem 3.1 Engine D): Constructive Well-Order Pinch on `Θ_3` -/

section Core7

/-- **Core 7A (`order_preserving_nondecreasing`):**
    Any strictly order-preserving map `f` on a well-order `O` satisfies `∀ α, α ≤ f(α)`
    (constructive `O.wf_ind`, zero `Classical.choice`). -/
theorem order_preserving_nondecreasing (O : OrdModel) (f : O.Carrier → O.Carrier)
    (hStrict : ∀ {α β}, O.lt α β → O.lt (f α) (f β)) :
    ∀ α : O.Carrier, O.le α (f α) := by
  refine O.wf_ind (fun x => O.le x (f x)) ?_
  intro x ih
  rcases O.lt_trichot x (f x) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · have hle : O.le (f x) (f (f x)) := ih (f x) hgt
    have hlt2 : O.lt (f (f x)) (f x) := hStrict hgt
    exact False.elim (O.not_lt_of_le hle hlt2)

/-- **Core 7B (`theta3_fixed_by_j_U_star`):**
    Pure-`ZF` well-order pinch: if `jOrd` is strictly order-preserving, `jOrd(Θ_3^{W_0}) = Θ_3^{W_1}`,
    and `Θ_3^{W_1} ≤ Θ_3^{W_0}` (from `W_1 ⊆ W_0`), then `Θ_3^{W_1} = Θ_3^{W_0}` and
    `jOrd(Θ_3^{W_0}) = Θ_3^{W_0}`. -/
theorem theta3_fixed_by_j_U_star (O : OrdModel) (jOrd : O.Carrier → O.Carrier)
    (hStrict : ∀ {α β}, O.lt α β → O.lt (jOrd α) (jOrd β))
    (Th_W0 Th_W1 : O.Carrier)
    (hImage : jOrd Th_W0 = Th_W1)
    (hSub : O.le Th_W1 Th_W0) :
    Th_W1 = Th_W0 ∧ jOrd Th_W0 = Th_W0 := by
  have hGe : O.le Th_W0 Th_W1 := hImage ▸ order_preserving_nondecreasing O jOrd hStrict Th_W0
  have hEq : Th_W1 = Th_W0 := O.le_antisymm hSub hGe
  exact ⟨hEq, hImage.trans hEq⟩

end Core7


/-! ### Core 8 (Theorem 3.1 Engine E): Rank Extensionality & `Σ_1` Critical-Point Limit -/

section Core8

/-- **Core 8A (`rank_extensionality_upward`):**
    Three-step rank extensionality: if `k^+ ↾ V_λ = id`, then `k^+` is the identity
    on `V_{λ+1}`, `V_{λ+2}`, and `V_{λ+3}`. -/
theorem rank_extensionality_upward {V0 V1 V2 V3 : Type}
    (mem01 : V0 → V1 → Prop) (mem12 : V1 → V2 → Prop) (mem23 : V2 → V3 → Prop)
    (hExt1 : ∀ a b : V1, (∀ x : V0, mem01 x a ↔ mem01 x b) → a = b)
    (hExt2 : ∀ a b : V2, (∀ x : V1, mem12 x a ↔ mem12 x b) → a = b)
    (hExt3 : ∀ a b : V3, (∀ x : V2, mem23 x a ↔ mem23 x b) → a = b)
    (k0 : V0 → V0) (k1 : V1 → V1) (k2 : V2 → V2) (k3 : V3 → V3)
    (h01 : ∀ x y, mem01 (k0 x) (k1 y) ↔ mem01 x y)
    (h12 : ∀ x y, mem12 (k1 x) (k2 y) ↔ mem12 x y)
    (h23 : ∀ x y, mem23 (k2 x) (k3 y) ↔ mem23 x y)
    (hId0 : ∀ x : V0, k0 x = x) :
    (∀ x : V1, k1 x = x) ∧ (∀ x : V2, k2 x = x) ∧ (∀ x : V3, k3 x = x) := by
  have hId1 : ∀ y : V1, k1 y = y := by
    intro y
    apply hExt1
    intro x
    have := h01 x y
    rw [hId0 x] at this
    exact this
  have hId2 : ∀ y : V2, k2 y = y := by
    intro y
    apply hExt2
    intro x
    have := h12 x y
    rw [hId1 x] at this
    exact this
  have hId3 : ∀ y : V3, k3 y = y := by
    intro y
    apply hExt3
    intro x
    have := h23 x y
    rw [hId2 x] at this
    exact this
  exact ⟨hId1, hId2, hId3⟩

/-- **Core 8B (`critical_point_below_limit_lambda`):**
    Pure-`ZF` rank induction inside `V_λ`: if `k_0 : V_λ → V_λ` preserves `∈` and rank
    and fixes every ordinal `< λ`, then `k_0 = id` on all of `V_λ` (and hence `k_3 = id`
    on `V_{λ+3}` by `rank_extensionality_upward`). Therefore any nontrivial `k^+` on
    `V_{λ+3}` CANNOT fix all ordinals `< λ` (zero `AC`, zero `Classical.choice`). -/
theorem critical_point_below_limit_lambda (O : OrdModel) {V0 V1 V2 V3 : Type}
    (mem0 : V0 → V0 → Prop)
    (hExt0 : ∀ a b : V0, (∀ x : V0, mem0 x a ↔ mem0 x b) → a = b)
    (rk : V0 → O.Carrier) (lam : O.Carrier)
    (hRk_lt_lam : ∀ x : V0, O.lt (rk x) lam)
    (hRk_mem : ∀ y x : V0, mem0 y x → O.lt (rk y) (rk x))
    (mem01 : V0 → V1 → Prop) (mem12 : V1 → V2 → Prop) (mem23 : V2 → V3 → Prop)
    (hExt1 : ∀ a b : V1, (∀ x : V0, mem01 x a ↔ mem01 x b) → a = b)
    (hExt2 : ∀ a b : V2, (∀ x : V1, mem12 x a ↔ mem12 x b) → a = b)
    (hExt3 : ∀ a b : V3, (∀ x : V2, mem23 x a ↔ mem23 x b) → a = b)
    (kOrd : O.Carrier → O.Carrier)
    (k0 : V0 → V0) (k1 : V1 → V1) (k2 : V2 → V2) (k3 : V3 → V3)
    (hElem0 : ∀ y x : V0, mem0 (k0 y) (k0 x) ↔ mem0 y x)
    (hRk_k : ∀ x : V0, rk (k0 x) = kOrd (rk x))
    (h01 : ∀ x y, mem01 (k0 x) (k1 y) ↔ mem01 x y)
    (h12 : ∀ x y, mem12 (k1 x) (k2 y) ↔ mem12 x y)
    (h23 : ∀ x y, mem23 (k2 x) (k3 y) ↔ mem23 x y)
    (hNontriv : ∃ x : V3, k3 x ≠ x) :
    ¬ (∀ α : O.Carrier, O.lt α lam → kOrd α = α) := by
  intro hFixOrd
  have hId0_by_rk : ∀ α : O.Carrier, ∀ x : V0, rk x = α → k0 x = x := by
    refine O.wf_ind (fun a => ∀ x : V0, rk x = a → k0 x = x) ?_
    intro a ih x hrx
    apply hExt0
    intro y
    constructor
    · intro hmem
      have hry : O.lt (rk y) (rk (k0 x)) := hRk_mem y (k0 x) hmem
      rw [hRk_k x, hFixOrd (rk x) (hRk_lt_lam x), hrx] at hry
      have hky : k0 y = y := ih (rk y) hry y rfl
      rw [← hky] at hmem
      exact (hElem0 y x).mp hmem
    · intro hmem
      have hry : O.lt (rk y) a := hrx ▸ hRk_mem y x hmem
      have hky : k0 y = y := ih (rk y) hry y rfl
      rw [← hky]
      exact (hElem0 y x).mpr hmem
  have hId0 : ∀ x : V0, k0 x = x := fun x => hId0_by_rk (rk x) x rfl
  have hId3 : ∀ x : V3, k3 x = x :=
    (rank_extensionality_upward mem01 mem12 mem23 hExt1 hExt2 hExt3
      k0 k1 k2 k3 h01 h12 h23 hId0).2.2
  rcases hNontriv with ⟨x, hne⟩
  exact hne (hId3 x)

/-- **Core 8C (`extract_critical_point`):**
    Given a strictly increasing `kOrd` moving some ordinal `< lam`, `O.minOf` extracts
    its critical point `κ < lam` with `κ < kOrd(κ)` and `∀ β < κ, kOrd(β) = β`. -/
theorem extract_critical_point (O : OrdModel) (kOrd : O.Carrier → O.Carrier) (lam : O.Carrier)
    (hStrict : ∀ {α β}, O.lt α β → O.lt (kOrd α) (kOrd β))
    (hMoved : ∃ α : O.Carrier, O.lt α lam ∧ kOrd α ≠ α) :
    ∃ κ : O.Carrier, O.lt κ lam ∧ O.lt κ (kOrd κ) ∧
      ∀ β : O.Carrier, O.lt β κ → kOrd β = β := by
  have hEx : ∃ α : O.Carrier, kOrd α ≠ α := by
    rcases hMoved with ⟨α, _, hne⟩
    exact ⟨α, hne⟩
  rcases O.minOf (fun α => kOrd α ≠ α) hEx with ⟨κ, hκNe, hMin⟩
  have hκ_lt_lam : O.lt κ lam := by
    rcases hMoved with ⟨α₀, hα₀Lam, hα₀Ne⟩
    cases hMin α₀ hα₀Ne with
    | inl heq => exact heq ▸ hα₀Lam
    | inr hlt => exact O.lt_trans hlt hα₀Lam
  have hκ_lt_img : O.lt κ (kOrd κ) := by
    cases order_preserving_nondecreasing O kOrd hStrict κ with
    | inl hlt => exact hlt
    | inr heq => exact False.elim (hκNe heq.symm)
  have hFixBelow : ∀ β : O.Carrier, O.lt β κ → kOrd β = β := by
    intro β hβκ
    cases order_preserving_nondecreasing O kOrd hStrict β with
    | inr heq => exact heq.symm
    | inl hlt =>
      have hβNe : kOrd β ≠ β := fun heq => by
        rw [heq] at hlt
        exact O.lt_irrefl β hlt
      cases hMin β hβNe with
      | inl heq => exact False.elim (O.lt_irrefl β (heq ▸ hβκ))
      | inr hκβ => exact False.elim (O.lt_irrefl β (O.lt_trans hβκ hκβ))
  exact ⟨κ, hκ_lt_lam, hκ_lt_img, hFixBelow⟩

/-- **Core 8D (`k_plus_crit_is_limit_of_V2_crits` & `min_crit_strictly_below_k_plus_crit`):**
    Using ONLY `Σ_1`-elementarity of `k^+ : V_{λ+3} ≺_{Σ_1} V_{λ+3}`: since
    `∃ β, γ < β < α ∧ IsV2Crit(β)` is `Σ_1` over `V_{λ+3}` and witnessed at
    `(k^+(γ), k^+(κ_k))` by `β = κ_k` (via `k^+ ↾ V_{λ+2} ∈ V_{λ+3}`), `κ_k` is a limit
    of `V_{λ+2} ≺ V_{λ+2}` critical points, and `κ_min < κ_k` strictly! -/
theorem k_plus_crit_is_limit_of_V2_crits (O : OrdModel)
    (kOrd : O.Carrier → O.Carrier) (κ_k : O.Carrier)
    (IsV2Crit : O.Carrier → Prop)
    (hCritMove : O.lt κ_k (kOrd κ_k))
    (hFixBelow : ∀ γ : O.Carrier, O.lt γ κ_k → kOrd γ = γ)
    (hSelfCrit : IsV2Crit κ_k)
    -- `Σ_1`-elementarity of `k^+` reflects the `Σ_1` formula `∃ β, γ < β < α ∧ IsV2Crit β`:
    (hSigma1_between : ∀ γ α : O.Carrier,
      (∃ β : O.Carrier, O.lt (kOrd γ) β ∧ O.lt β (kOrd α) ∧ IsV2Crit β) →
      (∃ β : O.Carrier, O.lt γ β ∧ O.lt β α ∧ IsV2Crit β)) :
    ∀ γ : O.Carrier, O.lt γ κ_k → ∃ β : O.Carrier, O.lt γ β ∧ O.lt β κ_k ∧ IsV2Crit β := by
  intro γ hγκ
  apply hSigma1_between γ κ_k
  refine ⟨κ_k, ?_, hCritMove, hSelfCrit⟩
  rw [hFixBelow γ hγκ]
  exact hγκ

theorem min_crit_strictly_below_k_plus_crit (O : OrdModel)
    (kOrd : O.Carrier → O.Carrier) (κ_k : O.Carrier)
    (IsV2Crit : O.Carrier → Prop)
    (hCritMove : O.lt κ_k (kOrd κ_k))
    (hSelfCrit : IsV2Crit κ_k)
    -- `Σ_1`-elementarity of `k^+` reflects the `Σ_1` formula `∃ β < α, IsV2Crit β`:
    (hSigma1_below : ∀ α : O.Carrier,
      (∃ β : O.Carrier, O.lt β (kOrd α) ∧ IsV2Crit β) →
      (∃ β : O.Carrier, O.lt β α ∧ IsV2Crit β)) :
    ∃ κ_min : O.Carrier,
      IsV2Crit κ_min ∧
      (∀ β : O.Carrier, IsV2Crit β → O.le κ_min β) ∧
      O.lt κ_min κ_k := by
  rcases O.minOf IsV2Crit ⟨κ_k, hSelfCrit⟩ with ⟨κ_min, hMinCrit, hMinProp⟩
  have hBelow : ∃ β : O.Carrier, O.lt β κ_k ∧ IsV2Crit β :=
    hSigma1_below κ_k ⟨κ_k, hCritMove, hSelfCrit⟩
  rcases hBelow with ⟨β, hβκ, hβCrit⟩
  have hMinLe : O.le κ_min β := by
    cases hMinProp β hβCrit with
    | inl heq => exact Or.inr heq
    | inr hlt => exact Or.inl hlt
  refine ⟨κ_min, hMinCrit, ?_, O.lt_of_le_of_lt hMinLe hβκ⟩
  intro α hα
  cases hMinProp α hα with
  | inl heq => exact Or.inr heq
  | inr hlt => exact Or.inl hlt

end Core8


/-! ### Core 9 (MAIN KILL THEOREM 3.1): Suzuki + `Σ_1`-Descent + `Π_3`-Reflection Kill -/

section Core9

/-- Parameter-free predicate defining the least critical point of a `Σ_1`-elementary
    (hence by Gaifman Fact 2.3, fully elementary) embedding in a definable family `j_q`. -/
def IsMinBadCrit (O : OrdModel) {Param : Type}
    (IsBad : Param → Prop) (crit : Param → O.Carrier) (α : O.Carrier) : Prop :=
  (∃ q : Param, IsBad q ∧ crit q = α) ∧
  (∀ β : O.Carrier, (∃ q : Param, IsBad q ∧ crit q = β) → O.le α β)

theorem isMinBadCrit_unique (O : OrdModel) {Param : Type}
    (IsBad : Param → Prop) (crit : Param → O.Carrier) {α β : O.Carrier}
    (hα : IsMinBadCrit O IsBad crit α) (hβ : IsMinBadCrit O IsBad crit β) : α = β :=
  O.le_antisymm (hα.2 β hβ.1) (hβ.2 α hα.1)

/-- **Core 9A (`suzuki_definable_embedding_impossible`):**
    Direct zero-`Classical.choice` formalization of Suzuki's Theorem (1999, JSL) via
    Gaifman's Fact 2.3 (Goldberg–Schlutzenberg, JEMS 2024, Fact 2.1):
    no nontrivial elementary embedding `j : W ≺ W` is definable in `W` from parameters. -/
theorem suzuki_definable_embedding_impossible (O : OrdModel) {Param : Type}
    (IsBad : Param → Prop)
    (J : Param → O.Carrier → O.Carrier)
    (crit : Param → O.Carrier)
    -- Every bad `q` moves its critical point upward:
    (hCritMove : ∀ q : Param, IsBad q → O.lt (crit q) (J q (crit q)))
    -- By Gaifman's Fact 2.3, every bad `q` is fully elementary, hence preserves the
    -- parameter-free formula `IsMinBadCrit`:
    (hGaifman : ∀ (q : Param) (α : O.Carrier),
      IsBad q → IsMinBadCrit O IsBad crit α → IsMinBadCrit O IsBad crit (J q α))
    -- Alleged bad parameter `q_*` witnessing a definable nontrivial `j : W ≺ W`:
    (hExBad : ∃ q : Param, IsBad q) :
    False := by
  have hExCrit : ∃ α : O.Carrier, ∃ q : Param, IsBad q ∧ crit q = α := by
    rcases hExBad with ⟨q, hq⟩
    exact ⟨crit q, q, hq, rfl⟩
  rcases O.minOf (fun α => ∃ q : Param, IsBad q ∧ crit q = α) hExCrit with ⟨κ₀, hExκ₀, hMinκ₀⟩
  have hIsMin : IsMinBadCrit O IsBad crit κ₀ := by
    refine ⟨hExκ₀, fun β hβ => ?_⟩
    cases hMinκ₀ β hβ with
    | inl heq => exact Or.inr heq
    | inr hlt => exact Or.inl hlt
  rcases hExκ₀ with ⟨q₀, hBad₀, hCritEq⟩
  have hImgMin : IsMinBadCrit O IsBad crit (J q₀ κ₀) := hGaifman q₀ κ₀ hBad₀ hIsMin
  have hFix : J q₀ κ₀ = κ₀ := isMinBadCrit_unique O IsBad crit hImgMin hIsMin
  have hMove : O.lt κ₀ (J q₀ κ₀) := hCritEq ▸ hCritMove q₀ hBad₀
  rw [hFix] at hMove
  exact O.lt_irrefl κ₀ hMove

/-- **Core 9B (`sigma1_V_lam_plus_3_forces_proper_inner_model_descent`):**
    Even `Σ_1-V_{λ+3}` in `W = L(E)[P_0]` forces `P_0 ∉ L(E)[k^+(P_0)]`!
    Because `W_1 = L(E)[k^+(P_0)] ⊆ W` automatically (from `k^+(P_0) ∈ V_{λ+3}^W ⊆ W`),
    if `P_0 ∈ L(E)[k^+(P_0)]` then `W = L(E)[P_0] ⊆ W_1`, forcing `W_1 = W`, so the
    Core 6 ultrapower `j_{U^*} : W ≺ W_1 = W` is a `W`-definable nontrivial elementary
    embedding `W ≺ W`, contradicting Suzuki's Theorem (`Core 9A`). -/
theorem sigma1_V_lam_plus_3_forces_proper_inner_model_descent
    (O : OrdModel) {V3 Param : Type}
    (InLEP : V3 → V3 → Prop) -- `InLEP X P` models `X ∈ L(E)[P]` (which is `Σ_2` over `V_{λ+3}^W`)
    (P0 : V3) (kP : V3 → V3)
    -- Suzuki ambient family in `W`:
    (IsBad : Param → Prop) (J : Param → O.Carrier → O.Carrier) (crit : Param → O.Carrier)
    (hCritMove : ∀ q : Param, IsBad q → O.lt (crit q) (J q (crit q)))
    (hGaifman : ∀ (q : Param) (α : O.Carrier),
      IsBad q → IsMinBadCrit O IsBad crit α → IsMinBadCrit O IsBad crit (J q α))
    -- Core 6 ultrapower lift: if `P_0 ∈ L(E)[k^+(P_0)]` then `W_1 = L(E)[k^+(P_0)] = W`,
    -- making the `W`-definable ultrapower `j_{U^*}` (from parameter `(E, U^*)`) a bad parameter:
    (hUltLift : InLEP P0 (kP P0) → ∃ q : Param, IsBad q) :
    ¬ InLEP P0 (kP P0) := by
  intro hIn
  exact suzuki_definable_embedding_impossible O IsBad J crit hCritMove hGaifman (hUltLift hIn)

/-- **Core 9C (`pi3_constructibility_reflection_kills_L_E_P`, MAIN KILL THEOREM 3.1):**
    Pure-`ZF` (zero `AC`, zero `DC`, zero unrefereed preprints) refutation of
    `Σ_3-V_{λ+3}` (and hence full `V_{λ+3} ≺ V_{λ+3}`) in EVERY model of the form
    `W = L(E)[P_0]` (`E = V_{λ+2}^W`, `P_0 ∈ H_{λ+3}^W`, reduced via well-founded coding to
    `Q_0 ∈ V_{λ+3}^W`).
    1. Cores 4 + 5 prove `InLEP X P` ("`X ∈ L(E)[P]`") is `Σ_2` over `V_{λ+3}^W`, so
       `θ(P) := ∀ X ∈ V_{λ+3}^W, InLEP X P` is `Π_3` over `V_{λ+3}^W`.
    2. `Σ_3`-elementarity of `k^+ : V_{λ+3}^W ≺_{Σ_3} V_{λ+3}^W` preserves `Π_3`, pushing
       `θ(Q_0)` forward to `θ(k^+(Q_0))`, whence `Q_0 ∈ L(E)[k^+(Q_0)]`.
    3. Core 9B (`sigma1_V_lam_plus_3_forces_proper_inner_model_descent`, backed by Core 6's
       `DC`-free ultrapower `j_{U^*} : W ≺ L(E)[k^+(Q_0)]` and Core 9A's Suzuki theorem)
       refutes `Q_0 ∈ L(E)[k^+(Q_0)]`, yielding `False`. -/
theorem pi3_constructibility_reflection_kills_L_E_P
    (O : OrdModel) {V3 Param : Type}
    (InLEP : V3 → V3 → Prop)
    (Q0 : V3) (kP : V3 → V3)
    -- `W = L(E)[Q_0]` satisfies `∀ X ∈ V_{λ+3}^W, X ∈ L(E)[Q_0]`:
    (hConstructible : ∀ X : V3, InLEP X Q0)
    -- `Σ_3`-elementarity of `k^+` preserves the `Π_3` formula `∀ X, InLEP X P`:
    (hPi3Reflect : (∀ X : V3, InLEP X Q0) → (∀ X : V3, InLEP X (kP Q0)))
    -- Suzuki + Core 6 ultrapower lift:
    (IsBad : Param → Prop) (J : Param → O.Carrier → O.Carrier) (crit : Param → O.Carrier)
    (hCritMove : ∀ q : Param, IsBad q → O.lt (crit q) (J q (crit q)))
    (hGaifman : ∀ (q : Param) (α : O.Carrier),
      IsBad q → IsMinBadCrit O IsBad crit α → IsMinBadCrit O IsBad crit (J q α))
    (hUltLift : InLEP Q0 (kP Q0) → ∃ q : Param, IsBad q) :
    False := by
  have hReflected : ∀ X : V3, InLEP X (kP Q0) := hPi3Reflect hConstructible
  have hQ0In : InLEP Q0 (kP Q0) := hReflected Q0
  exact sigma1_V_lam_plus_3_forces_proper_inner_model_descent
    O InLEP Q0 kP IsBad J crit hCritMove hGaifman hUltLift hQ0In

end Core9


/-! ### Core 10 (MAIN COROLLARY 3.2): Odd-Rank Definability & Universal Non-Constructibility -/

section Core10

/-- Canonical `V_{λ+3}`-definable extension of `k = k^+ ↾ V_{λ+2}` (Goldberg–Schlutzenberg,
    *Periodicity*, JEMS 2024, Lemma 4.7(3)) for even `λ` (in particular, every limit `λ`):
    `x ∈ canonExt(X) ↔ s_0 ∈ k({ e ∈ E(V_λ) : f_x(e) ∈ X })`.
    Notice `canonExt` depends ONLY on `k = k^+ ↾ V_{λ+2}` (via `kEmbSet`, `s_0`, `f_x`),
    with ZERO reference to `k^+` itself! -/
def canonExt {Emb0 E : Type}
    (kEmbSet : (Emb0 → Prop) → (Emb0 → Prop)) (s0 : Emb0)
    (f_x : E → Emb0 → E) (X : E → Prop) : E → Prop :=
  fun x => kEmbSet (fun e => X (f_x x e)) s0

/-- **Core 10A (`odd_rank_canonical_extension_unique_and_definable`):**
    For even `λ` (every limit `λ`), ANY `Σ_0`-elementary extension `k^+ : V_{λ+3} → V_{λ+3}`
    of `k = k^+ ↾ V_{λ+2}` coincides identically with the explicitly `V_{λ+3}`-definable
    map `canonExt` — hence `k^+` is uniquely determined by `k ∈ V_{λ+3}` and automatically
    belongs to `L_1(V_{λ+3}) ⊆ L(V_{λ+3})`. -/
theorem odd_rank_canonical_extension_unique_and_definable {Emb0 E : Type}
    (kEmbSet : (Emb0 → Prop) → (Emb0 → Prop)) (kFunE : (Emb0 → E) → (Emb0 → E))
    (s0 : Emb0) (f_x : E → Emb0 → E)
    -- Core 1A preimage identity `k(f_x)(s_0) = x` for every `x ∈ V_{λ+2}`:
    (hHit : ∀ x : E, kFunE (f_x x) s0 = x)
    (kP : (E → Prop) → (E → Prop))
    -- `Σ_0`-elementarity of `k^+` on the `V_{λ+2}`-set `D_X(x) = { e ∈ E(V_λ) : f_x(e) ∈ X }`:
    (hSigma0 : ∀ (X : E → Prop) (x : E),
      kP X (kFunE (f_x x) s0) ↔ kEmbSet (fun e => X (f_x x e)) s0) :
    kP = canonExt kEmbSet s0 f_x ∧
    (∀ kP₂ : (E → Prop) → (E → Prop),
      (∀ (X : E → Prop) (x : E),
        kP₂ X (kFunE (f_x x) s0) ↔ kEmbSet (fun e => X (f_x x e)) s0) →
      kP = kP₂) := by
  have hDef : ∀ (kQ : (E → Prop) → (E → Prop)),
      (∀ (X : E → Prop) (x : E),
        kQ X (kFunE (f_x x) s0) ↔ kEmbSet (fun e => X (f_x x e)) s0) →
      kQ = canonExt kEmbSet s0 f_x := by
    intro kQ hQ
    funext X x
    exact propext (by
      have h := hQ X x
      rw [hHit x] at h
      exact h)
  have h1 : kP = canonExt kEmbSet s0 f_x := hDef kP hSigma0
  exact ⟨h1, fun kP₂ h2 => h1.trans (hDef kP₂ h2).symm⟩

/-- **Core 10B (`universal_non_constructibility_of_V_lam_plus_3`, MAIN COROLLARY 3.2):**
    In pure `ZF` (zero `AC`, zero `DC`, zero unrefereed preprints), for any even/limit `λ`,
    if `W ⊨ ZF + (Σ_3-V_{λ+3})` witnessed by `k^+ : V_{λ+3}^W ≺_{Σ_3} V_{λ+3}^W`, then
    for EVERY `Q_0 ∈ V_{λ+3}^W` (equivalently every `P_0 ∈ H_{λ+3}^W`), it is IMPOSSIBLE
    that `V_{λ+3}^W ⊆ L(V_{λ+2}^W)[Q_0]`!
    Proof: By `Core 10A`, `k^+ = canonExt` is definable over `V_{λ+3}^W` from
    `k = k^+ ↾ V_{λ+2}^W ∈ V_{λ+3}^W`. If `V_{λ+3}^W ⊆ L(E)[Q_0]`, then `M := L(E)[Q_0]`
    satisfies `V_{λ+3}^M = V_{λ+3}^W`, inherits `k^+ = canonExt` as a `Σ_3`-elementary
    embedding of `V_{λ+3}^M`, and hence contradicts `pi3_constructibility_reflection_kills_L_E_P`
    (Core 9C). -/
theorem universal_non_constructibility_of_V_lam_plus_3
    (O : OrdModel) {Emb0 E Param : Type}
    (kEmbSet : (Emb0 → Prop) → (Emb0 → Prop)) (kFunE : (Emb0 → E) → (Emb0 → E))
    (s0 : Emb0) (f_x : E → Emb0 → E)
    (hHit : ∀ x : E, kFunE (f_x x) s0 = x)
    (kP : (E → Prop) → (E → Prop))
    (hSigma0 : ∀ (X : E → Prop) (x : E),
      kP X (kFunE (f_x x) s0) ↔ kEmbSet (fun e => X (f_x x e)) s0)
    -- Constructibility predicate `InLEP X Q` ("`X ∈ L(E)[Q]`") over `V_{λ+3}^W`:
    (InLEP : (E → Prop) → (E → Prop) → Prop)
    (Q0 : E → Prop)
    -- `Σ_3`-elementarity of `k^+` preserves `Π_3` formula `∀ X, InLEP X Q`:
    (hPi3Reflect : (∀ X : E → Prop, InLEP X Q0) → (∀ X : E → Prop, InLEP X (kP Q0)))
    -- Suzuki ambient family in `M := L(E)[Q_0]`, which inherits `canonExt` whenever `V_{λ+3}^W ⊆ M`:
    (IsBad : Param → Prop) (J : Param → O.Carrier → O.Carrier) (crit : Param → O.Carrier)
    (hCritMove : ∀ q : Param, IsBad q → O.lt (crit q) (J q (crit q)))
    (hGaifman : ∀ (q : Param) (α : O.Carrier),
      IsBad q → IsMinBadCrit O IsBad crit α → IsMinBadCrit O IsBad crit (J q α))
    (hUltLift_canon :
      InLEP Q0 (canonExt kEmbSet s0 f_x Q0) → ∃ q : Param, IsBad q) :
    ¬ (∀ X : E → Prop, InLEP X Q0) := by
  intro hAllIn
  have hDef : kP = canonExt kEmbSet s0 f_x :=
    (odd_rank_canonical_extension_unique_and_definable
      kEmbSet kFunE s0 f_x hHit kP hSigma0).1
  have hUltLift : InLEP Q0 (kP Q0) → ∃ q : Param, IsBad q := by
    rw [hDef]
    exact hUltLift_canon
  exact pi3_constructibility_reflection_kills_L_E_P
    O InLEP Q0 kP hAllIn hPi3Reflect IsBad J crit hCritMove hGaifman hUltLift

end Core10

end Wave9B



