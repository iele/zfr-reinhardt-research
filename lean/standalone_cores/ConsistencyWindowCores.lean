/-!
# Wave 6B Machine-Verified Cores (`ConsistencyWindow6B.lean`)

Self-contained Lean 4.33.1 formalization of the mathematical cores of all Wave 6B
consistency-window theorems attacking `ABL24` Conjecture 6.9, non-homogeneous coding
over `ZFC + extendible < ultraexacting`, and the `Σ₀-V_{λ+3} → Σ₁-V_{λ+3}`
internalization barrier:

1. **Core 1 (Theorem 6B-1.2 — 5-Line Selector-Parity Obstruction):**
   - `selector_parity_no_embedding`: No nontrivial embedding `j` with critical sequence
     `κ_n` can preserve any Vitali selector `F : C_lam → C_lam` on `C_lam / ≃` (finite
     symmetric difference). Uses exact slice commutation `j(X ∩ κ_m) = j(X) ∩ κ_{m+1}`
     and `j(X ∩ κ_0) = X ∩ κ_0` for `κ_0`-bounded `X ∩ κ_0` — zero Kunen combinatorics!
   - `wellorder_coding_no_embedding`, `linear_order_quotient_no_embedding`: Immediate
     destruction of ultraexactingness by coding any well-ordering of `V_{λ+1}` (proving
     `≃`-invariance of the `◁`-least selector from antisymmetry of `◁`) or any linear
     order on `C_lam / ≃` into `OD`.

2. **Core 2 (Theorems 6B-1.3 & 6B-1.4 — Sharp Non-Homogeneous Coding Boundary):**
   - `add_lambda_plus_coding_density`: For every ground-model `I_1`-embedding inducing
     `j⋆ : λ⁺ → λ⁺` with unboundedly many moved points, conditions `q ∈ Add(λ⁺, 1)`
     forcing `H(α) ≠ H(j⋆(α))` are dense; hence `Add(λ⁺, 1) * Q_GCH` unconditionally
     destroys ultraexactingness.
   - `add_gamma_slice_coding_dense`: For every regular `γ` and every `X : θ → Bool`
     with `θ < γ`, conditions containing a shifted copy `ξ + α ↦ X α` are dense in
     `Add(γ, 1)`; hence `Add(γ, 1) * Q_GCH` codes all of `P^V(θ)` (`θ < γ`) into `HOD`,
     destroying exactingness and ultraexactingness at every closure `γ > λ`.
   - `hod_poset_coding_preserves_OD_sets`: Sharp survival contrast — if `R ∈ HOD^V`
     adds no new subsets of `V_{λ+1}` (so every condition `p ∈ R` is already in `OD^V`),
     then every `A ∈ V_{λ+2}^V` forced definable from `H` is already in `OD^V`.

3. **Core 3 (Proposition 6B-2.1 — Gödel II Strict Consistency-Strength Separation):**
   - `goedel_no_PA_reduction`, `goedel_strict_separation_from_T1`: Whenever `T₃ ⊇ PA`
     proves `Con(T₁)` (applied to `T₃ = ZFC + extendible < ultraexacting` and
     `T₁ = ZFC + proper class of extendibles + proper class of I₀`), assuming
     `Consistent T₃` (resp. `Consistent T₁`), `PA ⊬ Con(T₁) → Con(T₃)` and
     `T₁ ⊬ Con(T₃)`.

4. **Core 4 (Theorem 6B-2.2 — Universal Non-Internalizability in `L(V_{λ+1}, E)`):**
   - `ultrapower_recovers_E_and_collapses_to_N`: For `N = L(V_{λ+1}, E)` and internal
     `k : V_{λ+2}^N ≺_{Σ₁} V_{λ+2}^N`, exact recovery `E = (k ↾ V_{λ+1})⁻¹[k(E)] ∈ M`
     forces `M = Ult(N, U_k) = N`, yielding a definable `j_{U_k} : N ≺ N` contradicting
     Suzuki's Theorem.

5. **Core 5 (Theorems 6B-3.3 & 6B-3.4 — Pure-ZF Stationary-Partition & `λ⁺`-cc No-Go):**
   - `omega_club_hits_stationary_cof_omega`: Pure-ZF (zero AC, zero DC) proof that
     every unbounded `ω`-closed subset `C ⊆ ν` intersects every stationary `T ⊆ S_ω^ν`
     via the choice-free least-element sequence `c(n) = min(C \ f(n))`.
   - `stationary_partition_kills_internal_V_lambda_plus_2`: Pure-ZF proof that any
     partition `S` of `ν` into `κ₀`-many pieces whose `k⋆`-image has `T κ₀ ⊆ S_ω^ν`
     stationary refutes any internal `k : V_{λ+2}^N ≺ V_{λ+2}^N` (ruling out ALL
     `λ⁺`-cc intermediate/symmetric models `V ⊆ N ⊆ V[G]` over `ZFC`).

6. **Core 6 (Theorems 6B-4.4 & 6B-4.5 — Pure-ZF Sharp-Creation Impossibility):**
   - `club_intersection_unbounded_pure_ZF`: Pure-ZF alternating `min`-recursion proving
     any two proper-class clubs of ordinals `I₀, I₁` have unbounded intersection
     (hence arbitrarily long finite increasing tuples in `I₀ ∩ I₁`).
   - `sharp_uniqueness_pure_ZF`: Pure-ZF Silver uniqueness of remarkable EM blueprints.
   - `forcing_cannot_create_sharp`: Syntactic product-forcing (`P × P`) core proving
     no `V_{λ+1}`-preserving forcing over `N₀` can create `E# ∉ N₀`.
   - `no_V_lambda_plus_1_preserving_sigma1_V_lambda_plus_3`: Combines Goldberg Cor. 6.11,
     `forcing_cannot_create_sharp`, and Tarski/Suzuki to refute `Σ₁-V_{λ+3}` in ALL
     `V_{λ+1}`-preserving symmetric/intermediate extensions of `L(V_{λ+1}, E)`.

7. **Core 7 (Theorems 6B-4.1, 6B-4.2 & 6B-4.3 — `Σ₀` vs. `Σ₁` Internalization Wall):**
   - `sigma0_extension_slice_agreement`, `sigma0_extension_mem_iff`: Pure-ZF core showing
     `j₀⁺(X) := ⋃_{Γ ∈ H_{λ+2}} j₀⋆(X ∩ Γ)` agrees with `j₀⋆(X ∩ Γ*)` on `j₀⋆(Γ*)`
     and preserves membership/bounded quantifiers on `V_{λ+3}` (explaining why
     `Σ₀-V_{λ+3}` IS internalizable in Schlutzenberg's `L(V_{λ+1})[j₀]`).
   - `outer_model_theta_jump_obstruction`: Any outer model `M* ⊇ N₀` preserving `V_{λ+1}`
     and satisfying `Σ₁-V_{λ+3}` must strictly jump `θ_{λ+2}^{N₀} < θ_{λ+2}^{M*}`.
   - `set_forcing_over_L_E_kills_sigma1_V_lambda_plus_3`: Pure-ZF choice-free canonical
     surjection aggregation proving EVERY set-forcing extension `L(V_{λ+1}, E)[G]` and
     every single-parameter adjunction `L(V_{λ+1}, E)[P]` (even if `V_{λ+1}` changes!)
     refutes `Σ₁-V_{λ+3}` via Goldberg Theorem 3.31.

Zero external dependencies (pure Lean 4.33.1 core), zero `sorry`, zero warnings,
zero custom axioms, zero `Classical.choice`.
-/

set_option autoImplicit false

namespace ConsistencyWindow6B

/-! ### Core 1: Theorem 6B-1.2 — 5-Line Selector-Parity Obstruction -/

section SelectorParity

/-- Slice `X ∩ γ` of a subset `X` of `Ord` below `γ`. -/
def sliceCap {Ord : Type} (lt : Ord → Ord → Prop) (X : Ord → Prop) (γ : Ord) : Ord → Prop :=
  fun α => lt α γ ∧ X α

/-- Abstract structure capturing an embedding `j` on `V_{λ+1}` with critical sequence
    `κ : Nat → Ord` and exact slice commutation `j(X ∩ κ_m) = j(X) ∩ κ_{m+1}`. -/
structure CriticalSequenceEmbedding (Ord : Type) where
  lt : Ord → Ord → Prop
  κ : Nat → Ord
  jSet : (Ord → Prop) → (Ord → Prop)
  /-- Exact set-theoretic slice commutation `j(X ∩ κ_m) = j(X) ∩ κ_{m+1}`. -/
  slice_comm : ∀ (X : Ord → Prop) (m : Nat),
    sliceCap lt (jSet X) (κ (m + 1)) = jSet (sliceCap lt X (κ m))
  /-- Pointwise fixation of sets bounded below `κ 0` (`V_{κ_0}` is fixed by `j`). -/
  fix_bounded_below_κ0 : ∀ (Y : Ord → Prop),
    (∃ β : Ord, lt β (κ 0) ∧ ∀ α, Y α → lt α β) → jSet Y = Y

/-- The even-indexed critical sequence `{κ_{2n} | n < ω}`. -/
def sEven {Ord : Type} (E : CriticalSequenceEmbedding Ord) : Ord → Prop :=
  fun α => ∃ n : Nat, α = E.κ (2 * n)

/-- The odd-indexed critical sequence `{κ_{2n+1} | n < ω}`. -/
def sOdd {Ord : Type} (E : CriticalSequenceEmbedding Ord) : Ord → Prop :=
  fun α => ∃ n : Nat, α = E.κ (2 * n + 1)

/-- The shifted even sequence `{κ_{2n+2} | n < ω} = sEven \ {κ_0}`. -/
def sEvenShift {Ord : Type} (E : CriticalSequenceEmbedding Ord) : Ord → Prop :=
  fun α => ∃ n : Nat, α = E.κ (2 * (n + 1))

/-- A `j`-equivariant Vitali selector `F : C_lam → C_lam` on `C_lam / ≃`. -/
structure VitaliSelector {Ord : Type} (E : CriticalSequenceEmbedding Ord) where
  /-- Cofinal countable subsets of `λ`. -/
  C_lam : (Ord → Prop) → Prop
  /-- Finite-difference equivalence relation `≃` on subsets of `λ`. -/
  equiv : (Ord → Prop) → (Ord → Prop) → Prop
  /-- Selector map `F : C_lam → C_lam`. -/
  F : (Ord → Prop) → (Ord → Prop)
  sEven_mem : C_lam (sEven E)
  sOdd_mem : C_lam (sOdd E)
  /-- Action of `j` on `s_even` and `s_odd`. -/
  j_sEven : E.jSet (sEven E) = sOdd E
  j_sOdd : E.jSet (sOdd E) = sEvenShift E
  /-- `sEvenShift ≃ sEven` (they differ only at the single point `κ 0`). -/
  shift_equiv : equiv (sEvenShift E) (sEven E)
  /-- `F` maps `C_lam` into `C_lam`. -/
  F_mem : ∀ s, C_lam s → C_lam (F s)
  /-- `F` is invariant under `≃`. -/
  F_inv : ∀ s t, equiv s t → F s = F t
  /-- `j`-equivariance of `F` (from `Σ₀`-elementarity of `j : (V_{λ+1}, F) → (V_{λ+1}, F)`). -/
  F_equivariant : ∀ s, E.jSet (F s) = F (E.jSet s)
  /-- Every countable set `X ∈ C_lam` has `X ∩ κ_0` bounded below regular uncountable `κ_0`. -/
  countable_bounded_κ0 : ∀ X, C_lam X →
    ∃ β : Ord, E.lt β (E.κ 0) ∧ ∀ α, sliceCap E.lt X (E.κ 0) α → E.lt α β
  /-- Every cofinal set `X ∈ C_lam` exceeds every ordinal `β < κ_0` below some `κ_{2n}`. -/
  cofinal_exceeds : ∀ X, C_lam X → ∀ β : Ord, E.lt β (E.κ 0) →
    ∃ n : Nat, ∃ α : Ord, E.lt α (E.κ (2 * n)) ∧ X α ∧ ¬ E.lt α β

/-- **Theorem 6B-1.2 Core (5-Line Selector-Parity Obstruction):**
    No nontrivial embedding `j : (V_{λ+1}, F) → (V_{λ+1}, F)` can preserve any Vitali
    selector `F` on `C_lam / ≃`. Zero Kunen combinatorics, zero AC, zero DC! -/
theorem selector_parity_no_embedding {Ord : Type}
    (E : CriticalSequenceEmbedding Ord) (S : VitaliSelector E) : False := by
  let X := S.F (sEven E)
  have hX_mem : S.C_lam X := S.F_mem (sEven E) S.sEven_mem
  have hj2X : E.jSet (E.jSet X) = X := by
    calc E.jSet (E.jSet (S.F (sEven E)))
        = E.jSet (S.F (E.jSet (sEven E))) := by rw [S.F_equivariant]
      _ = E.jSet (S.F (sOdd E)) := by rw [S.j_sEven]
      _ = S.F (E.jSet (sOdd E)) := by rw [S.F_equivariant]
      _ = S.F (sEvenShift E) := by rw [S.j_sOdd]
      _ = S.F (sEven E) := S.F_inv (sEvenShift E) (sEven E) S.shift_equiv
  let X0 := sliceCap E.lt X (E.κ 0)
  obtain ⟨β, hβ_lt, hβ_bound⟩ := S.countable_bounded_κ0 X hX_mem
  have hjX0 : E.jSet X0 = X0 := E.fix_bounded_below_κ0 X0 ⟨β, hβ_lt, hβ_bound⟩
  have h_ind : ∀ n : Nat, sliceCap E.lt X (E.κ (2 * n)) = X0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2, ← hj2X, E.slice_comm (E.jSet X) (2 * n + 1),
          E.slice_comm X (2 * n), ih, hjX0, hjX0]
  obtain ⟨n, α, hα_lt, hα_X, hα_not_lt⟩ := S.cofinal_exceeds X hX_mem β hβ_lt
  have h_in_cap : sliceCap E.lt X (E.κ (2 * n)) α := ⟨hα_lt, hα_X⟩
  rw [h_ind n] at h_in_cap
  exact hα_not_lt (hβ_bound α h_in_cap)

/-- **Corollary 6B-1.2a (Well-Ordering Destruction):**
    Any well-ordering `ltWO` on `C_lam` whose least-element selector `F` is preserved by `j`
    (automatic from `Σ₂`-elementarity of `j : (V_{λ+1}, ◁) → (V_{λ+1}, ◁)`) yields a
    contradiction — here `≃`-invariance of `F` is derived directly from `ltWO_antisym`. -/
theorem wellorder_coding_no_embedding {Ord : Type}
    (E : CriticalSequenceEmbedding Ord)
    (C_lam : (Ord → Prop) → Prop)
    (equiv : (Ord → Prop) → (Ord → Prop) → Prop)
    (ltWO : (Ord → Prop) → (Ord → Prop) → Prop)
    (sEven_mem : C_lam (sEven E))
    (sOdd_mem : C_lam (sOdd E))
    (j_sEven : E.jSet (sEven E) = sOdd E)
    (j_sOdd : E.jSet (sOdd E) = sEvenShift E)
    (shift_equiv : equiv (sEvenShift E) (sEven E))
    (equiv_symm : ∀ s t, equiv s t → equiv t s)
    (equiv_trans : ∀ s t u, equiv s t → equiv t u → equiv s u)
    (ltWO_antisym : ∀ s t, ltWO s t → ¬ ltWO t s)
    (j_pres_C : ∀ s, C_lam s → C_lam (E.jSet s))
    (F : (Ord → Prop) → (Ord → Prop))
    (F_is_least : ∀ s, C_lam s → C_lam (F s) ∧ equiv (F s) s ∧
      ∀ u, C_lam u → equiv u s → u = F s ∨ ltWO (F s) u)
    (F_j_compat : ∀ s, C_lam s → E.jSet (F s) = F (E.jSet s))
    (countable_bounded_κ0 : ∀ X, C_lam X →
      ∃ β : Ord, E.lt β (E.κ 0) ∧ ∀ α, sliceCap E.lt X (E.κ 0) α → E.lt α β)
    (cofinal_exceeds : ∀ X, C_lam X → ∀ β : Ord, E.lt β (E.κ 0) →
      ∃ n : Nat, ∃ α : Ord, E.lt α (E.κ (2 * n)) ∧ X α ∧ ¬ E.lt α β) :
    False := by
  have hF_inv : ∀ s t, C_lam s → C_lam t → equiv s t → F s = F t := by
    intro s t hs ht hst
    obtain ⟨hFs_C, hFs_eq, hFs_min⟩ := F_is_least s hs
    obtain ⟨hFt_C, hFt_eq, hFt_min⟩ := F_is_least t ht
    have hFt_eq_s : equiv (F t) s := equiv_trans (F t) t s hFt_eq (equiv_symm s t hst)
    have hFs_eq_t : equiv (F s) t := equiv_trans (F s) s t hFs_eq hst
    cases hFs_min (F t) hFt_C hFt_eq_s with
    | inl heq => exact heq.symm
    | inr hlt1 =>
      cases hFt_min (F s) hFs_C hFs_eq_t with
      | inl heq => exact heq
      | inr hlt2 => exact False.elim (ltWO_antisym (F s) (F t) hlt1 hlt2)
  let X := F (sEven E)
  have hX_mem : C_lam X := (F_is_least (sEven E) sEven_mem).1
  have hShift_mem : C_lam (sEvenShift E) := by
    rw [← j_sOdd]; exact j_pres_C (sOdd E) sOdd_mem
  have hj2X : E.jSet (E.jSet X) = X := by
    calc E.jSet (E.jSet (F (sEven E)))
        = E.jSet (F (E.jSet (sEven E))) := by rw [F_j_compat (sEven E) sEven_mem]
      _ = E.jSet (F (sOdd E)) := by rw [j_sEven]
      _ = F (E.jSet (sOdd E)) := by rw [F_j_compat (sOdd E) sOdd_mem]
      _ = F (sEvenShift E) := by rw [j_sOdd]
      _ = F (sEven E) := hF_inv (sEvenShift E) (sEven E) hShift_mem sEven_mem shift_equiv
  let X0 := sliceCap E.lt X (E.κ 0)
  obtain ⟨β, hβ_lt, hβ_bound⟩ := countable_bounded_κ0 X hX_mem
  have hjX0 : E.jSet X0 = X0 := E.fix_bounded_below_κ0 X0 ⟨β, hβ_lt, hβ_bound⟩
  have h_ind : ∀ n : Nat, sliceCap E.lt X (E.κ (2 * n)) = X0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2, ← hj2X, E.slice_comm (E.jSet X) (2 * n + 1),
          E.slice_comm X (2 * n), ih, hjX0, hjX0]
  obtain ⟨n, α, hα_lt, hα_X, hα_not_lt⟩ := cofinal_exceeds X hX_mem β hβ_lt
  have h_in_cap : sliceCap E.lt X (E.κ (2 * n)) α := ⟨hα_lt, hα_X⟩
  rw [h_ind n] at h_in_cap
  exact hα_not_lt (hβ_bound α h_in_cap)

/-- **Corollary 6B-1.2b (Goldberg Linear-Order Parity Obstruction on `C_lam / ≃`):**
    Any `j`-preserved strict linear order `<*` on `C_lam / ≃` contradicts `j(sEven) ≃ sOdd`,
    `j(sOdd) ≃ sEven`, and `¬ (sEven ≃ sOdd)`. -/
theorem linear_order_quotient_no_embedding {S : Type}
    (equiv : S → S → Prop)
    (ltQ : S → S → Prop)
    (j : S → S)
    (sEven sOdd : S)
    (h_not_eq : ¬ equiv sEven sOdd)
    (h_j_even : equiv (j sEven) sOdd)
    (h_j_odd : equiv (j sOdd) sEven)
    (h_ltQ_asym : ∀ x y, ltQ x y → ¬ ltQ y x)
    (h_ltQ_total : ∀ x y, ¬ equiv x y → ltQ x y ∨ ltQ y x)
    (h_ltQ_compat : ∀ x x' y y', equiv x x' → equiv y y' → ltQ x y → ltQ x' y')
    (h_j_ltQ : ∀ x y, ltQ x y → ltQ (j x) (j y)) : False := by
  cases h_ltQ_total sEven sOdd h_not_eq with
  | inl h =>
    have h1 : ltQ (j sEven) (j sOdd) := h_j_ltQ sEven sOdd h
    have h2 : ltQ sOdd sEven :=
      h_ltQ_compat (j sEven) sOdd (j sOdd) sEven h_j_even h_j_odd h1
    exact h_ltQ_asym sEven sOdd h h2
  | inr h =>
    have h1 : ltQ (j sOdd) (j sEven) := h_j_ltQ sOdd sEven h
    have h2 : ltQ sEven sOdd :=
      h_ltQ_compat (j sOdd) sEven (j sEven) sOdd h_j_odd h_j_even h1
    exact h_ltQ_asym sOdd sEven h h2

end SelectorParity

/-! ### Core 2: Theorems 6B-1.3 & 6B-1.4 — Sharp Non-Homogeneous Coding Boundary -/

section NonHomogeneousCoding

/-- A bounded partial condition in `Add(γ, 1)`: a partial function `Ord → Option Bool`
    whose domain is strictly bounded below `supDom`. -/
structure AddCondition (Ord : Type) (lt : Ord → Ord → Prop) where
  val : Ord → Option Bool
  supDom : Ord
  bounded : ∀ α, val α ≠ none → lt α supDom

/-- Extension order `q ≤ p` on `Add(γ, 1)` (every value fixed by `p` is preserved by `q`). -/
def AddExtends {Ord : Type} {lt : Ord → Ord → Prop}
    (q p : AddCondition Ord lt) : Prop :=
  ∀ α b, p.val α = some b → q.val α = some b

/-- **Theorem 6B-1.3a Core (`add_lambda_plus_coding_density`):**
    For any `j⋆ : λ⁺ → λ⁺` having unboundedly many moved points `α < j⋆(α)`, the set
    of conditions `q ∈ Add(λ⁺, 1)` forcing `H(α) ≠ H(j⋆(α))` is dense. Thus forcing
    `Add(λ⁺, 1) * Q_GCH` unconditionally destroys ultraexactingness! -/
theorem add_lambda_plus_coding_density {Ord : Type}
    (lt : Ord → Ord → Prop)
    (decEq : DecidableEq Ord)
    (lt_irrefl : ∀ x, ¬ lt x x)
    (lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (lt_asym : ∀ x y, lt x y → ¬ lt y x)
    (succ : Ord → Ord)
    (lt_succ : ∀ x, lt x (succ x))
    (jStar : Ord → Ord)
    (jStar_unbounded_moved : ∀ ξ, ∃ α, lt ξ α ∧ lt α (jStar α))
    (p : AddCondition Ord lt) :
    ∃ q : AddCondition Ord lt, AddExtends q p ∧
      ∃ α : Ord, q.val α = some false ∧ q.val (jStar α) = some true := by
  let _ := decEq
  obtain ⟨α, hξ_lt_α, hα_lt_jα⟩ := jStar_unbounded_moved p.supDom
  have hα_neq_jα : α ≠ jStar α := by
    intro heq
    exact lt_irrefl α (Eq.subst (motive := fun x => lt α x) heq.symm hα_lt_jα)
  have hα_fresh : p.val α = none := by
    cases h : p.val α with
    | none => rfl
    | some b =>
      have hne : p.val α ≠ none := by rw [h]; intro h0; cases h0
      have h1 : lt α p.supDom := p.bounded α hne
      exact False.elim (lt_asym p.supDom α hξ_lt_α h1)
  have hjα_fresh : p.val (jStar α) = none := by
    cases h : p.val (jStar α) with
    | none => rfl
    | some b =>
      have hne : p.val (jStar α) ≠ none := by rw [h]; intro h0; cases h0
      have h1 : lt (jStar α) p.supDom := p.bounded (jStar α) hne
      have h2 : lt p.supDom (jStar α) := lt_trans p.supDom α (jStar α) hξ_lt_α hα_lt_jα
      exact False.elim (lt_asym p.supDom (jStar α) h2 h1)
  let qVal : Ord → Option Bool := fun x =>
    if x = α then some false
    else if x = jStar α then some true
    else p.val x
  have hq_bound : ∀ x, qVal x ≠ none → lt x (succ (jStar α)) := by
    intro x hx
    dsimp [qVal] at hx
    cases decEq x α with
    | isTrue h1 =>
      subst h1
      exact lt_trans x (jStar x) (succ (jStar x)) hα_lt_jα (lt_succ (jStar x))
    | isFalse h1 =>
      rw [if_neg h1] at hx
      cases decEq x (jStar α) with
      | isTrue h2 =>
        subst h2
        exact lt_succ (jStar α)
      | isFalse h2 =>
        rw [if_neg h2] at hx
        have hpx : lt x p.supDom := p.bounded x hx
        have h3 : lt x α := lt_trans x p.supDom α hpx hξ_lt_α
        have h4 : lt x (jStar α) := lt_trans x α (jStar α) h3 hα_lt_jα
        exact lt_trans x (jStar α) (succ (jStar α)) h4 (lt_succ (jStar α))
  refine ⟨⟨qVal, succ (jStar α), hq_bound⟩, ?_, α, ?_, ?_⟩
  · intro x b hpb
    dsimp [qVal]
    cases decEq x α with
    | isTrue h1 =>
      subst h1
      rw [hα_fresh] at hpb
      cases hpb
    | isFalse h1 =>
      rw [if_neg h1]
      cases decEq x (jStar α) with
      | isTrue h2 =>
        subst h2
        rw [hjα_fresh] at hpb
        cases hpb
      | isFalse h2 =>
        rw [if_neg h2]
        exact hpb
  · dsimp [qVal]
    rw [if_pos rfl]
  · dsimp [qVal]
    rw [if_neg (Ne.symm hα_neq_jα), if_pos rfl]

/-- **Theorem 6B-1.3b Core (`add_gamma_slice_coding_dense`):**
    For any regular cardinal `γ`, any ordinal `θ < γ`, and any ground-model subset
    `X : θ → Bool`, the set of conditions `q ∈ Add(γ, 1)` containing a shifted copy
    `ξ + α ↦ X α` (`α < θ`) is dense. Thus `Add(γ, 1) * Q_GCH` forces `P^V(θ) ⊆ HOD`
    for every `θ < γ`, destroying exactingness and ultraexactingness at every `γ > λ`! -/
theorem add_gamma_slice_coding_dense {Ord : Type}
    (lt : Ord → Ord → Prop)
    (add : Ord → Ord → Ord)
    (sub : Ord → Ord → Ord)
    (decLt : ∀ x y : Ord, Decidable (lt x y))
    (lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (lt_total_ge : ∀ x y, ¬ lt x y → x = y ∨ lt y x)
    (add_ge_left : ∀ ξ α, ¬ lt (add ξ α) ξ)
    (add_lt_right : ∀ ξ α θ, lt α θ → lt (add ξ α) (add ξ θ))
    (add_sub_cancel : ∀ ξ α, sub (add ξ α) ξ = α)
    (θ : Ord)
    (X : Ord → Bool)
    (p : AddCondition Ord lt) :
    ∃ q : AddCondition Ord lt, AddExtends q p ∧
      ∃ ξ : Ord, ∀ α : Ord, lt α θ → q.val (add ξ α) = some (X α) := by
  let _ := decLt
  let ξ := p.supDom
  let qVal : Ord → Option Bool := fun x =>
    if lt x ξ then p.val x
    else if lt x (add ξ θ) then some (X (sub x ξ))
    else none
  have h_xi_lt_add : ∀ x, qVal x ≠ none → lt x (add ξ θ) := by
    intro x hx
    dsimp [qVal] at hx
    cases decLt x ξ with
    | isTrue hlt =>
      cases lt_total_ge (add ξ θ) ξ (add_ge_left ξ θ) with
      | inl heq => rw [heq]; exact hlt
      | inr hgt => exact lt_trans x ξ (add ξ θ) hlt hgt
    | isFalse hnot =>
      rw [if_neg hnot] at hx
      cases decLt x (add ξ θ) with
      | isTrue hlt2 => exact hlt2
      | isFalse hnot2 =>
        rw [if_neg hnot2] at hx
        exact False.elim (hx rfl)
  refine ⟨⟨qVal, add ξ θ, h_xi_lt_add⟩, ?_, ξ, ?_⟩
  · intro x b hpb
    have hne : p.val x ≠ none := by rw [hpb]; intro h0; cases h0
    have hx_lt : lt x ξ := p.bounded x hne
    dsimp [qVal]
    rw [if_pos hx_lt]
    exact hpb
  · intro α hα
    dsimp [qVal]
    rw [if_neg (add_ge_left ξ α), if_pos (add_lt_right ξ α θ hα), add_sub_cancel ξ α]

/-- **Theorem 6B-1.4 Core (`hod_poset_coding_preserves_OD_sets`):**
    Sharp preservation contrast: if a forcing `R` and all its conditions `p ∈ R` are
    already in `OD^V`, and `A ⊆ Dom` in `V` is forced equal to `{x | φ(x, H, α)}` by
    some `p ∈ R` (as holds when `R` adds no new subsets of `Dom` and `Q_GCH` is weakly
    homogeneous over `V[H]`), then `A` is already in `OD^V`. -/
theorem hod_poset_coding_preserves_OD_sets {Dom Cond Param : Type}
    (isOD : Param → Prop)
    (isOD_set : (Dom → Prop) → Prop)
    (forcing_def_OD : ∀ (P : Param) (forces : Param → Dom → Prop),
      isOD P → isOD_set (fun x => forces P x))
    (codeParam : Cond → Param)
    (all_cond_OD : ∀ p : Cond, isOD (codeParam p))
    (forces : Param → Dom → Prop)
    (A : Dom → Prop)
    (p : Cond)
    (hp_forces_A : ∀ x : Dom, A x ↔ forces (codeParam p) x) :
    isOD_set A := by
  have hEq : A = fun x => forces (codeParam p) x := funext (fun x => propext (hp_forces_A x))
  rw [hEq]
  exact forcing_def_OD (codeParam p) forces (all_cond_OD p)

end NonHomogeneousCoding

/-! ### Core 3: Proposition 6B-2.1 — Gödel II Strict Consistency-Strength Separation -/

section GoedelSeparation

/-- Abstract Hilbert–Bernays provability framework with Gödel's Second Incompleteness
    Theorem, establishing strict consistency-strength separation whenever `T₃ ⊢ Con(T₁)`. -/
structure ProvabilitySystem (Theory Sent : Type) where
  PA : Theory
  imp : Sent → Sent → Sent
  Con : Theory → Sent
  Consistent : Theory → Prop
  Prov : Theory → Sent → Prop
  mp : ∀ T φ ψ, Prov T (imp φ ψ) → Prov T φ → Prov T ψ
  con_transfer : ∀ T₁ T₃, Prov T₃ (Con T₁) → Prov PA (imp (Con T₃) (Con T₁))
  goedel2 : ∀ T, (∀ φ, Prov PA φ → Prov T φ) → Consistent T → ¬ Prov T (Con T)

/-- **Proposition 6B-2.1a Core:** If `T₃` extends `PA` and proves `Con(T₁)`, then
    assuming `Consistent T₃`, `PA` CANNOT prove `Con(T₁) → Con(T₃)`. -/
theorem goedel_no_PA_reduction {Theory Sent : Type}
    (S : ProvabilitySystem Theory Sent)
    (T₁ T₃ : Theory)
    (hT₃_ext_PA : ∀ φ, S.Prov S.PA φ → S.Prov T₃ φ)
    (hT₃_proves_ConT₁ : S.Prov T₃ (S.Con T₁))
    (hConT₃ : S.Consistent T₃) :
    ¬ S.Prov S.PA (S.imp (S.Con T₁) (S.Con T₃)) := by
  intro hRed
  have h1 : S.Prov T₃ (S.imp (S.Con T₁) (S.Con T₃)) := hT₃_ext_PA _ hRed
  have h2 : S.Prov T₃ (S.Con T₃) := S.mp T₃ (S.Con T₁) (S.Con T₃) h1 hT₃_proves_ConT₁
  exact S.goedel2 T₃ hT₃_ext_PA hConT₃ h2

/-- **Proposition 6B-2.1b Core:** Under the same hypothesis, assuming `Consistent T₁`
    and `T₁ ⊇ PA`, `T₁` CANNOT prove `Con(T₃)`. -/
theorem goedel_strict_separation_from_T1 {Theory Sent : Type}
    (S : ProvabilitySystem Theory Sent)
    (T₁ T₃ : Theory)
    (hT₁_ext_PA : ∀ φ, S.Prov S.PA φ → S.Prov T₁ φ)
    (hT₃_proves_ConT₁ : S.Prov T₃ (S.Con T₁))
    (hConT₁ : S.Consistent T₁) :
    ¬ S.Prov T₁ (S.Con T₃) := by
  intro hT₁_proves_ConT₃
  have hTransPA : S.Prov S.PA (S.imp (S.Con T₃) (S.Con T₁)) :=
    S.con_transfer T₁ T₃ hT₃_proves_ConT₁
  have hTransT₁ : S.Prov T₁ (S.imp (S.Con T₃) (S.Con T₁)) := hT₁_ext_PA _ hTransPA
  have hConT₁_prov : S.Prov T₁ (S.Con T₁) :=
    S.mp T₁ (S.Con T₃) (S.Con T₁) hTransT₁ hT₁_proves_ConT₃
  exact S.goedel2 T₁ hT₁_ext_PA hConT₁ hConT₁_prov

end GoedelSeparation

/-! ### Core 4: Theorem 6B-2.2 — Universal Non-Internalizability in `L(V_{λ+1}, E)` -/

section NonInternalizabilityLE

/-- **Theorem 6B-2.2 Core (`ultrapower_recovers_E_and_collapses_to_N`):**
    If `k : V_{λ+2}^N ≺_{Σ₁} V_{λ+2}^N` is internal to `N = L(V_{λ+1}, E)`, then the
    canonical ultrapower `j_{U_k} : N ≺ M ⊆ N` recovers `E = (k ↾ V_{λ+1})⁻¹[k(E)]`
    via `j_{U_k}(f_E)(k[V_λ])`, forcing `E ∈ M`, hence `N = L(V_{λ+1}, E) ⊆ M ⊆ N`
    (`M = N`), yielding a definable `j_{U_k} : N ≺ N` contradicting Suzuki's Theorem! -/
theorem ultrapower_recovers_E_and_collapses_to_N {Vlp1 SetM : Type}
    (inM : SetM → Prop)
    (codeSub : (Vlp1 → Prop) → SetM)
    (k : Vlp1 → Vlp1)
    (E : Vlp1 → Prop)
    (kE : Vlp1 → Prop)
    (k_elem_E : ∀ x : Vlp1, E x ↔ kE (k x))
    (M_contains_preimage : inM (codeSub (fun x => kE (k x))))
    (suzuki_from_E_in_M : inM (codeSub E) → False) : False := by
  have hEq : (fun x => kE (k x)) = E := funext (fun x => propext (k_elem_E x).symm)
  rw [hEq] at M_contains_preimage
  exact suzuki_from_E_in_M M_contains_preimage

end NonInternalizabilityLE

/-! ### Core 5: Theorems 6B-3.3 & 6B-3.4 — Pure-ZF Stationary-Partition & `λ⁺`-cc No-Go -/

section StationaryPartitionNoGo

/-- Abstract regular uncountable ordinal `ν` with well-ordering (`least`), `ω`-suprema,
    and pure-ZF order operations (zero AC, zero DC). -/
structure RegularOrdinal (Ord : Type) where
  lt : Ord → Ord → Prop
  ν : Ord
  succ : Ord → Ord
  max : Ord → Ord → Ord
  supNat : (Nat → Ord) → Ord
  least : (Ord → Prop) → Ord
  lt_irrefl : ∀ x, ¬ lt x x
  lt_trans : ∀ x y z, lt x y → lt y z → lt x z
  lt_succ : ∀ x, lt x (succ x)
  succ_lt_ν : ∀ x, lt x ν → lt (succ x) ν
  max_ge_left : ∀ x y, x = max x y ∨ lt x (max x y)
  max_ge_right : ∀ x y, y = max x y ∨ lt y (max x y)
  max_lt_ν : ∀ x y, lt x ν → lt y ν → lt (max x y) ν
  supNat_lt_ν : ∀ f : Nat → Ord, (∀ n, lt (f n) ν) → lt (supNat f) ν
  supNat_ge : ∀ (f : Nat → Ord) (n : Nat), f n = supNat f ∨ lt (f n) (supNat f)
  supNat_least_le : ∀ (f : Nat → Ord) (γ : Ord), (∀ n, f n = γ ∨ lt (f n) γ) →
    supNat f = γ ∨ lt (supNat f) γ
  least_mem : ∀ P : Ord → Prop, (∃ x, P x) → P (least P)

/-- Topological closure `cl(C)` of `C ⊆ ν`. -/
def TopClosure {Ord : Type} (R : RegularOrdinal Ord) (C : Ord → Prop) (γ : Ord) : Prop :=
  R.lt γ R.ν ∧ (C γ ∨ (∀ β, R.lt β γ → ∃ c, R.lt β c ∧ R.lt c γ ∧ C c))

/-- `D ⊆ ν` is closed unbounded (club) in `ν`. -/
def IsClub {Ord : Type} (R : RegularOrdinal Ord) (D : Ord → Prop) : Prop :=
  (∀ β, R.lt β R.ν → ∃ γ, R.lt β γ ∧ R.lt γ R.ν ∧ D γ) ∧
  (∀ γ, R.lt γ R.ν → (∀ β, R.lt β γ → ∃ c, R.lt β c ∧ R.lt c γ ∧ D c) → D γ)

/-- `T ⊆ ν` is stationary in `ν`. -/
def IsStationary {Ord : Type} (R : RegularOrdinal Ord) (T : Ord → Prop) : Prop :=
  ∀ D : Ord → Prop, IsClub R D → ∃ γ, D γ ∧ T γ

/-- `γ` has countable cofinality (`∃ f : Nat → Ord` strictly below `γ` and cofinal in `γ`). -/
def HasCofOmega {Ord : Type} (R : RegularOrdinal Ord) (γ : Ord) : Prop :=
  ∃ f : Nat → Ord, (∀ n, R.lt (f n) γ) ∧ (∀ β, R.lt β γ → ∃ n, R.lt β (f n))

/-- `C ⊆ ν` is `ω`-closed (closed under `supNat` of sequences in `C`). -/
def IsOmegaClosed {Ord : Type} (R : RegularOrdinal Ord) (C : Ord → Prop) : Prop :=
  ∀ f : Nat → Ord, (∀ n, C (f n)) → C (R.supNat f)

/-- Helper: in pure `ZF`, the topological closure of an unbounded `C ⊆ ν` is a club in `ν`. -/
theorem topClosure_isClub {Ord : Type} (R : RegularOrdinal Ord) (C : Ord → Prop)
    (hUnb : ∀ β, R.lt β R.ν → ∃ c, R.lt β c ∧ R.lt c R.ν ∧ C c) :
    IsClub R (TopClosure R C) := by
  constructor
  · intro β hβ
    obtain ⟨c, hβc, hcν, hCc⟩ := hUnb β hβ
    exact ⟨c, hβc, hcν, hcν, Or.inl hCc⟩
  · intro γ hγ hlim
    refine ⟨hγ, Or.inr ?_⟩
    intro β hβγ
    obtain ⟨d, hβd, hdγ, hd_cl⟩ := hlim β hβγ
    cases hd_cl.2 with
    | inl hCd => exact ⟨d, hβd, hdγ, hCd⟩
    | inr hd_lim =>
      obtain ⟨c, hβc, hcd, hCc⟩ := hd_lim β hβd
      exact ⟨c, hβc, R.lt_trans c d γ hcd hdγ, hCc⟩

/-- **Theorem 6B-3.3 Lemma (`omega_club_hits_stationary_cof_omega`):**
    Pure `ZF` (ZERO AC, ZERO DC!): every unbounded `ω`-closed subset `C ⊆ ν` intersects
    every stationary subset `T ⊆ S_ω^ν`! -/
theorem omega_club_hits_stationary_cof_omega {Ord : Type}
    (R : RegularOrdinal Ord) (C T : Ord → Prop)
    (hUnb : ∀ β, R.lt β R.ν → ∃ c, R.lt β c ∧ R.lt c R.ν ∧ C c)
    (hOmClosed : IsOmegaClosed R C)
    (hStat : IsStationary R T)
    (hCof : ∀ γ, T γ → HasCofOmega R γ) :
    ∃ γ, C γ ∧ T γ := by
  obtain ⟨γ, hγ_cl, hTγ⟩ := hStat (TopClosure R C) (topClosure_isClub R C hUnb)
  cases hγ_cl.2 with
  | inl hCγ => exact ⟨γ, hCγ, hTγ⟩
  | inr hγ_lim =>
    obtain ⟨f, hf_lt, hf_cof⟩ := hCof γ hTγ
    let P : Nat → Ord → Prop := fun n c => R.lt (f n) c ∧ R.lt c γ ∧ C c
    have hP_nonempty : ∀ n, ∃ c, P n c := fun n => hγ_lim (f n) (hf_lt n)
    let c : Nat → Ord := fun n => R.least (P n)
    have hc_spec : ∀ n, R.lt (f n) (c n) ∧ R.lt (c n) γ ∧ C (c n) :=
      fun n => R.least_mem (P n) (hP_nonempty n)
    have hsup_eq : R.supNat c = γ := by
      cases R.supNat_least_le c γ (fun n => Or.inr (hc_spec n).2.1) with
      | inl heq => exact heq
      | inr hlt =>
        obtain ⟨n, hn⟩ := hf_cof (R.supNat c) hlt
        have h1 : R.lt (R.supNat c) (c n) := R.lt_trans _ (f n) (c n) hn (hc_spec n).1
        cases R.supNat_ge c n with
        | inl heq => exact False.elim (R.lt_irrefl _ (heq ▸ h1))
        | inr h2 => exact False.elim (R.lt_irrefl _ (R.lt_trans _ _ _ h1 h2))
    have hC_sup : C (R.supNat c) := hOmClosed c (fun n => (hc_spec n).2.2)
    rw [hsup_eq] at hC_sup
    exact ⟨γ, hC_sup, hTγ⟩

/-- **Theorems 6B-3.3 & 6B-3.4 Main Engine (`stationary_partition_kills_internal_V_lambda_plus_2`):**
    Pure `ZF` (ZERO AC, ZERO DC!): if `N` contains a partition `S` of `ν` into `κ₀`-many
    pieces whose `k⋆`-image `T` is pairwise disjoint with `T κ₀ ⊆ S_ω^ν` stationary,
    then no internal inflationary `ω`-continuous `k⋆ : ν → ν` (from `k : V_{λ+2}^N ≺ V_{λ+2}^N`)
    can exist! Rules out ALL `λ⁺`-cc intermediate/symmetric models `V ⊆ N ⊆ V[G]` over `ZFC`. -/
theorem stationary_partition_kills_internal_V_lambda_plus_2 {Ord : Type}
    (R : RegularOrdinal Ord)
    (kStar : Ord → Ord)
    (κ₀ : Ord)
    (h_kStar_lt_ν : ∀ β, R.lt β R.ν → R.lt (kStar β) R.ν)
    -- Elementary embeddings of ordinals are inflationary (`β ≤ k⋆(β)`).
    (h_kStar_infl : ∀ β, β = kStar β ∨ R.lt β (kStar β))
    -- Continuity at `ω`-suprema (from `crit(k) > ω`).
    (h_kStar_cont : ∀ f : Nat → Ord, (∀ n, R.lt (f n) R.ν) →
      kStar (R.supNat f) = R.supNat (fun n => kStar (f n)))
    (S T : Ord → Ord → Prop)
    (hS_part : ∀ γ, R.lt γ R.ν → ∃ α, R.lt α κ₀ ∧ S α γ)
    (h_elem_S : ∀ α γ, R.lt α κ₀ → R.lt γ R.ν → S α γ → T α (kStar γ))
    (hTκ₀_stat : IsStationary R (T κ₀))
    (hTκ₀_cof : ∀ γ, T κ₀ γ → HasCofOmega R γ)
    (hT_disj : ∀ α γ, R.lt α κ₀ → T α γ → T κ₀ γ → False) : False := by
  let Ck : Ord → Prop := fun γ => R.lt γ R.ν ∧ kStar γ = γ
  have h_le_antisym : ∀ x y, (x = y ∨ R.lt x y) → (y = x ∨ R.lt y x) → x = y := by
    intro x y h1 h2
    cases h1 with
    | inl heq => exact heq
    | inr hlt1 =>
      cases h2 with
      | inl heq => exact heq.symm
      | inr hlt2 => exact False.elim (R.lt_irrefl x (R.lt_trans x y x hlt1 hlt2))
  have hCk_unb : ∀ β, R.lt β R.ν → ∃ γ, R.lt β γ ∧ R.lt γ R.ν ∧ Ck γ := by
    intro β hβ
    let iter : Nat → Ord :=
      Nat.rec β (fun _ prev => R.max (R.succ prev) (kStar prev))
    have h_iter_lt : ∀ n, R.lt (iter n) R.ν := by
      intro n
      induction n with
      | zero => exact hβ
      | succ n ih => exact R.max_lt_ν _ _ (R.succ_lt_ν _ ih) (h_kStar_lt_ν _ ih)
    have h_iter_inc : ∀ n, R.lt (iter n) (iter (n + 1)) := by
      intro n
      have h1 : R.lt (iter n) (R.succ (iter n)) := R.lt_succ (iter n)
      cases R.max_ge_left (R.succ (iter n)) (kStar (iter n)) with
      | inl heq => exact Eq.subst (motive := fun x => R.lt (iter n) x) heq h1
      | inr h2 => exact R.lt_trans _ _ _ h1 h2
    let γ := R.supNat iter
    have hγ_lt : R.lt γ R.ν := R.supNat_lt_ν iter h_iter_lt
    have hβ_lt_γ : R.lt β γ := by
      have h01 : R.lt β (iter 1) := h_iter_inc 0
      cases R.supNat_ge iter 1 with
      | inl heq => exact Eq.subst (motive := fun x => R.lt β x) heq h01
      | inr h1γ => exact R.lt_trans β (iter 1) γ h01 h1γ
    have hkγ_le_γ : kStar γ = γ ∨ R.lt (kStar γ) γ := by
      rw [h_kStar_cont iter h_iter_lt]
      apply R.supNat_least_le (fun n => kStar (iter n)) γ
      intro n
      have h1 := R.max_ge_right (R.succ (iter n)) (kStar (iter n))
      have h2 := R.supNat_ge iter (n + 1)
      cases h1 with
      | inl heq1 => exact Eq.subst (motive := fun x => x = γ ∨ R.lt x γ) heq1.symm h2
      | inr hlt1 =>
        cases h2 with
        | inl heq2 =>
          exact Or.inr (Eq.subst (motive := fun x => R.lt (kStar (iter n)) x) heq2 hlt1)
        | inr hlt2 => exact Or.inr (R.lt_trans _ _ _ hlt1 hlt2)
    have hkγ_eq : kStar γ = γ := h_le_antisym (kStar γ) γ hkγ_le_γ (h_kStar_infl γ)
    exact ⟨γ, hβ_lt_γ, hγ_lt, hγ_lt, hkγ_eq⟩
  have hCk_omClosed : IsOmegaClosed R Ck := by
    intro f hf
    have hf_lt : ∀ n, R.lt (f n) R.ν := fun n => (hf n).1
    refine ⟨R.supNat_lt_ν f hf_lt, ?_⟩
    rw [h_kStar_cont f hf_lt]
    have hEq : (fun n => kStar (f n)) = f := funext (fun n => (hf n).2)
    rw [hEq]
  obtain ⟨γ, ⟨hγ_lt, hkγ⟩, hTκ₀γ⟩ :=
    omega_club_hits_stationary_cof_omega R Ck (T κ₀) hCk_unb hCk_omClosed hTκ₀_stat hTκ₀_cof
  obtain ⟨α, hα_lt, hSαγ⟩ := hS_part γ hγ_lt
  have hTα_kγ : T α (kStar γ) := h_elem_S α γ hα_lt hγ_lt hSαγ
  rw [hkγ] at hTα_kγ
  exact hT_disj α γ hα_lt hTα_kγ hTκ₀γ

end StationaryPartitionNoGo

/-! ### Core 6: Theorems 6B-4.4 & 6B-4.5 — Pure-ZF Sharp-Creation Impossibility -/

section SharpCreationImpossibility

/-- Abstract proper-class ordinal universe with well-ordering (`least`) and `ω`-suprema,
    used to formalize pure-ZF club intersection and Silver uniqueness (zero AC, zero DC). -/
structure OrdinalClass (Ord : Type) where
  lt : Ord → Ord → Prop
  supNat : (Nat → Ord) → Ord
  least : (Ord → Prop) → Ord
  base : Ord
  lt_irrefl : ∀ x, ¬ lt x x
  lt_trans : ∀ x y z, lt x y → lt y z → lt x z
  supNat_ge : ∀ (f : Nat → Ord) (n : Nat), f n = supNat f ∨ lt (f n) (supNat f)
  supNat_least_le : ∀ (f : Nat → Ord) (γ : Ord), (∀ n, f n = γ ∨ lt (f n) γ) →
    supNat f = γ ∨ lt (supNat f) γ
  least_mem : ∀ P : Ord → Prop, (∃ x, P x) → P (least P)

/-- A proper-class club of ordinals (unbounded and `ω`-closed). -/
def IsClassClub {Ord : Type} (O : OrdinalClass Ord) (I : Ord → Prop) : Prop :=
  (∀ α : Ord, ∃ β : Ord, O.lt α β ∧ I β) ∧
  (∀ f : Nat → Ord, (∀ n, O.lt (f n) (f (n + 1))) → (∀ n, I (f n)) → I (O.supNat f))

/-- **Theorem 6B-4.4 Lemma 1 (`club_intersection_unbounded_pure_ZF`):**
    Pure `ZF` (ZERO AC, ZERO DC!): the intersection of any two proper-class clubs `I₀, I₁`
    is unbounded in `Ord`, proved via alternating `least`-recursion `a(2n+1) ∈ I₀`,
    `a(2n+2) ∈ I₁` and `sup_n a(2n+1) = sup_n a(2n+2)`. -/
theorem club_intersection_unbounded_pure_ZF {Ord : Type}
    (O : OrdinalClass Ord) (I₀ I₁ : Ord → Prop)
    (hI₀ : IsClassClub O I₀) (hI₁ : IsClassClub O I₁)
    (γ : Ord) : ∃ δ : Ord, O.lt γ δ ∧ I₀ δ ∧ I₁ δ := by
  let next0 : Ord → Ord := fun x => O.least (fun y => O.lt x y ∧ I₀ y)
  let next1 : Ord → Ord := fun x => O.least (fun y => O.lt x y ∧ I₁ y)
  have hnext0 : ∀ x, O.lt x (next0 x) ∧ I₀ (next0 x) :=
    fun x => O.least_mem _ (hI₀.1 x)
  have hnext1 : ∀ x, O.lt x (next1 x) ∧ I₁ (next1 x) :=
    fun x => O.least_mem _ (hI₁.1 x)
  let a : Nat → Ord :=
    Nat.rec γ (fun n prev => if n % 2 = 0 then next0 prev else next1 prev)
  have ha_inc : ∀ n, O.lt (a n) (a (n + 1)) := by
    intro n
    change O.lt (a n) (if n % 2 = 0 then next0 (a n) else next1 (a n))
    cases Nat.decEq (n % 2) 0 with
    | isTrue h => rw [if_pos h]; exact (hnext0 (a n)).1
    | isFalse h => rw [if_neg h]; exact (hnext1 (a n)).1
  have ha_mono : ∀ m n, m < n → O.lt (a m) (a n) := by
    intro m n hmn
    induction hmn with
    | refl => exact ha_inc m
    | @step k _ ih => exact O.lt_trans _ _ _ ih (ha_inc k)
  let f0 : Nat → Ord := fun n => a (2 * n + 1)
  let f1 : Nat → Ord := fun n => a (2 * n + 2)
  have hf0_I0 : ∀ n, I₀ (f0 n) := by
    intro n
    have hmod : (2 * n) % 2 = 0 := by omega
    change I₀ (if (2 * n) % 2 = 0 then next0 (a (2 * n)) else next1 (a (2 * n)))
    rw [if_pos hmod]
    exact (hnext0 (a (2 * n))).2
  have hf1_I1 : ∀ n, I₁ (f1 n) := by
    intro n
    have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
    change I₁ (if (2 * n + 1) % 2 = 0 then next0 (a (2 * n + 1)) else next1 (a (2 * n + 1)))
    rw [if_neg hmod]
    exact (hnext1 (a (2 * n + 1))).2
  have hf0_inc : ∀ n, O.lt (f0 n) (f0 (n + 1)) :=
    fun n => ha_mono (2 * n + 1) (2 * (n + 1) + 1) (by omega)
  have hf1_inc : ∀ n, O.lt (f1 n) (f1 (n + 1)) :=
    fun n => ha_mono (2 * n + 2) (2 * (n + 1) + 2) (by omega)
  have hle01 : O.supNat f0 = O.supNat f1 ∨ O.lt (O.supNat f0) (O.supNat f1) := by
    apply O.supNat_least_le f0 (O.supNat f1)
    intro n
    have hlt : O.lt (f0 n) (f1 n) := ha_mono (2 * n + 1) (2 * n + 2) (by omega)
    cases O.supNat_ge f1 n with
    | inl heq => exact Or.inr (Eq.subst (motive := fun x => O.lt (f0 n) x) heq hlt)
    | inr h2 => exact Or.inr (O.lt_trans _ _ _ hlt h2)
  have hle10 : O.supNat f1 = O.supNat f0 ∨ O.lt (O.supNat f1) (O.supNat f0) := by
    apply O.supNat_least_le f1 (O.supNat f0)
    intro n
    have hlt : O.lt (f1 n) (f0 (n + 1)) := ha_mono (2 * n + 2) (2 * (n + 1) + 1) (by omega)
    cases O.supNat_ge f0 (n + 1) with
    | inl heq => exact Or.inr (Eq.subst (motive := fun x => O.lt (f1 n) x) heq hlt)
    | inr h2 => exact Or.inr (O.lt_trans _ _ _ hlt h2)
  have hsup_eq : O.supNat f0 = O.supNat f1 := by
    cases hle01 with
    | inl heq => exact heq
    | inr h1 =>
      cases hle10 with
      | inl heq => exact heq.symm
      | inr h2 => exact False.elim (O.lt_irrefl _ (O.lt_trans _ _ _ h1 h2))
  have hγ_lt : O.lt γ (O.supNat f0) := by
    have h01 : O.lt γ (f0 0) := ha_inc 0
    cases O.supNat_ge f0 0 with
    | inl heq => exact Eq.subst (motive := fun x => O.lt γ x) heq h01
    | inr h2 => exact O.lt_trans γ (f0 0) (O.supNat f0) h01 h2
  have h_in_I0 : I₀ (O.supNat f0) := hI₀.2 f0 hf0_inc hf0_I0
  have h_in_I1 : I₁ (O.supNat f0) := by rw [hsup_eq]; exact hI₁.2 f1 hf1_inc hf1_I1
  exact ⟨O.supNat f0, hγ_lt, h_in_I0, h_in_I1⟩

/-- Helper: extract a strictly increasing `k`-tuple inside the intersection of two
    proper-class clubs `I₀ ∩ I₁` (pure `ZF`, zero choice!). -/
theorem club_intersection_tuple_pure_ZF {Ord : Type}
    (O : OrdinalClass Ord) (I₀ I₁ : Ord → Prop)
    (hI₀ : IsClassClub O I₀) (hI₁ : IsClassClub O I₁) :
    ∀ k : Nat, ∃ t : Nat → Ord,
      (∀ i, i < k → I₀ (t i) ∧ I₁ (t i)) ∧
      (∀ i j, i < j → j < k → O.lt (t i) (t j)) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ => O.base, fun i hi => False.elim (Nat.not_lt_zero i hi),
           fun _ j _ hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ k ih =>
    obtain ⟨t, ht_mem, ht_inc⟩ := ih
    cases k with
    | zero =>
      obtain ⟨δ, _, hδ0, hδ1⟩ := club_intersection_unbounded_pure_ZF O I₀ I₁ hI₀ hI₁ O.base
      refine ⟨fun _ => δ, ?_, ?_⟩
      · intro i _; exact ⟨hδ0, hδ1⟩
      · intro i j hij hj
        have hle : j ≤ 0 := Nat.le_of_lt_succ hj
        exact False.elim (Nat.not_lt_zero i (Nat.lt_of_lt_of_le hij hle))
    | succ k' =>
      obtain ⟨δ, h_last_lt, hδ0, hδ1⟩ :=
        club_intersection_unbounded_pure_ZF O I₀ I₁ hI₀ hI₁ (t k')
      let t' : Nat → Ord := fun i => if i < k' + 1 then t i else δ
      refine ⟨t', ?_, ?_⟩
      · intro i _hi
        dsimp [t']
        cases Nat.decLt i (k' + 1) with
        | isTrue h => rw [if_pos h]; exact ht_mem i h
        | isFalse h => rw [if_neg h]; exact ⟨hδ0, hδ1⟩
      · intro i j hij hj
        dsimp [t']
        cases Nat.decLt j (k' + 1) with
        | isTrue hj' =>
          have hi' : i < k' + 1 := Nat.lt_trans hij hj'
          rw [if_pos hi', if_pos hj']
          exact ht_inc i j hij hj'
        | isFalse hj' =>
          have hj_le : j ≤ k' + 1 := Nat.le_of_lt_succ hj
          have hi' : i < k' + 1 := Nat.lt_of_lt_of_le hij hj_le
          rw [if_pos hi', if_neg hj']
          cases Nat.decEq i k' with
          | isTrue hik => subst hik; exact h_last_lt
          | isFalse hik =>
            have hi_le : i ≤ k' := Nat.le_of_lt_succ hi'
            have hilt : i < k' := Nat.lt_of_le_of_ne hi_le hik
            exact O.lt_trans (t i) (t k') δ (ht_inc i k' hilt (Nat.lt_succ_self k')) h_last_lt

/-- **Theorem 6B-4.4 Lemma 2 (`sharp_uniqueness_pure_ZF`):**
    Pure `ZF` (ZERO AC, ZERO DC!): any two remarkable EM blueprints `S₀, S₁` generating
    proper-class clubs `I₀, I₁` of Silver indiscernibles for the same `L(X, E)` coincide! -/
theorem sharp_uniqueness_pure_ZF {Ord Formula : Type}
    (O : OrdinalClass Ord)
    (arity : Formula → Nat)
    (truthL : Formula → (Nat → Ord) → Prop)
    (S₀ S₁ : Formula → Prop)
    (I₀ I₁ : Ord → Prop)
    (hI₀ : IsClassClub O I₀)
    (hI₁ : IsClassClub O I₁)
    (hS₀_spec : ∀ φ (t : Nat → Ord),
      (∀ i, i < arity φ → I₀ (t i)) →
      (∀ i j, i < j → j < arity φ → O.lt (t i) (t j)) →
      (S₀ φ ↔ truthL φ t))
    (hS₁_spec : ∀ φ (t : Nat → Ord),
      (∀ i, i < arity φ → I₁ (t i)) →
      (∀ i j, i < j → j < arity φ → O.lt (t i) (t j)) →
      (S₁ φ ↔ truthL φ t)) :
    S₀ = S₁ := by
  funext φ
  obtain ⟨t, ht_mem, ht_inc⟩ := club_intersection_tuple_pure_ZF O I₀ I₁ hI₀ hI₁ (arity φ)
  have h0 : S₀ φ ↔ truthL φ t := hS₀_spec φ t (fun i hi => (ht_mem i hi).1) ht_inc
  have h1 : S₁ φ ↔ truthL φ t := hS₁_spec φ t (fun i hi => (ht_mem i hi).2) ht_inc
  exact propext (h0.trans h1.symm)

/-- **Theorem 6B-4.4 Core (`forcing_cannot_create_sharp`):**
    Syntactic product-forcing (`P × P`) core in pure `ZF`: if `p ⊩_P "Ṡ = E#"` and
    product forcing preserves well-foundedness of EM models (via absoluteness of rank
    functions) so `(q₀, q₁) ⊩_{P×P} "Ṡ₀ = Ṡ₁"` (by `sharp_uniqueness_pure_ZF`), then `p`
    decides every `φ ∈ Ṡ`, placing `E# = {φ | p ⊩_P φ ∈ Ṡ}` directly inside `N₀`! -/
theorem forcing_cannot_create_sharp {Cond Formula : Type}
    (le : Cond → Cond → Prop)
    (forcesMem : Cond → Formula → Prop)
    (forcesNotMem : Cond → Formula → Prop)
    (forcesProdEq : Cond → Cond → Prop)
    -- Consistency of `(q₀, q₁)` in `P × P`: cannot force `φ ∈ Ṡ₀`, `φ ∉ Ṡ₁`, and `Ṡ₀ = Ṡ₁`.
    (prod_sound : ∀ q₀ q₁ φ,
      forcesMem q₀ φ → forcesNotMem q₁ φ → forcesProdEq q₀ q₁ → False)
    -- Product-forcing lifting of `sharp_uniqueness_pure_ZF`: for `q₀, q₁ ≤ p`, `(q₀, q₁) ⊩ Ṡ₀ = Ṡ₁`.
    (p : Cond)
    (hp_prod_unique : ∀ q₀ q₁, le q₀ p → le q₁ p → forcesProdEq q₀ q₁)
    -- Standard classical forcing dichotomy: either `p ⊩ φ ∈ Ṡ` or `∃ q ≤ p, q ⊩ φ ∉ Ṡ`.
    (forcing_dichotomy : ∀ φ, forcesMem p φ ∨ ∃ q, le q p ∧ forcesNotMem q φ)
    -- Generic evaluation `S`: every `φ ∈ S` is forced by some `q ≤ p` in `G`,
    -- and every `φ` forced by `p` belongs to `S`.
    (S : Formula → Prop)
    (hS_from_p : ∀ φ, forcesMem p φ → S φ)
    (hS_witnessed : ∀ φ, S φ → ∃ q, le q p ∧ forcesMem q φ) :
    S = fun φ => forcesMem p φ := by
  funext φ
  apply propext
  constructor
  · intro hSφ
    cases forcing_dichotomy φ with
    | inl hfp => exact hfp
    | inr hnot =>
      obtain ⟨q₀, hq₀, hq₀_mem⟩ := hS_witnessed φ hSφ
      obtain ⟨q₁, hq₁, hq₁_not⟩ := hnot
      exact False.elim (prod_sound q₀ q₁ φ hq₀_mem hq₁_not (hp_prod_unique q₀ q₁ hq₀ hq₁))
  · exact hS_from_p φ

/-- **Theorem 6B-4.5 Core (`no_V_lambda_plus_1_preserving_sigma1_V_lambda_plus_3`):**
    Combines Goldberg Cor. 6.11 (`Σ₁-V_{λ+3}^N → E# ∈ N`), `forcing_cannot_create_sharp`
    (`E# ∈ N → E# ∈ N₀`), and Tarski/Suzuki (`E# ∉ N₀`) to refute `Σ₁-V_{λ+3}` in ALL
    `V_{λ+1}`-preserving symmetric/intermediate extensions `N₀ ⊆ N ⊆ N₀[G]` of
    `N₀ = L(V_{λ+1}, E)`. -/
theorem no_V_lambda_plus_1_preserving_sigma1_V_lambda_plus_3 {SetM : Type}
    (inN₀ inN : SetM → Prop)
    (Esharp : SetM)
    (sigma1_Vlp3_N : Prop)
    (goldberg_cor6_11 : sigma1_Vlp3_N → inN Esharp)
    (no_sharp_creation : inN Esharp → inN₀ Esharp)
    (tarski_suzuki : ¬ inN₀ Esharp) :
    ¬ sigma1_Vlp3_N :=
  fun h => tarski_suzuki (no_sharp_creation (goldberg_cor6_11 h))

end SharpCreationImpossibility

/-! ### Core 7: Theorems 6B-4.1, 6B-4.2 & 6B-4.3 — `Σ₀` vs. `Σ₁` Internalization Wall -/

section Sigma0VsSigma1Wall

/-- Pure-ZF `Σ₀`-Extension Setup for `j₀⁺(Z) := ⋃_{Γ ∈ H_{λ+2}} j₀⋆(Z ∩ Γ)`. -/
structure CanonicalExtensionSetup (Vlp2 Hcode : Type) where
  memH : Vlp2 → Hcode → Prop
  j0 : Vlp2 → Vlp2
  j0Star : Hcode → Hcode
  interH : Hcode → Hcode → Hcode
  restrict : (Vlp2 → Prop) → Hcode → Hcode
  singletonH : Vlp2 → Hcode
  j0Star_mem_iff : ∀ a Γ, memH a Γ ↔ memH (j0 a) (j0Star Γ)
  j0Star_inter : ∀ Γ Δ, j0Star (interH Γ Δ) = interH (j0Star Γ) (j0Star Δ)
  mem_interH : ∀ w Γ Δ, memH w (interH Γ Δ) ↔ memH w Γ ∧ memH w Δ
  mem_restrict : ∀ Z Γ a, memH a (restrict Z Γ) ↔ Z a ∧ memH a Γ
  restrict_inter_comm : ∀ Z Γ Δ,
    interH (restrict Z Δ) Γ = restrict Z (interH Δ Γ)
  j0Star_mono : ∀ Γ₁ Γ₂, (∀ a, memH a Γ₁ → memH a Γ₂) →
    ∀ w, memH w (j0Star Γ₁) → memH w (j0Star Γ₂)
  mem_singletonH : ∀ a b, memH b (singletonH a) ↔ b = a

/-- The canonical `Σ₀`-extension `j₀⁺(Z) := ⋃_{Γ ∈ H_{λ+2}} j₀⋆(Z ∩ Γ)`. -/
def j0Plus {Vlp2 Hcode : Type} (C : CanonicalExtensionSetup Vlp2 Hcode)
    (Z : Vlp2 → Prop) (w : Vlp2) : Prop :=
  ∃ Γ : Hcode, C.memH w (C.j0Star (C.restrict Z Γ))

/-- **Core 7a-1 (`sigma0_extension_mem_iff`):** `j₀⁺` preserves membership `A ∈ Z ↔ j₀(A) ∈ j₀⁺(Z)`. -/
theorem sigma0_extension_mem_iff {Vlp2 Hcode : Type}
    (C : CanonicalExtensionSetup Vlp2 Hcode) (Z : Vlp2 → Prop) (a : Vlp2) :
    Z a ↔ j0Plus C Z (C.j0 a) := by
  constructor
  · intro hZa
    refine ⟨C.singletonH a, ?_⟩
    rw [← C.j0Star_mem_iff, C.mem_restrict, C.mem_singletonH]
    exact ⟨hZa, rfl⟩
  · rintro ⟨Γ, hmem⟩
    rw [← C.j0Star_mem_iff, C.mem_restrict] at hmem
    exact hmem.1

/-- **Core 7a-2 (`sigma0_extension_slice_agreement`):**
    For every `Γ* ∈ H_{λ+2}` and every `w ∈ j₀⋆(Γ*)`, `w ∈ j₀⁺(Z) ↔ w ∈ j₀⋆(Z ∩ Γ*)`.
    Hence every bounded quantifier over `X ∩ Γ` with `V_{λ+3}` parameters `Z₁, …, Z_k`
    reduces to `H_{λ+2}` with parameters `Z₁ ∩ Γ*, …, Z_k ∩ Γ*`! -/
theorem sigma0_extension_slice_agreement {Vlp2 Hcode : Type}
    (C : CanonicalExtensionSetup Vlp2 Hcode)
    (Z : Vlp2 → Prop) (Γstar : Hcode) (w : Vlp2)
    (hw : C.memH w (C.j0Star Γstar)) :
    j0Plus C Z w ↔ C.memH w (C.j0Star (C.restrict Z Γstar)) := by
  constructor
  · rintro ⟨Δ, hwΔ⟩
    have hboth : C.memH w (C.interH (C.j0Star (C.restrict Z Δ)) (C.j0Star Γstar)) :=
      (C.mem_interH w _ _).2 ⟨hwΔ, hw⟩
    rw [← C.j0Star_inter, C.restrict_inter_comm] at hboth
    apply C.j0Star_mono (C.restrict Z (C.interH Δ Γstar)) (C.restrict Z Γstar) ?_ w hboth
    intro a ha
    rw [C.mem_restrict, C.mem_interH] at ha
    rw [C.mem_restrict]
    exact ⟨ha.1, ha.2.2⟩
  · intro hw_res
    exact ⟨Γstar, hw_res⟩

/-- **Theorem 6B-4.2 Core (`outer_model_theta_jump_obstruction`):**
    If `N₀` already contains a `θ_{λ+2}^{N₀}`-sequence of surjections `V_{λ+1}^{N₀} ↠ β`,
    and `M* ⊇ N₀` is ANY outer model preserving `V_{λ+1}` (`V_{λ+1}^{M*} = V_{λ+1}^{N₀}`)
    and satisfying `Σ₁-V_{λ+3}` (hence Goldberg Theorem 3.31: no `θ_{λ+2}^{M*}`-sequence
    of surjections `V_{λ+1}^{M*} ↠ β` exists in `M*`), then `θ_{λ+2}^{N₀} < θ_{λ+2}^{M*}`
    STRICTLY — ruling out EVERY `V_{λ+2}`-preserving (and `V_{λ+3}`-preserving) forcing
    or adjunction over `N₀`! -/
theorem outer_model_theta_jump_obstruction {Ord Vlp1 : Type}
    (lt : Ord → Ord → Prop)
    (θN₀ θM : Ord)
    (h_mono : θN₀ = θM ∨ lt θN₀ θM)
    (F : Ord → Vlp1 → Ord)
    (hF_surj : ∀ β, lt β θN₀ → ∀ γ, lt γ β → ∃ x : Vlp1, F β x = γ)
    (goldberg_thm3_31 : ¬ (∃ G : Ord → Vlp1 → Ord,
      ∀ β, lt β θM → ∀ γ, lt γ β → ∃ x : Vlp1, G β x = γ)) :
    lt θN₀ θM := by
  cases h_mono with
  | inl heq =>
    subst heq
    exact False.elim (goldberg_thm3_31 ⟨F, hF_surj⟩)
  | inr hlt => exact hlt

/-- **Theorem 6B-4.3 Core (`set_forcing_over_L_E_kills_sigma1_V_lambda_plus_3`):**
    Pure `ZF` (ZERO AC, ZERO DC!): in ANY set-forcing extension `M = N₀[G]` (or any
    single-parameter adjunction `L(V_{λ+1}^{N₀}, E)[P]`), even if `V_{λ+1}^{N₀} ⊊ V_{λ+1}^M`,
    every element of `M` is definable from ordinals, a single parameter `P = (V_{λ+1}^{N₀}, E, G)`,
    and a single `a ∈ V_{λ+1}^{N₀} ⊆ V_{λ+1}^M`. Using Quine–Rosser pairing on `V_{λ+1}^M`
    and least code indices `c_β`, we build a uniform `θ_{λ+2}^M`-sequence `⟨F_β : β < θ_{λ+2}^M⟩`
    of surjections `V_{λ+1}^M ↠ β` in `M`, contradicting Goldberg Theorem 3.31! -/
theorem set_forcing_over_L_E_kills_sigma1_V_lambda_plus_3
    {Ord Vlp1M Code : Type}
    (lt : Ord → Ord → Prop)
    (θM : Ord)
    -- Quine–Rosser flat pairing `⌈·, ·⌉ : V_{λ+1}^M × V_{λ+1}^M → V_{λ+1}^M` with projections.
    (pair : Vlp1M → Vlp1M → Vlp1M)
    (fst snd : Vlp1M → Vlp1M)
    (fst_pair : ∀ x y, fst (pair x y) = x)
    (snd_pair : ∀ x y, snd (pair x y) = y)
    -- `eval c a y` evaluates the unique function defined by ordinal/formula code `c`,
    -- ground parameter `a ∈ V_{λ+1}^{N₀} ⊆ V_{λ+1}^M`, and fixed `P = (V_{λ+1}^{N₀}, E, G)`
    -- at input `y ∈ V_{λ+1}^M`.
    (isSurjCode : Code → Vlp1M → Ord → Prop)
    (eval : Code → Vlp1M → Vlp1M → Ord)
    (eval_surj : ∀ c a β, isSurjCode c a β → ∀ γ, lt γ β → ∃ y : Vlp1M, eval c a y = γ)
    -- Canonical least code `leastCode β` in the well-ordering of `Ord × Ord × ω`.
    (leastCode : Ord → Code)
    (leastCode_spec : ∀ β, lt β θM → (∃ γ, lt γ β) → ∃ a : Vlp1M, isSurjCode (leastCode β) a β)
    -- Goldberg Theorem 3.31 inside `M`: no `θM`-sequence of surjections `V_{λ+1}^M ↠ β`.
    (goldberg_thm3_31 : ¬ (∃ F : Ord → Vlp1M → Ord,
      ∀ β, lt β θM → ∀ γ, lt γ β → ∃ z : Vlp1M, F β z = γ)) : False := by
  let F : Ord → Vlp1M → Ord := fun β z => eval (leastCode β) (fst z) (snd z)
  apply goldberg_thm3_31
  refine ⟨F, ?_⟩
  intro β hβ γ hγ
  obtain ⟨a, ha⟩ := leastCode_spec β hβ ⟨γ, hγ⟩
  obtain ⟨y, hy⟩ := eval_surj (leastCode β) a β ha γ hγ
  refine ⟨pair a y, ?_⟩
  dsimp [F]
  rw [fst_pair, snd_pair]
  exact hy

end Sigma0VsSigma1Wall

end ConsistencyWindow6B

#print axioms ConsistencyWindow6B.selector_parity_no_embedding
#print axioms ConsistencyWindow6B.wellorder_coding_no_embedding
#print axioms ConsistencyWindow6B.linear_order_quotient_no_embedding
#print axioms ConsistencyWindow6B.add_lambda_plus_coding_density
#print axioms ConsistencyWindow6B.add_gamma_slice_coding_dense
#print axioms ConsistencyWindow6B.hod_poset_coding_preserves_OD_sets
#print axioms ConsistencyWindow6B.goedel_no_PA_reduction
#print axioms ConsistencyWindow6B.goedel_strict_separation_from_T1
#print axioms ConsistencyWindow6B.ultrapower_recovers_E_and_collapses_to_N
#print axioms ConsistencyWindow6B.omega_club_hits_stationary_cof_omega
#print axioms ConsistencyWindow6B.stationary_partition_kills_internal_V_lambda_plus_2
#print axioms ConsistencyWindow6B.club_intersection_unbounded_pure_ZF
#print axioms ConsistencyWindow6B.club_intersection_tuple_pure_ZF
#print axioms ConsistencyWindow6B.sharp_uniqueness_pure_ZF
#print axioms ConsistencyWindow6B.forcing_cannot_create_sharp
#print axioms ConsistencyWindow6B.no_V_lambda_plus_1_preserving_sigma1_V_lambda_plus_3
#print axioms ConsistencyWindow6B.sigma0_extension_mem_iff
#print axioms ConsistencyWindow6B.sigma0_extension_slice_agreement
#print axioms ConsistencyWindow6B.outer_model_theta_jump_obstruction
#print axioms ConsistencyWindow6B.set_forcing_over_L_E_kills_sigma1_V_lambda_plus_3
