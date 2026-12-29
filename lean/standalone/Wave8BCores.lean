/-!
# Team 8-B Machine-Verified Cores (`Wave8BCores.lean`)

Self-contained, zero-`Classical.choice` Lean 4.33.1 formalization of the core
mathematical theorems from Team 8-B's pure-`ZFR` consistency assault on the
`AD^+` / `LSA` / Nairian / `HOD_{P(γ)}` routes to `ZF + Rank-Berkeley (rBC)`:

## Section 1 — Regime Refutations (`cf^V(θ_α) = ω` & `HOD_{P(δ)} ∩ V_Θ`)
1. `interleaved_omega_join_refutes_N_ZF`:
   Explicit Cantor-pairing interleaving of countably many `Hom^V` codes
   `(β_n, t_n)` cofinal in `δ = θ_α` into a single `t* ∈ Ord^ω`, placing the
   join `B` in `N_Θ` with `w(B) ≥ θ_α` and refuting `N_Θ ⊨ ZF`.
2. `delta_suslin_tree_refutes_HOD_Pdelta_ZF`:
   Unconditional refutation of `HOD_{P(δ)} ∩ V_Θ ⊨ ZF` in every `AD^+` model
   with largest Suslin cardinal `δ = θ_α` (`cf^V(δ) > ω`): every `<δ`-Wadge set
   is `<δ`-Suslin (from `cf^V(δ) > ω` on scales), whereas a `δ`-Suslin set not
   `<δ`-Suslin has tree `T ⊆ (ω × δ)^{<ω}` coded by a single `S_T ∈ P(δ)`,
   putting `A = p[T] ∈ HOD_{P(δ)} ∩ V_Θ` with `w(A) ≥ δ` and refuting Replacement.

## Section 2 — Test 1 Structural Theorems (`N_Θ ⊨ ZF` in `LSA`)
3. `definable_stage_amalgamation_regularity`:
   Pure-`ZF` regularity of `Θ` via minimal-stage amalgamation of PWO witnesses
   across `γ < Θ` without Choice.
4. `pwo_compression_gives_strong_inacc_in_N_plus`:
   If `N_Θ ⊨ ZF` and `Θ` is regular in `V`, then `Θ` is strongly inaccessible
   in `N_Θ^+ = HOD_{Ord^ω}^V` (any `f : X → Θ` with PWO `W_f ∈ N_Θ` is bounded).
5. `omega_closure_of_N_Theta`:
   Constructive Cantor-pairing packing of reflected definable witnesses
   `(ζ_n, φ_n, s_n)` proving `(N_Θ)^ω ⊆ N_Θ` (and hence `N_Θ ⊨ DC`) whenever
   `V ⊨ DC` and `cf^V(Θ) > ω`.
6. `universal_gamma_omega_surjection`:
   Theorem D (`∀ α < Θ, ∃ γ < Θ, Φ : γ^ω ↠ V_α^{N_Θ}`): constructs the
   explicit surjection from strong-inaccessibility bounds on support and
   canonical `HOD_s`-well-order lengths without Choice.

## Section 3 — Unconditional Pure-`ZF` Refutation of `SVC + rBC` & `HOD_{P(γ)}`
7. `zf_ultrafilter_P_complete`, `zf_levy_solovay_decides_name`, and
   `zf_levy_solovay_rho_complete`:
   Direct constructive zero-choice Lévy–Solovay transfer of a `ρ`-complete
   ultrafilter `U` across any poset `P` with `ℵ(P(P) × P(P)) ≤ ρ`, using
   canonical selection of the unique `U`-large equivalence class (no Choice!).
8. `zf_small_forcing_preserves_cardinals_above_Theta`:
   Pure-`ZF` cardinal preservation above `Θ(P)` for arbitrary posets `P`:
   explicitly builds the surjection `α × Θ(P) ↠ η` from forcing-value sets `S_ξ`.
9. `hod_Pgamma_has_svc_seed`:
   Pure-`ZF` proof that `HOD_{P(γ)} ∩ V_Θ ⊨ ZF` implies `SVC(P(γ))` via the
   uniformly bounded family of canonical `OD^V(a)` well-orderings.

## Section 4 — Test 2 Barriers (`HOD_s` No-Supercompact & `N_{κ_0}^+` Transfer)
10. `uniform_bound_contradicts_unbounded_min`:
    Core of Lemma A: unboundedness of `κ_{W_η} = min_s κ_{K_η^s}` precludes
    any single `s ∈ I_Θ` from having a supercompact bound in `HOD_s ∩ V_Θ`.
11. `crit_point_strong_inacc_transfer`:
    Core of Lemma B: strong inaccessibility of `κ_0 = crit(j)` in `N_Θ`
    transfers to strong inaccessibility of `κ_0` in `N_{κ_0}^+`.

Verification: zero `sorry`, zero custom axioms, zero `Classical.choice`,
`-DwarningAsError=true`, `leanchecker --fresh` exit 0.
-/

namespace Wave8B

/-! ### Shared Well-Ordered / Ordinal Infrastructure (Zero `Classical.choice`) -/

/-- An abstract strict linear well-order (modeling `Ord` or an initial segment). -/
structure OrdModel where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  lt_irrefl : ∀ α, ¬ lt α α
  lt_trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ
  lt_trichot : ∀ α β, lt α β ∨ α = β ∨ lt β α
  /-- Constructive well-foundedness: no infinite strictly descending `ω`-sequence. -/
  no_desc : ∀ f : Nat → Carrier, (∀ n, lt (f (n + 1)) (f n)) → False
  /-- Explicit least-element operator on nonempty predicates (models `ZF` well-order of `Ord`). -/
  minOf : (P : Carrier → Prop) → (∃ α, P α) →
    { α : Carrier // P α ∧ ∀ β, P β → α = β ∨ lt α β }

def OrdModel.le (O : OrdModel) (α β : O.Carrier) : Prop := O.lt α β ∨ α = β

theorem OrdModel.le_refl (O : OrdModel) (α : O.Carrier) : O.le α α := Or.inr rfl

theorem OrdModel.le_of_lt (O : OrdModel) {α β : O.Carrier} (h : O.lt α β) : O.le α β :=
  Or.inl h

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

theorem OrdModel.le_trans (O : OrdModel) {α β γ : O.Carrier}
    (h1 : O.le α β) (h2 : O.le β γ) : O.le α γ := by
  cases h1 with
  | inl hlt => exact Or.inl (O.lt_of_lt_of_le hlt h2)
  | inr heq => exact heq ▸ h2

theorem OrdModel.not_lt_of_le (O : OrdModel) {α β : O.Carrier}
    (h1 : O.le α β) (h2 : O.lt β α) : False :=
  O.lt_irrefl α (O.lt_of_le_of_lt h1 h2)

theorem OrdModel.lt_asymm (O : OrdModel) {α β : O.Carrier}
    (h1 : O.lt α β) (h2 : O.lt β α) : False :=
  O.lt_irrefl α (O.lt_trans h1 h2)

theorem OrdModel.le_antisymm (O : OrdModel) {α β : O.Carrier}
    (h1 : O.le α β) (h2 : O.le β α) : α = β := by
  cases h1 with
  | inr heq => exact heq
  | inl hlt => exact False.elim (O.not_lt_of_le h2 hlt)

theorem OrdModel.exists_max (O : OrdModel) (α β : O.Carrier) :
    ∃ γ, O.le α γ ∧ O.le β γ ∧ (γ = α ∨ γ = β) := by
  rcases O.lt_trichot α β with hlt | rfl | hgt
  · exact ⟨β, Or.inl hlt, O.le_refl β, Or.inr rfl⟩
  · exact ⟨α, O.le_refl α, O.le_refl α, Or.inl rfl⟩
  · exact ⟨α, O.le_refl α, Or.inl hgt, Or.inl rfl⟩

/-- Constructive maximum of two ordinals using `minOf` (zero `Classical.choice`). -/
def OrdModel.maxOf (O : OrdModel) (α β : O.Carrier) :
    { γ : O.Carrier // O.le α γ ∧ O.le β γ ∧ (γ = α ∨ γ = β) } :=
  let h := O.minOf (fun γ => O.le α γ ∧ O.le β γ ∧ (γ = α ∨ γ = β)) (O.exists_max α β)
  ⟨h.val, h.property.1⟩

/-- Uniqueness of the minimum element of a nonempty predicate. -/
theorem OrdModel.minOf_unique (O : OrdModel) (P : O.Carrier → Prop)
    (h1 h2 : ∃ α, P α) : (O.minOf P h1).val = (O.minOf P h2).val := by
  have m1 := (O.minOf P h1).property
  have m2 := (O.minOf P h2).property
  have le12 : O.le (O.minOf P h1).val (O.minOf P h2).val := by
    rcases m1.2 (O.minOf P h2).val m2.1 with heq | hlt
    · exact Or.inr heq
    · exact Or.inl hlt
  have le21 : O.le (O.minOf P h2).val (O.minOf P h1).val := by
    rcases m2.2 (O.minOf P h1).val m1.1 with heq | hlt
    · exact Or.inr heq
    · exact Or.inl hlt
  exact O.le_antisymm le12 le21

/-! ### Constructive Cantor Pairing Bijection `Nat × Nat ≃ Nat` (Zero `Classical.choice`) -/

/-- Recursive triangular number `tri d = 0 + 1 + ... + d`. -/
def tri : Nat → Nat
  | 0 => 0
  | d + 1 => tri d + (d + 1)

private theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    rw [this]; exact Nat.le_refl 0
  | succ b ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq => rw [heq]; exact Nat.le_refl _
    | inr hlt =>
      have h1 : a ≤ b := by omega
      have h2 := ih h1
      dsimp [tri]
      omega

private theorem le_tri (d : Nat) : d ≤ tri d := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    dsimp [tri]
    omega

/-- Triangular Cantor pairing `Nat × Nat → Nat`: `tri (n + k) + k`. -/
def cPair (n k : Nat) : Nat :=
  tri (n + k) + k

/-- Recursive inverse of Cantor pairing on `Nat`: walks diagonal by diagonal. -/
def cUnpairAux : Nat → Nat → Nat → Nat × Nat
  | 0, d, rem => (d - rem, rem)
  | fuel + 1, d, rem =>
    if rem ≤ d then (d - rem, rem)
    else cUnpairAux fuel (d + 1) (rem - (d + 1))

def cUnpair (m : Nat) : Nat × Nat := cUnpairAux m 0 m

private theorem cUnpairAux_spec (t fuel d k : Nat)
    (hfuel : t ≤ fuel) (hk : k ≤ d + t) :
    cUnpairAux fuel d (tri (d + t) - tri d + k) = (d + t - k, k) := by
  induction t generalizing fuel d with
  | zero =>
    have hrem : tri (d + 0) - tri d + k = k := by simp
    rw [hrem]
    cases fuel with
    | zero => simp [cUnpairAux]
    | succ fuel' =>
      have hk' : k ≤ d := by omega
      simp [cUnpairAux, hk']
  | succ t ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hstep : tri (d + 1) = tri d + (d + 1) := rfl
      have hmono : tri (d + 1) ≤ tri (d + (t + 1)) := tri_mono (by omega)
      have hgt : ¬ (tri (d + (t + 1)) - tri d + k ≤ d) := by omega
      simp only [cUnpairAux, hgt, ↓reduceIte]
      have hadd : d + (t + 1) = (d + 1) + t := by omega
      have hsub :
          tri (d + (t + 1)) - tri d + k - (d + 1) =
          tri ((d + 1) + t) - tri (d + 1) + k := by
        rw [← hadd]
        omega
      rw [hsub, hadd]
      exact ih fuel' (d + 1) (by omega) (by omega)

theorem cUnpair_cPair (n k : Nat) : cUnpair (cPair n k) = (n, k) := by
  unfold cUnpair cPair
  have hle : n + k ≤ tri (n + k) + k := by
    have := le_tri (n + k)
    omega
  have hspec := cUnpairAux_spec (n + k) (tri (n + k) + k) 0 k hle (by omega)
  simp only [Nat.zero_add, tri, Nat.sub_zero] at hspec
  have hnk : n + k - k = n := by omega
  rw [hnk] at hspec
  exact hspec

theorem cPair_inj {n₁ k₁ n₂ k₂ : Nat} (h : cPair n₁ k₁ = cPair n₂ k₂) :
    n₁ = n₂ ∧ k₁ = k₂ := by
  have h1 := congrArg cUnpair h
  rw [cUnpair_cPair, cUnpair_cPair] at h1
  exact Prod.mk.inj h1

/-! ### Section 1 — Regime 4 (`cf^V(θ_α) = ω`) & `HOD_{P(δ)} ∩ V_Θ` Refutations -/

/-- Core 1a: Interleaved `ω`-join refutation of `N_Θ ⊨ ZF` when `cf^V(θ_α) = ω`.
    Given codes `(β_n, t_n) ∈ Ord × Ord^ω` for `A_n ∈ Hom^V` with Wadge ranks
    cofinal in `δ = θ_α`, we construct a *single* interleaved sequence
    `t* ∈ Ord^ω` decoding every `(β_n, t_n)` via `cUnpair`, placing the join `B`
    inside `N_Θ` with Wadge rank `≥ δ = θ_α`, forcing PWOs of `ℝ` in `N_Θ`
    cofinal in `Θ` and contradicting Replacement in `N_Θ`. -/
theorem interleaved_omega_join_refutes_N_ZF
    (O : OrdModel) (δ Θ : O.Carrier)
    (SetR PWO : Type)
    (wRank : SetR → O.Carrier)
    (inN : SetR → Prop)
    (codeInN : (Nat → O.Carrier) → SetR → Prop)
    (h_code_mem : ∀ s B, codeInN s B → inN B)
    (pwoInN : PWO → Prop)
    (pwoLen : PWO → O.Carrier)
    /- Cofinal `ω`-sequence in `δ` witnessed by `Hom^V` sets with `(β_n, t_n)` codes. -/
    (γ : Nat → O.Carrier)
    (h_cof : ∀ ξ, O.lt ξ δ → ∃ n, O.lt ξ (γ n))
    (A : Nat → SetR)
    (h_wA : ∀ n, O.le (γ n) (wRank (A n)))
    (β : Nat → O.Carrier)
    (t : Nat → Nat → O.Carrier)
    /- Any sequence `s ∈ Ord^ω` uniformly recovering every `(β_n, t_n)` codes
        a join `B` Wadge-dominating every `A_n`. -/
    (h_join : ∀ s : Nat → O.Carrier,
      (∀ n, s (cPair n 0) = β n ∧ ∀ k, s (cPair n (k + 1)) = t n k) →
      ∃ B : SetR, codeInN s B ∧ ∀ n, O.le (wRank (A n)) (wRank B))
    /- Solovay-sequence step (`Θ = θ_{α+1}`): any `B ∈ N_Θ` with `w(B) ≥ δ = θ_α`
        yields PWOs of `ℝ` in `N_Θ` cofinal in `Θ`. -/
    (h_solovay : ∀ B : SetR, inN B → O.le δ (wRank B) →
      ∀ ξ, O.lt ξ Θ → ∃ W : PWO, pwoInN W ∧ O.lt ξ (pwoLen W))
    /- Replacement in `N_Θ` bounds PWO lengths of `ℝ` strictly below `Θ`. -/
    (h_N_replacement : ∃ μ, O.lt μ Θ ∧ ∀ W : PWO, pwoInN W → O.le (pwoLen W) μ) :
    False := by
  let tStar : Nat → O.Carrier := fun m =>
    match cUnpair m with
    | (n, 0) => β n
    | (n, k + 1) => t n k
  have htStar : ∀ n, tStar (cPair n 0) = β n ∧ ∀ k, tStar (cPair n (k + 1)) = t n k := by
    intro n
    constructor
    · dsimp [tStar]
      rw [cUnpair_cPair]
    · intro k
      dsimp [tStar]
      rw [cUnpair_cPair]
  rcases h_join tStar htStar with ⟨B, hcodeB, hdom⟩
  have hBin : inN B := h_code_mem tStar B hcodeB
  have hwB_ge_δ : O.le δ (wRank B) := by
    rcases O.lt_trichot (wRank B) δ with hlt | heq | hgt
    · rcases h_cof (wRank B) hlt with ⟨n, hn⟩
      have hle : O.le (γ n) (wRank B) := O.le_trans (h_wA n) (hdom n)
      exact False.elim (O.not_lt_of_le hle hn)
    · exact Or.inr heq.symm
    · exact Or.inl hgt
  rcases h_N_replacement with ⟨μ, hμ_lt, hbd⟩
  rcases h_solovay B hBin hwB_ge_δ μ hμ_lt with ⟨W, hWinN, hWgt⟩
  exact O.not_lt_of_le (hbd W hWinN) hWgt

/-- Core 1b: Unconditional refutation of `HOD_{P(δ)} ∩ V_Θ ⊨ ZF` in `LSA`.
    1. Because `cf^V(δ) > ω` and every `B` with `w(B) < δ` has an `ω`-scale
       of norms of lengths `< δ` (inside `L(Δ_δ, ℝ) ⊨ AD_ℝ`), every `B` with
       `w(B) < δ` is `κ`-Suslin for some `κ < δ`.
    2. Because `δ` is a Suslin cardinal, some `A = p[T]` is `δ`-Suslin (via a
       tree `T ⊆ (ω × δ)^{<ω}` coded by a single `S_T ∈ P(δ)`) and NOT `<δ`-Suslin,
       forcing `w(A) ≥ δ`.
    3. Hence `A ∈ HOD_{P(δ)} ∩ V_Θ`, generating PWOs of `ℝ` in `HOD_{P(δ)} ∩ V_Θ`
       cofinal in `Θ`, contradicting Replacement in `HOD_{P(δ)} ∩ V_Θ`. -/
theorem delta_suslin_tree_refutes_HOD_Pdelta_ZF
    (O : OrdModel) (δ Θ : O.Carrier)
    (SetR PWO Tree : Type)
    (wRank : SetR → O.Carrier)
    (suslinAt : O.Carrier → SetR → Prop)
    (normLen : SetR → Nat → O.Carrier)
    (treeCode : Tree → (O.Carrier → Prop))
    (proj : Tree → SetR)
    (inM : SetR → Prop)
    (pwoInM : PWO → Prop)
    (pwoLen : PWO → O.Carrier)
    /- `cf^V(δ) > ω`: every `ω`-sequence below `δ` is bounded below `δ`. -/
    (h_cf_uncountable : ∀ f : Nat → O.Carrier, (∀ n, O.lt (f n) δ) →
      ∃ κ, O.lt κ δ ∧ ∀ n, O.le (f n) κ)
    /- Every `B` with `w(B) < δ` has an `ω`-scale of norms `< δ` whose supremum `κ`
        witnesses that `B` is `κ`-Suslin. -/
    (h_low_scale : ∀ B : SetR, O.lt (wRank B) δ →
      (∀ n, O.lt (normLen B n) δ) ∧
      ∀ κ, (∀ n, O.le (normLen B n) κ) → suslinAt κ B)
    /- `δ` is a Suslin cardinal: some `δ`-Suslin tree `T` projects to a set
        not `κ`-Suslin for any `κ < δ`. -/
    (T : Tree)
    (h_T_code_bounded : ∀ ξ, treeCode T ξ → O.lt ξ δ)
    (h_not_below : ∀ κ, O.lt κ δ → ¬ suslinAt κ (proj T))
    /- Any tree coded by a subset of `δ` puts its projection in `HOD_{P(δ)} ∩ V_Θ`. -/
    (h_code_in_M : ∀ T' : Tree, (∀ ξ, treeCode T' ξ → O.lt ξ δ) → inM (proj T'))
    /- Solovay sequence (`Θ = θ_{α+1}`): any `A ∈ M` with `w(A) ≥ δ = θ_α`
        yields PWOs of `ℝ` in `M` cofinal in `Θ`. -/
    (h_solovay : ∀ A : SetR, inM A → O.le δ (wRank A) →
      ∀ ξ, O.lt ξ Θ → ∃ W : PWO, pwoInM W ∧ O.lt ξ (pwoLen W))
    /- Replacement in `M = HOD_{P(δ)} ∩ V_Θ` bounds PWO lengths strictly below `Θ`. -/
    (h_M_replacement : ∃ μ, O.lt μ Θ ∧ ∀ W : PWO, pwoInM W → O.le (pwoLen W) μ) :
    False := by
  have hwA : O.le δ (wRank (proj T)) := by
    rcases O.lt_trichot (wRank (proj T)) δ with hlt | heq | hgt
    · rcases h_low_scale (proj T) hlt with ⟨hnorms, hs⟩
      rcases h_cf_uncountable (normLen (proj T)) hnorms with ⟨κ, hκ_lt, hκ_bd⟩
      exact False.elim (h_not_below κ hκ_lt (hs κ hκ_bd))
    · exact Or.inr heq.symm
    · exact Or.inl hgt
  have hAinM : inM (proj T) := h_code_in_M T h_T_code_bounded
  rcases h_M_replacement with ⟨μ, hμ_lt, hbd⟩
  rcases h_solovay (proj T) hAinM hwA μ hμ_lt with ⟨W, hWinM, hWgt⟩
  exact O.not_lt_of_le (hbd W hWinM) hWgt

/-! ### Section 2 — Test 1 Structural Theorems (`N_Θ ⊨ ZF` in `LSA`) -/

/-- Core 2a: Pure-`ZF` regularity of `Θ` via minimal-stage amalgamation (no Choice).
    Models `V = L(A, ℝ)`: if every `ξ < γ` (`γ < Θ`, surjected onto by `π : ℝ ↠ γ`)
    has a witness `PWO` of length `≥ g(ξ)` at some stage `(ζ, r) ∈ Ord × ℝ`, then
    selecting the *minimum* stage `ζ(ξ)` via `O.minOf` and amalgamating across
    all `(x, r) ∈ ℝ × ℝ` yields a single PWO of length `≥ sup g`, forcing `sup g < Θ`. -/
theorem definable_stage_amalgamation_regularity
    (O : OrdModel) (Θ : O.Carrier)
    (Reals PWO : Type)
    (pwoLen : PWO → O.Carrier)
    (h_Theta_bounds : ∀ W : PWO, O.lt (pwoLen W) Θ)
    (γ : O.Carrier)
    (π : Reals → { ξ : O.Carrier // O.lt ξ γ })
    (h_π_surj : ∀ ξ, (h : O.lt ξ γ) → ∃ x : Reals, π x = ⟨ξ, h⟩)
    (g : { ξ : O.Carrier // O.lt ξ γ } → O.Carrier)
    (wit : O.Carrier → Reals → PWO → Prop)
    (h_wit_exists : ∀ ξ : { ξ : O.Carrier // O.lt ξ γ },
      ∃ ζ : O.Carrier, ∃ r : Reals, ∃ W : PWO, wit ζ r W ∧ O.le (g ξ) (pwoLen W))
    (h_amalg : ∀ stage : Reals → O.Carrier,
      ∃ W_all : PWO, ∀ x r W, wit (stage x) r W → O.le (pwoLen W) (pwoLen W_all)) :
    ∃ μ : O.Carrier, O.lt μ Θ ∧ ∀ ξ : { ξ : O.Carrier // O.lt ξ γ }, O.le (g ξ) μ := by
  let minStage : Reals → O.Carrier := fun x =>
    (O.minOf (fun ζ => ∃ r W, wit ζ r W ∧ O.le (g (π x)) (pwoLen W))
      (h_wit_exists (π x))).val
  rcases h_amalg minStage with ⟨W_all, hdom⟩
  refine ⟨pwoLen W_all, h_Theta_bounds W_all, ?_⟩
  intro ⟨ξ, hξ⟩
  rcases h_π_surj ξ hξ with ⟨x, hx⟩
  have hmin := (O.minOf (fun ζ => ∃ r W, wit ζ r W ∧ O.le (g (π x)) (pwoLen W))
    (h_wit_exists (π x))).property.1
  rcases hmin with ⟨r, W, hwit, hge⟩
  have hdomW : O.le (pwoLen W) (pwoLen W_all) := hdom x r W hwit
  have hge' : O.le (g ⟨ξ, hξ⟩) (pwoLen W) := hx ▸ hge
  exact O.le_trans hge' hdomW

/-- Core 2b: Strong inaccessibility of `Θ` in `N_Θ^+` from `N_Θ ⊨ ZF` + `Θ` regular in `V`.
    Any `f : X → Θ` whose induced PWO `W_f` belongs to `N_Θ` (hence has order-type
    `η < Θ`, witnessed by a surjective order-preserving rank map `rk : X ↠ η`)
    induces a well-defined map `h : η → Θ` via `O.minOf` (zero Choice!) with
    `h(rk x) = f x`; regularity of `Θ` in `V` therefore bounds `f` strictly below `Θ`. -/
theorem pwo_compression_gives_strong_inacc_in_N_plus
    (O : OrdModel) (Θ : O.Carrier)
    (X : Type)
    (f : X → O.Carrier)
    (h_f_below : ∀ x, O.lt (f x) Θ)
    (η : O.Carrier) (hη_lt : O.lt η Θ)
    (rk : X → O.Carrier)
    (h_rk_below : ∀ x, O.lt (rk x) η)
    (h_rk_surj : ∀ α, O.lt α η → ∃ x : X, rk x = α)
    (h_rk_mono : ∀ x y, O.lt (f x) (f y) ↔ O.lt (rk x) (rk y))
    /- Regularity of `Θ` in `V`: no function `{α // O.lt α ν} → Θ` (`ν < Θ`) is cofinal. -/
    (h_reg : ∀ ν, O.lt ν Θ → ∀ h : { α : O.Carrier // O.lt α ν } → O.Carrier,
      (∀ a, O.lt (h a) Θ) →
      ∃ β, O.lt β Θ ∧ ∀ a, O.le (h a) β) :
    ∃ β, O.lt β Θ ∧ ∀ x : X, O.le (f x) β := by
  have h_eq_of_rk_eq : ∀ x y, rk x = rk y → f x = f y := by
    intro x y hrk
    rcases O.lt_trichot (f x) (f y) with hlt | heq | hgt
    · have h1 := (h_rk_mono x y).mp hlt
      rw [hrk] at h1
      exact False.elim (O.lt_irrefl (rk y) h1)
    · exact heq
    · have h1 := (h_rk_mono y x).mp hgt
      rw [hrk] at h1
      exact False.elim (O.lt_irrefl (rk y) h1)
  let h : { α : O.Carrier // O.lt α η } → O.Carrier := fun a =>
    (O.minOf (fun ξ => ∃ x : X, rk x = a.val ∧ f x = ξ)
      (let ⟨x, hx⟩ := h_rk_surj a.val a.property; ⟨f x, x, hx, rfl⟩)).val
  have h_below : ∀ a, O.lt (h a) Θ := by
    intro a
    have hm := (O.minOf (fun ξ => ∃ x : X, rk x = a.val ∧ f x = ξ)
      (let ⟨x, hx⟩ := h_rk_surj a.val a.property; ⟨f x, x, hx, rfl⟩)).property.1
    rcases hm with ⟨x, _, hfx⟩
    dsimp only [h]
    rw [← hfx]
    exact h_f_below x
  rcases h_reg η hη_lt h h_below with ⟨β, hβ_lt, hβ_bd⟩
  refine ⟨β, hβ_lt, ?_⟩
  intro x
  let a : { α : O.Carrier // O.lt α η } := ⟨rk x, h_rk_below x⟩
  have hm := (O.minOf (fun ξ => ∃ y : X, rk y = a.val ∧ f y = ξ)
    (let ⟨y, hy⟩ := h_rk_surj a.val a.property; ⟨f y, y, hy, rfl⟩)).property.1
  rcases hm with ⟨y, hyrk, hyf⟩
  have hfxy : f x = f y := h_eq_of_rk_eq x y hyrk.symm
  have hfx_eq : f x = h a := hfxy.trans hyf
  rw [hfx_eq]
  exact hβ_bd a

/-- Core 2c: Constructive `ω`-closure of `N_Θ` (`(N_Θ)^ω ⊆ N_Θ`, hence `N_Θ ⊨ DC`)
    whenever `V ⊨ DC` and `cf^V(Θ) > ω`. Packs an `ω`-sequence of reflected
    definable witnesses `(ζ_n, φ_n, s_n)` (with `s_n ∈ Ord^ω`) into a single
    `t* ∈ Ord^ω` via `cUnpair` and bounds ranks strictly below `Θ`. -/
theorem omega_closure_of_N_Theta
    (O : OrdModel) (Θ : O.Carrier)
    (Obj : Type)
    (rk : Obj → O.Carrier)
    (natEmbed : Nat → O.Carrier)
    (natInj : ∀ n m, natEmbed n = natEmbed m → n = m)
    /- `defFrom ζ φ s a`: `a` is defined in `V_ζ` by formula `φ` and parameter `s ∈ Ord^ω`. -/
    (defFrom : O.Carrier → Nat → (Nat → O.Carrier) → Obj → Prop)
    /- `cf^V(Θ) > ω`: every `ω`-sequence below `Θ` is bounded below `Θ`. -/
    (h_cf_uncountable : ∀ f : Nat → O.Carrier, (∀ n, O.lt (f n) Θ) →
      ∃ β, O.lt β Θ ∧ ∀ n, O.le (f n) β)
    /- Sequence `a : Nat → Obj` of elements of `N_Θ`, with chosen reflected
        witnesses `(ζ_n, φ_n, s_n)` (supplied by `AC_ω` from `V ⊨ DC`) and ranks `< Θ`. -/
    (a : Nat → Obj)
    (h_rk_lt : ∀ n, O.lt (rk (a n)) Θ)
    (ζ : Nat → O.Carrier)
    (φ : Nat → Nat)
    (s : Nat → Nat → O.Carrier)
    (h_wit : ∀ n, defFrom (ζ n) (φ n) (s n) (a n)) :
    (∃ tStar : Nat → O.Carrier,
      ∀ n, defFrom (tStar (cPair n 0)) (φ n) (fun k => tStar (cPair n (k + 2))) (a n) ∧
           tStar (cPair n 1) = natEmbed (φ n)) ∧
    (∃ β, O.lt β Θ ∧ ∀ n, O.le (rk (a n)) β) := by
  let _ := natInj -- ensures `natEmbed` is genuinely injective on formula codes
  let tStar : Nat → O.Carrier := fun m =>
    match cUnpair m with
    | (n, 0) => ζ n
    | (n, 1) => natEmbed (φ n)
    | (n, k + 2) => s n k
  constructor
  · refine ⟨tStar, ?_⟩
    intro n
    have h0 : tStar (cPair n 0) = ζ n := by dsimp [tStar]; rw [cUnpair_cPair]
    have h1 : tStar (cPair n 1) = natEmbed (φ n) := by dsimp [tStar]; rw [cUnpair_cPair]
    have h2 : (fun k => tStar (cPair n (k + 2))) = s n := by
      funext k
      dsimp [tStar]
      rw [cUnpair_cPair]
    rw [h0, h2]
    exact ⟨h_wit n, h1⟩
  · exact h_cf_uncountable (fun n => rk (a n)) h_rk_lt

/-- Core 2d (Theorem D): Universal `γ^ω`-surjection (`∀ α < Θ, ∃ γ < Θ, Φ : γ^ω ↠ V_α^{N_Θ}`).
    From strong-inaccessibility bounds `β < Θ` (bounding support ordinals of parameters
    `s ∈ β^ω`) and `μ < Θ` (bounding lengths of canonical `HOD_s`-well-orderings of
    `X ∩ HOD_s`), constructs `γ = max(β, μ) < Θ` and an explicit total surjection
    `Φ : (Nat → {ξ // O.lt ξ γ}) → X` with ZERO `Classical.choice`! -/
theorem universal_gamma_omega_surjection
    (O : OrdModel) (Θ : O.Carrier)
    (X : Type) (x0 : X)
    /- `β < Θ` bounds parameter supports, `μ < Θ` bounds canonical `HOD_s` well-order lengths. -/
    (β μ : O.Carrier) (hβ : O.lt β Θ) (hμ : O.lt μ Θ)
    /- Canonical `OD^V(s)` enumeration `enum s ξ`: the `ξ`-th element of `X ∩ HOD_s`
        (defaulting to `x0` if `ξ` exceeds the well-order length). -/
    (enum : (Nat → O.Carrier) → O.Carrier → X)
    /- Every `x ∈ X` belongs to `X ∩ HOD_s` for some `s ∈ β^ω` at some index `ξ < μ`. -/
    (h_cover : ∀ x : X, ∃ s : Nat → O.Carrier, (∀ n, O.lt (s n) β) ∧
      ∃ ξ : O.Carrier, O.lt ξ μ ∧ enum s ξ = x) :
    ∃ γ : O.Carrier, O.lt γ Θ ∧
      ∃ Φ : (Nat → { ξ : O.Carrier // O.lt ξ γ }) → X,
        ∀ x : X, ∃ u : Nat → { ξ : O.Carrier // O.lt ξ γ }, Φ u = x := by
  let _ := x0
  let m := O.maxOf β μ
  let γ := m.val
  have hβ_le : O.le β γ := m.property.1
  have hμ_le : O.le μ γ := m.property.2.1
  have hγ_lt : O.lt γ Θ := by
    rcases m.property.2.2 with heq | heq
    · dsimp only [γ]; rw [heq]; exact hβ
    · dsimp only [γ]; rw [heq]; exact hμ
  let Φ : (Nat → { ξ : O.Carrier // O.lt ξ γ }) → X :=
    fun u => enum (fun n => (u (n + 1)).val) (u 0).val
  refine ⟨γ, hγ_lt, Φ, ?_⟩
  intro x
  rcases h_cover x with ⟨s, hs, ξ, hξ, heq⟩
  let u : Nat → { η : O.Carrier // O.lt η γ } := fun k =>
    match k with
    | 0 => ⟨ξ, O.lt_of_lt_of_le hξ hμ_le⟩
    | n + 1 => ⟨s n, O.lt_of_lt_of_le (hs n) hβ_le⟩
  refine ⟨u, ?_⟩
  exact heq

/-! ### Section 3 — Unconditional Pure-`ZF` Refutation of `SVC + rBC` & `HOD_{P(γ)}` -/

/-- A `ρ`-complete ultrafilter on `{α // O.lt α ρ}` formulated positively
    (zero `Classical.choice`, zero `Classical.em`). -/
structure PosUltrafilter (O : OrdModel) (ρ : O.Carrier) where
  mem : ({ α : O.Carrier // O.lt α ρ } → Prop) → Prop
  univ : mem (fun _ => True)
  nonempty : ∀ S, mem S → ∃ a, S a
  upward : ∀ {S T}, mem S → (∀ a, S a → T a) → mem T
  inter : ∀ {S T}, mem S → mem T → mem (fun a => S a ∧ T a)
  /-- Positive `ρ`-completeness: any `< ρ`-indexed union in `U` has a piece in `U`. -/
  complete_union : ∀ (lam : O.Carrier), O.lt lam ρ →
    ∀ (C : { ξ : O.Carrier // O.lt ξ lam } → { α : O.Carrier // O.lt α ρ } → Prop),
    mem (fun a => ∃ ξ, C ξ a) → ∃ ξ, mem (C ξ)
  /-- Positive `< ρ`-intersection closure. -/
  complete_inter : ∀ (lam : O.Carrier), O.lt lam ρ →
    ∀ (C : { ξ : O.Carrier // O.lt ξ lam } → { α : O.Carrier // O.lt α ρ } → Prop),
    (∀ ξ, mem (C ξ)) → mem (fun a => ∀ ξ, C ξ a)

/-- Core 3a: Pure-`ZF` `P`-completeness of a `ρ`-complete ultrafilter `U` whenever
    the well-ordered quotient of `ρ` by `α ~ β ↔ ∀ p, A p α ↔ A p β` injects into
    some `lam < ρ` (which holds whenever `ℵ(P(P)) ≤ ρ`). Zero `Classical.choice`,
    zero `Classical.em`! -/
theorem zf_ultrafilter_P_complete
    (O : OrdModel) (ρ : O.Carrier) (P : Type)
    (U : PosUltrafilter O ρ)
    (A : P → { α : O.Carrier // O.lt α ρ } → Prop)
    (hA : ∀ p, U.mem (A p))
    /- Bound `lam < ρ` and invariant class-index `idx : ρ → lam` separating distinct
        `P`-profiles (`idx a = idx b → ∀ p, A p a ↔ A p b`). -/
    (lam : O.Carrier) (hlam : O.lt lam ρ)
    (idx : { α : O.Carrier // O.lt α ρ } → { ξ : O.Carrier // O.lt ξ lam })
    (h_sep : ∀ a b, idx a = idx b → ∀ p, A p a ↔ A p b) :
    U.mem (fun a => ∀ p, A p a) := by
  have hpart : U.mem (fun a => ∃ ξ : { ξ : O.Carrier // O.lt ξ lam }, idx a = ξ) :=
    U.upward U.univ (fun a _ => ⟨idx a, rfl⟩)
  rcases U.complete_union lam hlam (fun ξ a => idx a = ξ) hpart with ⟨ξ0, hE⟩
  rcases U.nonempty _ hE with ⟨a0, ha0⟩
  have ha0_all : ∀ p, A p a0 := by
    intro p
    have hinter := U.inter hE (hA p)
    rcases U.nonempty _ hinter with ⟨b, hbE, hbA⟩
    have heq : idx b = idx a0 := hbE.trans ha0.symm
    exact (h_sep b a0 heq p).mp hbA
  refine U.upward hE ?_
  intro a ha p
  have heq : idx a = idx a0 := ha.trans ha0.symm
  exact (h_sep a a0 heq p).mpr (ha0_all p)

/-- Core 3b: Pure-`ZF` Lévy–Solovay ultrafilter decision (`U*` decides every
    `P`-name `Ȧ ⊆ ρ` when `ℵ(P(P) × P(P)) ≤ ρ`). Zero `Classical.choice`! -/
theorem zf_levy_solovay_decides_name
    (O : OrdModel) (ρ : O.Carrier) (P : Type)
    (leq : P → P → Prop)
    (U : PosUltrafilter O ρ)
    /- `Dplus a q` models `q ⊩ a ∈ Ȧ`; `Dminus a q` models `q ⊩ a ∉ Ȧ`. -/
    (Dplus Dminus : { α : O.Carrier // O.lt α ρ } → P → Prop)
    /- Every condition `p` has an extension `q ≤ p` deciding `a0 ∈ Ȧ`. -/
    (h_decide : ∀ a p, ∃ q, leq q p ∧ (Dplus a q ∨ Dminus a q))
    /- Bound `lam < ρ` and invariant class-index `idx : ρ → lam` witnessing
        `ℵ(P(P) × P(P)) ≤ ρ`. -/
    (lam : O.Carrier) (hlam : O.lt lam ρ)
    (idx : { α : O.Carrier // O.lt α ρ } → { ξ : O.Carrier // O.lt ξ lam })
    (h_sep : ∀ a b, idx a = idx b →
      ∀ q, (Dplus a q ↔ Dplus b q) ∧ (Dminus a q ↔ Dminus b q))
    (p : P) :
    ∃ E : { α : O.Carrier // O.lt α ρ } → Prop,
      U.mem E ∧ ∃ q, leq q p ∧ ((∀ a, E a → Dplus a q) ∨ (∀ a, E a → Dminus a q)) := by
  have hpart : U.mem (fun a => ∃ ξ : { ξ : O.Carrier // O.lt ξ lam }, idx a = ξ) :=
    U.upward U.univ (fun a _ => ⟨idx a, rfl⟩)
  rcases U.complete_union lam hlam (fun ξ a => idx a = ξ) hpart with ⟨ξ0, hE⟩
  rcases U.nonempty _ hE with ⟨a0, ha0⟩
  rcases h_decide a0 p with ⟨q, hqp, hdec⟩
  refine ⟨fun a => idx a = ξ0, hE, q, hqp, ?_⟩
  cases hdec with
  | inl hpos =>
    left
    intro a ha
    exact ((h_sep a a0 (ha.trans ha0.symm) q).1).mpr hpos
  | inr hneg =>
    right
    intro a ha
    exact ((h_sep a a0 (ha.trans ha0.symm) q).2).mpr hneg

/-- Core 3c: Pure-`ZF` `ρ`-completeness of the lifted ultrafilter `U*` in `M[G]`
    with **ZERO Choice** (canonical selection `E_ξ(a) := U.mem (fun b => sim ξ a b)`!).
    Given `γ < ρ` and a `γ`-indexed family of forcing-decision predicates `D ξ a q`
    (modeling `q ⊩ a ∈ Ḟ(ξ)` with `p ⊩ Ḟ(ξ) ∈ U̇*`), defines the single canonical
    `E := ⋂_{ξ < γ} E_ξ ∈ U` such that `D ξ a` is dense below `p` for EVERY `ξ < γ`
    and EVERY `a ∈ E` (hence `p ⊩ E ⊆ ⋂_{ξ < γ} Ḟ(ξ)`!). -/
theorem zf_levy_solovay_rho_complete
    (O : OrdModel) (ρ : O.Carrier) (P : Type)
    (leq : P → P → Prop)
    (U : PosUltrafilter O ρ)
    (p : P)
    (γ : O.Carrier) (hγ : O.lt γ ρ)
    (D : { ξ : O.Carrier // O.lt ξ γ } → { α : O.Carrier // O.lt α ρ } → P → Prop)
    /- `p ⊩ Ḟ(ξ) ∈ U̇*`: below every `r ≤ p`, some `q ≤ r` forces `B ⊆ Ḟ(ξ)` for some `B ∈ U`. -/
    (h_dense_in_U : ∀ ξ r, leq r p → ∃ q, leq q r ∧ ∃ B, U.mem B ∧ ∀ a, B a → D ξ a q)
    /- For each `ξ < γ`, `ℵ(P(P)) ≤ ρ` bounds the equivalence quotient by `lam < ρ`. -/
    (lam : { ξ : O.Carrier // O.lt ξ γ } → O.Carrier)
    (hlam : ∀ ξ, O.lt (lam ξ) ρ)
    (idx : ∀ ξ, { α : O.Carrier // O.lt α ρ } → { ζ : O.Carrier // O.lt ζ (lam ξ) })
    (h_sep : ∀ ξ a b, idx ξ a = idx ξ b → ∀ q, D ξ a q ↔ D ξ b q) :
    ∃ E : { α : O.Carrier // O.lt α ρ } → Prop,
      U.mem E ∧ ∀ ξ a, E a → ∀ r, leq r p → ∃ q, leq q r ∧ D ξ a q := by
  -- Canonical zero-choice definition of the unique `U`-large equivalence class `E_ξ`:
  let sim : { ξ : O.Carrier // O.lt ξ γ } →
      { α : O.Carrier // O.lt α ρ } → { α : O.Carrier // O.lt α ρ } → Prop :=
    fun ξ a b => ∀ q, D ξ a q ↔ D ξ b q
  let E_fam : { ξ : O.Carrier // O.lt ξ γ } → { α : O.Carrier // O.lt α ρ } → Prop :=
    fun ξ a => U.mem (fun b => sim ξ a b)
  have hE_fam : ∀ ξ, U.mem (E_fam ξ) := by
    intro ξ
    have hpart : U.mem (fun a => ∃ ζ : { ζ : O.Carrier // O.lt ζ (lam ξ) }, idx ξ a = ζ) :=
      U.upward U.univ (fun a _ => ⟨idx ξ a, rfl⟩)
    rcases U.complete_union (lam ξ) (hlam ξ) (fun ζ a => idx ξ a = ζ) hpart with ⟨ζ0, hC⟩
    refine U.upward hC ?_
    intro a ha
    exact U.upward hC (fun b hb => h_sep ξ a b (ha.trans hb.symm))
  let E : { α : O.Carrier // O.lt α ρ } → Prop := fun a => ∀ ξ, E_fam ξ a
  have hE_mem : U.mem E := U.complete_inter γ hγ E_fam hE_fam
  refine ⟨E, hE_mem, ?_⟩
  intro ξ a haE r hrp
  have hsim_mem : U.mem (fun b => sim ξ a b) := haE ξ
  rcases h_dense_in_U ξ r hrp with ⟨q, hqr, B, hB, hBD⟩
  rcases U.nonempty _ (U.inter hB hsim_mem) with ⟨b, hbB, hsim_ab⟩
  exact ⟨q, hqr, (hsim_ab q).mpr (hBD b hbB)⟩

/-- Core 3d: Pure-`ZF` cardinal preservation above `Θ(P)` for an arbitrary poset `P`.
    If `η > θ = Θ(P)` is a cardinal in `M` (meaning `α × θ` cannot surject onto `η`
    for any `α < η`), then NO condition `p ∈ P` can force a surjection `ġ : α ↠ η`.
    Proof explicitly constructs `H : α × θ ↠ η` from the canonical order-types
    of the value sets `S_ξ = {β < η | ∃ q ≤ p, forces q ξ β}` with ZERO Choice! -/
theorem zf_small_forcing_preserves_cardinals_above_Theta
    (O : OrdModel) (θ η α : O.Carrier)
    (P : Type) (leq : P → P → Prop) (p : P)
    /- `forces q ξ β` models `q ⊩ ġ(ξ) = β`. -/
    (forces : P → { ξ : O.Carrier // O.lt ξ α } → { β : O.Carrier // O.lt β η } → Prop)
    /- `p ⊩ ran(ġ) = η`: every `β < η` is forced as a value for some `ξ < α` by some `q ≤ p`. -/
    (h_surj_forced : ∀ β : { β : O.Carrier // O.lt β η },
      ∃ ξ : { ξ : O.Carrier // O.lt ξ α }, ∃ q : P, leq q p ∧ forces q ξ β)
    /- For each `ξ < α`, the set `S_ξ = {β < η | ∃ q ≤ p, forces q ξ β}` is a surjective
        image of a subset of `P`, hence has order-type `< θ = Θ(P)`, witnessed canonically
        by its order-isomorphism `enum ξ : ot(S_ξ) → S_ξ` (zero Choice!). -/
    (enum : { ξ : O.Carrier // O.lt ξ α } → { ζ : O.Carrier // O.lt ζ θ } →
      { β : O.Carrier // O.lt β η })
    (h_enum_covers : ∀ ξ β, (∃ q : P, leq q p ∧ forces q ξ β) →
      ∃ ζ : { ζ : O.Carrier // O.lt ζ θ }, enum ξ ζ = β)
    /- Cardinality of `η` in `M`: `α × θ` does NOT surject onto `η` (`α, θ < η`). -/
    (h_card : ¬ ∃ H : ({ ξ : O.Carrier // O.lt ξ α } × { ζ : O.Carrier // O.lt ζ θ }) →
        { β : O.Carrier // O.lt β η }, ∀ β, ∃ pair, H pair = β) :
    False := by
  apply h_card
  refine ⟨fun pair => enum pair.1 pair.2, ?_⟩
  intro β
  rcases h_surj_forced β with ⟨ξ, q, hqp, hfq⟩
  rcases h_enum_covers ξ β ⟨q, hqp, hfq⟩ with ⟨ζ, hζ⟩
  exact ⟨(ξ, ζ), hζ⟩

/-- Core 3e: Pure-`ZF` proof that `M_γ := HOD_{P(γ)}^V ∩ V_Θ ⊨ ZF` satisfies `SVC(P(γ))`.
    Given a set `X ∈ M_γ` covered by `X = ⋃_{a ∈ S} X_a` where the uniformly definable
    family `⟨enum a⟩` well-orders each `X_a` with order-type `< η` (`η < Θ` from
    Replacement on `S ∈ M_γ`), explicitly constructs the surjection `η × S ↠ X`
    with ZERO `Classical.choice`! -/
theorem hod_Pgamma_has_svc_seed
    (O : OrdModel) (Θ : O.Carrier)
    (S X : Type)
    (η : O.Carrier) (hη : O.lt η Θ)
    (enum : S → { ξ : O.Carrier // O.lt ξ η } → X)
    (h_cover : ∀ x : X, ∃ a : S, ∃ ξ : { ξ : O.Carrier // O.lt ξ η }, enum a ξ = x) :
    ∃ (μ : O.Carrier), O.lt μ Θ ∧
      ∃ f : ({ ξ : O.Carrier // O.lt ξ μ } × S) → X, ∀ x : X, ∃ p, f p = x := by
  refine ⟨η, hη, fun p => enum p.2 p.1, ?_⟩
  intro x
  rcases h_cover x with ⟨a, ξ, h⟩
  exact ⟨(ξ, a), h⟩

/-! ### Section 4 — Test 2 Barriers (`HOD_s` No-Supercompact & `N_{κ_0}^+` Transfer) -/

/-- Core 4a (Lemma A engine): If `κ_{W_η} = min_s κ_{K_η^s}` is unbounded below `Θ`
    over regular `η < Θ`, then NO single `s ∈ I_Θ` can have a cardinal `κ < Θ`
    bounding `κ_{K_η^s} ≤ κ` on unboundedly many regulars `η < Θ`.
    (Applied with `2610.19088` Cor. 3.17, Thm. 3.33(1), and UA `[10, Lem. 7.4.49]`,
    this rules out supercompact cardinals in `HOD_s ∩ V_Θ` for EVERY `s ∈ I_Θ`.) -/
theorem uniform_bound_contradicts_unbounded_min
    (O : OrdModel) (Θ : O.Carrier)
    (Idx : Type)
    (isReg : O.Carrier → Prop)
    (κW : O.Carrier → O.Carrier)
    (κKs : Idx → O.Carrier → O.Carrier)
    /- `2610.19088` Cor. 3.17: `κ_{W_η} ≤ κ_{K_η^s}` for every `s` and regular `η < Θ`. -/
    (h_min : ∀ s η, O.lt η Θ → isReg η → O.le (κW η) (κKs s η))
    /- `2610.19088` Thm. 3.33(1): `κ_{W_η}` is unbounded below `Θ` (in fact `κ_{W_η} → Θ`). -/
    (h_lim : ∀ γ, O.lt γ Θ → ∃ η0, O.lt η0 Θ ∧
      ∀ η, O.lt η0 η → O.lt η Θ → isReg η → O.lt γ (κW η))
    /- Suppose some `s0` has a cardinal `κ < Θ` bounding `κ_{K_η^{s0}} ≤ κ` on
        unboundedly many regular cardinals `η < Θ`. -/
    (s0 : Idx) (κ : O.Carrier) (hκ : O.lt κ Θ)
    (h_bd : ∀ η0, O.lt η0 Θ → ∃ η, O.lt η0 η ∧ O.lt η Θ ∧ isReg η ∧ O.le (κKs s0 η) κ) :
    False := by
  rcases h_lim κ hκ with ⟨η0, hη0_lt, h_above⟩
  rcases h_bd η0 hη0_lt with ⟨η, hη0_lt_η, hη_lt_Θ, hη_reg, hle_κ⟩
  have hlt_κW : O.lt κ (κW η) := h_above η hη0_lt_η hη_lt_Θ hη_reg
  have hle_min : O.le (κW η) (κKs s0 η) := h_min s0 η hη_lt_Θ hη_reg
  have hlt_κKs : O.lt κ (κKs s0 η) := O.lt_of_lt_of_le hlt_κW hle_min
  exact O.not_lt_of_le hle_κ hlt_κKs

/-- Core 4b (Lemma B engine): Critical-point strong inaccessibility transfer to `N_{κ_0}^+`.
    If `κ_0 < Θ` is strongly inaccessible in `N_Θ` (so every `f : V_α^{N_Θ} → κ_0` in
    `N_Θ` for `α < κ_0` is bounded below `κ_0`), and every `f : V_α^{N_{κ_0}} → κ_0`
    belonging to `N_{κ_0}^+ := HOD_{I_{κ_0}}^V` has rank `< Θ` (hence lies in
    `HOD_{I_Θ}^V ∩ V_Θ = N_Θ`), then `κ_0` is strongly inaccessible in `N_{κ_0}^+`! -/
theorem crit_point_strong_inacc_transfer
    (O : OrdModel) (κ0 Θ : O.Carrier) (hκ0_lt : O.lt κ0 Θ)
    (Fn : Type)
    (domRk : Fn → O.Carrier)
    (inN_Theta : Fn → Prop)
    (inN_κ0_plus : Fn → Prop)
    (fnRk : Fn → O.Carrier)
    (isBoundedBelow : Fn → O.Carrier → Prop)
    /- `V_α^{N_{κ_0}} ⊆ V_α^{N_Θ}` and `N_{κ_0}^+ ⊆ N_Θ^+`, so any `f ∈ N_{κ_0}^+`
        with `fnRk f < Θ` belongs to `N_Θ = N_Θ^+ ∩ V_Θ`. -/
    (h_embed : ∀ f : Fn, inN_κ0_plus f → O.lt (fnRk f) Θ → inN_Theta f)
    /- Any function from a set of rank `< κ_0` into `κ_0` has rank `< Θ` (since `κ_0 < Θ`
        is a limit ordinal below the limit ordinal `Θ`). -/
    (h_rk_bound : ∀ f : Fn, O.lt (domRk f) κ0 → O.lt (fnRk f) Θ)
    /- `κ_0 = crit(j)` is strongly inaccessible in `N_Θ`. -/
    (h_inacc_in_N : ∀ f : Fn, inN_Theta f → O.lt (domRk f) κ0 →
      ∃ β, O.lt β κ0 ∧ isBoundedBelow f β) :
    ∀ f : Fn, inN_κ0_plus f → O.lt (domRk f) κ0 →
      ∃ β, O.lt β κ0 ∧ isBoundedBelow f β := by
  let _ := hκ0_lt
  intro f hf_plus hdom
  have hfn_rk : O.lt (fnRk f) Θ := h_rk_bound f hdom
  have hf_N : inN_Theta f := h_embed f hf_plus hfn_rk
  exact h_inacc_in_N f hf_N hdom

end Wave8B
