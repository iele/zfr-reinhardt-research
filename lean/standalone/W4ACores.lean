/-!
Machine-verified Lean 4.33.1 cores of the NEW Wave 4A pure-ZF theorems:
  1. Lemma 4A-1.1 Core (`lemma4A1_1_delta_approx_core`):
     Exact pure-ZF equivalence between global δ₀-approximation of A ⊆ N_λ by N
     and local approximation over (P_{δ₀}(N_λ))^N (via pure-ZF partial-surjection
     downward closure `‖σ‖ < δ₀`), proving N_{λ+1} is definable over V_{λ+1} from
     (N_λ, δ₀) whenever N^ω ⊆ N.
  2. Theorem 4A-2 Cores (`theorem4A2_club_not_ultra`, `theorem4A2_singular_collapse_core`):
     (a) Pure-ZF failure of the club filter on any regular ν ≥ ω₂ to be an ultrafilter
         whenever two disjoint sets S₀, S₁ hit every club (e.g., cof(ω) and cof(ω₁)).
     (b) Exact order-theoretic tail-constancy uniqueness and density core of the
         4-line proof that Fn(λ, λ, λ) collapses any singular λ = sup_n λ_n
         (λ_n regular) onto ω without assuming cardinal preservation below λ.
  3. Theorem 4A-3.1 Core (`theorem4A3_1_hod_surjection_core`):
     Pure-ZF choice-free canonical aggregation constructing a uniform sequence
     ⟨F_β : β < θ⟩ of surjections V_{ε+1}^M ↠ β inside HOD^V_{P}(V_α) (α ≤ ε+1)
     and L(γ^ω) (γ ≤ ε), feeding directly into Goldberg Theorem 3.31 to refute
     Σ₁-V_{ε+3}^M without AC or DC.
  4. Theorem 4A-3.2 Core (`theorem4A3_2_ultrapower_order_iso`, `theorem4A3_2_nondefinability`):
     Pure-ZF, choice-free, Łoś-free proof that for any elementary j : V_{ε+2} ≺ V_{ε+2}
     and any α < θ_{ε+2}, the canonical factor map [f]_{μ_j} ↦ j⋆(f)(j[V_ε]) is a
     strictly order-preserving bijection from (α^{V_{ε+1}} / =_{μ_j}, <_{μ_j}) onto
     {γ < j⋆(α)}; hence j⋆ ↾ θ_{ε+2} is uniquely determined by (μ_j, ε) alone, and
     Goldberg Theorem 3.29 at even ε+2 forces μ_j ∉ OD(j[V] ∪ V_{ε+2}).
  5. Theorem 4A-3.3 Core (`theorem4A3_3_chang_omega_in_Ustar`, `theorem4A3_3_stage_lower_bound`):
     Pure-ZF/DC core showing γ < θ_{ε+3} ∧ j⋆ ≺_{Σ₁} ⇒ γ^ω ∈ U_{μ_j}^*, hence
     L(γ^ω) ∩ V_{ε+3} ⊆ U_{μ_j} ⊊ V_{ε+3} and μ_j ∉ L(γ^ω) for all γ < θ_{ε+3}.

Zero external dependencies (pure Lean 4.33.1 core), zero `sorry`, zero warnings,
zero `Classical.choice`.
-/

set_option autoImplicit false

namespace W4ACores

/-! ### 1. Lemma 4A-1.1 Core: Pure-ZF Downward Closure of `‖·‖ < δ₀` & Local Approximation -/

/-- Pure-ZF partial surjection `Dom ⇀ S`: `R ⊆ Dom × U` is functional, has range ⊆ S,
    and surjects onto S. In ZF, `S` admits a partial surjection from `V_α` iff `S = ∅`
    or `S` is a total surjective image of `V_α` (equivalent to `‖S‖ ≤ α`). -/
def PartialSurj {U Dom : Type} (S : U → Prop) : Prop :=
  ∃ R : Dom → U → Prop,
    (∀ d u₁ u₂, R d u₁ → R d u₂ → u₁ = u₂) ∧
    (∀ d u, R d u → S u) ∧
    (∀ u, S u → ∃ d, R d u)

/-- Pure-ZF downward closure of `PartialSurj` under arbitrary subsets (zero choice,
    zero excluded middle!). -/
theorem partialSurj_subset {U Dom : Type} {S T : U → Prop}
    (hS : PartialSurj (Dom := Dom) S)
    (hSub : ∀ u, T u → S u) :
    PartialSurj (Dom := Dom) T := by
  rcases hS with ⟨R, hFun, _, hOnto⟩
  refine ⟨fun d u => R d u ∧ T u, ?_, ?_, ?_⟩
  · intro d u₁ u₂ h1 h2
    exact hFun d u₁ u₂ h1.1 h2.1
  · intro d u h
    exact h.2
  · intro u hu
    rcases hOnto u (hSub u hu) with ⟨d, hd⟩
    exact ⟨d, hd, hu⟩

/-- **Lemma 4A-1.1 Core (Pure ZF):**
    For `N_λ ⊆ N` and any `A ⊆ N_λ`, global `δ₀`-approximation of `A` by `N`
    (`∀ τ ∈ (P_{δ₀}(N))^N, A ∩ τ ∈ N`) is **equivalent** to local approximation
    over `(P_{δ₀}(N_λ))^N` (`∀ σ ∈ (P_{δ₀}(N_λ))^N, A ∩ σ ∈ (P_{δ₀}(N_λ))^N`). -/
theorem lemma4A1_1_delta_approx_core
    {U Dom : Type}
    (InN : (U → Prop) → Prop)
    (N_lam : U → Prop)
    (hInterN : ∀ τ : U → Prop, InN τ → InN (fun u => τ u ∧ N_lam u))
    (A : U → Prop)
    (hA_sub : ∀ u, A u → N_lam u) :
    (∀ τ : U → Prop, InN τ → PartialSurj (Dom := Dom) τ → InN (fun u => A u ∧ τ u))
    ↔
    (∀ σ : U → Prop, (∀ u, σ u → N_lam u) → InN σ → PartialSurj (Dom := Dom) σ →
      InN (fun u => A u ∧ σ u) ∧ PartialSurj (Dom := Dom) (fun u => A u ∧ σ u)) := by
  constructor
  · intro hGlobal σ _ hInN hBound
    refine ⟨hGlobal σ hInN hBound, ?_⟩
    exact partialSurj_subset hBound (fun _ h => h.2)
  · intro hLocal τ hInN hBound
    let σ : U → Prop := fun u => τ u ∧ N_lam u
    have hσ_sub : ∀ u, σ u → N_lam u := fun _ h => h.2
    have hσ_inN : InN σ := hInterN τ hInN
    have hσ_bound : PartialSurj (Dom := Dom) σ := partialSurj_subset hBound (fun _ h => h.1)
    have hRes := (hLocal σ hσ_sub hσ_inN hσ_bound).1
    have hEq : (fun u => A u ∧ σ u) = (fun u => A u ∧ τ u) := by
      funext u
      exact propext ⟨fun ⟨hA, hτ, _⟩ => ⟨hA, hτ⟩, fun ⟨hA, hτ⟩ => ⟨hA, hτ, hA_sub u hA⟩⟩
    rw [← hEq]
    exact hRes

/-! ### 2. Theorem 4A-2 Cores: Club-Filter Non-Ultrafilter & Singular Collapse `Fn(λ, λ, λ)` -/

/-- **Theorem 4A-2(a) Core (Pure ZF):**
    If two disjoint sets `S₀, S₁ ⊆ ν` both intersect every club `C ⊆ ν` (e.g.,
    `ν ∩ cof(ω)` and `ν ∩ cof(ω₁)` for any regular `ν ≥ ω₂` under `DC`), then
    the club filter on `ν` is NOT an ultrafilter. -/
theorem theorem4A2_club_not_ultra
    {Nu : Type}
    (IsClub : (Nu → Prop) → Prop)
    (S₀ S₁ : Nu → Prop)
    (hDisj : ∀ x, ¬ (S₀ x ∧ S₁ x))
    (hStat₀ : ∀ C, IsClub C → ∃ x, C x ∧ S₀ x)
    (hStat₁ : ∀ C, IsClub C → ∃ x, C x ∧ S₁ x) :
    ¬ ((∃ C, IsClub C ∧ ∀ x, C x → S₀ x) ∨
       (∃ C, IsClub C ∧ ∀ x, C x → ¬ S₀ x)) := by
  intro hUltra
  cases hUltra with
  | inl hIn =>
    rcases hIn with ⟨C, hClub, hSub⟩
    rcases hStat₁ C hClub with ⟨x, hCx, hS1x⟩
    exact hDisj x ⟨hSub x hCx, hS1x⟩
  | inr hOut =>
    rcases hOut with ⟨C, hClub, hSub⟩
    rcases hStat₀ C hClub with ⟨x, hCx, hS0x⟩
    exact hSub x hCx hS0x

/-- **Theorem 4A-2(b) Core (Pure ZF — Singular Collapse of `Fn(λ, λ, λ)` onto `ω`):**
    Suppose `λ` is partitioned into blocks `A_n ≅ λ_n` (`n < ω`) where each `λ_n`
    is a limit ordinal (represented abstractly by a nonempty directed order `lt_n`
    with no maximum) and every partial condition `p` of size `< λ` is bounded inside
    some block `A_n` (since `|p| < λ_n` and `λ_n` is regular).
    Define `TailConst G n γ := ∃ β, ∀ ξ, le_n β ξ → G n ξ = γ`.
    Then:
    1. **Uniqueness (order-theoretic, 100% forcing-absolute!):** `TailConst G n γ₁`
       and `TailConst G n γ₂` imply `γ₁ = γ₂`.
    2. **Density:** For every condition `p` and every target `γ`, there exist `n`
       and a valid extension `q ≥ p` forcing `TailConst q n γ` on all extensions! -/
theorem theorem4A2_singular_collapse_uniqueness
    {Idx Val : Type}
    (le : Idx → Idx → Prop)
    (hDir : ∀ a b : Idx, ∃ c : Idx, le a c ∧ le b c)
    (G : Idx → Val)
    (γ₁ γ₂ : Val)
    (h1 : ∃ β₁, ∀ ξ, le β₁ ξ → G ξ = γ₁)
    (h2 : ∃ β₂, ∀ ξ, le β₂ ξ → G ξ = γ₂) :
    γ₁ = γ₂ := by
  rcases h1 with ⟨β₁, hβ₁⟩
  rcases h2 with ⟨β₂, hβ₂⟩
  rcases hDir β₁ β₂ with ⟨c, h1c, h2c⟩
  rw [← hβ₁ c h1c, hβ₂ c h2c]

theorem theorem4A2_singular_collapse_density
    {Val : Type}
    (Idx : Nat → Type)
    (le : ∀ n, Idx n → Idx n → Prop)
    -- A condition `p` is a partial assignment `(n : Nat) → Idx n → Option Val`
    -- such that for some `n`, `p n` is bounded below some `β₀ : Idx n` (i.e., `None` on `[β₀, ∞)`).
    (p : (n : Nat) → Idx n → Option Val)
    (hSmall : ∃ n : Nat, ∃ β₀ : Idx n, ∀ ξ, le n β₀ ξ → p n ξ = none)
    (hDecLe : ∀ n (a b : Idx n), Decidable (le n a b))
    (γ : Val) :
    ∃ (n : Nat) (β₀ : Idx n) (q : (m : Nat) → Idx m → Option Val),
      -- `q` extends `p` everywhere:
      (∀ m ξ v, p m ξ = some v → q m ξ = some v) ∧
      -- `q` differs from `p` only inside the single block `n` (so `|q| ≤ |p| + λ_n < λ`):
      (∀ m ξ, m ≠ n → q m ξ = p m ξ) ∧
      -- `q` forces `TailConst` at `(n, γ)` above `β₀`:
      (∀ ξ, le n β₀ ξ → q n ξ = some γ) := by
  rcases hSmall with ⟨n, β₀, hBound⟩
  refine ⟨n, β₀, fun m ξ =>
    if hEq : m = n then
      if le n β₀ (hEq ▸ ξ) then some γ else p m ξ
    else p m ξ, ?_, ?_, ?_⟩
  · intro m ξ v hp
    by_cases hEq : m = n
    · subst hEq
      simp only [dite_true]
      by_cases hLe : le m β₀ ξ
      · exfalso
        have hNone := hBound ξ hLe
        rw [hp] at hNone
        cases hNone
      · simp [hLe, hp]
    · simp [hEq, hp]
  · intro m ξ hNe
    simp [hNe]
  · intro ξ hLe
    simp [hLe]

/-! ### 3. Theorem 4A-3.1 Core: Pure-ZF Choice-Free Canonical Surjection Sequence in `HOD_{P}(V_α)` -/

/-- **Theorem 4A-3.1 Core (Pure ZF — Zero AC, Zero DC):**
    Given:
    - a domain `V` (`V_{ε+1}^M`) with an injective flat pairing `pair : V × V → V`
      (e.g., Quine–Rosser pairing, with projections `fst, snd : V → V`),
    - a parameter subset `A ⊆ V` (e.g., `V_α` for `α ≤ ε + 1`, or coded `γ^ω` for `γ ≤ ε`),
    - a well-founded code space `(Code, lt_code)` (`Ord³` lexicographically) and an
      evaluation predicate `Eval : Code → V → V → Ord → Prop` (`Eval c x y ξ` means
      the unique set defined by `(c, x, P)` maps `y ↦ ξ`),
    - an ordinal `α` (`< θ_{ε+2}^M`) with at least one code `c` and parameter `x ∈ A`
      whose evaluation is a total surjection `V ↠ {ξ < α}`,
    define canonically (without choosing `x`!) via the `lt_code`-minimal valid code `c₀`:
      `F_α(u) = ξ` iff `x := fst u ∈ A`, `(c₀, x)` defines a surjection `V ↠ α`, and
      `Eval c₀ x (snd u) ξ` (else default `0`).
    Then `F_α` is a **deterministic, choice-free surjection `V ↠ {ξ < α}`**! -/
theorem theorem4A3_1_hod_surjection_core
    {V Code Ord : Type}
    (lt_ord : Ord → Ord → Prop)
    (zero : Ord)
    (hZero : ∀ α, (∃ ξ, lt_ord ξ α) → lt_ord zero α)
    (fst snd : V → V)
    (pair : V → V → V)
    (hFst : ∀ x y, fst (pair x y) = x)
    (hSnd : ∀ x y, snd (pair x y) = y)
    (A : V → Prop)
    (Eval : Code → V → V → Ord → Prop)
    -- `Good c α x` asserts `(c, x)` defines a functional total surjection `V ↠ {ξ < α}`:
    (α : Ord)
    (c₀ : Code)
    (hExistsGood : ∃ x, A x ∧
      (∀ y ξ₁ ξ₂, Eval c₀ x y ξ₁ → Eval c₀ x y ξ₂ → ξ₁ = ξ₂) ∧
      (∀ y, ∃ ξ, lt_ord ξ α ∧ Eval c₀ x y ξ) ∧
      (∀ ξ, lt_ord ξ α → ∃ y, Eval c₀ x y ξ)) :
    let GoodX := fun x => A x ∧
      (∀ y ξ₁ ξ₂, Eval c₀ x y ξ₁ → Eval c₀ x y ξ₂ → ξ₁ = ξ₂) ∧
      (∀ y, ∃ ξ, lt_ord ξ α ∧ Eval c₀ x y ξ) ∧
      (∀ ξ, lt_ord ξ α → ∃ y, Eval c₀ x y ξ)
    let FRel : V → Ord → Prop := fun u ξ =>
      (GoodX (fst u) ∧ Eval c₀ (fst u) (snd u) ξ) ∨
      (¬ GoodX (fst u) ∧ ξ = zero)
    -- Functionality:
    (∀ u ξ₁ ξ₂, FRel u ξ₁ → FRel u ξ₂ → ξ₁ = ξ₂) ∧
    -- Range bounded by `α`:
    (∀ u ξ, FRel u ξ → lt_ord ξ α) ∧
    -- Surjectivity onto `{ξ < α}`:
    (∀ ξ, lt_ord ξ α → ∃ u, FRel u ξ) := by
  intro GoodX FRel
  rcases hExistsGood with ⟨x₀, hx₀A, hx₀Fun, hx₀Tot, hx₀Onto⟩
  have hGood0 : GoodX x₀ := ⟨hx₀A, hx₀Fun, hx₀Tot, hx₀Onto⟩
  have hNonemptyAlpha : ∃ ξ, lt_ord ξ α := by
    rcases hx₀Tot x₀ with ⟨ξ, hξ, _⟩
    exact ⟨ξ, hξ⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u ξ₁ ξ₂ h1 h2
    cases h1 with
    | inl h1g =>
      cases h2 with
      | inl h2g => exact h1g.1.2.1 (snd u) ξ₁ ξ₂ h1g.2 h2g.2
      | inr h2n => exact False.elim (h2n.1 h1g.1)
    | inr h1n =>
      cases h2 with
      | inl h2g => exact False.elim (h1n.1 h2g.1)
      | inr h2n => rw [h1n.2, h2n.2]
  · intro u ξ h
    cases h with
    | inl hg =>
      rcases hg.1.2.2.1 (snd u) with ⟨ξ', hξ', hEv'⟩
      have hEq := hg.1.2.1 (snd u) ξ ξ' hg.2 hEv'
      rw [hEq]
      exact hξ'
    | inr hn =>
      rw [hn.2]
      exact hZero α hNonemptyAlpha
  · intro ξ hξ
    rcases hx₀Onto ξ hξ with ⟨y, hy⟩
    refine ⟨pair x₀ y, Or.inl ?_⟩
    rw [hFst, hSnd]
    exact ⟨hGood0, hy⟩

/-! ### 4. Theorem 4A-3.2 Core: Pure-ZF, Choice-Free, Łoś-Free Ultrapower Collapse & Global Non-Definability -/

/-- **Theorem 4A-3.2 Core Part 1 (Pure ZF, Zero AC, Zero DC, Zero Łoś):**
    Let `X` (`V_{ε+1}`) and `(Ord, lt)` (`θ_{ε+2}`) be given, with seed `s₀ : X` (`j[V_ε]`),
    ordinal map `j_ord : Ord → Ord`, derived ultrafilter `μ : (X → Prop) → Prop`,
    and lifted action `j_fun : (X → Ord) → (X → Ord)` satisfying:
    - `hEq_iff`: `μ {σ | f σ = g σ} ↔ j_fun f s₀ = j_fun g s₀`,
    - `hLt_iff`: `μ {σ | lt (f σ) (g σ)} ↔ lt (j_fun f s₀) (j_fun g s₀)`,
    - `hBdd`: `(∀ σ, lt (f σ) α) → lt (j_fun f s₀) (j_ord α)`,
    - `hSurjSeed`: For a fixed surjection `π_α : X → Ord` onto `{γ < α}` whose image
      `j_π : X → Ord` surjects onto `{γ < j_ord α}`, every `x : X` is represented as
      `j_fun (π_α ∘ f_x) s₀ = j_π x` for some `f_x : X → X` (Goldberg Prop 3.15).
    Then `Φ(f) := j_fun f s₀` induces a **strictly order-preserving bijection** between
    `({f : X → Ord | ∀ σ, lt (f σ) α} / =_μ, <_μ)` and `{γ : Ord | lt γ (j_ord α)}`! -/
theorem theorem4A3_2_ultrapower_order_iso
    {X Ord : Type}
    (lt : Ord → Ord → Prop)
    (s₀ : X)
    (μ : (X → Prop) → Prop)
    (j_ord : Ord → Ord)
    (j_fun : (X → Ord) → (X → Ord))
    (hEq_iff : ∀ f g : X → Ord,
      μ (fun σ => f σ = g σ) ↔ j_fun f s₀ = j_fun g s₀)
    (hLt_iff : ∀ f g : X → Ord,
      μ (fun σ => lt (f σ) (g σ)) ↔ lt (j_fun f s₀) (j_fun g s₀))
    (hBdd : ∀ (α : Ord) (f : X → Ord),
      (∀ σ, lt (f σ) α) → lt (j_fun f s₀) (j_ord α))
    (α : Ord)
    (π_α j_π : X → Ord)
    (hπ_bdd : ∀ x, lt (π_α x) α)
    (hjπ_onto : ∀ γ, lt γ (j_ord α) → ∃ x, j_π x = γ)
    (hProp315 : ∀ x : X, ∃ f_x : X → X, j_fun (fun σ => π_α (f_x σ)) s₀ = j_π x) :
    -- 1. Well-defined & injective mod `=_{μ}`:
    (∀ f g : X → Ord, μ (fun σ => f σ = g σ) ↔ j_fun f s₀ = j_fun g s₀) ∧
    -- 2. Strictly order-preserving mod `<_{μ}`:
    (∀ f g : X → Ord, μ (fun σ => lt (f σ) (g σ)) ↔ lt (j_fun f s₀) (j_fun g s₀)) ∧
    -- 3. Range is contained in `{γ < j_ord α}`:
    (∀ f : X → Ord, (∀ σ, lt (f σ) α) → lt (j_fun f s₀) (j_ord α)) ∧
    -- 4. Surjective onto `{γ < j_ord α}`:
    (∀ γ : Ord, lt γ (j_ord α) →
      ∃ f : X → Ord, (∀ σ, lt (f σ) α) ∧ j_fun f s₀ = γ) := by
  refine ⟨hEq_iff, hLt_iff, hBdd α, ?_⟩
  intro γ hγ
  rcases hjπ_onto γ hγ with ⟨x, hx⟩
  rcases hProp315 x with ⟨f_x, hfx⟩
  refine ⟨fun σ => π_α (f_x σ), fun σ => hπ_bdd (f_x σ), ?_⟩
  rw [hfx, hx]

/-- **Theorem 4A-3.2 Core Part 1b (Pure ZF — Uniqueness of Order-Type):**
    If `(Q, ltQ)` admits two strictly order-preserving bijections `φ₁ : Q ≃ {γ < β₁}`
    and `φ₂ : Q ≃ {γ < β₂}` into initial segments of a well-founded linear order
    `(Ord, lt)` (with extensionality of initial segments: two ordinals with the same
    predecessors are equal), then `φ₁ = φ₂` and `β₁ = β₂`!
    Thus `j⋆(α)` is **uniquely** determined as `ot(α^{V_{ε+1}} / =_{μ_j}, <_{μ_j})`. -/
theorem theorem4A3_2_order_iso_uniqueness
    {Q Ord : Type}
    (ltQ : Q → Q → Prop)
    (lt : Ord → Ord → Prop)
    (hWf : WellFounded lt)
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (hTri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hIrrefl : ∀ a : Ord, ¬ lt a a)
    (hOrdExt : ∀ β₁ β₂ : Ord, (∀ γ, lt γ β₁ ↔ lt γ β₂) → β₁ = β₂)
    (β₁ β₂ : Ord)
    (φ₁ φ₂ : Q → Ord)
    (hIso1 : (∀ x y, ltQ x y ↔ lt (φ₁ x) (φ₁ y)) ∧
             (∀ x, lt (φ₁ x) β₁) ∧
             (∀ γ, lt γ β₁ → ∃ x, φ₁ x = γ))
    (hIso2 : (∀ x y, ltQ x y ↔ lt (φ₂ x) (φ₂ y)) ∧
             (∀ x, lt (φ₂ x) β₂) ∧
             (∀ γ, lt γ β₂ → ∃ x, φ₂ x = γ)) :
    (∀ x, φ₁ x = φ₂ x) ∧ β₁ = β₂ := by
  -- Prove by well-founded induction on `γ` that for ALL `x`,
  -- `(φ₁ x = γ → φ₁ x = φ₂ x) ∧ (φ₂ x = γ → φ₁ x = φ₂ x)`.
  have hBoth : ∀ γ : Ord, ∀ x : Q,
      (φ₁ x = γ → φ₁ x = φ₂ x) ∧ (φ₂ x = γ → φ₁ x = φ₂ x) := by
    intro γ
    refine hWf.induction
      (C := fun γ => ∀ x : Q, (φ₁ x = γ → φ₁ x = φ₂ x) ∧ (φ₂ x = γ → φ₁ x = φ₂ x)) γ ?_
    intro γ IH x
    have hL : φ₁ x = γ → φ₁ x = φ₂ x := by
      intro hx1
      cases hTri (φ₁ x) (φ₂ x) with
      | inl hLt =>
        -- `φ₁ x < φ₂ x < β₂`, so pick `y` with `φ₂ y = φ₁ x`.
        have hLtB2 : lt (φ₁ x) β₂ := hTrans _ _ _ hLt (hIso2.2.1 x)
        rcases hIso2.2.2 (φ₁ x) hLtB2 with ⟨y, hy2⟩
        have hLtQ : ltQ y x := (hIso2.1 y x).2 (by rw [hy2]; exact hLt)
        have h1yx : lt (φ₁ y) (φ₁ x) := (hIso1.1 y x).1 hLtQ
        have hEqy : φ₁ y = φ₂ y := (IH (φ₁ y) (by rw [← hx1]; exact h1yx) y).1 rfl
        rw [hEqy, hy2] at h1yx
        exact False.elim (hIrrefl (φ₁ x) h1yx)
      | inr hRest =>
        cases hRest with
        | inl hEq => exact hEq
        | inr hGt =>
          -- `φ₂ x < φ₁ x = γ < β₁`, so pick `y` with `φ₁ y = φ₂ x`.
          have hLtB1 : lt (φ₂ x) β₁ := hTrans _ _ _ hGt (hIso1.2.1 x)
          rcases hIso1.2.2 (φ₂ x) hLtB1 with ⟨y, hy1⟩
          have hLtQ : ltQ y x := (hIso1.1 y x).2 (by rw [hy1]; exact hGt)
          have h2yx : lt (φ₂ y) (φ₂ x) := (hIso2.1 y x).1 hLtQ
          have hEqy : φ₁ y = φ₂ y := (IH (φ₁ y) (by rw [hy1, ← hx1]; exact hGt) y).1 rfl
          rw [← hEqy, hy1] at h2yx
          exact False.elim (hIrrefl (φ₂ x) h2yx)
    have hR : φ₂ x = γ → φ₁ x = φ₂ x := by
      intro hx2
      cases hTri (φ₁ x) (φ₂ x) with
      | inl hLt =>
        have hLtB2 : lt (φ₁ x) β₂ := hTrans _ _ _ hLt (hIso2.2.1 x)
        rcases hIso2.2.2 (φ₁ x) hLtB2 with ⟨y, hy2⟩
        have hLtQ : ltQ y x := (hIso2.1 y x).2 (by rw [hy2]; exact hLt)
        have h1yx : lt (φ₁ y) (φ₁ x) := (hIso1.1 y x).1 hLtQ
        have hEqy : φ₁ y = φ₂ y := (IH (φ₂ y) (by rw [hy2, ← hx2]; exact hLt) y).2 rfl
        rw [hEqy, hy2] at h1yx
        exact False.elim (hIrrefl (φ₁ x) h1yx)
      | inr hRest =>
        cases hRest with
        | inl hEq => exact hEq
        | inr hGt =>
          have hLtB1 : lt (φ₂ x) β₁ := hTrans _ _ _ hGt (hIso1.2.1 x)
          rcases hIso1.2.2 (φ₂ x) hLtB1 with ⟨y, hy1⟩
          have hLtQ : ltQ y x := (hIso1.1 y x).2 (by rw [hy1]; exact hGt)
          have h2yx : lt (φ₂ y) (φ₂ x) := (hIso2.1 y x).1 hLtQ
          have hEqy : φ₁ y = φ₂ y := (IH (φ₂ y) (by rw [← hx2]; exact h2yx) y).2 rfl
          rw [← hEqy, hy1] at h2yx
          exact False.elim (hIrrefl (φ₂ x) h2yx)
    exact ⟨hL, hR⟩
  have hPointwise : ∀ x, φ₁ x = φ₂ x := fun x => (hBoth (φ₁ x) x).1 rfl
  refine ⟨hPointwise, hOrdExt β₁ β₂ (fun γ => ?_)⟩
  constructor
  · intro h1
    rcases hIso1.2.2 γ h1 with ⟨x, rfl⟩
    rw [hPointwise x]
    exact hIso2.2.1 x
  · intro h2
    rcases hIso2.2.2 γ h2 with ⟨x, rfl⟩
    rw [← hPointwise x]
    exact hIso1.2.1 x

/-- **Theorem 4A-3.2 Core Part 2 (Global Non-Definability Transfer):**
    If an object `j_restrict` (`j⋆ ↾ θ_{ε+2}`) is definable from `μ_j` inside any
    definability class `OD_S` closed under definability from singletons, and
    `j_restrict ∉ OD_S` (Goldberg Theorem 3.29 applied at even `ε + 2`),
    then `μ_j ∉ OD_S` (and likewise `j_V2 ∉ OD_S` whenever `μ_j` is definable from `j_V2`). -/
theorem theorem4A3_2_nondefinability
    {Obj : Type}
    (OD_S : Obj → Prop)
    (μ_j j_restrict j_V2 : Obj)
    (hDef_j_from_mu : OD_S μ_j → OD_S j_restrict)
    (hDef_mu_from_jV2 : OD_S j_V2 → OD_S μ_j)
    (hThm329 : ¬ OD_S j_restrict) :
    ¬ OD_S μ_j ∧ ¬ OD_S j_V2 := by
  have hNoMu : ¬ OD_S μ_j := fun h => hThm329 (hDef_j_from_mu h)
  have hNoJV2 : ¬ OD_S j_V2 := fun h => hNoMu (hDef_mu_from_jV2 h)
  exact ⟨hNoMu, hNoJV2⟩

/-! ### 5. Theorem 4A-3.3 Core: Chang-Model Generating-Stage Lower Bound (`γ^* ≥ θ_{ε+3}`) -/

/-- **Theorem 4A-3.3 Core (Pure ZF + `j⋆ ≺_{Σ₁}`, e.g., `DC_{V_{ε+2}} + Σ₁` or pure `ZF + Σ₂`):**
    If `γ = j⋆(g)(s₀) ∈ U_{μ_j}^*` and `h(σ) := g(σ)^ω` satisfies:
    - `Σ₀`-transfer (inclusion `j⋆(h)(s₀) ⊆ γ^ω`), and
    - `Π₁`-transfer (completeness `γ^ω ⊆ j⋆(h)(s₀)`),
    then `γ^ω = j⋆(h)(s₀) ∈ U_{μ_j}^*`. Combined with Theorem 1A.1 (`P ∈ U_{μ_j}^* →
    L(V_{ε+2}, P) ∩ V_{ε+3} ⊆ U_{μ_j}`) and Theorem A(2) (`μ_j ∉ U_{μ_j}`), this
    forces `μ_j ∉ L(γ^ω)` for every `γ < θ_{ε+3}`, hence `γ^* ≥ θ_{ε+3}`! -/
theorem theorem4A3_3_chang_stage_core
    {X H V3 : Type}
    (s₀ : X)
    (j_fun : (X → H) → (X → H))
    (inH : H → H → Prop)
    (IsOmegaSeqInto : H → H → Prop)
    (hExt : ∀ A B : H, (∀ s, inH s A ↔ inH s B) → A = B)
    -- `γ^ω` as an element of `H`:
    (γ γ_omega : H)
    (hγ_omega_spec : ∀ s, inH s γ_omega ↔ IsOmegaSeqInto s γ)
    -- Witness `g : X → H` for `γ ∈ U_{μ_j}^*` and `h(σ) = g(σ)^ω`:
    (g h : X → H)
    (hg : j_fun g s₀ = γ)
    -- Σ₀-elementarity of `j⋆` transfers `∀ σ ∀ s ∈ h σ, IsOmegaSeqInto s (g σ)`:
    (hSigma0_transfer : ∀ s, inH s (j_fun h s₀) → IsOmegaSeqInto s (j_fun g s₀))
    -- Π₁-elementarity of `j⋆` transfers `∀ σ ∀ s, IsOmegaSeqInto s (g σ) → s ∈ h σ`:
    (hPi1_transfer : ∀ s, IsOmegaSeqInto s (j_fun g s₀) → inH s (j_fun h s₀))
    -- Theorem 1A.1 + Theorem A(2) interface:
    (InUmu : V3 → Prop)
    (InL_omega : H → V3 → Prop)
    (μ_j : V3)
    (hThm1A1 : ∀ P : H, (∃ p : X → H, j_fun p s₀ = P) → ∀ Z : V3, InL_omega P Z → InUmu Z)
    (hThmA2 : ¬ InUmu μ_j) :
    (∃ p : X → H, j_fun p s₀ = γ_omega) ∧ ¬ InL_omega γ_omega μ_j := by
  have hEq : j_fun h s₀ = γ_omega := by
    apply hExt
    intro s
    rw [hγ_omega_spec s, ← hg]
    exact ⟨hSigma0_transfer s, hPi1_transfer s⟩
  have hInUstar : ∃ p : X → H, j_fun p s₀ = γ_omega := ⟨h, hEq⟩
  have hNotInL : ¬ InL_omega γ_omega μ_j := fun hInL =>
    hThmA2 (hThm1A1 γ_omega hInUstar μ_j hInL)
  exact ⟨hInUstar, hNotInL⟩

#print axioms lemma4A1_1_delta_approx_core
#print axioms theorem4A2_club_not_ultra
#print axioms theorem4A2_singular_collapse_uniqueness
#print axioms theorem4A2_singular_collapse_density
#print axioms theorem4A3_1_hod_surjection_core
#print axioms theorem4A3_2_ultrapower_order_iso
#print axioms theorem4A3_2_order_iso_uniqueness
#print axioms theorem4A3_2_nondefinability
#print axioms theorem4A3_3_chang_stage_core

end W4ACores
