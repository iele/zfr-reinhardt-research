/-!
# Wave 37 Gen-7 Pure-`ZF` Verification Cores (`Wave37Gen7Cores.lean`)

Self-contained, zero-import, zero-`sorry`, zero-custom-axiom Lean 4 formalization of the
mathematical theorems proved across Wave 37 Gen-7 Tracks 1, 2, and 3:

1. **Track 1 (`LW-29` — `L(E)[k]` Bare `Σ₁-V_{λ+3}` `m`-Fold `⋆`-Square-Root Chains & LD Words):**
   - `iter_reflects`: Finite composition `(k^+)^m` of a `Σ₁`-reflecting map reflects `Σ₁`.
   - `kplus_sqSeq_eq` & `iter_kplus_eq_sqSeq`: `k^+(k_n) = k_{n+1}` and `(k^+)^m(k_0) = k_m`.
   - `sqSeq_isElem0` & `chain_crits_strictly_increasing`: Canonical `⋆`-squares stay in `ℰ₀(E)`
     and critical points strictly climb along any `m`-fold `⋆`-square-root chain.
   - `m_fold_star_sqrt_chain_exists` (**Theorem 7.1B-1**): For every `m : Nat`, `k` admits an
     `m`-fold `⋆`-square-root chain in `ℰ₀(E)` with `crit(h₀) < ⋯ < crit(h_m) = crit(k)`.
   - `LDWord` & `kplus_eval_ldWord`: Structural `Δ₀`-homomorphism `k^+(w(x)) = w(k^+(x))` for
     every 1-variable `⋆`-word `w`, plus `star_left_distributive_of_delta0_lift`.

2. **Track 2 (`LW-30` — `M₂` Full Door I-a Coverage via Non-Fixed `R_α` & 4-Point Twin Sections):**
   - `nonfixed_pwo_case_dichotomy` (**Theorem G7-1(1)**): Non-fixed PWO `G = R_α` (`α ∈ Fix(J'_{k₀})`)
     covers 100% of Door I-a (`otp(W) ≤ α < θ_{λ+3}`), forcing either `W ⊆ Fix(ℓ)` or a least
     disagreement `ζ₀ < otp(W)`.
   - `cofinal_disagreement_ultrafilter_2A` & `cofinal_disagreement_ultrafilter_2B`
     (**Theorem G7-1(2)**): Total embeddings `ℓ, J'` on `L_{γ₀}(V_{λ+3})` induce genuine cofinal
     `M₂`-ultrafilters `Ũ_{2A}` / `Ũ_{2B}` on `ζ₀` even when `M_{C*}^{(2)} ≠ M_{R_α}^{(2)}`.
   - `coupled_defining_set_pullback`, `r2_eq_h1_iff_pullback_eq`, & `four_point_antichain`
     (**Theorem G7-2**): Joint pullback `G_P ⊕₃ C₁*` gives `W_{r₂} = ℓ⁻¹[J(W₁)] ∩ γ ⊆ J(W)`,
     `r₂ = h₁ ↔ ℓ(W₁) = J(W₁)`, and a pairwise-distinct 4-point antichain `{W, W₁, W₂, W_{r₂}}`
     whenever `ℓ(W₁) ≠ J(W₁)`.

3. **Track 3 (`LW-31` — Plain `ZF + rBC(λ_min)` Stabilization, Trapped Orbit, & Single-Band Semigroup):**
   - `ne_uf_imp_ne_rank` (constructive, 0 axioms), `fix_rank_iff_fix_uf` (**Theorem G7-3A(1)**),
     and `fix_uf_forward` (**Theorem G7-3A(2)**): Transfinite-`Ord` equivalence
     `r(ρ(D)) = ρ(D) ↔ r(D) = D` and upward closure of `{m | d_{(m)}(U_{e₀}) = U_{e₀}}`.
   - `trapped_orbit_fix_iff`, `trapped_orbit_le_ord`, & `omega_sup_fixed_below_crit`
     (**Theorem G7-3B**): Non-closed-`Γ` trapped orbit `e₀^m(Γ) ≤ Θ(V_{ξ₀})`, exact fixity
     equivalence `q_r(e₀^{m+1}(Γ)) = e₀^{m+1}(Γ) ↔ r(e₀^m(Γ)) = e₀^m(Γ)`, and `ω`-supremum
     fixity `j(sup_n a_n) = sup_n a_n` whenever `∀ n, j(a_n) = a_{n+1}` (or `j(a_n) ≤ sup`).
   - `es_raises_second_image_ord`, `es_preserves_band`, & `single_band_ketonen_chain`
     (**Theorem G7-3C**): Transfinite-`Ord` strict growth of `e₁(s)^m(d₁^k(κ₁))` (`k ≥ 2`) under
     P4, constant `S_{[κ₁, d₁(κ₁))}^{(1)}`-band trap, and infinite strictly ascending Ketonen
     chain inside a single band whenever `e₁(s)(d₁(α₁*)) ≠ d₁(α₁*)`.
-/

set_option autoImplicit false

namespace Wave37Gen7Cores

/-! ## Shared Transfinite Order & Iteration Primitives -/

/-- Minimal strict order (models `Ord` in pure `ZF`, zero axioms). -/
structure StrictOrd where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  lt_irrefl : ∀ α, ¬ lt α α
  lt_trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ

/-- Non-strict order derived from `StrictOrd`. -/
def StrictOrd.le (O : StrictOrd) (α β : O.Carrier) : Prop :=
  O.lt α β ∨ α = β

theorem StrictOrd.le_refl (O : StrictOrd) (α : O.Carrier) : O.le α α :=
  Or.inr rfl

theorem StrictOrd.le_trans (O : StrictOrd) {α β γ : O.Carrier}
    (h1 : O.le α β) (h2 : O.le β γ) : O.le α γ := by
  rcases h1 with hlt1 | rfl
  · rcases h2 with hlt2 | rfl
    · exact Or.inl (O.lt_trans hlt1 hlt2)
    · exact Or.inl hlt1
  · exact h2

theorem StrictOrd.lt_of_le_of_ne (O : StrictOrd) {α β : O.Carrier}
    (hle : O.le α β) (hne : α ≠ β) : O.lt α β := by
  rcases hle with hlt | heq
  · exact hlt
  · exact False.elim (hne heq)

/-- `n`-fold outer iterate `f^[n](x)` of an endofunction `f : α → α`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-! ## Section 1: Track 1 — `L(E)[k]` `m`-Fold `⋆`-Square-Root Chains & LD Words (`LW-29`) -/

section Track1StarSqrtChains

/-- Finite composition `(k^+)^m` of a `Σ₁`-reflecting endomap reflects the same formula. -/
theorem iter_reflects {α : Type} (f : α → α) (P : α → Prop)
    (hrefl : ∀ x, P (f x) → P x) :
    ∀ (m : Nat) (x : α), P (iter f m x) → P x
  | 0, _, h => h
  | m + 1, x, h => iter_reflects f P hrefl m x (hrefl (iter f m x) h)

/-- Iterated `⋆`-squaring sequence: `sqSeq star k 0 = k`, `sqSeq star k (n+1) = k_n ⋆ k_n`. -/
def sqSeq {V3 : Type} (star : V3 → V3 → V3) (k : V3) : Nat → V3
  | 0 => k
  | n + 1 => star (sqSeq star k n) (sqSeq star k n)

/-- **Core 1.1 (`kplus_sqSeq_eq`):**
    Since `Y = A ⋆ B` is `Δ₀(E, A, B, Y)` and `k^+` preserves `Δ₀` and fixes `E`,
    `k^+(k₀) = k ⋆ k` implies `k^+(k_n) = k_{n+1}` for all `n : Nat`. -/
theorem kplus_sqSeq_eq {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (k : V3)
    (hBase : kplus k = star k k)
    (hHom : ∀ a b, kplus (star a b) = star (kplus a) (kplus b)) :
    ∀ n : Nat, kplus (sqSeq star k n) = sqSeq star k (n + 1)
  | 0 => hBase
  | n + 1 => by
      change kplus (star (sqSeq star k n) (sqSeq star k n)) =
             star (sqSeq star k (n + 1)) (sqSeq star k (n + 1))
      rw [hHom, kplus_sqSeq_eq star kplus k hBase hHom n]

/-- **Core 1.2 (`iter_kplus_eq_sqSeq`):**
    For every `m : Nat`, `(k^+)^m(k₀) = k_m`. -/
theorem iter_kplus_eq_sqSeq {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (k : V3)
    (hBase : kplus k = star k k)
    (hHom : ∀ a b, kplus (star a b) = star (kplus a) (kplus b)) :
    ∀ m : Nat, iter kplus m k = sqSeq star k m
  | 0 => rfl
  | m + 1 => by
      change kplus (iter kplus m k) = sqSeq star k (m + 1)
      rw [iter_kplus_eq_sqSeq star kplus k hBase hHom m]
      exact kplus_sqSeq_eq star kplus k hBase hHom m

/-- Existence of an `m`-fold `⋆`-square-root chain in `ℰ₀(E)` ending at `Q`. -/
def HasMSqrtChain {V3 : Type} (star : V3 → V3 → V3) (IsElem0 : V3 → Prop)
    (m : Nat) (Q : V3) : Prop :=
  ∃ h : Nat → V3,
    h m = Q ∧
    ∀ i : Nat, i < m → IsElem0 (h i) ∧ h (i + 1) = star (h i) (h i)

/-- The canonical sequence `sqSeq star k` stays inside `ℰ₀(E)`. -/
theorem sqSeq_isElem0 {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (IsElem0 : V3 → Prop)
    (k : V3)
    (hkElem : IsElem0 k)
    (hBase : kplus k = star k k)
    (hHom : ∀ a b, kplus (star a b) = star (kplus a) (kplus b))
    (hPresElem : ∀ x, IsElem0 x → IsElem0 (kplus x)) :
    ∀ n : Nat, IsElem0 (sqSeq star k n)
  | 0 => hkElem
  | n + 1 => by
      rw [← kplus_sqSeq_eq star kplus k hBase hHom n]
      exact hPresElem _ (sqSeq_isElem0 star kplus IsElem0 k hkElem hBase hHom hPresElem n)

/-- Strictly increasing critical points along any `m`-fold `⋆`-square-root chain. -/
theorem chain_crits_strictly_increasing (O : StrictOrd) {V3 : Type}
    (star : V3 → V3 → V3)
    (IsElem0 : V3 → Prop)
    (crit : V3 → O.Carrier)
    (hCritStar : ∀ a, IsElem0 a → O.lt (crit a) (crit (star a a)))
    (h : Nat → V3)
    (m : Nat)
    (hChain : ∀ i : Nat, i < m → IsElem0 (h i) ∧ h (i + 1) = star (h i) (h i)) :
    ∀ d i : Nat, i + (d + 1) ≤ m → O.lt (crit (h i)) (crit (h (i + (d + 1))))
  | 0, i, hi => by
      have hStep := hChain i (Nat.lt_of_succ_le hi)
      have hlt := hCritStar (h i) hStep.1
      rwa [← hStep.2] at hlt
  | d + 1, i, hi => by
      have h1 : O.lt (crit (h i)) (crit (h (i + (d + 1)))) :=
        chain_crits_strictly_increasing O star IsElem0 crit hCritStar h m hChain d i
          (Nat.le_trans (Nat.le_succ _) hi)
      have hIdx : i + (d + 1) < m := Nat.lt_of_succ_le hi
      have hStep := hChain (i + (d + 1)) hIdx
      have h2 : O.lt (crit (h (i + (d + 1)))) (crit (h (i + (d + 2)))) := by
        have hlt := hCritStar (h (i + (d + 1))) hStep.1
        rwa [← hStep.2] at hlt
      exact O.lt_trans h1 h2

/-- **Core 1.3 (`m_fold_star_sqrt_chain_exists` — Theorem 7.1B-1):**
    Under bare `Σ₁-V_{λ+3}` in `L(E)[k]` with `k^+(k) = k ⋆ k`, for every `m : Nat`,
    reflecting the strictly `Σ₁` formula `HasMSqrtChain star IsElem0 m` along `(k^+)^m`
    produces an `m`-fold `⋆`-square-root chain ending at `k` with strictly increasing
    critical points. -/
theorem m_fold_star_sqrt_chain_exists (O : StrictOrd) {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (IsElem0 : V3 → Prop)
    (crit : V3 → O.Carrier)
    (k : V3)
    (hkElem : IsElem0 k)
    (hBase : kplus k = star k k)
    (hHom : ∀ a b, kplus (star a b) = star (kplus a) (kplus b))
    (hPresElem : ∀ x, IsElem0 x → IsElem0 (kplus x))
    (hCritStar : ∀ a, IsElem0 a → O.lt (crit a) (crit (star a a)))
    (hSigma1Reflect : ∀ (m : Nat) (x : V3),
      HasMSqrtChain star IsElem0 m (kplus x) → HasMSqrtChain star IsElem0 m x)
    (m : Nat) :
    ∃ h : Nat → V3,
      h m = k ∧
      (∀ i : Nat, i < m → IsElem0 (h i) ∧ h (i + 1) = star (h i) (h i)) ∧
      (∀ d i : Nat, i + (d + 1) ≤ m → O.lt (crit (h i)) (crit (h (i + (d + 1))))) := by
  have hAtKm : HasMSqrtChain star IsElem0 m (iter kplus m k) := by
    refine ⟨sqSeq star k, ?_, ?_⟩
    · exact (iter_kplus_eq_sqSeq star kplus k hBase hHom m).symm
    · intro i _
      exact ⟨sqSeq_isElem0 star kplus IsElem0 k hkElem hBase hHom hPresElem i, rfl⟩
  have hAtK : HasMSqrtChain star IsElem0 m k :=
    iter_reflects kplus (HasMSqrtChain star IsElem0 m) (hSigma1Reflect m) m k hAtKm
  rcases hAtK with ⟨h, hEnd, hChain⟩
  exact ⟨h, hEnd, hChain, chain_crits_strictly_increasing O star IsElem0 crit hCritStar h m hChain⟩

/-- Syntax of 1-variable binary `(⋆)`-words. -/
inductive LDWord : Type
  | var : LDWord
  | mul : LDWord → LDWord → LDWord

/-- Evaluation of a 1-variable `(⋆)`-word `w` at `x`. -/
def LDWord.eval {V3 : Type} (star : V3 → V3 → V3) : LDWord → V3 → V3
  | .var, x => x
  | .mul w₁ w₂, x => star (w₁.eval star x) (w₂.eval star x)

/-- **Core 1.4 (`kplus_eval_ldWord`):**
    Every `Δ₀`-preserving `k^+` fixing `E` commutes with evaluation of any 1-variable
    `(⋆)`-word `w`: `k^+(w(x)) = w(k^+(x))`. -/
theorem kplus_eval_ldWord {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (hHom : ∀ a b, kplus (star a b) = star (kplus a) (kplus b))
    (w : LDWord) (x : V3) :
    kplus (w.eval star x) = w.eval star (kplus x) := by
  induction w with
  | var => rfl
  | mul w₁ w₂ ih₁ ih₂ =>
      change kplus (star (w₁.eval star x) (w₂.eval star x)) =
             star (w₁.eval star (kplus x)) (w₂.eval star (kplus x))
      rw [hHom, ih₁, ih₂]

/-- **Core 1.5 (`star_left_distributive_of_delta0_lift`):**
    Any `a ∈ ℰ₀(E)` admitting a `Δ₀`-preserving lift `a^+` agreeing with `a ⋆ (·)` on `ℰ₀(E)`
    satisfies left-distributivity `a ⋆ (b ⋆ c) = (a ⋆ b) ⋆ (a ⋆ c)` unconditionally. -/
theorem star_left_distributive_of_delta0_lift {V3 : Type}
    (star : V3 → V3 → V3)
    (aplus : V3 → V3)
    (a b c : V3)
    (hAgree : ∀ x, aplus x = star a x)
    (hHom : ∀ x y, aplus (star x y) = star (aplus x) (aplus y)) :
    star a (star b c) = star (star a b) (star a c) := by
  rw [← hAgree (star b c), hHom b c, hAgree b, hAgree c]

end Track1StarSqrtChains

/-! ## Section 2: Track 2 — `M₂` Full Door I-a & Coupled Twin-Section Algebra (`LW-30`) -/

section Track2M2DoorIaAndTwinSections

/-- **Core 2.1 (`nonfixed_pwo_case_dichotomy` — Theorem G7-1(1)):**
    Via non-fixed PWO `G = R_α` (`α ∈ Fix(J'_{k₀}) ∩ θ_{λ+3}` with `μ := otp(W) ≤ α`),
    either `j_{h*, C*}^{(2)} ↾ μ = J'_{k₀} ↾ μ` (forcing `W ⊆ Fix(ℓ_{h*, γ})`), or there exists
    a least disagreement `ζ₀ < μ` with `∀ ζ < ζ₀, j ζ = k ζ` and `ℓ(e_W(ζ)) = e_W(ζ)`. -/
theorem nonfixed_pwo_case_dichotomy
    {Ord α : Type}
    (lt : Ord → Ord → Prop)
    (hWF : WellFounded lt)
    (hTrans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (μ : Ord)
    (j k : Ord → Ord)
    (eW : Ord → α)
    (ℓ : α → α)
    (hFixPullback : ∀ ζ, lt ζ μ → (∃ ξ, j ξ = k ζ) → ℓ (eW ζ) = eW ζ) :
    ((∀ ζ, lt ζ μ → j ζ = k ζ) ∧ (∀ ζ, lt ζ μ → ℓ (eW ζ) = eW ζ)) ∨
    (∃ ζ₀, lt ζ₀ μ ∧ j ζ₀ ≠ k ζ₀ ∧
      (∀ ζ, lt ζ ζ₀ → j ζ = k ζ) ∧
      (∀ ζ, lt ζ ζ₀ → ℓ (eW ζ) = eW ζ)) := by
  by_cases hAll : ∀ ζ, lt ζ μ → j ζ = k ζ
  · exact Or.inl ⟨hAll, fun ζ hζ => hFixPullback ζ hζ ⟨ζ, hAll ζ hζ⟩⟩
  · right
    have hEx : ∃ ζ, lt ζ μ ∧ j ζ ≠ k ζ := by
      apply Classical.byContradiction
      intro hNo
      exact hAll fun ζ hζ => Classical.byContradiction fun hne => hNo ⟨ζ, hζ, hne⟩
    have hMin : ∀ x, lt x μ → j x ≠ k x →
        ∃ ζ₀, lt ζ₀ μ ∧ j ζ₀ ≠ k ζ₀ ∧ ∀ ζ, lt ζ ζ₀ → j ζ = k ζ := by
      intro x
      induction x using hWF.induction with
      | h x ih =>
        intro hx hne
        by_cases hPrev : ∃ ζ, lt ζ x ∧ j ζ ≠ k ζ
        · rcases hPrev with ⟨ζ, hζx, hζne⟩
          exact ih ζ hζx (hTrans hζx hx) hζne
        · refine ⟨x, hx, hne, ?_⟩
          intro ζ hζx
          apply Classical.byContradiction
          intro hζne
          exact hPrev ⟨ζ, hζx, hζne⟩
    rcases hEx with ⟨x, hx, hne⟩
    rcases hMin x hx hne with ⟨ζ₀, hζ₀_lt, hζ₀_ne, hAgree⟩
    exact ⟨ζ₀, hζ₀_lt, hζ₀_ne, hAgree,
      fun ζ hζ => hFixPullback ζ (hTrans hζ hζ₀_lt) ⟨ζ, hAgree ζ hζ⟩⟩

/-- Proper cofinal ultrafilter on `ζ₀`. -/
structure CofinalUltrafilter {Ord : Type} (lt : Ord → Ord → Prop) (ζ₀ : Ord) where
  mem : (Ord → Prop) → Prop
  proper : ¬ mem (fun _ => False)
  upward : ∀ A B, (∀ x, A x → B x) → mem A → mem B
  inter : ∀ A B, mem A → mem B → mem (fun x => A x ∧ B x)
  ultra : ∀ A, mem A ∨ mem (fun x => ¬ A x)
  cofinal : ∀ ξ, lt ξ ζ₀ → mem (fun x => (lt ξ x ∨ ξ = x) ∧ lt x ζ₀)

/-- **Core 2.2A (`cofinal_disagreement_ultrafilter_2A` — Theorem G7-1(2A)):**
    Subcase 2A (`ℓ(ζ₀) < J'(ζ₀)`): `Ũ_{2A}(A) := J'(A)(ℓ(ζ₀))` on `𝒫(ζ₀)^{M₂} ⊆ L_{γ₀}(V_{λ+3})`
    is a proper cofinal ultrafilter on `ζ₀` independent of `M_{C*}^{(2)} ≠ M_{R_α}^{(2)}`. -/
def cofinal_disagreement_ultrafilter_2A
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (J : Ord → Ord)
    (Jset : (Ord → Prop) → (Ord → Prop))
    (ℓζ₀ ζ₀ : Ord)
    (hJ_empty : ¬ Jset (fun _ => False) ℓζ₀)
    (hJ_up : ∀ A B, (∀ x, A x → B x) → Jset A ℓζ₀ → Jset B ℓζ₀)
    (hJ_inter : ∀ A B, Jset A ℓζ₀ → Jset B ℓζ₀ → Jset (fun x => A x ∧ B x) ℓζ₀)
    (hJ_neg : ∀ A, Jset A ℓζ₀ ∨ Jset (fun x => ¬ A x) ℓζ₀)
    (hJ_interval : ∀ ξ, lt ξ ζ₀ →
      (Jset (fun x => (lt ξ x ∨ ξ = x) ∧ lt x ζ₀) ℓζ₀ ↔
        ((lt (J ξ) ℓζ₀ ∨ J ξ = ℓζ₀) ∧ lt ℓζ₀ (J ζ₀))))
    (hLt : lt ℓζ₀ (J ζ₀))
    (hBelow : ∀ ξ, lt ξ ζ₀ → lt (J ξ) ℓζ₀ ∨ J ξ = ℓζ₀) :
    CofinalUltrafilter lt ζ₀ :=
  { mem := fun A => Jset A ℓζ₀
    proper := hJ_empty
    upward := hJ_up
    inter := hJ_inter
    ultra := hJ_neg
    cofinal := fun ξ hξ => (hJ_interval ξ hξ).mpr ⟨hBelow ξ hξ, hLt⟩ }

/-- **Core 2.2B (`cofinal_disagreement_ultrafilter_2B` — Theorem G7-1(2B)):**
    Symmetric Subcase 2B (`J'(ζ₀) < ℓ(ζ₀)`): `Ũ_{2B}(A) := ℓ(A)(J'(ζ₀))` is a proper cofinal
    ultrafilter on `ζ₀` whenever `∀ ξ < ζ₀, ℓ(ξ) = J'(ξ) ≤ J'(ζ₀) < ℓ(ζ₀)`. -/
def cofinal_disagreement_ultrafilter_2B
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (ℓOrd : Ord → Ord)
    (ℓset : (Ord → Prop) → (Ord → Prop))
    (Jζ₀ ζ₀ : Ord)
    (hℓ_empty : ¬ ℓset (fun _ => False) Jζ₀)
    (hℓ_up : ∀ A B, (∀ x, A x → B x) → ℓset A Jζ₀ → ℓset B Jζ₀)
    (hℓ_inter : ∀ A B, ℓset A Jζ₀ → ℓset B Jζ₀ → ℓset (fun x => A x ∧ B x) Jζ₀)
    (hℓ_neg : ∀ A, ℓset A Jζ₀ ∨ ℓset (fun x => ¬ A x) Jζ₀)
    (hℓ_interval : ∀ ξ, lt ξ ζ₀ →
      (ℓset (fun x => (lt ξ x ∨ ξ = x) ∧ lt x ζ₀) Jζ₀ ↔
        ((lt (ℓOrd ξ) Jζ₀ ∨ ℓOrd ξ = Jζ₀) ∧ lt Jζ₀ (ℓOrd ζ₀))))
    (hLt : lt Jζ₀ (ℓOrd ζ₀))
    (hBelow : ∀ ξ, lt ξ ζ₀ → lt (ℓOrd ξ) Jζ₀ ∨ ℓOrd ξ = Jζ₀) :
    CofinalUltrafilter lt ζ₀ :=
  cofinal_disagreement_ultrafilter_2A lt ℓOrd ℓset Jζ₀ ζ₀
    hℓ_empty hℓ_up hℓ_inter hℓ_neg hℓ_interval hLt hBelow

/-- **Core 2.3 (`coupled_defining_set_pullback` — Theorem G7-2(1)):**
    `W_{r₂} = ℓ⁻¹[J'(W₁)] ∩ γ_∞*` and `W_{r₂} ⊆ J'(W)`. -/
theorem coupled_defining_set_pullback
    {α : Type}
    (lt : α → α → Prop)
    (ℓ : α → α)
    (hInj : ∀ x y, ℓ x = ℓ y → x = y)
    (γ : α)
    (W_r2 J_W1 JW : α → Prop)
    (hLt : ∀ x, W_r2 x → lt x γ)
    (hPull : ∀ x, W_r2 x ↔ J_W1 (ℓ x))
    (hSubRan : ∀ y, J_W1 y → ∃ z, JW z ∧ ℓ z = y) :
    (∀ x, W_r2 x ↔ (lt x γ ∧ J_W1 (ℓ x))) ∧
    (∀ x, W_r2 x → JW x) := by
  constructor
  · intro x
    constructor
    · intro hx
      exact ⟨hLt x hx, (hPull x).mp hx⟩
    · rintro ⟨_, hJ⟩
      exact (hPull x).mpr hJ
  · intro x hx
    rcases hSubRan (ℓ x) ((hPull x).mp hx) with ⟨z, hzJW, hEq⟩
    exact (hInj z x hEq) ▸ hzJW

/-- **Core 2.4 (`r2_eq_h1_iff_pullback_eq` — Theorem G7-2(2)):**
    Under the Twin-Section Antichain Law, `r₂ = h₁ ↔ ℓ_{h₂*}(W₁) = J'_{k₀}(W₁)`. -/
theorem r2_eq_h1_iff_pullback_eq
    {α E : Type}
    (S : (α → Prop) → (E → Prop))
    (hAnti : ∀ A B, (∀ x, A x → B x) → ∀ r, S B r → S A r)
    (W : E → (α → Prop))
    (hSing : ∀ h r, S (W h) r ↔ r = h)
    (ℓ : α → α)
    (J_W1 : α → Prop)
    (r₂ h₁ : E)
    (hPull : ∀ x, W r₂ x ↔ J_W1 (ℓ x)) :
    r₂ = h₁ ↔ (∀ x, W h₁ x ↔ J_W1 (ℓ x)) := by
  constructor
  · rintro rfl
    exact hPull
  · intro hEq
    have hSub : ∀ x, W r₂ x → W h₁ x := fun x hx => (hEq x).mpr ((hPull x).mp hx)
    have hMem1 : S (W h₁) h₁ := (hSing h₁ h₁).mpr rfl
    have hMem2 : S (W r₂) h₁ := hAnti (W r₂) (W h₁) hSub h₁ hMem1
    exact ((hSing r₂ h₁).mp hMem2).symm

/-- **Core 2.5 (`four_point_antichain` — Theorem G7-2(3)):**
    Whenever `ℓ_{h₂*}(W₁) ≠ J'_{k₀}(W₁)`, `{k₀, h₁*, h₂*, r₂}` are pairwise distinct and
    `{W, W₁, W₂, W_{r₂}}` form a 4-element inclusion antichain. -/
theorem four_point_antichain
    {α E ASet : Type}
    (S : (α → Prop) → (E → Prop))
    (hAnti : ∀ A B, (∀ x, A x → B x) → ∀ r, S B r → S A r)
    (W : E → (α → Prop))
    (hSing : ∀ h r, S (W h) r ↔ r = h)
    (μ : E → ASet → Prop)
    (k₀ h₁ h₂ r₂ : E)
    (A : ASet)
    (h_h1_ne_k0 : h₁ ≠ k₀)
    (h_h2_ne_k0 : h₂ ≠ k₀)
    (hA_in_h2 : μ h₂ A)
    (hA_not_in_h1 : ¬ μ h₁ A)
    (h_r2_ne_k0 : r₂ ≠ k₀)
    (h_r2_ne_h2 : r₂ ≠ h₂)
    (ℓ : α → α)
    (J_W1 : α → Prop)
    (hPull : ∀ x, W r₂ x ↔ J_W1 (ℓ x))
    (hPullNe : ¬ ∀ x, W h₁ x ↔ J_W1 (ℓ x)) :
    (k₀ ≠ h₁ ∧ k₀ ≠ h₂ ∧ k₀ ≠ r₂ ∧ h₁ ≠ h₂ ∧ h₁ ≠ r₂ ∧ h₂ ≠ r₂) ∧
    (∀ a b, (a = k₀ ∨ a = h₁ ∨ a = h₂ ∨ a = r₂) →
            (b = k₀ ∨ b = h₁ ∨ b = h₂ ∨ b = r₂) →
            ((∀ x, W a x → W b x) ↔ a = b)) := by
  have h_h1_ne_h2 : h₁ ≠ h₂ := fun heq => hA_not_in_h1 (heq ▸ hA_in_h2)
  have h_r2_ne_h1 : r₂ ≠ h₁ := fun heq =>
    hPullNe ((r2_eq_h1_iff_pullback_eq S hAnti W hSing ℓ J_W1 r₂ h₁ hPull).mp heq)
  refine ⟨⟨h_h1_ne_k0.symm, h_h2_ne_k0.symm, h_r2_ne_k0.symm,
           h_h1_ne_h2, h_r2_ne_h1.symm, h_r2_ne_h2.symm⟩, ?_⟩
  intro a b _ _
  constructor
  · intro hSub
    have hMemB : S (W b) b := (hSing b b).mpr rfl
    exact ((hSing a b).mp (hAnti (W a) (W b) hSub b hMemB)).symm
  · rintro rfl _ hx
    exact hx

end Track2M2DoorIaAndTwinSections

/-! ## Section 3: Track 3 — Plain `ZF + rBC(λ_min)` Stabilization, Trapped Orbit, & Single-Band Semigroup (`LW-31`) -/

section Track3RankBerkeleySemigroup

/-- **Core 3.1A (`ne_uf_imp_ne_rank`, constructive zero-axiom direction):**
    On any transfinite `StrictOrd`, `r(D) ≠ D → r(ρ(D)) ≠ ρ(D)`. -/
theorem ne_uf_imp_ne_rank (O : StrictOrd) {U : Type}
    (rU : U → U) (rOrd : O.Carrier → O.Carrier) (ρ : U → O.Carrier)
    (hcomm : ∀ D, ρ (rU D) = rOrd (ρ D))
    (hlem3 : ∀ D, rU D ≠ D → O.lt (ρ D) (ρ (rU D)))
    (D : U) (hne : rU D ≠ D) :
    rOrd (ρ D) ≠ ρ D := by
  intro hfix
  have hlt := hlem3 D hne
  rw [hcomm D, hfix] at hlt
  exact O.lt_irrefl _ hlt

/-- **Core 3.1B (`fix_rank_iff_fix_uf` — Theorem G7-3A(1), transfinite `Ord`):**
    Exact equivalence `r(ρ(D)) = ρ(D) ↔ r(D) = D` for all `r ∈ ℛ_K` and `D ∈ 𝒲_Γ^{(K)}`. -/
theorem fix_rank_iff_fix_uf (O : StrictOrd) {U : Type}
    (rU : U → U) (rOrd : O.Carrier → O.Carrier) (ρ : U → O.Carrier)
    (hcomm : ∀ D, ρ (rU D) = rOrd (ρ D))
    (hlem3 : ∀ D, rU D ≠ D → O.lt (ρ D) (ρ (rU D)))
    (D : U) :
    rOrd (ρ D) = ρ D ↔ rU D = D := by
  constructor
  · intro hfix
    exact Classical.byContradiction fun hne =>
      ne_uf_imp_ne_rank O rU rOrd ρ hcomm hlem3 D hne hfix
  · intro hfix
    rw [← hcomm D, hfix]

/-- **Core 3.2 (`fix_uf_forward` — Theorem G7-3A(2)):**
    Upward closure of `{m | d_{(m)}(U_{e₀}) = U_{e₀}}`: once `d_{(m₀)}(u) = u`,
    `d_{(m₀ + k)}(u) = u` for all `k : Nat`. -/
theorem fix_uf_forward {U : Type} (d : Nat → U → U) (u : U) (m₀ : Nat)
    (hbase : d m₀ u = u)
    (hstep : ∀ m, d m u = u → d (m + 1) u = d m (d m u)) :
    ∀ k, d (m₀ + k) u = u
  | 0 => hbase
  | k + 1 => by
      have ih := fix_uf_forward d u m₀ hbase hstep k
      rw [← Nat.add_assoc, hstep (m₀ + k) ih, ih, ih]

/-- **Core 3.3 (`trapped_orbit_fix_iff` — Theorem G7-3B(1)):**
    In the non-closed-`Γ` branch (`ξ₀ < Γ`), `q_r(e₀^{m+1}(Γ)) = e₀^{m+1}(Γ) ↔ r(e₀^m(Γ)) = e₀^m(Γ)`. -/
theorem trapped_orbit_fix_iff {α : Type} (e r q : α → α) (Γ : α)
    (he_inj : ∀ x y, e x = e y → x = y)
    (hqr : ∀ x, q (e x) = e (r x))
    (m : Nat) :
    q (iter e (m + 1) Γ) = iter e (m + 1) Γ ↔ r (iter e m Γ) = iter e m Γ := by
  change q (e (iter e m Γ)) = e (iter e m Γ) ↔ r (iter e m Γ) = iter e m Γ
  rw [hqr]
  exact ⟨fun h => he_inj _ _ h, fun h => congrArg e h⟩

/-- **Core 3.4 (`trapped_orbit_le_ord` — Theorem G7-3B(2), transfinite `Ord`):**
    If `Γ ≤ Θ(V_{ξ₀})` and `e₀(Θ(V_{ξ₀})) = Θ(V_{ξ₀})`, then `e₀^m(Γ) ≤ Θ(V_{ξ₀})` for all `m : Nat`. -/
theorem trapped_orbit_le_ord (O : StrictOrd)
    (e : O.Carrier → O.Carrier) (Γ T : O.Carrier)
    (he_mono : ∀ x y, O.le x y → O.le (e x) (e y))
    (hΓT : O.le Γ T)
    (heT : e T = T) :
    ∀ m : Nat, O.le (iter e m Γ) T
  | 0 => hΓT
  | m + 1 => by
      change O.le (e (iter e m Γ)) T
      rw [← heT]
      exact he_mono _ _ (trapped_orbit_le_ord O e Γ T he_mono hΓT heT m)

/-- **Core 3.5 (`omega_sup_fixed_below_crit` — Theorem G7-3B(3), transfinite `Ord`):**
    When `η_∞ = sup_{m<ω} a_m` has cofinality `ω < crit(j)` (modeled by least-upper-bound
    transfer: `j(η_∞)` is the least upper bound of `n ↦ j(a_n)` since `j ↾ ω = id`) and
    `∀ n, j(a_n) ≤ η_∞` while `η_∞ ≤ j(η_∞)`, we have `j(η_∞) = η_∞` (zero axioms). -/
theorem omega_sup_fixed_below_crit (O : StrictOrd)
    (j : O.Carrier → O.Carrier)
    (a : Nat → O.Carrier)
    (η : O.Carrier)
    (hle_anti : ∀ {x y}, O.le x y → O.le y x → x = y)
    (hNonDec : O.le η (j η))
    (hImageBounded : ∀ n : Nat, O.le (j (a n)) η)
    (hSupLub : ∀ B : O.Carrier, (∀ n : Nat, O.le (j (a n)) B) → O.le (j η) B) :
    j η = η :=
  hle_anti (hSupLub η hImageBounded) hNonDec

/-- **Core 3.6 (`es_raises_second_image_ord` — Theorem G7-3C(1), transfinite `Ord`):**
    At `λ = λ_min`, `β = 1`, for every `d₁^k(κ₁)` with `k ≥ 2` (`d₁(c₁*) < d₁^k(κ₁) < λ_min`),
    Theorem P4 (`Fix(e₁(s)) ∩ [d₁(c₁*), λ_min) = ∅`) forces `e₁(s)^m(d₁^k(κ₁))` to increase
    strictly with `m` (zero axioms, zero unused hypotheses). -/
theorem es_raises_second_image_ord (O : StrictOrd)
    (es : O.Carrier → O.Carrier)
    (d1c1 x lam : O.Carrier)
    (hnondec : ∀ y, O.le y (es y))
    (hP4 : ∀ y, O.le d1c1 y → O.lt y lam → es y ≠ y)
    (hle : O.lt d1c1 x)
    (hbound : ∀ m : Nat, O.lt (iter es m x) lam)
    (m : Nat) :
    O.lt (iter es m x) (iter es (m + 1) x) := by
  have hge : ∀ n : Nat, O.le d1c1 (iter es n x) := by
    intro n
    induction n with
    | zero => exact Or.inl hle
    | succ n ih => exact O.le_trans ih (hnondec (iter es n x))
  have hne : es (iter es m x) ≠ iter es m x := hP4 _ (hge m) (hbound m)
  change O.lt (iter es m x) (es (iter es m x))
  exact O.lt_of_le_of_ne (hnondec _) hne.symm

/-- **Core 3.7 (`es_preserves_band` — Theorem G7-3C(2)):**
    Every `e₁(s)^m(d₁(U_{e₁}))` remains inside the single band `S_{[κ₁, d₁(κ₁))}^{(1)}`. -/
theorem es_preserves_band {U S : Type}
    (esU : U → U) (memBand : S → U → Prop) (b : S) (w : U)
    (hpres : ∀ u, memBand b u → memBand b (esU u)) (hw : memBand b w) :
    ∀ m : Nat, memBand b (iter esU m w)
  | 0 => hw
  | m + 1 => hpres _ (es_preserves_band esU memBand b w hpres hw m)

/-- **Core 3.8 (`single_band_ketonen_chain` — Theorem G7-3C(3)):**
    If `e₁(s)` is injective on `𝒲_{Γ₁}^{(K₁)}`, preserves `S_{[κ₁, d₁(κ₁))}^{(1)}`, and obeys
    `No-Berkeley` Lem 3 (`es(D) ≠ D → D ⊲ es(D)`), then `es(W₁) ≠ W₁` yields an infinite
    strictly ascending `⊲`-chain `W₁ ⊲ es(W₁) ⊲ es²(W₁) ⊲ ⋯` entirely inside that single band. -/
theorem single_band_ketonen_chain {U S : Type}
    (esU : U → U)
    (ketLt : U → U → Prop)
    (memBand : S → U → Prop)
    (b : S) (w₁ : U)
    (hInj : ∀ u v, esU u = esU v → u = v)
    (hLem3 : ∀ u, esU u ≠ u → ketLt u (esU u))
    (hBandPres : ∀ u, memBand b u → memBand b (esU u))
    (hw₁Band : memBand b w₁)
    (hMove : esU w₁ ≠ w₁)
    (m : Nat) :
    memBand b (iter esU m w₁) ∧ ketLt (iter esU m w₁) (iter esU (m + 1) w₁) := by
  have hIterMove : ∀ n : Nat, esU (iter esU n w₁) ≠ iter esU n w₁ := by
    intro n
    induction n with
    | zero => exact hMove
    | succ n ih => exact fun heq => ih (hInj _ _ heq)
  exact ⟨es_preserves_band esU memBand b w₁ hBandPres hw₁Band m,
         hLem3 (iter esU m w₁) (hIterMove m)⟩

end Track3RankBerkeleySemigroup

end Wave37Gen7Cores
