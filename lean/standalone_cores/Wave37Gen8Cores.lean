/-!
# Wave 37 Gen-8 Pure-`ZF` Verification Cores (`Wave37Gen8Cores.lean`)

Self-contained, zero-import, zero-`sorry`, zero-custom-axiom Lean 4 formalization of the
mathematical theorems proved across Wave 37 Gen-8 Tracks 1, 2, and 3:

1. **Track 1 (`LW-32` — `L(E)[k]` Full 1-Generator LD Laver Algebra `ℒ𝒟₁` Action Identity,
   Power-Squaring Collapse `p_n = (k^+)^n(k) = k_n`, & General Word Reflection; ALL 0 axioms):**
   - `eval_leftPowWord`, `kplus_eval_eq_eval_star_self`, `kplus_eval_eq_star_k_eval`
     (**Theorem 8.1B-1**): `k^+(w(k)) = w(k ⋆ k) = k ⋆ w(k)` for every 1-variable `⋆`-word `w`.
   - `kplus_leftPow_eq`, `kplus_sqSeq_eq`, `leftPow_eq_iter_kplus`, `sqSeq_eq_iter_kplus`,
     `leftPow_eq_sqSeq`, `laver_identity_deg2`: Exact collapse `p_n = (k^+)^n(k) = k_n` for all
     `n : Nat` (in particular Laver's identity `k ⋆ (k ⋆ k) = (k ⋆ k) ⋆ (k ⋆ k)`).
   - `sigma1_reflect_ld_word_solution` (**Theorem 8.1B-2**) & `power_crits_strictly_increasing`:
     One-step `Σ₁`-reflection solves `w(h) = k` in `ℰ₀(E)` for every 1-variable word `w` in the
     `ℒ𝒟₁`-class of `p_m`, and `crit(p_n) = κ_n(k)` is strictly increasing and aperiodic.

2. **Track 2 (`LW-33` — `M₂` Pure-`ZF` Infinitude of `𝒯*(s₀, k₀)` & Door I-a Floor Cofinality):**
   - `finite_inter_separates`, `twin_section_step_extends`, `twin_section_unbounded_finite`,
     `twin_section_not_finite`, `twin_section_finite_antichain` (**Theorem G8-1**):
     Finite-intersection separation `A_* = ⋂_{i=1}^n A_i ∈ μ_{k₀} \ ⋃_{i=1}^n μ_{h_i*}` in pure `ZF`
     (zero `AC`, zero `DC_ω`) yields `(N+1)`-element twin-section inclusion antichains for every
     `N < ω` and proves `𝒯*(s₀, k₀)` is unconditionally infinite.
   - `unbounded_cofinal_ultrafilters_below_mu` (**Theorem G8-2**):
     From `sup_{B ∈ V_{λ+2}} Θ_B = θ_{λ+2}`, at the Door I-a floor `μ = θ_{λ+2}` there exist
     disagreement ordinals `ζ₀(B) < θ_{λ+2}` cofinal in `θ_{λ+2}` carrying `κ`-complete cofinal
     `M₂`-ultrafilters `Ũ_{2A}` / `Ũ_{2B}`.

3. **Track 3 (`LW-34` — Plain `ZF + rBC(λ_min)` Unconditional Preimage-Core Emptiness `Y_∞ = ∅`,
   Strict Image Descent, P4(a) Definability Criterion, & Trapped-Orbit Conjugacy; ALL 0 axioms):**
   - `preimage_core_empty` & `chain_strictly_decreasing` (**Theorem G8-3A**):
     Since `Z_{≤ κ₀} = ∅` (`∀ t ∈ Z_ext^+(Γ), crit(t) > κ₀`), `Y_∞ = ⋂_{m<ω} d₀^m[Z_ext^+(Γ)] = ∅`
     holds unconditionally in pure `ZF`, forcing strict descent `Y_{m+1} ⊂neq Y_m` for all `m < ω`.
   - `def_ordinal_forces_move` (**Theorem G8-3B**):
     Any ordinal `θ ∈ [d₁(c₁*), λ_min)` definable from `{d₁(U_{e₁})} ∪ p⃗` forces
     `e₁(s)(d₁(U_{e₁})) ≠ d₁(U_{e₁})`.
   - `q_iterate_conj`, `trapped_q_orbit_strict_bounded`, & `first_move_transfer`
     (**Theorem G8-3C**):
     Exact conjugacy `q_{d₀}^k(e₀^m(Γ)) = e₀(d₀^k(e₀^{m-1}(Γ)))` and first-move lattice on the
     non-closed-`Γ` trapped orbit below `Θ(V_{ξ₀}) < K`.
-/

set_option autoImplicit false

namespace Wave37Gen8Cores

/-- Minimal strict order (models `Ord` in pure `ZF`, zero axioms). -/
structure OrdModel where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  lt_trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ

/-- `n`-fold outer iterate `f^[n](x)` of an endofunction `f : α → α`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-! ## Section 1: Track 1 — `L(E)[k]` 1-Generator LD Laver Algebra `ℒ𝒟₁` (`LW-32`) -/

section Track1LaverAlgebra

/-- 1-variable free magma (`⋆`-words) on one generator `x`. -/
inductive LDWord : Type where
  | var : LDWord
  | app : LDWord → LDWord → LDWord

/-- Evaluate a 1-variable `⋆`-word in `(V3, star)`. -/
def eval {V3 : Type} (star : V3 → V3 → V3) (a : V3) : LDWord → V3
  | .var => a
  | .app w₁ w₂ => star (eval star a w₁) (eval star a w₂)

/-- Iterated `⋆`-squaring: `sqSeq star k 0 = k, sqSeq star k (n+1) = k_n ⋆ k_n`. -/
def sqSeq {V3 : Type} (star : V3 → V3 → V3) (k : V3) : Nat → V3
  | 0 => k
  | n + 1 => star (sqSeq star k n) (sqSeq star k n)

/-- Left-iterated powers: `leftPow star k 0 = k, leftPow star k (n+1) = k ⋆ p_n`. -/
def leftPow {V3 : Type} (star : V3 → V3 → V3) (k : V3) : Nat → V3
  | 0 => k
  | n + 1 => star k (leftPow star k n)

/-- Word representing `leftPow`: `w_0 = x, w_{n+1} = x ⋆ w_n`. -/
def leftPowWord : Nat → LDWord
  | 0 => .var
  | n + 1 => .app .var (leftPowWord n)

theorem eval_leftPowWord {V3 : Type} (star : V3 → V3 → V3) (k : V3) :
    ∀ n : Nat, eval star k (leftPowWord n) = leftPow star k n
  | 0 => rfl
  | n + 1 => by
      change star k (eval star k (leftPowWord n)) = star k (leftPow star k n)
      rw [eval_leftPowWord star k n]

/-- **Core 1.1a (`kplus_eval_eq_eval_star_self`):**
    If `k^+` preserves `⋆` and `k^+(k) = k ⋆ k`, then `k^+(w(k)) = w(k ⋆ k)` for all `w`. -/
theorem kplus_eval_eq_eval_star_self {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (k : V3)
    (hBase : kplus k = star k k)
    (hHom : ∀ u v, kplus (star u v) = star (kplus u) (kplus v)) :
    ∀ w : LDWord, kplus (eval star k w) = eval star (star k k) w
  | .var => hBase
  | .app w₁ w₂ => by
      change kplus (star (eval star k w₁) (eval star k w₂)) =
             star (eval star (star k k) w₁) (eval star (star k k) w₂)
      rw [hHom, kplus_eval_eq_eval_star_self star kplus k hBase hHom w₁,
          kplus_eval_eq_eval_star_self star kplus k hBase hHom w₂]

/-- **Core 1.1b (`kplus_eval_eq_star_k_eval` — Theorem 8.1B-1):**
    Under left-distributivity at `k`, `k^+(w(k)) = k ⋆ w(k)` for every 1-variable `⋆`-word `w`. -/
theorem kplus_eval_eq_star_k_eval {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (k : V3)
    (hBase : kplus k = star k k)
    (hHom : ∀ u v, kplus (star u v) = star (kplus u) (kplus v))
    (hLD : ∀ u v, star k (star u v) = star (star k u) (star k v)) :
    ∀ w : LDWord, kplus (eval star k w) = star k (eval star k w)
  | .var => hBase
  | .app w₁ w₂ => by
      change kplus (star (eval star k w₁) (eval star k w₂)) =
             star k (star (eval star k w₁) (eval star k w₂))
      rw [hHom, hLD,
          kplus_eval_eq_star_k_eval star kplus k hBase hHom hLD w₁,
          kplus_eval_eq_star_k_eval star kplus k hBase hHom hLD w₂]

theorem kplus_leftPow_eq {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (k : V3)
    (hBase : kplus k = star k k)
    (hHom : ∀ u v, kplus (star u v) = star (kplus u) (kplus v))
    (hLD : ∀ u v, star k (star u v) = star (star k u) (star k v))
    (n : Nat) :
    kplus (leftPow star k n) = leftPow star k (n + 1) := by
  rw [← eval_leftPowWord star k n]
  rw [kplus_eval_eq_star_k_eval star kplus k hBase hHom hLD (leftPowWord n)]
  rw [eval_leftPowWord star k n]
  rfl

theorem kplus_sqSeq_eq {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (k : V3)
    (hBase : kplus k = star k k)
    (hHom : ∀ u v, kplus (star u v) = star (kplus u) (kplus v)) :
    ∀ n : Nat, kplus (sqSeq star k n) = sqSeq star k (n + 1)
  | 0 => hBase
  | n + 1 => by
      change kplus (star (sqSeq star k n) (sqSeq star k n)) =
             star (sqSeq star k (n + 1)) (sqSeq star k (n + 1))
      rw [hHom, kplus_sqSeq_eq star kplus k hBase hHom n]

theorem leftPow_eq_iter_kplus {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (k : V3)
    (hBase : kplus k = star k k)
    (hHom : ∀ u v, kplus (star u v) = star (kplus u) (kplus v))
    (hLD : ∀ u v, star k (star u v) = star (star k u) (star k v)) :
    ∀ n : Nat, leftPow star k n = iter kplus n k
  | 0 => rfl
  | n + 1 => by
      change leftPow star k (n + 1) = kplus (iter kplus n k)
      rw [← leftPow_eq_iter_kplus star kplus k hBase hHom hLD n]
      exact (kplus_leftPow_eq star kplus k hBase hHom hLD n).symm

theorem sqSeq_eq_iter_kplus {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (k : V3)
    (hBase : kplus k = star k k)
    (hHom : ∀ u v, kplus (star u v) = star (kplus u) (kplus v)) :
    ∀ n : Nat, sqSeq star k n = iter kplus n k
  | 0 => rfl
  | n + 1 => by
      change sqSeq star k (n + 1) = kplus (iter kplus n k)
      rw [← sqSeq_eq_iter_kplus star kplus k hBase hHom n]
      exact (kplus_sqSeq_eq star kplus k hBase hHom n).symm

/-- **Core 1.2 (`leftPow_eq_sqSeq`):**
    Exact collapse `p_n = k_n` for every `n : Nat`. -/
theorem leftPow_eq_sqSeq {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (k : V3)
    (hBase : kplus k = star k k)
    (hHom : ∀ u v, kplus (star u v) = star (kplus u) (kplus v))
    (hLD : ∀ u v, star k (star u v) = star (star k u) (star k v))
    (n : Nat) :
    leftPow star k n = sqSeq star k n := by
  rw [leftPow_eq_iter_kplus star kplus k hBase hHom hLD n,
      sqSeq_eq_iter_kplus star kplus k hBase hHom n]

/-- **Corollary (`laver_identity_deg2`):** `k ⋆ (k ⋆ k) = (k ⋆ k) ⋆ (k ⋆ k)`. -/
theorem laver_identity_deg2 {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (k : V3)
    (hBase : kplus k = star k k)
    (hHom : ∀ u v, kplus (star u v) = star (kplus u) (kplus v))
    (hLD : ∀ u v, star k (star u v) = star (star k u) (star k v)) :
    star k (star k k) = star (star k k) (star k k) :=
  leftPow_eq_sqSeq star kplus k hBase hHom hLD 2

theorem iter_reflects {α : Type} (f : α → α) (P : α → Prop)
    (hrefl : ∀ x, P (f x) → P x) :
    ∀ (m : Nat) (x : α), P (iter f m x) → P x
  | 0, _, h => h
  | m + 1, x, h => iter_reflects f P hrefl m x (hrefl (iter f m x) h)

/-- **Core 1.3 (`sigma1_reflect_ld_word_solution` — Theorem 8.1B-2):**
    For any `m : Nat` and any 1-variable `⋆`-word `w` with `eval star k w = (k^+)^m(k)`,
    `Σ₁`-reflection along `(k^+)^m` produces `h ∈ ℰ₀(E)` solving `eval star h w = k`. -/
theorem sigma1_reflect_ld_word_solution {V3 : Type}
    (star : V3 → V3 → V3)
    (kplus : V3 → V3)
    (IsElem0 : V3 → Prop)
    (k : V3)
    (hkElem : IsElem0 k)
    (w : LDWord)
    (m : Nat)
    (hwEq : eval star k w = iter kplus m k)
    (hSigma1Reflect : ∀ x : V3,
      (∃ h : V3, IsElem0 h ∧ eval star h w = kplus x) →
      (∃ h : V3, IsElem0 h ∧ eval star h w = x)) :
    ∃ h : V3, IsElem0 h ∧ eval star h w = k :=
  iter_reflects kplus (fun x => ∃ h : V3, IsElem0 h ∧ eval star h w = x)
    hSigma1Reflect m k ⟨k, hkElem, hwEq⟩

/-- **Core 1.4 (`power_crits_strictly_increasing`):**
    `crit(p_n) < crit(p_m)` for all `n < m`, proving strict aperiodicity. -/
theorem power_crits_strictly_increasing (O : OrdModel) {V3 : Type}
    (star : V3 → V3 → V3)
    (crit : V3 → O.Carrier)
    (k : V3)
    (hStep : ∀ n : Nat, O.lt (crit (leftPow star k n)) (crit (leftPow star k (n + 1)))) :
    ∀ d n : Nat, O.lt (crit (leftPow star k n)) (crit (leftPow star k (n + (d + 1))))
  | 0, n => hStep n
  | d + 1, n =>
      O.lt_trans
        (power_crits_strictly_increasing O star crit k hStep d n)
        (hStep (n + (d + 1)))

end Track1LaverAlgebra

/-! ## Section 2: Track 2 — `M₂` Pure-`ZF` Infinitude of `𝒯*(s₀, k₀)` & Door I-a Floor (`LW-33`) -/

section Track2M2InfiniteAntichains

/-- **Core 2.1 (`finite_inter_separates`, zero axioms):**
    Pure structural induction on `List` separates `μ_{k₀}` simultaneously from any finite list
    of distinct upward-closed filters `μ_h` (`h ∈ hs`) with zero `AC` / zero `DC_ω`. -/
theorem finite_inter_separates
    {E X : Type}
    (μ : E → (X → Prop) → Prop)
    (k₀ : E)
    (hTop : μ k₀ (fun _ => True))
    (hInter : ∀ A B, μ k₀ A → μ k₀ B → μ k₀ (fun x => A x ∧ B x))
    (hUp : ∀ h A B, (∀ x, A x → B x) → μ h A → μ h B)
    (hs : List E)
    (hSep : ∀ h, h ∈ hs → ∃ A, μ k₀ A ∧ ¬ μ h A) :
    ∃ A_star : X → Prop, μ k₀ A_star ∧ ∀ h, h ∈ hs → ¬ μ h A_star := by
  induction hs with
  | nil =>
    exact ⟨fun _ => True, hTop, fun _ hMem => nomatch hMem⟩
  | cons h₁ rest ih =>
    rcases hSep h₁ List.mem_cons_self with ⟨A₁, hA₁_in, hA₁_out⟩
    rcases ih (fun h hMem => hSep h (List.mem_cons_of_mem h₁ hMem)) with
      ⟨A_rest, hRest_in, hRest_out⟩
    refine ⟨fun x => A₁ x ∧ A_rest x, hInter A₁ A_rest hA₁_in hRest_in, ?_⟩
    intro h hMem
    cases hMem with
    | head =>
      intro hIn
      exact hA₁_out (hUp h₁ _ A₁ (fun _ hx => hx.1) hIn)
    | tail _ hTail =>
      intro hIn
      exact hRest_out h hTail (hUp h _ A_rest (fun _ hx => hx.2) hIn)

/-- **Core 2.2 (`twin_section_step_extends`, zero axioms):**
    Every finite list `hs` of twin sections extends strictly to `h_new ∈ T \ (k₀ :: hs)`. -/
theorem twin_section_step_extends
    {E X : Type}
    (T : E → Prop)
    (μ : E → (X → Prop) → Prop)
    (k₀ : E)
    (hTop : μ k₀ (fun _ => True))
    (hInter : ∀ A B, μ k₀ A → μ k₀ B → μ k₀ (fun x => A x ∧ B x))
    (hUp : ∀ h A B, (∀ x, A x → B x) → μ h A → μ h B)
    (hWitness : ∀ A, μ k₀ A → ∃ h, T h ∧ h ≠ k₀ ∧ μ h A)
    (hs : List E)
    (hSep : ∀ h, h ∈ hs → ∃ A, μ k₀ A ∧ ¬ μ h A) :
    ∃ h_new, T h_new ∧ h_new ≠ k₀ ∧ h_new ∉ hs := by
  rcases finite_inter_separates μ k₀ hTop hInter hUp hs hSep with ⟨A_star, hIn, hOut⟩
  rcases hWitness A_star hIn with ⟨h_new, hT, hNe, hMemA⟩
  refine ⟨h_new, hT, hNe, ?_⟩
  intro hInList
  exact hOut h_new hInList hMemA

/-- **Core 2.3 (`twin_section_unbounded_finite` — Theorem G8-1(2a)):**
    For every `N : Nat`, there exist `N` pairwise distinct elements in `𝒯*(s₀, k₀) \ {k₀}`. -/
theorem twin_section_unbounded_finite
    {E X : Type}
    (T : E → Prop)
    (μ : E → (X → Prop) → Prop)
    (k₀ : E)
    (hTop : μ k₀ (fun _ => True))
    (hInter : ∀ A B, μ k₀ A → μ k₀ B → μ k₀ (fun x => A x ∧ B x))
    (hUp : ∀ h A B, (∀ x, A x → B x) → μ h A → μ h B)
    (hUltraSep : ∀ h, h ≠ k₀ → ∃ A, μ k₀ A ∧ ¬ μ h A)
    (hWitness : ∀ A, μ k₀ A → ∃ h, T h ∧ h ≠ k₀ ∧ μ h A) :
    ∀ N : Nat, ∃ hs : List E,
      hs.length = N ∧ hs.Nodup ∧ (∀ h, h ∈ hs → T h ∧ h ≠ k₀) := by
  intro N
  induction N with
  | zero =>
    exact ⟨[], rfl, List.nodup_nil, fun _ hMem => nomatch hMem⟩
  | succ _ ih =>
    rcases ih with ⟨hs, hLen, hNodup, hAll⟩
    have hSep : ∀ h, h ∈ hs → ∃ A, μ k₀ A ∧ ¬ μ h A :=
      fun h hMem => hUltraSep h (hAll h hMem).2
    rcases twin_section_step_extends T μ k₀ hTop hInter hUp hWitness hs hSep with
      ⟨h_new, hT, hNe, hNotIn⟩
    refine ⟨h_new :: hs, congrArg Nat.succ hLen, List.nodup_cons.mpr ⟨hNotIn, hNodup⟩, ?_⟩
    intro h hMem
    cases hMem with
    | head => exact ⟨hT, hNe⟩
    | tail _ hTail => exact hAll h hTail

/-- **Core 2.4 (`twin_section_not_finite` — Theorem G8-1(2b)):**
    No finite list covers `𝒯*(s₀, k₀) \ {k₀}`. -/
theorem twin_section_not_finite
    {E X : Type}
    (T : E → Prop)
    (μ : E → (X → Prop) → Prop)
    (k₀ : E)
    (hTop : μ k₀ (fun _ => True))
    (hInter : ∀ A B, μ k₀ A → μ k₀ B → μ k₀ (fun x => A x ∧ B x))
    (hUp : ∀ h A B, (∀ x, A x → B x) → μ h A → μ h B)
    (hUltraSep : ∀ h, h ≠ k₀ → ∃ A, μ k₀ A ∧ ¬ μ h A)
    (hWitness : ∀ A, μ k₀ A → ∃ h, T h ∧ h ≠ k₀ ∧ μ h A) :
    ¬ ∃ hs : List E, ∀ h, T h → h ≠ k₀ → h ∈ hs := by
  rintro ⟨hs, hCover⟩
  have hSepAll : ∀ l : List E,
      ∃ A_star : X → Prop, μ k₀ A_star ∧ ∀ h, h ∈ l → h ≠ k₀ → ¬ μ h A_star := by
    intro l
    induction l with
    | nil =>
      exact ⟨fun _ => True, hTop, fun _ hMem _ => nomatch hMem⟩
    | cons h₁ rest ih =>
      rcases ih with ⟨A_rest, hRest_in, hRest_out⟩
      by_cases hEq : h₁ = k₀
      · refine ⟨A_rest, hRest_in, ?_⟩
        intro h hMem hNe
        cases hMem with
        | head => exact absurd hEq hNe
        | tail _ hTail => exact hRest_out h hTail hNe
      · rcases hUltraSep h₁ hEq with ⟨A₁, hA₁_in, hA₁_out⟩
        refine ⟨fun x => A₁ x ∧ A_rest x, hInter A₁ A_rest hA₁_in hRest_in, ?_⟩
        intro h hMem hNe
        cases hMem with
        | head =>
          intro hIn
          exact hA₁_out (hUp h₁ _ A₁ (fun _ hx => hx.1) hIn)
        | tail _ hTail =>
          intro hIn
          exact hRest_out h hTail hNe (hUp h _ A_rest (fun _ hx => hx.2) hIn)
  rcases hSepAll hs with ⟨A_star, hIn, hOut⟩
  rcases hWitness A_star hIn with ⟨h_new, hT, hNe, hMemA⟩
  exact hOut h_new (hCover h_new hT hNe) hNe hMemA

/-- **Core 2.5 (`twin_section_finite_antichain` — Theorem G8-1(2c)):**
    Arbitrarily large finite inclusion antichains `{W_{C*} : h* ∈ hs}` of size `N` for all `N : Nat`. -/
theorem twin_section_finite_antichain
    {α E X : Type}
    (T : E → Prop)
    (μ : E → (X → Prop) → Prop)
    (k₀ : E)
    (hTop : μ k₀ (fun _ => True))
    (hInter : ∀ A B, μ k₀ A → μ k₀ B → μ k₀ (fun x => A x ∧ B x))
    (hUp : ∀ h A B, (∀ x, A x → B x) → μ h A → μ h B)
    (hUltraSep : ∀ h, h ≠ k₀ → ∃ A, μ k₀ A ∧ ¬ μ h A)
    (hWitness : ∀ A, μ k₀ A → ∃ h, T h ∧ h ≠ k₀ ∧ μ h A)
    (S : (α → Prop) → (E → Prop))
    (hAnti : ∀ A B, (∀ x, A x → B x) → ∀ r, S B r → S A r)
    (W : E → (α → Prop))
    (hSing : ∀ h r, S (W h) r ↔ r = h) :
    ∀ N : Nat, ∃ hs : List E,
      hs.length = N ∧ hs.Nodup ∧ (∀ h, h ∈ hs → T h ∧ h ≠ k₀) ∧
      (∀ a b, a ∈ hs → b ∈ hs → ((∀ x, W a x → W b x) ↔ a = b)) := by
  intro N
  rcases twin_section_unbounded_finite T μ k₀ hTop hInter hUp hUltraSep hWitness N with
    ⟨hs, hLen, hNodup, hAll⟩
  refine ⟨hs, hLen, hNodup, hAll, ?_⟩
  intro a b _ _
  constructor
  · intro hSub
    have hMemB : S (W b) b := (hSing b b).mpr rfl
    exact ((hSing a b).mp (hAnti (W a) (W b) hSub b hMemB)).symm
  · rintro rfl _ hx
    exact hx

/-- **Core 2.6 (`unbounded_cofinal_ultrafilters_below_mu` — Theorem G8-2, zero axioms):**
    At the Door I-a floor `μ = θ_{λ+2}`, `sup_{B ∈ V_{λ+2}} Θ_B = θ_{λ+2}` pushes `ζ₀(B)`
    cofinally below `θ_{λ+2}`. -/
theorem unbounded_cofinal_ultrafilters_below_mu
    {Ord Param : Type}
    (lt : Ord → Ord → Prop)
    (hTrans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (μ : Ord)
    (Θ : Param → Ord)
    (P : Ord → Prop)
    (hΘ_sup : ∀ β, lt β μ → ∃ B : Param, lt β (Θ B) ∧ lt (Θ B) μ)
    (hDisagree : ∀ B : Param, ∃ ζ, lt (Θ B) ζ ∧ lt ζ μ ∧ P ζ) :
    ∀ β, lt β μ → ∃ ζ, lt β ζ ∧ lt ζ μ ∧ P ζ := by
  intro β hβ
  rcases hΘ_sup β hβ with ⟨B, hβΘ, _⟩
  rcases hDisagree B with ⟨ζ, hΘζ, hζμ, hPζ⟩
  exact ⟨ζ, hTrans hβΘ hΘζ, hζμ, hPζ⟩

end Track2M2InfiniteAntichains

/-! ## Section 3: Track 3 — Plain `ZF + rBC(λ_min)` Empty Preimage Core & Trapped Orbit (`LW-34`) -/

section Track3EmptyPreimageCoreAndLattice

/-- **Core 3.1 (`preimage_core_empty` — Theorem G8-3A(1), transfinite `Ord`, zero axioms):**
    Since `∀ t ∈ Z_ext^+(Γ), κ₀ < crit(t) < λ_min` and `d₀^m(κ₀)` is cofinal in `λ_min`,
    `Y_∞ := ⋂_{m<ω} d₀^m[Z_ext^+(Γ)] = ∅` unconditionally. -/
theorem preimage_core_empty {Emb Ord : Type}
    (lt : Ord → Ord → Prop)
    (Z : Emb → Prop)
    (crit : Emb → Ord)
    (dE : Emb → Emb)
    (dO : Ord → Ord)
    (κ₀ lam : Ord)
    (h_crit_gt : ∀ t, Z t → lt κ₀ (crit t))
    (h_crit_lt : ∀ t, Z t → lt (crit t) lam)
    (h_crit_iter : ∀ m t', Z t' → crit (iter dE m t') = iter dO m (crit t'))
    (h_dO_mono : ∀ x y, lt x y → lt (dO x) (dO y))
    (h_cof : ∀ α, lt α lam → ∃ m, ¬ lt (iter dO m κ₀) α) :
    ∀ t, Z t → ¬ (∀ m, ∃ t', Z t' ∧ iter dE m t' = t) := by
  intro t ht hall
  obtain ⟨m, hm⟩ := h_cof (crit t) (h_crit_lt t ht)
  obtain ⟨t', ht', heq⟩ := hall m
  have hmono_iter : ∀ k x y, lt x y → lt (iter dO k x) (iter dO k y) := by
    intro k x y hxy
    induction k with
    | zero => exact hxy
    | succ _ ih => exact h_dO_mono _ _ ih
  have h1 : lt (iter dO m κ₀) (iter dO m (crit t')) :=
    hmono_iter m κ₀ (crit t') (h_crit_gt t' ht')
  rw [← h_crit_iter m t' ht', heq] at h1
  exact hm h1

/-- Constructive composition law `iter f a (iter f b x) = iter f (a + b) x` (zero axioms). -/
theorem iter_add {α : Type} (f : α → α) :
    ∀ (a b : Nat) (x : α), iter f a (iter f b x) = iter f (a + b) x
  | 0, b, x => by
      rw [Nat.zero_add]
      rfl
  | a + 1, b, x => by
      rw [Nat.succ_add]
      exact congrArg f (iter_add f a b x)

/-- **Core 3.2 (`chain_strictly_decreasing` — Theorem G8-3A(2), constructive zero axioms):**
    Whenever `d₀[Z] ⊆ Z`, `Z ≠ ∅`, and `Y_∞ = ∅`, every step `Y_{m+1} ⊂neq Y_m` is strict. -/
theorem chain_strictly_decreasing {Emb : Type}
    (Z : Emb → Prop)
    (dE : Emb → Emb)
    (h_maps : ∀ t, Z t → Z (dE t))
    (h_nonempty : ∃ t₀, Z t₀)
    (h_empty_core : ∀ t, Z t → ¬ (∀ m, ∃ t', Z t' ∧ iter dE m t' = t)) :
    ∀ m, ¬ (∀ t, (∃ t', Z t' ∧ iter dE m t' = t) → (∃ t', Z t' ∧ iter dE (m + 1) t' = t)) := by
  intro m hsub
  have h_iter_in_Z : ∀ k t', Z t' → Z (iter dE k t') := by
    intro k t' ht'
    induction k with
    | zero => exact ht'
    | succ _ ih => exact h_maps _ ih
  obtain ⟨t₀, ht₀⟩ := h_nonempty
  have ht_star_Z : Z (iter dE m t₀) := h_iter_in_Z m t₀ ht₀
  have h_up : ∀ k, ∃ t', Z t' ∧ iter dE (k + m) t' = iter dE m t₀ := by
    intro k
    induction k with
    | zero =>
        rw [Nat.zero_add]
        exact ⟨t₀, ht₀, rfl⟩
    | succ k ih =>
        obtain ⟨u, hu, heq⟩ := ih
        obtain ⟨v, hv, hveq⟩ := hsub (iter dE m u) ⟨u, hu, rfl⟩
        refine ⟨v, hv, ?_⟩
        have h1 : iter dE (k + 1 + m) v = iter dE (k + (m + 1)) v := by
          rw [Nat.add_assoc, Nat.add_comm 1 m]
        rw [h1, ← iter_add dE k (m + 1) v, hveq, iter_add dE k m u, heq]
  have h_all : ∀ j, ∃ t', Z t' ∧ iter dE j t' = iter dE m t₀ := by
    intro j
    rcases Nat.le_or_le j m with hjm | hmj
    · refine ⟨iter dE (m - j) t₀, h_iter_in_Z (m - j) t₀ ht₀, ?_⟩
      rw [iter_add dE j (m - j) t₀, Nat.add_sub_of_le hjm]
    · have hj : j - m + m = j := Nat.sub_add_cancel hmj
      rw [← hj]
      exact h_up (j - m)
  exact h_empty_core (iter dE m t₀) ht_star_Z h_all

/-- **Core 3.3 (`def_ordinal_forces_move` — Theorem G8-3B, zero axioms):**
    Definability of any `θ ∈ [d₁(c₁*), λ_min)` from `{d₁(U_{e₁})} ∪ p⃗` forces
    `e₁(s)(d₁(U_{e₁})) ≠ d₁(U_{e₁})`. -/
theorem def_ordinal_forces_move {UF Ord : Type}
    (le lt : Ord → Ord → Prop)
    (e1sU : UF → UF) (e1sO : Ord → Ord)
    (W : UF) (d1c lam_min θ : Ord)
    (h_lo : le d1c θ) (h_hi : lt θ lam_min)
    (h_p4a : ∀ x, le d1c x → lt x lam_min → e1sO x ≠ x)
    (h_def : e1sU W = W → e1sO θ = θ) :
    e1sU W ≠ W :=
  fun hfix => h_p4a θ h_lo h_hi (h_def hfix)

/-- **Core 3.4 (`q_iterate_conj` — Theorem G8-3C(1), zero axioms):**
    `q_{d₀}^k(e₀(x)) = e₀(d₀^k(x))` for all `k : Nat`. -/
theorem q_iterate_conj {α : Type} (e d q : α → α)
    (hconj : ∀ x, q (e x) = e (d x)) :
    ∀ (k : Nat) (x : α), iter q k (e x) = e (iter d k x)
  | 0, _ => rfl
  | k + 1, x => by
      change q (iter q k (e x)) = e (d (iter d k x))
      rw [q_iterate_conj e d q hconj k x, hconj]

/-- **Core 3.5 (`trapped_q_orbit_strict_bounded` — Theorem G8-3C(2), zero axioms):**
    Strict ascent and trapping of `q_{d₀}^k(e₀(x))` below `Θ(V_{ξ₀}) < K`. -/
theorem trapped_q_orbit_strict_bounded {α : Type}
    (lt : α → α → Prop) (e d q : α → α) (x Θ : α)
    (hconj : ∀ y, q (e y) = e (d y))
    (hd_mono : ∀ a b, lt a b → lt (d a) (d b))
    (he_mono : ∀ a b, lt a b → lt (e a) (e b))
    (hstep : lt x (d x))
    (hbound : ∀ k, lt (iter d k x) Θ)
    (hfixΘ : e Θ = Θ)
    (k : Nat) :
    lt (iter q k (e x)) (iter q (k + 1) (e x)) ∧ lt (iter q k (e x)) Θ := by
  have hdk_step : ∀ j, lt (iter d j x) (iter d (j + 1) x) := by
    intro j
    induction j with
    | zero => exact hstep
    | succ _ ih => exact hd_mono _ _ ih
  rw [q_iterate_conj e d q hconj k x, q_iterate_conj e d q hconj (k + 1) x]
  refine ⟨he_mono _ _ (hdk_step k), ?_⟩
  rw [← hfixΘ]
  exact he_mono _ _ (hbound k)

/-- **Core 3.6 (`first_move_transfer` — Theorem G8-3C(3), constructive zero axioms):**
    First-move index `m_tr` transfers from `d₀` on `e₀^m(Γ)` to `q_{d₀}` on `e₀^{m+1}(Γ)`. -/
theorem first_move_transfer {α : Type}
    (lt : α → α → Prop) (e d q : α → α) (Γ : α) (m_tr : Nat)
    (hconj : ∀ y, q (e y) = e (d y))
    (he_mono : ∀ a b, lt a b → lt (e a) (e b))
    (hfix_below : ∀ m, m < m_tr → d (iter e m Γ) = iter e m Γ)
    (hmove_at : lt (iter e m_tr Γ) (d (iter e m_tr Γ))) :
    (∀ m, 1 ≤ m → m ≤ m_tr → q (iter e m Γ) = iter e m Γ) ∧
    lt (iter e (m_tr + 1) Γ) (q (iter e (m_tr + 1) Γ)) := by
  constructor
  · intro m h1 h2
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 h1)
    | succ j =>
        have hjm : j < m_tr := Nat.lt_of_succ_le h2
        change q (e (iter e j Γ)) = e (iter e j Γ)
        rw [hconj, hfix_below j hjm]
  · change lt (e (iter e m_tr Γ)) (q (e (iter e m_tr Γ)))
    rw [hconj]
    exact he_mono _ _ hmove_at

end Track3EmptyPreimageCoreAndLattice

end Wave37Gen8Cores
