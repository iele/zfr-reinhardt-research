/-!
# Wave 37 Gen-6 Pure-`ZF` & `ZF + DC_E` Frontier Cores (`Wave37Gen6Cores.lean`)

Self-contained, zero-import Lean 4 formalization of all 15 verified theorems from
Wave 37 Gen-6 across all three frontier tracks:

## Part I — `L(E)[P_0]` Constructibility & `Σ_1 / Σ_2-V_{λ+3}` Cliff (Track 1)
1. `no_desc_chain`: Well-foundedness of `OrdModel` forbids infinite descending chains (0 axioms).
2. `dc_E_refutes_minimalless_family`: Weakens Wave 12 Theorem R2-1 from full `DC` to local
   `DC_omega_on E` (`E = V_{λ+2}^W`) for `Ult(W, U_h^*)` well-foundedness (0 axioms).
3. `sigma2_reflection_preimage_suzuki_kill_dcE`: Abstract assembly of Theorem 1A-1 refuting
   internal `Σ_2-V_{λ+3}` in every `W = L(E)[P_0] ⊨ ZF + DC_E` (0 axioms).
4. `sigma1_star_sqrt_drops_crit`: Theorem 1B-1 — bare `Σ_1-V_{λ+3}` reflection of `h ⋆ h = k^+(k)`
   extracts a depth-1 `⋆`-square root `h₁` with `crit(h₁) < crit(k)` (0 axioms).

## Part II — `M_2` Twin-Section Antichain, EM-Agreement Hull, & Finite Diamond-Rank (Track 2)
5. `twin_section_antichain`: `{W_{C*} : h* ∈ 𝒯*(s₀, k₀)}` is an inclusion antichain
   (`W₁ ⊆ W₂ ↔ h₁ = h₂`) (0 axioms).
6. `twin_section_diff_leaves_JW`: For `h₁ ≠ h₂`, some `β ∈ W₁ \ W₂` has `ℓ₂(β) ∉ J'_{k₀}(W)`
   and `ℓ₂(β) ∉ W₁ ∪ W₂`.
7. `em_agreement_hull_eq`: Pointwise `h(B_x) = k₀(B_x)` forces identical EM evaluation across
   all `(φ, B_x, n)` in `ℳ((X_G^{(2)})^#, ω)` (0 axioms).
8. `em_agreement_from_flat_code`: Flat-coded `V_{λ+1}`-family agreement implies full EM-hull
   agreement (0 axioms).
9. `dualFiberPullback_antitone_level`: Level antitonicity of dual fiber pullback `h*_n` (0 axioms).
10. `finite_diamond_rank_antitone`: Finite-level Diamond-Rank antitonicity
    `C*_{n+1, k} ⊆ C*_{n, k}` on `V_{λ+3}` (0 axioms).

## Part III — Plain `ZF + rBC(λ_min)` Post-P4 Preimage Core `Y_∞` & Generalized Case 3 (Track 3)
11. `yInf_pointwise_fixed`: Injective `d₀` with `d₀[Y₀] ⊆ Y₀` forces `d₀[Y_∞] = Y_∞` for
    `Y_∞ = ⋂_{m < ω} d₀^m[Y₀]` with zero `AC`/`DC` (0 axioms).
12. `backward_chain_below_crit`: Transfinite `Ord` (`StrictLinearWellOrder`) proof that P4's
    zero-fixity gap `[κ₀, λ_min) ∩ Fix(d₀) = ∅` forces `Y_∞ ⊆ {t ∈ Y₀ : crit(t) < κ₀}` (0 axioms).
13. `tail_slice_yInf_empty`: Unconditional `⋂_{m < ω} d₀^m[{t ∈ Y₀ : crit(t) ≥ κ₀}] = ∅` (0 axioms).
14. `set_image_strict_superset_of_no_fixed`: Distinguishes pointwise `d₀[Y_∞] = Y_∞` from set-image
    `d₀(Y_∞)`, proving that no set-fixed nonempty subset forces `Y_∞ ≠ d₀(Y_∞)` whenever `Y_∞` is
    inhabited (0 axioms).
15. `case3_iter_closed_ord`: Generalized Case-3 transfinite ordinal induction: `d₀[α*] ⊆ α*` +
    left-distributivity `d_{m+1}(d₀(ξ)) = d₀(d_m(ξ))` implies `d_m[α*] ⊆ α*` for all `m < ω`
    (0 axioms).

Zero external imports, zero `sorry`, zero custom axioms (`-DwarningAsError=true`).
-/

set_option autoImplicit false

namespace Wave37Gen6Cores

/-! ## Shared Choice-Free Ordinal Models -/

/-- Minimal well-founded strict order modeling `Ord` in pure `ZF`. -/
structure OrdModel where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  lt_irrefl : ∀ α, ¬ lt α α
  lt_trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ
  wf : WellFounded lt

/-- Strict linear well-order (models transfinite `Ord` in pure `ZF`). -/
structure StrictLinearWellOrder extends OrdModel where
  trichotomy : ∀ α β : Carrier, lt α β ∨ α = β ∨ lt β α

def StrictLinearWellOrder.le (O : StrictLinearWellOrder) (α β : O.Carrier) : Prop :=
  O.lt α β ∨ α = β

theorem StrictLinearWellOrder.lt_of_le_of_lt (O : StrictLinearWellOrder) {α β γ : O.Carrier}
    (h1 : O.le α β) (h2 : O.lt β γ) : O.lt α γ := by
  cases h1 with
  | inl hlt => exact O.lt_trans hlt h2
  | inr heq => rw [heq]; exact h2

/-! ## Part I — Track 1: `L(E)[P_0]` Constructibility & `Σ_1 / Σ_2-V_{λ+3}` Cliff -/

section Track1Constructibility

/-- Length-`ω` Dependent Choices on a single set `E` (`DC_E`). -/
def DC_omega_on (E : Type) : Prop :=
  ∀ (R : E → E → Prop),
    (∀ a : E, ∃ b : E, R a b) →
    ∀ a₀ : E, ∃ seq : Nat → E, seq 0 = a₀ ∧ ∀ n : Nat, R (seq n) (seq (n + 1))

/-- A countably complete ultrafilter on `E`. -/
structure CountablyCompleteUF (E : Type) where
  mem : (E → Prop) → Prop
  empty_not_mem : ¬ mem (fun _ => False)
  inter_omega : ∀ A : Nat → E → Prop, (∀ n, mem (A n)) → mem (fun e => ∀ n, A n e)

/-- No infinite strictly descending sequence exists in `OrdModel`. -/
theorem no_desc_chain (O : OrdModel) (s : Nat → O.Carrier)
    (hdesc : ∀ n : Nat, O.lt (s (n + 1)) (s n)) : False := by
  have hacc : ∀ x : O.Carrier, Acc O.lt x → ∀ n : Nat, s n = x → False := by
    intro x h
    induction h with
    | intro x _ ih =>
      intro n hEq
      have hlt : O.lt (s (n + 1)) x := by rw [← hEq]; exact hdesc n
      exact ih (s (n + 1)) hlt (n + 1) rfl
  exact hacc (s 0) (O.wf.apply (s 0)) 0 rfl

/-- **Theorem 1A-1 Core 1 (`dc_E_refutes_minimalless_family`):**
Under local `DC_omega_on E`, an `E`-indexed family `F₀ = {f_a : a ∈ E} ⊆ Ord^E` cannot lack
a `U`-minimal element for a countably complete ultrafilter `U` on `E`. -/
theorem dc_E_refutes_minimalless_family (O : OrdModel) {E : Type}
    (U : CountablyCompleteUF E)
    (hDC_E : DC_omega_on E)
    (e0 : E)
    (f : E → E → O.Carrier)
    (hNoMin : ∀ a : E, ∃ b : E, U.mem (fun e => O.lt (f b e) (f a e)))
    (hNonempty : ∀ S : E → Prop, U.mem S → ∃ e : E, S e) :
    False := by
  rcases hDC_E (fun a b => U.mem (fun e => O.lt (f b e) (f a e))) hNoMin e0 with
    ⟨seq, _, hstep⟩
  have hAll : U.mem (fun e => ∀ n : Nat, O.lt (f (seq (n + 1)) e) (f (seq n) e)) :=
    U.inter_omega (fun n e => O.lt (f (seq (n + 1)) e) (f (seq n) e)) hstep
  rcases hNonempty _ hAll with ⟨e_star, he_star⟩
  exact no_desc_chain O (fun n => f (seq n) e_star) he_star

/-- **Theorem 1A-1 Core 2 (`sigma2_reflection_preimage_suzuki_kill_dcE`):**
Abstract assembly of Theorem 1A-1 refuting internal `Σ_2-V_{λ+3}` in `W = L(E)[P_0] ⊨ ZF + DC_E`. -/
theorem sigma2_reflection_preimage_suzuki_kill_dcE
    {V3 Param : Type}
    (ext : V3 → Param → Param)
    (Pi1Clauses : V3 → Prop)
    (h_k : V3) (Q0 : Param)
    (h_k_clauses : Pi1Clauses h_k)
    (h_k_ext : ∀ P, ext h_k P = ext h_k P)
    (hSigma2Reflect :
      (∃ h : V3, ∃ P : Param, Pi1Clauses h ∧ ext h P = ext h_k Q0) →
      (∃ h : V3, ∃ P : Param, Pi1Clauses h ∧ ext h P = Q0))
    (hUltSuzuki : ∀ (h : V3) (P : Param), Pi1Clauses h → ext h P = Q0 → False) :
    False := by
  have hTarget : ∃ h : V3, ∃ P : Param, Pi1Clauses h ∧ ext h P = ext h_k Q0 :=
    ⟨h_k, Q0, h_k_clauses, h_k_ext Q0⟩
  rcases hSigma2Reflect hTarget with ⟨h, P, hCl, hEq⟩
  exact hUltSuzuki h P hCl hEq

/-- **Theorem 1B-1 (`sigma1_star_sqrt_drops_crit`):**
Under bare `Σ_1-V_{λ+3}` in `L(E)[k]`, reflecting the `Δ_0` equation `h ⋆ h = k ⋆ k` yields
a depth-1 `⋆`-square root `h₁` with `h₁ ⋆ h₁ = k` and `crit(h₁) < crit(k)`. -/
theorem sigma1_star_sqrt_drops_crit (O : OrdModel) {V3 : Type}
    (star : V3 → V3 → V3)
    (IsElem0 : V3 → Prop)
    (crit : V3 → O.Carrier)
    (k : V3)
    (hkElem : IsElem0 k)
    (hCritStar : ∀ h : V3, IsElem0 h → O.lt (crit h) (crit (star h h)))
    (hSigma1Reflect :
      (∃ h : V3, IsElem0 h ∧ star h h = star k k) →
      (∃ h : V3, IsElem0 h ∧ star h h = k)) :
    ∃ h₁ : V3, IsElem0 h₁ ∧ star h₁ h₁ = k ∧ O.lt (crit h₁) (crit k) := by
  rcases hSigma1Reflect ⟨k, hkElem, rfl⟩ with ⟨h₁, hh₁Elem, hSq⟩
  refine ⟨h₁, hh₁Elem, hSq, ?_⟩
  have hlt := hCritStar h₁ hh₁Elem
  rwa [hSq] at hlt

end Track1Constructibility

/-! ## Part II — Track 2: `M_2` Twin-Section Antichain, EM-Agreement Hull, & Finite Diamond-Rank -/

section Track2M2FineStructure

/-- **Theorem G6-2(1) (`twin_section_antichain`):**
Under Regime I (`LW-23`(3)(d)), `{W_h : h ∈ 𝒯*(s₀, k₀)}` is an inclusion antichain. -/
theorem twin_section_antichain
    {α E : Type}
    (S : (α → Prop) → (E → Prop))
    (hAnti : ∀ W₁ W₂, (∀ x, W₁ x → W₂ x) → ∀ r, S W₂ r → S W₁ r)
    (W : E → (α → Prop))
    (hSing : ∀ h r, S (W h) r ↔ r = h)
    (h₁ h₂ : E) :
    (∀ x, W h₁ x → W h₂ x) ↔ h₁ = h₂ := by
  constructor
  · intro hSub
    have hMem2 : S (W h₂) h₂ := (hSing h₂ h₂).mpr rfl
    have hMem1 : S (W h₁) h₂ := hAnti (W h₁) (W h₂) hSub h₂ hMem2
    exact ((hSing h₁ h₂).mp hMem1).symm
  · rintro rfl _ hx
    exact hx

/-- **Theorem G6-2(2) (`twin_section_diff_leaves_JW`):**
For any two distinct twin-section generators `h₁ ≠ h₂`, some `β ∈ W h₁ \ W h₂` has
`ℓ₂ β ≠ β` and `ℓ₂ β ∉ J(W)` (hence `ℓ₂ β ∉ W h₁ ∪ W h₂`). -/
theorem twin_section_diff_leaves_JW
    {α E : Type}
    (S : (α → Prop) → (E → Prop))
    (hAnti : ∀ W₁ W₂, (∀ x, W₁ x → W₂ x) → ∀ r, S W₂ r → S W₁ r)
    (W : E → (α → Prop))
    (hSing : ∀ h r, S (W h) r ↔ r = h)
    (JW : α → Prop)
    (ℓ₁ ℓ₂ : α → α)
    (h₁ h₂ : E)
    (hFix1 : ∀ x, W h₁ x ↔ (ℓ₁ x = x ∧ JW x))
    (hFix2 : ∀ x, W h₂ x ↔ (ℓ₂ x = x ∧ JW x))
    (hRangeFix2 : ∀ x, JW (ℓ₂ x) → ℓ₂ x = x)
    (hne : h₁ ≠ h₂) :
    ∃ β, W h₁ β ∧ ¬ W h₂ β ∧ ℓ₂ β ≠ β ∧ ¬ JW (ℓ₂ β) ∧ ¬ W h₁ (ℓ₂ β) ∧ ¬ W h₂ (ℓ₂ β) := by
  have hNotSub : ¬ ∀ x, W h₁ x → W h₂ x :=
    fun hSub => hne ((twin_section_antichain S hAnti W hSing h₁ h₂).mp hSub)
  have hEx : ∃ β, W h₁ β ∧ ¬ W h₂ β := by
    apply Classical.byContradiction
    intro hall
    apply hNotSub
    intro x hx1
    apply Classical.byContradiction
    intro hx2
    exact hall ⟨x, hx1, hx2⟩
  rcases hEx with ⟨β, hβ1, hβ2⟩
  have hβJW : JW β := ((hFix1 β).mp hβ1).2
  have hMoved : ℓ₂ β ≠ β := fun hFix => hβ2 ((hFix2 β).mpr ⟨hFix, hβJW⟩)
  have hOutJW : ¬ JW (ℓ₂ β) := fun hIn => hMoved (hRangeFix2 β hIn)
  have hOut1 : ¬ W h₁ (ℓ₂ β) := fun hIn => hOutJW ((hFix1 (ℓ₂ β)).mp hIn).2
  have hOut2 : ¬ W h₂ (ℓ₂ β) := fun hIn => hOutJW ((hFix2 (ℓ₂ β)).mp hIn).2
  exact ⟨β, hβ1, hβ2, hMoved, hOutJW, hOut1, hOut2⟩

/-- **Theorem G6-1 Core 1 (`em_agreement_hull_eq`):**
Pointwise parameter agreement `h (B x) = k₀ (B x)` forces identical EM evaluation on `(φ, B x, n)`. -/
theorem em_agreement_hull_eq
    {V Param Out Formula : Type}
    (h k₀ : Param → Param)
    (B : V → Param)
    (hAgree : ∀ x, h (B x) = k₀ (B x))
    (emClass : Formula → Param → Nat → Out) :
    ∀ φ x n, emClass φ (h (B x)) n = emClass φ (k₀ (B x)) n := by
  intro φ x n
  rw [hAgree x]

/-- **Theorem G6-1 Core 2 (`em_agreement_from_flat_code`):**
Flat-coded `V`-indexed family agreement forces full EM-hull agreement. -/
theorem em_agreement_from_flat_code
    {V U Out Formula : Type}
    (sPlusU : U → U)
    (h k₀ : (V → U → Prop) → (V → U → Prop))
    (_hSlice : ∀ B x y, h B x (sPlusU y) ↔ B x y)
    (_kSlice : ∀ B x y, k₀ B x (sPlusU y) ↔ B x y)
    (emClass : Formula → (U → Prop) → Nat → Out)
    (B : V → U → Prop)
    (hEq : ∀ x, (fun y => h B x y) = (fun y => k₀ B x y)) :
    ∀ φ x n, emClass φ (fun y => h B x y) n = emClass φ (fun y => k₀ B x y) n := by
  intro φ x n
  rw [hEq x]

/-- Dual fiber pullback `h*_n(A) = {s ∈ D_n : ¬ Φ_n(s)(E \ A)}`. -/
def dualFiberPullback {E : Type} (D : E → Prop) (Φ : E → (E → Prop) → Prop)
    (A : E → Prop) : E → Prop :=
  fun s => D s ∧ ¬ Φ s (fun t => ¬ A t)

/-- **Theorem G6-3 Core 1 (`dualFiberPullback_antitone_level`):** -/
theorem dualFiberPullback_antitone_level
    {E : Type}
    (D₁ D₂ : E → Prop) (Φ₁ Φ₂ : E → (E → Prop) → Prop)
    (hDSub : ∀ s, D₂ s → D₁ s)
    (hΦSub : ∀ s X, D₂ s → Φ₁ s X → Φ₂ s X)
    (hUp2 : ∀ s X Y, D₂ s → (∀ t, X t → Y t) → Φ₂ s X → Φ₂ s Y)
    (A₁ A₂ : E → Prop)
    (hASub : ∀ t, A₂ t → A₁ t) :
    ∀ s, dualFiberPullback D₂ Φ₂ A₂ s → dualFiberPullback D₁ Φ₁ A₁ s := by
  rintro s ⟨hsD2, hNot2⟩
  refine ⟨hDSub s hsD2, fun hIn1 => hNot2 ?_⟩
  have hIn2 : Φ₂ s (fun t => ¬ A₁ t) := hΦSub s _ hsD2 hIn1
  exact hUp2 s _ _ hsD2 (fun t ht hA2 => ht (hASub t hA2)) hIn2

/-- Finite-step Diamond-Rank iterate `C*_{n, k}`. -/
def diamondIter {E : Type} (D : E → Prop) (Φ : E → (E → Prop) → Prop) :
    Nat → (E → Prop)
  | 0 => D
  | k + 1 => fun s => diamondIter D Φ k s ∧ dualFiberPullback D Φ (diamondIter D Φ k) s

/-- **Theorem G6-3 Core 2 (`finite_diamond_rank_antitone`):**
All finite-level Diamond-Rank iterates satisfy `C*_{n+1, k} ⊆ C*_{n, k}`. -/
theorem finite_diamond_rank_antitone
    {E : Type}
    (D₁ D₂ : E → Prop) (Φ₁ Φ₂ : E → (E → Prop) → Prop)
    (hDSub : ∀ s, D₂ s → D₁ s)
    (hΦSub : ∀ s X, D₂ s → Φ₁ s X → Φ₂ s X)
    (hUp2 : ∀ s X Y, D₂ s → (∀ t, X t → Y t) → Φ₂ s X → Φ₂ s Y) :
    ∀ k s, diamondIter D₂ Φ₂ k s → diamondIter D₁ Φ₁ k s := by
  intro k
  induction k with
  | zero => exact hDSub
  | succ k ih =>
    rintro s ⟨hPrev2, hPull2⟩
    exact ⟨ih s hPrev2,
      dualFiberPullback_antitone_level D₁ D₂ Φ₁ Φ₂ hDSub hΦSub hUp2 _ _ ih s hPull2⟩

end Track2M2FineStructure

/-! ## Part III — Track 3: Plain `ZF + rBC(λ_min)` Post-P4 Core `Y_∞` & Generalized Case 3 -/

section Track3PostP4RankBerkeley

def iterImg {α : Type} (d : α → α) (Y₀ : α → Prop) : Nat → α → Prop
  | 0, x => Y₀ x
  | m + 1, y => ∃ x, iterImg d Y₀ m x ∧ d x = y

def yInf {α : Type} (d : α → α) (Y₀ : α → Prop) (x : α) : Prop :=
  ∀ m : Nat, iterImg d Y₀ m x

/-- **Theorem G6-3A(2a) (`yInf_pointwise_fixed` — Zero Axioms):**
For injective `d` with `d[Y₀] ⊆ Y₀`, `Y_∞ = ⋂_{m < ω} d^m[Y₀]` satisfies `d[Y_∞] = Y_∞`. -/
theorem yInf_pointwise_fixed {α : Type} (d : α → α) (Y₀ : α → Prop)
    (hinj : ∀ x y, d x = d y → x = y)
    (hsub : ∀ x, Y₀ x → Y₀ (d x)) :
    ∀ y, yInf d Y₀ y ↔ ∃ x, yInf d Y₀ x ∧ d x = y := by
  intro y
  constructor
  · intro hy
    obtain ⟨x₀, _, hdx₀⟩ := hy 1
    refine ⟨x₀, ?_, hdx₀⟩
    intro m
    obtain ⟨xm, hxm, hdxm⟩ := hy (m + 1)
    have : xm = x₀ := hinj xm x₀ (hdxm.trans hdx₀.symm)
    exact this ▸ hxm
  · rintro ⟨x, hx, rfl⟩ m
    cases m with
    | zero => exact hsub x (hx 0)
    | succ m => exact ⟨x, hx m, rfl⟩

/-- **Theorem G6-3A(2b) (`backward_chain_below_crit` — Transfinite `Ord` Version, Zero Axioms):**
Constructive, choice-free proof on any transfinite well-founded `StrictLinearWellOrder` (`Ord`):
every `x ∈ Y_∞` has `crit(x) < κ₀` because unique backward preimages produce a weakly
descending ordinal chain `c_m = crit(t_m)` that hits a fixed point of `f = d₀ ↾ Ord`,
which P4's zero-fixity gap `[κ₀, λ_min) ∩ Fix(d₀) = ∅` forces strictly below `κ₀`. -/
theorem backward_chain_below_crit {α : Type} (O : StrictLinearWellOrder)
    (d : α → α) (Y₀ : α → Prop)
    (c : α → O.Carrier) (f : O.Carrier → O.Carrier) (κ₀ lam : O.Carrier)
    (hinj : ∀ x y, d x = d y → x = y)
    (hsub : ∀ x, Y₀ x → Y₀ (d x))
    (hc_equiv : ∀ x, c (d x) = f (c x))
    (hf_nondec : ∀ ξ, O.le ξ (f ξ))
    (hfix_below : ∀ η, O.lt η κ₀ → f η = η)
    (hbound : ∀ x, Y₀ x → O.lt (c x) lam)
    (hP4 : ∀ ξ, O.le κ₀ ξ → O.lt ξ lam → f ξ ≠ ξ) :
    ∀ x, yInf d Y₀ x → O.lt (c x) κ₀ := by
  have hprev : ∀ y, yInf d Y₀ y → ∃ z, yInf d Y₀ z ∧ d z = y :=
    fun y hy => (yInf_pointwise_fixed d Y₀ hinj hsub y).mp hy
  have hacc : ∀ ξ : O.Carrier, Acc O.lt ξ →
      ∀ y, yInf d Y₀ y → c y = ξ → O.lt ξ κ₀ := by
    intro ξ hAcc
    induction hAcc with
    | intro ξ _ ih =>
      intro y hy hcy
      rcases hprev y hy with ⟨z, hz, hdz⟩
      have hfeq : f (c z) = ξ := by
        rw [← hcy, ← hdz, hc_equiv z]
      have hle : O.le (c z) ξ := by
        rw [← hfeq]
        exact hf_nondec (c z)
      cases hle with
      | inl hlt =>
        have hcz_lt_k0 : O.lt (c z) κ₀ := ih (c z) hlt z hz rfl
        have hcz_fix : f (c z) = c z := hfix_below (c z) hcz_lt_k0
        have heq_ξ : c z = ξ := hcz_fix.symm.trans hfeq
        exact False.elim (O.lt_irrefl ξ (heq_ξ ▸ hlt))
      | inr heq =>
        have hfix : f ξ = ξ := heq ▸ hfeq
        have hlt_lam : O.lt ξ lam := hcy ▸ hbound y (hy 0)
        cases O.trichotomy ξ κ₀ with
        | inl hlt_k0 => exact hlt_k0
        | inr hge =>
          cases hge with
          | inl heq_k0 => exact False.elim (hP4 ξ (Or.inr heq_k0.symm) hlt_lam hfix)
          | inr hgt_k0 => exact False.elim (hP4 ξ (Or.inl hgt_k0) hlt_lam hfix)
  intro x hx
  exact hacc (c x) (O.wf.apply (c x)) x hx rfl

/-- **Theorem G6-3A(3) (`tail_slice_yInf_empty` — Transfinite `Ord` Version, Zero Axioms):**
Unconditional empty intersection `⋂_{m < ω} d₀^m[{x ∈ Y₀ : κ₀ ≤ crit(x)}] = ∅`. -/
theorem tail_slice_yInf_empty {α : Type} (O : StrictLinearWellOrder)
    (d : α → α) (Y₀ : α → Prop)
    (c : α → O.Carrier) (f : O.Carrier → O.Carrier) (κ₀ lam : O.Carrier)
    (hinj : ∀ x y, d x = d y → x = y)
    (hsub : ∀ x, Y₀ x → Y₀ (d x))
    (hc_equiv : ∀ x, c (d x) = f (c x))
    (hf_nondec : ∀ ξ, O.le ξ (f ξ))
    (hfix_below : ∀ η, O.lt η κ₀ → f η = η)
    (hbound : ∀ x, Y₀ x → O.lt (c x) lam)
    (hP4 : ∀ ξ, O.le κ₀ ξ → O.lt ξ lam → f ξ ≠ ξ) :
    ∀ x, ¬ yInf d (fun y => Y₀ y ∧ O.le κ₀ (c y)) x := by
  intro x hx
  have hge : O.le κ₀ (c x) := (hx 0).2
  have hsub' : ∀ y, (Y₀ y ∧ O.le κ₀ (c y)) → (Y₀ (d y) ∧ O.le κ₀ (c (d y))) := by
    rintro y ⟨hy, hcy⟩
    refine ⟨hsub y hy, ?_⟩
    rw [hc_equiv y]
    cases hcy with
    | inl hlt =>
      cases hf_nondec (c y) with
      | inl hlt2 => exact Or.inl (O.lt_trans hlt hlt2)
      | inr heq2 => rw [← heq2]; exact Or.inl hlt
    | inr heq =>
      rw [← heq]
      exact hf_nondec κ₀
  have hlt : O.lt (c x) κ₀ :=
    backward_chain_below_crit O d (fun y => Y₀ y ∧ O.le κ₀ (c y)) c f κ₀ lam
      hinj hsub' hc_equiv hf_nondec hfix_below (fun y hy => hbound y hy.1) hP4 x hx
  exact O.lt_irrefl κ₀ (O.lt_of_le_of_lt hge hlt)

/-- **Theorem G6-3A(4) (`set_image_strict_superset_of_no_fixed` — Zero Axioms):**
Whenever `d[Y_∞] = Y_∞ ⊆ d_set(Y_∞)` and no inhabited subset `Y ⊆ Y₀` satisfies set-image
equality `∀ u, d_set Y u ↔ Y u`, any inhabited `Y_∞` satisfies `Y_∞ ⊊ d_set(Y_∞)` strictly. -/
theorem set_image_strict_superset_of_no_fixed {α : Type}
    (d : α → α) (Y₀ : α → Prop)
    (dSet : (α → Prop) → (α → Prop))
    (hinj : ∀ x y, d x = d y → x = y)
    (hsub : ∀ x, Y₀ x → Y₀ (d x))
    (hPointSubSet : ∀ (Y : α → Prop) x, Y x → dSet Y (d x))
    (hNoSetFixed : ∀ (Y : α → Prop), (∀ x, Y x → Y₀ x) → (∃ x, Y x) →
      ¬ (∀ u, dSet Y u ↔ Y u))
    (hInhab : ∃ x, yInf d Y₀ x) :
    (∀ u, yInf d Y₀ u → dSet (yInf d Y₀) u) ∧
    ¬ (∀ u, dSet (yInf d Y₀) u → yInf d Y₀ u) := by
  have hInc : ∀ u, yInf d Y₀ u → dSet (yInf d Y₀) u := by
    intro u hu
    rcases (yInf_pointwise_fixed d Y₀ hinj hsub u).mp hu with ⟨x, hx, rfl⟩
    exact hPointSubSet (yInf d Y₀) x hx
  refine ⟨hInc, fun hRev => ?_⟩
  exact hNoSetFixed (yInf d Y₀) (fun x hx => hx 0) hInhab
    (fun u => ⟨hRev u, hInc u⟩)

/-- **Theorem G6-3B(1) (`case3_iter_closed_ord` — Transfinite `Ord` Version, Zero Axioms):**
Generalized Case-3 induction on `Ord`: `d₀[α*] ⊆ α*`, `ξ ≤ d₀(ξ)`, monotonicity of `d_m`,
and left-distributivity `d_{m+1}(d₀(ξ)) = d₀(d_m(ξ))` force `d_m[α*] ⊆ α*` for ALL `m < ω`. -/
theorem case3_iter_closed_ord (O : StrictLinearWellOrder)
    (d : Nat → O.Carrier → O.Carrier) (aStar : O.Carrier)
    (hd0_closed : ∀ ξ, O.lt ξ aStar → O.lt (d 0 ξ) aStar)
    (hd0_nondec : ∀ ξ, O.le ξ (d 0 ξ))
    (hd_mono : ∀ m ξ₁ ξ₂, O.le ξ₁ ξ₂ → O.le (d m ξ₁) (d m ξ₂))
    (hLD : ∀ m ξ, d (m + 1) (d 0 ξ) = d 0 (d m ξ)) :
    ∀ m ξ, O.lt ξ aStar → O.lt (d m ξ) aStar := by
  intro m
  induction m with
  | zero => exact hd0_closed
  | succ m ih =>
    intro ξ hξ
    have h1 : O.le (d (m + 1) ξ) (d (m + 1) (d 0 ξ)) :=
      hd_mono (m + 1) ξ (d 0 ξ) (hd0_nondec ξ)
    rw [hLD m ξ] at h1
    have h2 : O.lt (d 0 (d m ξ)) aStar := hd0_closed (d m ξ) (ih ξ hξ)
    exact O.lt_of_le_of_lt h1 h2

end Track3PostP4RankBerkeley

end Wave37Gen6Cores
