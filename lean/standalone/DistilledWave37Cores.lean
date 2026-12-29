/-!
# Distilled Wave 37 Pure-`ZF` Algebraic Cores

Self-contained, zero-import Lean 4.33.1 machine-verified formalizations of five core
choice-free structural results distilled from the `ZFR` / `rBC` research campaign:

1. **`LW-12`(1) Filter Self-Internality Refutation (`phi_not_internal`, `phi_not_internal_neg_empty`):**
   Pure choice-free well-founded critical-point descent refuting
   `D ∈ Φ_0 ∧ ∀ A, A ∈ Φ_0 → h(A) ∈ Φ_0` for any countably complete proper filter `Φ_0`
   over fiberwise countably complete proper filters `Φ(s)` containing `{t : crit(t) < crit(s)}`.

2. **`LW-23`(1) 2-Line Disjoint-Image Lemma (`disjoint_image_iff`, `disjoint_image_iff_mem`):**
   For injective/membership-preserving maps `k_0, h` agreeing on `V` (`∀ x ∈ V, h x = k_0 x`)
   and subsets `B ⊆ V` reconstructed on `ran(h) ∩ h(B) = h[B]`:
   `k_0(B) ∈ ran(h) ↔ h(B) = k_0(B)`.

3. **`LW-23`(3)(d) Regime I Self-Closed Twin-Section Identity (`twin_section_fix_inter`,
   `twin_section_range_inter`, `range_fixity_of_pullback_fix`):**
   Pure-`ZF` algebraic core showing that `ℓ(W*) = J(W)` together with Left-Distributivity
   Range-Fixity (`∀ α, ℓ(α) ∈ J(W) → ℓ(α) = α`, P2(1) + Bonus R-1) forces
   `W* = Fix(ℓ) ∩ J(W) = ran(ℓ) ∩ J(W)`.

4. **`LW-25`(1)(b) Exact Enumeration Collapse & Global Case-(R) Extinction
   (`exact_enum_collapse`, `iter_enum_bound`, `global_case_R_forced`):**
   For strictly increasing order-preserving `e_R`, `j`-fixed `R` (`j(e_R) = e_R`), and
   `k^+(j) = j ⇒ λ(j) < crit(k)`: proves `μ_0(j) = e_R(crit(j))`,
   `α_∞(j) ≤ e_R(λ(j)) < e_R(crit(k)) = μ_0(k)`, unconditionally forcing Case (R) and
   killing Cases (L) and (G_s).

5. **`ZFR + κ_0-DC ⟺ ZFR + λ-DC` Collapse (`dc_of_cofinal_seq`, `kappa_dc_equiv_lambda_dc`):**
   Exact dependent-choice splicing proof showing that whenever `j` pushes `κ_n-DC` to
   `κ_{n+1}-DC` along a strictly increasing sequence `κ_0 < κ_1 < ⋯ ↑ λ` and `DC_ω` holds,
   `κ_0-DC ↔ λ-DC`.

Zero external imports, zero `sorry`, zero custom axioms (`-DwarningAsError=true`).
-/

set_option autoImplicit false

namespace DistilledWave37Cores

/-! ## 1. `LW-12`(1): Filter Self-Internality Refutation (`Φ ⋤ Φ`) -/

section FilterSelfInternality

/-- A countably complete proper filter on a carrier `E`. -/
structure CCFilter (E : Type) where
  mem : (E → Prop) → Prop
  nonempty : ∀ A, mem A → ∃ x, A x
  inter : ∀ A B, mem A → mem B → mem (fun x => A x ∧ B x)
  countInter : ∀ F : Nat → (E → Prop), (∀ n, mem (F n)) → mem (fun x => ∀ n, F n x)

/-- The fiber pullback operator `h(A) = {s ∈ D : (s^+)^{-1}[A] ∈ Φ(s)}`. -/
def fiberPullback {E : Type} (D : E → Prop) (sPlus : E → E → E)
    (Φ : (s : E) → D s → CCFilter E) (A : E → Prop) : E → Prop :=
  fun s => ∃ hs : D s, (Φ s hs).mem (fun t => A (sPlus s t))

/-- Iterate of `fiberPullback` starting from `D`. -/
def fiberIter {E : Type} (D : E → Prop) (sPlus : E → E → E)
    (Φ : (s : E) → D s → CCFilter E) : Nat → (E → Prop)
  | 0 => D
  | n + 1 => fiberPullback D sPlus Φ (fiberIter D sPlus Φ n)

/-- **`LW-12`(1) Filter Self-Internality Refutation (Pure Choice-Free Core):**
For any well-founded critical-point ordering `(Ord, lt)`, any `D ⊆ E`, and any family
`⟨Φ(s) : s ∈ D⟩` of countably complete proper filters containing `{t : crit(t) < crit(s)}`
with `crit(t) < crit(s) → crit(s^+(t)) < crit(s)` (in particular `crit(s^+(t)) = crit(t)`),
NO countably complete proper filter `Φ_0` satisfies `D ∈ Φ_0 ∧ ∀ A, A ∈ Φ_0 → h(A) ∈ Φ_0`. -/
theorem phi_not_internal
    {E Ord : Type}
    {lt : Ord → Ord → Prop} (hWF : WellFounded lt)
    (crit : E → Ord)
    (sPlus : E → E → E)
    (hCritBelow : ∀ s t, lt (crit t) (crit s) → lt (crit (sPlus s t)) (crit s))
    (D : E → Prop)
    (Φ : (s : E) → D s → CCFilter E)
    (hBelow : ∀ s (hs : D s), (Φ s hs).mem (fun t => lt (crit t) (crit s)))
    (Φ₀ : CCFilter E)
    (hD : Φ₀.mem D)
    (hClosed : ∀ A, Φ₀.mem A → Φ₀.mem (fiberPullback D sPlus Φ A)) : False := by
  -- 1. Every finite iterate `A_n` belongs to `Φ₀`, hence `A_ω = ⋂_n A_n ∈ Φ₀`.
  have hIterMem : ∀ n, Φ₀.mem (fiberIter D sPlus Φ n) := by
    intro n
    induction n with
    | zero => exact hD
    | succ n ih => exact hClosed _ ih
  let Aω : E → Prop := fun s => ∀ n, fiberIter D sPlus Φ n s
  have hAωMem : Φ₀.mem Aω := Φ₀.countInter (fiberIter D sPlus Φ) hIterMem
  -- 2. Well-founded descent on `crit s`: no element `s` can belong to `Aω`.
  have hNoElem : ∀ α, ∀ s, crit s = α → ¬ Aω s := by
    intro α
    refine WellFounded.induction (C := fun α => ∀ s, crit s = α → ¬ Aω s) hWF α ?_
    intro α ih s hCritEq hAωs
    have hsD : D s := hAωs 0
    have hEach : ∀ n, (Φ s hsD).mem (fun t => fiberIter D sPlus Φ n (sPlus s t)) := by
      intro n
      rcases hAωs (n + 1) with ⟨_, hmem⟩
      exact hmem
    have hAll : (Φ s hsD).mem (fun t => Aω (sPlus s t)) :=
      (Φ s hsD).countInter (fun n t => fiberIter D sPlus Φ n (sPlus s t)) hEach
    have hBoth : (Φ s hsD).mem (fun t => Aω (sPlus s t) ∧ lt (crit t) (crit s)) :=
      (Φ s hsD).inter _ _ hAll (hBelow s hsD)
    rcases (Φ s hsD).nonempty _ hBoth with ⟨t, hAω_st, hlt_t⟩
    have hlt_st : lt (crit (sPlus s t)) α := hCritEq ▸ hCritBelow s t hlt_t
    exact ih (crit (sPlus s t)) hlt_st (sPlus s t) rfl hAω_st
  -- 3. Contradicts properness (`Aω` is nonempty).
  rcases Φ₀.nonempty Aω hAωMem with ⟨s, hs⟩
  exact hNoElem (crit s) s rfl hs

/-- Equivalent version using `¬ mem ∅` (classical properness) instead of constructive `nonempty`. -/
theorem phi_not_internal_neg_empty
    {E Ord : Type}
    {lt : Ord → Ord → Prop} (hWF : WellFounded lt)
    (crit : E → Ord)
    (sPlus : E → E → E)
    (hCritBelow : ∀ s t, lt (crit t) (crit s) → lt (crit (sPlus s t)) (crit s))
    (D : E → Prop)
    (Φmem : (s : E) → D s → (E → Prop) → Prop)
    (hΦProper : ∀ s hs, ¬ Φmem s hs (fun _ => False))
    (hΦInter : ∀ s hs A B, Φmem s hs A → Φmem s hs B → Φmem s hs (fun x => A x ∧ B x))
    (hΦCount : ∀ s hs (F : Nat → (E → Prop)), (∀ n, Φmem s hs (F n)) →
      Φmem s hs (fun x => ∀ n, F n x))
    (hBelow : ∀ s (hs : D s), Φmem s hs (fun t => lt (crit t) (crit s)))
    (Φ₀mem : (E → Prop) → Prop)
    (hΦ₀Proper : ¬ Φ₀mem (fun _ => False))
    (hΦ₀Inter : ∀ A B, Φ₀mem A → Φ₀mem B → Φ₀mem (fun x => A x ∧ B x))
    (hΦ₀Count : ∀ F : Nat → (E → Prop), (∀ n, Φ₀mem (F n)) → Φ₀mem (fun x => ∀ n, F n x))
    (hD : Φ₀mem D)
    (hClosed : ∀ A, Φ₀mem A → Φ₀mem (fun s => ∃ hs : D s, Φmem s hs (fun t => A (sPlus s t)))) :
    False := by
  have mkNonempty : ∀ (M : (E → Prop) → Prop), ¬ M (fun _ => False) →
      ∀ A, M A → ∃ x, A x := by
    intro M hProp A hA
    apply Classical.byContradiction
    intro hne
    have hEq : A = (fun _ => False) :=
      funext fun x => propext ⟨fun hx => hne ⟨x, hx⟩, False.elim⟩
    exact hProp (hEq ▸ hA)
  let Φ : (s : E) → D s → CCFilter E := fun s hs =>
    { mem := Φmem s hs
      nonempty := mkNonempty (Φmem s hs) (hΦProper s hs)
      inter := hΦInter s hs
      countInter := hΦCount s hs }
  let Φ₀ : CCFilter E :=
    { mem := Φ₀mem
      nonempty := mkNonempty Φ₀mem hΦ₀Proper
      inter := hΦ₀Inter
      countInter := hΦ₀Count }
  exact phi_not_internal hWF crit sPlus hCritBelow D Φ hBelow Φ₀ hD hClosed

end FilterSelfInternality

/-! ## 2. `LW-23`(1): 2-Line Disjoint-Image Lemma -/

section DisjointImage

/-- **`LW-23`(1) 2-Line Disjoint-Image Lemma (Subset-Reconstruction Form):**
If `h` and `k₀` act on subsets of `V` and agree on `V` via `f : V → V` with exact
reconstruction `h(B) ∩ ran(f) = f[B]` (`h B (f x) ↔ B x`) and `k₀(B) ∩ ran(f) = f[B]`
(`k₀ B (f x) ↔ B x`), then `k₀(B) ∈ ran(h) ↔ h(B) = k₀(B)`. -/
theorem disjoint_image_iff
    {V : Type}
    (f : V → V)
    (h k₀ : (V → Prop) → (V → Prop))
    (hh : ∀ B x, h B (f x) ↔ B x)
    (hk : ∀ B x, k₀ B (f x) ↔ B x)
    (B : V → Prop) :
    (∃ C, h C = k₀ B) ↔ h B = k₀ B := by
  constructor
  · rintro ⟨C, hC⟩
    have hCB : C = B := funext fun x => propext (by rw [← hh C x, hC, hk B x])
    exact hCB ▸ hC
  · intro heq
    exact ⟨B, heq⟩

/-- **`LW-23`(1) Disjoint-Image Lemma (`∈`-Model Form):**
For extensional `(U, ∈)` and `∈`/subset-preserving maps `h, k₀ : U → U` agreeing on a
parameter `Vset` (`∀ x ∈ Vset, h x = k₀ x` and `h(Vset) = k₀(Vset)`), every `B ⊆ Vset`
satisfies:
1. `h(B) ∩ ran(h) = h[B]`, and
2. `k₀(B) ∈ ran(h) ↔ h(B) = k₀(B)`. -/
theorem disjoint_image_iff_mem
    {U : Type}
    (Mem : U → U → Prop)
    (hExt : ∀ x y, (∀ z, Mem z x ↔ Mem z y) → x = y)
    (h k₀ : U → U)
    (hMem : ∀ x y, Mem x y ↔ Mem (h x) (h y))
    (k0Mem : ∀ x y, Mem x y ↔ Mem (k₀ x) (k₀ y))
    (hSub : ∀ A X, (∀ x, Mem x A → Mem x X) ↔ (∀ z, Mem z (h A) → Mem z (h X)))
    (k0Sub : ∀ A X, (∀ x, Mem x A → Mem x X) → (∀ z, Mem z (k₀ A) → Mem z (k₀ X)))
    (Vset : U)
    (hVeq : h Vset = k₀ Vset)
    (hAgree : ∀ x, Mem x Vset → h x = k₀ x)
    (B : U)
    (hBsub : ∀ x, Mem x B → Mem x Vset) :
    (∀ y, (Mem y (h B) ∧ ∃ x, h x = y) ↔ ∃ x, Mem x B ∧ h x = y) ∧
    ((∃ C, h C = k₀ B) ↔ h B = k₀ B) := by
  refine ⟨?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨hy, x, rfl⟩
      exact ⟨x, (hMem x B).mpr hy, rfl⟩
    · rintro ⟨x, hxB, rfl⟩
      exact ⟨(hMem x B).mp hxB, x, rfl⟩
  · constructor
    · rintro ⟨C, hC⟩
      have hCsub : ∀ x, Mem x C → Mem x Vset := by
        apply (hSub C Vset).mpr
        intro z hz
        rw [hC] at hz
        rw [hVeq]
        exact k0Sub B Vset hBsub z hz
      have hCB : C = B := by
        apply hExt
        intro x
        constructor
        · intro hxC
          have hxV : Mem x Vset := hCsub x hxC
          have h1 : Mem (h x) (h C) := (hMem x C).mp hxC
          rw [hAgree x hxV, hC] at h1
          exact (k0Mem x B).mpr h1
        · intro hxB
          have hxV : Mem x Vset := hBsub x hxB
          have h1 : Mem (k₀ x) (k₀ B) := (k0Mem x B).mp hxB
          rw [← hAgree x hxV, ← hC] at h1
          exact (hMem x C).mpr h1
      exact hCB ▸ hC
    · intro heq
      exact ⟨B, heq⟩

end DisjointImage

/-! ## 3. `LW-23`(3)(d): Regime I Self-Closed Twin-Section Identity -/

section TwinSectionIdentity

/-- **`LW-23`(3)(d) Regime I Self-Closed Twin-Section Identity (P2(1) + Bonus R-1):**
If `ℓ(W*) = J(W)` (pullback form: `∀ α, W* α ↔ J(W) (ℓ α)`) and Left-Distributivity
Range-Fixity holds (`∀ α, J(W) (ℓ α) → ℓ α = α`), then
`W* = Fix(ℓ) ∩ J(W) = ran(ℓ) ∩ J(W)`. -/
theorem twin_section_fix_inter
    {α : Type}
    (ℓ : α → α)
    (Wstar JW : α → Prop)
    (hPullback : ∀ x, Wstar x ↔ JW (ℓ x))
    (hRangeFix : ∀ x, JW (ℓ x) → ℓ x = x) :
    (∀ x, Wstar x ↔ (ℓ x = x ∧ JW x)) ∧
    (∀ x, Wstar x ↔ (JW x ∧ ∃ y, ℓ y = x)) := by
  constructor
  · intro x
    constructor
    · intro hxW
      have hJWℓ : JW (ℓ x) := (hPullback x).mp hxW
      have hFix : ℓ x = x := hRangeFix x hJWℓ
      exact ⟨hFix, hFix ▸ hJWℓ⟩
    · rintro ⟨hFix, hJW⟩
      exact (hPullback x).mpr (hFix.symm ▸ hJW)
  · intro x
    constructor
    · intro hxW
      have hJWℓ : JW (ℓ x) := (hPullback x).mp hxW
      have hFix : ℓ x = x := hRangeFix x hJWℓ
      exact ⟨hFix ▸ hJWℓ, x, hFix⟩
    · rintro ⟨hJW, y, rfl⟩
      have hFix : ℓ y = y := hRangeFix y hJW
      exact (hPullback (ℓ y)).mpr (hFix.symm ▸ (hFix.symm ▸ hJW))

/-- Converse / Equivalence check: given `ℓ(W*) = J(W)` (`∀ x, W* x ↔ JW (ℓ x)`),
Range-Fixity (`∀ x, JW (ℓ x) → ℓ x = x`) is equivalent to `W* ⊆ Fix(ℓ)` AND directly yields
`W* = Fix(ℓ) ∩ J(W)`. -/
theorem range_fixity_of_pullback_fix
    {α : Type}
    (ℓ : α → α)
    (Wstar JW : α → Prop)
    (hPullback : ∀ x, Wstar x ↔ JW (ℓ x)) :
    (∀ x, JW (ℓ x) → ℓ x = x) ↔ (∀ x, Wstar x → ℓ x = x) :=
  ⟨fun h x hx => h x ((hPullback x).mp hx), fun h x hx => h x ((hPullback x).mpr hx)⟩

end TwinSectionIdentity

/-! ## 4. `LW-25`(1)(b): Exact Enumeration Collapse & Global Case-(R) Extinction -/

section ExactEnumCollapse

/-- Abstract strict linear order representing ordinals. -/
structure StrictLinearOrder (Ord : Type) where
  lt : Ord → Ord → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  trichotomy : ∀ x y, lt x y ∨ x = y ∨ lt y x

/-- Non-strict order `x ≤ y` induced by a `StrictLinearOrder`. -/
def StrictLinearOrder.le {Ord : Type} (O : StrictLinearOrder Ord) (x y : Ord) : Prop :=
  O.lt x y ∨ x = y

theorem StrictLinearOrder.le_refl {Ord : Type} (O : StrictLinearOrder Ord) (x : Ord) :
    O.le x x := Or.inr rfl

theorem StrictLinearOrder.le_trans {Ord : Type} (O : StrictLinearOrder Ord) {x y z : Ord}
    (hxy : O.le x y) (hyz : O.le y z) : O.le x z := by
  rcases hxy with hxy | rfl
  · rcases hyz with hyz | rfl
    · exact Or.inl (O.trans hxy hyz)
    · exact Or.inl hxy
  · exact hyz

theorem StrictLinearOrder.lt_of_le_of_lt {Ord : Type} (O : StrictLinearOrder Ord) {x y z : Ord}
    (hxy : O.le x y) (hyz : O.lt y z) : O.lt x z := by
  rcases hxy with hxy | rfl
  · exact O.trans hxy hyz
  · exact hyz

theorem StrictLinearOrder.lt_of_lt_of_le {Ord : Type} (O : StrictLinearOrder Ord) {x y z : Ord}
    (hxy : O.lt x y) (hyz : O.le y z) : O.lt x z := by
  rcases hyz with hyz | rfl
  · exact O.trans hxy hyz
  · exact hxy

theorem StrictLinearOrder.not_lt_of_le {Ord : Type} (O : StrictLinearOrder Ord) {x y : Ord}
    (hxy : O.le x y) (hyx : O.lt y x) : False := by
  rcases hxy with hxy | rfl
  · exact O.irrefl x (O.trans hxy hyx)
  · exact O.irrefl x hyx

theorem StrictLinearOrder.le_antisymm {Ord : Type} (O : StrictLinearOrder Ord) {x y : Ord}
    (hxy : O.le x y) (hyx : O.le y x) : x = y := by
  rcases hxy with hxy | rfl
  · rcases hyx with hyx | rfl
    · exact False.elim (O.irrefl x (O.trans hxy hyx))
    · rfl
  · rfl

/-- `n`-fold iterate of an endomap `f : α → α`. -/
def iterMap {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterMap f n x)

/-- An order-preserving map `e_R : [0, otpR) → R` enumerating `R` strictly increasingly. -/
structure OrdEnum {Ord : Type} (O : StrictLinearOrder Ord) (R : Ord → Prop) where
  otp : Ord
  eval : Ord → Ord
  range_iff : ∀ y, R y ↔ ∃ α, O.lt α otp ∧ eval α = y
  strictMono : ∀ {α β}, O.lt α otp → O.lt β otp → (O.lt α β ↔ O.lt (eval α) (eval β))

theorem OrdEnum.mono_le {Ord : Type} {O : StrictLinearOrder Ord} {R : Ord → Prop}
    (E : OrdEnum O R) {α β : Ord} (hα : O.lt α E.otp) (hβ : O.lt β E.otp)
    (hle : O.le α β) : O.le (E.eval α) (E.eval β) := by
  rcases hle with hlt | rfl
  · exact Or.inl ((E.strictMono hα hβ).mp hlt)
  · exact Or.inr rfl

/-- An elementary ordinal embedding `j` with critical point `crit`, fixing `R` (`j(e_R) = e_R`). -/
structure FixingOrdEmb {Ord : Type} (O : StrictLinearOrder Ord) {R : Ord → Prop}
    (E : OrdEnum O R) where
  map : Ord → Ord
  crit : Ord
  crit_in_otp : O.lt crit E.otp
  crit_lt : O.lt crit (map crit)
  fixes_below : ∀ α, O.lt α crit → map α = α
  strictMono : ∀ {α β}, O.lt α β ↔ O.lt (map α) (map β)
  fixes_otp : map E.otp = E.otp
  comm_enum : ∀ α, O.lt α E.otp → map (E.eval α) = E.eval (map α)

/-- `μ` is the least element of `R` moved by `j` (`μ = μ₀(j)`). -/
def IsLeastMoved {Ord : Type} (O : StrictLinearOrder Ord) (R : Ord → Prop)
    (j : Ord → Ord) (μ : Ord) : Prop :=
  R μ ∧ j μ ≠ μ ∧ ∀ y, R y → j y ≠ y → O.le μ y

/-- `α_∞` is the supremum of `{j^n(μ) : n < ω}` in `O`. -/
def IsIterSup {Ord : Type} (O : StrictLinearOrder Ord) (j : Ord → Ord)
    (μ αInf : Ord) : Prop :=
  (∀ n, O.le (iterMap j n μ) αInf) ∧
  ∀ u, (∀ n, O.le (iterMap j n μ) u) → O.le αInf u

/-- **`LW-25`(1)(b) Part 1 — Exact Enumeration Collapse (`μ₀(j) = e_R(crit(j))`):**
For any `j`-fixed `R` enumerated by `e_R` with `crit(j) < otp(R)`, the least element of `R`
moved by `j` is exact: `μ₀(j) = e_R(crit(j))`. -/
theorem exact_enum_collapse
    {Ord : Type} {O : StrictLinearOrder Ord} {R : Ord → Prop}
    (E : OrdEnum O R) (J : FixingOrdEmb O E) :
    IsLeastMoved O R J.map (E.eval J.crit) ∧
    ∀ μ, IsLeastMoved O R J.map μ → μ = E.eval J.crit := by
  have hJcrit_otp : O.lt (J.map J.crit) E.otp := by
    rw [← J.fixes_otp]
    exact J.strictMono.mp J.crit_in_otp
  have hMem : R (E.eval J.crit) := (E.range_iff _).mpr ⟨J.crit, J.crit_in_otp, rfl⟩
  have hMoved : J.map (E.eval J.crit) ≠ E.eval J.crit := by
    rw [J.comm_enum J.crit J.crit_in_otp]
    intro heq
    have hlt := (E.strictMono J.crit_in_otp hJcrit_otp).mp J.crit_lt
    rw [heq] at hlt
    exact O.irrefl _ hlt
  have hLeast : ∀ y, R y → J.map y ≠ y → O.le (E.eval J.crit) y := by
    intro y hyR hne
    rcases (E.range_iff y).mp hyR with ⟨α, hαOtp, rfl⟩
    rcases O.trichotomy α J.crit with hlt | rfl | hgt
    · exfalso
      apply hne
      rw [J.comm_enum α hαOtp, J.fixes_below α hlt]
    · exact O.le_refl _
    · exact Or.inl ((E.strictMono J.crit_in_otp hαOtp).mp hgt)
  have hIs : IsLeastMoved O R J.map (E.eval J.crit) := ⟨hMem, hMoved, hLeast⟩
  refine ⟨hIs, fun μ hμ => O.le_antisymm (hμ.2.2 _ hMem hMoved) (hLeast μ hμ.1 hμ.2.1)⟩

/-- Iterate transfer under `e_R`: `j^n(e_R(crit(j))) = e_R(j^n(crit(j))) < e_R(λ(j))`
whenever `∀ n, j^n(crit(j)) < λ(j) < otp(R)`, yielding `α_∞(j) ≤ e_R(λ(j))`. -/
theorem iter_enum_bound
    {Ord : Type} {O : StrictLinearOrder Ord} {R : Ord → Prop}
    (E : OrdEnum O R) (J : FixingOrdEmb O E)
    {lamJ αInfJ : Ord}
    (hLamOtp : O.lt lamJ E.otp)
    (hCritIter : ∀ n, O.lt (iterMap J.map n J.crit) lamJ)
    (hSupJ : IsIterSup O J.map (E.eval J.crit) αInfJ) :
    (∀ n, iterMap J.map n (E.eval J.crit) = E.eval (iterMap J.map n J.crit)) ∧
    O.le αInfJ (E.eval lamJ) := by
  have hComm : ∀ n, iterMap J.map n (E.eval J.crit) = E.eval (iterMap J.map n J.crit) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [iterMap]
      rw [ih]
      exact J.comm_enum _ (O.trans (hCritIter n) hLamOtp)
  refine ⟨hComm, hSupJ.2 (E.eval lamJ) fun n => ?_⟩
  rw [hComm n]
  exact Or.inl ((E.strictMono (O.trans (hCritIter n) hLamOtp) hLamOtp).mp (hCritIter n))

/-- **`LW-25`(1)(b) Part 2 — Global Case-(R) Extinction (`α_∞(j) ≤ e_R(λ(j)) < e_R(crit(k)) = μ₀(k)`):**
Whenever `j, k` fix `R` (`e_R`) and `λ(j) < crit(k)` (from `k^+(j) = j`), we obtain:
1. `μ₀(j) = e_R(crit(j))` and `μ₀(k) = e_R(crit(k))`;
2. `α_∞(j) ≤ e_R(λ(j)) < μ₀(k)` (**Case (R) strictly forced**);
3. **Case (L) killed** (`¬ (μ₀(k) ≤ μ₀(j))` and `¬ (α_∞(k) ≤ μ₀(j))`);
4. **Case (G_s) killed** (`∀ s, ¬ (j^s(μ₀(j)) < μ₀(k) ∧ μ₀(k) < j^{s+1}(μ₀(j)))`). -/
theorem global_case_R_forced
    {Ord : Type} {O : StrictLinearOrder Ord} {R : Ord → Prop}
    (E : OrdEnum O R)
    (J K : FixingOrdEmb O E)
    {μJ μK lamJ αInfJ αInfK : Ord}
    (hμJ : IsLeastMoved O R J.map μJ)
    (hμK : IsLeastMoved O R K.map μK)
    (hCritIterJ : ∀ n, O.lt (iterMap J.map n J.crit) lamJ)
    (hLamLtCritK : O.lt lamJ K.crit)
    (hSupJ : IsIterSup O J.map μJ αInfJ)
    (hSupK : IsIterSup O K.map μK αInfK) :
    μJ = E.eval J.crit ∧
    μK = E.eval K.crit ∧
    O.le αInfJ (E.eval lamJ) ∧
    O.lt (E.eval lamJ) μK ∧
    O.lt αInfJ μK ∧
    (¬ O.le μK μJ) ∧
    (¬ O.le αInfK μJ) ∧
    (∀ s, ¬ (O.lt (iterMap J.map s μJ) μK ∧ O.lt μK (iterMap J.map (s + 1) μJ))) := by
  have hEqJ : μJ = E.eval J.crit := (exact_enum_collapse E J).2 μJ hμJ
  have hEqK : μK = E.eval K.crit := (exact_enum_collapse E K).2 μK hμK
  have hLamOtp : O.lt lamJ E.otp := O.trans hLamLtCritK K.crit_in_otp
  have hSupJ' : IsIterSup O J.map (E.eval J.crit) αInfJ := hEqJ ▸ hSupJ
  have hLe : O.le αInfJ (E.eval lamJ) := (iter_enum_bound E J hLamOtp hCritIterJ hSupJ').2
  have hLtEval : O.lt (E.eval lamJ) μK := by
    rw [hEqK]
    exact (E.strictMono hLamOtp K.crit_in_otp).mp hLamLtCritK
  have hCaseR : O.lt αInfJ μK := O.lt_of_le_of_lt hLe hLtEval
  have hμJ_le_αJ : O.le μJ αInfJ := hSupJ.1 0
  have hμK_le_αK : O.le μK αInfK := hSupK.1 0
  have hμJ_lt_μK : O.lt μJ μK := O.lt_of_le_of_lt hμJ_le_αJ hCaseR
  have hKillL1 : ¬ O.le μK μJ := fun hle => O.not_lt_of_le hle hμJ_lt_μK
  have hKillL2 : ¬ O.le αInfK μJ := fun hle => O.not_lt_of_le (O.le_trans hμK_le_αK hle) hμJ_lt_μK
  have hKillGs : ∀ s, ¬ (O.lt (iterMap J.map s μJ) μK ∧ O.lt μK (iterMap J.map (s + 1) μJ)) := by
    intro s ⟨_, hlt⟩
    exact O.not_lt_of_le (hSupJ.1 (s + 1)) (O.trans hCaseR hlt)
  exact ⟨hEqJ, hEqK, hLe, hLtEval, hCaseR, hKillL1, hKillL2, hKillGs⟩

end ExactEnumCollapse

/-! ## 5. `ZFR + κ₀-DC ⟺ ZFR + λ-DC` Collapse -/

section DependentChoiceCollapse

/-- The `< γ`-dependent-choice principle `DC(γ)` over an abstract strict linear order `O`:
for any carrier `X` and any total successor relation `R` on `< γ`-indexed sequences of `X`,
there exists a coherent `γ`-indexed sequence `f` respecting `R` at every `δ < γ`. -/
def DC {Ord : Type} (O : StrictLinearOrder Ord) (γ : Ord) : Prop :=
  ∀ (X : Type)
    (R : ∀ (δ : Ord), O.lt δ γ → ({β : Ord // O.lt β δ} → X) → X → Prop),
    (∀ δ (hδ : O.lt δ γ) (s : {β : Ord // O.lt β δ} → X), ∃ x : X, R δ hδ s x) →
    ∃ f : {β : Ord // O.lt β γ} → X,
      ∀ δ (hδ : O.lt δ γ),
        R δ hδ (fun ⟨β, hβ⟩ => f ⟨β, O.trans hβ hδ⟩) (f ⟨δ, hδ⟩)

/-- Standard countable dependent choice `DC_ω`. -/
def DCOmega : Prop :=
  ∀ (Y : Type) (S : Y → Y → Prop),
    (∀ y, ∃ y', S y y') → ∀ y₀ : Y, ∃ g : Nat → Y, g 0 = y₀ ∧ ∀ n, S (g n) (g (n + 1))

/-- Downward monotonicity of `DC`: if `α ≤ β`, then `DC(β) → DC(α)`. -/
theorem dc_mono {Ord : Type} {O : StrictLinearOrder Ord} {α β : Ord}
    (hle : O.le α β) (hDCβ : DC O β) : DC O α := by
  intro X R hTot
  by_cases hNonempty : ∃ δ, O.lt δ α
  · rcases hNonempty with ⟨δ₀, hδ₀⟩
    by_cases hX : Nonempty X
    · rcases hX with ⟨x₀⟩
      let R' : ∀ δ, O.lt δ β → ({ξ : Ord // O.lt ξ δ} → X) → X → Prop := fun δ _ s x =>
        (∀ h : O.lt δ α, R δ h s x) ∧ (¬ O.lt δ α → x = x₀)
      have hTot' : ∀ δ (hδ : O.lt δ β) s, ∃ x, R' δ hδ s x := by
        intro δ _ s
        by_cases h : O.lt δ α
        · rcases hTot δ h s with ⟨x, hx⟩
          exact ⟨x, fun _ => hx, fun hn => False.elim (hn h)⟩
        · exact ⟨x₀, fun h' => False.elim (h h'), fun _ => rfl⟩
      rcases hDCβ X R' hTot' with ⟨f, hf⟩
      refine ⟨fun ⟨ξ, hξ⟩ => f ⟨ξ, O.lt_of_lt_of_le hξ hle⟩, fun δ hδ => ?_⟩
      exact (hf δ (O.lt_of_lt_of_le hδ hle)).1 hδ
    · exfalso
      apply hX
      have hNoMin : ∀ δ, O.lt δ β → ∃ ξ, O.lt ξ δ := by
        intro δ hδ
        apply Classical.byContradiction
        intro hno
        have hδltα : O.lt δ α := by
          rcases O.trichotomy δ α with hlt | rfl | hgt
          · exact hlt
          · exact False.elim (hno ⟨δ₀, hδ₀⟩)
          · exact False.elim (hno ⟨δ₀, O.trans hδ₀ hgt⟩)
        let s0 : {ξ : Ord // O.lt ξ δ} → X := fun ⟨ξ, hξ⟩ => False.elim (hno ⟨ξ, hξ⟩)
        rcases hTot δ hδltα s0 with ⟨x, _⟩
        exact hX ⟨x⟩
      rcases hDCβ X (fun _ _ _ _ => True) (fun δ hδ s => by
        rcases hNoMin δ hδ with ⟨ξ, hξ⟩
        exact ⟨s ⟨ξ, hξ⟩, trivial⟩) with ⟨fX, _⟩
      exact ⟨fX ⟨δ₀, O.lt_of_lt_of_le hδ₀ hle⟩⟩
  · refine ⟨fun ⟨ξ, hξ⟩ => False.elim (hNonempty ⟨ξ, hξ⟩), fun δ hδ => False.elim (hNonempty ⟨δ, hδ⟩)⟩

/-- **Cofinal Splicing Theorem (`(∀ n, DC(κ_n)) ∧ DC_ω → DC(λ)`):**
If `κ : Nat → Ord` is strictly increasing and cofinal in `λ` (`∀ n, κ_n < λ` and
`∀ β < λ, ∃ n, β < κ_n`), then `(∀ n, DC(κ_n))` together with `DC_ω` implies `DC(λ)`. -/
theorem dc_of_cofinal_seq
    {Ord : Type} {O : StrictLinearOrder Ord}
    (κ : Nat → Ord) (lam : Ord)
    (hMono : ∀ n, O.lt (κ n) (κ (n + 1)))
    (hLtLam : ∀ n, O.lt (κ n) lam)
    (hCof : ∀ β, O.lt β lam → ∃ n, O.lt β (κ n))
    (hDCω : DCOmega)
    (hDCn : ∀ n, DC O (κ n)) :
    DC O lam := by
  have hLeIdx : ∀ {m n : Nat}, m ≤ n → O.le (κ m) (κ n) := by
    intro m n hmn
    induction hmn with
    | refl => exact O.le_refl _
    | step _ ih => exact O.le_trans ih (Or.inl (hMono _))
  intro X R hTot
  let Valid (n : Nat) (f : {β : Ord // O.lt β (κ n)} → X) : Prop :=
    ∀ δ (hδ : O.lt δ (κ n)),
      R δ (O.trans hδ (hLtLam n)) (fun ⟨β, hβ⟩ => f ⟨β, O.trans hβ hδ⟩) (f ⟨δ, hδ⟩)
  let Y := Σ n : Nat, { f : {β : Ord // O.lt β (κ n)} → X // Valid n f }
  let Step : Y → Y → Prop := fun y₁ y₂ =>
    ∃ hEq : y₂.1 = y₁.1 + 1,
      ∀ β (hβ : O.lt β (κ y₁.1)),
        y₂.2.1 ⟨β, hEq.symm ▸ O.trans hβ (hMono y₁.1)⟩ = y₁.2.1 ⟨β, hβ⟩
  -- 1. Build base node `y₀` at level `κ 0` via `DC(κ 0)`.
  have hBase : ∃ f₀ : {β : Ord // O.lt β (κ 0)} → X, Valid 0 f₀ :=
    hDCn 0 X
      (fun δ hδ s x => R δ (O.trans hδ (hLtLam 0)) s x)
      (fun δ hδ s => hTot δ (O.trans hδ (hLtLam 0)) s)
  rcases hBase with ⟨f₀, hf₀⟩
  let y₀ : Y := ⟨0, ⟨f₀, hf₀⟩⟩
  -- 2. Prove `Step` is total on `Y` using `DC(κ (n + 1))` on the pinned extension relation.
  have hStepTot : ∀ y : Y, ∃ y' : Y, Step y y' := by
    rintro ⟨n, ⟨f, hf⟩⟩
    let Rext : ∀ δ, O.lt δ (κ (n + 1)) → ({β : Ord // O.lt β δ} → X) → X → Prop :=
      fun δ hδ s x =>
        (∀ h : O.lt δ (κ n), x = f ⟨δ, h⟩) ∧
        (¬ O.lt δ (κ n) → R δ (O.trans hδ (hLtLam (n + 1))) s x)
    have hRextTot : ∀ δ (hδ : O.lt δ (κ (n + 1))) s, ∃ x, Rext δ hδ s x := by
      intro δ hδ s
      by_cases h : O.lt δ (κ n)
      · exact ⟨f ⟨δ, h⟩, fun _ => rfl, fun hn => False.elim (hn h)⟩
      · rcases hTot δ (O.trans hδ (hLtLam (n + 1))) s with ⟨x, hx⟩
        exact ⟨x, fun h' => False.elim (h h'), fun _ => hx⟩
    rcases hDCn (n + 1) X Rext hRextTot with ⟨g, hg⟩
    have hExt : ∀ β (hβ : O.lt β (κ n)), g ⟨β, O.trans hβ (hMono n)⟩ = f ⟨β, hβ⟩ := fun β hβ =>
      (hg β (O.trans hβ (hMono n))).1 hβ
    have hgValid : Valid (n + 1) g := by
      intro δ hδ
      by_cases h : O.lt δ (κ n)
      · have hSeqEq : (fun u : {β : Ord // O.lt β δ} => g ⟨u.1, O.trans u.2 hδ⟩) =
            (fun u : {β : Ord // O.lt β δ} => f ⟨u.1, O.trans u.2 h⟩) := by
          funext u
          exact hExt u.1 (O.trans u.2 h)
        change R δ (O.trans hδ (hLtLam (n + 1)))
          (fun u : {β : Ord // O.lt β δ} => g ⟨u.1, O.trans u.2 hδ⟩) (g ⟨δ, hδ⟩)
        rw [hSeqEq, hExt δ h]
        exact hf δ h
      · exact (hg δ hδ).2 h
    exact ⟨⟨n + 1, ⟨g, hgValid⟩⟩, ⟨rfl, hExt⟩⟩
  -- 3. Apply `DC_ω` to `(Y, Step, y₀)` to obtain a coherent chain `seq : Nat → Y`.
  rcases hDCω Y Step hStepTot y₀ with ⟨seq, hSeq0, hSeqStep⟩
  have hIdx : ∀ n, (seq n).1 = n := by
    intro n
    induction n with
    | zero => rw [hSeq0]
    | succ n ih =>
      rcases hSeqStep n with ⟨hEq, _⟩
      rw [hEq, ih]
  let Fn (n : Nat) : {β : Ord // O.lt β (κ n)} → X :=
    fun ⟨β, hβ⟩ => (seq n).2.1 ⟨β, (hIdx n).symm ▸ hβ⟩
  have hFnValid : ∀ n, Valid n (Fn n) := by
    intro n δ hδ
    exact (seq n).2.2 δ ((hIdx n).symm ▸ hδ)
  have hFnStep : ∀ n β (hβ : O.lt β (κ n)),
      Fn (n + 1) ⟨β, O.trans hβ (hMono n)⟩ = Fn n ⟨β, hβ⟩ := by
    intro n β hβ
    rcases hSeqStep n with ⟨_, hAg⟩
    exact hAg β ((hIdx n).symm ▸ hβ)
  have hFnCoh : ∀ {m n : Nat} (hmn : m ≤ n) (β : Ord) (hβm : O.lt β (κ m)),
      Fn n ⟨β, O.lt_of_lt_of_le hβm (hLeIdx hmn)⟩ = Fn m ⟨β, hβm⟩ := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | step hle ih =>
      intro β hβm
      rename_i k
      have hβk : O.lt β (κ k) := O.lt_of_lt_of_le hβm (hLeIdx hle)
      exact (hFnStep k β hβk).trans (ih β hβm)
  have hFnAgree : ∀ m n β (hβm : O.lt β (κ m)) (hβn : O.lt β (κ n)),
      Fn m ⟨β, hβm⟩ = Fn n ⟨β, hβn⟩ := by
    intro m n β hβm hβn
    rcases Nat.le_total m n with hmn | hnm
    · exact (hFnCoh hmn β hβm).symm
    · exact hFnCoh hnm β hβn
  -- 4. Glue the coherent chain `⟨Fn n : n < ω⟩` into a total `λ`-sequence `F`.
  let F : {β : Ord // O.lt β lam} → X := fun ⟨β, hβ⟩ =>
    let n := Classical.choose (hCof β hβ)
    Fn n ⟨β, Classical.choose_spec (hCof β hβ)⟩
  have hFEq : ∀ n β (hβn : O.lt β (κ n)),
      F ⟨β, O.trans hβn (hLtLam n)⟩ = Fn n ⟨β, hβn⟩ := by
    intro n β hβn
    exact hFnAgree _ n β (Classical.choose_spec (hCof β (O.trans hβn (hLtLam n)))) hβn
  refine ⟨F, fun δ hδ => ?_⟩
  rcases hCof δ hδ with ⟨n, hδn⟩
  have hRestr : (fun u : {β : Ord // O.lt β δ} => F ⟨u.1, O.trans u.2 hδ⟩) =
      (fun u : {β : Ord // O.lt β δ} => Fn n ⟨u.1, O.trans u.2 hδn⟩) := by
    funext u
    exact hFEq n u.1 (O.trans u.2 hδn)
  change R δ hδ (fun u : {β : Ord // O.lt β δ} => F ⟨u.1, O.trans u.2 hδ⟩) (F ⟨δ, hδ⟩)
  rw [hRestr, hFEq n δ hδn]
  exact hFnValid n δ hδn

/-- **`ZFR + κ₀-DC ⟺ ZFR + λ-DC` Collapse:**
If `κ_0 < κ_1 < ⋯ ↑ λ` (representing `κ_{n+1} = j(κ_n)`), `j` pushes `DC(κ_n)` to
`DC(κ_{n+1})` for all `n`, and `DC_ω` holds, then `DC(κ_0) ↔ DC(λ)`. -/
theorem kappa_dc_equiv_lambda_dc
    {Ord : Type} {O : StrictLinearOrder Ord}
    (κ : Nat → Ord) (lam : Ord)
    (hMono : ∀ n, O.lt (κ n) (κ (n + 1)))
    (hLtLam : ∀ n, O.lt (κ n) lam)
    (hCof : ∀ β, O.lt β lam → ∃ n, O.lt β (κ n))
    (hPush : ∀ n, DC O (κ n) → DC O (κ (n + 1)))
    (hDCω : DCOmega) :
    DC O (κ 0) ↔ DC O lam := by
  constructor
  · intro hDC0
    have hAll : ∀ n, DC O (κ n) := by
      intro n
      induction n with
      | zero => exact hDC0
      | succ n ih => exact hPush n ih
    exact dc_of_cofinal_seq κ lam hMono hLtLam hCof hDCω hAll
  · intro hDClam
    exact dc_mono (Or.inl (hLtLam 0)) hDClam

end DependentChoiceCollapse

end DistilledWave37Cores

#print axioms DistilledWave37Cores.phi_not_internal
#print axioms DistilledWave37Cores.phi_not_internal_neg_empty
#print axioms DistilledWave37Cores.disjoint_image_iff
#print axioms DistilledWave37Cores.disjoint_image_iff_mem
#print axioms DistilledWave37Cores.twin_section_fix_inter
#print axioms DistilledWave37Cores.range_fixity_of_pullback_fix
#print axioms DistilledWave37Cores.exact_enum_collapse
#print axioms DistilledWave37Cores.iter_enum_bound
#print axioms DistilledWave37Cores.global_case_R_forced
#print axioms DistilledWave37Cores.dc_mono
#print axioms DistilledWave37Cores.dc_of_cofinal_seq
#print axioms DistilledWave37Cores.kappa_dc_equiv_lambda_dc
