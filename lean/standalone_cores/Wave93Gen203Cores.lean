set_option genInjectivity false

/-!
# Wave 93 Gen-203 Zero-Axiom Standalone Cores (213th Core, 136th Structural Audit)
(`Track XXXI`, `LW-617`–`LW-619`)

Constructive, strictly zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`)
combinatorial core, 136th adversarial structural audit (`Single1ExtAllNatVSigmaOAndMeasureEscape`),
and master kernel synthesis for the single `1-ext(κ, H, p)` witness
All-`n` `V_{σ_O + n} ≺ V_{σ_O + n}` (including `V_{σ_O + 3} ≺ V_{σ_O + 3}`),
`r₀`-fixed least-measure interval refutation & dichotomy on `σ_O`, and
`r₀`-fixed self-embedding critical-point exclusion on `[ρ ∅, σ_O)`.
-/

namespace Wave93Gen203T1

/-- Constructive model of a single `1-ext(κ, H, p)` orbit-supremum tower:
    `rho0 < sigmaO`, `r0` strictly increases every point in `[rho0, sigmaO)` while
    fixing `sigmaO` and all finite successor levels `sigmaO + n`. -/
structure AllNatVSigmaOSystem where
  rho0 : Nat
  sigmaO : Nat
  h_lt : rho0 < sigmaO
  r0 : Nat → Nat
  h_strict_interval : ∀ α, rho0 ≤ α → α < sigmaO → α < r0 α ∧ r0 α < sigmaO
  h_fixes_sigmaO : r0 sigmaO = sigmaO
  h_fixes_succ_above : ∀ n, r0 (sigmaO + n) = sigmaO + n → r0 (sigmaO + (n + 1)) = sigmaO + (n + 1)
  h_mono_below : ∀ α β, α < sigmaO → β < sigmaO → α < β → r0 α < r0 β
  h_below_rho0 : ∀ α, α < rho0 → r0 α < rho0

/-- Zero-axiom finite successor iteration `iterSuccNat n x = x + n`. -/
def iterSuccNat : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iterSuccNat n x + 1

theorem iterSuccNat_eq_add (n x : Nat) : iterSuccNat n x = x + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change iterSuccNat k x + 1 = x + (k + 1)
    rw [ih]
    rfl

/-- Theorem 1a (`LW-617`): Every finite successor `σ_O + n` is fixed by `r₀`. -/
theorem r0_fixes_all_nat_succ (S : AllNatVSigmaOSystem) :
    ∀ n : Nat, S.r0 (iterSuccNat n S.sigmaO) = iterSuccNat n S.sigmaO := by
  intro n
  rw [iterSuccNat_eq_add]
  induction n with
  | zero => exact S.h_fixes_sigmaO
  | succ k ih => exact S.h_fixes_succ_above k ih

/-- Theorem 1b (`LW-617`): Explicit `n = 3` (`V_{σ_O + 3}`) fixedness instantiation. -/
theorem r0_fixes_sigmaO_plus_three (S : AllNatVSigmaOSystem) :
    S.r0 (iterSuccNat 3 S.sigmaO) = iterSuccNat 3 S.sigmaO :=
  r0_fixes_all_nat_succ S 3

/-- Theorem 1c: Strict interval non-fixedness on `[ρ ∅, σ_O)`. -/
theorem no_r0_fixed_in_orbit_interval (S : AllNatVSigmaOSystem) :
    ∀ α, S.rho0 ≤ α → α < S.sigmaO → S.r0 α = α → False := by
  intro α hge hlt hfix
  have hst := (S.h_strict_interval α hge hlt).1
  rw [hfix] at hst
  exact Nat.lt_irrefl α hst

/-- Iterated action of `r₀` on natural numbers. -/
def iterR0 (r0 : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => r0 (iterR0 r0 n x)

/-- Every finite iterate of `r₀` starting at `ρ ∅` stays strictly inside `[ρ ∅, σ_O)`. -/
theorem iterR0_rho0_in_interval (S : AllNatVSigmaOSystem) :
    ∀ n : Nat, S.rho0 ≤ iterR0 S.r0 n S.rho0 ∧ iterR0 S.r0 n S.rho0 < S.sigmaO := by
  intro n
  induction n with
  | zero =>
    exact ⟨Nat.le_refl S.rho0, S.h_lt⟩
  | succ k ih =>
    have hst := S.h_strict_interval (iterR0 S.r0 k S.rho0) ih.1 ih.2
    exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt hst.1), hst.2⟩

/-- Strict ascent of the `r₀`-orbit of `ρ ∅`. -/
theorem iterR0_rho0_strict_step (S : AllNatVSigmaOSystem) (n : Nat) :
    iterR0 S.r0 n S.rho0 < iterR0 S.r0 (n + 1) S.rho0 := by
  have hb := iterR0_rho0_in_interval S n
  exact (S.h_strict_interval (iterR0 S.r0 n S.rho0) hb.1 hb.2).1

/-- Monotonicity of `iterR0` along strict index order. -/
theorem iterR0_rho0_strict_mono (S : AllNatVSigmaOSystem) {m n : Nat} (h : m < n) :
    iterR0 S.r0 m S.rho0 < iterR0 S.r0 n S.rho0 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m h)
  | succ k ih =>
    have hstep := iterR0_rho0_strict_step S k
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt => exact Nat.lt_trans (ih hlt) hstep
    | inr heq =>
      rw [heq]
      exact hstep

/-- Predicate expressing that `β₀` is the least member of `U` below `σ_O`. -/
def IsLeastIn (U : Nat → Prop) (β0 : Nat) : Prop :=
  U β0 ∧ ∀ β, β < β0 → ¬ U β

/-- `r₀`-invariance of a predicate `U` on `σ_O` via elementary preservation of `β ∈ U`
    and its leastness witness. -/
def IsR0FixedMeasure (S : AllNatVSigmaOSystem) (U : Nat → Prop) : Prop :=
  ∀ β0, β0 < S.sigmaO → IsLeastIn U β0 → IsLeastIn U (S.r0 β0)

/-- Theorem 2a (`LW-617`, `⊢ False`): No `r₀`-fixed measure/predicate on `σ_O` can have
    its least element `β₀` inside `[ρ ∅, σ_O)`. -/
theorem no_r0_fixed_measure_least_in_interval (S : AllNatVSigmaOSystem)
    (U : Nat → Prop) (hfix : IsR0FixedMeasure S U)
    (β0 : Nat) (hge : S.rho0 ≤ β0) (hlt : β0 < S.sigmaO) (hleast : IsLeastIn U β0) :
    False := by
  have hleast_r0 : IsLeastIn U (S.r0 β0) := hfix β0 hlt hleast
  have hlt_r0 : β0 < S.r0 β0 := (S.h_strict_interval β0 hge hlt).1
  exact hleast_r0.2 β0 hlt_r0 hleast.1

/-- Constructive least-element finder on `{0, ..., bound - 1}` for any decidable predicate. -/
theorem exists_least_or_none (P : Nat → Bool) :
    ∀ bound : Nat, (∃ β, β < bound ∧ P β = true ∧ ∀ α, α < β → P α = false) ∨
                   (∀ β, β < bound → P β = false) := by
  intro bound
  induction bound with
  | zero =>
    exact Or.inr (fun β h => False.elim (Nat.not_lt_zero β h))
  | succ k ih =>
    cases ih with
    | inl hex =>
      cases hex with
      | intro β hβ =>
        exact Or.inl ⟨β, Nat.lt_succ_of_lt hβ.1, hβ.2.1, hβ.2.2⟩
    | inr hnone =>
      cases hpk : P k with
      | true =>
        exact Or.inl ⟨k, Nat.lt_succ_self k, hpk, hnone⟩
      | false =>
        refine Or.inr ?_
        intro β hlt
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
        | inl hlt' => exact hnone β hlt'
        | inr heq =>
          rw [heq]
          exact hpk

/-- Theorem 2b (`LW-617` Dichotomy): Every decidable `r₀`-fixed measure on `σ_O`
    either already hits strictly below `ρ ∅`, or is completely empty on `σ_O`. -/
theorem r0_fixed_measure_dichotomy (S : AllNatVSigmaOSystem)
    (P : Nat → Bool) (hfix : IsR0FixedMeasure S (fun x => P x = true)) :
    (∃ β0, β0 < S.rho0 ∧ P β0 = true) ∨ (∀ β, β < S.sigmaO → P β = false) := by
  cases exists_least_or_none P S.sigmaO with
  | inr hnone => exact Or.inr hnone
  | inl hex =>
    cases hex with
    | intro β0 hβ0 =>
      cases Nat.lt_or_ge β0 S.rho0 with
      | inl hlt_rho => exact Or.inl ⟨β0, hlt_rho, hβ0.2.1⟩
      | inr hge_rho =>
        have hleast : IsLeastIn (fun x => P x = true) β0 := by
          refine ⟨hβ0.2.1, ?_⟩
          intro α hα htrue
          have hfalse := hβ0.2.2 α hα
          rw [htrue] at hfalse
          cases hfalse
        exact False.elim (no_r0_fixed_measure_least_in_interval S (fun x => P x = true) hfix β0 hge_rho hβ0.1 hleast)

/-- Critical point predicate for a self-map `e : Nat → Nat` on `σ_O`. -/
def IsCriticalAt (e : Nat → Nat) (δ : Nat) : Prop :=
  e δ ≠ δ ∧ ∀ α, α < δ → e α = α

/-- `r₀`-fixedness of a self-embedding `e` preserves critical-point witnesshood. -/
def IsR0FixedSelfEmb (S : AllNatVSigmaOSystem) (e : Nat → Nat) : Prop :=
  ∀ δ, δ < S.sigmaO → IsCriticalAt e δ → IsCriticalAt e (S.r0 δ)

/-- Theorem 3 (`LW-617`, `⊢ False`): No `r₀`-fixed self-embedding `e` on `V_{σ_O}`
    can have its critical point `δ` inside `[ρ ∅, σ_O)`. -/
theorem no_r0_fixed_self_emb_crit_in_interval (S : AllNatVSigmaOSystem)
    (e : Nat → Nat) (hfix : IsR0FixedSelfEmb S e)
    (δ : Nat) (hge : S.rho0 ≤ δ) (hlt : δ < S.sigmaO) (hcrit : IsCriticalAt e δ) :
    False := by
  have hcrit_r0 : IsCriticalAt e (S.r0 δ) := hfix δ hlt hcrit
  have hlt_r0 : δ < S.r0 δ := (S.h_strict_interval δ hge hlt).1
  exact hcrit.1 (hcrit_r0.2 δ hlt_r0)

/-- Equivalently, any `r₀`-fixed self-embedding `e` with a critical point `δ < σ_O`
    must have `δ < ρ ∅`. -/
theorem r0_fixed_self_emb_crit_forced_below_rho0 (S : AllNatVSigmaOSystem)
    (e : Nat → Nat) (hfix : IsR0FixedSelfEmb S e)
    (δ : Nat) (hlt : δ < S.sigmaO) (hcrit : IsCriticalAt e δ) :
    δ < S.rho0 := by
  cases Nat.lt_or_ge δ S.rho0 with
  | inl h => exact h
  | inr hge =>
    exact False.elim (no_r0_fixed_self_emb_crit_in_interval S e hfix δ hge hlt hcrit)

/-- A concrete zero-axiom witness of `AllNatVSigmaOSystem` where `[ρ ∅, σ_O)` is
    represented by a strictly ascending `r₀` below a limit ceiling (modeling nonstandard
    or transfinite supremum via a finite-step witness on an arbitrary ceiling `N`). -/
def stepShift (k x : Nat) : Nat :=
  match Nat.decLt x k with
  | isTrue _ => x + 1
  | isFalse _ => x

theorem finite_step_strict_shift_witness (k : Nat) :
    ∃ r0 : Nat → Nat,
      (∀ α, α < k → α < r0 α ∧ r0 α ≤ k) ∧
      (∀ n, r0 (k + 1 + n) = k + 1 + n) := by
  refine ⟨stepShift k, ?_, ?_⟩
  · intro α hlt
    unfold stepShift
    cases h : Nat.decLt α k with
    | isTrue _ => exact ⟨Nat.lt_succ_self α, hlt⟩
    | isFalse hnot => exact False.elim (hnot hlt)
  · intro n
    unfold stepShift
    cases h : Nat.decLt (k + 1 + n) k with
    | isTrue hlt =>
      have h1 : k ≤ k + 1 + n := Nat.le_trans (Nat.le_succ k) (Nat.le_add_right (k + 1) n)
      exact False.elim (Nat.not_lt_of_ge h1 hlt)
    | isFalse _ => rfl

end Wave93Gen203T1

namespace Wave93Gen203T2

/-!
## 136th Adversarial Structural Audit (`LW-618`)
Concrete zero-axiom escape & sharpness model `Single1ExtAllNatVSigmaOAndMeasureEscape`
showing that:
1. All positive Track XXXI consequences (fixed `σ_O + n` tower for all `n`, including `σ_O + 3`,
   strict upward shift on `[ρ ∅, σ_O)`, no `r₀`-fixed least measure in `[ρ ∅, σ_O)`, and
   no `r₀`-fixed self-embedding critical point in `[ρ ∅, σ_O)`) are jointly consistent
   without yielding a global contradiction (`+0` global refutation).
2. Dropping `r₀`-fixedness immediately allows BOTH a measure with least element in `[ρ ∅, σ_O)`
   AND a self-embedding with critical point in `[ρ ∅, σ_O)` (sharpness).
3. An `r₀`-fixed measure hitting below `ρ ∅` and an `r₀`-fixed self-embedding with critical
   point below `ρ ∅` BOTH coexist cleanly with the entire `V_{σ_O + n}` tower!
-/

/-- Explicit discrete ordinal carrier for the 136th audit escape model:
    - `below0`, `below1`: ordinals strictly below `ρ ∅`
    - `orbit k`: `ρ(k)` for `k : Nat`, strictly ascending inside `[ρ ∅, σ_O)`
    - `tower n`: `σ_O + n` for `n : Nat` (fixed by `r₀` for all `n`, incl. `n = 3`) -/
inductive Ord93 where
  | below0 : Ord93
  | below1 : Ord93
  | orbit : Nat → Ord93
  | tower : Nat → Ord93

/-- Strict order on `Ord93` (exhaustive matches only, zero wildcards). -/
def lt93 : Ord93 → Ord93 → Prop
  | Ord93.below0, Ord93.below0 => False
  | Ord93.below0, Ord93.below1 => True
  | Ord93.below0, Ord93.orbit _ => True
  | Ord93.below0, Ord93.tower _ => True
  | Ord93.below1, Ord93.below0 => False
  | Ord93.below1, Ord93.below1 => False
  | Ord93.below1, Ord93.orbit _ => True
  | Ord93.below1, Ord93.tower _ => True
  | Ord93.orbit _, Ord93.below0 => False
  | Ord93.orbit _, Ord93.below1 => False
  | Ord93.orbit m, Ord93.orbit n => m < n
  | Ord93.orbit _, Ord93.tower _ => True
  | Ord93.tower _, Ord93.below0 => False
  | Ord93.tower _, Ord93.below1 => False
  | Ord93.tower _, Ord93.orbit _ => False
  | Ord93.tower m, Ord93.tower n => m < n

/-- The `r₀` shift map on `Ord93` (`map1`): fixes `below0`, `below1`, and every `tower n`,
    while strictly shifting `orbit k ↦ orbit (k + 1)` inside `[ρ ∅, σ_O)`. -/
def map1 : Ord93 → Ord93
  | Ord93.below0 => Ord93.below0
  | Ord93.below1 => Ord93.below1
  | Ord93.orbit k => Ord93.orbit (k + 1)
  | Ord93.tower n => Ord93.tower n

/-- A secondary `r₀`-fixed self-embedding (`map2`) whose critical point is `below0 < ρ ∅`
    (`below0 ↦ below1`, fixing `below1`, shifting `orbit k ↦ orbit (k + 1)`, fixing `tower n`). -/
def map2 : Ord93 → Ord93
  | Ord93.below0 => Ord93.below1
  | Ord93.below1 => Ord93.below1
  | Ord93.orbit k => Ord93.orbit (k + 1)
  | Ord93.tower n => Ord93.tower n

/-- A non-`r₀`-fixed self-map (`map_nonfixed`) whose critical point is `orbit 0 = ρ ∅`,
    witnessing sharpness of the `r₀`-fixedness hypothesis. -/
def map_nonfixed : Ord93 → Ord93
  | Ord93.below0 => Ord93.below0
  | Ord93.below1 => Ord93.below1
  | Ord93.orbit k => Ord93.orbit (k + 1)
  | Ord93.tower n => Ord93.tower n

/-- `lt93` is irreflexive. -/
theorem lt93_irrefl : ∀ x : Ord93, ¬ lt93 x x
  | Ord93.below0 => fun h => h
  | Ord93.below1 => fun h => h
  | Ord93.orbit k => Nat.lt_irrefl k
  | Ord93.tower n => Nat.lt_irrefl n

/-- `lt93` is transitive. -/
theorem lt93_trans : ∀ {x y z : Ord93}, lt93 x y → lt93 y z → lt93 x z
  | Ord93.below0, Ord93.below0, _ => fun h _ => False.elim h
  | Ord93.below0, Ord93.below1, Ord93.below0 => fun _ h => False.elim h
  | Ord93.below0, Ord93.below1, Ord93.below1 => fun _ h => False.elim h
  | Ord93.below0, Ord93.below1, Ord93.orbit _ => fun _ _ => trivial
  | Ord93.below0, Ord93.below1, Ord93.tower _ => fun _ _ => trivial
  | Ord93.below0, Ord93.orbit _, Ord93.below0 => fun _ h => False.elim h
  | Ord93.below0, Ord93.orbit _, Ord93.below1 => fun _ h => False.elim h
  | Ord93.below0, Ord93.orbit _, Ord93.orbit _ => fun _ _ => trivial
  | Ord93.below0, Ord93.orbit _, Ord93.tower _ => fun _ _ => trivial
  | Ord93.below0, Ord93.tower _, Ord93.below0 => fun _ h => False.elim h
  | Ord93.below0, Ord93.tower _, Ord93.below1 => fun _ h => False.elim h
  | Ord93.below0, Ord93.tower _, Ord93.orbit _ => fun _ h => False.elim h
  | Ord93.below0, Ord93.tower _, Ord93.tower _ => fun _ _ => trivial
  | Ord93.below1, Ord93.below0, _ => fun h _ => False.elim h
  | Ord93.below1, Ord93.below1, _ => fun h _ => False.elim h
  | Ord93.below1, Ord93.orbit _, Ord93.below0 => fun _ h => False.elim h
  | Ord93.below1, Ord93.orbit _, Ord93.below1 => fun _ h => False.elim h
  | Ord93.below1, Ord93.orbit _, Ord93.orbit _ => fun _ _ => trivial
  | Ord93.below1, Ord93.orbit _, Ord93.tower _ => fun _ _ => trivial
  | Ord93.below1, Ord93.tower _, Ord93.below0 => fun _ h => False.elim h
  | Ord93.below1, Ord93.tower _, Ord93.below1 => fun _ h => False.elim h
  | Ord93.below1, Ord93.tower _, Ord93.orbit _ => fun _ h => False.elim h
  | Ord93.below1, Ord93.tower _, Ord93.tower _ => fun _ _ => trivial
  | Ord93.orbit _, Ord93.below0, _ => fun h _ => False.elim h
  | Ord93.orbit _, Ord93.below1, _ => fun h _ => False.elim h
  | Ord93.orbit _, Ord93.orbit _, Ord93.below0 => fun _ h => False.elim h
  | Ord93.orbit _, Ord93.orbit _, Ord93.below1 => fun _ h => False.elim h
  | Ord93.orbit _, Ord93.orbit _, Ord93.orbit _ => fun h1 h2 => Nat.lt_trans h1 h2
  | Ord93.orbit _, Ord93.orbit _, Ord93.tower _ => fun _ _ => trivial
  | Ord93.orbit _, Ord93.tower _, Ord93.below0 => fun _ h => False.elim h
  | Ord93.orbit _, Ord93.tower _, Ord93.below1 => fun _ h => False.elim h
  | Ord93.orbit _, Ord93.tower _, Ord93.orbit _ => fun _ h => False.elim h
  | Ord93.orbit _, Ord93.tower _, Ord93.tower _ => fun _ _ => trivial
  | Ord93.tower _, Ord93.below0, _ => fun h _ => False.elim h
  | Ord93.tower _, Ord93.below1, _ => fun h _ => False.elim h
  | Ord93.tower _, Ord93.orbit _, _ => fun h _ => False.elim h
  | Ord93.tower _, Ord93.tower _, Ord93.below0 => fun _ h => False.elim h
  | Ord93.tower _, Ord93.tower _, Ord93.below1 => fun _ h => False.elim h
  | Ord93.tower _, Ord93.tower _, Ord93.orbit _ => fun _ h => False.elim h
  | Ord93.tower _, Ord93.tower _, Ord93.tower _ => fun h1 h2 => Nat.lt_trans h1 h2

/-- `map1` strictly preserves `lt93` everywhere on `Ord93`. -/
theorem map1_strict_mono : ∀ {x y : Ord93}, lt93 x y → lt93 (map1 x) (map1 y)
  | Ord93.below0, Ord93.below0 => fun h => h
  | Ord93.below0, Ord93.below1 => fun _ => trivial
  | Ord93.below0, Ord93.orbit _ => fun _ => trivial
  | Ord93.below0, Ord93.tower _ => fun _ => trivial
  | Ord93.below1, Ord93.below0 => fun h => h
  | Ord93.below1, Ord93.below1 => fun h => h
  | Ord93.below1, Ord93.orbit _ => fun _ => trivial
  | Ord93.below1, Ord93.tower _ => fun _ => trivial
  | Ord93.orbit _, Ord93.below0 => fun h => h
  | Ord93.orbit _, Ord93.below1 => fun h => h
  | Ord93.orbit _, Ord93.orbit _ => fun h => Nat.succ_lt_succ h
  | Ord93.orbit _, Ord93.tower _ => fun _ => trivial
  | Ord93.tower _, Ord93.below0 => fun h => h
  | Ord93.tower _, Ord93.below1 => fun h => h
  | Ord93.tower _, Ord93.orbit _ => fun h => h
  | Ord93.tower _, Ord93.tower _ => fun h => h

/-- `map1` fixes EVERY finite successor level `tower n = σ_O + n` (including `tower 3`). -/
theorem map1_fixes_all_tower (n : Nat) : map1 (Ord93.tower n) = Ord93.tower n := rfl

/-- `map1` strictly moves every point in `[ρ ∅, σ_O)` (`orbit k`) upward inside `[ρ ∅, σ_O)`. -/
theorem map1_strict_on_orbit (k : Nat) :
    lt93 (Ord93.orbit k) (map1 (Ord93.orbit k)) ∧ lt93 (map1 (Ord93.orbit k)) (Ord93.tower 0) :=
  ⟨Nat.lt_succ_self k, trivial⟩

/-- No point in `[ρ ∅, σ_O)` is fixed by `map1`. -/
theorem map1_no_fixed_on_orbit (k : Nat) : map1 (Ord93.orbit k) ≠ Ord93.orbit k := by
  intro h
  have hlt := (map1_strict_on_orbit k).1
  rw [h] at hlt
  exact Nat.lt_irrefl k hlt

/-- `map1` and `map2` commute everywhere on `Ord93` (`map2` is `r₀`-fixed!). -/
theorem map1_comm_map2 : ∀ x : Ord93, map1 (map2 x) = map2 (map1 x)
  | Ord93.below0 => rfl
  | Ord93.below1 => rfl
  | Ord93.orbit _ => rfl
  | Ord93.tower _ => rfl

/-- `map2` has its critical point at `below0 < orbit 0 = ρ ∅` (escaping `[ρ ∅, σ_O)`!). -/
theorem map2_crit_is_below0 :
    map2 Ord93.below0 ≠ Ord93.below0 ∧
    (∀ α : Ord93, lt93 α Ord93.below0 → map2 α = α) ∧
    lt93 Ord93.below0 (Ord93.orbit 0) := by
  refine ⟨?_, ?_, trivial⟩
  · intro h
    cases h
  · intro α hlt
    cases α with
    | below0 => exact False.elim hlt
    | below1 => exact False.elim hlt
    | orbit _ => exact False.elim hlt
    | tower _ => exact False.elim hlt

/-- An `r₀`-fixed measure `U_fixed` on `Ord93` whose least element is `below1 < ρ ∅`. -/
def U_fixed : Ord93 → Prop
  | Ord93.below0 => False
  | Ord93.below1 => True
  | Ord93.orbit _ => True
  | Ord93.tower _ => False

/-- `U_fixed` is `map1`-invariant (`x ∈ U_fixed ↔ map1 x ∈ U_fixed`). -/
theorem U_fixed_invariant : ∀ x : Ord93, U_fixed x ↔ U_fixed (map1 x)
  | Ord93.below0 => Iff.rfl
  | Ord93.below1 => Iff.rfl
  | Ord93.orbit _ => Iff.rfl
  | Ord93.tower _ => Iff.rfl

/-- `below1` is the least element of `U_fixed` and lies strictly below `ρ ∅ = orbit 0`. -/
theorem U_fixed_least_below_rho0 :
    U_fixed Ord93.below1 ∧
    (∀ α : Ord93, lt93 α Ord93.below1 → ¬ U_fixed α) ∧
    lt93 Ord93.below1 (Ord93.orbit 0) := by
  refine ⟨trivial, ?_, trivial⟩
  intro α hlt
  cases α with
  | below0 => intro hu; exact hu
  | below1 => exact False.elim hlt
  | orbit _ => exact False.elim hlt
  | tower _ => exact False.elim hlt

/-- A non-`r₀`-fixed measure `U_nonfixed` whose least element is `orbit 0 = ρ ∅`
    (proving sharpness of `r₀`-fixedness in Theorem 2). -/
def U_nonfixed : Ord93 → Prop
  | Ord93.below0 => False
  | Ord93.below1 => False
  | Ord93.orbit _ => True
  | Ord93.tower _ => False

/-- `U_nonfixed` has its least element at `orbit 0` and is NOT `map1`-invariant at `orbit 0`'s leastness. -/
theorem U_nonfixed_least_at_orbit0 :
    U_nonfixed (Ord93.orbit 0) ∧
    (∀ α : Ord93, lt93 α (Ord93.orbit 0) → ¬ U_nonfixed α) ∧
    ¬ (∀ α : Ord93, lt93 α (map1 (Ord93.orbit 0)) → ¬ U_nonfixed α) := by
  refine ⟨trivial, ?_, ?_⟩
  · intro α hlt
    cases α with
    | below0 => intro hu; exact hu
    | below1 => intro hu; exact hu
    | orbit k => exact False.elim (Nat.not_lt_zero k hlt)
    | tower _ => exact False.elim hlt
  · intro h
    exact h (Ord93.orbit 0) (Nat.lt_succ_self 0) trivial

/-- Sharpness witness for Theorem 3: `map_nonfixed` has critical point at `orbit 0 ∈ [ρ ∅, σ_O)`. -/
theorem map_nonfixed_crit_at_orbit0 :
    map_nonfixed (Ord93.orbit 0) ≠ Ord93.orbit 0 ∧
    (∀ α : Ord93, lt93 α (Ord93.orbit 0) → map_nonfixed α = α) := by
  refine ⟨?_, ?_⟩
  · intro h
    cases h
  · intro α hlt
    cases α with
    | below0 => rfl
    | below1 => rfl
    | orbit k => exact False.elim (Nat.not_lt_zero k hlt)
    | tower _ => exact False.elim hlt

/-- Packaged 136th audit escape model witness `Single1ExtAllNatVSigmaOAndMeasureEscape`. -/
structure Single1ExtAllNatVSigmaOAndMeasureEscape where
  all_tower_fixed : ∀ n : Nat, map1 (Ord93.tower n) = Ord93.tower n
  tower_three_fixed : map1 (Ord93.tower 3) = Ord93.tower 3
  orbit_strict_shift : ∀ k : Nat, lt93 (Ord93.orbit k) (map1 (Ord93.orbit k))
  orbit_no_fixed : ∀ k : Nat, map1 (Ord93.orbit k) ≠ Ord93.orbit k
  map1_mono : ∀ {x y : Ord93}, lt93 x y → lt93 (map1 x) (map1 y)
  map2_commutes : ∀ x : Ord93, map1 (map2 x) = map2 (map1 x)
  map2_crit_below : map2 Ord93.below0 ≠ Ord93.below0 ∧ lt93 Ord93.below0 (Ord93.orbit 0)
  fixed_measure_hits_below : U_fixed Ord93.below1 ∧ lt93 Ord93.below1 (Ord93.orbit 0)
  nonfixed_measure_sharp : U_nonfixed (Ord93.orbit 0) ∧
    (∀ α : Ord93, lt93 α (Ord93.orbit 0) → ¬ U_nonfixed α)

/-- 136th Structural Audit Stop-Loss Theorem (`LW-618`):
    All Track XXXI single `1-ext(κ, H, p)` consequences escape cleanly (`+0` global refutation). -/
theorem stop_loss_single_1ext_all_nat_vsigmaO_and_measure_escapes_track_xxxi :
    Nonempty Single1ExtAllNatVSigmaOAndMeasureEscape :=
  ⟨{ all_tower_fixed := map1_fixes_all_tower
     tower_three_fixed := map1_fixes_all_tower 3
     orbit_strict_shift := fun k => (map1_strict_on_orbit k).1
     orbit_no_fixed := map1_no_fixed_on_orbit
     map1_mono := fun h => map1_strict_mono h
     map2_commutes := map1_comm_map2
     map2_crit_below := ⟨map2_crit_is_below0.1, map2_crit_is_below0.2.2⟩
     fixed_measure_hits_below := ⟨U_fixed_least_below_rho0.1, U_fixed_least_below_rho0.2.2⟩
     nonfixed_measure_sharp := ⟨U_nonfixed_least_at_orbit0.1, U_nonfixed_least_at_orbit0.2.1⟩ }⟩

end Wave93Gen203T2

namespace Wave93Gen203T3

open Wave93Gen203T1 Wave93Gen203T2

/-- Master Kernel Synthesis (`LW-619`, 213th Zero-Axiom Core):
    Jointly certifies the constructive all-`n` `V_{σ_O + n}` fixedness tower (including `V_{σ_O + 3}`),
    the `r₀`-fixed least-measure interval refutation & dichotomy, the `r₀`-fixed self-embedding
    critical-point exclusion on `[ρ ∅, σ_O)`, AND the 136th audit escape & sharpness model. -/
theorem t3_lw619_single_1ext_all_nat_vsigmaO_and_measure_master_kernel :
    (∀ (S : AllNatVSigmaOSystem) (n : Nat),
      S.r0 (iterSuccNat n S.sigmaO) = iterSuccNat n S.sigmaO) ∧
    (∀ (S : AllNatVSigmaOSystem),
      S.r0 (iterSuccNat 3 S.sigmaO) = iterSuccNat 3 S.sigmaO) ∧
    (∀ (S : AllNatVSigmaOSystem) (U : Nat → Prop),
      IsR0FixedMeasure S U → ∀ β0, S.rho0 ≤ β0 → β0 < S.sigmaO → IsLeastIn U β0 → False) ∧
    (∀ (S : AllNatVSigmaOSystem) (P : Nat → Bool),
      IsR0FixedMeasure S (fun x => P x = true) →
      (∃ β0, β0 < S.rho0 ∧ P β0 = true) ∨ (∀ β, β < S.sigmaO → P β = false)) ∧
    (∀ (S : AllNatVSigmaOSystem) (e : Nat → Nat),
      IsR0FixedSelfEmb S e → ∀ δ, S.rho0 ≤ δ → δ < S.sigmaO → IsCriticalAt e δ → False) ∧
    Nonempty Single1ExtAllNatVSigmaOAndMeasureEscape :=
  ⟨r0_fixes_all_nat_succ,
   r0_fixes_sigmaO_plus_three,
   no_r0_fixed_measure_least_in_interval,
   r0_fixed_measure_dichotomy,
   no_r0_fixed_self_emb_crit_in_interval,
   stop_loss_single_1ext_all_nat_vsigmaO_and_measure_escapes_track_xxxi⟩

end Wave93Gen203T3
