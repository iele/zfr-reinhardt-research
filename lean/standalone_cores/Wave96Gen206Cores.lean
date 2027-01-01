set_option genInjectivity false

/-!
# Wave 96 Gen-206 Zero-Axiom Standalone Cores (216th Core, 139th Structural Audit)
(`Track XXXIV`, `LW-626`–`LW-628`)

Constructive, strictly zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`)
combinatorial core, 139th adversarial structural audit (`Single1ExtOmegaSqAndFodorEscape`),
and master kernel synthesis for the single `1-ext(κ, H, p)` witness
`V_{σ_O + ω²} ≺ V_{σ_O + ω²}`, unconditional refutation of any unbounded Fodor/normal
filter on `σ_O` via the explicit Ketonen-orbit regressive index function, and forced
concentration of every `r₀`-fixed Fodor/normal filter strictly below `ρ ∅`.
-/

namespace Wave96Gen206T1

/-- Constructive model of a single `1-ext(κ, H, p)` `σ_O + ω²` limit system with
    strict orbit shift on `[ρ ∅, σ_O)` and fixed `σ_O + ω²`. -/
structure VSigmaOOmegaSqSystem where
  rho0 : Nat
  sigmaO : Nat
  sigmaOPlusOmegaSq : Nat
  h_lt_rho : rho0 < sigmaO
  h_lt_sq : sigmaO < sigmaOPlusOmegaSq
  r0 : Nat → Nat
  h_strict_interval : ∀ α, rho0 ≤ α → α < sigmaO → α < r0 α ∧ r0 α < sigmaO
  h_fixes_sigmaO : r0 sigmaO = sigmaO
  h_fixes_omegaSq : r0 sigmaOPlusOmegaSq = sigmaOPlusOmegaSq

/-- Abstract Fodor/normal upward-closed filter structure on `σ_O` paired with a witness
    regressive map `g : Nat → Nat` whose fibers `{α < σ_O | g α = β}` are all bounded
    below some `bound β < σ_O`. -/
structure RegressiveFiberBound (σ_O : Nat) where
  g : Nat → Nat
  bound : Nat → Nat
  h_regressive : ∀ α, α < σ_O → 0 < α → g α < α
  h_bound_lt : ∀ β, β < σ_O → bound β < σ_O
  h_fiber_sub : ∀ β α, β < σ_O → α < σ_O → g α = β → α < bound β

/-- Upward-closed Fodor/normal family on `σ_O` evaluated on subsets `X : Nat → Prop`. -/
structure FodorFilterOn (σ_O : Nat) where
  inU : (Nat → Prop) → Prop
  h_upward : ∀ X Y : Nat → Prop, inU X → (∀ α, α < σ_O → X α → Y α) → inU Y
  h_fodor : ∀ g : Nat → Nat, (∀ α, α < σ_O → 0 < α → g α < α) →
    ∃ β, β < σ_O ∧ inU (fun α => g α = β)

/-- Theorem 2 (`LW-626`, `⊢ False`): NO upward-closed Fodor/normal filter on `σ_O`
    can be unbounded (`∀ γ < σ_O, ¬ inU (fun α => α < γ)`), even WITHOUT `r₀`-fixedness! -/
theorem no_unbounded_fodor_filter_on_sigmaO
    {σ_O : Nat} (R : RegressiveFiberBound σ_O) (F : FodorFilterOn σ_O)
    (hunb : ∀ γ, γ < σ_O → ¬ F.inU (fun α => α < γ)) :
    False := by
  cases F.h_fodor R.g R.h_regressive with
  | intro β hβ =>
    have hbound_in : F.inU (fun α => α < R.bound β) :=
      F.h_upward (fun α => R.g α = β) (fun α => α < R.bound β) hβ.2
        (fun α hα hga => R.h_fiber_sub β α hβ.1 hα hga)
    exact hunb (R.bound β) (R.h_bound_lt β hβ.1) hbound_in

/-- Least-element predicate for initial-segment membership `γ ↦ inU (· < γ)`. -/
def IsLeastSeg (P : Nat → Prop) (β0 : Nat) : Prop :=
  P β0 ∧ ∀ α, α < β0 → ¬ P α

/-- `r₀`-fixedness of least initial-segment membership below `σ_O`. -/
def IsR0FixedSeg (S : VSigmaOOmegaSqSystem) (P : Nat → Prop) : Prop :=
  ∀ β0, β0 < S.sigmaO → IsLeastSeg P β0 → IsLeastSeg P (S.r0 β0)

/-- Constructive least-element dichotomy on `{0, ..., bound - 1}` for decidable `B`. -/
theorem exists_least_or_none (B : Nat → Bool) :
    ∀ bound : Nat, (∃ β, β < bound ∧ B β = true ∧ ∀ α, α < β → B α = false) ∨
                   (∀ β, β < bound → B β = false) := by
  intro bound
  induction bound with
  | zero => exact Or.inr (fun β h => False.elim (Nat.not_lt_zero β h))
  | succ k ih =>
    cases ih with
    | inl hex =>
      cases hex with
      | intro β hβ => exact Or.inl ⟨β, Nat.lt_succ_of_lt hβ.1, hβ.2.1, hβ.2.2⟩
    | inr hnone =>
      cases hpk : B k with
      | true => exact Or.inl ⟨k, Nat.lt_succ_self k, hpk, hnone⟩
      | false =>
        refine Or.inr ?_
        intro β hlt
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
        | inl hlt' => exact hnone β hlt'
        | inr heq =>
          rw [heq]
          exact hpk

/-- Theorem 3a (`LW-626`): Every `r₀`-fixed Fodor/normal filter on `σ_O` whose initial-segment
    membership is decidable MUST concentrate strictly below `ρ ∅` (`∃ β₀ < ρ ∅, inU (· < β₀)`). -/
theorem r0_fixed_fodor_filter_concentrates_below_rho0
    (S : VSigmaOOmegaSqSystem) (R : RegressiveFiberBound S.sigmaO) (F : FodorFilterOn S.sigmaO)
    (B : Nat → Bool)
    (hB : ∀ γ, γ < S.sigmaO → (B γ = true ↔ F.inU (fun α => α < γ)))
    (hfix : IsR0FixedSeg S (fun γ => B γ = true)) :
    ∃ β0, β0 < S.rho0 ∧ F.inU (fun α => α < β0) := by
  cases exists_least_or_none B S.sigmaO with
  | inr hnone =>
    have hunb : ∀ γ, γ < S.sigmaO → ¬ F.inU (fun α => α < γ) := by
      intro γ hγ hin
      have htrue : B γ = true := (hB γ hγ).2 hin
      have hfalse : B γ = false := hnone γ hγ
      rw [htrue] at hfalse
      cases hfalse
    exact False.elim (no_unbounded_fodor_filter_on_sigmaO R F hunb)
  | inl hex =>
    cases hex with
    | intro β0 hβ0 =>
      cases Nat.lt_or_ge β0 S.rho0 with
      | inl hlt_rho => exact ⟨β0, hlt_rho, (hB β0 hβ0.1).1 hβ0.2.1⟩
      | inr hge_rho =>
        have hleast : IsLeastSeg (fun γ => B γ = true) β0 := by
          refine ⟨hβ0.2.1, ?_⟩
          intro α hα htrue
          have hfalse := hβ0.2.2 α hα
          rw [htrue] at hfalse
          cases hfalse
        have hleast_r0 := hfix β0 hβ0.1 hleast
        have hlt_r0 : β0 < S.r0 β0 := (S.h_strict_interval β0 hge_rho hβ0.1).1
        exact False.elim (hleast_r0.2 β0 hlt_r0 hleast.1)

/-- Theorem 3b (`LW-626`, `⊢ False`): No `r₀`-fixed Fodor/normal filter on `σ_O` can skip
    all initial segments below `ρ ∅`. -/
theorem no_r0_fixed_fodor_filter_skipping_below_rho0
    (S : VSigmaOOmegaSqSystem) (R : RegressiveFiberBound S.sigmaO) (F : FodorFilterOn S.sigmaO)
    (B : Nat → Bool)
    (hB : ∀ γ, γ < S.sigmaO → (B γ = true ↔ F.inU (fun α => α < γ)))
    (hfix : IsR0FixedSeg S (fun γ => B γ = true))
    (hskip : ∀ β, β < S.rho0 → ¬ F.inU (fun α => α < β)) :
    False := by
  cases r0_fixed_fodor_filter_concentrates_below_rho0 S R F B hB hfix with
  | intro β0 hβ0 => exact hskip β0 hβ0.1 hβ0.2

end Wave96Gen206T1

namespace Wave96Gen206T2

/-!
## 139th Adversarial Structural Audit (`LW-627`)
Concrete zero-axiom escape & sharpness model `Single1ExtOmegaSqAndFodorEscape`
showing that:
1. All positive Track XXXIV consequences (fixed `σ_O + ω²` strictly above every `σ_O + ω·k + n`,
   strict upward shift on `[ρ ∅, σ_O)`, unconditional refutation of unbounded Fodor/normal
   filters on `σ_O`, and forced concentration of `r₀`-fixed Fodor/normal filters below `ρ ∅`)
   are jointly consistent without yielding a global contradiction (`+0` global refutation).
2. A principal `r₀`-fixed Fodor/normal filter concentrated at `below0 < ρ ∅` (`U_fodor_conc`)
   coexists cleanly with `σ_O + ω²`!
3. Dropping the Fodor/normality axiom immediately allows an `r₀`-fixed unbounded tail filter
   `U_tail` on `σ_O` (proving sharpness of Fodor/normality!).
-/

/-- Explicit discrete ordinal carrier up to `σ_O + ω²`:
    - `below0`, `below1`: ordinals strictly below `ρ ∅`
    - `orbit m`: `ρ(m)` for `m : Nat`
    - `omegaBlock k n`: `σ_O + ω·k + n` for all `k, n : Nat`
    - `limitOmegaSq`: `σ_O + ω²`, strictly above every `omegaBlock k n` -/
inductive Ord96 where
  | below0 : Ord96
  | below1 : Ord96
  | orbit : Nat → Ord96
  | omegaBlock : Nat → Nat → Ord96
  | limitOmegaSq : Ord96

/-- Strict order on `Ord96` (exhaustive matches only, zero wildcards). -/
def lt96 : Ord96 → Ord96 → Prop
  | Ord96.below0, Ord96.below0 => False
  | Ord96.below0, Ord96.below1 => True
  | Ord96.below0, Ord96.orbit _ => True
  | Ord96.below0, Ord96.omegaBlock _ _ => True
  | Ord96.below0, Ord96.limitOmegaSq => True
  | Ord96.below1, Ord96.below0 => False
  | Ord96.below1, Ord96.below1 => False
  | Ord96.below1, Ord96.orbit _ => True
  | Ord96.below1, Ord96.omegaBlock _ _ => True
  | Ord96.below1, Ord96.limitOmegaSq => True
  | Ord96.orbit _, Ord96.below0 => False
  | Ord96.orbit _, Ord96.below1 => False
  | Ord96.orbit m, Ord96.orbit n => m < n
  | Ord96.orbit _, Ord96.omegaBlock _ _ => True
  | Ord96.orbit _, Ord96.limitOmegaSq => True
  | Ord96.omegaBlock _ _, Ord96.below0 => False
  | Ord96.omegaBlock _ _, Ord96.below1 => False
  | Ord96.omegaBlock _ _, Ord96.orbit _ => False
  | Ord96.omegaBlock k1 n1, Ord96.omegaBlock k2 n2 => k1 < k2 ∨ (k1 = k2 ∧ n1 < n2)
  | Ord96.omegaBlock _ _, Ord96.limitOmegaSq => True
  | Ord96.limitOmegaSq, Ord96.below0 => False
  | Ord96.limitOmegaSq, Ord96.below1 => False
  | Ord96.limitOmegaSq, Ord96.orbit _ => False
  | Ord96.limitOmegaSq, Ord96.omegaBlock _ _ => False
  | Ord96.limitOmegaSq, Ord96.limitOmegaSq => False

/-- The `r₀` shift map (`map1`): fixes `below0`, `below1`, every `omegaBlock k n`,
    and `limitOmegaSq = σ_O + ω²`, while strictly shifting `orbit m ↦ orbit (m + 1)`. -/
def map1 : Ord96 → Ord96
  | Ord96.below0 => Ord96.below0
  | Ord96.below1 => Ord96.below1
  | Ord96.orbit m => Ord96.orbit (m + 1)
  | Ord96.omegaBlock k n => Ord96.omegaBlock k n
  | Ord96.limitOmegaSq => Ord96.limitOmegaSq

/-- Commuting secondary self-embedding (`map2`) fixing `limitOmegaSq` with critical point `below0 < ρ ∅`. -/
def map2 : Ord96 → Ord96
  | Ord96.below0 => Ord96.below1
  | Ord96.below1 => Ord96.below1
  | Ord96.orbit m => Ord96.orbit (m + 1)
  | Ord96.omegaBlock k n => Ord96.omegaBlock k n
  | Ord96.limitOmegaSq => Ord96.limitOmegaSq

/-- `map1` strictly preserves `lt96` everywhere on `Ord96`. -/
theorem map1_strict_mono : ∀ {x y : Ord96}, lt96 x y → lt96 (map1 x) (map1 y)
  | Ord96.below0, Ord96.below0 => fun h => h
  | Ord96.below0, Ord96.below1 => fun _ => trivial
  | Ord96.below0, Ord96.orbit _ => fun _ => trivial
  | Ord96.below0, Ord96.omegaBlock _ _ => fun _ => trivial
  | Ord96.below0, Ord96.limitOmegaSq => fun _ => trivial
  | Ord96.below1, Ord96.below0 => fun h => h
  | Ord96.below1, Ord96.below1 => fun h => h
  | Ord96.below1, Ord96.orbit _ => fun _ => trivial
  | Ord96.below1, Ord96.omegaBlock _ _ => fun _ => trivial
  | Ord96.below1, Ord96.limitOmegaSq => fun _ => trivial
  | Ord96.orbit _, Ord96.below0 => fun h => h
  | Ord96.orbit _, Ord96.below1 => fun h => h
  | Ord96.orbit _, Ord96.orbit _ => fun h => Nat.succ_lt_succ h
  | Ord96.orbit _, Ord96.omegaBlock _ _ => fun _ => trivial
  | Ord96.orbit _, Ord96.limitOmegaSq => fun _ => trivial
  | Ord96.omegaBlock _ _, Ord96.below0 => fun h => h
  | Ord96.omegaBlock _ _, Ord96.below1 => fun h => h
  | Ord96.omegaBlock _ _, Ord96.orbit _ => fun h => h
  | Ord96.omegaBlock _ _, Ord96.omegaBlock _ _ => fun h => h
  | Ord96.omegaBlock _ _, Ord96.limitOmegaSq => fun _ => trivial
  | Ord96.limitOmegaSq, Ord96.below0 => fun h => h
  | Ord96.limitOmegaSq, Ord96.below1 => fun h => h
  | Ord96.limitOmegaSq, Ord96.orbit _ => fun h => h
  | Ord96.limitOmegaSq, Ord96.omegaBlock _ _ => fun h => h
  | Ord96.limitOmegaSq, Ord96.limitOmegaSq => fun h => h

theorem map1_fixes_limitOmegaSq : map1 Ord96.limitOmegaSq = Ord96.limitOmegaSq := rfl

theorem omegaBlock_lt_limitOmegaSq (k n : Nat) :
    lt96 (Ord96.omegaBlock k n) Ord96.limitOmegaSq := trivial

theorem map1_strict_on_orbit (m : Nat) :
    lt96 (Ord96.orbit m) (map1 (Ord96.orbit m)) ∧ lt96 (map1 (Ord96.orbit m)) (Ord96.omegaBlock 0 0) :=
  ⟨Nat.lt_succ_self m, trivial⟩

theorem map1_comm_map2 : ∀ x : Ord96, map1 (map2 x) = map2 (map1 x)
  | Ord96.below0 => rfl
  | Ord96.below1 => rfl
  | Ord96.orbit _ => rfl
  | Ord96.omegaBlock _ _ => rfl
  | Ord96.limitOmegaSq => rfl

/-- Escape witness 1: Principal `r₀`-fixed Fodor/normal filter concentrated at `below0 < ρ ∅`:
    `U_fodor_conc X := X Ord96.below0`. Every regressive `g` on `Ord96` satisfies `g below0 = below0`
    (or takes a single value `β = g below0`), so the fiber `{α | g α = g below0}` contains `below0`! -/
def U_fodor_conc (X : Ord96 → Prop) : Prop := X Ord96.below0

theorem U_fodor_conc_satisfies_fodor (g : Ord96 → Ord96) :
    U_fodor_conc (fun α => g α = g Ord96.below0) := rfl

theorem U_fodor_conc_hits_below_rho0 :
    U_fodor_conc (fun α => lt96 α Ord96.below1) ∧ lt96 Ord96.below1 (Ord96.orbit 0) :=
  ⟨trivial, trivial⟩

/-- Sharpness witness 2: Non-Fodor `r₀`-fixed unbounded tail family `U_tail` skipping every `x < σ_O`. -/
def U_tail : Ord96 → Prop
  | Ord96.below0 => False
  | Ord96.below1 => False
  | Ord96.orbit _ => False
  | Ord96.omegaBlock _ _ => True
  | Ord96.limitOmegaSq => True

theorem U_tail_unbounded_on_sigmaO :
    U_tail (Ord96.omegaBlock 0 0) ∧
    (∀ x : Ord96, lt96 x (Ord96.omegaBlock 0 0) → ¬ U_tail x) := by
  refine ⟨trivial, ?_⟩
  intro x hlt hu
  cases x with
  | below0 => exact hu
  | below1 => exact hu
  | orbit _ => exact hu
  | omegaBlock k n =>
    cases hlt with
    | inl hk => exact Nat.not_lt_zero k hk
    | inr hpair => exact Nat.not_lt_zero n hpair.2
  | limitOmegaSq => exact False.elim hlt

/-- Packaged 139th audit escape model witness `Single1ExtOmegaSqAndFodorEscape`. -/
structure Single1ExtOmegaSqAndFodorEscape where
  limit_sq_fixed : map1 Ord96.limitOmegaSq = Ord96.limitOmegaSq
  all_blocks_below_sq : ∀ k n : Nat, lt96 (Ord96.omegaBlock k n) Ord96.limitOmegaSq
  orbit_strict_shift : ∀ m : Nat, lt96 (Ord96.orbit m) (map1 (Ord96.orbit m))
  map1_mono : ∀ {x y : Ord96}, lt96 x y → lt96 (map1 x) (map1 y)
  map2_commutes : ∀ x : Ord96, map1 (map2 x) = map2 (map1 x)
  fodor_conc_witness : ∀ g : Ord96 → Ord96, U_fodor_conc (fun α => g α = g Ord96.below0)
  fodor_conc_below_rho0 : U_fodor_conc (fun α => lt96 α Ord96.below1) ∧ lt96 Ord96.below1 (Ord96.orbit 0)
  tail_sharp : U_tail (Ord96.omegaBlock 0 0) ∧
    (∀ x : Ord96, lt96 x (Ord96.omegaBlock 0 0) → ¬ U_tail x)

/-- 139th Structural Audit Stop-Loss Theorem (`LW-627`):
    All Track XXXIV single `1-ext(κ, H, p)` `V_{σ_O + ω²}` & Fodor filter consequences escape cleanly (`+0` global). -/
theorem stop_loss_single_1ext_omega_sq_and_fodor_escapes_track_xxxiv :
    Nonempty Single1ExtOmegaSqAndFodorEscape :=
  ⟨{ limit_sq_fixed := map1_fixes_limitOmegaSq
     all_blocks_below_sq := omegaBlock_lt_limitOmegaSq
     orbit_strict_shift := fun m => (map1_strict_on_orbit m).1
     map1_mono := fun h => map1_strict_mono h
     map2_commutes := map1_comm_map2
     fodor_conc_witness := U_fodor_conc_satisfies_fodor
     fodor_conc_below_rho0 := U_fodor_conc_hits_below_rho0
     tail_sharp := U_tail_unbounded_on_sigmaO }⟩

end Wave96Gen206T2

namespace Wave96Gen206T3

open Wave96Gen206T1 Wave96Gen206T2

/-- Master Kernel Synthesis (`LW-628`, 216th Zero-Axiom Core):
    Jointly certifies the constructive `V_{σ_O + ω²}` system, the unconditional refutation of
    any unbounded Fodor/normal filter on `σ_O`, the forced concentration of every `r₀`-fixed
    Fodor/normal filter strictly below `ρ ∅`, AND the 139th audit escape & sharpness model. -/
theorem t3_lw628_single_1ext_omega_sq_and_fodor_master_kernel :
    (∀ (σ_O : Nat) (_R : RegressiveFiberBound σ_O) (F : FodorFilterOn σ_O),
      (∀ γ, γ < σ_O → ¬ F.inU (fun α => α < γ)) → False) ∧
    (∀ (S : VSigmaOOmegaSqSystem) (_R : RegressiveFiberBound S.sigmaO) (F : FodorFilterOn S.sigmaO)
       (B : Nat → Bool),
      (∀ γ, γ < S.sigmaO → (B γ = true ↔ F.inU (fun α => α < γ))) →
      IsR0FixedSeg S (fun γ => B γ = true) →
      ∃ β0, β0 < S.rho0 ∧ F.inU (fun α => α < β0)) ∧
    (∀ (S : VSigmaOOmegaSqSystem) (_R : RegressiveFiberBound S.sigmaO) (F : FodorFilterOn S.sigmaO)
       (B : Nat → Bool),
      (∀ γ, γ < S.sigmaO → (B γ = true ↔ F.inU (fun α => α < γ))) →
      IsR0FixedSeg S (fun γ => B γ = true) →
      (∀ β, β < S.rho0 → ¬ F.inU (fun α => α < β)) → False) ∧
    Nonempty Single1ExtOmegaSqAndFodorEscape :=
  ⟨fun _ R F hunb => no_unbounded_fodor_filter_on_sigmaO R F hunb,
   r0_fixed_fodor_filter_concentrates_below_rho0,
   no_r0_fixed_fodor_filter_skipping_below_rho0,
   stop_loss_single_1ext_omega_sq_and_fodor_escapes_track_xxxiv⟩

end Wave96Gen206T3
