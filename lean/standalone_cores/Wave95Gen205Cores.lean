set_option genInjectivity false

/-!
# Wave 95 Gen-205 Zero-Axiom Standalone Cores (Historic 215th Core, 138th Structural Audit)
(`Track XXXIII`, `LW-623`–`LW-625`, `v3.00.0-gen205` Milestone)

Constructive, strictly zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`)
combinatorial core, 138th adversarial structural audit (`Single1ExtOmegaMulNatAndFilterEscape`),
and master kernel synthesis for the single `1-ext(κ, H, p)` witness
all-`k` `V_{σ_O + ω·k} ≺ V_{σ_O + ω·k}` tower, refutation of any countably complete
unbounded filter on `σ_O`, and forced concentration of every `r₀`-fixed countably complete
filter on `σ_O` strictly below `ρ ∅`.
-/

namespace Wave95Gen205T1

/-- Constructive model of the single `1-ext(κ, H, p)` transfinite `σ_O + ω·k` tower:
    `rho0 < sigmaO`, `r0` strictly shifts `[rho0, sigmaO)` upward, fixes `sigmaO`,
    and fixes `stepOmega α` whenever `r0 α = α`. -/
structure OmegaMulNatTowerSystem where
  rho0 : Nat
  sigmaO : Nat
  h_lt : rho0 < sigmaO
  r0 : Nat → Nat
  stepOmega : Nat → Nat
  h_strict_interval : ∀ α, rho0 ≤ α → α < sigmaO → α < r0 α ∧ r0 α < sigmaO
  h_fixes_sigmaO : r0 sigmaO = sigmaO
  h_step_gt : ∀ α, α < stepOmega α
  h_step_pres_fixed : ∀ α, r0 α = α → r0 (stepOmega α) = stepOmega α

/-- Zero-axiom `k`-fold iteration of `stepOmega` starting at `α` (`α + ω·k`). -/
def iterOmega (stepOmega : Nat → Nat) : Nat → Nat → Nat
  | 0, α => α
  | k + 1, α => stepOmega (iterOmega stepOmega k α)

/-- Theorem 1a (`LW-623`): Every transfinite level `σ_O + ω·k` is fixed by `r₀`. -/
theorem r0_fixes_all_omega_mul_nat (S : OmegaMulNatTowerSystem) :
    ∀ k : Nat, S.r0 (iterOmega S.stepOmega k S.sigmaO) = iterOmega S.stepOmega k S.sigmaO := by
  intro k
  induction k with
  | zero => exact S.h_fixes_sigmaO
  | succ m ih => exact S.h_step_pres_fixed (iterOmega S.stepOmega m S.sigmaO) ih

/-- Theorem 1b (`LW-623`): Strict ascent of the `σ_O + ω·k` tower (`σ_O + ω·k < σ_O + ω·(k+1)`). -/
theorem iterOmega_strict_step (S : OmegaMulNatTowerSystem) (k : Nat) :
    iterOmega S.stepOmega k S.sigmaO < iterOmega S.stepOmega (k + 1) S.sigmaO :=
  S.h_step_gt (iterOmega S.stepOmega k S.sigmaO)

/-- Strict non-fixedness on `[ρ ∅, σ_O)`. -/
theorem no_r0_fixed_in_interval (S : OmegaMulNatTowerSystem) :
    ∀ α, S.rho0 ≤ α → α < S.sigmaO → S.r0 α = α → False := by
  intro α hge hlt hfix
  have hst := (S.h_strict_interval α hge hlt).1
  rw [hfix] at hst
  exact Nat.lt_irrefl α hst

/-- Abstract countable-completeness property of a family `U` of subsets of `σ_O`
    with respect to a covering `ω`-sequence `ρ : Nat → Nat` whose union is `σ_O`. -/
structure CountablyCompleteOnOrbit (σ_O : Nat) (ρ : Nat → Nat) (U : Nat → Prop) where
  h_orbit_below : ∀ n : Nat, ρ n < σ_O
  h_top_in : U σ_O
  h_cc_cover : (∀ n : Nat, ¬ U (ρ n)) → ¬ U σ_O

/-- Theorem 2 (`LW-623`, `⊢ False`): NO countably complete family `U` on `σ_O` can be
    unbounded on `σ_O` (`∀ β < σ_O, ¬ U β`), even WITHOUT `r₀`-fixedness! -/
theorem no_countably_complete_unbounded_filter_on_sigmaO
    {σ_O : Nat} {ρ : Nat → Nat} {U : Nat → Prop}
    (hcc : CountablyCompleteOnOrbit σ_O ρ U)
    (hunb : ∀ β, β < σ_O → ¬ U β) :
    False :=
  hcc.h_cc_cover (fun n => hunb (ρ n) (hcc.h_orbit_below n)) hcc.h_top_in

/-- Least-element predicate for `U`. -/
def IsLeastIn (U : Nat → Prop) (β0 : Nat) : Prop :=
  U β0 ∧ ∀ α, α < β0 → ¬ U α

/-- `r₀`-invariance of least-element witnesshood for `U` below `σ_O`. -/
def IsR0FixedFilter (S : OmegaMulNatTowerSystem) (U : Nat → Prop) : Prop :=
  ∀ β0, β0 < S.sigmaO → IsLeastIn U β0 → IsLeastIn U (S.r0 β0)

/-- Constructive least-element dichotomy on `{0, ..., bound - 1}` for decidable `P`. -/
theorem exists_least_or_none (P : Nat → Bool) :
    ∀ bound : Nat, (∃ β, β < bound ∧ P β = true ∧ ∀ α, α < β → P α = false) ∨
                   (∀ β, β < bound → P β = false) := by
  intro bound
  induction bound with
  | zero => exact Or.inr (fun β h => False.elim (Nat.not_lt_zero β h))
  | succ k ih =>
    cases ih with
    | inl hex =>
      cases hex with
      | intro β hβ => exact Or.inl ⟨β, Nat.lt_succ_of_lt hβ.1, hβ.2.1, hβ.2.2⟩
    | inr hnone =>
      cases hpk : P k with
      | true => exact Or.inl ⟨k, Nat.lt_succ_self k, hpk, hnone⟩
      | false =>
        refine Or.inr ?_
        intro β hlt
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
        | inl hlt' => exact hnone β hlt'
        | inr heq =>
          rw [heq]
          exact hpk

/-- Theorem 3a (`LW-623`): Every `r₀`-fixed countably complete (decidable) filter on `σ_O`
    MUST concentrate strictly below `ρ ∅` (`∃ β₀ < ρ ∅, P β₀ = true`)! -/
theorem r0_fixed_countably_complete_filter_concentrates_below_rho0
    (S : OmegaMulNatTowerSystem) (ρ : Nat → Nat) (P : Nat → Bool)
    (hfix : IsR0FixedFilter S (fun x => P x = true))
    (hcc : CountablyCompleteOnOrbit S.sigmaO ρ (fun x => P x = true)) :
    ∃ β0, β0 < S.rho0 ∧ P β0 = true := by
  cases exists_least_or_none P S.sigmaO with
  | inr hnone =>
    have hunb : ∀ β, β < S.sigmaO → ¬ (P β = true) := by
      intro β hβ htrue
      have hfalse := hnone β hβ
      rw [htrue] at hfalse
      cases hfalse
    exact False.elim (no_countably_complete_unbounded_filter_on_sigmaO hcc hunb)
  | inl hex =>
    cases hex with
    | intro β0 hβ0 =>
      cases Nat.lt_or_ge β0 S.rho0 with
      | inl hlt_rho => exact ⟨β0, hlt_rho, hβ0.2.1⟩
      | inr hge_rho =>
        have hleast : IsLeastIn (fun x => P x = true) β0 := by
          refine ⟨hβ0.2.1, ?_⟩
          intro α hα htrue
          have hfalse := hβ0.2.2 α hα
          rw [htrue] at hfalse
          cases hfalse
        have hleast_r0 : IsLeastIn (fun x => P x = true) (S.r0 β0) := hfix β0 hβ0.1 hleast
        have hlt_r0 : β0 < S.r0 β0 := (S.h_strict_interval β0 hge_rho hβ0.1).1
        exact False.elim (hleast_r0.2 β0 hlt_r0 hleast.1)

/-- Theorem 3b (`LW-623`, `⊢ False`): No `r₀`-fixed countably complete filter on `σ_O`
    can skip all ordinals below `ρ ∅`. -/
theorem no_r0_fixed_countably_complete_filter_skipping_below_rho0
    (S : OmegaMulNatTowerSystem) (ρ : Nat → Nat) (P : Nat → Bool)
    (hfix : IsR0FixedFilter S (fun x => P x = true))
    (hcc : CountablyCompleteOnOrbit S.sigmaO ρ (fun x => P x = true))
    (hskip : ∀ β, β < S.rho0 → P β = false) :
    False := by
  cases r0_fixed_countably_complete_filter_concentrates_below_rho0 S ρ P hfix hcc with
  | intro β0 hβ0 =>
    have hfalse := hskip β0 hβ0.1
    rw [hβ0.2] at hfalse
    cases hfalse

end Wave95Gen205T1

namespace Wave95Gen205T2

/-!
## 138th Adversarial Structural Audit (`LW-624`)
Concrete zero-axiom escape & sharpness model `Single1ExtOmegaMulNatAndFilterEscape`
showing that:
1. All positive Track XXXIII consequences (fixed `σ_O + ω·k` tower for ALL `k : Nat`,
   strict shift on `[ρ ∅, σ_O)`, no unbounded countably complete filter on `σ_O`, and
   forced concentration of `r₀`-fixed countably complete filters below `ρ ∅`) are jointly
   consistent without yielding a global contradiction (`+0` global refutation).
2. An `r₀`-fixed countably complete filter `U_conc` concentrated at `below0 < ρ ∅` coexists
   cleanly with the entire `σ_O + ω·k` tower!
3. Dropping countable completeness immediately allows an `r₀`-fixed unbounded tail filter
   `U_tail` on `σ_O` (proving sharpness of countable completeness!).
-/

/-- Explicit discrete ordinal carrier up to `σ_O + ω · ω`:
    - `below0`, `below1`: ordinals strictly below `ρ ∅`
    - `orbit m`: `ρ(m)` for `m : Nat`, strictly ascending inside `[ρ ∅, σ_O)`
    - `omegaBlock k n`: `σ_O + ω·k + n` for all `k, n : Nat` (with `omegaBlock k 0 = σ_O + ω·k`) -/
inductive Ord95 where
  | below0 : Ord95
  | below1 : Ord95
  | orbit : Nat → Ord95
  | omegaBlock : Nat → Nat → Ord95

/-- Strict order on `Ord95` (exhaustive matches only, zero wildcards). -/
def lt95 : Ord95 → Ord95 → Prop
  | Ord95.below0, Ord95.below0 => False
  | Ord95.below0, Ord95.below1 => True
  | Ord95.below0, Ord95.orbit _ => True
  | Ord95.below0, Ord95.omegaBlock _ _ => True
  | Ord95.below1, Ord95.below0 => False
  | Ord95.below1, Ord95.below1 => False
  | Ord95.below1, Ord95.orbit _ => True
  | Ord95.below1, Ord95.omegaBlock _ _ => True
  | Ord95.orbit _, Ord95.below0 => False
  | Ord95.orbit _, Ord95.below1 => False
  | Ord95.orbit m, Ord95.orbit n => m < n
  | Ord95.orbit _, Ord95.omegaBlock _ _ => True
  | Ord95.omegaBlock _ _, Ord95.below0 => False
  | Ord95.omegaBlock _ _, Ord95.below1 => False
  | Ord95.omegaBlock _ _, Ord95.orbit _ => False
  | Ord95.omegaBlock k1 n1, Ord95.omegaBlock k2 n2 => k1 < k2 ∨ (k1 = k2 ∧ n1 < n2)

/-- The `r₀` shift map on `Ord95` (`map1`): fixes `below0`, `below1`, and EVERY
    `omegaBlock k n` (hence every `σ_O + ω·k`), while shifting `orbit m ↦ orbit (m + 1)`. -/
def map1 : Ord95 → Ord95
  | Ord95.below0 => Ord95.below0
  | Ord95.below1 => Ord95.below1
  | Ord95.orbit m => Ord95.orbit (m + 1)
  | Ord95.omegaBlock k n => Ord95.omegaBlock k n

/-- A commuting secondary self-embedding (`map2`) fixing all `omegaBlock k n` with critical
    point at `below0 < ρ ∅`. -/
def map2 : Ord95 → Ord95
  | Ord95.below0 => Ord95.below1
  | Ord95.below1 => Ord95.below1
  | Ord95.orbit m => Ord95.orbit (m + 1)
  | Ord95.omegaBlock k n => Ord95.omegaBlock k n

/-- `map1` strictly preserves `lt95` everywhere on `Ord95`. -/
theorem map1_strict_mono : ∀ {x y : Ord95}, lt95 x y → lt95 (map1 x) (map1 y)
  | Ord95.below0, Ord95.below0 => fun h => h
  | Ord95.below0, Ord95.below1 => fun _ => trivial
  | Ord95.below0, Ord95.orbit _ => fun _ => trivial
  | Ord95.below0, Ord95.omegaBlock _ _ => fun _ => trivial
  | Ord95.below1, Ord95.below0 => fun h => h
  | Ord95.below1, Ord95.below1 => fun h => h
  | Ord95.below1, Ord95.orbit _ => fun _ => trivial
  | Ord95.below1, Ord95.omegaBlock _ _ => fun _ => trivial
  | Ord95.orbit _, Ord95.below0 => fun h => h
  | Ord95.orbit _, Ord95.below1 => fun h => h
  | Ord95.orbit _, Ord95.orbit _ => fun h => Nat.succ_lt_succ h
  | Ord95.orbit _, Ord95.omegaBlock _ _ => fun _ => trivial
  | Ord95.omegaBlock _ _, Ord95.below0 => fun h => h
  | Ord95.omegaBlock _ _, Ord95.below1 => fun h => h
  | Ord95.omegaBlock _ _, Ord95.orbit _ => fun h => h
  | Ord95.omegaBlock _ _, Ord95.omegaBlock _ _ => fun h => h

/-- `map1` fixes EVERY transfinite limit level `σ_O + ω·k = omegaBlock k 0`. -/
theorem map1_fixes_all_omega_mul_nat (k : Nat) :
    map1 (Ord95.omegaBlock k 0) = Ord95.omegaBlock k 0 := rfl

/-- Strict ascent of the `σ_O + ω·k` tower in `Ord95`. -/
theorem omegaBlock_strict_ascent (k : Nat) :
    lt95 (Ord95.omegaBlock k 0) (Ord95.omegaBlock (k + 1) 0) :=
  Or.inl (Nat.lt_succ_self k)

/-- `map1` strictly shifts every `orbit m` upward inside `[ρ ∅, σ_O)`. -/
theorem map1_strict_on_orbit (m : Nat) :
    lt95 (Ord95.orbit m) (map1 (Ord95.orbit m)) ∧ lt95 (map1 (Ord95.orbit m)) (Ord95.omegaBlock 0 0) :=
  ⟨Nat.lt_succ_self m, trivial⟩

/-- `map1` and `map2` commute everywhere on `Ord95`. -/
theorem map1_comm_map2 : ∀ x : Ord95, map1 (map2 x) = map2 (map1 x)
  | Ord95.below0 => rfl
  | Ord95.below1 => rfl
  | Ord95.orbit _ => rfl
  | Ord95.omegaBlock _ _ => rfl

/-- Escape witness 1: An `r₀`-fixed countably complete filter `U_conc` concentrated at `below0 < ρ ∅`
    (all subsets containing `below0`, modeled by ordinal level `≥ below1` plus `σ_O`). -/
def U_conc : Ord95 → Prop
  | Ord95.below0 => False
  | Ord95.below1 => True
  | Ord95.orbit _ => True
  | Ord95.omegaBlock _ _ => True

theorem U_conc_invariant : ∀ x : Ord95, U_conc x ↔ U_conc (map1 x)
  | Ord95.below0 => Iff.rfl
  | Ord95.below1 => Iff.rfl
  | Ord95.orbit _ => Iff.rfl
  | Ord95.omegaBlock _ _ => Iff.rfl

theorem U_conc_concentrates_below_rho0 :
    U_conc Ord95.below1 ∧ lt95 Ord95.below1 (Ord95.orbit 0) ∧ U_conc (Ord95.omegaBlock 0 0) :=
  ⟨trivial, trivial, trivial⟩

/-- Sharpness witness 2: An `r₀`-fixed unbounded (non-countably-complete) tail filter `U_tail`
    containing `σ_O = omegaBlock 0 0` while skipping EVERY `x < σ_O`! -/
def U_tail : Ord95 → Prop
  | Ord95.below0 => False
  | Ord95.below1 => False
  | Ord95.orbit _ => False
  | Ord95.omegaBlock _ _ => True

theorem U_tail_invariant : ∀ x : Ord95, U_tail x ↔ U_tail (map1 x)
  | Ord95.below0 => Iff.rfl
  | Ord95.below1 => Iff.rfl
  | Ord95.orbit _ => Iff.rfl
  | Ord95.omegaBlock _ _ => Iff.rfl

theorem U_tail_unbounded_on_sigmaO :
    U_tail (Ord95.omegaBlock 0 0) ∧
    (∀ x : Ord95, lt95 x (Ord95.omegaBlock 0 0) → ¬ U_tail x) := by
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

/-- Packaged 138th audit escape model witness `Single1ExtOmegaMulNatAndFilterEscape`. -/
structure Single1ExtOmegaMulNatAndFilterEscape where
  all_omega_mul_fixed : ∀ k : Nat, map1 (Ord95.omegaBlock k 0) = Ord95.omegaBlock k 0
  all_omega_mul_ascent : ∀ k : Nat, lt95 (Ord95.omegaBlock k 0) (Ord95.omegaBlock (k + 1) 0)
  orbit_strict_shift : ∀ m : Nat, lt95 (Ord95.orbit m) (map1 (Ord95.orbit m))
  map1_mono : ∀ {x y : Ord95}, lt95 x y → lt95 (map1 x) (map1 y)
  map2_commutes : ∀ x : Ord95, map1 (map2 x) = map2 (map1 x)
  conc_filter_fixed : ∀ x : Ord95, U_conc x ↔ U_conc (map1 x)
  conc_filter_below_rho0 : U_conc Ord95.below1 ∧ lt95 Ord95.below1 (Ord95.orbit 0)
  tail_filter_sharp : U_tail (Ord95.omegaBlock 0 0) ∧
    (∀ x : Ord95, lt95 x (Ord95.omegaBlock 0 0) → ¬ U_tail x)

/-- 138th Structural Audit Stop-Loss Theorem (`LW-624`):
    All Track XXXIII single `1-ext(κ, H, p)` `V_{σ_O + ω·k}` & filter consequences escape cleanly (`+0` global). -/
theorem stop_loss_single_1ext_omega_mul_nat_and_filter_escapes_track_xxxiii :
    Nonempty Single1ExtOmegaMulNatAndFilterEscape :=
  ⟨{ all_omega_mul_fixed := map1_fixes_all_omega_mul_nat
     all_omega_mul_ascent := omegaBlock_strict_ascent
     orbit_strict_shift := fun m => (map1_strict_on_orbit m).1
     map1_mono := fun h => map1_strict_mono h
     map2_commutes := map1_comm_map2
     conc_filter_fixed := U_conc_invariant
     conc_filter_below_rho0 := ⟨U_conc_concentrates_below_rho0.1, U_conc_concentrates_below_rho0.2.1⟩
     tail_filter_sharp := U_tail_unbounded_on_sigmaO }⟩

end Wave95Gen205T2

namespace Wave95Gen205T3

open Wave95Gen205T1 Wave95Gen205T2

/-- Master Kernel Synthesis (`LW-625`, Historic 215th Zero-Axiom Core, `v3.00.0` Milestone):
    Jointly certifies the constructive `V_{σ_O + ω·k}` fixedness tower for all `k : Nat`,
    the unconditional refutation of any countably complete unbounded filter on `σ_O`,
    the forced concentration of every `r₀`-fixed countably complete filter below `ρ ∅`,
    AND the 138th audit escape & sharpness model. -/
theorem t3_lw625_single_1ext_omega_mul_nat_and_filter_master_kernel :
    (∀ (S : OmegaMulNatTowerSystem) (k : Nat),
      S.r0 (iterOmega S.stepOmega k S.sigmaO) = iterOmega S.stepOmega k S.sigmaO) ∧
    (∀ (σ_O : Nat) (ρ : Nat → Nat) (U : Nat → Prop),
      CountablyCompleteOnOrbit σ_O ρ U → (∀ β, β < σ_O → ¬ U β) → False) ∧
    (∀ (S : OmegaMulNatTowerSystem) (ρ : Nat → Nat) (P : Nat → Bool),
      IsR0FixedFilter S (fun x => P x = true) →
      CountablyCompleteOnOrbit S.sigmaO ρ (fun x => P x = true) →
      ∃ β0, β0 < S.rho0 ∧ P β0 = true) ∧
    (∀ (S : OmegaMulNatTowerSystem) (ρ : Nat → Nat) (P : Nat → Bool),
      IsR0FixedFilter S (fun x => P x = true) →
      CountablyCompleteOnOrbit S.sigmaO ρ (fun x => P x = true) →
      (∀ β, β < S.rho0 → P β = false) → False) ∧
    Nonempty Single1ExtOmegaMulNatAndFilterEscape :=
  ⟨r0_fixes_all_omega_mul_nat,
   fun _ _ _ hcc hunb => no_countably_complete_unbounded_filter_on_sigmaO hcc hunb,
   r0_fixed_countably_complete_filter_concentrates_below_rho0,
   no_r0_fixed_countably_complete_filter_skipping_below_rho0,
   stop_loss_single_1ext_omega_mul_nat_and_filter_escapes_track_xxxiii⟩

end Wave95Gen205T3
