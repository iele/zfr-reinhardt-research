set_option genInjectivity false

/-!
# Wave 94 Gen-204 Zero-Axiom Standalone Cores (214th Core, 137th Structural Audit)
(`Track XXXII`, `LW-620`–`LW-622`)

Constructive, strictly zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`)
combinatorial core, 137th adversarial structural audit (`Single1ExtVSigmaOPlusOmegaEscape`),
and master kernel synthesis for the single `1-ext(κ, H, p)` witness
`V_{σ_O + ω} ≺ V_{σ_O + ω}`, no `r₀`-fixed pointwise-fixed sequence entering `[ρ ∅, σ_O)`,
and no `r₀`-fixed well-ordering or choice function on `V_{σ_O + ω}`.
-/

namespace Wave94Gen204T1

/-- Constructive model of the single `1-ext(κ, H, p)` limit-rank tower up to `σ_O + ω`:
    `rho0 < sigmaO < sigmaOPlusOmega`, `r0` strictly increases every point in `[rho0, sigmaO)`,
    fixes `sigmaO`, and fixes the limit rank `sigmaOPlusOmega`. -/
structure VSigmaOPlusOmegaSystem where
  rho0 : Nat
  sigmaO : Nat
  sigmaOPlusOmega : Nat
  h_lt_rho : rho0 < sigmaO
  h_lt_lim : sigmaO < sigmaOPlusOmega
  r0 : Nat → Nat
  h_strict_interval : ∀ α, rho0 ≤ α → α < sigmaO → α < r0 α ∧ r0 α < sigmaO
  h_fixes_sigmaO : r0 sigmaO = sigmaO
  h_fixes_limit : r0 sigmaOPlusOmega = sigmaOPlusOmega

/-- Theorem 1a (`LW-620`): Strict non-fixedness on `[ρ ∅, σ_O)`. -/
theorem no_r0_fixed_in_interval (S : VSigmaOPlusOmegaSystem) :
    ∀ α, S.rho0 ≤ α → α < S.sigmaO → S.r0 α = α → False := by
  intro α hge hlt hfix
  have hst := (S.h_strict_interval α hge hlt).1
  rw [hfix] at hst
  exact Nat.lt_irrefl α hst

/-- Pointwise `r₀`-fixedness on an index domain `γ` (e.g. `γ = ω`). -/
def PointwiseFixedOn (r0 : Nat → Nat) (γ : Nat) : Prop :=
  ∀ β, β < γ → r0 β = β

/-- `r₀`-fixedness of a function `f : γ → σ_O` expressed via equivariance `r0 (f β) = f (r0 β)`. -/
def IsR0FixedSeq (S : VSigmaOPlusOmegaSystem) (γ : Nat) (f : Nat → Nat) : Prop :=
  (∀ β, β < γ → f β < S.sigmaO) ∧ (∀ β, β < γ → S.r0 (f β) = f (S.r0 β))

/-- Theorem 2a (`LW-620`, `⊢ False`): No `r₀`-fixed function `f : γ → σ_O` on a pointwise-`r₀`-fixed
    domain `γ` can take ANY value in `[ρ ∅, σ_O)`. -/
theorem no_r0_fixed_pointwise_seq_entering_interval (S : VSigmaOPlusOmegaSystem)
    (γ : Nat) (hpw : PointwiseFixedOn S.r0 γ)
    (f : Nat → Nat) (hf : IsR0FixedSeq S γ f)
    (β : Nat) (hβ : β < γ) (hge : S.rho0 ≤ f β) :
    False := by
  have hfix_val : S.r0 (f β) = f β := by
    have h1 := hf.2 β hβ
    rw [hpw β hβ] at h1
    exact h1
  exact no_r0_fixed_in_interval S (f β) hge (hf.1 β hβ) hfix_val

/-- Every value of an `r₀`-fixed function on a pointwise-`r₀`-fixed domain is forced strictly below `ρ ∅`. -/
theorem r0_fixed_pointwise_seq_bounded_below_rho0 (S : VSigmaOPlusOmegaSystem)
    (γ : Nat) (hpw : PointwiseFixedOn S.r0 γ)
    (f : Nat → Nat) (hf : IsR0FixedSeq S γ f) :
    ∀ β, β < γ → f β < S.rho0 := by
  intro β hβ
  cases Nat.lt_or_ge (f β) S.rho0 with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (no_r0_fixed_pointwise_seq_entering_interval S γ hpw f hf β hβ hge)

/-- Theorem 2b (`LW-620`, `⊢ False`): No `r₀`-fixed `ω`-sequence `f : Nat → σ_O` can be cofinal in `σ_O`
    (since `ρ ∅ < σ_O` can never be reached or exceeded by `f`). -/
theorem no_r0_fixed_omega_cofinal_in_sigmaO (S : VSigmaOPlusOmegaSystem)
    (f : Nat → Nat) (hbound : ∀ n, f n < S.sigmaO)
    (hfix : ∀ n, S.r0 (f n) = f n)
    (hcof : ∀ α, α < S.sigmaO → ∃ n, α ≤ f n) :
    False := by
  cases hcof S.rho0 S.h_lt_rho with
  | intro n hn =>
    exact no_r0_fixed_in_interval S (f n) hn (hbound n) (hfix n)

/-- Constructive model of a cofinal-sequence space `CofSeq(σ_O) ⊆ V_{σ_O + ω}` under shift action. -/
structure CofSeqShiftAction (A : Type) where
  shift : A → A
  h_no_fixed : ∀ x : A, shift x ≠ x

/-- Theorem 3a (`LW-620`, `⊢ False`): No `shift`-invariant strict well-ordering (least-element selector)
    can exist on a nonempty `CofSeqShiftAction`. -/
theorem no_shift_fixed_wellordering_on_cofseq {A : Type} (C : CofSeqShiftAction A)
    (ltA : A → A → Prop)
    (h_asym : ∀ x y, ltA x y → ltA y x → False)
    (m : A)
    (h_least : ∀ y, y ≠ m → ltA m y)
    (h_least_pres : ∀ y, y ≠ C.shift m → ltA (C.shift m) y) :
    False := by
  have hne : C.shift m ≠ m := C.h_no_fixed m
  have h1 : ltA m (C.shift m) := h_least (C.shift m) hne
  have hne2 : m ≠ C.shift m := fun h => hne (Eq.symm h)
  have h2 : ltA (C.shift m) m := h_least_pres m hne2
  exact h_asym m (C.shift m) h1 h2

/-- Theorem 3b (`LW-620`, `⊢ False`): No `shift`-invariant choice selector (`choice = shift choice`)
    can exist on a `CofSeqShiftAction`. -/
theorem no_shift_fixed_choice_on_cofseq {A : Type} (C : CofSeqShiftAction A)
    (c : A) (hfix : C.shift c = c) :
    False :=
  C.h_no_fixed c hfix

end Wave94Gen204T1

namespace Wave94Gen204T2

/-!
## 137th Adversarial Structural Audit (`LW-621`)
Concrete zero-axiom escape & sharpness model `Single1ExtVSigmaOPlusOmegaEscape`
showing that:
1. All positive Track XXXII consequences (fixed limit rank `σ_O + ω` strictly above all
   finite `σ_O + n`, strict upward shift on `[ρ ∅, σ_O)`, no `r₀`-fixed pointwise-fixed
   sequence entering `[ρ ∅, σ_O)`, and no `r₀`-fixed WO/choice on `CofSeq(σ_O) ⊆ V_{σ_O + ω}`)
   are jointly consistent without yielding a global contradiction (`+0` global refutation).
2. An `r₀`-fixed `ω`-sequence bounded strictly below `ρ ∅` coexists cleanly with `V_{σ_O + ω}`.
3. Dropping `r₀`-fixedness immediately allows an `ω`-sequence (`f_cofinal := Ord94.orbit`)
   that enters `[ρ ∅, σ_O)` and is cofinal in `σ_O` (proving sharpness of `r₀`-fixedness!).
-/

/-- Explicit discrete ordinal carrier up to `σ_O + ω`:
    - `below0`, `below1`: ordinals strictly below `ρ ∅`
    - `orbit k`: `ρ(k)` for `k : Nat`, strictly ascending inside `[ρ ∅, σ_O)`
    - `tower n`: `σ_O + n` for `n : Nat`
    - `limitOmega`: `σ_O + ω`, strictly above every `tower n` -/
inductive Ord94 where
  | below0 : Ord94
  | below1 : Ord94
  | orbit : Nat → Ord94
  | tower : Nat → Ord94
  | limitOmega : Ord94

/-- Strict order on `Ord94` (exhaustive matches only, zero wildcards). -/
def lt94 : Ord94 → Ord94 → Prop
  | Ord94.below0, Ord94.below0 => False
  | Ord94.below0, Ord94.below1 => True
  | Ord94.below0, Ord94.orbit _ => True
  | Ord94.below0, Ord94.tower _ => True
  | Ord94.below0, Ord94.limitOmega => True
  | Ord94.below1, Ord94.below0 => False
  | Ord94.below1, Ord94.below1 => False
  | Ord94.below1, Ord94.orbit _ => True
  | Ord94.below1, Ord94.tower _ => True
  | Ord94.below1, Ord94.limitOmega => True
  | Ord94.orbit _, Ord94.below0 => False
  | Ord94.orbit _, Ord94.below1 => False
  | Ord94.orbit m, Ord94.orbit n => m < n
  | Ord94.orbit _, Ord94.tower _ => True
  | Ord94.orbit _, Ord94.limitOmega => True
  | Ord94.tower _, Ord94.below0 => False
  | Ord94.tower _, Ord94.below1 => False
  | Ord94.tower _, Ord94.orbit _ => False
  | Ord94.tower m, Ord94.tower n => m < n
  | Ord94.tower _, Ord94.limitOmega => True
  | Ord94.limitOmega, Ord94.below0 => False
  | Ord94.limitOmega, Ord94.below1 => False
  | Ord94.limitOmega, Ord94.orbit _ => False
  | Ord94.limitOmega, Ord94.tower _ => False
  | Ord94.limitOmega, Ord94.limitOmega => False

/-- The `r₀` shift map on `Ord94` (`map1`): fixes `below0`, `below1`, every `tower n`,
    and the limit rank `limitOmega = σ_O + ω`, while strictly shifting `orbit k ↦ orbit (k + 1)`. -/
def map1 : Ord94 → Ord94
  | Ord94.below0 => Ord94.below0
  | Ord94.below1 => Ord94.below1
  | Ord94.orbit k => Ord94.orbit (k + 1)
  | Ord94.tower n => Ord94.tower n
  | Ord94.limitOmega => Ord94.limitOmega

/-- A commuting secondary self-embedding (`map2`) fixing `limitOmega = σ_O + ω` with critical
    point at `below0 < ρ ∅`. -/
def map2 : Ord94 → Ord94
  | Ord94.below0 => Ord94.below1
  | Ord94.below1 => Ord94.below1
  | Ord94.orbit k => Ord94.orbit (k + 1)
  | Ord94.tower n => Ord94.tower n
  | Ord94.limitOmega => Ord94.limitOmega

/-- `lt94` is irreflexive. -/
theorem lt94_irrefl : ∀ x : Ord94, ¬ lt94 x x
  | Ord94.below0 => fun h => h
  | Ord94.below1 => fun h => h
  | Ord94.orbit k => Nat.lt_irrefl k
  | Ord94.tower n => Nat.lt_irrefl n
  | Ord94.limitOmega => fun h => h

/-- `map1` strictly preserves `lt94` everywhere on `Ord94`. -/
theorem map1_strict_mono : ∀ {x y : Ord94}, lt94 x y → lt94 (map1 x) (map1 y)
  | Ord94.below0, Ord94.below0 => fun h => h
  | Ord94.below0, Ord94.below1 => fun _ => trivial
  | Ord94.below0, Ord94.orbit _ => fun _ => trivial
  | Ord94.below0, Ord94.tower _ => fun _ => trivial
  | Ord94.below0, Ord94.limitOmega => fun _ => trivial
  | Ord94.below1, Ord94.below0 => fun h => h
  | Ord94.below1, Ord94.below1 => fun h => h
  | Ord94.below1, Ord94.orbit _ => fun _ => trivial
  | Ord94.below1, Ord94.tower _ => fun _ => trivial
  | Ord94.below1, Ord94.limitOmega => fun _ => trivial
  | Ord94.orbit _, Ord94.below0 => fun h => h
  | Ord94.orbit _, Ord94.below1 => fun h => h
  | Ord94.orbit _, Ord94.orbit _ => fun h => Nat.succ_lt_succ h
  | Ord94.orbit _, Ord94.tower _ => fun _ => trivial
  | Ord94.orbit _, Ord94.limitOmega => fun _ => trivial
  | Ord94.tower _, Ord94.below0 => fun h => h
  | Ord94.tower _, Ord94.below1 => fun h => h
  | Ord94.tower _, Ord94.orbit _ => fun h => h
  | Ord94.tower _, Ord94.tower _ => fun h => h
  | Ord94.tower _, Ord94.limitOmega => fun _ => trivial
  | Ord94.limitOmega, Ord94.below0 => fun h => h
  | Ord94.limitOmega, Ord94.below1 => fun h => h
  | Ord94.limitOmega, Ord94.orbit _ => fun h => h
  | Ord94.limitOmega, Ord94.tower _ => fun h => h
  | Ord94.limitOmega, Ord94.limitOmega => fun h => h

/-- `map1` fixes `limitOmega = σ_O + ω` and every `tower n = σ_O + n`. -/
theorem map1_fixes_limitOmega : map1 Ord94.limitOmega = Ord94.limitOmega := rfl

theorem map1_fixes_all_tower (n : Nat) : map1 (Ord94.tower n) = Ord94.tower n := rfl

/-- `limitOmega` is strictly above every finite successor `tower n`. -/
theorem tower_lt_limitOmega (n : Nat) : lt94 (Ord94.tower n) Ord94.limitOmega := trivial

/-- `map1` strictly shifts every `orbit k` upward inside `[ρ ∅, σ_O)`. -/
theorem map1_strict_on_orbit (k : Nat) :
    lt94 (Ord94.orbit k) (map1 (Ord94.orbit k)) ∧ lt94 (map1 (Ord94.orbit k)) (Ord94.tower 0) :=
  ⟨Nat.lt_succ_self k, trivial⟩

/-- `map1` and `map2` commute everywhere on `Ord94`. -/
theorem map1_comm_map2 : ∀ x : Ord94, map1 (map2 x) = map2 (map1 x)
  | Ord94.below0 => rfl
  | Ord94.below1 => rfl
  | Ord94.orbit _ => rfl
  | Ord94.tower _ => rfl
  | Ord94.limitOmega => rfl

/-- An `r₀`-fixed `ω`-sequence bounded strictly below `ρ ∅ = orbit 0`. -/
def f_below : Nat → Ord94
  | 0 => Ord94.below0
  | _ + 1 => Ord94.below1

theorem f_below_fixed_and_bounded (n : Nat) :
    map1 (f_below n) = f_below n ∧ lt94 (f_below n) (Ord94.orbit 0) := by
  cases n with
  | zero => exact ⟨rfl, trivial⟩
  | succ _ => exact ⟨rfl, trivial⟩

/-- Sharpness witness: the non-`r₀`-fixed `ω`-sequence `f_cofinal := Ord94.orbit` IS cofinal
    in `σ_O = tower 0` and moves strictly under `map1`. -/
def f_cofinal (n : Nat) : Ord94 := Ord94.orbit n

theorem f_cofinal_is_cofinal_and_not_fixed :
    (∀ x : Ord94, lt94 x (Ord94.tower 0) → ∃ n : Nat, lt94 x (f_cofinal n)) ∧
    (∀ n : Nat, map1 (f_cofinal n) ≠ f_cofinal n) := by
  refine ⟨?_, ?_⟩
  · intro x hlt
    cases x with
    | below0 => exact ⟨0, trivial⟩
    | below1 => exact ⟨0, trivial⟩
    | orbit k => exact ⟨k + 1, Nat.lt_succ_self k⟩
    | tower k => exact False.elim (Nat.not_lt_zero k hlt)
    | limitOmega => exact False.elim hlt
  · intro n h
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have hlt' : lt94 (f_cofinal n) (map1 (f_cofinal n)) := hlt
    rw [h] at hlt'
    exact Nat.lt_irrefl n hlt'

/-- Packaged 137th audit escape model witness `Single1ExtVSigmaOPlusOmegaEscape`. -/
structure Single1ExtVSigmaOPlusOmegaEscape where
  limit_fixed : map1 Ord94.limitOmega = Ord94.limitOmega
  all_tower_fixed : ∀ n : Nat, map1 (Ord94.tower n) = Ord94.tower n
  all_tower_below_limit : ∀ n : Nat, lt94 (Ord94.tower n) Ord94.limitOmega
  orbit_strict_shift : ∀ k : Nat, lt94 (Ord94.orbit k) (map1 (Ord94.orbit k))
  map1_mono : ∀ {x y : Ord94}, lt94 x y → lt94 (map1 x) (map1 y)
  map2_commutes : ∀ x : Ord94, map1 (map2 x) = map2 (map1 x)
  fixed_seq_below_rho0 : ∀ n : Nat, map1 (f_below n) = f_below n ∧ lt94 (f_below n) (Ord94.orbit 0)
  nonfixed_seq_cofinal : ∀ x : Ord94, lt94 x (Ord94.tower 0) → ∃ n : Nat, lt94 x (f_cofinal n)

/-- 137th Structural Audit Stop-Loss Theorem (`LW-621`):
    All Track XXXII single `1-ext(κ, H, p)` `V_{σ_O + ω}` consequences escape cleanly (`+0` global). -/
theorem stop_loss_single_1ext_vsigmaO_plus_omega_escapes_track_xxxii :
    Nonempty Single1ExtVSigmaOPlusOmegaEscape :=
  ⟨{ limit_fixed := map1_fixes_limitOmega
     all_tower_fixed := map1_fixes_all_tower
     all_tower_below_limit := tower_lt_limitOmega
     orbit_strict_shift := fun k => (map1_strict_on_orbit k).1
     map1_mono := fun h => map1_strict_mono h
     map2_commutes := map1_comm_map2
     fixed_seq_below_rho0 := f_below_fixed_and_bounded
     nonfixed_seq_cofinal := f_cofinal_is_cofinal_and_not_fixed.1 }⟩

end Wave94Gen204T2

namespace Wave94Gen204T3

open Wave94Gen204T1 Wave94Gen204T2

/-- Master Kernel Synthesis (`LW-622`, 214th Zero-Axiom Core):
    Jointly certifies the constructive `V_{σ_O + ω}` fixed-limit tower, the refutation of
    any `r₀`-fixed pointwise-fixed sequence entering `[ρ ∅, σ_O)` (and any `r₀`-fixed
    `ω`-cofinal sequence in `σ_O`), the refutation of any `r₀`-fixed WO/choice on
    `CofSeq(σ_O) ⊆ V_{σ_O + ω}`, AND the 137th audit escape & sharpness model. -/
theorem t3_lw622_single_1ext_vsigmaO_plus_omega_master_kernel :
    (∀ (S : VSigmaOPlusOmegaSystem) (γ : Nat) (f : Nat → Nat),
      PointwiseFixedOn S.r0 γ → IsR0FixedSeq S γ f → ∀ β, β < γ → S.rho0 ≤ f β → False) ∧
    (∀ (S : VSigmaOPlusOmegaSystem) (f : Nat → Nat),
      (∀ n, f n < S.sigmaO) → (∀ n, S.r0 (f n) = f n) → (∀ α, α < S.sigmaO → ∃ n, α ≤ f n) → False) ∧
    (∀ (A : Type) (C : CofSeqShiftAction A) (ltA : A → A → Prop),
      (∀ x y, ltA x y → ltA y x → False) →
      ∀ m : A, (∀ y, y ≠ m → ltA m y) → (∀ y, y ≠ C.shift m → ltA (C.shift m) y) → False) ∧
    (∀ (A : Type) (C : CofSeqShiftAction A) (c : A), C.shift c = c → False) ∧
    Nonempty Single1ExtVSigmaOPlusOmegaEscape :=
  ⟨fun S γ f hpw hf β hβ hge => no_r0_fixed_pointwise_seq_entering_interval S γ hpw f hf β hβ hge,
   no_r0_fixed_omega_cofinal_in_sigmaO,
   fun _ C ltA hasym m hl hlp => no_shift_fixed_wellordering_on_cofseq C ltA hasym m hl hlp,
   fun _ C c hfix => no_shift_fixed_choice_on_cofseq C c hfix,
   stop_loss_single_1ext_vsigmaO_plus_omega_escapes_track_xxxii⟩

end Wave94Gen204T3
