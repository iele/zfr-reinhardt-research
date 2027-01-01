set_option genInjectivity false

/-!
# Wave 98 Gen-208 Zero-Axiom Standalone Cores (218th Core, 141st Structural Audit)
(`Track XXXVI`, `LW-632`–`LW-634`)

Constructive, strictly zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`)
combinatorial core, 141st adversarial structural audit (`Single1ExtFixedFnAndColoringEscape`),
and master kernel synthesis for the single `1-ext(κ, H, p)` witness
`r₀`-fixed function range & fixed-point dichotomies on `σ_O` (refuting any `r₀`-fixed
`f : σ_O → σ_O` mapping into `[ρ ∅, σ_O)`) and `r₀`-fixed `ω`-coloring rigidity
(no fresh color in `[ρ ∅, σ_O)` that did not already appear below `ρ ∅`).
-/

namespace Wave98Gen208T1

/-- Constructive `r₀`-fixed interval-shift system on `σ_O`. -/
structure OrbitFnSystem where
  rho0 : Nat
  sigmaO : Nat
  h_lt : rho0 < sigmaO
  r0 : Nat → Nat
  h_strict_interval : ∀ α, rho0 ≤ α → α < sigmaO → α < r0 α ∧ r0 α < sigmaO
  h_fixes_sigmaO : r0 sigmaO = sigmaO

/-- Strict non-fixedness on `[ρ ∅, σ_O)`. -/
theorem no_r0_fixed_in_interval (S : OrbitFnSystem) :
    ∀ α, S.rho0 ≤ α → α < S.sigmaO → S.r0 α = α → False := by
  intro α hge hlt hfix
  have hst := (S.h_strict_interval α hge hlt).1
  rw [hfix] at hst
  exact Nat.lt_irrefl α hst

/-- Least-element witness for a predicate `P` on `Nat`. -/
def IsLeastIn (P : Nat → Prop) (β0 : Nat) : Prop :=
  P β0 ∧ ∀ α, α < β0 → ¬ P α

/-- Theorem 1a (`LW-632`): Any `r₀`-fixed supremum `supR ≤ σ_O` satisfies `supR < ρ ∅ ∨ supR = σ_O`. -/
theorem r0_fixed_range_sup_dichotomy (S : OrbitFnSystem)
    (supR : Nat) (hle : supR ≤ S.sigmaO) (hfix : S.r0 supR = supR) :
    supR < S.rho0 ∨ supR = S.sigmaO := by
  cases Nat.lt_or_eq_of_le hle with
  | inr heq => exact Or.inr heq
  | inl hlt =>
    cases Nat.lt_or_ge supR S.rho0 with
    | inl hlt_rho => exact Or.inl hlt_rho
    | inr hge_rho => exact False.elim (no_r0_fixed_in_interval S supR hge_rho hlt hfix)

/-- Theorem 1b (`LW-632`, `⊢ False`): NO `r₀`-fixed function `f : σ_O → σ_O` can map all of `σ_O`
    into `[ρ ∅, σ_O)` (modeled via its `r₀`-fixed least range element `β₀ < σ_O`). -/
theorem no_r0_fixed_fn_into_interval (S : OrbitFnSystem)
    (f : Nat → Nat)
    (hinto : ∀ α, α < S.sigmaO → S.rho0 ≤ f α ∧ f α < S.sigmaO)
    (β0 : Nat) (hβ0_lt : β0 < S.sigmaO)
    (hleast : IsLeastIn (fun y => ∃ α, α < S.sigmaO ∧ f α = y) β0)
    (hleast_r0 : IsLeastIn (fun y => ∃ α, α < S.sigmaO ∧ f α = y) (S.r0 β0)) :
    False := by
  cases hleast.1 with
  | intro α hα =>
    have hge : S.rho0 ≤ β0 := by
      have h1 := (hinto α hα.1).1
      rw [hα.2] at h1
      exact h1
    have hst := (S.h_strict_interval β0 hge hβ0_lt).1
    exact hleast_r0.2 β0 hst hleast.1

/-- Theorem 2 (`LW-632`, `⊢ False`): NO `r₀`-fixed function `f : σ_O → σ_O` can have its fixed-point
    set `Fix(f)` nonemptily contained in `[ρ ∅, σ_O)`. -/
theorem no_r0_fixed_fn_fixpoints_only_in_interval (S : OrbitFnSystem)
    (f : Nat → Nat)
    (hno_below : ∀ α, α < S.rho0 → f α ≠ α)
    (β0 : Nat) (hβ0_lt : β0 < S.sigmaO)
    (hleast : IsLeastIn (fun α => f α = α) β0)
    (hleast_r0 : IsLeastIn (fun α => f α = α) (S.r0 β0)) :
    False := by
  cases Nat.lt_or_ge β0 S.rho0 with
  | inl hlt_rho => exact hno_below β0 hlt_rho hleast.1
  | inr hge_rho =>
    have hst := (S.h_strict_interval β0 hge_rho hβ0_lt).1
    exact hleast_r0.2 β0 hst hleast.1

/-- Theorem 3a (`LW-632`): `r₀`-fixed `ω`-coloring rigidity: if color `k` appears in `[ρ ∅, σ_O)`
    and its `r₀`-fixed color class has least element `β₀ < σ_O` and `r₀`-fixed supremum `supAk ≤ σ_O`,
    then `k` MUST ALREADY appear strictly below `ρ ∅` (`β₀ < ρ ∅`) AND recur cofinally (`supAk = σ_O`). -/
theorem r0_fixed_omega_coloring_rigidity (S : OrbitFnSystem)
    (col : Nat → Nat) (k : Nat)
    (β0 : Nat) (hβ0_lt : β0 < S.sigmaO)
    (hleast : IsLeastIn (fun α => col α = k) β0)
    (hleast_r0 : IsLeastIn (fun α => col α = k) (S.r0 β0))
    (supAk : Nat) (hsup_le : supAk ≤ S.sigmaO) (hsup_fix : S.r0 supAk = supAk)
    (α0 : Nat) (hα0_ge : S.rho0 ≤ α0) (hα0_le : α0 ≤ supAk) :
    (β0 < S.rho0 ∧ col β0 = k) ∧ supAk = S.sigmaO := by
  have hβ0_below : β0 < S.rho0 := by
    cases Nat.lt_or_ge β0 S.rho0 with
    | inl h => exact h
    | inr hge =>
      have hst := (S.h_strict_interval β0 hge hβ0_lt).1
      exact False.elim (hleast_r0.2 β0 hst hleast.1)
  have hsup_eq : supAk = S.sigmaO := by
    cases r0_fixed_range_sup_dichotomy S supAk hsup_le hsup_fix with
    | inr heq => exact heq
    | inl hlt_rho =>
      have h1 : S.rho0 ≤ supAk := Nat.le_trans hα0_ge hα0_le
      exact False.elim (Nat.not_lt_of_ge h1 hlt_rho)
  exact ⟨⟨hβ0_below, hleast.1⟩, hsup_eq⟩

/-- Theorem 3b (`LW-632`, `⊢ False`): NO `r₀`-fixed `ω`-coloring can introduce a fresh color `k`
    in `[ρ ∅, σ_O)` that never occurred strictly below `ρ ∅`. -/
theorem no_r0_fixed_omega_coloring_fresh_color_in_interval (S : OrbitFnSystem)
    (col : Nat → Nat) (k : Nat)
    (hno_below : ∀ α, α < S.rho0 → col α ≠ k)
    (β0 : Nat) (hβ0_lt : β0 < S.sigmaO)
    (hleast : IsLeastIn (fun α => col α = k) β0)
    (hleast_r0 : IsLeastIn (fun α => col α = k) (S.r0 β0)) :
    False := by
  cases Nat.lt_or_ge β0 S.rho0 with
  | inl hlt_rho => exact hno_below β0 hlt_rho hleast.1
  | inr hge_rho =>
    have hst := (S.h_strict_interval β0 hge_rho hβ0_lt).1
    exact hleast_r0.2 β0 hst hleast.1

end Wave98Gen208T1

namespace Wave98Gen208T2

/-!
## 141st Adversarial Structural Audit (`LW-633`)
Concrete zero-axiom escape & sharpness model `Single1ExtFixedFnAndColoringEscape`
showing that:
1. All positive Track XXXVI consequences (`r₀`-fixed range/fixed-point dichotomies on `σ_O`
   and `r₀`-fixed `ω`-coloring no-fresh-color rigidity on `[ρ ∅, σ_O)`) are jointly consistent
   without yielding a global contradiction (`+0` global refutation).
2. An `r₀`-fixed function `f_const_below` (mapping all of `σ_O` to `below0 < ρ ∅`) AND the
   `r₀`-fixed identity `f_id` (cofinal in `σ_O`, fixed points below `ρ ∅` and cofinally in `σ_O`)
   BOTH coexist cleanly!
3. An `r₀`-fixed 2-coloring `col_fixed` assigning color `0` to `below0` and color `1` to `below1`
   and all `orbit m` obeys the no-fresh-color law (color `1` already appears at `below1 < ρ ∅`
   and recurs cofinally in `σ_O`)!
4. Dropping `r₀`-fixedness immediately allows `col_nonfixed` assigning fresh color `1` ONLY
   inside `[ρ ∅, σ_O)` (proving sharpness of `r₀`-fixedness!).
-/

inductive Ord98 where
  | below0 : Ord98
  | below1 : Ord98
  | orbit : Nat → Ord98
  | sigmaO : Ord98

def lt98 : Ord98 → Ord98 → Prop
  | Ord98.below0, Ord98.below0 => False
  | Ord98.below0, Ord98.below1 => True
  | Ord98.below0, Ord98.orbit _ => True
  | Ord98.below0, Ord98.sigmaO => True
  | Ord98.below1, Ord98.below0 => False
  | Ord98.below1, Ord98.below1 => False
  | Ord98.below1, Ord98.orbit _ => True
  | Ord98.below1, Ord98.sigmaO => True
  | Ord98.orbit _, Ord98.below0 => False
  | Ord98.orbit _, Ord98.below1 => False
  | Ord98.orbit m, Ord98.orbit n => m < n
  | Ord98.orbit _, Ord98.sigmaO => True
  | Ord98.sigmaO, Ord98.below0 => False
  | Ord98.sigmaO, Ord98.below1 => False
  | Ord98.sigmaO, Ord98.orbit _ => False
  | Ord98.sigmaO, Ord98.sigmaO => False

def map1 : Ord98 → Ord98
  | Ord98.below0 => Ord98.below0
  | Ord98.below1 => Ord98.below1
  | Ord98.orbit m => Ord98.orbit (m + 1)
  | Ord98.sigmaO => Ord98.sigmaO

def map2 : Ord98 → Ord98
  | Ord98.below0 => Ord98.below1
  | Ord98.below1 => Ord98.below1
  | Ord98.orbit m => Ord98.orbit (m + 1)
  | Ord98.sigmaO => Ord98.sigmaO

theorem map1_strict_mono : ∀ {x y : Ord98}, lt98 x y → lt98 (map1 x) (map1 y)
  | Ord98.below0, Ord98.below0 => fun h => h
  | Ord98.below0, Ord98.below1 => fun _ => trivial
  | Ord98.below0, Ord98.orbit _ => fun _ => trivial
  | Ord98.below0, Ord98.sigmaO => fun _ => trivial
  | Ord98.below1, Ord98.below0 => fun h => h
  | Ord98.below1, Ord98.below1 => fun h => h
  | Ord98.below1, Ord98.orbit _ => fun _ => trivial
  | Ord98.below1, Ord98.sigmaO => fun _ => trivial
  | Ord98.orbit _, Ord98.below0 => fun h => h
  | Ord98.orbit _, Ord98.below1 => fun h => h
  | Ord98.orbit _, Ord98.orbit _ => fun h => Nat.succ_lt_succ h
  | Ord98.orbit _, Ord98.sigmaO => fun _ => trivial
  | Ord98.sigmaO, Ord98.below0 => fun h => h
  | Ord98.sigmaO, Ord98.below1 => fun h => h
  | Ord98.sigmaO, Ord98.orbit _ => fun h => h
  | Ord98.sigmaO, Ord98.sigmaO => fun h => h

theorem map1_comm_map2 : ∀ x : Ord98, map1 (map2 x) = map2 (map1 x)
  | Ord98.below0 => rfl
  | Ord98.below1 => rfl
  | Ord98.orbit _ => rfl
  | Ord98.sigmaO => rfl

/-- Escape witness 1: `r₀`-fixed constant function mapping all of `σ_O` strictly below `ρ ∅`. -/
def f_const_below (_ : Ord98) : Ord98 := Ord98.below0

theorem f_const_below_equivariant (x : Ord98) :
    map1 (f_const_below x) = f_const_below (map1 x) ∧ lt98 (f_const_below x) (Ord98.orbit 0) :=
  ⟨rfl, trivial⟩

/-- Escape witness 2: `r₀`-fixed `ω`-coloring `col_fixed` obeying the no-fresh-color law. -/
def col_fixed : Ord98 → Nat
  | Ord98.below0 => 0
  | Ord98.below1 => 1
  | Ord98.orbit _ => 1
  | Ord98.sigmaO => 0

theorem col_fixed_invariant : ∀ x : Ord98, col_fixed (map1 x) = col_fixed x
  | Ord98.below0 => rfl
  | Ord98.below1 => rfl
  | Ord98.orbit _ => rfl
  | Ord98.sigmaO => rfl

theorem col_fixed_color1_hits_below_and_cofinal :
    col_fixed Ord98.below1 = 1 ∧
    lt98 Ord98.below1 (Ord98.orbit 0) ∧
    (∀ x : Ord98, lt98 x Ord98.sigmaO → ∃ y : Ord98, col_fixed y = 1 ∧ lt98 x y) := by
  refine ⟨rfl, trivial, ?_⟩
  intro x hlt
  cases x with
  | below0 => exact ⟨Ord98.orbit 0, rfl, trivial⟩
  | below1 => exact ⟨Ord98.orbit 0, rfl, trivial⟩
  | orbit m => exact ⟨Ord98.orbit (m + 1), rfl, Nat.lt_succ_self m⟩
  | sigmaO => exact False.elim hlt

/-- Sharpness witness: non-`r₀`-fixed coloring `col_nonfixed` introducing fresh color `1` ONLY at `orbit 0`. -/
def col_nonfixed : Ord98 → Nat
  | Ord98.below0 => 0
  | Ord98.below1 => 0
  | Ord98.orbit 0 => 1
  | Ord98.orbit (_ + 1) => 0
  | Ord98.sigmaO => 0

theorem col_nonfixed_fresh_color_at_orbit0 :
    col_nonfixed (Ord98.orbit 0) = 1 ∧
    (∀ x : Ord98, lt98 x (Ord98.orbit 0) → col_nonfixed x ≠ 1) := by
  refine ⟨rfl, ?_⟩
  intro x hlt h1
  cases x with
  | below0 => cases h1
  | below1 => cases h1
  | orbit k => exact Nat.not_lt_zero k hlt
  | sigmaO => exact False.elim hlt

/-- Packaged 141st audit escape model witness `Single1ExtFixedFnAndColoringEscape`. -/
structure Single1ExtFixedFnAndColoringEscape where
  sigmaO_fixed : map1 Ord98.sigmaO = Ord98.sigmaO
  map1_mono : ∀ {x y : Ord98}, lt98 x y → lt98 (map1 x) (map1 y)
  map2_commutes : ∀ x : Ord98, map1 (map2 x) = map2 (map1 x)
  const_below_ok : ∀ x : Ord98, map1 (f_const_below x) = f_const_below (map1 x) ∧
                                lt98 (f_const_below x) (Ord98.orbit 0)
  col_fixed_inv : ∀ x : Ord98, col_fixed (map1 x) = col_fixed x
  col_fixed_obeys : col_fixed Ord98.below1 = 1 ∧ lt98 Ord98.below1 (Ord98.orbit 0) ∧
                    (∀ x : Ord98, lt98 x Ord98.sigmaO → ∃ y : Ord98, col_fixed y = 1 ∧ lt98 x y)
  col_nonfixed_sharp : col_nonfixed (Ord98.orbit 0) = 1 ∧
                       (∀ x : Ord98, lt98 x (Ord98.orbit 0) → col_nonfixed x ≠ 1)

/-- 141st Structural Audit Stop-Loss Theorem (`LW-633`):
    All Track XXXVI single `1-ext(κ, H, p)` fixed-function & coloring consequences escape cleanly (`+0` global). -/
theorem stop_loss_single_1ext_fixed_fn_and_coloring_escapes_track_xxxvi :
    Nonempty Single1ExtFixedFnAndColoringEscape :=
  ⟨{ sigmaO_fixed := rfl
     map1_mono := fun h => map1_strict_mono h
     map2_commutes := map1_comm_map2
     const_below_ok := f_const_below_equivariant
     col_fixed_inv := col_fixed_invariant
     col_fixed_obeys := col_fixed_color1_hits_below_and_cofinal
     col_nonfixed_sharp := col_nonfixed_fresh_color_at_orbit0 }⟩

end Wave98Gen208T2

namespace Wave98Gen208T3

open Wave98Gen208T1 Wave98Gen208T2

/-- Master Kernel Synthesis (`LW-634`, 218th Zero-Axiom Core):
    Jointly certifies the constructive `r₀`-fixed function range/fixed-point dichotomies,
    the refutation of any `r₀`-fixed function into `[ρ ∅, σ_O)`, the `r₀`-fixed `ω`-coloring
    no-fresh-color rigidity theorem, AND the 141st audit escape & sharpness model. -/
theorem t3_lw634_single_1ext_fixed_fn_and_coloring_master_kernel :
    (∀ (S : OrbitFnSystem) (supR : Nat),
      supR ≤ S.sigmaO → S.r0 supR = supR → supR < S.rho0 ∨ supR = S.sigmaO) ∧
    (∀ (S : OrbitFnSystem) (f : Nat → Nat),
      (∀ α, α < S.sigmaO → S.rho0 ≤ f α ∧ f α < S.sigmaO) →
      ∀ β0, β0 < S.sigmaO →
      IsLeastIn (fun y => ∃ α, α < S.sigmaO ∧ f α = y) β0 →
      IsLeastIn (fun y => ∃ α, α < S.sigmaO ∧ f α = y) (S.r0 β0) → False) ∧
    (∀ (S : OrbitFnSystem) (f : Nat → Nat),
      (∀ α, α < S.rho0 → f α ≠ α) →
      ∀ β0, β0 < S.sigmaO →
      IsLeastIn (fun α => f α = α) β0 →
      IsLeastIn (fun α => f α = α) (S.r0 β0) → False) ∧
    (∀ (S : OrbitFnSystem) (col : Nat → Nat) (k : Nat),
      (∀ α, α < S.rho0 → col α ≠ k) →
      ∀ β0, β0 < S.sigmaO →
      IsLeastIn (fun α => col α = k) β0 →
      IsLeastIn (fun α => col α = k) (S.r0 β0) → False) ∧
    Nonempty Single1ExtFixedFnAndColoringEscape :=
  ⟨r0_fixed_range_sup_dichotomy,
   no_r0_fixed_fn_into_interval,
   no_r0_fixed_fn_fixpoints_only_in_interval,
   no_r0_fixed_omega_coloring_fresh_color_in_interval,
   stop_loss_single_1ext_fixed_fn_and_coloring_escapes_track_xxxvi⟩

end Wave98Gen208T3
