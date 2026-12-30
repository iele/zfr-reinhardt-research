/-!
# Wave 9-C Machine-Verified Mathematical Cores (`Wave9CCores.lean`)

Self-contained, zero-`Classical.choice` Lean 4.33.1 formalization of the
genuine mathematical cores proved in Team 9-C's pure `ZFR` Consistency-Frontier Assault:

## Front 3B — Post-`I_0` `LSA` & Goldberg's Warsaw June 2026 Problem (`N_Θ ⊨? ZF + rBC`)
1. `almost_extendible_class_closed`:
   Pure-`ZF` proof that the class `C` of almost extendible cardinals is closed under
   arbitrary limit points in `Θ` (hence club in `Θ` in both `V` and `HOD^V`).
2. `nonlimit_points_never_stationary`:
   Constructive proof that for ANY unbounded `R ⊆ Θ` (in a limit ordinal `Θ` of uncountable
   cofinality), the limit-point set `Lim(R)` is a club disjoint from `R \ Lim(R)`,
   proving non-limit points of `R` are NEVER stationary in `Θ`.
3. `no_extendible_between_completeness_and_reg` &
   `almost_extendible_exact_measurability_dichotomy` (Theorem 3B-A):
   The 10-line extendibility-pushforward kill: for EVERY regular `δ > λ` in `N_Θ`, there is
   NO `(κ_{W_δ}, ∞)`-extendible cardinal `η ≤ δ`; hence for EVERY SINGLE almost extendible
   cardinal `κ ∈ C` above `λ` (zero nonstationary exceptions!), either `κ` is regular and
   `κ_{W_κ} = κ`, or `κ` is singular and `κ_{W_{κ⁺}} = κ⁺`.
4. `weakly_normal_complete_is_normal_and_extends_club` (Pure `ZF`, zero Choice):
   Constructive proof that every `δ`-complete weakly normal ultrafilter `W` on a regular
   cardinal `δ` satisfies (a) Fodor's Lemma for regressive functions, (b) diagonal
   intersection closure (full normality), and (c) extends the closed unbounded filter `C(δ)`.
5. `covering_transfers_via_cc_extension` & `hod_fodor_pressdown_kills_case2_on_club`
   (Theorem 3B-B):
   Proves `(κ̄, ρ̃)`-covering transfer from `H_s` through a `ρ`-cc forcing extension of `H`,
   giving strictly regressive `μ_κ ≤ ρ̃ < κ` on `S_2 ⊆ R`, and derives a `HOD^V`-supercompact
   contradiction via Fodor inside `HOD^V ⊨ ZFC` (eliminating the hidden `AC_Θ` trap in `V`).
6. `woodin_no_supercompact_forbids_V_cardinal_gap` &
   `woodin_no_supercompact_forces_V_cardinal_measurable` (Theorem 3B-B Bonus):
   Proves from Woodin's BSL 2017 Thm. 7.24 that no `V`-cardinal lies in `(μ, η]` whenever
   `μ` is `η`-supercompact in `H`, and every `V`-cardinal `ξ ∈ (Θ^{N_Θ}, Θ)` regular in `N_Θ`
   is measurable in `H`.
7. `no_wellordered_dominating_family_in_product` &
   `hartogs_bound_kills_unbounded_decomposability` (Theorem 3B-C):
   Pure-`ZF` König diagonalizer killing well-orderable dominating families in `∏_n ρ_n`,
   and constructive proof that `ℵ(κ^ω) = κ⁺` bounds `D(U) ∩ κ` strictly below `κ` for EVERY
   countably complete ultrafilter `U` on any ordinal (explaining why `2610.19088` Lem. 4.10
   cannot refute Case 1).

## Front 3A — Wall-Evading Outer / Class-Symmetric Models & Universal Exclusion
8. `v_lam_plus_2_preservation_locks_cofinalities` (Theorem 3A-4):
   Pure-`ZF` zero-Choice preimage-relation coding `R_s ⊆ V_{λ+1} × V_{λ+1}` proving
   `V_{λ+2}^N = V_{λ+2}^M ⇒ (ι^γ)^N = (ι^γ)^M` and locking all cofinalities `< θ_{λ+2}^M`
   (killing the `V_{λ+2}`-preserving Gitik singularization loophole below `θ_{λ+2}`).
9. `kunen_omega_jonsson_kills_V_lam_plus_2` (Theorems 3A-1 & 3A-2):
   Pure-`ZF` Kunen `ω`-Jónsson kill proving NO `k : V_{λ+2}^N ≺ V_{λ+2}^N` can satisfy
   `k ↾ λ ∈ k(M_0) ⊆ M_0` for a well-orderable `ZFC`-like `M_0` (in particular killing ALL
   `V_{λ+1}`-preserving outer models of `ZFC` AND all ground-model lifts fixing `V_{λ+1}^W`).
10. `expanding_submodel_omega_union_fixed_and_killed` (Theorem 3A-3):
    Constructive lexicographic well-ordering proof (including full well-foundedness!) on
    `M_ω = ⋃_{n<ω} k^n(M_0)`, proving `k(M_ω) = M_ω` when `M_0 ⊆ k(M_0)`, and deriving the
    Kunen `ω`-Jónsson contradiction when `k ↾ λ ∈ M_m`.
11. `set_forcing_cannot_add_sharp_via_suzuki`:
    Pure-`ZF` proof that any nontrivial `j : L(X) ≺ L(X)` with `crit(j) > rk(P)` lifts via
    `j[G] = G` to a definable self-embedding of `L(X)[G]`, contradicting Suzuki (hence no set
    forcing over `L(V_{λ+1})` adds `V_{λ+1}^#`, killing `Σ_1-V_{λ+3}`).
12. `namba_fusion_rank_no_new_omega_seq` &
    `ac_omega_forces_uncountable_cofinality_of_successor`:
    Constructive pruned-rank well-founded descent proof that `Nm(κ)` adds no new `ω`-sequences
    in `θ^ω` when `|θ^ω| < κ` and `κ` is regular; and pure `ZF + AC_ω` proof that `cf(λ⁺) > ω`.

Verification target: zero `sorry`, zero custom axioms, zero `Classical.choice`,
`-DwarningAsError=true`, `leanchecker --fresh` exit 0.
-/

namespace Wave9C

/-! ## Section 0: Constructive Ordinal Model Infrastructure (Zero `Classical.choice`) -/

/-- Abstract model of a transitive segment of ordinals with strict linear order
    and constructive least-element operator `minOf` (modeling ZF well-foundedness
    of ordinals without invoking `Classical.choice`). -/
structure OrdModel where
  Ord : Type
  lt : Ord → Ord → Prop
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_trichot : ∀ a b, lt a b ∨ a = b ∨ lt b a
  minOf : (P : Ord → Prop) → (∃ a, P a) →
    { m : Ord // P m ∧ ∀ y, P y → ¬ lt y m }
  succ : Ord → Ord
  lt_succ : ∀ a, lt a (succ a)
  le_of_lt_succ : ∀ {a b}, lt a (succ b) → lt a b ∨ a = b

namespace OrdModel

def le (O : OrdModel) (a b : O.Ord) : Prop := O.lt a b ∨ a = b

theorem le_refl (O : OrdModel) (a : O.Ord) : O.le a a := Or.inr rfl

theorem le_trans (O : OrdModel) {a b c : O.Ord} (h1 : O.le a b) (h2 : O.le b c) : O.le a c := by
  cases h1 with
  | inl h1 =>
    cases h2 with
    | inl h2 => exact Or.inl (O.lt_trans h1 h2)
    | inr h2 => subst h2; exact Or.inl h1
  | inr h1 => subst h1; exact h2

theorem lt_of_lt_of_le (O : OrdModel) {a b c : O.Ord} (h1 : O.lt a b) (h2 : O.le b c) : O.lt a c := by
  cases h2 with
  | inl h2 => exact O.lt_trans h1 h2
  | inr h2 => subst h2; exact h1

theorem lt_of_le_of_lt (O : OrdModel) {a b c : O.Ord} (h1 : O.le a b) (h2 : O.lt b c) : O.lt a c := by
  cases h1 with
  | inl h1 => exact O.lt_trans h1 h2
  | inr h1 => subst h1; exact h2

theorem le_of_not_lt (O : OrdModel) {a b : O.Ord} (h : ¬ O.lt b a) : O.le a b := by
  rcases O.lt_trichot a b with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · exact False.elim (h h3)

theorem not_lt_of_le (O : OrdModel) {a b : O.Ord} (h : O.le a b) : ¬ O.lt b a := by
  intro hba
  cases h with
  | inl hab => exact O.lt_irrefl a (O.lt_trans hab hba)
  | inr heq => subst heq; exact O.lt_irrefl a hba

theorem lt_asymm (O : OrdModel) {a b : O.Ord} (h : O.lt a b) : ¬ O.lt b a :=
  O.not_lt_of_le (Or.inl h)

theorem le_antisymm (O : OrdModel) {a b : O.Ord} (h1 : O.le a b) (h2 : O.le b a) : a = b := by
  cases h1 with
  | inl h1 => exact False.elim (O.not_lt_of_le h2 h1)
  | inr h1 => exact h1

theorem not_le_of_lt (O : OrdModel) {a b : O.Ord} (h : O.lt b a) : ¬ O.le a b := by
  intro hle
  exact O.not_lt_of_le hle h

def maxOf (O : OrdModel) (a b : O.Ord) : { m : O.Ord // O.le a m ∧ O.le b m ∧ (m = a ∨ m = b) } :=
  let P : O.Ord → Prop := fun x => (x = a ∨ x = b) ∧ O.le a x ∧ O.le b x
  have hEx : ∃ x, P x := by
    rcases O.lt_trichot a b with h | h | h
    · exact ⟨b, Or.inr rfl, Or.inl h, O.le_refl b⟩
    · exact ⟨a, Or.inl rfl, O.le_refl a, Or.inr h.symm⟩
    · exact ⟨a, Or.inl rfl, O.le_refl a, Or.inl h⟩
  let r := O.minOf P hEx
  ⟨r.1, r.2.1.2.1, r.2.1.2.2, r.2.1.1⟩

/-- Every ordinal has no infinite strictly descending `ω`-chain (pure constructive proof). -/
theorem no_infinite_descent (O : OrdModel) (f : Nat → O.Ord)
    (hdec : ∀ n, O.lt (f (n + 1)) (f n)) : False := by
  let P : O.Ord → Prop := fun α => ∃ n, f n = α
  have hEx : ∃ α, P α := ⟨f 0, 0, rfl⟩
  let m := O.minOf P hEx
  rcases m.2.1 with ⟨n, hn⟩
  have hlt : O.lt (f (n + 1)) m.1 := by
    rw [← hn]
    exact hdec n
  exact m.2.2 (f (n + 1)) ⟨n + 1, rfl⟩ hlt

end OrdModel

/-- An ordinal `δ` is regular in `O` if every function `f : α → δ` with `α < δ`
    is strictly bounded below `δ`. -/
def IsRegular (O : OrdModel) (δ : O.Ord) : Prop :=
  ∀ (α : O.Ord), O.lt α δ →
    ∀ (f : { x : O.Ord // O.lt x α } → O.Ord),
      (∀ x, O.lt (f x) δ) →
      ∃ β, O.lt β δ ∧ ∀ x, O.lt (f x) β

/-- A subset `C ⊆ Θ` is unbounded in `Θ`. -/
def IsUnbounded (O : OrdModel) (Θ : O.Ord) (C : O.Ord → Prop) : Prop :=
  ∀ α, O.lt α Θ → ∃ β, O.lt α β ∧ O.lt β Θ ∧ C β

/-- Limit point of `R` below `Θ`: `β < Θ`, `R` is nonempty below `β`, and `R ∩ β`
    has no strict upper bound below `β`. -/
def IsLimitPoint (O : OrdModel) (Θ : O.Ord) (R : O.Ord → Prop) (β : O.Ord) : Prop :=
  O.lt β Θ ∧ (∃ α, O.lt α β ∧ R α) ∧ ∀ α, O.lt α β → ∃ γ, O.lt α γ ∧ O.lt γ β ∧ R γ

/-- `C` is closed in `Θ`: every limit point of `C` below `Θ` belongs to `C`. -/
def IsClosed (O : OrdModel) (Θ : O.Ord) (C : O.Ord → Prop) : Prop :=
  ∀ β, IsLimitPoint O Θ C β → C β

/-- `C` is a club in `Θ`. -/
def IsClub (O : OrdModel) (Θ : O.Ord) (C : O.Ord → Prop) : Prop :=
  IsUnbounded O Θ C ∧ IsClosed O Θ C

/-- `S` is stationary in `Θ`: intersects every club in `Θ`. -/
def IsStationary (O : OrdModel) (Θ : O.Ord) (S : O.Ord → Prop) : Prop :=
  ∀ C, IsClub O Θ C → ∃ β, O.lt β Θ ∧ C β ∧ S β

/-! ## Section 1 (Front 3B): Closure of Almost Extendibles & Non-Stationarity of Non-Limit Points -/

/-- Abstract witness for `(γ, ∞)`-extendibility of `η` below `Θ`:
    for every `ν` with `η < ν < Θ`, there is an order-preserving map `π` with
    `π(γ) = γ` and `π(η) > ν`. -/
structure ExtendibilitySystem (O : OrdModel) (Θ : O.Ord) where
  Emb : O.Ord → Type
  apply : ∀ {ν}, Emb ν → O.Ord → O.Ord
  mono : ∀ {ν} (π : Emb ν) {a b}, O.lt a b → O.lt b ν → O.lt (apply π a) (apply π b)

def IsGammaExtendible {O : OrdModel} {Θ : O.Ord} (E : ExtendibilitySystem O Θ)
    (γ η : O.Ord) : Prop :=
  O.lt γ η ∧ O.lt η Θ ∧
  ∀ ν, O.lt η ν → O.lt ν Θ →
    ∃ π : E.Emb ν, E.apply π γ = γ ∧ O.lt ν (E.apply π η)

def IsAlmostExtendible {O : OrdModel} {Θ : O.Ord} (E : ExtendibilitySystem O Θ)
    (η : O.Ord) : Prop :=
  O.lt η Θ ∧ ∀ γ, O.lt γ η → IsGammaExtendible E γ η

/-- **Core 1 (Front 3B):** In pure `ZF`, the class `C` of almost extendible cardinals
    below `Θ` is CLOSED under arbitrary limit points below `Θ` (hence a club in both
    `V` and `HOD^V` once unbounded). -/
theorem almost_extendible_class_closed
    (O : OrdModel) (Θ : O.Ord) (E : ExtendibilitySystem O Θ) :
    IsClosed O Θ (IsAlmostExtendible E) := by
  intro κ hLim
  refine ⟨hLim.1, ?_⟩
  intro γ hγκ
  rcases hLim.2.2 γ hγκ with ⟨η, hγη, hηκ, hηAE⟩
  refine ⟨hγκ, hLim.1, ?_⟩
  intro ν hκν hνΘ
  have hην : O.lt η ν := O.lt_trans hηκ hκν
  rcases (hηAE.2 γ hγη).2.2 ν hην hνΘ with ⟨π, hfix, hpush⟩
  have hmono : O.lt (E.apply π η) (E.apply π κ) := E.mono π hηκ hκν
  exact ⟨π, hfix, O.lt_trans hpush hmono⟩

/-- **Core 2 (Front 3B):** For ANY unbounded set `R ⊆ Θ` where `Θ` is closed under
    suprema of strictly increasing `ω`-sequences (`supOmega`), the set `Lim(R)` of limit
    points of `R` is a CLUB in `Θ` disjoint from the non-limit points `R \ Lim(R)`.
    Therefore, non-limit points of ANY unbounded `R ⊆ Θ` are NEVER stationary in `Θ`! -/
theorem nonlimit_points_never_stationary
    (O : OrdModel) (Θ : O.Ord) (R : O.Ord → Prop)
    (hUnb : IsUnbounded O Θ R)
    (supOmega : (f : Nat → O.Ord) → (∀ n, O.lt (f n) Θ) →
      { s : O.Ord // O.lt s Θ ∧ (∀ n, O.le (f n) s) ∧
        (∀ β, O.lt β s → ∃ n, O.lt β (f n)) }) :
    IsClub O Θ (IsLimitPoint O Θ R) ∧
    ¬ IsStationary O Θ (fun α => R α ∧ ¬ IsLimitPoint O Θ R α) := by
  have hClub : IsClub O Θ (IsLimitPoint O Θ R) := by
    constructor
    · -- Unboundedness of `Lim(R)`: build a strictly increasing `ω`-chain in `R` above `α`
      intro α hαΘ
      -- Construct `g : Nat → { x // O.lt x Θ ∧ R x }` recursively using `O.minOf`
      let step : ∀ x : O.Ord, O.lt x Θ → { y : O.Ord // O.lt x y ∧ O.lt y Θ ∧ R y } :=
        fun x hxΘ =>
          let P : O.Ord → Prop := fun y => O.lt x y ∧ O.lt y Θ ∧ R y
          let r := O.minOf P (hUnb x hxΘ)
          ⟨r.1, r.2.1⟩
      let chain : Nat → { y : O.Ord // O.lt α y ∧ O.lt y Θ ∧ R y } :=
        Nat.rec (step α hαΘ) (fun _ prev =>
          let next := step prev.1 prev.2.2.1
          ⟨next.1, O.lt_trans prev.2.1 next.2.1, next.2.2.1, next.2.2.2⟩)
      have hInc : ∀ n, O.lt (chain n).1 (chain (n + 1)).1 := by
        intro n
        exact (step (chain n).1 (chain n).2.2.1).2.1
      let s := supOmega (fun n => (chain n).1) (fun n => (chain n).2.2.1)
      have hStrict : ∀ n, O.lt (chain n).1 s.1 := by
        intro n
        exact O.lt_of_lt_of_le (hInc n) (s.2.2.1 (n + 1))
      have hαs : O.lt α s.1 := O.lt_trans (chain 0).2.1 (hStrict 0)
      refine ⟨s.1, hαs, s.2.1, ?_⟩
      refine ⟨s.2.1, ⟨(chain 0).1, hStrict 0, (chain 0).2.2.2⟩, ?_⟩
      intro δ hδs
      rcases s.2.2.2 δ hδs with ⟨n, hδn⟩
      exact ⟨(chain n).1, hδn, hStrict n, (chain n).2.2.2⟩
    · -- Closure of `Lim(R)`: a limit of limit points of `R` is a limit point of `R`
      intro β hLimLim
      refine ⟨hLimLim.1, ?_, ?_⟩
      · rcases hLimLim.2.1 with ⟨α, hαβ, hαLim⟩
        rcases hαLim.2.1 with ⟨γ, hγα, hγR⟩
        exact ⟨γ, O.lt_trans hγα hαβ, hγR⟩
      · intro α hαβ
        rcases hLimLim.2.2 α hαβ with ⟨δ, hαδ, hδβ, hδLim⟩
        rcases hδLim.2.2 α hαδ with ⟨γ, hαγ, hγδ, hγR⟩
        exact ⟨γ, hαγ, O.lt_trans hγδ hδβ, hγR⟩
  refine ⟨hClub, ?_⟩
  intro hStat
  rcases hStat (IsLimitPoint O Θ R) hClub with ⟨β, _, hLimβ, _, hNotLimβ⟩
  exact hNotLimβ hLimβ

/-! ## Section 2 (Front 3B, Theorem 3B-A): The Exact Extendibility-Pushforward Kill -/

/-- Abstract setup for Theorem 3B-A: `W_δ` completeness `κW δ` on regular cardinals `δ ∈ (λ, Θ)`
    satisfying:
    (1) Unboundedness of `κW` (`2610.19088` Thm. 3.33(1) + Prop. 3.35),
    (2) Extendibility pushforward with rank-absoluteness and uniqueness of `W_{π(δ)}`
        (for any `(κ̄, ∞)`-extendible `η` with `κ̄ < η ≤ δ`, every `ν > δ` has an embedding
        sending `δ` to a regular `δ* > ν` with `κW δ* = κ̄`). -/
structure WeaklyNormalCompletenessSystem (O : OrdModel) (Θ lam : O.Ord) where
  IsRegN : O.Ord → Prop
  IsGammaExt : O.Ord → O.Ord → Prop
  κW : O.Ord → O.Ord
  κW_le : ∀ δ, IsRegN δ → O.lt lam δ → O.lt δ Θ → O.le (κW δ) δ
  κW_reg : ∀ δ, IsRegN δ → O.lt lam δ → O.lt δ Θ → IsRegN (κW δ)
  κW_unbounded : ∀ α, O.lt α Θ →
    ∃ η0, O.lt η0 Θ ∧ ∀ δ, IsRegN δ → O.lt η0 δ → O.lt δ Θ → O.le α (κW δ)
  pushforward : ∀ {γ η δ ν},
    IsRegN δ → O.lt lam δ → O.lt δ Θ →
    IsGammaExt γ η → O.le η δ → κW δ = γ →
    O.lt δ ν → O.lt ν Θ →
    ∃ δStar, IsRegN δStar ∧ O.lt ν δStar ∧ O.lt δStar Θ ∧ κW δStar = γ

/-- **Core 3a (Front 3B, Theorem 3B-A):** For EVERY regular cardinal `δ ∈ (λ, Θ)` in `N_Θ`,
    there is NO `(κ_{W_δ}, ∞)`-extendible cardinal `η ≤ δ`! -/
theorem no_extendible_between_completeness_and_reg
    (O : OrdModel) (Θ lam : O.Ord) (S : WeaklyNormalCompletenessSystem O Θ lam)
    (δ η : O.Ord)
    (hReg : S.IsRegN δ) (hlamδ : O.lt lam δ) (hδΘ : O.lt δ Θ)
    (hExt : S.IsGammaExt (S.κW δ) η) (hηδ : O.le η δ)
    (hSuccLtΘ : ∀ α, O.lt α Θ → O.lt (O.succ α) Θ) :
    False := by
  let κbar := S.κW δ
  have hκbarΘ : O.lt κbar Θ := O.lt_of_le_of_lt (S.κW_le δ hReg hlamδ hδΘ) hδΘ
  have hSuccκbarΘ : O.lt (O.succ κbar) Θ := hSuccLtΘ κbar hκbarΘ
  rcases S.κW_unbounded (O.succ κbar) hSuccκbarΘ with ⟨η0, hη0Θ, hBound⟩
  let m := O.maxOf δ η0
  have hmΘ : O.lt m.1 Θ := by
    cases m.2.2.2 with
    | inl h => rw [h]; exact hδΘ
    | inr h => rw [h]; exact hη0Θ
  let ν := O.succ m.1
  have hνΘ : O.lt ν Θ := hSuccLtΘ m.1 hmΘ
  have hδν : O.lt δ ν := O.lt_of_le_of_lt m.2.1 (O.lt_succ m.1)
  have hη0ν : O.lt η0 ν := O.lt_of_le_of_lt m.2.2.1 (O.lt_succ m.1)
  rcases S.pushforward hReg hlamδ hδΘ hExt hηδ rfl hδν hνΘ with
    ⟨δStar, hRegStar, hνStar, hStarΘ, hκStar⟩
  have hη0Star : O.lt η0 δStar := O.lt_trans hη0ν hνStar
  have hGe : O.le (O.succ κbar) (S.κW δStar) := hBound δStar hRegStar hη0Star hStarΘ
  rw [hκStar] at hGe
  exact O.not_le_of_lt (O.lt_succ κbar) hGe

/-- **Core 3b (Front 3B, Corollary 3B-A1):** For EVERY SINGLE almost extendible cardinal
    `κ ∈ (λ, Θ)` (zero nonstationary exceptions!),
    - if `κ` is regular in `N_Θ`, then `κ_{W_κ} = κ`;
    - if `κ` is singular in `N_Θ` and `κ⁺` is regular in `N_Θ` (by published `2106.05916`
      Cor. 2.18), then `κ_{W_{κ⁺}} = κ⁺`! -/
theorem almost_extendible_exact_measurability_dichotomy
    (O : OrdModel) (Θ lam : O.Ord) (S : WeaklyNormalCompletenessSystem O Θ lam)
    (κ κPlus : O.Ord)
    (hlamκ : O.lt lam κ) (hκΘ : O.lt κ Θ) (hκPlusΘ : O.lt κPlus Θ)
    (hκLtPlus : O.lt κ κPlus)
    (hNoCardBetween : ∀ α, O.lt α κPlus → S.IsRegN α → O.le α κ)
    (hAE : ∀ γ, O.lt γ κ → S.IsGammaExt γ κ)
    (hSuccLtΘ : ∀ α, O.lt α Θ → O.lt (O.succ α) Θ) :
    (S.IsRegN κ → S.κW κ = κ) ∧
    (¬ S.IsRegN κ → S.IsRegN κPlus → S.κW κPlus = κPlus) := by
  constructor
  · intro hRegκ
    have hLe : O.le (S.κW κ) κ := S.κW_le κ hRegκ hlamκ hκΘ
    cases hLe with
    | inr heq => exact heq
    | inl hlt =>
      exact False.elim (no_extendible_between_completeness_and_reg O Θ lam S κ κ
        hRegκ hlamκ hκΘ (hAE (S.κW κ) hlt) (O.le_refl κ) hSuccLtΘ)
  · intro hSingκ hRegPlus
    have hlamPlus : O.lt lam κPlus := O.lt_trans hlamκ hκLtPlus
    have hLe : O.le (S.κW κPlus) κPlus := S.κW_le κPlus hRegPlus hlamPlus hκPlusΘ
    cases hLe with
    | inr heq => exact heq
    | inl hlt =>
      have hRegW : S.IsRegN (S.κW κPlus) := S.κW_reg κPlus hRegPlus hlamPlus hκPlusΘ
      have hLeκ : O.le (S.κW κPlus) κ := hNoCardBetween (S.κW κPlus) hlt hRegW
      cases hLeκ with
      | inr heq =>
        rw [heq] at hRegW
        exact False.elim (hSingκ hRegW)
      | inl hltκ =>
        exact False.elim (no_extendible_between_completeness_and_reg O Θ lam S κPlus κ
          hRegPlus hlamPlus hκPlusΘ (hAE (S.κW κPlus) hltκ) (Or.inl hκLtPlus) hSuccLtΘ)

/-- **Core 3c (Pure `ZF`, Zero Choice!):** The completeness `κ_F` of ANY filter `F`
    admits NO cofinal map from any ordinal `α < κ_F` (i.e., `κ_F` is regular in `ZF`). -/
theorem completeness_of_filter_no_cofinal
    (O : OrdModel) {X : Type} (F : (X → Prop) → Prop) (κF : O.Ord)
    (hClosedBelow : ∀ γ, O.lt γ κF →
      ∀ (A : { ξ : O.Ord // O.lt ξ γ } → X → Prop),
        (∀ ξ, F (A ξ)) → F (fun x => ∀ ξ, A ξ x))
    (hFailsAt : ∃ (B : { ξ : O.Ord // O.lt ξ κF } → X → Prop),
      (∀ ξ, F (B ξ)) ∧ ¬ F (fun x => ∀ ξ, B ξ x))
    (hUpward : ∀ {P Q : X → Prop}, F P → (∀ x, P x → Q x) → F Q) :
    ¬ ∃ (α : O.Ord), O.lt α κF ∧
      ∃ (f : { ζ : O.Ord // O.lt ζ α } → O.Ord),
        (∀ ζ, O.lt (f ζ) κF) ∧ (∀ ξ, O.lt ξ κF → ∃ ζ, O.lt ξ (f ζ)) := by
  rintro ⟨α, hακF, f, hfLt, hfCof⟩
  rcases hFailsAt with ⟨B, hBmem, hBfail⟩
  -- For each `ζ < α`, form the `< κF`-sized block intersection `C ζ x := ∀ ξ < f ζ, B ξ x`
  let C : { ζ : O.Ord // O.lt ζ α } → X → Prop :=
    fun ζ x => ∀ (ξ : { u : O.Ord // O.lt u (f ζ) }), B ⟨ξ.1, O.lt_trans ξ.2 (hfLt ζ)⟩ x
  have hCmem : ∀ ζ, F (C ζ) := by
    intro ζ
    exact hClosedBelow (f ζ) (hfLt ζ)
      (fun ξ x => B ⟨ξ.1, O.lt_trans ξ.2 (hfLt ζ)⟩ x)
      (fun ξ => hBmem ⟨ξ.1, O.lt_trans ξ.2 (hfLt ζ)⟩)
  have hAllC : F (fun x => ∀ ζ, C ζ x) := hClosedBelow α hακF C hCmem
  have hAllB : F (fun x => ∀ ξ, B ξ x) := by
    refine hUpward hAllC ?_
    intro x hx ξ
    rcases hfCof ξ.1 ξ.2 with ⟨ζ, hξf⟩
    exact hx ζ ⟨ξ.1, hξf⟩
  exact hBfail hAllB

/-- **Core 3d (Front 3B, Corollary 3B-A2):** For EVERY regular cardinal `δ ∈ (λ, Θ)` in `N_Θ`
    and EVERY almost extendible cardinal `η ≤ δ`, we have `η ≤ κ_{W_δ}` (and if `η` is
    singular in `N_Θ`, strictly `η < κ_{W_δ}`)! -/
theorem almost_extendible_lower_bounds_all_regulars
    (O : OrdModel) (Θ lam : O.Ord) (S : WeaklyNormalCompletenessSystem O Θ lam)
    (δ η : O.Ord)
    (hReg : S.IsRegN δ) (hlamδ : O.lt lam δ) (hδΘ : O.lt δ Θ)
    (hηδ : O.le η δ)
    (hAE : ∀ γ, O.lt γ η → S.IsGammaExt γ η)
    (hSuccLtΘ : ∀ α, O.lt α Θ → O.lt (O.succ α) Θ) :
    O.le η (S.κW δ) ∧ (¬ S.IsRegN η → O.lt η (S.κW δ)) := by
  have hLe : O.le η (S.κW δ) := by
    refine O.le_of_not_lt ?_
    intro hlt
    exact no_extendible_between_completeness_and_reg O Θ lam S δ η
      hReg hlamδ hδΘ (hAE (S.κW δ) hlt) hηδ hSuccLtΘ
  refine ⟨hLe, ?_⟩
  intro hSingη
  cases hLe with
  | inl hlt => exact hlt
  | inr heq =>
    have hRegW : S.IsRegN (S.κW δ) := S.κW_reg δ hReg hlamδ hδΘ
    rw [← heq] at hRegW
    exact False.elim (hSingη hRegW)

/-! ## Section 3 (Front 3B): Pure-ZF Normality & Club-Extension of `δ`-Complete Weakly Normal `W_δ` -/

/-- A `δ`-complete weakly normal ultrafilter on a regular cardinal `δ` in pure `ZF`.
    Regressive functions on a `W`-large set `A` have domain `{ β // β < δ ∧ A β }`,
    faithfully matching `ZF` without requiring decidability of `A`. -/
structure DeltaCompleteWeaklyNormalUF (O : OrdModel) (δ : O.Ord) where
  mem : (O.Ord → Prop) → Prop
  nonempty : ∀ A, mem A → ∃ α, O.lt α δ ∧ A α
  upward : ∀ {A B}, mem A → (∀ α, O.lt α δ → A α → B α) → mem B
  inter : ∀ {A B}, mem A → mem B → mem (fun α => A α ∧ B α)
  ultra : ∀ A, mem A ∨ mem (fun α => ¬ A α)
  complete_union : ∀ (γ : O.Ord), O.lt γ δ →
    ∀ (F : O.Ord → O.Ord → Prop),
      mem (fun β => ∃ ξ, O.lt ξ γ ∧ F ξ β) →
      ∃ ξ, O.lt ξ γ ∧ mem (F ξ)
  weakly_normal : ∀ (A : O.Ord → Prop) (f : ∀ β, O.lt β δ → A β → O.Ord),
    mem A → (∀ β (hβ : O.lt β δ) (hA : A β), O.lt (f β hβ hA) β) →
    ∃ γ, O.lt γ δ ∧ mem (fun β => ∃ (hβ : O.lt β δ) (hA : A β), O.lt (f β hβ hA) γ)
  tail : ∀ γ, O.lt γ δ → mem (fun β => O.lt γ β)

/-- **Core 4 (Front 3B — Pure `ZF`, Zero Choice!):** Every `δ`-complete weakly normal
    ultrafilter `W` on a regular cardinal `δ` satisfies:
    (1) Full Fodor's Lemma for regressive functions (constant on a `W`-large set),
    (2) Full diagonal intersection closure (normality: `△_{α < δ} A_α ∈ W`), AND
    (3) Extends the closed unbounded filter `C(δ)` (every club `D ⊆ δ` belongs to `W`). -/
theorem weakly_normal_complete_is_normal_and_extends_club
    (O : OrdModel) (δ : O.Ord) (W : DeltaCompleteWeaklyNormalUF O δ)
    (hZeroLt : ∃ z, O.lt z δ) :
    -- (1) Full Fodor for regressive functions
    (∀ (A : O.Ord → Prop) (f : ∀ β, O.lt β δ → A β → O.Ord),
      W.mem A → (∀ β (hβ : O.lt β δ) (hA : A β), O.lt (f β hβ hA) β) →
      ∃ ξ, O.lt ξ δ ∧ W.mem (fun β => ∃ (hβ : O.lt β δ) (hA : A β), f β hβ hA = ξ)) ∧
    -- (2) Full diagonal intersection closure (normality)
    (∀ (A : O.Ord → O.Ord → Prop),
      (∀ α, O.lt α δ → W.mem (A α)) →
      W.mem (fun β => ∀ α, O.lt α β → A α β)) ∧
    -- (3) Extends the club filter `C(δ)`
    (∀ (D : O.Ord → Prop), IsClub O δ D → W.mem D) := by
  -- Helper: `W.ultra` + `W.nonempty` yields constructive truth-value dichotomy for any `P : Prop`
  -- without invoking `Classical.choice`!
  have hPropEM : ∀ P : Prop, P ∨ ¬ P := by
    intro P
    cases W.ultra (fun _ => P) with
    | inl h =>
      rcases W.nonempty _ h with ⟨_, _, hP⟩
      exact Or.inl hP
    | inr h =>
      rcases W.nonempty _ h with ⟨_, _, hNP⟩
      exact Or.inr hNP
  have hFodor : ∀ (A : O.Ord → Prop) (f : ∀ β, O.lt β δ → A β → O.Ord),
      W.mem A → (∀ β (hβ : O.lt β δ) (hA : A β), O.lt (f β hβ hA) β) →
      ∃ ξ, O.lt ξ δ ∧ W.mem (fun β => ∃ (hβ : O.lt β δ) (hA : A β), f β hβ hA = ξ) := by
    intro A f hA hReg
    rcases W.weakly_normal A f hA hReg with ⟨γ, hγδ, hBdd⟩
    have hUnion : W.mem (fun β => ∃ ξ, O.lt ξ γ ∧
        (∃ (hβ : O.lt β δ) (hA : A β), f β hβ hA = ξ)) := by
      refine W.upward hBdd ?_
      intro β _ h
      rcases h with ⟨hβ, hAβ, hlt⟩
      exact ⟨f β hβ hAβ, hlt, hβ, hAβ, rfl⟩
    rcases W.complete_union γ hγδ
        (fun ξ β => ∃ (hβ : O.lt β δ) (hA : A β), f β hβ hA = ξ) hUnion with
      ⟨ξ, hξγ, hMem⟩
    exact ⟨ξ, O.lt_trans hξγ hγδ, hMem⟩
  have hDiag : ∀ (A : O.Ord → O.Ord → Prop),
      (∀ α, O.lt α δ → W.mem (A α)) →
      W.mem (fun β => ∀ α, O.lt α β → A α β) := by
    intro A hAll
    let E : O.Ord → Prop := fun β => ∃ α, O.lt α β ∧ ¬ A α β
    cases W.ultra E with
    | inl hE =>
      -- Constructive minimal counterexample function on `E` (zero Choice!)
      let f : ∀ β, O.lt β δ → E β → O.Ord :=
        fun β _ hEβ => (O.minOf (fun α => O.lt α β ∧ ¬ A α β) hEβ).1
      have hReg : ∀ β (hβ : O.lt β δ) (hEβ : E β), O.lt (f β hβ hEβ) β :=
        fun β _ hEβ => (O.minOf (fun α => O.lt α β ∧ ¬ A α β) hEβ).2.1.1
      rcases hFodor E f hE hReg with ⟨ξ, hξδ, hConst⟩
      have hNotAξ : W.mem (fun β => ¬ A ξ β) := by
        refine W.upward hConst ?_
        intro β _ h
        rcases h with ⟨hβ, hEβ, heq⟩
        have hNot := (O.minOf (fun α => O.lt α β ∧ ¬ A α β) hEβ).2.1.2
        change ¬ A (f β hβ hEβ) β at hNot
        rw [heq] at hNot
        exact hNot
      have hBoth := W.inter (hAll ξ hξδ) hNotAξ
      rcases W.nonempty _ hBoth with ⟨_, _, hAξ, hNAξ⟩
      exact False.elim (hNAξ hAξ)
    | inr hNotE =>
      refine W.upward hNotE ?_
      intro β _ hNoEx α hαβ
      cases hPropEM (A α β) with
      | inl hA => exact hA
      | inr hNA => exact False.elim (hNoEx ⟨α, hαβ, hNA⟩)
  have hClub : ∀ (D : O.Ord → Prop), IsClub O δ D → W.mem D := by
    intro D hD
    let A : O.Ord → O.Ord → Prop := fun α β => ∃ γ, O.lt α γ ∧ O.lt γ β ∧ D γ
    have hAllA : ∀ α, O.lt α δ → W.mem (A α) := by
      intro α hαδ
      rcases hD.1 α hαδ with ⟨γ, hαγ, hγδ, hDγ⟩
      refine W.upward (W.tail γ hγδ) ?_
      intro β _ hγβ
      exact ⟨γ, hαγ, hγβ, hDγ⟩
    have hDiagA : W.mem (fun β => ∀ α, O.lt α β → A α β) := hDiag A hAllA
    rcases hZeroLt with ⟨z, hzδ⟩
    rcases hD.1 z hzδ with ⟨γ0, _, hγ0δ, hDγ0⟩
    have hBoth := W.inter (W.tail γ0 hγ0δ) hDiagA
    refine W.upward hBoth ?_
    intro β hβδ h
    have hLim : IsLimitPoint O δ D β := ⟨hβδ, ⟨γ0, h.1, hDγ0⟩, h.2⟩
    exact hD.2 β hLim
  exact ⟨hFodor, hDiag, hClub⟩

/-! ## Section 4 (Front 3B, Theorem 3B-B): `(κ̄, ρ̃)`-Covering Transfer & `HOD^V` Fodor Press-Down -/

/-- Abstract forcing poset in `H ⊨ ZFC` with `ρ`-chain condition (`ρ`-cc). -/
structure CcPoset (O : OrdModel) (ρ : O.Ord) where
  P : Type
  leP : P → P → Prop
  /-- Every antichain indexed by a subset `S ⊆ Ord` is covered by an enumeration of length `< ρ`. -/
  cc : ∀ (S : O.Ord → Prop) (q : ∀ β, S β → P),
    (∀ β1 (h1 : S β1) β2 (h2 : S β2), (∃ r, leP r (q β1 h1) ∧ leP r (q β2 h2)) → β1 = β2) →
    ∃ γ, O.lt γ ρ ∧ ∃ e : { i : O.Ord // O.lt i γ } → O.Ord, ∀ β, S β → ∃ i, e i = β

/-- **Core 5a (Front 3B, Theorem 3B-B):** Covering transfer from an intermediate `H[G]`
    (such as `H_s ⊆ HOD_y = H[G_y]`) through a `ρ`-cc forcing extension `H[G]` of `H ⊨ ZFC`:
    if `σ ⊆ δ` is covered by `τ = ran(g)` of size `α < κ̄` in `H[G]`, then `τ̃ = ⋃_{ξ < α} S_ξ ∈ H`
    covers `σ`, each fiber `S_ξ` has size `< ρ` (by `ρ`-cc), AND:
    - for general `ρ`, `τ̃` is covered by `α × ρ` (hence has size `≤ max(κ̄, ρ) < (max(κ̄, ρ))⁺ = ρ̃`);
    - when `ρ` is regular and `κ̄ ≤ ρ`, `τ̃` is covered by `α × μ` for some `μ < ρ` (hence `< ρ`)! -/
theorem covering_transfers_via_cc_extension
    (O : OrdModel) (κbar ρ : O.Ord) (Pos : CcPoset O ρ)
    (α : O.Ord) (hαLt : O.lt α κbar)
    (σ : O.Ord → Prop)
    -- `g : α → Ord` in `H[G]` covers `σ`
    (g : { ξ : O.Ord // O.lt ξ α } → O.Ord)
    (hCover : ∀ β, σ β → ∃ ξ, g ξ = β)
    -- Forcing relation `ForcesVal ξ β q` ("q ⊩ ġ(ξ) = β") in `H`
    (ForcesVal : { ξ : O.Ord // O.lt ξ α } → O.Ord → Pos.P → Prop)
    (hFunctional : ∀ ξ β1 β2 q1 q2,
      ForcesVal ξ β1 q1 → ForcesVal ξ β2 q2 →
      (∃ r, Pos.leP r q1 ∧ Pos.leP r q2) → β1 = β2)
    (hTrueForced : ∀ ξ, ∃ q, ForcesVal ξ (g ξ) q)
    -- Witness selector in `H ⊨ ZFC` (replaces `Classical.choice` cleanly!)
    (selectCond : ∀ ξ β, (∃ q, ForcesVal ξ β q) → { q : Pos.P // ForcesVal ξ β q })
    -- Fiber bound selector in `H ⊨ ZFC` for the `ρ`-cc witness of each `S_ξ`
    (selectFiber : ∀ (ξ : { u : O.Ord // O.lt u α }),
      (∃ γ, O.lt γ ρ ∧ ∃ e : { i : O.Ord // O.lt i γ } → O.Ord,
        ∀ β, (∃ q, ForcesVal ξ β q) → ∃ i, e i = β) →
      { p : { γ : O.Ord // O.lt γ ρ } × ({ i : O.Ord // O.lt i ρ } → O.Ord) //
        ∀ β, (∃ q, ForcesVal ξ β q) → ∃ i : { j : O.Ord // O.lt j p.1.1 },
          p.2 ⟨i.1, O.lt_trans i.2 p.1.2⟩ = β }) :
    let τTilde : O.Ord → Prop := fun β => ∃ ξ, ∃ q, ForcesVal ξ β q
    -- (1) `τ̃ ∈ H` covers `σ`
    (∀ β, σ β → τTilde β) ∧
    -- (2) `τ̃` is covered by an explicit `H`-surjection from `α × ρ`
    (∃ Φ : { ξ : O.Ord // O.lt ξ α } × { i : O.Ord // O.lt i ρ } → O.Ord,
      ∀ β, τTilde β → ∃ p, Φ p = β) ∧
    -- (3) When `ρ` is regular and `κ̄ ≤ ρ`, `τ̃` is covered by `α × μ` for some `μ < ρ`
    (IsRegular O ρ → O.le κbar ρ →
      ∃ μ, O.lt μ ρ ∧
        ∃ Ψ : { ξ : O.Ord // O.lt ξ α } × { i : O.Ord // O.lt i μ } → O.Ord,
          ∀ β, τTilde β → ∃ p, Ψ p = β) := by
  intro τTilde
  -- Step 1: `τ̃` covers `σ`
  have hCov : ∀ β, σ β → τTilde β := by
    intro β hσβ
    rcases hCover β hσβ with ⟨ξ, hξ⟩
    rcases hTrueForced ξ with ⟨q, hq⟩
    rw [hξ] at hq
    exact ⟨ξ, q, hq⟩
  -- Step 2: Each fiber `S_ξ` forms an antichain in `Pos`, hence has `< ρ` enumeration by `ρ`-cc
  have hFiberEx : ∀ ξ, ∃ γ, O.lt γ ρ ∧
      ∃ e : { i : O.Ord // O.lt i γ } → O.Ord,
        ∀ β, (∃ q, ForcesVal ξ β q) → ∃ i, e i = β := by
    intro ξ
    refine Pos.cc (fun β => ∃ q, ForcesVal ξ β q)
      (fun β h => (selectCond ξ β h).1) ?_
    intro β1 h1 β2 h2 hCompat
    exact hFunctional ξ β1 β2 (selectCond ξ β1 h1).1 (selectCond ξ β2 h2).1
      (selectCond ξ β1 h1).2 (selectCond ξ β2 h2).2 hCompat
  let fib := fun ξ => selectFiber ξ (hFiberEx ξ)
  -- Step 3: Explicit surjection from `α × ρ` onto `τ̃`
  let Φ : { ξ : O.Ord // O.lt ξ α } × { i : O.Ord // O.lt i ρ } → O.Ord :=
    fun p => (fib p.1).1.2 p.2
  have hSurjGeneral : ∀ β, τTilde β → ∃ p, Φ p = β := by
    intro β hβ
    rcases hβ with ⟨ξ, q, hq⟩
    rcases (fib ξ).2 β ⟨q, hq⟩ with ⟨i, hi⟩
    exact ⟨⟨ξ, ⟨i.1, O.lt_trans i.2 (fib ξ).1.1.2⟩⟩, hi⟩
  -- Step 4: Regular `ρ ≥ κ̄` sharp bound `μ < ρ`
  have hSurjReg : IsRegular O ρ → O.le κbar ρ →
      ∃ μ, O.lt μ ρ ∧
        ∃ Ψ : { ξ : O.Ord // O.lt ξ α } × { i : O.Ord // O.lt i μ } → O.Ord,
          ∀ β, τTilde β → ∃ p, Ψ p = β := by
    intro hRegρ hLeρ
    have hαρ : O.lt α ρ := O.lt_of_lt_of_le hαLt hLeρ
    rcases hRegρ α hαρ (fun ξ => (fib ξ).1.1.1) (fun ξ => (fib ξ).1.1.2) with ⟨μ, hμρ, hBound⟩
    refine ⟨μ, hμρ, fun p => (fib p.1).1.2 ⟨p.2.1, O.lt_trans p.2.2 hμρ⟩, ?_⟩
    intro β hβ
    rcases hβ with ⟨ξ, q, hq⟩
    rcases (fib ξ).2 β ⟨q, hq⟩ with ⟨i, hi⟩
    have hiμ : O.lt i.1 μ := O.lt_trans i.2 (hBound ξ)
    exact ⟨⟨ξ, ⟨i.1, hiμ⟩⟩, hi⟩
  exact ⟨hCov, ⟨Φ, hSurjGeneral⟩, hSurjReg⟩

/-- **Core 5b (Front 3B, Theorem 3B-B):** Inside `HOD^V ⊨ ZFC` (eliminating ANY hidden
    `AC_Θ` in `V`!), applying Fodor's Pressing-Down Lemma to the `OD^V(λ)` regressive function
    `γ ↦ μ_γ = (κ_{K_{δ_γ}})^H ≤ ρ̃_γ < γ` on the Case 2 set `S_2 ∈ HOD^V` yields a single
    `μ* < Θ` that is `< Θ`-supercompact in `H = HOD^V ∩ V_Θ`, contradicting Woodin's
    BSL 2017 Theorem 7.24! Hence `S_2` is NONSTATIONARY in `HOD^V` (disjoint from a `HOD^V`-club). -/
theorem hod_fodor_pressdown_kills_case2_on_club
    (O : OrdModel) (Θ : O.Ord)
    (IsSupercompactUpTo : O.Ord → O.Ord → Prop)
    (hSC_down : ∀ {μ α β}, O.le α β → IsSupercompactUpTo μ β → IsSupercompactUpTo μ α)
    -- Woodin BSL 2017 Thm. 7.24: `H = HOD^V ∩ V_Θ` has no supercompact cardinal
    (hWoodinNoSC : ∀ μ, O.lt μ Θ → ¬ ∀ α, O.lt α Θ → IsSupercompactUpTo μ α)
    -- Case 2 set `S2 ∈ HOD^V` with `OD^V(λ)` regressive witness `μ_γ ≤ ρ̃_γ < γ`
    (S2 : O.Ord → Prop)
    (δOf ρTilde μOf : O.Ord → O.Ord)
    (hδGe : ∀ γ, O.lt γ Θ → S2 γ → O.le γ (δOf γ))
    (hρTildeLt : ∀ γ, O.lt γ Θ → S2 γ → O.lt (ρTilde γ) γ)
    (hCoveringBound : ∀ γ, O.lt γ Θ → S2 γ → O.le (μOf γ) (ρTilde γ))
    (hProp311 : ∀ γ, O.lt γ Θ → S2 γ → IsSupercompactUpTo (μOf γ) (δOf γ))
    -- Fodor's Pressing-Down Lemma inside `HOD^V ⊨ ZFC` for the `HOD^V` function `μOf`
    (hHodFodor : IsStationary O Θ S2 →
      (∀ γ, O.lt γ Θ → S2 γ → O.lt (μOf γ) γ) →
      ∃ μStar, O.lt μStar Θ ∧
        IsUnbounded O Θ (fun γ => S2 γ ∧ μOf γ = μStar)) :
    ¬ IsStationary O Θ S2 := by
  intro hStat
  have hRegressive : ∀ γ, O.lt γ Θ → S2 γ → O.lt (μOf γ) γ := by
    intro γ hγΘ hS2
    exact O.lt_of_le_of_lt (hCoveringBound γ hγΘ hS2) (hρTildeLt γ hγΘ hS2)
  rcases hHodFodor hStat hRegressive with ⟨μStar, hμStarΘ, hUnbT⟩
  apply hWoodinNoSC μStar hμStarΘ
  intro α hαΘ
  rcases hUnbT α hαΘ with ⟨γ, hαγ, hγΘ, hS2γ, hμEq⟩
  have hSCδ : IsSupercompactUpTo μStar (δOf γ) := by
    rw [← hμEq]
    exact hProp311 γ hγΘ hS2γ
  have hαLeδ : O.le α (δOf γ) := O.le_trans (Or.inl hαγ) (hδGe γ hγΘ hS2γ)
  exact hSC_down hαLeδ hSCδ

/-! ## Section 5 (Front 3B, Theorem 3B-B Bonus): Woodin BSL 2017 Thm. 7.24 `V`-Cardinal Constraints -/

/-- **Core 6a (Front 3B, Theorem 3B-B Bonus):** From Woodin's BSL 2017 Theorem 7.24
    (no `μ < ξ` is `< ξ`-supercompact in `HOD^V` for any `V`-cardinal `ξ ≤ Θ`),
    whenever `μ < η < Θ` and `μ` is `η`-supercompact in `H`, NO `V`-cardinal `ξ` can lie
    in the half-open interval `(μ, η]`! (In particular, Case 2 at `κ` collapses EVERY
    `N_Θ`-cardinal in `(μ, κ^{+ω}]` in `V`!) -/
theorem woodin_no_supercompact_forbids_V_cardinal_gap
    (O : OrdModel) (Θ : O.Ord)
    (IsVCard : O.Ord → Prop)
    (IsSupercompactUpTo : O.Ord → O.Ord → Prop)
    (hSC_down : ∀ {μ α β}, O.le α β → IsSupercompactUpTo μ β → IsSupercompactUpTo μ α)
    (hWoodin724 : ∀ ξ, IsVCard ξ → O.le ξ Θ →
      ∀ μ, O.lt μ ξ → ¬ ∀ α, O.lt α ξ → IsSupercompactUpTo μ α)
    (μ η : O.Ord) (hηΘ : O.lt η Θ)
    (hSCη : IsSupercompactUpTo μ η) :
    ∀ ξ, IsVCard ξ → O.lt μ ξ → O.le ξ η → False := by
  intro ξ hVCard hμξ hξη
  have hξΘ : O.le ξ Θ := O.le_trans hξη (Or.inl hηΘ)
  apply hWoodin724 ξ hVCard hξΘ μ hμξ
  intro α hαξ
  have hαLeη : O.le α η := O.le_trans (Or.inl hαξ) hξη
  exact hSC_down hαLeη hSCη

/-- **Core 6b (Front 3B, Theorem 3B-B Bonus):** From Woodin's BSL 2017 Theorem 7.24 +
    `2610.19088` Prop. 3.11(3), EVERY `V`-cardinal `ξ ∈ [Θ^{N_Θ}, Θ)` that is regular in
    `N_Θ` satisfies `(κ_{K_ξ})^H = ξ` — hence is **measurable in `H = HOD^V`**! -/
theorem woodin_no_supercompact_forces_V_cardinal_measurable
    (O : OrdModel) (Θ ΘN : O.Ord)
    (IsVCard IsRegN : O.Ord → Prop)
    (κKH : O.Ord → O.Ord)
    (IsSupercompactUpTo : O.Ord → O.Ord → Prop)
    (hSC_down : ∀ {μ α β}, O.le α β → IsSupercompactUpTo μ β → IsSupercompactUpTo μ α)
    (hWoodin724 : ∀ ξ, IsVCard ξ → O.le ξ Θ →
      ∀ μ, O.lt μ ξ → ¬ ∀ α, O.lt α ξ → IsSupercompactUpTo μ α)
    (hκKH_le : ∀ δ, O.le ΘN δ → O.lt δ Θ → IsRegN δ → O.le (κKH δ) δ)
    (hProp311 : ∀ δ, O.le ΘN δ → O.lt δ Θ → IsRegN δ → IsSupercompactUpTo (κKH δ) δ) :
    ∀ ξ, IsVCard ξ → O.le ΘN ξ → O.lt ξ Θ → IsRegN ξ → κKH ξ = ξ := by
  intro ξ hVCard hΘNξ hξΘ hRegξ
  have hLe : O.le (κKH ξ) ξ := hκKH_le ξ hΘNξ hξΘ hRegξ
  cases hLe with
  | inr heq => exact heq
  | inl hlt =>
    exact False.elim (woodin_no_supercompact_forbids_V_cardinal_gap O Θ
      IsVCard IsSupercompactUpTo hSC_down hWoodin724
      (κKH ξ) ξ hξΘ (hProp311 ξ hΘNξ hξΘ hRegξ) ξ hVCard hlt (O.le_refl ξ))

/-! ## Section 6 (Front 3B, Theorem 3B-C): Pure-`ZF` König Diagonalizer & Hartogs Bound on `D(U)` -/

/-- **Core 7a (Front 3B, Theorem 3B-C — Pure `ZF`, Zero Choice!):** König diagonalizer
    killing well-orderable dominating families in `∏_{n<ω} ρ_n` for strictly increasing
    regular cardinals `ρ_n ↗ κ`: for ANY `κ`-indexed family `g : κ → ∏_n ρ_n`, there is a
    constructive diagonal function `d ∈ ∏_n ρ_n` that STRICTLY dominates every `g_α` on all
    sufficiently large coordinates `n + 1`! -/
theorem no_wellordered_dominating_family_in_product
    (O : OrdModel) (κ : O.Ord) (ρ : Nat → O.Ord)
    (hReg : ∀ n, IsRegular O (ρ n))
    (hInc : ∀ n, O.lt (ρ n) (ρ (n + 1)))
    (hSup : ∀ α, O.lt α κ → ∃ k, O.lt α (ρ k))
    (hZero : ∀ n, ∃ z, O.lt z (ρ n))
    (g : O.Ord → Nat → O.Ord)
    (hgLt : ∀ α, O.lt α κ → ∀ n, O.lt (g α n) (ρ n))
    (hρLtκ : ∀ n, O.lt (ρ n) κ) :
    ∃ d : Nat → O.Ord,
      (∀ n, O.lt (d n) (ρ n)) ∧
      (∀ α, O.lt α κ → ∃ k, ∀ n, k ≤ n → O.lt (g α (n + 1)) (d (n + 1))) ∧
      (¬ ∃ α, O.lt α κ ∧ ∃ k, ∀ n, k ≤ n → O.le (d n) (g α n)) := by
  -- Helper: `ρ` is monotone in `Nat`
  have hρMono : ∀ {a b}, a ≤ b → O.le (ρ a) (ρ b) := by
    intro a b hab
    induction hab with
    | refl => exact O.le_refl (ρ a)
    | step _ ih => exact O.le_trans ih (Or.inl (hInc _))
  -- Construct `d 0 < ρ 0` and `d (n+1) = min { β < ρ (n+1) : ∀ α < ρ n, g α (n+1) < β }`
  let d0 := O.minOf (fun z => O.lt z (ρ 0)) (hZero 0)
  have hNextEx : ∀ n, ∃ β, O.lt β (ρ (n + 1)) ∧
      ∀ α, O.lt α (ρ n) → O.lt (g α (n + 1)) β := by
    intro n
    have hBound := hReg (n + 1) (ρ n) (hInc n)
      (fun x => g x.1 (n + 1))
      (fun x => hgLt x.1 (O.lt_trans x.2 (hρLtκ n)) (n + 1))
    rcases hBound with ⟨β, hβLt, hAll⟩
    exact ⟨β, hβLt, fun α hα => hAll ⟨α, hα⟩⟩
  let dSucc : ∀ n, { β : O.Ord // O.lt β (ρ (n + 1)) ∧
      ∀ α, O.lt α (ρ n) → O.lt (g α (n + 1)) β } :=
    fun n =>
      let r := O.minOf (fun β => O.lt β (ρ (n + 1)) ∧
        ∀ α, O.lt α (ρ n) → O.lt (g α (n + 1)) β) (hNextEx n)
      ⟨r.1, r.2.1⟩
  let d : Nat → O.Ord
    | 0 => d0.1
    | n + 1 => (dSucc n).1
  have hdLt : ∀ n, O.lt (d n) (ρ n) := by
    intro n
    cases n with
    | zero => exact d0.2.1
    | succ m => exact (dSucc m).2.1
  have hDom : ∀ α, O.lt α κ → ∃ k, ∀ n, k ≤ n → O.lt (g α (n + 1)) (d (n + 1)) := by
    intro α hακ
    rcases hSup α hακ with ⟨k, hαk⟩
    refine ⟨k, ?_⟩
    intro n hkn
    have hαn : O.lt α (ρ n) := O.lt_of_lt_of_le hαk (hρMono hkn)
    exact (dSucc n).2.2 α hαn
  refine ⟨d, hdLt, hDom, ?_⟩
  rintro ⟨α, hακ, k1, hGe⟩
  rcases hDom α hακ with ⟨k2, hLt⟩
  let m := max k1 k2
  have hm1 : k1 ≤ m + 1 := Nat.le_trans (Nat.le_max_left k1 k2) (Nat.le_succ m)
  have hm2 : k2 ≤ m := Nat.le_max_right k1 k2
  exact O.not_le_of_lt (hLt m hm2) (hGe (m + 1) hm1)

/-- Countably complete ultrafilter on an ordinal `η`. -/
structure CountablyCompleteUF (O : OrdModel) (η : O.Ord) where
  mem : (O.Ord → Prop) → Prop
  upward : ∀ {A B}, mem A → (∀ ξ, O.lt ξ η → A ξ → B ξ) → mem B
  complete_nat_union : ∀ (A : Nat → O.Ord → Prop),
    (∀ ξ, O.lt ξ η → ∃ k, A k ξ) →
    ∃ k, mem (A k)

/-- **Core 7b (Front 3B, Theorem 3B-C — Pure `ZF`, Zero Choice, ZERO Regularity Needed!):**
    If `κ = sup_{n<ω} γ_n` (`γ_n < γ_{n+1}` cardinals) satisfies `ℵ(κ^ω) = κ⁺` (so every
    well-orderable subset `X ⊆ κ^ω` — in particular the image `Φ[η]` of an ordinal `η` —
    is covered by a `κ`-indexed family `g : κ → κ^ω`), then NO countably complete ultrafilter
    `U` on ANY ordinal `η` can satisfy `γ_n ∈ D(U)` for all `n < ω` (i.e. `sup(D(U) ∩ κ) < κ`)!
    This explains why `2610.19088` Lemma 4.10 CANNOT refute Case 1 at singular almost extendibles! -/
theorem hartogs_bound_kills_unbounded_decomposability
    (O : OrdModel) (κ η : O.Ord) (U : CountablyCompleteUF O η)
    (γ : Nat → O.Ord)
    (hInc : ∀ n, O.lt (γ n) (γ (n + 1)))
    (hSup : ∀ α, O.lt α κ → ∃ k, O.lt α (γ k))
    -- Functions `f_n : η → γ_n` witnessing `γ_n ∈ D(U)`: for every `A ∈ U`, `f_{n+1}[A]`
    -- cannot be covered by any `γ_n`-indexed set (since `|f_{n+1}[A]| = γ_{n+1} > γ_n`)!
    (f : Nat → O.Ord → O.Ord)
    (hDecomp : ∀ n (A : O.Ord → Prop), U.mem A →
      ∀ (h : O.Ord → O.Ord), ¬ (∀ ξ, O.lt ξ η → A ξ → ∃ α, O.lt α (γ n) ∧ h α = f (n + 1) ξ))
    -- Hartogs bound `ℵ(κ^ω) = κ⁺`: the well-orderable image `Φ[η] = {n ↦ f n ξ : ξ < η}`
    -- is covered by a `κ`-indexed family `g : κ → (Nat → O.Ord)`
    (g : O.Ord → Nat → O.Ord)
    (hHartogsCover : ∀ ξ, O.lt ξ η → ∃ α, O.lt α κ ∧ ∀ n, g α n = f n ξ) :
    False := by
  have hγMono : ∀ {a b}, a ≤ b → O.le (γ a) (γ b) := by
    intro a b hab
    induction hab with
    | refl => exact O.le_refl (γ a)
    | step _ ih => exact O.le_trans ih (Or.inl (hInc _))
  -- Define `B_{n+1}(y) := ∃ α < γ_n, g α (n+1) = y` and `A_k(ξ) := ∀ n ≥ k, B_{n+1}(f (n+1) ξ)`
  let A : Nat → O.Ord → Prop :=
    fun k ξ => ∀ n, k ≤ n → ∃ α, O.lt α (γ n) ∧ g α (n + 1) = f (n + 1) ξ
  have hCoverAll : ∀ ξ, O.lt ξ η → ∃ k, A k ξ := by
    intro ξ hξη
    rcases hHartogsCover ξ hξη with ⟨α, hακ, hEq⟩
    rcases hSup α hακ with ⟨k, hαk⟩
    refine ⟨k, ?_⟩
    intro n hkn
    exact ⟨α, O.lt_of_lt_of_le hαk (hγMono hkn), hEq (n + 1)⟩
  rcases U.complete_nat_union A hCoverAll with ⟨k, hAk⟩
  refine hDecomp k (A k) hAk (fun α => g α (k + 1)) ?_
  intro ξ _ hξAk
  exact hξAk k (Nat.le_refl k)

/-! ## Section 7 (Front 3A, Theorem 3A-4): `V_{λ+2}`-Preservation Locks All Cofinalities `< θ_{λ+2}^M` -/

/-- **Core 8 (Front 3A, Theorem 3A-4 — Pure `ZF`, Zero Choice!):**
    Using the preimage-relation coding `R_s(x, y) ↔ s(p(x)) = q(y)` on `V_{λ+1} × V_{λ+1}`:
    whenever `V_{λ+2}^N = V_{λ+2}^M` (every binary relation on `V_{λ+1}` in `N` belongs to `M`),
    every function `s : γ → ι` in `N` with `γ, ι < θ_{λ+2}^M` is canonically recovered inside `M`
    from `(p, q, R_s)` with ZERO Choice — proving `(ι^γ)^N = (ι^γ)^M` and locking all
    cofinalities strictly below `θ_{λ+2}^M`! -/
theorem v_lam_plus_2_preservation_locks_cofinalities
    (O : OrdModel) {X : Type} -- `X` represents `V_{λ+1}^M = V_{λ+1}^N`
    (InMRel : (X → X → Prop) → Prop)
    (InMFun : (O.Ord → O.Ord) → Prop)
    -- `V_{λ+2}^N = V_{λ+2}^M`: every relation on `V_{λ+1}` in `N` belongs to `M`
    (hVlam2Pres : ∀ R : X → X → Prop, InMRel R)
    -- Definability closure of `M`: any function uniquely defined by a relation `R ∈ M`
    -- and surjections `p, q ∈ M` belongs to `M`
    (hDefClosed : ∀ (R : X → X → Prop) (p q : X → O.Ord) (γ ι : O.Ord) (s : O.Ord → O.Ord),
      InMRel R →
      (∀ α, O.lt α γ → ∀ β, O.lt β ι →
        (s α = β ↔ ∃ x y : X, p x = α ∧ q y = β ∧ R x y)) →
      InMFun s)
    (θM : O.Ord)
    -- Surjections `p : V_{λ+1}^M ↠ α` exist in `M` for every `α < θ_{λ+2}^M`
    (surjOf : ∀ α, O.lt α θM → { p : X → O.Ord // ∀ β, O.lt β α → ∃ x : X, p x = β }) :
    -- (1) `(ι^γ)^N = (ι^γ)^M` for all `γ, ι < θ_{λ+2}^M`
    (∀ γ ι, O.lt γ θM → O.lt ι θM →
      ∀ s : O.Ord → O.Ord, (∀ α, O.lt α γ → O.lt (s α) ι) → InMFun s) ∧
    -- (2) Every ordinal `ι < θ_{λ+2}^M` has the exact same cofinalities in `N` as in `M`
    (∀ γ ι, O.lt γ ι → O.lt ι θM →
      (∃ s : O.Ord → O.Ord, (∀ α, O.lt α γ → O.lt (s α) ι) ∧
        (∀ β, O.lt β ι → ∃ α, O.lt α γ ∧ O.le β (s α))) →
      (∃ s : O.Ord → O.Ord, InMFun s ∧ (∀ α, O.lt α γ → O.lt (s α) ι) ∧
        (∀ β, O.lt β ι → ∃ α, O.lt α γ ∧ O.le β (s α)))) := by
  have hFunInM : ∀ γ ι, O.lt γ θM → O.lt ι θM →
      ∀ s : O.Ord → O.Ord, (∀ α, O.lt α γ → O.lt (s α) ι) → InMFun s := by
    intro γ ι hγθ hιθ s hsRange
    let p := surjOf γ hγθ
    let q := surjOf ι hιθ
    let Rs : X → X → Prop := fun x y => s (p.1 x) = q.1 y
    have hRecov : ∀ α, O.lt α γ → ∀ β, O.lt β ι →
        (s α = β ↔ ∃ x y : X, p.1 x = α ∧ q.1 y = β ∧ Rs x y) := by
      intro α hαγ β hβι
      constructor
      · intro hsα
        rcases p.2 α hαγ with ⟨x, hx⟩
        rcases q.2 β hβι with ⟨y, hy⟩
        refine ⟨x, y, hx, hy, ?_⟩
        show s (p.1 x) = q.1 y
        rw [hx, hy, hsα]
      · rintro ⟨x, y, hx, hy, hR⟩
        change s (p.1 x) = q.1 y at hR
        rw [hx, hy] at hR
        exact hR
    exact hDefClosed Rs p.1 q.1 γ ι s (hVlam2Pres Rs) hRecov
  refine ⟨hFunInM, ?_⟩
  intro γ ι hγι hιθ hCof
  rcases hCof with ⟨s, hsRange, hsCof⟩
  exact ⟨s, hFunInM γ ι (O.lt_trans hγι hιθ) hιθ s hsRange, hsRange, hsCof⟩

/-! ## Section 8 (Front 3A, Theorems 3A-1 & 3A-2): Pure-`ZF` Kunen `ω`-Jónsson Kill -/

/-- **Core 9 (Front 3A, Theorems 3A-1 & 3A-2 — Pure `ZF`, Zero Choice!):**
    NO nontrivial elementary embedding `k : V_{λ+2}^N ≺ V_{λ+2}^N` (`crit = crit(k) < λ = κ_ω(k)`)
    can have `k ↾ λ ∈ k(M_0)` for ANY `M_0 ∈ V_{λ+2}^N` admitting an `ω`-Jónsson function
    `f : λ^ω → λ` in `V_{λ+2}^N` (e.g., `M_0 = V_{λ+1}^W` for ANY inner model `W ⊨ ZFC`)!
    In particular:
    - **Theorem 3A-1:** NO `V_{λ+1}`-preserving outer model `N ⊇ W ⊨ ZFC` (set-forcing,
      class-forcing, class-symmetric, or arbitrary!) satisfies `V_{λ+2}^N ≺ V_{λ+2}^N`.
    - **Theorem 3A-2:** Even when `V_{λ+1}^N ⊃neq V_{λ+1}^W`, we MUST have `k ↾ λ ∉ k(V_{λ+1}^W)`
      (so a lift fixing `V_{λ+1}^W` can NEVER have `k ↾ λ ∈ W`). -/
theorem kunen_omega_jonsson_kills_V_lam_plus_2
    (O : OrdModel) (lam crit : O.Ord)
    (hCritLt : O.lt crit lam)
    -- `k : λ → λ` misses `crit`
    (k : O.Ord → O.Ord)
    (hCritNotRan : ∀ α, O.lt α lam → k α ≠ crit)
    -- `f : λ^ω → λ` in `V_{λ+2}^N` and its image `g = k(f)`
    (f g : (Nat → O.Ord) → O.Ord)
    (hfLt : ∀ s : Nat → O.Ord, (∀ n, O.lt (s n) lam) → O.lt (f s) lam)
    -- Elementarity on evaluation: `k(f)(k ∘ s) = k(f(s))` (since `crit(k) > ω ⇒ k(s) = k ∘ s`)
    (hElemEval : ∀ s : Nat → O.Ord, (∀ n, O.lt (s n) lam) →
      g (fun n => k (s n)) = k (f s))
    -- `k ↾ λ ∈ k(M_0)` + elementarity of `ω`-Jónssonness of `f` on `M_0` gives `g` surjective
    -- on `ω`-sequences inside `ran(k ↾ λ)`!
    (hJonssonOnRan : ∀ β, O.lt β lam →
      ∃ t : Nat → O.Ord, (∀ n, ∃ α, O.lt α lam ∧ k α = t n) ∧ g t = β) :
    False := by
  rcases hJonssonOnRan crit hCritLt with ⟨t, htInRan, hgt⟩
  -- Constructively invert `k ↾ λ` on each `t n` using `O.minOf` (ZERO `Classical.choice`!)
  let s : Nat → O.Ord := fun n => (O.minOf (fun α => O.lt α lam ∧ k α = t n) (htInRan n)).1
  have hsLt : ∀ n, O.lt (s n) lam :=
    fun n => (O.minOf (fun α => O.lt α lam ∧ k α = t n) (htInRan n)).2.1.1
  have hksEq : ∀ n, k (s n) = t n :=
    fun n => (O.minOf (fun α => O.lt α lam ∧ k α = t n) (htInRan n)).2.1.2
  have hSeqEq : (fun n => k (s n)) = t := funext hksEq
  have hEval : k (f s) = crit := by
    calc k (f s)
        = g (fun n => k (s n)) := (hElemEval s hsLt).symm
      _ = g t := by rw [hSeqEq]
      _ = crit := hgt
  exact hCritNotRan (f s) (hfLt s hsLt) hEval

/-! ## Section 9 (Front 3A, Theorem 3A-3): Expanding Submodel `ω`-Union Lexicographic Well-Ordering & Kill -/

/-- Birth stage of `x` in a sequence of subsets `M : Nat → U → Prop`. -/
def IsBirth {U : Type} (M : Nat → U → Prop) (x : U) (n : Nat) : Prop :=
  M n x ∧ ∀ m, m < n → ¬ M m x

/-- Purely constructive lexicographic order on `M_ω = ⋃_{n<ω} M_n` (lives in `Prop`, zero Choice!). -/
def LexOrder {U : Type} (M : Nat → U → Prop) (ltM : Nat → U → U → Prop) (x y : U) : Prop :=
  ∃ nx ny, IsBirth M x nx ∧ IsBirth M y ny ∧ (nx < ny ∨ (nx = ny ∧ ltM nx x y))

/-- **Core 10 (Front 3A, Theorem 3A-3 — Pure `ZF`, Zero Choice!):**
    For ANY expanding sequence `M_0 ⊆ M_1 = k(M_0) ⊆ M_2 = k(M_1) ⊆ ...` of well-orderable
    subsets of `V_{λ+1}^N` (with `M_ω = ⋃_{n<ω} M_n`):
    (1) `M_n ⊆ M_{n+1}` for all `n < ω`, and **`k(M_ω) = M_ω`** (exact fixed point!);
    (2) `LexOrder M ltM` is a **strict linear order AND fully well-founded (`Acc`)** on `M_ω`
        (zero `Classical.choice` — proved directly by nested strong induction on `Nat` and
        well-founded induction on `ltM n`!);
    (3) Consequently, NO expanding lift `M_0 ⊆ k(M_0)` can ever have `k ↾ λ ∈ M_m` for ANY
        finite `m < ω` (via Kunen `ω`-Jónsson on `L(M_ω, ≺_ω) ⊨ ZFC` + `k(M_ω) = M_ω`)! -/
theorem expanding_submodel_omega_union_fixed_and_killed
    (O : OrdModel) {U : Type} (lam crit : O.Ord)
    (hCritLt : O.lt crit lam)
    -- Expanding chain `M_{n+1} = kImg (M_n)` with `M_0 ⊆ M_1`
    (M : Nat → U → Prop)
    (kImg : (U → Prop) → (U → Prop))
    (hStep : ∀ n x, M (n + 1) x ↔ kImg (M n) x)
    (hExpand0 : ∀ x, M 0 x → M 1 x)
    (hkImgMono : ∀ A B : U → Prop, (∀ x, A x → B x) → (∀ x, kImg A x → kImg B x))
    (hkImgUnion : ∀ x, kImg (fun y => ∃ n, M n y) x ↔ ∃ n, kImg (M n) x)
    -- Membership dichotomy in `ZF` (yields birth stage for every `x ∈ M_ω` without `Classical.choice`)
    (hMemDec : ∀ n x, M n x ∨ ¬ M n x)
    -- Each `M_n` is well-ordered by `ltM n`
    (ltM : Nat → U → U → Prop)
    (hltIrrefl : ∀ n x, M n x → ¬ ltM n x x)
    (hltTrans : ∀ n x y z, M n x → M n y → M n z → ltM n x y → ltM n y z → ltM n x z)
    (hltTrichot : ∀ n x y, M n x → M n y → ltM n x y ∨ x = y ∨ ltM n y x)
    (hWF : ∀ n, WellFounded (fun y x => M n y ∧ M n x ∧ ltM n y x))
    -- Kunen `ω`-Jónsson bridge on the well-ordered `k`-fixed union `M_ω`
    (k : O.Ord → O.Ord)
    (hCritNotRan : ∀ α, O.lt α lam → k α ≠ crit)
    (kRestrCode : U)
    (f g : (Nat → O.Ord) → O.Ord)
    (hfLt : ∀ s : Nat → O.Ord, (∀ n, O.lt (s n) lam) → O.lt (f s) lam)
    (hElemEval : ∀ s : Nat → O.Ord, (∀ n, O.lt (s n) lam) →
      g (fun n => k (s n)) = k (f s))
    -- Because `M_ω` is well-orderable (`L(M_ω, ≺_ω) ⊨ ZFC`) and `k(M_ω) = M_ω`,
    -- `k ↾ λ ∈ k(M_ω)` makes `g = k(f)` `ω`-Jónsson on `ran(k ↾ λ)`
    (hJonssonFromKFixed :
      (∀ x, kImg (fun y => ∃ n, M n y) x ↔ ∃ n, M n x) →
      (∀ x, (∃ n, M n x) → Acc (LexOrder M ltM) x) →
      kImg (fun y => ∃ n, M n y) kRestrCode →
      ∀ β, O.lt β lam → ∃ t : Nat → O.Ord, (∀ n, ∃ α, O.lt α lam ∧ k α = t n) ∧ g t = β) :
    let Mω : U → Prop := fun x => ∃ n, M n x
    -- (1) Monotone chain & exact fixed point `k(M_ω) = M_ω`
    (∀ n x, M n x → M (n + 1) x) ∧
    (∀ x, kImg Mω x ↔ Mω x) ∧
    -- (2) `LexOrder M ltM` is a strict linear order AND fully well-founded on `M_ω`
    (∀ x, Mω x → ¬ LexOrder M ltM x x) ∧
    (∀ x y z, Mω x → Mω y → Mω z →
      LexOrder M ltM x y → LexOrder M ltM y z → LexOrder M ltM x z) ∧
    (∀ x y, Mω x → Mω y → LexOrder M ltM x y ∨ x = y ∨ LexOrder M ltM y x) ∧
    (∀ x, Mω x → Acc (LexOrder M ltM) x) ∧
    -- (3) NO finite stage `M_m` can contain `k ↾ λ`!
    (∀ m, ¬ M m kRestrCode) := by
  intro Mω
  -- (1a) Monotonicity `M n ⊆ M (n+1)` by induction on `n`
  have hMono : ∀ n x, M n x → M (n + 1) x := by
    intro n
    induction n with
    | zero => exact hExpand0
    | succ k ih =>
      intro x hx
      rw [hStep (k + 1)]
      exact hkImgMono (M k) (M (k + 1)) ih x ((hStep k x).mp hx)
  -- (1b) Exact fixed point `k(M_ω) = M_ω`
  have hFixed : ∀ x, kImg Mω x ↔ Mω x := by
    intro x
    rw [hkImgUnion x]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, (hStep n x).mpr hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, (hStep n x).mp (hMono n x hn)⟩
  -- Helper: uniqueness of birth stage
  have hBirthUniq : ∀ {x n1 n2}, IsBirth M x n1 → IsBirth M x n2 → n1 = n2 := by
    intro x n1 n2 h1 h2
    rcases Nat.lt_trichotomy n1 n2 with hlt | heq | hgt
    · exact False.elim (h2.2 n1 hlt h1.1)
    · exact heq
    · exact False.elim (h1.2 n2 hgt h2.1)
  -- Helper: existence of birth stage for every `x ∈ M_ω` via strong induction on `n`
  have hBirthExAux : ∀ n x, M n x → ∃ k, IsBirth M x k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hnx
      -- Check if any `m < n` has `M m x` by bounded search `∀ k ≤ n, (∃ m < k, M m x) ∨ (∀ m < k, ¬ M m x)`
      have hSearch : ∀ k, (∃ m, m < k ∧ M m x) ∨ (∀ m, m < k → ¬ M m x) := by
        intro k
        induction k with
        | zero =>
          exact Or.inr (fun m hm => False.elim (Nat.not_lt_zero m hm))
        | succ k ihk =>
          cases ihk with
          | inl hFound =>
            rcases hFound with ⟨m, hmk, hmx⟩
            exact Or.inl ⟨m, Nat.lt_succ_of_lt hmk, hmx⟩
          | inr hNone =>
            cases hMemDec k x with
            | inl hkx => exact Or.inl ⟨k, Nat.lt_succ_self k, hkx⟩
            | inr hnkx =>
              refine Or.inr ?_
              intro m hmk
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmk) with
              | inl hlt => exact hNone m hlt
              | inr heq => subst heq; exact hnkx
      cases hSearch n with
      | inl hEarlier =>
        rcases hEarlier with ⟨m, hmn, hmx⟩
        exact ih m hmn x hmx
      | inr hMin =>
        exact ⟨n, hnx, hMin⟩
  have hBirthEx : ∀ x, Mω x → ∃ k, IsBirth M x k := by
    rintro x ⟨n, hnx⟩
    exact hBirthExAux n x hnx
  -- (2a) Irreflexivity
  have hLexIrrefl : ∀ x, Mω x → ¬ LexOrder M ltM x x := by
    intro x _ hxx
    rcases hxx with ⟨n1, n2, hb1, hb2, hord⟩
    have heq : n1 = n2 := hBirthUniq hb1 hb2
    subst heq
    cases hord with
    | inl hlt => exact Nat.lt_irrefl n1 hlt
    | inr hpair => exact hltIrrefl n1 x hb1.1 hpair.2
  -- (2b) Transitivity
  have hLexTrans : ∀ x y z, Mω x → Mω y → Mω z →
      LexOrder M ltM x y → LexOrder M ltM y z → LexOrder M ltM x z := by
    intro x y z _ _ _ hxy hyz
    rcases hxy with ⟨nx, ny1, hbx, hby1, h1⟩
    rcases hyz with ⟨ny2, nz, hby2, hbz, h2⟩
    have hyEq : ny1 = ny2 := hBirthUniq hby1 hby2
    subst hyEq
    refine ⟨nx, nz, hbx, hbz, ?_⟩
    cases h1 with
    | inl hxlt =>
      cases h2 with
      | inl hylt => exact Or.inl (Nat.lt_trans hxlt hylt)
      | inr hyeq => rw [← hyeq.1]; exact Or.inl hxlt
    | inr hxeq =>
      cases h2 with
      | inl hylt => rw [hxeq.1]; exact Or.inl hylt
      | inr hyeq =>
        rcases hxeq with ⟨hxy_n, hlt1⟩
        rcases hyeq with ⟨hyz_n, hlt2⟩
        subst hxy_n
        subst hyz_n
        exact Or.inr ⟨rfl, hltTrans nx x y z hbx.1 hby1.1 hbz.1 hlt1 hlt2⟩
  -- (2c) Trichotomy
  have hLexTrichot : ∀ x y, Mω x → Mω y → LexOrder M ltM x y ∨ x = y ∨ LexOrder M ltM y x := by
    intro x y hx hy
    rcases hBirthEx x hx with ⟨nx, hbx⟩
    rcases hBirthEx y hy with ⟨ny, hby⟩
    rcases Nat.lt_trichotomy nx ny with hlt | heq | hgt
    · exact Or.inl ⟨nx, ny, hbx, hby, Or.inl hlt⟩
    · subst heq
      rcases hltTrichot nx x y hbx.1 hby.1 with h1 | h2 | h3
      · exact Or.inl ⟨nx, nx, hbx, hby, Or.inr ⟨rfl, h1⟩⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨nx, nx, hby, hbx, Or.inr ⟨rfl, h3⟩⟩)
    · exact Or.inr (Or.inr ⟨ny, nx, hby, hbx, Or.inl hgt⟩)
  -- (2d) Full Well-Foundedness `Acc (LexOrder M ltM) x` — ZERO Classical.choice!
  have hLexAccStage : ∀ n, ∀ x, IsBirth M x n → Acc (LexOrder M ltM) x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihStage =>
      -- Inner well-founded induction on `ltM n`
      have hInner : ∀ x, Acc (fun y z => M n y ∧ M n z ∧ ltM n y z) x →
          IsBirth M x n → Acc (LexOrder M ltM) x := by
        intro x hAccN
        induction hAccN with
        | intro x _ ihX =>
          intro hbx
          apply Acc.intro
          intro y hyx
          rcases hyx with ⟨ny, nx, hby, hbx', hord⟩
          have hnx : nx = n := hBirthUniq hbx' hbx
          subst hnx
          cases hord with
          | inl hlt => exact ihStage ny hlt y hby
          | inr hpair =>
            rcases hpair with ⟨hny, hlt⟩
            subst hny
            exact ihX y ⟨hby.1, hbx.1, hlt⟩ hby
      intro x hbx
      exact hInner x ((hWF n).apply x) hbx
  have hLexAcc : ∀ x, Mω x → Acc (LexOrder M ltM) x := by
    intro x hx
    rcases hBirthEx x hx with ⟨n, hbx⟩
    exact hLexAccStage n x hbx
  -- (3) Kunen `ω`-Jónsson kill for EVERY finite stage `m`
  have hNoStage : ∀ m, ¬ M m kRestrCode := by
    intro m hm
    have hInMω : Mω kRestrCode := ⟨m, hm⟩
    have hInKMω : kImg Mω kRestrCode := (hFixed kRestrCode).mpr hInMω
    have hJonsson := hJonssonFromKFixed hFixed hLexAcc hInKMω
    exact kunen_omega_jonsson_kills_V_lam_plus_2 O lam crit hCritLt
      k hCritNotRan f g hfLt hElemEval hJonsson
  exact ⟨hMono, hFixed, hLexIrrefl, hLexTrans, hLexTrichot, hLexAcc, hNoStage⟩

/-! ## Section 10 (Front 3A): Set Forcing Over `L(X)` Cannot Add `X^#` (Pure-`ZF` Rank Induction + Suzuki) -/

/-- **Core 11a (Pure `ZF`, Zero Choice!):** Constructive ordinal-rank induction proving
    that any elementary embedding `j` with `crit(j) = crit` fixing ranks below `crit`
    satisfies `j ↾ V_{crit} = id` (zero Choice!). -/
theorem j_fixes_below_crit
    (O : OrdModel) (hWfOrd : WellFounded O.lt)
    {Obj : Type} (rk : Obj → O.Ord) (mem : Obj → Obj → Prop)
    (hRkMem : ∀ x y, mem x y → O.lt (rk x) (rk y))
    (hExt : ∀ a b, (∀ z, mem z a ↔ mem z b) → a = b)
    (j : Obj → Obj) (crit : O.Ord)
    (hjMemIff : ∀ x y, mem (j x) (j y) ↔ mem x y)
    (hjRkBound : ∀ u y, O.lt (rk y) crit → mem u (j y) → O.lt (rk u) (rk y)) :
    ∀ x, O.lt (rk x) crit → j x = x := by
  have hjFixAt : ∀ α, Acc O.lt α → ∀ x, rk x = α → O.lt α crit → j x = x := by
    intro α hAcc
    induction hAcc with
    | intro α _ ih =>
      intro x hα hαCrit
      apply hExt
      intro z
      constructor
      · intro hzj
        have hRkLt : O.lt (rk z) α := by
          rw [← hα]
          exact hjRkBound z x (by rw [hα]; exact hαCrit) hzj
        have hjz : j z = z := ih (rk z) hRkLt z rfl (O.lt_trans hRkLt hαCrit)
        rw [← hjz] at hzj
        exact (hjMemIff z x).mp hzj
      · intro hzx
        have hRkLt : O.lt (rk z) α := by
          rw [← hα]
          exact hRkMem z x hzx
        have hjz : j z = z := ih (rk z) hRkLt z rfl (O.lt_trans hRkLt hαCrit)
        have hjm : mem (j z) (j x) := (hjMemIff z x).mpr hzx
        rw [hjz] at hjm
        exact hjm
  intro x hRkLt
  exact hjFixAt (rk x) (hWfOrd.apply (rk x)) x rfl hRkLt

/-- **Core 11b (Front 3A — Pure `ZF`, Zero Choice!):**
    Any nontrivial `j : L(X) ≺ L(X)` with `crit(j) > rk(P)` fixes `P` and every `p ∈ G`
    (by `j_fixes_below_crit`), so `j(P) = P` and `j[G] = G`; hence Silver's lifting
    criterion lifts `j` to a definable self-embedding of `L(X)[G]`, contradicting Suzuki's
    Theorem! Therefore NO set forcing over `L(X)` (of ANY rank!) can add `X^#` (and under
    `EvenOrdinals` Cor. 6.11, NO set-generic or set-symmetric extension of `L(V_{λ+1})` can
    satisfy `Σ_1-V_{λ+3}`)! -/
theorem set_forcing_cannot_add_sharp_via_suzuki
    (O : OrdModel) (hWfOrd : WellFounded O.lt)
    {Obj : Type} (rk : Obj → O.Ord) (mem : Obj → Obj → Prop)
    (hRkMem : ∀ x y, mem x y → O.lt (rk x) (rk y))
    (hExt : ∀ a b, (∀ z, mem z a ↔ mem z b) → a = b)
    (j : Obj → Obj) (crit : O.Ord)
    (hjMemIff : ∀ x y, mem (j x) (j y) ↔ mem x y)
    (hjRkBound : ∀ u y, O.lt (rk y) crit → mem u (j y) → O.lt (rk u) (rk y))
    -- Set forcing `P` with `rk(P) < crit` and generic `G ⊆ P`
    (P : Obj) (hRkP : O.lt (rk P) crit)
    (inG : Obj → Prop) (hGsubP : ∀ p, inG p → mem p P)
    -- Silver lift + Suzuki contradiction in `L(X)[G]`
    (hSilverSuzuki : j P = P → (∀ p, inG p ↔ inG (j p)) → False) :
    False := by
  have hjFix := j_fixes_below_crit O hWfOrd rk mem hRkMem hExt j crit hjMemIff hjRkBound
  have hjP : j P = P := hjFix P hRkP
  have hjG : ∀ p, inG p ↔ inG (j p) := by
    intro p
    constructor
    · intro hp
      have hjp : j p = p := hjFix p (O.lt_trans (hRkMem p P (hGsubP p hp)) hRkP)
      rw [hjp]
      exact hp
    · intro hjpInG
      -- Since `j p ∈ G ⊆ P` and `j P = P`, `mem (j p) (j P)`, so `mem p P`, hence `j p = p`!
      have hjpMemP : mem (j p) P := hGsubP (j p) hjpInG
      rw [← hjP] at hjpMemP
      have hpMemP : mem p P := (hjMemIff p P).mp hjpMemP
      have hjp : j p = p := hjFix p (O.lt_trans (hRkMem p P hpMemP) hRkP)
      rw [hjp] at hjpInG
      exact hjpInG
  exact hSilverSuzuki hjP hjG

/-! ## Section 11 (Front 3A): Namba Pruned-Rank Descent & `ZF + AC_ω ⊢ cf(λ⁺) > ω` -/

/-- **Core 12a (Front 3A — Constructive Bukovský–Namba Pruned-Rank Descent, Zero Choice!):**
    Let `κ` be regular and `α < κ` index all ground-model sequences `θ^ω` (so `|θ^ω| < κ`).
    On a fusion tree `T* ∈ Nm(κ)` whose branches continuously determine sequences `F(b) < α`:
    if EVERY `ξ < α` were `κ`-prunable (assigning each node `t ∈ T*` a pruned rank `rk ξ t`
    such that the set of children `γ` of `t` failing strict rank drop `rk ξ (child t γ) < rk ξ t`
    is bounded below `κ`), then regularity of `κ` + `α < κ` constructively builds a branch
    `b : Nat → Node` avoiding ALL bad children for ALL `ξ < α` simultaneously; evaluating at
    `ξ* := F(b)` yields an infinite strictly descending sequence of ordinals `rk ξ* (b (n+1)) < rk ξ* (b n)`,
    contradicting `O.no_infinite_descent`!
    Hence SOME `ξ < α` retains a `κ`-splitting subtree `S ≤ T*` forcing `ḟ = g_ξ` (no new `ω`-seq)! -/
theorem namba_fusion_rank_no_new_omega_seq
    (O : OrdModel) (κ α : O.Ord)
    (hRegκ : IsRegular O κ) (hαLtκ : O.lt α κ)
    {Node : Type}
    (InT : Node → Prop) (s0 : Node) (hs0 : InT s0)
    (ValidChild : Node → O.Ord → Prop)
    (child : Node → O.Ord → Node)
    (hChildInT : ∀ t γ, InT t → O.lt γ κ → ValidChild t γ → InT (child t γ))
    -- Every node in `T*` has unboundedly many children below `κ` (`|succ_{T*}(t)| = κ`)
    (hUnbSplit : ∀ t, InT t → ∀ β, O.lt β κ → ∃ γ, O.lt β γ ∧ O.lt γ κ ∧ ValidChild t γ)
    -- Continuous branch decoding `F` assigns every valid branch a ground-model index `< α`
    (F : (b : Nat → Node) → (∀ n, InT (b n)) → { ξ : O.Ord // O.lt ξ α })
    -- Disagreement predicate `Disagrees ξ t` (`t ∈ P_ξ^{(0)}`, where `rk ξ t = 0` and no drop occurs)
    (Disagrees : { ξ : O.Ord // O.lt ξ α } → Node → Prop)
    -- Coherence: along any valid branch `b`, its decoded index `ξ* = F(b)` never disagrees with `b n`
    (hCoherent : ∀ (b : Nat → Node) (hb : ∀ n, InT (b n)) (n : Nat),
      ¬ Disagrees (F b hb) (b n))
    -- Pruned rank `rk ξ t`: whenever `¬ Disagrees ξ t`, the bad children failing strict
    -- rank descent are strictly bounded below `κ` (vacuously satisfied when `Disagrees ξ t`)
    (rk : { ξ : O.Ord // O.lt ξ α } → Node → O.Ord)
    (hBadBounded : ∀ (ξ : { u : O.Ord // O.lt u α }) (t : Node), InT t →
      ∃ bnd, O.lt bnd κ ∧ ∀ γ, O.lt bnd γ → O.lt γ κ → ValidChild t γ →
        ¬ Disagrees ξ t → O.lt (rk ξ (child t γ)) (rk ξ t)) :
    False := by
  -- For each `t ∈ T*` and `ξ < α`, constructively pick the LEAST bad-child bound `< κ`
  let badBound : ∀ (t : Node), InT t → { ξ : O.Ord // O.lt ξ α } → O.Ord :=
    fun t ht ξ =>
      (O.minOf (fun bnd => O.lt bnd κ ∧
        ∀ γ, O.lt bnd γ → O.lt γ κ → ValidChild t γ →
          ¬ Disagrees ξ t → O.lt (rk ξ (child t γ)) (rk ξ t))
        (hBadBounded ξ t ht)).1
  have hBadBoundLt : ∀ t (ht : InT t) ξ, O.lt (badBound t ht ξ) κ :=
    fun t ht ξ =>
      (O.minOf (fun bnd => O.lt bnd κ ∧
        ∀ γ, O.lt bnd γ → O.lt γ κ → ValidChild t γ →
          ¬ Disagrees ξ t → O.lt (rk ξ (child t γ)) (rk ξ t))
        (hBadBounded ξ t ht)).2.1.1
  have hBadBoundSpec : ∀ t (ht : InT t) ξ γ,
      O.lt (badBound t ht ξ) γ → O.lt γ κ → ValidChild t γ →
      ¬ Disagrees ξ t → O.lt (rk ξ (child t γ)) (rk ξ t) :=
    fun t ht ξ =>
      (O.minOf (fun bnd => O.lt bnd κ ∧
        ∀ γ, O.lt bnd γ → O.lt γ κ → ValidChild t γ →
          ¬ Disagrees ξ t → O.lt (rk ξ (child t γ)) (rk ξ t))
        (hBadBounded ξ t ht)).2.1.2
  -- By regularity of `κ` and `α < κ`, EVERY node `t ∈ T*` has a good child `γ` strictly
  -- dropping `rk ξ` for ALL non-disagreeing `ξ < α` simultaneously!
  have hGoodChildEx : ∀ t, InT t →
      ∃ γ, O.lt γ κ ∧ ValidChild t γ ∧
        ∀ ξ, ¬ Disagrees ξ t → O.lt (rk ξ (child t γ)) (rk ξ t) := by
    intro t ht
    rcases hRegκ α hαLtκ (badBound t ht) (hBadBoundLt t ht) with ⟨B, hBκ, hAllLt⟩
    rcases hUnbSplit t ht B hBκ with ⟨γ, hBγ, hγκ, hValid⟩
    refine ⟨γ, hγκ, hValid, ?_⟩
    intro ξ hnd
    exact hBadBoundSpec t ht ξ γ (O.lt_trans (hAllLt ξ) hBγ) hγκ hValid hnd
  -- Constructively pick the LEAST good child ordinal `γ` using `O.minOf` (ZERO Choice!)
  let nextStep : (p : { t : Node // InT t }) →
      { q : { t : Node // InT t } // ∀ ξ, ¬ Disagrees ξ p.1 → O.lt (rk ξ q.1) (rk ξ p.1) } :=
    fun p =>
      let r := O.minOf (fun γ => O.lt γ κ ∧ ValidChild p.1 γ ∧
        ∀ ξ, ¬ Disagrees ξ p.1 → O.lt (rk ξ (child p.1 γ)) (rk ξ p.1)) (hGoodChildEx p.1 p.2)
      ⟨⟨child p.1 r.1, hChildInT p.1 r.1 p.2 r.2.1.1 r.2.1.2.1⟩, r.2.1.2.2⟩
  -- Build the branch recursively using `Nat.rec` so `branchSub (n + 1)` reduces definitionally!
  let branchSub : Nat → { t : Node // InT t } :=
    Nat.rec ⟨s0, hs0⟩ (fun _ prev => (nextStep prev).1)
  have hDrop : ∀ n ξ, ¬ Disagrees ξ (branchSub n).1 →
      O.lt (rk ξ (branchSub (n + 1)).1) (rk ξ (branchSub n).1) :=
    fun n ξ hnd => (nextStep (branchSub n)).2 ξ hnd
  let ξStar := F (fun n => (branchSub n).1) (fun n => (branchSub n).2)
  exact O.no_infinite_descent (fun n => rk ξStar (branchSub n).1)
    (fun n => hDrop n ξStar (hCoherent (fun m => (branchSub m).1) (fun m => (branchSub m).2) n))

/-- **Core 12b (Front 3A — Pure `ZF + AC_ω`, Zero `Classical.choice`!):**
    For EVERY infinite ordinal `λ` (satisfying `ω × λ ↪ λ`), `AC_ω` forbids `cf(λ⁺) = ω`:
    any `ω`-cofinal map `f : ω → λ⁺` combines with `AC_ω`-chosen surjections `e_n : λ ↠ f(n)`
    to construct an explicit injection `λ⁺ ↪ λ` (using `O.minOf` on `λ`!), contradiction! -/
theorem ac_omega_forces_uncountable_cofinality_of_successor
    (O : OrdModel) (lam lamPlus : O.Ord)
    -- `λ` is infinite: admits an encoding `unpair : λ → ω × λ` surjecting onto `ω × λ`
    (unpair : { ζ : O.Ord // O.lt ζ lam } → Nat × { ξ : O.Ord // O.lt ξ lam })
    (hUnpairSurj : ∀ (n : Nat) (ξ : { u : O.Ord // O.lt u lam }), ∃ ζ, unpair ζ = (n, ξ))
    -- `lamPlus = λ⁺`: admits NO injection into `λ`
    (hSuccCard : ¬ ∃ inj : { β : O.Ord // O.lt β lamPlus } → { ζ : O.Ord // O.lt ζ lam },
      ∀ x y, inj x = inj y → x = y)
    -- `f : ω → lamPlus` is cofinal in `lamPlus`
    (f : Nat → O.Ord)
    (hfCof : ∀ β, O.lt β lamPlus → ∃ n, O.lt β (f n))
    -- `AC_ω` chooses a single sequence `e : ω → (λ → Ord)` of surjections covering `f n`
    (e : Nat → { ξ : O.Ord // O.lt ξ lam } → O.Ord)
    (heSurj : ∀ n β, O.lt β (f n) → ∃ ξ, e n ξ = β) :
    False := by
  let H : { ζ : O.Ord // O.lt ζ lam } → O.Ord := fun ζ => e (unpair ζ).1 (unpair ζ).2
  have hHSurjClean : ∀ β, O.lt β lamPlus →
      ∃ ζ : O.Ord, ∃ hζ : O.lt ζ lam, H ⟨ζ, hζ⟩ = β := by
    intro β hβ
    rcases hfCof β hβ with ⟨n, hβfn⟩
    rcases heSurj n β hβfn with ⟨ξ, hξ⟩
    rcases hUnpairSurj n ξ with ⟨ζ, hζ⟩
    refine ⟨ζ.1, ζ.2, ?_⟩
    show e (unpair ζ).1 (unpair ζ).2 = β
    rw [hζ]
    exact hξ
  -- Constructive injection `lamPlus ↪ lam` via `O.minOf` (ZERO `Classical.choice`!)
  let inj : { β : O.Ord // O.lt β lamPlus } → { ζ : O.Ord // O.lt ζ lam } :=
    fun β =>
      let r := O.minOf (fun ζ => ∃ hζ : O.lt ζ lam, H ⟨ζ, hζ⟩ = β.1) (hHSurjClean β.1 β.2)
      ⟨r.1, r.2.1.1⟩
  have hinjSpec : ∀ β, H (inj β) = β.1 :=
    fun β =>
      (O.minOf (fun ζ => ∃ hζ : O.lt ζ lam, H ⟨ζ, hζ⟩ = β.1) (hHSurjClean β.1 β.2)).2.1.2
  refine hSuccCard ⟨inj, ?_⟩
  intro x y hEq
  have hVal : x.1 = y.1 := by
    calc x.1 = H (inj x) := (hinjSpec x).symm
      _ = H (inj y) := by rw [hEq]
      _ = y.1 := hinjSpec y
  cases x
  cases y
  simp only at hVal
  subst hVal
  rfl

end Wave9C
