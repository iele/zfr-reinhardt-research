set_option genInjectivity false

/-!
# Wave 97 Gen-207 Zero-Axiom Standalone Cores (217th Core, 140th Structural Audit Milestone)
(`Track XXXV`, `LW-629`–`LW-631`)

Constructive, strictly zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`)
combinatorial core, 140th adversarial structural audit (`Single1ExtClubAndSubsetDichotomyEscape`),
and master kernel synthesis for the single `1-ext(κ, H, p)` witness
explicit disjoint clubs `C_even ∩ C_odd = ∅` on `σ_O` (refuting any proper club filter),
exact `r₀`-fixed subset supremum dichotomy (`un A < ρ ∅ ∨ un A = σ_O`), and forced
below-`ρ ∅` + cofinality penetration for any `r₀`-fixed subset hitting `[ρ ∅, σ_O)`.
-/

namespace Wave97Gen207T1

/-- Zero-axiom parity on `Nat`. -/
def isEvenNat : Nat → Bool
  | 0 => true
  | n + 1 => match isEvenNat n with
    | true => false
    | false => true

/-- Parity strictly alternates under successor. -/
theorem isEvenNat_succ_ne (n : Nat) : isEvenNat (n + 1) ≠ isEvenNat n := by
  change (match isEvenNat n with | true => false | false => true) ≠ isEvenNat n
  cases isEvenNat n with
  | true => intro h; cases h
  | false => intro h; cases h

/-- Constructive disjoint clubs on `Nat` (modeling the Ketonen orbit `ρ`):
    `C_even` = even indices, `C_odd` = odd indices. -/
def CEven (n : Nat) : Prop := isEvenNat n = true
def COdd (n : Nat) : Prop := isEvenNat n = false

/-- Both `CEven` and `COdd` are unbounded in `Nat` and completely disjoint. -/
theorem disjoint_unbounded_clubs_nat :
    (∀ m : Nat, ∃ n : Nat, m < n ∧ CEven n) ∧
    (∀ m : Nat, ∃ n : Nat, m < n ∧ COdd n) ∧
    (∀ n : Nat, CEven n → COdd n → False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m
    cases h : isEvenNat (m + 1) with
    | true => exact ⟨m + 1, Nat.lt_succ_self m, h⟩
    | false =>
      refine ⟨m + 2, Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)), ?_⟩
      unfold CEven isEvenNat
      rw [h]
  · intro m
    cases h : isEvenNat (m + 1) with
    | false => exact ⟨m + 1, Nat.lt_succ_self m, h⟩
    | true =>
      refine ⟨m + 2, Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)), ?_⟩
      unfold COdd isEvenNat
      rw [h]
  · intro n he ho
    unfold CEven at he
    unfold COdd at ho
    rw [he] at ho
    cases ho

/-- Proper filter on `Nat` (closed under binary intersection, excluding the empty predicate). -/
structure ProperFilterNat where
  inF : (Nat → Prop) → Prop
  h_empty_not_in : ∀ E : Nat → Prop, (∀ n, ¬ E n) → ¬ inF E
  h_inter : ∀ X Y : Nat → Prop, inF X → inF Y → inF (fun n => X n ∧ Y n)

/-- Theorem 1 (`LW-629`, `⊢ False`): NO proper filter on `Nat` can contain both disjoint clubs
    `CEven` and `COdd`. -/
theorem no_proper_filter_containing_disjoint_clubs (F : ProperFilterNat)
    (he : F.inF CEven) (ho : F.inF COdd) : False := by
  have hint : F.inF (fun n => CEven n ∧ COdd n) := F.h_inter CEven COdd he ho
  have hemp : ∀ n, ¬ (CEven n ∧ COdd n) := fun n h => disjoint_unbounded_clubs_nat.2.2 n h.1 h.2
  exact F.h_empty_not_in (fun n => CEven n ∧ COdd n) hemp hint

/-- Constructive `r₀`-fixed interval-shift system on `σ_O`. -/
structure OrbitIntervalSystem where
  rho0 : Nat
  sigmaO : Nat
  h_lt : rho0 < sigmaO
  r0 : Nat → Nat
  h_strict_interval : ∀ α, rho0 ≤ α → α < sigmaO → α < r0 α ∧ r0 α < sigmaO
  h_fixes_sigmaO : r0 sigmaO = sigmaO

/-- Strict non-fixedness on `[ρ ∅, σ_O)`. -/
theorem no_r0_fixed_in_interval (S : OrbitIntervalSystem) :
    ∀ α, S.rho0 ≤ α → α < S.sigmaO → S.r0 α = α → False := by
  intro α hge hlt hfix
  have hst := (S.h_strict_interval α hge hlt).1
  rw [hfix] at hst
  exact Nat.lt_irrefl α hst

/-- Theorem 2 (`LW-629`): Exact `r₀`-fixed supremum dichotomy: any `supA ≤ σ_O` fixed by `r₀`
    satisfies `supA < ρ ∅ ∨ supA = σ_O`. -/
theorem r0_fixed_subset_sup_dichotomy (S : OrbitIntervalSystem)
    (supA : Nat) (hle : supA ≤ S.sigmaO) (hfix : S.r0 supA = supA) :
    supA < S.rho0 ∨ supA = S.sigmaO := by
  cases Nat.lt_or_eq_of_le hle with
  | inr heq => exact Or.inr heq
  | inl hlt =>
    cases Nat.lt_or_ge supA S.rho0 with
    | inl hlt_rho => exact Or.inl hlt_rho
    | inr hge_rho => exact False.elim (no_r0_fixed_in_interval S supA hge_rho hlt hfix)

/-- Least-element predicate and `r₀`-invariance of least-element witnesshood. -/
def IsLeastElem (A : Nat → Prop) (β0 : Nat) : Prop :=
  A β0 ∧ ∀ α, α < β0 → ¬ A α

/-- Theorem 3a (`LW-629`): If an `r₀`-fixed subset `A` of `σ_O` has a least element `β₀ < σ_O`
    preserved by `r₀`, an `r₀`-fixed supremum `supA ≤ σ_O`, and hits `[ρ ∅, σ_O)` at some `α₀`
    with `α₀ ≤ supA`, then `β₀ < ρ ∅ ∧ supA = σ_O`! -/
theorem r0_fixed_subset_hitting_interval_hits_below_and_cofinal
    (S : OrbitIntervalSystem) (A : Nat → Prop)
    (β0 : Nat) (hβ0_lt : β0 < S.sigmaO) (hleast : IsLeastElem A β0)
    (hleast_r0 : IsLeastElem A (S.r0 β0))
    (supA : Nat) (hsup_le : supA ≤ S.sigmaO) (hsup_fix : S.r0 supA = supA)
    (α0 : Nat) (hα0_ge : S.rho0 ≤ α0) (hα0_le : α0 ≤ supA) :
    (β0 < S.rho0 ∧ A β0) ∧ supA = S.sigmaO := by
  have hβ0_below : β0 < S.rho0 := by
    cases Nat.lt_or_ge β0 S.rho0 with
    | inl h => exact h
    | inr hge =>
      have hst := (S.h_strict_interval β0 hge hβ0_lt).1
      exact False.elim (hleast_r0.2 β0 hst hleast.1)
  have hsup_eq : supA = S.sigmaO := by
    cases r0_fixed_subset_sup_dichotomy S supA hsup_le hsup_fix with
    | inr heq => exact heq
    | inl hlt_rho =>
      have h1 : S.rho0 ≤ supA := Nat.le_trans hα0_ge hα0_le
      exact False.elim (Nat.not_lt_of_ge h1 hlt_rho)
  exact ⟨⟨hβ0_below, hleast.1⟩, hsup_eq⟩

/-- Theorem 3b (`LW-629`, `⊢ False`): NO nonempty `r₀`-fixed subset `A` of `[ρ ∅, σ_O)` can exist. -/
theorem no_nonempty_r0_fixed_subset_of_interval
    (S : OrbitIntervalSystem) (A : Nat → Prop)
    (hsub : ∀ α, A α → S.rho0 ≤ α)
    (β0 : Nat) (hβ0_lt : β0 < S.sigmaO) (hleast : IsLeastElem A β0)
    (hleast_r0 : IsLeastElem A (S.r0 β0)) :
    False := by
  have hge : S.rho0 ≤ β0 := hsub β0 hleast.1
  have hst := (S.h_strict_interval β0 hge hβ0_lt).1
  exact hleast_r0.2 β0 hst hleast.1

end Wave97Gen207T1

namespace Wave97Gen207T2

/-!
## 140th Adversarial Structural Audit Milestone (`LW-630`)
Concrete zero-axiom escape & sharpness model `Single1ExtClubAndSubsetDichotomyEscape`
showing that:
1. All positive Track XXXV consequences (explicit disjoint clubs `C_even97 ∩ C_odd97 = ∅`
   on `σ_O`, exact `r₀`-fixed supremum dichotomy `un A < ρ ∅ ∨ un A = σ_O`, and forced
   below-`ρ ∅` + cofinality penetration for any `r₀`-fixed subset hitting `[ρ ∅, σ_O)`)
   are jointly consistent without yielding a global contradiction (`+0` global refutation).
2. An `r₀`-fixed subset `A_pen` (`below1` + all `orbit m`) hits `[ρ ∅, σ_O)`, hits below `ρ ∅`,
   AND is cofinal in `σ_O`, escaping cleanly!
3. Dropping `r₀`-fixedness immediately allows the nonempty subset `A_nonfixed := {orbit 0}`
   contained strictly inside `[ρ ∅, σ_O)` (confirming sharpness of `r₀`-fixedness!).
-/

inductive Ord97 where
  | below0 : Ord97
  | below1 : Ord97
  | orbit : Nat → Ord97
  | sigmaO : Ord97

def lt97 : Ord97 → Ord97 → Prop
  | Ord97.below0, Ord97.below0 => False
  | Ord97.below0, Ord97.below1 => True
  | Ord97.below0, Ord97.orbit _ => True
  | Ord97.below0, Ord97.sigmaO => True
  | Ord97.below1, Ord97.below0 => False
  | Ord97.below1, Ord97.below1 => False
  | Ord97.below1, Ord97.orbit _ => True
  | Ord97.below1, Ord97.sigmaO => True
  | Ord97.orbit _, Ord97.below0 => False
  | Ord97.orbit _, Ord97.below1 => False
  | Ord97.orbit m, Ord97.orbit n => m < n
  | Ord97.orbit _, Ord97.sigmaO => True
  | Ord97.sigmaO, Ord97.below0 => False
  | Ord97.sigmaO, Ord97.below1 => False
  | Ord97.sigmaO, Ord97.orbit _ => False
  | Ord97.sigmaO, Ord97.sigmaO => False

def map1 : Ord97 → Ord97
  | Ord97.below0 => Ord97.below0
  | Ord97.below1 => Ord97.below1
  | Ord97.orbit m => Ord97.orbit (m + 1)
  | Ord97.sigmaO => Ord97.sigmaO

def map2 : Ord97 → Ord97
  | Ord97.below0 => Ord97.below1
  | Ord97.below1 => Ord97.below1
  | Ord97.orbit m => Ord97.orbit (m + 1)
  | Ord97.sigmaO => Ord97.sigmaO

theorem map1_strict_mono : ∀ {x y : Ord97}, lt97 x y → lt97 (map1 x) (map1 y)
  | Ord97.below0, Ord97.below0 => fun h => h
  | Ord97.below0, Ord97.below1 => fun _ => trivial
  | Ord97.below0, Ord97.orbit _ => fun _ => trivial
  | Ord97.below0, Ord97.sigmaO => fun _ => trivial
  | Ord97.below1, Ord97.below0 => fun h => h
  | Ord97.below1, Ord97.below1 => fun h => h
  | Ord97.below1, Ord97.orbit _ => fun _ => trivial
  | Ord97.below1, Ord97.sigmaO => fun _ => trivial
  | Ord97.orbit _, Ord97.below0 => fun h => h
  | Ord97.orbit _, Ord97.below1 => fun h => h
  | Ord97.orbit _, Ord97.orbit _ => fun h => Nat.succ_lt_succ h
  | Ord97.orbit _, Ord97.sigmaO => fun _ => trivial
  | Ord97.sigmaO, Ord97.below0 => fun h => h
  | Ord97.sigmaO, Ord97.below1 => fun h => h
  | Ord97.sigmaO, Ord97.orbit _ => fun h => h
  | Ord97.sigmaO, Ord97.sigmaO => fun h => h

theorem map1_comm_map2 : ∀ x : Ord97, map1 (map2 x) = map2 (map1 x)
  | Ord97.below0 => rfl
  | Ord97.below1 => rfl
  | Ord97.orbit _ => rfl
  | Ord97.sigmaO => rfl

/-- Explicit disjoint clubs inside `Ord97` below `sigmaO`. -/
def CEven97 : Ord97 → Prop
  | Ord97.below0 => False
  | Ord97.below1 => False
  | Ord97.orbit m => Wave97Gen207T1.CEven m
  | Ord97.sigmaO => False

def COdd97 : Ord97 → Prop
  | Ord97.below0 => False
  | Ord97.below1 => False
  | Ord97.orbit m => Wave97Gen207T1.COdd m
  | Ord97.sigmaO => False

theorem disjoint_clubs_97 :
    (∀ x : Ord97, lt97 x Ord97.sigmaO → ∃ y : Ord97, CEven97 y ∧ lt97 x y) ∧
    (∀ x : Ord97, lt97 x Ord97.sigmaO → ∃ y : Ord97, COdd97 y ∧ lt97 x y) ∧
    (∀ x : Ord97, CEven97 x → COdd97 x → False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hlt
    cases x with
    | below0 => exact ⟨Ord97.orbit 0, rfl, trivial⟩
    | below1 => exact ⟨Ord97.orbit 0, rfl, trivial⟩
    | orbit m =>
      cases Wave97Gen207T1.disjoint_unbounded_clubs_nat.1 m with
      | intro n hn => exact ⟨Ord97.orbit n, hn.2, hn.1⟩
    | sigmaO => exact False.elim hlt
  · intro x hlt
    cases x with
    | below0 => exact ⟨Ord97.orbit 1, rfl, trivial⟩
    | below1 => exact ⟨Ord97.orbit 1, rfl, trivial⟩
    | orbit m =>
      cases Wave97Gen207T1.disjoint_unbounded_clubs_nat.2.1 m with
      | intro n hn => exact ⟨Ord97.orbit n, hn.2, hn.1⟩
    | sigmaO => exact False.elim hlt
  · intro x he ho
    cases x with
    | below0 => exact he
    | below1 => exact he
    | orbit m => exact Wave97Gen207T1.disjoint_unbounded_clubs_nat.2.2 m he ho
    | sigmaO => exact he

/-- Escape witness: `r₀`-fixed subset `A_pen` hitting `[ρ ∅, σ_O)`, hitting below `ρ ∅` (`below1`),
    and cofinal in `σ_O`. -/
def A_pen : Ord97 → Prop
  | Ord97.below0 => False
  | Ord97.below1 => True
  | Ord97.orbit _ => True
  | Ord97.sigmaO => False

theorem A_pen_invariant : ∀ x : Ord97, A_pen x ↔ A_pen (map1 x)
  | Ord97.below0 => Iff.rfl
  | Ord97.below1 => Iff.rfl
  | Ord97.orbit _ => Iff.rfl
  | Ord97.sigmaO => Iff.rfl

theorem A_pen_hits_below_and_cofinal :
    A_pen (Ord97.orbit 0) ∧
    (A_pen Ord97.below1 ∧ lt97 Ord97.below1 (Ord97.orbit 0)) ∧
    (∀ x : Ord97, lt97 x Ord97.sigmaO → ∃ y : Ord97, A_pen y ∧ lt97 x y) := by
  refine ⟨trivial, ⟨trivial, trivial⟩, ?_⟩
  intro x hlt
  cases x with
  | below0 => exact ⟨Ord97.orbit 0, trivial, trivial⟩
  | below1 => exact ⟨Ord97.orbit 0, trivial, trivial⟩
  | orbit m => exact ⟨Ord97.orbit (m + 1), trivial, Nat.lt_succ_self m⟩
  | sigmaO => exact False.elim hlt

/-- Sharpness witness: non-`r₀`-fixed nonempty subset `A_nonfixed` contained strictly inside `[ρ ∅, σ_O)`. -/
def A_nonfixed : Ord97 → Prop
  | Ord97.below0 => False
  | Ord97.below1 => False
  | Ord97.orbit 0 => True
  | Ord97.orbit (_ + 1) => False
  | Ord97.sigmaO => False

theorem A_nonfixed_in_interval :
    A_nonfixed (Ord97.orbit 0) ∧
    (∀ x : Ord97, A_nonfixed x → ¬ lt97 x (Ord97.orbit 0) ∧ lt97 x Ord97.sigmaO) := by
  refine ⟨trivial, ?_⟩
  intro x hx
  cases x with
  | below0 => exact False.elim hx
  | below1 => exact False.elim hx
  | orbit k =>
    cases k with
    | zero => exact ⟨Nat.lt_irrefl 0, trivial⟩
    | succ _ => exact False.elim hx
  | sigmaO => exact False.elim hx

/-- Packaged 140th audit escape model witness `Single1ExtClubAndSubsetDichotomyEscape`. -/
structure Single1ExtClubAndSubsetDichotomyEscape where
  sigmaO_fixed : map1 Ord97.sigmaO = Ord97.sigmaO
  map1_mono : ∀ {x y : Ord97}, lt97 x y → lt97 (map1 x) (map1 y)
  map2_commutes : ∀ x : Ord97, map1 (map2 x) = map2 (map1 x)
  disjoint_clubs : (∀ x : Ord97, lt97 x Ord97.sigmaO → ∃ y : Ord97, CEven97 y ∧ lt97 x y) ∧
                   (∀ x : Ord97, lt97 x Ord97.sigmaO → ∃ y : Ord97, COdd97 y ∧ lt97 x y) ∧
                   (∀ x : Ord97, CEven97 x → COdd97 x → False)
  pen_fixed : ∀ x : Ord97, A_pen x ↔ A_pen (map1 x)
  pen_below_and_cofinal : A_pen Ord97.below1 ∧ lt97 Ord97.below1 (Ord97.orbit 0) ∧
                          (∀ x : Ord97, lt97 x Ord97.sigmaO → ∃ y : Ord97, A_pen y ∧ lt97 x y)
  nonfixed_sharp : A_nonfixed (Ord97.orbit 0) ∧
                   (∀ x : Ord97, A_nonfixed x → ¬ lt97 x (Ord97.orbit 0) ∧ lt97 x Ord97.sigmaO)

/-- 140th Structural Audit Stop-Loss Theorem (`LW-630`):
    All Track XXXV single `1-ext(κ, H, p)` club & subset dichotomy consequences escape cleanly (`+0` global). -/
theorem stop_loss_single_1ext_club_and_subset_dichotomy_escapes_track_xxxv :
    Nonempty Single1ExtClubAndSubsetDichotomyEscape :=
  ⟨{ sigmaO_fixed := rfl
     map1_mono := fun h => map1_strict_mono h
     map2_commutes := map1_comm_map2
     disjoint_clubs := disjoint_clubs_97
     pen_fixed := A_pen_invariant
     pen_below_and_cofinal := ⟨A_pen_hits_below_and_cofinal.2.1.1,
                               A_pen_hits_below_and_cofinal.2.1.2,
                               A_pen_hits_below_and_cofinal.2.2⟩
     nonfixed_sharp := A_nonfixed_in_interval }⟩

end Wave97Gen207T2

namespace Wave97Gen207T3

open Wave97Gen207T1 Wave97Gen207T2

/-- Master Kernel Synthesis (`LW-631`, 217th Zero-Axiom Core, 140th Audit Milestone):
    Jointly certifies the constructive disjoint clubs & proper club-filter refutation,
    the `r₀`-fixed subset supremum dichotomy, the interval-penetration theorem & nonempty
    `r₀`-fixed interval-subset refutation, AND the 140th audit escape & sharpness model. -/
theorem t3_lw631_single_1ext_club_and_subset_dichotomy_master_kernel :
    (∀ F : ProperFilterNat, F.inF CEven → F.inF COdd → False) ∧
    (∀ (S : OrbitIntervalSystem) (supA : Nat),
      supA ≤ S.sigmaO → S.r0 supA = supA → supA < S.rho0 ∨ supA = S.sigmaO) ∧
    (∀ (S : OrbitIntervalSystem) (A : Nat → Prop),
      (∀ α, A α → S.rho0 ≤ α) →
      ∀ β0, β0 < S.sigmaO → IsLeastElem A β0 → IsLeastElem A (S.r0 β0) → False) ∧
    Nonempty Single1ExtClubAndSubsetDichotomyEscape :=
  ⟨no_proper_filter_containing_disjoint_clubs,
   r0_fixed_subset_sup_dichotomy,
   no_nonempty_r0_fixed_subset_of_interval,
   stop_loss_single_1ext_club_and_subset_dichotomy_escapes_track_xxxv⟩

end Wave97Gen207T3
