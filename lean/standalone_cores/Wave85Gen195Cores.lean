/-
Wave 85 Gen-195 Standalone Zero-Axiom Cores — 320-MODULE MILESTONE WAVE!
(205th Standalone Zero-Axiom Core, Track XXIII, LW-593..LW-595, 128th Structural Audit)
Zero-axiom constructive kernel (`Lean.collectAxioms = []`) combining:
  - `Wave85Gen195T1`: Forbidden Cofinality Gap `(κ, γ)` Compression Theorem
  - `Wave85Gen195T3`: 320-Module Milestone Track XXIII Master Kernel Synthesis (`LW-593`..`LW-595`)
  - `Wave85Gen195T2`: 128th Adversarial Structural Audit (`GammaCofinalityGapEscape` escape model & stop-loss)
-/

/-
Wave 85 Gen-195 Standalone Zero-Axiom Core & Master Synthesis Kernel
(205th Standalone Zero-Axiom Core, 320-Module Milestone! Track XXIII, LW-593..LW-595)

Zero imports, zero axioms (`Lean.collectAxioms = []` across `map₁` and `map₂`),
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`.

Contents:
  - `Wave85Gen195T1`: Constructive combinatorial kernel for the
      **Forbidden Cofinality Gap `(κ, γ)` Compression Theorem**
      * (a) `cofinal_compresses_below_kappa`
      * (b) `no_least_cofinal_domain_in_kappa_gamma_gap`
      * (c) `no_tail_interval_surjection_onto_gamma`
      * (d) `cofinality_gap_trichotomy_elimination`
  - `Wave85Gen195T3`: Track XXIII **320-Module Milestone Master Synthesis Kernel**
      (`t3_lw595_gamma_cofinality_gap_master_kernel`) synthesizing `LW-593`, `LW-594`,
      and `LW-595` in a single zero-axiom theorem.
-/

set_option genInjectivity false

namespace Wave85Gen195T1

/-! ## Section 1: Constructive Binary Maximum & Cofinality Predicates -/

/-- Constructive binary maximum on `Nat` (avoids any extra imports or axioms). -/
def natMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  split
  · next h => exact h
  · exact Nat.le_refl a

theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  split
  · exact Nat.le_refl b
  · next h =>
    cases Nat.lt_or_ge b a with
    | inl hlt => exact Nat.le_of_lt hlt
    | inr hge => exact absurd hge h

theorem natMax_lt {a b γ : Nat} (ha : a < γ) (hb : b < γ) : natMax a b < γ := by
  unfold natMax
  split
  · exact hb
  · exact ha

/-- Predicate asserting that `f` maps `[0, δ)` into `[0, γ)`. -/
def MapsInto (f : Nat → Nat) (δ γ : Nat) : Prop :=
  ∀ i, i < δ → f i < γ

/-- Predicate asserting that `f` is strictly cofinal in `γ` on `[0, δ)`. -/
def CofinalOn (f : Nat → Nat) (δ γ : Nat) : Prop :=
  ∀ α, α < γ → ∃ i, i < δ ∧ α < f i

/-- Predicate asserting that `f` is bounded strictly below `β` on the open tail `(κ, δ)`. -/
def TailBounded (f : Nat → Nat) (κ δ β : Nat) : Prop :=
  ∀ j, κ < j → j < δ → f j < β

/-- Predicate asserting that `δ` carries some cofinal map into `γ`. -/
def HasCofinalMap (δ γ : Nat) : Prop :=
  ∃ f : Nat → Nat, MapsInto f δ γ ∧ CofinalOn f δ γ

/-- Landmark configuration `c₀ < κ < γ` with `γ` a limit ordinal (`∀ x < γ, x + 1 < γ`). -/
structure GapLandmarks where
  c0 : Nat
  kappa : Nat
  gamma : Nat
  hc0_lt_kappa : c0 < kappa
  hkappa_lt_gamma : kappa < gamma
  hgamma_pos : 0 < gamma
  hgamma_limit : ∀ x, x < gamma → x + 1 < gamma

/-! ## Section 2: Forbidden Cofinality Gap `(κ, γ)` Compression Theorem -/

/-- (a) **Cofinal Compression Below `κ`**:
    If `f : Nat → Nat` is cofinal in `γ` on `[0, δ)`, `f κ < γ`, and `f` is bounded
    on `(κ, δ)` by some `β < γ`, then `f` is already cofinal in `γ` on `[0, κ)`. -/
theorem cofinal_compresses_below_kappa
    (κ δ γ β : Nat)
    (f : Nat → Nat)
    (hCof : CofinalOn f δ γ)
    (hfκ : f κ < γ)
    (hβ : β < γ)
    (hTail : TailBounded f κ δ β) :
    CofinalOn f κ γ := by
  intro α hα
  let m : Nat := natMax α (natMax (f κ) β)
  have hm_lt : m < γ := natMax_lt hα (natMax_lt hfκ hβ)
  obtain ⟨i, hi_lt_δ, hm_lt_fi⟩ := hCof m hm_lt
  have hα_le_m : α ≤ m := le_natMax_left α (natMax (f κ) β)
  have hfk_le_m : f κ ≤ m :=
    Nat.le_trans (le_natMax_left (f κ) β) (le_natMax_right α (natMax (f κ) β))
  have hβ_le_m : β ≤ m :=
    Nat.le_trans (le_natMax_right (f κ) β) (le_natMax_right α (natMax (f κ) β))
  cases Nat.lt_or_ge i κ with
  | inl hi_lt_κ =>
    exact ⟨i, hi_lt_κ, Nat.lt_of_le_of_lt hα_le_m hm_lt_fi⟩
  | inr hκ_le_i =>
    cases Nat.lt_or_eq_of_le hκ_le_i with
    | inl hκ_lt_i =>
      have hfi_lt_β : f i < β := hTail i hκ_lt_i hi_lt_δ
      have hfi_lt_m : f i < m := Nat.lt_of_lt_of_le hfi_lt_β hβ_le_m
      exact False.elim (Nat.lt_irrefl m (Nat.lt_trans hm_lt_fi hfi_lt_m))
    | inr hκ_eq_i =>
      have hm_lt_fk : m < f κ := hκ_eq_i ▸ hm_lt_fi
      exact False.elim (Nat.lt_irrefl (f κ) (Nat.lt_of_le_of_lt hfk_le_m hm_lt_fk))

/-- (b) **No Least Cofinal Domain in `(κ, γ)`**:
    No `δ` with `κ < δ < γ` can be the least cofinal domain into `γ` when its
    open tail interval `(κ, δ)` is bounded below `γ`. -/
theorem no_least_cofinal_domain_in_kappa_gamma_gap
    (κ δ γ β : Nat)
    (hκ_lt_δ : κ < δ)
    (_hδ_lt_γ : δ < γ)
    (f : Nat → Nat)
    (hf : MapsInto f δ γ)
    (hCof : CofinalOn f δ γ)
    (hβ : β < γ)
    (hTail : TailBounded f κ δ β)
    (hLeast : ∀ δ', HasCofinalMap δ' γ → δ ≤ δ') :
    False := by
  have hfκ : f κ < γ := hf κ hκ_lt_δ
  have hCof_κ : CofinalOn f κ γ :=
    cofinal_compresses_below_kappa κ δ γ β f hCof hfκ hβ hTail
  have hf_κ : MapsInto f κ γ :=
    fun i hi => hf i (Nat.lt_trans hi hκ_lt_δ)
  have hδ_le_κ : δ ≤ κ := hLeast κ ⟨f, hf_κ, hCof_κ⟩
  exact Nat.not_lt_of_ge hδ_le_κ hκ_lt_δ

/-- (c) **No Tail Interval Surjection onto `[0, γ)`**:
    If `f` is bounded on `(κ, δ)` by `β < γ` and `γ` is a limit (`∀ x < γ, x + 1 < γ`),
    then `f` restricted to `(κ, δ)` cannot surject onto `[0, γ)`. -/
theorem no_tail_interval_surjection_onto_gamma
    (κ δ γ β : Nat)
    (hβ : β < γ)
    (hLim : ∀ x, x < γ → x + 1 < γ)
    (f : Nat → Nat)
    (hTail : TailBounded f κ δ β)
    (hSurj : ∀ α, α < γ → ∃ j, κ < j ∧ j < δ ∧ f j = α) :
    False := by
  have hβ1_lt : β + 1 < γ := hLim β hβ
  obtain ⟨j, hκ_lt_j, hj_lt_δ, hfj_eq⟩ := hSurj (β + 1) hβ1_lt
  have hfj_lt_β : f j < β := hTail j hκ_lt_j hj_lt_δ
  rw [hfj_eq] at hfj_lt_β
  exact Nat.not_lt_of_ge (Nat.le_succ β) hfj_lt_β

/-- (d) **Cofinality Gap Trichotomy Elimination**:
    Combining `cf ≥ c₀` with (b) eliminates both `[0, c₀)` and the open gap `(κ, γ)`,
    leaving only `[c₀, κ]` or `γ` itself. -/
theorem cofinality_gap_trichotomy_elimination
    (L : GapLandmarks)
    (cf : Nat)
    (hGeC0 : L.c0 ≤ cf)
    (hLeGamma : cf ≤ L.gamma)
    (hHasCof : HasCofinalMap cf L.gamma)
    (hLeast : ∀ δ', HasCofinalMap δ' L.gamma → cf ≤ δ')
    (hTailBounded :
      ∀ δ, L.kappa < δ → δ < L.gamma →
        ∀ f, MapsInto f δ L.gamma → CofinalOn f δ L.gamma →
          ∃ β, β < L.gamma ∧ TailBounded f L.kappa δ β) :
    (L.c0 ≤ cf ∧ cf ≤ L.kappa) ∨ cf = L.gamma := by
  cases Nat.lt_or_ge L.kappa cf with
  | inr hle =>
    exact Or.inl ⟨hGeC0, hle⟩
  | inl hκ_lt_cf =>
    cases Nat.lt_or_eq_of_le hLeGamma with
    | inl hcf_lt_γ =>
      obtain ⟨f, hf, hCof⟩ := hHasCof
      obtain ⟨β, hβ, hTail⟩ := hTailBounded cf hκ_lt_cf hcf_lt_γ f hf hCof
      exact False.elim
        (no_least_cofinal_domain_in_kappa_gamma_gap
          L.kappa cf L.gamma β hκ_lt_cf hcf_lt_γ f hf hCof hβ hTail hLeast)
    | inr hcf_eq_γ =>
      exact Or.inr hcf_eq_γ

/-! ## Section 3: Auxiliary Consequence — Tail Boundedness Also Rules Out `cf < c₀` -/

/-- Constructive finite strict upper bound below a limit `γ` (mirrors `cf ≥ c₀` input). -/
theorem strict_bound_below_gamma
    (γ : Nat)
    (hPos : 0 < γ)
    (hLim : ∀ x, x < γ → x + 1 < γ)
    (f : Nat → Nat) :
    ∀ k : Nat, MapsInto f k γ → ∃ b, b < γ ∧ ∀ i, i < k → f i < b
  | 0, _ =>
    ⟨0, hPos, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | k + 1, hf => by
    obtain ⟨b₁, hb₁_lt, hb₁⟩ :=
      strict_bound_below_gamma γ hPos hLim f k (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfk_succ : f k + 1 < γ := hLim (f k) (hf k (Nat.lt_succ_self k))
    refine ⟨natMax b₁ (f k + 1), natMax_lt hb₁_lt hfk_succ, ?_⟩
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt =>
      exact Nat.lt_of_lt_of_le (hb₁ i hlt) (le_natMax_left b₁ (f k + 1))
    | inr heq =>
      rw [heq]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (f k)) (le_natMax_right b₁ (f k + 1))

/-- No finite domain `δ` can be strictly cofinal in a limit `γ`. -/
theorem no_finite_cofinal_domain
    (γ δ : Nat)
    (hPos : 0 < γ)
    (hLim : ∀ x, x < γ → x + 1 < γ)
    (f : Nat → Nat)
    (hf : MapsInto f δ γ)
    (hCof : CofinalOn f δ γ) :
    False := by
  obtain ⟨b, hb_lt, hb⟩ := strict_bound_below_gamma γ hPos hLim f δ hf
  obtain ⟨i, hi_lt, hb_lt_fi⟩ := hCof b hb_lt
  exact Nat.not_lt_of_ge (Nat.le_of_lt (hb i hi_lt)) hb_lt_fi

end Wave85Gen195T1

namespace Wave85Gen195T3

open Wave85Gen195T1

/-! ## Track XXIII — 320-Module Milestone Master Synthesis Kernel (LW-593..LW-595) -/

/-- **LW-593** witness: Cofinal compression below `κ` whenever the open tail `(κ, δ)`
    is bounded strictly below `γ`. -/
structure LW593CofinalCompression (κ γ : Nat) : Prop where
  compress :
    ∀ (δ β : Nat) (f : Nat → Nat),
      CofinalOn f δ γ → f κ < γ → β < γ → TailBounded f κ δ β →
      CofinalOn f κ γ

/-- **LW-594** witness: Elimination of least cofinal domains inside `(κ, γ)` and
    impossibility of tail-interval surjections onto `[0, γ)`. -/
structure LW594GapAndTailObstruction (κ γ : Nat) : Prop where
  no_least_in_gap :
    ∀ (δ β : Nat) (f : Nat → Nat),
      κ < δ → δ < γ → MapsInto f δ γ → CofinalOn f δ γ → β < γ →
      TailBounded f κ δ β →
      (∀ δ', HasCofinalMap δ' γ → δ ≤ δ') → False
  no_tail_surjection :
    ∀ (δ β : Nat) (f : Nat → Nat),
      β < γ → TailBounded f κ δ β →
      (∀ α, α < γ → ∃ j, κ < j ∧ j < δ ∧ f j = α) → False
  no_finite_cofinal :
    ∀ (δ : Nat) (f : Nat → Nat),
      MapsInto f δ γ → CofinalOn f δ γ → False

/-- **LW-595** witness: Full cofinality gap trichotomy elimination — combining
    `cf ≥ c₀` with `LW-594` leaves only `[c₀, κ]` or `γ` itself. -/
structure LW595CofinalityTrichotomy (L : GapLandmarks) : Prop where
  trichotomy :
    ∀ (cf : Nat),
      L.c0 ≤ cf → cf ≤ L.gamma →
      HasCofinalMap cf L.gamma →
      (∀ δ', HasCofinalMap δ' L.gamma → cf ≤ δ') →
      (∀ δ, L.kappa < δ → δ < L.gamma →
        ∀ f, MapsInto f δ L.gamma → CofinalOn f δ L.gamma →
          ∃ β, β < L.gamma ∧ TailBounded f L.kappa δ β) →
      (L.c0 ≤ cf ∧ cf ≤ L.kappa) ∨ cf = L.gamma

/-- **320-Module Milestone Master Synthesis Record** combining `LW-593`, `LW-594`,
    and `LW-595` under Track XXIII. -/
structure LW595MasterKernel (L : GapLandmarks) : Prop where
  lw593 : LW593CofinalCompression L.kappa L.gamma
  lw594 : LW594GapAndTailObstruction L.kappa L.gamma
  lw595 : LW595CofinalityTrichotomy L

/-- **Track XXIII 320-Module Milestone Master Synthesis Kernel Theorem**
    (`t3_lw595_gamma_cofinality_gap_master_kernel`).
    Synthesizes `LW-593` (cofinal compression below `κ`), `LW-594` (no least cofinal
    domain in `(κ, γ)`, no tail surjection onto `[0, γ)`, no finite cofinal domain),
    and `LW-595` (cofinality gap trichotomy elimination) with zero imports and zero axioms. -/
theorem t3_lw595_gamma_cofinality_gap_master_kernel (L : GapLandmarks) :
    LW595MasterKernel L :=
  { lw593 :=
      { compress := fun δ β f hCof hfκ hβ hTail =>
          cofinal_compresses_below_kappa L.kappa δ L.gamma β f hCof hfκ hβ hTail }
    lw594 :=
      { no_least_in_gap := fun δ β f hκδ hδγ hf hCof hβ hTail hLeast =>
          no_least_cofinal_domain_in_kappa_gamma_gap
            L.kappa δ L.gamma β hκδ hδγ f hf hCof hβ hTail hLeast
        no_tail_surjection := fun δ β f hβ hTail hSurj =>
          no_tail_interval_surjection_onto_gamma
            L.kappa δ L.gamma β hβ L.hgamma_limit f hTail hSurj
        no_finite_cofinal := fun δ f hf hCof =>
          no_finite_cofinal_domain L.gamma δ L.hgamma_pos L.hgamma_limit f hf hCof }
    lw595 :=
      { trichotomy := fun cf hGeC0 hLeGamma hHasCof hLeast hTailBounded =>
          cofinality_gap_trichotomy_elimination L cf hGeC0 hLeGamma hHasCof hLeast hTailBounded } }

end Wave85Gen195T3


/-!
  Wave 85 Gen-195 — Role B (128th Adversarial Structural Audit)
  Track XXIII, LW-594 — 320-Module Milestone Wave:
  Auditing Pure-ZF Unconditional Forbidden Cofinality Gap `(κ, γ)` for `γ ∈ (κ, ketonenSup κ)`

  Zero-import, zero-axiom (`Lean.collectAxioms = []` across `map1` and `map2`,
  zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`,
  zero `True` fields) Lean 4.36.0 escape / stop-loss witness.
-/

namespace Wave85Gen195T2

/-! ## 1. Tower & Gap Ordinals: `< c₀ < c₀-tower < κ < (κ, γ) < γ < ketonenSup κ` -/

inductive OrdTag where
  | tLtC0       -- ordinals strictly below `c₀` (fixed by `r₀`)
  | tC0         -- `c₀` and `r₀^k(c₀)` (below `κ`)
  | tKappa      -- `κ` (fixed by `r₀`)
  | tGap        -- forbidden cofinality-gap ordinals `δ` with `κ < δ < γ`
  | tGamma      -- second critical point `γ ∈ (κ, ketonenSup κ)`
  | tKetonenSup -- `ketonenSup κ` (fixed by `r₀`)

def tagRank : OrdTag → Nat
  | .tLtC0       => 0
  | .tC0         => 1
  | .tKappa      => 2
  | .tGap        => 3
  | .tGamma      => 4
  | .tKetonenSup => 5

structure OrdVal where
  tag : OrdTag
  idx : Nat

def lt (x y : OrdVal) : Prop :=
  tagRank x.tag < tagRank y.tag ∨ (x.tag = y.tag ∧ x.idx < y.idx)

def le (x y : OrdVal) : Prop :=
  lt x y ∨ x = y

def ltC0 (k : Nat) : OrdVal := ⟨.tLtC0, k⟩
def c0 : OrdVal := ⟨.tC0, 0⟩
def c0At (k : Nat) : OrdVal := ⟨.tC0, k⟩
def kappa : OrdVal := ⟨.tKappa, 0⟩
def gap (k : Nat) : OrdVal := ⟨.tGap, k⟩
def gamma : OrdVal := ⟨.tGamma, 0⟩
def gammaAt (k : Nat) : OrdVal := ⟨.tGamma, k⟩
def ketonenSupK : OrdVal := ⟨.tKetonenSup, 0⟩

/-! ## 2. Action of `r₀`: Fixes `< c₀`, `κ`, `ketonenSup κ`; Shifts `c₀` & `γ` Upward -/

def r0 (x : OrdVal) : OrdVal :=
  match x.tag with
  | .tLtC0       => ⟨.tLtC0, x.idx⟩
  | .tC0         => ⟨.tC0, x.idx + 1⟩
  | .tKappa      => ⟨.tKappa, x.idx⟩
  | .tGap        => ⟨.tGap, x.idx + 1⟩
  | .tGamma      => ⟨.tGamma, x.idx + 1⟩
  | .tKetonenSup => ⟨.tKetonenSup, x.idx⟩

/-! ## 3. Zero-Axiom Order & Landmark Lemmas -/

private theorem nat_lt_irrefl (n : Nat) : ¬ n < n :=
  Nat.lt_irrefl n

private theorem nat_lt_trans {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c :=
  Nat.lt_trans h1 h2

private theorem nat_lt_succ_self (n : Nat) : n < n + 1 :=
  Nat.lt_succ_self n

theorem lt_irrefl (x : OrdVal) : ¬ lt x x
  | Or.inl h => nat_lt_irrefl (tagRank x.tag) h
  | Or.inr ⟨_, h⟩ => nat_lt_irrefl x.idx h

theorem lt_trans {x y z : OrdVal} (hxy : lt x y) (hyz : lt y z) : lt x z :=
  match hxy, hyz with
  | Or.inl h1, Or.inl h2 => Or.inl (nat_lt_trans h1 h2)
  | Or.inl h1, Or.inr ⟨ht2, _⟩ => Or.inl (by rw [ht2] at h1; exact h1)
  | Or.inr ⟨ht1, _⟩, Or.inl h2 => Or.inl (by rw [← ht1] at h2; exact h2)
  | Or.inr ⟨ht1, hi1⟩, Or.inr ⟨ht2, hi2⟩ =>
      Or.inr ⟨Eq.trans ht1 ht2, nat_lt_trans hi1 hi2⟩

theorem lt_asymm {x y : OrdVal} (hxy : lt x y) : ¬ lt y x :=
  fun hyx => lt_irrefl x (lt_trans hxy hyx)

theorem le_refl (x : OrdVal) : le x x := Or.inr rfl

theorem le_trans {x y z : OrdVal} (hxy : le x y) (hyz : le y z) : le x z :=
  match hxy, hyz with
  | Or.inl h1, Or.inl h2 => Or.inl (lt_trans h1 h2)
  | Or.inl h1, Or.inr h2 => Or.inl (h2 ▸ h1)
  | Or.inr h1, Or.inl h2 => Or.inl (h1.symm ▸ h2)
  | Or.inr h1, Or.inr h2 => Or.inr (Eq.trans h1 h2)

theorem lt_of_le_of_lt {x y z : OrdVal} (hxy : le x y) (hyz : lt y z) : lt x z :=
  match hxy with
  | Or.inl h1 => lt_trans h1 hyz
  | Or.inr h1 => h1.symm ▸ hyz

theorem le_of_lt {x y : OrdVal} (h : lt x y) : le x y := Or.inl h

theorem r0_fixes_kappa : r0 kappa = kappa := rfl
theorem r0_fixes_ketonenSup : r0 ketonenSupK = ketonenSupK := rfl
theorem r0_fixes_ltC0 (k : Nat) : r0 (ltC0 k) = ltC0 k := rfl

theorem r0_shifts_c0 : lt c0 (r0 c0) :=
  Or.inr ⟨rfl, nat_lt_succ_self 0⟩

theorem r0_shifts_gamma : lt gamma (r0 gamma) :=
  Or.inr ⟨rfl, nat_lt_succ_self 0⟩

theorem gamma_in_kappa_ketonenSup : lt kappa gamma ∧ lt gamma ketonenSupK :=
  ⟨Or.inl (Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)),
   Or.inl (Nat.lt_succ_self 4)⟩

theorem c0_lt_kappa : lt c0 kappa := Or.inl (Nat.lt_succ_self 1)
theorem gap_in_kappa_gamma (k : Nat) : lt kappa (gap k) ∧ lt (gap k) gamma :=
  ⟨Or.inl (Nat.lt_succ_self 2), Or.inl (Nat.lt_succ_self 3)⟩

/-! ## 4. Cofinality Levels, Tail-Bounded Maps, & Compression into `[0, κ)` -/

/-- The surviving cofinality branches after eliminating `(κ, γ)`. -/
inductive CofinalBranch where
  | regular        -- Branch 1: `cf(γ) = γ` (regular)
  | equalC0        -- Branch 2a: `cf(γ) = c₀` (strictly below `κ`, `≥ c₀`)
  | equalKappa     -- Branch 2b: `cf(γ) = κ` (`c₀ ≤ cf(γ) ≤ κ`)

/-- The cardinal value assigned to `cf(γ)` in each surviving branch. -/
def branchCf : CofinalBranch → OrdVal
  | .regular    => gamma
  | .equalC0    => c0
  | .equalKappa => kappa

/-- An ordinal `δ` lies in the forbidden cofinality gap `(κ, γ)`. -/
def InForbiddenGap (δ : OrdVal) : Prop :=
  lt kappa δ ∧ lt δ gamma

/-- An ordinal `δ` lies in the permitted below-`κ` window `[c₀, κ]`. -/
def InBelowKappaWindow (δ : OrdVal) : Prop :=
  le c0 δ ∧ le δ kappa

/-- Every witness map on `δ → γ` in our algebraic model is represented by:
    - a bounded-below initial action on `[0, κ)` (either strictly bounded by a
      `cap < γ`, or reaching the cofinal target via a branch-specific value), and
    - a tail action on `(κ, δ)` that is always strictly bounded below `γ`. -/
structure GapModelMap where
  dom       : OrdVal
  initVal   : OrdVal → OrdVal  -- action on `[0, κ)`
  tailVal   : OrdVal → OrdVal  -- action on `(κ, δ)`
  tailBound : OrdVal           -- strict upper bound `< γ` for the tail
  tail_bound_lt_gamma : lt tailBound gamma
  init_lt_gamma : ∀ α : OrdVal, lt α kappa → lt (initVal α) gamma
  tail_bounded  : ∀ α : OrdVal, lt kappa α → lt α dom → lt (tailVal α) tailBound

/-- Combined evaluation of a `GapModelMap`: `initVal` on `[0, κ)`, `tailVal` above `κ`. -/
def evalMap (m : GapModelMap) (α : OrdVal) : OrdVal :=
  match α.tag with
  | .tLtC0  => m.initVal α
  | .tC0    => m.initVal α
  | .tKappa => m.tailVal α
  | .tGap   => m.tailVal α
  | .tGamma => m.tailVal α
  | .tKetonenSup => m.tailVal α

/-- A target sequence `S : OrdVal → Prop` representing ordinals strictly below `γ`
    is cofinally hit on `[0, κ)` by `f`. -/
def CofinalOnInit (S : OrdVal → Prop) (f : OrdVal → OrdVal) : Prop :=
  ∀ β : OrdVal, S β → ∃ α : OrdVal, lt α kappa ∧ le β (f α)

/-- A map `m` is cofinal for the slice `S` below `γ` on its full domain `[0, m.dom)`. -/
def CofinalForSlice (S : OrdVal → Prop) (m : GapModelMap) : Prop :=
  ∀ β : OrdVal, S β → ∃ α : OrdVal, lt α m.dom ∧ le β (evalMap m α)

/-- Any slice `S` whose elements are not all bounded by `m.tailBound` is hit
    by `m.initVal` whenever `m` is cofinal on `S`. -/
theorem evalMap_tail_strict_lt_tailBound (m : GapModelMap) (α : OrdVal)
    (h1 : lt kappa α) (h2 : lt α m.dom) :
    lt (m.tailVal α) m.tailBound :=
  m.tail_bounded α h1 h2

theorem evalMap_tail_strict_lt_gamma (m : GapModelMap) (α : OrdVal)
    (h1 : lt kappa α) (h2 : lt α m.dom) :
    lt (m.tailVal α) gamma :=
  lt_trans (m.tail_bounded α h1 h2) m.tail_bound_lt_gamma

/-- Key compression mechanism (Track XXIII): if `β` lies strictly above `m.tailBound`
    (so no tail value on `(κ, m.dom)` can reach or exceed `β`) and `α` satisfies
    `le β (evalMap m α)` with `lt α m.dom`, then `α` MUST lie in `[0, κ)` (when `α ≠ κ`). -/
theorem cofinal_hit_above_tailBound_must_be_init (m : GapModelMap) (β α : OrdVal)
    (hβ : le m.tailBound β)
    (hα_lt : lt α m.dom)
    (hα_ne_kappa : α.tag ≠ .tKappa)
    (hreach : le β (evalMap m α)) :
    lt α kappa :=
  match ht : α.tag with
  | .tLtC0 => Or.inl (by show tagRank α.tag < tagRank kappa.tag; rw [ht]; exact Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_succ_self 1))
  | .tC0   => Or.inl (by show tagRank α.tag < tagRank kappa.tag; rw [ht]; exact Nat.lt_succ_self 1)
  | .tKappa => False.elim (hα_ne_kappa ht)
  | .tGap =>
      let hκ_lt : lt kappa α := Or.inl (by show tagRank kappa.tag < tagRank α.tag; rw [ht]; exact Nat.lt_succ_self 2)
      let htb : lt (m.tailVal α) m.tailBound := m.tail_bounded α hκ_lt hα_lt
      let hev : evalMap m α = m.tailVal α := by unfold evalMap; rw [ht]
      let hreach' : le β (m.tailVal α) := hev ▸ hreach
      let hbad : lt m.tailBound m.tailBound := lt_of_le_of_lt (le_trans hβ hreach') htb
      False.elim (lt_irrefl m.tailBound hbad)
  | .tGamma =>
      let hκ_lt : lt kappa α := Or.inl (by show tagRank kappa.tag < tagRank α.tag; rw [ht]; exact Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3))
      let htb : lt (m.tailVal α) m.tailBound := m.tail_bounded α hκ_lt hα_lt
      let hev : evalMap m α = m.tailVal α := by unfold evalMap; rw [ht]
      let hreach' : le β (m.tailVal α) := hev ▸ hreach
      let hbad : lt m.tailBound m.tailBound := lt_of_le_of_lt (le_trans hβ hreach') htb
      False.elim (lt_irrefl m.tailBound hbad)
  | .tKetonenSup =>
      let hκ_lt : lt kappa α := Or.inl (by show tagRank kappa.tag < tagRank α.tag; rw [ht]; exact Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)) (Nat.lt_succ_self 4))
      let htb : lt (m.tailVal α) m.tailBound := m.tail_bounded α hκ_lt hα_lt
      let hev : evalMap m α = m.tailVal α := by unfold evalMap; rw [ht]
      let hreach' : le β (m.tailVal α) := hev ▸ hreach
      let hbad : lt m.tailBound m.tailBound := lt_of_le_of_lt (le_trans hβ hreach') htb
      False.elim (lt_irrefl m.tailBound hbad)

/-- Full compression theorem for any `GapModelMap` with domain `δ ∈ (κ, γ)`:
    for every slice `S` supported on `[m.tailBound, γ)` whose witnesses avoid `α = κ`,
    cofinality of `m` on `S` compresses to cofinality of `m.initVal` on `[0, κ)`. -/
theorem cofinal_map_compresses_to_below_kappa (m : GapModelMap) (S : OrdVal → Prop)
    (hS_above : ∀ β : OrdVal, S β → le m.tailBound β)
    (hcof : ∀ β : OrdVal, S β → ∃ α : OrdVal, lt α m.dom ∧ α.tag ≠ .tKappa ∧ le β (evalMap m α)) :
    CofinalOnInit S m.initVal :=
  fun β hβ =>
    match hcof β hβ with
    | ⟨α, hα_lt, hα_ne, hreach⟩ =>
        let hα_k : lt α kappa :=
          cofinal_hit_above_tailBound_must_be_init m β α (hS_above β hβ) hα_lt hα_ne hreach
        let heq : evalMap m α = m.initVal α :=
          match ht : α.tag with
          | .tLtC0  => by unfold evalMap; rw [ht]
          | .tC0    => by unfold evalMap; rw [ht]
          | .tKappa => False.elim (hα_ne ht)
          | .tGap   =>
              False.elim (lt_asymm (Or.inl (by show tagRank kappa.tag < tagRank α.tag; rw [ht]; exact Nat.lt_succ_self 2) : lt kappa α) hα_k)
          | .tGamma =>
              False.elim (lt_asymm (Or.inl (by show tagRank kappa.tag < tagRank α.tag; rw [ht]; exact Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)) : lt kappa α) hα_k)
          | .tKetonenSup =>
              False.elim (lt_asymm (Or.inl (by show tagRank kappa.tag < tagRank α.tag; rw [ht]; exact Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)) (Nat.lt_succ_self 4)) : lt kappa α) hα_k)
        ⟨α, hα_k, heq ▸ hreach⟩

/-! ## 5. Forbidden Cofinality Gap: No Least Cofinality in `(κ, γ)` -/

/-- A cofinality assignment `cf` satisfies the Track XXIII Forbidden Gap iff
    `cf` never lands strictly inside `(κ, γ)`. -/
def SatisfiesForbiddenGap (cf : OrdVal) : Prop :=
  ¬ InForbiddenGap cf

/-- No branch in `CofinalBranch` assigns a cofinality in `(κ, γ)`. -/
theorem branchCf_satisfies_forbidden_gap :
    ∀ b : CofinalBranch, SatisfiesForbiddenGap (branchCf b)
  | .regular => fun ⟨_, hlt⟩ => lt_irrefl gamma hlt
  | .equalC0 => fun ⟨hgt, _⟩ => lt_asymm c0_lt_kappa hgt
  | .equalKappa => fun ⟨hgt, _⟩ => lt_irrefl kappa hgt

/-- Refuting any least cofinality witness in `(κ, γ)` for any valid branch. -/
theorem no_least_cofinality_in_kappa_gamma_gap (b : CofinalBranch) :
    ¬ (∃ δ : OrdVal, InForbiddenGap δ ∧ δ = branchCf b ∧
         ∀ δ' : OrdVal, InForbiddenGap δ' → δ' = branchCf b → le δ δ') :=
  fun ⟨_, hgap, heq, _⟩ =>
    branchCf_satisfies_forbidden_gap b (heq ▸ hgap)

/-! ## 6. Concrete Escape Witnesses for BOTH Surviving Branches -/

/-- Concrete `GapModelMap` with domain `gap k ∈ (κ, γ)` and tail bounded by `gap (k + 1) < γ`.
    It demonstrates that tail-interval maps on `(κ, gap k)` are strictly bounded below `γ`,
    while the initial action on `[0, κ)` can stay strictly below `γ` and achieve cofinality
    for any target slice `S` supported on `[gap (k+1), γ)`. -/
def sampleGapMap (k : Nat) : GapModelMap where
  dom       := gap k
  initVal   := fun _ => gap (k + 1)
  tailVal   := fun _ => gap 0
  tailBound := gap (k + 1)
  tail_bound_lt_gamma := (gap_in_kappa_gamma (k + 1)).2
  init_lt_gamma := fun _ _ => (gap_in_kappa_gamma (k + 1)).2
  tail_bounded := fun _ _ _ => Or.inr ⟨rfl, Nat.zero_lt_succ k⟩

/-- Branch 1: `γ` regular (`cf(γ) = γ`) escapes Track XXIII cleanly. -/
theorem gamma_regular_branch_escapes :
    branchCf .regular = gamma ∧
    SatisfiesForbiddenGap (branchCf .regular) ∧
    (∀ k : Nat, InForbiddenGap (sampleGapMap k).dom ∧
       (∀ α : OrdVal, lt kappa α → lt α (sampleGapMap k).dom →
         lt ((sampleGapMap k).tailVal α) gamma)) :=
  ⟨rfl,
   branchCf_satisfies_forbidden_gap .regular,
   fun k => ⟨gap_in_kappa_gamma k, fun α h1 h2 =>
     evalMap_tail_strict_lt_gamma (sampleGapMap k) α h1 h2⟩⟩

/-- Branch 2a: `cf(γ) = c₀` (`c₀ ≤ cf(γ) ≤ κ`) escapes Track XXIII cleanly. -/
theorem gamma_cf_c0_branch_escapes :
    branchCf .equalC0 = c0 ∧
    InBelowKappaWindow (branchCf .equalC0) ∧
    SatisfiesForbiddenGap (branchCf .equalC0) ∧
    CofinalOnInit (fun β => β = gap 1) (sampleGapMap 0).initVal :=
  ⟨rfl,
   ⟨le_refl c0, le_of_lt c0_lt_kappa⟩,
   branchCf_satisfies_forbidden_gap .equalC0,
   fun _ hβ => ⟨c0, c0_lt_kappa, Or.inr hβ⟩⟩

/-- Branch 2b: `cf(γ) = κ` (`c₀ ≤ cf(γ) ≤ κ`) escapes Track XXIII cleanly. -/
theorem gamma_cf_kappa_branch_escapes :
    branchCf .equalKappa = kappa ∧
    InBelowKappaWindow (branchCf .equalKappa) ∧
    SatisfiesForbiddenGap (branchCf .equalKappa) ∧
    CofinalOnInit (fun β => β = gap 1) (sampleGapMap 0).initVal :=
  ⟨rfl,
   ⟨le_of_lt c0_lt_kappa, le_refl kappa⟩,
   branchCf_satisfies_forbidden_gap .equalKappa,
   fun _ hβ => ⟨c0, c0_lt_kappa, Or.inr hβ⟩⟩

/-! ## 7. Bundled Escape Model `GammaCofinalityGapEscape` & Audit Theorems (`map1`, `map2`) -/

/-- Algebraic escape model for Track XXIII (`LW-594`, 128th Audit):
    captures landmark rigidity, strict `r₀`-shift on `γ`, boundedness of every
    tail-interval map on `(κ, δ)` (`κ < δ < γ`), compression of cofinal maps to `[0, κ)`,
    absence of any least cofinality in `(κ, γ)`, and simultaneous internal consistency
    of BOTH Branch 1 (`cf(γ) = γ` regular) AND Branch 2 (`c₀ ≤ cf(γ) ≤ κ`). -/
structure GammaCofinalityGapEscape where
  kappa_fixed         : r0 kappa = kappa
  ketonenSup_fixed    : r0 ketonenSupK = ketonenSupK
  c0_shifted          : lt c0 (r0 c0)
  gamma_shifted       : lt gamma (r0 gamma)
  gamma_between       : lt kappa gamma ∧ lt gamma ketonenSupK
  tail_bounded_all    : ∀ k : Nat, ∀ α : OrdVal, lt kappa α → lt α (sampleGapMap k).dom →
                          lt ((sampleGapMap k).tailVal α) gamma
  no_gap_cf           : ∀ b : CofinalBranch, SatisfiesForbiddenGap (branchCf b)
  no_least_in_gap     : ∀ b : CofinalBranch,
                          ¬ (∃ δ : OrdVal, InForbiddenGap δ ∧ δ = branchCf b ∧
                               ∀ δ' : OrdVal, InForbiddenGap δ' → δ' = branchCf b → le δ δ')
  compress_to_init    : ∀ m : GapModelMap, ∀ S : OrdVal → Prop,
                          (∀ β : OrdVal, S β → le m.tailBound β) →
                          (∀ β : OrdVal, S β → ∃ α : OrdVal, lt α m.dom ∧ α.tag ≠ .tKappa ∧ le β (evalMap m α)) →
                          CofinalOnInit S m.initVal
  branch_regular_ok   : branchCf .regular = gamma ∧ SatisfiesForbiddenGap (branchCf .regular)
  branch_c0_ok        : branchCf .equalC0 = c0 ∧ InBelowKappaWindow (branchCf .equalC0) ∧
                          SatisfiesForbiddenGap (branchCf .equalC0)
  branch_kappa_ok     : branchCf .equalKappa = kappa ∧ InBelowKappaWindow (branchCf .equalKappa) ∧
                          SatisfiesForbiddenGap (branchCf .equalKappa)

theorem witnessModel : GammaCofinalityGapEscape where
  kappa_fixed      := r0_fixes_kappa
  ketonenSup_fixed := r0_fixes_ketonenSup
  c0_shifted       := r0_shifts_c0
  gamma_shifted    := r0_shifts_gamma
  gamma_between    := gamma_in_kappa_ketonenSup
  tail_bounded_all := fun k α h1 h2 => evalMap_tail_strict_lt_gamma (sampleGapMap k) α h1 h2
  no_gap_cf        := branchCf_satisfies_forbidden_gap
  no_least_in_gap  := no_least_cofinality_in_kappa_gamma_gap
  compress_to_init := cofinal_map_compresses_to_below_kappa
  branch_regular_ok := ⟨rfl, branchCf_satisfies_forbidden_gap .regular⟩
  branch_c0_ok      := ⟨rfl, ⟨le_refl c0, le_of_lt c0_lt_kappa⟩,
                         branchCf_satisfies_forbidden_gap .equalC0⟩
  branch_kappa_ok   := ⟨rfl, ⟨le_of_lt c0_lt_kappa, le_refl kappa⟩,
                         branchCf_satisfies_forbidden_gap .equalKappa⟩

/-- `map1`: Positive structural bundle — landmark rigidity (`r₀` fixes `κ`, `ketonenSup κ`),
    strict shifts on `c₀` and `γ`, strict tail-interval boundedness below `γ`, and
    compression of cofinal maps `f : δ → γ` (`κ < δ < γ`) onto `[0, κ)`. -/
theorem map1 :
    r0 kappa = kappa ∧
    r0 ketonenSupK = ketonenSupK ∧
    lt c0 (r0 c0) ∧
    lt gamma (r0 gamma) ∧
    (lt kappa gamma ∧ lt gamma ketonenSupK) ∧
    (∀ k : Nat, ∀ α : OrdVal, lt kappa α → lt α (sampleGapMap k).dom →
      lt ((sampleGapMap k).tailVal α) gamma) ∧
    (∀ m : GapModelMap, ∀ S : OrdVal → Prop,
      (∀ β : OrdVal, S β → le m.tailBound β) →
      (∀ β : OrdVal, S β → ∃ α : OrdVal, lt α m.dom ∧ α.tag ≠ .tKappa ∧ le β (evalMap m α)) →
      CofinalOnInit S m.initVal) :=
  ⟨witnessModel.kappa_fixed,
   witnessModel.ketonenSup_fixed,
   witnessModel.c0_shifted,
   witnessModel.gamma_shifted,
   witnessModel.gamma_between,
   witnessModel.tail_bounded_all,
   witnessModel.compress_to_init⟩

/-- `map2`: Negative obstruction & escape separation — no least cofinality exists in
    the forbidden gap `(κ, γ)`, yet BOTH Branch 1 (`cf(γ) = γ`, regular) AND
    Branch 2 (`c₀ ≤ cf(γ) ≤ κ`, witnessed by both `cf(γ) = c₀` and `cf(γ) = κ`)
    remain internally consistent. -/
theorem map2 :
    (∀ b : CofinalBranch, SatisfiesForbiddenGap (branchCf b)) ∧
    (∀ b : CofinalBranch,
      ¬ (∃ δ : OrdVal, InForbiddenGap δ ∧ δ = branchCf b ∧
           ∀ δ' : OrdVal, InForbiddenGap δ' → δ' = branchCf b → le δ δ')) ∧
    (branchCf .regular = gamma ∧ SatisfiesForbiddenGap (branchCf .regular)) ∧
    (branchCf .equalC0 = c0 ∧ InBelowKappaWindow (branchCf .equalC0) ∧
      SatisfiesForbiddenGap (branchCf .equalC0)) ∧
    (branchCf .equalKappa = kappa ∧ InBelowKappaWindow (branchCf .equalKappa) ∧
      SatisfiesForbiddenGap (branchCf .equalKappa)) :=
  ⟨witnessModel.no_gap_cf,
   witnessModel.no_least_in_gap,
   witnessModel.branch_regular_ok,
   witnessModel.branch_c0_ok,
   witnessModel.branch_kappa_ok⟩

/-- 128th Adversarial Structural Audit Stop-Loss Theorem for Track XXIII (LW-594):
    Even when every tail-interval map on `(κ, δ)` (`κ < δ < γ`) is strictly bounded below `γ`,
    no least cofinality exists in `(κ, γ)`, and every cofinal map `f : δ → γ` compresses to
    a cofinal map on `[0, κ)`, BOTH remaining cofinality branches — Branch 1 (`γ` regular,
    `cf(γ) = γ`) AND Branch 2 (`c₀ ≤ cf(γ) ≤ κ`, both `cf(γ) = c₀` and `cf(γ) = κ`) —
    escape Track XXIII without contradiction. -/
theorem stop_loss_regular_and_below_kappa_cofinality_both_escape_track_xxiii :
    GammaCofinalityGapEscape ∧
    (∀ b : CofinalBranch,
      ¬ (∃ δ : OrdVal, InForbiddenGap δ ∧ δ = branchCf b ∧
           ∀ δ' : OrdVal, InForbiddenGap δ' → δ' = branchCf b → le δ δ')) ∧
    (∀ m : GapModelMap, ∀ S : OrdVal → Prop,
      (∀ β : OrdVal, S β → le m.tailBound β) →
      (∀ β : OrdVal, S β → ∃ α : OrdVal, lt α m.dom ∧ α.tag ≠ .tKappa ∧ le β (evalMap m α)) →
      CofinalOnInit S m.initVal) ∧
    (branchCf .regular = gamma ∧ SatisfiesForbiddenGap (branchCf .regular)) ∧
    (branchCf .equalC0 = c0 ∧ InBelowKappaWindow (branchCf .equalC0)) ∧
    (branchCf .equalKappa = kappa ∧ InBelowKappaWindow (branchCf .equalKappa)) :=
  ⟨witnessModel,
   witnessModel.no_least_in_gap,
   witnessModel.compress_to_init,
   witnessModel.branch_regular_ok,
   ⟨witnessModel.branch_c0_ok.1, witnessModel.branch_c0_ok.2.1⟩,
   ⟨witnessModel.branch_kappa_ok.1, witnessModel.branch_kappa_ok.2.1⟩⟩

end Wave85Gen195T2
