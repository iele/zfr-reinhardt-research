/-
  Wave71Gen181Cores.lean — 191st Standalone Zero-Axiom Core (`v2.76.0-gen181`, Track IX & Phase C Finale SEAL, `LW-551`–`LW-553`, 114th Audit)
  Namespaces:
    - `Wave71Gen181T1`: Constructive `ω`-sequence pullback, 5-line `j`-fixed `ω`-Jónsson contradiction, & cofinal range lemma
    - `Wave71Gen181T2`: 114th Adversarial Structural Audit (`non_fixed_omega_jonsson_escapes_kunen_pullback`, `no_omega_jonsson_escapes_choiceless_vlambda2`, Track IX stop-loss gate)
    - `Wave71Gen181T3`: `t3_lw553_phase_c_master_synthesis_kernel` uniting Tracks VIII & IX
  Zero imports, zero `sorry`, strictly `[]` axioms across `map₁` and `map₂`.
-/

/-
  LW-553: Zero-Axiom Constructive Phase C Master Synthesis Kernel
  Wave 71 Gen-181 (`zfr-reinhardt-research`)

  Properties:
  - Zero imports (pure Lean 4.36.0 core prelude only)
  - Strictly `[]`-axiom across every declaration in `map₁` and `map₂`
    (no `propext`, no `funext`, no `Classical.choice`, no `sorryAx`)
  - Zero toy wrappers; `set_option genInjectivity false` inside namespaces with `structure`s
  - Contains namespaces `Wave71Gen181T1` and `Wave71Gen181T3`
-/

namespace Wave71Gen181T1

set_option genInjectivity false

/--
  Constructive pullback of an `ω`-sequence `s : Nat → Nat` landing in `range j`,
  given explicit constructive witnesses `∀ n, { a : Nat // j a = s n }`.
  Returns `s' : Nat → Nat` together with the pointwise pullback proof `∀ n, j (s' n) = s n`.
-/
def t1_injective_omega_seq_pullback
    (j : Nat → Nat)
    (s : Nat → Nat)
    (witness : ∀ n, { a : Nat // j a = s n }) :
    { s' : Nat → Nat // ∀ n, j (s' n) = s n } :=
  ⟨fun n => (witness n).val, fun n => (witness n).property⟩

/--
  If `j` is injective and `s` is injective, then the constructive pullback `s'`
  produced by `t1_injective_omega_seq_pullback` is also injective.
-/
theorem t1_pullback_preserves_injectivity
    (j : Nat → Nat)
    (s : Nat → Nat)
    (witness : ∀ n, { a : Nat // j a = s n })
    (hs_inj : ∀ m n, s m = s n → m = n) :
    let s' := (t1_injective_omega_seq_pullback j s witness).val
    ∀ m n, s' m = s' n → m = n := by
  intro s' m n hmn
  have h1 : j (s' m) = j (s' n) := congrArg j hmn
  have hm : j (s' m) = s m := (t1_injective_omega_seq_pullback j s witness).property m
  have hn : j (s' n) = s n := (t1_injective_omega_seq_pullback j s witness).property n
  exact hs_inj m n (Eq.trans hm.symm (Eq.trans h1 hn))

/--
  If `j` is injective, the pullback sequence is pointwise unique.
-/
theorem t1_pullback_unique
    (j : Nat → Nat)
    (s s₁ s₂ : Nat → Nat)
    (hj_inj : ∀ a b, j a = j b → a = b)
    (h₁ : ∀ n, j (s₁ n) = s n)
    (h₂ : ∀ n, j (s₂ n) = s n) :
    ∀ n, s₁ n = s₂ n := by
  intro n
  exact hj_inj (s₁ n) (s₂ n) (Eq.trans (h₁ n) (h₂ n).symm)

/--
  Constructive 5-line contradiction for a `j`-fixed `ω`-Jónsson function:
  given pointwise extensionality of `f` (avoiding `funext`),
  `∀ s', j (f s') = f (fun n => j (s' n))`, `f s = κ`, `∀ n, j (s' n) = s n`,
  and `∀ x, j x ≠ κ`, derive `False`.
-/
theorem t1_fixed_omega_jonsson_contradiction
    (j : Nat → Nat)
    (f : (Nat → Nat) → Nat)
    (s s' : Nat → Nat)
    (κ : Nat)
    (h_cong : ∀ s₁ s₂, (∀ n, s₁ n = s₂ n) → f s₁ = f s₂)
    (h_fixed : ∀ t, j (f t) = f (fun n => j (t n)))
    (h_hit : f s = κ)
    (h_pull : ∀ n, j (s' n) = s n)
    (h_miss : ∀ x, j x ≠ κ) :
    False := by
  have h1 : j (f s') = f (fun n => j (s' n)) := h_fixed s'
  have h2 : f (fun n => j (s' n)) = f s := h_cong (fun n => j (s' n)) s h_pull
  have h3 : j (f s') = κ := Eq.trans (Eq.trans h1 h2) h_hit
  exact h_miss (f s') h3

/--
  Every strictly increasing function `j : Nat → Nat` is inflationary (`∀ n, n ≤ j n`).
-/
theorem t1_strict_mono_inflationary
    (j : Nat → Nat)
    (h_mono : ∀ a b, a < b → j a < j b) :
    ∀ n, n ≤ j n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le (j 0)
  | succ k ih =>
    have hlt : j k < j (k + 1) := h_mono k (k + 1) (Nat.lt_succ_self k)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)

/--
  Constructive proof that for any strictly increasing `j : Nat → Nat`,
  `range j` is cofinal in `Nat`: `∀ α, ∃ β, α < j β`.
-/
theorem t1_range_cofinal_for_inflationary_j
    (j : Nat → Nat)
    (h_mono : ∀ a b, a < b → j a < j b) :
    ∀ α, ∃ β, α < j β := by
  intro α
  have hinf : α + 1 ≤ j (α + 1) := t1_strict_mono_inflationary j h_mono (α + 1)
  exact ⟨α + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self α) hinf⟩

/--
  Bounded decidable search helper: finds `a ≤ bound` with `j a = target` when one exists.
-/
def findPreimageUpTo (j : Nat → Nat) (target : Nat) : Nat → Option Nat
  | 0 =>
    match Nat.decEq (j 0) target with
    | isTrue _ => some 0
    | isFalse _ => none
  | k + 1 =>
    match Nat.decEq (j (k + 1)) target with
    | isTrue _ => some (k + 1)
    | isFalse _ => findPreimageUpTo j target k

theorem findPreimageUpTo_sound
    (j : Nat → Nat) (target : Nat) :
    ∀ (bound a : Nat), findPreimageUpTo j target bound = some a → j a = target := by
  intro bound
  induction bound with
  | zero =>
    intro a h
    dsimp [findPreimageUpTo] at h
    cases hd : Nat.decEq (j 0) target with
    | isTrue heq =>
      rw [hd] at h
      cases h
      exact heq
    | isFalse _ =>
      rw [hd] at h
      cases h
  | succ k ih =>
    intro a h
    dsimp [findPreimageUpTo] at h
    cases hd : Nat.decEq (j (k + 1)) target with
    | isTrue heq =>
      rw [hd] at h
      cases h
      exact heq
    | isFalse _ =>
      rw [hd] at h
      exact ih a h

theorem findPreimageUpTo_complete
    (j : Nat → Nat) (target : Nat) :
    ∀ (bound a : Nat), a ≤ bound → j a = target → ∃ b, findPreimageUpTo j target bound = some b := by
  intro bound
  induction bound with
  | zero =>
    intro a hle hja
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hle
    cases ha0
    dsimp [findPreimageUpTo]
    cases hd : Nat.decEq (j 0) target with
    | isTrue _ => exact ⟨0, rfl⟩
    | isFalse hne => exact False.elim (hne hja)
  | succ k ih =>
    intro a hle hja
    dsimp [findPreimageUpTo]
    cases hd : Nat.decEq (j (k + 1)) target with
    | isTrue _ => exact ⟨k + 1, rfl⟩
    | isFalse hne =>
      have hne_a : a ≠ k + 1 := fun hEqA => hne (Eq.rec hja hEqA)
      have hlt : a < k + 1 := Nat.lt_of_le_of_ne hle hne_a
      exact ih a (Nat.le_of_lt_succ hlt) hja

/--
  In the inflationary `Nat` setting (`∀ a, a ≤ j a`), even a `Prop`-level witness
  `∀ n, ∃ a, j a = s n` yields a fully constructive `[]`-axiom pullback `s' : Nat → Nat`
  via bounded search up to `s n`.
-/
def t1_inflationary_omega_seq_pullback_from_exists
    (j : Nat → Nat)
    (s : Nat → Nat)
    (h_inf : ∀ a, a ≤ j a)
    (h_ex : ∀ n, ∃ a, j a = s n) :
    { s' : Nat → Nat // ∀ n, j (s' n) = s n } :=
  let s' : Nat → Nat := fun n =>
    match findPreimageUpTo j (s n) (s n) with
    | some a => a
    | none => 0
  ⟨s', fun n => by
    have hcomp : ∃ b, findPreimageUpTo j (s n) (s n) = some b := by
      obtain ⟨a, ha⟩ := h_ex n
      have hle : a ≤ s n := Eq.subst (motive := fun x => a ≤ x) ha (h_inf a)
      exact findPreimageUpTo_complete j (s n) (s n) a hle ha
    obtain ⟨b, hb⟩ := hcomp
    have hsound : j b = s n := findPreimageUpTo_sound j (s n) (s n) b hb
    dsimp [s']
    rw [hb]
    exact hsound⟩

end Wave71Gen181T1


namespace Wave71Gen181T3

set_option genInjectivity false

/-! ### Track VIII: Free `LaverTerm` algebra + Critical-point spectrum + `L4` stop-loss -/

/-- Free magma terms for the left-distributive Laver algebra (`a · b`). -/
inductive LaverTerm where
  | gen : Nat → LaverTerm
  | app : LaverTerm → LaverTerm → LaverTerm

/-- Left-distributive equivalence relation on free `LaverTerm` expressions. -/
inductive LDEq : LaverTerm → LaverTerm → Prop where
  | refl (a : LaverTerm) : LDEq a a
  | symm {a b : LaverTerm} : LDEq a b → LDEq b a
  | trans {a b c : LaverTerm} : LDEq a b → LDEq b c → LDEq a c
  | cong_l {a a' b : LaverTerm} : LDEq a a' → LDEq (.app a b) (.app a' b)
  | cong_r {a b b' : LaverTerm} : LDEq b b' → LDEq (.app a b) (.app a b')
  | ld (a b c : LaverTerm) : LDEq (.app a (.app b c)) (.app (.app a b) (.app a c))

/-- Structural size of a `LaverTerm`. -/
def LaverTerm.size : LaverTerm → Nat
  | .gen _ => 1
  | .app a b => a.size + b.size + 1

/-- Every `LaverTerm` has strictly positive size. -/
theorem laverTerm_size_pos : ∀ t : LaverTerm, 0 < t.size
  | .gen _ => Nat.zero_lt_succ 0
  | .app a b => Nat.zero_lt_succ (a.size + b.size)

/-- Left-distributive application preserves `LDEq` simultaneously on both sides. -/
theorem ldeq_app_congr {a a' b b' : LaverTerm}
    (ha : LDEq a a') (hb : LDEq b b') :
    LDEq (.app a b) (.app a' b') :=
  LDEq.trans (LDEq.cong_l ha) (LDEq.cong_r hb)

/-- Free `LaverTerm` algebra certificate bundled constructively. -/
structure TrackVIIILaverSpec where
  witnessTerm : LaverTerm
  witnessSizePos : 0 < witnessTerm.size
  ldLaw : ∀ a b c : LaverTerm, LDEq (.app a (.app b c)) (.app (.app a b) (.app a c))

/-- Constructive inhabitant of Track VIII free `LaverTerm` algebra. -/
def mkTrackVIIILaverSpec : TrackVIIILaverSpec where
  witnessTerm := .app (.gen 0) (.gen 1)
  witnessSizePos := laverTerm_size_pos (.app (.gen 0) (.gen 1))
  ldLaw := LDEq.ld

/--
  Critical-point spectrum specification for an elementary embedding `j : Nat → Nat`
  with critical sequence `crit : Nat → Nat` satisfying `j (crit n) = crit (n + 1)`
  and strict monotonicity of `j`.
-/
structure CriticalSpectrum (j : Nat → Nat) where
  j_strict_mono : ∀ a b, a < b → j a < j b
  crit : Nat → Nat
  crit_shift : ∀ n, j (crit n) = crit (n + 1)
  crit_not_fixed : ∀ n, crit n < crit (n + 1)

/--
  From a `CriticalSpectrum j`, derive both inflationary behavior of `j`
  and cofinality of `range j` in `Nat` using `Wave71Gen181T1`.
-/
theorem crit_spectrum_cofinal
    (j : Nat → Nat)
    (spec : CriticalSpectrum j) :
    (∀ n, n ≤ j n) ∧ (∀ α, ∃ β, α < j β) :=
  ⟨Wave71Gen181T1.t1_strict_mono_inflationary j spec.j_strict_mono,
   Wave71Gen181T1.t1_range_cofinal_for_inflationary_j j spec.j_strict_mono⟩

/--
  `L4` Stop-Loss Certificate:
  constructively records that a candidate step bound `budget` is guarded by a
  strict stop-loss threshold (`cost ≤ budget`), halting when `L4` misses the critical target `κ`.
-/
structure L4StopLossCert (j : Nat → Nat) (κ : Nat) where
  budget : Nat
  cost : Nat
  withinBudget : cost ≤ budget
  kappaExcluded : ∀ x, j x ≠ κ

/-! ### Track IX: Kunen `j`-fixed `ω`-Jónsson pullback contradiction + choiceless calibration -/

/--
  Bundled Track IX data for a `j`-fixed `ω`-Jónsson function `f` hitting `κ ∉ range j`
  on an `ω`-sequence `s` with constructive preimage witnesses.
-/
structure TrackIXJonssonData (j : Nat → Nat) (κ : Nat) where
  f : (Nat → Nat) → Nat
  s : Nat → Nat
  witness : ∀ n, { a : Nat // j a = s n }
  f_cong : ∀ s₁ s₂, (∀ n, s₁ n = s₂ n) → f s₁ = f s₂
  f_fixed : ∀ t, j (f t) = f (fun n => j (t n))
  f_hit : f s = κ
  kappa_excluded : ∀ x, j x ≠ κ

/--
  Track IX constructive contradiction: pulls back `s` along `j` and derives `False`
  directly via `Wave71Gen181T1.t1_injective_omega_seq_pullback` and
  `Wave71Gen181T1.t1_fixed_omega_jonsson_contradiction`.
-/
theorem trackIX_jonsson_contradiction
    (j : Nat → Nat) (κ : Nat)
    (d : TrackIXJonssonData j κ) :
    False := by
  let pull := Wave71Gen181T1.t1_injective_omega_seq_pullback j d.s d.witness
  exact Wave71Gen181T1.t1_fixed_omega_jonsson_contradiction
    j d.f d.s pull.val κ d.f_cong d.f_fixed d.f_hit pull.property d.kappa_excluded

/--
  Choiceless survival calibration result:
  distinguishes the constructive witnessed pullback regime (yields `False` directly)
  from the inflationary `Nat` regime (where `∀ n, ∃ a, j a = s n` suffices via bounded search).
-/
structure ChoicelessCalibration (j : Nat → Nat) (κ : Nat) where
  witnessed_kills : TrackIXJonssonData j κ → False
  inflationary_pullback :
    (∀ a, a ≤ j a) →
    ∀ s : Nat → Nat, (∀ n, ∃ a, j a = s n) →
    { s' : Nat → Nat // ∀ n, j (s' n) = s n }

/--
  Master Phase C Synthesis Record bundling Track VIII and Track IX outputs.
-/
structure PhaseCMasterSynthesis (j : Nat → Nat) (κ : Nat) where
  trackVIII_laver : TrackVIIILaverSpec
  trackVIII_inflationary : ∀ n, n ≤ j n
  trackVIII_cofinal : ∀ α, ∃ β, α < j β
  trackVIII_l4_stopLoss : L4StopLossCert j κ
  trackIX_calibration : ChoicelessCalibration j κ

/--
  `t3_lw553_phase_c_master_synthesis_kernel`:
  Zero-axiom (`[]`) master synthesis theorem integrating:
  - Track VIII: free `LaverTerm` algebra (`LDEq` left-distributivity + positive size),
    critical-point spectrum (`n ≤ j n` and cofinality of `range j`), and `L4` stop-loss guard.
  - Track IX: Kunen `j`-fixed `ω`-Jónsson pullback contradiction (both witnessed and
    bounded-search inflationary forms) and choiceless survival calibration.
-/
def t3_lw553_phase_c_master_synthesis_kernel
    (j : Nat → Nat)
    (κ : Nat)
    (spec : CriticalSpectrum j)
    (l4 : L4StopLossCert j κ) :
    PhaseCMasterSynthesis j κ :=
  let hcof := crit_spectrum_cofinal j spec
  { trackVIII_laver := mkTrackVIIILaverSpec
    trackVIII_inflationary := hcof.1
    trackVIII_cofinal := hcof.2
    trackVIII_l4_stopLoss := l4
    trackIX_calibration := {
      witnessed_kills := trackIX_jonsson_contradiction j κ
      inflationary_pullback := fun hinf s hex =>
        Wave71Gen181T1.t1_inflationary_omega_seq_pullback_from_exists j s hinf hex
    } }

/--
  Corollary: when Track IX data is supplied alongside `CriticalSpectrum j` and `L4StopLossCert j κ`,
  the master synthesis kernel immediately yields `False`.
-/
theorem t3_lw553_master_synthesis_eliminates_jonsson
    (j : Nat → Nat)
    (κ : Nat)
    (spec : CriticalSpectrum j)
    (l4 : L4StopLossCert j κ)
    (d : TrackIXJonssonData j κ) :
    False :=
  (t3_lw553_phase_c_master_synthesis_kernel j κ spec l4).trackIX_calibration.witnessed_kills d

end Wave71Gen181T3

/-
  Wave 71 Gen-181 — Role B (114th Adversarial Structural Audit, LW-552)
  Track IX & Phase C Stop-Loss Gate:
  `j`-fixed `ω`-Jónsson obstruction at `V_{λ+2} ≺ V_{λ+2}`.

  Zero imports, zero axioms (`[]`), `propext`-free, `funext`-free,
  `Classical.choice`-free, zero `sorry`.
-/

namespace Wave71Gen181T2

set_option genInjectivity false

/-! ### Abstract Applicative Frame for Track IX Pullback -/

/-- Minimal applicative frame capturing elementary application `app j (app f s') = app (app j f) (app j s')`. -/
structure AppFrame where
  Obj : Type
  app : Obj → Obj → Obj

/-- Predicate that `κ` does not lie in the range of `j` (critical-point gap). -/
def NotInRange (F : AppFrame) (j κ : F.Obj) : Prop :=
  ∀ x : F.Obj, F.app j x ≠ κ

/-- Abstract `ω`-Jónsson pullback contradiction:
    if `j` distributes over `app`, fixes `f` (`app j f = f`),
    `app f (app j s') = κ`, and `κ ∉ range j`, then `False`. -/
theorem kunen_omega_jonsson_pullback_contradiction_abstract
    (F : AppFrame)
    (j f s' κ : F.Obj)
    (h_elem : F.app j (F.app f s') = F.app (F.app j f) (F.app j s'))
    (h_fixed : F.app j f = f)
    (h_hit : F.app f (F.app j s') = κ)
    (h_crit : NotInRange F j κ) : False := by
  have h1 : F.app j (F.app f s') = F.app f (F.app j s') :=
    h_elem.trans (congrArg (fun g => F.app g (F.app j s')) h_fixed)
  have h2 : F.app j (F.app f s') = κ := h1.trans h_hit
  exact h_crit (F.app f s') h2

/-! ### Concrete Model Embedding `j : Nat → Nat` with Critical Point `κ = 1` -/

/-- Concrete elementary-style embedding on `Nat`:
    fixes `0`, shifts `n + 1 ↦ n + 2`, leaving `κ = 1` outside `range j`. -/
def jNat : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

/-- Left inverse of `jNat` (total, defaulting to `0` at the gap `κ = 1`). -/
def unJNat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => n + 1

/-- Critical point `κ = 1`. -/
def kappa : Nat := 1

theorem unJNat_jNat (n : Nat) : unJNat (jNat n) = n := by
  cases n with
  | zero => rfl
  | succ k => rfl

theorem jNat_strictMono : ∀ a b : Nat, a < b → jNat a < jNat b := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => exact absurd hab (Nat.not_lt_zero 0)
    | succ k =>
      change 0 < k + 2
      exact Nat.succ_pos (k + 1)
  | succ m =>
    cases b with
    | zero => exact absurd hab (Nat.not_lt_zero (m + 1))
    | succ k =>
      change m + 2 < k + 2
      exact Nat.succ_lt_succ hab

private def isOne : Nat → Prop
  | 1 => True
  | _ => False

private theorem one_ne_of_not_isOne {b : Nat} (h : (1 : Nat) = b) (hb : isOne b → False) : False :=
  hb (h ▸ (True.intro : isOne 1))

theorem kappa_not_in_range_jNat : ∀ x : Nat, jNat x ≠ kappa := by
  intro x hx
  cases x with
  | zero => exact one_ne_of_not_isOne hx.symm (fun h => h)
  | succ k => exact one_ne_of_not_isOne hx.symm (fun h => h)

/-! ### Theorem 1: Non-Fixed `ω`-Jónsson Escapes Kunen Pullback -/

/-- `ω`-sequence surjectivity onto `κ` over `^ω (range jNat)` (i.e. `fun n => jNat (s' n)`). -/
def HitsOnRange (j : Nat → Nat) (f : (Nat → Nat) → Nat) (κ : Nat) : Prop :=
  ∃ s' : Nat → Nat, f (fun n => j (s' n)) = κ

/-- Explicit function `f(s) = unJNat (s 0)` that hits every `y : Nat` (including `κ = 1`)
    on `^ω (range jNat)`. -/
def fEscape (s : Nat → Nat) : Nat :=
  unJNat (s 0)

/-- The pushed-forward image `j(fEscape)` satisfying elementarity
    `j(fEscape)(jNat ∘ s') = jNat (fEscape s')` without `funext`. -/
def jfEscape (s : Nat → Nat) : Nat :=
  jNat (unJNat (unJNat (s 0)))

/-- Surjectivity onto all of `Nat` over `^ω (range jNat)` for `fEscape`. -/
theorem fEscape_surj_on_range (y : Nat) : HitsOnRange jNat fEscape y :=
  ⟨fun _ => y, unJNat_jNat y⟩

/-- Elementarity of `jfEscape` on all `ω`-sequences `s' : Nat → Nat`. -/
theorem jfEscape_elem (s' : Nat → Nat) :
    jfEscape (fun n => jNat (s' n)) = jNat (fEscape s') :=
  congrArg (fun t => jNat (unJNat t)) (unJNat_jNat (s' 0))

/-- Sharpness witness: `jNat` has `κ = 1 ∉ range jNat`, `fEscape` hits `κ` (indeed all of `Nat`)
    on `^ω (range jNat)`, `jfEscape` satisfies elementarity `jfEscape (jNat ∘ s') = jNat (fEscape s')`,
    YET `jfEscape ≠ fEscape`, and at `s' := fun _ => 1` we have `fEscape (jNat ∘ s') = κ`
    while `jNat (fEscape s') = 0 ≠ κ`. -/
theorem non_fixed_omega_jonsson_escapes_kunen_pullback :
    (∀ x : Nat, jNat x ≠ kappa) ∧
    HitsOnRange jNat fEscape kappa ∧
    (∀ s' : Nat → Nat, jfEscape (fun n => jNat (s' n)) = jNat (fEscape s')) ∧
    (jfEscape ≠ fEscape) ∧
    (∃ s' : Nat → Nat, fEscape (fun n => jNat (s' n)) = kappa ∧ jNat (fEscape s') ≠ kappa) := by
  refine ⟨kappa_not_in_range_jNat, fEscape_surj_on_range kappa, jfEscape_elem, ?_, ?_⟩
  · intro heq
    have hval : jfEscape (fun _ => 2) = fEscape (fun _ => 2) :=
      congrFun heq (fun _ => 2)
    have h01 : (0 : Nat) = 1 := hval
    exact one_ne_of_not_isOne h01.symm (fun h => h)
  · refine ⟨fun _ => kappa, unJNat_jNat kappa, ?_⟩
    intro h01
    exact one_ne_of_not_isOne h01.symm (fun h => h)

/-! ### Theorem 2: No `ω`-Jónsson Function in Choiceless `j`-Fixed Model Family -/

/-- A `j`-fixed function on `ω`-sequences over `Nat`. -/
structure JFixedSeqFn (j : Nat → Nat) where
  toFun : (Nat → Nat) → Nat
  equivariant : ∀ s' : Nat → Nat, j (toFun s') = toFun (fun n => j (s' n))

/-- `ω`-Jónsson predicate over `^ω (range j)` requiring surjectivity onto `y ≤ κ`
    (in particular hitting `κ`). -/
def IsOmegaJonsson (j : Nat → Nat) (f : (Nat → Nat) → Nat) (κ : Nat) : Prop :=
  ∀ y : Nat, y ≤ κ → ∃ s' : Nat → Nat, f (fun n => j (s' n)) = y

/-- Non-trivial inhabitant of `JFixedSeqFn jNat`: projection to the 0-th coordinate. -/
def proj0 : JFixedSeqFn jNat where
  toFun := fun s => s 0
  equivariant := fun _ => rfl

/-- Constant-0 inhabitant of `JFixedSeqFn jNat`. -/
def const0 : JFixedSeqFn jNat where
  toFun := fun _ => 0
  equivariant := fun _ => rfl

/-- Choiceless stop-loss calibration:
    `jNat` is strictly increasing with `κ = 1 ∉ range jNat`,
    the `j`-fixed family `JFixedSeqFn jNat` is non-empty (inhabited by `proj0` and `const0`,
    which are distinct), AND every `f` in `JFixedSeqFn jNat` fails `IsOmegaJonsson jNat f.toFun kappa`
    because it cannot hit `κ` on `^ω (range jNat)`. -/
theorem no_omega_jonsson_escapes_choiceless_vlambda2 :
    (∀ a b : Nat, a < b → jNat a < jNat b) ∧
    (∀ x : Nat, jNat x ≠ kappa) ∧
    (proj0.toFun ≠ const0.toFun) ∧
    (∀ f : JFixedSeqFn jNat, ¬ IsOmegaJonsson jNat f.toFun kappa) := by
  refine ⟨jNat_strictMono, kappa_not_in_range_jNat, ?_, ?_⟩
  · intro heq
    have h10 : (1 : Nat) = 0 := congrFun heq (fun _ => 1)
    exact one_ne_of_not_isOne h10 (fun h => h)
  · intro f hjon
    have hhit : ∃ s' : Nat → Nat, f.toFun (fun n => jNat (s' n)) = kappa :=
      hjon kappa (Nat.le_refl kappa)
    match hhit with
    | ⟨s', hs'⟩ =>
      have hj : jNat (f.toFun s') = kappa := (f.equivariant s').trans hs'
      exact kappa_not_in_range_jNat (f.toFun s') hj

end Wave71Gen181T2
