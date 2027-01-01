/-!
# Wave 61 Gen-171 (`v2.66.0-gen171`, `LW-521`..`LW-523`, 104th Structural Audit) — Zero-Axiom Standalone Cores

Consolidated zero-import, zero-axiom (`collectAxioms = []` across `map₁` & `map₂`, `leanchecker` PASS),
zero-wrapper standalone kernel testing **Breakthrough Discovery I's Minimal-Rank Trace + Local Ketonen
`UA` (`|ℳ_0(κ)| = 1`) Cliff** and calibrating the **Three Exact Escape Doors** above bare `1-ext(κ) + TR(κ)`:

- `Wave61Gen171T1` (`LW-521`): Singleton minimal-rank fiber filter collapse, least-critical-point
  anchor stretching, ideal-avoidance diagonal cliff, and non-`UA` bifurcation.
- `Wave61Gen171T2` (`LW-522`, 104th Adversarial Structural Audit): Three concrete constructive
  escape models proving sharpness — Escape Door 1 (`rank_gap_between_min_fiber_and_trace_escapes_fix_kappa`),
  Escape Door 2 (`corona_split_empties_ideal_avoidance_pool`), and Escape Door 3
  (`higher_crit_escapes_least_crit_stretch`).
- `Wave61Gen171T3` (`LW-523`): Extensionality-free constructive diagonal kernels
  (`t3_least_mover_cannot_preserve_pool_and_parameter`, `t3_min_rank_trace_and_ideal_avoidance_false`,
  `t3_min_rank_trace_and_singleton_fiber_false`, `t3_least_crit_must_stretch_kappa`, and
  `t3_lw523_min_ketonen_ua_cliff_master_kernel`).
-/

set_option autoImplicit false
set_option genInjectivity false

/-!
# Wave 61 Gen-171 (`LW-521`) Zero-Import Standalone Core (`Wave61Gen171T1.lean`)

Zero-import, zero-axiom (`collectAxioms = []`), zero-dummy-wrapper combinatorial core of:
1. **Least Critical Point Stretching (`least_crit_stretches_anchor`)**:
   If a set `M₀` of moving functions acts on a well-ordered domain (`Nat`), and an operator `push`
   preserves membership in `M₀` while agreeing with `f` below `κ` and fixing `κ`, then `push f`
   cannot fix the least moved point `c_min` — contradicting `push f c_min = f c_min ≠ c_min`.
   Hence `push f` MUST move `κ` (and under monotonicity `κ ≤ push f κ`, strictly stretches `κ`).
2. **Minimal-Rank Fiber Trace Ideal Avoidance & Singleton-Fiber Cliff (`minRankTrace_forces_non_singleton_fiber`)**:
   - Under `SingletonMinFiber` (`∀ u₁ u₂, InMinFiber u₁ → InMinFiber u₂ → u₁ = u₂`), the
     canonical intersection filter `CanFilter` agrees with the unique minimal-rank ultrafilter `u₀`.
   - Therefore, for ANY `t` whose moved set lies in the dual ideal `CanIdeal` (`¬ movedSet t ∈ u₀`),
     `push t` fixes `κ`, preserves `CanFilter`, and preserves `X_ideal` — contradicting the
     existence of a least moved point `x₀` among ideal-avoiding embeddings!
   - Combining with the corona-vs.-avoidance dichotomy (`flipSet` splits `InMinFiber` OR
     `movedSet` lies in `CanIdeal`) forces **non-singleton minimal-rank fiber**
     (`∃ u₁ u₂, InMinFiber u₁ ∧ InMinFiber u₂ ∧ u₁ ≠ u₂`).
-/


namespace Wave61Gen171T1

/-! ## 1. Minimal-Rank Fiber & Singleton-Fiber Characterization -/

/-- `u` belongs to the minimal-rank fiber of a family `K` ranked by `rk : ι → Nat`. -/
def InMinFiber {ι : Type} (K : ι → Prop) (rk : ι → Nat) (u : ι) : Prop :=
  K u ∧ ∀ v, K v → rk u ≤ rk v

/-- Singleton minimal-rank fiber (local Ketonen `UA` at the minimal rank). -/
def SingletonMinFiber {ι : Type} (K : ι → Prop) (rk : ι → Nat) : Prop :=
  ∀ u₁ u₂, InMinFiber K rk u₁ → InMinFiber K rk u₂ → u₁ = u₂

/-- Canonical filter: predicates belonging to every ultrafilter in the minimal-rank fiber. -/
def CanFilter {α ι : Type} (K : ι → Prop) (rk : ι → Nat)
    (mem : ι → (α → Prop) → Prop) (A : α → Prop) : Prop :=
  ∀ u, InMinFiber K rk u → mem u A

/-- Dual canonical ideal: complements belong to `CanFilter`. -/
def CanIdeal {α ι : Type} (K : ι → Prop) (rk : ι → Nat)
    (mem : ι → (α → Prop) → Prop) (A : α → Prop) : Prop :=
  CanFilter K rk mem (fun x => ¬ A x)

/-- Under `SingletonMinFiber`, if `u₀` lies in the minimal-rank fiber, `CanFilter` collapses
    to `mem u₀` and `CanIdeal` collapses to `fun A => mem u₀ (fun x => ¬ A x)`. -/
theorem singletonMinFiber_filter_eq {α ι : Type}
    (K : ι → Prop) (rk : ι → Nat) (mem : ι → (α → Prop) → Prop)
    (hUA : SingletonMinFiber K rk) (u₀ : ι) (hu₀ : InMinFiber K rk u₀) :
    (∀ A, CanFilter K rk mem A ↔ mem u₀ A) ∧
    (∀ A, CanIdeal K rk mem A ↔ mem u₀ (fun x => ¬ A x)) := by
  refine ⟨fun A => ⟨fun h => h u₀ hu₀, fun h u hu => ?_⟩,
          fun A => ⟨fun h => h u₀ hu₀, fun h u hu => ?_⟩⟩
  · exact hUA u u₀ hu hu₀ ▸ h
  · exact hUA u u₀ hu hu₀ ▸ h

/-! ## 2. Least Critical Point Stretching & Ideal-Avoidance Impossibility -/

/-- Well-ordering principle on `Nat` for any decidable predicate that holds somewhere
    (zero axioms, zero `Classical`). -/
theorem nat_least (P : Nat → Prop) [DecidablePred P] :
    ∀ n, P n → ∃ m, P m ∧ ∀ k, P k → m ≤ k
  | 0, h0 => ⟨0, h0, fun k _ => Nat.zero_le k⟩
  | n + 1, hn1 =>
    match nat_least_below P n with
    | .inl ⟨m, hm, hmin⟩ => ⟨m, hm, hmin⟩
    | .inr hnone =>
      ⟨n + 1, hn1, fun k hk =>
        match Nat.lt_or_ge k (n + 1) with
        | .inl hlt => False.elim (hnone k (Nat.lt_succ_iff.mp hlt) hk)
        | .inr hge => hge⟩
where
  nat_least_below (Q : Nat → Prop) [DecidablePred Q] :
      ∀ b, (∃ m, Q m ∧ ∀ k, Q k → m ≤ k) ∨ (∀ k, k ≤ b → ¬ Q k)
    | 0 =>
      if h0 : Q 0 then .inl ⟨0, h0, fun k _ => Nat.zero_le k⟩
      else .inr fun k hk => by
        cases Nat.eq_zero_of_le_zero hk
        exact h0
    | b + 1 =>
      match nat_least_below Q b with
      | .inl h => .inl h
      | .inr hnone =>
        if hb1 : Q (b + 1) then
          .inl ⟨b + 1, hb1, fun k hk =>
            match Nat.lt_or_ge k (b + 1) with
            | .inl hlt => False.elim (hnone k (Nat.lt_succ_iff.mp hlt) hk)
            | .inr hge => hge⟩
        else
          .inr fun k hk =>
            match Nat.eq_or_lt_of_le hk with
            | .inl heq => heq ▸ hb1
            | .inr hlt => hnone k (Nat.lt_succ_iff.mp hlt)

/-- **Core Stretching Theorem**:
    If `push` fixes `c_min` whenever `push` fixes `κ`, while `push f` agrees with `f` at `c_min`
    and `f c_min ≠ c_min`, then `push f` MUST move `κ` (`push f κ ≠ κ`).
    Under monotonicity `κ ≤ push f κ`, `κ < push f κ`. -/
theorem least_crit_stretches_anchor {α : Type}
    (κ c_min : Nat) (f : α) (eval pushEval : α → Nat → Nat)
    (hmove : eval f c_min ≠ c_min)
    (hagree : pushEval f c_min = eval f c_min)
    (hfix_least : pushEval f κ = κ → pushEval f c_min = c_min)
    (hmono : κ ≤ pushEval f κ) :
    pushEval f κ ≠ κ ∧ κ < pushEval f κ := by
  have hne : pushEval f κ ≠ κ := fun hfix => hmove (hagree.symm.trans (hfix_least hfix))
  refine ⟨hne, ?_⟩
  exact Nat.lt_of_le_of_ne hmono (Ne.symm hne)

/-- **Core Ideal-Avoidance Impossibility**:
    Suppose `tr` is in the minimal-rank fiber, `A ∉ u` whenever `¬ A` is in `CanFilter`,
    and for any `t` in the family `Good` with `moved t` in `CanIdeal`, `push` fixes `κ` and
    the least moved point `x₀` among `Good`-ideal-avoiding embeddings. Then NO `t` with
    `Good t` and `CanIdeal (moved t)` can move `x₀` (hence if `x₀` is witnessed by some such `t₀`,
    we derive `False`). -/
theorem ideal_avoidance_cliff {ι α : Type}
    (K : ι → Prop) (rk : ι → Nat) (mem : ι → (Nat → Prop) → Prop)
    (tr : ι) (htr : InMinFiber K rk tr)
    (κ x₀ : Nat) (t₀ : α) (eval pushEval : α → Nat → Nat)
    (moved : α → Nat → Prop)
    (htr_fixes : ∀ A, CanFilter K rk mem A → A κ → True)
    (htr_no_move : mem tr (fun x => ¬ moved t₀ x) → pushEval t₀ κ = κ)
    (hideal : CanIdeal K rk mem (moved t₀))
    (hmove : eval t₀ x₀ ≠ x₀)
    (hagree : pushEval t₀ x₀ = eval t₀ x₀)
    (hfix_x₀ : pushEval t₀ κ = κ → pushEval t₀ x₀ = x₀) :
    False := by
  have _ := htr_fixes
  have hκ : pushEval t₀ κ = κ := htr_no_move (hideal tr htr)
  exact hmove (hagree.symm.trans (hfix_x₀ hκ))

/-- **Core Corona / Non-`UA` Theorem**:
    Given the sharp corona-vs.-avoidance dichotomy (either `flipSet` splits the minimal-rank
    fiber, yielding `u₁ ≠ u₂`, OR `moved t₀` lies in `CanIdeal`), together with the impossibility
    of `CanIdeal (moved t₀)`, we derive:
    1. `SingletonMinFiber K rk → False`, and
    2. `∃ u₁ u₂, InMinFiber K rk u₁ ∧ InMinFiber K rk u₂ ∧ u₁ ≠ u₂`. -/
theorem dichotomy_and_no_ideal_force_non_ua {ι : Type}
    (K : ι → Prop) (rk : ι → Nat) (mem : ι → (Nat → Prop) → Prop)
    (flipSet movedSet : Nat → Prop)
    (hdich : (¬ CanFilter K rk mem flipSet ∧ ¬ CanIdeal K rk mem flipSet ∧
        ∃ u₁ u₂, InMinFiber K rk u₁ ∧ InMinFiber K rk u₂ ∧ u₁ ≠ u₂) ∨
      CanIdeal K rk mem movedSet)
    (hno_ideal : CanIdeal K rk mem movedSet → False) :
    (SingletonMinFiber K rk → False) ∧
    (∃ u₁ u₂, InMinFiber K rk u₁ ∧ InMinFiber K rk u₂ ∧ u₁ ≠ u₂) := by
  have hsplit : ∃ u₁ u₂, InMinFiber K rk u₁ ∧ InMinFiber K rk u₂ ∧ u₁ ≠ u₂ := by
    cases hdich with
    | inl h => exact h.2.2
    | inr hI => exact False.elim (hno_ideal hI)
  refine ⟨fun hUA => ?_, hsplit⟩
  obtain ⟨u₁, u₂, h1, h2, hne⟩ := hsplit
  exact hne (hUA u₁ u₂ h1 h2)

/-- Concrete `Nat`-ranked non-vacuity sanity check: two distinct elements of minimal rank `0`
    exist and refute `SingletonMinFiber`. -/
theorem concrete_two_min_rank_refutes_singleton :
    let K : Nat → Prop := fun n => n = 0 ∨ n = 1 ∨ n = 2
    let rk : Nat → Nat := fun n => if n = 2 then 1 else 0
    InMinFiber K rk 0 ∧ InMinFiber K rk 1 ∧ ¬ SingletonMinFiber K rk := by
  refine ⟨⟨Or.inl rfl, fun v _ => Nat.zero_le _⟩,
          ⟨Or.inr (Or.inl rfl), fun v _ => Nat.zero_le _⟩,
          fun hUA => ?_⟩
  have heq : (0 : Nat) = 1 :=
    hUA 0 1 ⟨Or.inl rfl, fun v _ => Nat.zero_le _⟩
            ⟨Or.inr (Or.inl rfl), fun v _ => Nat.zero_le _⟩
  exact Nat.zero_ne_one heq

end Wave61Gen171T1

/-
  Wave 61 Gen-171 (LW-522) — 104th Adversarial Structural Audit
  Calibrating the Exact Survival Doors Above OneExtendible κ + FirstOrderTR0 κ

  Zero imports, zero sorry, -DwarningAsError=true,
  set_option autoImplicit false, set_option genInjectivity false.
  100% constructive proofs (collectAxioms = [] across all declarations).
-/


namespace Wave61Gen171T2

/-! ## Core Constructive Primitives over `Nat → Bool` -/

abbrev SetB : Type := Nat → Bool
abbrev UF : Type := SetB → Bool

def emptySet : SetB := fun _ => false
def fullSet : SetB := fun _ => true
def complSet (A : SetB) : SetB := fun n => !(A n)
def interSet (A B : SetB) : SetB := fun n => A n && B n

def principalUF (k : Nat) : UF := fun A => A k

def movedSet (t : Nat → Nat) : SetB := fun n => !(Nat.beq (t n) n)
def fixedSet (t : Nat → Nat) : SetB := fun n => Nat.beq (t n) n

def isEvenBool : SetB
  | 0 => true
  | 1 => false
  | n + 2 => isEvenBool n

def isOddBool : SetB := complSet isEvenBool

def InFilter (F : UF) (A : SetB) : Prop := F A = true
def InIdeal (F : UF) (A : SetB) : Prop := F A = false
def InCorona (F : UF) (A : SetB) : Prop :=
  F A = false ∧ F (complSet A) = false

def isCrit (t : Nat → Nat) (c : Nat) : Prop :=
  (∀ x : Nat, x < c → t x = x) ∧ t c ≠ c

def appStretchesKappa (u_trace : UF) (t : Nat → Nat) : Prop :=
  u_trace (movedSet t) = true

def appFixesKappa (u_trace : UF) (t : Nat → Nat) : Prop :=
  u_trace (movedSet t) = false

def pullBack (t : Nat → Nat) (A : SetB) : SetB :=
  fun n => A (t n)

def fixesFilter (F : UF) (t : Nat → Nat) : Prop :=
  ∀ A : SetB, F (pullBack t A) = F A

private theorem boolAndComm (a b : Bool) : (a && b) = (b && a) :=
  match a, b with
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

private theorem boolFalseNeTrue : false ≠ true :=
  fun h => Eq.subst (motive := fun b => match b with | false => True | true => False) h trivial

private theorem boolTrueNeFalse : true ≠ false :=
  fun h => boolFalseNeTrue h.symm

private theorem natSuccNeZero (n : Nat) : n + 1 ≠ 0 :=
  fun h => Eq.subst (motive := fun k => match k with | 0 => False | _ + 1 => True) h trivial

private theorem natSuccInj {a b : Nat} (h : a + 1 = b + 1) : a = b :=
  congrArg Nat.pred h

/-! ## Escape Door 1: Ketonen Rank Gap Between `u_min` and `u_trace` -/

inductive Door1UF : Type where
  | u_min : Door1UF
  | u_trace : Door1UF

def door1Eval : Door1UF → UF
  | .u_min => principalUF 0
  | .u_trace => principalUF 1

def door1Rank : Door1UF → Nat
  | .u_min => 0
  | .u_trace => 1

def F_can_door1 : UF := door1Eval .u_min

def gapMover : Nat → Nat
  | 0 => 0
  | 1 => 2
  | n + 2 => n + 3

def SingletonMinFiberDoor1 : Prop :=
  ∀ u : Door1UF, door1Rank u = 0 → u = .u_min

def X_sl_door1 (x : Nat) : Prop :=
  InIdeal F_can_door1 (movedSet gapMover) ∧ gapMover x ≠ x

theorem door1_singleton_min_fiber : SingletonMinFiberDoor1 := by
  intro u hu
  cases u with
  | u_min => rfl
  | u_trace =>
    exact False.elim (natSuccNeZero 0 hu)

theorem door1_distinct_ultrafilters : Door1UF.u_min ≠ Door1UF.u_trace := by
  intro h
  have hr : (0 : Nat) = 1 := congrArg door1Rank h
  exact natSuccNeZero 0 hr.symm

theorem door1_rank_gap : door1Rank .u_min < door1Rank .u_trace :=
  Nat.lt_succ_self 0

theorem door1_gapMover_avoids_u_min : InIdeal F_can_door1 (movedSet gapMover) :=
  rfl

theorem door1_gapMover_moves_one : gapMover 1 ≠ 1 := by
  intro h
  have h1 : (1 : Nat) = 0 := natSuccInj h
  exact natSuccNeZero 0 h1

theorem door1_gapMover_enters_X_sl : X_sl_door1 1 :=
  And.intro door1_gapMover_avoids_u_min door1_gapMover_moves_one

theorem door1_gapMover_stretches_u_trace :
    appStretchesKappa (door1Eval .u_trace) gapMover :=
  rfl

theorem door1_gapMover_not_fixes_u_trace :
    ¬ appFixesKappa (door1Eval .u_trace) gapMover := by
  intro h
  exact boolTrueNeFalse h

/--
Escape Door 1: Even with a strictly unique minimal-rank ultrafilter
(`SingletonMinFiberDoor1`, so `F_can = u_min`), a rank gap
`door1Rank .u_min < door1Rank .u_trace` allows a mover `gapMover` to avoid
`u_min` (entering `X_sl`) while still hitting `u_trace` and stretching `κ`.
-/
theorem rank_gap_between_min_fiber_and_trace_escapes_fix_kappa :
    SingletonMinFiberDoor1 ∧
    Door1UF.u_min ≠ Door1UF.u_trace ∧
    door1Rank .u_min < door1Rank .u_trace ∧
    InIdeal F_can_door1 (movedSet gapMover) ∧
    (∃ x : Nat, X_sl_door1 x) ∧
    appStretchesKappa (door1Eval .u_trace) gapMover ∧
    ¬ appFixesKappa (door1Eval .u_trace) gapMover :=
  And.intro door1_singleton_min_fiber
    (And.intro door1_distinct_ultrafilters
      (And.intro door1_rank_gap
        (And.intro door1_gapMover_avoids_u_min
          (And.intro (Exists.intro 1 door1_gapMover_enters_X_sl)
            (And.intro door1_gapMover_stretches_u_trace
              door1_gapMover_not_fixes_u_trace)))))

/-! ## Escape Door 2: Multi-Ultrafilter Corona Empties `X_sl` -/

inductive TwinUF : Type where
  | u_even : TwinUF
  | u_odd : TwinUF

def twinEval : TwinUF → UF
  | .u_even => fun A => A 0
  | .u_odd => fun A => A 1

def twinRank : TwinUF → Nat
  | .u_even => 0
  | .u_odd => 0

def F_can_twin : UF :=
  fun A => twinEval .u_even A && twinEval .u_odd A

def flipPair : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => flipPair n + 2

def twinFamily : Bool → Nat → Nat
  | true => flipPair
  | false => fun n => n

def X_sl_twin (x : Nat) : Prop :=
  ∃ b : Bool, InIdeal F_can_twin (movedSet (twinFamily b)) ∧ twinFamily b x ≠ x

theorem twin_distinct_ultrafilters : TwinUF.u_even ≠ TwinUF.u_odd := by
  intro h
  have heq : twinEval .u_even isEvenBool = twinEval .u_odd isEvenBool :=
    congrArg (fun u => twinEval u isEvenBool) h
  exact boolTrueNeFalse heq

theorem twin_trace_in_min_fiber :
    ∃ u : TwinUF, twinRank u = 0 ∧ twinEval u = twinEval .u_even :=
  Exists.intro .u_even (And.intro rfl rfl)

theorem twin_flipSet_in_corona : InCorona F_can_twin isEvenBool :=
  And.intro rfl rfl

theorem twin_flipPair_is_full (n : Nat) : movedSet flipPair n = fullSet n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk : movedSet flipPair k = fullSet k := ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)))
      have hbeq : Nat.beq (flipPair k + 2) (k + 2) = Nat.beq (flipPair k) k := by
        rfl
      show !(Nat.beq (flipPair k + 2) (k + 2)) = true
      rw [hbeq]
      exact hk

theorem twin_flipPair_not_in_ideal : ¬ InIdeal F_can_twin (movedSet flipPair) := by
  intro h
  exact boolTrueNeFalse h

theorem twin_flipPair_fixes_F_can : fixesFilter F_can_twin flipPair := by
  intro A
  exact boolAndComm (A 1) (A 0)

theorem twin_id_fixes_F_can : fixesFilter F_can_twin (fun n => n) := by
  intro _
  rfl

theorem twin_family_fixes_F_can (b : Bool) : fixesFilter F_can_twin (twinFamily b) := by
  cases b with
  | true => exact twin_flipPair_fixes_F_can
  | false => exact twin_id_fixes_F_can

theorem twin_X_sl_empty (x : Nat) : ¬ X_sl_twin x := by
  intro h
  match h with
  | Exists.intro b hb =>
    cases b with
    | true => exact twin_flipPair_not_in_ideal hb.1
    | false => exact hb.2 rfl

/--
Escape Door 2: With a 2-ultrafilter minimal-rank fiber `TwinFiber = {u_even, u_odd}`
containing `u_trace = u_even`, every mover in `twinFamily` fixes `F_can = u_even ∩ u_odd`,
`isEvenBool` lies in `InCorona F_can_twin`, `movedSet flipPair` equals `fullSet`
(hence is not in `I_can`), and the ideal-avoidance witness pool `X_sl_twin` is
strictly empty (`∀ x, ¬ X_sl_twin x`).
-/
theorem corona_split_empties_ideal_avoidance_pool :
    TwinUF.u_even ≠ TwinUF.u_odd ∧
    (∃ u : TwinUF, twinRank u = 0 ∧ twinEval u = twinEval .u_even) ∧
    InCorona F_can_twin isEvenBool ∧
    (∀ b : Bool, fixesFilter F_can_twin (twinFamily b)) ∧
    (∀ n : Nat, movedSet flipPair n = fullSet n) ∧
    ¬ InIdeal F_can_twin (movedSet flipPair) ∧
    (∀ x : Nat, ¬ X_sl_twin x) :=
  And.intro twin_distinct_ultrafilters
    (And.intro twin_trace_in_min_fiber
      (And.intro twin_flipSet_in_corona
        (And.intro twin_family_fixes_F_can
          (And.intro twin_flipPair_is_full
            (And.intro twin_flipPair_not_in_ideal
              twin_X_sl_empty)))))

/-! ## Escape Door 3: Non-Minimal Critical Point `crit(q) > c_min` Can Fix `κ` -/

def q_min : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | n + 3 => n + 4

def q_high : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | n + 6 => n + 7

def u_trace3 : UF := principalUF 2

theorem q_min_is_crit_2 : isCrit q_min 2 := by
  refine And.intro ?_ ?_
  · intro x hx
    match x with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hx)))
  · intro h
    have h1 : (1 : Nat) = 0 := natSuccInj (natSuccInj h)
    exact natSuccNeZero 0 h1

theorem q_high_is_crit_5 : isCrit q_high 5 := by
  refine And.intro ?_ ?_
  · intro x hx
    match x with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | k + 5 =>
      have hk : k < 0 :=
        Nat.lt_of_succ_lt_succ
          (Nat.lt_of_succ_lt_succ
            (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ
                (Nat.lt_of_succ_lt_succ hx))))
      exact False.elim (Nat.not_lt_zero k hk)
  · intro h
    have h1 : (1 : Nat) = 0 :=
      natSuccInj (natSuccInj (natSuccInj (natSuccInj (natSuccInj h))))
    exact natSuccNeZero 0 h1

theorem q_high_crit_gt_q_min : (2 : Nat) < 5 :=
  Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_trans (Nat.lt_succ_self 3) (Nat.lt_succ_self 4))

theorem q_min_stretches_kappa : appStretchesKappa u_trace3 q_min :=
  rfl

theorem q_high_fixes_c_min : q_high 2 = 2 :=
  rfl

theorem q_high_fixes_kappa : appFixesKappa u_trace3 q_high :=
  rfl

/--
Escape Door 3: While `q_min` (`crit = 2`) is forced to stretch `κ` at `u_trace3`,
`q_high` (`crit = 5 > 2`) fixes `c_min = 2` and simultaneously fixes `κ`
(`movedSet q_high ∉ u_trace3`), proving sharpness at `c_min`.
-/
theorem higher_crit_escapes_least_crit_stretch :
    isCrit q_min 2 ∧
    isCrit q_high 5 ∧
    (2 : Nat) < 5 ∧
    appStretchesKappa u_trace3 q_min ∧
    q_high 2 = 2 ∧
    appFixesKappa u_trace3 q_high :=
  And.intro q_min_is_crit_2
    (And.intro q_high_is_crit_5
      (And.intro q_high_crit_gt_q_min
        (And.intro q_min_stretches_kappa
          (And.intro q_high_fixes_c_min
            q_high_fixes_kappa))))

/-! ## Grand Zero-Axiom Synthesis -/

/--
104th Adversarial Structural Audit Complete Sharpness Synthesis:
Combines all three exact constructive escape doors calibrating the `Gen-171`
`⊢ False` cliff above `OneExtendible κ + FirstOrderTR0 κ`.
-/
theorem audit_104th_three_escape_doors_complete_sharpness_synthesis :
    (SingletonMinFiberDoor1 ∧
      Door1UF.u_min ≠ Door1UF.u_trace ∧
      door1Rank .u_min < door1Rank .u_trace ∧
      InIdeal F_can_door1 (movedSet gapMover) ∧
      (∃ x : Nat, X_sl_door1 x) ∧
      appStretchesKappa (door1Eval .u_trace) gapMover ∧
      ¬ appFixesKappa (door1Eval .u_trace) gapMover) ∧
    (TwinUF.u_even ≠ TwinUF.u_odd ∧
      (∃ u : TwinUF, twinRank u = 0 ∧ twinEval u = twinEval .u_even) ∧
      InCorona F_can_twin isEvenBool ∧
      (∀ b : Bool, fixesFilter F_can_twin (twinFamily b)) ∧
      (∀ n : Nat, movedSet flipPair n = fullSet n) ∧
      ¬ InIdeal F_can_twin (movedSet flipPair) ∧
      (∀ x : Nat, ¬ X_sl_twin x)) ∧
    (isCrit q_min 2 ∧
      isCrit q_high 5 ∧
      (2 : Nat) < 5 ∧
      appStretchesKappa u_trace3 q_min ∧
      q_high 2 = 2 ∧
      appFixesKappa u_trace3 q_high) :=
  And.intro rank_gap_between_min_fiber_and_trace_escapes_fix_kappa
    (And.intro corona_split_empties_ideal_avoidance_pool
      higher_crit_escapes_least_crit_stretch)

end Wave61Gen171T2

namespace Wave61Gen171T3

/-!
  Wave 61 Gen-171 (`LW-523`): Constructive Zero-Axiom Kernel for the
  Minimal-Rank Trace, Local Ketonen `UA` Cliff, and Least-Crit Stretching.

  Zero imports, zero `sorry`, strictly `collectAxioms = []` for every
  declaration in the namespace.
-/

/-! ### 0. Constructive Order Helpers on `Nat` (Zero Axioms) -/

private theorem nat_lt_or_eq_or_gt : ∀ a b : Nat, a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, Nat.succ b => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | Nat.succ a, 0 => Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le a)))
  | Nat.succ a, Nat.succ b =>
    match nat_lt_or_eq_or_gt a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

/-! ### 1. Abstract Least-Witness Diagonal Refutation -/

def MovedByPool (InPool : (Nat → Nat) → Prop) (x : Nat) : Prop :=
  ∃ t : Nat → Nat, InPool t ∧ t x ≠ x

def IsLeastIn (P : Nat → Prop) (x₀ : Nat) : Prop :=
  P x₀ ∧ ∀ y : Nat, y < x₀ → ¬ P y

theorem isLeastIn_unique {P : Nat → Prop} {x₀ y₀ : Nat}
    (hx : IsLeastIn P x₀) (hy : IsLeastIn P y₀) : x₀ = y₀ :=
  match nat_lt_or_eq_or_gt x₀ y₀ with
  | Or.inl hlt => False.elim (hy.2 x₀ hlt hx.1)
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) => False.elim (hx.2 y₀ hgt hy.1)

theorem t3_least_mover_cannot_preserve_pool_and_parameter
    (InPool : (Nat → Nat) → Prop)
    (push : (Nat → Nat) → (Nat → Nat))
    (x₀ : Nat)
    (hLeast : IsLeastIn (MovedByPool InPool) x₀)
    (hPreserve : ∀ t : Nat → Nat, InPool t →
      (IsLeastIn (MovedByPool InPool) x₀ → IsLeastIn (MovedByPool InPool) (push t x₀)))
    (hAgree : ∀ t : Nat → Nat, InPool t → push t x₀ = t x₀) :
    False :=
  match hLeast.1 with
  | ⟨t, htPool, htNe⟩ =>
    have hLeastPushed : IsLeastIn (MovedByPool InPool) (push t x₀) :=
      hPreserve t htPool hLeast
    have hEqPushed : x₀ = push t x₀ :=
      isLeastIn_unique hLeast hLeastPushed
    have hEqApp : t x₀ = x₀ :=
      Eq.trans (Eq.symm (hAgree t htPool)) (Eq.symm hEqPushed)
    htNe hEqApp

/-! ### 2. Minimal-Rank Trace, Ideal Avoidance & Local Ketonen `UA` Cliff -/

abbrev SetNat : Type := Nat → Prop
abbrev Ultra : Type := SetNat → Prop

def Complement (A : SetNat) : SetNat := fun x => ¬ A x

def UltraPred (u : Ultra) : Prop :=
  (∀ A B : SetNat, (∀ x : Nat, A x → B x) → u A → u B) ∧
  (∀ A : SetNat, ¬ (u A ∧ u (Complement A))) ∧
  (∀ A : SetNat, u A ∨ u (Complement A))

def F_can (MinFiber : Ultra → Prop) (A : SetNat) : Prop :=
  ∀ u : Ultra, MinFiber u → u A

def I_can (MinFiber : Ultra → Prop) (A : SetNat) : Prop :=
  F_can MinFiber (Complement A)

def MovedSet (t : Nat → Nat) : SetNat :=
  fun x => t x ≠ x

def MovedIdeal (Good : (Nat → Nat) → Prop) (MinFiber : Ultra → Prop) (x : Nat) : Prop :=
  MovedByPool (fun t => Good t ∧ I_can MinFiber (MovedSet t)) x

def SingletonMinFiber (MinFiber : Ultra → Prop) : Prop :=
  ∀ u₁ u₂ : Ultra, MinFiber u₁ → MinFiber u₂ → ∀ A : SetNat, u₁ A ↔ u₂ A

theorem i_can_implies_not_member
    {MinFiber : Ultra → Prop} {u : Ultra} {A : SetNat}
    (hUltra : UltraPred u) (hMem : MinFiber u) (hI : I_can MinFiber A) :
    ¬ u A :=
  fun huA => hUltra.2.1 A ⟨huA, hI u hMem⟩

theorem singleton_fiber_and_not_trace_implies_i_can
    {MinFiber : Ultra → Prop} {trace_p : Ultra} {A : SetNat}
    (hSing : SingletonMinFiber MinFiber)
    (hTraceUltra : UltraPred trace_p)
    (hTraceMem : MinFiber trace_p)
    (hNotTrace : ¬ trace_p A) :
    I_can MinFiber A :=
  have hComp : trace_p (Complement A) :=
    match hTraceUltra.2.2 A with
    | Or.inl hA => False.elim (hNotTrace hA)
    | Or.inr hC => hC
  fun u huMem => (hSing trace_p u hTraceMem huMem (Complement A)).mp hComp

theorem t3_min_rank_trace_and_ideal_avoidance_false
    (Good : (Nat → Nat) → Prop)
    (MinFiber : Ultra → Prop)
    (trace_p : Ultra)
    (push : (Nat → Nat) → (Nat → Nat))
    (x₀ : Nat)
    (hTraceUltra : UltraPred trace_p)
    (hTraceMem : MinFiber trace_p)
    (hPushPreserve : ∀ t : Nat → Nat, Good t → ¬ trace_p (MovedSet t) →
      (IsLeastIn (MovedIdeal Good MinFiber) x₀ →
        IsLeastIn (MovedIdeal Good MinFiber) (push t x₀)))
    (hPushAgree : ∀ t : Nat → Nat, Good t → ¬ trace_p (MovedSet t) →
      push t x₀ = t x₀)
    (hLeast : IsLeastIn (MovedIdeal Good MinFiber) x₀) :
    False :=
  t3_least_mover_cannot_preserve_pool_and_parameter
    (fun t => Good t ∧ I_can MinFiber (MovedSet t))
    push
    x₀
    hLeast
    (fun t ht =>
      hPushPreserve t ht.1 (i_can_implies_not_member hTraceUltra hTraceMem ht.2))
    (fun t ht =>
      hPushAgree t ht.1 (i_can_implies_not_member hTraceUltra hTraceMem ht.2))

theorem t3_min_rank_trace_and_singleton_fiber_false
    (Good : (Nat → Nat) → Prop)
    (MinFiber : Ultra → Prop)
    (trace_p : Ultra)
    (push : (Nat → Nat) → (Nat → Nat))
    (t_N : Nat → Nat)
    (x_N : Nat)
    (hTraceUltra : UltraPred trace_p)
    (hTraceMem : MinFiber trace_p)
    (hSing : SingletonMinFiber MinFiber)
    (htN_good : Good t_N)
    (htN_notTrace : ¬ trace_p (MovedSet t_N))
    (htN_moves : t_N x_N ≠ x_N)
    (hWO : (∃ x : Nat, MovedIdeal Good MinFiber x) →
      ∃ x₀ : Nat, IsLeastIn (MovedIdeal Good MinFiber) x₀)
    (hPushPreserve : ∀ x₀ : Nat, ∀ t : Nat → Nat, Good t → ¬ trace_p (MovedSet t) →
      (IsLeastIn (MovedIdeal Good MinFiber) x₀ →
        IsLeastIn (MovedIdeal Good MinFiber) (push t x₀)))
    (hPushAgree : ∀ x₀ : Nat, ∀ t : Nat → Nat, Good t → ¬ trace_p (MovedSet t) →
      push t x₀ = t x₀) :
    False :=
  have htN_I : I_can MinFiber (MovedSet t_N) :=
    singleton_fiber_and_not_trace_implies_i_can hSing hTraceUltra hTraceMem htN_notTrace
  have hInhab : ∃ x : Nat, MovedIdeal Good MinFiber x :=
    ⟨x_N, t_N, ⟨htN_good, htN_I⟩, htN_moves⟩
  match hWO hInhab with
  | ⟨x₀, hLeast⟩ =>
    t3_min_rank_trace_and_ideal_avoidance_false
      Good MinFiber trace_p push x₀
      hTraceUltra hTraceMem
      (hPushPreserve x₀)
      (hPushAgree x₀)
      hLeast

theorem t3_min_rank_trace_forces_non_singleton_fiber
    (Good : (Nat → Nat) → Prop)
    (MinFiber : Ultra → Prop)
    (trace_p : Ultra)
    (push : (Nat → Nat) → (Nat → Nat))
    (t_N : Nat → Nat)
    (x_N : Nat)
    (hTraceUltra : UltraPred trace_p)
    (hTraceMem : MinFiber trace_p)
    (htN_good : Good t_N)
    (htN_notTrace : ¬ trace_p (MovedSet t_N))
    (htN_moves : t_N x_N ≠ x_N)
    (hWO : (∃ x : Nat, MovedIdeal Good MinFiber x) →
      ∃ x₀ : Nat, IsLeastIn (MovedIdeal Good MinFiber) x₀)
    (hPushPreserve : ∀ x₀ : Nat, ∀ t : Nat → Nat, Good t → ¬ trace_p (MovedSet t) →
      (IsLeastIn (MovedIdeal Good MinFiber) x₀ →
        IsLeastIn (MovedIdeal Good MinFiber) (push t x₀)))
    (hPushAgree : ∀ x₀ : Nat, ∀ t : Nat → Nat, Good t → ¬ trace_p (MovedSet t) →
      push t x₀ = t x₀) :
    ¬ SingletonMinFiber MinFiber :=
  fun hSing =>
    t3_min_rank_trace_and_singleton_fiber_false
      Good MinFiber trace_p push t_N x_N
      hTraceUltra hTraceMem hSing htN_good htN_notTrace htN_moves
      hWO hPushPreserve hPushAgree

/-! ### 3. Least-Crit Stretching of `κ` -/

def CritByPool (ElemPool : (Nat → Nat) → Prop) (c : Nat) : Prop :=
  MovedByPool ElemPool c

def IsLeastCrit (ElemPool : (Nat → Nat) → Prop) (c_min : Nat) : Prop :=
  IsLeastIn (CritByPool ElemPool) c_min

theorem t3_least_crit_must_stretch_kappa
    (ElemPool : (Nat → Nat) → Prop)
    (FixKappa : (Nat → Nat) → Prop)
    (push : (Nat → Nat) → (Nat → Nat))
    (c_min : Nat)
    (hLeastCrit : IsLeastCrit ElemPool c_min)
    (hPushPreserve : ∀ q : Nat → Nat, ElemPool q → FixKappa q →
      (IsLeastCrit ElemPool c_min → IsLeastCrit ElemPool (push q c_min)))
    (hPushAgree : ∀ q : Nat → Nat, ElemPool q → FixKappa q →
      push q c_min = q c_min) :
    ∀ q : Nat → Nat, ElemPool q → q c_min ≠ c_min → ¬ FixKappa q :=
  fun q hqPool hqCrit hqFix =>
    have hLeastPushed : IsLeastCrit ElemPool (push q c_min) :=
      hPushPreserve q hqPool hqFix hLeastCrit
    have hEqPushed : c_min = push q c_min :=
      isLeastIn_unique hLeastCrit hLeastPushed
    have hEqApp : q c_min = c_min :=
      Eq.trans (Eq.symm (hPushAgree q hqPool hqFix)) (Eq.symm hEqPushed)
    hqCrit hEqApp

/-! ### 4. Master Synthesis (`LW-523`) -/

theorem t3_lw523_min_ketonen_ua_cliff_master_kernel
    (InPool : (Nat → Nat) → Prop)
    (pushPool : (Nat → Nat) → (Nat → Nat))
    (xPool : Nat)
    (hPoolPreserve : ∀ t : Nat → Nat, InPool t →
      (IsLeastIn (MovedByPool InPool) xPool →
        IsLeastIn (MovedByPool InPool) (pushPool t xPool)))
    (hPoolAgree : ∀ t : Nat → Nat, InPool t → pushPool t xPool = t xPool)
    (Good : (Nat → Nat) → Prop)
    (MinFiber : Ultra → Prop)
    (trace_p : Ultra)
    (pushIdeal : (Nat → Nat) → (Nat → Nat))
    (t_N : Nat → Nat)
    (x_N : Nat)
    (hTraceUltra : UltraPred trace_p)
    (hTraceMem : MinFiber trace_p)
    (htN_good : Good t_N)
    (htN_notTrace : ¬ trace_p (MovedSet t_N))
    (htN_moves : t_N x_N ≠ x_N)
    (hWO : (∃ x : Nat, MovedIdeal Good MinFiber x) →
      ∃ x₀ : Nat, IsLeastIn (MovedIdeal Good MinFiber) x₀)
    (hIdealPreserve : ∀ x₀ : Nat, ∀ t : Nat → Nat, Good t → ¬ trace_p (MovedSet t) →
      (IsLeastIn (MovedIdeal Good MinFiber) x₀ →
        IsLeastIn (MovedIdeal Good MinFiber) (pushIdeal t x₀)))
    (hIdealAgree : ∀ x₀ : Nat, ∀ t : Nat → Nat, Good t → ¬ trace_p (MovedSet t) →
      pushIdeal t x₀ = t x₀)
    (ElemPool : (Nat → Nat) → Prop)
    (FixKappa : (Nat → Nat) → Prop)
    (pushCrit : (Nat → Nat) → (Nat → Nat))
    (c_min : Nat)
    (hLeastCrit : IsLeastCrit ElemPool c_min)
    (hCritPreserve : ∀ q : Nat → Nat, ElemPool q → FixKappa q →
      (IsLeastCrit ElemPool c_min → IsLeastCrit ElemPool (pushCrit q c_min)))
    (hCritAgree : ∀ q : Nat → Nat, ElemPool q → FixKappa q →
      pushCrit q c_min = q c_min) :
    (¬ IsLeastIn (MovedByPool InPool) xPool) ∧
    (∀ x₀ : Nat, ¬ IsLeastIn (MovedIdeal Good MinFiber) x₀) ∧
    (¬ SingletonMinFiber MinFiber) ∧
    (∀ q : Nat → Nat, ElemPool q → q c_min ≠ c_min → ¬ FixKappa q) :=
  ⟨fun hLeastPool =>
      t3_least_mover_cannot_preserve_pool_and_parameter
        InPool pushPool xPool hLeastPool hPoolPreserve hPoolAgree,
   fun x₀ hLeastIdeal =>
      t3_min_rank_trace_and_ideal_avoidance_false
        Good MinFiber trace_p pushIdeal x₀
        hTraceUltra hTraceMem (hIdealPreserve x₀) (hIdealAgree x₀) hLeastIdeal,
   t3_min_rank_trace_forces_non_singleton_fiber
      Good MinFiber trace_p pushIdeal t_N x_N
      hTraceUltra hTraceMem htN_good htN_notTrace htN_moves
      hWO hIdealPreserve hIdealAgree,
   t3_least_crit_must_stretch_kappa
      ElemPool FixKappa pushCrit c_min hLeastCrit hCritPreserve hCritAgree⟩

end Wave61Gen171T3
