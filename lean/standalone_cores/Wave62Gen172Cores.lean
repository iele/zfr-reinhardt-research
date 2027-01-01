/-
  Wave62Gen172Cores.lean — 182nd Standalone Zero-Axiom Core (`v2.67.0-gen172`, `LW-524`–`LW-526`, 105th Audit)
  Namespaces:
    - `Wave62Gen172T1`: Constructive ultrafilter fixity equivalence, least-avoidance trace shift, & definable-trace `False` cliff
    - `Wave62Gen172T2`: 105th Adversarial Structural Audit finite countermodels (Escape Door A: rank-upward shift under `FullKetonenUA`; Escape Door B: same-rank twin swap without `UA`; Escape Door C: flip iff & rank-shift ceiling)
    - `Wave62Gen172T3`: Rank-shift-vs-fiber-split dichotomy & `t3_lw526_gen172_master_synthesis_kernel`
  Zero imports, zero `sorry`, strictly `[]` axioms across `map₁` and `map₂`.
-/

/-!
# Wave 62 Gen-172 — Role C (`LW-526`): Zero-Axiom Constructive Kernel

Self-contained, zero-import Lean 4.36.0 development with strictly `[]` axioms
(no `propext`, no `funext`, no `Classical.choice`, no `sorry`, no toy wrappers).

## Namespaces
- `Wave62Gen172T1` (positive abstract cliffs):
  - `t1_pushed_ultrafilter_fixed_iff_fixSet_mem`
  - `t1_min_avoiding_pool_forces_trace_shift`
  - `t1_definable_trace_contradiction`
- `Wave62Gen172T3` (master constructive kernel):
  - `t3_rank_shift_or_fiber_split_dichotomy`
  - `t3_lw526_gen172_master_synthesis_kernel`
-/

namespace Wave62Gen172T1
set_option genInjectivity false

/-- Boolean-algebraic set-family interface avoiding `funext` and `propext`. -/
structure BoolSetAlg where
  /-- Carrier of sets in the ambient Boolean algebra. -/
  Set : Type
  /-- Empty set `∅`. -/
  empty : Set
  /-- Complement `aᶜ`. -/
  compl : Set → Set
  /-- Binary intersection `a ∩ b`. -/
  inter : Set → Set → Set
  /-- Subset relation `a ⊆ b`. -/
  sub : Set → Set → Prop
  /-- Reflexivity of subset. -/
  sub_refl : ∀ a, sub a a
  /-- Transitivity of subset. -/
  sub_trans : ∀ {a b c}, sub a b → sub b c → sub a c
  /-- Intersection is a lower bound on the left. -/
  inter_sub_left : ∀ a b, sub (inter a b) a
  /-- Intersection is a lower bound on the right. -/
  inter_sub_right : ∀ a b, sub (inter a b) b
  /-- Intersection is the greatest lower bound. -/
  sub_inter : ∀ {c a b}, sub c a → sub c b → sub c (inter a b)
  /-- Disjointness of a set and its complement: `a ∩ aᶜ ⊆ ∅`. -/
  inter_compl_sub_empty : ∀ a, sub (inter a (compl a)) empty

/-- An ultrafilter-like Boolean family over a `BoolSetAlg`. -/
structure UltrafilterSpace (B : BoolSetAlg) where
  /-- Carrier of ultrafilters. -/
  U : Type
  /-- Membership of a set in an ultrafilter (`a ∈ u`). -/
  mem : B.Set → U → Prop
  /-- Properness: `∅ ∉ u`. -/
  not_mem_empty : ∀ u, ¬ mem B.empty u
  /-- Upward closure under subset. -/
  mem_mono : ∀ {a b u}, B.sub a b → mem a u → mem b u
  /-- Closure under binary intersection. -/
  mem_inter : ∀ {a b u}, mem a u → mem b u → mem (B.inter a b) u
  /-- Ultrafilter completeness: for every set `a`, either `a ∈ u` or `aᶜ ∈ u`. -/
  ultrafilter_split : ∀ a u, mem a u ∨ mem (B.compl a) u
  /-- Extensionality of ultrafilters (avoids `funext` and `propext`). -/
  ext : ∀ {u v}, (∀ a, mem a u ↔ mem a v) → u = v

/-- An elementary-like map acting on sets (via preimage) and ultrafilters
    (via pushforward), agreeing with the identity on `fixSet`, and admitting a
    constructive Katětov anti-fixed witness on `fixSetᶜ`. -/
structure ElemMap {B : BoolSetAlg} (UF : UltrafilterSpace B) where
  /-- Pushforward action on ultrafilters: `u ↦ r(u)`. -/
  push : UF.U → UF.U
  /-- Preimage action on sets: `a ↦ r⁻¹(a)`. -/
  preimage : B.Set → B.Set
  /-- The fixed-point set `{x | r(x) = x}`. -/
  fixSet : B.Set
  /-- Pushforward characterization: `a ∈ r(u) ↔ r⁻¹(a) ∈ u`. -/
  mem_push_iff : ∀ a u, UF.mem a (push u) ↔ UF.mem (preimage a) u
  /-- Injectivity-derived pullback of `fixSet`: `r⁻¹(fixSet) ⊆ fixSet`. -/
  preimage_fix_sub : B.sub (preimage fixSet) fixSet
  /-- Agreement with identity on `fixSet`: `a ∩ fixSet ⊆ r⁻¹(a)`. -/
  agree_left : ∀ a, B.sub (B.inter a fixSet) (preimage a)
  /-- Agreement with identity on `fixSet`: `r⁻¹(a) ∩ fixSet ⊆ a`. -/
  agree_right : ∀ a, B.sub (B.inter (preimage a) fixSet) a
  /-- Constructive Katětov 3-coloring witness: whenever `fixSetᶜ ∈ u`,
      there exists `c ∈ u` with `c ∩ r⁻¹(c) ⊆ ∅`. -/
  anti_fixed_witness : ∀ u, UF.mem (B.compl fixSet) u →
    ∃ c : B.Set, UF.mem c u ∧ B.sub (B.inter c (preimage c)) B.empty

/-- Constructive proof that for any ultrafilter-like Boolean family `u` and
    elementary-like map `r` agreeing with the identity on `fixSet`,
    `r(u) = u ↔ fixSet ∈ r(u)`. -/
theorem t1_pushed_ultrafilter_fixed_iff_fixSet_mem
    {B : BoolSetAlg} {UF : UltrafilterSpace B}
    (r : ElemMap UF) (u : UF.U) :
    r.push u = u ↔ UF.mem r.fixSet (r.push u) := by
  constructor
  · intro heq
    cases UF.ultrafilter_split r.fixSet u with
    | inl hfix_u =>
        have hpre : UF.mem (r.preimage r.fixSet) u :=
          UF.mem_mono (r.agree_left r.fixSet) (UF.mem_inter hfix_u hfix_u)
        exact (r.mem_push_iff r.fixSet u).mpr hpre
    | inr hmoved_u =>
        obtain ⟨c, hc_u, hdisj⟩ := r.anti_fixed_witness u hmoved_u
        have hc_push : UF.mem c (r.push u) := by
          rw [heq]
          exact hc_u
        have hpre_u : UF.mem (r.preimage c) u := (r.mem_push_iff c u).mp hc_push
        have hinter : UF.mem (B.inter c (r.preimage c)) u := UF.mem_inter hc_u hpre_u
        exact False.elim (UF.not_mem_empty u (UF.mem_mono hdisj hinter))
  · intro hfix_push
    have hfix_u : UF.mem r.fixSet u :=
      UF.mem_mono r.preimage_fix_sub ((r.mem_push_iff r.fixSet u).mp hfix_push)
    apply UF.ext
    intro a
    constructor
    · intro ha
      have hpre : UF.mem (r.preimage a) u := (r.mem_push_iff a u).mp ha
      exact UF.mem_mono (r.agree_right a) (UF.mem_inter hpre hfix_u)
    · intro ha
      have hpre : UF.mem (r.preimage a) u :=
        UF.mem_mono (r.agree_left a) (UF.mem_inter ha hfix_u)
      exact (r.mem_push_iff a u).mpr hpre

/-- Avoidance-pool datum over `Nat`: `pool x` states that `x` lies in `X(u)`,
    and `witness x` provides a trace map `t`, its moved set `movedSet`, and an
    elementary-like map `r₀` fixing `κ` and agreeing with `t` on `x` so that
    `movedSet(t) ∈ r₀(u)` and `movedSet(t) ⊆ fixSet(r₀)ᶜ`. -/
structure AvoidanceWitness {B : BoolSetAlg} {UF : UltrafilterSpace B}
    (u : UF.U) where
  /-- Index type of traces `t`. -/
  Trace : Type
  /-- Ordinal/critical point type. -/
  Pt : Type
  /-- Critical point `κ`. -/
  kappa : Pt
  /-- Point action of an elementary map. -/
  act : ElemMap UF → Pt → Pt
  /-- Moved set associated with a trace `t`. -/
  movedSet : Trace → B.Set
  /-- The avoidance pool predicate `X(u)`. -/
  inPool : Nat → Prop
  /-- Decidability of `inPool` for constructive least-element extraction. -/
  decInPool : ∀ n, inPool n ∨ ¬ inPool n
  /-- Elementary map witnessing a given pool index `x` and trace `t`. -/
  witnessElem : (x : Nat) → inPool x → ElemMap UF
  /-- Trace witnessing a given pool index `x`. -/
  witnessTrace : (x : Nat) → inPool x → Trace
  /-- `r₀` fixes `κ`. -/
  fixes_kappa : ∀ (x : Nat) (hx : inPool x), act (witnessElem x hx) kappa = kappa
  /-- Agreement between `r₀` and `t₀` on `x₀` places `movedSet(t₀)` in `fixSet(r₀)ᶜ`. -/
  moved_sub_compl_fix : ∀ (x : Nat) (hx : inPool x),
    B.sub (movedSet (witnessTrace x hx)) (B.compl (witnessElem x hx).fixSet)
  /-- Witness property: `movedSet(t₀) ∈ r₀(u)`. -/
  moved_mem_pushed : ∀ (x : Nat) (hx : inPool x),
    UF.mem (movedSet (witnessTrace x hx)) ((witnessElem x hx).push u)

/-- Upward bounded constructive scan from `i` to `i + fuel`. -/
private theorem find_least_from (P : Nat → Prop) (hdec : ∀ n, P n ∨ ¬ P n) :
    ∀ (fuel i : Nat), P (i + fuel) → (∀ y : Nat, y < i → ¬ P y) →
      ∃ x₀ : Nat, P x₀ ∧ ∀ y : Nat, y < x₀ → ¬ P y
  | 0, i, hi, hlt => ⟨i, hi, hlt⟩
  | fuel + 1, i, htarget, hlt =>
      match hdec i with
      | Or.inl hi => ⟨i, hi, hlt⟩
      | Or.inr hni =>
          have hstep : (i + 1) + fuel = i + (fuel + 1) := by
            rw [Nat.add_assoc, Nat.add_comm 1 fuel]
          find_least_from P hdec fuel (i + 1)
            (hstep.symm ▸ htarget)
            (fun y hy =>
              match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hy) with
              | Or.inl heq => heq.symm ▸ hni
              | Or.inr hy' => hlt y hy')

/-- Constructive least-element principle on `Nat` (no `Classical.choice`,
    no `propext`, no `funext`). -/
theorem constructive_least_nat (P : Nat → Prop) (hdec : ∀ n, P n ∨ ¬ P n)
    (hne : ∃ n : Nat, P n) :
    ∃ x₀ : Nat, P x₀ ∧ ∀ y : Nat, y < x₀ → ¬ P y := by
  obtain ⟨n, hn⟩ := hne
  exact find_least_from P hdec n 0 ((Nat.zero_add n).symm ▸ hn)
    (fun y hy => False.elim (Nat.not_lt_zero y hy))

/-- Constructive least-element theorem: if the avoidance pool `X(u)` is nonempty,
    then there exists a least element `x₀` witnessed by `(r₀, t₀)` such that
    `r₀(κ) = κ`, `r₀(u) ≠ u`, and `movedSet(t₀) ∈ r₀(u)`. -/
theorem t1_min_avoiding_pool_forces_trace_shift
    {B : BoolSetAlg} {UF : UltrafilterSpace B} {u : UF.U}
    (W : AvoidanceWitness (B := B) (UF := UF) u)
    (hne : ∃ n : Nat, W.inPool n) :
    ∃ (x₀ : Nat) (hx₀ : W.inPool x₀),
      (∀ y : Nat, y < x₀ → ¬ W.inPool y) ∧
      W.act (W.witnessElem x₀ hx₀) W.kappa = W.kappa ∧
      (W.witnessElem x₀ hx₀).push u ≠ u ∧
      UF.mem (W.movedSet (W.witnessTrace x₀ hx₀)) ((W.witnessElem x₀ hx₀).push u) := by
  obtain ⟨x₀, hx₀, hmin⟩ := constructive_least_nat W.inPool W.decInPool hne
  let r₀ := W.witnessElem x₀ hx₀
  let t₀ := W.witnessTrace x₀ hx₀
  have hmoved : UF.mem (W.movedSet t₀) (r₀.push u) := W.moved_mem_pushed x₀ hx₀
  have hne_u : r₀.push u ≠ u := by
    intro heq
    have hfix_mem : UF.mem r₀.fixSet (r₀.push u) :=
      (t1_pushed_ultrafilter_fixed_iff_fixSet_mem r₀ u).mp heq
    have hcompl_mem : UF.mem (B.compl r₀.fixSet) (r₀.push u) :=
      UF.mem_mono (W.moved_sub_compl_fix x₀ hx₀) hmoved
    have hinter : UF.mem (B.inter r₀.fixSet (B.compl r₀.fixSet)) (r₀.push u) :=
      UF.mem_inter hfix_mem hcompl_mem
    exact UF.not_mem_empty (r₀.push u) (UF.mem_mono (B.inter_compl_sub_empty r₀.fixSet) hinter)
  exact ⟨x₀, hx₀, hmin, W.fixes_kappa x₀ hx₀, hne_u, hmoved⟩

/-- Immediate `False` cliff whenever a definable trace forces `r₀(u) = u`. -/
theorem t1_definable_trace_contradiction
    {B : BoolSetAlg} {UF : UltrafilterSpace B}
    (r₀ : ElemMap UF) (u : UF.U)
    (hshift : r₀.push u ≠ u)
    (hforced_fix : r₀.push u = u) :
    False :=
  hshift hforced_fix

end Wave62Gen172T1

namespace Wave62Gen172T3

open Wave62Gen172T1

/-- Constructive rank-shift vs. fiber-split dichotomy:
    if `r₀(u) ≠ u` and `r₀` is rank-preserving or rank-increasing (`rank u ≤ rank (r₀ u)`),
    then EITHER `rank (r₀ u) > rank u` (strict Ketonen rank-upward shift)
    OR `∃ u₁ ≠ u` with `rank u₁ = rank u` (`|M_{rank(u)}| ≥ 2`, breaking `UA`). -/
theorem t3_rank_shift_or_fiber_split_dichotomy
    {B : BoolSetAlg} {UF : UltrafilterSpace B}
    (rank : UF.U → Nat)
    (r₀ : ElemMap UF) (u : UF.U)
    (hshift : r₀.push u ≠ u)
    (hmono : rank u ≤ rank (r₀.push u)) :
    rank (r₀.push u) > rank u ∨
      ∃ u₁ : UF.U, u₁ ≠ u ∧ rank u₁ = rank u := by
  cases Nat.eq_or_lt_of_le hmono with
  | inl heq => exact Or.inr ⟨r₀.push u, hshift, heq.symm⟩
  | inr hlt => exact Or.inl hlt

/-- Master `[]`-axiom synthesis kernel for Wave 62 Gen-172 (`LW-526`), uniting:
    1. the ultrafilter-fixity equivalence (`r(u) = u ↔ fixSet(r) ∈ r(u)`),
    2. the unconditional trace-shift twin theorem (`r₀(u) ≠ u ∧ movedSet(t₀) ∈ r₀(u)`),
    3. the definable-trace `False` cliff (`r₀(u) = u → False`), and
    4. the strict Ketonen rank-shift vs. `UA`-breaking fiber-split dichotomy. -/
theorem t3_lw526_gen172_master_synthesis_kernel
    {B : BoolSetAlg} {UF : UltrafilterSpace B}
    (rank : UF.U → Nat)
    (u : UF.U)
    (W : AvoidanceWitness (B := B) (UF := UF) u)
    (hne : ∃ n : Nat, W.inPool n)
    (hmono : ∀ (x : Nat) (hx : W.inPool x),
      rank u ≤ rank ((W.witnessElem x hx).push u)) :
    ∃ (x₀ : Nat) (hx₀ : W.inPool x₀),
      (∀ y : Nat, y < x₀ → ¬ W.inPool y) ∧
      ((W.witnessElem x₀ hx₀).push u = u ↔
        UF.mem (W.witnessElem x₀ hx₀).fixSet ((W.witnessElem x₀ hx₀).push u)) ∧
      ((W.witnessElem x₀ hx₀).push u ≠ u ∧
        UF.mem (W.movedSet (W.witnessTrace x₀ hx₀)) ((W.witnessElem x₀ hx₀).push u)) ∧
      ((W.witnessElem x₀ hx₀).push u = u → False) ∧
      (rank ((W.witnessElem x₀ hx₀).push u) > rank u ∨
        ∃ u₁ : UF.U, u₁ ≠ u ∧ rank u₁ = rank u) := by
  obtain ⟨x₀, hx₀, hmin, _hkap, hshift, hmoved⟩ :=
    t1_min_avoiding_pool_forces_trace_shift W hne
  let r₀ := W.witnessElem x₀ hx₀
  have hiff : r₀.push u = u ↔ UF.mem r₀.fixSet (r₀.push u) :=
    t1_pushed_ultrafilter_fixed_iff_fixSet_mem r₀ u
  have hcliff : r₀.push u = u → False :=
    t1_definable_trace_contradiction r₀ u hshift
  have hdich : rank (r₀.push u) > rank u ∨ ∃ u₁ : UF.U, u₁ ≠ u ∧ rank u₁ = rank u :=
    t3_rank_shift_or_fiber_split_dichotomy rank r₀ u hshift (hmono x₀ hx₀)
  exact ⟨x₀, hx₀, hmin, hiff, ⟨hshift, hmoved⟩, hcliff, hdich⟩

end Wave62Gen172T3

/-!
Wave 62 Gen-172 — Role B (105th Adversarial Structural Audit, `LW-525`)
Namespace: `Wave62Gen172T2`

Zero-import, zero-axiom (`[]`), `propext`-free, `funext`-free, `Classical.choice`-free
Lean 4.36.0 calibration of the exact remaining escape doors left open by the
Gen-172 positive theorem:
  Positive core (Role A): in pure ZF, `1-ext(κ, H, p) + IsIntElem (vRank κ) q`
  forces `r₀ = p(t₀) : V_H ≺ V_H` with `r₀(κ) = κ`, `movedSet(t₀, κ) ∉ u₀`,
  `movedSet(t₀, κ) ∈ r₀(u₀)`, and hence `r₀(u₀) ≠ u₀` — refuting any `κ`-definable
  trace `u₀`.

This module proves:
  1. `kappa_def_trace_refuted`: the positive core refutes any `κ`-definable trace.
  2. Escape Door A (`full_ua_rank_upward_shift_escapes_trace_fixity`):
     Explicit finite well-ordered Ketonen-rank model satisfying `FullKetonenUA`
     (every rank fiber has size ≤ 1) where `r₀` fixes `κ`, is rank-monotone,
     flips `movedSet` from `∉ u₀` to `∈ r₀(u₀)`, and escapes trace fixity by
     strictly shifting `rank(u₀) < rank(r₀(u₀))`.
  3. Escape Door B (`non_ua_same_rank_twin_swap_escapes_trace_fixity`):
     Explicit finite twin-fiber model where `FullKetonenUA` fails, `r₀` fixes
     both `κ` and the Ketonen rank `α_p`, stays inside the same rank fiber,
     flips `movedSet` from `∉ u₀` to `∈ u₁ = r₀(u₀)`, and escapes trace fixity
     by swapping `u₀ ≠ u₁` within that fiber.
  4. Escape Door C (`abstract_trace_fixed_iff_fixSet_mem_pushed`,
     `rank_strict_shift_refutes_selfLiftFixed`):
     Sharp constructive iff characterization linking trace fixity to membership
     of `fixSet` in the pushed trace `r₀(u₀)`, plus the `selfLiftFixed`
     rank-shift ceiling.
-/

namespace Wave62Gen172T2

/-- Every Ketonen rank fiber has size at most 1. -/
def FullKetonenUA {U R : Type} (rank : U → R) : Prop :=
  ∀ u₁ u₂ : U, rank u₁ = rank u₂ → u₁ = u₂

/-- A trace `u₀` is fixed by an endomorphism `r₀`. -/
def TraceFixed {U : Type} (r₀ : U → U) (u₀ : U) : Prop :=
  r₀ u₀ = u₀

/-- A trace `u₀` is `κ`-definable relative to `(r₀, r₀κ, κ)` if fixing `κ` forces fixing `u₀`. -/
def IsKappaDef {K U : Type} (r₀ : U → U) (r₀κ : K → K) (κ : K) (u₀ : U) : Prop :=
  r₀κ κ = κ → r₀ u₀ = u₀

/-- Positive core (Gen-172): if `r₀` fixes `κ` and flips `m` into `r₀(u₀)`,
    then no `κ`-definable trace `u₀` can survive. -/
theorem kappa_def_trace_refuted
    {K U M : Type} (mem : M → U → Prop)
    (r₀ : U → U) (r₀κ : K → K) (κ : K) (u₀ : U) (m : M)
    (hFixκ : r₀κ κ = κ)
    (hNotMem : ¬ mem m u₀)
    (hMemPush : mem m (r₀ u₀))
    (hDef : IsKappaDef r₀ r₀κ κ u₀) : False := by
  have hFixU : r₀ u₀ = u₀ := hDef hFixκ
  have hMemU : mem m u₀ := Eq.subst hFixU hMemPush
  exact hNotMem hMemU

/-! ### Common two-element set universe for the finite countermodels -/

inductive SetPair : Type
  | fixSet
  | movedSet

/-! ### Escape Door A: Rank-Upward Shift Under `FullKetonenUA` -/

inductive TraceA : Type
  | u0
  | u1

def rankA : TraceA → Nat
  | .u0 => 0
  | .u1 => 1

def memA : SetPair → TraceA → Prop
  | .fixSet,   .u0 => True
  | .movedSet, .u0 => False
  | .fixSet,   .u1 => False
  | .movedSet, .u1 => True

/-- Escape Door A map (`map₁`): strictly shifts `u0` (rank 0) upward to `u1` (rank 1). -/
def map₁ : TraceA → TraceA
  | .u0 => .u1
  | .u1 => .u1

def r0κA (n : Nat) : Nat := n

def κA : Nat := 0

theorem doorA_ne_u0_u1 : TraceA.u1 ≠ TraceA.u0 := by
  intro h
  cases h

theorem doorA_full_ketonen_ua : FullKetonenUA rankA := by
  intro a b h
  cases a with
  | u0 =>
    cases b with
    | u0 => rfl
    | u1 => cases h
  | u1 =>
    cases b with
    | u0 => cases h
    | u1 => rfl

theorem doorA_rank_monotone :
    ∀ a b : TraceA, rankA a ≤ rankA b → rankA (map₁ a) ≤ rankA (map₁ b) := by
  intro a b _
  cases a with
  | u0 =>
    cases b with
    | u0 => exact Nat.le_refl 1
    | u1 => exact Nat.le_refl 1
  | u1 =>
    cases b with
    | u0 => exact Nat.le_refl 1
    | u1 => exact Nat.le_refl 1

theorem doorA_complement_law :
    ∀ u : TraceA, memA .fixSet u ↔ ¬ memA .movedSet u := by
  intro u
  cases u with
  | u0 => exact Iff.intro (fun _ h => h) (fun _ => True.intro)
  | u1 => exact Iff.intro (fun h _ => h) (fun h => h True.intro)

theorem doorA_not_kappa_def : ¬ IsKappaDef map₁ r0κA κA TraceA.u0 := by
  intro hDef
  exact doorA_ne_u0_u1 (hDef rfl)

/-- **Escape Door A**: `FullKetonenUA` does not force trace fixity.
    `map₁` fixes `κ`, is monotone on the well-ordered Ketonen ranks, flips `movedSet`
    from `∉ u0` to `∈ map₁ u0`, and avoids contradiction by shifting
    `rankA u0 < rankA (map₁ u0)`. -/
theorem full_ua_rank_upward_shift_escapes_trace_fixity :
    FullKetonenUA rankA ∧
    r0κA κA = κA ∧
    (∀ a b : TraceA, rankA a ≤ rankA b → rankA (map₁ a) ≤ rankA (map₁ b)) ∧
    ¬ memA .movedSet .u0 ∧
    memA .movedSet (map₁ .u0) ∧
    map₁ .u0 ≠ .u0 ∧
    rankA .u0 < rankA (map₁ .u0) ∧
    ¬ IsKappaDef map₁ r0κA κA .u0 := by
  refine ⟨doorA_full_ketonen_ua, rfl, doorA_rank_monotone, ?_, True.intro, doorA_ne_u0_u1, ?_, doorA_not_kappa_def⟩
  · intro h; exact h
  · exact Nat.zero_lt_succ 0

/-! ### Escape Door B: Same-Rank Twin Swap Without `UA` -/

inductive TraceB : Type
  | u0
  | u1

def α_p : Nat := 0

def rankB : TraceB → Nat
  | .u0 => α_p
  | .u1 => α_p

def memB : SetPair → TraceB → Prop
  | .fixSet,   .u0 => True
  | .movedSet, .u0 => False
  | .fixSet,   .u1 => False
  | .movedSet, .u1 => True

/-- Escape Door B map (`map₂`): involutive swap of twins `u0 ↔ u1` inside rank fiber `α_p`. -/
def map₂ : TraceB → TraceB
  | .u0 => .u1
  | .u1 => .u0

def r0κB (n : Nat) : Nat := n

def r0αB (n : Nat) : Nat := n

def κB : Nat := 0

theorem doorB_ne_u1_u0 : TraceB.u1 ≠ TraceB.u0 := by
  intro h
  cases h

theorem doorB_not_full_ketonen_ua : ¬ FullKetonenUA rankB := by
  intro hUA
  have hEq : TraceB.u1 = TraceB.u0 := hUA .u1 .u0 rfl
  exact doorB_ne_u1_u0 hEq

theorem doorB_involution : ∀ u : TraceB, map₂ (map₂ u) = u := by
  intro u
  cases u with
  | u0 => rfl
  | u1 => rfl

theorem doorB_complement_law :
    ∀ u : TraceB, memB .fixSet u ↔ ¬ memB .movedSet u := by
  intro u
  cases u with
  | u0 => exact Iff.intro (fun _ h => h) (fun _ => True.intro)
  | u1 => exact Iff.intro (fun h _ => h) (fun h => h True.intro)

theorem doorB_not_kappa_def : ¬ IsKappaDef map₂ r0κB κB TraceB.u0 := by
  intro hDef
  exact doorB_ne_u1_u0 (hDef rfl)

/-- **Escape Door B**: Without `FullKetonenUA`, even fixing both `κ` and the Ketonen rank `α_p`
    does not force trace fixity. `map₂` swaps twins `u0 ↔ u1` inside the same rank fiber `α_p`,
    flipping `movedSet` from `∉ u0` to `∈ u1 = map₂ u0`. -/
theorem non_ua_same_rank_twin_swap_escapes_trace_fixity :
    ¬ FullKetonenUA rankB ∧
    r0κB κB = κB ∧
    r0αB α_p = α_p ∧
    rankB (map₂ .u0) = rankB .u0 ∧
    map₂ .u0 = .u1 ∧
    map₂ .u0 ≠ .u0 ∧
    ¬ memB .movedSet .u0 ∧
    memB .movedSet (map₂ .u0) ∧
    (∀ u : TraceB, map₂ (map₂ u) = u) ∧
    ¬ IsKappaDef map₂ r0κB κB .u0 := by
  refine ⟨doorB_not_full_ketonen_ua, rfl, rfl, rfl, rfl, doorB_ne_u1_u0, ?_, True.intro, doorB_involution, doorB_not_kappa_def⟩
  intro h
  exact h

/-! ### Escape Door C: Sharp Flip Characterization & `selfLiftFixed` Rank-Shift Ceiling -/

/-- Constructive sharp flip characterization:
    when `fixSet ∈ u₀`, `fixSet ∈ r₀(u₀) ↔ movedSet ∉ r₀(u₀)` (complement duality at `r₀(u₀)`),
    and every non-fixed push forces `movedSet ∈ r₀(u₀)` (the Gen-172 flip condition),
    trace fixity `r₀(u₀) = u₀` is logically equivalent to `fixSet ∈ r₀(u₀)`. -/
theorem abstract_trace_fixed_iff_fixSet_mem_pushed
    {U M : Type} (mem : M → U → Prop)
    (r₀ : U → U) (u₀ : U) (fixSet movedSet : M)
    (hDec : r₀ u₀ = u₀ ∨ r₀ u₀ ≠ u₀)
    (hFixMemBase : mem fixSet u₀)
    (hCompPush : mem fixSet (r₀ u₀) ↔ ¬ mem movedSet (r₀ u₀))
    (hFlipWhenMoved : r₀ u₀ ≠ u₀ → mem movedSet (r₀ u₀)) :
    TraceFixed r₀ u₀ ↔ mem fixSet (r₀ u₀) := by
  constructor
  · intro hFix
    exact Eq.subst (Eq.symm hFix) hFixMemBase
  · intro hFixPush
    have hNotMoved : ¬ mem movedSet (r₀ u₀) := hCompPush.mp hFixPush
    cases hDec with
    | inl hEq => exact hEq
    | inr hNe => exact False.elim (hNotMoved (hFlipWhenMoved hNe))

/-- Ceiling theorem for `selfLiftFixed`: fixing a trace forces fixing its rank. -/
theorem selfLiftFixed_forces_rank_eq
    {U R : Type} (rank : U → R) (r₀ : U → U) (u₀ : U)
    (hFix : TraceFixed r₀ u₀) : rank (r₀ u₀) = rank u₀ := by
  exact congrArg rank hFix

/-- Any strict rank-upward shift refutes `TraceFixed` (`selfLiftFixed`). -/
theorem rank_strict_shift_refutes_selfLiftFixed
    {U : Type} (rank : U → Nat) (r₀ : U → U) (u₀ : U)
    (hLt : rank u₀ < rank (r₀ u₀)) : ¬ TraceFixed r₀ u₀ := by
  intro hFix
  have hEq : rank (r₀ u₀) = rank u₀ := selfLiftFixed_forces_rank_eq rank r₀ u₀ hFix
  have hSelf : rank u₀ < rank u₀ := Eq.subst hEq hLt
  exact Nat.lt_irrefl (rank u₀) hSelf

/-- Instantiating the sharp flip iff directly on Escape Door A (`map₁`). -/
theorem doorA_flip_iff :
    TraceFixed map₁ .u0 ↔ memA .fixSet (map₁ .u0) :=
  abstract_trace_fixed_iff_fixSet_mem_pushed
    memA map₁ .u0 .fixSet .movedSet
    (Or.inr doorA_ne_u0_u1)
    True.intro
    (doorA_complement_law (map₁ .u0))
    (fun _ => True.intro)

/-- Instantiating the sharp flip iff directly on Escape Door B (`map₂`). -/
theorem doorB_flip_iff :
    TraceFixed map₂ .u0 ↔ memB .fixSet (map₂ .u0) :=
  abstract_trace_fixed_iff_fixSet_mem_pushed
    memB map₂ .u0 .fixSet .movedSet
    (Or.inr doorB_ne_u1_u0)
    True.intro
    (doorB_complement_law (map₂ .u0))
    (fun _ => True.intro)

end Wave62Gen172T2
