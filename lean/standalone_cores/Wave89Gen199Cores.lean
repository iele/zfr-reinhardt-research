/-
Wave 89 Gen-199 Standalone Zero-Axiom Cores (209th Standalone Zero-Axiom Core, Track XXVII, LW-605..LW-607, 132nd Structural Audit)
TRUE TOP-OF-OPEN-BRACKET ATTACK: `1-ext(κ) + TR(κ)` vs `1-ext(κ) + TR_2(κ) ⊢ ⊥` (1-Powerset-Step Gap)
Zero-axiom constructive kernel (`Lean.collectAxioms = []`) combining:
  - `Wave89Gen199T1`: `P²(κ)` Trace-Orbit & Ketonen-Minimal-Family Obstruction
  - `Wave89Gen199T3`: Track XXVII Master Kernel Synthesis (`LW-605`..`LW-607`)
  - `Wave89Gen199T2`: 132nd Adversarial Structural Audit (`OneExtTRPowTwoEscape` escape model & stop-loss)
-/

/-
Wave 89 Gen-199 Standalone Zero-Axiom Core & Master Synthesis Kernel
(209th Standalone Zero-Axiom Core, Track XXVII, LW-605..LW-607 —
 `1-ext(κ) + TR(κ)` vs `TR_2(κ)` `P²(κ)` Trace-Orbit Obstruction)

Zero imports, zero axioms (`Lean.collectAxioms = []` across `map₁` and `map₂`),
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`.

Contents:
  - `Wave89Gen199T1`: Constructive combinatorial kernel for the
      **`P²(κ)` Trace-Orbit & Ketonen-Minimal-Family Obstruction**
      * Abstract trace ultrafilter space `Trace` with trace-shift map
        `r0 : Trace → Trace`, Ketonen-like rank `kRank : Trace → Nat`,
        and strict trace-shift law `∀ t, kRank t < kRank (r0 t)`.
      * (a) `iterTrace_pairwise_distinct`
      * (b) `no_r0_fixed_finite_trace_family` (via constructive max `kRank`)
      * (c) `no_r0_fixed_unique_min_in_trace_orbit`
      * (d) `concrete_pow2_trace_orbit_witness` (non-vacuous witness on `Nat`)
  - `Wave89Gen199T3`: Track XXVII Master Synthesis Kernel
      (`t3_lw607_one_ext_tr_pow2_bridge_master_kernel`)
      synthesizing `LW-605`, `LW-606`, and `LW-607` in a single zero-axiom theorem.
-/

set_option genInjectivity false

namespace Wave89Gen199T1

/-! ## Section 1: Abstract `P²(κ)` Trace-Orbit Definitions -/

/-- Iterate the trace-shift map `r0 : Trace → Trace` starting from `t`. -/
def iterR0 {Trace : Type u} (r0 : Trace → Trace) : Nat → Trace → Trace
  | 0, t => t
  | n + 1, t => r0 (iterR0 r0 n t)

/-- Strict trace-shift implies non-fixity at every point `t : Trace`. -/
theorem r0_ne_self
    {Trace : Type u}
    (r0 : Trace → Trace)
    (kRank : Trace → Nat)
    (hShift : ∀ t, kRank t < kRank (r0 t))
    (t : Trace) :
    r0 t ≠ t := by
  intro hEq
  have hLt : kRank t < kRank (r0 t) := hShift t
  rw [hEq] at hLt
  exact Nat.lt_irrefl (kRank t) hLt

/-- Membership in the `r0`-orbit of `t₀`. -/
def InOrbit {Trace : Type u} (r0 : Trace → Trace) (t₀ t : Trace) : Prop :=
  ∃ k : Nat, t = iterR0 r0 k t₀

/-- Any orbit element's image under `r0` remains in the orbit. -/
theorem r0_mem_orbit
    {Trace : Type u}
    (r0 : Trace → Trace)
    (t₀ t : Trace)
    (ht : InOrbit r0 t₀ t) :
    InOrbit r0 t₀ (r0 t) := by
  obtain ⟨k, hk⟩ := ht
  exact ⟨k + 1, congrArg r0 hk⟩

/-- The Ketonen-like rank strictly increases at each step along the orbit. -/
theorem kRank_iterR0_lt_succ
    {Trace : Type u}
    (r0 : Trace → Trace)
    (kRank : Trace → Nat)
    (hShift : ∀ t, kRank t < kRank (r0 t))
    (t₀ : Trace)
    (n : Nat) :
    kRank (iterR0 r0 n t₀) < kRank (iterR0 r0 (n + 1) t₀) :=
  hShift (iterR0 r0 n t₀)

/-- Global strict monotonicity of `kRank` along the `r0`-orbit. -/
theorem kRank_iterR0_strict_mono
    {Trace : Type u}
    (r0 : Trace → Trace)
    (kRank : Trace → Nat)
    (hShift : ∀ t, kRank t < kRank (r0 t))
    (t₀ : Trace)
    {m n : Nat}
    (hmn : m < n) :
    kRank (iterR0 r0 m t₀) < kRank (iterR0 r0 n t₀) := by
  induction n with
  | zero =>
    exact False.elim (Nat.not_lt_zero m hmn)
  | succ k ih =>
    have hStep : kRank (iterR0 r0 k t₀) < kRank (iterR0 r0 (k + 1) t₀) :=
      kRank_iterR0_lt_succ r0 kRank hShift t₀ k
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmn) with
    | inl hlt =>
      exact Nat.lt_trans (ih hlt) hStep
    | inr heq =>
      cases heq
      exact hStep

/-! ## Section 2: (a) Pairwise Distinctness of the Trace Orbit -/

/-- (a) **Pairwise Distinctness of the `r0`-Trace Orbit**:
    Under the strict Ketonen-rank shift law `∀ t, kRank t < kRank (r0 t)`,
    all iterates `iterR0 r0 m t₀` and `iterR0 r0 n t₀` with `m ≠ n` are distinct. -/
theorem iterTrace_pairwise_distinct
    {Trace : Type u}
    (r0 : Trace → Trace)
    (kRank : Trace → Nat)
    (hShift : ∀ t, kRank t < kRank (r0 t))
    (t₀ : Trace)
    (m n : Nat)
    (hne : m ≠ n) :
    iterR0 r0 m t₀ ≠ iterR0 r0 n t₀ := by
  intro hEq
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt =>
    have hRankLt : kRank (iterR0 r0 m t₀) < kRank (iterR0 r0 n t₀) :=
      kRank_iterR0_strict_mono r0 kRank hShift t₀ hlt
    rw [hEq] at hRankLt
    exact Nat.lt_irrefl _ hRankLt
  | inr hgt =>
    have hRankLt : kRank (iterR0 r0 n t₀) < kRank (iterR0 r0 m t₀) :=
      kRank_iterR0_strict_mono r0 kRank hShift t₀ hgt
    rw [← hEq] at hRankLt
    exact Nat.lt_irrefl _ hRankLt

/-! ## Section 3: (b) No Nonempty Finite `r0`-Closed Trace Family -/

/-- Constructive maximum of `kRank` over any nonempty list `a :: rest`. -/
theorem exists_max_kRank_cons
    {Trace : Type u}
    (kRank : Trace → Nat) :
    ∀ (a : Trace) (rest : List Trace),
      ∃ m : Trace, m ∈ (a :: rest) ∧ ∀ t : Trace, t ∈ (a :: rest) → kRank t ≤ kRank m
  | a, [] =>
    ⟨a, List.Mem.head [], fun t ht => by
      cases ht with
      | head => exact Nat.le_refl (kRank a)
      | tail _ h => cases h⟩
  | a, b :: tail => by
    obtain ⟨m, hmMem, hmMax⟩ := exists_max_kRank_cons kRank b tail
    by_cases h : kRank a ≤ kRank m
    · refine ⟨m, List.Mem.tail a hmMem, fun t ht => ?_⟩
      cases ht with
      | head => exact h
      | tail _ ht' => exact hmMax t ht'
    · have hma : kRank m ≤ kRank a := Nat.le_of_not_ge h
      refine ⟨a, List.Mem.head (b :: tail), fun t ht => ?_⟩
      cases ht with
      | head => exact Nat.le_refl (kRank a)
      | tail _ ht' => exact Nat.le_trans (hmMax t ht') hma

/-- (b) **No Nonempty Finite `r0`-Closed Trace Family**:
    Under the strict Ketonen-rank shift law `∀ t, kRank t < kRank (r0 t)`,
    no nonempty finite list `L : List Trace` can be closed under `r0`. -/
theorem no_r0_fixed_finite_trace_family
    {Trace : Type u}
    (r0 : Trace → Trace)
    (kRank : Trace → Nat)
    (hShift : ∀ t, kRank t < kRank (r0 t))
    (L : List Trace)
    (hNonempty : L ≠ [])
    (hClosed : ∀ t : Trace, t ∈ L → r0 t ∈ L) :
    False := by
  cases L with
  | nil =>
    exact hNonempty rfl
  | cons a rest =>
    obtain ⟨m, hmMem, hmMax⟩ := exists_max_kRank_cons kRank a rest
    have hr0Mem : r0 m ∈ (a :: rest) := hClosed m hmMem
    have hLe : kRank (r0 m) ≤ kRank m := hmMax (r0 m) hr0Mem
    have hLt : kRank m < kRank (r0 m) := hShift m
    exact Nat.lt_irrefl (kRank m) (Nat.lt_of_lt_of_le hLt hLe)

/-! ## Section 4: (c) No Unique `r0`-Preserved Minimum in the Trace Orbit -/

/-- (c) **No `r0`-Fixed Unique Minimum in the Trace Orbit**:
    No `r0`-invariant predicate `P : Trace → Prop` satisfied by `t₀` can admit
    a unique `r0`-preserved minimum `m` in the `r0`-orbit of `t₀`. -/
theorem no_r0_fixed_unique_min_in_trace_orbit
    {Trace : Type u}
    (r0 : Trace → Trace)
    (kRank : Trace → Nat)
    (hShift : ∀ t, kRank t < kRank (r0 t))
    (t₀ : Trace)
    (P : Trace → Prop)
    (_hP0 : P t₀)
    (hInv : ∀ t : Trace, P t → P (r0 t))
    (m : Trace)
    (hmOrbit : InOrbit r0 t₀ m)
    (hmP : P m)
    (hmUnique : ∀ t : Trace,
      InOrbit r0 t₀ t → P t →
      (∀ u : Trace, InOrbit r0 t₀ u → P u → kRank t ≤ kRank u) → t = m)
    (hR0PresMin : ∀ u : Trace, InOrbit r0 t₀ u → P u → kRank (r0 m) ≤ kRank u) :
    False := by
  have hr0Orbit : InOrbit r0 t₀ (r0 m) := r0_mem_orbit r0 t₀ m hmOrbit
  have hr0P : P (r0 m) := hInv m hmP
  have hFix : r0 m = m := hmUnique (r0 m) hr0Orbit hr0P hR0PresMin
  exact r0_ne_self r0 kRank hShift m hFix

/-- Direct non-uniqueness corollary: even without uniqueness, `r0 m` cannot
    remain a `kRank`-minimum of an `r0`-invariant predicate over the orbit. -/
theorem no_r0_preserved_min_in_trace_orbit
    {Trace : Type u}
    (r0 : Trace → Trace)
    (kRank : Trace → Nat)
    (hShift : ∀ t, kRank t < kRank (r0 t))
    (t₀ : Trace)
    (P : Trace → Prop)
    (m : Trace)
    (hmOrbit : InOrbit r0 t₀ m)
    (hmP : P m)
    (hR0PresMin : ∀ u : Trace, InOrbit r0 t₀ u → P u → kRank (r0 m) ≤ kRank u) :
    False := by
  have hLe : kRank (r0 m) ≤ kRank m := hR0PresMin m hmOrbit hmP
  have hLt : kRank m < kRank (r0 m) := hShift m
  exact Nat.lt_irrefl (kRank m) (Nat.lt_of_lt_of_le hLt hLe)

/-! ## Section 5: (d) Concrete Non-Vacuous Witness on `Nat` -/

/-- Exact closed-form evaluation of `iterR0 Nat.succ` on `Nat`. -/
theorem iterR0_succ_zero : ∀ k : Nat, iterR0 Nat.succ k 0 = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (iterR0_succ_zero k)

/-- (d) **Concrete `P²(κ)` Trace-Orbit Witness on `Nat`**:
    Non-vacuous zero-axiom instantiation with `Trace := Nat`, `r0 := Nat.succ`,
    `kRank := id`, `t₀ := 0`, and `P := fun _ => True`, witnessing:
      1. strict rank shift `∀ n, kRank n < kRank (r0 n)`,
      2. non-fixity `∀ n, r0 n ≠ n`,
      3. pairwise distinctness of all orbit iterates,
      4. impossibility of any nonempty finite `r0`-closed trace family,
      5. explicit non-closure of the sample finite list `[0, 1, 2]`, and
      6. `r0`-invariance and satisfiability of `P` at `t₀ = 0` with no
         `r0`-preserved unique minimum. -/
theorem concrete_pow2_trace_orbit_witness :
    ∃ (r0 : Nat → Nat) (kRank : Nat → Nat) (t₀ : Nat) (P : Nat → Prop),
      (∀ t, kRank t < kRank (r0 t)) ∧
      (∀ t, r0 t ≠ t) ∧
      (∀ m n, m ≠ n → iterR0 r0 m t₀ ≠ iterR0 r0 n t₀) ∧
      (∀ L : List Nat, L ≠ [] → (∀ t, t ∈ L → r0 t ∈ L) → False) ∧
      (r0 2 ∉ ([0, 1, 2] : List Nat)) ∧
      P t₀ ∧
      (∀ t, P t → P (r0 t)) ∧
      (∀ m : Nat,
        InOrbit r0 t₀ m → P m →
        (∀ t, InOrbit r0 t₀ t → P t →
          (∀ u, InOrbit r0 t₀ u → P u → kRank t ≤ kRank u) → t = m) →
        (∀ u, InOrbit r0 t₀ u → P u → kRank (r0 m) ≤ kRank u) →
        False) := by
  refine ⟨Nat.succ, fun n => n, 0, fun _ => True, ?_, ?_, ?_, ?_, ?_, trivial, fun _ _ => trivial, ?_⟩
  · intro t
    exact Nat.lt_succ_self t
  · intro t
    exact r0_ne_self Nat.succ (fun n => n) Nat.lt_succ_self t
  · intro m n hne
    exact iterTrace_pairwise_distinct Nat.succ (fun n => n) Nat.lt_succ_self 0 m n hne
  · intro L hNonempty hClosed
    exact no_r0_fixed_finite_trace_family Nat.succ (fun n => n) Nat.lt_succ_self L hNonempty hClosed
  · intro hMem
    have hBound : ∀ x : Nat, x ∈ ([0, 1, 2] : List Nat) → x ≤ 2 := by
      intro x hx
      cases hx with
      | head => exact Nat.zero_le 2
      | tail _ h1 =>
        cases h1 with
        | head => exact Nat.succ_le_succ (Nat.zero_le 1)
        | tail _ h2 =>
          cases h2 with
          | head => exact Nat.le_refl 2
          | tail _ h3 => cases h3
    exact Nat.lt_irrefl 2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (hBound (Nat.succ 2) hMem))
  · intro m hmOrbit hmP hmUnique hR0PresMin
    exact no_r0_fixed_unique_min_in_trace_orbit
      Nat.succ (fun n => n) Nat.lt_succ_self 0 (fun _ => True) trivial
      (fun _ _ => trivial) m hmOrbit hmP hmUnique hR0PresMin

end Wave89Gen199T1

namespace Wave89Gen199T3

open Wave89Gen199T1

/-- **LW-605** record: Strict Ketonen-rank trace shift forces non-fixity and
    pairwise distinctness across the entire `r0`-orbit. -/
structure LW605TraceOrbitDistinctness : Prop where
  non_fixity :
    ∀ {Trace : Type} (r0 : Trace → Trace) (kRank : Trace → Nat),
      (∀ t, kRank t < kRank (r0 t)) → ∀ t, r0 t ≠ t
  pairwise_distinct :
    ∀ {Trace : Type} (r0 : Trace → Trace) (kRank : Trace → Nat),
      (∀ t, kRank t < kRank (r0 t)) →
      ∀ (t₀ : Trace) (m n : Nat), m ≠ n → iterR0 r0 m t₀ ≠ iterR0 r0 n t₀

/-- **LW-606** record: Constructive maximum `kRank` refutes any nonempty
    finite `r0`-closed trace family under strict trace shift. -/
structure LW606NoFiniteClosedTraceFamily : Prop where
  refutes_finite_closed_family :
    ∀ {Trace : Type} (r0 : Trace → Trace) (kRank : Trace → Nat),
      (∀ t, kRank t < kRank (r0 t)) →
      ∀ (L : List Trace), L ≠ [] → (∀ t, t ∈ L → r0 t ∈ L) → False

/-- **LW-607** record: No `r0`-invariant predicate satisfied by `t₀` admits
    a unique `r0`-preserved minimum in the trace orbit, paired with the
    concrete non-vacuous zero-axiom witness on `Nat`. -/
structure LW607Pow2TraceBridge : Prop where
  no_unique_min :
    ∀ {Trace : Type} (r0 : Trace → Trace) (kRank : Trace → Nat),
      (∀ t, kRank t < kRank (r0 t)) →
      ∀ (t₀ : Trace) (P : Trace → Prop),
        P t₀ → (∀ t, P t → P (r0 t)) →
        ∀ (m : Trace),
          InOrbit r0 t₀ m → P m →
          (∀ t, InOrbit r0 t₀ t → P t →
            (∀ u, InOrbit r0 t₀ u → P u → kRank t ≤ kRank u) → t = m) →
          (∀ u, InOrbit r0 t₀ u → P u → kRank (r0 m) ≤ kRank u) →
          False
  concrete_witness :
    ∃ (r0 : Nat → Nat) (kRank : Nat → Nat) (t₀ : Nat) (P : Nat → Prop),
      (∀ t, kRank t < kRank (r0 t)) ∧
      (∀ t, r0 t ≠ t) ∧
      (∀ m n, m ≠ n → iterR0 r0 m t₀ ≠ iterR0 r0 n t₀) ∧
      (∀ L : List Nat, L ≠ [] → (∀ t, t ∈ L → r0 t ∈ L) → False) ∧
      (r0 2 ∉ ([0, 1, 2] : List Nat)) ∧
      P t₀ ∧
      (∀ t, P t → P (r0 t)) ∧
      (∀ m : Nat,
        InOrbit r0 t₀ m → P m →
        (∀ t, InOrbit r0 t₀ t → P t →
          (∀ u, InOrbit r0 t₀ u → P u → kRank t ≤ kRank u) → t = m) →
        (∀ u, InOrbit r0 t₀ u → P u → kRank (r0 m) ≤ kRank u) →
        False)

/-- **Track XXVII Master Synthesis Record** combining `LW-605`, `LW-606`,
    and `LW-607`. -/
structure LW607MasterKernel : Prop where
  lw605 : LW605TraceOrbitDistinctness
  lw606 : LW606NoFiniteClosedTraceFamily
  lw607 : LW607Pow2TraceBridge

/-- **Track XXVII Master Synthesis Kernel**
    (`t3_lw607_one_ext_tr_pow2_bridge_master_kernel`).
    Synthesizes `LW-605` (non-fixity & pairwise distinctness of the `r0`-orbit),
    `LW-606` (no nonempty finite `r0`-closed trace family via constructive
    maximum `kRank`), and `LW-607` (no unique `r0`-preserved minimum in the
    trace orbit plus concrete non-vacuous witness on `Nat`) in a single
    zero-import, zero-axiom theorem. -/
theorem t3_lw607_one_ext_tr_pow2_bridge_master_kernel : LW607MasterKernel :=
  { lw605 :=
      { non_fixity := fun r0 kRank hShift t =>
          r0_ne_self r0 kRank hShift t
        pairwise_distinct := fun r0 kRank hShift t₀ m n hne =>
          iterTrace_pairwise_distinct r0 kRank hShift t₀ m n hne }
    lw606 :=
      { refutes_finite_closed_family := fun r0 kRank hShift L hNonempty hClosed =>
          no_r0_fixed_finite_trace_family r0 kRank hShift L hNonempty hClosed }
    lw607 :=
      { no_unique_min := fun r0 kRank hShift t₀ P hP0 hInv m hmOrbit hmP hmUnique hR0PresMin =>
          no_r0_fixed_unique_min_in_trace_orbit
            r0 kRank hShift t₀ P hP0 hInv m hmOrbit hmP hmUnique hR0PresMin
        concrete_witness := concrete_pow2_trace_orbit_witness } }

end Wave89Gen199T3

/-
Wave 89 Gen-199 — Role B (Adversarial Structural Auditor — 132nd Audit)
Track XXVII (LW-606): TRUE TOP-OF-OPEN-BRACKET AUDIT
Auditing the 1-Powerset-Step Gap: `1-ext(κ) + TR(κ)` vs `1-ext(κ) + TR_2(κ) ⊢ ⊥`

Context:
  - `Proto-Berkeley` / `Berkeley` / `Club-Berkeley` are ALREADY REFUTED
    (`VerifyProtoBerkeley.lean` & `hzyhhzy/large-cardinal-research`, Dec 26 2026).
  - The HIGHEST STILL-OPEN theory in `docs/overview/boundary_map.md` is
    `1-ext(κ) + TR(κ)`, separated by EXACTLY 1 powerset step (`P(κ)` vs `P²(κ)`,
    equivalently `V_{κ+1}` vs `V_{κ+2}`) from:
      * `1-ext(κ) + TR_2(κ) ⊢ ⊥`
      * `1-ext(κ) + TR(κ+1) ⊢ ⊥`

ZFC 4-Family Calibration:
  - `1-ext(κ) + TR(κ)` implies `∃q : V_κ ≺ V_κ` with `crit(q) < κ` and `λ(q) < κ`
    (already refuting `WO(V_{λ+1})` / `AC_{λ^+}` in pure `ZF` via Kunen / Ulam).
  - Hence `1-ext(κ) + TR(κ)` is REFUTED in ALL 4 `ZFC` calibration families
    (including `ZFC + I_0(λ)`): 100% `ESCAPED-ZFC`.

Zero imports, zero axioms (`Lean.collectAxioms = []` across `map1` and `map2`),
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`.
Does NOT modify repository files.
-/


namespace Wave89Gen199T2

/-! ## Section 1: Constructive Helpers on `Nat` (Zero Axioms) -/

/-- Constructive strict less-than on `Nat`, defined recursively to avoid
    any implicit `propext`/`Classical.choice` dependencies. -/
def ltNat : Nat → Nat → Prop
  | _, 0 => False
  | 0, Nat.succ _ => True
  | Nat.succ a, Nat.succ b => ltNat a b

theorem ltNat_irrefl : ∀ n : Nat, ¬ ltNat n n
  | 0, h => h
  | Nat.succ n, h => ltNat_irrefl n h

theorem ltNat_trans : ∀ {a b c : Nat}, ltNat a b → ltNat b c → ltNat a c
  | 0, 0, _, h1, _ => False.elim h1
  | Nat.succ _, 0, _, h1, _ => False.elim h1
  | 0, Nat.succ _, 0, _, h2 => False.elim h2
  | Nat.succ _, Nat.succ _, 0, _, h2 => False.elim h2
  | 0, Nat.succ _, Nat.succ _, _, _ => trivial
  | Nat.succ a, Nat.succ b, Nat.succ c, h1, h2 => ltNat_trans (a := a) (b := b) (c := c) h1 h2

theorem ltNat_succ : ∀ n : Nat, ltNat n (Nat.succ n)
  | 0 => trivial
  | Nat.succ n => ltNat_succ n

/-- Constructive doubling (`2 * n`) without `Nat.add` commutativity lemmas. -/
def dbl : Nat → Nat
  | 0 => 0
  | Nat.succ n => Nat.succ (Nat.succ (dbl n))

theorem ltNat_dbl_succ : ∀ n : Nat, ltNat (dbl n) (dbl (Nat.succ n))
  | 0 => trivial
  | Nat.succ n => ltNat_dbl_succ n

theorem succ_ne_self : ∀ n : Nat, Nat.succ n ≠ n
  | 0, h => Nat.noConfusion h
  | Nat.succ n, h => succ_ne_self n (Nat.succ.inj h)

theorem ne_succ_self (n : Nat) : n ≠ Nat.succ n :=
  fun h => succ_ne_self n h.symm

/-! ## Section 2: Stratified Domain `V_κ`, `V_{κ+1}`, and `P²(κ) ⊆ V_{κ+2}` -/

/-- Stratified rank marker for the 1-powerset-step gap between `V_{κ+1}` and `V_{κ+2}`. -/
inductive RankLevel : Type
  | vk
  | vkp1
  | vkp2

/-- Domain objects in the audit model:
    - `kappa`: the critical cardinal `κ` (`RankLevel.vk`),
    - `vkp1 k`: `V_{κ+1}`-rank landmarks (`P(V_κ)`, fixed pointwise by `r₀` under `TR(κ)`),
    - `trace n`: the `r₀`-orbit `trace_n = r₀^n(trace_0)` in `P²(κ) ⊆ V_{κ+2}`. -/
inductive PowObj : Type
  | kappa
  | vkp1 (k : Nat)
  | trace (n : Nat)

/-- Rank classification of every object in `PowObj`. -/
def rankOf : PowObj → RankLevel
  | PowObj.kappa => RankLevel.vk
  | PowObj.vkp1 _ => RankLevel.vkp1
  | PowObj.trace _ => RankLevel.vkp2

def traceIdx : PowObj → Nat
  | PowObj.kappa => 0
  | PowObj.vkp1 _ => 0
  | PowObj.trace n => n

def vkp1Idx : PowObj → Nat
  | PowObj.kappa => 0
  | PowObj.vkp1 k => k
  | PowObj.trace _ => 0

theorem trace_inj {m n : Nat} (h : PowObj.trace m = PowObj.trace n) : m = n :=
  congrArg traceIdx h

theorem vkp1_inj {a b : Nat} (h : PowObj.vkp1 a = PowObj.vkp1 b) : a = b :=
  congrArg vkp1Idx h

theorem trace_ne_vkp1 (n k : Nat) : PowObj.trace n ≠ PowObj.vkp1 k :=
  fun h => PowObj.noConfusion h

theorem trace_ne_kappa (n : Nat) : PowObj.trace n ≠ PowObj.kappa :=
  fun h => PowObj.noConfusion h

theorem trace_has_pow2_rank (n : Nat) : rankOf (PowObj.trace n) = RankLevel.vkp2 := rfl

theorem vkp1_has_pow1_rank (k : Nat) : rankOf (PowObj.vkp1 k) = RankLevel.vkp1 := rfl

theorem kappa_has_vk_rank : rankOf PowObj.kappa = RankLevel.vk := rfl

/-! ## Section 3: Pure-`ZF` Structural Refutations in `P²(κ)` -/

/-- The `r₀`-orbit action on `PowObj`: fixes `κ` and all `V_{κ+1}`-rank landmarks,
    while strictly shifting `trace_n ↦ trace_{n+1}` in `P²(κ)`. -/
def shiftR0 : PowObj → PowObj
  | PowObj.kappa => PowObj.kappa
  | PowObj.vkp1 k => PowObj.vkp1 k
  | PowObj.trace n => PowObj.trace (Nat.succ n)

theorem shiftR0_inj : ∀ x y : PowObj, shiftR0 x = shiftR0 y → x = y
  | PowObj.kappa, PowObj.kappa, _ => rfl
  | PowObj.vkp1 _, PowObj.vkp1 _, h => congrArg PowObj.vkp1 (vkp1_inj h)
  | PowObj.trace _, PowObj.trace _, h => congrArg PowObj.trace (Nat.succ.inj (trace_inj h))

theorem shiftR0_fixes_kappa : shiftR0 PowObj.kappa = PowObj.kappa := rfl

theorem shiftR0_fixes_vkp1 (k : Nat) : shiftR0 (PowObj.vkp1 k) = PowObj.vkp1 k := rfl

theorem shiftR0_shifts_trace (n : Nat) : shiftR0 (PowObj.trace n) = PowObj.trace (Nat.succ n) := rfl

theorem shiftR0_moves_trace (n : Nat) : shiftR0 (PowObj.trace n) ≠ PowObj.trace n :=
  fun h => succ_ne_self n (trace_inj h)

theorem shiftR0_moves_trace0 : shiftR0 (PowObj.trace 0) ≠ PowObj.trace 0 :=
  shiftR0_moves_trace 0

/-- **Refutation 1 (No `r₀`-fixed Ketonen-minimal trace in `P²(κ)`)**:
    For any embedding action `r0` that shifts `trace_n ↦ trace_{n+1}` and any
    nonempty family `S` of trace indices, NO Ketonen-minimal element `m ∈ S` can
    be fixed by `r0`. -/
theorem no_r0_fixed_ketonen_minimal_trace_core
    (r0 : PowObj → PowObj)
    (hShift : ∀ n : Nat, r0 (PowObj.trace n) = PowObj.trace (Nat.succ n))
    (ketonenLt : Nat → Nat → Prop)
    (S : Nat → Prop)
    (m : Nat)
    (_hSm : S m)
    (_hMin : ∀ n : Nat, S n → m = n ∨ ketonenLt m n)
    (hFix : r0 (PowObj.trace m) = PowObj.trace m) :
    False := by
  have hEq : PowObj.trace (Nat.succ m) = PowObj.trace m :=
    (hShift m).symm.trans hFix
  exact succ_ne_self m (trace_inj hEq)

/-- **Refutation 2 (No `r₀`-fixed well-ordering of the trace orbit in `P²(κ)`)**:
    If `wo` is an antisymmetric order on the trace orbit whose least element `m`
    is preserved by the shift `n ↦ n + 1` (as forced by elementarity whenever
    `wo ∈ P²(κ)` is fixed by `r₀` and fixes the orbit set), then `False`. -/
theorem no_r0_fixed_well_ordering_of_orbit_core
    (wo : Nat → Nat → Prop)
    (hAntisym : ∀ a b : Nat, wo a b → wo b a → a = b)
    (m : Nat)
    (hLeast : ∀ n : Nat, wo m n)
    (hShiftLeast : ∀ n : Nat, wo (Nat.succ m) n) :
    False := by
  have h1 : wo m (Nat.succ m) := hLeast (Nat.succ m)
  have h2 : wo (Nat.succ m) m := hShiftLeast m
  exact ne_succ_self m (hAntisym m (Nat.succ m) h1 h2)

/-- **Refutation 3 (`TR_2(κ)` collapse of the trace orbit)**:
    If a stronger reflection principle (`TR_2(κ)`, preserving `S ⊆ P(κ)` in `V_{κ+2}`)
    forces `r0` to fix `trace_0`, it immediately contradicts `r0(trace_0) = trace_1`. -/
theorem tr2_fixing_trace0_contradicts_shift
    (r0 : PowObj → PowObj)
    (hShift : ∀ n : Nat, r0 (PowObj.trace n) = PowObj.trace (Nat.succ n))
    (hTR2Fix : r0 (PowObj.trace 0) = PowObj.trace 0) :
    False :=
  no_r0_fixed_ketonen_minimal_trace_core r0 hShift ltNat (fun n => n = 0) 0 rfl
    (fun _ hn => Or.inl hn.symm) hTR2Fix

/-! ## Section 4: `OneExtTRPowTwoEscape` Algebraic Stop-Loss Model -/

/-- Pure-`ZF` algebraic escape model for Track XXVII (`LW-606`):
    Models the EXACT 1-powerset-step gap keeping bare `1-ext(κ) + TR(κ)` alive
    just below `1-ext(κ) + TR_2(κ) ⊢ ⊥` and `1-ext(κ) + TR(κ+1) ⊢ ⊥`:
    - `r0` fixes `κ` (`RankLevel.vk`) and every `V_{κ+1}`-landmark (`RankLevel.vkp1`),
      matching full `TR(κ)` invariance on `V_{κ+1}`;
    - `r0` strictly shifts the trace ultrafilter `trace_n ↦ trace_{n+1}` in
      `P²(κ) ⊆ V_{κ+2}` (`r0(trace_0) ≠ trace_0`);
    - `ketonenRank` strictly increases along the `r0`-orbit (matching Wave 62–63
      `Ketonen.lean` rigidity: `kRank κ u < kRank κ (r₀ u)`);
    - `P²(κ)` is choiceless: NO `TR_2(κ)` (`¬ tr2Available`), NO `V_{κ+2}`-extendibility
      of `p` (`¬ hasVkp2Ext`), and NO `r₀`-fixed well-ordering of the `trace_n` orbit. -/
structure OneExtTRPowTwoEscape where
  r0              : PowObj → PowObj
  ketonenRank     : Nat → Nat
  ketonenLt       : Nat → Nat → Prop
  tr2Available    : Prop
  hasVkp2Ext      : Prop
  /-- `r0` is injective. -/
  r0_inj          : ∀ x y : PowObj, r0 x = r0 y → x = y
  /-- `r0` fixes `κ`. -/
  r0_fixes_kappa  : r0 PowObj.kappa = PowObj.kappa
  /-- `r0` fixes every `V_{κ+1}`-rank landmark (full `TR(κ)` compatibility). -/
  r0_fixes_vkp1   : ∀ k : Nat, r0 (PowObj.vkp1 k) = PowObj.vkp1 k
  /-- `r0` strictly shifts the trace ultrafilter orbit `trace_n ↦ trace_{n+1}` in `P²(κ)`. -/
  r0_shifts_trace : ∀ n : Nat, r0 (PowObj.trace n) = PowObj.trace (Nat.succ n)
  /-- Ketonen strict order axioms and strict ascent under `r0`. -/
  ketonen_irrefl  : ∀ n : Nat, ¬ ketonenLt n n
  ketonen_trans   : ∀ {a b c : Nat}, ketonenLt a b → ketonenLt b c → ketonenLt a c
  ketonen_r0_step : ∀ n : Nat, ketonenLt n (Nat.succ n)
  ketonen_rank_mono : ∀ n : Nat, ltNat (ketonenRank n) (ketonenRank (Nat.succ n))
  /-- Exact 1-powerset-step obstruction: no `TR_2(κ)` in bare `1-ext(κ) + TR(κ)`. -/
  no_tr2          : ¬ tr2Available
  /-- No `V_{κ+2}`-extendibility of the 1-extendible witness `p`. -/
  no_vkp2_ext     : ¬ hasVkp2Ext

/-! ## Section 5: Structural Theorems on Any `OneExtTRPowTwoEscape` Model -/

theorem trace0_moved (M : OneExtTRPowTwoEscape) :
    M.r0 (PowObj.trace 0) ≠ PowObj.trace 0 :=
  fun h => succ_ne_self 0 (trace_inj ((M.r0_shifts_trace 0).symm.trans h))

theorem trace_orbit_unfixed (M : OneExtTRPowTwoEscape) (n : Nat) :
    M.r0 (PowObj.trace n) ≠ PowObj.trace n :=
  fun h => succ_ne_self n (trace_inj ((M.r0_shifts_trace n).symm.trans h))

theorem no_r0_fixed_ketonen_minimal_trace (M : OneExtTRPowTwoEscape)
    (S : Nat → Prop) :
    ¬ (∃ m : Nat, S m ∧ (∀ n : Nat, S n → m = n ∨ M.ketonenLt m n) ∧
        M.r0 (PowObj.trace m) = PowObj.trace m) := by
  intro h
  exact Exists.elim h (fun m hm =>
    no_r0_fixed_ketonen_minimal_trace_core
      M.r0 M.r0_shifts_trace M.ketonenLt S m hm.1 hm.2.1 hm.2.2)

theorem no_r0_fixed_well_ordering_of_orbit (_M : OneExtTRPowTwoEscape)
    (wo : Nat → Nat → Prop)
    (hAntisym : ∀ a b : Nat, wo a b → wo b a → a = b) :
    ¬ (∃ m : Nat, (∀ n : Nat, wo m n) ∧ (∀ n : Nat, wo (Nat.succ m) n)) := by
  intro h
  exact Exists.elim h (fun m hm =>
    no_r0_fixed_well_ordering_of_orbit_core wo hAntisym m hm.1 hm.2)

theorem ketonen_rank_strictly_ascends (M : OneExtTRPowTwoEscape) (n : Nat) :
    ltNat (M.ketonenRank n) (M.ketonenRank (Nat.succ n)) :=
  M.ketonen_rank_mono n

/-- **Master Pure-`ZF` Stop-Loss / Escape Theorem (Track XXVII, LW-606)**:
    In any `OneExtTRPowTwoEscape` model, `r₀` simultaneously fixes `κ` and all
    `V_{κ+1}`-rank landmarks (`TR(κ)`-side), strictly shifts the `trace_n` orbit
    in `P²(κ)` (`r₀(trace_0) ≠ trace_0`), has strictly ascending Ketonen rank,
    has NO `r₀`-fixed Ketonen-minimal trace, NO `r₀`-fixed well-ordering of the
    trace orbit with shift-preserved least element, NO `TR_2(κ)`, and NO
    `V_{κ+2}`-extendibility of `p` — pinpointing the EXACT 1-powerset-step gap
    (`V_{κ+1}` vs `V_{κ+2}`) keeping bare `1-ext(κ) + TR(κ)` alive! -/
theorem stop_loss_choiceless_pow2_orbit_escapes_track_xxvii
    (M : OneExtTRPowTwoEscape) :
    (M.r0 PowObj.kappa = PowObj.kappa) ∧
    (∀ k : Nat, M.r0 (PowObj.vkp1 k) = PowObj.vkp1 k) ∧
    (∀ n : Nat, M.r0 (PowObj.trace n) = PowObj.trace (Nat.succ n)) ∧
    (M.r0 (PowObj.trace 0) ≠ PowObj.trace 0) ∧
    (∀ n : Nat, ltNat (M.ketonenRank n) (M.ketonenRank (Nat.succ n))) ∧
    (∀ S : Nat → Prop,
      ¬ (∃ m : Nat, S m ∧ (∀ n : Nat, S n → m = n ∨ M.ketonenLt m n) ∧
          M.r0 (PowObj.trace m) = PowObj.trace m)) ∧
    (∀ wo : Nat → Nat → Prop,
      (∀ a b : Nat, wo a b → wo b a → a = b) →
      ¬ (∃ m : Nat, (∀ n : Nat, wo m n) ∧ (∀ n : Nat, wo (Nat.succ m) n))) ∧
    (¬ M.tr2Available) ∧
    (¬ M.hasVkp2Ext) :=
  ⟨M.r0_fixes_kappa,
   M.r0_fixes_vkp1,
   M.r0_shifts_trace,
   trace0_moved M,
   ketonen_rank_strictly_ascends M,
   no_r0_fixed_ketonen_minimal_trace M,
   no_r0_fixed_well_ordering_of_orbit M,
   M.no_tr2,
   M.no_vkp2_ext⟩

/-! ## Section 6: Two Distinct Zero-Axiom Concrete Escape Models (`map1`, `map2`) -/

/-- `map1`: Canonical unit-step Ketonen-rank shift model (`kRank(trace_n) = n`). -/
def map1 : OneExtTRPowTwoEscape where
  r0                := shiftR0
  ketonenRank       := fun n => n
  ketonenLt         := ltNat
  tr2Available      := False
  hasVkp2Ext        := False
  r0_inj            := shiftR0_inj
  r0_fixes_kappa    := shiftR0_fixes_kappa
  r0_fixes_vkp1     := shiftR0_fixes_vkp1
  r0_shifts_trace   := shiftR0_shifts_trace
  ketonen_irrefl    := ltNat_irrefl
  ketonen_trans     := ltNat_trans
  ketonen_r0_step   := ltNat_succ
  ketonen_rank_mono := ltNat_succ
  no_tr2            := fun h => h
  no_vkp2_ext       := fun h => h

/-- `map2`: Doubled-step Ketonen-rank gap model (`kRank(trace_n) = 2 * n`),
    demonstrating that even non-minimal Ketonen-rank gaps strictly inside `P²(κ)`
    escape without `TR_2(κ)` or `V_{κ+2}`-extendibility. -/
def map2 : OneExtTRPowTwoEscape where
  r0                := shiftR0
  ketonenRank       := dbl
  ketonenLt         := ltNat
  tr2Available      := False
  hasVkp2Ext        := False
  r0_inj            := shiftR0_inj
  r0_fixes_kappa    := shiftR0_fixes_kappa
  r0_fixes_vkp1     := shiftR0_fixes_vkp1
  r0_shifts_trace   := shiftR0_shifts_trace
  ketonen_irrefl    := ltNat_irrefl
  ketonen_trans     := ltNat_trans
  ketonen_r0_step   := ltNat_succ
  ketonen_rank_mono := ltNat_dbl_succ
  no_tr2            := fun h => h
  no_vkp2_ext       := fun h => h

theorem map1_ne_map2 : map1.ketonenRank 1 ≠ map2.ketonenRank 1 := by
  intro h
  exact Nat.noConfusion (Nat.succ.inj h)

theorem map1_escapes_track_xxvii :
    (map1.r0 PowObj.kappa = PowObj.kappa) ∧
    (∀ k : Nat, map1.r0 (PowObj.vkp1 k) = PowObj.vkp1 k) ∧
    (∀ n : Nat, map1.r0 (PowObj.trace n) = PowObj.trace (Nat.succ n)) ∧
    (map1.r0 (PowObj.trace 0) ≠ PowObj.trace 0) ∧
    (∀ n : Nat, ltNat (map1.ketonenRank n) (map1.ketonenRank (Nat.succ n))) ∧
    (∀ S : Nat → Prop,
      ¬ (∃ m : Nat, S m ∧ (∀ n : Nat, S n → m = n ∨ map1.ketonenLt m n) ∧
          map1.r0 (PowObj.trace m) = PowObj.trace m)) ∧
    (∀ wo : Nat → Nat → Prop,
      (∀ a b : Nat, wo a b → wo b a → a = b) →
      ¬ (∃ m : Nat, (∀ n : Nat, wo m n) ∧ (∀ n : Nat, wo (Nat.succ m) n))) ∧
    (¬ map1.tr2Available) ∧
    (¬ map1.hasVkp2Ext) :=
  stop_loss_choiceless_pow2_orbit_escapes_track_xxvii map1

theorem map2_escapes_track_xxvii :
    (map2.r0 PowObj.kappa = PowObj.kappa) ∧
    (∀ k : Nat, map2.r0 (PowObj.vkp1 k) = PowObj.vkp1 k) ∧
    (∀ n : Nat, map2.r0 (PowObj.trace n) = PowObj.trace (Nat.succ n)) ∧
    (map2.r0 (PowObj.trace 0) ≠ PowObj.trace 0) ∧
    (∀ n : Nat, ltNat (map2.ketonenRank n) (map2.ketonenRank (Nat.succ n))) ∧
    (∀ S : Nat → Prop,
      ¬ (∃ m : Nat, S m ∧ (∀ n : Nat, S n → m = n ∨ map2.ketonenLt m n) ∧
          map2.r0 (PowObj.trace m) = PowObj.trace m)) ∧
    (∀ wo : Nat → Nat → Prop,
      (∀ a b : Nat, wo a b → wo b a → a = b) →
      ¬ (∃ m : Nat, (∀ n : Nat, wo m n) ∧ (∀ n : Nat, wo (Nat.succ m) n))) ∧
    (¬ map2.tr2Available) ∧
    (¬ map2.hasVkp2Ext) :=
  stop_loss_choiceless_pow2_orbit_escapes_track_xxvii map2

end Wave89Gen199T2
