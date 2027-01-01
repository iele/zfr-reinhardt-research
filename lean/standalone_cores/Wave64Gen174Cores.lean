/-
  Wave64Gen174Cores.lean — 184th Standalone Zero-Axiom Core (`v2.69.0-gen174`, Stage 2 / Direction C, `LW-530`–`LW-532`, 107th Audit)
  Namespaces:
    - `Wave64Gen174T1`: Constructive `TwinSeries` seed recursion, Ketonen-rigidity simultaneous list fixation, & `TwoTarget + OmegaListPass → False`
    - `Wave64Gen174T2`: 107th Adversarial Structural Audit finite/countable countermodels calibrating the exact 2 gaps (Gap 1: finite-prefix vs. full `ω`-list passing; Gap 2: single-target ceiling failure) & threshold verification
    - `Wave64Gen174T3`: Unbounded-target rank ceiling supply & `t3_lw532_gen174_master_synthesis_kernel`
  Zero imports, zero `sorry`, strictly `[]` axioms across `map₁` and `map₂`.
-/

/-
Wave 64 Gen-174 (Stage 2 / Direction C, Role C / LW-532)
Zero-Import, Zero-Axiom Constructive Kernel (`collectAxioms = []`)

Strictly free of `propext`, `funext`, `Classical.choice`, `Quot.sound`, `sorry`.
Uses `set_option genInjectivity false` inside namespaces declaring structures.
-/

namespace Wave64Gen174T1

set_option genInjectivity false

/-- A ceiling-bounded pair `(d, e)` over carrier `U` with base seed `H1 < H2`
and rank function `kRank` preserved strictly below `H2`. -/
structure CeilingBoundedPair (U : Type u) where
  H1 : Nat
  H2 : Nat
  h1_lt_h2 : H1 < H2
  kRank : U → Nat
  d : U → U
  trace_e : Nat → U
  ceiling_bound : ∀ x : Nat, x < H2 → kRank (d (trace_e x)) < H2

/-- Constructive `Nat`-indexed seed recursion for `b : Nat → Nat`. -/
def seedB {U : Type u} (P : CeilingBoundedPair U) : Nat → Nat
  | 0 => P.H1
  | n + 1 => P.kRank (P.d (P.trace_e (seedB P n)))

/-- Constructive `Nat`-indexed trace recursion for `s : Nat → U`. -/
def seedS {U : Type u} (P : CeilingBoundedPair U) (n : Nat) : U :=
  P.trace_e (seedB P n)

/-- Output bundle of the constructive TwinSeries seed recursion. -/
structure TwinSeries {U : Type u} (P : CeilingBoundedPair U) where
  b : Nat → Nat
  s : Nat → U
  b_zero : b 0 = P.H1
  b_lt_H2 : ∀ n : Nat, b n < P.H2
  b_succ : ∀ n : Nat, b (n + 1) = P.kRank (P.d (s n))
  s_eq : ∀ n : Nat, s n = P.trace_e (b n)

/-- Constructive `Nat`-indexed proof that `seedB P n < P.H2` for all `n`. -/
theorem seedB_lt_H2 {U : Type u} (P : CeilingBoundedPair U) :
    ∀ n : Nat, seedB P n < P.H2
  | 0 => P.h1_lt_h2
  | n + 1 => P.ceiling_bound (seedB P n) (seedB_lt_H2 P n)

/-- `t1_twin_series_seed_recursion`:
Constructive `Nat`-indexed recursion building `b : Nat → Nat` and `s : Nat → U`
with `b 0 = H1`, `b n < H2`, `b (n+1) = kRank (d (s n))`, `s n = trace_e (b n)`
from any ceiling-bounded pair `(d, e)`. -/
def t1_twin_series_seed_recursion {U : Type u} (P : CeilingBoundedPair U) :
    TwinSeries P where
  b := seedB P
  s := seedS P
  b_zero := rfl
  b_lt_H2 := seedB_lt_H2 P
  b_succ := fun _ => rfl
  s_eq := fun _ => rfl

/-- Constructive prefix list of transported elements `d (s 0), ..., d (s (k-1))`. -/
def transportedPrefix {U : Type u} (P : CeilingBoundedPair U) (ts : TwinSeries P) :
    Nat → List U
  | 0 => []
  | k + 1 => P.d (ts.s k) :: transportedPrefix P ts k

/-- Elementary list map (avoids any hidden axiom dependencies). -/
def listMap {α : Type u} {β : Type v} (f : α → β) : List α → List β
  | [] => []
  | a :: as => f a :: listMap f as

/-- Data for an `ω`-pass `t` inducing `r = e(t)` and action `rU` on `U`,
together with Ketonen rigidity from fixing `H1`. -/
structure OmegaPassData {U : Type u} (P : CeilingBoundedPair U) (ts : TwinSeries P) where
  r : Nat → Nat
  rU : U → U
  pass_fixes_seed : ∀ n : Nat, r (ts.b n) = ts.b n
  ketonen_rigidity : r P.H1 = P.H1 → ∀ n : Nat, rU (P.d (ts.s n)) = P.d (ts.s n)

/-- Output bundle showing simultaneous fixation of all seeds `b n`, base seed `H1`,
every transported point `d (s n)`, and every transported prefix list `d(s)`. -/
structure OmegaPassFixation {U : Type u} (P : CeilingBoundedPair U)
    (ts : TwinSeries P) (Ω : OmegaPassData P ts) where
  fixes_all_b : ∀ n : Nat, Ω.r (ts.b n) = ts.b n
  fixes_H1 : Ω.r P.H1 = P.H1
  fixes_all_d_s : ∀ n : Nat, Ω.rU (P.d (ts.s n)) = P.d (ts.s n)
  fixes_transported_prefix :
    ∀ k : Nat, listMap Ω.rU (transportedPrefix P ts k) = transportedPrefix P ts k

/-- Constructive proof that pointwise fixation of `d (s n)` fixes the entire
transported prefix list `transportedPrefix P ts k`. -/
theorem map_fixes_transportedPrefix {U : Type u} (P : CeilingBoundedPair U)
    (ts : TwinSeries P) (rU : U → U)
    (hAll : ∀ n : Nat, rU (P.d (ts.s n)) = P.d (ts.s n)) :
    ∀ k : Nat, listMap rU (transportedPrefix P ts k) = transportedPrefix P ts k
  | 0 => rfl
  | k + 1 =>
    let ih := map_fixes_transportedPrefix P ts rU hAll k
    let hHead := hAll k
    congrArg (fun x => x :: listMap rU (transportedPrefix P ts k)) hHead |>.trans
      (congrArg (fun xs => P.d (ts.s k) :: xs) ih)

/-- `t1_omega_pass_fixes_all_seeds_and_transported_list`:
Constructive proof that if `t` passes all `s n`, then `r = e(t)` fixes every `b n`,
hence fixes `H1`, hence by Ketonen rigidity fixes every `d (s n)` and the entire
transported list `d(s)`. -/
theorem t1_omega_pass_fixes_all_seeds_and_transported_list
    {U : Type u} (P : CeilingBoundedPair U) (ts : TwinSeries P)
    (Ω : OmegaPassData P ts) : OmegaPassFixation P ts Ω :=
  let hH1 : Ω.r P.H1 = P.H1 :=
    (congrArg Ω.r ts.b_zero.symm).trans ((Ω.pass_fixes_seed 0).trans ts.b_zero)
  let hDs : ∀ n : Nat, Ω.rU (P.d (ts.s n)) = P.d (ts.s n) :=
    Ω.ketonen_rigidity hH1
  { fixes_all_b := Ω.pass_fixes_seed
    fixes_H1 := hH1
    fixes_all_d_s := hDs
    fixes_transported_prefix := map_fixes_transportedPrefix P ts Ω.rU hDs }

/-- Definable least-element witness moved by `rU` while lying in the transported list `d(s)`. -/
structure TwoTargetWitness {U : Type u} (P : CeilingBoundedPair U)
    (ts : TwinSeries P) (Ω : OmegaPassData P ts) where
  x0 : U
  idx : Nat
  x0_eq : x0 = P.d (ts.s idx)
  moves_x0 : Ω.rU x0 = x0 → False

/-- `t1_two_target_list_passing_refutation`:
Constructive `False` from `r` fixing `H1` and `d(s)` while moving the definable
least element `x0`. -/
theorem t1_two_target_list_passing_refutation
    {U : Type u} (P : CeilingBoundedPair U) (ts : TwinSeries P)
    (Ω : OmegaPassData P ts)
    (_hFixH1 : Ω.r P.H1 = P.H1)
    (hFixDs : ∀ n : Nat, Ω.rU (P.d (ts.s n)) = P.d (ts.s n))
    (W : TwoTargetWitness P ts Ω) : False :=
  let hFixed : Ω.rU W.x0 = W.x0 :=
    (congrArg Ω.rU W.x0_eq).trans ((hFixDs W.idx).trans W.x0_eq.symm)
  W.moves_x0 hFixed

/-- Convenience wrapper taking `OmegaPassFixation` directly. -/
theorem t1_two_target_list_passing_refutation_of_fixation
    {U : Type u} (P : CeilingBoundedPair U) (ts : TwinSeries P)
    (Ω : OmegaPassData P ts)
    (fix : OmegaPassFixation P ts Ω)
    (W : TwoTargetWitness P ts Ω) : False :=
  t1_two_target_list_passing_refutation P ts Ω fix.fixes_H1 fix.fixes_all_d_s W

end Wave64Gen174T1


namespace Wave64Gen174T3

set_option genInjectivity false

/-- Pure constructive boolean-branch maximum on `Nat`. -/
def natMaxC (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

/-- Pure constructive `Nat.ble` soundness: if `Nat.ble a b = true` then `a ≤ b`. -/
theorem le_of_ble_true : ∀ (a b : Nat), Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => Nat.succ_le_succ (le_of_ble_true a b h)

/-- Pure constructive `Nat.ble` soundness: if `Nat.ble a b = false` then `b ≤ a`. -/
theorem le_of_ble_false : ∀ (a b : Nat), Nat.ble a b = false → b ≤ a
  | 0, _, h => by cases h
  | _ + 1, 0, _ => Nat.zero_le _
  | a + 1, b + 1, h => Nat.succ_le_succ (le_of_ble_false a b h)

/-- `a ≤ natMaxC a b`. -/
theorem le_natMaxC_left (a b : Nat) : a ≤ natMaxC a b := by
  unfold natMaxC
  cases h : Nat.ble a b with
  | true => exact le_of_ble_true a b h
  | false => exact Nat.le_refl a

/-- `b ≤ natMaxC a b`. -/
theorem le_natMaxC_right (a b : Nat) : b ≤ natMaxC a b := by
  unfold natMaxC
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false => exact le_of_ble_false a b h

/-- Constructive maximum over the prefix `0, ..., len - 1` of a rank table. -/
def maxRankTable (table : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natMaxC (maxRankTable table n) (table n)

/-- Every entry `table i` with `i < len` is bounded by `maxRankTable table len`. -/
theorem table_le_maxRankTable (table : Nat → Nat) :
    ∀ (len i : Nat), i < len → table i ≤ maxRankTable table len
  | 0, _, h => nomatch h
  | n + 1, i, h =>
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | Or.inl hlt =>
      Nat.le_trans (table_le_maxRankTable table n i hlt)
        (le_natMaxC_left (maxRankTable table n) (table n))
    | Or.inr heq =>
      heq ▸ le_natMaxC_right (maxRankTable table n) (table n)

/-- Witness of a ceiling `H2` strictly above `H1` and every entry of a bounded rank table. -/
structure RankCeiling (H1 : Nat) (table : Nat → Nat) (len : Nat) where
  H2 : Nat
  h1_lt_H2 : H1 < H2
  table_lt_H2 : ∀ i : Nat, i < len → table i < H2

/-- `t3_unbounded_targets_supply_kRank_ceiling`:
Constructive proof that unbounded targets `∀ M, { H2 : Nat // M < H2 }` always supply
a ceiling `H2` strictly above `H1` and strictly above any bounded rank table on `0..len-1`. -/
def t3_unbounded_targets_supply_kRank_ceiling
    (unbounded : ∀ M : Nat, { H2 : Nat // M < H2 })
    (H1 : Nat) (table : Nat → Nat) (len : Nat) :
    RankCeiling H1 table len :=
  let M : Nat := natMaxC H1 (maxRankTable table len)
  let ⟨H2, hM_lt_H2⟩ := unbounded M
  { H2 := H2
    h1_lt_H2 := Nat.lt_of_le_of_lt (le_natMaxC_left H1 (maxRankTable table len)) hM_lt_H2
    table_lt_H2 := fun i hi =>
      Nat.lt_of_le_of_lt
        (Nat.le_trans (table_le_maxRankTable table len i hi)
          (le_natMaxC_right H1 (maxRankTable table len)))
        hM_lt_H2 }

/-- Input bundle for the master Wave 64 Gen-174 synthesis theorem. -/
structure MasterInput (U : Type u) where
  unbounded : ∀ M : Nat, { H2 : Nat // M < H2 }
  H1 : Nat
  rankTable : Nat → Nat
  tableLen : Nat
  kRank : U → Nat
  d : U → U
  trace_e : Nat → U
  /-- For any ceiling `H2` above `H1` and the rank table, the pair `(d, trace_e)` is
  ceiling-bounded at `H2`. -/
  mkCeilingBound :
    ∀ C : RankCeiling H1 rankTable tableLen,
      ∀ x : Nat, x < C.H2 → kRank (d (trace_e x)) < C.H2
  /-- For any resulting `CeilingBoundedPair` and `TwinSeries`, an `ω`-pass exists. -/
  mkOmegaPass :
    ∀ (P : Wave64Gen174T1.CeilingBoundedPair U) (ts : Wave64Gen174T1.TwinSeries P),
      Wave64Gen174T1.OmegaPassData P ts
  /-- For any resulting `TwinSeries` and `OmegaPassData`, a two-target witness moves `x0`. -/
  mkTwoTarget :
    ∀ (P : Wave64Gen174T1.CeilingBoundedPair U)
      (ts : Wave64Gen174T1.TwinSeries P)
      (Ω : Wave64Gen174T1.OmegaPassData P ts),
      Wave64Gen174T1.TwoTargetWitness P ts Ω

/-- `t3_lw532_gen174_master_synthesis_kernel`:
Master `[]`-axiom theorem synthesizing:
1. Unbounded targets supplying a `kRank` ceiling `H2` above `H1` and the rank table;
2. Constructive `TwinSeries` seed recursion (`b`, `s`);
3. Simultaneous seed and transported-list fixation via Ketonen rigidity; and
4. The `TwoTarget + OmegaListPass → False` refutation. -/
theorem t3_lw532_gen174_master_synthesis_kernel {U : Type u} (I : MasterInput U) :
    False :=
  let C : RankCeiling I.H1 I.rankTable I.tableLen :=
    t3_unbounded_targets_supply_kRank_ceiling I.unbounded I.H1 I.rankTable I.tableLen
  let P : Wave64Gen174T1.CeilingBoundedPair U :=
    { H1 := I.H1
      H2 := C.H2
      h1_lt_h2 := C.h1_lt_H2
      kRank := I.kRank
      d := I.d
      trace_e := I.trace_e
      ceiling_bound := I.mkCeilingBound C }
  let ts : Wave64Gen174T1.TwinSeries P :=
    Wave64Gen174T1.t1_twin_series_seed_recursion P
  let Ω : Wave64Gen174T1.OmegaPassData P ts :=
    I.mkOmegaPass P ts
  let fix : Wave64Gen174T1.OmegaPassFixation P ts Ω :=
    Wave64Gen174T1.t1_omega_pass_fixes_all_seeds_and_transported_list P ts Ω
  let W : Wave64Gen174T1.TwoTargetWitness P ts Ω :=
    I.mkTwoTarget P ts Ω
  Wave64Gen174T1.t1_two_target_list_passing_refutation_of_fixation P ts Ω fix W

end Wave64Gen174T3

/-!
Wave 64 Gen-174 (Stage 2 / Direction C) — Role B (107th Adversarial Structural Audit, LW-531)
Zero-import, zero-axiom (`[]`), `propext`-free, `funext`-free, `Classical.choice`-free, zero `sorry`.

Audits why:
  ZF + Unbounded1Ext(κ) + ListPassingIntI3(κ) ⊢ False   (Role A, via TwoMaps.lean TwinSeries)
does NOT yet refute bare:
  Extendible(κ) + FirstOrderTR0(κ)   (or Extendible(κ) + I_3(κ)).

Exact 2 structural gaps calibrated by explicit constructive countermodels:
  1. Gap 1 (`finite_prefix_passing_escapes_omega_list_contradiction`):
     Finite-Prefix Passing vs. Full ω-List Passing.
  2. Gap 2 (`single_target_ceiling_blocks_twin_series`):
     Single-Target `1-ext(κ, H₁)` Ceiling Failure.
  3. Threshold (`two_target_and_omega_pass_forces_false`):
     Combining BOTH `TwoTargetCeiling` AND `OmegaListPass` forces `False` constructively.
-/

namespace Wave64Gen174T2

set_option genInjectivity false

/-! ### Helper constructive Nat lemmas (zero imports, zero axioms) -/

private theorem nat_not_lt_self : ∀ n : Nat, ¬ (n < n)
  | 0, h => Nat.not_lt_zero 0 h
  | n + 1, h => nat_not_lt_self n (Nat.lt_of_succ_lt_succ h)

private theorem nat_not_succ_le_self : ∀ n : Nat, ¬ (n + 1 ≤ n)
  | n, h => nat_not_lt_self n h

private theorem nat_le_of_strict_mono (f : Nat → Nat)
    (hmono : ∀ n : Nat, f n < f (n + 1)) : ∀ n : Nat, n ≤ f n
  | 0 => Nat.zero_le (f 0)
  | n + 1 =>
    let ih : n ≤ f n := nat_le_of_strict_mono f hmono n
    let hstep : f n + 1 ≤ f (n + 1) := hmono n
    Nat.le_trans (Nat.succ_le_succ ih) hstep

/-! ### Core `TwinSeries` threshold structure -/

/-- Minimal structural interface capturing the two ingredients used by
    `TwoMaps.lean`'s `TwinSeries` contradiction:
    - `OmegaListPass`: a single non-trivial embedding `t` passes ALL `seq n`,
      which forces strict monotonicity of the `TwinSeries` rank sequence `b`.
    - `TwoTargetCeiling`: a second target `H₂ > H₁` bounds all `TwinSeries`
      steps `b n ≤ H₂`. -/
structure TwinSeriesSchema where
  U : Type
  E : Type
  nontrivial : E → Prop
  passes : E → U → Prop
  seq : Nat → U
  H₁ : Nat
  b : Nat → Nat
  omegaPassForcesMono :
    (∃ t : E, nontrivial t ∧ ∀ n : Nat, passes t (seq n)) →
    (∀ n : Nat, b n < b (n + 1))

/-- Full ω-list passing predicate (the `ListPassingIntI3` side). -/
def OmegaListPass (S : TwinSeriesSchema) : Prop :=
  ∃ t : S.E, S.nontrivial t ∧ ∀ n : Nat, S.passes t (S.seq n)

/-- Finite-prefix passing predicate (the `FirstOrderTR0` / bounded side). -/
def FinitePrefixPass (S : TwinSeriesSchema) : Prop :=
  ∀ N : Nat, ∃ t : S.E, S.nontrivial t ∧ ∀ k : Nat, k < N → S.passes t (S.seq k)

/-- Two-target ceiling predicate: a second target `H₂ > H₁` bounds every
    `TwinSeries` step `S.b n ≤ H₂`. -/
def TwoTargetCeiling (S : TwinSeriesSchema) : Prop :=
  ∃ H₂ : Nat, S.H₁ < H₂ ∧ ∀ n : Nat, S.b n ≤ H₂

/-- Single-target escape predicate: for every `n : Nat`, the `TwinSeries` step
    escapes `S.H₁` (i.e., `S.H₁ < S.b (n + 1)`). -/
def EscapesFirstTarget (S : TwinSeriesSchema) : Prop :=
  ∀ n : Nat, S.H₁ < S.b (n + 1)

/-! ### 1. Gap 1 — Finite-Prefix Passing vs. Full ω-List Passing -/

/-- Explicit countable countermodel for Gap 1:
    - Objects `U := Nat`, embeddings `E := Nat`.
    - `nontrivial t := 1 ≤ t`.
    - `passes t u := u < t` (an embedding of height `t` passes all items `< t`).
    - `seq n := n` (the ω-list `0, 1, 2, ...`).
    - `b n := n`.
    Every finite prefix `0, ..., N-1` is passed by `t_N := N + 1`,
    yet NO single `t` passes all `seq n` simultaneously. -/
def gap1Model : TwinSeriesSchema where
  U := Nat
  E := Nat
  nontrivial t := 1 ≤ t
  passes t u := u < t
  seq n := n
  H₁ := 0
  b n := n
  omegaPassForcesMono _ n := Nat.lt_succ_self n

/-- **Gap 1 Theorem**: `gap1Model` satisfies `FinitePrefixPass` for every `N : Nat`,
    while refuting `OmegaListPass` (`¬ ∃ t, nontrivial t ∧ ∀ n, passes t (seq n)`).
    This is the exact single-parameter (`FirstOrderTR0`) vs. countable-list
    (`ListPassingIntI3`) cliff. -/
theorem finite_prefix_passing_escapes_omega_list_contradiction :
    FinitePrefixPass gap1Model ∧ ¬ OmegaListPass gap1Model :=
  And.intro
    (fun N =>
      Exists.intro (N + 1)
        (And.intro
          (show gap1Model.nontrivial (N + 1) from Nat.succ_le_succ (Nat.zero_le N))
          (fun k hk =>
            show gap1Model.passes (N + 1) (gap1Model.seq k) from
              Nat.lt_trans hk (Nat.lt_succ_self N))))
    (fun h =>
      match h with
      | Exists.intro t (And.intro _ hall) =>
        nat_not_lt_self t (hall t))

/-! ### 2. Gap 2 — Single-Target `1-ext(κ, H₁)` Ceiling Failure -/

/-- Explicit countermodel for Gap 2:
    - Single target `H₁ := 1`.
    - `TwinSeries` step `b n := H₁ + n` so `b (n + 1) = 1 + n + 1 = n + 2 > 1 = H₁`.
    - Even though a single `Unit` witness passes all `seq n`, NO second target
      `H₂ > H₁` exists that closes all `b n` inside `H₂`. -/
def gap2Model (H₁Val : Nat) : TwinSeriesSchema where
  U := Nat
  E := Unit
  nontrivial _ := True
  passes _ _ := True
  seq n := n
  H₁ := H₁Val
  b n := H₁Val + n
  omegaPassForcesMono _ n := Nat.lt_succ_self (H₁Val + n)

/-- **Gap 2 Theorem**: In `gap2Model H₁Val` (where only one target `H₁Val` exists),
    every `TwinSeries` step `b (n + 1) = kRank_{H₁}(d(s_n))` escapes `H₁Val`
    (`H₁Val < b (n + 1)`), and NO bounding second target `H₂ > H₁Val` exists
    (`¬ TwoTargetCeiling (gap2Model H₁Val)`). -/
theorem single_target_ceiling_blocks_twin_series (H₁Val : Nat) :
    EscapesFirstTarget (gap2Model H₁Val) ∧
    ¬ TwoTargetCeiling (gap2Model H₁Val) :=
  And.intro
    (fun n =>
      -- Goal: H₁Val < H₁Val + (n + 1)
      have h0 : H₁Val ≤ H₁Val + n := Nat.le_add_right H₁Val n
      Nat.lt_of_le_of_lt h0 (Nat.lt_succ_self (H₁Val + n)))
    (fun h =>
      match h with
      | Exists.intro H₂ (And.intro _ hbound) =>
        -- Instantiate at n = H₂ + 1: H₁Val + (H₂ + 1) ≤ H₂, impossible.
        have hle : H₁Val + (H₂ + 1) ≤ H₂ := hbound (H₂ + 1)
        have hge : H₂ + 1 ≤ H₁Val + (H₂ + 1) := Nat.le_add_left (H₂ + 1) H₁Val
        nat_not_succ_le_self H₂ (Nat.le_trans hge hle))

/-! ### 3. Exact Threshold Verification -/

/-- **Threshold Theorem**: For ANY `TwinSeriesSchema S`, combining BOTH
    `TwoTargetCeiling S` AND `OmegaListPass S` constructively yields `False`. -/
theorem two_target_and_omega_pass_forces_false (S : TwinSeriesSchema)
    (hCeil : TwoTargetCeiling S) (hPass : OmegaListPass S) : False :=
  match hCeil with
  | Exists.intro H₂ (And.intro _ hbound) =>
    have hmono : ∀ n : Nat, S.b n < S.b (n + 1) := S.omegaPassForcesMono hPass
    have hge : H₂ + 1 ≤ S.b (H₂ + 1) := nat_le_of_strict_mono S.b hmono (H₂ + 1)
    have hle : S.b (H₂ + 1) ≤ H₂ := hbound (H₂ + 1)
    nat_not_succ_le_self H₂ (Nat.le_trans hge hle)

/-- Corollary: `gap1Model` escapes `TwoTargetCeiling ∧ OmegaListPass` via Gap 1. -/
theorem gap1_blocks_joint_hypothesis :
    ¬ (TwoTargetCeiling gap1Model ∧ OmegaListPass gap1Model) :=
  fun h => finite_prefix_passing_escapes_omega_list_contradiction.right h.right

/-- Corollary: `gap2Model H₁Val` escapes `TwoTargetCeiling ∧ OmegaListPass` via Gap 2. -/
theorem gap2_blocks_joint_hypothesis (H₁Val : Nat) :
    ¬ (TwoTargetCeiling (gap2Model H₁Val) ∧ OmegaListPass (gap2Model H₁Val)) :=
  fun h => (single_target_ceiling_blocks_twin_series H₁Val).right h.left

end Wave64Gen174T2
