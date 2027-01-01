/-
  Wave63Gen173Cores.lean — 183rd Standalone Zero-Axiom Core (`v2.68.0-gen173`, Stage 1 / Direction B, `LW-527`–`LW-529`, 106th Audit)
  Namespaces:
    - `Wave63Gen173T1`: Constructive Ketonen rigidity elimination of Escape Door B, second-critical-point extraction, & no-second-crit `False` cliff
    - `Wave63Gen173T2`: 106th Adversarial Structural Audit finite countermodels calibrating the 2 remaining doors (Door 1: second critical point `γ ∈ (κ, H)`; Door 2: `kRank(trace) ≥ H` ceiling overshoot) & exhaustiveness dichotomy
    - `Wave63Gen173T3`: Strictly ascending iterated Ketonen chain & `t3_lw529_gen173_master_synthesis_kernel`
  Zero imports, zero `sorry`, strictly `[]` axioms across `map₁` and `map₂`.
-/

/-
  Wave 63 Gen-173 (Stage 1 / Direction B) — Role C (LW-529)
  Zero-Axiom Constructive Kernel

  Requirements:
  - Zero imports (uses only built-in Init)
  - Strictly `[]`-axiom (`propext`-free, `funext`-free, `Classical.choice`-free, `Quot.sound`-free)
  - Zero `sorry`
  - `set_option genInjectivity false` inside namespaces containing `structure`s
    so no auto-generated `mk.injEq` `propext` lemmas appear in `map₁` / `map₂`.
-/

namespace Wave63Gen173T1

set_option genInjectivity false

/-! ### Constructive `Nat` primitives (axiom-free) -/

private theorem nat_lt_irrefl : ∀ (n : Nat), n < n → False
  | 0, h => nomatch h
  | n + 1, h => nat_lt_irrefl n (Nat.lt_of_succ_lt_succ h)

private theorem nat_le_refl : ∀ (n : Nat), n ≤ n
  | 0 => Nat.le.refl
  | _ + 1 => Nat.le.refl

private theorem nat_lt_trans : ∀ {a b c : Nat}, a < b → b < c → a < c
  | _, _, _, hab, hbc => Nat.lt_trans hab hbc

private theorem nat_lt_of_lt_of_le : ∀ {a b c : Nat}, a < b → b ≤ c → a < c
  | _, _, _, hab, hbc => Nat.lt_of_lt_of_le hab hbc

private theorem nat_lt_of_le_of_lt : ∀ {a b c : Nat}, a ≤ b → b < c → a < c
  | _, _, _, hab, hbc => Nat.lt_of_le_of_lt hab hbc

private theorem nat_le_of_lt : ∀ {a b : Nat}, a < b → a ≤ b
  | _, _, h => Nat.le_of_lt h

private theorem nat_succ_le_of_lt : ∀ {a b : Nat}, a < b → a + 1 ≤ b
  | _, _, h => h

private theorem nat_lt_or_ge : ∀ (a b : Nat), (a < b) ∨ (b ≤ a)
  | 0, 0 => Or.inr Nat.le.refl
  | 0, _ + 1 => Or.inl (Nat.zero_lt_succ _)
  | _ + 1, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 =>
    match nat_lt_or_ge a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem nat_eq_of_le_of_not_lt : ∀ {a b : Nat}, a ≤ b → (a < b → False) → b = a
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, hnt => False.elim (hnt (Nat.zero_lt_succ _))
  | _ + 1, 0, hle, _ => nomatch hle
  | _ + 1, _ + 1, hle, hnt =>
    congrArg Nat.succ (nat_eq_of_le_of_not_lt (Nat.le_of_succ_le_succ hle) (fun h => hnt (Nat.succ_lt_succ h)))

private theorem nat_le_trans : ∀ {a b c : Nat}, a ≤ b → b ≤ c → a ≤ c
  | _, _, _, h1, Nat.le.refl => h1
  | _, _, _, h1, Nat.le.step h2 => Nat.le.step (nat_le_trans h1 h2)

private theorem nat_add_succ_r (a b : Nat) : a + (b + 1) = (a + b) + 1 := rfl

private theorem nat_add_zero_l : ∀ (a : Nat), 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_add_zero_l a)

private theorem nat_add_succ_l : ∀ (a b : Nat), (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_add_succ_l a b)

private theorem nat_add_comm_succ (a d : Nat) : (a + 1) + d = a + (d + 1) :=
  nat_add_succ_l a d

private theorem nat_add_sub_cancel : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b
  | 0, b, _ =>
    (nat_add_zero_l (b - 0)).trans (Nat.sub_zero b)
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h =>
    have hsub : (a + 1) + ((b + 1) - (a + 1)) = (a + 1) + (b - a) :=
      congrArg ((a + 1) + ·) (Nat.succ_sub_succ b a)
    hsub.trans ((nat_add_succ_l a (b - a)).trans (congrArg Nat.succ (nat_add_sub_cancel (Nat.le_of_succ_le_succ h))))

/-- Bounded constructive least-element search on `[a, a + d]`. -/
private theorem exists_least_in_interval
    (P : Nat → Prop)
    (dec : ∀ n, P n ∨ (P n → False)) :
    ∀ (d a : Nat), P (a + d) →
      ∃ γ, a ≤ γ ∧ γ ≤ a + d ∧ P γ ∧ (∀ α, a ≤ α → α < γ → P α → False)
  | 0, a, ha =>
    ⟨a, nat_le_refl a, nat_le_refl a, ha,
      fun _ hle hlt _ => nat_lt_irrefl a (nat_lt_of_le_of_lt hle hlt)⟩
  | d + 1, a, hlast =>
    match dec a with
    | Or.inl ha =>
      ⟨a, nat_le_refl a, Nat.le_add_right a (d + 1), ha,
        fun _ hle hlt _ => nat_lt_irrefl a (nat_lt_of_le_of_lt hle hlt)⟩
    | Or.inr hna =>
      let hlast' : P ((a + 1) + d) :=
        Eq.ndrec (motive := P) hlast (nat_add_comm_succ a d).symm
      match exists_least_in_interval P dec d (a + 1) hlast' with
      | ⟨γ, hlo, hhi, hPγ, hmin⟩ =>
        let hhi' : γ ≤ a + (d + 1) :=
          Eq.ndrec (motive := fun x => γ ≤ x) hhi (nat_add_comm_succ a d)
        ⟨γ, nat_le_trans (Nat.le.step Nat.le.refl) hlo, hhi', hPγ,
          fun α haα hαγ hPα =>
            match nat_lt_or_ge α (a + 1) with
            | Or.inl hlt =>
              let h_eq : α = a := nat_eq_of_le_of_not_lt haα (fun h =>
                nat_lt_irrefl a (nat_lt_of_lt_of_le h (Nat.le_of_lt_succ hlt)))
              hna (Eq.ndrec (motive := P) hPα h_eq)
            | Or.inr hge => hmin α hge hαγ hPα⟩

/-- Structure packaging Ketonen rigidity second-critical-point witness data (`genInjectivity false`). -/
structure SecondCritWitness (r : Nat → Nat) (κ ρ H : Nat) : Type where
  γ : Nat
  gt_kappa : κ < γ
  le_rho : γ ≤ ρ
  rho_lt_H : ρ < H
  strict_move : γ < r γ
  least_above_kappa : ∀ α, κ < α → α < γ → r α = α

/--
`t1_ketonen_rigidity_forces_strict_rank_ascent`:
Constructive proof from `r u ≠ u` and Ketonen rigidity (`r u ≠ u → rank u < rank (r u)`)
that `rank u < rank (r u)` and any same-rank swap is impossible (`rank (r u) = rank u → False`).
-/
theorem t1_ketonen_rigidity_forces_strict_rank_ascent
    {α : Type}
    (r : α → α)
    (rank : α → Nat)
    (u : α)
    (h_move : r u ≠ u)
    (h_ket : r u ≠ u → rank u < rank (r u)) :
    (rank u < rank (r u)) ∧ (rank (r u) = rank u → False) :=
  let h_lt : rank u < rank (r u) := h_ket h_move
  ⟨h_lt, fun h_eq =>
    nat_lt_irrefl (rank u) (Eq.ndrec (motive := fun x => rank u < x) h_lt h_eq)⟩

/--
`t1_strict_rank_ascent_forces_second_crit`:
Constructive bounded least-element extraction on `Nat`.
If `κ < ρ < H`, `r` is inflationary (and monotone) on `[κ, H)`, `r κ = κ`, and `ρ < r ρ`,
then there exists a least `γ` with `κ < γ ≤ ρ < H`, `γ < r γ`, and
`∀ α, κ < α → α < γ → r α = α` (exact second critical point).
-/
theorem t1_strict_rank_ascent_forces_second_crit
    (r : Nat → Nat)
    (κ ρ H : Nat)
    (h_kr : κ < ρ)
    (h_rH : ρ < H)
    (h_infl : ∀ α, κ ≤ α → α < H → α ≤ r α)
    (_h_mono : ∀ α β, κ ≤ α → α ≤ β → β < H → r α ≤ r β)
    (_h_fix_k : r κ = κ)
    (h_move_r : ρ < r ρ) :
    ∃ γ, κ < γ ∧ γ ≤ ρ ∧ ρ < H ∧ γ < r γ ∧ (∀ α, κ < α → α < γ → r α = α) :=
  let d : Nat := ρ - (κ + 1)
  have h_sum : (κ + 1) + d = ρ := nat_add_sub_cancel (nat_succ_le_of_lt h_kr)
  have h_last : (κ + 1) + d < r ((κ + 1) + d) :=
    Eq.ndrec (motive := fun x => x < r x) h_move_r h_sum.symm
  have h_dec : ∀ n, (n < r n) ∨ (n < r n → False) :=
    fun n =>
      match nat_lt_or_ge n (r n) with
      | Or.inl h => Or.inl h
      | Or.inr h => Or.inr (fun hlt => nat_lt_irrefl n (nat_lt_of_lt_of_le hlt h))
  match exists_least_in_interval (fun n => n < r n) h_dec d (κ + 1) h_last with
  | ⟨γ, hlo, hhi, hltγ, hmin⟩ =>
    let hleρ : γ ≤ ρ := Eq.ndrec (motive := fun x => γ ≤ x) hhi h_sum
    ⟨γ, hlo, hleρ, h_rH, hltγ,
      fun α hkα hαγ =>
        have h_κ_le_α : κ ≤ α := nat_le_of_lt hkα
        have h_α_lt_H : α < H := nat_lt_trans (nat_lt_of_lt_of_le hαγ hleρ) h_rH
        have h_α_le_rα : α ≤ r α := h_infl α h_κ_le_α h_α_lt_H
        have h_not_lt : α < r α → False := hmin α (nat_succ_le_of_lt hkα) hαγ
        nat_eq_of_le_of_not_lt h_α_le_rα h_not_lt⟩

/--
`t1_no_second_crit_refutes_in_H_kRank`:
Immediate constructive `False` if `r` fixes all `α ∈ (κ, H)` and `κ < ρ < H` with `ρ < r ρ`.
-/
theorem t1_no_second_crit_refutes_in_H_kRank
    (r : Nat → Nat)
    (κ ρ H : Nat)
    (h_kr : κ < ρ)
    (h_rH : ρ < H)
    (h_move_r : ρ < r ρ)
    (h_no_crit : ∀ α, κ < α → α < H → r α = α) :
    False :=
  have h_fix_ρ : r ρ = ρ := h_no_crit ρ h_kr h_rH
  nat_lt_irrefl ρ (Eq.ndrec (motive := fun x => ρ < x) h_move_r h_fix_ρ)

end Wave63Gen173T1

namespace Wave63Gen173T3

set_option genInjectivity false

/-- Axiom-free constructive iteration helper. -/
def iter {α : Type} (r : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter r n (r x)

local notation:max f:max "^[" n "]" => iter f n

/--
`t3_iterated_ketonen_chain_strictly_ascending`:
Constructive induction showing `rank (r^[n] u) < rank (r^[n + 1] u)` for all `n : Nat`
when `r` moves every element in the chain and satisfies Ketonen rigidity.
-/
theorem t3_iterated_ketonen_chain_strictly_ascending
    {α : Type}
    (r : α → α)
    (rank : α → Nat)
    (u : α)
    (h_move_all : ∀ x, r x ≠ x)
    (h_ket_all : ∀ x, r x ≠ x → rank x < rank (r x)) :
    ∀ n : Nat, rank (r^[n] u) < rank (r^[n + 1] u) :=
  fun n =>
    match n with
    | 0 =>
      h_ket_all u (h_move_all u)
    | k + 1 =>
      t3_iterated_ketonen_chain_strictly_ascending r rank (r u) h_move_all h_ket_all k

/--
`t3_lw529_gen173_master_synthesis_kernel`:
Master `[]`-axiom theorem synthesizing:
1. Escape Door B elimination (strict rank ascent + no same-rank swap),
2. Second-critical-point extraction on `[κ, H)`,
3. No-second-crit `False` cliff,
4. Strictly ascending iterated Ketonen chain for all `n : Nat`.
-/
theorem t3_lw529_gen173_master_synthesis_kernel
    {α : Type}
    (r_step : α → α)
    (rank : α → Nat)
    (u : α)
    (h_move_all : ∀ x, r_step x ≠ x)
    (h_ket_all : ∀ x, r_step x ≠ x → rank x < rank (r_step x))
    (r_ord : Nat → Nat)
    (κ ρ H : Nat)
    (h_kr : κ < ρ)
    (h_rH : ρ < H)
    (h_infl : ∀ β, κ ≤ β → β < H → β ≤ r_ord β)
    (h_mono : ∀ β₁ β₂, κ ≤ β₁ → β₁ ≤ β₂ → β₂ < H → r_ord β₁ ≤ r_ord β₂)
    (h_fix_k : r_ord κ = κ)
    (h_move_r : ρ < r_ord ρ) :
    ((rank u < rank (r_step u)) ∧ (rank (r_step u) = rank u → False)) ∧
    (∃ γ, κ < γ ∧ γ ≤ ρ ∧ ρ < H ∧ γ < r_ord γ ∧ (∀ β, κ < β → β < γ → r_ord β = β)) ∧
    ((∀ β, κ < β → β < H → r_ord β = β) → False) ∧
    (∀ n : Nat, rank (r_step^[n] u) < rank (r_step^[n + 1] u)) :=
  ⟨Wave63Gen173T1.t1_ketonen_rigidity_forces_strict_rank_ascent r_step rank u (h_move_all u) (h_ket_all u),
   Wave63Gen173T1.t1_strict_rank_ascent_forces_second_crit r_ord κ ρ H h_kr h_rH h_infl h_mono h_fix_k h_move_r,
   Wave63Gen173T1.t1_no_second_crit_refutes_in_H_kRank r_ord κ ρ H h_kr h_rH h_move_r,
   t3_iterated_ketonen_chain_strictly_ascending r_step rank u h_move_all h_ket_all⟩

end Wave63Gen173T3

/-!
# Wave 63 Gen-173 (Stage 1 / Direction B) — 106th Adversarial Structural Audit (`LW-528`)

Zero-import, zero-axiom (`[]`) constructive calibration of:
1. **Dead Door (Escape Door B — same-rank twin swap)**:
   `ketonen_rigidity_kills_same_rank_swap`
2. **Surviving Door 1 — Second Critical Point Above `κ`**:
   `second_crit_above_kappa_escapes_fix_kRank`
3. **Surviving Door 2 — `kRank(trace) ≥ H` Ceiling Overshoot**:
   `kRank_overshoots_H_escapes_second_crit_in_H`
4. **Exhaustiveness of the Two Surviving Doors**:
   `surviving_doors_exhaustive`
-/

set_option genInjectivity false

namespace Wave63Gen173T2

/-- Minimal finite-slice trace/embedding model for auditing `1-ext(κ) + IsIntElem(V_κ, q)`
against Ketonen rigidity (`r₀U u ≠ u → kRank u < kRank (r₀U u)`). -/
structure AuditModel where
  /-- Ground ordinal `c₀ < κ` moved by `r₀`. -/
  c0 : Nat
  /-- Critical ordinal `κ` fixed by `r₀`. -/
  kappa : Nat
  /-- Ceiling ordinal `H > κ`. -/
  H : Nat
  /-- Finite type of traces. -/
  U : Type
  /-- Action of `r₀` on ordinals. -/
  r0 : Nat → Nat
  /-- Action of `r₀` on traces. -/
  r0U : U → U
  /-- Ketonen rank function on traces. -/
  kRank : U → Nat
  /-- Distinguished witness trace moved by `r₀U`. -/
  u : U
  /-- Ordering `c₀ < κ`. -/
  hc0_lt_kappa : c0 < kappa
  /-- Ordering `κ < H`. -/
  hkappa_lt_H : kappa < H
  /-- `r₀` moves `c₀` strictly upward below `κ`. -/
  hr0_c0_gt : c0 < r0 c0
  /-- `r₀ c₀` remains strictly below `κ`. -/
  hr0_c0_lt : r0 c0 < kappa
  /-- `r₀` fixes `κ`. -/
  hr0_kappa : r0 kappa = kappa
  /-- The witness trace is moved by `r₀U`. -/
  hu_moved : r0U u ≠ u
  /-- Witness trace rank is at least `κ`. -/
  hu_kRank_ge : kappa ≤ kRank u
  /-- Ketonen rigidity: any moved trace strictly increases in `kRank`. -/
  ketonen_rigid : ∀ x : U, r0U x ≠ x → kRank x < kRank (r0U x)
  /-- Rank commutation on moved traces: `r₀ (kRank x) = kRank (r₀U x)`. -/
  kRank_comm : ∀ x : U, r0U x ≠ x → r0 (kRank x) = kRank (r0U x)

/-- Two-point trace carrier used in the explicit finite countermodels. -/
inductive TwoTrace : Type where
  | u0 : TwoTrace
  | u1 : TwoTrace

/-- Swap action on `TwoTrace`: moves `u0` to `u1` and fixes `u1`. -/
def stepTrace : TwoTrace → TwoTrace
  | .u0 => .u1
  | .u1 => .u1

/-- Decidable inequality witness for `TwoTrace.u1 ≠ TwoTrace.u0`. -/
theorem stepTrace_u0_ne : stepTrace .u0 ≠ .u0 := by
  intro h
  cases h

/-! ## Dead Door Verification: Escape Door B (Same-Rank Twin Swap) -/

/-- **Dead Door (`ketonen_rigidity_kills_same_rank_swap`)**:
Any moved trace `u` under Ketonen rigidity (`r₀U u ≠ u → kRank u < kRank (r₀U u)`)
cannot satisfy `kRank (r₀U u) = kRank u`. -/
theorem ketonen_rigidity_kills_same_rank_swap
    {U : Type} (r0U : U → U) (kRank : U → Nat) (u : U)
    (h_rigid : r0U u ≠ u → kRank u < kRank (r0U u))
    (h_moved : r0U u ≠ u)
    (h_same_rank : kRank (r0U u) = kRank u) : False := by
  have hlt : kRank u < kRank (r0U u) := h_rigid h_moved
  have hself : kRank u < kRank u := h_same_rank ▸ hlt
  exact Nat.lt_irrefl (kRank u) hself

/-! ## Surviving Door 1: Second Critical Point Above `κ` (`γ ∈ (κ, H)`) -/

/-- Explicit ordinal map for Door 1:
- `c₀ = 1 ↦ 2` (moved below `κ = 4`)
- `κ = 4 ↦ 4` (fixed)
- `[κ, γ) = [4, 6)` fixed pointwise
- `γ = 6 ↦ 7` (second critical point in `(κ, H) = (4, 9)`). -/
def map₁ : Nat → Nat
  | 1 => 2
  | 2 => 3
  | 6 => 7
  | 7 => 8
  | 8 => 9
  | n => if 9 ≤ n then n + 1 else n

/-- Ketonen rank assignment for Door 1 (`u0` at `γ = 6`, `u1` at `r₀ γ = 7`). -/
def rank₁ : TwoTrace → Nat
  | .u0 => 6
  | .u1 => 7

/-- Explicit finite countermodel exhibiting Surviving Door 1. -/
def door1Model : AuditModel where
  c0 := 1
  kappa := 4
  H := 9
  U := TwoTrace
  r0 := map₁
  r0U := stepTrace
  kRank := rank₁
  u := .u0
  hc0_lt_kappa := by decide
  hkappa_lt_H := by decide
  hr0_c0_gt := by decide
  hr0_c0_lt := by decide
  hr0_kappa := rfl
  hu_moved := stepTrace_u0_ne
  hu_kRank_ge := by decide
  ketonen_rigid := by
    intro x hx
    cases x with
    | u0 => decide
    | u1 => exact False.elim (hx rfl)
  kRank_comm := by
    intro x hx
    cases x with
    | u0 => rfl
    | u1 => exact False.elim (hx rfl)

/-- **Surviving Door 1 (`second_crit_above_kappa_escapes_fix_kRank`)**:
Explicit finite model where `r₀` fixes `κ`, moves `c₀ < κ`, fixes `[κ, γ)` pointwise,
and jumps at a second critical point `γ ∈ (κ, H)` with `kRank u = γ < r₀ γ = kRank (r₀U u)`. -/
theorem second_crit_above_kappa_escapes_fix_kRank :
    let m := door1Model
    let gamma := 6
    (m.c0 < m.kappa ∧ m.c0 < m.r0 m.c0 ∧ m.r0 m.c0 < m.kappa) ∧
    (m.r0 m.kappa = m.kappa) ∧
    (m.kappa < gamma ∧ gamma < m.H) ∧
    (∀ a : Nat, m.kappa ≤ a → a < gamma → m.r0 a = a) ∧
    (gamma < m.r0 gamma) ∧
    (m.r0U m.u ≠ m.u) ∧
    (m.kRank m.u = gamma ∧ m.kRank (m.r0U m.u) = m.r0 gamma ∧
      m.kRank m.u < m.kRank (m.r0U m.u)) := by
  refine ⟨⟨by decide, by decide, by decide⟩, rfl, ⟨by decide, by decide⟩, ?_, by decide,
    stepTrace_u0_ne, ⟨rfl, rfl, by decide⟩⟩
  intro a ha1 ha2
  match a with
  | 4 => rfl
  | 5 => rfl
  | 0 | 1 | 2 | 3 => exact False.elim (Nat.not_lt_of_ge ha1 (by decide))
  | n + 6 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 6 n) ha2)

/-! ## Surviving Door 2: `kRank(trace) ≥ H` Ceiling Overshoot -/

/-- Explicit ordinal map for Door 2:
- `c₀ = 1 ↦ 2` (moved below `κ = 4`)
- `α ↦ α` for all `α ∈ [κ, H) = [4, 8)` (NO second critical point inside `(κ, H)`)
- `α ↦ α + 1` for all `α ≥ H = 8` (jumps only at/above the ceiling `H`). -/
def map₂ : Nat → Nat
  | 1 => 2
  | 2 => 3
  | n => if 8 ≤ n then n + 1 else n

/-- Ketonen rank assignment for Door 2 (`u0` at `9 ≥ H = 8`, `u1` at `r₀ 9 = 10`). -/
def rank₂ : TwoTrace → Nat
  | .u0 => 9
  | .u1 => 10

/-- Explicit finite countermodel exhibiting Surviving Door 2. -/
def door2Model : AuditModel where
  c0 := 1
  kappa := 4
  H := 8
  U := TwoTrace
  r0 := map₂
  r0U := stepTrace
  kRank := rank₂
  u := .u0
  hc0_lt_kappa := by decide
  hkappa_lt_H := by decide
  hr0_c0_gt := by decide
  hr0_c0_lt := by decide
  hr0_kappa := rfl
  hu_moved := stepTrace_u0_ne
  hu_kRank_ge := by decide
  ketonen_rigid := by
    intro x hx
    cases x with
    | u0 => decide
    | u1 => exact False.elim (hx rfl)
  kRank_comm := by
    intro x hx
    cases x with
    | u0 => rfl
    | u1 => exact False.elim (hx rfl)

/-- **Surviving Door 2 (`kRank_overshoots_H_escapes_second_crit_in_H`)**:
Explicit finite model where `r₀` fixes every ordinal in `[κ, H)` (no second critical point
inside `(κ, H)`), yet `kRank u ≥ H` sits outside `V_H`, so `kRank u < kRank (r₀U u)`
holds externally without contradicting `r₀ ↾ [κ, H) = id`. -/
theorem kRank_overshoots_H_escapes_second_crit_in_H :
    let m := door2Model
    (m.c0 < m.kappa ∧ m.c0 < m.r0 m.c0 ∧ m.r0 m.c0 < m.kappa) ∧
    (m.r0 m.kappa = m.kappa) ∧
    (∀ a : Nat, m.kappa ≤ a → a < m.H → m.r0 a = a) ∧
    (∀ a : Nat, m.kappa ≤ a → a < m.H → ¬ (a < m.r0 a)) ∧
    (m.H ≤ m.kRank m.u) ∧
    (m.r0U m.u ≠ m.u) ∧
    (m.kRank m.u < m.kRank (m.r0U m.u)) := by
  have hfix : ∀ a : Nat, door2Model.kappa ≤ a → a < door2Model.H → door2Model.r0 a = a := by
    intro a ha1 ha2
    match a with
    | 4 => rfl
    | 5 => rfl
    | 6 => rfl
    | 7 => rfl
    | 0 | 1 | 2 | 3 => exact False.elim (Nat.not_lt_of_ge ha1 (by decide))
    | n + 8 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 n) ha2)
  refine ⟨⟨by decide, by decide, by decide⟩, rfl, hfix, ?_, by decide, stepTrace_u0_ne, by decide⟩
  intro a ha1 ha2 hlt
  have heq : door2Model.r0 a = a := hfix a ha1 ha2
  exact Nat.lt_irrefl a (Eq.rec (motive := fun t _ => a < t) hlt heq)

/-! ## Exhaustiveness Dichotomy: Exact Two Surviving Doors -/

/-- Under Ketonen rigidity, rank commutation, `r₀ κ = κ`, `κ ≤ kRank u`, and `r₀U u ≠ u`,
either:
- **Door 1**: there is a second critical point `γ = kRank u ∈ (κ, H)` with `γ < r₀ γ`, or
- **Door 2**: `H ≤ kRank u` (`kRank u` overshoots the ceiling `H`). -/
theorem surviving_doors_exhaustive (m : AuditModel) :
    (m.kappa < m.kRank m.u ∧ m.kRank m.u < m.H ∧ m.kRank m.u < m.r0 (m.kRank m.u)) ∨
    (m.H ≤ m.kRank m.u) := by
  have hlt_rank : m.kRank m.u < m.kRank (m.r0U m.u) := m.ketonen_rigid m.u m.hu_moved
  have hlt_r0 : m.kRank m.u < m.r0 (m.kRank m.u) :=
    Eq.rec (motive := fun t _ => m.kRank m.u < t) hlt_rank (m.kRank_comm m.u m.hu_moved).symm
  have hgt_kappa : m.kappa < m.kRank m.u := by
    cases Nat.eq_or_lt_of_le m.hu_kRank_ge with
    | inl heq =>
      have hbad : m.kappa < m.r0 m.kappa := heq ▸ hlt_r0
      have hself : m.kappa < m.kappa :=
        Eq.rec (motive := fun t _ => m.kappa < t) hbad m.hr0_kappa
      exact False.elim (Nat.lt_irrefl m.kappa hself)
    | inr hgt => exact hgt
  cases Nat.lt_or_ge (m.kRank m.u) m.H with
  | inl hlt_H => exact Or.inl ⟨hgt_kappa, hlt_H, hlt_r0⟩
  | inr hge_H => exact Or.inr hge_H

end Wave63Gen173T2
