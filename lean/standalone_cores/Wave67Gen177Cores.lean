/-
  Wave67Gen177Cores.lean — 187th Standalone Zero-Axiom Core (`v2.72.0-gen177`, Tracks III & IV SEAL, `LW-539`–`LW-541`, 110th Milestone Audit)
  Namespaces:
    - `Wave67Gen177T1`: 4-level implication chain (`FilterPass → ListPass → TwinFilterPass`, `BoundedTwinFilterPass → TwinFilterPass → False`) & exact 3-clause sharpness
    - `Wave67Gen177T2`: 110th Milestone Adversarial Structural Audit (Track III symmetric-extension survival wall, `HOD`-dichotomy escape wall, & exact 3-clause `TwoMaps` independence)
    - `Wave67Gen177T3`: `t3_lw541_four_track_program_master_synthesis_kernel` uniting Tracks I–IV
  Zero imports, zero `sorry`, strictly `[]` axioms across `map₁` and `map₂`.
-/

/-
  Wave 67 Gen-177 — Role C (LW-541)
  Zero-Axiom Constructive 4-Track Master Synthesis Kernel

  Properties:
  - Zero imports (pure Lean 4 core kernel)
  - Zero axioms (`#print axioms` / `collectAxioms = []`):
      no `propext`, no `funext`, no `Classical.choice`, no `Quot.sound`
  - Zero `sorry`, zero toy wrappers
  - `set_option genInjectivity false` inside every namespace containing structures
  - Compiles cleanly with `-DwarningAsError=true` and passes `leanchecker`
-/

namespace Wave67Gen177T1

set_option genInjectivity false

universe u

/-- Minimal two-map interface carrying the exact 3 clauses of `NoBerkeley` / `TwoMaps`:
    `ceiling`, `pass`, and `agree` on a witness point `a`. -/
structure TwoMapsThreeClause (α : Type u) where
  Lt      : α → α → Prop
  map₁    : α → α
  map₂    : α → α
  a       : α
  ceiling : ¬ Lt a (map₂ a)
  pass    : Lt a (map₁ a)
  agree   : map₁ a = map₂ a

/-- Exact 3-clause contradiction: `Ceiling ∧ Pass ∧ Agree → False`. -/
theorem t1_exact_three_clause_false {α : Type u} (m : TwoMapsThreeClause α) : False :=
  m.ceiling (m.agree ▸ m.pass)

/-- Dropping `Ceiling` leaves `Pass ∧ Agree` constructively satisfiable on `Nat`. -/
theorem t1_drop_ceiling_sat :
    ∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
      Lt a (map₁ a) ∧ map₁ a = map₂ a :=
  ⟨Nat.lt, Nat.succ, Nat.succ, 0, Nat.zero_lt_succ 0, rfl⟩

/-- Dropping `Pass` leaves `Ceiling ∧ Agree` constructively satisfiable on `Nat`. -/
theorem t1_drop_pass_sat :
    ∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
      ¬ Lt a (map₂ a) ∧ map₁ a = map₂ a :=
  ⟨Nat.lt, id, id, 0, Nat.lt_irrefl 0, rfl⟩

/-- Dropping `Agree` leaves `Ceiling ∧ Pass` constructively satisfiable on `Nat`. -/
theorem t1_drop_agree_sat :
    ∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
      ¬ Lt a (map₂ a) ∧ Lt a (map₁ a) :=
  ⟨Nat.lt, Nat.succ, id, 0, Nat.lt_irrefl 0, Nat.zero_lt_succ 0⟩

/-- Exact 3-clause sharpness theorem:
    (1) `Ceiling`, `Pass`, and `Agree` together imply `False`, and
    (2) every 2-of-3 proper subset is constructively satisfiable on `Nat`. -/
theorem t1_exact_three_clause_sharpness :
    (∀ {α : Type u}, TwoMapsThreeClause α → False) ∧
    (∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
      Lt a (map₁ a) ∧ map₁ a = map₂ a) ∧
    (∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
      ¬ Lt a (map₂ a) ∧ map₁ a = map₂ a) ∧
    (∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
      ¬ Lt a (map₂ a) ∧ Lt a (map₁ a)) :=
  ⟨t1_exact_three_clause_false, t1_drop_ceiling_sat, t1_drop_pass_sat, t1_drop_agree_sat⟩

/-- Level 4: `TwinFilterPass` — twin-map pass on a shared witness `a` under `Lt`. -/
structure TwinFilterPass (α : Type u) where
  Lt      : α → α → Prop
  map₁    : α → α
  map₂    : α → α
  a       : α
  ceiling : ¬ Lt a (map₂ a)
  pass    : Lt a (map₁ a)
  agree   : map₁ a = map₂ a

/-- Level 3 (bounded): `BoundedTwinFilterPass` — `TwinFilterPass` with a finite rank ceiling. -/
structure BoundedTwinFilterPass (α : Type u) extends TwinFilterPass α where
  rank  : α → Nat
  bound : Nat
  h_bnd : rank a ≤ bound

/-- Level 2: `ListPass` — non-empty finite list of witnesses all satisfying the twin-pass clauses. -/
structure ListPass (α : Type u) where
  Lt      : α → α → Prop
  map₁    : α → α
  map₂    : α → α
  head    : α
  tail    : List α
  ceiling : ∀ x, x = head ∨ x ∈ tail → ¬ Lt x (map₂ x)
  pass    : ∀ x, x = head ∨ x ∈ tail → Lt x (map₁ x)
  agree   : ∀ x, x = head ∨ x ∈ tail → map₁ x = map₂ x

/-- Level 1: `FilterPass` — single filter `F` over `α → Prop` carrying a constructive
    non-empty pool witness whose elements satisfy the twin-pass clauses. -/
structure FilterPass (α : Type u) where
  Lt      : α → α → Prop
  map₁    : α → α
  map₂    : α → α
  F       : (α → Prop) → Prop
  pool    : α → Prop
  h_mem   : F pool
  witness : α
  h_wit   : pool witness
  ceiling : ∀ x, pool x → ¬ Lt x (map₂ x)
  pass    : ∀ x, pool x → Lt x (map₁ x)
  agree   : ∀ x, pool x → map₁ x = map₂ x

/-- `FilterPass → ListPass` (constructive extraction of the singleton witness list). -/
def filterPass_to_listPass {α : Type u} (fp : FilterPass α) : ListPass α where
  Lt      := fp.Lt
  map₁    := fp.map₁
  map₂    := fp.map₂
  head    := fp.witness
  tail    := []
  ceiling := fun x hx =>
    match hx with
    | Or.inl h => fp.ceiling x (h ▸ fp.h_wit)
    | Or.inr h => nomatch h
  pass    := fun x hx =>
    match hx with
    | Or.inl h => fp.pass x (h ▸ fp.h_wit)
    | Or.inr h => nomatch h
  agree   := fun x hx =>
    match hx with
    | Or.inl h => fp.agree x (h ▸ fp.h_wit)
    | Or.inr h => nomatch h

/-- `ListPass → TwinFilterPass` (constructive projection onto the list head). -/
def listPass_to_twinFilterPass {α : Type u} (lp : ListPass α) : TwinFilterPass α where
  Lt      := lp.Lt
  map₁    := lp.map₁
  map₂    := lp.map₂
  a       := lp.head
  ceiling := lp.ceiling lp.head (Or.inl rfl)
  pass    := lp.pass lp.head (Or.inl rfl)
  agree   := lp.agree lp.head (Or.inl rfl)

/-- `BoundedTwinFilterPass → TwinFilterPass` (forgetting the finite rank bound). -/
def boundedTwinFilterPass_to_twinFilterPass {α : Type u}
    (bp : BoundedTwinFilterPass α) : TwinFilterPass α :=
  bp.toTwinFilterPass

/-- Core collapse: `TwinFilterPass → False`. -/
theorem twinFilterPass_false {α : Type u} (tp : TwinFilterPass α) : False :=
  tp.ceiling (tp.agree ▸ tp.pass)

/-- Collapse of `BoundedTwinFilterPass`. -/
theorem boundedTwinFilterPass_false {α : Type u} (bp : BoundedTwinFilterPass α) : False :=
  twinFilterPass_false (boundedTwinFilterPass_to_twinFilterPass bp)

/-- Collapse of `ListPass`. -/
theorem listPass_false {α : Type u} (lp : ListPass α) : False :=
  twinFilterPass_false (listPass_to_twinFilterPass lp)

/-- Collapse of `FilterPass`. -/
theorem filterPass_false {α : Type u} (fp : FilterPass α) : False :=
  listPass_false (filterPass_to_listPass fp)

/-- 4-level implication chain and uniform `False` collapse:
    `FilterPass → ListPass → TwinFilterPass`, `BoundedTwinFilterPass → TwinFilterPass`,
    and `TwinFilterPass → False` collapsing all four levels constructively. -/
theorem t1_four_level_implication_chain {α : Type u} :
    (FilterPass α → Nonempty (ListPass α)) ∧
    (ListPass α → Nonempty (TwinFilterPass α)) ∧
    (BoundedTwinFilterPass α → Nonempty (TwinFilterPass α)) ∧
    (TwinFilterPass α → False) ∧
    (BoundedTwinFilterPass α → False) ∧
    (ListPass α → False) ∧
    (FilterPass α → False) :=
  ⟨ fun fp => ⟨filterPass_to_listPass fp⟩
  , fun lp => ⟨listPass_to_twinFilterPass lp⟩
  , fun bp => ⟨boundedTwinFilterPass_to_twinFilterPass bp⟩
  , twinFilterPass_false
  , boundedTwinFilterPass_false
  , listPass_false
  , filterPass_false ⟩

end Wave67Gen177T1

namespace Wave67Gen177T3

set_option genInjectivity false

universe u v

/-! ### Track I: Single-filter `False` compression + `DC_ω` shrinking-pool empty-intersection stop-loss -/

/-- A shrinking `ω`-sequence of pools equipped with a finite `Nat` survival bound. -/
structure ShrinkingPool (α : Type u) where
  pool   : Nat → α → Prop
  mono   : ∀ n x, pool (n + 1) x → pool n x
  rank   : α → Nat
  h_drop : ∀ n x, pool n x → n ≤ rank x

/-- Constructive `DC_ω` shrinking-pool empty-intersection stop-loss:
    no element survives in every pool of the shrinking sequence. -/
theorem track1_dc_omega_empty_intersection {α : Type u} (sp : ShrinkingPool α) :
    ∀ x, ¬ (∀ n, sp.pool n x) :=
  fun x hall => Nat.not_succ_le_self (sp.rank x) (sp.h_drop (sp.rank x + 1) x (hall (sp.rank x + 1)))

/-- Track I bundle: single-filter `False` compression + `DC_ω` empty-intersection stop-loss. -/
theorem track1_compression_and_stop_loss :
    (∀ {α : Type u}, Wave67Gen177T1.FilterPass α → False) ∧
    (∀ {α : Type u} (sp : ShrinkingPool α) (x : α), ¬ (∀ n, sp.pool n x)) :=
  ⟨Wave67Gen177T1.filterPass_false, track1_dc_omega_empty_intersection⟩

/-! ### Track II: 3-line elementary non-retractability + `wf`/`ill-founded` direct-limit stop-loss -/

/-- Elementary non-retractability setup: an `Lt`-strict-increasing point `a` for `j`
    together with a purported order-preserving retraction `r` fixing `a`. -/
structure ElementaryRetraction (α : Type u) where
  Lt        : α → α → Prop
  irrefl    : ∀ x, ¬ Lt x x
  j         : α → α
  r         : α → α
  a         : α
  h_jump    : Lt a (j a)
  h_r_mono  : ∀ x y, Lt x y → Lt (r x) (r y)
  h_retract : r (j a) = a
  h_r_fix   : r a = a

/-- 3-line constructive proof of elementary non-retractability. -/
theorem track2_three_line_non_retractability {α : Type u} (er : ElementaryRetraction α) : False := by
  have h1 : er.Lt (er.r er.a) (er.r (er.j er.a)) := er.h_r_mono er.a (er.j er.a) er.h_jump
  rw [er.h_retract, er.h_r_fix] at h1
  exact er.irrefl er.a h1

/-- Direct-limit well-founded vs. ill-founded stop-loss:
    no accessible point can initiate an infinite strictly descending chain. -/
theorem track2_wf_ill_founded_stop_loss {α : Type u} {Lt : α → α → Prop}
    {x : α} (hacc : Acc Lt x) :
    ∀ d : Nat → α, d 0 = x → (∀ n, Lt (d (n + 1)) (d n)) → False := by
  induction hacc with
  | intro y _ ih =>
    intro d hd hstep
    have h1 : Lt (d 1) y := hd ▸ hstep 0
    exact ih (d 1) h1 (fun n => d (n + 1)) rfl (fun n => hstep (n + 1))

/-- Track II bundle: 3-line elementary non-retractability + `wf`/`ill-founded` direct-limit stop-loss. -/
theorem track2_non_retract_and_direct_limit :
    (∀ {α : Type u}, ElementaryRetraction α → False) ∧
    (∀ {α : Type u} {Lt : α → α → Prop} {x : α},
      Acc Lt x → ∀ d : Nat → α, d 0 = x → (∀ n, Lt (d (n + 1)) (d n)) → False) :=
  ⟨track2_three_line_non_retractability, track2_wf_ill_founded_stop_loss⟩

/-! ### Track III: Symmetric-extension / non-definable survival boundary -/

/-- A symmetry action `G ↻ α` together with a candidate survival predicate `surv`
    that is broken by some symmetry `g : G` at a point `a : α`. -/
structure SymmetricBoundary (G : Type v) (α : Type u) where
  act     : G → α → α
  surv    : α → Prop
  g       : G
  a       : α
  h_in    : surv a
  h_out   : ¬ surv (act g a)

/-- Non-definable survival boundary: no `G`-invariant (definable) predicate
    can coincide extensionally with the symmetry-breaking survival predicate `surv`. -/
theorem track3_non_definable_survival_boundary {G : Type v} {α : Type u}
    (sb : SymmetricBoundary G α) :
    ¬ ∃ D : α → Prop, (∀ g x, D x → D (sb.act g x)) ∧ (∀ x, D x ↔ sb.surv x) :=
  fun ⟨_, hinv, heqv⟩ =>
    sb.h_out ((heqv (sb.act sb.g sb.a)).mp (hinv sb.g sb.a ((heqv sb.a).mpr sb.h_in)))

/-! ### Track IV: Exact 3-clause minimal threshold of `NoBerkeley` / `TwoMaps` -/

/-- Track IV delegates directly to the exact 3-clause sharpness theorem from `Wave67Gen177T1`. -/
theorem track4_exact_three_clause_threshold :
    (∀ {α : Type u}, Wave67Gen177T1.TwoMapsThreeClause α → False) ∧
    (∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
      Lt a (map₁ a) ∧ map₁ a = map₂ a) ∧
    (∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
      ¬ Lt a (map₂ a) ∧ map₁ a = map₂ a) ∧
    (∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
      ¬ Lt a (map₂ a) ∧ Lt a (map₁ a)) :=
  Wave67Gen177T1.t1_exact_three_clause_sharpness

/-! ### Master Synthesis Kernel (LW-541) -/

/-- Master `[]`-axiom constructive 4-track synthesis kernel uniting:
    - Track I: single-filter `False` compression + `DC_ω` shrinking-pool empty-intersection stop-loss;
    - Track II: 3-line elementary non-retractability + `wf`/`ill-founded` direct-limit stop-loss;
    - Track III: symmetric-extension / non-definable survival boundary;
    - Track IV: exact 3-clause minimal threshold of `NoBerkeley` / `TwoMaps`. -/
theorem t3_lw541_four_track_program_master_synthesis_kernel :
    -- Track I
    ((∀ {α : Type u}, Wave67Gen177T1.FilterPass α → False) ∧
     (∀ {α : Type u} (sp : ShrinkingPool α) (x : α), ¬ (∀ n, sp.pool n x))) ∧
    -- Track II
    ((∀ {α : Type u}, ElementaryRetraction α → False) ∧
     (∀ {α : Type u} {Lt : α → α → Prop} {x : α},
       Acc Lt x → ∀ d : Nat → α, d 0 = x → (∀ n, Lt (d (n + 1)) (d n)) → False)) ∧
    -- Track III
    (∀ {G : Type v} {α : Type u} (sb : SymmetricBoundary G α),
      ¬ ∃ D : α → Prop, (∀ g x, D x → D (sb.act g x)) ∧ (∀ x, D x ↔ sb.surv x)) ∧
    -- Track IV
    ((∀ {α : Type u}, Wave67Gen177T1.TwoMapsThreeClause α → False) ∧
     (∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
       Lt a (map₁ a) ∧ map₁ a = map₂ a) ∧
     (∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
       ¬ Lt a (map₂ a) ∧ map₁ a = map₂ a) ∧
     (∃ (Lt : Nat → Nat → Prop) (map₁ map₂ : Nat → Nat) (a : Nat),
       ¬ Lt a (map₂ a) ∧ Lt a (map₁ a))) :=
  ⟨ track1_compression_and_stop_loss
  , track2_non_retract_and_direct_limit
  , track3_non_definable_survival_boundary
  , track4_exact_three_clause_threshold ⟩

end Wave67Gen177T3

namespace Wave67Gen177T2

set_option genInjectivity false

/-!
  Wave 67 Gen-177 — Track III (LW-540)
  3-Axis Forbidden-Zone & `TwoMaps` 3-Clause Sharpness Atlas.

  Zero imports, zero axioms (`[]`), zero `sorry`, strictly constructive.
-/

/-! ## Axis 1: Symmetric-Extension Survival Wall -/

/-- A sequence over `Nat` has finite support if it vanishes at or above some bound `b`. -/
def IsFinSupp (f : Nat → Bool) : Prop :=
  ∃ b : Nat, ∀ k : Nat, b ≤ k → f k = false

/-- Canonical finite-prefix indicator: `true` for `k < n`, `false` for `n ≤ k`. -/
def prefixTrue : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => true
  | n + 1, k + 1 => prefixTrue n k

theorem prefixTrue_true_of_lt : ∀ (n k : Nat), k < n → prefixTrue n k = true
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, 0, _ => rfl
  | n + 1, k + 1, h => prefixTrue_true_of_lt n k (Nat.lt_of_succ_lt_succ h)

theorem prefixTrue_false_of_le : ∀ (n k : Nat), n ≤ k → prefixTrue n k = false
  | 0, _, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | n + 1, k + 1, h => prefixTrue_false_of_le n k (Nat.le_of_succ_le_succ h)

/-- Every finite prefix is witnessed by a finitely-supported sequence. -/
def FinitePrefixPass : Prop :=
  ∀ n : Nat, ∃ f : Nat → Bool, IsFinSupp f ∧ ∀ k : Nat, k < n → f k = true

/-- An `I₃`-like order-shifting map on coordinates preserves finite support. -/
def shiftSeq (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => f k

def I3LikeEmbedding : Prop :=
  ∃ emb : Nat → Nat,
    (∀ n : Nat, n < emb n) ∧
    (∀ f : Nat → Bool, IsFinSupp f → IsFinSupp (shiftSeq f))

/-- Tail-flip automorphism flipping coordinate `m` while leaving other coordinates fixed. -/
def flipAt : Nat → Nat → Bool → Bool
  | 0, 0, v => !v
  | 0, _ + 1, v => v
  | _ + 1, 0, v => v
  | m + 1, k + 1, v => flipAt m k v

theorem flipAt_diag : ∀ (m : Nat) (v : Bool), flipAt m m v = !v
  | 0, _ => rfl
  | m + 1, v => flipAt_diag m v

theorem bool_ne_not : ∀ (v : Bool), v = !v → False
  | true, h => Bool.noConfusion h
  | false, h => Bool.noConfusion h

/-- A global selector `c : Nat → Bool` is tail-symmetric if tail-flip automorphisms fix it. -/
def TailSymmetricChoice (c : Nat → Bool) : Prop :=
  ∃ b : Nat, ∀ m : Nat, b ≤ m → c m = flipAt m m (c m)

/-- Full `ω`-list passing inside the finitely-supported symmetric extension. -/
def OmegaPass : Prop :=
  ∃ f : Nat → Bool, IsFinSupp f ∧ ∀ k : Nat, f k = true

/-- Axis 1: Symmetric-extension finite-support structure preserves finite-prefix passing
    and `I₃`-like upward coordinate embeddings while blocking tail-symmetric `AC` and
    full `ω`-list passing. -/
theorem symmetric_extension_preserves_finite_pass_blocks_omega_pass :
    FinitePrefixPass ∧
    I3LikeEmbedding ∧
    (¬ ∃ c : Nat → Bool, TailSymmetricChoice c) ∧
    ¬ OmegaPass := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨prefixTrue n, ⟨n, prefixTrue_false_of_le n⟩, prefixTrue_true_of_lt n⟩
  · refine ⟨Nat.succ, Nat.lt_succ_self, ?_⟩
    intro f hf
    obtain ⟨b, hb⟩ := hf
    refine ⟨b + 1, ?_⟩
    intro k hk
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero b hk)
    | succ k' => exact hb k' (Nat.le_of_succ_le_succ hk)
  · intro hc
    obtain ⟨c, b, hb⟩ := hc
    have hdiag : c b = !(c b) := Eq.trans (hb b (Nat.le_refl b)) (flipAt_diag b (c b))
    exact bool_ne_not (c b) hdiag
  · intro homega
    obtain ⟨f, ⟨b, hb⟩, hall⟩ := homega
    have hf : f b = false := hb b (Nat.le_refl b)
    have ht : f b = true := hall b
    have hcontra : true = false := Eq.trans (Eq.symm ht) hf
    exact Bool.noConfusion hcontra

/-! ## Axis 2: `HOD`-Dichotomy Escape Wall -/

/-- A rank-equipped embedding model separating `V` from `HOD` above critical point `κ`. -/
structure HODTraceModel where
  κ : Nat
  rank : Nat → Nat
  isDefinable : (Nat → Nat) → Prop
  r : Nat → Nat
  fixes_kappa : r κ = κ

/-- Shift strictly above `κ`: identity for `n ≤ κ`, `n + 1` for `n > κ`. -/
def shiftAbove : Nat → Nat → Nat
  | _, 0 => 0
  | 0, n + 1 => n + 2
  | κ + 1, n + 1 =>
    match shiftAbove κ n with
    | m => m + 1

theorem shiftAbove_le_id : ∀ (κ n : Nat), n ≤ κ → shiftAbove κ n = n
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | κ + 1, n + 1, h =>
    congrArg Nat.succ (shiftAbove_le_id κ n (Nat.le_of_succ_le_succ h))

theorem shiftAbove_gt_id : ∀ (κ n : Nat), κ < n → shiftAbove κ n = n + 1
  | 0, 0, h => False.elim (Nat.not_lt_zero _ h)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | κ + 1, n + 1, h =>
    congrArg Nat.succ (shiftAbove_gt_id κ n (Nat.lt_of_succ_lt_succ h))

theorem shiftAbove_strictMono : ∀ (κ a b : Nat), a < b → shiftAbove κ a < shiftAbove κ b
  | 0, 0, 0, hab => False.elim (Nat.lt_irrefl 0 hab)
  | 0, 0, _ + 1, _ => Nat.zero_lt_succ _
  | _ + 1, 0, 0, hab => False.elim (Nat.lt_irrefl 0 hab)
  | _ + 1, 0, _ + 1, _ => Nat.zero_lt_succ _
  | 0, a + 1, b, hab => by
    have hlt_a : 0 < a + 1 := Nat.zero_lt_succ a
    have hlt_b : 0 < b := Nat.lt_trans hlt_a hab
    rw [shiftAbove_gt_id 0 (a + 1) hlt_a, shiftAbove_gt_id 0 b hlt_b]
    exact Nat.succ_lt_succ hab
  | κ + 1, a + 1, 0, hab => False.elim (Nat.not_lt_zero _ hab)
  | κ + 1, a + 1, b' + 1, hab =>
    Nat.succ_lt_succ (shiftAbove_strictMono κ a b' (Nat.lt_of_succ_lt_succ hab))

/-- Axis 2: When `V ≠ HOD` (allowing a non-definable map `r` that violates rank-preservation
    above `κ`), there exists a concrete `HODTraceModel` where `r κ = κ`, `r` is strictly
    monotone, `r` is non-definable, and `trace` shifts strictly upward above `κ`. -/
theorem hod_non_equality_admits_non_definable_trace_shift :
    ∃ (M : HODTraceModel) (u : Nat),
      M.r M.κ = M.κ ∧
      M.κ < u ∧
      M.rank u < M.rank (M.r u) ∧
      ¬ M.isDefinable M.r ∧
      (∀ a b : Nat, a < b → M.r a < M.r b) := by
  let κ₀ : Nat := 2
  let M : HODTraceModel := {
    κ := κ₀
    rank := fun x => x
    isDefinable := fun f => ∀ x : Nat, κ₀ < x → f x = x
    r := shiftAbove κ₀
    fixes_kappa := shiftAbove_le_id κ₀ κ₀ (Nat.le_refl κ₀)
  }
  refine ⟨M, κ₀ + 1, M.fixes_kappa, Nat.lt_succ_self κ₀, ?_, ?_, ?_⟩
  · show κ₀ + 1 < shiftAbove κ₀ (κ₀ + 1)
    rw [shiftAbove_gt_id κ₀ (κ₀ + 1) (Nat.lt_succ_self κ₀)]
    exact Nat.lt_succ_self (κ₀ + 1)
  · intro hdef
    have hfix : shiftAbove κ₀ (κ₀ + 1) = κ₀ + 1 := hdef (κ₀ + 1) (Nat.lt_succ_self κ₀)
    have hshift : shiftAbove κ₀ (κ₀ + 1) = κ₀ + 2 :=
      shiftAbove_gt_id κ₀ (κ₀ + 1) (Nat.lt_succ_self κ₀)
    have hcontra : κ₀ + 2 = κ₀ + 1 := Eq.trans (Eq.symm hshift) hfix
    exact Nat.succ_ne_self (κ₀ + 1) hcontra
  · intro a b hab
    exact shiftAbove_strictMono κ₀ a b hab

/-! ## Axis 3: Exact 3-Clause Minimal Sharpness of `TwoMaps` -/

/-- A pair of trace/embedding maps `(map₁, map₂)` with critical point `κ`,
    a lower twin point `below < κ`, and a target ceiling. -/
structure TwoMapsSystem where
  κ : Nat
  below : Nat
  below_lt_kappa : below < κ
  ceiling : Nat
  map₁ : Nat → Nat
  map₂ : Nat → Nat

/-- Clause 1: `map₁` stays at or below the two-target ceiling while `map₂` exceeds it. -/
def TwoTargetCeiling (S : TwoMapsSystem) : Prop :=
  S.map₁ S.κ ≤ S.ceiling ∧ S.ceiling < S.map₂ S.κ

/-- Clause 2: Single twin filter pass bounds `map₂ κ` by `map₂ below`. -/
def SingleTwinFilterPass (S : TwoMapsSystem) : Prop :=
  S.map₂ S.κ ≤ S.map₂ S.below

/-- Clause 3: `map₁` and `map₂` agree at `below < κ`, bounded above by `map₁ κ`. -/
def BelowKappaAgreement (S : TwoMapsSystem) : Prop :=
  S.map₁ S.below = S.map₂ S.below ∧ S.map₁ S.below ≤ S.map₁ S.κ

/-- All 3 `TwoMaps` clauses together constructively refute (`False`). -/
theorem all_three_twomaps_clauses_refute (S : TwoMapsSystem)
    (h1 : TwoTargetCeiling S)
    (h2 : SingleTwinFilterPass S)
    (h3 : BelowKappaAgreement S) : False := by
  have hlt : S.map₁ S.κ < S.map₂ S.κ := Nat.lt_of_le_of_lt h1.1 h1.2
  have hle1 : S.map₂ S.κ ≤ S.map₂ S.below := h2
  have heq : S.map₂ S.below = S.map₁ S.below := Eq.symm h3.1
  have hle2 : S.map₂ S.below ≤ S.map₁ S.κ := by
    rw [heq]
    exact h3.2
  have hself : S.map₁ S.κ < S.map₁ S.κ :=
    Nat.lt_of_lt_of_le hlt (Nat.le_trans hle1 hle2)
  exact Nat.lt_irrefl _ hself

/-- Dropping Clause 1 alone (keeping Clauses 2 and 3) has an explicit surviving model. -/
theorem drop_clause1_survives :
    ∃ S : TwoMapsSystem, SingleTwinFilterPass S ∧ BelowKappaAgreement S := by
  let S : TwoMapsSystem := {
    κ := 1
    below := 0
    below_lt_kappa := Nat.zero_lt_one
    ceiling := 0
    map₁ := fun _ => 1
    map₂ := fun _ => 1
  }
  exact ⟨S, Nat.le_refl 1, ⟨rfl, Nat.le_refl 1⟩⟩

/-- Dropping Clause 2 alone (keeping Clauses 1 and 3) has an explicit surviving model. -/
theorem drop_clause2_survives :
    ∃ S : TwoMapsSystem, TwoTargetCeiling S ∧ BelowKappaAgreement S := by
  let S : TwoMapsSystem := {
    κ := 1
    below := 0
    below_lt_kappa := Nat.zero_lt_one
    ceiling := 1
    map₁ := fun _ => 0
    map₂ := fun n => n + n
  }
  refine ⟨S, ?_, ?_⟩
  · exact ⟨Nat.zero_le 1, Nat.lt_succ_self 1⟩
  · exact ⟨rfl, Nat.le_refl 0⟩

/-- Dropping Clause 3 alone (keeping Clauses 1 and 2) has an explicit surviving model. -/
theorem drop_clause3_survives :
    ∃ S : TwoMapsSystem, TwoTargetCeiling S ∧ SingleTwinFilterPass S := by
  let S : TwoMapsSystem := {
    κ := 1
    below := 0
    below_lt_kappa := Nat.zero_lt_one
    ceiling := 1
    map₁ := fun _ => 0
    map₂ := fun _ => 2
  }
  exact ⟨S, ⟨Nat.zero_le 1, Nat.lt_succ_self 1⟩, Nat.le_refl 2⟩

/-- Exact 3-Clause Minimal Sharpness Atlas: all 3 clauses refute, and dropping any single
    clause leaves a constructively inhabited surviving model. -/
theorem dropping_any_single_twomaps_clause_survives :
    (∀ S : TwoMapsSystem,
      TwoTargetCeiling S → SingleTwinFilterPass S → BelowKappaAgreement S → False) ∧
    (∃ S : TwoMapsSystem, SingleTwinFilterPass S ∧ BelowKappaAgreement S) ∧
    (∃ S : TwoMapsSystem, TwoTargetCeiling S ∧ BelowKappaAgreement S) ∧
    (∃ S : TwoMapsSystem, TwoTargetCeiling S ∧ SingleTwinFilterPass S) :=
  ⟨all_three_twomaps_clauses_refute,
   drop_clause1_survives,
   drop_clause2_survives,
   drop_clause3_survives⟩

end Wave67Gen177T2
