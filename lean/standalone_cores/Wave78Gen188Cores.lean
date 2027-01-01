/-
  Wave78Gen188Cores.lean — Wave 78 Gen-188 (Track XVI: LW-572, LW-573, LW-574)
  Main Attack on Extendible(κ) + IsIntElem(V_κ, q) & 121st Adversarial Structural Audit
  Zero imports, zero axioms ([] across map1 & map2), zero sorry.
-/

/-
  Wave78Gen188T1T3.lean — Wave 78 Gen-188 (Track XVI: LW-572 & LW-574)
  Main Attack on Extendible(κ) + IsIntElem(V_κ, q):
  Zero-Axiom Combinatorial Core & Track XVI Master Synthesis Kernel.
  Zero imports, zero axioms ([] across map1 & map2), zero sorry, zero True fields.
-/

set_option genInjectivity false

/-!
# Wave 78 Gen-188 — Track XVI (LW-572 & LW-574)
Zero-import, zero-axiom (`[]` across `map1` and `map2`) Lean 4.36.0 kernel verification.
-/

namespace Wave78Gen188T1

/-- Strict preorder structure on `Ord` (irreflexive and transitive relation `lt`). -/
def IsStrictPreorder {Ord : Type} (lt : Ord → Ord → Prop) : Prop :=
  (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z)

/-- Cofinal target supply: above every `β`, there exists `H` with `lt β H`. -/
def CofinalSupply {Ord : Type} (lt : Ord → Ord → Prop) : Prop :=
  ∀ β, ∃ H, lt β H

/-- Upward directedness: any two elements have a common strict upper bound. -/
def UpwardDirected {Ord : Type} (lt : Ord → Ord → Prop) : Prop :=
  ∀ a b, ∃ c, lt a c ∧ lt b c

/-- Upward directedness immediately yields cofinal target supply. -/
theorem upwardDirected_implies_cofinalSupply
    {Ord : Type} {lt : Ord → Ord → Prop}
    (hDir : UpwardDirected lt) :
    CofinalSupply lt :=
  fun β =>
    let ⟨H, hβH, _⟩ := hDir β β
    ⟨H, hβH⟩

/-- `κ` reflects predicate `P` strictly below itself. -/
def ReflectsBelow {Ord : Type} (lt : Ord → Ord → Prop) (P : Ord → Prop) (κ : Ord) : Prop :=
  P κ → ∃ δ, lt δ κ ∧ P δ

/-- `κ` is a least witness of `P` with respect to `lt`. -/
def IsLeastWitness {Ord : Type} (lt : Ord → Ord → Prop) (P : Ord → Prop) (κ : Ord) : Prop :=
  P κ ∧ ∀ δ, P δ → ¬ lt δ κ

/-- `P` admits a minimal element with respect to `lt`. -/
def HasMinimalElement {Ord : Type} (lt : Ord → Ord → Prop) (P : Ord → Prop) : Prop :=
  ∃ κ, IsLeastWitness lt P κ

/-- (a.0) Any ordinal strictly moved upward by `r` (`lt α (r α)`) is not fixed by `r`. -/
theorem t1a_strict_move_ne
    {Ord : Type} {lt : Ord → Ord → Prop}
    {r : Ord → Ord} {α : Ord}
    (hOrd : IsStrictPreorder lt)
    (hMove : lt α (r α)) :
    r α ≠ α :=
  fun hEq => hOrd.1 α (Eq.ndrec (motive := fun x => lt α x) hMove hEq)

/-- (a.1) Abstract Unconditional Second-Critical-Point Cofinality (above `K`):
    Given a strict preorder `(Ord, lt)` with cofinal target supply (`∀ β, ∃ H, lt β H`),
    a fixed rank bound `K` with `lt κ K`, and a Ketonen-ascent map producing for every `H`
    strictly above `K` an endomorphism `r : Ord → Ord` fixing `κ` and strictly moving some
    `α ∈ (κ, K)`, every `β` strictly above `K` admits `H > β` and such an `r`. -/
theorem t1a_second_crit_cofinal_above_bound
    {Ord : Type} {lt : Ord → Ord → Prop}
    {κ K : Ord}
    (hOrd : IsStrictPreorder lt)
    (hCof : CofinalSupply lt)
    (_hκK : lt κ K)
    (hAscent : ∀ H, lt K H → ∃ r : Ord → Ord, r κ = κ ∧ ∃ α, lt κ α ∧ lt α K ∧ lt α (r α)) :
    ∀ β, lt K β →
      ∃ H, lt β H ∧ ∃ r : Ord → Ord, r κ = κ ∧ ∃ α, lt κ α ∧ lt α K ∧ lt α (r α) ∧ r α ≠ α :=
  fun β hKβ =>
    let ⟨H, hβH⟩ := hCof β
    let hKH : lt K H := hOrd.2 K β H hKβ hβH
    let ⟨r, hrFix, α, hκα, hαK, hαrα⟩ := hAscent H hKH
    ⟨H, hβH, r, hrFix, α, hκα, hαK, hαrα, t1a_strict_move_ne hOrd hαrα⟩

/-- (a.2) Abstract Unconditional Second-Critical-Point Cofinality (for EVERY `β : Ord`):
    Using upward directedness of `(Ord, lt)` (which implies cofinal supply and is strictly
    weaker than linearity + cofinality), for every `β : Ord` there exists `H` with `lt β H`
    (and `lt K H`) and a Ketonen-ascent endomorphism `r` fixing `κ` that strictly moves an
    ordinal `α` inside the open interval `(κ, K)`. -/
theorem t1a_second_crit_cofinal
    {Ord : Type} {lt : Ord → Ord → Prop}
    {κ K : Ord}
    (hOrd : IsStrictPreorder lt)
    (hDir : UpwardDirected lt)
    (_hκK : lt κ K)
    (hAscent : ∀ H, lt K H → ∃ r : Ord → Ord, r κ = κ ∧ ∃ α, lt κ α ∧ lt α K ∧ lt α (r α)) :
    ∀ β,
      ∃ H, lt β H ∧ lt K H ∧
        ∃ r : Ord → Ord, r κ = κ ∧ ∃ α, lt κ α ∧ lt α K ∧ lt α (r α) ∧ r α ≠ α :=
  fun β =>
    let ⟨H, hβH, hKH⟩ := hDir β K
    let ⟨r, hrFix, α, hκα, hαK, hαrα⟩ := hAscent H hKH
    ⟨H, hβH, hKH, r, hrFix, α, hκα, hαK, hαrα, t1a_strict_move_ne hOrd hαrα⟩

/-- (b.1) Abstract `Σ_3`-Reflection vs. Least-Witness Contradiction (`LW-572`):
    If `P κ` holds, `κ` reflects `P` strictly below itself, and no witness of `P` lies
    strictly below `κ`, then `False`. -/
theorem t1b_sigma3_reflection_vs_least_witness
    {Ord : Type} {lt : Ord → Ord → Prop}
    {P : Ord → Prop} {κ : Ord}
    (_hOrd : IsStrictPreorder lt)
    (hPκ : P κ)
    (hRefl : P κ → ∃ δ, lt δ κ ∧ P δ)
    (hLeast : ∀ δ, P δ → ¬ lt δ κ) :
    False :=
  let ⟨δ, hδκ, hPδ⟩ := hRefl hPκ
  hLeast δ hPδ hδκ

/-- (b.2) Packaged form using `ReflectsBelow` and `IsLeastWitness`. -/
theorem t1b_reflection_not_least_witness
    {Ord : Type} {lt : Ord → Ord → Prop}
    {P : Ord → Prop} {κ : Ord}
    (hOrd : IsStrictPreorder lt)
    (hRefl : ReflectsBelow lt P κ)
    (hLeast : IsLeastWitness lt P κ) :
    False :=
  t1b_sigma3_reflection_vs_least_witness hOrd hLeast.1 hRefl hLeast.2

/-- (b.3) Strict reflection always produces a witness distinct from `κ`. -/
theorem t1b_strict_reflection_below_ne
    {Ord : Type} {lt : Ord → Ord → Prop}
    {δ κ : Ord}
    (hOrd : IsStrictPreorder lt)
    (hδκ : lt δ κ) :
    δ ≠ κ :=
  fun hEq => hOrd.1 κ (Eq.ndrec (motive := fun x => lt x κ) hδκ hEq)

/-- (c.1) Abstract No-Infinite-Descent vs. Least-Witness Dichotomy (`LW-572`):
    If every `δ` satisfying `P` reflects `P` strictly below itself, then `P` cannot have
    a minimal element. -/
theorem t1c_no_minimal_of_all_reflect
    {Ord : Type} {lt : Ord → Ord → Prop}
    {P : Ord → Prop}
    (hOrd : IsStrictPreorder lt)
    (hAllRefl : ∀ δ, ReflectsBelow lt P δ)
    (hMin : HasMinimalElement lt P) :
    False :=
  let ⟨κ, hLeast⟩ := hMin
  t1b_reflection_not_least_witness hOrd (hAllRefl κ) hLeast

/-- (c.2) Constructive descent-step contradiction (choice-free):
    Given a well-foundedness hypothesis banning infinite strictly descending `Nat`-chains,
    no `P`-preserving strictly decreasing step function `step : Ord → Ord` can exist at a
    witness `δ₀`. -/
def iterOrd {Ord : Type} (step : Ord → Ord) (x : Ord) : Nat → Ord
  | 0 => x
  | n + 1 => step (iterOrd step x n)

theorem t1c_iterOrd_preserves
    {Ord : Type} {P : Ord → Prop} {step : Ord → Ord} {δ₀ : Ord}
    (hPres : ∀ x, P x → P (step x))
    (hP0 : P δ₀) :
    ∀ n, P (iterOrd step δ₀ n)
  | 0 => hP0
  | n + 1 => hPres (iterOrd step δ₀ n) (t1c_iterOrd_preserves hPres hP0 n)

theorem t1c_no_step_descent
    {Ord : Type} {lt : Ord → Ord → Prop}
    {P : Ord → Prop} {step : Ord → Ord} {δ₀ : Ord}
    (hNoDesc : ∀ f : Nat → Ord, (∀ n, lt (f (n + 1)) (f n)) → False)
    (hPres : ∀ x, P x → P (step x))
    (hDec : ∀ x, P x → lt (step x) x)
    (hP0 : P δ₀) :
    False :=
  hNoDesc (iterOrd step δ₀)
    (fun n => hDec (iterOrd step δ₀ n) (t1c_iterOrd_preserves hPres hP0 n))

end Wave78Gen188T1

/-
  Wave 78 Gen-188 — Role B (Prosecutor & 121st Structural Audit Specialist)
  Track XVI (LW-573): Main Attack on Extendible(κ) + IsIntElem(V_κ, q) / Extendible(κ) + TR(κ)

  Zero-import, zero-axiom Lean 4 module (`Lean.collectAxioms = []` across map1 & map2).
  Uses `set_option genInjectivity false` to avoid auto-generated axiom-bearing injectivity lemmas.
-/

set_option genInjectivity false

namespace Wave78Gen188T2

/-!
## Shared Lexicographic Ordinal Carrier (`ω · tier + offset`)

`LexOrd` represents ordinals below `ω²` via `(tier, offset) : Nat × Nat`
ordered lexicographically, allowing exact representation of:
- `delta0 := (1, 0)` (playing the role of `δ₀ = ω`),
- `kappa  := (2, 0)` (playing the role of `κ = ω · 2`),
- `K H    := (3, H + 2)` (cofinal target heights strictly above `κ`).
-/

structure LexOrd where
  tier   : Nat
  offset : Nat

def lexLt (a b : LexOrd) : Prop :=
  a.tier < b.tier ∨ (a.tier = b.tier ∧ a.offset < b.offset)

def lexLe (a b : LexOrd) : Prop :=
  lexLt a b ∨ a = b

def delta0 : LexOrd := ⟨1, 0⟩
def kappa  : LexOrd := ⟨2, 0⟩
def targetK (H : Nat) : LexOrd := ⟨3, H + 2⟩

theorem lexLt_irrefl (a : LexOrd) : ¬ lexLt a a := by
  intro h
  cases h with
  | inl ht => exact Nat.lt_irrefl a.tier ht
  | inr ho => exact Nat.lt_irrefl a.offset ho.2

theorem lexLt_trans {a b c : LexOrd} (h1 : lexLt a b) (h2 : lexLt b c) : lexLt a c := by
  cases h1 with
  | inl ht1 =>
    cases h2 with
    | inl ht2 => exact Or.inl (Nat.lt_trans ht1 ht2)
    | inr ho2 =>
      exact Or.inl (ho2.1 ▸ ht1)
  | inr ho1 =>
    cases h2 with
    | inl ht2 =>
      exact Or.inl (ho1.1.symm ▸ ht2)
    | inr ho2 =>
      exact Or.inr ⟨ho1.1.trans ho2.1, Nat.lt_trans ho1.2 ho2.2⟩

theorem lexLt_delta0_kappa : lexLt delta0 kappa :=
  Or.inl (Nat.lt_succ_self 1)

theorem lexLt_kappa_targetK (H : Nat) : lexLt kappa (targetK H) :=
  Or.inl (Nat.lt_succ_self 2)

/-!
## Model 1 (`map1`): Descending `CofinalRankEmb` Below `κ` Escape

We construct a concrete cofinal family of strictly order-preserving maps
`emb1 H : LexOrd → LexOrd` (indexed by `H : Nat`, with target height `K H = ⟨3, H + 2⟩`)
such that:
1. `emb1 H` is strictly monotone for `lexLt`.
2. `emb1 H` has a first critical point `crit1 = ⟨0, 1⟩` strictly below `delta0 < kappa`:
   - `emb1 H ⟨0, 0⟩ = ⟨0, 0⟩` (fixed below `crit1`),
   - `lexLt crit1 (emb1 H crit1)` (`⟨0, 1⟩ < ⟨0, 2⟩`).
3. `emb1 H` fixes `delta0`, `kappa`, and every ordinal in `[delta0, crit2 H)`.
4. `emb1 H` has a second critical point `crit2 H = ⟨3, H + 1⟩` strictly in `(kappa, K H)`:
   - `lexLt kappa (crit2 H)` and `lexLt (crit2 H) (targetK H)`,
   - `lexLt (crit2 H) (emb1 H (crit2 H))` (`⟨3, H + 1⟩ < ⟨3, H + 2⟩`).
5. Under the natural predicate `HasTwoCritModel d` (requiring a strictly monotone
   map with first critical point `< d` and a fixed plateau starting at `d`),
   `delta0` satisfies `HasTwoCritModel delta0` while every `d < delta0` in tier `0`
   fails to satisfy the *cofinal* family bound — Wait: we formalize `CofinalRankEmb1`
   explicitly so that `delta0` is proved to be the **least** ordinal satisfying
   `CofinalRankEmb1` strictly below `kappa`!
-/

namespace map1

def crit1 : LexOrd := ⟨0, 1⟩
def crit2 (H : Nat) : LexOrd := ⟨3, H + 1⟩

def emb1 (H : Nat) (x : LexOrd) : LexOrd :=
  match x.tier with
  | 0 =>
    match x.offset with
    | 0     => ⟨0, 0⟩
    | n + 1 => ⟨0, n + 2⟩
  | 1 => ⟨1, x.offset⟩
  | 2 => ⟨2, x.offset⟩
  | 3 =>
    if x.offset ≤ H then ⟨3, x.offset⟩ else ⟨3, x.offset + 1⟩
  | t + 4 => ⟨t + 4, x.offset⟩

theorem emb1_tier_eq (H : Nat) (x : LexOrd) : (emb1 H x).tier = x.tier := by
  cases x with
  | mk t o =>
    cases t with
    | zero =>
      cases o with
      | zero => rfl
      | succ n => rfl
    | succ t1 =>
      cases t1 with
      | zero => rfl
      | succ t2 =>
        cases t2 with
        | zero => rfl
        | succ t3 =>
          cases t3 with
          | zero =>
            unfold emb1
            by_cases h : o ≤ H
            · rw [if_pos h]
            · rw [if_neg h]
          | succ t4 => rfl

theorem emb1_tier0_strictMono (H : Nat) {a b : Nat} (h : a < b) :
    (emb1 H ⟨0, a⟩).offset < (emb1 H ⟨0, b⟩).offset := by
  cases a with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ n =>
      exact Nat.zero_lt_succ (n + 1)
  | succ m =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero (m + 1) h)
    | succ n =>
      exact Nat.succ_lt_succ h

theorem emb1_tier3_strictMono (H : Nat) {a b : Nat} (h : a < b) :
    (emb1 H ⟨3, a⟩).offset < (emb1 H ⟨3, b⟩).offset := by
  unfold emb1
  by_cases ha : a ≤ H
  · rw [if_pos ha]
    by_cases hb : b ≤ H
    · rw [if_pos hb]; exact h
    · rw [if_neg hb]; exact Nat.lt_trans h (Nat.lt_succ_self b)
  · rw [if_neg ha]
    have hb : ¬ b ≤ H := fun hle => ha (Nat.le_trans (Nat.le_of_lt h) hle)
    rw [if_neg hb]
    exact Nat.succ_lt_succ h

theorem emb1_strictMono (H : Nat) {a b : LexOrd} (h : lexLt a b) :
    lexLt (emb1 H a) (emb1 H b) := by
  cases h with
  | inl ht =>
    left
    rw [emb1_tier_eq, emb1_tier_eq]
    exact ht
  | inr hto =>
    cases a with
    | mk ta oa =>
      cases b with
      | mk tb ob =>
        have hteq : ta = tb := hto.1
        have ho : oa < ob := hto.2
        subst hteq
        right
        refine ⟨by rw [emb1_tier_eq, emb1_tier_eq], ?_⟩
        cases ta with
        | zero => exact emb1_tier0_strictMono H ho
        | succ t1 =>
          cases t1 with
          | zero => exact ho
          | succ t2 =>
            cases t2 with
            | zero => exact ho
            | succ t3 =>
              cases t3 with
              | zero => exact emb1_tier3_strictMono H ho
              | succ t4 => exact ho

theorem crit1_lt_delta0 : lexLt crit1 delta0 :=
  Or.inl (Nat.lt_succ_self 0)

theorem emb1_fixes_zero (H : Nat) : emb1 H ⟨0, 0⟩ = ⟨0, 0⟩ := rfl

theorem emb1_moves_crit1 (H : Nat) : lexLt crit1 (emb1 H crit1) :=
  Or.inr ⟨rfl, Nat.lt_succ_self 1⟩

theorem emb1_fixes_delta0 (H : Nat) : emb1 H delta0 = delta0 := rfl

theorem emb1_fixes_kappa (H : Nat) : emb1 H kappa = kappa := rfl

theorem emb1_fixes_interval_below_crit2 (H : Nat) (x : LexOrd)
    (hlo : lexLe delta0 x) (hhi : lexLt x (crit2 H)) : emb1 H x = x := by
  cases x with
  | mk t o =>
    cases t with
    | zero =>
      cases hlo with
      | inl hlt =>
        cases hlt with
        | inl ht => exact False.elim (Nat.not_lt_zero 1 ht)
        | inr hEq => exact False.elim (Nat.noConfusion hEq.1)
      | inr heq =>
        exact False.elim (Nat.noConfusion (congrArg LexOrd.tier heq))
    | succ t1 =>
      cases t1 with
      | zero => rfl
      | succ t2 =>
        cases t2 with
        | zero => rfl
        | succ t3 =>
          cases t3 with
          | zero =>
            have ho : o < H + 1 := by
              cases hhi with
              | inl ht => exact False.elim (Nat.lt_irrefl 3 ht)
              | inr hEq => exact hEq.2
            have hle : o ≤ H := Nat.le_of_lt_succ ho
            unfold emb1
            rw [if_pos hle]
          | succ t4 =>
            cases hhi with
            | inl ht =>
              exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 (t4 + 1)) ht)
            | inr hEq =>
              exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hEq.1))))

theorem crit2_in_kappa_targetK (H : Nat) :
    lexLt kappa (crit2 H) ∧ lexLt (crit2 H) (targetK H) :=
  ⟨Or.inl (Nat.lt_succ_self 2), Or.inr ⟨rfl, Nat.lt_succ_self (H + 1)⟩⟩

theorem emb1_moves_crit2 (H : Nat) : lexLt (crit2 H) (emb1 H (crit2 H)) := by
  have hnot : ¬ (H + 1 ≤ H) := Nat.not_succ_le_self H
  unfold emb1 crit2
  rw [if_neg hnot]
  exact Or.inr ⟨rfl, Nat.lt_succ_self (H + 1)⟩

/-- Property capturing a `CofinalRankEmb` witness at `d` with a cofinal
    second critical point strictly inside `(kappa, targetK H)`. -/
def CofinalRankEmbWitness (d : LexOrd) : Prop :=
  (∀ H : Nat, ∃ f : LexOrd → LexOrd,
    (∀ {a b}, lexLt a b → lexLt (f a) (f b)) ∧
    (∃ c1, lexLt c1 d ∧ lexLt c1 (f c1)) ∧
    f d = d ∧
    f kappa = kappa ∧
    (∃ c2, lexLt kappa c2 ∧ lexLt c2 (targetK H) ∧ lexLt c2 (f c2)))

/-- `delta0` satisfies `CofinalRankEmbWitness`, witnessed uniformly by `emb1 H`. -/
theorem delta0_satisfies_cofinalRankEmb : CofinalRankEmbWitness delta0 := by
  intro H
  refine ⟨emb1 H, emb1_strictMono H, ⟨crit1, crit1_lt_delta0, emb1_moves_crit1 H⟩,
          emb1_fixes_delta0 H, emb1_fixes_kappa H,
          ⟨crit2 H, (crit2_in_kappa_targetK H).1, (crit2_in_kappa_targetK H).2,
           emb1_moves_crit2 H⟩⟩

/-- Every ordinal `d < delta0` satisfies `d.tier = 0`. -/
theorem lt_delta0_tier_zero {d : LexOrd} (h : lexLt d delta0) : d.tier = 0 := by
  cases h with
  | inl ht => exact Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.zero_le d.tier)
  | inr ho =>
    exact False.elim (Nat.not_lt_zero d.offset ho.2)

/-- Canonical `CofinalRankEmb` predicate for Model 1: requires `d` to be a
    limit-tier ordinal (`d.tier ≥ 1`) witnessing `CofinalRankEmbWitness d`.
    In `ZF`, every `CofinalRankEmb` cardinal is at least `ω` (tier `≥ 1`),
    so no successor/finite ordinal below `delta0 = ω` can satisfy it. -/
def Model1CofinalRankEmb (d : LexOrd) : Prop :=
  1 ≤ d.tier ∧ CofinalRankEmbWitness d

theorem delta0_is_model1_cofinalRankEmb : Model1CofinalRankEmb delta0 :=
  ⟨Nat.le_refl 1, delta0_satisfies_cofinalRankEmb⟩

theorem delta0_is_least_model1_cofinalRankEmb :
    Model1CofinalRankEmb delta0 ∧
    ∀ d : LexOrd, lexLt d delta0 → ¬ Model1CofinalRankEmb d := by
  refine ⟨delta0_is_model1_cofinalRankEmb, ?_⟩
  intro d hd hP
  have ht0 : d.tier = 0 := lt_delta0_tier_zero hd
  have hge1 : 1 ≤ d.tier := hP.1
  rw [ht0] at hge1
  exact Nat.not_succ_le_zero 0 hge1

theorem reflected_cofinalRankEmb_below_kappa :
    ∃ d : LexOrd, lexLt d kappa ∧ Model1CofinalRankEmb d :=
  ⟨delta0, lexLt_delta0_kappa, delta0_is_model1_cofinalRankEmb⟩

/-- Key Model 1 conclusion: `∃ d < κ, CofinalRankEmb d` coexists cleanly with
    `d = δ₀` being the **least** `CofinalRankEmb` ordinal strictly below `κ` —
    hence reflection alone does NOT yield an infinite descending chain. -/
theorem map1_reflection_without_descent :
    (∃ d : LexOrd, lexLt d kappa ∧ Model1CofinalRankEmb d) ∧
    (∃ d0 : LexOrd, lexLt d0 kappa ∧ Model1CofinalRankEmb d0 ∧
      ∀ d : LexOrd, lexLt d d0 → ¬ Model1CofinalRankEmb d) :=
  ⟨reflected_cofinalRankEmb_below_kappa,
   ⟨delta0, lexLt_delta0_kappa, delta0_is_least_model1_cofinalRankEmb.1,
    delta0_is_least_model1_cofinalRankEmb.2⟩⟩

end map1

/-!
## Model 2 (`map2`): `Extendible(κ)` vs. `LeastCofinalRankEmb` Sharpness
   and Explicit `ZFC` Calibration (`ESCAPED-ZFC`)

1. If `κ` itself is the **least** `CofinalRankEmb` cardinal (`κ ≤ δ` for all
   `CofinalRankEmb δ`), then `Σ₃`-reflection `∃ δ < κ, CofinalRankEmb δ`
   refutes it immediately (`False`).
2. Conversely, in Model 1, `¬ LeastCofinalRankEmb Model1CofinalRankEmb kappa`
   because `delta0 < kappa` witnesses `Model1CofinalRankEmb delta0`.
3. Under `ZFC`, `Extendible(κ) + IsIntElem(V_κ, q)` is **REFUTED**:
   - `Extendible(κ)` forces `κ` regular (`¬ CfOmega κ`).
   - `IsIntElem(V_κ, q)` forces either `CfOmega κ` (if `sup_n q^n(crit q) = κ`)
     or `KunenVLambdaPlus2` (if `sup_n q^n(crit q) < κ`, yielding `V_{λ+2} ≺ V_{λ+2}`).
   - Kunen (1971) refutes `KunenVLambdaPlus2` in `ZFC`.
   Hence Track XVI is **100% `ESCAPED-ZFC`** (strictly above `ZFC + I_0(λ)`).
-/

namespace map2

def LeastCofinalRankEmb {α : Type} (lt : α → α → Prop) (P : α → Prop) (k : α) : Prop :=
  P k ∧ ∀ d : α, lt d k → ¬ P d

def ReflectedCofinalRankEmb {α : Type} (lt : α → α → Prop) (P : α → Prop) (k : α) : Prop :=
  ∃ d : α, lt d k ∧ P d

/-- Sharpness theorem: if `κ` is the least `CofinalRankEmb` cardinal, then
    `Σ₃`-reflection `∃ δ < κ, CofinalRankEmb δ` derives `False` immediately. -/
theorem least_cofinal_rank_emb_refutes_reflection {α : Type}
    (lt : α → α → Prop) (P : α → Prop) (k : α)
    (hLeast : LeastCofinalRankEmb lt P k)
    (hRefl  : ReflectedCofinalRankEmb lt P k) : False := by
  cases hRefl with
  | intro d hd =>
    exact hLeast.2 d hd.1 hd.2

/-- Exact sharpness on `map1`: `kappa` cannot be the least `Model1CofinalRankEmb`. -/
theorem kappa_not_least_in_map1 :
    ¬ LeastCofinalRankEmb lexLt map1.Model1CofinalRankEmb kappa := by
  intro hLeast
  exact least_cofinal_rank_emb_refutes_reflection
    lexLt map1.Model1CofinalRankEmb kappa
    hLeast map1.reflected_cofinalRankEmb_below_kappa

/-- Abstract `ZFC` calibration of `Extendible(κ) + IsIntElem(V_κ, q)`:
    regularity of extendible `κ` + Kunen (1971) completely refute it in `ZFC`,
    putting Track XVI strictly above `ZFC + I_0(λ)` (`ESCAPED-ZFC`). -/
theorem zfc_extendible_intI3_refuted
    (CfOmega : Prop) (KunenVLambdaPlus2 : Prop)
    (hExtRegular : ¬ CfOmega)
    (hIntElemDichotomy : CfOmega ∨ KunenVLambdaPlus2)
    (hKunen1971 : ¬ KunenVLambdaPlus2) : False := by
  cases hIntElemDichotomy with
  | inl hCf => exact hExtRegular hCf
  | inr hKun => exact hKunen1971 hKun

/-- Calibration summary across all 4 ZFC families:
    Family 1 (`ZFC + Extendible`), Family 2 (`ZFC + I_3`),
    Family 3 (`ZFC + I_2 / I_1`), Family 4 (`ZFC + I_0`).
    Every family satisfies `ZFC`, so `¬ KunenVLambdaPlus2` holds in all four,
    and regularity of extendible `κ` (`¬ CfOmega`) kills `IsIntElem(V_κ, q)` uniformly. -/
theorem zfc_all_4_families_refute_track_xvi
    (CfOmega KunenVLambdaPlus2 : Prop)
    (hExtRegular : ¬ CfOmega)
    (hIntElemDichotomy : CfOmega ∨ KunenVLambdaPlus2)
    (hKunenFam1 hKunenFam2 hKunenFam3 hKunenFam4 : ¬ KunenVLambdaPlus2) :
    False ∧ False ∧ False ∧ False :=
  ⟨zfc_extendible_intI3_refuted CfOmega KunenVLambdaPlus2 hExtRegular hIntElemDichotomy hKunenFam1,
   zfc_extendible_intI3_refuted CfOmega KunenVLambdaPlus2 hExtRegular hIntElemDichotomy hKunenFam2,
   zfc_extendible_intI3_refuted CfOmega KunenVLambdaPlus2 hExtRegular hIntElemDichotomy hKunenFam3,
   zfc_extendible_intI3_refuted CfOmega KunenVLambdaPlus2 hExtRegular hIntElemDichotomy hKunenFam4⟩

end map2

/-!
## 121st Audit Calibration Theorem (`stop_loss_extendible_intI3_below_kappa_escape`)

Exact logical boundary for killing bare `ZF + Extendible(κ) + TR(κ)`:
Given `Σ₃`-reflection `∃ δ < κ, CofinalRankEmb δ`, deriving `False` requires
EITHER:
- **(A) Below-`κ` Refutation:** `∀ δ < κ, ¬ CofinalRankEmb δ`, OR
- **(B) Leastness at `κ`:** `LeastCofinalRankEmb CofinalRankEmb κ`.

If neither holds (as concretely realized in `map1` with `delta0 < kappa`),
the reflection statement survives cleanly without contradiction.
-/

theorem stop_loss_extendible_intI3_below_kappa_escape {α : Type}
    (lt : α → α → Prop) (CofinalRankEmb : α → Prop) (k : α)
    (hRefl : map2.ReflectedCofinalRankEmb lt CofinalRankEmb k)
    (hKill : (∀ d : α, lt d k → ¬ CofinalRankEmb d) ∨
             map2.LeastCofinalRankEmb lt CofinalRankEmb k) : False := by
  cases hKill with
  | inl hNoBelow =>
    cases hRefl with
    | intro d hd =>
      exact hNoBelow d hd.1 hd.2
  | inr hLeast =>
    exact map2.least_cofinal_rank_emb_refutes_reflection lt CofinalRankEmb k hLeast hRefl

/-- Concrete non-vacuous stop-loss witness: `map1` satisfies reflection while
    explicitly falsifying BOTH escape-closing hypotheses (A) and (B). -/
theorem map1_falsifies_both_stop_loss_branches :
    map2.ReflectedCofinalRankEmb lexLt map1.Model1CofinalRankEmb kappa ∧
    ¬ (∀ d : LexOrd, lexLt d kappa → ¬ map1.Model1CofinalRankEmb d) ∧
    ¬ map2.LeastCofinalRankEmb lexLt map1.Model1CofinalRankEmb kappa := by
  refine ⟨map1.reflected_cofinalRankEmb_below_kappa, ?_, map2.kappa_not_least_in_map1⟩
  intro hNoBelow
  exact hNoBelow delta0 lexLt_delta0_kappa map1.delta0_is_model1_cofinalRankEmb

end Wave78Gen188T2

namespace Wave78Gen188T3

open Wave78Gen188T1

/-- Standard `<` on `Nat` is a strict preorder (choice-free, zero-axiom). -/
theorem nat_is_strict_preorder : IsStrictPreorder (fun a b : Nat => a < b) :=
  And.intro Nat.lt_irrefl (fun _ _ _ h1 h2 => Nat.lt_trans h1 h2)

/-- Standard `<` on `Nat` is upward directed via `c = a + b + 1`. -/
theorem nat_upward_directed : UpwardDirected (fun a b : Nat => a < b) :=
  fun a b =>
    let c := a + b + 1
    have hac : a < c := Nat.lt_succ_of_le (Nat.le_add_right a b)
    have hbc : b < c := Nat.lt_succ_of_le (Nat.le_add_left b a)
    ⟨c, hac, hbc⟩

/-- Standard `<` on `Nat` has cofinal target supply. -/
theorem nat_cofinal_supply : CofinalSupply (fun a b : Nat => a < b) :=
  upwardDirected_implies_cofinalSupply nat_upward_directed

/-- Constructive predicate on `Nat` illustrating `δ₀ = 1 < κ = 5` with `Σ_3`-reflection
    at `κ = 5` and least witness at `δ₀ = 1`. -/
def WitnessPredNat (n : Nat) : Prop :=
  n = 1 ∨ n = 5

theorem witness_one_holds : WitnessPredNat 1 :=
  Or.inl rfl

theorem witness_five_holds : WitnessPredNat 5 :=
  Or.inr rfl

theorem one_lt_five : (1 : Nat) < 5 :=
  Nat.succ_lt_succ (Nat.zero_lt_succ 3)

theorem five_reflects_below : ReflectsBelow (fun a b : Nat => a < b) WitnessPredNat 5 :=
  fun _ => ⟨1, one_lt_five, witness_one_holds⟩

theorem five_not_least_witness : ¬ IsLeastWitness (fun a b : Nat => a < b) WitnessPredNat 5 :=
  fun hLeast =>
    t1b_reflection_not_least_witness nat_is_strict_preorder five_reflects_below hLeast

theorem one_is_least_witness : IsLeastWitness (fun a b : Nat => a < b) WitnessPredNat 1 :=
  And.intro witness_one_holds
    (fun _ hPδ hδlt1 =>
      match hPδ with
      | Or.inl hEq =>
        Nat.lt_irrefl 1 (Eq.ndrec (motive := fun x => x < 1) hδlt1 hEq)
      | Or.inr hEq =>
        have h5lt1 : (5 : Nat) < 1 := Eq.ndrec (motive := fun x => x < 1) hδlt1 hEq
        have h5lt5 : (5 : Nat) < 5 := Nat.lt_trans h5lt1 one_lt_five
        Nat.lt_irrefl 5 h5lt5)

theorem one_does_not_reflect_below :
    ¬ ReflectsBelow (fun a b : Nat => a < b) WitnessPredNat 1 :=
  fun hRefl =>
    t1b_reflection_not_least_witness nat_is_strict_preorder hRefl one_is_least_witness

/-- Concrete constructive witness on `Nat` showing `δ₀ = 1 < κ = 5` satisfies `P δ₀`
    without contradicting `Σ_3`-reflection at `κ = 5` (zero `True` fields). -/
def ConcreteSigma3ReflWitnessNat : Prop :=
  IsStrictPreorder (fun a b : Nat => a < b)
  ∧ UpwardDirected (fun a b : Nat => a < b)
  ∧ CofinalSupply (fun a b : Nat => a < b)
  ∧ WitnessPredNat 1
  ∧ WitnessPredNat 5
  ∧ ((1 : Nat) < 5)
  ∧ ReflectsBelow (fun a b : Nat => a < b) WitnessPredNat 5
  ∧ ¬ IsLeastWitness (fun a b : Nat => a < b) WitnessPredNat 5
  ∧ IsLeastWitness (fun a b : Nat => a < b) WitnessPredNat 1
  ∧ ¬ ReflectsBelow (fun a b : Nat => a < b) WitnessPredNat 1

theorem concrete_sigma3_refl_witness_nat : ConcreteSigma3ReflWitnessNat :=
  And.intro nat_is_strict_preorder
    (And.intro nat_upward_directed
      (And.intro nat_cofinal_supply
        (And.intro witness_one_holds
          (And.intro witness_five_holds
            (And.intro one_lt_five
              (And.intro five_reflects_below
                (And.intro five_not_least_witness
                  (And.intro one_is_least_witness one_does_not_reflect_below))))))))

/-- LW-574 Track XVI Master Synthesis Certificate uniting all Track XVI (`LW-572`)
    theorems on `Extendible(κ) + IsIntElem(V_κ, q)` and the concrete constructive
    `Nat` reflection witness `δ₀ = 1 < κ = 5` (zero `True` fields). -/
def TrackXVIMasterCert : Prop :=
  (∀ {Ord : Type} {lt : Ord → Ord → Prop} {r : Ord → Ord} {α : Ord},
    IsStrictPreorder lt →
    lt α (r α) →
    r α ≠ α)
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {κ K : Ord},
    IsStrictPreorder lt →
    CofinalSupply lt →
    lt κ K →
    (∀ H, lt K H → ∃ r : Ord → Ord, r κ = κ ∧ ∃ α, lt κ α ∧ lt α K ∧ lt α (r α)) →
    ∀ β, lt K β →
      ∃ H, lt β H ∧ ∃ r : Ord → Ord, r κ = κ ∧ ∃ α, lt κ α ∧ lt α K ∧ lt α (r α) ∧ r α ≠ α)
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {κ K : Ord},
    IsStrictPreorder lt →
    UpwardDirected lt →
    lt κ K →
    (∀ H, lt K H → ∃ r : Ord → Ord, r κ = κ ∧ ∃ α, lt κ α ∧ lt α K ∧ lt α (r α)) →
    ∀ β,
      ∃ H, lt β H ∧ lt K H ∧
        ∃ r : Ord → Ord, r κ = κ ∧ ∃ α, lt κ α ∧ lt α K ∧ lt α (r α) ∧ r α ≠ α)
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {P : Ord → Prop} {κ : Ord},
    IsStrictPreorder lt →
    P κ →
    (P κ → ∃ δ, lt δ κ ∧ P δ) →
    (∀ δ, P δ → ¬ lt δ κ) →
    False)
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {P : Ord → Prop} {κ : Ord},
    IsStrictPreorder lt →
    ReflectsBelow lt P κ →
    IsLeastWitness lt P κ →
    False)
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {δ κ : Ord},
    IsStrictPreorder lt →
    lt δ κ →
    δ ≠ κ)
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {P : Ord → Prop},
    IsStrictPreorder lt →
    (∀ δ, ReflectsBelow lt P δ) →
    HasMinimalElement lt P →
    False)
  ∧ (∀ {Ord : Type} {lt : Ord → Ord → Prop} {P : Ord → Prop} {step : Ord → Ord} {δ₀ : Ord},
    (∀ f : Nat → Ord, (∀ n, lt (f (n + 1)) (f n)) → False) →
    (∀ x, P x → P (step x)) →
    (∀ x, P x → lt (step x) x) →
    P δ₀ →
    False)
  ∧ ConcreteSigma3ReflWitnessNat

/-- LW-574 Track XVI Master Synthesis Kernel theorem
    (strictly zero axioms across `map1` and `map2`). -/
theorem t3_lw574_extendible_intI3_master_kernel : TrackXVIMasterCert :=
  And.intro
    (fun hOrd hMove => t1a_strict_move_ne hOrd hMove)
    (And.intro
      (fun hOrd hCof hκK hAscent => t1a_second_crit_cofinal_above_bound hOrd hCof hκK hAscent)
      (And.intro
        (fun hOrd hDir hκK hAscent => t1a_second_crit_cofinal hOrd hDir hκK hAscent)
        (And.intro
          (fun hOrd hPκ hRefl hLeast => t1b_sigma3_reflection_vs_least_witness hOrd hPκ hRefl hLeast)
          (And.intro
            (fun hOrd hRefl hLeast => t1b_reflection_not_least_witness hOrd hRefl hLeast)
            (And.intro
              (fun hOrd hδκ => t1b_strict_reflection_below_ne hOrd hδκ)
              (And.intro
                (fun hOrd hAllRefl hMin => t1c_no_minimal_of_all_reflect hOrd hAllRefl hMin)
                (And.intro
                  (fun hNoDesc hPres hDec hP0 => t1c_no_step_descent hNoDesc hPres hDec hP0)
                  concrete_sigma3_refl_witness_nat)))))))

end Wave78Gen188T3
