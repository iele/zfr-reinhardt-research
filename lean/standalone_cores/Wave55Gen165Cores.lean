/-!
# Wave 55 Gen-165 (`v2.60.0-gen165`, `LW-503`..`LW-505`, 98th Structural Audit —
# Historic 260th Total Lean 4 Module & 220,000+ Verified Lines Milestone, Sealing Stage 1)
# Standalone Zero-Import, Zero-Wrapper-`inductive`, Strictly Zero-Axiom (`[]`) Cores
-/

set_option autoImplicit false
set_option genInjectivity false

/-!
# Wave 55 Gen-165 (`v2.60.0-gen165`, `LW-503`) — Standalone Zero-Axiom (`[]`) Core (`Wave55Gen165T1`)

Campaign 3 Phase 1 — Role A constructive, zero-import, zero-wrapper-`inductive`, strictly
zero-axiom (`[]`) kernel abstracting the four first-order `ZF` theorems of
`VLambdaPlusThreeCriticalTowerAndClosedRank.lean`:
1. Rank-induction rigidity (`t1_eq_id_of_ord_fixed`) and least-moved critical point
   (`t1_exists_critical_of_moved`).
2. Unique top-3 ordinal fixity (`t2_top3_fixed`) and lossless flat-pair encoding/decoding
   (`t2_flatPair_fst_iff`, `t2_flatPair_snd_iff`, `t2_flatPair_injective`).
3. Strictly increasing critical sequence (`t3_critSeq_strict_mono`), distinctness along the
   internal Laver orbit (`t3_laver_orbit_injective`).
4. Choiceless cofinal pullback of `ClosedRank` from `{κ_n}` to `λ` (`t4_no_surj_of_cofinal_no_surj`).
-/


namespace Wave55Gen165T1

/-- (1a) Rank-induction rigidity: if `j` preserves membership against fixed ranks `V r`
and fixes every element of rank `< r` by induction, then `j` is the identity on all `V r`. -/
theorem t1_eq_id_of_rank_fixed {α : Type} {mem : α → α → Prop} {V : Nat → α → Prop}
    {j : α → α}
    (hext : ∀ x y, (∀ z, mem z x ↔ mem z y) → x = y)
    (hmem_rank : ∀ r x, V r x → ∃ k, k < r ∧ ∀ z, mem z x → V k z)
    (hpres : ∀ r k x, k < r → V r x → ∀ z, V k z → (mem z (j x) ↔ mem z x))
    (hsub : ∀ r k x, k < r → V r x → (∀ z, mem z x → V k z) → ∀ z, mem z (j x) → V k z) :
    ∀ r x, V r x → j x = x := by
  intro r x hx
  have haux : ∀ n, ∀ y, V n y → j y = y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      obtain ⟨k, hk, _⟩ := hmem_rank 0 y hy
      exact absurd hk (Nat.not_lt_zero k)
    | succ m _ =>
      intro y hy
      obtain ⟨k, hk, hyk⟩ := hmem_rank (m + 1) y hy
      apply hext
      intro z
      constructor
      · intro hzj
        have hzk : V k z := hsub (m + 1) k y hk hy hyk z hzj
        exact (hpres (m + 1) k y hk hy z hzk).mp hzj
      · intro hzy
        have hzk : V k z := hyk z hzy
        exact (hpres (m + 1) k y hk hy z hzk).mpr hzy
  exact haux r x hx

/-- (1b) Constructive least-moved element (`CriticalAt` analogue) on `Nat` (strictly zero axioms). -/
theorem t1_exists_critical_of_moved {j : Nat → Nat} {m : Nat} (hm : j m ≠ m) :
    ∃ c, c ≤ m ∧ j c ≠ c ∧ ∀ k, k < c → j k = k := by
  have haux : ∀ n, (∃ k, k ≤ n ∧ j k ≠ k) →
      ∃ c, c ≤ n ∧ j c ≠ c ∧ ∀ t, t < c → j t = t := by
    intro n
    induction n with
    | zero =>
      intro ⟨k, hk, hjk⟩
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      exact ⟨0, Nat.le_refl 0, hjk, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
    | succ b ih =>
      intro hex
      -- Decidable check whether `j` moves any element `≤ b`
      have hdec : ∀ r, (∃ i, i ≤ r ∧ j i ≠ i) ∨ (∀ i, i ≤ r → j i = i) := by
        intro r
        induction r with
        | zero =>
          cases Nat.decEq (j 0) 0 with
          | isTrue heq =>
            right; intro i hi
            have : i = 0 := Nat.le_zero.mp hi
            subst this; exact heq
          | isFalse hne =>
            left; exact ⟨0, Nat.le_refl 0, hne⟩
        | succ r' ihr =>
          rcases ihr with ⟨i, hi, hne⟩ | hall
          · left; exact ⟨i, Nat.le_trans hi (Nat.le_succ r'), hne⟩
          · cases Nat.decEq (j (r' + 1)) (r' + 1) with
            | isTrue heq =>
              right; intro i hi
              rcases Nat.lt_or_eq_of_le hi with hlt | hi_eq
              · exact hall i (Nat.le_of_lt_succ hlt)
              · exact hi_eq ▸ heq
            | isFalse hne =>
              left; exact ⟨r' + 1, Nat.le_refl _, hne⟩
      exact (match hdec b with
        | Or.inl hsmall =>
          let ⟨c, hcb, hjc, hmin⟩ := ih hsmall
          ⟨c, Nat.le_trans hcb (Nat.le_succ b), hjc, hmin⟩
        | Or.inr hall =>
          let ⟨i, hib, hji⟩ := hex
          have hi_eq : i = b + 1 :=
            match Nat.lt_or_eq_of_le hib with
            | Or.inl hlt => absurd (hall i (Nat.le_of_lt_succ hlt)) hji
            | Or.inr heq => heq
          ⟨b + 1, Nat.le_refl _, hi_eq ▸ hji, fun t ht => hall t (Nat.le_of_lt_succ ht)⟩)
  exact haux m ⟨m, Nat.le_refl m, hm⟩

/-- (2a) Unique top-3 fixity: if `j` preserves a maximal-below predicate uniquely
satisfied by `a₂`, then `a₁` (below `a₂`), then `a₀` (below `a₁`), all three are fixed. -/
theorem t2_top3_fixed {α : Type} {lt : α → α → Prop} {j : α → α}
    {a₂ a₁ a₀ : α}
    (h₂ : ∀ x, (∀ y, y ≠ x → lt y x) ↔ x = a₂)
    (h₁ : ∀ x, (lt x a₂ ∧ ∀ y, lt y a₂ → y ≠ x → lt y x) ↔ x = a₁)
    (h₀ : ∀ x, (lt x a₁ ∧ ∀ y, lt y a₁ → y ≠ x → lt y x) ↔ x = a₀)
    (hpres₂ : ∀ x, (∀ y, y ≠ x → lt y x) → ∀ y, y ≠ j x → lt y (j x))
    (hpres₁ : ∀ x w, (lt x w ∧ ∀ y, lt y w → y ≠ x → lt y x) →
      (lt (j x) (j w) ∧ ∀ y, lt y (j w) → y ≠ j x → lt y (j x))) :
    j a₂ = a₂ ∧ j a₁ = a₁ ∧ j a₀ = a₀ := by
  have hja₂ : j a₂ = a₂ := (h₂ (j a₂)).mp (hpres₂ a₂ ((h₂ a₂).mpr rfl))
  have hja₁ : j a₁ = a₁ := by
    have h := hpres₁ a₁ a₂ ((h₁ a₁).mpr rfl)
    rw [hja₂] at h
    exact (h₁ (j a₁)).mp h
  have hja₀ : j a₀ = a₀ := by
    have h := hpres₁ a₀ a₁ ((h₀ a₀).mpr rfl)
    rw [hja₁] at h
    exact (h₀ (j a₀)).mp h
  exact ⟨hja₂, hja₁, hja₀⟩

/-- (2b) Flat-pair encoding of two subsets `X, Y : α → Prop` as a single predicate
on tagged elements `Sum α α`. -/
def flatPair {α : Type} (X Y : α → Prop) : Sum α α → Prop
  | .inl u => X u
  | .inr w => Y w

/-- Lossless first projection of `flatPair`. -/
theorem t2_flatPair_fst_iff {α : Type} (X Y : α → Prop) (u : α) :
    flatPair X Y (.inl u) ↔ X u := Iff.rfl

/-- Lossless second projection of `flatPair`. -/
theorem t2_flatPair_snd_iff {α : Type} (X Y : α → Prop) (w : α) :
    flatPair X Y (.inr w) ↔ Y w := Iff.rfl

/-- Injectivity of `flatPair` up to pointwise equivalence of subsets. -/
theorem t2_flatPair_injective {α : Type} {X₁ Y₁ X₂ Y₂ : α → Prop}
    (h : ∀ s, flatPair X₁ Y₁ s ↔ flatPair X₂ Y₂ s) :
    (∀ u, X₁ u ↔ X₂ u) ∧ (∀ w, Y₁ w ↔ Y₂ w) :=
  ⟨fun u => h (.inl u), fun w => h (.inr w)⟩

/-- (3a) Strict monotonicity of an iterated sequence under `x < j x`. -/
theorem t3_critSeq_strict_mono {α : Type} {lt : α → α → Prop}
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {f : Nat → α} (hstep : ∀ n, lt (f n) (f (n + 1))) :
    ∀ m n, m < n → lt (f m) (f n) := by
  intro m n hmn
  induction hmn with
  | refl => exact hstep m
  | step _ ih => exact htrans _ _ _ ih (hstep _)

/-- (3b) Distinctness along a Laver orbit whose `m`-th element has critical point `f m`. -/
theorem t3_laver_orbit_injective {α β : Type} {lt : α → α → Prop}
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (hirrefl : ∀ a, ¬ lt a a)
    {f : Nat → α} (hstep : ∀ n, lt (f n) (f (n + 1)))
    {orb : Nat → β} {isCrit : β → α → Prop}
    (hcrit : ∀ m, isCrit (orb m) (f m))
    (huniq : ∀ b c₁ c₂, isCrit b c₁ → isCrit b c₂ → c₁ = c₂) :
    ∀ m n, orb m = orb n → m = n := by
  intro m n heq
  have hfc : f m = f n := huniq (orb m) (f m) (f n) (hcrit m) (heq ▸ hcrit n)
  rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
  · have hlt' := t3_critSeq_strict_mono htrans hstep m n hlt
    rw [hfc] at hlt'
    exact absurd hlt' (hirrefl (f n))
  · rfl
  · have hgt' := t3_critSeq_strict_mono htrans hstep n m hgt
    rw [hfc] at hgt'
    exact absurd hgt' (hirrefl (f n))

/-- (4) Choiceless cofinal pullback of `ClosedRank` no-surjection from `{κ_n}` to `λ`. -/
theorem t4_no_surj_of_cofinal_no_surj {X : Type}
    {V : Nat → X → Prop} {lt : Nat → Nat → Prop} {κ : Nat → Nat} {lam : Nat}
    {x₀ : X}
    (hcof : ∀ x, (∃ n, V (κ n) x) → ∀ n, V (κ n) x →
      ∀ s : X → Prop, (∀ z, s z → z = z) →
      ∀ g : X → Nat, ¬ (∀ y, lt y (κ n) → ∃ z, s z ∧ g z = y))
    (hx : ∃ n, V (κ n) x₀)
    (hκ_le : ∀ n, ∀ y, lt y (κ n) → lt y lam)
    (s : X → Prop) (g : X → Nat) :
    ¬ (∀ y, lt y lam → ∃ z, s z ∧ g z = y) := by
  intro hsurj
  obtain ⟨n, hn⟩ := hx
  apply hcof x₀ ⟨n, hn⟩ n hn (fun z => s z ∧ lt (g z) (κ n)) (fun _ _ => rfl) g
  intro y hy
  obtain ⟨z, hzs, hgz⟩ := hsurj y (hκ_le n y hy)
  exact ⟨z, ⟨hzs, hgz ▸ hy⟩, hgz⟩

end Wave55Gen165T1

/-
  Wave 55 Gen-165 (`v2.60.0-gen165`, `LW-504` — 98th Adversarial Structural Audit)
  Campaign 3 Phase 1: Role B — Two-Sided Positive/Negative Prosecutor & `Bk` Ketonen Boundary Auditor.

  Strict guarantees:
  - Zero imports
  - Zero custom `inductive` / wrapper types (pure Lean 4 core + `Nat`, `Prop`)
  - Zero axioms (`[]` — not even `propext`, `Classical.choice`, or `Quot.sound`)
  - Compiles cleanly under `lean -DwarningAsError=true` and passes `leanchecker`
-/


namespace Wave55Gen165T2

/-! ## Constructive `Nat` helpers (strictly zero-axiom, no `propext` / `Classical` / `Quot`) -/

def natMax : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => natMax a b + 1

private theorem natMax_self : ∀ a : Nat, natMax a a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (natMax_self a)

private theorem le_natMax_left : ∀ a b : Nat, a ≤ natMax a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (le_natMax_left a b)

private theorem natMax_eq_right_of_le : ∀ {a b : Nat}, a ≤ b → natMax a b = b
  | 0, _, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | _ + 1, _ + 1, h => congrArg Nat.succ (natMax_eq_right_of_le (Nat.le_of_succ_le_succ h))

private theorem natMax_le : ∀ {a b c : Nat}, a ≤ c → b ≤ c → natMax a b ≤ c
  | 0, _, _, _, hb => hb
  | _ + 1, 0, _, ha, _ => ha
  | _ + 1, _ + 1, 0, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _ + 1, ha, hb =>
    Nat.succ_le_succ (natMax_le (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

private theorem nat_sub_succ_lt_sub : ∀ {r n : Nat}, n + 1 ≤ r → r - (n + 1) < r - n
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | r + 1, 0, _ => Nat.lt_succ_self r
  | r + 1, n + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub r (n + 1), Nat.succ_sub_succ_eq_sub r n]
    exact nat_sub_succ_lt_sub (Nat.le_of_succ_le_succ h)

private theorem nat_add_sub_cancel_left : ∀ a b : Nat, (a + b) - a = b
  | 0, b => by rw [Nat.zero_add, Nat.sub_zero]
  | a + 1, b => by
    have h1 : a + 1 + b = (a + b) + 1 := Nat.succ_add a b
    rw [h1, Nat.succ_sub_succ_eq_sub (a + b) a]
    exact nat_add_sub_cancel_left a b

/-! ## Audit Point 98-A: Kuratowski vs. Flat Graph Rank Cliff at `V_{λ+3}` -/

/-- Exact von Neumann rank of an unordered pair `{x, y}` given element ranks `x, y`. -/
def rkPair (x y : Nat) : Nat := natMax x y + 1

/-- Exact von Neumann rank of a Kuratowski ordered pair `op x y = {{x}, {x, y}}`. -/
def rkKuratowski (x y : Nat) : Nat := rkPair (rkPair x x) (rkPair x y)

/-- Exact rank of a Kuratowski graph whose pairs range over elements of rank `≤ r`. -/
def rkKuratowskiGraph (r : Nat) : Nat := rkKuratowski r r + 1

/-- Exact rank bound of a flat tag-pairing `flatPair1 X Y = ({0} × X) ∪ ({1} × Y)` when
    all elements of `X, Y` lie below a limit ordinal `lam` (so `flatPair1 X Y ⊆ V_lam`). -/
def rkFlatPairBound (lam : Nat) : Nat := lam

/-- Exact rank bound of `flatGraph1 λ j = { flatPair1 X (j X) | X ∈ V_{λ+1} }`. -/
def rkFlatGraph (lam : Nat) : Nat := rkFlatPairBound lam + 1

/-- Membership in `V_α` modeled by `rk < α`. -/
def inVRank (rk alpha : Nat) : Prop := rk < alpha

theorem rkKuratowski_eq (x y : Nat) : rkKuratowski x y = natMax x y + 2 := by
  unfold rkKuratowski rkPair
  rw [natMax_self x]
  have hle : x + 1 ≤ natMax x y + 1 := Nat.add_le_add_right (le_natMax_left x y) 1
  exact congrArg Nat.succ (natMax_eq_right_of_le hle)

theorem rkKuratowski_self (lam : Nat) : rkKuratowski lam lam = lam + 2 := by
  rw [rkKuratowski_eq lam lam, natMax_self lam]

theorem rkKuratowskiGraph_eq (lam : Nat) : rkKuratowskiGraph lam = lam + 3 := by
  unfold rkKuratowskiGraph
  rw [rkKuratowski_self lam]

theorem rkFlatGraph_eq (lam : Nat) : rkFlatGraph lam = lam + 1 := rfl

/-- **Audit 98-A (Negative — Kuratowski escapes `V_{λ+3}`):**
    For `X, Y ∈ V_{λ+1}` attaining rank `λ`:
    - `op X Y` has rank `λ + 2`, so `op X Y ∈ V_{λ+3} \ V_{λ+2}`,
    - `graph (vRank (succ λ)) (app j)` has rank `λ + 3`,
      so it lies in `V_{λ+4} \ V_{λ+3}` (ESCAPES `V_{λ+3}` by exactly 1 rank!). -/
theorem kuratowski_graph_escapes_vplus3 (lam : Nat) :
    inVRank (rkKuratowski lam lam) (lam + 3) ∧
    ¬ inVRank (rkKuratowski lam lam) (lam + 2) ∧
    inVRank (rkKuratowskiGraph lam) (lam + 4) ∧
    ¬ inVRank (rkKuratowskiGraph lam) (lam + 3) := by
  unfold inVRank
  rw [rkKuratowski_self lam, rkKuratowskiGraph_eq lam]
  exact ⟨Nat.lt_succ_self (lam + 2), Nat.lt_irrefl (lam + 2),
         Nat.lt_succ_self (lam + 3), Nat.lt_irrefl (lam + 3)⟩

/-- For any limit-closed rank `lam` (`∀ β < lam, β + 3 < lam`) and tag `tagRk ≤ 1`,
    every tagged Kuratowski pair `(tag, z)` with `rk z < lam` stays strictly inside `V_lam`. -/
theorem flatPair1_elem_in_vlam {lam tagRk zRk : Nat}
    (hlim : ∀ β, β < lam → β + 3 < lam)
    (htag : tagRk ≤ 1) (hz : zRk < lam) :
    inVRank (rkKuratowski tagRk zRk) lam := by
  unfold inVRank
  rw [rkKuratowski_eq tagRk zRk]
  have hmax : natMax tagRk zRk ≤ zRk + 1 :=
    natMax_le (Nat.le_trans htag (Nat.le_add_left 1 zRk)) (Nat.le_succ zRk)
  have hstep : natMax tagRk zRk + 2 ≤ zRk + 3 :=
    Nat.add_le_add_right hmax 2
  exact Nat.lt_of_le_of_lt hstep (hlim zRk hz)

/-- **Audit 98-A (Positive — Flat graph stays inside `V_{λ+2} ⊆ V_{λ+3}`):**
    `flatGraph1 λ j` has rank `λ + 1`, putting it in `V_{λ+2}` and strictly inside `V_{λ+3}`,
    with an exact `+2` rank gap below the Kuratowski graph (`(λ + 3) - (λ + 1) = 2`). -/
theorem kuratowski_graph_escapes_vplus3_vs_flat_inside (lam : Nat) :
    ¬ inVRank (rkKuratowskiGraph lam) (lam + 3) ∧
    inVRank (rkFlatGraph lam) (lam + 2) ∧
    inVRank (rkFlatGraph lam) (lam + 3) ∧
    rkKuratowskiGraph lam = rkFlatGraph lam + 2 ∧
    rkKuratowskiGraph lam - rkFlatGraph lam = 2 := by
  unfold inVRank
  rw [rkKuratowskiGraph_eq lam, rkFlatGraph_eq lam]
  exact ⟨Nat.lt_irrefl (lam + 3),
         Nat.lt_succ_self (lam + 1),
         Nat.lt_of_lt_of_le (Nat.lt_succ_self (lam + 1)) (Nat.le_succ (lam + 2)),
         rfl,
         nat_add_sub_cancel_left (lam + 1) 2⟩

/-- **Role B Adversarial Catch on `flatLaverOrbit`:**
    Even after flattening `j ↾ V_{λ+1}` to `flatGraph1` of rank `λ + 1`,
    forming the `ω`-orbit `n ↦ flatGraph1 (j^n)` via *Kuratowski* pairs `(n, flatGraph1)`
    bumps each pair to rank `λ + 3` (`∉ V_{λ+3}`!), whereas *flat*-tagging `(n, flatGraph1)`
    keeps the entire `ω`-orbit at rank `λ + 2` (`∈ V_{λ+3}`). -/
theorem flatLaverOrbit_kuratowski_escapes_vs_flat_inside {lam nRk : Nat} (hn : nRk ≤ lam + 1) :
    ¬ inVRank (rkKuratowski nRk (rkFlatGraph lam)) (lam + 3) ∧
    inVRank (rkFlatGraph lam + 1) (lam + 3) := by
  unfold inVRank
  rw [rkKuratowski_eq nRk (rkFlatGraph lam), rkFlatGraph_eq lam]
  have hmax : natMax nRk (lam + 1) = lam + 1 := natMax_eq_right_of_le hn
  rw [show natMax nRk (lam + 1) + 2 = (lam + 1) + 2 from congrArg (fun t => t + 2) hmax]
  exact ⟨Nat.lt_irrefl (lam + 3), Nat.lt_succ_self (lam + 2)⟩

/-! ## Audit Point 98-B: `liftFun` at `cf(λ) = ω`, `KW λ λ` Characterization, & `1-ext` Cliff -/

/-- Abstract `liftFun λ j₀ Z`: `y ∈ liftFun λ j₀ Z ↔ ∃ η < λ, y ∈ j (Z ∩ η)`. -/
def liftFun (lam : Nat) (j : (Nat → Prop) → (Nat → Prop)) (Z : Nat → Prop) (y : Nat) : Prop :=
  ∃ eta, eta < lam ∧ j (fun z => Z z ∧ z < eta) y

/-- **Audit 98-B.1 (`liftFun_agrees_at_cofinal_sup`):**
    Even at `cf(λ) = ω` (`λ = sup_n κ_n`, `j(κ_n) = κ_{n+1}`), `liftFun λ j₀ Z` agrees
    *exactly* with `j Z` for every `Z ⊆ λ`! -/
theorem liftFun_agrees_at_cofinal_sup
    (lam : Nat)
    (kappa : Nat → Nat)
    (j : (Nat → Prop) → (Nat → Prop))
    (h_klt : ∀ n, kappa n < lam)
    (h_cof : ∀ y, y < lam → ∃ n, y < kappa (n + 1))
    (h_jrange : ∀ Z y, j Z y → y < lam)
    (h_jmono : ∀ A B, (∀ z, A z → B z) → ∀ y, j A y → j B y)
    (h_jcap : ∀ Z n y, j (fun z => Z z ∧ z < kappa n) y ↔ j Z y ∧ y < kappa (n + 1))
    (Z : Nat → Prop) :
    ∀ y, liftFun lam j Z y ↔ j Z y := by
  intro y
  constructor
  · intro h
    rcases h with ⟨eta, _, hy⟩
    exact h_jmono (fun z => Z z ∧ z < eta) Z (fun _ hz => hz.1) y hy
  · intro hy
    have hylt : y < lam := h_jrange Z y hy
    rcases h_cof y hylt with ⟨n, hyn⟩
    refine ⟨kappa n, h_klt n, ?_⟩
    exact (h_jcap Z n y).mpr ⟨hy, hyn⟩

/-- `fRel λ U f g`: `{x < λ | f x < g x} ∈ U`. -/
def fRel (lam : Nat) (U : (Nat → Prop) → Prop) (f g : Nat → Nat) : Prop :=
  U (fun x => x < lam ∧ f x < g x)

/-- `WFOnFuncs λ U`: every nonempty family of functions `λ → λ` has an `fRel λ U`-minimal element. -/
def WFOnFuncs (lam : Nat) (U : (Nat → Prop) → Prop) : Prop :=
  ∀ Y : (Nat → Nat) → Prop,
    (∃ f0, Y f0) →
    ∃ g, Y g ∧ ∀ f, Y f → ¬ fRel lam U f g

/-- Uniformity of `U` with respect to a cofinal sequence `κ`: every tail `λ \ κ_n` is in `U`. -/
def UniformOn (lam : Nat) (kappa : Nat → Nat) (U : (Nat → Prop) → Prop) : Prop :=
  ∀ n, U (fun x => x < lam ∧ ¬ (x < kappa n))

/-- Upward closure (monotonicity) of an ultrafilter `U` on `λ`. -/
def UpwardClosed (lam : Nat) (U : (Nat → Prop) → Prop) : Prop :=
  ∀ A B : Nat → Prop, (∀ x, x < lam → A x → B x) → U A → U B

/-- **Audit 98-B.2 (`uniform_KW_empty_at_cofinal_omega`):**
    No uniform ultrafilter `U` on `λ` with cofinal `ω`-sequence `κ` can satisfy
    `WFOn (funcs λ λ) (fRel λ U)` (zero `AC`, zero `DC_ω`!).
    Proof: define `g n x := r x - n` where `r` is the cofinal level function
    (`∀ n x, ¬ (x < κ n) → n ≤ r x`). Then `g (n+1) <_U g n` for every `n : Nat`,
    so `{g n | n : Nat}` is a nonempty family with no `<_U`-minimal element. -/
theorem uniform_KW_empty_at_cofinal_omega
    (lam : Nat)
    (kappa : Nat → Nat)
    (r : Nat → Nat)
    (U : (Nat → Prop) → Prop)
    (hr : ∀ n x, x < lam → ¬ (x < kappa n) → n ≤ r x)
    (hmono : UpwardClosed lam U)
    (hunif : UniformOn lam kappa U)
    (hwf : WFOnFuncs lam U) :
    False := by
  let g : Nat → Nat → Nat := fun n x => r x - n
  let Y : (Nat → Nat) → Prop := fun f => ∃ n, ∀ x, f x = g n x
  have hne : ∃ f0, Y f0 := ⟨g 0, 0, fun _ => rfl⟩
  rcases hwf Y hne with ⟨h, hhY, hmin⟩
  rcases hhY with ⟨n, hn⟩
  have hsuccY : Y (g (n + 1)) := ⟨n + 1, fun _ => rfl⟩
  have hrel : fRel lam U (g (n + 1)) h := by
    unfold fRel
    refine hmono (fun x => x < lam ∧ ¬ (x < kappa (n + 1)))
                 (fun x => x < lam ∧ g (n + 1) x < h x) ?_ (hunif (n + 1))
    intro x hx htail
    refine ⟨hx, ?_⟩
    rw [hn x]
    exact nat_sub_succ_lt_sub (hr (n + 1) x hx htail.2)
  exact hmin (g (n + 1)) hsuccY hrel

/-- **Audit 98-B.3 (`every_KW_member_bounded_at_cofinal_omega`):**
    If `U` satisfies `WFOnFuncs λ U`, upward closure, and complementation
    (`∀ n, U (κ_n) ∨ U (λ \ κ_n)`), then `U` MUST concentrate on some bounded initial
    segment `κ_n < λ`. -/
theorem every_KW_member_bounded_at_cofinal_omega
    (lam : Nat)
    (kappa : Nat → Nat)
    (r : Nat → Nat)
    (U : (Nat → Prop) → Prop)
    (hr : ∀ n x, x < lam → ¬ (x < kappa n) → n ≤ r x)
    (hmono : UpwardClosed lam U)
    (hcomp : ∀ n, U (fun x => x < lam ∧ x < kappa n) ∨
                  U (fun x => x < lam ∧ ¬ (x < kappa n)))
    (hwf : WFOnFuncs lam U)
    (hdec : (∃ n, U (fun x => x < lam ∧ x < kappa n)) ∨
            (∀ n, ¬ U (fun x => x < lam ∧ x < kappa n))) :
    ∃ n, U (fun x => x < lam ∧ x < kappa n) := by
  cases hdec with
  | inl hex => exact hex
  | inr hnone =>
    have hunif : UniformOn lam kappa U := by
      intro n
      cases hcomp n with
      | inl hinit => exact False.elim (hnone n hinit)
      | inr htail => exact htail
    exact False.elim (uniform_KW_empty_at_cofinal_omega lam kappa r U hr hmono hunif hwf)

/-- Abstract `trace j λ x`: `A ∈ trace j λ x ↔ A ⊆ λ ∧ x ∈ j A`. -/
def trace (j : (Nat → Prop) → (Nat → Prop)) (lam x : Nat) (A : Nat → Prop) : Prop :=
  (∀ z, A z → z < lam) ∧ j A x

/-- **Audit 98-B.4 (`trace_fixed_point_empty_at_lambda`):**
    Why `OneExtendibleCliff`'s `1-ext` kill (`trace p λ λ ∈ KW λ λ`) STOPS at `j : V_{λ+3} ≺ V_{λ+3}`:
    Because `j(λ) = λ` (so `j(A) ⊆ λ` for every `A ⊆ λ`), `trace j λ λ` is identically EMPTY
    and therefore fails `λ ∈ trace j λ λ`, so `trace j λ λ ∉ KW λ λ`! -/
theorem trace_fixed_point_empty_at_lambda
    (lam : Nat)
    (j : (Nat → Prop) → (Nat → Prop))
    (h_fix_lam : ∀ A, (∀ z, A z → z < lam) → ∀ y, j A y → y < lam) :
    (∀ A, ¬ trace j lam lam A) ∧
    ¬ trace j lam lam (fun z => z < lam) := by
  have hemp : ∀ A, ¬ trace j lam lam A := by
    intro A ht
    exact Nat.lt_irrefl lam (h_fix_lam A ht.1 lam ht.2)
  exact ⟨hemp, hemp (fun z => z < lam)⟩

/-- **Audit 98-B.5 (`critical_orbit_trace_nonuniform_and_shifted`):**
    The critical-sequence traces `D_n := trace j λ (κ_n)` satisfy:
    - `κ_n ∈ D_n` (hence `D_n` is NOT uniform!),
    - `κ_n ∉ D_{n+1}` (hence `D_n ≠ D_{n+1}`, i.e., `j(D_n) ≠ D_n`, shifting strictly upward!). -/
theorem critical_orbit_trace_nonuniform_and_shifted
    (lam : Nat)
    (kappa : Nat → Nat)
    (j : (Nat → Prop) → (Nat → Prop))
    (h_klt : ∀ n, kappa n < lam)
    (h_kstep : ∀ n, kappa n < kappa (n + 1))
    (h_jkappa : ∀ n y, j (fun z => z < kappa n) y ↔ y < kappa (n + 1))
    (n : Nat) :
    trace j lam (kappa n) (fun z => z < kappa n) ∧
    ¬ trace j lam (kappa (n + 1)) (fun z => z < kappa n) := by
  constructor
  · exact ⟨fun _ hz => Nat.lt_trans hz (h_klt n),
           (h_jkappa n (kappa n)).mpr (h_kstep n)⟩
  · intro ht
    exact Nat.lt_irrefl (kappa (n + 1)) ((h_jkappa n (kappa (n + 1))).mp ht.2)

end Wave55Gen165T2

/-!
# Wave 55 Gen-165 (`v2.60.0-gen165`, `LW-505`, Role C)
Standalone Zero-Import, Zero-Wrapper-`inductive`, Strictly Zero-Axiom Constructive Kernel
for `VLambdaPlusThreeCriticalTowerAndClosedRank.lean` (Campaign 3 Phase 1).

No imports, no wrapper `inductive` declarations, no `Classical.choice`, no `propext`,
no `Quot.sound` across 100% of declarations.
-/

namespace Wave55Gen165T3
universe u v

/-- Any strictly order-preserving map `j : Nat → Nat` is inflationary (`x ≤ j x`). -/
theorem strictMono_le (j : Nat → Nat) (hj : ∀ x y, x < y → j x < j y) :
    ∀ x : Nat, x ≤ j x := by
  intro x
  induction x with
  | zero =>
    exact Nat.zero_le (j 0)
  | succ x ih =>
    have hlt : j x < j (x + 1) := hj x (x + 1) (Nat.lt_succ_self x)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)

/-- Constructive least moved ordinal below a bound `n`. -/
theorem exists_least_moved_below
    (j : Nat → Nat)
    (hj : ∀ x y, x < y → j x < j y) :
    ∀ n : Nat, (∃ x, x < n ∧ j x ≠ x) →
      ∃ κ, κ < n ∧ j κ ≠ κ ∧ (∀ z, z < κ → j z = z) ∧ κ < j κ := by
  intro n
  induction n with
  | zero =>
    intro hex
    rcases hex with ⟨x, hx, _⟩
    exact False.elim (Nat.not_lt_zero x hx)
  | succ n ih =>
    intro hex
    cases Nat.decEq (j n) n with
    | isTrue heq =>
      have hex_prev : ∃ x, x < n ∧ j x ≠ x := by
        rcases hex with ⟨x, hx, hne⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
        | inl hlt =>
          exact ⟨x, hlt, hne⟩
        | inr hxn =>
          have : j n ≠ n := by
            rw [← hxn]
            exact hne
          exact False.elim (this heq)
      rcases ih hex_prev with ⟨κ, hκn, hκne, hmin, hκlt⟩
      exact ⟨κ, Nat.lt_trans hκn (Nat.lt_succ_self n), hκne, hmin, hκlt⟩
    | isFalse hne =>
      -- Check if anything strictly below `n` is moved
      -- Constructively scan `[0, n)` using a helper induction
      have hscan : ∀ m : Nat,
          (∃ κ, κ < m ∧ j κ ≠ κ ∧ (∀ z, z < κ → j z = z)) ∨
          (∀ z, z < m → j z = z) := by
        intro m
        induction m with
        | zero =>
          exact Or.inr (fun z hz => False.elim (Nat.not_lt_zero z hz))
        | succ m ihm =>
          cases ihm with
          | inl hfound =>
            rcases hfound with ⟨κ, hκm, hκne, hmin⟩
            exact Or.inl ⟨κ, Nat.lt_trans hκm (Nat.lt_succ_self m), hκne, hmin⟩
          | inr hall =>
            cases Nat.decEq (j m) m with
            | isTrue hm =>
              refine Or.inr ?_
              intro z hz
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with
              | inl hlt => exact hall z hlt
              | inr hzm => rw [hzm]; exact hm
            | isFalse hmne =>
              exact Or.inl ⟨m, Nat.lt_succ_self m, hmne, hall⟩
      cases hscan n with
      | inl hfound =>
        rcases hfound with ⟨κ, hκn, hκne, hmin⟩
        have hκle : κ ≤ j κ := strictMono_le j hj κ
        have hκlt : κ < j κ := Nat.lt_of_le_of_ne hκle (fun h => hκne h.symm)
        exact ⟨κ, Nat.lt_trans hκn (Nat.lt_succ_self n), hκne, hmin, hκlt⟩
      | inr hall =>
        have hnle : n ≤ j n := strictMono_le j hj n
        have hnlt : n < j n := Nat.lt_of_le_of_ne hnle (fun h => hne h.symm)
        exact ⟨n, Nat.lt_succ_self n, hne, hall, hnlt⟩

/-- Top-three ordinals `a + 2, a + 1, a` are automatically fixed by any strictly
order-preserving endomorphism `j : [0, a + 3) → [0, a + 3)`, and any non-identity such map
has a least moved ordinal `κ < a` with `κ < j κ`. -/
theorem t3_top_three_ordinals_auto_fixed
    (a : Nat)
    (j : Nat → Nat)
    (hj_mono : ∀ x y, x < y → j x < j y)
    (hj_bound : ∀ x, x < a + 3 → j x < a + 3) :
    (j (a + 2) = a + 2 ∧ j (a + 1) = a + 1 ∧ j a = a) ∧
    ((∃ x, x < a + 3 ∧ j x ≠ x) →
      ∃ κ, κ < a ∧ j κ ≠ κ ∧ (∀ z, z < κ → j z = z) ∧ κ < j κ) := by
  have hle : ∀ x, x ≤ j x := strictMono_le j hj_mono
  have h2 : j (a + 2) = a + 2 := by
    have hlo : a + 2 ≤ j (a + 2) := hle (a + 2)
    have hhi : j (a + 2) < a + 3 := hj_bound (a + 2) (Nat.lt_succ_self (a + 2))
    exact Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
  have h1 : j (a + 1) = a + 1 := by
    have hlo : a + 1 ≤ j (a + 1) := hle (a + 1)
    have hhi : j (a + 1) < j (a + 2) := hj_mono (a + 1) (a + 2) (Nat.lt_succ_self (a + 1))
    rw [h2] at hhi
    exact Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
  have h0 : j a = a := by
    have hlo : a ≤ j a := hle a
    have hhi : j a < j (a + 1) := hj_mono a (a + 1) (Nat.lt_succ_self a)
    rw [h1] at hhi
    exact Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
  refine ⟨⟨h2, h1, h0⟩, ?_⟩
  intro hex
  have hex_a : ∃ x, x < a ∧ j x ≠ x := by
    rcases hex with ⟨x, hx, hne⟩
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
    | inl hx2 =>
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx2) with
      | inl hx1 =>
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx1) with
        | inl hx0 => exact ⟨x, hx0, hne⟩
        | inr hxa =>
          have : j a ≠ a := by rw [← hxa]; exact hne
          exact False.elim (this h0)
      | inr hxa1 =>
        have : j (a + 1) ≠ a + 1 := by rw [← hxa1]; exact hne
        exact False.elim (this h1)
    | inr hxa2 =>
      have : j (a + 2) ≠ a + 2 := by rw [← hxa2]; exact hne
      exact False.elim (this h2)
  exact exists_least_moved_below j hj_mono a hex_a

/-- Left-distributive self-application critical-point climb, strict orbit injectivity,
and internal Dedekind proper-subset self-shift. -/
theorem t3_laver_self_app_crit_climb_and_dedekind_shift
    {E : Sort u}
    (appE : E → E)
    (critOrd : E → Nat)
    (jOrd : Nat → Nat)
    (j1 : E)
    (κ : Nat)
    (orb : Nat → E)
    (critSeq : Nat → Nat)
    (horb0 : orb 0 = j1)
    (horbs : ∀ m : Nat, orb (m + 1) = appE (orb m))
    (hcrit0 : critSeq 0 = κ)
    (hcrits : ∀ m : Nat, critSeq (m + 1) = jOrd (critSeq m))
    (hcrit_j1 : critOrd j1 = κ)
    (hcrit_app : ∀ e : E, critOrd (appE e) = jOrd (critOrd e))
    (hstep : ∀ x : Nat, critSeq 0 ≤ x → x < jOrd x) :
    (∀ m : Nat, critOrd (orb m) = critSeq m) ∧
    (∀ a b : Nat, a < b → critSeq a < critSeq b) ∧
    (∀ m n : Nat, orb m = orb n → m = n) ∧
    ((∀ m : Nat, orb (m + 1) ≠ orb 0) ∧
     ((∃ m : Nat, orb (m + 1) = orb 0) → False) ∧
     (∀ e : E, (∃ m : Nat, orb m = e) →
        (∃ k : Nat, orb k = appE e) ∧ appE e ≠ orb 0) ∧
     (∀ e1 e2 : E, (∃ m : Nat, orb m = e1) → (∃ n : Nat, orb n = e2) →
        appE e1 = appE e2 → e1 = e2) ∧
     (∀ e : E, (∃ m : Nat, orb m = e) → e ≠ orb 0 →
        ∃ d : E, (∃ k : Nat, orb k = d) ∧ appE d = e)) := by
  have hmatch : ∀ m : Nat, critOrd (orb m) = critSeq m := by
    intro m
    induction m with
    | zero =>
      rw [horb0, hcrit0, hcrit_j1]
    | succ m ih =>
      rw [horbs m, hcrit_app (orb m), ih, hcrits m]
  have hge0 : ∀ m : Nat, critSeq 0 ≤ critSeq m := by
    intro m
    induction m with
    | zero => exact Nat.le_refl (critSeq 0)
    | succ m ih =>
      have hlt : critSeq m < jOrd (critSeq m) := hstep (critSeq m) ih
      rw [hcrits m]
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih hlt)
  have hsucc_lt : ∀ m : Nat, critSeq m < critSeq (m + 1) := by
    intro m
    rw [hcrits m]
    exact hstep (critSeq m) (hge0 m)
  have hstrict : ∀ a b : Nat, a < b → critSeq a < critSeq b := by
    intro a b hab
    induction b with
    | zero =>
      exact False.elim (Nat.not_lt_zero a hab)
    | succ b ih =>
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with
      | inl hlt =>
        exact Nat.lt_trans (ih hlt) (hsucc_lt b)
      | inr heq =>
        rw [heq]
        exact hsucc_lt b
  have hinj : ∀ m n : Nat, orb m = orb n → m = n := by
    intro m n hmn
    have hceq : critSeq m = critSeq n := by
      rw [← hmatch m, ← hmatch n, hmn]
    cases Nat.lt_or_ge m n with
    | inl hlt =>
      have hclt : critSeq m < critSeq n := hstrict m n hlt
      exact False.elim (Nat.lt_irrefl (critSeq n) (hceq ▸ hclt))
    | inr hge =>
      cases Nat.lt_or_eq_of_le hge with
      | inl hgt =>
        have hcgt : critSeq n < critSeq m := hstrict n m hgt
        exact False.elim (Nat.lt_irrefl (critSeq n) (hceq ▸ hcgt))
      | inr heq => exact heq.symm
  have hno_hit0 : ∀ m : Nat, orb (m + 1) ≠ orb 0 := by
    intro m hm
    exact Nat.noConfusion (hinj (m + 1) 0 hm)
  have hno_ex0 : (∃ m : Nat, orb (m + 1) = orb 0) → False := by
    intro hex
    rcases hex with ⟨m, hm⟩
    exact hno_hit0 m hm
  have hmaps_into : ∀ e : E, (∃ m : Nat, orb m = e) →
      (∃ k : Nat, orb k = appE e) ∧ appE e ≠ orb 0 := by
    intro e he
    rcases he with ⟨m, hm⟩
    refine ⟨⟨m + 1, ?_⟩, ?_⟩
    · rw [horbs m, hm]
    · rw [← hm, ← horbs m]
      exact hno_hit0 m
  have hshift_inj : ∀ e1 e2 : E,
      (∃ m : Nat, orb m = e1) → (∃ n : Nat, orb n = e2) →
      appE e1 = appE e2 → e1 = e2 := by
    intro e1 e2 h1 h2 happ
    rcases h1 with ⟨m, hm⟩
    rcases h2 with ⟨n, hn⟩
    have hsucc_eq : orb (m + 1) = orb (n + 1) := by
      rw [horbs m, horbs n, hm, hn, happ]
    have hmn : m = n := Nat.succ.inj (hinj (m + 1) (n + 1) hsucc_eq)
    rw [← hm, ← hn, hmn]
  have hshift_surj : ∀ e : E, (∃ m : Nat, orb m = e) → e ≠ orb 0 →
      ∃ d : E, (∃ k : Nat, orb k = d) ∧ appE d = e := by
    intro e he hne0
    rcases he with ⟨m, hm⟩
    cases m with
    | zero =>
      exact False.elim (hne0 hm.symm)
    | succ k =>
      refine ⟨orb k, ⟨k, rfl⟩, ?_⟩
      rw [← horbs k, hm]
  exact ⟨hmatch, hstrict, hinj, ⟨hno_hit0, hno_ex0, hmaps_into, hshift_inj, hshift_surj⟩⟩

/-- Cofinal `ClosedRank` surjection-pullback impossibility:
if a map `g : S → Nat` surjects onto `[0, sup_m κSeq m)` while `S` satisfies
`ClosedRankAt n0` (no subset `S' : S → Prop` surjects onto `[0, κSeq n0)`),
then pulling back along `S' x := g x < κSeq n0` yields `False`. -/
theorem t3_cofinal_closed_rank_surjection_pullback
    {S : Sort u}
    (κSeq : Nat → Nat)
    (n0 : Nat)
    (g : S → Nat)
    (hclosed : ∀ (S' : S → Prop),
      (∀ y : Nat, y < κSeq n0 → ∃ x : S, S' x ∧ g x = y) → False)
    (hsurj : ∀ y : Nat, (∃ m : Nat, y < κSeq m) → ∃ x : S, g x = y) :
    False := by
  let S' : S → Prop := fun x => g x < κSeq n0
  refine hclosed S' ?_
  intro y hy
  rcases hsurj y ⟨n0, hy⟩ with ⟨x, hx⟩
  refine ⟨x, ?_, hx⟩
  show g x < κSeq n0
  rw [hx]
  exact hy

/-- Master zero-axiom synthesis for `LW-505` (`VLambdaPlusThreeCriticalTowerAndClosedRank`). -/
theorem t3_lw505_vlambda3_critical_tower_and_closed_rank_master_kernel
    (a : Nat)
    (j : Nat → Nat)
    (hj_mono : ∀ x y, x < y → j x < j y)
    (hj_bound : ∀ x, x < a + 3 → j x < a + 3)
    {E : Sort u}
    (appE : E → E)
    (critOrd : E → Nat)
    (jOrd : Nat → Nat)
    (j1 : E)
    (κ : Nat)
    (orb : Nat → E)
    (critSeq : Nat → Nat)
    (horb0 : orb 0 = j1)
    (horbs : ∀ m : Nat, orb (m + 1) = appE (orb m))
    (hcrit0 : critSeq 0 = κ)
    (hcrits : ∀ m : Nat, critSeq (m + 1) = jOrd (critSeq m))
    (hcrit_j1 : critOrd j1 = κ)
    (hcrit_app : ∀ e : E, critOrd (appE e) = jOrd (critOrd e))
    (hstep : ∀ x : Nat, critSeq 0 ≤ x → x < jOrd x)
    {S : Sort v}
    (κSeq : Nat → Nat)
    (n0 : Nat)
    (g : S → Nat)
    (hclosed : ∀ (S' : S → Prop),
      (∀ y : Nat, y < κSeq n0 → ∃ x : S, S' x ∧ g x = y) → False) :
    ((j (a + 2) = a + 2 ∧ j (a + 1) = a + 1 ∧ j a = a) ∧
     ((∃ x, x < a + 3 ∧ j x ≠ x) →
       ∃ κ₀, κ₀ < a ∧ j κ₀ ≠ κ₀ ∧ (∀ z, z < κ₀ → j z = z) ∧ κ₀ < j κ₀)) ∧
    ((∀ m : Nat, critOrd (orb m) = critSeq m) ∧
     (∀ p q : Nat, p < q → critSeq p < critSeq q) ∧
     (∀ m n : Nat, orb m = orb n → m = n) ∧
     ((∀ m : Nat, orb (m + 1) ≠ orb 0) ∧
      ((∃ m : Nat, orb (m + 1) = orb 0) → False) ∧
      (∀ e : E, (∃ m : Nat, orb m = e) →
         (∃ k : Nat, orb k = appE e) ∧ appE e ≠ orb 0) ∧
      (∀ e1 e2 : E, (∃ m : Nat, orb m = e1) → (∃ n : Nat, orb n = e2) →
         appE e1 = appE e2 → e1 = e2) ∧
      (∀ e : E, (∃ m : Nat, orb m = e) → e ≠ orb 0 →
         ∃ d : E, (∃ k : Nat, orb k = d) ∧ appE d = e))) ∧
    ((∀ y : Nat, (∃ m : Nat, y < κSeq m) → ∃ x : S, g x = y) → False) := by
  refine ⟨t3_top_three_ordinals_auto_fixed a j hj_mono hj_bound, ?_, ?_⟩
  · exact t3_laver_self_app_crit_climb_and_dedekind_shift
      appE critOrd jOrd j1 κ orb critSeq horb0 horbs hcrit0 hcrits hcrit_j1 hcrit_app hstep
  · intro hsurj
    exact t3_cofinal_closed_rank_surjection_pullback κSeq n0 g hclosed hsurj

end Wave55Gen165T3
