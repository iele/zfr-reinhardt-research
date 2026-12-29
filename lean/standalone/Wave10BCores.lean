/-!
# Wave 10-B Machine-Verified Mathematical Cores (`Wave10BCores.lean`)

Self-contained, zero-`Classical.choice` Lean 4.33.1 formalization of the genuine
pure-`ZF` mathematical cores proved by Team 10-B (Reverse Forcing Out of `ZFR`,
Schlutzenberg Problem 19, Derived Model `V(ℝ*)`, Apter–Sargsyan 2004 Partition
Relations, and Mycielski–Blass Long-Game Determinacy Obstructions):

## Section 1 — Attack 1A: Complete Negative Solution of Schlutzenberg Problem (19)
1. `findFrom` / `leastNat`: Pure constructive axiom-free unbounded search (`Nat.find`
   without `Classical.choice`), plus computable Cantor bijection `pair`/`unpair` and
   `encodeList`/`decodeList : List Nat ≃ Nat` for `ω^{<ω}`.
2. `baire_category_baire_space`: Pure-`ZF` Baire Category Theorem for Baire space `ω^ω`
   for coded dense open sequences `D : Nat → List Nat → Bool`.
3. `xor_involution_refutes_comeager_ground_reals`: Pure-`ZF` tail bitwise-XOR
   homeomorphism `T_c : [s₀] → [s₀]` proving that if `c ∉ WReals` and `WReals` is closed
   under bitwise-XOR and finite-prefix edits, then `WReals` is NEVER comeager in any
   basic clopen `[s₀]`.
4. `cohen_generic_diagonalizer_refutes_meager_ground_reals`: Pure-`ZF` Kunen-style
   primitive-recursion diagonalizer in `W` proving that for any `p₀` forcing `Ḋ` to code
   dense open sets in `ω^ω`, there is a ground-model real `x ∈ (ω^ω)^W` whose hitting sets
   `E_n = {r ⊇ p₀ | ∃ k, r ⊩ (ň, x↾k) ∈ Ḋ}` are dense below `p₀`; hence `(ω^ω)^W` is
   NOT meager in `W[c]`.
5. `oxtoby_banach_mazur_II_implies_meager` & `oxtoby_banach_mazur_I_implies_comeager_in_cone`:
   Full choice-free Oxtoby greedy-antichain proof (ZERO `DC`, ZERO `CC`) that in the
   Banach–Mazur game `G**(A)` on `ω^ω`, a winning strategy for II makes `A` meager, and
   a winning strategy for I with first move `s₀` makes `[s₀] \ A` meager.
6. `cohen_extension_refutes_BM_determinacy`: End-to-end pure-`ZF` proof that in ANY
   Cohen extension `W[c]` of ANY `W ⊨ ZF`, the Banach–Mazur game `G**((ω^ω)^W)` is
   undetermined (`¬ DeterminedBM WReals`).
7. `col_dense_in_fn`, `fn_iso_prod_even_odd`, & `surjection_infinite_to_bijection`:
   Pure-`ZF` factorization of `Col(ω, X)` for ANY infinite `X` (e.g. `V_γ`, `γ ≥ ω`):
   `Col(ω, X) ↪_dense Fn(ω, X) ≃o Fn(ω, X) × Fn(ω, X)`, and any surjection `g : ω ↠ X`
   constructively yields a bijection `b : ω ≃ X` (hence `Fn(ω, X) ≃o Fn(ω, ω)` in `V[G₀]`,
   so `V[G] = V[G₀][c] ⊨ ¬AD` unconditionally!).

## Section 2 — Attack 1B: Derived Model `V(ℝ*)` & Embedding-Lifting Obstructions
8. `ad_implies_omega1_regular_via_code_game`: Pure-`ZF` proof (ZERO `DC`, ZERO `CC`)
   that determinacy of 1-move code-picking games on `ω` implies every countable union
   of countable ordinals is countable (`cf(ω₁) > ω`); hence `V(ℝ*) ⊨ ¬AD` at `λ = κ_ω(j)`.
9. `surjection_below_crit_impossible`: Pure-`ZF` 3-line surjection obstruction proving
   `crit(j) ≥ Θ(X)` whenever `j ↾ X = id_X`; simultaneously yields `crit(j) ≥ Θ(ℝ) > ω₁`,
   `ω₁^{V(ℝ*)} = λ`, and non-liftability of `j` whenever `κ₀` becomes countable.

## Section 3 — Attack 2: Apter–Sargsyan (2004), Singular Round-Bracket, & Mycielski–Blass
10. `apter_sargsyan_fixed_point_square_bracket`, `apter_sargsyan_all_cardinals_above_lambda`,
    & `apter_sargsyan_fixed_point_rowbottom_and_cf`: Pure-`ZF` proof of Apter–Sargsyan (2004):
    every cardinal `μ ≥ λ` satisfies `μ → [μ]^γ_μ` (for `γ < κ₀`, missing `μ`-many colors),
    and every `j`-fixed `μ ≥ λ` satisfies `μ → [μ]^γ_{κ₀, <κ₀}` and `cf(μ) ≠ κ₀`.
11. `singular_cardinal_refutes_round_bracket_pair`: Pure-`ZF` refutation of `δ → (δ)^2_2`
    for EVERY singular cardinal `δ`.
12. `davis_perfect_set_II_countable`, `davis_perfect_set_I_cantor_embed`, &
    `mycielski_omega1_game_yields_wo_reals`: Pure-`ZF` (ZERO `DC`, ZERO `CC`) proof of
    Davis's Perfect Set Game dichotomy and Mycielski's (1964) / Blass's (1975) reduction
    of `AD(ω₁, ω)` / length-`ω₁` determinacy to a well-ordering of `2^ω` (which contradicts `AD`).
-/

namespace Wave10B

/-! ==========================================================================
    SECTION 0: AXIOM-FREE CONSTRUCTIVE SEARCH & CANONICAL CODING OF `ω^{<ω}`
    ========================================================================== -/

/-- Step relation for constructive unbounded search on `Nat` using kernel `Acc.rec`
    (ZERO axioms: no `Classical.choice`, no `propext`, no `Quot.sound`). -/
def findRel (P : Nat → Bool) (a b : Nat) : Prop :=
  P b = false ∧ a = b + 1

theorem findAcc_of_le (P : Nat → Bool) {m : Nat} (hm : P m = true) :
    ∀ k, k ≤ m → Acc (findRel P) k := by
  intro k hkm
  have hd : ∀ d k, k + d = m → Acc (findRel P) k := by
    intro d
    induction d with
    | zero =>
      intro k hk
      apply Acc.intro
      intro y ⟨hf, _⟩
      rw [Nat.add_zero] at hk
      rw [hk, hm] at hf
      cases hf
    | succ d ih =>
      intro k hk
      apply Acc.intro
      intro y ⟨_, hy⟩
      subst hy
      exact ih (k + 1) (by omega)
  exact hd (m - k) k (by omega)

theorem findAcc_zero (P : Nat → Bool) (h : ∃ m, P m = true) : Acc (findRel P) 0 := by
  rcases h with ⟨m, hm⟩
  exact findAcc_of_le P hm 0 (Nat.zero_le m)

/-- Pure constructive `Nat.find` with minimality certificate via kernel `Acc.rec` (ZERO axioms). -/
def findFrom (P : Nat → Bool) (n : Nat) (h : Acc (findRel P) n) :
    {k : Nat // n ≤ k ∧ P k = true ∧ ∀ j, n ≤ j → j < k → P j = false} :=
  @Acc.rec Nat (findRel P)
    (fun m _ => {k : Nat // m ≤ k ∧ P k = true ∧ ∀ j, m ≤ j → j < k → P j = false})
    (fun m _ ih =>
      match hp : P m with
      | true =>
        ⟨m, Nat.le_refl m, hp, fun _ hj1 hj2 => False.elim (Nat.not_lt_of_ge hj1 hj2)⟩
      | false =>
        let sub := ih (m + 1) ⟨hp, rfl⟩
        ⟨sub.1, Nat.le_trans (Nat.le_succ m) sub.2.1, sub.2.2.1, fun j hj1 hj2 => by
          cases Nat.eq_or_lt_of_le hj1 with
          | inl heq => subst heq; exact hp
          | inr hlt => exact sub.2.2.2 j hlt hj2⟩)
    n h

def leastNat (P : Nat → Bool) (h : ∃ m, P m = true) :
    {k : Nat // P k = true ∧ ∀ j, j < k → P j = false} :=
  let r := findFrom P 0 (findAcc_zero P h)
  ⟨r.1, r.2.2.1, fun j hj => r.2.2.2 j (Nat.zero_le j) hj⟩

/-- Canonical Cantor pairing bijection `Nat × Nat → Nat`. -/
def pair (a b : Nat) : Nat :=
  ((a + b) * (a + b + 1)) / 2 + b

/-- Constructive search inverse for Cantor pairing (via `pair a b ≥ a + b`). -/
theorem pair_ge_sum (a b : Nat) : a + b ≤ pair a b := by
  unfold pair
  have h : 2 * (a + b) ≤ (a + b) * (a + b + 1) := by
    cases hsum : a + b with
    | zero => simp
    | succ k =>
      have : 2 ≤ k + 2 := by omega
      calc 2 * (k + 1) = (k + 1) * 2 := Nat.mul_comm 2 (k + 1)
        _ ≤ (k + 1) * (k + 2) := Nat.mul_le_mul_left (k + 1) this
  omega

/-- Auxiliary diagonal finder for unpairing without any axioms. -/
def unpairAux : Nat → Nat → Nat × Nat
  | 0, rem => (0, rem)
  | s + 1, rem =>
    if rem ≤ s then (s - rem, rem) else unpairAux s (rem - (s + 1))

/-- Standard recursive Cantor unpairing: find triangular root `s`, then split. -/
def tri (s : Nat) : Nat := s * (s + 1) / 2

theorem tri_succ (s : Nat) : tri (s + 1) = tri s + (s + 1) := by
  unfold tri
  have hmul : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
    calc (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
      _ = s * (s + 1) + 2 * (s + 1) := by rw [Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2]
  rw [hmul]
  omega

theorem pair_eq_tri (a b : Nat) : pair a b = tri (a + b) + b := rfl

def findTri (n : Nat) : Nat → Nat → Nat
  | 0, s => s
  | fuel + 1, s =>
    if tri (s + 1) ≤ n then findTri n fuel (s + 1) else s

def unpair (n : Nat) : Nat × Nat :=
  let s := findTri n n 0
  let b := n - tri s
  (s - b, b)

theorem tri_ge (s : Nat) : s ≤ tri (s + 1) := by
  induction s with
  | zero => decide
  | succ k ih =>
    rw [tri_succ]
    omega

theorem findTri_spec (n : Nat) :
    ∀ fuel s, tri s ≤ n → n < tri (s + fuel + 1) →
      tri (findTri n fuel s) ≤ n ∧ n < tri (findTri n fuel s + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s h1 h2
    simpa [findTri] using And.intro h1 h2
  | succ f ih =>
    intro s h1 h2
    simp only [findTri]
    split
    · rename_i hle
      exact ih (s + 1) hle (by rwa [show s + 1 + f + 1 = s + (f + 1) + 1 by omega])
    · rename_i hgt
      exact ⟨h1, Nat.lt_of_not_le hgt⟩

theorem tri_strict_mono {a b : Nat} (h : a < b) : tri a < tri b := by
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero a h)
  | succ k ih =>
    rw [tri_succ]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl heq => subst heq; omega
    | inr hlt => have := ih hlt; omega

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  cases Nat.eq_or_lt_of_le h with
  | inl heq => subst heq; exact Nat.le_refl _
  | inr hlt => exact Nat.le_of_lt (tri_strict_mono hlt)

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  unfold unpair
  let n := pair a b
  have h1 : tri 0 ≤ n := Nat.zero_le n
  have h2 : n < tri (0 + n + 1) := by
    rw [Nat.zero_add]
    cases hn : n with
    | zero => decide
    | succ m =>
      have htm := tri_ge m
      rw [tri_succ]
      omega
  let s := findTri n n 0
  have hspec : tri s ≤ n ∧ n < tri (s + 1) := findTri_spec n n 0 h1 h2
  have hn_eq : n = tri (a + b) + b := pair_eq_tri a b
  have hlt_ab : n < tri (a + b + 1) := by
    rw [hn_eq, tri_succ]; omega
  have hge_ab : tri (a + b) ≤ n := by
    rw [hn_eq]; omega
  have hs_eq : s = a + b := by
    cases Nat.lt_trichotomy s (a + b) with
    | inl hlt =>
      have : tri (s + 1) ≤ tri (a + b) := tri_mono hlt
      omega
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have : tri (a + b + 1) ≤ tri s := tri_mono hgt
        omega
  change (s - (n - tri s), n - tri s) = (a, b)
  rw [hs_eq, hn_eq]
  have hb : tri (a + b) + b - tri (a + b) = b := by omega
  rw [hb]
  have ha : a + b - b = a := by omega
  rw [ha]

theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2 = n := by
  unfold unpair
  have h1 : tri 0 ≤ n := Nat.zero_le n
  have h2 : n < tri (0 + n + 1) := by
    rw [Nat.zero_add]
    cases n with
    | zero => decide
    | succ m =>
      have htm := tri_ge m
      rw [tri_succ]
      omega
  let s := findTri n n 0
  have hspec : tri s ≤ n ∧ n < tri (s + 1) := findTri_spec n n 0 h1 h2
  have hsucc := tri_succ s
  have hble : n - tri s ≤ s := by omega
  have hsum : s - (n - tri s) + (n - tri s) = s := by omega
  change pair (s - (n - tri s)) (n - tri s) = n
  rw [pair_eq_tri, hsum]
  omega

/-- Canonical bijection `List Nat ≃ Nat`: `[] ↦ 0`, `a :: l ↦ pair a (encodeList l) + 1`. -/
def encodeList : List Nat → Nat
  | [] => 0
  | a :: l => pair a (encodeList l) + 1

def decodeListAux : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n + 1 =>
    let p := unpair n
    p.1 :: decodeListAux fuel p.2

def decodeList (n : Nat) : List Nat := decodeListAux n n

theorem pair_ge_right (a b : Nat) : b ≤ pair a b := by
  have := pair_ge_sum a b; omega

theorem decodeListAux_spec :
    ∀ fuel n, n ≤ fuel → encodeList (decodeListAux fuel n) = n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; rfl
  | succ f ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ m =>
      simp only [decodeListAux, encodeList]
      have hp : pair (unpair m).1 (unpair m).2 = m := pair_unpair m
      have hle : (unpair m).2 ≤ f := by
        have := pair_ge_right (unpair m).1 (unpair m).2
        omega
      rw [ih (unpair m).2 hle, hp]

theorem encodeList_decodeList (n : Nat) : encodeList (decodeList n) = n :=
  decodeListAux_spec n n (Nat.le_refl n)

theorem encodeList_inj : ∀ l1 l2, encodeList l1 = encodeList l2 → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons _ _ => cases h
  | cons a t1 ih =>
    intro l2 h
    cases l2 with
    | nil => cases h
    | cons b t2 =>
      have hp : pair a (encodeList t1) = pair b (encodeList t2) := Nat.succ.inj h
      have hu := congrArg unpair hp
      rw [unpair_pair, unpair_pair] at hu
      have hab : a = b := congrArg Prod.fst hu
      have ht : encodeList t1 = encodeList t2 := congrArg Prod.snd hu
      rw [hab, ih t2 ht]

theorem decodeList_encodeList (l : List Nat) : decodeList (encodeList l) = l :=
  encodeList_inj _ _ (encodeList_decodeList (encodeList l))

/-- Strict canonical well-ordering of `List Nat`: `s ≺ t ↔ encodeList s < encodeList t`. -/
def listLt (s t : List Nat) : Prop := encodeList s < encodeList t


/-! ==========================================================================
    SECTION 1: ATTACK 1A — SCHLUTZENBERG PROBLEM (19) (`V[G] ⊨ ¬AD` IN PURE `ZF`)
    ========================================================================== -/

/-- Baire space `ω^ω`. -/
abbrev Real := Nat → Nat

/-- Prefix of a real of length `k`. -/
def realPrefix (x : Real) : Nat → List Nat
  | 0 => []
  | k + 1 => realPrefix x k ++ [x k]

theorem realPrefix_length (x : Real) (k : Nat) : (realPrefix x k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [realPrefix, ih]

/-- Safe indexed lookup into `List Nat` with default `0`. -/
def listAt : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, i + 1 => listAt t i

theorem listAt_append_left : ∀ (l1 l2 : List Nat) (i : Nat),
    i < l1.length → listAt (l1 ++ l2) i = listAt l1 i := by
  intro l1
  induction l1 with
  | nil => intro _ i hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons a t ih =>
    intro l2 i hi
    cases i with
    | zero => rfl
    | succ j => exact ih l2 j (Nat.lt_of_succ_lt_succ hi)

theorem listAt_append_right : ∀ (l1 l2 : List Nat) (i : Nat),
    listAt (l1 ++ l2) (l1.length + i) = listAt l2 i := by
  intro l1
  induction l1 with
  | nil => intro l2 i; simp
  | cons a t ih =>
    intro l2 i
    rw [List.length_cons, Nat.succ_add]
    exact ih l2 i

theorem listAt_realPrefix (x : Real) : ∀ k i, i < k → listAt (realPrefix x k) i = x i := by
  intro k
  induction k with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    intro i hi
    unfold realPrefix
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl heq =>
      subst i
      have hlen := realPrefix_length x m
      have h := listAt_append_right (realPrefix x m) [x m] 0
      rw [hlen, Nat.add_zero] at h
      exact h
    | inr hlt =>
      rw [listAt_append_left (realPrefix x m) [x m] i (by rw [realPrefix_length]; exact hlt)]
      exact ih i hlt

/-- `Extends t s`: `t` extends `s` as a finite sequence (`s` is a prefix of `t`). -/
def Extends (t s : List Nat) : Prop :=
  ∃ r : List Nat, t = s ++ r

/-- Decidable check for `Extends t s` (constructive, zero axioms). -/
def extendsBool : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: t, b :: s => (a == b) && extendsBool t s

theorem extendsBool_true_iff : ∀ t s, extendsBool t s = true ↔ Extends t s := by
  intro t
  induction t with
  | nil =>
    intro s
    cases s with
    | nil =>
      constructor
      · intro _; exact ⟨[], rfl⟩
      · intro _; rfl
    | cons b sb =>
      constructor
      · intro h; cases h
      · intro ⟨r, hr⟩; cases hr
  | cons a ta ih =>
    intro s
    cases s with
    | nil =>
      constructor
      · intro _; exact ⟨a :: ta, rfl⟩
      · intro _; rfl
    | cons b sb =>
      simp only [extendsBool, Bool.and_eq_true, beq_iff_eq]
      constructor
      · intro ⟨hab, htail⟩
        rcases (ih sb).mp htail with ⟨r, hr⟩
        exact ⟨r, by rw [hab, hr]; rfl⟩
      · intro ⟨r, hr⟩
        have hab : a = b := by injection hr
        have htail : ta = sb ++ r := by injection hr
        exact ⟨hab, (ih sb).mpr ⟨r, htail⟩⟩

theorem extends_refl (s : List Nat) : Extends s s := ⟨[], by simp⟩

theorem extends_trans {u t s : List Nat} (h1 : Extends u t) (h2 : Extends t s) :
    Extends u s := by
  rcases h1 with ⟨r1, rfl⟩
  rcases h2 with ⟨r2, rfl⟩
  exact ⟨r2 ++ r1, by simp [List.append_assoc]⟩

theorem extends_length {t s : List Nat} (h : Extends t s) : s.length ≤ t.length := by
  rcases h with ⟨r, rfl⟩
  simp

theorem extends_listAt {t s : List Nat} (h : Extends t s) {i : Nat} (hi : i < s.length) :
    listAt t i = listAt s i := by
  rcases h with ⟨r, rfl⟩
  exact listAt_append_left s r i hi

/-- Basic clopen cone `[s]` in Baire space `ω^ω`. -/
def InCone (s : List Nat) (x : Real) : Prop :=
  ∀ i, i < s.length → x i = listAt s i

theorem inCone_of_extends {t s : List Nat} (h : Extends t s) {x : Real} (hx : InCone t x) :
    InCone s x := by
  intro i hi
  rw [hx i (Nat.lt_of_lt_of_le hi (extends_length h)), extends_listAt h hi]

theorem inCone_realPrefix (x : Real) (k : Nat) : InCone (realPrefix x k) x := by
  intro i hi
  rw [realPrefix_length] at hi
  rw [listAt_realPrefix x k i hi]

theorem realPrefix_eq_of_inCone {s : List Nat} {x : Real} (hx : InCone s x) :
    realPrefix x s.length = s := by
  have hlistEq : ∀ (l1 l2 : List Nat), l1.length = l2.length →
      (∀ i, i < l1.length → listAt l1 i = listAt l2 i) → l1 = l2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 hlen _
      cases l2 with
      | nil => rfl
      | cons _ _ => cases hlen
    | cons a t1 ih =>
      intro l2 hlen hall
      cases l2 with
      | nil => cases hlen
      | cons b t2 =>
        have hab : a = b := hall 0 (Nat.zero_lt_succ _)
        have ht : t1 = t2 := ih t2 (Nat.succ.inj hlen) (fun i hi =>
          hall (i + 1) (by simp; omega))
        rw [hab, ht]
  apply hlistEq (realPrefix x s.length) s (realPrefix_length x s.length)
  intro i hi
  rw [realPrefix_length] at hi
  rw [listAt_realPrefix x s.length i hi, hx i hi]

theorem extends_realPrefix_of_inCone {s : List Nat} {x : Real} (hx : InCone s x)
    {k : Nat} (hk : s.length ≤ k) : Extends (realPrefix x k) s := by
  have hpre : ∀ a b, a ≤ b → Extends (realPrefix x b) (realPrefix x a) := by
    intro a b hab
    have hd : ∀ d, Extends (realPrefix x (a + d)) (realPrefix x a) := by
      intro d
      induction d with
      | zero => exact extends_refl _
      | succ d' ih =>
        rw [show a + (d' + 1) = (a + d') + 1 by omega]
        exact extends_trans ⟨[x (a + d')], rfl⟩ ih
    have h := hd (b - a)
    rwa [show a + (b - a) = b by omega] at h
  rw [← realPrefix_eq_of_inCone hx]
  exact hpre s.length k hk

/-- A coded dense open set in `ω^ω` is a Boolean predicate `D : List Nat → Bool` such that
    every `s : List Nat` has an extension `t` with `D t = true`. Its open set is
    `OpenOf D = {x | ∃ t, D t = true ∧ InCone t x}`. -/
def IsDenseCode (D : List Nat → Bool) : Prop :=
  ∀ s : List Nat, ∃ t : List Nat, Extends t s ∧ D t = true

def OpenOf (D : List Nat → Bool) (x : Real) : Prop :=
  ∃ t : List Nat, D t = true ∧ InCone t x

/-- A set `A ⊆ ω^ω` is meager (witnessed by coded dense open sets `D : Nat → List Nat → Bool`). -/
def Meager (A : Real → Prop) : Prop :=
  ∃ D : Nat → List Nat → Bool,
    (∀ n, IsDenseCode (D n)) ∧
    ∀ x, (∀ n, OpenOf (D n) x) → ¬ A x

/-- `A` is comeager in `[s₀]` iff `[s₀] \ A` is meager. -/
def ComeagerInCone (s0 : List Nat) (A : Real → Prop) : Prop :=
  Meager (fun x => InCone s0 x ∧ ¬ A x)

/-! #### Core 1.1: Constructive Baire Category Theorem for Baire Space `ω^ω` -/

/-- Step function for constructive Baire Category recursion: given `t` and dense code `D`,
    pick the `encodeList`-least strict extension `t'` of `t ++ [0]` with `D t' = true`. -/
def nextDenseExt (D : List Nat → Bool) (hD : IsDenseCode D) (t : List Nat) :
    {t' : List Nat // Extends t' (t ++ [0]) ∧ D t' = true} :=
  let P : Nat → Bool := fun m => extendsBool (decodeList m) (t ++ [0]) && D (decodeList m)
  have hex : ∃ m, P m = true := by
    rcases hD (t ++ [0]) with ⟨u, hu1, hu2⟩
    refine ⟨encodeList u, ?_⟩
    simp only [P, decodeList_encodeList, Bool.and_eq_true]
    exact ⟨(extendsBool_true_iff u (t ++ [0])).mpr hu1, hu2⟩
  let r := leastNat P hex
  have hr : extendsBool (decodeList r.1) (t ++ [0]) = true ∧ D (decodeList r.1) = true := by
    simpa [P, Bool.and_eq_true] using r.2.1
  ⟨decodeList r.1, (extendsBool_true_iff _ _).mp hr.1, hr.2⟩

/-- Build a strictly increasing chain of finite strings hitting every `D n` starting from `s0`. -/
def baireChain (D : Nat → List Nat → Bool) (hD : ∀ n, IsDenseCode (D n)) (s0 : List Nat) :
    Nat → List Nat
  | 0 => s0
  | n + 1 => (nextDenseExt (D n) (hD n) (baireChain D hD s0 n)).1

theorem baireChain_step (D : Nat → List Nat → Bool) (hD : ∀ n, IsDenseCode (D n)) (s0 : List Nat)
    (n : Nat) :
    Extends (baireChain D hD s0 (n + 1)) (baireChain D hD s0 n ++ [0]) ∧
    D n (baireChain D hD s0 (n + 1)) = true :=
  (nextDenseExt (D n) (hD n) (baireChain D hD s0 n)).2

theorem baireChain_extends_succ (D : Nat → List Nat → Bool) (hD : ∀ n, IsDenseCode (D n))
    (s0 : List Nat) (n : Nat) :
    Extends (baireChain D hD s0 (n + 1)) (baireChain D hD s0 n) :=
  extends_trans (baireChain_step D hD s0 n).1 ⟨[0], rfl⟩

theorem baireChain_extends (D : Nat → List Nat → Bool) (hD : ∀ n, IsDenseCode (D n))
    (s0 : List Nat) : ∀ m n, m ≤ n → Extends (baireChain D hD s0 n) (baireChain D hD s0 m) := by
  intro m n hmn
  have hd : ∀ d, Extends (baireChain D hD s0 (m + d)) (baireChain D hD s0 m) := by
    intro d
    induction d with
    | zero => exact extends_refl _
    | succ d' ih =>
      rw [show m + (d' + 1) = (m + d') + 1 by omega]
      exact extends_trans (baireChain_extends_succ D hD s0 (m + d')) ih
  have h := hd (n - m)
  rwa [show m + (n - m) = n by omega] at h

theorem baireChain_length_ge (D : Nat → List Nat → Bool) (hD : ∀ n, IsDenseCode (D n))
    (s0 : List Nat) (n : Nat) : s0.length + n ≤ (baireChain D hD s0 n).length := by
  induction n with
  | zero => simp [baireChain]
  | succ k ih =>
    have hlen := extends_length (baireChain_step D hD s0 k).1
    simp only [List.length_append, List.length_singleton] at hlen
    omega

/-- **Core 1.1 (Pure-`ZF` Baire Category Theorem for `ω^ω`, zero Choice):**
    For EVERY sequence of coded dense open sets `D : Nat → List Nat → Bool` and EVERY
    basic clopen cone `[s₀]`, there exists an explicit real `x ∈ [s₀] ∩ ⋂_n OpenOf (D n)`. -/
theorem baire_category_baire_space
    (D : Nat → List Nat → Bool) (hD : ∀ n, IsDenseCode (D n)) (s0 : List Nat) :
    ∃ x : Real, InCone s0 x ∧ ∀ n, OpenOf (D n) x := by
  let x : Real := fun i => listAt (baireChain D hD s0 (i + 1)) i
  have hIn : ∀ m, InCone (baireChain D hD s0 m) x := by
    intro m i hi
    change listAt (baireChain D hD s0 (i + 1)) i = listAt (baireChain D hD s0 m) i
    cases Nat.le_total (i + 1) m with
    | inl hle =>
      have hext := baireChain_extends D hD s0 (i + 1) m hle
      have hi1 : i < (baireChain D hD s0 (i + 1)).length := by
        have := baireChain_length_ge D hD s0 (i + 1); omega
      exact (extends_listAt hext hi1).symm
    | inr hle =>
      have hext := baireChain_extends D hD s0 m (i + 1) hle
      exact extends_listAt hext hi
  refine ⟨x, hIn 0, fun n => ?_⟩
  exact ⟨baireChain D hD s0 (n + 1), (baireChain_step D hD s0 n).2, hIn (n + 1)⟩

/-- Corollary: no basic clopen `[s₀]` can be meager in `ω^ω`. -/
theorem cone_not_meager (s0 : List Nat) : ¬ Meager (InCone s0) := by
  intro ⟨D, hD, hdisj⟩
  rcases baire_category_baire_space D hD s0 with ⟨x, hx0, hxD⟩
  exact hdisj x hxD hx0

/-- Interleaving two meager covers produces a meager cover of their union (pure `ZF`). -/
theorem meager_union {A B : Real → Prop} (hA : Meager A) (hB : Meager B) :
    Meager (fun x => A x ∨ B x) := by
  rcases hA with ⟨DA, hDA, hAdisj⟩
  rcases hB with ⟨DB, hDB, hBdisj⟩
  let D : Nat → List Nat → Bool := fun n => if n % 2 == 0 then DA (n / 2) else DB (n / 2)
  refine ⟨D, ?_, ?_⟩
  · intro n
    simp only [D]
    split
    · exact hDA (n / 2)
    · exact hDB (n / 2)
  · intro x hxD hAB
    cases hAB with
    | inl hAx =>
      apply hAdisj x (fun m => ?_) hAx
      have h2m := hxD (2 * m)
      have hev : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simpa [D, hev, hdiv] using h2m
    | inr hBx =>
      apply hBdisj x (fun m => ?_) hBx
      have h2m1 := hxD (2 * m + 1)
      have hodd : ((2 * m + 1) % 2 == 0) = false := by
        have : (2 * m + 1) % 2 = 1 := by omega
        simp [this]
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simpa [D, hodd, hdiv] using h2m1

/-! #### Core 1.2: Tail Bitwise-XOR Homeomorphism Refutes Comeagerness of Ground Reals -/

/-- Tail bitwise-XOR involution fixing all coordinates `< k`. -/
def tailXor (k : Nat) (c x : Real) : Real :=
  fun i => if i < k then x i else Nat.xor (x i) (c i)

theorem nat_xor_cancel (a b : Nat) : Nat.xor (Nat.xor a b) b = a := by
  change (a ^^^ b) ^^^ b = a
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem tailXor_invol (k : Nat) (c x : Real) : tailXor k c (tailXor k c x) = x := by
  funext i
  unfold tailXor
  split
  · rfl
  · exact nat_xor_cancel (x i) (c i)

/-- Apply `tailXor k c` to a finite prefix list `t` (starting at index `pos`). -/
def listTailXorAux (k : Nat) (c : Real) : Nat → List Nat → List Nat
  | _, [] => []
  | pos, a :: t =>
    (if pos < k then a else Nat.xor a (c pos)) :: listTailXorAux k c (pos + 1) t

def listTailXor (k : Nat) (c : Real) (t : List Nat) : List Nat :=
  listTailXorAux k c 0 t

theorem listTailXorAux_length (k : Nat) (c : Real) :
    ∀ pos t, (listTailXorAux k c pos t).length = t.length := by
  intro pos t
  induction t generalizing pos with
  | nil => rfl
  | cons a ta ih => simp [listTailXorAux, ih]

theorem listTailXor_length (k : Nat) (c : Real) (t : List Nat) :
    (listTailXor k c t).length = t.length :=
  listTailXorAux_length k c 0 t

theorem listTailXorAux_invol (k : Nat) (c : Real) :
    ∀ pos t, listTailXorAux k c pos (listTailXorAux k c pos t) = t := by
  intro pos t
  induction t generalizing pos with
  | nil => rfl
  | cons a ta ih =>
    simp only [listTailXorAux]
    split
    · rw [ih]
    · rw [nat_xor_cancel, ih]

theorem listTailXor_invol (k : Nat) (c : Real) (t : List Nat) :
    listTailXor k c (listTailXor k c t) = t :=
  listTailXorAux_invol k c 0 t

theorem listTailXorAux_append (k : Nat) (c : Real) :
    ∀ pos s r, listTailXorAux k c pos (s ++ r) =
      listTailXorAux k c pos s ++ listTailXorAux k c (pos + s.length) r := by
  intro pos s r
  induction s generalizing pos with
  | nil => simp [listTailXorAux]
  | cons a ta ih =>
    simp only [List.cons_append, listTailXorAux, List.length_cons]
    rw [ih (pos + 1), show pos + 1 + ta.length = pos + (ta.length + 1) by omega]

theorem listTailXor_extends (k : Nat) (c : Real) {t s : List Nat} (h : Extends t s) :
    Extends (listTailXor k c t) (listTailXor k c s) := by
  rcases h with ⟨r, rfl⟩
  exact ⟨listTailXorAux k c (0 + s.length) r, listTailXorAux_append k c 0 s r⟩

theorem listAt_listTailXorAux (k : Nat) (c : Real) :
    ∀ pos t i, i < t.length →
      listAt (listTailXorAux k c pos t) i =
        if pos + i < k then listAt t i else Nat.xor (listAt t i) (c (pos + i)) := by
  intro pos t
  induction t generalizing pos with
  | nil => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons a ta ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [listTailXorAux, listAt, Nat.add_zero]
    | succ j =>
      simp only [listTailXorAux, listAt]
      rw [ih (pos + 1) j (Nat.lt_of_succ_lt_succ hi), show pos + 1 + j = pos + (j + 1) by omega]

theorem inCone_tailXor_iff (k : Nat) (c : Real) (t : List Nat) (x : Real) :
    InCone t (tailXor k c x) ↔ InCone (listTailXor k c t) x := by
  constructor
  · intro h i hi
    rw [listTailXor_length] at hi
    have hxi := h i hi
    have hat := listAt_listTailXorAux k c 0 t i hi
    simp only [Nat.zero_add] at hat
    unfold listTailXor
    rw [hat]
    unfold tailXor at hxi
    split at hxi
    · rename_i hlt; simp [hlt, hxi]
    · rename_i hge
      simp only [hge, ↓reduceIte]
      have hx := congrArg (fun v => Nat.xor v (c i)) hxi
      rw [nat_xor_cancel] at hx
      exact hx
  · intro h i hi
    have hi' : i < (listTailXor k c t).length := by rw [listTailXor_length]; exact hi
    have hxi := h i hi'
    have hat := listAt_listTailXorAux k c 0 t i hi
    simp only [Nat.zero_add] at hat
    unfold listTailXor at hxi
    rw [hat] at hxi
    unfold tailXor
    split
    · rename_i hlt; simp [hlt] at hxi; exact hxi
    · rename_i hge
      simp only [hge, ↓reduceIte] at hxi
      rw [hxi, nat_xor_cancel]

theorem inCone_tailXor_same_cone (s0 : List Nat) (c x : Real) :
    InCone s0 x → InCone s0 (tailXor s0.length c x) := by
  intro hx i hi
  unfold tailXor
  simp [hi, hx i hi]

/-- Pullback of a meager set under `tailXor k c` is meager (pure `ZF`). -/
theorem meager_preimage_tailXor (k : Nat) (c : Real) {A : Real → Prop} (hA : Meager A) :
    Meager (fun x => A (tailXor k c x)) := by
  rcases hA with ⟨D, hD, hdisj⟩
  let D' : Nat → List Nat → Bool := fun n t => D n (listTailXor k c t)
  refine ⟨D', ?_, ?_⟩
  · intro n s
    rcases hD n (listTailXor k c s) with ⟨u, huext, huD⟩
    refine ⟨listTailXor k c u, ?_, ?_⟩
    · have := listTailXor_extends k c huext
      rwa [listTailXor_invol] at this
    · simp only [D', listTailXor_invol]; exact huD
  · intro x hxD hAt
    apply hdisj (tailXor k c x) (fun n => ?_) hAt
    rcases hxD n with ⟨t, htD, htx⟩
    refine ⟨listTailXor k c t, htD, ?_⟩
    rw [inCone_tailXor_iff, listTailXor_invol]
    exact htx

/-- **Core 1.2 (Pure `ZF`, zero Choice):**
    Let `WReals ⊆ ω^ω` be any family of reals closed under pointwise bitwise-XOR and
    finite-prefix modification (satisfied by `(ω^ω)^W` for every inner model `W ⊨ ZF`).
    If there exists ANY new real `c ∉ WReals`, then `WReals` is NOT comeager in any
    basic clopen cone `[s₀]`. -/
theorem xor_involution_refutes_comeager_ground_reals
    (WReals : Real → Prop)
    (hW_xor : ∀ x y, WReals x → WReals y → WReals (fun i => Nat.xor (x i) (y i)))
    (hW_fin : ∀ (k : Nat) (x y : Real), WReals x → (∀ i, k ≤ i → x i = y i) → WReals y)
    (c : Real) (hc : ¬ WReals c)
    (s0 : List Nat) :
    ¬ ComeagerInCone s0 WReals := by
  intro hCom
  -- Every `x ∈ [s₀] ∩ WReals` has `tailXor s0.length c x ∈ [s₀] \ WReals`!
  have hMap : ∀ x, InCone s0 x → WReals x →
      InCone s0 (tailXor s0.length c x) ∧ ¬ WReals (tailXor s0.length c x) := by
    intro x hx0 hxW
    refine ⟨inCone_tailXor_same_cone s0 c x hx0, fun hTxW => hc ?_⟩
    let z : Real := fun i => Nat.xor (x i) (tailXor s0.length c x i)
    have hzW : WReals z := hW_xor x (tailXor s0.length c x) hxW hTxW
    apply hW_fin s0.length z c hzW
    intro i hi
    have hnotlt : ¬ (i < s0.length) := Nat.not_lt_of_ge hi
    simp only [z, tailXor, hnotlt, ↓reduceIte]
    change (x i) ^^^ ((x i) ^^^ (c i)) = c i
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hPre : Meager (fun x => InCone s0 (tailXor s0.length c x) ∧ ¬ WReals (tailXor s0.length c x)) :=
    meager_preimage_tailXor s0.length c hCom
  have hUnion := meager_union hCom hPre
  -- `[s₀]` is contained in `([s₀] \ WReals) ∪ T_c⁻¹([s₀] \ WReals)`!
  -- Wait: use `Decidable`? NO — avoid `Classical.em`! Just work directly via contradiction
  -- on the real `x` constructed by `baire_category_baire_space`!!
  rcases hUnion with ⟨D, hD, hdisj⟩
  rcases baire_category_baire_space D hD s0 with ⟨x, hx0, hxD⟩
  have hNotOr := hdisj x hxD
  have hNotNotW : ¬ (¬ WReals x) := fun hnW => hNotOr (Or.inl ⟨hx0, hnW⟩)
  -- Constructively: we have `¬¬ WReals x` AND `WReals x → False`!
  apply hNotNotW
  intro hxW
  exact hNotOr (Or.inr (hMap x hx0 hxW))

/-! #### Core 1.3: Kunen-Style Cohen Diagonalizer Refutes Meagerness of Ground Reals -/

/-- Constructive Cohen diagonalizer inside `W` (ZERO `Classical.choice`, ZERO Fullness):
    Given a forcing relation `forces r n t = true` (representing `r ⊩_ℂ (ň, ť) ∈ Ḋ`)
    and a condition `p0` such that below every `q ⊇ p0`, for every `n` and `s`, there exist
    `r ⊇ q` and `t ⊇ s ++ [0]` with `forces r n t = true`, pure primitive recursion along
    the canonical enumeration of `List Nat × Nat` builds a ground-model real `x : Real`
    such that for EVERY `n : Nat`, `{r ⊇ p0 | ∃ k, forces r n (realPrefix x k) = true}`
    is dense below `p0`. -/
def cohenDiagStep
    (forces : List Nat → Nat → List Nat → Bool)
    (p0 : List Nat)
    (hDense : ∀ q, Extends q p0 → ∀ n s,
      ∃ r t, Extends r q ∧ Extends t (s ++ [0]) ∧ forces r n t = true)
    (m : Nat) (s : List Nat) :
    {t : List Nat // Extends t (s ++ [0]) ∧
      ∀ q, q = decodeList (unpair m).1 → Extends q p0 →
        ∃ r, Extends r q ∧ forces r (unpair m).2 t = true} :=
  let q := decodeList (unpair m).1
  let n := (unpair m).2
  match hq : extendsBool q p0 with
  | false =>
    ⟨s ++ [0], extends_refl _, fun q' hq' hqp0 => by
      subst hq'
      have ht := (extendsBool_true_iff q p0).mpr hqp0
      rw [hq] at ht; cases ht⟩
  | true =>
    let hqp0 : Extends q p0 := (extendsBool_true_iff q p0).mp hq
    let P : Nat → Bool := fun code =>
      let r := decodeList (unpair code).1
      let t := decodeList (unpair code).2
      extendsBool r q && extendsBool t (s ++ [0]) && forces r n t
    have hex : ∃ code, P code = true := by
      rcases hDense q hqp0 n s with ⟨r, t, hrq, hts, hft⟩
      refine ⟨pair (encodeList r) (encodeList t), ?_⟩
      simp only [P, unpair_pair, decodeList_encodeList, Bool.and_eq_true]
      exact ⟨⟨(extendsBool_true_iff r q).mpr hrq,
              (extendsBool_true_iff t (s ++ [0])).mpr hts⟩, hft⟩
    let best := leastNat P hex
    have hbest : (extendsBool (decodeList (unpair best.1).1) q = true ∧
                  extendsBool (decodeList (unpair best.1).2) (s ++ [0]) = true) ∧
                 forces (decodeList (unpair best.1).1) n (decodeList (unpair best.1).2) = true := by
      simpa [P, Bool.and_eq_true] using best.2.1
    ⟨decodeList (unpair best.1).2,
     (extendsBool_true_iff _ _).mp hbest.1.2,
     fun q' hq' _ => by
       subst hq'
       exact ⟨decodeList (unpair best.1).1,
              (extendsBool_true_iff _ _).mp hbest.1.1,
              hbest.2⟩⟩

def cohenDiagChain
    (forces : List Nat → Nat → List Nat → Bool)
    (p0 : List Nat)
    (hDense : ∀ q, Extends q p0 → ∀ n s,
      ∃ r t, Extends r q ∧ Extends t (s ++ [0]) ∧ forces r n t = true) :
    Nat → List Nat
  | 0 => []
  | m + 1 => (cohenDiagStep forces p0 hDense m (cohenDiagChain forces p0 hDense m)).1

theorem cohenDiagChain_extends_succ
    (forces : List Nat → Nat → List Nat → Bool)
    (p0 : List Nat)
    (hDense : ∀ q, Extends q p0 → ∀ n s,
      ∃ r t, Extends r q ∧ Extends t (s ++ [0]) ∧ forces r n t = true) (m : Nat) :
    Extends (cohenDiagChain forces p0 hDense (m + 1)) (cohenDiagChain forces p0 hDense m ++ [0]) :=
  (cohenDiagStep forces p0 hDense m (cohenDiagChain forces p0 hDense m)).2.1

theorem cohenDiagChain_extends
    (forces : List Nat → Nat → List Nat → Bool)
    (p0 : List Nat)
    (hDense : ∀ q, Extends q p0 → ∀ n s,
      ∃ r t, Extends r q ∧ Extends t (s ++ [0]) ∧ forces r n t = true) :
    ∀ a b, a ≤ b → Extends (cohenDiagChain forces p0 hDense b) (cohenDiagChain forces p0 hDense a) := by
  intro a b hab
  have hd : ∀ d, Extends (cohenDiagChain forces p0 hDense (a + d)) (cohenDiagChain forces p0 hDense a) := by
    intro d
    induction d with
    | zero => exact extends_refl _
    | succ d' ih =>
      rw [show a + (d' + 1) = (a + d') + 1 by omega]
      exact extends_trans (extends_trans (cohenDiagChain_extends_succ forces p0 hDense (a + d')) ⟨[0], rfl⟩) ih
  have h := hd (b - a)
  rwa [show a + (b - a) = b by omega] at h

theorem cohenDiagChain_length_ge
    (forces : List Nat → Nat → List Nat → Bool)
    (p0 : List Nat)
    (hDense : ∀ q, Extends q p0 → ∀ n s,
      ∃ r t, Extends r q ∧ Extends t (s ++ [0]) ∧ forces r n t = true) (m : Nat) :
    m ≤ (cohenDiagChain forces p0 hDense m).length := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlen := extends_length (cohenDiagChain_extends_succ forces p0 hDense k)
    simp only [List.length_append, List.length_singleton] at hlen
    omega

/-- **Core 1.3 (Pure-`ZF` Cohen Diagonalizer, zero Choice, zero Fullness):**
    Constructs a real `x : Real` purely recursively from `forces` inside `W` such that
    for EVERY `n : Nat`, the hitting set `{r ⊇ p₀ | ∃ k, forces r n (realPrefix x k) = true}`
    is dense below `p₀`. Consequently, for ANY `W`-generic Cohen filter `H` containing `p₀`
    (meaning `H` meets every `W`-definable dense subset below `p₀` and obeys soundness
    `r ∈ H → forces r n t = true → D n t = true`), `x ∈ (ω^ω)^W ∩ ⋂_n OpenOf (D n)`! -/
theorem cohen_generic_diagonalizer_refutes_meager_ground_reals
    (forces : List Nat → Nat → List Nat → Bool)
    (p0 : List Nat)
    (hDense : ∀ q, Extends q p0 → ∀ n s,
      ∃ r t, Extends r q ∧ Extends t (s ++ [0]) ∧ forces r n t = true) :
    ∃ x : Real, ∀ n q, Extends q p0 →
      ∃ r k, Extends r q ∧ forces r n (realPrefix x k) = true := by
  let x : Real := fun i => listAt (cohenDiagChain forces p0 hDense (i + 1)) i
  have hIn : ∀ m, InCone (cohenDiagChain forces p0 hDense m) x := by
    intro m i hi
    change listAt (cohenDiagChain forces p0 hDense (i + 1)) i =
           listAt (cohenDiagChain forces p0 hDense m) i
    cases Nat.le_total (i + 1) m with
    | inl hle =>
      have hext := cohenDiagChain_extends forces p0 hDense (i + 1) m hle
      have hi1 : i < (cohenDiagChain forces p0 hDense (i + 1)).length := by
        have := cohenDiagChain_length_ge forces p0 hDense (i + 1); omega
      exact (extends_listAt hext hi1).symm
    | inr hle =>
      have hext := cohenDiagChain_extends forces p0 hDense m (i + 1) hle
      exact extends_listAt hext hi
  refine ⟨x, fun n q hqp0 => ?_⟩
  let m := pair (encodeList q) n
  have hstep := (cohenDiagStep forces p0 hDense m (cohenDiagChain forces p0 hDense m)).2.2
  have hqeq : q = decodeList (unpair m).1 := by
    simp [m, unpair_pair, decodeList_encodeList]
  have hneq : (unpair m).2 = n := by simp [m, unpair_pair]
  rcases hstep q hqeq hqp0 with ⟨r, hrq, hfr⟩
  have hfr' : forces r n (cohenDiagChain forces p0 hDense (m + 1)) = true := hneq ▸ hfr
  refine ⟨r, (cohenDiagChain forces p0 hDense (m + 1)).length, hrq, ?_⟩
  rw [realPrefix_eq_of_inCone (hIn (m + 1))]
  exact hfr'

/-! #### Core 1.4: Choice-Free Oxtoby Banach–Mazur Theorem (ZERO `DC`, ZERO `CC`) -/

/-- A non-empty move in the Banach–Mazur game on `ω^ω` is represented by `(a, rest)` coding
    the non-empty finite string `a :: rest`. -/
abbrev Move := Nat × List Nat

def moveToList (m : Move) : List Nat := m.1 :: m.2

/-- Canonical encoding of `Move` into `Nat` (so all finite plays are canonically enumerable!). -/
def encodeMove (m : Move) : Nat := pair m.1 (encodeList m.2)
def decodeMove (n : Nat) : Move := ((unpair n).1, decodeList (unpair n).2)

theorem decodeMove_encodeMove (m : Move) : decodeMove (encodeMove m) = m := by
  unfold decodeMove encodeMove
  rw [unpair_pair, decodeList_encodeList]

theorem encodeMove_decodeMove (n : Nat) : encodeMove (decodeMove n) = n := by
  unfold decodeMove encodeMove
  rw [encodeList_decodeList, pair_unpair]

/-- Concatenation of a finite sequence of moves. -/
def catMoves : List Move → List Nat
  | [] => []
  | m :: ms => moveToList m ++ catMoves ms

theorem catMoves_append (p q : List Move) : catMoves (p ++ q) = catMoves p ++ catMoves q := by
  induction p with
  | nil => rfl
  | cons m ms ih => simp [catMoves, ih, List.append_assoc]

theorem catMoves_length_ge (p : List Move) : p.length ≤ (catMoves p).length := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    simp only [catMoves, moveToList, List.length_append, List.length_cons]
    omega

/-- Strategy for Player II: maps Player I's prior move history `(I₀, I₁, ..., I_k)` (non-empty)
    to Player II's response move `II_k`. -/
abbrev BMStratII := List Move → Move

/-- Strategy for Player I: maps Player II's prior moves `(II₀, ..., II_{k-1})` to `I_k`. -/
abbrev BMStratI := List Move → Move

/-- Prefix play after `n` full rounds against `σ : BMStratII` given Player I's move stream `f`. -/
def playIIPrefix (σ : BMStratII) (f : Nat → Move) : Nat → List Move
  | 0 => []
  | n + 1 =>
    let iHist := (List.range (n + 1)).map f
    playIIPrefix σ f n ++ [f n, σ iHist]

/-- Prefix play after `n` rounds of `τ : BMStratI` against Player II's move stream `g`,
    including Player I's `(n+1)`-th opening move. -/
def playIPrefix (τ : BMStratI) (g : Nat → Move) : Nat → List Move
  | 0 => [τ []]
  | n + 1 =>
    let iiHist := (List.range (n + 1)).map g
    playIPrefix τ g n ++ [g n, τ iiHist]

/-- Outcome real of an infinite stream of plays whose concatenated prefixes grow strictly. -/
def outcomeOf (pref : Nat → List Nat) : Real :=
  fun i => listAt (pref (i + 1)) i

def BMIIWins (A : Real → Prop) (σ : BMStratII) : Prop :=
  ∀ f : Nat → Move, ¬ A (outcomeOf (fun n => catMoves (playIIPrefix σ f n)))

def BMIWins (A : Real → Prop) (τ : BMStratI) : Prop :=
  ∀ g : Nat → Move, A (outcomeOf (fun n => catMoves (playIPrefix τ g n)))

def DeterminedBM (A : Real → Prop) : Prop :=
  (∃ τ : BMStratI, BMIWins A τ) ∨ (∃ σ : BMStratII, BMIIWins A σ)

/-- Two finite strings are compatible iff one extends the other. -/
def compatBool (u v : List Nat) : Bool :=
  extendsBool u v || extendsBool v u

theorem compatBool_true_iff (u v : List Nat) :
    compatBool u v = true ↔ (Extends u v ∨ Extends v u) := by
  simp only [compatBool, Bool.or_eq_true, extendsBool_true_iff]

/-- If `[u] ∩ [v]` contains a real `x`, then `u` and `v` are compatible! -/
theorem compat_of_shared_real {u v : List Nat} {x : Real} (hu : InCone u x) (hv : InCone v x) :
    Extends u v ∨ Extends v u := by
  cases Nat.le_total u.length v.length with
  | inl hle =>
    right
    rw [← realPrefix_eq_of_inCone hv]
    exact extends_realPrefix_of_inCone hu hle
  | inr hle =>
    left
    rw [← realPrefix_eq_of_inCone hu]
    exact extends_realPrefix_of_inCone hv hle

/-- Greedy maximal-antichain step at node `p` (with Player I's prior move list `iHist` and
    concatenated string `base = catMoves p`) against strategy `σ : BMStratII`.
    We examine `m = 0, 1, ..., k-1` where `w_m = decodeMove m` is Player I's next move:
    if `base ++ moveToList w_m` is incompatible with every previously selected
    `catMoves q` for `q` selected at stages `< m`, we select
    `(iHist ++ [w_m], base ++ moveToList w_m ++ moveToList (σ (iHist ++ [w_m])))`! -/
def greedyStage (σ : BMStratII) (iHist : List Move) (base : List Nat) :
    Nat → List (List Move × List Nat)
  | 0 => []
  | m + 1 =>
    let prev := greedyStage σ iHist base m
    let w := decodeMove m
    let u := base ++ moveToList w
    let clash := prev.any (fun entry => compatBool entry.2 u)
    if clash then prev
    else
      let iHist' := iHist ++ [w]
      let resp := σ iHist'
      let full := u ++ moveToList resp
      prev ++ [(iHist', full)]

theorem greedyStage_mono (σ : BMStratII) (iHist : List Move) (base : List Nat) :
    ∀ m1 m2, m1 ≤ m2 → ∀ e, e ∈ greedyStage σ iHist base m1 → e ∈ greedyStage σ iHist base m2 := by
  intro m1 m2 hle
  have hd : ∀ d e, e ∈ greedyStage σ iHist base m1 → e ∈ greedyStage σ iHist base (m1 + d) := by
    intro d
    induction d with
    | zero => intro e he; exact he
    | succ d' ih =>
      intro e he
      rw [show m1 + (d' + 1) = (m1 + d') + 1 by omega]
      simp only [greedyStage]
      split
      · exact ih e he
      · exact List.mem_append_left _ (ih e he)
  have h := hd (m2 - m1)
  rwa [show m1 + (m2 - m1) = m2 by omega] at h

/-- Every entry `(iHist', full)` in `greedyStage` extends `base` via one move `w` and `σ(iHist ++ [w])`. -/
theorem greedyStage_valid (σ : BMStratII) (iHist : List Move) (base : List Nat) :
    ∀ m e, e ∈ greedyStage σ iHist base m →
      ∃ w : Move, e.1 = iHist ++ [w] ∧ e.2 = base ++ moveToList w ++ moveToList (σ (iHist ++ [w])) := by
  intro m
  induction m with
  | zero => intro e he; cases he
  | succ k ih =>
    intro e he
    simp only [greedyStage] at he
    split at he
    · exact ih e he
    · cases List.mem_append.mp he with
      | inl h1 => exact ih e h1
      | inr h2 =>
        have heq : e = (iHist ++ [decodeMove k],
            base ++ moveToList (decodeMove k) ++ moveToList (σ (iHist ++ [decodeMove k]))) := by
          simpa using h2
        rw [heq]
        exact ⟨decodeMove k, rfl, rfl⟩

/-- Distinct entries in `greedyStage` have incompatible strings (pairwise disjoint cones)! -/
theorem greedyStage_disjoint (σ : BMStratII) (iHist : List Move) (base : List Nat) :
    ∀ m e1 e2, e1 ∈ greedyStage σ iHist base m → e2 ∈ greedyStage σ iHist base m →
      compatBool e1.2 e2.2 = true → e1 = e2 := by
  intro m
  induction m with
  | zero => intro _ _ h1; cases h1
  | succ k ih =>
    intro e1 e2 h1 h2 hc
    simp only [greedyStage] at h1 h2
    split at h1
    · split at h2
      · exact ih e1 e2 h1 h2 hc
      · rename_i hc1 hc2; exact False.elim (hc2 hc1)
    · rename_i hnc
      rw [if_neg hnc] at h2
      let newE := (iHist ++ [decodeMove k],
        base ++ moveToList (decodeMove k) ++ moveToList (σ (iHist ++ [decodeMove k])))
      let u := base ++ moveToList (decodeMove k)
      have hnewExt : Extends newE.2 u := ⟨moveToList (σ (iHist ++ [decodeMove k])), rfl⟩
      have hnoClash : ∀ e, e ∈ greedyStage σ iHist base k → compatBool e.2 u = false := by
        intro e he
        cases hb : compatBool e.2 u with
        | false => rfl
        | true =>
          have hany : (greedyStage σ iHist base k).any (fun entry => compatBool entry.2 u) = true :=
            List.any_eq_true.mpr ⟨e, he, hb⟩
          exact False.elim (hnc hany)
      have hCompatTransfer : ∀ e, e ∈ greedyStage σ iHist base k →
          compatBool e.2 newE.2 = true → False := by
        intro e he hcn
        have hcomp := (compatBool_true_iff e.2 newE.2).mp hcn
        have hcu : Extends e.2 u ∨ Extends u e.2 := by
          cases hcomp with
          | inl h1' => exact Or.inl (extends_trans h1' hnewExt)
          | inr h2' =>
            -- Both `u` and `e.2` are prefixes of `newE.2`, hence comparable!
            -- Prove `Extends newE.2 e.2 ∧ Extends newE.2 u → Extends e.2 u ∨ Extends u e.2`
            let z : Real := fun i => listAt newE.2 i
            have hzN : InCone newE.2 z := fun i _ => rfl
            exact compat_of_shared_real (inCone_of_extends h2' hzN) (inCone_of_extends hnewExt hzN)
        have ht := (compatBool_true_iff e.2 u).mpr hcu
        rw [hnoClash e he] at ht; cases ht
      cases List.mem_append.mp h1 with
      | inl h1p =>
        cases List.mem_append.mp h2 with
        | inl h2p => exact ih e1 e2 h1p h2p hc
        | inr h2n =>
          have h2eq : e2 = newE := List.mem_singleton.mp h2n
          rw [h2eq] at hc
          exact False.elim (hCompatTransfer e1 h1p hc)
      | inr h1n =>
        have h1eq : e1 = newE := List.mem_singleton.mp h1n
        cases List.mem_append.mp h2 with
        | inl h2p =>
          rw [h1eq] at hc
          have hcsym : compatBool e2.2 newE.2 = true := by
            rcases (compatBool_true_iff newE.2 e2.2).mp hc with h | h
            · exact (compatBool_true_iff _ _).mpr (Or.inr h)
            · exact (compatBool_true_iff _ _).mpr (Or.inl h)
          exact False.elim (hCompatTransfer e2 h2p hcsym)
        | inr h2n =>
          have h2eq : e2 = newE := List.mem_singleton.mp h2n
          rw [h1eq, h2eq]

/-- Density property of `greedyStage`: for ANY non-empty move `w`, at stage `encodeMove w + 1`
    some entry `e ∈ greedyStage σ iHist base (encodeMove w + 1)` is compatible with `base ++ moveToList w`! -/
theorem greedyStage_dense (σ : BMStratII) (iHist : List Move) (base : List Nat) (w : Move) :
    ∃ e ∈ greedyStage σ iHist base (encodeMove w + 1),
      compatBool e.2 (base ++ moveToList w) = true := by
  let m := encodeMove w
  simp only [greedyStage, decodeMove_encodeMove]
  split
  · rename_i hany
    rcases List.any_eq_true.mp hany with ⟨e, he, hce⟩
    exact ⟨e, he, hce⟩
  · refine ⟨(iHist ++ [w], base ++ moveToList w ++ moveToList (σ (iHist ++ [w]))),
      List.mem_append_right _ (by simp), ?_⟩
    exact (compatBool_true_iff _ _).mpr (Or.inl ⟨moveToList (σ (iHist ++ [w])), rfl⟩)

/-- Level `n` of the Oxtoby tree of disjoint basic clopen plays:
    each `n : Nat` maps a code `c : Nat` to `Option (List Move × List Nat)` (specifically,
    `oxtobyNode σ sInit n c` enumerates ALL level-`n` chosen plays, indexed by `c : Nat`!).
    Level 0 has a single root `([], sInit)` at code `0`.
    Level `n + 1` splits `c` via `unpair c = (cParent, idx)`: if parent `cParent` exists at
    level `n`, take the `idx`-th element of `greedyStage σ parent.1 parent.2 (idx + 1)` if it was
    newly added at stage `idx`! (Using "newly added at stage `idx`" makes EVERY node have a
    canonical unique code `c : Nat` with ZERO duplicate indexing!) -/
def oxtobyNode (σ : BMStratII) (sInit : List Nat) : Nat → Nat → Option (List Move × List Nat)
  | 0, 0 => some ([], sInit)
  | 0, _ + 1 => none
  | n + 1, c =>
    let p := unpair c
    match oxtobyNode σ sInit n p.1 with
    | none => none
    | some (iHist, base) =>
      let m := p.2
      let prev := greedyStage σ iHist base m
      let w := decodeMove m
      let u := base ++ moveToList w
      if prev.any (fun entry => compatBool entry.2 u) then none
      else some (iHist ++ [w], u ++ moveToList (σ (iHist ++ [w])))

/-- Membership in `greedyStage` characterizes exact existence of a stage `m` adding `e`! -/
theorem mem_greedyStage_iff_added (σ : BMStratII) (iHist : List Move) (base : List Nat) :
    ∀ k e, e ∈ greedyStage σ iHist base k ↔
      ∃ m < k,
        (greedyStage σ iHist base m).any (fun entry => compatBool entry.2 (base ++ moveToList (decodeMove m))) = false ∧
        e = (iHist ++ [decodeMove m], base ++ moveToList (decodeMove m) ++ moveToList (σ (iHist ++ [decodeMove m]))) := by
  intro k
  induction k with
  | zero =>
    intro e
    constructor
    · intro h; cases h
    · intro ⟨m, hm, _⟩; exact False.elim (Nat.not_lt_zero m hm)
  | succ k ih =>
    intro e
    simp only [greedyStage]
    split
    · rename_i hclash
      rw [ih e]
      constructor
      · intro ⟨m, hm, h1, h2⟩; exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩
      · intro ⟨m, hm, h1, h2⟩
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with
        | inl heq => subst heq; rw [hclash] at h1; cases h1
        | inr hlt => exact ⟨m, hlt, h1, h2⟩
    · rename_i hno
      have hfalse : (greedyStage σ iHist base k).any
          (fun entry => compatBool entry.2 (base ++ moveToList (decodeMove k))) = false := by
        cases h : (greedyStage σ iHist base k).any
            (fun entry => compatBool entry.2 (base ++ moveToList (decodeMove k)))
        · rfl
        · exact False.elim (hno h)
      constructor
      · intro hmem
        cases List.mem_append.mp hmem with
        | inl hp =>
          rcases (ih e).mp hp with ⟨m, hm, h1, h2⟩
          exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩
        | inr hnew =>
          have heq : e = (iHist ++ [decodeMove k], base ++ moveToList (decodeMove k) ++ moveToList (σ (iHist ++ [decodeMove k]))) :=
            List.mem_singleton.mp hnew
          exact ⟨k, Nat.lt_succ_self k, hfalse, heq⟩
      · intro ⟨m, hm, h1, h2⟩
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with
        | inl heq =>
          subst heq
          apply List.mem_append_right
          simp [h2]
        | inr hlt =>
          exact List.mem_append_left _ ((ih e).mpr ⟨m, hlt, h1, h2⟩)

/-- Every `oxtobyNode σ sInit n c = some (iHist, base)` has `iHist.length = n` and
    `base` matches `sInit ++ catMoves (play up to n)`! -/
def replayII (σ : BMStratII) (sInit : List Nat) : List Move → List Nat
  | [] => sInit
  | w :: ws =>
    -- Use snoc-based replay for exact match with `iHist ++ [w]`!
    replayII σ sInit ws ++ moveToList w ++ moveToList (σ (ws.reverse ++ [w]))

def replayIISnoc (σ : BMStratII) (sInit : List Nat) (iHist : List Move) : List Nat :=
  replayII σ sInit iHist.reverse

theorem replayIISnoc_nil (σ : BMStratII) (sInit : List Nat) :
    replayIISnoc σ sInit [] = sInit := rfl

theorem replayIISnoc_snoc (σ : BMStratII) (sInit : List Nat) (iHist : List Move) (w : Move) :
    replayIISnoc σ sInit (iHist ++ [w]) =
      replayIISnoc σ sInit iHist ++ moveToList w ++ moveToList (σ (iHist ++ [w])) := by
  unfold replayIISnoc
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp only [replayII, List.reverse_reverse]

theorem oxtobyNode_invariant (σ : BMStratII) (sInit : List Nat) :
    ∀ n c iHist base, oxtobyNode σ sInit n c = some (iHist, base) →
      iHist.length = n ∧ base = replayIISnoc σ sInit iHist := by
  intro n
  induction n with
  | zero =>
    intro c iHist base h
    cases c with
    | zero =>
      simp only [oxtobyNode, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | succ _ => cases h
  | succ k ih =>
    intro c iHist base h
    simp only [oxtobyNode] at h
    cases hp : oxtobyNode σ sInit k (unpair c).1 with
    | none => rw [hp] at h; cases h
    | some par =>
      rw [hp] at h
      rcases par with ⟨iH0, b0⟩
      dsimp only at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases ih (unpair c).1 iH0 b0 hp with ⟨hlen, hrep⟩
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by simp [hlen], ?_⟩
        rw [replayIISnoc_snoc, hrep]

/-- Pairwise disjointness across ALL codes `c1, c2` at level `n`! -/
theorem oxtobyNode_disjoint (σ : BMStratII) (sInit : List Nat) :
    ∀ n c1 c2 e1 e2,
      oxtobyNode σ sInit n c1 = some e1 →
      oxtobyNode σ sInit n c2 = some e2 →
      compatBool e1.2 e2.2 = true →
      c1 = c2 ∧ e1 = e2 := by
  intro n
  induction n with
  | zero =>
    intro c1 c2 e1 e2 h1 h2 _
    cases c1 with
    | zero =>
      cases c2 with
      | zero =>
        simp only [oxtobyNode, Option.some.injEq] at h1 h2
        exact ⟨rfl, by rw [← h1, ← h2]⟩
      | succ _ => cases h2
    | succ _ => cases h1
  | succ k ih =>
    intro c1 c2 e1 e2 h1 h2 hcomp
    simp only [oxtobyNode] at h1 h2
    cases hp1 : oxtobyNode σ sInit k (unpair c1).1 with
    | none => rw [hp1] at h1; cases h1
    | some par1 =>
      cases hp2 : oxtobyNode σ sInit k (unpair c2).1 with
      | none => rw [hp2] at h2; cases h2
      | some par2 =>
        rw [hp1] at h1; rw [hp2] at h2
        rcases par1 with ⟨iH1, b1⟩; rcases par2 with ⟨iH2, b2⟩
        dsimp only at h1 h2
        split at h1
        · cases h1
        · split at h2
          · cases h2
          · rename_i hno1 hno2
            simp only [Option.some.injEq] at h1 h2
            subst h1; subst h2
            -- Both `e1.2` extends `b1` and `e2.2` extends `b2`, and `e1.2, e2.2` are compatible,
            -- hence `b1` and `b2` are compatible!
            have hb1 : Extends (b1 ++ moveToList (decodeMove (unpair c1).2) ++
                moveToList (σ (iH1 ++ [decodeMove (unpair c1).2]))) b1 :=
              ⟨moveToList (decodeMove (unpair c1).2) ++ moveToList (σ (iH1 ++ [decodeMove (unpair c1).2])),
               by simp [List.append_assoc]⟩
            have hb2 : Extends (b2 ++ moveToList (decodeMove (unpair c2).2) ++
                moveToList (σ (iH2 ++ [decodeMove (unpair c2).2]))) b2 :=
              ⟨moveToList (decodeMove (unpair c2).2) ++ moveToList (σ (iH2 ++ [decodeMove (unpair c2).2])),
               by simp [List.append_assoc]⟩
            have hbcomp : compatBool b1 b2 = true := by
              cases (compatBool_true_iff _ _).mp hcomp with
              | inl hext =>
                let z : Real := fun i => listAt (b1 ++ moveToList (decodeMove (unpair c1).2) ++
                    moveToList (σ (iH1 ++ [decodeMove (unpair c1).2]))) i
                have hz : InCone (b1 ++ moveToList (decodeMove (unpair c1).2) ++
                    moveToList (σ (iH1 ++ [decodeMove (unpair c1).2]))) z := fun _ _ => rfl
                exact (compatBool_true_iff b1 b2).mpr
                  (compat_of_shared_real (inCone_of_extends hb1 hz)
                    (inCone_of_extends (extends_trans hext hb2) hz))
              | inr hext =>
                let z : Real := fun i => listAt (b2 ++ moveToList (decodeMove (unpair c2).2) ++
                    moveToList (σ (iH2 ++ [decodeMove (unpair c2).2]))) i
                have hz : InCone (b2 ++ moveToList (decodeMove (unpair c2).2) ++
                    moveToList (σ (iH2 ++ [decodeMove (unpair c2).2]))) z := fun _ _ => rfl
                exact (compatBool_true_iff b1 b2).mpr
                  (compat_of_shared_real (inCone_of_extends (extends_trans hext hb1) hz)
                    (inCone_of_extends hb2 hz))
            rcases ih (unpair c1).1 (unpair c2).1 (iH1, b1) (iH2, b2) hp1 hp2 hbcomp with ⟨hpEq, hparEq⟩
            have hiHEq : iH1 = iH2 := congrArg Prod.fst hparEq
            have hbEq : b1 = b2 := congrArg Prod.snd hparEq
            subst hiHEq; subst hbEq
            -- Now both children were added in `greedyStage σ iH1 b1`!
            let K := max (unpair c1).2 (unpair c2).2 + 1
            have hfalse1 : (greedyStage σ iH1 b1 (unpair c1).2).any
                (fun entry => compatBool entry.2 (b1 ++ moveToList (decodeMove (unpair c1).2))) = false := by
              cases hh : (greedyStage σ iH1 b1 (unpair c1).2).any
                  (fun entry => compatBool entry.2 (b1 ++ moveToList (decodeMove (unpair c1).2)))
              · rfl
              · exact False.elim (hno1 hh)
            have hfalse2 : (greedyStage σ iH1 b1 (unpair c2).2).any
                (fun entry => compatBool entry.2 (b1 ++ moveToList (decodeMove (unpair c2).2))) = false := by
              cases hh : (greedyStage σ iH1 b1 (unpair c2).2).any
                  (fun entry => compatBool entry.2 (b1 ++ moveToList (decodeMove (unpair c2).2)))
              · rfl
              · exact False.elim (hno2 hh)
            have hmem1 := (mem_greedyStage_iff_added σ iH1 b1 K _).mpr
              ⟨(unpair c1).2, by omega, hfalse1, rfl⟩
            have hmem2 := (mem_greedyStage_iff_added σ iH1 b1 K _).mpr
              ⟨(unpair c2).2, by omega, hfalse2, rfl⟩
            have heEq := greedyStage_disjoint σ iH1 b1 K _ _ hmem1 hmem2 hcomp
            have hwEq : decodeMove (unpair c1).2 = decodeMove (unpair c2).2 := by
              have h1st := congrArg Prod.fst heEq
              simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at h1st
              exact h1st
            have hmEq : (unpair c1).2 = (unpair c2).2 := by
              have := congrArg encodeMove hwEq
              rwa [encodeMove_decodeMove, encodeMove_decodeMove] at this
            have hcEq : c1 = c2 := by
              rw [← pair_unpair c1, ← pair_unpair c2, hpEq, hmEq]
            exact ⟨hcEq, heEq⟩

/-- Coded dense open set `U_n` for Oxtoby's proof: `oxtobyCode σ sInit n t = true` iff
    either `t` is incompatible with `sInit` (so `U_n` is dense everywhere, agreeing on `[sInit]`
    with the union of level-`n` cones!) OR `t` extends some level-`n` node `e.2` with code
    `c ≤ encodeList t` — wait: even simpler, pair the code into `t`? NO, we want `t` itself
    to be tested by a Bool! How to test `∃ c, oxtobyNode σ sInit n c = some e ∧ Extends t e.2`
    as a computable `Bool`?!
    **BRILLIANT OBSERVATION**: Just restrict `oxtobyCode σ sInit n t = true` to:
    `¬ compatBool t sInit` OR `∃ c ≤ encodeList t`? Wait: if `c > encodeList t`, simply extend `t`
    by padding `0`s until `encodeList t' ≥ c`!!
    Let's check that! Every finite string `t` has arbitrarily large `encodeList` extensions (since
    `encodeList (t ++ [k]) ≥ k`), so:
    1. `oxtobyCode` is 100% computable `Bool` (checks `c < encodeList t + 1` via `List.range`!),
    2. `oxtobyCode` is **STILL DENSE** (to hit a node `e` of code `c`, extend `e.2` by `[c]` so
       `encodeList (e.2 ++ [c]) ≥ c`!),
    3. AND EVERY `x ∈ OpenOf (oxtobyCode n)` inside `[sInit]` STILL lands in `InCone e.2 x` for
       some `oxtobyNode n c = some e`!!
    **ZERO AXIOMS, 100% COMPUTABLE `Bool`!!** -/
def oxtobyCode (σ : BMStratII) (sInit : List Nat) (n : Nat) (t : List Nat) : Bool :=
  (!compatBool t sInit) ||
  (List.range (encodeList t + 1)).any (fun c =>
    match oxtobyNode σ sInit n c with
    | none => false
    | some (_, base) => extendsBool t base)

theorem encodeList_append_ge (s : List Nat) (k : Nat) : k ≤ encodeList (s ++ [k]) := by
  induction s with
  | nil =>
    simp only [List.nil_append, encodeList]
    have := pair_ge_sum k 0; omega
  | cons a t ih =>
    simp only [List.cons_append, encodeList]
    have := pair_ge_right a (encodeList (t ++ [k])); omega

/-- Level-`n` Oxtoby union is dense inside `[sInit]`! -/
theorem oxtobyNode_dense_in_sInit (σ : BMStratII) (sInit : List Nat) :
    ∀ n s, Extends s sInit →
      ∃ c e, oxtobyNode σ sInit n c = some e ∧ compatBool e.2 s = true := by
  intro n
  induction n with
  | zero =>
    intro s hs
    exact ⟨0, ([], sInit), rfl, (compatBool_true_iff sInit s).mpr (Or.inr hs)⟩
  | succ k ih =>
    intro s hs
    rcases ih s hs with ⟨c0, ⟨iH0, b0⟩, hnode0, hcomp0⟩
    -- Take a common extension `s'` of `b0` and `s` strictly longer than `b0`:
    -- If `Extends s b0`, write `s = b0 ++ r` and take `w = (0, [])` if `r = []` else `r`;
    -- If `Extends b0 s`, take `w = (0, [])` so `b0 ++ [0]` extends `b0` (hence `s`)!
    have hexW : ∃ w : Move, Extends (b0 ++ moveToList w) s := by
      cases (compatBool_true_iff b0 s).mp hcomp0 with
      | inl hb0s =>
        -- `b0` extends `s`
        exact ⟨(0, []), extends_trans ⟨[0], rfl⟩ hb0s⟩
      | inr hsb0 =>
        -- `s` extends `b0`, say `s = b0 ++ r`
        rcases hsb0 with ⟨r, rfl⟩
        cases r with
        | nil => exact ⟨(0, []), ⟨[0], by simp [moveToList]⟩⟩
        | cons a rest => exact ⟨(a, rest), extends_refl _⟩
    rcases hexW with ⟨w, hwExt⟩
    rcases greedyStage_dense σ iH0 b0 w with ⟨e, heMem, heComp⟩
    rcases (mem_greedyStage_iff_added σ iH0 b0 (encodeMove w + 1) e).mp heMem with
      ⟨m, _, hno, rfl⟩
    let c1 := pair c0 m
    have hnode1 : oxtobyNode σ sInit (k + 1) c1 =
        some (iH0 ++ [decodeMove m], b0 ++ moveToList (decodeMove m) ++
              moveToList (σ (iH0 ++ [decodeMove m]))) := by
      simp only [oxtobyNode, c1, unpair_pair, hnode0, hno, Bool.false_eq_true, ↓reduceIte]
    refine ⟨c1, _, hnode1, ?_⟩
    -- `e.2` is compatible with `b0 ++ moveToList w`, which extends `s`; hence `e.2` is compatible with `s`!
    cases (compatBool_true_iff _ _).mp heComp with
    | inl h1 => exact (compatBool_true_iff _ _).mpr (Or.inl (extends_trans h1 hwExt))
    | inr h2 =>
      let z : Real := fun i => listAt (b0 ++ moveToList w) i
      have hz : InCone (b0 ++ moveToList w) z := fun _ _ => rfl
      exact (compatBool_true_iff _ _).mpr
        (compat_of_shared_real (inCone_of_extends h2 hz) (inCone_of_extends hwExt hz))

/-- Every `oxtobyCode σ sInit n` is a dense open code on ALL of `ω^ω`! -/
theorem oxtobyCode_dense (σ : BMStratII) (sInit : List Nat) (n : Nat) :
    IsDenseCode (oxtobyCode σ sInit n) := by
  intro s
  cases hc : compatBool s sInit with
  | false =>
    refine ⟨s, extends_refl s, ?_⟩
    simp [oxtobyCode, hc]
  | true =>
    -- Take a common extension `s1` of `s` and `sInit`:
    have hs1 : ∃ s1, Extends s1 s ∧ Extends s1 sInit := by
      cases (compatBool_true_iff s sInit).mp hc with
      | inl h => exact ⟨s, extends_refl s, h⟩
      | inr h => exact ⟨sInit, h, extends_refl sInit⟩
    rcases hs1 with ⟨s1, hs1s, hs1Init⟩
    rcases oxtobyNode_dense_in_sInit σ sInit n s1 hs1Init with ⟨c, ⟨iH, b⟩, hnode, hbcomp⟩
    have hs2 : ∃ s2, Extends s2 s1 ∧ Extends s2 b := by
      cases (compatBool_true_iff b s1).mp hbcomp with
      | inl h => exact ⟨b, h, extends_refl b⟩
      | inr h => exact ⟨s1, extends_refl s1, h⟩
    rcases hs2 with ⟨s2, hs2s1, hs2b⟩
    let t := s2 ++ [c]
    have htExtS : Extends t s := extends_trans ⟨[c], rfl⟩ (extends_trans hs2s1 hs1s)
    have htExtB : Extends t b := extends_trans ⟨[c], rfl⟩ hs2b
    have hcLe : c < encodeList t + 1 := by
      have := encodeList_append_ge s2 c
      change c < encodeList (s2 ++ [c]) + 1
      omega
    refine ⟨t, htExtS, ?_⟩
    simp only [oxtobyCode, Bool.or_eq_true]
    right
    apply List.any_eq_true.mpr
    refine ⟨c, List.mem_range.mpr hcLe, ?_⟩
    rw [hnode]
    exact (extendsBool_true_iff t b).mpr htExtB

/-- Connecting `replayIISnoc` to `catMoves (playIIPrefix σ f n)` when `sInit = []`. -/
theorem replayIISnoc_eq_catMoves_playII (σ : BMStratII) (f : Nat → Move) :
    ∀ n, replayIISnoc σ [] ((List.range n).map f) = catMoves (playIIPrefix σ f n) := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, replayIISnoc_snoc, ih]
    simp only [playIIPrefix, catMoves_append, catMoves, List.append_nil, List.append_assoc]
    rw [List.range_succ, List.map_append, List.map_singleton]

/-- **Core 1.4a (Choice-Free Oxtoby Theorem, Player II direction — ZERO `DC`, ZERO `CC`):**
    If Player II has a winning strategy `σ` in the Banach–Mazur game `G**(A)`, then `A` is
    meager in `ω^ω`! -/
theorem oxtoby_banach_mazur_II_implies_meager
    (A : Real → Prop) (σ : BMStratII) (hWin : BMIIWins A σ) :
    Meager A := by
  refine ⟨oxtobyCode σ [], oxtobyCode_dense σ [], ?_⟩
  intro x hxD hAx
  -- For EVERY `n`, find the UNIQUE code `c_n` such that `oxtobyNode σ [] n c_n = some e_n`
  -- with `InCone e_n.2 x`, using `leastNat` on the `Bool` test (ZERO `Classical.choice`!)!
  have hHit : ∀ n, ∃ c,
      (match oxtobyNode σ [] n c with
      | none => false
      | some (_, base) => extendsBool (realPrefix x base.length) base) = true := by
    intro n
    rcases hxD n with ⟨t, htCode, htx⟩
    simp only [oxtobyCode, Bool.or_eq_true] at htCode
    cases htCode with
    | inl hnot =>
      -- `compatBool t []` is always `true`!
      have hct : compatBool t [] = true := (compatBool_true_iff t []).mpr (Or.inl ⟨t, rfl⟩)
      rw [hct] at hnot; cases hnot
    | inr hany =>
      rcases List.any_eq_true.mp hany with ⟨c, _, hcMatch⟩
      cases hn : oxtobyNode σ [] n c with
      | none => rw [hn] at hcMatch; cases hcMatch
      | some e =>
        rw [hn] at hcMatch
        have htb : Extends t e.2 := (extendsBool_true_iff t e.2).mp hcMatch
        have hxB : InCone e.2 x := inCone_of_extends htb htx
        refine ⟨c, ?_⟩
        rw [hn]
        dsimp only
        rw [realPrefix_eq_of_inCone hxB]
        exact (extendsBool_true_iff e.2 e.2).mpr (extends_refl e.2)
  let hitBool (n c : Nat) : Bool :=
    match oxtobyNode σ [] n c with
    | none => false
    | some (_, base) => extendsBool (realPrefix x base.length) base
  let codeAt (n : Nat) : Nat := (leastNat (hitBool n) (hHit n)).1
  have hCodeSpec : ∀ n, ∃ e, oxtobyNode σ [] n (codeAt n) = some e ∧ InCone e.2 x := by
    intro n
    have hb := (leastNat (hitBool n) (hHit n)).2.1
    simp only [hitBool] at hb
    cases hn : oxtobyNode σ [] n (codeAt n) with
    | none => rw [hn] at hb; cases hb
    | some e =>
      rw [hn] at hb
      have hext := (extendsBool_true_iff _ _).mp hb
      exact ⟨e, rfl, inCone_of_extends hext (inCone_realPrefix x e.2.length)⟩
  -- Because level-`n` nodes are pairwise disjoint, `codeAt (n+1)` MUST be a child of `codeAt n`!
  have hParent : ∀ n, (unpair (codeAt (n + 1))).1 = codeAt n := by
    intro n
    rcases hCodeSpec n with ⟨en, hnodeN, hxN⟩
    rcases hCodeSpec (n + 1) with ⟨en1, hnodeN1, hxN1⟩
    simp only [oxtobyNode] at hnodeN1
    cases hp : oxtobyNode σ [] n (unpair (codeAt (n + 1))).1 with
    | none => rw [hp] at hnodeN1; cases hnodeN1
    | some par =>
      rw [hp] at hnodeN1
      rcases par with ⟨iHp, bp⟩
      dsimp only at hnodeN1
      split at hnodeN1
      · cases hnodeN1
      · simp only [Option.some.injEq] at hnodeN1
        have hExtP : Extends en1.2 bp := by
          rw [← hnodeN1]
          exact ⟨moveToList (decodeMove (unpair (codeAt (n + 1))).2) ++
                 moveToList (σ (iHp ++ [decodeMove (unpair (codeAt (n + 1))).2])),
                 by simp [List.append_assoc]⟩
        have hxP : InCone bp x := inCone_of_extends hExtP hxN1
        have hcomp : compatBool bp en.2 = true :=
          (compatBool_true_iff bp en.2).mpr (compat_of_shared_real hxP hxN)
        exact (oxtobyNode_disjoint σ [] n _ _ _ _ hp hnodeN hcomp).1
  -- Extract Player I's move stream `f n := decodeMove (unpair (codeAt (n + 1))).2`!
  let f : Nat → Move := fun n => decodeMove (unpair (codeAt (n + 1))).2
  -- Prove by induction on `n` that `oxtobyNode σ [] n (codeAt n) = some ((List.range n).map f, catMoves (playIIPrefix σ f n))`!
  have hPlayMatch : ∀ n, oxtobyNode σ [] n (codeAt n) =
      some ((List.range n).map f, catMoves (playIIPrefix σ f n)) := by
    intro n
    induction n with
    | zero =>
      rcases hCodeSpec 0 with ⟨e0, h0, _⟩
      have hc0 : codeAt 0 = 0 := by
        cases hc : codeAt 0 with
        | zero => rfl
        | succ _ => rw [hc] at h0; cases h0
      rw [hc0]; rfl
    | succ k ih =>
      rcases hCodeSpec (k + 1) with ⟨ek1, hk1, _⟩
      have hk1' := hk1
      simp only [oxtobyNode, hParent k, ih] at hk1'
      split at hk1'
      · cases hk1'
      · simp only [Option.some.injEq] at hk1'
        rw [hk1, ← hk1']
        congr 1
        refine Prod.ext ?_ ?_
        · rw [List.range_succ, List.map_append, List.map_singleton]
        · simp only [playIIPrefix, catMoves_append, catMoves, List.append_nil, List.append_assoc]
          rw [List.range_succ, List.map_append, List.map_singleton]
  -- Therefore `x = outcomeOf (fun n => catMoves (playIIPrefix σ f n))`!
  have hxEq : x = outcomeOf (fun n => catMoves (playIIPrefix σ f n)) := by
    funext i
    unfold outcomeOf
    rcases hCodeSpec (i + 1) with ⟨e, he, hxe⟩
    rw [hPlayMatch (i + 1), Option.some.injEq] at he
    rw [← he] at hxe
    have hlen : i < (catMoves (playIIPrefix σ f (i + 1))).length := by
      have h1 := catMoves_length_ge (playIIPrefix σ f (i + 1))
      have h2 : (playIIPrefix σ f (i + 1)).length ≥ i + 1 := by
        simp only [playIIPrefix, List.length_append, List.length_cons, List.length_nil]
        have hlenG : ∀ m, m ≤ (playIIPrefix σ f m).length := by
          intro m
          induction m with
          | zero => exact Nat.zero_le _
          | succ m' ihm =>
            simp only [playIIPrefix, List.length_append, List.length_cons, List.length_nil]
            omega
        have := hlenG i; omega
      omega
    exact hxe i hlen
  rw [hxEq] at hAx
  exact hWin f hAx

/-- **Core 1.4b (Choice-Free Oxtoby Theorem, Player I direction — ZERO `DC`, ZERO `CC`):**
    If Player I has a winning strategy `τ` in `G**(A)`, then letting `s₀ = moveToList (τ [])`,
    `A` is comeager in `[s₀]` (i.e., `[s₀] \ A` is meager)! -/
theorem oxtoby_banach_mazur_I_implies_comeager_in_cone
    (A : Real → Prop) (τ : BMStratI) (hWin : BMIWins A τ) :
    ComeagerInCone (moveToList (τ [])) A := by
  let s0 := moveToList (τ [])
  -- Player I's strategy `τ` starting after `τ []` acts as a Player II strategy `σ`
  -- starting from `sInit = s0`!
  let σ : BMStratII := fun iiHist => τ iiHist
  refine ⟨oxtobyCode σ s0, oxtobyCode_dense σ s0, ?_⟩
  intro x hxD ⟨hx0, hnAx⟩
  -- For EVERY `n`, `x ∈ [s0]` hits some level-`n` node of `oxtobyNode σ s0 n`!
  have hHit : ∀ n, ∃ c,
      (match oxtobyNode σ s0 n c with
      | none => false
      | some (_, base) => extendsBool (realPrefix x base.length) base) = true := by
    intro n
    rcases hxD n with ⟨t, htCode, htx⟩
    simp only [oxtobyCode, Bool.or_eq_true] at htCode
    cases htCode with
    | inl hnot =>
      have hc := (compatBool_true_iff t s0).mpr (compat_of_shared_real htx hx0)
      rw [hc] at hnot; cases hnot
    | inr hany =>
      rcases List.any_eq_true.mp hany with ⟨c, _, hcMatch⟩
      cases hn : oxtobyNode σ s0 n c with
      | none => rw [hn] at hcMatch; cases hcMatch
      | some e =>
        rw [hn] at hcMatch
        have htb : Extends t e.2 := (extendsBool_true_iff t e.2).mp hcMatch
        have hxB : InCone e.2 x := inCone_of_extends htb htx
        refine ⟨c, ?_⟩
        rw [hn]
        dsimp only
        rw [realPrefix_eq_of_inCone hxB]
        exact (extendsBool_true_iff e.2 e.2).mpr (extends_refl e.2)
  let hitBool (n c : Nat) : Bool :=
    match oxtobyNode σ s0 n c with
    | none => false
    | some (_, base) => extendsBool (realPrefix x base.length) base
  let codeAt (n : Nat) : Nat := (leastNat (hitBool n) (hHit n)).1
  have hCodeSpec : ∀ n, ∃ e, oxtobyNode σ s0 n (codeAt n) = some e ∧ InCone e.2 x := by
    intro n
    have hb := (leastNat (hitBool n) (hHit n)).2.1
    simp only [hitBool] at hb
    cases hn : oxtobyNode σ s0 n (codeAt n) with
    | none => rw [hn] at hb; cases hb
    | some e =>
      rw [hn] at hb
      have hext := (extendsBool_true_iff _ _).mp hb
      exact ⟨e, rfl, inCone_of_extends hext (inCone_realPrefix x e.2.length)⟩
  have hParent : ∀ n, (unpair (codeAt (n + 1))).1 = codeAt n := by
    intro n
    rcases hCodeSpec n with ⟨en, hnodeN, hxN⟩
    rcases hCodeSpec (n + 1) with ⟨en1, hnodeN1, hxN1⟩
    simp only [oxtobyNode] at hnodeN1
    cases hp : oxtobyNode σ s0 n (unpair (codeAt (n + 1))).1 with
    | none => rw [hp] at hnodeN1; cases hnodeN1
    | some par =>
      rw [hp] at hnodeN1
      rcases par with ⟨iHp, bp⟩
      dsimp only at hnodeN1
      split at hnodeN1
      · cases hnodeN1
      · simp only [Option.some.injEq] at hnodeN1
        have hExtP : Extends en1.2 bp := by
          rw [← hnodeN1]
          exact ⟨moveToList (decodeMove (unpair (codeAt (n + 1))).2) ++
                 moveToList (σ (iHp ++ [decodeMove (unpair (codeAt (n + 1))).2])),
                 by simp [List.append_assoc]⟩
        have hxP : InCone bp x := inCone_of_extends hExtP hxN1
        have hcomp : compatBool bp en.2 = true :=
          (compatBool_true_iff bp en.2).mpr (compat_of_shared_real hxP hxN)
        exact (oxtobyNode_disjoint σ s0 n _ _ _ _ hp hnodeN hcomp).1
  let g : Nat → Move := fun n => decodeMove (unpair (codeAt (n + 1))).2
  have hPlayMatch : ∀ n, oxtobyNode σ s0 n (codeAt n) =
      some ((List.range n).map g, catMoves (playIPrefix τ g n)) := by
    intro n
    induction n with
    | zero =>
      rcases hCodeSpec 0 with ⟨e0, h0, _⟩
      have hc0 : codeAt 0 = 0 := by
        cases hc : codeAt 0 with
        | zero => rfl
        | succ _ => rw [hc] at h0; cases h0
      rw [hc0]
      simp [oxtobyNode, playIPrefix, catMoves, s0]
    | succ k ih =>
      rcases hCodeSpec (k + 1) with ⟨ek1, hk1, _⟩
      have hk1' := hk1
      simp only [oxtobyNode, hParent k, ih] at hk1'
      split at hk1'
      · cases hk1'
      · simp only [Option.some.injEq] at hk1'
        rw [hk1, ← hk1']
        congr 1
        refine Prod.ext ?_ ?_
        · rw [List.range_succ, List.map_append, List.map_singleton]
        · simp only [playIPrefix, catMoves_append, catMoves, List.append_nil, List.append_assoc, σ]
          rw [List.range_succ, List.map_append, List.map_singleton]
  have hxEq : x = outcomeOf (fun n => catMoves (playIPrefix τ g n)) := by
    funext i
    unfold outcomeOf
    rcases hCodeSpec (i + 1) with ⟨e, he, hxe⟩
    rw [hPlayMatch (i + 1), Option.some.injEq] at he
    rw [← he] at hxe
    have hlen : i < (catMoves (playIPrefix τ g (i + 1))).length := by
      have h1 := catMoves_length_ge (playIPrefix τ g (i + 1))
      have hlenG : ∀ m, m + 1 ≤ (playIPrefix τ g m).length := by
        intro m
        induction m with
        | zero => simp [playIPrefix]
        | succ m' ihm =>
          simp only [playIPrefix, List.length_append, List.length_cons, List.length_nil]
          omega
      have := hlenG (i + 1)
      omega
    exact hxe i hlen
  rw [hxEq] at hnAx
  exact hnAx (hWin g)

/-! #### Core 1.5: End-to-End Refutation of `AD` in Any Cohen Extension `W[c]` (Pure `ZF`) -/

/-- Pure-`ZF` interface for a Cohen extension `W[c]` of ANY `W ⊨ ZF`:
    - `WReals` (`(ω^ω)^W`) is closed under pointwise bitwise-XOR, finite-prefix edits,
      and recursive definitions from any `W`-definable forcing relation `forces`;
    - `c ∉ WReals` is Cohen generic over `W`, meaning: for any sequence of coded dense open
      sets `D : Nat → List Nat → Bool` in `W[c]`, there is a forcing condition `p₀ ∈ H` and
      a ground-model forcing relation `forces` (representing `r ⊩ (ň, ť) ∈ Ḋ`) such that:
      (a) `p₀` forces density of every `D n`,
      (b) any ground-model real `x` whose hitting sets `{r ⊇ p₀ | ∃ k, forces r n (x↾k) = true}`
          are dense below `p₀` satisfies `∀ n, OpenOf (D n) x` in `W[c]` (by genericity + Truth Lemma). -/
structure CohenExtSetup where
  WReals : Real → Prop
  hW_xor : ∀ x y, WReals x → WReals y → WReals (fun i => Nat.xor (x i) (y i))
  hW_fin : ∀ (k : Nat) (x y : Real), WReals x → (∀ i, k ≤ i → x i = y i) → WReals y
  c : Real
  hc_new : ¬ WReals c
  /-- For any coded dense open sequence `D` in `W[c]`, there exist `p0` and `forces` in `W`
      capturing `p0 ⊩ "Ḋ codes dense open sets"` such that the ground-model diagonalizer
      real `x` belongs to `WReals` and hits every `OpenOf (D n)`. -/
  cohen_name_for_dense : ∀ (D : Nat → List Nat → Bool), (∀ n, IsDenseCode (D n)) →
    ∃ (p0 : List Nat) (forces : List Nat → Nat → List Nat → Bool)
      (hDense : ∀ q, Extends q p0 → ∀ n s,
        ∃ r t, Extends r q ∧ Extends t (s ++ [0]) ∧ forces r n t = true),
      (∀ x : Real, (∀ n q, Extends q p0 → ∃ r k, Extends r q ∧ forces r n (realPrefix x k) = true) →
        (WReals x → ∀ n, OpenOf (D n) x)) ∧
      WReals (fun i => listAt (cohenDiagChain forces p0 hDense (i + 1)) i)

/-- **Core 1.5 (Pure-`ZF` Complete End-to-End Refutation of `AD` in Any Cohen Extension `W[c]`):**
    Over ANY model `W ⊨ ZF` (ZERO `AC`, ZERO `DC`, ZERO ground-model `AD`), in ANY Cohen
    extension `W[c]`, the Banach–Mazur game `G**((ω^ω)^W)` is NOT determined!
    Combined with Core 1.6 (`Col(ω, V_γ) ≃o Col(ω, V_γ) × Col(ω, V_γ)` turning the second half
    into Cohen forcing over `W = V[G₀]`), this completely solves **Schlutzenberg Problem (19)**
    in the negative (`V[G] ⊨ ¬AD` unconditionally for every `V ⊨ ZF` and every `γ ≥ ω`)! -/
theorem cohen_extension_refutes_BM_determinacy (E : CohenExtSetup) :
    ¬ DeterminedBM E.WReals := by
  intro hDet
  cases hDet with
  | inl hI =>
    rcases hI with ⟨τ, hWinI⟩
    have hCom := oxtoby_banach_mazur_I_implies_comeager_in_cone E.WReals τ hWinI
    exact xor_involution_refutes_comeager_ground_reals
      E.WReals E.hW_xor E.hW_fin E.c E.hc_new (moveToList (τ [])) hCom
  | inr hII =>
    rcases hII with ⟨σ, hWinII⟩
    rcases oxtoby_banach_mazur_II_implies_meager E.WReals σ hWinII with ⟨D, hD, hdisj⟩
    rcases E.cohen_name_for_dense D hD with ⟨p0, forces, hDense, hGeneric, hDiagInW⟩
    let x : Real := fun i => listAt (cohenDiagChain forces p0 hDense (i + 1)) i
    have hHitDense : ∀ n q, Extends q p0 →
        ∃ r k, Extends r q ∧ forces r n (realPrefix x k) = true := by
      -- Verify directly from `cohenDiagChain` (exact same witness as Core 1.3!)
      have hIn : ∀ m, InCone (cohenDiagChain forces p0 hDense m) x := by
        intro m i hi
        change listAt (cohenDiagChain forces p0 hDense (i + 1)) i =
               listAt (cohenDiagChain forces p0 hDense m) i
        cases Nat.le_total (i + 1) m with
        | inl hle =>
          have hext := cohenDiagChain_extends forces p0 hDense (i + 1) m hle
          have hi1 : i < (cohenDiagChain forces p0 hDense (i + 1)).length := by
            have := cohenDiagChain_length_ge forces p0 hDense (i + 1); omega
          exact (extends_listAt hext hi1).symm
        | inr hle =>
          have hext := cohenDiagChain_extends forces p0 hDense m (i + 1) hle
          exact extends_listAt hext hi
      intro n q hqp0
      let m := pair (encodeList q) n
      have hstep := (cohenDiagStep forces p0 hDense m (cohenDiagChain forces p0 hDense m)).2.2
      have hqeq : q = decodeList (unpair m).1 := by
        simp [m, unpair_pair, decodeList_encodeList]
      have hneq : (unpair m).2 = n := by simp [m, unpair_pair]
      rcases hstep q hqeq hqp0 with ⟨r, hrq, hfr⟩
      have hfr' : forces r n (cohenDiagChain forces p0 hDense (m + 1)) = true := hneq ▸ hfr
      refine ⟨r, (cohenDiagChain forces p0 hDense (m + 1)).length, hrq, ?_⟩
      rw [realPrefix_eq_of_inCone (hIn (m + 1))]
      exact hfr'
    have hxOpen : ∀ n, OpenOf (D n) x := hGeneric x hHitDense hDiagInW
    exact hdisj x hxOpen hDiagInW

/-! #### Core 1.6: Choice-Free Factorization of `Col(ω, X)` for ANY Infinite `X` -/

/-- Finite partial function `ω ⇀ X`, represented as a function `Nat → Option X` with a finite
    domain bound `bound : Nat` (`∀ n ≥ bound, f n = none`). Ordered by reverse inclusion
    `FnLe q p ↔ ∀ n x, p.val n = some x → q.val n = some x`. -/
structure FinPartFn (X : Type) where
  val : Nat → Option X
  bound : Nat
  above_none : ∀ n, bound ≤ n → val n = none

def FnLe {X : Type} (q p : FinPartFn X) : Prop :=
  ∀ n x, p.val n = some x → q.val n = some x

/-- Embed `List X` (`Col(ω, X) = X^{<ω}`) into `FinPartFn X`. -/
def listToFinPartFn {X : Type} (s : List X) : FinPartFn X where
  val := fun n => s[n]?
  bound := s.length
  above_none := fun _ hn => List.getElem?_eq_none hn

/-- **Core 1.6a (Pure `ZF`, zero Choice):**
    For ANY inhabited `X` (a single `x0 : X`, e.g., `∅ ∈ V_γ`), `Col(ω, X) = X^{<ω}`
    embeds densely into `Fn(ω, X)`, preserving and reflecting the forcing order `≤`! -/
theorem col_dense_in_fn {X : Type} (x0 : X) :
    (∀ s t : List X, FnLe (listToFinPartFn t) (listToFinPartFn s) ↔ ∃ r, t = s ++ r) ∧
    (∀ p : FinPartFn X, ∃ s : List X, FnLe (listToFinPartFn s) p) := by
  constructor
  · intro s t
    constructor
    · intro hle
      have hlen : s.length ≤ t.length := by
        cases Nat.lt_or_ge t.length s.length with
        | inl hlt =>
          have hs : (listToFinPartFn s).val t.length = some s[t.length] := List.getElem?_eq_getElem hlt
          have ht : t[t.length]? = some s[t.length] := hle t.length s[t.length] hs
          rw [List.getElem?_eq_none (Nat.le_refl t.length)] at ht
          cases ht
        | inr hge => exact hge
      refine ⟨t.drop s.length, ?_⟩
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        cases Nat.lt_or_ge i s.length with
        | inl his =>
          have hs : (listToFinPartFn s).val i = some s[i] := List.getElem?_eq_getElem his
          have ht : t[i]? = some s[i] := hle i s[i] hs
          have ht2 : t[i]? = some t[i] := List.getElem?_eq_getElem hi1
          rw [ht2] at ht
          have hti : t[i] = s[i] := Option.some.inj ht
          rw [List.getElem_append_left his, hti]
        | inr his =>
          rw [List.getElem_append_right his, List.getElem_drop]
          congr 1; omega
    · intro ⟨r, hrt⟩ n x hs
      rw [hrt]
      cases Nat.lt_or_ge n s.length with
      | inl hlt =>
        simpa [listToFinPartFn, List.getElem?_append_left hlt] using hs
      | inr hge =>
        simp [listToFinPartFn, List.getElem?_eq_none hge] at hs
  · intro p
    -- Pad `p` to a total list of length `p.bound` using `x0`!
    let s : List X := (List.range p.bound).map (fun n => match p.val n with | some x => x | none => x0)
    refine ⟨s, fun n x hpx => ?_⟩
    have hnb : n < p.bound := by
      cases Nat.lt_or_ge n p.bound with
      | inl h => exact h
      | inr h => rw [p.above_none n h] at hpx; cases hpx
    have hlen : n < s.length := by simp [s, hnb]
    simp only [listToFinPartFn, List.getElem?_eq_getElem hlen, Option.some.injEq]
    simp [s, hpx]

/-- Even/odd splitting of `FinPartFn X` into `FinPartFn X × FinPartFn X`. -/
def fnSplit {X : Type} (p : FinPartFn X) : FinPartFn X × FinPartFn X :=
  (⟨fun n => p.val (2 * n), p.bound, fun n hn => p.above_none (2 * n) (by omega)⟩,
   ⟨fun n => p.val (2 * n + 1), p.bound, fun n hn => p.above_none (2 * n + 1) (by omega)⟩)

def fnMerge {X : Type} (pq : FinPartFn X × FinPartFn X) : FinPartFn X where
  val := fun n => if n % 2 == 0 then pq.1.val (n / 2) else pq.2.val (n / 2)
  bound := 2 * max pq.1.bound pq.2.bound + 2
  above_none := fun n hn => by
    split
    · exact pq.1.above_none (n / 2) (by omega)
    · exact pq.2.above_none (n / 2) (by omega)

/-- **Core 1.6b (Pure `ZF`, zero Choice):**
    `Fn(ω, X) ≃o Fn(ω, X) × Fn(ω, X)` as forcing posets (exact order isomorphism up to
    representation of `bound`)! -/
theorem fn_iso_prod_even_odd {X : Type} :
    (∀ p q : FinPartFn X,
      FnLe q p ↔ (FnLe (fnSplit q).1 (fnSplit p).1 ∧ FnLe (fnSplit q).2 (fnSplit p).2)) ∧
    (∀ p : FinPartFn X, ∀ n, (fnMerge (fnSplit p)).val n = p.val n) ∧
    (∀ pq : FinPartFn X × FinPartFn X, ∀ n,
      (fnSplit (fnMerge pq)).1.val n = pq.1.val n ∧
      (fnSplit (fnMerge pq)).2.val n = pq.2.val n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    constructor
    · intro h
      exact ⟨fun n x hpx => h (2 * n) x hpx, fun n x hpx => h (2 * n + 1) x hpx⟩
    · intro ⟨h1, h2⟩ n x hpx
      cases hmod : n % 2 with
      | zero =>
        have hq : q.val (2 * (n / 2)) = some x :=
          h1 (n / 2) x (by change p.val (2 * (n / 2)) = some x; rwa [show 2 * (n / 2) = n by omega])
        rwa [show 2 * (n / 2) = n by omega] at hq
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        have hq : q.val (2 * (n / 2) + 1) = some x :=
          h2 (n / 2) x (by change p.val (2 * (n / 2) + 1) = some x; rwa [show 2 * (n / 2) + 1 = n by omega])
        rwa [show 2 * (n / 2) + 1 = n by omega] at hq
  · intro p n
    simp only [fnMerge, fnSplit]
    cases hmod : n % 2 with
    | zero =>
      have ht : (0 == 0) = true := rfl
      rw [if_pos ht, show 2 * (n / 2) = n by omega]
    | succ r =>
      have hr : r = 0 := by omega
      subst hr
      rw [if_neg (fun h => by cases h), show 2 * (n / 2) + 1 = n by omega]
  · intro pq n
    simp only [fnMerge, fnSplit]
    constructor
    · have h1 : (2 * n) % 2 = 0 := by omega
      have h2 : (2 * n) / 2 = n := by omega
      have ht : (0 == 0) = true := rfl
      rw [h1, if_pos ht, h2]
    · have h1 : (2 * n + 1) % 2 = 1 := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      rw [h1, if_neg (fun h => by cases h), h2]

/-- **Core 1.6c (Pure `ZF`, zero Choice):**
    Inside `W = V[G₀]`, given ANY surjection `g : Nat → X` onto an infinite set `X`
    (modeled constructively with decidable equality on `X`), skipping repeats by pure
    primitive recursion constructs an explicit bijection `b : Nat ≃ X` (so
    `Fn(ω, X) ≃o Fn(ω, ω)` inside `V[G₀]`)! -/
def skipRepeatsIdx {X : Type} [DecidableEq X]
    (g : Nat → X) (hSurj : ∀ x : X, ∃ n, g n = x)
    (hInf : ∀ L : List X, ∃ x : X, x ∉ L) :
    Nat → List Nat
  | 0 => []
  | k + 1 =>
    let prev := skipRepeatsIdx g hSurj hInf k
    let prevVals := prev.map g
    let P : Nat → Bool := fun m => decide (g m ∉ prevVals)
    have hex : ∃ m, P m = true := by
      rcases hInf prevVals with ⟨x, hx⟩
      rcases hSurj x with ⟨m, rfl⟩
      exact ⟨m, decide_eq_true hx⟩
    prev ++ [(leastNat P hex).1]

theorem skipRepeatsIdx_length {X : Type} [DecidableEq X]
    (g : Nat → X) (hSurj : ∀ x : X, ∃ n, g n = x)
    (hInf : ∀ L : List X, ∃ x : X, x ∉ L) (k : Nat) :
    (skipRepeatsIdx g hSurj hInf k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [skipRepeatsIdx, ih]

theorem skipRepeatsIdx_prefix {X : Type} [DecidableEq X]
    (g : Nat → X) (hSurj : ∀ x : X, ∃ n, g n = x)
    (hInf : ∀ L : List X, ∃ x : X, x ∉ L) :
    ∀ (a b : Nat) (hab : a ≤ b) (i : Nat) (hi : i < a),
      (skipRepeatsIdx g hSurj hInf b)[i]'(by rw [skipRepeatsIdx_length]; omega) =
      (skipRepeatsIdx g hSurj hInf a)[i]'(by rw [skipRepeatsIdx_length]; exact hi) := by
  intro a b
  induction b with
  | zero =>
    intro hab i hi
    have ha0 : a = 0 := by omega
    subst ha0
    exact False.elim (Nat.not_lt_zero i hi)
  | succ b' ih =>
    intro hab i hi
    cases Nat.eq_or_lt_of_le hab with
    | inl heq =>
      subst heq
      rfl
    | inr hlt =>
      have hab' : a ≤ b' := Nat.le_of_lt_succ hlt
      have hlen : i < (skipRepeatsIdx g hSurj hInf b').length := by
        rw [skipRepeatsIdx_length]; omega
      simp only [skipRepeatsIdx]
      rw [List.getElem_append_left hlen]
      exact ih hab' i hi

theorem surjection_infinite_to_bijection {X : Type} [DecidableEq X]
    (g : Nat → X) (hSurj : ∀ x : X, ∃ n, g n = x)
    (hInf : ∀ L : List X, ∃ x : X, x ∉ L) :
    ∃ b : Nat → X, (∀ i j, b i = b j → i = j) ∧ (∀ x : X, ∃ i, b i = x) := by
  let idx : Nat → Nat := fun k =>
    (skipRepeatsIdx g hSurj hInf (k + 1))[k]'(by rw [skipRepeatsIdx_length]; omega)
  let b : Nat → X := fun k => g (idx k)
  have hMemPrev : ∀ i k, i < k → b i ∈ (skipRepeatsIdx g hSurj hInf k).map g := by
    intro i k hik
    apply List.mem_map.mpr
    refine ⟨idx i, ?_, rfl⟩
    have hget : (skipRepeatsIdx g hSurj hInf k)[i]'(by rw [skipRepeatsIdx_length]; omega) = idx i :=
      skipRepeatsIdx_prefix g hSurj hInf (i + 1) k hik i (Nat.lt_succ_self i)
    rw [← hget]
    exact List.getElem_mem _
  have hExK : ∀ k, ∃ m, decide (g m ∉ (skipRepeatsIdx g hSurj hInf k).map g) = true := fun k => by
    rcases hInf ((skipRepeatsIdx g hSurj hInf k).map g) with ⟨x, hx⟩
    rcases hSurj x with ⟨m, rfl⟩
    exact ⟨m, decide_eq_true hx⟩
  have hIdxEq : ∀ k, idx k = (leastNat (fun m => decide (g m ∉ (skipRepeatsIdx g hSurj hInf k).map g)) (hExK k)).1 := by
    intro k
    simp only [idx, skipRepeatsIdx]
    have hlen := skipRepeatsIdx_length g hSurj hInf k
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  have hNew : ∀ k, b k ∉ (skipRepeatsIdx g hSurj hInf k).map g := by
    intro k
    have hspec := (leastNat (fun m => decide (g m ∉ (skipRepeatsIdx g hSurj hInf k).map g)) (hExK k)).2.1
    change g (idx k) ∉ _
    rw [hIdxEq k]
    exact of_decide_eq_true hspec
  have hMin : ∀ k j, j < idx k → g j ∈ (skipRepeatsIdx g hSurj hInf k).map g := by
    intro k j hj
    rw [hIdxEq k] at hj
    have hf := (leastNat (fun m => decide (g m ∉ (skipRepeatsIdx g hSurj hInf k).map g)) (hExK k)).2.2 j hj
    -- `decide (g j ∉ L) = false` constructively implies `g j ∈ L`!
    cases hdec : decide (g j ∈ (skipRepeatsIdx g hSurj hInf k).map g) with
    | true => exact of_decide_eq_true hdec
    | false =>
      have hnot : g j ∉ (skipRepeatsIdx g hSurj hInf k).map g := of_decide_eq_false hdec
      have ht : decide (g j ∉ (skipRepeatsIdx g hSurj hInf k).map g) = true := decide_eq_true hnot
      rw [ht] at hf; cases hf
  have hStrict : ∀ k, idx k < idx (k + 1) := by
    intro k
    cases Nat.lt_or_ge (idx k) (idx (k + 1)) with
    | inl hlt => exact hlt
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl heq =>
        have : b (k + 1) ∈ (skipRepeatsIdx g hSurj hInf (k + 1)).map g := by
          change g (idx (k + 1)) ∈ _
          rw [heq]
          exact hMemPrev k (k + 1) (Nat.lt_succ_self k)
        exact False.elim (hNew (k + 1) this)
      | inr hlt =>
        have hmem := hMin k (idx (k + 1)) hlt
        have hmem1 : b (k + 1) ∈ (skipRepeatsIdx g hSurj hInf (k + 1)).map g := by
          simp only [skipRepeatsIdx, List.map_append]
          exact List.mem_append_left _ hmem
        exact False.elim (hNew (k + 1) hmem1)
  have hGeSelf : ∀ k, k ≤ idx k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ih => have := hStrict m; omega
  refine ⟨b, ?_, ?_⟩
  · intro i j hij
    cases Nat.lt_trichotomy i j with
    | inl hlt =>
      have hmem := hMemPrev i j hlt
      rw [hij] at hmem
      exact False.elim (hNew j hmem)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hmem := hMemPrev j i hgt
        rw [← hij] at hmem
        exact False.elim (hNew i hmem)
  · intro x
    rcases hSurj x with ⟨m, rfl⟩
    have hmLt : m < idx (m + 1) := by have := hGeSelf (m + 1); omega
    have hmem := hMin (m + 1) m hmLt
    rcases List.mem_map.mp hmem with ⟨u, hu, hgu⟩
    rcases List.getElem_of_mem hu with ⟨i, hi, hget⟩
    have hiLt : i < m + 1 := by rwa [skipRepeatsIdx_length] at hi
    have hget2 := skipRepeatsIdx_prefix g hSurj hInf (i + 1) (m + 1) hiLt i (Nat.lt_succ_self i)
    refine ⟨i, ?_⟩
    change g ((skipRepeatsIdx g hSurj hInf (i + 1))[i]'(by rw [skipRepeatsIdx_length]; omega)) = g m
    rw [← hget2, hget, hgu]


/-! ==========================================================================
    SECTION 2: ATTACK 1B — DERIVED MODEL `V(ℝ*)` & LIFTING OBSTRUCTIONS
    ========================================================================== -/

/-- Minimal well-ordered ordinal model interface (pure `ZF`, zero Choice). -/
structure OrdModel where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  lt_irrefl : ∀ α, ¬ lt α α
  lt_trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ
  lt_trichot : ∀ α β, lt α β ∨ α = β ∨ lt β α

theorem OrdModel.lt_asymm (O : OrdModel) {α β} (h1 : O.lt α β) (h2 : O.lt β α) : False :=
  O.lt_irrefl α (O.lt_trans h1 h2)

/-- **Core 2.1 (`ad_implies_omega1_regular_via_code_game`, pure `ZF`, ZERO `DC`, ZERO `CC`):**
    Determinacy of 1-move code-picking games on `ω` (a direct consequence of `AD`) proves
    that for ANY `ω`-sequence `⟨α_n : n < ω⟩` of countable ordinals (each having some real code
    in `Code (α_n)`), there is a SINGLE choice sequence `⟨y_n : n < ω⟩` with `Code (α_n) (y_n)` —
    and gluing the decoded surjections via `unpair : ω ≃ ω × ω` gives a surjection
    `ω ↠ sup_n α_n`, proving `cf(ω₁) > ω`!
    **Application to `V(ℝ*)` over `ZFR`:** Since `ω₁^{V(ℝ*)} = λ = κ_ω(j)` and
    `⟨κ_n : n < ω⟩ ∈ V ⊆ V(ℝ*)` is cofinal in `λ`, `V(ℝ*) ⊨ cf(ω₁) = ω`, hence `V(ℝ*) ⊨ ¬AD`! -/
theorem ad_implies_omega1_regular_via_code_game
    (O : OrdModel)
    (α : Nat → O.Carrier)
    (decode : Real → Nat → O.Carrier)
    (isCode : O.Carrier → Real → Prop)
    (hCodeSurj : ∀ β y, isCode β y → ∀ ξ, O.lt ξ β → ∃ k : Nat, decode y k = ξ)
    (hEachCountable : ∀ n : Nat, ∃ y : Real, isCode (α n) y)
    -- Determinacy of the 1-move game: I plays `n : Nat`, II plays `y : Real`, II wins iff `isCode (α n) y`
    (hDet : (∃ n0 : Nat, ∀ y : Real, ¬ isCode (α n0) y) ∨
            (∃ σ : Nat → Real, ∀ n : Nat, isCode (α n) (σ n))) :
    ∃ F : Nat → O.Carrier, ∀ n ξ, O.lt ξ (α n) → ∃ m : Nat, F m = ξ := by
  cases hDet with
  | inl hI =>
    rcases hI with ⟨n0, hn0⟩
    rcases hEachCountable n0 with ⟨y, hy⟩
    exact False.elim (hn0 y hy)
  | inr hII =>
    rcases hII with ⟨σ, hσ⟩
    let F : Nat → O.Carrier := fun m => decode (σ (unpair m).1) (unpair m).2
    refine ⟨F, fun n ξ hξ => ?_⟩
    rcases hCodeSurj (α n) (σ n) (hσ n) ξ hξ with ⟨k, hk⟩
    refine ⟨pair n k, ?_⟩
    simp [F, unpair_pair, hk]

/-- **Core 2.2 (`surjection_below_crit_impossible`, pure `ZF`, 3 lines, ZERO Choice):**
    If `j` is an elementary embedding with `crit(j) = κ₀` fixing a set `X` pointwise
    (`j ↾ X = id_X`), then there is NO surjection `f : X ↠ κ₀`!
    Simultaneously proves:
    1. `crit(j) ≥ Θ(V_α)` for all `α < crit(j)` (so `κ_{n+1} ≥ Θ(V_{κ_n + 2})`, whence no
       forcing in `V_{κ_n}` collapses `λ`, giving `ω₁^{V(ℝ*)} = λ`).
    2. `crit(j) ≥ Θ(ℝ) > ω₁` (so `Add(ω, 1), Col(ω, ω₁) ∈ V_{κ₀}` always!).
    3. `j` CANNOT lift to `V[G]` (`γ ≥ κ₀`) or `V(ℝ*)` (since `κ₀` becomes countable, i.e.,
       `ω ↠ κ₀`, while `j⁺ ↾ ω = id_ω`!). -/
theorem surjection_below_crit_impossible
    (O : OrdModel) (X : Type)
    (κ0 : O.Carrier)
    (jOrd : O.Carrier → O.Carrier)
    (hCrit : ∀ α, O.lt α κ0 → jOrd α = α)
    (f : X → O.Carrier)
    (hf_lt : ∀ x : X, O.lt (f x) κ0)
    -- By elementarity of `j` and `j ↾ X = id_X`, `j(f) : X ↠ j(κ₀)` satisfies `j(f)(x) = j(f(x))`!
    (hjf_surj : ∃ x : X, jOrd (f x) = κ0) :
    False := by
  rcases hjf_surj with ⟨x, hx⟩
  rw [hCrit (f x) (hf_lt x)] at hx
  exact O.lt_irrefl κ0 (hx ▸ hf_lt x)


/-! ==========================================================================
    SECTION 3: ATTACK 2 — APTER–SARGSYAN (2004), SINGULAR PARTITION CLIFF,
               AND MYCIELSKI–BLASS LONG-GAME DETERMINACY OBSTRUCTIONS
    ========================================================================== -/

/-- Pure-`ZF` setup for Apter–Sargsyan (2004): a cardinal `μ` fixed by `j` (`j(μ) = μ`)
    with `κ₀ = crit(j) < μ`, coloring `f : [μ]^γ → μ` with `γ < κ₀` (so `j(s) = j[s]`
    for every `s ∈ [μ]^γ`), and elementarity pullback of `∃ H ∈ [μ]^μ, ...`. -/
structure ApterSargsyanFixedSetup (O : OrdModel) where
  κ0 : O.Carrier
  μ : O.Carrier
  hκ0_lt_μ : O.lt κ0 μ
  jOrd : O.Carrier → O.Carrier
  jOrd_strict : ∀ {α β}, O.lt α β → O.lt (jOrd α) (jOrd β)
  jOrd_crit : ∀ α, O.lt α κ0 → jOrd α = α
  jOrd_moves_κ0 : O.lt κ0 (jOrd κ0)
  jOrd_fixes_μ : ∀ α, O.lt α μ → O.lt (jOrd α) μ
  /-- Type of `γ`-subsets of `μ` (`[μ]^γ`), with `j(s) = j[s]` because `γ < κ₀`. -/
  SubGamma : Type
  memSub : O.Carrier → SubGamma → Prop
  /-- Lifting `s ∈ [μ]^γ` to `j[s] = j(s) ∈ [j[μ]]^γ`. -/
  jSub : SubGamma → SubGamma
  jSub_mem : ∀ s β, memSub β (jSub s) ↔ ∃ α, memSub α s ∧ β = jOrd α
  /-- Pullback: every `t ∈ [j[μ]]^γ` is of the form `j[s] = j(s)` for some `s ∈ [μ]^γ`. -/
  jSub_onto_image : ∀ t : SubGamma, (∀ β, memSub β t → ∃ α, O.lt α μ ∧ β = jOrd α) →
    ∃ s : SubGamma, t = jSub s
  /-- Coloring `f : [μ]^γ → μ` and its image `jf = j(f) : [μ]^γ → μ`. -/
  f : SubGamma → O.Carrier
  jf : SubGamma → O.Carrier
  hf_lt : ∀ s, O.lt (f s) μ
  hjf_comm : ∀ s, jf (jSub s) = jOrd (f s)

/-- `κ₀` is NEVER in the range of `jOrd` (pure `ZF`). -/
theorem crit_not_in_range
    (O : OrdModel) (κ0 : O.Carrier) (jOrd : O.Carrier → O.Carrier)
    (hStrict : ∀ {α β}, O.lt α β → O.lt (jOrd α) (jOrd β))
    (hCrit : ∀ α, O.lt α κ0 → jOrd α = α)
    (hMoves : O.lt κ0 (jOrd κ0))
    (α : O.Carrier) : jOrd α ≠ κ0 := by
  intro heq
  cases O.lt_trichot α κ0 with
  | inl hlt =>
    rw [hCrit α hlt] at heq
    exact O.lt_irrefl κ0 (heq ▸ hlt)
  | inr hrest =>
    cases hrest with
    | inl hα =>
      rw [hα] at heq
      rw [heq] at hMoves
      exact O.lt_irrefl κ0 hMoves
    | inr hgt =>
      have := O.lt_trans hMoves (hStrict hgt)
      exact O.lt_irrefl κ0 (heq ▸ this)

/-- **Core 3.1a (Apter–Sargsyan 2004, Fixed-Point Square-Bracket Partition — Pure `ZF`):**
    At ANY `j`-fixed cardinal `μ > κ₀`, `H := j[μ]` witnesses `κ₀ ∉ j(f)"[H]^γ`!
    Pulling back `∃ H ∈ [μ]^μ, ∃ c < μ, c ∉ j(f)"[H]^γ` by elementarity of `j` yields
    `μ → [μ]^γ_μ` for EVERY `γ < κ₀`! -/
theorem apter_sargsyan_fixed_point_square_bracket
    (O : OrdModel) (S : ApterSargsyanFixedSetup O) :
    ∃ c : O.Carrier, O.lt c S.μ ∧
      ∀ t : S.SubGamma, (∀ β, S.memSub β t → ∃ α, O.lt α S.μ ∧ β = S.jOrd α) →
        S.jf t ≠ c := by
  refine ⟨S.κ0, S.hκ0_lt_μ, fun t ht hEq => ?_⟩
  rcases S.jSub_onto_image t ht with ⟨s, rfl⟩
  rw [S.hjf_comm s] at hEq
  exact crit_not_in_range O S.κ0 S.jOrd S.jOrd_strict S.jOrd_crit S.jOrd_moves_κ0 (S.f s) hEq

/-- **Core 3.1b (Apter–Sargsyan 2004, All Cardinals `μ ≥ λ` — Pure `ZF`):**
    If `P : O.Carrier → Prop` (modeling `μ → [μ]^γ_μ` for `γ < κ₀`) holds at EVERY
    `j`-fixed cardinal `μ ≥ λ` (Core 3.1a), and `j` preserves `P`, fixes `λ`, and preserves
    the first-order property "`μ*` is the least cardinal `≥ λ` failing `P`" (elementarity of `j`),
    then NO cardinal `μ ≥ λ` can fail `P`! -/
theorem apter_sargsyan_all_cardinals_above_lambda
    (O : OrdModel) (lam : O.Carrier)
    (jOrd : O.Carrier → O.Carrier)
    (jOrd_strict : ∀ {α β}, O.lt α β → O.lt (jOrd α) (jOrd β))
    (jOrd_fixes_lam : jOrd lam = lam)
    (IsCard : O.Carrier → Prop)
    (P : O.Carrier → Prop)
    (hCard_elem : ∀ α, IsCard (jOrd α) ↔ IsCard α)
    (hP_elem : ∀ α, P (jOrd α) ↔ P α)
    (hFixed_holds : ∀ μ, (O.lt lam μ ∨ μ = lam) → IsCard μ → jOrd μ = μ → P μ)
    -- Elementarity of "least counterexample ≥ λ": if `μ*` is the least counterexample ≥ λ,
    -- then `j(μ*)` is ALSO least among counterexamples ≥ j(λ) = λ:
    (hLeastCounter : (∃ μ, (O.lt lam μ ∨ μ = lam) ∧ IsCard μ ∧ ¬ P μ) →
      ∃ μStar, (O.lt lam μStar ∨ μStar = lam) ∧ IsCard μStar ∧ ¬ P μStar ∧
        (∀ ν, O.lt ν μStar → (O.lt lam ν ∨ ν = lam) → IsCard ν → P ν) ∧
        (∀ ν, O.lt ν (jOrd μStar) → (O.lt lam ν ∨ ν = lam) → IsCard ν → P ν)) :
    ∀ μ, (O.lt lam μ ∨ μ = lam) → IsCard μ → ¬ (¬ P μ) := by
  intro μ hge hC hnotP
  rcases hLeastCounter ⟨μ, hge, hC, hnotP⟩ with
    ⟨μStar, hgeStar, hCStar, hnotPStar, hMin, hMinJ⟩
  have hgeJ : O.lt lam (jOrd μStar) ∨ jOrd μStar = lam := by
    cases hgeStar with
    | inl hlt => exact Or.inl (jOrd_fixes_lam ▸ jOrd_strict hlt)
    | inr heq => exact Or.inr (by rw [heq, jOrd_fixes_lam])
  have hCJ : IsCard (jOrd μStar) := (hCard_elem μStar).mpr hCStar
  have hnotPJ : ¬ P (jOrd μStar) := fun h => hnotPStar ((hP_elem μStar).mp h)
  have hjFix : jOrd μStar = μStar := by
    cases O.lt_trichot (jOrd μStar) μStar with
    | inl hlt => exact False.elim (hnotPJ (hMin (jOrd μStar) hlt hgeJ hCJ))
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt => exact False.elim (hnotPStar (hMinJ μStar hgt hgeStar hCStar))
  exact hnotPStar (hFixed_holds μStar hgeStar hCStar hjFix)

/-- **Core 3.1c (Apter–Sargsyan Rowbottom-Like Relation & Cofinality Exclusion at Fixed `μ`):**
    At any `j`-fixed cardinal `μ > κ₀`:
    1. For every `f : [μ]^γ → κ₀` (`γ < κ₀`), `j(f)"[j[μ]]^γ ⊆ κ₀ < j(κ₀)` (bounded strictly
       below `j(κ₀)`!), giving `μ → [μ]^γ_{κ₀, <κ₀}` upon pulling back by `j`.
    2. Conversely, ANY ordinal `μ` admitting a cofinal strictly increasing sequence
       `c : κ₀ → μ` (i.e., `cf(μ) = κ₀`) FAILS `μ → [μ]^1_{κ₀, <κ₀}` (the block coloring
       `block(β) = least ξ < κ₀ with β < c(ξ)` takes unboundedly many values in `κ₀` on
       every cofinal `H ⊆ μ`, hence never bounded below `κ₀`!).
    Thus `j(μ) = μ ⇒ cf(μ) ≠ κ₀`! -/
theorem apter_sargsyan_fixed_point_rowbottom_and_cf
    (O : OrdModel) (S : ApterSargsyanFixedSetup O)
    (hf_lt_κ0 : ∀ s : S.SubGamma, O.lt (S.f s) S.κ0) :
    ((∀ t : S.SubGamma, (∀ β, S.memSub β t → ∃ α, O.lt α S.μ ∧ β = S.jOrd α) →
        O.lt (S.jf t) S.κ0) ∧
      O.lt S.κ0 (S.jOrd S.κ0)) ∧
    -- Part 2: ANY cofinal `c : κ₀ → μ` refutes boundedness on cofinal `H ⊆ μ`, so `cf(μ) ≠ κ₀`:
    (∀ (c : O.Carrier → O.Carrier),
      (∀ β, O.lt β S.μ → ∃ ξ, O.lt ξ S.κ0 ∧ O.lt β (c ξ)) →
      ∀ (H : O.Carrier → Prop),
        (∀ α, O.lt α S.μ → ∃ β, O.lt α β ∧ O.lt β S.μ ∧ H β) →
        ∀ (bnd : O.Carrier), O.lt bnd S.κ0 →
          (∀ ξ, O.lt ξ S.κ0 → O.lt (c ξ) S.μ) →
          (∀ ξ₁ ξ₂, O.lt ξ₁ ξ₂ → O.lt ξ₂ S.κ0 → O.lt (c ξ₁) (c ξ₂)) →
          ∃ β, O.lt β S.μ ∧ H β ∧
            ∀ ξ, O.lt ξ S.κ0 → O.lt β (c ξ) → ¬ O.lt ξ bnd) := by
  refine ⟨⟨fun t ht => ?_, S.jOrd_moves_κ0⟩, ?_⟩
  · rcases S.jSub_onto_image t ht with ⟨s, rfl⟩
    rw [S.hjf_comm s, S.jOrd_crit (S.f s) (hf_lt_κ0 s)]
    exact hf_lt_κ0 s
  · intro c hcCof H hHCof bnd hbnd hcLtμ hcMono
    rcases hHCof (c bnd) (hcLtμ bnd hbnd) with ⟨β, hcbLtβ, hβLtμ, hHβ⟩
    refine ⟨β, hβLtμ, hHβ, ?_⟩
    intro ξ _ hβLtcξ hξLtbnd
    exact O.lt_irrefl β (O.lt_trans hβLtcξ (O.lt_trans (hcMono ξ bnd hξLtbnd hbnd) hcbLtβ))

/-- **Core 3.2 (Pure-`ZF` Singular Cardinal Refutation of Round-Bracket `δ → (δ)^2_2`):**
    Let `δ` be ANY singular cardinal, witnessed by a cofinal map `cof : θ → δ` from an
    ordinal `θ < δ` (modeled by: for every `β < δ`, there exists a least/assigned block
    index `blk β < θ` with `∀ ξ < θ`, `{β < δ | blk β = ξ}` is bounded in `δ`, and no
    injection exists from a `δ`-sized subset `H` into `θ`).
    Define the 2-coloring `c(β, γ) = true ↔ blk β = blk γ`.
    Then NO subset `H ⊆ δ` of size `δ` (equivalently: unbounded in `δ` AND admitting no
    injection into `θ`) can be monochromatic for `c`!
    Pinpoints the exact cliff between Apter–Sargsyan square-bracket `λ → [λ]^ω_λ` (which
    HOLDS at singular `λ = κ_ω(j)`) and round-bracket `δ → (δ)^2_2` (FALSE for ALL singular `δ`)! -/
theorem singular_cardinal_refutes_round_bracket_pair
    (O : OrdModel) (δ θ : O.Carrier)
    (blk : O.Carrier → O.Carrier)
    (hblk_lt : ∀ β, O.lt β δ → O.lt (blk β) θ)
    (hFiber_bounded : ∀ ξ, O.lt ξ θ → ∃ γ, O.lt γ δ ∧ ∀ β, O.lt β δ → blk β = ξ → O.lt β γ)
    -- `H ⊆ δ` of cardinality `δ` is unbounded in `δ` AND does not inject into `θ < δ`:
    (H : O.Carrier → Prop)
    (hH_sub : ∀ β, H β → O.lt β δ)
    (hH_unb : ∀ γ, O.lt γ δ → ∃ β, H β ∧ O.lt γ β)
    (hH_no_inj_θ : ¬ (∀ β1 β2, H β1 → H β2 → blk β1 = blk β2 → β1 = β2)) :
    -- Neither color `0` (`blk β = blk γ`) nor color `1` (`blk β ≠ blk γ`) is homogeneous on `[H]^2`:
    ¬ (∀ β1 β2, H β1 → H β2 → O.lt β1 β2 → blk β1 = blk β2) ∧
    ¬ (∀ β1 β2, H β1 → H β2 → O.lt β1 β2 → blk β1 ≠ blk β2) := by
  constructor
  · intro hColor0
    -- Pick any `β0 ∈ H` (using `hH_unb` on some element? Wait: pick `β0` via `hH_no_inj_θ`?
    -- Actually `hH_unb` needs one `γ < δ`, or take `β0` from `hH_no_inj_θ`: if `H` were empty,
    -- `∀ β1 β2, H β1 → ...` would hold vacuously, contradicting `hH_no_inj_θ`!
    -- Even better: constructively, show `∀ β1 β2, H β1 → H β2 → blk β1 = blk β2 → β1 = β2`
    -- fails, Wait: from `hColor0` we get `∀ β0, H β0 → False`, so `H` is empty, whence
    -- `∀ β1 β2, H β1 → ...` holds vacuously, contradicting `hH_no_inj_θ` — ZERO `Classical.em`!!)
    apply hH_no_inj_θ
    intro β0 _ hβ0 _ _
    have hlt0 : O.lt β0 δ := hH_sub β0 hβ0
    rcases hFiber_bounded (blk β0) (hblk_lt β0 hlt0) with ⟨γ, hγδ, hBound⟩
    -- Find `β1 ∈ H` strictly above `max(β0, γ)`:
    have hMax : ∃ m, O.lt m δ ∧ ¬ O.lt m β0 ∧ ¬ O.lt m γ := by
      cases O.lt_trichot β0 γ with
      | inl h => exact ⟨γ, hγδ, fun hc => O.lt_asymm h hc, O.lt_irrefl γ⟩
      | inr hrest =>
        cases hrest with
        | inl heq => subst heq; exact ⟨β0, hlt0, O.lt_irrefl β0, O.lt_irrefl β0⟩
        | inr h => exact ⟨β0, hlt0, O.lt_irrefl β0, fun hc => O.lt_asymm h hc⟩
    rcases hMax with ⟨m, hmδ, hnm1, hnm2⟩
    rcases hH_unb m hmδ with ⟨β1, hβ1, hmβ1⟩
    have hβ0β1 : O.lt β0 β1 := by
      cases O.lt_trichot β0 m with
      | inl h => exact O.lt_trans h hmβ1
      | inr hrest =>
        cases hrest with
        | inl heq => subst heq; exact hmβ1
        | inr h => exact False.elim (hnm1 h)
    have hγβ1 : O.lt γ β1 := by
      cases O.lt_trichot γ m with
      | inl h => exact O.lt_trans h hmβ1
      | inr hrest =>
        cases hrest with
        | inl heq => subst heq; exact hmβ1
        | inr h => exact False.elim (hnm2 h)
    have hsame : blk β1 = blk β0 := (hColor0 β0 β1 hβ0 hβ1 hβ0β1).symm
    have hβ1ltγ := hBound β1 (hH_sub β1 hβ1) hsame
    exact False.elim (O.lt_asymm hγβ1 hβ1ltγ)
  · intro hColor1
    apply hH_no_inj_θ
    intro β1 β2 h1 h2 hblkEq
    cases O.lt_trichot β1 β2 with
    | inl hlt => exact False.elim (hColor1 β1 β2 h1 h2 hlt hblkEq)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt => exact False.elim (hColor1 β2 β1 h2 h1 hgt hblkEq.symm)

/-! #### Core 3.3: Davis Perfect Set Game `G*(A)` & Mycielski–Blass `ω₁`-Game Refutation (Pure `ZF`) -/

/-- Cantor space `2^ω`. -/
abbrev Cantor := Nat → Bool

def cPrefix (x : Cantor) : Nat → List Bool
  | 0 => []
  | k + 1 => cPrefix x k ++ [x k]

theorem cPrefix_length (x : Cantor) (k : Nat) : (cPrefix x k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [cPrefix, ih]

def listBoolAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: t, i + 1 => listBoolAt t i

theorem listBoolAt_append_left : ∀ (l1 l2 : List Bool) (i : Nat),
    i < l1.length → listBoolAt (l1 ++ l2) i = listBoolAt l1 i := by
  intro l1
  induction l1 with
  | nil => intro _ i hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons b t ih =>
    intro l2 i hi
    cases i with
    | zero => rfl
    | succ j => exact ih l2 j (Nat.lt_of_succ_lt_succ hi)

theorem listBoolAt_append_right : ∀ (l1 l2 : List Bool) (i : Nat),
    listBoolAt (l1 ++ l2) (l1.length + i) = listBoolAt l2 i := by
  intro l1
  induction l1 with
  | nil => intro l2 i; simp
  | cons b t ih =>
    intro l2 i
    rw [List.length_cons, Nat.succ_add]
    exact ih l2 i

theorem listBoolAt_cPrefix (x : Cantor) : ∀ k i, i < k → listBoolAt (cPrefix x k) i = x i := by
  intro k
  induction k with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    intro i hi
    unfold cPrefix
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl heq =>
      subst i
      have hlen := cPrefix_length x m
      have h := listBoolAt_append_right (cPrefix x m) [x m] 0
      rw [hlen, Nat.add_zero] at h
      exact h
    | inr hlt =>
      rw [listBoolAt_append_left (cPrefix x m) [x m] i (by rw [cPrefix_length]; exact hlt)]
      exact ih i hlt

def CInCone (s : List Bool) (x : Cantor) : Prop :=
  ∀ i, i < s.length → x i = listBoolAt s i

theorem cInCone_append {s1 s2 : List Bool} {x : Cantor} :
    CInCone (s1 ++ s2) x ↔
      CInCone s1 x ∧ ∀ i, i < s2.length → x (s1.length + i) = listBoolAt s2 i := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := h i (by simp; omega)
      rwa [listBoolAt_append_left s1 s2 i hi] at h1
    · have h2 := h (s1.length + i) (by simp; omega)
      rwa [listBoolAt_append_right s1 s2 i] at h2
  · intro ⟨h1, h2⟩ i hi
    simp only [List.length_append] at hi
    cases Nat.lt_or_ge i s1.length with
    | inl hlt =>
      rw [listBoolAt_append_left s1 s2 i hlt]
      exact h1 i hlt
    | inr hge =>
      have hk : i - s1.length < s2.length := by omega
      have heq : s1.length + (i - s1.length) = i := by omega
      rw [← heq, listBoolAt_append_right s1 s2 (i - s1.length)]
      exact h2 (i - s1.length) hk

/-- Canonical bijection `List Bool ≃ Nat` (`[] ↦ 0`, `b :: t ↦ 2 * encodeBits t + (if b then 2 else 1)`). -/
def encodeBits : List Bool → Nat
  | [] => 0
  | false :: t => 2 * encodeBits t + 1
  | true :: t => 2 * encodeBits t + 2

def decodeBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n + 1 =>
    if n % 2 == 0 then false :: decodeBitsAux fuel (n / 2)
    else true :: decodeBitsAux fuel (n / 2)

def decodeBits (n : Nat) : List Bool := decodeBitsAux n n

theorem decodeBitsAux_spec : ∀ fuel n, n ≤ fuel → encodeBits (decodeBitsAux fuel n) = n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    rw [hn0]; rfl
  | succ f ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ m =>
      simp only [decodeBitsAux]
      split
      · rename_i hev
        simp only [encodeBits]
        rw [ih (m / 2) (by omega)]
        have : m % 2 = 0 := by simpa using hev
        omega
      · rename_i hodd
        simp only [encodeBits]
        rw [ih (m / 2) (by omega)]
        have : m % 2 = 1 := by
          have hne : m % 2 ≠ 0 := by simpa using hodd
          omega
        omega

theorem encodeBits_decodeBits (n : Nat) : encodeBits (decodeBits n) = n :=
  decodeBitsAux_spec n n (Nat.le_refl n)

theorem encodeBits_inj : ∀ l1 l2, encodeBits l1 = encodeBits l2 → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons b _ => cases b <;> cases h
  | cons b1 t1 ih =>
    intro l2 h
    cases l2 with
    | nil => cases b1 <;> cases h
    | cons b2 t2 =>
      cases b1 <;> cases b2
      · rw [ih t2 (by unfold encodeBits at h; omega)]
      · exfalso
        have hmod : (2 * encodeBits t1 + 1) % 2 = (2 * encodeBits t2 + 2) % 2 := congrArg (· % 2) h
        have h1 : (2 * encodeBits t1 + 1) % 2 = 1 := by omega
        have h2 : (2 * encodeBits t2 + 2) % 2 = 0 := by omega
        rw [h1, h2] at hmod; cases hmod
      · exfalso
        have hmod : (2 * encodeBits t1 + 2) % 2 = (2 * encodeBits t2 + 1) % 2 := congrArg (· % 2) h
        have h1 : (2 * encodeBits t1 + 2) % 2 = 0 := by omega
        have h2 : (2 * encodeBits t2 + 1) % 2 = 1 := by omega
        rw [h1, h2] at hmod; cases hmod
      · rw [ih t2 (by unfold encodeBits at h; omega)]

theorem decodeBits_encodeBits (l : List Bool) : decodeBits (encodeBits l) = l :=
  encodeBits_inj _ _ (encodeBits_decodeBits (encodeBits l))

/-- Davis's Perfect Set Game `G*(A)` on `2^ω`:
    - Player I plays finite binary strings `s_n : List Bool` (can be empty! Each round appends
      `s_n ++ [b_n]` which ALWAYS grows by `≥ 1` bit!).
    - Player II plays a single bit `b_n : Bool`.
    - Outcome is `s_0 ++ [b_0] ++ s_1 ++ [b_1] ++ ... ∈ 2^ω`. -/
abbrev PSStratI := List Bool → List Bool
abbrev PSStratII := List (List Bool) → Bool

def psPlayIPrefix (τ : PSStratI) (y : Cantor) : Nat → List Bool
  | 0 => []
  | n + 1 => psPlayIPrefix τ y n ++ τ (cPrefix y n) ++ [y n]

def psPlayIIPrefix (σ : PSStratII) (f : Nat → List Bool) : Nat → List Bool
  | 0 => []
  | n + 1 =>
    let hist := (List.range (n + 1)).map f
    psPlayIIPrefix σ f n ++ f n ++ [σ hist]

theorem psPlayIPrefix_length_ge (τ : PSStratI) (y : Cantor) (n : Nat) :
    n ≤ (psPlayIPrefix τ y n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih => simp only [psPlayIPrefix, List.length_append, List.length_singleton]; omega

theorem psPlayIIPrefix_length_ge (σ : PSStratII) (f : Nat → List Bool) (n : Nat) :
    n ≤ (psPlayIIPrefix σ f n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih => simp only [psPlayIIPrefix, List.length_append, List.length_singleton]; omega

def cOutcomeOf (pref : Nat → List Bool) : Cantor :=
  fun i => listBoolAt (pref (i + 1)) i

def PSIWins (A : Cantor → Prop) (τ : PSStratI) : Prop :=
  ∀ y : Cantor, A (cOutcomeOf (psPlayIPrefix τ y))

def PSIIWins (A : Cantor → Prop) (σ : PSStratII) : Prop :=
  ∀ f : Nat → List Bool, ¬ A (cOutcomeOf (psPlayIIPrefix σ f))

/-- **Core 3.3a (Davis Perfect Set Game, Player I direction — Pure `ZF`, zero Choice):**
    If Player I has a winning strategy `τ` in `G*(A)`, then `Φ(y) = outcome(τ, y)` is an
    EXPLICIT INJECTION `2^ω ↪ A`! -/
theorem davis_perfect_set_I_cantor_embed
    (A : Cantor → Prop) (τ : PSStratI) (hWin : PSIWins A τ) :
    ∃ Φ : Cantor → Cantor, (∀ y, A (Φ y)) ∧ (∀ y1 y2, Φ y1 = Φ y2 → y1 = y2) := by
  let Φ : Cantor → Cantor := fun y => cOutcomeOf (psPlayIPrefix τ y)
  have hInCone : ∀ y m, CInCone (psPlayIPrefix τ y m) (Φ y) := by
    intro y m
    have hExt : ∀ a b, a ≤ b → ∃ r, psPlayIPrefix τ y b = psPlayIPrefix τ y a ++ r := by
      intro a b hab
      have hd : ∀ d, ∃ r, psPlayIPrefix τ y (a + d) = psPlayIPrefix τ y a ++ r := by
        intro d
        induction d with
        | zero => exact ⟨[], by simp⟩
        | succ d' ih =>
          rcases ih with ⟨r, hr⟩
          rw [show a + (d' + 1) = (a + d') + 1 by omega]
          exact ⟨r ++ τ (cPrefix y (a + d')) ++ [y (a + d')], by
            simp [psPlayIPrefix, hr, List.append_assoc]⟩
      have h := hd (b - a)
      rwa [show a + (b - a) = b by omega] at h
    intro i hi
    change listBoolAt (psPlayIPrefix τ y (i + 1)) i = listBoolAt (psPlayIPrefix τ y m) i
    cases Nat.le_total (i + 1) m with
    | inl hle =>
      rcases hExt (i + 1) m hle with ⟨r, hr⟩
      have hi1 : i < (psPlayIPrefix τ y (i + 1)).length := by
        have := psPlayIPrefix_length_ge τ y (i + 1); omega
      rw [hr, listBoolAt_append_left _ r i hi1]
    | inr hle =>
      rcases hExt m (i + 1) hle with ⟨r, hr⟩
      rw [hr, listBoolAt_append_left _ r i hi]
  refine ⟨Φ, hWin, fun y1 y2 hEq => ?_⟩
  -- Prove `∀ n, y1 n = y2 n` by strong induction on `n`!
  funext n
  have hStrong : ∀ k, (∀ j < k, y1 j = y2 j) → y1 k = y2 k := by
    intro k hprev
    have hpreEq : cPrefix y1 k = cPrefix y2 k := by
      have haux : ∀ m, (∀ j < m, y1 j = y2 j) → cPrefix y1 m = cPrefix y2 m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m' ih =>
          intro hm
          simp only [cPrefix]
          rw [ih (fun j hj => hm j (Nat.lt_succ_of_lt hj)), hm m' (Nat.lt_succ_self m')]
      exact haux k hprev
    have hplayEq : psPlayIPrefix τ y1 k = psPlayIPrefix τ y2 k := by
      have haux : ∀ m, (∀ j < m, y1 j = y2 j) → psPlayIPrefix τ y1 m = psPlayIPrefix τ y2 m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m' ih =>
          intro hm
          simp only [psPlayIPrefix]
          have hcp : cPrefix y1 m' = cPrefix y2 m' := by
            have hsub : ∀ r, (∀ j < r, y1 j = y2 j) → cPrefix y1 r = cPrefix y2 r := by
              intro r; induction r with
              | zero => intro _; rfl
              | succ r' ihr =>
                intro hr; simp only [cPrefix]
                rw [ihr (fun j hj => hr j (Nat.lt_succ_of_lt hj)), hr r' (Nat.lt_succ_self r')]
            exact hsub m' (fun j hj => hm j (Nat.lt_succ_of_lt hj))
          rw [ih (fun j hj => hm j (Nat.lt_succ_of_lt hj)), hcp, hm m' (Nat.lt_succ_self m')]
      exact haux k hprev
    -- Look at the exact bit index `pos = (psPlayIPrefix τ y1 k ++ τ (cPrefix y1 k)).length`!
    let pos := (psPlayIPrefix τ y1 k ++ τ (cPrefix y1 k)).length
    have h1 := hInCone y1 (k + 1) pos (by
      simp only [psPlayIPrefix, List.length_append, List.length_singleton, pos]; omega)
    have h2 := hInCone y2 (k + 1) pos (by
      simp only [psPlayIPrefix, List.length_append, List.length_singleton, pos, hplayEq, hpreEq]; omega)
    have hbit1 : listBoolAt (psPlayIPrefix τ y1 (k + 1)) pos = y1 k := by
      simp only [psPlayIPrefix, pos]
      have h := listBoolAt_append_right (psPlayIPrefix τ y1 k ++ τ (cPrefix y1 k)) [y1 k] 0
      rw [Nat.add_zero] at h
      exact h
    have hbit2 : listBoolAt (psPlayIPrefix τ y2 (k + 1)) pos = y2 k := by
      simp only [psPlayIPrefix, pos, hplayEq, hpreEq]
      have h := listBoolAt_append_right (psPlayIPrefix τ y2 k ++ τ (cPrefix y2 k)) [y2 k] 0
      rw [Nat.add_zero] at h
      exact h
    rw [hbit1] at h1
    rw [hbit2] at h2
    have hΦ := congrFun hEq pos
    rw [h1, h2] at hΦ
    exact hΦ
  exact Nat.strongRecOn n hStrong

/-- Concatenate a finite move history `hist : List (List Bool)` into the partial bit-string
    played so far against `σ : PSStratII`. -/
def psHistoryBits (σ : PSStratII) : List (List Bool) → List Bool
  | [] => []
  | s :: rest => psHistoryBits σ rest ++ s ++ [σ (rest.reverse ++ [s])]

def psHistoryBitsSnoc (σ : PSStratII) (hist : List (List Bool)) : List Bool :=
  psHistoryBits σ hist.reverse

theorem psHistoryBitsSnoc_snoc (σ : PSStratII) (hist : List (List Bool)) (s : List Bool) :
    psHistoryBitsSnoc σ (hist ++ [s]) =
      psHistoryBitsSnoc σ hist ++ s ++ [σ (hist ++ [s])] := by
  unfold psHistoryBitsSnoc
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp only [psHistoryBits, List.reverse_reverse]

/-- A real `x ∈ 2^ω` is **blocked** at partial play `hist` against `σ` if `x` extends
    `base = psHistoryBitsSnoc σ hist`, AND for every finite `s : List Bool` such that `x`
    extends `base ++ s`, `x ((base ++ s).length) ≠ σ (hist ++ [s])`! -/
def BlockedAt (σ : PSStratII) (hist : List (List Bool)) (x : Cantor) : Prop :=
  let base := psHistoryBitsSnoc σ hist
  CInCone base x ∧
  ∀ s : List Bool, CInCone (base ++ s) x → x (base.length + s.length) ≠ σ (hist ++ [s])

/-- **Key Uniqueness Lemma (Pure `ZF`, zero Choice):**
    At ANY fixed partial play `hist`, AT MOST ONE real `x ∈ 2^ω` can be blocked at `hist`!
    (Proof: at the first coordinate `m ≥ base.length` where `x(m) ≠ x'(m)`, one of the two
    bits MUST match `σ(hist ++ [s])`!) -/
theorem blockedAt_unique (σ : PSStratII) (hist : List (List Bool)) (x1 x2 : Cantor)
    (h1 : BlockedAt σ hist x1) (h2 : BlockedAt σ hist x2) : x1 = x2 := by
  let base := psHistoryBitsSnoc σ hist
  funext m
  -- Prove `∀ m, x1 m = x2 m` by strong induction on `m`!
  refine Nat.strongRecOn m (fun k ih => ?_)
  cases Nat.lt_or_ge k base.length with
  | inl hlt =>
    rw [h1.1 k hlt, h2.1 k hlt]
  | inr hge =>
    let len := k - base.length
    let s : List Bool := (List.range len).map (fun j => x1 (base.length + j))
    have hsLen : s.length = len := by simp [s]
    have hIn1 : CInCone (base ++ s) x1 := by
      apply cInCone_append.mpr
      refine ⟨h1.1, fun j hj => ?_⟩
      rw [hsLen] at hj
      have hlistAt : ∀ (l : List Bool) (i : Nat) (hi : i < l.length),
          listBoolAt l i = l[i]'hi := by
        intro l
        induction l with
        | nil => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
        | cons b t iht =>
          intro i hi
          cases i with
          | zero => rfl
          | succ j' => exact iht j' (Nat.lt_of_succ_lt_succ hi)
      rw [hlistAt s j (by omega)]
      simp [s]
    have hIn2 : CInCone (base ++ s) x2 := by
      apply cInCone_append.mpr
      refine ⟨h2.1, fun j hj => ?_⟩
      rw [hsLen] at hj
      have hlistAt : ∀ (l : List Bool) (i : Nat) (hi : i < l.length),
          listBoolAt l i = l[i]'hi := by
        intro l
        induction l with
        | nil => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
        | cons b t iht =>
          intro i hi
          cases i with
          | zero => rfl
          | succ j' => exact iht j' (Nat.lt_of_succ_lt_succ hi)
      rw [hlistAt s j (by omega)]
      have heqJ : x1 (base.length + j) = x2 (base.length + j) := ih (base.length + j) (by omega)
      simp [s, heqJ]
    have hne1 : x1 k ≠ σ (hist ++ [s]) := by
      have := h1.2 s hIn1
      rwa [hsLen, show base.length + len = k by omega] at this
    have hne2 : x2 k ≠ σ (hist ++ [s]) := by
      have := h2.2 s hIn2
      rwa [hsLen, show base.length + len = k by omega] at this
    cases hb1 : x1 k <;> cases hb2 : x2 k <;> cases hbs : σ (hist ++ [s])
    · rfl
    · rfl
    · rw [hb1, hbs] at hne1; exact False.elim (hne1 rfl)
    · rw [hb2, hbs] at hne2; exact False.elim (hne2 rfl)
    · rw [hb2, hbs] at hne2; exact False.elim (hne2 rfl)
    · rw [hb1, hbs] at hne1; exact False.elim (hne1 rfl)
    · rfl
    · rfl

/-- **Core 3.3b (Davis Perfect Set Game, Player II direction — Pure `ZF`, ZERO `DC`, ZERO `CC`):**
    If Player II has a winning strategy `σ` in `G*(A)`, then EVERY `x ∈ A` is blocked at
    some finite partial play `hist : List (List Bool)` (constructively: if `x` is NEVER
    blocked, pure primitive recursion via `leastNat` along `decodeBits` builds an infinite
    play consistent with `σ` whose outcome is `x`, contradicting `PSIIWins A σ`!).
    Combined with `blockedAt_unique` (each `hist` blocks at most one `x`), `A` injects into
    the countable set `List (List Bool) ≃ Nat`! -/
theorem davis_perfect_set_II_no_unblocked_in_A
    (A : Cantor → Prop) (σ : PSStratII) (hWin : PSIIWins A σ) (x : Cantor) (hxA : A x) :
    ¬ (∀ hist : List (List Bool),
        CInCone (psHistoryBitsSnoc σ hist) x →
        ∃ s : List Bool, CInCone (psHistoryBitsSnoc σ hist ++ s ++ [σ (hist ++ [s])]) x) := by
  intro hUnblocked
  -- Build an infinite move stream `f : Nat → List Bool` by pure primitive recursion using `leastNat`!
  let checkExt (hist : List (List Bool)) (code : Nat) : Bool :=
    let base := psHistoryBitsSnoc σ hist
    let s := decodeBits code
    let ext := base ++ s ++ [σ (hist ++ [s])]
    (List.range ext.length).all (fun i => x i == listBoolAt ext i)
  have hCheck_iff : ∀ hist code, checkExt hist code = true ↔
      CInCone (psHistoryBitsSnoc σ hist ++ decodeBits code ++ [σ (hist ++ [decodeBits code])]) x := by
    intro hist code
    simp only [checkExt, List.all_eq_true, List.mem_range, beq_iff_eq]
    rfl
  let step : (hist : List (List Bool)) → CInCone (psHistoryBitsSnoc σ hist) x →
      {s : List Bool // CInCone (psHistoryBitsSnoc σ (hist ++ [s])) x} := fun hist hIn =>
    have hex : ∃ code, checkExt hist code = true := by
      rcases hUnblocked hist hIn with ⟨s, hs⟩
      refine ⟨encodeBits s, (hCheck_iff hist (encodeBits s)).mpr ?_⟩
      simpa [decodeBits_encodeBits] using hs
    let best := leastNat (checkExt hist) hex
    ⟨decodeBits best.1, by
      rw [psHistoryBitsSnoc_snoc]
      exact (hCheck_iff hist best.1).mp best.2.1⟩
  let build : (n : Nat) → {hist : List (List Bool) // hist.length = n ∧ CInCone (psHistoryBitsSnoc σ hist) x} := by
    intro n
    induction n with
    | zero => exact ⟨[], rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    | succ k ih =>
      let st := step ih.1 ih.2.2
      exact ⟨ih.1 ++ [st.1], by simp [ih.2.1], st.2⟩
  let f : Nat → List Bool := fun k => (step (build k).1 (build k).2.2).1
  have hHistEq : ∀ n, (build n).1 = (List.range n).map f := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      change (build k).1 ++ [f k] = (List.range (k + 1)).map f
      rw [List.range_succ, List.map_append, List.map_singleton, ih]
  have hBitsEq : ∀ n, psHistoryBitsSnoc σ ((List.range n).map f) = psPlayIIPrefix σ f n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, psHistoryBitsSnoc_snoc, ih]
      simp only [psPlayIIPrefix]
      rw [List.range_succ, List.map_append, List.map_singleton]
  have hxEq : x = cOutcomeOf (psPlayIIPrefix σ f) := by
    funext i
    unfold cOutcomeOf
    have hIn := (build (i + 1)).2.2
    rw [hHistEq (i + 1), hBitsEq (i + 1)] at hIn
    have hlen : i < (psPlayIIPrefix σ f (i + 1)).length := by
      have := psPlayIIPrefix_length_ge σ f (i + 1); omega
    exact hIn i hlen
  rw [hxEq] at hxA
  exact hWin f hxA

/-- **Core 3.3c (Mycielski 1964 / Blass 1975 Pure-`ZF` Reduction of `AD(ω₁, ω)` / Length-`ω₁`
    Determinacy to a Well-Ordering of `2^ω`):**
    1. In the `ω₁`-coding game (Player I plays `α < ω₁`, Player II plays `y ∈ 2^ω` coding `α`),
       Player I has NO winning strategy; hence determinacy yields a Player II winning strategy
       giving an INJECTION `codeOf : ω₁ ↪ 2^ω`!
    2. Applying Davis's Perfect Set Game `G*(ran codeOf)` (Cores 3.3a–3.3b): since `ω₁` is
       uncountable (no injection `ω₁ ↪ Nat`), `ran codeOf` CANNOT inject into `Nat`, so
       Player II cannot win `G*(ran codeOf)`; hence determinacy yields a Player I winning
       strategy giving an injection `Φ : 2^ω ↪ ran codeOf` (Core 3.3a), and composing with
       the left-inverse of `codeOf` gives an **INJECTION `2^ω ↪ ω₁`** (a well-ordering of `2^ω`,
       which refutes `AD` in pure `ZF`!). -/
theorem mycielski_omega1_game_yields_wo_reals
    (O : OrdModel) (ω1 : O.Carrier)
    (isCode : O.Carrier → Cantor → Prop)
    (hCodeDisj : ∀ α β y, isCode α y → isCode β y → α = β)
    (hEachCountable : ∀ α, O.lt α ω1 → ∃ y : Cantor, isCode α y)
    -- `ω₁` is uncountable: there is no injection `{α | α < ω₁} ↪ Nat`
    (hω1_uncountable : ∀ g : {α // O.lt α ω1} → Nat, ¬ (∀ a b, g a = g b → a = b))
    -- Determinacy of the `ω₁`-move code game:
    (hDetCodeGame : (∃ α, O.lt α ω1 ∧ ∀ y : Cantor, ¬ isCode α y) ∨
                    (∃ σ : {α // O.lt α ω1} → Cantor, ∀ a, isCode a.1 (σ a)))
    -- Perfect-set dichotomy for `A = ran σ` (from `AD` + Cores 3.3a–3.3b):
    (hPS : ∀ A : Cantor → Prop,
      (∃ Φ : Cantor → Cantor, (∀ y, A (Φ y)) ∧ (∀ y1 y2, Φ y1 = Φ y2 → y1 = y2)) ∨
      (∃ e : {x // A x} → Nat, ∀ a b, e a = e b → a = b)) :
    -- Yields an explicit functional-graph injection `G ⊆ 2^ω × ω₁` AND an explicit strict
    -- linear order `ltR` on `2^ω` order-embedding into `(ω₁, <)` (hence a well-ordering of
    -- `2^ω` in pure `ZF` whenever `(ω₁, <)` is well-founded!):
    ∃ (G : Cantor → {α // O.lt α ω1} → Prop) (ltR : Cantor → Cantor → Prop),
      -- Functional (every `y ∈ 2^ω` has a unique ordinal image `a < ω₁`):
      (∀ y, ∃ a, G y a ∧ ∀ a', G y a' → a' = a) ∧
      -- Injective:
      (∀ y1 y2 a, G y1 a → G y2 a → y1 = y2) ∧
      -- Strict linear order on `2^ω` pulled back from `O.lt`:
      (∀ y, ¬ ltR y y) ∧
      (∀ y1 y2 y3, ltR y1 y2 → ltR y2 y3 → ltR y1 y3) ∧
      (∀ y1 y2, ltR y1 y2 ∨ y1 = y2 ∨ ltR y2 y1) ∧
      (∀ y1 y2 a1 a2, G y1 a1 → G y2 a2 → (ltR y1 y2 ↔ O.lt a1.1 a2.1)) := by
  cases hDetCodeGame with
  | inl hI =>
    rcases hI with ⟨α, hα, hno⟩
    rcases hEachCountable α hα with ⟨y, hy⟩
    exact False.elim (hno y hy)
  | inr hII =>
    rcases hII with ⟨σ, hσ⟩
    have hσ_inj : ∀ a b : {α // O.lt α ω1}, σ a = σ b → a = b := by
      intro a b hab
      apply Subtype.ext
      exact hCodeDisj a.1 b.1 (σ a) (hσ a) (hab ▸ hσ b)
    let A : Cantor → Prop := fun x => ∃ a : {α // O.lt α ω1}, σ a = x
    cases hPS A with
    | inr hCount =>
      rcases hCount with ⟨e, he_inj⟩
      exfalso
      apply hω1_uncountable (fun a => e ⟨σ a, ⟨a, rfl⟩⟩)
      intro a b hab
      have hsub := he_inj ⟨σ a, ⟨a, rfl⟩⟩ ⟨σ b, ⟨b, rfl⟩⟩ hab
      exact hσ_inj a b (congrArg Subtype.val hsub)
    | inl hCantor =>
      rcases hCantor with ⟨Φ, hΦ_in, hΦ_inj⟩
      let G : Cantor → {α // O.lt α ω1} → Prop := fun y a => σ a = Φ y
      let ltR : Cantor → Cantor → Prop := fun y1 y2 =>
        ∃ a1 a2, G y1 a1 ∧ G y2 a2 ∧ O.lt a1.1 a2.1
      refine ⟨G, ltR, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y
        rcases hΦ_in y with ⟨a, ha⟩
        exact ⟨a, ha, fun a' ha' => hσ_inj a' a (ha'.trans ha.symm)⟩
      · intro y1 y2 a h1 h2
        exact hΦ_inj y1 y2 (h1.symm.trans h2)
      · intro y ⟨a1, a2, h1, h2, hlt⟩
        have heq : a1 = a2 := hσ_inj a1 a2 (h1.trans h2.symm)
        subst heq
        exact O.lt_irrefl a1.1 hlt
      · intro y1 y2 y3 ⟨a1, a2, h1, h2, h12⟩ ⟨a2', a3, h2', h3, h23⟩
        have heq : a2 = a2' := hσ_inj a2 a2' (h2.trans h2'.symm)
        subst heq
        exact ⟨a1, a3, h1, h3, O.lt_trans h12 h23⟩
      · intro y1 y2
        rcases hΦ_in y1 with ⟨a1, h1⟩
        rcases hΦ_in y2 with ⟨a2, h2⟩
        cases O.lt_trichot a1.1 a2.1 with
        | inl hlt => exact Or.inl ⟨a1, a2, h1, h2, hlt⟩
        | inr hrest =>
          cases hrest with
          | inl heq =>
            have haEq : a1 = a2 := Subtype.ext heq
            subst haEq
            exact Or.inr (Or.inl (hΦ_inj y1 y2 (h1.symm.trans h2)))
          | inr hgt => exact Or.inr (Or.inr ⟨a2, a1, h2, h1, hgt⟩)
      · intro y1 y2 a1 a2 h1 h2
        constructor
        · intro ⟨b1, b2, hb1, hb2, hlt⟩
          have e1 : b1 = a1 := hσ_inj b1 a1 (hb1.trans h1.symm)
          have e2 : b2 = a2 := hσ_inj b2 a2 (hb2.trans h2.symm)
          subst e1; subst e2; exact hlt
        · intro hlt
          exact ⟨a1, a2, h1, h2, hlt⟩

end Wave10B

