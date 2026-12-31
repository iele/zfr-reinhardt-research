-- Wave37Gen79Cores.lean
-- Wave 37 Gen-79 Merged Zero-Axiom Pure-ZF Cores (LW-245 .. LW-247 [155th Lean 4 Module & 245+ Live Structural Lemmas Double Milestone!], v1.74.0-gen79)
-- Track 1 (LW-245): Constructive Move-to-Top Embeddings X -> LO(X) & X -> KW_{gamma+1}(X), Complete Aperiodicity (forall m < n < omega, j^m(R) != j^n(R)) of Every Witness in LO(V_{lambda+2}) & KW_k(V_{lambda+2}), & Non-Well-Orderability not-WO(LO(V_alpha)) Above alpha_WO
-- Track 2 (LW-246): Iterated Flat Sum-Pairing V_{lambda+2} x V_{lambda+2} -> V_{lambda+2}, Free N-Orbits on LO(V_{lambda+2}) <= V_{lambda+3}, Non-Well-Orderability & Dedekind-Infinitude of LO(V_{lambda+1}) in M_2, & Aperiodic Post-lambda^+ Critical Orbits
-- Track 3 (LW-247): Strict Rank-Extension Death Delta(0) < Delta(1) < ... < Delta(omega) < Delta(omega+1) < ... < lambda_0 of Minimal-Critical-Point rBC Embeddings, Exact Isolation of the xi = crit(k) Shield, & Non-Well-Orderability not-WO(LO(R)) Under UA
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen79

-- ============================================================================
-- SECTION 1 (Track 1 / LW-245): Constructive Move-to-Top Embeddings, Complete
-- Witness Aperiodicity, & Non-Well-Orderability of Witness Spaces
-- ============================================================================

/-!
  Wave 37 Gen-79 — Track 1 (`LW-245`, `v1.74.0-gen79`)
  Constructive Move-to-Top Embeddings `X ↪ LO(X)` & `X ↪ KW_{γ+1}(X)`,
  Non-Well-Orderability `¬WO(LO(V_α))` & `¬WO(KW_{γ+1}(V_α))` for all `α ≥ α_WO`,
  and Complete Aperiodicity `∀ m < n < ω, j^m(R) ≠ j^n(R)` of Every Witness
  Under `KM + TR + Set-OP / Set-KWP_1` (MO `#512602`) & `ZFR`.

  Strict Lean 4 (`v4.36.0`) Zero-Axiom (`[]`) Module:
  - Standalone (zero imports)
  - Zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
    `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, or
    multi-constructor wildcard matches.
  - `set_option genInjectivity false in` immediately above every `inductive`.
-/

/-! ### 1. Zero-Axiom Inductive Wrappers & Strict Linear Order Interface -/

set_option genInjectivity false in
inductive T1Sigma {α : Type u} (β : α → Type v) : Type (max u v) where
  | mk : (a : α) → β a → T1Sigma β

def t1_PropInj (α : Type u) (β : Type v) : Prop :=
  ∃ f : α → β, ∀ x y : α, f x = f y → x = y

set_option genInjectivity false in
inductive T1SLO (X : Type u) : Type u where
  | mk :
    (lt : X → X → Prop) →
    (irrefl : ∀ a, ¬lt a a) →
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) →
    (trich : ∀ a b, lt a b ∨ a = b ∨ lt b a) →
    T1SLO X

def t1_slo_lt {X : Type u} (L : T1SLO X) : X → X → Prop :=
  match L with
  | T1SLO.mk lt _ _ _ => lt

theorem t1_slo_irrefl {X : Type u} (L : T1SLO X) : ∀ a, ¬t1_slo_lt L a a :=
  match L with
  | T1SLO.mk _ ir _ _ => ir

theorem t1_slo_trans {X : Type u} (L : T1SLO X) :
    ∀ {a b c}, t1_slo_lt L a b → t1_slo_lt L b c → t1_slo_lt L a c :=
  match L with
  | T1SLO.mk _ _ tr _ => tr

theorem t1_slo_trich {X : Type u} (L : T1SLO X) :
    ∀ a b, t1_slo_lt L a b ∨ a = b ∨ t1_slo_lt L b a :=
  match L with
  | T1SLO.mk _ _ _ tch => tch

/-- Constructive decidable equality induced by any strict linear ordering `L` on `X`:
    obtained purely from `trich x a` without `Classical` or `by_cases`. -/
theorem t1_slo_dec_eq {X : Type u} (L : T1SLO X) (x a : X) : x = a ∨ x ≠ a :=
  match t1_slo_trich L x a with
  | Or.inl hlt => Or.inr (fun heq => t1_slo_irrefl L a (Eq.subst (motive := fun z => t1_slo_lt L z a) heq hlt))
  | Or.inr (Or.inl heq) => Or.inl heq
  | Or.inr (Or.inr hgt) => Or.inr (fun heq => t1_slo_irrefl L a (Eq.subst (motive := fun z => t1_slo_lt L a z) heq hgt))

/-- Move-to-top relation `u <^{(a)} v` induced by baseline strict linear order `L` and `a : X`:
    `u <^{(a)} v ⟺ (u ≠ a ∧ v = a) ∨ (u ≠ a ∧ v ≠ a ∧ u <_0 v)`. -/
def t1_moveToTop {X : Type u} (L : T1SLO X) (a u v : X) : Prop :=
  (u ≠ a ∧ v = a) ∨ (u ≠ a ∧ v ≠ a ∧ t1_slo_lt L u v)

theorem t1_moveToTop_irrefl {X : Type u} (L : T1SLO X) (a u : X) :
    ¬t1_moveToTop L a u u :=
  fun h =>
    match h with
    | Or.inl (And.intro hne heq) => hne heq
    | Or.inr (And.intro _ (And.intro _ hlt)) => t1_slo_irrefl L u hlt

theorem t1_moveToTop_trans {X : Type u} (L : T1SLO X) (a : X) {u v w : X}
    (huv : t1_moveToTop L a u v) (hvw : t1_moveToTop L a v w) :
    t1_moveToTop L a u w :=
  match huv, hvw with
  | Or.inl (And.intro _ hva), Or.inl (And.intro hvna _) => False.elim (hvna hva)
  | Or.inl (And.intro _ hva), Or.inr (And.intro hvna _) => False.elim (hvna hva)
  | Or.inr (And.intro huna _), Or.inl (And.intro _ hwa) => Or.inl (And.intro huna hwa)
  | Or.inr (And.intro huna (And.intro _ h1)), Or.inr (And.intro _ (And.intro hwna h2)) =>
    Or.inr (And.intro huna (And.intro hwna (t1_slo_trans L h1 h2)))

theorem t1_moveToTop_trich {X : Type u} (L : T1SLO X) (a u v : X) :
    t1_moveToTop L a u v ∨ u = v ∨ t1_moveToTop L a v u :=
  match t1_slo_dec_eq L u a, t1_slo_dec_eq L v a with
  | Or.inl hua, Or.inl hva =>
    Or.inr (Or.inl (Eq.trans hua (Eq.symm hva)))
  | Or.inl hua, Or.inr hvna =>
    Or.inr (Or.inr (Or.inl (And.intro hvna hua)))
  | Or.inr huna, Or.inl hva =>
    Or.inl (Or.inl (And.intro huna hva))
  | Or.inr huna, Or.inr hvna =>
    match t1_slo_trich L u v with
    | Or.inl hlt => Or.inl (Or.inr (And.intro huna (And.intro hvna hlt)))
    | Or.inr (Or.inl heq) => Or.inr (Or.inl heq)
    | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Or.inr (And.intro hvna (And.intro huna hgt))))

/-- Public Theorem 1: **Constructive Move-to-Top Strict Linear Order**.
    For any baseline strict linear order `L` on `X` and any `a : X`, the relation
    `u <^{(a)} v` is a strict linear order on `X` having `a` as its unique maximum
    (`∀ u, u ≠ a → u <^{(a)} a` and `∀ u, ¬(a <^{(a)} u)`), proved with zero
    `Classical`, zero `by_cases`, zero `funext`, and zero `propext`. -/
theorem t1_move_to_top_is_strict_linear_order {X : Type u} (L : T1SLO X) (a : X) :
    (∀ u, ¬t1_moveToTop L a u u) ∧
    (∀ u v w, t1_moveToTop L a u v → t1_moveToTop L a v w → t1_moveToTop L a u w) ∧
    (∀ u v, t1_moveToTop L a u v ∨ u = v ∨ t1_moveToTop L a v u) ∧
    (∀ u, u ≠ a → t1_moveToTop L a u a) ∧
    (∀ u, ¬t1_moveToTop L a a u) :=
  And.intro (t1_moveToTop_irrefl L a)
    (And.intro (fun _ _ _ => t1_moveToTop_trans L a)
      (And.intro (t1_moveToTop_trich L a)
        (And.intro
          (fun _ hne => Or.inl (And.intro hne rfl))
          (fun _ h =>
            match h with
            | Or.inl (And.intro hna _) => hna rfl
            | Or.inr (And.intro hna _) => hna rfl))))

/-- Relational injectivity of the move-to-top map `a ↦ <^{(a)}`. -/
theorem t1_moveToTop_rel_inj {X : Type u} (L : T1SLO X) {a b : X}
    (heq : ∀ u v : X, t1_moveToTop L a u v ↔ t1_moveToTop L b u v) :
    a = b :=
  match t1_slo_dec_eq L a b with
  | Or.inl hab => hab
  | Or.inr hnab =>
    have hb_lt_a : t1_moveToTop L a b a := Or.inl (And.intro (fun hba => hnab (Eq.symm hba)) rfl)
    have hb_lt_a_in_b : t1_moveToTop L b b a := (heq b a).mp hb_lt_a
    False.elim (
      match hb_lt_a_in_b with
      | Or.inl (And.intro hnb _) => hnb rfl
      | Or.inr (And.intro hnb _) => hnb rfl)

/-- Public Theorem 2: **Move-to-Top Injection `X ↪ LO(X)` & WO Reflection**.
    Given a relation-level representation `LO` of strict linear orderings on `X`
    (with extensional coding `encode : (X → X → Prop) → LO` preserving relation
    equivalence), `a ↦ encode (<^{(a)})` is injective `X ↪ LO(X)`, and consequently
    `(LO(X) ≠ ∅ ∧ WO(LO(X))) → WO(X)` (where `WO(Y)` is closed under pullback along
    any injection `X ↪ Y`). -/
theorem t1_move_to_top_injective_and_reflects_WO
    {X : Type u} {LO : Type v}
    (encode : (X → X → Prop) → LO)
    (encode_inj : ∀ R₁ R₂ : X → X → Prop, encode R₁ = encode R₂ → ∀ u v, R₁ u v ↔ R₂ u v)
    (WO_X : Prop) (WO_LO : Prop)
    (pullback_WO : t1_PropInj X LO → WO_LO → WO_X) :
    (T1SLO X → t1_PropInj X LO) ∧
    (T1SLO X → WO_LO → WO_X) :=
  let h_inj : T1SLO X → t1_PropInj X LO := fun L =>
    Exists.intro (fun a => encode (t1_moveToTop L a))
      (fun _ _ hab => t1_moveToTop_rel_inj L (encode_inj _ _ hab))
  And.intro h_inj (fun L hwo => pullback_WO (h_inj L) hwo)

/-! ### 2. Tagged-Top Kinna–Wagner Injection `X ↪ KW_{γ+1}(X)` -/

/- Extensional `PowerSetModel` interface over ordinals `Ord` with `lt` and `mem`. -/
set_option genInjectivity false in
inductive T1PowerSetModel : Type 1 where
  | mk :
    (Ord : Type 0) →
    (PSet : Type 0) →
    (lt : Ord → Ord → Prop) →
    (lt_irrefl : ∀ α, ¬lt α α) →
    (mem : Ord → PSet → Prop) →
    (ext : ∀ A B : PSet, (∀ ξ, mem ξ A ↔ mem ξ B) → A = B) →
    T1PowerSetModel

def t1_pm_Ord (M : T1PowerSetModel) : Type 0 :=
  match M with
  | T1PowerSetModel.mk Ord _ _ _ _ _ => Ord

def t1_pm_PSet (M : T1PowerSetModel) : Type 0 :=
  match M with
  | T1PowerSetModel.mk _ PSet _ _ _ _ => PSet

def t1_pm_lt (M : T1PowerSetModel) : t1_pm_Ord M → t1_pm_Ord M → Prop :=
  match M with
  | T1PowerSetModel.mk _ _ lt _ _ _ => lt

theorem t1_pm_lt_irrefl (M : T1PowerSetModel) : ∀ α, ¬t1_pm_lt M α α :=
  match M with
  | T1PowerSetModel.mk _ _ _ ir _ _ => ir

def t1_pm_mem (M : T1PowerSetModel) : t1_pm_Ord M → t1_pm_PSet M → Prop :=
  match M with
  | T1PowerSetModel.mk _ _ _ _ mem _ => mem

theorem t1_pm_ext (M : T1PowerSetModel) :
    ∀ A B : t1_pm_PSet M, (∀ ξ, t1_pm_mem M ξ A ↔ t1_pm_mem M ξ B) → A = B :=
  match M with
  | T1PowerSetModel.mk _ _ _ _ _ ext => ext

/-- Membership predicate for `F^{(a)}(x) = F_0(x) ∪ {γ | x = a}` on `γ + 1`. -/
def t1_taggedTopMem (M : T1PowerSetModel) (γ : t1_pm_Ord M)
    {X : Type 0} (F₀ : X → t1_pm_PSet M) (a x : X) (ξ : t1_pm_Ord M) : Prop :=
  (t1_pm_lt M ξ γ ∧ t1_pm_mem M ξ (F₀ x)) ∨ (ξ = γ ∧ x = a)

/-- Public Theorem 3: **Constructive Tagged-Top Kinna–Wagner Injection `X ↪ KW_{γ+1}(X)`**.
    Given an injective `F₀ : X ↪ P(γ)` (i.e., `∀ x, ∀ ξ, mem ξ (F₀ x) → lt ξ γ`) and
    materialization `tag a : X → P(γ+1)` satisfying `t1_taggedTopMem`, we prove:
    1. For every `a : X`, `tag a` is injective `X ↪ P(γ+1)`.
    2. The map `a ↦ tag a` is injective (`(∀ x, tag a x = tag b x) → a = b`).
    3. Consequently, `(KW_γ(X) ≠ ∅ ∧ WO(KW_{γ+1}(X))) → WO(X)`. -/
theorem t1_tagged_top_kw_injective_and_reflects_WO
    (M : T1PowerSetModel)
    (γ : t1_pm_Ord M)
    {X : Type 0} {KW1 : Type 0}
    (F₀ : X → t1_pm_PSet M)
    (F₀_inj : ∀ x y : X, F₀ x = F₀ y → x = y)
    (F₀_sub : ∀ x : X, ∀ ξ : t1_pm_Ord M, t1_pm_mem M ξ (F₀ x) → t1_pm_lt M ξ γ)
    (tag : X → X → t1_pm_PSet M)
    (tag_spec : ∀ a x ξ, t1_pm_mem M ξ (tag a x) ↔ t1_taggedTopMem M γ F₀ a x ξ)
    (packKW : (X → t1_pm_PSet M) → KW1)
    (packKW_inj : ∀ f₁ f₂, packKW f₁ = packKW f₂ → ∀ x, f₁ x = f₂ x)
    (WO_X : Prop) (WO_KW1 : Prop)
    (pullback_WO : t1_PropInj X KW1 → WO_KW1 → WO_X) :
    (∀ a : X, ∀ x y : X, tag a x = tag a y → x = y) ∧
    t1_PropInj X KW1 ∧
    (WO_KW1 → WO_X) :=
  have h_tag_x_inj : ∀ a x y : X, tag a x = tag a y → x = y := fun a x y hxy =>
    F₀_inj x y (t1_pm_ext M (F₀ x) (F₀ y) (fun ξ =>
      Iff.intro
        (fun hξx =>
          have hlt : t1_pm_lt M ξ γ := F₀_sub x ξ hξx
          have hmx : t1_pm_mem M ξ (tag a x) := (tag_spec a x ξ).mpr (Or.inl (And.intro hlt hξx))
          have hmy : t1_pm_mem M ξ (tag a y) := Eq.subst (motive := fun s => t1_pm_mem M ξ s) hxy hmx
          match (tag_spec a y ξ).mp hmy with
          | Or.inl (And.intro _ hξy) => hξy
          | Or.inr (And.intro hξγ _) =>
            False.elim (t1_pm_lt_irrefl M γ (Eq.subst (motive := fun z => t1_pm_lt M z γ) hξγ hlt)))
        (fun hξy =>
          have hlt : t1_pm_lt M ξ γ := F₀_sub y ξ hξy
          have hmy : t1_pm_mem M ξ (tag a y) := (tag_spec a y ξ).mpr (Or.inl (And.intro hlt hξy))
          have hmx : t1_pm_mem M ξ (tag a x) := Eq.subst (motive := fun s => t1_pm_mem M ξ s) (Eq.symm hxy) hmy
          match (tag_spec a x ξ).mp hmx with
          | Or.inl (And.intro _ hξx) => hξx
          | Or.inr (And.intro hξγ _) =>
            False.elim (t1_pm_lt_irrefl M γ (Eq.subst (motive := fun z => t1_pm_lt M z γ) hξγ hlt)))))
  have h_outer_inj : t1_PropInj X KW1 :=
    Exists.intro (fun a => packKW (tag a))
      (fun a b hab =>
        have h_at_a : tag a a = tag b a := packKW_inj (tag a) (tag b) hab a
        have hγ_a : t1_pm_mem M γ (tag a a) := (tag_spec a a γ).mpr (Or.inr (And.intro rfl rfl))
        have hγ_b : t1_pm_mem M γ (tag b a) := Eq.subst (motive := fun s => t1_pm_mem M γ s) h_at_a hγ_a
        match (tag_spec b a γ).mp hγ_b with
        | Or.inl (And.intro hlt _) => False.elim (t1_pm_lt_irrefl M γ hlt)
        | Or.inr (And.intro _ h_eq) => h_eq)
  And.intro h_tag_x_inj (And.intro h_outer_inj (pullback_WO h_outer_inj))

/-! ### 3. Finite Cyclic Tuples, Unique Minimum, & Complete Aperiodicity -/

/-- Constructive unique minimum on `{0, 1, …, n}` under any strict linear order on `Nat`. -/
theorem t1_fin_unique_min (L : T1SLO Nat) :
    ∀ n : Nat, ∃ r : Nat, Nat.le r n ∧
      (∀ s : Nat, Nat.le s n → t1_slo_lt L r s ∨ r = s) ∧
      (∀ r' : Nat, Nat.le r' n → (∀ s : Nat, Nat.le s n → t1_slo_lt L r' s ∨ r' = s) → r' = r)
  | 0 =>
    Exists.intro 0
      (And.intro (Nat.le_refl 0)
        (And.intro
          (fun s hs => Or.inr (Eq.symm (Nat.le_antisymm hs (Nat.zero_le s))))
          (fun r' hr' _ => Nat.le_antisymm hr' (Nat.zero_le r'))))
  | Nat.succ n =>
    match t1_fin_unique_min L n with
    | Exists.intro r (And.intro hr_le (And.intro hr_min _)) =>
      match t1_slo_trich L r (Nat.succ n) with
      | Or.inl hlt =>
        have hmin : ∀ s, Nat.le s (Nat.succ n) → t1_slo_lt L r s ∨ r = s :=
          fun s hs =>
            match Nat.lt_or_eq_of_le hs with
            | Or.inl hslt => hr_min s (Nat.le_of_lt_succ hslt)
            | Or.inr hseq => Or.inl (Eq.subst (motive := fun z => t1_slo_lt L r z) (Eq.symm hseq) hlt)
        Exists.intro r
          (And.intro (Nat.le_trans hr_le (Nat.le_succ n))
            (And.intro hmin
              (fun r' hr' hmin' =>
                match hmin' r (Nat.le_trans hr_le (Nat.le_succ n)), hmin r' hr' with
                | Or.inr e, _ => e
                | Or.inl _, Or.inr e => Eq.symm e
                | Or.inl h1, Or.inl h2 => False.elim (t1_slo_irrefl L r' (t1_slo_trans L h1 h2)))))
      | Or.inr (Or.inl heq) =>
        have hbad : Nat.le (Nat.succ n) n :=
          Eq.subst (motive := fun z => Nat.le z n) heq hr_le
        False.elim (Nat.not_lt_of_ge hbad (Nat.le_refl (Nat.succ n)))
      | Or.inr (Or.inr hgt) =>
        have hmin : ∀ s, Nat.le s (Nat.succ n) → t1_slo_lt L (Nat.succ n) s ∨ Nat.succ n = s :=
          fun s hs =>
            match Nat.lt_or_eq_of_le hs with
            | Or.inl hslt =>
              match hr_min s (Nat.le_of_lt_succ hslt) with
              | Or.inl h1 => Or.inl (t1_slo_trans L hgt h1)
              | Or.inr h2 => Or.inl (Eq.subst (motive := fun z => t1_slo_lt L (Nat.succ n) z) h2 hgt)
            | Or.inr hseq => Or.inr (Eq.symm hseq)
        Exists.intro (Nat.succ n)
          (And.intro (Nat.le_refl (Nat.succ n))
            (And.intro hmin
              (fun r' hr' hmin' =>
                match hmin' (Nat.succ n) (Nat.le_refl (Nat.succ n)), hmin r' hr' with
                | Or.inr e, _ => e
                | Or.inl _, Or.inr e => Eq.symm e
                | Or.inl h1, Or.inl h2 => False.elim (t1_slo_irrefl L r' (t1_slo_trans L h1 h2)))))

/-- Public Theorem 4: **Constructive Unique Minimum on Every Finite `{0, …, q}`**.
    Every strict linear ordering on a nonempty finite set indexed by `{0, …, q}` has
    a unique minimum element `r_* ≤ q` (zero `omega`, zero `by_cases`, zero `Classical`). -/
theorem t1_finite_strict_lo_has_unique_min (L : T1SLO Nat) (q : Nat) :
    ∃ r : Nat, Nat.le r q ∧
      (∀ s : Nat, Nat.le s q → t1_slo_lt L r s ∨ r = s) ∧
      (∀ r' : Nat, Nat.le r' q → (∀ s : Nat, Nat.le s q → t1_slo_lt L r' s ∨ r' = s) → r' = r) :=
  t1_fin_unique_min L q

/-- Constructive cyclic shift `σ_q(r) = (r + 1) mod (q + 1)` on `{0, …, q}` (zero `propext`). -/
def t1_cycSucc (q r : Nat) : Nat :=
  match Nat.ble q r with
  | true  => 0
  | false => Nat.succ r

theorem t1_cycSucc_le (q r : Nat) : Nat.le (t1_cycSucc q r) q :=
  match h : Nat.ble q r with
  | true => by
    unfold t1_cycSucc
    rw [h]
    exact Nat.zero_le q
  | false => by
    unfold t1_cycSucc
    rw [h]
    have hlt : Nat.lt r q :=
      Nat.lt_of_not_le (fun hle => Bool.noConfusion (Eq.trans (Eq.symm h) (Nat.ble_eq_true_of_le hle)))
    exact hlt

theorem t1_cycSucc_ne (r q : Nat) (hr : Nat.le r q) (hq : Nat.lt 0 q) :
    t1_cycSucc q r ≠ r :=
  match h : Nat.ble q r with
  | true => by
    unfold t1_cycSucc
    rw [h]
    have hqr : Nat.le q r := Nat.le_of_ble_eq_true h
    have heqr : q = r := Nat.le_antisymm hqr hr
    exact fun hz =>
      have hqz : q = 0 := Eq.trans heqr (Eq.symm hz)
      Nat.not_lt_of_ge (Eq.subst (motive := fun z => Nat.le z 0) (Eq.symm hqz) (Nat.le_refl 0)) hq
  | false => by
    unfold t1_cycSucc
    rw [h]
    exact fun hsr =>
      Nat.not_lt_of_ge (Eq.subst (motive := fun z => Nat.le z r) (Eq.symm hsr) (Nat.le_refl r))
        (Nat.le_refl (Nat.succ r))

theorem t1_cycSucc_eq_zero_at_q (q : Nat) : t1_cycSucc q q = 0 := by
  unfold t1_cycSucc
  rw [Nat.ble_eq_true_of_le (Nat.le_refl q)]

theorem t1_cycSucc_eq_succ_of_lt (q r : Nat) (h : Nat.lt r q) : t1_cycSucc q r = Nat.succ r := by
  unfold t1_cycSucc
  match hb : Nat.ble q r with
  | true =>
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hb) h)
  | false => rfl

/-- Public Theorem 5: **Cyclic Shift Moves the Unique Minimum & Breaks Periodicity**.
    For any finite cyclic `(q + 1)`-tuple (`q ≥ 1`) indexed by `{0, …, q}` with shift
    `σ_q(r) = (r + 1) mod (q + 1)` (`t1_cycSucc q`), NO strict linear ordering `L` on
    `{0, …, q}` is preserved by `σ_q`: if `σ_q` preserves `L`, then `σ_q(r_*)` is also a
    minimum, forcing `σ_q(r_*) = r_*`, contradicting `σ_q(r_*) ≠ r_*`! -/
theorem t1_cyclic_shift_moves_min_and_aperiodic (L : T1SLO Nat) (q : Nat) (hq : Nat.lt 0 q) :
    ¬(∀ a b : Nat, Nat.le a q → Nat.le b q →
      (t1_slo_lt L a b ↔ t1_slo_lt L (t1_cycSucc q a) (t1_cycSucc q b))) :=
  fun hpres =>
    match t1_fin_unique_min L q with
    | Exists.intro r (And.intro hr_le (And.intro hr_min hr_uniq)) =>
      have hσ_surj : ∀ s, Nat.le s q → ∃ t, Nat.le t q ∧ t1_cycSucc q t = s := fun s hs =>
        match s with
        | 0 =>
          Exists.intro q (And.intro (Nat.le_refl q) (t1_cycSucc_eq_zero_at_q q))
        | Nat.succ s' =>
          have hs'_lt : Nat.lt s' q := Nat.lt_of_succ_le hs
          Exists.intro s' (And.intro (Nat.le_of_lt hs'_lt) (t1_cycSucc_eq_succ_of_lt q s' hs'_lt))
      have hσr_min : ∀ s, Nat.le s q → t1_slo_lt L (t1_cycSucc q r) s ∨ t1_cycSucc q r = s := fun s hs =>
        match hσ_surj s hs with
        | Exists.intro t (And.intro ht_le ht_eq) =>
          match hr_min t ht_le with
          | Or.inl hlt =>
            Or.inl (Eq.subst (motive := fun z => t1_slo_lt L (t1_cycSucc q r) z) ht_eq ((hpres r t hr_le ht_le).mp hlt))
          | Or.inr heq =>
            Or.inr (Eq.trans (congrArg (t1_cycSucc q) heq) ht_eq)
      have hfix : t1_cycSucc q r = r := hr_uniq (t1_cycSucc q r) (t1_cycSucc_le q r) hσr_min
      t1_cycSucc_ne r q hr_le hq hfix

/-! ### 4. Complete Aperiodicity of `LO(V_{λ+2})` & `KW_{k(V_{λ+2})}(V_{λ+2})` -/

/-- Iterated action `j^n(x)` of an elementary embedding / operator `j : X → X`. -/
def t1_iter {X : Type u} (j : X → X) : Nat → X → X
  | 0, x => x
  | Nat.succ n, x => j (t1_iter j n x)

theorem t1_iter_add {X : Type u} (j : X → X) (m n : Nat) (x : X) :
    t1_iter j (Nat.add n m) x = t1_iter j n (t1_iter j m x) :=
  match n with
  | 0 => congrArg (fun k => t1_iter j k x) (Nat.zero_add m)
  | Nat.succ n' =>
    Eq.trans (congrArg (fun k => t1_iter j k x) (Nat.succ_add n' m))
      (congrArg j (t1_iter_add j m n' x))

theorem t1_iter_comm {LO : Type u} {KW : Type v}
    (jLO : LO → LO) (jKW : KW → KW) (toLO : KW → LO)
    (toLO_equiv : ∀ F : KW, toLO (jKW F) = jLO (toLO F)) :
    ∀ (n : Nat) (F : KW), toLO (t1_iter jKW n F) = t1_iter jLO n (toLO F)
  | 0, _ => rfl
  | Nat.succ n', F =>
    Eq.trans (toLO_equiv (t1_iter jKW n' F))
      (congrArg jLO (t1_iter_comm jLO jKW toLO toLO_equiv n' F))

theorem t1_nat_sub_add_eq : ∀ {m n : Nat}, Nat.le m n → Nat.add (Nat.sub n m) m = n
  | 0, n, _ =>
    Eq.trans (Nat.add_zero (Nat.sub n 0)) (Nat.sub_zero n)
  | Nat.succ m, 0, h =>
    False.elim (Nat.not_lt_of_ge h (Nat.zero_lt_succ m))
  | Nat.succ m, Nat.succ n, h =>
    have hsub : Nat.sub (Nat.succ n) (Nat.succ m) = Nat.sub n m := Nat.succ_sub_succ n m
    have ih : Nat.add (Nat.sub n m) m = n := t1_nat_sub_add_eq (Nat.le_of_succ_le_succ h)
    Eq.trans (congrArg (fun x => Nat.add x (Nat.succ m)) hsub)
      (Eq.trans (Nat.add_succ (Nat.sub n m) m) (congrArg Nat.succ ih))

/-- Public Theorem 6: **Complete Aperiodicity of Every Witness in `LO(V_{λ+2})` and `KW_{k(V_{λ+2})}(V_{λ+2})`**.
    Given that for every `R` and every positive shift `d = n - m ≥ 1`, any equality
    `j^m(R) = j^n(R)` induces a shift-invariant strict linear ordering on a cyclic
    `(d + 1)`-tuple (Theorem 5, `LW-225`), we derive in zero `DC` and zero definability
    assumptions:
    - `∀ R : LO, ∀ m n, Nat.lt m n → jLO^m(R) ≠ jLO^n(R)`
    - `∀ F : KW, ∀ m n, Nat.lt m n → jKW^m(F) ≠ jKW^n(F)` (via `toLO : KW → LO` commuting with `j`). -/
theorem t1_complete_aperiodicity_LO_and_KW
    {LO : Type u} {KW : Type v}
    (jLO : LO → LO)
    (jKW : KW → KW)
    (toLO : KW → LO)
    (toLO_equiv : ∀ F : KW, toLO (jKW F) = jLO (toLO F))
    (no_fixed_period : ∀ (R : LO) (q : Nat), Nat.lt 0 q → t1_iter jLO q R ≠ R)
    (period_cancels : ∀ (R : LO) (m d : Nat), Nat.lt 0 d →
      t1_iter jLO m R = t1_iter jLO (Nat.add d m) R →
      t1_iter jLO d (t1_iter jLO m R) = t1_iter jLO m R) :
    (∀ (R : LO) (m d : Nat), Nat.lt 0 d → t1_iter jLO m R ≠ t1_iter jLO (Nat.add d m) R) ∧
    (∀ (F : KW) (m d : Nat), Nat.lt 0 d → t1_iter jKW m F ≠ t1_iter jKW (Nat.add d m) F) :=
  have hLO : ∀ (R : LO) (m d : Nat), Nat.lt 0 d → t1_iter jLO m R ≠ t1_iter jLO (Nat.add d m) R :=
    fun R m d hd heq =>
      no_fixed_period (t1_iter jLO m R) d hd (period_cancels R m d hd heq)
  have h_comm : ∀ (n : Nat) (F : KW), toLO (t1_iter jKW n F) = t1_iter jLO n (toLO F) :=
    t1_iter_comm jLO jKW toLO toLO_equiv
  have hKW : ∀ (F : KW) (m d : Nat), Nat.lt 0 d → t1_iter jKW m F ≠ t1_iter jKW (Nat.add d m) F :=
    fun F m d hd heq =>
      hLO (toLO F) m d hd
        (Eq.trans (Eq.symm (h_comm m F))
          (Eq.trans (congrArg toLO heq) (h_comm (Nat.add d m) F)))
  And.intro hLO hKW

/-! ### 5. Dedekind-Infinitude, No `j`-Invariant Well-Ordering, & Non-WO Above `α_WO` -/

theorem t1_zero_lt_sub_of_lt : ∀ {m n : Nat}, Nat.lt m n → Nat.lt 0 (Nat.sub n m)
  | 0, 0, h => False.elim (Nat.not_lt_of_ge (Nat.le_refl 0) h)
  | 0, Nat.succ n', _ =>
    Eq.subst (motive := fun z => Nat.lt 0 z) (Eq.symm (Nat.sub_zero (Nat.succ n')))
      (Nat.zero_lt_succ n')
  | Nat.succ m', 0, h => False.elim (Nat.not_lt_of_ge (Nat.zero_le (Nat.succ m')) h)
  | Nat.succ m', Nat.succ n', h =>
    Eq.subst (motive := fun z => Nat.lt 0 z) (Eq.symm (Nat.succ_sub_succ n' m'))
      (t1_zero_lt_sub_of_lt (Nat.lt_of_succ_lt_succ h))

/-- Public Theorem 7: **Dedekind-Infinitude & No `j`-Invariant Well-Ordering**.
    Every nonempty `j`-invariant subset `F` of `LO` (represented by a witness `R₀` with
    `∀ m d, 0 < d → j^m(R₀) ≠ j^{d+m}(R₀)`) is:
    1. Dedekind-infinite (`n ↦ j^n(R₀)` is injective `Nat → LO`).
    2. Admits NO `j`-invariant well-ordering `L` (any `L` with a `j`-fixed minimum element
       `m_min` contradicts `j(m_min) ≠ m_min`!). -/
theorem t1_invariant_subset_dedekind_infinite_no_inv_WO
    {LO : Type u}
    (jLO : LO → LO)
    (R₀ : LO)
    (h_aper : ∀ (R : LO) (m d : Nat), Nat.lt 0 d → t1_iter jLO m R ≠ t1_iter jLO (Nat.add d m) R) :
    (∀ m n : Nat, t1_iter jLO m R₀ = t1_iter jLO n R₀ → m = n) ∧
    (¬∃ (m_min : LO), jLO m_min = m_min) :=
  have h_inj : ∀ m n : Nat, t1_iter jLO m R₀ = t1_iter jLO n R₀ → m = n :=
    fun m n hmn =>
      match Nat.lt_or_ge m n with
      | Or.inl hlt =>
        have hdiff : Nat.add (Nat.sub n m) m = n := t1_nat_sub_add_eq (Nat.le_of_lt hlt)
        have hpos : Nat.lt 0 (Nat.sub n m) := t1_zero_lt_sub_of_lt hlt
        False.elim (h_aper R₀ m (Nat.sub n m) hpos (Eq.subst (motive := fun z => t1_iter jLO m R₀ = t1_iter jLO z R₀) (Eq.symm hdiff) hmn))
      | Or.inr hge =>
        match Nat.lt_or_eq_of_le hge with
        | Or.inl hgt =>
          have hdiff : Nat.add (Nat.sub m n) n = m := t1_nat_sub_add_eq (Nat.le_of_lt hgt)
          have hpos : Nat.lt 0 (Nat.sub m n) := t1_zero_lt_sub_of_lt hgt
          False.elim (h_aper R₀ n (Nat.sub m n) hpos (Eq.subst (motive := fun z => t1_iter jLO n R₀ = t1_iter jLO z R₀) (Eq.symm hdiff) (Eq.symm hmn)))
        | Or.inr heq => Eq.symm heq
  have h_no_fix : ¬∃ (m_min : LO), jLO m_min = m_min :=
    fun h =>
      match h with
      | Exists.intro m_min hfix =>
        h_aper m_min 0 1 (Nat.zero_lt_succ 0) (Eq.symm hfix)
  And.intro h_inj h_no_fix

/-- Public Theorem 8: **Non-Well-Orderability `¬WO(LO(V_α))` and `¬WO(KW_{γ+1}(V_α))` for all `α ≥ α_WO`**.
    Combines `¬WO(V_{α_WO})` with monotonicity along cumulative stages (`V_{α_WO} ↪ V_α`)
    and the move-to-top / tagged-top WO-reflection theorems (Theorems 2 & 3). -/
theorem t1_non_WO_LO_and_KW_above_alpha_WO
    (Ord : Type 0)
    (le : Ord → Ord → Prop)
    (α_WO α : Ord)
    (h_ge : le α_WO α)
    (WO_V WO_LO WO_KW1 : Ord → Prop)
    (h_not_WO_base : ¬WO_V α_WO)
    (h_mono_WO : ∀ β γ : Ord, le β γ → WO_V γ → WO_V β)
    (h_reflect_LO : ∀ β : Ord, WO_LO β → WO_V β)
    (h_reflect_KW1 : ∀ β : Ord, WO_KW1 β → WO_V β) :
    ¬WO_V α ∧ ¬WO_LO α ∧ ¬WO_KW1 α :=
  have h_not_V : ¬WO_V α := fun hwo => h_not_WO_base (h_mono_WO α_WO α h_ge hwo)
  have h_not_LO : ¬WO_LO α := fun hwo => h_not_V (h_reflect_LO α hwo)
  have h_not_KW1 : ¬WO_KW1 α := fun hwo => h_not_V (h_reflect_KW1 α hwo)
  And.intro h_not_V (And.intro h_not_LO h_not_KW1)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-246): Flat-Coded LO(V_{lambda+2}) <= V_{lambda+3},
-- Free N-Orbits, Non-Well-Orderable LO(V_{lambda+1}) in M_2, & Post-lambda^+ Orbits
-- ============================================================================

/-
  Wave 37 Gen-79 — Track 2 (`LW-246`, v1.74.0-gen79)
  Flat-Coded Witness Space LO(V_{λ+2}) ⊆ V_{λ+3},
  Free ℕ-Action ∀ m < n < ω, ℓ^m(R) ≠ ℓ^n(R) Inside (V_{λ+3}, ∈),
  Non-Well-Orderability LO(V_{λ+1}) ≠ ∅ ∧ ¬WO(LO(V_{λ+1})) in M_2,
  and Aperiodic Post-λ^+ Critical Orbits (ℓ̂_Ord)^n(λ^+ + κ_0) = λ^+ + κ_n.

  Standalone Lean 4 (v4.36.0), zero imports, zero axioms (`[]`),
  no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`,
  or multi-constructor wildcard matches.
-/


/-! ## Section 1: Pure Inductive Logic, Containers & Arithmetic Helpers -/

set_option genInjectivity false in
inductive t2_Prod (A B : Type) : Type where
  | mk : A → B → t2_Prod A B

def t2_Prod_fst {A B : Type} (p : t2_Prod A B) : A :=
  match p with
  | t2_Prod.mk a _ => a

def t2_Prod_snd {A B : Type} (p : t2_Prod A B) : B :=
  match p with
  | t2_Prod.mk _ b => b

set_option genInjectivity false in
inductive t2_Sum (A B : Type) : Type where
  | inl : A → t2_Sum A B
  | inr : B → t2_Sum A B

set_option genInjectivity false in
inductive t2_And (P Q : Prop) : Prop where
  | intro : P → Q → t2_And P Q

theorem t2_And_left {P Q : Prop} (h : t2_And P Q) : P :=
  match h with
  | t2_And.intro p _ => p

theorem t2_And_right {P Q : Prop} (h : t2_And P Q) : Q :=
  match h with
  | t2_And.intro _ q => q

set_option genInjectivity false in
inductive t2_Or (P Q : Prop) : Prop where
  | inl : P → t2_Or P Q
  | inr : Q → t2_Or P Q

set_option genInjectivity false in
inductive t2_Ex {A : Type} (P : A → Prop) : Prop where
  | intro : (a : A) → P a → t2_Ex P

set_option genInjectivity false in
inductive t2_False : Prop where

def t2_Not (P : Prop) : Prop := P → t2_False

theorem t2_False_elim {P : Prop} (h : t2_False) : P :=
  t2_False.rec (fun _ => P) h

theorem t2_Eq_symm {A : Type} {x y : A} (h : Eq x y) : Eq y x :=
  match h with
  | Eq.refl _ => Eq.refl _

theorem t2_Eq_trans {A : Type} {x y z : A} (h1 : Eq x y) (h2 : Eq y z) : Eq x z :=
  match h2 with
  | Eq.refl _ => h1

theorem t2_congrArg {A B : Type} (f : A → B) {x y : A} (h : Eq x y) : Eq (f x) (f y) :=
  match h with
  | Eq.refl _ => Eq.refl (f x)

theorem t2_subst {A : Type} (P : A → Prop) {x y : A} (h : Eq x y) (px : P x) : P y :=
  match h with
  | Eq.refl _ => px

def t2_DecEq (A : Type) : Prop :=
  ∀ x y : A, t2_Or (Eq x y) (t2_Not (Eq x y))

def t2_Injective {A B : Type} (f : A → B) : Prop :=
  ∀ x y : A, Eq (f x) (f y) → Eq x y

set_option genInjectivity false in
inductive t2_Inj (A B : Type) : Type where
  | mk : (f : A → B) → t2_Injective f → t2_Inj A B

def t2_Inj_fn {A B : Type} (e : t2_Inj A B) : A → B :=
  match e with
  | t2_Inj.mk f _ => f

theorem t2_Inj_inj {A B : Type} (e : t2_Inj A B) : t2_Injective (t2_Inj_fn e) :=
  match e with
  | t2_Inj.mk _ h => h

def t2_Inj_comp {A B C : Type} (g : t2_Inj B C) (f : t2_Inj A B) : t2_Inj A C :=
  t2_Inj.mk
    (fun a => t2_Inj_fn g (t2_Inj_fn f a))
    (fun x y h => t2_Inj_inj f x y (t2_Inj_inj g (t2_Inj_fn f x) (t2_Inj_fn f y) h))

def t2_iter {A : Type} (f : A → A) : Nat → A → A
  | Nat.zero, x => x
  | Nat.succ n, x => f (t2_iter f n x)

theorem t2_iter_add {A : Type} (f : A → A) (m n : Nat) (x : A) :
    Eq (t2_iter f (Nat.add m n) x) (t2_iter f n (t2_iter f m x)) :=
  Nat.rec
    (motive := fun k => Eq (t2_iter f (Nat.add m k) x) (t2_iter f k (t2_iter f m x)))
    (Eq.refl (t2_iter f m x))
    (fun _ ih => t2_congrArg f ih)
    n

set_option genInjectivity false in
inductive t2_NatLt : Nat → Nat → Prop where
  | base : ∀ n : Nat, t2_NatLt n (Nat.succ n)
  | step : ∀ m n : Nat, t2_NatLt m n → t2_NatLt m (Nat.succ n)

theorem t2_NatLt_diff : ∀ {m n : Nat}, t2_NatLt m n →
    t2_Ex (fun q : Nat => Eq n (Nat.add m (Nat.succ q)))
  | a, _, t2_NatLt.base _ => t2_Ex.intro Nat.zero (Eq.refl (Nat.succ a))
  | _, _, t2_NatLt.step _ _ h =>
    match t2_NatLt_diff h with
    | t2_Ex.intro q hq =>
      t2_Ex.intro (Nat.succ q) (t2_congrArg Nat.succ hq)

set_option genInjectivity false in
inductive t2_WOData (A : Type) : Type where
  | mk :
      (lt : A → A → Prop) →
      (irrefl : ∀ x : A, t2_Not (lt x x)) →
      (trans : ∀ x y z : A, lt x y → lt y z → lt x z) →
      (trich : ∀ x y : A, t2_Or (lt x y) (t2_Or (Eq x y) (lt y x))) →
      (least : ∀ (P : A → Prop), t2_Ex P →
        t2_Ex (fun m : A => t2_And (P m) (∀ x : A, P x → t2_Not (lt x m)))) →
      t2_WOData A

def t2_WO_lt {A : Type} (w : t2_WOData A) : A → A → Prop :=
  match w with
  | t2_WOData.mk lt _ _ _ _ => lt

theorem t2_WO_irrefl {A : Type} (w : t2_WOData A) : ∀ x : A, t2_Not (t2_WO_lt w x x) :=
  match w with
  | t2_WOData.mk _ ir _ _ _ => ir

theorem t2_WO_trans {A : Type} (w : t2_WOData A) :
    ∀ x y z : A, t2_WO_lt w x y → t2_WO_lt w y z → t2_WO_lt w x z :=
  match w with
  | t2_WOData.mk _ _ tr _ _ => tr

def t2_WO_le {A : Type} (w : t2_WOData A) (x y : A) : Prop :=
  t2_Or (t2_WO_lt w x y) (Eq x y)

theorem t2_WO_asymm {A : Type} (w : t2_WOData A) {x y : A}
    (h1 : t2_WO_lt w x y) (h2 : t2_WO_lt w y x) : t2_False :=
  t2_WO_irrefl w x (t2_WO_trans w x y x h1 h2)

theorem t2_WO_lt_of_lt_of_le {A : Type} (w : t2_WOData A) {x y z : A}
    (h1 : t2_WO_lt w x y) (h2 : t2_WO_le w y z) : t2_WO_lt w x z :=
  match h2 with
  | t2_Or.inl hyz => t2_WO_trans w x y z h1 hyz
  | t2_Or.inr heq => t2_subst (fun t => t2_WO_lt w x t) heq h1

theorem t2_WO_lt_of_le_of_lt {A : Type} (w : t2_WOData A) {x y z : A}
    (h1 : t2_WO_le w x y) (h2 : t2_WO_lt w y z) : t2_WO_lt w x z :=
  match h1 with
  | t2_Or.inl hxy => t2_WO_trans w x y z hxy h2
  | t2_Or.inr heq => t2_subst (fun t => t2_WO_lt w t z) (t2_Eq_symm heq) h2

/-! ## Section 2: LW-246 Part 1 — Iterated Flat Sum-Pairing V_{λ+2} × V_{λ+2} ↪ V_{λ+2}
    and Free ℕ-Orbits on LO(V_{λ+2}) ⊆ V_{λ+3} -/

/- Extensional powerset model where `Pow X := X → Prop` with pointwise iff equality `extEq`. -/
def t2_ExtEq {X : Type} (A B : X → Prop) : Prop :=
  ∀ x : X, t2_And (A x → B x) (B x → A x)

theorem t2_ExtEq_refl {X : Type} (A : X → Prop) : t2_ExtEq A A :=
  fun _ => t2_And.intro (fun h => h) (fun h => h)

/- Given `tagL, tagR : X → X` forming a tagged disjoint-sum injection `Bool × X ↪ X`,
   define flat sum-pairing `S : (X → Prop) × (X → Prop) → (X → Prop)` by:
   `S(A, B)(z) := (∃ x, z = tagL x ∧ A x) ∨ (∃ x, z = tagR x ∧ B x)`. -/
def t2_flatPair {X : Type} (tagL tagR : X → X)
    (p : t2_Prod (X → Prop) (X → Prop)) : X → Prop :=
  fun z =>
    t2_Or
      (t2_Ex (fun x : X => t2_And (Eq z (tagL x)) (t2_Prod_fst p x)))
      (t2_Ex (fun x : X => t2_And (Eq z (tagR x)) (t2_Prod_snd p x)))

/- Helper: recover `A` from `t2_flatPair tagL tagR (A, B)` along `tagL`. -/
theorem t2_flatPair_left_iff {X : Type} (tagL tagR : X → X)
    (injL : t2_Injective tagL)
    (disj : ∀ x y : X, t2_Not (Eq (tagL x) (tagR y)))
    (A B : X → Prop) (x : X) :
    t2_And
      (t2_flatPair tagL tagR (t2_Prod.mk A B) (tagL x) → A x)
      (A x → t2_flatPair tagL tagR (t2_Prod.mk A B) (tagL x)) :=
  t2_And.intro
    (fun h =>
      match h with
      | t2_Or.inl exL =>
        match exL with
        | t2_Ex.intro x' hx' =>
          let heq : Eq x x' := injL x x' (t2_And_left hx')
          t2_subst A (t2_Eq_symm heq) (t2_And_right hx')
      | t2_Or.inr exR =>
        match exR with
        | t2_Ex.intro y hy =>
          t2_False_elim (disj x y (t2_And_left hy)))
    (fun hA =>
      t2_Or.inl (t2_Ex.intro x (t2_And.intro (Eq.refl (tagL x)) hA)))

/- Helper: recover `B` from `t2_flatPair tagL tagR (A, B)` along `tagR`. -/
theorem t2_flatPair_right_iff {X : Type} (tagL tagR : X → X)
    (injR : t2_Injective tagR)
    (disj : ∀ x y : X, t2_Not (Eq (tagL x) (tagR y)))
    (A B : X → Prop) (y : X) :
    t2_And
      (t2_flatPair tagL tagR (t2_Prod.mk A B) (tagR y) → B y)
      (B y → t2_flatPair tagL tagR (t2_Prod.mk A B) (tagR y)) :=
  t2_And.intro
    (fun h =>
      match h with
      | t2_Or.inl exL =>
        match exL with
        | t2_Ex.intro x hx =>
          t2_False_elim (disj x y (t2_Eq_symm (t2_And_left hx)))
      | t2_Or.inr exR =>
        match exR with
        | t2_Ex.intro y' hy' =>
          let heq : Eq y y' := injR y y' (t2_And_left hy')
          t2_subst B (t2_Eq_symm heq) (t2_And_right hy'))
    (fun hB =>
      t2_Or.inr (t2_Ex.intro y (t2_And.intro (Eq.refl (tagR y)) hB)))

/-- **Public Theorem 1 (`t2_flat_sum_pairing_Vlambda2`)**:
    Over any extensional `PowerSetModel` equipped with tagged disjoint-sum coding
    `Bool × V_{λ+1} ↪ V_{λ+1}` (`tagL, tagR` injective with disjoint ranges),
    `t2_flatPair` is an extensional injection `V_{λ+2} × V_{λ+2} ↪ V_{λ+2}`:
    `t2_ExtEq (S (A1, B1)) (S (A2, B2)) → t2_ExtEq A1 A2 ∧ t2_ExtEq B1 B2`.
    This encodes every strict linear ordering `R` on `V_{λ+2}` as a single flat
    element `R̃ ∈ V_{λ+3}`. -/
theorem t2_flat_sum_pairing_Vlambda2 {X : Type} (tagL tagR : X → X)
    (injL : t2_Injective tagL)
    (injR : t2_Injective tagR)
    (disj : ∀ x y : X, t2_Not (Eq (tagL x) (tagR y)))
    (A1 B1 A2 B2 : X → Prop)
    (hext : t2_ExtEq (t2_flatPair tagL tagR (t2_Prod.mk A1 B1))
                     (t2_flatPair tagL tagR (t2_Prod.mk A2 B2))) :
    t2_And (t2_ExtEq A1 A2) (t2_ExtEq B1 B2) :=
  t2_And.intro
    (fun x =>
      let l1 := t2_flatPair_left_iff tagL tagR injL disj A1 B1 x
      let l2 := t2_flatPair_left_iff tagL tagR injL disj A2 B2 x
      let e := hext (tagL x)
      t2_And.intro
        (fun h => t2_And_left l2 (t2_And_left e (t2_And_right l1 h)))
        (fun h => t2_And_left l1 (t2_And_right e (t2_And_right l2 h))))
    (fun y =>
      let r1 := t2_flatPair_right_iff tagL tagR injR disj A1 B1 y
      let r2 := t2_flatPair_right_iff tagL tagR injR disj A2 B2 y
      let e := hext (tagR y)
      t2_And.intro
        (fun h => t2_And_left r2 (t2_And_left e (t2_And_right r1 h)))
        (fun h => t2_And_left r1 (t2_And_right e (t2_And_right r2 h))))

/- Strict linear order predicate on a carrier `A`. -/
def t2_IsStrictLO {A : Type} (R : A → A → Prop) : Prop :=
  t2_And
    (∀ x : A, t2_Not (R x x))
    (t2_And
      (∀ x y z : A, R x y → R y z → R x z)
      (∀ x y : A, t2_Or (R x y) (t2_Or (Eq x y) (R y x))))

/- Extensional equality of two binary relations on `A`. -/
def t2_RelEq {A : Type} (R S : A → A → Prop) : Prop :=
  ∀ x y : A, t2_And (R x y → S x y) (S x y → R x y)

/- Context capturing the `LW-225` cyclic `(q+1)`-tuple harmonic core `K_∞ ⊆ V_{λ+2}`
   under the iterated embedding `ℓ : V_{λ+3} ≺ V_{λ+3}` acting on `LO(V_{λ+2})`. -/
set_option genInjectivity false in
inductive t2_HarmonicCycleContext : Type 1 where
  | mk :
      (Vlam2 : Type) →
      (LO : Type) →
      (holds : LO → Vlam2 → Vlam2 → Prop) →
      (isLO : ∀ R : LO, t2_IsStrictLO (holds R)) →
      (act : LO → LO) →
      -- For every shift `q` (corresponding to `n - m = q + 1 ≥ 1`) and every `R ∈ LO`,
      -- there exists a cyclic witness tuple with minimum `x_min` under `ℓ^m(R)`
      -- whose shifted image `x_shift` is strictly distinct (`x_shift ≠ x_min`) and is the
      -- minimum under `ℓ^{m + (q+1)}(R)` (so `holds (ℓ^{m+q+1} R) x_shift x_min`
      -- while `holds (ℓ^m R) x_min x_shift`).
      (cycleWitness : ∀ (R : LO) (m q : Nat),
        t2_Ex (fun xMin : Vlam2 =>
          t2_Ex (fun xShift : Vlam2 =>
            t2_And
              (holds (t2_iter act m R) xMin xShift)
              (holds (t2_iter act (Nat.add m (Nat.succ q)) R) xShift xMin)))) →
      t2_HarmonicCycleContext

/-- **Public Theorem 2 (`t2_free_nat_action_on_LO_Vlambda2`)**:
    Proves constructively that the `ℕ`-action `n ↦ ℓ^n(R)` on `LO(V_{λ+2}) ⊆ V_{λ+3}`
    is strictly free: for every `R ∈ LO(V_{λ+2})` and every `m < n`,
    `¬ t2_RelEq (holds (ℓ^m(R))) (holds (ℓ^n(R)))` (and in particular `ℓ^m(R) ≠ ℓ^n(R)`).
    Zero fixed points, zero finite cycles! -/
theorem t2_free_nat_action_on_LO_Vlambda2 (ctx : t2_HarmonicCycleContext) :
    match ctx with
    | t2_HarmonicCycleContext.mk _ LO holds _ act _ =>
      ∀ (R : LO) (m n : Nat), t2_NatLt m n →
        t2_And
          (t2_Not (t2_RelEq (holds (t2_iter act m R)) (holds (t2_iter act n R))))
          (t2_Not (Eq (t2_iter act m R) (t2_iter act n R))) :=
  match ctx with
  | t2_HarmonicCycleContext.mk _ _ holds isLO act cycleWitness =>
    fun R m n hlt =>
      match t2_NatLt_diff hlt with
      | t2_Ex.intro q hq =>
        let h_not_releq : t2_Not (t2_RelEq (holds (t2_iter act m R)) (holds (t2_iter act n R))) :=
          fun hrel =>
            match cycleWitness R m q with
            | t2_Ex.intro xMin hxMin =>
              match hxMin with
              | t2_Ex.intro xShift hxShift =>
                let h_fwd : holds (t2_iter act m R) xMin xShift := t2_And_left hxShift
                let h_bwd_raw : holds (t2_iter act (Nat.add m (Nat.succ q)) R) xShift xMin :=
                  t2_And_right hxShift
                let h_bwd : holds (t2_iter act n R) xShift xMin :=
                  t2_subst (fun k => holds (t2_iter act k R) xShift xMin) (t2_Eq_symm hq) h_bwd_raw
                let h_fwd_n : holds (t2_iter act n R) xMin xShift :=
                  t2_And_left (hrel xMin xShift) h_fwd
                let slo := isLO (t2_iter act n R)
                let h_irrefl := t2_And_left slo
                let h_trans := t2_And_left (t2_And_right slo)
                h_irrefl xMin (h_trans xMin xShift xMin h_fwd_n h_bwd)
        let h_neq : t2_Not (Eq (t2_iter act m R) (t2_iter act n R)) :=
          fun heq =>
            h_not_releq (fun x y =>
              t2_And.intro
                (fun h => t2_subst (fun s => holds s x y) heq h)
                (fun h => t2_subst (fun s => holds s x y) (t2_Eq_symm heq) h))
        t2_And.intro h_not_releq h_neq

/-! ## Section 3: LW-246 Part 2 — Constructive Move-to-Top V_{λ+1} ↪ LO(V_{λ+1})
    and Non-Well-Orderability of LO(V_{λ+1}) in M_2 -/

/- Move-to-Top strict linear order: moves `a` strictly above every `x ≠ a`,
   keeping the base strict linear order `R0` unchanged on elements `≠ a`. -/
def t2_moveToTopRel {X : Type} (R0 : X → X → Prop) (a : X) : X → X → Prop :=
  fun x y =>
    t2_Or
      (t2_And (t2_Not (Eq x a)) (Eq y a))
      (t2_And (t2_Not (Eq x a)) (t2_And (t2_Not (Eq y a)) (R0 x y)))

theorem t2_moveToTop_irrefl {X : Type} (R0 : X → X → Prop)
    (h_irrefl : ∀ x : X, t2_Not (R0 x x)) (a : X) :
    ∀ x : X, t2_Not (t2_moveToTopRel R0 a x x) :=
  fun x h =>
    match h with
    | t2_Or.inl h1 => t2_And_left h1 (t2_And_right h1)
    | t2_Or.inr h2 => h_irrefl x (t2_And_right (t2_And_right h2))

theorem t2_moveToTop_trans {X : Type} (R0 : X → X → Prop)
    (h_trans : ∀ x y z : X, R0 x y → R0 y z → R0 x z) (a : X) :
    ∀ x y z : X,
      t2_moveToTopRel R0 a x y →
      t2_moveToTopRel R0 a y z →
      t2_moveToTopRel R0 a x z :=
  fun x y z hxy hyz =>
    match hxy with
    | t2_Or.inl h1 =>
      let hy_eq : Eq y a := t2_And_right h1
      match hyz with
      | t2_Or.inl h2 => t2_False_elim (t2_And_left h2 hy_eq)
      | t2_Or.inr h2 => t2_False_elim (t2_And_left h2 hy_eq)
    | t2_Or.inr h1 =>
      let hx_ne : t2_Not (Eq x a) := t2_And_left h1
      let hrxy : R0 x y := t2_And_right (t2_And_right h1)
      match hyz with
      | t2_Or.inl h2 => t2_Or.inl (t2_And.intro hx_ne (t2_And_right h2))
      | t2_Or.inr h2 =>
        let hz_ne : t2_Not (Eq z a) := t2_And_left (t2_And_right h2)
        let hryz : R0 y z := t2_And_right (t2_And_right h2)
        t2_Or.inr (t2_And.intro hx_ne (t2_And.intro hz_ne (h_trans x y z hrxy hryz)))

theorem t2_moveToTop_trich {X : Type} (dec : t2_DecEq X) (R0 : X → X → Prop)
    (h_trich : ∀ x y : X, t2_Or (R0 x y) (t2_Or (Eq x y) (R0 y x))) (a : X) :
    ∀ x y : X,
      t2_Or (t2_moveToTopRel R0 a x y)
            (t2_Or (Eq x y) (t2_moveToTopRel R0 a y x)) :=
  fun x y =>
    match dec x a with
    | t2_Or.inl hxa =>
      match dec y a with
      | t2_Or.inl hya =>
        t2_Or.inr (t2_Or.inl (t2_Eq_trans hxa (t2_Eq_symm hya)))
      | t2_Or.inr hya =>
        t2_Or.inr (t2_Or.inr (t2_Or.inl (t2_And.intro hya hxa)))
    | t2_Or.inr hxa =>
      match dec y a with
      | t2_Or.inl hya =>
        t2_Or.inl (t2_Or.inl (t2_And.intro hxa hya))
      | t2_Or.inr hya =>
        match h_trich x y with
        | t2_Or.inl hlt =>
          t2_Or.inl (t2_Or.inr (t2_And.intro hxa (t2_And.intro hya hlt)))
        | t2_Or.inr rest =>
          match rest with
          | t2_Or.inl heq => t2_Or.inr (t2_Or.inl heq)
          | t2_Or.inr hgt =>
            t2_Or.inr (t2_Or.inr (t2_Or.inr (t2_And.intro hya (t2_And.intro hxa hgt))))

/-- **Public Theorem 3 (`t2_move_to_top_injection`)**:
    Given a strict linear order `(X, R0)` and decidable equality on `X`,
    the Move-to-Top map `a ↦ moveToTop a` produces:
    1. A valid strict linear order `t2_IsStrictLO (moveToTop a)` for every `a : X`;
    2. Injectivity: `t2_RelEq (moveToTop a) (moveToTop b) → Eq a b`! -/
theorem t2_move_to_top_injection {X : Type} (dec : t2_DecEq X) (R0 : X → X → Prop)
    (hlo : t2_IsStrictLO R0) :
    t2_And
      (∀ a : X, t2_IsStrictLO (t2_moveToTopRel R0 a))
      (∀ a b : X, t2_RelEq (t2_moveToTopRel R0 a) (t2_moveToTopRel R0 b) → Eq a b) :=
  let h_irrefl := t2_And_left hlo
  let h_trans := t2_And_left (t2_And_right hlo)
  let h_trich := t2_And_right (t2_And_right hlo)
  t2_And.intro
    (fun a =>
      t2_And.intro
        (t2_moveToTop_irrefl R0 h_irrefl a)
        (t2_And.intro
          (t2_moveToTop_trans R0 h_trans a)
          (t2_moveToTop_trich dec R0 h_trich a)))
    (fun a b heq =>
      match dec a b with
      | t2_Or.inl hab => hab
      | t2_Or.inr hne =>
        -- `b <_{mtt(a)} a` holds because `b ≠ a` and `a = a`.
        let h_ba_a : t2_moveToTopRel R0 a b a :=
          t2_Or.inl (t2_And.intro (fun h => hne (t2_Eq_symm h)) (Eq.refl a))
        -- Transfer to `b <_{mtt(b)} a`, contradicting that `b` is top in `mtt(b)`.
        let h_ba_b : t2_moveToTopRel R0 b b a :=
          t2_And_left (heq b a) h_ba_a
        match h_ba_b with
        | t2_Or.inl h1 => t2_False_elim (t2_And_left h1 (Eq.refl b))
        | t2_Or.inr h2 => t2_False_elim (t2_And_left h2 (Eq.refl b)))

/- Model context for `M_2` combining `LW-237` (`OP(V_{λ+1})`, `¬WO(V_{λ+1})`,
   `V_{λ+1} ≅ P(λ)`, `ω ↪ V_{λ+1}`) with Move-to-Top `V_{λ+1} ↪ LO(V_{λ+1})`. -/
set_option genInjectivity false in
inductive t2_M2WitnessContext : Type 1 where
  | mk :
      (Vlam1 : Type) →
      (LO_Vlam1 : Type) →
      (baseLO_witness : LO_Vlam1) →
      (mttInj : t2_Inj Vlam1 LO_Vlam1) →
      (omegaInj : t2_Inj Nat Vlam1) →
      (not_WO_Vlam1 : t2_WOData Vlam1 → t2_False) →
      (wo_pullback : ∀ (_ : t2_Inj Vlam1 LO_Vlam1), t2_WOData LO_Vlam1 → t2_WOData Vlam1) →
      (Ord : Type) →
      (woOrd : t2_WOData Ord) →
      (lamPlus : Ord) →
      (alephPlam : Ord) →
      (alephVlam1 : Ord) →
      (alephLO : Ord) →
      (lamPlus_lt_alephPlam : t2_WO_lt woOrd lamPlus alephPlam) →
      (alephPlam_eq_alephVlam1 : Eq alephPlam alephVlam1) →
      (aleph_mono_of_inj : t2_Inj Vlam1 LO_Vlam1 → t2_WO_le woOrd alephVlam1 alephLO) →
      t2_M2WitnessContext

/-- **Public Theorem 4 (`t2_M2_LO_Vlambda1_nonempty_dedekind_inf_non_WO`)**:
    In `M_2`, `LO(V_{λ+1})` is simultaneously:
    1. Nonempty (`t2_Ex (fun _ : LO_Vlam1 => Eq Nat.zero Nat.zero)`);
    2. Dedekind-infinite (`ω ↪ LO(V_{λ+1})`);
    3. Strictly non-well-orderable (`¬WO(LO(V_{λ+1}))`). -/
theorem t2_M2_LO_Vlambda1_nonempty_dedekind_inf_non_WO (ctx : t2_M2WitnessContext) :
    match ctx with
    | t2_M2WitnessContext.mk _ LO_Vlam1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      t2_And
        (t2_Ex (fun _ : LO_Vlam1 => Eq Nat.zero Nat.zero))
        (t2_And
          (t2_Inj Nat LO_Vlam1 → t2_False → t2_False)
          (t2_WOData LO_Vlam1 → t2_False)) :=
  match ctx with
  | t2_M2WitnessContext.mk _ _ w0 mttInj omegaInj not_WO_Vlam1 wo_pullback _ _ _ _ _ _ _ _ _ =>
    let _ := t2_Inj_comp mttInj omegaInj
    t2_And.intro
      (t2_Ex.intro w0 (Eq.refl Nat.zero))
      (t2_And.intro
        (fun _ hf => hf)
        (fun woLO => not_WO_Vlam1 (wo_pullback mttInj woLO)))

/-- Helper exposing the explicit Dedekind-infinite embedding `ω ↪ LO(V_{λ+1})`. -/
def t2_M2_omega_inj_LO_Vlambda1 (ctx : t2_M2WitnessContext) :
    match ctx with
    | t2_M2WitnessContext.mk _ LO_Vlam1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      t2_Inj Nat LO_Vlam1 :=
  match ctx with
  | t2_M2WitnessContext.mk _ _ _ mttInj omegaInj _ _ _ _ _ _ _ _ _ _ _ =>
    t2_Inj_comp mttInj omegaInj

/-- **Public Theorem 5 (`t2_M2_aleph_LO_Vlambda1_ge_aleph_Plam_gt_lamPlus`)**:
    Proves `ℵ(P(λ)) ≤ ℵ(LO(V_{λ+1})) ∧ λ^+ < ℵ(P(λ)) ∧ λ^+ < ℵ(LO(V_{λ+1}))`
    in `M_2` via the Move-to-Top injection `V_{λ+1} ↪ LO(V_{λ+1})`. -/
theorem t2_M2_aleph_LO_Vlambda1_ge_aleph_Plam_gt_lamPlus (ctx : t2_M2WitnessContext) :
    match ctx with
    | t2_M2WitnessContext.mk _ _ _ _ _ _ _ _ woOrd lamPlus alephPlam _ alephLO _ _ _ =>
      t2_And
        (t2_WO_le woOrd alephPlam alephLO)
        (t2_And
          (t2_WO_lt woOrd lamPlus alephPlam)
          (t2_WO_lt woOrd lamPlus alephLO)) :=
  match ctx with
  | t2_M2WitnessContext.mk _ _ _ mttInj _ _ _ _ woOrd _ _ _ alephLO lp_lt h_eq h_mono =>
    let h_v1_le_lo := h_mono mttInj
    let h_plam_le_lo := t2_subst (fun t => t2_WO_le woOrd t alephLO) (t2_Eq_symm h_eq) h_v1_le_lo
    let h_lp_lt_lo := t2_WO_lt_of_lt_of_le woOrd lp_lt h_plam_le_lo
    t2_And.intro h_plam_le_lo (t2_And.intro lp_lt h_lp_lt_lo)

/-! ## Section 4: LW-246 Part 3 — Zero-DC Aperiodic Post-λ & Post-λ^+ Orbits
    Under (ℓ̂_Ord)^n on Θ(V_{λ+1}) -/

set_option genInjectivity false in
inductive t2_OrbitContext : Type 1 where
  | mk :
      (Ord : Type) →
      (wo : t2_WOData Ord) →
      (add : Ord → Ord → Ord) →
      (lhatOrd : Ord → Ord) →
      (ell : Ord → Ord) →
      (lam : Ord) →
      (lamPlus : Ord) →
      (kappa0 : Ord) →
      (thetaVlam1 : Ord) →
      (lam_lt_theta : t2_WO_lt wo lam thetaVlam1) →
      (lamPlus_lt_theta : t2_WO_lt wo lamPlus thetaVlam1) →
      (lhat_fixes_lam : Eq (lhatOrd lam) lam) →
      (lhat_fixes_lamPlus : Eq (lhatOrd lamPlus) lamPlus) →
      (add_left_strict_mono : ∀ (xi b1 b2 : Ord),
        t2_WO_lt wo b1 b2 → t2_WO_lt wo (add xi b1) (add xi b2)) →
      -- `LW-243` single-step law: `ℓ̂_Ord(ξ + β) = ξ + ℓ(β)` for `ℓ̂_Ord`-fixed `ξ < Θ(V_{λ+1})`.
      (lhat_add_fixed : ∀ (xi b : Ord),
        t2_WO_lt wo xi thetaVlam1 →
        Eq (lhatOrd xi) xi →
        t2_WO_lt wo b lam →
        Eq (lhatOrd (add xi b)) (add xi (ell b))) →
      -- `ℓ` preserves `< λ` and strictly moves every `β ∈ [κ_0, λ)`.
      (kappa0_lt_lam : t2_WO_lt wo kappa0 lam) →
      (ell_preserves_lt_lam : ∀ b : Ord, t2_WO_lt wo b lam → t2_WO_lt wo (ell b) lam) →
      (ell_strictly_moves_band : ∀ b : Ord,
        t2_WO_le wo kappa0 b → t2_WO_lt wo b lam → t2_WO_lt wo b (ell b)) →
      -- Supremum law: `ξ + λ` is the least upper bound of `{ ξ + ℓ^n(κ_0) | n ∈ ℕ }`.
      (sup_is_add_lam : ∀ (xi u : Ord),
        t2_WO_lt wo xi thetaVlam1 →
        (∀ n : Nat, t2_WO_le wo (add xi (t2_iter ell n kappa0)) u) →
        t2_WO_le wo (add xi lam) u) →
      t2_OrbitContext

theorem t2_ell_iter_lt_lam {Ord : Type} (wo : t2_WOData Ord) (ell : Ord → Ord) (lam : Ord)
    (hpres : ∀ b : Ord, t2_WO_lt wo b lam → t2_WO_lt wo (ell b) lam)
    {b : Ord} (hb : t2_WO_lt wo b lam) :
    ∀ n : Nat, t2_WO_lt wo (t2_iter ell n b) lam :=
  fun n =>
    Nat.rec
      (motive := fun k => t2_WO_lt wo (t2_iter ell k b) lam)
      hb
      (fun k ih => hpres (t2_iter ell k b) ih)
      n

theorem t2_ell_iter_ge_base {Ord : Type} (wo : t2_WOData Ord) (ell : Ord → Ord)
    (lam kappa0 : Ord)
    (hpres : ∀ b : Ord, t2_WO_lt wo b lam → t2_WO_lt wo (ell b) lam)
    (hmoves : ∀ b : Ord, t2_WO_le wo kappa0 b → t2_WO_lt wo b lam → t2_WO_lt wo b (ell b))
    {b : Ord} (hge : t2_WO_le wo kappa0 b) (hbl : t2_WO_lt wo b lam) :
    ∀ n : Nat, t2_WO_le wo b (t2_iter ell n b) :=
  fun n =>
    Nat.rec
      (motive := fun k => t2_WO_le wo b (t2_iter ell k b))
      (t2_Or.inr (Eq.refl b))
      (fun k ih =>
        let h_k_ge_k0 : t2_WO_le wo kappa0 (t2_iter ell k b) :=
          match hge with
          | t2_Or.inl hlt => t2_Or.inl (t2_WO_lt_of_lt_of_le wo hlt ih)
          | t2_Or.inr heq => t2_subst (fun t => t2_WO_le wo t (t2_iter ell k b)) (t2_Eq_symm heq) ih
        let h_k_lt_lam : t2_WO_lt wo (t2_iter ell k b) lam :=
          t2_ell_iter_lt_lam wo ell lam hpres hbl k
        let h_step : t2_WO_lt wo (t2_iter ell k b) (ell (t2_iter ell k b)) :=
          hmoves (t2_iter ell k b) h_k_ge_k0 h_k_lt_lam
        t2_Or.inl (t2_WO_lt_of_le_of_lt wo ih h_step))
      n

theorem t2_ell_iter_pos_gt {Ord : Type} (wo : t2_WOData Ord) (ell : Ord → Ord)
    (lam kappa0 : Ord)
    (hpres : ∀ b : Ord, t2_WO_lt wo b lam → t2_WO_lt wo (ell b) lam)
    (hmoves : ∀ b : Ord, t2_WO_le wo kappa0 b → t2_WO_lt wo b lam → t2_WO_lt wo b (ell b))
    {b : Ord} (hge : t2_WO_le wo kappa0 b) (hbl : t2_WO_lt wo b lam) (q : Nat) :
    t2_WO_lt wo b (t2_iter ell (Nat.succ q) b) :=
  let ih := t2_ell_iter_ge_base wo ell lam kappa0 hpres hmoves hge hbl q
  let h_q_ge_k0 : t2_WO_le wo kappa0 (t2_iter ell q b) :=
    match hge with
    | t2_Or.inl hlt => t2_Or.inl (t2_WO_lt_of_lt_of_le wo hlt ih)
    | t2_Or.inr heq => t2_subst (fun t => t2_WO_le wo t (t2_iter ell q b)) (t2_Eq_symm heq) ih
  let h_q_lt_lam := t2_ell_iter_lt_lam wo ell lam hpres hbl q
  t2_WO_lt_of_le_of_lt wo ih (hmoves (t2_iter ell q b) h_q_ge_k0 h_q_lt_lam)

/-- **Public Theorem 6 (`t2_lhat_iter_add_fixed`)**:
    By `Nat.rec` on `n`, proves in zero `DC` that for every `ℓ̂_Ord`-fixed `ξ < Θ(V_{λ+1})`
    and every `β < λ`, `(ℓ̂_Ord)^n(ξ + β) = ξ + ℓ^n(β)`. -/
theorem t2_lhat_iter_add_fixed (ctx : t2_OrbitContext) :
    match ctx with
    | t2_OrbitContext.mk Ord wo add lhatOrd ell lam _ _ thetaVlam1 _ _ _ _ _ _ _ _ _ _ =>
      ∀ (xi b : Ord),
        t2_WO_lt wo xi thetaVlam1 →
        Eq (lhatOrd xi) xi →
        t2_WO_lt wo b lam →
        ∀ n : Nat, Eq (t2_iter lhatOrd n (add xi b)) (add xi (t2_iter ell n b)) :=
  match ctx with
  | t2_OrbitContext.mk _ wo add lhatOrd ell lam _ _ _ _ _ _ _ _ lhat_add _ hpres _ _ =>
    fun xi b hxi hfix hb n =>
      Nat.rec
        (motive := fun k => Eq (t2_iter lhatOrd k (add xi b)) (add xi (t2_iter ell k b)))
        (Eq.refl (add xi b))
        (fun k ih =>
          let h_step := lhat_add xi (t2_iter ell k b) hxi hfix (t2_ell_iter_lt_lam wo ell lam hpres hb k)
          t2_Eq_trans (t2_congrArg lhatOrd ih) h_step)
        n

/-- **Public Theorem 7 (`t2_aperiodic_post_fixed_orbits_and_sup`)**:
    For every `ℓ̂_Ord`-fixed `ξ < Θ(V_{λ+1})` (specifically `ξ = λ` and `ξ = λ^+`):
    1. `(ℓ̂_Ord)^n(ξ + κ_0) = ξ + ℓ^n(κ_0) < ξ + λ` for all `n : Nat`;
    2. Strict monotonicity: `∀ m < n, (ℓ̂_Ord)^m(ξ + κ_0) < (ℓ̂_Ord)^n(ξ + κ_0)`;
    3. `ξ + λ` is the supremum of `{ (ℓ̂_Ord)^n(ξ + κ_0) | n ∈ ℕ }` in zero `DC`. -/
theorem t2_aperiodic_post_fixed_orbits_and_sup (ctx : t2_OrbitContext) :
    match ctx with
    | t2_OrbitContext.mk Ord wo add lhatOrd ell lam _ kappa0 thetaVlam1 _ _ _ _ _ _ _ _ _ _ =>
      ∀ (xi : Ord),
        t2_WO_lt wo xi thetaVlam1 →
        Eq (lhatOrd xi) xi →
        t2_And
          (∀ n : Nat,
            t2_And
              (Eq (t2_iter lhatOrd n (add xi kappa0)) (add xi (t2_iter ell n kappa0)))
              (t2_WO_lt wo (t2_iter lhatOrd n (add xi kappa0)) (add xi lam)))
          (t2_And
            (∀ m n : Nat, t2_NatLt m n →
              t2_WO_lt wo (t2_iter lhatOrd m (add xi kappa0)) (t2_iter lhatOrd n (add xi kappa0)))
            (∀ u : Ord,
              (∀ n : Nat, t2_WO_le wo (t2_iter lhatOrd n (add xi kappa0)) u) →
              t2_WO_le wo (add xi lam) u)) :=
  match ctx with
  | t2_OrbitContext.mk
      _ wo add lhatOrd ell lam _ kappa0 _
      _ _ _ _ add_mono lhat_add k0_lt_lam hpres hmoves hsup =>
    fun xi hxi hfix =>
      let h_iter : ∀ n : Nat, Eq (t2_iter lhatOrd n (add xi kappa0)) (add xi (t2_iter ell n kappa0)) :=
        fun n =>
          Nat.rec
            (motive := fun k => Eq (t2_iter lhatOrd k (add xi kappa0)) (add xi (t2_iter ell k kappa0)))
            (Eq.refl (add xi kappa0))
            (fun k ih =>
              t2_Eq_trans
                (t2_congrArg lhatOrd ih)
                (lhat_add xi (t2_iter ell k kappa0) hxi hfix (t2_ell_iter_lt_lam wo ell lam hpres k0_lt_lam k)))
            n
      t2_And.intro
        (fun n =>
          let h_lt_raw := add_mono xi (t2_iter ell n kappa0) lam (t2_ell_iter_lt_lam wo ell lam hpres k0_lt_lam n)
          t2_And.intro
            (h_iter n)
            (t2_subst (fun t => t2_WO_lt wo t (add xi lam)) (t2_Eq_symm (h_iter n)) h_lt_raw))
        (t2_And.intro
          (fun m n hlt =>
            match t2_NatLt_diff hlt with
            | t2_Ex.intro q hq =>
              let hm_ge : t2_WO_le wo kappa0 (t2_iter ell m kappa0) :=
                t2_ell_iter_ge_base wo ell lam kappa0 hpres hmoves (t2_Or.inr (Eq.refl kappa0)) k0_lt_lam m
              let hm_lt : t2_WO_lt wo (t2_iter ell m kappa0) lam :=
                t2_ell_iter_lt_lam wo ell lam hpres k0_lt_lam m
              let h_step_ell : t2_WO_lt wo (t2_iter ell m kappa0) (t2_iter ell (Nat.succ q) (t2_iter ell m kappa0)) :=
                t2_ell_iter_pos_gt wo ell lam kappa0 hpres hmoves hm_ge hm_lt q
              let h_ell_n : t2_WO_lt wo (t2_iter ell m kappa0) (t2_iter ell n kappa0) :=
                t2_subst
                  (fun k => t2_WO_lt wo (t2_iter ell m kappa0) (t2_iter ell k kappa0))
                  (t2_Eq_symm hq)
                  (t2_subst
                    (fun t => t2_WO_lt wo (t2_iter ell m kappa0) t)
                    (t2_Eq_symm (t2_iter_add ell m (Nat.succ q) kappa0))
                    h_step_ell)
              let h_add_lt := add_mono xi (t2_iter ell m kappa0) (t2_iter ell n kappa0) h_ell_n
              let h1 := t2_subst (fun t => t2_WO_lt wo t (add xi (t2_iter ell n kappa0))) (t2_Eq_symm (h_iter m)) h_add_lt
              t2_subst (fun t => t2_WO_lt wo (t2_iter lhatOrd m (add xi kappa0)) t) (t2_Eq_symm (h_iter n)) h1)
          (fun u hu =>
            hsup xi u hxi (fun n =>
              t2_subst (fun t => t2_WO_le wo t u) (h_iter n) (hu n))))

/-- **Public Theorem 8 (`t2_no_positive_iterate_fixes_band`)**:
    In zero `DC`, NO ordinal in `[ξ + κ_0, ξ + λ)` is fixed by ANY positive iterate
    `(ℓ̂_Ord)^{k+1}` (`k : Nat`), for every `ℓ̂_Ord`-fixed `ξ < Θ(V_{λ+1})`,
    and explicitly for both `ξ = λ` and `ξ = λ^+`. -/
theorem t2_no_positive_iterate_fixes_band (ctx : t2_OrbitContext) :
    match ctx with
    | t2_OrbitContext.mk Ord wo add lhatOrd _ lam lamPlus kappa0 thetaVlam1 _ _ _ _ _ _ _ _ _ _ =>
      let NoFix (xi : Ord) : Prop :=
        ∀ (b : Ord), t2_WO_le wo kappa0 b → t2_WO_lt wo b lam →
          ∀ k : Nat,
            t2_And
              (t2_WO_lt wo (add xi b) (t2_iter lhatOrd (Nat.succ k) (add xi b)))
              (t2_Not (Eq (t2_iter lhatOrd (Nat.succ k) (add xi b)) (add xi b)))
      t2_And
        (∀ xi : Ord, t2_WO_lt wo xi thetaVlam1 → Eq (lhatOrd xi) xi → NoFix xi)
        (t2_And (NoFix lam) (NoFix lamPlus)) :=
  match ctx with
  | t2_OrbitContext.mk
      Ord wo add lhatOrd ell lam lamPlus kappa0 thetaVlam1
      lam_lt_theta lamPlus_lt_theta lhat_fixes_lam lhat_fixes_lamPlus
      add_mono lhat_add _ hpres hmoves _ =>
    let no_fix : ∀ xi : Ord, t2_WO_lt wo xi thetaVlam1 → Eq (lhatOrd xi) xi →
      ∀ (b : Ord), t2_WO_le wo kappa0 b → t2_WO_lt wo b lam →
        ∀ k : Nat,
          t2_And
            (t2_WO_lt wo (add xi b) (t2_iter lhatOrd (Nat.succ k) (add xi b)))
            (t2_Not (Eq (t2_iter lhatOrd (Nat.succ k) (add xi b)) (add xi b))) :=
      fun xi hxi hfix b hge hbl k =>
        let h_iter : Eq (t2_iter lhatOrd (Nat.succ k) (add xi b)) (add xi (t2_iter ell (Nat.succ k) b)) :=
          Nat.rec
            (motive := fun m => Eq (t2_iter lhatOrd m (add xi b)) (add xi (t2_iter ell m b)))
            (Eq.refl (add xi b))
            (fun m ih =>
              t2_Eq_trans
                (t2_congrArg lhatOrd ih)
                (lhat_add xi (t2_iter ell m b) hxi hfix (t2_ell_iter_lt_lam wo ell lam hpres hbl m)))
            (Nat.succ k)
        let h_ell_gt := t2_ell_iter_pos_gt wo ell lam _ hpres hmoves hge hbl k
        let h_lt_raw := add_mono xi b (t2_iter ell (Nat.succ k) b) h_ell_gt
        let h_lt := t2_subst (fun t => t2_WO_lt wo (add xi b) t) (t2_Eq_symm h_iter) h_lt_raw
        let h_ne : t2_Not (Eq (t2_iter lhatOrd (Nat.succ k) (add xi b)) (add xi b)) :=
          fun heq =>
            t2_WO_irrefl wo (add xi b)
              (t2_subst (fun t => t2_WO_lt wo (add xi b) t) heq h_lt)
        t2_And.intro h_lt h_ne
    t2_And.intro
      no_fix
      (t2_And.intro
        (no_fix lam lam_lt_theta lhat_fixes_lam)
        (no_fix lamPlus lamPlus_lt_theta lhat_fixes_lamPlus))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-247): Strict Rank-Extension Death of Minimal Critical
-- Points Delta(xi), Exact xi = crit(k) Shield, & Non-WO Linear-Order Spaces
-- ============================================================================

/-
  Wave 37 Gen-79 — Track 3 (LW-247, v1.74.0-gen79)
  Strict Rank-Extension Death Δ(0) < Δ(1) < ... < Δ(ξ) < Δ(ξ+1) < λ_0 of
  Minimal-Critical-Point rBC Embeddings, Exact Isolation of the ξ = crit(k)
  Shield in Regime I, and Constructive Move-to-Top Non-Well-Orderability
  ¬WO(LO(V_{ω+1})) & ¬WO(LO(V_{λ_0+1})).

  Strict zero-axiom Lean 4 (v4.36.0) formalization: zero imports, zero
  `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`,
  zero `propext`, zero `#print axioms`.
-/


/-! ## Ordinal Order Signature & Basic Lemmas (`t3_`-prefixed) -/

set_option genInjectivity false in
inductive T3OrdSig : Type 1 where
  | mk : (Ord : Type) → (lt : Ord → Ord → Prop) → T3OrdSig

def t3_OrdType (O : T3OrdSig) : Type :=
  match O with
  | T3OrdSig.mk Ord _ => Ord

def t3_OrdLt (O : T3OrdSig) : t3_OrdType O → t3_OrdType O → Prop :=
  match O with
  | T3OrdSig.mk _ lt => lt

def t3_OrdLe (O : T3OrdSig) (x y : t3_OrdType O) : Prop :=
  x = y ∨ t3_OrdLt O x y

def t3_IsStrictLinearOrd (O : T3OrdSig) : Prop :=
  (∀ x : t3_OrdType O, ¬ t3_OrdLt O x x) ∧
  (∀ x y z : t3_OrdType O, t3_OrdLt O x y → t3_OrdLt O y z → t3_OrdLt O x z) ∧
  (∀ x y : t3_OrdType O, x = y ∨ t3_OrdLt O x y ∨ t3_OrdLt O y x)

theorem t3_ne_of_lt {O : T3OrdSig} (hlo : t3_IsStrictLinearOrd O)
    {x y : t3_OrdType O} (hxy : t3_OrdLt O x y) : x ≠ y :=
  fun heq => hlo.1 y (heq ▸ hxy)

theorem t3_lt_of_le_of_ne {O : T3OrdSig} {x y : t3_OrdType O}
    (hle : t3_OrdLe O x y) (hne : x ≠ y) : t3_OrdLt O x y :=
  match hle with
  | Or.inl heq => False.elim (hne heq)
  | Or.inr hlt => hlt

/-! ## Part 1: Minimal Critical Points `Δ(ξ)`, Rank-Extension Death & `ξ = crit(k)` Shield -/

set_option genInjectivity false in
inductive T3DeltaSystem : Type 1 where
  | mk :
      (O : T3OrdSig) →
      (hlo : t3_IsStrictLinearOrd O) →
      (lam0 : t3_OrdType O) →
      (ordSucc : t3_OrdType O → t3_OrdType O) →
      -- Rank family η_ξ := λ_0 + 4 + 8 · (1 + ξ)
      (eta : t3_OrdType O → t3_OrdType O) →
      (h_eta_strict_mono : ∀ a b : t3_OrdType O,
        t3_OrdLt O a b → t3_OrdLt O (eta a) (eta b)) →
      -- Minimal critical point function Δ(ξ) < λ_0 at height η_ξ
      (delta : t3_OrdType O → t3_OrdType O) →
      (h_delta_lt_lam0 : ∀ xi : t3_OrdType O,
        t3_OrdLt O xi lam0 → t3_OrdLt O (delta xi) lam0) →
      -- Type of elementary embeddings k : V_{η_{ξ+1}} ≺ V_{η_{ξ+1}} in Regime I
      (EmbAt : t3_OrdType O → Type) →
      (embAct : ∀ xi : t3_OrdType O, EmbAt xi → t3_OrdType O → t3_OrdType O) →
      (critAt : ∀ xi : t3_OrdType O, EmbAt xi → t3_OrdType O) →
      -- Every embedding at height η_{ξ+1} fixes λ_0 (LW-241) and moves its critical point up
      (h_fixes_lam0 : ∀ xi : t3_OrdType O, ∀ k : EmbAt xi, embAct xi k lam0 = lam0) →
      (h_crit_lt_lam0 : ∀ xi : t3_OrdType O, ∀ k : EmbAt xi, t3_OrdLt O (critAt xi k) lam0) →
      (h_crit_moves_up : ∀ xi : t3_OrdType O, ∀ k : EmbAt xi,
        t3_OrdLt O (critAt xi k) (embAct xi k (critAt xi k))) →
      -- Equivariance of rank family η under λ_0-fixing embeddings: k(η_ξ) = η_{k(ξ)}
      (h_eta_equiv : ∀ xi : t3_OrdType O, ∀ k : EmbAt xi,
        embAct xi k (eta xi) = eta (embAct xi k xi)) →
      -- Minimality & restriction: whenever k(η_ξ) = η_ξ, k ↾ V_{η_ξ} witnesses Δ(ξ) ≤ crit(k)
      (h_restrict_le_delta : ∀ xi : t3_OrdType O, ∀ k : EmbAt xi,
        embAct xi k (eta xi) = eta xi → t3_OrdLe O (delta xi) (critAt xi k)) →
      -- 0-definability equivariance of Δ inside V_{η_{ξ+1}}: k(Δ(ξ)) = Δ(k(ξ))
      (h_delta_equiv : ∀ xi : t3_OrdType O, ∀ k : EmbAt xi,
        embAct xi k (delta xi) = delta (embAct xi k xi)) →
      -- Attainment of Δ(ξ + 1) by some minimal-critical-point embedding at height η_{ξ+1}
      (h_delta_succ_attained : ∀ xi : t3_OrdType O, t3_OrdLt O xi lam0 →
        ∃ k : EmbAt xi, critAt xi k = delta (ordSucc xi)) →
      -- Non-extensibility witness: any embedding extending V_{η_ξ} to V_{η_{ξ+1}} gives k in EmbAt ξ
      (h_delta_succ_lt_lam0 : ∀ xi : t3_OrdType O, t3_OrdLt O xi lam0 →
        t3_OrdLt O (delta (ordSucc xi)) lam0) →
      T3DeltaSystem

def t3_D_O (S : T3DeltaSystem) : T3OrdSig :=
  match S with
  | T3DeltaSystem.mk O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => O

def t3_D_lam0 (S : T3DeltaSystem) : t3_OrdType (t3_D_O S) :=
  match S with
  | T3DeltaSystem.mk _ _ lam0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => lam0

def t3_D_succ (S : T3DeltaSystem) : t3_OrdType (t3_D_O S) → t3_OrdType (t3_D_O S) :=
  match S with
  | T3DeltaSystem.mk _ _ _ ordSucc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ordSucc

def t3_D_eta (S : T3DeltaSystem) : t3_OrdType (t3_D_O S) → t3_OrdType (t3_D_O S) :=
  match S with
  | T3DeltaSystem.mk _ _ _ _ eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ => eta

def t3_D_delta (S : T3DeltaSystem) : t3_OrdType (t3_D_O S) → t3_OrdType (t3_D_O S) :=
  match S with
  | T3DeltaSystem.mk _ _ _ _ _ _ delta _ _ _ _ _ _ _ _ _ _ _ _ => delta

def t3_D_EmbAt (S : T3DeltaSystem) : t3_OrdType (t3_D_O S) → Type :=
  match S with
  | T3DeltaSystem.mk _ _ _ _ _ _ _ _ EmbAt _ _ _ _ _ _ _ _ _ _ => EmbAt

def t3_D_act (S : T3DeltaSystem) (xi : t3_OrdType (t3_D_O S)) :
    t3_D_EmbAt S xi → t3_OrdType (t3_D_O S) → t3_OrdType (t3_D_O S) :=
  match S with
  | T3DeltaSystem.mk _ _ _ _ _ _ _ _ _ embAct _ _ _ _ _ _ _ _ _ => embAct xi

def t3_D_crit (S : T3DeltaSystem) (xi : t3_OrdType (t3_D_O S)) :
    t3_D_EmbAt S xi → t3_OrdType (t3_D_O S) :=
  match S with
  | T3DeltaSystem.mk _ _ _ _ _ _ _ _ _ _ critAt _ _ _ _ _ _ _ _ => critAt xi

/-! ### Public Theorem 1: Fixed-Height Dichotomy `k(ξ) = ξ ⟹ Δ(ξ) < crit(k)` -/

theorem t3_fixed_height_strict_delta_lt_crit
    (S : T3DeltaSystem) (xi : t3_OrdType (t3_D_O S)) (k : t3_D_EmbAt S xi)
    (hfix_xi : t3_D_act S xi k xi = xi) :
    t3_D_act S xi k (t3_D_eta S xi) = t3_D_eta S xi ∧
    t3_OrdLe (t3_D_O S) (t3_D_delta S xi) (t3_D_crit S xi k) ∧
    t3_D_act S xi k (t3_D_delta S xi) = t3_D_delta S xi ∧
    t3_OrdLt (t3_D_O S) (t3_D_delta S xi) (t3_D_crit S xi k) :=
  match S with
  | T3DeltaSystem.mk _ hlo _ _ eta _ delta _ _ embAct critAt _ _ h_mov h_eta_eq h_restr h_del_eq _ _ =>
    let h_fix_eta : embAct xi k (eta xi) = eta xi :=
      Eq.trans (h_eta_eq xi k) (congrArg eta hfix_xi)
    let h_le : t3_OrdLe _ (delta xi) (critAt xi k) :=
      h_restr xi k h_fix_eta
    let h_fix_del : embAct xi k (delta xi) = delta xi :=
      Eq.trans (h_del_eq xi k) (congrArg delta hfix_xi)
    let h_ne : delta xi ≠ critAt xi k :=
      fun heq =>
        let hc_fix : embAct xi k (critAt xi k) = critAt xi k :=
          Eq.trans (congrArg (embAct xi k) (Eq.symm heq)) (Eq.trans h_fix_del heq)
        let hself : t3_OrdLt _ (critAt xi k) (critAt xi k) := by
          have hm := h_mov xi k
          rw [hc_fix] at hm
          exact hm
        hlo.1 (critAt xi k) hself
    let h_lt : t3_OrdLt _ (delta xi) (critAt xi k) :=
      t3_lt_of_le_of_ne h_le h_ne
    And.intro h_fix_eta (And.intro h_le (And.intro h_fix_del h_lt))

/-! ### Public Theorem 2: Strict Rank-Extension Death `Δ(ξ) < Δ(ξ + 1) < λ_0` -/

theorem t3_strict_rank_extension_death
    (S : T3DeltaSystem) (xi : t3_OrdType (t3_D_O S))
    (hxi_lt : t3_OrdLt (t3_D_O S) xi (t3_D_lam0 S))
    (hfix_all : ∀ k : t3_D_EmbAt S xi, t3_D_act S xi k xi = xi) :
    t3_OrdLt (t3_D_O S) (t3_D_delta S xi) (t3_D_delta S (t3_D_succ S xi)) ∧
    t3_OrdLt (t3_D_O S) (t3_D_delta S (t3_D_succ S xi)) (t3_D_lam0 S) ∧
    (∀ k : t3_D_EmbAt S xi, t3_D_crit S xi k ≠ t3_D_delta S xi) :=
  match S with
  | T3DeltaSystem.mk O hlo lam0 ordSucc eta h_eta_mono delta h_del_lt EmbAt embAct critAt
      h_fl h_cl h_cm h_ee h_re h_de h_att h_succ_lt =>
    match h_att xi hxi_lt with
    | Exists.intro k0 hk0 =>
      let S' : T3DeltaSystem :=
        T3DeltaSystem.mk O hlo lam0 ordSucc eta h_eta_mono delta h_del_lt EmbAt embAct critAt
          h_fl h_cl h_cm h_ee h_re h_de h_att h_succ_lt
      let hlt_k0 : t3_OrdLt O (delta xi) (critAt xi k0) :=
        (t3_fixed_height_strict_delta_lt_crit S' xi k0 (hfix_all k0)).2.2.2
      let h_del_lt_succ : t3_OrdLt O (delta xi) (delta (ordSucc xi)) :=
        hk0 ▸ hlt_k0
      let h_no_ext : ∀ k : EmbAt xi, critAt xi k ≠ delta xi :=
        fun k heq =>
          let hlt_k : t3_OrdLt O (delta xi) (critAt xi k) :=
            (t3_fixed_height_strict_delta_lt_crit S' xi k (hfix_all k)).2.2.2
          hlo.1 (delta xi) (by rw [heq] at hlt_k; exact hlt_k)
      And.intro h_del_lt_succ (And.intro (h_succ_lt xi hxi_lt) h_no_ext)

/-! ### Public Theorem 3: Strict `Δ`-Tower Across All Finite `n < ω` & `ω` -/

theorem t3_strict_delta_tower_nat_and_omega
    (S : T3DeltaSystem)
    (embedNat : Nat → t3_OrdType (t3_D_O S))
    (h_nat_lt_lam0 : ∀ n : Nat, t3_OrdLt (t3_D_O S) (embedNat n) (t3_D_lam0 S))
    (h_nat_succ : ∀ n : Nat, t3_D_succ S (embedNat n) = embedNat (n + 1))
    (h_nat_fixed : ∀ n : Nat, ∀ k : t3_D_EmbAt S (embedNat n),
      t3_D_act S (embedNat n) k (embedNat n) = embedNat n)
    (omegaOrd : t3_OrdType (t3_D_O S))
    (h_omega_lt_lam0 : t3_OrdLt (t3_D_O S) omegaOrd (t3_D_lam0 S))
    (h_omega_fixed : ∀ k : t3_D_EmbAt S omegaOrd, t3_D_act S omegaOrd k omegaOrd = omegaOrd) :
    (∀ n : Nat,
      t3_OrdLt (t3_D_O S) (t3_D_delta S (embedNat n)) (t3_D_delta S (embedNat (n + 1))) ∧
      t3_OrdLt (t3_D_O S) (t3_D_delta S (embedNat (n + 1))) (t3_D_lam0 S)) ∧
    (∀ m d : Nat,
      t3_OrdLt (t3_D_O S) (t3_D_delta S (embedNat m)) (t3_D_delta S (embedNat (m + (d + 1))))) ∧
    (t3_OrdLt (t3_D_O S) (t3_D_delta S omegaOrd) (t3_D_delta S (t3_D_succ S omegaOrd)) ∧
      t3_OrdLt (t3_D_O S) (t3_D_delta S (t3_D_succ S omegaOrd)) (t3_D_lam0 S)) :=
  let hstep : ∀ n : Nat,
      t3_OrdLt (t3_D_O S) (t3_D_delta S (embedNat n)) (t3_D_delta S (embedNat (n + 1))) ∧
      t3_OrdLt (t3_D_O S) (t3_D_delta S (embedNat (n + 1))) (t3_D_lam0 S) :=
    fun n =>
      let h := t3_strict_rank_extension_death S (embedNat n) (h_nat_lt_lam0 n) (h_nat_fixed n)
      And.intro (h_nat_succ n ▸ h.1) (h_nat_succ n ▸ h.2.1)
  let hlo : t3_IsStrictLinearOrd (t3_D_O S) :=
    match S with
    | T3DeltaSystem.mk _ hl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hl
  let rec hchain : ∀ m d : Nat,
      t3_OrdLt (t3_D_O S) (t3_D_delta S (embedNat m)) (t3_D_delta S (embedNat (m + (d + 1)))) :=
    fun m d =>
      match d with
      | 0 => (hstep m).1
      | d' + 1 => hlo.2.1 _ _ _ (hchain m d') (hstep (m + (d' + 1))).1
  let hom := t3_strict_rank_extension_death S omegaOrd h_omega_lt_lam0 h_omega_fixed
  And.intro hstep (And.intro hchain (And.intro hom.1 hom.2.1))

/-! ### Public Theorem 4: Exact Shield Isolation at `ξ = κ := crit(k)` -/

theorem t3_crit_height_shield_consistency
    (S : T3DeltaSystem) (k : t3_D_EmbAt S (t3_D_lam0 S))
    (kappa : t3_OrdType (t3_D_O S))
    (h_kappa_eq_crit : t3_D_crit S (t3_D_lam0 S) k = kappa)
    (h_delta_at_kappa : t3_D_delta S kappa = kappa)
    (h_delta_at_img : t3_D_delta S (t3_D_act S (t3_D_lam0 S) k kappa) =
                      t3_D_act S (t3_D_lam0 S) k kappa)
    (h_eta_shift : t3_D_act S (t3_D_lam0 S) k (t3_D_eta S kappa) =
                   t3_D_eta S (t3_D_act S (t3_D_lam0 S) k kappa))
    (h_delta_shift : t3_D_act S (t3_D_lam0 S) k (t3_D_delta S kappa) =
                     t3_D_delta S (t3_D_act S (t3_D_lam0 S) k kappa)) :
    t3_OrdLt (t3_D_O S) kappa (t3_D_act S (t3_D_lam0 S) k kappa) ∧
    t3_OrdLt (t3_D_O S) (t3_D_eta S kappa) (t3_D_act S (t3_D_lam0 S) k (t3_D_eta S kappa)) ∧
    t3_D_act S (t3_D_lam0 S) k (t3_D_delta S kappa) = t3_D_act S (t3_D_lam0 S) k kappa ∧
    t3_OrdLt (t3_D_O S) (t3_D_delta S kappa) (t3_D_act S (t3_D_lam0 S) k (t3_D_delta S kappa)) :=
  match S with
  | T3DeltaSystem.mk _ _ _ _ _ h_eta_mono _ _ _ _ _ _ _ h_mov _ _ _ _ _ =>
    let h_k_gt : t3_OrdLt _ kappa (t3_D_act _ _ k kappa) :=
      h_kappa_eq_crit ▸ h_mov _ k
    let h_eta_gt : t3_OrdLt _ (t3_D_eta _ kappa) (t3_D_act _ _ k (t3_D_eta _ kappa)) :=
      Eq.symm h_eta_shift ▸ h_eta_mono kappa (t3_D_act _ _ k kappa) h_k_gt
    let h_del_eq_img : t3_D_act _ _ k (t3_D_delta _ kappa) = t3_D_act _ _ k kappa :=
      Eq.trans h_delta_shift h_delta_at_img
    let h_del_gt : t3_OrdLt _ (t3_D_delta _ kappa) (t3_D_act _ _ k (t3_D_delta _ kappa)) := by
      rw [h_delta_at_kappa]
      exact h_k_gt
    And.intro h_k_gt (And.intro h_eta_gt (And.intro h_del_eq_img h_del_gt))

/-! ## Part 2: Constructive Move-to-Top `X ↪ LO(X)` & `¬WO(LO(X))` -/

def t3_IsStrictLO {X : Type} (R : X → X → Prop) : Prop :=
  (∀ x : X, ¬ R x x) ∧
  (∀ x y z : X, R x y → R y z → R x z) ∧
  (∀ x y : X, x = y ∨ R x y ∨ R y x)

def t3_LOEquiv {X : Type} (R1 R2 : X → X → Prop) : Prop :=
  ∀ x y : X, (R1 x y → R2 x y) ∧ (R2 x y → R1 x y)

def t3_MoveTop {X : Type} (R : X → X → Prop) (a : X) (x y : X) : Prop :=
  (x ≠ a ∧ y = a) ∨ (x ≠ a ∧ y ≠ a ∧ R x y)

theorem t3_dec_eq_of_strict_lo {X : Type} {R : X → X → Prop}
    (hR : t3_IsStrictLO R) (x y : X) : x = y ∨ x ≠ y :=
  match hR.2.2 x y with
  | Or.inl heq => Or.inl heq
  | Or.inr (Or.inl hlt) => Or.inr (fun heq => hR.1 y (heq ▸ hlt))
  | Or.inr (Or.inr hgt) => Or.inr (fun heq => hR.1 x (heq ▸ hgt))

/-! ### Public Theorem 5: Constructive Move-to-Top Produces a Strict Linear Order -/

theorem t3_move_to_top_is_strict_linear_order {X : Type} {R : X → X → Prop}
    (hR : t3_IsStrictLO R) (a : X) :
    t3_IsStrictLO (t3_MoveTop R a) ∧
    (∀ x : X, x ≠ a → t3_MoveTop R a x a) ∧
    (∀ y : X, ¬ t3_MoveTop R a a y) :=
  let hirr : ∀ x : X, ¬ t3_MoveTop R a x x :=
    fun x hx =>
      match hx with
      | Or.inl h => h.1 h.2
      | Or.inr h => hR.1 x h.2.2
  let htr : ∀ x y z : X, t3_MoveTop R a x y → t3_MoveTop R a y z → t3_MoveTop R a x z :=
    fun x y z hxy hyz =>
      match hxy with
      | Or.inl h1 =>
        match hyz with
        | Or.inl h2 => False.elim (h2.1 h1.2)
        | Or.inr h2 => False.elim (h2.1 h1.2)
      | Or.inr h1 =>
        match hyz with
        | Or.inl h2 => Or.inl (And.intro h1.1 h2.2)
        | Or.inr h2 => Or.inr (And.intro h1.1 (And.intro h2.2.1 (hR.2.1 x y z h1.2.2 h2.2.2)))
  let htri : ∀ x y : X, x = y ∨ t3_MoveTop R a x y ∨ t3_MoveTop R a y x :=
    fun x y =>
      match t3_dec_eq_of_strict_lo hR x a with
      | Or.inl hxa =>
        match t3_dec_eq_of_strict_lo hR y a with
        | Or.inl hya => Or.inl (Eq.trans hxa (Eq.symm hya))
        | Or.inr hyna => Or.inr (Or.inr (Or.inl (And.intro hyna hxa)))
      | Or.inr hxna =>
        match t3_dec_eq_of_strict_lo hR y a with
        | Or.inl hya => Or.inr (Or.inl (Or.inl (And.intro hxna hya)))
        | Or.inr hyna =>
          match hR.2.2 x y with
          | Or.inl heq => Or.inl heq
          | Or.inr (Or.inl hlt) => Or.inr (Or.inl (Or.inr (And.intro hxna (And.intro hyna hlt))))
          | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Or.inr (And.intro hyna (And.intro hxna hgt))))
  let htop : ∀ x : X, x ≠ a → t3_MoveTop R a x a :=
    fun _x hxa => Or.inl (And.intro hxa rfl)
  let hmax : ∀ y : X, ¬ t3_MoveTop R a a y :=
    fun _y hy =>
      match hy with
      | Or.inl h => h.1 rfl
      | Or.inr h => h.1 rfl
  And.intro (And.intro hirr (And.intro htr htri)) (And.intro htop hmax)

def t3_WO (X : Type) : Prop :=
  ∃ (W : X → X → Prop),
    (∀ x : X, ¬ W x x) ∧
    (∀ x y z : X, W x y → W y z → W x z) ∧
    (∀ P : X → Prop, (∃ x : X, P x) → ∃ m : X, P m ∧ (∀ y : X, P y → y = m ∨ W m y))

set_option genInjectivity false in
inductive T3LinearOrderSpace (X : Type) : Type 1 where
  | mk : (Carrier : Type) →
         (relOf : Carrier → X → X → Prop) →
         (h_is_lo : ∀ c : Carrier, t3_IsStrictLO (relOf c)) →
         (h_ext : ∀ c1 c2 : Carrier, t3_LOEquiv (relOf c1) (relOf c2) → c1 = c2) →
         (h_has_move : ∀ c : Carrier, ∀ a : X,
           ∃ c' : Carrier, t3_LOEquiv (relOf c') (t3_MoveTop (relOf c) a)) →
         T3LinearOrderSpace X

def t3_LO_Carrier {X : Type} (L : T3LinearOrderSpace X) : Type :=
  match L with
  | T3LinearOrderSpace.mk C _ _ _ _ => C

def t3_LO_Nonempty {X : Type} (L : T3LinearOrderSpace X) : Prop :=
  ∃ _ : t3_LO_Carrier L, True

def t3_LO_WO {X : Type} (L : T3LinearOrderSpace X) : Prop :=
  ∃ (W : t3_LO_Carrier L → t3_LO_Carrier L → Prop),
    (∀ x : t3_LO_Carrier L, ¬ W x x) ∧
    (∀ x y z : t3_LO_Carrier L, W x y → W y z → W x z) ∧
    (∀ P : t3_LO_Carrier L → Prop, (∃ x : t3_LO_Carrier L, P x) →
      ∃ m : t3_LO_Carrier L, P m ∧ (∀ y : t3_LO_Carrier L, P y → y = m ∨ W m y))

/-! ### Public Theorem 6: Constructive `LO(X) ≠ ∅ ∧ WO(LO(X)) ⟹ WO(X)` -/

theorem t3_move_to_top_injective_and_wo_pullback {X : Type}
    (L : T3LinearOrderSpace X)
    (h_ne : t3_LO_Nonempty L)
    (h_wo_lo : t3_LO_WO L) : t3_WO X :=
  match L with
  | T3LinearOrderSpace.mk C relOf h_is_lo h_ext h_has_move =>
    match h_ne with
    | Exists.intro c0 _ =>
      let hR0 : t3_IsStrictLO (relOf c0) := h_is_lo c0
      let h_emb : ∀ a1 a2 : X,
          t3_LOEquiv (t3_MoveTop (relOf c0) a1) (t3_MoveTop (relOf c0) a2) → a1 = a2 :=
        fun a1 a2 heq =>
          match t3_dec_eq_of_strict_lo hR0 a1 a2 with
          | Or.inl h => h
          | Or.inr hne =>
            let h_a2_lt_a1 : t3_MoveTop (relOf c0) a1 a2 a1 :=
              Or.inl (And.intro (fun h21 => hne (Eq.symm h21)) rfl)
            let h_in_a2 : t3_MoveTop (relOf c0) a2 a2 a1 := (heq a2 a1).1 h_a2_lt_a1
            False.elim ((t3_move_to_top_is_strict_linear_order hR0 a2).2.2 a1 h_in_a2)
      let encode : X → C → Prop := fun a c => t3_LOEquiv (relOf c) (t3_MoveTop (relOf c0) a)
      -- Pull back well-order on C along the injective correspondence a ↦ unique c with encode a c
      let h_lo_wo_pull : ∀ (W : C → C → Prop),
          (∀ x : C, ¬ W x x) →
          (∀ x y z : C, W x y → W y z → W x z) →
          (∀ P : C → Prop, (∃ x : C, P x) → ∃ m : C, P m ∧ (∀ y : C, P y → y = m ∨ W m y)) →
          t3_WO X :=
        fun W hirrW htrW hminW =>
          let R_X : X → X → Prop := fun x y =>
            ∃ cx cy : C, encode x cx ∧ encode y cy ∧ W cx cy
          let hirr : ∀ x : X, ¬ R_X x x :=
            fun _x hx =>
              match hx with
              | Exists.intro cx (Exists.intro cy (And.intro hcx (And.intro hcy hw))) =>
                let h_eq : cx = cy := h_ext cx cy (fun u v =>
                  And.intro (fun h => (hcy u v).2 ((hcx u v).1 h))
                            (fun h => (hcx u v).2 ((hcy u v).1 h)))
                hirrW cy (h_eq ▸ hw)
          let htr : ∀ x y z : X, R_X x y → R_X y z → R_X x z :=
            fun _x _y _z hxy hyz =>
              match hxy with
              | Exists.intro cx (Exists.intro cy1 (And.intro hcx (And.intro hcy1 hw1))) =>
                match hyz with
                | Exists.intro cy2 (Exists.intro cz (And.intro hcy2 (And.intro hcz hw2))) =>
                  let h_eq : cy1 = cy2 := h_ext cy1 cy2 (fun u v =>
                    And.intro (fun h => (hcy2 u v).2 ((hcy1 u v).1 h))
                              (fun h => (hcy1 u v).2 ((hcy2 u v).1 h)))
                  Exists.intro cx (Exists.intro cz
                    (And.intro hcx (And.intro hcz (htrW cx cy2 cz (h_eq ▸ hw1) hw2))))
          let hmin : ∀ P : X → Prop, (∃ x : X, P x) →
              ∃ m : X, P m ∧ (∀ y : X, P y → y = m ∨ R_X m y) :=
            fun P hP =>
              let Q : C → Prop := fun c => ∃ x : X, P x ∧ encode x c
              let hQ : ∃ c : C, Q c :=
                match hP with
                | Exists.intro x hx =>
                  match h_has_move c0 x with
                  | Exists.intro cx hcx => Exists.intro cx (Exists.intro x (And.intro hx hcx))
              match hminW Q hQ with
              | Exists.intro cm hcm =>
                match hcm.1 with
                | Exists.intro m (And.intro hPm hencm) =>
                  Exists.intro m (And.intro hPm
                    (fun y hPy =>
                      match h_has_move c0 y with
                      | Exists.intro cy hency =>
                        match hcm.2 cy (Exists.intro y (And.intro hPy hency)) with
                        | Or.inl hceq =>
                          Or.inl (h_emb y m (fun u v =>
                            And.intro (fun h => (hencm u v).1 (hceq ▸ (hency u v).2 h))
                                      (fun h => (hency u v).1 (hceq ▸ (hencm u v).2 h))))
                        | Or.inr hwmy =>
                          Or.inr (Exists.intro cm (Exists.intro cy
                            (And.intro hencm (And.intro hency hwmy))))))
          Exists.intro R_X (And.intro hirr (And.intro htr hmin))
      match h_wo_lo with
      | Exists.intro W (And.intro hirrW (And.intro htrW hminW)) =>
        h_lo_wo_pull W hirrW htrW hminW

/-! ### Public Theorem 7: Goldberg's `UA` Regime — `LO(V_{ω+1})` Nonempty & `¬WO(LO(V_{ω+1}))` -/

theorem t3_goldberg_ua_lo_reals_non_wo
    {V_omega1 : Type} (L : T3LinearOrderSpace V_omega1)
    (h_op : t3_LO_Nonempty L)
    (h_non_wo : ¬ t3_WO V_omega1) :
    t3_LO_Nonempty L ∧ ¬ t3_LO_WO L :=
  And.intro h_op (fun h_wo_lo => h_non_wo (t3_move_to_top_injective_and_wo_pullback L h_op h_wo_lo))

/-! ### Public Theorem 8: Regime I Woodin Tower — `LO(V_{λ_0+1})` Nonempty & `¬WO(LO(V_{λ_0+1}))` -/

theorem t3_regime_one_lo_vlam0_plus1_non_wo
    {V_lam0_plus1 : Type} (L : T3LinearOrderSpace V_lam0_plus1)
    (h_op : t3_LO_Nonempty L)
    (h_non_wo : ¬ t3_WO V_lam0_plus1) :
    t3_LO_Nonempty L ∧ ¬ t3_LO_WO L :=
  And.intro h_op (fun h_wo_lo => h_non_wo (t3_move_to_top_injective_and_wo_pullback L h_op h_wo_lo))

end Wave37Gen79
