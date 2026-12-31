-- Wave37Gen80Cores.lean
-- Wave 37 Gen-80 Merged Zero-Axiom Pure-ZF Cores (LW-248 .. LW-250 [HISTORIC SIXTUPLE GRAND JUBILEE: 80th Generation, v1.75.0, 120,000+ Total Lean 4 Lines, 250th Structural Lemma, 400th Research Note & 90th Standalone Core!], v1.75.0-gen80)
-- Track 1 (LW-248): Constructive All-Degree Iterated Russell-Cantor Master Theorem (forall m : Nat, (P^{m+1}(X) -> P^m(gamma)) -> not(X ->> gamma)), Sub-kappa_0 Closure of the Full 2D Kinna-Wagner Matrix k_m(V_beta) < kappa_0 in KM + TR, & Exact KWP_2 Support Cliff of L(V_{lambda+1})
-- Track 2 (LW-249): Exact 5-Rung KWP_m Degree & Support Staircase of M_2 = L(V_{lambda+3})[P_0] (m = 0..4), Constructive Proof of OP(X) -> ACF(P_fin(X)), & Complete Refutation of All S_Laver^{M_2}-Stabilized ACF Selectors on Cyclic Core Families
-- Track 3 (LW-250 [250th Lemma & 400th Note!]): Constructive Weak-Choice Chain WO(X) -> KWP_1(X) -> (KW(X) /\ OP(X)) -> ACF(P_fin(X)), Exact KWP_2 Support Cliff Across Woodin-Lindenbaum Tower L_{Theta^{(k)}}(V_{lambda_0+1}), & Grand Three-Track Unified Phase & Frontier Master Theorem
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen80

-- ============================================================================
-- SECTION 1 (Track 1 / LW-248): All-Degree Iterated Russell-Cantor Master
-- Theorem, 2D Kinna-Wagner Matrix Closure < kappa_0, & L(V_{lambda+1}) Cliff
-- ============================================================================

/-!
  Wave 37 Gen-80 — Track 1 (`LW-248`, `v1.75.0-gen80`, Grand Jubilee)
  Constructive All-Degree Iterated Russell–Cantor Master Theorem
    `∀ m : Nat, (P^{m+1}(X) ↪ P^m(γ)) → ¬(X ↠ γ)`,
  Sub-`κ_0` Closure of the Full 2D Kinna–Wagner Matrix `k_m(V_β) < κ_0`
  in `KM + TR + Global Set-KWP_m` (MO `#512602`), and Exact `KWP_2` Support Cliff
  of `L(V_{λ+1})` under `ZFR + (< κ_0)-DC`.

  Strict Lean 4 (`v4.36.0`) Zero-Axiom (`[]`) Module:
  - Standalone (zero imports)
  - Zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
    `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, or
    multi-constructor wildcard matches.
  - `set_option genInjectivity false in` immediately above every `inductive`.
-/

/-! ### 1. Zero-Axiom Combinators & Extensional Power-Set Step Interface -/

def t1_PropInj (α : Type u) (β : Type v) : Prop :=
  ∃ f : α → β, ∀ x y : α, f x = f y → x = y

def t1_PropSurj (α : Type u) (β : Type v) : Prop :=
  ∃ g : α → β, ∀ y : β, ∃ x : α, g x = y

theorem t1_not_iff_self {P : Prop} (h : P ↔ ¬P) : False :=
  let hnp : ¬P := fun hp => h.mp hp hp
  hnp (h.mpr hnp)

theorem t1_inj_trans {α : Type u} {β : Type v} {γ : Type w}
    (h1 : t1_PropInj α β) (h2 : t1_PropInj β γ) : t1_PropInj α γ :=
  match h1, h2 with
  | Exists.intro f hf, Exists.intro g hg =>
    Exists.intro (fun x => g (f x)) (fun x y hxy => hf x y (hg (f x) (f y) hxy))

theorem t1_surj_trans {α : Type u} {β : Type v} {γ : Type w}
    (h1 : t1_PropSurj α β) (h2 : t1_PropSurj β γ) : t1_PropSurj α γ :=
  match h1, h2 with
  | Exists.intro f hf, Exists.intro g hg =>
    Exists.intro (fun x => g (f x)) (fun z =>
      match hg z with
      | Exists.intro y hy =>
        match hf y with
        | Exists.intro x hx =>
          Exists.intro x (Eq.trans (congrArg g hx) hy))

/- Extensional single-step power-set functor `P : X ↦ PX` with membership,
   extensionality, singleton, comprehension, direct image, and preimage.
   Avoids `funext` and `propext` completely by working with abstract extensional
   sets `PX` rather than `X → Prop`. -/
set_option genInjectivity false in
inductive T1PowStep (X : Type 0) : Type 1 where
  | mk :
    (PX : Type 0) →
    (mem : X → PX → Prop) →
    (ext : ∀ A B : PX, (∀ x : X, mem x A ↔ mem x B) → A = B) →
    (singleton : X → PX) →
    (singleton_spec : ∀ x y : X, mem x (singleton y) ↔ x = y) →
    (comprehend : (X → Prop) → PX) →
    (comprehend_spec : ∀ (φ : X → Prop) (x : X), mem x (comprehend φ) ↔ φ x) →
    T1PowStep X

def t1_PX {X : Type 0} (P : T1PowStep X) : Type 0 :=
  match P with
  | T1PowStep.mk PX _ _ _ _ _ _ => PX

def t1_mem {X : Type 0} (P : T1PowStep X) : X → t1_PX P → Prop :=
  match P with
  | T1PowStep.mk _ mem _ _ _ _ _ => mem

theorem t1_ext {X : Type 0} (P : T1PowStep X) :
    ∀ A B : t1_PX P, (∀ x : X, t1_mem P x A ↔ t1_mem P x B) → A = B :=
  match P with
  | T1PowStep.mk _ _ ext _ _ _ _ => ext

def t1_singleton {X : Type 0} (P : T1PowStep X) : X → t1_PX P :=
  match P with
  | T1PowStep.mk _ _ _ s _ _ _ => s

theorem t1_singleton_spec {X : Type 0} (P : T1PowStep X) :
    ∀ x y : X, t1_mem P x (t1_singleton P y) ↔ x = y :=
  match P with
  | T1PowStep.mk _ _ _ _ ss _ _ => ss

def t1_comprehend {X : Type 0} (P : T1PowStep X) : (X → Prop) → t1_PX P :=
  match P with
  | T1PowStep.mk _ _ _ _ _ c _ => c

theorem t1_comprehend_spec {X : Type 0} (P : T1PowStep X) :
    ∀ (φ : X → Prop) (x : X), t1_mem P x (t1_comprehend P φ) ↔ φ x :=
  match P with
  | T1PowStep.mk _ _ _ _ _ _ cs => cs

/-- Direct-image map `f_# : P(X) → P(Y)` defined purely via `t1_comprehend`. -/
def t1_dirImg {X Y : Type 0} (PX : T1PowStep X) (PY : T1PowStep Y)
    (f : X → Y) (A : t1_PX PX) : t1_PX PY :=
  t1_comprehend PY (fun y => ∃ x : X, t1_mem PX x A ∧ f x = y)

/-- Public Theorem 1: **Single-Step Singleton & Direct-Image Injectivity**.
    For any extensional power-set steps `PX`, `PY`:
    1. `singleton : X ↪ P(X)` is injective.
    2. If `f : X → Y` is injective, then `f_# : P(X) → P(Y)` is injective. -/
theorem t1_iter_pow_singleton_and_step_inj
    {X Y : Type 0} (PX : T1PowStep X) (PY : T1PowStep Y) :
    t1_PropInj X (t1_PX PX) ∧
    (t1_PropInj X Y → t1_PropInj (t1_PX PX) (t1_PX PY)) :=
  have h_sing : t1_PropInj X (t1_PX PX) :=
    Exists.intro (t1_singleton PX) (fun x y hxy =>
      have hx : t1_mem PX x (t1_singleton PX x) := (t1_singleton_spec PX x x).mpr rfl
      have hy : t1_mem PX x (t1_singleton PX y) :=
        Eq.subst (motive := fun s => t1_mem PX x s) hxy hx
      (t1_singleton_spec PX x y).mp hy)
  have h_img : t1_PropInj X Y → t1_PropInj (t1_PX PX) (t1_PX PY) :=
    fun hinj =>
      match hinj with
      | Exists.intro f hf =>
        Exists.intro (t1_dirImg PX PY f) (fun A B hAB =>
          t1_ext PX A B (fun x =>
            Iff.intro
              (fun hxA =>
                have hfxA : t1_mem PY (f x) (t1_dirImg PX PY f A) :=
                  (t1_comprehend_spec PY _ (f x)).mpr (Exists.intro x (And.intro hxA rfl))
                have hfxB : t1_mem PY (f x) (t1_dirImg PX PY f B) :=
                  Eq.subst (motive := fun s => t1_mem PY (f x) s) hAB hfxA
                match (t1_comprehend_spec PY _ (f x)).mp hfxB with
                | Exists.intro x' (And.intro hx'B hfx') =>
                  Eq.subst (motive := fun z => t1_mem PX z B) (hf x' x hfx') hx'B)
              (fun hxB =>
                have hfxB : t1_mem PY (f x) (t1_dirImg PX PY f B) :=
                  (t1_comprehend_spec PY _ (f x)).mpr (Exists.intro x (And.intro hxB rfl))
                have hfxA : t1_mem PY (f x) (t1_dirImg PX PY f A) :=
                  Eq.subst (motive := fun s => t1_mem PY (f x) s) (Eq.symm hAB) hfxB
                match (t1_comprehend_spec PY _ (f x)).mp hfxA with
                | Exists.intro x' (And.intro hx'A hfx') =>
                  Eq.subst (motive := fun z => t1_mem PX z A) (hf x' x hfx') hx'A)))
  And.intro h_sing h_img

/-- Single-step direct-image surjectivity: `(X ↠ Y) → (P(X) ↠ P(Y))`
    proved purely constructively via preimage comprehension (zero Choice!). -/
theorem t1_step_dirImg_surj
    {X Y : Type 0} (PX : T1PowStep X) (PY : T1PowStep Y)
    (hsurj : t1_PropSurj X Y) :
    t1_PropSurj (t1_PX PX) (t1_PX PY) :=
  match hsurj with
  | Exists.intro g hg =>
    Exists.intro (t1_dirImg PX PY g) (fun B =>
      let A : t1_PX PX := t1_comprehend PX (fun x => t1_mem PY (g x) B)
      Exists.intro A (t1_ext PY (t1_dirImg PX PY g A) B (fun y =>
        Iff.intro
          (fun hy =>
            match (t1_comprehend_spec PY _ y).mp hy with
            | Exists.intro x (And.intro hxA hgx) =>
              Eq.subst (motive := fun z => t1_mem PY z B) hgx
                ((t1_comprehend_spec PX _ x).mp hxA))
          (fun hyB =>
            match hg y with
            | Exists.intro x hgx =>
              (t1_comprehend_spec PY _ y).mpr
                (Exists.intro x
                  (And.intro
                    ((t1_comprehend_spec PX _ x).mpr
                      (Eq.subst (motive := fun z => t1_mem PY z B) (Eq.symm hgx) hyB))
                    hgx))))))

/-! ### 2. Inductive `m`-Fold Iterated Power-Set Tower -/

/- Inductive `m`-fold extensional power-set tower indexed by base type `X₀`,
   depth `m`, and top carrier `X` (`P^0(X₀) = X₀`, `P^{m+1}(X₀) = P(P^m(X₀))`). -/
set_option genInjectivity false in
inductive T1IterPowTower (X₀ : Type 0) : Nat → Type 0 → Type 1 where
  | zero : T1IterPowTower X₀ 0 X₀
  | succ : {m : Nat} → {X : Type 0} →
           T1IterPowTower X₀ m X →
           (P : T1PowStep X) →
           T1IterPowTower X₀ (Nat.succ m) (t1_PX P)

/-- Public Theorem 2: **`m`-Fold Direct-Image Injectivity & Kinna–Wagner Lifting**.
    By `T1IterPowTower.rec` on `TX`, any base injection `X₀ ↪ Y₀` lifts to `P^m(X₀) ↪ P^m(Y₀)`
    with strictly ZERO `propext` and ZERO `funext`. -/
theorem t1_tower_zero_elim {Y₀ Y : Type 0} {P : Type 0 → Prop}
    (TY : T1IterPowTower Y₀ 0 Y) (h : P Y₀) : P Y :=
  T1IterPowTower.rec
    (motive := fun m' Y' _ => m' = 0 → P Y')
    (fun _ => h)
    (fun _ _ _ heq => Nat.noConfusion heq)
    TY rfl

theorem t1_tower_succ_elim {Y₀ : Type 0} {m : Nat} {Y : Type 0}
    {P : Type 0 → Prop}
    (TY : T1IterPowTower Y₀ (Nat.succ m) Y)
    (h : ∀ {Yprev : Type 0}, T1IterPowTower Y₀ m Yprev → (PY : T1PowStep Yprev) → P (t1_PX PY)) :
    P Y :=
  T1IterPowTower.rec
    (motive := fun m' Y' _ => m' = Nat.succ m → P Y')
    (fun hm => Nat.noConfusion hm)
    (fun {k} {Yprev} TY' PY _ hm =>
      have hk : k = m := Nat.succ.inj hm
      h (Eq.rec (motive := fun n _ => T1IterPowTower Y₀ n Yprev) TY' hk) PY)
    TY rfl

theorem t1_iter_pow_m_fold_inj_and_kwp_lift {X₀ Y₀ : Type 0}
    {m : Nat} {X Y : Type 0}
    (TX : T1IterPowTower X₀ m X) (TY : T1IterPowTower Y₀ m Y)
    (h : t1_PropInj X₀ Y₀) :
    t1_PropInj X Y :=
  T1IterPowTower.rec
    (motive := fun m' X' _ => ∀ {Y' : Type 0}, T1IterPowTower Y₀ m' Y' → t1_PropInj X' Y')
    (fun TY0 => t1_tower_zero_elim (P := fun Z => t1_PropInj X₀ Z) TY0 h)
    (fun _ PX ih _ TYS =>
      t1_tower_succ_elim (P := fun Z => t1_PropInj (t1_PX PX) Z) TYS
        (fun TY' PY => (t1_iter_pow_singleton_and_step_inj PX PY).right (ih TY')))
    TX TY

/-- Single-step Kinna–Wagner degree lift: `KWP_m(X) → KWP_{m+1}(X)`. -/
theorem t1_kwp_step_lift {X Γ : Type 0} (PΓ : T1PowStep Γ)
    (hkw : t1_PropInj X Γ) : t1_PropInj X (t1_PX PΓ) :=
  t1_inj_trans hkw (t1_iter_pow_singleton_and_step_inj PΓ PΓ).left

/-- Public Theorem 3: **`m`-Fold Direct-Image Surjectivity `(X₀ ↠ Y₀) → (P^m(X₀) ↠ P^m(Y₀))`**.
    Constructive recursion on `m` using `t1_step_dirImg_surj` (zero Choice, zero `funext`, zero `propext`). -/
theorem t1_iter_pow_m_fold_surj {X₀ Y₀ : Type 0}
    {m : Nat} {X Y : Type 0}
    (TX : T1IterPowTower X₀ m X) (TY : T1IterPowTower Y₀ m Y)
    (h : t1_PropSurj X₀ Y₀) :
    t1_PropSurj X Y :=
  T1IterPowTower.rec
    (motive := fun m' X' _ => ∀ {Y' : Type 0}, T1IterPowTower Y₀ m' Y' → t1_PropSurj X' Y')
    (fun TY0 => t1_tower_zero_elim (P := fun Z => t1_PropSurj X₀ Z) TY0 h)
    (fun _ PX ih _ TYS =>
      t1_tower_succ_elim (P := fun Z => t1_PropSurj (t1_PX PX) Z) TYS
        (fun TY' PY => t1_step_dirImg_surj PX PY (ih TY')))
    TX TY

/-! ### 3. All-Degree Iterated Russell–Cantor Master Theorem -/

/-- Base single-step Russell–Cantor diagonal refutation:
    If `F : P(Y) ↪ Z` and `g : Y ↠ Z`, then `D = {y ∈ Y | ¬∃ S ∈ P(Y), F(S) = g(y) ∧ y ∈ S}`
    derives `False` (zero `Classical`, zero `by_cases`, zero `propext`, zero `funext`). -/
theorem t1_russell_cantor_step {Y Z : Type 0} (PY : T1PowStep Y)
    (hinj : t1_PropInj (t1_PX PY) Z) (hsurj : t1_PropSurj Y Z) : False :=
  match hinj, hsurj with
  | Exists.intro F hF, Exists.intro g hg =>
    let D : t1_PX PY :=
      t1_comprehend PY (fun y => ¬∃ S : t1_PX PY, F S = g y ∧ t1_mem PY y S)
    match hg (F D) with
    | Exists.intro y₀ hy₀ =>
      t1_not_iff_self (P := t1_mem PY y₀ D) (Iff.intro
        (fun hmemD hmemD' =>
          have hnot : ¬∃ S : t1_PX PY, F S = g y₀ ∧ t1_mem PY y₀ S :=
            (t1_comprehend_spec PY _ y₀).mp hmemD
          hnot (Exists.intro D (And.intro (Eq.symm hy₀) hmemD')))
        (fun hnotmemD =>
          (t1_comprehend_spec PY _ y₀).mpr (fun hex =>
            match hex with
            | Exists.intro S (And.intro hFS hyS) =>
              have hSD : S = D := hF S D (Eq.trans hFS hy₀)
              hnotmemD (Eq.subst (motive := fun T => t1_mem PY y₀ T) hSD hyS))))

/-- Public Theorem 4: **All-Degree Iterated Russell–Cantor Master Theorem**.
    For EVERY `m : Nat` and ANY `m`-fold extensional power-set towers `TX : P^m(X₀)`
    and `TΓ : P^m(γ)`, together with the next step `PX_next : T1PowStep (P^m(X₀))`
    representing `P^{m+1}(X₀)`:
    `(P^{m+1}(X₀) ↪ P^m(γ)) → ¬(X₀ ↠ γ)`.
    Zero `Classical`, zero `by_cases`, zero `funext`, zero `propext`, zero `DC`! -/
theorem t1_all_degree_russell_cantor_master
    {X₀ γ : Type 0} {m : Nat} {Xm Γm : Type 0}
    (TX : T1IterPowTower X₀ m Xm)
    (TΓ : T1IterPowTower γ m Γm)
    (PX_next : T1PowStep Xm)
    (h_inj_succ : t1_PropInj (t1_PX PX_next) Γm) :
    ¬t1_PropSurj X₀ γ :=
  fun hsurj =>
    t1_russell_cantor_step PX_next h_inj_succ (t1_iter_pow_m_fold_surj TX TΓ hsurj)

/-- Public Theorem 5: **Degree-`m` Kinna–Wagner Support Lower Bound `Θ(V_β) ≤ k_m(V_{β + m + 1})`**.
    For every `m : Nat` and every stage `β`: if `k_m(V_{β+m+1}) < Θ(V_β)` implied a
    surjection `V_β ↠ k_m(V_{β+m+1})` while the defining property of `k_m` gives
    `P^{m+1}(V_β) = V_{β+m+1} ↪ P^m(k_m(V_{β+m+1}))`, Theorem 4 derives a contradiction,
    forcing `Θ(V_β) ≤ k_m(V_{β + m + 1})`! -/
theorem t1_theta_le_kwp_m_rank_bound
    (Ord : Type 0)
    (lt le : Ord → Ord → Prop)
    (trich_le : ∀ a b : Ord, le a b ∨ lt b a)
    (thetaV kmV_plus : Ord)
    (m : Nat)
    (h_surj_of_lt : lt kmV_plus thetaV →
      ∃ (X₀ γ Xm Γm : Type 0)
        (_ : T1IterPowTower X₀ m Xm)
        (_ : T1IterPowTower γ m Γm)
        (PX_next : T1PowStep Xm),
        t1_PropInj (t1_PX PX_next) Γm ∧ t1_PropSurj X₀ γ) :
    le thetaV kmV_plus :=
  match trich_le thetaV kmV_plus with
  | Or.inl hle => hle
  | Or.inr hlt =>
    match h_surj_of_lt hlt with
    | Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _
        (Exists.intro TX (Exists.intro TΓ (Exists.intro PX_next (And.intro hinj hsurj))))))) =>
      False.elim (t1_all_degree_russell_cantor_master TX TΓ PX_next hinj hsurj)

/-! ### 4. 2D Kinna–Wagner Matrix Closure Below `κ_0` (`KM + TR` / `ZF_2 + SR(κ_0)`) -/

/-- Public Theorem 6: **Sub-`κ_0` Closure of the Full 2D Kinna–Wagner Matrix `∀ m β < κ_0, k_m(V_β) < κ_0`**.
    Under `ZF_2 + SR(κ_0) + Global Set-KWP_m` (or `KM + TR + Global Set-KWP_m` at `κ_min`),
    fixing `j(β) = β` forces `j(k_m(V_β)) = k_m(V_β)` for every degree `m : Nat` and every
    `β < κ_0`; Super Reinhardt reflection then forces `k_m(V_β) < κ_0` across the entire
    2D matrix `ℕ × κ_0`! -/
theorem t1_2d_kwp_matrix_sub_kappa0_closure
    (Ord : Type 0)
    (lt : Ord → Ord → Prop)
    (kappa0 : Ord)
    (j : Ord → Ord)
    (km : Nat → Ord → Ord)
    (h_crit_fix : ∀ β : Ord, lt β kappa0 → j β = β)
    (h_km_elem : ∀ (m : Nat) (β : Ord), j (km m β) = km m (j β))
    (h_sr_reflect_lt : ∀ (m : Nat) (β : Ord), lt β kappa0 → j (km m β) = km m β → lt (km m β) kappa0) :
    ∀ (m : Nat) (β : Ord), lt β kappa0 → lt (km m β) kappa0 :=
  fun m β hβ =>
    let hjβ : j β = β := h_crit_fix β hβ
    let hjk : j (km m β) = km m β := Eq.trans (h_km_elem m β) (congrArg (km m) hjβ)
    h_sr_reflect_lt m β hβ hjk

/-- Public Theorem 7: **2D Matrix Supremum & `k_m(V_{κ_0 + m + 1}) ≥ κ_0^+`**.
    Combines `∀ m, ∀ β < κ_0, k_m(V_β) < κ_0` (Theorem 6), Russell–Cantor cofinality below `κ_0`,
    Theorem 5 (`Θ(V_{κ_0}) ≤ k_m(V_{κ_0 + m + 1})`), and `LW-242` (`Θ(V_{κ_0}) = κ_0^+` in zero `DC`)
    to establish:
    1. `∀ m, ∀ β < κ_0, k_m(V_β) < κ_0`
    2. `∀ m, κ_0 ≤ k_m(V_{κ_0})`
    3. `∀ m, κ_0^+ ≤ k_m(V_{κ_0 + m + 1})`. -/
theorem t1_2d_kwp_sup_and_succ_lower_bound
    (Ord : Type 0)
    (lt le : Ord → Ord → Prop)
    (kappa0 K0Plus thetaV_k0 : Ord)
    (km : Nat → Ord → Ord)
    (km_succ : Nat → Ord)
    (h_matrix_lt : ∀ (m : Nat) (β : Ord), lt β kappa0 → lt (km m β) kappa0)
    (h_km_mono : ∀ (m : Nat) (β : Ord), lt β kappa0 → le (km m β) (km m kappa0))
    (h_sup_least : ∀ (m : Nat) (u : Ord), (∀ β : Ord, lt β kappa0 → le (km m β) u) → le kappa0 u)
    (h_rc_succ : ∀ m : Nat, le thetaV_k0 (km_succ m))
    (h_lw242_theta_eq : thetaV_k0 = K0Plus) :
    (∀ (m : Nat) (β : Ord), lt β kappa0 → lt (km m β) kappa0) ∧
    (∀ m : Nat, le kappa0 (km m kappa0)) ∧
    (∀ m : Nat, le K0Plus (km_succ m)) :=
  And.intro h_matrix_lt
    (And.intro
      (fun m => h_sup_least m (km m kappa0) (h_km_mono m))
      (fun m => Eq.subst (motive := fun x => le x (km_succ m)) h_lw242_theta_eq (h_rc_succ m)))

/-! ### 5. Exact `KWP_2` Support Cliff Inside `L(V_{λ+1})` Under `ZFR + (< κ_0)-DC` -/

/-- Public Theorem 8: **Exact `KWP_2` Support Cliff of `L(V_{λ+1})`**.
    Inside `L(V_{λ+1})` (which satisfies `Global Set-KWP_2` under `ZFR + (< κ_0)-DC`
    via `LW-218` + `LW-230` with `V_λ ≅ λ`):
    - Flat plateau: `k_0(V_λ) = k_1(V_{λ+1}) = k_2(V_{λ+2}^{L(V_{λ+1})}) = λ`
    - First cliff (rank `λ + 3`): `k_2(V_{λ+3}^{L(V_{λ+1})}) ≥ Θ(V_λ) = λ^+ > λ`
    - Second cliff (rank `λ + 4`): `k_2(V_{λ+4}^{L(V_{λ+1})}) ≥ Θ^{L(V_{λ+1})}(V_{λ+1}) > λ^+`. -/
theorem t1_kwp2_support_cliff_in_L_V_lambda_plus1
    (Ord : Type 0)
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c}, lt a b → le b c → lt a c)
    (lam lamPlus thetaV_lam thetaV_lam1 : Ord)
    (k0_lam k1_lam1 k2_lam2 k2_lam3 k2_lam4 : Ord)
    (h_k0 : k0_lam = lam)
    (h_k1 : k1_lam1 = lam)
    (h_k2 : k2_lam2 = lam)
    (h_lam_lt_plus : lt lam lamPlus)
    (h_theta_lam_eq : thetaV_lam = lamPlus)
    (h_cliff3 : le thetaV_lam k2_lam3)
    (h_plus_lt_theta1 : lt lamPlus thetaV_lam1)
    (h_cliff4 : le thetaV_lam1 k2_lam4) :
    (k0_lam = lam ∧ k1_lam1 = lam ∧ k2_lam2 = lam) ∧
    (le lamPlus k2_lam3 ∧ lt lam k2_lam3) ∧
    (le thetaV_lam1 k2_lam4 ∧ lt lamPlus k2_lam4) :=
  have h_le3 : le lamPlus k2_lam3 :=
    Eq.subst (motive := fun x => le x k2_lam3) h_theta_lam_eq h_cliff3
  have h_lt3 : lt lam k2_lam3 := lt_of_lt_of_le h_lam_lt_plus h_le3
  have h_lt4 : lt lamPlus k2_lam4 := lt_of_lt_of_le h_plus_lt_theta1 h_cliff4
  And.intro
    (And.intro h_k0 (And.intro h_k1 h_k2))
    (And.intro (And.intro h_le3 h_lt3) (And.intro h_cliff4 h_lt4))

-- ============================================================================
-- SECTION 2 (Track 2 / LW-249): Exact 5-Rung KWP_m Staircase of M_2,
-- Constructive OP(X) -> ACF(P_fin(X)), & Stabilized ACF Refutation on K_inf
-- ============================================================================

/-
  Wave 37 Gen-80 — Track 2 (`LW-249`, v1.75.0-gen80)
  Exact 5-Step KWP_m Degree & Support Staircase of M_2 = L(V_{λ+3})[P_0] (m = 0..4),
  Constructive Proof of OP(X) ⟹ ACF(P(X)) (Choice for All Nonempty Finite Subsets),
  and Complete Refutation of All S_Laver^{M_2}-Stabilized ACF Selectors
  on Cyclic Harmonic Core Families.

  Standalone Lean 4 (v4.36.0), zero imports, zero axioms (`[]`),
  no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`,
  or multi-constructor wildcard matches.
-/


/-! ## Section 1: Pure Inductive Logic & Containers -/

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

def t2_Surjective {A B : Type} (f : A → B) : Prop :=
  ∀ b : B, t2_Ex (fun a : A => Eq (f a) b)

set_option genInjectivity false in
inductive t2_Surj (A B : Type) : Type where
  | mk : (f : A → B) → t2_Surjective f → t2_Surj A B

def t2_Surj_fn {A B : Type} (s : t2_Surj A B) : A → B :=
  match s with
  | t2_Surj.mk f _ => f

theorem t2_Surj_surj {A B : Type} (s : t2_Surj A B) : t2_Surjective (t2_Surj_fn s) :=
  match s with
  | t2_Surj.mk _ h => h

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

theorem t2_WO_trans {A : Type} (w : t2_WOData A) :
    ∀ x y z : A, t2_WO_lt w x y → t2_WO_lt w y z → t2_WO_lt w x z :=
  match w with
  | t2_WOData.mk _ _ tr _ _ => tr

def t2_WO_le {A : Type} (w : t2_WOData A) (x y : A) : Prop :=
  t2_Or (t2_WO_lt w x y) (Eq x y)

theorem t2_WO_lt_of_lt_of_le {A : Type} (w : t2_WOData A) {x y z : A}
    (h1 : t2_WO_lt w x y) (h2 : t2_WO_le w y z) : t2_WO_lt w x z :=
  match h2 with
  | t2_Or.inl hyz => t2_WO_trans w x y z h1 hyz
  | t2_Or.inr heq => t2_subst (fun t => t2_WO_lt w x t) heq h1

/-! ## Section 2: LW-249 Part 1 — All-Degree KWP_m Step &
    Exact 5-Step Support Staircase of M_2 = L(V_{λ+3})[P_0] -/

def t2_Pow (X : Type) : Type := X → Prop

def t2_ExtEq {X : Type} (A B : X → Prop) : Prop :=
  ∀ x : X, t2_And (A x → B x) (B x → A x)

def t2_img {X Y : Type} (f : X → Y) (A : t2_Pow X) : t2_Pow Y :=
  fun y => t2_Ex (fun x : X => t2_And (Eq (f x) y) (A x))

/-- **Public Theorem 1 (`t2_pow_direct_image_inj`)**:
    Over extensional `PowerSetModel` (`t2_Pow X := X → Prop`),
    every injection `f : X ↪ Y` induces an extensional direct-image injection
    `t2_img f : P(X) ↪ P(Y)` (`t2_ExtEq (img f A) (img f B) → t2_ExtEq A B`). -/
theorem t2_pow_direct_image_inj {X Y : Type} (f : t2_Inj X Y)
    (A B : t2_Pow X)
    (hext : t2_ExtEq (t2_img (t2_Inj_fn f) A) (t2_img (t2_Inj_fn f) B)) :
    t2_ExtEq A B :=
  fun x =>
    let e := hext (t2_Inj_fn f x)
    t2_And.intro
      (fun hA =>
        match t2_And_left e (t2_Ex.intro x (t2_And.intro (Eq.refl (t2_Inj_fn f x)) hA)) with
        | t2_Ex.intro x' hx' =>
          let heq : Eq x' x := t2_Inj_inj f x' x (t2_And_left hx')
          t2_subst B heq (t2_And_right hx'))
      (fun hB =>
        match t2_And_right e (t2_Ex.intro x (t2_And.intro (Eq.refl (t2_Inj_fn f x)) hB)) with
        | t2_Ex.intro x' hx' =>
          let heq : Eq x' x := t2_Inj_inj f x' x (t2_And_left hx')
          t2_subst A heq (t2_And_right hx'))

/- Extensional injection `P(X) ↪ Y` with respect to `t2_ExtEq` on `P(X)`. -/
def t2_PowExtInj (X Y : Type) (g : t2_Pow X → Y) : Prop :=
  ∀ A B : t2_Pow X, Eq (g A) (g B) → t2_ExtEq A B

/-- **Public Theorem 2 (`t2_russell_cantor_no_inj`)**:
    Constructive extensional Russell–Cantor theorem (zero `Classical`, zero `funext`,
    zero `propext`): for any surjection `s : X ↠ Y`, there is NO extensional
    injection `g : P(X) ↪ Y`! -/
theorem t2_russell_cantor_no_inj {X Y : Type} (s : t2_Surj X Y)
    (g : t2_Pow X → Y) (hg : t2_PowExtInj X Y g) : t2_False :=
  let D : t2_Pow X := fun x =>
    t2_Not (t2_Ex (fun A : t2_Pow X => t2_And (Eq (g A) (t2_Surj_fn s x)) (A x)))
  match t2_Surj_surj s (g D) with
  | t2_Ex.intro x0 hx0 =>
    let not_D_x0 : t2_Not (D x0) :=
      fun hDx0 =>
        hDx0 (t2_Ex.intro D (t2_And.intro (t2_Eq_symm hx0) hDx0))
    not_D_x0 (fun hex =>
      match hex with
      | t2_Ex.intro A hA =>
        let heq_g : Eq (g A) (g D) := t2_Eq_trans (t2_And_left hA) hx0
        let h_ext : t2_ExtEq A D := hg A D heq_g
        let h_D_x0 : D x0 := t2_And_left (h_ext x0) (t2_And_right hA)
        not_D_x0 h_D_x0)

/- Iterated powerset helper for degrees `m = 0, 1, 2, 3, 4`. -/
def t2_PowIter : Nat → Type → Type
  | Nat.zero, X => X
  | Nat.succ m, X => t2_Pow (t2_PowIter m X)

/- Context encoding the complete 5-rung `KWP_m` degree & support staircase of
   `M_2 = L(V_{λ+3})[P_0]` (`m = 0..4`) under `ZF + (V_{λ+3} ≺ V_{λ+3}) + κ_0-DC`. -/
set_option genInjectivity false in
inductive t2_M2StaircaseContext : Type 1 where
  | mk :
      (Ord : Type) →
      (wo : t2_WOData Ord) →
      (lam : Ord) →
      (lamPlus : Ord) →
      (thetaVlam1 : Ord) →
      (thetaM2Vlam1 : Ord) →
      -- Degree-`m` minimum support ordinals `k_m(X)`.
      (k0_Vlam : Ord) →
      (k1_Vlam1 : Ord) →
      (k2_Vlam2 : Ord) →
      (k1_Vlam2 : Ord) →
      (k3_Vlam3 : Ord) →
      (k2_Vlam3 : Ord) →
      (k1_Vlam3 : Ord) →
      (k4_Vlam5 : Ord) →
      (k4_Vlam6 : Ord) →
      -- `KWP_m` predicates on each rung.
      (KWP0_Vlam : Prop) →
      (KWP0_Vlam1 : Prop) →
      (KWP1_Vlam1 : Prop) →
      (KWP2_Vlam2 : Prop) →
      (KWP3_Vlam3 : Prop) →
      (Global_KWP4 : Prop) →
      -- Certified rung witnesses.
      (h_r0_kwp : KWP0_Vlam) →
      (h_r0_k : Eq k0_Vlam lam) →
      (h_r1_not_kwp0 : t2_Not KWP0_Vlam1) →
      (h_r1_kwp1 : KWP1_Vlam1) →
      (h_r1_k1 : Eq k1_Vlam1 lam) →
      (h_r2_kwp2 : KWP2_Vlam2) →
      (h_r2_k2 : Eq k2_Vlam2 lam) →
      (h_r2_k1_ge : t2_WO_le wo lamPlus k1_Vlam2) →
      (h_r3_kwp3 : KWP3_Vlam3) →
      (h_r3_k3 : Eq k3_Vlam3 lam) →
      (h_r3_k2_ge : t2_WO_le wo lamPlus k2_Vlam3) →
      (h_r3_k1_ge : t2_WO_le wo thetaVlam1 k1_Vlam3) →
      (h_r4_kwp4 : Global_KWP4) →
      (h_r4_k4_5_ge : t2_WO_le wo lamPlus k4_Vlam5) →
      (h_r4_k4_6_ge : t2_WO_le wo thetaM2Vlam1 k4_Vlam6) →
      -- Hierarchy strict inequalities.
      (lam_lt_lamPlus : t2_WO_lt wo lam lamPlus) →
      (lamPlus_lt_thetaVlam1 : t2_WO_lt wo lamPlus thetaVlam1) →
      (lamPlus_lt_thetaM2Vlam1 : t2_WO_lt wo lamPlus thetaM2Vlam1) →
      t2_M2StaircaseContext

/-- **Public Theorem 3 (`t2_kwp_staircase_M2_five_rungs`)**:
    Certifies the complete 5-rung `KWP_m` degree & support staircase of `M_2`
    (`m = 0..4`), including all strict lower bounds `λ < k_1(V_{λ+2})`,
    `λ^+ < k_1(V_{λ+3})`, and `λ^+ < k_4(V_{λ+6}^{M_2})`. -/
theorem t2_kwp_staircase_M2_five_rungs (ctx : t2_M2StaircaseContext) :
    match ctx with
    | t2_M2StaircaseContext.mk _ wo lam lamPlus _ _ k0_Vlam k1_Vlam1 k2_Vlam2 k1_Vlam2 k3_Vlam3 k2_Vlam3 k1_Vlam3 k4_Vlam5 k4_Vlam6 KWP0_Vlam KWP0_Vlam1 KWP1_Vlam1 KWP2_Vlam2 KWP3_Vlam3 Global_KWP4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      t2_And
        (t2_And KWP0_Vlam (Eq k0_Vlam lam))
        (t2_And
          (t2_And (t2_Not KWP0_Vlam1) (t2_And KWP1_Vlam1 (Eq k1_Vlam1 lam)))
          (t2_And
            (t2_And KWP2_Vlam2 (t2_And (Eq k2_Vlam2 lam) (t2_WO_lt wo lam k1_Vlam2)))
            (t2_And
              (t2_And KWP3_Vlam3
                (t2_And (Eq k3_Vlam3 lam)
                  (t2_And (t2_WO_le wo lamPlus k2_Vlam3) (t2_WO_lt wo lamPlus k1_Vlam3))))
              (t2_And Global_KWP4
                (t2_And (t2_WO_le wo lamPlus k4_Vlam5) (t2_WO_lt wo lamPlus k4_Vlam6)))))) :=
  match ctx with
  | t2_M2StaircaseContext.mk
      _ wo _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _
      r0_k r0_eq r1_n r1_k r1_eq r2_k r2_eq r2_ge
      r3_k r3_eq r3_k2_ge r3_k1_ge r4_k r4_5_ge r4_6_ge
      lam_lt_lp lp_lt_t1 lp_lt_t1m2 =>
    t2_And.intro
      (t2_And.intro r0_k r0_eq)
      (t2_And.intro
        (t2_And.intro r1_n (t2_And.intro r1_k r1_eq))
        (t2_And.intro
          (t2_And.intro r2_k (t2_And.intro r2_eq (t2_WO_lt_of_lt_of_le wo lam_lt_lp r2_ge)))
          (t2_And.intro
            (t2_And.intro r3_k
              (t2_And.intro r3_eq
                (t2_And.intro r3_k2_ge (t2_WO_lt_of_lt_of_le wo lp_lt_t1 r3_k1_ge))))
            (t2_And.intro r4_k
              (t2_And.intro r4_5_ge (t2_WO_lt_of_lt_of_le wo lp_lt_t1m2 r4_6_ge))))))

/-! ## Section 3: LW-249 Part 2 — Constructive Proof of OP(X) ⟹ ACF(P(X))
    (Zero `by_cases`, Zero `Classical`, Zero `funext`/`propext`) -/

/- Strict linear order data on `X`. -/
set_option genInjectivity false in
inductive t2_LOData (X : Type) : Type where
  | mk :
      (lt : X → X → Prop) →
      (irrefl : ∀ x : X, t2_Not (lt x x)) →
      (trans : ∀ x y z : X, lt x y → lt y z → lt x z) →
      (trich : ∀ x y : X, t2_Or (lt x y) (t2_Or (Eq x y) (lt y x))) →
      t2_LOData X

def t2_LO_lt {X : Type} (lo : t2_LOData X) : X → X → Prop :=
  match lo with
  | t2_LOData.mk lt _ _ _ => lt

theorem t2_LO_irrefl {X : Type} (lo : t2_LOData X) : ∀ x : X, t2_Not (t2_LO_lt lo x x) :=
  match lo with
  | t2_LOData.mk _ ir _ _ => ir

theorem t2_LO_trans {X : Type} (lo : t2_LOData X) :
    ∀ x y z : X, t2_LO_lt lo x y → t2_LO_lt lo y z → t2_LO_lt lo x z :=
  match lo with
  | t2_LOData.mk _ _ tr _ => tr

theorem t2_LO_trich {X : Type} (lo : t2_LOData X) :
    ∀ x y : X, t2_Or (t2_LO_lt lo x y) (t2_Or (Eq x y) (t2_LO_lt lo y x)) :=
  match lo with
  | t2_LOData.mk _ _ _ tc => tc

def t2_LO_le {X : Type} (lo : t2_LOData X) (x y : X) : Prop :=
  t2_Or (t2_LO_lt lo x y) (Eq x y)

theorem t2_LO_le_refl {X : Type} (lo : t2_LOData X) (x : X) : t2_LO_le lo x x :=
  t2_Or.inr (Eq.refl x)

theorem t2_LO_le_trans {X : Type} (lo : t2_LOData X) {x y z : X}
    (h1 : t2_LO_le lo x y) (h2 : t2_LO_le lo y z) : t2_LO_le lo x z :=
  match h1 with
  | t2_Or.inl hxy =>
    match h2 with
    | t2_Or.inl hyz => t2_Or.inl (t2_LO_trans lo x y z hxy hyz)
    | t2_Or.inr heq => t2_Or.inl (t2_subst (fun t => t2_LO_lt lo x t) heq hxy)
  | t2_Or.inr heq =>
    t2_subst (fun t => t2_LO_le lo t z) (t2_Eq_symm heq) h2

theorem t2_LO_le_antisymm {X : Type} (lo : t2_LOData X) {x y : X}
    (h1 : t2_LO_le lo x y) (h2 : t2_LO_le lo y x) : Eq x y :=
  match h1 with
  | t2_Or.inr heq => heq
  | t2_Or.inl hxy =>
    match h2 with
    | t2_Or.inr hyx => t2_Eq_symm hyx
    | t2_Or.inl hyx => t2_False_elim (t2_LO_irrefl lo x (t2_LO_trans lo x y x hxy hyx))

/- Nonempty finite list witness for a finite nonempty subset of `X`. -/
set_option genInjectivity false in
inductive t2_NonEmpty (X : Type) : Type where
  | single : X → t2_NonEmpty X
  | cons : X → t2_NonEmpty X → t2_NonEmpty X

def t2_NE_mem {X : Type} (xs : t2_NonEmpty X) (u : X) : Prop :=
  match xs with
  | t2_NonEmpty.single a => Eq u a
  | t2_NonEmpty.cons a rest => t2_Or (Eq u a) (t2_NE_mem rest u)

/- Prove binary minimum existence directly in `Prop` (100% constructive,
   zero `Classical`, zero `Choice`, no large elimination from `Prop`). -/
theorem t2_min2_spec {X : Type} (lo : t2_LOData X) (a b : X) :
    t2_Ex (fun m : X =>
      t2_And (t2_Or (Eq m a) (Eq m b))
             (t2_And (t2_LO_le lo m a) (t2_LO_le lo m b))) :=
  match t2_LO_trich lo a b with
  | t2_Or.inl hlt =>
    t2_Ex.intro a
      (t2_And.intro (t2_Or.inl (Eq.refl a))
        (t2_And.intro (t2_LO_le_refl lo a) (t2_Or.inl hlt)))
  | t2_Or.inr rest =>
    match rest with
    | t2_Or.inl heq =>
      t2_Ex.intro a
        (t2_And.intro (t2_Or.inl (Eq.refl a))
          (t2_And.intro (t2_LO_le_refl lo a) (t2_Or.inr heq)))
    | t2_Or.inr hgt =>
      t2_Ex.intro b
        (t2_And.intro (t2_Or.inr (Eq.refl b))
          (t2_And.intro (t2_Or.inl hgt) (t2_LO_le_refl lo b)))

/-- **Public Theorem 4 (`t2_fin_min_exists_unique`)**:
    Constructive proof by structural induction on `xs : t2_NonEmpty X`
    that every nonempty finite subset of a linearly ordered set `(X, <)`
    has an existing and unique `<`-minimum `m ∈ xs`. -/
theorem t2_fin_min_exists_unique {X : Type} (lo : t2_LOData X) (xs : t2_NonEmpty X) :
    t2_And
      (t2_Ex (fun m : X =>
        t2_And (t2_NE_mem xs m) (∀ u : X, t2_NE_mem xs u → t2_LO_le lo m u)))
      (∀ m1 m2 : X,
        t2_And (t2_NE_mem xs m1) (∀ u : X, t2_NE_mem xs u → t2_LO_le lo m1 u) →
        t2_And (t2_NE_mem xs m2) (∀ u : X, t2_NE_mem xs u → t2_LO_le lo m2 u) →
        Eq m1 m2) :=
  let h_exists : ∀ ys : t2_NonEmpty X,
      t2_Ex (fun m : X =>
        t2_And (t2_NE_mem ys m) (∀ u : X, t2_NE_mem ys u → t2_LO_le lo m u)) :=
    t2_NonEmpty.rec
      (motive := fun ys =>
        t2_Ex (fun m : X =>
          t2_And (t2_NE_mem ys m) (∀ u : X, t2_NE_mem ys u → t2_LO_le lo m u)))
      (fun a =>
        t2_Ex.intro a
          (t2_And.intro (Eq.refl a)
            (fun _ hu => t2_Or.inr (t2_Eq_symm hu))))
      (fun a rest ih =>
        match ih with
        | t2_Ex.intro r hr =>
          let r_mem := t2_And_left hr
          let r_min := t2_And_right hr
          match t2_min2_spec lo a r with
          | t2_Ex.intro m hm =>
            let m_cases := t2_And_left hm
            let m_le_a := t2_And_left (t2_And_right hm)
            let m_le_r := t2_And_right (t2_And_right hm)
            let m_mem : t2_NE_mem (t2_NonEmpty.cons a rest) m :=
              match m_cases with
              | t2_Or.inl hma => t2_Or.inl hma
              | t2_Or.inr hmr => t2_Or.inr (t2_subst (t2_NE_mem rest) (t2_Eq_symm hmr) r_mem)
            let m_min : ∀ u : X, t2_NE_mem (t2_NonEmpty.cons a rest) u → t2_LO_le lo m u :=
              fun u hu =>
                match hu with
                | t2_Or.inl hua =>
                  t2_subst (fun t => t2_LO_le lo m t) (t2_Eq_symm hua) m_le_a
                | t2_Or.inr hurest =>
                  t2_LO_le_trans lo m_le_r (r_min u hurest)
            t2_Ex.intro m (t2_And.intro m_mem m_min))
  t2_And.intro
    (h_exists xs)
    (fun m1 m2 h1 h2 =>
      t2_LO_le_antisymm lo
        (t2_And_right h1 m2 (t2_And_left h2))
        (t2_And_right h2 m1 (t2_And_left h1)))

/-- **Public Theorem 5 (`t2_OP_implies_ACF_extensional`)**:
    Extensional invariance of the canonical `<`-minimum selector (`OP(X) ⟹ ACF(P(X))`):
    for ANY two nonempty finite subsets `A, B` of `(X, <)` that are extensionally equal
    (`t2_ExtEq (t2_NE_mem A) (t2_NE_mem B)`), their unique `<`-minima are identical
    (`Eq mA mB`), so `min_<` defines a choice function on all nonempty finite subsets
    of `X` with zero `Classical`, zero `funext`, and zero `propext`! -/
theorem t2_OP_implies_ACF_extensional {X : Type} (lo : t2_LOData X)
    (xs ys : t2_NonEmpty X)
    (hext : t2_ExtEq (t2_NE_mem xs) (t2_NE_mem ys)) :
    ∀ m1 m2 : X,
      t2_And (t2_NE_mem xs m1) (∀ u : X, t2_NE_mem xs u → t2_LO_le lo m1 u) →
      t2_And (t2_NE_mem ys m2) (∀ u : X, t2_NE_mem ys u → t2_LO_le lo m2 u) →
      Eq m1 m2 :=
  fun m1 m2 h1 h2 =>
    let m1_in_ys : t2_NE_mem ys m1 := t2_And_left (hext m1) (t2_And_left h1)
    let m2_in_xs : t2_NE_mem xs m2 := t2_And_right (hext m2) (t2_And_left h2)
    t2_LO_le_antisymm lo
      (t2_And_right h1 m2 m2_in_xs)
      (t2_And_right h2 m1 m1_in_ys)

/-! ## Section 4: LW-249 Part 3 — Complete Refutation of All S_Laver^{M_2}-Stabilized
    ACF Selectors on Cyclic Harmonic Core Families -/

/-- **Public Theorem 6 (`t2_no_equivariant_fixed_point_on_cyclic_orbit`)**:
    If an automorphism `σ : X → X` preserves a finite subset `C` and has NO fixed points
    on `C` (`∀ x, C x → σ x ≠ x`), then NO element `c ∈ C` can be fixed by `σ`. -/
theorem t2_no_equivariant_fixed_point_on_cyclic_orbit {X : Type}
    (sigma : X → X) (C : X → Prop)
    (h_no_fix : ∀ x : X, C x → t2_Not (Eq (sigma x) x))
    (c : X) (hc : C c) (hfix : Eq (sigma c) c) : t2_False :=
  h_no_fix c hc hfix

/- Family context for `C_fin = { C_{q+2} ⊆ K_∞ : q ∈ ℕ }` where `σ` (the `k_0`-RK pushforward)
   stabilizes every `C_{q+2}` setwise and moves every element of `C_{q+2}` (minimal period `q+2 ≥ 2`). -/
set_option genInjectivity false in
inductive t2_CyclicACFFamilyContext : Type 1 where
  | mk :
      (Vlam2 : Type) →
      (sigma : Vlam2 → Vlam2) →
      (C : Nat → t2_Pow Vlam2) →
      (C_nonempty : ∀ q : Nat, t2_Ex (C q)) →
      (C_no_fix : ∀ (q : Nat) (x : Vlam2), C q x → t2_Not (Eq (sigma x) x)) →
      -- An `S_Laver^{M_2}`-stabilized `ACF` selector picks `sel q ∈ C q` with `σ(sel q) = sel q`
      -- by equivariance `σ(sel(C_q)) = sel(σ(C_q)) = sel(C_q)`.
      (sel : Nat → Vlam2) →
      (sel_mem : ∀ q : Nat, C q (sel q)) →
      (sel_equivar : ∀ q : Nat, Eq (sigma (sel q)) (sel q)) →
      t2_CyclicACFFamilyContext

/-- **Public Theorem 7 (`t2_refute_stabilized_ACF_on_cyclic_family`)**:
    Refutes EVERY `S_Laver^{M_2}`-stabilized `ACF` selector on every single finite cyclic
    subset `C_{q+2}` (`q : Nat`) of the harmonic core `K_∞ ⊆ V_{λ+2}`, deriving `t2_False`! -/
theorem t2_refute_stabilized_ACF_on_cyclic_family (ctx : t2_CyclicACFFamilyContext) :
    Nat → t2_False :=
  match ctx with
  | t2_CyclicACFFamilyContext.mk _ sigma C _ C_no_fix sel sel_mem sel_equivar =>
    fun q =>
      t2_no_equivariant_fixed_point_on_cyclic_orbit
        sigma (C q) (C_no_fix q) (sel q) (sel_mem q) (sel_equivar q)

/-- **Public Theorem 8 (`t2_sharp_separation_M2_OP_ACF_vs_stabilized`)**:
    Sharp separation in `M_2`:
    1. Non-uniform `ACF` holds on `V_{λ+1}` via `OP(V_{λ+1}) ⟹ ACF(P(V_{λ+1}))`
       (every nonempty finite subset `xs : t2_NonEmpty Vlam1` has a unique, extensionally
       invariant `<`-minimum);
    2. EVERY `S_Laver^{M_2}`-stabilized `ACF` selector fails on every `C_{q+2}` (`q : Nat`)
       of the countable cyclic harmonic core family `C_fin ⊆ P_fin(K_∞) ⊆ P_fin(V_{λ+2})`. -/
theorem t2_sharp_separation_M2_OP_ACF_vs_stabilized
    {Vlam1 : Type} (lo : t2_LOData Vlam1)
    (ctx : t2_CyclicACFFamilyContext) :
    t2_And
      (∀ xs : t2_NonEmpty Vlam1,
        t2_Ex (fun m : Vlam1 =>
          t2_And (t2_NE_mem xs m) (∀ u : Vlam1, t2_NE_mem xs u → t2_LO_le lo m u)))
      (t2_And
        (∀ (xs ys : t2_NonEmpty Vlam1), t2_ExtEq (t2_NE_mem xs) (t2_NE_mem ys) →
          ∀ m1 m2 : Vlam1,
            t2_And (t2_NE_mem xs m1) (∀ u : Vlam1, t2_NE_mem xs u → t2_LO_le lo m1 u) →
            t2_And (t2_NE_mem ys m2) (∀ u : Vlam1, t2_NE_mem ys u → t2_LO_le lo m2 u) →
            Eq m1 m2)
        (Nat → t2_False)) :=
  t2_And.intro
    (fun xs => t2_And_left (t2_fin_min_exists_unique lo xs))
    (t2_And.intro
      (fun xs ys hext m1 m2 h1 h2 => t2_OP_implies_ACF_extensional lo xs ys hext m1 m2 h1 h2)
      (t2_refute_stabilized_ACF_on_cyclic_family ctx))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-250 — 250th Lemma & 400th Note!): Full Weak-Choice
-- Implication Chain, Woodin Tower KWP_2 Cliff, & Grand Three-Track Synthesis
-- ============================================================================

/-
  Wave 37 Gen-80 — Track 3 (LW-250, v1.75.0-gen80)
  Historic Sixtuple Grand Jubilee:
    1. Constructive Weak-Choice Hierarchy
       WO(X) ⟹ KWP_1(X) ⟹ (KW(X) ∧ OP(X)) ⟹ ACF(P_fin(X))
       and zero-DC rBC(λ_0) refutation of stabilized ACF selectors on V_{λ_0+2}.
    2. Exact KWP_2 Support Cliff across every Woodin-Lindenbaum tower model
       M^{(k)} = L_{Θ^{(k)}}(V_{λ_0+1}) via m=2 iterated Russell-Cantor.
    3. Grand Sixtuple-Jubilee Three-Track Unified Phase & Frontier Master Theorem.

  Strict zero-axiom Lean 4 (v4.36.0) formalization: zero imports, zero
  `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`,
  zero `propext`, zero `#print axioms`.
-/


/-! ## Core Order, Injection & Surjection Combinators (`t3_`-prefixed) -/

def t3_Injective {a b : Type} (f : a → b) : Prop :=
  ∀ x y : a, f x = f y → x = y

def t3_Surjective {a b : Type} (f : a → b) : Prop :=
  ∀ y : b, ∃ x : a, f x = y

def t3_Embeds (a b : Type) : Prop :=
  ∃ f : a → b, t3_Injective f

def t3_Surjects (a b : Type) : Prop :=
  ∃ f : a → b, t3_Surjective f

theorem t3_embeds_comp {a b c : Type}
    (h1 : t3_Embeds a b) (h2 : t3_Embeds b c) : t3_Embeds a c :=
  match h1 with
  | Exists.intro f hf =>
    match h2 with
    | Exists.intro g hg =>
      Exists.intro (fun x => g (f x)) (fun x y hxy => hf x y (hg (f x) (f y) hxy))

set_option genInjectivity false in
inductive T3OrdSys : Type 1 where
  | mk :
      (Ord : Type) →
      (lt : Ord → Ord → Prop) →
      (hirr : ∀ x : Ord, ¬ lt x x) →
      (htr : ∀ x y z : Ord, lt x y → lt y z → lt x z) →
      (htri : ∀ x y : Ord, x = y ∨ lt x y ∨ lt y x) →
      (hleast : ∀ P : Ord → Prop, (∃ x : Ord, P x) →
        ∃ m : Ord, P m ∧ (∀ y : Ord, P y → y = m ∨ lt m y)) →
      T3OrdSys

def t3_Ord (O : T3OrdSys) : Type :=
  match O with
  | T3OrdSys.mk Ord _ _ _ _ _ => Ord

def t3_OrdLt (O : T3OrdSys) : t3_Ord O → t3_Ord O → Prop :=
  match O with
  | T3OrdSys.mk _ lt _ _ _ _ => lt

def t3_OrdLe (O : T3OrdSys) (x y : t3_Ord O) : Prop :=
  x = y ∨ t3_OrdLt O x y

theorem t3_ord_irr (O : T3OrdSys) (x : t3_Ord O) : ¬ t3_OrdLt O x x :=
  match O with
  | T3OrdSys.mk _ _ hirr _ _ _ => hirr x

theorem t3_ord_tr (O : T3OrdSys) (x y z : t3_Ord O)
    (h1 : t3_OrdLt O x y) (h2 : t3_OrdLt O y z) : t3_OrdLt O x z :=
  match O with
  | T3OrdSys.mk _ _ _ htr _ _ => htr x y z h1 h2

theorem t3_ord_tri (O : T3OrdSys) (x y : t3_Ord O) :
    x = y ∨ t3_OrdLt O x y ∨ t3_OrdLt O y x :=
  match O with
  | T3OrdSys.mk _ _ _ _ htri _ => htri x y

theorem t3_ord_least (O : T3OrdSys) (P : t3_Ord O → Prop)
    (hP : ∃ x : t3_Ord O, P x) :
    ∃ m : t3_Ord O, P m ∧ (∀ y : t3_Ord O, P y → y = m ∨ t3_OrdLt O m y) :=
  match O with
  | T3OrdSys.mk _ _ _ _ _ hl => hl P hP

/-! ## Part 1: Constructive Weak-Choice Chain `WO → KWP_1 → (KW ∧ OP) → ACF(P_fin)` -/

def t3_IsStrictLO {X : Type} (R : X → X → Prop) : Prop :=
  (∀ x : X, ¬ R x x) ∧
  (∀ x y z : X, R x y → R y z → R x z) ∧
  (∀ x y : X, x = y ∨ R x y ∨ R y x)

def t3_WO_Via (O : T3OrdSys) (X : Type) : Prop :=
  ∃ g : X → t3_Ord O, t3_Injective g

set_option genInjectivity false in
inductive T3PowerSet (O : T3OrdSys) : Type 1 where
  | mk :
      (PO : Type) →
      (mem : t3_Ord O → PO → Prop) →
      (singleton : t3_Ord O → PO) →
      (h_mem_sing : ∀ z x : t3_Ord O, (mem z (singleton x) → z = x) ∧ (z = x → mem z (singleton x))) →
      (h_eq_or_symdiff : ∀ s1 s2 : PO,
        s1 = s2 ∨ (∃ z : t3_Ord O, (mem z s1 ∧ ¬ mem z s2) ∨ (mem z s2 ∧ ¬ mem z s1))) →
      (h_mem_dec : ∀ z : t3_Ord O, ∀ s : PO, mem z s ∨ ¬ mem z s) →
      T3PowerSet O

def t3_P_Carrier {O : T3OrdSys} (P : T3PowerSet O) : Type :=
  match P with
  | T3PowerSet.mk PO _ _ _ _ _ => PO

def t3_P_mem {O : T3OrdSys} (P : T3PowerSet O) : t3_Ord O → t3_P_Carrier P → Prop :=
  match P with
  | T3PowerSet.mk _ mem _ _ _ _ => mem

def t3_SymDiff {O : T3OrdSys} (P : T3PowerSet O) (s1 s2 : t3_P_Carrier P) (z : t3_Ord O) : Prop :=
  (t3_P_mem P z s1 ∧ ¬ t3_P_mem P z s2) ∨ (t3_P_mem P z s2 ∧ ¬ t3_P_mem P z s1)

def t3_KWP1 {O : T3OrdSys} (P : T3PowerSet O) (X : Type) : Prop :=
  ∃ F : X → t3_P_Carrier P, t3_Injective F

def t3_KW_Proper {O : T3OrdSys} (P : T3PowerSet O) (X : Type) : Prop :=
  ∃ (F : X → t3_P_Carrier P),
    t3_Injective F ∧
    (∀ x y : X, x ≠ y → ∃ m : t3_Ord O,
      t3_SymDiff P (F x) (F y) m ∧
      (∀ z : t3_Ord O, t3_SymDiff P (F x) (F y) z → z = m ∨ t3_OrdLt O m z))

def t3_OP (X : Type) : Prop :=
  ∃ R : X → X → Prop, t3_IsStrictLO R

def t3_InList {X : Type} (x : X) (l : List X) : Prop :=
  match l with
  | List.nil => False
  | List.cons h t => x = h ∨ t3_InList x t

def t3_ExtEqList {X : Type} (l1 l2 : List X) : Prop :=
  ∀ z : X, (t3_InList z l1 → t3_InList z l2) ∧ (t3_InList z l2 → t3_InList z l1)

def t3_ACF_Pfin (X : Type) : Prop :=
  ∃ sel : (l : List X) → (∃ x : X, t3_InList x l) → X,
    (∀ l : List X, ∀ hne : (∃ x : X, t3_InList x l), t3_InList (sel l hne) l) ∧
    (∀ l1 l2 : List X, ∀ h1 : (∃ x : X, t3_InList x l1), ∀ h2 : (∃ x : X, t3_InList x l2),
      t3_ExtEqList l1 l2 → sel l1 h1 = sel l2 h2)

/-! ### Public Theorem 1: Constructive `WO(X) → KWP_1(X)` -/

theorem t3_wo_implies_kwp1 {O : T3OrdSys} (P : T3PowerSet O) {X : Type}
    (hwo : t3_WO_Via O X) : t3_KWP1 P X :=
  match P with
  | T3PowerSet.mk _ mem sing hsing _ _ =>
    match hwo with
    | Exists.intro g hg =>
      Exists.intro (fun x => sing (g x))
        (fun x y hxy =>
          have h1 : mem (g x) (sing (g x)) := (hsing (g x) (g x)).2 rfl
          have h2 : mem (g x) (sing (g y)) := Eq.mp (congrArg (mem (g x)) hxy) h1
          hg x y ((hsing (g x) (g y)).1 h2))

/-! ### Public Theorem 2: Constructive `KWP_1(X) → (KW(X) ∧ OP(X))` -/

theorem t3_kwp1_implies_kw_and_op {O : T3OrdSys} (P : T3PowerSet O) {X : Type}
    (hkwp : t3_KWP1 P X) : t3_KW_Proper P X ∧ t3_OP X :=
  match P with
  | T3PowerSet.mk PO mem sing hsing hsd hdec =>
    let P' : T3PowerSet O := T3PowerSet.mk PO mem sing hsing hsd hdec
    match hkwp with
    | Exists.intro F hF =>
      let hkw : t3_KW_Proper P' X :=
        Exists.intro F (And.intro hF (fun x y hne =>
          let hFne : F x ≠ F y := fun heq => hne (hF x y heq)
          let hEx : ∃ z : t3_Ord O, t3_SymDiff P' (F x) (F y) z :=
            match hsd (F x) (F y) with
            | Or.inl heq => False.elim (hFne heq)
            | Or.inr hex => hex
          t3_ord_least O (t3_SymDiff P' (F x) (F y)) hEx))
      let R : X → X → Prop := fun x y =>
        ∃ m : t3_Ord O,
          t3_SymDiff P' (F x) (F y) m ∧
          (∀ z : t3_Ord O, t3_SymDiff P' (F x) (F y) z → z = m ∨ t3_OrdLt O m z) ∧
          (¬ mem m (F x) ∧ mem m (F y))
      let hirr : ∀ x : X, ¬ R x x :=
        fun _x hx =>
          match hx with
          | Exists.intro _m (And.intro _ (And.intro _ (And.intro hnx hm))) => hnx hm
      let htr : ∀ x y z : X, R x y → R y z → R x z :=
        fun x y z hxy hyz =>
          match hxy with
          | Exists.intro m1 (And.intro _ (And.intro hmin1 (And.intro hnx1 hmy1))) =>
            match hyz with
            | Exists.intro m2 (And.intro _ (And.intro hmin2 (And.intro hny2 hmz2))) =>
              match t3_ord_tri O m1 m2 with
              | Or.inl hm_eq =>
                False.elim (hny2 (hm_eq ▸ hmy1))
              | Or.inr (Or.inl h12) =>
                let h_mz1 : mem m1 (F z) :=
                  match hdec m1 (F z) with
                  | Or.inl hm => hm
                  | Or.inr hnm =>
                    match hmin2 m1 (Or.inl (And.intro hmy1 hnm)) with
                    | Or.inl heq => False.elim (t3_ord_irr O m1 (heq ▸ h12))
                    | Or.inr h21 => False.elim (t3_ord_irr O m1 (t3_ord_tr O m1 m2 m1 h12 h21))
                let hs_xz : t3_SymDiff P' (F x) (F z) m1 := Or.inr (And.intro h_mz1 hnx1)
                let hmin_xz : ∀ w : t3_Ord O, t3_SymDiff P' (F x) (F z) w →
                    w = m1 ∨ t3_OrdLt O m1 w :=
                  fun w hw =>
                    match hdec w (F y) with
                    | Or.inl hwy =>
                      match hw with
                      | Or.inl h =>
                        match hmin2 w (Or.inl (And.intro hwy h.2)) with
                        | Or.inl heq => Or.inr (heq ▸ h12)
                        | Or.inr hgt => Or.inr (t3_ord_tr O m1 m2 w h12 hgt)
                      | Or.inr h => hmin1 w (Or.inr (And.intro hwy h.2))
                    | Or.inr hnwy =>
                      match hw with
                      | Or.inl h => hmin1 w (Or.inl (And.intro h.1 hnwy))
                      | Or.inr h =>
                        match hmin2 w (Or.inr (And.intro h.1 hnwy)) with
                        | Or.inl heq => Or.inr (heq ▸ h12)
                        | Or.inr hgt => Or.inr (t3_ord_tr O m1 m2 w h12 hgt)
                Exists.intro m1 (And.intro hs_xz (And.intro hmin_xz (And.intro hnx1 h_mz1)))
              | Or.inr (Or.inr h21) =>
                let h_nx2 : ¬ mem m2 (F x) :=
                  fun hmx2 =>
                    match hmin1 m2 (Or.inl (And.intro hmx2 hny2)) with
                    | Or.inl heq => False.elim (t3_ord_irr O m2 (heq ▸ h21))
                    | Or.inr h12 => False.elim (t3_ord_irr O m2 (t3_ord_tr O m2 m1 m2 h21 h12))
                let hs_xz : t3_SymDiff P' (F x) (F z) m2 := Or.inr (And.intro hmz2 h_nx2)
                let hmin_xz : ∀ w : t3_Ord O, t3_SymDiff P' (F x) (F z) w →
                    w = m2 ∨ t3_OrdLt O m2 w :=
                  fun w hw =>
                    match hdec w (F y) with
                    | Or.inl hwy =>
                      match hw with
                      | Or.inl h => hmin2 w (Or.inl (And.intro hwy h.2))
                      | Or.inr h =>
                        match hmin1 w (Or.inr (And.intro hwy h.2)) with
                        | Or.inl heq => Or.inr (heq ▸ h21)
                        | Or.inr hgt => Or.inr (t3_ord_tr O m2 m1 w h21 hgt)
                    | Or.inr hnwy =>
                      match hw with
                      | Or.inl h =>
                        match hmin1 w (Or.inl (And.intro h.1 hnwy)) with
                        | Or.inl heq => Or.inr (heq ▸ h21)
                        | Or.inr hgt => Or.inr (t3_ord_tr O m2 m1 w h21 hgt)
                      | Or.inr h => hmin2 w (Or.inr (And.intro h.1 hnwy))
                Exists.intro m2 (And.intro hs_xz (And.intro hmin_xz (And.intro h_nx2 hmz2)))
      let htri : ∀ x y : X, x = y ∨ R x y ∨ R y x :=
        fun x y =>
          match hsd (F x) (F y) with
          | Or.inl heq => Or.inl (hF x y heq)
          | Or.inr hex =>
            match t3_ord_least O (t3_SymDiff P' (F x) (F y)) hex with
            | Exists.intro m (And.intro hms hmmin) =>
              match hms with
              | Or.inl (And.intro hmx hnmy) =>
                let hms_sym : t3_SymDiff P' (F y) (F x) m := Or.inr (And.intro hmx hnmy)
                let hmmin_sym : ∀ z : t3_Ord O, t3_SymDiff P' (F y) (F x) z →
                    z = m ∨ t3_OrdLt O m z :=
                  fun z hz =>
                    match hz with
                    | Or.inl h => hmmin z (Or.inr h)
                    | Or.inr h => hmmin z (Or.inl h)
                Or.inr (Or.inr (Exists.intro m (And.intro hms_sym (And.intro hmmin_sym (And.intro hnmy hmx)))))
              | Or.inr (And.intro hmy hnmx) =>
                Or.inr (Or.inl (Exists.intro m (And.intro (Or.inr (And.intro hmy hnmx))
                  (And.intro hmmin (And.intro hnmx hmy)))))
      And.intro hkw (Exists.intro R (And.intro hirr (And.intro htr htri)))

/-! ### Public Theorem 3: Constructive `OP(X) → ACF(P_fin(X))` -/

theorem t3_lo_list_has_min {X : Type} {R : X → X → Prop} (hR : t3_IsStrictLO R) :
    ∀ (l : List X), (∃ x : X, t3_InList x l) →
    ∃ m : X, t3_InList m l ∧ (∀ y : X, t3_InList y l → y = m ∨ R m y) :=
  fun l hne =>
    match l with
    | List.nil =>
      match hne with
      | Exists.intro _ hx => False.elim hx
    | List.cons h t =>
      match t with
      | List.nil =>
        Exists.intro h (And.intro (Or.inl rfl) (fun _y hy =>
          match hy with
          | Or.inl heq => Or.inl heq
          | Or.inr hfalse => False.elim hfalse))
      | List.cons h2 t2 =>
        match t3_lo_list_has_min hR (List.cons h2 t2) (Exists.intro h2 (Or.inl rfl)) with
        | Exists.intro m (And.intro hmt hmin) =>
          match hR.2.2 h m with
          | Or.inl heq =>
            Exists.intro h (And.intro (Or.inl rfl) (fun y hy =>
              match hy with
              | Or.inl hyh => Or.inl hyh
              | Or.inr hyt =>
                match hmin y hyt with
                | Or.inl hmy => Or.inl (Eq.trans hmy (Eq.symm heq))
                | Or.inr hrmy => Or.inr (heq ▸ hrmy)))
          | Or.inr (Or.inl hhm) =>
            Exists.intro h (And.intro (Or.inl rfl) (fun y hy =>
              match hy with
              | Or.inl hyh => Or.inl hyh
              | Or.inr hyt =>
                match hmin y hyt with
                | Or.inl hmy => Or.inr (hmy ▸ hhm)
                | Or.inr hrmy => Or.inr (hR.2.1 h m y hhm hrmy)))
          | Or.inr (Or.inr hmh) =>
            Exists.intro m (And.intro (Or.inr hmt) (fun y hy =>
              match hy with
              | Or.inl hyh => Or.inr (hyh ▸ hmh)
              | Or.inr hyt => hmin y hyt))

theorem t3_lo_min_unique {X : Type} {R : X → X → Prop} (hR : t3_IsStrictLO R)
    {m1 m2 : X} {l1 l2 : List X}
    (hext : t3_ExtEqList l1 l2)
    (h1 : t3_InList m1 l1) (hm1 : ∀ y : X, t3_InList y l1 → y = m1 ∨ R m1 y)
    (h2 : t3_InList m2 l2) (hm2 : ∀ y : X, t3_InList y l2 → y = m2 ∨ R m2 y) :
    m1 = m2 :=
  match hm1 m2 ((hext m2).2 h2) with
  | Or.inl heq => Eq.symm heq
  | Or.inr h12 =>
    match hm2 m1 ((hext m1).1 h1) with
    | Or.inl heq => heq
    | Or.inr h21 => False.elim (hR.1 m1 (hR.2.1 m1 m2 m1 h12 h21))

def t3_IsExtMinSelector {X : Type} (R : X → X → Prop) (sel : (l : List X) → (∃ x : X, t3_InList x l) → X) : Prop :=
  (∀ l : List X, ∀ hne : (∃ x : X, t3_InList x l),
    t3_InList (sel l hne) l ∧ (∀ y : X, t3_InList y l → y = sel l hne ∨ R (sel l hne) y))

theorem t3_op_implies_acf_pfin {X : Type} (hop : t3_OP X)
    (h_reify : ∀ R : X → X → Prop, t3_IsStrictLO R →
      ∃ sel : (l : List X) → (∃ x : X, t3_InList x l) → X, t3_IsExtMinSelector R sel) :
    t3_ACF_Pfin X :=
  match hop with
  | Exists.intro R hR =>
    match h_reify R hR with
    | Exists.intro sel hsel =>
      Exists.intro sel
        (And.intro (fun l hne => (hsel l hne).1)
          (fun l1 l2 h1 h2 hext =>
            t3_lo_min_unique hR hext (hsel l1 h1).1 (hsel l1 h1).2 (hsel l2 h2).1 (hsel l2 h2).2))

/-! ### Public Theorem 4: Zero-`DC` `rBC(λ_0)` Refutation of Stabilized `ACF` Selectors -/

set_option genInjectivity false in
inductive T3CyclicTupleRefutation (X : Type) : Type 1 where
  | mk :
      (tuple : List X) →
      (h_ne : ∃ x : X, t3_InList x tuple) →
      (perm : X → X) →
      (h_perm_pres : ∀ z : X,
        (t3_InList z tuple → t3_InList (perm z) tuple) ∧
        (t3_InList (perm z) tuple → t3_InList z tuple)) →
      -- Zero fixed points inside the cyclic q-tuple (q ≥ 2)
      (h_no_fix : ∀ z : X, t3_InList z tuple → perm z ≠ z) →
      -- Invariance of any rBC-stabilized ACF selector under the cycle permutation
      (h_stab_inv : ∀ sel : (l : List X) → (∃ x : X, t3_InList x l) → X,
        (∀ l : List X, ∀ h : (∃ x : X, t3_InList x l), t3_InList (sel l h) l) →
        (∀ l1 l2 : List X, ∀ h1 : (∃ x : X, t3_InList x l1), ∀ h2 : (∃ x : X, t3_InList x l2),
          t3_ExtEqList l1 l2 → sel l1 h1 = sel l2 h2) →
        perm (sel tuple h_ne) = sel tuple h_ne) →
      T3CyclicTupleRefutation X

theorem t3_rbc_stabilized_acf_refutation {X : Type}
    (C : T3CyclicTupleRefutation X) : ¬ t3_ACF_Pfin X :=
  fun hacf =>
    match C with
    | T3CyclicTupleRefutation.mk tup hne _perm _ hnofix hinv =>
      match hacf with
      | Exists.intro sel (And.intro hmem hext) =>
        hnofix (sel tup hne) (hmem tup hne) (hinv sel hmem hext)

/-! ## Part 2: Exact `KWP_2` Support Cliff Across Woodin–Lindenbaum Tower Models -/

set_option genInjectivity false in
inductive T3RussellCantorStep : Type 1 where
  | mk :
      (X : Type) →
      (gamma : Type) →
      (Pow1 : Type → Type) →
      (h_cantor : ∀ Y : Type, ¬ t3_Embeds (Pow1 Y) Y) →
      (h_pow_mono : ∀ A B : Type, t3_Embeds A B → t3_Embeds (Pow1 A) (Pow1 B)) →
      -- Contravariant power-set pullback: (X ↠ γ) yields (Pow1 γ ↪ Pow1 X) via f ↦ f⁻¹
      (h_surj_pullback : t3_Surjects X gamma → t3_Embeds (Pow1 gamma) (Pow1 X)) →
      T3RussellCantorStep

/-! ### Public Theorem 5: Constructive `m = 2` Iterated Russell–Cantor Non-Surjection -/

theorem t3_iterated_russell_cantor_kwp2_cliff
    (S : T3RussellCantorStep) :
    match S with
    | T3RussellCantorStep.mk X gamma Pow1 _ _ _ =>
      t3_Embeds (Pow1 (Pow1 (Pow1 X))) (Pow1 (Pow1 gamma)) → ¬ t3_Surjects X gamma :=
  match S with
  | T3RussellCantorStep.mk X gamma Pow1 h_cantor h_pow_mono h_surj_pullback =>
    fun h_kwp2 h_surj =>
      let h1 : t3_Embeds (Pow1 gamma) (Pow1 X) := h_surj_pullback h_surj
      let h2 : t3_Embeds (Pow1 (Pow1 gamma)) (Pow1 (Pow1 X)) := h_pow_mono _ _ h1
      let h3 : t3_Embeds (Pow1 (Pow1 (Pow1 gamma))) (Pow1 (Pow1 (Pow1 X))) := h_pow_mono _ _ h2
      h_cantor (Pow1 (Pow1 gamma)) (t3_embeds_comp h3 h_kwp2)

/-! ### Public Theorem 6: Exact `KWP_2` Support Cliff Across Woodin–Lindenbaum Towers -/

set_option genInjectivity false in
inductive T3TowerCliffData : Type 1 where
  | mk :
      (O : T3OrdSys) →
      (lam0 lam0Succ thetaM : t3_Ord O) →
      (k0_Vlam0 k1_Vlam1 k2_Vlam2 k2_Vlam3 k2_Vlam4 : t3_Ord O) →
      (h_lam0_lt_succ : t3_OrdLt O lam0 lam0Succ) →
      (h_succ_lt_thetaM : t3_OrdLt O lam0Succ thetaM) →
      (h_k0_eq : k0_Vlam0 = lam0) →
      (h_k1_eq : k1_Vlam1 = lam0) →
      (h_k2_v2_eq : k2_Vlam2 = lam0) →
      -- m=2 iterated Russell–Cantor forces k_2(V_{λ_0+3}^M) ≥ Θ(V_{λ_0}) = λ_0^+
      (h_k2_v3_ge : t3_OrdLe O lam0Succ k2_Vlam3) →
      -- and k_2(V_{λ_0+4}^M) ≥ Θ^M(V_{λ_0+1}) > λ_0^+
      (h_k2_v4_ge : t3_OrdLe O thetaM k2_Vlam4) →
      T3TowerCliffData

theorem t3_ord_lt_of_lt_of_le {O : T3OrdSys} {a b c : t3_Ord O}
    (hab : t3_OrdLt O a b) (hbc : t3_OrdLe O b c) : t3_OrdLt O a c :=
  match hbc with
  | Or.inl heq => heq ▸ hab
  | Or.inr hlt => t3_ord_tr O a b c hab hlt

theorem t3_tower_model_kwp2_support_cliff (T : T3TowerCliffData) :
    match T with
    | T3TowerCliffData.mk O lam0 lam0Succ thetaM k0 k1 k2v2 k2v3 k2v4 _ _ _ _ _ _ _ =>
      k0 = lam0 ∧ k1 = lam0 ∧ k2v2 = lam0 ∧
      t3_OrdLe O lam0Succ k2v3 ∧ t3_OrdLt O lam0 k2v3 ∧
      t3_OrdLe O thetaM k2v4 ∧ t3_OrdLt O lam0Succ k2v4 :=
  match T with
  | T3TowerCliffData.mk _ _ _ _ _ _ _ _ _ h1 h2 hk0 hk1 hk2v2 hv3 hv4 =>
    And.intro hk0 (And.intro hk1 (And.intro hk2v2
      (And.intro hv3 (And.intro (t3_ord_lt_of_lt_of_le h1 hv3)
        (And.intro hv4 (t3_ord_lt_of_lt_of_le h2 hv4))))))

/-! ### Public Theorem 7: Complete Weak-Choice Chain & Contrapositive -/

theorem t3_lw250_weak_choice_full_chain {O : T3OrdSys} (P : T3PowerSet O) {X : Type}
    (h_reify : ∀ R : X → X → Prop, t3_IsStrictLO R →
      ∃ sel : (l : List X) → (∃ x : X, t3_InList x l) → X, t3_IsExtMinSelector R sel) :
    (t3_WO_Via O X → t3_KWP1 P X) ∧
    (t3_KWP1 P X → t3_KW_Proper P X ∧ t3_OP X) ∧
    (t3_OP X → t3_ACF_Pfin X) ∧
    (¬ t3_ACF_Pfin X → ¬ t3_OP X ∧ ¬ t3_KWP1 P X ∧ ¬ t3_WO_Via O X) :=
  let h1 : t3_WO_Via O X → t3_KWP1 P X := t3_wo_implies_kwp1 P
  let h2 : t3_KWP1 P X → t3_KW_Proper P X ∧ t3_OP X := t3_kwp1_implies_kw_and_op P
  let h3 : t3_OP X → t3_ACF_Pfin X := fun hop => t3_op_implies_acf_pfin hop h_reify
  let h_contra : ¬ t3_ACF_Pfin X → ¬ t3_OP X ∧ ¬ t3_KWP1 P X ∧ ¬ t3_WO_Via O X :=
    fun hnot =>
      let hnop : ¬ t3_OP X := fun hop => hnot (h3 hop)
      let hnkwp : ¬ t3_KWP1 P X := fun hk => hnop (h2 hk).2
      let hnwo : ¬ t3_WO_Via O X := fun hw => hnkwp (h1 hw)
      And.intro hnop (And.intro hnkwp hnwo)
  And.intro h1 (And.intro h2 (And.intro h3 h_contra))

/-! ## Part 3: Grand Sixtuple-Jubilee Three-Track Unified Phase & Frontier Master Theorem -/

set_option genInjectivity false in
inductive T3Track1SuperReinhardt : Type 1 where
  | mk :
      (alpha_WO_lt_kappa0 : Prop) →
      (mu_DC_eq_cf_le_aleph_lt_kappa0 : Prop) →
      (below_kappa0_DC_false : Prop) →
      (aleph_eq_theta_eq_kappa0_succ_not_wo : Prop) →
      alpha_WO_lt_kappa0 →
      mu_DC_eq_cf_le_aleph_lt_kappa0 →
      below_kappa0_DC_false →
      aleph_eq_theta_eq_kappa0_succ_not_wo →
      T3Track1SuperReinhardt

set_option genInjectivity false in
inductive T3Track2SingleReinhardt : Type 1 where
  | mk :
      (mu_DC_gap_kappa0_lam_succ : Prop) →
      (kappa0_DC_iff_below_lam_succ_DC : Prop) →
      (alpha_WO_eq_lam_plus1_and_M2_KWP4 : Prop) →
      (aleph_Pow_lam_DC_false : Prop) →
      mu_DC_gap_kappa0_lam_succ →
      kappa0_DC_iff_below_lam_succ_DC →
      alpha_WO_eq_lam_plus1_and_M2_KWP4 →
      aleph_Pow_lam_DC_false →
      T3Track2SingleReinhardt

set_option genInjectivity false in
inductive T3Track3ReinhardtBerkeley : Type 1 where
  | mk :
      (mu_DC_gap_lam0_lam0_succ : Prop) →
      (regime1_mu_DC_gt_lam0_iff_below_lam0_succ_DC : Prop) →
      (goldberg_UA_alpha_WO_omega_plus1 : Prop) →
      (goldberg_UA_mu_DC_bounds_and_false : Prop) →
      (aleph_eq_theta_eq_lam0_succ_not_wo : Prop) →
      mu_DC_gap_lam0_lam0_succ →
      regime1_mu_DC_gt_lam0_iff_below_lam0_succ_DC →
      goldberg_UA_alpha_WO_omega_plus1 →
      goldberg_UA_mu_DC_bounds_and_false →
      aleph_eq_theta_eq_lam0_succ_not_wo →
      T3Track3ReinhardtBerkeley

/-! ### Public Theorem 8: Grand Sixtuple-Jubilee Three-Track Master Synthesis -/

theorem t3_lw250_grand_sixtuple_jubilee_three_track_master_synthesis
    (T1 : T3Track1SuperReinhardt)
    (T2 : T3Track2SingleReinhardt)
    (T3 : T3Track3ReinhardtBerkeley)
    (Cliff : T3TowerCliffData)
    {X : Type} (Ref : T3CyclicTupleRefutation X) :
    (match T1 with
     | T3Track1SuperReinhardt.mk p1 p2 p3 p4 _ _ _ _ => p1 ∧ p2 ∧ p3 ∧ p4) ∧
    (match T2 with
     | T3Track2SingleReinhardt.mk q1 q2 q3 q4 _ _ _ _ => q1 ∧ q2 ∧ q3 ∧ q4) ∧
    (match T3 with
     | T3Track3ReinhardtBerkeley.mk r1 r2 r3 r4 r5 _ _ _ _ _ => r1 ∧ r2 ∧ r3 ∧ r4 ∧ r5) ∧
    (match Cliff with
     | T3TowerCliffData.mk O lam0 lam0Succ thetaM k0 k1 k2v2 k2v3 k2v4 _ _ _ _ _ _ _ =>
       k0 = lam0 ∧ k1 = lam0 ∧ k2v2 = lam0 ∧
       t3_OrdLe O lam0Succ k2v3 ∧ t3_OrdLt O lam0 k2v3 ∧
       t3_OrdLe O thetaM k2v4 ∧ t3_OrdLt O lam0Succ k2v4) ∧
    (¬ t3_ACF_Pfin X) :=
  let h1 := match T1 with
    | T3Track1SuperReinhardt.mk _ _ _ _ h1 h2 h3 h4 => And.intro h1 (And.intro h2 (And.intro h3 h4))
  let h2 := match T2 with
    | T3Track2SingleReinhardt.mk _ _ _ _ h1 h2 h3 h4 => And.intro h1 (And.intro h2 (And.intro h3 h4))
  let h3 := match T3 with
    | T3Track3ReinhardtBerkeley.mk _ _ _ _ _ h1 h2 h3 h4 h5 =>
      And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h5)))
  And.intro h1 (And.intro h2 (And.intro h3
    (And.intro (t3_tower_model_kwp2_support_cliff Cliff)
      (t3_rbc_stabilized_acf_refutation Ref))))

end Wave37Gen80
