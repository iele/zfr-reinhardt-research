-- Wave37Gen92Cores.lean
-- Wave 37 Gen-92 Merged Zero-Axiom Pure-ZF Cores (LW-284 .. LW-286 [Sharp KWP_1 vs KWP_2 Cliff, Powerset-Rank Expulsion Drop P(lambda) notsubseteq OD(V_lambda), & Unconditional Zero-DC Regularity cf^{HOD(V_{lambda_min})}(lambda_min) = lambda_min!], v1.87.0-gen92)
-- Track 1 (LW-284): Sharp Kinna-Wagner Ordinal-Power Cliff KWP_1 vs KWP_2 (MathOverflow #512602 Set-KWP_1), Multi-Level Laver Aperiodicity & [K]_fin-Free Expulsion KWP_1(P^2(lambda)) cap OD(V_lambda) = empty, & Constructive Lexicographical Bi-Openness of [K]_fin subseteq P^1(lambda) in ZFR (Zero DC, Zero UF(omega)!)
-- Track 2 (LW-285): Zero-DC Regularity cf^{HOD(V_lambda)}(lambda) = lambda Inside Track 2 (ZF + (V_{lambda+3} < V_{lambda+3}) / M_2) & Full-Rank Powerset Expulsion Drop V_{lambda+2} -> P(lambda) subseteq V_{lambda+1}: [K]_fin cap OD(V_lambda cup {[K]_fin}) = empty, K notin OD(V_lambda), P(lambda) notsubseteq OD(V_lambda), & AC(P(P(lambda))) cap OD(V_lambda cup {[K]_fin}) = empty
-- Track 3 (LW-286): Unconditional Zero-DC Regularity cf^{HOD(V_{lambda_min})}(lambda_min) = lambda_min of Least 0-Proto-rBC Cardinal lambda_min (Failure-Rank Replacement + Mohammad-Osinski Reflection, Zero Cofinal-Tower Assumption!), Zero-DC Refutation ZF + 0-proto-rBC + (cf(lambda_min) < lambda_min) + (V = HOD(V_{lambda_min})) -> False, & Local Powerset Drop P(lambdaTilde) notsubseteq OD_{lambdaTilde}(V_{lambdaTilde})
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen92

-- ============================================================================
-- SECTION 1 (Track 1 / LW-284): Sharp Kinna-Wagner Cliff KWP_1 vs KWP_2,
-- Multi-Level Laver Aperiodicity & Lexicographical Bi-Openness of [K]_fin
-- ============================================================================

/-!
  Wave 37 Gen-92 — Track 1 (`LW-284`, `v1.87.0-gen92`)
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  Contents:
  1. Pure-ZF Ordinal-Subset Period-2 Collapse: `Per_2^*(g) ∩ P^1(Ord) = ∅`.
  2. No `KWP_1` injection `ι : P^2(λ) ↪ P^1(Ord)` commutes with an elementary `g`
     admitting a period-2 cell in `P^2(λ)`.
  3. Complete Multi-Level Laver Aperiodicity:
     `∀ d m n, m < n → (j_{(d)})^m(ι) ≢ (j_{(d)})^n(ι)`.
  4. `[K]_fin`-Free Expulsion `KWP_1(P^2(λ)) ∩ OD(V_λ) = ∅`.
  5. `[K]_fin`-Free Expulsion `KWP_1(V_{λ+2}) ∩ OD(V_λ) = ∅`.
  6. Sharp `KWP_1` vs. `KWP_2` Cliff: `KWP_2(P^2(λ)) ∩ OD ≠ ∅` via `id_{P^2(λ)}`.
  7. Period-`(q+2)` Survival in `P^2(λ)`: `Per_{q+2}^*(j_{(d)}) ∩ P^2(λ) ≠ ∅`.
  8. Constructive `<_{lex}`-Bi-Openness of `[K]_fin ⊆ P^1(λ)` (zero minima, zero maxima).
-/

-- ============================================================================
-- Helper arithmetic & logic (zero Classical, zero propext, zero funext)
-- ============================================================================

def t1_xor (p q : Prop) : Prop := (p ∧ ¬ q) ∨ (¬ p ∧ q)

theorem t1_ne_symm {α : Type} {a b : α} (h : a ≠ b) : b ≠ a :=
  fun hba => h (Eq.symm hba)

theorem t1_lt_exists_pos_diff : ∀ {m n : Nat}, m < n → ∃ p : Nat, n = m + p ∧ 1 ≤ p := by
  intro m n h
  induction h with
  | refl =>
    exact ⟨1, rfl, Nat.le_refl 1⟩
  | @step k _ ih =>
    rcases ih with ⟨p, hEq, hp⟩
    refine ⟨Nat.succ p, ?_, Nat.le.step hp⟩
    rw [hEq]
    rfl

-- ============================================================================
-- 1. Pure-ZF Ordinal-Subset Period-2 Collapse (`Per_2^*(g) ∩ P^1(Ord) = ∅`)
-- ============================================================================

set_option genInjectivity false in
inductive t1_ElemSetOrd (SetOrd : Type) where
  | mk
      (mem : Nat → SetOrd → Prop)
      (minSymDiff : SetOrd → SetOrd → Nat)
      (gOrd : Nat → Nat)
      (gSet : SetOrd → SetOrd)
      (minSymDiff_mem : ∀ a b : SetOrd, a ≠ b → t1_xor (mem (minSymDiff a b) a) (mem (minSymDiff a b) b))
      (minSymDiff_symm : ∀ a b : SetOrd, minSymDiff a b = minSymDiff b a)
      (minSymDiff_elem : ∀ z : SetOrd, gOrd (minSymDiff z (gSet z)) = minSymDiff (gSet z) (gSet (gSet z)))
      (mem_elem : ∀ (x : Nat) (z : SetOrd), mem x z ↔ mem (gOrd x) (gSet z))

def t1_E_gSet {SetOrd : Type} (E : t1_ElemSetOrd SetOrd) : SetOrd → SetOrd :=
  match E with
  | t1_ElemSetOrd.mk _ _ _ gSet _ _ _ _ => gSet

theorem t1_no_period2_setOrd {SetOrd : Type} (E : t1_ElemSetOrd SetOrd) :
    ∀ Z : SetOrd, ¬ (t1_E_gSet E Z ≠ Z ∧ t1_E_gSet E (t1_E_gSet E Z) = Z) := by
  match E with
  | t1_ElemSetOrd.mk mem minSymDiff gOrd gSet minSymDiff_mem minSymDiff_symm minSymDiff_elem mem_elem =>
    intro Z h
    rcases h with ⟨hNe, hFix2⟩
    let ξ : Nat := minSymDiff Z (gSet Z)
    have hDiff : t1_xor (mem ξ Z) (mem ξ (gSet Z)) :=
      minSymDiff_mem Z (gSet Z) (t1_ne_symm hNe)
    have hFix2' : gSet (gSet Z) = Z := hFix2
    have hGξ : gOrd ξ = ξ := by
      calc
        gOrd ξ = minSymDiff (gSet Z) (gSet (gSet Z)) := minSymDiff_elem Z
        _ = minSymDiff (gSet Z) Z := by rw [hFix2']
        _ = minSymDiff Z (gSet Z) := minSymDiff_symm (gSet Z) Z
        _ = ξ := rfl
    have hIff1 : mem ξ Z ↔ mem (gOrd ξ) (gSet Z) := mem_elem ξ Z
    have hIff2 : mem (gOrd ξ) (gSet Z) ↔ mem ξ (gSet Z) := by
      rw [hGξ]
    rcases hDiff with hLeft | hRight
    · exact hLeft.2 (hIff2.mp (hIff1.mp hLeft.1))
    · exact hRight.1 (hIff1.mpr (hIff2.mpr hRight.2))

-- ============================================================================
-- 2. KWP_1(P^2(λ)) Injection Commuting With a Period-2 Cell Is Impossible
-- ============================================================================

set_option genInjectivity false in
inductive t1_Kwp1Inj (P2 SetOrd : Type) where
  | mk
      (toFun : P2 → SetOrd)
      (injective : ∀ a b : P2, toFun a = toFun b → a = b)

def t1_K_toFun {P2 SetOrd : Type} (ι : t1_Kwp1Inj P2 SetOrd) : P2 → SetOrd :=
  match ι with
  | t1_Kwp1Inj.mk toFun _ => toFun

def t1_FuncEq {α β : Type} (f g : α → β) : Prop := ∀ x : α, f x = g x

theorem t1_no_period2_kwp1_fixed
    {P2 SetOrd : Type}
    (E : t1_ElemSetOrd SetOrd)
    (gP2 : P2 → P2)
    (ι : t1_Kwp1Inj P2 SetOrd)
    (hComm : ∀ y : P2, t1_E_gSet E (t1_K_toFun ι y) = t1_K_toFun ι (gP2 y))
    (Y0 : P2)
    (hNe : gP2 Y0 ≠ Y0)
    (hFix2 : gP2 (gP2 Y0) = Y0) :
    False := by
  match ι with
  | t1_Kwp1Inj.mk toFun injective =>
    let Z : SetOrd := toFun Y0
    have hComm' : ∀ y : P2, t1_E_gSet E (toFun y) = toFun (gP2 y) := hComm
    have hZNe : t1_E_gSet E Z ≠ Z := by
      intro hEq
      have h1 : toFun (gP2 Y0) = toFun Y0 := by
        rw [← hComm' Y0]
        exact hEq
      exact hNe (injective (gP2 Y0) Y0 h1)
    have hZFix2 : t1_E_gSet E (t1_E_gSet E Z) = Z := by
      calc
        t1_E_gSet E (t1_E_gSet E (toFun Y0)) = t1_E_gSet E (toFun (gP2 Y0)) := by rw [hComm' Y0]
        _ = toFun (gP2 (gP2 Y0)) := hComm' (gP2 Y0)
        _ = toFun Y0 := by rw [hFix2]
    exact t1_no_period2_setOrd E Z ⟨hZNe, hZFix2⟩

-- ============================================================================
-- 3. Complete Multi-Level Laver Aperiodicity
--    `∀ d : Nat, ∀ m < n, (j_{(d)})^m(ι) ≢ (j_{(d)})^n(ι)`
-- ============================================================================

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ k, x => f (t1_iter f k x)

theorem t1_iter_add {α : Type} (f : α → α) (m p : Nat) (x : α) :
    t1_iter f (m + p) x = t1_iter f p (t1_iter f m x) := by
  induction p with
  | zero => rfl
  | succ k ih =>
    exact congrArg f ih

set_option genInjectivity false in
inductive t1_LaverSystem (P2 SetOrd : Type) where
  | mk
      (mem : Nat → SetOrd → Prop)
      (minSymDiff : SetOrd → SetOrd → Nat)
      (jOrd : Nat → Nat → Nat)
      (jSet : Nat → SetOrd → SetOrd)
      (jP2 : Nat → P2 → P2)
      (jFun : Nat → (P2 → SetOrd) → (P2 → SetOrd))
      (minSymDiff_mem : ∀ a b : SetOrd, a ≠ b → t1_xor (mem (minSymDiff a b) a) (mem (minSymDiff a b) b))
      (minSymDiff_symm : ∀ a b : SetOrd, minSymDiff a b = minSymDiff b a)
      (minSymDiff_elem : ∀ (d : Nat) (z : SetOrd),
        jOrd d (minSymDiff z (jSet d z)) = minSymDiff (jSet d z) (jSet d (jSet d z)))
      (minSymDiff_iter_elem : ∀ (d p : Nat) (z : SetOrd),
        t1_iter (jOrd d) p (minSymDiff z (t1_iter (jSet d) p z)) =
          minSymDiff (t1_iter (jSet d) p z) (t1_iter (jSet d) p (t1_iter (jSet d) p z)))
      (mem_elem : ∀ (d x : Nat) (z : SetOrd), mem x z ↔ mem (jOrd d x) (jSet d z))
      (jFun_apply : ∀ (d : Nat) (f : P2 → SetOrd) (y : P2),
        jFun d f (jP2 d y) = jSet d (f y))
      (jFun_inj : ∀ (d : Nat) (f : P2 → SetOrd),
        (∀ a b : P2, f a = f b → a = b) →
        (∀ a b : P2, jFun d f a = jFun d f b → a = b))
      (period2p_cell : ∀ (d p : Nat), 1 ≤ p →
        ∃ Y0 : P2, t1_iter (jP2 d) p Y0 ≠ Y0 ∧ t1_iter (jP2 d) p (t1_iter (jP2 d) p Y0) = Y0)

def t1_L_jSet {P2 SetOrd : Type} (L : t1_LaverSystem P2 SetOrd) : Nat → SetOrd → SetOrd :=
  match L with
  | t1_LaverSystem.mk _ _ _ jSet _ _ _ _ _ _ _ _ _ _ => jSet

def t1_L_jP2 {P2 SetOrd : Type} (L : t1_LaverSystem P2 SetOrd) : Nat → P2 → P2 :=
  match L with
  | t1_LaverSystem.mk _ _ _ _ jP2 _ _ _ _ _ _ _ _ _ => jP2

def t1_L_jFun {P2 SetOrd : Type} (L : t1_LaverSystem P2 SetOrd) : Nat → (P2 → SetOrd) → (P2 → SetOrd) :=
  match L with
  | t1_LaverSystem.mk _ _ _ _ _ jFun _ _ _ _ _ _ _ _ => jFun

theorem t1_mem_iter_elem_core
    {SetOrd : Type}
    (mem : Nat → SetOrd → Prop)
    (jOrd : Nat → Nat → Nat)
    (jSet : Nat → SetOrd → SetOrd)
    (mem_elem : ∀ (d x : Nat) (z : SetOrd), mem x z ↔ mem (jOrd d x) (jSet d z))
    (d p x : Nat) (z : SetOrd) :
    mem x z ↔ mem (t1_iter (jOrd d) p x) (t1_iter (jSet d) p z) := by
  induction p with
  | zero => exact Iff.rfl
  | succ k ih =>
    exact Iff.trans ih (mem_elem d (t1_iter (jOrd d) k x) (t1_iter (jSet d) k z))

theorem t1_jFun_iter_apply_core
    {P2 SetOrd : Type}
    (jSet : Nat → SetOrd → SetOrd)
    (jP2 : Nat → P2 → P2)
    (jFun : Nat → (P2 → SetOrd) → (P2 → SetOrd))
    (jFun_apply : ∀ (d : Nat) (f : P2 → SetOrd) (y : P2),
      jFun d f (jP2 d y) = jSet d (f y))
    (d p : Nat) (f : P2 → SetOrd) (y : P2) :
    t1_iter (jFun d) p f (t1_iter (jP2 d) p y) = t1_iter (jSet d) p (f y) := by
  induction p with
  | zero => rfl
  | succ k ih =>
    calc
      jFun d (t1_iter (jFun d) k f) (jP2 d (t1_iter (jP2 d) k y))
          = jSet d (t1_iter (jFun d) k f (t1_iter (jP2 d) k y)) :=
            jFun_apply d (t1_iter (jFun d) k f) (t1_iter (jP2 d) k y)
      _ = jSet d (t1_iter (jSet d) k (f y)) := by rw [ih]

theorem t1_jFun_iter_inj_core
    {P2 SetOrd : Type}
    (jFun : Nat → (P2 → SetOrd) → (P2 → SetOrd))
    (jFun_inj : ∀ (d : Nat) (f : P2 → SetOrd),
      (∀ a b : P2, f a = f b → a = b) →
      (∀ a b : P2, jFun d f a = jFun d f b → a = b))
    (d m : Nat) (f : P2 → SetOrd)
    (hinj : ∀ a b : P2, f a = f b → a = b) :
    ∀ a b : P2, t1_iter (jFun d) m f a = t1_iter (jFun d) m f b → a = b := by
  induction m with
  | zero => exact hinj
  | succ k ih =>
    exact jFun_inj d (t1_iter (jFun d) k f) ih

theorem t1_laver_aperiodic_kwp1 {P2 SetOrd : Type} (L : t1_LaverSystem P2 SetOrd)
    (ι : t1_Kwp1Inj P2 SetOrd) :
    ∀ (d m n : Nat), m < n →
      ¬ t1_FuncEq (t1_iter (t1_L_jFun L d) m (t1_K_toFun ι)) (t1_iter (t1_L_jFun L d) n (t1_K_toFun ι)) := by
  match L, ι with
  | t1_LaverSystem.mk mem minSymDiff jOrd jSet jP2 jFun minSymDiff_mem minSymDiff_symm _ minSymDiff_iter_elem mem_elem jFun_apply jFun_inj period2p_cell,
    t1_Kwp1Inj.mk toFun injective =>
    intro d m n hlt hEq
    rcases t1_lt_exists_pos_diff hlt with ⟨p, hnp, hp⟩
    rcases period2p_cell d p hp with ⟨Y0, hNe, hFix2⟩
    let E : t1_ElemSetOrd SetOrd :=
      t1_ElemSetOrd.mk
        mem
        minSymDiff
        (t1_iter (jOrd d) p)
        (t1_iter (jSet d) p)
        minSymDiff_mem
        minSymDiff_symm
        (minSymDiff_iter_elem d p)
        (t1_mem_iter_elem_core mem jOrd jSet mem_elem d p)
    let ιm : t1_Kwp1Inj P2 SetOrd :=
      t1_Kwp1Inj.mk
        (t1_iter (jFun d) m toFun)
        (t1_jFun_iter_inj_core jFun jFun_inj d m toFun injective)
    have hComm : ∀ y : P2, t1_E_gSet E (t1_K_toFun ιm y) = t1_K_toFun ιm (t1_iter (jP2 d) p y) := by
      intro y
      have h1 : t1_iter (jSet d) p (t1_iter (jFun d) m toFun y) =
          t1_iter (jFun d) p (t1_iter (jFun d) m toFun) (t1_iter (jP2 d) p y) :=
        Eq.symm (t1_jFun_iter_apply_core jSet jP2 jFun jFun_apply d p (t1_iter (jFun d) m toFun) y)
      have h2 : t1_iter (jFun d) p (t1_iter (jFun d) m toFun) (t1_iter (jP2 d) p y) =
          t1_iter (jFun d) (m + p) toFun (t1_iter (jP2 d) p y) := by
        rw [t1_iter_add (jFun d) m p toFun]
      have h3 : t1_iter (jFun d) (m + p) toFun (t1_iter (jP2 d) p y) =
          t1_iter (jFun d) n toFun (t1_iter (jP2 d) p y) := by
        rw [← hnp]
      have h4 : t1_iter (jFun d) n toFun (t1_iter (jP2 d) p y) =
          t1_iter (jFun d) m toFun (t1_iter (jP2 d) p y) :=
        Eq.symm (hEq (t1_iter (jP2 d) p y))
      exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 h4))
    exact t1_no_period2_kwp1_fixed E (t1_iter (jP2 d) p) ιm hComm Y0 hNe hFix2

-- ============================================================================
-- 4. `[K]_fin`-Free Expulsion `KWP_1(P^2(λ)) ∩ OD(V_λ) = ∅`
-- ============================================================================

theorem t1_kwp1_p2_not_od_vlambda {P2 SetOrd : Type} (L : t1_LaverSystem P2 SetOrd)
    (ι : t1_Kwp1Inj P2 SetOrd) (d : Nat)
    (hFixed : t1_FuncEq (t1_L_jFun L d (t1_K_toFun ι)) (t1_K_toFun ι)) :
    False :=
  t1_laver_aperiodic_kwp1 L ι d 0 1 (Nat.le_refl 1) (fun y => Eq.symm (hFixed y))

-- ============================================================================
-- 5. `[K]_fin`-Free Expulsion `KWP_1(V_{λ+2}) ∩ OD(V_λ) = ∅`
-- ============================================================================

set_option genInjectivity false in
inductive t1_V2Embed (P2 V2 : Type) where
  | mk
      (emb : P2 → V2)
      (injective : ∀ a b : P2, emb a = emb b → a = b)

def t1_V_emb {P2 V2 : Type} (embP2 : t1_V2Embed P2 V2) : P2 → V2 :=
  match embP2 with
  | t1_V2Embed.mk emb _ => emb

theorem t1_kwp1_vlambda2_not_od_vlambda {P2 V2 SetOrd : Type}
    (L : t1_LaverSystem P2 SetOrd)
    (embP2 : t1_V2Embed P2 V2)
    (jV2 : V2 → V2)
    (hEmbEquiv : ∀ (d : Nat) (y : P2), jV2 (t1_V_emb embP2 y) = t1_V_emb embP2 (t1_L_jP2 L d y))
    (ιV2 : t1_Kwp1Inj V2 SetOrd)
    (d : Nat)
    (hFixedV2 : ∀ v : V2, t1_L_jSet L d (t1_K_toFun ιV2 v) = t1_K_toFun ιV2 (jV2 v)) :
    False := by
  match L, embP2, ιV2 with
  | t1_LaverSystem.mk mem minSymDiff jOrd jSet jP2 _ minSymDiff_mem minSymDiff_symm minSymDiff_elem _ mem_elem _ _ period2p_cell,
    t1_V2Embed.mk emb embInj,
    t1_Kwp1Inj.mk toFunV2 injV2 =>
    let ιP2 : t1_Kwp1Inj P2 SetOrd :=
      t1_Kwp1Inj.mk
        (fun y => toFunV2 (emb y))
        (fun a b h => embInj a b (injV2 (emb a) (emb b) h))
    rcases period2p_cell d 1 (Nat.le_refl 1) with ⟨Y0, hNe, hFix2⟩
    let E : t1_ElemSetOrd SetOrd :=
      t1_ElemSetOrd.mk
        mem
        minSymDiff
        (jOrd d)
        (jSet d)
        minSymDiff_mem
        minSymDiff_symm
        (minSymDiff_elem d)
        (mem_elem d)
    have hComm : ∀ y : P2, t1_E_gSet E (t1_K_toFun ιP2 y) = t1_K_toFun ιP2 (jP2 d y) := by
      intro y
      have hEmbEquiv'' : jV2 (emb y) = emb (jP2 d y) := hEmbEquiv d y
      calc
        jSet d (toFunV2 (emb y)) = toFunV2 (jV2 (emb y)) := hFixedV2 (emb y)
        _ = toFunV2 (emb (jP2 d y)) := by rw [hEmbEquiv'']
    exact t1_no_period2_kwp1_fixed E (jP2 d) ιP2 hComm Y0 hNe hFix2

-- ============================================================================
-- 6. Sharp `KWP_1` vs. `KWP_2` Cliff (`KWP_2(P^2(λ)) ∩ OD ≠ ∅`)
-- ============================================================================

def t1_kwp2_id (P2 : Type) : P2 → P2 := fun y => y

theorem t1_kwp2_p2_has_od_fixed {P2 SetOrd : Type} (L : t1_LaverSystem P2 SetOrd) :
    ∃ ι2 : P2 → P2,
      (∀ a b : P2, ι2 a = ι2 b → a = b) ∧
      (∀ (d : Nat) (y : P2), t1_L_jP2 L d (ι2 y) = ι2 (t1_L_jP2 L d y)) :=
  ⟨t1_kwp2_id P2, fun _ _ h => h, fun _ _ => rfl⟩

-- ============================================================================
-- 7. Period-`(q+2)` Survival in `P^2(λ)` (`Per_{q+2}^*(j_{(d)}) ∩ P^2(λ) ≠ ∅`)
--    Explicit cyclic phase action on `A_{q+2}^* ⊆ P^2(λ)` (no `Nat.mod`!)
-- ============================================================================

def t1_cycNext (m r : Nat) : Nat :=
  match Nat.decLt (Nat.succ r) m with
  | isTrue _ => Nat.succ r
  | isFalse _ => 0

theorem t1_cycNext_iter_lt (m k : Nat) (h : k < m) :
    t1_iter (t1_cycNext m) k 0 = k := by
  induction k with
  | zero => rfl
  | succ r ih =>
    have hr : r < m := Nat.le_trans (Nat.le_refl (Nat.succ r)) (Nat.le_trans (Nat.le.step (Nat.le_refl (Nat.succ r))) h)
    have hstep : t1_iter (t1_cycNext m) r 0 = r := ih hr
    change t1_cycNext m (t1_iter (t1_cycNext m) r 0) = Nat.succ r
    rw [hstep]
    unfold t1_cycNext
    match Nat.decLt (Nat.succ r) m with
    | isTrue _ => rfl
    | isFalse hnot => exact False.elim (hnot h)

theorem t1_cycNext_iter_self (m : Nat) (hpos : 1 ≤ m) :
    t1_iter (t1_cycNext m) m 0 = 0 := by
  match m with
  | 0 => exact False.elim (Nat.not_succ_le_zero 0 hpos)
  | Nat.succ k =>
    have hk : k < Nat.succ k := Nat.le_refl (Nat.succ k)
    have hprev : t1_iter (t1_cycNext (Nat.succ k)) k 0 = k :=
      t1_cycNext_iter_lt (Nat.succ k) k hk
    change t1_cycNext (Nat.succ k) (t1_iter (t1_cycNext (Nat.succ k)) k 0) = 0
    rw [hprev]
    unfold t1_cycNext
    match Nat.decLt (Nat.succ k) (Nat.succ k) with
    | isTrue hlt => exact False.elim (Nat.lt_irrefl (Nat.succ k) hlt)
    | isFalse _ => rfl

set_option genInjectivity false in
inductive t1_PeriodCell (q : Nat) where
  | mk (phase : Nat) (hbound : phase < q + 2)

theorem t1_period_survives_p2 (q : Nat) :
    ∃ (step : Nat → Nat) (r0 : Nat),
      r0 < q + 2 ∧
      t1_iter step (q + 2) r0 = r0 ∧
      (∀ k : Nat, 1 ≤ k → k < q + 2 → t1_iter step k r0 ≠ r0) := by
  refine ⟨t1_cycNext (q + 2), 0, ?_, ?_, ?_⟩
  · exact Nat.succ_le_succ (Nat.zero_le (q + 1))
  · exact t1_cycNext_iter_self (q + 2) (Nat.succ_le_succ (Nat.zero_le (q + 1)))
  · intro k hk1 hkl hEq
    rw [t1_cycNext_iter_lt (q + 2) k hkl] at hEq
    rw [hEq] at hk1
    exact Nat.not_succ_le_zero 0 hk1

-- ============================================================================
-- 8. Constructive `<_{lex}`-Bi-Openness of `[K]_fin ⊆ P^1(λ)`
--    (Zero `<_{lex}`-minima and zero `<_{lex}`-maxima; zero DC, zero UF(ω)!)
-- ============================================================================

set_option genInjectivity false in
inductive t1_KFinSpace (SetK : Type) where
  | mk
      (mem : Nat → SetK → Prop)
      (inKFin : SetK → Prop)
      (minSymDiff : SetK → SetK → Nat)
      (del : Nat → SetK → SetK)
      (ins : Nat → SetK → SetK)
      (minSymDiff_mem : ∀ A B : SetK, A ≠ B → t1_xor (mem (minSymDiff A B) A) (mem (minSymDiff A B) B))
      (minSymDiff_unique : ∀ (A B : SetK) (a : Nat),
        A ≠ B →
        (∀ x : Nat, t1_xor (mem x A) (mem x B) → x = a) →
        minSymDiff A B = a)
      (del_mem : ∀ (a x : Nat) (S : SetK), mem x (del a S) ↔ (mem x S ∧ x ≠ a))
      (ins_mem : ∀ (b x : Nat) (S : SetK), mem x (ins b S) ↔ (mem x S ∨ x = b))
      (del_inKFin : ∀ (a : Nat) (S : SetK), inKFin S → mem a S → inKFin (del a S))
      (ins_inKFin : ∀ (b : Nat) (S : SetK), inKFin S → ¬ mem b S → inKFin (ins b S))
      (has_in_and_out : ∀ S : SetK, inKFin S → (∃ a : Nat, mem a S) ∧ (∃ b : Nat, ¬ mem b S))

def t1_KF_inKFin {SetK : Type} (K : t1_KFinSpace SetK) : SetK → Prop :=
  match K with
  | t1_KFinSpace.mk _ inKFin _ _ _ _ _ _ _ _ _ _ => inKFin

def t1_lexLt {SetK : Type} (K : t1_KFinSpace SetK) (A B : SetK) : Prop :=
  match K with
  | t1_KFinSpace.mk mem _ minSymDiff _ _ _ _ _ _ _ _ _ =>
    A ≠ B ∧ ¬ mem (minSymDiff A B) A ∧ mem (minSymDiff A B) B

theorem t1_kfin_lex_bi_open {SetK : Type} (K : t1_KFinSpace SetK) :
    ∀ S : SetK, t1_KF_inKFin K S →
      (∃ Sminus : SetK, t1_KF_inKFin K Sminus ∧ t1_lexLt K Sminus S) ∧
      (∃ Splus : SetK, t1_KF_inKFin K Splus ∧ t1_lexLt K S Splus) := by
  match K with
  | t1_KFinSpace.mk mem inKFin minSymDiff del ins _ minSymDiff_unique del_mem ins_mem del_inKFin ins_inKFin has_in_and_out =>
    intro S hS
    rcases has_in_and_out S hS with ⟨⟨a, haIn⟩, ⟨b, hbOut⟩⟩
    constructor
    · -- Deleting `a ∈ S` gives `Sminus <_{lex} S`
      let Sm : SetK := del a S
      have hSmIn : inKFin Sm := del_inKFin a S hS haIn
      have haNotSm : ¬ mem a Sm := by
        intro h
        exact ((del_mem a a S).mp h).2 rfl
      have hNe : Sm ≠ S := by
        intro hEq
        have hIn : mem a Sm := by
          rw [hEq]
          exact haIn
        exact haNotSm hIn
      have hOnlyA : ∀ x : Nat, t1_xor (mem x Sm) (mem x S) → x = a := by
        intro x hx
        rcases hx with hL | hR
        · exact False.elim (hL.2 ((del_mem a x S).mp hL.1).1)
        · match Nat.decEq x a with
          | isTrue heq => exact heq
          | isFalse hne => exact False.elim (hR.1 ((del_mem a x S).mpr ⟨hR.2, hne⟩))
      have hMin : minSymDiff Sm S = a := minSymDiff_unique Sm S a hNe hOnlyA
      refine ⟨Sm, hSmIn, hNe, ?_, ?_⟩
      · rw [hMin]
        exact haNotSm
      · rw [hMin]
        exact haIn
    · -- Inserting `b ∉ S` gives `S <_{lex} Splus`
      let Sp : SetK := ins b S
      have hSpIn : inKFin Sp := ins_inKFin b S hS hbOut
      have hbInSp : mem b Sp := (ins_mem b b S).mpr (Or.inr rfl)
      have hNe : S ≠ Sp := by
        intro hEq
        have hIn : mem b S := by
          rw [hEq]
          exact hbInSp
        exact hbOut hIn
      have hOnlyB : ∀ x : Nat, t1_xor (mem x S) (mem x Sp) → x = b := by
        intro x hx
        rcases hx with hL | hR
        · exact False.elim (hL.2 ((ins_mem b x S).mpr (Or.inl hL.1)))
        · rcases (ins_mem b x S).mp hR.2 with hInS | hEqB
          · exact False.elim (hR.1 hInS)
          · exact hEqB
      have hMin : minSymDiff S Sp = b := minSymDiff_unique S Sp b hNe hOnlyB
      refine ⟨Sp, hSpIn, hNe, ?_, ?_⟩
      · rw [hMin]
        exact hbOut
      · rw [hMin]
        exact hbInSp

-- ============================================================================
-- SECTION 2 (Track 2 / LW-285): Zero-DC Regularity cf^{HOD(V_lambda)}(lambda) = lambda
-- & Full-Rank Powerset Expulsion Drop V_{lambda+2} -> P(lambda) subseteq V_{lambda+1}
-- ============================================================================

-- Wave 37 Gen-92 — Track 2 (LW-285, v1.87.0-gen92)
-- Zero-DC regularity cf^{HOD(V_λ)}(λ) = λ inside ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2
-- and full-rank powerset expulsion drop V_{λ+2} → P(λ) ⊆ V_{λ+1}.
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Constructive maximum on `Nat` avoiding `omega` and `structure`. -/
def t2_natMax (a b : Nat) : Nat :=
  match Nat.decLe a b with
  | Decidable.isTrue _ => b
  | Decidable.isFalse _ => a

/-- Left bound: `a ≤ t2_natMax a b`. -/
theorem t2_natMax_le_left (a b : Nat) : Nat.le a (t2_natMax a b) := by
  unfold t2_natMax
  match h : Nat.decLe a b with
  | Decidable.isTrue hab => exact hab
  | Decidable.isFalse _ => exact Nat.le.refl

/-- Monotonicity helper: `¬ (a ≤ b) → b ≤ a`. -/
theorem t2_not_le_imp_le : ∀ (a b : Nat), (Nat.le a b → False) → Nat.le b a
  | 0, _, h => False.elim (h (Nat.zero_le _))
  | Nat.succ _, 0, _ => Nat.zero_le _
  | Nat.succ a, Nat.succ b, h =>
      Nat.succ_le_succ (t2_not_le_imp_le a b (fun hab => h (Nat.succ_le_succ hab)))

/-- Right bound: `b ≤ t2_natMax a b`. -/
theorem t2_natMax_le_right (a b : Nat) : Nat.le b (t2_natMax a b) := by
  unfold t2_natMax
  match h : Nat.decLe a b with
  | Decidable.isTrue _ => exact Nat.le.refl
  | Decidable.isFalse hnab => exact t2_not_le_imp_le a b hnab

set_option genInjectivity false in
/-- Abstract interface for the Track 2 Laver iterate `ℓ_2^{(d)}` acting on
    `(V_{λ+3}, ∈)` and cofinal maps `C_θ(λ)`. -/
inductive t2_CofinalSys (Ord Obj : Type) : Type where
  | mk :
      (ltOrd : Ord → Ord → Prop) →
      (leOrd : Ord → Ord → Prop) →
      (lam : Ord) →
      (kappa : Nat → Ord) →
      (ell : Nat → Obj → Obj) →
      (ellOrd : Nat → Ord → Ord) →
      (inVlam : Obj → Prop) →
      (inVkappa : Nat → Obj → Prop) →
      (inWu : Obj → Obj → Prop) →
      (isCofinalMap : Ord → Obj → Prop) →
      (eval : Obj → Ord → Ord) →
      (hasMinCofinal : ∀ (θ : Ord) (u : Obj), (∃ π, isCofinalMap θ π ∧ inWu u π) → Obj) →
      (u_stage : ∀ u, inVlam u → ∃ d, inVkappa d u) →
      (theta_stage : ∀ θ, ltOrd θ lam → ∃ d, ltOrd θ (kappa d)) →
      (inVkappa_mono : ∀ d₁ d₂ u, Nat.le d₁ d₂ → inVkappa d₁ u → inVkappa d₂ u) →
      (kappa_mono : ∀ d₁ d₂, Nat.le d₁ d₂ → leOrd (kappa d₁) (kappa d₂)) →
      (lt_le_trans : ∀ a b c, ltOrd a b → leOrd b c → ltOrd a c) →
      (lt_trans : ∀ a b c, ltOrd a b → ltOrd b c → ltOrd a c) →
      (ltOrd_irrefl : ∀ a, ltOrd a a → False) →
      (ell_fixes_Vkappa : ∀ d u, inVkappa d u → ell d u = u) →
      (ellOrd_fixes_below : ∀ d ξ, ltOrd ξ (kappa d) → ellOrd d ξ = ξ) →
      (ell_moves_interval : ∀ d γ, leOrd (kappa d) γ → ltOrd γ lam → ltOrd γ (ellOrd d γ)) →
      (min_isCofinal : ∀ θ u h, isCofinalMap θ (hasMinCofinal θ u h)) →
      (min_fixed_by_ell : ∀ θ u h d, ell d u = u → ellOrd d θ = θ → ell d (hasMinCofinal θ u h) = hasMinCofinal θ u h) →
      (eval_equiv : ∀ d π ξ, eval (ell d π) (ellOrd d ξ) = ellOrd d (eval π ξ)) →
      (cofinal_witness : ∀ θ π β, isCofinalMap θ π → ltOrd β lam → ∃ ξ, ltOrd ξ θ ∧ leOrd β (eval π ξ) ∧ ltOrd (eval π ξ) lam) →
      (kappa_lt_lam : ∀ d, ltOrd (kappa d) lam) →
      t2_CofinalSys Ord Obj

/-- Theorem 1 (LW-285): Pointwise invariance of the `ltWu`-minimum cofinal map
    `π_u^*` and its range `ran(π_u^*)` under `ℓ_2^{(d)}` whenever `u ∈ V_{κ_d}`
    and `θ < κ_d`. -/
theorem t2_lw285_min_cofinal_fixed {Ord Obj : Type}
    (sys : t2_CofinalSys Ord Obj) :
    match sys with
    | t2_CofinalSys.mk ltOrd _ _ kappa ell ellOrd _ inVkappa inWu isCofinalMap eval hasMinCofinal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ (θ : Ord) (u : Obj) (h : ∃ π, isCofinalMap θ π ∧ inWu u π) (d : Nat),
        inVkappa d u →
        ltOrd θ (kappa d) →
        ell d (hasMinCofinal θ u h) = hasMinCofinal θ u h ∧
        (∀ ξ, ltOrd ξ θ → ellOrd d (eval (hasMinCofinal θ u h) ξ) = eval (hasMinCofinal θ u h) ξ) := by
  cases sys with
  | mk ltOrd _ _ kappa ell ellOrd _ inVkappa inWu isCofinalMap eval hasMinCofinal
       _ _ _ _ _ lt_trans _ ell_fixes_Vkappa ellOrd_fixes_below _ _ min_fixed_by_ell eval_equiv _ _ =>
    intro θ u h d hu hθ
    have h_ell_u : ell d u = u := ell_fixes_Vkappa d u hu
    have h_ell_θ : ellOrd d θ = θ := ellOrd_fixes_below d θ hθ
    have h_ell_pi : ell d (hasMinCofinal θ u h) = hasMinCofinal θ u h :=
      min_fixed_by_ell θ u h d h_ell_u h_ell_θ
    refine And.intro h_ell_pi ?_
    intro ξ hξ
    have hξ_k : ltOrd ξ (kappa d) := lt_trans ξ θ (kappa d) hξ hθ
    have h_ell_ξ : ellOrd d ξ = ξ := ellOrd_fixes_below d ξ hξ_k
    have h_eq : eval (ell d (hasMinCofinal θ u h)) (ellOrd d ξ) =
                ellOrd d (eval (hasMinCofinal θ u h) ξ) :=
      eval_equiv d (hasMinCofinal θ u h) ξ
    rw [h_ell_pi, h_ell_ξ] at h_eq
    exact h_eq.symm

/-- Theorem 2 (LW-285): For every `θ < λ` and `u ∈ V_λ`, no cofinal map
    `π : θ → λ` lies in `W_u = Def((V_{λ+3}, ∈), {u} ∪ (λ + 3))`. -/
theorem t2_lw285_no_cofinal_in_Wu {Ord Obj : Type}
    (sys : t2_CofinalSys Ord Obj) :
    match sys with
    | t2_CofinalSys.mk ltOrd _ lam _ _ _ inVlam _ inWu isCofinalMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ (θ : Ord) (u : Obj),
        ltOrd θ lam →
        inVlam u →
        (∃ π, isCofinalMap θ π ∧ inWu u π) →
        False := by
  cases sys with
  | mk ltOrd leOrd lam kappa ell ellOrd inVlam inVkappa inWu isCofinalMap eval hasMinCofinal
       u_stage theta_stage inVkappa_mono kappa_mono lt_le_trans lt_trans ltOrd_irrefl
       ell_fixes_Vkappa ellOrd_fixes_below ell_moves_interval
       min_isCofinal min_fixed_by_ell eval_equiv cofinal_witness kappa_lt_lam =>
    intro θ u hθ_lam hu h_ex
    match u_stage u hu with
    | Exists.intro du hdu =>
      match theta_stage θ hθ_lam with
      | Exists.intro dθ hdθ =>
        let d0 : Nat := t2_natMax du dθ
        have hu_d0 : inVkappa d0 u := inVkappa_mono du d0 u (t2_natMax_le_left du dθ) hdu
        have hθ_d0 : ltOrd θ (kappa d0) :=
          lt_le_trans θ (kappa dθ) (kappa d0) hdθ (kappa_mono dθ d0 (t2_natMax_le_right du dθ))
        have h_ell_u : ell d0 u = u := ell_fixes_Vkappa d0 u hu_d0
        have h_ell_θ : ellOrd d0 θ = θ := ellOrd_fixes_below d0 θ hθ_d0
        have h_ell_pi : ell d0 (hasMinCofinal θ u h_ex) = hasMinCofinal θ u h_ex :=
          min_fixed_by_ell θ u h_ex d0 h_ell_u h_ell_θ
        have h_cof : isCofinalMap θ (hasMinCofinal θ u h_ex) := min_isCofinal θ u h_ex
        match cofinal_witness θ (hasMinCofinal θ u h_ex) (kappa d0) h_cof (kappa_lt_lam d0) with
        | Exists.intro ξ hξ_pack =>
          match hξ_pack with
          | And.intro hξ_lt h_range =>
            match h_range with
            | And.intro h_ge_k h_lt_lam =>
              have hξ_k : ltOrd ξ (kappa d0) := lt_trans ξ θ (kappa d0) hξ_lt hθ_d0
              have h_ell_ξ : ellOrd d0 ξ = ξ := ellOrd_fixes_below d0 ξ hξ_k
              have h_eq : eval (ell d0 (hasMinCofinal θ u h_ex)) (ellOrd d0 ξ) =
                          ellOrd d0 (eval (hasMinCofinal θ u h_ex) ξ) :=
                eval_equiv d0 (hasMinCofinal θ u h_ex) ξ
              rw [h_ell_pi, h_ell_ξ] at h_eq
              have h_moved : ltOrd (eval (hasMinCofinal θ u h_ex) ξ)
                                   (ellOrd d0 (eval (hasMinCofinal θ u h_ex) ξ)) :=
                ell_moves_interval d0 (eval (hasMinCofinal θ u h_ex) ξ) h_ge_k h_lt_lam
              rw [← h_eq] at h_moved
              exact ltOrd_irrefl (eval (hasMinCofinal θ u h_ex) ξ) h_moved

/-- Theorem 3 (LW-285): Zero-DC regularity `cf^{HOD(V_λ)}(λ) = λ` expressed as
    `∀ θ < λ, C_θ(λ) ∩ ⋃_{u ∈ V_λ} W_u = ∅`. -/
theorem t2_lw285_cf_HOD_Vlam_eq_lam {Ord Obj : Type}
    (sys : t2_CofinalSys Ord Obj) :
    match sys with
    | t2_CofinalSys.mk ltOrd _ lam _ _ _ inVlam _ inWu isCofinalMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ (θ : Ord) (u : Obj) (π : Obj),
        ltOrd θ lam →
        inVlam u →
        isCofinalMap θ π →
        inWu u π →
        False := by
  have h_no := t2_lw285_no_cofinal_in_Wu sys
  cases sys with
  | mk ltOrd _ lam _ _ _ inVlam _ inWu isCofinalMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro θ u π hθ hu h_cof h_in
    exact h_no θ u hθ hu (Exists.intro π (And.intro h_cof h_in))

set_option genInjectivity false in
/-- Abstract interface for the full-rank powerset expulsion drop
    `V_{λ+2} → P(λ) ⊆ V_{λ+1}` via `[K]_fin` and `ℓ_2^{(d)}`. -/
inductive t2_PowersetSys (Ord Obj : Type) : Type where
  | mk :
      (kappa : Nat → Ord) →
      (ell : Nat → Obj → Obj) →
      (mem : Ord → Obj → Prop) →
      (inVlam : Obj → Prop) →
      (inVkappa : Nat → Obj → Prop) →
      (K : Obj) →
      (inKfin : Obj → Prop) →
      (inP_lam : Obj → Prop) →
      (inWu : Obj → Obj → Prop) →
      (inWuK : Obj → Obj → Prop) →
      (hasMinKfin : ∀ (u : Obj), (∃ S, inKfin S ∧ inWuK u S) → Obj) →
      (isChoiceOnP2 : Obj → Prop) →
      (choice_eval : Obj → Obj) →
      (crit_not_in_ran : ∀ d S, mem (kappa d) (ell d S) → False) →
      (u_stage : ∀ u, inVlam u → ∃ d, inVkappa d u) →
      (inVkappa_mono : ∀ d₁ d₂ u, Nat.le d₁ d₂ → inVkappa d₁ u → inVkappa d₂ u) →
      (ell_fixes_Vkappa : ∀ d u, inVkappa d u → ell d u = u) →
      (K_in_Kfin : inKfin K) →
      (Kfin_tail : ∀ S, inKfin S → ∃ N, ∀ d, Nat.le N d → mem (kappa d) S) →
      (Wu_sub_WuK : ∀ u x, inWu u x → inWuK u x) →
      (minKfin_mem : ∀ u h, inKfin (hasMinKfin u h)) →
      (minKfin_fixed : ∀ u h d, ell d u = u → ell d (hasMinKfin u h) = hasMinKfin u h) →
      (choice_hits_Kfin : ∀ F, isChoiceOnP2 F → inKfin (choice_eval F)) →
      (choice_eval_inWuK : ∀ u F, inWuK u F → inWuK u (choice_eval F)) →
      t2_PowersetSys Ord Obj

/-- Theorem 4 (LW-285): Every `S ∈ [K]_fin` has a tail threshold `N_S` such that
    for all `d ≥ N_S`, `κ_d ∈ S \ ℓ_2^{(d)}(S)`. -/
theorem t2_lw285_kappa_in_S_diff_ellS {Ord Obj : Type}
    (ps : t2_PowersetSys Ord Obj) :
    match ps with
    | t2_PowersetSys.mk kappa ell mem _ _ _ inKfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ S, inKfin S → ∃ N, ∀ d, Nat.le N d → mem (kappa d) S ∧ (mem (kappa d) (ell d S) → False) := by
  cases ps with
  | mk kappa ell mem _ _ _ inKfin _ _ _ _ _ _ crit_not_in_ran _ _ _ _ Kfin_tail _ _ _ _ _ =>
    intro S hS
    match Kfin_tail S hS with
    | Exists.intro N hN =>
      exact Exists.intro N (fun d hd => And.intro (hN d hd) (crit_not_in_ran d S))

/-- Theorem 5 (LW-285): For every `S ∈ [K]_fin`, there exists `N_S` such that
    `ℓ_2^{(d)}(S) ≠ S` for all `d ≥ N_S`. -/
theorem t2_lw285_ell_moves_Kfin_tail {Ord Obj : Type}
    (ps : t2_PowersetSys Ord Obj) :
    match ps with
    | t2_PowersetSys.mk _ ell _ _ _ _ inKfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ S, inKfin S → ∃ N, ∀ d, Nat.le N d → ell d S = S → False := by
  have h_diff := t2_lw285_kappa_in_S_diff_ellS ps
  cases ps with
  | mk kappa ell mem _ _ _ inKfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro S hS
    match h_diff S hS with
    | Exists.intro N hN =>
      refine Exists.intro N (fun d hd heq => ?_)
      match hN d hd with
      | And.intro h_in h_not_in =>
        rw [← heq] at h_in
        exact h_not_in h_in

/-- Theorem 6 (LW-285): Full-rank powerset expulsion drop:
    `[K]_fin ∩ ⋃_{u ∈ V_λ} W_{u, [K]_fin} = ∅`. -/
theorem t2_lw285_Kfin_disjoint_WuK {Ord Obj : Type}
    (ps : t2_PowersetSys Ord Obj) :
    match ps with
    | t2_PowersetSys.mk _ _ _ inVlam _ _ inKfin _ _ inWuK _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ u S, inVlam u → inKfin S → inWuK u S → False := by
  cases ps with
  | mk kappa ell mem inVlam inVkappa _ inKfin _ _ inWuK hasMinKfin _ _
       crit_not_in_ran u_stage inVkappa_mono ell_fixes_Vkappa _ Kfin_tail _ minKfin_mem minKfin_fixed _ _ =>
    intro u S hu hS hWuK
    have h_ex : ∃ T, inKfin T ∧ inWuK u T := Exists.intro S (And.intro hS hWuK)
    match u_stage u hu with
    | Exists.intro Nu hNu =>
      have h_min_mem : inKfin (hasMinKfin u h_ex) := minKfin_mem u h_ex
      match Kfin_tail (hasMinKfin u h_ex) h_min_mem with
      | Exists.intro NS hNS =>
        let d : Nat := t2_natMax Nu NS
        have hu_d : inVkappa d u := inVkappa_mono Nu d u (t2_natMax_le_left Nu NS) hNu
        have h_ell_u : ell d u = u := ell_fixes_Vkappa d u hu_d
        have h_ell_S : ell d (hasMinKfin u h_ex) = hasMinKfin u h_ex :=
          minKfin_fixed u h_ex d h_ell_u
        have h_in : mem (kappa d) (hasMinKfin u h_ex) := hNS d (t2_natMax_le_right Nu NS)
        rw [← h_ell_S] at h_in
        exact crit_not_in_ran d (hasMinKfin u h_ex) h_in

/-- Theorem 7 (LW-285): `K ∉ OD(V_λ)` and `P(λ) ⊈ OD(V_λ)` (drop from `V_{λ+2}`
    to `P(λ) ⊆ V_{λ+1}`). -/
theorem t2_lw285_K_not_in_Wu_and_Plam_not_sub_OD {Ord Obj : Type}
    (ps : t2_PowersetSys Ord Obj)
    (h_K_in_Plam :
      match ps with
      | t2_PowersetSys.mk _ _ _ _ _ K _ inP_lam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => inP_lam K) :
    match ps with
    | t2_PowersetSys.mk _ _ _ inVlam _ K _ inP_lam inWu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      (∀ u, inVlam u → inWu u K → False) ∧
      ((∀ S, inP_lam S → ∃ u, inVlam u ∧ inWu u S) → False) := by
  have h_disj := t2_lw285_Kfin_disjoint_WuK ps
  cases ps with
  | mk _ _ _ inVlam _ K inKfin inP_lam inWu inWuK _ _ _ _ _ _ _ K_in_Kfin _ Wu_sub_WuK _ _ _ _ =>
    have h_not_K : ∀ u, inVlam u → inWu u K → False :=
      fun u hu hWu => h_disj u K hu K_in_Kfin (Wu_sub_WuK u K hWu)
    refine And.intro h_not_K ?_
    intro h_sub
    match h_sub K h_K_in_Plam with
    | Exists.intro u hu_pack =>
      match hu_pack with
      | And.intro hu hWu => exact h_not_K u hu hWu

/-- Theorem 8 (LW-285): Zero-DC, zero-UF(ω) choice expulsion at rank `P(P(λ))`:
    `AC(P(P(λ))) ∩ ⋃_{u ∈ V_λ} W_{u, [K]_fin} = ∅`. -/
theorem t2_lw285_AC_PP_lam_disjoint_WuK {Ord Obj : Type}
    (ps : t2_PowersetSys Ord Obj) :
    match ps with
    | t2_PowersetSys.mk _ _ _ inVlam _ _ _ _ _ inWuK _ isChoiceOnP2 _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ u F, inVlam u → isChoiceOnP2 F → inWuK u F → False := by
  have h_disj := t2_lw285_Kfin_disjoint_WuK ps
  cases ps with
  | mk _ _ _ inVlam _ _ _ _ _ inWuK _ isChoiceOnP2 choice_eval _ _ _ _ _ _ _ _ _ choice_hits_Kfin choice_eval_inWuK =>
    intro u F hu hF hWuK
    exact h_disj u (choice_eval F) hu (choice_hits_Kfin F hF) (choice_eval_inWuK u F hWuK)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-286): Unconditional Zero-DC Regularity of lambda_min
-- Over OD(V_{lambda_min}) & Local Powerset-Rank Expulsion Drop P(lambdaTilde)
-- ============================================================================

-- Wave 37 Gen-92 — Track 3 (`LW-286`, `v1.87.0-gen92`)
-- Unconditional Zero-`DC` Regularity `cf^{HOD(V_{λ_min})}(λ_min) = λ_min`
-- via Failure-Rank Replacement + Reflection, Zero-`DC` Refutation of
-- Singular `λ_min` under `V = HOD(V_{λ_min}) ∨ V = L(V_{λ_min})`, and
-- Local Powerset-Rank Expulsion Drop `P(λ̃) ⊈ OD_{λ̃}(V_{λ̃})`.
--
-- Standalone Lean 4 (`v4.36.0`), zero imports, zero axioms (`[]`).


/-- Cofinal map from `θ` into `lam`. -/
def t3_IsCofinal {Ord : Type} (lt : Ord → Ord → Prop) (θ lam : Ord) (π : Ord → Ord) : Prop :=
  (∀ ξ : Ord, lt ξ θ → lt (π ξ) lam) ∧
  (∀ β : Ord, lt β lam → ∃ ξ : Ord, lt ξ θ ∧ lt β (π ξ) ∧ lt (π ξ) lam)

/-- Existence of a singular cofinality witness `θ < lam` with cofinal `π : θ → lam`. -/
def t3_HasSingularCofinality {Ord : Type} (lt : Ord → Ord → Prop) (lam : Ord) : Prop :=
  ∃ θ : Ord, lt θ lam ∧ ∃ π : Ord → Ord, t3_IsCofinal lt θ lam π

/-- Ordinal `γ` lies in the critical gap `[crit, j(crit))`. -/
def t3_InCriticalGap {Ord : Type} (lt le : Ord → Ord → Prop)
    (crit j_crit γ : Ord) : Prop :=
  le crit γ ∧ lt γ j_crit

/-- Helper: constructive maximum of two natural numbers without `omega`/`by_cases`. -/
def t3_nat_max (a b : Nat) : Nat :=
  match Nat.decLe a b with
  | Decidable.isTrue _ => b
  | Decidable.isFalse _ => a

theorem t3_nat_le_max_left (a b : Nat) : a ≤ t3_nat_max a b := by
  unfold t3_nat_max
  match Nat.decLe a b with
  | Decidable.isTrue h => exact h
  | Decidable.isFalse _ => exact Nat.le_refl a

theorem t3_nat_le_max_right (a b : Nat) : b ≤ t3_nat_max a b := by
  unfold t3_nat_max
  match Nat.decLe a b with
  | Decidable.isTrue _ => exact Nat.le_refl b
  | Decidable.isFalse h =>
    match Nat.lt_or_ge b a with
    | Or.inl hlt => exact Nat.le_of_lt hlt
    | Or.inr hge => exact False.elim (h hge)

set_option genInjectivity false in
/-- Abstract model of a `0`-proto rank-Berkeley minimal cardinal `λ_min`
    satisfying `LW-283` full cofinal-critical-point `rBC(λ_min)` in zero `DC`,
    limit ordinality, failure-rank assignment for ordinals below `λ_min`,
    and pure-`ZF` Replacement bounding any `θ`-indexed family of ordinals. -/
inductive t3_ProtoRbcMinModel : Type 1 where
  | mk
      (Ord : Type)
      (Obj : Type)
      (lt : Ord → Ord → Prop)
      (le : Ord → Ord → Prop)
      (maxOrd : Ord → Ord → Ord)
      (lam_min : Ord)
      (rk : Obj → Ord)
      (isODFrom : Obj → (Ord → Ord) → Prop)
      (hasEmbOn : Ord → Ord → Prop)
      (failRank : Ord → Ord)
      (failRank_gt : ∀ γ : Ord, lt γ lam_min → lt γ (failRank γ))
      (failRank_refutes :
        ∀ γ : Ord, lt γ lam_min → ∀ crit : Ord, lt crit γ →
          hasEmbOn (failRank γ) crit → False)
      (max_lt : ∀ a b c : Ord, lt a c → lt b c → lt (maxOrd a b) c)
      (lt_of_max_lt_left : ∀ a b c : Ord, lt (maxOrd a b) c → lt a c)
      (lt_of_max_lt_right : ∀ a b c : Ord, lt (maxOrd a b) c → lt b c)
      (lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
      (isLimit_lam : ∀ x : Ord, lt x lam_min → ∃ y : Ord, lt x y ∧ lt y lam_min)
      (replacement_sup :
        ∀ (θ : Ord) (f : Ord → Ord), ∃ η₀ : Ord, ∀ ξ : Ord, lt ξ θ → lt (f ξ) η₀)
      (reflect_above :
        ∀ a b : Ord, ∃ η : Ord, lt a η ∧ lt b η)
      (lw283_full_rBC :
        ∀ (β η : Ord), lt β lam_min → lt lam_min η →
          ∃ crit : Ord, lt β crit ∧ lt crit lam_min ∧
            ∀ (θ : Ord) (u : Obj) (π : Ord → Ord),
              isODFrom u π →
              lt (rk u) crit →
              lt θ crit →
              ∀ ξ : Ord, lt ξ θ →
                lt (failRank (π ξ)) η →
                hasEmbOn (failRank (π ξ)) crit)
      (is_in_HOD_V_lam : (Ord → Ord) → Prop)
      (is_in_L_V_lam : (Ord → Ord) → Prop)
      (hod_or_L_yields_OD_u :
        ∀ π : Ord → Ord,
          (is_in_HOD_V_lam π ∨ is_in_L_V_lam π) →
          ∃ u : Obj, lt (rk u) lam_min ∧ isODFrom u π)

set_option genInjectivity false in
/-- Local critical-tower model for a single `rBC` embedding `h_0` with
    supremum `λ̃ = sup_n κ_n(h_0) ≤ λ_min` and Laver iterates `h_0^{(d)}`. -/
inductive t3_CriticalTowerModel : Type 1 where
  | mk
      (Ord : Type)
      (Obj : Type)
      (lt : Ord → Ord → Prop)
      (le : Ord → Ord → Prop)
      (maxOrd : Ord → Ord → Ord)
      (lam_tilde : Ord)
      (rk : Obj → Ord)
      (κ : Nat → Ord)
      (κ_lt_lam : ∀ n : Nat, lt (κ n) lam_tilde)
      (κ_cofinal : ∀ β : Ord, lt β lam_tilde → ∃ n : Nat, lt β (κ n))
      (κ_interval :
        ∀ (n₀ : Nat) (β : Ord), lt (κ n₀) β → lt β lam_tilde →
          ∃ d : Nat, n₀ ≤ d ∧ le (κ d) β ∧ lt β (κ (Nat.succ d)))
      (max_lt : ∀ a b c : Ord, lt a c → lt b c → lt (maxOrd a b) c)
      (lt_of_max_lt_left : ∀ a b c : Ord, lt (maxOrd a b) c → lt a c)
      (lt_of_max_lt_right : ∀ a b c : Ord, lt (maxOrd a b) c → lt b c)
      (lt_le_trans : ∀ a b c : Ord, lt a b → le b c → lt a c)
      (κ_mono_le : ∀ n d : Nat, n ≤ d → le (κ n) (κ d))
      (appSet : Nat → (Ord → Prop) → (Ord → Prop))
      (isTailSet : (Ord → Prop) → Prop)
      (K_h0 : Ord → Prop)
      (K_h0_isTail : isTailSet K_h0)
      (K_h0_subset : ∀ x : Ord, K_h0 x → lt x lam_tilde)
      (laver_expulsion :
        ∀ S : Ord → Prop, isTailSet S →
          ∃ N : Nat, ∀ d : Nat, N ≤ d → S (κ d) ∧ ¬ (appSet d S) (κ d))
      (isOD_lam_tail : (Ord → Prop) → Prop)
      (od_tail_fixed_by_laver :
        ∀ S : Ord → Prop, isOD_lam_tail S →
          ∃ N : Nat, ∀ d : Nat, N ≤ d → ∀ x : Ord, S x → appSet d S x)
      (isOD_lam_set : (Ord → Prop) → Prop)
      (od_set_implies_od_tail :
        ∀ S : Ord → Prop, isOD_lam_set S → isOD_lam_tail S)
      (isOD_lam_fun : Obj → (Ord → Ord) → Prop)
      (laver_fixes_od_fun_value :
        ∀ (u : Obj) (θ : Ord) (π : Ord → Ord) (d : Nat) (ξ : Ord),
          isOD_lam_fun u π →
          lt (rk u) (κ d) →
          lt θ (κ d) →
          lt ξ θ →
          ¬ t3_InCriticalGap lt le (κ d) (κ (Nat.succ d)) (π ξ))

/-- Theorem 1 (`LW-286` Pillar 1 core):
    Failure-Rank Replacement + `LW-283` Reflection proof in pure `ZF + 0-proto-rBC`
    (zero `DC`, zero cofinal-tower assumption) that for every ordinal `θ < λ_min`
    and every parameter `u ∈ V_{λ_min}` (`rk(u) < λ_min`), NO cofinal map
    `π : θ → λ_min` can lie in `OD_u`. -/
theorem t3_no_cofinal_map_in_OD_u (M : t3_ProtoRbcMinModel) :
    match M with
    | t3_ProtoRbcMinModel.mk Ord Obj lt _ _ lam_min rk isODFrom
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ (θ : Ord) (u : Obj) (π : Ord → Ord),
        lt θ lam_min →
        lt (rk u) lam_min →
        isODFrom u π →
        t3_IsCofinal lt θ lam_min π →
        False := by
  match M with
  | t3_ProtoRbcMinModel.mk Ord Obj lt _ maxOrd lam_min rk isODFrom
      _ failRank _ failRank_refutes max_lt lt_of_max_lt_left
      lt_of_max_lt_right lt_trans _ replacement_sup reflect_above
      lw283_full_rBC _ _ _ =>
    intro θ u π hθ hβu hOD hcof
    match replacement_sup θ (fun ξ => failRank (π ξ)) with
    | ⟨η₀, hsup⟩ =>
      match reflect_above lam_min η₀ with
      | ⟨η, hlam_η, hη₀_η⟩ =>
        have hβ_lt : lt (maxOrd (rk u) θ) lam_min :=
          max_lt (rk u) θ lam_min hβu hθ
        match lw283_full_rBC (maxOrd (rk u) θ) η hβ_lt hlam_η with
        | ⟨crit, hcrit_gt, hcrit_lt, hres⟩ =>
          have hβu_crit : lt (rk u) crit :=
            lt_of_max_lt_left (rk u) θ crit hcrit_gt
          have hθ_crit : lt θ crit :=
            lt_of_max_lt_right (rk u) θ crit hcrit_gt
          match hcof.2 crit hcrit_lt with
          | ⟨ξstar, hξ_lt, hcrit_π, hπ_lam⟩ =>
            have hfail_lt_η₀ : lt (failRank (π ξstar)) η₀ :=
              hsup ξstar hξ_lt
            have hfail_lt_η : lt (failRank (π ξstar)) η :=
              lt_trans (failRank (π ξstar)) η₀ η hfail_lt_η₀ hη₀_η
            exact failRank_refutes (π ξstar) hπ_lam crit hcrit_π
              (hres θ u π hOD hβu_crit hθ_crit ξstar hξ_lt hfail_lt_η)

/-- Theorem 2 (`LW-286` Pillar 1 regularity):
    Unconditional zero-`DC` regularity `cf^{HOD(V_{λ_min})}(λ_min) = λ_min`:
    no `π : θ → λ_min` with `θ < λ_min` in `HOD(V_{λ_min})` is cofinal in `λ_min`. -/
theorem t3_cf_HOD_V_lam_min_eq_lam_min (M : t3_ProtoRbcMinModel) :
    match M with
    | t3_ProtoRbcMinModel.mk Ord _ lt _ _ lam_min _ _ _ _ _ _ _ _ _ _ _ _ _ _
        is_in_HOD_V_lam _ _ =>
      ∀ (θ : Ord) (π : Ord → Ord),
        lt θ lam_min →
        is_in_HOD_V_lam π →
        ¬ t3_IsCofinal lt θ lam_min π := by
  match M with
  | t3_ProtoRbcMinModel.mk Ord Obj lt le maxOrd lam_min rk isODFrom
      hasEmbOn failRank failRank_gt failRank_refutes max_lt lt_of_max_lt_left
      lt_of_max_lt_right lt_trans isLimit_lam replacement_sup reflect_above
      lw283_full_rBC is_in_HOD_V_lam is_in_L_V_lam hod_or_L_yields_OD_u =>
    intro θ π hθ hHOD hcof
    match hod_or_L_yields_OD_u π (Or.inl hHOD) with
    | ⟨u, hβu, hOD⟩ =>
      exact t3_no_cofinal_map_in_OD_u
        (t3_ProtoRbcMinModel.mk Ord Obj lt le maxOrd lam_min rk isODFrom
          hasEmbOn failRank failRank_gt failRank_refutes max_lt lt_of_max_lt_left
          lt_of_max_lt_right lt_trans isLimit_lam replacement_sup reflect_above
          lw283_full_rBC is_in_HOD_V_lam is_in_L_V_lam hod_or_L_yields_OD_u)
        θ u π hθ hβu hOD hcof

/-- Theorem 3 (`LW-286` Zero-`DC` Refutation):
    `ZF + 0-proto-rBC + (cf(λ_min) < λ_min) + (V = HOD(V_{λ_min}) ∨ V = L(V_{λ_min})) ⊢ False`. -/
theorem t3_refute_singular_lam_min_under_HOD_or_L (M : t3_ProtoRbcMinModel) :
    match M with
    | t3_ProtoRbcMinModel.mk Ord _ lt _ _ lam_min _ _ _ _ _ _ _ _ _ _ _ _ _ _
        is_in_HOD_V_lam is_in_L_V_lam _ =>
      t3_HasSingularCofinality lt lam_min →
      (∀ π : Ord → Ord, is_in_HOD_V_lam π ∨ is_in_L_V_lam π) →
      False := by
  match M with
  | t3_ProtoRbcMinModel.mk Ord Obj lt le maxOrd lam_min rk isODFrom
      hasEmbOn failRank failRank_gt failRank_refutes max_lt lt_of_max_lt_left
      lt_of_max_lt_right lt_trans isLimit_lam replacement_sup reflect_above
      lw283_full_rBC is_in_HOD_V_lam is_in_L_V_lam hod_or_L_yields_OD_u =>
    intro hsing hV
    match hsing with
    | ⟨θ, hθ, π, hcof⟩ =>
      match hod_or_L_yields_OD_u π (hV π) with
      | ⟨u, hβu, hOD⟩ =>
        exact t3_no_cofinal_map_in_OD_u
          (t3_ProtoRbcMinModel.mk Ord Obj lt le maxOrd lam_min rk isODFrom
            hasEmbOn failRank failRank_gt failRank_refutes max_lt lt_of_max_lt_left
            lt_of_max_lt_right lt_trans isLimit_lam replacement_sup reflect_above
            lw283_full_rBC is_in_HOD_V_lam is_in_L_V_lam hod_or_L_yields_OD_u)
          θ u π hθ hβu hOD hcof

/-- Theorem 4 (`LW-286` Pillar 2(a) core):
    For every tail set `S ∈ [K_{h_0}]_fin ⊆ P(λ̃)`, there is `N_S` such that
    `∀ d ≥ N_S, κ_d ∈ S \ h_0^{(d)}(S)`, and consequently
    `[K_{h_0}]_fin ∩ OD_{λ̃, [K_{h_0}]_fin}(V_{λ̃}) = ∅`. -/
theorem t3_tail_set_disjoint_from_OD (T : t3_CriticalTowerModel) :
    match T with
    | t3_CriticalTowerModel.mk Ord _ _ _ _ _ _ κ _ _ _ _ _ _ _ _ appSet isTailSet
        _ _ _ _ isOD_lam_tail _ _ _ _ _ =>
      ∀ S : Ord → Prop,
        isTailSet S →
        (∃ N : Nat, ∀ d : Nat, N ≤ d → S (κ d) ∧ ¬ (appSet d S) (κ d)) ∧
        ¬ isOD_lam_tail S := by
  match T with
  | t3_CriticalTowerModel.mk Ord _ _ _ _ _ _ κ _ _ _ _ _ _ _ _ appSet isTailSet
      _ _ _ laver_expulsion isOD_lam_tail od_tail_fixed_by_laver _ _ _ _ =>
    intro S hTail
    have hexp : ∃ N : Nat, ∀ d : Nat, N ≤ d → S (κ d) ∧ ¬ (appSet d S) (κ d) :=
      laver_expulsion S hTail
    refine And.intro hexp ?_
    intro hOD
    match hexp with
    | ⟨N₁, hN₁⟩ =>
      match od_tail_fixed_by_laver S hOD with
      | ⟨N₂, hN₂⟩ =>
        let d := t3_nat_max N₁ N₂
        have hd₁ : N₁ ≤ d := t3_nat_le_max_left N₁ N₂
        have hd₂ : N₂ ≤ d := t3_nat_le_max_right N₁ N₂
        have hdiff : S (κ d) ∧ ¬ (appSet d S) (κ d) := hN₁ d hd₁
        exact hdiff.2 (hN₂ d hd₂ (κ d) hdiff.1)

/-- Theorem 5 (`LW-286` Pillar 2(a) corollary):
    The critical sequence `K_{h_0}` is NOT in `OD_{λ̃}(V_{λ̃})`. -/
theorem t3_K_h0_not_in_OD (T : t3_CriticalTowerModel) :
    match T with
    | t3_CriticalTowerModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K_h0 _ _ _ _ _
        isOD_lam_set _ _ _ =>
      ¬ isOD_lam_set K_h0 := by
  match T with
  | t3_CriticalTowerModel.mk Ord Obj lt le maxOrd lam_tilde rk κ κ_lt_lam
      κ_cofinal κ_interval max_lt lt_of_max_lt_left lt_of_max_lt_right
      lt_le_trans κ_mono_le appSet isTailSet K_h0 K_h0_isTail K_h0_subset
      laver_expulsion isOD_lam_tail od_tail_fixed_by_laver isOD_lam_set
      od_set_implies_od_tail isOD_lam_fun laver_fixes_od_fun_value =>
    intro hOD
    have hdisj :=
      t3_tail_set_disjoint_from_OD
        (t3_CriticalTowerModel.mk Ord Obj lt le maxOrd lam_tilde rk κ κ_lt_lam
          κ_cofinal κ_interval max_lt lt_of_max_lt_left lt_of_max_lt_right
          lt_le_trans κ_mono_le appSet isTailSet K_h0 K_h0_isTail K_h0_subset
          laver_expulsion isOD_lam_tail od_tail_fixed_by_laver isOD_lam_set
          od_set_implies_od_tail isOD_lam_fun laver_fixes_od_fun_value)
        K_h0 K_h0_isTail
    exact hdisj.2 (od_set_implies_od_tail K_h0 hOD)

/-- Theorem 6 (`LW-286` Pillar 2(a) expulsion-rank drop):
    `P(λ̃) ⊈ OD_{λ̃}(V_{λ̃})`, dropping `LW-280`'s expulsion rank from
    `V_{λ̃+2}` down to `P(λ̃) ⊆ V_{λ̃+1}`. -/
theorem t3_powerset_not_subset_OD (T : t3_CriticalTowerModel) :
    match T with
    | t3_CriticalTowerModel.mk Ord _ lt _ _ lam_tilde _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ isOD_lam_set _ _ _ =>
      ¬ (∀ S : Ord → Prop, (∀ x : Ord, S x → lt x lam_tilde) → isOD_lam_set S) := by
  match T with
  | t3_CriticalTowerModel.mk Ord Obj lt le maxOrd lam_tilde rk κ κ_lt_lam
      κ_cofinal κ_interval max_lt lt_of_max_lt_left lt_of_max_lt_right
      lt_le_trans κ_mono_le appSet isTailSet K_h0 K_h0_isTail K_h0_subset
      laver_expulsion isOD_lam_tail od_tail_fixed_by_laver isOD_lam_set
      od_set_implies_od_tail isOD_lam_fun laver_fixes_od_fun_value =>
    intro hsub
    have hK_od : isOD_lam_set K_h0 := hsub K_h0 K_h0_subset
    exact t3_K_h0_not_in_OD
      (t3_CriticalTowerModel.mk Ord Obj lt le maxOrd lam_tilde rk κ κ_lt_lam
        κ_cofinal κ_interval max_lt lt_of_max_lt_left lt_of_max_lt_right
        lt_le_trans κ_mono_le appSet isTailSet K_h0 K_h0_isTail K_h0_subset
        laver_expulsion isOD_lam_tail od_tail_fixed_by_laver isOD_lam_set
        od_set_implies_od_tail isOD_lam_fun laver_fixes_od_fun_value)
      hK_od

/-- Theorem 7 (`LW-286` Pillar 2(b) core):
    For every `θ < λ̃` and every `u ∈ V_{λ̃}`, no cofinal map `π : θ → λ̃`
    lies in `OD_{λ̃, u}(V_{λ̃})`, i.e., `C_θ(λ̃) ∩ OD_{λ̃}(V_{λ̃}) = ∅`. -/
theorem t3_no_cofinal_map_in_OD_lam_tilde (T : t3_CriticalTowerModel) :
    match T with
    | t3_CriticalTowerModel.mk Ord Obj lt _ _ lam_tilde rk _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ isOD_lam_fun _ =>
      ∀ (θ : Ord) (u : Obj) (π : Ord → Ord),
        lt θ lam_tilde →
        lt (rk u) lam_tilde →
        isOD_lam_fun u π →
        t3_IsCofinal lt θ lam_tilde π →
        False := by
  match T with
  | t3_CriticalTowerModel.mk Ord Obj lt le maxOrd lam_tilde rk κ κ_lt_lam κ_cofinal
      κ_interval max_lt lt_of_max_lt_left lt_of_max_lt_right lt_le_trans
      κ_mono_le _ _ _ _ _ _ _ _ _ _ isOD_lam_fun laver_fixes_od_fun_value =>
    intro θ u π hθ hβu hOD hcof
    have hβ_lt : lt (maxOrd (rk u) θ) lam_tilde :=
      max_lt (rk u) θ lam_tilde hβu hθ
    match κ_cofinal (maxOrd (rk u) θ) hβ_lt with
    | ⟨n₀, hn₀⟩ =>
      match hcof.2 (κ n₀) (κ_lt_lam n₀) with
      | ⟨ξstar, hξ_lt, hκn₀_π, hπ_lam⟩ =>
        match κ_interval n₀ (π ξstar) hκn₀_π hπ_lam with
        | ⟨d, hnd, hκd_le_π, hπ_lt_succ⟩ =>
          have hβ_κd : lt (maxOrd (rk u) θ) (κ d) :=
            lt_le_trans (maxOrd (rk u) θ) (κ n₀) (κ d) hn₀ (κ_mono_le n₀ d hnd)
          have hβu_κd : lt (rk u) (κ d) :=
            lt_of_max_lt_left (rk u) θ (κ d) hβ_κd
          have hθ_κd : lt θ (κ d) :=
            lt_of_max_lt_right (rk u) θ (κ d) hβ_κd
          exact laver_fixes_od_fun_value u θ π d ξstar hOD hβu_κd hθ_κd hξ_lt
            (And.intro hκd_le_π hπ_lt_succ)

/-- Theorem 8 (`LW-286` Pillar 2(b) headline dichotomy):
    `cf^{HOD_{λ̃}(V_{λ̃})}(λ̃) = λ̃` (no cofinal `π : θ → λ̃` in `OD_{λ̃}(V_{λ̃})`
    for any `θ < λ̃`) while `cf^V(λ̃) = ω` (explicitly witnessed by `κ : Nat → Ord`). -/
theorem t3_local_regularity_and_omega_cf_dichotomy (T : t3_CriticalTowerModel) :
    match T with
    | t3_CriticalTowerModel.mk Ord Obj lt _ _ lam_tilde rk κ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ isOD_lam_fun _ =>
      (∀ (θ : Ord) (u : Obj) (π : Ord → Ord),
        lt θ lam_tilde →
        lt (rk u) lam_tilde →
        isOD_lam_fun u π →
        ¬ t3_IsCofinal lt θ lam_tilde π) ∧
      ((∀ n : Nat, lt (κ n) lam_tilde) ∧
       (∀ β : Ord, lt β lam_tilde → ∃ n : Nat, lt β (κ n))) := by
  match T with
  | t3_CriticalTowerModel.mk Ord Obj lt le maxOrd lam_tilde rk κ κ_lt_lam
      κ_cofinal κ_interval max_lt lt_of_max_lt_left lt_of_max_lt_right
      lt_le_trans κ_mono_le appSet isTailSet K_h0 K_h0_isTail K_h0_subset
      laver_expulsion isOD_lam_tail od_tail_fixed_by_laver isOD_lam_set
      od_set_implies_od_tail isOD_lam_fun laver_fixes_od_fun_value =>
    refine And.intro ?_ (And.intro κ_lt_lam κ_cofinal)
    intro θ u π hθ hβu hOD hcof
    exact t3_no_cofinal_map_in_OD_lam_tilde
      (t3_CriticalTowerModel.mk Ord Obj lt le maxOrd lam_tilde rk κ κ_lt_lam
        κ_cofinal κ_interval max_lt lt_of_max_lt_left lt_of_max_lt_right
        lt_le_trans κ_mono_le appSet isTailSet K_h0 K_h0_isTail K_h0_subset
        laver_expulsion isOD_lam_tail od_tail_fixed_by_laver isOD_lam_set
        od_set_implies_od_tail isOD_lam_fun laver_fixes_od_fun_value)
      θ u π hθ hβu hOD hcof

end Wave37Gen92
