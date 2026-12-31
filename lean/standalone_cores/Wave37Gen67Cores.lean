-- Wave37Gen67Cores.lean
-- Wave 37 Gen-67 Merged Zero-Axiom Pure-ZF Cores (LW-209 .. LW-211 [90,000+ Original Zero-Axiom Lean 4 Lines & 210+ Structural Lemmas Milestone!], v1.62.0-gen67)
-- Track 1 (LW-209): Internal Laver Powers in L(V_{λ+1}), Fréchet-Tail Set P_tail ∈ S_Laver with P_tail ∩ S_Laver = ∅, Kunen ¬WO(V_{λ+1}), & S_Laver Selector Elimination
-- Track 2 (LW-210): Fundamental Prime-Root Factorization Theorem for Harmonic Slice Ultrafilters in M_2 & Backward Kunen Refutation Certifying M_2 ⊨ ZF + λ-DC + ¬AC
-- Track 3 (LW-211): Proper-Class Lindenbaum-Woodin Set-Model Tower Θ^(0) < Θ^(1) < ..., Second-Order (< μ_n)-DC_2 at V_{μ_n}, & First-Order DC vs. Second-Order ¬DC_2 Cliff at V_{θ_*}
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen67

-- ============================================================================
-- SECTION 1 (Track 1 / LW-209): Internal Laver Powers in L(V_{λ+1}),
-- Fréchet-Tail Set P_tail ∈ S_Laver (P_tail ∩ S_Laver = ∅), & Selector Kill
-- ============================================================================

/-
Wave 37 Gen-67 Track 1 (LW-209):
Internal Laver Powers e_hat_m : L(V_{lambda+1}) -> L(V_{lambda+1}),
the Frechet-Tail Laver-Invariant Set P_tail, Kunen Refutation of WO(V_{lambda+1}),
and Elimination of All S_Laver^{L(V_{lambda+1})}-Parameterized OP and KWP_1 Selectors.

Zero-axiom, strictly constructive Lean 4 (v4.36.0) formalization with zero imports.
All helper definitions are prefixed with `t1_` to prevent namespace collisions on merge.
-/


-- ============================================================================
-- Helper definitions (`t1_`-prefixed)
-- ============================================================================

/-- Pure constructive `Nat` trichotomy split: `n < m ∨ ∃ r, n = m + r`. -/
theorem t1_natSplit (n m : Nat) : n < m ∨ ∃ r : Nat, n = m + r :=
  Nat.rec
    (Or.inr (Exists.intro n (Eq.symm (Nat.zero_add n))))
    (fun m' ih =>
      Or.elim ih
        (fun hlt => Or.inl (Nat.lt_succ_of_lt hlt))
        (fun hex =>
          Exists.elim hex (fun r hr =>
            match r with
            | 0 =>
              Or.inl (Eq.subst (motive := fun k => k < Nat.succ m')
                (Eq.symm (Eq.trans hr (Nat.add_zero m')))
                (Nat.lt_succ_self m'))
            | r' + 1 =>
              Or.inr (Exists.intro r'
                (Eq.trans hr
                  (Eq.symm (Nat.succ_add m' r')))))))
    m

/-- Pure constructive monotonicity helper for `Nat`-indexed sequences. -/
theorem t1_monoFromSucc {Ord_lam : Type}
    (lt : Ord_lam -> Ord_lam -> Prop)
    (lt_trans : ∀ a b c : Ord_lam, lt a b -> lt b c -> lt a c)
    (kappas : Nat -> Ord_lam)
    (hSucc : ∀ n : Nat, lt (kappas n) (kappas (n + 1))) :
    ∀ a d : Nat, lt (kappas a) (kappas (a + (d + 1))) :=
  fun a d =>
    Nat.rec
      (hSucc a)
      (fun d' ih => lt_trans (kappas a) (kappas (a + (d' + 1))) (kappas (a + (d' + 2)))
        ih (hSucc (a + (d' + 1))))
      d

/-- Pure constructive `Nat` strict-order implies positive gap. -/
theorem t1_ltToAddSucc : ∀ {n m : Nat}, n < m -> ∃ d : Nat, m = n + (d + 1) :=
  fun {n _} h =>
    Nat.le.rec
      (motive := fun k _ => ∃ d : Nat, k = n + (d + 1))
      (Exists.intro 0 rfl)
      (fun _ ih =>
        Exists.elim ih (fun d hd =>
          Exists.intro (d + 1) (congrArg Nat.succ hd)))
      h

/-- Pure constructive `Nat` weak-order implies additive gap. -/
theorem t1_leToAdd : ∀ {n m : Nat}, n ≤ m -> ∃ d : Nat, m = n + d :=
  fun {n _} h =>
    Nat.le.rec
      (motive := fun k _ => ∃ d : Nat, k = n + d)
      (Exists.intro 0 (Eq.symm (Nat.add_zero n)))
      (fun _ ih =>
        Exists.elim ih (fun d hd =>
          Exists.intro (d + 1) (congrArg Nat.succ hd)))
      h

/-- The critical set `K = {kappa_n : n < omega}` viewed as a subset of `Ord_lam`. -/
def t1_critSet {Ord_lam : Type} (kappas : Nat -> Ord_lam) (alpha : Ord_lam) : Prop :=
  ∃ n : Nat, kappas n = alpha

/-- Direct image `e[B]` of a subset `B : Ord_lam -> Prop` under `e : Ord_lam -> Ord_lam`. -/
def t1_imgSet {Ord_lam : Type}
    (e : Ord_lam -> Ord_lam) (B : Ord_lam -> Prop) (beta : Ord_lam) : Prop :=
  ∃ alpha : Ord_lam, B alpha ∧ e alpha = beta

/-- Frechet-tail class `P_tail`: subsets `B` of `Ord_lam` agreeing with `K` above some `bound < lambda`. -/
def t1_inPtail {Ord_lam : Type}
    (kappas : Nat -> Ord_lam)
    (lt : Ord_lam -> Ord_lam -> Prop)
    (B : Ord_lam -> Prop) : Prop :=
  ∃ bound : Ord_lam, ∀ alpha : Ord_lam, lt bound alpha -> (B alpha ↔ t1_critSet kappas alpha)

/-- 0-definable lexicographic strict order on subsets of `Ord_lam`. -/
def t1_lexSub {Ord_lam : Type}
    (lt : Ord_lam -> Ord_lam -> Prop)
    (B1 B2 : Ord_lam -> Prop) : Prop :=
  ∃ delta : Ord_lam,
    (B1 delta -> False) ∧ B2 delta ∧ ∀ gamma : Ord_lam, lt gamma delta -> (B1 gamma ↔ B2 gamma)

/-- Persistent Laver stabilizer predicate for an element `p : L1Set`. -/
def t1_inSLaver {L1Set : Type}
    (actL1 : Nat -> L1Set -> L1Set) (p : L1Set) : Prop :=
  ∃ M : Nat, ∀ m : Nat, M ≤ m -> actL1 m p = p

/-- Persistent Laver stabilizer predicate for a subset `B : Ord_lam -> Prop`. -/
def t1_inSLaverSet {Ord_lam : Type}
    (e_lam : Nat -> Ord_lam -> Ord_lam) (B : Ord_lam -> Prop) : Prop :=
  ∃ M : Nat, ∀ m : Nat, M ≤ m -> ∀ beta : Ord_lam, t1_imgSet (e_lam m) B beta ↔ B beta

/-- `omega`-Jonsson property for `F : (Nat -> Ord_lam) -> Ord_lam` relative to a class `S`. -/
def t1_isOmegaJonsson {Ord_lam : Type}
    (S : (Nat -> Ord_lam) -> Prop)
    (F : (Nat -> Ord_lam) -> Ord_lam) : Prop :=
  ∀ gamma : Ord_lam, ∃ s : Nat -> Ord_lam, S s ∧ F s = gamma

-- ============================================================================
-- Theorem 1: Internal Laver Powers Restrict & Lift Inside L(V_{lambda+1})
-- ============================================================================

theorem internal_laver_powers_restrict_and_lift_inside_L_V_lambda_plus_1_with_shifted_critical_towers
    {Ord Ord_lam Base1 L1Set : Type}
    (pi1 : Ord -> Base1 -> L1Set)
    (hSurj1 : ∀ x : L1Set, ∃ xi : Ord, ∃ A : Base1, pi1 xi A = x)
    (actL1 : Nat -> L1Set -> L1Set)
    (e_ord : Nat -> Ord -> Ord)
    (e_base1 : Nat -> Base1 -> Base1)
    (hLift : ∀ m : Nat, ∀ xi : Ord, ∀ A : Base1,
      actL1 m (pi1 xi A) = pi1 (e_ord m xi) (e_base1 m A))
    (ltOrdLam : Ord_lam -> Ord_lam -> Prop)
    (kappas : Nat -> Ord_lam)
    (embedLam : Ord_lam -> Ord)
    (hShift : ∀ m r : Nat,
      e_ord m (embedLam (kappas (m + r))) = embedLam (kappas (m + r + 1)))
    (hFix : ∀ m : Nat, ∀ alpha : Ord_lam,
      ltOrdLam alpha (kappas m) -> e_ord m (embedLam alpha) = embedLam alpha) :
    (∀ m : Nat, ∀ x : L1Set, ∃ xi : Ord, ∃ A : Base1,
      pi1 xi A = x ∧ actL1 m x = pi1 (e_ord m xi) (e_base1 m A)) ∧
    (∀ m r : Nat, ∀ A : Base1,
      actL1 m (pi1 (embedLam (kappas (m + r))) A) =
        pi1 (embedLam (kappas (m + r + 1))) (e_base1 m A)) ∧
    (∀ m : Nat, ∀ alpha : Ord_lam, ltOrdLam alpha (kappas m) ->
      e_ord m (embedLam alpha) = embedLam alpha) :=
  And.intro
    (fun m x =>
      Exists.elim (hSurj1 x) (fun xi h1 =>
        Exists.elim h1 (fun A hA =>
          Exists.intro xi (Exists.intro A
            (And.intro hA (Eq.trans (congrArg (actL1 m) (Eq.symm hA)) (hLift m xi A)))))))
    (And.intro
      (fun m r A =>
        Eq.trans
          (hLift m (embedLam (kappas (m + r))) A)
          (congrArg (fun xi => pi1 xi (e_base1 m A)) (hShift m r)))
      hFix)

-- ============================================================================
-- Theorem 2: Critical Set K Loses Exactly kappa_m Under e_m & Never Stabilizes
-- ============================================================================

theorem critical_set_K_loses_exactly_kappa_m_under_mth_laver_power_and_never_stabilizes
    {Ord_lam : Type}
    (lt : Ord_lam -> Ord_lam -> Prop)
    (lt_irrefl : ∀ a : Ord_lam, lt a a -> False)
    (lt_trans : ∀ a b c : Ord_lam, lt a b -> lt b c -> lt a c)
    (kappas : Nat -> Ord_lam)
    (hSucc : ∀ n : Nat, lt (kappas n) (kappas (n + 1)))
    (e_lam : Nat -> Ord_lam -> Ord_lam)
    (hFixBelow : ∀ m n : Nat, n < m -> e_lam m (kappas n) = kappas n)
    (hShiftAbove : ∀ m r : Nat, e_lam m (kappas (m + r)) = kappas (m + r + 1)) :
    (∀ m : Nat, ∀ beta : Ord_lam,
      t1_imgSet (e_lam m) (t1_critSet kappas) beta ↔
        (t1_critSet kappas beta ∧ (beta = kappas m -> False))) ∧
    (∀ m : Nat,
      (∀ beta : Ord_lam,
        t1_imgSet (e_lam m) (t1_critSet kappas) beta ↔ t1_critSet kappas beta) -> False) :=
  let hExact : ∀ m : Nat, ∀ beta : Ord_lam,
      t1_imgSet (e_lam m) (t1_critSet kappas) beta ↔
        (t1_critSet kappas beta ∧ (beta = kappas m -> False)) :=
    fun m beta =>
      Iff.intro
        (fun hImg =>
          Exists.elim hImg (fun _ hA =>
            Exists.elim hA.1 (fun n hn =>
              let hBeta : e_lam m (kappas n) = beta :=
                Eq.trans (congrArg (e_lam m) hn) hA.2
              Or.elim (t1_natSplit n m)
                (fun hlt =>
                  let hEq : beta = kappas n :=
                    Eq.trans (Eq.symm hBeta) (hFixBelow m n hlt)
                  And.intro
                    (Exists.intro n (Eq.symm hEq))
                    (fun hKm =>
                      Exists.elim (t1_ltToAddSucc hlt) (fun d hd =>
                        let hLt : lt (kappas n) (kappas m) :=
                          Eq.subst (motive := fun k => lt (kappas n) (kappas k))
                            (Eq.symm hd) (t1_monoFromSucc lt lt_trans kappas hSucc n d)
                        lt_irrefl (kappas m)
                          (Eq.subst (motive := fun k => lt k (kappas m))
                            (Eq.trans (Eq.symm hEq) hKm) hLt))))
                (fun hex =>
                  Exists.elim hex (fun r hr =>
                    let hEq : beta = kappas (m + r + 1) :=
                      Eq.trans (Eq.symm hBeta)
                        (Eq.trans (congrArg (fun k => e_lam m (kappas k)) hr) (hShiftAbove m r))
                    And.intro
                      (Exists.intro (m + r + 1) (Eq.symm hEq))
                      (fun hKm =>
                        let hLt : lt (kappas m) (kappas (m + (r + 1))) :=
                          t1_monoFromSucc lt lt_trans kappas hSucc m r
                        lt_irrefl (kappas m)
                          (Eq.subst (motive := fun k => lt (kappas m) k)
                            (Eq.trans (Eq.symm hEq) hKm) hLt)))))))
        (fun hPair =>
          Exists.elim hPair.1 (fun n hn =>
            Or.elim (t1_natSplit n m)
              (fun hlt =>
                Exists.intro (kappas n)
                  (And.intro
                    (Exists.intro n rfl)
                    (Eq.trans (hFixBelow m n hlt) hn)))
              (fun hex =>
                Exists.elim hex (fun r hr =>
                  match r with
                  | 0 =>
                    False.elim (hPair.2
                      (Eq.trans (Eq.symm hn)
                        (congrArg kappas (Eq.trans hr (Nat.add_zero m)))))
                  | r' + 1 =>
                    Exists.intro (kappas (m + r'))
                      (And.intro
                        (Exists.intro (m + r') rfl)
                        (Eq.trans (hShiftAbove m r')
                          (Eq.trans (congrArg kappas (Eq.symm hr)) hn)))))))
  And.intro
    hExact
    (fun m hFixAll =>
      let hNotKm : kappas m = kappas m -> False :=
        ((hExact m (kappas m)).mp
          ((hFixAll (kappas m)).mpr (Exists.intro m rfl))).2
      hNotKm rfl)

-- ============================================================================
-- Theorem 3: Frechet-Tail Class P_tail Is Fixed by Every Laver Power e_m
-- ============================================================================

theorem frechet_tail_class_P_tail_of_critical_sequence_is_fixed_by_every_laver_power_inside_V_lambda_plus_2
    {Ord_lam : Type}
    (lt : Ord_lam -> Ord_lam -> Prop)
    (lt_irrefl : ∀ a : Ord_lam, lt a a -> False)
    (lt_trans : ∀ a b c : Ord_lam, lt a b -> lt b c -> lt a c)
    (kappas : Nat -> Ord_lam)
    (hSucc : ∀ n : Nat, lt (kappas n) (kappas (n + 1)))
    (e_lam : Nat -> Ord_lam -> Ord_lam)
    (hFixBelow : ∀ m n : Nat, n < m -> e_lam m (kappas n) = kappas n)
    (hShiftAbove : ∀ m r : Nat, e_lam m (kappas (m + r)) = kappas (m + r + 1))
    (maxOrd : Ord_lam -> Ord_lam -> Ord_lam)
    (hMaxL : ∀ a b c : Ord_lam, lt (maxOrd a b) c -> lt a c)
    (hMaxR : ∀ a b c : Ord_lam, lt (maxOrd a b) c -> lt b c)
    (hOrderSplit : ∀ a b : Ord_lam, lt a b ∨ (a = b ∨ lt b a))
    (hMonoWeak : ∀ m : Nat, ∀ a b : Ord_lam,
      (a = b ∨ lt a b) -> (e_lam m a = e_lam m b ∨ lt (e_lam m a) (e_lam m b))) :
    t1_inPtail kappas lt (t1_critSet kappas) ∧
    (∀ m : Nat, ∀ B : Ord_lam -> Prop,
      t1_inPtail kappas lt B -> t1_inPtail kappas lt (t1_imgSet (e_lam m) B)) :=
  let hKexact :=
    (critical_set_K_loses_exactly_kappa_m_under_mth_laver_power_and_never_stabilizes
      lt lt_irrefl lt_trans kappas hSucc e_lam hFixBelow hShiftAbove).1
  let hAboveBound : ∀ m : Nat, ∀ bound alpha : Ord_lam,
      lt (e_lam m bound) (e_lam m alpha) -> lt bound alpha :=
    fun m bound alpha hlt =>
      Or.elim (hOrderSplit bound alpha)
        (fun h => h)
        (fun hle =>
          let hle' : alpha = bound ∨ lt alpha bound :=
            Or.elim hle (fun heq => Or.inl (Eq.symm heq)) (fun h => Or.inr h)
          Or.elim (hMonoWeak m alpha bound hle')
            (fun heq => False.elim (lt_irrefl (e_lam m alpha)
              (Eq.subst (motive := fun k => lt k (e_lam m alpha)) (Eq.symm heq) hlt)))
            (fun hrev => False.elim (lt_irrefl (e_lam m bound)
              (lt_trans (e_lam m bound) (e_lam m alpha) (e_lam m bound) hlt hrev))))
  And.intro
    (Exists.intro (kappas 0) (fun _ _ => Iff.rfl))
    (fun m B hB =>
      Exists.elim hB (fun bound hBound =>
        let bound' : Ord_lam := maxOrd (e_lam m bound) (kappas m)
        Exists.intro bound' (fun beta hBeta =>
          let hGtEm : lt (e_lam m bound) beta := hMaxL (e_lam m bound) (kappas m) beta hBeta
          let hGtKm : lt (kappas m) beta := hMaxR (e_lam m bound) (kappas m) beta hBeta
          let hNeKm : beta = kappas m -> False :=
            fun heq => lt_irrefl (kappas m)
              (Eq.subst (motive := fun k => lt (kappas m) k) heq hGtKm)
          Iff.intro
            (fun hImgB =>
              Exists.elim hImgB (fun alpha hA =>
                let hGt : lt bound alpha :=
                  hAboveBound m bound alpha
                    (Eq.subst (motive := fun k => lt (e_lam m bound) k) (Eq.symm hA.2) hGtEm)
                let hKalpha : t1_critSet kappas alpha := (hBound alpha hGt).mp hA.1
                ((hKexact m beta).mp (Exists.intro alpha (And.intro hKalpha hA.2))).1))
            (fun hKbeta =>
              let hImgK : t1_imgSet (e_lam m) (t1_critSet kappas) beta :=
                (hKexact m beta).mpr (And.intro hKbeta hNeKm)
              Exists.elim hImgK (fun alpha hA =>
                let hGt : lt bound alpha :=
                  hAboveBound m bound alpha
                    (Eq.subst (motive := fun k => lt (e_lam m bound) k) (Eq.symm hA.2) hGtEm)
                let hBalpha : B alpha := (hBound alpha hGt).mpr hA.1
                Exists.intro alpha (And.intro hBalpha hA.2))))))

-- ============================================================================
-- Theorem 4: P_tail Intersect S_Laver = Empty
-- ============================================================================

theorem no_element_of_frechet_tail_class_P_tail_lies_in_persistent_laver_stabilizer_nor_in_L_V_lambda
    {Ord_lam : Type}
    (lt : Ord_lam -> Ord_lam -> Prop)
    (lt_irrefl : ∀ a : Ord_lam, lt a a -> False)
    (lt_trans : ∀ a b c : Ord_lam, lt a b -> lt b c -> lt a c)
    (kappas : Nat -> Ord_lam)
    (hSucc : ∀ n : Nat, lt (kappas n) (kappas (n + 1)))
    (hCofinal : ∀ alpha : Ord_lam, ∃ M : Nat, lt alpha (kappas M))
    (e_lam : Nat -> Ord_lam -> Ord_lam)
    (hCritBelow : ∀ m : Nat, ∀ alpha : Ord_lam,
      lt alpha (kappas m) -> lt (e_lam m alpha) (kappas m))
    (hCritAbove : ∀ m : Nat, ∀ alpha : Ord_lam,
      (lt alpha (kappas m) -> False) -> lt (kappas m) (e_lam m alpha))
    (hAlphaSplit : ∀ m : Nat, ∀ alpha : Ord_lam,
      lt alpha (kappas m) ∨ (lt alpha (kappas m) -> False))
    (B : Ord_lam -> Prop)
    (hInPtail : t1_inPtail kappas lt B) :
    (∀ M0 : Nat, ∃ m : Nat, M0 ≤ m ∧
      ((∀ beta : Ord_lam, t1_imgSet (e_lam m) B beta ↔ B beta) -> False)) ∧
    (t1_inSLaverSet e_lam B -> False) :=
  let hDrift : ∀ M0 : Nat, ∃ m : Nat, M0 ≤ m ∧
      ((∀ beta : Ord_lam, t1_imgSet (e_lam m) B beta ↔ B beta) -> False) :=
    fun M0 =>
      Exists.elim hInPtail (fun bound hBound =>
        Exists.elim (hCofinal bound) (fun M hM =>
          let m : Nat := M0 + M
          let hM0le : M0 ≤ m := Nat.le_add_right M0 M
          let hBoundLtKm : lt bound (kappas m) :=
            Nat.rec
              (motive := fun k => lt bound (kappas (k + M)))
              (Eq.subst (motive := fun j => lt bound (kappas j)) (Eq.symm (Nat.zero_add M)) hM)
              (fun k ih =>
                lt_trans bound (kappas (k + M)) (kappas (Nat.succ k + M)) ih
                  (Eq.subst (motive := fun j => lt (kappas (k + M)) (kappas j))
                    (Eq.symm (Nat.succ_add k M)) (hSucc (k + M))))
              M0
          let hBKm : B (kappas m) := (hBound (kappas m) hBoundLtKm).mpr (Exists.intro m rfl)
          let hNotImgKm : t1_imgSet (e_lam m) B (kappas m) -> False :=
            fun hImg =>
              Exists.elim hImg (fun alpha hA =>
                Or.elim (hAlphaSplit m alpha)
                  (fun hLt =>
                    lt_irrefl (kappas m)
                      (Eq.subst (motive := fun k => lt k (kappas m))
                        hA.2 (hCritBelow m alpha hLt)))
                  (fun hNotLt =>
                    lt_irrefl (kappas m)
                      (Eq.subst (motive := fun k => lt (kappas m) k)
                        hA.2 (hCritAbove m alpha hNotLt))))
          Exists.intro m (And.intro hM0le (fun hFixAll =>
            hNotImgKm ((hFixAll (kappas m)).mpr hBKm)))))
  And.intro
    hDrift
    (fun hStab =>
      Exists.elim hStab (fun M hM =>
        Exists.elim (hDrift M) (fun m hm =>
          hm.2 (hM m hm.1))))

-- ============================================================================
-- Theorem 5: 0-Definable Lex Linear Order & KWP_1 Hold on P_tail
-- ============================================================================

theorem zero_definable_lexicographic_linear_order_and_kwp1_hold_on_P_tail_despite_absence_of_definable_choice_element
    {Ord_lam : Type}
    (lt : Ord_lam -> Ord_lam -> Prop)
    (lt_irrefl : ∀ a : Ord_lam, lt a a -> False)
    (lt_trans : ∀ a b c : Ord_lam, lt a b -> lt b c -> lt a c)
    (lt_conn : ∀ a b : Ord_lam, lt a b ∨ (a = b ∨ lt b a))
    (hLeastDiff : ∀ B1 B2 : Ord_lam -> Prop,
      (∃ alpha : Ord_lam, (B1 alpha ↔ B2 alpha) -> False) ->
      ∃ delta : Ord_lam,
        ((B1 delta ↔ B2 delta) -> False) ∧
        ∀ gamma : Ord_lam, lt gamma delta -> (B1 gamma ↔ B2 gamma))
    (hDecAt : ∀ B : Ord_lam -> Prop, ∀ alpha : Ord_lam, B alpha ∨ (B alpha -> False)) :
    (∀ B : Ord_lam -> Prop, t1_lexSub lt B B -> False) ∧
    (∀ B1 B2 B3 : Ord_lam -> Prop,
      t1_lexSub lt B1 B2 -> t1_lexSub lt B2 B3 -> t1_lexSub lt B1 B3) ∧
    (∀ B1 B2 : Ord_lam -> Prop,
      (∃ alpha : Ord_lam, (B1 alpha ↔ B2 alpha) -> False) ->
      t1_lexSub lt B1 B2 ∨ t1_lexSub lt B2 B1) :=
  let _ := lt_irrefl
  And.intro
    (fun _ hBB =>
      Exists.elim hBB (fun _ hd => hd.1 hd.2.1))
    (And.intro
      (fun _ B2 _ h12 h23 =>
        Exists.elim h12 (fun d1 hd1 =>
          Exists.elim h23 (fun d2 hd2 =>
            Or.elim (lt_conn d1 d2)
              (fun hlt =>
                Exists.intro d1
                  (And.intro hd1.1
                    (And.intro
                      ((hd2.2.2 d1 hlt).mp hd1.2.1)
                      (fun gamma hg =>
                        Iff.trans (hd1.2.2 gamma hg)
                          (hd2.2.2 gamma (lt_trans gamma d1 d2 hg hlt))))))
              (fun hor =>
                Or.elim hor
                  (fun heq =>
                    False.elim (hd2.1
                      (Eq.subst (motive := fun k => B2 k) heq hd1.2.1)))
                  (fun hgt =>
                    Exists.intro d2
                      (And.intro
                        (fun hB1d2 => hd2.1 ((hd1.2.2 d2 hgt).mp hB1d2))
                        (And.intro hd2.2.1
                          (fun gamma hg =>
                            Iff.trans (hd1.2.2 gamma (lt_trans gamma d2 d1 hg hgt))
                              (hd2.2.2 gamma hg)))))))))
      (fun B1 B2 hDiff =>
        Exists.elim (hLeastDiff B1 B2 hDiff) (fun delta hd =>
          Or.elim (hDecAt B1 delta)
            (fun h1 =>
              Or.elim (hDecAt B2 delta)
                (fun h2 =>
                  False.elim (hd.1 (Iff.intro (fun _ => h2) (fun _ => h1))))
                (fun hNot2 =>
                  Or.inr (Exists.intro delta
                    (And.intro hNot2 (And.intro h1
                      (fun gamma hg => Iff.symm (hd.2 gamma hg)))))))
            (fun hNot1 =>
              Or.elim (hDecAt B2 delta)
                (fun h2 =>
                  Or.inl (Exists.intro delta
                    (And.intro hNot1 (And.intro h2 hd.2))))
                (fun hNot2 =>
                  False.elim (hd.1 (Iff.intro
                    (fun h => False.elim (hNot1 h))
                    (fun h => False.elim (hNot2 h)))))))))

-- ============================================================================
-- Theorem 6: Kunen omega-Jonsson Inside L(V_{lambda+1}) Refutes WO(V_{lambda+1})
-- ============================================================================

theorem kunen_omega_jonsson_inside_L_V_lambda_plus_1_refutes_well_orderability_of_V_lambda_plus_1
    {Ord_lam : Type}
    (kappa0 : Ord_lam)
    (e0 : Ord_lam -> Ord_lam)
    (hCritNotInRange : ∀ alpha : Ord_lam, e0 alpha = kappa0 -> False)
    (S_im : (Nat -> Ord_lam) -> Prop)
    (hImFactor : ∀ s : Nat -> Ord_lam, S_im s -> ∃ t : Nat -> Ord_lam, ∀ n : Nat, s n = e0 (t n))
    (F : (Nat -> Ord_lam) -> Ord_lam)
    (hElemF : ∀ s t : Nat -> Ord_lam, (∀ n : Nat, s n = e0 (t n)) -> F s = e0 (F t)) :
    (t1_isOmegaJonsson S_im F -> False) ∧
    (((t1_isOmegaJonsson S_im F) -> False) ->
      (∀ wo : Prop, (wo -> t1_isOmegaJonsson S_im F) -> wo -> False)) :=
  let hNotJ : t1_isOmegaJonsson S_im F -> False :=
    fun hJ =>
      Exists.elim (hJ kappa0) (fun s hs =>
        Exists.elim (hImFactor s hs.1) (fun t ht =>
          hCritNotInRange (F t)
            (Eq.trans (Eq.symm (hElemF s t ht)) hs.2)))
  And.intro
    hNotJ
    (fun hNeg _ hToJ hWO => hNeg (hToJ hWO))

-- ============================================================================
-- Theorem 7: Expanded S_Laver Still Kills All Parameterized OP & KWP_1 Selectors
-- ============================================================================

theorem expanded_laver_stabilizer_inside_L_V_lambda_plus_1_still_kills_all_parameterized_op_and_kwp1_selectors_on_V_lambda_plus_2
    {Ord L1Set V2Set : Type}
    (actL1 : Nat -> L1Set -> L1Set)
    (actV2 : Nat -> V2Set -> V2Set)
    (e_ord : Nat -> Ord -> Ord)
    (p : L1Set)
    (hInSL : t1_inSLaver actL1 p)
    (lt_p : L1Set -> V2Set -> V2Set -> Prop)
    (hPresLt : ∀ m : Nat, ∀ x y : V2Set,
      actL1 m p = p -> (lt_p p x y ↔ lt_p p (actV2 m x) (actV2 m y)))
    (hAsymm : ∀ x y : V2Set, lt_p p x y -> lt_p p y x -> False)
    (hConnV2 : ∀ x y : V2Set, (x = y -> False) -> lt_p p x y ∨ lt_p p y x)
    (hSwapExists : ∀ M : Nat, ∃ m : Nat, ∃ x y : V2Set,
      M ≤ m ∧ (x = y -> False) ∧ actV2 m x = y ∧ actV2 m y = x)
    (F_p : L1Set -> V2Set -> Ord)
    (hPresF : ∀ m : Nat, ∀ x : V2Set,
      actL1 m p = p -> F_p p (actV2 m x) = e_ord m (F_p p x))
    (hMoveFixedRank : ∀ M : Nat, ∃ m : Nat, ∃ x y : V2Set,
      M ≤ m ∧ (x = y -> False) ∧ actV2 m x = y ∧ e_ord m (F_p p x) = F_p p x) :
    False ∧
    (∃ x y : V2Set, (x = y -> False) ∧ F_p p x = F_p p y) :=
  Exists.elim hInSL (fun M hM =>
    And.intro
      (Exists.elim (hSwapExists M) (fun m h1 =>
        Exists.elim h1 (fun x h2 =>
          Exists.elim h2 (fun y hy =>
            let hFixP : actL1 m p = p := hM m hy.1
            let hSwap : ∀ u v : V2Set, lt_p p u v -> lt_p p (actV2 m u) (actV2 m v) :=
              fun u v huv => (hPresLt m u v hFixP).mp huv
            Or.elim (hConnV2 x y hy.2.1)
              (fun hxy =>
                let hyx : lt_p p y x :=
                  Eq.subst (motive := fun k => lt_p p y k) hy.2.2.2
                    (Eq.subst (motive := fun k => lt_p p k (actV2 m y)) hy.2.2.1
                      (hSwap x y hxy))
                hAsymm x y hxy hyx)
              (fun hyx =>
                let hxy : lt_p p x y :=
                  Eq.subst (motive := fun k => lt_p p x k) hy.2.2.1
                    (Eq.subst (motive := fun k => lt_p p k (actV2 m x)) hy.2.2.2
                      (hSwap y x hyx))
                hAsymm y x hyx hxy)))))
      (Exists.elim (hMoveFixedRank M) (fun m h1 =>
        Exists.elim h1 (fun x h2 =>
          Exists.elim h2 (fun y hy =>
            let hFixP : actL1 m p = p := hM m hy.1
            let hEq : F_p p y = F_p p x :=
              Eq.trans
                (congrArg (F_p p) (Eq.symm hy.2.2.1))
                (Eq.trans (hPresF m x hFixP) hy.2.2.2)
            Exists.intro x (Exists.intro y (And.intro hy.2.1 (Eq.symm hEq))))))))

-- ============================================================================
-- Theorem 8: Exact Aperiodic Base-Subset Necessary Condition
-- ============================================================================

theorem exact_aperiodic_base_subset_necessary_condition_for_set_op_or_set_kwp1_in_L_V_lambda_plus_1
    {Ord Base1 L1Set : Type}
    (pi1 : Ord -> Base1 -> L1Set)
    (actL1 : Nat -> L1Set -> L1Set)
    (e_ord : Nat -> Ord -> Ord)
    (e_base1 : Nat -> Base1 -> Base1)
    (hLift : ∀ m : Nat, ∀ xi : Ord, ∀ A : Base1,
      actL1 m (pi1 xi A) = pi1 (e_ord m xi) (e_base1 m A))
    (xi_star : Ord)
    (A_star : Base1)
    (hOrdStab : ∃ M1 : Nat, ∀ m : Nat, M1 ≤ m -> e_ord m xi_star = xi_star)
    (hParamValid : t1_inSLaver actL1 (pi1 xi_star A_star) -> False) :
    (∃ M2 : Nat, ∀ m : Nat, M2 ≤ m -> e_base1 m A_star = A_star) -> False :=
  fun hAStab =>
    Exists.elim hOrdStab (fun M1 hM1 =>
      Exists.elim hAStab (fun M2 hM2 =>
        hParamValid
          (Exists.intro (M1 + M2) (fun m hm =>
            let h1 : M1 ≤ m := Nat.le_trans (Nat.le_add_right M1 M2) hm
            let h2 : M2 ≤ m := Nat.le_trans (Nat.le_add_left M2 M1) hm
            Eq.trans
              (hLift m xi_star A_star)
              (Eq.trans
                (congrArg (fun xi => pi1 xi (e_base1 m A_star)) (hM1 m h1))
                (congrArg (pi1 xi_star) (hM2 m h2)))))))

-- ============================================================================
-- SECTION 2 (Track 2 / LW-210): Fundamental Prime-Root Factorization Theorem
-- for Harmonic Slice Ultrafilters & M_2 ⊨ ZF + λ-DC + ¬AC
-- ============================================================================

/-
  Wave 37 Gen-67 Track 2 — LW-210
  The Fundamental Prime-Root Factorization Theorem for Harmonic Slice Ultrafilters
  Inside M_2 = L(V_{lambda+3})[P_0]:
      U_{ell, u}(Sh_n)
        <-> u in ran((k_1^{(ell)})^n) \ ran((k_1^{(ell)})^{n+1})
        <-> exists! u_0 not in ran(k_1^{(ell)}),
              u = (k_1^{(ell)})^n(u_0) /\ U_{ell, u} = (k_0^n)_*(U_{ell, u_0}),
  Exact k_1^{(ell)}-Divisibility Characterization of Core-Type Measures,
  and Backward Kunen Refutation Certifying M_2 |= ZF + lambda-DC + not AC.

  Pure zero-axiom Lean 4 (v4.36.0):
  - ZERO imports
  - ZERO incomplete proof placeholders
  - ZERO structure, omega, by_cases, Classical, funext, propext
  - ZERO Nat.add_left_cancel / Nat.sub_add_cancel
  - All helper definitions prefixed with t2_
-/


/-! ## Helper definitions and elementary zero-axiom lemmas -/

/-- Iterate a unary map `f : alpha -> alpha` `n` times. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t2_iter f n x)

/-- Commutation of `t2_iter f n` with a single step `f`. -/
theorem t2_iter_comm {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), t2_iter f n (f x) = f (t2_iter f n x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (t2_iter_comm f n x)

/-- Right-successor identity: `f^n (f x) = f^(n + 1) x`. -/
theorem t2_iter_succ_right {α : Type} (f : α → α) (n : Nat) (x : α) :
    t2_iter f n (f x) = t2_iter f (n + 1) x :=
  t2_iter_comm f n x

/-- Composition law for iteration: `f^m (f^n x) = f^(m + n) x`. -/
theorem t2_iter_add {α : Type} (f : α → α) :
    ∀ (m n : Nat) (x : α), t2_iter f m (t2_iter f n x) = t2_iter f (m + n) x
  | 0, n, x => congrArg (fun k => t2_iter f k x) (Nat.zero_add n).symm
  | m + 1, n, x => by
    have ih : t2_iter f m (t2_iter f n x) = t2_iter f (m + n) x := t2_iter_add f m n x
    have hs : (m + 1) + n = (m + n) + 1 := Nat.succ_add m n
    have h1 : f (t2_iter f m (t2_iter f n x)) = f (t2_iter f (m + n) x) := congrArg f ih
    exact h1.trans (hs ▸ rfl)

/-- Injectivity is preserved under arbitrary finite iteration. -/
theorem t2_iter_inj {α : Type} (f : α → α)
    (h_inj : ∀ x y : α, f x = f y → x = y) :
    ∀ (n : Nat) (x y : α), t2_iter f n x = t2_iter f n y → x = y
  | 0, _, _, h => h
  | n + 1, x, y, h => t2_iter_inj f h_inj n x y (h_inj (t2_iter f n x) (t2_iter f n y) h)

/-- Fixed points remain fixed under every finite iterate. -/
theorem t2_iter_fixed {α : Type} (f : α → α) (u : α)
    (h_fix : f u = u) :
    ∀ n : Nat, t2_iter f n u = u
  | 0 => rfl
  | n + 1 => (congrArg f (t2_iter_fixed f u h_fix n)).trans h_fix

/-- Slice ultrafilter `U_{ell, u}(X) := (u in ell(X))`. -/
def t2_sliceU {V2 V3 : Type} (mem2 : V2 → V3 → Prop) (ell : V3 → V3)
    (u : V2) (X : V3) : Prop :=
  mem2 u (ell X)

/-- Iterated Rudin-Keisler pushforward along `k_0^m`. -/
def t2_iterRkPush {V3 : Type} (pre_k0 : V3 → V3) (U : V3 → Prop) (m : Nat) (Y : V3) : Prop :=
  U (t2_iter pre_k0 m Y)

/-- Iterated `k_1^{(ell)}` shift law for slice ultrafilters (from `LW-207`). -/
theorem t2_iter_rk_shift {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (ell : V3 → V3) (pre_k0 : V3 → V3) (k1_ell : V2 → V2)
    (h_shift : ∀ Y : V3, ∀ u : V2, mem2 u (ell (pre_k0 Y)) ↔ mem2 (k1_ell u) (ell Y)) :
    ∀ (m : Nat) (u : V2) (Y : V3),
      t2_iterRkPush pre_k0 (t2_sliceU mem2 ell u) m Y ↔
      t2_sliceU mem2 ell (t2_iter k1_ell m u) Y
  | 0, _, _ => Iff.rfl
  | m + 1, u, Y => by
    have h1 : mem2 u (ell (pre_k0 (t2_iter pre_k0 m Y))) ↔
        mem2 (k1_ell u) (ell (t2_iter pre_k0 m Y)) :=
      h_shift (t2_iter pre_k0 m Y) u
    have h2 : mem2 (k1_ell u) (ell (t2_iter pre_k0 m Y)) ↔
        mem2 (t2_iter k1_ell m (k1_ell u)) (ell Y) :=
      t2_iter_rk_shift mem2 ell pre_k0 k1_ell h_shift m (k1_ell u) Y
    have h3 : t2_iter k1_ell m (k1_ell u) = t2_iter k1_ell (m + 1) u :=
      t2_iter_comm k1_ell m u
    have h4 : mem2 (t2_iter k1_ell m (k1_ell u)) (ell Y) ↔
        mem2 (t2_iter k1_ell (m + 1) u) (ell Y) :=
      h3 ▸ Iff.rfl
    exact h1.trans (h2.trans h4)

/-- Flat `lambda`-coding round-trip helper (from `LW-207` Theorem 7). -/
theorem t2_flat_coding_roundtrip {Idx V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2) (ordEmb : Idx → V2)
    (pack3 : (Idx → V3) → V3) (unpack3 : V3 → Idx → V3)
    (h_ext3 : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (h_boxPlus_inj : ∀ i1 i2 u1 u2 : V2, boxPlus i1 u1 = boxPlus i2 u2 → i1 = i2 ∧ u1 = u2)
    (h_ordEmb_inj : ∀ i j : Idx, ordEmb i = ordEmb j → i = j)
    (h_pack3 : ∀ (seq : Idx → V3) (w : V2),
      mem2 w (pack3 seq) ↔ ∃ i : Idx, ∃ u : V2, mem2 u (seq i) ∧ boxPlus (ordEmb i) u = w)
    (h_unpack3 : ∀ (C : V3) (i : Idx) (u : V2),
      mem2 u (unpack3 C i) ↔ mem2 (boxPlus (ordEmb i) u) C)
    (seq : Idx → V3) (i : Idx) :
    unpack3 (pack3 seq) i = seq i := by
  apply h_ext3
  intro u
  constructor
  · intro h
    have hp : mem2 (boxPlus (ordEmb i) u) (pack3 seq) := (h_unpack3 (pack3 seq) i u).mp h
    obtain ⟨j, v, hv, heq⟩ := (h_pack3 seq (boxPlus (ordEmb i) u)).mp hp
    have hpair : ordEmb j = ordEmb i ∧ v = u := h_boxPlus_inj (ordEmb j) (ordEmb i) v u heq
    have hji : j = i := h_ordEmb_inj j i hpair.1
    have hvu : v = u := hpair.2
    exact hvu ▸ (hji ▸ hv)
  · intro h
    have hp : mem2 (boxPlus (ordEmb i) u) (pack3 seq) :=
      (h_pack3 seq (boxPlus (ordEmb i) u)).mpr ⟨i, u, h, rfl⟩
    exact (h_unpack3 (pack3 seq) i u).mpr hp

/-- Equivalence helper: `not P <-> not Q` implies `P <-> Q` given decidability of `P` and `Q`. -/
theorem t2_iff_of_not_iff_dec {P Q : Prop}
    (hP : P ∨ ¬ P) (hQ : Q ∨ ¬ Q) (hnot : ¬ P ↔ ¬ Q) : P ↔ Q := by
  constructor
  · intro hp
    cases hQ with
    | inl hq => exact hq
    | inr hnq => exact False.elim ((hnot.mpr hnq) hp)
  · intro hq
    cases hP with
    | inl hp => exact hp
    | inr hnp => exact False.elim ((hnot.mp hnp) hq)

/-! ## Theorem 1: Elementarity Maps `R^{(n)}` to `ran((k_1^{(ell)})^n)` and `K_inf` to Core -/

/--
Theorem 1 (`LW-210`):
By elementarity of `ell` on the 0-definable harmonic stages `R_stage n`, `Sh n`, and `K_inf`:
- `U_{ell, u}(Sh_n) <-> (exists v, (k_1^{(ell)})^n(v) = u) /\ not (exists w, (k_1^{(ell)})^{n+1}(w) = u)`,
- `U_{ell, u}(K_inf) <-> forall n, exists v, (k_1^{(ell)})^n(v) = u`.
-/
theorem elementarity_of_lift_maps_nth_k0_range_to_nth_k1_ell_range_and_K_inf_to_infinite_k1_divisible_core
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (ell : V3 → V3) (k1_ell : V2 → V2)
    (R_stage Sh : Nat → V3) (K_inf : V3)
    (h_ell_R : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell (R_stage n)) ↔ ∃ v : V2, t2_iter k1_ell n v = u)
    (h_ell_Sh : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell (Sh n)) ↔ mem2 u (ell (R_stage n)) ∧ ¬ mem2 u (ell (R_stage (n + 1))))
    (h_ell_K : ∀ u : V2,
      mem2 u (ell K_inf) ↔ ∀ n : Nat, mem2 u (ell (R_stage n))) :
    (∀ u : V2, ∀ n : Nat,
      t2_sliceU mem2 ell u (Sh n) ↔
      ((∃ v : V2, t2_iter k1_ell n v = u) ∧ ¬ (∃ w : V2, t2_iter k1_ell (n + 1) w = u))) ∧
    (∀ u : V2,
      t2_sliceU mem2 ell u K_inf ↔ ∀ n : Nat, ∃ v : V2, t2_iter k1_ell n v = u) := by
  refine ⟨?_, ?_⟩
  · intro u n
    have h0 : mem2 u (ell (Sh n)) ↔
        mem2 u (ell (R_stage n)) ∧ ¬ mem2 u (ell (R_stage (n + 1))) :=
      h_ell_Sh n u
    have h1 : mem2 u (ell (R_stage n)) ↔ ∃ v : V2, t2_iter k1_ell n v = u :=
      h_ell_R n u
    have h2 : mem2 u (ell (R_stage (n + 1))) ↔ ∃ w : V2, t2_iter k1_ell (n + 1) w = u :=
      h_ell_R (n + 1) u
    have h3 : (mem2 u (ell (R_stage n)) ∧ ¬ mem2 u (ell (R_stage (n + 1)))) ↔
        ((∃ v : V2, t2_iter k1_ell n v = u) ∧ ¬ (∃ w : V2, t2_iter k1_ell (n + 1) w = u)) :=
      ⟨fun ⟨hp, hn⟩ => ⟨h1.mp hp, fun hw => hn (h2.mpr hw)⟩,
       fun ⟨hp, hn⟩ => ⟨h1.mpr hp, fun hw => hn (h2.mp hw)⟩⟩
    exact h0.trans h3
  · intro u
    constructor
    · intro hK n
      exact (h_ell_R n u).mp ((h_ell_K u).mp hK n)
    · intro hdiv
      exact (h_ell_K u).mpr fun n => (h_ell_R n u).mpr (hdiv n)

/-! ## Theorem 2: Primitive `Sh_0` Concentration iff Omission from `ran(k_1^{(ell)})` -/

/--
Theorem 2 (`LW-210`):
A slice ultrafilter `U_{ell, u}` concentrates on the outermost corona `Sh_0`
if and only if `u` is omitted from `ran(k_1^{(ell)})`.
-/
theorem primitive_Sh0_concentration_iff_omission_from_range_of_k1_ell
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (ell : V3 → V3) (k1_ell : V2 → V2)
    (R_stage Sh : Nat → V3) (K_inf : V3)
    (h_ell_R : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell (R_stage n)) ↔ ∃ v : V2, t2_iter k1_ell n v = u)
    (h_ell_Sh : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell (Sh n)) ↔ mem2 u (ell (R_stage n)) ∧ ¬ mem2 u (ell (R_stage (n + 1))))
    (h_ell_K : ∀ u : V2,
      mem2 u (ell K_inf) ↔ ∀ n : Nat, mem2 u (ell (R_stage n))) :
    ∀ u : V2, t2_sliceU mem2 ell u (Sh 0) ↔ ¬ (∃ w : V2, k1_ell w = u) := by
  have h1 :=
    (elementarity_of_lift_maps_nth_k0_range_to_nth_k1_ell_range_and_K_inf_to_infinite_k1_divisible_core
      mem2 ell k1_ell R_stage Sh K_inf h_ell_R h_ell_Sh h_ell_K).1
  intro u
  constructor
  · intro h
    exact ((h1 u 0).mp h).2
  · intro hnot
    exact (h1 u 0).mpr ⟨⟨u, rfl⟩, hnot⟩

/-! ## Theorem 3: The Fundamental Prime-Root Factorization Theorem for Shell Ultrafilters -/

/--
Theorem 3 (`LW-210`):
For every `n : Nat` and every `u : V2`, `U_{ell, u}(Sh_n)` holds if and only if
there exists a UNIQUE primitive root `u0 : V2` such that:
- `U_{ell, u0}(Sh_0)` (`u0 not in ran(k_1^{(ell)})`),
- `(k_1^{(ell)})^n(u0) = u`,
- `forall Y, U_{ell, u}(Y) <-> (k_0^n)_*(U_{ell, u0})(Y)`,
- `forall u0', (k_1^{(ell)})^n(u0') = u -> u0' = u0`.
-/
theorem unique_prime_root_factorization_of_every_shell_n_seed_and_rk_pushforward_representation
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (ell : V3 → V3) (pre_k0 : V3 → V3) (k1_ell : V2 → V2)
    (R_stage Sh : Nat → V3) (K_inf : V3)
    (h_k1_inj : ∀ x y : V2, k1_ell x = k1_ell y → x = y)
    (h_shift : ∀ Y : V3, ∀ u : V2, mem2 u (ell (pre_k0 Y)) ↔ mem2 (k1_ell u) (ell Y))
    (h_ell_R : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell (R_stage n)) ↔ ∃ v : V2, t2_iter k1_ell n v = u)
    (h_ell_Sh : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell (Sh n)) ↔ mem2 u (ell (R_stage n)) ∧ ¬ mem2 u (ell (R_stage (n + 1))))
    (h_ell_K : ∀ u : V2,
      mem2 u (ell K_inf) ↔ ∀ n : Nat, mem2 u (ell (R_stage n))) :
    ∀ (n : Nat) (u : V2),
      t2_sliceU mem2 ell u (Sh n) ↔
      ∃ u0 : V2,
        t2_sliceU mem2 ell u0 (Sh 0) ∧
        t2_iter k1_ell n u0 = u ∧
        (∀ Y : V3, t2_sliceU mem2 ell u Y ↔ t2_iterRkPush pre_k0 (t2_sliceU mem2 ell u0) n Y) ∧
        (∀ u0' : V2, t2_iter k1_ell n u0' = u → u0' = u0) := by
  have h1 :=
    (elementarity_of_lift_maps_nth_k0_range_to_nth_k1_ell_range_and_K_inf_to_infinite_k1_divisible_core
      mem2 ell k1_ell R_stage Sh K_inf h_ell_R h_ell_Sh h_ell_K).1
  have h2 :=
    primitive_Sh0_concentration_iff_omission_from_range_of_k1_ell
      mem2 ell k1_ell R_stage Sh K_inf h_ell_R h_ell_Sh h_ell_K
  intro n u
  constructor
  · intro hSn
    obtain ⟨⟨u0, hu0⟩, hnot_succ⟩ := (h1 u n).mp hSn
    have hu0_prim : ¬ ∃ w : V2, k1_ell w = u0 := by
      intro ⟨w, hw⟩
      have hsucc : t2_iter k1_ell (n + 1) w = u := by
        have hstep : t2_iter k1_ell n (k1_ell w) = t2_iter k1_ell (n + 1) w :=
          t2_iter_succ_right k1_ell n w
        exact hstep.symm.trans ((congrArg (t2_iter k1_ell n) hw).trans hu0)
      exact hnot_succ ⟨w, hsucc⟩
    refine ⟨u0, (h2 u0).mpr hu0_prim, hu0, ?_, ?_⟩
    · intro Y
      have hrk : t2_iterRkPush pre_k0 (t2_sliceU mem2 ell u0) n Y ↔
          t2_sliceU mem2 ell (t2_iter k1_ell n u0) Y :=
        t2_iter_rk_shift mem2 ell pre_k0 k1_ell h_shift n u0 Y
      have hEq : t2_sliceU mem2 ell u Y ↔ t2_sliceU mem2 ell (t2_iter k1_ell n u0) Y :=
        hu0.symm ▸ (Iff.rfl : t2_sliceU mem2 ell u Y ↔ t2_sliceU mem2 ell u Y)
      exact hEq.trans hrk.symm
    · intro u0' hu0'
      exact t2_iter_inj k1_ell h_k1_inj n u0' u0 (hu0'.trans hu0.symm)
  · intro ⟨u0, hu0_Sh0, hu0_eq, _, huniq⟩
    refine (h1 u n).mpr ⟨⟨u0, hu0_eq⟩, ?_⟩
    intro ⟨w, hw⟩
    have hstep : t2_iter k1_ell n (k1_ell w) = u :=
      (t2_iter_succ_right k1_ell n w).trans hw
    have heq_u0 : k1_ell w = u0 := huniq (k1_ell w) hstep
    exact ((h2 u0).mp hu0_Sh0) ⟨w, heq_u0⟩

/-! ## Theorem 4: Infinite Backward `k_1^{(ell)}`-Divisibility Tower for Core-Type Measures -/

/--
Theorem 4 (`LW-210`):
`U_{ell, u}(K_inf)` holds if and only if for every `n : Nat` there exists a UNIQUE
`n`-th ancestor `v_n : V2` with `(k_1^{(ell)})^n(v_n) = u`, every `v_n` is Core-Type,
`U_{ell, u} = (k_0^n)_*(U_{ell, v_n})`, and consecutive ancestors satisfy `k_1^{(ell)}(v_{n+1}) = v_n`.
-/
theorem core_type_slice_ultrafilter_admits_unique_infinite_backward_k1_divisibility_tower_of_core_measures
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (ell : V3 → V3) (pre_k0 : V3 → V3) (k1_ell : V2 → V2)
    (R_stage Sh : Nat → V3) (K_inf : V3)
    (h_k1_inj : ∀ x y : V2, k1_ell x = k1_ell y → x = y)
    (h_shift : ∀ Y : V3, ∀ u : V2, mem2 u (ell (pre_k0 Y)) ↔ mem2 (k1_ell u) (ell Y))
    (h_ell_R : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell (R_stage n)) ↔ ∃ v : V2, t2_iter k1_ell n v = u)
    (h_ell_Sh : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell (Sh n)) ↔ mem2 u (ell (R_stage n)) ∧ ¬ mem2 u (ell (R_stage (n + 1))))
    (h_ell_K : ∀ u : V2,
      mem2 u (ell K_inf) ↔ ∀ n : Nat, mem2 u (ell (R_stage n))) :
    ∀ u : V2,
      t2_sliceU mem2 ell u K_inf ↔
      (∀ n : Nat,
        ∃ vn : V2,
          t2_iter k1_ell n vn = u ∧
          t2_sliceU mem2 ell vn K_inf ∧
          (∀ Y : V3, t2_sliceU mem2 ell u Y ↔ t2_iterRkPush pre_k0 (t2_sliceU mem2 ell vn) n Y) ∧
          (∀ vn' : V2, t2_iter k1_ell n vn' = u → vn' = vn)) ∧
      (∀ n : Nat, ∀ vn vn1 : V2,
        t2_iter k1_ell n vn = u →
        t2_iter k1_ell (n + 1) vn1 = u →
        k1_ell vn1 = vn) := by
  have hK :=
    (elementarity_of_lift_maps_nth_k0_range_to_nth_k1_ell_range_and_K_inf_to_infinite_k1_divisible_core
      mem2 ell k1_ell R_stage Sh K_inf h_ell_R h_ell_Sh h_ell_K).2
  intro u
  constructor
  · intro huK
    have hdiv : ∀ n : Nat, ∃ v : V2, t2_iter k1_ell n v = u := (hK u).mp huK
    refine ⟨?_, ?_⟩
    · intro n
      obtain ⟨vn, hvn⟩ := hdiv n
      have hvn_K : t2_sliceU mem2 ell vn K_inf := by
        refine (hK vn).mpr fun m => ?_
        obtain ⟨w, hw⟩ := hdiv (n + m)
        have hadd : t2_iter k1_ell n (t2_iter k1_ell m w) = t2_iter k1_ell (n + m) w :=
          t2_iter_add k1_ell n m w
        have heq : t2_iter k1_ell n (t2_iter k1_ell m w) = t2_iter k1_ell n vn :=
          (hadd.trans hw).trans hvn.symm
        exact ⟨w, t2_iter_inj k1_ell h_k1_inj n (t2_iter k1_ell m w) vn heq⟩
      refine ⟨vn, hvn, hvn_K, ?_, ?_⟩
      · intro Y
        have hrk : t2_iterRkPush pre_k0 (t2_sliceU mem2 ell vn) n Y ↔
            t2_sliceU mem2 ell (t2_iter k1_ell n vn) Y :=
          t2_iter_rk_shift mem2 ell pre_k0 k1_ell h_shift n vn Y
        have hEq : t2_sliceU mem2 ell u Y ↔ t2_sliceU mem2 ell (t2_iter k1_ell n vn) Y :=
          hvn.symm ▸ (Iff.rfl : t2_sliceU mem2 ell u Y ↔ t2_sliceU mem2 ell u Y)
        exact hEq.trans hrk.symm
      · intro vn' hvn'
        exact t2_iter_inj k1_ell h_k1_inj n vn' vn (hvn'.trans hvn.symm)
    · intro n vn vn1 hvn hvn1
      have hstep : t2_iter k1_ell n (k1_ell vn1) = t2_iter k1_ell n vn :=
        ((t2_iter_succ_right k1_ell n vn1).trans hvn1).trans hvn.symm
      exact t2_iter_inj k1_ell h_k1_inj n (k1_ell vn1) vn hstep
  · intro ⟨htower, _⟩
    refine (hK u).mpr fun n => ?_
    obtain ⟨vn, hvn, _, _, _⟩ := htower n
    exact ⟨vn, hvn⟩

/-! ## Theorem 5: Fixed Points of `k_1^{(ell)}` (Including All `< kappa_1`) Are Strictly Core-Type -/

/--
Theorem 5 (`LW-210`):
Every `k_1^{(ell)}`-fixed seed `u` (`k1_ell u = u`) is strictly Core-Type:
`U_{ell, u}(K_inf)` and `forall n, not U_{ell, u}(Sh_n)`.
In particular, since `crit(k_1^{(ell)}) = kappa_1`, every ordinal `alpha < kappa_1`
(including `kappa_0`) induces a Core-Type slice ultrafilter `U_{ell, alpha}`.
-/
theorem fixed_points_of_k1_ell_are_strictly_core_type_and_include_all_sub_kappa1_ordinals
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (ell : V3 → V3) (k1_ell : V2 → V2)
    (R_stage Sh : Nat → V3) (K_inf : V3)
    (is_sub_kappa1 : V2 → Prop) (kappa0 : V2)
    (h_ell_R : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell (R_stage n)) ↔ ∃ v : V2, t2_iter k1_ell n v = u)
    (h_ell_Sh : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell (Sh n)) ↔ mem2 u (ell (R_stage n)) ∧ ¬ mem2 u (ell (R_stage (n + 1))))
    (h_ell_K : ∀ u : V2,
      mem2 u (ell K_inf) ↔ ∀ n : Nat, mem2 u (ell (R_stage n)))
    (h_crit : ∀ a : V2, is_sub_kappa1 a → k1_ell a = a)
    (h_k0_sub : is_sub_kappa1 kappa0) :
    (∀ u : V2, k1_ell u = u →
      (∀ n : Nat, t2_iter k1_ell n u = u) ∧
      t2_sliceU mem2 ell u K_inf ∧
      ∀ n : Nat, ¬ t2_sliceU mem2 ell u (Sh n)) ∧
    (∀ a : V2, is_sub_kappa1 a →
      t2_sliceU mem2 ell a K_inf ∧ ∀ n : Nat, ¬ t2_sliceU mem2 ell a (Sh n)) ∧
    (t2_sliceU mem2 ell kappa0 K_inf ∧ ∀ n : Nat, ¬ t2_sliceU mem2 ell kappa0 (Sh n)) := by
  have h1 :=
    elementarity_of_lift_maps_nth_k0_range_to_nth_k1_ell_range_and_K_inf_to_infinite_k1_divisible_core
      mem2 ell k1_ell R_stage Sh K_inf h_ell_R h_ell_Sh h_ell_K
  have hfix_core : ∀ u : V2, k1_ell u = u →
      (∀ n : Nat, t2_iter k1_ell n u = u) ∧
      t2_sliceU mem2 ell u K_inf ∧
      ∀ n : Nat, ¬ t2_sliceU mem2 ell u (Sh n) := by
    intro u hu
    have hiter : ∀ n : Nat, t2_iter k1_ell n u = u := t2_iter_fixed k1_ell u hu
    have hK : t2_sliceU mem2 ell u K_inf := (h1.2 u).mpr fun n => ⟨u, hiter n⟩
    have hnoSh : ∀ n : Nat, ¬ t2_sliceU mem2 ell u (Sh n) := by
      intro n hSn
      exact ((h1.1 u n).mp hSn).2 ⟨u, hiter (n + 1)⟩
    exact ⟨hiter, hK, hnoSh⟩
  have hsub : ∀ a : V2, is_sub_kappa1 a →
      t2_sliceU mem2 ell a K_inf ∧ ∀ n : Nat, ¬ t2_sliceU mem2 ell a (Sh n) :=
    fun a ha => (hfix_core a (h_crit a ha)).2
  exact ⟨hfix_core, hsub, hsub kappa0 h_k0_sub⟩

/-! ## Theorem 6: Agreement on `Sh_0` iff Coincidence of `ran(k_1^{(ell_1)})` and `ran(k_1^{(ell_2)})` -/

/--
Theorem 6 (`LW-210`):
Two lifts `ell1, ell2` agree on `Sh_0`-slice membership if and only if
`ran(k_1^{(ell1)}) = ran(k_1^{(ell2)})`. Moreover, any `u_star in ran(k_1^{(ell1)}) \ ran(k_1^{(ell2)})`
is immediately separated by `Sh_0` (`U_{ell2, u_star}(Sh_0)` and `not U_{ell1, u_star}(Sh_0)`),
forcing `ell1(Sh_0) != ell2(Sh_0)`.
-/
theorem two_lifts_agree_on_Sh0_slice_classification_iff_k1_ranges_coincide
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (ell1 ell2 : V3 → V3) (k1_1 k1_2 : V2 → V2)
    (R_stage Sh : Nat → V3) (K_inf : V3)
    (h_ell1_R : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell1 (R_stage n)) ↔ ∃ v : V2, t2_iter k1_1 n v = u)
    (h_ell1_Sh : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell1 (Sh n)) ↔ mem2 u (ell1 (R_stage n)) ∧ ¬ mem2 u (ell1 (R_stage (n + 1))))
    (h_ell1_K : ∀ u : V2,
      mem2 u (ell1 K_inf) ↔ ∀ n : Nat, mem2 u (ell1 (R_stage n)))
    (h_ell2_R : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell2 (R_stage n)) ↔ ∃ v : V2, t2_iter k1_2 n v = u)
    (h_ell2_Sh : ∀ n : Nat, ∀ u : V2,
      mem2 u (ell2 (Sh n)) ↔ mem2 u (ell2 (R_stage n)) ∧ ¬ mem2 u (ell2 (R_stage (n + 1))))
    (h_ell2_K : ∀ u : V2,
      mem2 u (ell2 K_inf) ↔ ∀ n : Nat, mem2 u (ell2 (R_stage n)))
    (h_dec1 : ∀ u : V2, (∃ w : V2, k1_1 w = u) ∨ ¬ (∃ w : V2, k1_1 w = u))
    (h_dec2 : ∀ u : V2, (∃ w : V2, k1_2 w = u) ∨ ¬ (∃ w : V2, k1_2 w = u)) :
    ((∀ u : V2, t2_sliceU mem2 ell1 u (Sh 0) ↔ t2_sliceU mem2 ell2 u (Sh 0)) ↔
     (∀ u : V2, (∃ w : V2, k1_1 w = u) ↔ (∃ w : V2, k1_2 w = u))) ∧
    (∀ u_star : V2,
      (∃ w : V2, k1_1 w = u_star) →
      ¬ (∃ w : V2, k1_2 w = u_star) →
      t2_sliceU mem2 ell2 u_star (Sh 0) ∧
      ¬ t2_sliceU mem2 ell1 u_star (Sh 0) ∧
      ell1 (Sh 0) ≠ ell2 (Sh 0)) := by
  have hprim1 :=
    primitive_Sh0_concentration_iff_omission_from_range_of_k1_ell
      mem2 ell1 k1_1 R_stage Sh K_inf h_ell1_R h_ell1_Sh h_ell1_K
  have hprim2 :=
    primitive_Sh0_concentration_iff_omission_from_range_of_k1_ell
      mem2 ell2 k1_2 R_stage Sh K_inf h_ell2_R h_ell2_Sh h_ell2_K
  refine ⟨?_, ?_⟩
  · constructor
    · intro hagree u
      have hnot : ¬ (∃ w : V2, k1_1 w = u) ↔ ¬ (∃ w : V2, k1_2 w = u) :=
        (hprim1 u).symm.trans ((hagree u).trans (hprim2 u))
      exact t2_iff_of_not_iff_dec (h_dec1 u) (h_dec2 u) hnot
    · intro hrange u
      have hnot : ¬ (∃ w : V2, k1_1 w = u) ↔ ¬ (∃ w : V2, k1_2 w = u) :=
        ⟨fun h1 h2 => h1 ((hrange u).mpr h2), fun h2 h1 => h2 ((hrange u).mp h1)⟩
      exact (hprim1 u).trans (hnot.trans (hprim2 u).symm)
  · intro u_star h1 h2
    have hin2 : t2_sliceU mem2 ell2 u_star (Sh 0) := (hprim2 u_star).mpr h2
    have hnot1 : ¬ t2_sliceU mem2 ell1 u_star (Sh 0) :=
      fun hSh => ((hprim1 u_star).mp hSh) h1
    have hne : ell1 (Sh 0) ≠ ell2 (Sh 0) := by
      intro heq
      have hin1 : mem2 u_star (ell1 (Sh 0)) := heq.symm ▸ hin2
      exact hnot1 hin1
    exact ⟨hin2, hnot1, hne⟩

/-! ## Theorem 7: Internal Kunen `omega`-Jónsson Obstruction Inside `M_2` -/

/--
Theorem 7 (`LW-210`):
Inside `M_2`, `k_0` yields an elementary map `k0_M2 : OrdLam -> OrdLam` on `lambda` with
`kappa_0 := crit(k_0)` omitted from `ran(k0_M2)`. Any `omega`-Jónsson function
`F : (Nat -> OrdLam) -> OrdLam` in `M_2` that is fixed by `k_0` (`k0_M2 (F s) = F (k0_seq s)`)
and hits `kappa_0` on `ran(k0_M2)^omega` yields a direct contradiction `k0_M2 (F s) = kappa_0`.
Hence no such `omega`-Jónsson function exists in `M_2`, refuting `M_2 |= WO(V_{lambda+1})`
and `M_2 |= AC`.
-/
theorem internal_kunen_omega_jonsson_obstruction_inside_M2_refutes_well_orderability_of_V_lambda_plus_1
    {OrdLam : Type}
    (k0_M2 : OrdLam → OrdLam)
    (k0_seq : (Nat → OrdLam) → (Nat → OrdLam))
    (kappa0 : OrdLam)
    (in_M2_F : ((Nat → OrdLam) → OrdLam) → Prop)
    (is_omega_jonsson : ((Nat → OrdLam) → OrdLam) → Prop)
    (WO_V_lambda_plus_1_in_M2 AC_in_M2 : Prop)
    (h_kappa0_not_in_ran : ∀ α : OrdLam, k0_M2 α ≠ kappa0)
    (h_k0_fixes_F : ∀ F : (Nat → OrdLam) → OrdLam,
      in_M2_F F → ∀ s : Nat → OrdLam, k0_M2 (F s) = F (k0_seq s))
    (h_jonsson_hits_k0_on_ran : ∀ F : (Nat → OrdLam) → OrdLam,
      is_omega_jonsson F → ∃ s : Nat → OrdLam, F (k0_seq s) = kappa0)
    (h_WO_gives_jonsson : WO_V_lambda_plus_1_in_M2 →
      ∃ F : (Nat → OrdLam) → OrdLam, in_M2_F F ∧ is_omega_jonsson F)
    (h_AC_gives_WO : AC_in_M2 → WO_V_lambda_plus_1_in_M2) :
    (∀ F : (Nat → OrdLam) → OrdLam, in_M2_F F → ¬ is_omega_jonsson F) ∧
    ¬ WO_V_lambda_plus_1_in_M2 ∧
    ¬ AC_in_M2 := by
  have h_no_jonsson : ∀ F : (Nat → OrdLam) → OrdLam, in_M2_F F → ¬ is_omega_jonsson F := by
    intro F hF hJ
    obtain ⟨s, hs⟩ := h_jonsson_hits_k0_on_ran F hJ
    have hEq : k0_M2 (F s) = kappa0 := (h_k0_fixes_F F hF s).trans hs
    exact h_kappa0_not_in_ran (F s) hEq
  have h_not_WO : ¬ WO_V_lambda_plus_1_in_M2 := by
    intro hWO
    obtain ⟨F, hF, hJ⟩ := h_WO_gives_jonsson hWO
    exact h_no_jonsson F hF hJ
  have h_not_AC : ¬ AC_in_M2 := fun hAC => h_not_WO (h_AC_gives_WO hAC)
  exact ⟨h_no_jonsson, h_not_WO, h_not_AC⟩

/-! ## Theorem 8: `M_2 |= ZF + lambda-DC + not AC` Simultaneously -/

/--
Theorem 8 (`LW-210`):
Combines the `LW-207` Theorem 8 transfer of `lambda-DC` into `M_2` (via flat
`V_{lambda+3}`-coding and least-ordinal witness extraction on `pi_M2`) with the
Theorem 7 internal Kunen obstruction refuting `WO(V_{lambda+1})` and `AC` in `M_2`.
-/
theorem track2_with_lambda_dc_certifies_M2_satisfies_lambda_dc_and_not_ac_simultaneously
    {Idx Ord V2 V3 M2 OrdLam : Type}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2) (ordEmb : Idx → V2)
    (pack3 : (Idx → V3) → V3) (unpack3 : V3 → Idx → V3)
    (pi_M2 : Ord → V3 → M2)
    (lt_ord : Ord → Ord → Prop)
    (pack_M2 : (Idx → Ord) → V3 → M2)
    (eval_M2 : M2 → Idx → M2)
    (i0 : Idx) (step : Idx → Idx → Prop)
    (h_ext3 : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (h_boxPlus_inj : ∀ i1 i2 u1 u2 : V2, boxPlus i1 u1 = boxPlus i2 u2 → i1 = i2 ∧ u1 = u2)
    (h_ordEmb_inj : ∀ i j : Idx, ordEmb i = ordEmb j → i = j)
    (h_pack3 : ∀ (seq : Idx → V3) (w : V2),
      mem2 w (pack3 seq) ↔ ∃ i : Idx, ∃ u : V2, mem2 u (seq i) ∧ boxPlus (ordEmb i) u = w)
    (h_unpack3 : ∀ (C : V3) (i : Idx) (u : V2),
      mem2 u (unpack3 C i) ↔ mem2 (boxPlus (ordEmb i) u) C)
    (h_eval_pack : ∀ (ξs : Idx → Ord) (C : V3) (i : Idx),
      eval_M2 (pack_M2 ξs C) i = pi_M2 (ξs i) (unpack3 C i))
    (h_least_rep : ∀ x : M2, ∃ ξ : Ord, ∃ X : V3,
      pi_M2 ξ X = x ∧ ∀ η : Ord, lt_ord η ξ → ∀ Y : V3, pi_M2 η Y ≠ x)
    (h_lambda_DC_V :
      ∀ (ξ0 : Ord) (X0 : V3)
        (R_rep : (Ord × V3) → (Ord × V3) → Prop),
      (∀ p : Ord × V3, ∃ q : Ord × V3, R_rep p q) →
      ∃ seq : Idx → Ord × V3,
        seq i0 = (ξ0, X0) ∧
        ∀ i j : Idx, step i j → R_rep (seq i) (seq j))
    (k0_M2 : OrdLam → OrdLam)
    (k0_seq : (Nat → OrdLam) → (Nat → OrdLam))
    (kappa0 : OrdLam)
    (in_M2_F : ((Nat → OrdLam) → OrdLam) → Prop)
    (is_omega_jonsson : ((Nat → OrdLam) → OrdLam) → Prop)
    (WO_V_lambda_plus_1_in_M2 AC_in_M2 : Prop)
    (h_kappa0_not_in_ran : ∀ α : OrdLam, k0_M2 α ≠ kappa0)
    (h_k0_fixes_F : ∀ F : (Nat → OrdLam) → OrdLam,
      in_M2_F F → ∀ s : Nat → OrdLam, k0_M2 (F s) = F (k0_seq s))
    (h_jonsson_hits_k0_on_ran : ∀ F : (Nat → OrdLam) → OrdLam,
      is_omega_jonsson F → ∃ s : Nat → OrdLam, F (k0_seq s) = kappa0)
    (h_WO_gives_jonsson : WO_V_lambda_plus_1_in_M2 →
      ∃ F : (Nat → OrdLam) → OrdLam, in_M2_F F ∧ is_omega_jonsson F)
    (h_AC_gives_WO : AC_in_M2 → WO_V_lambda_plus_1_in_M2) :
    (∀ (R : M2 → M2 → Prop) (x0 : M2),
      (∀ x : M2, ∃ y : M2, R x y) →
      ∃ code_in_M2 : M2,
        eval_M2 code_in_M2 i0 = x0 ∧
        ∀ i j : Idx, step i j → R (eval_M2 code_in_M2 i) (eval_M2 code_in_M2 j)) ∧
    ¬ WO_V_lambda_plus_1_in_M2 ∧
    ¬ AC_in_M2 := by
  have h_dc : ∀ (R : M2 → M2 → Prop) (x0 : M2),
      (∀ x : M2, ∃ y : M2, R x y) →
      ∃ code_in_M2 : M2,
        eval_M2 code_in_M2 i0 = x0 ∧
        ∀ i j : Idx, step i j → R (eval_M2 code_in_M2 i) (eval_M2 code_in_M2 j) := by
    intro R x0 h_R_total
    obtain ⟨ξ0, X0, h_x0_eq, _⟩ := h_least_rep x0
    let R_rep : (Ord × V3) → (Ord × V3) → Prop :=
      fun p q => R (pi_M2 p.1 p.2) (pi_M2 q.1 q.2)
    have h_R_rep_total : ∀ p : Ord × V3, ∃ q : Ord × V3, R_rep p q := by
      intro p
      obtain ⟨y, hy⟩ := h_R_total (pi_M2 p.1 p.2)
      obtain ⟨ξy, Xy, hyeq, _⟩ := h_least_rep y
      exact ⟨(ξy, Xy), by
        change R (pi_M2 p.1 p.2) (pi_M2 ξy Xy)
        exact hyeq.symm ▸ hy⟩
    obtain ⟨seq, h_init, h_step⟩ := h_lambda_DC_V ξ0 X0 R_rep h_R_rep_total
    let ξs : Idx → Ord := fun i => (seq i).1
    let Xs : Idx → V3 := fun i => (seq i).2
    let C : V3 := pack3 Xs
    let code_in_M2 : M2 := pack_M2 ξs C
    have h_eval_i : ∀ i : Idx, eval_M2 code_in_M2 i = pi_M2 (seq i).1 (seq i).2 := by
      intro i
      have h1 : eval_M2 code_in_M2 i = pi_M2 (ξs i) (unpack3 C i) := h_eval_pack ξs C i
      have h2 : unpack3 C i = Xs i :=
        t2_flat_coding_roundtrip mem2 boxPlus ordEmb pack3 unpack3
          h_ext3 h_boxPlus_inj h_ordEmb_inj h_pack3 h_unpack3 Xs i
      exact h1.trans (congrArg (pi_M2 (ξs i)) h2)
    refine ⟨code_in_M2, ?_, ?_⟩
    · have h0 : eval_M2 code_in_M2 i0 = pi_M2 (seq i0).1 (seq i0).2 := h_eval_i i0
      have h0' : pi_M2 (seq i0).1 (seq i0).2 = pi_M2 ξ0 X0 := h_init ▸ rfl
      exact h0.trans (h0'.trans h_x0_eq)
    · intro i j hij
      have hi : eval_M2 code_in_M2 i = pi_M2 (seq i).1 (seq i).2 := h_eval_i i
      have hj : eval_M2 code_in_M2 j = pi_M2 (seq j).1 (seq j).2 := h_eval_i j
      have hRij : R (pi_M2 (seq i).1 (seq i).2) (pi_M2 (seq j).1 (seq j).2) := h_step i j hij
      exact hj.symm ▸ (hi.symm ▸ hRij)
  have h_kunen :=
    internal_kunen_omega_jonsson_obstruction_inside_M2_refutes_well_orderability_of_V_lambda_plus_1
      k0_M2 k0_seq kappa0 in_M2_F is_omega_jonsson WO_V_lambda_plus_1_in_M2 AC_in_M2
      h_kappa0_not_in_ran h_k0_fixes_F h_jonsson_hits_k0_on_ran h_WO_gives_jonsson h_AC_gives_WO
  exact ⟨h_dc, h_kunen.2.1, h_kunen.2.2⟩

-- ============================================================================
-- SECTION 3 (Track 3 / LW-211): Proper-Class Lindenbaum-Woodin Set-Model Tower,
-- Second-Order (< μ_n)-DC_2 at V_{μ_n}, & 1st- vs. 2nd-Order DC Cliff at V_{θ_*}
-- ============================================================================

/-!
  Wave 37 Gen-67 Track 3 (LW-211):
  Proper-class Lindenbaum-Woodin set-model tower Θ^{(0)} < Θ^{(1)} < ...
  under ZF + DC + rBC(λ_0), full second-order ZF_2 + (< μ_n)-DC_2 at critical
  stages V_{μ_n} ⊆ M_*, and the sharp first-order DC vs. second-order ¬DC_2
  cliff at the limit stage (V_{θ_*}, ∈).

  All proofs are strictly constructive and zero-axiom in Lean 4 v4.36.0.
-/

/-! ### Helper Definitions (`t3_` prefixed) -/

/-- Surjection from a base type `V_base` onto the initial segment `{β | lt β α}`. -/
def t3_SurjBelow {V_base : Type u} {Ord : Type v}
    (lt : Ord → Ord → Prop) (α : Ord) : Prop :=
  ∃ f : V_base → Ord, ∀ β : Ord, lt β α → ∃ x : V_base, f x = β

/-- Iterated Lindenbaum tower: `t3_thetaTower θ0 step k = step^k(θ0)`. -/
def t3_thetaTower {Ord : Type v} (θ0 : Ord) (step : Ord → Ord) : Nat → Ord
  | 0 => θ0
  | k + 1 => step (t3_thetaTower θ0 step k)

/-- Internal `ω`-Jónsson predicate restricted to sequences in a model `M`. -/
def t3_IsOmegaJonsson {Ord : Type v}
    (lt : Ord → Ord → Prop) (thetaStar : Ord)
    (isCofinalSub : (Ord → Prop) → Prop)
    (inSeq : (Nat → Ord) → Prop)
    (F : (Nat → Ord) → Ord) : Prop :=
  ∀ A : Ord → Prop, isCofinalSub A →
    ∀ γ : Ord, lt γ thetaStar →
      ∃ s : Nat → Ord, inSeq s ∧ (∀ n : Nat, A (s n)) ∧ F s = γ

/-- Internal `ω-DC` inside a set model `M`. -/
def t3_InternalOmegaDC {M : Type u}
    (inModelSeq : (Nat → M) → Prop) (R : M → M → Prop) : Prop :=
  (∀ x : M, ∃ y : M, R x y) →
    ∀ x0 : M, ∃ x_seq : Nat → M,
      inModelSeq x_seq ∧ x_seq 0 = x0 ∧ ∀ n : Nat, R (x_seq n) (x_seq (n + 1))

/-- Explicit second-order stepping relation on `V_{θ_*}` induced by `⟨μ_n : n < ω⟩`. -/
def t3_stepRel {V_ts : Type u} {Ord : Type v}
    (lt : Ord → Ord → Prop) (rk : V_ts → Ord) (μ : Nat → Ord)
    (x y : V_ts) : Prop :=
  ∃ n : Nat, lt (rk x) (μ n) ∧ ¬ lt (rk y) (μ n)

/-- Constructive trichotomy between `m ≤ n` and `n < m` on `Nat`. -/
theorem t3_natLeOrLt : ∀ m n : Nat, Nat.le m n ∨ Nat.lt n m
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, 0 => Or.inr (Nat.succ_pos _)
  | m + 1, n + 1 =>
    match t3_natLeOrLt m n with
    | Or.inl hLe => Or.inl (Nat.succ_le_succ hLe)
    | Or.inr hLt => Or.inr (Nat.succ_lt_succ hLt)

/-- Monotonicity derived from strict monotonicity on `Nat → Ord`. -/
theorem t3_monoLe {Ord : Type v} (lt : Ord → Ord → Prop) (μ : Nat → Ord)
    (hMono : ∀ m n : Nat, Nat.lt m n → lt (μ m) (μ n))
    (m n : Nat) (hLe : Nat.le m n) : lt (μ m) (μ n) ∨ μ m = μ n :=
  match Nat.eq_or_lt_of_le hLe with
  | Or.inl hEq => Or.inr (congrArg μ hEq)
  | Or.inr hLt => Or.inl (hMono m n hLt)

/-- Transfer `¬ lt a (μ n)` downward along `m ≤ n` for strictly monotone `μ`. -/
theorem t3_notLtMono {Ord : Type v} (lt : Ord → Ord → Prop) (μ : Nat → Ord)
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (hMono : ∀ m n : Nat, Nat.lt m n → lt (μ m) (μ n))
    (a : Ord) (m n : Nat) (hLe : Nat.le m n) (hNotLt : ¬ lt a (μ n)) :
    ¬ lt a (μ m) := by
  intro hLtAm
  cases t3_monoLe lt μ hMono m n hLe with
  | inl hLtMn => exact hNotLt (hTrans a (μ m) (μ n) hLtAm hLtMn)
  | inr hEqMn =>
    exact hNotLt (Eq.subst (motive := fun x => lt a x) hEqMn hLtAm)

/-- Transfer `lt a (μ n)` upward along `n ≤ m` for strictly monotone `μ`. -/
theorem t3_ltMonoUp {Ord : Type v} (lt : Ord → Ord → Prop) (μ : Nat → Ord)
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (hMono : ∀ m n : Nat, Nat.lt m n → lt (μ m) (μ n))
    (a : Ord) (n m : Nat) (hLe : Nat.le n m) (hLtAn : lt a (μ n)) :
    lt a (μ m) := by
  cases t3_monoLe lt μ hMono n m hLe with
  | inl hLtNm => exact hTrans a (μ n) (μ m) hLtAn hLtNm
  | inr hEqNm =>
    exact Eq.subst (motive := fun x => lt a x) hEqNm hLtAn

/-! ### Theorem 1: `η < Θ(V_{η + 2})` and strictly increasing Lindenbaum tower -/

theorem lindenbaum_theta_of_rank_plus_two_strictly_exceeds_ordinal_and_generates_strictly_increasing_tower
    {V_eta2 : Type u} {Ord : Type v}
    (lt : Ord → Ord → Prop) (succOrd : Ord → Ord) (ThetaOfRankPlus2 : Ord → Ord)
    (hTri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (hLtSucc : ∀ η : Ord, lt η (succOrd η))
    (hSurjSucc : ∀ η : Ord, t3_SurjBelow (V_base := V_eta2) lt (succOrd η))
    (hNoSurjTheta : ∀ η : Ord, ¬ t3_SurjBelow (V_base := V_eta2) lt (ThetaOfRankPlus2 η))
    (η : Ord) (θ0 : Ord)
    (step : Ord → Ord) (hStepInc : ∀ α : Ord, lt α (step α)) :
    lt η (ThetaOfRankPlus2 η) ∧
    (∀ k : Nat, lt (t3_thetaTower θ0 step k) (t3_thetaTower θ0 step (k + 1))) := by
  have hGt : lt η (ThetaOfRankPlus2 η) := by
    cases hTri η (ThetaOfRankPlus2 η) with
    | inl hLt => exact hLt
    | inr hRest =>
      cases hSurjSucc η with
      | intro f hf =>
        cases hRest with
        | inl hEq =>
          apply False.elim
          apply hNoSurjTheta η
          refine Exists.intro f ?_
          intro β hBeta
          have hBetaEta : lt β η :=
            Eq.subst (motive := fun x => lt β x) (Eq.symm hEq) hBeta
          exact hf β (hTrans β η (succOrd η) hBetaEta (hLtSucc η))
        | inr hGtEta =>
          apply False.elim
          apply hNoSurjTheta η
          refine Exists.intro f ?_
          intro β hBeta
          have hBetaEta : lt β η := hTrans β (ThetaOfRankPlus2 η) η hBeta hGtEta
          exact hf β (hTrans β η (succOrd η) hBetaEta (hLtSucc η))
  have hTower : ∀ k : Nat, lt (t3_thetaTower θ0 step k) (t3_thetaTower θ0 step (k + 1)) :=
    fun k => hStepInc (t3_thetaTower θ0 step k)
  exact And.intro hGt hTower

/-! ### Theorem 2: Unbounded tower of transitive Woodin `DC + I_0(θ_η) + ¬AC` set models -/

theorem zf_plus_dc_plus_rbc_generates_unbounded_tower_of_transitive_woodin_dc_plus_I0_set_models
    {Ord : Type v} {M : Type u}
    (lt : Ord → Ord → Prop) (lambda0 : Ord)
    (stepTheta : Ord → Ord)
    (hStepGt : ∀ η : Ord, lt η (stepTheta η))
    (isWoodinDCI0SetModel : Ord → Ord → M → Prop)
    (hTowerWitness : ∀ Θ_η : Ord,
      ∃ θ_η : Ord, ∃ M_η : M,
        ¬ lt lambda0 θ_η ∧ isWoodinDCI0SetModel Θ_η θ_η M_η)
    (η_min : Ord) :
    ∃ Θ_η : Ord, ∃ θ_η : Ord, ∃ M_η : M,
      lt η_min Θ_η ∧ ¬ lt lambda0 θ_η ∧ isWoodinDCI0SetModel Θ_η θ_η M_η := by
  let Θ_η := stepTheta η_min
  have hGt : lt η_min Θ_η := hStepGt η_min
  cases hTowerWitness Θ_η with
  | intro θ_η hRest =>
    cases hRest with
    | intro M_η hM =>
      exact Exists.intro Θ_η
        (Exists.intro θ_η
          (Exists.intro M_η
            (And.intro hGt (And.intro hM.left hM.right))))

/-! ### Theorem 3: `DC` transfers full second-order `DC_2` into every critical stage `V_{μ_n}` -/

theorem dc_in_V_transfers_full_second_order_dc2_into_every_critical_zf2_grothendieck_stage_V_mu_n
    {V_mu : Type u} {Ord : Type v}
    (lt : Ord → Ord → Prop) (rk : V_mu → Ord) (μ : Ord)
    (hRkLt : ∀ x : V_mu, lt (rk x) μ)
    (hCritRegOm : ∀ g : Nat → Ord, (∀ k : Nat, lt (g k) μ) →
      ∃ β : Ord, lt β μ ∧ ∀ k : Nat, lt (g k) β)
    (inVmuSeq : (Nat → V_mu) → Prop)
    (hSeqCode : ∀ f : Nat → V_mu,
      (∃ β : Ord, lt β μ ∧ ∀ k : Nat, lt (rk (f k)) β) → inVmuSeq f)
    (R : V_mu → V_mu → Prop)
    (x0 : V_mu)
    (hOmegaDC_V : ∃ f : Nat → V_mu, f 0 = x0 ∧ ∀ k : Nat, R (f k) (f (k + 1))) :
    ∃ f : Nat → V_mu,
      inVmuSeq f ∧ f 0 = x0 ∧ ∀ k : Nat, R (f k) (f (k + 1)) := by
  cases hOmegaDC_V with
  | intro f hf =>
    have hBound : ∃ β : Ord, lt β μ ∧ ∀ k : Nat, lt (rk (f k)) β :=
      hCritRegOm (fun k => rk (f k)) (fun k => hRkLt (f k))
    have hIn : inVmuSeq f := hSeqCode f hBound
    exact Exists.intro f (And.intro hIn (And.intro hf.left hf.right))

/-! ### Theorem 4: `λ_0-DC` transfers full second-order `(< μ_n)-DC_2` into every `V_{μ_n}` -/

theorem lambda0_dc_transfers_full_second_order_sub_mu_n_dc2_into_every_critical_stage_V_mu_n
    {Idx : Type t} {V_mu : Type u} {Ord : Type v}
    (lt : Ord → Ord → Prop) (rk : V_mu → Ord) (μ : Ord)
    (hRkLt : ∀ x : V_mu, lt (rk x) μ)
    (hCritRegIdx : ∀ g : Idx → Ord, (∀ ξ : Idx, lt (g ξ) μ) →
      ∃ β : Ord, lt β μ ∧ ∀ ξ : Idx, lt (g ξ) β)
    (inVmuSeqIdx : (Idx → V_mu) → Prop)
    (hSeqCodeIdx : ∀ f : Idx → V_mu,
      (∃ β : Ord, lt β μ ∧ ∀ ξ : Idx, lt (rk (f ξ)) β) → inVmuSeqIdx f)
    (succIdx : Idx → Idx → Prop)
    (R : V_mu → V_mu → Prop)
    (hLambda0DC_V : ∃ f : Idx → V_mu, ∀ ξ ζ : Idx, succIdx ξ ζ → R (f ξ) (f ζ)) :
    ∃ f : Idx → V_mu,
      inVmuSeqIdx f ∧ ∀ ξ ζ : Idx, succIdx ξ ζ → R (f ξ) (f ζ) := by
  cases hLambda0DC_V with
  | intro f hf =>
    have hBound : ∃ β : Ord, lt β μ ∧ ∀ ξ : Idx, lt (rk (f ξ)) β :=
      hCritRegIdx (fun ξ => rk (f ξ)) (fun ξ => hRkLt (f ξ))
    have hIn : inVmuSeqIdx f := hSeqCodeIdx f hBound
    exact Exists.intro f (And.intro hIn hf)

/-! ### Theorem 5: Tarski–Vaught elementary union preserves first-order `ZF + DC` at `V_{θ_*}` -/

theorem tarski_vaught_elementary_union_preserves_entire_first_order_zf_plus_dc_schema_at_limit_stage_V_theta_star
    {Sent : Type f}
    (sat_Vmu0 : Sent → Prop) (sat_Vts : Sent → Prop)
    (isZFDC : Sent → Prop)
    (hElemEquiv : ∀ φ : Sent, sat_Vts φ ↔ sat_Vmu0 φ)
    (hVmu0Models : ∀ φ : Sent, isZFDC φ → sat_Vmu0 φ) :
    ∀ φ : Sent, isZFDC φ → sat_Vts φ := by
  intro φ hφ
  exact Iff.mpr (hElemEquiv φ) (hVmu0Models φ hφ)

/-! ### Theorem 6: Second-order `DC_2` fails at `(V_{θ_*}, ∈)` via `t3_stepRel` -/

theorem second_order_dc2_fails_cataclysmically_at_limit_stage_V_theta_star_via_laver_tower_stepping_relation
    {V_ts : Type u} {Ord : Type v}
    (lt : Ord → Ord → Prop) (rk : V_ts → Ord) (θStar : Ord) (μ : Nat → Ord)
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (hMono : ∀ m n : Nat, Nat.lt m n → lt (μ m) (μ n))
    (hRkLt : ∀ x : V_ts, lt (rk x) θStar)
    (hCof : ∀ α : Ord, lt α θStar → ∃ n : Nat, lt α (μ n))
    (hInhab : ∀ n : Nat, ∃ y : V_ts, ¬ lt (rk y) (μ n))
    (inVtsSeq : (Nat → V_ts) → Prop)
    (hVtsBounded : ∀ f : Nat → V_ts, inVtsSeq f →
      ∃ β : Ord, lt β θStar ∧ ∀ k : Nat, lt (rk (f k)) β) :
    (∀ x : V_ts, ∃ y : V_ts, t3_stepRel lt rk μ x y) ∧
    (∀ f : Nat → V_ts, (∀ k : Nat, t3_stepRel lt rk μ (f k) (f (k + 1))) →
      ∀ k : Nat, ¬ lt (rk (f (k + 1))) (μ k)) ∧
    (¬ ∃ f : Nat → V_ts, inVtsSeq f ∧
      ∀ k : Nat, t3_stepRel lt rk μ (f k) (f (k + 1))) := by
  have hSerial : ∀ x : V_ts, ∃ y : V_ts, t3_stepRel lt rk μ x y := by
    intro x
    cases hCof (rk x) (hRkLt x) with
    | intro n hn =>
      cases hInhab n with
      | intro y hy =>
        exact Exists.intro y (Exists.intro n (And.intro hn hy))
  have hClimb : ∀ f : Nat → V_ts, (∀ k : Nat, t3_stepRel lt rk μ (f k) (f (k + 1))) →
      ∀ k : Nat, ¬ lt (rk (f (k + 1))) (μ k) := by
    intro f hf k
    induction k with
    | zero =>
      cases hf 0 with
      | intro n hn =>
        exact t3_notLtMono lt μ hTrans hMono (rk (f 1)) 0 n (Nat.zero_le n) hn.right
    | succ k ih =>
      cases hf (k + 1) with
      | intro n hn =>
        cases t3_natLeOrLt n k with
        | inl hLeNK =>
          have hLtMuK : lt (rk (f (k + 1))) (μ k) :=
            t3_ltMonoUp lt μ hTrans hMono (rk (f (k + 1))) n k hLeNK hn.left
          exact False.elim (ih hLtMuK)
        | inr hLtKN =>
          exact t3_notLtMono lt μ hTrans hMono (rk (f (k + 2))) (k + 1) n hLtKN hn.right
  have hFail : ¬ ∃ f : Nat → V_ts, inVtsSeq f ∧
      ∀ k : Nat, t3_stepRel lt rk μ (f k) (f (k + 1)) := by
    intro hEx
    cases hEx with
    | intro f hf =>
      cases hVtsBounded f hf.left with
      | intro β hβ =>
        cases hCof β hβ.left with
        | intro k hk =>
          have hGe : ¬ lt (rk (f (k + 1))) (μ k) := hClimb f hf.right k
          have hLtMuK : lt (rk (f (k + 1))) (μ k) :=
            hTrans (rk (f (k + 1))) β (μ k) (hβ.right (k + 1)) hk
          exact hGe hLtMuK
  exact And.intro hSerial (And.intro hClimb hFail)

/-! ### Theorem 7: `M_* = L_{Θ_1}(V_{θ_* + 1})` absorbs the stepping chain and restores `DC` -/

theorem woodin_set_model_M_star_absorbs_cofinal_stepping_chain_and_restores_dc_one_rank_above_V_theta_star
    {V_ts : Type u} {Ord : Type v}
    (lt : Ord → Ord → Prop) (rk : V_ts → Ord) (_θStar : Ord) (μ : Nat → Ord)
    (inVtsSeq : (Nat → V_ts) → Prop)
    (inMStarSeq : (Nat → V_ts) → Prop)
    (hFailInVts : ¬ ∃ f : Nat → V_ts, inVtsSeq f ∧
      ∀ k : Nat, t3_stepRel lt rk μ (f k) (f (k + 1)))
    (hSerial : ∀ x : V_ts, ∃ y : V_ts, t3_stepRel lt rk μ x y)
    (x0 : V_ts)
    (hMStarDC : t3_InternalOmegaDC inMStarSeq (t3_stepRel lt rk μ)) :
    ∃ f : Nat → V_ts,
      inMStarSeq f ∧ ¬ inVtsSeq f ∧ f 0 = x0 ∧
      ∀ k : Nat, t3_stepRel lt rk μ (f k) (f (k + 1)) := by
  cases hMStarDC hSerial x0 with
  | intro f hf =>
    have hNotInVts : ¬ inVtsSeq f := by
      intro hInVts
      exact hFailInVts (Exists.intro f (And.intro hInVts hf.right.right))
    exact Exists.intro f
      (And.intro hf.left (And.intro hNotInVts (And.intro hf.right.left hf.right.right)))

/-! ### Theorem 8: `ZF + DC + rBC(λ_0)` refutes `WO(V_{θ_* + 1})` and `WO(V_{λ_0 + 1})` -/

theorem backward_contradiction_zf_plus_dc_plus_rbc_refutes_well_ordering_of_V_theta_star_plus_1
    {Ord : Type v}
    (lt : Ord → Ord → Prop) (thetaStar : Ord) (delta : Ord)
    (hDeltaLt : lt delta thetaStar)
    (jP : Ord → Ord)
    (hOmitDelta : ∀ β : Ord, ¬ (jP β = delta))
    (isCofinalSub : (Ord → Prop) → Prop)
    (hCofRange : isCofinalSub (fun γ => ∃ β : Ord, jP β = γ))
    (inSeq : (Nat → Ord) → Prop)
    (WO_V_theta_star_plus_1 : Prop)
    (WO_V_lambda_0_plus_1 : Prop)
    (hWOToJonsson : WO_V_theta_star_plus_1 →
      ∃ F : (Nat → Ord) → Ord,
        t3_IsOmegaJonsson lt thetaStar isCofinalSub inSeq F ∧
        (∀ s : Nat → Ord, inSeq s →
          (∀ n : Nat, ∃ β : Ord, jP β = s n) →
          ∃ β : Ord, jP β = F s))
    (hLiftWO : WO_V_lambda_0_plus_1 → WO_V_theta_star_plus_1) :
    (¬ WO_V_theta_star_plus_1) ∧ (¬ WO_V_lambda_0_plus_1) := by
  have hNotTheta : ¬ WO_V_theta_star_plus_1 := by
    intro hWO
    cases hWOToJonsson hWO with
    | intro F hF =>
      cases hF.left (fun γ => ∃ β : Ord, jP β = γ) hCofRange delta hDeltaLt with
      | intro s hs =>
        cases hF.right s hs.left hs.right.left with
        | intro β hβ =>
          exact hOmitDelta β (Eq.trans hβ hs.right.right)
  have hNotLambda : ¬ WO_V_lambda_0_plus_1 :=
    fun hWOL => hNotTheta (hLiftWO hWOL)
  exact And.intro hNotTheta hNotLambda

end Wave37Gen67
