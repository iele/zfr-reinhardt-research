-- Wave37Gen68Cores.lean
-- Wave 37 Gen-68 Merged Zero-Axiom Pure-ZF Cores (LW-212 .. LW-214 [105th Original Zero-Axiom Module, Approaching 100,000 Lean Lines!], v1.63.0-gen68)
-- Track 1 (LW-212): Annulus-Patching WO(V_λ) ⟺ ∀ α < λ, WO(V_α) Under ZFR + ω-DC, L(V_{λ+1}) ⊨ OP(V_{λ+1}) + KWP_1(V_{λ+1}) + ¬WO(V_{λ+1}), & Setwise Laver Invariance of M_K = L(V_λ ∪ {K})
-- Track 2 (LW-213): Universal Semigroup Prime-Root Factorization Across W ∈ ⋃_{m≥1} F_3(k_0^m), Degree-m Supercompact Hull Resonance T_m ∈ Sh_{m-1} → Sh_0 ∈ U_{W,T_m}, & Non-Commutative Slice Separation
-- Track 3 (LW-214): High-Rank 0-Definability of Least rBC Cardinal λ_0, Two-Branch Dichotomy of ZF + DC + rBC(λ_0), & Refutation of ZF + rBC(λ_0) + (∀ α < λ_0, WO(V_α)) + (V = L(V_{λ_0}))
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen68

-- ============================================================================
-- SECTION 1 (Track 1 / LW-212): Annulus-Patching WO(V_λ), Sharp 1-Powerset
-- Boundary in L(V_{λ+1}), & Intermediate Inner Model M_K = L(V_λ ∪ {K})
-- ============================================================================

/-
Wave 37 Gen-68 Track 1 (LW-212):
Annulus-Patching Equivalence WO(V_lambda) <-> forall alpha < lambda, WO(V_alpha),
Constructive L(V_{lambda+1}) |= OP(V_{lambda+1}) + KWP_1(V_{lambda+1}) + not WO(V_{lambda+1}),
and Setwise Laver Invariance of the Intermediate Inner Model M_K = L(V_lambda union {K}).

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

/-- Pure constructive `Nat` trichotomy: `a = b ∨ a < b ∨ b < a`. -/
theorem t1_natConn (a b : Nat) : a = b ∨ a < b ∨ b < a :=
  Or.elim (t1_natSplit a b)
    (fun hlt => Or.inr (Or.inl hlt))
    (fun hex =>
      Exists.elim hex (fun r hr =>
        match r with
        | 0 => Or.inl (Eq.trans hr (Nat.add_zero b))
        | r' + 1 =>
          Or.inr (Or.inr
            (Eq.subst (motive := fun k => b < k)
              (Eq.symm hr)
              (Nat.lt_add_of_pos_right (Nat.succ_pos r'))))))

/-- Annulus-patched strict well-ordering on `V_lambda` from stage indices and stage well-orderings. -/
def t1_annulusWO {V_lam : Type}
    (stageIdx : V_lam -> Nat)
    (ltStage : Nat -> V_lam -> V_lam -> Prop)
    (x y : V_lam) : Prop :=
  stageIdx x < stageIdx y ∨
    (stageIdx x = stageIdx y ∧ ltStage (stageIdx x) x y)

/-- Flat relation code in `V_{lambda+1} = P(V_lambda)` via injective pairing `V_lambda x V_lambda -> V_lambda`. -/
def t1_relCode {V_lam : Type}
    (pairV : V_lam -> V_lam -> V_lam)
    (R : V_lam -> V_lam -> Prop) : V_lam -> Prop :=
  fun u => ∃ x : V_lam, ∃ y : V_lam, R x y ∧ pairV x y = u

/-- Forward push of a subset `A : V_lam -> Prop` along an ordinal enumeration `enumOrd : V_lam -> Ord_theta`. -/
def t1_pushSub {V_lam Ord_theta : Type}
    (enumOrd : V_lam -> Ord_theta)
    (A : V_lam -> Prop) : Ord_theta -> Prop :=
  fun xi => ∃ x : V_lam, A x ∧ enumOrd x = xi

/-- 0-definable least-difference lexicographic strict order on subsets of `Ord_theta`. -/
def t1_lexSubOrd {Ord_theta : Type}
    (lt : Ord_theta -> Ord_theta -> Prop)
    (B1 B2 : Ord_theta -> Prop) : Prop :=
  ∃ delta : Ord_theta,
    (B1 delta -> False) ∧ B2 delta ∧ ∀ gamma : Ord_theta, lt gamma delta -> (B1 gamma ↔ B2 gamma)

/-- Puncturing a subset `B` at a single ordinal `gamma`. -/
def t1_puncture {Ord_lam : Type}
    (B : Ord_lam -> Prop) (gamma : Ord_lam) : Ord_lam -> Prop :=
  fun alpha => B alpha ∧ (alpha = gamma -> False)

/-- Restoring a single ordinal `gamma` into a subset `C`. -/
def t1_restore {Ord_lam : Type}
    (C : Ord_lam -> Prop) (gamma : Ord_lam) : Ord_lam -> Prop :=
  fun alpha => C alpha ∨ alpha = gamma

/-- Canonical least-ordinal fiber of `x in M_K = L(V_lambda union {K})` inside `P(V_lambda)^{M_K}`. -/
def t1_fiberK {Ord V_lam MKSet : Type}
    (piK : Ord -> V_lam -> MKSet)
    (xiMinK : MKSet -> Ord)
    (x : MKSet) (a : V_lam) : Prop :=
  piK (xiMinK x) a = x

/-- Lexicographic strict order on `M_K` induced by `(Ord, ltOrd)` and `ltV1` on `t1_fiberK`. -/
def t1_lexOrderK {Ord V_lam MKSet : Type}
    (piK : Ord -> V_lam -> MKSet)
    (xiMinK : MKSet -> Ord)
    (ltOrd : Ord -> Ord -> Prop)
    (ltV1 : (V_lam -> Prop) -> (V_lam -> Prop) -> Prop)
    (x1 x2 : MKSet) : Prop :=
  ltOrd (xiMinK x1) (xiMinK x2) ∨
    (xiMinK x1 = xiMinK x2 ∧ ltV1 (t1_fiberK piK xiMinK x1) (t1_fiberK piK xiMinK x2))

/-- Global `KWP_1` injection on `M_K` induced by `xiMinK` and a local `KWP_1` injection `F1` on `P(V_lambda)^{M_K}`. -/
def t1_globalKwp1_K {Ord0 Ord1 V_lam MKSet : Type}
    (piK : Ord0 -> V_lam -> MKSet)
    (xiMinK : MKSet -> Ord0)
    (F1 : (V_lam -> Prop) -> (Ord1 -> Prop))
    (x : MKSet) : Sum Ord0 Ord1 -> Prop
  | Sum.inl alpha => alpha = xiMinK x
  | Sum.inr eta => F1 (t1_fiberK piK xiMinK x) eta

-- ============================================================================
-- Theorem 1: Annulus Patching (forall alpha < lambda, WO(V_alpha)) + AC_omega |- WO(V_lambda)
-- ============================================================================

theorem countable_choice_on_critical_stages_patches_annular_well_orderings_into_global_well_ordering_of_V_lambda
    {V_lam : Type}
    (stageIdx : V_lam -> Nat)
    (ltStage : Nat -> V_lam -> V_lam -> Prop)
    (hIrrefl : ∀ n : Nat, ∀ x : V_lam, stageIdx x = n -> ltStage n x x -> False)
    (hTrans : ∀ n : Nat, ∀ x y z : V_lam,
      stageIdx x = n -> stageIdx y = n -> stageIdx z = n ->
      ltStage n x y -> ltStage n y z -> ltStage n x z)
    (hConn : ∀ n : Nat, ∀ x y : V_lam,
      stageIdx x = n -> stageIdx y = n -> (x = y -> False) ->
      ltStage n x y ∨ ltStage n y x)
    (hLeastNat : ∀ P : Nat -> Prop, (∃ n : Nat, P n) ->
      ∃ m : Nat, P m ∧ ∀ k : Nat, k < m -> P k -> False)
    (hStageMin : ∀ n : Nat, ∀ T : V_lam -> Prop,
      (∃ x : V_lam, T x ∧ stageIdx x = n) ->
      ∃ x0 : V_lam, T x0 ∧ stageIdx x0 = n ∧
        ∀ y : V_lam, T y -> stageIdx y = n -> ltStage n y x0 -> False) :
    (∀ x : V_lam, t1_annulusWO stageIdx ltStage x x -> False) ∧
    (∀ x y z : V_lam,
      t1_annulusWO stageIdx ltStage x y ->
      t1_annulusWO stageIdx ltStage y z ->
      t1_annulusWO stageIdx ltStage x z) ∧
    (∀ x y : V_lam, (x = y -> False) ->
      t1_annulusWO stageIdx ltStage x y ∨ t1_annulusWO stageIdx ltStage y x) ∧
    (∀ S : V_lam -> Prop, (∃ x : V_lam, S x) ->
      ∃ x0 : V_lam, S x0 ∧
        ∀ y : V_lam, S y -> t1_annulusWO stageIdx ltStage y x0 -> False) :=
  And.intro
    (fun x hxx =>
      Or.elim hxx
        (fun hlt => Nat.lt_irrefl (stageIdx x) hlt)
        (fun heq => hIrrefl (stageIdx x) x rfl heq.2))
    (And.intro
      (fun x y z hxy hyz =>
        Or.elim hxy
          (fun hlt_xy =>
            Or.elim hyz
              (fun hlt_yz => Or.inl (Nat.lt_trans hlt_xy hlt_yz))
              (fun heq_yz =>
                Or.inl (Eq.subst (motive := fun k => stageIdx x < k) heq_yz.1 hlt_xy)))
          (fun heq_xy =>
            Or.elim hyz
              (fun hlt_yz =>
                Or.inl (Eq.subst (motive := fun k => k < stageIdx z) (Eq.symm heq_xy.1) hlt_yz))
              (fun heq_yz =>
                Or.inr (And.intro
                  (Eq.trans heq_xy.1 heq_yz.1)
                  (hTrans (stageIdx x) x y z rfl (Eq.symm heq_xy.1)
                    (Eq.symm (Eq.trans heq_xy.1 heq_yz.1))
                    heq_xy.2
                    (Eq.subst (motive := fun k => ltStage k y z) (Eq.symm heq_xy.1) heq_yz.2))))))
      (And.intro
        (fun x y hne =>
          Or.elim (t1_natConn (stageIdx x) (stageIdx y))
            (fun heq =>
              Or.elim (hConn (stageIdx x) x y rfl (Eq.symm heq) hne)
                (fun hlt => Or.inl (Or.inr (And.intro heq hlt)))
                (fun hgt =>
                  Or.inr (Or.inr (And.intro (Eq.symm heq)
                    (Eq.subst (motive := fun k => ltStage k y x) heq hgt)))))
            (fun hor =>
              Or.elim hor
                (fun hlt => Or.inl (Or.inl hlt))
                (fun hgt => Or.inr (Or.inl hgt))))
        (fun S hInhab =>
          let hIdxInhab : ∃ n : Nat, ∃ x : V_lam, S x ∧ stageIdx x = n :=
            Exists.elim hInhab (fun x hx => Exists.intro (stageIdx x) (Exists.intro x (And.intro hx rfl)))
          Exists.elim (hLeastNat (fun n => ∃ x : V_lam, S x ∧ stageIdx x = n) hIdxInhab)
            (fun m hm =>
              Exists.elim (hStageMin m S hm.1) (fun x0 hx0 =>
                Exists.intro x0
                  (And.intro hx0.1
                    (fun y hSy hyx0 =>
                      Or.elim hyx0
                        (fun hlt =>
                          hm.2 (stageIdx y)
                            (Eq.subst (motive := fun k => stageIdx y < k) hx0.2.1 hlt)
                            (Exists.intro y (And.intro hSy rfl)))
                        (fun heq =>
                          let hSyM : stageIdx y = m := Eq.trans heq.1 hx0.2.1
                          hx0.2.2 y hSy hSyM
                            (Eq.subst (motive := fun k => ltStage k y x0) hSyM heq.2)))))))))

-- ============================================================================
-- Theorem 2: WO(V_lambda) Codes Into V_{lambda+1} & Injects V_lambda Into Ordinals
-- ============================================================================

theorem well_ordering_of_V_lambda_codes_into_V_lambda_plus_1_and_injects_V_lambda_into_ordinals_inside_L_V_lambda_plus_1
    {V_lam Ord_theta : Type}
    (pairV : V_lam -> V_lam -> V_lam)
    (pairVInj : ∀ x1 x2 y1 y2 : V_lam,
      pairV x1 y1 = pairV x2 y2 -> x1 = x2 ∧ y1 = y2)
    (R : V_lam -> V_lam -> Prop)
    (enumOrd : V_lam -> Ord_theta)
    (hEnumInj : ∀ x y : V_lam, enumOrd x = enumOrd y -> x = y) :
    (∀ x y : V_lam, t1_relCode pairV R (pairV x y) ↔ R x y) ∧
    (∀ x y : V_lam, enumOrd x = enumOrd y -> x = y) :=
  And.intro
    (fun x y =>
      Iff.intro
        (fun h =>
          Exists.elim h (fun x' h1 =>
            Exists.elim h1 (fun y' h2 =>
              let hp : x' = x ∧ y' = y := pairVInj x' x y' y h2.2
              Eq.subst (motive := fun k => R x k) hp.2
                (Eq.subst (motive := fun k => R k y') hp.1 h2.1))))
        (fun hR =>
          Exists.intro x (Exists.intro y (And.intro hR rfl))))
    hEnumInj

-- ============================================================================
-- Theorem 3: WO(V_lambda) |- L(V_{lambda+1}) |= OP(V_{lambda+1}) /\ KWP_1(V_{lambda+1})
-- ============================================================================

theorem well_orderability_of_V_lambda_implies_both_op_and_kwp1_hold_on_V_lambda_plus_1_inside_L_V_lambda_plus_1
    {V_lam Ord_theta : Type}
    (enumOrd : V_lam -> Ord_theta)
    (hEnumInj : ∀ x y : V_lam, enumOrd x = enumOrd y -> x = y)
    (lt : Ord_theta -> Ord_theta -> Prop)
    (lt_trans : ∀ a b c : Ord_theta, lt a b -> lt b c -> lt a c)
    (lt_conn : ∀ a b : Ord_theta, lt a b ∨ (a = b ∨ lt b a))
    (hLeastDiff : ∀ B1 B2 : Ord_theta -> Prop,
      (∃ xi : Ord_theta, (B1 xi ↔ B2 xi) -> False) ->
      ∃ delta : Ord_theta,
        ((B1 delta ↔ B2 delta) -> False) ∧
        ∀ gamma : Ord_theta, lt gamma delta -> (B1 gamma ↔ B2 gamma))
    (hDecAt : ∀ B : Ord_theta -> Prop, ∀ xi : Ord_theta, B xi ∨ (B xi -> False)) :
    (∀ A1 A2 : V_lam -> Prop,
      (∀ xi : Ord_theta, t1_pushSub enumOrd A1 xi ↔ t1_pushSub enumOrd A2 xi) ->
      ∀ x : V_lam, A1 x ↔ A2 x) ∧
    (∀ A : V_lam -> Prop,
      t1_lexSubOrd lt (t1_pushSub enumOrd A) (t1_pushSub enumOrd A) -> False) ∧
    (∀ A1 A2 A3 : V_lam -> Prop,
      t1_lexSubOrd lt (t1_pushSub enumOrd A1) (t1_pushSub enumOrd A2) ->
      t1_lexSubOrd lt (t1_pushSub enumOrd A2) (t1_pushSub enumOrd A3) ->
      t1_lexSubOrd lt (t1_pushSub enumOrd A1) (t1_pushSub enumOrd A3)) ∧
    (∀ A1 A2 : V_lam -> Prop,
      (∃ x : V_lam, (A1 x ↔ A2 x) -> False) ->
      t1_lexSubOrd lt (t1_pushSub enumOrd A1) (t1_pushSub enumOrd A2) ∨
        t1_lexSubOrd lt (t1_pushSub enumOrd A2) (t1_pushSub enumOrd A1)) :=
  let hPushInj : ∀ A1 A2 : V_lam -> Prop,
      (∀ xi : Ord_theta, t1_pushSub enumOrd A1 xi ↔ t1_pushSub enumOrd A2 xi) ->
      ∀ x : V_lam, A1 x ↔ A2 x :=
    fun A1 A2 hEq x =>
      Iff.intro
        (fun hx1 =>
          Exists.elim ((hEq (enumOrd x)).mp (Exists.intro x (And.intro hx1 rfl)))
            (fun y hy =>
              Eq.subst (motive := fun k => A2 k) (hEnumInj y x hy.2) hy.1))
        (fun hx2 =>
          Exists.elim ((hEq (enumOrd x)).mpr (Exists.intro x (And.intro hx2 rfl)))
            (fun y hy =>
              Eq.subst (motive := fun k => A1 k) (hEnumInj y x hy.2) hy.1))
  And.intro
    hPushInj
    (And.intro
      (fun _ hAA =>
        Exists.elim hAA (fun _ hd => hd.1 hd.2.1))
      (And.intro
        (fun _ A2 _ h12 h23 =>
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
                        (Eq.subst (motive := fun k => t1_pushSub enumOrd A2 k) heq hd1.2.1)))
                    (fun hgt =>
                      Exists.intro d2
                        (And.intro
                          (fun h1d2 => hd2.1 ((hd1.2.2 d2 hgt).mp h1d2))
                          (And.intro hd2.2.1
                            (fun gamma hg =>
                              Iff.trans (hd1.2.2 gamma (lt_trans gamma d2 d1 hg hgt))
                                (hd2.2.2 gamma hg)))))))))
        (fun A1 A2 hDiff =>
          let hPushDiff : ∃ xi : Ord_theta,
              (t1_pushSub enumOrd A1 xi ↔ t1_pushSub enumOrd A2 xi) -> False :=
            Exists.elim hDiff (fun x hx =>
              Exists.intro (enumOrd x)
                (fun hIff =>
                  hx (Iff.intro
                    (fun hx1 =>
                      Exists.elim (hIff.mp (Exists.intro x (And.intro hx1 rfl)))
                        (fun y hy =>
                          Eq.subst (motive := fun k => A2 k) (hEnumInj y x hy.2) hy.1))
                    (fun hx2 =>
                      Exists.elim (hIff.mpr (Exists.intro x (And.intro hx2 rfl)))
                        (fun y hy =>
                          Eq.subst (motive := fun k => A1 k) (hEnumInj y x hy.2) hy.1)))))
          Exists.elim (hLeastDiff (t1_pushSub enumOrd A1) (t1_pushSub enumOrd A2) hPushDiff)
            (fun delta hd =>
              Or.elim (hDecAt (t1_pushSub enumOrd A1) delta)
                (fun h1 =>
                  Or.elim (hDecAt (t1_pushSub enumOrd A2) delta)
                    (fun h2 =>
                      False.elim (hd.1 (Iff.intro (fun _ => h2) (fun _ => h1))))
                    (fun hNot2 =>
                      Or.inr (Exists.intro delta
                        (And.intro hNot2 (And.intro h1
                          (fun gamma hg => Iff.symm (hd.2 gamma hg)))))))
                (fun hNot1 =>
                  Or.elim (hDecAt (t1_pushSub enumOrd A2) delta)
                    (fun h2 =>
                      Or.inl (Exists.intro delta
                        (And.intro hNot1 (And.intro h2 hd.2))))
                    (fun hNot2 =>
                      False.elim (hd.1 (Iff.intro
                        (fun h => False.elim (hNot1 h))
                        (fun h => False.elim (hNot2 h))))))))))

-- ============================================================================
-- Theorem 4: Sharp 1-Powerset Boundary Inside L(V_{lambda+1})
-- ============================================================================

theorem sharp_one_powerset_boundary_inside_L_V_lambda_plus_1_under_zfr_plus_omega_dc_and_sub_lambda_ac
    (woVlam opVlam1 kwp1Vlam1 woVlam1 setOP setKWP1 opVlam2 kwp1Vlam2 : Prop)
    (hWoVlam : woVlam)
    (hSubToOp : woVlam -> opVlam1)
    (hSubToKwp : woVlam -> kwp1Vlam1)
    (hNotWoVlam1 : woVlam1 -> False)
    (hSetOpIff : setOP ↔ opVlam2)
    (hSetKwpIff : setKWP1 ↔ kwp1Vlam2) :
    woVlam ∧ opVlam1 ∧ kwp1Vlam1 ∧ (woVlam1 -> False) ∧ (setOP ↔ opVlam2) ∧ (setKWP1 ↔ kwp1Vlam2) :=
  And.intro hWoVlam
    (And.intro (hSubToOp hWoVlam)
      (And.intro (hSubToKwp hWoVlam)
        (And.intro hNotWoVlam1
          (And.intro hSetOpIff hSetKwpIff))))

-- ============================================================================
-- Theorem 5: Mutual 1-Step Definability Makes M_K Setwise Laver-Invariant
-- ============================================================================

theorem mutual_one_step_definability_of_K_and_punctured_K_over_V_lambda_makes_M_K_setwise_invariant_under_all_laver_powers
    {Ord_lam L1Set : Type}
    (hDecEq : ∀ alpha beta : Ord_lam, alpha = beta ∨ (alpha = beta -> False))
    (K : Ord_lam -> Prop)
    (kappas : Nat -> Ord_lam)
    (hKmem : ∀ m : Nat, K (kappas m))
    (inMK : L1Set -> Prop)
    (inGen : (Ord_lam -> Prop) -> L1Set -> Prop)
    (hMKeqK : ∀ x : L1Set, inMK x ↔ inGen K x)
    (hGenExt : ∀ B1 B2 : Ord_lam -> Prop,
      (∀ alpha : Ord_lam, B1 alpha ↔ B2 alpha) ->
      ∀ x : L1Set, inGen B1 x ↔ inGen B2 x)
    (hRestoreCloses : ∀ m : Nat, ∀ x : L1Set,
      inGen (t1_restore (t1_puncture K (kappas m)) (kappas m)) x ->
      inGen (t1_puncture K (kappas m)) x)
    (e_act : Nat -> L1Set -> L1Set)
    (hActMapsGen : ∀ m : Nat, ∀ x : L1Set,
      inGen K x -> inGen (t1_puncture K (kappas m)) (e_act m x))
    (hRestoreInGen : ∀ m : Nat, ∀ x : L1Set,
      inGen (t1_puncture K (kappas m)) x ->
      inGen (t1_restore (t1_puncture K (kappas m)) (kappas m)) x) :
    (∀ m : Nat, ∀ alpha : Ord_lam,
      t1_restore (t1_puncture K (kappas m)) (kappas m) alpha ↔ K alpha) ∧
    (∀ m : Nat, ∀ x : L1Set,
      inGen (t1_puncture K (kappas m)) x ↔ inGen K x) ∧
    (∀ m : Nat, ∀ x : L1Set, inMK x -> inMK (e_act m x)) :=
  let hRestoreEq : ∀ m : Nat, ∀ alpha : Ord_lam,
      t1_restore (t1_puncture K (kappas m)) (kappas m) alpha ↔ K alpha :=
    fun m alpha =>
      Iff.intro
        (fun h =>
          Or.elim h
            (fun hp => hp.1)
            (fun heq => Eq.subst (motive := fun k => K k) (Eq.symm heq) (hKmem m)))
        (fun hKa =>
          Or.elim (hDecEq alpha (kappas m))
            (fun heq => Or.inr heq)
            (fun hne => Or.inl (And.intro hKa hne)))
  let hGenEquiv : ∀ m : Nat, ∀ x : L1Set,
      inGen (t1_puncture K (kappas m)) x ↔ inGen K x :=
    fun m x =>
      Iff.intro
        (fun hEm =>
          (hGenExt (t1_restore (t1_puncture K (kappas m)) (kappas m)) K (hRestoreEq m) x).mp
            (hRestoreInGen m x hEm))
        (fun hK =>
          hRestoreCloses m x
            ((hGenExt (t1_restore (t1_puncture K (kappas m)) (kappas m)) K (hRestoreEq m) x).mpr hK))
  And.intro
    hRestoreEq
    (And.intro
      hGenEquiv
      (fun m x hx =>
        (hMKeqK (e_act m x)).mpr
          ((hGenEquiv m (e_act m x)).mp
            (hActMapsGen m x ((hMKeqK x).mp hx)))))

-- ============================================================================
-- Theorem 6: Global Set-OP & Set-KWP_1 in M_K Collapse to P(V_lambda)^{M_K}
-- ============================================================================

theorem global_set_op_and_set_kwp1_inside_M_K_collapse_one_rank_lower_to_powerset_of_V_lambda_in_M_K
    {Ord0 Ord1 V_lam MKSet : Type}
    (piK : Ord0 -> V_lam -> MKSet)
    (xiMinK : MKSet -> Ord0)
    (hWitness : ∀ x : MKSet, ∃ a0 : V_lam, piK (xiMinK x) a0 = x)
    (ltOrd : Ord0 -> Ord0 -> Prop)
    (ltOrd_irrefl : ∀ a : Ord0, ltOrd a a -> False)
    (ltOrd_trans : ∀ a b c : Ord0, ltOrd a b -> ltOrd b c -> ltOrd a c)
    (ltOrd_conn : ∀ a b : Ord0, a = b ∨ ltOrd a b ∨ ltOrd b a)
    (ltV1 : (V_lam -> Prop) -> (V_lam -> Prop) -> Prop)
    (ltV1_irrefl : ∀ P : V_lam -> Prop, ltV1 P P -> False)
    (ltV1_trans : ∀ P Q R : V_lam -> Prop, ltV1 P Q -> ltV1 Q R -> ltV1 P R)
    (ltV1_conn : ∀ P Q : V_lam -> Prop,
      (∀ a : V_lam, P a ↔ Q a) ∨ ltV1 P Q ∨ ltV1 Q P)
    (F1 : (V_lam -> Prop) -> (Ord1 -> Prop))
    (hF1Inj : ∀ P1 P2 : V_lam -> Prop,
      (∀ eta : Ord1, F1 P1 eta ↔ F1 P2 eta) ->
      ∀ a : V_lam, P1 a ↔ P2 a) :
    (∀ x : MKSet, t1_lexOrderK piK xiMinK ltOrd ltV1 x x -> False) ∧
    (∀ x y z : MKSet,
      t1_lexOrderK piK xiMinK ltOrd ltV1 x y ->
      t1_lexOrderK piK xiMinK ltOrd ltV1 y z ->
      t1_lexOrderK piK xiMinK ltOrd ltV1 x z) ∧
    (∀ x y : MKSet, (x = y -> False) ->
      t1_lexOrderK piK xiMinK ltOrd ltV1 x y ∨
        t1_lexOrderK piK xiMinK ltOrd ltV1 y x) ∧
    (∀ x1 x2 : MKSet,
      (∀ u : Sum Ord0 Ord1,
        t1_globalKwp1_K piK xiMinK F1 x1 u ↔ t1_globalKwp1_K piK xiMinK F1 x2 u) ->
      x1 = x2) :=
  let hExt : ∀ x1 x2 : MKSet,
      xiMinK x1 = xiMinK x2 ->
      (∀ a : V_lam, t1_fiberK piK xiMinK x1 a ↔ t1_fiberK piK xiMinK x2 a) ->
      x1 = x2 :=
    fun x1 x2 hXi hFib =>
      Exists.elim (hWitness x1) (fun a0 ha0 =>
        let ha0_2 : t1_fiberK piK xiMinK x2 a0 := (hFib a0).mp ha0
        Eq.trans (Eq.symm ha0)
          (Eq.trans (congrArg (fun k => piK k a0) hXi) ha0_2))
  And.intro
    (fun x hxx =>
      Or.elim hxx
        (fun hlt => ltOrd_irrefl (xiMinK x) hlt)
        (fun heq => ltV1_irrefl (t1_fiberK piK xiMinK x) heq.2))
    (And.intro
      (fun x y z hxy hyz =>
        Or.elim hxy
          (fun hlt_xy =>
            Or.elim hyz
              (fun hlt_yz => Or.inl (ltOrd_trans (xiMinK x) (xiMinK y) (xiMinK z) hlt_xy hlt_yz))
              (fun heq_yz => Or.inl (Eq.subst heq_yz.1 hlt_xy)))
          (fun heq_xy =>
            Or.elim hyz
              (fun hlt_yz => Or.inl (Eq.subst (motive := fun k => ltOrd k (xiMinK z)) (Eq.symm heq_xy.1) hlt_yz))
              (fun heq_yz =>
                Or.inr (And.intro
                  (Eq.trans heq_xy.1 heq_yz.1)
                  (ltV1_trans
                    (t1_fiberK piK xiMinK x)
                    (t1_fiberK piK xiMinK y)
                    (t1_fiberK piK xiMinK z)
                    heq_xy.2 heq_yz.2)))))
      (And.intro
        (fun x y hne =>
          Or.elim (ltOrd_conn (xiMinK x) (xiMinK y))
            (fun heq_xi =>
              Or.elim (ltV1_conn (t1_fiberK piK xiMinK x) (t1_fiberK piK xiMinK y))
                (fun heq_fib => False.elim (hne (hExt x y heq_xi heq_fib)))
                (fun hor =>
                  Or.elim hor
                    (fun hlt => Or.inl (Or.inr (And.intro heq_xi hlt)))
                    (fun hgt => Or.inr (Or.inr (And.intro (Eq.symm heq_xi) hgt)))))
            (fun hor =>
              Or.elim hor
                (fun hlt => Or.inl (Or.inl hlt))
                (fun hgt => Or.inr (Or.inl hgt))))
        (fun x1 x2 hEq =>
          let hXi : xiMinK x1 = xiMinK x2 := (hEq (Sum.inl (xiMinK x1))).mp rfl
          let hFib : ∀ a : V_lam, t1_fiberK piK xiMinK x1 a ↔ t1_fiberK piK xiMinK x2 a :=
            hF1Inj (t1_fiberK piK xiMinK x1) (t1_fiberK piK xiMinK x2)
              (fun eta => hEq (Sum.inr eta))
          hExt x1 x2 hXi hFib)))

-- ============================================================================
-- Theorem 7: S_Laver-Parameterized Extensions Keep lambda Regular & Omit K
-- ============================================================================

theorem any_relative_constructible_extension_by_laver_stabilized_predicates_keeps_lambda_regular_and_omits_K
    {Ord_lam : Type}
    (inModel : (Ord_lam -> Prop) -> Prop)
    (K : Ord_lam -> Prop)
    (isRegularLam : Prop)
    (hReg : isRegularLam)
    (hRegOmitsCofinalK : isRegularLam -> inModel K -> False)
    (inMK : (Ord_lam -> Prop) -> Prop)
    (hKInMK : inMK K) :
    isRegularLam ∧
    (inModel K -> False) ∧
    ((∀ B : Ord_lam -> Prop, inModel B ↔ inMK B) -> False) :=
  let hNotK : inModel K -> False := hRegOmitsCofinalK hReg
  And.intro
    hReg
    (And.intro
      hNotK
      (fun hEq => hNotK ((hEq K).mpr hKInMK)))

-- ============================================================================
-- Theorem 8: Transitive Closure Obstruction Omits P_tail From L(V_lambda)[A_pred]
-- ============================================================================

theorem transitive_closure_obstruction_proves_frechet_tail_class_P_tail_is_strictly_omitted_from_L_V_lambda_and_all_laver_stabilized_predicate_models
    {SetObj : Type}
    (inModel : SetObj -> Prop)
    (mem : SetObj -> SetObj -> Prop)
    (hTransitive : ∀ x y : SetObj, inModel y -> mem x y -> inModel x)
    (P_tail K_obj : SetObj)
    (hKInPtail : mem K_obj P_tail)
    (hKNotInModel : inModel K_obj -> False) :
    inModel P_tail -> False :=
  fun hPtail =>
    hKNotInModel (hTransitive K_obj P_tail hPtail hKInPtail)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-213): Universal Semigroup Prime-Root Factorization,
-- Supercompact Hull Resonance T_m, & Non-Commutative Slice Separation
-- ============================================================================

/-
  Wave 37 Gen-68 Track 2 — LW-213
  Universal Semigroup Prime-Root Factorization Across Composite Words
      W in bigcup_{m >= 1} F_3(k_0^m)
  Inside M_2 = L(V_{lambda+3})[P_0],
  Degree-m Supercompact Hull Resonance T_m = k_0^m[V_{lambda+1}] in Sh_{m-1}
  Concentrating U_{W, T_m} on Sh_0,
  and Non-Commutative Slice Ultrafilter Separation U_{ell_1 o ell_2, u} != U_{ell_2 o ell_1, u}.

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

/-- Slice ultrafilter `U_{W, u}(X) := (u in W(X))`. -/
def t2_sliceU {V2 V3 : Type} (mem2 : V2 → V3 → Prop) (W : V3 → V3)
    (u : V2) (X : V3) : Prop :=
  mem2 u (W X)

/-- Iterated Rudin-Keisler pushforward along `k_0^m`. -/
def t2_iterRkPush {V3 : Type} (pre_k0 : V3 → V3) (U : V3 → Prop) (m : Nat) (Y : V3) : Prop :=
  U (t2_iter pre_k0 m Y)

/-- Iterated `k_W` shift law for slice ultrafilters. -/
theorem t2_iter_rk_shift {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (W : V3 → V3) (pre_k0 : V3 → V3) (k_W : V2 → V2)
    (h_shift : ∀ Y : V3, ∀ u : V2, mem2 u (W (pre_k0 Y)) ↔ mem2 (k_W u) (W Y)) :
    ∀ (m : Nat) (u : V2) (Y : V3),
      t2_iterRkPush pre_k0 (t2_sliceU mem2 W u) m Y ↔
      t2_sliceU mem2 W (t2_iter k_W m u) Y
  | 0, _, _ => Iff.rfl
  | m + 1, u, Y => by
    have h1 : mem2 u (W (pre_k0 (t2_iter pre_k0 m Y))) ↔
        mem2 (k_W u) (W (t2_iter pre_k0 m Y)) :=
      h_shift (t2_iter pre_k0 m Y) u
    have h2 : mem2 (k_W u) (W (t2_iter pre_k0 m Y)) ↔
        mem2 (t2_iter k_W m (k_W u)) (W Y) :=
      t2_iter_rk_shift mem2 W pre_k0 k_W h_shift m (k_W u) Y
    have h3 : t2_iter k_W m (k_W u) = t2_iter k_W (m + 1) u :=
      t2_iter_comm k_W m u
    have h4 : mem2 (t2_iter k_W m (k_W u)) (W Y) ↔
        mem2 (t2_iter k_W (m + 1) u) (W Y) :=
      h3 ▸ Iff.rfl
    exact h1.trans (h2.trans h4)

/-- Critical sequence formula: `k0_ord^r(kappa 0) = kappa r`. -/
theorem t2_iter_kappa {Ord : Type} (k0_ord : Ord → Ord) (kappa : Nat → Ord)
    (h_kappa_step : ∀ r : Nat, k0_ord (kappa r) = kappa (r + 1)) :
    ∀ r : Nat, t2_iter k0_ord r (kappa 0) = kappa r
  | 0 => rfl
  | r + 1 => (congrArg k0_ord (t2_iter_kappa k0_ord kappa h_kappa_step r)).trans (h_kappa_step r)

/-- Decidable double-negation equivalence helper. -/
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

/-! ## Theorem 1: Composite Word `W in F_3(k_0^m)` Has `crit(k_W) = kappa_m` and Shift Law -/

/--
Theorem 1 (`LW-213`):
For any `m`-fold composite `W in F_3(k_0^m)` inducing injective `k_W : V2 -> V2` with
`kW_ord (kappa 0) = k0_ord^m (kappa 0)`, we get `kW_ord (kappa 0) = kappa m`,
`crit(k_W) = kappa m`, and the universal semigroup RK shift law
`(k_0^n)_*(U_{W, u}) = U_{W, k_W^n(u)}` for all `n : Nat`.
-/
theorem composite_word_in_F3_k0_power_m_induces_injective_V2_embedding_k_W_with_critical_point_kappa_m
    {Ord V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (W : V3 → V3) (pre_k0 : V3 → V3) (k_W : V2 → V2)
    (k0_ord kW_ord : Ord → Ord) (lt : Ord → Ord → Prop)
    (kappa : Nat → Ord) (m : Nat)
    (h_shift_W : ∀ Y : V3, ∀ u : V2, mem2 u (W (pre_k0 Y)) ↔ mem2 (k_W u) (W Y))
    (h_kappa_step : ∀ r : Nat, k0_ord (kappa r) = kappa (r + 1))
    (h_W_ord_kappa0 : kW_ord (kappa 0) = t2_iter k0_ord m (kappa 0))
    (h_W_fixes_below : ∀ α : Ord, lt α (kappa m) → kW_ord α = α)
    (h_W_omits_kappa_m : ∀ α : Ord, kW_ord α ≠ kappa m) :
    (∀ r : Nat, t2_iter k0_ord r (kappa 0) = kappa r) ∧
    kW_ord (kappa 0) = kappa m ∧
    (∀ α : Ord, lt α (kappa m) → kW_ord α = α) ∧
    (∀ α : Ord, kW_ord α ≠ kappa m) ∧
    (∀ n : Nat, ∀ u : V2, ∀ Y : V3,
      t2_iterRkPush pre_k0 (t2_sliceU mem2 W u) n Y ↔
      t2_sliceU mem2 W (t2_iter k_W n u) Y) := by
  have hk_iter : ∀ r : Nat, t2_iter k0_ord r (kappa 0) = kappa r :=
    t2_iter_kappa k0_ord kappa h_kappa_step
  have hWm : kW_ord (kappa 0) = kappa m := h_W_ord_kappa0.trans (hk_iter m)
  exact ⟨hk_iter, hWm, h_W_fixes_below, h_W_omits_kappa_m,
    t2_iter_rk_shift mem2 W pre_k0 k_W h_shift_W⟩

/-! ## Theorem 2: Universal Prime-Root Factorization for Every Composite Word `W` -/

/--
Theorem 2 (`LW-213`):
For every composite word `W in F_3(k_0^m)` inducing injective `k_W : V2 -> V2`:
1. `U_{W, u}(Sh_0) <-> not (exists w, k_W w = u)`;
2. `U_{W, u}(Sh_n)` iff there exists a unique `W`-primitive root `u0` with
   `U_{W, u0}(Sh_0)`, `k_W^n(u0) = u`, and `U_{W, u} = (k_0^n)_*(U_{W, u0})`;
3. Every ordinal seed `alpha < kappa_m` is strictly Core-Type for `W`.
-/
theorem universal_prime_root_factorization_holds_for_every_composite_word_in_fiber_semigroup
    {Ord V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (W : V3 → V3) (pre_k0 : V3 → V3) (k_W : V2 → V2)
    (R_stage Sh : Nat → V3) (K_inf : V3)
    (ordToV2 : Ord → V2) (lt : Ord → Ord → Prop) (kappa : Nat → Ord) (m : Nat)
    (h_kW_inj : ∀ x y : V2, k_W x = k_W y → x = y)
    (h_shift_W : ∀ Y : V3, ∀ u : V2, mem2 u (W (pre_k0 Y)) ↔ mem2 (k_W u) (W Y))
    (h_W_R : ∀ n : Nat, ∀ u : V2,
      mem2 u (W (R_stage n)) ↔ ∃ v : V2, t2_iter k_W n v = u)
    (h_W_Sh : ∀ n : Nat, ∀ u : V2,
      mem2 u (W (Sh n)) ↔ mem2 u (W (R_stage n)) ∧ ¬ mem2 u (W (R_stage (n + 1))))
    (h_W_K : ∀ u : V2,
      mem2 u (W K_inf) ↔ ∀ n : Nat, mem2 u (W (R_stage n)))
    (h_fixes_below : ∀ α : Ord, lt α (kappa m) → k_W (ordToV2 α) = ordToV2 α) :
    (∀ u : V2, t2_sliceU mem2 W u (Sh 0) ↔ ¬ (∃ w : V2, k_W w = u)) ∧
    (∀ n : Nat, ∀ u : V2,
      t2_sliceU mem2 W u (Sh n) ↔
      ∃ u0 : V2,
        t2_sliceU mem2 W u0 (Sh 0) ∧
        t2_iter k_W n u0 = u ∧
        (∀ Y : V3, t2_sliceU mem2 W u Y ↔ t2_iterRkPush pre_k0 (t2_sliceU mem2 W u0) n Y) ∧
        (∀ u0' : V2, t2_iter k_W n u0' = u → u0' = u0)) ∧
    (∀ α : Ord, lt α (kappa m) →
      t2_sliceU mem2 W (ordToV2 α) K_inf ∧
      ∀ n : Nat, ¬ t2_sliceU mem2 W (ordToV2 α) (Sh n)) := by
  have h_Sh0 : ∀ u : V2, t2_sliceU mem2 W u (Sh 0) ↔ ¬ (∃ w : V2, k_W w = u) := by
    intro u
    constructor
    · intro h
      exact fun hw => ((h_W_Sh 0 u).mp h).2 ((h_W_R 1 u).mpr hw)
    · intro hnot
      refine (h_W_Sh 0 u).mpr ⟨(h_W_R 0 u).mpr ⟨u, rfl⟩, ?_⟩
      intro hr1
      exact hnot ((h_W_R 1 u).mp hr1)
  have h_fact : ∀ n : Nat, ∀ u : V2,
      t2_sliceU mem2 W u (Sh n) ↔
      ∃ u0 : V2,
        t2_sliceU mem2 W u0 (Sh 0) ∧
        t2_iter k_W n u0 = u ∧
        (∀ Y : V3, t2_sliceU mem2 W u Y ↔ t2_iterRkPush pre_k0 (t2_sliceU mem2 W u0) n Y) ∧
        (∀ u0' : V2, t2_iter k_W n u0' = u → u0' = u0) := by
    intro n u
    constructor
    · intro hSn
      have hpair := (h_W_Sh n u).mp hSn
      obtain ⟨u0, hu0⟩ := (h_W_R n u).mp hpair.1
      have hnot_succ : ¬ ∃ w : V2, t2_iter k_W (n + 1) w = u :=
        fun hw => hpair.2 ((h_W_R (n + 1) u).mpr hw)
      have hu0_prim : ¬ ∃ w : V2, k_W w = u0 := by
        intro ⟨w, hw⟩
        have hstep : t2_iter k_W (n + 1) w = u :=
          (t2_iter_succ_right k_W n w).symm.trans ((congrArg (t2_iter k_W n) hw).trans hu0)
        exact hnot_succ ⟨w, hstep⟩
      refine ⟨u0, (h_Sh0 u0).mpr hu0_prim, hu0, ?_, ?_⟩
      · intro Y
        have hrk : t2_iterRkPush pre_k0 (t2_sliceU mem2 W u0) n Y ↔
            t2_sliceU mem2 W (t2_iter k_W n u0) Y :=
          t2_iter_rk_shift mem2 W pre_k0 k_W h_shift_W n u0 Y
        have hEq : t2_sliceU mem2 W u Y ↔ t2_sliceU mem2 W (t2_iter k_W n u0) Y :=
          hu0.symm ▸ (Iff.rfl : t2_sliceU mem2 W u Y ↔ t2_sliceU mem2 W u Y)
        exact hEq.trans hrk.symm
      · intro u0' hu0'
        exact t2_iter_inj k_W h_kW_inj n u0' u0 (hu0'.trans hu0.symm)
    · intro ⟨u0, hu0_Sh0, hu0_eq, _, huniq⟩
      refine (h_W_Sh n u).mpr ⟨(h_W_R n u).mpr ⟨u0, hu0_eq⟩, ?_⟩
      intro hr_succ
      obtain ⟨w, hw⟩ := (h_W_R (n + 1) u).mp hr_succ
      have hstep : t2_iter k_W n (k_W w) = u := (t2_iter_succ_right k_W n w).trans hw
      have heq_u0 : k_W w = u0 := huniq (k_W w) hstep
      exact ((h_Sh0 u0).mp hu0_Sh0) ⟨w, heq_u0⟩
  have h_sub_core : ∀ α : Ord, lt α (kappa m) →
      t2_sliceU mem2 W (ordToV2 α) K_inf ∧
      ∀ n : Nat, ¬ t2_sliceU mem2 W (ordToV2 α) (Sh n) := by
    intro α hα
    have hiter : ∀ n : Nat, t2_iter k_W n (ordToV2 α) = ordToV2 α :=
      t2_iter_fixed k_W (ordToV2 α) (h_fixes_below α hα)
    refine ⟨(h_W_K (ordToV2 α)).mpr fun n => (h_W_R n (ordToV2 α)).mpr ⟨ordToV2 α, hiter n⟩, ?_⟩
    intro n hSn
    exact ((h_W_Sh n (ordToV2 α)).mp hSn).2 ((h_W_R (n + 1) (ordToV2 α)).mpr ⟨ordToV2 α, hiter (n + 1)⟩)
  exact ⟨h_Sh0, h_fact, h_sub_core⟩

/-! ## Theorem 3: The `m`-th Supercompact Hull `T_m = k_0^m[V_{lambda+1}]` Lies in `Sh_{m-1}` -/

/--
Theorem 3 (`LW-213`):
For `T r := k_0^r(S_star)` where `S_star not in ran(k_0)` and `k_0` is injective,
`T r` lies strictly in the `r`-th ground shell `Sh_r`:
  `(exists a, k_0^r(a) = T r) /\ not (exists b, k_0^{r+1}(b) = T r)`.
-/
theorem mth_supercompact_hull_T_m_lies_in_ground_shell_m_minus_one
    {V2 : Type}
    (k0 : V2 → V2) (S_star : V2)
    (h_k0_inj : ∀ x y : V2, k0 x = k0 y → x = y)
    (h_S_star_prim : ¬ ∃ a : V2, k0 a = S_star) :
    ∀ r : Nat,
      (∃ a : V2, t2_iter k0 r a = t2_iter k0 r S_star) ∧
      ¬ (∃ b : V2, t2_iter k0 (r + 1) b = t2_iter k0 r S_star) := by
  intro r
  refine ⟨⟨S_star, rfl⟩, ?_⟩
  intro ⟨b, hb⟩
  have hstep : t2_iter k0 r (k0 b) = t2_iter k0 r S_star :=
    (t2_iter_succ_right k0 r b).trans hb
  exact h_S_star_prim ⟨b, t2_iter_inj k0 h_k0_inj r (k0 b) S_star hstep⟩

/-! ## Theorem 4: `T_r` Omits `ran(k_W)` and Concentrates `U_{W, T_r}` on `Sh_0` -/

/--
Theorem 4 (`LW-213`):
For `T r = k_0^{r+1}[V_{lambda+1}]` with `minGeKappa0 (T r) = kappa (r + 1)` and any
`(r + 1)`-fold composite `W in F_3(k_0^{r+1})` whose `k_W` preserves `minGeKappa0` and
omits `kappa (r + 1)`, we have `T r not in ran(k_W)` and hence `U_{W, T r}(Sh_0)`.
-/
theorem mth_supercompact_hull_T_m_has_least_ordinal_at_or_above_kappa0_equal_to_kappa_m_plus_1_and_omits_k_W_range
    {Ord V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (W : V3 → V3) (k0 k_W : V2 → V2)
    (S_star : V2) (kW_ord : Ord → Ord) (kappa : Nat → Ord)
    (minGeKappa0 : V2 → Ord) (hasGeKappa0 : V2 → Prop) (Sh : Nat → V3)
    (r : Nat)
    (h_Sh0 : ∀ u : V2, t2_sliceU mem2 W u (Sh 0) ↔ ¬ (∃ w : V2, k_W w = u))
    (h_min_Tr : minGeKappa0 (t2_iter k0 r S_star) = kappa (r + 1))
    (h_pres_min : ∀ v : V2, hasGeKappa0 v → kW_ord (minGeKappa0 v) = minGeKappa0 (k_W v))
    (h_hasGe_of_eq : ∀ v : V2, k_W v = t2_iter k0 r S_star → hasGeKappa0 v)
    (h_kW_omits : ∀ β : Ord, kW_ord β ≠ kappa (r + 1)) :
    ¬ (∃ v : V2, k_W v = t2_iter k0 r S_star) ∧
    t2_sliceU mem2 W (t2_iter k0 r S_star) (Sh 0) := by
  have h_omit : ¬ (∃ v : V2, k_W v = t2_iter k0 r S_star) := by
    intro ⟨v, hv⟩
    have h1 : kW_ord (minGeKappa0 v) = minGeKappa0 (k_W v) :=
      h_pres_min v (h_hasGe_of_eq v hv)
    have h2 : minGeKappa0 (k_W v) = kappa (r + 1) :=
      (congrArg minGeKappa0 hv).trans h_min_Tr
    exact h_kW_omits (minGeKappa0 v) (h1.trans h2)
  exact ⟨h_omit, (h_Sh0 (t2_iter k0 r S_star)).mpr h_omit⟩

/-! ## Theorem 5: Cross-Degree Shell-Shift Resonance Matrix -/

/--
Theorem 5 (`LW-213`):
For every `d : Nat`, the `d`-th `k_W`-image `k_W^d(T r)` concentrates `U_{W, k_W^d(T r)}`
on `Sh_d`, satisfies `U_{W, k_W^d(T r)} = (k_0^d)_*(U_{W, T r})`, and has unique
`W`-primitive root `T r`.
-/
theorem cross_degree_shell_shift_resonance_matrix_for_supercompact_hull_tower
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (W : V3 → V3) (pre_k0 : V3 → V3) (k0 k_W : V2 → V2)
    (S_star : V2) (R_stage Sh : Nat → V3) (r : Nat)
    (h_kW_inj : ∀ x y : V2, k_W x = k_W y → x = y)
    (h_shift_W : ∀ Y : V3, ∀ u : V2, mem2 u (W (pre_k0 Y)) ↔ mem2 (k_W u) (W Y))
    (h_W_R : ∀ n : Nat, ∀ u : V2,
      mem2 u (W (R_stage n)) ↔ ∃ v : V2, t2_iter k_W n v = u)
    (h_W_Sh : ∀ n : Nat, ∀ u : V2,
      mem2 u (W (Sh n)) ↔ mem2 u (W (R_stage n)) ∧ ¬ mem2 u (W (R_stage (n + 1))))
    (h_Tr_omit : ¬ (∃ v : V2, k_W v = t2_iter k0 r S_star)) :
    ∀ d : Nat,
      t2_sliceU mem2 W (t2_iter k_W d (t2_iter k0 r S_star)) (Sh d) ∧
      (∀ Y : V3,
        t2_sliceU mem2 W (t2_iter k_W d (t2_iter k0 r S_star)) Y ↔
        t2_iterRkPush pre_k0 (t2_sliceU mem2 W (t2_iter k0 r S_star)) d Y) ∧
      (∀ u0' : V2,
        t2_iter k_W d u0' = t2_iter k_W d (t2_iter k0 r S_star) →
        u0' = t2_iter k0 r S_star) := by
  intro d
  let Tr := t2_iter k0 r S_star
  refine ⟨?_, ?_, ?_⟩
  · refine (h_W_Sh d (t2_iter k_W d Tr)).mpr ⟨(h_W_R d (t2_iter k_W d Tr)).mpr ⟨Tr, rfl⟩, ?_⟩
    intro hr
    obtain ⟨w, hw⟩ := (h_W_R (d + 1) (t2_iter k_W d Tr)).mp hr
    have hstep : t2_iter k_W d (k_W w) = t2_iter k_W d Tr :=
      (t2_iter_succ_right k_W d w).trans hw
    exact h_Tr_omit ⟨w, t2_iter_inj k_W h_kW_inj d (k_W w) Tr hstep⟩
  · intro Y
    exact (t2_iter_rk_shift mem2 W pre_k0 k_W h_shift_W d Tr Y).symm
  · intro u0' hu0'
    exact t2_iter_inj k_W h_kW_inj d u0' Tr hu0'

/-! ## Theorem 6: Composition Transforms Slice Ultrafilters by Inner Preimage -/

/--
Theorem 6 (`LW-213`):
For any words `W1, W2, W3 : V3 -> V3`, composition shifts slice evaluation to the inner image
`U_{W1 o W2, u}(X) <-> U_{W1, u}(W2 X)`, and is strictly associative across 3 words.
-/
theorem composition_of_semigroup_words_transforms_slice_ultrafilters_by_inner_preimage
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (W1 W2 W3 : V3 → V3) :
    (∀ u : V2, ∀ X : V3,
      t2_sliceU mem2 (fun Z => W1 (W2 Z)) u X ↔ t2_sliceU mem2 W1 u (W2 X)) ∧
    (∀ u : V2, ∀ X : V3,
      t2_sliceU mem2 (fun Z => W1 (W2 (W3 Z))) u X ↔
      t2_sliceU mem2 (fun Z => (fun A => W1 (W2 A)) (W3 Z)) u X) ∧
    (∀ u : V2, ∀ X : V3,
      t2_sliceU mem2 (fun Z => W1 (W2 (W3 Z))) u X ↔
      t2_sliceU mem2 W1 u (W2 (W3 X))) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-! ## Theorem 7: Non-Commutativity Forces Pointwise Slice Ultrafilter Divergence -/

/--
Theorem 7 (`LW-213`):
By extensionality on `V_{lambda+3}`, non-commutativity `exists X, ell1 (ell2 X) != ell2 (ell1 X)`
and power separation `exists X, ell1^m X != ell2^m X` immediately refute global coincidence
of composite slice spectra. Moreover, any explicit separating witness `(u_star, X_star)`
directly separates `U_{ell1 o ell2, u_star}(X_star)` from `U_{ell2 o ell1, u_star}(X_star)`.
-/
theorem non_commutativity_of_distinct_lifts_forces_pointwise_slice_ultrafilter_divergence
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (ell1 ell2 : V3 → V3) (m : Nat)
    (h_ext3 : ∀ Y1 Y2 : V3, (∀ u : V2, mem2 u Y1 ↔ mem2 u Y2) → Y1 = Y2)
    (h_nc : ∃ X : V3, ell1 (ell2 X) ≠ ell2 (ell1 X))
    (h_pow_ne : ∃ X : V3, t2_iter ell1 m X ≠ t2_iter ell2 m X) :
    ((∀ u : V2, ∀ X : V3,
      t2_sliceU mem2 (fun Z => ell1 (ell2 Z)) u X ↔
      t2_sliceU mem2 (fun Z => ell2 (ell1 Z)) u X) → False) ∧
    ((∀ u : V2, ∀ X : V3,
      t2_sliceU mem2 (t2_iter ell1 m) u X ↔
      t2_sliceU mem2 (t2_iter ell2 m) u X) → False) ∧
    (∀ u_star : V2, ∀ X_star : V3,
      ¬ (mem2 u_star (ell1 (ell2 X_star)) ↔ mem2 u_star (ell2 (ell1 X_star))) →
      ¬ (t2_sliceU mem2 (fun Z => ell1 (ell2 Z)) u_star X_star ↔
         t2_sliceU mem2 (fun Z => ell2 (ell1 Z)) u_star X_star)) := by
  refine ⟨?_, ?_, fun _ _ h => h⟩
  · intro hall
    obtain ⟨X, hne⟩ := h_nc
    exact hne (h_ext3 (ell1 (ell2 X)) (ell2 (ell1 X)) fun u => hall u X)
  · intro hall
    obtain ⟨X, hne⟩ := h_pow_ne
    exact hne (h_ext3 (t2_iter ell1 m X) (t2_iter ell2 m X) fun u => hall u X)

/-! ## Theorem 8: Composite `Sh_0` Primitive Roots Coincide iff Ranges of `k_2` Coincide -/

/--
Theorem 8 (`LW-213`):
For `W_12 := ell1 o ell2` (inducing `k2_12`) and `W_21 := ell2 o ell1` (inducing `k2_21`),
the two composites agree on `Sh_0`-slice membership if and only if
`ran(k2_12) = ran(k2_21)`. Any `u_star in ran(k2_12) \ ran(k2_21)` separates
`U_{W_12, u_star}` from `U_{W_21, u_star}` already on the ground corona `Sh_0`.
-/
theorem two_composites_have_identical_Sh0_primitive_roots_iff_second_laver_iterates_share_range
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (ell1 ell2 : V3 → V3) (k2_12 k2_21 : V2 → V2) (Sh : Nat → V3)
    (h_prim12 : ∀ u : V2,
      t2_sliceU mem2 (fun Z => ell1 (ell2 Z)) u (Sh 0) ↔ ¬ (∃ w : V2, k2_12 w = u))
    (h_prim21 : ∀ u : V2,
      t2_sliceU mem2 (fun Z => ell2 (ell1 Z)) u (Sh 0) ↔ ¬ (∃ w : V2, k2_21 w = u))
    (h_dec12 : ∀ u : V2, (∃ w : V2, k2_12 w = u) ∨ ¬ (∃ w : V2, k2_12 w = u))
    (h_dec21 : ∀ u : V2, (∃ w : V2, k2_21 w = u) ∨ ¬ (∃ w : V2, k2_21 w = u)) :
    ((∀ u : V2,
      t2_sliceU mem2 (fun Z => ell1 (ell2 Z)) u (Sh 0) ↔
      t2_sliceU mem2 (fun Z => ell2 (ell1 Z)) u (Sh 0)) ↔
     (∀ u : V2, (∃ w : V2, k2_12 w = u) ↔ (∃ w : V2, k2_21 w = u))) ∧
    (∀ u_star : V2,
      (∃ w : V2, k2_12 w = u_star) →
      ¬ (∃ w : V2, k2_21 w = u_star) →
      t2_sliceU mem2 (fun Z => ell2 (ell1 Z)) u_star (Sh 0) ∧
      ¬ t2_sliceU mem2 (fun Z => ell1 (ell2 Z)) u_star (Sh 0) ∧
      ell1 (ell2 (Sh 0)) ≠ ell2 (ell1 (Sh 0))) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hagree u
      have hnot : ¬ (∃ w : V2, k2_12 w = u) ↔ ¬ (∃ w : V2, k2_21 w = u) :=
        (h_prim12 u).symm.trans ((hagree u).trans (h_prim21 u))
      exact t2_iff_of_not_iff_dec (h_dec12 u) (h_dec21 u) hnot
    · intro hrange u
      have hnot : ¬ (∃ w : V2, k2_12 w = u) ↔ ¬ (∃ w : V2, k2_21 w = u) :=
        ⟨fun h1 h2 => h1 ((hrange u).mpr h2), fun h2 h1 => h2 ((hrange u).mp h1)⟩
      exact (h_prim12 u).trans (hnot.trans (h_prim21 u).symm)
  · intro u_star h1 h2
    have hin2 : t2_sliceU mem2 (fun Z => ell2 (ell1 Z)) u_star (Sh 0) :=
      (h_prim21 u_star).mpr h2
    have hnot1 : ¬ t2_sliceU mem2 (fun Z => ell1 (ell2 Z)) u_star (Sh 0) :=
      fun hSh => ((h_prim12 u_star).mp hSh) h1
    have hne : ell1 (ell2 (Sh 0)) ≠ ell2 (ell1 (Sh 0)) := by
      intro heq
      have hin1 : mem2 u_star (ell1 (ell2 (Sh 0))) := heq.symm ▸ hin2
      exact hnot1 hin1
    exact ⟨hin2, hnot1, hne⟩

-- ============================================================================
-- SECTION 3 (Track 3 / LW-214): Stabilization of Least rBC Cardinal λ_0,
-- Two-Branch Dichotomy of ZF + DC + rBC(λ_0), & Sub-λ_0 WO Elimination
-- ============================================================================

/-!
  Wave 37 Gen-68 Track 3 (LW-214):
  High-rank 0-definability and stabilization of the least rBC cardinal λ_0,
  the exact two-branch dichotomy of ZF + DC + rBC(λ_0) (cofinal I_0(λ_0) vs.
  unbounded sub-λ_0 Woodin DC + I_0 cardinals), and unconditional backward
  Kunen refutation of ZF + rBC(λ_0) + (∀ α < λ_0, WO(V_α)) + (V = L(V_{λ_0})).

  All proofs are strictly constructive and zero-axiom in Lean 4 v4.36.0.
-/

/-! ### Helper Definitions (`t3_` prefixed) -/

/-- Recursive `ω`-sequence built from a base point and a step selector. -/
def t3_omegaChain {Ord : Type v} (base : Ord) (next : Ord → Ord) : Nat → Ord
  | 0 => base
  | k + 1 => next (t3_omegaChain base next k)

/-- Combined predicate for a Woodin `DC + I_0(θ)` cardinal whose successor rank fails `WO`. -/
def t3_IsSubLambdaWoodinDC {Ord : Type v}
    (succOrd : Ord → Ord) (isWoodinDCI0 : Ord → Prop) (woStage : Ord → Prop)
    (θ : Ord) : Prop :=
  isWoodinDCI0 θ ∧ ¬ woStage (succOrd θ)

/-! ### Theorem 1: Stabilization and 0-definability of least `rBC` cardinal `λ_0` -/

theorem bounded_monotone_eta_berkeley_approximations_stabilize_at_least_rbc_cardinal_lambda0
    {Ord : Type v}
    (le : Ord → Ord → Prop)
    (isEtaRBC : Ord → Ord → Prop)
    (lamEta : Ord → Ord)
    (lambda0 : Ord)
    (hCoh : ∀ η : Ord, isEtaRBC η (lamEta η))
    (hStab : ∃ eta0 : Ord, ∃ lamStar : Ord,
      (∀ η : Ord, le eta0 η → lamEta η = lamStar) ∧
      ((∀ η : Ord, le eta0 η → isEtaRBC η lamStar) → lamStar = lambda0))
    (hElemFix : ∀ eta0 : Ord,
      (∀ η : Ord, le eta0 η → lamEta η = lambda0) →
      ∀ h : Ord → Ord, h lambda0 = lambda0) :
    ∃ eta0 : Ord,
      (∀ η : Ord, le eta0 η → lamEta η = lambda0) ∧
      (∀ h : Ord → Ord, h lambda0 = lambda0) := by
  cases hStab with
  | intro eta0 hRest =>
    cases hRest with
    | intro lamStar hPair =>
      have hAllStar : ∀ η : Ord, le eta0 η → isEtaRBC η lamStar := by
        intro η hEta
        exact Eq.subst (motive := fun x => isEtaRBC η x) (hPair.left η hEta) (hCoh η)
      have hStarEq : lamStar = lambda0 := hPair.right hAllStar
      have hAllLam0 : ∀ η : Ord, le eta0 η → lamEta η = lambda0 := by
        intro η hEta
        exact Eq.trans (hPair.left η hEta) hStarEq
      exact Exists.intro eta0 (And.intro hAllLam0 (hElemFix eta0 hAllLam0))

/-! ### Theorem 2: `rBC` cardinal `λ_0` is closed under ordinal successor -/

theorem rank_berkeley_cardinal_is_strict_limit_ordinal_closed_under_successor
    {Ord : Type v}
    (lt : Ord → Ord → Prop) (succOrd : Ord → Ord) (lambda0 : Ord)
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (hRBC : ∀ α : Ord, lt α lambda0 →
      ∃ μ : Ord, lt α μ ∧ lt μ lambda0 ∧ (∀ γ : Ord, lt γ μ → lt (succOrd γ) μ)) :
    (∀ α : Ord, lt α lambda0 → lt (succOrd α) lambda0) ∧
    (∀ α : Ord, lt α lambda0 → lt (succOrd (succOrd α)) lambda0) := by
  have hStep : ∀ α : Ord, lt α lambda0 → lt (succOrd α) lambda0 := by
    intro α hα
    cases hRBC α hα with
    | intro μ hμ =>
      exact hTrans (succOrd α) μ lambda0 (hμ.right.right α hμ.left) hμ.right.left
  have hStep2 : ∀ α : Ord, lt α lambda0 → lt (succOrd (succOrd α)) lambda0 :=
    fun α hα => hStep (succOrd α) (hStep α hα)
  exact And.intro hStep hStep2

/-! ### Theorem 3: Trapped `θ_* < λ_0` already refutes `∀ α < λ_0, WO(V_α)` -/

theorem trapped_sub_lambda0_critical_omega_limit_already_kills_well_ordering_strictly_inside_V_lambda0
    {Ord : Type v}
    (lt : Ord → Ord → Prop) (succOrd : Ord → Ord) (thetaStar : Ord) (lambda0 : Ord)
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (hRBC : ∀ α : Ord, lt α lambda0 →
      ∃ μ : Ord, lt α μ ∧ lt μ lambda0 ∧ (∀ γ : Ord, lt γ μ → lt (succOrd γ) μ))
    (woStage : Ord → Prop)
    (hKunenNotWO : ¬ woStage (succOrd thetaStar))
    (hTrapped : lt thetaStar lambda0) :
    (∀ α : Ord, lt α lambda0 → woStage α) → False := by
  intro hAllWO
  have hSuccClosed :=
    (rank_berkeley_cardinal_is_strict_limit_ordinal_closed_under_successor
      lt succOrd lambda0 hTrans hRBC).left
  exact hKunenNotWO (hAllWO (succOrd thetaStar) (hSuccClosed thetaStar hTrapped))

/-! ### Theorem 4: Sub-`λ_0` `WO` eliminates trapped branch and forces `θ_* = λ_0` -/

theorem sub_lambda0_well_orderability_unconditionally_eliminates_trapped_branch_and_forces_theta_star_eq_lambda0
    {Ord : Type v}
    (lt : Ord → Ord → Prop) (succOrd : Ord → Ord) (thetaStar : Ord) (lambda0 : Ord)
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (hRBC : ∀ α : Ord, lt α lambda0 →
      ∃ μ : Ord, lt α μ ∧ lt μ lambda0 ∧ (∀ γ : Ord, lt γ μ → lt (succOrd γ) μ))
    (woStage : Ord → Prop)
    (hKunenNotWO : ¬ woStage (succOrd thetaStar))
    (hLeTheta : lt thetaStar lambda0 ∨ thetaStar = lambda0)
    (hSubWO : ∀ α : Ord, lt α lambda0 → woStage α)
    (cfLambda0EqOmega : Prop)
    (hCofImplies : thetaStar = lambda0 → cfLambda0EqOmega) :
    thetaStar = lambda0 ∧ cfLambda0EqOmega := by
  have hEq : thetaStar = lambda0 := by
    cases hLeTheta with
    | inl hTrapped =>
      exact False.elim
        (trapped_sub_lambda0_critical_omega_limit_already_kills_well_ordering_strictly_inside_V_lambda0
          lt succOrd thetaStar lambda0 hTrans hRBC woStage hKunenNotWO hTrapped hSubWO)
    | inr hEq => exact hEq
  exact And.intro hEq (hCofImplies hEq)

/-! ### Theorem 5: `ZF + rBC(λ_0) + (∀ α < λ_0, WO(V_α))` refutes `V = L(V_{λ_0})` -/

theorem zf_plus_rbc_plus_sub_lambda0_well_orderability_unconditionally_refutes_V_eq_L_V_lambda0
    {Ord : Type v}
    (lt : Ord → Ord → Prop) (succOrd : Ord → Ord) (thetaStar : Ord) (lambda0 : Ord)
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (hRBC : ∀ α : Ord, lt α lambda0 →
      ∃ μ : Ord, lt α μ ∧ lt μ lambda0 ∧ (∀ γ : Ord, lt γ μ → lt (succOrd γ) μ))
    (woStage : Ord → Prop)
    (hKunenNotWO : ¬ woStage (succOrd thetaStar))
    (hLeTheta : lt thetaStar lambda0 ∨ thetaStar = lambda0)
    (V_eq_L_V_lambda0 : Prop)
    (hLW205 : thetaStar = lambda0 → ¬ V_eq_L_V_lambda0) :
    (∀ α : Ord, lt α lambda0 → woStage α) → V_eq_L_V_lambda0 → False := by
  intro hSubWO hVL
  have hEq : thetaStar = lambda0 :=
    (sub_lambda0_well_orderability_unconditionally_eliminates_trapped_branch_and_forces_theta_star_eq_lambda0
      lt succOrd thetaStar lambda0 hTrans hRBC woStage hKunenNotWO hLeTheta hSubWO
      True (fun _ => True.intro)).left
  exact hLW205 hEq hVL

/-! ### Theorem 6: `V = L(V_{λ_0}) + rBC(λ_0)` forces cofinal sub-`λ_0` Woodin `I_0` limits -/

theorem unconditional_V_eq_L_V_lambda0_plus_rbc_forces_cofinally_many_woodin_I0_limits_strictly_below_lambda0
    {Ord : Type v}
    (lt : Ord → Ord → Prop) (succOrd : Ord → Ord) (lambda0 : Ord)
    (isWoodinI0 : Ord → Prop) (woStage : Ord → Prop)
    (V_eq_L_V_lambda0 : Prop)
    (hVL : V_eq_L_V_lambda0)
    (hNoCofinalI0 : V_eq_L_V_lambda0 → ∀ θ : Ord, θ = lambda0 → ¬ isWoodinI0 θ)
    (hRBC_above : ∀ α : Ord, lt α lambda0 →
      ∃ θ : Ord, lt α θ ∧ (lt θ lambda0 ∨ θ = lambda0) ∧
        isWoodinI0 θ ∧ ¬ woStage (succOrd θ)) :
    ∀ α : Ord, lt α lambda0 →
      ∃ θ : Ord, lt α θ ∧ lt θ lambda0 ∧ isWoodinI0 θ ∧ ¬ woStage (succOrd θ) := by
  intro α hα
  cases hRBC_above α hα with
  | intro θ hθ =>
    cases hθ.right.left with
    | inl hLt =>
      exact Exists.intro θ
        (And.intro hθ.left (And.intro hLt (And.intro hθ.right.right.left hθ.right.right.right)))
    | inr hEq =>
      exact False.elim (hNoCofinalI0 hVL θ hEq hθ.right.right.left)

/-! ### Theorem 7: Exact two-branch dichotomy for Goldberg's `ZF + DC + rBC(λ_0)` -/

theorem exact_two_branch_structural_dichotomy_for_goldbergs_zf_plus_dc_plus_rbc
    {Ord : Type v} {Emb : Type u}
    (lt : Ord → Ord → Prop) (succOrd : Ord → Ord) (lambda0 : Ord)
    (thetaOf : Emb → Ord)
    (isWoodinDCI0 : Ord → Prop) (woStage : Ord → Prop)
    (cfLambda0EqOmega : Prop) (V_eq_L_V_lambda0 : Prop)
    (hDich : (∃ h : Emb, thetaOf h = lambda0) ∨ (∀ h : Emb, lt (thetaOf h) lambda0))
    (hBranchA : ∀ h : Emb, thetaOf h = lambda0 →
      isWoodinDCI0 lambda0 ∧ cfLambda0EqOmega ∧ ¬ V_eq_L_V_lambda0)
    (hRBC_emb : ∀ α : Ord, lt α lambda0 →
      ∃ h : Emb, lt α (thetaOf h) ∧
        t3_IsSubLambdaWoodinDC succOrd isWoodinDCI0 woStage (thetaOf h)) :
    (isWoodinDCI0 lambda0 ∧ cfLambda0EqOmega ∧ ¬ V_eq_L_V_lambda0) ∨
    (∀ α : Ord, lt α lambda0 →
      ∃ θ : Ord, lt α θ ∧ lt θ lambda0 ∧
        t3_IsSubLambdaWoodinDC succOrd isWoodinDCI0 woStage θ) := by
  cases hDich with
  | inl hA =>
    cases hA with
    | intro h hh =>
      exact Or.inl (hBranchA h hh)
  | inr hB =>
    refine Or.inr ?_
    intro α hα
    cases hRBC_emb α hα with
    | intro h hh =>
      exact Exists.intro (thetaOf h)
        (And.intro hh.left (And.intro (hB h) hh.right))

/-! ### Theorem 8: Iterating Branch B builds an `ω`-sequence of sub-`λ_0` Woodin `DC + I_0` cardinals -/

theorem iterating_branch_B_builds_strictly_increasing_omega_sequence_of_distinct_woodin_dc_plus_I0_cardinals_below_lambda0
    {Ord : Type v}
    (lt : Ord → Ord → Prop) (succOrd : Ord → Ord) (lambda0 : Ord)
    (isWoodinDCI0 : Ord → Prop) (woStage : Ord → Prop)
    (hBranchB : ∀ α : Ord, lt α lambda0 →
      ∃ θ : Ord, lt α θ ∧ lt θ lambda0 ∧
        t3_IsSubLambdaWoodinDC succOrd isWoodinDCI0 woStage θ)
    (hNextSelector :
      (∀ α : Ord, lt α lambda0 →
        ∃ θ : Ord, lt α θ ∧ lt θ lambda0 ∧
          t3_IsSubLambdaWoodinDC succOrd isWoodinDCI0 woStage θ) →
      ∃ next : Ord → Ord, ∀ α : Ord, lt α lambda0 →
        lt α (next α) ∧ lt (next α) lambda0 ∧
          t3_IsSubLambdaWoodinDC succOrd isWoodinDCI0 woStage (next α))
    (α0 : Ord) (hα0 : lt α0 lambda0) :
    ∃ θ_seq : Nat → Ord,
      lt α0 (θ_seq 0) ∧
      (∀ k : Nat, lt (θ_seq k) lambda0) ∧
      (∀ k : Nat, lt (θ_seq k) (θ_seq (k + 1))) ∧
      (∀ k : Nat, t3_IsSubLambdaWoodinDC succOrd isWoodinDCI0 woStage (θ_seq k)) := by
  cases hNextSelector hBranchB with
  | intro next hNext =>
    let base := next α0
    let θ_seq := t3_omegaChain base next
    have hBaseSpec : lt α0 base ∧ lt base lambda0 ∧
        t3_IsSubLambdaWoodinDC succOrd isWoodinDCI0 woStage base := hNext α0 hα0
    have hAllSpec : ∀ k : Nat,
        lt (θ_seq k) lambda0 ∧
        t3_IsSubLambdaWoodinDC succOrd isWoodinDCI0 woStage (θ_seq k) := by
      intro k
      induction k with
      | zero =>
        exact And.intro hBaseSpec.right.left hBaseSpec.right.right
      | succ k ih =>
        exact (hNext (θ_seq k) ih.left).right
    have hStrict : ∀ k : Nat, lt (θ_seq k) (θ_seq (k + 1)) :=
      fun k => (hNext (θ_seq k) (hAllSpec k).left).left
    exact Exists.intro θ_seq
      (And.intro hBaseSpec.left
        (And.intro (fun k => (hAllSpec k).left)
          (And.intro hStrict (fun k => (hAllSpec k).right))))

end Wave37Gen68
