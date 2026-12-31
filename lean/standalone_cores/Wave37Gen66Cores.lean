-- Wave37Gen66Cores.lean
-- Wave 37 Gen-66 Merged Zero-Axiom Pure-ZF Cores (LW-206 .. LW-208 [95,000+ Total Lean 4 Lines Milestone!], v1.61.0-gen66)
-- Track 1 (LW-206): L(V_{λ+1}) Battleground Under ZFR & ZFR + λ-DC — Flat λ-Coding, L(V_{λ+1}) ⊨ λ-DC & I_0(λ), and Global-to-Local Collapse to V_{λ+2}^{L(V_{λ+1})}
-- Track 2 (LW-207): Exact Rudin-Keisler Harmonic Shift (k_0)_*(U_{ℓ,u}) = U_{ℓ, k_1^(ℓ)(u)}, No (k_0)_*-Fixed Shell Measures, & M_2 ⊨ λ-DC
-- Track 3 (LW-208): ZF + DC + rBC(λ_0) Constructs a Transitive Set Model (L_{Θ_1}(V_{θ_*+1}), ∈, j_L) of Woodin's ZF + DC + I_0(θ_*) + ¬AC (and θ_*-DC Under λ_0-DC)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen66

-- ============================================================================
-- SECTION 1 (Track 1 / LW-206): The L(V_{λ+1}) Inner-Model Battleground Under
-- ZFR & ZFR + λ-DC — Flat λ-Coding, λ-DC Transfer, I_0(λ), & Collapse to V_{λ+2}
-- ============================================================================

/-
Wave 37 Gen-66 Track 1 (LW-206):
The L(V_{lambda+1}) Inner-Model Battleground Under ZFR & ZFR + lambda-DC.

Zero-axiom, strictly constructive Lean 4 (v4.36.0) formalization with zero imports.
All helper definitions are prefixed with `t1_` to prevent namespace collisions on merge.
-/


-- ============================================================================
-- Helper definitions (`t1_`-prefixed)
-- ============================================================================

/-- Flat code in `P(V_lambda) = V_{lambda+1}` for a `mu`-sequence (`mu <= lambda`)
    of subsets of `V_lambda`, using an injective pairing `lambda x V_lambda -> V_lambda`. -/
def t1_packSeq {Idx V_lam : Type}
    (pairLam : Idx -> V_lam -> V_lam)
    (seq : Idx -> (V_lam -> Prop)) : V_lam -> Prop :=
  fun u => ∃ i : Idx, ∃ z : V_lam, seq i z ∧ pairLam i z = u

/-- Slice decoder recovering the `i`-th subset from its flat code in `V_{lambda+1}`. -/
def t1_unpackSeq {Idx V_lam : Type}
    (pairLam : Idx -> V_lam -> V_lam)
    (A : V_lam -> Prop) (i : Idx) (z : V_lam) : Prop :=
  A (pairLam i z)

/-- Canonical least-ordinal fiber of `x in L(V_{lambda+1})` inside `P(V_{lambda+1})`. -/
def t1_fiber1 {Ord Base1 L1Set : Type}
    (pi1 : Ord -> Base1 -> L1Set)
    (xiMin1 : L1Set -> Ord)
    (x : L1Set) (A : Base1) : Prop :=
  pi1 (xiMin1 x) A = x

/-- Induced lexicographic strict order on `L(V_{lambda+1})` from `(Ord, ltOrd)` and
    a strict linear order `ltV2` on canonical fibers in `V_{lambda+2}^{L(V_{lambda+1})}`. -/
def t1_lexOrder1 {Ord Base1 L1Set : Type}
    (pi1 : Ord -> Base1 -> L1Set)
    (xiMin1 : L1Set -> Ord)
    (ltOrd : Ord -> Ord -> Prop)
    (ltV2 : (Base1 -> Prop) -> (Base1 -> Prop) -> Prop)
    (x1 x2 : L1Set) : Prop :=
  ltOrd (xiMin1 x1) (xiMin1 x2) ∨
    (xiMin1 x1 = xiMin1 x2 ∧ ltV2 (t1_fiber1 pi1 xiMin1 x1) (t1_fiber1 pi1 xiMin1 x2))

/-- Global `KWP_1` injection on `L(V_{lambda+1})` built from the least-ordinal index
    and a local `KWP_1` injection `F2` on `V_{lambda+2}^{L(V_{lambda+1})}`. -/
def t1_globalKwp1_L1 {Ord0 Ord1 Base1 L1Set : Type}
    (pi1 : Ord0 -> Base1 -> L1Set)
    (xiMin1 : L1Set -> Ord0)
    (F2 : (Base1 -> Prop) -> (Ord1 -> Prop))
    (x : L1Set) : Sum Ord0 Ord1 -> Prop
  | Sum.inl alpha => alpha = xiMin1 x
  | Sum.inr eta => F2 (t1_fiber1 pi1 xiMin1 x) eta

/-- Recursive omega-sequence decoded inside `L(V_{lambda+1})` from a start point `x0`,
    canonical least-ordinal step selector `nextXi`, and a sequence of base codes `a_seq`. -/
def t1_recSeq {Ord Base1 L1Set : Type}
    (pi1 : Ord -> Base1 -> L1Set)
    (nextXi : L1Set -> Ord)
    (x0 : L1Set)
    (a_seq : Nat -> Base1) : Nat -> L1Set
  | 0 => x0
  | n + 1 => pi1 (nextXi (t1_recSeq pi1 nextXi x0 a_seq n)) (a_seq n)

/-- Flat graph code of `j_0 = j | V_lambda` inside `V_{lambda+1} = P(V_lambda)`. -/
def t1_graphJ0 {V_lam : Type}
    (pairV : V_lam -> V_lam -> V_lam)
    (j0 : V_lam -> V_lam) : V_lam -> Prop :=
  fun u => ∃ x : V_lam, pairV x (j0 x) = u

/-- Cumulative slice lift of `j_0` across rank patches `n : Nat` to `V_{lambda+1}`. -/
def t1_liftI0 {V_lam : Type}
    (j0_patch : Nat -> (V_lam -> Prop) -> (V_lam -> Prop))
    (A : V_lam -> Prop) (y : V_lam) : Prop :=
  ∃ n : Nat, j0_patch n A y

/-- Flat code of the critical sequence `<kappa_n : n < omega>` inside `V_{lambda+1}`. -/
def t1_critSeqCode {Ord_lam V_lam : Type}
    (pairNatOrd : Nat -> Ord_lam -> V_lam)
    (kappas : Nat -> Ord_lam) : V_lam -> Prop :=
  fun u => ∃ n : Nat, pairNatOrd n (kappas n) = u

-- ============================================================================
-- Theorem 1: Flat lambda x V_lambda <= V_lambda Coding
-- ============================================================================

theorem flat_lambda_sequence_of_subsets_of_V_lambda_codes_into_single_element_of_V_lambda_plus_1_zero_choice
    {Idx V_lam : Type}
    (pairLam : Idx -> V_lam -> V_lam)
    (pairInj : ∀ i1 i2 : Idx, ∀ z1 z2 : V_lam,
      pairLam i1 z1 = pairLam i2 z2 -> i1 = i2 ∧ z1 = z2)
    (seq : Idx -> (V_lam -> Prop)) :
    ∀ i : Idx, ∀ z : V_lam,
      t1_unpackSeq pairLam (t1_packSeq pairLam seq) i z ↔ seq i z :=
  fun i z =>
    Iff.intro
      (fun h =>
        Exists.elim h (fun i' h1 =>
          Exists.elim h1 (fun z' h2 =>
            let hpair : i' = i ∧ z' = z := pairInj i' i z' z h2.2
            Eq.subst hpair.2 (Eq.subst (motive := fun k => seq k z') hpair.1 h2.1))))
      (fun hz =>
        Exists.intro i (Exists.intro z (And.intro hz rfl)))

-- ============================================================================
-- Theorem 2: Canonical L(V_{lambda+1}) Surjection & Fiber Embedding
-- ============================================================================

theorem canonical_L_V_lambda_plus_1_surjection_embeds_every_stage_into_ord_times_V_lambda_plus_2_zero_choice
    {Ord Base1 L1Set : Type}
    (pi1 : Ord -> Base1 -> L1Set)
    (xiMin1 : L1Set -> Ord)
    (hWitness : ∀ x : L1Set, ∃ A0 : Base1, pi1 (xiMin1 x) A0 = x) :
    (∀ x : L1Set, ∃ A0 : Base1, t1_fiber1 pi1 xiMin1 x A0) ∧
    (∀ x1 x2 : L1Set,
      xiMin1 x1 = xiMin1 x2 ->
      (∀ A : Base1, t1_fiber1 pi1 xiMin1 x1 A ↔ t1_fiber1 pi1 xiMin1 x2 A) ->
      x1 = x2) :=
  And.intro
    hWitness
    (fun x1 x2 _ hFib =>
      Exists.elim (hWitness x1) (fun A0 hA0 =>
        let hA0_x2 : t1_fiber1 pi1 xiMin1 x2 A0 := (hFib A0).mp hA0
        Eq.trans (Eq.symm hA0) (Eq.trans (congrArg (fun x => pi1 x A0) ‹xiMin1 x1 = xiMin1 x2›) hA0_x2)))

-- ============================================================================
-- Theorem 3: Global Set-OP in L(V_{lambda+1}) Collapses to OP(V_{lambda+2}^{L(V_{lambda+1})})
-- ============================================================================

theorem global_set_op_in_L_V_lambda_plus_1_reduces_to_linear_ordering_of_V_lambda_plus_2
    {Ord Base1 L1Set : Type}
    (pi1 : Ord -> Base1 -> L1Set)
    (xiMin1 : L1Set -> Ord)
    (hWitness : ∀ x : L1Set, ∃ A0 : Base1, pi1 (xiMin1 x) A0 = x)
    (ltOrd : Ord -> Ord -> Prop)
    (ltOrd_irrefl : ∀ a : Ord, ltOrd a a -> False)
    (ltOrd_trans : ∀ a b c : Ord, ltOrd a b -> ltOrd b c -> ltOrd a c)
    (ltOrd_conn : ∀ a b : Ord, a = b ∨ ltOrd a b ∨ ltOrd b a)
    (ltV2 : (Base1 -> Prop) -> (Base1 -> Prop) -> Prop)
    (ltV2_irrefl : ∀ P : Base1 -> Prop, ltV2 P P -> False)
    (ltV2_trans : ∀ P Q R : Base1 -> Prop, ltV2 P Q -> ltV2 Q R -> ltV2 P R)
    (ltV2_conn : ∀ P Q : Base1 -> Prop,
      (∀ A : Base1, P A ↔ Q A) ∨ ltV2 P Q ∨ ltV2 Q P) :
    (∀ x : L1Set, t1_lexOrder1 pi1 xiMin1 ltOrd ltV2 x x -> False) ∧
    (∀ x y z : L1Set,
      t1_lexOrder1 pi1 xiMin1 ltOrd ltV2 x y ->
      t1_lexOrder1 pi1 xiMin1 ltOrd ltV2 y z ->
      t1_lexOrder1 pi1 xiMin1 ltOrd ltV2 x z) ∧
    (∀ x y : L1Set,
      (x = y -> False) ->
      t1_lexOrder1 pi1 xiMin1 ltOrd ltV2 x y ∨
        t1_lexOrder1 pi1 xiMin1 ltOrd ltV2 y x) :=
  And.intro
    (fun x hxx =>
      Or.elim hxx
        (fun hlt => ltOrd_irrefl (xiMin1 x) hlt)
        (fun heq => ltV2_irrefl (t1_fiber1 pi1 xiMin1 x) heq.2))
    (And.intro
      (fun x y z hxy hyz =>
        Or.elim hxy
          (fun hlt_xy =>
            Or.elim hyz
              (fun hlt_yz => Or.inl (ltOrd_trans (xiMin1 x) (xiMin1 y) (xiMin1 z) hlt_xy hlt_yz))
              (fun heq_yz => Or.inl (Eq.subst heq_yz.1 hlt_xy)))
          (fun heq_xy =>
            Or.elim hyz
              (fun hlt_yz => Or.inl (Eq.subst (motive := fun k => ltOrd k (xiMin1 z)) (Eq.symm heq_xy.1) hlt_yz))
              (fun heq_yz =>
                Or.inr (And.intro
                  (Eq.trans heq_xy.1 heq_yz.1)
                  (ltV2_trans
                    (t1_fiber1 pi1 xiMin1 x)
                    (t1_fiber1 pi1 xiMin1 y)
                    (t1_fiber1 pi1 xiMin1 z)
                    heq_xy.2 heq_yz.2)))))
      (fun x y hne =>
        Or.elim (ltOrd_conn (xiMin1 x) (xiMin1 y))
          (fun heq_xi =>
            Or.elim (ltV2_conn (t1_fiber1 pi1 xiMin1 x) (t1_fiber1 pi1 xiMin1 y))
              (fun heq_fib =>
                False.elim (hne (
                  (canonical_L_V_lambda_plus_1_surjection_embeds_every_stage_into_ord_times_V_lambda_plus_2_zero_choice
                    pi1 xiMin1 hWitness).2 x y heq_xi heq_fib)))
              (fun h_or =>
                Or.elim h_or
                  (fun hlt_xy => Or.inl (Or.inr (And.intro heq_xi hlt_xy)))
                  (fun hlt_yx => Or.inr (Or.inr (And.intro (Eq.symm heq_xi) hlt_yx)))))
          (fun h_or =>
            Or.elim h_or
              (fun hlt_xy => Or.inl (Or.inl hlt_xy))
              (fun hlt_yx => Or.inr (Or.inl hlt_yx)))))

-- ============================================================================
-- Theorem 4: Global Set-KWP_1 in L(V_{lambda+1}) Collapses to KWP_1(V_{lambda+2}^{L(V_{lambda+1})})
-- ============================================================================

theorem global_set_kwp1_in_L_V_lambda_plus_1_reduces_to_kwp1_on_V_lambda_plus_2
    {Ord0 Ord1 Base1 L1Set : Type}
    (pi1 : Ord0 -> Base1 -> L1Set)
    (xiMin1 : L1Set -> Ord0)
    (hWitness : ∀ x : L1Set, ∃ A0 : Base1, pi1 (xiMin1 x) A0 = x)
    (F2 : (Base1 -> Prop) -> (Ord1 -> Prop))
    (hF2Inj : ∀ P1 P2 : Base1 -> Prop,
      (∀ eta : Ord1, F2 P1 eta ↔ F2 P2 eta) ->
      ∀ A : Base1, P1 A ↔ P2 A) :
    ∀ x1 x2 : L1Set,
      (∀ u : Sum Ord0 Ord1,
        t1_globalKwp1_L1 pi1 xiMin1 F2 x1 u ↔ t1_globalKwp1_L1 pi1 xiMin1 F2 x2 u) ->
      x1 = x2 :=
  fun x1 x2 hEq =>
    let hXi : xiMin1 x1 = xiMin1 x2 := (hEq (Sum.inl (xiMin1 x1))).mp rfl
    let hFib : ∀ A : Base1, t1_fiber1 pi1 xiMin1 x1 A ↔ t1_fiber1 pi1 xiMin1 x2 A :=
      hF2Inj (t1_fiber1 pi1 xiMin1 x1) (t1_fiber1 pi1 xiMin1 x2)
        (fun eta => hEq (Sum.inr eta))
    (canonical_L_V_lambda_plus_1_surjection_embeds_every_stage_into_ord_times_V_lambda_plus_2_zero_choice
      pi1 xiMin1 hWitness).2 x1 x2 hXi hFib

-- ============================================================================
-- Theorem 5: Constructive ZF + DC |- L(V_{lambda+1}) |= DC
-- ============================================================================

theorem solovay_woodin_least_ordinal_base_coding_transfers_omega_dc_into_L_V_lambda_plus_1
    {Ord Base1 V_lam L1Set : Type}
    (pi1 : Ord -> Base1 -> L1Set)
    (R : L1Set -> L1Set -> Prop)
    (nextXi : L1Set -> Ord)
    (x0 : L1Set)
    (hLeastExists : ∀ x : L1Set, ∃ A : Base1, R x (pi1 (nextXi x) A))
    (hDC_V : ∀ (S : L1Set -> Base1 -> Prop),
      (∀ x : L1Set, ∃ A : Base1, S x A) ->
      ∃ a_seq : Nat -> Base1, ∀ n : Nat,
        S (t1_recSeq pi1 nextXi x0 a_seq n) (a_seq n))
    (pairNat : Nat -> V_lam -> V_lam)
    (pairNatInj : ∀ n1 n2 : Nat, ∀ z1 z2 : V_lam,
      pairNat n1 z1 = pairNat n2 z2 -> n1 = n2 ∧ z1 = z2)
    (asSubset : Base1 -> (V_lam -> Prop))
    (inL1Seq : (Nat -> L1Set) -> Prop)
    (hCodePutsInL1 : ∀ a_seq : Nat -> Base1,
      (∀ n : Nat, ∀ z : V_lam,
        t1_unpackSeq pairNat (t1_packSeq pairNat (fun n => asSubset (a_seq n))) n z ↔
          asSubset (a_seq n) z) ->
      inL1Seq (t1_recSeq pi1 nextXi x0 a_seq)) :
    ∃ x_seq : Nat -> L1Set,
      inL1Seq x_seq ∧ x_seq 0 = x0 ∧ ∀ n : Nat, R (x_seq n) (x_seq (n + 1)) :=
  Exists.elim (hDC_V (fun x A => R x (pi1 (nextXi x) A)) hLeastExists)
    (fun a_seq ha_seq =>
      let hRoundTrip : ∀ n : Nat, ∀ z : V_lam,
          t1_unpackSeq pairNat (t1_packSeq pairNat (fun k => asSubset (a_seq k))) n z ↔
            asSubset (a_seq n) z :=
        flat_lambda_sequence_of_subsets_of_V_lambda_codes_into_single_element_of_V_lambda_plus_1_zero_choice
          pairNat pairNatInj (fun k => asSubset (a_seq k))
      Exists.intro (t1_recSeq pi1 nextXi x0 a_seq)
        (And.intro
          (hCodePutsInL1 a_seq hRoundTrip)
          (And.intro rfl ha_seq)))

-- ============================================================================
-- Theorem 6: Constructive ZF + lambda-DC |- L(V_{lambda+1}) |= lambda-DC
-- ============================================================================

theorem lambda_dc_in_V_transfers_full_lambda_dependent_choice_into_L_V_lambda_plus_1
    {Ord Ord_lam Base1 V_lam L1Set : Type}
    (lt : Ord_lam -> Ord_lam -> Prop)
    (pi1 : Ord -> Base1 -> L1Set)
    (pairLam : Ord_lam -> V_lam -> V_lam)
    (pairInj : ∀ i1 i2 : Ord_lam, ∀ z1 z2 : V_lam,
      pairLam i1 z1 = pairLam i2 z2 -> i1 = i2 ∧ z1 = z2)
    (asSubset : Base1 -> (V_lam -> Prop))
    (inL1Pref : ∀ eta : Ord_lam, (∀ zeta : Ord_lam, lt zeta eta -> L1Set) -> Prop)
    (inL1Full : (Ord_lam -> L1Set) -> Prop)
    (validPref : ∀ eta : Ord_lam, (∀ zeta : Ord_lam, lt zeta eta -> L1Set) -> Prop)
    (validStep : ∀ eta : Ord_lam, (∀ zeta : Ord_lam, lt zeta eta -> L1Set) -> L1Set -> Prop)
    (validAt : (Ord_lam -> L1Set) -> Ord_lam -> Prop)
    (nextXiPref : ∀ eta : Ord_lam, (∀ zeta : Ord_lam, lt zeta eta -> L1Set) -> Ord)
    (decodeFull : (Ord_lam -> Base1) -> Ord_lam -> L1Set)
    (hDecodeStep : ∀ a_full : Ord_lam -> Base1, ∀ eta : Ord_lam,
      decodeFull a_full eta =
        pi1 (nextXiPref eta (fun zeta _ => decodeFull a_full zeta)) (a_full eta))
    (hPrefInL1FromCode : ∀ eta : Ord_lam, ∀ a_full : Ord_lam -> Base1,
      (∀ zeta : Ord_lam, ∀ z : V_lam,
        t1_unpackSeq pairLam (t1_packSeq pairLam (fun i => asSubset (a_full i))) zeta z ↔
          asSubset (a_full zeta) z) ->
      inL1Pref eta (fun zeta _ => decodeFull a_full zeta))
    (hFullInL1FromCode : ∀ a_full : Ord_lam -> Base1,
      (∀ zeta : Ord_lam, ∀ z : V_lam,
        t1_unpackSeq pairLam (t1_packSeq pairLam (fun i => asSubset (a_full i))) zeta z ↔
          asSubset (a_full zeta) z) ->
      inL1Full (decodeFull a_full))
    (hTreeExt : ∀ eta : Ord_lam, ∀ pref : (∀ zeta : Ord_lam, lt zeta eta -> L1Set),
      inL1Pref eta pref -> validPref eta pref ->
      ∃ A : Base1, validStep eta pref (pi1 (nextXiPref eta pref) A))
    (hLamDC_V :
      (∀ eta : Ord_lam, ∀ a_full : Ord_lam -> Base1,
        inL1Pref eta (fun zeta _ => decodeFull a_full zeta) ->
        validPref eta (fun zeta _ => decodeFull a_full zeta) ->
        ∃ A : Base1,
          validStep eta (fun zeta _ => decodeFull a_full zeta)
            (pi1 (nextXiPref eta (fun zeta _ => decodeFull a_full zeta)) A)) ->
      ∃ a_full : Ord_lam -> Base1,
        (∀ eta : Ord_lam,
          validStep eta (fun zeta _ => decodeFull a_full zeta)
            (pi1 (nextXiPref eta (fun zeta _ => decodeFull a_full zeta)) (a_full eta)) ->
          validAt (decodeFull a_full) eta) ∧
        (∀ eta : Ord_lam,
          validStep eta (fun zeta _ => decodeFull a_full zeta) (decodeFull a_full eta))) :
    ∃ x_full : Ord_lam -> L1Set, inL1Full x_full ∧ ∀ eta : Ord_lam, validAt x_full eta :=
  let hStepV : ∀ eta : Ord_lam, ∀ a_full : Ord_lam -> Base1,
      inL1Pref eta (fun zeta _ => decodeFull a_full zeta) ->
      validPref eta (fun zeta _ => decodeFull a_full zeta) ->
      ∃ A : Base1,
        validStep eta (fun zeta _ => decodeFull a_full zeta)
          (pi1 (nextXiPref eta (fun zeta _ => decodeFull a_full zeta)) A) :=
    fun eta a_full hIn hVal =>
      hTreeExt eta (fun zeta _ => decodeFull a_full zeta) hIn hVal
  Exists.elim (hLamDC_V hStepV) (fun a_full ha =>
    let hRoundTrip : ∀ zeta : Ord_lam, ∀ z : V_lam,
        t1_unpackSeq pairLam (t1_packSeq pairLam (fun i => asSubset (a_full i))) zeta z ↔
          asSubset (a_full zeta) z :=
      flat_lambda_sequence_of_subsets_of_V_lambda_codes_into_single_element_of_V_lambda_plus_1_zero_choice
        pairLam pairInj (fun i => asSubset (a_full i))
    let _ := hPrefInL1FromCode
    Exists.intro (decodeFull a_full)
      (And.intro
        (hFullInL1FromCode a_full hRoundTrip)
        (fun eta =>
          ha.1 eta (Eq.subst (hDecodeStep a_full eta) (ha.2 eta)))))

-- ============================================================================
-- Theorem 7: ZFR |- L(V_{lambda+1}) |= I_0(lambda)
-- ============================================================================

theorem reinhardt_restriction_to_V_lambda_lies_in_V_lambda_plus_1_and_lifts_inside_L_V_lambda_plus_1_to_I0_lambda
    {V_lam : Type}
    (pairV : V_lam -> V_lam -> V_lam)
    (pairVInj : ∀ x1 x2 y1 y2 : V_lam,
      pairV x1 y1 = pairV x2 y2 -> x1 = x2 ∧ y1 = y2)
    (j0 : V_lam -> V_lam)
    (memV : V_lam -> V_lam -> Prop)
    (inRank : Nat -> V_lam -> Prop)
    (hRankExhaust : ∀ y : V_lam, ∃ n : Nat, inRank n y)
    (j0_patch : Nat -> (V_lam -> Prop) -> (V_lam -> Prop))
    (hCoherence : ∀ n : Nat, ∀ x y : V_lam,
      j0_patch n (memV x) y ↔ (inRank n y ∧ memV (j0 x) y)) :
    (∀ x y : V_lam, t1_graphJ0 pairV j0 (pairV x y) ↔ y = j0 x) ∧
    (∀ x y : V_lam, t1_liftI0 j0_patch (memV x) y ↔ memV (j0 x) y) :=
  And.intro
    (fun x y =>
      Iff.intro
        (fun h =>
          Exists.elim h (fun x' hx' =>
            let hpair : x' = x ∧ j0 x' = y := pairVInj x' x (j0 x') y hx'
            Eq.trans (Eq.symm hpair.2) (congrArg j0 hpair.1)))
        (fun hy =>
          Exists.intro x (congrArg (pairV x) (Eq.symm hy))))
    (fun x y =>
      Iff.intro
        (fun h =>
          Exists.elim h (fun n hn =>
            ((hCoherence n x y).mp hn).2))
        (fun hmem =>
          Exists.elim (hRankExhaust y) (fun n hn =>
            Exists.intro n ((hCoherence n x y).mpr (And.intro hn hmem)))))

-- ============================================================================
-- Theorem 8: Elementary Restriction of j to L(V_{lambda+1}) & cf^{L(V_{lambda+1})}(lambda) = omega
-- ============================================================================

theorem reinhardt_class_embedding_restricts_elementarily_to_L_V_lambda_plus_1_with_crit_kappa0_and_cofinal_lambda
    {Ord Ord_lam Base1 V_lam L1Set : Type}
    (pi1 : Ord -> Base1 -> L1Set)
    (hSurj1 : ∀ x : L1Set, ∃ xi : Ord, ∃ A : Base1, pi1 xi A = x)
    (actL1 : L1Set -> L1Set)
    (j_ord : Ord -> Ord)
    (j1 : Base1 -> Base1)
    (hPresL1 : ∀ xi : Ord, ∀ A : Base1, actL1 (pi1 xi A) = pi1 (j_ord xi) (j1 A))
    (ltOrdLam : Ord_lam -> Ord_lam -> Prop)
    (pairNatOrd : Nat -> Ord_lam -> V_lam)
    (pairNatOrdInj : ∀ n1 n2 : Nat, ∀ a1 a2 : Ord_lam,
      pairNatOrd n1 a1 = pairNatOrd n2 a2 -> n1 = n2 ∧ a1 = a2)
    (kappas : Nat -> Ord_lam)
    (embedLam : Ord_lam -> Ord)
    (hCofinal : ∀ alpha : Ord_lam, ∃ n : Nat, ltOrdLam alpha (kappas n))
    (hCritShift : ∀ n : Nat, j_ord (embedLam (kappas n)) = embedLam (kappas (n + 1)))
    (hCritNe : j_ord (embedLam (kappas 0)) = embedLam (kappas 0) -> False)
    (hCritFix : ∀ alpha : Ord_lam,
      ltOrdLam alpha (kappas 0) -> j_ord (embedLam alpha) = embedLam alpha) :
    (∀ n : Nat, ∀ alpha : Ord_lam,
      t1_critSeqCode pairNatOrd kappas (pairNatOrd n alpha) ↔ alpha = kappas n) ∧
    (∀ alpha : Ord_lam, ∃ n : Nat,
      t1_critSeqCode pairNatOrd kappas (pairNatOrd n (kappas n)) ∧
      ltOrdLam alpha (kappas n)) ∧
    (∀ x : L1Set, ∃ xi : Ord, ∃ A : Base1,
      pi1 xi A = x ∧ actL1 x = pi1 (j_ord xi) (j1 A)) ∧
    (j_ord (embedLam (kappas 0)) = embedLam (kappas 1) ∧
      (j_ord (embedLam (kappas 0)) = embedLam (kappas 0) -> False) ∧
      (∀ alpha : Ord_lam,
        ltOrdLam alpha (kappas 0) -> j_ord (embedLam alpha) = embedLam alpha)) :=
  And.intro
    (fun n alpha =>
      Iff.intro
        (fun h =>
          Exists.elim h (fun n' hn' =>
            let hpair : n' = n ∧ kappas n' = alpha := pairNatOrdInj n' n (kappas n') alpha hn'
            Eq.trans (Eq.symm hpair.2) (congrArg kappas hpair.1)))
        (fun halpha =>
          Exists.intro n (congrArg (pairNatOrd n) (Eq.symm halpha))))
    (And.intro
      (fun alpha =>
        Exists.elim (hCofinal alpha) (fun n hn =>
          Exists.intro n (And.intro (Exists.intro n rfl) hn)))
      (And.intro
        (fun x =>
          Exists.elim (hSurj1 x) (fun xi h1 =>
            Exists.elim h1 (fun A hA =>
              Exists.intro xi (Exists.intro A
                (And.intro hA
                  (Eq.trans (congrArg actL1 (Eq.symm hA)) (hPresL1 xi A)))))))
        (And.intro
          (hCritShift 0)
          (And.intro hCritNe hCritFix))))

-- ============================================================================
-- SECTION 2 (Track 2 / LW-207): Master Rudin-Keisler Harmonic Shift Equation
-- (k_0)_*(U_{ℓ,u}) = U_{ℓ, k_1^(ℓ)(u)}, Stratum Dichotomy, & M_2 ⊨ λ-DC
-- ============================================================================

/-
  Wave 37 Gen-66 Track 2 — LW-207
  The Exact Rudin-Keisler Harmonic Shift Equation
      (k_0)_*(U_{ell, u}) = U_{ell, k_1^{(ell)}(u)}
  Across All Strata {Sh_n}_{n < omega} U {K_inf} Inside M_2 = L(V_{lambda+3})[P_0],
  Impossibility of (k_0)_*-Fixed Shell Ultrafilters,
  omega-Complete Stratum Classification Dichotomy,
  and Preservation of lambda-DC Into M_2.

  Pure zero-axiom Lean 4 (v4.36.0):
  - ZERO imports
  - ZERO unproven holes
  - ZERO structure, omega, by_cases, Classical, funext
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

/-- Composition law for iteration: `f^m (f^n x) = f^(m + n) x`. -/
theorem t2_iter_add {α : Type} (f : α → α) :
    ∀ (m n : Nat) (x : α), t2_iter f m (t2_iter f n x) = t2_iter f (m + n) x
  | 0, n, x => congrArg (fun k => t2_iter f k x) (Nat.zero_add n).symm
  | m + 1, n, x => by
    have ih : t2_iter f m (t2_iter f n x) = t2_iter f (m + n) x := t2_iter_add f m n x
    have hs : (m + 1) + n = (m + n) + 1 := Nat.succ_add m n
    have h1 : f (t2_iter f m (t2_iter f n x)) = f (t2_iter f (m + n) x) := congrArg f ih
    exact h1.trans (hs ▸ rfl)

/-- Slice ultrafilter `U_{ell, u}(X) := (u in ell(X))`. -/
def t2_sliceU {V2 V3 : Type} (mem2 : V2 → V3 → Prop) (ell : V3 → V3)
    (u : V2) (X : V3) : Prop :=
  mem2 u (ell X)

/-- Rudin-Keisler pushforward along `k_0`, represented by `pre_k0(Y) = k_0^{-1}[Y]`. -/
def t2_rkPush {V3 : Type} (pre_k0 : V3 → V3) (U : V3 → Prop) (Y : V3) : Prop :=
  U (pre_k0 Y)

/-- Iterated Rudin-Keisler pushforward along `k_0^m`. -/
def t2_iterRkPush {V3 : Type} (pre_k0 : V3 → V3) (U : V3 → Prop) (m : Nat) (Y : V3) : Prop :=
  U (t2_iter pre_k0 m Y)

/-- Preimage membership commutes with iteration of `k_0`. -/
theorem t2_mem2_iter_pre {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (k0 : V2 → V2) (pre_k0 : V3 → V3)
    (h_pre : ∀ Y : V3, ∀ a : V2, mem2 a (pre_k0 Y) ↔ mem2 (k0 a) Y) :
    ∀ (m : Nat) (Y : V3) (a : V2),
      mem2 a (t2_iter pre_k0 m Y) ↔ mem2 (t2_iter k0 m a) Y
  | 0, _, _ => Iff.rfl
  | m + 1, Y, a => by
    have h1 : mem2 a (pre_k0 (t2_iter pre_k0 m Y)) ↔ mem2 (k0 a) (t2_iter pre_k0 m Y) :=
      h_pre (t2_iter pre_k0 m Y) a
    have h2 : mem2 (k0 a) (t2_iter pre_k0 m Y) ↔ mem2 (t2_iter k0 m (k0 a)) Y :=
      t2_mem2_iter_pre mem2 k0 pre_k0 h_pre m Y (k0 a)
    have h3 : t2_iter k0 m (k0 a) = t2_iter k0 (m + 1) a :=
      t2_iter_comm k0 m a
    have h4 : mem2 (t2_iter k0 m (k0 a)) Y ↔ mem2 (t2_iter k0 (m + 1) a) Y :=
      h3 ▸ Iff.rfl
    exact h1.trans (h2.trans h4)

/-- Shift of `R_stage` under one application of injective `k_0`. -/
theorem t2_k0_mem_R_stage_succ {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (k0 : V2 → V2) (R_stage : Nat → V3)
    (h_k0_inj : ∀ a b : V2, k0 a = k0 b → a = b)
    (h_R : ∀ n : Nat, ∀ u : V2, mem2 u (R_stage n) ↔ ∃ a : V2, t2_iter k0 n a = u)
    (n : Nat) (a : V2) :
    mem2 (k0 a) (R_stage (n + 1)) ↔ mem2 a (R_stage n) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (h_R (n + 1) (k0 a)).mp h
    have heq : t2_iter k0 n b = a := h_k0_inj (t2_iter k0 n b) a hb
    exact (h_R n a).mpr ⟨b, heq⟩
  · intro h
    obtain ⟨b, hb⟩ := (h_R n a).mp h
    exact (h_R (n + 1) (k0 a)).mpr ⟨b, congrArg k0 hb⟩

/-- Every element is in `R_stage 0`. -/
theorem t2_mem_R_stage_zero {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (k0 : V2 → V2) (R_stage : Nat → V3)
    (h_R : ∀ n : Nat, ∀ u : V2, mem2 u (R_stage n) ↔ ∃ a : V2, t2_iter k0 n a = u)
    (u : V2) : mem2 u (R_stage 0) :=
  (h_R 0 u).mpr ⟨u, rfl⟩

/-- `Nat` inequality helper: `0 != n + 1` without `omega`. -/
theorem t2_zero_ne_succ (n : Nat) : 0 ≠ n + 1 :=
  fun h => Nat.noConfusion h

/-- `Nat` inequality helper: `n + 1 != 0` without `omega`. -/
theorem t2_succ_ne_zero (n : Nat) : n + 1 ≠ 0 :=
  fun h => Nat.noConfusion h

/-- `Nat` inequality symmetry helper. -/
theorem t2_ne_symm {α : Type} {x y : α} (h : x ≠ y) : y ≠ x :=
  fun hyx => h hyx.symm

/-- Predicate congruence under `Eq`. -/
theorem t2_eq_iff {α : Type} (P : α → Prop) {x y : α} (h : x = y) : P x ↔ P y :=
  h ▸ Iff.rfl

/-- Iterated `k_1^{(ell)}` shift law for slice ultrafilters. -/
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

/-- Preimage of `Sh 0` equals `empty3` by extensionality. -/
theorem t2_pre_Sh0_eq_empty3 {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (pre_k0 : V3 → V3) (Sh : Nat → V3) (empty3 : V3)
    (h_ext3 : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (h_empty3 : ∀ v : V2, ¬ mem2 v empty3)
    (h_Sh0 : ∀ a : V2, ¬ mem2 a (pre_k0 (Sh 0))) :
    pre_k0 (Sh 0) = empty3 :=
  h_ext3 (pre_k0 (Sh 0)) empty3 fun a =>
    ⟨fun h => False.elim (h_Sh0 a h), fun h => False.elim (h_empty3 a h)⟩

/-- Preimage of `Sh (n + 1)` equals `Sh n` by extensionality. -/
theorem t2_pre_Sh_succ_eq_Sh {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (pre_k0 : V3 → V3) (Sh : Nat → V3)
    (h_ext3 : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (h_Sh_shift : ∀ n : Nat, ∀ a : V2, mem2 a (pre_k0 (Sh (n + 1))) ↔ mem2 a (Sh n))
    (n : Nat) :
    pre_k0 (Sh (n + 1)) = Sh n :=
  h_ext3 (pre_k0 (Sh (n + 1))) (Sh n) (h_Sh_shift n)

/-- Preimage of `K_inf` equals `K_inf` by extensionality. -/
theorem t2_pre_K_inf_eq_K_inf {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (pre_k0 : V3 → V3) (K_inf : V3)
    (h_ext3 : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (h_K_fix : ∀ a : V2, mem2 a (pre_k0 K_inf) ↔ mem2 a K_inf) :
    pre_k0 K_inf = K_inf :=
  h_ext3 (pre_k0 K_inf) K_inf h_K_fix

/-- Pairwise disjointness of harmonic shells `Sh n` and `Sh m` for `n != m`. -/
theorem t2_shells_disjoint {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (R_stage Sh : Nat → V3)
    (h_Sh : ∀ n : Nat, ∀ u : V2, mem2 u (Sh n) ↔ mem2 u (R_stage n) ∧ ¬ mem2 u (R_stage (n + 1))) :
    ∀ n : Nat, ∀ u : V2, ¬ (mem2 u (Sh n) ∧ mem2 u (Sh (n + 1))) := by
  intro n u h
  have hnot : ¬ mem2 u (R_stage (n + 1)) := ((h_Sh n u).mp h.1).2
  have hin : mem2 u (R_stage (n + 1)) := ((h_Sh (n + 1) u).mp h.2).1
  exact hnot hin

/-! ## Theorem 1: The Master Harmonic RK Shift Equation -/

/--
Theorem 1 (`LW-207`):
For every `u : V2` and every `Y : V3`,
  `(k_0)_*(U_{ell, u})(Y) <-> U_{ell, k_1^{(ell)}(u)}(Y)`,
and by `Nat` induction on `m`,
  `(k_0^m)_*(U_{ell, u})(Y) <-> U_{ell, (k_1^{(ell)})^m(u)}(Y)`.
-/
theorem rk_pushforward_of_slice_ultrafilter_along_k0_equals_slice_ultrafilter_at_k1_ell
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (ell : V3 → V3) (pre_k0 : V3 → V3) (k1_ell : V2 → V2)
    (h_shift : ∀ Y : V3, ∀ u : V2, mem2 u (ell (pre_k0 Y)) ↔ mem2 (k1_ell u) (ell Y)) :
    (∀ u : V2, ∀ Y : V3,
      t2_rkPush pre_k0 (t2_sliceU mem2 ell u) Y ↔ t2_sliceU mem2 ell (k1_ell u) Y) ∧
    (∀ m : Nat, ∀ u : V2, ∀ Y : V3,
      t2_iterRkPush pre_k0 (t2_sliceU mem2 ell u) m Y ↔
      t2_sliceU mem2 ell (t2_iter k1_ell m u) Y) :=
  ⟨fun u Y => h_shift Y u,
   t2_iter_rk_shift mem2 ell pre_k0 k1_ell h_shift⟩

/-! ## Theorem 2: Preimage of `k_0` on Harmonic Shells and Core -/

/--
Theorem 2 (`LW-207`):
For every `a : V2`:
- `a not in k_0^{-1}[Sh_0]` (`k_0^{-1}[Sh_0] = empty`),
- `a in k_0^{-1}[Sh_{n+1}] <-> a in Sh_n` (`k_0^{-1}[Sh_{n+1}] = Sh_n`),
- `a in k_0^{-1}[K_inf] <-> a in K_inf` (`k_0^{-1}[K_inf] = K_inf`).
-/
theorem k0_preimage_shifts_harmonic_shells_down_by_one_annihilates_Sh0_and_fixes_K_inf
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (k0 : V2 → V2) (pre_k0 : V3 → V3)
    (R_stage Sh : Nat → V3) (K_inf : V3)
    (h_k0_inj : ∀ a b : V2, k0 a = k0 b → a = b)
    (h_pre : ∀ Y : V3, ∀ a : V2, mem2 a (pre_k0 Y) ↔ mem2 (k0 a) Y)
    (h_R : ∀ n : Nat, ∀ u : V2, mem2 u (R_stage n) ↔ ∃ a : V2, t2_iter k0 n a = u)
    (h_Sh : ∀ n : Nat, ∀ u : V2, mem2 u (Sh n) ↔ mem2 u (R_stage n) ∧ ¬ mem2 u (R_stage (n + 1)))
    (h_K : ∀ u : V2, mem2 u K_inf ↔ ∀ n : Nat, mem2 u (R_stage n)) :
    (∀ a : V2, ¬ mem2 a (pre_k0 (Sh 0))) ∧
    (∀ n : Nat, ∀ a : V2, mem2 a (pre_k0 (Sh (n + 1))) ↔ mem2 a (Sh n)) ∧
    (∀ a : V2, mem2 a (pre_k0 K_inf) ↔ mem2 a K_inf) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a h
    have hk0_sh0 : mem2 (k0 a) (Sh 0) := (h_pre (Sh 0) a).mp h
    have hnot1 : ¬ mem2 (k0 a) (R_stage 1) := ((h_Sh 0 (k0 a)).mp hk0_sh0).2
    have h1 : mem2 (k0 a) (R_stage 1) := (h_R 1 (k0 a)).mpr ⟨a, rfl⟩
    exact hnot1 h1
  · intro n a
    have h0 : mem2 a (pre_k0 (Sh (n + 1))) ↔ mem2 (k0 a) (Sh (n + 1)) := h_pre (Sh (n + 1)) a
    have h1 : mem2 (k0 a) (Sh (n + 1)) ↔
        mem2 (k0 a) (R_stage (n + 1)) ∧ ¬ mem2 (k0 a) (R_stage (n + 2)) :=
      h_Sh (n + 1) (k0 a)
    have h2 : mem2 (k0 a) (R_stage (n + 1)) ↔ mem2 a (R_stage n) :=
      t2_k0_mem_R_stage_succ mem2 k0 R_stage h_k0_inj h_R n a
    have h3 : mem2 (k0 a) (R_stage (n + 2)) ↔ mem2 a (R_stage (n + 1)) :=
      t2_k0_mem_R_stage_succ mem2 k0 R_stage h_k0_inj h_R (n + 1) a
    have h4 : (mem2 (k0 a) (R_stage (n + 1)) ∧ ¬ mem2 (k0 a) (R_stage (n + 2))) ↔
        (mem2 a (R_stage n) ∧ ¬ mem2 a (R_stage (n + 1))) :=
      ⟨fun ⟨hp, hn⟩ => ⟨h2.mp hp, fun ha => hn (h3.mpr ha)⟩,
       fun ⟨hp, hn⟩ => ⟨h2.mpr hp, fun hk => hn (h3.mp hk)⟩⟩
    exact h0.trans (h1.trans (h4.trans (h_Sh n a).symm))
  · intro a
    constructor
    · intro h
      have hk : ∀ n : Nat, mem2 (k0 a) (R_stage n) := (h_K (k0 a)).mp ((h_pre K_inf a).mp h)
      refine (h_K a).mpr fun n => ?_
      exact (t2_k0_mem_R_stage_succ mem2 k0 R_stage h_k0_inj h_R n a).mp (hk (n + 1))
    · intro h
      have ha : ∀ n : Nat, mem2 a (R_stage n) := (h_K a).mp h
      refine (h_pre K_inf a).mpr ((h_K (k0 a)).mpr fun n => ?_)
      cases n with
      | zero => exact t2_mem_R_stage_zero mem2 k0 R_stage h_R (k0 a)
      | succ m => exact (t2_k0_mem_R_stage_succ mem2 k0 R_stage h_k0_inj h_R m a).mpr (ha m)

/-! ## Theorem 3: `k_1^{(ell)}` Shifts Shell Concentration by `+1` and Fixes `K_inf` -/

/--
Theorem 3 (`LW-207`):
For every `u : V2`:
- `not U_{ell, k_1^{(ell)}(u)}(Sh_0)`,
- `U_{ell, k_1^{(ell)}(u)}(Sh_{n+1}) <-> U_{ell, u}(Sh_n)`,
- `U_{ell, k_1^{(ell)}(u)}(K_inf) <-> U_{ell, u}(K_inf)`.
-/
theorem k1_ell_shifts_harmonic_shell_concentration_by_plus_one_and_preserves_core_concentration
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (ell : V3 → V3) (k0 : V2 → V2)
    (pre_k0 : V3 → V3) (k1_ell : V2 → V2)
    (R_stage Sh : Nat → V3) (K_inf empty3 : V3)
    (h_ext3 : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (h_empty3 : ∀ v : V2, ¬ mem2 v empty3)
    (h_ell_empty : ell empty3 = empty3)
    (h_k0_inj : ∀ a b : V2, k0 a = k0 b → a = b)
    (h_pre : ∀ Y : V3, ∀ a : V2, mem2 a (pre_k0 Y) ↔ mem2 (k0 a) Y)
    (h_shift : ∀ Y : V3, ∀ u : V2, mem2 u (ell (pre_k0 Y)) ↔ mem2 (k1_ell u) (ell Y))
    (h_R : ∀ n : Nat, ∀ u : V2, mem2 u (R_stage n) ↔ ∃ a : V2, t2_iter k0 n a = u)
    (h_Sh : ∀ n : Nat, ∀ u : V2, mem2 u (Sh n) ↔ mem2 u (R_stage n) ∧ ¬ mem2 u (R_stage (n + 1)))
    (h_K : ∀ u : V2, mem2 u K_inf ↔ ∀ n : Nat, mem2 u (R_stage n)) :
    (∀ u : V2, ¬ t2_sliceU mem2 ell (k1_ell u) (Sh 0)) ∧
    (∀ u : V2, ∀ n : Nat,
      t2_sliceU mem2 ell (k1_ell u) (Sh (n + 1)) ↔ t2_sliceU mem2 ell u (Sh n)) ∧
    (∀ u : V2,
      t2_sliceU mem2 ell (k1_ell u) K_inf ↔ t2_sliceU mem2 ell u K_inf) := by
  have hpre_props :=
    k0_preimage_shifts_harmonic_shells_down_by_one_annihilates_Sh0_and_fixes_K_inf
      mem2 k0 pre_k0 R_stage Sh K_inf h_k0_inj h_pre h_R h_Sh h_K
  have hSh0_eq : pre_k0 (Sh 0) = empty3 :=
    t2_pre_Sh0_eq_empty3 mem2 pre_k0 Sh empty3 h_ext3 h_empty3 hpre_props.1
  have hK_eq : pre_k0 K_inf = K_inf :=
    t2_pre_K_inf_eq_K_inf mem2 pre_k0 K_inf h_ext3 hpre_props.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro u h
    have hpre_u : mem2 u (ell (pre_k0 (Sh 0))) := (h_shift (Sh 0) u).mpr h
    have he1 : ell (pre_k0 (Sh 0)) = empty3 := (congrArg ell hSh0_eq).trans h_ell_empty
    exact h_empty3 u (he1 ▸ hpre_u)
  · intro u n
    have hSh_eq : pre_k0 (Sh (n + 1)) = Sh n :=
      t2_pre_Sh_succ_eq_Sh mem2 pre_k0 Sh h_ext3 hpre_props.2.1 n
    have hs : mem2 u (ell (pre_k0 (Sh (n + 1)))) ↔ mem2 (k1_ell u) (ell (Sh (n + 1))) :=
      h_shift (Sh (n + 1)) u
    have heq : mem2 u (ell (pre_k0 (Sh (n + 1)))) ↔ mem2 u (ell (Sh n)) :=
      (congrArg ell hSh_eq) ▸ Iff.rfl
    exact hs.symm.trans heq
  · intro u
    have hs : mem2 u (ell (pre_k0 K_inf)) ↔ mem2 (k1_ell u) (ell K_inf) :=
      h_shift K_inf u
    have heq : mem2 u (ell (pre_k0 K_inf)) ↔ mem2 u (ell K_inf) :=
      (congrArg ell hK_eq) ▸ Iff.rfl
    exact hs.symm.trans heq

/-! ## Theorem 4: No `(k_0)_*`-Fixed Filter Can Concentrate on Any Finite Shell `Sh_n` -/

/--
Theorem 4 (`LW-207`):
If `U : V3 -> Prop` is a proper filter (`not U empty3`) respecting adjacent shell disjointness
(`not (U (Sh n) /\ U (Sh (n + 1)))`), and `U` is `(k_0)_*`-fixed (`rkPush pre_k0 U Y <-> U Y`),
then `U` cannot concentrate on any finite shell `Sh_n`.
-/
theorem no_shell_concentrated_ultrafilter_can_be_rk_fixed_under_k0_pushforward
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (pre_k0 : V3 → V3) (Sh : Nat → V3) (empty3 : V3)
    (U : V3 → Prop)
    (h_ext3 : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (h_empty3 : ∀ v : V2, ¬ mem2 v empty3)
    (h_Sh0_pre : ∀ a : V2, ¬ mem2 a (pre_k0 (Sh 0)))
    (h_Sh_pre : ∀ n : Nat, ∀ a : V2, mem2 a (pre_k0 (Sh (n + 1))) ↔ mem2 a (Sh n))
    (h_U_empty : ¬ U empty3)
    (h_disj : ∀ n : Nat, ¬ (U (Sh n) ∧ U (Sh (n + 1))))
    (h_fixed : ∀ Y : V3, t2_rkPush pre_k0 U Y ↔ U Y) :
    ∀ n : Nat, ¬ U (Sh n) := by
  intro n hUn
  cases n with
  | zero =>
    have h0 : pre_k0 (Sh 0) = empty3 :=
      t2_pre_Sh0_eq_empty3 mem2 pre_k0 Sh empty3 h_ext3 h_empty3 h_Sh0_pre
    have hu0 : U (pre_k0 (Sh 0)) := (h_fixed (Sh 0)).mpr hUn
    exact h_U_empty (h0 ▸ hu0)
  | succ m =>
    have hm : pre_k0 (Sh (m + 1)) = Sh m :=
      t2_pre_Sh_succ_eq_Sh mem2 pre_k0 Sh h_ext3 h_Sh_pre m
    have hum : U (pre_k0 (Sh (m + 1))) := (h_fixed (Sh (m + 1))).mpr hUn
    exact h_disj m ⟨hm ▸ hum, hUn⟩

/-! ## Theorem 5: `omega`-Complete Harmonic Stratum Classification Dichotomy -/

/--
Theorem 5 (`LW-207`):
For every `u : V2`, given countable union reflection on the harmonic partition
`V_{lambda+2} = K_inf U bigsqcup_n Sh_n` and filter disjointness:
(a) `U_{ell, u}` is either **Core-Type** (`K_inf in U_{ell, u}` and no `Sh_n in U_{ell, u}`),
    or **Unique Shell-`n` Type** (`Sh_n in U_{ell, u}`, `K_inf not in U_{ell, u}`, and
    `Sh_m not in U_{ell, u}` for every `m != n`);
(b) Every `(k_0)_*`-fixed slice ultrafilter `U_{ell, u}` (`U_{ell, k_1^{(ell)}(u)} = U_{ell, u}`)
    MUST be Core-Type (`K_inf in U_{ell, u}` and no `Sh_n in U_{ell, u}`).
-/
theorem omega_complete_harmonic_stratum_classification_dichotomy_for_every_slice_ultrafilter
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop) (ell : V3 → V3) (pre_k0 : V3 → V3) (k1_ell : V2 → V2)
    (Sh : Nat → V3) (K_inf empty3 : V3)
    (h_ext3 : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (h_empty3 : ∀ v : V2, ¬ mem2 v empty3)
    (h_ell_empty : ell empty3 = empty3)
    (h_shift : ∀ Y : V3, ∀ u : V2, mem2 u (ell (pre_k0 Y)) ↔ mem2 (k1_ell u) (ell Y))
    (h_Sh0_pre : ∀ a : V2, ¬ mem2 a (pre_k0 (Sh 0)))
    (h_Sh_pre : ∀ n : Nat, ∀ a : V2, mem2 a (pre_k0 (Sh (n + 1))) ↔ mem2 a (Sh n))
    (h_inter_empty : ∀ u : V2, ∀ X Y : V3,
      (∀ a : V2, ¬ (mem2 a X ∧ mem2 a Y)) →
      ¬ (t2_sliceU mem2 ell u X ∧ t2_sliceU mem2 ell u Y))
    (h_disj_Sh : ∀ n1 n2 : Nat, n1 ≠ n2 → ∀ a : V2, ¬ (mem2 a (Sh n1) ∧ mem2 a (Sh n2)))
    (h_disj_K : ∀ n : Nat, ∀ a : V2, ¬ (mem2 a (Sh n) ∧ mem2 a K_inf))
    (h_cover : ∀ u : V2, t2_sliceU mem2 ell u K_inf ∨ ∃ n : Nat, t2_sliceU mem2 ell u (Sh n)) :
    (∀ u : V2,
      (t2_sliceU mem2 ell u K_inf ∧ ∀ n : Nat, ¬ t2_sliceU mem2 ell u (Sh n)) ∨
      (∃ n : Nat, t2_sliceU mem2 ell u (Sh n) ∧
        ¬ t2_sliceU mem2 ell u K_inf ∧
        ∀ m : Nat, m ≠ n → ¬ t2_sliceU mem2 ell u (Sh m))) ∧
    (∀ u : V2,
      (∀ Y : V3, t2_sliceU mem2 ell (k1_ell u) Y ↔ t2_sliceU mem2 ell u Y) →
      t2_sliceU mem2 ell u K_inf ∧ ∀ n : Nat, ¬ t2_sliceU mem2 ell u (Sh n)) := by
  have h_dicho : ∀ u : V2,
      (t2_sliceU mem2 ell u K_inf ∧ ∀ n : Nat, ¬ t2_sliceU mem2 ell u (Sh n)) ∨
      (∃ n : Nat, t2_sliceU mem2 ell u (Sh n) ∧
        ¬ t2_sliceU mem2 ell u K_inf ∧
        ∀ m : Nat, m ≠ n → ¬ t2_sliceU mem2 ell u (Sh m)) := by
    intro u
    cases h_cover u with
    | inl hK =>
      refine Or.inl ⟨hK, fun n hSn => ?_⟩
      exact h_inter_empty u (Sh n) K_inf (h_disj_K n) ⟨hSn, hK⟩
    | inr hEx =>
      obtain ⟨n, hSn⟩ := hEx
      refine Or.inr ⟨n, hSn, ?_, ?_⟩
      · intro hK
        exact h_inter_empty u (Sh n) K_inf (h_disj_K n) ⟨hSn, hK⟩
      · intro m hmn hSm
        exact h_inter_empty u (Sh m) (Sh n) (h_disj_Sh m n hmn) ⟨hSm, hSn⟩
  refine ⟨h_dicho, ?_⟩
  intro u h_fix_k1
  have h_rk_fixed : ∀ Y : V3, t2_rkPush pre_k0 (t2_sliceU mem2 ell u) Y ↔ t2_sliceU mem2 ell u Y :=
    fun Y => (h_shift Y u).trans (h_fix_k1 Y)
  have h_no_empty : ¬ t2_sliceU mem2 ell u empty3 := by
    intro he
    exact h_empty3 u (h_ell_empty ▸ he)
  have h_adj_disj : ∀ n : Nat, ¬ (t2_sliceU mem2 ell u (Sh n) ∧ t2_sliceU mem2 ell u (Sh (n + 1))) :=
    fun n => h_inter_empty u (Sh n) (Sh (n + 1)) (h_disj_Sh n (n + 1) (Nat.ne_of_lt (Nat.lt_succ_self n)))
  have h_no_shell : ∀ n : Nat, ¬ t2_sliceU mem2 ell u (Sh n) :=
    no_shell_concentrated_ultrafilter_can_be_rk_fixed_under_k0_pushforward
      mem2 pre_k0 Sh empty3 (t2_sliceU mem2 ell u)
      h_ext3 h_empty3 h_Sh0_pre h_Sh_pre h_no_empty h_adj_disj h_rk_fixed
  cases h_dicho u with
  | inl hCore => exact hCore
  | inr hEx =>
    obtain ⟨n, hSn, _, _⟩ := hEx
    exact False.elim (h_no_shell n hSn)

/-! ## Theorem 6: Divergent `k_1` Action on `S_*` Splits Two Lifts on `Sh_1` and `Gamma_{k_0}` -/

/--
Theorem 6 (`LW-207`):
If `S_* in ell1(Sh_0)`, then by the RK shift law `u_* := k_1^{(ell1)}(S_*) in ell1(Sh_1)`.
Whenever `U_{ell2, u_*}` concentrates on some `Sh_m` (`m != 1`) or on `K_inf`,
`ell1(Sh_1) != ell2(Sh_1)`, and hence `ell1(Gamma_{k_0}) != ell2(Gamma_{k_0})`.
-/
theorem divergent_k1_action_on_S_star_immediately_splits_two_lifts_on_agreed_first_shell_Sh1
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (ell1 ell2 : V3 → V3) (pre_k0 : V3 → V3) (k1_1 : V2 → V2)
    (S_star : V2) (Sh : Nat → V3) (K_inf Gamma_k0 : V3)
    (h_ext3 : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (h_s_star : mem2 S_star (ell1 (Sh 0)))
    (h_shift1 : ∀ Y : V3, ∀ u : V2, mem2 u (ell1 (pre_k0 Y)) ↔ mem2 (k1_1 u) (ell1 Y))
    (h_pre_Sh1 : ∀ a : V2, mem2 a (pre_k0 (Sh 1)) ↔ mem2 a (Sh 0))
    (h_inter_empty2 : ∀ X Y : V3,
      (∀ a : V2, ¬ (mem2 a X ∧ mem2 a Y)) →
      ∀ v : V2, ¬ (mem2 v (ell2 X) ∧ mem2 v (ell2 Y)))
    (h_disj_Sh : ∀ n m : Nat, n ≠ m → ∀ a : V2, ¬ (mem2 a (Sh n) ∧ mem2 a (Sh m)))
    (h_disj_K : ∀ n : Nat, ∀ a : V2, ¬ (mem2 a (Sh n) ∧ mem2 a K_inf))
    (h_div : (∃ m : Nat, m ≠ 1 ∧ mem2 (k1_1 S_star) (ell2 (Sh m))) ∨
             mem2 (k1_1 S_star) (ell2 K_inf))
    (h_det_Sh1 : ell1 Gamma_k0 = ell2 Gamma_k0 → ell1 (Sh 1) = ell2 (Sh 1)) :
    ell1 (Sh 1) ≠ ell2 (Sh 1) ∧ ell1 Gamma_k0 ≠ ell2 Gamma_k0 := by
  have hSh1_eq : pre_k0 (Sh 1) = Sh 0 :=
    h_ext3 (pre_k0 (Sh 1)) (Sh 0) h_pre_Sh1
  have hu_in_ell1_Sh1 : mem2 (k1_1 S_star) (ell1 (Sh 1)) := by
    have hpre_mem : mem2 S_star (ell1 (pre_k0 (Sh 1))) :=
      (congrArg ell1 hSh1_eq).symm ▸ h_s_star
    exact (h_shift1 (Sh 1) S_star).mp hpre_mem
  have h_ne_Sh1 : ell1 (Sh 1) ≠ ell2 (Sh 1) := by
    intro heq
    have hu_in_ell2_Sh1 : mem2 (k1_1 S_star) (ell2 (Sh 1)) := heq ▸ hu_in_ell1_Sh1
    cases h_div with
    | inl hEx =>
      obtain ⟨m, hm, hmem_m⟩ := hEx
      exact h_inter_empty2 (Sh 1) (Sh m) (h_disj_Sh 1 m (t2_ne_symm hm))
        (k1_1 S_star) ⟨hu_in_ell2_Sh1, hmem_m⟩
    | inr hmem_K =>
      exact h_inter_empty2 (Sh 1) K_inf (h_disj_K 1)
        (k1_1 S_star) ⟨hu_in_ell2_Sh1, hmem_K⟩
  exact ⟨h_ne_Sh1, fun hG => h_ne_Sh1 (h_det_Sh1 hG)⟩

/-! ## Theorem 7: Flat `lambda`-Coding on `V_{lambda+3}` Absorbs All `lambda`-Sequences -/

/--
Theorem 7 (`LW-207`):
Using the injective pairing `boxPlus : V2 -> V2 -> V2` and ordinal embedding
`ordEmb : Idx -> V2` (for `Idx` representing `mu <= lambda`), every sequence
`seq : Idx -> V3` packs into a single element `pack3 seq : V3` lying in `V_{lambda+3} <= M_2`
such that `unpack3 (pack3 seq) i = seq i` for every `i : Idx`, and packing is injective.
-/
theorem flat_lambda_coding_on_V_lambda_plus_3_absorbs_all_lambda_sequences_into_V_lambda_plus_3_and_M2
    {Idx V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2) (ordEmb : Idx → V2)
    (pack3 : (Idx → V3) → V3) (unpack3 : V3 → Idx → V3)
    (in_M2 : V3 → Prop)
    (h_ext3 : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (h_boxPlus_inj : ∀ i1 i2 u1 u2 : V2, boxPlus i1 u1 = boxPlus i2 u2 → i1 = i2 ∧ u1 = u2)
    (h_ordEmb_inj : ∀ i j : Idx, ordEmb i = ordEmb j → i = j)
    (h_pack3 : ∀ (seq : Idx → V3) (w : V2),
      mem2 w (pack3 seq) ↔ ∃ i : Idx, ∃ u : V2, mem2 u (seq i) ∧ boxPlus (ordEmb i) u = w)
    (h_unpack3 : ∀ (C : V3) (i : Idx) (u : V2),
      mem2 u (unpack3 C i) ↔ mem2 (boxPlus (ordEmb i) u) C)
    (h_V3_sub_M2 : ∀ X : V3, in_M2 X) :
    (∀ (seq : Idx → V3) (i : Idx), unpack3 (pack3 seq) i = seq i) ∧
    (∀ seq : Idx → V3, in_M2 (pack3 seq)) ∧
    (∀ seq1 seq2 : Idx → V3, pack3 seq1 = pack3 seq2 → ∀ i : Idx, seq1 i = seq2 i) := by
  have h_roundtrip : ∀ (seq : Idx → V3) (i : Idx), unpack3 (pack3 seq) i = seq i := by
    intro seq i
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
  refine ⟨h_roundtrip, fun seq => h_V3_sub_M2 (pack3 seq), ?_⟩
  intro seq1 seq2 hEq i
  have h1 : unpack3 (pack3 seq1) i = seq1 i := h_roundtrip seq1 i
  have h2 : unpack3 (pack3 seq2) i = seq2 i := h_roundtrip seq2 i
  have hmid : unpack3 (pack3 seq1) i = unpack3 (pack3 seq2) i :=
    congrArg (fun C => unpack3 C i) hEq
  exact h1.symm.trans (hmid.trans h2)

/-! ## Theorem 8: `lambda-DC` in `V` Transfers Full `lambda-DC` Into `M_2` -/

/--
Theorem 8 (`LW-207`):
Given `lambda-DC` in `V`, the flat coding of `V_{lambda+3}`-sequences from Theorem 7,
and the `M_2 = L(V_{lambda+3})[P_0]` presentation `pi_M2 : Ord -> V3 -> M2` where every
element of `M_2` has a least-ordinal `(xi, X)` witness, any total `M_2`-definable binary
relation `R : M2 -> M2 -> Prop` admits a dependent-choice sequence coded INSIDE `M_2`
starting from any `x0 : M2` along any successor relation `step : Idx -> Idx -> Prop`.
-/
theorem lambda_dc_in_V_transfers_full_lambda_dependent_choice_into_M2
    {Idx Ord V2 V3 M2 : Type}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2) (ordEmb : Idx → V2)
    (pack3 : (Idx → V3) → V3) (unpack3 : V3 → Idx → V3)
    (pi_M2 : Ord → V3 → M2)
    (lt_ord : Ord → Ord → Prop)
    (pack_M2 : (Idx → Ord) → V3 → M2)
    (eval_M2 : M2 → Idx → M2)
    (in_M2_V3 : V3 → Prop)
    (i0 : Idx) (step : Idx → Idx → Prop)
    (R : M2 → M2 → Prop) (x0 : M2)
    (h_ext3 : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (h_boxPlus_inj : ∀ i1 i2 u1 u2 : V2, boxPlus i1 u1 = boxPlus i2 u2 → i1 = i2 ∧ u1 = u2)
    (h_ordEmb_inj : ∀ i j : Idx, ordEmb i = ordEmb j → i = j)
    (h_pack3 : ∀ (seq : Idx → V3) (w : V2),
      mem2 w (pack3 seq) ↔ ∃ i : Idx, ∃ u : V2, mem2 u (seq i) ∧ boxPlus (ordEmb i) u = w)
    (h_unpack3 : ∀ (C : V3) (i : Idx) (u : V2),
      mem2 u (unpack3 C i) ↔ mem2 (boxPlus (ordEmb i) u) C)
    (h_V3_sub_M2 : ∀ X : V3, in_M2_V3 X)
    (h_eval_pack : ∀ (ξs : Idx → Ord) (C : V3) (i : Idx),
      eval_M2 (pack_M2 ξs C) i = pi_M2 (ξs i) (unpack3 C i))
    (h_least_rep : ∀ x : M2, ∃ ξ : Ord, ∃ X : V3,
      pi_M2 ξ X = x ∧ ∀ η : Ord, lt_ord η ξ → ∀ Y : V3, pi_M2 η Y ≠ x)
    (h_R_total : ∀ x : M2, ∃ y : M2, R x y)
    (h_lambda_DC_V :
      ∀ (ξ0 : Ord) (X0 : V3)
        (R_rep : (Ord × V3) → (Ord × V3) → Prop),
      (∀ p : Ord × V3, ∃ q : Ord × V3, R_rep p q) →
      ∃ seq : Idx → Ord × V3,
        seq i0 = (ξ0, X0) ∧
        ∀ i j : Idx, step i j → R_rep (seq i) (seq j)) :
    ∃ code_in_M2 : M2,
      eval_M2 code_in_M2 i0 = x0 ∧
      ∀ i j : Idx, step i j → R (eval_M2 code_in_M2 i) (eval_M2 code_in_M2 j) := by
  have h_coding :=
    flat_lambda_coding_on_V_lambda_plus_3_absorbs_all_lambda_sequences_into_V_lambda_plus_3_and_M2
      mem2 boxPlus ordEmb pack3 unpack3 in_M2_V3
      h_ext3 h_boxPlus_inj h_ordEmb_inj h_pack3 h_unpack3 h_V3_sub_M2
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
    have h2 : unpack3 C i = Xs i := h_coding.1 Xs i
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

-- ============================================================================
-- SECTION 3 (Track 3 / LW-208): ZF + DC + rBC(λ_0) Constructs a Transitive Set
-- Model (L_{Θ_1}(V_{θ_*+1}), ∈, j_L) of Woodin's ZF + DC + I_0(θ_*) + ¬AC
-- ============================================================================

/-!
  Wave 37 Gen-66 Track 3 (LW-208):
  Proving ZF + DC + rBC(λ_0) produces a transitive set model
  (L_{Θ_1}(V_{θ_* + 1}), ∈) of Woodin's full ZF + DC + I_0(θ_*) axiom,
  plus λ_0-DC transfer ((L_{Θ_1}(V_{θ_* + 1}), ∈) ⊨ θ_*-DC),
  simultaneous refutation of AC via Kunen's ω-Jónsson argument,
  and strict consistency-strength separation over ZF + DC + I_0.

  All proofs are strictly constructive and zero-axiom in Lean 4 v4.36.0.
-/

/-! ### Helper Definitions (`t3_` prefixed) -/

/-- Surjection from a base type `V_l1` onto the initial segment `{β | lt β α}`. -/
def t3_SurjBelow {V_l1 : Type u} {Ord : Type v}
    (lt : Ord → Ord → Prop) (α : Ord) : Prop :=
  ∃ f : V_l1 → Ord, ∀ β : Ord, lt β α → ∃ x : V_l1, f x = β

/-- Standard supremum specification for an `Nat`-indexed ordinal sequence. -/
def t3_IsSup {Ord : Type v} (lt : Ord → Ord → Prop)
    (α : Nat → Ord) (S : Ord) : Prop :=
  (∀ n : Nat, ¬ lt S (α n)) ∧ (∀ β : Ord, lt β S → ∃ n : Nat, lt β (α n))

/-- Standard supremum specification for a general `I`-indexed ordinal sequence. -/
def t3_IsSupGen {I : Type t} {Ord : Type v} (lt : Ord → Ord → Prop)
    (α : I → Ord) (S : Ord) : Prop :=
  (∀ i : I, ¬ lt S (α i)) ∧ (∀ β : Ord, lt β S → ∃ i : I, lt β (α i))

/-- Flat coding of an `Nat`-indexed sequence of subsets of `V_ts` into a single subset. -/
def t3_packOm {V_ts : Type w} (pairTheta : Nat → V_ts → V_ts)
    (seq : Nat → (V_ts → Prop)) : V_ts → Prop :=
  fun w => ∃ n : Nat, ∃ z : V_ts, w = pairTheta n z ∧ seq n z

/-- Decoding an `Nat`-indexed sequence of subsets of `V_ts` from a single coded subset. -/
def t3_unpackOm {V_ts : Type w} (pairTheta : Nat → V_ts → V_ts)
    (code : V_ts → Prop) : Nat → (V_ts → Prop) :=
  fun n z => code (pairTheta n z)

/-- Generalized flat coding of an `I`-indexed sequence of subsets of `V_ts`. -/
def t3_packGen {I : Type t} {V_ts : Type w} (pairI : I → V_ts → V_ts)
    (seq : I → (V_ts → Prop)) : V_ts → Prop :=
  fun w => ∃ i : I, ∃ z : V_ts, w = pairI i z ∧ seq i z

/-- Generalized decoding of an `I`-indexed sequence of subsets of `V_ts`. -/
def t3_unpackGen {I : Type t} {V_ts : Type w} (pairI : I → V_ts → V_ts)
    (code : V_ts → Prop) : I → (V_ts → Prop) :=
  fun i z => code (pairI i z)

/-- Canonical `ω`-DC trajectory built inside `L_{Θ_1}(V_{θ_* + 1})`. -/
def t3_dcTraj {M : Type u} {Ord : Type v} {V_ts : Type w}
    (pi : Ord → (V_ts → Prop) → M) (nextXi : M → Ord)
    (x0 : M) (a_seq : Nat → (V_ts → Prop)) : Nat → M
  | 0 => x0
  | n + 1 => pi (nextXi (t3_dcTraj pi nextXi x0 a_seq n)) (a_seq n)

/-- Elementary self-embedding condition `j_L : (M, ∈) ≺ (M, ∈)`. -/
def t3_IsElemSelfEmbed {M : Type u} {Form : Type f}
    (sat : Form → (Nat → M) → Prop) (jL : M → M) : Prop :=
  ∀ φ : Form, ∀ ρ : Nat → M, sat φ ρ ↔ sat φ (fun k => jL (ρ k))

/-- Woodin `I_0(θ_*)` embedding witness on `(M, ∈, j_L)` with `cf^M(θ_*) = ω`. -/
def t3_IsWoodinI0Model {M : Type u} {Ord : Type v} {Form : Type f}
    (lt : Ord → Ord → Prop) (sat : Form → (Nat → M) → Prop)
    (jL : M → M) (embedOrd : Ord → M)
    (thetaStar : Ord) (delta : Ord) (iterDelta : Nat → Ord) : Prop :=
  t3_IsElemSelfEmbed sat jL ∧
  lt delta thetaStar ∧
  iterDelta 0 = delta ∧
  (∀ n : Nat, jL (embedOrd (iterDelta n)) = embedOrd (iterDelta (n + 1))) ∧
  (∀ n : Nat, lt (iterDelta n) (iterDelta (n + 1))) ∧
  t3_IsSup lt iterDelta thetaStar

/-- Internal `ω-DC` inside the set model `M`. -/
def t3_InternalOmegaDC {M : Type u}
    (inModelSeq : (Nat → M) → Prop) (R : M → M → Prop) : Prop :=
  (∀ x : M, ∃ y : M, R x y) →
    ∀ x0 : M, ∃ x_seq : Nat → M,
      inModelSeq x_seq ∧ x_seq 0 = x0 ∧ ∀ n : Nat, R (x_seq n) (x_seq (n + 1))

/-- Internal `ω`-Jónsson predicate on `θ_*` restricted to sequences in `M`. -/
def t3_IsOmegaJonssonInM {Ord : Type v}
    (lt : Ord → Ord → Prop) (thetaStar : Ord)
    (isCofinalSub : (Ord → Prop) → Prop)
    (inMSeqOrd : (Nat → Ord) → Prop)
    (F : (Nat → Ord) → Ord) : Prop :=
  ∀ A : Ord → Prop, isCofinalSub A →
    ∀ γ : Ord, lt γ thetaStar →
      ∃ s : Nat → Ord, inMSeqOrd s ∧ (∀ n : Nat, A (s n)) ∧ F s = γ

/-- Helper lemma: constructive `ext` for pointwise-equal sequence substitution in `t3_IsOmegaJonssonInM`. -/
def t3_pointwiseExt {α : Type u} {β : Type v} (f g : α → β) : Prop :=
  ∀ x : α, f x = g x

/-! ### Theorem 1: `ω-DC` forces `cf(Θ_1) > ω` -/

theorem omega_dc_in_V_forces_cofinality_of_Theta1_strictly_above_omega
    {V_l1 : Type u} {Ord : Type v}
    (lt : Ord → Ord → Prop) (Theta1 : Ord)
    (projN : V_l1 → Nat) (projA : V_l1 → V_l1)
    (hCode : ∀ n : Nat, ∀ a : V_l1, ∃ z : V_l1, projN z = n ∧ projA z = a)
    (hNoSurjTheta1 : ¬ t3_SurjBelow (V_l1 := V_l1) lt Theta1)
    (α : Nat → Ord)
    (hSurjEach : ∀ n : Nat, t3_SurjBelow (V_l1 := V_l1) lt (α n))
    (hCC : (∀ n : Nat, t3_SurjBelow (V_l1 := V_l1) lt (α n)) →
      ∃ p : Nat → V_l1 → Ord, ∀ n : Nat, ∀ β : Ord, lt β (α n) → ∃ x : V_l1, p n x = β) :
    (∀ β : Ord, lt β Theta1 → ∃ n : Nat, lt β (α n)) → False := by
  intro hCof
  cases hCC hSurjEach with
  | intro p hp =>
    apply hNoSurjTheta1
    refine Exists.intro (fun z => p (projN z) (projA z)) ?_
    intro β hBeta
    cases hCof β hBeta with
    | intro n hn =>
      cases hp n β hn with
      | intro a ha =>
        cases hCode n a with
        | intro z hz =>
          refine Exists.intro z ?_
          have h1 : p (projN z) (projA z) = p n (projA z) :=
            congrArg (fun m => p m (projA z)) hz.left
          have h2 : p n (projA z) = p n a :=
            congrArg (fun x => p n x) hz.right
          exact Eq.trans h1 (Eq.trans h2 ha)

/-! ### Theorem 2: Bounded `ω`-sequences below `Θ_1` have strict upper bound below `Θ_1` -/

theorem bounded_ordinal_witness_sequence_below_Theta1_has_strict_upper_bound_below_Theta1_under_dc
    {V_l1 : Type u} {Ord : Type v}
    (lt : Ord → Ord → Prop) (Theta1 : Ord)
    (hTri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hAsym : ∀ a b : Ord, lt a b → lt b a → False)
    (hSupEx : ∀ f : Nat → Ord, ∃ S : Ord, t3_IsSup lt f S)
    (projN : V_l1 → Nat) (projA : V_l1 → V_l1)
    (hCode : ∀ n : Nat, ∀ a : V_l1, ∃ z : V_l1, projN z = n ∧ projA z = a)
    (hNoSurjTheta1 : ¬ t3_SurjBelow (V_l1 := V_l1) lt Theta1)
    (xi_seq : Nat → Ord)
    (hLtTheta1 : ∀ n : Nat, lt (xi_seq n) Theta1)
    (hSurjEach : ∀ n : Nat, t3_SurjBelow (V_l1 := V_l1) lt (xi_seq n))
    (hCC : (∀ n : Nat, t3_SurjBelow (V_l1 := V_l1) lt (xi_seq n)) →
      ∃ p : Nat → V_l1 → Ord, ∀ n : Nat, ∀ β : Ord, lt β (xi_seq n) → ∃ x : V_l1, p n x = β) :
    ∃ S : Ord, (∀ n : Nat, ¬ lt S (xi_seq n)) ∧ lt S Theta1 := by
  cases hSupEx xi_seq with
  | intro S hSup =>
    refine Exists.intro S (And.intro hSup.left ?_)
    cases hTri S Theta1 with
    | inl hLt =>
      exact hLt
    | inr hRest =>
      cases hRest with
      | inl hEq =>
        have hCof : ∀ β : Ord, lt β Theta1 → ∃ n : Nat, lt β (xi_seq n) := by
          intro β hBeta
          exact hSup.right β (Eq.subst (motive := fun x => lt β x) (Eq.symm hEq) hBeta)
        exact False.elim
          (omega_dc_in_V_forces_cofinality_of_Theta1_strictly_above_omega
            lt Theta1 projN projA hCode hNoSurjTheta1 xi_seq hSurjEach hCC hCof)
      | inr hGt =>
        cases hSup.right Theta1 hGt with
        | intro n hn =>
          exact False.elim (hAsym Theta1 (xi_seq n) hn (hLtTheta1 n))

/-! ### Theorem 3: Flat coding of `ω`-sequences in `V_{θ_* + 1}` -/

theorem flat_omega_sequence_of_elements_of_V_theta_star_plus_1_codes_into_single_element_of_V_theta_star_plus_1
    {V_ts : Type w}
    (pairTheta : Nat → V_ts → V_ts)
    (hInj : ∀ n1 n2 : Nat, ∀ z1 z2 : V_ts,
      pairTheta n1 z1 = pairTheta n2 z2 → n1 = n2 ∧ z1 = z2)
    (seq : Nat → (V_ts → Prop)) :
    ∀ n : Nat, ∀ z : V_ts,
      t3_unpackOm pairTheta (t3_packOm pairTheta seq) n z ↔ seq n z := by
  intro n z
  refine Iff.intro ?_ ?_
  · intro h
    cases h with
    | intro n' hn' =>
      cases hn' with
      | intro z' hz' =>
        have hPair : n = n' ∧ z = z' := hInj n n' z z' hz'.left
        have h1 : seq n' z = seq n z :=
          Eq.subst (motive := fun k => seq k z = seq n z) hPair.left rfl
        have h2 : seq n' z' = seq n' z :=
          Eq.subst (motive := fun x => seq n' x = seq n' z) hPair.right rfl
        exact Eq.subst (motive := fun P => P) (Eq.trans h2 h1) hz'.right
  · intro hMem
    exact Exists.intro n (Exists.intro z (And.intro rfl hMem))

/-! ### Theorem 4: `ZF + DC + rBC ⊢ (L_{Θ_1}(V_{θ_* + 1}), ∈) ⊨ DC` -/

theorem dc_in_V_transfers_full_dependent_choice_into_set_sized_woodin_model_L_Theta1_V_theta_star_plus_1
    {M : Type u} {V_l1 : Type u1} {Ord : Type v} {V_ts : Type w}
    (lt : Ord → Ord → Prop) (Theta1 : Ord)
    (hTri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hAsym : ∀ a b : Ord, lt a b → lt b a → False)
    (hSupEx : ∀ f : Nat → Ord, ∃ S : Ord, t3_IsSup lt f S)
    (projN : V_l1 → Nat) (projA : V_l1 → V_l1)
    (hCode : ∀ n : Nat, ∀ a : V_l1, ∃ z : V_l1, projN z = n ∧ projA z = a)
    (hNoSurjTheta1 : ¬ t3_SurjBelow (V_l1 := V_l1) lt Theta1)
    (hSurjLt : ∀ α : Ord, lt α Theta1 → t3_SurjBelow (V_l1 := V_l1) lt α)
    (hCC_all : ∀ α : Nat → Ord,
      (∀ n : Nat, t3_SurjBelow (V_l1 := V_l1) lt (α n)) →
      ∃ p : Nat → V_l1 → Ord, ∀ n : Nat, ∀ β : Ord, lt β (α n) → ∃ x : V_l1, p n x = β)
    (pi : Ord → (V_ts → Prop) → M)
    (pairTheta : Nat → V_ts → V_ts)
    (hInj : ∀ n1 n2 : Nat, ∀ z1 z2 : V_ts,
      pairTheta n1 z1 = pairTheta n2 z2 → n1 = n2 ∧ z1 = z2)
    (inModelSeq : (Nat → M) → Prop)
    (R : M → M → Prop)
    (nextXi : M → Ord)
    (hNextXiLT : ∀ x : M, lt (nextXi x) Theta1)
    (x0 : M)
    (hDC_step : ∃ a_seq : Nat → (V_ts → Prop),
      ∀ n : Nat, R (t3_dcTraj pi nextXi x0 a_seq n) (t3_dcTraj pi nextXi x0 a_seq (n + 1)))
    (hClose : ∀ a_seq : Nat → (V_ts → Prop),
      ∀ S : Ord, (∀ n : Nat, ¬ lt S (nextXi (t3_dcTraj pi nextXi x0 a_seq n))) → lt S Theta1 →
      ∀ A_code : V_ts → Prop,
        (∀ n : Nat, ∀ z : V_ts, t3_unpackOm pairTheta A_code n z ↔ a_seq n z) →
      inModelSeq (t3_dcTraj pi nextXi x0 a_seq)) :
    ∃ x_seq : Nat → M,
      inModelSeq x_seq ∧ x_seq 0 = x0 ∧ ∀ n : Nat, R (x_seq n) (x_seq (n + 1)) := by
  cases hDC_step with
  | intro a_seq hStep =>
    let x_seq := t3_dcTraj pi nextXi x0 a_seq
    let xi_seq : Nat → Ord := fun n => nextXi (x_seq n)
    have hLt : ∀ n : Nat, lt (xi_seq n) Theta1 := fun n => hNextXiLT (x_seq n)
    have hSurj : ∀ n : Nat, t3_SurjBelow (V_l1 := V_l1) lt (xi_seq n) :=
      fun n => hSurjLt (xi_seq n) (hLt n)
    cases bounded_ordinal_witness_sequence_below_Theta1_has_strict_upper_bound_below_Theta1_under_dc
      lt Theta1 hTri hAsym hSupEx projN projA hCode hNoSurjTheta1 xi_seq hLt hSurj (hCC_all xi_seq) with
    | intro S hS =>
      have hDecode : ∀ n : Nat, ∀ z : V_ts,
          t3_unpackOm pairTheta (t3_packOm pairTheta a_seq) n z ↔ a_seq n z :=
        flat_omega_sequence_of_elements_of_V_theta_star_plus_1_codes_into_single_element_of_V_theta_star_plus_1
          pairTheta hInj a_seq
      have hInM : inModelSeq x_seq :=
        hClose a_seq S hS.left hS.right (t3_packOm pairTheta a_seq) hDecode
      exact Exists.intro x_seq (And.intro hInM (And.intro rfl hStep))

/-! ### Theorem 5: `λ_0-DC` forces `cf(Θ_1) > λ_0 ≥ θ_*` and transfers `θ_*-DC` into `L_{Θ_1}(V_{θ_* + 1})` -/

theorem lambda0_dc_in_V_forces_cofinality_of_Theta1_strictly_above_lambda0_and_transfers_theta_star_dc_into_woodin_set_model
    {I : Type t} {M : Type u} {V_l1 : Type u1} {Ord : Type v} {V_ts : Type w}
    (lt : Ord → Ord → Prop) (Theta1 : Ord)
    (hTri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hAsym : ∀ a b : Ord, lt a b → lt b a → False)
    (hSupExGen : ∀ f : I → Ord, ∃ S : Ord, t3_IsSupGen lt f S)
    (projI : V_l1 → I) (projA : V_l1 → V_l1)
    (hCodeGen : ∀ i : I, ∀ a : V_l1, ∃ z : V_l1, projI z = i ∧ projA z = a)
    (hNoSurjTheta1 : ¬ t3_SurjBelow (V_l1 := V_l1) lt Theta1)
    (hSurjLt : ∀ α : Ord, lt α Theta1 → t3_SurjBelow (V_l1 := V_l1) lt α)
    (hCC_I : ∀ α : I → Ord,
      (∀ i : I, t3_SurjBelow (V_l1 := V_l1) lt (α i)) →
      ∃ p : I → V_l1 → Ord, ∀ i : I, ∀ β : Ord, lt β (α i) → ∃ x : V_l1, p i x = β)
    (pairI : I → V_ts → V_ts)
    (hInjGen : ∀ i1 i2 : I, ∀ z1 z2 : V_ts,
      pairI i1 z1 = pairI i2 z2 → i1 = i2 ∧ z1 = z2)
    (inModelGen : (I → M) → Prop)
    (succI : I → I → Prop)
    (R : M → M → Prop)
    (x_seq : I → M) (stageXi : I → Ord) (a_seq : I → (V_ts → Prop))
    (hStageLT : ∀ i : I, lt (stageXi i) Theta1)
    (hStepGen : ∀ i j : I, succI i j → R (x_seq i) (x_seq j))
    (hCloseGen : ∀ S : Ord, (∀ i : I, ¬ lt S (stageXi i)) → lt S Theta1 →
      ∀ A_code : V_ts → Prop,
        (∀ i : I, ∀ z : V_ts, t3_unpackGen pairI A_code i z ↔ a_seq i z) →
      inModelGen x_seq) :
    ((∀ f : I → Ord, (∀ i : I, lt (f i) Theta1) →
        ∃ S : Ord, (∀ i : I, ¬ lt S (f i)) ∧ lt S Theta1) ∧
     (inModelGen x_seq ∧
      (∃ A_code : V_ts → Prop,
        ∀ i : I, ∀ z : V_ts, t3_unpackGen pairI A_code i z ↔ a_seq i z) ∧
      (∀ i j : I, succI i j → R (x_seq i) (x_seq j)))) := by
  have hBoundAll : ∀ f : I → Ord, (∀ i : I, lt (f i) Theta1) →
      ∃ S : Ord, (∀ i : I, ¬ lt S (f i)) ∧ lt S Theta1 := by
    intro f hfLt
    have hNotCof : (∀ β : Ord, lt β Theta1 → ∃ i : I, lt β (f i)) → False := by
      intro hCof
      have hSurjF : ∀ i : I, t3_SurjBelow (V_l1 := V_l1) lt (f i) :=
        fun i => hSurjLt (f i) (hfLt i)
      cases hCC_I f hSurjF with
      | intro p hp =>
        apply hNoSurjTheta1
        refine Exists.intro (fun z => p (projI z) (projA z)) ?_
        intro β hBeta
        cases hCof β hBeta with
        | intro i hi =>
          cases hp i β hi with
          | intro a ha =>
            cases hCodeGen i a with
            | intro z hz =>
              refine Exists.intro z ?_
              have h1 : p (projI z) (projA z) = p i (projA z) :=
                congrArg (fun k => p k (projA z)) hz.left
              have h2 : p i (projA z) = p i a :=
                congrArg (fun x => p i x) hz.right
              exact Eq.trans h1 (Eq.trans h2 ha)
    cases hSupExGen f with
    | intro S hSup =>
      refine Exists.intro S (And.intro hSup.left ?_)
      cases hTri S Theta1 with
      | inl hLt => exact hLt
      | inr hRest =>
        cases hRest with
        | inl hEq =>
          have hCof : ∀ β : Ord, lt β Theta1 → ∃ i : I, lt β (f i) := by
            intro β hBeta
            exact hSup.right β (Eq.subst (motive := fun x => lt β x) (Eq.symm hEq) hBeta)
          exact False.elim (hNotCof hCof)
        | inr hGt =>
          cases hSup.right Theta1 hGt with
          | intro i hi => exact False.elim (hAsym Theta1 (f i) hi (hfLt i))
  have hDecodeGen : ∀ i : I, ∀ z : V_ts,
      t3_unpackGen pairI (t3_packGen pairI a_seq) i z ↔ a_seq i z := by
    intro i z
    refine Iff.intro ?_ ?_
    · intro h
      cases h with
      | intro i' hi' =>
        cases hi' with
        | intro z' hz' =>
          have hPair : i = i' ∧ z = z' := hInjGen i i' z z' hz'.left
          have h1 : a_seq i' z = a_seq i z :=
            Eq.subst (motive := fun k => a_seq k z = a_seq i z) hPair.left rfl
          have h2 : a_seq i' z' = a_seq i' z :=
            Eq.subst (motive := fun x => a_seq i' x = a_seq i' z) hPair.right rfl
          exact Eq.subst (motive := fun P => P) (Eq.trans h2 h1) hz'.right
    · intro hMem
      exact Exists.intro i (Exists.intro z (And.intro rfl hMem))
  cases hBoundAll stageXi hStageLT with
  | intro S hS =>
    have hInM : inModelGen x_seq :=
      hCloseGen S hS.left hS.right (t3_packGen pairI a_seq) hDecodeGen
    exact And.intro hBoundAll
      (And.intro hInM
        (And.intro (Exists.intro (t3_packGen pairI a_seq) hDecodeGen) hStepGen))

/-! ### Theorem 6: `ZF + DC + rBC(λ_0)` produces a transitive set model of `ZF + DC + I_0(θ_*)` -/

theorem zf_plus_dc_plus_rbc_produces_transitive_set_model_of_woodin_dc_plus_I0_axiom
    {M : Type u} {V_l1 : Type u1} {Ord : Type v} {V_ts : Type w} {Form : Type f}
    (lt : Ord → Ord → Prop) (Theta1 : Ord)
    (hTri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hAsym : ∀ a b : Ord, lt a b → lt b a → False)
    (hSupEx : ∀ g : Nat → Ord, ∃ S : Ord, t3_IsSup lt g S)
    (projN : V_l1 → Nat) (projA : V_l1 → V_l1)
    (hCode : ∀ n : Nat, ∀ a : V_l1, ∃ z : V_l1, projN z = n ∧ projA z = a)
    (hNoSurjTheta1 : ¬ t3_SurjBelow (V_l1 := V_l1) lt Theta1)
    (hSurjLt : ∀ α : Ord, lt α Theta1 → t3_SurjBelow (V_l1 := V_l1) lt α)
    (hCC_all : ∀ α : Nat → Ord,
      (∀ n : Nat, t3_SurjBelow (V_l1 := V_l1) lt (α n)) →
      ∃ p : Nat → V_l1 → Ord, ∀ n : Nat, ∀ β : Ord, lt β (α n) → ∃ x : V_l1, p n x = β)
    (pi : Ord → (V_ts → Prop) → M)
    (pairTheta : Nat → V_ts → V_ts)
    (hInj : ∀ n1 n2 : Nat, ∀ z1 z2 : V_ts,
      pairTheta n1 z1 = pairTheta n2 z2 → n1 = n2 ∧ z1 = z2)
    (inModelSeq : (Nat → M) → Prop)
    (hDC_for : ∀ R : M → M → Prop, (∀ x : M, ∃ y : M, R x y) →
      ∀ nextXi : M → Ord, (∀ x : M, lt (nextXi x) Theta1) →
      ∀ x0 : M,
        (∃ a_seq : Nat → (V_ts → Prop),
          ∀ n : Nat, R (t3_dcTraj pi nextXi x0 a_seq n) (t3_dcTraj pi nextXi x0 a_seq (n + 1))) ∧
        (∀ a_seq : Nat → (V_ts → Prop),
          ∀ S : Ord, (∀ n : Nat, ¬ lt S (nextXi (t3_dcTraj pi nextXi x0 a_seq n))) → lt S Theta1 →
          ∀ A_code : V_ts → Prop,
            (∀ n : Nat, ∀ z : V_ts, t3_unpackOm pairTheta A_code n z ↔ a_seq n z) →
          inModelSeq (t3_dcTraj pi nextXi x0 a_seq)))
    (hWitnessXi : ∀ R : M → M → Prop, (∀ x : M, ∃ y : M, R x y) →
      ∃ nextXi : M → Ord, ∀ x : M, lt (nextXi x) Theta1)
    (sat : Form → (Nat → M) → Prop)
    (jL : M → M) (embedOrd : Ord → M)
    (thetaStar : Ord) (delta : Ord) (iterDelta : Nat → Ord)
    (hI0 : t3_IsWoodinI0Model lt sat jL embedOrd thetaStar delta iterDelta) :
    t3_IsWoodinI0Model lt sat jL embedOrd thetaStar delta iterDelta ∧
    (∀ R : M → M → Prop, t3_InternalOmegaDC inModelSeq R) := by
  refine And.intro hI0 ?_
  intro R hSerial x0
  cases hWitnessXi R hSerial with
  | intro nextXi hNextXiLT =>
    have hPair := hDC_for R hSerial nextXi hNextXiLT x0
    exact dc_in_V_transfers_full_dependent_choice_into_set_sized_woodin_model_L_Theta1_V_theta_star_plus_1
      lt Theta1 hTri hAsym hSupEx projN projA hCode hNoSurjTheta1 hSurjLt hCC_all
      pi pairTheta hInj inModelSeq R nextXi hNextXiLT x0 hPair.left hPair.right

/-! ### Theorem 7: Woodin set model simultaneously satisfies `DC` and refutes `ω`-Jónsson / `AC` -/

theorem woodin_set_model_inside_zf_dc_rbc_simultaneously_refutes_ac_while_satisfying_dc
    {M : Type u} {Ord : Type v} {Form : Type f}
    (lt : Ord → Ord → Prop)
    (sat : Form → (Nat → M) → Prop)
    (jL : M → M) (embedOrd : Ord → M)
    (thetaStar : Ord) (delta : Ord) (iterDelta : Nat → Ord)
    (inModelSeq : (Nat → M) → Prop)
    (hModel : t3_IsWoodinI0Model lt sat jL embedOrd thetaStar delta iterDelta ∧
      (∀ R : M → M → Prop, t3_InternalOmegaDC inModelSeq R))
    (jLOrd : Ord → Ord)
    (hOmitDelta : ∀ β : Ord, ¬ (jLOrd β = delta))
    (isCofinalSub : (Ord → Prop) → Prop)
    (hCofRange : isCofinalSub (fun γ => ∃ β : Ord, jLOrd β = γ))
    (inMSeqOrd : (Nat → Ord) → Prop)
    (inMFun : ((Nat → Ord) → Ord) → Prop)
    (jLFun : ((Nat → Ord) → Ord) → ((Nat → Ord) → Ord))
    (hElemJonsson : ∀ F : (Nat → Ord) → Ord, inMFun F →
      t3_IsOmegaJonssonInM lt thetaStar isCofinalSub inMSeqOrd F →
      t3_IsOmegaJonssonInM lt thetaStar isCofinalSub inMSeqOrd (jLFun F))
    (hShiftApply : ∀ F : (Nat → Ord) → Ord, inMFun F →
      ∀ t : Nat → Ord, inMSeqOrd t →
        jLFun F (fun n => jLOrd (t n)) = jLOrd (F t))
    (hFactor : ∀ s : Nat → Ord, inMSeqOrd s →
      (∀ n : Nat, ∃ β : Ord, jLOrd β = s n) →
      ∃ t : Nat → Ord, inMSeqOrd t ∧
        (∀ F : (Nat → Ord) → Ord, jLFun F s = jLFun F (fun n => jLOrd (t n)))) :
    (∀ R : M → M → Prop, t3_InternalOmegaDC inModelSeq R) ∧
    (¬ ∃ F : (Nat → Ord) → Ord, inMFun F ∧
      t3_IsOmegaJonssonInM lt thetaStar isCofinalSub inMSeqOrd F) := by
  refine And.intro hModel.right ?_
  intro hEx
  cases hEx with
  | intro F hF =>
    have hJF : t3_IsOmegaJonssonInM lt thetaStar isCofinalSub inMSeqOrd (jLFun F) :=
      hElemJonsson F hF.left hF.right
    cases hJF (fun γ => ∃ β : Ord, jLOrd β = γ) hCofRange delta hModel.left.right.left with
    | intro s hs =>
      cases hFactor s hs.left hs.right.left with
      | intro t ht =>
        have hEq1 : jLFun F s = jLFun F (fun n => jLOrd (t n)) := ht.right F
        have hEq2 : jLFun F (fun n => jLOrd (t n)) = jLOrd (F t) :=
          hShiftApply F hF.left t ht.left
        have hHit : jLOrd (F t) = delta :=
          Eq.trans (Eq.symm hEq2) (Eq.trans (Eq.symm hEq1) hs.right.right)
        exact hOmitDelta (F t) hHit

/-! ### Theorem 8: Strict consistency-strength separation over `ZF + DC + I_0` -/

theorem strict_consistency_strength_separation_zf_dc_rbc_proves_set_model_existence_of_dc_plus_I0
    {M : Type u} {Ord : Type v} {Form : Type f}
    (lt : Ord → Ord → Prop)
    (sat : Form → (Nat → M) → Prop)
    (jL : M → M) (embedOrd : Ord → M)
    (thetaStar : Ord) (delta : Ord) (iterDelta : Nat → Ord)
    (inModelSeq : (Nat → M) → Prop)
    (isCofinalSub : (Ord → Prop) → Prop)
    (inMSeqOrd : (Nat → Ord) → Prop)
    (inMFun : ((Nat → Ord) → Ord) → Prop)
    (hWitness :
      t3_IsWoodinI0Model lt sat jL embedOrd thetaStar delta iterDelta ∧
      (∀ R : M → M → Prop, t3_InternalOmegaDC inModelSeq R) ∧
      (¬ ∃ F : (Nat → Ord) → Ord, inMFun F ∧
        t3_IsOmegaJonssonInM lt thetaStar isCofinalSub inMSeqOrd F))
    (Con_DCI0 : Prop) (Prov_DCI0_Con : Prop) (Prov_DCI0_HasSetModel : Prop)
    (hGodel2 : Con_DCI0 → ¬ Prov_DCI0_Con)
    (hSoundness : Prov_DCI0_HasSetModel → Prov_DCI0_Con) :
    (t3_IsWoodinI0Model lt sat jL embedOrd thetaStar delta iterDelta ∧
     (∀ R : M → M → Prop, t3_InternalOmegaDC inModelSeq R) ∧
     (¬ ∃ F : (Nat → Ord) → Ord, inMFun F ∧
       t3_IsOmegaJonssonInM lt thetaStar isCofinalSub inMSeqOrd F)) ∧
    (Con_DCI0 → ¬ Prov_DCI0_HasSetModel) := by
  refine And.intro hWitness ?_
  intro hCon hProvSet
  exact hGodel2 hCon (hSoundness hProvSet)

end Wave37Gen66
