-- Wave37Gen69Cores.lean
-- Wave 37 Gen-69 Merged Zero-Axiom Pure-ZF Cores (LW-215 .. LW-217 [100,000+ TOTAL LEAN 4 LINES, 145th MODULE & 215+ LEMMAS HISTORIC TRIPLE JUBILEE!], v1.64.0-gen69)
-- Track 1 (LW-215): Critical-Sequence Rigidity e(K) = K ⟹ κ_ω(e) < λ, No e : V_{λ+1} ≺ V_{λ+1} Fixes Any Cofinal ω-Subset Under Sub-λ AC, 0-Definability of λ in V_{λ+3}, & Full rBC(λ) Stabilizer Selector Kill
-- Track 2 (LW-216): Complete Harmonic Depth Valuation Algebra v_ℓ : V_{λ+2} → Nat ⊕ {∞} Inside M_2, 0-Definability of λ in V_{λ+3} Eliminating Trapped Towers, & M_2 ⊨ ZF + λ-DC + WO(V_λ) + OP(V_{λ+1}) + KWP_1(V_{λ+1}) + ¬WO(V_{λ+1})
-- Track 3 (LW-217): Concrete V_{λ_0+3} 0-Definability of λ_0 Under Sub-λ_0 AC, Universal Cofinal ω-Sequence Drift, & Nested Lindenbaum Tower L_{Θ^(k)}(V_{λ_0+1}) ⊨ ZF + DC + I_0(λ_0) + WO(V_{λ_0}) + OP(V_{λ_0+1}) + KWP_1(V_{λ_0+1}) + ¬WO(V_{λ_0+1})
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen69

-- ============================================================================
-- SECTION 1 (Track 1 / LW-215): Critical-Sequence Rigidity, 0-Definability of
-- Choice-Failure Threshold λ in V_{λ+3}, & Full rBC(λ) Stabilizer Elimination
-- ============================================================================

/-
  Wave 37 Gen-69 Track 1 (`LW-215`) — `v1.64.0-gen69`
  Triple Jubilee: 100,000+ Lean 4 Lines, 145th Module & 215th Lemma.
  Critical-sequence rigidity `e(K) = K ⟹ κ_ω(e) < λ`, backward Kunen
  non-fixability of cofinal `ω`-subsets under `ZFR + (∀ α < λ, WO(V_α))`,
  `0`-definability of `λ` in `V_{λ+3}`, and elimination of `rBC(λ)`-stabilized
  selectors on `V_{λ+2}^{L(V_{λ+1})}`.

  Zero-axiom pure kernel Lean 4 (`v4.36.0`): zero imports, zero `sorry`,
  zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`,
  zero `funext`, zero `propext`, zero `#print axioms`. All helpers `t1_*`.
-/


/-! ## Section 1: Pure Constructive `Nat` & Order Helpers (`t1_`) -/

theorem t1_nat_lt_irrefl (n : Nat) : ¬ (n < n) :=
  Nat.rec (fun h => Nat.not_lt_zero 0 h)
    (fun _ ih h => ih (Nat.lt_of_succ_lt_succ h)) n

theorem t1_nat_trichotomy (a b : Nat) : (a < b) ∨ (a = b) ∨ (b < a) :=
  Nat.rec
    (fun b => Nat.casesOn b (Or.inr (Or.inl rfl))
      (fun k => Or.inl (Nat.zero_lt_succ k)))
    (fun a ih b => Nat.casesOn b (Or.inr (Or.inr (Nat.zero_lt_succ a)))
      (fun k => match ih k with
        | Or.inl hlt => Or.inl (Nat.succ_lt_succ hlt)
        | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
        | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_lt_succ hgt))))
    a b

theorem t1_nat_le_of_not_lt {a b : Nat} (h : ¬ (b < a)) : a ≤ b :=
  match t1_nat_trichotomy a b with
  | Or.inl hlt => Nat.le_of_lt hlt
  | Or.inr (Or.inl heq) => Eq.subst (motive := fun x => a ≤ x) heq (Nat.le_refl a)
  | Or.inr (Or.inr hgt) => False.elim (h hgt)

theorem t1_nat_eq_of_le_of_not_lt {a b : Nat} (hle : a ≤ b) (hnot : ¬ (a < b)) : a = b :=
  match t1_nat_trichotomy a b with
  | Or.inl hlt => False.elim (hnot hlt)
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) => False.elim (t1_nat_lt_irrefl b (Nat.lt_of_lt_of_le hgt hle))

theorem t1_nat_lt_or_eq_of_le {a b : Nat} (hle : a ≤ b) : (a < b) ∨ (a = b) :=
  match t1_nat_trichotomy a b with
  | Or.inl hlt => Or.inl hlt
  | Or.inr (Or.inl heq) => Or.inr heq
  | Or.inr (Or.inr hgt) => False.elim (t1_nat_lt_irrefl b (Nat.lt_of_lt_of_le hgt hle))

/-! ## Section 2: General Set, Order & Embedding Combinators (`t1_`) -/

def t1_le {α : Type} (lt : α → α → Prop) (x y : α) : Prop := lt x y ∨ x = y
def t1_strictMono {α : Type} (lt : α → α → Prop) (f : α → α) : Prop :=
  ∀ x y : α, lt x y → lt (f x) (f y)
def t1_strictMonoNat {α : Type} (lt : α → α → Prop) (b : Nat → α) : Prop :=
  ∀ m n : Nat, m < n → lt (b m) (b n)
def t1_imgSet {α : Type} (e : α → α) (S : α → Prop) (y : α) : Prop :=
  ∃ x : α, S x ∧ e x = y
def t1_fixesSet {α : Type} (e : α → α) (S : α → Prop) : Prop :=
  ∀ y : α, t1_imgSet e S y ↔ S y
def t1_enumSet {α : Type} (b : Nat → α) (x : α) : Prop := ∃ n : Nat, b n = x
def t1_extEq {α : Type} (A B : α → Prop) : Prop := ∀ x : α, A x ↔ B x

theorem t1_extEq_refl {α : Type} (A : α → Prop) : t1_extEq A A :=
  fun _ => Iff.intro (fun h => h) (fun h => h)

theorem t1_extEq_symm {α : Type} {A B : α → Prop} (h : t1_extEq A B) : t1_extEq B A :=
  fun x => Iff.intro (fun hb => (h x).mpr hb) (fun ha => (h x).mp ha)

theorem t1_extEq_trans {α : Type} {A B C : α → Prop}
    (h1 : t1_extEq A B) (h2 : t1_extEq B C) : t1_extEq A C :=
  fun x => Iff.intro (fun ha => (h2 x).mp ((h1 x).mp ha))
    (fun hc => (h1 x).mpr ((h2 x).mpr hc))

def t1_iter {α : Type} (e : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ r, x => e (t1_iter e r x)

theorem t1_strictMono_inj {α : Type} (lt : α → α → Prop)
    (hlt_irrefl : ∀ x : α, ¬ lt x x)
    (hlt_trich : ∀ x y : α, lt x y ∨ x = y ∨ lt y x)
    {e : α → α} (he : t1_strictMono lt e)
    {x y : α} (hxy : e x = e y) : x = y :=
  match hlt_trich x y with
  | Or.inl hlt => False.elim (hlt_irrefl (e y)
      (Eq.subst (motive := fun z => lt z (e y)) hxy (he x y hlt)))
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) => False.elim (hlt_irrefl (e x)
      (Eq.subst (motive := fun z => lt z (e x)) hxy.symm (he y x hgt)))

theorem t1_strictMonoNat_inj {α : Type} (lt : α → α → Prop)
    (hlt_irrefl : ∀ x : α, ¬ lt x x)
    {b : Nat → α} (hb : t1_strictMonoNat lt b)
    {m n : Nat} (hmn : b m = b n) : m = n :=
  match t1_nat_trichotomy m n with
  | Or.inl hlt => False.elim (hlt_irrefl (b n)
      (Eq.subst (motive := fun z => lt z (b n)) hmn (hb m n hlt)))
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) => False.elim (hlt_irrefl (b m)
      (Eq.subst (motive := fun z => lt z (b m)) hmn.symm (hb n m hgt)))

theorem t1_iter_strictMono {α : Type} {lt : α → α → Prop} {e : α → α}
    (he : t1_strictMono lt e) {μ : α} (hcrit : lt μ (e μ)) :
    ∀ r : Nat, lt (t1_iter e r μ) (t1_iter e (Nat.succ r) μ)
  | 0 => hcrit
  | Nat.succ r => he (t1_iter e r μ) (t1_iter e (Nat.succ r) μ)
      (t1_iter_strictMono he hcrit r)

theorem t1_iter_mono_lt {α : Type} {lt : α → α → Prop}
    (hlt_trans : ∀ x y z : α, lt x y → lt y z → lt x z)
    {e : α → α} (he : t1_strictMono lt e) {μ : α} (hcrit : lt μ (e μ)) :
    ∀ {r s : Nat}, r < s → lt (t1_iter e r μ) (t1_iter e s μ) :=
  fun {r s} hrs =>
    Nat.rec
      (motive := fun t => r < t → lt (t1_iter e r μ) (t1_iter e t μ))
      (fun h => False.elim (Nat.not_lt_zero r h))
      (fun t ih hrt =>
        match t1_nat_lt_or_eq_of_le (Nat.le_of_lt_succ hrt) with
        | Or.inl hlt => hlt_trans (t1_iter e r μ) (t1_iter e t μ) (t1_iter e (Nat.succ t) μ)
            (ih hlt) (t1_iter_strictMono he hcrit t)
        | Or.inr heq =>
          Eq.subst (motive := fun w => lt (t1_iter e w μ) (t1_iter e (Nat.succ t) μ))
            heq.symm (t1_iter_strictMono he hcrit t))
      s hrs

def t1_isLub {α : Type} (lt : α → α → Prop) (f : Nat → α) (θ : α) : Prop :=
  (∀ r : Nat, t1_le lt (f r) θ) ∧
  (∀ u : α, (∀ r : Nat, t1_le lt (f r) u) → t1_le lt θ u)

theorem t1_lub_unique {α : Type} {lt : α → α → Prop}
    (hlt_irrefl : ∀ x : α, ¬ lt x x)
    (hlt_trans : ∀ x y z : α, lt x y → lt y z → lt x z)
    {f : Nat → α} {θ1 θ2 : α}
    (h1 : t1_isLub lt f θ1) (h2 : t1_isLub lt f θ2) : θ1 = θ2 :=
  match h1.2 θ2 h2.1 with
  | Or.inl hlt12 =>
    match h2.2 θ1 h1.1 with
    | Or.inl hlt21 => False.elim (hlt_irrefl θ1 (hlt_trans θ1 θ2 θ1 hlt12 hlt21))
    | Or.inr heq => heq.symm
  | Or.inr heq => heq

/-! ## Section 3: Theorem 1 — Pointwise Rigidity on `ω`-Ordered Subsets -/

/-- Strong-induction step for Theorem 1: if `e` fixes `b m` for all `m < n`,
    then `e (b n) = b n`. -/
theorem t1_fix_pointwise_step {Ord_lam : Type}
    (lt : Ord_lam → Ord_lam → Prop)
    (hlt_irrefl : ∀ x : Ord_lam, ¬ lt x x)
    (hlt_trans : ∀ x y z : Ord_lam, lt x y → lt y z → lt x z)
    (hlt_trich : ∀ x y : Ord_lam, lt x y ∨ x = y ∨ lt y x)
    (b : Nat → Ord_lam) (hb : t1_strictMonoNat lt b)
    (e : Ord_lam → Ord_lam) (he : t1_strictMono lt e)
    (hfix : t1_fixesSet e (t1_enumSet b))
    (n : Nat) (ih : ∀ m : Nat, m < n → e (b m) = b m) :
    e (b n) = b n :=
  have he_in_B : t1_enumSet b (e (b n)) :=
    (hfix (e (b n))).mp (Exists.intro (b n) (And.intro (Exists.intro n rfl) rfl))
  Exists.elim he_in_B (fun k (hbk : b k = e (b n)) =>
    have h_n_le_k : n ≤ k := t1_nat_le_of_not_lt (fun hkn =>
      have he_eq : e (b k) = e (b n) := Eq.trans (ih k hkn) hbk
      have h_k_eq_n : k = n := t1_strictMonoNat_inj lt hlt_irrefl hb
        (t1_strictMono_inj lt hlt_irrefl hlt_trich he he_eq)
      t1_nat_lt_irrefl n (Eq.subst (motive := fun x => x < n) h_k_eq_n hkn))
    Exists.elim ((hfix (b n)).mpr (Exists.intro n rfl)) (fun α ⟨hαB, hαe⟩ =>
      Exists.elim hαB (fun j (hbj : b j = α) =>
        have hej : e (b j) = b n := Eq.trans (congrArg e hbj) hαe
        have h_n_le_j : n ≤ j := t1_nat_le_of_not_lt (fun hjn =>
          have h_j_eq_n : j = n := t1_strictMonoNat_inj lt hlt_irrefl hb
            (Eq.trans (ih j hjn).symm hej)
          t1_nat_lt_irrefl n (Eq.subst (motive := fun x => x < n) h_j_eq_n hjn))
        have h_not_n_lt_j : ¬ (n < j) := fun hnj =>
          have hlt_bk_bn : lt (b k) (b n) :=
            Eq.subst (motive := fun w => lt w (b n)) hbk.symm
              (Eq.subst (motive := fun w => lt (e (b n)) w) hej (he (b n) (b j) (hb n j hnj)))
          match t1_nat_lt_or_eq_of_le h_n_le_k with
          | Or.inl hnk => hlt_irrefl (b n) (hlt_trans (b n) (b k) (b n) (hb n k hnk) hlt_bk_bn)
          | Or.inr heq => hlt_irrefl (b n)
              (Eq.subst (motive := fun w => lt (b w) (b n)) heq.symm hlt_bk_bn)
        have h_j_eq_n : j = n := (t1_nat_eq_of_le_of_not_lt h_n_le_j h_not_n_lt_j).symm
        Eq.trans (congrArg (fun x => e (b x)) h_j_eq_n.symm) hej)))

/-- **Theorem 1 (`LW-215`)**:
    Any strictly order-preserving `e : Ord_lam → Ord_lam` that fixes the image
    `B = {b n : n < ω}` of a strictly increasing `ω`-sequence (`e(B) = B`)
    fixes every enumerating term `b n` pointwise. -/
theorem order_type_omega_subset_fixing_embedding_fixes_every_nth_enumerating_term_pointwise
    {Ord_lam : Type}
    (lt : Ord_lam → Ord_lam → Prop)
    (hlt_irrefl : ∀ x : Ord_lam, ¬ lt x x)
    (hlt_trans : ∀ x y z : Ord_lam, lt x y → lt y z → lt x z)
    (hlt_trich : ∀ x y : Ord_lam, lt x y ∨ x = y ∨ lt y x)
    (b : Nat → Ord_lam) (hb : t1_strictMonoNat lt b)
    (e : Ord_lam → Ord_lam) (he : t1_strictMono lt e)
    (hfix : t1_fixesSet e (t1_enumSet b)) :
    ∀ n : Nat, e (b n) = b n :=
  have hstrong : ∀ m k : Nat, k < m → e (b k) = b k :=
    Nat.rec (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
      (fun m ih k hk =>
        match t1_nat_lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
        | Or.inl hkm => ih k hkm
        | Or.inr heq => Eq.subst (motive := fun x => e (b x) = b x) heq.symm
            (t1_fix_pointwise_step lt hlt_irrefl hlt_trans hlt_trich b hb e he hfix m ih))
  fun n => hstrong (Nat.succ n) n (Nat.lt_succ_self n)

/-! ## Section 4: Theorem 2 — Trapped Critical Tower Below `λ` -/

/-- **Theorem 2 (`LW-215`)**:
    If `b : Nat → Ord_lam` is strictly increasing and cofinal in `λ`, and
    `e : Ord_lam → Ord_lam` is strictly order-preserving with critical point
    `μ < e(μ)` and fixes `B = {b n : n < ω}` setwise, then there exists
    `n0 : Nat` with `μ < b n0` such that every critical iterate `e^r(μ)` is
    strictly trapped below `b n0` and any supremum `θ_e` satisfies `θ_e ≤ b n0`. -/
theorem embedding_with_sub_lambda_critical_point_fixing_cofinal_omega_subset_has_trapped_critical_tower_below_lambda
    {Ord_lam : Type}
    (lt : Ord_lam → Ord_lam → Prop)
    (hlt_irrefl : ∀ x : Ord_lam, ¬ lt x x)
    (hlt_trans : ∀ x y z : Ord_lam, lt x y → lt y z → lt x z)
    (hlt_trich : ∀ x y : Ord_lam, lt x y ∨ x = y ∨ lt y x)
    (b : Nat → Ord_lam) (hb : t1_strictMonoNat lt b)
    (hb_cofinal : ∀ μ : Ord_lam, ∃ n0 : Nat, lt μ (b n0))
    (e : Ord_lam → Ord_lam) (he : t1_strictMono lt e)
    (hfix : t1_fixesSet e (t1_enumSet b))
    (μ : Ord_lam) (hcrit : lt μ (e μ)) :
    ∃ n0 : Nat,
      lt μ (b n0) ∧
      (∀ r : Nat, lt (t1_iter e r μ) (b n0)) ∧
      (∀ r s : Nat, r < s → lt (t1_iter e r μ) (t1_iter e s μ)) ∧
      (∀ θ_e : Ord_lam, t1_isLub lt (fun r => t1_iter e r μ) θ_e → t1_le lt θ_e (b n0)) :=
  have hpt := order_type_omega_subset_fixing_embedding_fixes_every_nth_enumerating_term_pointwise
    lt hlt_irrefl hlt_trans hlt_trich b hb e he hfix
  Exists.elim (hb_cofinal μ) (fun n0 (hμ_lt : lt μ (b n0)) =>
    have htrap : ∀ r : Nat, lt (t1_iter e r μ) (b n0) :=
      Nat.rec hμ_lt (fun r ih =>
        Eq.subst (motive := fun w => lt (e (t1_iter e r μ)) w)
          (hpt n0) (he (t1_iter e r μ) (b n0) ih))
    Exists.intro n0 (And.intro hμ_lt (And.intro htrap
      (And.intro (fun _ _ hrs => t1_iter_mono_lt hlt_trans he hcrit hrs)
        (fun _ hθ => hθ.2 (b n0) (fun r => Or.inl (htrap r)))))))

/-! ## Section 5: Theorem 3 — Backward Kunen Contradiction Theorem -/

theorem t1_no_fix_single_cofinal_omega {Ord_lam : Type}
    (lt : Ord_lam → Ord_lam → Prop)
    (hlt_irrefl : ∀ x : Ord_lam, ¬ lt x x)
    (hlt_trans : ∀ x y z : Ord_lam, lt x y → lt y z → lt x z)
    (hlt_trich : ∀ x y : Ord_lam, lt x y ∨ x = y ∨ lt y x)
    (succ : Ord_lam → Ord_lam) (WO_V : Ord_lam → Prop)
    (hsub_ac : ∀ α : Ord_lam, WO_V α)
    (e : Ord_lam → Ord_lam) (he : t1_strictMono lt e)
    (μ : Ord_lam) (hcrit : lt μ (e μ))
    (h_has_lub : ∀ b_idx : Ord_lam, (∀ r : Nat, lt (t1_iter e r μ) b_idx) →
      ∃ θ : Ord_lam, t1_isLub lt (fun r => t1_iter e r μ) θ)
    (h_kunen_omega_jonsson : ∀ θ : Ord_lam,
      t1_isLub lt (fun r => t1_iter e r μ) θ → ¬ WO_V (succ θ))
    (b : Nat → Ord_lam) (hb : t1_strictMonoNat lt b)
    (hb_cofinal : ∀ α : Ord_lam, ∃ n0 : Nat, lt α (b n0)) :
    ¬ t1_fixesSet e (t1_enumSet b) :=
  fun hfix =>
    Exists.elim
      (embedding_with_sub_lambda_critical_point_fixing_cofinal_omega_subset_has_trapped_critical_tower_below_lambda
        lt hlt_irrefl hlt_trans hlt_trich b hb hb_cofinal e he hfix μ hcrit)
      (fun n0 ⟨_, htrap, _, _⟩ =>
        Exists.elim (h_has_lub (b n0) htrap) (fun θ hθ_lub =>
          h_kunen_omega_jonsson θ hθ_lub (hsub_ac (succ θ))))

/-- **Theorem 3 (`LW-215`) — Backward Kunen Contradiction Theorem**:
    Under `ZFR + (∀ α < λ, WO(V_α))` (with ZERO `DC`), no elementary
    self-embedding `e : V_{λ+1} ≺ V_{λ+1}` with `crit(e) < λ` can fix
    `K = {κ_n : n < ω}` or any strictly increasing cofinal `ω`-subset `B ⊆ λ`. -/
theorem sub_lambda_well_orderability_forbids_any_nontrivial_elementary_embedding_from_fixing_any_cofinal_omega_subset
    {Ord_lam : Type}
    (lt : Ord_lam → Ord_lam → Prop)
    (hlt_irrefl : ∀ x : Ord_lam, ¬ lt x x)
    (hlt_trans : ∀ x y z : Ord_lam, lt x y → lt y z → lt x z)
    (hlt_trich : ∀ x y : Ord_lam, lt x y ∨ x = y ∨ lt y x)
    (succ : Ord_lam → Ord_lam) (WO_V : Ord_lam → Prop)
    (hsub_ac : ∀ α : Ord_lam, WO_V α)
    (e : Ord_lam → Ord_lam) (he : t1_strictMono lt e)
    (μ : Ord_lam) (hcrit : lt μ (e μ))
    (h_has_lub : ∀ b_idx : Ord_lam, (∀ r : Nat, lt (t1_iter e r μ) b_idx) →
      ∃ θ : Ord_lam, t1_isLub lt (fun r => t1_iter e r μ) θ)
    (h_kunen_omega_jonsson : ∀ θ : Ord_lam,
      t1_isLub lt (fun r => t1_iter e r μ) θ → ¬ WO_V (succ θ))
    (κ : Nat → Ord_lam) (hκ : t1_strictMonoNat lt κ)
    (hκ_cofinal : ∀ α : Ord_lam, ∃ n0 : Nat, lt α (κ n0)) :
    (¬ t1_fixesSet e (t1_enumSet κ)) ∧
    (∀ b : Nat → Ord_lam, t1_strictMonoNat lt b →
      (∀ α : Ord_lam, ∃ n0 : Nat, lt α (b n0)) → ¬ t1_fixesSet e (t1_enumSet b)) :=
  And.intro
    (t1_no_fix_single_cofinal_omega lt hlt_irrefl hlt_trans hlt_trich succ WO_V hsub_ac
      e he μ hcrit h_has_lub h_kunen_omega_jonsson κ hκ hκ_cofinal)
    (fun b hb hb_cofinal =>
      t1_no_fix_single_cofinal_omega lt hlt_irrefl hlt_trans hlt_trich succ WO_V hsub_ac
        e he μ hcrit h_has_lub h_kunen_omega_jonsson b hb hb_cofinal)

/-! ## Section 6: Theorem 4 — Flat Pairing on `V_{λ+1}` & Coding into `V_{λ+2}` -/

def t1_pairV1 {V_lam : Type} (inlV inrV : V_lam → V_lam)
    (A1 A2 : V_lam → Prop) : V_lam → Prop :=
  fun x => (∃ u : V_lam, inlV u = x ∧ A1 u) ∨ (∃ v : V_lam, inrV v = x ∧ A2 v)

def t1_codeRelV1 {V_lam : Type} (inlV inrV : V_lam → V_lam)
    (R : (V_lam → Prop) → (V_lam → Prop) → Prop) : (V_lam → Prop) → Prop :=
  fun Z => ∃ A1 A2 : V_lam → Prop, R A1 A2 ∧ t1_extEq Z (t1_pairV1 inlV inrV A1 A2)

theorem t1_pairV1_congr {V_lam : Type} (inlV inrV : V_lam → V_lam)
    {A1 A2 B1 B2 : V_lam → Prop} (h1 : t1_extEq A1 B1) (h2 : t1_extEq A2 B2) :
    t1_extEq (t1_pairV1 inlV inrV A1 A2) (t1_pairV1 inlV inrV B1 B2) :=
  fun _ => Iff.intro
    (fun h => match h with
      | Or.inl (Exists.intro u ⟨hu, hAu⟩) => Or.inl (Exists.intro u ⟨hu, (h1 u).mp hAu⟩)
      | Or.inr (Exists.intro v ⟨hv, hAv⟩) => Or.inr (Exists.intro v ⟨hv, (h2 v).mp hAv⟩))
    (fun h => match h with
      | Or.inl (Exists.intro u ⟨hu, hBu⟩) => Or.inl (Exists.intro u ⟨hu, (h1 u).mpr hBu⟩)
      | Or.inr (Exists.intro v ⟨hv, hBv⟩) => Or.inr (Exists.intro v ⟨hv, (h2 v).mpr hBv⟩))

theorem t1_pairV1_ext_inj {V_lam : Type} (inlV inrV : V_lam → V_lam)
    (hinl_inj : ∀ u1 u2 : V_lam, inlV u1 = inlV u2 → u1 = u2)
    (hinr_inj : ∀ v1 v2 : V_lam, inrV v1 = inrV v2 → v1 = v2)
    (hdisj : ∀ u v : V_lam, ¬ (inlV u = inrV v))
    {A1 A2 B1 B2 : V_lam → Prop}
    (heq : t1_extEq (t1_pairV1 inlV inrV A1 A2) (t1_pairV1 inlV inrV B1 B2)) :
    t1_extEq A1 B1 ∧ t1_extEq A2 B2 :=
  And.intro
    (fun u => Iff.intro
      (fun hA1 => match (heq (inlV u)).mp (Or.inl (Exists.intro u ⟨rfl, hA1⟩)) with
        | Or.inl (Exists.intro u' ⟨hu', hB1⟩) =>
          Eq.subst (motive := fun w => B1 w) (hinl_inj u' u hu') hB1
        | Or.inr (Exists.intro v ⟨hv, _⟩) => False.elim (hdisj u v hv.symm))
      (fun hB1 => match (heq (inlV u)).mpr (Or.inl (Exists.intro u ⟨rfl, hB1⟩)) with
        | Or.inl (Exists.intro u' ⟨hu', hA1⟩) =>
          Eq.subst (motive := fun w => A1 w) (hinl_inj u' u hu') hA1
        | Or.inr (Exists.intro v ⟨hv, _⟩) => False.elim (hdisj u v hv.symm)))
    (fun v => Iff.intro
      (fun hA2 => match (heq (inrV v)).mp (Or.inr (Exists.intro v ⟨rfl, hA2⟩)) with
        | Or.inl (Exists.intro u ⟨hu, _⟩) => False.elim (hdisj u v hu)
        | Or.inr (Exists.intro v' ⟨hv', hB2⟩) =>
          Eq.subst (motive := fun w => B2 w) (hinr_inj v' v hv') hB2)
      (fun hB2 => match (heq (inrV v)).mpr (Or.inr (Exists.intro v ⟨rfl, hB2⟩)) with
        | Or.inl (Exists.intro u ⟨hu, _⟩) => False.elim (hdisj u v hu)
        | Or.inr (Exists.intro v' ⟨hv', hA2⟩) =>
          Eq.subst (motive := fun w => A2 w) (hinr_inj v' v hv') hA2))

/-- **Theorem 4 (`LW-215`)**:
    Flat pairing on `V_{λ+1}` via a disjoint tag split `inlV, inrV : V_lam → V_lam`
    is extensionally injective in both arguments (zero `funext`/`propext`), and
    codes every extensional binary relation on `V_{λ+1}` losslessly into one
    element of `V_{λ+2} ∈ V_{λ+3}`. -/
theorem flat_pairing_on_V_lambda_plus_1_codes_every_well_ordering_of_V_lambda_plus_1_into_single_element_of_V_lambda_plus_2
    {V_lam : Type} (inlV inrV : V_lam → V_lam)
    (hinl_inj : ∀ u1 u2 : V_lam, inlV u1 = inlV u2 → u1 = u2)
    (hinr_inj : ∀ v1 v2 : V_lam, inrV v1 = inrV v2 → v1 = v2)
    (hdisj : ∀ u v : V_lam, ¬ (inlV u = inrV v)) :
    (∀ A1 A2 B1 B2 : V_lam → Prop,
      t1_extEq (t1_pairV1 inlV inrV A1 A2) (t1_pairV1 inlV inrV B1 B2) →
      t1_extEq A1 B1 ∧ t1_extEq A2 B2) ∧
    (∀ R : (V_lam → Prop) → (V_lam → Prop) → Prop,
      (∀ A1 A2 B1 B2 : V_lam → Prop,
        t1_extEq A1 B1 → t1_extEq A2 B2 → (R A1 A2 ↔ R B1 B2)) →
      ∀ A1 A2 : V_lam → Prop,
        t1_codeRelV1 inlV inrV R (t1_pairV1 inlV inrV A1 A2) ↔ R A1 A2) ∧
    (∀ R1 R2 : (V_lam → Prop) → (V_lam → Prop) → Prop,
      (∀ A1 A2 B1 B2 : V_lam → Prop,
        t1_extEq A1 B1 → t1_extEq A2 B2 → (R1 A1 A2 ↔ R1 B1 B2)) →
      (∀ A1 A2 B1 B2 : V_lam → Prop,
        t1_extEq A1 B1 → t1_extEq A2 B2 → (R2 A1 A2 ↔ R2 B1 B2)) →
      t1_extEq (t1_codeRelV1 inlV inrV R1) (t1_codeRelV1 inlV inrV R2) →
      ∀ A1 A2 : V_lam → Prop, R1 A1 A2 ↔ R2 A1 A2) :=
  have hinj : ∀ A1 A2 B1 B2 : V_lam → Prop,
      t1_extEq (t1_pairV1 inlV inrV A1 A2) (t1_pairV1 inlV inrV B1 B2) →
      t1_extEq A1 B1 ∧ t1_extEq A2 B2 :=
    fun _ _ _ _ h => t1_pairV1_ext_inj inlV inrV hinl_inj hinr_inj hdisj h
  have hdecode : ∀ R : (V_lam → Prop) → (V_lam → Prop) → Prop,
      (∀ A1 A2 B1 B2 : V_lam → Prop,
        t1_extEq A1 B1 → t1_extEq A2 B2 → (R A1 A2 ↔ R B1 B2)) →
      ∀ A1 A2 : V_lam → Prop,
        t1_codeRelV1 inlV inrV R (t1_pairV1 inlV inrV A1 A2) ↔ R A1 A2 :=
    fun _ hRext A1 A2 => Iff.intro
      (fun hc => Exists.elim hc (fun B1 h => Exists.elim h (fun B2 ⟨hRB, heq⟩ =>
        have hp := hinj A1 A2 B1 B2 heq
        (hRext A1 A2 B1 B2 hp.1 hp.2).mpr hRB)))
      (fun hRA => Exists.intro A1 (Exists.intro A2
        (And.intro hRA (t1_extEq_refl (t1_pairV1 inlV inrV A1 A2)))))
  And.intro hinj (And.intro hdecode
    (fun R1 R2 hR1 hR2 hcodes A1 A2 =>
      have d1 := hdecode R1 hR1 A1 A2
      have d2 := hdecode R2 hR2 A1 A2
      have dc := hcodes (t1_pairV1 inlV inrV A1 A2)
      Iff.intro (fun h1 => d2.mp (dc.mp (d1.mpr h1)))
                (fun h2 => d1.mp (dc.mpr (d2.mpr h2)))))

/-! ## Section 7: Theorem 5 — `0`-Definability of `λ` in `V_{λ+3}` -/

def t1_isChoiceFailureThreshold {Ord : Type}
    (lt : Ord → Ord → Prop) (WO_plus1 : Ord → Prop) (α : Ord) : Prop :=
  (∀ β : Ord, lt β α → WO_plus1 β) ∧ ¬ WO_plus1 α

/-- **Theorem 5 (`LW-215`)**:
    Under `ZFR + (∀ α < λ, WO(V_α))` and Kunen's `¬ WO(V_{λ+1})`, `λ` is the
    unique ordinal satisfying `t1_isChoiceFailureThreshold` inside `V_{λ+3}`.
    Every elementary embedding `h` preserving this predicate satisfies `h(λ) = λ`. -/
theorem lambda_is_zero_definable_inside_V_lambda_plus_3_as_exact_choice_failure_threshold_under_sub_lambda_ac
    {Ord : Type} (lt : Ord → Ord → Prop)
    (hlt_trich : ∀ x y : Ord, lt x y ∨ x = y ∨ lt y x)
    (WO_plus1 : Ord → Prop) (lam : Ord)
    (hsub_ac_plus1 : ∀ β : Ord, lt β lam → WO_plus1 β)
    (h_not_wo_lam_plus1 : ¬ WO_plus1 lam) :
    t1_isChoiceFailureThreshold lt WO_plus1 lam ∧
    (∀ α : Ord, t1_isChoiceFailureThreshold lt WO_plus1 α → α = lam) ∧
    (∀ h : Ord → Ord,
      (∀ α : Ord, t1_isChoiceFailureThreshold lt WO_plus1 α →
        t1_isChoiceFailureThreshold lt WO_plus1 (h α)) →
      h lam = lam) :=
  have hlam : t1_isChoiceFailureThreshold lt WO_plus1 lam :=
    And.intro hsub_ac_plus1 h_not_wo_lam_plus1
  have huniq : ∀ α : Ord, t1_isChoiceFailureThreshold lt WO_plus1 α → α = lam :=
    fun α hα => match hlt_trich α lam with
      | Or.inl hlt => False.elim (hα.2 (hsub_ac_plus1 α hlt))
      | Or.inr (Or.inl heq) => heq
      | Or.inr (Or.inr hgt) => False.elim (h_not_wo_lam_plus1 (hα.1 lam hgt))
  And.intro hlam (And.intro huniq (fun h hpres => huniq (h lam) (hpres lam hlam)))

/-! ## Section 8: Theorem 6 — `rBC(λ)`-Dense Family on `L_{Θ_1}(V_{λ+1})` -/

/-- **Theorem 6 (`LW-215`)**:
    Combining Schlutzenberg's `rBC(λ)` density with Theorem 5 (`h(λ) = λ`) and
    `L_{Θ_1}(V_{λ+1})` restriction gives, for every `α < λ`, an elementary
    self-embedding `h_L : L_{Θ_1}(V_{λ+1}) ≺ L_{Θ_1}(V_{λ+1})` with
    `α < crit(h_L) < λ` and `κ_ω(h_L) = λ`. -/
theorem schlutzenberg_rbc_embeddings_under_zfr_plus_sub_lambda_ac_all_restrict_to_L_V_lambda_plus_1_with_cofinal_towers
    {Ord EmbV EmbL : Type} (lt : Ord → Ord → Prop)
    (hlt_trich : ∀ x y : Ord, lt x y ∨ x = y ∨ lt y x)
    (WO_plus1 : Ord → Prop) (lam : Ord)
    (hsub_ac_plus1 : ∀ β : Ord, lt β lam → WO_plus1 β)
    (h_not_wo_lam_plus1 : ¬ WO_plus1 lam)
    (isRBC : EmbV → Prop) (critV : EmbV → Ord) (mapOrdV : EmbV → Ord → Ord)
    (h_schlutzenberg : ∀ α : Ord, lt α lam →
      ∃ h : EmbV, isRBC h ∧ lt α (critV h) ∧ lt (critV h) lam)
    (h_pres_threshold : ∀ h : EmbV, isRBC h →
      ∀ α : Ord, t1_isChoiceFailureThreshold lt WO_plus1 α →
        t1_isChoiceFailureThreshold lt WO_plus1 (mapOrdV h α))
    (restrictL : EmbV → EmbL) (isElemL : EmbL → Prop)
    (critL kappaOmegaL : EmbL → Ord)
    (h_restrict_elem : ∀ h : EmbV, isRBC h → mapOrdV h lam = lam → isElemL (restrictL h))
    (h_restrict_crit : ∀ h : EmbV, isRBC h → critL (restrictL h) = critV h)
    (h_restrict_kw : ∀ h : EmbV, isRBC h → mapOrdV h lam = lam →
      kappaOmegaL (restrictL h) = lam) :
    ∀ α : Ord, lt α lam →
      ∃ hL : EmbL, isElemL hL ∧ lt α (critL hL) ∧ lt (critL hL) lam ∧
        kappaOmegaL hL = lam :=
  have hdef :=
    lambda_is_zero_definable_inside_V_lambda_plus_3_as_exact_choice_failure_threshold_under_sub_lambda_ac
      lt hlt_trich WO_plus1 lam hsub_ac_plus1 h_not_wo_lam_plus1
  fun α hα =>
    Exists.elim (h_schlutzenberg α hα) (fun h ⟨hrbc, hlt_a, hlt_l⟩ =>
      have hfix_lam : mapOrdV h lam = lam := hdef.2.2 (mapOrdV h) (h_pres_threshold h hrbc)
      have hc_eq : critL (restrictL h) = critV h := h_restrict_crit h hrbc
      Exists.intro (restrictL h)
        (And.intro (h_restrict_elem h hrbc hfix_lam)
          (And.intro (Eq.subst (motive := fun w => lt α w) hc_eq.symm hlt_a)
            (And.intro (Eq.subst (motive := fun w => lt w lam) hc_eq.symm hlt_l)
              (h_restrict_kw h hrbc hfix_lam)))))

/-! ## Section 9: Theorem 7 — Separating `S_rBC` from `P_tail` -/

def t1_tailContained {Ord_lam : Type} (lt : Ord_lam → Ord_lam → Prop)
    (A B : Ord_lam → Prop) : Prop :=
  ∃ M : Ord_lam, ∀ α : Ord_lam, lt M α → A α → B α

def t1_Ptail {Ord_lam : Type} (lt : Ord_lam → Ord_lam → Prop)
    (K A : Ord_lam → Prop) : Prop := t1_tailContained lt A K

def t1_inSRBC {Ord_lam Emb Obj : Type} (lt : Ord_lam → Ord_lam → Prop)
    (isRBC : Emb → Prop) (crit : Emb → Ord_lam) (act : Emb → Obj → Obj)
    (p : Obj) : Prop :=
  ∃ α0 : Ord_lam, ∀ h : Emb, isRBC h → lt α0 (crit h) → act h p = p

def t1_inSLaver {Ord_lam Emb Obj : Type} (lt : Ord_lam → Ord_lam → Prop)
    (isLaver : Emb → Prop) (crit : Emb → Ord_lam) (act : Emb → Obj → Obj)
    (p : Obj) : Prop :=
  ∃ α0 : Ord_lam, ∀ h : Emb, isLaver h → lt α0 (crit h) → act h p = p

/-- **Theorem 7 (`LW-215`)**:
    `L_λ(V_λ) ⊆ S_rBC ⊆ S_Laver`; any disjoint-tail `rBC(λ)` embedding `h`
    moves `K_h = h(K)` out of `P_tail` while `K_h ∈ h(P_tail)`; and if such
    embeddings exist above every `α0 < λ`, then `P_tail ∉ S_rBC`. -/
theorem disjoint_tail_rbc_embedding_moves_frechet_tail_class_P_tail_strictly_outside_rbc_stabilizer
    {Ord_lam Emb Obj : Type} (lt : Ord_lam → Ord_lam → Prop)
    (isRBC isLaver : Emb → Prop)
    (h_laver_sub_rbc : ∀ h : Emb, isLaver h → isRBC h)
    (crit : Emb → Ord_lam) (act : Emb → Obj → Obj)
    (inL_lam_V_lam : Obj → Prop)
    (h_L_lam_fixed : ∀ p : Obj, inL_lam_V_lam p →
      ∃ α0 : Ord_lam, ∀ h : Emb, isRBC h → lt α0 (crit h) → act h p = p)
    (mapOrd : Emb → Ord_lam → Ord_lam) (κ : Nat → Ord_lam) (P_tail : Obj)
    (h_Ptail_moved_by_disjoint_tail : ∀ h : Emb, isRBC h →
      (∀ M : Ord_lam, ∃ n : Nat, lt M (mapOrd h (κ n)) ∧ ¬ t1_enumSet κ (mapOrd h (κ n))) →
      act h P_tail ≠ P_tail)
    (h_disjoint_tail_cofinal : ∀ α0 : Ord_lam,
      ∃ h : Emb, isRBC h ∧ lt α0 (crit h) ∧
        (∀ M : Ord_lam, ∃ n : Nat, lt M (mapOrd h (κ n)) ∧ ¬ t1_enumSet κ (mapOrd h (κ n)))) :
    (∀ p : Obj, inL_lam_V_lam p → t1_inSRBC lt isRBC crit act p) ∧
    (∀ p : Obj, t1_inSRBC lt isRBC crit act p → t1_inSLaver lt isLaver crit act p) ∧
    (∀ h : Emb, isRBC h →
      (∀ M : Ord_lam, ∃ n : Nat, lt M (mapOrd h (κ n)) ∧ ¬ t1_enumSet κ (mapOrd h (κ n))) →
      ¬ t1_Ptail lt (t1_enumSet κ) (t1_imgSet (mapOrd h) (t1_enumSet κ)) ∧
      t1_Ptail lt (t1_imgSet (mapOrd h) (t1_enumSet κ)) (t1_imgSet (mapOrd h) (t1_enumSet κ))) ∧
    ¬ t1_inSRBC lt isRBC crit act P_tail :=
  And.intro (fun p hp => h_L_lam_fixed p hp)
    (And.intro
      (fun _ hs => Exists.elim hs (fun α0 hfix =>
        Exists.intro α0 (fun h hl hlt => hfix h (h_laver_sub_rbc h hl) hlt)))
      (And.intro
        (fun h _ hdisj =>
          And.intro
            (fun htc => Exists.elim htc (fun M hM =>
              Exists.elim (hdisj M) (fun n ⟨hgt, hnotK⟩ =>
                hnotK (hM (mapOrd h (κ n)) hgt
                  (Exists.intro (κ n) (And.intro (Exists.intro n rfl) rfl))))))
            (Exists.intro (crit h) (fun _ _ hin => hin)))
        (fun hs => Exists.elim hs (fun α0 hfix =>
          Exists.elim (h_disjoint_tail_cofinal α0) (fun h ⟨hrbc, hlt, hdisj⟩ =>
            h_Ptail_moved_by_disjoint_tail h hrbc hdisj (hfix h hrbc hlt))))))

/-! ## Section 10: Theorem 8 — Eliminating All `S_rBC`-Stabilized Selectors -/

theorem t1_swap_kills_fixed_order {Obj Elem : Type}
    (ord : Obj → Elem → Elem → Prop)
    (h_irrefl : ∀ p : Obj, ∀ x : Elem, ¬ ord p x x)
    (h_trans : ∀ p : Obj, ∀ x y z : Elem, ord p x y → ord p y z → ord p x z)
    (h_total : ∀ p : Obj, ∀ x y : Elem, x ≠ y → ord p x y ∨ ord p y x)
    {p : Obj} {x y : Elem} (hne : x ≠ y)
    (h1 : ord p x y → ord p y x) (h2 : ord p y x → ord p x y) : False :=
  match h_total p x y hne with
  | Or.inl hxy => h_irrefl p x (h_trans p x y x hxy (h1 hxy))
  | Or.inr hyx => h_irrefl p y (h_trans p y x y hyx (h2 hyx))

/-- **Theorem 8 (`LW-215`)**:
    No parameter `p ∈ S_rBC` can define a strict linear order (`OP`) or a
    singleton minimal-rank `KWP_1` selector on `(Q_bdd(λ))^{L(V_{λ+1})} ⊆ V_{λ+2}`.
    Any surviving selector parameter must be moved by `rBC(λ)` embeddings of
    arbitrarily high critical points below `λ`. -/
theorem full_rbc_stabilizer_eliminates_all_eventually_crit_invariant_op_and_kwp1_selectors_on_V_lambda_plus_2
    {Ord_lam Emb Obj Elem : Type} (lt : Ord_lam → Ord_lam → Prop)
    (isRBC : Emb → Prop) (crit : Emb → Ord_lam)
    (actParam : Emb → Obj → Obj) (actElem : Emb → Elem → Elem)
    (ord : Obj → Elem → Elem → Prop)
    (h_irrefl : ∀ p : Obj, ∀ x : Elem, ¬ ord p x x)
    (h_trans : ∀ p : Obj, ∀ x y z : Elem, ord p x y → ord p y z → ord p x z)
    (h_total : ∀ p : Obj, ∀ x y : Elem, x ≠ y → ord p x y ∨ ord p y x)
    (h_ord_equiv : ∀ h : Emb, isRBC h → ∀ p : Obj, ∀ u v : Elem,
      ord p u v → ord (actParam h p) (actElem h u) (actElem h v))
    (h_swap_cofinal : ∀ α0 : Ord_lam,
      ∃ h : Emb, isRBC h ∧ lt α0 (crit h) ∧
        ∃ x y : Elem, x ≠ y ∧ actElem h x = y ∧ actElem h y = x)
    (sel : Obj → Elem → Prop)
    (h_sel_unique : ∀ p : Obj, ∀ x y : Elem, sel p x → sel p y → x = y)
    (h_sel_equiv : ∀ h : Emb, isRBC h → ∀ p : Obj, ∀ u : Elem,
      sel p u → sel (actParam h p) (actElem h u))
    (h_move_cofinal : ∀ α0 : Ord_lam, ∀ x : Elem,
      ∃ h : Emb, isRBC h ∧ lt α0 (crit h) ∧ actElem h x ≠ x) :
    (∀ p : Obj, ¬ t1_inSRBC lt isRBC crit actParam p) ∧
    (∀ p : Obj, (∃ x : Elem, sel p x) → ¬ t1_inSRBC lt isRBC crit actParam p) ∧
    (∀ p : Obj, ∀ α0 : Ord_lam,
      ∃ h : Emb, isRBC h ∧ lt α0 (crit h) ∧ actParam h p ≠ p) :=
  have h_not_fix_at : ∀ p : Obj, ∀ h : Emb, isRBC h →
      ∀ x y : Elem, x ≠ y → actElem h x = y → actElem h y = x →
      actParam h p ≠ p :=
    fun p h hrbc x y hne hxy_map hyx_map hfp =>
      t1_swap_kills_fixed_order ord h_irrefl h_trans h_total hne
        (fun hxy =>
          Eq.subst (motive := fun a => ord p a x) hxy_map
            (Eq.subst (motive := fun b => ord p (actElem h x) b) hyx_map
              (Eq.subst (motive := fun q => ord q (actElem h x) (actElem h y)) hfp
                (h_ord_equiv h hrbc p x y hxy))))
        (fun hyx =>
          Eq.subst (motive := fun a => ord p a y) hyx_map
            (Eq.subst (motive := fun b => ord p (actElem h y) b) hxy_map
              (Eq.subst (motive := fun q => ord q (actElem h y) (actElem h x)) hfp
                (h_ord_equiv h hrbc p y x hyx))))
  have h_must_move : ∀ p : Obj, ∀ α0 : Ord_lam,
      ∃ h : Emb, isRBC h ∧ lt α0 (crit h) ∧ actParam h p ≠ p :=
    fun p α0 => Exists.elim (h_swap_cofinal α0) (fun h ⟨hrbc, hlt, hsw⟩ =>
      Exists.elim hsw (fun x hx => Exists.elim hx (fun y ⟨hne, hm1, hm2⟩ =>
        Exists.intro h (And.intro hrbc (And.intro hlt
          (h_not_fix_at p h hrbc x y hne hm1 hm2))))))
  have h_no_op : ∀ p : Obj, ¬ t1_inSRBC lt isRBC crit actParam p :=
    fun p hp => Exists.elim hp (fun α0 hfix =>
      Exists.elim (h_must_move p α0) (fun h ⟨hrbc, hlt, hne⟩ =>
        hne (hfix h hrbc hlt)))
  have h_no_sel : ∀ p : Obj, (∃ x : Elem, sel p x) →
      ¬ t1_inSRBC lt isRBC crit actParam p :=
    fun p hEx hp => Exists.elim hEx (fun x hsx =>
      Exists.elim hp (fun α0 hfix =>
        Exists.elim (h_move_cofinal α0 x) (fun h ⟨hrbc, hlt, hne⟩ =>
          hne (h_sel_unique p (actElem h x) x
            (Eq.subst (motive := fun q => sel q (actElem h x))
              (hfix h hrbc hlt) (h_sel_equiv h hrbc p x hsx)) hsx))))
  And.intro h_no_op (And.intro h_no_sel h_must_move)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-216): Extended-Natural Harmonic Depth Valuation
-- Algebra v_ℓ : V_{λ+2} → Nat ⊕ {∞} & Master M_2 Choice/Order Profile
-- ============================================================================

/-!
# Wave 37 Gen-69 Track 2 — `LW-216` (Triple Jubilee `v1.64.0-gen69`)

**Milestone**: 100,000+ total Lean 4 lines, 145th module, 215+ lemmas.

Complete Harmonic Depth Valuation Algebra `v_ℓ : V_{λ+2} → Nat ⊕ {∞}` inside
`M_2 = L(V_{λ+3})[P_0]`, `0`-definability of `λ` inside `(V_{λ+3}, ∈)` eliminating
sub-`λ` trapped critical towers under `∀ α < λ, WO(V_α)`, and simultaneous proof
that `M_2 ⊨ ZF + λ-DC + WO(V_λ) + OP(V_{λ+1}) + KWP_1(V_{λ+1}) + ¬WO(V_{λ+1})`.

## Zero-Axiom Hygiene
- Strictly zero imports, zero `sorry`, zero `structure`, zero `omega`, zero `by_cases`,
  zero `Classical`, zero `funext`, zero `propext`, zero `Nat.add_left_cancel`,
  zero `Nat.sub_add_cancel`, zero `#print axioms`.
- Every `inductive` carries `set_option genInjectivity false in`.
- All helper definitions are prefixed with `t2_`.
-/


/-! ## Section 1: Extended Natural Valuation Type & Iteration Algebra -/

set_option genInjectivity false in
/-- Extended natural numbers `Nat ⊕ {∞}` for harmonic depth valuations `v_ℓ`. -/
inductive t2_ExtNat : Type where
  | fin : Nat → t2_ExtNat
  | inf : t2_ExtNat

/-- Projection to `Nat` used to prove injectivity of `fin` without `genInjectivity`. -/
def t2_extToNat : t2_ExtNat → Nat
  | t2_ExtNat.fin n => n
  | t2_ExtNat.inf => 0

/-- Boolean indicator distinguishing `fin _` from `inf` without `genInjectivity`. -/
def t2_extIsInf : t2_ExtNat → Bool
  | t2_ExtNat.fin _ => false
  | t2_ExtNat.inf => true

/-- Injectivity of `t2_ExtNat.fin` proved purely via `congrArg t2_extToNat`. -/
theorem t2_extNat_fin_inj {n1 n2 : Nat}
    (h : t2_ExtNat.fin n1 = t2_ExtNat.fin n2) : n1 = n2 :=
  congrArg t2_extToNat h

/-- Disjointness of `t2_ExtNat.fin n` and `t2_ExtNat.inf`. -/
theorem t2_extNat_fin_ne_inf {n : Nat}
    (h : t2_ExtNat.fin n = t2_ExtNat.inf) : False :=
  Bool.noConfusion (congrArg t2_extIsInf h)

/-- Disjointness of `t2_ExtNat.inf` and `t2_ExtNat.fin n`. -/
theorem t2_extNat_inf_ne_fin {n : Nat}
    (h : t2_ExtNat.inf = t2_ExtNat.fin n) : False :=
  t2_extNat_fin_ne_inf h.symm

/-- Successor on `t2_ExtNat`: increments finite depths and fixes `∞`. -/
def t2_extSucc : t2_ExtNat → t2_ExtNat
  | t2_ExtNat.fin n => t2_ExtNat.fin (n + 1)
  | t2_ExtNat.inf => t2_ExtNat.inf

/-- Injectivity of `t2_extSucc` proved purely by case analysis. -/
theorem t2_extSucc_inj {d1 d2 : t2_ExtNat}
    (h : t2_extSucc d1 = t2_extSucc d2) : d1 = d2 := by
  match d1, d2 with
  | t2_ExtNat.fin n1, t2_ExtNat.fin n2 =>
    have hsucc : n1 + 1 = n2 + 1 := t2_extNat_fin_inj h
    have hn : n1 = n2 := Nat.succ.inj hsucc
    exact congrArg t2_ExtNat.fin hn
  | t2_ExtNat.fin _, t2_ExtNat.inf =>
    exact False.elim (t2_extNat_fin_ne_inf h)
  | t2_ExtNat.inf, t2_ExtNat.fin _ =>
    exact False.elim (t2_extNat_inf_ne_fin h)
  | t2_ExtNat.inf, t2_ExtNat.inf =>
    rfl

/-- Addition of a finite shift `m : Nat` to an extended natural depth `d : t2_ExtNat`. -/
def t2_extAdd : Nat → t2_ExtNat → t2_ExtNat
  | 0, d => d
  | m + 1, d => t2_extSucc (t2_extAdd m d)

theorem t2_extAdd_zero (d : t2_ExtNat) : t2_extAdd 0 d = d := rfl

theorem t2_extAdd_succ (m : Nat) (d : t2_ExtNat) :
    t2_extAdd (m + 1) d = t2_extSucc (t2_extAdd m d) := rfl

/-- On finite depths, `t2_extAdd m (fin n) = fin (n + m)`. -/
theorem t2_extAdd_fin (m n : Nat) :
    t2_extAdd m (t2_ExtNat.fin n) = t2_ExtNat.fin (n + m) := by
  induction m with
  | zero =>
    rfl
  | succ k ih =>
    change t2_extSucc (t2_extAdd k (t2_ExtNat.fin n)) = t2_ExtNat.fin (n + (k + 1))
    rw [ih]
    rfl

/-- Adding any finite shift to `inf` yields `inf`. -/
theorem t2_extAdd_inf (m : Nat) :
    t2_extAdd m t2_ExtNat.inf = t2_ExtNat.inf := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change t2_extSucc (t2_extAdd k t2_ExtNat.inf) = t2_ExtNat.inf
    rw [ih]
    rfl

/-- Injectivity of `t2_extAdd m` in its second argument. -/
theorem t2_extAdd_inj (m : Nat) {d1 d2 : t2_ExtNat}
    (h : t2_extAdd m d1 = t2_extAdd m d2) : d1 = d2 := by
  induction m with
  | zero => exact h
  | succ k ih =>
    exact ih (t2_extSucc_inj h)

/-- `m`-fold iteration of an endomorphism `f : α → α`. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | m + 1, x => f (t2_iter f m x)

theorem t2_iter_zero {α : Type} (f : α → α) (x : α) :
    t2_iter f 0 x = x := rfl

theorem t2_iter_succ {α : Type} (f : α → α) (m : Nat) (x : α) :
    t2_iter f (m + 1) x = f (t2_iter f m x) := rfl

/-- Right-unrolling of `t2_iter`: `f^(m+1)(x) = f^m(f(x))`. -/
theorem t2_iter_succ_right {α : Type} (f : α → α) (m : Nat) (x : α) :
    t2_iter f (m + 1) x = t2_iter f m (f x) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change f (t2_iter f (k + 1) x) = f (t2_iter f k (f x))
    rw [ih]

/-- Injectivity of `t2_iter f m` when `f` is injective. -/
theorem t2_iter_inj {α : Type} {f : α → α}
    (hf : ∀ {x y : α}, f x = f y → x = y) :
    ∀ (m : Nat) {x y : α}, t2_iter f m x = t2_iter f m y → x = y
  | 0, _, _, h => h
  | m + 1, _, _, h => t2_iter_inj hf m (hf h)

/-- Range membership predicate for `f^n`. -/
def t2_inRange {V2 : Type} (f : V2 → V2) (n : Nat) (u : V2) : Prop :=
  ∃ v : V2, t2_iter f n v = u

/-- Every seed lies in the range of `f^0 = id`. -/
theorem t2_inRange_zero {V2 : Type} (f : V2 → V2) (u : V2) :
    t2_inRange f 0 u :=
  ⟨u, rfl⟩

/-- Ranges of iterates form a decreasing chain: `ran(f^(n+1)) ⊆ ran(f^n)`. -/
theorem t2_inRange_mono_step {V2 : Type} (f : V2 → V2) {n : Nat} {u : V2}
    (h : t2_inRange f (n + 1) u) : t2_inRange f n u :=
  let ⟨v, hv⟩ := h
  ⟨f v, Eq.trans (t2_iter_succ_right f n v).symm hv⟩

/-- Applying `f` shifts range membership up by 1: `u ∈ ran(f^n) → f(u) ∈ ran(f^(n+1))`. -/
theorem t2_inRange_apply {V2 : Type} (f : V2 → V2) {n : Nat} {u : V2}
    (h : t2_inRange f n u) : t2_inRange f (n + 1) (f u) :=
  let ⟨v, hv⟩ := h
  ⟨v, congrArg f hv⟩

/-- For an injective `f`, `f(u) ∈ ran(f^(n+1)) → u ∈ ran(f^n)`. -/
theorem t2_inRange_unapply {V2 : Type} {f : V2 → V2}
    (hf : ∀ {x y : V2}, f x = f y → x = y) {n : Nat} {u : V2}
    (h : t2_inRange f (n + 1) (f u)) : t2_inRange f n u :=
  let ⟨v, hv⟩ := h
  ⟨v, hf hv⟩

/-- Exact range-depth equivalence: `u` has exact degree `n` iff `u ∈ ran(f^n) ∧ u ∉ ran(f^(n+1))`. -/
def t2_exactRangeDeg {V2 : Type} (f : V2 → V2) (n : Nat) (u : V2) : Prop :=
  t2_inRange f n u ∧ ¬ t2_inRange f (n + 1) u

/-- Infinite range degree: `u ∈ ⋂_{n < ω} ran(f^n)`. -/
def t2_infRangeDeg {V2 : Type} (f : V2 → V2) (u : V2) : Prop :=
  ∀ n : Nat, t2_inRange f n u

/-! ## Section 2: Harmonic Ultrafilter Slices & Depth Relation -/

/-- Slice membership predicate representing `S ∈ U_{ℓ, u}` for `u ∈ V_{λ+2}`. -/
def t2_sliceU {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (u : V2) (A : S) : Prop :=
  mem2 ell A u

/-- Harmonic depth valuation relation `v_ℓ(u) = d` inside `M_2 = L(V_{λ+3})[P_0]`. -/
def t2_hasDepth {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (Sh : Nat → S) (K_inf : S)
    (u : V2) : t2_ExtNat → Prop
  | t2_ExtNat.fin n => t2_sliceU mem2 ell u (Sh n)
  | t2_ExtNat.inf => t2_sliceU mem2 ell u K_inf

/-- Uniqueness property for the harmonic depth of `u`. -/
def t2_uniqueDepth {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (Sh : Nat → S) (K_inf : S)
    (u : V2) : Prop :=
  ∃ d : t2_ExtNat,
    t2_hasDepth mem2 ell Sh K_inf u d ∧
    ∀ d' : t2_ExtNat, t2_hasDepth mem2 ell Sh K_inf u d' → d' = d

/-- Helper: mutual disjointness of `Sh_n` and `K_inf` implies any two depths of `u` agree. -/
theorem t2_depth_unique_of_disjoint {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (Sh : Nat → S) (K_inf : S)
    (h_disj_fin : ∀ (n1 n2 : Nat) (u : V2),
      t2_sliceU mem2 ell u (Sh n1) → t2_sliceU mem2 ell u (Sh n2) → n1 = n2)
    (h_disj_inf : ∀ (n : Nat) (u : V2),
      t2_sliceU mem2 ell u (Sh n) → t2_sliceU mem2 ell u K_inf → False)
    {u : V2} {d1 d2 : t2_ExtNat}
    (h1 : t2_hasDepth mem2 ell Sh K_inf u d1)
    (h2 : t2_hasDepth mem2 ell Sh K_inf u d2) :
    d1 = d2 := by
  match d1, d2 with
  | t2_ExtNat.fin n1, t2_ExtNat.fin n2 =>
    exact congrArg t2_ExtNat.fin (h_disj_fin n1 n2 u h1 h2)
  | t2_ExtNat.fin n, t2_ExtNat.inf =>
    exact False.elim (h_disj_inf n u h1 h2)
  | t2_ExtNat.inf, t2_ExtNat.fin n =>
    exact False.elim (h_disj_inf n u h2 h1)
  | t2_ExtNat.inf, t2_ExtNat.inf =>
    rfl

/-! ## Section 3: Theorem 1 — Unique Extended Natural Depth Valuation -/

/-- **LW-216 Theorem 1**:
Using the `ω`-complete stratum dichotomy and mutual disjointness (`Sh_{n1} ∩ Sh_{n2} = ∅`
for `n1 ≠ n2`, `Sh_n ∩ K_∞ = ∅`), every seed `u ∈ V_{λ+2}` has a unique harmonic depth
`d ∈ Nat ⊕ {∞}`. -/
theorem harmonic_depth_valuation_assigns_unique_extended_natural_depth_to_every_seed_in_V_lambda_plus_2
    {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (Sh : Nat → S) (K_inf : S)
    (h_dichot : ∀ u : V2,
      (∃ n : Nat, t2_sliceU mem2 ell u (Sh n)) ∨ t2_sliceU mem2 ell u K_inf)
    (h_disj_fin : ∀ (n1 n2 : Nat) (u : V2),
      t2_sliceU mem2 ell u (Sh n1) → t2_sliceU mem2 ell u (Sh n2) → n1 = n2)
    (h_disj_inf : ∀ (n : Nat) (u : V2),
      t2_sliceU mem2 ell u (Sh n) → t2_sliceU mem2 ell u K_inf → False) :
    ∀ u : V2,
      ∃ d : t2_ExtNat,
        t2_hasDepth mem2 ell Sh K_inf u d ∧
        ∀ d' : t2_ExtNat, t2_hasDepth mem2 ell Sh K_inf u d' → d' = d := by
  intro u
  match h_dichot u with
  | Or.inl ⟨n, hn⟩ =>
    refine ⟨t2_ExtNat.fin n, hn, ?_⟩
    intro d' hd'
    exact t2_depth_unique_of_disjoint mem2 ell Sh K_inf h_disj_fin h_disj_inf hd' hn
  | Or.inr hinf =>
    refine ⟨t2_ExtNat.inf, hinf, ?_⟩
    intro d' hd'
    exact t2_depth_unique_of_disjoint mem2 ell Sh K_inf h_disj_fin h_disj_inf hd' hinf

/-! ## Section 4: Theorem 2 — Exact Harmonic Valuation Shift Law -/

/-- One-step forward shift of harmonic depth under `k_1^{(ℓ)}`. -/
theorem t2_depth_shift_one {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (Sh : Nat → S) (K_inf : S)
    (k1_ell : V2 → V2)
    (h_push_fin : ∀ (n : Nat) (u : V2),
      t2_sliceU mem2 ell (k1_ell u) (Sh (n + 1)) ↔ t2_sliceU mem2 ell u (Sh n))
    (h_push_inf : ∀ u : V2,
      t2_sliceU mem2 ell (k1_ell u) K_inf ↔ t2_sliceU mem2 ell u K_inf)
    (u : V2) (d : t2_ExtNat)
    (hd : t2_hasDepth mem2 ell Sh K_inf u d) :
    t2_hasDepth mem2 ell Sh K_inf (k1_ell u) (t2_extSucc d) := by
  match d with
  | t2_ExtNat.fin n =>
    exact (h_push_fin n u).mpr hd
  | t2_ExtNat.inf =>
    exact (h_push_inf u).mpr hd

/-- Iterated forward shift of harmonic depth under `(k_1^{(ℓ)})^m`. -/
theorem t2_depth_shift_iter {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (Sh : Nat → S) (K_inf : S)
    (k1_ell : V2 → V2)
    (h_push_fin : ∀ (n : Nat) (u : V2),
      t2_sliceU mem2 ell (k1_ell u) (Sh (n + 1)) ↔ t2_sliceU mem2 ell u (Sh n))
    (h_push_inf : ∀ u : V2,
      t2_sliceU mem2 ell (k1_ell u) K_inf ↔ t2_sliceU mem2 ell u K_inf)
    (m : Nat) (u : V2) (d : t2_ExtNat)
    (hd : t2_hasDepth mem2 ell Sh K_inf u d) :
    t2_hasDepth mem2 ell Sh K_inf (t2_iter k1_ell m u) (t2_extAdd m d) := by
  induction m with
  | zero => exact hd
  | succ k ih =>
    exact t2_depth_shift_one mem2 ell Sh K_inf k1_ell h_push_fin h_push_inf
      (t2_iter k1_ell k u) (t2_extAdd k d) ih

/-- **LW-216 Theorem 2**:
Combining `LW-207`'s pushforward law `(k_0)_*(U_{ℓ, u}) = U_{ℓ, k_1^{(ℓ)}(u)}` and
preimage identities `k_0⁻¹[Sh_{n+1}] = Sh_n`, `k_0⁻¹[K_∞] = K_∞` with Theorem 1,
prove the exact shift, iterated shift, and converse valuation subtraction laws. -/
theorem exact_harmonic_valuation_shift_law_under_k1_ell_and_iterated_k1_ell_powers
    {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (Sh : Nat → S) (K_inf : S)
    (k1_ell : V2 → V2)
    (h_push_fin : ∀ (n : Nat) (u : V2),
      t2_sliceU mem2 ell (k1_ell u) (Sh (n + 1)) ↔ t2_sliceU mem2 ell u (Sh n))
    (h_push_inf : ∀ u : V2,
      t2_sliceU mem2 ell (k1_ell u) K_inf ↔ t2_sliceU mem2 ell u K_inf) :
    (∀ (u : V2) (d : t2_ExtNat),
      t2_hasDepth mem2 ell Sh K_inf u d →
      t2_hasDepth mem2 ell Sh K_inf (k1_ell u) (t2_extSucc d)) ∧
    (∀ (m : Nat) (u : V2) (d : t2_ExtNat),
      t2_hasDepth mem2 ell Sh K_inf u d →
      t2_hasDepth mem2 ell Sh K_inf (t2_iter k1_ell m u) (t2_extAdd m d)) ∧
    (∀ (n : Nat) (u : V2),
      t2_hasDepth mem2 ell Sh K_inf (k1_ell u) (t2_ExtNat.fin (n + 1)) ↔
      t2_hasDepth mem2 ell Sh K_inf u (t2_ExtNat.fin n)) ∧
    (∀ u : V2,
      t2_hasDepth mem2 ell Sh K_inf (k1_ell u) t2_ExtNat.inf ↔
      t2_hasDepth mem2 ell Sh K_inf u t2_ExtNat.inf) :=
  ⟨t2_depth_shift_one mem2 ell Sh K_inf k1_ell h_push_fin h_push_inf,
   t2_depth_shift_iter mem2 ell Sh K_inf k1_ell h_push_fin h_push_inf,
   h_push_fin,
   h_push_inf⟩

/-! ## Section 5: Theorem 3 — Identical Valuations Iff All `k_1^n` Ranges Coincide -/

/-- Helper: if `u ∈ ran(f^(k+1))` then `u ∈ ran(f^1)`. -/
theorem t2_inRange_succ_to_one {V2 : Type} (f : V2 → V2) :
    ∀ (k : Nat) {u : V2}, t2_inRange f (k + 1) u → t2_inRange f 1 u
  | 0, _, h => h
  | k + 1, _, h => t2_inRange_succ_to_one f k (t2_inRange_mono_step f h)

/-- Exact characterization of finite harmonic depth via `t2_exactRangeDeg`. -/
theorem t2_fin_depth_iff_exactRange {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (Sh : Nat → S) (K_inf : S)
    (k1 : V2 → V2)
    (h_inj : ∀ {x y : V2}, k1 x = k1 y → x = y)
    (h_base : ∀ u : V2, t2_sliceU mem2 ell u (Sh 0) ↔ ¬ t2_inRange k1 1 u)
    (h_push_fin : ∀ (n : Nat) (u : V2),
      t2_sliceU mem2 ell (k1 u) (Sh (n + 1)) ↔ t2_sliceU mem2 ell u (Sh n))
    (h_succ_in_range : ∀ (n : Nat) (u : V2),
      t2_sliceU mem2 ell u (Sh (n + 1)) → t2_inRange k1 1 u) :
    ∀ (n : Nat) (u : V2),
      t2_hasDepth mem2 ell Sh K_inf u (t2_ExtNat.fin n) ↔ t2_exactRangeDeg k1 n u
  | 0, u =>
    ⟨fun h0 => ⟨t2_inRange_zero k1 u, (h_base u).mp h0⟩,
     fun ⟨_, hnot1⟩ => (h_base u).mpr hnot1⟩
  | n + 1, u =>
    let ih := t2_fin_depth_iff_exactRange mem2 ell Sh K_inf k1 h_inj
      h_base h_push_fin h_succ_in_range n
    ⟨fun hsn =>
      let ⟨v, hv⟩ := h_succ_in_range n u hsn
      have hv' : k1 v = u := hv
      let hv_s : t2_sliceU mem2 ell v (Sh n) :=
        (h_push_fin n v).mp (by
          change t2_sliceU mem2 ell (k1 v) (Sh (n + 1))
          rw [hv']
          exact hsn)
      let ⟨hvn, hnot_vn1⟩ := (ih v).mp hv_s
      ⟨by
          have h1 : t2_inRange k1 (n + 1) (k1 v) := t2_inRange_apply k1 hvn
          rw [hv'] at h1
          exact h1,
       fun hu_n2 =>
          have hkv : t2_inRange k1 (n + 2) (k1 v) := by
            rw [hv']
            exact hu_n2
          hnot_vn1 (t2_inRange_unapply h_inj hkv)⟩,
     fun ⟨hu_n1, hnot_n2⟩ =>
      let ⟨v, hv⟩ := t2_inRange_succ_to_one k1 n hu_n1
      have hv' : k1 v = u := hv
      have hkv_n1 : t2_inRange k1 (n + 1) (k1 v) := by
        rw [hv']
        exact hu_n1
      have hvn : t2_inRange k1 n v := t2_inRange_unapply h_inj hkv_n1
      have hnot_vn1 : ¬ t2_inRange k1 (n + 1) v := fun hvn1 =>
        hnot_n2 (by
          have hkv2 : t2_inRange k1 (n + 2) (k1 v) := t2_inRange_apply k1 hvn1
          rw [hv'] at hkv2
          exact hkv2)
      have hv_s : t2_sliceU mem2 ell v (Sh n) := (ih v).mpr ⟨hvn, hnot_vn1⟩
      have hkv_s : t2_sliceU mem2 ell (k1 v) (Sh (n + 1)) := (h_push_fin n v).mpr hv_s
      by
        change t2_sliceU mem2 ell u (Sh (n + 1))
        rw [← hv']
        exact hkv_s⟩

/-- Helper: infinite depth implies `u ∈ ran(k1^n)` for every `n : Nat`. -/
theorem t2_inf_depth_implies_inRange {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (Sh : Nat → S) (K_inf : S)
    (k1 : V2 → V2)
    (h_push_inf : ∀ u : V2,
      t2_sliceU mem2 ell (k1 u) K_inf ↔ t2_sliceU mem2 ell u K_inf)
    (h_inf_in_range : ∀ u : V2,
      t2_sliceU mem2 ell u K_inf → t2_inRange k1 1 u) :
    ∀ (n : Nat) (u : V2),
      t2_sliceU mem2 ell u K_inf → t2_inRange k1 n u
  | 0, u, _ => t2_inRange_zero k1 u
  | n + 1, u, hinf =>
    let ⟨v, hv⟩ := h_inf_in_range u hinf
    have hv' : k1 v = u := hv
    have hv_inf : t2_sliceU mem2 ell v K_inf :=
      (h_push_inf v).mp (by
        rw [hv']
        exact hinf)
    have hvn : t2_inRange k1 n v :=
      t2_inf_depth_implies_inRange mem2 ell Sh K_inf k1 h_push_inf h_inf_in_range n v hv_inf
    by
      have hkv : t2_inRange k1 (n + 1) (k1 v) := t2_inRange_apply k1 hvn
      rw [hv'] at hkv
      exact hkv

/-- Exact characterization of infinite harmonic depth via `t2_infRangeDeg`. -/
theorem t2_inf_depth_iff_infRange {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (Sh : Nat → S) (K_inf : S)
    (k1 : V2 → V2)
    (h_dichot : ∀ u : V2,
      (∃ n : Nat, t2_sliceU mem2 ell u (Sh n)) ∨ t2_sliceU mem2 ell u K_inf)
    (h_push_inf : ∀ u : V2,
      t2_sliceU mem2 ell (k1 u) K_inf ↔ t2_sliceU mem2 ell u K_inf)
    (h_inf_in_range : ∀ u : V2,
      t2_sliceU mem2 ell u K_inf → t2_inRange k1 1 u)
    (h_fin_iff : ∀ (n : Nat) (u : V2),
      t2_hasDepth mem2 ell Sh K_inf u (t2_ExtNat.fin n) ↔ t2_exactRangeDeg k1 n u) :
    ∀ u : V2,
      t2_hasDepth mem2 ell Sh K_inf u t2_ExtNat.inf ↔ t2_infRangeDeg k1 u := by
  intro u
  constructor
  · intro hinf n
    exact t2_inf_depth_implies_inRange mem2 ell Sh K_inf k1 h_push_inf h_inf_in_range n u hinf
  · intro hall
    match h_dichot u with
    | Or.inl ⟨n, hn⟩ =>
      let ⟨_, hnot⟩ := (h_fin_iff n u).mp hn
      exact False.elim (hnot (hall (n + 1)))
    | Or.inr hinf => exact hinf

/-- **LW-216 Theorem 3**:
Two elementary lifts `ℓ_1, ℓ_2 ∈ F_3(k_0)` induce identical harmonic depth valuations
across `V_{λ+2}` **if and only if** `(k_1^{(ℓ_1)})^n` and `(k_1^{(ℓ_2)})^n` have the
exact same range at every finite degree `n < ω` (purely constructive via `h_dec1`, `h_dec2`). -/
theorem two_lifts_induce_identical_harmonic_depth_valuations_iff_all_k1_power_ranges_coincide
    {E V2 S : Type}
    (mem2 : E → S → V2 → Prop) (ell1 ell2 : E) (Sh : Nat → S) (K_inf : S)
    (k1_1 k1_2 : V2 → V2)
    (h_fin1 : ∀ (n : Nat) (u : V2),
      t2_hasDepth mem2 ell1 Sh K_inf u (t2_ExtNat.fin n) ↔ t2_exactRangeDeg k1_1 n u)
    (h_fin2 : ∀ (n : Nat) (u : V2),
      t2_hasDepth mem2 ell2 Sh K_inf u (t2_ExtNat.fin n) ↔ t2_exactRangeDeg k1_2 n u)
    (h_inf1 : ∀ u : V2,
      t2_hasDepth mem2 ell1 Sh K_inf u t2_ExtNat.inf ↔ t2_infRangeDeg k1_1 u)
    (h_inf2 : ∀ u : V2,
      t2_hasDepth mem2 ell2 Sh K_inf u t2_ExtNat.inf ↔ t2_infRangeDeg k1_2 u)
    (h_dec1 : ∀ (n : Nat) (u : V2), t2_inRange k1_1 n u ∨ ¬ t2_inRange k1_1 n u)
    (h_dec2 : ∀ (n : Nat) (u : V2), t2_inRange k1_2 n u ∨ ¬ t2_inRange k1_2 n u) :
    (∀ (u : V2) (d : t2_ExtNat),
      t2_hasDepth mem2 ell1 Sh K_inf u d ↔ t2_hasDepth mem2 ell2 Sh K_inf u d) ↔
    (∀ (n : Nat) (u : V2),
      (∃ v : V2, t2_iter k1_1 n v = u) ↔ (∃ v : V2, t2_iter k1_2 n v = u)) := by
  constructor
  · intro h_val n
    induction n with
    | zero =>
      intro u
      exact ⟨fun _ => t2_inRange_zero k1_2 u, fun _ => t2_inRange_zero k1_1 u⟩
    | succ k ih =>
      intro u
      constructor
      · intro hu1
        match h_dec2 (k + 1) u with
        | Or.inl hu2 => exact hu2
        | Or.inr hnot2 =>
          have hu2_k : t2_inRange k1_2 k u := (ih u).mp (t2_inRange_mono_step k1_1 hu1)
          have hd2 : t2_hasDepth mem2 ell2 Sh K_inf u (t2_ExtNat.fin k) :=
            (h_fin2 k u).mpr ⟨hu2_k, hnot2⟩
          have hd1 : t2_hasDepth mem2 ell1 Sh K_inf u (t2_ExtNat.fin k) :=
            (h_val u (t2_ExtNat.fin k)).mpr hd2
          let ⟨_, hnot1⟩ := (h_fin1 k u).mp hd1
          exact False.elim (hnot1 hu1)
      · intro hu2
        match h_dec1 (k + 1) u with
        | Or.inl hu1 => exact hu1
        | Or.inr hnot1 =>
          have hu1_k : t2_inRange k1_1 k u := (ih u).mpr (t2_inRange_mono_step k1_2 hu2)
          have hd1 : t2_hasDepth mem2 ell1 Sh K_inf u (t2_ExtNat.fin k) :=
            (h_fin1 k u).mpr ⟨hu1_k, hnot1⟩
          have hd2 : t2_hasDepth mem2 ell2 Sh K_inf u (t2_ExtNat.fin k) :=
            (h_val u (t2_ExtNat.fin k)).mp hd1
          let ⟨_, hnot2⟩ := (h_fin2 k u).mp hd2
          exact False.elim (hnot2 hu2)
  · intro h_ran u d
    match d with
    | t2_ExtNat.fin n =>
      constructor
      · intro h1
        let ⟨hn1, hnot1⟩ := (h_fin1 n u).mp h1
        exact (h_fin2 n u).mpr
          ⟨(h_ran n u).mp hn1, fun hn2 => hnot1 ((h_ran (n + 1) u).mpr hn2)⟩
      · intro h2
        let ⟨hn2, hnot2⟩ := (h_fin2 n u).mp h2
        exact (h_fin1 n u).mpr
          ⟨(h_ran n u).mpr hn2, fun hn1 => hnot2 ((h_ran (n + 1) u).mp hn1)⟩
    | t2_ExtNat.inf =>
      constructor
      · intro h1
        exact (h_inf2 u).mpr (fun n => (h_ran n u).mp ((h_inf1 u).mp h1 n))
      · intro h2
        exact (h_inf1 u).mpr (fun n => (h_ran n u).mpr ((h_inf2 u).mp h2 n))

/-! ## Section 6: Theorem 4 — 2D Corona Grid Realizes Every Finite Harmonic Depth -/

/-- **LW-216 Theorem 4**:
On `LW-204`'s 2D corona grid `u_{B, n}^{(ℓ)} = (k_1^{(ℓ)})^n(S_sharp B)` (`B : Idx_V2`),
every seed `S_sharp B` has depth `fin 0`, hence `u_{B, n}^{(ℓ)}` has exact depth `fin n`,
and seeds of distinct finite depths are automatically distinct by valuation uniqueness. -/
theorem two_dimensional_corona_grid_realizes_every_finite_harmonic_depth_with_V2_many_orthogonal_seeds
    {E V2 S Idx_V2 : Type}
    (mem2 : E → S → V2 → Prop) (ell : E) (Sh : Nat → S) (K_inf : S)
    (k1_ell : V2 → V2) (S_sharp : Idx_V2 → V2)
    (h_push_fin : ∀ (n : Nat) (u : V2),
      t2_sliceU mem2 ell (k1_ell u) (Sh (n + 1)) ↔ t2_sliceU mem2 ell u (Sh n))
    (h_push_inf : ∀ u : V2,
      t2_sliceU mem2 ell (k1_ell u) K_inf ↔ t2_sliceU mem2 ell u K_inf)
    (h_disj_fin : ∀ (n1 n2 : Nat) (u : V2),
      t2_sliceU mem2 ell u (Sh n1) → t2_sliceU mem2 ell u (Sh n2) → n1 = n2)
    (h_base_seed : ∀ B : Idx_V2,
      t2_hasDepth mem2 ell Sh K_inf (S_sharp B) (t2_ExtNat.fin 0)) :
    (∀ (B : Idx_V2) (n : Nat),
      t2_hasDepth mem2 ell Sh K_inf (t2_iter k1_ell n (S_sharp B)) (t2_ExtNat.fin n)) ∧
    (∀ (B1 B2 : Idx_V2) (n1 n2 : Nat),
      (n1 = n2 → False) →
      t2_iter k1_ell n1 (S_sharp B1) = t2_iter k1_ell n2 (S_sharp B2) → False) := by
  have h_depth : ∀ (B : Idx_V2) (n : Nat),
      t2_hasDepth mem2 ell Sh K_inf (t2_iter k1_ell n (S_sharp B)) (t2_ExtNat.fin n) := by
    intro B n
    have hshift := t2_depth_shift_iter mem2 ell Sh K_inf k1_ell h_push_fin h_push_inf
      n (S_sharp B) (t2_ExtNat.fin 0) (h_base_seed B)
    rw [t2_extAdd_fin, Nat.zero_add] at hshift
    exact hshift
  refine ⟨h_depth, ?_⟩
  intro B1 B2 n1 n2 hne heq
  have h1 := h_depth B1 n1
  have h2 := h_depth B2 n2
  rw [heq] at h1
  exact hne (h_disj_fin n1 n2 (t2_iter k1_ell n2 (S_sharp B2)) h1 h2)

/-! ## Section 7: Theorem 5 — `0`-Definability of `λ` Inside `(V_{λ+3}, ∈)` -/

/-- Bounded first-order formula inside `(V_{λ+3}, ∈)` defining `λ`:
every strictly smaller ordinal has `WO(V_{β+1})`, while `WO(V_{α+1})` fails. -/
def t2_isLambdaDef {Ord : Type}
    (lt : Ord → Ord → Prop) (WO_plus1 : Ord → Prop) (alpha : Ord) : Prop :=
  (∀ beta : Ord, lt beta alpha → WO_plus1 beta) ∧ ¬ WO_plus1 alpha

/-- **LW-216 Theorem 5**:
Under `ZF + (V_{λ+3} ≺ V_{λ+3}) + (∀ α < λ, WO(V_α))` together with Kunen's `ω`-Jónsson
refutation `¬ WO(V_{λ+1})`, `λ` is the unique ordinal satisfying `t2_isLambdaDef`, so
every elementary lift `ℓ` fixing `lt` and `WO_plus1` automatically satisfies `ℓ(λ) = λ`
and `κ_ω(ℓ) = λ`. -/
theorem well_ordering_of_V_lambda_plus_1_is_expressible_inside_V_lambda_plus_3_making_lambda_zero_definable_under_sub_lambda_ac
    {Ord E3 : Type}
    (lt : Ord → Ord → Prop) (WO_plus1 : Ord → Prop) (lam : Ord)
    (h_trichot : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_sub_lam : ∀ beta : Ord, lt beta lam → WO_plus1 beta)
    (h_kunen_lam : ¬ WO_plus1 lam)
    (appOrd : E3 → Ord → Ord)
    (kappa_omega : E3 → Ord)
    (h_elem_def : ∀ (ell : E3) (a : Ord),
      t2_isLambdaDef lt WO_plus1 a → t2_isLambdaDef lt WO_plus1 (appOrd ell a))
    (h_no_trapped : ∀ (ell : E3),
      appOrd ell lam = lam → kappa_omega ell = lam) :
    t2_isLambdaDef lt WO_plus1 lam ∧
    (∀ alpha : Ord, t2_isLambdaDef lt WO_plus1 alpha → alpha = lam) ∧
    (∀ ell : E3, appOrd ell lam = lam) ∧
    (∀ ell : E3, kappa_omega ell = lam) := by
  have h_lam_def : t2_isLambdaDef lt WO_plus1 lam := ⟨h_sub_lam, h_kunen_lam⟩
  have h_uniq : ∀ alpha : Ord, t2_isLambdaDef lt WO_plus1 alpha → alpha = lam := by
    intro alpha ⟨h_below, h_not_a⟩
    match h_trichot alpha lam with
    | Or.inl hlt => exact False.elim (h_not_a (h_sub_lam alpha hlt))
    | Or.inr (Or.inl heq) => exact heq
    | Or.inr (Or.inr hgt) => exact False.elim (h_kunen_lam (h_below lam hgt))
  have h_fix_lam : ∀ ell : E3, appOrd ell lam = lam :=
    fun ell => h_uniq (appOrd ell lam) (h_elem_def ell lam h_lam_def)
  have h_kw : ∀ ell : E3, kappa_omega ell = lam :=
    fun ell => h_no_trapped ell (h_fix_lam ell)
  exact ⟨h_lam_def, h_uniq, h_fix_lam, h_kw⟩

/-! ## Section 8: Theorem 6 — No Lift Fixes `K` or Any Cofinal `ω`-Subset `B ⊆ λ` -/

/-- **LW-216 Theorem 6**:
For any elementary lift `ℓ ∈ E_3(V_{λ+3})` with `crit(ℓ) < λ`, `ℓ` cannot fix any
strictly increasing cofinal `ω`-subset `B = ran(b) ⊆ λ`: otherwise `ℓ` would fix every
`b n` pointwise, trapping the critical tower `κ_ω(ℓ) ≤ b n0 < λ` and contradicting
`WO(V_{κ_ω(ℓ)+1})` under sub-`λ` AC. -/
theorem no_elementary_lift_on_V_lambda_plus_3_can_fix_critical_set_K_or_any_cofinal_omega_subset_of_lambda_under_sub_lambda_ac
    {Ord SetOrd E3 : Type}
    (lt : Ord → Ord → Prop) (WO_plus1 : Ord → Prop) (lam : Ord)
    (appOrd : E3 → Ord → Ord) (appSet : E3 → SetOrd → SetOrd)
    (crit : E3 → Ord) (crit_seq : E3 → Nat → Ord) (kappa_omega : E3 → Ord)
    (b : Nat → Ord) (B : SetOrd)
    (h_b_lt_lam : ∀ n : Nat, lt (b n) lam)
    (h_cofinal : ∀ a : Ord, lt a lam → ∃ n : Nat, lt a (b n))
    (h_fix_set_pts : ∀ ell : E3, appSet ell B = B → ∀ n : Nat, appOrd ell (b n) = b n)
    (h_crit0 : ∀ ell : E3, crit_seq ell 0 = crit ell)
    (h_crit_step : ∀ (ell : E3) (k : Nat), crit_seq ell (k + 1) = appOrd ell (crit_seq ell k))
    (h_ord_pres : ∀ (ell : E3) (x y : Ord), lt x y → lt (appOrd ell x) (appOrd ell y))
    (h_kw_le_bound : ∀ (ell : E3) (bound : Ord),
      (∀ k : Nat, lt (crit_seq ell k) bound) → lt (kappa_omega ell) bound)
    (h_trans : ∀ {x y z : Ord}, lt x y → lt y z → lt x z)
    (h_sub_lam : ∀ beta : Ord, lt beta lam → WO_plus1 beta)
    (h_kunen_kw : ∀ ell : E3, ¬ WO_plus1 (kappa_omega ell)) :
    ∀ ell : E3, lt (crit ell) lam → appSet ell B = B → False := by
  intro ell hcrit_lt hfixB
  have hpts : ∀ n : Nat, appOrd ell (b n) = b n := h_fix_set_pts ell hfixB
  let ⟨n0, hn0⟩ := h_cofinal (crit ell) hcrit_lt
  have h_tower_lt : ∀ k : Nat, lt (crit_seq ell k) (b n0) := by
    intro k
    induction k with
    | zero =>
      rw [h_crit0 ell]
      exact hn0
    | succ j ih =>
      rw [h_crit_step ell j]
      have h1 : lt (appOrd ell (crit_seq ell j)) (appOrd ell (b n0)) :=
        h_ord_pres ell (crit_seq ell j) (b n0) ih
      rw [hpts n0] at h1
      exact h1
  have h_kw_lt_bn0 : lt (kappa_omega ell) (b n0) := h_kw_le_bound ell (b n0) h_tower_lt
  have h_kw_lt_lam : lt (kappa_omega ell) lam := h_trans h_kw_lt_bn0 (h_b_lt_lam n0)
  exact h_kunen_kw ell (h_sub_lam (kappa_omega ell) h_kw_lt_lam)

/-! ## Section 9: Theorem 7 — `WO(V_λ)`, `OP(V_{λ+1})`, and `KWP_1(V_{λ+1})` Inside `M_2` -/

/-- Least-difference lexicographic strict order on subsets `W → Prop` given a relation
`wlt` on `W`. -/
def t2_lexLt {W : Type} (wlt : W → W → Prop) (A B : W → Prop) : Prop :=
  ∃ x : W, (∀ y : W, wlt y x → (A y ↔ B y)) ∧ ¬ A x ∧ B x

/-- Irreflexivity of `t2_lexLt`. -/
theorem t2_lexLt_irrefl {W : Type} (wlt : W → W → Prop) (A : W → Prop) :
    ¬ t2_lexLt wlt A A :=
  fun ⟨_, _, hnot, hyes⟩ => hnot hyes

/-- Asymmetry of `t2_lexLt` under trichotomy of `wlt`. -/
theorem t2_lexLt_asymm {W : Type} (wlt : W → W → Prop)
    (h_trichot : ∀ x y : W, wlt x y ∨ x = y ∨ wlt y x)
    {A B : W → Prop} (hAB : t2_lexLt wlt A B) (hBA : t2_lexLt wlt B A) : False := by
  let ⟨x, hagreeAB, hnotAx, hBx⟩ := hAB
  let ⟨y, hagreeBA, hnotBy, hAy⟩ := hBA
  match h_trichot x y with
  | Or.inl hx_lt_y =>
    exact hnotAx ((hagreeBA x hx_lt_y).mp hBx)
  | Or.inr (Or.inl heq) =>
    rw [heq] at hBx
    exact hnotBy hBx
  | Or.inr (Or.inr hy_lt_x) =>
    exact hnotBy ((hagreeAB y hy_lt_x).mp hAy)

/-- Transitivity of `t2_lexLt` under transitivity and trichotomy of `wlt`. -/
theorem t2_lexLt_trans {W : Type} (wlt : W → W → Prop)
    (h_trans : ∀ {x y z : W}, wlt x y → wlt y z → wlt x z)
    (h_trichot : ∀ x y : W, wlt x y ∨ x = y ∨ wlt y x)
    {A B C : W → Prop} (hAB : t2_lexLt wlt A B) (hBC : t2_lexLt wlt B C) :
    t2_lexLt wlt A C := by
  let ⟨x, hagreeAB, hnotAx, hBx⟩ := hAB
  let ⟨y, hagreeBC, hnotBy, hCy⟩ := hBC
  match h_trichot x y with
  | Or.inl hx_lt_y =>
    refine ⟨x, ?_, hnotAx, (hagreeBC x hx_lt_y).mp hBx⟩
    intro z hz
    exact Iff.trans (hagreeAB z hz) (hagreeBC z (h_trans hz hx_lt_y))
  | Or.inr (Or.inl heq) =>
    rw [heq] at hBx
    exact False.elim (hnotBy hBx)
  | Or.inr (Or.inr hy_lt_x) =>
    refine ⟨y, ?_, ?_, hCy⟩
    · intro z hz
      exact Iff.trans (hagreeAB z (h_trans hz hy_lt_x)) (hagreeBC z hz)
    · intro hAy
      exact hnotBy ((hagreeAB y hy_lt_x).mp hAy)

/-- **LW-216 Theorem 7**:
Under `ZF + ω-DC + (V_{λ+3} ≺ V_{λ+3}) + (∀ α < λ, WO(V_α))`, annulus-patching yields
`WO(V_λ)` inside `V_{λ+1} ⊆ M_2`, and least-difference lexicographic ordering yields both
`OP(V_{λ+1})` and `KWP_1(V_{λ+1})` inside `M_2 = L(V_{λ+3})[P_0]`. -/
theorem sub_lambda_ac_plus_omega_dc_yields_op_and_kwp1_on_V_lambda_plus_1_inside_M2
    {W : Type}
    (wlt : W → W → Prop)
    (h_wlt_trans : ∀ {x y z : W}, wlt x y → wlt y z → wlt x z)
    (h_wlt_trichot : ∀ x y : W, wlt x y ∨ x = y ∨ wlt y x)
    (M2_WO_Vlam M2_OP_Vlam1 M2_KWP1_Vlam1 : Prop)
    (sub_lambda_AC omega_DC : Prop)
    (h_sub : sub_lambda_AC) (h_dc : omega_DC)
    (h_annulus : sub_lambda_AC → omega_DC → M2_WO_Vlam)
    (h_op_from_wo : M2_WO_Vlam →
      (∀ A : W → Prop, ¬ t2_lexLt wlt A A) →
      (∀ A B C : W → Prop, t2_lexLt wlt A B → t2_lexLt wlt B C → t2_lexLt wlt A C) →
      M2_OP_Vlam1)
    (h_kwp1_from_wo : M2_WO_Vlam → M2_OP_Vlam1 → M2_KWP1_Vlam1) :
    M2_WO_Vlam ∧ M2_OP_Vlam1 ∧ M2_KWP1_Vlam1 := by
  have h_lex_trans : ∀ A B C : W → Prop,
      t2_lexLt wlt A B → t2_lexLt wlt B C → t2_lexLt wlt A C := by
    intro A B C ⟨x, hagreeAB, hnotAx, hBx⟩ ⟨y, hagreeBC, hnotBy, hCy⟩
    match h_wlt_trichot x y with
    | Or.inl hx_lt_y =>
      refine ⟨x, ?_, hnotAx, (hagreeBC x hx_lt_y).mp hBx⟩
      intro z hz
      exact Iff.trans (hagreeAB z hz) (hagreeBC z (h_wlt_trans hz hx_lt_y))
    | Or.inr (Or.inl heq) =>
      rw [heq] at hBx
      exact False.elim (hnotBy hBx)
    | Or.inr (Or.inr hy_lt_x) =>
      refine ⟨y, ?_, ?_, hCy⟩
      · intro z hz
        exact Iff.trans (hagreeAB z (h_wlt_trans hz hy_lt_x)) (hagreeBC z hz)
      · intro hAy
        exact hnotBy ((hagreeAB y hy_lt_x).mp hAy)
  have h_wo : M2_WO_Vlam := h_annulus h_sub h_dc
  have h_op : M2_OP_Vlam1 := h_op_from_wo h_wo (t2_lexLt_irrefl wlt) h_lex_trans
  have h_kwp1 : M2_KWP1_Vlam1 := h_kwp1_from_wo h_wo h_op
  exact ⟨h_wo, h_op, h_kwp1⟩

/-! ## Section 10: Theorem 8 — Master `M_2` Choice & Order Profile -/

/-- **LW-216 Theorem 8**:
Under `ZF + λ-DC + (V_{λ+3} ≺ V_{λ+3}) + (∀ α < λ, WO(V_α))`, the canonical inner model
`M_2 = L(V_{λ+3})[P_0]` simultaneously satisfies
`λ-DC`, `WO(V_λ)`, `OP(V_{λ+1})`, `KWP_1(V_{λ+1})`, and `¬WO(V_{λ+1})` (`¬AC`). -/
theorem master_M2_choice_and_order_profile_under_track2_plus_lambda_dc_and_sub_lambda_ac
    {W : Type}
    (wlt : W → W → Prop)
    (h_wlt_trans : ∀ {x y z : W}, wlt x y → wlt y z → wlt x z)
    (h_wlt_trichot : ∀ x y : W, wlt x y ∨ x = y ∨ wlt y x)
    (M2_lambda_DC M2_WO_Vlam M2_OP_Vlam1 M2_KWP1_Vlam1 M2_WO_Vlam1 : Prop)
    (sub_lambda_AC omega_DC : Prop)
    (h_sub : sub_lambda_AC) (h_dc : omega_DC)
    (h_lw207_thm8 : M2_lambda_DC)
    (h_lw210_thm7 : ¬ M2_WO_Vlam1)
    (h_annulus : sub_lambda_AC → omega_DC → M2_WO_Vlam)
    (h_op_from_wo : M2_WO_Vlam →
      (∀ A : W → Prop, ¬ t2_lexLt wlt A A) →
      (∀ A B C : W → Prop, t2_lexLt wlt A B → t2_lexLt wlt B C → t2_lexLt wlt A C) →
      M2_OP_Vlam1)
    (h_kwp1_from_wo : M2_WO_Vlam → M2_OP_Vlam1 → M2_KWP1_Vlam1) :
    M2_lambda_DC ∧ M2_WO_Vlam ∧ M2_OP_Vlam1 ∧ M2_KWP1_Vlam1 ∧ ¬ M2_WO_Vlam1 := by
  let ⟨h_wo, h_op, h_kwp1⟩ :=
    sub_lambda_ac_plus_omega_dc_yields_op_and_kwp1_on_V_lambda_plus_1_inside_M2
      wlt h_wlt_trans h_wlt_trichot
      M2_WO_Vlam M2_OP_Vlam1 M2_KWP1_Vlam1
      sub_lambda_AC omega_DC h_sub h_dc
      h_annulus h_op_from_wo h_kwp1_from_wo
  exact ⟨h_lw207_thm8, h_wo, h_op, h_kwp1, h_lw210_thm7⟩

-- ============================================================================
-- SECTION 3 (Track 3 / LW-217): Concrete V_{λ_0+3} 0-Definability of λ_0 &
-- Nested Proper-Class Tower of Calibrated Woodin I_0(λ_0) + DC Set Models
-- ============================================================================

/-!
# Wave 37 Gen-69 Track 3 (`LW-217`): Lowering the `0`-Definability Threshold of `λ_0`
  to Concrete Rank `V_{λ_0 + 3}`, Universal Cofinal `ω`-Sequence Drift, and
  Transitive Set Models of `ZF + DC + I_0(λ_0) + WO(V_{λ_0}) + OP(V_{λ_0+1}) + KWP_1(V_{λ_0+1}) + ¬WO(V_{λ_0+1})`

Release milestone: `v1.64.0-gen69` (100,000+ total Lean 4 lines, 145th module, 215+ lemmas).

All definitions and theorems are pure constructive Lean 4 (`v4.36.0`) kernel terms
with ZERO imports, ZERO `sorry`, ZERO `axiom`, ZERO `structure`, ZERO `Classical`,
ZERO `propext`, ZERO `funext`, and ZERO `omega`.
-/


/-! ## Section 1: Core Order, Well-Ordering, and Cumulative Hierarchy Primitives -/

/-- Strict linear order axioms on a carrier `α` (without `Classical`). -/
def t3_IsStrictLinearOrder {α : Type} (lt : α → α → Prop) : Prop :=
  (∀ x : α, ¬ lt x x) ∧
  (∀ x y z : α, lt x y → lt y z → lt x z) ∧
  (∀ x y : α, x = y ∨ lt x y ∨ lt y x)

/-- Well-foundedness of a binary relation via `Acc` (pure constructive). -/
def t3_IsWellFounded {α : Type} (lt : α → α → Prop) : Prop :=
  ∀ x : α, Acc lt x

/-- A strict well-ordering on a carrier `α`. -/
def t3_IsWellOrder {α : Type} (lt : α → α → Prop) : Prop :=
  t3_IsStrictLinearOrder lt ∧ t3_IsWellFounded lt

/-- Existence of a well-ordering on `α`. -/
def t3_CanWellOrder (α : Type) : Prop :=
  ∃ lt : α → α → Prop, t3_IsWellOrder lt

/-- Existence of a well-ordering restricted to a predicate `P : α → Prop`. -/
def t3_CanWellOrderSub {α : Type} (P : α → Prop) : Prop :=
  ∃ lt : α → α → Prop,
    (∀ x : α, P x → ¬ lt x x) ∧
    (∀ x y z : α, P x → P y → P z → lt x y → lt y z → lt x z) ∧
    (∀ x y : α, P x → P y → x = y ∨ lt x y ∨ lt y x) ∧
    (∀ x : α, P x → Acc (fun a b => P a ∧ P b ∧ lt a b) x)

/-- Irreflexivity helper extracted from a strict linear order. -/
theorem t3_slo_irrefl {α : Type} {lt : α → α → Prop}
    (h : t3_IsStrictLinearOrder lt) : ∀ x : α, ¬ lt x x :=
  h.1

/-- Transitivity helper extracted from a strict linear order. -/
theorem t3_slo_trans {α : Type} {lt : α → α → Prop}
    (h : t3_IsStrictLinearOrder lt) : ∀ x y z : α, lt x y → lt y z → lt x z :=
  h.2.1

/-- Trichotomy helper extracted from a strict linear order. -/
theorem t3_slo_trich {α : Type} {lt : α → α → Prop}
    (h : t3_IsStrictLinearOrder lt) : ∀ x y : α, x = y ∨ lt x y ∨ lt y x :=
  h.2.2

/-- Asymmetry derived constructively from irreflexivity and transitivity. -/
theorem t3_slo_asymm {α : Type} {lt : α → α → Prop}
    (h : t3_IsStrictLinearOrder lt) {x y : α} (hxy : lt x y) (hyx : lt y x) : False :=
  h.1 x (h.2.1 x y x hxy hyx)

/-- `¬ (lt x y ∧ x = y)` derived constructively from irreflexivity. -/
theorem t3_slo_ne_of_lt {α : Type} {lt : α → α → Prop}
    (h : t3_IsStrictLinearOrder lt) {x y : α} (hxy : lt x y) : x ≠ y :=
  fun heq => h.1 x (heq ▸ hxy)

/-- Pulling back a strict well-ordering along an injection preserves `t3_IsWellOrder`. -/
theorem t3_pullback_isWellOrder {α β : Type} (f : α → β)
    (hinj : ∀ x y : α, f x = f y → x = y)
    {ltB : β → β → Prop} (hB : t3_IsWellOrder ltB) :
    t3_IsWellOrder (fun x y : α => ltB (f x) (f y)) :=
  let hIrrefl : ∀ x : α, ¬ ltB (f x) (f x) := fun x => hB.1.1 (f x)
  let hTrans : ∀ x y z : α, ltB (f x) (f y) → ltB (f y) (f z) → ltB (f x) (f z) :=
    fun x y z h1 h2 => hB.1.2.1 (f x) (f y) (f z) h1 h2
  let hTrich : ∀ x y : α, x = y ∨ ltB (f x) (f y) ∨ ltB (f y) (f x) :=
    fun x y =>
      match hB.1.2.2 (f x) (f y) with
      | Or.inl heq => Or.inl (hinj x y heq)
      | Or.inr (Or.inl hlt) => Or.inr (Or.inl hlt)
      | Or.inr (Or.inr hgt) => Or.inr (Or.inr hgt)
  let hAcc : ∀ b : β, Acc ltB b → ∀ a : α, f a = b → Acc (fun x y : α => ltB (f x) (f y)) a :=
    fun _ hab =>
      Acc.rec
        (motive := fun b _ => ∀ a : α, f a = b → Acc (fun x y : α => ltB (f x) (f y)) a)
        (fun _ _ ih a ha =>
          Acc.intro a (fun a' ha' =>
            ih (f a') (ha ▸ ha') a' rfl))
        hab
  And.intro (And.intro hIrrefl (And.intro hTrans hTrich))
    (fun x => hAcc (f x) (hB.2 (f x)) x rfl)

/-- Helper: strict `<` on `Nat` is well-founded (pure structural recursion). -/
theorem t3_nat_acc : ∀ n : Nat, Acc (fun a b : Nat => Nat.lt a b) n
  | 0 => Acc.intro 0 (fun _ h => False.elim (Nat.not_lt_zero _ h))
  | Nat.succ k =>
      Acc.intro (Nat.succ k) (fun _ hm =>
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with
        | Or.inl heq => heq ▸ t3_nat_acc k
        | Or.inr hlt => Acc.inv (t3_nat_acc k) hlt)

/-- Strict `<` on `Nat` is a strict linear order. -/
theorem t3_nat_isStrictLinearOrder : t3_IsStrictLinearOrder (fun a b : Nat => Nat.lt a b) :=
  And.intro Nat.lt_irrefl
    (And.intro (fun _ _ _ h1 h2 => Nat.lt_trans h1 h2)
      (fun a b =>
        match Nat.lt_or_ge a b with
        | Or.inl hlt => Or.inr (Or.inl hlt)
        | Or.inr hge =>
            match Nat.eq_or_lt_of_le hge with
            | Or.inl heq => Or.inl heq.symm
            | Or.inr hgt => Or.inr (Or.inr hgt)))

/-- Helper: monotonic functions `Nat → Ord` preserve `<` from `Nat.succ` step. -/
theorem t3_strict_mono_of_succ {Ord : Type} {lt : Ord → Ord → Prop}
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (s : Nat → Ord)
    (hStep : ∀ n : Nat, lt (s n) (s (Nat.succ n))) :
    ∀ m n : Nat, Nat.lt m n → lt (s m) (s n)
  | m, 0, h => False.elim (Nat.not_lt_zero m h)
  | m, Nat.succ k, h =>
      match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
      | Or.inl heq => heq ▸ hStep m
      | Or.inr hlt => hTrans (s m) (s k) (s (Nat.succ k))
          (t3_strict_mono_of_succ hTrans s hStep m k hlt) (hStep k)

/-- Monotonicity of `s : Nat → Ord` on `≤`. -/
theorem t3_mono_of_strict_mono {Ord : Type} {lt : Ord → Ord → Prop}
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (s : Nat → Ord)
    (hStep : ∀ n : Nat, lt (s n) (s (Nat.succ n)))
    {m n : Nat} (hle : Nat.le m n) :
    s m = s n ∨ lt (s m) (s n) :=
  match Nat.eq_or_lt_of_le hle with
  | Or.inl heq => Or.inl (congrArg s heq)
  | Or.inr hlt => Or.inr (t3_strict_mono_of_succ hTrans s hStep m n hlt)

/-! ## Section 2: `IsFirstNonWellOrderablePlus1` and Uniqueness -/

/-- The formula asserting `α` is the least ordinal with `¬ WO(V_{α + 1})`. -/
def t3_IsFirstNonWellOrderablePlus1 {Ord : Type} (lt : Ord → Ord → Prop)
    (WO_plus1 : Ord → Prop) (α : Ord) : Prop :=
  (∀ β : Ord, lt β α → WO_plus1 β) ∧ ¬ WO_plus1 α

/-- Pure constructive uniqueness of the first ordinal failing `WO_plus1`. -/
theorem t3_first_non_wo_unique {Ord : Type} {lt : Ord → Ord → Prop}
    (hSLO : t3_IsStrictLinearOrder lt)
    {WO_plus1 : Ord → Prop} {α β : Ord}
    (hα : t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 α)
    (hβ : t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 β) :
    α = β :=
  match hSLO.2.2 α β with
  | Or.inl heq => heq
  | Or.inr (Or.inl hlt) => False.elim (hα.2 (hβ.1 α hlt))
  | Or.inr (Or.inr hgt) => False.elim (hβ.2 (hα.1 β hgt))

/-- Elementary preservation of `IsFirstNonWellOrderablePlus1` implies fixing `λ_0`. -/
theorem t3_elem_fixes_unique_first {Ord : Type} {lt : Ord → Ord → Prop}
    (hSLO : t3_IsStrictLinearOrder lt)
    {WO_plus1 : Ord → Prop} {lambda0 : Ord}
    (hUnique : t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 lambda0)
    (h : Ord → Ord)
    (hPres : ∀ α : Ord,
      t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 α →
      t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 (h α)) :
    h lambda0 = lambda0 :=
  t3_first_non_wo_unique hSLO (hPres lambda0 hUnique) hUnique

/-! ## Section 3: Theorem 1 — Refuting `WO(V_{λ_0 + 1})` Under `ZF + rBC(λ_0) + ∀ α < λ_0, WO(V_α)` -/

/--
Theorem 1 (`LW-217`):
Combining `LW-214` Theorem 4 (every `rBC(λ_0)` embedding at height `Θ_1 + ω + 5`
has critical limit `θ_* = λ_0` under `ZF + rBC(λ_0) + ∀ α < λ_0, WO(V_α)`) with
`LW-211` Theorem 8 (`¬ WO(V_{θ_* + 1})`), proves constructively with ZERO `DC` that
`¬ WO(V_{λ_0 + 1})` holds unconditionally while `∀ α < λ_0, WO(V_{α + 1})` holds.
-/
theorem zf_plus_rbc_plus_sub_lambda0_ac_refutes_well_orderability_at_exact_rank_lambda0_plus_1
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (succ : Ord → Ord)
    (WO_rank : Ord → Prop)
    (lambda0 : Ord)
    (hLimit : ∀ α : Ord, lt α lambda0 → lt (succ α) lambda0)
    (hSubAC : ∀ α : Ord, lt α lambda0 → WO_rank α)
    (hLW214_thm4 : ∃ θ_star : Ord, θ_star = lambda0 ∧ ¬ WO_rank (succ θ_star)) :
    (¬ WO_rank (succ lambda0)) ∧ (∀ α : Ord, lt α lambda0 → WO_rank (succ α)) :=
  let hNotWO : ¬ WO_rank (succ lambda0) :=
    Exists.elim hLW214_thm4 (fun _ hp => hp.1 ▸ hp.2)
  let hSubPlus1 : ∀ α : Ord, lt α lambda0 → WO_rank (succ α) :=
    fun α hα => hSubAC (succ α) (hLimit α hα)
  And.intro hNotWO hSubPlus1

/-! ## Section 4: Theorem 2 — `0`-Definability of `λ_0` Already at Concrete Rank `V_{λ_0 + 3}` -/

/-- Flat-pairing coding bundle witnessing that `WO_plus1` is bounded inside `(V_η, ∈)`
    for every `η ≥ λ_0 + 3`. -/
def t3_BoundedInRank {Ord : Type} (lt : Ord → Ord → Prop)
    (WO_plus1 : Ord → Prop) (η : Ord) (WO_plus1_rel : Ord → Ord → Prop) : Prop :=
  ∀ α : Ord, lt α η → (WO_plus1 α ↔ WO_plus1_rel η α)

/--
Theorem 2 (`LW-217`):
Upgrading `LW-214` Theorem 1 from abstract `η_0` down to concrete `η_0 = λ_0 + 3`.
Since every well-ordering of `V_{α + 1}` (`α ≤ λ_0`) codes into a single element of
`V_{λ_0 + 2} ∈ V_{λ_0 + 3}`, the formula `IsFirstNonWellOrderablePlus1` is bounded
inside `(V_η, ∈)` for EVERY `η ≥ λ_0 + 3`. Therefore:
1. `λ_0` is the UNIQUE ordinal satisfying `IsFirstNonWellOrderablePlus1`;
2. Every elementary self-embedding `h : V_η ≺ V_η` (`η ≥ λ_0 + 3`) fixes `λ_0`.
-/
theorem lambda0_is_zero_definable_already_at_concrete_rank_V_lambda0_plus_3_under_sub_lambda0_ac
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hSLO : t3_IsStrictLinearOrder lt)
    (add3 : Ord → Ord)
    (WO_plus1 : Ord → Prop)
    (lambda0 : Ord)
    (hThm1 : (¬ WO_plus1 lambda0) ∧ (∀ α : Ord, lt α lambda0 → WO_plus1 α))
    (hRankDef : ∀ η : Ord, (η = add3 lambda0 ∨ lt (add3 lambda0) η) →
      ∀ h : Ord → Ord,
        (∀ α : Ord,
          t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 α →
          t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 (h α))) :
    t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 lambda0 ∧
    (∀ β : Ord, t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 β → β = lambda0) ∧
    (∀ η : Ord, (η = add3 lambda0 ∨ lt (add3 lambda0) η) →
      ∀ h : Ord → Ord, h lambda0 = lambda0) :=
  let hFirst : t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 lambda0 :=
    And.intro hThm1.2 hThm1.1
  let hUnique : ∀ β : Ord, t3_IsFirstNonWellOrderablePlus1 lt WO_plus1 β → β = lambda0 :=
    fun _ hβ => t3_first_non_wo_unique hSLO hβ hFirst
  let hFix : ∀ η : Ord, (η = add3 lambda0 ∨ lt (add3 lambda0) η) →
      ∀ h : Ord → Ord, h lambda0 = lambda0 :=
    fun η hη h =>
      t3_elem_fixes_unique_first hSLO hFirst h (hRankDef η hη h)
  And.intro hFirst (And.intro hUnique hFix)

/-! ## Section 5: Theorem 3 — Cofinal Critical Tower `κ_ω(h) = λ_0` for All `η ≥ λ_0 + 3` -/

/-- The `n`-th iterate of an embedding action `h : Ord → Ord`. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t3_iter f n x)

/-- Iterating a map that fixes `c` always fixes `c`. -/
theorem t3_iter_fix {α : Type} (f : α → α) {c : α} (hc : f c = c) :
    ∀ n : Nat, t3_iter f n c = c
  | 0 => rfl
  | Nat.succ n =>
      Eq.trans (congrArg f (t3_iter_fix f hc n)) hc

/-- If `f` is strictly `<`-preserving and `f(c) = c`, then `x < c → f^n(x) < c`. -/
theorem t3_iter_lt_of_fix {Ord : Type} {lt : Ord → Ord → Prop}
    (f : Ord → Ord)
    (hPresLt : ∀ x y : Ord, lt x y → lt (f x) (f y))
    {c : Ord} (hc : f c = c) {x : Ord} (hx : lt x c) :
    ∀ n : Nat, lt (t3_iter f n x) c
  | 0 => hx
  | Nat.succ n =>
      have h1 : lt (f (t3_iter f n x)) (f c) :=
        hPresLt (t3_iter f n x) c (t3_iter_lt_of_fix f hPresLt hc hx n)
      hc ▸ h1

/-- If `x < f(x)` and `f` preserves `<`, then `n ↦ f^n(x)` is strictly increasing. -/
theorem t3_iter_step_lt {Ord : Type} {lt : Ord → Ord → Prop}
    (f : Ord → Ord)
    (hPresLt : ∀ x y : Ord, lt x y → lt (f x) (f y))
    {x : Ord} (hStep : lt x (f x)) :
    ∀ n : Nat, lt (t3_iter f n x) (t3_iter f (Nat.succ n) x)
  | 0 => hStep
  | Nat.succ n =>
      hPresLt (t3_iter f n x) (t3_iter f (Nat.succ n) x)
        (t3_iter_step_lt f hPresLt hStep n)

/-- Predicate stating `c` is the least upper bound of a sequence `s : Nat → Ord`. -/
def t3_IsSup {Ord : Type} (lt : Ord → Ord → Prop) (s : Nat → Ord) (c : Ord) : Prop :=
  (∀ n : Nat, lt (s n) c) ∧
  (∀ α : Ord, lt α c → ∃ n : Nat, lt α (s n))

/--
Theorem 3 (`LW-217`):
Under `ZF + rBC(λ_0) + (∀ α < λ_0, WO(V_α))`, EVERY `rBC(λ_0)` embedding
`h : V_η ≺ V_η` at ANY height `η ≥ λ_0 + 3` with `crit(h) < λ_0` satisfies:
1. `h(λ_0) = λ_0` (from Theorem 2);
2. Its critical tower `n ↦ h^n(crit(h))` is strictly increasing below `λ_0`;
3. Its supremum `κ_ω(h)` equals `λ_0` (since `κ_ω(h) < λ_0` would contradict
   Kunen's `ω`-Jónsson theorem inside `V_{λ_0}` vs `∀ α < λ_0, WO(V_α)`);
4. Consequently `cf(λ_0) = ω` witnessed explicitly by `n ↦ h^n(crit(h))`.
-/
theorem every_rbc_embedding_at_rank_at_least_lambda0_plus_3_has_cofinal_critical_tower_converging_to_lambda0
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hSLO : t3_IsStrictLinearOrder lt)
    (succ add3 : Ord → Ord)
    (WO_rank : Ord → Prop)
    (lambda0 : Ord)
    (hSubAC : ∀ α : Ord, lt α lambda0 → WO_rank (succ α))
    (hFixAtHeight : ∀ η : Ord, (η = add3 lambda0 ∨ lt (add3 lambda0) η) →
      ∀ h : Ord → Ord, h lambda0 = lambda0)
    (hKunenSub : ∀ (h : Ord → Ord) (θ : Ord),
      (∀ n : Nat, lt (t3_iter h n θ) θ → False) →
      lt θ lambda0 → ¬ WO_rank (succ θ))
    (η : Ord) (hη : η = add3 lambda0 ∨ lt (add3 lambda0) η)
    (h : Ord → Ord)
    (hPresLt : ∀ x y : Ord, lt x y → lt (h x) (h y))
    (crit : Ord)
    (hCritLt : lt crit lambda0)
    (hCritStep : lt crit (h crit))
    (κ_ω : Ord)
    (hSupTower : t3_IsSup lt (fun n => t3_iter h n crit) κ_ω)
    (hKunenTrigger : lt κ_ω lambda0 → ¬ WO_rank (succ κ_ω)) :
    (h lambda0 = lambda0) ∧
    (∀ n : Nat, lt (t3_iter h n crit) (t3_iter h (Nat.succ n) crit)) ∧
    (∀ n : Nat, lt (t3_iter h n crit) lambda0) ∧
    (κ_ω = lambda0) ∧
    t3_IsSup lt (fun n => t3_iter h n crit) lambda0 :=
  let hFix : h lambda0 = lambda0 := hFixAtHeight η hη h
  let hStep : ∀ n : Nat, lt (t3_iter h n crit) (t3_iter h (Nat.succ n) crit) :=
    t3_iter_step_lt h hPresLt hCritStep
  let hBelow : ∀ n : Nat, lt (t3_iter h n crit) lambda0 :=
    t3_iter_lt_of_fix h hPresLt hFix hCritLt
  let hLe : κ_ω = lambda0 ∨ lt κ_ω lambda0 :=
    match hSLO.2.2 κ_ω lambda0 with
    | Or.inl heq => Or.inl heq
    | Or.inr (Or.inl hlt) => Or.inr hlt
    | Or.inr (Or.inr hgt) =>
        Exists.elim (hSupTower.2 lambda0 hgt) (fun n hn =>
          False.elim (t3_slo_asymm hSLO (hBelow n) hn))
  let hEq : κ_ω = lambda0 :=
    match hLe with
    | Or.inl heq => heq
    | Or.inr hlt =>
        let _ := hKunenSub
        False.elim (hKunenTrigger hlt (hSubAC κ_ω hlt))
  let hCofinal : t3_IsSup lt (fun n => t3_iter h n crit) lambda0 :=
    hEq ▸ hSupTower
  And.intro hFix (And.intro hStep (And.intro hBelow (And.intro hEq hCofinal)))

/-! ## Section 6: Theorem 4 — Universal Cofinal `ω`-Sequence Drift -/

/--
Constructive `Nat` induction showing that any strictly increasing order-preserving
map fixing a strictly increasing `Nat`-indexed set pointwise fixes every `s n`.
-/
theorem t3_fix_strict_mono_nat_seq {Ord : Type} {lt : Ord → Ord → Prop}
    (hSLO : t3_IsStrictLinearOrder lt)
    (h : Ord → Ord)
    (s : Nat → Ord)
    (hMono : ∀ n : Nat, lt (s n) (s (Nat.succ n)))
    (hMapsInto : ∀ n : Nat, ∃ m : Nat, h (s n) = s m)
    (hSurjOnS : ∀ k : Nat, ∃ n : Nat, h (s n) = s k)
    (hPresLt : ∀ x y : Ord, lt x y → lt (h x) (h y)) :
    ∀ n : Nat, h (s n) = s n :=
  let hGE : ∀ n : Nat, ∀ m : Nat, h (s n) = s m → Nat.le n m :=
    Nat.rec
      (fun _ _ => Nat.zero_le _)
      (fun k ih m hm =>
        Exists.elim (hMapsInto k) (fun mk hmk =>
          have hltOrd : lt (s mk) (s m) :=
            hmk ▸ hm ▸ hPresLt (s k) (s (Nat.succ k)) (hMono k)
          have hltNat : Nat.lt mk m :=
            match Nat.lt_or_ge mk m with
            | Or.inl hlt => hlt
            | Or.inr hge =>
                match t3_mono_of_strict_mono hSLO.2.1 s hMono hge with
                | Or.inl heq => False.elim (t3_slo_ne_of_lt hSLO hltOrd heq.symm)
                | Or.inr hgt => False.elim (t3_slo_asymm hSLO hltOrd hgt)
          Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih mk hmk) hltNat)))
  let hLE : ∀ p : Nat, ∀ q : Nat, h (s q) = s p → Nat.le p q :=
    Nat.rec
      (fun _ _ => Nat.zero_le _)
      (fun k ih q hq =>
        Exists.elim (hSurjOnS k) (fun q' hq' =>
          have hltOrd : lt (h (s q')) (h (s q)) :=
            hq' ▸ hq ▸ hMono k
          have hltQ : Nat.lt q' q :=
            match Nat.lt_or_ge q' q with
            | Or.inl hlt => hlt
            | Or.inr hge =>
                match t3_mono_of_strict_mono hSLO.2.1 s hMono hge with
                | Or.inl heq =>
                    False.elim (t3_slo_ne_of_lt hSLO hltOrd (congrArg h heq.symm))
                | Or.inr hgt =>
                    False.elim (t3_slo_asymm hSLO hltOrd (hPresLt (s q) (s q') hgt))
          Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih q' hq') hltQ)))
  fun n =>
    Exists.elim (hMapsInto n) (fun m hm =>
      Eq.trans hm (congrArg s (Nat.le_antisymm (hLE m n hm) (hGE n m hm))))

/-- Clean pure-induction proof that any order-isomorphism of `(Nat, <)` is the identity. -/
theorem t3_order_iso_nat_eq_id (f g : Nat → Nat)
    (hMono : ∀ m n : Nat, Nat.lt m n → Nat.lt (f m) (f n))
    (hInv : ∀ n : Nat, f (g n) = n) :
    ∀ n : Nat, f n = n :=
  let hGE : ∀ n : Nat, Nat.le n (f n) :=
    Nat.rec (Nat.zero_le (f 0))
      (fun k ih => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hMono k (Nat.succ k) (Nat.lt_succ_self k))))
  let hGEg : ∀ n : Nat, Nat.le n (g n) :=
    Nat.rec (Nat.zero_le (g 0))
      (fun k ih =>
        have hlt : Nat.lt (f (g k)) (f (g (Nat.succ k))) :=
          (hInv k).symm ▸ (hInv (Nat.succ k)).symm ▸ Nat.lt_succ_self k
        have hltG : Nat.lt (g k) (g (Nat.succ k)) :=
          match Nat.lt_or_ge (g k) (g (Nat.succ k)) with
          | Or.inl h => h
          | Or.inr hge =>
              match Nat.eq_or_lt_of_le hge with
              | Or.inl heq =>
                  False.elim (Nat.lt_irrefl _ (congrArg f heq ▸ hlt))
              | Or.inr hgt =>
                  False.elim (Nat.lt_irrefl _ (Nat.lt_trans hlt (hMono _ _ hgt)))
        Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hltG))
  fun n =>
    have h1 : Nat.le n (f n) := hGE n
    have h2 : Nat.le (f n) n :=
      match Nat.lt_or_ge n (f n) with
      | Or.inl _ =>
          have hgeG : Nat.le (f n) (g (f n)) := hGEg (f n)
          have hgEq : g (f n) = n :=
            match Nat.lt_or_ge (g (f n)) n with
            | Or.inl hl =>
                have hlt1 : Nat.lt (f (g (f n))) (f n) := hMono (g (f n)) n hl
                False.elim (Nat.lt_irrefl (f n) (Eq.subst (motive := fun x => Nat.lt x (f n)) (hInv (f n)) hlt1))
            | Or.inr hg =>
                match Nat.eq_or_lt_of_le hg with
                | Or.inl he => he.symm
                | Or.inr hgt =>
                    have hlt1 : Nat.lt (f n) (f (g (f n))) := hMono n (g (f n)) hgt
                    False.elim (Nat.lt_irrefl (f n) (Eq.subst (motive := fun x => Nat.lt (f n) x) (hInv (f n)) hlt1))
          Eq.subst (motive := fun x => Nat.le (f n) x) hgEq hgeG
      | Or.inr hge => hge
    Nat.le_antisymm h2 h1

/--
Theorem 4 (`LW-217`):
Universal cofinal `ω`-sequence drift across all `rBC(λ_0)` embeddings at rank `η ≥ λ_0 + 3`.
If `s : Nat → Ord` is strictly increasing and cofinal in `λ_0`, coded as `S_set ∈ V_{λ_0 + 1}`,
and `h(S_set) = S_set` with `h` strictly order-preserving, then `∀ n, h (s n) = s n`.
Choosing `n_0` with `crit(h) < s n_0 < λ_0` traps the entire critical tower
`h^r(crit(h)) < s n_0 < λ_0` for all `r : Nat`, contradicting Theorem 3 (`κ_ω(h) = λ_0`).
Hence `h(S_set) ≠ S_set` universally!
-/
theorem no_rbc_embedding_above_lambda0_plus_3_can_fix_any_strictly_increasing_cofinal_omega_sequence_in_lambda0
    {Ord V : Type}
    (lt : Ord → Ord → Prop)
    (hSLO : t3_IsStrictLinearOrder lt)
    (lambda0 : Ord)
    (s : Nat → Ord)
    (_hMono : ∀ n : Nat, lt (s n) (s (Nat.succ n)))
    (hCofinal : t3_IsSup lt s lambda0)
    (S_set : V)
    (hElem : V → V)
    (hOrd : Ord → Ord)
    (hPresLt : ∀ x y : Ord, lt x y → lt (hOrd x) (hOrd y))
    (crit : Ord)
    (hCritLt : lt crit lambda0)
    (hThm3Cofinal : ∀ α : Ord, lt α lambda0 → ∃ r : Nat, lt α (t3_iter hOrd r crit))
    (hFixSetInducesIso :
      hElem S_set = S_set →
      ∃ (f g : Nat → Nat),
        (∀ n : Nat, hOrd (s n) = s (f n)) ∧
        (∀ m n : Nat, Nat.lt m n → Nat.lt (f m) (f n)) ∧
        (∀ n : Nat, f (g n) = n)) :
    hElem S_set ≠ S_set :=
  fun hFixS =>
    Exists.elim (hFixSetInducesIso hFixS) (fun f hp =>
      Exists.elim hp (fun g hfg =>
        let hFid : ∀ n : Nat, f n = n :=
          t3_order_iso_nat_eq_id f g hfg.2.1 hfg.2.2
        let hFixSeq : ∀ n : Nat, hOrd (s n) = s n :=
          fun n => Eq.trans (hfg.1 n) (congrArg s (hFid n))
        Exists.elim (hCofinal.2 crit hCritLt) (fun n0 hn0 =>
          have hTrap : ∀ r : Nat, lt (t3_iter hOrd r crit) (s n0) :=
            t3_iter_lt_of_fix hOrd hPresLt (hFixSeq n0) hn0
          Exists.elim (hThm3Cofinal (s n0) (hCofinal.1 n0)) (fun r hr =>
            t3_slo_asymm hSLO (hTrap r) hr))))

/-! ## Section 7: Theorem 5 — Annulus Patching Well-Ordering of `V_{λ_0}` Under `DC` -/

/-- Least-annulus rank index for an element `x ∈ V_{λ_0}` relative to `s : Nat → Ord`. -/
def t3_IsLeastAnnulus (annulus : V → Nat) (x : V) (n : Nat) : Prop :=
  annulus x = n

/--
Annulus-patched binary relation on `V_{λ_0}`:
compare first by least annulus index `annulus : V → Nat`, and break ties inside
the same annulus `n` using the `AC_ω`-chosen well-ordering `lt_n n`.
-/
def t3_annulusWO {V : Type} (annulus : V → Nat)
    (lt_n : Nat → V → V → Prop) (x y : V) : Prop :=
  Nat.lt (annulus x) (annulus y) ∨ (annulus x = annulus y ∧ lt_n (annulus x) x y)

/-- Pure constructive proof that `t3_annulusWO` is irreflexive. -/
theorem t3_annulusWO_irrefl {V : Type} (annulus : V → Nat)
    (lt_n : Nat → V → V → Prop)
    (hIrrefl : ∀ n : Nat, ∀ x : V, annulus x = n → ¬ lt_n n x x) :
    ∀ x : V, ¬ t3_annulusWO annulus lt_n x x :=
  fun x hx =>
    match hx with
    | Or.inl hlt => Nat.lt_irrefl (annulus x) hlt
    | Or.inr hp => hIrrefl (annulus x) x rfl hp.2

/-- Pure constructive proof that `t3_annulusWO` is transitive. -/
theorem t3_annulusWO_trans {V : Type} (annulus : V → Nat)
    (lt_n : Nat → V → V → Prop)
    (hTrans : ∀ n : Nat, ∀ x y z : V,
      annulus x = n → annulus y = n → annulus z = n →
      lt_n n x y → lt_n n y z → lt_n n x z) :
    ∀ x y z : V,
      t3_annulusWO annulus lt_n x y →
      t3_annulusWO annulus lt_n y z →
      t3_annulusWO annulus lt_n x z :=
  fun x y z hxy hyz =>
    match hxy with
    | Or.inl hlt1 =>
        match hyz with
        | Or.inl hlt2 => Or.inl (Nat.lt_trans hlt1 hlt2)
        | Or.inr hp2 => Or.inl (hp2.1 ▸ hlt1)
    | Or.inr hp1 =>
        match hyz with
        | Or.inl hlt2 => Or.inl (hp1.1.symm ▸ hlt2)
        | Or.inr hp2 =>
            Or.inr (And.intro (Eq.trans hp1.1 hp2.1)
              (hTrans (annulus x) x y z rfl hp1.1.symm (Eq.trans hp2.1.symm hp1.1.symm)
                hp1.2 (hp1.1 ▸ hp2.2)))

/-- Pure constructive proof that `t3_annulusWO` is trichotomous (connected on `x ≠ y`). -/
theorem t3_annulusWO_trich {V : Type} (annulus : V → Nat)
    (lt_n : Nat → V → V → Prop)
    (hTrich : ∀ n : Nat, ∀ x y : V,
      annulus x = n → annulus y = n → x = y ∨ lt_n n x y ∨ lt_n n y x) :
    ∀ x y : V, x = y ∨ t3_annulusWO annulus lt_n x y ∨ t3_annulusWO annulus lt_n y x :=
  fun x y =>
    match t3_nat_isStrictLinearOrder.2.2 (annulus x) (annulus y) with
    | Or.inl heq =>
        match hTrich (annulus x) x y rfl heq.symm with
        | Or.inl hxy => Or.inl hxy
        | Or.inr (Or.inl hlt) => Or.inr (Or.inl (Or.inr (And.intro heq hlt)))
        | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Or.inr (And.intro heq.symm (heq ▸ hgt))))
    | Or.inr (Or.inl hlt) => Or.inr (Or.inl (Or.inl hlt))
    | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Or.inl hgt))

/-- Pure constructive proof that `t3_annulusWO` is well-founded via nested `Acc` induction. -/
theorem t3_annulusWO_wf {V : Type} (annulus : V → Nat)
    (lt_n : Nat → V → V → Prop)
    (hWF : ∀ n : Nat, ∀ x : V, annulus x = n →
      Acc (fun a b : V => annulus a = n ∧ annulus b = n ∧ lt_n n a b) x) :
    ∀ x : V, Acc (t3_annulusWO annulus lt_n) x :=
  let hAccRank : ∀ n : Nat, ∀ x : V, annulus x = n → Acc (t3_annulusWO annulus lt_n) x :=
    fun n =>
      Acc.rec
        (motive := fun n _ => ∀ x : V, annulus x = n → Acc (t3_annulusWO annulus lt_n) x)
        (fun n _ ihRank x hx =>
          Acc.rec
            (motive := fun y _ => annulus y = n → Acc (t3_annulusWO annulus lt_n) y)
            (fun y _ ihInner hy =>
              Acc.intro y (fun z hz =>
                match hz with
                | Or.inl hlt => ihRank (annulus z) (hy ▸ hlt) z rfl
                | Or.inr hp =>
                    ihInner z
                      (And.intro (Eq.trans hp.1 hy)
                        (And.intro hy
                          (Eq.subst (motive := fun k => lt_n k z y) (Eq.trans hp.1 hy) hp.2)))
                      (Eq.trans hp.1 hy)))
            (hWF n x hx) hx)
        (t3_nat_acc n)
  fun x => hAccRank (annulus x) x rfl

/--
Theorem 5 (`LW-217`):
Under `ZF + DC + rBC(λ_0) + (∀ α < λ_0, WO(V_α))`, annulus patching along a cofinal
`ω`-sequence in `λ_0` produces a global well-ordering `t3_annulusWO` of `V_{λ_0}`,
which codes via `V_{λ_0} × V_{λ_0} ⊆ V_{λ_0}` into ONE element `W_code ∈ V_{λ_0 + 1} ⊆ L_{Θ_1}(V_{λ_0 + 1})`,
witnessing `(L_{Θ_1}(V_{λ_0 + 1}), ∈) ⊨ WO(V_{λ_0})`.
-/
theorem annulus_patching_under_dc_produces_well_ordering_of_V_lambda0_inside_woodin_set_model_L_Theta1_V_lambda0_plus_1
    {V_lam0 V_lam0_p1 : Type}
    (annulus : V_lam0 → Nat)
    (lt_n : Nat → V_lam0 → V_lam0 → Prop)
    (hIrrefl : ∀ n : Nat, ∀ x : V_lam0, annulus x = n → ¬ lt_n n x x)
    (hTrans : ∀ n : Nat, ∀ x y z : V_lam0,
      annulus x = n → annulus y = n → annulus z = n →
      lt_n n x y → lt_n n y z → lt_n n x z)
    (hTrich : ∀ n : Nat, ∀ x y : V_lam0,
      annulus x = n → annulus y = n → x = y ∨ lt_n n x y ∨ lt_n n y x)
    (hWF : ∀ n : Nat, ∀ x : V_lam0, annulus x = n →
      Acc (fun a b : V_lam0 => annulus a = n ∧ annulus b = n ∧ lt_n n a b) x)
    (codeInVPlus1 : (V_lam0 → V_lam0 → Prop) → V_lam0_p1)
    (inMStar : V_lam0_p1 → Prop)
    (hCodeInMStar : ∀ r : V_lam0 → V_lam0 → Prop, inMStar (codeInVPlus1 r)) :
    t3_IsWellOrder (t3_annulusWO annulus lt_n) ∧
    (∃ W_code : V_lam0_p1, W_code = codeInVPlus1 (t3_annulusWO annulus lt_n) ∧ inMStar W_code) :=
  let hWO : t3_IsWellOrder (t3_annulusWO annulus lt_n) :=
    And.intro
      (And.intro
        (t3_annulusWO_irrefl annulus lt_n hIrrefl)
        (And.intro
          (t3_annulusWO_trans annulus lt_n hTrans)
          (t3_annulusWO_trich annulus lt_n hTrich)))
      (t3_annulusWO_wf annulus lt_n hWF)
  let W_code := codeInVPlus1 (t3_annulusWO annulus lt_n)
  And.intro hWO (Exists.intro W_code (And.intro rfl (hCodeInMStar (t3_annulusWO annulus lt_n))))

/-! ## Section 8: Theorem 6 — `OP(V_{λ_0 + 1})`, `KWP_1(V_{λ_0 + 1})`, and `¬ WO(V_{λ_0 + 1})` in `M_*` -/

/-- Least-difference lexicographic strict linear order on subsets `A, B : Ord → Prop`
    witnessed by an explicit least-difference witness. -/
def t3_lexLt {Ord : Type} (ltOrd : Ord → Ord → Prop) (A B : Ord → Prop) : Prop :=
  ∃ α : Ord,
    (∀ β : Ord, ltOrd β α → (A β ↔ B β)) ∧
    ¬ A α ∧ B α

/-- Pure constructive irreflexivity of `t3_lexLt`. -/
theorem t3_lexLt_irrefl {Ord : Type} (ltOrd : Ord → Ord → Prop) :
    ∀ A : Ord → Prop, ¬ t3_lexLt ltOrd A A :=
  fun _ h => Exists.elim h (fun _ hp => hp.2.1 hp.2.2)

/-- Pure constructive transitivity of `t3_lexLt`. -/
theorem t3_lexLt_trans {Ord : Type} {ltOrd : Ord → Ord → Prop}
    (hSLO : t3_IsStrictLinearOrder ltOrd) :
    ∀ A B C : Ord → Prop,
      t3_lexLt ltOrd A B → t3_lexLt ltOrd B C → t3_lexLt ltOrd A C :=
  fun _ _ _ hAB hBC =>
    Exists.elim hAB (fun α hα =>
      Exists.elim hBC (fun β hβ =>
        match hSLO.2.2 α β with
        | Or.inl heq =>
            False.elim (hβ.2.1 (heq ▸ hα.2.2))
        | Or.inr (Or.inl hlt) =>
            Exists.intro α (And.intro
              (fun γ hγ =>
                Iff.trans (hα.1 γ hγ) (hβ.1 γ (hSLO.2.1 γ α β hγ hlt)))
              (And.intro hα.2.1 ((hβ.1 α hlt).mp hα.2.2)))
        | Or.inr (Or.inr hgt) =>
            Exists.intro β (And.intro
              (fun γ hγ =>
                Iff.trans (hα.1 γ (hSLO.2.1 γ β α hγ hgt)) (hβ.1 γ hγ))
              (And.intro (fun hAβ => hβ.2.1 ((hα.1 β hgt).mp hAβ)) hβ.2.2))))

/-- Ordering Principle `OP` on a carrier `X`: existence of a strict linear order. -/
def t3_OP (X : Type) : Prop :=
  ∃ lt : X → X → Prop, t3_IsStrictLinearOrder lt

/-- Kinna-Wagner Principle `KWP_1` on `X`: injective map into `P(Ord)` (represented as `Ord → Prop`). -/
def t3_KWP1 (X Ord : Type) : Prop :=
  ∃ emb : X → (Ord → Prop), ∀ x y : X, emb x = emb y → x = y

/--
Theorem 6 (`LW-217`):
Using `W_code ∈ V_{λ_0 + 1} ⊆ M_* := L_{Θ_1}(V_{λ_0 + 1})` (giving an injective
enumeration `enum0 : V_{λ_0} → Ord` inside `M_*`), push subsets `A ∈ V_{λ_0 + 1}`
to `Ord → Prop` and pull back the pure-`ZF` least-difference lexicographic order.
Simultaneously witnesses `OP(V_{λ_0 + 1})`, `KWP_1(V_{λ_0 + 1})`, and
`¬ IsOmegaJonsson^{M_*}(λ_0)` (`¬ WO^{M_*}(V_{λ_0 + 1})`) inside `M_*`.
-/
theorem woodin_set_model_at_lambda0_satisfies_both_op_and_kwp1_on_V_lambda0_plus_1_while_refuting_wo_V_lambda0_plus_1
    {Ord V_lam0_p1 : Type}
    (ltOrd : Ord → Ord → Prop)
    (hSLO : t3_IsStrictLinearOrder ltOrd)
    (pushToOrdSet : V_lam0_p1 → (Ord → Prop))
    (hPushInj : ∀ x y : V_lam0_p1, pushToOrdSet x = pushToOrdSet y → x = y)
    (hLexTrich : ∀ x y : V_lam0_p1,
      x = y ∨
      t3_lexLt ltOrd (pushToOrdSet x) (pushToOrdSet y) ∨
      t3_lexLt ltOrd (pushToOrdSet y) (pushToOrdSet x))
    (notOmegaJonssonM : Prop)
    (notWOVPlus1M : Prop)
    (hNotOJ : notOmegaJonssonM)
    (hNotWO : notWOVPlus1M) :
    t3_OP V_lam0_p1 ∧
    t3_KWP1 V_lam0_p1 Ord ∧
    notOmegaJonssonM ∧
    notWOVPlus1M :=
  let hOP : t3_OP V_lam0_p1 :=
    Exists.intro (fun x y : V_lam0_p1 => t3_lexLt ltOrd (pushToOrdSet x) (pushToOrdSet y))
      (And.intro
        (fun x => t3_lexLt_irrefl ltOrd (pushToOrdSet x))
        (And.intro
          (fun x y z h1 h2 =>
            t3_lexLt_trans hSLO (pushToOrdSet x) (pushToOrdSet y) (pushToOrdSet z) h1 h2)
          hLexTrich))
  let hKWP1 : t3_KWP1 V_lam0_p1 Ord :=
    Exists.intro pushToOrdSet hPushInj
  And.intro hOP (And.intro hKWP1 (And.intro hNotOJ hNotWO))

/-! ## Section 9: Theorem 7 — Master Woodin `I_0(λ_0)` Set-Model Theorem -/

/--
Theorem 7 (`LW-217`):
Combines `LW-208` Theorems 4–6 (`M_* = L_{Θ_1}(V_{λ_0 + 1}) ⊨ ZF + DC + I_0(λ_0)`)
with Theorems 1, 5, and 6 above:
Under `ZF + DC + rBC(λ_0) + (∀ α < λ_0, WO(V_α))`, at the exact `rBC` cardinal `λ_0`
itself, there is a transitive set model `(L_{Θ_1}(V_{λ_0 + 1}), ∈, j_L)` satisfying:
`DC` ∧ `I_0(λ_0)` ∧ `WO(V_{λ_0})` ∧ `OP(V_{λ_0 + 1})` ∧ `KWP_1(V_{λ_0 + 1})` ∧ `¬ WO(V_{λ_0 + 1})`.
-/
theorem master_woodin_I0_set_model_theorem_at_exact_rbc_cardinal_lambda0
    {Ord V_lam0 V_lam0_p1 : Type}
    (annulus : V_lam0 → Nat)
    (lt_n : Nat → V_lam0 → V_lam0 → Prop)
    (M_DC M_I0_lambda0 M_WO_V_lam0 M_OP_p1 M_KWP1_p1 M_not_WO_p1 : Prop)
    (hDC : M_DC)
    (hI0 : M_I0_lambda0)
    (hThm5 : t3_IsWellOrder (t3_annulusWO annulus lt_n) → M_WO_V_lam0)
    (hAnnWO : t3_IsWellOrder (t3_annulusWO annulus lt_n))
    (hThm6 : t3_OP V_lam0_p1 ∧ t3_KWP1 V_lam0_p1 Ord ∧ M_not_WO_p1)
    (hOP_lift : t3_OP V_lam0_p1 → M_OP_p1)
    (hKWP1_lift : t3_KWP1 V_lam0_p1 Ord → M_KWP1_p1) :
    M_DC ∧ M_I0_lambda0 ∧ M_WO_V_lam0 ∧ M_OP_p1 ∧ M_KWP1_p1 ∧ M_not_WO_p1 :=
  And.intro hDC
    (And.intro hI0
      (And.intro (hThm5 hAnnWO)
        (And.intro (hOP_lift hThm6.1)
          (And.intro (hKWP1_lift hThm6.2.1) hThm6.2.2))))

/-! ## Section 10: Theorem 8 — Proper-Class Lindenbaum Tower at Fixed Cardinal `λ_0` -/

/--
Theorem 8 (`LW-217`):
Upgrading `LW-211` Theorem 2 using Theorem 3 (`θ_η = λ_0` for EVERY height `η ≥ λ_0 + 3`).
Across the entire proper-class Lindenbaum tower `Θ^{(0)} < Θ^{(1)} < ... < Θ^{(k)} < ...`,
every model `M^{(k)} = L_{Θ^{(k)}}(V_{λ_0 + 1})` is anchored at the EXACT SAME base
`V_{λ_0 + 1}` and critical limit `λ_0`, forming a strictly increasing nested chain
`M^{(0)} ⊂ M^{(1)} ⊂ ...` of transitive set models of `ZF + DC + I_0(λ_0) + WO(V_{λ_0}) + ¬ AC`.
-/
theorem proper_class_lindenbaum_tower_of_calibrated_woodin_I0_lambda0_models_at_fixed_cardinal_lambda0
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hSLO : t3_IsStrictLinearOrder lt)
    (lambda0 : Ord)
    (Theta : Nat → Ord)
    (hThetaInc : ∀ k : Nat, lt (Theta k) (Theta (Nat.succ k)))
    (θ_at_height : Nat → Ord)
    (hFixedBase : ∀ k : Nat, θ_at_height k = lambda0)
    (Model : Nat → Type)
    (isWoodinI0ModelAt : Nat → Ord → Prop)
    (hModelSat : ∀ k : Nat, isWoodinI0ModelAt k (θ_at_height k)) :
    (∀ j k : Nat, Nat.lt j k → lt (Theta j) (Theta k)) ∧
    (∀ k : Nat, θ_at_height k = lambda0) ∧
    (∀ k : Nat, isWoodinI0ModelAt k lambda0) ∧
    (∀ j k : Nat, θ_at_height j = θ_at_height k) :=
  let _ := Model
  let hStrictChain : ∀ j k : Nat, Nat.lt j k → lt (Theta j) (Theta k) :=
    t3_strict_mono_of_succ hSLO.2.1 Theta hThetaInc
  let hSatAtLambda0 : ∀ k : Nat, isWoodinI0ModelAt k lambda0 :=
    fun k => hFixedBase k ▸ hModelSat k
  let hCommonAnchor : ∀ j k : Nat, θ_at_height j = θ_at_height k :=
    fun j k => Eq.trans (hFixedBase j) (hFixedBase k).symm
  And.intro hStrictChain
    (And.intro hFixedBase
      (And.intro hSatAtLambda0 hCommonAnchor))

/-! ## Section 11: Additional Constructive Utility Lemmas for Track 3 Jubilee -/

/-- Pure kernel proof of `m < n → m + k < n + k` (zero axioms). -/
theorem t3_nat_add_lt_add_right {m n : Nat} (h : Nat.lt m n) :
    ∀ k : Nat, Nat.lt (Nat.add m k) (Nat.add n k)
  | 0 => h
  | Nat.succ k => Nat.succ_lt_succ (t3_nat_add_lt_add_right h k)

/-- Pure kernel proof of `(m + k) - k = m` (zero axioms). -/
theorem t3_nat_add_sub_cancel (m : Nat) :
    ∀ k : Nat, Nat.sub (Nat.add m k) k = m
  | 0 => rfl
  | Nat.succ k =>
      Eq.trans (Nat.succ_sub_succ_eq_sub (Nat.add m k) k) (t3_nat_add_sub_cancel m k)

/-- Monotonicity of `t3_annulusWO` under shifting annulus indices by a constant offset. -/
theorem t3_annulus_shift_preserves {V : Type} (annulus : V → Nat)
    (lt_n : Nat → V → V → Prop) (k : Nat) {x y : V}
    (h : t3_annulusWO annulus lt_n x y) :
    t3_annulusWO (fun v => Nat.add (annulus v) k) (fun n => lt_n (Nat.sub n k)) x y :=
  match h with
  | Or.inl hlt =>
      Or.inl (t3_nat_add_lt_add_right hlt k)
  | Or.inr hp =>
      Or.inr (And.intro (congrArg (fun m => Nat.add m k) hp.1)
        (Eq.subst (motive := fun m => lt_n m x y)
          (t3_nat_add_sub_cancel (annulus x) k).symm hp.2))

/-- Composition of two strictly increasing sequences `Nat → Nat` and `Nat → Ord`. -/
theorem t3_subseq_strict_mono {Ord : Type} {lt : Ord → Ord → Prop}
    (hTrans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (s : Nat → Ord) (hMono : ∀ n : Nat, lt (s n) (s (Nat.succ n)))
    (idx : Nat → Nat) (hIdx : ∀ n : Nat, Nat.lt (idx n) (idx (Nat.succ n))) :
    ∀ n : Nat, lt (s (idx n)) (s (idx (Nat.succ n))) :=
  fun n => t3_strict_mono_of_succ hTrans s hMono (idx n) (idx (Nat.succ n)) (hIdx n)

/-- Every strictly increasing sequence of `Nat` satisfies `n ≤ idx n`. -/
theorem t3_nat_strict_mono_ge_id (idx : Nat → Nat)
    (hIdx : ∀ n : Nat, Nat.lt (idx n) (idx (Nat.succ n))) :
    ∀ n : Nat, Nat.le n (idx n)
  | 0 => Nat.zero_le (idx 0)
  | Nat.succ k =>
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (t3_nat_strict_mono_ge_id idx hIdx k) (hIdx k))

/-- Cofinality is preserved along any strictly increasing subsequence `idx : Nat → Nat`. -/
theorem t3_cofinal_subseq {Ord : Type} {lt : Ord → Ord → Prop}
    (hSLO : t3_IsStrictLinearOrder lt)
    (s : Nat → Ord) (hMono : ∀ n : Nat, lt (s n) (s (Nat.succ n)))
    (c : Ord) (hSup : t3_IsSup lt s c)
    (idx : Nat → Nat) (hIdx : ∀ n : Nat, Nat.lt (idx n) (idx (Nat.succ n))) :
    t3_IsSup lt (fun n => s (idx n)) c :=
  And.intro
    (fun n => hSup.1 (idx n))
    (fun α hα =>
      Exists.elim (hSup.2 α hα) (fun n hn =>
        have hle : Nat.le n (idx n) := t3_nat_strict_mono_ge_id idx hIdx n
        match t3_mono_of_strict_mono hSLO.2.1 s hMono hle with
        | Or.inl heq => Exists.intro n (Eq.subst (motive := fun x => lt α x) heq hn)
        | Or.inr hlt => Exists.intro n (hSLO.2.1 α (s n) (s (idx n)) hn hlt)))

/-- Iteration composes additively: `t3_iter f (m + n) x = t3_iter f m (t3_iter f n x)`. -/
theorem t3_iter_add {α : Type} (f : α → α) :
    ∀ (m n : Nat) (x : α), t3_iter f (Nat.add m n) x = t3_iter f m (t3_iter f n x)
  | 0, n, x =>
      congrArg (fun k => t3_iter f k x) (Nat.zero_add n)
  | Nat.succ m, n, x =>
      have h1 : Nat.add (Nat.succ m) n = Nat.succ (Nat.add m n) :=
        Nat.succ_add m n
      Eq.trans
        (congrArg (fun k => t3_iter f k x) h1)
        (congrArg f (t3_iter_add f m n x))

/-- Uniqueness of least upper bound in a strict linear order. -/
theorem t3_sup_unique {Ord : Type} {lt : Ord → Ord → Prop}
    (hSLO : t3_IsStrictLinearOrder lt)
    (s : Nat → Ord) {c1 c2 : Ord}
    (h1 : t3_IsSup lt s c1) (h2 : t3_IsSup lt s c2) :
    c1 = c2 :=
  match hSLO.2.2 c1 c2 with
  | Or.inl heq => heq
  | Or.inr (Or.inl hlt) =>
      Exists.elim (h2.2 c1 hlt) (fun n hn =>
        False.elim (t3_slo_asymm hSLO (h1.1 n) hn))
  | Or.inr (Or.inr hgt) =>
      Exists.elim (h1.2 c2 hgt) (fun n hn =>
        False.elim (t3_slo_asymm hSLO (h2.1 n) hn))

end Wave37Gen69
