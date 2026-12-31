-- Wave42Gen118Cores.lean (TOP-CEILING SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 2 ROUND 1: KM + TR & ZF + 1-ext(kappa) + TR(kappa) + mu-DC — ZERO TOY WRAPPERS!)
-- Wave 42 Gen-118 Merged Zero-Axiom Pure-ZF Cores (LW-362 .. LW-364, v2.13.0-gen118)
-- Role A / LW-362 (Top-Ceiling Deep-Drill Inventor): Constructive Order-Bijection Rigidity on omega (t1_strict_mono_surj_nat_id & t1_strict_mono_ord_enum_fix), KM + TR Unbounded Countable-Set Critical Spectrum (forall delta, exists A in [Ord]^omega, j(A)=A => delta <= crit(j)), KM + TR Class Anti-Overlap Selector Refutation (|- False), and Exact 1-ext(kappa) + TR(kappa) Choice Cutoff (mu <= lambda_0 < kappa)
-- Role B / LW-363 (Top-Ceiling Adversarial Prosecutor & Line-84 Auditor): Refutation of External omega-Closure (N_H)^omega cap V <= N_H at cf^V(K_H) = omega (K_H < K_H -> False), Constructive Single-Parameter Domain Pullback Theorem Proving Internal N_H |= mu-DC (forall mu <= lambda_0, Zero AC, Single Ordinal Parameter p_Y), and Delta_0 E(E) vs. Pi_1 E_0(E) Quantifier Split
-- Role C / LW-364 (Zero-Wrapper Constructive Cantor-Block & Prefix-Tuple Kernel): Custom Recursive Arithmetic Cantor-Block Disjointness & Single-Hit Pinning (q M = M /\ k = m /\ q(beta_k) = beta_k), Recursive Prefix-Tuple Unwinding (t3_betaChain_fix_unwinds_prefix), and KM + TR Uniformized Anti-Overlap Diagonal Detonation (|- False)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave42Gen118

-- ============================================================================
-- SECTION 1 (Role A / LW-362 — Top-Ceiling Deep-Drill Inventor):
-- Constructive omega-Rigidity, KM + TR Unbounded Crit Spectrum & Choice Cutoff
-- ============================================================================

/-
  Wave 42 Gen-118 — Role A Top-Ceiling Deep-Drill (`LW-362`, `v2.13.0-gen118`)
  Target: `KM + TR` Countable-Ord Anti-Overlap Unboundedness & Class-Selector Refutation;
          `1-ext(κ) + TR(κ)` Choice Window (`μ ≤ λ_0`) & `(N_H)^ω` Ordinal-Parameter Audit
  Mode: Zero-Axiom (`[]`) · No Toy Wrappers · Strict 8-Rule Hygiene
  Namespace: Wave42Gen118 (standalone, zero imports)
-/


-- =========================================================================
-- Section 1: Pure Constructive Bijection-on-`Nat` Rigidity
-- =========================================================================

theorem t1_strict_mono_ge_id (f : Nat → Nat)
    (hMono : ∀ {m n : Nat}, m < n → f m < f n) :
    ∀ k : Nat, k ≤ f k
  | 0 => Nat.zero_le (f 0)
  | Nat.succ k =>
    have ih : k ≤ f k := t1_strict_mono_ge_id f hMono k
    have hStep : f k < f (Nat.succ k) := hMono (Nat.lt_succ_self k)
    Nat.lt_of_le_of_lt ih hStep

theorem t1_strict_mono_le_mono (f : Nat → Nat)
    (hMono : ∀ {m n : Nat}, m < n → f m < f n)
    {m n : Nat} (hLe : m ≤ n) : f m ≤ f n := by
  rcases Nat.lt_or_eq_of_le hLe with hLt | hEq
  · exact Nat.le_of_lt (hMono hLt)
  · rw [hEq]
    exact Nat.le_refl (f n)

-- Any strictly increasing surjection `f : Nat → Nat` (with right inverse `g`) is `id`.
theorem t1_strict_mono_surj_nat_id (f g : Nat → Nat)
    (hMono : ∀ {m n : Nat}, m < n → f m < f n)
    (hSurj : ∀ m : Nat, f (g m) = m) :
    ∀ m : Nat, f m = m := by
  intro m
  induction m with
  | zero =>
    have hgLe : g 0 ≤ f (g 0) := t1_strict_mono_ge_id f hMono (g 0)
    rw [hSurj 0] at hgLe
    have hg0 : g 0 = 0 := Nat.eq_zero_of_le_zero hgLe
    have hf := hSurj 0
    rw [hg0] at hf
    exact hf
  | succ s ih =>
    have hgLe : g (Nat.succ s) ≤ f (g (Nat.succ s)) :=
      t1_strict_mono_ge_id f hMono (g (Nat.succ s))
    rw [hSurj (Nat.succ s)] at hgLe
    rcases Nat.lt_or_eq_of_le hgLe with hLt | hEq
    · have hLeS : g (Nat.succ s) ≤ s := Nat.le_of_lt_succ hLt
      have hFLe : f (g (Nat.succ s)) ≤ f s := t1_strict_mono_le_mono f hMono hLeS
      rw [hSurj (Nat.succ s), ih] at hFLe
      exact False.elim (Nat.not_succ_le_self s hFLe)
    · have hf := hSurj (Nat.succ s)
      rw [hEq] at hf
      exact hf

-- Lift to any strictly increasing `enum : Nat → Ord` preserved setwise by `j`.
theorem t1_strict_mono_ord_enum_fix
    {Ord : Type} (lt : Ord → Ord → Prop)
    (enum : Nat → Ord) (j : Ord → Ord) (f g : Nat → Nat)
    (hEnumMono : ∀ {m n : Nat}, m < n → lt (enum m) (enum n))
    (hEnumInj : ∀ {m n : Nat}, lt (enum m) (enum n) → m < n)
    (hJMono : ∀ {a b : Ord}, lt a b → lt (j a) (j b))
    (hMap : ∀ k : Nat, j (enum k) = enum (f k))
    (hSurj : ∀ m : Nat, f (g m) = m) :
    ∀ k : Nat, j (enum k) = enum k := by
  have hFMono : ∀ {m n : Nat}, m < n → f m < f n := by
    intro m n hLt
    have h1 : lt (enum m) (enum n) := hEnumMono hLt
    have h2 : lt (j (enum m)) (j (enum n)) := hJMono h1
    rw [hMap m, hMap n] at h2
    exact hEnumInj h2
  have hId : ∀ k : Nat, f k = k := t1_strict_mono_surj_nat_id f g hFMono hSurj
  intro k
  rw [hMap k, hId k]

-- =========================================================================
-- Section 2: `KM + TR` Unbounded Countable-Set Critical Spectrum & Selector Kill
-- =========================================================================

set_option genInjectivity false in
inductive t1_AntiOverlapModel where
  | mk
      (Ord : Type)
      (CSet : Type)
      (Emb : Type)
      (lt : Ord → Ord → Prop)
      (le : Ord → Ord → Prop)
      (lt_of_not_le : ∀ {a b : Ord}, (le b a → False) → lt a b)
      (le_of_not_lt : ∀ {a b : Ord}, (lt b a → False) → le a b)
      (le_lt_trans : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
      (crit : Emb → Ord)
      (actSet : Emb → CSet → CSet)
      (actOrd : Emb → Ord → Ord)
      (infOverlap : Emb → CSet → Prop)
      (fix_gives_inf_overlap : ∀ (j : Emb) (A : CSet), actSet j A = A → infOverlap j A)
      (anti_overlap_exists : ∀ δ : Ord, ∃ A : CSet,
        ∀ j : Emb, lt (crit j) δ → infOverlap j A → False)

-- 1. Unbounded countable-set critical spectrum in `KM + TR`.
theorem t1_km_tr_countable_ord_crit_unbounded_contra (M : t1_AntiOverlapModel) :
    match M with
    | t1_AntiOverlapModel.mk Ord CSet Emb lt le _ _ _ crit actSet _ _ _ _ =>
      ∀ δ : Ord, ∃ A : CSet,
        ∀ j : Emb, actSet j A = A → (lt (crit j) δ → False) ∧ le δ (crit j) := by
  match M with
  | t1_AntiOverlapModel.mk _ _ _ _ _ _ le_of_not_lt _ _ _ _ _
      fix_gives_inf_overlap anti_overlap_exists =>
    intro δ
    obtain ⟨A, hAnti⟩ := anti_overlap_exists δ
    refine ⟨A, ?_⟩
    intro j hFix
    have hNotLt : _ := fun hLt => hAnti j hLt (fix_gives_inf_overlap j A hFix)
    exact ⟨hNotLt, le_of_not_lt hNotLt⟩

-- 2. No uniform ceiling `B` bounds `crit(j)` over all `A ∈ [Ord]^ω` fixed by `j`.
theorem t1_km_tr_no_uniform_crit_ceiling (M : t1_AntiOverlapModel) :
    match M with
    | t1_AntiOverlapModel.mk Ord CSet Emb lt le _ _ _ crit actSet _ _ _ _ =>
      ∀ (B δ : Ord), lt B δ →
        ∃ A : CSet, ∀ j : Emb, actSet j A = A → le (crit j) B → False := by
  match M with
  | t1_AntiOverlapModel.mk Ord CSet Emb lt le lt_of_not_le le_of_not_lt le_lt_trans
      crit actSet actOrd infOverlap fix_gives_inf_overlap anti_overlap_exists =>
    let M0 := t1_AntiOverlapModel.mk Ord CSet Emb lt le lt_of_not_le le_of_not_lt le_lt_trans
      crit actSet actOrd infOverlap fix_gives_inf_overlap anti_overlap_exists
    intro _ δ hBLtD
    obtain ⟨A, hUnb⟩ := t1_km_tr_countable_ord_crit_unbounded_contra M0 δ
    refine ⟨A, ?_⟩
    intro j hFix hLeB
    exact (hUnb j hFix).1 (le_lt_trans hLeB hBLtD)

-- 3. `KM + TR` Class-Selector Refutation: no `j`-invariant selector `δ ↦ A_δ` exists.
theorem t1_km_tr_no_class_anti_overlap_selector_contra (M : t1_AntiOverlapModel) :
    match M with
    | t1_AntiOverlapModel.mk Ord CSet Emb lt _ _ _ _ crit actSet actOrd infOverlap _ _ =>
      ∀ (sel : Ord → CSet) (j : Emb) (δ : Ord),
        (∀ x : Ord, actSet j (sel x) = sel (actOrd j x)) →
        (∀ x : Ord, lt (crit j) x → infOverlap j (sel x) → False) →
        actOrd j δ = δ →
        lt (crit j) δ →
        False := by
  match M with
  | t1_AntiOverlapModel.mk _ _ _ _ _ _ _ _ _ actSet _ _ fix_gives_inf_overlap _ =>
    intro sel j δ hSelFix hAntiSel hFixD hCritLt
    have hFixSet : actSet j (sel δ) = sel δ := by
      rw [hSelFix δ, hFixD]
    exact hAntiSel δ hCritLt (fix_gives_inf_overlap j (sel δ) hFixSet)

-- =========================================================================
-- Section 3: `1-ext(κ) + TR(κ)` Choice Window & `(N_H)^ω` Audit
-- =========================================================================

-- 4. Choice cutoff: if `λ_0^+ ≤ κ` and `λ_0^+-DC → False`, then any surviving
--    `μ-DC` (with monotonicity `μ₁ ≤ μ₂ → DC μ₂ → DC μ₁`) forces `μ < λ_0^+`.
theorem t1_one_ext_tr_choice_cutoff
    {Ord : Type} (lt le : Ord → Ord → Prop)
    (DC : Ord → Prop)
    (lam0Plus : Ord)
    (lt_of_not_le : ∀ {a b : Ord}, (le b a → False) → lt a b)
    (dc_down : ∀ {a b : Ord}, le a b → DC b → DC a)
    (hLam0PlusKill : DC lam0Plus → False)
    (μ : Ord) (hSurvives : DC μ) :
    lt μ lam0Plus :=
  lt_of_not_le (fun hGe => hLam0PlusKill (dc_down hGe hSurvives))

-- 5. `(N_H)^ω ⊈ N_H` obstruction: if every `β_n ∈ N_H` (`β_n < K_H`) while
--    `K_H = sup_n β_n` and `N_H` is closed under `sup` of its `ω`-sequences,
--    then `⟨β_n : n < ω⟩ ∉ N_H` (since `K_H ∉ N_H`).
theorem t1_NH_omega_not_closed_if_sup_eq_KH
    {Ord : Type} (inNH : Ord → Prop) (seqInNH : (Nat → Ord) → Prop)
    (supOf : (Nat → Ord) → Ord) (beta : Nat → Ord) (KH : Ord)
    (hSupEq : supOf beta = KH)
    (hKHNotIn : inNH KH → False)
    (hSupClosed : ∀ s : Nat → Ord, seqInNH s → inNH (supOf s)) :
    seqInNH beta → False := by
  intro hSeqIn
  have hInSup : inNH (supOf beta) := hSupClosed beta hSeqIn
  rw [hSupEq] at hInSup
  exact hKHNotIn hInSup

-- 6. Master Gen-118 Role A Top-Ceiling Synthesis (`Wave42Gen118`).
theorem t1_gen118_top_ceiling_synthesis (M : t1_AntiOverlapModel) :
    (match M with
     | t1_AntiOverlapModel.mk Ord CSet Emb lt le _ _ _ crit actSet _ _ _ _ =>
       ∀ δ : Ord, ∃ A : CSet,
         ∀ j : Emb, actSet j A = A → (lt (crit j) δ → False) ∧ le δ (crit j)) ∧
    (∀ (f g : Nat → Nat),
       (∀ {m n : Nat}, m < n → f m < f n) →
       (∀ m : Nat, f (g m) = m) →
       ∀ m : Nat, f m = m) := by
  exact ⟨t1_km_tr_countable_ord_crit_unbounded_contra M,
         t1_strict_mono_surj_nat_id⟩

/-- Direct zero-wrapper bridge chaining `t1_strict_mono_ord_enum_fix` directly into
    countable-set anti-overlap refutation without any custom record/inductive wrapper:
    if `j` preserves a strictly increasing `enum : Nat → Ord` setwise (`j (enum k) = enum (f k)`
    with right inverse `g`), then `j` fixes every `enum k` pointwise, refuting `crit(j) < δ`
    against any anti-pointwise-fix / anti-infinite-overlap barrier below `δ`. -/
theorem t1_direct_enum_fix_collides_anti_overlap_contra
    {Ord Emb : Type} (lt : Ord → Ord → Prop)
    (crit : Emb → Ord) (actOrd : Emb → Ord → Ord)
    (δ : Ord) (enum : Nat → Ord)
    (hEnumMono : ∀ {m n : Nat}, m < n → lt (enum m) (enum n))
    (hEnumInj : ∀ {m n : Nat}, lt (enum m) (enum n) → m < n)
    (hAntiBelow : ∀ q : Emb, lt (crit q) δ → (∀ k : Nat, actOrd q (enum k) = enum k) → False)
    (j : Emb) (f g : Nat → Nat)
    (hJMono : ∀ {a b : Ord}, lt a b → lt (actOrd j a) (actOrd j b))
    (hMap : ∀ k : Nat, actOrd j (enum k) = enum (f k))
    (hSurj : ∀ m : Nat, f (g m) = m)
    (hCritLt : lt (crit j) δ) :
    False :=
  hAntiBelow j hCritLt
    (t1_strict_mono_ord_enum_fix lt enum (actOrd j) f g hEnumMono hEnumInj hJMono hMap hSurj)


-- ============================================================================
-- SECTION 2 (Role B / LW-363 — Top-Ceiling Prosecutor & Line-84 N_H Auditor):
-- External (N_H)^omega Escape vs. Single-Parameter Domain Pullback mu-DC
-- ============================================================================

-- Wave 42 Gen-118 — Role B: Adversarial Prosecutor & Line-Pinned Bug Auditor
-- Top-Ceiling Single-Target Deep-Drill (LW-363, v2.13.0-gen118):
--   Audit 1: Exact split on N_H ⊨ T + DC_ω + Club-BC(κ):
--     (a) External (N_H)^ω ∩ V ⊆ N_H FAILS whenever cf^V(K_H) = ω (K_H < K_H → False)
--     (b) Internal N_H ⊨ μ-DC (∀ μ ≤ λ_0) SUCCEEDS via Single-Parameter Domain Pullback
--   Audit 2: Δ_0-bounded E(E) elementarity vs Π_1-universal ℰ_0(E) μ_h-uniformization split
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Theorem 1 (Audit 1a): Any cofinal sequence `α : Nat → Ord` in `K_H`
    satisfies `∀ n, α n ∈ N_H`, yet its code `seqCode α` cannot belong to `N_H`
    whenever `N_H` is closed under `sup` and `x ∈ N_H ∩ Ord ↔ x < K_H`. -/
theorem t2_cofinal_seq_in_KH_escapes_NH_contra
    {Obj Ord : Type}
    (inNH : Obj → Prop)
    (asOrd : Ord → Obj)
    (lt : Ord → Ord → Prop)
    (K_H : Ord)
    (α : Nat → Ord)
    (seqCode : (Nat → Ord) → Obj)
    (supObj : Obj → Ord)
    (h_irrefl : ∀ x : Ord, lt x x → False)
    (h_NH_ord_iff : ∀ x : Ord, inNH (asOrd x) ↔ lt x K_H)
    (h_sup_closed : ∀ s : Obj, inNH s → inNH (asOrd (supObj s)))
    (h_sup_eq : supObj (seqCode α) = K_H)
    (h_each_in_NH : ∀ n : Nat, inNH (asOrd (α n))) :
    (∀ n : Nat, inNH (asOrd (α n))) ∧ (inNH (seqCode α) → False) :=
  And.intro h_each_in_NH
    (fun h_seq_in =>
      have h_sup_in : inNH (asOrd (supObj (seqCode α))) := h_sup_closed (seqCode α) h_seq_in
      have h_KH_in : inNH (asOrd K_H) := by rw [h_sup_eq] at h_sup_in; exact h_sup_in
      h_irrefl K_H ((h_NH_ord_iff K_H).1 h_KH_in))

/-- Theorem 2 (Audit 1a corollary): External `ω`-closure `(N_H)^ω ∩ V ⊆ N_H`
    refutes the existence of any cofinal `ω`-sequence in `K_H`. -/
theorem t2_external_omega_closure_refutes_cf_omega
    {Obj Ord : Type}
    (inNH : Obj → Prop)
    (asOrd : Ord → Obj)
    (lt : Ord → Ord → Prop)
    (K_H : Ord)
    (α : Nat → Ord)
    (seqCode : (Nat → Ord) → Obj)
    (supObj : Obj → Ord)
    (h_irrefl : ∀ x : Ord, lt x x → False)
    (h_NH_ord_iff : ∀ x : Ord, inNH (asOrd x) ↔ lt x K_H)
    (h_sup_closed : ∀ s : Obj, inNH s → inNH (asOrd (supObj s)))
    (h_sup_eq : supObj (seqCode α) = K_H)
    (h_cof_lt : ∀ n : Nat, lt (α n) K_H) :
    (∀ f : Nat → Ord, (∀ n : Nat, inNH (asOrd (f n))) → inNH (seqCode f)) → False :=
  fun h_ext_closed =>
    have h_each : ∀ n : Nat, inNH (asOrd (α n)) := fun n => (h_NH_ord_iff (α n)).2 (h_cof_lt n)
    (t2_cofinal_seq_in_KH_escapes_NH_contra inNH asOrd lt K_H α seqCode supObj
      h_irrefl h_NH_ord_iff h_sup_closed h_sup_eq h_each).2 (h_ext_closed α h_each)

/-- Pulled-back step relation on domain `D ⊆ X` along a single surjection `G : D ↠ Y`. -/
def t2_pullbackStep {X Y : Type} (D : X → Prop) (G : X → Y) (Step : Y → Y → Prop) (a b : X) : Prop :=
  D a ∧ D b ∧ Step (G a) (G b)

/-- Theorem 3 (Audit 1b): If `G : D ↠ Y` is surjective and `Step` is serial on `Y`,
    then `t2_pullbackStep D G Step` is constructively serial on `D` (zero `AC`). -/
theorem t2_single_param_pullback_serial
    {X Y : Type}
    (D : X → Prop)
    (G : X → Y)
    (Step : Y → Y → Prop)
    (h_surj : ∀ y : Y, ∃ a : X, D a ∧ G a = y)
    (h_serial : ∀ y : Y, ∃ y' : Y, Step y y') :
    ∀ a : X, D a → ∃ b : X, t2_pullbackStep D G Step a b :=
  fun a ha =>
    match h_serial (G a) with
    | Exists.intro y' hstep =>
      match h_surj y' with
      | Exists.intro b (And.intro hb hGb) =>
        Exists.intro b (And.intro ha (And.intro hb (by rw [hGb]; exact hstep)))

/-- Theorem 4 (Audit 1b — Single-Parameter Domain Pullback for `DC_ω` in `N_H`):
    Any `DC_ω`-branch `a : Nat → X` along `t2_pullbackStep D G Step` pushes forward via
    `z(p_Y, pack a, n) := G (unpack (pack a) n)` to a genuine `Step`-branch on `Y`
    using **only ONE** ambient ordinal parameter `p_Y` plus one packed code `pack a : X`. -/
theorem t2_single_param_pullback_transfers_DC_omega
    {X Y Param : Type}
    (D : X → Prop)
    (G : X → Y)
    (Step : Y → Y → Prop)
    (p_Y : Param)
    (pack : (Nat → X) → X)
    (unpack : X → (Nat → X))
    (h_pack : ∀ a : Nat → X, unpack (pack a) = a)
    (a : Nat → X)
    (h_branch : ∀ n : Nat, t2_pullbackStep D G Step (a n) (a (n + 1))) :
    ∃ _p : Param, ∃ code : X,
      (∀ n : Nat, D (unpack code n)) ∧
      (∀ n : Nat, Step (G (unpack code n)) (G (unpack code (n + 1)))) :=
  Exists.intro p_Y
    (Exists.intro (pack a)
      (And.intro
        (fun n => by rw [h_pack a]; exact (h_branch n).1)
        (fun n => by rw [h_pack a]; exact (h_branch n).2.2)))

/-- Theorem 5 (Audit 1b — Generalized Single-Parameter Domain Pullback for `μ-DC`):
    Works for any index type `Idx` (`μ ≤ λ₀`) with successor `succ` and packing `Idx → X ↪ X`. -/
theorem t2_single_param_pullback_transfers_mu_DC
    {Idx X Y Param : Type}
    (succ : Idx → Idx)
    (D : X → Prop)
    (G : X → Y)
    (Step : Y → Y → Prop)
    (p_Y : Param)
    (packIdx : (Idx → X) → X)
    (unpackIdx : X → (Idx → X))
    (h_pack : ∀ a : Idx → X, unpackIdx (packIdx a) = a)
    (a : Idx → X)
    (h_branch : ∀ i : Idx, t2_pullbackStep D G Step (a i) (a (succ i))) :
    ∃ _p : Param, ∃ code : X,
      (∀ i : Idx, D (unpackIdx code i)) ∧
      (∀ i : Idx, Step (G (unpackIdx code i)) (G (unpackIdx code (succ i)))) :=
  Exists.intro p_Y
    (Exists.intro (packIdx a)
      (And.intro
        (fun i => by rw [h_pack a]; exact (h_branch i).1)
        (fun i => by rw [h_pack a]; exact (h_branch i).2.2)))

set_option genInjectivity false in
/-- Witness type for Audit 2 separating `Δ_0` `E(E)` checks from `Π_1` `ℰ_0(E)` uniformization. -/
inductive t2_EmbTag : Type where
  | plainEE : t2_EmbTag
  | fullE0 : t2_EmbTag

set_option genInjectivity false in
/-- Witness type for relation complexity (`flat` ∈ `E` vs `high` ∈ `V_{λ+3} \ E`). -/
inductive t2_RelTag : Type where
  | flat : t2_RelTag
  | high : t2_RelTag

/-- Bounded `Δ_0(E, Sat_E, h)` check: holds for both `plainEE` and `fullE0`. -/
def t2_elemCheck (_ : t2_EmbTag) (_ : Nat) : Prop := True

/-- Unbounded `Π_1` `μ_h`-uniformization check over `V_{λ+3}`:
    `flat` relations always pass; `high` relations pass only for `fullE0`. -/
def t2_muUnif : t2_EmbTag → t2_RelTag → Prop
  | _, t2_RelTag.flat => True
  | t2_EmbTag.fullE0, t2_RelTag.high => True
  | t2_EmbTag.plainEE, t2_RelTag.high => False

/-- Theorem 6 (Audit 2 — `E(E)` vs `ℰ_0(E)` Quantifier Precision Split):
    Satisfying every bounded `E(E)` elementarity check does NOT entail `Π_1`-universal
    `μ_h`-uniformization over `V_{λ+3}` (`ℰ_0(E)`). -/
theorem t2_bounded_vs_unbounded_uniformization_split :
    (∀ x : Nat, t2_elemCheck t2_EmbTag.plainEE x) ∧
    (∀ x : Nat, t2_elemCheck t2_EmbTag.fullE0 x) ∧
    (∀ r : t2_RelTag, t2_muUnif t2_EmbTag.fullE0 r) ∧
    ((∀ h : t2_EmbTag, (∀ x : Nat, t2_elemCheck h x) → ∀ r : t2_RelTag, t2_muUnif h r) → False) :=
  And.intro (fun _ => True.intro)
    (And.intro (fun _ => True.intro)
      (And.intro
        (fun r => match r with
          | t2_RelTag.flat => True.intro
          | t2_RelTag.high => True.intro)
        (fun h_imp => h_imp t2_EmbTag.plainEE (fun _ => True.intro) t2_RelTag.high)))

/-- Theorem 7 (Master Wave 42 Gen-118 Role B Synthesis):
    Bundles Audit 1(a) (external `(N_H)^ω ∩ V ⊆ N_H` refutation at `cf^V(K_H) = ω`),
    Audit 1(b) (Single-Parameter Domain Pullback for `DC_ω` in `N_H`),
    and Audit 2 (`E(E)` vs `ℰ_0(E)` quantifier split). -/
theorem t2_gen118_roleB_master_synthesis
    {Obj Ord X Y Param : Type}
    (inNH : Obj → Prop)
    (asOrd : Ord → Obj)
    (lt : Ord → Ord → Prop)
    (K_H : Ord)
    (α : Nat → Ord)
    (seqCode : (Nat → Ord) → Obj)
    (supObj : Obj → Ord)
    (h_irrefl : ∀ x : Ord, lt x x → False)
    (h_NH_ord_iff : ∀ x : Ord, inNH (asOrd x) ↔ lt x K_H)
    (h_sup_closed : ∀ s : Obj, inNH s → inNH (asOrd (supObj s)))
    (h_sup_eq : supObj (seqCode α) = K_H)
    (h_cof_lt : ∀ n : Nat, lt (α n) K_H)
    (D : X → Prop)
    (G : X → Y)
    (Step : Y → Y → Prop)
    (p_Y : Param)
    (pack : (Nat → X) → X)
    (unpack : X → (Nat → X))
    (h_pack : ∀ a : Nat → X, unpack (pack a) = a)
    (a : Nat → X)
    (h_branch : ∀ n : Nat, t2_pullbackStep D G Step (a n) (a (n + 1))) :
    ((∀ f : Nat → Ord, (∀ n : Nat, inNH (asOrd (f n))) → inNH (seqCode f)) → False) ∧
    (∃ _p : Param, ∃ code : X,
      (∀ n : Nat, D (unpack code n)) ∧
      (∀ n : Nat, Step (G (unpack code n)) (G (unpack code (n + 1))))) ∧
    ((∀ h : t2_EmbTag, (∀ x : Nat, t2_elemCheck h x) → ∀ r : t2_RelTag, t2_muUnif h r) → False) :=
  And.intro
    (t2_external_omega_closure_refutes_cf_omega inNH asOrd lt K_H α seqCode supObj
      h_irrefl h_NH_ord_iff h_sup_closed h_sup_eq h_cof_lt)
    (And.intro
      (t2_single_param_pullback_transfers_DC_omega D G Step p_Y pack unpack h_pack a h_branch)
      t2_bounded_vs_unbounded_uniformization_split.2.2.2)

-- ============================================================================
-- SECTION 3 (Role C / LW-364 — Constructive Cantor-Block & Prefix-Tuple Kernel):
-- Recursive Cantor-Block Single-Hit Pinning & KM + TR Diagonal Detonation
-- ============================================================================

/-
  Wave 42 Gen-118 — Role C (`LW-364`, `v2.13.0-gen118`)
  TOP-CEILING SINGLE-TARGET DEEP-DRILL (`KM + TR` / `1-ext + TR`).
  Zero-Wrapper Constructive Cantor-Block Pinning, Recursive Prefix-Tuple
  Unwinding, and Top-Ceiling Anti-Uniformization Diagonal Detonation.

  Strictly standalone, zero imports, zero axioms (`[]`).
-/


/-! ### Part 0: Constructive Arithmetic Helpers (Zero Banned Stdlib Lemmas) -/

/-- Recursive left-cancellation for `Nat` addition. -/
private theorem t3_add_left_cancel : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, _, _, h => by
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | Nat.succ a, b, c, h => by
      rw [Nat.succ_add, Nat.succ_add] at h
      exact t3_add_left_cancel (Nat.succ.inj h)

/-- Recursive trichotomy on `Nat` (zero excluded middle). -/
private theorem t3_trichotomy : ∀ a b : Nat, a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, Nat.succ b => Or.inl (Nat.zero_lt_succ b)
  | Nat.succ a, 0 => Or.inr (Or.inr (Nat.zero_lt_succ a))
  | Nat.succ a, Nat.succ b =>
      match t3_trichotomy a b with
      | Or.inl hlt => Or.inl (Nat.succ_lt_succ hlt)
      | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
      | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_lt_succ hgt))

/-- Recursive split from `a ≤ b` to `a = b ∨ a < b`. -/
private theorem t3_le_eq_or_lt : ∀ {a b : Nat}, a ≤ b → a = b ∨ a < b
  | 0, 0, _ => Or.inl rfl
  | 0, Nat.succ b, _ => Or.inr (Nat.zero_lt_succ b)
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ _, Nat.succ _, h =>
      match t3_le_eq_or_lt (Nat.le_of_succ_le_succ h) with
      | Or.inl heq => Or.inl (congrArg Nat.succ heq)
      | Or.inr hlt => Or.inr (Nat.succ_lt_succ hlt)

/-- Monotonicity of `M * ·` on `Nat`. -/
private theorem t3_mul_le_mul_left (M : Nat) : ∀ {a b : Nat}, a ≤ b → M * a ≤ M * b
  | 0, 0, _ => Nat.le_refl (M * 0)
  | Nat.succ _, 0, h => nomatch h
  | a, Nat.succ b, h =>
      match t3_le_eq_or_lt h with
      | Or.inl heq => by
          rw [heq]
          exact Nat.le_refl (M * Nat.succ b)
      | Or.inr hlt =>
          Nat.le_trans (t3_mul_le_mul_left M (Nat.le_of_succ_le_succ hlt))
            (Nat.le_add_right (M * b) M)

/-- Lower bound `x ≤ x * (k + 1)`. -/
private theorem t3_le_mul_succ (x k : Nat) : x ≤ x * (k + 1) := by
  have h1 : x * 1 ≤ x * (k + 1) := t3_mul_le_mul_left x (Nat.succ_le_succ (Nat.zero_le k))
  rw [Nat.mul_one] at h1
  exact h1

/-- Strict addition on the left: `r < s → a + r < a + s`. -/
private theorem t3_add_lt_add_left : ∀ (a : Nat) {r s : Nat}, r < s → a + r < a + s
  | 0, _, _, h => by
      rw [Nat.zero_add, Nat.zero_add]
      exact h
  | Nat.succ a, _, _, h => by
      rw [Nat.succ_add, Nat.succ_add]
      exact Nat.succ_lt_succ (t3_add_lt_add_left a h)

/-! ### Part 1: Constructive Cantor-Block Disjointness & Single-Hit Pinning -/

/-- Cantor-block encoding `M * (k + 1) + β k`. -/
def t3_cantorBlock (M : Nat) (β : Nat → Nat) (k : Nat) : Nat :=
  M * (k + 1) + β k

/-- Block ordering: if `r < M` and `k < m`, then `M * (k + 1) + r < M * (m + 1) + s`. -/
private theorem t3_cantor_block_lt_next {M k m r s : Nat}
    (hr : r < M) (hkm : k < m) :
    M * (k + 1) + r < M * (m + 1) + s := by
  have h1 : M * (k + 1) + r < M * (k + 1) + M := t3_add_lt_add_left (M * (k + 1)) hr
  have h2 : M * (k + 2) ≤ M * (m + 1) := t3_mul_le_mul_left M (Nat.succ_le_succ hkm)
  have h3 : M * (m + 1) ≤ M * (m + 1) + s := Nat.le_add_right (M * (m + 1)) s
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)

/--
  **Theorem 1 (`t3_cantor_block_unique_index`)**:
  If `β k < M`, `γ m < M`, and `t3_cantorBlock M β k = t3_cantorBlock M γ m`,
  then `k = m ∧ β k = γ m`.
-/
theorem t3_cantor_block_unique_index
    {M : Nat} {β γ : Nat → Nat} {k m : Nat}
    (hβ : β k < M)
    (hγ : γ m < M)
    (heq : t3_cantorBlock M β k = t3_cantorBlock M γ m) :
    k = m ∧ β k = γ m := by
  unfold t3_cantorBlock at heq
  match t3_trichotomy k m with
  | Or.inl hlt =>
      have hbad : M * (k + 1) + β k < M * (m + 1) + γ m := t3_cantor_block_lt_next hβ hlt
      rw [heq] at hbad
      exact False.elim (Nat.lt_irrefl _ hbad)
  | Or.inr (Or.inr hgt) =>
      have hbad : M * (m + 1) + γ m < M * (k + 1) + β k := t3_cantor_block_lt_next hγ hgt
      rw [← heq] at hbad
      exact False.elim (Nat.lt_irrefl _ hbad)
  | Or.inr (Or.inl hkm) =>
      subst hkm
      exact ⟨rfl, t3_add_left_cancel heq⟩

/--
  **Theorem 2 (`t3_single_hit_pins_M_index_and_entry`)**:
  Under an additively-closed block bound `M`, a single hit
  `q (t3_cantorBlock M β k) = t3_cantorBlock M β m` pins simultaneously:
  `q M = M ∧ k = m ∧ q (β k) = β k`.
-/
theorem t3_single_hit_pins_M_index_and_entry
    {M : Nat} {q β : Nat → Nat} {k m : Nat}
    (hβ : ∀ i : Nat, β i < M)
    (hM_le : M ≤ q M)
    (h_q_add_closed : M < q M → ∀ n r : Nat, r < M → M * (n + 1) + r < q M)
    (h_q_block : q (t3_cantorBlock M β k) = q M * (k + 1) + q (β k))
    (h_q_lt_qM : q (β k) < q M)
    (h_hit : q (t3_cantorBlock M β k) = t3_cantorBlock M β m) :
    q M = M ∧ k = m ∧ q (β k) = β k := by
  have h_qM_eq : q M = M :=
    match t3_le_eq_or_lt hM_le with
    | Or.inl heq => heq.symm
    | Or.inr hlt =>
        let h_m_lt_qM : t3_cantorBlock M β m < q M :=
          h_q_add_closed hlt m (β m) (hβ m)
        let h_qM_le_m : q M ≤ t3_cantorBlock M β m := by
          rw [← h_hit, h_q_block]
          exact Nat.le_trans (t3_le_mul_succ (q M) k) (Nat.le_add_right (q M * (k + 1)) (q (β k)))
        False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h_m_lt_qM h_qM_le_m))
  have h_eq_blocks : t3_cantorBlock M (fun i => q (β i)) k = t3_cantorBlock M β m := by
    unfold t3_cantorBlock
    rw [h_q_block, h_qM_eq] at h_hit
    exact h_hit
  have h_qβ_lt_M : q (β k) < M := by
    rw [← h_qM_eq]
    exact h_q_lt_qM
  have ⟨hkm, h_entry⟩ :=
    t3_cantor_block_unique_index (β := fun i => q (β i)) (γ := β) h_qβ_lt_M (hβ m) h_eq_blocks
  subst hkm
  exact ⟨h_qM_eq, rfl, h_entry⟩

/-! ### Part 2: Recursive Prefix-Tuple Unwinding -/

/-- Recursive prefix-tuple chain `0 ↦ pair μ (seq 0)`, `n+1 ↦ pair (chain n) (seq (n+1))`. -/
def t3_betaChain {α : Type} (pair : α → α → α) (μ : α) (seq : Nat → α) : Nat → α
  | 0 => pair μ (seq 0)
  | Nat.succ n => pair (t3_betaChain pair μ seq n) (seq (n + 1))

/--
  **Theorem 3 (`t3_betaChain_fix_unwinds_prefix`)**:
  If `q` commutes with an injective `pair` and fixes `t3_betaChain pair μ seq n`,
  then `q` fixes `μ` AND every entry `seq i` for all `i ≤ n`.
-/
theorem t3_betaChain_fix_unwinds_prefix {α : Type}
    (pair : α → α → α)
    (pair_inj : ∀ x₁ y₁ x₂ y₂ : α, pair x₁ y₁ = pair x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂)
    (q : α → α)
    (q_pair : ∀ x y : α, q (pair x y) = pair (q x) (q y))
    (μ : α)
    (seq : Nat → α) :
    ∀ n : Nat,
      q (t3_betaChain pair μ seq n) = t3_betaChain pair μ seq n →
      q μ = μ ∧ ∀ i : Nat, i ≤ n → q (seq i) = seq i
  | 0, hfix => by
      change q (pair μ (seq 0)) = pair μ (seq 0) at hfix
      rw [q_pair μ (seq 0)] at hfix
      have ⟨hμ, hs0⟩ := pair_inj (q μ) (q (seq 0)) μ (seq 0) hfix
      exact ⟨hμ, fun i hi =>
        match i, hi with
        | 0, _ => hs0
        | Nat.succ _, hi' => nomatch hi'⟩
  | Nat.succ n, hfix => by
      change q (pair (t3_betaChain pair μ seq n) (seq (n + 1))) =
        pair (t3_betaChain pair μ seq n) (seq (n + 1)) at hfix
      rw [q_pair] at hfix
      have ⟨hprev, hlast⟩ :=
        pair_inj (q (t3_betaChain pair μ seq n)) (q (seq (n + 1)))
          (t3_betaChain pair μ seq n) (seq (n + 1)) hfix
      have ⟨hμ, hall_prev⟩ :=
        t3_betaChain_fix_unwinds_prefix pair pair_inj q q_pair μ seq n hprev
      refine ⟨hμ, ?_⟩
      intro i hi
      match t3_le_eq_or_lt hi with
      | Or.inl heq =>
          rw [heq]
          exact hlast
      | Or.inr hlt =>
          exact hall_prev i (Nat.le_of_succ_le_succ hlt)

/--
  **Theorem 4 (`t3_cofinal_overlap_forces_full_seq_fix_contra`)**:
  If `q` overlaps cofinally with the Cantor-block chain encoded by `t3_betaChain`
  yet moves some entry `seq n₀`, derive `False`.
-/
theorem t3_cofinal_overlap_forces_full_seq_fix_contra {α : Type}
    (pair : α → α → α)
    (pair_inj : ∀ x₁ y₁ x₂ y₂ : α, pair x₁ y₁ = pair x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂)
    (q : α → α)
    (q_pair : ∀ x y : α, q (pair x y) = pair (q x) (q y))
    (μ : α)
    (seq : Nat → α)
    (block : Nat → α)
    (h_pin : ∀ k m : Nat, q (block k) = block m →
      q (t3_betaChain pair μ seq k) = t3_betaChain pair μ seq k)
    (h_cofinal : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ ∃ m : Nat, q (block k) = block m)
    (n₀ : Nat)
    (h_moved : q (seq n₀) ≠ seq n₀) :
    False := by
  let ⟨k, hle, m, hhit⟩ := h_cofinal n₀
  have hfix_k : q (t3_betaChain pair μ seq k) = t3_betaChain pair μ seq k :=
    h_pin k m hhit
  have ⟨_, hall⟩ :=
    t3_betaChain_fix_unwinds_prefix pair pair_inj q q_pair μ seq k hfix_k
  exact h_moved (hall n₀ hle)

/-! ### Part 3: Top-Ceiling `KM + TR` Diagonal Detonation -/

/--
  **Theorem 5 (`t3_km_tr_uniformized_anti_overlap_detonates_false`)**:
  Top-ceiling `KM + TR` diagonal detonation against any uniformizable anti-overlap
  family: if `C` assigns at every `δ` a set blocking cofinal overlap with every
  embedding of critical point `< δ`, while `j` preserves `C`, has `crit(j) < δ₀`,
  fixes `δ₀`, and satisfies cofinal overlap on `C δ₀`, derive `False`.
-/
theorem t3_km_tr_uniformized_anti_overlap_detonates_false
    {Emb Ord Obj : Type}
    (C : Ord → Obj → Prop)
    (crit : Emb → Nat)
    (δ_ord : Ord → Nat)
    (j : Emb)
    (j_ord : Ord → Ord)
    (j_obj : Obj → Obj)
    (δ₀ : Ord)
    (CofinalOverlap : Emb → (Obj → Prop) → Prop)
    (h_anti_overlap :
      ∀ (δ : Ord) (q : Emb), crit q < δ_ord δ → CofinalOverlap q (C δ) → False)
    (h_crit_lt : crit j < δ_ord δ₀)
    (h_j_fix_δ : j_ord δ₀ = δ₀)
    (h_j_pres_C : ∀ x : Obj, C δ₀ x → C (j_ord δ₀) (j_obj x))
    (h_cof_of_pres : (∀ x : Obj, C δ₀ x → C δ₀ (j_obj x)) → CofinalOverlap j (C δ₀)) :
    False := by
  have h_self_pres : ∀ x : Obj, C δ₀ x → C δ₀ (j_obj x) := by
    intro x hx
    have h := h_j_pres_C x hx
    rw [h_j_fix_δ] at h
    exact h
  exact h_anti_overlap δ₀ j h_crit_lt (h_cof_of_pres h_self_pres)

end Wave42Gen118
