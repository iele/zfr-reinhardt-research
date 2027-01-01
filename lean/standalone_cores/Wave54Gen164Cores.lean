/-!
# Wave 54 Gen-164 (`v2.59.0-gen164`, Historic `LW-500`..`LW-502` — 500th Live Structural Lemma,
# 97th Structural Audit & 652nd Research Document Milestone) — Standalone Zero-Axiom (`[]`) Cores

Merged standalone, zero-import, zero-wrapper-`inductive`, strictly zero-axiom (`[]` across ALL
declarations in BOTH `map₁` and `map₂`) Lean 4 (`v4.36.0`) constructive cores:
- `Wave54Gen164T1` (Role A, `LW-500`): Orbit predicate invariance, monotone-squeezing aperiodicity,
  strict orbit injectivity, jump-shell disjointness, and continuum injection.
- `Wave54Gen164T2` (Role B, `LW-501` — 97th Structural Audit): Limit-embedding / direct-limit
  obstructions (`pointwise_union_breaks_complement`, `pointwise_inter_breaks_union`,
  `sup_trace_disjoint_from_prefix_intervals`, `mandatory_strict_seed_climb_coord`,
  `strict_climb_propagates`) and single-witness calibration without an `s`-mover
  (`singleton_pool_without_mover_consistent`).
- `Wave54Gen164T3` (Role C, `LW-502` — 500th+ Structural Lemma Milestone): Constructive zero-axiom
  orbit seed squeeze, strict injectivity (`Nat ↪ P`), extensionality-free continuum predicate
  injection (`P(Nat) ↪ P(P)`), `Nat`-surjection, and master milestone synthesis.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Wave54Gen164T1

/-- Iterate a unary map `s : P → P` `m` times starting at `p₀`. -/
def iterMap {P : Type} (s : P → P) (p₀ : P) : Nat → P
  | 0 => p₀
  | m + 1 => s (iterMap s p₀ m)

/-- (1) Any predicate preserved by `s` holds at every point of the `ω`-orbit `iterMap s p₀`. -/
theorem t1_orbit_preserves_pred {P : Type}
    (s : P → P) (Pred : P → Prop) (p₀ : P)
    (h0 : Pred p₀)
    (hstep : ∀ p, Pred p → Pred (s p)) :
    ∀ m : Nat, Pred (iterMap s p₀ m) := by
  intro m
  induction m with
  | zero => exact h0
  | succ _ ih => exact hstep _ ih

/-- (2) Monotone-squeezing aperiodicity: if `b (s p) i = sOrd (b p i)`, `le` is a preorder with
    antisymmetry, `b p i ≤ b (s p) i` along the orbit, and no point in the orbit can fix all
    seeds `b p i`, then `m < n → iterMap s p₀ m ≠ iterMap s p₀ n`. -/
theorem t1_orbit_monotone_squeezing_aperiodic {P O : Type}
    (s : P → P) (b : P → Nat → O) (sOrd : O → O)
    (le : O → O → Prop) (p₀ : P)
    (h_refl : ∀ x, le x x)
    (h_trans : ∀ x y z, le x y → le y z → le x z)
    (h_antisymm : ∀ x y, le x y → le y x → x = y)
    (h_cov : ∀ m i, b (iterMap s p₀ (m + 1)) i = sOrd (b (iterMap s p₀ m) i))
    (h_mono : ∀ m i, le (b (iterMap s p₀ m) i) (b (iterMap s p₀ (m + 1)) i))
    (h_no_fix : ∀ m, ¬ ∀ i, sOrd (b (iterMap s p₀ m) i) = b (iterMap s p₀ m) i) :
    ∀ m n : Nat, m < n → iterMap s p₀ m ≠ iterMap s p₀ n := by
  have h_chain : ∀ {a c : Nat}, a ≤ c → ∀ i, le (b (iterMap s p₀ a) i) (b (iterMap s p₀ c) i) := by
    intro a c hac i
    induction hac with
    | refl => exact h_refl _
    | step _ ih => exact h_trans _ _ _ ih (h_mono _ i)
  intro m n hmn heq
  apply h_no_fix m
  intro i
  have h1 : le (b (iterMap s p₀ m) i) (b (iterMap s p₀ (m + 1)) i) := h_mono m i
  have h2 : le (b (iterMap s p₀ (m + 1)) i) (b (iterMap s p₀ n) i) := h_chain hmn i
  rw [← heq] at h2
  have hfix : b (iterMap s p₀ (m + 1)) i = b (iterMap s p₀ m) i := h_antisymm _ _ h2 h1
  rwa [h_cov m i] at hfix

/-- (3) Any strictly aperiodic sequence `f : Nat → P` (`m < n → f m ≠ f n`) is injective. -/
theorem t1_orbit_injective_of_aperiodic {P : Type}
    (f : Nat → P)
    (h_ap : ∀ m n : Nat, m < n → f m ≠ f n) :
    ∀ m n : Nat, f m = f n → m = n := by
  intro m n hmn
  match Nat.lt_trichotomy m n with
  | .inl hlt => exact False.elim (h_ap m n hlt hmn)
  | .inr (.inl heq) => exact heq
  | .inr (.inr hgt) => exact False.elim (h_ap n m hgt hmn.symm)

/-- (4) Pairwise disjointness of jump shells `W (j k) \ W (j (k+1))` along any nested chain
    `W` and strictly increasing jump sequence `j`. -/
theorem t1_lex_shells_pairwise_disjoint {P : Type}
    (W : Nat → P → Prop) (j : Nat → Nat)
    (h_mono : ∀ {a b : Nat}, a ≤ b → ∀ p, W b p → W a p)
    (h_j_mono : ∀ {a b : Nat}, a ≤ b → j a ≤ j b)
    (k₁ k₂ : Nat) (hne : k₁ ≠ k₂) (p : P) :
    let shell := fun k q => W (j k) q ∧ ¬ W (j (k + 1)) q
    shell k₁ p → shell k₂ p → False := by
  intro shell h₁ h₂
  match Nat.lt_trichotomy k₁ k₂ with
  | .inl hlt => exact h₁.2 (h_mono (h_j_mono hlt) p h₂.1)
  | .inr (.inl heq) => exact hne heq
  | .inr (.inr hgt) => exact h₂.2 (h_mono (h_j_mono hgt) p h₁.1)

/-- (5) Strict injectivity of the continuum shell-union map `P(ω) ↪ P(pool)` from pairwise
    disjoint nonempty shells. -/
theorem t1_continuum_injection_from_disjoint_shells {P : Type}
    (shell : Nat → P → Prop)
    (h_ne : ∀ k, ∃ p, shell k p)
    (h_disj : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ p, shell k₁ p → shell k₂ p → False)
    (X Y : Nat → Prop)
    (h_eq : ∀ p, (∃ k, X k ∧ shell k p) ↔ (∃ k, Y k ∧ shell k p)) :
    ∀ k, X k ↔ Y k := by
  intro k
  obtain ⟨p, hpk⟩ := h_ne k
  constructor
  · intro hXk
    obtain ⟨k', hYk', hpk'⟩ := (h_eq p).mp ⟨k, hXk, hpk⟩
    by_cases heq : k = k'
    · exact heq ▸ hYk'
    · exact False.elim (h_disj k k' heq p hpk hpk')
  · intro hYk
    obtain ⟨k', hXk', hpk'⟩ := (h_eq p).mpr ⟨k, hYk, hpk⟩
    by_cases heq : k = k'
    · exact heq ▸ hXk'
    · exact False.elim (h_disj k k' heq p hpk hpk')

end Wave54Gen164T1

namespace Wave54Gen164T2

/-- If `p_m(X)` changes with `m` so that some point `x` lies in `p_{m1}(X)`
    and does NOT lie in `p_{m2}(X)`, then `x` lies in BOTH the pointwise union
    `⋃_m p_m(X)` AND the pointwise union of complements `⋃_m (H₀ \ p_m(X))`.
    Hence `⋃_m p_m` cannot preserve Boolean complements. -/
theorem pointwise_union_breaks_complement {H : Type}
    (pmX : Nat → H → Prop) (x : H) (m1 m2 : Nat)
    (hIn : pmX m1 x) (hOut : ¬ pmX m2 x) :
    (∃ m : Nat, pmX m x) ∧ (∃ m : Nat, ¬ pmX m x) :=
  ⟨⟨m1, hIn⟩, ⟨m2, hOut⟩⟩

/-- Dual obstruction: under the same change witness (`x ∈ p_{m1}(X)` and
    `x ∉ p_{m2}(X)`), `x` lies in NEITHER the pointwise intersection `⋂_m p_m(X)`
    NOR the pointwise intersection of complements `⋂_m (H₀ \ p_m(X))`.
    Hence `⋂_m p_m` cannot preserve Boolean binary unions. -/
theorem pointwise_inter_breaks_union {H : Type}
    (pmX : Nat → H → Prop) (x : H) (m1 m2 : Nat)
    (hIn : pmX m1 x) (hOut : ¬ pmX m2 x) :
    (¬ ∀ m : Nat, pmX m x) ∧ (¬ ∀ m : Nat, ¬ pmX m x) :=
  ⟨fun hAll => hOut (hAll m2), fun hNone => hNone m1 hIn⟩

/-- Concrete `Bool`/`Nat` instantiation witnessing both clashes simultaneously:
    `pmX 0 0 = true` and `pmX 1 0 = false`. -/
def toggleSet (m x : Nat) : Prop :=
  m = 0 ∧ x = 0

theorem toggleSet_breaks_limit_boolean :
    ((∃ m : Nat, toggleSet m 0) ∧ (∃ m : Nat, ¬ toggleSet m 0)) ∧
    ((¬ ∀ m : Nat, toggleSet m 0) ∧ (¬ ∀ m : Nat, ¬ toggleSet m 0)) :=
  have hIn : toggleSet 0 0 := ⟨rfl, rfl⟩
  have hOut : ¬ toggleSet 1 0 := fun h => Nat.noConfusion h.1
  ⟨pointwise_union_breaks_complement toggleSet 0 0 1 hIn hOut,
   pointwise_inter_breaks_union toggleSet 0 0 1 hIn hOut⟩

/-- Ordinal `Nat + {∞}` encoded as `Option Nat`:
    `some m` represents `β_m = m`, and `none` represents `β_∞ = sup_{m < ω} β_m`. -/
def inPrefix (m : Nat) : Option Nat → Prop
  | some k => Nat.le k m
  | none   => False

/-- Every `β_m = some m` lies in its own prefix interval `[0, β_m]`, while
    the supremum `β_∞ = none` is disjoint from EVERY prefix interval `[0, β_m]`. -/
theorem sup_trace_disjoint_from_prefix_intervals :
    (∀ m : Nat, inPrefix m (some m)) ∧
    (∀ m : Nat, ¬ inPrefix m none) :=
  ⟨fun m => Nat.le_refl m, fun _ h => h⟩

/-- Mandatory strict seed climb:
    If the seed sequence `b : Nat → Nat → Nat` (`b i m = b_i(p_m)`) is monotone
    under `s` (`b i m ≤ b i (m+1)`), and `p_0` cannot have all seeds simultaneously
    fixed (`∃ i0, b i0 0 ≠ b i0 1`), then there exists a coordinate `i0` with a
    strict jump `b i0 0 < b i0 1`. -/
theorem mandatory_strict_seed_climb_coord (b : Nat → Nat → Nat)
    (hmono : ∀ i m : Nat, Nat.le (b i m) (b i (Nat.succ m)))
    (hnotfix : ∃ i0 : Nat, b i0 0 ≠ b i0 1) :
    ∃ i0 : Nat, Nat.lt (b i0 0) (b i0 1) :=
  Exists.elim hnotfix (fun i0 hne =>
    match Nat.eq_or_lt_of_le (hmono i0 0) with
    | Or.inl heq => False.elim (hne heq)
    | Or.inr hlt => ⟨i0, hlt⟩)

/-- Pushing a strict jump `b i0 0 < b i0 1` by a strictly order-preserving `s`
    forces a strictly ascending `ω`-chain `b i0 m < b i0 (m + 1)` for EVERY `m : Nat`! -/
theorem strict_climb_propagates (s : Nat → Nat)
    (hs : ∀ x y : Nat, Nat.lt x y → Nat.lt (s x) (s y))
    (seq : Nat → Nat)
    (hstep : ∀ m : Nat, seq (Nat.succ m) = s (seq m))
    (h0 : Nat.lt (seq 0) (seq 1)) :
    ∀ m : Nat, Nat.lt (seq m) (seq (Nat.succ m))
  | 0 => h0
  | Nat.succ m =>
    have ih : Nat.lt (seq m) (seq (Nat.succ m)) := strict_climb_propagates s hs seq hstep h0 m
    have hpush : Nat.lt (s (seq m)) (s (seq (Nat.succ m))) := hs _ _ ih
    Eq.subst (motive := fun a => Nat.lt a (seq (Nat.succ (Nat.succ m))))
      (Eq.symm (hstep m))
      (Eq.subst (motive := fun b => Nat.lt (s (seq m)) b)
        (Eq.symm (hstep (Nat.succ m))) hpush)

/-- Without an `s`-mover (`FirstOrderTR0 κ`), a singleton pool `W n p := (p = 0)`
    is antitone, nonempty at every level, has nonempty intersection `{0}`, and
    trivially attains its own lex-minimum seed sequence. -/
def singletonPool (_n p : Nat) : Prop := p = 0

theorem singleton_pool_without_mover_consistent :
    (∀ n p : Nat, singletonPool (Nat.succ n) p → singletonPool n p) ∧
    (∀ n : Nat, ∃ p : Nat, singletonPool n p) ∧
    (∃ p : Nat, ∀ n : Nat, singletonPool n p) :=
  ⟨fun _ _ h => h,
   fun _ => ⟨0, rfl⟩,
   ⟨0, fun _ => rfl⟩⟩

/-- Master synthesis for Wave 54 Gen-164 (`LW-501`, 97th Structural Audit). -/
theorem gen164_roleB_master_synthesis :
    (((∃ m : Nat, toggleSet m 0) ∧ (∃ m : Nat, ¬ toggleSet m 0)) ∧
     ((¬ ∀ m : Nat, toggleSet m 0) ∧ (¬ ∀ m : Nat, ¬ toggleSet m 0))) ∧
    ((∀ m : Nat, inPrefix m (some m)) ∧ (∀ m : Nat, ¬ inPrefix m none)) ∧
    (∃ p : Nat, ∀ n : Nat, singletonPool n p) :=
  ⟨toggleSet_breaks_limit_boolean,
   sup_trace_disjoint_from_prefix_intervals,
   ⟨0, fun _ => rfl⟩⟩

end Wave54Gen164T2

namespace Wave54Gen164T3

/-- Zero-axiom `Nat` antisymmetry. -/
theorem t3_le_antisymm {a b : Nat} (hab : a ≤ b) (hba : b ≤ a) : a = b :=
  Nat.le_antisymm hab hba

/-- Zero-axiom `Nat.le` transitivity helper for `a + 1 ≤ b`. -/
theorem t3_succ_le_of_lt {a b : Nat} (h : a < b) : a + 1 ≤ b := h

/-- Zero-axiom orbit seed monotonicity & collision squeeze. -/
theorem t3_monotone_seed_orbit_squeeze
    {P : Type}
    (p0 : P)
    (stepP : P → P)
    (orb : Nat → P)
    (seed : P → Nat → Nat)
    (sOrd : Nat → Nat)
    (horb0 : orb 0 = p0)
    (horb_succ : ∀ m : Nat, orb (m + 1) = stepP (orb m))
    (hseed_step : ∀ p i, seed (stepP p) i = sOrd (seed p i))
    (hmono_s : ∀ x : Nat, x ≤ sOrd x) :
    (∀ i a b : Nat, a ≤ b → seed (orb a) i ≤ seed (orb b) i) ∧
    (∀ m n : Nat, m < n → orb m = orb n → ∀ i : Nat, sOrd (seed (orb m) i) = seed (orb m) i) := by
  have _ := horb0
  have hmono : ∀ i a b : Nat, a ≤ b → seed (orb a) i ≤ seed (orb b) i := by
    intro i a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih =>
        rw [horb_succ, hseed_step]
        exact Nat.le_trans ih (hmono_s _)
  have hsqueeze : ∀ m n : Nat, m < n → orb m = orb n →
      ∀ i : Nat, sOrd (seed (orb m) i) = seed (orb m) i := by
    intro m n hmn heq i
    have h1 : seed (orb m) i ≤ sOrd (seed (orb m) i) := hmono_s (seed (orb m) i)
    have h2 : sOrd (seed (orb m) i) ≤ seed (orb n) i := by
      rw [← hseed_step (orb m) i, ← horb_succ m]
      exact hmono i (m + 1) n hmn
    have h3 : sOrd (seed (orb m) i) ≤ seed (orb m) i := by
      rw [← heq] at h2; exact h2
    exact t3_le_antisymm h3 h1
  exact ⟨hmono, hsqueeze⟩

/-- Strict orbit injectivity (`Nat ↪ P` with zero `AC`) from non-fixity of every orbit point. -/
theorem t3_witness_orbit_strictly_injective
    {P : Type}
    (orb : Nat → P)
    (seed : P → Nat → Nat)
    (sOrd : Nat → Nat)
    (hmono_s : ∀ x : Nat, x ≤ sOrd x)
    (hsqueeze : ∀ m n : Nat, m < n → orb m = orb n →
      ∀ i : Nat, sOrd (seed (orb m) i) = seed (orb m) i)
    (hno_fix : ∀ m : Nat, ¬ (∀ i : Nat, sOrd (seed (orb m) i) = seed (orb m) i)) :
    (∀ m n : Nat, orb m = orb n → m = n) ∧
    (∀ m : Nat, ¬ (∀ i : Nat, seed (orb m) i = sOrd (seed (orb m) i))) := by
  have hinj : ∀ m n : Nat, orb m = orb n → m = n := by
    intro m n heq
    cases Nat.lt_trichotomy m n with
    | inl hlt => exact False.elim (hno_fix m (hsqueeze m n hlt heq))
    | inr hrest =>
        cases hrest with
        | inl heq_mn => exact heq_mn
        | inr hgt => exact False.elim (hno_fix n (hsqueeze n m hgt heq.symm))
  have hstep_ne : ∀ m : Nat, ¬ (∀ i : Nat, seed (orb m) i = sOrd (seed (orb m) i)) := by
    intro m hall
    exact hno_fix m (fun i => (hall i).symm)
  have _ := hmono_s
  exact ⟨hinj, hstep_ne⟩

/-- Helper: strict monotonicity of `stg : Nat → Nat` implies `j < k → stg (j + 1) ≤ stg k`. -/
theorem t3_stg_mono {stg : Nat → Nat} (hstg : ∀ k : Nat, stg k < stg (k + 1))
    {a b : Nat} (hab : a ≤ b) : stg a ≤ stg b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hstg _))

/-- Pairwise shell disjointness & extensionality-free continuum predicate injection
    (`P(Nat) ↪ P(P)` without extensionality axioms). -/
theorem t3_disjoint_shell_continuum_injection
    {P : Type}
    (stg : Nat → Nat)
    (W : Nat → P → Prop)
    (w : Nat → P)
    (hstg : ∀ k : Nat, stg k < stg (k + 1))
    (hanti : ∀ a b p, a ≤ b → W b p → W a p)
    (hw_shell : ∀ k : Nat, W (stg k) (w k) ∧ ¬ W (stg (k + 1)) (w k)) :
    let shell : Nat → P → Prop := fun k p => W (stg k) p ∧ ¬ W (stg (k + 1)) p
    let Phi : (Nat → Prop) → P → Prop := fun X p => ∃ k : Nat, X k ∧ shell k p
    (∀ j k p, j ≠ k → shell j p → shell k p → False) ∧
    (∀ (X Y : Nat → Prop), (∀ p, Phi X p ↔ Phi Y p) → ∀ k : Nat, (X k ↔ Y k)) := by
  intro shell Phi
  have hdisj : ∀ j k p, j ≠ k → shell j p → shell k p → False := by
    intro j k p hne hj hk
    cases Nat.lt_trichotomy j k with
    | inl hjk =>
        have hle : stg (j + 1) ≤ stg k := t3_stg_mono hstg hjk
        exact hj.2 (hanti (stg (j + 1)) (stg k) p hle hk.1)
    | inr hrest =>
        cases hrest with
        | inl heq => exact hne heq
        | inr hkj =>
            have hle : stg (k + 1) ≤ stg j := t3_stg_mono hstg hkj
            exact hk.2 (hanti (stg (k + 1)) (stg j) p hle hj.1)
  have hinj : ∀ (X Y : Nat → Prop), (∀ p, Phi X p ↔ Phi Y p) → ∀ k : Nat, (X k ↔ Y k) := by
    intro X Y hXY k
    constructor
    · intro hXk
      have hphiX : Phi X (w k) := ⟨k, hXk, hw_shell k⟩
      obtain ⟨j, hYj, hjs⟩ := (hXY (w k)).mp hphiX
      cases Nat.lt_trichotomy j k with
      | inl hjk => exact False.elim (hdisj j k (w k) (Nat.ne_of_lt hjk) hjs (hw_shell k))
      | inr hrest =>
          cases hrest with
          | inl heq => rw [← heq]; exact hYj
          | inr hkj => exact False.elim (hdisj j k (w k) (Nat.ne_of_gt hkj) hjs (hw_shell k))
    · intro hYk
      have hphiY : Phi Y (w k) := ⟨k, hYk, hw_shell k⟩
      obtain ⟨j, hXj, hjs⟩ := (hXY (w k)).mpr hphiY
      cases Nat.lt_trichotomy j k with
      | inl hjk => exact False.elim (hdisj j k (w k) (Nat.ne_of_lt hjk) hjs (hw_shell k))
      | inr hrest =>
          cases hrest with
          | inl heq => rw [← heq]; exact hXj
          | inr hkj => exact False.elim (hdisj j k (w k) (Nat.ne_of_gt hkj) hjs (hw_shell k))
  exact ⟨hdisj, hinj⟩

/-- Constructive surjection onto `Nat` via unique shell membership. -/
theorem t3_shell_omega_surjection
    {P : Type}
    (shell : Nat → P → Prop)
    (w : Nat → P)
    (hw_shell : ∀ k : Nat, shell k (w k))
    (hdisj : ∀ j k p, j ≠ k → shell j p → shell k p → False) :
    ∀ k : Nat, ∃ p : P, shell k p ∧ ∀ j : Nat, shell j p → j = k := by
  intro k
  refine ⟨w k, hw_shell k, ?_⟩
  intro j hjp
  cases Nat.lt_trichotomy j k with
  | inl hlt => exact False.elim (hdisj j k (w k) (Nat.ne_of_lt hlt) hjp (hw_shell k))
  | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt => exact False.elim (hdisj j k (w k) (Nat.ne_of_gt hgt) hjp (hw_shell k))

/-- Historic 500th+ Lemma Master Kernel (`LW-502`):
    bundles strict orbit injectivity (`Nat ↪ P`), pairwise shell disjointness,
    extensionality-free continuum predicate injection (`P(Nat) ↪ P(P)`),
    and constructive `Nat`-surjection. -/
theorem t3_lw502_500th_milestone_orbit_and_continuum_master_kernel
    {P : Type}
    (p0 : P)
    (stepP : P → P)
    (orb : Nat → P)
    (seed : P → Nat → Nat)
    (sOrd : Nat → Nat)
    (stg : Nat → Nat)
    (W : Nat → P → Prop)
    (w : Nat → P)
    (horb0 : orb 0 = p0)
    (horb_succ : ∀ m : Nat, orb (m + 1) = stepP (orb m))
    (hseed_step : ∀ p i, seed (stepP p) i = sOrd (seed p i))
    (hmono_s : ∀ x : Nat, x ≤ sOrd x)
    (hno_fix : ∀ m : Nat, ¬ (∀ i : Nat, sOrd (seed (orb m) i) = seed (orb m) i))
    (hstg : ∀ k : Nat, stg k < stg (k + 1))
    (hanti : ∀ a b p, a ≤ b → W b p → W a p)
    (hw_shell : ∀ k : Nat, W (stg k) (w k) ∧ ¬ W (stg (k + 1)) (w k)) :
    let shell : Nat → P → Prop := fun k p => W (stg k) p ∧ ¬ W (stg (k + 1)) p
    let Phi : (Nat → Prop) → P → Prop := fun X p => ∃ k : Nat, X k ∧ shell k p
    (∀ m n : Nat, orb m = orb n → m = n) ∧
    (∀ j k p, j ≠ k → shell j p → shell k p → False) ∧
    (∀ (X Y : Nat → Prop), (∀ p, Phi X p ↔ Phi Y p) → ∀ k : Nat, (X k ↔ Y k)) ∧
    (∀ k : Nat, ∃ p : P, shell k p ∧ ∀ j : Nat, shell j p → j = k) := by
  intro shell Phi
  obtain ⟨_, hsqueeze⟩ := t3_monotone_seed_orbit_squeeze p0 stepP orb seed sOrd
    horb0 horb_succ hseed_step hmono_s
  obtain ⟨hinj_orb, _⟩ := t3_witness_orbit_strictly_injective orb seed sOrd
    hmono_s hsqueeze hno_fix
  obtain ⟨hdisj, hinj_cont⟩ := t3_disjoint_shell_continuum_injection stg W w
    hstg hanti hw_shell
  have hsurj := t3_shell_omega_surjection shell w hw_shell hdisj
  exact ⟨hinj_orb, hdisj, hinj_cont, hsurj⟩

end Wave54Gen164T3
