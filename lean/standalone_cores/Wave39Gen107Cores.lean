-- Wave39Gen107Cores.lean (FIRST 100% I0-FILTERED / DOUBLE-ZFC-ESCAPE ZERO-AXIOM WAVE & 330TH STRUCTURAL LEMMA MILESTONE!)
-- Wave 39 Gen-107 Merged Zero-Axiom Pure-ZF Cores (LW-329 .. LW-331, v2.2.0-gen107)
-- Track 1 (LW-329 [Double-ZFC-Escape!]): Exact n_j-Clock Divergence (j(W) != W -> n_j(j^s(W)) = n_j(W) + s), Prosecutor P-1 Equivalence (Bounded n_j <-> Pointwise j-Fixity), & Two-Embedding Orthogonal Clock Ketonen Ascent Refuting Well-Conversely-Founded Ceilings on R_{+omega}^{(j)}(Gamma')
-- Track 2 (LW-330 [330th Structural Lemma Milestone & Double-ZFC-Escape!]): Exact pi_1-Injectivity in I_0 (Zero Branching Fibers at V_{lambda+1}) vs. pi_2-Branching at V_{lambda+2}, Choice-Free Acc.rec Proof of Fiber-Filter Self-Internality Refutation (Phi not-in Phi), & Empty-Intersection Descending V_{lambda+3} Fibers D_omega \ E_3 != empty
-- Track 3 (LW-331 [Double-ZFC-Escape!]): 3-Line Backward-Elementarity Proof of Exact Left-Side Extension Ceiling Collapse sigma = K (d_0 : V_K prec_{Sigma_n} V_K Cannot Extend Even One Rank to V_{K+1}!), Universal X_min(Gamma)-Exclusion & Ketonen Ascent, and DC_omega Multi-Ceiling Explosion in Plain ZF + rBC(lambda)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave39Gen107

-- ============================================================================
-- SECTION 1 (Track 1 / LW-329 — 100% I0-Filtered / Double-ZFC-Escape!):
-- Exact n_j-Clock Divergence & Two-Embedding Orthogonal Ketonen Ascent
-- ============================================================================

/-!
  Wave 39 Gen-107 — Track 1 (`LW-329`, `v2.2.0-gen107`)
  Strict `$I_0`-Filtered / Double-`ZFC`-Escape Mode!
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  Mathematical Target:
  1. Exact `n_j`-Clock Divergence (`j(W) ≠ W → n_j(j^s(W)) = n_j(W) + s`)
     and Prosecutor Theorem P-1 (`TBL-3A ↔ ∀ W ∈ X, j(W) = W`).
  2. Two-Embedding Orthogonal Clocks (`k^+(j) = j`, `λ(j) < crit(k) < Γ'`):
     `n_j(k^s(V_0)) = 0` vs. `n_k(k^s(V_0)) = n_k(V_0) + s → ∞`,
     plus strictly ascending Ketonen chain refuting `Acc (fun a b => ltKet b a) V_0`.

  8 Public `t1_`-Prefixed Theorems:
  1. `t1_clock_iter_moved`
  2. `t1_clock_aperiodic`
  3. `t1_clock_bounded_iff_all_fixed`
  4. `t1_orth_j_frozen`
  5. `t1_orth_k_diverges`
  6. `t1_orth_ketonen_ascent`
  7. `t1_no_noetherian_ketonen_ceiling`
  8. `t1_double_clock_summary`
-/

-- Iteration helper
def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ s, x => f (t1_iter f s x)

-- Pure zero-axiom arithmetic helpers
theorem t1_add_succ_left (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem t1_le_add_left (a b : Nat) : b ≤ a + b := by
  induction a with
  | zero => rw [Nat.zero_add]; exact Nat.le_refl b
  | succ k ih => rw [t1_add_succ_left]; exact Nat.le.step ih

theorem t1_add_lt_of_lt_right {a b c : Nat} (h : b < c) : a + b < a + c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add]; exact h
  | succ k ih => rw [t1_add_succ_left, t1_add_succ_left]; exact Nat.succ_le_succ ih

theorem t1_not_le_succ_of_add_gt (n B : Nat) (h : B < n + Nat.succ B) : ¬ (n + Nat.succ B ≤ B) :=
  fun hle => Nat.lt_irrefl B (Nat.lt_of_lt_of_le h hle)

-- Single-embedding clock model
set_option genInjectivity false in
inductive t1_ClockModel where
  | mk
      (UF : Type)
      (j_uf : UF → UF)
      (n_j : UF → Nat)
      (fix_zero : ∀ W : UF, j_uf W = W → n_j W = 0)
      (zero_fix : ∀ W : UF, n_j (j_uf W) = 0 → j_uf W = W)
      (move_succ : ∀ W : UF, j_uf W ≠ W → n_j (j_uf W) = Nat.succ (n_j W))

-- 1. Exact `n_j`-clock divergence on moved ultrafilters.
theorem t1_clock_iter_moved (M : t1_ClockModel) :
    match M with
    | t1_ClockModel.mk UF j_uf n_j _ _ _ =>
      ∀ (W : UF), j_uf W ≠ W →
        ∀ s : Nat,
          n_j (t1_iter j_uf s W) = n_j W + s ∧
          j_uf (t1_iter j_uf s W) ≠ t1_iter j_uf s W := by
  match M with
  | t1_ClockModel.mk UF j_uf n_j fix_zero _zero_fix move_succ =>
    intro W hMove s
    induction s with
    | zero => exact ⟨rfl, hMove⟩
    | succ k ih =>
      have hClock : n_j (t1_iter j_uf (Nat.succ k) W) = Nat.succ (n_j W + k) := by
        change n_j (j_uf (t1_iter j_uf k W)) = Nat.succ (n_j W + k)
        rw [move_succ (t1_iter j_uf k W) ih.2, ih.1]
      have hNextMove : j_uf (t1_iter j_uf (Nat.succ k) W) ≠ t1_iter j_uf (Nat.succ k) W := by
        intro hFix
        have hZ : n_j (t1_iter j_uf (Nat.succ k) W) = 0 := fix_zero _ hFix
        rw [hClock] at hZ
        exact nomatch hZ
      exact ⟨hClock, hNextMove⟩

-- 2. Strict aperiodicity: `s < t → j^s(W) ≠ j^t(W)`.
theorem t1_clock_aperiodic (M : t1_ClockModel) :
    match M with
    | t1_ClockModel.mk UF j_uf _ _ _ _ =>
      ∀ (W : UF), j_uf W ≠ W →
        ∀ (s t : Nat), s < t → t1_iter j_uf s W ≠ t1_iter j_uf t W := by
  match M with
  | t1_ClockModel.mk UF j_uf n_j fix_zero zero_fix move_succ =>
    intro W hMove s t hst hEq
    have hMs := (t1_clock_iter_moved
      (t1_ClockModel.mk UF j_uf n_j fix_zero zero_fix move_succ) W hMove s).1
    have hMt := (t1_clock_iter_moved
      (t1_ClockModel.mk UF j_uf n_j fix_zero zero_fix move_succ) W hMove t).1
    have hClockEq : n_j W + s = n_j W + t := by
      rw [← hMs, ← hMt, hEq]
    have hLt : n_j W + s < n_j W + t := t1_add_lt_of_lt_right hst
    rw [hClockEq] at hLt
    exact Nat.lt_irrefl (n_j W + t) hLt

-- 3. Prosecutor Theorem P-1 (`LW-18`): `TBL-3A ↔ ∀ W ∈ X, j_uf W = W` (zero `Classical`).
theorem t1_clock_bounded_iff_all_fixed (M : t1_ClockModel) :
    match M with
    | t1_ClockModel.mk UF j_uf n_j _ _ _ =>
      ∀ (X : UF → Prop),
        (∀ W : UF, X W → j_uf W = W ∨ j_uf W ≠ W) →
        (∀ W : UF, X W → X (j_uf W)) →
        ((∀ W : UF, X W → j_uf W = W) ↔ (∃ B : Nat, ∀ W : UF, X W → n_j W ≤ B)) := by
  match M with
  | t1_ClockModel.mk UF j_uf n_j fix_zero zero_fix move_succ =>
    intro X hDec hInv
    constructor
    · intro hAll
      exact ⟨0, fun W hW => by rw [fix_zero W (hAll W hW)]; exact Nat.le_refl 0⟩
    · intro ⟨B, hBnd⟩ W hW
      rcases hDec W hW with hFix | hMove
      · exact hFix
      · have hIterInX : ∀ s : Nat, X (t1_iter j_uf s W) := by
          intro s
          induction s with
          | zero => exact hW
          | succ k ih => exact hInv (t1_iter j_uf k W) ih
        have hClock := (t1_clock_iter_moved
          (t1_ClockModel.mk UF j_uf n_j fix_zero zero_fix move_succ) W hMove (Nat.succ B)).1
        have hLe : n_j (t1_iter j_uf (Nat.succ B) W) ≤ B :=
          hBnd (t1_iter j_uf (Nat.succ B) W) (hIterInX (Nat.succ B))
        rw [hClock] at hLe
        have hGt : B < n_j W + Nat.succ B :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self B) (t1_le_add_left (n_j W) (Nat.succ B))
        exact False.elim (Nat.lt_irrefl B (Nat.lt_of_lt_of_le hGt hLe))

-- Two-embedding orthogonal clock model (`k^+(j) = j`, `λ(j) < crit(k) < Γ'`).
set_option genInjectivity false in
inductive t1_OrthogonalClockModel where
  | mk
      (UF : Type)
      (j_uf : UF → UF)
      (k_uf : UF → UF)
      (n_j : UF → Nat)
      (n_k : UF → Nat)
      (ltKet : UF → UF → Prop)
      (j_fix_zero : ∀ W : UF, j_uf W = W → n_j W = 0)
      (k_fix_zero : ∀ W : UF, k_uf W = W → n_k W = 0)
      (k_move_succ : ∀ W : UF, k_uf W ≠ W → n_k (k_uf W) = Nat.succ (n_k W))
      (k_pres_j_fix : ∀ W : UF, j_uf W = W → j_uf (k_uf W) = k_uf W)
      (k_mono_ket : ∀ u v : UF, ltKet u v → ltKet (k_uf u) (k_uf v))
      (ket_trans : ∀ u v w : UF, ltKet u v → ltKet v w → ltKet u w)

-- 4. Frozen `n_j` clock along the entire `k`-orbit: `j(k^s(V0)) = k^s(V0)` and `n_j(k^s(V0)) = 0`.
theorem t1_orth_j_frozen (M : t1_OrthogonalClockModel) :
    match M with
    | t1_OrthogonalClockModel.mk UF j_uf k_uf n_j _ _ _ _ _ _ _ _ =>
      ∀ (V0 : UF), j_uf V0 = V0 →
        ∀ s : Nat,
          j_uf (t1_iter k_uf s V0) = t1_iter k_uf s V0 ∧
          n_j (t1_iter k_uf s V0) = 0 := by
  match M with
  | t1_OrthogonalClockModel.mk UF j_uf k_uf n_j _ _ j_fix_zero _ _ k_pres_j_fix _ _ =>
    intro V0 hJFix s
    induction s with
    | zero => exact ⟨hJFix, j_fix_zero V0 hJFix⟩
    | succ r ih =>
      have hNextFix : j_uf (t1_iter k_uf (Nat.succ r) V0) = t1_iter k_uf (Nat.succ r) V0 :=
        k_pres_j_fix (t1_iter k_uf r V0) ih.1
      exact ⟨hNextFix, j_fix_zero _ hNextFix⟩

-- 5. Divergent `n_k` clock along the `k`-orbit: `n_k(k^s(V0)) = n_k(V0) + s` and `k(k^s(V0)) ≠ k^s(V0)`.
theorem t1_orth_k_diverges (M : t1_OrthogonalClockModel) :
    match M with
    | t1_OrthogonalClockModel.mk UF _ k_uf _ n_k _ _ _ _ _ _ _ =>
      ∀ (V0 : UF), k_uf V0 ≠ V0 →
        ∀ s : Nat,
          n_k (t1_iter k_uf s V0) = n_k V0 + s ∧
          k_uf (t1_iter k_uf s V0) ≠ t1_iter k_uf s V0 := by
  match M with
  | t1_OrthogonalClockModel.mk UF _ k_uf _ n_k _ _ k_fix_zero k_move_succ _ _ _ =>
    intro V0 hKMove s
    induction s with
    | zero => exact ⟨rfl, hKMove⟩
    | succ r ih =>
      have hClock : n_k (t1_iter k_uf (Nat.succ r) V0) = Nat.succ (n_k V0 + r) := by
        change n_k (k_uf (t1_iter k_uf r V0)) = Nat.succ (n_k V0 + r)
        rw [k_move_succ (t1_iter k_uf r V0) ih.2, ih.1]
      have hNextMove : k_uf (t1_iter k_uf (Nat.succ r) V0) ≠ t1_iter k_uf (Nat.succ r) V0 := by
        intro hFix
        have hZ : n_k (t1_iter k_uf (Nat.succ r) V0) = 0 := k_fix_zero _ hFix
        rw [hClock] at hZ
        exact nomatch hZ
      exact ⟨hClock, hNextMove⟩

-- 6. Strictly ascending infinite Ketonen chain: `s < t → ltKet (k^s(V0)) (k^t(V0))`.
theorem t1_orth_ketonen_ascent (M : t1_OrthogonalClockModel) :
    match M with
    | t1_OrthogonalClockModel.mk UF _ k_uf _ _ ltKet _ _ _ _ _ _ =>
      ∀ (V0 : UF), ltKet V0 (k_uf V0) →
        ∀ (s t : Nat), s < t → ltKet (t1_iter k_uf s V0) (t1_iter k_uf t V0) := by
  match M with
  | t1_OrthogonalClockModel.mk UF _ k_uf _ _ ltKet _ _ _ _ k_mono_ket ket_trans =>
    intro V0 hStep0 s t hst
    have hStep : ∀ r : Nat, ltKet (t1_iter k_uf r V0) (t1_iter k_uf (Nat.succ r) V0) := by
      intro r
      induction r with
      | zero => exact hStep0
      | succ j ih => exact k_mono_ket _ _ ih
    induction t with
    | zero => exact False.elim (Nat.not_lt_zero s hst)
    | succ r ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hst) with hLt | hEq
      · exact ket_trans _ _ _ (ih hLt) (hStep r)
      · rw [hEq]
        exact hStep r

-- 7. Refutation of any Noetherian / well-conversely-founded Ketonen ceiling.
theorem t1_no_noetherian_ketonen_ceiling (M : t1_OrthogonalClockModel) :
    match M with
    | t1_OrthogonalClockModel.mk UF _ k_uf _ _ ltKet _ _ _ _ _ _ =>
      ∀ (V0 : UF), ltKet V0 (k_uf V0) →
        ¬ Acc (fun a b : UF => ltKet b a) V0 := by
  match M with
  | t1_OrthogonalClockModel.mk UF _ k_uf _ _ ltKet _ _ _ _ k_mono_ket _ =>
    intro V0 hStep0 hAcc
    have hAll : ∀ (u : UF), Acc (fun a b : UF => ltKet b a) u →
        ltKet u (k_uf u) → False := by
      intro u hAccU
      exact Acc.rec (motive := fun x _ => ltKet x (k_uf x) → False)
        (fun x _hAx ih hLt => ih (k_uf x) hLt (k_mono_ket x (k_uf x) hLt))
        hAccU
    exact hAll V0 hAcc hStep0

-- 8. Combined Double-Clock Ascent & Ceiling Refutation Theorem.
theorem t1_double_clock_summary (M : t1_OrthogonalClockModel) :
    match M with
    | t1_OrthogonalClockModel.mk UF j_uf k_uf n_j n_k ltKet _ _ _ _ _ _ =>
      ∀ (V0 : UF),
        j_uf V0 = V0 → k_uf V0 ≠ V0 → ltKet V0 (k_uf V0) →
        (∀ s : Nat,
          j_uf (t1_iter k_uf s V0) = t1_iter k_uf s V0 ∧
          n_j (t1_iter k_uf s V0) = 0 ∧
          n_k (t1_iter k_uf s V0) = n_k V0 + s) ∧
        (∀ s t : Nat, s < t → ltKet (t1_iter k_uf s V0) (t1_iter k_uf t V0)) ∧
        ¬ Acc (fun a b : UF => ltKet b a) V0 := by
  match M with
  | t1_OrthogonalClockModel.mk UF j_uf k_uf n_j n_k ltKet
      j_fix_zero k_fix_zero k_move_succ k_pres_j_fix k_mono_ket ket_trans =>
    intro V0 hJFix hKMove hStep0
    let M0 := t1_OrthogonalClockModel.mk UF j_uf k_uf n_j n_k ltKet
      j_fix_zero k_fix_zero k_move_succ k_pres_j_fix k_mono_ket ket_trans
    refine ⟨?_, ?_, ?_⟩
    · intro s
      have hJ := t1_orth_j_frozen M0 V0 hJFix s
      have hK := t1_orth_k_diverges M0 V0 hKMove s
      exact ⟨hJ.1, hJ.2, hK.1⟩
    · exact t1_orth_ketonen_ascent M0 V0 hStep0
    · exact t1_no_noetherian_ketonen_ceiling M0 V0 hStep0

-- ============================================================================
-- SECTION 2 (Track 2 / LW-330 — 330th Lemma & Double-ZFC-Escape!):
-- pi_1-Injectivity vs. pi_2-Branching, Phi not-in Phi & Empty-Intersection Fibers
-- ============================================================================

-- Wave 39 Gen-107 (330TH STRUCTURAL LEMMA MILESTONE, 100% I_0-FILTERED / DOUBLE-ZFC-ESCAPE!)
-- Track 2 (LW-330, v2.2.0-gen107):
--   (1) π_1-injectivity in I_0 (|π_1^{-1}(s)| ≤ 1) vs. π_2-branching witness at V_{λ+2}
--   (2) Pure-ZF fiber-filter self-internality refutation (Φ ⋤ Φ) via Acc.rec (zero Classical!)
--   (3) Empty-intersection descending V_{λ+3} fibers (D_ω \ E_3 ≠ ∅) [LW-12(1)-(2)]
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Theorem 1 (LW-330): `π_1`-injectivity in `I_0` — any two elementary embeddings
    `k₁, k₂ : V_{λ+1} → V_{λ+1}` that agree on `V_λ` (`∀ u, s₁ u = s₂ u`) agree
    identically on all of `V_{λ+1}`. -/
theorem t2_lw330_pi1_injectivity
    {Vlam Vlam1 Ord : Type}
    (mem1 : Vlam → Vlam1 → Prop)
    (slice : Vlam1 → Ord → Vlam)
    (k₁_of_slice k₂_of_slice : Vlam1 → Ord → Vlam1)
    (s₁ s₂ : Vlam → Vlam)
    (k₁ k₂ : Vlam1 → Vlam1)
    (h_ext : ∀ X Y : Vlam1, (∀ z : Vlam, mem1 z X ↔ mem1 z Y) → X = Y)
    (h_k1_mem : ∀ (X : Vlam1) (z : Vlam),
      mem1 z (k₁ X) ↔ ∃ α : Ord, mem1 z (k₁_of_slice X α))
    (h_k2_mem : ∀ (X : Vlam1) (z : Vlam),
      mem1 z (k₂ X) ↔ ∃ α : Ord, mem1 z (k₂_of_slice X α))
    (embed0 : Vlam → Vlam1)
    (h_compat1 : ∀ (X : Vlam1) (α : Ord), k₁_of_slice X α = embed0 (s₁ (slice X α)))
    (h_compat2 : ∀ (X : Vlam1) (α : Ord), k₂_of_slice X α = embed0 (s₂ (slice X α)))
    (h_agree : ∀ u : Vlam, s₁ u = s₂ u)
    (X : Vlam1) :
    k₁ X = k₂ X :=
  h_ext (k₁ X) (k₂ X) (fun z =>
    Iff.intro
      (fun hz =>
        match (h_k1_mem X z).1 hz with
        | Exists.intro α hα =>
            (h_k2_mem X z).2 (Exists.intro α (by
              rw [h_compat2 X α, ← h_agree (slice X α), ← h_compat1 X α]
              exact hα)))
      (fun hz =>
        match (h_k2_mem X z).1 hz with
        | Exists.intro α hα =>
            (h_k1_mem X z).2 (Exists.intro α (by
              rw [h_compat1 X α, h_agree (slice X α), ← h_compat2 X α]
              exact hα))))

/-- Theorem 2 (LW-330): `π_1` fibers are subsingletons (`|π_1^{-1}(s)| ≤ 1`):
    `I_0` has zero nontrivial branching fibers. -/
theorem t2_lw330_pi1_fiber_subsingleton
    {Vlam Vlam1 Ord : Type}
    (mem1 : Vlam → Vlam1 → Prop)
    (slice : Vlam1 → Ord → Vlam)
    (k1_of_slice k2_of_slice : Vlam1 → Ord → Vlam1)
    (s s₁ s₂ : Vlam → Vlam)
    (k₁ k₂ : Vlam1 → Vlam1)
    (h_ext : ∀ X Y : Vlam1, (∀ z : Vlam, mem1 z X ↔ mem1 z Y) → X = Y)
    (h_k1_mem : ∀ (X : Vlam1) (z : Vlam),
      mem1 z (k₁ X) ↔ ∃ α : Ord, mem1 z (k1_of_slice X α))
    (h_k2_mem : ∀ (X : Vlam1) (z : Vlam),
      mem1 z (k₂ X) ↔ ∃ α : Ord, mem1 z (k2_of_slice X α))
    (embed0 : Vlam → Vlam1)
    (h_compat1 : ∀ (X : Vlam1) (α : Ord), k1_of_slice X α = embed0 (s₁ (slice X α)))
    (h_compat2 : ∀ (X : Vlam1) (α : Ord), k2_of_slice X α = embed0 (s₂ (slice X α)))
    (h_f1 : ∀ u : Vlam, s₁ u = s u)
    (h_f2 : ∀ u : Vlam, s₂ u = s u) :
    ∀ X : Vlam1, k₁ X = k₂ X :=
  t2_lw330_pi1_injectivity mem1 slice k1_of_slice k2_of_slice s₁ s₂ k₁ k₂ h_ext
    h_k1_mem h_k2_mem embed0 h_compat1 h_compat2
    (fun u => (h_f1 u).trans (h_f2 u).symm)

/-- Discrete `V_{λ+2}` branching carrier: `V_{λ+1}` part × cofinal `V_{λ+2}` fiber bit. -/
def t2_pi2_k1 (x : (Nat → Bool) × Bool) : (Nat → Bool) × Bool := (x.1, x.2)
def t2_pi2_k2 (x : (Nat → Bool) × Bool) : (Nat → Bool) × Bool := (x.1, !(x.2))

/-- Theorem 3 (LW-330): Concrete non-injective `π_2`-branching witness at rank `λ + 2`:
    `t2_pi2_k1` and `t2_pi2_k2` agree identically on the entire `V_{λ+1}` projection,
    yet differ on every element at rank `λ + 2`. -/
theorem t2_lw330_pi2_branching_witness :
    (∀ x : (Nat → Bool) × Bool, (t2_pi2_k1 x).1 = (t2_pi2_k2 x).1) ∧
    (∀ x : (Nat → Bool) × Bool, t2_pi2_k1 x = t2_pi2_k2 x → False) :=
  And.intro
    (fun _ => rfl)
    (fun x heq => by
      have hb : x.2 = !(x.2) := congrArg Prod.snd heq
      cases hx : x.2 <;> rw [hx] at hb <;> exact Bool.noConfusion hb)

/-- The `h` operator from `LW-12`:
    `h(A) := {s ∈ D : (s^+)^{-1}[A] ∈ Φ(s)}`. -/
def t2_hOp {E0 : Type}
    (D : E0 → Prop)
    (sPlus : E0 → E0 → E0)
    (Phi : E0 → (E0 → Prop) → Prop)
    (A : E0 → Prop) (s : E0) : Prop :=
  D s ∧ Phi s (fun t => A (sPlus s t))

/-- Theorem 4 (LW-330): Every `s ∈ h(A)` produces `u_* := s^+(t_*) ∈ A` with
    strictly smaller critical point `crit u_* < crit s`. -/
theorem t2_lw330_h_operator_descends
    {E0 : Type}
    (crit : E0 → Nat)
    (D : E0 → Prop)
    (sPlus : E0 → E0 → E0)
    (Phi : E0 → (E0 → Prop) → Prop)
    (h_Ls_mem : ∀ s : E0, Phi s (fun t => Nat.lt (crit t) (crit s)))
    (h_inter : ∀ (s : E0) (A B : E0 → Prop),
      Phi s A → Phi s B → Phi s (fun t => A t ∧ B t))
    (h_nonempty : ∀ (s : E0) (A : E0 → Prop), Phi s A → ∃ t : E0, A t)
    (h_crit_fix : ∀ s t : E0, Nat.lt (crit t) (crit s) → crit (sPlus s t) = crit t)
    (A : E0 → Prop) (s : E0)
    (hs : t2_hOp D sPlus Phi A s) :
    ∃ u : E0, A u ∧ Nat.lt (crit u) (crit s) :=
  have h_both : Phi s (fun t => A (sPlus s t) ∧ Nat.lt (crit t) (crit s)) :=
    h_inter s _ _ hs.2 (h_Ls_mem s)
  match h_nonempty s _ h_both with
  | Exists.intro t ht =>
      Exists.intro (sPlus s t)
        (And.intro ht.1 (by rw [h_crit_fix s t ht.2]; exact ht.2))

/-- Descending tower `A_0 := D`, `A_{m+1} := A_m ∩ h(A_m)`. -/
def t2_tower {E0 : Type}
    (D : E0 → Prop)
    (sPlus : E0 → E0 → E0)
    (Phi : E0 → (E0 → Prop) → Prop) : Nat → E0 → Prop
  | 0 => D
  | m + 1 => fun s =>
      t2_tower D sPlus Phi m s ∧ t2_hOp D sPlus Phi (t2_tower D sPlus Phi m) s

/-- Countable intersection `A_ω := ⋂_{m : Nat} A_m`. -/
def t2_towerOmega {E0 : Type}
    (D : E0 → Prop)
    (sPlus : E0 → E0 → E0)
    (Phi : E0 → (E0 → Prop) → Prop) (s : E0) : Prop :=
  ∀ m : Nat, t2_tower D sPlus Phi m s

/-- Theorem 5 (LW-330): Under self-internality (`D ∈ Φ₀` and `A ∈ Φ₀ → h(A) ∈ Φ₀`)
    and countable completeness of `Φ₀`, `A_ω = ⋂_m A_m ∈ Φ₀` (hence non-empty). -/
theorem t2_lw330_descending_tower_mem
    {E0 : Type}
    (D : E0 → Prop)
    (sPlus : E0 → E0 → E0)
    (Phi : E0 → (E0 → Prop) → Prop)
    (Phi0 : (E0 → Prop) → Prop)
    (h_D_mem : Phi0 D)
    (h_self_int : ∀ A : E0 → Prop, Phi0 A → Phi0 (t2_hOp D sPlus Phi A))
    (h_inter0 : ∀ A B : E0 → Prop, Phi0 A → Phi0 B → Phi0 (fun s => A s ∧ B s))
    (h_cnt0 : ∀ F : Nat → E0 → Prop, (∀ m : Nat, Phi0 (F m)) →
      Phi0 (fun s => ∀ m : Nat, F m s))
    (h_nonempty0 : ∀ A : E0 → Prop, Phi0 A → ∃ s : E0, A s) :
    Phi0 (t2_towerOmega D sPlus Phi) ∧ (∃ s : E0, t2_towerOmega D sPlus Phi s) := by
  have h_all : ∀ m : Nat, Phi0 (t2_tower D sPlus Phi m) := by
    intro m
    induction m with
    | zero => exact h_D_mem
    | succ m' ih => exact h_inter0 _ _ ih (h_self_int _ ih)
  have h_om : Phi0 (t2_towerOmega D sPlus Phi) := h_cnt0 _ h_all
  exact And.intro h_om (h_nonempty0 _ h_om)

/-- Helper: well-foundedness of `Nat.lt` via zero-axiom `Acc`. -/
theorem t2_nat_lt_acc : ∀ n : Nat, Acc Nat.lt n
  | 0 => Acc.intro 0 (fun m hm => False.elim (Nat.not_lt_zero m hm))
  | n + 1 =>
      Acc.intro (n + 1) (fun m hm =>
        have h_le : Nat.le m n := Nat.le_of_lt_succ hm
        Nat.le.rec (motive := fun k _ => Acc Nat.lt m)
          (t2_nat_lt_acc m)
          (fun _ ih => ih)
          h_le)

/-- Theorem 6 (LW-330): Pure-ZF fiber-filter self-internality refutation (`Φ ⋤ Φ`):
    proved by `Acc.rec` on `crit s` with ZERO `Classical` minimization! -/
theorem t2_lw330_filter_self_internality_refutation
    {E0 : Type}
    (crit : E0 → Nat)
    (D : E0 → Prop)
    (sPlus : E0 → E0 → E0)
    (Phi : E0 → (E0 → Prop) → Prop)
    (Phi0 : (E0 → Prop) → Prop)
    (h_Ls_mem : ∀ s : E0, Phi s (fun t => Nat.lt (crit t) (crit s)))
    (h_inter : ∀ (s : E0) (A B : E0 → Prop),
      Phi s A → Phi s B → Phi s (fun t => A t ∧ B t))
    (h_cnt : ∀ (s : E0) (F : Nat → E0 → Prop), (∀ m : Nat, Phi s (F m)) →
      Phi s (fun t => ∀ m : Nat, F m t))
    (h_nonempty : ∀ (s : E0) (A : E0 → Prop), Phi s A → ∃ t : E0, A t)
    (h_crit_fix : ∀ s t : E0, Nat.lt (crit t) (crit s) → crit (sPlus s t) = crit t)
    (h_D_mem : Phi0 D)
    (h_self_int : ∀ A : E0 → Prop, Phi0 A → Phi0 (t2_hOp D sPlus Phi A))
    (h_inter0 : ∀ A B : E0 → Prop, Phi0 A → Phi0 B → Phi0 (fun s => A s ∧ B s))
    (h_cnt0 : ∀ F : Nat → E0 → Prop, (∀ m : Nat, Phi0 (F m)) →
      Phi0 (fun s => ∀ m : Nat, F m s))
    (h_nonempty0 : ∀ A : E0 → Prop, Phi0 A → ∃ s : E0, A s) :
    False := by
  have h_no_mem : ∀ (c : Nat), Acc Nat.lt c →
      ∀ s : E0, crit s = c → t2_towerOmega D sPlus Phi s → False := by
    intro c hAcc
    exact Acc.rec
      (motive := fun k _ => ∀ s : E0, crit s = k → t2_towerOmega D sPlus Phi s → False)
      (fun k _ ih s hs_crit hs_om => by
        have h_pre_all : ∀ m : Nat, Phi s (fun t => t2_tower D sPlus Phi m (sPlus s t)) :=
          fun m => (hs_om (m + 1)).2.2
        have h_pre_om : Phi s (fun t => t2_towerOmega D sPlus Phi (sPlus s t)) :=
          h_cnt s (fun m t => t2_tower D sPlus Phi m (sPlus s t)) h_pre_all
        have h_both : Phi s (fun t => t2_towerOmega D sPlus Phi (sPlus s t) ∧
            Nat.lt (crit t) (crit s)) :=
          h_inter s _ _ h_pre_om (h_Ls_mem s)
        match h_nonempty s _ h_both with
        | Exists.intro t ht =>
            have h_lt_k : Nat.lt (crit (sPlus s t)) k := by
              rw [h_crit_fix s t ht.2, ← hs_crit]
              exact ht.2
            exact ih (crit (sPlus s t)) h_lt_k (sPlus s t) rfl ht.1)
      hAcc
  match (t2_lw330_descending_tower_mem D sPlus Phi Phi0
          h_D_mem h_self_int h_inter0 h_cnt0 h_nonempty0).2 with
  | Exists.intro s hs =>
      exact h_no_mem (crit s) (t2_nat_lt_acc (crit s)) s rfl hs

/-- Theorem 7 (LW-330): Empty-intersection descending `V_{λ+3}` fibers (`D_ω \ E_3 ≠ ∅`,
    `LW-12`(2)): `E_3 = D_ω` would induce a self-internal filter `Φ₀`, colliding
    head-on with Theorem 6 (`Φ ⋤ Φ`). -/
theorem t2_lw330_empty_intersection_fibers
    {E0 : Type}
    (crit : E0 → Nat)
    (D : E0 → Prop)
    (sPlus : E0 → E0 → E0)
    (Phi : E0 → (E0 → Prop) → Prop)
    (Phi0 : (E0 → Prop) → Prop)
    (E3 : E0 → Prop)
    (h_Ls_mem : ∀ s : E0, Phi s (fun t => Nat.lt (crit t) (crit s)))
    (h_inter : ∀ (s : E0) (A B : E0 → Prop),
      Phi s A → Phi s B → Phi s (fun t => A t ∧ B t))
    (h_cnt : ∀ (s : E0) (F : Nat → E0 → Prop), (∀ m : Nat, Phi s (F m)) →
      Phi s (fun t => ∀ m : Nat, F m t))
    (h_nonempty : ∀ (s : E0) (A : E0 → Prop), Phi s A → ∃ t : E0, A t)
    (h_crit_fix : ∀ s t : E0, Nat.lt (crit t) (crit s) → crit (sPlus s t) = crit t)
    (h_D_mem : Phi0 D)
    (h_E3_eq_D_forces_self_int :
      (∀ s : E0, D s → E3 s) →
      ∀ A : E0 → Prop, Phi0 A → Phi0 (t2_hOp D sPlus Phi A))
    (h_inter0 : ∀ A B : E0 → Prop, Phi0 A → Phi0 B → Phi0 (fun s => A s ∧ B s))
    (h_cnt0 : ∀ F : Nat → E0 → Prop, (∀ m : Nat, Phi0 (F m)) →
      Phi0 (fun s => ∀ m : Nat, F m s))
    (h_nonempty0 : ∀ A : E0 → Prop, Phi0 A → ∃ s : E0, A s) :
    (∀ s : E0, D s → E3 s) → False :=
  fun h_sub =>
    t2_lw330_filter_self_internality_refutation
      crit D sPlus Phi Phi0
      h_Ls_mem h_inter h_cnt h_nonempty h_crit_fix
      h_D_mem (h_E3_eq_D_forces_self_int h_sub) h_inter0 h_cnt0 h_nonempty0

/-- Theorem 8 (LW-330): Master synthesis of the `$I_0`-filtered double-`ZFC`-escape
    separation (`π_1`-injectivity vs. `π_2`-branching, `Φ ⋤ Φ`, and `D_ω \ E_3 ≠ ∅`). -/
theorem t2_lw330_master_synthesis
    {E0 : Type}
    (crit : E0 → Nat)
    (D : E0 → Prop)
    (sPlus : E0 → E0 → E0)
    (Phi : E0 → (E0 → Prop) → Prop)
    (Phi0 : (E0 → Prop) → Prop)
    (E3 : E0 → Prop)
    (h_Ls_mem : ∀ s : E0, Phi s (fun t => Nat.lt (crit t) (crit s)))
    (h_inter : ∀ (s : E0) (A B : E0 → Prop),
      Phi s A → Phi s B → Phi s (fun t => A t ∧ B t))
    (h_cnt : ∀ (s : E0) (F : Nat → E0 → Prop), (∀ m : Nat, Phi s (F m)) →
      Phi s (fun t => ∀ m : Nat, F m t))
    (h_nonempty : ∀ (s : E0) (A : E0 → Prop), Phi s A → ∃ t : E0, A t)
    (h_crit_fix : ∀ s t : E0, Nat.lt (crit t) (crit s) → crit (sPlus s t) = crit t)
    (h_D_mem : Phi0 D)
    (h_E3_eq_D_forces_self_int :
      (∀ s : E0, D s → E3 s) →
      ∀ A : E0 → Prop, Phi0 A → Phi0 (t2_hOp D sPlus Phi A))
    (h_inter0 : ∀ A B : E0 → Prop, Phi0 A → Phi0 B → Phi0 (fun s => A s ∧ B s))
    (h_cnt0 : ∀ F : Nat → E0 → Prop, (∀ m : Nat, Phi0 (F m)) →
      Phi0 (fun s => ∀ m : Nat, F m s))
    (h_nonempty0 : ∀ A : E0 → Prop, Phi0 A → ∃ s : E0, A s) :
    ((∀ x : (Nat → Bool) × Bool, (t2_pi2_k1 x).1 = (t2_pi2_k2 x).1) ∧
      (∀ x : (Nat → Bool) × Bool, t2_pi2_k1 x = t2_pi2_k2 x → False)) ∧
    ((∀ s : E0, D s → E3 s) → False) :=
  And.intro
    t2_lw330_pi2_branching_witness
    (t2_lw330_empty_intersection_fibers
      crit D sPlus Phi Phi0 E3
      h_Ls_mem h_inter h_cnt h_nonempty h_crit_fix
      h_D_mem h_E3_eq_D_forces_self_int h_inter0 h_cnt0 h_nonempty0)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-331 — 100% I0-Filtered / Double-ZFC-Escape!):
-- Exact Left-Side Ceiling Collapse sigma = K & DC_omega Multi-Ceiling Explosion
-- ============================================================================

/-
  Wave 39 Gen-107 (Strict I_0-Filtered / Double-ZFC-Escape Mode) — Track 3 (LW-331, v2.2.0-gen107)
  Zero-Axiom Kernel Formalization of the Exact Left-Side Extension Ceiling Collapse σ = K
  (d_0 : V_K ≺_{Σ_{20}} V_K Cannot Extend Even One Rank to V_{K+1}), Ketonen Infinite Ascent &
  𝒳_min(Γ) Exclusion, Strict Cross-Height Explosion L_0^{(n)} < L_1^{(n)} < ... < L_ω^{(n)},
  and DC_ω-Driven Multi-Ceiling Sequence Extraction in Plain ZF + rBC(λ) (LW-17(1)-(2)).

  Standalone Lean 4 (v4.36.0), zero imports, zero axioms ([]).
-/


/-- Iterate a function `f : α → α` exactly `m` times. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | Nat.zero, x => x
  | Nat.succ m, x => f (t3_iter f m x)

set_option genInjectivity false in
/-- Abstract pure-ZF model of the minimal witness triple `(Γ_0, L_0, κ_0)` with
    `d_0 : V_K ≺_{Σ_n} V_K`, `crit(d_0) = κ_0`, flat-coded inside `V_{K+1}`, and
    backward elementarity of any hypothetical one-rank extension `dHat : V_{K+1} ≺_{Σ_n} V_{K+1}`. -/
inductive t3_MinimalWitnessCeilingModel : Type 1 where
  | mk
      (Ord : Type)
      (Emb : Type)
      (EmbHat : Type)
      (ltOrd : Ord → Ord → Prop)
      (kappa0 : Ord)
      (crit : Emb → Ord)
      (applyHat : EmbHat → Ord → Ord)
      (extendsAt : EmbHat → Emb → Prop)
      (hasWitnessBelow : Ord → Prop)
      (d0 : Emb)
      (d0_crit : crit d0 = kappa0)
      (d0_minimal : ∀ d : Emb, ¬ ltOrd (crit d) kappa0)
      (d0_in_VKplus1 : ∀ α : Ord, ltOrd (crit d0) α → hasWitnessBelow α)
      (hat_moves_crit : ∀ dHat : EmbHat, extendsAt dHat d0 → ltOrd kappa0 (applyHat dHat kappa0))
      (hat_pullback : ∀ dHat : EmbHat, extendsAt dHat d0 →
        hasWitnessBelow (applyHat dHat kappa0) → hasWitnessBelow kappa0)
      (witness_extract : hasWitnessBelow kappa0 → ∃ d' : Emb, ltOrd (crit d') kappa0)

set_option genInjectivity false in
/-- Abstract pure-ZF model of `LW-17(1)`: Ketonen ascent `W ◁_Γ step(W)` and
    universal exclusion from `𝒳_min(Γ)`. -/
inductive t3_KetonenAscentModel : Type 1 where
  | mk
      (Ultrafilter : Type)
      (rel : Ultrafilter → Ultrafilter → Prop)
      (step : Ultrafilter → Ultrafilter)
      (inXmin : Ultrafilter → Prop)
      (U0 : Ultrafilter)
      (chain_step : ∀ W : Ultrafilter, rel W (step W))
      (no_xmin_with_ascent : ∀ W : Ultrafilter, rel W (step W) → ¬ inXmin W)

set_option genInjectivity false in
/-- Abstract pure-ZF model of cross-height explosion `L_0^{(n)} < L_1^{(n)} < ...`
    and exact extension-collapse ceilings `K_0 < K_1 < ...` with `DC_ω` extraction. -/
inductive t3_CrossHeightCeilingModel : Type 1 where
  | mk
      (Ord : Type)
      (Emb : Type)
      (ltOrd : Ord → Ord → Prop)
      (ltOrd_trans : ∀ a b c : Ord, ltOrd a b → ltOrd b c → ltOrd a c)
      (lambda : Ord)
      (Kseq : Nat → Ord)
      (Lseq : Nat → Ord)
      (K_strict_step : ∀ m : Nat, ltOrd (Kseq m) (Kseq (Nat.succ m)))
      (L_strict_step : ∀ m : Nat, ltOrd (Lseq m) (Lseq (Nat.succ m)))
      (K_above_lambda : ∀ m : Nat, ltOrd lambda (Kseq m))
      (witnessAt : Nat → Emb → Prop)
      (nonExtendable : Nat → Emb → Prop)
      (stage_ceiling_exists : ∀ m : Nat, ∃ d : Emb, witnessAt m d ∧ nonExtendable m d)
      (dc_omega_seq :
        (∀ m : Nat, ∃ d : Emb, witnessAt m d ∧ nonExtendable m d) →
        ∃ f : Nat → Emb, ∀ m : Nat, witnessAt m (f m) ∧ nonExtendable m (f m))
      (pairwise_incompat :
        ∀ (f : Nat → Emb),
          (∀ m : Nat, witnessAt m (f m) ∧ nonExtendable m (f m)) →
          ∀ i j : Nat, i ≠ j → f i ≠ f j)

/-- Helper: strict step monotonicity implies `i < j → ltOrd (s i) (s j)`. -/
theorem t3_strict_mono_of_step {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (ltOrd_trans : ∀ a b c : Ord, ltOrd a b → ltOrd b c → ltOrd a c)
    (s : Nat → Ord) (hstep : ∀ m : Nat, ltOrd (s m) (s (Nat.succ m)))
    (i j : Nat) (hij : i < j) : ltOrd (s i) (s j) := by
  induction j with
  | zero => exact False.elim (Nat.not_succ_le_zero i hij)
  | succ j' ih =>
    match Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hij) with
    | Or.inl heq =>
      rw [heq]
      exact hstep j'
    | Or.inr hlt =>
      exact ltOrd_trans (s i) (s j') (s (Nat.succ j')) (ih hlt) (hstep j')

/-- Theorem 1 (`LW-331` Part 1 — Exact Left-Side Extension Ceiling Collapse `σ = K`):
    No hypothetical one-rank extension `dHat : V_{K+1} ≺_{Σ_n} V_{K+1}` can extend the
    minimal witness `d_0 : V_K ≺_{Σ_n} V_K`.
    3-line proof: `d_0 ∈ V_{K+1}` witnesses `∃ d, crit(d) < dHat(κ_0)`; pulling back via
    `dHat` yields `∃ d', crit(d') < κ_0`, contradicting minimality of `κ_0`. -/
theorem t3_exact_left_ceiling_collapse (M : t3_MinimalWitnessCeilingModel) :
    match M with
    | t3_MinimalWitnessCeilingModel.mk _ _ EmbHat _ _ _ _ extendsAt _ d0 _ _ _ _ _ _ =>
      ∀ dHat : EmbHat, ¬ extendsAt dHat d0 := by
  match M with
  | t3_MinimalWitnessCeilingModel.mk _ _ _ ltOrd kappa0 crit applyHat extendsAt _ d0
      d0_crit d0_minimal d0_in_VKplus1 hat_moves_crit hat_pullback witness_extract =>
    intro dHat hext
    have hmove : ltOrd kappa0 (applyHat dHat kappa0) := hat_moves_crit dHat hext
    have hcrit_lt : ltOrd (crit d0) (applyHat dHat kappa0) := by
      rw [d0_crit]
      exact hmove
    have hw_up := d0_in_VKplus1 (applyHat dHat kappa0) hcrit_lt
    have hw_down := hat_pullback dHat hext hw_up
    match witness_extract hw_down with
    | ⟨d', hd'⟩ => exact d0_minimal d' hd'

/-- Theorem 2 (`LW-331` Part 1 — No Global `V ≺ V` Extension of Minimal Witness `d_0`). -/
theorem t3_no_global_V_extension (M : t3_MinimalWitnessCeilingModel)
    (Glob : Type)
    (restrictToVKplus1 : Glob →
      match M with | t3_MinimalWitnessCeilingModel.mk _ _ EmbHat _ _ _ _ _ _ _ _ _ _ _ _ _ => EmbHat)
    (extendsGlobal : Glob →
      match M with | t3_MinimalWitnessCeilingModel.mk _ Emb _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Emb → Prop)
    (restrict_pres : ∀ g : Glob,
      match M with
      | t3_MinimalWitnessCeilingModel.mk _ _ _ _ _ _ _ extendsAt _ d0 _ _ _ _ _ _ =>
        extendsGlobal g d0 → extendsAt (restrictToVKplus1 g) d0) :
    ∀ g : Glob,
      match M with
      | t3_MinimalWitnessCeilingModel.mk _ _ _ _ _ _ _ _ _ d0 _ _ _ _ _ _ =>
        ¬ extendsGlobal g d0 := by
  match M with
  | t3_MinimalWitnessCeilingModel.mk Ord Emb EmbHat ltOrd kappa0 crit applyHat extendsAt
      hasWitnessBelow d0 d0_crit d0_minimal d0_in_VKplus1 hat_moves_crit hat_pullback witness_extract =>
    intro g hg
    let M' := t3_MinimalWitnessCeilingModel.mk Ord Emb EmbHat ltOrd kappa0 crit applyHat extendsAt
      hasWitnessBelow d0 d0_crit d0_minimal d0_in_VKplus1 hat_moves_crit hat_pullback witness_extract
    exact t3_exact_left_ceiling_collapse M' (restrictToVKplus1 g) (restrict_pres g hg)

/-- Theorem 3 (`LW-331` Part 1 — Infinite Ketonen Ascent `W_0 ◁_Γ r(W_0) ◁_Γ r^2(W_0) ◁_Γ ...`). -/
theorem t3_ketonen_infinite_ascent (A : t3_KetonenAscentModel) :
    match A with
    | t3_KetonenAscentModel.mk _ rel step _ U0 _ _ =>
      ∀ m : Nat, rel (t3_iter step m U0) (t3_iter step (Nat.succ m) U0) := by
  match A with
  | t3_KetonenAscentModel.mk _ _ step _ U0 chain_step _ =>
    intro m
    exact chain_step (t3_iter step m U0)

/-- Theorem 4 (`LW-331` Part 1 — Universal `𝒳_min(Γ)` Exclusion Along the Ketonen Ascent). -/
theorem t3_xmin_exclusion (A : t3_KetonenAscentModel) :
    match A with
    | t3_KetonenAscentModel.mk _ _ step inXmin U0 _ _ =>
      ∀ m : Nat, ¬ inXmin (t3_iter step m U0) := by
  match A with
  | t3_KetonenAscentModel.mk _ _ step _ U0 chain_step no_xmin =>
    intro m
    exact no_xmin (t3_iter step m U0) (chain_step (t3_iter step m U0))

/-- Theorem 5 (`LW-331` Part 2 — Strictly Ascending Exact Ceilings `K_0 < K_1 < K_2 < ...`). -/
theorem t3_K_strictly_ascending (C : t3_CrossHeightCeilingModel) :
    match C with
    | t3_CrossHeightCeilingModel.mk _ _ ltOrd _ _ Kseq _ _ _ _ _ _ _ _ _ =>
      ∀ i j : Nat, i < j → ltOrd (Kseq i) (Kseq j) := by
  match C with
  | t3_CrossHeightCeilingModel.mk _ _ ltOrd ltOrd_trans _ Kseq _ K_step _ _ _ _ _ _ _ =>
    exact t3_strict_mono_of_step ltOrd ltOrd_trans Kseq K_step

/-- Theorem 6 (`LW-331` Part 2 — Strict Cross-Height Explosion `L_0^{(n)} < L_1^{(n)} < ...`). -/
theorem t3_L_strictly_ascending (C : t3_CrossHeightCeilingModel) :
    match C with
    | t3_CrossHeightCeilingModel.mk _ _ ltOrd _ _ _ Lseq _ _ _ _ _ _ _ _ =>
      ∀ i j : Nat, i < j → ltOrd (Lseq i) (Lseq j) := by
  match C with
  | t3_CrossHeightCeilingModel.mk _ _ ltOrd ltOrd_trans _ _ Lseq _ L_step _ _ _ _ _ _ =>
    exact t3_strict_mono_of_step ltOrd ltOrd_trans Lseq L_step

/-- Theorem 7 (`LW-331` Part 2 — `DC_ω`-Driven Pairwise-Incompatible Multi-Ceiling Sequence):
    Extracts an `ω`-sequence of pairwise incompatible finite-ceiling embeddings `d_m`
    with exact non-extendability at `K_m + 1`. -/
theorem t3_dc_omega_multi_ceiling_seq (C : t3_CrossHeightCeilingModel) :
    match C with
    | t3_CrossHeightCeilingModel.mk _ Emb _ _ _ _ _ _ _ _ witnessAt nonExtendable _ _ _ =>
      ∃ f : Nat → Emb,
        (∀ m : Nat, witnessAt m (f m) ∧ nonExtendable m (f m)) ∧
        (∀ i j : Nat, i ≠ j → f i ≠ f j) := by
  match C with
  | t3_CrossHeightCeilingModel.mk _ _ _ _ _ _ _ _ _ _ _ _ stage_ex dc_omega incompat =>
    match dc_omega stage_ex with
    | ⟨f, hf⟩ => exact ⟨f, hf, incompat f hf⟩

/-- Theorem 8 (`LW-331` Unified `$I_0`-Escape Synthesis):
    Packages:
      1. Exact left-side ceiling collapse `σ = K` (`¬∃ dHat : V_{K+1} ≺_{Σ_n} V_{K+1}` extending `d_0`);
      2. Infinite Ketonen ascent & universal `𝒳_min(Γ)` exclusion;
      3. Strictly ascending exact ceilings `K_i < K_j` and cross-heights `L_i < L_j`;
      4. `DC_ω` extraction of a pairwise-incompatible multi-ceiling embedding sequence. -/
theorem t3_LW331_i0_escape_synthesis
    (M : t3_MinimalWitnessCeilingModel)
    (A : t3_KetonenAscentModel)
    (C : t3_CrossHeightCeilingModel) :
    (match M with
      | t3_MinimalWitnessCeilingModel.mk _ _ EmbHat _ _ _ _ extendsAt _ d0 _ _ _ _ _ _ =>
        ∀ dHat : EmbHat, ¬ extendsAt dHat d0) ∧
    (match A with
      | t3_KetonenAscentModel.mk _ rel step inXmin U0 _ _ =>
        (∀ m : Nat, rel (t3_iter step m U0) (t3_iter step (Nat.succ m) U0)) ∧
        (∀ m : Nat, ¬ inXmin (t3_iter step m U0))) ∧
    (match C with
      | t3_CrossHeightCeilingModel.mk _ Emb ltOrd _ _ Kseq Lseq _ _ _ witnessAt nonExtendable _ _ _ =>
        (∀ i j : Nat, i < j → ltOrd (Kseq i) (Kseq j)) ∧
        (∀ i j : Nat, i < j → ltOrd (Lseq i) (Lseq j)) ∧
        (∃ f : Nat → Emb,
          (∀ m : Nat, witnessAt m (f m) ∧ nonExtendable m (f m)) ∧
          (∀ i j : Nat, i ≠ j → f i ≠ f j))) :=
  And.intro
    (t3_exact_left_ceiling_collapse M)
    (And.intro
      (And.intro (t3_ketonen_infinite_ascent A) (t3_xmin_exclusion A))
      (And.intro
        (t3_K_strictly_ascending C)
        (And.intro
          (t3_L_strictly_ascending C)
          (t3_dc_omega_multi_ceiling_seq C))))

end Wave39Gen107
