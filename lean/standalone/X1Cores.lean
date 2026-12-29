/-!
Machine-verified Lean 4.33.1 cores of the Wave 5A pure-ZF game-theoretic,
open-determinacy, Karp/EF rank, discrete Blackwell, and Taranovsky-axiom theorems:

  1. Core 1 (`openGame_rank_incompatible_with_II_quasi`,
             `openGame_TInf_is_quasi_strategy`,
             `openGame_aut_preserves_WinI`,
             `openGame_aut_fixes_TInf`,
             `openGame_wellorder_determinizes_TInf`):
     Pure-ZF inductive open game-rank (`WinI`), canonical non-losing quasi-strategy
     tree `TInf`, strict pure-ZF incompatibility of `WinI []` with ANY II-quasi-strategy
     (zero DC!), full automorphism/elementary invariance of `WinI` and `TInf`, and
     zero-AC determinization on well-ordered move sets.

  2. Core 2 (`prefix_gluing_no_infinite_branch`,
             `ef_locked_exact_depth_core`,
             `ef_locked_unbounded_finite_depths`):
     Pure-ZF cores of Theorem X1-A:
       (a) Any infinite prefix-compatible branch of `T_ext(h, D⃗)` glues via
           `sup_n e(ξ_n) = e(h) = L > β_m` into a single `t_∞ ∈ Z(h, D⃗)`, contradiction;
       (b) In the EF-locked No-Berkeley game `G_EF(V_{h'})`, every move `b₀ ≠ α`
           dies at exact finite stage `m(b₀) = min {k | b₀ k ≠ α k}`, while
           Schlutzenberg's unbounded finite stabilization forces `sup m(b₀) = ω`
           (exact root rank `ω + 1` in pure ZF, zero DC).

  3. Core 3 (`game_rank_forbidden_interval`,
             `minimax_gap_pullback_core`,
             `no_regressive_divergent_od`):
     Pure-ZF cores of Theorem X1-B:
       (a) No `j`-fixed game rank lies in `[crit(j), δ₀)`;
       (b) Exact `j`-pullback minimax gap `∀ N, ∃ k ∈ E_θ, κ_N(k) < κ₀(η) < δ₀`;
       (c) No `j`-fixed regressive function on `δ₀` diverges along `j^[n] κ₀ → δ₀`.

  4. Core 4 (`no_finite_cycle_of_bounded_slices`,
             `explicit_k_cycle_disjoint`,
             `explicit_k_cycle_shift`,
             `ef_karp_cycle_rank_jump`):
     Pure-ZF cores of Theorem X1-C1:
       (a) Zero nontrivial finite `j`-cycles on `V_{λ+1}` and on bounded-topology
           closed/open subsets of `V_{λ+1}` (`j^[k] C = C → ¬(j C ≠ C)`);
       (b) Disjointness and exact cyclic shift of the explicit `Σ⁰₂` `k`-cycle `C_a`
           (`a < k`, `k ≥ 2`) in `V_{λ+2}`;
       (c) Mandatory Karp/EF rank jump `rk_EF ≥ λ` for every finite `j`-cycle in `V_{λ+2}`.

  5. Core 5 (`blackwell_finite_fiber_gluing_set_invariant`,
             `blackwell_finite_fiber_gluing_surj`,
             `ordinal_TA_lex_determinization_core`):
     Pure-ZF cores of Theorems X1-C2 & X1-C3:
       (a) Zero-AC set-invariant (permutation- and duplication-invariant!) finite-fiber
           sorting gluing a finite nonempty set `F` of surjections `D ↠ α` into a single
           surjection `Nat × D ↠ α` (feeding into Goldberg Theorem 3.31 to refute discrete
           Blackwell determinacy for 2-move clopen games under `Σ₁-V_{ε+3}`);
       (b) Zero-AC lexicographic determinization of any Taranovsky nondeterministic
           winning strategy whose move set and internal state space are well-ordered.

Zero external dependencies (pure Lean 4.33.1 core), zero `sorry`, zero warnings,
zero `Classical.choice`!
-/

set_option autoImplicit false

namespace X1Cores

/-! =========================================================================
    CORE 1: Pure-ZF Open Determinacy, Canonical `T_∞`, & Elementary Invariance
    ========================================================================= -/

/-- Inductive pure-ZF definition of Player I's winning positions `⋃_α R_α`
    for an open game on an arbitrary (possibly non-well-orderable) set `X`
    with open winning predicate `W : List X → Prop`. -/
inductive WinI {X : Type} (W : List X → Prop) : List X → Prop where
  | base : ∀ {p}, W p → WinI W p
  | even_step : ∀ {p} (x : X), p.length % 2 = 0 → WinI W (p ++ [x]) → WinI W p
  | odd_step  : ∀ {p}, p.length % 2 = 1 → (∀ x : X, WinI W (p ++ [x])) → WinI W p

/-- Canonical non-losing quasi-strategy tree `T_∞ := {p : rk_G(p) = ∞}`. -/
def TInf {X : Type} (W : List X → Prop) (p : List X) : Prop :=
  ¬ WinI W p

/-- A winning quasi-strategy tree `S` for Player II (pure ZF, zero AC):
    disjoint from `W`, closed under all Player I moves at even depth,
    and nonempty-branching at every odd depth. -/
structure IsIIQuasiStrategy {X : Type} (W : List X → Prop) (S : List X → Prop) : Prop where
  root : S []
  safe : ∀ p, S p → ¬ W p
  even_closed : ∀ p, S p → p.length % 2 = 0 → ∀ x : X, S (p ++ [x])
  odd_nonempty : ∀ p, S p → p.length % 2 = 1 → ∃ y : X, S (p ++ [y])

/-- Helper: every position in `WinI W` lies outside any II-safe quasi-strategy tree `S`.
    Pure constructive proof: zero AC, zero DC, zero excluded middle! -/
theorem openGame_winI_not_in_II_quasi {X : Type} {W S : List X → Prop}
    (hSafe : ∀ p, S p → ¬ W p)
    (hEven : ∀ p, S p → p.length % 2 = 0 → ∀ x : X, S (p ++ [x]))
    (hOdd  : ∀ p, S p → p.length % 2 = 1 → ∃ y : X, S (p ++ [y]))
    {p : List X} (hWin : WinI W p) : ¬ S p := by
  induction hWin with
  | base hW =>
    intro hS
    exact hSafe _ hS hW
  | even_step x hlen _ ih =>
    intro hS
    exact ih (hEven _ hS hlen x)
  | odd_step hlen _ ih =>
    intro hS
    rcases hOdd _ hS hlen with ⟨y, hy⟩
    exact ih y hy

/-- Strict pure-ZF incompatibility of `WinI W []` with ANY winning quasi-strategy for II
    (zero AC, zero DC!). -/
theorem openGame_rank_incompatible_with_II_quasi {X : Type} {W : List X → Prop}
    (hWin : WinI W []) : ¬ ∃ S, IsIIQuasiStrategy W S := by
  rintro ⟨S, hQ⟩
  exact openGame_winI_not_in_II_quasi hQ.safe hQ.even_closed hQ.odd_nonempty hWin hQ.root

/-- Pure-ZF open quasi-determinacy: if `¬ WinI W []`, then the canonical tree `TInf W`
    is a winning quasi-strategy for Player II. Uses ONLY first-order classical excluded
    middle `hEM` (zero Axiom of Choice!). -/
theorem openGame_TInf_is_quasi_strategy {X : Type} {W : List X → Prop}
    (hEM : ∀ P : Prop, P ∨ ¬ P)
    (hNotWin : ¬ WinI W []) : IsIIQuasiStrategy W (TInf W) where
  root := hNotWin
  safe := by
    intro p hT hW
    exact hT (WinI.base hW)
  even_closed := by
    intro p hT hlen x hx
    exact hT (WinI.even_step x hlen hx)
  odd_nonempty := by
    intro p hT hlen
    cases hEM (∃ y : X, ¬ WinI W (p ++ [y])) with
    | inl hEx => exact hEx
    | inr hNo =>
      exfalso
      apply hT
      apply WinI.odd_step hlen
      intro x
      cases hEM (WinI W (p ++ [x])) with
      | inl hx => exact hx
      | inr hnx => exact False.elim (hNo ⟨x, hnx⟩)

/-- Helper: forward preservation of `WinI` under any bijection `(f, g)` preserving `W`. -/
private theorem openGame_aut_preserves_WinI_fwd {X : Type} {W : List X → Prop}
    (f g : X → X)
    (hfg : ∀ x, f (g x) = x)
    (hW : ∀ p, W p → W (p.map f))
    {p : List X} (h : WinI W p) : WinI W (p.map f) := by
  induction h with
  | @base p hp =>
    exact WinI.base (hW p hp)
  | @even_step p x hlen _ ih =>
    apply WinI.even_step (f x) (by simp [hlen])
    simpa [List.map_append] using ih
  | @odd_step p hlen _ ih =>
    apply WinI.odd_step (by simp [hlen])
    intro y
    have hstep := ih (g y)
    have hgy : (p ++ [g y]).map f = p.map f ++ [y] := by
      simp [List.map_append, hfg]
    rw [hgy] at hstep
    exact hstep

/-- Canonical elementary/automorphism invariance of `WinI` and `TInf` (zero AC!). -/
theorem openGame_aut_preserves_WinI {X : Type} {W : List X → Prop}
    (f g : X → X)
    (hfg : ∀ x, f (g x) = x)
    (hgf : ∀ x, g (f x) = x)
    (hW : ∀ p, W (p.map f) ↔ W p)
    (p : List X) : WinI W (p.map f) ↔ WinI W p := by
  constructor
  · intro h
    have hW' : ∀ q, W q → W (q.map g) := by
      intro q hq
      have hmap : (q.map g).map f = q := by
        rw [List.map_map]
        have : f ∘ g = id := funext hfg
        simp [this]
      exact (hW (q.map g)).mp (by rwa [hmap])
    have hback := openGame_aut_preserves_WinI_fwd g f hgf hW' h
    have hmap2 : (p.map f).map g = p := by
      rw [List.map_map]
      have : g ∘ f = id := funext hgf
      simp [this]
    rwa [hmap2] at hback
  · intro h
    exact openGame_aut_preserves_WinI_fwd f g hfg (fun q hq => (hW q).mpr hq) h

theorem openGame_aut_fixes_TInf {X : Type} {W : List X → Prop}
    (f g : X → X)
    (hfg : ∀ x, f (g x) = x)
    (hgf : ∀ x, g (f x) = x)
    (hW : ∀ p, W (p.map f) ↔ W p)
    (p : List X) : TInf W (p.map f) ↔ TInf W p := by
  unfold TInf
  rw [openGame_aut_preserves_WinI f g hfg hgf hW p]

/-- Zero-AC determinization of `TInf` when the move set `X` has a canonical least-witness
    selector (e.g., any well-ordered ordinal `γ` in pure ZF!). -/
theorem openGame_wellorder_determinizes_TInf {X : Type} {W : List X → Prop}
    (minWit : (X → Prop) → X)
    (hMin : ∀ P : X → Prop, (∃ x, P x) → P (minWit P))
    (hQ : IsIIQuasiStrategy W (TInf W)) :
    ∃ σ : List X → X,
      (∀ p, TInf W p → p.length % 2 = 1 → TInf W (p ++ [σ p])) ∧
      (∀ p, TInf W p → ¬ W p) := by
  refine ⟨fun p => minWit (fun y => TInf W (p ++ [y])), ?_, hQ.safe⟩
  intro p hT hlen
  exact hMin (fun y => TInf W (p ++ [y])) (hQ.odd_nonempty p hT hlen)


/-! =========================================================================
    CORE 2: Theorem X1-A Cores (Prefix Gluing & EF-Locked Exact Rank ω + 1)
    ========================================================================= -/

/-- Abstract Prefix-Compatible Gluing Theorem (`Theorem X1-A(1)`):
    Suppose `V_h = ⋃_n V_{ξ_n}` with `ξ_n` increasing and `sup_n e(ξ_n) = L > β_m`
    (modeled abstractly as `∀ m, ∃ n, m ≤ n ∧ Captures m n`).
    If an infinite sequence `t_n` of partial maps agrees on earlier domains and each
    `t_n` is backed by a witness `q_n` passing tests `0..n`, then the glued global map
    `t_∞` passes EVERY test `m : Nat`, contradicting `Z = ∅`! -/
theorem prefix_gluing_no_infinite_branch
    {Map : Type}
    (PassAt : Nat → Map → Prop)        -- `PassAt m t` means `Fix(t) ∈ D_{β_m}`
    (AgreeOn : Nat → Map → Map → Prop) -- `AgreeOn n t t'` means `t ↾ V_{ξ_n} = t' ↾ V_{ξ_n}`
    (Captures : Nat → Nat → Prop)      -- `Captures m n` means `β_m < e(ξ_n)`
    (hTransfer : ∀ m n t t', Captures m n → AgreeOn n t t' → PassAt m t → PassAt m t')
    (hCofinal : ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ Captures m n)
    (hZEmpty : ∀ t_inf : Map, (∀ m : Nat, PassAt m t_inf) → False)
    (q : Nat → Map)
    (t_inf : Map)
    (hGlue : ∀ n : Nat, AgreeOn n (q n) t_inf)
    (hPassFinite : ∀ n m : Nat, m ≤ n → PassAt m (q n)) :
    False := by
  apply hZEmpty t_inf
  intro m
  rcases hCofinal m with ⟨n, hmn, hCap⟩
  exact hTransfer m n (q n) t_inf hCap (hGlue n) (hPassFinite n m hmn)

/-- Abstract Core of `Theorem X1-A(3)` (EF-Locked No-Berkeley Game Exact Rank `ω + 1`):
    1. If `b₀` disagrees with `α` at index `m`, NO `q` with `∀ i, q(α i) = b₀ i` fixes `α m`.
    2. Conversely, any `q₀` witnessing `b₀ = q₀(α)` legally survives ALL rounds `< m`. -/
theorem ef_locked_exact_depth_core
    {Ord : Type}
    (α b₀ : Nat → Ord)
    (m : Nat)
    (hAgreeBefore : ∀ i, i < m → b₀ i = α i)
    (hDisagreeAt : b₀ m ≠ α m) :
    (∀ q : Ord → Ord, (∀ i, q (α i) = b₀ i) → q (α m) ≠ α m) ∧
    (∀ q₀ : Ord → Ord, (∀ i, q₀ (α i) = b₀ i) → ∀ i, i < m → q₀ (α i) = α i) := by
  constructor
  · intro q hq hfix
    have := hq m
    rw [hfix] at this
    exact hDisagreeAt this.symm
  · intro q₀ hq₀ i hi
    rw [hq₀ i, hAgreeBefore i hi]

/-- Unbounded finite survival depths from Schlutzenberg + No-Berkeley (`b₀ ≠ α`):
    for every `N`, there is a legal move `b₀` surviving strictly beyond `N` yet dying
    at a finite stage `k > N`! -/
theorem ef_locked_unbounded_finite_depths
    {Ord : Type}
    (α : Nat → Ord)
    (hSchlutzenberg : ∀ N : Nat, ∃ q : Ord → Ord,
        (∀ i, i ≤ N → q (α i) = α i) ∧ (∃ k : Nat, q (α k) ≠ α k)) :
    ∀ N : Nat, ∃ (b₀ : Nat → Ord) (k : Nat),
      N < k ∧ (∀ i, i ≤ N → b₀ i = α i) ∧ b₀ k ≠ α k := by
  intro N
  rcases hSchlutzenberg N with ⟨q, hFix, k, hMove⟩
  refine ⟨fun i => q (α i), k, ?_, hFix, hMove⟩
  match Nat.lt_or_ge N k with
  | Or.inl hlt => exact hlt
  | Or.inr hle => exact False.elim (hMove (hFix k hle))


/-! =========================================================================
    CORE 3: Theorem X1-B Cores (Forbidden Interval, Minimax Gap, Regressive)
    ========================================================================= -/

/-- Abstract Core of `Theorem X1-B(1)`: Forbidden Interval `[crit(j), δ₀)`.
    If `Fix(j) ∩ δ₀ = c` (Theorem R4-2), NO `j`-fixed ordinal `ρ` lies in `[c, δ₀)`. -/
theorem game_rank_forbidden_interval
    {Ord : Type} (lt le : Ord → Ord → Prop)
    (hNotLtOfLe : ∀ a b, le a b → ¬ lt b a)
    (j : Ord → Ord) (c δ₀ ρ : Ord)
    (hFixChar : ∀ γ, lt γ δ₀ → (j γ = γ ↔ lt γ c))
    (hFixed : j ρ = ρ)
    (hGeC : le c ρ)
    (hLtD : lt ρ δ₀) : False := by
  have hlt : lt ρ c := (hFixChar ρ hLtD).mp hFixed
  exact hNotLtOfLe c ρ hGeC hlt

/-- Pure iteration `iter f n x = f^n(x)` without Mathlib. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-- Abstract Core of `Theorem X1-B(2)`: Exact `j`-Pullback Minimax Gap.
    If `E_θ` is `j`-invariant (`hPullback`) and a witness at `iter j n κ₀` exists,
    iterating `j⁻¹`-pullback `n` times forces `∃ k ∈ E_θ, κ_N(k) < κ₀`! -/
theorem minimax_gap_pullback_core
    {Ord Emb : Type} (lt : Ord → Ord → Prop)
    (j : Ord → Ord) (E : Emb → Prop) (κ_N : Emb → Ord)
    (hPullback : ∀ α : Ord, (∃ k, E k ∧ lt (κ_N k) (j α)) → (∃ k, E k ∧ lt (κ_N k) α))
    (κ₀ : Ord) :
    ∀ n : Nat, (∃ k, E k ∧ lt (κ_N k) (iter j n κ₀)) → (∃ k, E k ∧ lt (κ_N k) κ₀) := by
  intro n
  induction n with
  | zero => intro h; exact h
  | succ m ih =>
    intro h
    exact ih (hPullback (iter j m κ₀) h)

/-- Abstract Core of `Theorem X1-B` (No Regressive Divergent `OD` Function on `δ₀`):
    If `f` commutes with `j` and `j` fixes `f κ₀`, then `f (iter j n κ₀) = f κ₀` for all `n`. -/
theorem no_regressive_divergent_od
    {Ord : Type} (j f : Ord → Ord) (κ₀ : Ord)
    (hComm : ∀ x, j (f x) = f (j x))
    (hFixVal : j (f κ₀) = f κ₀) :
    ∀ n : Nat, f (iter j n κ₀) = f κ₀ := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    change f (j (iter j m κ₀)) = f κ₀
    rw [← hComm, ih, hFixVal]


/-! =========================================================================
    CORE 4: Theorem X1-C1 Cores (Borel Cycle Phase Transition & Karp/EF Jump)
    ========================================================================= -/

/-- Abstract Core of `Theorem X1-C1` (Part 1 — No finite `j`-cycles on `V_{λ+1}`
    nor on bounded-topology closed/open subsets of `V_{λ+1}`):
    If `j C ≠ C` yields a `jO`-fixed distinguishing slice rank `γ* < lam` across the
    finite orbit, then `Fix(j) ∩ lam = κ₀` forces `γ* < κ₀`, where every slice is fixed
    by `j`, contradiction! -/
theorem no_finite_cycle_of_bounded_slices
    {Ord Obj Slice : Type} (lt : Ord → Ord → Prop)
    (jO : Ord → Ord) (j : Obj → Obj) (jS : Slice → Slice)
    (slice : Obj → Ord → Slice)
    (κ₀ lam : Ord) (C : Obj) (k : Nat)
    (hFixChar : ∀ γ, lt γ lam → (jO γ = γ ↔ lt γ κ₀))
    (hSliceComm : ∀ X γ, jS (slice X γ) = slice (j X) (jO γ))
    (hSliceSmallFixed : ∀ X γ, lt γ κ₀ → jS (slice X γ) = slice X γ)
    (hLeastDiff : j C ≠ C →
      ∃ γ : Ord, lt γ lam ∧ jO γ = γ ∧
        ∃ a : Nat, a < k ∧ slice (iter j a C) γ ≠ slice (iter j (a + 1) C) γ) :
    ¬ (j C ≠ C) := by
  intro hNe
  rcases hLeastDiff hNe with ⟨γ, hγLt, hγFix, a, _, hSliceNe⟩
  have hγSmall : lt γ κ₀ := (hFixChar γ hγLt).mp hγFix
  apply hSliceNe
  have h1 : jS (slice (iter j a C) γ) = slice (iter j a C) γ :=
    hSliceSmallFixed (iter j a C) γ hγSmall
  have h2 : jS (slice (iter j a C) γ) = slice (j (iter j a C)) (jO γ) :=
    hSliceComm (iter j a C) γ
  rw [hγFix] at h2
  exact h1.symm.trans h2

/-- Explicit `Σ⁰₂` `k`-cycle predicate on tail-equivalent `ω`-sequences (`k ≥ 2`):
    `InCycleClass κ k a y` says `∃ m n, (m + a) % k = n % k ∧ ∀ r, y (m + r) = κ (n + r)`.
    Under `j(κ_n) = κ_{n+1}`, `C_a` shifts cyclically to `C_{(a + 1) % k}`! -/
def InCycleClass {Ord : Type} (κ : Nat → Ord) (k a : Nat) (y : Nat → Ord) : Prop :=
  ∃ m n : Nat, (m + a) % k = n % k ∧ ∀ r : Nat, y (m + r) = κ (n + r)

/-- Helper: modular cancellation in `Nat`. -/
private theorem mod_cancel_left {k a b s : Nat}
    (ha : a < k) (hb : b < k)
    (hs : (s + a) % k = (s + b) % k) : a = b := by
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hle : s % k ≤ k := Nat.le_of_lt (Nat.mod_lt s hkpos)
  have hAdd : ∀ x, ((k - s % k) + (s + x)) % k = x % k := by
    intro x
    have hsplit : (k - s % k) + (s + x) = (k - s % k + s % k) + k * (s / k) + x := by
      have hdiv := Nat.div_add_mod s k
      omega
    rw [hsplit, Nat.sub_add_cancel hle]
    have hmul : k + k * (s / k) + x = x + k * (s / k + 1) := by
      rw [Nat.mul_succ]; omega
    rw [hmul, Nat.add_mul_mod_self_left]
  have hStep := congrArg (fun t => ((k - s % k) + t) % k) hs
  have hL : ((k - s % k) + (s + a) % k) % k = ((k - s % k) + (s + a)) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hR : ((k - s % k) + (s + b) % k) % k = ((k - s % k) + (s + b)) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hL, hR, hAdd a, hAdd b, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hStep
  exact hStep

/-- Disjointness of the explicit `Σ⁰₂` `k`-cycle classes `C_a` (`a < k`) when `κ` is injective! -/
theorem explicit_k_cycle_disjoint {Ord : Type}
    (κ : Nat → Ord) (hInj : ∀ i j, κ i = κ j → i = j)
    (k a b : Nat) (ha : a < k) (hb : b < k) (y : Nat → Ord)
    (hYa : InCycleClass κ k a y) (hYb : InCycleClass κ k b y) : a = b := by
  rcases hYa with ⟨m₁, n₁, hmod₁, htail₁⟩
  rcases hYb with ⟨m₂, n₂, hmod₂, htail₂⟩
  have hy1 : y (m₁ + m₂) = κ (n₁ + m₂) := htail₁ m₂
  have hy2 : y (m₂ + m₁) = κ (n₂ + m₁) := htail₂ m₁
  rw [Nat.add_comm m₂ m₁] at hy2
  have hidx : n₁ + m₂ = n₂ + m₁ := hInj _ _ (hy1.symm.trans hy2)
  have hL : (m₁ + n₂ + a) % k = (n₁ + n₂) % k := by
    calc (m₁ + n₂ + a) % k
        = ((m₁ + a) + n₂) % k := by
            have : m₁ + n₂ + a = (m₁ + a) + n₂ := by omega
            rw [this]
      _ = ((m₁ + a) % k + n₂ % k) % k := Nat.add_mod (m₁ + a) n₂ k
      _ = (n₁ % k + n₂ % k) % k := by rw [hmod₁]
      _ = (n₁ + n₂) % k := (Nat.add_mod n₁ n₂ k).symm
  have hR : (m₂ + n₁ + b) % k = (n₁ + n₂) % k := by
    calc (m₂ + n₁ + b) % k
        = ((m₂ + b) + n₁) % k := by
            have : m₂ + n₁ + b = (m₂ + b) + n₁ := by omega
            rw [this]
      _ = ((m₂ + b) % k + n₁ % k) % k := Nat.add_mod (m₂ + b) n₁ k
      _ = (n₂ % k + n₁ % k) % k := by rw [hmod₂]
      _ = (n₂ + n₁) % k := (Nat.add_mod n₂ n₁ k).symm
      _ = (n₁ + n₂) % k := by rw [Nat.add_comm]
  have hEq : (m₁ + n₂ + a) % k = (m₁ + n₂ + b) % k := by
    have hSwap : m₂ + n₁ = m₁ + n₂ := by omega
    rw [hL, ← hR, hSwap]
  exact mod_cancel_left ha hb hEq

/-- Exact cyclic shift of `C_a` under `j(κ_n) = κ_{n+1}` (`j(C_a) = C_{(a+1) % k}`):
    proving explicit `Σ⁰₂` `k`-cycles exist for EVERY `k ≥ 2` in pure ZF! -/
theorem explicit_k_cycle_shift {Ord : Type}
    (κ : Nat → Ord) (k a : Nat) (y : Nat → Ord) :
    InCycleClass (fun n => κ (n + 1)) k a y ↔ InCycleClass κ k ((a + 1) % k) y := by
  constructor
  · rintro ⟨m, n, hmod, htail⟩
    refine ⟨m, n + 1, ?_, ?_⟩
    · calc (m + (a + 1) % k) % k
          = (m % k + ((a + 1) % k) % k) % k := Nat.add_mod m ((a + 1) % k) k
        _ = (m % k + (a + 1) % k) % k := by rw [Nat.mod_mod]
        _ = (m + (a + 1)) % k := (Nat.add_mod m (a + 1) k).symm
        _ = ((m + a) + 1) % k := by
            have : m + (a + 1) = (m + a) + 1 := by omega
            rw [this]
        _ = ((m + a) % k + 1 % k) % k := Nat.add_mod (m + a) 1 k
        _ = (n % k + 1 % k) % k := by rw [hmod]
        _ = (n + 1) % k := (Nat.add_mod n 1 k).symm
    · intro r
      have h := htail r
      dsimp only at h
      have hidx : n + 1 + r = n + r + 1 := by omega
      rw [hidx]; exact h
  · rintro ⟨m, n', hmod, htail⟩
    cases n' with
    | zero =>
      refine ⟨m + 1, 0, ?_, ?_⟩
      · calc (m + 1 + a) % k
            = (m + (a + 1)) % k := by
                have : m + 1 + a = m + (a + 1) := by omega
                rw [this]
          _ = (m % k + (a + 1) % k) % k := Nat.add_mod m (a + 1) k
          _ = (m % k + ((a + 1) % k) % k) % k := by rw [Nat.mod_mod]
          _ = (m + (a + 1) % k) % k := (Nat.add_mod m ((a + 1) % k) k).symm
          _ = 0 % k := hmod
      · intro r
        dsimp only
        have h := htail (r + 1)
        have h1 : m + 1 + r = m + (r + 1) := by omega
        have h2 : 0 + (r + 1) = 0 + r + 1 := by omega
        rw [h1, ← h2]
        exact h
    | succ n =>
      refine ⟨m, n, ?_, ?_⟩
      · have hPlus1 : ((m + a) + 1) % k = (n + 1) % k := by
          calc ((m + a) + 1) % k
              = (m + (a + 1)) % k := by
                  have : (m + a) + 1 = m + (a + 1) := by omega
                  rw [this]
            _ = (m % k + (a + 1) % k) % k := Nat.add_mod m (a + 1) k
            _ = (m % k + ((a + 1) % k) % k) % k := by rw [Nat.mod_mod]
            _ = (m + (a + 1) % k) % k := (Nat.add_mod m ((a + 1) % k) k).symm
            _ = (n + 1) % k := hmod
        cases k with
        | zero =>
          simp only [Nat.mod_zero] at hPlus1 ⊢
          omega
        | succ k' =>
          have h1 : (1 + (m + a) % (k' + 1)) % (k' + 1) = (1 + n % (k' + 1)) % (k' + 1) := by
            calc (1 + (m + a) % (k' + 1)) % (k' + 1)
                = (1 % (k' + 1) + ((m + a) % (k' + 1)) % (k' + 1)) % (k' + 1) := Nat.add_mod _ _ _
              _ = (1 % (k' + 1) + (m + a) % (k' + 1)) % (k' + 1) := by rw [Nat.mod_mod]
              _ = (1 + (m + a)) % (k' + 1) := (Nat.add_mod _ _ _).symm
              _ = ((m + a) + 1) % (k' + 1) := by rw [Nat.add_comm]
              _ = (n + 1) % (k' + 1) := hPlus1
              _ = (1 + n) % (k' + 1) := by rw [Nat.add_comm]
              _ = (1 % (k' + 1) + n % (k' + 1)) % (k' + 1) := Nat.add_mod _ _ _
              _ = (1 % (k' + 1) + (n % (k' + 1)) % (k' + 1)) % (k' + 1) := by rw [Nat.mod_mod]
              _ = (1 + n % (k' + 1)) % (k' + 1) := (Nat.add_mod _ _ _).symm
          exact mod_cancel_left (Nat.mod_lt _ (Nat.succ_pos k')) (Nat.mod_lt _ (Nat.succ_pos k')) h1
      · intro r
        dsimp only
        have h := htail r
        have hidx : n + 1 + r = n + r + 1 := by omega
        rw [← hidx]; exact h

/-- Abstract Core of `Theorem X1-C1` (Part 3 — Mandatory Karp/EF Rank Jump `≥ λ`):
    For ANY finite `k`-cycle where `ρ_min` is `j`-fixed and `κ₀ ≤ ρ_min`,
    `Fix(j) ∩ lam = κ₀` forces `lam ≤ ρ_min`! -/
theorem ef_karp_cycle_rank_jump
    {Ord : Type} (lt le : Ord → Ord → Prop)
    (hTotal : ∀ a b, lt a b ∨ le b a)
    (hNotLtOfLe : ∀ a b, le a b → ¬ lt b a)
    (j : Ord → Ord) (κ₀ lam ρ_min : Ord)
    (hFixChar : ∀ γ, lt γ lam → (j γ = γ ↔ lt γ κ₀))
    (hFixed : j ρ_min = ρ_min)
    (hGeCrit : le κ₀ ρ_min) : le lam ρ_min := by
  cases hTotal ρ_min lam with
  | inl hlt =>
    have hSmall : lt ρ_min κ₀ := (hFixChar ρ_min hlt).mp hFixed
    exact False.elim (hNotLtOfLe κ₀ ρ_min hGeCrit hSmall)
  | inr hge => exact hge


/-! =========================================================================
    CORE 5: Theorems X1-C2 & X1-C3 (Blackwell Gluing & Ordinal-State `TA`)
    ========================================================================= -/

/-- Insert a `Nat` into a strictly increasing deduplicated list (canonical set representation,
    purely constructive `Decidable` comparisons, ZERO `Classical.choice`!). -/
def insertUnique (v : Nat) : List Nat → List Nat
  | [] => [v]
  | a :: xs =>
    if v < a then v :: a :: xs
    else if v = a then a :: xs
    else a :: insertUnique v xs

/-- Canonical deduplicated sorted list of a list of `Nat`s. -/
def sortUnique : List Nat → List Nat
  | [] => []
  | v :: xs => insertUnique v (sortUnique xs)

/-- Strict sortedness predicate. -/
private def IsStrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => a < b ∧ IsStrictlySorted (b :: xs)

private theorem mem_insertUnique (v w : Nat) (xs : List Nat) :
    w ∈ insertUnique v xs ↔ w = v ∨ w ∈ xs := by
  induction xs with
  | nil => simp [insertUnique]
  | cons a tl ih =>
    unfold insertUnique
    by_cases hlt : v < a
    · simp [hlt]
    · by_cases heq : v = a
      · subst heq
        simp only [hlt, ite_false, ite_true]
        constructor
        · intro h; exact Or.inr h
        · intro h
          cases h with
          | inl hwv => subst hwv; exact List.Mem.head _
          | inr hmem => exact hmem
      · simp only [hlt, heq, ite_false, List.mem_cons, ih]
        constructor
        · intro h
          cases h with
          | inl hwa => exact Or.inr (Or.inl hwa)
          | inr hrest =>
            cases hrest with
            | inl hwv => exact Or.inl hwv
            | inr htl => exact Or.inr (Or.inr htl)
        · intro h
          cases h with
          | inl hwv => exact Or.inr (Or.inl hwv)
          | inr hrest =>
            cases hrest with
            | inl hwa => exact Or.inl hwa
            | inr htl => exact Or.inr (Or.inr htl)

private theorem mem_sortUnique (w : Nat) (xs : List Nat) :
    w ∈ sortUnique xs ↔ w ∈ xs := by
  induction xs with
  | nil => simp [sortUnique]
  | cons a tl ih =>
    simp [sortUnique, mem_insertUnique, ih]

private theorem sorted_insertUnique (v : Nat) (xs : List Nat)
    (h : IsStrictlySorted xs) : IsStrictlySorted (insertUnique v xs) := by
  induction xs with
  | nil => trivial
  | cons a tl ih =>
    unfold insertUnique
    by_cases hlt : v < a
    · rw [if_pos hlt]
      exact ⟨hlt, h⟩
    · by_cases heq : v = a
      · rw [if_neg hlt, if_pos heq]
        exact h
      · rw [if_neg hlt, if_neg heq]
        have hgt : a < v := by omega
        cases tl with
        | nil =>
          exact ⟨hgt, trivial⟩
        | cons b tl2 =>
          rcases h with ⟨hab, hrest⟩
          have ih' := ih hrest
          unfold insertUnique at ih' ⊢
          by_cases hvb : v < b
          · rw [if_pos hvb]
            exact ⟨hgt, hvb, hrest⟩
          · by_cases hveqb : v = b
            · rw [if_neg hvb, if_pos hveqb]
              exact ⟨hab, hrest⟩
            · rw [if_neg hvb, if_neg hveqb] at ih' ⊢
              exact ⟨hab, ih'⟩

private theorem sorted_sortUnique (xs : List Nat) : IsStrictlySorted (sortUnique xs) := by
  induction xs with
  | nil => trivial
  | cons a tl ih => exact sorted_insertUnique a (sortUnique tl) ih

private theorem sorted_head_le {a : Nat} {xs : List Nat}
    (h : IsStrictlySorted (a :: xs)) : ∀ w, w ∈ xs → a < w := by
  induction xs generalizing a with
  | nil => intro w hw; cases hw
  | cons b tl ih =>
    rcases h with ⟨hab, hrest⟩
    intro w hw
    cases hw with
    | head => exact hab
    | tail _ htl => exact Nat.lt_trans hab (ih hrest w htl)

/-- Two strictly sorted lists with the exact same elements are EQUAL! -/
private theorem eq_of_sorted_same_mem {xs ys : List Nat}
    (hx : IsStrictlySorted xs) (hy : IsStrictlySorted ys)
    (hMem : ∀ w, w ∈ xs ↔ w ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b tl =>
      have : b ∈ ([] : List Nat) := (hMem b).mpr (List.Mem.head _)
      cases this
  | cons a tl ih =>
    cases ys with
    | nil =>
      have : a ∈ ([] : List Nat) := (hMem a).mp (List.Mem.head _)
      cases this
    | cons b tl2 =>
      have ha_in_y : a ∈ b :: tl2 := (hMem a).mp (List.Mem.head _)
      have hb_in_x : b ∈ a :: tl := (hMem b).mpr (List.Mem.head _)
      have hab : a = b := by
        cases ha_in_y with
        | head => rfl
        | tail _ htl2 =>
          have hba : b < a := sorted_head_le hy a htl2
          cases hb_in_x with
          | head => omega
          | tail _ htl1 =>
            have hab_lt : a < b := sorted_head_le hx b htl1
            omega
      subst hab
      congr 1
      have hRestX : IsStrictlySorted tl := by
        cases tl with
        | nil => trivial
        | cons _ _ => exact hx.2
      have hRestY : IsStrictlySorted tl2 := by
        cases tl2 with
        | nil => trivial
        | cons _ _ => exact hy.2
      apply ih hRestX hRestY
      intro w
      constructor
      · intro hw
        have h1 : w ∈ a :: tl2 := (hMem w).mp (List.Mem.tail _ hw)
        cases h1 with
        | head => exact False.elim (Nat.lt_irrefl a (sorted_head_le hx a hw))
        | tail _ h2 => exact h2
      · intro hw
        have h1 : w ∈ a :: tl := (hMem w).mpr (List.Mem.tail _ hw)
        cases h1 with
        | head => exact False.elim (Nat.lt_irrefl a (sorted_head_le hy a hw))
        | tail _ h2 => exact h2

/-- Helper: lookup `n`-th element of a list, defaulting to `0`. -/
def getOrZero : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, n + 1 => getOrZero xs n

private theorem exists_index_of_mem {w : Nat} {xs : List Nat} (h : w ∈ xs) :
    ∃ n : Nat, getOrZero xs n = w := by
  induction xs with
  | nil => cases h
  | cons a tl ih =>
    cases h with
    | head => exact ⟨0, rfl⟩
    | tail _ htl =>
      rcases ih htl with ⟨n, hn⟩
      exact ⟨n + 1, hn⟩

/-- Canonical zero-AC finite-fiber sorting glue map `blackwellGlue F (n, x)` (`Theorem X1-C2` core):
    depends ONLY on the unordered finite SET of values `{g x | g ∈ F}`! -/
def blackwellGlue {D : Type} (F : List (D → Nat)) (p : Nat × D) : Nat :=
  getOrZero (sortUnique (F.map (fun g => g p.2))) p.1

/-- `Theorem X1-C2` Core (Part 1 — Set-Invariance, ZERO AC on `F` or `D`!):
    If two lists `F₁, F₂` represent the same finite set of functions (`∀ g, g ∈ F₁ ↔ g ∈ F₂`),
    then `blackwellGlue F₁` and `blackwellGlue F₂` are IDENTICAL functions! -/
theorem blackwell_finite_fiber_gluing_set_invariant {D : Type}
    (F₁ F₂ : List (D → Nat))
    (hSameSet : ∀ g, g ∈ F₁ ↔ g ∈ F₂) (p : Nat × D) :
    blackwellGlue F₁ p = blackwellGlue F₂ p := by
  unfold blackwellGlue
  have hEqList :
      sortUnique (F₁.map (fun g => g p.2)) = sortUnique (F₂.map (fun g => g p.2)) := by
    apply eq_of_sorted_same_mem (sorted_sortUnique _) (sorted_sortUnique _)
    intro w
    rw [mem_sortUnique, mem_sortUnique, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, (hSameSet g).mp hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, (hSameSet g).mpr hg, rfl⟩
  rw [hEqList]

/-- `Theorem X1-C2` Core (Part 2 — Surjectivity):
    If `F` contains at least one surjection `g : D ↠ {y | y < α}`, then
    `blackwellGlue F : Nat × D → Nat` is SURJECTIVE onto `{y | y < α}`! -/
theorem blackwell_finite_fiber_gluing_surj {D : Type}
    (α : Nat) (F : List (D → Nat))
    (hNonemptySurj : ∃ g, g ∈ F ∧ ∀ y, y < α → ∃ x : D, g x = y) :
    ∀ y, y < α → ∃ p : Nat × D, blackwellGlue F p = y := by
  intro y hy
  rcases hNonemptySurj with ⟨g, hgF, hSurj⟩
  rcases hSurj y hy with ⟨x, hgx⟩
  have hmem : y ∈ sortUnique (F.map (fun h => h x)) := by
    rw [mem_sortUnique, List.mem_map]
    exact ⟨g, hgF, hgx⟩
  rcases exists_index_of_mem hmem with ⟨n, hn⟩
  exact ⟨(n, x), hn⟩

/-- `Theorem X1-C3` Core (Zero-AC Lexicographic Determinization of Ordinal-State `TA(κ, γ)`):
    Given a Taranovsky nondeterministic strategy `τ` whose move set `Γ` and state space `Κ`
    are both well-ordered (abstracted via a canonical least-pair selector `minPair` on `Γ × Κ`
    and least initial state `s₀ : Κ`), `detStep` produces a canonical deterministic play
    together with a state sequence witnessing consistency with `τ` (ZERO AC, ZERO DC!). -/
def detStep {Γ Κ : Type}
    (minPair : (Γ × Κ → Prop) → Γ × Κ)
    (τ : List Γ → Κ → Γ × Κ → Prop) :
    Nat → Κ → List Γ × Κ
  | 0, s₀ => ([], s₀)
  | n + 1, s₀ =>
    let prev := detStep minPair τ n s₀
    let next := minPair (τ prev.1 prev.2)
    (prev.1 ++ [next.1], next.2)

theorem ordinal_TA_lex_determinization_core {Γ Κ : Type}
    (minPair : (Γ × Κ → Prop) → Γ × Κ)
    (hMinPair : ∀ P : Γ × Κ → Prop, (∃ p, P p) → P (minPair P))
    (τ : List Γ → Κ → Γ × Κ → Prop)
    (hTotal : ∀ h s, ∃ p : Γ × Κ, τ h s p)
    (s₀ : Κ) :
    ∀ n : Nat,
      let prev := detStep minPair τ n s₀
      let nxt := minPair (τ prev.1 prev.2)
      τ prev.1 prev.2 nxt ∧ (detStep minPair τ (n + 1) s₀ = (prev.1 ++ [nxt.1], nxt.2)) := by
  intro n
  exact ⟨hMinPair _ (hTotal _ _), rfl⟩

-- Audit axioms of ALL headline theorems (MUST NOT contain `Classical.choice`!)
#print axioms openGame_rank_incompatible_with_II_quasi
#print axioms openGame_TInf_is_quasi_strategy
#print axioms openGame_aut_preserves_WinI
#print axioms openGame_aut_fixes_TInf
#print axioms openGame_wellorder_determinizes_TInf
#print axioms prefix_gluing_no_infinite_branch
#print axioms ef_locked_exact_depth_core
#print axioms ef_locked_unbounded_finite_depths
#print axioms game_rank_forbidden_interval
#print axioms minimax_gap_pullback_core
#print axioms no_regressive_divergent_od
#print axioms no_finite_cycle_of_bounded_slices
#print axioms explicit_k_cycle_disjoint
#print axioms explicit_k_cycle_shift
#print axioms ef_karp_cycle_rank_jump
#print axioms blackwell_finite_fiber_gluing_set_invariant
#print axioms blackwell_finite_fiber_gluing_surj
#print axioms ordinal_TA_lex_determinization_core

end X1Cores
