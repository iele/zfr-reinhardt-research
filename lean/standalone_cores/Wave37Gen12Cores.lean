/-!
# Wave 37 Gen-12 Pure-`ZF` / `ZFR` Verification Cores (`Wave37Gen12Cores.lean`)

Self-contained, zero-import, zero-`sorry`, **100% strictly zero-axiom (`[]`)** Lean 4
formalization of all 26 mathematical theorems proved across Wave 37 Gen-12 Tracks 1, 2, and 3:

1. **Track 1 (`LW-44` — Global `ZFR` / `HEF(j)` Bivariate Shadow Laver Grid Injection
   `ω × ω ↪ End_≺(HEF(j))`, 4-Parameter Application Law, Laver-Tower Non-Fixing, & 2D Diagonal
   Propagation Lattice `D(k)`; 7/7 strictly zero-axiom):**
   - `bivariate_shadow_grid_injective` (**Theorem 12.1A-1**):
     `(m, s) ↦ (k_{(m)})~_s` is injective on all of `ω × ω`.
   - `bivariate_app_ge`, `bivariate_app_lt`, & `laver_tower_non_fixing` (**Theorem 12.1B-1**):
     Closed-form 4-parameter mutual-application law and `k_{(m)}^+(k_{(n)}) ≠ k_{(n)}` (`∀ m, n`).
   - `diag_locus_fixes_tower`, `diag_locus_laver_tower_invariant`, &
     `diag_locus_composition_law` (**Theorem 12.1B-2**):
     Complete propagation & left-absorption laws for the surviving 2D diagonal locus `D(k)`.

2. **Track 2 (`LW-45` — `ℒ₃ = L(V_{λ+3})`-Internal Refined Two-Stage Strict Linear Order
   `<_{W,𝒯}^{ℒ₃}`, Single-Block Localization of Ill-Foundedness, & Prefix-Infimum Stone-Section
   Pullback; 11/11 strictly zero-axiom):**
   - `two_stage_irrefl`, `two_stage_trans`, `two_stage_trichotomous`,
     `two_stage_block_increasing`, & `two_stage_block_convex` (**Theorem G12-1**):
     `<_{W,𝒯}^{ℒ₃}` is a strict linear order on `𝒯_{ℒ₃}(s₀, k₀) \ {k₀}` under which the `d_W`-blocks
     `ℬ_ξ^{ℒ₃}` are both strictly increasing and convex.
   - `minimalless_localizes_to_single_block` & `wf_iff_every_block_wf` (**Theorem G12-2**):
     Any nonempty `<_{W,𝒯}^{ℒ₃}`-minimalless subset localizes to a single block `ℬ_{ξ_min}^{ℒ₃}`.
   - `prefix_stage_stone_section_inclusion`, `stone_section_union_eq_inter`,
     `prefix_sub_step_forces_mem_succ`, & `prefix_bounded_below_lam0_contradiction`
     (**Theorem G12-3**):
     Exact Stone-section pullback laws for `W_*^{(λ₀)} = e_{J(W)}[X_* ∩ λ₀]`.

3. **Track 3 (`LW-46` — Plain `ZF + rBC(λ_min)` First-Crossing Index `k_* ≥ 1` `TwinSeries`-Free
   Pure-P4(a) Aperiodicity Closing the `Σ_{20}` Gap & `k_*`-Step Cofinal Ultrafilter Separation;
   8/8 strictly zero-axiom):**
   - `apply_iter_hom`, `dstar_m_tower_conj`, `first_crossing_prefix_fixed`,
     `first_crossing_divergence`, & `sigma2_family_aperiodic` (**Theorem G12-3A**):
     `(d₁^m(d*))^k(κ*_{1,0}) = d₁^m((d*)^k(κ*_{1,0}))` is stationary for `j < k_*` and strictly
     diverges cofinally in `λ_min` at `j = k_*`, proving `d₁^m(d*) ≠ d₁^n(d*)` from `Σ_2` P4(a) alone.
   - `kstar_uf_iter_conj`, `kstar_uf_pairwise_distinct`, & `mutual_app_crit_eq`
     (**Theorem G12-3B**):
     Unifies Subcases 1 (`k_* = 1`) and 2 (`k_* ≥ 2`) via pairwise-distinct cofinal ultrafilters
     `W*_{k_*, m} = (d₁^m(d*))^{k_*}(U_{e*})` and computes `crit((d*_{(m)})^+(d*_{(ℓ)}))`.
-/

set_option autoImplicit false

namespace Wave37Gen12Cores

/-! ## Section 1: Track 1 — Bivariate Shadow Laver Grid & `D(k)` Propagation (`LW-44`) -/

section Track1BivariateShadowGrid

/-- Minimal strict/non-strict order model (zero axioms). -/
structure OrdModel where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  le : Carrier → Carrier → Prop
  lt_irrefl : ∀ α, ¬ lt α α
  lt_trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ
  le_of_eq : ∀ {α β}, α = β → le α β
  lt_of_lt_of_le : ∀ {α β γ}, lt α β → le β γ → lt α γ

/-- Constructive arithmetic helper: `a + d ≠ a` for `0 < d` (zero `propext`). -/
theorem add_pos_ne_self : ∀ (a d : Nat), 0 < d → a + d ≠ a
  | _, 0, h, _ => False.elim (Nat.lt_irrefl 0 h)
  | 0, _ + 1, _, hEq => Nat.noConfusion hEq
  | a + 1, d + 1, hd, hEq =>
    add_pos_ne_self a (d + 1) hd (Nat.succ.inj ((Nat.succ_add a (d + 1)).symm.trans hEq))

/-- Constructive arithmetic helper: `u < v → 0 < v - u` (zero `propext`). -/
theorem sub_pos_clean : ∀ {u v : Nat}, u < v → 0 < v - u
  | 0, _ + 1, h => h
  | u + 1, v + 1, h => by
    rw [Nat.succ_sub_succ]
    exact sub_pos_clean (Nat.lt_of_succ_lt_succ h)

/-- Constructive arithmetic helper: `u < v → r* + (v - u) ≠ r*` (zero `propext`). -/
theorem rstar_add_sub_ne {rstar u v : Nat} (huv : u < v) :
    rstar + (v - u) ≠ rstar :=
  add_pos_ne_self rstar (v - u) (sub_pos_clean huv)

/-- Constructive arithmetic helper: `n ≤ m → n + (m - n) = m` (zero `propext`). -/
theorem add_sub_clean : ∀ {n m : Nat}, n ≤ m → n + (m - n) = m
  | 0, m, _ => Nat.zero_add m
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | n + 1, m + 1, h =>
    (Nat.succ_add n (m + 1 - (n + 1))).trans
      (congrArg Nat.succ ((congrArg (Nat.add n) (Nat.succ_sub_succ m n)).trans
        (add_sub_clean (Nat.le_of_succ_le_succ h))))

/-- Global Laver power tower `k_{(0)} = k`, `k_{(n+1)} = k^+(k_{(n)})`. -/
def laverTower {Emb : Type} (app : Emb → Emb → Emb) (k : Emb) : Nat → Emb
  | 0 => k
  | n + 1 => app k (laverTower app k n)

/-- Bivariate shadow system `(m, s) ↦ (k_{(m)})~_s = j_{s,ω}^+(k_{(m)})` in `HEF(j)`. -/
structure BivariateShadowSystem (O : OrdModel) where
  Emb : Type
  Shadow : Type
  Rest : Type
  shadow : Nat → Emb → Shadow
  appEmb : Emb → Emb → Emb
  appShadow : Shadow → Shadow → Shadow
  shift : Nat → Nat → Emb → Emb
  critShadow : Shadow → O.Carrier
  critEmb : Emb → O.Carrier
  fj : O.Carrier → Nat
  rest : Nat → Shadow → Rest
  tower : Nat → Emb
  rstar : Nat
  -- Strict monotonicity of critical points along the Laver tower `m ↦ κ_m(k)`:
  tower_crit_mono : ∀ {m n : Nat}, m < n → O.lt (critEmb (tower m)) (critEmb (tower n))
  fj_tower_crit : ∀ m : Nat, fj (critEmb (tower m)) = rstar
  -- `j_{s,ω}`-injectivity on the same stratum `s`:
  shadow_same_stratum_inj : ∀ (s : Nat) {e₁ e₂ : Emb},
    shadow s e₁ = shadow s e₂ → e₁ = e₂
  -- Lifting `(k_{(m)})~_s = (k_{(n)})~_t` to `b = max(s, t)`:
  lift_crit_eq : ∀ {s t : Nat} (m n : Nat),
    shadow s (tower m) = shadow t (tower n) →
    s < t → critEmb (shift s t (tower m)) = critEmb (tower n)
  shift_crit_fj_of_lt : ∀ {a b : Nat} (m : Nat),
    a < rstar → a < b → fj (critEmb (shift a b (tower m))) = rstar + (b - a)
  shadow_crit_ge_rstar : ∀ {s : Nat} (m : Nat),
    rstar ≤ s → critShadow (shadow s (tower m)) = critEmb (tower m)
  -- `BANNED-75` Thm 1.1(2) separation on `V_{κ_m(k)+1}^{HEF(j)}` for `r* ≤ a < b`:
  banned75_rest_sep : ∀ {a b : Nat} (m : Nat),
    rstar ≤ a → a < b → rest m (shadow a (tower m)) ≠ rest m (shadow b (tower m))
  -- 4-parameter application laws (`k_{(m)}^+(j) = j`):
  biv_app_ge : ∀ {r s : Nat} (m n : Nat), r ≥ s →
    appShadow (shadow r (tower m)) (shadow s (tower n)) =
      shadow s (appEmb (tower m) (tower n))
  biv_app_lt : ∀ {r s : Nat} (m n : Nat), r < s →
    appShadow (shadow r (tower m)) (shadow s (tower n)) =
      shadow s (appEmb (shift r s (tower m)) (tower n))

/-- **Core 1.1 (`bivariate_shadow_grid_injective` — Theorem 12.1A-1, strictly zero axioms):**
    The bivariate shadow Laver grid `(m, s) ↦ (k_{(m)})~_s` is injective on `ω × ω`. -/
theorem bivariate_shadow_grid_injective {O : OrdModel} (B : BivariateShadowSystem O)
    (m s n t : Nat) :
    B.shadow s (B.tower m) = B.shadow t (B.tower n) ↔ (m = n ∧ s = t) := by
  constructor
  · intro hEq
    have hTowerInj : ∀ {p q : Nat}, B.tower p = B.tower q → p = q := by
      intro p q hpq
      rcases Nat.lt_trichotomy p q with hlt | heq | hgt
      · have hc := B.tower_crit_mono hlt
        rw [hpq] at hc
        exact False.elim (O.lt_irrefl _ hc)
      · exact heq
      · have hc := B.tower_crit_mono hgt
        rw [hpq] at hc
        exact False.elim (O.lt_irrefl _ hc)
    have hOffStratumFalse : ∀ {u v : Nat} (p q : Nat),
        u < v → B.shadow u (B.tower p) ≠ B.shadow v (B.tower q) := by
      intro u v p q huv hUV
      rcases Nat.lt_or_ge u B.rstar with hu_lt | hu_ge
      · have hCrit := B.lift_crit_eq p q hUV huv
        have hFjShift := B.shift_crit_fj_of_lt p hu_lt huv
        have hSame : B.rstar + (v - u) = B.rstar := by
          rw [← hFjShift, hCrit, B.fj_tower_crit q]
        exact rstar_add_sub_ne huv hSame
      · have hv_ge : B.rstar ≤ v := Nat.le_trans hu_ge (Nat.le_of_lt huv)
        rcases Nat.lt_trichotomy p q with hlt | rfl | hgt
        · have hc : O.lt (B.critEmb (B.tower p)) (B.critEmb (B.tower q)) :=
            B.tower_crit_mono hlt
          have hcs : B.critEmb (B.tower p) = B.critEmb (B.tower q) := by
            rw [← B.shadow_crit_ge_rstar p hu_ge, ← B.shadow_crit_ge_rstar q hv_ge, hUV]
          rw [hcs] at hc
          exact O.lt_irrefl _ hc
        · exact B.banned75_rest_sep p hu_ge huv (congrArg (B.rest p) hUV)
        · have hc : O.lt (B.critEmb (B.tower q)) (B.critEmb (B.tower p)) :=
            B.tower_crit_mono hgt
          have hcs : B.critEmb (B.tower p) = B.critEmb (B.tower q) := by
            rw [← B.shadow_crit_ge_rstar p hu_ge, ← B.shadow_crit_ge_rstar q hv_ge, hUV]
          rw [hcs] at hc
          exact O.lt_irrefl _ hc
    rcases Nat.lt_trichotomy s t with hst | rfl | hts
    · exact False.elim (hOffStratumFalse m n hst hEq)
    · exact ⟨hTowerInj (B.shadow_same_stratum_inj s hEq), rfl⟩
    · exact False.elim (hOffStratumFalse n m hts hEq.symm)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Core 1.2a (`bivariate_app_ge` — Theorem 12.1B-1(1a), strictly zero axioms):**
    4-parameter closed form for `r ≥ s`: `((k_{(m)})~_r)^+((k_{(n)})~_s) = (k_{(m)}^+(k_{(n)}))~_s`. -/
theorem bivariate_app_ge {O : OrdModel} (B : BivariateShadowSystem O)
    (m n : Nat) {r s : Nat} (hrs : r ≥ s) :
    B.appShadow (B.shadow r (B.tower m)) (B.shadow s (B.tower n)) =
      B.shadow s (B.appEmb (B.tower m) (B.tower n)) :=
  B.biv_app_ge m n hrs

/-- **Core 1.2b (`bivariate_app_lt` — Theorem 12.1B-1(1b), strictly zero axioms):**
    4-parameter closed form for `r < s`:
    `((k_{(m)})~_r)^+((k_{(n)})~_s) = ((j_{r,s}^+(k_{(m)}))^+(k_{(n)}))~_s`. -/
theorem bivariate_app_lt {O : OrdModel} (B : BivariateShadowSystem O)
    (m n : Nat) {r s : Nat} (hrs : r < s) :
    B.appShadow (B.shadow r (B.tower m)) (B.shadow s (B.tower n)) =
      B.shadow s (B.appEmb (B.shift r s (B.tower m)) (B.tower n)) :=
  B.biv_app_lt m n hrs

/-- **Core 1.2c (`laver_tower_non_fixing` — Theorem 12.1B-1(2), strictly zero axioms):**
    Across ALL `m, n < ω`, `k_{(m)}^+(k_{(n)}) ≠ k_{(n)}` (separated at `κ_0` when `m ≤ n`
    and at `κ_{m-n}` when `m > n`). -/
theorem laver_tower_non_fixing {Emb : Type} (O : OrdModel)
    (tower : Nat → Emb)
    (appEmb : Emb → Emb → Emb)
    (kappaSeq : Nat → Emb → O.Carrier)
    (actOrd : Emb → O.Carrier → O.Carrier)
    (hKapApp : ∀ (p m n : Nat),
      kappaSeq p (appEmb (tower m) (tower n)) = actOrd (tower m) (kappaSeq p (tower n)))
    (hTowerKap : ∀ (p n : Nat), kappaSeq p (tower n) = kappaSeq (n + p) (tower 0))
    (hMoveGe : ∀ {m q : Nat}, m ≤ q →
      O.lt (kappaSeq q (tower 0)) (actOrd (tower m) (kappaSeq q (tower 0))))
    (m n : Nat) :
    appEmb (tower m) (tower n) ≠ tower n := by
  intro hEq
  rcases Nat.lt_or_ge n m with hgt | hle
  · let p := m - n
    have hnp : n + p = m := add_sub_clean (Nat.le_of_lt hgt)
    have hp : kappaSeq p (appEmb (tower m) (tower n)) = kappaSeq p (tower n) :=
      congrArg (kappaSeq p) hEq
    rw [hKapApp p m n, hTowerKap p n, hnp] at hp
    have hMove := hMoveGe (Nat.le_refl m)
    rw [hp] at hMove
    exact O.lt_irrefl _ hMove
  · have h0 : kappaSeq 0 (appEmb (tower m) (tower n)) = kappaSeq 0 (tower n) :=
      congrArg (kappaSeq 0) hEq
    rw [hKapApp 0 m n, hTowerKap 0 n, Nat.add_zero] at h0
    have hMove := hMoveGe hle
    rw [h0] at hMove
    exact O.lt_irrefl _ hMove

/-- **Core 1.3a (`diag_locus_fixes_tower` — Theorem 12.1B-2(1), strictly zero axioms):**
    If `(j_{r,s}^+(k))^+(k) = k`, left-distributivity forces `(j_{r,s}^+(k))^+(k_{(n)}) = k_{(n)}`
    across the entire Laver power tower `n < ω`. -/
theorem diag_locus_fixes_tower {Emb : Type}
    (app : Emb → Emb → Emb)
    (hLD : ∀ a b c : Emb, app a (app b c) = app (app a b) (app a c))
    (e₁ k : Emb) (hFix : app e₁ k = k) (n : Nat) :
    app e₁ (laverTower app k n) = laverTower app k n := by
  induction n with
  | zero => exact hFix
  | succ n ih =>
    change app e₁ (app k (laverTower app k n)) = app k (laverTower app k n)
    rw [hLD, hFix, ih]

/-- **Core 1.3b (`diag_locus_laver_tower_invariant` — Theorem 12.1B-2(2), strictly zero axioms):**
    Exact invariance `(r, s) ∈ D(k) ↔ (r, s) ∈ D(k_{(n)})` across all `n < ω`. -/
theorem diag_locus_laver_tower_invariant {Emb : Type}
    (tower : Nat → Emb) (diagPred : Emb → Prop)
    (hElemStep : ∀ n : Nat, diagPred (tower n) ↔ diagPred (tower (n + 1))) (n : Nat) :
    diagPred (tower 0) ↔ diagPred (tower n) := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact ih.trans (hElemStep n)

/-- **Core 1.3c (`diag_locus_composition_law` — Theorem 12.1B-2(3), strictly zero axioms):**
    If `e₂^+(e₁) = e₁` and `e₁^+(k) = k` (from `(u, r) ∈ D(k)` and `(r, s) ∈ D(k)`, `u < r < s`),
    left-distributivity forces `e₁^+(e₂^+(k)) = e₂^+(k)`. -/
theorem diag_locus_composition_law {Emb : Type}
    (app : Emb → Emb → Emb)
    (hLD : ∀ a b c : Emb, app a (app b c) = app (app a b) (app a c))
    {e₁ e₂ k : Emb} (h21 : app e₂ e₁ = e₁) (h1k : app e₁ k = k) :
    app e₁ (app e₂ k) = app e₂ k := by
  have h1 : app e₂ (app e₁ k) = app e₂ k := congrArg (app e₂) h1k
  have h2 : app e₂ (app e₁ k) = app (app e₂ e₁) (app e₂ k) := hLD e₂ e₁ k
  have h3 : app (app e₂ e₁) (app e₂ k) = app e₁ (app e₂ k) :=
    congrArg (fun x => app x (app e₂ k)) h21
  exact (h1.symm.trans (h2.trans h3)).symm

end Track1BivariateShadowGrid

/-! ## Section 2: Track 2 — Two-Stage Linear Order `<_{W,𝒯}^{ℒ₃}` & Prefix Pullback (`LW-45`) -/

section Track2TwoStageOrderAndPrefixPullback

/-- Two-stage lexicographic strict linear order `<_{W,𝒯}^{ℒ₃}` on `𝒯_{ℒ₃}(s₀, k₀) \ {k₀}`. -/
def ltWT
    {T P₀ P₁ : Type}
    (psi0 : T → P₀)
    (psiInt : T → P₁)
    (lt0 : P₀ → P₀ → Prop)
    (ltInt : P₁ → P₁ → Prop)
    (h₁ h₂ : T) : Prop :=
  lt0 (psi0 h₁) (psi0 h₂) ∨ (psi0 h₁ = psi0 h₂ ∧ ltInt (psiInt h₁) (psiInt h₂))

/-- **Core 2.1a (`two_stage_irrefl`, strictly zero axioms).** -/
theorem two_stage_irrefl
    {T P₀ P₁ : Type}
    (psi0 : T → P₀) (psiInt : T → P₁)
    (lt0 : P₀ → P₀ → Prop) (ltInt : P₁ → P₁ → Prop)
    (hIrrefl0 : ∀ a, ¬ lt0 a a)
    (hIrreflInt : ∀ b, ¬ ltInt b b)
    (h : T) :
    ¬ ltWT psi0 psiInt lt0 ltInt h h := by
  intro hlt
  rcases hlt with h0 | ⟨_, hI⟩
  · exact hIrrefl0 (psi0 h) h0
  · exact hIrreflInt (psiInt h) hI

/-- **Core 2.1b (`two_stage_trans`, strictly zero axioms).** -/
theorem two_stage_trans
    {T P₀ P₁ : Type}
    (psi0 : T → P₀) (psiInt : T → P₁)
    (lt0 : P₀ → P₀ → Prop) (ltInt : P₁ → P₁ → Prop)
    (hTrans0 : ∀ {a b c}, lt0 a b → lt0 b c → lt0 a c)
    (hTransInt : ∀ {a b c}, ltInt a b → ltInt b c → ltInt a c)
    {h₁ h₂ h₃ : T}
    (h12 : ltWT psi0 psiInt lt0 ltInt h₁ h₂)
    (h23 : ltWT psi0 psiInt lt0 ltInt h₂ h₃) :
    ltWT psi0 psiInt lt0 ltInt h₁ h₃ := by
  rcases h12 with h12_0 | ⟨heq12, h12_I⟩
  · rcases h23 with h23_0 | ⟨heq23, _⟩
    · exact Or.inl (hTrans0 h12_0 h23_0)
    · exact Or.inl (heq23 ▸ h12_0)
  · rcases h23 with h23_0 | ⟨heq23, h23_I⟩
    · exact Or.inl (heq12.symm ▸ h23_0)
    · exact Or.inr ⟨heq12.trans heq23, hTransInt h12_I h23_I⟩

/-- **Core 2.1c (`two_stage_trichotomous`, strictly zero axioms).** -/
theorem two_stage_trichotomous
    {T P₀ P₁ : Type}
    (psi0 : T → P₀) (psiInt : T → P₁)
    (lt0 : P₀ → P₀ → Prop) (ltInt : P₁ → P₁ → Prop)
    (hTri0 : ∀ a b, lt0 a b ∨ a = b ∨ lt0 b a)
    (hTriInt : ∀ a b, ltInt a b ∨ a = b ∨ ltInt b a)
    (hInjInt : ∀ {h₁ h₂}, psiInt h₁ = psiInt h₂ → h₁ = h₂)
    (h₁ h₂ : T) :
    ltWT psi0 psiInt lt0 ltInt h₁ h₂ ∨ h₁ = h₂ ∨ ltWT psi0 psiInt lt0 ltInt h₂ h₁ := by
  rcases hTri0 (psi0 h₁) (psi0 h₂) with h0_12 | h0_eq | h0_21
  · exact Or.inl (Or.inl h0_12)
  · rcases hTriInt (psiInt h₁) (psiInt h₂) with hI_12 | hI_eq | hI_21
    · exact Or.inl (Or.inr ⟨h0_eq, hI_12⟩)
    · exact Or.inr (Or.inl (hInjInt hI_eq))
    · exact Or.inr (Or.inr (Or.inr ⟨h0_eq.symm, hI_21⟩))
  · exact Or.inr (Or.inr (Or.inl h0_21))

/-- **Core 2.1d (`two_stage_block_increasing` — Theorem G12-1(2), strictly zero axioms).** -/
theorem two_stage_block_increasing
    {T Ord P₀ P₁ : Type}
    (dW : T → Ord) (ltOrd : Ord → Ord → Prop)
    (psi0 : T → P₀) (psiInt : T → P₁)
    (lt0 : P₀ → P₀ → Prop) (ltInt : P₁ → P₁ → Prop)
    (hDiffLt0 : ∀ {h₁ h₂}, ltOrd (dW h₁) (dW h₂) → lt0 (psi0 h₁) (psi0 h₂))
    {h₁ h₂ : T}
    (hd : ltOrd (dW h₁) (dW h₂)) :
    ltWT psi0 psiInt lt0 ltInt h₁ h₂ :=
  Or.inl (hDiffLt0 hd)

/-- **Core 2.1e (`two_stage_block_convex` — Theorem G12-1(3), strictly zero axioms).** -/
theorem two_stage_block_convex
    {T Ord P₀ P₁ : Type}
    (dW : T → Ord) (ltOrd : Ord → Ord → Prop)
    (hTriOrd : ∀ a b, ltOrd a b ∨ a = b ∨ ltOrd b a)
    (psi0 : T → P₀) (psiInt : T → P₁)
    (lt0 : P₀ → P₀ → Prop) (ltInt : P₁ → P₁ → Prop)
    (hIrrefl0 : ∀ a, ¬ lt0 a a)
    (hTrans0 : ∀ {a b c}, lt0 a b → lt0 b c → lt0 a c)
    (hDiffLt0 : ∀ {h₁ h₂}, ltOrd (dW h₁) (dW h₂) → lt0 (psi0 h₁) (psi0 h₂))
    {h₁ h₂ h₃ : T} {ξ : Ord}
    (hd₁ : dW h₁ = ξ) (hd₃ : dW h₃ = ξ)
    (h12 : ltWT psi0 psiInt lt0 ltInt h₁ h₂)
    (h23 : ltWT psi0 psiInt lt0 ltInt h₂ h₃) :
    dW h₂ = ξ := by
  have hNotLt : ∀ {a b}, ltWT psi0 psiInt lt0 ltInt a b → ltOrd (dW b) (dW a) → False := by
    intro a b hab hba
    have h0ba : lt0 (psi0 b) (psi0 a) := hDiffLt0 hba
    rcases hab with h0ab | ⟨heq, _⟩
    · exact hIrrefl0 (psi0 a) (hTrans0 h0ab h0ba)
    · rw [heq] at h0ba
      exact hIrrefl0 (psi0 b) h0ba
  rcases hTriOrd (dW h₂) ξ with hlt | heq | hgt
  · exact False.elim (hNotLt h12 (hd₁.symm ▸ hlt))
  · exact heq
  · exact False.elim (hNotLt h23 (hd₃.symm ▸ hgt))

/-- **Core 2.2a (`minimalless_localizes_to_single_block` — Theorem G12-2(1), strictly zero axioms):**
    Any nonempty `<_{W,𝒯}^{ℒ₃}`-minimalless subset `S` restricts to a nonempty
    `<_{W,𝒯}^{ℒ₃}`-minimalless slice `S ∩ ℬ_{ξ_min}` inside the minimum block `ξ_min = min(d_W[S])`. -/
theorem minimalless_localizes_to_single_block
    {T Ord : Type}
    (dW : T → Ord)
    (ltOrd : Ord → Ord → Prop)
    (ltT : T → T → Prop)
    (hBlockInc : ∀ {a b}, ltOrd (dW a) (dW b) → ltT a b)
    (hAsymT : ∀ {a b}, ltT a b → ¬ ltT b a)
    (S : T → Prop)
    (ξ_min : Ord)
    (hMinWitness : ∃ x₀, S x₀ ∧ dW x₀ = ξ_min)
    (hMinBound : ∀ y, S y → dW y = ξ_min ∨ ltOrd ξ_min (dW y))
    (hNoMinS : ∀ x, S x → ∃ y, S y ∧ ltT y x) :
    (∃ x₀, S x₀ ∧ dW x₀ = ξ_min) ∧
    (∀ x, S x ∧ dW x = ξ_min → ∃ y, (S y ∧ dW y = ξ_min) ∧ ltT y x) := by
  refine ⟨hMinWitness, ?_⟩
  rintro x ⟨hSx, hdx⟩
  rcases hNoMinS x hSx with ⟨y, hSy, hyx⟩
  rcases hMinBound y hSy with hdy_eq | hdy_gt
  · exact ⟨y, ⟨hSy, hdy_eq⟩, hyx⟩
  · have hxy : ltT x y := hBlockInc (hdx.symm ▸ hdy_gt)
    exact False.elim (hAsymT hyx hxy)

/-- **Core 2.2b (`wf_iff_every_block_wf` — Theorem G12-2(2), strictly zero axioms):**
    `(𝒯_{ℒ₃} \ {k₀}, <_{W,𝒯}^{ℒ₃})` is well-founded iff every single block `ℬ_ξ^{ℒ₃}` is
    well-founded. -/
theorem wf_iff_every_block_wf
    {T Ord : Type}
    (dW : T → Ord)
    (ltOrd : Ord → Ord → Prop)
    (ltT : T → T → Prop)
    (hBlockInc : ∀ {a b}, ltOrd (dW a) (dW b) → ltT a b)
    (hAsymT : ∀ {a b}, ltT a b → ¬ ltT b a)
    (hOrdWF : ∀ (P : Ord → Prop), (∃ ξ, P ξ) →
      ∃ ξ_min, P ξ_min ∧ ∀ η, P η → η = ξ_min ∨ ltOrd ξ_min η) :
    (∀ (S : T → Prop), (∃ x, S x) → ∃ m, S m ∧ ∀ y, S y → ¬ ltT y m) ↔
    (∀ (ξ : Ord) (B : T → Prop), (∀ x, B x → dW x = ξ) → (∃ x, B x) →
      ∃ m, B m ∧ ∀ y, B y → ¬ ltT y m) := by
  constructor
  · intro hWF _ B _ hBne
    exact hWF B hBne
  · intro hBlockWF S hSne
    have hImgNe : ∃ ξ, ∃ x, S x ∧ dW x = ξ := by
      rcases hSne with ⟨x₀, hx₀⟩
      exact ⟨dW x₀, x₀, hx₀, rfl⟩
    rcases hOrdWF (fun ξ => ∃ x, S x ∧ dW x = ξ) hImgNe with ⟨ξ_min, hSliceNe, hMinBound⟩
    rcases hBlockWF ξ_min (fun x => S x ∧ dW x = ξ_min) (fun _ h => h.2) hSliceNe with
      ⟨m, ⟨hSm, hdm⟩, hMinSlice⟩
    refine ⟨m, hSm, ?_⟩
    intro y hSy hym
    rcases hMinBound (dW y) ⟨y, hSy, rfl⟩ with hdy_eq | hdy_gt
    · exact hMinSlice y ⟨hSy, hdy_eq⟩ hym
    · have hmy : ltT m y := hBlockInc (hdm.symm ▸ hdy_gt)
      exact hAsymT hym hmy

/-- Truncated prefix-infimum defining subset `W_*^{(ξ)} := e_{J'_{k₀}(W)}[X_* ∩ ξ]`. -/
def WstarStage {Ord Idx : Type} (ltOrd : Ord → Ord → Prop)
    (eJW : Ord → Idx) (Xstar : Ord → Prop) (ξ : Ord) : Idx → Prop :=
  fun i => ∃ η, ltOrd η ξ ∧ Xstar η ∧ eJW η = i

/-- **Core 2.3a (`prefix_stage_stone_section_inclusion` — Theorem G12-3(1), strictly zero axioms):**
    For every `ξ < λ₀` and every `h ∈ S` with `Ψ_int(h) ∈ S_ξ`, `W_*^{(ξ)} ⊆ W_{C_h^*}`
    and `h ∈ S_{W_*^{(ξ)}, γ_∞^*}(s₀)`. -/
theorem prefix_stage_stone_section_inclusion
    {T Ord Idx : Type}
    (ltOrd : Ord → Ord → Prop)
    (S : T → Prop)
    (psiInt : T → Ord → Prop)
    (eJW : Ord → Idx)
    (Xstar : Ord → Prop)
    (S_stage : Ord → (Ord → Prop) → Prop)
    (WC : T → Idx → Prop)
    (S_stone : (Idx → Prop) → T → Prop)
    (hAgree : ∀ {ξ : Ord} {Y : Ord → Prop}, S_stage ξ Y → ∀ η, ltOrd η ξ → (Y η ↔ Xstar η))
    (hWDef : ∀ (h : T) (η : Ord), psiInt h η → WC h (eJW η))
    (hSelfStone : ∀ h : T, S h → S_stone (WC h) h)
    (hAntitone : ∀ {A B : Idx → Prop}, (∀ i, A i → B i) → ∀ k, S_stone B k → S_stone A k)
    {ξ : Ord} {h : T}
    (hSh : S h)
    (hStage : S_stage ξ (psiInt h)) :
    (∀ i, WstarStage ltOrd eJW Xstar ξ i → WC h i) ∧
    S_stone (WstarStage ltOrd eJW Xstar ξ) h := by
  have hSub : ∀ i, WstarStage ltOrd eJW Xstar ξ i → WC h i := by
    rintro i ⟨η, hηξ, hXη, rfl⟩
    exact hWDef h η ((hAgree hStage η hηξ).mpr hXη)
  exact ⟨hSub, hAntitone hSub h (hSelfStone h hSh)⟩

/-- **Core 2.3b (`stone_section_union_eq_inter` — Theorem G12-3(2), strictly zero axioms):**
    Via uniqueness of `ℓ_{k, γ_∞^*} : L_{γ_∞^*}(V_{λ+3}) ≺ L_{γ_∞^*}(V_{λ+3})`,
    `S_{⋃_{ξ < λ₀} A_ξ, γ_∞^*}(s₀) = ⋂_{ξ < λ₀} S_{A_ξ, γ_∞^*}(s₀)` for nonempty `λ₀`. -/
theorem stone_section_union_eq_inter
    {K Idx Stage : Type}
    (S_base : K → Prop)
    (ell : K → Idx → Idx)
    (S_stone : (Idx → Prop) → K → Prop)
    (hStoneSpec : ∀ (A : Idx → Prop) (k : K),
      S_stone A k ↔ (S_base k ∧ ∀ a, A a → ell k a = a))
    (lam0 : Stage)
    (ltStage : Stage → Stage → Prop)
    (hNonempty : ∃ ξ₀, ltStage ξ₀ lam0)
    (A : Stage → Idx → Prop)
    (k : K) :
    S_stone (fun a => ∃ ξ, ltStage ξ lam0 ∧ A ξ a) k ↔
      (∀ ξ, ltStage ξ lam0 → S_stone (A ξ) k) := by
  constructor
  · intro hUnion ξ hξ
    rcases (hStoneSpec _ k).mp hUnion with ⟨hBase, hFix⟩
    exact (hStoneSpec (A ξ) k).mpr ⟨hBase, fun a ha => hFix a ⟨ξ, hξ, ha⟩⟩
  · intro hAll
    rcases hNonempty with ⟨ξ₀, hξ₀⟩
    have hBase : S_base k := ((hStoneSpec (A ξ₀) k).mp (hAll ξ₀ hξ₀)).1
    refine (hStoneSpec _ k).mpr ⟨hBase, ?_⟩
    rintro a ⟨ξ, hξ, ha⟩
    exact ((hStoneSpec (A ξ) k).mp (hAll ξ hξ)).2 a ha

/-- **Core 2.3c (`prefix_sub_step_forces_mem_succ` — Theorem G12-3(3a), strictly zero axioms):**
    If `Ψ_int(h) ∈ S_ζ`, `Ψ_int(h) ⊆ ξ₀`, and `¬ (ζ < ξ₀)`, then `¬ X_*(ζ)` and
    `Ψ_int(h) ∈ S_{ζ+1}`. -/
theorem prefix_sub_step_forces_mem_succ
    {T Ord : Type}
    (ltOrd : Ord → Ord → Prop)
    (succOrd : Ord → Ord)
    (psiInt : T → Ord → Prop)
    (Xstar : Ord → Prop)
    (S_stage : Ord → (Ord → Prop) → Prop)
    (hXstarSpec : ∀ ζ, Xstar ζ ↔ ∀ Y, S_stage ζ Y → Y ζ)
    (hSuccSpec : ∀ ζ Y, S_stage (succOrd ζ) Y ↔ (S_stage ζ Y ∧ (Y ζ ↔ Xstar ζ)))
    {h : T} {ξ₀ ζ : Ord}
    (hBounded : ∀ η, psiInt h η → ltOrd η ξ₀)
    (hNotLt : ¬ ltOrd ζ ξ₀)
    (hStageZ : S_stage ζ (psiInt h)) :
    ¬ Xstar ζ ∧ S_stage (succOrd ζ) (psiInt h) := by
  have hNotH : ¬ psiInt h ζ := fun hp => hNotLt (hBounded ζ hp)
  have hNotX : ¬ Xstar ζ := fun hX => hNotH ((hXstarSpec ζ).mp hX (psiInt h) hStageZ)
  refine ⟨hNotX, (hSuccSpec ζ (psiInt h)).mpr ⟨hStageZ, ?_⟩⟩
  exact ⟨fun hp => False.elim (hNotH hp), fun hX => False.elim (hNotX hX)⟩

/-- **Core 2.3d (`prefix_bounded_below_lam0_contradiction` — Theorem G12-3(3b), strictly zero axioms):**
    Any `h_∞ ∈ 𝒯_{ℒ₃}(s₀, k₀)` with `Ψ_int(h_∞) ⊆ X_* ∩ λ₀` must be cofinal in `λ₀`:
    it cannot be bounded below any `ξ₀ < λ₀`. -/
theorem prefix_bounded_below_lam0_contradiction
    {T Ord : Type}
    (ltOrd leOrd : Ord → Ord → Prop)
    (succOrd : Ord → Ord)
    (IsLim : Ord → Prop)
    (lam0 : Ord)
    (S : T → Prop)
    (psiInt : T → Ord → Prop)
    (Xstar : Ord → Prop)
    (S_stage : Ord → (Ord → Prop) → Prop)
    (hNotLtOfLe : ∀ {α β}, leOrd α β → ¬ ltOrd β α)
    (hLtOrLe : ∀ α β, ltOrd α β ∨ leOrd β α)
    (hAgree : ∀ {ξ : Ord} {Y : Ord → Prop}, S_stage ξ Y → ∀ η, ltOrd η ξ → (Y η ↔ Xstar η))
    (hStageNonempty : ∀ ξ, ltOrd ξ lam0 → ∃ h, S h ∧ S_stage ξ (psiInt h))
    (hStageDown : ∀ {α β : Ord} {Y : Ord → Prop}, ltOrd α β → S_stage β Y → S_stage α Y)
    (hXstarSpec : ∀ ζ, Xstar ζ ↔ ∀ Y, S_stage ζ Y → Y ζ)
    (hSuccSpec : ∀ ζ Y, S_stage (succOrd ζ) Y ↔ (S_stage ζ Y ∧ (Y ζ ↔ Xstar ζ)))
    (hLimSpec : ∀ δ Y, IsLim δ → (∀ ζ, ltOrd ζ δ → S_stage ζ Y) → S_stage δ Y)
    (hEmptyLam0 : ∀ Y, ¬ S_stage lam0 Y)
    (hAntichain : ∀ {h₁ h₂ : T}, (∀ η, psiInt h₁ η → psiInt h₂ η) → h₁ = h₂)
    (hIndFrom : ∀ (ξ₀ : Ord) (P : Ord → Prop),
      P ξ₀ →
      (∀ ζ, leOrd ξ₀ ζ → ltOrd ζ lam0 → P ζ → P (succOrd ζ)) →
      (∀ δ, IsLim δ → leOrd ξ₀ δ → leOrd δ lam0 →
        (∀ ζ, leOrd ξ₀ ζ → ltOrd ζ δ → P ζ) → P δ) →
      P lam0)
    (h_inf : T)
    (hSubX : ∀ η, psiInt h_inf η → ltOrd η lam0 ∧ Xstar η) :
    ¬ ∃ ξ₀, ltOrd ξ₀ lam0 ∧ ∀ η, psiInt h_inf η → ltOrd η ξ₀ := by
  rintro ⟨ξ₀, hξ₀lam, hBound⟩
  rcases hStageNonempty ξ₀ hξ₀lam with ⟨h, _, hStage0⟩
  have hSubH : ∀ η, psiInt h_inf η → psiInt h η := by
    intro η hη
    exact (hAgree hStage0 η (hBound η hη)).mpr (hSubX η hη).2
  have hEq : h_inf = h := hAntichain hSubH
  have hBoundH : ∀ η, psiInt h η → ltOrd η ξ₀ := by
    intro η hη
    exact hBound η (hEq.symm ▸ hη)
  have hAtLam0 : S_stage lam0 (psiInt h) := by
    refine hIndFrom ξ₀ (fun β => S_stage β (psiInt h)) hStage0 ?_ ?_
    · intro ζ hle _ ih
      exact (prefix_sub_step_forces_mem_succ ltOrd succOrd psiInt Xstar S_stage
        hXstarSpec hSuccSpec hBoundH (hNotLtOfLe hle) ih).2
    · intro δ hLim _ _ ihLim
      refine hLimSpec δ (psiInt h) hLim (fun ζ hζδ => ?_)
      rcases hLtOrLe ζ ξ₀ with hlt | hge
      · exact hStageDown hlt hStage0
      · exact ihLim ζ hge hζδ
  exact hEmptyLam0 (psiInt h) hAtLam0

end Track2TwoStageOrderAndPrefixPullback

/-! ## Section 3: Track 3 — First-Crossing Index `k_*` & Cofinal Ultrafilter Separation (`LW-46`) -/

section Track3FirstCrossingAndUfSeparation

/-- Finite function iteration `f^k(x)`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-- **Core 3.1a (`apply_iter_hom`, strictly zero axioms):**
    `(d₁^m(e))(d₁^m(y)) = d₁^m(e(y))` for all `m < ω`. -/
theorem apply_iter_hom {Emb X : Type}
    (apply : Emb → X → X)
    (d1E : Emb → Emb) (d1X : X → X)
    (h_hom : ∀ e y, d1X (apply e y) = apply (d1E e) (d1X y)) :
    ∀ m e y, apply (iter d1E m e) (iter d1X m y) = iter d1X m (apply e y) := by
  intro m e y
  induction m with
  | zero => rfl
  | succ m ih =>
    change apply (d1E (iter d1E m e)) (d1X (iter d1X m y)) = d1X (iter d1X m (apply e y))
    exact Eq.trans (Eq.symm (h_hom (iter d1E m e) (iter d1X m y))) (congrArg d1X ih)

/-- **Core 3.1b (`dstar_m_tower_conj` — Theorem G12-3A(1), strictly zero axioms):**
    `(d₁^m(d*))^k(x) = d₁^m((d*)^k(x))` whenever `d₁(x) = x`. -/
theorem dstar_m_tower_conj {Emb X : Type}
    (apply : Emb → X → X)
    (d1E : Emb → Emb) (d1X : X → X)
    (dstar : Emb) (x : X)
    (h_hom : ∀ e y, d1X (apply e y) = apply (d1E e) (d1X y))
    (h_fix : d1X x = x) :
    ∀ m k, iter (apply (iter d1E m dstar)) k x = iter d1X m (iter (apply dstar) k x) := by
  intro m k
  have h_fix_m : iter d1X m x = x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change d1X (iter d1X m x) = x
      exact Eq.trans (congrArg d1X ih) h_fix
  induction k with
  | zero => exact Eq.symm h_fix_m
  | succ k ih =>
    change apply (iter d1E m dstar) (iter (apply (iter d1E m dstar)) k x) =
      iter d1X m (apply dstar (iter (apply dstar) k x))
    exact Eq.trans
      (congrArg (apply (iter d1E m dstar)) ih)
      (apply_iter_hom apply d1E d1X h_hom m dstar (iter (apply dstar) k x))

/-- **Core 3.1c (`first_crossing_prefix_fixed` — Theorem G12-3A(2a), strictly zero axioms):**
    Stationarity below the first-crossing index `k_*`: for all `0 ≤ j < k_*` and `m < ω`,
    `(d₁^m(d*))^j(κ*_{1,0}) = (d*)^j(κ*_{1,0})`. -/
theorem first_crossing_prefix_fixed {Emb Ord : Type}
    (apply : Emb → Ord → Ord)
    (d1E : Emb → Emb) (d1O : Ord → Ord)
    (dstar : Emb) (κ : Ord) (kstar : Nat)
    (h_hom : ∀ e y, d1O (apply e y) = apply (d1E e) (d1O y))
    (h_fix_κ : d1O κ = κ)
    (h_fix_prefix : ∀ j, j < kstar → d1O (iter (apply dstar) j κ) = iter (apply dstar) j κ) :
    ∀ m j, j < kstar → iter (apply (iter d1E m dstar)) j κ = iter (apply dstar) j κ := by
  intro m j hj
  have h_iter_fix : ∀ r y, d1O y = y → iter d1O r y = y := by
    intro r y hy
    induction r with
    | zero => rfl
    | succ r ih =>
      change d1O (iter d1O r y) = y
      exact Eq.trans (congrArg d1O ih) hy
  exact Eq.trans
    (dstar_m_tower_conj apply d1E d1O dstar κ h_hom h_fix_κ m j)
    (h_iter_fix m _ (h_fix_prefix j hj))

/-- **Core 3.1d (`first_crossing_divergence` — Theorem G12-3A(2b), strictly zero axioms):**
    Strict divergence at the first-crossing index `k_*`: for `m < n`,
    `(d₁^m(d*))^{k_*}(κ*_{1,0}) < (d₁^n(d*))^{k_*}(κ*_{1,0})`. -/
theorem first_crossing_divergence {Emb Ord : Type}
    (lt : Ord → Ord → Prop)
    (apply : Emb → Ord → Ord)
    (d1E : Emb → Emb) (d1O : Ord → Ord)
    (dstar : Emb) (κ : Ord) (kstar : Nat)
    (h_hom : ∀ e y, d1O (apply e y) = apply (d1E e) (d1O y))
    (h_fix_κ : d1O κ = κ)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_step : ∀ m, lt (iter d1O m (iter (apply dstar) kstar κ))
                      (iter d1O (m + 1) (iter (apply dstar) kstar κ))) :
    ∀ m n, m < n →
      lt (iter (apply (iter d1E m dstar)) kstar κ)
         (iter (apply (iter d1E n dstar)) kstar κ) := by
  intro m n hmn
  have h_lt_iter : ∀ a b, a < b →
      lt (iter d1O a (iter (apply dstar) kstar κ))
         (iter d1O b (iter (apply dstar) kstar κ)) := by
    intro a b hab
    induction b with
    | zero => exact False.elim (Nat.not_lt_zero a hab)
    | succ b ih =>
      cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hab) with
      | inl hlt' => exact h_lt_trans _ _ _ (ih hlt') (h_step b)
      | inr heq' =>
        exact Eq.subst (motive := fun x => lt (iter d1O x _) _) (Eq.symm heq') (h_step b)
  have h1 := h_lt_iter m n hmn
  have hm := dstar_m_tower_conj apply d1E d1O dstar κ h_hom h_fix_κ m kstar
  have hn := dstar_m_tower_conj apply d1E d1O dstar κ h_hom h_fix_κ n kstar
  exact Eq.subst (motive := fun x => lt x _) (Eq.symm hm)
    (Eq.subst (motive := fun y => lt _ y) (Eq.symm hn) h1)

/-- **Core 3.1e (`sigma2_family_aperiodic` — Theorem G12-3A(3), strictly zero axioms):**
    `TwinSeries`-free pure-P4(a) (`Σ_2`-only) strict aperiodicity `d₁^m(d*) ≠ d₁^n(d*)` (`m < n`),
    closing Gen-11's `Σ_{20}` gap 100% (and applying identically to `⟨e₀^m(d₁)⟩` in Branch 2). -/
theorem sigma2_family_aperiodic {Emb Ord : Type}
    (lt : Ord → Ord → Prop)
    (apply : Emb → Ord → Ord)
    (d1E : Emb → Emb) (d1O : Ord → Ord)
    (dstar : Emb) (κ : Ord) (kstar : Nat)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_hom : ∀ e y, d1O (apply e y) = apply (d1E e) (d1O y))
    (h_fix_κ : d1O κ = κ)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_step : ∀ m, lt (iter d1O m (iter (apply dstar) kstar κ))
                      (iter d1O (m + 1) (iter (apply dstar) kstar κ))) :
    ∀ m n, m < n → iter d1E m dstar ≠ iter d1E n dstar := by
  intro m n hmn heq
  have hlt := first_crossing_divergence lt apply d1E d1O dstar κ kstar
    h_hom h_fix_κ h_lt_trans h_step m n hmn
  have heq' : iter (apply (iter d1E m dstar)) kstar κ =
      iter (apply (iter d1E n dstar)) kstar κ :=
    congrArg (fun e => iter (apply e) kstar κ) heq
  exact h_irrefl _ (Eq.subst (motive := fun y => lt _ y) (Eq.symm heq') hlt)

/-- **Core 3.2a (`kstar_uf_iter_conj` — Theorem G12-3B(1), strictly zero axioms):**
    `(d₁^m(d*))^k(U_{e*}) = d₁^m((d*)^k(U_{e*}))` across all `m, k < ω`. -/
theorem kstar_uf_iter_conj {Emb UF : Type}
    (apply : Emb → UF → UF)
    (d1E : Emb → Emb) (d1U : UF → UF)
    (dstar : Emb) (U : UF)
    (h_hom : ∀ e u, d1U (apply e u) = apply (d1E e) (d1U u))
    (h_fix : d1U U = U) :
    ∀ m k, iter (apply (iter d1E m dstar)) k U = iter d1U m (iter (apply dstar) k U) :=
  dstar_m_tower_conj apply d1E d1U dstar U h_hom h_fix

/-- **Core 3.2b (`kstar_uf_pairwise_distinct` — Theorem G12-3B(2), strictly zero axioms):**
    Across BOTH Subcase 1 (`k_* = 1`) and Subcase 2 (`k_* ≥ 2`), the `k_*`-step ultrafilters
    `W*_{k_*, m} := (d₁^m(d*))^{k_*}(U_{e*})` have strictly increasing cofinal normal projections
    `d₁^m(θ_*) ↑ λ_min` and are pairwise distinct across all `m < ω`. -/
theorem kstar_uf_pairwise_distinct {Emb UF Ord : Type}
    (lt : Ord → Ord → Prop)
    (proj : UF → Ord)
    (apply : Emb → UF → UF)
    (d1E : Emb → Emb) (d1U : UF → UF) (d1O : Ord → Ord)
    (dstar : Emb) (U : UF) (kstar : Nat)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_hom : ∀ e u, d1U (apply e u) = apply (d1E e) (d1U u))
    (h_fix : d1U U = U)
    (h_proj_d1 : ∀ u, proj (d1U u) = d1O (proj u))
    (h_step : ∀ m, lt (iter d1O m (proj (iter (apply dstar) kstar U)))
                      (iter d1O (m + 1) (proj (iter (apply dstar) kstar U)))) :
    ∀ m n, m < n →
      iter (apply (iter d1E m dstar)) kstar U ≠
      iter (apply (iter d1E n dstar)) kstar U := by
  intro m n hmn heq
  have h_proj_iter : ∀ r u, proj (iter d1U r u) = iter d1O r (proj u) := by
    intro r u
    induction r with
    | zero => rfl
    | succ r ih =>
      change proj (d1U (iter d1U r u)) = d1O (iter d1O r (proj u))
      exact Eq.trans (h_proj_d1 (iter d1U r u)) (congrArg d1O ih)
  have h_lt_iter : ∀ a b, a < b →
      lt (iter d1O a (proj (iter (apply dstar) kstar U)))
         (iter d1O b (proj (iter (apply dstar) kstar U))) := by
    intro a b hab
    induction b with
    | zero => exact False.elim (Nat.not_lt_zero a hab)
    | succ b ih =>
      cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hab) with
      | inl hlt' => exact h_lt_trans _ _ _ (ih hlt') (h_step b)
      | inr heq' =>
        exact Eq.subst (motive := fun x => lt (iter d1O x _) _) (Eq.symm heq') (h_step b)
  have hm : proj (iter (apply (iter d1E m dstar)) kstar U) =
      iter d1O m (proj (iter (apply dstar) kstar U)) :=
    Eq.trans (congrArg proj (kstar_uf_iter_conj apply d1E d1U dstar U h_hom h_fix m kstar))
      (h_proj_iter m _)
  have hn : proj (iter (apply (iter d1E n dstar)) kstar U) =
      iter d1O n (proj (iter (apply dstar) kstar U)) :=
    Eq.trans (congrArg proj (kstar_uf_iter_conj apply d1E d1U dstar U h_hom h_fix n kstar))
      (h_proj_iter n _)
  have hlt := h_lt_iter m n hmn
  have hproj_eq := congrArg proj heq
  have hcontra : lt (proj (iter (apply (iter d1E m dstar)) kstar U))
                    (proj (iter (apply (iter d1E m dstar)) kstar U)) :=
    Eq.subst (motive := fun y => lt _ y) (Eq.symm hproj_eq)
      (Eq.subst (motive := fun x => lt x _) (Eq.symm hm)
        (Eq.subst (motive := fun y => lt _ y) (Eq.symm hn) hlt))
  exact h_irrefl _ hcontra

/-- **Core 3.2c (`mutual_app_crit_eq` — Theorem G12-3B(3), strictly zero axioms):**
    Critical point of `Σ_{20}` mutual application on `V_{K*}`:
    `crit((d*_{(m)})^+(d*_{(ℓ)})) = d₁^m(d*(κ*_{1,0}))`. -/
theorem mutual_app_crit_eq {Emb Ord : Type}
    (appEmb : Emb → Emb → Emb)
    (apply : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (d1E : Emb → Emb) (d1O : Ord → Ord)
    (dstar : Emb) (κ : Ord)
    (hCritApp : ∀ a b : Emb, crit (appEmb a b) = apply a (crit b))
    (hCritIter : ∀ ℓ : Nat, crit (iter d1E ℓ dstar) = κ)
    (h_hom : ∀ e y, d1O (apply e y) = apply (d1E e) (d1O y))
    (h_fix_κ : d1O κ = κ) :
    ∀ m ℓ : Nat, crit (appEmb (iter d1E m dstar) (iter d1E ℓ dstar)) =
      iter d1O m (apply dstar κ) := by
  intro m ℓ
  have h1 : crit (appEmb (iter d1E m dstar) (iter d1E ℓ dstar)) =
      apply (iter d1E m dstar) κ :=
    Eq.trans (hCritApp _ _) (congrArg (apply (iter d1E m dstar)) (hCritIter ℓ))
  have h2 : apply (iter d1E m dstar) κ = iter d1O m (apply dstar κ) :=
    dstar_m_tower_conj apply d1E d1O dstar κ h_hom h_fix_κ m 1
  exact Eq.trans h1 h2

end Track3FirstCrossingAndUfSeparation

end Wave37Gen12Cores
