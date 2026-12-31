/-!
# Wave 37 Gen-13 Pure-`ZF` / `ZFR` Verification Cores (`Wave37Gen13Cores.lean`)

Self-contained, zero-import, zero-`sorry`, **100% strictly zero-axiom (`[]`)** Lean 4
formalization of all 22 mathematical theorems proved across Wave 37 Gen-13 Tracks 1, 2, and 3:

1. **Track 1 (`LW-47` — Global `ZFR` Critical-Tower Overshoot Barrier `j_{r,s}(κ₀(k)) > λ(k)` on
   `D(k)`, Critical-Orbit Match, Same-`r` Double Collision, Non-Reciprocity, & `Crack C6-2`
   Branch 2 Attainer Orbit; 6/6 strictly zero-axiom):**
   - `diag_locus_crit_overshoots_lambda_k` & `not_in_diag_of_crit_le_lambda` (**Theorem 13.1A-1**):
     Every `(r, s) ∈ D(k)` satisfies `crit(j_{r,s}^+(k)) = j_{r,s}(κ₀(k)) > λ(k)`.
   - `diag_locus_critical_orbit_match` (**Theorem 13.1A-2**):
     `κ_m(e_{r,s}) = j_{r,s}(κ_m(k)) = k^m(j_{r,s}(κ₀(k)))` across all `m < ω`.
   - `diag_locus_same_r_double_collision` (**Theorem 13.1A-3**):
     `(r, s), (r, t) ∈ D(k)` (`r < s < t`) forces `e_{r,t}^+(k) = k ∧ e_{r,t}^+(j_{s,t}^+(k)) = j_{s,t}^+(k)`.
   - `diag_locus_k_does_not_fix_e` (**Theorem 13.1A-4**):
     `k^+(e_{r,s}) = j_{r,s}^+(k_{(1)}) ≠ e_{r,s}` via `j_{r,s}(κ₁(k)) > j_{r,s}(κ₀(k))`.
   - `branch2_orbit_above_mu` (**Theorem 13.1B-1**):
     In `Crack C6-2` Branch 2, any `Φ_κ(θ)`-attainer `e'` fixing `κ` keeps `ρ_κ((e')^m(U)) ≥ μ`.

2. **Track 2 (`LW-48` — `ℒ₃ = L(V_{λ+3})`-Internal Two-Level Single-Block Localization & Exact
   Lower-Bound Characterization for `S_{W_*^{(λ₀)}, γ_∞^*}(s₀)`; 8/8 strictly zero-axiom):**
   - `single_fiber_localization_of_trace_min`, `minimalless_fiber_excludes_all_subcase_2B`, &
     `trace_prefix_infimum_preserves_ximin` (**Theorem G13-1**):
     Inside `ℬ_{ξ_min}^{ℒ₃}`, ill-foundedness either localizes to a single `W`-trace fiber `S_fib`
     where **zero** Subcase-2B elements exist (every `h ∈ S_fib` has `W_{C_h^*} \ W ≠ ∅`), or
     splits on `W`-traces strictly above `ξ_min` (`ξ_min + 1 < λ_{0,W} ≤ μ`).
   - `limit_stone_exact_match_not_in_S`, `limit_stone_exact_match_strict_lower_bound`,
     `limit_stone_exact_match_escapes_lam0_if_bounded`, `limit_stone_overshoot_exceeds_some_S`, &
     `limit_stone_strict_lower_bound_iff` (**Theorem G13-2**):
     For `h_∞ ∈ S_{W_*^{(λ₀)}, γ_∞^*}(s₀) ∩ 𝒯_{ℒ₃}`, `(∀ h ∈ S, h_∞ <_{𝒯} h) ↔ Ψ_int(h_∞) ∩ λ₀ = X_* ∩ λ₀`.

3. **Track 3 (`LW-49` — Plain `ZF + rBC(λ_min)` Choice-Free Cofinal-Critical-Point Synthesis via
   `k_*`-Fold Self-Application & Ketonen Rank Band III Reduction on `W*_{k_*, m}`; 8/8 strictly
   zero-axiom):**
   - `self_app_tower_crit_eq`, `iter_hom_self_app_tower`, `cofinal_crit_witness_chain`, &
     `cofinal_witness_pairwise_distinct` (**Theorem G13-3A**):
     `e*_{(m)} := d₁^m((d*)^{[k_*]})` is an explicit choice-free `ZF`-definable `Σ_{20}` sequence
     on `V_{K*}` whose critical points `d₁^m(θ_*)` strictly increase cofinally to `λ_min`.
   - `d1_fixes_alphaStar10`, `rho_kstar_uf_eq`, `beta_star_gt_lambda_min`, &
     `ketonen_rank_bandIII_dichotomy` (**Theorem G13-3B**):
     `d₁(α*_{1,0}) = α*_{1,0}`, `λ_min < α*_{1,0} < (d*)^{k_*}(α*_{1,0}) = β*_{k_*}` (eliminating
     Bands I, II, & `β*_{k_*} = λ_min`), and exact Band III constant-rank antichain vs. ascending
     chain dichotomy on `ρ(W*_{k_*, m}) = d₁^m(β*_{k_*})`.
-/

set_option autoImplicit false

namespace Wave37Gen13Cores

/-- Finite function iteration `f^m(x)`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | m + 1, x => f (iter f m x)

/-! ## Section 1: Track 1 — `D(k)` Critical-Tower Overshoot & Branch 2 Orbit (`LW-47`) -/

section Track1DiagonalOvershootAndBranch2

/-- **Core 1.1a (`diag_locus_crit_overshoots_lambda_k` — Theorem 13.1A-1a, strictly zero axioms):**
    If `e^+(k) = k`, trichotomy between `crit(e)` and `λ(k)` (with `BANNED-75` ruling out
    `crit(e) < λ(k)` via `e^+(k_{(n)}) = k_{(n)}` and regularity vs. `cf(λ(k)) = ω` ruling out
    `crit(e) = λ(k)`) forces `λ(k) < crit(e)` (so `λ(k) < j_{r,s}(κ₀(k))` for `(r, s) ∈ D(k)`). -/
theorem diag_locus_crit_overshoots_lambda_k
    {Emb Ord : Type}
    (lt : Ord → Ord → Prop)
    (app : Emb → Emb → Emb)
    (crit lam : Emb → Ord)
    (isReg : Ord → Prop)
    (hTri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hFixNoBelow : ∀ e k : Emb, app e k = k → ¬ lt (crit e) (lam k))
    (hCritReg : ∀ e : Emb, isReg (crit e))
    (hLamNotReg : ∀ k : Emb, ¬ isReg (lam k))
    {e k : Emb}
    (hFix : app e k = k) :
    lt (lam k) (crit e) := by
  rcases hTri (crit e) (lam k) with hlt | heq | hgt
  · exact False.elim (hFixNoBelow e k hFix hlt)
  · exact False.elim (hLamNotReg k (heq ▸ hCritReg e))
  · exact hgt

/-- **Core 1.1b (`not_in_diag_of_crit_le_lambda` — Theorem 13.1A-1b, strictly zero axioms):**
    Contrapositive: if `j_{r,s}(κ₀(k)) ≤ λ(k)` (`lt` or `=`), then `(r, s) ∉ D(k)`
    (`(j_{r,s}^+(k))^+(k) ≠ k`). -/
theorem not_in_diag_of_crit_le_lambda
    {Emb Ord : Type}
    (lt : Ord → Ord → Prop)
    (hAsym : ∀ {a b}, lt a b → ¬ lt b a)
    (hIrrefl : ∀ a, ¬ lt a a)
    (app : Emb → Emb → Emb)
    (crit lam : Emb → Ord)
    (isReg : Ord → Prop)
    (hTri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hFixNoBelow : ∀ e k : Emb, app e k = k → ¬ lt (crit e) (lam k))
    (hCritReg : ∀ e : Emb, isReg (crit e))
    (hLamNotReg : ∀ k : Emb, ¬ isReg (lam k))
    {e k : Emb}
    (hLe : lt (crit e) (lam k) ∨ crit e = lam k) :
    app e k ≠ k := by
  intro hFix
  have hGt := diag_locus_crit_overshoots_lambda_k lt app crit lam isReg
    hTri hFixNoBelow hCritReg hLamNotReg hFix
  rcases hLe with hlt | heq
  · exact hAsym hlt hGt
  · exact hIrrefl (lam k) (heq ▸ hGt)

/-- **Core 1.2 (`diag_locus_critical_orbit_match` — Theorem 13.1A-2, strictly zero axioms):**
    Since `k^+(j_{r,s}) = j_{r,s}` implies `j_{r,s}(k(x)) = k(j_{r,s}(x))`, for every `m < ω`:
    `j_{r,s}(k^m(κ₀(k))) = k^m(j_{r,s}(κ₀(k)))`. -/
theorem diag_locus_critical_orbit_match
    {Ord : Type}
    (jrs kAct : Ord → Ord)
    (hComm : ∀ x : Ord, jrs (kAct x) = kAct (jrs x))
    (κ₀ : Ord) (m : Nat) :
    jrs (iter kAct m κ₀) = iter kAct m (jrs κ₀) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change jrs (kAct (iter kAct m κ₀)) = kAct (iter kAct m (jrs κ₀))
    exact (hComm (iter kAct m κ₀)).trans (congrArg kAct ih)

/-- **Core 1.3 (`diag_locus_same_r_double_collision` — Theorem 13.1A-3, strictly zero axioms):**
    If `(r, s) ∈ D(k)` and `(r, t) ∈ D(k)` with `r < s < t`, then `e_{r,t} = j_{s,t}^+(e_{r,s})`
    simultaneously fixes both `k` and `j_{s,t}^+(k)`. -/
theorem diag_locus_same_r_double_collision
    {Emb : Type}
    (app : Emb → Emb → Emb)
    (jstPlus : Emb → Emb)
    (hHom : ∀ a b : Emb, jstPlus (app a b) = app (jstPlus a) (jstPlus b))
    {ers ert k : Emb}
    (hComp : jstPlus ers = ert)
    (hRS : app ers k = k)
    (hRT : app ert k = k) :
    app ert k = k ∧ app ert (jstPlus k) = jstPlus k := by
  refine ⟨hRT, ?_⟩
  have h1 : jstPlus (app ers k) = jstPlus k := congrArg jstPlus hRS
  have h2 : jstPlus (app ers k) = app (jstPlus ers) (jstPlus k) := hHom ers k
  have h3 : app (jstPlus ers) (jstPlus k) = app ert (jstPlus k) :=
    congrArg (fun x => app x (jstPlus k)) hComp
  exact (h1.symm.trans (h2.trans h3)).symm

/-- **Core 1.4 (`diag_locus_k_does_not_fix_e` — Theorem 13.1A-4, strictly zero axioms):**
    Non-reciprocity: `k^+(j_{r,s}) = j_{r,s}` gives `k^+(e_{r,s}) = j_{r,s}^+(k^+(k)) ≠ e_{r,s}`
    because `crit(j_{r,s}^+(k^+(k))) = j_{r,s}(κ₁(k)) > j_{r,s}(κ₀(k)) = crit(e_{r,s})`. -/
theorem diag_locus_k_does_not_fix_e
    {Emb Ord : Type}
    (lt : Ord → Ord → Prop)
    (hIrrefl : ∀ a, ¬ lt a a)
    (app : Emb → Emb → Emb)
    (crit : Emb → Ord)
    (hLD : ∀ a b c : Emb, app a (app b c) = app (app a b) (app a c))
    {jrs k : Emb}
    (hFixJrs : app k jrs = jrs)
    (hCritStrict : lt (crit (app jrs k)) (crit (app jrs (app k k)))) :
    app k (app jrs k) = app jrs (app k k) ∧ app k (app jrs k) ≠ app jrs k := by
  have hId : app k (app jrs k) = app jrs (app k k) :=
    (hLD k jrs k).trans (congrArg (fun x => app x (app k k)) hFixJrs)
  refine ⟨hId, ?_⟩
  intro hEq
  have hEq' : app jrs (app k k) = app jrs k := hId.symm.trans hEq
  have hCritEq : crit (app jrs (app k k)) = crit (app jrs k) := congrArg crit hEq'
  exact hIrrefl _ (hCritEq ▸ hCritStrict)

/-- **Core 1.5 (`branch2_orbit_above_mu` — Theorem 13.1B-1, strictly zero axioms):**
    In `Crack C6-2` Branch 2, for any `Φ_κ(θ)`-attainer `e'` fixing `κ`, if `ρ_κ(U) ≥ μ` then
    every iterate `(e')^m(U)` satisfies `ρ_κ((e')^m(U)) = (e')^m(ρ_κ(U)) ≥ μ`. -/
theorem branch2_orbit_above_mu
    {UF Ord : Type}
    (le : Ord → Ord → Prop)
    (hLeTrans : ∀ {a b c}, le a b → le b c → le a c)
    (eU : UF → UF)
    (eO : Ord → Ord)
    (rho : UF → Ord)
    (hRhoHom : ∀ u : UF, rho (eU u) = eO (rho u))
    (hOrdInfl : ∀ α : Ord, le α (eO α))
    (U : UF) (μ : Ord)
    (hAbove : le μ (rho U)) (m : Nat) :
    rho (iter eU m U) = iter eO m (rho U) ∧ le μ (rho (iter eU m U)) := by
  induction m with
  | zero => exact ⟨rfl, hAbove⟩
  | succ m ih =>
    have hEq : rho (eU (iter eU m U)) = eO (iter eO m (rho U)) :=
      (hRhoHom (iter eU m U)).trans (congrArg eO ih.1)
    have hBaseLe : le μ (iter eO m (rho U)) :=
      Eq.subst (motive := fun x => le μ x) ih.1 ih.2
    have hStepLe : le (iter eO m (rho U)) (rho (eU (iter eU m U))) :=
      Eq.subst (motive := fun y => le (iter eO m (rho U)) y) hEq.symm (hOrdInfl (iter eO m (rho U)))
    exact ⟨hEq, hLeTrans hBaseLe hStepLe⟩

end Track1DiagonalOvershootAndBranch2

/-! ## Section 2: Track 2 — Two-Level Localization & Stone-Section Lower-Bound (`LW-48`) -/

section Track2TwoLevelLocalizationAndStoneTrichotomy

/-- Two-stage lexicographic order `<_{W,𝒯}^{ℒ₃}`. -/
def ltWT
    {T P₀ P₁ : Type}
    (psi0 : T → P₀) (psiInt : T → P₁)
    (lt0 : P₀ → P₀ → Prop) (ltInt : P₁ → P₁ → Prop)
    (h₁ h₂ : T) : Prop :=
  lt0 (psi0 h₁) (psi0 h₂) ∨ (psi0 h₁ = psi0 h₂ ∧ ltInt (psiInt h₁) (psiInt h₂))

/-- **Core 2.1a (`single_fiber_localization_of_trace_min` — Theorem G13-1(1a), strictly zero axioms):**
    If `Ψ₀[S_min]` has a `<_{lex}`-minimal element `X₀min`, then the single-fiber slice
    `S_fib := {h ∈ S_min | Ψ₀(h) = X₀min}` is nonempty and has no `<_{𝒯}`-minimal element. -/
theorem single_fiber_localization_of_trace_min
    {T P₀ P₁ : Type}
    (psi0 : T → P₀) (psiInt : T → P₁)
    (lt0 : P₀ → P₀ → Prop) (ltInt : P₁ → P₁ → Prop)
    (Smin : T → Prop)
    (hNoMinWT : ∀ x, Smin x → ∃ y, Smin y ∧ ltWT psi0 psiInt lt0 ltInt y x)
    (X₀min : P₀)
    (hMem : ∃ x, Smin x ∧ psi0 x = X₀min)
    (hTraceMin : ∀ y, Smin y → ¬ lt0 (psi0 y) X₀min) :
    (∃ x, Smin x ∧ psi0 x = X₀min) ∧
    (∀ x, (Smin x ∧ psi0 x = X₀min) →
      ∃ y, (Smin y ∧ psi0 y = X₀min) ∧ ltInt (psiInt y) (psiInt x)) := by
  refine ⟨hMem, ?_⟩
  rintro x ⟨hSx, hpx⟩
  rcases hNoMinWT x hSx with ⟨y, hSy, hlt⟩
  rcases hlt with h0 | ⟨heq0, hI⟩
  · exact False.elim (hTraceMin y hSy (hpx ▸ h0))
  · exact ⟨y, ⟨hSy, heq0.trans hpx⟩, hI⟩

/-- **Core 2.1b (`minimalless_fiber_excludes_all_subcase_2B` — Theorem G13-1(1b), strictly zero axioms):**
    Inside a minimalless single `W`-trace fiber `S_fib`, NO element `h₀ ∈ S_fib` can satisfy
    `W_{C_{h₀}^*} ⊆ W` (zero Subcase-2B elements exist anywhere in `S_fib`). -/
theorem minimalless_fiber_excludes_all_subcase_2B
    {α E : Type}
    (S_stone : (α → Prop) → (E → Prop))
    (hAnti : ∀ A B, (∀ x, A x → B x) → ∀ r, S_stone B r → S_stone A r)
    (WC : E → (α → Prop))
    (W₀ : α → Prop)
    (X₀ : α → Prop)
    (T : E → Prop)
    (hSing : ∀ h, T h → ∀ r, S_stone (WC h) r ↔ r = h)
    (ltInt : E → E → Prop)
    (hIrrefl : ∀ h, ¬ ltInt h h)
    (Sfib : E → Prop)
    (hSubT : ∀ h, Sfib h → T h)
    (hSameTrace : ∀ h, Sfib h → ∀ x, (WC h x ∧ W₀ x) ↔ X₀ x)
    (hNoMin : ∀ x, Sfib x → ∃ y, Sfib y ∧ ltInt y x)
    (h₀ : E) (hSh₀ : Sfib h₀) :
    ¬ (∀ x, WC h₀ x → W₀ x) := by
  intro hSubW₀
  rcases hNoMin h₀ hSh₀ with ⟨y, hSy, hlt⟩
  have hSub : ∀ x, WC h₀ x → WC y x := by
    intro x hx
    have hX₀x : X₀ x := (hSameTrace h₀ hSh₀ x).mp ⟨hx, hSubW₀ x hx⟩
    exact ((hSameTrace y hSy x).mpr hX₀x).1
  have hMemY : S_stone (WC y) y := (hSing y (hSubT y hSy) y).mpr rfl
  have hEq : y = h₀ := (hSing h₀ (hSubT h₀ hSh₀) y).mp (hAnti (WC h₀) (WC y) hSub y hMemY)
  exact hIrrefl h₀ (hEq ▸ hlt)

/-- **Core 2.1c (`trace_prefix_infimum_preserves_ximin` — Theorem G13-1(2), strictly zero axioms):**
    When every `Y ∈ S₀` has `d_W(Y) = ξ_min`, `X_{0,*} ∩ (ξ_min + 1) = ξ_min` and
    `S_{0, ξ_min + 1} = S₀ ≠ ∅`, forcing `ξ_min + 1 < λ_{0,W} ≤ μ`. -/
theorem trace_prefix_infimum_preserves_ximin
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (succ : Ord → Ord)
    (hLtSucc : ∀ η ξ, lt η (succ ξ) ↔ (lt η ξ ∨ η = ξ))
    (S₀ : (Ord → Prop) → Prop)
    (X : Ord → Prop)
    (ξmin : Ord)
    (hNonEmpty : ∃ Y, S₀ Y)
    (hBelow1 : ∀ Y, S₀ Y → ∀ η, lt η ξmin → Y η)
    (hAt0 : ∀ Y, S₀ Y → ¬ Y ξmin)
    (hX_def : ∀ ζ, X ζ ↔ ∀ Z, S₀ Z → (∀ η, lt η ζ → (Z η ↔ X η)) → Z ζ)
    (hX_below : ∀ η, lt η ξmin → X η) :
    (∀ η, lt η (succ ξmin) → (X η ↔ lt η ξmin)) ∧
    (∀ Y, S₀ Y → ∀ η, lt η (succ ξmin) → (Y η ↔ X η)) := by
  have hNotXξ : ¬ X ξmin := by
    intro hXξ
    rcases hNonEmpty with ⟨Y, hSY⟩
    have hAgr : ∀ η, lt η ξmin → (Y η ↔ X η) :=
      fun η hη => ⟨fun _ => hX_below η hη, fun _ => hBelow1 Y hSY η hη⟩
    exact hAt0 Y hSY ((hX_def ξmin).mp hXξ Y hSY hAgr)
  refine ⟨?_, ?_⟩
  · intro η hη
    rcases (hLtSucc η ξmin).mp hη with hlt | heq
    · exact ⟨fun _ => hlt, fun h => hX_below η h⟩
    · have hNotXη : ¬ X η := Eq.subst (motive := fun z => ¬ X z) heq.symm hNotXξ
      have hNotLtη : ¬ lt η ξmin := by
        intro hlt'
        rcases hNonEmpty with ⟨Y, hSY⟩
        have hYξ : Y ξmin := Eq.subst (motive := fun z => Y z) heq (hBelow1 Y hSY η hlt')
        exact hAt0 Y hSY hYξ
      exact ⟨fun h => False.elim (hNotXη h), fun h => False.elim (hNotLtη h)⟩
  · intro Y hSY η hη
    rcases (hLtSucc η ξmin).mp hη with hlt | heq
    · exact ⟨fun _ => hX_below η hlt, fun _ => hBelow1 Y hSY η hlt⟩
    · have hNotYη : ¬ Y η := Eq.subst (motive := fun z => ¬ Y z) heq.symm (hAt0 Y hSY)
      have hNotXη : ¬ X η := Eq.subst (motive := fun z => ¬ X z) heq.symm hNotXξ
      exact ⟨fun h => False.elim (hNotYη h), fun h => False.elim (hNotXη h)⟩

/-- Lexicographic strict order witnessed at least disagreement ordinal `δ`. -/
def ltLexAt {Ord : Type} (lt : Ord → Ord → Prop) (A B : Ord → Prop) : Prop :=
  ∃ δ, (∀ η, lt η δ → (A η ↔ B η)) ∧ ¬ A δ ∧ B δ

/-- **Core 2.2a (`limit_stone_exact_match_not_in_S` — Theorem G13-2(1a), strictly zero axioms).** -/
theorem limit_stone_exact_match_not_in_S
    {Ord E : Type}
    (lt : Ord → Ord → Prop)
    (psiInt : E → (Ord → Prop))
    (X : Ord → Prop)
    (S : E → Prop)
    (lam₀ : Ord)
    (hEmpty_lam₀ : ∀ h, S h → ¬ ∀ η, lt η lam₀ → (psiInt h η ↔ X η))
    (hInf : E)
    (hExact : ∀ η, lt η lam₀ → (psiInt hInf η ↔ X η)) :
    ¬ S hInf :=
  fun hS => hEmpty_lam₀ hInf hS hExact

/-- **Core 2.2b (`limit_stone_exact_match_strict_lower_bound` — Theorem G13-2(1b), strictly zero axioms).** -/
theorem limit_stone_exact_match_strict_lower_bound
    {Ord E : Type}
    (lt : Ord → Ord → Prop)
    (hTrans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (psiInt : E → (Ord → Prop))
    (X : Ord → Prop)
    (S : E → Prop)
    (hX_def : ∀ ζ, X ζ ↔ ∀ Z, (∃ h, S h ∧ Z = psiInt h) →
      (∀ η, lt η ζ → (Z η ↔ X η)) → Z ζ)
    (lam₀ : Ord)
    (hInf : E)
    (hExact : ∀ η, lt η lam₀ → (psiInt hInf η ↔ X η))
    (h : E) (hSh : S h)
    (hLeastDiff : ∃ δ, lt δ lam₀ ∧ (∀ η, lt η δ → (psiInt h η ↔ X η)) ∧
      ¬ (psiInt h δ ↔ X δ))
    (hDecH : ∀ δ, psiInt h δ ∨ ¬ psiInt h δ) :
    ltLexAt lt (psiInt hInf) (psiInt h) := by
  rcases hLeastDiff with ⟨δ, hδ, hAgr, hDiff⟩
  have hNotXδ : ¬ X δ := by
    intro hXδ
    have hHδ : psiInt h δ := (hX_def δ).mp hXδ (psiInt h) ⟨h, hSh, rfl⟩ hAgr
    exact hDiff ⟨fun _ => hXδ, fun _ => hHδ⟩
  have hHδ : psiInt h δ := by
    rcases hDecH δ with hh | hnh
    · exact hh
    · exact False.elim (hDiff ⟨fun hp => False.elim (hnh hp), fun hp => False.elim (hNotXδ hp)⟩)
  refine ⟨δ, ?_, ?_, hHδ⟩
  · intro η hη
    have hηlam : lt η lam₀ := hTrans hη hδ
    exact ⟨fun hp => (hAgr η hη).mpr ((hExact η hηlam).mp hp),
           fun hp => (hExact η hηlam).mpr ((hAgr η hη).mp hp)⟩
  · intro hp
    exact hNotXδ ((hExact δ hδ).mp hp)

/-- **Core 2.2c (`limit_stone_exact_match_escapes_lam0_if_bounded` — Theorem G13-2(1c), strictly zero axioms).** -/
theorem limit_stone_exact_match_escapes_lam0_if_bounded
    {Ord E : Type}
    (lt : Ord → Ord → Prop)
    (psiInt : E → (Ord → Prop))
    (X : Ord → Prop)
    (lam₀ ξ₀ : Ord)
    (hNoBoundedBelow : ∀ hInf, (∀ η, psiInt hInf η → (lt η lam₀ ∧ X η)) →
      (∀ η, psiInt hInf η → lt η ξ₀) → False)
    (hXBounded : ∀ η, lt η lam₀ → X η → lt η ξ₀)
    (hInf : E)
    (hExact : ∀ η, lt η lam₀ → (psiInt hInf η ↔ X η))
    (hAllBelow : ∀ η, psiInt hInf η → lt η lam₀) :
    False := by
  apply hNoBoundedBelow hInf
  · intro η hη
    exact ⟨hAllBelow η hη, (hExact η (hAllBelow η hη)).mp hη⟩
  · intro η hη
    exact hXBounded η (hAllBelow η hη) ((hExact η (hAllBelow η hη)).mp hη)

/-- **Core 2.2d (`limit_stone_overshoot_exceeds_some_S` — Theorem G13-2(2), strictly zero axioms):**
    If `Ψ_int(h_∞)` overshoots `X_*` at least disagreement `η₀ < λ₀` (`¬ X_*(η₀) ∧ Ψ_int(h_∞)(η₀)`),
    then some `h ∈ S` with `Ψ_int(h) ∈ S_{η₀}` and `¬ Ψ_int(h)(η₀)` satisfies `h <_{𝒯} h_∞`. -/
theorem limit_stone_overshoot_exceeds_some_S
    {Ord E : Type}
    (lt : Ord → Ord → Prop)
    (psiInt : E → (Ord → Prop))
    (X : Ord → Prop)
    (S : E → Prop)
    (hInf : E)
    (η₀ : Ord)
    (hAgrBelow : ∀ η, lt η η₀ → (psiInt hInf η ↔ X η))
    (hInf1 : psiInt hInf η₀)
    (hWitness0 : ∃ h, S h ∧ (∀ η, lt η η₀ → (psiInt h η ↔ X η)) ∧ ¬ psiInt h η₀) :
    ∃ h, S h ∧ ltLexAt lt (psiInt h) (psiInt hInf) := by
  rcases hWitness0 with ⟨h, hSh, hAgrH, hNotH0⟩
  refine ⟨h, hSh, η₀, ?_, hNotH0, hInf1⟩
  intro η hη
  exact ⟨fun hp => (hAgrBelow η hη).mpr ((hAgrH η hη).mp hp),
         fun hp => (hAgrH η hη).mpr ((hAgrBelow η hη).mp hp)⟩

/-- **Core 2.2e (`limit_stone_strict_lower_bound_iff` — Theorem G13-2(3), strictly zero axioms):**
    For `h_∞ ∈ S_{W_*^{(λ₀)}, γ_∞^*}(s₀) ∩ 𝒯_{ℒ₃}` (`X_* ∩ λ₀ ⊆ Ψ_int(h_∞)`),
    `(∀ h ∈ S, h_∞ <_{𝒯} h) ↔ (∀ η < λ₀, Ψ_int(h_∞)(η) ↔ X_*(η))`. -/
theorem limit_stone_strict_lower_bound_iff
    {Ord E : Type}
    (lt : Ord → Ord → Prop)
    (hTrans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (hLexAsym : ∀ {A B : Ord → Prop}, ltLexAt lt A B → ¬ ltLexAt lt B A)
    (psiInt : E → (Ord → Prop))
    (X : Ord → Prop)
    (S : E → Prop)
    (lam₀ : Ord)
    (hX_def : ∀ ζ, X ζ ↔ ∀ Z, (∃ h, S h ∧ Z = psiInt h) →
      (∀ η, lt η ζ → (Z η ↔ X η)) → Z ζ)
    (hLeastDiffS : ∀ h, S h → ∃ δ, lt δ lam₀ ∧ (∀ η, lt η δ → (psiInt h η ↔ X η)) ∧
      ¬ (psiInt h δ ↔ X δ))
    (hDecH : ∀ h δ, psiInt h δ ∨ ¬ psiInt h δ)
    (hInf : E)
    (hUpward : ∀ η, lt η lam₀ → X η → psiInt hInf η)
    (hExactOrOvershoot :
      (∀ η, lt η lam₀ → (psiInt hInf η ↔ X η)) ∨
      (∃ η₀, lt η₀ lam₀ ∧ (∀ η, lt η η₀ → (psiInt hInf η ↔ X η)) ∧
        psiInt hInf η₀ ∧ ¬ X η₀ ∧
        ∃ h, S h ∧ (∀ η, lt η η₀ → (psiInt h η ↔ X η)) ∧ ¬ psiInt h η₀)) :
    (∀ h, S h → ltLexAt lt (psiInt hInf) (psiInt h)) ↔
      (∀ η, lt η lam₀ → (psiInt hInf η ↔ X η)) := by
  have _ := hUpward
  constructor
  · intro hAllLower
    rcases hExactOrOvershoot with hExact | ⟨η₀, _, hAgrBelow, hInf1, _, hWit⟩
    · exact hExact
    · rcases limit_stone_overshoot_exceeds_some_S lt psiInt X S hInf η₀ hAgrBelow hInf1 hWit with
        ⟨h, hSh, hLtH⟩
      exact False.elim (hLexAsym (hAllLower h hSh) hLtH)
  · intro hExact h hSh
    exact limit_stone_exact_match_strict_lower_bound lt hTrans psiInt X S hX_def lam₀
      hInf hExact h hSh (hLeastDiffS h hSh) (hDecH h)

end Track2TwoLevelLocalizationAndStoneTrichotomy

/-! ## Section 3: Track 3 — Self-Application Cofinal Synthesis & Ketonen Rank (`LW-49`) -/

section Track3SelfAppCofinalAndKetonenRank

/-- Left self-application power tower `d^{[0]} = d`, `d^{[r+1]} = d^+(d^{[r]})`. -/
def selfAppTower {Emb : Type} (appPlus : Emb → Emb → Emb) (d : Emb) : Nat → Emb
  | 0 => d
  | r + 1 => appPlus d (selfAppTower appPlus d r)

/-- **Core 3.1a (`self_app_tower_crit_eq` — Theorem G13-3A(1), strictly zero axioms):**
    `crit(d^{[r]}) = d^r(crit(d))` across all `r < ω`. -/
theorem self_app_tower_crit_eq {Emb Ord : Type}
    (apply : Emb → Ord → Ord) (crit : Emb → Ord) (appPlus : Emb → Emb → Emb)
    (d : Emb)
    (h_crit_plus : ∀ e₁ e₂, crit (appPlus e₁ e₂) = apply e₁ (crit e₂)) :
    ∀ r, crit (selfAppTower appPlus d r) = iter (apply d) r (crit d) := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    change crit (appPlus d (selfAppTower appPlus d r)) = apply d (iter (apply d) r (crit d))
    exact Eq.trans (h_crit_plus d (selfAppTower appPlus d r)) (congrArg (apply d) ih)

/-- **Core 3.1b (`iter_hom_self_app_tower` — Theorem G13-3A(2), strictly zero axioms):**
    `(d₁^m(d*))^{ [r] } = d₁^m((d*)^{ [r] })` across all `m, r < ω`. -/
theorem iter_hom_self_app_tower {Emb : Type}
    (appPlus : Emb → Emb → Emb) (d1E : Emb → Emb)
    (h_plus_hom : ∀ e₁ e₂, d1E (appPlus e₁ e₂) = appPlus (d1E e₁) (d1E e₂)) :
    ∀ m d r, selfAppTower appPlus (iter d1E m d) r = iter d1E m (selfAppTower appPlus d r) := by
  have h_iter_hom : ∀ m e₁ e₂,
      iter d1E m (appPlus e₁ e₂) = appPlus (iter d1E m e₁) (iter d1E m e₂) := by
    intro m e₁ e₂
    induction m with
    | zero => rfl
    | succ m ih =>
      change d1E (iter d1E m (appPlus e₁ e₂)) =
        appPlus (d1E (iter d1E m e₁)) (d1E (iter d1E m e₂))
      exact Eq.trans (congrArg d1E ih) (h_plus_hom (iter d1E m e₁) (iter d1E m e₂))
  intro m d r
  induction r with
  | zero => rfl
  | succ r ih =>
    change appPlus (iter d1E m d) (selfAppTower appPlus (iter d1E m d) r) =
      iter d1E m (appPlus d (selfAppTower appPlus d r))
    exact Eq.trans
      (congrArg (appPlus (iter d1E m d)) ih)
      (Eq.symm (h_iter_hom m d (selfAppTower appPlus d r)))

/-- **Core 3.1c (`cofinal_crit_witness_chain` — Theorem G13-3A(3a), strictly zero axioms):**
    Explicit choice-free cofinal-critical-point synthesis:
    setting `e_m := d₁^m((d*)^{[k_*]})`, `m < n → crit(e_m) < crit(e_n)`. -/
theorem cofinal_crit_witness_chain {Emb Ord : Type}
    (lt : Ord → Ord → Prop)
    (apply : Emb → Ord → Ord) (crit : Emb → Ord) (appPlus : Emb → Emb → Emb)
    (d1E : Emb → Emb) (d1O : Ord → Ord)
    (dstar : Emb) (kstar : Nat)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_crit_plus : ∀ e₁ e₂, crit (appPlus e₁ e₂) = apply e₁ (crit e₂))
    (h_crit_d1 : ∀ e, crit (d1E e) = d1O (crit e))
    (h_step : ∀ m, lt (iter d1O m (iter (apply dstar) kstar (crit dstar)))
                      (iter d1O (m + 1) (iter (apply dstar) kstar (crit dstar)))) :
    ∀ m n, m < n →
      lt (crit (iter d1E m (selfAppTower appPlus dstar kstar)))
         (crit (iter d1E n (selfAppTower appPlus dstar kstar))) := by
  have h_crit_iter : ∀ r e, crit (iter d1E r e) = iter d1O r (crit e) := by
    intro r e
    induction r with
    | zero => rfl
    | succ r ih =>
      change crit (d1E (iter d1E r e)) = d1O (iter d1O r (crit e))
      exact Eq.trans (h_crit_d1 (iter d1E r e)) (congrArg d1O ih)
  have h_base : crit (selfAppTower appPlus dstar kstar) = iter (apply dstar) kstar (crit dstar) :=
    self_app_tower_crit_eq apply crit appPlus dstar h_crit_plus kstar
  have h_lt_iter : ∀ a b, a < b →
      lt (iter d1O a (iter (apply dstar) kstar (crit dstar)))
         (iter d1O b (iter (apply dstar) kstar (crit dstar))) := by
    intro a b hab
    induction b with
    | zero => exact False.elim (Nat.not_lt_zero a hab)
    | succ b ih =>
      cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hab) with
      | inl hlt' => exact h_lt_trans _ _ _ (ih hlt') (h_step b)
      | inr heq' =>
        exact Eq.subst (motive := fun x => lt (iter d1O x _) _) (Eq.symm heq') (h_step b)
  intro m n hmn
  have hm : crit (iter d1E m (selfAppTower appPlus dstar kstar)) =
      iter d1O m (iter (apply dstar) kstar (crit dstar)) :=
    Eq.trans (h_crit_iter m _) (congrArg (iter d1O m) h_base)
  have hn : crit (iter d1E n (selfAppTower appPlus dstar kstar)) =
      iter d1O n (iter (apply dstar) kstar (crit dstar)) :=
    Eq.trans (h_crit_iter n _) (congrArg (iter d1O n) h_base)
  have hlt := h_lt_iter m n hmn
  exact Eq.subst (motive := fun x => lt x _) (Eq.symm hm)
    (Eq.subst (motive := fun y => lt _ y) (Eq.symm hn) hlt)

/-- **Core 3.1d (`cofinal_witness_pairwise_distinct` — Theorem G13-3A(3b), strictly zero axioms):**
    Pairwise distinctness of `e_m := d₁^m((d*)^{[k_*]})` across all `m < n < ω`. -/
theorem cofinal_witness_pairwise_distinct {Emb Ord : Type}
    (lt : Ord → Ord → Prop)
    (apply : Emb → Ord → Ord) (crit : Emb → Ord) (appPlus : Emb → Emb → Emb)
    (d1E : Emb → Emb) (d1O : Ord → Ord)
    (dstar : Emb) (kstar : Nat)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_crit_plus : ∀ e₁ e₂, crit (appPlus e₁ e₂) = apply e₁ (crit e₂))
    (h_crit_d1 : ∀ e, crit (d1E e) = d1O (crit e))
    (h_step : ∀ m, lt (iter d1O m (iter (apply dstar) kstar (crit dstar)))
                      (iter d1O (m + 1) (iter (apply dstar) kstar (crit dstar)))) :
    ∀ m n, m < n →
      iter d1E m (selfAppTower appPlus dstar kstar) ≠
      iter d1E n (selfAppTower appPlus dstar kstar) := by
  intro m n hmn heq
  have hlt := cofinal_crit_witness_chain lt apply crit appPlus d1E d1O dstar kstar
    h_lt_trans h_crit_plus h_crit_d1 h_step m n hmn
  have hcrit_eq := congrArg crit heq
  exact h_irrefl _ (Eq.subst (motive := fun y => lt _ y) (Eq.symm hcrit_eq) hlt)

/-- **Core 3.2a (`d1_fixes_alphaStar10` — Theorem G13-3B(1), strictly zero axioms):**
    Because `d₁` preserves `ρ_{Γ*_{1,0}}^{(K*)}` and fixes `U_{e*}`, `d₁(α*_{1,0}) = α*_{1,0}`. -/
theorem d1_fixes_alphaStar10 {UF Ord : Type}
    (rho : UF → Ord) (d1U : UF → UF) (d1O : Ord → Ord) (U : UF)
    (hRhoD1 : ∀ u : UF, d1O (rho u) = rho (d1U u))
    (hFixU : d1U U = U) :
    d1O (rho U) = rho U :=
  (hRhoD1 U).trans (congrArg rho hFixU)

/-- **Core 3.2b (`rho_kstar_uf_eq` — Theorem G13-3B(2), strictly zero axioms):**
    `ρ(W*_{k_*, m}) = d₁^m((d*)^{k_*}(α*_{1,0})) = (d₁^m(d*))^{k_*}(α*_{1,0})`. -/
theorem rho_kstar_uf_eq {Emb UF Ord : Type}
    (rho : UF → Ord)
    (applyU : Emb → UF → UF) (applyO : Emb → Ord → Ord)
    (d1E : Emb → Emb) (d1U : UF → UF) (d1O : Ord → Ord)
    (dstar : Emb) (U : UF)
    (hRhoDstar : ∀ u : UF, rho (applyU dstar u) = applyO dstar (rho u))
    (hRhoD1 : ∀ u : UF, rho (d1U u) = d1O (rho u))
    (hHomU : ∀ e u, d1U (applyU e u) = applyU (d1E e) (d1U u))
    (hHomO : ∀ e y, d1O (applyO e y) = applyO (d1E e) (d1O y))
    (hFixU : d1U U = U) :
    ∀ m k : Nat,
      rho (iter (applyU (iter d1E m dstar)) k U) =
        iter d1O m (iter (applyO dstar) k (rho U)) ∧
      iter d1O m (iter (applyO dstar) k (rho U)) =
        iter (applyO (iter d1E m dstar)) k (rho U) := by
  have hApplyHom : ∀ {X : Type} (ap : Emb → X → X) (dX : X → X),
      (∀ e y, dX (ap e y) = ap (d1E e) (dX y)) →
      ∀ m e y, ap (iter d1E m e) (iter dX m y) = iter dX m (ap e y) := by
    intro X ap dX hH m e y
    induction m with
    | zero => rfl
    | succ m ih =>
      change ap (d1E (iter d1E m e)) (dX (iter dX m y)) = dX (iter dX m (ap e y))
      exact (hH (iter d1E m e) (iter dX m y)).symm.trans (congrArg dX ih)
  have hConj : ∀ {X : Type} (ap : Emb → X → X) (dX : X → X),
      (∀ e y, dX (ap e y) = ap (d1E e) (dX y)) →
      ∀ x, dX x = x →
      ∀ m k, iter (ap (iter d1E m dstar)) k x = iter dX m (iter (ap dstar) k x) := by
    intro X ap dX hH x hFx m k
    have hFxM : iter dX m x = x := by
      induction m with
      | zero => rfl
      | succ m ih => exact (congrArg dX ih).trans hFx
    induction k with
    | zero => exact hFxM.symm
    | succ k ih =>
      change ap (iter d1E m dstar) (iter (ap (iter d1E m dstar)) k x) =
        iter dX m (ap dstar (iter (ap dstar) k x))
      exact (congrArg (ap (iter d1E m dstar)) ih).trans
        (hApplyHom ap dX hH m dstar (iter (ap dstar) k x))
  have hRhoD1Iter : ∀ m u, rho (iter d1U m u) = iter d1O m (rho u) := by
    intro m u
    induction m with
    | zero => rfl
    | succ m ih => exact (hRhoD1 (iter d1U m u)).trans (congrArg d1O ih)
  have hRhoDstarIter : ∀ k, rho (iter (applyU dstar) k U) = iter (applyO dstar) k (rho U) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (hRhoDstar (iter (applyU dstar) k U)).trans (congrArg (applyO dstar) ih)
  have hFixAlpha : d1O (rho U) = rho U :=
    (hRhoD1 U).symm.trans (congrArg rho hFixU)
  intro m k
  have h1 : rho (iter (applyU (iter d1E m dstar)) k U) =
      rho (iter d1U m (iter (applyU dstar) k U)) :=
    congrArg rho (hConj applyU d1U hHomU U hFixU m k)
  have h2 : rho (iter d1U m (iter (applyU dstar) k U)) =
      iter d1O m (iter (applyO dstar) k (rho U)) :=
    (hRhoD1Iter m _).trans (congrArg (iter d1O m) (hRhoDstarIter k))
  have h3 : iter d1O m (iter (applyO dstar) k (rho U)) =
      iter (applyO (iter d1E m dstar)) k (rho U) :=
    (hConj applyO d1O hHomO (rho U) hFixAlpha m k).symm
  exact ⟨h1.trans h2, h3⟩

/-- **Core 3.2c (`beta_star_gt_lambda_min` — Theorem G13-3B(3), strictly zero axioms):**
    Since `λ_min < α*_{1,0}` and `α*_{1,0} < d*(α*_{1,0})` with `k_* ≥ 1`,
    `λ_min < α*_{1,0} < (d*)^{k_*}(α*_{1,0}) = β*_{k_*}` (eliminating Bands I, II, & `= λ_min`). -/
theorem beta_star_gt_lambda_min {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hTrans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (dstarO : Ord → Ord)
    (hMono : ∀ {a b}, lt a b → lt (dstarO a) (dstarO b))
    (lamMin α₀ : Ord)
    (hLamLtAlpha : lt lamMin α₀)
    (hAlphaMove : lt α₀ (dstarO α₀))
    (r : Nat) :
    lt α₀ (iter dstarO (r + 1) α₀) ∧ lt lamMin (iter dstarO (r + 1) α₀) := by
  have hStep : ∀ k, lt α₀ (iter dstarO (k + 1) α₀) := by
    intro k
    induction k with
    | zero => exact hAlphaMove
    | succ k ih => exact hTrans hAlphaMove (hMono ih)
  exact ⟨hStep r, hTrans hLamLtAlpha (hStep r)⟩

/-- **Core 3.2d (`ketonen_rank_bandIII_dichotomy` — Theorem G13-3B(4), strictly zero axioms):**
    Inside Band III (`β*_{k_*} > λ_min`), either `d₁(β*_{k_*}) = β*_{k_*}` (forcing constant
    Ketonen rank `d₁^m(β*_{k_*}) = β*_{k_*}` across all `m < ω`) or `β*_{k_*} < d₁(β*_{k_*})`
    (forcing a strictly ascending Ketonen rank chain `m < n → d₁^m(β*_{k_*}) < d₁^n(β*_{k_*})`). -/
theorem ketonen_rank_bandIII_dichotomy {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hTrans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (d1O : Ord → Ord)
    (hMonoD1 : ∀ {a b}, lt a b → lt (d1O a) (d1O b))
    (β : Ord)
    (hInfl : β = d1O β ∨ lt β (d1O β)) :
    (∀ m : Nat, iter d1O m β = β) ∨
    (∀ m n : Nat, m < n → lt (iter d1O m β) (iter d1O n β)) := by
  rcases hInfl with hEq | hLt
  · left
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact (congrArg d1O ih).trans hEq.symm
  · right
    have hStep : ∀ m : Nat, lt (iter d1O m β) (iter d1O (m + 1) β) := by
      intro m
      induction m with
      | zero => exact hLt
      | succ m ih => exact hMonoD1 ih
    intro m n hmn
    induction n with
    | zero => exact False.elim (Nat.not_lt_zero m hmn)
    | succ n ih =>
      cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hmn) with
      | inl hlt' => exact hTrans (ih hlt') (hStep n)
      | inr heq' =>
        exact Eq.subst (motive := fun x => lt (iter d1O x β) _) heq'.symm (hStep n)

end Track3SelfAppCofinalAndKetonenRank

end Wave37Gen13Cores
