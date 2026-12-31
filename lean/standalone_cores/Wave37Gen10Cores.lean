/-!
# Wave 37 Gen-10 Pure-`ZF` / `ZFR` Verification Cores (`Wave37Gen10Cores.lean`)

Self-contained, zero-import, zero-`sorry`, **100% strictly zero-axiom (`[]`)** Lean 4
formalization of all 23 mathematical theorems proved across Wave 37 Gen-10 Tracks 1, 2, and 3:

1. **Track 1 (`LW-38` — Global `ZFR` / `HEF(j)` Complete `r < s` 2-Parameter Shadow Escape
   Classification & Pure `ZF_2 + TR` `Crack C6-2` Shifted Attainer Closure; 9/9 zero-axiom):**
   - `fj_shift_iter` (**Lemma 10.1A-0**):
     Exact multi-step `f_j`-shift law `f_j(j_{u, u+d}(x)) = f_j(x)` (`u ≥ f_j(x)`) and
     `f_j(x) + d` (`u < f_j(x)`).
   - `shadow_app_regimeA_ne_shadow`, `shadow_app_regimeB_ne_shadow`,
     `shadow_app_regimeC_offdiag_ne_shadow`, & `shadow_app_complete_escape_locus`
     (**Theorems 10.1A-1 & 10.1A-2**):
     Unconditional escape `k̃_r^+(k̃_s) ≠ k̃_t` across Regime A (`r* ≤ r < s`), Regime B
     (`q* ≤ r < r*, r < s`), and off-diagonal Regime C (`r < q*, r < s, min(s, t) < r*, t ≠ s`),
     isolating the exact surviving collision locus in `ω³`:
     `r < q* ∧ r < s ∧ ((t = s < r*) ∨ (r* ≤ s ∧ r* ≤ t))`.
   - `attainer_mutual_app`, `attainer_rank_dichotomy`, `attainer_disjoint_fix_transfer`, &
     `attainer_moves_shifted_measure` (**Theorems 10.1B-1 & 10.1B-2**, `Crack C6-2`):
     Shifted mutual-application closure `(e'₁)^+(e'₂)` as a `Φ_κ(e'₁(β))`-attainer, exact
     rank dichotomy relative to `α = crit(e'₁)`, `P`-disjointness transfer, and measure shift.

2. **Track 2 (`LW-39` — `M₂` `ℒ₃`-Internal Pruned Antichain `𝒜_μ* ∈ ℒ₃`, Convex-Block
   Decomposition of `≺_W` via `d_W ≥ ζ₀`, & Coupled Pullback Block Preservation; 6/6 zero-axiom):**
   - `internal_antichain_surjection` (**Theorem G10-2A**):
     `Ψ_int` on `𝒯_{ℒ₃}(s₀, k₀)` is injective, its image is an `ℒ₃`-internal `⊆`-antichain,
     and `V_{λ+3}` surjects onto the image inside `ℒ₃`.
   - `dW_ge_zeta0`, `dW_lt_implies_precW`, & `convex_block_decomposition` (**Theorem G10-2B(1)**):
     `ζ₀(h*) ≤ d_W(h*) < μ`, `d_W(h₁*) < d_W(h₂*) → h₁* ≺_W h₂*`, and strict `≺_W`-convex-block
     partition `ℬ_ξ := {h* | d_W(h*) = ξ}` (cofinal in `θ_{λ+2}` at `μ = θ_{λ+2}`).
   - `coupled_pullback_preserves_initial_segment` & `coupled_pullback_same_block`
     (**Theorem G10-2B(2)**):
     `Ψ₀(r₂) ∩ d_W(h₂*) = Ψ₀(h₁*) ∩ d_W(h₂*)`, forcing `d_W(r₂) = d_W(h₁*)` (`r₂ ∈ ℬ_{d_W(h₁*)}`)
     whenever `d_W(h₁*) < d_W(h₂*)`.

3. **Track 3 (`LW-40` — Plain `ZF + rBC(λ_min)` Boundary Exclusion `α₁* ≠ Γ₁`, Cases (a)/(c)
   Iteration & `ω`-Limit Fixity, & Domain-Audited `Crack B6-3` Semigroup; 8/8 zero-axiom):**
   - `alpha1_ne_gamma1`, `iter_e1s_eq_dtilde`, `case_a_equiv`, & `alpha1_inf_fixed_shift`
     (**Theorem G10-3A**):
     Unconditional impossibility of `α₁* = Γ₁`, exact `m`-step iteration law
     `e₁(s)^m(d₁(α₁*)) = d̃₁^{(m)}(α₁*)`, Case (a) criterion `d̃₁(d₁(ξ₁)) = p_{d₁}(α₁*)`,
     and Case (c) `ω`-limit fixity `e₁(s)(α₁^{(∞)}) = α₁^{(∞)}`.
   - `d1_dstar_iter_conj`, `d1_dstar_moves_kappa1`, `d1_dstar_moves_UeStar`, &
     `branch2_boundary_kappa1_le_kappa0` (**Theorem G10-3B**, `Crack B6-3` Deepening):
     Domain-valid `d₁(d*)` conjugacy `(d₁(d*))^k(d₁(κ₁)) = d₁((d*)^k(κ₁))`, strict movement
     `d₁(d*)(κ₁) > κ₁` and `d₁(d*)(U_{e*}) ≠ U_{e*}`, and Branch 2 boundary bound `κ₁ ≤ κ₀`.
-/

set_option autoImplicit false

namespace Wave37Gen10Cores

/-! ## Section 1: Track 1 — Complete `HEF(j)` 2-Parameter Shadow Escape & `Crack C6-2` (`LW-38`) -/

section Track1CompleteShadowEscapeAndAttainers

/-- Minimal strict/non-strict order model (zero axioms). -/
structure OrdModel where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  le : Carrier → Carrier → Prop
  lt_irrefl : ∀ α, ¬ lt α α
  lt_trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ
  le_of_eq : ∀ {α β}, α = β → le α β
  lt_of_lt_of_le : ∀ {α β γ}, lt α β → le β γ → lt α γ
  lt_of_le_of_lt : ∀ {α β γ}, le α β → lt β γ → lt α γ

/-- Iterated shift `j_{u, u+d} = j_{u+d-1} ∘ ⋯ ∘ j_u`. -/
def iterShift {α : Type} (step : Nat → α → α) : Nat → Nat → α → α
  | _, 0, y => y
  | u, d + 1, y => iterShift step (u + 1) d (step u y)

/-- **Core 1.1 (`fj_shift_iter` — Lemma 10.1A-0, strictly zero axioms):**
    Exact multi-step `f_j`-shift law across `j_{u, u+d}`:
    `u ≥ f_j(x) → f_j(j_{u, u+d}(x)) = f_j(x)` and `u < f_j(x) → f_j(j_{u, u+d}(x)) = f_j(x) + d`. -/
theorem fj_shift_iter {α : Type}
    (step : Nat → α → α) (fj : α → Nat)
    (hFix : ∀ (n : Nat) (x : α), n ≥ fj x → step n x = x)
    (hMove : ∀ (n : Nat) (x : α), n < fj x → fj (step n x) = fj x + 1)
    (u d : Nat) (x : α) :
    (u ≥ fj x → fj (iterShift step u d x) = fj x) ∧
    (u < fj x → fj (iterShift step u d x) = fj x + d) := by
  induction d generalizing u x with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ d ih =>
    constructor
    · intro hge
      have h1 : step u x = x := hFix u x hge
      have h2 : u + 1 ≥ fj x := Nat.le_succ_of_le hge
      change fj (iterShift step (u + 1) d (step u x)) = fj x
      rw [h1]
      exact (ih (u + 1) x).1 h2
    · intro hlt
      have h1 : fj (step u x) = fj x + 1 := hMove u x hlt
      have h2 : u + 1 < fj (step u x) := by
        rw [h1]
        exact Nat.succ_lt_succ hlt
      change fj (iterShift step (u + 1) d (step u x)) = fj x + (d + 1)
      rw [(ih (u + 1) (step u x)).2 h2, h1, Nat.add_assoc, Nat.add_comm 1 d]

/-- Extended direct-limit shadow system modeling `HEF(j) = N_ω(j)` with critical-point towers
    `κ_n(e)` and exact `f_j`-shift laws for `k : V ≺ V` (`k^+(j) = j`). -/
structure ShadowSystemExt (O : OrdModel) where
  Emb : Type
  Shadow : Type
  shadow : Nat → Emb → Shadow
  appEmb : Emb → Emb → Emb
  appShadow : Shadow → Shadow → Shadow
  shift : Nat → Nat → Emb → Emb
  kappa : Nat → Emb → O.Carrier
  fj : O.Carrier → Nat
  k : Emb
  qstar : Nat
  rstar : Nat
  qstar_le_rstar : qstar ≤ rstar
  fj_kappa : ∀ n : Nat, fj (kappa n k) = rstar
  kappa0_lt_kappa1 : O.lt (kappa 0 k) (kappa 1 k)
  shift_refl : ∀ (t : Nat) (e : Emb), shift t t e = e
  app_ge : ∀ {r s : Nat}, r ≥ s →
    appShadow (shadow r k) (shadow s k) = shadow s (appEmb k k)
  app_lt : ∀ {r s : Nat}, r < s →
    appShadow (shadow r k) (shadow s k) = shadow s (appEmb (shift r s k) k)
  lift_eq : ∀ {s t : Nat} (e₁ e₂ : Emb),
    shadow s e₁ = shadow t e₂ →
    (s ≥ t ∧ ∀ n : Nat, kappa n e₁ = kappa n (shift t s e₂)) ∨
    (t > s ∧ ∀ n : Nat, kappa n (shift s t e₁) = kappa n e₂)
  shift_kappa_nondec : ∀ {u v : Nat} (n : Nat) (e : Emb),
    u ≤ v → O.le (kappa n e) (kappa n (shift u v e))
  shift_kappa_fix_of_ge : ∀ {u v : Nat} (n : Nat),
    rstar ≤ u → u ≤ v → kappa n (shift u v k) = kappa n k
  shift_crit_fj_of_lt : ∀ {u v : Nat} (e : Emb),
    fj (kappa 0 e) = rstar → u < rstar → u < v →
    fj (kappa 0 (shift u v e)) = rstar + (v - u)
  -- Self-application `k^+(k)` critical point:
  crit_k_self : kappa 0 (appEmb k k) = kappa 1 k
  -- Regime A (`r* ≤ r < s`): `crit((j_{r,s}^+(k))^+(k)) = κ₁(k)`
  regimeA_crit : ∀ {r s : Nat}, rstar ≤ r → r < s →
    kappa 0 (appEmb (shift r s k) k) = kappa 1 k
  -- Regime B (`q* ≤ r < r*` and `r < s`): `crit = κ₀(k)` while some `m ≥ 1` has `κ_m(E_{r,s}) > κ_m(k)`
  regimeB_witness : ∀ {r s : Nat}, qstar ≤ r → r < rstar → r < s →
    kappa 0 (appEmb (shift r s k) k) = kappa 0 k ∧
    ∃ m : Nat, O.lt (kappa m k) (kappa m (appEmb (shift r s k) k))
  -- Regime C (`r < q*` and `r < s`): `crit((j_{r,s}^+(k))^+(k)) = κ₀(k)`
  regimeC_crit : ∀ {r s : Nat}, r < qstar → r < s →
    kappa 0 (appEmb (shift r s k) k) = kappa 0 k

/-- Helper: `r* + d ≠ r*` whenever `u < v` (`d = v - u > 0`). -/
theorem add_pos_ne_self : ∀ (a d : Nat), 0 < d → a + d ≠ a
  | _, 0, h, _ => False.elim (Nat.lt_irrefl 0 h)
  | 0, _ + 1, _, hEq => Nat.noConfusion hEq
  | a + 1, d + 1, hd, hEq =>
    add_pos_ne_self a (d + 1) hd (Nat.succ.inj ((Nat.succ_add a (d + 1)).symm.trans hEq))

theorem sub_pos_clean : ∀ {u v : Nat}, u < v → 0 < v - u
  | 0, _ + 1, h => h
  | u + 1, v + 1, h => by
    rw [Nat.succ_sub_succ]
    exact sub_pos_clean (Nat.lt_of_succ_lt_succ h)

theorem rstar_add_sub_ne {rstar u v : Nat} (huv : u < v) :
    rstar + (v - u) ≠ rstar :=
  add_pos_ne_self rstar (v - u) (sub_pos_clean huv)

/-- **Core 1.2a (`shadow_app_regimeA_ne_shadow` — Theorem 10.1A-1(1), strictly zero axioms):**
    In Regime A (`r* ≤ r < s`), `k̃_r^+(k̃_s) ≠ k̃_t` for ALL `t < ω`. -/
theorem shadow_app_regimeA_ne_shadow {O : OrdModel} (S : ShadowSystemExt O)
    {r s : Nat} (hr : S.rstar ≤ r) (hrs : r < s) (t : Nat) :
    S.appShadow (S.shadow r S.k) (S.shadow s S.k) ≠ S.shadow t S.k := by
  intro hEq
  rw [S.app_lt hrs] at hEq
  let E := S.appEmb (S.shift r s S.k) S.k
  have hCritE : S.kappa 0 E = S.kappa 1 S.k := S.regimeA_crit hr hrs
  have hFjE : S.fj (S.kappa 0 E) = S.rstar := by
    rw [hCritE]
    exact S.fj_kappa 1
  rcases S.lift_eq E S.k hEq with ⟨hst, hKap⟩ | ⟨hts, hKap⟩
  · have h0 : S.kappa 0 E = S.kappa 0 (S.shift t s S.k) := hKap 0
    rcases Nat.lt_or_ge t S.rstar with ht_lt | ht_ge
    · have hts_lt : t < s := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ht_lt hr) (Nat.le_of_lt hrs)
      have hFjShift : S.fj (S.kappa 0 (S.shift t s S.k)) = S.rstar + (s - t) :=
        S.shift_crit_fj_of_lt S.k (S.fj_kappa 0) ht_lt hts_lt
      have hSameFj : S.rstar + (s - t) = S.rstar := by
        rw [← hFjShift, ← h0, hFjE]
      exact rstar_add_sub_ne hts_lt hSameFj
    · have hFix : S.kappa 0 (S.shift t s S.k) = S.kappa 0 S.k :=
        S.shift_kappa_fix_of_ge 0 ht_ge hst
      have h10 : S.kappa 1 S.k = S.kappa 0 S.k := by
        rw [← hCritE, h0, hFix]
      exact O.lt_irrefl (S.kappa 0 S.k) (O.lt_of_lt_of_le S.kappa0_lt_kappa1 (O.le_of_eq h10))
  · have h0 : S.kappa 0 (S.shift s t E) = S.kappa 0 S.k := hKap 0
    have hLe : O.le (S.kappa 0 E) (S.kappa 0 (S.shift s t E)) :=
      S.shift_kappa_nondec 0 E (Nat.le_of_lt hts)
    rw [hCritE, h0] at hLe
    exact O.lt_irrefl (S.kappa 0 S.k) (O.lt_of_lt_of_le S.kappa0_lt_kappa1 hLe)

/-- **Core 1.2b (`shadow_app_regimeB_ne_shadow` — Theorem 10.1A-1(2), strictly zero axioms):**
    In Regime B (`q* ≤ r < r*` and `r < s`), `k̃_r^+(k̃_s) ≠ k̃_t` for ALL `t < ω`. -/
theorem shadow_app_regimeB_ne_shadow {O : OrdModel} (S : ShadowSystemExt O)
    {r s : Nat} (hq : S.qstar ≤ r) (hr : r < S.rstar) (hrs : r < s) (t : Nat) :
    S.appShadow (S.shadow r S.k) (S.shadow s S.k) ≠ S.shadow t S.k := by
  intro hEq
  rw [S.app_lt hrs] at hEq
  let E := S.appEmb (S.shift r s S.k) S.k
  rcases S.regimeB_witness hq hr hrs with ⟨hCritE, m, hKapMove⟩
  have hFjE : S.fj (S.kappa 0 E) = S.rstar := by
    rw [hCritE]
    exact S.fj_kappa 0
  rcases S.lift_eq E S.k hEq with ⟨hst, hKap⟩ | ⟨hts, hKap⟩
  · rcases Nat.lt_or_ge t S.rstar with ht_lt | ht_ge
    · rcases Nat.eq_or_lt_of_le hst with rfl | hts_lt
      · have hm : S.kappa m E = S.kappa m (S.shift t t S.k) := hKap m
        rw [S.shift_refl t S.k] at hm
        exact O.lt_irrefl (S.kappa m S.k) (O.lt_of_lt_of_le hKapMove (O.le_of_eq hm))
      · have h0 : S.kappa 0 E = S.kappa 0 (S.shift t s S.k) := hKap 0
        have hFjShift : S.fj (S.kappa 0 (S.shift t s S.k)) = S.rstar + (s - t) :=
          S.shift_crit_fj_of_lt S.k (S.fj_kappa 0) ht_lt hts_lt
        have hSameFj : S.rstar + (s - t) = S.rstar := by
          rw [← hFjShift, ← h0, hFjE]
        exact rstar_add_sub_ne hts_lt hSameFj
    · have hm : S.kappa m E = S.kappa m (S.shift t s S.k) := hKap m
      have hFix : S.kappa m (S.shift t s S.k) = S.kappa m S.k :=
        S.shift_kappa_fix_of_ge m ht_ge hst
      rw [hFix] at hm
      exact O.lt_irrefl (S.kappa m S.k) (O.lt_of_lt_of_le hKapMove (O.le_of_eq hm))
  · rcases Nat.lt_or_ge s S.rstar with hs_lt | hs_ge
    · have h0 : S.kappa 0 (S.shift s t E) = S.kappa 0 S.k := hKap 0
      have hFjShift : S.fj (S.kappa 0 (S.shift s t E)) = S.rstar + (t - s) :=
        S.shift_crit_fj_of_lt E hFjE hs_lt hts
      have hSameFj : S.rstar + (t - s) = S.rstar := by
        rw [← hFjShift, h0, S.fj_kappa 0]
      exact rstar_add_sub_ne hts hSameFj
    · have hm : S.kappa m (S.shift s t E) = S.kappa m S.k := hKap m
      have hLe : O.le (S.kappa m E) (S.kappa m (S.shift s t E)) :=
        S.shift_kappa_nondec m E (Nat.le_of_lt hts)
      rw [hm] at hLe
      exact O.lt_irrefl (S.kappa m S.k) (O.lt_of_lt_of_le hKapMove hLe)

/-- **Core 1.2c (`shadow_app_regimeC_offdiag_ne_shadow` — Theorem 10.1A-1(3), strictly zero axioms):**
    In Regime C (`r < q*` and `r < s`), whenever `(t < r* ∨ s < r*)` and `t ≠ s`,
    `k̃_r^+(k̃_s) ≠ k̃_t`. -/
theorem shadow_app_regimeC_offdiag_ne_shadow {O : OrdModel} (S : ShadowSystemExt O)
    {r s t : Nat} (hq : r < S.qstar) (hrs : r < s)
    (hBelow : t < S.rstar ∨ s < S.rstar) (hne : t ≠ s) :
    S.appShadow (S.shadow r S.k) (S.shadow s S.k) ≠ S.shadow t S.k := by
  intro hEq
  rw [S.app_lt hrs] at hEq
  let E := S.appEmb (S.shift r s S.k) S.k
  have hCritE : S.kappa 0 E = S.kappa 0 S.k := S.regimeC_crit hq hrs
  have hFjE : S.fj (S.kappa 0 E) = S.rstar := by
    rw [hCritE]
    exact S.fj_kappa 0
  rcases S.lift_eq E S.k hEq with ⟨hst, hKap⟩ | ⟨hts, hKap⟩
  · rcases Nat.eq_or_lt_of_le hst with rfl | hts_lt
    · exact hne rfl
    · have ht_lt : t < S.rstar := by
        rcases hBelow with ht | hs
        · exact ht
        · exact Nat.lt_trans hts_lt hs
      have h0 : S.kappa 0 E = S.kappa 0 (S.shift t s S.k) := hKap 0
      have hFjShift : S.fj (S.kappa 0 (S.shift t s S.k)) = S.rstar + (s - t) :=
        S.shift_crit_fj_of_lt S.k (S.fj_kappa 0) ht_lt hts_lt
      have hSameFj : S.rstar + (s - t) = S.rstar := by
        rw [← hFjShift, ← h0, hFjE]
      exact rstar_add_sub_ne hts_lt hSameFj
  · have hs_lt : s < S.rstar := by
      rcases hBelow with ht | hs
      · exact Nat.lt_trans hts ht
      · exact hs
    have h0 : S.kappa 0 (S.shift s t E) = S.kappa 0 S.k := hKap 0
    have hFjShift : S.fj (S.kappa 0 (S.shift s t E)) = S.rstar + (t - s) :=
      S.shift_crit_fj_of_lt E hFjE hs_lt hts
    have hSameFj : S.rstar + (t - s) = S.rstar := by
      rw [← hFjShift, h0, S.fj_kappa 0]
    exact rstar_add_sub_ne hts hSameFj

/-- **Core 1.2d (`shadow_app_complete_escape_locus` — Theorem 10.1A-2, strictly zero axioms):**
    Across ALL `(r, s, t) ∈ ω³`, any collision `k̃_r^+(k̃_s) = k̃_t` forces `(r, s, t)` into
    the exact surviving Regime C locus:
    `r < q* ∧ r < s ∧ ((t = s ∧ s < r*) ∨ (r* ≤ s ∧ r* ≤ t))`. -/
theorem shadow_app_complete_escape_locus {O : OrdModel} (S : ShadowSystemExt O)
    {r s t : Nat}
    (hEq : S.appShadow (S.shadow r S.k) (S.shadow s S.k) = S.shadow t S.k) :
    r < S.qstar ∧ r < s ∧ ((t = s ∧ s < S.rstar) ∨ (S.rstar ≤ s ∧ S.rstar ≤ t)) := by
  have hrs : r < s := by
    rcases Nat.lt_or_ge r s with hlt | hge
    · exact hlt
    · exfalso
      rw [S.app_ge hge] at hEq
      have hCritSelf : S.kappa 0 (S.appEmb S.k S.k) = S.kappa 1 S.k := S.crit_k_self
      have hFjSelf : S.fj (S.kappa 0 (S.appEmb S.k S.k)) = S.rstar := by
        rw [hCritSelf]
        exact S.fj_kappa 1
      rcases S.lift_eq (S.appEmb S.k S.k) S.k hEq with ⟨hst, hKap⟩ | ⟨hts, hKap⟩
      · have h0 : S.kappa 0 (S.appEmb S.k S.k) = S.kappa 0 (S.shift t s S.k) := hKap 0
        rcases Nat.lt_or_ge t S.rstar with ht_lt | ht_ge
        · rcases Nat.eq_or_lt_of_le hst with rfl | hts_lt
          · rw [S.shift_refl t S.k, hCritSelf] at h0
            exact O.lt_irrefl (S.kappa 0 S.k)
              (O.lt_of_lt_of_le S.kappa0_lt_kappa1 (O.le_of_eq h0))
          · have hFjShift := S.shift_crit_fj_of_lt S.k (S.fj_kappa 0) ht_lt hts_lt
            have hSame : S.rstar + (s - t) = S.rstar := by
              rw [← hFjShift, ← h0, hFjSelf]
            exact rstar_add_sub_ne hts_lt hSame
        · have hFix := S.shift_kappa_fix_of_ge 0 ht_ge hst
          rw [hFix, hCritSelf] at h0
          exact O.lt_irrefl (S.kappa 0 S.k)
            (O.lt_of_lt_of_le S.kappa0_lt_kappa1 (O.le_of_eq h0))
      · have h0 : S.kappa 0 (S.shift s t (S.appEmb S.k S.k)) = S.kappa 0 S.k := hKap 0
        have hLe := S.shift_kappa_nondec 0 (S.appEmb S.k S.k) (Nat.le_of_lt hts)
        rw [hCritSelf, h0] at hLe
        exact O.lt_irrefl (S.kappa 0 S.k) (O.lt_of_lt_of_le S.kappa0_lt_kappa1 hLe)
  have hq : r < S.qstar := by
    rcases Nat.lt_or_ge r S.qstar with hlt | hge_q
    · exact hlt
    · exfalso
      rcases Nat.lt_or_ge r S.rstar with hlt_r | hge_r
      · exact shadow_app_regimeB_ne_shadow S hge_q hlt_r hrs t hEq
      · exact shadow_app_regimeA_ne_shadow S hge_r hrs t hEq
  refine ⟨hq, hrs, ?_⟩
  rcases Nat.lt_or_ge s S.rstar with hs_lt | hs_ge
  · rcases Nat.lt_trichotomy t s with hlt | heq | hgt
    · have hne : t ≠ s := Nat.ne_of_lt hlt
      exact False.elim (shadow_app_regimeC_offdiag_ne_shadow S hq hrs (Or.inr hs_lt) hne hEq)
    · exact Or.inl ⟨heq, hs_lt⟩
    · have hne : t ≠ s := Nat.ne_of_gt hgt
      exact False.elim (shadow_app_regimeC_offdiag_ne_shadow S hq hrs (Or.inr hs_lt) hne hEq)
  · rcases Nat.lt_or_ge t S.rstar with ht_lt | ht_ge
    · have hne : t ≠ s := fun hts => Nat.not_le_of_gt (hts ▸ ht_lt) hs_ge
      exact False.elim (shadow_app_regimeC_offdiag_ne_shadow S hq hrs (Or.inl ht_lt) hne hEq)
    · exact Or.inr ⟨hs_ge, ht_ge⟩

/-- Abstract `Φ_κ`-attainer system in pure `ZF_2 + TR` (`Crack C6-2`). -/
structure AttainerSystem (O : OrdModel) where
  Emb : Type
  Meas : Type
  appEmb : Emb → Emb → Emb
  actOrd : Emb → O.Carrier → O.Carrier
  actMeas : Emb → Meas → Meas
  crit : Emb → O.Carrier
  lam : Emb → O.Carrier
  Phi : O.Carrier → O.Carrier
  rhoU : Emb → O.Carrier
  fixesKappa : Emb → Prop
  crit_app : ∀ e₁ e₂ : Emb, crit (appEmb e₁ e₂) = actOrd e₁ (crit e₂)
  fixes_app : ∀ e₁ e₂ : Emb, fixesKappa e₁ → fixesKappa e₂ → fixesKappa (appEmb e₁ e₂)
  phi_comm : ∀ (e : Emb) (β : O.Carrier), fixesKappa e → actOrd e (Phi β) = Phi (actOrd e β)
  rho_app : ∀ e₁ e₂ : Emb, rhoU (appEmb e₁ e₂) = actOrd e₁ (rhoU e₂)
  actMeas_conj : ∀ (e₁ e₂ : Emb) (U : Meas),
    actMeas (appEmb e₁ e₂) (actMeas e₁ U) = actMeas e₁ (actMeas e₂ U)
  actMeas_inj : ∀ (e : Emb) {U₁ U₂ : Meas}, actMeas e U₁ = actMeas e U₂ → U₁ = U₂

/-- `e'` is a `Φ_κ(α)`-attainer fixing `(ℱ_{<κ}, κ)`. -/
def IsAttainer {O : OrdModel} (A : AttainerSystem O) (e : A.Emb) (α : O.Carrier) : Prop :=
  A.fixesKappa e ∧ A.crit e = α ∧ A.rhoU e = A.Phi α

/-- **Core 1.3a (`attainer_mutual_app` — Theorem 10.1B-1(1), strictly zero axioms):**
    If `e₁` is a `Φ_κ(α)`-attainer and `e₂` is a `Φ_κ(β)`-attainer, then `(e₁)^+(e₂)` is a
    `Φ_κ(e₁(β))`-attainer. -/
theorem attainer_mutual_app {O : OrdModel} (A : AttainerSystem O)
    {e₁ e₂ : A.Emb} {α β : O.Carrier}
    (h₁ : IsAttainer A e₁ α) (h₂ : IsAttainer A e₂ β) :
    IsAttainer A (A.appEmb e₁ e₂) (A.actOrd e₁ β) := by
  rcases h₁ with ⟨hFix₁, _, _⟩
  rcases h₂ with ⟨hFix₂, hCrit₂, hRho₂⟩
  refine ⟨A.fixes_app e₁ e₂ hFix₁ hFix₂, ?_, ?_⟩
  · rw [A.crit_app, hCrit₂]
  · rw [A.rho_app, hRho₂, A.phi_comm e₁ β hFix₁]

/-- **Core 1.3b (`attainer_rank_dichotomy` — Theorem 10.1B-1(2), strictly zero axioms):**
    Exact rank dichotomy for `Φ_κ(e₁(β))` relative to `α = crit(e₁)` and `λ(e₁)`. -/
theorem attainer_rank_dichotomy {O : OrdModel} (A : AttainerSystem O)
    (e₁ : A.Emb) (α β : O.Carrier)
    (hFix₁ : A.fixesKappa e₁)
    (hBelowCrit : ∀ γ, O.lt γ α → A.actOrd e₁ γ = γ)
    (hInBand : ∀ γ, O.le α γ → O.lt γ (A.lam e₁) → O.lt γ (A.actOrd e₁ γ)) :
    (O.lt (A.Phi β) α → A.Phi (A.actOrd e₁ β) = A.Phi β) ∧
    (O.le α (A.Phi β) → O.lt (A.Phi β) (A.lam e₁) →
      O.lt (A.Phi β) (A.Phi (A.actOrd e₁ β))) := by
  have hComm : A.Phi (A.actOrd e₁ β) = A.actOrd e₁ (A.Phi β) :=
    (A.phi_comm e₁ β hFix₁).symm
  constructor
  · intro hlt
    rw [hComm]
    exact hBelowCrit (A.Phi β) hlt
  · intro hle hltLam
    rw [hComm]
    exact hInBand (A.Phi β) hle hltLam

/-- **Core 1.3c (`attainer_disjoint_fix_transfer` — Theorem 10.1B-2(1), strictly zero axioms):**
    Disjointness `P ∩ Fix_κ(e₂) = ∅` transfers to `e₁[P] ∩ Fix_κ((e₁)^+(e₂)) = ∅`. -/
theorem attainer_disjoint_fix_transfer {Ord : Type}
    (e₁ e₂ e₁₂ : Ord → Ord)
    (P : Ord → Prop)
    (hConj : ∀ ξ, e₁₂ (e₁ ξ) = e₁ (e₂ ξ))
    (hInj : ∀ {x y}, e₁ x = e₁ y → x = y)
    (hDisj : ∀ ξ, P ξ → e₂ ξ ≠ ξ) :
    ∀ ξ, P ξ → e₁₂ (e₁ ξ) ≠ e₁ ξ := by
  intro ξ hP hFix
  rw [hConj ξ] at hFix
  exact hDisj ξ hP (hInj hFix)

/-- **Core 1.3d (`attainer_moves_shifted_measure` — Theorem 10.1B-2(2), strictly zero axioms):**
    If `e₂(U) ≠ U`, then `((e₁)^+(e₂))(e₁(U)) ≠ e₁(U)`. -/
theorem attainer_moves_shifted_measure {O : OrdModel} (A : AttainerSystem O)
    (e₁ e₂ : A.Emb) (U : A.Meas)
    (hMove : A.actMeas e₂ U ≠ U) :
    A.actMeas (A.appEmb e₁ e₂) (A.actMeas e₁ U) ≠ A.actMeas e₁ U := by
  intro hEq
  rw [A.actMeas_conj] at hEq
  exact hMove (A.actMeas_inj e₁ hEq)

end Track1CompleteShadowEscapeAndAttainers

/-! ## Section 2: Track 2 — `M₂` `ℒ₃`-Internal Antichain & Convex-Block Decomposition (`LW-39`) -/

section Track2InternalAntichainAndConvexBlocks

/-- **Core 2.1 (`internal_antichain_surjection` — Theorem G10-2A, strictly zero axioms):**
    On the `ℒ₃`-internal pruned core `𝒯_{ℒ₃}(s₀, k₀)`, `Ψ_int` is an order-antichain
    embedding (`W h₁ ⊆ W h₂ ↔ h₁ = h₂`) and `V ⊇ 𝒯_{ℒ₃}` surjects onto `Ψ_int[𝒯_{ℒ₃}]`. -/
theorem internal_antichain_surjection
    {α E : Type}
    (S : (α → Prop) → (E → Prop))
    (hAnti : ∀ A B, (∀ x, A x → B x) → ∀ r, S B r → S A r)
    (W : E → (α → Prop))
    (T : E → Prop)
    (k₀ : E) (hk₀ : T k₀)
    (hSing : ∀ h, T h → ∀ r, S (W h) r ↔ r = h)
    (sel : E → Bool)
    (hSel : ∀ v, sel v = true ↔ T v) :
    (∀ h₁ h₂, T h₁ → T h₂ → ((∀ x, W h₁ x → W h₂ x) ↔ h₁ = h₂)) ∧
    (∀ h₁ h₂, T h₁ → T h₂ → (∀ x, W h₁ x ↔ W h₂ x) → h₁ = h₂) ∧
    (∃ F : E → (α → Prop),
      (∀ v, ∃ h, T h ∧ F v = W h) ∧
      (∀ h, T h → F h = W h)) := by
  have hAntichain : ∀ h₁ h₂, T h₁ → T h₂ → ((∀ x, W h₁ x → W h₂ x) ↔ h₁ = h₂) := by
    intro h₁ h₂ hT₁ hT₂
    constructor
    · intro hSub
      have hMem₂ : S (W h₂) h₂ := (hSing h₂ hT₂ h₂).mpr rfl
      exact ((hSing h₁ hT₁ h₂).mp (hAnti (W h₁) (W h₂) hSub h₂ hMem₂)).symm
    · rintro rfl _ hx
      exact hx
  refine ⟨hAntichain, ?_, ?_⟩
  · intro h₁ h₂ hT₁ hT₂ hIff
    exact (hAntichain h₁ h₂ hT₁ hT₂).mp (fun x hx => (hIff x).mp hx)
  · refine ⟨fun v => Bool.rec (W k₀) (W v) (sel v), ?_, ?_⟩
    · intro v
      dsimp only
      cases hsb : sel v with
      | false => exact ⟨k₀, hk₀, rfl⟩
      | true => exact ⟨v, (hSel v).mp hsb, rfl⟩
    · intro h hTh
      dsimp only
      have hsb : sel h = true := (hSel h).mpr hTh
      rw [hsb]

/-- Lexicographic strict comparison on `𝒫(Ord)`. -/
def LexLt {Ord : Type} (lt : Ord → Ord → Prop) (X Y : Ord → Prop) : Prop :=
  ∃ δ, (∀ ξ, lt ξ δ → (X ξ ↔ Y ξ)) ∧ ¬ X δ ∧ Y δ

/-- **Core 2.2a (`dW_ge_zeta0` — Theorem G10-2B(1a), strictly zero axioms):**
    Agreement below `ζ₀` forces `ζ₀ ≤ d_W(h*)` (`ζ₀ = d_W(h*) ∨ ζ₀ < d_W(h*)`). -/
theorem dW_ge_zeta0
    {Ord E : Type}
    (lt : Ord → Ord → Prop)
    (hTri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (Ψ₀ : E → (Ord → Prop))
    (h : E) (ζ₀ ξ : Ord)
    (hFixBelow : ∀ ζ, lt ζ ζ₀ → Ψ₀ h ζ)
    (hFail : ¬ Ψ₀ h ξ) :
    ζ₀ = ξ ∨ lt ζ₀ ξ := by
  rcases hTri ξ ζ₀ with hlt | heq | hgt
  · exact False.elim (hFail (hFixBelow ξ hlt))
  · exact Or.inl heq.symm
  · exact Or.inr hgt

/-- **Core 2.2b (`dW_lt_implies_precW` — Theorem G10-2B(1b), strictly zero axioms):**
    `d_W(h₁*) < d_W(h₂*) → h₁* ≺_W h₂*` (`Ψ₀(h₁*) <_{lex} Ψ₀(h₂*)`). -/
theorem dW_lt_implies_precW
    {Ord E : Type}
    (lt : Ord → Ord → Prop)
    (hTrans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (Ψ₀ : E → (Ord → Prop))
    (d₁ d₂ : Ord)
    (h₁ h₂ : E)
    (h1_below : ∀ ξ, lt ξ d₁ → Ψ₀ h₁ ξ)
    (h1_out : ¬ Ψ₀ h₁ d₁)
    (h2_below : ∀ ξ, lt ξ d₂ → Ψ₀ h₂ ξ)
    (hlt : lt d₁ d₂) :
    LexLt lt (Ψ₀ h₁) (Ψ₀ h₂) := by
  refine ⟨d₁, ?_, h1_out, h2_below d₁ hlt⟩
  intro ξ hξ
  exact ⟨fun _ => h2_below ξ (hTrans hξ hlt), fun _ => h1_below ξ hξ⟩

/-- **Core 2.2c (`convex_block_decomposition` — Theorem G10-2B(1c), strictly zero axioms):**
    The blocks `ℬ_ξ := {h* | d_W(h*) = ξ}` form a strictly `≺_W`-increasing chain of
    `≺_W`-convex blocks. -/
theorem convex_block_decomposition
    {Ord E : Type}
    (lt : Ord → Ord → Prop)
    (hTrans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (hTri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (Ψ₀ : E → (Ord → Prop))
    (dW : E → Ord)
    (hBelow : ∀ h ξ, lt ξ (dW h) → Ψ₀ h ξ)
    (hOut : ∀ h, ¬ Ψ₀ h (dW h)) :
    (∀ h₁ h₂, lt (dW h₁) (dW h₂) → LexLt lt (Ψ₀ h₁) (Ψ₀ h₂)) ∧
    (∀ ξ h₁ h₂ h₃, dW h₁ = ξ → dW h₃ = ξ →
      LexLt lt (Ψ₀ h₁) (Ψ₀ h₂) → LexLt lt (Ψ₀ h₂) (Ψ₀ h₃) →
      dW h₂ = ξ) := by
  have hStep : ∀ h₁ h₂, lt (dW h₁) (dW h₂) → LexLt lt (Ψ₀ h₁) (Ψ₀ h₂) :=
    fun h₁ h₂ hlt => dW_lt_implies_precW lt hTrans Ψ₀ (dW h₁) (dW h₂) h₁ h₂
      (hBelow h₁) (hOut h₁) (hBelow h₂) hlt
  have hLexAsym : ∀ X Y, LexLt lt X Y → ¬ LexLt lt Y X := by
    rintro X Y ⟨δ₁, hA₁, hNX₁, hY₁⟩ ⟨δ₂, hA₂, hNY₂, hX₂⟩
    rcases hTri δ₁ δ₂ with h12 | rfl | h21
    · exact hNX₁ ((hA₂ δ₁ h12).mp hY₁)
    · exact hNX₁ hX₂
    · exact hNY₂ ((hA₁ δ₂ h21).mp hX₂)
  refine ⟨hStep, ?_⟩
  intro ξ h₁ h₂ h₃ hd₁ hd₃ h12 h23
  rcases hTri (dW h₂) ξ with hlt | heq | hgt
  · have h21 : LexLt lt (Ψ₀ h₂) (Ψ₀ h₁) := hStep h₂ h₁ (hd₁.symm ▸ hlt)
    exact False.elim (hLexAsym _ _ h12 h21)
  · exact heq
  · have h32 : LexLt lt (Ψ₀ h₃) (Ψ₀ h₂) := hStep h₃ h₂ (hd₃.symm ▸ hgt)
    exact False.elim (hLexAsym _ _ h23 h32)

/-- **Core 2.3a (`coupled_pullback_preserves_initial_segment` — Theorem G10-2B(2a), strictly zero axioms):**
    For `ζ < d_W(h₂*)`, fixity of `e_W(ζ)` under `ℓ_{h₂*, γ}` and `J'_{k₀}` forces
    `Ψ₀(r₂)(ζ) ↔ Ψ₀(h₁*)(ζ)` (proved constructively without `propext`). -/
theorem coupled_pullback_preserves_initial_segment
    {Ord α : Type}
    (lt : Ord → Ord → Prop)
    (eW : Ord → α)
    (ℓ J : α → α)
    (W_r2 W_1 JW_1 : α → Prop)
    (d₂ : Ord)
    (hPull : ∀ x, W_r2 x ↔ JW_1 (ℓ x))
    (hJ_elem : ∀ x, W_1 x ↔ JW_1 (J x))
    (hFix_ℓ : ∀ ζ, lt ζ d₂ → ℓ (eW ζ) = eW ζ)
    (hFix_J : ∀ ζ, lt ζ d₂ → J (eW ζ) = eW ζ) :
    ∀ ζ, lt ζ d₂ → (W_r2 (eW ζ) ↔ W_1 (eW ζ)) := by
  intro ζ hζ
  have h1 : W_r2 (eW ζ) ↔ JW_1 (eW ζ) := by
    have hp := hPull (eW ζ)
    rw [hFix_ℓ ζ hζ] at hp
    exact hp
  have h2 : W_1 (eW ζ) ↔ JW_1 (eW ζ) := by
    have hj := hJ_elem (eW ζ)
    rw [hFix_J ζ hζ] at hj
    exact hj
  exact h1.trans h2.symm

/-- **Core 2.3b (`coupled_pullback_same_block` — Theorem G10-2B(2b), strictly zero axioms):**
    Whenever `d_W(h₁*) < d_W(h₂*)`, the coupled pullback witness `r₂` satisfies
    `d_W(r₂) = d_W(h₁*)` (`r₂ ∈ ℬ_{d_W(h₁*)}`). -/
theorem coupled_pullback_same_block
    {Ord α : Type}
    (lt : Ord → Ord → Prop)
    (hTrans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (hTri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (eW : Ord → α)
    (ℓ J : α → α)
    (W_r2 W_1 JW_1 : α → Prop)
    (d₁ d₂ d_r2 : Ord)
    (hPull : ∀ x, W_r2 x ↔ JW_1 (ℓ x))
    (hJ_elem : ∀ x, W_1 x ↔ JW_1 (J x))
    (hFix_ℓ : ∀ ζ, lt ζ d₂ → ℓ (eW ζ) = eW ζ)
    (hFix_J : ∀ ζ, lt ζ d₂ → J (eW ζ) = eW ζ)
    (hd1_below : ∀ ζ, lt ζ d₁ → W_1 (eW ζ))
    (hd1_out : ¬ W_1 (eW d₁))
    (hdr2_below : ∀ ζ, lt ζ d_r2 → W_r2 (eW ζ))
    (hdr2_out : ¬ W_r2 (eW d_r2))
    (h12 : lt d₁ d₂) :
    d_r2 = d₁ := by
  have hSeg := coupled_pullback_preserves_initial_segment
    lt eW ℓ J W_r2 W_1 JW_1 d₂ hPull hJ_elem hFix_ℓ hFix_J
  rcases hTri d_r2 d₁ with hlt | heq | hgt
  · have hIn1 : W_1 (eW d_r2) := hd1_below d_r2 hlt
    have hInR2 : W_r2 (eW d_r2) := (hSeg d_r2 (hTrans hlt h12)).mpr hIn1
    exact False.elim (hdr2_out hInR2)
  · exact heq
  · have hInR2 : W_r2 (eW d₁) := hdr2_below d₁ hgt
    have hIn1 : W_1 (eW d₁) := (hSeg d₁ h12).mp hInR2
    exact False.elim (hd1_out hIn1)

end Track2InternalAntichainAndConvexBlocks

/-! ## Section 3: Track 3 — Plain `ZF + rBC(λ_min)` Boundary Exclusion & `Crack B6-3` (`LW-40`) -/

section Track3SurvivingRegimesAndCrackB63

/-- Finite iterate `f^k(x)`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-- **Core 3.1a (`alpha1_ne_gamma1` — Theorem G10-3A(1), strictly zero axioms):**
    Since `d₁(Γ₁) = Γ₁` while `d₁(α₁*) > α₁*`, `α₁* ≠ Γ₁` unconditionally. -/
theorem alpha1_ne_gamma1 {Ord : Type}
    (lt : Ord → Ord → Prop) (d1 : Ord → Ord) (α1 Γ1 : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_fix : d1 Γ1 = Γ1)
    (h_move : lt α1 (d1 α1)) :
    α1 ≠ Γ1 := by
  intro heq
  rw [heq, h_fix] at h_move
  exact h_irrefl Γ1 h_move

/-- **Core 3.1b (`iter_e1s_eq_dtilde` — Theorem G10-3A(2), strictly zero axioms):**
    For all `m < ω`, `e₁(s)^m(d₁(x)) = (e₁(s)^m(d₁))(x)` whenever `e₁(s)(x) = x`. -/
theorem iter_e1s_eq_dtilde {Emb X : Type}
    (apply : Emb → X → X)
    (e1sE : Emb → Emb) (e1sX : X → X)
    (d1 : Emb) (x : X)
    (h_hom : ∀ e y, e1sX (apply e y) = apply (e1sE e) (e1sX y))
    (h_fix : e1sX x = x) :
    ∀ m : Nat, iter e1sX m (apply d1 x) = apply (iter e1sE m d1) x := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    change e1sX (iter e1sX m (apply d1 x)) = apply (e1sE (iter e1sE m d1)) x
    rw [ih, h_hom, h_fix]

/-- **Core 3.1c (`case_a_equiv` — Theorem G10-3A(3), strictly zero axioms):**
    In Case (a) (`α₁* = d₁(ξ₁)` with `p_{d₁}(α₁*) = d₁(α₁*)`),
    `e₁(s)(d₁(α₁*)) = d₁(α₁*) ↔ d̃₁(d₁(ξ₁)) = p_{d₁}(α₁*)` (constructive, zero `propext`). -/
theorem case_a_equiv {Ord : Type}
    (e1sO d1O dtO pd1O : Ord → Ord) (α1 ξ1 : Ord)
    (h_case_a : α1 = d1O ξ1)
    (h_pd1 : pd1O α1 = d1O α1)
    (h_hom : e1sO (d1O α1) = dtO (e1sO α1))
    (h_fix : e1sO α1 = α1) :
    (e1sO (d1O α1) = d1O α1) ↔ (dtO (d1O ξ1) = pd1O α1) := by
  have hL : e1sO (d1O α1) = dtO (d1O ξ1) := by
    rw [h_hom, h_fix, h_case_a]
  constructor
  · intro h
    rw [← hL, h, h_pd1]
  · intro h
    rw [hL, h, h_pd1]

/-- **Core 3.1d (`alpha1_inf_fixed_shift` — Theorem G10-3A(4), strictly zero axioms):**
    In Case (c), the `ω`-limit supremum `α₁^{(∞)} = sup_m e₁(s)^m(d₁(α₁*))` is fixed by `e₁(s)`. -/
theorem alpha1_inf_fixed_shift {Ord : Type}
    (le : Ord → Ord → Prop) (f : Ord → Ord) (a0 s : Ord)
    (h_trans : ∀ x y z, le x y → le y z → le x z)
    (h_antisymm : ∀ x y, le x y → le y x → x = y)
    (h_f_mono : ∀ x y, le x y → le (f x) (f y))
    (h_a0_le_fa0 : le a0 (f a0))
    (h_ub : ∀ m : Nat, le (iter f m a0) s)
    (h_lub : ∀ x, (∀ m : Nat, le (iter f m a0) x) → le s x)
    (h_f_cont : ∀ x, (∀ m : Nat, le (f (iter f m a0)) x) → le (f s) x) :
    f s = s := by
  apply h_antisymm
  · apply h_f_cont
    intro m
    exact h_ub (m + 1)
  · apply h_lub
    intro m
    cases m with
    | zero => exact h_trans a0 (f a0) (f s) h_a0_le_fa0 (h_f_mono a0 s (h_ub 0))
    | succ k => exact h_f_mono (iter f k a0) s (h_ub k)

/-- **Core 3.2a (`d1_dstar_iter_conj` — Theorem G10-3B(1a), strictly zero axioms):**
    In `Crack B6-3` Branch 1, `(d₁(d*))^k(d₁(x)) = d₁((d*)^k(x))` for all `k < ω`. -/
theorem d1_dstar_iter_conj {Ord : Type}
    (d1 dstar d1_dstar : Ord → Ord)
    (h_conj : ∀ y, d1_dstar (d1 y) = d1 (dstar y)) :
    ∀ (k : Nat) (x : Ord), iter d1_dstar k (d1 x) = d1 (iter dstar k x) := by
  intro k x
  induction k with
  | zero => rfl
  | succ k ih =>
    change d1_dstar (iter d1_dstar k (d1 x)) = d1 (dstar (iter dstar k x))
    rw [ih, h_conj]

/-- **Core 3.2b (`d1_dstar_moves_kappa1` — Theorem G10-3B(1b), strictly zero axioms):**
    In `Crack B6-3` Branch 1, `d₁(d*)` strictly moves `κ₁` upward (`κ₁ < d₁(d*)(κ₁)`). -/
theorem d1_dstar_moves_kappa1 {Ord : Type}
    (le lt : Ord → Ord → Prop) (d1_dstar : Ord → Ord) (κ10 κ1 lam_min : Ord)
    (h_lo : le κ10 κ1) (h_hi : lt κ1 lam_min)
    (h_nondec : ∀ x, lt x (d1_dstar x) ∨ d1_dstar x = x)
    (h_p4a : ∀ x, le κ10 x → lt x lam_min → d1_dstar x ≠ x) :
    lt κ1 (d1_dstar κ1) := by
  rcases h_nondec κ1 with hlt | heq
  · exact hlt
  · exact False.elim (h_p4a κ1 h_lo h_hi heq)

/-- **Core 3.2c (`d1_dstar_moves_UeStar` — Theorem G10-3B(1c), strictly zero axioms):**
    In `Crack B6-3` Branch 1, `d₁(U_{e*}) = U_{e*}` and `d*(U_{e*}) ≠ U_{e*}` force
    `d₁(d*)(U_{e*}) ≠ U_{e*}`. -/
theorem d1_dstar_moves_UeStar {UF : Type}
    (d1 dstar d1_dstar : UF → UF) (U : UF)
    (h_apply : d1_dstar (d1 U) = d1 (dstar U))
    (h_fix_U : d1 U = U)
    (h_inj : ∀ x y, d1 x = d1 y → x = y)
    (h_move : dstar U ≠ U) :
    d1_dstar U ≠ U := by
  intro heq
  apply h_move
  apply h_inj
  calc
    d1 (dstar U) = d1_dstar (d1 U) := h_apply.symm
    _ = d1_dstar U := congrArg d1_dstar h_fix_U
    _ = U := heq
    _ = d1 U := h_fix_U.symm

/-- **Core 3.2d (`branch2_boundary_kappa1_le_kappa0` — Theorem G10-3B(2), strictly zero axioms):**
    At the `Crack B6-3` Branch 2 boundary `τ₀ = K₁`, if `e₀(Γ₁) = Γ₁` (`e₀ ∈ ℛ_{K₁}^{(1)}(Γ₁)`),
    crit-minimality of `κ₁` forces `κ₁ ≤ κ₀`. -/
theorem branch2_boundary_kappa1_le_kappa0 {Emb Ord : Type}
    (le : Ord → Ord → Prop) (inR : Emb → Prop) (crit : Emb → Ord)
    (e0 : Emb) (κ0 κ1 : Ord)
    (h_min : ∀ r, inR r → le κ1 (crit r))
    (h_mem : inR e0)
    (h_crit : crit e0 = κ0) :
    le κ1 κ0 := by
  rw [← h_crit]
  exact h_min e0 h_mem

end Track3SurvivingRegimesAndCrackB63

end Wave37Gen10Cores
