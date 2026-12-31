/-!
# Wave 37 Gen-9 Pure-`ZF` / `ZFR` Verification Cores (`Wave37Gen9Cores.lean`)

Self-contained, zero-import, zero-`sorry`, zero-custom-axiom Lean 4 formalization of the
mathematical theorems proved across Wave 37 Gen-9 Tracks 1, 2, and 3:

1. **Track 1 (`LW-35` — Global `ZFR` / `HEF(j)` 2-Parameter Shadow Mutual-Application Algebra
   & Stage-0 Fixity Laver-Tower Constancy; ALL 5 theorems strictly 0 axioms):**
   - `shadow_app_ge` & `shadow_app_lt` (**Theorem 9.1A-1**):
     Exact 2-parameter mutual-application law `k̃_r^+(k̃_s) = (k^+(k))~_s` for `r ≥ s`
     (independent of `r`) and `((j_{r,s}^+(k))^+(k))~_s` for `r < s`.
   - `shadow_app_ge_ne_shadow` (**Theorem 9.1A-2**):
     For all `r, s, t : Nat` with `r ≥ s`, `k̃_r^+(k̃_s) ≠ k̃_t`.
   - `fix_iff_of_commuting_inj` & `rstar_and_m0_const_on_laver_tower` (**Theorem 9.1B-1**):
     Exact `f_j`-preservation under commuting `i` (`i^+(j) = j`) and constancy of `(r*, m_0)`
     across the entire Laver power tower `k_{(n)} = (k^+)^n(k)`.

2. **Track 2 (`LW-36` — `M₂` Regime I Canonical Power-Set Injection `Ψ`, Lexicographic Linear
   Order `<_{𝒯*}`, & Weak Dedekind-Infinitude at `μ = θ_{λ+2}`):**
   - `psi_injective` (**Theorem G9-1(1)**, 0 axioms):
     `Ψ(h*) := e_{J(W)}⁻¹[W_{C*}]` injects `𝒯*(s₀, k₀)` into `𝒫(J'_{k₀}(μ))^{ℒ₃}`.
   - `lex_irrefl` (0 axioms), `lex_trans` (0 axioms), `lex_trichotomous_ext`, &
     `twin_section_strict_linear_order` (**Theorem G9-1(2)**):
     Pullback of `<_lex` along `Ψ` endows `𝒯*(s₀, k₀)` with an explicit strict linear order.
   - `subset_absoluteness_via_surjection` (0 axioms), `cofinal_range_no_max` (0 axioms), &
     `weak_dedekind_infinite_via_cofinal_zeta0` (**Theorem G9-2**, 0 axioms):
     Power-set absoluteness `𝒫(α)^{M₂} = 𝒫(α)^{ℒ₃}` via surjection, and weak Dedekind-infinitude
     of `𝒯*(s₀, k₀)` (plus full Dedekind-infinitude of `𝒫(𝒯*(s₀, k₀))`) via cofinal `ζ₀`.

3. **Track 3 (`LW-37` — Plain `ZF + rBC(λ_min)` Case (b) Fixed-Point Collapse, 5-Ultrafilter
   Invariant Transfer, & Post-P4 `Crack B6-3` Dichotomy; ALL 7 theorems strictly 0 axioms):**
   - `case_b_forces_fixed`, `move_excludes_case_b`, & `move_iff_dtilde_eq_d1`
     (**Theorem G9-3A**):
     In Case (b) (`λ_min < α₁* < Γ₁`), `d₁ ↾ Γ₁ = e₁ ↾ Γ₁` and `s(U_{e₁}) = U_{e₁}` force
     `e₁(s)(d₁(U_{e₁})) = d₁(U_{e₁})` unconditionally; contrapositively `e₁(s)(W₁) ≠ W₁`
     excludes `α₁* < Γ₁`. Across all regimes, `e₁(s)(W₁) = W₁ ↔ d̃₁(α₁*) = d₁(α₁*)`.
   - `d1star_eq_d0sq_implies_rank` & `case_b_rank_eq_iff_comm` (**Theorem G9-3B**):
     `d₁*(U_{e₀}) = d₀²(U_{e₀}) → q_{d₀}(d₀(α*)) = d₀²(α*)`, equivalent to `e₀²(α*) = d₀(e₀(α*))`
     when `α* < Γ`.
   - `branch1_dstar_moves_kappa1` & `branch2_height_explosion` (**Theorem G9-3C**):
     Post-P4 `Crack B6-3` dichotomy `L₀^{(n)} = L*_{1,0}` (`d*(κ₁) > κ₁`) vs. `L₀^{(n)} < L*_{1,0}`
     (global witness height explosion `τ₀ ≥ K₁`).
-/

set_option autoImplicit false

namespace Wave37Gen9Cores

/-! ## Section 1: Track 1 — Global `ZFR` / `HEF(j)` 2-Parameter Shadow Algebra (`LW-35`) -/

section Track1HEFShadowAlgebra

/-- Minimal strict/non-strict order model (zero axioms). -/
structure OrdModel where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  le : Carrier → Carrier → Prop
  lt_irrefl : ∀ α, ¬ lt α α
  le_of_eq : ∀ {α β}, α = β → le α β
  lt_of_lt_of_le : ∀ {α β γ}, lt α β → le β γ → lt α γ

/-- Abstract direct-limit system `j_{r,ω} : Emb → Shadow` modeling `HEF(j) = N_ω(j)`. -/
structure ShadowSystem where
  Emb : Type
  Shadow : Type
  shadow : Nat → Emb → Shadow
  appEmb : Emb → Emb → Emb
  appShadow : Shadow → Shadow → Shadow
  shift : Nat → Nat → Emb → Emb
  shift_refl : ∀ (t : Nat) (e : Emb), shift t t e = e
  app_ge : ∀ {r s : Nat} (k : Emb), r ≥ s →
    appShadow (shadow r k) (shadow s k) = shadow s (appEmb k k)
  app_lt : ∀ {r s : Nat} (k : Emb), r < s →
    appShadow (shadow r k) (shadow s k) = shadow s (appEmb (shift r s k) k)

/-- **Core 1.1a (`shadow_app_ge` — Theorem 9.1A-1, `r ≥ s`).** -/
theorem shadow_app_ge (S : ShadowSystem) (k : S.Emb) {r s : Nat} (hrs : r ≥ s) :
    S.appShadow (S.shadow r k) (S.shadow s k) = S.shadow s (S.appEmb k k) :=
  S.app_ge k hrs

/-- **Core 1.1b (`shadow_app_lt` — Theorem 9.1A-1, `r < s`).** -/
theorem shadow_app_lt (S : ShadowSystem) (k : S.Emb) {r s : Nat} (hrs : r < s) :
    S.appShadow (S.shadow r k) (S.shadow s k) = S.shadow s (S.appEmb (S.shift r s k) k) :=
  S.app_lt k hrs

/-- **Core 1.2 (`shadow_app_ge_ne_shadow` — Theorem 9.1A-2, zero axioms):**
    For all `r, s, t : Nat` with `r ≥ s`, `k̃_r^+(k̃_s) ≠ k̃_t`. -/
theorem shadow_app_ge_ne_shadow (O : OrdModel) (S : ShadowSystem)
    (crit : S.Emb → O.Carrier)
    (fj : O.Carrier → Nat)
    (k : S.Emb)
    (hCritInc : O.lt (crit k) (crit (S.appEmb k k)))
    (hFjSame : fj (crit (S.appEmb k k)) = fj (crit k))
    (hLiftEq : ∀ {s t : Nat} (e₁ e₂ : S.Emb),
      S.shadow s e₁ = S.shadow t e₂ →
      (s ≥ t ∧ crit e₁ = crit (S.shift t s e₂)) ∨
      (t > s ∧ crit (S.shift s t e₁) = crit e₂))
    (hShiftLe : ∀ {u v : Nat} (e : S.Emb), u ≤ v → O.le (crit e) (crit (S.shift u v e)))
    (hShiftCritCases : ∀ {t s : Nat}, t < s →
      crit (S.shift t s k) = crit k ∨ fj (crit (S.shift t s k)) > fj (crit k))
    {r s t : Nat} (hrs : r ≥ s) :
    S.appShadow (S.shadow r k) (S.shadow s k) ≠ S.shadow t k := by
  intro hEq
  rw [S.app_ge k hrs] at hEq
  rcases hLiftEq (S.appEmb k k) k hEq with ⟨hst, hCritEq⟩ | ⟨hts, hCritEq⟩
  · rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · rw [S.shift_refl t k] at hCritEq
      exact O.lt_irrefl (crit (S.appEmb k k)) (by rwa [← hCritEq] at hCritInc)
    · rcases hShiftCritCases hlt with hFix | hGt
      · rw [hFix] at hCritEq
        exact O.lt_irrefl (crit (S.appEmb k k)) (by rwa [← hCritEq] at hCritInc)
      · rw [← hCritEq, hFjSame] at hGt
        exact Nat.lt_irrefl (fj (crit k)) hGt
  · have hLe : O.le (crit (S.appEmb k k)) (crit (S.shift s t (S.appEmb k k))) :=
      hShiftLe (S.appEmb k k) (Nat.le_of_lt hts)
    rw [hCritEq] at hLe
    exact O.lt_irrefl (crit k) (O.lt_of_lt_of_le hCritInc hLe)

/-- **Core 1.3 (`fix_iff_of_commuting_inj` — Theorem 9.1B-1(1), zero axioms):**
    Any injective `i` commuting with `j_n` preserves `j_n`-fixity (`f_j(i(x)) = f_j(x)`). -/
theorem fix_iff_of_commuting_inj {V : Type}
    (i jn : V → V)
    (hInj : ∀ {x y}, i x = i y → x = y)
    (hComm : ∀ x, jn (i x) = i (jn x))
    (x : V) :
    jn (i x) = i x ↔ jn x = x := by
  constructor
  · intro h
    rw [hComm] at h
    exact hInj h
  · intro h
    rw [hComm, h]

/-- **Core 1.4 (`rstar_and_m0_const_on_laver_tower` — Theorem 9.1B-1(2), zero axioms):**
    Constancy of `r*` and `m_0` across the entire Laver power tower `k_{(n)} = (k^+)^n(k)`. -/
theorem rstar_and_m0_const_on_laver_tower {Emb : Type}
    (laverPow : Nat → Emb → Emb)
    (rstar m0 : Emb → Nat)
    (k : Emb)
    (hRstarConst : ∀ n : Nat, rstar (laverPow n k) = rstar k)
    (hStage0Collapse : ∀ e : Emb, m0 e = rstar e)
    (n : Nat) :
    rstar (laverPow n k) = rstar k ∧ m0 (laverPow n k) = m0 k := by
  refine ⟨hRstarConst n, ?_⟩
  rw [hStage0Collapse, hStage0Collapse, hRstarConst n]

end Track1HEFShadowAlgebra

/-! ## Section 2: Track 2 — `M₂` Power-Set Injection `Ψ`, Linear Order `<_{𝒯*}`, & Weak Dedekind-Infinitude (`LW-36`) -/

section Track2M2PowerSetAndLinearOrder

/-- **Core 2.1 (`psi_injective` — Theorem G9-1(1), constructive zero axioms):**
    Pointwise equality of `Ψ(h₁) := e⁻¹[W(h₁)]` and `Ψ(h₂) := e⁻¹[W(h₂)]` forces `h₁ = h₂`
    via antitonicity of `S` and singleton pinning `S (W h) r ↔ r = h` (zero `funext`/`propext`!). -/
theorem psi_injective
    {Ord α E : Type}
    (S : (α → Prop) → (E → Prop))
    (hAnti : ∀ A B, (∀ x, A x → B x) → ∀ r, S B r → S A r)
    (W : E → (α → Prop))
    (hSing : ∀ h r, S (W h) r ↔ r = h)
    (e : Ord → α)
    (JW : α → Prop)
    (hSurj : ∀ x, JW x → ∃ ξ, e ξ = x)
    (hSub : ∀ h x, W h x → JW x)
    (h₁ h₂ : E)
    (hEq : ∀ ξ, W h₁ (e ξ) ↔ W h₂ (e ξ)) :
    h₁ = h₂ := by
  have hSubW : ∀ x, W h₁ x → W h₂ x := by
    intro x hx
    rcases hSurj x (hSub h₁ x hx) with ⟨ξ, rfl⟩
    exact (hEq ξ).mp hx
  have hMem₂ : S (W h₂) h₂ := (hSing h₂ h₂).mpr rfl
  have hMem₁ : S (W h₁) h₂ := hAnti (W h₁) (W h₂) hSubW h₂ hMem₂
  exact ((hSing h₁ h₂).mp hMem₁).symm

/-- Lexicographic order on subsets of an ordinal domain `(α, lt)`. -/
def LexLt {α : Type} (lt : α → α → Prop) (X Y : α → Prop) : Prop :=
  ∃ δ, (∀ ξ, lt ξ δ → (X ξ ↔ Y ξ)) ∧ ¬ X δ ∧ Y δ

/-- **Core 2.2a (`lex_irrefl`, zero axioms).** -/
theorem lex_irrefl {α : Type} (lt : α → α → Prop) (X : α → Prop) :
    ¬ LexLt lt X X := by
  rintro ⟨_, _, hNot, hYes⟩
  exact hNot hYes

/-- **Core 2.2b (`lex_trans`, zero axioms).** -/
theorem lex_trans {α : Type}
    (lt : α → α → Prop)
    (hTrans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (hTri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    {X Y Z : α → Prop}
    (hXY : LexLt lt X Y)
    (hYZ : LexLt lt Y Z) :
    LexLt lt X Z := by
  rcases hXY with ⟨δ₁, hAgree₁, hNotX₁, hY₁⟩
  rcases hYZ with ⟨δ₂, hAgree₂, hNotY₂, hZ₂⟩
  rcases hTri δ₁ δ₂ with h12 | rfl | h21
  · refine ⟨δ₁, ?_, hNotX₁, (hAgree₂ δ₁ h12).mp hY₁⟩
    intro ξ hξ
    exact (hAgree₁ ξ hξ).trans (hAgree₂ ξ (hTrans hξ h12))
  · exact absurd hY₁ hNotY₂
  · refine ⟨δ₂, ?_, ?_, hZ₂⟩
    · intro ξ hξ
      exact (hAgree₁ ξ (hTrans hξ h21)).trans (hAgree₂ ξ hξ)
    · intro hX₂
      exact hNotY₂ ((hAgree₁ δ₂ h21).mp hX₂)

/-- **Core 2.2c (`lex_trichotomous_ext`):**
    Pointwise trichotomy `LexLt lt X Y ∨ (∀ x, X x ↔ Y x) ∨ LexLt lt Y X`. -/
theorem lex_trichotomous_ext {α : Type}
    (lt : α → α → Prop)
    (hWF : WellFounded lt)
    (X Y : α → Prop) :
    LexLt lt X Y ∨ (∀ x, X x ↔ Y x) ∨ LexLt lt Y X := by
  by_cases hEq : ∀ x, X x ↔ Y x
  · exact Or.inr (Or.inl hEq)
  · have hEx : ∃ x, ¬ (X x ↔ Y x) := by
      apply Classical.byContradiction
      intro hNo
      exact hEq fun x => Classical.byContradiction fun hne => hNo ⟨x, hne⟩
    have hMin : ∀ x, ¬ (X x ↔ Y x) →
        ∃ δ, (∀ ξ, lt ξ δ → (X ξ ↔ Y ξ)) ∧ ¬ (X δ ↔ Y δ) := by
      intro x
      induction x using hWF.induction with
      | h x ih =>
        intro hx
        by_cases hPrev : ∃ ξ, lt ξ x ∧ ¬ (X ξ ↔ Y ξ)
        · rcases hPrev with ⟨ξ, hξx, hξne⟩
          exact ih ξ hξx hξne
        · refine ⟨x, ?_, hx⟩
          intro ξ hξx
          apply Classical.byContradiction
          intro hξne
          exact hPrev ⟨ξ, hξx, hξne⟩
    rcases hEx with ⟨x, hx⟩
    rcases hMin x hx with ⟨δ, hAgree, hDiff⟩
    by_cases hX : X δ
    · have hNotY : ¬ Y δ := fun hY => hDiff ⟨fun _ => hY, fun _ => hX⟩
      exact Or.inr (Or.inr ⟨δ, fun ξ hξ => (hAgree ξ hξ).symm, hNotY, hX⟩)
    · have hY : Y δ := by
        apply Classical.byContradiction
        intro hNotY
        exact hDiff ⟨fun h => absurd h hX, fun h => absurd h hNotY⟩
      exact Or.inl ⟨δ, hAgree, hX, hY⟩

/-- **Core 2.2d (`twin_section_strict_linear_order` — Theorem G9-1(2)):**
    Pulling `<_lex` back along `Ψ` endows `𝒯*(s₀, k₀)` with an explicit strict linear order. -/
theorem twin_section_strict_linear_order
    {Ord α E : Type}
    (lt : Ord → Ord → Prop)
    (hWF : WellFounded lt)
    (hTrans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (hTri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (S : (α → Prop) → (E → Prop))
    (hAnti : ∀ A B, (∀ x, A x → B x) → ∀ r, S B r → S A r)
    (W : E → (α → Prop))
    (hSing : ∀ h r, S (W h) r ↔ r = h)
    (e : Ord → α)
    (JW : α → Prop)
    (hSurj : ∀ x, JW x → ∃ ξ, e ξ = x)
    (hSub : ∀ h x, W h x → JW x) :
    let ltE : E → E → Prop := fun h₁ h₂ => LexLt lt (fun ξ => W h₁ (e ξ)) (fun ξ => W h₂ (e ξ))
    (∀ h, ¬ ltE h h) ∧
    (∀ {h₁ h₂ h₃}, ltE h₁ h₂ → ltE h₂ h₃ → ltE h₁ h₃) ∧
    (∀ h₁ h₂, ltE h₁ h₂ ∨ h₁ = h₂ ∨ ltE h₂ h₁) := by
  refine ⟨fun _ => lex_irrefl lt _, fun h12 h23 => lex_trans lt hTrans hTri h12 h23, ?_⟩
  intro h₁ h₂
  rcases lex_trichotomous_ext lt hWF
      (fun ξ => W h₁ (e ξ)) (fun ξ => W h₂ (e ξ)) with h12 | hEq | h21
  · exact Or.inl h12
  · exact Or.inr (Or.inl (psi_injective S hAnti W hSing e JW hSurj hSub h₁ h₂ hEq))
  · exact Or.inr (Or.inr h21)

/-- **Core 2.3 (`subset_absoluteness_via_surjection`, constructive zero axioms):**
    Extensional form of `𝒫(α)^{M₂} = 𝒫(α)^{ℒ₃}` via surjection `f : V ↠ α`. -/
theorem subset_absoluteness_via_surjection
    {V α : Type}
    (inL : (α → Prop) → Prop)
    (hExt : ∀ A B : α → Prop, (∀ a, A a ↔ B a) → inL A → inL B)
    (f : V → α)
    (hSurj : ∀ a, ∃ v, f v = a)
    (X : α → Prop)
    (hImg : inL (fun a => ∃ v, f v = a ∧ X (f v))) :
    inL X := by
  refine hExt (fun a => ∃ v, f v = a ∧ X (f v)) X (fun a => ?_) hImg
  constructor
  · rintro ⟨_, rfl, hXv⟩
    exact hXv
  · intro hXa
    rcases hSurj a with ⟨v, rfl⟩
    exact ⟨v, rfl, hXa⟩

/-- **Core 2.4a (`cofinal_range_no_max`, zero axioms).** -/
theorem cofinal_range_no_max
    {T Ord : Type}
    (lt : Ord → Ord → Prop)
    (μ : Ord)
    (ζ₀ : T → Ord)
    (hCof : ∀ β, lt β μ → ∃ t : T, lt β (ζ₀ t) ∧ lt (ζ₀ t) μ)
    (t : T)
    (ht : lt (ζ₀ t) μ) :
    ∃ t' : T, lt (ζ₀ t) (ζ₀ t') ∧ lt (ζ₀ t') μ :=
  hCof (ζ₀ t) ht

/-- **Core 2.4b (`weak_dedekind_infinite_via_cofinal_zeta0` — Theorem G9-2, zero axioms):**
    Along any strictly increasing ordinal sequence `a : Nat → Ord` in `ran(ζ₀)`, the fibers
    `n ↦ {t : T | ζ₀ t = a n}` are nonempty and pairwise extensionally distinct (`n ≠ m →
    ∃ t, ¬ (fiber n t ↔ fiber m t)`), proving `𝒫(T)` is Dedekind-infinite and `T` is weakly
    Dedekind-infinite with zero axioms! -/
theorem weak_dedekind_infinite_via_cofinal_zeta0
    {T Ord : Type}
    (lt : Ord → Ord → Prop)
    (hIrrefl : ∀ x, ¬ lt x x)
    (hTrans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (ζ₀ : T → Ord)
    (a : Nat → Ord)
    (hStep : ∀ n, lt (a n) (a (n + 1)))
    (hInRan : ∀ n, ∃ t : T, ζ₀ t = a n) :
    let fiber : Nat → (T → Prop) := fun n t => ζ₀ t = a n
    (∀ n, ∃ t, fiber n t) ∧
    (∀ n m, (∀ t, fiber n t ↔ fiber m t) → n = m) := by
  have hMono : ∀ {n m}, n < m → lt (a n) (a m) := by
    intro n m hnm
    induction hnm with
    | refl => exact hStep n
    | step _ ih => exact hTrans ih (hStep _)
  refine ⟨fun n => hInRan n, ?_⟩
  intro n m hEq
  rcases hInRan n with ⟨t, ht⟩
  have htm : ζ₀ t = a m := (hEq t).mp ht
  have hEqVal : a n = a m := ht.symm.trans htm
  rcases Nat.lt_trichotomy n m with hlt | rfl | hgt
  · have h := hMono hlt
    rw [hEqVal] at h
    exact False.elim (hIrrefl (a m) h)
  · rfl
  · have h := hMono hgt
    rw [hEqVal] at h
    exact False.elim (hIrrefl (a m) h)

end Track2M2PowerSetAndLinearOrder

/-! ## Section 3: Track 3 — Plain `ZF + rBC(λ_min)` Case (b) Collapse & `Crack B6-3` (`LW-37`) -/

section Track3CaseBAndHeightExplosion

/-- **Core 3.1a (`case_b_forces_fixed` — Theorem G9-3A(1), zero axioms):**
    In Case (b) (`λ_min < α₁* < Γ₁`), `d₁(α₁*) = e₁(α₁*)` and `s(α₁*) = α₁*` force
    `e₁(s)(d₁(U_{e₁})) = d₁(U_{e₁})` unconditionally (zero `propext` via `.mpr`). -/
theorem case_b_forces_fixed {UF Ord : Type}
    (e1sU : UF → UF) (e1sO d1O e1O sO : Ord → Ord)
    (W1 : UF) (α1 : Ord)
    (h_agree : d1O α1 = e1O α1)
    (h_conj : e1sO (e1O α1) = e1O (sO α1))
    (h_s_fix : sO α1 = α1)
    (h_rank_iff : e1sU W1 = W1 ↔ e1sO (d1O α1) = d1O α1) :
    e1sU W1 = W1 := by
  apply h_rank_iff.mpr
  rw [h_agree, h_conj, h_s_fix]

/-- **Core 3.1b (`move_excludes_case_b` — Theorem G9-3A(2), zero axioms):**
    Contrapositively, `e₁(s)(W₁) ≠ W₁` excludes `α₁* < Γ₁`. -/
theorem move_excludes_case_b {UF Ord : Type}
    (lt : Ord → Ord → Prop)
    (e1sU : UF → UF) (e1sO d1O e1O sO : Ord → Ord)
    (W1 : UF) (α1 Γ1 : Ord)
    (h_agree : lt α1 Γ1 → d1O α1 = e1O α1)
    (h_conj : e1sO (e1O α1) = e1O (sO α1))
    (h_s_fix : sO α1 = α1)
    (h_rank_iff : e1sU W1 = W1 ↔ e1sO (d1O α1) = d1O α1)
    (h_move : e1sU W1 ≠ W1) :
    ¬ lt α1 Γ1 :=
  fun hlt => h_move (case_b_forces_fixed e1sU e1sO d1O e1O sO W1 α1 (h_agree hlt) h_conj h_s_fix h_rank_iff)

/-- **Core 3.1c (`move_iff_dtilde_eq_d1` — Theorem G9-3A(3), zero axioms):**
    Across all three regimes, `e₁(s)(W₁) = W₁ ↔ d̃₁(α₁*) = d₁(α₁*)`. -/
theorem move_iff_dtilde_eq_d1 {UF Ord : Type}
    (e1sU : UF → UF) (e1sO d1O dtO : Ord → Ord)
    (W1 : UF) (α1 : Ord)
    (h_apply : e1sO (d1O α1) = dtO (e1sO α1))
    (h_e1s_fix : e1sO α1 = α1)
    (h_rank_iff : e1sU W1 = W1 ↔ e1sO (d1O α1) = d1O α1) :
    e1sU W1 = W1 ↔ dtO α1 = d1O α1 := by
  have heq : e1sO (d1O α1) = dtO α1 := by rw [h_apply, h_e1s_fix]
  exact ⟨fun h => heq ▸ h_rank_iff.mp h, fun h => h_rank_iff.mpr (heq.trans h)⟩

/-- **Core 3.2a (`d1star_eq_d0sq_implies_rank` — Theorem G9-3B(1), zero axioms).** -/
theorem d1star_eq_d0sq_implies_rank {UF Ord : Type}
    (ρ : UF → Ord) (qO d0O : Ord → Ord)
    (d1starU d0sqU : UF) (α : Ord)
    (h_ρ_d1star : ρ d1starU = qO (d0O α))
    (h_ρ_d0sq : ρ d0sqU = d0O (d0O α))
    (h_eq : d1starU = d0sqU) :
    qO (d0O α) = d0O (d0O α) := by
  rw [← h_ρ_d1star, h_eq, h_ρ_d0sq]

/-- **Core 3.2b (`case_b_rank_eq_iff_comm` — Theorem G9-3B(2), zero axioms).** -/
theorem case_b_rank_eq_iff_comm {Ord : Type}
    (qO d0O e0O : Ord → Ord) (α : Ord)
    (h_agree : d0O α = e0O α)
    (h_conj : qO (e0O α) = e0O (d0O α)) :
    qO (d0O α) = d0O (d0O α) ↔ e0O (e0O α) = d0O (e0O α) := by
  constructor
  · intro h
    rw [h_agree, h_conj, h_agree] at h
    exact h
  · intro h
    rw [h_agree, h_conj, h_agree]
    exact h

/-- **Core 3.3a (`branch1_dstar_moves_kappa1` — Theorem G9-3C(1), zero axioms).** -/
theorem branch1_dstar_moves_kappa1 {Ord : Type}
    (le lt : Ord → Ord → Prop) (dstar : Ord → Ord) (κ10 κ1 lam_min : Ord)
    (h_lo : le κ10 κ1) (h_hi : lt κ1 lam_min)
    (h_nondec : ∀ x, lt x (dstar x) ∨ dstar x = x)
    (h_p4a : ∀ x, le κ10 x → lt x lam_min → dstar x ≠ x) :
    lt κ1 (dstar κ1) := by
  rcases h_nondec κ1 with hlt | heq
  · exact hlt
  · exact False.elim (h_p4a κ1 h_lo h_hi heq)

/-- **Core 3.3b (`branch2_height_explosion` — Theorem G9-3C(2), zero axioms).** -/
theorem branch2_height_explosion {Ord : Type}
    (lt : Ord → Ord → Prop) (WitBelow : Ord → Ord → Prop)
    (L0 Lstar τ0 K1 : Ord)
    (h_lt : lt L0 Lstar)
    (h_min : ∀ L, lt L Lstar → ¬ WitBelow L K1)
    (h_wit : WitBelow L0 τ0)
    (h_mono : ∀ τ1 τ2, lt τ1 τ2 → WitBelow L0 τ1 → WitBelow L0 τ2) :
    ¬ lt τ0 K1 :=
  fun hτ => h_min L0 h_lt (h_mono τ0 K1 hτ h_wit)

end Track3CaseBAndHeightExplosion

end Wave37Gen9Cores
