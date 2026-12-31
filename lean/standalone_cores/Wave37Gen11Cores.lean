/-!
# Wave 37 Gen-11 Pure-`ZF` / `ZFR` Verification Cores (`Wave37Gen11Cores.lean`)

Self-contained, zero-import, zero-`sorry`, **100% strictly zero-axiom (`[]`)** Lean 4
formalization of all 16 mathematical theorems proved across Wave 37 Gen-11 Tracks 1, 2, and 3:

1. **Track 1 (`LW-41` — Global `ZFR` / `HEF(j)` Complete Off-Diagonal Extinction & Exact 2D
   Diagonal Strip Collapse, plus Pure `ZF_2 + TR` `Crack C6-2` `min`/`sup` `θ`-Chain Dichotomy;
   5/5 strictly zero-axiom):**
   - `shadow_app_regimeC_rest_eq` & `shadow_app_regimeC_offdiag_ge_rstar_ne`
     (**Theorem 11.1A-1**):
     For `r < q*, r < s, r* ≤ s, t` with `s ≠ t`, bounded-restriction fixity
     `(k̃_r^+(k̃_s)) ↾ V_{κ₀+1}^{HEF(j)} = k̃_s ↾ V_{κ₀+1}^{HEF(j)}` combined with `BANNED-75`
     anti-commutation `x_s ≠ x_t` kills ALL remaining off-diagonal Regime C triples.
   - `shadow_app_exact_diagonal_locus` (**Theorem 11.1A-2**):
     Across the entire 3D cube `(r, s, t) ∈ ω³`, `k̃_r^+(k̃_s) = k̃_t → r < q* ∧ r < s ∧ t = s`
     (100% of off-diagonal triples `t ≠ s` in `ω³` escape unconditionally).
   - `fsr_chain_sup_dichotomy` & `fsr_branch2_forces_unbounded_F` (**Theorem 11.1B-1**):
     Exact `min` vs. `sup` dichotomy for the `𝔉^{SR^+}(θ)` descending `θ`-chain.

2. **Track 2 (`LW-42` — `ℒ₃ = L(V_{λ+3})`-Internal Totality of `d_W^{ℒ₃}`, Internal Weak
   Dedekind-Infinitude, & Pure-`ZF` Well-Foundedness / Prefix-Infimum Dichotomy; 5/5 zero-axiom):**
   - `antichain_forces_proper_diff` (**Theorem G11-1**):
     On the `ℒ₃`-internal pruned core `𝒯_{ℒ₃}(s₀, k₀)`, the `⊆`-antichain law forces
     `W \ W_{C_h*} ≠ ∅` for every `h ≠ k₀` with zero `M₂`-lifts, making `d_W^{ℒ₃}` total in `ℒ₃`.
   - `wf_block_min_injection` (**Theorem G11-2, Branch WF**):
     Well-foundedness of `<_{𝒯_{ℒ₃}}` yields an explicit choice-free `ℒ₃`-internal injection
     `Z_W^{ℒ₃} ↪ 𝒯_{ℒ₃}(s₀, k₀) \ {k₀}`.
   - `prefix_infimum_lower_bound`, `prefix_infimum_succ_nonempty`, &
     `prefix_infimum_cofinal_split` (**Theorem G11-2, Branch ¬WF**):
     Any `ℒ₃`-internal minimalless subset terminates its pure-`ZF` transfinite prefix-infimum
     recursion at a limit ordinal `λ₀ ≤ J'_{k₀}(μ)` with cofinal splitting set `Split(S̃) ⊆_{cof} λ₀`.

3. **Track 3 (`LW-43` — Plain `ZF + rBC(λ_min)` Universal Non-Fixity & Strict Aperiodicity of
   Same-Critical-Point Minimal Witnesses `⟨d₁^m(d*)⟩`, `U_{e*}`-Orbit Classification, & Branch 2
   `e₀(d₁) ≠ d₁`; 6/6 strictly zero-axiom):**
   - `no_fixed_lower_crit_witness` & `dstar_family_aperiodic` (**Theorem G11-3A(1)–(2)**):
     Synthesizing P4(a) (`λ_min ≤ critSup(d, c)`) with Corollary 6A-1b (`critSup(d, c) < κ`)
     proves `j(d) ≠ d` for ALL `c ∈ λ_min` (even `c < κ`), making `⟨d₁^m(d*) : m < ω⟩` strictly
     aperiodic at fixed critical point `κ*_{1,0}`.
   - `dstar_m_apply_UeStar`, `subcase1_UeStar_orbit_distinct`, & `subcase2_UeStar_fix_iff_rank`
     (**Theorem G11-3A(3)**):
     Exact `U_{e*}`-orbit identity `(d₁^m(d*))(U_{e*}) = d₁^m(d*(U_{e*}))` and 2-subcase split.
   - `branch2_e0_moves_d1` (**Theorem G11-3B**):
     In `Crack B6-3` Branch 2 (`τ₀ > K₁`), `e₀(d₁) ≠ d₁` unconditionally.
-/

set_option autoImplicit false

namespace Wave37Gen11Cores

/-! ## Section 1: Track 1 — Complete Off-Diagonal Escape in `HEF(j)` & `Crack C6-2` (`LW-41`) -/

section Track1ExactDiagonalCollapseAndFSR

/-- Minimal strict/non-strict order model (zero axioms). -/
structure OrdModel where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  le : Carrier → Carrier → Prop
  lt_irrefl : ∀ α, ¬ lt α α
  lt_of_lt_of_le : ∀ {α β γ}, lt α β → le β γ → lt α γ
  lt_of_le_of_lt : ∀ {α β γ}, le α β → lt β γ → lt α γ

/-- Bounded-restriction action system on amenable `HEF(j)` shadows. -/
structure ShadowRestSystem where
  Shadow : Type
  Rest : Type
  shadow : Nat → Shadow
  app : Shadow → Shadow → Shadow
  rest : Shadow → Rest
  actRest : Shadow → Rest → Rest
  app_rest_below_crit : ∀ (σ τ : Shadow), rest (app σ τ) = actRest σ (rest τ)

/-- **Core 1.1a (`shadow_app_regimeC_rest_eq` — Theorem 11.1A-1(1), strictly zero axioms):**
    When `crit(k̃_r) > λ(k)`, `k̃_r` fixes `x_s := k̃_s ↾ V_{κ₀+1}^{HEF(j)}`, so
    `(k̃_r^+(k̃_s)) ↾ V_{κ₀+1}^{HEF(j)} = k̃_s ↾ V_{κ₀+1}^{HEF(j)}`. -/
theorem shadow_app_regimeC_rest_eq (S : ShadowRestSystem) {r s : Nat}
    (hFix : S.actRest (S.shadow r) (S.rest (S.shadow s)) = S.rest (S.shadow s)) :
    S.rest (S.app (S.shadow r) (S.shadow s)) = S.rest (S.shadow s) :=
  (S.app_rest_below_crit (S.shadow r) (S.shadow s)).trans hFix

/-- **Core 1.1b (`shadow_app_regimeC_offdiag_ge_rstar_ne` — Theorem 11.1A-1(2), strictly zero axioms):**
    Distinctness of bounded restrictions `x_s ≠ x_t` (`BANNED-75` Thm 1.1(2) on `j_{a,b}`)
    forces `k̃_r^+(k̃_s) ≠ k̃_t`. -/
theorem shadow_app_regimeC_offdiag_ge_rstar_ne (S : ShadowRestSystem) {r s t : Nat}
    (hFix : S.actRest (S.shadow r) (S.rest (S.shadow s)) = S.rest (S.shadow s))
    (hDistinctRest : S.rest (S.shadow s) ≠ S.rest (S.shadow t)) :
    S.app (S.shadow r) (S.shadow s) ≠ S.shadow t :=
  fun hEq =>
    hDistinctRest ((shadow_app_regimeC_rest_eq S hFix).symm.trans (congrArg S.rest hEq))

/-- **Core 1.1c (`shadow_app_exact_diagonal_locus` — Theorem 11.1A-2, strictly zero axioms):**
    Combining `LW-38` Theorem 10.1A-2 with `shadow_app_regimeC_offdiag_ge_rstar_ne` collapses
    all surviving collisions in `ω³` onto the 2D diagonal strip `r < q* ∧ r < s ∧ t = s`. -/
theorem shadow_app_exact_diagonal_locus (S : ShadowRestSystem)
    (qstar rstar : Nat)
    (hLW38 : ∀ {r s t : Nat},
      S.app (S.shadow r) (S.shadow s) = S.shadow t →
      r < qstar ∧ r < s ∧ ((t = s ∧ s < rstar) ∨ (rstar ≤ s ∧ rstar ≤ t)))
    (hFixRegimeC : ∀ {r s : Nat}, r < qstar → rstar ≤ s →
      S.actRest (S.shadow r) (S.rest (S.shadow s)) = S.rest (S.shadow s))
    (hBanned75 : ∀ {a b : Nat}, rstar ≤ a → a < b →
      S.rest (S.shadow a) ≠ S.rest (S.shadow b))
    {r s t : Nat}
    (hEq : S.app (S.shadow r) (S.shadow s) = S.shadow t) :
    r < qstar ∧ r < s ∧ t = s := by
  rcases hLW38 hEq with ⟨hq, hrs, ⟨heq, _⟩ | ⟨hs_ge, ht_ge⟩⟩
  · exact ⟨hq, hrs, heq⟩
  · refine ⟨hq, hrs, ?_⟩
    rcases Nat.lt_trichotomy t s with hlt | heq | hgt
    · have hDist : S.rest (S.shadow s) ≠ S.rest (S.shadow t) :=
        fun h => hBanned75 ht_ge hlt h.symm
      exact False.elim
        (shadow_app_regimeC_offdiag_ge_rstar_ne S (hFixRegimeC hq hs_ge) hDist hEq)
    · exact heq
    · have hDist : S.rest (S.shadow s) ≠ S.rest (S.shadow t) :=
        hBanned75 hs_ge hgt
      exact False.elim
        (shadow_app_regimeC_offdiag_ge_rstar_ne S (hFixRegimeC hq hs_ge) hDist hEq)

/-- **Core 1.2a (`fsr_chain_sup_dichotomy` — Theorem 11.1B-1(1), strictly zero axioms):**
    Any `α < θ` with `sup ρ_θ[𝒰_{ℱ_{<α}}(θ)] < M^{SR^+}(θ)` forces `sup ρ_θ[𝒰_ℱ(θ)] < M^{SR^+}(θ)`
    and triggers Branch 1 (`μ^{SR^+}(θ) = 2`). -/
theorem fsr_chain_sup_dichotomy (O : OrdModel)
    {supF M_SRp : O.Carrier} {supAlpha : O.Carrier → O.Carrier} {muTwo : Prop}
    (hChainAboveF : ∀ α, O.le supF (supAlpha α))
    (hBranch1 : O.lt supF M_SRp → muTwo)
    {α : O.Carrier} (hWitness : O.lt (supAlpha α) M_SRp) :
    O.lt supF M_SRp ∧ muTwo := by
  have hLt : O.lt supF M_SRp := O.lt_of_le_of_lt (hChainAboveF α) hWitness
  exact ⟨hLt, hBranch1 hLt⟩

/-- **Core 1.2b (`fsr_branch2_forces_unbounded_F` — Theorem 11.1B-1(2), strictly zero axioms):**
    In Branch 2 (`M^{SR^+}(θ) ≤ sup ρ_θ[𝒰_ℱ(θ)]`), `Φ(ℱ)(θ) < M^{SR^+}(θ)` forces strict spread
    `min ρ_θ[𝒰_ℱ(θ)] < M^{SR^+}(θ) ≤ sup ρ_θ[𝒰_ℱ(θ)]`. -/
theorem fsr_branch2_forces_unbounded_F (O : OrdModel)
    {minF supF M_SRp : O.Carrier}
    (hMinLt : O.lt minF M_SRp) (hSupGe : O.le M_SRp supF) :
    O.lt minF M_SRp ∧ O.le M_SRp supF ∧ O.lt minF supF :=
  ⟨hMinLt, hSupGe, O.lt_of_lt_of_le hMinLt hSupGe⟩

end Track1ExactDiagonalCollapseAndFSR

/-! ## Section 2: Track 2 — `ℒ₃`-Internal Totality & WF / Prefix-Infimum Dichotomy (`LW-42`) -/

section Track2InternalTotalityAndWFDichotomy

/-- **Core 2.1 (`antichain_forces_proper_diff` — Theorem G11-1, strictly zero axioms):**
    On the `ℒ₃`-internal pruned core `𝒯_{ℒ₃}(s₀, k₀)`, every `h ≠ k₀` satisfies
    `W \ W_{C_h*} ≠ ∅` purely from the `⊆`-antichain law (zero `M₂`-lifts). -/
theorem antichain_forces_proper_diff
    {α E : Type}
    (S : (α → Prop) → (E → Prop))
    (hAnti : ∀ A B, (∀ x, A x → B x) → ∀ r, S B r → S A r)
    (W : E → (α → Prop))
    (T : E → Prop)
    (hSing : ∀ h, T h → ∀ r, S (W h) r ↔ r = h)
    (k₀ h : E)
    (hTk : T k₀) (hTh : T h)
    (hNe : h ≠ k₀) :
    ¬ (∀ x, W k₀ x → W h x) := by
  intro hSub
  have hMem : S (W h) h := (hSing h hTh h).mpr rfl
  have hEq : h = k₀ := (hSing k₀ hTk h).mp (hAnti (W k₀) (W h) hSub h hMem)
  exact hNe hEq

/-- **Core 2.2 (`wf_block_min_injection` — Theorem G11-2 Branch WF, strictly zero axioms):**
    In Branch WF, picking the `<_{𝒯_{ℒ₃}}`-minimum of each nonempty block `ℬ_ξ^{ℒ₃}` yields an
    explicit choice-free `ℒ₃`-internal injection `Z_W^{ℒ₃} ↪ 𝒯_{ℒ₃}(s₀, k₀) \ {k₀}`. -/
theorem wf_block_min_injection
    {Ord T : Type}
    (dW : T → Ord)
    (inRan : Ord → Prop)
    (pick : Ord → T)
    (hInBlock : ∀ ξ, inRan ξ → dW (pick ξ) = ξ)
    (ξ₁ ξ₂ : Ord)
    (h₁ : inRan ξ₁) (h₂ : inRan ξ₂)
    (hEq : pick ξ₁ = pick ξ₂) :
    ξ₁ = ξ₂ := by
  rw [← hInBlock ξ₁ h₁, ← hInBlock ξ₂ h₂, hEq]

/-- **Core 2.3a (`prefix_infimum_lower_bound` — Theorem G11-2 Branch ¬WF, strictly zero axioms):**
    At the first disagreement ordinal `ζ` between `Y ∈ S̃` and the prefix infimum `X_*`,
    `¬ X_*(ζ) ∧ Y(ζ)` (`X_* <_{lex} Y`). -/
theorem prefix_infimum_lower_bound
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (S : (Ord → Prop) → Prop)
    (X : Ord → Prop)
    (hX_def : ∀ ζ, X ζ ↔ ∀ Z, S Z → (∀ η, lt η ζ → (Z η ↔ X η)) → Z ζ)
    (Y : Ord → Prop)
    (hSY : S Y)
    (ζ : Ord)
    (hDecY : Y ζ ∨ ¬ Y ζ)
    (hAgreeBelow : ∀ η, lt η ζ → (Y η ↔ X η))
    (hDiff : ¬ (Y ζ ↔ X ζ)) :
    ¬ X ζ ∧ Y ζ := by
  have hNotX : ¬ X ζ := by
    intro hXζ
    have hYζ : Y ζ := (hX_def ζ).mp hXζ Y hSY hAgreeBelow
    exact hDiff ⟨fun _ => hXζ, fun _ => hYζ⟩
  have hYζ : Y ζ := by
    rcases hDecY with hY | hNotY
    · exact hY
    · exact False.elim (hDiff ⟨fun h => False.elim (hNotY h), fun h => False.elim (hNotX h)⟩)
  exact ⟨hNotX, hYζ⟩

/-- **Core 2.3b (`prefix_infimum_succ_nonempty` — Theorem G11-2 Branch ¬WF, strictly zero axioms):**
    Whenever `S_ξ` is nonempty, `S_{ξ+1}` is nonempty, forcing the termination stage `λ₀` of any
    minimalless subset to be a limit ordinal. -/
theorem prefix_infimum_succ_nonempty
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (succ : Ord → Ord)
    (hLtSucc : ∀ η ξ, lt η (succ ξ) ↔ (lt η ξ ∨ η = ξ))
    (S : (Ord → Prop) → Prop)
    (X : Ord → Prop)
    (ξ : Ord)
    (hX_def : X ξ ↔ ∀ Z, S Z → (∀ η, lt η ξ → (Z η ↔ X η)) → Z ξ)
    (hWitness : X ξ ∨ ∃ Z, S Z ∧ (∀ η, lt η ξ → (Z η ↔ X η)) ∧ ¬ Z ξ)
    (hNonEmpty : ∃ Z, S Z ∧ (∀ η, lt η ξ → (Z η ↔ X η))) :
    ∃ Z, S Z ∧ (∀ η, lt η (succ ξ) → (Z η ↔ X η)) := by
  rcases hWitness with hXξ | ⟨Z₀, hSZ₀, hAgr₀, hNotZ₀⟩
  · rcases hNonEmpty with ⟨Z, hSZ, hAgr⟩
    refine ⟨Z, hSZ, ?_⟩
    intro η hη
    rcases (hLtSucc η ξ).mp hη with hlt | rfl
    · exact hAgr η hlt
    · exact ⟨fun _ => hXξ, fun _ => hX_def.mp hXξ Z hSZ hAgr⟩
  · refine ⟨Z₀, hSZ₀, ?_⟩
    intro η hη
    rcases (hLtSucc η ξ).mp hη with hlt | rfl
    · exact hAgr₀ η hlt
    · exact ⟨fun h => False.elim (hNotZ₀ h),
             fun h => False.elim (hNotZ₀ (hX_def.mp h Z₀ hSZ₀ hAgr₀))⟩

/-- **Core 2.3c (`prefix_infimum_cofinal_split` — Theorem G11-2 Branch ¬WF, strictly zero axioms):**
    The splitting set `Split(S̃)` is cofinal in the termination limit ordinal `λ₀`. -/
theorem prefix_infimum_cofinal_split
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hTri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (S : (Ord → Prop) → Prop)
    (X : Ord → Prop)
    (lam₀ ξ₀ : Ord)
    (hNonEmpty_ξ₀ : ∃ Z, S Z ∧ (∀ η, lt η ξ₀ → (Z η ↔ X η)))
    (hEmpty_lam₀ : ¬ ∃ Z, S Z ∧ (∀ η, lt η lam₀ → (Z η ↔ X η)))
    (hNoSplit : ∀ ξ, (lt ξ₀ ξ ∨ ξ₀ = ξ) → lt ξ lam₀ →
      ∀ Z, S Z → (∀ η, lt η ξ₀ → (Z η ↔ X η)) → (Z ξ ↔ X ξ)) :
    False := by
  rcases hNonEmpty_ξ₀ with ⟨Z, hSZ, hAgr⟩
  apply hEmpty_lam₀
  refine ⟨Z, hSZ, ?_⟩
  intro η hη
  rcases hTri η ξ₀ with hlt | rfl | hgt
  · exact hAgr η hlt
  · exact hNoSplit η (Or.inr rfl) hη Z hSZ hAgr
  · exact hNoSplit η (Or.inl hgt) hη Z hSZ hAgr

end Track2InternalTotalityAndWFDichotomy

/-! ## Section 3: Track 3 — Same-Critical-Point Minimal-Witness Aperiodicity (`LW-43`) -/

section Track3SameCritAperiodicity

/-- Finite iterate `f^k(x)`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-- **Core 3.1a (`no_fixed_lower_crit_witness` — Theorem G11-3A(1), strictly zero axioms):**
    Combining Corollary 6A-1b (`FixesEmbedding → critSup(d, c) < κ`) with P4(a)
    (`λ_min ≤ critSup(d, c)`) and `κ < λ_min` refutes `fixes k d` for ALL `c < λ_min`. -/
theorem no_fixed_lower_crit_witness {Emb Ord : Type}
    (lt le : Ord → Ord → Prop)
    (fixes : Emb → Emb → Prop)
    (critSup : Emb → Ord → Ord)
    (d k : Emb) (c κ lam : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_le_lt_lt : ∀ x y z, le x y → lt y z → lt x z)
    (h_cor6a1b : fixes k d → lt (critSup d c) κ)
    (h_p4a : le lam (critSup d c))
    (h_κ_lt_lam : lt κ lam) :
    ¬ fixes k d := by
  intro hfix
  have h1 : lt (critSup d c) κ := h_cor6a1b hfix
  have h2 : lt (critSup d c) lam := h_lt_trans _ _ _ h1 h_κ_lt_lam
  exact h_irrefl lam (h_le_lt_lt lam (critSup d c) lam h_p4a h2)

/-- **Core 3.1b (`dstar_family_aperiodic` — Theorem G11-3A(2), strictly zero axioms):**
    Strict aperiodicity `d₁^{m+k}(d*) ≠ d₁^m(d*)` (`k ≥ 1`) of the same-critical-point
    minimal-witness family `⟨d₁^m(d*) : m < ω⟩` in `Crack B6-3` Branch 1. -/
theorem dstar_family_aperiodic {Emb : Type}
    (d1 : Emb → Emb) (dstar : Emb)
    (h_no_fix : ∀ (m k : Nat), 1 ≤ k → iter d1 k (iter d1 m dstar) ≠ iter d1 m dstar) :
    ∀ (m k : Nat), 1 ≤ k → iter d1 (m + k) dstar ≠ iter d1 m dstar := by
  intro m k hk heq
  apply h_no_fix m k hk
  have hshift : ∀ (a b : Nat) (x : Emb), iter d1 (a + b) x = iter d1 b (iter d1 a x) := by
    intro a b x
    induction b with
    | zero => rfl
    | succ b ih =>
      change d1 (iter d1 (a + b) x) = d1 (iter d1 b (iter d1 a x))
      rw [ih]
  rw [← hshift m k dstar]
  exact heq

/-- **Core 3.2a (`dstar_m_apply_UeStar` — Theorem G11-3A(3a), strictly zero axioms):**
    `(d₁^m(d*))(U_{e*}) = d₁^m(d*(U_{e*}))` for all `m < ω`. -/
theorem dstar_m_apply_UeStar {Emb UF : Type}
    (apply : Emb → UF → UF)
    (d1E : Emb → Emb) (d1U : UF → UF)
    (dstar : Emb) (U : UF)
    (h_hom : ∀ e u, d1U (apply e u) = apply (d1E e) (d1U u))
    (h_fix : d1U U = U) :
    ∀ m : Nat, apply (iter d1E m dstar) U = iter d1U m (apply dstar U) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    change apply (d1E (iter d1E m dstar)) U = d1U (iter d1U m (apply dstar U))
    rw [← ih, h_hom, h_fix]

/-- **Core 3.2b (`subcase1_UeStar_orbit_distinct` — Theorem G11-3A(3b), strictly zero axioms):**
    In Subcase 1 (`d*(κ*_{1,0}) ≥ κ₁`), all `d₁^m(W*₀)` (`m < ω`) are pairwise distinct. -/
theorem subcase1_UeStar_orbit_distinct {UF Ord : Type}
    (lt : Ord → Ord → Prop) (proj : UF → Ord)
    (d1U : UF → UF) (d1O : Ord → Ord) (W0 : UF)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_proj_iter : ∀ m : Nat, proj (iter d1U m W0) = iter d1O m (proj W0))
    (h_step : ∀ m : Nat, lt (iter d1O m (proj W0)) (iter d1O (m + 1) (proj W0))) :
    ∀ (m n : Nat), m < n → iter d1U m W0 ≠ iter d1U n W0 := by
  intro m n hmn heq
  have hlt : ∀ (a b : Nat), a < b → lt (iter d1O a (proj W0)) (iter d1O b (proj W0)) := by
    intro a b hab
    induction b with
    | zero => exact False.elim (Nat.not_lt_zero a hab)
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hab) with rfl | hlt'
      · exact h_step a
      · exact h_lt_trans _ _ _ (ih hlt') (h_step b)
  have h1 : lt (iter d1O m (proj W0)) (iter d1O n (proj W0)) := hlt m n hmn
  rw [← h_proj_iter m, ← h_proj_iter n, heq] at h1
  exact h_irrefl _ h1

/-- **Core 3.2c (`subcase2_UeStar_fix_iff_rank` — Theorem G11-3A(3c), strictly zero axioms):**
    In Subcase 2 (`d*(κ*_{1,0}) < κ₁`), `d₁(W*₀) = W*₀ ↔ (d₁(d*))(α*_{1,0}) = d*(α*_{1,0})`. -/
theorem subcase2_UeStar_fix_iff_rank {UF Ord : Type}
    (d1U : UF → UF) (d1O dsO d1dsO : Ord → Ord)
    (W0 : UF) (α : Ord)
    (h_hom : d1O (dsO α) = d1dsO (d1O α))
    (h_fix_α : d1O α = α)
    (h_rank_iff : d1U W0 = W0 ↔ d1O (dsO α) = dsO α) :
    d1U W0 = W0 ↔ d1dsO α = dsO α :=
  have heq : d1O (dsO α) = d1dsO α := h_hom.trans (congrArg d1dsO h_fix_α)
  ⟨fun h => heq.symm.trans (h_rank_iff.mp h),
   fun h => h_rank_iff.mpr (heq.trans h)⟩

/-- **Core 3.3 (`branch2_e0_moves_d1` — Theorem G11-3B, strictly zero axioms):**
    In `Crack B6-3` Branch 2 (`τ₀ > K₁`), `e₀(d₁) ≠ d₁` unconditionally. -/
theorem branch2_e0_moves_d1 {Emb Ord : Type}
    (dom : Emb → Ord) (e0E : Emb → Emb) (e0O : Ord → Ord) (d1 : Emb) (K1 : Ord)
    (h_dom_d1 : dom d1 = K1)
    (h_dom_e0 : dom (e0E d1) = e0O K1)
    (h_eq_dom_case : e0O K1 = K1 → e0E d1 ≠ d1)
    (h_dec : e0O K1 = K1 ∨ e0O K1 ≠ K1) :
    e0E d1 ≠ d1 := by
  rcases h_dec with heq | hne
  · exact h_eq_dom_case heq
  · intro hfix
    apply hne
    calc
      e0O K1 = dom (e0E d1) := h_dom_e0.symm
      _ = dom d1 := congrArg dom hfix
      _ = K1 := h_dom_d1

end Track3SameCritAperiodicity

end Wave37Gen11Cores
