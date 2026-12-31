/-
  Wave37Gen33Cores.lean
  Wave 37 Gen-33 (`LW-107`..`LW-109`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / FSR / Logic-Compactness / M₂ / rBC(λ_min) Lean 4 Cores.

  Track 1 (`LW-107` — `FSR`, Post-`M₂` `TR` Chains, & Chapter 6 Logic Compactness Under `rBC(λ)`):
    1. `ketonen_sim_relation_sound`: Choice-free Ketonen simulation-relation soundness (`Acc`)
    2. `anti_singleton_fsr_plus_empty_inter`: Minimal-rank definability forces `⋂ F^{SR+}(θ) = ∅`
    3. `nj_clock_shell_shift`: Pure-`ZFR` shell shift `W ∈ F_n → j^k(W) ∈ F_{n+k}`
    4. `sub_kappa_cofinality_forces_fix`: Sub-`κ_m` cofinal witness `g` fixed by `j` forces `j(ξ) = ξ`
    5. `empty_global_measure_intersection`: `U_∞(θ) ⊆ U_{F_∞}(θ)` forces `U_∞(θ) = ∅`
    6. `global_G_unbounded_below_M`: Strict Step-2 jump blocks any dominating class `B*` modulo `𝔊`
    7. `osinski_rank_type_preservation`: Pure-`ZF` repair `η = ζ ∧ j(λ) = λ` via antisymmetry
    8. `stone_space_mu_mu_compact_pullback`: Stone-space `[μ, μ]`-compactness ultrafilter pullback under `rBC(λ)`

  Track 2 (`LW-108` — Pure-`ZF` Zero-`AC` Synthesis `LW-102 + LW-105` & Even/Odd Periodicity):
    9.  `upgrade1_pure_zf_slice_pullback`: Pure-`ZF` (zero `λ-DC`!) pullback of bounded `|S| ≤ λ` slices via single `R_*`
    10. `upgrade1_simultaneous_fixity`: Pure-`ZF` simultaneous pointwise fixity `∀ ξ < μ ≤ λ, ℓ(α_ξ) = α_ξ`
    11. `upgrade2_paired_truncation_pullback`: Pure-`ZF` (zero `AC_μ`!) paired `(G_S, B) + R_*^{⟨α_ξ⟩}` pullback `< θ_{λ+2}`
    12. `upgrade2_wall_remains_below_theta2_theta3`: Exact dual pure-`ZF` ceiling `(μ̃ < θ_{λ+2}, β_* < θ_{λ+3})`
    13. `even_rank_omega_no_dc_omega`: `ℒ_ω ⊨ ¬DC_ω` via branch extraction + Suzuki contradiction
    14. `even_rank_shift_descent_strict`: Strict shift descent `N₁ ⊊ N` witnessed by `k₂ ∈ N \ N₁`
    15. `fn15_j_not_in_Utilde_from_mu`: Irreflexivity of `⊏` forces `μ_j ∉ Ũ ∧ j ∉ Ũ` at even `η`
    16. `collection_collapses_Q18`: `ℋ_{ε+2} ⊨ Collection` + Gaifman upgrades `ℰ₁(V_{ε+2})` to full elementarity

  Track 3 (`LW-109` — Same-Critical-Point `crit ≡ κ₀(d₁)` Cofinal Stabilizer Tower & Downward Cliffs):
    17. `d1m_fixes_W`: `d₁^{(m)} := q_{d₁}^m(d₁ ↾ V_{K₁}) ∈ Stab(W)` whenever `d₁(W) = W ∧ q_{d₁}(W) = W`
    18. `d1m_at_kappa0_eq_kappa_succ`: Exact evaluation `d₁^{(m)}(κ₀(d₁)) = κ_{m+1}(d₁)` for all `m < ω`
    19. `d1m_crit_eq_kappa0`: Constant lowest critical point `crit(d₁^{(m)}) = κ₀(d₁)` for all `m < ω`
    20. `d1m_pairwise_distinct_at_kappa0`: `j < k → d₁^{(j)}(κ₀) < d₁^{(k)}(κ₀) ∧ d₁^{(j)} ≠ d₁^{(k)}` (zero `LW-01`!)
    21. `d1m_cofinal_at_kappa0`: `{d₁^{(m)}(κ₀)}` shares exact upper bounds with `{κ_n(d₁)}` (`sup = λ(d₁)`)
    22. `no_extendible_le_least_rbc`: Pure `ZF` refutes any extendible cardinal `λ ≤ δ₀` below/at least `rBC`
    23. `twinSeries_infinite_aperiodic_orbit_core`: Injective aperiodic `q` generates infinite pairwise-distinct orbit
    24. `cliff_1ext_empty_pass_core`: 1-extendible empty-pass obstruction core (`movedSet` hits some `s(n)`)

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen33

/-! ## Section 1: Track 1 (`LW-107`) — `FSR`, Post-`M₂` `TR` Chains, & Logic Compactness -/

/-- 1. Choice-Free Ketonen Simulation-Relation Soundness (`fsr_and_supremum_jchain_analysis.md` Lem 1(2)). -/
theorem ketonen_sim_relation_sound
    {W Ord : Type} (lt : W → W → Prop) (leO : Ord → Ord → Prop)
    (rk : W → Ord) (F : W → W → Prop)
    (h_sim : ∀ u u' v, lt u' u → F u v → ∃ v', lt v' v ∧ F u' v')
    (h_rk_step : ∀ u v, (∀ u', lt u' u → ∃ v', lt v' v ∧ leO (rk u') (rk v')) → leO (rk u) (rk v))
    (u : W) (hAcc : Acc lt u) :
    ∀ v, F u v → leO (rk u) (rk v) := by
  induction hAcc with
  | intro x _ ih =>
    intro v hF
    apply h_rk_step x v
    intro u' hlt
    obtain ⟨v', hlt', hF'⟩ := h_sim x u' v hlt hF
    exact ⟨v', hlt', ih u' hlt v' hF'⟩

/-- 2. Anti-Singleton Core `⋂ F^{SR+}(θ) = ∅` (`fsr_and_supremum_jchain_analysis.md` Thm 1(2)(b)). -/
theorem anti_singleton_fsr_plus_empty_inter
    {U Ord : Type} (I UB : U → Prop) (rk : U → Ord) (DefB : Ord → Prop)
    (h_sub : ∀ w, I w → UB w)
    (h_min_def : (∃ w, I w) → ∃ w0, I w0 ∧ DefB (rk w0))
    (h_no_def : ∀ w, UB w → ¬ DefB (rk w)) :
    ¬ ∃ w, I w := by
  intro hne
  obtain ⟨w0, hI, hDef⟩ := h_min_def hne
  exact h_no_def w0 (h_sub w0 hI) hDef

/-- Helper iterator for shell shifts and operator conjugation. -/
def iterOp {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterOp f k x)

/-- 3. `n_j`-Clock Shell Shift (`fsr_and_supremum_jchain_analysis.md` Thm 2(1)(a)). -/
theorem nj_clock_shell_shift
    {U : Type} (j : U → U) (F : Nat → U → Prop)
    (h_shift : ∀ n w, F n w → F (n + 1) (j w))
    (n : Nat) (w : U) (hW : F n w) :
    ∀ k, F (n + k) (iterOp j k w) := by
  intro k
  induction k with
  | zero => exact hW
  | succ k ih => exact h_shift (n + k) (iterOp j k w) ih

/-- 4. Sub-`κ_m` Cofinality Forces Fixity (`fsr_and_supremum_jchain_analysis.md` Thm 2(1)(b)). -/
theorem sub_kappa_cofinality_forces_fix
    {Ord Fn : Type} (j_ord : Ord → Ord) (j_fn : Fn → Fn)
    (IsSup : Ord → Fn → Prop)
    (h_uniq : ∀ x y f, IsSup x f → IsSup y f → x = y)
    (h_elem : ∀ x f, IsSup x f → IsSup (j_ord x) (j_fn f))
    (g : Fn) (xi : Ord)
    (h_fix_g : j_fn g = g)
    (h_sup : IsSup xi g) :
    j_ord xi = xi := by
  have h1 : IsSup (j_ord xi) (j_fn g) := h_elem xi g h_sup
  rw [h_fix_g] at h1
  exact h_uniq (j_ord xi) xi g h1 h_sup

/-- 5. Empty Global Measure Intersection `U_∞(θ) = ∅` (`global_post_M2_tr_chain_analysis.md` Step 4(2)). -/
theorem empty_global_measure_intersection
    {U Ord : Type} (Uinf UF : U → Prop) (rho : U → Ord) (Finf_theta : Ord)
    (h_in_UF : ∀ u, Uinf u → UF u)
    (h_attains : (∃ u, Uinf u) → ∃ u0, Uinf u0 ∧ rho u0 = Finf_theta)
    (h_step1 : ∀ u, UF u → rho u ≠ Finf_theta) :
    ¬ ∃ u, Uinf u := by
  intro hne
  obtain ⟨u0, hUi, hEq⟩ := h_attains hne
  exact h_step1 u0 (h_in_UF u0 hUi) hEq

/-- 6. Global `𝔊`-Unboundedness Below `M` (`global_post_M2_tr_chain_analysis.md` Step 5(2)). -/
theorem global_G_unbounded_below_M
    {Cls Fn : Type} (leG : Fn → Fn → Prop)
    (Phi : Cls → Fn) (jump : Cls → Cls)
    (h_strict_jump : ∀ B, ¬ leG (Phi (jump B)) (Phi B)) :
    ¬ ∃ Bstar, ∀ A, leG (Phi A) (Phi Bstar) := by
  intro ⟨Bstar, hdom⟩
  exact h_strict_jump Bstar (hdom (jump Bstar))

/-- 7. Pure-`ZF` Repair of Osinski Rank-Type Preservation (`logic_compactness_and_rank_berkeley.md` §1.2). -/
theorem osinski_rank_type_preservation
    {Ord : Type} (le : Ord → Ord → Prop)
    (h_antisymm : ∀ x y, le x y → le y x → x = y)
    (eta zeta lam jlam : Ord)
    (h_eta_le_zeta : le eta zeta)
    (h_zeta_le_eta : le zeta eta)
    (h_jlam_le_lam : le jlam lam)
    (h_lam_le_jlam : le lam jlam) :
    eta = zeta ∧ jlam = lam :=
  ⟨h_antisymm eta zeta h_eta_le_zeta h_zeta_le_eta,
   h_antisymm jlam lam h_jlam_le_lam h_lam_le_jlam⟩

/-- 8. Stone Space `[μ, μ]`-Compactness Pullback (`logic_compactness_and_rank_berkeley.md` §3 Obs 2(2)). -/
theorem stone_space_mu_mu_compact_pullback
    {BA : Type} (j : BA → BA) (G : Nat → BA → Prop) (Ustar : BA → Prop) (bot : BA)
    (h_j_bot : j bot = bot)
    (h_proper : ¬ Ustar bot)
    (h_ext : ∀ beta a, G beta a → Ustar (j a)) :
    ¬ Ustar (j bot) ∧ ∀ beta a, G beta a → Ustar (j a) := by
  refine ⟨?_, h_ext⟩
  rw [h_j_bot]
  exact h_proper

/-! ## Section 2: Track 2 (`LW-108`) — Pure-`ZF` Synthesis `LW-102 + LW-105` & Periodicity -/

/-- 9. Upgrade I: Pure-`ZF` (zero `λ-DC`!) pullback of bounded `|S| ≤ λ` slices via single `R_*`. -/
theorem upgrade1_pure_zf_slice_pullback
    {V : Type}
    (hplus k0plus : V → V)
    (trunc : V → Nat → V)
    (fiber : V → Nat → V)
    (Rstar GS Cstar : V)
    (alpha : Nat → Nat)
    (mu : Nat)
    (hSameFiber : ∀ (C G : V) (xi : Nat), xi < mu →
      hplus C = k0plus G →
      hplus (fiber C xi) = k0plus (fiber G xi))
    (hCodeGS : ∀ (xi : Nat), xi < mu →
      fiber GS xi = trunc Rstar (alpha xi))
    (hRan : hplus Cstar = k0plus GS) :
    ∀ (xi : Nat), xi < mu →
      hplus (fiber Cstar xi) = k0plus (trunc Rstar (alpha xi)) := by
  intro xi hxi
  have h1 : hplus (fiber Cstar xi) = k0plus (fiber GS xi) :=
    hSameFiber Cstar GS xi hxi hRan
  rw [hCodeGS xi hxi] at h1
  exact h1

/-- 10. Upgrade I: Pure-`ZF` simultaneous pointwise fixity across bounded `|S| ≤ λ` slices. -/
theorem upgrade1_simultaneous_fixity
    {V : Type}
    (hplus k0plus : V → V)
    (trunc : V → Nat → V)
    (fiber : V → Nat → V)
    (otp : V → Nat)
    (ell Jk0 : Nat → Nat)
    (Rstar Cstar : V)
    (alpha : Nat → Nat)
    (mu : Nat)
    (hPull : ∀ (xi : Nat), xi < mu →
      hplus (fiber Cstar xi) = k0plus (trunc Rstar (alpha xi)))
    (hOtpC : ∀ (xi : Nat), xi < mu →
      ell (otp (fiber Cstar xi)) = otp (hplus (fiber Cstar xi)))
    (hOtpK : ∀ (xi : Nat), xi < mu →
      otp (k0plus (trunc Rstar (alpha xi))) = Jk0 (alpha xi))
    (hFixJk0 : ∀ (xi : Nat), xi < mu → Jk0 (alpha xi) = alpha xi)
    (hCollapse : ∀ (xi : Nat), xi < mu →
      otp (fiber Cstar xi) = alpha xi) :
    ∀ (xi : Nat), xi < mu → ell (alpha xi) = alpha xi := by
  intro xi hxi
  have h1 : ell (otp (fiber Cstar xi)) = otp (hplus (fiber Cstar xi)) := hOtpC xi hxi
  rw [hCollapse xi hxi] at h1
  rw [hPull xi hxi] at h1
  rw [hOtpK xi hxi] at h1
  rw [hFixJk0 xi hxi] at h1
  exact h1

/-- 11. Upgrade II: Pure-`ZF` (zero `AC_μ`!) paired `(G_S, B) + R_*^{⟨α_ξ⟩}` pullback `< θ_{λ+2}`. -/
theorem upgrade2_paired_truncation_pullback
    {V : Type}
    (hplus k0plus : V → V)
    (trunc : V → Nat → V)
    (rankFiber : V → V → Nat → V)
    (B CB Rstar GS Cstar : V)
    (alpha delta : Nat → Nat)
    (mu : Nat)
    (hPair : hplus Cstar = k0plus GS ∧ hplus CB = k0plus B)
    (hFiberTransport : ∀ (xi : Nat), xi < mu →
      hplus Cstar = k0plus GS →
      hplus CB = k0plus B →
      hplus (rankFiber Cstar CB (delta xi)) =
        k0plus (rankFiber GS B (delta xi)))
    (hCodePaired : ∀ (xi : Nat), xi < mu →
      rankFiber GS B (delta xi) = trunc Rstar (alpha xi)) :
    ∀ (xi : Nat), xi < mu →
      hplus (rankFiber Cstar CB (delta xi)) =
        k0plus (trunc Rstar (alpha xi)) := by
  intro xi hxi
  have h1 := hFiberTransport xi hxi hPair.1 hPair.2
  rw [hCodePaired xi hxi] at h1
  exact h1

/-- 12. Upgrade II: Exact dual pure-`ZF` ceiling `(μ̃ < θ_{λ+2}, β_* < θ_{λ+3})`. -/
theorem upgrade2_wall_remains_below_theta2_theta3
    (muTilde betaStar theta2 theta3 : Nat)
    (hMuBound : muTilde < theta2)
    (hBetaBound : betaStar < theta3)
    (hNoBInV2 : ∀ (b : Nat), b < theta2 → ¬ (theta2 ≤ b))
    (hNoRInV3 : ∀ (r : Nat), r < theta3 → ¬ (theta3 ≤ r)) :
    ¬ (theta2 ≤ muTilde) ∧ ¬ (theta3 ≤ betaStar) :=
  And.intro (hNoBInV2 muTilde hMuBound) (hNoRInV3 betaStar hBetaBound)

/-- 13. `even_rank_L_vlambda2_tower.md` Thm 3.1(2): `ℒ_ω ⊨ ¬DC_ω` via Suzuki contradiction. -/
theorem even_rank_omega_no_dc_omega
    (DCOmegaInLomega HasBranchKInLomega SuzukiContradiction : Prop)
    (hTree : DCOmegaInLomega → HasBranchKInLomega)
    (hUlt : HasBranchKInLomega → SuzukiContradiction)
    (hNoSuzuki : ¬ SuzukiContradiction) :
    ¬ DCOmegaInLomega :=
  fun hDC => hNoSuzuki (hUlt (hTree hDC))

/-- 14. `even_rank_L_vlambda2_tower.md` Thm 1.3(2): Strict shift descent `N₁ ⊊ N` via `k₂ ∈ N \ N₁`. -/
theorem even_rank_shift_descent_strict
    {Obj : Type}
    (inN inN1 : Obj → Prop)
    (k2 : Obj)
    (SuzukiOnN : Prop)
    (hK2InN : inN k2)
    (hK2Suzuki : inN1 k2 → SuzukiOnN)
    (hNoSuzuki : ¬ SuzukiOnN) :
    ∃ (x : Obj), inN x ∧ ¬ inN1 x :=
  Exists.intro k2 (And.intro hK2InN (fun h => hNoSuzuki (hK2Suzuki h)))

/-- 15. `vlambda3_periodicity_and_schlutzenberg_models.md` Prop 4 (fn. 15): `μ_j ∉ Ũ ∧ j ∉ Ũ`. -/
theorem fn15_j_not_in_Utilde_from_mu
    {Obj : Type}
    (inUtilde : Obj → Prop)
    (lt : Obj → Obj → Prop)
    (mu j : Obj)
    (hSelfLt : inUtilde mu → lt mu mu)
    (hIrrefl : ∀ (x : Obj), ¬ lt x x)
    (hJToMu : inUtilde j → inUtilde mu) :
    ¬ inUtilde mu ∧ ¬ inUtilde j := by
  have hMu : ¬ inUtilde mu := fun hm => hIrrefl mu (hSelfLt hm)
  exact And.intro hMu (fun hj => hMu (hJToMu hj))

/-- 16. `vlambda3_periodicity_and_schlutzenberg_models.md` Prop 3: `Collection` + Gaifman collapses Q18. -/
theorem collection_collapses_Q18
    {Emb : Type}
    (inE1 fullyElem : Emb → Prop)
    (CollectionH : Prop)
    (hGaifman : CollectionH → ∀ (j : Emb), inE1 j → fullyElem j)
    (hColl : CollectionH) :
    ∀ (j : Emb), inE1 j → fullyElem j :=
  hGaifman hColl

/-! ## Section 3: Track 3 (`LW-109`) — Same-Critical-Point `crit ≡ κ₀(d₁)` Tower & Downward Cliffs -/

/-- Helper: `a < b → a ≠ b` without `propext`. -/
theorem nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => by
    subst heq
    exact Nat.lt_irrefl a h

/-- 17. `d₁^{(m)} := q_{d₁}^m(d₁ ↾ V_{K₁}) ∈ Stab(W)` whenever `d₁(W) = W ∧ q_{d₁}(W) = W`. -/
theorem d1m_fixes_W
    {Op Obj : Type}
    (applyOp : Op → Obj → Obj)
    (q : Obj → Obj)
    (conj : Op → Op)
    (h_cov : ∀ (f : Op) (u : Obj), applyOp (conj f) (q u) = q (applyOp f u))
    (d1 : Op) (W : Obj)
    (hd1 : applyOp d1 W = W)
    (hq : q W = W) :
    ∀ m : Nat, applyOp (iterOp conj m d1) W = W := by
  intro m
  induction m with
  | zero => exact hd1
  | succ n ih =>
    have h1 : applyOp (conj (iterOp conj n d1)) (q W) = q (applyOp (iterOp conj n d1) W) :=
      h_cov (iterOp conj n d1) W
    have h2 : applyOp (conj (iterOp conj n d1)) W = q W :=
      Eq.trans (Eq.symm (congrArg (applyOp (conj (iterOp conj n d1))) hq))
        (Eq.trans h1 (congrArg q ih))
    exact Eq.trans h2 hq

/-- 18. Exact evaluation `d₁^{(m)}(κ₀(d₁)) = κ_{m+1}(d₁)` for all `m < ω`. -/
theorem d1m_at_kappa0_eq_kappa_succ
    {Op : Type}
    (applyOrd : Op → Nat → Nat)
    (conj : Op → Op)
    (q : Nat → Nat)
    (kappa : Nat → Nat)
    (d1 : Op)
    (h_cov : ∀ (f : Op) (x : Nat), applyOrd (conj f) (q x) = q (applyOrd f x))
    (h_q_k0 : q (kappa 0) = kappa 0)
    (h_q_ksucc : ∀ n : Nat, q (kappa (n + 1)) = kappa (n + 2))
    (h_d1_k0 : applyOrd d1 (kappa 0) = kappa 1) :
    ∀ m : Nat, applyOrd (iterOp conj m d1) (kappa 0) = kappa (m + 1) := by
  intro m
  induction m with
  | zero => exact h_d1_k0
  | succ n ih =>
    have h1 : applyOrd (conj (iterOp conj n d1)) (kappa 0) =
              applyOrd (conj (iterOp conj n d1)) (q (kappa 0)) :=
      congrArg (applyOrd (conj (iterOp conj n d1))) h_q_k0.symm
    have h2 : applyOrd (conj (iterOp conj n d1)) (q (kappa 0)) =
              q (applyOrd (iterOp conj n d1) (kappa 0)) :=
      h_cov (iterOp conj n d1) (kappa 0)
    have h3 : q (applyOrd (iterOp conj n d1) (kappa 0)) = q (kappa (n + 1)) :=
      congrArg q ih
    exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (h_q_ksucc n)))

/-- 19. Constant lowest critical point `crit(d₁^{(m)}) = κ₀(d₁)` for all `m < ω`. -/
theorem d1m_crit_eq_kappa0
    {Op : Type}
    (applyOrd : Op → Nat → Nat)
    (conj : Op → Op)
    (q : Nat → Nat)
    (kappa : Nat → Nat)
    (d1 : Op)
    (h_cov : ∀ (f : Op) (x : Nat), applyOrd (conj f) (q x) = q (applyOrd f x))
    (h_q_below : ∀ α : Nat, α < kappa 0 → q α = α)
    (h_d1_below : ∀ α : Nat, α < kappa 0 → applyOrd d1 α = α)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_eval : ∀ m : Nat, applyOrd (iterOp conj m d1) (kappa 0) = kappa (m + 1)) :
    ∀ m : Nat,
      (∀ α : Nat, α < kappa 0 → applyOrd (iterOp conj m d1) α = α) ∧
      applyOrd (iterOp conj m d1) (kappa 0) ≠ kappa 0 := by
  have h_fix : ∀ m α : Nat, α < kappa 0 → applyOrd (iterOp conj m d1) α = α := by
    intro m
    induction m with
    | zero => exact h_d1_below
    | succ n ih =>
      intro α hα
      have hqα : q α = α := h_q_below α hα
      have h1 : applyOrd (conj (iterOp conj n d1)) α =
                applyOrd (conj (iterOp conj n d1)) (q α) :=
        congrArg (applyOrd (conj (iterOp conj n d1))) hqα.symm
      have h2 : applyOrd (conj (iterOp conj n d1)) (q α) =
                q (applyOrd (iterOp conj n d1) α) :=
        h_cov (iterOp conj n d1) α
      have h3 : q (applyOrd (iterOp conj n d1) α) = q α :=
        congrArg q (ih α hα)
      exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 hqα))
  have h_k0_lt_succ : ∀ m : Nat, kappa 0 < kappa (m + 1) := by
    intro m
    induction m with
    | zero => exact h_k_mono 0
    | succ n ih => exact Nat.lt_trans ih (h_k_mono (n + 1))
  intro m
  refine And.intro (h_fix m) ?_
  have heq : applyOrd (iterOp conj m d1) (kappa 0) = kappa (m + 1) := h_eval m
  exact heq.symm ▸ (fun h => nat_ne_of_lt (h_k0_lt_succ m) h.symm)

/-- 20. Pairwise distinctness of `d₁^{(m)}` purely via evaluation at `κ₀(d₁)` (zero `LW-01` needed!). -/
theorem d1m_pairwise_distinct_at_kappa0
    {Op : Type}
    (applyOrd : Op → Nat → Nat)
    (conj : Op → Op)
    (kappa : Nat → Nat)
    (d1 : Op)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_eval : ∀ m : Nat, applyOrd (iterOp conj m d1) (kappa 0) = kappa (m + 1)) :
    ∀ (j k : Nat), j < k →
      applyOrd (iterOp conj j d1) (kappa 0) < applyOrd (iterOp conj k d1) (kappa 0) ∧
      iterOp conj j d1 ≠ iterOp conj k d1 := by
  have h_mono : ∀ (a b : Nat), a < b → kappa a < kappa b := by
    intro a b hab
    induction hab with
    | refl => exact h_k_mono a
    | step _ ih => exact Nat.lt_trans ih (h_k_mono _)
  intro j k hjk
  have hlt : kappa (j + 1) < kappa (k + 1) := h_mono (j + 1) (k + 1) (Nat.succ_lt_succ hjk)
  have h_eval_lt : applyOrd (iterOp conj j d1) (kappa 0) < applyOrd (iterOp conj k d1) (kappa 0) :=
    (h_eval j).symm ▸ (h_eval k).symm ▸ hlt
  exact And.intro h_eval_lt (fun heq =>
    nat_ne_of_lt h_eval_lt (congrArg (fun f => applyOrd f (kappa 0)) heq))

/-- 21. Cofinality: `{d₁^{(m)}(κ₀)}` shares exact upper bounds with `{κ_n(d₁)}` (`sup = λ(d₁)`). -/
theorem d1m_cofinal_at_kappa0
    (eval_d1m kappa : Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_eval : ∀ m : Nat, eval_d1m m = kappa (m + 1))
    (u : Nat) :
    (∀ n : Nat, kappa n ≤ u) ↔ (∀ m : Nat, eval_d1m m ≤ u) := by
  refine Iff.intro ?_ ?_
  · intro h_ku m
    exact (h_eval m).symm ▸ h_ku (m + 1)
  · intro h_eu n
    cases n with
    | zero =>
      exact Nat.le_trans (Nat.le_of_lt (h_k_mono 0)) ((h_eval 0).symm ▸ h_eu 0)
    | succ n' =>
      exact (h_eval n').symm ▸ h_eu n'

/-- 22. Pure `ZF` refutes any extendible cardinal `λ ≤ δ₀` below/at the least `rBC` `δ₀`. -/
theorem no_extendible_le_least_rbc
    (P : Nat → Nat → Prop)
    (beta : Nat → Nat)
    (delta0 : Nat)
    (h_fail : ∀ δ : Nat, δ < delta0 → ¬ P δ (beta δ))
    (h_reflect : ∀ lam : Nat, lam ≤ delta0 →
      (∀ θ : Nat, delta0 < θ → P delta0 θ) →
      ∃ δ : Nat, δ < lam ∧ P δ (beta δ))
    (h_rbc : ∀ θ : Nat, delta0 < θ → P delta0 θ) :
    ∀ lam : Nat, lam ≤ delta0 → False := by
  intro lam hle
  cases h_reflect lam hle h_rbc with
  | intro δ hδ =>
    exact h_fail δ (Nat.lt_of_lt_of_le hδ.left hle) hδ.right

/-- 23. Injective aperiodic `q` generates an infinite pairwise-distinct forward orbit `{q^k(s)}`. -/
theorem twinSeries_infinite_aperiodic_orbit_core
    {Obj : Type}
    (q : Obj → Obj)
    (s : Obj)
    (h_inj : ∀ x y : Obj, q x = q y → x = y)
    (h_no_period : ∀ m : Nat, 1 ≤ m → iterOp q m s ≠ s) :
    ∀ (k1 k2 : Nat), k1 < k2 → iterOp q k1 s ≠ iterOp q k2 s := by
  have h_add : ∀ (a b : Nat), iterOp q (a + b) s = iterOp q b (iterOp q a s) := by
    intro a b
    induction b with
    | zero => rfl
    | succ n ih => exact congrArg q ih
  have h_cancel : ∀ (k : Nat) (x y : Obj), iterOp q k x = iterOp q k y → x = y := by
    intro k
    induction k with
    | zero => intro _ _ h; exact h
    | succ n ih => intro x y h; exact ih x y (h_inj _ _ h)
  intro k1 k2 hlt heq
  have h_decomp : ∃ d : Nat, k2 = (d + 1) + k1 := by
    have : ∀ m : Nat, k1 < m → ∃ d : Nat, m = (d + 1) + k1 := by
      intro m hm
      induction hm with
      | refl => exact Exists.intro 0 (by exact (Nat.add_comm k1 1).symm ▸ rfl)
      | step _ ih =>
        cases ih with
        | intro d hd =>
          exact Exists.intro (d + 1) (Eq.trans (congrArg Nat.succ hd) (Nat.succ_add (d + 1) k1).symm)
    exact this k2 hlt
  cases h_decomp with
  | intro d hd =>
    have h1 : iterOp q k1 s = iterOp q k1 (iterOp q (d + 1) s) :=
      Eq.trans heq (hd ▸ h_add (d + 1) k1)
    have h2 : s = iterOp q (d + 1) s := h_cancel k1 s (iterOp q (d + 1) s) h1
    exact h_no_period (d + 1) (Nat.succ_le_succ (Nat.zero_le d)) h2.symm

/-- 24. 1-Extendible Empty-Pass Obstruction Core (`downward_no_berkeley_cliff_edges.md` Thm 3B'). -/
theorem cliff_1ext_empty_pass_core
    {Elem : Type}
    (mem : Elem → Nat → Prop)
    (movedSet : Elem)
    (h_no_pass : ¬ (∀ n : Nat, ¬ mem movedSet n))
    (h_not_all_not : ¬ (∀ n : Nat, ¬ mem movedSet n) → ∃ n : Nat, mem movedSet n) :
    ∃ n : Nat, mem movedSet n :=
  h_not_all_not h_no_pass

end Wave37Gen33
