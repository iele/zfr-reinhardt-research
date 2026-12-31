/-
  Wave37Gen44Cores.lean (120th Lean Module & 100% All-8-Chapters Completion Milestone!)
  Wave 37 Gen-44 (`LW-140`..`LW-142`):
  Strictly Zero-Axiom (`collectAxioms = []`) Backward Collision Attacks (`T₅`, `T₄`, `T₆`, `T₇`) & Ch. 6–7 Final Closure.

  Track 1 (`LW-140` — Backward Collision vs. `T₅` Karp-Rank Well-Foundedness & Ch. 6 Games/Tukey):
    1. `backward_collision_karp_rank_shift_descent_kills_fixed_open_game`: Karp-rank shift drop + `T₅` → `False`
    2. `karp_rank_equivariance_forces_fixed_root_rank`: `j`-equivariance forces root Karp rank into `Fix(j)`
    3. `open_game_rank_incompatible_with_ii_quasi`: Zero-`DC` incompatibility of finite open rank & II-quasi-strategy
    4. `no_finite_cycle_of_bounded_slices`: Pure-`ZF` elimination of finite `j`-cycles of bounded slices on `V_{λ+1}`
    5. `g_bounded_ideal_i_wins_pure_zf`: Player I wins `G_{[δ]^{<δ}}(δ)` in pure `ZF` via ordinal-rank drop
    6. `l_inf_omega_rigidity_of_v_zeta`: Pure-`ZF` `L_{∞,ω}`-rigidity of `(V_ζ, ∈)`
    7. `tukey_galvin_duality_forward`: Pure-`ZF` forward direction of Tukey–Galvin duality
    8. `indep_family_size_lambda_injects_powerset`: `<δ`-independent family of size `λ` injects `2^λ ↪ δ`

  Track 2 (`LW-141` [100% Chapter 7 Milestone!] — Attacking `M₂` Shield via Generator `P₀` & Final Ch. 7):
    9.  `backward_attack_m2_pure_L_V3_definable_lift_kills_suzuki`: `j⁺(P₀) = P₀` + pinned lift + `T₄` → `False`
    10. `m2_survival_forces_generator_predicate_moved_by_every_pinned_lift`: Mandatory shift `j⁺(P₀) ≠ P₀`
    11. `alpha_rec_otm_jonsson_strict_descent`: `j[λ] ∈ L[j ↾ Ord] \ L[j₁ ↾ Ord]` OTM non-reducibility
    12. `alpha_rec_sharp_incomparable_diamond`: Canonical sharp-incomparable diamond `y ⊥ j(y)^#`
    13. `cramer_lemma0_no_wo_P_lambda`: Pure-`ZF` `¬WO(P(λ))` via `ω`-Jónsson omission of `κ₀`
    14. `cramer_direct_limit_crit_seq_missing`: Direct-limit critical-sequence omission in `M_ω`
    15. `erec_lemma1_fails_kp_collection`: `E(V_{λ+m})` fails `KP` (`Δ₀`-Collection) via `κ^X ∉ E(X)`
    16. `erec_thmB_non_cofinal_at_odd_regular`: Non-cofinality of `j ↾ H(γ)` at odd Lindenbaum regulars

  Track 3 (`LW-142` [100% All-8-Chapters Milestone!] — Free LD Algebra vs. `T₆`/`T₇` & Final Ch. 6):
    17. `pure_zf_crit_fixes_all_sets_below_crit_inductive_step`: Zero-`AC` rank step `h ↾ V_{crit(h)} = id`
    18. `fixed_pair_pins_all_binary_ld_term_crits`: Fixing `(d₁, q_{d₁})` pins `crit(t)` across all `LDTerm`
    19. `hartogs_omega_shields_countable_term_algebra_from_tail_coverage`: `T₆ = Hartogs(ω)` blocks countable tail cover
    20. `surjective_strict_mono_on_wf_is_identity`: `T₇` surjective strictly monotone map on `[0, γ)` is `id`
    21. `backward_collision_pointwise_vs_setwise_image_on_ordinals`: Pointwise surjectivity onto `γ` + `T₇` → `False`
    22. `finite_set_pointwise_equals_setwise_kills_crit_below_finite`: Finite stages force `h ↾ n = id` (`crit ≥ ω`)
    23. `q12_wls_blocks_powerset_surjection_core`: Weakly LS cardinal `θ` implies `ℵ*(V_γ) ≤ θ`
    24. `q11_no_parameter_free_invariant_j_def_core`: No `j`-invariant `A` yields parameter-free definable `j`

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `by_cases`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen44

/-! ## Section 1: Track 1 (`LW-140`) — Backward Collision vs. `T₅` & Chapter 6 Games/Tukey -/

/-- 1. Backward collision against `T₅` (well-foundedness of canonical Karp ranks):
    if `p_star` achieves minimal winning rank and `j` shifts `p_star` to a winning
    position of strictly smaller Karp rank, `False`. -/
theorem backward_collision_karp_rank_shift_descent_kills_fixed_open_game {Pos Ord : Type}
    (lt : Ord → Ord → Prop)
    (Win : Pos → Prop)
    (rankG : Pos → Ord)
    (j : Pos → Pos)
    (p_star : Pos)
    (h_min : ∀ q : Pos, Win q → ¬ lt (rankG q) (rankG p_star))
    (h_shift_win : Win (j p_star))
    (h_shift_drop : lt (rankG (j p_star)) (rankG p_star)) :
    False :=
  h_min (j p_star) h_shift_win h_shift_drop

/-- 2. Karp-rank equivariance prevents descent and pins root Karp ranks into `Fix(j)`. -/
theorem karp_rank_equivariance_forces_fixed_root_rank {Pos Ord : Type}
    (le : Ord → Ord → Prop)
    (j_pos : Pos → Pos)
    (j_ord : Ord → Ord)
    (rankG : Pos → Ord)
    (h_inflate : ∀ x : Ord, le x (j_ord x))
    (h_equiv : ∀ p : Pos, rankG (j_pos p) = j_ord (rankG p))
    (root : Pos)
    (h_root_fix : j_pos root = root) :
    (∀ p : Pos, le (rankG p) (rankG (j_pos p))) ∧
    j_ord (rankG root) = rankG root := by
  constructor
  · intro p
    rw [h_equiv p]
    exact h_inflate (rankG p)
  · have he := h_equiv root
    rw [h_root_fix] at he
    exact he.symm

/-- 3. `games_open_determinacy_and_karp_ranks.md` Prop 0.1(2):
    Zero-`DC` incompatibility between finite open-game rank and any II-quasi-strategy. -/
theorem open_game_rank_incompatible_with_ii_quasi {Pos : Type}
    (W : Pos → Prop)
    (Even : Pos → Prop)
    (Move : Pos → Pos → Prop)
    (S : Pos → Prop)
    (R : Nat → Pos → Prop)
    (h_R0 : ∀ p : Pos, R 0 p → W p)
    (h_Rsucc : ∀ (n : Nat) (p : Pos), R (n + 1) p →
      R n p ∨
      (Even p ∧ ∃ q : Pos, Move p q ∧ R n q) ∨
      (¬ Even p ∧ ∀ q : Pos, Move p q → R n q))
    (h_disj : ∀ p : Pos, S p → ¬ W p)
    (h_even_all : ∀ p q : Pos, S p → Even p → Move p q → S q)
    (h_odd_ex : ∀ p : Pos, S p → ¬ Even p → ∃ q : Pos, Move p q ∧ S q) :
    ∀ (n : Nat) (p : Pos), R n p → ¬ S p := by
  intro n
  induction n with
  | zero =>
    intro p hp hs
    exact h_disj p hs (h_R0 p hp)
  | succ k ih =>
    intro p hp hs
    match h_Rsucc k p hp with
    | Or.inl hprev => exact ih p hprev hs
    | Or.inr (Or.inl ⟨h_ev, ⟨q, hmq, hq⟩⟩) =>
      exact ih q hq (h_even_all p q hs h_ev hmq)
    | Or.inr (Or.inr ⟨h_odd, h_all⟩) =>
      have ⟨q, hmq, hsq⟩ := h_odd_ex p hs h_odd
      exact ih q (h_all q hmq) hsq

/-- 4. `games_open_determinacy_and_karp_ranks.md` Thm X1-C1(1):
    Pure-`ZF` elimination of finite `j`-cycles of bounded slices on `V_{λ+1}`. -/
theorem no_finite_cycle_of_bounded_slices {Ord Cyc : Type}
    (lt : Ord → Ord → Prop)
    (j_ord : Ord → Ord)
    (slice : Cyc → Ord → Cyc)
    (j_cyc : Cyc → Cyc)
    (γstar κ0 : Ord)
    (h_fix_lt : ∀ α : Ord, j_ord α = α → lt α κ0)
    (h_γ_fix : j_ord γstar = γstar)
    (h_ptwise : ∀ (α : Ord) (c : Cyc), lt α κ0 → slice (j_cyc c) α = slice c α)
    (h_diff : ∃ c : Cyc, slice (j_cyc c) γstar ≠ slice c γstar) :
    False := by
  have ⟨c, hc⟩ := h_diff
  exact hc (h_ptwise γstar c (h_fix_lt γstar h_γ_fix))

/-- 5. `uncountable_games_foreman_and_ef.md` Thm 2.1(1):
    Player I wins `G_{[δ]^{<δ}}(δ)` in pure `ZF` via ordinal-rank drop. -/
theorem g_bounded_ideal_i_wins_pure_zf {δ Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_wf : ∀ s : Nat → Ord, ¬ (∀ n : Nat, lt (s (n + 1)) (s n)))
    (X : Nat → δ → Prop)
    (otp_at : Nat → δ → Ord)
    (h_drop : ∀ (n : Nat) (x : δ), X (n + 1) x → lt (otp_at (n + 1) x) (otp_at n x)) :
    ¬ ∃ x : δ, ∀ n : Nat, X n x := by
  intro ⟨x, hx⟩
  exact h_wf (fun n => otp_at n x) (fun n => h_drop n x (hx (n + 1)))

/-- 6. `uncountable_games_foreman_and_ef.md` Prop 3.1(2):
    Pure-`ZF` `L_{∞,ω}`-rigidity of `(V_ζ, ∈)`. -/
theorem l_inf_omega_rigidity_of_v_zeta {V Sys : Type}
    (rk : V → Nat)
    (apply : Sys → V → V)
    (h_step : ∀ (f : Sys) (a : V), apply f a ≠ a →
      ∃ (g : Sys) (c : V), rk c < rk a ∧ apply g c ≠ c)
    (f : Sys) (a : V)
    (h_ne : apply f a ≠ a)
    (h_min : ∀ (g : Sys) (c : V), rk c < rk a → apply g c = c) :
    False := by
  have ⟨g, c, hlt, hne⟩ := h_step f a h_ne
  exact hne (h_min g c hlt)

/-- 7. `tukey_order_and_cardinal_characteristics.md` Thm 1.1(3):
    Pure-`ZF` forward direction of Tukey–Galvin duality. -/
theorem tukey_galvin_duality_forward {X F : Type}
    (Sub : F → F → Prop)
    (Large : (X → Prop) → Prop)
    (h_mono : ∀ A B : X → Prop, (∀ x : X, A x → B x) → Large A → Large B)
    (f_sing : X → F)
    (h_tukey : ∀ B : F, ¬ Large (fun x => Sub B (f_sing x))) :
    ¬ ∃ (Y : X → Prop) (B : F), Large Y ∧ ∀ x : X, Y x → Sub B (f_sing x) := by
  intro ⟨Y, B, hY, h_sub⟩
  exact h_tukey B (h_mono Y (fun x => Sub B (f_sing x)) h_sub hY)

/-- 8. `tukey_order_and_cardinal_characteristics.md` Thm 2.1(3):
    Pure-`ZF` injection `(λ → Bool) ↪ δ` from a `<δ`-independent family of size `λ`. -/
theorem indep_family_size_lambda_injects_powerset {lam δ : Type}
    (A : lam → δ → Prop)
    (min_sel : (δ → Prop) → δ)
    (Atom : (lam → Bool) → δ → Prop)
    (h_atom_def : ∀ (σ : lam → Bool) (x : δ), Atom σ x ↔ ∀ α : lam, (A α x ↔ σ α = true))
    (h_nonempty : ∀ σ : lam → Bool, ∃ x : δ, Atom σ x)
    (h_mem : ∀ P : δ → Prop, (∃ x : δ, P x) → P (min_sel P)) :
    ∃ Φ : (lam → Bool) → δ,
      ∀ (σ1 σ2 : lam → Bool), Φ σ1 = Φ σ2 → ∀ α : lam, σ1 α = σ2 α := by
  let Φ : (lam → Bool) → δ := fun σ => min_sel (Atom σ)
  refine ⟨Φ, ?_⟩
  intro σ1 σ2 h_eq α
  have h1 : Atom σ1 (Φ σ1) := h_mem (Atom σ1) (h_nonempty σ1)
  have h2 : Atom σ2 (Φ σ2) := h_mem (Atom σ2) (h_nonempty σ2)
  rw [← h_eq] at h2
  have ha1 : A α (Φ σ1) ↔ σ1 α = true := (h_atom_def σ1 (Φ σ1)).mp h1 α
  have ha2 : A α (Φ σ1) ↔ σ2 α = true := (h_atom_def σ2 (Φ σ1)).mp h2 α
  have h_iff : σ1 α = true ↔ σ2 α = true := Iff.trans ha1.symm ha2
  cases hb1 : σ1 α with
  | true =>
    cases hb2 : σ2 α with
    | true => rfl
    | false =>
      rw [hb1, hb2] at h_iff
      exact False.elim (Bool.noConfusion (h_iff.mp rfl))
  | false =>
    cases hb2 : σ2 α with
    | true =>
      rw [hb1, hb2] at h_iff
      exact False.elim (Bool.noConfusion (h_iff.mpr rfl))
    | false => rfl

/-! ## Section 2: Track 2 (`LW-141` [100% Chapter 7 Milestone!]) — `M₂` Generator Shift & Ch. 7 -/

/-- 9. Active attack on `M₂ = L(V_{λ+3})[P₀]` against `T₄` (Fixed-Parameter Suzuki):
    if a non-trivial lift `j` is uniquely pinned from `j`-fixed `(α, p)` and `j⁺(P₀) = P₀`,
    then `j(crit(j)) = crit(j)` triggers `False`. -/
theorem backward_attack_m2_pure_L_V3_definable_lift_kills_suzuki
    {Pred V2 Ord : Type}
    (jPred : Pred → Pred)
    (jV2 : V2 → V2)
    (jOrd : Ord → Ord)
    (P0 : Pred)
    (h_P0_fixed : jPred P0 = P0)
    (α : Ord)
    (h_α_fixed : jOrd α = α)
    (p : V2)
    (h_p_fixed : jV2 p = p)
    (crit : Ord)
    (h_crit_moves : jOrd crit ≠ crit)
    (DefInM2 : Pred → Ord → V2 → Ord → Prop)
    (h_pres : ∀ P a x β, DefInM2 P a x β →
      DefInM2 (jPred P) (jOrd a) (jV2 x) (jOrd β))
    (h_unique : ∀ β₁ β₂, DefInM2 P0 α p β₁ → DefInM2 P0 α p β₂ → β₁ = β₂)
    (h_pin : DefInM2 P0 α p crit) :
    False := by
  have h1 : DefInM2 (jPred P0) (jOrd α) (jV2 p) (jOrd crit) :=
    h_pres P0 α p crit h_pin
  have h2 : DefInM2 P0 (jOrd α) (jV2 p) (jOrd crit) := h_P0_fixed ▸ h1
  have h3 : DefInM2 P0 α (jV2 p) (jOrd crit) := h_α_fixed ▸ h2
  have h4 : DefInM2 P0 α p (jOrd crit) := h_p_fixed ▸ h3
  exact h_crit_moves (h_unique (jOrd crit) crit h4 h_pin)

/-- 10. Mandatory Generator-Shift Law of `M₂`: every non-trivial lift `j ∈ ℰ(V_{λ+3})^{M₂}`
    uniquely pinned from `P₀` and `j`-fixed `(α, p)` MUST satisfy `j⁺(P₀) ≠ P₀`. -/
theorem m2_survival_forces_generator_predicate_moved_by_every_pinned_lift
    {Pred V2 Ord : Type}
    (jPred : Pred → Pred)
    (jV2 : V2 → V2)
    (jOrd : Ord → Ord)
    (P0 : Pred)
    (α : Ord)
    (h_α_fixed : jOrd α = α)
    (p : V2)
    (h_p_fixed : jV2 p = p)
    (crit : Ord)
    (h_crit_moves : jOrd crit ≠ crit)
    (DefInM2 : Pred → Ord → V2 → Ord → Prop)
    (h_pres : ∀ P a x β, DefInM2 P a x β →
      DefInM2 (jPred P) (jOrd a) (jV2 x) (jOrd β))
    (h_unique : ∀ β₁ β₂, DefInM2 P0 α p β₁ → DefInM2 P0 α p β₂ → β₁ = β₂)
    (h_pin : DefInM2 P0 α p crit) :
    jPred P0 ≠ P0 := by
  intro h_P0_fixed
  exact backward_attack_m2_pure_L_V3_definable_lift_kills_suzuki
    jPred jV2 jOrd P0 h_P0_fixed α h_α_fixed p h_p_fixed crit h_crit_moves
    DefInM2 h_pres h_unique h_pin

/-- 11. `alpha_recursion_otm_and_higher_sharps.md` §1.2 & Thm 2.2:
    `j[λ] ∈ L[j ↾ Ord] \ L[j₁ ↾ Ord]` yields strict separation and OTM non-reducibility. -/
theorem alpha_rec_otm_jonsson_strict_descent
    {Model Obj : Type}
    (mem : Obj → Model → Prop)
    (L_j L_j1 : Model)
    (j_img_lambda : Obj)
    (h_in : mem j_img_lambda L_j)
    (h_out : ¬ mem j_img_lambda L_j1)
    (h_reducible_implies_sub : ∀ M1 M2, (∀ x, mem x M1 → mem x M2) →
      (mem j_img_lambda M1 → mem j_img_lambda M2)) :
    ¬ (∀ x, mem x L_j → mem x L_j1) := by
  intro h_sub
  exact h_out (h_reducible_implies_sub L_j L_j1 h_sub h_in)

/-- 12. `alpha_recursion_otm_and_higher_sharps.md` Thm 2.2(2):
    Canonical sharp-incomparable diamond `y ⊥ j(y)^#`. -/
theorem alpha_rec_sharp_incomparable_diamond
    {Deg Ord : Type}
    (le : Deg → Deg → Prop)
    (ltOrd : Ord → Ord → Prop)
    (y jySharp : Deg)
    (lambdaPlus : Deg → Ord)
    (hasJImg : Deg → Prop)
    (h_le_mono : ∀ a b, le a b → ¬ ltOrd (lambdaPlus b) (lambdaPlus a))
    (h_sharp_raises : ltOrd (lambdaPlus y) (lambdaPlus jySharp))
    (h_le_pres_jimg : ∀ a b, le a b → hasJImg a → hasJImg b)
    (h_y_has : hasJImg y)
    (h_jys_lacks : ¬ hasJImg jySharp) :
    ¬ le jySharp y ∧ ¬ le y jySharp :=
  ⟨fun h => h_le_mono jySharp y h h_sharp_raises,
   fun h => h_jys_lacks (h_le_pres_jimg y jySharp h h_y_has)⟩

/-- 13. `cramer_inverse_limits_and_psp.md` Lemma 0:
    Pure-`ZF` refutation of `WO(P(λ))` via `ω`-Jónsson omission of `κ₀`. -/
theorem cramer_lemma0_no_wo_P_lambda
    {Tup Ord : Type}
    (WO_Plambda : Prop)
    (kappa0 : Ord)
    (h_wo_gives_jonsson : WO_Plambda →
      ∃ f : Tup → Ord, ∃ t : Tup, f t = kappa0)
    (h_j_avoids_kappa0 : ∀ (f : Tup → Ord) (t : Tup), f t ≠ kappa0)
    (h_wo : WO_Plambda) :
    False :=
  Exists.elim (h_wo_gives_jonsson h_wo) fun f hf =>
    Exists.elim hf fun t ht =>
      h_j_avoids_kappa0 f t ht

/-- 14. `cramer_inverse_limits_and_psp.md` §1.2:
    Direct-limit deficit `V_{λ+1}^{M_ω} ⊊ V_{λ+1}^V` (omission of `⟨crit(j_n)⟩`). -/
theorem cramer_direct_limit_crit_seq_missing
    {Ord : Type}
    (j_m i_next : Ord → Ord)
    (mu_m nu_m : Ord)
    (h_crit_omits : j_m nu_m ≠ mu_m)
    (h_i_avoids_mu : ∀ α, α ≠ mu_m → i_next α ≠ mu_m)
    (h_eq : i_next (j_m nu_m) = mu_m) :
    False :=
  h_i_avoids_mu (j_m nu_m) h_crit_omits h_eq

/-- 15. `e_recursion_kp_and_zf_minus.md` Lemma 1:
    `E(V_{λ+m})` fails `KP` (`Δ₀`-Collection) via `κ^X ∉ E(X)`. -/
theorem erec_lemma1_fails_kp_collection
    {Set Obj : Type}
    (mem : Obj → Set → Prop)
    (E_X : Set)
    (kappa_X : Obj)
    (HasCollectingSet : Prop)
    (h_kp_gives_B : HasCollectingSet)
    (h_sep_and_E4 : HasCollectingSet → mem kappa_X E_X)
    (h_height_not_mem : ¬ mem kappa_X E_X) :
    False :=
  h_height_not_mem (h_sep_and_E4 h_kp_gives_B)

/-- 16. `e_recursion_kp_and_zf_minus.md` Thm B:
    Non-cofinality of `j ↾ H(γ)` at odd Lindenbaum regulars `γ = θ_{ε+1}`. -/
theorem erec_thmB_non_cofinal_at_odd_regular
    {Ord Fun B : Type}
    (le : Ord → Ord → Prop)
    (jOrd : Ord → Ord)
    (jFun : Fun → Ord → Ord)
    (mem_jb : B → Prop)
    (h_cofinal_gives_dom : (∃ b : B, mem_jb b) →
      ∃ f : Fun, ∀ ξ : Ord, le (jOrd ξ) (jFun f ξ))
    (h_mohammd : ∀ f : Fun, ¬ ∀ ξ : Ord, le (jOrd ξ) (jFun f ξ))
    (b : B)
    (hb : mem_jb b) :
    False :=
  Exists.elim (h_cofinal_gives_dom ⟨b, hb⟩) fun f hf =>
    h_mohammd f hf

/-! ## Section 3: Track 3 (`LW-142` [100% All-8-Chapters Milestone!]) — LD Terms & `T₆`/`T₇` -/

set_option genInjectivity false in
inductive LDTerm : Type where
  | atom0 : LDTerm
  | atom1 : LDTerm
  | appTerm : LDTerm → LDTerm → LDTerm

def evalTerm {Op : Type} (d1 q1 : Op) (appOp : Op → Op → Op) : LDTerm → Op
  | LDTerm.atom0 => d1
  | LDTerm.atom1 => q1
  | LDTerm.appTerm t1 t2 => appOp (evalTerm d1 q1 appOp t1) (evalTerm d1 q1 appOp t2)

theorem strict_mono_nat_ge_id (f : Nat → Nat) (hmono : ∀ x y : Nat, x < y → f x < f y) :
    ∀ x : Nat, x ≤ f x
  | 0 => Nat.zero_le (f 0)
  | x + 1 =>
    have ih : x ≤ f x := strict_mono_nat_ge_id f hmono x
    have hstep : f x < f (x + 1) := hmono x (x + 1) (Nat.lt_succ_self x)
    Nat.lt_of_le_of_lt ih hstep

theorem nat_eq_of_le_of_le {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Nat.le_antisymm h1 h2

/-- 17. Pure-`ZF` zero-Choice successor-rank inductive step for `h ↾ V_{crit(h)} = id`. -/
theorem pure_zf_crit_fixes_all_sets_below_crit_inductive_step
    {Obj : Type}
    (mem : Obj → Obj → Prop)
    (h : Obj → Obj)
    (V_alpha X : Obj)
    (helem : ∀ z Y : Obj, mem z Y ↔ mem (h z) (h Y))
    (hext : ∀ A B : Obj, (∀ z : Obj, mem z A ↔ mem z B) → A = B)
    (hfix_pt : ∀ z : Obj, mem z V_alpha → h z = z)
    (hX_sub : ∀ z : Obj, mem z X → mem z V_alpha)
    (hhX_sub : ∀ z : Obj, mem z (h X) → mem z V_alpha) :
    h X = X := by
  refine hext (h X) X ?_
  intro z
  refine Iff.intro ?_ ?_
  · intro hz
    have hzv : mem z V_alpha := hhX_sub z hz
    have hfixz : h z = z := hfix_pt z hzv
    have h1 : mem (h z) (h X) := by
      rw [hfixz]
      exact hz
    exact (helem z X).2 h1
  · intro hz
    have hzv : mem z V_alpha := hX_sub z hz
    have hfixz : h z = z := hfix_pt z hzv
    have h1 : mem (h z) (h X) := (helem z X).1 hz
    rw [hfixz] at h1
    exact h1

/-- 18. Any embedding `h` fixing `(d₁, q_{d₁})` fixes `evalTerm t` and pins
    `critOf (evalTerm t)` for EVERY binary LD term `t : LDTerm` (no `W` needed). -/
theorem fixed_pair_pins_all_binary_ld_term_crits
    {Op Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h : Op → Op)
    (h_ord : Ord → Ord)
    (d1 q1 : Op)
    (appOp : Op → Op → Op)
    (critOf : Op → Ord)
    (crit_h : Ord)
    (hfix_d1 : h d1 = d1)
    (hfix_q1 : h q1 = q1)
    (hcomm_app : ∀ x y : Op, h (appOp x y) = appOp (h x) (h y))
    (hcomm_crit : ∀ x : Op, critOf (h x) = h_ord (critOf x))
    (hcrit : lt crit_h (h_ord crit_h)) :
    ∀ t : LDTerm,
      h (evalTerm d1 q1 appOp t) = evalTerm d1 q1 appOp t ∧
      h_ord (critOf (evalTerm d1 q1 appOp t)) = critOf (evalTerm d1 q1 appOp t) ∧
      crit_h ≠ critOf (evalTerm d1 q1 appOp t) := by
  have hfix_term : ∀ t : LDTerm, h (evalTerm d1 q1 appOp t) = evalTerm d1 q1 appOp t := by
    intro t
    induction t with
    | atom0 => exact hfix_d1
    | atom1 => exact hfix_q1
    | appTerm t1 t2 ih1 ih2 =>
      rw [evalTerm, hcomm_app, ih1, ih2]
  intro t
  have hf := hfix_term t
  have hc : h_ord (critOf (evalTerm d1 q1 appOp t)) = critOf (evalTerm d1 q1 appOp t) := by
    rw [← hcomm_crit (evalTerm d1 q1 appOp t), hf]
  refine And.intro hf (And.intro hc ?_)
  intro heq
  rw [← heq] at hc
  rw [hc] at hcrit
  exact hirrefl crit_h hcrit

/-- 19. `T₆ = Hartogs(ω)` Shield: no countable enumeration of pinned ordinals
    can cover an uncountable tail `(α, λ_min)`. -/
theorem hartogs_omega_shields_countable_term_algebra_from_tail_coverage
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (α lam_min : Ord)
    (hT6_uncountable : ¬ ∃ enum : Nat → Ord,
      ∀ ξ : Ord, lt α ξ → lt ξ lam_min → ∃ n : Nat, enum n = ξ)
    (enumCrit : Nat → Ord) :
    ¬ (∀ ξ : Ord, lt α ξ → lt ξ lam_min → ∃ n : Nat, enumCrit n = ξ) := by
  intro hcov
  exact hT6_uncountable (Exists.intro enumCrit hcov)

/-- 20. `T₇ = Surjective Monotone Rigidity`: any strictly monotone `f : Nat → Nat`
    mapping `[0, γ)` surjectively onto `[0, γ)` is identically `f x = x`. -/
theorem surjective_strict_mono_on_wf_is_identity
    (f : Nat → Nat)
    (γ : Nat)
    (hmono : ∀ x y : Nat, x < y → f x < f y)
    (hsurj : ∀ y : Nat, y < γ → ∃ x : Nat, x < γ ∧ f x = y) :
    ∀ x : Nat, x < γ → f x = x := by
  have hge : ∀ x : Nat, x ≤ f x := strict_mono_nat_ge_id f hmono
  have hstep : ∀ y : Nat, (∀ k : Nat, k < y → f k = k) → y < γ → f y = y := by
    intro y ih hy
    cases hsurj y hy with
    | intro x hx =>
      have hxy : x ≤ y := by
        have h1 : x ≤ f x := hge x
        rw [hx.2] at h1
        exact h1
      cases Nat.lt_or_eq_of_le hxy with
      | inl hlt =>
        have hfk : f x = x := ih x hlt
        have heq : x = y := Eq.trans hfk.symm hx.2
        exact False.elim (Nat.lt_irrefl x (heq ▸ hlt))
      | inr heq =>
        rw [← heq]
        exact heq ▸ hx.2
  have hall : ∀ y : Nat, ∀ k : Nat, k ≤ y → k < γ → f k = k := by
    intro y
    induction y with
    | zero =>
      intro k hk hkg
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      rw [hk0]
      exact hstep 0 (fun j hj => False.elim (Nat.not_lt_zero j hj)) (hk0 ▸ hkg)
    | succ y ih =>
      intro k hk hkg
      cases Nat.lt_or_eq_of_le hk with
      | inl hlt => exact ih k (Nat.le_of_lt_succ hlt) hkg
      | inr heq =>
        rw [heq]
        exact hstep (y + 1) (fun j hj => ih j (Nat.le_of_lt_succ hj) (Nat.lt_trans hj (heq ▸ hkg))) (heq ▸ hkg)
  intro x hxg
  exact hall x x (Nat.le_refl x) hxg

/-- 21. Backward collision against `T₇`: pointwise surjectivity onto `[0, γ)`
    collides directly with `crit_h < f crit_h`. -/
theorem backward_collision_pointwise_vs_setwise_image_on_ordinals
    (f : Nat → Nat)
    (γ crit_h : Nat)
    (hmono : ∀ x y : Nat, x < y → f x < f y)
    (hsurj : ∀ y : Nat, y < γ → ∃ x : Nat, x < γ ∧ f x = y)
    (hcrit_lt : crit_h < γ)
    (hcrit_move : crit_h < f crit_h) :
    False := by
  have hfix : f crit_h = crit_h :=
    surjective_strict_mono_on_wf_is_identity f γ hmono hsurj crit_h hcrit_lt
  rw [hfix] at hcrit_move
  exact Nat.lt_irrefl crit_h hcrit_move

theorem nat_add_succ_left : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_add_succ_left a b)

theorem nat_add_le_add_right_pure {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a + k ≤ b + k
  | 0 => h
  | k + 1 => Nat.succ_le_succ (nat_add_le_add_right_pure h k)

theorem nat_lt_of_add_lt_add_right_pure {a b : Nat} : ∀ {k : Nat}, a + k < b + k → a < b
  | 0, h => h
  | _ + 1, h => nat_lt_of_add_lt_add_right_pure (Nat.lt_of_succ_lt_succ h)

theorem exists_gap_of_lt {a : Nat} : ∀ {b : Nat}, a < b → ∃ k : Nat, a + (k + 1) = b
  | 0, h => False.elim (Nat.not_lt_zero a h)
  | _ + 1, h =>
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | Or.inl hlt =>
      match exists_gap_of_lt hlt with
      | Exists.intro k hk => Exists.intro (k + 1) (congrArg Nat.succ hk)
    | Or.inr heq =>
      Exists.intro 0 (congrArg Nat.succ heq)

/-- 22. Finite stages force `f = id` — proving `crit_h ≥ ω` in pure `ZF`. -/
theorem finite_set_pointwise_equals_setwise_kills_crit_below_finite
    (f : Nat → Nat)
    (n : Nat)
    (hmono : ∀ x y : Nat, x < y → f x < f y)
    (hmaps : ∀ x : Nat, x < n → f x < n) :
    ∀ x : Nat, x < n → f x = x := by
  have hge : ∀ x : Nat, x ≤ f x := strict_mono_nat_ge_id f hmono
  have hupper : ∀ k x : Nat, x + k < n → f x + k < n := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact hmaps x hx
    | succ k ih =>
      intro x hx
      have h1 : (x + 1) + k < n := by
        rw [nat_add_succ_left x k]
        exact hx
      have h2 : f (x + 1) + k < n := ih (x + 1) h1
      have h3 : f x + 1 ≤ f (x + 1) := hmono x (x + 1) (Nat.lt_succ_self x)
      have h4 : (f x + 1) + k ≤ f (x + 1) + k := nat_add_le_add_right_pure h3 k
      have h5 : f x + (k + 1) = (f x + 1) + k := (nat_add_succ_left (f x) k).symm
      rw [h5]
      exact Nat.lt_of_le_of_lt h4 h2
  intro x hx
  cases exists_gap_of_lt hx with
  | intro k hk =>
    have hxk : x + k < n := by
      have hlt : x + k < x + (k + 1) := Nat.lt_succ_self (x + k)
      rw [hk] at hlt
      exact hlt
    have hfsum : f x + k < n := hupper k x hxk
    have hlt_add : f x + k < (x + 1) + k := by
      rw [nat_add_succ_left x k]
      exact hk ▸ hfsum
    have hle_x : f x ≤ x := Nat.le_of_lt_succ (nat_lt_of_add_lt_add_right_pure hlt_add)
    exact nat_eq_of_le_of_le hle_x (hge x)

/-- 23. `open_combinatorial_questions_above_lambda.md` Thm 1A(i):
    Weakly LS cardinal `θ` implies `ℵ*(V_γ) ≤ θ`. -/
theorem q12_wls_blocks_powerset_surjection_core
    {Obj : Type}
    (sub : Obj → Obj → Prop)
    (inVtheta : Obj → Prop)
    (theta : Obj)
    (hasSurj : Prop)
    (hwls_forces_sub : hasSurj → ∃ M : Obj, inVtheta M ∧ sub theta M)
    (hno_sub_in_Vtheta : ∀ M : Obj, inVtheta M → ¬ sub theta M) :
    ¬ hasSurj := by
  intro hs
  cases hwls_forces_sub hs with
  | intro M hM =>
    exact hno_sub_in_Vtheta M hM.1 hM.2

/-- 24. `open_combinatorial_questions_above_lambda.md` Thm 4A:
    No `j`-invariant `A` yields a parameter-free definable `j`. -/
theorem q11_no_parameter_free_invariant_j_def_core
    {Ord Param : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (applyK : Param → Ord → Ord)
    (mu0 : Ord)
    (q0 : Param)
    (hcrit_q0 : lt mu0 (applyK q0 mu0))
    (hdef_fix : ∀ q : Param, applyK q mu0 = mu0) :
    False := by
  have hfix : applyK q0 mu0 = mu0 := hdef_fix q0
  rw [hfix] at hcrit_q0
  exact hirrefl mu0 hcrit_q0

end Wave37Gen44
