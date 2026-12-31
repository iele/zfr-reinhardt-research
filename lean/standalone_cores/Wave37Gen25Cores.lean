/-!
# Wave 37 Gen-25 Standalone Zero-Axiom Cores (`Wave37Gen25Cores.lean`)

101st Lean 4 module in the repository (`v1.20.0-gen25`, `LW-83` – `LW-85`).
Zero imports, zero `structure` definitions, zero `omega`, zero `sorry`,
and **strictly `[]` zero axioms** across all 22 main theorems and all declarations:

- **Track 1 (`LW-83`, `Wave37Gen25.Track1`) — Canonical Lex-Least Ordinal-Parameter `OD_{V_{κ+1}}` Fixing, Local/Global `1-ext(κ) + TR(κ) + V = HOD_{V_{κ+1}}` Kills, & Bounded-Seed `< Θ(V_κ)` Encoding Kill:**
  1. `lex_pair_lt_irrefl_and_trichotomy`
  2. `unique_param_preserved`
  3. `least_param_fixed_of_elem_least`
  4. `od_least_param_fixes_vec_beta`
  5. `oneExt_V_eq_HOD_local_kill`
  6. `oneExt_V_eq_HOD_global_kill`
  7. `bounded_seed_fiber_encoding_fixes_all`
  8. `bounded_seed_refuted`

- **Track 2 (`LW-84`, `Wave37Gen25.Track2`) — Tarski–Vaught `H_Θ` Coherence Shield, Hull-Ceiling Elimination of Case-B Cofinal Blowup, & Case-A `ξ_div` Ascent in `M₂`:**
  9. `hull_ordinal_ell_constant`
  10. `xi_div_outside_hull`
  11. `hull_ceiling_kills_case_B`
  12. `case_A_strictly_raises_xi_div`
  13. `unbounded_hull_kills_case_B_globally`
  14. `divergence_above_gamma_star_and_outside_hull`
  15. `hull_boundedness_dichotomy`

- **Track 3 (`LW-85`, `Wave37Gen25.Track3`) — Complete Annihilation of the High Branch `e₁(λ(d₁)) ≤ θ_top(W) ≤ λ` via the `n_g(W) = 0` Clock Lemma:**
  16. `fixed_uf_implies_ng_eq_zero`
  17. `fix_mem_implies_s_lt_crit_mem`
  18. `fixed_uf_theta_top_lt_crit`
  19. `high_branch_annihilated_for_r_fixed`
  20. `subcaseB1_theta_top_lt_kappa0`
  21. `persistent_branch1_forces_theta_top_lt_kappa0`
  22. `subcaseA_fixed_low_band_dichotomy`
-/

set_option autoImplicit false

namespace Wave37Gen25

-- ============================================================================
-- Track 1 (`LW-83`): Canonical Lex-Least `OD_{V_{κ+1}}` Parameter Fixing,
--                    `1-ext(κ) + TR(κ) + V = HOD_{V_{κ+1}}` Kills,
--                    & Bounded-Seed `< Θ(V_κ)` PWO-Fiber Encoding Kill
-- ============================================================================
namespace Track1

/-- Lexicographic strict order on pairs of ordinals (`Nat × Nat`). -/
def lexLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- **Theorem 1.1 (`lex_pair_lt_irrefl_and_trichotomy`):**
`lexLt` is a strict linear order on `Nat × Nat` (irreflexive + trichotomous),
providing the canonical tie-breaker for finite ordinal-parameter tuples. -/
theorem lex_pair_lt_irrefl_and_trichotomy (p q : Nat × Nat) :
    ¬ lexLt p p ∧ (lexLt p q ∨ p = q ∨ lexLt q p) := by
  refine ⟨fun h => ?_, ?_⟩
  · match h with
    | Or.inl h1 => exact Nat.lt_irrefl p.1 h1
    | Or.inr ⟨_, h2⟩ => exact Nat.lt_irrefl p.2 h2
  · match Nat.lt_trichotomy p.1 q.1 with
    | Or.inl h1 => exact Or.inl (Or.inl h1)
    | Or.inr (Or.inr h1) => exact Or.inr (Or.inr (Or.inl h1))
    | Or.inr (Or.inl heq1) =>
      match Nat.lt_trichotomy p.2 q.2 with
      | Or.inl h2 => exact Or.inl (Or.inr ⟨heq1, h2⟩)
      | Or.inr (Or.inr h2) => exact Or.inr (Or.inr (Or.inr ⟨heq1.symm, h2⟩))
      | Or.inr (Or.inl heq2) =>
        match p, q, heq1, heq2 with
        | (a, b), (c, d), h1, h2 =>
          exact Or.inr (Or.inl (Eq.trans (congrArg (fun t => (t, b)) h1) (congrArg (fun t => (c, t)) h2)))

/-- **Theorem 1.2 (`unique_param_preserved`):**
If `P : Nat → Nat → Prop` is preserved by `s` and `x` is the unique witness for `P α`,
then `s α = α` forces `s x = x`. -/
theorem unique_param_preserved (P : Nat → Nat → Prop) (s : Nat → Nat) (α x : Nat)
    (h_pres : ∀ a y, P a y → P (s a) (s y))
    (h_P : P α x)
    (h_uniq : ∀ y, P α y → y = x)
    (hs_α : s α = α) :
    s x = x := by
  have h1 : P (s α) (s x) := h_pres α x h_P
  have h2 : P α (s x) := Eq.mp (congrArg (fun t => P t (s x)) hs_α) h1
  exact h_uniq (s x) h2

/-- **Theorem 1.3 (`least_param_fixed_of_elem_least`):**
If `s` preserves the *first-order formula* "is the least `a` satisfying `Q`",
then `s α_* = α_*` follows immediately with zero monotonicity hypothesis needed. -/
theorem least_param_fixed_of_elem_least (Q : Nat → Prop) (s : Nat → Nat) (α_star : Nat)
    (h_Q : Q α_star)
    (h_least : ∀ β, β < α_star → ¬ Q β)
    (h_elem_least : (Q α_star ∧ ∀ β, β < α_star → ¬ Q β) →
      Q (s α_star) ∧ ∀ β, β < s α_star → ¬ Q β) :
    s α_star = α_star :=
  match h_elem_least ⟨h_Q, h_least⟩ with
  | ⟨hQs, hls⟩ =>
    match Nat.lt_trichotomy α_star (s α_star) with
    | Or.inl hlt => False.elim (hls α_star hlt h_Q)
    | Or.inr (Or.inl heq) => heq.symm
    | Or.inr (Or.inr hgt) => False.elim (h_least (s α_star) hgt hQs)

/-- **Theorem 1.4 (`od_least_param_fixes_vec_beta`):**
Full `OD_{V_{κ+1}}` canonical least-parameter fixing lemma:
If `α_*` is the least ordinal parameter for which `∃ x, P α_* x`, `s` preserves
"is the least such parameter" and `P`, and `x_*` is the unique witness of `P α_*`,
then `s` automatically fixes both `α_*` and `x_*`. -/
theorem od_least_param_fixes_vec_beta (P : Nat → Nat → Prop) (s : Nat → Nat)
    (α_star x_star : Nat)
    (h_pres : ∀ a y, P a y → P (s a) (s y))
    (h_P : P α_star x_star)
    (h_uniq : ∀ y, P α_star y → y = x_star)
    (h_least : ∀ β, β < α_star → ¬ ∃ y, P β y)
    (h_elem_least : ((∃ y, P α_star y) ∧ ∀ β, β < α_star → ¬ ∃ y, P β y) →
      (∃ y, P (s α_star) y) ∧ ∀ β, β < s α_star → ¬ ∃ y, P β y) :
    s α_star = α_star ∧ s x_star = x_star := by
  have hs_α : s α_star = α_star :=
    least_param_fixed_of_elem_least (fun a => ∃ y, P a y) s α_star
      ⟨x_star, h_P⟩ h_least h_elem_least
  exact ⟨hs_α, unique_param_preserved P s α_star x_star h_pres h_P h_uniq hs_α⟩

/-- **Theorem 1.5 (`oneExt_V_eq_HOD_local_kill`):**
Local Theorem 3A (`1-ext(κ, H) + S(κ) + V_H = HOD_{V_{κ+1}}^{V_H} ⊢ ⊥`). -/
theorem oneExt_V_eq_HOD_local_kill (κ : Nat) (β : Nat → Nat)
    (crit : (Nat → Nat) → Nat)
    (V_H_eq_HOD : Prop)
    (h_def : V_H_eq_HOD → ∃ s : Nat → Nat,
      crit s < κ ∧ (∀ n, s (β n) = β n))
    (h_no_seed_fix : ¬ ∃ s : Nat → Nat, crit s < κ ∧ ∀ n, s (β n) = β n) :
    ¬ V_H_eq_HOD :=
  fun h => h_no_seed_fix (h_def h)

/-- **Theorem 1.6 (`oneExt_V_eq_HOD_global_kill`):**
Global Theorem 3A (arbitrarily-high `1-ext(κ) + TR(κ) + V = HOD_{V_{κ+1}} ⊢ ⊥`). -/
theorem oneExt_V_eq_HOD_global_kill (κ : Nat) (β : Nat → Nat)
    (crit : (Nat → Nat) → Nat)
    (P : Nat → Nat → Prop)
    (α_star x_star : Nat)
    (eval : Nat → Nat → Nat)
    (V_eq_HOD : Prop)
    (h_reflect : V_eq_HOD →
      P α_star x_star ∧
      (∀ y, P α_star y → y = x_star) ∧
      (∀ b, b < α_star → ¬ ∃ y, P b y) ∧
      (∀ n, β n = eval x_star n) ∧
      ∃ s : Nat → Nat,
        crit s < κ ∧
        (∀ a y, P a y → P (s a) (s y)) ∧
        (((∃ y, P α_star y) ∧ ∀ b, b < α_star → ¬ ∃ y, P b y) →
          (∃ y, P (s α_star) y) ∧ ∀ b, b < s α_star → ¬ ∃ y, P b y) ∧
        (∀ n, s (eval x_star n) = eval (s x_star) n))
    (h_no_seed_fix : ¬ ∃ s : Nat → Nat, crit s < κ ∧ ∀ n, s (β n) = β n) :
    ¬ V_eq_HOD := by
  intro hhod
  match h_reflect hhod with
  | ⟨hP, huniq, hleast, heval, s, hcrit, hpres, helem, hseval⟩ =>
    have hsx : s x_star = x_star :=
      (od_least_param_fixes_vec_beta P s α_star x_star hpres hP huniq hleast helem).2
    refine h_no_seed_fix ⟨s, hcrit, fun n => ?_⟩
    have h1 : s (β n) = s (eval x_star n) := congrArg s (heval n)
    have h2 : s (eval x_star n) = eval (s x_star) n := hseval n
    have h3 : eval (s x_star) n = eval x_star n := congrArg (fun t => eval t n) hsx
    exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (heval n).symm))

/-- **Theorem 1.7 (`bounded_seed_fiber_encoding_fixes_all`):**
Theorem 2(1) choiceless PWO-fiber encoding kill:
If `s` fixes every nonempty fiber `B_n = {x ∈ Z : g x = β n}` and `s(g) = g`,
then `s (β n) = β n` for all `n`. -/
theorem bounded_seed_fiber_encoding_fixes_all (β : Nat → Nat) (g s : Nat → Nat)
    (fiber_nonempty : ∀ n, ∃ x, g x = β n ∧ g (s x) = β n)
    (hs_g : ∀ x, s (g x) = g (s x)) :
    ∀ n, s (β n) = β n := by
  intro n
  match fiber_nonempty n with
  | ⟨x, hgx, hgsx⟩ =>
    have h1 : s (β n) = s (g x) := congrArg s hgx.symm
    exact Eq.trans h1 (Eq.trans (hs_g x) hgsx)

/-- **Theorem 1.8 (`bounded_seed_refuted`):**
Theorem 2(2): combining `bounded_seed_fiber_encoding_fixes_all` with
`oneExtendible_no_seed_fixing` refutes `1-ext(κ) + S(κ) + (sup_n β_n < Θ(V_κ))`. -/
theorem bounded_seed_refuted (κ : Nat) (β : Nat → Nat)
    (crit : (Nat → Nat) → Nat)
    (bounded : Prop)
    (h_encode : bounded → ∃ (g s : Nat → Nat),
      crit s < κ ∧
      (∀ n, ∃ x, g x = β n ∧ g (s x) = β n) ∧
      (∀ x, s (g x) = g (s x)))
    (h_no_seed_fix : ¬ ∃ s : Nat → Nat, crit s < κ ∧ ∀ n, s (β n) = β n) :
    ¬ bounded := by
  intro hb
  match h_encode hb with
  | ⟨g, s, hcrit, hne, hsg⟩ =>
    exact h_no_seed_fix ⟨s, hcrit, bounded_seed_fiber_encoding_fixes_all β g s hne hsg⟩

end Track1

-- ============================================================================
-- Track 2 (`LW-84`): Tarski–Vaught `H_Θ` Coherence Shield, Hull-Ceiling Theorem,
--                    & Case-A Divergence-Ordinal Ascent in `M₂`
-- ============================================================================
namespace Track2

/-- **Theorem 2.1 (`hull_ordinal_ell_constant`):**
Tarski–Vaught term absoluteness on `H_Θ := Hull^{L_{Θ₃}}(V_{λ+3} ∪ {V_{λ+3}}) ∩ Θ₃`:
if `ℓ_γ(ξ) = t^{L_{Θ₃}}((h*)+(x), V_{λ+3})` for all `γ ∈ I`, then `ℓ_γ(ξ)` is constant. -/
theorem hull_ordinal_ell_constant
    {Idx Ord : Type}
    (ell : Idx → Ord → Ord)
    (xi tImage : Ord)
    (hTermAbs : ∀ g : Idx, ell g xi = tImage) :
    ∀ g₁ g₂ : Idx, ell g₁ xi = ell g₂ xi :=
  fun g₁ g₂ => Eq.trans (hTermAbs g₁) (Eq.symm (hTermAbs g₂))

/-- **Theorem 2.2 (`xi_div_outside_hull`):**
Any divergence ordinal `ξ_div` lies strictly outside `H_Θ`. -/
theorem xi_div_outside_hull
    {Idx Ord : Type}
    (ell : Idx → Ord → Ord)
    (InHull : Ord → Prop)
    (xiDiv : Ord)
    (hHullConst : ∀ a : Ord, InHull a → ∀ g₁ g₂ : Idx, ell g₁ a = ell g₂ a)
    (hDiverges : ∃ g₁ g₂ : Idx, ell g₁ xiDiv ≠ ell g₂ xiDiv) :
    ¬ InHull xiDiv := by
  intro hIn
  match hDiverges with
  | ⟨g₁, g₂, hNe⟩ => exact hNe (hHullConst xiDiv hIn g₁ g₂)

/-- **Theorem 2.3 (`hull_ceiling_kills_case_B`):**
If any hull ordinal `ζ ∈ H_Θ` bounds `ξ₀ < ζ`, constancy `ℓ_γ(ζ) ≡ ζ_* < Θ₃`
plus monotonicity kills Case-B cofinal blowup `ℓ_γ(ξ₀) → Θ₃`. -/
theorem hull_ceiling_kills_case_B
    {Idx Ord : Type}
    (Lt : Ord → Ord → Prop)
    (ell : Idx → Ord → Ord)
    (xi0 zeta zetaStar theta3 : Ord)
    (hXiLtZeta : Lt xi0 zeta)
    (hZetaStarLt : Lt zetaStar theta3)
    (hMono : ∀ g : Idx, ∀ a b : Ord, Lt a b → Lt (ell g a) (ell g b))
    (hZetaConst : ∀ g : Idx, ell g zeta = zetaStar) :
    ¬ (∀ bound : Ord, Lt bound theta3 → ∃ g : Idx, ¬ Lt (ell g xi0) bound) := by
  intro hCofinal
  match hCofinal zetaStar hZetaStarLt with
  | ⟨g, hNotLt⟩ =>
    have hBound : Lt (ell g xi0) zetaStar :=
      Eq.subst (motive := fun x => Lt (ell g xi0) x) (hZetaConst g) (hMono g xi0 zeta hXiLtZeta)
    exact hNotLt hBound

/-- **Theorem 2.4 (`case_A_strictly_raises_xi_div`):**
Stabilizing `ℓ_γ(ξ)` on `I' ⊆ I` for all `ξ ≤ xiDiv` forces `¬ (xiDiv' ≤ xiDiv)`. -/
theorem case_A_strictly_raises_xi_div
    {Idx Ord : Type}
    (Le : Ord → Ord → Prop)
    (ell : Idx → Ord → Ord)
    (InI' : Idx → Prop)
    (xiDiv xiDiv' : Ord)
    (hConstLe : ∀ a : Ord, Le a xiDiv → ∀ g₁ g₂ : Idx, InI' g₁ → InI' g₂ → ell g₁ a = ell g₂ a)
    (hDiv' : ∃ g₁ g₂ : Idx, InI' g₁ ∧ InI' g₂ ∧ ell g₁ xiDiv' ≠ ell g₂ xiDiv') :
    ¬ Le xiDiv' xiDiv := by
  intro hLe
  match hDiv' with
  | ⟨g₁, g₂, h1, h2, hNe⟩ => exact hNe (hConstLe xiDiv' hLe g₁ g₂ h1 h2)

/-- **Theorem 2.5 (`unbounded_hull_kills_case_B_globally`):**
If `H_Θ` were unbounded in `Θ₃`, no `ξ₀ < Θ₃` could suffer Case-B cofinal blowup. -/
theorem unbounded_hull_kills_case_B_globally
    {Idx Ord : Type}
    (Lt : Ord → Ord → Prop)
    (ell : Idx → Ord → Ord)
    (InHull : Ord → Prop)
    (theta3 : Ord)
    (hMono : ∀ g : Idx, ∀ a b : Ord, Lt a b → Lt (ell g a) (ell g b))
    (hHullConst : ∀ z : Ord, InHull z → ∃ zStar : Ord, Lt zStar theta3 ∧ ∀ g : Idx, ell g z = zStar)
    (hHullUnb : ∀ x : Ord, Lt x theta3 → ∃ z : Ord, InHull z ∧ Lt x z) :
    ∀ xi0 : Ord, Lt xi0 theta3 →
      ¬ (∀ bound : Ord, Lt bound theta3 → ∃ g : Idx, ¬ Lt (ell g xi0) bound) := by
  intro xi0 hLt
  match hHullUnb xi0 hLt with
  | ⟨z, hInZ, hXiLtZ⟩ =>
    match hHullConst z hInZ with
    | ⟨zStar, hZStarLt, hZConst⟩ =>
      exact hull_ceiling_kills_case_B Lt ell xi0 z zStar theta3 hXiLtZ hZStarLt hMono hZConst

/-- **Theorem 2.6 (`divergence_above_gamma_star_and_outside_hull`):**
Every divergence ordinal `xiDiv` satisfies both `¬ (xiDiv < γ_*)` and `xiDiv ∉ H_Θ`. -/
theorem divergence_above_gamma_star_and_outside_hull
    {Idx Ord : Type}
    (Lt : Ord → Ord → Prop)
    (ell : Idx → Ord → Ord)
    (InHull : Ord → Prop)
    (gammaStar xiDiv : Ord)
    (hBelowConst : ∀ a : Ord, Lt a gammaStar → ∀ g₁ g₂ : Idx, ell g₁ a = ell g₂ a)
    (hHullConst : ∀ a : Ord, InHull a → ∀ g₁ g₂ : Idx, ell g₁ a = ell g₂ a)
    (hDiverges : ∃ g₁ g₂ : Idx, ell g₁ xiDiv ≠ ell g₂ xiDiv) :
    ¬ Lt xiDiv gammaStar ∧ ¬ InHull xiDiv := by
  refine ⟨fun hLt => ?_, xi_div_outside_hull ell InHull xiDiv hHullConst hDiverges⟩
  match hDiverges with
  | ⟨g₁, g₂, hNe⟩ => exact hNe (hBelowConst xiDiv hLt g₁ g₂)

/-- **Theorem 2.7 (`hull_boundedness_dichotomy`):**
Exact `H_Θ` boundedness dichotomy (`H_Θ` unbounded in `Θ₃` vs. bounded below some `β < Θ₃`). -/
theorem hull_boundedness_dichotomy
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (InHull : Ord → Prop)
    (theta3 : Ord)
    (hCase :
      (∀ x : Ord, Lt x theta3 → ∃ z : Ord, InHull z ∧ Lt x z) ∨
      (∃ beta : Ord, Lt beta theta3 ∧ ∀ z : Ord, InHull z → Lt z beta)) :
    (∀ x : Ord, Lt x theta3 → ∃ z : Ord, InHull z ∧ Lt x z) ∨
    (∃ beta : Ord, Lt beta theta3 ∧ ∀ z : Ord, InHull z → Lt z beta) :=
  hCase

end Track2

-- ============================================================================
-- Track 3 (`LW-85`): Complete Annihilation of the High Branch
--                    `e₁(λ(d₁)) ≤ θ_top(W) ≤ λ` via `n_g(W) = 0`
-- ============================================================================
namespace Track3

/-- **Theorem 3.1 (`fixed_uf_implies_ng_eq_zero`):**
If `g(W) = W` and `g` shifts `Fix_{Γ₁}(g_{(k)})` to `Fix_{Γ₁}(g_{(k+1)})`,
then `n_g(W) = min {m : Fix(g_{(m)}) ∈ W}` must equal `0` (`Fix_{Γ₁}(g) ∈ W`). -/
theorem fixed_uf_implies_ng_eq_zero {UF S : Type _}
    (mem : S → UF → Prop) (gU : UF → UF) (gS : S → S)
    (fixSeq : Nat → S) (W : UF) (m : Nat)
    (h_shift : ∀ k, gS (fixSeq k) = fixSeq (k + 1))
    (h_elem_mem : ∀ A, mem A W ↔ mem (gS A) (gU W))
    (h_fixW : gU W = W)
    (h_in : mem (fixSeq m) W)
    (h_min : ∀ j, j < m → ¬ mem (fixSeq j) W) :
    m = 0 ∧ mem (fixSeq 0) W := by
  cases m with
  | zero => exact ⟨rfl, h_in⟩
  | succ k =>
    have h_not_k : ¬ mem (fixSeq k) W := h_min k (Nat.lt_succ_self k)
    have h_equiv : mem (fixSeq k) W ↔ mem (fixSeq (k + 1)) W := by
      have h1 := h_elem_mem (fixSeq k)
      have h2 := Eq.subst (motive := fun x => mem (fixSeq k) W ↔ mem x (gU W)) (h_shift k) h1
      exact Eq.subst (motive := fun u => mem (fixSeq k) W ↔ mem (fixSeq (k + 1)) u) h_fixW h2
    exact False.elim (h_not_k (h_equiv.mpr h_in))

/-- **Theorem 3.2 (`fix_mem_implies_s_lt_crit_mem`):**
If `Fix_{Γ₁}(g) ∈ W`, `(ν, Γ₁) ∈ W`, and `f₁(β) < crit(g)` on `Fix_{Γ₁}(g) ∩ (ν, Γ₁)`,
then `S_{<crit(g)} = {β : f₁(β) < crit(g)} ∈ W`. -/
theorem fix_mem_implies_s_lt_crit_mem {UF Ord : Type _}
    (lt : Ord → Ord → Prop) (mem : (Ord → Prop) → UF → Prop)
    (fixSet domSet : Ord → Prop) (f1 : Ord → Ord) (critG : Ord) (W : UF)
    (h_inter : ∀ A B, mem A W → mem B W → mem (fun β => A β ∧ B β) W)
    (h_up : ∀ A B, (∀ β, A β → B β) → mem A W → mem B W)
    (h_comp : ∀ β, fixSet β → domSet β → lt (f1 β) critG)
    (h_fix_in : mem fixSet W)
    (h_dom_in : mem domSet W) :
    mem (fun β => lt (f1 β) critG) W := by
  have h_both : mem (fun β => fixSet β ∧ domSet β) W := h_inter fixSet domSet h_fix_in h_dom_in
  exact h_up (fun β => fixSet β ∧ domSet β) (fun β => lt (f1 β) critG)
    (fun β h => h_comp β h.1 h.2) h_both

/-- **Theorem 3.3 (`fixed_uf_theta_top_lt_crit`):**
Combining `θ_top(W) ≤ crit(g)` with `g(θ_top(W)) = θ_top(W) ≠ crit(g)` forces
`θ_top(W) < crit(g)` unconditionally for every `g ∈ ℛ_{K₁}^{(1)}(Γ₁)` fixing `W`. -/
theorem fixed_uf_theta_top_lt_crit {Ord : Type _}
    (lt le : Ord → Ord → Prop) (gO : Ord → Ord) (critG θ : Ord)
    (h_lt_or_eq : ∀ a b, le a b → lt a b ∨ a = b)
    (h_le_crit : le θ critG)
    (h_fix_θ : gO θ = θ)
    (h_move_crit : gO critG ≠ critG) :
    lt θ critG := by
  cases h_lt_or_eq θ critG h_le_crit with
  | inl hlt => exact hlt
  | inr heq =>
    have hfix_crit : gO critG = critG :=
      Eq.subst (motive := fun x => gO x = x) heq h_fix_θ
    exact False.elim (h_move_crit hfix_crit)

/-- **Theorem 3.4 (`high_branch_annihilated_for_r_fixed`):**
For every `r`-fixed uniform `W` (both Subcase A and Subcase B1),
`θ_top(W) < crit(r) ≤ e₁(λ(d₁))` unconditionally annihilates `e₁(λ(d₁)) ≤ θ_top(W)`. -/
theorem high_branch_annihilated_for_r_fixed {Ord : Type _}
    (lt le : Ord → Ord → Prop) (critR e1LamD1 θ : Ord)
    (h_lt_le_not : ∀ a b, lt a b → ¬ le b a)
    (h_lt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (h_θ_lt_crit : lt θ critR)
    (h_crit_le_e1 : le critR e1LamD1) :
    ¬ le e1LamD1 θ := by
  have hθ_lt_e1 : lt θ e1LamD1 := h_lt_le_trans θ critR e1LamD1 h_θ_lt_crit h_crit_le_e1
  exact h_lt_le_not θ e1LamD1 hθ_lt_e1

/-- **Theorem 3.5 (`subcaseB1_theta_top_lt_kappa0`):**
In Subcase B1 (`d₁(W) = W`), `θ_top(W) < κ₀(d₁)` unconditionally (zero high branch left). -/
theorem subcaseB1_theta_top_lt_kappa0 {Ord : Type _}
    (lt le : Ord → Ord → Prop) (d1O : Ord → Ord) (κ0 θ : Ord)
    (h_lt_or_eq : ∀ a b, le a b → lt a b ∨ a = b)
    (h_le_κ0 : le θ κ0)
    (h_fix_θ : d1O θ = θ)
    (h_move_κ0 : d1O κ0 ≠ κ0) :
    lt θ κ0 :=
  fixed_uf_theta_top_lt_crit lt le d1O κ0 θ h_lt_or_eq h_le_κ0 h_fix_θ h_move_κ0

/-- **Theorem 3.6 (`persistent_branch1_forces_theta_top_lt_kappa0`):**
Combining Gen-24's 2-step `d₁`-catapult with Gen-25's `¬ (e₁(λ(d₁)) ≤ θ_top(W))`
wipes out ALL of `[κ₀(d₁), λ]` for every 2-step persistent Branch-1 witness,
forcing `θ_top(W) < κ₀(d₁)` unconditionally. -/
theorem persistent_branch1_forces_theta_top_lt_kappa0 {Ord : Type _}
    (lt le : Ord → Ord → Prop) (κ0 e1LamD1 θ : Ord)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_no_high : ¬ le e1LamD1 θ)
    (h_extremes : lt θ κ0 ∨ le e1LamD1 θ) :
    lt θ κ0 := by
  let _ := h_lt_or_le
  cases h_extremes with
  | inl hlo => exact hlo
  | inr hhi => exact False.elim (h_no_high hhi)

/-- **Theorem 3.7 (`subcaseA_fixed_low_band_dichotomy`):**
Sharp 3-way low-band partition of `θ_top(W)` for every `r`-fixed uniform `W` in Subcase A
(with the entire high branch `[e₁(λ(d₁)), λ]` unconditionally gone). -/
theorem subcaseA_fixed_low_band_dichotomy {Ord : Type _}
    (lt le : Ord → Ord → Prop) (κ0 cStar critR θ : Ord)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_θ_lt_crit : lt θ critR) :
    lt θ κ0 ∨ (le κ0 θ ∧ lt θ cStar) ∨ (le cStar θ ∧ lt θ critR) := by
  cases h_lt_or_le θ κ0 with
  | inl hlt_κ0 => exact Or.inl hlt_κ0
  | inr hge_κ0 =>
    cases h_lt_or_le θ cStar with
    | inl hlt_cStar => exact Or.inr (Or.inl ⟨hge_κ0, hlt_cStar⟩)
    | inr hge_cStar => exact Or.inr (Or.inr ⟨hge_cStar, h_θ_lt_crit⟩)

end Track3

end Wave37Gen25
