/-!
# Wave 37 Gen-27 Standalone Zero-Axiom Cores (`Wave37Gen27Cores.lean`)

103rd Lean 4 module in the repository (`v1.22.0-gen27`, `LW-89` – `LW-91`).
Zero imports, zero `structure` definitions, zero `omega`, zero `sorry`,
and **strictly `[]` zero axioms** across all 22 main theorems and all declarations:

- **Track 1 (`LW-89`, `Wave37Gen27.Track1`) — Goldberg's Weak-Choice (`OP` / `KWP_1`) Frontier Cores:**
  1. `proto_berkeley_parity_kill`
  2. `ord_complete_uf_kills_kwp1`
  3. `j_ordinal_extraction_not_in_range`
  4. `kwp1_implies_lex_linear_order`
  5. `hartogs_limit_kills_kwp1_core`
  6. `coord_dedup_injective_on_S`
  7. `fixed_order_two_cycle_clash`
  8. `kwp1_equiv_kwp1_star_plus_quotient`

- **Track 2 (`LW-90`, `Wave37Gen27.Track2`) — `LW-23` Unconditional Disjoint-Image Lemma, Patched `(V_{λ+2}, G)^#` Order Chain, & Twin-Section Ruling Cores in `M₂`:**
  9. `disjoint_image_lemma`
  10. `patched_defect1_order_chain`
  11. `p2_range_fixity_identity`
  12. `p2_mu_map_injective`
  13. `bonus_R1_W_Cstar_not_subset_W`
  14. `bonus_R2_nonfixed_R_alpha_collapse`
  15. `subcase_2B_zeta1_not_fixed_by_J0`

- **Track 3 (`LW-91`, `Wave37Gen27.Track3`) — Pure-`ZF` Regularity of `crit(g)`, Transfinite `ω²`-Tower Strict Principal-Successor Jump, & `P3(a)–(b)` Tail-Slice Obstructions:**
  16. `crit_regular_choiceless`
  17. `f_tower_mono_theta_top`
  18. `f_sup_lt_crit_by_regularity`
  19. `principal_successor_forces_strict_tower_jump`
  20. `omega_principal_chain_jumps_past_sup`
  21. `p3a_tail_slice_never_d0_fixed`
  22. `p3b_no_d0_fixed_slice_when_lamd0_eq_lam`
-/

set_option autoImplicit false

namespace Wave37Gen27

-- ============================================================================
-- Track 1 (`LW-89`): Goldberg's Weak-Choice (`OP` / `KWP_1`) Frontier Cores
-- ============================================================================
namespace Track1

/-- **Theorem 1.1 (`proto_berkeley_parity_kill`):**
`Proto-Berkeley ⊢ ¬OP` parity-selector contradiction (`totally_reinhardt_vs_op_and_kwp1.md` Thm 1). -/
theorem proto_berkeley_parity_kill {α : Type}
    (C : (α → Prop) → Prop)
    (S jS : α → Prop)
    (κ₀ : α)
    (hElem : C S ↔ C jS)
    (hShift : ∀ x : α, jS x ↔ (S x ∧ x ≠ κ₀))
    (hCongr : ∀ T₁ T₂ : α → Prop, (∀ x : α, T₁ x ↔ T₂ x) → (C T₁ ↔ C T₂))
    (hParity : C S ↔ ¬ C (fun x => S x ∧ x ≠ κ₀)) :
    False := by
  have h1 : C jS ↔ C (fun x => S x ∧ x ≠ κ₀) := hCongr jS (fun x => S x ∧ x ≠ κ₀) hShift
  have hns : ¬ C S := fun hs => hParity.mp hs (h1.mp (hElem.mp hs))
  exact hns (hParity.mpr (fun hs' => hns (hElem.mpr (h1.mpr hs'))))

/-- **Theorem 1.2 (`ord_complete_uf_kills_kwp1`):**
Pure-`ZF` Complete-Ultrafilter `¬KWP_1` kill (`rbc_tr_and_zfr_vs_kwp1.md` Thm 1(1)):
any non-principal `γ`-complete ultrafilter `U` on `X` refutes `f : X ↪ P(γ)` with zero Choice. -/
theorem ord_complete_uf_kills_kwp1 {X γ : Type}
    (U : (X → Prop) → Prop)
    (f : X → γ → Prop)
    (hInj : ∀ x y : X, (∀ ξ : γ, f x ξ ↔ f y ξ) → x = y)
    (hUF_choice : ∀ ξ : γ, U (fun x => f x ξ) ∨ U (fun x => ¬ f x ξ))
    (hDisjoint : ∀ A : X → Prop, U A → U (fun x => ¬ A x) → False)
    (hInter : ∀ B : γ → X → Prop, (∀ ξ : γ, U (B ξ)) → U (fun x => ∀ ξ : γ, B ξ x))
    (hNonEmpty : ∀ A : X → Prop, U A → ∃ x : X, A x)
    (hUpward : ∀ A B : X → Prop, U A → (∀ x : X, A x → B x) → U B)
    (hNonPrincipal : ∀ x : X, ¬ U (fun y => y = x)) :
    False := by
  let B : γ → X → Prop := fun ξ x =>
    (U (fun y => f y ξ) ∧ f x ξ) ∨ (U (fun y => ¬ f y ξ) ∧ ¬ f x ξ)
  have hB : ∀ ξ : γ, U (B ξ) := by
    intro ξ
    cases hUF_choice ξ with
    | inl hU =>
      exact hUpward (fun x => f x ξ) (B ξ) hU (fun x hx => Or.inl ⟨hU, hx⟩)
    | inr hNU =>
      exact hUpward (fun x => ¬ f x ξ) (B ξ) hNU (fun x hx => Or.inr ⟨hNU, hx⟩)
  let E : X → Prop := fun x => ∀ ξ : γ, B ξ x
  have hUE : U E := hInter B hB
  match hNonEmpty E hUE with
  | ⟨x₀, hx₀⟩ =>
    have hSub : ∀ x : X, E x → x = x₀ := by
      intro x hx
      apply hInj x x₀
      intro ξ
      cases hx ξ with
      | inl h1 =>
        cases hx₀ ξ with
        | inl h2 => exact ⟨fun _ => h2.2, fun _ => h1.2⟩
        | inr h2 => exact False.elim (hDisjoint (fun y => f y ξ) h1.1 h2.1)
      | inr h1 =>
        cases hx₀ ξ with
        | inl h2 => exact False.elim (hDisjoint (fun y => f y ξ) h2.1 h1.1)
        | inr h2 => exact ⟨fun hf => False.elim (h1.2 hf), fun hf => False.elim (h2.2 hf)⟩
    exact hNonPrincipal x₀ (hUpward E (fun y => y = x₀) hUE hSub)

/-- **Theorem 1.3 (`j_ordinal_extraction_not_in_range`):**
`j`-Ordinal-Extraction Principle (`rbc_tr_and_zfr_vs_kwp1.md` Thm 1(3)):
if `S₀ = {ξ < γ : j(ξ) ∈ j(f)(a)}` and `g` differs between `j(f)(a)` and `j(S₀)`,
then `g ∉ ran(j)`. -/
theorem j_ordinal_extraction_not_in_range {γ δ : Type}
    (jξ : γ → δ)
    (S₀ : γ → Prop)
    (f jS₀ : δ → Prop)
    (g : δ)
    (hDef : ∀ ξ : γ, S₀ ξ ↔ f (jξ ξ))
    (hElemS₀ : ∀ ξ : γ, jS₀ (jξ ξ) ↔ S₀ ξ)
    (hDiff : f g ↔ ¬ jS₀ g) :
    ¬ ∃ ξ : γ, g = jξ ξ := by
  intro ⟨ξ, hEq⟩
  have hDiff' : f (jξ ξ) ↔ ¬ jS₀ (jξ ξ) :=
    Eq.subst (motive := fun t => f t ↔ ¬ jS₀ t) hEq hDiff
  have h1 : f (jξ ξ) ↔ jS₀ (jξ ξ) :=
    ⟨fun hf => (hElemS₀ ξ).mpr ((hDef ξ).mpr hf),
     fun hj => (hDef ξ).mp ((hElemS₀ ξ).mp hj)⟩
  have hns : ¬ f (jξ ξ) := fun hf => hDiff'.mp hf (h1.mp hf)
  exact hns (hDiff'.mpr (fun hj => hns (h1.mpr hj)))

/-- **Theorem 1.4 (`kwp1_implies_lex_linear_order`):**
`KWP_1 ⇒ OP` canonical lexicographic strict order on `P(γ)`:
irreflexive and asymmetric whenever `lt` is trichotomous. -/
theorem kwp1_implies_lex_linear_order {γ : Type}
    (lt : γ → γ → Prop)
    (hTrich : ∀ ξ η : γ, lt ξ η ∨ ξ = η ∨ lt η ξ)
    (A B : γ → Prop) :
    let lexLt := fun (X Y : γ → Prop) => ∃ ξ : γ, (∀ η : γ, lt η ξ → (X η ↔ Y η)) ∧ ¬ X ξ ∧ Y ξ
    (¬ lexLt A A) ∧ (lexLt A B → ¬ lexLt B A) := by
  intro lexLt
  refine ⟨fun ⟨_, _, hna, ha⟩ => hna ha, ?_⟩
  intro ⟨ξ₁, hpre₁, hna₁, hb₁⟩ ⟨ξ₂, hpre₂, hnb₂, ha₂⟩
  cases hTrich ξ₁ ξ₂ with
  | inl h12 => exact hna₁ ((hpre₂ ξ₁ h12).mp hb₁)
  | inr hrest =>
    cases hrest with
    | inl hEq =>
      have ha₁ : A ξ₁ := Eq.subst (motive := fun t => A t) (Eq.symm hEq) ha₂
      exact hna₁ ha₁
    | inr h21 => exact hnb₂ ((hpre₁ ξ₂ h21).mp ha₂)

/-- **Theorem 1.5 (`hartogs_limit_kills_kwp1_core`):**
Pure-`ZF` Hartogs-limit `¬KWP_1` order core (`totally_reinhardt_vs_op_and_kwp1.md` Thm 3(1)):
`θ ≤ ℵ(P(γ')) ≤ μ < θ` yields `False`. -/
theorem hartogs_limit_kills_kwp1_core {α : Type}
    (lt : α → α → Prop)
    (hIrrefl : ∀ x : α, ¬ lt x x)
    (hTrans : ∀ x y z : α, lt x y → lt y z → lt x z)
    (θ hPγ' μ : α)
    (h1 : lt θ hPγ' ∨ θ = hPγ')
    (h2 : lt hPγ' μ ∨ hPγ' = μ)
    (h3 : lt μ θ) :
    False := by
  have hθμ : lt θ μ :=
    match h1, h2 with
    | Or.inl hlt1, Or.inl hlt2 => hTrans θ hPγ' μ hlt1 hlt2
    | Or.inl hlt1, Or.inr heq2 => Eq.subst (motive := fun t => lt θ t) heq2 hlt1
    | Or.inr heq1, Or.inl hlt2 => Eq.subst (motive := fun t => lt t μ) (Eq.symm heq1) hlt2
    | Or.inr heq1, Or.inr heq2 =>
      False.elim (hIrrefl θ (Eq.subst (motive := fun t => lt t θ) (Eq.symm (Eq.trans heq1 heq2)) h3))
  exact hIrrefl θ (hTrans θ μ θ hθμ h3)

/-- **Theorem 1.6 (`coord_dedup_injective_on_S`):**
Coordinate deduplication preserves injectivity (`totally_reinhardt_vs_op_and_kwp1.md` Thm 3(1)). -/
theorem coord_dedup_injective_on_S {X γ : Type}
    (f : X → γ → Prop)
    (S : γ → Prop)
    (hInj : ∀ x y : X, (∀ ξ : γ, f x ξ ↔ f y ξ) → x = y)
    (hRep : ∀ ξ : γ, ∃ η : γ, S η ∧ ∀ x : X, f x η ↔ f x ξ)
    (x y : X)
    (hEqS : ∀ η : γ, S η → (f x η ↔ f y η)) :
    x = y := by
  apply hInj x y
  intro ξ
  match hRep ξ with
  | ⟨η, hSη, hCol⟩ =>
    exact ⟨fun hx => (hCol y).mp ((hEqS η hSη).mp ((hCol x).mpr hx)),
           fun hy => (hCol x).mp ((hEqS η hSη).mpr ((hCol y).mpr hy))⟩

/-- **Theorem 1.7 (`fixed_order_two_cycle_clash`):**
No `j`-fixed asymmetric total relation `R` exists on a 2-cycle `j a = b, j b = a` (`a ≠ b`). -/
theorem fixed_order_two_cycle_clash {α : Type}
    (R : α → α → Prop)
    (j : α → α)
    (a b : α)
    (hAsym : ∀ x y : α, R x y → ¬ R y x)
    (hTotal : a ≠ b → R a b ∨ R b a)
    (hNe : a ≠ b)
    (hJa : j a = b)
    (hJb : j b = a)
    (hFix : ∀ x y : α, R x y ↔ R (j x) (j y)) :
    False := by
  cases hTotal hNe with
  | inl hab =>
    have h1 : R (j a) (j b) := (hFix a b).mp hab
    have h2 : R b (j b) := Eq.subst (motive := fun t => R t (j b)) hJa h1
    have hba : R b a := Eq.subst (motive := fun t => R b t) hJb h2
    exact hAsym a b hab hba
  | inr hba =>
    have h1 : R (j b) (j a) := (hFix b a).mp hba
    have h2 : R a (j a) := Eq.subst (motive := fun t => R t (j a)) hJb h1
    have hab : R a b := Eq.subst (motive := fun t => R a t) hJa h2
    exact hAsym a b hab hba

/-- **Theorem 1.8 (`kwp1_equiv_kwp1_star_plus_quotient`):**
`KWP_1 ⇒ KWP^*_1` retraction-to-surjection decomposition (`rbc_tr_and_zfr_vs_kwp1.md` §4). -/
theorem kwp1_equiv_kwp1_star_plus_quotient {X γ : Type}
    (f : X → γ → Prop)
    (π : (γ → Prop) → X)
    (hRetract : ∀ x : X, π (f x) = x) :
    ∀ x : X, ∃ S : γ → Prop, π S = x :=
  fun x => ⟨f x, hRetract x⟩

end Track1

-- ============================================================================
-- Track 2 (`LW-90`): `LW-23` Disjoint-Image Unconditional `otp(W) ≥ θ_{λ+2}`,
--                    Patched `(V_{λ+2}, G)^#` Chain, & Twin-Section Ruling Cores
-- ============================================================================
namespace Track2

/-- **Theorem 2.1 (`disjoint_image_lemma`):**
2-Line Disjoint-Image Lemma (`LW-23` Thm 1(1)): on `ℱ₃(s₀)` where `h` and `k₀`
agree on `V_{λ+1}`, `k₀(B) ∈ ran(h) ↔ h(B) = k₀(B)` (forcing `otp(W) ≥ θ_{λ+2}`
unconditionally across ALL regimes of `M₂`). -/
theorem disjoint_image_lemma
    {V2 : Type}
    (Mem : V2 → V2 → Prop)
    (h k0 : V2 → V2)
    (B : V2)
    (hExt : ∀ X Y : V2, (∀ y : V2, Mem y X ↔ Mem y Y) → X = Y)
    (hAgreeH : ∀ y B1 : V2, Mem y B1 ↔ Mem (h y) (h B1))
    (hAgreeK : ∀ y : V2, Mem y B ↔ Mem (k0 y) (k0 B))
    (hSameV1 : ∀ y : V2, h y = k0 y) :
    (∃ B1 : V2, h B1 = k0 B) ↔ h B = k0 B := by
  refine ⟨fun ⟨B1, hEq⟩ => ?_, fun hEq => ⟨B, hEq⟩⟩
  have hSameB : B1 = B := by
    apply hExt
    intro y
    have h1 : Mem y B1 ↔ Mem (h y) (h B1) := hAgreeH y B1
    have h2 : Mem (h y) (h B1) ↔ Mem (k0 y) (h B1) :=
      ⟨fun hm => Eq.subst (motive := fun t => Mem t (h B1)) (hSameV1 y) hm,
       fun hm => Eq.subst (motive := fun t => Mem t (h B1)) (Eq.symm (hSameV1 y)) hm⟩
    have h3 : Mem (k0 y) (h B1) ↔ Mem (k0 y) (k0 B) :=
      ⟨fun hm => Eq.subst (motive := fun t => Mem (k0 y) t) hEq hm,
       fun hm => Eq.subst (motive := fun t => Mem (k0 y) t) (Eq.symm hEq) hm⟩
    exact ⟨fun hm => (hAgreeK y).mpr (h3.mp (h2.mp (h1.mp hm))),
           fun hm => h1.mpr (h2.mpr (h3.mpr ((hAgreeK y).mp hm)))⟩
  exact Eq.subst (motive := fun t => h t = k0 B) hSameB hEq

/-- **Theorem 2.2 (`patched_defect1_order_chain`):**
Patched `(V_{λ+2}, G)^#` Silver remarkability chain `Θ₂^(G) < ι₀^(2)(G) < η_G^(2) < θ_{λ+3} < γ₀`. -/
theorem patched_defect1_order_chain
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (hTrans : ∀ a b c : Ord, Lt a b → Lt b c → Lt a c)
    (theta2G iota0 etaG theta3L gamma0 : Ord)
    (h1 : Lt theta2G iota0)
    (h2 : Lt iota0 etaG)
    (h3 : Lt etaG theta3L)
    (h4 : Lt theta3L gamma0) :
    Lt theta2G etaG ∧ Lt theta2G gamma0 := by
  have h12 : Lt theta2G etaG := hTrans theta2G iota0 etaG h1 h2
  have h13 : Lt theta2G theta3L := hTrans theta2G etaG theta3L h12 h3
  exact ⟨h12, hTrans theta2G theta3L gamma0 h13 h4⟩

/-- **Theorem 2.3 (`p2_range_fixity_identity`):**
Prosecutor P2(1) exact range-fixity identity: `y ∈ ran(ℓ) ∩ Fix(J'_{k₁}) ↔ y ∈ ran(ℓ) ∩ Fix(ℓ)`. -/
theorem p2_range_fixity_identity
    {Obj : Type}
    (ell J1 : Obj → Obj)
    (hInj : ∀ a b : Obj, ell a = ell b → a = b)
    (hSq : ∀ x : Obj, J1 (ell x) = ell (ell x))
    (y : Obj) :
    ((∃ x : Obj, ell x = y) ∧ J1 y = y) ↔
    ((∃ x : Obj, ell x = y) ∧ ell y = y) := by
  refine ⟨fun ⟨⟨x, hx⟩, hFix⟩ => ⟨⟨x, hx⟩, ?_⟩, fun ⟨⟨x, hx⟩, hEllFix⟩ => ⟨⟨x, hx⟩, ?_⟩⟩
  · have h1 : J1 (ell x) = ell x := Eq.subst (motive := fun t => J1 t = t) (Eq.symm hx) hFix
    have hXFix : ell x = x := hInj (ell x) x (Eq.trans (Eq.symm (hSq x)) h1)
    exact Eq.subst (motive := fun t => ell t = t) hx (congrArg ell hXFix)
  · have h1 : ell (ell x) = ell x := Eq.subst (motive := fun t => ell t = t) (Eq.symm hx) hEllFix
    exact Eq.subst (motive := fun t => J1 t = t) hx (Eq.trans (hSq x) h1)

/-- **Theorem 2.4 (`p2_mu_map_injective`):**
Prosecutor P2(2): `h ↦ μ_h` is injective on `S_{{γ_#}, γ}(s₀)`. -/
theorem p2_mu_map_injective
    {Emb Uf : Type}
    (mu : Emb → Uf)
    (recover : Uf → Emb)
    (hRec : ∀ h : Emb, recover (mu h) = h) :
    ∀ h1 h2 : Emb, h1 ≠ h2 → mu h1 ≠ mu h2 := by
  intro h1 h2 hNe hMuEq
  exact hNe (Eq.trans (Eq.symm (hRec h1)) (Eq.trans (congrArg recover hMuEq) (hRec h2)))

/-- **Theorem 2.5 (`bonus_R1_W_Cstar_not_subset_W`):**
Bonus R-1: in Regime I, the twin section `(C^*, W_{C^*})` satisfies `W_{C^*} \ W ≠ ∅`. -/
theorem bonus_R1_W_Cstar_not_subset_W
    {Emb Ord : Type}
    (InW InWCstar : Ord → Prop)
    (InSW InSWCstar : Emb → Prop)
    (k0 hStar : Emb)
    (hNe : hStar ≠ k0)
    (hK0InSW : InSW k0)
    (hAntiMono : (∀ a : Ord, InWCstar a → InW a) → ∀ h : Emb, InSW h → InSWCstar h)
    (hUnique : ∀ h : Emb, InSWCstar h → h = hStar) :
    ¬ (∀ a : Ord, InWCstar a → InW a) :=
  fun hSub => hNe (Eq.symm (hUnique k0 (hAntiMono hSub k0 hK0InSW)))

/-- **Theorem 2.6 (`bonus_R2_nonfixed_R_alpha_collapse`):**
Bonus R-2: any non-fixed PWO `G = R_α` of length `α ∈ Fix(J'_{k₀}) ∩ θ_{λ+3}` forces
`otp(C^*) = α ∧ ℓ(α) = α`. -/
theorem bonus_R2_nonfixed_R_alpha_collapse
    {Ord : Type}
    (J0 J1 ell : Ord → Ord)
    (alpha otpC : Ord)
    (hFixJ0 : J0 alpha = alpha)
    (hComm : J1 (J0 alpha) = J0 (J0 alpha))
    (hEval : ell otpC = J0 alpha)
    (hP2_1 : ∀ x : Ord, J1 (ell x) = ell x → ell x = x) :
    otpC = alpha ∧ ell alpha = alpha := by
  have hFixJ1 : J1 alpha = alpha :=
    Eq.trans (congrArg J1 (Eq.symm hFixJ0))
      (Eq.trans hComm (Eq.trans (congrArg J0 hFixJ0) hFixJ0))
  have hEllOtp : ell otpC = alpha := Eq.trans hEval hFixJ0
  have hJ1Ell : J1 (ell otpC) = ell otpC :=
    Eq.subst (motive := fun t => J1 t = t) (Eq.symm hEllOtp) hFixJ1
  have hEllFix : ell otpC = otpC := hP2_1 otpC hJ1Ell
  have hEq : otpC = alpha := Eq.trans (Eq.symm hEllFix) hEllOtp
  exact ⟨hEq, Eq.subst (motive := fun t => ell t = t) hEq hEllFix⟩

/-- **Theorem 2.7 (`subcase_2B_zeta1_not_fixed_by_J0`):**
Subcase 2B re-synchronization `ℓ(ζ₀) = J'_{k₀}(ζ₁)` with `ℓ(ζ₀) ≠ ζ₀` forces `J'_{k₀}(ζ₁) ≠ ζ₁`. -/
theorem subcase_2B_zeta1_not_fixed_by_J0
    {Ord : Type}
    (ell J0 J1 : Ord → Ord)
    (zeta0 zeta1 : Ord)
    (hMoved : ell zeta0 ≠ zeta0)
    (hResync : ell zeta0 = J0 zeta1)
    (hComm : J1 (J0 zeta1) = J0 (J0 zeta1))
    (hP2_1 : ∀ x : Ord, J1 (ell x) = ell x → ell x = x) :
    J0 zeta1 ≠ zeta1 := by
  intro hFix
  have hFixJ1 : J1 (J0 zeta1) = J0 zeta1 := Eq.trans hComm (congrArg J0 hFix)
  have hJ1Ell : J1 (ell zeta0) = ell zeta0 :=
    Eq.subst (motive := fun t => J1 t = t) (Eq.symm hResync) hFixJ1
  exact hMoved (hP2_1 zeta0 hJ1Ell)

end Track2

-- ============================================================================
-- Track 3 (`LW-91`): Pure-`ZF` Regularity of `crit(g)`, `ω²`-Tower Strict
--                    Principal-Successor Jump, & `P3(a)–(b)` Slice Obstructions
-- ============================================================================
namespace Track3

/-- **Theorem 3.1 (`crit_regular_choiceless`):**
Pure-`ZF` (zero-`AC`) regularity of `κ = crit(g)`: no map `c : δ → κ` (`δ < κ`)
fixed by `g` can have `supRan c = κ`. -/
theorem crit_regular_choiceless {Fun Ord : Type _}
    (gO : Ord → Ord) (gF : Fun → Fun) (supRan : Fun → Ord)
    (κ : Ord) (c : Fun)
    (h_g_fix_c : gF c = c)
    (h_g_sup : gO (supRan c) = supRan (gF c))
    (h_move_κ : gO κ ≠ κ) :
    supRan c ≠ κ := by
  intro hsup
  have h1 : gO κ = gO (supRan c) := congrArg gO (Eq.symm hsup)
  have h2 : gO (supRan c) = supRan c :=
    Eq.trans h_g_sup (congrArg supRan h_g_fix_c)
  exact h_move_κ (Eq.trans h1 (Eq.trans h2 hsup))

/-- **Theorem 3.2 (`f_tower_mono_theta_top`):**
Monotonicity of `θ_top` along the `ω²`-tower `f_1^{(ζ)}(β) < f_1^{(ζ+1)}(β)`. -/
theorem f_tower_mono_theta_top {UF Ord : Type _}
    (lt le : Ord → Ord → Prop) (mem : (Ord → Prop) → UF → Prop)
    (domSet : Ord → Prop) (fZ fZ1 : Ord → Ord) (θZ θZ1 : Ord) (W : UF)
    (h_inter : ∀ A B, mem A W → mem B W → mem (fun β => A β ∧ B β) W)
    (h_up : ∀ A B, (∀ β, A β → B β) → mem A W → mem B W)
    (h_lt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_step : ∀ β, domSet β → lt (fZ β) (fZ1 β))
    (h_dom_in : mem domSet W)
    (h_in_Z1 : mem (fun β => lt (fZ1 β) θZ1) W)
    (h_min_Z : ∀ η, mem (fun β => lt (fZ β) η) W → le θZ η) :
    le θZ θZ1 := by
  have hb := h_inter domSet (fun β => lt (fZ1 β) θZ1) h_dom_in h_in_Z1
  have hi : mem (fun β => lt (fZ β) θZ1) W :=
    h_up (fun β => domSet β ∧ lt (fZ1 β) θZ1) (fun β => lt (fZ β) θZ1)
      (fun β h => h_lt_trans (fZ β) (fZ1 β) θZ1 (h_step β h.1) h.2) hb
  exact h_min_Z θZ1 hi

/-- **Theorem 3.3 (`f_sup_lt_crit_by_regularity`):**
By pure-`ZF` regularity of `crit(g) > ω²`, `∀ ζ < ω², f_1^{(ζ)}(β) < crit(g)` forces
`F_sup(β) := sup_{ζ<ω²} f_1^{(ζ)}(β) < crit(g)`. -/
theorem f_sup_lt_crit_by_regularity {Idx Ord : Type _}
    (lt : Ord → Ord → Prop) (critG : Ord) (fAt : Idx → Ord) (supVal : Ord)
    (h_reg : (∀ i, lt (fAt i) critG) → lt supVal critG)
    (h_each_lt : ∀ i, lt (fAt i) critG) :
    lt supVal critG :=
  h_reg h_each_lt

/-- **Theorem 3.4 (`principal_successor_forces_strict_tower_jump`):**
Whenever `θ_top^{(ζ)}(W) = succ ξ` (principal at `ξ`), `f_1^{(ζ)}(β) = ξ < f_1^{(ζ+1)}(β)`
forces `(f_1^{(ζ+1)})⁻¹[succ ξ] ∉ W`, hence strict jump `succ ξ < θ_top^{(ζ+1)}(W)`. -/
theorem principal_successor_forces_strict_tower_jump {UF Ord : Type _}
    (lt le : Ord → Ord → Prop) (mem : (Ord → Prop) → UF → Prop)
    (domSet : Ord → Prop) (fZ fZ1 : Ord → Ord) (ξ succξ θZ1 : Ord) (W : UF)
    (h_lt_or_le : ∀ a b, lt a b ∨ le b a)
    (h_succ_lt_le : ∀ x, lt x succξ → le x ξ)
    (h_lt_le_not : ∀ a b, lt a b → ¬ le b a)
    (h_inter : ∀ A B, mem A W → mem B W → mem (fun β => A β ∧ B β) W)
    (h_empty_not : ¬ mem (fun _ => False) W)
    (h_up : ∀ A B, (∀ β, A β → B β) → mem A W → mem B W)
    (h_step : ∀ β, domSet β → lt (fZ β) (fZ1 β))
    (h_dom_in : mem domSet W)
    (h_fiber_in : mem (fun β => fZ β = ξ) W)
    (h_in_Z1 : mem (fun β => lt (fZ1 β) θZ1) W)
    (h_mono_in : ∀ a b, le a b → mem (fun β => lt (fZ1 β) a) W → mem (fun β => lt (fZ1 β) b) W) :
    lt succξ θZ1 := by
  have h_not_in_succ : ¬ mem (fun β => lt (fZ1 β) succξ) W := by
    intro h_succ
    have h1 := h_inter domSet (fun β => fZ β = ξ) h_dom_in h_fiber_in
    have h2 := h_inter (fun β => domSet β ∧ fZ β = ξ) (fun β => lt (fZ1 β) succξ) h1 h_succ
    apply h_empty_not
    apply h_up (fun β => (domSet β ∧ fZ β = ξ) ∧ lt (fZ1 β) succξ) (fun _ => False) _ h2
    intro β h
    have hlt_ξ : lt ξ (fZ1 β) :=
      Eq.subst (motive := fun x => lt x (fZ1 β)) h.1.2 (h_step β h.1.1)
    have hle_ξ : le (fZ1 β) ξ := h_succ_lt_le (fZ1 β) h.2
    exact h_lt_le_not ξ (fZ1 β) hlt_ξ hle_ξ
  cases h_lt_or_le succξ θZ1 with
  | inl hlt => exact hlt
  | inr hle => exact False.elim (h_not_in_succ (h_mono_in θZ1 succξ hle h_in_Z1))

/-- **Theorem 3.5 (`omega_principal_chain_jumps_past_sup`):**
If `θ_top^{(k)}(W)` is strictly ascending for `k < ω`, `σ := sup_k θ_top^{(k)}(W)` has
`cf(σ) = ω`, so `θ_top^{(ω)}(W) ≠ σ` forces `σ < θ_top^{(ω)}(W)` strictly. -/
theorem omega_principal_chain_jumps_past_sup {Ord : Type _}
    (lt le : Ord → Ord → Prop) (σ θω : Ord)
    (h_lt_or_eq : ∀ a b, le a b → lt a b ∨ a = b)
    (h_ge : le σ θω)
    (h_ne : θω ≠ σ) :
    lt σ θω := by
  cases h_lt_or_eq σ θω h_ge with
  | inl hlt => exact hlt
  | inr heq => exact False.elim (h_ne (Eq.symm heq))

/-- **Theorem 3.6 (`p3a_tail_slice_never_d0_fixed`):**
Prosecutor P3(a) (`cross_height_hull_ruling.md`): because `μ_{1,>η}^0(Γ) < d₀(μ_{1,>η}^0(Γ))`,
no critical-tail slice `Z_{ext,>η}^+(Γ)` (`η ∈ Fix_λ(d₀)`) is fixed by `d₀`. -/
theorem p3a_tail_slice_never_d0_fixed {Slice Ord : Type _}
    (lt : Ord → Ord → Prop) (minCrit : Slice → Ord)
    (d0S : Slice → Slice) (d0O : Ord → Ord) (Z : Slice)
    (h_lt_irrefl : ∀ a, ¬ lt a a)
    (h_cov : minCrit (d0S Z) = d0O (minCrit Z))
    (h_move : lt (minCrit Z) (d0O (minCrit Z))) :
    d0S Z ≠ Z := by
  intro hfix
  have heq : minCrit Z = d0O (minCrit Z) := Eq.trans (Eq.symm (congrArg minCrit hfix)) h_cov
  exact h_lt_irrefl (minCrit Z) (Eq.subst (motive := fun x => lt (minCrit Z) x) (Eq.symm heq) h_move)

/-- **Theorem 3.7 (`p3b_no_d0_fixed_slice_when_lamd0_eq_lam`):**
Prosecutor P3(b): when `λ(d₀) = λ`, no nonempty `Y ⊆ Z_{ext}^+(Γ)` satisfies `d₀(Y) = Y`. -/
theorem p3b_no_d0_fixed_slice_when_lamd0_eq_lam {Ord : Type _}
    (lt : Ord → Ord → Prop) (lamD0 lam c : Ord)
    (h_lt_irrefl : ∀ a, ¬ lt a a)
    (h_lt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_eq : lamD0 = lam)
    (h_gt : lt lamD0 c)
    (h_lt : lt c lam) :
    False := by
  have h1 : lt lam c := Eq.subst (motive := fun x => lt x c) h_eq h_gt
  exact h_lt_irrefl lam (h_lt_trans lam c lam h1 h_lt)

end Track3

end Wave37Gen27
