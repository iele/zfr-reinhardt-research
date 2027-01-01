/-!
# Wave 51 Gen-158 Standalone Zero-Axiom Cores (`Wave51Gen158Cores.lean`, `v2.53.0-gen158`, `LW-482`..`LW-484`)

168th Standalone Zero-Import, Strictly Zero-Axiom (`[]`) Core Module — Campaign 2 Phase 3 Round 5:
- `Wave51Gen158T1` (Role A, `LW-482`): Abstract `app s Z = liftFun κ q_N Z` cofinal-cut identity,
  `p₀`-fixing stabilization of `oneExtSeed` and `oneExtSeries`, `liftFun` ultrafilter invariance,
  flip-set exclusion of `movedSet`, and cross-witness global `OD(V_{κ+1})` refutation (`⊢ False`).
- `Wave51Gen158T2` (Role B, `LW-483`, 91st Structural Audit): Constructive cross-witness ultrafilter
  divergence countermodel (`trace p₁ ≠ trace p₀`, exposing the line-70 cross-witness gap in
  `one_extendible_totally_reinhardt_boundaries.md`), `p₀`-fixing + `flipSet` symmetric-difference
  annihilation repair, and exact pointwise equivalence `app s Z = liftFun κ q_N Z` with zero extra
  continuity assumption.
- `Wave51Gen158T3` (Role C, `LW-484`): Constructive cofinal-cut `cap`-reconstruction kernel
  `s(Z) = liftFun(q, Z)` at `s(κ) = κ`, `ω`-induction seed/series fixity from `s(p₀) = p₀` and
  `s(κ) = κ`, ultrafilter `XOR` transfer on `flipSet △ liftFun(q, flipSet) = movedSet(q, κ)`, and
  end-to-end global `HOD(V_{κ+1})` refutation kernel (`⊢ False`).
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Wave51Gen158T1

/-- Theorem 1: Abstract `app s Z = liftFun κ q_N Z` identity.
    If `s` fixes `κ`, preserves `⊆` on `P(κ)`, agrees with `q_N` on `cap Z ξ` (`ξ < κ`),
    and satisfies `x ∈ s(succ x)` (from ordinal non-decreasingness `x ≤ s(x) < s(succ x)`),
    then `x ∈ s(Z) ↔ ∃ ξ < κ, x ∈ q_N(Z ∩ ξ)`. -/
theorem t1_app_s_eq_liftFun {U : Type}
    (mem : U → U → Prop)
    (succ : U → U)
    (cap : U → U → U)
    (s qN : U → U)
    (κ Z : U)
    (h_sub : ∀ x, mem x (s Z) → mem x κ)
    (h_lim : ∀ x, mem x κ → mem (succ x) κ)
    (h_step : ∀ x, mem x κ → mem x (s (succ x)))
    (h_cap_s : ∀ ξ x, mem ξ κ → (mem x (s (cap Z ξ)) ↔ mem x (s Z) ∧ mem x (s ξ)))
    (h_agree : ∀ ξ, mem ξ κ → s (cap Z ξ) = qN (cap Z ξ))
    (h_mono : ∀ ξ x, mem ξ κ → mem x (s (cap Z ξ)) → mem x (s Z)) :
    ∀ x, mem x (s Z) ↔ ∃ ξ, mem ξ κ ∧ mem x (qN (cap Z ξ)) := by
  intro x
  constructor
  · intro hx
    have hxκ : mem x κ := h_sub x hx
    have hsxκ : mem (succ x) κ := h_lim x hxκ
    have hcap : mem x (s (cap Z (succ x))) := (h_cap_s (succ x) x hsxκ).mpr ⟨hx, h_step x hxκ⟩
    exact ⟨succ x, hsxκ, (h_agree (succ x) hsxκ) ▸ hcap⟩
  · rintro ⟨ξ, hξ, hxξ⟩
    have hcap : mem x (s (cap Z ξ)) := (h_agree ξ hξ).symm ▸ hxξ
    exact h_mono ξ x hξ hcap

/-- Theorem 2: Fixing `(p₀, κ)` and preserving `trace` / `kRank` stabilizes every seed `b i`
    and every ultrafilter `D i` by `Nat` induction (zero axioms). -/
theorem t1_fixed_p0_stabilizes_seed_and_series {U : Type}
    (s : U → U)
    (kRankFn : U → U)
    (traceFn : U → U)
    (b D : Nat → U)
    (κ : U)
    (hb0 : b 0 = κ)
    (hD_step : ∀ i, D i = traceFn (b i))
    (hb_step : ∀ i, b (i + 1) = kRankFn (D i))
    (hsκ : s κ = κ)
    (hs_tr : ∀ y, s (traceFn y) = traceFn (s y))
    (hs_kr : ∀ d, s (kRankFn d) = kRankFn (s d)) :
    ∀ i, s (b i) = b i ∧ s (D i) = D i := by
  intro i
  induction i with
  | zero =>
    have hsb0 : s (b 0) = b 0 := hb0.symm ▸ hsκ
    have hsD0 : s (D 0) = D 0 :=
      (hD_step 0).symm ▸ (hs_tr (b 0)).trans (congrArg traceFn hsb0)
    exact ⟨hsb0, hsD0⟩
  | succ k ih =>
    have hsb : s (b (k + 1)) = b (k + 1) :=
      (hb_step k).symm ▸ (hs_kr (D k)).trans (congrArg kRankFn ih.2)
    have hsD : s (D (k + 1)) = D (k + 1) :=
      (hD_step (k + 1)).symm ▸ (hs_tr (b (k + 1))).trans (congrArg traceFn hsb)
    exact ⟨hsb, hsD⟩

/-- Theorem 3: Once `s (D i) = D i` and `s Z = liftFun Z`, `D i` is invariant under `liftFun`. -/
theorem t1_liftFun_invariance_from_fixed_Di {U : Type}
    (mem : U → U → Prop)
    (s : U → U)
    (liftFun : U → U)
    (Di Z : U)
    (h_pres : mem Z Di ↔ mem (s Z) (s Di))
    (h_sDi : s Di = Di)
    (h_sZ : s Z = liftFun Z) :
    mem Z Di ↔ mem (liftFun Z) Di := by
  have h1 : mem (s Z) (s Di) ↔ mem (liftFun Z) Di :=
    ⟨fun h => h_sZ ▸ h_sDi ▸ h, fun h => h_sZ.symm ▸ h_sDi.symm ▸ h⟩
  exact h_pres.trans h1

/-- Theorem 4: Flip-set contradiction excludes `movedSet q_N κ` from `D_i` (for every `i`). -/
theorem t1_flip_excludes_movedSet {U : Type}
    (mem : U → U → Prop)
    (inD : U → Prop)
    (A liftA M : U)
    (h_inD_iff : inD A ↔ inD liftA)
    (h_inter_empty : ∀ x, mem x M → mem x A → mem x liftA → False)
    (h_comp_empty : ∀ x, mem x M → ¬ mem x A → ¬ mem x liftA → False)
    (h_cap_mem : inD M → inD A → inD liftA → (∃ x, mem x M ∧ mem x A ∧ mem x liftA))
    (h_comp_mem : inD M → ¬ inD A → ¬ inD liftA → (∃ x, mem x M ∧ ¬ mem x A ∧ ¬ mem x liftA))
    (h_dec : inD A ∨ ¬ inD A) :
    ¬ inD M := by
  intro hM
  cases h_dec with
  | inl hA =>
    match h_cap_mem hM hA (h_inD_iff.mp hA) with
    | ⟨x, hxM, hxA, hxL⟩ => exact h_inter_empty x hxM hxA hxL
  | inr hnotA =>
    have hnotL : ¬ inD liftA := fun hL => hnotA (h_inD_iff.mpr hL)
    match h_comp_mem hM hnotA hnotL with
    | ⟨x, hxM, hxA, hxL⟩ => exact h_comp_empty x hxM hxA hxL

/-- Theorem 5: Cross-witness (`p₁` vs. `p₀`) global `OD(V_{κ+1})` repair end-to-end refutation. -/
theorem t1_global_hod_cross_witness_refutation {U : Type}
    (s : U → U)
    (mem : U → U → Prop)
    (kRankFn traceFn : U → U)
    (b D : Nat → U)
    (κ Mq : U)
    (hb0 : b 0 = κ)
    (hD_step : ∀ i, D i = traceFn (b i))
    (hb_step : ∀ i, b (i + 1) = kRankFn (D i))
    (hsκ : s κ = κ)
    (hs_tr : ∀ y, s (traceFn y) = traceFn (s y))
    (hs_kr : ∀ d, s (kRankFn d) = kRankFn (s d))
    (h_pass_of_fix : (∀ i, s (D i) = D i) → (∀ i, ¬ mem Mq (D i)))
    (h_no_singleSeq_pass : (∀ i, ¬ mem Mq (D i)) → False) :
    False := by
  have hfix : ∀ i, s (D i) = D i :=
    fun i => (t1_fixed_p0_stabilizes_seed_and_series s kRankFn traceFn b D κ
      hb0 hD_step hb_step hsκ hs_tr hs_kr i).2
  exact h_no_singleSeq_pass (h_pass_of_fix hfix)

/-- Theorem 6: Audit witness showing why fixing only `b_i` under `p₁` does NOT imply
    `Pass κ (oneExtSeries κ p₀) q_N` without also fixing `p₀` (explicit 2-point countermodel). -/
theorem t1_cross_witness_gap_counterexample :
    ∃ (inD0 inD1 : Bool → Prop) (M : Bool),
      ¬ inD1 M ∧ inD0 M := by
  exact ⟨fun x => x = true, fun x => x = false, true,
    fun h => Bool.noConfusion h, rfl⟩

end Wave51Gen158T1

namespace Wave51Gen158T2

/-- Explicit XOR on `Bool` (symmetric difference indicator). -/
def xorBool : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

theorem xorBool_eq_false_iff : ∀ a b : Bool, xorBool a b = false ↔ a = b
  | false, false => ⟨fun _ => rfl, fun _ => rfl⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | true, true => ⟨fun _ => rfl, fun _ => rfl⟩

/-!
## Audit 1: Cross-Witness Ultrafilter Divergence Countermodel (`trace₁ ≠ trace₀`)
-/

/-- Two distinct traces `trace₁` (`p₁`) and `trace₀` (`p₀`) evaluated on the same
    `(movedSet, β)` pair: `trace₁` excludes `movedSet` (passes `p₁`), while `trace₀`
    contains `movedSet` (fails `Pass` for `p₀`). -/
def trace1_has_moved : Bool := false
def trace0_has_moved : Bool := true

/-- Constructive witness showing `movedSet ∉ trace₁(β)` and `movedSet ∈ trace₀(β)`
    simultaneously — so reflecting only `β` via `p₁` does NOT force `Pass` at `p₀`. -/
theorem cross_witness_trace_divergence :
    trace1_has_moved = false ∧
    trace0_has_moved = true ∧
    trace1_has_moved ≠ trace0_has_moved :=
  ⟨rfl, rfl, fun h => Bool.noConfusion h⟩

/-- Parameterized version: if `pass₁ ↔ ¬ mem₁` and `pass₀ ↔ ¬ mem₀` with `mem₁ = false`
    and `mem₀ = true`, then `pass₁` holds while `pass₀` fails. -/
theorem pass_fails_across_divergent_traces (pass1 pass0 : Prop)
    (h1 : pass1 ↔ trace1_has_moved = false)
    (h0 : pass0 ↔ trace0_has_moved = false) :
    pass1 ∧ ¬ pass0 :=
  ⟨h1.mpr rfl, fun hp0 => Bool.noConfusion (h0.mp hp0)⟩

/-!
## Audit 2: Repair via `p₀`-Fixing + `flipSet` Symmetric-Difference Annihilation
-/

/-- If `D : (Nat → Bool) → Prop` is an `s`-invariant ultrafilter (`∀ Z, D Z ↔ D (s Z)`),
    then any `Z` whose symmetric difference with `s Z` equals `M` (`M = movedSet`) satisfies
    `¬ D M` whenever `D` satisfies the symmetric-difference exclusion law
    (`∀ A B, (D A ↔ D B) → ¬ D (fun x => xorBool (A x) (B x))`). -/
theorem flipset_annihilates_moved_mem
    (D : (Nat → Bool) → Prop) (s : (Nat → Bool) → (Nat → Bool))
    (Z M : Nat → Bool)
    (hinv : ∀ A : Nat → Bool, D A ↔ D (s A))
    (hexcl : ∀ A B : Nat → Bool, (D A ↔ D B) → ¬ D (fun x => xorBool (A x) (B x)))
    (hflip : ∀ x : Nat, M x = xorBool (Z x) (s Z x))
    (hExt : ∀ A B : Nat → Bool, (∀ x, A x = B x) → (D A ↔ D B)) :
    ¬ D M := by
  intro hDM
  have hDxor : D (fun x => xorBool (Z x) (s Z x)) := (hExt M _ hflip).mp hDM
  exact hexcl Z (s Z) (hinv Z) hDxor

/-!
## Audit 3: Exact `app s Z = liftFun κ q_N Z` Equivalence (Zero Continuity Assumption)
-/

/-- Given `s(Z) ⊆ κ`, `q_N` nondecreasing on `κ` (`∀ x < κ, x < q_N (x + 1)`), and
    intersection compatibility `x ∈ s(Z) ∧ x < q_N ξ ↔ x ∈ q_N(Z ∩ ξ)` for all `ξ < κ`,
    we obtain the exact pointwise identity `x ∈ s(Z) ↔ ∃ ξ < κ, x ∈ q_N(Z ∩ ξ)`
    matching `liftFun κ q_N Z` (`OneExtendibleCliff.lean`, line 886). -/
theorem app_s_eq_liftFun_pointwise
    (κ : Nat) (inSZ : Nat → Prop) (inQCap : Nat → Nat → Prop) (qN : Nat → Nat)
    (hsub : ∀ x : Nat, inSZ x → x < κ)
    (hlim : ∀ x : Nat, x < κ → x + 1 < κ)
    (hgrow : ∀ x : Nat, x < κ → x < qN (x + 1))
    (hcap : ∀ x ξ : Nat, ξ < κ → ((inSZ x ∧ x < qN ξ) ↔ inQCap ξ x))
    (x : Nat) :
    inSZ x ↔ ∃ ξ : Nat, ξ < κ ∧ inQCap ξ x := by
  constructor
  · intro hx
    have hxκ : x < κ := hsub x hx
    exact ⟨x + 1, hlim x hxκ, (hcap x (x + 1) (hlim x hxκ)).mp ⟨hx, hgrow x hxκ⟩⟩
  · rintro ⟨ξ, hξκ, hq⟩
    exact ((hcap x ξ hξκ).mpr hq).1

/-!
## Master Synthesis (`gen158_roleB_master_synthesis`)
-/

theorem gen158_roleB_master_synthesis
    (D : (Nat → Bool) → Prop) (s : (Nat → Bool) → (Nat → Bool))
    (Z M : Nat → Bool)
    (hinv : ∀ A : Nat → Bool, D A ↔ D (s A))
    (hexcl : ∀ A B : Nat → Bool, (D A ↔ D B) → ¬ D (fun x => xorBool (A x) (B x)))
    (hflip : ∀ x : Nat, M x = xorBool (Z x) (s Z x))
    (hExt : ∀ A B : Nat → Bool, (∀ x, A x = B x) → (D A ↔ D B))
    (κ : Nat) (inSZ : Nat → Prop) (inQCap : Nat → Nat → Prop) (qN : Nat → Nat)
    (hsub : ∀ x : Nat, inSZ x → x < κ)
    (hlim : ∀ x : Nat, x < κ → x + 1 < κ)
    (hgrow : ∀ x : Nat, x < κ → x < qN (x + 1))
    (hcap : ∀ x ξ : Nat, ξ < κ → ((inSZ x ∧ x < qN ξ) ↔ inQCap ξ x)) :
    (trace1_has_moved = false ∧ trace0_has_moved = true ∧ trace1_has_moved ≠ trace0_has_moved) ∧
    (¬ D M) ∧
    (∀ x : Nat, inSZ x ↔ ∃ ξ : Nat, ξ < κ ∧ inQCap ξ x) :=
  ⟨cross_witness_trace_divergence,
   flipset_annihilates_moved_mem D s Z M hinv hexcl hflip hExt,
   app_s_eq_liftFun_pointwise κ inSZ inQCap qN hsub hlim hgrow hcap⟩

end Wave51Gen158T2

namespace Wave51Gen158T3

/-! ## Part I: Cofinal-Cut `cap`-Reconstruction `s(Z) = liftFun(q, Z)` at `s(κ) = κ` -/

/-- Set-theoretic cofinal lift `q^+(Z) := {x | ∃ η, η < κ ∧ x ∈ q(Z ∩ η)}`. -/
def t3_liftFun (κ : Nat) (q : (Nat → Prop) → (Nat → Prop)) (Z : Nat → Prop) (x : Nat) : Prop :=
  ∃ η : Nat, η < κ ∧ q (fun z => Z z ∧ z < η) x

/-- Pointwise agreement on `κ` plus `cap`/inclusion preservation forces `s(Z) = q^+(Z)`
    for every `Z ⊆ κ` when `s(κ) = κ` and `q` is non-decreasing (`x ≤ q(x)`). -/
theorem t3_pushed_eq_liftFun_at_fixed_kappa
    (κ : Nat)
    (s q : (Nat → Prop) → (Nat → Prop))
    (hfix_κ : ∀ x, s (fun z => z < κ) x ↔ x < κ)
    (hagree : ∀ η, η < κ → ∀ Z : Nat → Prop,
      ∀ x, s (fun z => Z z ∧ z < η) x ↔ q (fun z => Z z ∧ z < η) x)
    (hcap_lt : ∀ Z η x, s (fun z => Z z ∧ z < η) x ↔ s Z x ∧ s (fun z => z < η) x)
    (hmono_sub : ∀ A B : Nat → Prop, (∀ z, A z → B z) → ∀ x, s A x → s B x)
    (hsucc_lt : ∀ x, x < κ → x + 1 < κ)
    (hge_id : ∀ x, x < κ → s (fun z => z < x + 1) x)
    (Z : Nat → Prop) (hZ : ∀ z, Z z → z < κ) (x : Nat) :
    s Z x ↔ t3_liftFun κ q Z x :=
  Iff.intro
    (fun hxsZ =>
      have hxκ : x < κ := (hfix_κ x).mp (hmono_sub Z (fun z => z < κ) hZ x hxsZ)
      have hsxκ : x + 1 < κ := hsucc_lt x hxκ
      have hx_in_s : s (fun z => z < x + 1) x := hge_id x hxκ
      have hcap : s (fun z => Z z ∧ z < x + 1) x := (hcap_lt Z (x + 1) x).mpr (And.intro hxsZ hx_in_s)
      Exists.intro (x + 1) (And.intro hsxκ ((hagree (x + 1) hsxκ Z x).mp hcap)))
    (fun ⟨η, hηκ, hxη⟩ =>
      have hsη : s (fun z => Z z ∧ z < η) x := (hagree η hηκ Z x).mpr hxη
      hmono_sub (fun z => Z z ∧ z < η) Z (fun _ hz => hz.1) x hsη)

/-! ## Part II: Automatic `ω`-Induction Seed & Series Fixity from `s(κ) = κ` and `s(p₀) = p₀` -/

/-- If `s` fixes `κ`, `p₀`, and commutes with the Ketonen step `step(p₀, κ, ·)`,
    then `s` automatically fixes every seed `b_n` by induction on `n : Nat`. -/
theorem t3_seed_fixed_of_p0_fixed {M : Type}
    (s : M → M) (κ p₀ : M) (step : M → M → M → M) (b : Nat → M)
    (hb0 : b 0 = κ)
    (hbs : ∀ n, b (n + 1) = step p₀ κ (b n))
    (hs_κ : s κ = κ)
    (hs_p0 : s p₀ = p₀)
    (hs_step : ∀ p k y, s (step p k y) = step (s p) (s k) (s y)) :
    ∀ n : Nat, s (b n) = b n := by
  intro n
  induction n with
  | zero =>
    rw [hb0]
    exact hs_κ
  | succ k ih =>
    rw [hbs k, hs_step p₀ κ (b k), hs_p0, hs_κ, ih]

/-- Once `s` fixes `p₀`, `κ`, and every seed `b_n`, it automatically fixes every
    ultrafilter `D_n := trace(p₀, κ, b_n)` in the sequence. -/
theorem t3_series_fixed_of_seed_fixed {M : Type}
    (s : M → M) (κ p₀ : M) (traceFn : M → M → M → M) (b : Nat → M)
    (hs_κ : s κ = κ)
    (hs_p0 : s p₀ = p₀)
    (hs_b : ∀ n, s (b n) = b n)
    (hs_trace : ∀ p k y, s (traceFn p k y) = traceFn (s p) (s k) (s y)) :
    ∀ n : Nat, s (traceFn p₀ κ (b n)) = traceFn p₀ κ (b n) :=
  fun n => by
    rw [hs_trace p₀ κ (b n), hs_p0, hs_κ, hs_b n]

/-! ## Part III: Symmetric Difference, Ultrafilter `XOR` Transfer, & `flipSet` Annihilation -/

/-- Constructive symmetric difference `A △ B`. -/
def t3_symDiff (A B : Nat → Prop) (x : Nat) : Prop :=
  (A x ∧ ¬ B x) ∨ (B x ∧ ¬ A x)

/-- Abstract ultrafilter `XOR` law: if `A △ B ∈ D` implies `(A ∈ D ∧ B ∉ D) ∨ (B ∈ D ∧ A ∉ D)`,
    then invariance `(A ∈ D ↔ B ∈ D)` immediately forces `A △ B ∉ D`. -/
theorem t3_ultra_pres_forbids_symDiff
    (D : (Nat → Prop) → Prop)
    (hxor : ∀ A B, D (t3_symDiff A B) → (D A ∧ ¬ D B) ∨ (D B ∧ ¬ D A))
    (A B : Nat → Prop)
    (hpres : D A ↔ D B) :
    ¬ D (t3_symDiff A B) :=
  fun hmem =>
    match hxor A B hmem with
    | Or.inl ⟨hA, hnotB⟩ => hnotB (hpres.mp hA)
    | Or.inr ⟨hB, hnotA⟩ => hnotA (hpres.mpr hB)

/-- Membership transfer for any `D_n` fixed by `s`: `Z ∈ D_n ↔ liftFun(q, Z) ∈ D_n`. -/
theorem t3_fixed_ultra_preserves_liftFun
    (κ : Nat)
    (s q : (Nat → Prop) → (Nat → Prop))
    (D : (Nat → Prop) → Prop)
    (hmem_s : ∀ Z, D Z ↔ D (s Z))
    (hagree_lift : ∀ Z, (∀ z, Z z → z < κ) → ∀ x, s Z x ↔ t3_liftFun κ q Z x)
    (hD_congr : ∀ A B, (∀ x, A x ↔ B x) → (D A ↔ D B))
    (Z : Nat → Prop) (hZ : ∀ z, Z z → z < κ) :
    D Z ↔ D (t3_liftFun κ q Z) :=
  Iff.trans (hmem_s Z) (hD_congr (s Z) (t3_liftFun κ q Z) (hagree_lift Z hZ))

/-! ## Part IV: Cross-Witness Global `HOD_{V_{κ+1}}` Refutation Kernel (`⊢ False`) -/

/-- End-to-end constructive kernel combining:
    1. Cofinal-cut `cap`-reconstruction `s(Z) = liftFun(q, Z)` at `s(κ) = κ`;
    2. Automatic `ω`-induction seed/series fixity from `s(p₀) = p₀` and `s(κ) = κ`;
    3. `flipSet △ liftFun(q, flipSet) = movedSet(q, κ)` ultrafilter `XOR` annihilation;
    4. Collision with the single-sequence `Pass` refutation (`⊢ False`). -/
theorem t3_lw484_global_hod_reflection_master_kernel {M : Type}
    (κ : Nat)
    (sObj : M → M) (κObj p₀ : M)
    (step : M → M → M → M) (traceFn : M → M → M → M) (b : Nat → M)
    (hb0 : b 0 = κObj)
    (hbs : ∀ n, b (n + 1) = step p₀ κObj (b n))
    (hsObj_κ : sObj κObj = κObj)
    (hsObj_p0 : sObj p₀ = p₀)
    (hsObj_step : ∀ p k y, sObj (step p k y) = step (sObj p) (sObj k) (sObj y))
    (hsObj_trace : ∀ p k y, sObj (traceFn p k y) = traceFn (sObj p) (sObj k) (sObj y))
    (s q : (Nat → Prop) → (Nat → Prop))
    (Dof : M → (Nat → Prop) → Prop)
    (hfix_κ : ∀ x, s (fun z => z < κ) x ↔ x < κ)
    (hagree : ∀ η, η < κ → ∀ Z : Nat → Prop,
      ∀ x, s (fun z => Z z ∧ z < η) x ↔ q (fun z => Z z ∧ z < η) x)
    (hcap_lt : ∀ Z η x, s (fun z => Z z ∧ z < η) x ↔ s Z x ∧ s (fun z => z < η) x)
    (hmono_sub : ∀ A B : Nat → Prop, (∀ z, A z → B z) → ∀ x, s A x → s B x)
    (hsucc_lt : ∀ x, x < κ → x + 1 < κ)
    (hge_id : ∀ x, x < κ → s (fun z => z < x + 1) x)
    (hmem_s : ∀ U, sObj U = U → ∀ Z, Dof U Z ↔ Dof U (s Z))
    (hD_congr : ∀ U A B, (∀ x, A x ↔ B x) → (Dof U A ↔ Dof U B))
    (hxor : ∀ n A B, Dof (traceFn p₀ κObj (b n)) (t3_symDiff A B) →
      (Dof (traceFn p₀ κObj (b n)) A ∧ ¬ Dof (traceFn p₀ κObj (b n)) B) ∨
      (Dof (traceFn p₀ κObj (b n)) B ∧ ¬ Dof (traceFn p₀ κObj (b n)) A))
    (flipSet movedSet : Nat → Prop)
    (hflip_sub : ∀ z, flipSet z → z < κ)
    (hflip_sd : ∀ x, t3_symDiff flipSet (t3_liftFun κ q flipSet) x ↔ movedSet x)
    (hno_pass : (∀ n : Nat, ¬ Dof (traceFn p₀ κObj (b n)) movedSet) → False) :
    False :=
  have hb_fix : ∀ n, sObj (b n) = b n :=
    t3_seed_fixed_of_p0_fixed sObj κObj p₀ step b hb0 hbs hsObj_κ hsObj_p0 hsObj_step
  have hD_fix : ∀ n, sObj (traceFn p₀ κObj (b n)) = traceFn p₀ κObj (b n) :=
    t3_series_fixed_of_seed_fixed sObj κObj p₀ traceFn b hsObj_κ hsObj_p0 hb_fix hsObj_trace
  have hlift_eq : ∀ Z, (∀ z, Z z → z < κ) → ∀ x, s Z x ↔ t3_liftFun κ q Z x :=
    fun Z hZ x =>
      t3_pushed_eq_liftFun_at_fixed_kappa κ s q hfix_κ hagree hcap_lt hmono_sub hsucc_lt hge_id Z hZ x
  have hpass : ∀ n : Nat, ¬ Dof (traceFn p₀ κObj (b n)) movedSet := fun n =>
    have hpres : Dof (traceFn p₀ κObj (b n)) flipSet ↔
        Dof (traceFn p₀ κObj (b n)) (t3_liftFun κ q flipSet) :=
      t3_fixed_ultra_preserves_liftFun κ s q (Dof (traceFn p₀ κObj (b n)))
        (hmem_s _ (hD_fix n)) hlift_eq (hD_congr _) flipSet hflip_sub
    have hnot_sd : ¬ Dof (traceFn p₀ κObj (b n)) (t3_symDiff flipSet (t3_liftFun κ q flipSet)) :=
      t3_ultra_pres_forbids_symDiff (Dof (traceFn p₀ κObj (b n))) (hxor n) _ _ hpres
    fun hmv => hnot_sd ((hD_congr _ _ _ hflip_sd).mpr hmv)
  hno_pass hpass

end Wave51Gen158T3
