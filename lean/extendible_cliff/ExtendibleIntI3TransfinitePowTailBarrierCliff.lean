import ExtendibleIntI3IterPowTailBarrierCliff

/-!
# Wave 87 Gen-197 (`LW-599` / Historic `LW-600`, Track XXV):
# Master Pure-`ZF` Pointwise-Fixed Domain Barrier & Transfinite
# `P(⋃_{n ∈ ω} P^n((κ, δ))) → γ` Cliff — ZERO `AC`, ZERO `r₀`-Fixedness!

Built directly on `ExtendibleIntI3IterPowTailBarrierCliff` (Wave 86 Gen-196)
over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless `ZF`
(**zero `AC`, zero `DC`, zero `WO`, zero `r₀`-fixedness on `f`, zero toy wrapper structures**).

## Definitions
- `omegaIterPow (X : V) : V := un (repl (omega V) (app (omegaRec X pow)))` —
  the transfinite `ω`-iterated powerset `⋃_{n ∈ ω} P^n(X)`.
- `ordPlusOmega (α : V) : V := un (repl (omega V) (app (omegaRec α succ)))` —
  the pure-`ZF` ordinal sum `α + ω = ⋃_{n ∈ ω} succ^n(α)`.

## Main Theorems
1. **`pow_of_pointwise_fixed_is_pointwise_fixed`**,
   **`pointwise_fixed_domain_maps_into_gamma_bounded`**, and
   **`no_cofinal_or_surjective_map_from_pointwise_fixed_domain_to_gamma`** (Theorem 1):
   Master Pure-`ZF` Pointwise-Fixed Domain Barrier. For **ANY** set `A ∈ vRank H` with
   `app r₀ A = A` and `∀ x, x ∈ A → app r₀ x = x`, and **ANY** function `f ∈ vRank H` with
   `IsFun f A γ` (zero `r₀`-fixedness assumption on `f`):
   - `pow A` is in `vRank H`, fixed by `r₀`, and pointwise fixed by `r₀`;
   - `f` is strictly bounded below `γ`;
   - `f` cannot be cofinal in `γ` (`⊢ False`);
   - `f` cannot be surjective onto `γ` (`⊢ False`).
2. **`extendible_intI3_omega_iterPow_tail_and_pow_pointwise_fixed`** (Theorem 2):
   Under `ordPlusOmega (ketonenSup κ) ∈ H`, for every ordinal `δ` with `κ ∈ δ ∧ δ ∈ γ`:
   - (a) `omegaIterPow (tailInterval κ δ) ∈ vRank H`;
   - (b) `app r₀ (omegaIterPow (tailInterval κ δ)) = omegaIterPow (tailInterval κ δ)` and
         `∀ x, x ∈ omegaIterPow (tailInterval κ δ) → app r₀ x = x`;
   - (c) `pow (omegaIterPow (tailInterval κ δ)) ∈ vRank H`,
         `app r₀ (pow (omegaIterPow (tailInterval κ δ))) = pow (omegaIterPow (tailInterval κ δ))`,
         and `∀ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) → app r₀ X = X`.
3. **`no_cofinal_or_surjective_map_from_pow_omega_iterPow_tail_to_gamma`** and
   **`extendible_intI3_forces_transfinite_iterPow_barrier`** (Theorem 3, `⊢ False`):
   Unconditionally from `ChoicelessExtendible κ + IsIntElem (vRank κ) q` in pure `ZF`
   (by instantiating `β := ordPlusOmega (ketonenSup κ)`), for every `δ ∈ (κ, γ)` and every
   `f ∈ vRank H` with `IsFun f (pow (omegaIterPow (tailInterval κ δ))) γ`:
   `f` is strictly bounded below `γ`, cannot be cofinal in `γ`, and cannot be surjective onto `γ`.
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section ExtendibleIntI3TransfinitePowTailBarrierCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Pure-`ZF` Transfinite Definitions `omegaIterPow` and `ordPlusOmega` -/

/-- The transfinite `ω`-iterated powerset `⋃_{n ∈ ω} P^n(X)` in pure `ZF`. -/
def omegaIterPow (X : V) : V :=
  un (repl (omega V) (app (omegaRec X pow)))

/-- The pure-`ZF` transfinite ordinal sum `α + ω = ⋃_{n ∈ ω} succ^n(α)`. -/
def ordPlusOmega (α : V) : V :=
  un (repl (omega V) (app (omegaRec α succ)))

/-! ## Section 2: Local First-Order Elementarity & Rank-Closure Helpers -/

private theorem sat_ex_local {M : V} {α : Type} (φ : Formula (Option α)) (env : α → V) :
    (Formula.ex φ).sat M env ↔ ∃ x, x ∈ M ∧ φ.sat M (extendEnv env x) := by
  unfold Formula.ex
  simp only [Formula.sat]
  constructor
  · intro h
    exact Classical.byContradiction fun hno =>
      h fun x hx hsat => hno ⟨x, hx, hsat⟩
  · rintro ⟨x, hx, hsat⟩ hall
    exact hall x hx hsat

private def isEmptyFormula {α : Type} (ve : α) : Formula α :=
  .all (.neg (.mem none (some ve)))

private theorem isEmptyFormula_sat {M : V} (hM : TransSet M) {α : Type} (ve : α)
    (v : α → V) (he : v ve ∈ M) :
    (isEmptyFormula ve).sat M v ↔ v ve = ∅ := by
  simp only [isEmptyFormula, Formula.sat, extendEnv]
  constructor
  · intro h
    exact ext fun z => ⟨fun hz => (h z (hM _ he z hz) hz).elim, fun hz => (ZF.empty_ax z hz).elim⟩
  · intro heq z _ hz
    rw [heq] at hz
    exact ZF.empty_ax z hz

private def isSuccFormula {α : Type} (va vs : α) : Formula α :=
  .all (.and
    (.imp (.mem none (some vs)) (.or (.mem none (some va)) (.eq none (some va))))
    (.imp (.or (.mem none (some va)) (.eq none (some va))) (.mem none (some vs))))

private theorem isSuccFormula_sat {M : V} (hM : TransSet M) {α : Type} (va vs : α)
    (v : α → V) (ha : v va ∈ M) (hs : v vs ∈ M) :
    (isSuccFormula va vs).sat M v ↔ v vs = succ (v va) := by
  simp only [isSuccFormula, Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv]
  constructor
  · intro h
    exact ext fun z => by
      constructor
      · intro hz
        exact mem_succ.mpr ((h z (hM _ hs z hz)).1 hz)
      · intro hz
        have h' : z ∈ v va ∨ z = v va := mem_succ.mp hz
        have hzM : z ∈ M := by
          rcases h' with hza | rfl
          · exact hM _ ha z hza
          · exact ha
        exact (h z hzM).2 h'
  · intro heq z _
    rw [heq]
    exact ⟨fun hz => mem_succ.mp hz, fun hz => mem_succ.mpr hz⟩

private def isUpFormula {α : Type} (va vb vp : α) : Formula α :=
  .and (.mem va vp) (.and (.mem vb vp)
    (.all (.imp (.mem none (some vp)) (.or (.eq none (some va)) (.eq none (some vb))))))

private theorem isUpFormula_sat {M : V} (hM : TransSet M) {α : Type} (va vb vp : α)
    (v : α → V) (hp : v vp ∈ M) :
    (isUpFormula va vb vp).sat M v ↔ v vp = up (v va) (v vb) := by
  simp only [isUpFormula, Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv]
  constructor
  · rintro ⟨ha', hb', hsub⟩
    exact ext fun z =>
      ⟨fun hz => mem_up.mpr (hsub z (hM _ hp z hz) hz),
       fun hz => by rcases mem_up.mp hz with rfl | rfl; exact ha'; exact hb'⟩
  · intro heq
    rw [heq]
    exact ⟨mem_up.mpr (Or.inl rfl), mem_up.mpr (Or.inr rfl),
      fun z _ hz => mem_up.mp hz⟩

private def isOpFormula {α : Type} (va vb vp : α) : Formula α :=
  .and (.ex (.and (isUpFormula (some va) (some va) none) (.mem none (some vp))))
    (.and (.ex (.and (isUpFormula (some va) (some vb) none) (.mem none (some vp))))
      (.all (.imp (.mem none (some vp))
        (.or (isUpFormula (some va) (some va) none) (isUpFormula (some va) (some vb) none)))))

private theorem isOpFormula_sat {M : V} (hM : TransSet M) {α : Type} (va vb vp : α)
    (v : α → V) (hp : v vp ∈ M)
    (hu1 : up (v va) (v va) ∈ M) (hu2 : up (v va) (v vb) ∈ M) :
    (isOpFormula va vb vp).sat M v ↔ v vp = op (v va) (v vb) := by
  simp only [isOpFormula, Formula.sat]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨u1, hu1M, hu1eq, hu1mem⟩ := (sat_ex_local _ _).mp h1
    obtain ⟨u2, hu2M, hu2eq, hu2mem⟩ := (sat_ex_local _ _).mp h2
    have hu1e : u1 = up (v va) (v va) :=
      (isUpFormula_sat hM (some va) (some va) none (extendEnv v u1) hu1M).mp hu1eq
    have hu2e : u2 = up (v va) (v vb) :=
      (isUpFormula_sat hM (some va) (some vb) none (extendEnv v u2) hu2M).mp hu2eq
    exact ext fun z => by
      constructor
      · intro hz
        have hzM : z ∈ M := hM _ hp z hz
        have hzsat := h3 z hzM
        simp only [Formula.sat_imp, Formula.sat_or] at hzsat
        rcases hzsat hz with hza | hzb
        · have hze : z = up (v va) (v va) :=
            (isUpFormula_sat hM (some va) (some va) none (extendEnv v z) hzM).mp hza
          rw [hze]; exact mem_up.mpr (Or.inl rfl)
        · have hze : z = up (v va) (v vb) :=
            (isUpFormula_sat hM (some va) (some vb) none (extendEnv v z) hzM).mp hzb
          rw [hze]; exact mem_up.mpr (Or.inr rfl)
      · intro hz
        rcases mem_up.mp hz with rfl | rfl
        · exact hu1e ▸ hu1mem
        · exact hu2e ▸ hu2mem
  · intro heq
    refine ⟨(sat_ex_local _ _).mpr ⟨up (v va) (v va), hu1,
        (isUpFormula_sat hM (some va) (some va) none _ hu1).mpr rfl,
        by change up (v va) (v va) ∈ v vp; rw [heq]; exact mem_up.mpr (Or.inl rfl)⟩,
      (sat_ex_local _ _).mpr ⟨up (v va) (v vb), hu2,
        (isUpFormula_sat hM (some va) (some vb) none _ hu2).mpr rfl,
        by change up (v va) (v vb) ∈ v vp; rw [heq]; exact mem_up.mpr (Or.inr rfl)⟩,
      fun z hzM => ?_⟩
    simp only [Formula.sat_imp, Formula.sat_or]
    intro hz
    change z ∈ v vp at hz
    rw [heq] at hz
    rcases mem_up.mp hz with rfl | rfl
    · exact Or.inl ((isUpFormula_sat hM (some va) (some va) none (extendEnv v _) hzM).mpr rfl)
    · exact Or.inr ((isUpFormula_sat hM (some va) (some vb) none (extendEnv v _) hzM).mpr rfl)

private def isOpMemFormula {α : Type} (va vb ve : α) : Formula α :=
  .ex (.and (isOpFormula (some va) (some vb) none) (.mem none (some ve)))

private theorem isOpMemFormula_sat {M : V} (hM : TransSet M) {α : Type} (va vb ve : α)
    (v : α → V)
    (hu1 : up (v va) (v va) ∈ M) (hu2 : up (v va) (v vb) ∈ M) (hop : op (v va) (v vb) ∈ M) :
    (isOpMemFormula va vb ve).sat M v ↔ op (v va) (v vb) ∈ v ve := by
  unfold isOpMemFormula
  rw [sat_ex_local]
  constructor
  · rintro ⟨p, hpM, hpeq, hpmem⟩
    have hpe : p = op (v va) (v vb) :=
      (isOpFormula_sat hM (some va) (some vb) none (extendEnv v p) hpM hu1 hu2).mp hpeq
    change p ∈ v ve at hpmem
    rwa [← hpe]
  · intro hmem
    exact ⟨op (v va) (v vb), hop,
      (isOpFormula_sat hM (some va) (some vb) none (extendEnv v _) hop hu1 hu2).mpr rfl,
      hmem⟩

private theorem up_mem_vRank_limit {lam x y : V} (hlim : IsLimitOrd lam)
    (hx : x ∈ vRank lam) (hy : y ∈ vRank lam) :
    up x y ∈ vRank lam := by
  have oL : Ord lam := hlim.1
  obtain ⟨α, hα, hxα⟩ := (mem_vRank_iff oL).mp hx
  obtain ⟨β, hβ, hyβ⟩ := (mem_vRank_iff oL).mp hy
  have hαβ : ∃ δ, δ ∈ lam ∧ x ⊆ vRank δ ∧ y ⊆ vRank δ := by
    rcases (oL.mem hα).trichotomy (oL.mem hβ) with hlt | heq | hgt
    · exact ⟨β, hβ, fun z hz => vRank_mono_mem (oL.mem hβ) hlt z (hxα z hz), hyβ⟩
    · exact ⟨α, hα, hxα, heq ▸ hyβ⟩
    · exact ⟨α, hα, hxα, fun z hz => vRank_mono_mem (oL.mem hα) hgt z (hyβ z hz)⟩
  obtain ⟨δ, hδ, hxδ, hyδ⟩ := hαβ
  have hsδ : succ δ ∈ lam := hlim.2.2 δ hδ
  have hssδ : succ (succ δ) ∈ lam := hlim.2.2 (succ δ) hsδ
  refine (mem_vRank_iff oL).mpr ⟨succ (succ δ), hssδ, fun z hz => ?_⟩
  rcases mem_up.mp hz with rfl | rfl
  · exact (mem_vRank_succ_iff (oL.mem hsδ)).mpr (fun t ht =>
      vRank_mono_mem (oL.mem hsδ) (self_mem_succ δ) t (hxδ t ht))
  · exact (mem_vRank_succ_iff (oL.mem hsδ)).mpr (fun t ht =>
      vRank_mono_mem (oL.mem hsδ) (self_mem_succ δ) t (hyδ t ht))

private theorem op_mem_vRank_limit {lam x y : V} (hlim : IsLimitOrd lam)
    (hx : x ∈ vRank lam) (hy : y ∈ vRank lam) :
    op x y ∈ vRank lam :=
  up_mem_vRank_limit hlim (up_mem_vRank_limit hlim hx hx) (up_mem_vRank_limit hlim hx hy)

private theorem pow_mem_vRank_limit {lam x : V} (hlim : IsLimitOrd lam)
    (hx : x ∈ vRank lam) :
    pow x ∈ vRank lam := by
  have oL : Ord lam := hlim.1
  obtain ⟨α, hα, hxα⟩ := (mem_vRank_iff oL).mp hx
  have hsα : succ α ∈ lam := hlim.2.2 α hα
  have hssα : succ (succ α) ∈ lam := hlim.2.2 (succ α) hsα
  refine (mem_vRank_iff oL).mpr ⟨succ (succ α), hssα, fun z hz => ?_⟩
  exact (mem_vRank_succ_iff (oL.mem hsα)).mpr (fun t ht =>
    vRank_mono_mem (oL.mem hsα) (self_mem_succ α) t (hxα t (mem_pow.mp hz t ht)))

private theorem subset_mem_vRank_of_mem {lam x y : V} (oL : Ord lam)
    (hx : x ∈ vRank lam) (hsub : y ⊆ x) :
    y ∈ vRank lam := by
  obtain ⟨α, hα, hxα⟩ := (mem_vRank_iff oL).mp hx
  exact (mem_vRank_iff oL).mpr ⟨α, hα, fun z hz => hxα z (hsub z hz)⟩

private theorem isLimitOrd_of_closedRank {H : V} (cH : ClosedRank H) : IsLimitOrd H :=
  ⟨cH.ord, cH.ord.mem_trans cH.omega_mem empty_mem_omega, cH.limit⟩

private theorem elementary_op_mem {H r a b f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (haM : a ∈ vRank H) (hbM : b ∈ vRank H) (hfM : f ∈ vRank H)
    (hmem : op a b ∈ f) :
    op (app r a) (app r b) ∈ app r f := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  let env : Fin 3 → V := fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => f
  have hsrc : (isOpMemFormula (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)).sat (vRank H) env :=
    (isOpMemFormula_sat hTH (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) env
      (up_mem_vRank_limit hlimH haM haM)
      (up_mem_vRank_limit hlimH haM hbM)
      (op_mem_vRank_limit hlimH haM hbM)).mpr hmem
  have himg := (er.2 (isOpMemFormula (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)) env
    (fun | ⟨0, _⟩ => haM | ⟨1, _⟩ => hbM | ⟨2, _⟩ => hfM)).mp hsrc
  exact (isOpMemFormula_sat hTH (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) (fun i => app r (env i))
    (up_mem_vRank_limit hlimH (er.1.app haM) (er.1.app haM))
    (up_mem_vRank_limit hlimH (er.1.app haM) (er.1.app hbM))
    (op_mem_vRank_limit hlimH (er.1.app haM) (er.1.app hbM))).mp himg

private theorem elementary_fun_unique_img_all {H r D R F : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hDM : D ∈ vRank H) (hFM : F ∈ vRank H)
    (hFfun : IsFun F D R) :
    ∀ x y₁ y₂, x ∈ app r D → y₁ ∈ vRank H → y₂ ∈ vRank H →
      op x y₁ ∈ app r F → op x y₂ ∈ app r F → y₁ = y₂ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  let φUniq : Formula (Fin 2) :=
    .all (.imp (.mem none (some (0 : Fin 2)))
      (.all (.all
        (.imp (isOpMemFormula (some (some none)) (some none) (some (some (some (1 : Fin 2)))))
          (.imp (isOpMemFormula (some (some none)) none (some (some (some (1 : Fin 2)))))
            (.eq (some none) none))))))
  let env : Fin 2 → V := fun | ⟨0, _⟩ => D | ⟨1, _⟩ => F
  have hsrc : φUniq.sat (vRank H) env := fun x hxM => by
    simp only [Formula.sat_imp]
    intro _ y₁ hy₁M y₂ hy₂M
    simp only [Formula.sat_imp]
    intro h1 h2
    have hop1 : op x y₁ ∈ F :=
      (isOpMemFormula_sat hTH _ _ _ _
        (up_mem_vRank_limit hlimH hxM hxM)
        (up_mem_vRank_limit hlimH hxM hy₁M)
        (op_mem_vRank_limit hlimH hxM hy₁M)).mp h1
    have hop2 : op x y₂ ∈ F :=
      (isOpMemFormula_sat hTH _ _ _ _
        (up_mem_vRank_limit hlimH hxM hxM)
        (up_mem_vRank_limit hlimH hxM hy₂M)
        (op_mem_vRank_limit hlimH hxM hy₂M)).mp h2
    exact (hFfun.op_mem.mp hop1).2.trans (hFfun.op_mem.mp hop2).2.symm
  have himg := (er.2 φUniq env (fun | ⟨0, _⟩ => hDM | ⟨1, _⟩ => hFM)).mp hsrc
  intro x y₁ y₂ hx hy₁M hy₂M hop1 hop2
  have hxM : x ∈ vRank H := hTH _ (er.1.app hDM) x hx
  have hi := himg x hxM
  simp only [Formula.sat_imp] at hi
  have hi2 := hi hx y₁ hy₁M y₂ hy₂M
  simp only [Formula.sat_imp] at hi2
  exact hi2
    ((isOpMemFormula_sat hTH _ _ _ _
      (up_mem_vRank_limit hlimH hxM hxM)
      (up_mem_vRank_limit hlimH hxM hy₁M)
      (op_mem_vRank_limit hlimH hxM hy₁M)).mpr hop1)
    ((isOpMemFormula_sat hTH _ _ _ _
      (up_mem_vRank_limit hlimH hxM hxM)
      (up_mem_vRank_limit hlimH hxM hy₂M)
      (op_mem_vRank_limit hlimH hxM hy₂M)).mpr hop2)

private theorem elementary_maps_subset {H r X Y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hXM : X ∈ vRank H) (hYM : Y ∈ vRank H)
    (hsub : X ⊆ Y) :
    app r X ⊆ app r Y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  let φSub : Formula (Fin 2) :=
    .all (.imp (.mem none (some (0 : Fin 2))) (.mem none (some (1 : Fin 2))))
  let env : Fin 2 → V := fun | ⟨0, _⟩ => X | ⟨1, _⟩ => Y
  have hsrc : φSub.sat (vRank H) env := fun z _ => by
    simp only [Formula.sat, Formula.sat_imp, extendEnv, env]
    exact fun hz => hsub z hz
  have himg := (er.2 φSub env (fun | ⟨0, _⟩ => hXM | ⟨1, _⟩ => hYM)).mp hsrc
  intro z hz
  have hzM : z ∈ vRank H := hTH _ (er.1.app hXM) z hz
  have hi := himg z hzM
  simp only [Formula.sat, Formula.sat_imp, extendEnv, env] at hi
  exact hi hz

private theorem elementary_maps_pow {H r A : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hAM : A ∈ vRank H) :
    app r (pow A) = pow (app r A) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  have hpM : pow A ∈ vRank H := pow_mem_vRank_limit hlimH hAM
  let φPow : Formula (Fin 2) :=
    .all (.and
      (.imp (.mem none (some (0 : Fin 2)))
        (.all (.imp (.mem none (some none)) (.mem none (some (some (1 : Fin 2)))))))
      (.imp (.all (.imp (.mem none (some none)) (.mem none (some (some (1 : Fin 2))))))
        (.mem none (some (0 : Fin 2)))))
  let env : Fin 2 → V := fun | ⟨0, _⟩ => pow A | ⟨1, _⟩ => A
  have hsrc : φPow.sat (vRank H) env := fun z hzM => by
    simp only [Formula.sat, Formula.sat_imp, extendEnv, env]
    refine ⟨fun hz w _ hw => mem_pow.mp hz w hw, fun hsub => ?_⟩
    exact mem_pow.mpr fun w hw => hsub w (hTH _ hzM w hw) hw
  have himg := (er.2 φPow env (fun | ⟨0, _⟩ => hpM | ⟨1, _⟩ => hAM)).mp hsrc
  exact ext fun z => by
    constructor
    · intro hz
      have hzM : z ∈ vRank H := hTH _ (er.1.app hpM) z hz
      have hi := himg z hzM
      simp only [Formula.sat, Formula.sat_imp, extendEnv, env] at hi
      exact mem_pow.mpr fun w hw => hi.1 hz w (hTH _ hzM w hw) hw
    · intro hz
      have hz_sub : z ⊆ app r A := mem_pow.mp hz
      have hzM : z ∈ vRank H := subset_mem_vRank_of_mem cH.ord (er.1.app hAM) hz_sub
      have hi := himg z hzM
      simp only [Formula.sat, Formula.sat_imp, extendEnv, env] at hi
      exact hi.2 fun w _ hw => hz_sub w hw

private theorem elementary_maps_empty {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) :
    app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have hsrc : (isEmptyFormula (0 : Fin 1)).sat (vRank H) (fun _ => ∅) :=
    (isEmptyFormula_sat hTH (0 : Fin 1) (fun _ => ∅) h0M).mpr rfl
  have himg := (er.2 (isEmptyFormula (0 : Fin 1)) (fun _ => ∅) (fun _ => h0M)).mp hsrc
  exact (isEmptyFormula_sat hTH (0 : Fin 1) (fun _ => app r ∅) (er.1.app h0M)).mp himg

private theorem elementary_maps_succ {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (haM : a ∈ vRank H) (hsaM : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  let env : Fin 2 → V := fun | ⟨0, _⟩ => a | ⟨1, _⟩ => succ a
  have hsrc : (isSuccFormula (0 : Fin 2) (1 : Fin 2)).sat (vRank H) env :=
    (isSuccFormula_sat hTH (0 : Fin 2) (1 : Fin 2) env haM hsaM).mpr rfl
  have himg := (er.2 (isSuccFormula (0 : Fin 2) (1 : Fin 2)) env
    (fun | ⟨0, _⟩ => haM | ⟨1, _⟩ => hsaM)).mp hsrc
  exact (isSuccFormula_sat hTH (0 : Fin 2) (1 : Fin 2) (fun i => app r (env i))
    (er.1.app haM) (er.1.app hsaM)).mp himg

private theorem elementary_fixes_mem_omega {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) :
    ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) ?_ ?_
  · exact elementary_maps_empty cH er
  · intro n hn ih
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have hsnM : succ n ∈ vRank H :=
      ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
    have h := elementary_maps_succ cH er hnM hsnM
    rwa [ih] at h

private theorem elementary_fixes_omega {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) :
    app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn : ∀ n, n ∈ omega V → app r n = n := elementary_fixes_mem_omega cH er
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem empty_mem_omega)
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (er.toElemEmb.preserves hnM hwM).mp hn
    rwa [hfixn n hn] at h
  let φLim : Formula (Fin 1) :=
    .all (.imp (.mem none (some (0 : Fin 1)))
      (.or (.ex (.and (.eq (some none) none) (isEmptyFormula none)))
           (.ex (.and (.mem none (some (some (0 : Fin 1))))
                      (isSuccFormula none (some none))))))
  have hsrc : φLim.sat (vRank H) (fun _ => omega V) := fun x hxM => by
    simp only [Formula.sat_imp, Formula.sat_or]
    intro hx
    rcases omega_zero_or_succ hx with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl ((sat_ex_local _ _).mpr ⟨∅, h0M, rfl,
        (isEmptyFormula_sat hTH none _ h0M).mpr rfl⟩)
    · have hyM : y ∈ vRank H := hTH _ hwM y hy
      exact Or.inr ((sat_ex_local _ _).mpr ⟨y, hyM, hy,
        (isSuccFormula_sat hTH none (some none) _ hyM hxM).mpr rfl⟩)
  have himg := (er.2 φLim (fun _ => omega V) (fun _ => hwM)).mp hsrc
  have hord_rw : Ord (app r (omega V)) := by
    let φTrans : Formula (Fin 1) :=
      .all (.imp (.mem none (some (0 : Fin 1)))
        (.all (.imp (.mem none (some none)) (.mem none (some (some (0 : Fin 1)))))))
    let φMemTrans : Formula (Fin 1) :=
      .all (.imp (.mem none (some (0 : Fin 1)))
        (.all (.imp (.mem none (some none))
          (.all (.imp (.mem none (some none)) (.mem none (some (some none))))))))
    have hts : φTrans.sat (vRank H) (fun _ => omega V) := fun x _ => by
      simp only [Formula.sat_imp]
      intro hx y _
      simp only [Formula.sat_imp]
      intro hy
      exact ord_omega.1 x hx y hy
    have hmts : φMemTrans.sat (vRank H) (fun _ => omega V) := fun x _ => by
      simp only [Formula.sat_imp]
      intro hx a _
      simp only [Formula.sat_imp]
      intro ha b _
      simp only [Formula.sat_imp]
      intro hb
      exact ord_omega.2 x hx a ha b hb
    have hti := (er.2 φTrans (fun _ => omega V) (fun _ => hwM)).mp hts
    have hmti := (er.2 φMemTrans (fun _ => omega V) (fun _ => hwM)).mp hmts
    have htr : TransSet (app r (omega V)) := fun x hx y hy => by
      have hxM := hTH _ (er.1.app hwM) x hx
      have hyM := hTH _ hxM y hy
      have hi := hti x hxM; simp only [Formula.sat_imp] at hi
      have hi2 := hi hx y hyM; simp only [Formula.sat_imp] at hi2
      exact hi2 hy
    exact ⟨htr, fun x hx a ha b hb => by
      have hxM := hTH _ (er.1.app hwM) x hx
      have haM := hTH _ hxM a ha
      have hbM := hTH _ haM b hb
      have hi := hmti x hxM; simp only [Formula.sat_imp] at hi
      have hi2 := hi hx a haM; simp only [Formula.sat_imp] at hi2
      have hi3 := hi2 ha b hbM; simp only [Formula.sat_imp] at hi3
      exact hi3 hb⟩
  rcases ord_omega.trichotomy hord_rw with hlt | heq | hgt
  · have hi := himg (omega V) hwM
    simp only [Formula.sat_imp, Formula.sat_or] at hi
    rcases hi hlt with h0 | hsucc
    · obtain ⟨e, heM, heq1, heq2⟩ := (sat_ex_local _ _).mp h0
      have he0 : e = ∅ := (isEmptyFormula_sat hTH none _ heM).mp heq2
      have hwe : omega V = ∅ := heq1.trans he0
      have : (∅ : V) ∈ ∅ := hwe ▸ empty_mem_omega
      exact (ZF.empty_ax ∅ this).elim
    · obtain ⟨y, hyM, hyrw, hyeq⟩ := (sat_ex_local _ _).mp hsucc
      have hys : omega V = succ y :=
        (isSuccFormula_sat hTH none (some none) _ hyM hwM).mp hyeq
      have hy_mem_w : y ∈ omega V := hys ▸ self_mem_succ y
      have hsy_mem_w : succ y ∈ omega V := succ_mem_omega hy_mem_w
      exact (mem_not_self (omega V) (hys ▸ hsy_mem_w)).elim
  · exact heq.symm
  · exact (mem_not_self (app r (omega V)) (hsub1 _ hgt)).elim

private theorem elementary_maps_tailInterval {H r κ δ : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hκM : κ ∈ vRank H) (hδM : δ ∈ vRank H) :
    app r (tailInterval κ δ) = tailInterval (app r κ) (app r δ) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have htM : tailInterval κ δ ∈ vRank H :=
    subset_mem_vRank_of_mem cH.ord hδM (fun _ h => (mem_tailInterval.mp h).1)
  let φTail : Formula (Fin 3) :=
    .all (.and
      (.imp (.mem none (some (0 : Fin 3)))
        (.and (.mem none (some (2 : Fin 3))) (.mem (some (1 : Fin 3)) none)))
      (.imp (.and (.mem none (some (2 : Fin 3))) (.mem (some (1 : Fin 3)) none))
        (.mem none (some (0 : Fin 3)))))
  let env : Fin 3 → V :=
    fun | ⟨0, _⟩ => tailInterval κ δ | ⟨1, _⟩ => κ | ⟨2, _⟩ => δ
  have hsrc : φTail.sat (vRank H) env := fun z _ => by
    simp only [Formula.sat, Formula.sat_imp, extendEnv, env]
    exact ⟨fun hz => mem_tailInterval.mp hz, fun hz => mem_tailInterval.mpr hz⟩
  have himg := (er.2 φTail env (fun | ⟨0, _⟩ => htM | ⟨1, _⟩ => hκM | ⟨2, _⟩ => hδM)).mp hsrc
  exact ext fun z => by
    constructor
    · intro hz
      have hzM : z ∈ vRank H := hTH _ (er.1.app htM) z hz
      have hi := himg z hzM
      simp only [Formula.sat, Formula.sat_imp, extendEnv, env] at hi
      exact mem_tailInterval.mpr (hi.1 hz)
    · intro hz
      have hzM : z ∈ vRank H := hTH _ (er.1.app hδM) z (mem_tailInterval.mp hz).1
      have hi := himg z hzM
      simp only [Formula.sat, Formula.sat_imp, extendEnv, env] at hi
      exact hi.2 (mem_tailInterval.mp hz)

private theorem app_r0_lt_gamma_of_mem_gamma {H r₀ κ γ α : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H)
    (hbtw_fix : ∀ ξ, κ ∈ ξ → ξ ∈ γ → app r₀ ξ = ξ)
    (hαγ : α ∈ γ) :
    app r₀ α ∈ γ := by
  have oH : Ord H := cH.ord
  have oγ : Ord γ := oH.mem hγH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hκγ)
  have hαM : α ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hαγ)
  rcases (oγ.mem hαγ).trichotomy oκ with hlt | heq | hgt
  · have h1 : app r₀ α ∈ app r₀ κ := (er₀.toElemEmb.preserves hαM hκM).mp hlt
    rw [hfixκ] at h1
    exact oγ.1 κ hκγ _ h1
  · rw [heq, hfixκ]; exact hκγ
  · rw [hbtw_fix α hgt hαγ]; exact hαγ

private theorem ordPlusOmega_props {α : V} (oα : Ord α) :
    Ord (ordPlusOmega α) ∧
    IsLimitOrd (ordPlusOmega α) ∧
    α ∈ ordPlusOmega α ∧
    (∀ n, n ∈ omega V →
      Ord (app (omegaRec α succ) n) ∧
      app (omegaRec α succ) n ∈ ordPlusOmega α) := by
  let aseq := omegaRec α succ
  have h0 : app aseq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app aseq (succ n) = succ (app aseq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app aseq n) :=
    omega_induction (fun n => Ord (app aseq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact ih.succ)
  have hmem_n : ∀ n, n ∈ omega V → app aseq n ∈ ordPlusOmega α := fun n hn => by
    have hsn : succ n ∈ omega V := succ_mem_omega hn
    refine mem_un.mpr ⟨app aseq (succ n),
      (mem_repl (by definable)).mpr ⟨succ n, hsn, rfl⟩, ?_⟩
    rw [hs n hn]
    exact self_mem_succ _
  have hord : Ord (ordPlusOmega α) :=
    ord_un_of_ord_members fun y hy => by
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
      exact hord_n n hn
  have hα_mem : α ∈ ordPlusOmega α := h0 ▸ hmem_n ∅ empty_mem_omega
  have h0_mem : (∅ : V) ∈ ordPlusOmega α := by
    rcases ord_empty.trichotomy oα with hlt | heq | hgt
    · exact hord.mem_trans hα_mem hlt
    · exact heq ▸ hα_mem
    · exact (ZF.empty_ax α hgt).elim
  have hsucc_mem : ∀ x, x ∈ ordPlusOmega α → succ x ∈ ordPlusOmega α := fun x hx => by
    obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
    have hsub : succ x ⊆ app aseq n := fun t ht => by
      rcases mem_succ.mp ht with ht | rfl
      · exact (hord_n n hn).1 x hxu t ht
      · exact hxu
    have hsn : succ n ∈ omega V := succ_mem_omega hn
    refine mem_un.mpr ⟨app aseq (succ n),
      (mem_repl (by definable)).mpr ⟨succ n, hsn, rfl⟩, ?_⟩
    rw [hs n hn]
    rcases ((hord_n n hn).mem hxu).succ.trichotomy (hord_n n hn) with hlt | heq | hgt
    · exact mem_succ.mpr (Or.inl hlt)
    · exact mem_succ.mpr (Or.inr heq)
    · exact (mem_not_self (app aseq n) (hsub _ hgt)).elim
  exact ⟨hord, ⟨hord, h0_mem, hsucc_mem⟩, hα_mem, fun n hn => ⟨hord_n n hn, hmem_n n hn⟩⟩

/-! ## Section 3: Theorem 1 — Master Pure-`ZF` Pointwise-Fixed Domain Barrier -/

/-- **Powerset Closure Lemma (`pow_of_pointwise_fixed_is_pointwise_fixed`)**:
If `A ∈ vRank H` is fixed and pointwise fixed by `r₀`, then `pow A ∈ vRank H` is also
fixed and pointwise fixed by `r₀`. -/
theorem pow_of_pointwise_fixed_is_pointwise_fixed {H r₀ A : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hAM : A ∈ vRank H) (hfixA : app r₀ A = A)
    (hptA : ∀ x, x ∈ A → app r₀ x = x) :
    pow A ∈ vRank H ∧
    app r₀ (pow A) = pow A ∧
    (∀ X, X ∈ pow A → app r₀ X = X) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  have hpM : pow A ∈ vRank H := pow_mem_vRank_limit hlimH hAM
  have hfix_p : app r₀ (pow A) = pow A := by
    have h := elementary_maps_pow cH er₀ hAM
    rwa [hfixA] at h
  have hpt_p : ∀ X, X ∈ pow A → app r₀ X = X := by
    intro X hX
    have hX_sub : X ⊆ A := mem_pow.mp hX
    have hXM : X ∈ vRank H := subset_mem_vRank_of_mem oH hAM hX_sub
    have hrX_sub : app r₀ X ⊆ A := by
      have h := elementary_maps_subset cH er₀ hXM hAM hX_sub
      rwa [hfixA] at h
    exact ext fun y => by
      constructor
      · intro hy
        have hyA : y ∈ A := hrX_sub y hy
        have hyM : y ∈ vRank H := hTH _ hAM y hyA
        have hfixy : app r₀ y = y := hptA y hyA
        exact (er₀.toElemEmb.preserves hyM hXM).mpr (by rwa [hfixy])
      · intro hy
        have hyA : y ∈ A := hX_sub y hy
        have hyM : y ∈ vRank H := hTH _ hAM y hyA
        have hfixy : app r₀ y = y := hptA y hyA
        have h := (er₀.toElemEmb.preserves hyM hXM).mp hy
        rwa [hfixy] at h
  exact ⟨hpM, hfix_p, hpt_p⟩

/-- **Theorem 1a (`pointwise_fixed_domain_maps_into_gamma_bounded`)**:
Master Pure-`ZF` Pointwise-Fixed Domain Barrier: for **ANY** set `A ∈ vRank H` with
`app r₀ A = A` and `∀ x, x ∈ A → app r₀ x = x`, and **ANY** function `f ∈ vRank H`
with `IsFun f A γ` (**zero `r₀`-fixedness assumption on `f`**), `f` is strictly
bounded below `γ`: `∃ β, β ∈ γ ∧ ∀ x, x ∈ A → app f x ∈ β`. -/
theorem pointwise_fixed_domain_maps_into_gamma_bounded {H r₀ κ γ A f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hAM : A ∈ vRank H) (hfixA : app r₀ A = A)
    (hptA : ∀ x, x ∈ A → app r₀ x = x)
    (hfM : f ∈ vRank H) (hffun : IsFun f A γ) :
    ∃ β, β ∈ γ ∧ ∀ x, x ∈ A → app f x ∈ β := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  have hγM : γ ∈ vRank H := ord_mem_vRank oH hγH
  have huniq_img := elementary_fun_unique_img_all cH er₀ hAM hfM hffun
  let φBdd : Formula (Fin 3) :=
    .ex (.and (.mem none (some (1 : Fin 3)))
      (.all (.imp (.mem none (some (some (0 : Fin 3))))
        (.all (.imp (.mem none (some (some (some (1 : Fin 3)))))
          (.imp (isOpMemFormula (some none) none (some (some (some (2 : Fin 3)))))
            (.mem none (some (some none)))))))))
  let env : Fin 3 → V := fun | ⟨0, _⟩ => A | ⟨1, _⟩ => γ | ⟨2, _⟩ => f
  have himg_sat : φBdd.sat (vRank H) (fun i => app r₀ (env i)) := by
    refine (sat_ex_local _ _).mpr ⟨γ, hγM, hγlt, fun x hxM => ?_⟩
    simp only [Formula.sat_imp]
    intro hxA y hyM
    simp only [Formula.sat_imp]
    intro _ hop_sat
    have hxA' : x ∈ A := by
      simp only [Formula.sat, extendEnv, env] at hxA
      rwa [hfixA] at hxA
    have hfixx : app r₀ x = x := hptA x hxA'
    have hfx_γ : app f x ∈ γ := hffun.app hxA'
    have hfxM : app f x ∈ vRank H := hTH _ hγM _ hfx_γ
    have hrfx_γ : app r₀ (app f x) ∈ γ :=
      app_r0_lt_gamma_of_mem_gamma cH er₀ oκ hfixκ hκγ hγH hbtw_fix hfx_γ
    have hop_img : op x y ∈ app r₀ f :=
      (isOpMemFormula_sat hTH _ _ _ _
        (up_mem_vRank_limit hlimH hxM hxM)
        (up_mem_vRank_limit hlimH hxM hyM)
        (op_mem_vRank_limit hlimH hxM hyM)).mp hop_sat
    have hop_fx : op x (app r₀ (app f x)) ∈ app r₀ f := by
      have h := elementary_op_mem cH er₀ hxM hfxM hfM (hffun.op_mem.mpr ⟨hxA', rfl⟩)
      rwa [hfixx] at h
    have hyeq : y = app r₀ (app f x) :=
      huniq_img x y (app r₀ (app f x)) hxA hyM (er₀.1.app hfxM) hop_img hop_fx
    rwa [hyeq]
  have hsrc_sat : φBdd.sat (vRank H) env :=
    (er₀.2 φBdd env (fun | ⟨0, _⟩ => hAM | ⟨1, _⟩ => hγM | ⟨2, _⟩ => hfM)).mpr himg_sat
  obtain ⟨β, _, hβγ, hβbdd⟩ := (sat_ex_local _ _).mp hsrc_sat
  refine ⟨β, hβγ, fun x hxA => ?_⟩
  have hxM : x ∈ vRank H := hTH _ hAM x hxA
  have hfx_γ : app f x ∈ γ := hffun.app hxA
  have hfxM : app f x ∈ vRank H := hTH _ hγM _ hfx_γ
  have hb := hβbdd x hxM
  simp only [Formula.sat_imp] at hb
  have hb' := hb hxA (app f x) hfxM
  simp only [Formula.sat_imp] at hb'
  exact hb' hfx_γ ((isOpMemFormula_sat hTH (some none) none (some (some (some (2 : Fin 3))))
    (extendEnv (extendEnv (extendEnv env β) x) (app f x))
    (up_mem_vRank_limit hlimH hxM hxM)
    (up_mem_vRank_limit hlimH hxM hfxM)
    (op_mem_vRank_limit hlimH hxM hfxM)).mpr (hffun.op_mem.mpr ⟨hxA, rfl⟩))

/-- **Theorem 1b (`no_cofinal_or_surjective_map_from_pointwise_fixed_domain_to_gamma`, `⊢ False`)**:
For **ANY** pointwise-fixed set `A ∈ vRank H` and **ANY** function `f ∈ vRank H` with
`IsFun f A γ` (**zero `r₀`-fixedness assumption on `f`**):
- (a) `f` cannot be cofinal in `γ`, and
- (b) `f` cannot be surjective onto `γ`. -/
theorem no_cofinal_or_surjective_map_from_pointwise_fixed_domain_to_gamma {H r₀ κ γ A f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hAM : A ∈ vRank H) (hfixA : app r₀ A = A)
    (hptA : ∀ x, x ∈ A → app r₀ x = x)
    (hfM : f ∈ vRank H) (hffun : IsFun f A γ) :
    ((∀ α, α ∈ γ → ∃ x, x ∈ A ∧ α ∈ app f x) → False) ∧
    ((∀ β, β ∈ γ → ∃ x, x ∈ A ∧ app f x = β) → False) := by
  obtain ⟨β, hβγ, hbdd⟩ :=
    pointwise_fixed_domain_maps_into_gamma_bounded
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hAM hfixA hptA hfM hffun
  constructor
  · intro hcof
    obtain ⟨x, hxA, hβlt⟩ := hcof β hβγ
    have hlt := hbdd x hxA
    have oγ : Ord γ := cH.ord.mem hγH
    exact mem_not_self β ((oγ.mem hβγ).1 (app f x) hlt β hβlt)
  · intro hsurj
    obtain ⟨x, hxA, hfeq⟩ := hsurj β hβγ
    have hlt := hbdd x hxA
    rw [hfeq] at hlt
    exact mem_not_self β hlt

/-! ## Section 4: Theorem 2 — Transfinite `ω`-Iterated Powerset `⋃_{n ∈ ω} P^n((κ, δ))` & Its Powerset -/

/-- **Theorem 2 (`extendible_intI3_omega_iterPow_tail_and_pow_pointwise_fixed`)**:
Under `ordPlusOmega (ketonenSup κ) ∈ H`, for every ordinal `δ` with `κ ∈ δ ∧ δ ∈ γ`:
(a) `omegaIterPow (tailInterval κ δ) ∈ vRank H`,
(b) `omegaIterPow (tailInterval κ δ)` is fixed and pointwise fixed by `r₀`, and
(c) `pow (omegaIterPow (tailInterval κ δ)) ∈ vRank H` is fixed and pointwise fixed by `r₀`. -/
theorem extendible_intI3_omega_iterPow_tail_and_pow_pointwise_fixed {H r₀ κ γ δ : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγKS : γ ∈ ketonenSup κ)
    (hKSOmH : ordPlusOmega (ketonenSup κ) ∈ H)
    (hγH : γ ∈ H)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hκδ : κ ∈ δ) (hδγ : δ ∈ γ) :
    omegaIterPow (tailInterval κ δ) ∈ vRank H ∧
    app r₀ (omegaIterPow (tailInterval κ δ)) = omegaIterPow (tailInterval κ δ) ∧
    (∀ x, x ∈ omegaIterPow (tailInterval κ δ) → app r₀ x = x) ∧
    pow (omegaIterPow (tailInterval κ δ)) ∈ vRank H ∧
    app r₀ (pow (omegaIterPow (tailInterval κ δ))) = pow (omegaIterPow (tailInterval κ δ)) ∧
    (∀ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) → app r₀ X = X) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  have oγ : Ord γ := oH.mem hγH
  have oKS : Ord (ketonenSup κ) := by
    let kseq := omegaRec (ketonenSup κ) succ
    have h0 : app kseq ∅ = ketonenSup κ := omegaRec_zero (by definable)
    have hmem : ketonenSup κ ∈ ordPlusOmega (ketonenSup κ) :=
      mem_un.mpr ⟨app kseq (succ ∅),
        (mem_repl (f := app kseq) (by definable)).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, rfl⟩,
        by
          rw [omegaRec_succ (by definable) empty_mem_omega, h0]
          exact self_mem_succ _⟩
    exact oH.mem (oH.mem_trans hKSOmH hmem)
  let μ : V := ordPlusOmega (ketonenSup κ)
  obtain ⟨oμ, hlimμ, _, haseq⟩ := ordPlusOmega_props oKS
  let T : V := tailInterval κ δ
  let seq : V := omegaRec T pow
  let aseq : V := omegaRec (ketonenSup κ) succ
  have hs0 : app seq ∅ = T := omegaRec_zero (by definable)
  have hss : ∀ n, n ∈ omega V → app seq (succ n) = pow (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have ha0 : app aseq ∅ = ketonenSup κ := omegaRec_zero (by definable)
  have has : ∀ n, n ∈ omega V → app aseq (succ n) = succ (app aseq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  -- 1. Rank bound: ∀ n ∈ ω, app seq n ⊆ vRank (app aseq n)
  have hsub_n : ∀ n, n ∈ omega V → app seq n ⊆ vRank (app aseq n) :=
    omega_induction (fun n => app seq n ⊆ vRank (app aseq n)) (by definable)
      (fun x hx => by
        rw [hs0] at hx
        rw [ha0]
        have hxδ : x ∈ δ := (mem_tailInterval.mp hx).1
        have hxγ : x ∈ γ := oγ.1 δ hδγ x hxδ
        have hxKS : x ∈ ketonenSup κ := oKS.1 γ hγKS x hxγ
        exact ord_mem_vRank oKS hxKS)
      (fun n hn ih z hz => by
        rw [hss n hn] at hz
        rw [has n hn]
        exact (mem_vRank_succ_iff (haseq n hn).1).mpr fun t ht => ih t (mem_pow.mp hz t ht))
  -- 2. Therefore omegaIterPow T ⊆ vRank μ, hence omegaIterPow T ∈ vRank H
  have hU_sub : omegaIterPow T ⊆ vRank μ := fun x hx => by
    obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
    exact vRank_mono_mem oμ (haseq n hn).2 x (hsub_n n hn x hxu)
  have hUM : omegaIterPow T ∈ vRank H :=
    (mem_vRank_iff oH).mpr ⟨succ μ, cH.limit μ hKSOmH, fun x hx =>
      vRank_mono_mem oμ.succ (self_mem_succ μ) x (hU_sub x hx)⟩
  -- 3. seq is a function omega V → vRank μ, hence seq ∈ vRank H
  have hseq_fun : IsFun seq (omega V) (vRank μ) :=
    omegaRec_fun (by definable)
      (by
        refine (mem_vRank_iff oμ).mpr ⟨app aseq ∅, (haseq ∅ empty_mem_omega).2, ?_⟩
        intro x hx; rw [← hs0] at hx; exact hsub_n ∅ empty_mem_omega x hx)
      (fun y hy => pow_mem_vRank_limit hlimμ hy)
  have hw_sub_μ : omega V ⊆ μ :=
    omega_induction (fun n => n ∈ μ) (by definable) hlimμ.2.1 (fun n _ ih => hlimμ.2.2 n ih)
  have hseqM : seq ∈ vRank H := by
    have hsμ : succ μ ∈ H := cH.limit μ hKSOmH
    have hssμ : succ (succ μ) ∈ H := cH.limit (succ μ) hsμ
    have hsssμ : succ (succ (succ μ)) ∈ H := cH.limit (succ (succ μ)) hssμ
    have hssssμ : succ (succ (succ (succ μ))) ∈ H := cH.limit (succ (succ (succ μ))) hsssμ
    have hpair_sub : ∀ p, p ∈ seq → p ∈ vRank (succ (succ (succ μ))) := fun p hp => by
      obtain ⟨n, hn, rfl⟩ := hseq_fun.mem.mp hp
      have hn_vμ : n ∈ vRank μ := ord_mem_vRank oμ (hw_sub_μ n hn)
      have hy_vμ : app seq n ∈ vRank μ := hseq_fun.app hn
      have hu1 : up n n ∈ vRank (succ μ) :=
        (mem_vRank_succ_iff oμ).mpr fun t ht => by
          rcases mem_up.mp ht with rfl | rfl <;> exact hn_vμ
      have hu2 : up n (app seq n) ∈ vRank (succ μ) :=
        (mem_vRank_succ_iff oμ).mpr fun t ht => by
          rcases mem_up.mp ht with rfl | rfl
          · exact hn_vμ
          · exact hy_vμ
      have hop_in : op n (app seq n) ∈ vRank (succ (succ μ)) :=
        (mem_vRank_succ_iff oμ.succ).mpr fun t ht => by
          rcases mem_up.mp ht with rfl | rfl
          · exact hu1
          · exact hu2
      exact vRank_mono_mem oμ.succ.succ.succ (self_mem_succ _) _ hop_in
    exact (mem_vRank_iff oH).mpr ⟨succ (succ (succ (succ μ))), hssssμ, fun p hp =>
      vRank_mono_mem oμ.succ.succ.succ.succ (self_mem_succ _) p (hpair_sub p hp)⟩
  -- 4. Pointwise fixity of every level app seq n
  have hκM : κ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hκγ)
  have hδM : δ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hδγ)
  have hfixδ : app r₀ δ = δ := hbtw_fix δ hκδ hδγ
  have hlev : ∀ n, n ∈ omega V →
      app seq n ∈ vRank H ∧
      app r₀ (app seq n) = app seq n ∧
      (∀ x, x ∈ app seq n → app r₀ x = x) :=
    omega_induction
      (fun n => app seq n ∈ vRank H ∧ app r₀ (app seq n) = app seq n ∧
        (∀ x, x ∈ app seq n → app r₀ x = x))
      (by definable)
      (by
        rw [hs0]
        have htM : T ∈ vRank H :=
          subset_mem_vRank_of_mem oH hδM (fun _ h => (mem_tailInterval.mp h).1)
        have hfix_t : app r₀ T = T := by
          have h := elementary_maps_tailInterval cH er₀ hκM hδM
          rwa [hfixκ, hfixδ] at h
        have hpt_t : ∀ x, x ∈ T → app r₀ x = x := fun x hx => by
          obtain ⟨hxδ, hκx⟩ := mem_tailInterval.mp hx
          exact hbtw_fix x hκx (oγ.1 δ hδγ x hxδ)
        exact ⟨htM, hfix_t, hpt_t⟩)
      (fun n hn ih => by
        rw [hss n hn]
        exact pow_of_pointwise_fixed_is_pointwise_fixed cH er₀ ih.1 ih.2.1 ih.2.2)
  have hptU : ∀ x, x ∈ omegaIterPow T → app r₀ x = x := fun x hx => by
    obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
    exact (hlev n hn).2.2 x hxu
  -- 5. Set fixity: app r₀ (omegaIterPow T) = omegaIterPow T
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixU : app r₀ (omegaIterPow T) = omegaIterPow T := by
    have hfix_w : app r₀ (omega V) = omega V := elementary_fixes_omega cH er₀
    have hfix_n : ∀ n, n ∈ omega V → app r₀ n = n := elementary_fixes_mem_omega cH er₀
    have huniq_img := elementary_fun_unique_img_all cH er₀ hwM hseqM hseq_fun
    let φU : Formula (Fin 3) :=
      .all (.and
        (.imp (.mem none (some (0 : Fin 3)))
          (.ex (.and (.mem none (some (some (1 : Fin 3))))
            (.ex (.and (isOpMemFormula (some none) none (some (some (some (2 : Fin 3)))))
              (.mem (some (some none)) none))))))
        (.imp
          (.ex (.and (.mem none (some (some (1 : Fin 3))))
            (.ex (.and (isOpMemFormula (some none) none (some (some (some (2 : Fin 3)))))
              (.mem (some (some none)) none)))))
          (.mem none (some (0 : Fin 3)))))
    let env : Fin 3 → V := fun | ⟨0, _⟩ => omegaIterPow T | ⟨1, _⟩ => omega V | ⟨2, _⟩ => seq
    have hsrc : φU.sat (vRank H) env := fun z _ => by
      simp only [Formula.sat, Formula.sat_imp, extendEnv, env]
      constructor
      · intro hz
        obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
        obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
        have hnM : n ∈ vRank H := hTH _ hwM n hn
        have hyM : app seq n ∈ vRank H := (hlev n hn).1
        exact (sat_ex_local _ _).mpr ⟨n, hnM, hn, (sat_ex_local _ _).mpr ⟨app seq n, hyM,
          (isOpMemFormula_sat hTH (some none) none (some (some (some (2 : Fin 3))))
            (extendEnv (extendEnv (extendEnv env z) n) (app seq n))
            (up_mem_vRank_limit hlimH hnM hnM)
            (up_mem_vRank_limit hlimH hnM hyM)
            (op_mem_vRank_limit hlimH hnM hyM)).mpr (hseq_fun.op_mem.mpr ⟨hn, rfl⟩),
          hzu⟩⟩
      · intro hex
        obtain ⟨n, hnM, hn, hex2⟩ := (sat_ex_local _ _).mp hex
        obtain ⟨y, hyM, hop_sat, hzy⟩ := (sat_ex_local _ _).mp hex2
        have hop : op n y ∈ seq :=
          (isOpMemFormula_sat hTH (some none) none (some (some (some (2 : Fin 3))))
            (extendEnv (extendEnv (extendEnv env z) n) y)
            (up_mem_vRank_limit hlimH hnM hnM)
            (up_mem_vRank_limit hlimH hnM hyM)
            (op_mem_vRank_limit hlimH hnM hyM)).mp hop_sat
        have hy_eq : y = app seq n := (hseq_fun.op_mem.mp hop).2
        rw [hy_eq] at hzy
        exact mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hzy⟩
    have himg := (er₀.2 φU env (fun | ⟨0, _⟩ => hUM | ⟨1, _⟩ => hwM | ⟨2, _⟩ => hseqM)).mp hsrc
    exact ext fun z => by
      constructor
      · intro hz
        have hzM : z ∈ vRank H := hTH _ (er₀.1.app hUM) z hz
        have hi := himg z hzM
        have hi1 := Formula.sat_imp.mp hi.1 hz
        obtain ⟨n, hnM, hn, hex2⟩ := (sat_ex_local _ _).mp hi1
        obtain ⟨y, hyM, hop_sat, hzy⟩ := (sat_ex_local _ _).mp hex2
        have hnw : n ∈ omega V := by
          change n ∈ app r₀ (omega V) at hn
          rwa [hfix_w] at hn
        have hop : op n y ∈ app r₀ seq :=
          (isOpMemFormula_sat hTH (some none) none (some (some (some (2 : Fin 3))))
            (extendEnv (extendEnv (extendEnv (fun i => app r₀ (env i)) z) n) y)
            (up_mem_vRank_limit hlimH hnM hnM)
            (up_mem_vRank_limit hlimH hnM hyM)
            (op_mem_vRank_limit hlimH hnM hyM)).mp hop_sat
        have hop_seq : op n (app seq n) ∈ app r₀ seq := by
          have h := elementary_op_mem cH er₀ hnM (hlev n hnw).1 hseqM
            (hseq_fun.op_mem.mpr ⟨hnw, rfl⟩)
          rwa [hfix_n n hnw, (hlev n hnw).2.1] at h
        have hyeq : y = app seq n :=
          huniq_img n y (app seq n) hn hyM (hlev n hnw).1 hop hop_seq
        rw [hyeq] at hzy
        exact mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hnw, rfl⟩, hzy⟩
      · intro hz
        have hzM : z ∈ vRank H := hTH _ hUM z hz
        obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
        obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
        have hnM : n ∈ vRank H := hTH _ hwM n hn
        have hyM : app seq n ∈ vRank H := (hlev n hn).1
        have hop_seq : op n (app seq n) ∈ app r₀ seq := by
          have h := elementary_op_mem cH er₀ hnM hyM hseqM (hseq_fun.op_mem.mpr ⟨hn, rfl⟩)
          rwa [hfix_n n hn, (hlev n hn).2.1] at h
        have hi := himg z hzM
        exact Formula.sat_imp.mp hi.2 ((sat_ex_local _ _).mpr ⟨n, hnM,
          by change n ∈ app r₀ (omega V); rw [hfix_w]; exact hn,
          (sat_ex_local _ _).mpr ⟨app seq n, hyM,
            (isOpMemFormula_sat hTH (some none) none (some (some (some (2 : Fin 3))))
              (extendEnv (extendEnv (extendEnv (fun i => app r₀ (env i)) z) n) (app seq n))
              (up_mem_vRank_limit hlimH hnM hnM)
              (up_mem_vRank_limit hlimH hnM hyM)
              (op_mem_vRank_limit hlimH hnM hyM)).mpr hop_seq,
            hzu⟩⟩)
  -- 6. Apply pow_of_pointwise_fixed_is_pointwise_fixed!
  obtain ⟨hPM, hfixP, hptP⟩ :=
    pow_of_pointwise_fixed_is_pointwise_fixed cH er₀ hUM hfixU hptU
  exact ⟨hUM, hfixU, hptU, hPM, hfixP, hptP⟩

/-! ## Section 5: Theorem 3 — Transfinite `P(⋃_{n ∈ ω} P^n((κ, δ))) → γ` Cliff -/

/-- **Theorem 3 (`no_cofinal_or_surjective_map_from_pow_omega_iterPow_tail_to_gamma`, `⊢ False`)**:
Under `ordPlusOmega (ketonenSup κ) ∈ H`, for every `δ ∈ (κ, γ)` and every function `f ∈ vRank H`
with `IsFun f (pow (omegaIterPow (tailInterval κ δ))) γ` (**zero `r₀`-fixedness assumption on `f`**):
- (a) `f` is strictly bounded below `γ`,
- (b) `f` cannot be cofinal in `γ`, and
- (c) `f` cannot be surjective onto `γ`. -/
theorem no_cofinal_or_surjective_map_from_pow_omega_iterPow_tail_to_gamma {H r₀ κ γ δ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγKS : γ ∈ ketonenSup κ)
    (hKSOmH : ordPlusOmega (ketonenSup κ) ∈ H)
    (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hκδ : κ ∈ δ) (hδγ : δ ∈ γ)
    (hfM : f ∈ vRank H)
    (hffun : IsFun f (pow (omegaIterPow (tailInterval κ δ))) γ) :
    (∃ μ, μ ∈ γ ∧ ∀ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) → app f X ∈ μ) ∧
    ((∀ α, α ∈ γ → ∃ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) ∧ α ∈ app f X) → False) ∧
    ((∀ μ, μ ∈ γ → ∃ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) ∧ app f X = μ) → False) := by
  obtain ⟨_, _, _, hPM, hfixP, hptP⟩ :=
    extendible_intI3_omega_iterPow_tail_and_pow_pointwise_fixed
      cH er₀ hfixκ hκγ hγKS hKSOmH hγH hbtw_fix hκδ hδγ
  have hbdd :=
    pointwise_fixed_domain_maps_into_gamma_bounded
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hPM hfixP hptP hfM hffun
  have hno :=
    no_cofinal_or_surjective_map_from_pointwise_fixed_domain_to_gamma
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hPM hfixP hptP hfM hffun
  exact ⟨hbdd, hno.1, hno.2⟩

/-- **End-to-End Corollary (`extendible_intI3_forces_transfinite_iterPow_barrier`)**:
Under `ChoicelessExtendible κ + IsIntElem (vRank κ) q` in pure `ZF` (**zero `AC`**),
by instantiating `β := ordPlusOmega (ketonenSup κ)` we unconditionally obtain
`H, r₀, c₀, γ` with `ClosedRank H`, `ordPlusOmega (ketonenSup κ) ∈ H`, `ketonenSup κ ∈ H`,
`c₀ ∈ κ ∈ γ ∈ ketonenSup κ`, `IsLimitOrd γ`, `γ ∈ app r₀ γ`, and for every `δ ∈ (κ, γ)`:
1. `omegaIterPow (tailInterval κ δ) ∈ vRank H` is fixed and pointwise fixed by `r₀`;
2. `pow (omegaIterPow (tailInterval κ δ)) ∈ vRank H` is fixed and pointwise fixed by `r₀`;
3. every `f ∈ vRank H` with `IsFun f (pow (omegaIterPow (tailInterval κ δ))) γ`
   (**zero `r₀`-fixedness on `f`**) is strictly bounded below `γ`, cannot be cofinal in `γ`,
   and cannot be surjective onto `γ`. -/
theorem extendible_intI3_forces_transfinite_iterPow_barrier {κ q c : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ H r₀ c₀ γ,
      ClosedRank H ∧ ordPlusOmega (ketonenSup κ) ∈ H ∧ ketonenSup κ ∈ H ∧
      Elementary (vRank H) r₀ ∧
      CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
      κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
      IsLimitOrd γ ∧
      (∀ δ, κ ∈ δ → δ ∈ γ →
        omegaIterPow (tailInterval κ δ) ∈ vRank H ∧
        app r₀ (omegaIterPow (tailInterval κ δ)) = omegaIterPow (tailInterval κ δ) ∧
        (∀ x, x ∈ omegaIterPow (tailInterval κ δ) → app r₀ x = x) ∧
        pow (omegaIterPow (tailInterval κ δ)) ∈ vRank H ∧
        app r₀ (pow (omegaIterPow (tailInterval κ δ))) = pow (omegaIterPow (tailInterval κ δ)) ∧
        (∀ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) → app r₀ X = X)) ∧
      (∀ δ f, κ ∈ δ → δ ∈ γ →
        f ∈ vRank H → IsFun f (pow (omegaIterPow (tailInterval κ δ))) γ →
        (∃ μ, μ ∈ γ ∧ ∀ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) → app f X ∈ μ) ∧
        ((∀ α, α ∈ γ → ∃ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) ∧ α ∈ app f X) → False) ∧
        ((∀ μ, μ ∈ γ → ∃ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) ∧ app f X = μ) → False)) := by
  have oKS : Ord (ketonenSup κ) := by
    obtain ⟨H₁, _, _, _, cH₁, _, hKSH₁, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      extendible_intI3_forces_VketonenSup_elem he hq cqc hcκ ord_empty
    exact cH₁.ord.mem hKSH₁
  have oKSOm : Ord (ordPlusOmega (ketonenSup κ)) := (ordPlusOmega_props oKS).1
  obtain ⟨H, r₀, c₀, γ, cH, hKSOmH, hKSH, er₀, hfixκ, _, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    extendible_intI3_forces_VketonenSup_elem he hq cqc hcκ oKSOm
  have oκ : Ord κ := (cH.ord.mem hγH).mem hκγ
  refine ⟨H, r₀, c₀, γ, cH, hKSOmH, hKSH, er₀, cr₀, hc₀κ, hκγ, hγKS, hγH, hγlt,
    (extendible_intI3_gamma_is_limit_and_no_tail_surjection_onto_gamma
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix).1,
    fun δ hκδ hδγ =>
      extendible_intI3_omega_iterPow_tail_and_pow_pointwise_fixed
        cH er₀ hfixκ hκγ hγKS hKSOmH hγH hbtw_fix hκδ hδγ,
    fun δ f hκδ hδγ hfM hffun =>
      no_cofinal_or_surjective_map_from_pow_omega_iterPow_tail_to_gamma
        cH er₀ oκ hfixκ hκγ hγKS hKSOmH hγH hγlt hbtw_fix hκδ hδγ hfM hffun⟩

/-! ## Section 6: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.pow_of_pointwise_fixed_is_pointwise_fixed
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ A : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      A ∈ vRank H → app r₀ A = A →
      (∀ x, x ∈ A → app r₀ x = x) →
      pow A ∈ vRank H ∧
      app r₀ (pow A) = pow A ∧
      (∀ X, X ∈ pow A → app r₀ X = X) :=
  letI := m.modelsZF.interface
  fun _ _ _ cH er₀ hAM hfixA hptA =>
    Bk.pow_of_pointwise_fixed_is_pointwise_fixed cH er₀ hAM hfixA hptA

theorem ModelsZFAxioms.pointwise_fixed_domain_maps_into_gamma_bounded
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ A f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      A ∈ vRank H → app r₀ A = A →
      (∀ x, x ∈ A → app r₀ x = x) →
      f ∈ vRank H → IsFun f A γ →
      ∃ β, β ∈ γ ∧ ∀ x, x ∈ A → app f x ∈ β :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hAM hfixA hptA hfM hffun =>
    Bk.pointwise_fixed_domain_maps_into_gamma_bounded
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hAM hfixA hptA hfM hffun

theorem ModelsZFAxioms.no_cofinal_or_surjective_map_from_pointwise_fixed_domain_to_gamma
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ A f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      A ∈ vRank H → app r₀ A = A →
      (∀ x, x ∈ A → app r₀ x = x) →
      f ∈ vRank H → IsFun f A γ →
      ((∀ α, α ∈ γ → ∃ x, x ∈ A ∧ α ∈ app f x) → False) ∧
      ((∀ β, β ∈ γ → ∃ x, x ∈ A ∧ app f x = β) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hAM hfixA hptA hfM hffun =>
    Bk.no_cofinal_or_surjective_map_from_pointwise_fixed_domain_to_gamma
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hAM hfixA hptA hfM hffun

theorem ModelsZFAxioms.extendible_intI3_omega_iterPow_tail_and_pow_pointwise_fixed
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ δ : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      app r₀ κ = κ →
      κ ∈ γ → γ ∈ ketonenSup κ →
      ordPlusOmega (ketonenSup κ) ∈ H →
      γ ∈ H →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      κ ∈ δ → δ ∈ γ →
      omegaIterPow (tailInterval κ δ) ∈ vRank H ∧
      app r₀ (omegaIterPow (tailInterval κ δ)) = omegaIterPow (tailInterval κ δ) ∧
      (∀ x, x ∈ omegaIterPow (tailInterval κ δ) → app r₀ x = x) ∧
      pow (omegaIterPow (tailInterval κ δ)) ∈ vRank H ∧
      app r₀ (pow (omegaIterPow (tailInterval κ δ))) = pow (omegaIterPow (tailInterval κ δ)) ∧
      (∀ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) → app r₀ X = X) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ cH er₀ hfixκ hκγ hγKS hKSOmH hγH hbtw_fix hκδ hδγ =>
    Bk.extendible_intI3_omega_iterPow_tail_and_pow_pointwise_fixed
      cH er₀ hfixκ hκγ hγKS hKSOmH hγH hbtw_fix hκδ hδγ

theorem ModelsZFAxioms.no_cofinal_or_surjective_map_from_pow_omega_iterPow_tail_to_gamma
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ δ f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ ketonenSup κ →
      ordPlusOmega (ketonenSup κ) ∈ H →
      γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      κ ∈ δ → δ ∈ γ →
      f ∈ vRank H →
      IsFun f (pow (omegaIterPow (tailInterval κ δ))) γ →
      (∃ μ, μ ∈ γ ∧ ∀ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) → app f X ∈ μ) ∧
      ((∀ α, α ∈ γ → ∃ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) ∧ α ∈ app f X) → False) ∧
      ((∀ μ, μ ∈ γ → ∃ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) ∧ app f X = μ) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ oκ hfixκ hκγ hγKS hKSOmH hγH hγlt hbtw_fix hκδ hδγ hfM hffun =>
    Bk.no_cofinal_or_surjective_map_from_pow_omega_iterPow_tail_to_gamma
      cH er₀ oκ hfixκ hκγ hγKS hKSOmH hγH hγlt hbtw_fix hκδ hδγ hfM hffun

theorem ModelsZFAxioms.extendible_intI3_forces_transfinite_iterPow_barrier
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c : V,
      ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ H r₀ c₀ γ,
        ClosedRank H ∧ ordPlusOmega (ketonenSup κ) ∈ H ∧ ketonenSup κ ∈ H ∧
        Elementary (vRank H) r₀ ∧
        CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
        κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
        IsLimitOrd γ ∧
        (∀ δ, κ ∈ δ → δ ∈ γ →
          omegaIterPow (tailInterval κ δ) ∈ vRank H ∧
          app r₀ (omegaIterPow (tailInterval κ δ)) = omegaIterPow (tailInterval κ δ) ∧
          (∀ x, x ∈ omegaIterPow (tailInterval κ δ) → app r₀ x = x) ∧
          pow (omegaIterPow (tailInterval κ δ)) ∈ vRank H ∧
          app r₀ (pow (omegaIterPow (tailInterval κ δ))) = pow (omegaIterPow (tailInterval κ δ)) ∧
          (∀ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) → app r₀ X = X)) ∧
        (∀ δ f, κ ∈ δ → δ ∈ γ →
          f ∈ vRank H → IsFun f (pow (omegaIterPow (tailInterval κ δ))) γ →
          (∃ μ, μ ∈ γ ∧ ∀ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) → app f X ∈ μ) ∧
          ((∀ α, α ∈ γ → ∃ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) ∧ α ∈ app f X) → False) ∧
          ((∀ μ, μ ∈ γ → ∃ X, X ∈ pow (omegaIterPow (tailInterval κ δ)) ∧ app f X = μ) → False)) :=
  letI := m.modelsZF.interface
  fun _ _ _ he hq cqc hcκ =>
    Bk.extendible_intI3_forces_transfinite_iterPow_barrier he hq cqc hcκ

end ExtendibleIntI3TransfinitePowTailBarrierCliff
end
end Bk
