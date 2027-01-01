import ExtendibleIntI3GammaCofinalityGapCliff

/-!
# Wave 86 Gen-196 (`LW-596`, Track XXIV):
# Pure-`ZF` Unconditional Iterated-Powerset Pointwise-Fixity & Tail-Strong-Limit Barrier
# `P^n((κ, δ)) → γ` at the Second Critical Point `γ ∈ (κ, ketonenSup κ)`
# — ZERO `AC`, ZERO `r₀`-Fixedness!

Built directly on `ExtendibleIntI3GammaCofinalityGapCliff` (Wave 85 Gen-195)
over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless `ZF`
(**zero `AC`, zero `DC`, zero `WO`, zero `r₀`-fixedness on `f`, zero toy wrapper structures**).

## Definitions
- `tailInterval (κ δ : V) : V := sep δ (fun ξ => κ ∈ ξ)` — the open-left interval `(κ, δ)`.
- `iterPow : Nat → V → V` — finite iterated powerset `P^n(X)` (`iterPow 0 X = X`,
  `iterPow (n + 1) X = pow (iterPow n X)`).

## Main Theorems
1. **`extendible_intI3_iterPow_tail_pointwise_fixed`** (Theorem 1):
   For every ordinal `δ` with `κ ∈ δ ∧ δ ∈ γ` and every `n : Nat`, unconditionally in pure `ZF`:
   - (a) `iterPow n (tailInterval κ δ) ∈ vRank H`,
   - (b) `app r₀ (iterPow n (tailInterval κ δ)) = iterPow n (tailInterval κ δ)`, and
   - (c) **Pointwise Fixity**: `∀ X, X ∈ iterPow n (tailInterval κ δ) → app r₀ X = X`.
2. **`extendible_intI3_iterPow_tail_maps_into_gamma_bounded`** (Theorem 2):
   For every ordinal `δ` with `κ ∈ δ ∧ δ ∈ γ`, every `n : Nat`, and every function `f ∈ vRank H`
   with `IsFun f (iterPow n (tailInterval κ δ)) γ` (zero `r₀`-fixedness assumption on `f`),
   `f` is strictly bounded below `γ`:
   `∃ β, β ∈ γ ∧ ∀ X, X ∈ iterPow n (tailInterval κ δ) → app f X ∈ β`.
3. **`no_cofinal_or_surjective_map_from_iterPow_tail_onto_gamma`** (Theorem 3, `⊢ False`):
   For every ordinal `δ` with `κ ∈ δ ∧ δ ∈ γ`, every `n : Nat`, and every function `f ∈ vRank H`
   with `IsFun f (iterPow n (tailInterval κ δ)) γ`:
   - (a) `f` cannot be cofinal in `γ`, and
   - (b) `f` cannot be surjective onto `γ`.
4. **`extendible_intI3_forces_iterPow_tail_barrier`** (End-to-End Corollary) &
   **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section ExtendibleIntI3IterPowTailBarrierCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Definitions — Tail Interval `(κ, δ)` and Iterated Powerset `P^n(X)` -/

/-- The open-left ordinal interval `(κ, δ) = {ξ ∈ δ | κ ∈ ξ}`. -/
def tailInterval (κ δ : V) : V :=
  sep δ (fun ξ => κ ∈ ξ)

theorem mem_tailInterval {κ δ ξ : V} :
    ξ ∈ tailInterval κ δ ↔ ξ ∈ δ ∧ κ ∈ ξ :=
  mem_sep (by definable)

/-- Finite iterated powerset `P^n(X)`. -/
def iterPow : Nat → V → V
  | 0, X => X
  | n + 1, X => pow (iterPow n X)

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

private theorem elementary_fun_unique_img {H r D R F : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hDM : D ∈ vRank H) (hRM : R ∈ vRank H) (hFM : F ∈ vRank H)
    (hFfun : IsFun F D R) :
    ∀ x y₁ y₂, x ∈ app r D → y₁ ∈ app r R → y₂ ∈ app r R →
      op x y₁ ∈ app r F → op x y₂ ∈ app r F → y₁ = y₂ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  let φUniq : Formula (Fin 3) :=
    .all (.imp (.mem none (some (0 : Fin 3)))
      (.all (.imp (.mem none (some (some (1 : Fin 3))))
        (.all (.imp (.mem none (some (some (some (1 : Fin 3)))))
          (.imp (isOpMemFormula (some (some none)) (some none) (some (some (some (2 : Fin 3)))))
            (.imp (isOpMemFormula (some (some none)) none (some (some (some (2 : Fin 3)))))
              (.eq (some none) none))))))))
  let env : Fin 3 → V := fun | ⟨0, _⟩ => D | ⟨1, _⟩ => R | ⟨2, _⟩ => F
  have hsrc : φUniq.sat (vRank H) env := fun x hxM => by
    simp only [Formula.sat_imp]
    intro hxD y₁ hy₁M
    simp only [Formula.sat_imp]
    intro _ y₂ hy₂M
    simp only [Formula.sat_imp]
    intro _ h1 h2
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
  have himg := (er.2 φUniq env
    (fun | ⟨0, _⟩ => hDM | ⟨1, _⟩ => hRM | ⟨2, _⟩ => hFM)).mp hsrc
  intro x y₁ y₂ hx hy₁ hy₂ hop1 hop2
  have hxM : x ∈ vRank H := hTH _ (er.1.app hDM) x hx
  have hy₁M : y₁ ∈ vRank H := hTH _ (er.1.app hRM) y₁ hy₁
  have hy₂M : y₂ ∈ vRank H := hTH _ (er.1.app hRM) y₂ hy₂
  have hi := himg x hxM
  simp only [Formula.sat_imp] at hi
  have hi1 := hi hx y₁ hy₁M
  simp only [Formula.sat_imp] at hi1
  have hi2 := hi1 hy₁ y₂ hy₂M
  simp only [Formula.sat_imp] at hi2
  exact hi2 hy₂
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

/-! ## Section 3: Theorem 1 — Iterated-Powerset Pointwise Fixity on `(κ, δ)` -/

/-- **Theorem 1 (`extendible_intI3_iterPow_tail_pointwise_fixed`)**:
In pure `ZF` (**zero `AC`, zero `DC`, zero `WO`**): for every ordinal `δ` with `κ ∈ δ ∧ δ ∈ γ`
and every `n : Nat`:
(a) `iterPow n (tailInterval κ δ) ∈ vRank H`,
(b) `app r₀ (iterPow n (tailInterval κ δ)) = iterPow n (tailInterval κ δ)`, and
(c) **Pointwise Fixity**: `∀ X, X ∈ iterPow n (tailInterval κ δ) → app r₀ X = X`. -/
theorem extendible_intI3_iterPow_tail_pointwise_fixed {H r₀ κ γ δ : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hκδ : κ ∈ δ) (hδγ : δ ∈ γ) :
    ∀ n : Nat,
      iterPow n (tailInterval κ δ) ∈ vRank H ∧
      app r₀ (iterPow n (tailInterval κ δ)) = iterPow n (tailInterval κ δ) ∧
      (∀ X, X ∈ iterPow n (tailInterval κ δ) → app r₀ X = X) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  have oγ : Ord γ := oH.mem hγH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hκγ)
  have hδM : δ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hδγ)
  have hfixδ : app r₀ δ = δ := hbtw_fix δ hκδ hδγ
  intro n
  induction n with
  | zero =>
    have htM : tailInterval κ δ ∈ vRank H :=
      subset_mem_vRank_of_mem oH hδM (fun _ h => (mem_tailInterval.mp h).1)
    have hfix_t : app r₀ (tailInterval κ δ) = tailInterval κ δ := by
      have h := elementary_maps_tailInterval cH er₀ hκM hδM
      rwa [hfixκ, hfixδ] at h
    have hpt_t : ∀ X, X ∈ tailInterval κ δ → app r₀ X = X := fun X hX => by
      obtain ⟨hXδ, hκX⟩ := mem_tailInterval.mp hX
      exact hbtw_fix X hκX (oγ.1 δ hδγ X hXδ)
    exact ⟨htM, hfix_t, hpt_t⟩
  | succ n ih =>
    obtain ⟨hAM, hfixA, hptA⟩ := ih
    have hpM : pow (iterPow n (tailInterval κ δ)) ∈ vRank H :=
      pow_mem_vRank_limit hlimH hAM
    have hfix_p : app r₀ (pow (iterPow n (tailInterval κ δ))) =
        pow (iterPow n (tailInterval κ δ)) := by
      have h := elementary_maps_pow cH er₀ hAM
      rwa [hfixA] at h
    have hpt_p : ∀ X, X ∈ pow (iterPow n (tailInterval κ δ)) → app r₀ X = X := by
      intro X hX
      have hX_sub : X ⊆ iterPow n (tailInterval κ δ) := mem_pow.mp hX
      have hXM : X ∈ vRank H := subset_mem_vRank_of_mem oH hAM hX_sub
      have hrX_sub : app r₀ X ⊆ iterPow n (tailInterval κ δ) := by
        have h := elementary_maps_subset cH er₀ hXM hAM hX_sub
        rwa [hfixA] at h
      exact ext fun y => by
        constructor
        · intro hy
          have hyA : y ∈ iterPow n (tailInterval κ δ) := hrX_sub y hy
          have hyM : y ∈ vRank H := hTH _ hAM y hyA
          have hfixy : app r₀ y = y := hptA y hyA
          exact (er₀.toElemEmb.preserves hyM hXM).mpr (by rwa [hfixy])
        · intro hy
          have hyA : y ∈ iterPow n (tailInterval κ δ) := hX_sub y hy
          have hyM : y ∈ vRank H := hTH _ hAM y hyA
          have hfixy : app r₀ y = y := hptA y hyA
          have h := (er₀.toElemEmb.preserves hyM hXM).mp hy
          rwa [hfixy] at h
    exact ⟨hpM, hfix_p, hpt_p⟩

/-! ## Section 4: Theorem 2 — Tail-Strong-Limit Boundedness `P^n((κ, δ)) → γ` -/

/-- **Theorem 2 (`extendible_intI3_iterPow_tail_maps_into_gamma_bounded`)**:
In pure `ZF` (**zero `AC`, zero `r₀`-fixedness assumption on `f`**): for every ordinal `δ` with
`κ ∈ δ ∧ δ ∈ γ`, every `n : Nat`, and every function `f ∈ vRank H` with
`IsFun f (iterPow n (tailInterval κ δ)) γ`, `f` is strictly bounded below `γ`:
`∃ β, β ∈ γ ∧ ∀ X, X ∈ iterPow n (tailInterval κ δ) → app f X ∈ β`. -/
theorem extendible_intI3_iterPow_tail_maps_into_gamma_bounded {H r₀ κ γ δ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hκδ : κ ∈ δ) (hδγ : δ ∈ γ)
    (n : Nat)
    (hfM : f ∈ vRank H)
    (hffun : IsFun f (iterPow n (tailInterval κ δ)) γ) :
    ∃ β, β ∈ γ ∧ ∀ X, X ∈ iterPow n (tailInterval κ δ) → app f X ∈ β := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  have hγM : γ ∈ vRank H := ord_mem_vRank oH hγH
  obtain ⟨hDM, hfixD, hptD⟩ :=
    extendible_intI3_iterPow_tail_pointwise_fixed
      cH er₀ hfixκ hκγ hγH hbtw_fix hκδ hδγ n
  have huniq_img := elementary_fun_unique_img cH er₀ hDM hγM hfM hffun
  -- Formula asserting: ∃ β ∈ γ, ∀ X ∈ D, ∀ y ∈ γ, op X y ∈ f → y ∈ β
  let φBdd : Formula (Fin 3) :=
    .ex (.and (.mem none (some (1 : Fin 3)))
      (.all (.imp (.mem none (some (some (0 : Fin 3))))
        (.all (.imp (.mem none (some (some (some (1 : Fin 3)))))
          (.imp (isOpMemFormula (some none) none (some (some (some (2 : Fin 3)))))
            (.mem none (some (some none)))))))))
  let env : Fin 3 → V :=
    fun | ⟨0, _⟩ => iterPow n (tailInterval κ δ) | ⟨1, _⟩ => γ | ⟨2, _⟩ => f
  -- Witness `β := γ ∈ app r₀ γ` in the image `vRank H`
  have himg_sat : φBdd.sat (vRank H) (fun i => app r₀ (env i)) := by
    refine (sat_ex_local _ _).mpr ⟨γ, hγM, hγlt, fun X hXM => ?_⟩
    simp only [Formula.sat_imp]
    intro hXD y hyM
    simp only [Formula.sat_imp]
    intro hyrγ hop_sat
    have hXD' : X ∈ iterPow n (tailInterval κ δ) := by
      simp only [Formula.sat, extendEnv, env] at hXD
      rwa [hfixD] at hXD
    have hfixX : app r₀ X = X := hptD X hXD'
    have hfX_γ : app f X ∈ γ := hffun.app hXD'
    have hfXM : app f X ∈ vRank H := hTH _ hγM _ hfX_γ
    have hrfX_γ : app r₀ (app f X) ∈ γ :=
      app_r0_lt_gamma_of_mem_gamma cH er₀ oκ hfixκ hκγ hγH hbtw_fix hfX_γ
    have hrfX_rγ : app r₀ (app f X) ∈ app r₀ γ :=
      (er₀.toElemEmb.preserves hfXM hγM).mp hfX_γ
    have hop_img : op X y ∈ app r₀ f :=
      (isOpMemFormula_sat hTH _ _ _ _
        (up_mem_vRank_limit hlimH hXM hXM)
        (up_mem_vRank_limit hlimH hXM hyM)
        (op_mem_vRank_limit hlimH hXM hyM)).mp hop_sat
    have hop_fX : op X (app r₀ (app f X)) ∈ app r₀ f := by
      have h := elementary_op_mem cH er₀ hXM hfXM hfM (hffun.op_mem.mpr ⟨hXD', rfl⟩)
      rwa [hfixX] at h
    have hyeq : y = app r₀ (app f X) :=
      huniq_img X y (app r₀ (app f X)) hXD hyrγ hrfX_rγ hop_img hop_fX
    rwa [hyeq]
  have hsrc_sat : φBdd.sat (vRank H) env :=
    (er₀.2 φBdd env (fun | ⟨0, _⟩ => hDM | ⟨1, _⟩ => hγM | ⟨2, _⟩ => hfM)).mpr himg_sat
  obtain ⟨β, _, hβγ, hβbdd⟩ := (sat_ex_local _ _).mp hsrc_sat
  refine ⟨β, hβγ, fun X hXD => ?_⟩
  have hXM : X ∈ vRank H := hTH _ hDM X hXD
  have hfX_γ : app f X ∈ γ := hffun.app hXD
  have hfXM : app f X ∈ vRank H := hTH _ hγM _ hfX_γ
  have hb := hβbdd X hXM
  simp only [Formula.sat_imp] at hb
  have hb' := hb hXD (app f X) hfXM
  simp only [Formula.sat_imp] at hb'
  exact hb' hfX_γ ((isOpMemFormula_sat hTH (some none) none (some (some (some (2 : Fin 3))))
    (extendEnv (extendEnv (extendEnv env β) X) (app f X))
    (up_mem_vRank_limit hlimH hXM hXM)
    (up_mem_vRank_limit hlimH hXM hfXM)
    (op_mem_vRank_limit hlimH hXM hfXM)).mpr (hffun.op_mem.mpr ⟨hXD, rfl⟩))

/-! ## Section 5: Theorem 3 — No Cofinal or Surjective Map `P^n((κ, δ)) → γ` -/

/-- **Theorem 3 (`no_cofinal_or_surjective_map_from_iterPow_tail_onto_gamma`, `⊢ False`)**:
In pure `ZF`: for every ordinal `δ` with `κ ∈ δ ∧ δ ∈ γ`, every `n : Nat`, and every function
`f ∈ vRank H` with `IsFun f (iterPow n (tailInterval κ δ)) γ`:
(a) `f` cannot be cofinal in `γ`, and
(b) `f` cannot be surjective onto `γ`. -/
theorem no_cofinal_or_surjective_map_from_iterPow_tail_onto_gamma {H r₀ κ γ δ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hκδ : κ ∈ δ) (hδγ : δ ∈ γ)
    (n : Nat)
    (hfM : f ∈ vRank H)
    (hffun : IsFun f (iterPow n (tailInterval κ δ)) γ) :
    ((∀ α, α ∈ γ → ∃ X, X ∈ iterPow n (tailInterval κ δ) ∧ α ∈ app f X) → False) ∧
    ((∀ β, β ∈ γ → ∃ X, X ∈ iterPow n (tailInterval κ δ) ∧ app f X = β) → False) := by
  obtain ⟨β, hβγ, hbdd⟩ :=
    extendible_intI3_iterPow_tail_maps_into_gamma_bounded
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ n hfM hffun
  constructor
  · intro hcof
    obtain ⟨X, hXD, hβlt⟩ := hcof β hβγ
    have hlt := hbdd X hXD
    have oγ : Ord γ := cH.ord.mem hγH
    exact mem_not_self β ((oγ.mem (hffun.app hXD)).1 β hβlt (app f X) hlt |> fun _ =>
      (oγ.mem hβγ).1 (app f X) hlt β hβlt)
  · intro hsurj
    obtain ⟨X, hXD, hfeq⟩ := hsurj β hβγ
    have hlt := hbdd X hXD
    rw [hfeq] at hlt
    exact mem_not_self β hlt

/-! ## Section 6: End-to-End Corollary from `ChoicelessExtendible κ + IsIntElem (vRank κ) q` -/

/-- **End-to-End Corollary (`extendible_intI3_forces_iterPow_tail_barrier`)**:
Under `ChoicelessExtendible κ + IsIntElem (vRank κ) q` (pure `ZF`, zero `AC`), for every ordinal
`β` there exist `H, r₀, c₀, γ` with `ClosedRank H`, `β ∈ H`, `ketonenSup κ ∈ H`,
`c₀ ∈ κ ∈ γ ∈ ketonenSup κ`, `IsLimitOrd γ`, `γ ∈ app r₀ γ`, and for every `δ ∈ (κ, γ)` and
every `n : Nat`:
1. `iterPow n (tailInterval κ δ) ∈ vRank H`, fixed by `r₀`, and pointwise fixed by `r₀`;
2. every `f ∈ vRank H` with `IsFun f (iterPow n (tailInterval κ δ)) γ` is strictly bounded below `γ`;
3. no `f ∈ vRank H` with `IsFun f (iterPow n (tailInterval κ δ)) γ` is cofinal in or surjective onto `γ`. -/
theorem extendible_intI3_forces_iterPow_tail_barrier {κ q c β : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (oβ : Ord β) :
    ∃ H r₀ c₀ γ,
      ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
      Elementary (vRank H) r₀ ∧
      CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
      κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
      IsLimitOrd γ ∧
      (∀ δ, κ ∈ δ → δ ∈ γ → ∀ n : Nat,
        iterPow n (tailInterval κ δ) ∈ vRank H ∧
        app r₀ (iterPow n (tailInterval κ δ)) = iterPow n (tailInterval κ δ) ∧
        (∀ X, X ∈ iterPow n (tailInterval κ δ) → app r₀ X = X)) ∧
      (∀ δ f, κ ∈ δ → δ ∈ γ → ∀ n : Nat,
        f ∈ vRank H → IsFun f (iterPow n (tailInterval κ δ)) γ →
        ∃ μ, μ ∈ γ ∧ ∀ X, X ∈ iterPow n (tailInterval κ δ) → app f X ∈ μ) ∧
      (∀ δ f, κ ∈ δ → δ ∈ γ → ∀ n : Nat,
        f ∈ vRank H → IsFun f (iterPow n (tailInterval κ δ)) γ →
        ((∀ α, α ∈ γ → ∃ X, X ∈ iterPow n (tailInterval κ δ) ∧ α ∈ app f X) → False) ∧
        ((∀ μ, μ ∈ γ → ∃ X, X ∈ iterPow n (tailInterval κ δ) ∧ app f X = μ) → False)) := by
  obtain ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, _, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    extendible_intI3_forces_VketonenSup_elem he hq cqc hcκ oβ
  have oκ : Ord κ := (cH.ord.mem hγH).mem hκγ
  refine ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, cr₀, hc₀κ, hκγ, hγKS, hγH, hγlt,
    (extendible_intI3_gamma_is_limit_and_no_tail_surjection_onto_gamma
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix).1,
    fun δ hκδ hδγ n =>
      extendible_intI3_iterPow_tail_pointwise_fixed
        cH er₀ hfixκ hκγ hγH hbtw_fix hκδ hδγ n,
    fun δ f hκδ hδγ n hfM hffun =>
      extendible_intI3_iterPow_tail_maps_into_gamma_bounded
        cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ n hfM hffun,
    fun δ f hκδ hδγ n hfM hffun =>
      no_cofinal_or_surjective_map_from_iterPow_tail_onto_gamma
        cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ n hfM hffun⟩

/-! ## Section 7: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.extendible_intI3_iterPow_tail_pointwise_fixed
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ δ : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      app r₀ κ = κ →
      κ ∈ γ → γ ∈ H →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      κ ∈ δ → δ ∈ γ →
      ∀ n : Nat,
        iterPow n (tailInterval κ δ) ∈ vRank H ∧
        app r₀ (iterPow n (tailInterval κ δ)) = iterPow n (tailInterval κ δ) ∧
        (∀ X, X ∈ iterPow n (tailInterval κ δ) → app r₀ X = X) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ cH er₀ hfixκ hκγ hγH hbtw_fix hκδ hδγ n =>
    Bk.extendible_intI3_iterPow_tail_pointwise_fixed
      cH er₀ hfixκ hκγ hγH hbtw_fix hκδ hδγ n

theorem ModelsZFAxioms.extendible_intI3_iterPow_tail_maps_into_gamma_bounded
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ δ f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      κ ∈ δ → δ ∈ γ →
      ∀ n : Nat,
        f ∈ vRank H →
        IsFun f (iterPow n (tailInterval κ δ)) γ →
        ∃ β, β ∈ γ ∧ ∀ X, X ∈ iterPow n (tailInterval κ δ) → app f X ∈ β :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ n hfM hffun =>
    Bk.extendible_intI3_iterPow_tail_maps_into_gamma_bounded
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ n hfM hffun

theorem ModelsZFAxioms.no_cofinal_or_surjective_map_from_iterPow_tail_onto_gamma
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ δ f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      κ ∈ δ → δ ∈ γ →
      ∀ n : Nat,
        f ∈ vRank H →
        IsFun f (iterPow n (tailInterval κ δ)) γ →
        ((∀ α, α ∈ γ → ∃ X, X ∈ iterPow n (tailInterval κ δ) ∧ α ∈ app f X) → False) ∧
        ((∀ β, β ∈ γ → ∃ X, X ∈ iterPow n (tailInterval κ δ) ∧ app f X = β) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ n hfM hffun =>
    Bk.no_cofinal_or_surjective_map_from_iterPow_tail_onto_gamma
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ n hfM hffun

theorem ModelsZFAxioms.extendible_intI3_forces_iterPow_tail_barrier
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c β : V,
      ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      Ord β →
      ∃ H r₀ c₀ γ,
        ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
        Elementary (vRank H) r₀ ∧
        CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
        κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
        IsLimitOrd γ ∧
        (∀ δ, κ ∈ δ → δ ∈ γ → ∀ n : Nat,
          iterPow n (tailInterval κ δ) ∈ vRank H ∧
          app r₀ (iterPow n (tailInterval κ δ)) = iterPow n (tailInterval κ δ) ∧
          (∀ X, X ∈ iterPow n (tailInterval κ δ) → app r₀ X = X)) ∧
        (∀ δ f, κ ∈ δ → δ ∈ γ → ∀ n : Nat,
          f ∈ vRank H → IsFun f (iterPow n (tailInterval κ δ)) γ →
          ∃ μ, μ ∈ γ ∧ ∀ X, X ∈ iterPow n (tailInterval κ δ) → app f X ∈ μ) ∧
        (∀ δ f, κ ∈ δ → δ ∈ γ → ∀ n : Nat,
          f ∈ vRank H → IsFun f (iterPow n (tailInterval κ δ)) γ →
          ((∀ α, α ∈ γ → ∃ X, X ∈ iterPow n (tailInterval κ δ) ∧ α ∈ app f X) → False) ∧
          ((∀ μ, μ ∈ γ → ∃ X, X ∈ iterPow n (tailInterval κ δ) ∧ app f X = μ) → False)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_forces_iterPow_tail_barrier he hq cqc hcκ oβ

end ExtendibleIntI3IterPowTailBarrierCliff
end
end Bk
