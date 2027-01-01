import ExtendibleIntI3UltrafilterCompletenessAndTowerCliff

/-!
# Wave 85 Gen-195 (`LW-593`, Track XXIII — 320-Module Milestone Wave):
# Pure-`ZF` Unconditional Forbidden Cofinality Gap `(κ, γ)` for the Second Critical Point
# `γ ∈ (κ, ketonenSup κ)` — ZERO `AC`, ZERO `r₀`-Fixedness!

Built directly on `ExtendibleIntI3UltrafilterCompletenessAndTowerCliff` (Wave 84 Gen-194)
over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless `ZF`
(**zero `AC`, zero `DC`, zero `WO`, zero `r₀`-fixedness on `f`, zero toy wrapper structures**).

## Main Theorems
1. **`extendible_intI3_tail_interval_maps_into_gamma_bounded`** (Theorem 1):
   For every ordinal `δ` with `κ ∈ δ` and `δ ∈ γ`, and every function `f ∈ vRank H` with
   `IsFun f δ γ` (zero `r₀`-fixedness assumption on `f`), `f` restricted to `(κ, δ)` is
   strictly bounded below `γ`:
   `∃ β, β ∈ γ ∧ ∀ j, κ ∈ j → j ∈ δ → app f j ∈ β`.
2. **`extendible_intI3_cofinal_in_gamma_already_cofinal_on_kappa`**,
   **`extendible_intI3_cofinal_in_gamma_already_cofinal_on_succ_kappa`**, &
   **`no_extendible_intI3_with_gamma_cofinality_strictly_between_kappa_and_gamma`** (`⊢ False`)
   (Theorem 2):
   - Every cofinal map `f ∈ vRank H` with `IsFun f δ γ` (`δ ∈ γ`) is already cofinal on
     `{i ∈ δ | i ∈ κ}` (and hence also on `{i ∈ δ | i ⊆ κ}`).
   - No ordinal `δ` strictly between `κ` and `γ` (`κ ∈ δ ∧ δ ∈ γ`) can be the least ordinal
     admitting a cofinal map `f ∈ vRank H` into `γ` (`⊢ False`).
   - Thus unconditionally in pure `ZF`, either `γ` is regular in `vRank H` or `γ` admits a
     cofinal map from `κ` (while `cf(γ) ≥ c₀` by Wave 84).
3. **`extendible_intI3_gamma_is_limit_and_no_tail_surjection_onto_gamma`** (`⊢ False`) (Theorem 3):
   - `IsLimitOrd γ` (`Ord γ ∧ ∅ ∈ γ ∧ ∀ α ∈ γ, succ α ∈ γ`).
   - For every `δ` with `κ ∈ δ ∧ δ ∈ γ` and every `f ∈ vRank H` with `IsFun f δ γ`,
     `f` restricted to `(κ, δ)` cannot be surjective onto `γ`.
4. **`extendible_intI3_forces_gamma_cofinality_gap`** (End-to-End Corollary) &
   **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section ExtendibleIntI3GammaCofinalityGapCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Local First-Order Elementarity & Set-Operation Helpers -/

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

private theorem elementary_maps_succ {H r x : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hxM : x ∈ vRank H) (hsM : succ x ∈ vRank H) :
    app r (succ x) = succ (app r x) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  let φSucc : Formula (Fin 2) :=
    .all (.and
      (.imp (.mem none (some (0 : Fin 2))) (.or (.mem none (some (1 : Fin 2))) (.eq none (some (1 : Fin 2)))))
      (.imp (.or (.mem none (some (1 : Fin 2))) (.eq none (some (1 : Fin 2)))) (.mem none (some (0 : Fin 2)))))
  let env : Fin 2 → V := fun | ⟨0, _⟩ => succ x | ⟨1, _⟩ => x
  have hsrc : φSucc.sat (vRank H) env := fun z _ => by
    simp only [Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv, env]
    exact ⟨fun hz => mem_succ.mp hz, fun hz => mem_succ.mpr hz⟩
  have himg := (er.2 φSucc env (fun | ⟨0, _⟩ => hsM | ⟨1, _⟩ => hxM)).mp hsrc
  exact ext fun z => by
    constructor
    · intro hz
      have hzM : z ∈ vRank H := hTH _ (er.1.app hsM) z hz
      have hi := himg z hzM
      simp only [Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv, env] at hi
      exact mem_succ.mpr (hi.1 hz)
    · intro hz
      have hzM : z ∈ vRank H := by
        rcases mem_succ.mp hz with h | rfl
        · exact hTH _ (er.1.app hxM) z h
        · exact er.1.app hxM
      have hi := himg z hzM
      simp only [Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv, env] at hi
      exact hi.2 (mem_succ.mp hz)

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

private theorem ord_max_mem {γ a b : V} (oγ : Ord γ) (ha : a ∈ γ) (hb : b ∈ γ) :
    un (up a b) ∈ γ ∧ (a = un (up a b) ∨ a ∈ un (up a b)) ∧ (b = un (up a b) ∨ b ∈ un (up a b)) := by
  rcases (oγ.mem ha).trichotomy (oγ.mem hb) with hlt | heq | hgt
  · have heq_un : un (up a b) = b := ext fun z => by
      constructor
      · intro hz
        obtain ⟨x, hx, hzx⟩ := mem_un.mp hz
        rcases mem_up.mp hx with hx_a | hx_b
        · rw [hx_a] at hzx; exact (oγ.mem hb).1 a hlt z hzx
        · rw [hx_b] at hzx; exact hzx
      · intro hz
        exact mem_un.mpr ⟨b, mem_up.mpr (Or.inr rfl), hz⟩
    rw [heq_un]
    exact ⟨hb, Or.inr hlt, Or.inl rfl⟩
  · have heq_un : un (up a b) = a := ext fun z => by
      constructor
      · intro hz
        obtain ⟨x, hx, hzx⟩ := mem_un.mp hz
        rcases mem_up.mp hx with hx_a | hx_b
        · rw [hx_a] at hzx; exact hzx
        · rw [hx_b] at hzx; exact heq ▸ hzx
      · intro hz
        exact mem_un.mpr ⟨a, mem_up.mpr (Or.inl rfl), hz⟩
    rw [heq_un]
    exact ⟨ha, Or.inl rfl, Or.inl heq.symm⟩
  · have heq_un : un (up a b) = a := ext fun z => by
      constructor
      · intro hz
        obtain ⟨x, hx, hzx⟩ := mem_un.mp hz
        rcases mem_up.mp hx with hx_a | hx_b
        · rw [hx_a] at hzx; exact hzx
        · rw [hx_b] at hzx; exact (oγ.mem ha).1 b hgt z hzx
      · intro hz
        exact mem_un.mpr ⟨a, mem_up.mpr (Or.inl rfl), hz⟩
    rw [heq_un]
    exact ⟨ha, Or.inl rfl, Or.inr hgt⟩

private theorem restrict_fun_mem_vRank {H f D D' R : V}
    (cH : ClosedRank H) (hfM : f ∈ vRank H) (hffun : IsFun f D R)
    (hD'sub : D' ⊆ D) :
    ∃ g, g ∈ vRank H ∧ IsFun g D' R ∧ ∀ i, i ∈ D' → app g i = app f i := by
  let g := graph D' (app f)
  have hsub : g ⊆ f := fun p hp => by
    obtain ⟨i, hiD', rfl⟩ := (mem_graph (by definable)).mp hp
    exact hffun.op_mem.mpr ⟨hD'sub i hiD', rfl⟩
  have hgM : g ∈ vRank H := by
    have oH : Ord H := cH.ord
    obtain ⟨α, hαH, hfα⟩ := (mem_vRank_iff oH).mp hfM
    exact (mem_vRank_iff oH).mpr ⟨α, hαH, fun z hz => hfα z (hsub z hz)⟩
  have hgfun : IsFun g D' R := isFun_graph (by definable) (fun i hi => hffun.app (hD'sub i hi))
  have hgeval : ∀ i, i ∈ D' → app g i = app f i := fun i hi => app_graph (by definable) hi
  exact ⟨g, hgM, hgfun, hgeval⟩

/-! ## Section 2: Theorem 1 — Pure-`ZF` Tail-Interval Boundedness -/

/-- **Theorem 1 (`extendible_intI3_tail_interval_maps_into_gamma_bounded`)**:
In pure `ZF` (**zero `r₀`-fixedness assumption on `f`**): for every ordinal `δ` with
`κ ∈ δ` and `δ ∈ γ`, and every function `f ∈ vRank H` with `IsFun f δ γ`, the restriction of
`f` to the tail interval `(κ, δ)` is strictly bounded below `γ`. -/
theorem extendible_intI3_tail_interval_maps_into_gamma_bounded {H r₀ κ γ δ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hκδ : κ ∈ δ) (hδγ : δ ∈ γ)
    (hfM : f ∈ vRank H)
    (hffun : IsFun f δ γ) :
    ∃ β, β ∈ γ ∧ ∀ j, κ ∈ j → j ∈ δ → app f j ∈ β := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  have oγ : Ord γ := oH.mem hγH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hκγ)
  have hδM : δ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hδγ)
  have hγM : γ ∈ vRank H := ord_mem_vRank oH hγH
  have hfixδ : app r₀ δ = δ := hbtw_fix δ hκδ hδγ
  have huniq_img := elementary_fun_unique_img cH er₀ hδM hγM hfM hffun
  -- Formula asserting: ∃ β ∈ γ, ∀ j, κ ∈ j → j ∈ δ → ∀ y ∈ γ, op j y ∈ f → y ∈ β
  let φTailBdd : Formula (Fin 4) :=
    .ex (.and (.mem none (some (2 : Fin 4)))
      (.all (.imp (.mem (some (some (0 : Fin 4))) none)
        (.imp (.mem none (some (some (1 : Fin 4))))
          (.all (.imp (.mem none (some (some (some (2 : Fin 4)))))
            (.imp (isOpMemFormula (some none) none (some (some (some (3 : Fin 4)))))
              (.mem none (some (some none))))))))))
  let env : Fin 4 → V :=
    fun | ⟨0, _⟩ => κ | ⟨1, _⟩ => δ | ⟨2, _⟩ => γ | ⟨3, _⟩ => f
  -- Witness `β := γ ∈ app r₀ γ` in the image `vRank H`
  have himg_sat : φTailBdd.sat (vRank H) (fun i => app r₀ (env i)) := by
    refine (sat_ex_local _ _).mpr ⟨γ, hγM, hγlt, fun j hjM => ?_⟩
    simp only [Formula.sat_imp]
    intro hκj hjδ y hyM
    simp only [Formula.sat_imp]
    intro hyrγ hop_sat
    have hκj' : κ ∈ j := by
      simp only [Formula.sat, extendEnv, env] at hκj
      rwa [hfixκ] at hκj
    have hjδ' : j ∈ δ := by
      simp only [Formula.sat, extendEnv, env] at hjδ
      rwa [hfixδ] at hjδ
    have hjγ : j ∈ γ := oγ.1 δ hδγ j hjδ'
    have hfixj : app r₀ j = j := hbtw_fix j hκj' hjγ
    have hfj_γ : app f j ∈ γ := hffun.app hjδ'
    have hfjM : app f j ∈ vRank H := hTH _ hγM _ hfj_γ
    have hrfj_γ : app r₀ (app f j) ∈ γ :=
      app_r0_lt_gamma_of_mem_gamma cH er₀ oκ hfixκ hκγ hγH hbtw_fix hfj_γ
    have hrfj_rγ : app r₀ (app f j) ∈ app r₀ γ :=
      (er₀.toElemEmb.preserves hfjM hγM).mp hfj_γ
    have hop_img : op j y ∈ app r₀ f :=
      (isOpMemFormula_sat hTH _ _ _ _
        (up_mem_vRank_limit hlimH hjM hjM)
        (up_mem_vRank_limit hlimH hjM hyM)
        (op_mem_vRank_limit hlimH hjM hyM)).mp hop_sat
    have hop_fj : op j (app r₀ (app f j)) ∈ app r₀ f := by
      have h := elementary_op_mem cH er₀ hjM hfjM hfM (hffun.op_mem.mpr ⟨hjδ', rfl⟩)
      rwa [hfixj] at h
    have hyeq : y = app r₀ (app f j) :=
      huniq_img j y (app r₀ (app f j)) hjδ hyrγ hrfj_rγ hop_img hop_fj
    rwa [hyeq]
  have hsrc_sat : φTailBdd.sat (vRank H) env :=
    (er₀.2 φTailBdd env (fun
      | ⟨0, _⟩ => hκM | ⟨1, _⟩ => hδM | ⟨2, _⟩ => hγM | ⟨3, _⟩ => hfM)).mpr himg_sat
  obtain ⟨β, _, hβγ, hβbdd⟩ := (sat_ex_local _ _).mp hsrc_sat
  refine ⟨β, hβγ, fun j hκj hjδ => ?_⟩
  have hjM : j ∈ vRank H := hTH _ hδM j hjδ
  have hfj_γ : app f j ∈ γ := hffun.app hjδ
  have hfjM : app f j ∈ vRank H := hTH _ hγM _ hfj_γ
  have hb := hβbdd j hjM
  simp only [Formula.sat_imp] at hb
  have hb' := hb hκj hjδ (app f j) hfjM
  simp only [Formula.sat_imp] at hb'
  exact hb' hfj_γ ((isOpMemFormula_sat hTH (some none) none (some (some (some (3 : Fin 4))))
    (extendEnv (extendEnv (extendEnv env β) j) (app f j))
    (up_mem_vRank_limit hlimH hjM hjM)
    (up_mem_vRank_limit hlimH hjM hfjM)
    (op_mem_vRank_limit hlimH hjM hfjM)).mpr (hffun.op_mem.mpr ⟨hjδ, rfl⟩))

/-! ## Section 3: Theorem 2 — Forbidden Cofinality Gap `(κ, γ)` in Pure `ZF` -/

/-- **Theorem 2a (`extendible_intI3_cofinal_in_gamma_already_cofinal_on_kappa`)**:
For every ordinal `δ ∈ γ` and every cofinal map `f ∈ vRank H` with `IsFun f δ γ`
(**zero `r₀`-fixedness assumption on `f`**), `f` is already cofinal on `{i ∈ δ | i ∈ κ}`! -/
theorem extendible_intI3_cofinal_in_gamma_already_cofinal_on_kappa {H r₀ κ γ δ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hδγ : δ ∈ γ)
    (hfM : f ∈ vRank H)
    (hffun : IsFun f δ γ)
    (hcof : ∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ α ∈ app f i) :
    ∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ i ∈ κ ∧ α ∈ app f i := by
  have oγ : Ord γ := cH.ord.mem hγH
  have oδ : Ord δ := oγ.mem hδγ
  intro α hαγ
  rcases oδ.trichotomy oκ with hδκ | rfl | hκδ
  · obtain ⟨i, hiδ, hαlt⟩ := hcof α hαγ
    exact ⟨i, hiδ, oκ.1 δ hδκ i hiδ, hαlt⟩
  · obtain ⟨i, hiκ, hαlt⟩ := hcof α hαγ
    exact ⟨i, hiκ, hiκ, hαlt⟩
  · obtain ⟨β, hβγ, hbdd⟩ :=
      extendible_intI3_tail_interval_maps_into_gamma_bounded
        cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ hfM hffun
    have hfk_γ : app f κ ∈ γ := hffun.app hκδ
    have le_trans : ∀ {x y z : V}, z ∈ γ → (x = y ∨ x ∈ y) → y ∈ z → x ∈ z := by
      intro x y z hz hxy hyz
      rcases hxy with rfl | hlt
      · exact hyz
      · exact (oγ.mem hz).1 y hyz x hlt
    have le_lt_of_le_le : ∀ {x y z w : V}, w ∈ γ → (x = y ∨ x ∈ y) → (y = z ∨ y ∈ z) → z ∈ w → x ∈ w := by
      intro x y z w hw hxy hyz hzw
      exact le_trans hw hxy (le_trans hw hyz hzw)
    obtain ⟨hα'_γ, hα_le, hβ_le⟩ := ord_max_mem oγ hαγ hβγ
    obtain ⟨hα''_γ, hα'_le, hfk_le⟩ := ord_max_mem oγ hα'_γ hfk_γ
    obtain ⟨i, hiδ, hlt⟩ := hcof (un (up (un (up α β)) (app f κ))) hα''_γ
    have hiκ : i ∈ κ := by
      rcases (oδ.mem hiδ).trichotomy oκ with hltκ | heqκ | hgtκ
      · exact hltκ
      · exfalso
        rw [heqκ] at hlt
        exact mem_not_self _ (le_trans hfk_γ hfk_le hlt)
      · exfalso
        have hfi_β : app f i ∈ β := hbdd i hgtκ hiδ
        have hβ_lt : β ∈ app f i := le_lt_of_le_le (hffun.app hiδ) hβ_le hα'_le hlt
        exact mem_not_self _ ((oγ.mem (hffun.app hiδ)).1 β hβ_lt _ hfi_β)
    exact ⟨i, hiδ, hiκ, le_lt_of_le_le (hffun.app hiδ) hα_le hα'_le hlt⟩

/-- **Theorem 2a' (`extendible_intI3_cofinal_in_gamma_already_cofinal_on_succ_kappa`)**:
Immediate corollary: every cofinal map `f : δ → γ` (`δ ∈ γ`) is already cofinal on
`{i ∈ δ | i ⊆ κ}`. -/
theorem extendible_intI3_cofinal_in_gamma_already_cofinal_on_succ_kappa {H r₀ κ γ δ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hδγ : δ ∈ γ)
    (hfM : f ∈ vRank H)
    (hffun : IsFun f δ γ)
    (hcof : ∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ α ∈ app f i) :
    ∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ i ⊆ κ ∧ α ∈ app f i := by
  intro α hαγ
  obtain ⟨i, hiδ, hiκ, hlt⟩ :=
    extendible_intI3_cofinal_in_gamma_already_cofinal_on_kappa
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hδγ hfM hffun hcof α hαγ
  exact ⟨i, hiδ, oκ.1 i hiκ, hlt⟩

/-- **Theorem 2b (`no_extendible_intI3_with_gamma_cofinality_strictly_between_kappa_and_gamma`, `⊢ False`)**:
Unconditionally in pure `ZF`: NO ordinal `δ` strictly between `κ` and `γ` (`κ ∈ δ ∧ δ ∈ γ`)
can be the LEAST ordinal admitting a cofinal map `f ∈ vRank H` into `γ`! -/
theorem no_extendible_intI3_with_gamma_cofinality_strictly_between_kappa_and_gamma
    {H r₀ κ γ δ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hκδ : κ ∈ δ) (hδγ : δ ∈ γ)
    (hfM : f ∈ vRank H)
    (hffun : IsFun f δ γ)
    (hcof : ∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ α ∈ app f i)
    (hmin : ∀ δ' g, δ' ∈ δ → g ∈ vRank H → IsFun g δ' γ →
      ¬ (∀ α, α ∈ γ → ∃ i, i ∈ δ' ∧ α ∈ app g i)) :
    False := by
  have oγ : Ord γ := cH.ord.mem hγH
  have hκ_sub_δ : κ ⊆ δ := (oγ.mem hδγ).1 κ hκδ
  obtain ⟨g, hgM, hgfun, hgeval⟩ := restrict_fun_mem_vRank cH hfM hffun hκ_sub_δ
  have hgcof : ∀ α, α ∈ γ → ∃ i, i ∈ κ ∧ α ∈ app g i := by
    intro α hαγ
    obtain ⟨i, _, hiκ, hlt⟩ :=
      extendible_intI3_cofinal_in_gamma_already_cofinal_on_kappa
        cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hδγ hfM hffun hcof α hαγ
    exact ⟨i, hiκ, (hgeval i hiκ) ▸ hlt⟩
  exact hmin κ g hκδ hgM hgfun hgcof

/-! ## Section 4: Theorem 3 — `IsLimitOrd γ` and No Tail Surjection onto `γ` -/

/-- **Theorem 3 (`extendible_intI3_gamma_is_limit_and_no_tail_surjection_onto_gamma`)**:
In pure `ZF`:
1. `IsLimitOrd γ` (`Ord γ ∧ ∅ ∈ γ ∧ ∀ α ∈ γ, succ α ∈ γ`).
2. For every `δ` with `κ ∈ δ ∧ δ ∈ γ` and every `f ∈ vRank H` with `IsFun f δ γ`,
   `f` restricted to `(κ, δ)` cannot be surjective onto `γ`. -/
theorem extendible_intI3_gamma_is_limit_and_no_tail_surjection_onto_gamma
    {H r₀ κ γ : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) :
    IsLimitOrd γ ∧
    (∀ δ f, κ ∈ δ → δ ∈ γ → f ∈ vRank H → IsFun f δ γ →
      (∀ β, β ∈ γ → ∃ j, κ ∈ j ∧ j ∈ δ ∧ app f j = β) → False) := by
  have oH : Ord H := cH.ord
  have oγ : Ord γ := oH.mem hγH
  have hγM : γ ∈ vRank H := ord_mem_vRank oH hγH
  have hlimγ : IsLimitOrd γ := by
    refine ⟨oγ, ?_, ?_⟩
    · rcases oγ.trichotomy ord_empty with h | heq | hgt
      · exact (not_mem_empty γ h).elim
      · exact (not_mem_empty κ (heq ▸ hκγ)).elim
      · exact hgt
    · intro α hαγ
      have hsα_sub : succ α ⊆ γ := fun t ht => by
        rcases mem_succ.mp ht with h | rfl
        · exact oγ.1 α hαγ t h
        · exact hαγ
      exact Classical.byContradiction fun hns => by
        have hseq : succ α = γ :=
          Classical.byContradiction fun hne =>
            hns ((oγ.mem hαγ).succ.mem_of_subset_ne oγ hsα_sub hne)
        have hαM : α ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hαγ)
        rcases (oγ.mem hαγ).trichotomy oκ with hltκ | heqκ | hgtκ
        · have hsα_sub_κ : succ α ⊆ κ := fun t ht => by
            rcases mem_succ.mp ht with h | rfl
            · exact oκ.1 α hltκ t h
            · exact hltκ
          exact mem_not_self κ (hsα_sub_κ κ (hseq.symm ▸ hκγ))
        · have hfix_γ : app r₀ γ = γ := by
            rw [← hseq, elementary_maps_succ cH er₀ hαM (hseq.symm ▸ hγM), heqκ, hfixκ]
          rw [hfix_γ] at hγlt
          exact mem_not_self γ hγlt
        · have hfix_γ : app r₀ γ = γ := by
            rw [← hseq, elementary_maps_succ cH er₀ hαM (hseq.symm ▸ hγM), hbtw_fix α hgtκ hαγ]
          rw [hfix_γ] at hγlt
          exact mem_not_self γ hγlt
  refine ⟨hlimγ, fun δ f hκδ hδγ hfM hffun hsurj => ?_⟩
  obtain ⟨β, hβγ, hbdd⟩ :=
    extendible_intI3_tail_interval_maps_into_gamma_bounded
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ hfM hffun
  obtain ⟨j, hκj, hjδ, hfj_eq⟩ := hsurj β hβγ
  have hlt := hbdd j hκj hjδ
  rw [hfj_eq] at hlt
  exact mem_not_self β hlt

/-! ## Section 5: End-to-End Corollary from `ChoicelessExtendible κ + IsIntElem (vRank κ) q` -/

/-- **End-to-End Corollary (`extendible_intI3_forces_gamma_cofinality_gap`)**:
Under `ChoicelessExtendible κ + IsIntElem (vRank κ) q` (pure `ZF`, zero `AC`), for every ordinal
`β` there exist `H, r₀, c₀, γ` with `ClosedRank H`, `β ∈ H`, `ketonenSup κ ∈ H`,
`c₀ ∈ κ ∈ γ ∈ ketonenSup κ`, `IsLimitOrd γ`, `cf(γ) ≥ c₀`, the tail-interval boundedness
property for all `f ∈ vRank H` with `IsFun f δ γ` (`κ ∈ δ ∈ γ`), and the forbidden cofinality
gap `(κ, γ)` (no `δ ∈ (κ, γ)` is the least ordinal admitting a cofinal map into `γ`, and every
cofinal map from `δ ∈ γ` into `γ` restricts to a cofinal map from `κ` into `γ`). -/
theorem extendible_intI3_forces_gamma_cofinality_gap {κ q c β : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (oβ : Ord β) :
    ∃ H r₀ c₀ γ,
      ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
      Elementary (vRank H) r₀ ∧
      CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
      κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
      IsLimitOrd γ ∧
      (∀ δ f, δ ∈ c₀ → f ∈ vRank H → IsFun f δ γ →
        ∃ μ, μ ∈ γ ∧ ∀ i, i ∈ δ → app f i ∈ μ) ∧
      (∀ δ f, κ ∈ δ → δ ∈ γ → f ∈ vRank H → IsFun f δ γ →
        ∃ μ, μ ∈ γ ∧ ∀ j, κ ∈ j → j ∈ δ → app f j ∈ μ) ∧
      (∀ δ f, δ ∈ γ → f ∈ vRank H → IsFun f δ γ →
        (∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ α ∈ app f i) →
        ∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ i ∈ κ ∧ α ∈ app f i) ∧
      (∀ δ f, κ ∈ δ → δ ∈ γ → f ∈ vRank H → IsFun f δ γ →
        (∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ α ∈ app f i) →
        (∀ δ' g, δ' ∈ δ → g ∈ vRank H → IsFun g δ' γ →
          ¬ (∀ α, α ∈ γ → ∃ i, i ∈ δ' ∧ α ∈ app g i)) → False) := by
  obtain ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, _, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hbtw_fix,
    _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    extendible_intI3_forces_VketonenSup_elem he hq cqc hcκ oβ
  have oκ : Ord κ := (cH.ord.mem hγH).mem hκγ
  refine ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, cr₀, hc₀κ, hκγ, hγKS, hγH, hγlt,
    (extendible_intI3_gamma_is_limit_and_no_tail_surjection_onto_gamma
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix).1,
    fun δ f hδc₀ hfM hffun =>
      extendible_intI3_gamma_cofinality_ge_c0
        cH er₀ cr₀ hc₀κ oκ hfixκ hκγ hγH hγlt hbtw_fix hδc₀ hfM hffun,
    fun δ f hκδ hδγ hfM hffun =>
      extendible_intI3_tail_interval_maps_into_gamma_bounded
        cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ hfM hffun,
    fun δ f hδγ hfM hffun hcof =>
      extendible_intI3_cofinal_in_gamma_already_cofinal_on_kappa
        cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hδγ hfM hffun hcof,
    fun δ f hκδ hδγ hfM hffun hcof hmin =>
      no_extendible_intI3_with_gamma_cofinality_strictly_between_kappa_and_gamma
        cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ hfM hffun hcof hmin⟩

/-! ## Section 6: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.extendible_intI3_tail_interval_maps_into_gamma_bounded
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ δ f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      κ ∈ δ → δ ∈ γ →
      f ∈ vRank H →
      IsFun f δ γ →
      ∃ β, β ∈ γ ∧ ∀ j, κ ∈ j → j ∈ δ → app f j ∈ β :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ hfM hffun =>
    Bk.extendible_intI3_tail_interval_maps_into_gamma_bounded
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ hfM hffun

theorem ModelsZFAxioms.extendible_intI3_cofinal_in_gamma_already_cofinal_on_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ δ f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      δ ∈ γ →
      f ∈ vRank H →
      IsFun f δ γ →
      (∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ α ∈ app f i) →
      ∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ i ∈ κ ∧ α ∈ app f i :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hδγ hfM hffun hcof =>
    Bk.extendible_intI3_cofinal_in_gamma_already_cofinal_on_kappa
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hδγ hfM hffun hcof

theorem ModelsZFAxioms.extendible_intI3_cofinal_in_gamma_already_cofinal_on_succ_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ δ f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      δ ∈ γ →
      f ∈ vRank H →
      IsFun f δ γ →
      (∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ α ∈ app f i) →
      ∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ i ⊆ κ ∧ α ∈ app f i :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hδγ hfM hffun hcof =>
    Bk.extendible_intI3_cofinal_in_gamma_already_cofinal_on_succ_kappa
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hδγ hfM hffun hcof

theorem ModelsZFAxioms.no_extendible_intI3_with_gamma_cofinality_strictly_between_kappa_and_gamma
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ δ f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      κ ∈ δ → δ ∈ γ →
      f ∈ vRank H →
      IsFun f δ γ →
      (∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ α ∈ app f i) →
      (∀ δ' g, δ' ∈ δ → g ∈ vRank H → IsFun g δ' γ →
        ¬ (∀ α, α ∈ γ → ∃ i, i ∈ δ' ∧ α ∈ app g i)) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ hfM hffun hcof hmin =>
    Bk.no_extendible_intI3_with_gamma_cofinality_strictly_between_kappa_and_gamma
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix hκδ hδγ hfM hffun hcof hmin

theorem ModelsZFAxioms.extendible_intI3_gamma_is_limit_and_no_tail_surjection_onto_gamma
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ κ γ : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      IsLimitOrd γ ∧
      (∀ δ f, κ ∈ δ → δ ∈ γ → f ∈ vRank H → IsFun f δ γ →
        (∀ β, β ∈ γ → ∃ j, κ ∈ j ∧ j ∈ δ ∧ app f j = β) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix =>
    Bk.extendible_intI3_gamma_is_limit_and_no_tail_surjection_onto_gamma
      cH er₀ oκ hfixκ hκγ hγH hγlt hbtw_fix

theorem ModelsZFAxioms.extendible_intI3_forces_gamma_cofinality_gap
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
        (∀ δ f, δ ∈ c₀ → f ∈ vRank H → IsFun f δ γ →
          ∃ μ, μ ∈ γ ∧ ∀ i, i ∈ δ → app f i ∈ μ) ∧
        (∀ δ f, κ ∈ δ → δ ∈ γ → f ∈ vRank H → IsFun f δ γ →
          ∃ μ, μ ∈ γ ∧ ∀ j, κ ∈ j → j ∈ δ → app f j ∈ μ) ∧
        (∀ δ f, δ ∈ γ → f ∈ vRank H → IsFun f δ γ →
          (∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ α ∈ app f i) →
          ∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ i ∈ κ ∧ α ∈ app f i) ∧
        (∀ δ f, κ ∈ δ → δ ∈ γ → f ∈ vRank H → IsFun f δ γ →
          (∀ α, α ∈ γ → ∃ i, i ∈ δ ∧ α ∈ app f i) →
          (∀ δ' g, δ' ∈ δ → g ∈ vRank H → IsFun g δ' γ →
            ¬ (∀ α, α ∈ γ → ∃ i, i ∈ δ' ∧ α ∈ app g i)) → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_forces_gamma_cofinality_gap he hq cqc hcκ oβ

end ExtendibleIntI3GammaCofinalityGapCliff
end
end Bk
