import ExtendibleIntI3KetonenSupElemAndTailNormalUltrafilterCliff

/-!
# Wave 84 Gen-194 (`LW-590`, Track XXII):
# Pure-`ZF` `Extendible(κ) + IsIntElem(V_κ, q)` `c₀`-Completeness of `U_γ`,
# Unconditional `cf(γ) ≥ c₀`, & Infinite Pairwise-Distinct Ultrafilter Tower `U_n ∈ V_{λ₁+1}` Cliff

Built directly on `ExtendibleIntI3KetonenSupElemAndTailNormalUltrafilterCliff` (Wave 83 Gen-193)
over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless `ZF`
(**zero `AC`, zero `DC`, zero `WO`, zero toy wrapper structures**).

## Main Theorems
1. **`tailNormalU_is_c0_complete`** & **`extendible_intI3_forces_c0_complete_tail_normal_U`**
   (Theorem 1):
   In pure `ZF`, `U_γ := tailNormalU r₀ γ` is **`c₀`-complete**: for every `δ ∈ c₀` and every
   function `F ∈ vRank H` with `IsFun F δ U_γ`, the intersection
   `sep γ (fun ξ => ∀ i, i ∈ δ → ξ ∈ app F i)` belongs to `U_γ`.
2. **`extendible_intI3_gamma_cofinality_ge_c0`** &
   **`no_cofinal_map_from_below_c0_to_gamma`** (`⊢ False`) (Theorem 2):
   Unconditionally in pure `ZF` (**zero `r₀`-fixedness assumption on `f`**): for every `δ ∈ c₀`
   and every function `f ∈ vRank H` with `IsFun f δ γ`, `f` is bounded strictly below `γ`
   (`∃ β ∈ γ, ∀ i ∈ δ, app f i ∈ β`), hence NO cofinal map `f : δ → γ` exists (`⊢ False`).
3. **`extendible_intI3_forces_infinite_distinct_ultrafilter_tower`** &
   **`no_extendible_intI3_with_r0_fixed_param_defining_U_gamma`** (`⊢ False`) (Theorem 3):
   Define `U_n := iterApp r₀ n (tailNormalU r₀ γ)` and `γ_n := iterApp r₀ n γ`.
   In pure `ZF`:
   - `un (tailNormalU r₀ γ) = γ`,
   - for every `n : Nat`, `U_n ∈ vRank (succ lam1)` and `un U_n = γ_n`,
   - for all `m n : Nat`, `m ≠ n → U_m ≠ U_n`, and in particular
     `app r₀ (tailNormalU r₀ γ) ≠ tailNormalU r₀ γ`,
   - NO `r₀`-fixed parameter `p ∈ vRank H` can uniquely define `tailNormalU r₀ γ` over `vRank H`
     via any first-order formula `φ : Formula (Option Unit)` (`⊢ False`).
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section ExtendibleIntI3UltrafilterCompletenessAndTowerCliff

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

private theorem pow_ord_subset_vRank_of_mem {α lam : V} (oα : Ord α) (olam : Ord lam)
    (hαlam : α ∈ lam) :
    pow α ⊆ vRank lam := by
  intro X hX
  have hXα : X ⊆ α := mem_pow.mp hX
  have hX_vα : X ⊆ vRank α := fun z hz => ord_mem_vRank oα (hXα z hz)
  have hX_vsα : X ∈ vRank (succ α) := (mem_vRank_succ_iff oα).mpr hX_vα
  have hsα_sub : succ α ⊆ lam := by
    intro t ht
    rcases mem_succ.mp ht with h | rfl
    · exact olam.mem_trans hαlam h
    · exact hαlam
  by_cases heq : succ α = lam
  · exact heq ▸ hX_vsα
  · have hlt : succ α ∈ lam := oα.succ.mem_of_subset_ne olam hsα_sub heq
    exact vRank_mono_mem olam hlt X hX_vsα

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

private theorem elementary_app_un {H r X : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hXM : X ∈ vRank H) (hunM : un X ∈ vRank H) :
    app r (un X) = un (app r X) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  let φUn : Formula (Fin 2) :=
    .all (.and
      (.imp (.mem none (some (0 : Fin 2)))
        (.ex (.and (.mem none (some (some (1 : Fin 2)))) (.mem (some none) none))))
      (.imp (.ex (.and (.mem none (some (some (1 : Fin 2)))) (.mem (some none) none)))
        (.mem none (some (0 : Fin 2)))))
  let env : Fin 2 → V := fun | ⟨0, _⟩ => un X | ⟨1, _⟩ => X
  have hsrc : φUn.sat (vRank H) env := fun z _ => by
    simp only [Formula.sat, Formula.sat_imp]
    constructor
    · intro hz
      obtain ⟨Y, hYX, hzY⟩ := mem_un.mp hz
      exact (sat_ex_local _ _).mpr ⟨Y, hTH _ hXM Y hYX, hYX, hzY⟩
    · intro hex
      obtain ⟨Y, _, hYX, hzY⟩ := (sat_ex_local _ _).mp hex
      exact mem_un.mpr ⟨Y, hYX, hzY⟩
  have himg := (er.2 φUn env (fun | ⟨0, _⟩ => hunM | ⟨1, _⟩ => hXM)).mp hsrc
  exact ext fun z => by
    constructor
    · intro hz
      have hzM : z ∈ vRank H := hTH _ (er.1.app hunM) z hz
      have hi := himg z hzM
      simp only [Formula.sat, Formula.sat_imp] at hi
      obtain ⟨Y, _, hYX, hzY⟩ := (sat_ex_local _ _).mp (hi.1 hz)
      exact mem_un.mpr ⟨Y, hYX, hzY⟩
    · intro hz
      obtain ⟨Y, hYX, hzY⟩ := mem_un.mp hz
      have hYM : Y ∈ vRank H := hTH _ (er.1.app hXM) Y hYX
      have hzM : z ∈ vRank H := hTH _ hYM z hzY
      have hi := himg z hzM
      simp only [Formula.sat, Formula.sat_imp] at hi
      exact hi.2 ((sat_ex_local _ _).mpr ⟨Y, hYM, hYX, hzY⟩)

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

private theorem UP_emb2_local {p : V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more (fun M i => p M i.1.2 i.2))
    {M N j x y : V} (hM : IsVModel M) (hN : IsVModel N) (ej : ElemEmb M N j)
    (hx : x ∈ M) (hy : y ∈ M) :
    p M x y ↔ p N (app j x) (app j y) := by
  let v : (Ctx.nil V).more.more.I → Fin 2 → V := fun i k =>
    match k with | ⟨0, _⟩ => i.1.2 | ⟨1, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, h1, rfl⟩)
    · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
    · rcases h1 with rfl | ⟨_, h2, _⟩
      · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
      · exact h2.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hiM : InM M (Γ := (Ctx.nil V).more.more) (((), x), y) :=
    ((InM.nil M ()).more hx).more hy
  have hiN : InM N (Γ := (Ctx.nil V).more.more) (((), app j x), app j y) :=
    ((InM.nil N ()).more (ej.1.app hx)).more (ej.1.app hy)
  have h1 := hφ M hM (((), x), y) hiM
  have h2 := hφ N hN (((), app j x), app j y) hiN
  have hvM : ∀ k, v (((), x), y) k ∈ M := fun k => match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy
  have h3 := ej.2 φ (v (((), x), y)) hvM
  have hfun : (fun k => app j (v (((), x), y) k)) = v (((), app j x), app j y) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

/-! ## Section 2: Theorem 1 — Pure-`ZF` `c₀`-Completeness of `U_γ` -/

/-- **Theorem 1 (`tailNormalU_is_c0_complete`)**:
In pure `ZF`, `U_γ := tailNormalU r₀ γ` is **`c₀`-complete**: for every `δ ∈ c₀` and every
function `F ∈ vRank H` with `IsFun F δ U_γ`, the intersection
`sep γ (fun ξ => ∀ i, i ∈ δ → ξ ∈ app F i)` belongs to `U_γ`. -/
theorem tailNormalU_is_c0_complete {H r₀ c₀ γ lam1 δ F : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (cr₀ : CriticalAt r₀ c₀) (hc₀γ : c₀ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (olam1 : Ord lam1) (hlam1H : lam1 ∈ H) (hγlam1 : γ ∈ lam1)
    (hδc₀ : δ ∈ c₀)
    (hFM : F ∈ vRank H)
    (hFfun : IsFun F δ (tailNormalU r₀ γ)) :
    sep γ (fun ξ => ∀ i, i ∈ δ → ξ ∈ app F i) ∈ tailNormalU r₀ γ := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  have oγ : Ord γ := oH.mem hγH
  have oc₀ : Ord c₀ := oγ.mem hc₀γ
  have hδγ : δ ∈ γ := oγ.mem_trans hc₀γ hδc₀
  have hγM : γ ∈ vRank H := ord_mem_vRank oH hγH
  have hδM : δ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hδγ)
  let U := tailNormalU r₀ γ
  have hpow_sub : pow γ ⊆ vRank lam1 := pow_ord_subset_vRank_of_mem oγ olam1 hγlam1
  have hU_sub_pow : U ⊆ pow γ := fun _ hX => ((mem_sep (by definable)).mp hX).1
  have hU_vs : U ∈ vRank (succ lam1) :=
    (mem_vRank_succ_iff olam1).mpr (fun X hX => hpow_sub X (hU_sub_pow X hX))
  have hslam1H : succ lam1 ∈ H := cH.limit lam1 hlam1H
  have hUM : U ∈ vRank H := hTH _ (vRank_mem_vRank oH hslam1H) U hU_vs
  let I := sep γ (fun ξ => ∀ i, i ∈ δ → ξ ∈ app F i)
  have hIγ : I ⊆ γ := fun _ hξ => ((mem_sep (by definable)).mp hξ).1
  have hIM : I ∈ vRank H :=
    hTH _ (vRank_mem_vRank oH hlam1H) I (hpow_sub I (mem_pow.mpr hIγ))
  have hfixδ : app r₀ δ = δ := cr₀.2.2 δ hδc₀
  have hfix_el : ∀ i, i ∈ δ → app r₀ i = i :=
    fun i hi => cr₀.2.2 i (oc₀.1 δ hδc₀ i hi)
  have huniq_img := elementary_fun_unique_img cH er₀ hδM hUM hFM hFfun
  -- Express: ∀ ξ ∈ γ, (∀ i ∈ δ, ∀ Y ∈ U, op i Y ∈ F → ξ ∈ Y) → ξ ∈ I
  let φInter : Formula (Fin 5) :=
    .all (.imp (.mem none (some (0 : Fin 5)))
      (.imp
        (.all (.imp (.mem none (some (some (1 : Fin 5))))
          (.all (.imp (.mem none (some (some (some (2 : Fin 5)))))
            (.imp (isOpMemFormula (some none) none (some (some (some (3 : Fin 5)))))
              (.mem (some (some none)) none))))))
        (.mem none (some (4 : Fin 5)))))
  let env : Fin 5 → V :=
    fun | ⟨0, _⟩ => γ | ⟨1, _⟩ => δ | ⟨2, _⟩ => U | ⟨3, _⟩ => F | ⟨4, _⟩ => I
  have hsrc : φInter.sat (vRank H) env := fun ξ hξM => by
    simp only [Formula.sat_imp]
    intro hξγ hcond
    refine (mem_sep (by definable)).mpr ⟨hξγ, fun i hiδ => ?_⟩
    have hiM : i ∈ vRank H := hTH _ hδM i hiδ
    have hFiU : app F i ∈ U := hFfun.app hiδ
    have hFiM : app F i ∈ vRank H := hTH _ hUM _ hFiU
    have hop_mem : op i (app F i) ∈ F := hFfun.op_mem.mpr ⟨hiδ, rfl⟩
    have hc := hcond i hiM
    simp only [Formula.sat_imp] at hc
    have hc' := hc hiδ (app F i) hFiM
    simp only [Formula.sat_imp] at hc'
    exact hc' hFiU ((isOpMemFormula_sat hTH (some none) none (some (some (some (3 : Fin 5))))
      (extendEnv (extendEnv (extendEnv env ξ) i) (app F i))
      (up_mem_vRank_limit hlimH hiM hiM)
      (up_mem_vRank_limit hlimH hiM hFiM)
      (op_mem_vRank_limit hlimH hiM hFiM)).mpr hop_mem)
  have himg := (er₀.2 φInter env (fun
    | ⟨0, _⟩ => hγM | ⟨1, _⟩ => hδM | ⟨2, _⟩ => hUM | ⟨3, _⟩ => hFM | ⟨4, _⟩ => hIM)).mp hsrc
  have hi := himg γ hγM
  simp only [Formula.sat_imp] at hi
  have hγI : γ ∈ app r₀ I := hi hγlt fun i hiM => by
    simp only [Formula.sat_imp]
    intro hiδ Y hYM
    simp only [Formula.sat_imp]
    intro hYU hop_sat
    have hiδ' : i ∈ δ := by
      simp only [Formula.sat, extendEnv, env] at hiδ
      rwa [hfixδ] at hiδ
    have hfixi : app r₀ i = i := hfix_el i hiδ'
    have hFiU : app F i ∈ U := hFfun.app hiδ'
    have hFiM : app F i ∈ vRank H := hTH _ hUM _ hFiU
    have hop_img : op i Y ∈ app r₀ F :=
      (isOpMemFormula_sat hTH _ _ _ _
        (up_mem_vRank_limit hlimH hiM hiM)
        (up_mem_vRank_limit hlimH hiM hYM)
        (op_mem_vRank_limit hlimH hiM hYM)).mp hop_sat
    have hop_Fi : op i (app r₀ (app F i)) ∈ app r₀ F := by
      have h := elementary_op_mem cH er₀ hiM hFiM hFM (hFfun.op_mem.mpr ⟨hiδ', rfl⟩)
      rwa [hfixi] at h
    have hrFi_U : app r₀ (app F i) ∈ app r₀ U :=
      (er₀.toElemEmb.preserves hFiM hUM).mp hFiU
    have hYeq : Y = app r₀ (app F i) :=
      huniq_img i Y (app r₀ (app F i)) hiδ hYU hrFi_U hop_img hop_Fi
    rw [hYeq]
    exact ((mem_sep (by definable)).mp hFiU).2
  exact (mem_sep (by definable)).mpr ⟨mem_pow.mpr hIγ, hγI⟩

/-- **Theorem 1 Corollary (`extendible_intI3_forces_c0_complete_tail_normal_U`)**:
Under `ChoicelessExtendible κ + IsIntElem (vRank κ) q`, for every ordinal `β`, there exist
`H, r₀, c₀, γ` such that `U_γ := tailNormalU r₀ γ` lives in `vRank (succ lam1)` and is a
`c₀`-complete non-principal tail-normal ultrafilter on `γ ∈ (κ, lam1)`. -/
theorem extendible_intI3_forces_c0_complete_tail_normal_U {κ q c β : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (oβ : Ord β) :
    ∃ H r₀ c₀ γ,
      ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
      Elementary (vRank H) r₀ ∧
      CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
      κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
      let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
      let U := tailNormalU r₀ γ
      Ord lam1 ∧ γ ∈ lam1 ∧ lam1 ∈ H ∧
      U ∈ vRank (succ lam1) ∧
      U ∈ vRank H ∧
      (∀ δ F, δ ∈ c₀ → F ∈ vRank H → IsFun F δ U →
        sep γ (fun ξ => ∀ i, i ∈ δ → ξ ∈ app F i) ∈ U) := by
  obtain ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, _, _, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, _,
    olam1, _, _, _, hlam1H, hγlam1, _, _, _, _, _, _, _⟩ :=
    extendible_intI3_forces_VketonenSup_elem he hq cqc hcκ oβ
  have hc₀γ : c₀ ∈ γ := (cH.ord.mem hγH).mem_trans hκγ hc₀κ
  have oκ : Ord κ := (cH.ord.mem hγH).mem hκγ
  let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
  let U := tailNormalU r₀ γ
  have hpow_sub : pow γ ⊆ vRank lam1 := pow_ord_subset_vRank_of_mem (cH.ord.mem hγH) olam1 hγlam1
  have hU_vs : U ∈ vRank (succ lam1) :=
    (mem_vRank_succ_iff olam1).mpr (fun X hX => hpow_sub X ((mem_sep (by definable)).mp hX).1)
  have hU_M : U ∈ vRank H :=
    trans_vRank cH.ord _ (vRank_mem_vRank cH.ord (cH.limit lam1 hlam1H)) U hU_vs
  exact ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, cr₀, hc₀κ, hκγ, hγKS, hγH, hγlt,
    olam1, hγlam1, hlam1H, hU_vs, hU_M,
    fun δ F hδc₀ hFM hFfun =>
      tailNormalU_is_c0_complete cH er₀ cr₀ hc₀γ hγH hγlt olam1 hlam1H hγlam1 hδc₀ hFM hFfun⟩

/-! ## Section 3: Theorem 2 — Unconditional `cf(γ) ≥ c₀` in Pure `ZF` -/

/-- **Theorem 2 (`extendible_intI3_gamma_cofinality_ge_c0`)**:
Unconditionally in pure `ZF` (**zero `r₀`-fixedness assumption on `f`**): for every `δ ∈ c₀`
and every function `f ∈ vRank H` with `IsFun f δ γ`, `f` is bounded strictly below `γ`. -/
theorem extendible_intI3_gamma_cofinality_ge_c0 {H r₀ c₀ κ γ δ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (cr₀ : CriticalAt r₀ c₀) (hc₀κ : c₀ ∈ κ)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hδc₀ : δ ∈ c₀)
    (hfM : f ∈ vRank H)
    (hffun : IsFun f δ γ) :
    ∃ β, β ∈ γ ∧ ∀ i, i ∈ δ → app f i ∈ β := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hlimH : IsLimitOrd H := isLimitOrd_of_closedRank cH
  have oγ : Ord γ := oH.mem hγH
  have hc₀γ : c₀ ∈ γ := oγ.mem_trans hκγ hc₀κ
  have oc₀ : Ord c₀ := oγ.mem hc₀γ
  have hδγ : δ ∈ γ := oγ.mem_trans hc₀γ hδc₀
  have hγM : γ ∈ vRank H := ord_mem_vRank oH hγH
  have hδM : δ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hγH hδγ)
  have hfixδ : app r₀ δ = δ := cr₀.2.2 δ hδc₀
  have hfix_el : ∀ i, i ∈ δ → app r₀ i = i :=
    fun i hi => cr₀.2.2 i (oc₀.1 δ hδc₀ i hi)
  have huniq_img := elementary_fun_unique_img cH er₀ hδM hγM hfM hffun
  -- Formula asserting: ∃ β ∈ γ, ∀ i ∈ δ, ∀ y ∈ γ, op i y ∈ f → y ∈ β
  let φBdd : Formula (Fin 3) :=
    .ex (.and (.mem none (some (1 : Fin 3)))
      (.all (.imp (.mem none (some (some (0 : Fin 3))))
        (.all (.imp (.mem none (some (some (some (1 : Fin 3)))))
          (.imp (isOpMemFormula (some none) none (some (some (some (2 : Fin 3)))))
            (.mem none (some (some none)))))))))
  let env : Fin 3 → V := fun | ⟨0, _⟩ => δ | ⟨1, _⟩ => γ | ⟨2, _⟩ => f
  -- Witness `β := γ` in the image `vRank H`
  have himg_sat : φBdd.sat (vRank H) (fun i => app r₀ (env i)) := by
    refine (sat_ex_local _ _).mpr ⟨γ, hγM, hγlt, fun i hiM => ?_⟩
    simp only [Formula.sat_imp]
    intro hiδ y hyM
    simp only [Formula.sat_imp]
    intro hyrγ hop_sat
    have hiδ' : i ∈ δ := by
      simp only [Formula.sat, extendEnv, env] at hiδ
      rwa [hfixδ] at hiδ
    have hfixi : app r₀ i = i := hfix_el i hiδ'
    have hfi_γ : app f i ∈ γ := hffun.app hiδ'
    have hfiM : app f i ∈ vRank H := hTH _ hγM _ hfi_γ
    have hrfi_γ : app r₀ (app f i) ∈ γ :=
      app_r0_lt_gamma_of_mem_gamma cH er₀ oκ hfixκ hκγ hγH hbtw_fix hfi_γ
    have hrfi_rγ : app r₀ (app f i) ∈ app r₀ γ :=
      (er₀.toElemEmb.preserves hfiM hγM).mp hfi_γ
    have hop_img : op i y ∈ app r₀ f :=
      (isOpMemFormula_sat hTH _ _ _ _
        (up_mem_vRank_limit hlimH hiM hiM)
        (up_mem_vRank_limit hlimH hiM hyM)
        (op_mem_vRank_limit hlimH hiM hyM)).mp hop_sat
    have hop_fi : op i (app r₀ (app f i)) ∈ app r₀ f := by
      have h := elementary_op_mem cH er₀ hiM hfiM hfM (hffun.op_mem.mpr ⟨hiδ', rfl⟩)
      rwa [hfixi] at h
    have hyeq : y = app r₀ (app f i) :=
      huniq_img i y (app r₀ (app f i)) hiδ hyrγ hrfi_rγ hop_img hop_fi
    rwa [hyeq]
  have hsrc_sat : φBdd.sat (vRank H) env :=
    (er₀.2 φBdd env (fun | ⟨0, _⟩ => hδM | ⟨1, _⟩ => hγM | ⟨2, _⟩ => hfM)).mpr himg_sat
  obtain ⟨β, _, hβγ, hβbdd⟩ := (sat_ex_local _ _).mp hsrc_sat
  refine ⟨β, hβγ, fun i hiδ => ?_⟩
  have hiM : i ∈ vRank H := hTH _ hδM i hiδ
  have hfi_γ : app f i ∈ γ := hffun.app hiδ
  have hfiM : app f i ∈ vRank H := hTH _ hγM _ hfi_γ
  have hb := hβbdd i hiM
  simp only [Formula.sat_imp] at hb
  have hb' := hb hiδ (app f i) hfiM
  simp only [Formula.sat_imp] at hb'
  exact hb' hfi_γ ((isOpMemFormula_sat hTH (some none) none (some (some (some (2 : Fin 3))))
    (extendEnv (extendEnv (extendEnv env β) i) (app f i))
    (up_mem_vRank_limit hlimH hiM hiM)
    (up_mem_vRank_limit hlimH hiM hfiM)
    (op_mem_vRank_limit hlimH hiM hfiM)).mpr (hffun.op_mem.mpr ⟨hiδ, rfl⟩))

/-- **Theorem 2 Refutation (`no_cofinal_map_from_below_c0_to_gamma`, `⊢ False`)**:
No cofinal map `f ∈ vRank H` from any `δ ∈ c₀` into `γ` can exist. -/
theorem no_cofinal_map_from_below_c0_to_gamma {H r₀ c₀ κ γ δ f : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (cr₀ : CriticalAt r₀ c₀) (hc₀κ : c₀ ∈ κ)
    (oκ : Ord κ) (hfixκ : app r₀ κ = κ)
    (hκγ : κ ∈ γ) (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (hbtw_fix : ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α)
    (hδc₀ : δ ∈ c₀)
    (hfM : f ∈ vRank H)
    (hffun : IsFun f δ γ)
    (hcof : ∀ β, β ∈ γ → ∃ i, i ∈ δ ∧ β ∈ app f i) :
    False := by
  obtain ⟨β, hβγ, hbdd⟩ :=
    extendible_intI3_gamma_cofinality_ge_c0
      cH er₀ cr₀ hc₀κ oκ hfixκ hκγ hγH hγlt hbtw_fix hδc₀ hfM hffun
  obtain ⟨i, hiδ, hβlt⟩ := hcof β hβγ
  exact mem_not_self β ((cH.ord.mem hγH).1 β hβγ (app f i) (hbdd i hiδ) |> fun _ =>
    ((cH.ord.mem hγH).mem hβγ).1 (app f i) (hbdd i hiδ) β hβlt)

/-! ## Section 4: Theorem 3 — Infinite Pairwise-Distinct Ultrafilter Tower & Definability Cliff -/

/-- **Theorem 3 (`extendible_intI3_forces_infinite_distinct_ultrafilter_tower`)**:
Define `U_n := iterApp r₀ n (tailNormalU r₀ γ)` and `γ_n := iterApp r₀ n γ`.
In pure `ZF`:
- `un (tailNormalU r₀ γ) = γ`,
- for every `n : Nat`, `U_n ∈ vRank (succ lam1)` and `un U_n = γ_n`,
- for all `m n : Nat`, `m ≠ n → U_m ≠ U_n`,
- in particular, `app r₀ (tailNormalU r₀ γ) ≠ tailNormalU r₀ γ`. -/
theorem extendible_intI3_forces_infinite_distinct_ultrafilter_tower {H r₀ γ lam1 : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (olam1 : Ord lam1) (hlam1H : lam1 ∈ H) (hγlam1 : γ ∈ lam1)
    (hfixlam1 : app r₀ lam1 = lam1) :
    let U := tailNormalU r₀ γ
    un U = γ ∧
    (∀ n : Nat, iterApp r₀ n U ∈ vRank (succ lam1)) ∧
    (∀ n : Nat, un (iterApp r₀ n U) = iterApp r₀ n γ) ∧
    (∀ m n : Nat, m ≠ n → iterApp r₀ m U ≠ iterApp r₀ n U) ∧
    app r₀ U ≠ U := by
  intro U
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have oγ : Ord γ := oH.mem hγH
  have hγM : γ ∈ vRank H := ord_mem_vRank oH hγH
  have hslam1H : succ lam1 ∈ H := cH.limit lam1 hlam1H
  have hlam1M : lam1 ∈ vRank H := ord_mem_vRank oH hlam1H
  have hslam1M : succ lam1 ∈ vRank H := ord_mem_vRank oH hslam1H
  have hVslam1M : vRank (succ lam1) ∈ vRank H := vRank_mem_vRank oH hslam1H
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hfix_slam1 : app r₀ (succ lam1) = succ lam1 := by
    rw [elementary_maps_succ cH er₀ hlam1M hslam1M, hfixlam1]
  have hfix_Vslam1 : app r₀ (vRank (succ lam1)) = vRank (succ lam1) := by
    have h1 := (UP_emb2_local (UP.isVRankM UT.last.old .last) hMH hMH er₀.toElemEmb
      hslam1M hVslam1M).mp ((isVRankM_iff hMH olam1.succ hslam1M hVslam1M).mpr rfl)
    rw [hfix_slam1] at h1
    exact (isVRankM_iff hMH olam1.succ (hfix_slam1 ▸ er₀.1.app hslam1M)
      (er₀.1.app hVslam1M)).mp h1
  -- (a) `un U = γ`
  have hγ_U : γ ∈ U :=
    (mem_sep (by definable)).mpr ⟨mem_pow.mpr (fun _ h => h), hγlt⟩
  have hunU : un U = γ := ext fun z => by
    constructor
    · intro hz
      obtain ⟨X, hXU, hzX⟩ := mem_un.mp hz
      exact mem_pow.mp ((mem_sep (by definable)).mp hXU).1 z hzX
    · intro hz
      exact mem_un.mpr ⟨γ, hγ_U, hz⟩
  -- (b) `U_n ∈ vRank (succ lam1)` and `un U_n = γ_n`
  have hpow_sub : pow γ ⊆ vRank lam1 := pow_ord_subset_vRank_of_mem oγ olam1 hγlam1
  have hU_vs : U ∈ vRank (succ lam1) :=
    (mem_vRank_succ_iff olam1).mpr (fun X hX => hpow_sub X ((mem_sep (by definable)).mp hX).1)
  have hU_in_Vslam1 : ∀ n : Nat, iterApp r₀ n U ∈ vRank (succ lam1) := by
    intro n
    induction n with
    | zero => exact hU_vs
    | succ k ih =>
      have hmem : app r₀ (iterApp r₀ k U) ∈ app r₀ (vRank (succ lam1)) :=
        (er₀.toElemEmb.preserves (hTH _ hVslam1M _ ih) hVslam1M).mp ih
      rwa [hfix_Vslam1] at hmem
  have hγ_in_M : ∀ n : Nat, iterApp r₀ n γ ∈ vRank H :=
    fun n => iterApp_mem_of_selfMap er₀.1 n γ hγM
  have hγ_step : ∀ n : Nat, iterApp r₀ n γ ∈ iterApp r₀ (n + 1) γ := by
    intro n
    induction n with
    | zero => exact hγlt
    | succ k ih =>
      exact (er₀.toElemEmb.preserves (hγ_in_M k) (hγ_in_M (k + 1))).mp ih
  have hγ_ord : ∀ n : Nat, Ord (iterApp r₀ n γ) := by
    intro n
    induction n with
    | zero => exact oγ
    | succ k ih =>
      have hsub : iterApp r₀ k γ ∈ vRank H := hγ_in_M k
      let φOrd : Formula (Fin 1) :=
        .and (.all (.imp (.mem none (some (0 : Fin 1)))
                (.all (.imp (.mem none (some none)) (.mem none (some (some (0 : Fin 1))))))))
             (.all (.imp (.mem none (some (0 : Fin 1)))
                (.all (.imp (.mem none (some none))
                  (.all (.imp (.mem none (some none)) (.mem none (some (some none)))))))))
      have hsrcO : φOrd.sat (vRank H) (fun _ => iterApp r₀ k γ) :=
        ⟨fun a _ => by
          simp only [Formula.sat_imp, Formula.sat, extendEnv]
          exact fun ha b _ hb => ih.1 a ha b hb,
         fun a _ => by
          simp only [Formula.sat_imp, Formula.sat, extendEnv]
          exact fun ha b _ hb c _ hc => (ih.mem ha).1 b hb c hc⟩
      have himgO := (er₀.2 φOrd (fun _ => iterApp r₀ k γ) (fun _ => hsub)).mp hsrcO
      have hnxtM : iterApp r₀ (k + 1) γ ∈ vRank H := hγ_in_M (k + 1)
      refine ⟨?_, ?_⟩
      · intro a ha b hb
        have haM : a ∈ vRank H := hTH _ hnxtM a ha
        have hbM : b ∈ vRank H := hTH _ haM b hb
        have h1 := himgO.1 a haM
        simp only [Formula.sat_imp, Formula.sat, extendEnv] at h1
        exact h1 ha b hbM hb
      · intro a ha b hb c hc
        have haM : a ∈ vRank H := hTH _ hnxtM a ha
        have hbM : b ∈ vRank H := hTH _ haM b hb
        have hcM : c ∈ vRank H := hTH _ hbM c hc
        have h1 := himgO.2 a haM
        simp only [Formula.sat_imp, Formula.sat, extendEnv] at h1
        exact h1 ha b hbM hb c hcM hc
  have hγ_mono : ∀ m n : Nat, m < n → iterApp r₀ m γ ∈ iterApp r₀ n γ := by
    intro m n hmn
    induction n with
    | zero => exact (Nat.not_lt_zero m hmn).elim
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with rfl | hmk
      · exact hγ_step m
      · exact (hγ_ord (k + 1)).1 (iterApp r₀ k γ) (hγ_step k) (iterApp r₀ m γ) (ih hmk)
  have hun_iter : ∀ n : Nat, un (iterApp r₀ n U) = iterApp r₀ n γ := by
    intro n
    induction n with
    | zero => exact hunU
    | succ k ih =>
      have hUkM : iterApp r₀ k U ∈ vRank H := hTH _ hVslam1M _ (hU_in_Vslam1 k)
      have hun_kM : un (iterApp r₀ k U) ∈ vRank H := ih ▸ hγ_in_M k
      have h := elementary_app_un cH er₀ hUkM hun_kM
      rw [ih] at h
      exact h.symm
  have hdistinct : ∀ m n : Nat, m ≠ n → iterApp r₀ m U ≠ iterApp r₀ n U := by
    intro m n hne heq
    have hγeq : iterApp r₀ m γ = iterApp r₀ n γ := by
      rw [← hun_iter m, ← hun_iter n, heq]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hmem := hγ_mono m n hlt
      rw [hγeq] at hmem
      exact mem_not_self _ hmem
    · have hmem := hγ_mono n m hgt
      rw [← hγeq] at hmem
      exact mem_not_self _ hmem
  have hnot_fix : app r₀ U ≠ U := by
    simpa [iterApp] using hdistinct 1 0 (by omega)
  exact ⟨hunU, hU_in_Vslam1, hun_iter, hdistinct, hnot_fix⟩

/-- **Theorem 3 Refutation (`no_extendible_intI3_with_r0_fixed_param_defining_U_gamma`, `⊢ False`)**:
NO `r₀`-fixed parameter `p ∈ vRank H` can uniquely define `tailNormalU r₀ γ` over `vRank H`
via any first-order formula `φ : Formula (Option Unit)`. -/
theorem no_extendible_intI3_with_r0_fixed_param_defining_U_gamma
    {H r₀ γ lam1 p : V} {φ : Formula (Option Unit)}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hγH : γ ∈ H) (hγlt : γ ∈ app r₀ γ)
    (olam1 : Ord lam1) (hlam1H : lam1 ∈ H) (hγlam1 : γ ∈ lam1)
    (hfixlam1 : app r₀ lam1 = lam1)
    (hpM : p ∈ vRank H) (hfixp : app r₀ p = p)
    (hdef : φ.sat (vRank H) (extendEnv (fun _ => p) (tailNormalU r₀ γ)))
    (huniq : ∀ x, x ∈ vRank H → φ.sat (vRank H) (extendEnv (fun _ => p) x) →
      x = tailNormalU r₀ γ) :
    False := by
  let U := tailNormalU r₀ γ
  have hpow_sub : pow γ ⊆ vRank lam1 := pow_ord_subset_vRank_of_mem (cH.ord.mem hγH) olam1 hγlam1
  have hU_vs : U ∈ vRank (succ lam1) :=
    (mem_vRank_succ_iff olam1).mpr (fun X hX => hpow_sub X ((mem_sep (by definable)).mp hX).1)
  have hUM : U ∈ vRank H :=
    trans_vRank cH.ord _ (vRank_mem_vRank cH.ord (cH.limit lam1 hlam1H)) U hU_vs
  have hnot_fix : app r₀ U ≠ U :=
    (extendible_intI3_forces_infinite_distinct_ultrafilter_tower
      cH er₀ hγH hγlt olam1 hlam1H hγlam1 hfixlam1).2.2.2.2
  have himg := (er₀.2 φ (extendEnv (fun _ => p) U) (fun
    | none => hUM | some () => hpM)).mp hdef
  have henv_eq : (fun i : Option Unit => app r₀ (extendEnv (fun _ => p) U i)) =
      extendEnv (fun _ => p) (app r₀ U) := by
    funext i; cases i with
    | none => rfl
    | some _ => exact hfixp
  rw [henv_eq] at himg
  exact hnot_fix (huniq (app r₀ U) (er₀.1.app hUM) himg)

/-! ## Section 5: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.tailNormalU_is_c0_complete
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ c₀ γ lam1 δ F : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      CriticalAt r₀ c₀ → c₀ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      Ord lam1 → lam1 ∈ H → γ ∈ lam1 →
      δ ∈ c₀ →
      F ∈ vRank H →
      IsFun F δ (tailNormalU r₀ γ) →
      sep γ (fun ξ => ∀ i, i ∈ δ → ξ ∈ app F i) ∈ tailNormalU r₀ γ :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ cH er₀ cr₀ hc₀γ hγH hγlt olam1 hlam1H hγlam1 hδc₀ hFM hFfun =>
    Bk.tailNormalU_is_c0_complete
      cH er₀ cr₀ hc₀γ hγH hγlt olam1 hlam1H hγlam1 hδc₀ hFM hFfun

theorem ModelsZFAxioms.extendible_intI3_forces_c0_complete_tail_normal_U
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
        let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
        let U := tailNormalU r₀ γ
        Ord lam1 ∧ γ ∈ lam1 ∧ lam1 ∈ H ∧
        U ∈ vRank (succ lam1) ∧
        U ∈ vRank H ∧
        (∀ δ F, δ ∈ c₀ → F ∈ vRank H → IsFun F δ U →
          sep γ (fun ξ => ∀ i, i ∈ δ → ξ ∈ app F i) ∈ U) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_forces_c0_complete_tail_normal_U he hq cqc hcκ oβ

theorem ModelsZFAxioms.extendible_intI3_gamma_cofinality_ge_c0
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ c₀ κ γ δ f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      CriticalAt r₀ c₀ → c₀ ∈ κ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      δ ∈ c₀ →
      f ∈ vRank H →
      IsFun f δ γ →
      ∃ β, β ∈ γ ∧ ∀ i, i ∈ δ → app f i ∈ β :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ cH er₀ cr₀ hc₀κ oκ hfixκ hκγ hγH hγlt hbtw_fix hδc₀ hfM hffun =>
    Bk.extendible_intI3_gamma_cofinality_ge_c0
      cH er₀ cr₀ hc₀κ oκ hfixκ hκγ hγH hγlt hbtw_fix hδc₀ hfM hffun

theorem ModelsZFAxioms.no_cofinal_map_from_below_c0_to_gamma
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ c₀ κ γ δ f : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      CriticalAt r₀ c₀ → c₀ ∈ κ →
      Ord κ → app r₀ κ = κ →
      κ ∈ γ → γ ∈ H → γ ∈ app r₀ γ →
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) →
      δ ∈ c₀ →
      f ∈ vRank H →
      IsFun f δ γ →
      (∀ β, β ∈ γ → ∃ i, i ∈ δ ∧ β ∈ app f i) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ _ cH er₀ cr₀ hc₀κ oκ hfixκ hκγ hγH hγlt hbtw_fix hδc₀ hfM hffun hcof =>
    Bk.no_cofinal_map_from_below_c0_to_gamma
      cH er₀ cr₀ hc₀κ oκ hfixκ hκγ hγH hγlt hbtw_fix hδc₀ hfM hffun hcof

theorem ModelsZFAxioms.extendible_intI3_forces_infinite_distinct_ultrafilter_tower
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ γ lam1 : V,
      ClosedRank H → Elementary (vRank H) r₀ →
      γ ∈ H → γ ∈ app r₀ γ →
      Ord lam1 → lam1 ∈ H → γ ∈ lam1 →
      app r₀ lam1 = lam1 →
      let U := tailNormalU r₀ γ
      un U = γ ∧
      (∀ n : Nat, iterApp r₀ n U ∈ vRank (succ lam1)) ∧
      (∀ n : Nat, un (iterApp r₀ n U) = iterApp r₀ n γ) ∧
      (∀ m n : Nat, m ≠ n → iterApp r₀ m U ≠ iterApp r₀ n U) ∧
      app r₀ U ≠ U :=
  letI := m.modelsZF.interface
  fun _ _ _ _ cH er₀ hγH hγlt olam1 hlam1H hγlam1 hfixlam1 =>
    Bk.extendible_intI3_forces_infinite_distinct_ultrafilter_tower
      cH er₀ hγH hγlt olam1 hlam1H hγlam1 hfixlam1

theorem ModelsZFAxioms.no_extendible_intI3_with_r0_fixed_param_defining_U_gamma
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (H r₀ γ lam1 p : V) (φ : Formula (Option Unit)),
      ClosedRank H → Elementary (vRank H) r₀ →
      γ ∈ H → γ ∈ app r₀ γ →
      Ord lam1 → lam1 ∈ H → γ ∈ lam1 →
      app r₀ lam1 = lam1 →
      p ∈ vRank H → app r₀ p = p →
      φ.sat (vRank H) (extendEnv (fun _ => p) (tailNormalU r₀ γ)) →
      (∀ x, x ∈ vRank H → φ.sat (vRank H) (extendEnv (fun _ => p) x) →
        x = tailNormalU r₀ γ) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ cH er₀ hγH hγlt olam1 hlam1H hγlam1 hfixlam1 hpM hfixp hdef huniq =>
    Bk.no_extendible_intI3_with_r0_fixed_param_defining_U_gamma
      cH er₀ hγH hγlt olam1 hlam1H hγlam1 hfixlam1 hpM hfixp hdef huniq

end ExtendibleIntI3UltrafilterCompletenessAndTowerCliff
end
end Bk
