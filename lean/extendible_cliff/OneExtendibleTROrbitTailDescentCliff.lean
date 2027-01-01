import OneExtendibleTRPowTwoBridgeCliff

/-!
# Pure-`ZF` `1-ext(κ) + TR(κ)` Strictly Descending `P²(κ)`-Orbit-Tail Chain & No-Fixed-Orbit / Selector Cliff
(`Wave 90 Gen-200 Milestone`, `Track XXVIII`, `LW-608`)

41st `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTROrbitTailDescentCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`**):

1. **`oneExtendible_intI3_orbit_strict_subset_under_r0`**,
   **`no_1extendible_intI3_with_r0_fixed_trace_orbit`** (`⊢ False`), and
   **`no_1extendible_intI3_with_r0_fixed_param_defining_trace_orbit`** (`⊢ False`):
   From `oneExtendible_intI3_forces_strict_pow2_omega_chain` (Wave 89), let
   `r₀ := app p t₀`, `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`, and
   `O := repl (omega V) (app uSeq)`. In pure `ZF`:
   - `O ∈ vRank (succ (succ (succ κ)))`, `O ∈ vRank H`, `O ⊆ KW κ κ`, `u ∈ O`,
   - `∀ y, y ∈ app r₀ O ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (succ n)`,
   - `app r₀ O ⊆ O`, `u ∉ app r₀ O`, and `app r₀ O ≠ O`,
   - no `r₀`-fixed parameter `a ∈ vRank H` uniquely defines `O` over `vRank H`.
2. **`oneExtendible_intI3_forces_strictly_descending_orbit_tail_chain`**:
   For both the object-level chain `OSeq := iterOrdSeq r₀ O` (`k ∈ omega V`) and
   the meta-level chain `iterApp r₀ k O` (`k : Nat`):
   - `app OSeq k ∈ vRank H`, `∀ y, y ∈ app OSeq k ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (wAdd k n)`,
   - `app OSeq (succ k) ⊆ app OSeq k`, `app uSeq k ∈ app OSeq k`,
     `app uSeq k ∉ app OSeq (succ k)`, and `app OSeq (succ k) ≠ app OSeq k`,
   - **Empty Intersection** (valid even in nonstandard models of `ZF`):
     `∀ x, (∀ k, k ∈ omega V → x ∈ app OSeq k) → False`,
   - Meta-level mirror for every `k : Nat`:
     `iterApp r₀ k O ∈ vRank H`, `iterApp r₀ (k + 1) O ⊆ iterApp r₀ k O`,
     `iterApp r₀ k u ∈ iterApp r₀ k O`, `iterApp r₀ k u ∉ iterApp r₀ (k + 1) O`,
     and `iterApp r₀ (k + 1) O ≠ iterApp r₀ k O`.
3. **`no_1extendible_intI3_with_r0_fixed_element_of_orbit`** (`⊢ False`) and
   **`no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_orbit`** (`⊢ False`):
   - No `x ∈ O` is fixed by `r₀`.
   - No nonempty subset `S ∈ vRank H`, `S ⊆ O` (finite OR infinite!) is fixed by `r₀`.
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTROrbitTailDescentCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Pure-`ZF` Rank and Elementarity Helpers -/

private theorem kw_mem_vRank_succ2_200 {κ D : V} (oκ : Ord κ) (hD : D ∈ KW κ κ) :
    D ∈ vRank (succ (succ κ)) := by
  have hPP : D ∈ pow (pow κ) := KW_sub κ κ D hD
  refine (mem_vRank_succ_iff oκ.succ).mpr fun A hA => ?_
  exact (mem_vRank_succ_iff oκ).mpr fun ξ hξ =>
    ord_mem_vRank oκ ((mem_pow.mp (mem_pow.mp hPP A hA)) ξ hξ)

private theorem kw_mem_vRankH_200 {κ H D : V} (cH : ClosedRank H) (hκH : κ ∈ H)
    (hD : D ∈ KW κ κ) : D ∈ vRank H :=
  vRank_mono_mem cH.ord (cH.limit (succ κ) (cH.limit κ hκH)) D
    (kw_mem_vRank_succ2_200 (cH.ord.mem hκH) hD)

private theorem up_mem_vRank_closed {H x y : V} (cH : ClosedRank H)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) : up x y ∈ vRank H := by
  have oH : Ord H := cH.ord
  obtain ⟨α, hαH, hα⟩ := (mem_vRank_iff oH).mp hx
  obtain ⟨β, hβH, hβ⟩ := (mem_vRank_iff oH).mp hy
  have hx' : x ∈ vRank (succ α) := (mem_vRank_succ_iff (oH.mem hαH)).mpr hα
  have hy' : y ∈ vRank (succ β) := (mem_vRank_succ_iff (oH.mem hβH)).mpr hβ
  have hsub_succ : ∀ a b : V, Ord a → Ord b → a ∈ b → succ a ⊆ b := fun a b _ ob hab z hz => by
    rcases mem_succ.mp hz with h | rfl
    · exact ob.mem_trans hab h
    · exact hab
  have hmono : ∀ a b w : V, Ord a → Ord b → a ⊆ b → w ∈ vRank a → w ∈ vRank b := fun a b w oa ob hab hw => by
    obtain ⟨γ, hγ, hs⟩ := (mem_vRank_iff oa).mp hw
    exact (mem_vRank_iff ob).mpr ⟨γ, hab γ hγ, hs⟩
  rcases (oH.mem hαH).trichotomy (oH.mem hβH) with hlt | rfl | hgt
  · have hsβH : succ β ∈ H := cH.limit β hβH
    refine vRank_mono_mem oH (cH.limit (succ β) hsβH) (up x y) ?_
    refine (mem_vRank_succ_iff (oH.mem hsβH)).mpr fun w hw => ?_
    rcases mem_up.mp hw with rfl | rfl
    · exact vRank_mono_mem (oH.mem hsβH) (self_mem_succ β) w
        (hmono (succ α) β w (oH.mem hαH).succ (oH.mem hβH) (hsub_succ α β (oH.mem hαH) (oH.mem hβH) hlt) hx')
    · exact hy'
  · have hsαH : succ α ∈ H := cH.limit α hαH
    refine vRank_mono_mem oH (cH.limit (succ α) hsαH) (up x y) ?_
    refine (mem_vRank_succ_iff (oH.mem hsαH)).mpr fun w hw => ?_
    rcases mem_up.mp hw with rfl | rfl
    · exact hx'
    · exact hy'
  · have hsαH : succ α ∈ H := cH.limit α hαH
    refine vRank_mono_mem oH (cH.limit (succ α) hsαH) (up x y) ?_
    refine (mem_vRank_succ_iff (oH.mem hsαH)).mpr fun w hw => ?_
    rcases mem_up.mp hw with rfl | rfl
    · exact hx'
    · exact vRank_mono_mem (oH.mem hsαH) (self_mem_succ α) w
        (hmono (succ β) α w (oH.mem hβH).succ (oH.mem hαH) (hsub_succ β α (oH.mem hβH) (oH.mem hαH) hgt) hy')

private theorem op_mem_vRank_closed {H x y : V} (cH : ClosedRank H)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) : op x y ∈ vRank H :=
  vRank_limit_op cH.ord cH.omega_mem cH.limit hx hy

private theorem sat_ex_200 {M : V} {α : Type} (φ : Formula (Option α)) (env : α → V) :
    (Formula.ex φ).sat M env ↔ ∃ x, x ∈ M ∧ φ.sat M (extendEnv env x) := by
  simp only [Formula.ex, Formula.sat]
  exact ⟨fun h => Classical.byContradiction fun hn => h fun x hx hxφ => hn ⟨x, hx, hxφ⟩,
    fun ⟨x, hx, hxφ⟩ h => h x hx hxφ⟩

private def iffF {α : Type} (p q : Formula α) : Formula α :=
  .and (.imp p q) (.imp q p)

private theorem sat_iffF {M : V} {α : Type} {p q : Formula α} {env : α → V} :
    (iffF p q).sat M env ↔ (p.sat M env ↔ q.sat M env) := by
  unfold iffF
  simp only [Formula.sat, Formula.sat_imp]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

private theorem sat_and_200 {M : V} {α : Type} {p q : Formula α} {env : α → V} :
    (Formula.and p q).sat M env ↔ p.sat M env ∧ q.sat M env := by
  simp only [Formula.sat]

private def isEmptyF {α : Type} (a : α) : Formula α :=
  .all (.neg (.mem none (some a)))

private theorem isEmptyF_sat {M : V} {α : Type} (hM : TransSet M) (a : α)
    (env : α → V) (ha : env a ∈ M) :
    (isEmptyF a).sat M env ↔ env a = ∅ := by
  constructor
  · intro h
    exact ext fun z => ⟨fun hz => (h z (hM _ ha z hz) hz).elim, fun hz => (not_mem_empty z hz).elim⟩
  · intro heq z _ hz
    have hz' : z ∈ env a := hz
    rw [heq] at hz'
    exact not_mem_empty z hz'

private def isSuccF {α : Type} (a b : α) : Formula α :=
  .all (iffF (.mem none (some b)) (.or (.mem none (some a)) (.eq none (some a))))

private theorem isSuccF_sat {M : V} {α : Type} (hM : TransSet M) (a b : α)
    (env : α → V) (ha : env a ∈ M) (hb : env b ∈ M) :
    (isSuccF a b).sat M env ↔ env b = succ (env a) := by
  constructor
  · intro h
    refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · have hzM : z ∈ M := hM _ hb z hz
      have hi := (sat_iffF.mp (h z hzM)).mp hz
      exact mem_succ.mpr (Formula.sat_or.mp hi)
    · have hzM : z ∈ M := by
        rcases mem_succ.mp hz with h' | rfl
        · exact hM _ ha z h'
        · exact ha
      exact (sat_iffF.mp (h z hzM)).mpr (Formula.sat_or.mpr (mem_succ.mp hz))
  · intro heq z _
    exact sat_iffF.mpr (by
      rw [Formula.sat_or]
      show z ∈ env b ↔ z ∈ env a ∨ z = env a
      rw [heq]; exact mem_succ)

private def isUpF {α : Type} (a b c : α) : Formula α :=
  .all (iffF (.mem none (some c)) (.or (.eq none (some a)) (.eq none (some b))))

private theorem isUpF_sat {M : V} {α : Type} (hM : TransSet M) (a b c : α)
    (env : α → V) (ha : env a ∈ M) (hb : env b ∈ M) (hc : env c ∈ M) :
    (isUpF a b c).sat M env ↔ env c = up (env a) (env b) := by
  constructor
  · intro h
    refine ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
    · have hwM : w ∈ M := hM _ hc w hw
      have hi := (sat_iffF.mp (h w hwM)).mp hw
      exact mem_up.mpr (Formula.sat_or.mp hi)
    · have hwM : w ∈ M := by
        rcases mem_up.mp hw with rfl | rfl <;> assumption
      exact (sat_iffF.mp (h w hwM)).mpr (Formula.sat_or.mpr (mem_up.mp hw))
  · intro heq w _
    exact sat_iffF.mpr (by
      rw [Formula.sat_or]
      show w ∈ env c ↔ w = env a ∨ w = env b
      rw [heq]; exact mem_up)

private def isOpF {α : Type} (x y z : α) : Formula α :=
  .ex (.ex (.and
    (isUpF (some (some x)) (some (some x)) (some none))
    (.and
      (isUpF (some (some x)) (some (some y)) none)
      (isUpF (some none) none (some (some z))))))

private theorem isOpF_sat {M : V} {α : Type} (hM : TransSet M) (x y z : α)
    (env : α → V) (hx : env x ∈ M) (hy : env y ∈ M) (hz : env z ∈ M)
    (hs1 : up (env x) (env x) ∈ M) (hp : up (env x) (env y) ∈ M) :
    (isOpF x y z).sat M env ↔ env z = op (env x) (env y) := by
  constructor
  · intro h
    unfold isOpF at h
    obtain ⟨u, huM, h'⟩ := (sat_ex_200 _ _).mp h
    obtain ⟨v, hvM, h''⟩ := (sat_ex_200 _ _).mp h'
    obtain ⟨h1, h23⟩ := sat_and_200.mp h''
    obtain ⟨h2, h3⟩ := sat_and_200.mp h23
    have hu : u = up (env x) (env x) :=
      (isUpF_sat hM (some (some x)) (some (some x)) (some none)
        (extendEnv (extendEnv env u) v) hx hx huM).mp h1
    have hv : v = up (env x) (env y) :=
      (isUpF_sat hM (some (some x)) (some (some y)) none
        (extendEnv (extendEnv env u) v) hx hy hvM).mp h2
    have hze : env z = up u v :=
      (isUpF_sat hM (some none) none (some (some z))
        (extendEnv (extendEnv env u) v) huM hvM hz).mp h3
    rw [hu, hv] at hze
    exact hze
  · intro heq
    unfold isOpF
    refine (sat_ex_200 _ _).mpr ⟨up (env x) (env x), hs1, (sat_ex_200 _ _).mpr
      ⟨up (env x) (env y), hp, sat_and_200.mpr ⟨?_, sat_and_200.mpr ⟨?_, ?_⟩⟩⟩⟩
    · exact (isUpF_sat hM (some (some x)) (some (some x)) (some none)
        (extendEnv (extendEnv env (up (env x) (env x))) (up (env x) (env y))) hx hx hs1).mpr rfl
    · exact (isUpF_sat hM (some (some x)) (some (some y)) none
        (extendEnv (extendEnv env (up (env x) (env x))) (up (env x) (env y))) hx hy hp).mpr rfl
    · exact (isUpF_sat hM (some none) none (some (some z))
        (extendEnv (extendEnv env (up (env x) (env x))) (up (env x) (env y))) hs1 hp hz).mpr heq

private theorem elem_maps_empty_200 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have hsrc : (isEmptyF (0 : Fin 1)).sat (vRank H) (fun _ => ∅) :=
    (isEmptyF_sat hTH (0 : Fin 1) (fun _ => ∅) h0M).mpr rfl
  have himg := (er.2 (isEmptyF (0 : Fin 1)) (fun _ => ∅) (fun _ => h0M)).mp hsrc
  exact (isEmptyF_sat hTH (0 : Fin 1) (fun _ => app r ∅) (er.1.app h0M)).mp himg

private theorem elem_maps_succ_200 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (haM : a ∈ vRank H) (hsaM : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  let env : Fin 2 → V := fun | ⟨0, _⟩ => a | ⟨1, _⟩ => succ a
  have hsrc : (isSuccF (0 : Fin 2) (1 : Fin 2)).sat (vRank H) env :=
    (isSuccF_sat hTH (0 : Fin 2) (1 : Fin 2) env haM hsaM).mpr rfl
  have himg := (er.2 (isSuccF (0 : Fin 2) (1 : Fin 2)) env
    (fun | ⟨0, _⟩ => haM | ⟨1, _⟩ => hsaM)).mp hsrc
  exact (isSuccF_sat hTH (0 : Fin 2) (1 : Fin 2) (fun i => app r (env i))
    (er.1.app haM) (er.1.app hsaM)).mp himg

private theorem elem_fixes_mem_omega_200 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) ?_ ?_
  · exact elem_maps_empty_200 cH er
  · intro n hn ih
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have hsnM : succ n ∈ vRank H :=
      ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
    have h := elem_maps_succ_200 cH er hnM hsnM
    rwa [ih] at h

private theorem elem_fixes_omega_200 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn : ∀ n, n ∈ omega V → app r n = n := elem_fixes_mem_omega_200 cH er
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem empty_mem_omega)
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (er.toElemEmb.preserves hnM hwM).mp hn
    rwa [hfixn n hn] at h
  let φLim : Formula (Fin 1) :=
    .all (.imp (.mem none (some (0 : Fin 1)))
      (.or (isEmptyF none)
           (.ex (.and (.mem none (some (some (0 : Fin 1))))
                      (isSuccF none (some none))))))
  have hsrc : φLim.sat (vRank H) (fun _ => omega V) := fun x hxM => by
    rw [Formula.sat_imp, Formula.sat_or]
    intro hx
    rcases omega_zero_or_succ hx with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl ((isEmptyF_sat hTH none _ h0M).mpr rfl)
    · have hyM : y ∈ vRank H := hTH _ hwM y hy
      exact Or.inr ((sat_ex_200 _ _).mpr ⟨y, hyM, sat_and_200.mpr ⟨hy,
        (isSuccF_sat hTH none (some none) _ hyM hxM).mpr rfl⟩⟩)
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
      rw [Formula.sat_imp]; intro hx y _
      rw [Formula.sat_imp]; intro hy
      exact ord_omega.1 x hx y hy
    have hmts : φMemTrans.sat (vRank H) (fun _ => omega V) := fun x _ => by
      rw [Formula.sat_imp]; intro hx a _
      rw [Formula.sat_imp]; intro ha b _
      rw [Formula.sat_imp]; intro hb
      exact ord_omega.2 x hx a ha b hb
    have hts' := (er.2 φTrans (fun _ => omega V) (fun _ => hwM)).mp hts
    have hmts' := (er.2 φMemTrans (fun _ => omega V) (fun _ => hwM)).mp hmts
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · have hxM : x ∈ vRank H := hTH _ (er.1.app hwM) x hx
      have hyM : y ∈ vRank H := hTH _ hxM y hy
      exact (Formula.sat_imp.mp ((Formula.sat_imp.mp (hts' x hxM)) hx y hyM)) hy
    · have hxM : x ∈ vRank H := hTH _ (er.1.app hwM) x hx
      have haM : a ∈ vRank H := hTH _ hxM a ha
      have hbM : b ∈ vRank H := hTH _ haM b hb
      exact (Formula.sat_imp.mp ((Formula.sat_imp.mp ((Formula.sat_imp.mp (hmts' x hxM)) hx a haM)) ha b hbM)) hb
  have hsub2 : app r (omega V) ⊆ omega V := by
    intro x hx
    have hxM : x ∈ vRank H := hTH _ (er.1.app hwM) x hx
    rcases (hord_rw.mem hx).trichotomy ord_omega with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hhi := Formula.sat_or.mp ((Formula.sat_imp.mp (himg x hxM)) hx)
      rcases hhi with h0 | hsucc_ex
      · have hx0 : x = ∅ := (isEmptyF_sat hTH none _ hxM).mp h0
        have he : (∅ : V) ∈ omega V := empty_mem_omega
        rw [← hx0, heq] at he
        exact mem_not_self (omega V) he
      · obtain ⟨y, hyM, hy_and⟩ := (sat_ex_200 _ _).mp hsucc_ex
        obtain ⟨_, hsucc⟩ := sat_and_200.mp hy_and
        have hx_eq : x = succ y := (isSuccF_sat hTH none (some none) _ hyM hxM).mp hsucc
        have hy_lt : y ∈ omega V := by rw [← heq, hx_eq]; exact self_mem_succ y
        have hsy_lt : succ y ∈ omega V := succ_mem_omega hy_lt
        rw [← hx_eq, heq] at hsy_lt
        exact mem_not_self (omega V) hsy_lt
    · exfalso
      have hmem_ω : omega V ∈ app r (omega V) := hord_rw.mem_trans hx hgt
      have hhi := Formula.sat_or.mp ((Formula.sat_imp.mp (himg (omega V) hwM)) hmem_ω)
      rcases hhi with h0 | hsucc_ex
      · have hω0 : omega V = ∅ := (isEmptyF_sat hTH none _ hwM).mp h0
        have he : (∅ : V) ∈ omega V := empty_mem_omega
        rw [hω0] at he
        exact not_mem_empty ∅ he
      · obtain ⟨y, hyM, hy_and⟩ := (sat_ex_200 _ _).mp hsucc_ex
        obtain ⟨_, hsucc⟩ := sat_and_200.mp hy_and
        have hω_eq : omega V = succ y := (isSuccF_sat hTH none (some none) _ hyM hwM).mp hsucc
        have hy_ω : y ∈ omega V := by rw [hω_eq]; exact self_mem_succ y
        have hsy_ω : succ y ∈ omega V := succ_mem_omega hy_ω
        rw [← hω_eq] at hsy_ω
        exact mem_not_self _ hsy_ω
  exact ext fun x => ⟨fun hx => hsub2 x hx, fun hx => hsub1 x hx⟩

private theorem elem_op_mem_iff_200 {H r x y f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hf : f ∈ vRank H) :
    op x y ∈ f ↔ op (app r x) (app r y) ∈ app r f := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hsx : up x x ∈ vRank H := up_mem_vRank_closed cH hx hx
  have hpxy : up x y ∈ vRank H := up_mem_vRank_closed cH hx hy
  have hoxy : op x y ∈ vRank H := op_mem_vRank_closed cH hx hy
  have hsrx : up (app r x) (app r x) ∈ vRank H := up_mem_vRank_closed cH (er.1.app hx) (er.1.app hx)
  have hprxy : up (app r x) (app r y) ∈ vRank H := up_mem_vRank_closed cH (er.1.app hx) (er.1.app hy)
  have horxy : op (app r x) (app r y) ∈ vRank H := op_mem_vRank_closed cH (er.1.app hx) (er.1.app hy)
  let φ : Formula (Fin 3) :=
    .ex (.and (isOpF (some (0 : Fin 3)) (some (1 : Fin 3)) none)
              (.mem none (some (2 : Fin 3))))
  let env : Fin 3 → V := fun | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => f
  have hsrc : φ.sat (vRank H) env ↔ op x y ∈ f := by
    constructor
    · intro h
      obtain ⟨z, hzM, hz_and⟩ := (sat_ex_200 _ _).mp h
      obtain ⟨hop, hzmem⟩ := sat_and_200.mp hz_and
      have hze : z = op x y := (isOpF_sat hTH (some (0 : Fin 3)) (some (1 : Fin 3)) none (extendEnv env z) hx hy hzM hsx hpxy).mp hop
      rwa [← hze]
    · intro hm
      exact (sat_ex_200 _ _).mpr ⟨op x y, hoxy, sat_and_200.mpr
        ⟨(isOpF_sat hTH (some (0 : Fin 3)) (some (1 : Fin 3)) none (extendEnv env (op x y)) hx hy hoxy hsx hpxy).mpr rfl, hm⟩⟩
  have himg : φ.sat (vRank H) (fun i => app r (env i)) ↔ op (app r x) (app r y) ∈ app r f := by
    constructor
    · intro h
      obtain ⟨z, hzM, hz_and⟩ := (sat_ex_200 _ _).mp h
      obtain ⟨hop, hzmem⟩ := sat_and_200.mp hz_and
      have hze : z = op (app r x) (app r y) :=
        (isOpF_sat hTH (some (0 : Fin 3)) (some (1 : Fin 3)) none (extendEnv (fun i => app r (env i)) z) (er.1.app hx) (er.1.app hy) hzM hsrx hprxy).mp hop
      rwa [← hze]
    · intro hm
      exact (sat_ex_200 _ _).mpr ⟨op (app r x) (app r y), horxy, sat_and_200.mpr
        ⟨(isOpF_sat hTH (some (0 : Fin 3)) (some (1 : Fin 3)) none (extendEnv (fun i => app r (env i)) (op (app r x) (app r y))) (er.1.app hx) (er.1.app hy) horxy hsrx hprxy).mpr rfl, hm⟩⟩
  exact hsrc.symm.trans ((er.2 φ env (fun | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hf)).trans himg)

private theorem elem_isFun_omega_app_eq_200 {H r g : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hgM : g ∈ vRank H) (hg_fun : IsFun g (omega V) (vRank H)) :
    (∀ n, n ∈ omega V → ∃ y, op n y ∈ app r g ∧ ∀ y', op n y' ∈ app r g → y' = y) ∧
    (∀ n, n ∈ omega V → ∀ y, op n y ∈ app r g → y = app r (app g n)) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hfixn : ∀ n, n ∈ omega V → app r n = n := elem_fixes_mem_omega_200 cH er
  have hfun_uniq : ∀ n, n ∈ omega V → ∀ y, op n y ∈ app r g → y = app r (app g n) := by
    intro n hn y hy
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have hgnM : app g n ∈ vRank H := hg_fun.app hn
    have hyM : y ∈ vRank H := by
      have hopM : op n y ∈ vRank H := hTH _ (er.1.app hgM) _ hy
      have hpM : up n y ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
      exact hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
    let φU2 : Formula (Fin 3) :=
      .all (.imp (.ex (.and (isOpF (some (some (0 : Fin 3))) (some none) none)
                            (.mem none (some (some (1 : Fin 3))))))
                 (.eq none (some (2 : Fin 3))))
    let e3 : Fin 3 → V := fun | ⟨0, _⟩ => n | ⟨1, _⟩ => g | ⟨2, _⟩ => app g n
    have hs : φU2.sat (vRank H) e3 := fun z hzM => by
      rw [Formula.sat_imp]
      intro h
      obtain ⟨w, hwM, hw_and⟩ := (sat_ex_200 _ _).mp h
      obtain ⟨hop, hmem⟩ := sat_and_200.mp hw_and
      have hsn : up n n ∈ vRank H := up_mem_vRank_closed cH hnM hnM
      have hpnz : up n z ∈ vRank H := up_mem_vRank_closed cH hnM hzM
      have hw_eq : w = op n z := (isOpF_sat hTH _ _ _ _ hnM hzM hwM hsn hpnz).mp hop
      rw [hw_eq] at hmem
      exact (hg_fun.op_mem.mp hmem).2
    have hi := (er.2 φU2 e3 (fun | ⟨0, _⟩ => hnM | ⟨1, _⟩ => hgM | ⟨2, _⟩ => hgnM)).mp hs
    have hsn : up n n ∈ vRank H := up_mem_vRank_closed cH hnM hnM
    have hpny : up n y ∈ vRank H := up_mem_vRank_closed cH hnM hyM
    have hony : op n y ∈ vRank H := op_mem_vRank_closed cH hnM hyM
    have harg : (Formula.ex (.and (isOpF (some (some (0 : Fin 3))) (some none) none)
        (.mem none (some (some (1 : Fin 3)))))).sat (vRank H)
        (extendEnv (fun i => app r (e3 i)) y) :=
      (sat_ex_200 _ _).mpr ⟨op n y, hony, sat_and_200.mpr
        ⟨(isOpF_sat hTH (some (some (0 : Fin 3))) (some none) none (extendEnv (extendEnv (fun i => app r (e3 i)) y) (op n y)) (by simp [extendEnv, e3, hfixn n hn, hnM]) hyM hony (by simp [extendEnv, e3, hfixn n hn, hsn]) (by simp [extendEnv, e3, hfixn n hn, hpny])).mpr (by simp [extendEnv, e3, hfixn n hn]), hy⟩⟩
    exact Formula.sat_imp.mp (hi y hyM) harg
  refine ⟨fun n hn => ?_, hfun_uniq⟩
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hgnM : app g n ∈ vRank H := hg_fun.app hn
  have hop_img : op n (app r (app g n)) ∈ app r g := by
    have h := (elem_op_mem_iff_200 cH er hnM hgnM hgM).mp (hg_fun.op_mem.mpr ⟨hn, rfl⟩)
    rwa [hfixn n hn] at h
  exact ⟨app r (app g n), hop_img, fun y hy => hfun_uniq n hn y hy⟩

private theorem elem_range_omega_iff_200 {H r g S : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hgM : g ∈ vRank H) (hSM : S ∈ vRank H)
    (hg_fun : IsFun g (omega V) (vRank H))
    (hS_iff : ∀ y, y ∈ S ↔ ∃ n, n ∈ omega V ∧ y = app g n) :
    ∀ y, y ∈ app r S ↔ ∃ n, n ∈ omega V ∧ y = app r (app g n) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_200 cH er
  have ⟨_, huniq_val⟩ := elem_isFun_omega_app_eq_200 cH er hgM hg_fun
  let φFwd : Formula (Fin 3) :=
    .all (.imp (.mem none (some (0 : Fin 3)))
      (.ex (.and (.mem none (some (some (1 : Fin 3))))
        (.ex (.and (isOpF (some none) (some (some none)) none)
                   (.mem none (some (some (some (2 : Fin 3))))))))))
  let env : Fin 3 → V := fun | ⟨0, _⟩ => S | ⟨1, _⟩ => omega V | ⟨2, _⟩ => g
  have hsrc : φFwd.sat (vRank H) env := fun y _ => by
    rw [Formula.sat_imp]
    intro hy
    obtain ⟨n, hn, rfl⟩ := (hS_iff y).mp hy
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have hgnM : app g n ∈ vRank H := hg_fun.app hn
    have hsn : up n n ∈ vRank H := up_mem_vRank_closed cH hnM hnM
    have hpn : up n (app g n) ∈ vRank H := up_mem_vRank_closed cH hnM hgnM
    have hon : op n (app g n) ∈ vRank H := op_mem_vRank_closed cH hnM hgnM
    refine (sat_ex_200 _ _).mpr ⟨n, hnM, sat_and_200.mpr ⟨hn, (sat_ex_200 _ _).mpr
      ⟨op n (app g n), hon, sat_and_200.mpr
        ⟨(isOpF_sat hTH (some none) (some (some none)) none (extendEnv (extendEnv (extendEnv env (app g n)) n) (op n (app g n))) hnM hgnM hon hsn hpn).mpr rfl, hg_fun.op_mem.mpr ⟨hn, rfl⟩⟩⟩⟩⟩
  have himg := (er.2 φFwd env (fun | ⟨0, _⟩ => hSM | ⟨1, _⟩ => hwM | ⟨2, _⟩ => hgM)).mp hsrc
  intro y
  constructor
  · intro hy
    have hyM : y ∈ vRank H := hTH _ (er.1.app hSM) y hy
    have hi := Formula.sat_imp.mp (himg y hyM) hy
    obtain ⟨n, hnM, hn_and⟩ := (sat_ex_200 _ _).mp hi
    obtain ⟨hn', hrest⟩ := sat_and_200.mp hn_and
    have hn : n ∈ omega V := by
      change n ∈ app r (omega V) at hn'
      rwa [hfixω] at hn'
    obtain ⟨w, hwM', hw_and⟩ := (sat_ex_200 _ _).mp hrest
    obtain ⟨hop, hmem⟩ := sat_and_200.mp hw_and
    have hsn : up n n ∈ vRank H := up_mem_vRank_closed cH hnM hnM
    have hpn : up n y ∈ vRank H := up_mem_vRank_closed cH hnM hyM
    have hw_eq : w = op n y := (isOpF_sat hTH (some none) (some (some none)) none (extendEnv (extendEnv (extendEnv (fun i => app r (env i)) y) n) w) hnM hyM hwM' hsn hpn).mp hop
    rw [hw_eq] at hmem
    exact ⟨n, hn, huniq_val n hn y hmem⟩
  · rintro ⟨n, hn, rfl⟩
    have hgnM : app g n ∈ vRank H := hg_fun.app hn
    have hmem : app g n ∈ S := (hS_iff (app g n)).mpr ⟨n, hn, rfl⟩
    exact (er.toElemEmb.preserves hgnM hSM).mp hmem

/-! ## Section 1: Orbit `O` and Non-Fixedness Under `r₀` -/

private theorem orbit_and_graph_mem_vRankH {κ H r u : V}
    (cκ : ClosedRank κ) (cH : ClosedRank H) (hκH : κ ∈ H)
    (er : Elementary (vRank H) r) (hfixκ : app r κ = κ)
    (hu_kw : u ∈ KW κ κ) :
    let uSeq := iterOrdSeq r u
    let g := graph (omega V) (app uSeq)
    let O := repl (omega V) (app uSeq)
    (∀ n, n ∈ omega V → app uSeq n ∈ KW κ κ ∧ app uSeq n ∈ vRank (succ (succ κ))) ∧
    g ∈ vRank H ∧ IsFun g (omega V) (vRank H) ∧
    (∀ n, n ∈ omega V → app g n = app uSeq n) ∧
    O ∈ vRank (succ (succ (succ κ))) ∧ O ∈ vRank H ∧
    O ⊆ KW κ κ ∧ u ∈ O ∧
    (∀ y, y ∈ O ↔ ∃ n, n ∈ omega V ∧ y = app uSeq n) := by
  have oκ : Ord κ := cκ.ord
  have oH : Ord H := cH.ord
  let uSeq := iterOrdSeq r u
  have dr : T₁ (app r) := by definable
  have hu0 : app uSeq ∅ = u := by unfold uSeq iterOrdSeq; exact omegaRec_zero dr
  have hstep : ∀ n, n ∈ omega V → app uSeq (succ n) = app r (app uSeq n) := by
    intro n hn; unfold uSeq iterOrdSeq; exact omegaRec_succ dr hn
  have hkw : ∀ n, n ∈ omega V → app uSeq n ∈ KW κ κ := by
    have d1 : D₁ (fun n => app uSeq n ∈ KW κ κ) := by unfold uSeq iterOrdSeq; definable
    refine omega_induction _ d1 (by rw [hu0]; exact hu_kw) ?_
    intro n hn ihn
    rw [hstep n hn]
    exact (elementary_moveLaws_of_fix_kappa cκ cH hκH er hfixκ ihn).2
  have hmem_all : ∀ n, n ∈ omega V → app uSeq n ∈ KW κ κ ∧ app uSeq n ∈ vRank (succ (succ κ)) :=
    fun n hn => ⟨hkw n hn, kw_mem_vRank_succ2_200 oκ (hkw n hn)⟩
  have du : T₁ (app uSeq) := by definable
  let g := graph (omega V) (app uSeq)
  have hgM : g ∈ vRank H := by
    have hκ_s3 : succ (succ (succ κ)) ∈ H := cH.limit _ (cH.limit _ (cH.limit _ hκH))
    have hκ_s4 : succ (succ (succ (succ κ))) ∈ H := cH.limit _ hκ_s3
    refine vRank_mono_mem oH (cH.limit _ hκ_s4) g ?_
    refine (mem_vRank_succ_iff oκ.succ.succ.succ.succ).mpr fun z hz => ?_
    obtain ⟨n, hn, rfl⟩ := (mem_graph du).mp hz
    have hω_κ : omega V ∈ succ (succ κ) :=
      oκ.succ.succ.mem_trans (oκ.succ.succ.mem_trans (self_mem_succ (succ κ)) (self_mem_succ κ)) cκ.omega_mem
    have hn_V : n ∈ vRank (succ (succ κ)) :=
      ord_mem_vRank oκ.succ.succ (oκ.succ.succ.mem_trans hω_κ hn)
    have hun_V : app uSeq n ∈ vRank (succ (succ κ)) := (hmem_all n hn).2
    have hsn : up n n ∈ vRank (succ (succ (succ κ))) :=
      (mem_vRank_succ_iff oκ.succ.succ).mpr fun w hw => by
        rcases mem_up.mp hw with rfl | rfl <;> exact hn_V
    have hpn : up n (app uSeq n) ∈ vRank (succ (succ (succ κ))) :=
      (mem_vRank_succ_iff oκ.succ.succ).mpr fun w hw => by
        rcases mem_up.mp hw with rfl | rfl
        · exact hn_V
        · exact hun_V
    exact (mem_vRank_succ_iff oκ.succ.succ.succ).mpr fun w hw => by
      rcases mem_up.mp hw with rfl | rfl
      · exact hsn
      · exact hpn
  have hg_fun : IsFun g (omega V) (vRank H) :=
    isFun_graph du (fun n hn => kw_mem_vRankH_200 cH hκH (hkw n hn))
  have hgn_eq : ∀ n, n ∈ omega V → app g n = app uSeq n := fun n hn => app_graph du hn
  let O := repl (omega V) (app uSeq)
  have hO_iff : ∀ y, y ∈ O ↔ ∃ n, n ∈ omega V ∧ y = app uSeq n := fun y => mem_repl du
  have hO_V3 : O ∈ vRank (succ (succ (succ κ))) :=
    (mem_vRank_succ_iff oκ.succ.succ).mpr fun y hy => by
      obtain ⟨n, hn, rfl⟩ := (hO_iff y).mp hy
      exact (hmem_all n hn).2
  have hO_VH : O ∈ vRank H :=
    vRank_mono_mem oH (cH.limit _ (cH.limit _ (cH.limit _ hκH))) O hO_V3
  have hO_sub : O ⊆ KW κ κ := fun y hy => by
    obtain ⟨n, hn, rfl⟩ := (hO_iff y).mp hy
    exact hkw n hn
  have hu_O : u ∈ O := (hO_iff u).mpr ⟨∅, empty_mem_omega, hu0.symm⟩
  exact ⟨hmem_all, hgM, hg_fun, hgn_eq, hO_V3, hO_VH, hO_sub, hu_O, hO_iff⟩

/-- **Theorem 1 (`oneExtendible_intI3_orbit_strict_subset_under_r0`)**:
    Under `1-ext(κ, H, p)` and `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
    for the witness `(t₀, x₀)` with `r₀ := app p t₀`, `u := trace p κ κ`,
    `uSeq := iterOrdSeq r₀ u`, and `O := repl (omega V) (app uSeq)`:
    - `O ∈ vRank (succ (succ (succ κ)))`, `O ∈ vRank H`, `O ⊆ KW κ κ`, `u ∈ O`,
    - `∀ y, y ∈ app r₀ O ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (succ n)`,
    - `app r₀ O ⊆ O`, `u ∉ app r₀ O`, and `app r₀ O ≠ O`. -/
theorem oneExtendible_intI3_orbit_strict_subset_under_r0 {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let u := trace p κ κ
      let uSeq := iterOrdSeq r₀ u
      let O := repl (omega V) (app uSeq)
      O ∈ vRank (succ (succ (succ κ))) ∧
      O ∈ vRank H ∧
      O ⊆ KW κ κ ∧
      u ∈ O ∧
      (∀ y, y ∈ app r₀ O ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (succ n)) ∧
      app r₀ O ⊆ O ∧
      u ∉ app r₀ O ∧
      app r₀ O ≠ O := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hu0, hstep, hmem_all, _, _, _, hinj⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let u := trace p κ κ
  let uSeq := iterOrdSeq r₀ u
  let g := graph (omega V) (app uSeq)
  let O := repl (omega V) (app uSeq)
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have hu_kw : u ∈ KW κ κ := by have h := (hmem_all ∅ empty_mem_omega).1; rwa [hu0] at h
  obtain ⟨_, hgM, hg_fun, hgn_eq, hO_V3, hO_VH, hO_sub, hu_O, hO_iff⟩ :=
    orbit_and_graph_mem_vRankH cκ cH hκH er₀ hfixκ hu_kw
  have hO_iff_g : ∀ y, y ∈ O ↔ ∃ n, n ∈ omega V ∧ y = app g n := fun y =>
    (hO_iff y).trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, hy.trans (hgn_eq n hn).symm⟩,
      fun ⟨n, hn, hy⟩ => ⟨n, hn, hy.trans (hgn_eq n hn)⟩⟩
  have hrO_iff : ∀ y, y ∈ app r₀ O ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (succ n) := fun y => by
    have h := elem_range_omega_iff_200 cH er₀ hgM hO_VH hg_fun hO_iff_g y
    refine h.trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩, fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩⟩
    · rw [hgn_eq n hn, ← hstep n hn] at hy; exact hy
    · rw [hgn_eq n hn, ← hstep n hn]; exact hy
  have hsub : app r₀ O ⊆ O := fun y hy => by
    obtain ⟨n, hn, rfl⟩ := (hrO_iff y).mp hy
    exact (hO_iff _).mpr ⟨succ n, succ_mem_omega hn, rfl⟩
  have hunot : u ∉ app r₀ O := fun h => by
    obtain ⟨n, hn, heq⟩ := (hrO_iff u).mp h
    have h0 : app uSeq ∅ = app uSeq (succ n) := hu0.trans heq
    have hne : (∅ : V) ≠ succ n := fun e => not_mem_empty n (e ▸ self_mem_succ n)
    exact hinj ∅ empty_mem_omega (succ n) (succ_mem_omega hn) hne h0
  have hne : app r₀ O ≠ O := fun e => hunot (e.symm ▸ hu_O)
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hO_V3, hO_VH, hO_sub, hu_O, hrO_iff, hsub, hunot, hne⟩

/-- **Theorem 1b (`no_1extendible_intI3_with_r0_fixed_trace_orbit`)**:
    Under `1-ext(κ, H, p)` and `IsIntElem (vRank κ) q`, `r₀ := app p t₀` cannot fix `O`. -/
theorem no_1extendible_intI3_with_r0_fixed_trace_orbit {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀,
      Elementary (vRank κ) t₀ ∧
      app (app p t₀) κ = κ ∧
      app (app p t₀) (repl (omega V) (app (iterOrdSeq (app p t₀) (trace p κ κ)))) ≠
        repl (omega V) (app (iterOrdSeq (app p t₀) (trace p κ κ))) := by
  obtain ⟨t₀, _, et₀, _, _, hfixκ, _, _, _, _, _, _, _, hne⟩ :=
    oneExtendible_intI3_orbit_strict_subset_under_r0 oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, et₀, hfixκ, hne⟩

/-- **Theorem 1c (`no_1extendible_intI3_with_r0_fixed_param_defining_trace_orbit`)**:
    No `r₀`-fixed parameter `a ∈ vRank H` can uniquely define `O` over `vRank H`
    via any first-order formula `φ : Formula (Fin 2)`. -/
theorem no_1extendible_intI3_with_r0_fixed_param_defining_trace_orbit {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀,
      Elementary (vRank κ) t₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let O := repl (omega V) (app (iterOrdSeq r₀ (trace p κ κ)))
      ∀ (a : V) (φ : Formula (Fin 2)),
        a ∈ vRank H → app r₀ a = a →
        φ.sat (vRank H) (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => O) →
        (∀ X, X ∈ vRank H → φ.sat (vRank H) (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => X) → X = O) →
        False := by
  obtain ⟨t₀, _, et₀, _, _, hfixκ, _, hO_VH, _, _, _, _, _, hne⟩ :=
    oneExtendible_intI3_orbit_strict_subset_under_r0 oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let O := repl (omega V) (app (iterOrdSeq r₀ (trace p κ κ)))
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  refine ⟨t₀, et₀, hfixκ, fun a φ ha hfixa hsat huniq => ?_⟩
  let env : Fin 2 → V := fun | ⟨0, _⟩ => a | ⟨1, _⟩ => O
  have himg := (er₀.2 φ env (fun | ⟨0, _⟩ => ha | ⟨1, _⟩ => hO_VH)).mp hsat
  have hfun : (fun i : Fin 2 => app r₀ (env i)) = (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => app r₀ O) := by
    funext i; match i with | ⟨0, _⟩ => exact hfixa | ⟨1, _⟩ => rfl
  rw [hfun] at himg
  exact hne (huniq (app r₀ O) (er₀.1.app hO_VH) himg)

/-! ## Section 2: Strictly Descending `ω`-Chain of Orbit Tails with Empty Intersection -/

def wAdd (k n : V) : V :=
  app (omegaRec k succ) n

private theorem wAdd_zero (k : V) : wAdd k ∅ = k := by
  unfold wAdd; exact omegaRec_zero (by definable)

private theorem wAdd_succ {k n : V} (hn : n ∈ omega V) : wAdd k (succ n) = succ (wAdd k n) := by
  unfold wAdd; exact omegaRec_succ (by definable) hn

private theorem wAdd_omega_mem {k n : V} (hk : k ∈ omega V) (hn : n ∈ omega V) :
    wAdd k n ∈ omega V := by
  have d1 : D₁ (fun m => wAdd k m ∈ omega V) := by unfold wAdd; definable
  have hall := omega_induction (fun m => wAdd k m ∈ omega V) d1 (by rw [wAdd_zero]; exact hk)
    (fun m hm ihm => by rw [wAdd_succ hm]; exact succ_mem_omega ihm)
  exact hall n hn

private theorem wAdd_zero_left_omega {n : V} (hn : n ∈ omega V) : wAdd (∅ : V) n = n := by
  have d0 : D₁ (fun m => wAdd (∅ : V) m = m) := by unfold wAdd; definable
  have hall := omega_induction (fun m => wAdd (∅ : V) m = m) d0 (wAdd_zero (∅ : V))
    (fun m hm ihm => by rw [wAdd_succ hm, ihm])
  exact hall n hn

private theorem wAdd_succ_left_omega {k n : V} (_hk : k ∈ omega V) (hn : n ∈ omega V) :
    wAdd (succ k) n = succ (wAdd k n) := by
  have d1 : D₁ (fun m => wAdd (succ k) m = succ (wAdd k m)) := by unfold wAdd; definable
  have hall := omega_induction (fun m => wAdd (succ k) m = succ (wAdd k m)) d1
    (by rw [wAdd_zero, wAdd_zero])
    (fun m hm ihm => by rw [wAdd_succ hm, wAdd_succ hm, ihm])
  exact hall n hn

private theorem wAdd_le_left {k n : V} (_hk : k ∈ omega V) (hn : n ∈ omega V) :
    k ⊆ wAdd k n := by
  have d1 : D₁ (fun m => k ⊆ wAdd k m) := by unfold wAdd; definable
  have hall := omega_induction (fun m => k ⊆ wAdd k m) d1
    (by rw [wAdd_zero]; exact fun _ h => h)
    (fun m hm ihm x hx => by rw [wAdd_succ hm]; exact mem_succ.mpr (Or.inl (ihm x hx)))
  exact hall n hn

private theorem elem_isFun_omega_mem_vRankH {H r g : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hgM : g ∈ vRank H) (hg_fun : IsFun g (omega V) (vRank H)) :
    IsFun (app r g) (omega V) (vRank H) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_200 cH er
  have ⟨huniq_ex, huniq_val⟩ := elem_isFun_omega_app_eq_200 cH er hgM hg_fun
  have hrg_app : ∀ n, n ∈ omega V → app (app r g) n = app r (app g n) := by
    intro n hn
    obtain ⟨y, hy, huniq⟩ := huniq_ex n hn
    have happ_eq : app (app r g) n = y := desc_eq hy huniq
    exact happ_eq.trans (huniq_val n hn y hy)
  let φDom : Formula (Fin 2) :=
    .all (.imp (.mem none (some (0 : Fin 2)))
      (.ex (.and (.mem none (some (some (1 : Fin 2))))
        (.ex (isOpF (some none) none (some (some none)))))))
  let env : Fin 2 → V := fun | ⟨0, _⟩ => g | ⟨1, _⟩ => omega V
  have hsrc : φDom.sat (vRank H) env := fun z _ => by
    rw [Formula.sat_imp]
    intro hz
    obtain ⟨n, hn, rfl⟩ := hg_fun.mem.mp hz
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have hgnM : app g n ∈ vRank H := hg_fun.app hn
    have hsn : up n n ∈ vRank H := up_mem_vRank_closed cH hnM hnM
    have hpn : up n (app g n) ∈ vRank H := up_mem_vRank_closed cH hnM hgnM
    have hon : op n (app g n) ∈ vRank H := op_mem_vRank_closed cH hnM hgnM
    exact (sat_ex_200 _ _).mpr ⟨n, hnM, sat_and_200.mpr ⟨hn, (sat_ex_200 _ _).mpr ⟨app g n, hgnM,
      (isOpF_sat hTH (some none) none (some (some none))
        (extendEnv (extendEnv (extendEnv env (op n (app g n))) n) (app g n))
        hnM hgnM hon hsn hpn).mpr rfl⟩⟩⟩
  have himg := (er.2 φDom env (fun | ⟨0, _⟩ => hgM | ⟨1, _⟩ => hwM)).mp hsrc
  have darg : T₁ (app (app r g)) := by definable
  refine ⟨ext fun z => ?_, fun n hn => by rw [hrg_app n hn]; exact er.1.app (hg_fun.app hn)⟩
  constructor
  · intro hz
    have hzM : z ∈ vRank H := hTH _ (er.1.app hgM) z hz
    have hi := Formula.sat_imp.mp (himg z hzM) hz
    obtain ⟨n, hnM, hn_and⟩ := (sat_ex_200 _ _).mp hi
    obtain ⟨hn', hrest⟩ := sat_and_200.mp hn_and
    obtain ⟨y, hyM, hop⟩ := (sat_ex_200 _ _).mp hrest
    have hn : n ∈ omega V := by
      change n ∈ app r (omega V) at hn'
      rwa [hfixω] at hn'
    have hsn : up n n ∈ vRank H := up_mem_vRank_closed cH hnM hnM
    have hpn : up n y ∈ vRank H := up_mem_vRank_closed cH hnM hyM
    have hze : z = op n y := (isOpF_sat hTH (some none) none (some (some none))
      (extendEnv (extendEnv (extendEnv (fun i => app r (env i)) z) n) y)
      hnM hyM hzM hsn hpn).mp hop
    rw [hze] at hz
    have hy_eq : y = app (app r g) n := (huniq_val n hn y hz).trans (hrg_app n hn).symm
    exact (mem_graph darg).mpr ⟨n, hn, by rw [hze, hy_eq]⟩
  · intro hz
    obtain ⟨n, hn, rfl⟩ := (mem_graph darg).mp hz
    rw [hrg_app n hn]
    have h := (elem_op_mem_iff_200 cH er
      (ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)) (hg_fun.app hn) hgM).mp
      (hg_fun.op_mem.mpr ⟨hn, rfl⟩)
    rwa [elem_fixes_mem_omega_200 cH er n hn] at h

/-- **Theorem 2 (`oneExtendible_intI3_forces_strictly_descending_orbit_tail_chain`)**:
    Under `1-ext(κ, H, p)` and `IsIntElem (vRank κ) q`, letting `r₀ := app p t₀`,
    `u := trace p κ κ`, `uSeq := iterOrdSeq r₀ u`, `O := repl (omega V) (app uSeq)`,
    and `OSeq := iterOrdSeq r₀ O`:
    - Object-level `ω`-chain: for every `k ∈ omega V`, `app OSeq k ∈ vRank H`,
      `∀ y, y ∈ app OSeq k ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (wAdd k n)`,
      `app OSeq (succ k) ⊆ app OSeq k`, `app uSeq k ∈ app OSeq k`,
      `app uSeq k ∉ app OSeq (succ k)`, and `app OSeq (succ k) ≠ app OSeq k`.
    - **Empty Intersection** (valid even in nonstandard models of `ZF`):
      `∀ x, (∀ k, k ∈ omega V → x ∈ app OSeq k) → False`.
    - Meta-level `Nat`-chain: for every `k : Nat`,
      `iterApp r₀ k O ∈ vRank H`, `iterApp r₀ (k + 1) O ⊆ iterApp r₀ k O`,
      `iterApp r₀ k u ∈ iterApp r₀ k O`, `iterApp r₀ k u ∉ iterApp r₀ (k + 1) O`,
      and `iterApp r₀ (k + 1) O ≠ iterApp r₀ k O`. -/
theorem oneExtendible_intI3_forces_strictly_descending_orbit_tail_chain {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let u := trace p κ κ
      let uSeq := iterOrdSeq r₀ u
      let O := repl (omega V) (app uSeq)
      let OSeq := iterOrdSeq r₀ O
      (∀ k, k ∈ omega V →
        app OSeq k ∈ vRank H ∧
        (∀ y, y ∈ app OSeq k ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (wAdd k n)) ∧
        app OSeq (succ k) ⊆ app OSeq k ∧
        app uSeq k ∈ app OSeq k ∧
        app uSeq k ∉ app OSeq (succ k) ∧
        app OSeq (succ k) ≠ app OSeq k) ∧
      (∀ x, (∀ k, k ∈ omega V → x ∈ app OSeq k) → False) ∧
      (∀ k : Nat,
        iterApp r₀ k O ∈ vRank H ∧
        iterApp r₀ (k + 1) O ⊆ iterApp r₀ k O ∧
        iterApp r₀ k u ∈ iterApp r₀ k O ∧
        iterApp r₀ k u ∉ iterApp r₀ (k + 1) O ∧
        iterApp r₀ (k + 1) O ≠ iterApp r₀ k O) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hu0, hstep, hmem_all, _, _, _, hinj⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let u := trace p κ κ
  let uSeq := iterOrdSeq r₀ u
  let g₀ := graph (omega V) (app uSeq)
  let O := repl (omega V) (app uSeq)
  let OSeq := iterOrdSeq r₀ O
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have hu_kw : u ∈ KW κ κ := by have h := (hmem_all ∅ empty_mem_omega).1; rwa [hu0] at h
  obtain ⟨_, hg₀M, hg₀_fun, hg₀_eq, _, hO_VH, _, _, hO_iff⟩ :=
    orbit_and_graph_mem_vRankH cκ cH hκH er₀ hfixκ hu_kw
  have dr₀ : T₁ (app r₀) := by definable
  have hO0 : app OSeq ∅ = O := by unfold OSeq iterOrdSeq; exact omegaRec_zero dr₀
  have hOstep : ∀ k, k ∈ omega V → app OSeq (succ k) = app r₀ (app OSeq k) := by
    intro k hk; unfold OSeq iterOrdSeq; exact omegaRec_succ dr₀ hk
  have hcore : ∀ k, k ∈ omega V →
      ∃ g, g ∈ vRank H ∧ IsFun g (omega V) (vRank H) ∧
        (∀ n, n ∈ omega V → app g n = app uSeq (wAdd k n)) ∧
        app OSeq k ∈ vRank H ∧
        (∀ y, y ∈ app OSeq k ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (wAdd k n)) := by
    have dC : D₁ (fun k =>
      ∃ g, g ∈ vRank H ∧ IsFun g (omega V) (vRank H) ∧
        (∀ n, n ∈ omega V → app g n = app uSeq (wAdd k n)) ∧
        app OSeq k ∈ vRank H ∧
        (∀ y, y ∈ app OSeq k ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (wAdd k n))) := by
      unfold OSeq uSeq iterOrdSeq; definable
    refine omega_induction (fun k => ∃ g, g ∈ vRank H ∧ IsFun g (omega V) (vRank H) ∧ (∀ n, n ∈ omega V → app g n = app uSeq (wAdd k n)) ∧ app OSeq k ∈ vRank H ∧ (∀ y, y ∈ app OSeq k ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (wAdd k n))) dC ?_ ?_
    · refine ⟨g₀, hg₀M, hg₀_fun, fun n hn => by
        rw [hg₀_eq n hn, wAdd_zero_left_omega hn], by rwa [hO0], fun y => by
        rw [hO0]
        refine (hO_iff y).trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩, fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩⟩
        · rwa [wAdd_zero_left_omega hn]
        · rwa [wAdd_zero_left_omega hn] at hy⟩
    · intro k hk ih
      obtain ⟨g, hgM, hg_fun, hg_eq, hOkM, hOk_iff⟩ := ih
      have hrgM : app r₀ g ∈ vRank H := er₀.1.app hgM
      have hrg_fun : IsFun (app r₀ g) (omega V) (vRank H) :=
        elem_isFun_omega_mem_vRankH cH er₀ hgM hg_fun
      have hrg_eq : ∀ n, n ∈ omega V → app (app r₀ g) n = app uSeq (wAdd (succ k) n) := by
        intro n hn
        have ⟨_, huniq_val⟩ := elem_isFun_omega_app_eq_200 cH er₀ hgM hg_fun
        have hspec := hrg_fun.op_mem.mpr ⟨hn, rfl⟩
        have h1 : app (app r₀ g) n = app r₀ (app g n) := huniq_val n hn _ hspec
        rw [h1, hg_eq n hn, ← hstep (wAdd k n) (wAdd_omega_mem hk hn),
            wAdd_succ_left_omega hk hn]
      have hOk_iff_g : ∀ y, y ∈ app OSeq k ↔ ∃ n, n ∈ omega V ∧ y = app g n := fun y =>
        (hOk_iff y).trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, hy.trans (hg_eq n hn).symm⟩,
          fun ⟨n, hn, hy⟩ => ⟨n, hn, hy.trans (hg_eq n hn)⟩⟩
      have hOskM : app OSeq (succ k) ∈ vRank H := by
        rw [hOstep k hk]; exact er₀.1.app hOkM
      have hOsk_iff : ∀ y, y ∈ app OSeq (succ k) ↔
          ∃ n, n ∈ omega V ∧ y = app uSeq (wAdd (succ k) n) := fun y => by
        rw [hOstep k hk]
        have h := elem_range_omega_iff_200 cH er₀ hgM hOkM hg_fun hOk_iff_g y
        refine h.trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩, fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩⟩
        · rw [hg_eq n hn, ← hstep (wAdd k n) (wAdd_omega_mem hk hn),
              ← wAdd_succ_left_omega hk hn] at hy
          exact hy
        · rw [hg_eq n hn, ← hstep (wAdd k n) (wAdd_omega_mem hk hn),
              ← wAdd_succ_left_omega hk hn]
          exact hy
      exact ⟨app r₀ g, hrgM, hrg_fun, hrg_eq, hOskM, hOsk_iff⟩
  have hobj : ∀ k, k ∈ omega V →
      app OSeq k ∈ vRank H ∧
      (∀ y, y ∈ app OSeq k ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (wAdd k n)) ∧
      app OSeq (succ k) ⊆ app OSeq k ∧
      app uSeq k ∈ app OSeq k ∧
      app uSeq k ∉ app OSeq (succ k) ∧
      app OSeq (succ k) ≠ app OSeq k := by
    intro k hk
    obtain ⟨_, _, _, _, hOkM, hOk_iff⟩ := hcore k hk
    obtain ⟨_, _, _, _, _, hOsk_iff⟩ := hcore (succ k) (succ_mem_omega hk)
    have hsub : app OSeq (succ k) ⊆ app OSeq k := fun y hy => by
      obtain ⟨n, hn, rfl⟩ := (hOsk_iff y).mp hy
      have heq : wAdd (succ k) n = wAdd k (succ n) :=
        (wAdd_succ_left_omega hk hn).trans
          (wAdd_succ hn).symm
      rw [heq]
      exact (hOk_iff _).mpr ⟨succ n, succ_mem_omega hn, rfl⟩
    have hmem : app uSeq k ∈ app OSeq k :=
      (hOk_iff _).mpr ⟨∅, empty_mem_omega, by rw [wAdd_zero]⟩
    have hnot : app uSeq k ∉ app OSeq (succ k) := fun h => by
      obtain ⟨n, hn, heq⟩ := (hOsk_iff _).mp h
      have hkeq : k = wAdd (succ k) n := by
        exact Classical.byContradiction fun hne => hinj k hk (wAdd (succ k) n) (wAdd_omega_mem (succ_mem_omega hk) hn) hne heq
      have hle : succ k ⊆ wAdd (succ k) n := wAdd_le_left (succ_mem_omega hk) hn
      rw [← hkeq] at hle
      exact mem_not_self k (hle k (self_mem_succ k))
    have hne : app OSeq (succ k) ≠ app OSeq k := fun e => hnot (e.symm ▸ hmem)
    exact ⟨hOkM, hOk_iff, hsub, hmem, hnot, hne⟩
  have hempty : ∀ x, (∀ k, k ∈ omega V → x ∈ app OSeq k) → False := by
    intro x hx
    obtain ⟨_, hO0_iff, _, _, _, _⟩ := hobj ∅ empty_mem_omega
    obtain ⟨n, hn, rfl⟩ := (hO0_iff x).mp (hx ∅ empty_mem_omega)
    rw [wAdd_zero_left_omega hn] at hx
    exact (hobj n hn).2.2.2.2.1 (hx (succ n) (succ_mem_omega hn))
  let emb : Nat → V := fun k => Nat.rec (∅ : V) (fun _ a => succ a) k
  have hemb_ω : ∀ k : Nat, emb k ∈ omega V := fun k => by
    induction k with
    | zero => exact empty_mem_omega
    | succ k ih => exact succ_mem_omega ih
  have hiter_succ : ∀ (x : V) (k : Nat), iterApp r₀ (k + 1) x = app r₀ (iterApp r₀ k x) :=
    fun _ _ => rfl
  have hO_iter : ∀ k : Nat, iterApp r₀ k O = app OSeq (emb k) := fun k => by
    induction k with
    | zero => exact hO0.symm
    | succ k ih =>
      rw [hiter_succ O k, ih]
      exact (hOstep (emb k) (hemb_ω k)).symm
  have hu_iter : ∀ k : Nat, iterApp r₀ k u = app uSeq (emb k) := fun k => by
    induction k with
    | zero => exact hu0.symm
    | succ k ih =>
      rw [hiter_succ u k, ih]
      exact (hstep (emb k) (hemb_ω k)).symm
  have hmeta : ∀ k : Nat,
      iterApp r₀ k O ∈ vRank H ∧
      iterApp r₀ (k + 1) O ⊆ iterApp r₀ k O ∧
      iterApp r₀ k u ∈ iterApp r₀ k O ∧
      iterApp r₀ k u ∉ iterApp r₀ (k + 1) O ∧
      iterApp r₀ (k + 1) O ≠ iterApp r₀ k O := fun k => by
    obtain ⟨hM, _, hsub, hmem, hnot, hne⟩ := hobj (emb k) (hemb_ω k)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hO_iter k]; exact hM
    · rw [hO_iter (k + 1), hO_iter k]; exact hsub
    · rw [hu_iter k, hO_iter k]; exact hmem
    · rw [hu_iter k, hO_iter (k + 1)]; exact hnot
    · rw [hO_iter (k + 1), hO_iter k]; exact hne
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hobj, hempty, hmeta⟩

/-! ## Section 3: No `r₀`-Fixed Element or Nonempty Subset of `O` (`⊢ False`) -/

/-- **Theorem 3a (`no_1extendible_intI3_with_r0_fixed_element_of_orbit`)**:
    No element `x ∈ O` is fixed by `r₀ := app p t₀`. -/
theorem no_1extendible_intI3_with_r0_fixed_element_of_orbit {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀,
      Elementary (vRank κ) t₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let O := repl (omega V) (app (iterOrdSeq r₀ (trace p κ κ)))
      ∀ x, x ∈ O → app r₀ x = x → False := by
  obtain ⟨t₀, _, et₀, _, _, hfixκ, _, hstep, _, _, _, _, hinj⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  have du : T₁ (app uSeq) := by definable
  refine ⟨t₀, et₀, hfixκ, fun x hx hfixx => ?_⟩
  obtain ⟨n, hn, rfl⟩ := (mem_repl du).mp hx
  have heq : app uSeq (succ n) = app uSeq n := (hstep n hn).trans hfixx
  have hne : succ n ≠ n := fun e => mem_not_self n (by have h := self_mem_succ n; rwa [e] at h)
  exact hinj (succ n) (succ_mem_omega hn) n hn hne heq

/-- **Theorem 3b (`no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_orbit`)**:
    No nonempty subset `S ∈ vRank H`, `S ⊆ O` (finite OR infinite!) is fixed by `r₀ := app p t₀`. -/
theorem no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_orbit {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀,
      Elementary (vRank κ) t₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let O := repl (omega V) (app (iterOrdSeq r₀ (trace p κ κ)))
      ∀ S, S ∈ vRank H → S ⊆ O → (∃ x, x ∈ S) → app r₀ S = S → False := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, _, et₀, _, _, hfixκ, hu0, hstep, hmem_all, _, _, _, hinj⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let u := trace p κ κ
  let uSeq := iterOrdSeq r₀ u
  let g := graph (omega V) (app uSeq)
  let O := repl (omega V) (app uSeq)
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have hu_kw : u ∈ KW κ κ := by have h := (hmem_all ∅ empty_mem_omega).1; rwa [hu0] at h
  obtain ⟨_, hgM, hg_fun, hgn_eq, _, hO_VH, _, _, hO_iff⟩ :=
    orbit_and_graph_mem_vRankH cκ cH hκH er₀ hfixκ hu_kw
  have hO_iff_g : ∀ y, y ∈ O ↔ ∃ n, n ∈ omega V ∧ y = app g n := fun y =>
    (hO_iff y).trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, hy.trans (hgn_eq n hn).symm⟩,
      fun ⟨n, hn, hy⟩ => ⟨n, hn, hy.trans (hgn_eq n hn)⟩⟩
  have hrO_iff : ∀ y, y ∈ app r₀ O ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (succ n) := fun y => by
    have h := elem_range_omega_iff_200 cH er₀ hgM hO_VH hg_fun hO_iff_g y
    refine h.trans ⟨fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩, fun ⟨n, hn, hy⟩ => ⟨n, hn, ?_⟩⟩
    · rw [hgn_eq n hn, ← hstep n hn] at hy; exact hy
    · rw [hgn_eq n hn, ← hstep n hn]; exact hy
  refine ⟨t₀, et₀, hfixκ, fun S hSM hSsub ⟨x, hxS⟩ hfixS => ?_⟩
  let A : V := sep (omega V) (fun n => app uSeq n ∈ S)
  have dA : D₁ (fun n => app uSeq n ∈ S) := by unfold uSeq iterOrdSeq; definable
  have hAne : A ≠ ∅ := by
    obtain ⟨n, hn, rfl⟩ := (hO_iff x).mp (hSsub x hxS)
    exact neEmpty_of_mem ((mem_sep dA).mpr ⟨hn, hxS⟩)
  obtain ⟨n₀, hn₀A, hn₀min⟩ := ord_omega.minimal (fun _ h => ((mem_sep dA).mp h).1) hAne
  have hn₀ω : n₀ ∈ omega V := ((mem_sep dA).mp hn₀A).1
  have hun₀S : app uSeq n₀ ∈ S := ((mem_sep dA).mp hn₀A).2
  have hsub_r : app r₀ S ⊆ app r₀ O := by
    have hTH : TransSet (vRank H) := trans_vRank cH.ord
    let φSub : Formula (Fin 2) :=
      .all (.imp (.mem none (some (0 : Fin 2))) (.mem none (some (1 : Fin 2))))
    have hsrc : φSub.sat (vRank H) (fun | ⟨0, _⟩ => S | ⟨1, _⟩ => O) :=
      fun z _ => Formula.sat_imp.mpr (hSsub z)
    have himg := (er₀.2 φSub (fun | ⟨0, _⟩ => S | ⟨1, _⟩ => O)
      (fun | ⟨0, _⟩ => hSM | ⟨1, _⟩ => hO_VH)).mp hsrc
    exact fun z hz => Formula.sat_imp.mp (himg z (hTH _ (er₀.1.app hSM) z hz)) hz
  have hun₀_rO : app uSeq n₀ ∈ app r₀ O := hsub_r _ (hfixS.symm ▸ hun₀S)
  obtain ⟨m, hmω, heq⟩ := (hrO_iff _).mp hun₀_rO
  have hn₀_eq : n₀ = succ m := by
    exact Classical.byContradiction fun hne => hinj n₀ hn₀ω (succ m) (succ_mem_omega hmω) hne heq
  have hum_VH : app uSeq m ∈ vRank H :=
    kw_mem_vRankH_200 cH hκH (hmem_all m hmω).1
  have hrum_S : app r₀ (app uSeq m) ∈ app r₀ S := by
    rw [← hstep m hmω, ← heq, hfixS]; exact hun₀S
  have hum_S : app uSeq m ∈ S := (er₀.toElemEmb.preserves hum_VH hSM).mpr hrum_S
  have hmA : m ∈ A := (mem_sep dA).mpr ⟨hmω, hum_S⟩
  have hmn₀ : m ∈ n₀ := by rw [hn₀_eq]; exact self_mem_succ m
  exact mem_not_self m (hn₀min m hmA m hmn₀)

/-! ## Section 4: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_orbit_strict_subset_under_r0
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let u := trace p κ κ
        let uSeq := iterOrdSeq r₀ u
        let O := repl (omega V) (app uSeq)
        O ∈ vRank (succ (succ (succ κ))) ∧
        O ∈ vRank H ∧
        O ⊆ KW κ κ ∧
        u ∈ O ∧
        (∀ y, y ∈ app r₀ O ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (succ n)) ∧
        app r₀ O ⊆ O ∧
        u ∉ app r₀ O ∧
        app r₀ O ≠ O :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_orbit_strict_subset_under_r0 oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_trace_orbit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀,
        Elementary (vRank κ) t₀ ∧
        app (app p t₀) κ = κ ∧
        app (app p t₀) (repl (omega V) (app (iterOrdSeq (app p t₀) (trace p κ κ)))) ≠
          repl (omega V) (app (iterOrdSeq (app p t₀) (trace p κ κ))) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_trace_orbit oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_param_defining_trace_orbit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀,
        Elementary (vRank κ) t₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let O := repl (omega V) (app (iterOrdSeq r₀ (trace p κ κ)))
        ∀ (a : V) (φ : Formula (Fin 2)),
          a ∈ vRank H → app r₀ a = a →
          φ.sat (vRank H) (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => O) →
          (∀ X, X ∈ vRank H → φ.sat (vRank H) (fun | ⟨0, _⟩ => a | ⟨1, _⟩ => X) → X = O) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_param_defining_trace_orbit oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_forces_strictly_descending_orbit_tail_chain
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let u := trace p κ κ
        let uSeq := iterOrdSeq r₀ u
        let O := repl (omega V) (app uSeq)
        let OSeq := iterOrdSeq r₀ O
        (∀ k, k ∈ omega V →
          app OSeq k ∈ vRank H ∧
          (∀ y, y ∈ app OSeq k ↔ ∃ n, n ∈ omega V ∧ y = app uSeq (wAdd k n)) ∧
          app OSeq (succ k) ⊆ app OSeq k ∧
          app uSeq k ∈ app OSeq k ∧
          app uSeq k ∉ app OSeq (succ k) ∧
          app OSeq (succ k) ≠ app OSeq k) ∧
        (∀ x, (∀ k, k ∈ omega V → x ∈ app OSeq k) → False) ∧
        (∀ k : Nat,
          iterApp r₀ k O ∈ vRank H ∧
          iterApp r₀ (k + 1) O ⊆ iterApp r₀ k O ∧
          iterApp r₀ k u ∈ iterApp r₀ k O ∧
          iterApp r₀ k u ∉ iterApp r₀ (k + 1) O ∧
          iterApp r₀ (k + 1) O ≠ iterApp r₀ k O) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_strictly_descending_orbit_tail_chain oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_element_of_orbit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀,
        Elementary (vRank κ) t₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let O := repl (omega V) (app (iterOrdSeq r₀ (trace p κ κ)))
        ∀ x, x ∈ O → app r₀ x = x → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_element_of_orbit oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_orbit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀,
        Elementary (vRank κ) t₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let O := repl (omega V) (app (iterOrdSeq r₀ (trace p κ κ)))
        ∀ S, S ∈ vRank H → S ⊆ O → (∃ x, x ∈ S) → app r₀ S = S → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_nonempty_subset_of_orbit oκ oH ep cp hq cqc hcκ

end OneExtendibleTROrbitTailDescentCliff
end
end Bk
