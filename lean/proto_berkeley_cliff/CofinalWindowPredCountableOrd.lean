import TailPredCountableOrd

/-!
# Wave 37 Gen-18 Track 1: End-to-End First-Order `ZF` Refutation of
# Unbounded-Exception Cofinal-Block Window Predicate Preservation
# (`CofinalWindowPredCountableOrd.lean`)

Formalizes **Task 1 (Gen-18)** directly in `[ZF V]` and lifted to every first-order
model `m : ModelsZFAxioms V` of `ZF` (zero `AC`/`DC`/`KM`, zero `sorry`, zero custom axioms,
`-DwarningAsError=true`, `leanchecker --fresh` verified):

1. **`CofinalWindowPredCountableOrd δ`**:
   For every countable ordinal set `A ∈ [Ord]^ω` bounded by `muBlock M` (`M` a nonzero
   limit ordinal, with `muBlock M` defined purely by internal `omegaRec` ordinal addition —
   zero general ordinal multiplication needed!), and every `ClosedLimit τ` with `δ ∈ τ`
   and `A ∈ vRank τ`, there exists `q : V_τ ≺ V_τ` with `crit(q) < δ` such that
   `y ∈ A ↔ app q y ∈ A` holds ONLY on **cofinally many** half-open double-block windows
   `W_k = [muBlock M (2k), muBlock M (2k + 2))` (allowing unboundedly / cofinally many
   exceptions all the way up to `sup(A)`!).
2. **`TailPredRankBerkeleyCountableOrd.toCofinalWindowPred`**:
   Immediate implication (whenever `A` has limit supremum, `γ₀ ∈ un A` lands below some
   `muBlock M N₀`, so every `k` with `N₀ ⊆ k` has `W_k ⊆ [γ₀, τ)`).
3. **`runSet_window_pair_fixed`**:
   On any single clean double-block window `W_k = [muBlock M (2k), muBlock M (2k + 2))`,
   - even run `2k` (`evenOddAlpha M β (2k) = muBlock M (2k)`, a limit ordinal) is fixed
     by elementarity on `IsSucc` + run-length matching inside `W_k`;
   - odd run `2k + 1` (`ordAdd (muBlock M (2k + 1)) (β k)`) is fixed because any
     predecessor `u` of `succ u = α (2k + 1)` lies strictly inside `W_k`, and every
     `ordAdd (α (2k + 1)) r` (`r ∈ ω`) lies strictly inside `W_k`!
4. **`CofinalWindowPredCountableOrd.evenOdd_cofinal_fix`**:
   Cofinally many clean double-block windows pin `app q M = M` (via `muBlock_strict_mono_left`)
   and yield cofinal fixity `∀ K ∈ ω, ∃ k ∈ ω, K ⊆ k ∧ app q (β k) = β k`.
5. **`Bk.no_cofinalWindowPredCountableOrd` &
   `Bk.ModelsZFAxioms.no_cofinalWindowPredCountableOrd`**:
   Full end-to-end refutation in pure first-order `ZF` via `two_maps` and `localWitness`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Section 1: Definition & Implication from `TailPredRankBerkeleyCountableOrd` -/

/-- **Unbounded-Exception Cofinal-Block Window Predicate-Preserving Rank-Berkeley on `[Ord]^ω`:**
Exceptions to `y ∈ A ↔ app q y ∈ A` are permitted **cofinally all the way up to `sup(A)`**;
preservation is required only on cofinally many half-open double-block windows
`W_k = [muBlock M (2k), muBlock M (2k + 2))`. -/
def CofinalWindowPredCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ A M, IsCountableOrdSet A →
    Ord M → ∅ ∈ M → (∀ u, u ∈ M → succ u ∈ M) →
    (∀ x, x ∈ A → ∃ n, n ∈ omega V ∧ x ∈ app (muBlock M) n) →
    ∀ τ, ClosedLimit τ → δ ∈ τ → A ∈ vRank τ →
      ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
        (∀ K, K ∈ omega V → ∃ k, k ∈ omega V ∧ K ⊆ k ∧
          ∀ y, y ∈ vRank τ →
            app (muBlock M) (app (twoMul V) k) ⊆ y →
            y ∈ app (muBlock M) (succ (succ (app (twoMul V) k))) →
            (y ∈ A ↔ app q y ∈ A))

/-- `TailPredRankBerkeleyCountableOrd δ → CofinalWindowPredCountableOrd δ`
on all countable ordinal sets with limit supremum. -/
theorem tailPred_imp_cofinalWindow_on_limit {δ A M τ : V}
    (tp : TailPredRankBerkeleyCountableOrd δ)
    (hA : IsCountableOrdSet A) (hlim : ∀ x, x ∈ A → ∃ y, y ∈ A ∧ x ∈ y)
    (oM : Ord M) (h0M : ∅ ∈ M) (hlimM : ∀ u, u ∈ M → succ u ∈ M)
    (hAbdd : ∀ x, x ∈ A → ∃ n, n ∈ omega V ∧ x ∈ app (muBlock M) n)
    (cτ : ClosedLimit τ) (hδτ : δ ∈ τ) (hAM : A ∈ vRank τ) :
    ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      (∀ K, K ∈ omega V → ∃ k, k ∈ omega V ∧ K ⊆ k ∧
        ∀ y, y ∈ vRank τ →
          app (muBlock M) (app (twoMul V) k) ⊆ y →
          y ∈ app (muBlock M) (succ (succ (app (twoMul V) k))) →
          (y ∈ A ↔ app q y ∈ A)) := by
  obtain ⟨hB_ord, _, _, hB_le⟩ := muBlock_props oM h0M hlimM
  obtain ⟨q, γ₀, eq, hcrit, hγ₀, hpred⟩ := tp.2 A hA hlim τ cτ hδτ hAM
  obtain ⟨z, hzA, hγ0z⟩ := mem_un.mp hγ₀
  obtain ⟨N₀, hN₀_ω, hzB⟩ := hAbdd z hzA
  have hγ0_B : γ₀ ∈ app (muBlock M) N₀ := (hB_ord N₀ hN₀_ω).mem_trans hzB hγ0z
  refine ⟨q, eq, hcrit, fun K hK => ?_⟩
  let k := bin K N₀
  have hk_ω : k ∈ omega V := mem_bin_ord ord_omega hK hN₀_ω
  have hKk : K ⊆ k := fun _ w => mem_bin.mpr (.inl w)
  have hNk : N₀ ⊆ k := fun _ w => mem_bin.mpr (.inr w)
  have h2k_ω : app (twoMul V) k ∈ omega V := twoMul_mem_omega k hk_ω
  have hN_2k : N₀ ⊆ app (twoMul V) k := fun w hw => le_twoMul k hk_ω w (hNk w hw)
  have hle : N₀ = app (twoMul V) k ∨ N₀ ∈ app (twoMul V) k := by
    rcases ((ord_of_mem_omega hN₀_ω).subset_iff (ord_of_mem_omega h2k_ω)).mp hN_2k with hlt | heq
    · exact .inr hlt
    · exact .inl heq
  have hγ0_lo : γ₀ ∈ app (muBlock M) (app (twoMul V) k) := hB_le N₀ _ hN₀_ω h2k_ω hle _ hγ0_B
  refine ⟨k, hk_ω, hKk, fun y hyM hlo _ => ?_⟩
  exact hpred y hyM (fun w hw => hlo w ((hB_ord _ h2k_ω).mem_subset hγ0_lo w hw))

/-! ## Section 2: Master Single-Window Pair-Fixing Lemma (`runSet_window_pair_fixed`) -/

/-- **Theorem 18.1A (`runSet_window_pair_fixed`):**
If `q : V_τ ≺ V_τ` preserves `y ∈ runSet (evenOddAlpha M β) ↔ app q y ∈ runSet (evenOddAlpha M β)`
merely on the single half-open double-block window
`W_k = [muBlock M (2k), muBlock M (2k + 2))`, then `q` MUST fix BOTH run-heads:
`app q (α (2k)) = α (2k)` and `app q (α (2k + 1)) = α (2k + 1)`. -/
theorem runSet_window_pair_fixed {τ q M k : V} {β : V → V}
    (cτ : ClosedLimit τ) (dβ : T₁ β)
    (oM : Ord M) (h0M : ∅ ∈ M) (hlimM : ∀ u, u ∈ M → succ u ∈ M)
    (hβ_ord : ∀ n, n ∈ omega V → Ord (β n))
    (hβ_M : ∀ n, n ∈ omega V → β n ∈ M)
    (hrun_mem : runSet (evenOddAlpha M β) ∈ vRank τ)
    (eq : Elementary (vRank τ) q)
    (hk : k ∈ omega V)
    (hwin : ∀ y, y ∈ vRank τ →
      app (muBlock M) (app (twoMul V) k) ⊆ y →
      y ∈ app (muBlock M) (succ (succ (app (twoMul V) k))) →
      (y ∈ runSet (evenOddAlpha M β) ↔ app q y ∈ runSet (evenOddAlpha M β))) :
    app q (evenOddAlpha M β (app (twoMul V) k)) = evenOddAlpha M β (app (twoMul V) k) ∧
    app q (evenOddAlpha M β (succ (app (twoMul V) k))) =
      evenOddAlpha M β (succ (app (twoMul V) k)) := by
  let α := evenOddAlpha M β
  have dα : T₁ α := evenOddAlpha_df dβ
  obtain ⟨hα_ord, hα_lo, hα_hi, hE, hO⟩ := evenOddAlpha_props oM h0M hlimM hβ_ord hβ_M
  have hM := trans_vRank cτ.ord
  obtain ⟨hB_ord, hB_lim, hB_mono, hB_le⟩ := muBlock_props oM h0M hlimM
  have hadd_hi : ∀ m, m ∈ omega V → ∀ r, r ∈ omega V → ordAdd (α m) r ∈ app (muBlock M) (succ m) := by
    intro m hm
    refine omega_induction (fun r => ordAdd (α m) r ∈ app (muBlock M) (succ m)) (by definable) ?_ ?_
    · rw [ordAdd_zero]; exact hα_hi m hm
    · intro r hr ih
      rw [ordAdd_succ (hα_ord m hm) (ord_of_mem_omega hr)]
      exact hB_lim (succ m) (succ_mem_omega hm) _ ih
  have hα_mem_run : ∀ m, m ∈ omega V → α m ∈ runSet α := fun m hm =>
    (mem_runSet_iff dα).mpr ⟨m, ∅, hm,
      ord_empty.mem_of_subset_ne (ord_of_mem_omega hm).succ
        (fun _ u => (not_mem_empty _ u).elim) (neEmpty_of_mem (self_mem_succ m)).symm,
      (ordAdd_zero (α m)).symm⟩
  have hadd_in_M : ∀ m, m ∈ omega V → ∀ r, r ∈ omega V → ordAdd (α m) r ∈ vRank τ := by
    intro m hm
    refine omega_induction (fun r => ordAdd (α m) r ∈ vRank τ) (by definable) ?_ ?_
    · rw [ordAdd_zero]; exact hM _ hrun_mem _ (hα_mem_run m hm)
    · intro r hr ih
      rw [ordAdd_succ (hα_ord m hm) (ord_of_mem_omega hr)]
      exact cτ.succ_mem ih
  have hq_add_r : ∀ x, Ord x → x ∈ vRank τ → ∀ r, r ∈ omega V →
      app q (ordAdd x r) = ordAdd (app q x) r := by
    intro x ox hxM
    have oqx : Ord (app q x) := (eq.preserves_MP1 (MP.Ord_mp cτ) hxM).mp ox
    have hx_add_M : ∀ r, r ∈ omega V → ordAdd x r ∈ vRank τ := by
      refine omega_induction (fun r => ordAdd x r ∈ vRank τ) (by definable) ?_ ?_
      · rw [ordAdd_zero]; exact hxM
      · intro r hr ih; rw [ordAdd_succ ox (ord_of_mem_omega hr)]; exact cτ.succ_mem ih
    refine omega_induction (fun r => app q (ordAdd x r) = ordAdd (app q x) r) (by definable) ?_ ?_
    · rw [ordAdd_zero, ordAdd_zero]
    · intro r hr ih
      rw [ordAdd_succ ox (ord_of_mem_omega hr),
        eq.preserves_MT1 (MT.succ_mt cτ) (hx_add_M r hr),
        ih, ordAdd_succ oqx (ord_of_mem_omega hr)]
  have hnot_pred : ∀ m, m ∈ omega V → ∀ u, α m = succ u → u ∉ runSet α := by
    intro m hm u hsu hu_run
    obtain ⟨r, i, hr, hir, hu_eq⟩ := (mem_runSet_iff dα).mp hu_run
    have hi_ω : i ∈ omega V := ord_omega.mem_trans (succ_mem_omega hr) hir
    rcases (ord_of_mem_omega hr).trichotomy (ord_of_mem_omega hm) with hrm | rfl | hmr
    · have hsr_le : succ r = m ∨ succ r ∈ m := by
        have hsub : succ r ⊆ m := fun w hw => by
          rcases mem_succ.mp hw with h | rfl
          · exact (ord_of_mem_omega hm).mem_trans hrm h
          · exact hrm
        rcases ((ord_of_mem_omega (succ_mem_omega hr)).subset_iff (ord_of_mem_omega hm)).mp hsub
          with hlt | heq
        · exact .inr hlt
        · exact .inl heq
      have h1 : succ u ∈ app (muBlock M) (succ r) :=
        hB_lim (succ r) (succ_mem_omega hr) u (hu_eq ▸ hadd_hi r hr i hi_ω)
      have h2 : α m ∈ α m := hα_lo m hm _
        (hB_le (succ r) m (succ_mem_omega hr) hm hsr_le _ (hsu ▸ h1))
      exact mem_not_self _ h2
    · have h1 : α r ⊆ u := hu_eq ▸ ordAdd_le_left (ord_of_mem_omega hi_ω)
      have h2 : u ∈ α r := hsu ▸ self_mem_succ u
      exact mem_not_self _ (h1 u h2)
    · have hsm_le : succ m = r ∨ succ m ∈ r := by
        have hsub : succ m ⊆ r := fun w hw => by
          rcases mem_succ.mp hw with h | rfl
          · exact (ord_of_mem_omega hr).mem_trans hmr h
          · exact hmr
        rcases ((ord_of_mem_omega (succ_mem_omega hm)).subset_iff (ord_of_mem_omega hr)).mp hsub
          with hlt | heq
        · exact .inr hlt
        · exact .inl heq
      have h1 : α m ∈ u := by
        rw [hu_eq]
        exact ordAdd_le_left (ord_of_mem_omega hi_ω) _
          (hα_lo r hr _ (hB_le (succ m) r (succ_mem_omega hm) hr hsm_le _ (hα_hi m hm)))
      exact mem_asymm h1 (hsu ▸ self_mem_succ u)
  have hnot_end : ∀ m, m ∈ omega V → ordAdd (α m) (succ m) ∉ runSet α := by
    intro m hm hend
    obtain ⟨r, i, hr, hir, heq⟩ := (mem_runSet_iff dα).mp hend
    have hi_ω : i ∈ omega V := ord_omega.mem_trans (succ_mem_omega hr) hir
    rcases (ord_of_mem_omega hr).trichotomy (ord_of_mem_omega hm) with hrm | hrm_eq | hmr
    · have hsr_le : succ r = m ∨ succ r ∈ m := by
        have hsub : succ r ⊆ m := fun w hw => by
          rcases mem_succ.mp hw with h | rfl
          · exact (ord_of_mem_omega hm).mem_trans hrm h
          · exact hrm
        rcases ((ord_of_mem_omega (succ_mem_omega hr)).subset_iff (ord_of_mem_omega hm)).mp hsub
          with hlt | heq'
        · exact .inr hlt
        · exact .inl heq'
      have h1 : ordAdd (α r) i ∈ ordAdd (α m) (succ m) :=
        ordAdd_le_left (ord_of_mem_omega (succ_mem_omega hm)) _
          (hα_lo m hm _ (hB_le (succ r) m (succ_mem_omega hr) hm hsr_le _ (hadd_hi r hr i hi_ω)))
      rw [← heq] at h1
      exact mem_not_self _ h1
    · rw [hrm_eq] at heq hir
      have hsm_i := ordAdd_left_cancel (ord_of_mem_omega (succ_mem_omega hm))
        (ord_of_mem_omega hi_ω) heq
      exact mem_not_self _ (hsm_i ▸ hir)
    · have hsm_le : succ m = r ∨ succ m ∈ r := by
        have hsub : succ m ⊆ r := fun w hw => by
          rcases mem_succ.mp hw with h | rfl
          · exact (ord_of_mem_omega hr).mem_trans hmr h
          · exact hmr
        rcases ((ord_of_mem_omega (succ_mem_omega hm)).subset_iff (ord_of_mem_omega hr)).mp hsub
          with hlt | heq'
        · exact .inr hlt
        · exact .inl heq'
      have h1 : ordAdd (α m) (succ m) ∈ ordAdd (α r) i :=
        ordAdd_le_left (ord_of_mem_omega hi_ω) _
          (hα_lo r hr _ (hB_le (succ m) r (succ_mem_omega hm) hr hsm_le _
            (hadd_hi m hm (succ m) (succ_mem_omega hm))))
      rw [heq] at h1
      exact mem_not_self _ h1
  have dIsSucc : MP1 (vRank τ) (fun x => ∃ u, u ∈ vRank τ ∧ x = succ u) := fun {_ x} dx =>
    MP.ex (p := fun i u => x i = succ u) (.eq dx.old (MT.succ_mt cτ .last))
  let mE := app (twoMul V) k
  let mO := succ mE
  have hmE_ω : mE ∈ omega V := twoMul_mem_omega k hk
  have hmO_ω : mO ∈ omega V := succ_mem_omega hmE_ω
  have hsmO_ω : succ mO ∈ omega V := succ_mem_omega hmO_ω
  -- Generic fixing lemma for any `m ∈ {mE, mO}` whose predecessor (if any) lies in `W_k`
  have hfix_in_win : ∀ m, m ∈ omega V →
      app (muBlock M) mE ⊆ α m →
      succ m = mO ∨ succ m = succ mO →
      (∀ u, α m = succ u → app (muBlock M) mE ⊆ u) →
      app q (α m) = α m := by
    intro m hm hlo_m hhi_idx hpred_lo
    have hhi_sub : app (muBlock M) (succ m) ⊆ app (muBlock M) (succ mO) := by
      rcases hhi_idx with heq | heq
      · rw [heq]; exact hB_le mO (succ mO) hmO_ω hsmO_ω (.inr (self_mem_succ mO))
      · rw [heq]; exact fun _ w => w
    have hhi_m : α m ∈ app (muBlock M) (succ mO) := hhi_sub _ (hα_hi m hm)
    have hαM : α m ∈ vRank τ := hM _ hrun_mem _ (hα_mem_run m hm)
    have hqα_run : app q (α m) ∈ runSet α := (hwin _ hαM hlo_m hhi_m).mp (hα_mem_run m hm)
    obtain ⟨m', i', hm', hi'm', hqeq⟩ := (mem_runSet_iff dα).mp hqα_run
    have hi'_ω : i' ∈ omega V := ord_omega.mem_trans (succ_mem_omega hm') hi'm'
    have hi'0 : i' = ∅ := by
      rcases omega_zero_or_succ hi'_ω with rfl | ⟨j', hj', rfl⟩
      · rfl
      · exfalso
        have hjm_run : ordAdd (α m') j' ∈ runSet α := by
          have hj'm' : j' ∈ succ m' :=
            (ord_of_mem_omega (succ_mem_omega hm')).mem_trans hi'm' (self_mem_succ j')
          exact (mem_runSet_iff dα).mpr ⟨m', j', hm', hj'm', rfl⟩
        have hjmM : ordAdd (α m') j' ∈ vRank τ := hM _ hrun_mem _ hjm_run
        have hqsucc : app q (α m) = succ (ordAdd (α m') j') := by
          rw [hqeq, ordAdd_succ (hα_ord m' hm') (ord_of_mem_omega hj')]
        obtain ⟨u, huM, hαu⟩ :=
          (eq.preserves_MP1 (p := fun x => ∃ u, u ∈ vRank τ ∧ x = succ u)
            (fun {_ _} dx => dIsSucc dx) hαM).mpr ⟨ordAdd (α m') j', hjmM, hqsucc⟩
        have hu_in : u ∈ α m := hαu ▸ self_mem_succ u
        have hu_ord : Ord u := (hα_ord m hm).mem hu_in
        have hqu_ord : Ord (app q u) := (eq.preserves_MP1 (MP.Ord_mp cτ) huM).mp hu_ord
        have hjm_ord : Ord (ordAdd (α m') j') := ord_ordAdd (hα_ord m' hm') (ord_of_mem_omega hj')
        have hsq : succ (app q u) = succ (ordAdd (α m') j') := by
          rw [← eq.preserves_MT1 (MT.succ_mt cτ) huM, ← hαu, hqsucc]
        have hqu_eq : app q u = ordAdd (α m') j' := succ_inj_ord hqu_ord hjm_ord hsq
        have hu_in_α : u ∈ α m := hαu ▸ self_mem_succ u
        have hu_hi : u ∈ app (muBlock M) (succ mO) :=
          (hB_ord (succ mO) hsmO_ω).mem_trans hhi_m hu_in_α
        have hu_run : u ∈ runSet α := (hwin u huM (hpred_lo u hαu) hu_hi).mpr (hqu_eq ▸ hjm_run)
        exact hnot_pred m hm u hαu hu_run
    have hqα_eq : app q (α m) = α m' := by rw [hqeq, hi'0, ordAdd_zero]
    have hm_eq : m' = m := by
      rcases (ord_of_mem_omega hm').trichotomy (ord_of_mem_omega hm) with hlt | heq | hgt
      · exfalso
        have hsm'_m : succ m' ∈ succ m := by
          have hsub : succ m' ⊆ m := fun w hw => by
            rcases mem_succ.mp hw with h | rfl
            · exact (ord_of_mem_omega hm).mem_trans hlt h
            · exact hlt
          rcases ((ord_of_mem_omega (succ_mem_omega hm')).subset_iff (ord_of_mem_omega hm)).mp hsub
            with h1 | h2
          · exact mem_succ.mpr (.inl h1)
          · rw [h2]; exact self_mem_succ m
        have hmem1 : ordAdd (α m) (succ m') ∈ runSet α :=
          (mem_runSet_iff dα).mpr ⟨m, succ m', hm, hsm'_m, rfl⟩
        have hlo_add : app (muBlock M) mE ⊆ ordAdd (α m) (succ m') :=
          fun w hw => ordAdd_le_left (ord_of_mem_omega (succ_mem_omega hm')) w (hlo_m w hw)
        have hhi_add : ordAdd (α m) (succ m') ∈ app (muBlock M) (succ mO) :=
          hhi_sub _ (hadd_hi m hm (succ m') (succ_mem_omega hm'))
        have hmem2 : app q (ordAdd (α m) (succ m')) ∈ runSet α :=
          (hwin _ (hadd_in_M m hm (succ m') (succ_mem_omega hm')) hlo_add hhi_add).mp hmem1
        rw [hq_add_r (α m) (hα_ord m hm) hαM (succ m') (succ_mem_omega hm'), hqα_eq] at hmem2
        exact hnot_end m' hm' hmem2
      · exact heq
      · exfalso
        have hsm_m' : succ m ∈ succ m' := by
          have hsub : succ m ⊆ m' := fun w hw => by
            rcases mem_succ.mp hw with h | rfl
            · exact (ord_of_mem_omega hm').mem_trans hgt h
            · exact hgt
          rcases ((ord_of_mem_omega (succ_mem_omega hm)).subset_iff (ord_of_mem_omega hm')).mp hsub
            with h1 | h2
          · exact mem_succ.mpr (.inl h1)
          · rw [h2]; exact self_mem_succ m'
        have hmem2 : ordAdd (α m') (succ m) ∈ runSet α :=
          (mem_runSet_iff dα).mpr ⟨m', succ m, hm', hsm_m', rfl⟩
        have hlo_add : app (muBlock M) mE ⊆ ordAdd (α m) (succ m) :=
          fun w hw => ordAdd_le_left (ord_of_mem_omega (succ_mem_omega hm)) w (hlo_m w hw)
        have hhi_add : ordAdd (α m) (succ m) ∈ app (muBlock M) (succ mO) :=
          hhi_sub _ (hadd_hi m hm (succ m) (succ_mem_omega hm))
        have hmem1 : app q (ordAdd (α m) (succ m)) ∈ runSet α := by
          rw [hq_add_r (α m) (hα_ord m hm) hαM (succ m) (succ_mem_omega hm), hqα_eq]
          exact hmem2
        exact hnot_end m hm
          ((hwin _ (hadd_in_M m hm (succ m) (succ_mem_omega hm)) hlo_add hhi_add).mpr hmem1)
    rw [hqα_eq, hm_eq]
  constructor
  · -- Even run `mE = 2k`: `α mE = muBlock M mE` is a limit ordinal (no predecessor!)
    refine hfix_in_win mE hmE_ω (hα_lo mE hmE_ω) (.inl rfl) (fun u hu => ?_)
    exfalso
    have hlim_u : succ u ∈ α mE := by
      have hαE : α mE = app (muBlock M) mE := hE k hk
      rw [hαE]
      exact hB_lim mE hmE_ω u (hαE ▸ hu ▸ self_mem_succ u)
    exact mem_not_self _ (hu ▸ hlim_u)
  · -- Odd run `mO = 2k + 1`: `muBlock M mO` is a limit ordinal, so `α mO = succ u → muBlock M mO ⊆ u`
    refine hfix_in_win mO hmO_ω ?_ (.inr rfl) (fun u hu => ?_)
    · exact fun w hw => hα_lo mO hmO_ω w (hB_le mE mO hmE_ω hmO_ω (.inr (self_mem_succ mE)) w hw)
    · have hsub_mO : app (muBlock M) mO ⊆ u := by
        intro w hw
        have hwm : w ∈ succ u := hu ▸ hα_lo mO hmO_ω w hw
        rcases mem_succ.mp hwm with hlt | heq
        · exact hlt
        · exfalso
          have hsw : succ u ∈ app (muBlock M) mO := heq ▸ hB_lim mO hmO_ω w hw
          exact mem_not_self _ (hu ▸ hα_lo mO hmO_ω _ hsw)
      exact fun w hw => hsub_mO w (hB_le mE mO hmE_ω hmO_ω (.inr (self_mem_succ mE)) w hw)

/-! ## Section 3: Even/Odd Cofinal-Window Lemma -/

theorem CofinalWindowPredCountableOrd.evenOdd_cofinal_fix {δ M ζ : V} {β : V → V}
    (cw : CofinalWindowPredCountableOrd δ)
    (cζ : ClosedLimit ζ) (hδζ : δ ∈ ζ)
    (dβ : T₁ β) (oM : Ord M) (h0M : ∅ ∈ M) (hlimM : ∀ u, u ∈ M → succ u ∈ M)
    (hMζ : M ∈ ζ)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    (hβ_M : ∀ k, k ∈ omega V → β k ∈ M)
    (habvζ : aboveSet (runSet (evenOddAlpha M β)) ∈ ζ) :
    ∃ q, Elementary (vRank ζ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      app q M = M ∧
      (∀ K, K ∈ omega V → ∃ k, k ∈ omega V ∧ K ⊆ k ∧ app q (β k) = β k) := by
  let α := evenOddAlpha M β
  have dα : T₁ α := evenOddAlpha_df dβ
  obtain ⟨hα_ord, hα_lo, hα_hi, hE, hO⟩ := evenOddAlpha_props oM h0M hlimM hβ_ord hβ_M
  obtain ⟨hB_ord, hB_lim, _, _⟩ := muBlock_props oM h0M hlimM
  have hcnt : IsCountableOrdSet (runSet α) := runSet_countable dα oM h0M hlimM hα_ord hα_lo hα_hi
  have hadd_hi : ∀ m, m ∈ omega V → ∀ r, r ∈ omega V → ordAdd (α m) r ∈ app (muBlock M) (succ m) := by
    intro m hm
    refine omega_induction (fun r => ordAdd (α m) r ∈ app (muBlock M) (succ m)) (by definable) ?_ ?_
    · rw [ordAdd_zero]; exact hα_hi m hm
    · intro r hr ih
      rw [ordAdd_succ (hα_ord m hm) (ord_of_mem_omega hr)]
      exact hB_lim (succ m) (succ_mem_omega hm) _ ih
  have hbdd : ∀ x, x ∈ runSet α → ∃ n, n ∈ omega V ∧ x ∈ app (muBlock M) n := by
    intro x hx
    obtain ⟨m, i, hm, him, rfl⟩ := (mem_runSet_iff dα).mp hx
    exact ⟨succ m, succ_mem_omega hm, hadd_hi m hm i (ord_omega.mem_trans (succ_mem_omega hm) him)⟩
  have hrun_sub : runSet α ⊆ aboveSet (runSet α) := fun y hy => mem_aboveSet (hcnt.1 y hy) hy
  have hrun_M : runSet α ∈ vRank ζ := cζ.sub_mem (ord_mem_vRank cζ.ord habvζ) hrun_sub
  obtain ⟨q, eq, hcrit, hcof⟩ := cw.2 (runSet α) M hcnt oM h0M hlimM hbdd ζ cζ hδζ hrun_M
  have hMM : M ∈ vRank ζ := ord_mem_vRank cζ.ord hMζ
  have oqM : Ord (app q M) := (eq.preserves_MP1 (MP.Ord_mp cζ) hMM).mp oM
  have hB_in_ζ : ∀ n, n ∈ omega V → app (muBlock M) n ∈ ζ := by
    refine omega_induction (fun n => app (muBlock M) n ∈ ζ) (by definable) ?_ ?_
    · rw [muBlock_zero]; exact hMζ
    · intro n hn ih; rw [muBlock_succ hn]
      exact ordAdd_mem_closedLimit cζ (hB_ord n hn) oM ih hMζ
  have hq_block : ∀ n, n ∈ omega V → app q (app (muBlock M) n) = app (muBlock (app q M)) n := by
    refine omega_induction
      (fun n => app q (app (muBlock M) n) = app (muBlock (app q M)) n) (by definable) ?_ ?_
    · rw [muBlock_zero, muBlock_zero]
    · intro n hn ih
      rw [muBlock_succ hn, muBlock_succ hn,
        eq.ordAdd_map cζ (hB_ord n hn) oM (ord_mem_vRank cζ.ord (hB_in_ζ n hn)) hMM, ih]
  -- Extract `app q M = M` from the first clean double-block window `k0`
  obtain ⟨k0, hk0, _, hwin0⟩ := hcof ∅ empty_mem_omega
  obtain ⟨hE0, _⟩ := runSet_window_pair_fixed cζ dβ oM h0M hlimM hβ_ord hβ_M hrun_M eq hk0 hwin0
  have hfixM : app q M = M := by
    have h2k0 := twoMul_mem_omega k0 hk0
    rw [hE k0 hk0, hq_block (app (twoMul V) k0) h2k0] at hE0
    rcases oqM.trichotomy oM with hlt | heq | hgt
    · have hs := muBlock_strict_mono_left oqM oM hlt (app (twoMul V) k0) h2k0
      rw [hE0] at hs; exact (mem_not_self _ hs).elim
    · exact heq
    · have hs := muBlock_strict_mono_left oM oqM hgt (app (twoMul V) k0) h2k0
      rw [hE0] at hs; exact (mem_not_self _ hs).elim
  refine ⟨q, eq, hcrit, hfixM, fun K hK => ?_⟩
  obtain ⟨k, hk, hKk, hwin⟩ := hcof K hK
  obtain ⟨_, hOk⟩ := runSet_window_pair_fixed cζ dβ oM h0M hlimM hβ_ord hβ_M hrun_M eq hk hwin
  have hs2k := succ_mem_omega (twoMul_mem_omega k hk)
  rw [hO k hk] at hOk
  have hβk_M : β k ∈ vRank ζ := ord_mem_vRank cζ.ord (cζ.ord.mem_trans hMζ (hβ_M k hk))
  have hoqβk : Ord (app q (β k)) := (eq.preserves_MP1 (MP.Ord_mp cζ) hβk_M).mp (hβ_ord k hk)
  rw [eq.ordAdd_map cζ (hB_ord _ hs2k) (hβ_ord k hk)
      (ord_mem_vRank cζ.ord (hB_in_ζ _ hs2k)) hβk_M,
    hq_block _ hs2k, hfixM] at hOk
  exact ⟨k, hk, hKk, ordAdd_left_cancel hoqβk (hβ_ord k hk) hOk⟩

/-! ## Section 4: Call #1 (`two_maps`), Call #2 (`localWitness`), & Headline Refutations -/

theorem CofinalWindowPredCountableOrd.two_maps {δ : V}
    (cw : CofinalWindowPredCountableOrd δ) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ Landing h d ∧ Landing h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) := by
  have od : Ord δ := cw.1
  let H := recGraph δ (fun x y => x ∈ y) (nextTest δ (F_land δ))
  have dfF : T₂ (F_land δ) := F_land_df δ
  have dH : T₁ (app H) := by definable
  have hH_rec : ∀ i, i ∈ δ → app H i = nextTest δ (F_land δ) i H := fun i hi =>
    (mem_wfOn δ).rec_eq (by definable) (nextTest_def δ dfF) (nextTest_local od dfF) hi
  have hH_spec : ∀ i, i ∈ δ → Ord (app H i) ∧ Thin (app H i) ∧ δ ∈ app H i ∧
      ∀ x, x ∈ i → ∀ z, z ∈ funcs δ δ → Ord (F_land δ (app H x) z) → F_land δ (app H x) z ∈ app H i := by
    intro i hi
    rw [hH_rec i hi]
    let B := fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)
    have db : T₁ B := by unfold B; definable
    obtain ⟨o, t, cover⟩ := past_spec (fun _ ha => exists_thin_above ha) (bin (up δ δ) (un (repl i B)))
    refine ⟨o, t, cover _ od (mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))), ?_⟩
    intro x hx z hz ofv
    have dz : T₁ (F_land δ (app H x)) := by definable
    exact cover _ ofv (mem_bin.mpr (.inr (mem_un.mpr
      ⟨B x, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩)))
  let θ := aboveSet (repl δ (app H))
  have oθ : Ord θ := ord_aboveSet _
  have hH_in_θ : ∀ i, i ∈ δ → app H i ∈ θ := fun i hi =>
    mem_aboveSet (hH_spec i hi).1 ((mem_repl dH).mpr ⟨i, hi, rfl⟩)
  let μ := ordAdd (succ δ) (omega V)
  have oμ : Ord μ := ord_ordAdd od.succ ord_omega
  have hδμ : δ ∈ μ := ordAdd_le_left ord_omega δ (self_mem_succ δ)
  have h0μ : (∅ : V) ∈ μ :=
    ord_empty.mem_of_subset_ne oμ (fun _ u => (not_mem_empty _ u).elim) (neEmpty_of_mem hδμ).symm
  have hlimμ : ∀ u, u ∈ μ → succ u ∈ μ :=
    ordAdd_limit_right od.succ ord_omega empty_mem_omega (fun _ h => succ_mem_omega h)
  let α := evenOddAlpha μ (fun _ => δ)
  let topOrd := bin (succ θ) (bin (succ (aboveSet (runSet α))) (succ μ))
  have otop : Ord topOrd := ord_bin oθ.succ (ord_bin (ord_aboveSet (runSet α)).succ oμ.succ)
  obtain ⟨ζ, cζ, htopζ, hextra⟩ := exists_closedLimit_above otop
    (extraLand δ) (extraLand_df δ) (fun β _ => ord_extraLand δ β)
  have hM := trans_vRank cζ.ord
  have hθζ : θ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ θ)))
  have hθM : θ ∈ vRank ζ := ord_mem_vRank cζ.ord hθζ
  have habvζ : aboveSet (runSet α) ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inl (self_mem_succ _)))))
  have hμζ : μ ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inr (self_mem_succ _)))))
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hμζ hδμ
  have hδM : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδζ
  have hHM : H ∈ vRank ζ := by
    have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
      (by definable) (nextTest_def δ dfF)
    have hfun : IsFun H δ θ := by
      refine ⟨?_, hH_in_θ⟩
      apply ext; intro z; unfold H recGraph
      rw [mem_graph drv, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph drv hx]
    exact hM _ (cζ.funcs_mem hδM hθM) _ (mem_funcs.mpr hfun)
  have hH_op : ∀ x y, op x y ∈ H ↔ x ∈ δ ∧ y = app H x := by
    have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
      (by definable) (nextTest_def δ dfF)
    intro x y; unfold H recGraph; rw [mem_graph drv]
    constructor
    · rintro ⟨u, hu, heq⟩; obtain ⟨rfl, rfl⟩ := op_inj heq
      exact ⟨hu, (app_graph drv hu).symm⟩
    · rintro ⟨hx, rfl⟩; exact ⟨x, hx, by rw [app_graph drv hx]⟩
  have hH_is : IsTestSeqO (vRank ζ) δ H := by
    refine ⟨fun w hw => ?_, fun i hi => ?_⟩
    · have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
        (by definable) (nextTest_def δ dfF)
      obtain ⟨x, hx, rfl⟩ := (mem_graph drv).mp hw
      exact ⟨x, hx, _, (op_parts hM (hM _ hHM _ hw)).2, rfl⟩
    · have hiH := hH_spec i hi
      have hHiM : app H i ∈ vRank ζ := hM _ hθM _ (hH_in_θ i hi)
      let Bi := bin (up δ δ) (un (repl i (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z))))
      have hBi_sub : Bi ⊆ app H i := by
        intro u hu
        rcases mem_bin.mp hu with h1 | h2
        · rcases mem_up.mp h1 with rfl | rfl <;> exact hiH.2.2.1
        · obtain ⟨S, hS, huS⟩ := mem_un.mp h2
          have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
          obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
          have dz : T₁ (F_land δ (app H x)) := by definable
          obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
          exact hiH.2.2.2 x hx z hz (ord_F_land δ (app H x) z)
      have hBiM : Bi ∈ vRank ζ := cζ.sub_mem hHiM hBi_sub
      refine ⟨app H i, hHiM, (hH_op i _).mpr ⟨hi, rfl⟩,
        fun h' _ hh' => ((hH_op i h').mp hh').2, hiH.1, Bi, hBiM, fun u _ => ?_, hH_rec i hi⟩
      unfold Bi; rw [mem_bin, mem_up, mem_un]
      have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
      constructor
      · rintro ((rfl | rfl) | ⟨S, hS, huS⟩)
        · exact .inl rfl
        · exact .inl rfl
        · obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
          have dz : T₁ (F_land δ (app H x)) := by definable
          obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
          have hxδ := od.mem_trans hi hx
          have hfl := IsFLandO_iff_eq cζ (k := F_land δ (app H x) z) hextra (hH_spec x hxδ).1
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)
          exact .inr ⟨x, hx, z, hz, hfl.2.mpr rfl⟩
      · rintro (rfl | ⟨x, hx, z, hz, hfl⟩)
        · exact .inl (.inl rfl)
        · have hxδ := od.mem_trans hi hx
          have heq := (IsFLandO_iff_eq cζ (k := u) hextra (hH_spec x hxδ).1
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)).2.mp hfl
          subst heq
          have dz : T₁ (F_land δ (app H x)) := by definable
          exact .inr ⟨_, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩
  have hH_uniq : ∀ g, g ∈ vRank ζ → IsTestSeqO (vRank ζ) δ g → g = H := by
    intro g hgM ⟨hg_dom, hg_step⟩
    have hval : ∀ i, i ∈ δ → app g i = app H i := by
      refine od.induction (fun i => app g i = app H i) (by definable) ?_
      intro i hi ih
      obtain ⟨h, hhM, hoph, huniq, _, B, hBM, hBspec, hpast⟩ := hg_step i hi
      have hgi_eq : app g i = h := by
        unfold app
        exact desc_eq (x := h) hoph fun w hw => huniq w (op_parts hM (hM _ hgM _ hw)).2 hw
      let Bi := bin (up δ δ) (un (repl i (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z))))
      have hBi_eq : B = Bi := by
        apply ext; intro u
        have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
        have hBi_mem : u ∈ Bi ↔ u = δ ∨ ∃ x, x ∈ i ∧ ∃ z, z ∈ funcs δ δ ∧ u = F_land δ (app H x) z := by
          unfold Bi; rw [mem_bin, mem_up, mem_un]
          constructor
          · rintro ((rfl | rfl) | ⟨S, hS, huS⟩)
            · exact .inl rfl
            · exact .inl rfl
            · obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
              have dz : T₁ (F_land δ (app H x)) := by definable
              obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
              exact .inr ⟨x, hx, z, hz, rfl⟩
          · rintro (rfl | ⟨x, hx, z, hz, rfl⟩)
            · exact .inl (.inl rfl)
            · have dz : T₁ (F_land δ (app H x)) := by definable
              exact .inr ⟨_, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩
        constructor
        · intro huB
          have huM : u ∈ vRank ζ := hM _ hBM _ huB
          rcases (hBspec u huM).mp huB with heq | ⟨x, hx, z, hz, hfl⟩
          · exact hBi_mem.mpr (.inl heq)
          · rw [ih x hx] at hfl
            have hxδ := od.mem_trans hi hx
            have heq := (IsFLandO_iff_eq cζ (k := u) hextra (hH_spec x hxδ).1
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)).2.mp hfl
            exact hBi_mem.mpr (.inr ⟨x, hx, z, hz, heq⟩)
        · intro huBi
          rcases hBi_mem.mp huBi with heq | ⟨x, hx, z, hz, rfl⟩
          · rw [heq]; exact (hBspec δ hδM).mpr (.inl rfl)
          · have hxδ := od.mem_trans hi hx
            have hfl := IsFLandO_iff_eq cζ (k := F_land δ (app H x) z) hextra (hH_spec x hxδ).1
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)
            exact (hBspec _ hfl.1).mpr (.inr ⟨x, hx, z, hz, by rw [ih x hx]; exact hfl.2.mpr rfl⟩)
      rw [hgi_eq, hpast, hBi_eq, hH_rec i hi]
      rfl
    apply ext; intro w
    constructor
    · intro hw
      obtain ⟨i, hi, h, hhM, rfl⟩ := hg_dom w hw
      obtain ⟨h0, _, hoph0, huniq0, _⟩ := hg_step i hi
      have heq1 : h = h0 := huniq0 h hhM hw
      have heq2 : app g i = h0 := desc_eq (x := h0) hoph0
        fun u hu => huniq0 u (op_parts hM (hM _ hgM _ hu)).2 hu
      rw [heq1, ← heq2, hval i hi]
      exact (hH_op i _).mpr ⟨hi, rfl⟩
    · intro hw
      obtain ⟨i, hi, heq⟩ := (mem_graph (@defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
        (by definable) (nextTest_def δ dfF))).mp hw
      have hw' : w = op i (app H i) := by
        rw [heq]; congr 1
        exact (app_graph (@defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
          (by definable) (nextTest_def δ dfF)) hi).symm
      rw [hw', ← hval i hi]
      obtain ⟨h0, _, hoph0, huniq0, _⟩ := hg_step i hi
      have heq2 : app g i = h0 := desc_eq (x := h0) hoph0
        fun u hu => huniq0 u (op_parts hM (hM _ hgM _ hu)).2 hu
      rwa [heq2]
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, _, hcof⟩ :=
    cw.evenOdd_cofinal_fix cζ hδζ (by definable) oμ h0μ hlimμ hμζ
      (fun _ _ => od) (fun _ _ => hδμ) habvζ
  obtain ⟨_, _, _, hfixδ⟩ := hcof ∅ empty_mem_omega
  have hfixH : app j H = H := by
    have h1 := (ej.preserves_MP2 (MP.IsTestSeqO_mp cζ) hδM hHM).mp hH_is
    rw [hfixδ] at h1
    exact hH_uniq (app j H) (ej.1.app hHM) h1
  have actδ := ej.action_of_closedLimit cζ hδM hfixδ
  have hcc : c ∈ app j c := (actδ.increasing od hcδ).resolve_left (Ne.symm cp.2.1)
  obtain ⟨oh, th, dh, _⟩ := hH_spec c hcδ
  have hhM : app H c ∈ vRank ζ := hM _ hθM _ (hH_in_θ c hcδ)
  have pj : Landing (app H c) j := ej.landing_of_closedLimit cζ oh hhM th
  have bad : app j (app H c) ≠ F_land δ (app H c) (graph δ (app j)) := by
    intro heq
    have hev : app H (app j c) = F_land δ (app H c) (graph δ (app j)) := by
      have h1 := ej.preserves_MT2 (MT.app_mt cζ) hHM (hM _ hδM _ hcδ)
      rw [hfixH] at h1
      exact h1.symm.trans heq
    have hz : graph δ (app j) ∈ funcs δ δ :=
      mem_funcs.mpr (isFun_graph (by definable) actδ.ord)
    have all := hH_spec (app j c) (actδ.ord c hcδ)
    have ofv : Ord (F_land δ (app H c) (graph δ (app j))) := hev ▸ all.1
    have hlt := all.2.2.2 c hcc (graph δ (app j)) hz ofv
    rw [← hev] at hlt
    exact mem_not_self _ hlt
  let h := app H c
  have wit : ∃ i : V, Landing h i ∧ graph δ (app i) = graph δ (app j) ∧ app i h ≠ app j h := by
    apply Classical.byContradiction
    intro hn
    apply bad
    symm
    unfold F_land
    apply desc_eq ⟨j, pj, rfl, rfl⟩
    rintro k ⟨i, pi, eq, rfl⟩
    exact Classical.byContradiction fun ne => hn ⟨i, pi, eq, ne⟩
  obtain ⟨i, pi, eq, ne⟩ := wit
  have matchOn : ∀ x, x ∈ δ → app i x = app j x := by
    intro x hx
    have di : T₁ (app i) := by definable
    have dj : T₁ (app j) := by definable
    rw [← app_graph di hx, eq, app_graph dj hx]
  rcases pi.ord.trichotomy pj.ord with lt | same | gt
  · exact ⟨h, i, j, oh, th, dh, pi, pj, lt, matchOn⟩
  · exact (ne same).elim
  · exact ⟨h, j, i, oh, th, dh, pj, pi, gt, fun x hx => (matchOn x hx).symm⟩

theorem CofinalWindowPredCountableOrd.localWitness {δ h s : V}
    (cw : CofinalWindowPredCountableOrd δ)
    (oh : Ord h) (th : Thin h) (dh : δ ∈ h) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
  have od : Ord δ := cw.1
  obtain ⟨h', oh', th', hh'⟩ := exists_thin_above oh
  have hbound : IsFun (kRank h h) (KW h h) h' := th.bound oh th' oh' hh'
  have hrk_mem : ∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ h' := fun n hn =>
    hbound.app (each n hn)
  let pred1W : V → V := fun n => desc (fun k => n = succ k)
  have dpred1W : T₁ pred1W := by unfold pred1W; definable
  have hpred1W_succ : ∀ k, k ∈ omega V → pred1W (succ k) = k := by
    intro k hk; unfold pred1W
    exact desc_eq rfl (fun w hw => succ_inj_ord
      ((ord_of_mem_omega hk).succ.mem (hw.symm ▸ self_mem_succ w))
      (ord_of_mem_omega hk) hw.symm)
  let seq : V → V := fun n =>
    ifSet (n = ∅) h (app (kRank h h) (app s (pred1W n)))
  have dseq : T₁ seq := by
    intro Γ n dn; unfold seq
    exact ifSet_df (.eq dn (.par ∅)) (.par h)
      (app_df (.par (kRank h h)) (app_df (.par s) (dpred1W dn)))
  have hseq0 : seq ∅ = h := by unfold seq; rw [ifSet_pos rfl]
  have hseq_succ : ∀ k, k ∈ omega V → seq (succ k) = app (kRank h h) (app s k) := by
    intro k hk; unfold seq
    rw [ifSet_neg (neEmpty_of_mem (self_mem_succ k)), hpred1W_succ k hk]
  have hseq_ord : ∀ n, n ∈ omega V → Ord (seq n) := by
    intro n hn
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · rw [hseq0]; exact oh
    · rw [hseq_succ k hk]; exact oh'.mem (hrk_mem k hk)
  let fSeq := graph (omega V) seq
  have hfSeq_ord : ∀ n, n ∈ omega V → Ord (app fSeq n) := by
    intro n hn; rw [app_graph dseq hn]; exact hseq_ord n hn
  let β_fn : V → V := betaVal h' fSeq
  have dβ : T₁ β_fn := betaVal_df h' fSeq
  have hβ_ord : ∀ k, k ∈ omega V → Ord (β_fn k) := ord_betaVal oh' hfSeq_ord
  let B := aboveSet (repl (omega V) β_fn)
  have oB : Ord B := ord_aboveSet _
  let M := ordAdd B (omega V)
  have oM : Ord M := ord_ordAdd oB ord_omega
  have hβ_M : ∀ k, k ∈ omega V → β_fn k ∈ M := fun k hk =>
    ordAdd_le_left ord_omega _ (mem_aboveSet (hβ_ord k hk) ((mem_repl dβ).mpr ⟨k, hk, rfl⟩))
  have h0M : (∅ : V) ∈ M :=
    ord_empty.mem_of_subset_ne oM (fun _ u => (not_mem_empty _ u).elim)
      (neEmpty_of_mem (hβ_M ∅ empty_mem_omega)).symm
  have hlimM : ∀ u, u ∈ M → succ u ∈ M :=
    ordAdd_limit_right oB ord_omega empty_mem_omega (fun _ u => succ_mem_omega u)
  let α := evenOddAlpha M β_fn
  let topOrd := bin (succ (aboveSet (runSet α))) (bin (succ M) (succ (succ h')))
  have otop : Ord topOrd := ord_bin (ord_aboveSet (runSet α)).succ (ord_bin oM.succ oh'.succ.succ)
  obtain ⟨ζ, cζ, htopζ, _⟩ := exists_closedLimit_above otop
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have habvζ : aboveSet (runSet α) ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ _)))
  have hMζ : M ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inl (self_mem_succ _)))))
  have hsh'ζ : succ h' ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inr (self_mem_succ _)))))
  have hh'ζ : h' ∈ ζ := cζ.ord.mem_trans hsh'ζ (self_mem_succ h')
  have hhζ : h ∈ ζ := cζ.ord.mem_trans hh'ζ hh'
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hhζ dh
  have hh'M : h' ∈ vRank ζ := ord_mem_vRank cζ.ord hh'ζ
  have hhM : h ∈ vRank ζ := ord_mem_vRank cζ.ord hhζ
  have hseq_ζ : ∀ n, n ∈ omega V → seq n ∈ ζ := by
    intro n hn
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · rw [hseq0]; exact hhζ
    · rw [hseq_succ k hk]; exact cζ.ord.mem_trans hh'ζ (hrk_mem k hk)
  have hfSeq_ζ : ∀ n, n ∈ omega V → app fSeq n ∈ ζ := by
    intro n hn; rw [app_graph dseq hn]; exact hseq_ζ n hn
  have hβ_ζ : ∀ k, k ∈ omega V → β_fn k ∈ ζ :=
    fun k hk => cζ.ord.mem_trans hMζ (hβ_M k hk)
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, _, hcof⟩ :=
    cw.evenOdd_cofinal_fix cζ hδζ dβ oM h0M hlimM hMζ hβ_ord hβ_M habvζ
  obtain ⟨n0, hn0, _, hfn0⟩ := hcof ∅ empty_mem_omega
  have hfixh' : app j h' = h' :=
    (betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_ζ hβ_ζ n0 hn0 hfn0).1
  have hfix_seq : ∀ m, m ∈ omega V → app j (seq m) = seq m := by
    intro m hm
    obtain ⟨n, hn, hmn, hfn⟩ := hcof m hm
    have hfapp := (betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_ζ hβ_ζ n hn hfn).2 m hm hmn
    rwa [app_graph dseq hm] at hfapp
  have hfixh : app j h = h := by
    have h0 := hfix_seq ∅ empty_mem_omega; rwa [hseq0] at h0
  have hfix_rk : ∀ k, k ∈ omega V →
      app j (app (kRank h h) (app s k)) = app (kRank h h) (app s k) := by
    intro k hk
    have h1 := hfix_seq (succ k) (succ_mem_omega hk); rwa [hseq_succ k hk] at h1
  have hfix_sh' : app j (succ h') = succ h' := by
    rw [ej.preserves_MT1 (MT.succ_mt cζ) hh'M, hfixh']
  have act' := ej.action_of_closedLimit cζ (cζ.succ_mem hh'M) hfix_sh'
  have tst := act'.tests oh'.succ (agree_refl _ _) (mem_succ.mpr (.inl hh')) hfixh
  have hfix_s : app j s = s := by
    apply tst.2 s ls
    intro k hk
    exact tst.fixed oh (th.kwf oh) (each k hk) (mem_succ.mpr (.inl (hrk_mem k hk))) (hfix_rk k hk)
  have hfix_sh : app j (succ h) = succ h := by
    rw [ej.preserves_MT1 (MT.succ_mt cζ) hhM, hfixh]
  have m : LowerMap (succ h) (localRecord (succ h)) j :=
    ej.lowerMap_of_closedLimit cζ oh.succ (cζ.succ_mem hhM) hfix_sh
  let f := graph (arena (succ h)) (app j)
  have d : T₁ (app j) := by definable
  have r : Agree (succ h) j f := fun _ hi => app_graph d hi
  have ht : f ∈ funcs (arena (succ h)) (arena (succ h)) :=
    mem_funcs.mpr (isFun_graph d m.closed)
  have hh := self_mem_succ h
  have live := (m.good oh.succ hh hfixh r).toRowGood oh
  have pass := m.passing oh.succ hh hfixh r (th.kwf oh) ls each hfix_s
  have hch := oh.mem_trans dh hcδ
  have moved : app f c ≠ c := by
    rw [r c (arena_ord oh.succ (oh.succ.mem_trans hh hch))]
    exact cp.2.1
  obtain ⟨mem, le⟩ := row_min oh ls (mem_rowMoves.mpr ⟨hch, f, ht, live, pass, moved⟩)
  obtain ⟨hr, w⟩ := mem_rowMoves.mp mem
  exact ⟨od.subset_mem (oh.mem hr) hcδ le, w⟩

/-- **Headline Pure-`ZF` Refutation (`Bk.no_cofinalWindowPredCountableOrd`):** -/
theorem no_cofinalWindowPredCountableOrd : ¬ ∃ δ : V, CofinalWindowPredCountableOrd δ := by
  rintro ⟨δ, cw⟩
  obtain ⟨h, d, e, oh, th, dh, md, me, kl, agree⟩ := cw.two_maps
  obtain ⟨b, s, w⟩ := build_series md me kl
  obtain ⟨xd, t, ht, g, pass, moved⟩ := cw.localWitness oh th dh w.list w.each
  have xh := oh.mem_trans dh xd
  have keep := w.fixes_move md me kl ht g pass xh
  rw [agree _ xd] at keep
  have val := (me.2.2.2.2.2 t ht g).2.2 _ xh
  have l := g.low _ xh
  have step := l.2.resolve_left (Ne.symm moved)
  have strict := me.2.2.2.1 _ xh _ l.1 step
  rw [val, keep] at strict
  exact mem_not_self _ strict

end

/-! ## Section 5: First-Order `ZF` Model Lift (`Bk.ModelsZFAxioms`) -/

theorem ModelsZFAxioms.no_cofinalWindowPredCountableOrd {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, CofinalWindowPredCountableOrd δ := by
  letI := m.modelsZF.interface
  exact Bk.no_cofinalWindowPredCountableOrd

end Bk

#print axioms Bk.tailPred_imp_cofinalWindow_on_limit
#print axioms Bk.runSet_window_pair_fixed
#print axioms Bk.no_cofinalWindowPredCountableOrd
#print axioms Bk.ModelsZFAxioms.no_cofinalWindowPredCountableOrd
