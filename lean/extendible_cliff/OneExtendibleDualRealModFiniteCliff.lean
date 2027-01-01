import OneExtendibleFlipSymDiffRealCliff

/-!
# End-to-End First-Order `ZF` Dual Woodin/Solovay Flip-Set Laws ($A_q \cup q^+(A_q) = \kappa$, $A_q \cap q^+(A_q) = \mathrm{Fix}_\kappa(q)$), Cantor $\mathbf{1}_\omega$-Prefix Convergence, & Downward $E_0$ / Mod-Finite (`=^*`) Real-Coloring Cliff (`⊢ False`)

Built directly on top of `OneExtendibleFlipSymDiffRealCliff.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
marking our **10th `extendible_cliff/` end-to-end first-order `ZF` module** (`Wave 50 Gen-152`,
`v2.47.0-gen152`, `LW-464`..`LW-466`, 85th Adversarial Audit Milestone) across **all first-order
models of `ZF`** (**zero `AC`, zero `DC`**):

1. **`flipSet_union_eq_kappa` & `flipSet_cap_eq_fixSet`
   (Complete Set-Level Boolean Dual Decomposition of `(A_q, q^+(A_q))` on `κ`):**
   For any `cκ : ClosedRank κ` and `eq : Elementary (vRank κ) q`, complementing
   `symDiff (flipSet κ q) (liftFun κ q (flipSet κ q)) = movedSet q κ` (`Gen-151`):
   - **`bin (flipSet κ q) (liftFun κ q (flipSet κ q)) = κ`** ($A_q \cup q^+(A_q) = \kappa$),
   - **`cap (flipSet κ q) (liftFun κ q (flipSet κ q)) = diff κ (movedSet q κ)`**
     ($A_q \cap q^+(A_q) = \mathrm{Fix}_\kappa(q)$).

2. **`realTrace_flipSet_dual_union_and_cap` & `realTrace_flipSet_prefix_all_ones`
   (Exact $2^{\omega^V}$ Dual Real Laws & Cantor Neighborhood Convergence Toward $\mathbf{1}_\omega$):**
   For any `s : ω^V → KW κ κ`, letting `r_A := realTrace s (flipSet κ q)` and
   `r_B := realTrace s (liftFun κ q (flipSet κ q))`:
   - **`bin r_A r_B = omega V`** ($r_A \cup r_B = \omega^V$),
   - **`cap r_A r_B = sep (omega V) (fun n => movedSet q κ ∉ app s n)`** ($r_A \cap r_B = \omega^V \setminus \Delta_s(q)$),
   - Whenever `PassPrefix κ s N q` (`N ∈ omega V`), **`N ⊆ r_A ∧ N ⊆ r_B`** — explaining both
     simultaneous Cantor convergence toward $\mathbf{1}_\omega = \omega^V$ and Role B's 85th Audit
     clopen/continuous finite-coloring barrier (`LW-465`).

3. **`sawtoothProj_cofinal`, `oneExtendible_folded_realTrace_cofinal_infinite`, &
   `no_1extendible_modFinite_real_coloring_TR2`
   (Strictly Weaker Downward Borel $F_\sigma$ $E_0$ / Mod-Finite `=^*` Real-Coloring Cliff `⊢ False`):**
   Using a pure `omega_induction` sawtooth counter `sawtoothSeq : ω^V → ω^V × ω^V` whose first
   projection `sawtoothProj : ω^V → ω^V` hits every `k ∈ ω^V` cofinally above every finite bound
   `B ∈ ω^V`, folding `oneExtSeries κ p` into `foldedSeries (oneExtSeries κ p)` proves **100%
   unconditionally in pure `ZF`** (`0` extra hypotheses, `0` `AC`, `0` `DC`) that
   **`OneExtendible κ ∧ ModFiniteRealColoringTR2 κ ⊢ False`**!
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Ordered-Pair Projections & Pure `omega_induction` Sawtooth Cofinal Surjection -/

/-- First projection of a Kuratowski ordered pair `op u v`. -/
def opFst (z : V) : V :=
  desc (fun u => ∃ v, z = op u v)

/-- Second projection of a Kuratowski ordered pair `op u v`. -/
def opSnd (z : V) : V :=
  desc (fun v => ∃ u, z = op u v)

theorem opFst_op (a b : V) : opFst (op a b) = a :=
  desc_eq ⟨b, rfl⟩ fun _ ⟨_, heq⟩ => (op_inj heq).1.symm

theorem opSnd_op (a b : V) : opSnd (op a b) = b :=
  desc_eq ⟨a, rfl⟩ fun _ ⟨_, heq⟩ => (op_inj heq).2.symm

/-- Sawtooth step `(a, b) ↦ (a + 1, b)` if `a ∈ b`, else `(0, b + 1)`. -/
def sawtoothStep (z : V) : V :=
  ifSet (opFst z ∈ opSnd z) (op (succ (opFst z)) (opSnd z)) (op ∅ (succ (opSnd z)))

/-- Internal `ω^V`-recursion sweeping `(0, b), (1, b), ..., (b, b)` for every `b ∈ ω^V`. -/
def sawtoothSeq : V :=
  omegaRec (op ∅ ∅) sawtoothStep

/-- Cofinal projection `π_1(m) ∈ ω^V` hitting every `k ∈ ω^V` infinitely often. -/
def sawtoothProj (m : V) : V :=
  opFst (app sawtoothSeq m)

/-- Infinitely folded ultrafilter sequence `m ↦ s(sawtoothProj m)` on `ω^V`. -/
def foldedSeries (s : V) : V :=
  graph (omega V) (fun m => app s (sawtoothProj m))

private theorem sawtoothSeq_zero : app (sawtoothSeq (V := V)) ∅ = op ∅ ∅ :=
  omegaRec_zero (f := sawtoothStep) (by unfold sawtoothStep opFst opSnd; definable)

private theorem sawtoothSeq_succ {m : V} (hm : m ∈ omega V) :
    app sawtoothSeq (succ m) = sawtoothStep (app sawtoothSeq m) :=
  omegaRec_succ (f := sawtoothStep) (by unfold sawtoothStep opFst opSnd; definable) hm

theorem sawtoothProj_mem_omega :
    ∀ m, m ∈ omega V → sawtoothProj m ∈ omega V := by
  have dP : D₁ (fun m => opFst (app sawtoothSeq m) ∈ omega V ∧
      opSnd (app sawtoothSeq m) ∈ omega V) := by
    unfold sawtoothSeq sawtoothStep opFst opSnd; definable
  have hboth : ∀ m, m ∈ omega V →
      opFst (app sawtoothSeq m) ∈ omega V ∧ opSnd (app sawtoothSeq m) ∈ omega V := by
    refine omega_induction _ dP ?_ ?_
    · rw [sawtoothSeq_zero, opFst_op, opSnd_op]
      exact ⟨empty_mem_omega, empty_mem_omega⟩
    · intro m hm ih
      rw [sawtoothSeq_succ hm]
      dsimp only [sawtoothStep]
      by_cases hlt : opFst (app sawtoothSeq m) ∈ opSnd (app sawtoothSeq m)
      · rw [ifSet_pos hlt, opFst_op, opSnd_op]
        exact ⟨succ_mem_omega ih.1, ih.2⟩
      · rw [ifSet_neg hlt, opFst_op, opSnd_op]
        exact ⟨empty_mem_omega, succ_mem_omega ih.2⟩
  exact fun m hm => (hboth m hm).1

private theorem sawtooth_climb {b : V} :
    ∀ a, a ∈ omega V → a ⊆ b →
      (∃ m, m ∈ omega V ∧ b ⊆ m ∧ app sawtoothSeq m = op ∅ b) →
      ∃ m', m' ∈ omega V ∧ b ⊆ m' ∧ app sawtoothSeq m' = op a b := by
  have dClimb : D₁ (fun a => a ⊆ b →
      (∃ m, m ∈ omega V ∧ b ⊆ m ∧ app sawtoothSeq m = op ∅ b) →
      ∃ m', m' ∈ omega V ∧ b ⊆ m' ∧ app sawtoothSeq m' = op a b) := by
    unfold sawtoothSeq sawtoothStep opFst opSnd; definable
  refine omega_induction _ dClimb ?_ ?_
  · intro _ h0; exact h0
  · intro a _ ih hsub h0
    have hab : a ∈ b := hsub a (self_mem_succ a)
    have ha_sub : a ⊆ b := fun z hz => hsub z (mem_succ.mpr (.inl hz))
    obtain ⟨m', hm', hbm', heq'⟩ := ih ha_sub h0
    refine ⟨succ m', succ_mem_omega hm',
      fun z hz => mem_succ.mpr (.inl (hbm' z hz)), ?_⟩
    rw [sawtoothSeq_succ hm', heq']
    dsimp only [sawtoothStep]
    rw [opFst_op, opSnd_op, ifSet_pos hab]

private theorem sawtooth_zero_row :
    ∀ b, b ∈ omega V → ∃ m, m ∈ omega V ∧ b ⊆ m ∧ app sawtoothSeq m = op ∅ b := by
  have dZero : D₁ (fun b => ∃ m, m ∈ omega V ∧ b ⊆ m ∧ app sawtoothSeq m = op ∅ b) := by
    unfold sawtoothSeq sawtoothStep opFst opSnd; definable
  refine omega_induction _ dZero ?_ ?_
  · exact ⟨∅, empty_mem_omega, fun _ hz => hz, sawtoothSeq_zero⟩
  · intro b hb ih
    obtain ⟨m_end, hm_end, hbm_end, heq_end⟩ :=
      sawtooth_climb b hb (fun _ hz => hz) ih
    have hsb_sub : succ b ⊆ succ m_end := by
      intro z hz
      rcases mem_succ.mp hz with hzb | rfl
      · exact mem_succ.mpr (.inl (hbm_end z hzb))
      · rcases ((ord_omega.mem hb).subset_iff (ord_omega.mem hm_end)).mp hbm_end with hlt | heq
        · exact mem_succ.mpr (.inl hlt)
        · rw [heq]; exact self_mem_succ m_end
    refine ⟨succ m_end, succ_mem_omega hm_end, hsb_sub, ?_⟩
    rw [sawtoothSeq_succ hm_end, heq_end]
    dsimp only [sawtoothStep]
    rw [opFst_op, opSnd_op, ifSet_neg (mem_not_self b)]

/-- Every `k ∈ omega V` is attained by `sawtoothProj m` at an index `m ∈ omega V` above any
    prescribed finite bound `B ∈ omega V` (`B ⊆ m`). -/
theorem sawtoothProj_cofinal {k B : V} (hk : k ∈ omega V) (hB : B ∈ omega V) :
    ∃ m, m ∈ omega V ∧ B ⊆ m ∧ sawtoothProj m = k := by
  have hmax : ∃ b, b ∈ omega V ∧ k ⊆ b ∧ B ⊆ b := by
    rcases (ord_omega.mem hk).trichotomy (ord_omega.mem hB) with hlt | heq | hgt
    · exact ⟨B, hB, (ord_omega.mem hB).mem_subset hlt, fun _ hz => hz⟩
    · subst heq; exact ⟨k, hk, fun _ hz => hz, fun _ hz => hz⟩
    · exact ⟨k, hk, fun _ hz => hz, (ord_omega.mem hk).mem_subset hgt⟩
  obtain ⟨b, hb, hkb, hBb⟩ := hmax
  obtain ⟨m, hm, hbm, heq⟩ := sawtooth_climb k hk hkb (sawtooth_zero_row b hb)
  refine ⟨m, hm, fun z hz => hbm z (hBb z hz), ?_⟩
  unfold sawtoothProj
  rw [heq, opFst_op]

/-! ## 2. Dual Set-Level & $2^{\omega^V}$ Real-Trace Identities (`A_q ∪ q^+(A_q) = κ`, `A_q ∩ q^+(A_q) = Fix_κ(q)`) -/

/-- **First-Order `ZF` Theorem 1a (`flipSet_union_eq_kappa`):**
    `bin (flipSet κ q) (liftFun κ q (flipSet κ q)) = κ` ($A_q \cup q^+(A_q) = \kappa$). -/
theorem flipSet_union_eq_kappa {κ q : V}
    (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q) :
    bin (flipSet κ q) (liftFun κ q (flipSet κ q)) = κ := by
  let A := flipSet κ q
  let B := liftFun κ q A
  have hA_sub : A ⊆ κ := flipSet_sub κ q
  have hB_sub : B ⊆ κ := liftFun_sub cκ eq hA_sub
  obtain ⟨hinc, _, _⟩ := eq.vRank_props cκ
  apply ext; intro x
  rw [mem_bin]
  constructor
  · rintro (hxA | hxB)
    · exact hA_sub x hxA
    · exact hB_sub x hxB
  · intro hxκ
    rcases (hinc x hxκ).2 with hfix | hlt
    · exact .inl (flipSet_fixed_in_both cκ eq hxκ hfix.symm).1
    · by_cases hxA : x ∈ A
      · exact .inl hxA
      · exact .inr ((flipSet_moved_flips cκ eq (mem_movedSet.mpr ⟨hxκ, hlt⟩)).mpr hxA)

/-- **First-Order `ZF` Theorem 1b (`flipSet_cap_eq_fixSet`):**
    `cap (flipSet κ q) (liftFun κ q (flipSet κ q)) = diff κ (movedSet q κ)`
    ($A_q \cap q^+(A_q) = \mathrm{Fix}_\kappa(q)$). -/
theorem flipSet_cap_eq_fixSet {κ q : V}
    (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q) :
    cap (flipSet κ q) (liftFun κ q (flipSet κ q)) = diff κ (movedSet q κ) := by
  let A := flipSet κ q
  let B := liftFun κ q A
  have hA_sub : A ⊆ κ := flipSet_sub κ q
  obtain ⟨hinc, _, _⟩ := eq.vRank_props cκ
  apply ext; intro x
  rw [mem_cap, mem_diff]
  constructor
  · rintro ⟨hxA, hxB⟩
    exact ⟨hA_sub x hxA, fun hxMov => (flipSet_moved_flips cκ eq hxMov).mp hxB hxA⟩
  · rintro ⟨hxκ, hxNotMov⟩
    rcases (hinc x hxκ).2 with hfix | hlt
    · exact flipSet_fixed_in_both cκ eq hxκ hfix.symm
    · exact (hxNotMov (mem_movedSet.mpr ⟨hxκ, hlt⟩)).elim

/-- **First-Order `ZF` Theorem 2 (`realTrace_flipSet_dual_union_and_cap` & Prefix $\mathbf{1}_\omega$ Law):**
    For any `ω^V`-sequence `s` of `KW κ κ` ultrafilters, letting `r_A := realTrace s (flipSet κ q)`
    and `r_B := realTrace s (liftFun κ q (flipSet κ q))`:
    1. `bin r_A r_B = omega V` ($r_A \cup r_B = \omega^V$),
    2. `cap r_A r_B = sep (omega V) (fun n => movedSet q κ ∉ app s n)` ($r_A \cap r_B = \omega^V \setminus \Delta_s(q)$),
    3. Under `PassPrefix κ s N q` (`N ∈ omega V`), **`N ⊆ r_A ∧ N ⊆ r_B`**! -/
theorem realTrace_flipSet_dual_union_and_cap {κ q s : V}
    (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q)
    (hs : ∀ n, n ∈ omega V → app s n ∈ KW κ κ) :
    let rA := realTrace s (flipSet κ q)
    let rB := realTrace s (liftFun κ q (flipSet κ q))
    bin rA rB = omega V ∧
    cap rA rB = sep (omega V) (fun n => movedSet q κ ∉ app s n) ∧
    (∀ N, N ∈ omega V → PassPrefix κ s N q → N ⊆ rA ∧ N ⊆ rB) := by
  intro rA rB
  let A := flipSet κ q
  let B := liftFun κ q A
  have hA_sub : A ⊆ κ := flipSet_sub κ q
  have hB_sub : B ⊆ κ := liftFun_sub cκ eq hA_sub
  have hCapFix : cap A B = diff κ (movedSet q κ) := flipSet_cap_eq_fixSet cκ eq
  have dNon : D₁ (fun n => movedSet q κ ∉ app s n) := by definable
  have hBinEq : bin rA rB = omega V := by
    apply ext; intro n
    rw [mem_bin, mem_realTrace, mem_realTrace]
    constructor
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    · intro hn
      have uD : Ultra κ (app s n) := ultra_of_mem_KW (hs n hn)
      by_cases hAn : A ∈ app s n
      · exact .inl ⟨hn, hAn⟩
      · by_cases hBn : B ∈ app s n
        · exact .inr ⟨hn, hBn⟩
        · exfalso
          have hAc : diff κ A ∈ app s n := (uD.diff_iff hA_sub).mpr hAn
          have hBc : diff κ B ∈ app s n := (uD.diff_iff hB_sub).mpr hBn
          have hcapD : cap (diff κ A) (diff κ B) ∈ app s n := uD.cap_mem hAc hBc
          have hemp : cap (diff κ A) (diff κ B) = ∅ := by
            apply ext; intro x
            refine ⟨fun hx => ?_, fun hx => (not_mem_empty x hx).elim⟩
            obtain ⟨hxAc, hxBc⟩ := mem_cap.mp hx
            have hxκ : x ∈ κ := (mem_diff.mp hxAc).1
            have hxU : x ∈ bin A B := (flipSet_union_eq_kappa cκ eq).symm ▸ hxκ
            rcases mem_bin.mp hxU with hxA | hxB
            · exact ((mem_diff.mp hxAc).2 hxA).elim
            · exact ((mem_diff.mp hxBc).2 hxB).elim
          exact uD.not_empty (hemp ▸ hcapD)
  have hCapEq : cap rA rB = sep (omega V) (fun n => movedSet q κ ∉ app s n) := by
    apply ext; intro n
    rw [mem_cap, mem_realTrace, mem_realTrace, mem_sep dNon]
    constructor
    · rintro ⟨⟨hn, hAn⟩, ⟨_, hBn⟩⟩
      refine ⟨hn, fun hMovD => ?_⟩
      have uD : Ultra κ (app s n) := ultra_of_mem_KW (hs n hn)
      have hFixD : diff κ (movedSet q κ) ∈ app s n := hCapFix ▸ uD.cap_mem hAn hBn
      exact ((uD.diff_iff (movedSet_sub q κ)).mp hFixD) hMovD
    · rintro ⟨hn, hNotMovD⟩
      have uD : Ultra κ (app s n) := ultra_of_mem_KW (hs n hn)
      have hFixD : cap A B ∈ app s n :=
        hCapFix.symm ▸ (uD.diff_iff (movedSet_sub q κ)).mpr hNotMovD
      exact ⟨⟨hn, uD.mono hFixD (fun _ hz => (mem_cap.mp hz).1) hA_sub⟩,
             ⟨hn, uD.mono hFixD (fun _ hz => (mem_cap.mp hz).2) hB_sub⟩⟩
  refine ⟨hBinEq, hCapEq, ?_⟩
  intro N hN hPref
  have hSubCap : N ⊆ cap rA rB := by
    intro n hnN
    have hnω : n ∈ omega V := ord_omega.mem_trans hN hnN
    rw [hCapEq, mem_sep dNon]
    exact ⟨hnω, hPref n hnN⟩
  exact ⟨fun n hn => (mem_cap.mp (hSubCap n hn)).1,
         fun n hn => (mem_cap.mp (hSubCap n hn)).2⟩

/-! ## 3. Downward Borel $F_\sigma$ $E_0$ / Mod-Finite (`=^*`) Real-Coloring Cliff (`⊢ False`) -/

/-- Mod-finite ($E_0$ / Fréchet `=^*`) $2^{\omega^V}$-real coloring invariance at `κ`
    (strictly weaker than `RealColoringTR2 κ`: demands agreement of `χ(A_q)` and `χ(q^+(A_q))`
    only up to a finite bound `B ∈ omega V`, i.e., `symDiff (app χ A_q) (app χ (q^+(A_q))) ⊆ B`). -/
def ModFiniteRealColoringTR2 (κ : V) : Prop :=
  ∀ χ, IsFun χ (pow κ) (pow (omega V)) →
    ∃ q c B, Elementary (vRank κ) q ∧ CriticalAt q c ∧ c ∈ κ ∧ B ∈ omega V ∧
      symDiff (app χ (flipSet κ q)) (app χ (liftFun κ q (flipSet κ q))) ⊆ B

/-- **First-Order `ZF` Theorem 3 (`oneExtendible_folded_realTrace_cofinal_infinite`):**
    At any 1-extendible witness `(κ, H, p)` and any `q : V_κ ≺ V_κ` with `CriticalAt q c` (`c ∈ κ`),
    along `sf := foldedSeries (oneExtSeries κ p)`, the real-trace symmetric difference
    `symDiff (realTrace sf (flipSet κ q)) (realTrace sf (liftFun κ q (flipSet κ q)))` is
    **unconditionally cofinal (infinite) in `omega V`**: for every `B ∈ omega V`, there exists
    `m ∈ omega V` with `B ⊆ m` belonging to that symmetric difference! -/
theorem oneExtendible_folded_realTrace_cofinal_infinite {κ H p q c B : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hB : B ∈ omega V) :
    let sf := foldedSeries (oneExtSeries κ p)
    ∃ m, m ∈ omega V ∧ B ⊆ m ∧
      m ∈ symDiff (realTrace sf (flipSet κ q)) (realTrace sf (liftFun κ q (flipSet κ q))) := by
  intro sf
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, _, _, _, _, hs_each, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  let s := oneExtSeries κ p
  have dFold : T₁ (fun m => app s (sawtoothProj m)) := by
    unfold sawtoothProj sawtoothSeq sawtoothStep opFst opSnd; definable
  have hsf_app : ∀ m, m ∈ omega V → app sf m = app s (sawtoothProj m) :=
    fun _ hm => app_graph dFold hm
  have hsf_each : ∀ m, m ∈ omega V → app sf m ∈ KW κ κ := fun m hm => by
    rw [hsf_app m hm]
    exact hs_each (sawtoothProj m) (sawtoothProj_mem_omega m hm)
  have hSD_sf :
      symDiff (realTrace sf (flipSet κ q)) (realTrace sf (liftFun κ q (flipSet κ q))) =
        sep (omega V) (fun m => movedSet q κ ∈ app sf m) :=
    realTrace_flipSet_symDiff_eq_collisions cκ eq hsf_each
  obtain ⟨hSD_s_eq, hSD_s_ne, _, _⟩ :=
    oneExtendible_realTrace_flipSet_symDiff oκ oH ep cp eq cqc hcκ
  obtain ⟨k, hkSD⟩ := exists_mem hSD_s_ne
  have dCollS : D₁ (fun n => movedSet q κ ∈ app s n) := by definable
  have hk_pair : k ∈ omega V ∧ movedSet q κ ∈ app s k :=
    (mem_sep dCollS).mp (hSD_s_eq ▸ hkSD)
  obtain ⟨m, hmω, hBm, hproj⟩ := sawtoothProj_cofinal hk_pair.1 hB
  have dCollSf : D₁ (fun m => movedSet q κ ∈ app sf m) := by definable
  refine ⟨m, hmω, hBm, ?_⟩
  rw [hSD_sf, mem_sep dCollSf, hsf_app m hmω, hproj]
  exact ⟨hmω, hk_pair.2⟩

/-- **Downward Cliff 6 (`no_1extendible_modFinite_real_coloring_TR2`):**
    In pure first-order `ZF` (**zero `AC`, zero `DC`, zero extra hypotheses**),
    **`OneExtendible κ ∧ ModFiniteRealColoringTR2 κ ⊢ False`**! -/
theorem no_1extendible_modFinite_real_coloring_TR2 (κ : V) :
    ¬ (OneExtendible κ ∧ ModFiniteRealColoringTR2 κ) := by
  rintro ⟨⟨oκ, H, p, oH, ep, cp⟩, hModFin⟩
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  let sf := foldedSeries (oneExtSeries κ p)
  let χ := realColoringGraph κ sf
  obtain ⟨q, c, B, eq, cqc, hcκ, hB, hSubB⟩ :=
    hModFin χ (realColoringGraph_isFun κ sf)
  have hAq_pow : flipSet κ q ∈ pow κ := mem_pow.mpr (flipSet_sub κ q)
  have hBq_pow : liftFun κ q (flipSet κ q) ∈ pow κ :=
    mem_pow.mpr (liftFun_sub cκ eq (flipSet_sub κ q))
  rw [app_realColoringGraph hAq_pow, app_realColoringGraph hBq_pow] at hSubB
  obtain ⟨m, _, hBm, hmSD⟩ :=
    oneExtendible_folded_realTrace_cofinal_infinite oκ oH ep cp eq cqc hcκ hB
  exact mem_not_self m (hBm m (hSubB m hmSD))

end

/-! ## 4. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.flipSet_dual_union_and_cap {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q : V, ClosedRank κ → Elementary (vRank κ) q →
      bin (flipSet κ q) (liftFun κ q (flipSet κ q)) = κ ∧
      cap (flipSet κ q) (liftFun κ q (flipSet κ q)) = diff κ (movedSet q κ) := by
  letI := m.modelsZF.interface
  intro κ q cκ eq
  exact ⟨_root_.Bk.flipSet_union_eq_kappa cκ eq,
         _root_.Bk.flipSet_cap_eq_fixSet cκ eq⟩

theorem ModelsZFAxioms.realTrace_flipSet_dual_union_and_cap {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q s : V, ClosedRank κ → Elementary (vRank κ) q →
      (∀ n, n ∈ omega V → app s n ∈ KW κ κ) →
      let rA := realTrace s (flipSet κ q)
      let rB := realTrace s (liftFun κ q (flipSet κ q))
      bin rA rB = omega V ∧
      cap rA rB = sep (omega V) (fun n => movedSet q κ ∉ app s n) ∧
      (∀ N, N ∈ omega V → PassPrefix κ s N q → N ⊆ rA ∧ N ⊆ rB) := by
  letI := m.modelsZF.interface
  intro κ q s cκ eq hs
  exact _root_.Bk.realTrace_flipSet_dual_union_and_cap cκ eq hs

theorem ModelsZFAxioms.no_1extendible_modFinite_real_coloring_TR2 {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V, ¬ (OneExtendible κ ∧ ModFiniteRealColoringTR2 κ) := by
  letI := m.modelsZF.interface
  exact _root_.Bk.no_1extendible_modFinite_real_coloring_TR2

end Bk
