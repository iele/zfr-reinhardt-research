import LeastRankBerkeleyNoFixedWitness

/-!
# End-to-End First-Order `ZF` First-Crossing Index `k_*` & `TwinSeries`-Free `ω^V`-Aperiodicity

Built directly over `LeastRankBerkeleyNoFixedWitness.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
formalizing Wave 37 Gen-12 (`LW-46`) **100% end-to-end across all first-order models of `ZF`**
(including externally nonstandard models with nonstandard `omega V`, zero `AC`, zero `DC`,
**zero `TwinSeries`**, and **zero `ClosedLimit` requirement on the inner domain `V_h`**!):

1. **`firstCrossingIdx` & `firstCrossingIdx_spec`:**
   For any `d, c, κ` whose `omega V`-orbit `iterCritSeq d c` consists of ordinals in `lam`
   with `c ∈ κ`, `κ ∈ lam`, and `un (repl (omega V) (app (iterCritSeq d c))) = lam`
   (`sup_{k ∈ ω^V} d^k(c) = λ_min`), `k_* := firstCrossingIdx d c κ` satisfies:
   - `k_* ∈ omega V` and `k_* ≠ ∅`,
   - **`κ ⊆ app (iterCritSeq d c) k_* ∧ app (iterCritSeq d c) k_* ∈ lam`**
     (`θ_* := d^{k_*}(c) ∈ [κ, λ_min)`),
   - **`∀ r ∈ k_*, app (iterCritSeq d c) r ∈ κ`**.

2. **`iter_pushforward_tower_conj`:**
   In every model of `ZF`, for `ClosedLimit τ`, `j : V_τ ≺ V_τ` (`CriticalAt j κ`), `Ord h`
   (`h ∈ τ`, `app j h = h`, `lam ⊆ h`), and `d ∈ vRank τ` (`IntElementary (vRank h) d`) with
   `c ∈ κ` and `∀ k ∈ omega V, Ord (app (iterCritSeq d c) k) ∧ app (iterCritSeq d c) k ∈ lam`:
   for **every** `k ∈ omega V` and `m ∈ omega V`,
   **`app (iterCritSeq (app (iterCritSeq j d) m) c) k =
     app (iterCritSeq j (app (iterCritSeq d c) k)) m`**
   (`(j^m(d))^k(c) = j^m(d^k(c))` inside `V`!).

3. **`least_rBC_first_crossing_aperiodic` &
   `ModelsZFAxioms.least_rBC_first_crossing_aperiodic`:**
   Under `LeastRankBerkeley lam` (`app j lam = lam`, `app j h = h`, `Ord h`, `lam ⊆ h`),
   at `k_* := firstCrossingIdx d c κ`:
   - **Prefix stationarity**: `∀ r ∈ k_*, ∀ m ∈ omega V,
     app (iterCritSeq (app (iterCritSeq j d) m) c) r = app (iterCritSeq d c) r`,
   - **Cofinal `k_*`-step divergence**: `m ↦ app (iterCritSeq (app (iterCritSeq j d) m) c) k_*`
     strictly increases on `omega V` and has supremum `lam`,
   - **`TwinSeries`-free `ω^V`-aperiodicity**:
     `∀ m n ∈ omega V, m ≠ n → app (iterCritSeq j d) m ≠ app (iterCritSeq j d) n`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. First-Crossing Index `k_* ∈ ω^V` Inside `V` -/

/-- Least `k ∈ omega V` at which `d^k(c)` enters `[κ, lam)`. -/
def firstCrossingIdx (d c κ : V) : V :=
  leastOrd (fun k => k ∈ omega V ∧ κ ⊆ app (iterCritSeq d c) k)

theorem firstCrossingIdx_spec {lam d c κ : V}
    (oκ : Ord κ) (hκlam : κ ∈ lam) (hcκ : c ∈ κ)
    (hSeqOrd : ∀ k, k ∈ omega V →
      Ord (app (iterCritSeq d c) k) ∧ app (iterCritSeq d c) k ∈ lam)
    (hSeqCof : un (repl (omega V) (app (iterCritSeq d c))) = lam) :
    let kstar := firstCrossingIdx d c κ
    kstar ∈ omega V ∧
    kstar ≠ ∅ ∧
    κ ⊆ app (iterCritSeq d c) kstar ∧
    app (iterCritSeq d c) kstar ∈ lam ∧
    (∀ r, r ∈ kstar → app (iterCritSeq d c) r ∈ κ) := by
  intro kstar
  have dd : T₁ (app d) := by definable
  have dseq : T₁ (app (iterCritSeq d c)) := by definable
  have hκUn : κ ∈ un (repl (omega V) (app (iterCritSeq d c))) := by
    rw [hSeqCof]; exact hκlam
  obtain ⟨y, hy, hκy⟩ := mem_un.mp hκUn
  obtain ⟨k₀, hk₀ω, rfl⟩ := (mem_repl dseq).mp hy
  have ok₀ : Ord k₀ := ord_of_mem_omega hk₀ω
  have hκsub₀ : κ ⊆ app (iterCritSeq d c) k₀ := (hSeqOrd k₀ hk₀ω).1.mem_subset hκy
  obtain ⟨okstar, ⟨hkstarω, hκsub⟩, hMin⟩ :=
    leastOrd_spec (p := fun k => k ∈ omega V ∧ κ ⊆ app (iterCritSeq d c) k)
      (by definable) ⟨k₀, ok₀, hk₀ω, hκsub₀⟩
  change kstar ∈ omega V at hkstarω
  change κ ⊆ app (iterCritSeq d c) kstar at hκsub
  change ∀ β, Ord β → (β ∈ omega V ∧ κ ⊆ app (iterCritSeq d c) β) → kstar ⊆ β at hMin
  have hne0 : kstar ≠ ∅ := by
    intro h0
    have hAt0 : app (iterCritSeq d c) kstar = c := by
      rw [h0]; unfold iterCritSeq; exact omegaRec_zero dd
    rw [hAt0] at hκsub
    exact mem_not_self c (hκsub c hcκ)
  refine ⟨hkstarω, hne0, hκsub, (hSeqOrd kstar hkstarω).2, fun r hr => ?_⟩
  have hrω : r ∈ omega V := ord_omega.mem_trans hkstarω hr
  have or_ord : Ord r := ord_of_mem_omega hrω
  rcases oκ.trichotomy (hSeqOrd r hrω).1 with hlt | heq | hgt
  · have hsub_r : κ ⊆ app (iterCritSeq d c) r := (hSeqOrd r hrω).1.mem_subset hlt
    exact False.elim (mem_not_self r (hMin r or_ord ⟨hrω, hsub_r⟩ r hr))
  · have hsub_r : κ ⊆ app (iterCritSeq d c) r := by rw [heq]; exact fun _ z => z
    exact False.elim (mem_not_self r (hMin r or_ord ⟨hrω, hsub_r⟩ r hr))
  · exact hgt

/-! ## 2. First-Order `ZF` Double-Induction Tower Conjugacy `(j^m(d))^k(c) = j^m(d^k(c))` -/

theorem iter_pushforward_tower_conj {lam τ j κ h d c : V}
    (cτ : ClosedLimit τ) (ej : Elementary (vRank τ) j) (cpj : CriticalAt j κ)
    (oh : Ord h) (hhτ : h ∈ τ) (hfixh : app j h = h) (hlam_sub_h : lam ⊆ h)
    (hdM : d ∈ vRank τ) (hdInt : IntElementary (vRank h) d)
    (hcκ : c ∈ κ)
    (hSeqOrd : ∀ k, k ∈ omega V →
      Ord (app (iterCritSeq d c) k) ∧ app (iterCritSeq d c) k ∈ lam) :
    ∀ k, k ∈ omega V → ∀ m, m ∈ omega V →
      app (iterCritSeq (app (iterCritSeq j d) m) c) k =
        app (iterCritSeq j (app (iterCritSeq d c) k)) m := by
  have dj : T₁ (app j) := by definable
  have dd : T₁ (app d) := by definable
  have hM := trans_vRank cτ.ord
  have hVhM : vRank h ∈ vRank τ := vRank_mem_vRank cτ oh hhτ
  have hfixVh : app j (vRank h) = vRank h := by
    rw [ej.vRank_map cτ oh hhτ, hfixh]
  -- 1. Every `d_m` lies in `vRank τ` and satisfies `IntElementary (vRank h) d_m`:
  have dDm : D₁ (fun m =>
      app (iterCritSeq j d) m ∈ vRank τ ∧
      IntElementary (vRank h) (app (iterCritSeq j d) m)) := by
    intro _ _ dm
    have ddm := app_df (.par (iterCritSeq j d)) dm
    exact .and (.mem ddm (.par (vRank τ))) (IntElementary_df (.par (vRank h)) ddm)
  have hDm : ∀ m, m ∈ omega V →
      app (iterCritSeq j d) m ∈ vRank τ ∧
      IntElementary (vRank h) (app (iterCritSeq j d) m) := by
    refine omega_induction _ dDm ?_ ?_
    · unfold iterCritSeq; rw [omegaRec_zero dj]; exact ⟨hdM, hdInt⟩
    · intro m hm ⟨hdmM, hdmInt⟩
      have hsn : app (iterCritSeq j d) (succ m) = app j (app (iterCritSeq j d) m) :=
        omegaRec_succ dj hm
      have hjInt : IntElementary (vRank h) (app j (app (iterCritSeq j d) m)) := by
        have h1 := (ej.preserves_MP2 (MP.IntElementary_mp cτ) hVhM hdmM).mp hdmInt
        rwa [hfixVh] at h1
      rw [hsn]
      exact ⟨ej.1.app hdmM, hjInt⟩
  -- 2. Inner homomorphism `(j^m(d))(j^m(y)) = j^m(d(y))` for any `y ∈ vRank h`:
  have hApplyHom : ∀ y, y ∈ vRank h → ∀ m, m ∈ omega V →
      app (iterCritSeq j y) m ∈ vRank h ∧
      app (app (iterCritSeq j d) m) (app (iterCritSeq j y) m) =
        app (iterCritSeq j (app d y)) m := by
    intro y hyVh
    have dHom : D₁ (fun m =>
        app (iterCritSeq j y) m ∈ vRank h ∧
        app (app (iterCritSeq j d) m) (app (iterCritSeq j y) m) =
          app (iterCritSeq j (app d y)) m) := by
      intro _ _ dm
      have ddm := app_df (.par (iterCritSeq j d)) dm
      have dym := app_df (.par (iterCritSeq j y)) dm
      have ddym := app_df (.par (iterCritSeq j (app d y))) dm
      exact .and (.mem dym (.par (vRank h))) (.eq (app_df ddm dym) ddym)
    refine omega_induction _ dHom ?_ ?_
    · unfold iterCritSeq
      rw [omegaRec_zero dj, omegaRec_zero dj, omegaRec_zero dj]
      exact ⟨hyVh, rfl⟩
    · intro m hm ⟨hymVh, ihEq⟩
      have hsnd : app (iterCritSeq j d) (succ m) = app j (app (iterCritSeq j d) m) :=
        omegaRec_succ dj hm
      have hsny : app (iterCritSeq j y) (succ m) = app j (app (iterCritSeq j y) m) :=
        omegaRec_succ dj hm
      have hsndy : app (iterCritSeq j (app d y)) (succ m) =
          app j (app (iterCritSeq j (app d y)) m) :=
        omegaRec_succ dj hm
      have hymM : app (iterCritSeq j y) m ∈ vRank τ := hM _ hVhM _ hymVh
      have hsnymVh : app (iterCritSeq j y) (succ m) ∈ vRank h := by
        rw [hsny, ← hfixVh]
        exact (ej.mem_iff hymM hVhM).mp hymVh
      refine ⟨hsnymVh, ?_⟩
      rw [hsnd, hsny, hsndy, ← ej.preserves_MT2 (MT.app_mt cτ) (hDm m hm).1 hymM, ihEq]
  -- 3. `app (iterCritSeq j c) m = c` for all `m ∈ omega V`:
  have hFixC : ∀ m, m ∈ omega V → app (iterCritSeq j c) m = c := by
    refine omega_induction (fun m => app (iterCritSeq j c) m = c)
      (by unfold iterCritSeq; definable) ?_ ?_
    · unfold iterCritSeq; exact omegaRec_zero dj
    · intro m hm ih
      have hsn : app (iterCritSeq j c) (succ m) = app j (app (iterCritSeq j c) m) :=
        omegaRec_succ dj hm
      rw [hsn, ih, cpj.2.2 c hcκ]
  -- 4. Outer `omega_induction` on `k ∈ omega V`:
  have dOuter : D₁ (fun k => ∀ m, m ∈ omega V →
      app (iterCritSeq (app (iterCritSeq j d) m) c) k =
        app (iterCritSeq j (app (iterCritSeq d c) k)) m) := by
    intro Γ _ dk
    apply DP.all
    refine .imp (.mem DT.last (.par (omega V))) ?_
    have dm : DT Γ.more _ := DT.last (V := V)
    have dk1 : DT Γ.more _ := dk.old
    have ddm : DT Γ.more _ := app_df (.par (iterCritSeq j d)) dm
    have dck : DT Γ.more _ := app_df (.par (iterCritSeq d c)) dk1
    have dStepL : DT Γ.more.more _ := app_df ddm.old (DT.last (V := V))
    have dStepR : DT Γ.more.more _ := app_df (.par j) (DT.last (V := V))
    unfold iterCritSeq
    exact .eq
      (app_df (omegaRec_df (Γ := Γ.more) (.par c) dStepL) dk1)
      (app_df (omegaRec_df (Γ := Γ.more) dck dStepR) dm)
  refine omega_induction _ dOuter ?_ ?_
  · intro m hm
    have hL : app (iterCritSeq (app (iterCritSeq j d) m) c) ∅ = c := by
      unfold iterCritSeq; exact omegaRec_zero (by definable)
    have hR0 : app (iterCritSeq d c) ∅ = c := by
      unfold iterCritSeq; exact omegaRec_zero dd
    rw [hL, hR0, hFixC m hm]
  · intro k hk ih m hm
    have ddm_step : T₁ (app (app (iterCritSeq j d) m)) := by definable
    have hL : app (iterCritSeq (app (iterCritSeq j d) m) c) (succ k) =
        app (app (iterCritSeq j d) m) (app (iterCritSeq (app (iterCritSeq j d) m) c) k) :=
      omegaRec_succ ddm_step hk
    have hR : app (iterCritSeq d c) (succ k) = app d (app (iterCritSeq d c) k) :=
      omegaRec_succ dd hk
    have hxk_Vh : app (iterCritSeq d c) k ∈ vRank h :=
      ord_mem_vRank oh (hlam_sub_h _ (hSeqOrd k hk).2)
    rw [hL, ih m hm, hR, (hApplyHom _ hxk_Vh m hm).2]

/-! ## 3. First-Order `ZF` First-Crossing Divergence & `TwinSeries`-Free `ω^V`-Aperiodicity -/

theorem least_rBC_first_crossing_aperiodic {lam τ j κ h d c : V}
    (hl : LeastRankBerkeley lam)
    (cτ : ClosedLimit τ) (hbsτ : betaStar lam ∈ τ) (hlamτ : lam ∈ τ)
    (ej : Elementary (vRank τ) j) (cpj : CriticalAt j κ) (hκlam : κ ∈ lam)
    (hfixlam : app j lam = lam)
    (oh : Ord h) (hhτ : h ∈ τ) (hfixh : app j h = h) (hlam_sub_h : lam ⊆ h)
    (hdM : d ∈ vRank τ) (hdInt : IntElementary (vRank h) d)
    (hcκ : c ∈ κ)
    (hSeqOrd : ∀ k, k ∈ omega V →
      Ord (app (iterCritSeq d c) k) ∧ app (iterCritSeq d c) k ∈ lam)
    (hSeqCof : un (repl (omega V) (app (iterCritSeq d c))) = lam) :
    let kstar := firstCrossingIdx d c κ
    kstar ∈ omega V ∧
    kstar ≠ ∅ ∧
    (∀ r, r ∈ kstar → ∀ m, m ∈ omega V →
      app (iterCritSeq (app (iterCritSeq j d) m) c) r = app (iterCritSeq d c) r) ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      app (iterCritSeq (app (iterCritSeq j d) m) c) kstar ∈
        app (iterCritSeq (app (iterCritSeq j d) n) c) kstar) ∧
    un (repl (omega V) (fun m => app (iterCritSeq (app (iterCritSeq j d) m) c) kstar)) = lam ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → m ≠ n →
      app (iterCritSeq j d) m ≠ app (iterCritSeq j d) n) := by
  intro kstar
  have dj : T₁ (app j) := by definable
  obtain ⟨hkstarω, hne0, hκsub_θ, hθlam, hBelow⟩ :=
    firstCrossingIdx_spec cpj.1 hκlam hcκ hSeqOrd hSeqCof
  have oθ : Ord (app (iterCritSeq d c) kstar) := (hSeqOrd kstar hkstarω).1
  have hConj :=
    iter_pushforward_tower_conj cτ ej cpj oh hhτ hfixh hlam_sub_h hdM hdInt hcκ hSeqOrd
  obtain ⟨_, _, hMonoθ, hCofθ⟩ :=
    least_rBC_p4a_strict_band_cofinal hl cτ hbsτ hlamτ ej cpj hκlam hfixlam oθ hκsub_θ hθlam
  -- 1. Prefix stationarity for all `r ∈ k_*`:
  have hPrefix : ∀ r, r ∈ kstar → ∀ m, m ∈ omega V →
      app (iterCritSeq (app (iterCritSeq j d) m) c) r = app (iterCritSeq d c) r := by
    intro r hr
    have hrω : r ∈ omega V := ord_omega.mem_trans hkstarω hr
    have hxr_κ : app (iterCritSeq d c) r ∈ κ := hBelow r hr
    have hFixXr : ∀ m, m ∈ omega V →
        app (iterCritSeq j (app (iterCritSeq d c) r)) m = app (iterCritSeq d c) r := by
      refine omega_induction
        (fun m => app (iterCritSeq j (app (iterCritSeq d c) r)) m = app (iterCritSeq d c) r)
        (by unfold iterCritSeq; definable) ?_ ?_
      · unfold iterCritSeq; exact omegaRec_zero dj
      · intro m hm ih
        have hsn : app (iterCritSeq j (app (iterCritSeq d c) r)) (succ m) =
            app j (app (iterCritSeq j (app (iterCritSeq d c) r)) m) :=
          omegaRec_succ dj hm
        rw [hsn, ih, cpj.2.2 _ hxr_κ]
    intro m hm
    rw [hConj r hrω m hm, hFixXr m hm]
  -- 2. Strict monotonicity & cofinality at `k_*`:
  have hMonoK : ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      app (iterCritSeq (app (iterCritSeq j d) m) c) kstar ∈
        app (iterCritSeq (app (iterCritSeq j d) n) c) kstar := by
    intro m n hm hn hmn
    rw [hConj kstar hkstarω m hm, hConj kstar hkstarω n hn]
    exact hMonoθ m n hm hn hmn
  have hCofK :
      un (repl (omega V) (fun m => app (iterCritSeq (app (iterCritSeq j d) m) c) kstar)) = lam := by
    have dL : T₁ (fun m => app (iterCritSeq (app (iterCritSeq j d) m) c) kstar) := by
      intro Γ _ dm
      have ddm : DT Γ _ := app_df (.par (iterCritSeq j d)) dm
      have dStep : DT Γ.more _ := app_df ddm.old (DT.last (V := V))
      unfold iterCritSeq
      exact app_df (omegaRec_df (Γ := Γ) (.par c) dStep) (.par kstar)
    have dR : T₁ (app (iterCritSeq j (app (iterCritSeq d c) kstar))) := by definable
    have hReplEq :
        repl (omega V) (fun m => app (iterCritSeq (app (iterCritSeq j d) m) c) kstar) =
        repl (omega V) (app (iterCritSeq j (app (iterCritSeq d c) kstar))) := by
      apply ext; intro y
      rw [mem_repl dL, mem_repl dR]
      exact exists_congr fun m => and_congr_right fun hm => by
        rw [hConj kstar hkstarω m hm]
    rw [hReplEq, hCofθ]
  -- 3. `TwinSeries`-free `ω^V`-aperiodicity:
  refine ⟨hkstarω, hne0, hPrefix, hMonoK, hCofK, ?_⟩
  intro m n hm hn hne heqD
  have heqVal :
      app (iterCritSeq (app (iterCritSeq j d) m) c) kstar =
      app (iterCritSeq (app (iterCritSeq j d) n) c) kstar :=
    congrArg (fun g => app (iterCritSeq g c) kstar) heqD
  rcases (ord_of_mem_omega hm).trichotomy (ord_of_mem_omega hn) with hlt | hEq | hgt
  · have h := hMonoK m n hm hn hlt
    rw [heqVal] at h
    exact mem_not_self _ h
  · exact hne hEq
  · have h := hMonoK n m hn hm hgt
    rw [← heqVal] at h
    exact mem_not_self _ h

end

/-! ## 4. End-to-End `ModelsZFAxioms` First-Order `ZF` Lift -/

theorem ModelsZFAxioms.least_rBC_first_crossing_aperiodic {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam τ j κ h d c : V, LeastRankBerkeley lam →
      ClosedLimit τ → betaStar lam ∈ τ → lam ∈ τ →
      Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam → app j lam = lam →
      Ord h → h ∈ τ → app j h = h → lam ⊆ h →
      d ∈ vRank τ → IntElementary (vRank h) d → c ∈ κ →
      (∀ k, k ∈ omega V →
        Ord (app (iterCritSeq d c) k) ∧ app (iterCritSeq d c) k ∈ lam) →
      un (repl (omega V) (app (iterCritSeq d c))) = lam →
      let kstar := firstCrossingIdx d c κ
      kstar ∈ omega V ∧
      kstar ≠ ∅ ∧
      (∀ r, r ∈ kstar → ∀ m, m ∈ omega V →
        app (iterCritSeq (app (iterCritSeq j d) m) c) r = app (iterCritSeq d c) r) ∧
      (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
        app (iterCritSeq (app (iterCritSeq j d) m) c) kstar ∈
          app (iterCritSeq (app (iterCritSeq j d) n) c) kstar) ∧
      un (repl (omega V) (fun m => app (iterCritSeq (app (iterCritSeq j d) m) c) kstar)) = lam ∧
      (∀ m n, m ∈ omega V → n ∈ omega V → m ≠ n →
        app (iterCritSeq j d) m ≠ app (iterCritSeq j d) n) := by
  letI := m.modelsZF.interface
  intro lam τ j κ h d c hl cτ hbsτ hlamτ ej cpj hκlam hfixlam oh hhτ hfixh hlam_sub_h hdM hdInt hcκ hSeqOrd hSeqCof
  exact Bk.least_rBC_first_crossing_aperiodic
    hl cτ hbsτ hlamτ ej cpj hκlam hfixlam oh hhτ hfixh hlam_sub_h hdM hdInt hcκ hSeqOrd hSeqCof

end Bk
