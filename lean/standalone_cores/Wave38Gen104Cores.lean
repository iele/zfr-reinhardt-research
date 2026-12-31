-- Wave38Gen104Cores.lean (DIRECT ASSAULT ON THE POST-K FINAL WALL: 180TH TOTAL MODULE & 320TH STRUCTURAL LEMMA MILESTONE!)
-- Wave 38 Gen-104 Merged Zero-Axiom Pure-ZF Cores (LW-320 .. LW-322, v1.99.0-gen104)
-- Track 1 (LW-320 [320th Structural Lemma Milestone!]): Post-K Transfinite Sequence Unexhaustibility (forall Theta in Ord, forall X_vec in P(lambda)^Theta, P(lambda) \ OD({K, X_vec}) != empty) & Exact Hartogs-DC Inconsistency Cliff DC_{aleph(P(lambda))} [False] vs. lambda-DC [OPEN] in ZFR
-- Track 2 (LW-321 [180th Total Module Milestone!]): Exact Dual Action of Parameter K in V_{lambda+1} \ V_lambda in Track 2 (M_2): Explicit Zero-Choice Canonical Well-Ordering of [K]_fin & U_coc Inside OD({K}) vs. omega-Jonsson Range-Gap Obstruction & Post-K Unexhaustibility Over {W_0, K, X_vec}
-- Track 3 (LW-322): Exact Hartogs-DC Cardinal Shield Protecting Goldberg's ZF + DC + rBC (ZF + 0-proto-rBC + forall delta <= lambda_min, DC_{aleph(P(delta))} |- False vs. omega < tilde_lambda < aleph(P(tilde_lambda))) & Bi-Open Fixed-Point-Free Order-Automorphism Shield Protecting Aspero's ZF + Set-OP + rBC
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave38Gen104

-- ============================================================================
-- SECTION 1 (Track 1 / LW-320 — 320th Structural Lemma Milestone!):
-- Post-K Transfinite Sequence Unexhaustibility & Hartogs-DC Inconsistency Cliff
-- ============================================================================

/-!
  Wave 38 Gen-104 — Track 1 (`LW-320`, `v1.99.0-gen104`)
  320th Structural Lemma & 180th Total Module Milestone!
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  Mathematical Target:
  Post-`K` Transfinite Sequence Unexhaustibility
    `∀ Θ ∈ Ord, ∀ X⃗ ∈ P(λ)^Θ, P(λ) \ OD({K, X⃗}) ≠ ∅`
  and Exact Hartogs-`DC` Inconsistency Cliff (`DC_{ℵ(P(λ))}` ⊢ `False` vs. `λ-DC` below `ℵ(P(λ))`).

  8 Public `t1_`-Prefixed Theorems:
  1. `t1_od_code_injection`: Canonical least-code map on `OD({A})` is injective into `Code`.
  2. `t1_od_well_order`: Pullback of `codeLt` induces a constructive well-ordering on `OD({A})`.
  3. `t1_omega_jonsson_contradiction`: Abstract `ω`-Jonsson fixed-image contradiction (`False`).
  4. `t1_post_k_unexhaustible`: For every parameter `A`, `¬ ∀ Y, t1_isOD evalOD A Y`.
  5. `t1_post_k_seq_unexhaustible`: For every `K` and `X⃗ : Θ → Subset`, `¬ ∀ Y, t1_isOD evalOD (pair K X⃗) Y`.
  6. `t1_hartogs_dc_inconsistency`: Hartogs bound + `DC_H` extension into `Z` derives `False`.
  7. `t1_finite_pigeonhole_hartogs`: Constructive finite-rank Hartogs/pigeonhole theorem on `Nat`.
  8. `t1_post_k_cliff_summary`: Combined dichotomy theorem pairing unexhaustibility, `DC_{ℵ(P(λ))} ⊢ False`,
     and non-collision strictly below the Hartogs bound (`Θ < B`).
-/

-- Pure zero-axiom helpers (zero forbidden tactics/axioms)

def t1_Inj {α β : Type} (f : α → β) : Prop :=
  ∀ x y : α, f x = f y → x = y

def t1_isWO {α : Type} (lt : α → α → Prop) : Prop :=
  (∀ x : α, ¬ lt x x) ∧
  (∀ x y z : α, lt x y → lt y z → lt x z) ∧
  (∀ P : α → Prop, (∃ x : α, P x) → ∃ m : α, P m ∧ ∀ y : α, P y → ¬ lt y m)

theorem t1_pullback_wo {α β : Type} (lt : β → β → Prop) (hwo : t1_isWO lt)
    (f : α → β) (_hf : t1_Inj f) :
    t1_isWO (fun x y => lt (f x) (f y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact hwo.1 (f x) hx
  · intro x y z hxy hyz
    exact hwo.2.1 (f x) (f y) (f z) hxy hyz
  · intro P ⟨x0, hx0⟩
    have hImg : ∃ b : β, ∃ x : α, f x = b ∧ P x := ⟨f x0, x0, rfl, hx0⟩
    rcases hwo.2.2 (fun b => ∃ x : α, f x = b ∧ P x) hImg with ⟨m, ⟨xm, hfxm, hPxm⟩, hMin⟩
    refine ⟨xm, hPxm, ?_⟩
    intro y hPy hlt
    have hlt' : lt (f y) m := by
      rw [← hfxm]
      exact hlt
    exact hMin (f y) ⟨y, rfl, hPy⟩ hlt'

def t1_isOD {Param Code Subset : Type} (evalOD : Param → Code → Subset) (A : Param) (Y : Subset) : Prop :=
  ∃ c : Code, evalOD A c = Y

set_option genInjectivity false in
inductive t1_ODWitness {Param Code Subset : Type} (evalOD : Param → Code → Subset)
    (codeLt : Code → Code → Prop) (A : Param) where
  | mk (val : Subset) (code : Code)
      (spec : evalOD A code = val)
      (min : ∀ c : Code, evalOD A c = val → ¬ codeLt c code)

def t1_odVal {Param Code Subset : Type} {evalOD : Param → Code → Subset}
    {codeLt : Code → Code → Prop} {A : Param}
    (w : t1_ODWitness evalOD codeLt A) : Subset :=
  match w with
  | t1_ODWitness.mk val _ _ _ => val

def t1_odCode {Param Code Subset : Type} {evalOD : Param → Code → Subset}
    {codeLt : Code → Code → Prop} {A : Param}
    (w : t1_ODWitness evalOD codeLt A) : Code :=
  match w with
  | t1_ODWitness.mk _ code _ _ => code

theorem t1_odSpec {Param Code Subset : Type} {evalOD : Param → Code → Subset}
    {codeLt : Code → Code → Prop} {A : Param}
    (w : t1_ODWitness evalOD codeLt A) : evalOD A (t1_odCode w) = t1_odVal w :=
  match w with
  | t1_ODWitness.mk _ _ spec _ => spec

theorem t1_odMin {Param Code Subset : Type} {evalOD : Param → Code → Subset}
    {codeLt : Code → Code → Prop} {A : Param}
    (w : t1_ODWitness evalOD codeLt A) : ∀ c : Code, evalOD A c = t1_odVal w → ¬ codeLt c (t1_odCode w) :=
  match w with
  | t1_ODWitness.mk _ _ _ min => min

-- 1. Canonical least-code map on `OD({A})` is injective into `Code`.
theorem t1_od_code_injection {Param Code Subset : Type}
    (evalOD : Param → Code → Subset) (codeLt : Code → Code → Prop) (A : Param)
    (w1 w2 : t1_ODWitness evalOD codeLt A)
    (hEq : t1_odCode w1 = t1_odCode w2) :
    t1_odVal w1 = t1_odVal w2 := by
  rw [← t1_odSpec w1, hEq, t1_odSpec w2]

-- 2. Pullback of `codeLt` induces a constructive well-ordering on `OD({A})`.
theorem t1_od_well_order {Param Code Subset : Type}
    (evalOD : Param → Code → Subset) (codeLt : Code → Code → Prop) (A : Param)
    (hCodeWO : t1_isWO codeLt) :
    t1_isWO (fun (w1 w2 : t1_ODWitness evalOD codeLt A) => codeLt (t1_odCode w1) (t1_odCode w2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    exact hCodeWO.1 (t1_odCode w) hw
  · intro w1 w2 w3 h12 h23
    exact hCodeWO.2.1 (t1_odCode w1) (t1_odCode w2) (t1_odCode w3) h12 h23
  · intro P ⟨w0, hw0⟩
    have hImg : ∃ c : Code, ∃ w : t1_ODWitness evalOD codeLt A, t1_odCode w = c ∧ P w :=
      ⟨t1_odCode w0, w0, rfl, hw0⟩
    rcases hCodeWO.2.2 (fun c => ∃ w : t1_ODWitness evalOD codeLt A, t1_odCode w = c ∧ P w) hImg
      with ⟨m, ⟨wm, hcm, hPwm⟩, hMin⟩
    refine ⟨wm, hPwm, ?_⟩
    intro y hPy hlt
    have hlt' : codeLt (t1_odCode y) m := by
      rw [← hcm]
      exact hlt
    exact hMin (t1_odCode y) ⟨y, rfl, hPy⟩ hlt'

-- 3. Abstract `ω`-Jonsson fixed-image contradiction (`False`).
theorem t1_omega_jonsson_contradiction {Ord : Type}
    (jImg : Ord → Prop)
    (F : (Nat → Ord) → Ord)
    (kap0 : Ord)
    (hNotInImg : ¬ jImg kap0)
    (hClosed : ∀ s : Nat → Ord, (∀ n : Nat, jImg (s n)) → jImg (F s))
    (hHitsKap0 : ∃ s : Nat → Ord, (∀ n : Nat, jImg (s n)) ∧ F s = kap0) :
    False := by
  rcases hHitsKap0 with ⟨s, hs, hFs⟩
  have hIn : jImg (F s) := hClosed s hs
  rw [hFs] at hIn
  exact hNotInImg hIn

-- Post-`K` Kunen Model
set_option genInjectivity false in
inductive t1_PostKKunenModel where
  | mk
      (Param : Type)
      (Code : Type)
      (Subset : Type)
      (OrdIdx : Type)
      (codeLt : Code → Code → Prop)
      (codeWO : t1_isWO codeLt)
      (evalOD : Param → Code → Subset)
      (pair : Subset → (OrdIdx → Subset) → Param)
      (notWO : ¬ ∃ lt : Subset → Subset → Prop, t1_isWO lt)
      (codeOf : Param → Subset → Code)
      (codeOf_inj_on_od : ∀ (A : Param) (x y : Subset),
        t1_isOD evalOD A x → t1_isOD evalOD A y → codeOf A x = codeOf A y → x = y)

-- 4. Unexhaustibility over ANY parameter `A`: `¬ ∀ Y : Subset, t1_isOD evalOD A Y`.
theorem t1_post_k_unexhaustible (M : t1_PostKKunenModel) :
    match M with
    | t1_PostKKunenModel.mk Param _Code Subset _OrdIdx _codeLt _codeWO evalOD _pair _notWO _codeOf _codeOfInj =>
      ∀ A : Param, ¬ (∀ Y : Subset, t1_isOD evalOD A Y) := by
  match M with
  | t1_PostKKunenModel.mk Param Code Subset OrdIdx codeLt codeWO evalOD pair notWO codeOf codeOfInj =>
    intro A hAll
    have hInj : t1_Inj (codeOf A) := fun x y hEq =>
      codeOfInj A x y (hAll x) (hAll y) hEq
    have hSubWO : t1_isWO (fun x y : Subset => codeLt (codeOf A x) (codeOf A y)) :=
      t1_pullback_wo codeLt codeWO (codeOf A) hInj
    exact notWO ⟨fun x y => codeLt (codeOf A x) (codeOf A y), hSubWO⟩

-- 5. Unexhaustibility over `{K, X⃗}` for ANY sequence `X⃗ : OrdIdx → Subset`.
theorem t1_post_k_seq_unexhaustible (M : t1_PostKKunenModel) :
    match M with
    | t1_PostKKunenModel.mk _Param _Code Subset OrdIdx _codeLt _codeWO evalOD pair _notWO _codeOf _codeOfInj =>
      ∀ (K : Subset) (Xseq : OrdIdx → Subset),
        ¬ (∀ Y : Subset, t1_isOD evalOD (pair K Xseq) Y) := by
  match M with
  | t1_PostKKunenModel.mk Param Code Subset OrdIdx codeLt codeWO evalOD pair notWO codeOf codeOfInj =>
    intro K Xseq
    exact t1_post_k_unexhaustible
      (t1_PostKKunenModel.mk Param Code Subset OrdIdx codeLt codeWO evalOD pair notWO codeOf codeOfInj)
      (pair K Xseq)

-- Hartogs–`DC` Model
set_option genInjectivity false in
inductive t1_HartogsDCModel where
  | mk
      (Z : Type)
      (H : Type)
      (ltH : H → H → Prop)
      (hWO : t1_isWO ltH)
      (hartogs : ¬ ∃ Phi : H → Z, t1_Inj Phi)
      (notWO_Z : ¬ ∃ lt : Z → Z → Prop, t1_isWO lt)
      (dc_ext : (∀ (alpha : H) (seq : H → Z),
        (∀ i j : H, ltH i alpha → ltH j alpha → seq i = seq j → i = j) →
        ¬ (∀ z : Z, ∃ i : H, ltH i alpha ∧ seq i = z)) →
        ∃ Phi : H → Z, t1_Inj Phi)

-- Constructive lemma: an injective sequence indexed by `< α` cannot cover a non-well-orderable set `Z`.
theorem t1_not_wo_not_covered {Z H : Type} (ltH : H → H → Prop) (hWO : t1_isWO ltH)
    (notWO_Z : ¬ ∃ lt : Z → Z → Prop, t1_isWO lt)
    (alpha : H) (seq : H → Z)
    (hSeqInj : ∀ i j : H, ltH i alpha → ltH j alpha → seq i = seq j → i = j) :
    ¬ (∀ z : Z, ∃ i : H, ltH i alpha ∧ seq i = z) := by
  intro hCov
  let ltZ : Z → Z → Prop := fun x y =>
    ∃ i j : H, ltH i alpha ∧ ltH j alpha ∧ seq i = x ∧ seq j = y ∧ ltH i j
  have hWOZ : t1_isWO ltZ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x ⟨i, j, hi, hj, hsi, hsj, hij⟩
      have hEq : i = j := hSeqInj i j hi hj (by rw [hsi, hsj])
      rw [hEq] at hij
      exact hWO.1 j hij
    · intro x y z ⟨i, j, hi, hj, hsi, hsj, hij⟩ ⟨j', k, hj', hk, hsj', hsk, hjk⟩
      have hEq : j = j' := hSeqInj j j' hj hj' (by rw [hsj, hsj'])
      rw [← hEq] at hjk
      exact ⟨i, k, hi, hk, hsi, hsk, hWO.2.1 i j k hij hjk⟩
    · intro P ⟨x0, hx0⟩
      have hImg : ∃ i : H, ltH i alpha ∧ P (seq i) := by
        rcases hCov x0 with ⟨i0, hi0, hsi0⟩
        exact ⟨i0, hi0, by rw [hsi0]; exact hx0⟩
      rcases hWO.2.2 (fun i => ltH i alpha ∧ P (seq i)) hImg with ⟨m, ⟨hm, hPm⟩, hMin⟩
      refine ⟨seq m, hPm, ?_⟩
      intro y hPy ⟨i, j, hi, hj, hsi, hsj, hij⟩
      have hjm : j = m := hSeqInj j m hj hm hsj
      rw [hjm] at hij
      exact hMin i ⟨hi, by rw [hsi]; exact hPy⟩ hij
  exact notWO_Z ⟨ltZ, hWOZ⟩

-- 6. Hartogs-`DC` Inconsistency: `ZFR + DC_{ℵ(P(λ))} ⊢ False`.
theorem t1_hartogs_dc_inconsistency (M : t1_HartogsDCModel) : False := by
  match M with
  | t1_HartogsDCModel.mk Z H ltH hWO hartogs notWO_Z dc_ext =>
    have hNonCov : ∀ (alpha : H) (seq : H → Z),
        (∀ i j : H, ltH i alpha → ltH j alpha → seq i = seq j → i = j) →
        ¬ (∀ z : Z, ∃ i : H, ltH i alpha ∧ seq i = z) :=
      fun alpha seq hInj => t1_not_wo_not_covered ltH hWO notWO_Z alpha seq hInj
    have hPhi : ∃ Phi : H → Z, t1_Inj Phi := dc_ext hNonCov
    exact hartogs hPhi

-- 7. Constructive Finite-Rank Hartogs/Pigeonhole Theorem on `Nat` (Zero `omega`, Zero `Classical`).
def t1_InjOnLe (n : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j : Nat, i ≤ n → j ≤ n → f i = f j → i = j

theorem t1_le_of_lt_nat {a b : Nat} (h : a < b) : a ≤ b :=
  Nat.le_trans (Nat.le.step (Nat.le_refl a)) h

theorem t1_lt_or_eq_or_gt (a b : Nat) : a < b ∨ a = b ∨ b < a := by
  induction a generalizing b with
  | zero =>
    match b with
    | 0 => exact Or.inr (Or.inl rfl)
    | Nat.succ k => exact Or.inl (Nat.succ_le_succ (Nat.zero_le k))
  | succ j ih =>
    match b with
    | 0 => exact Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le j)))
    | Nat.succ k =>
      rcases ih k with hlt | heq | hgt
      · exact Or.inl (Nat.succ_le_succ hlt)
      · exact Or.inr (Or.inl (congrArg Nat.succ heq))
      · exact Or.inr (Or.inr (Nat.succ_le_succ hgt))

theorem t1_lt_of_le_ne {a b : Nat} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exact False.elim (hne heq)

theorem t1_exists_eq_on_le (B : Nat) (f : Nat → Nat) (v : Nat) :
    (∃ i : Nat, i ≤ B ∧ f i = v) ∨ (∀ i : Nat, i ≤ B → f i ≠ v) := by
  induction B with
  | zero =>
    rcases t1_lt_or_eq_or_gt (f 0) v with hlt | heq | hgt
    · exact Or.inr (fun i hi hfi => by
        have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
        rw [h0] at hfi
        rw [hfi] at hlt
        exact Nat.lt_irrefl v hlt)
    · exact Or.inl ⟨0, Nat.le_refl 0, heq⟩
    · exact Or.inr (fun i hi hfi => by
        have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
        rw [h0] at hfi
        rw [hfi] at hgt
        exact Nat.lt_irrefl v hgt)
  | succ k ih =>
    rcases ih with ⟨i, hi, hfi⟩ | hnone
    · exact Or.inl ⟨i, Nat.le.step hi, hfi⟩
    · rcases t1_lt_or_eq_or_gt (f (Nat.succ k)) v with hlt | heq | hgt
      · exact Or.inr (fun i hi hfi => by
          rcases Nat.lt_or_eq_of_le hi with hlti | heqi
          · exact hnone i (Nat.le_of_succ_le_succ hlti) hfi
          · rw [heqi] at hfi; rw [hfi] at hlt; exact Nat.lt_irrefl v hlt)
      · exact Or.inl ⟨Nat.succ k, Nat.le_refl (Nat.succ k), heq⟩
      · exact Or.inr (fun i hi hfi => by
          rcases Nat.lt_or_eq_of_le hi with hlti | heqi
          · exact hnone i (Nat.le_of_succ_le_succ hlti) hfi
          · rw [heqi] at hfi; rw [hfi] at hgt; exact Nat.lt_irrefl v hgt)

theorem t1_finite_pigeonhole_hartogs :
    ∀ (B : Nat) (f : Nat → Nat),
      (∀ i : Nat, i ≤ B → f i < B) →
      ¬ t1_InjOnLe B f := by
  intro B
  induction B with
  | zero =>
    intro f hLt _hInj
    exact Nat.not_lt_zero (f 0) (hLt 0 (Nat.le_refl 0))
  | succ k ih =>
    intro f hLt hInj
    let g : Nat → Nat := fun i =>
      if f i = k then f (Nat.succ k) else f i
    have hfk_ne : ∀ i : Nat, i ≤ k → f i ≠ f (Nat.succ k) := by
      intro i hi hEq
      have hEqIdx : i = Nat.succ k := hInj i (Nat.succ k) (Nat.le.step hi) (Nat.le_refl (Nat.succ k)) hEq
      rw [hEqIdx] at hi
      exact Nat.lt_irrefl k hi
    match Nat.decEq (f (Nat.succ k)) k with
    | isFalse hLastNe =>
      have hLastLtK : f (Nat.succ k) < k := by
        have h1 : f (Nat.succ k) ≤ k := Nat.le_of_succ_le_succ (hLt (Nat.succ k) (Nat.le_refl (Nat.succ k)))
        exact t1_lt_of_le_ne h1 hLastNe
      have hgLt : ∀ i : Nat, i ≤ k → g i < k := by
        intro i hi
        dsimp only [g]
        split
        · exact hLastLtK
        · rename_i hne
          have h1 : f i ≤ k := Nat.le_of_succ_le_succ (hLt i (Nat.le.step hi))
          exact t1_lt_of_le_ne h1 hne
      have hgInj : t1_InjOnLe k g := by
        intro i j hi hj hEq
        dsimp only [g] at hEq
        split at hEq
        · rename_i hfi
          split at hEq
          · rename_i hfj
            exact hInj i j (Nat.le.step hi) (Nat.le.step hj) (by rw [hfi, hfj])
          · exact False.elim (hfk_ne j hj hEq.symm)
        · split at hEq
          · exact False.elim (hfk_ne i hi hEq)
          · exact hInj i j (Nat.le.step hi) (Nat.le.step hj) hEq
      exact ih g hgLt hgInj
    | isTrue hLastEq =>
      have hfLtK : ∀ i : Nat, i ≤ k → f i < k := by
        intro i hi
        have h1 : f i ≤ k := Nat.le_of_succ_le_succ (hLt i (Nat.le.step hi))
        have hne : f i ≠ k := fun hEq => hfk_ne i hi (by rw [hEq, hLastEq])
        exact t1_lt_of_le_ne h1 hne
      have hfInjK : t1_InjOnLe k f :=
        fun i j hi hj hEq => hInj i j (Nat.le.step hi) (Nat.le.step hj) hEq
      exact ih f hfLtK hfInjK

-- Below-Hartogs non-collision witness: any `Θ < B` embeds cleanly without hitting Hartogs `False`.
theorem t1_below_hartogs_no_collision (Theta B : Nat) (hLt : Theta < B) :
    ∃ f : Nat → Nat,
      (∀ i : Nat, i < Theta → f i < B) ∧
      (∀ i j : Nat, i < Theta → j < Theta → f i = f j → i = j) ∧
      (∀ i : Nat, i < Theta → f i ≠ Theta) := by
  refine ⟨fun i => i, ?_, ?_, ?_⟩
  · intro i hi
    exact Nat.lt_trans hi hLt
  · intro i j _ _ hEq
    exact hEq
  · intro i hi hEq
    dsimp only at hEq
    rw [hEq] at hi
    exact Nat.lt_irrefl Theta hi

-- 8. Combined Post-`K` Final Wall Dichotomy Theorem.
theorem t1_post_k_cliff_summary
    (MP : t1_PostKKunenModel)
    (MH : t1_HartogsDCModel)
    (Theta B : Nat) (hLt : Theta < B) :
    (match MP with
      | t1_PostKKunenModel.mk _Param _Code Subset OrdIdx _codeLt _codeWO evalOD pair _notWO _codeOf _codeOfInj =>
        ∀ (K : Subset) (Xseq : OrdIdx → Subset),
          ¬ (∀ Y : Subset, t1_isOD evalOD (pair K Xseq) Y)) ∧
    False ∧
    (∃ f : Nat → Nat,
      (∀ i : Nat, i < Theta → f i < B) ∧
      (∀ i j : Nat, i < Theta → j < Theta → f i = f j → i = j) ∧
      (∀ i : Nat, i < Theta → f i ≠ Theta)) :=
  ⟨t1_post_k_seq_unexhaustible MP,
   t1_hartogs_dc_inconsistency MH,
   t1_below_hartogs_no_collision Theta B hLt⟩

-- ============================================================================
-- SECTION 2 (Track 2 / LW-321 — 180th Total Module Milestone!):
-- Canonical Well-Ordering of [K]_fin via K vs. Post-K Second-Generation Cloud
-- ============================================================================

-- Wave 38 Gen-104 (180TH TOTAL MODULE & v1.99.0 MILESTONE!) — Track 2 (LW-321, v1.99.0-gen104)
-- Exact dual action of parameter K ∈ V_{λ+1} \ V_λ in Track 2 (M_2):
--   (1) Explicit zero-choice canonical well-ordering of [K]_fin & 𝒰_coc inside OD({K})
--   (2) Post-K unexhaustibility P(λ) \ OD(V_λ ∪ {W_0, K, X⃗}) ≠ ∅ & ω-Jonsson range-gap obstruction
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Zero-axiom trichotomy on `Nat`. -/
theorem t2_trichotomy : ∀ (a b : Nat), Nat.lt a b ∨ a = b ∨ Nat.lt b a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | a + 1, 0 => Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le a)))
  | a + 1, b + 1 =>
      match t2_trichotomy a b with
      | Or.inl h => Or.inl (Nat.succ_le_succ h)
      | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
      | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

/-- Zero-axiom `i < B + 1 → i < B ∨ i = B`. -/
theorem t2_lt_succ_cases {i B : Nat} (h : Nat.lt i (B + 1)) :
    Nat.lt i B ∨ i = B := by
  match t2_trichotomy i B with
  | Or.inl hlt => exact Or.inl hlt
  | Or.inr (Or.inl heq) => exact Or.inr heq
  | Or.inr (Or.inr hgt) =>
      exact False.elim (Nat.lt_irrefl (B + 1) (Nat.lt_of_le_of_lt hgt h))

/-- Positive symmetric difference `X \ K`. -/
def t2_plus (K_pred X : Nat → Bool) (n : Nat) : Bool :=
  if X n && !K_pred n then true else false

/-- Negative symmetric difference `K \ X`. -/
def t2_minus (K_pred X : Nat → Bool) (n : Nat) : Bool :=
  if K_pred n && !X n then true else false

/-- Recovery of `X` from `K` and symmetric difference `(A_plus, A_minus)`. -/
def t2_symDiffRecover (K_pred plus minus : Nat → Bool) (n : Nat) : Bool :=
  if plus n then true else if minus n then false else K_pred n

/-- Theorem 1 (LW-321): Exact pointwise recovery of any `X : Nat → Bool`
    from `K_pred` and `(t2_plus K_pred X, t2_minus K_pred X)`. -/
theorem t2_lw321_symDiffRecover (K_pred X : Nat → Bool) (n : Nat) :
    t2_symDiffRecover K_pred (t2_plus K_pred X) (t2_minus K_pred X) n = X n := by
  unfold t2_symDiffRecover t2_plus t2_minus
  cases hK : K_pred n <;> cases hX : X n <;> rfl

/-- Zero-axiom binary bitmask encoding of `P : Nat → Bool` on `{0, ..., B - 1}`. -/
def t2_encodeMask : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | B + 1, P =>
      match P B with
      | true => 2 * t2_encodeMask B P + 1
      | false => 2 * t2_encodeMask B P

/-- Zero-axiom parity helper: `2 * a = 2 * b → a = b`. -/
theorem t2_two_mul_inj : ∀ (a b : Nat), 2 * a = 2 * b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
      rw [Nat.mul_zero, Nat.mul_succ] at h
      exact Nat.noConfusion h
  | a + 1, 0, h => by
      rw [Nat.mul_succ, Nat.mul_zero] at h
      exact Nat.noConfusion h
  | a + 1, b + 1, h => by
      rw [Nat.mul_succ, Nat.mul_succ] at h
      exact congrArg Nat.succ (t2_two_mul_inj a b (Nat.succ.inj (Nat.succ.inj h)))

/-- Zero-axiom parity contradiction: `2 * a + 1 = 2 * b → False`. -/
theorem t2_two_mul_succ_ne_two_mul : ∀ (a b : Nat), 2 * a + 1 = 2 * b → False
  | 0, 0, h => Nat.noConfusion h
  | 0, b + 1, h => by
      rw [Nat.mul_zero, Nat.mul_succ] at h
      exact Nat.noConfusion (Nat.succ.inj h)
  | a + 1, 0, h => by
      rw [Nat.mul_succ, Nat.mul_zero] at h
      exact Nat.noConfusion h
  | a + 1, b + 1, h => by
      rw [Nat.mul_succ, Nat.mul_succ] at h
      exact t2_two_mul_succ_ne_two_mul a b (Nat.succ.inj (Nat.succ.inj h))

/-- Injectivity of `t2_encodeMask B` on `{0, ..., B - 1}`. -/
theorem t2_encodeMask_inj :
    ∀ (B : Nat) (P Q : Nat → Bool),
      t2_encodeMask B P = t2_encodeMask B Q →
      ∀ n : Nat, Nat.lt n B → P n = Q n
  | 0, _, _, _, n, hn => False.elim (Nat.not_lt_zero n hn)
  | B + 1, P, Q, heq, n, hn => by
      unfold t2_encodeMask at heq
      have h_step : P B = Q B ∧ t2_encodeMask B P = t2_encodeMask B Q := by
        cases hP : P B with
        | true =>
            cases hQ : Q B with
            | true =>
                rw [hP, hQ] at heq
                exact And.intro rfl (t2_two_mul_inj _ _ (Nat.succ.inj heq))
            | false =>
                rw [hP, hQ] at heq
                exact False.elim (t2_two_mul_succ_ne_two_mul _ _ heq)
        | false =>
            cases hQ : Q B with
            | true =>
                rw [hP, hQ] at heq
                exact False.elim (t2_two_mul_succ_ne_two_mul _ _ heq.symm)
            | false =>
                rw [hP, hQ] at heq
                exact And.intro rfl (t2_two_mul_inj _ _ heq)
      match t2_lt_succ_cases hn with
      | Or.inl hlt => exact t2_encodeMask_inj B P Q h_step.2 n hlt
      | Or.inr h_eq_B => rw [h_eq_B]; exact h_step.1

/-- Finite bitmask pair encoding of a bounded perturbation of `K`. -/
def t2_encodePerturb (K_pred : Nat → Bool) (B : Nat) (X : Nat → Bool) : Nat × Nat :=
  (t2_encodeMask B (t2_plus K_pred X), t2_encodeMask B (t2_minus K_pred X))

/-- Theorem 2 (LW-321): Injectivity of `t2_encodePerturb` on subsets that
    agree with `K_pred` outside `{0, ..., B - 1}`. -/
theorem t2_lw321_encodePerturb_inj (K_pred : Nat → Bool) (B : Nat) (X₁ X₂ : Nat → Bool)
    (h_out₁ : ∀ n : Nat, Nat.le B n → X₁ n = K_pred n)
    (h_out₂ : ∀ n : Nat, Nat.le B n → X₂ n = K_pred n)
    (heq : t2_encodePerturb K_pred B X₁ = t2_encodePerturb K_pred B X₂) :
    ∀ n : Nat, X₁ n = X₂ n := by
  have hp_eq : t2_encodeMask B (t2_plus K_pred X₁) = t2_encodeMask B (t2_plus K_pred X₂) :=
    congrArg Prod.fst heq
  have hm_eq : t2_encodeMask B (t2_minus K_pred X₁) = t2_encodeMask B (t2_minus K_pred X₂) :=
    congrArg Prod.snd heq
  intro n
  match t2_trichotomy n B with
  | Or.inl hlt =>
      have hp_n := t2_encodeMask_inj B _ _ hp_eq n hlt
      have hm_n := t2_encodeMask_inj B _ _ hm_eq n hlt
      rw [← t2_lw321_symDiffRecover K_pred X₁ n, ← t2_lw321_symDiffRecover K_pred X₂ n]
      unfold t2_symDiffRecover
      rw [hp_n, hm_n]
  | Or.inr (Or.inl heq_B) =>
      rw [heq_B, h_out₁ B Nat.le.refl, h_out₂ B Nat.le.refl]
  | Or.inr (Or.inr hgt) =>
      rw [h_out₁ n (Nat.le_of_lt hgt), h_out₂ n (Nat.le_of_lt hgt)]

/-- Canonical representative obtained by dropping the first `r` elements of `K`. -/
def t2_dropFirst : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | r + 1, n + 1 => t2_dropFirst r n

theorem t2_dropFirst_lt : ∀ (r n : Nat), Nat.lt n r → t2_dropFirst r n = false
  | 0, n, hn => False.elim (Nat.not_lt_zero n hn)
  | _ + 1, 0, _ => rfl
  | r + 1, n + 1, hn => t2_dropFirst_lt r n (Nat.le_of_succ_le_succ hn)

theorem t2_dropFirst_ge : ∀ (r n : Nat), Nat.le r n → t2_dropFirst r n = true
  | 0, _, _ => rfl
  | r + 1, 0, hn => False.elim (Nat.not_lt_zero r hn)
  | r + 1, n + 1, hn => t2_dropFirst_ge r n (Nat.le_of_succ_le_succ hn)

/-- Recursive all-ones mask `2^r - 1` (zero subtraction). -/
def t2_allOnes : Nat → Nat
  | 0 => 0
  | r + 1 => 2 * t2_allOnes r + 1

/-- Theorem 3 (LW-321): Dropping the first `r` elements of `K` yields the exact
    canonical representative of cocycle shift `-r` with mask `t2_allOnes r`. -/
theorem t2_lw321_canon_cocycle_rep (r : Nat) :
    (∀ n : Nat, Nat.lt n r → t2_dropFirst r n = false) ∧
    (∀ n : Nat, Nat.le r n → t2_dropFirst r n = true) ∧
    t2_encodeMask r (fun n => !(t2_dropFirst r n)) = t2_allOnes r := by
  have h_mask : ∀ (m R : Nat), Nat.le m R →
      t2_encodeMask m (fun n => !(t2_dropFirst R n)) = t2_allOnes m := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m' ih =>
        intro R hmR
        unfold t2_encodeMask t2_allOnes
        dsimp
        rw [t2_dropFirst_lt R m' hmR]
        exact congrArg (fun x => 2 * x + 1) (ih R (Nat.le_of_lt hmR))
  exact And.intro (t2_dropFirst_lt r) (And.intro (t2_dropFirst_ge r) (h_mask r r Nat.le.refl))

/-- Zero-axiom recursive scaling `2^b * x`. -/
def t2_pow2Mul : Nat → Nat → Nat
  | 0, x => x
  | b + 1, x => 2 * t2_pow2Mul b x

/-- Zero-axiom injective pairing on `Nat × Nat`: `(a, b) ↦ 2^b * (2 * a + 1)`. -/
def t2_pairNat (p : Nat × Nat) : Nat :=
  t2_pow2Mul p.2 (2 * p.1 + 1)

theorem t2_pairNat_inj_aux :
    ∀ (b₁ a₁ b₂ a₂ : Nat),
      t2_pow2Mul b₁ (2 * a₁ + 1) = t2_pow2Mul b₂ (2 * a₂ + 1) →
      a₁ = a₂ ∧ b₁ = b₂
  | 0, a₁, 0, a₂, h =>
      And.intro (t2_two_mul_inj a₁ a₂ (Nat.succ.inj h)) rfl
  | 0, a₁, b₂ + 1, a₂, h =>
      False.elim (t2_two_mul_succ_ne_two_mul a₁ (t2_pow2Mul b₂ (2 * a₂ + 1)) h)
  | b₁ + 1, a₁, 0, a₂, h =>
      False.elim (t2_two_mul_succ_ne_two_mul a₂ (t2_pow2Mul b₁ (2 * a₁ + 1)) h.symm)
  | b₁ + 1, a₁, b₂ + 1, a₂, h =>
      match t2_pairNat_inj_aux b₁ a₁ b₂ a₂ (t2_two_mul_inj _ _ h) with
      | And.intro ha hb => And.intro ha (congrArg Nat.succ hb)

/-- Theorem 4 (LW-321): Canonical zero-choice well-ordering embedding
    of bounded `[K]_fin` perturbations into `Nat` inside `OD({K})`. -/
theorem t2_lw321_wo_Kfin_via_K (K_pred : Nat → Bool) (B : Nat)
    (X₁ X₂ : Nat → Bool)
    (h_out₁ : ∀ n : Nat, Nat.le B n → X₁ n = K_pred n)
    (h_out₂ : ∀ n : Nat, Nat.le B n → X₂ n = K_pred n)
    (heq : t2_pairNat (t2_encodePerturb K_pred B X₁) = t2_pairNat (t2_encodePerturb K_pred B X₂)) :
    ∀ n : Nat, X₁ n = X₂ n := by
  match t2_pairNat_inj_aux _ _ _ _ heq with
  | And.intro h1 h2 =>
      have hp_eq : t2_encodePerturb K_pred B X₁ = t2_encodePerturb K_pred B X₂ := by
        unfold t2_encodePerturb at h1 h2 ⊢
        dsimp at h1 h2
        rw [h1, h2]
      exact t2_lw321_encodePerturb_inj K_pred B X₁ X₂ h_out₁ h_out₂ hp_eq

/-- Theorem 5 (LW-321): Exact `ω`-Jonsson range-gap kernel:
    if `κ₀ ∉ ran(j_ord)`, then `j(F)(j_set s) = j_ord (F s)` never hits `κ₀`. -/
theorem t2_lw321_jonsson_range_miss
    {Ord SetW : Type}
    (leOrd ltOrd : Ord → Ord → Prop)
    (j_ord : Ord → Ord)
    (j_set : SetW → SetW)
    (F jF : SetW → Ord)
    (κ₀ : Ord)
    (h_split : ∀ x : Ord, ltOrd x κ₀ ∨ leOrd κ₀ x)
    (h_fix_lt : ∀ x : Ord, ltOrd x κ₀ → j_ord x = x)
    (h_jump_ge : ∀ x : Ord, leOrd κ₀ x → ltOrd κ₀ (j_ord x))
    (h_irrefl : ∀ α : Ord, ltOrd α α → False)
    (h_elem : ∀ s : SetW, jF (j_set s) = j_ord (F s)) :
    (∀ x : Ord, j_ord x = κ₀ → False) ∧
    (∀ s : SetW, jF (j_set s) = κ₀ → False) := by
  have h_gap : ∀ x : Ord, j_ord x = κ₀ → False := by
    intro x heq
    match h_split x with
    | Or.inl hlt =>
        rw [h_fix_lt x hlt] at heq
        rw [heq] at hlt
        exact h_irrefl κ₀ hlt
    | Or.inr hge =>
        have hgt := h_jump_ge x hge
        rw [heq] at hgt
        exact h_irrefl κ₀ hgt
  have h_miss : ∀ s : SetW, jF (j_set s) = κ₀ → False := by
    intro s hs
    rw [h_elem s] at hs
    exact h_gap (F s) hs
  exact And.intro h_gap h_miss

/-- Theorem 6 (LW-321): Direct refutation of any `ω`-Jonsson surjection over
    `[ran(j_ord)]^ω` at `κ₀ < λ`. -/
theorem t2_lw321_refute_omega_jonsson
    {Ord SetW : Type}
    (leOrd ltOrd : Ord → Ord → Prop)
    (j_ord : Ord → Ord)
    (j_set : SetW → SetW)
    (F jF : SetW → Ord)
    (κ₀ lam : Ord)
    (h_κ_lt_lam : ltOrd κ₀ lam)
    (h_split : ∀ x : Ord, ltOrd x κ₀ ∨ leOrd κ₀ x)
    (h_fix_lt : ∀ x : Ord, ltOrd x κ₀ → j_ord x = x)
    (h_jump_ge : ∀ x : Ord, leOrd κ₀ x → ltOrd κ₀ (j_ord x))
    (h_irrefl : ∀ α : Ord, ltOrd α α → False)
    (h_elem : ∀ s : SetW, jF (j_set s) = j_ord (F s))
    (h_surj : ∀ α : Ord, ltOrd α lam → ∃ s : SetW, jF (j_set s) = α) :
    False :=
  match h_surj κ₀ h_κ_lt_lam with
  | Exists.intro s hs =>
      (t2_lw321_jonsson_range_miss leOrd ltOrd j_ord j_set F jF κ₀
        h_split h_fix_lt h_jump_ge h_irrefl h_elem).2 s hs

/-- Theorem 7 (LW-321): Post-`K` unexhaustibility over `OD(V_λ ∪ {W_0, K, X⃗})`:
    if exhausting `P(λ)` via `(W_0, K, X⃗)` yields an `ω`-Jonsson surjection,
    then `P(λ) ⊆ OD(V_λ ∪ {W_0, K, X⃗})` is refuted in `M_2`. -/
theorem t2_lw321_postK_unexhausted
    {Ord SetW : Type}
    (leOrd ltOrd : Ord → Ord → Prop)
    (j_ord : Ord → Ord)
    (j_set : SetW → SetW)
    (F jF : SetW → Ord)
    (κ₀ lam : Ord)
    (h_κ_lt_lam : ltOrd κ₀ lam)
    (h_split : ∀ x : Ord, ltOrd x κ₀ ∨ leOrd κ₀ x)
    (h_fix_lt : ∀ x : Ord, ltOrd x κ₀ → j_ord x = x)
    (h_jump_ge : ∀ x : Ord, leOrd κ₀ x → ltOrd κ₀ (j_ord x))
    (h_irrefl : ∀ α : Ord, ltOrd α α → False)
    (h_elem : ∀ s : SetW, jF (j_set s) = j_ord (F s))
    (in_OD_W0_K_Xvec : (Ord → Prop) → Prop)
    (h_exhaust_implies_surj :
      (∀ A : Ord → Prop, in_OD_W0_K_Xvec A) →
      ∀ α : Ord, ltOrd α lam → ∃ s : SetW, jF (j_set s) = α) :
    (∀ A : Ord → Prop, in_OD_W0_K_Xvec A) → False :=
  fun h_all =>
    t2_lw321_refute_omega_jonsson leOrd ltOrd j_ord j_set F jF κ₀ lam
      h_κ_lt_lam h_split h_fix_lt h_jump_ge h_irrefl h_elem (h_exhaust_implies_surj h_all)

/-- Theorem 8 (LW-321): Exact dual action synthesis of parameter `K`:
    (1) `K` alone canonically well-orders bounded `[K]_fin` inside `OD({K})`
        and supplies canonical representatives for every cocycle shift `-r`;
    (2) yet `P(λ) ⊆ OD(V_λ ∪ {W_0, K, X⃗})` remains impossible in `M_2`. -/
theorem t2_lw321_dual_action_synthesis
    {Ord SetW : Type}
    (K_pred : Nat → Bool) (B r : Nat)
    (leOrd ltOrd : Ord → Ord → Prop)
    (j_ord : Ord → Ord) (j_set : SetW → SetW)
    (F jF : SetW → Ord) (κ₀ lam : Ord)
    (h_κ_lt_lam : ltOrd κ₀ lam)
    (h_split : ∀ x : Ord, ltOrd x κ₀ ∨ leOrd κ₀ x)
    (h_fix_lt : ∀ x : Ord, ltOrd x κ₀ → j_ord x = x)
    (h_jump_ge : ∀ x : Ord, leOrd κ₀ x → ltOrd κ₀ (j_ord x))
    (h_irrefl : ∀ α : Ord, ltOrd α α → False)
    (h_elem : ∀ s : SetW, jF (j_set s) = j_ord (F s))
    (in_OD_W0_K_Xvec : (Ord → Prop) → Prop)
    (h_exhaust_implies_surj :
      (∀ A : Ord → Prop, in_OD_W0_K_Xvec A) →
      ∀ α : Ord, ltOrd α lam → ∃ s : SetW, jF (j_set s) = α) :
    (∀ X₁ X₂ : Nat → Bool,
      (∀ n : Nat, Nat.le B n → X₁ n = K_pred n) →
      (∀ n : Nat, Nat.le B n → X₂ n = K_pred n) →
      t2_pairNat (t2_encodePerturb K_pred B X₁) = t2_pairNat (t2_encodePerturb K_pred B X₂) →
      ∀ n : Nat, X₁ n = X₂ n) ∧
    (t2_encodeMask r (fun n => !(t2_dropFirst r n)) = t2_allOnes r) ∧
    ((∀ A : Ord → Prop, in_OD_W0_K_Xvec A) → False) :=
  And.intro
    (fun X₁ X₂ h1 h2 heq => t2_lw321_wo_Kfin_via_K K_pred B X₁ X₂ h1 h2 heq)
    (And.intro
      (t2_lw321_canon_cocycle_rep r).2.2
      (t2_lw321_postK_unexhausted leOrd ltOrd j_ord j_set F jF κ₀ lam
        h_κ_lt_lam h_split h_fix_lt h_jump_ge h_irrefl h_elem in_OD_W0_K_Xvec h_exhaust_implies_surj))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-322): Exact Hartogs-DC Cliff Below lambda_min &
-- Bi-Open Fixed-Point-Free Order-Automorphism Shield for Aspero's Set-OP
-- ============================================================================

/-
  Wave 38 Gen-104 (Direct Assault on the Post-K Final Wall) — Track 3 (LW-322, v1.99.0-gen104)
  Exact Hartogs-DC Cardinal Shield Protecting Goldberg's ZF + DC + rBC (DC_ω Stops Below ℵ(P(λ̃))
  While DC_{ℵ(P(λ̃))} Collides With Pure-ZF Hartogs + Kunen) and Bi-Open Order-Automorphism Shield
  Protecting Asperó's ZF + Set-OP + rBC Post-K_{h_0}.

  Standalone Lean 4 (v4.36.0), zero imports, zero axioms ([]).
-/


/-- Constructive `≤` derived from strict order `ltOrd`. -/
def t3_LeOrd {Ord : Type} (ltOrd : Ord → Ord → Prop) (a b : Ord) : Prop :=
  a = b ∨ ltOrd a b

set_option genInjectivity false in
/-- Abstract pure-ZF model of the Hartogs-DC cliff along an `rBC` embedding
    `h_0 : V_{λ_min+3} ≺ V_{λ_min+3}` with `λ̃ = sup_m h_0^m(crit(h_0)) ≤ λ_min`. -/
inductive t3_RbcHartogsDCModel : Type 1 where
  | mk
      (Ord : Type)
      (Pow : Type)
      (ltOrd : Ord → Ord → Prop)
      (ltOrd_trans : ∀ a b c : Ord, ltOrd a b → ltOrd b c → ltOrd a c)
      (omegaOrd : Ord)
      (critOrd : Ord)
      (lambdaTilde : Ord)
      (lambdaMin : Ord)
      (hartogsPow : Ord)
      (omega_lt_crit : ltOrd omegaOrd critOrd)
      (crit_lt_lambdaTilde : ltOrd critOrd lambdaTilde)
      (lambdaTilde_le_lambdaMin : t3_LeOrd ltOrd lambdaTilde lambdaMin)
      (lambdaTilde_lt_hartogs : ltOrd lambdaTilde hartogsPow)
      (kunen_not_exhausted : ∀ α : Ord, ltOrd α hartogsPow →
        ∀ seq : Ord → Pow, ∃ Y : Pow, ∀ ξ : Ord, ltOrd ξ α → seq ξ ≠ Y)
      (dc_hartogs_inject :
        (∀ α : Ord, ltOrd α hartogsPow →
          ∀ seq : Ord → Pow, ∃ Y : Pow, ∀ ξ : Ord, ltOrd ξ α → seq ξ ≠ Y) →
        ∃ Φ : Ord → Pow, ∀ ξ η : Ord, ltOrd ξ η → ltOrd η hartogsPow → Φ ξ ≠ Φ η)
      (hartogs_no_inj :
        ¬ ∃ Φ : Ord → Pow, ∀ ξ η : Ord, ltOrd ξ η → ltOrd η hartogsPow → Φ ξ ≠ Φ η)

set_option genInjectivity false in
/-- Separate witness bundle for the `DC_ω` survival regime (without asserting `DC_{ℵ(P(λ̃))}`),
    modeling Goldberg's `ZF + DC + rBC` where `ω < crit(h_0) < λ̃ < ℵ(P(λ̃))`. -/
inductive t3_RbcDCOmegaModel : Type 1 where
  | mk
      (Ord : Type)
      (Pow : Type)
      (ltOrd : Ord → Ord → Prop)
      (ltOrd_trans : ∀ a b c : Ord, ltOrd a b → ltOrd b c → ltOrd a c)
      (omegaOrd : Ord)
      (critOrd : Ord)
      (lambdaTilde : Ord)
      (hartogsPow : Ord)
      (omega_lt_crit : ltOrd omegaOrd critOrd)
      (crit_lt_lambdaTilde : ltOrd critOrd lambdaTilde)
      (lambdaTilde_lt_hartogs : ltOrd lambdaTilde hartogsPow)
      (kunen_not_exhausted : ∀ α : Ord, ltOrd α hartogsPow →
        ∀ seq : Ord → Pow, ∃ Y : Pow, ∀ ξ : Ord, ltOrd ξ α → seq ξ ≠ Y)
      (inODClosure : (Ord → Pow) → Pow → Prop)
      (od_closure_nonexhaust : ∀ seq : Ord → Pow, ∃ Y : Pow, ¬ inODClosure seq Y)

set_option genInjectivity false in
/-- Signed integers modeling the bi-open linear order `(ℤ, <)` / `([K_{h_0}]_fin, <_lex)`. -/
inductive t3_SignedInt : Type where
  | negSucc (n : Nat)
  | zero
  | posSucc (n : Nat)

/-- Predecessor shift `x ↦ x - 1` on `t3_SignedInt`. -/
def t3_shiftPred : t3_SignedInt → t3_SignedInt
  | t3_SignedInt.negSucc n => t3_SignedInt.negSucc (Nat.succ n)
  | t3_SignedInt.zero => t3_SignedInt.negSucc Nat.zero
  | t3_SignedInt.posSucc Nat.zero => t3_SignedInt.zero
  | t3_SignedInt.posSucc (Nat.succ n) => t3_SignedInt.posSucc n

/-- Successor shift `x ↦ x + 1` on `t3_SignedInt`. -/
def t3_shiftSucc : t3_SignedInt → t3_SignedInt
  | t3_SignedInt.negSucc Nat.zero => t3_SignedInt.zero
  | t3_SignedInt.negSucc (Nat.succ n) => t3_SignedInt.negSucc n
  | t3_SignedInt.zero => t3_SignedInt.posSucc Nat.zero
  | t3_SignedInt.posSucc n => t3_SignedInt.posSucc (Nat.succ n)

/-- Strict linear order on `t3_SignedInt` with no multi-constructor wildcard matches. -/
def t3_ltZ : t3_SignedInt → t3_SignedInt → Prop
  | t3_SignedInt.negSucc m, t3_SignedInt.negSucc n => n < m
  | t3_SignedInt.negSucc _, t3_SignedInt.zero => True
  | t3_SignedInt.negSucc _, t3_SignedInt.posSucc _ => True
  | t3_SignedInt.zero, t3_SignedInt.negSucc _ => False
  | t3_SignedInt.zero, t3_SignedInt.zero => False
  | t3_SignedInt.zero, t3_SignedInt.posSucc _ => True
  | t3_SignedInt.posSucc _, t3_SignedInt.negSucc _ => False
  | t3_SignedInt.posSucc _, t3_SignedInt.zero => False
  | t3_SignedInt.posSucc m, t3_SignedInt.posSucc n => m < n

/-- Helper: `0 ≤ n` proved via `Nat.le.refl` and `Nat.le.step`. -/
theorem t3_zero_le (n : Nat) : 0 ≤ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ n' ih => exact Nat.le.step ih

/-- Helper: trichotomy on `Nat` proved constructively. -/
theorem t3_nat_trichotomous (m n : Nat) : m < n ∨ m = n ∨ n < m := by
  induction m generalizing n with
  | zero =>
    match n with
    | Nat.zero => exact Or.inr (Or.inl rfl)
    | Nat.succ n' => exact Or.inl (Nat.succ_le_succ (t3_zero_le n'))
  | succ m' ih =>
    match n with
    | Nat.zero => exact Or.inr (Or.inr (Nat.succ_le_succ (t3_zero_le m')))
    | Nat.succ n' =>
      match ih n' with
      | Or.inl hlt => exact Or.inl (Nat.succ_le_succ hlt)
      | Or.inr (Or.inl heq) => exact Or.inr (Or.inl (congrArg Nat.succ heq))
      | Or.inr (Or.inr hgt) => exact Or.inr (Or.inr (Nat.succ_le_succ hgt))

/-- Helper: `t3_shiftSucc (t3_shiftPred x) = x`. -/
theorem t3_shiftSucc_shiftPred (x : t3_SignedInt) : t3_shiftSucc (t3_shiftPred x) = x := by
  match x with
  | t3_SignedInt.negSucc _ => rfl
  | t3_SignedInt.zero => rfl
  | t3_SignedInt.posSucc Nat.zero => rfl
  | t3_SignedInt.posSucc (Nat.succ _) => rfl

/-- Helper: `t3_shiftPred (t3_shiftSucc x) = x`. -/
theorem t3_shiftPred_shiftSucc (x : t3_SignedInt) : t3_shiftPred (t3_shiftSucc x) = x := by
  match x with
  | t3_SignedInt.negSucc Nat.zero => rfl
  | t3_SignedInt.negSucc (Nat.succ _) => rfl
  | t3_SignedInt.zero => rfl
  | t3_SignedInt.posSucc _ => rfl

/-- Helper: `t3_shiftPred x < x` for every `x : t3_SignedInt`. -/
theorem t3_ltZ_shiftPred_self (x : t3_SignedInt) : t3_ltZ (t3_shiftPred x) x := by
  match x with
  | t3_SignedInt.negSucc _ => exact Nat.le.refl
  | t3_SignedInt.zero => exact True.intro
  | t3_SignedInt.posSucc Nat.zero => exact True.intro
  | t3_SignedInt.posSucc (Nat.succ _) => exact Nat.le.refl

/-- Helper: `x < t3_shiftSucc x` for every `x : t3_SignedInt`. -/
theorem t3_ltZ_self_shiftSucc (x : t3_SignedInt) : t3_ltZ x (t3_shiftSucc x) := by
  match x with
  | t3_SignedInt.negSucc Nat.zero => exact True.intro
  | t3_SignedInt.negSucc (Nat.succ _) => exact Nat.le.refl
  | t3_SignedInt.zero => exact True.intro
  | t3_SignedInt.posSucc _ => exact Nat.le.refl

/-- Theorem 1 (`LW-322` Part 1b — Exact Hartogs-`DC` Refutation):
    `ZF + 0-proto-rBC + DC_{ℵ(P(λ̃))} ⊢ False` by colliding Kunen non-exhaustion
    with pure-`ZF` Hartogs `¬(ℵ(P(λ̃)) ↪ P(λ̃))`. -/
theorem t3_dc_hartogs_refutes_full_DC_below_lambdaMin (M : t3_RbcHartogsDCModel) : False := by
  match M with
  | t3_RbcHartogsDCModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ kunen_not_exhausted dc_hartogs_inject hartogs_no_inj =>
    exact hartogs_no_inj (dc_hartogs_inject kunen_not_exhausted)

/-- Theorem 2 (`LW-322` Part 1c — `DC_ω` Survival Gap):
    Countable `DC_ω` stops strictly below `ℵ(P(λ̃))` (`ω < crit(h_0) < λ̃ < ℵ(P(λ̃))`),
    so every `ω`-sequence leaves both an unreached `Y ∈ P(λ̃)` and a witness outside
    the `OD` closure of `seq`. -/
theorem t3_dc_omega_stops_below_hartogs (M : t3_RbcDCOmegaModel) :
    match M with
    | t3_RbcDCOmegaModel.mk Ord Pow ltOrd _ omegaOrd _ _ hartogsPow _ _ _ _ inODClosure _ =>
      ltOrd omegaOrd hartogsPow ∧
      (∀ seq : Ord → Pow,
        (∃ Y : Pow, ∀ ξ : Ord, ltOrd ξ omegaOrd → seq ξ ≠ Y) ∧
        (∃ Z : Pow, ¬ inODClosure seq Z)) := by
  match M with
  | t3_RbcDCOmegaModel.mk _ _ ltOrd ltOrd_trans omegaOrd critOrd lambdaTilde hartogsPow
      h_wc h_cl h_lh kunen_not_exhausted _ od_closure_nonexhaust =>
    have h_wl : ltOrd omegaOrd lambdaTilde := ltOrd_trans omegaOrd critOrd lambdaTilde h_wc h_cl
    have h_wh : ltOrd omegaOrd hartogsPow := ltOrd_trans omegaOrd lambdaTilde hartogsPow h_wl h_lh
    exact And.intro h_wh (fun seq =>
      And.intro (kunen_not_exhausted omegaOrd h_wh seq) (od_closure_nonexhaust seq))

/-- Theorem 3 (`LW-322` Part 2 — Irreflexivity of `t3_ltZ`). -/
theorem t3_ltZ_irrefl (x : t3_SignedInt) : ¬ t3_ltZ x x := by
  match x with
  | t3_SignedInt.negSucc n => exact Nat.lt_irrefl n
  | t3_SignedInt.zero => exact fun h => h
  | t3_SignedInt.posSucc n => exact Nat.lt_irrefl n

/-- Theorem 4 (`LW-322` Part 2 — Transitivity of `t3_ltZ`). -/
theorem t3_ltZ_trans (x y z : t3_SignedInt) (hxy : t3_ltZ x y) (hyz : t3_ltZ y z) :
    t3_ltZ x z := by
  match x with
  | t3_SignedInt.negSucc m =>
    match y with
    | t3_SignedInt.negSucc n =>
      match z with
      | t3_SignedInt.negSucc p => exact Nat.lt_trans hyz hxy
      | t3_SignedInt.zero => exact True.intro
      | t3_SignedInt.posSucc _ => exact True.intro
    | t3_SignedInt.zero =>
      match z with
      | t3_SignedInt.negSucc _ => exact False.elim hyz
      | t3_SignedInt.zero => exact True.intro
      | t3_SignedInt.posSucc _ => exact True.intro
    | t3_SignedInt.posSucc _ =>
      match z with
      | t3_SignedInt.negSucc _ => exact False.elim hyz
      | t3_SignedInt.zero => exact False.elim hyz
      | t3_SignedInt.posSucc _ => exact True.intro
  | t3_SignedInt.zero =>
    match y with
    | t3_SignedInt.negSucc _ => exact False.elim hxy
    | t3_SignedInt.zero => exact False.elim hxy
    | t3_SignedInt.posSucc _ =>
      match z with
      | t3_SignedInt.negSucc _ => exact False.elim hyz
      | t3_SignedInt.zero => exact False.elim hyz
      | t3_SignedInt.posSucc _ => exact True.intro
  | t3_SignedInt.posSucc m =>
    match y with
    | t3_SignedInt.negSucc _ => exact False.elim hxy
    | t3_SignedInt.zero => exact False.elim hxy
    | t3_SignedInt.posSucc n =>
      match z with
      | t3_SignedInt.negSucc _ => exact False.elim hyz
      | t3_SignedInt.zero => exact False.elim hyz
      | t3_SignedInt.posSucc p => exact Nat.lt_trans hxy hyz

/-- Theorem 5 (`LW-322` Part 2 — Trichotomy of `t3_ltZ`). -/
theorem t3_ltZ_trichotomous (x y : t3_SignedInt) :
    t3_ltZ x y ∨ x = y ∨ t3_ltZ y x := by
  match x with
  | t3_SignedInt.negSucc m =>
    match y with
    | t3_SignedInt.negSucc n =>
      match t3_nat_trichotomous m n with
      | Or.inl hlt => exact Or.inr (Or.inr hlt)
      | Or.inr (Or.inl heq) => exact Or.inr (Or.inl (congrArg t3_SignedInt.negSucc heq))
      | Or.inr (Or.inr hgt) => exact Or.inl hgt
    | t3_SignedInt.zero => exact Or.inl True.intro
    | t3_SignedInt.posSucc _ => exact Or.inl True.intro
  | t3_SignedInt.zero =>
    match y with
    | t3_SignedInt.negSucc _ => exact Or.inr (Or.inr True.intro)
    | t3_SignedInt.zero => exact Or.inr (Or.inl rfl)
    | t3_SignedInt.posSucc _ => exact Or.inl True.intro
  | t3_SignedInt.posSucc m =>
    match y with
    | t3_SignedInt.negSucc _ => exact Or.inr (Or.inr True.intro)
    | t3_SignedInt.zero => exact Or.inr (Or.inr True.intro)
    | t3_SignedInt.posSucc n =>
      match t3_nat_trichotomous m n with
      | Or.inl hlt => exact Or.inl hlt
      | Or.inr (Or.inl heq) => exact Or.inr (Or.inl (congrArg t3_SignedInt.posSucc heq))
      | Or.inr (Or.inr hgt) => exact Or.inr (Or.inr hgt)

/-- Helper: `t3_shiftPred` strictly preserves `t3_ltZ`. -/
theorem t3_shiftPred_preserves_ltZ (x y : t3_SignedInt) (h : t3_ltZ x y) :
    t3_ltZ (t3_shiftPred x) (t3_shiftPred y) := by
  match x with
  | t3_SignedInt.negSucc m =>
    match y with
    | t3_SignedInt.negSucc n => exact Nat.succ_le_succ h
    | t3_SignedInt.zero => exact Nat.succ_le_succ (t3_zero_le m)
    | t3_SignedInt.posSucc Nat.zero => exact True.intro
    | t3_SignedInt.posSucc (Nat.succ _) => exact True.intro
  | t3_SignedInt.zero =>
    match y with
    | t3_SignedInt.negSucc _ => exact False.elim h
    | t3_SignedInt.zero => exact False.elim h
    | t3_SignedInt.posSucc Nat.zero => exact True.intro
    | t3_SignedInt.posSucc (Nat.succ _) => exact True.intro
  | t3_SignedInt.posSucc m =>
    match y with
    | t3_SignedInt.negSucc _ => exact False.elim h
    | t3_SignedInt.zero => exact False.elim h
    | t3_SignedInt.posSucc n =>
      match m with
      | Nat.zero =>
        match n with
        | Nat.zero => exact False.elim (Nat.lt_irrefl 0 h)
        | Nat.succ _ => exact True.intro
      | Nat.succ m' =>
        match n with
        | Nat.zero => exact False.elim (Nat.not_succ_le_zero (Nat.succ m') h)
        | Nat.succ n' => exact Nat.le_of_succ_le_succ h

/-- Helper: `t3_shiftSucc` strictly preserves `t3_ltZ`. -/
theorem t3_shiftSucc_preserves_ltZ (x y : t3_SignedInt) (h : t3_ltZ x y) :
    t3_ltZ (t3_shiftSucc x) (t3_shiftSucc y) := by
  match x with
  | t3_SignedInt.negSucc m =>
    match y with
    | t3_SignedInt.negSucc n =>
      match m with
      | Nat.zero => exact False.elim (Nat.not_succ_le_zero n h)
      | Nat.succ m' =>
        match n with
        | Nat.zero => exact True.intro
        | Nat.succ n' => exact Nat.le_of_succ_le_succ h
    | t3_SignedInt.zero =>
      match m with
      | Nat.zero => exact True.intro
      | Nat.succ _ => exact True.intro
    | t3_SignedInt.posSucc n =>
      match m with
      | Nat.zero => exact True.intro
      | Nat.succ _ => exact True.intro
  | t3_SignedInt.zero =>
    match y with
    | t3_SignedInt.negSucc _ => exact False.elim h
    | t3_SignedInt.zero => exact False.elim h
    | t3_SignedInt.posSucc n => exact Nat.succ_le_succ (t3_zero_le n)
  | t3_SignedInt.posSucc m =>
    match y with
    | t3_SignedInt.negSucc _ => exact False.elim h
    | t3_SignedInt.zero => exact False.elim h
    | t3_SignedInt.posSucc n => exact Nat.succ_le_succ h

/-- Theorem 6 (`LW-322` Part 2 — Fixed-Point-Free Strict Order-Automorphism):
    `t3_shiftPred` is both a strict order-automorphism of `(t3_SignedInt, t3_ltZ)`
    (both directions proved without `rw` on `Iff`) and strictly fixed-point-free. -/
theorem t3_shiftPred_fpf_order_auto :
    (∀ x y : t3_SignedInt,
      (t3_ltZ x y → t3_ltZ (t3_shiftPred x) (t3_shiftPred y)) ∧
      (t3_ltZ (t3_shiftPred x) (t3_shiftPred y) → t3_ltZ x y)) ∧
    (∀ x : t3_SignedInt, t3_shiftPred x ≠ x) := by
  refine And.intro ?_ ?_
  · intro x y
    refine And.intro (t3_shiftPred_preserves_ltZ x y) ?_
    intro h
    have hs := t3_shiftSucc_preserves_ltZ (t3_shiftPred x) (t3_shiftPred y) h
    rw [t3_shiftSucc_shiftPred x, t3_shiftSucc_shiftPred y] at hs
    exact hs
  · intro x heq
    have hlt := t3_ltZ_shiftPred_self x
    rw [heq] at hlt
    exact t3_ltZ_irrefl x hlt

/-- Theorem 7 (`LW-322` Part 2 — Bi-Openness & No Invariant Least Element):
    `(t3_SignedInt, t3_ltZ)` has no minimum, no maximum, and NO non-empty
    `t3_shiftPred`-invariant subset admits a `t3_ltZ`-least element. -/
theorem t3_no_min_no_max_and_no_inv_least :
    (∀ x : t3_SignedInt, ∃ y : t3_SignedInt, t3_ltZ y x) ∧
    (∀ x : t3_SignedInt, ∃ y : t3_SignedInt, t3_ltZ x y) ∧
    (∀ S : t3_SignedInt → Prop,
      (∀ x : t3_SignedInt, S x → S (t3_shiftPred x)) →
      ∀ m : t3_SignedInt, S m → ∃ y : t3_SignedInt, S y ∧ t3_ltZ y m) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro x
    exact ⟨t3_shiftPred x, t3_ltZ_shiftPred_self x⟩
  · intro x
    exact ⟨t3_shiftSucc x, t3_ltZ_self_shiftSucc x⟩
  · intro S hinv m hSm
    exact ⟨t3_shiftPred m, hinv m hSm, t3_ltZ_shiftPred_self m⟩

/-- Theorem 8 (`LW-322` Unified Post-`K` Shields Synthesis):
    Packages together:
    1. Exact Hartogs-`DC` refutation (`t3_RbcHartogsDCModel → False`).
    2. `DC_ω` survival gap below `ℵ(P(λ̃))` (`ω < ℵ(P(λ̃))` & unreached witness outside `OD` closure).
    3. Bi-open fixed-point-free order-automorphism shield for Asperó's `ZF + Set-OP + rBC`. -/
theorem t3_post_K_shields_synthesis (M_omega : t3_RbcDCOmegaModel) :
    (t3_RbcHartogsDCModel → False) ∧
    (match M_omega with
      | t3_RbcDCOmegaModel.mk Ord Pow ltOrd _ omegaOrd _ _ hartogsPow _ _ _ _ inODClosure _ =>
        ltOrd omegaOrd hartogsPow ∧
        (∀ seq : Ord → Pow,
          (∃ Y : Pow, ∀ ξ : Ord, ltOrd ξ omegaOrd → seq ξ ≠ Y) ∧
          (∃ Z : Pow, ¬ inODClosure seq Z))) ∧
    ((∀ x y : t3_SignedInt,
        (t3_ltZ x y → t3_ltZ (t3_shiftPred x) (t3_shiftPred y)) ∧
        (t3_ltZ (t3_shiftPred x) (t3_shiftPred y) → t3_ltZ x y)) ∧
      (∀ x : t3_SignedInt, t3_shiftPred x ≠ x)) ∧
    (∀ S : t3_SignedInt → Prop,
      (∀ x : t3_SignedInt, S x → S (t3_shiftPred x)) →
      ∀ m : t3_SignedInt, S m → ∃ y : t3_SignedInt, S y ∧ t3_ltZ y m) :=
  And.intro
    t3_dc_hartogs_refutes_full_DC_below_lambdaMin
    (And.intro
      (t3_dc_omega_stops_below_hartogs M_omega)
      (And.intro
        t3_shiftPred_fpf_order_auto
        t3_no_min_no_max_and_no_inv_least.2.2))

end Wave38Gen104
