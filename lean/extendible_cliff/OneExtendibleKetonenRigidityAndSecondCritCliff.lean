import OneExtendibleTraceShiftAndDefinabilityCliff
import OneExtendibleZFCFirstStepAndReflectionCalibration

/-!
# Ketonen Rigidity, Strict Ascent, and Second Critical Point Cliff (`Wave 63 Gen-173`, `LW-527`)

26th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleKetonenRigidityAndSecondCritCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `TR`, zero `UA`, zero `minRankTrace`**):

1. **`elementary_moveLaws_of_fix_kappa`**: For `r : V` with `Elementary (vRank H) r`,
   `app r κ = κ`, `cκ : ClosedRank κ`, `cH : ClosedRank H`, `hκH : κ ∈ H`, and `D ∈ KW κ κ`,
   proves `MoveLaws r κ D ∧ app r D ∈ KW κ κ`.
2. **`oneExtendible_intI3_forces_strict_ketonen_ascent`** (unconditional pure-`ZF` theorem
   killing Escape Door B of Gen-172): Given any 1-extendible witness `(κ, H, p)` and any
   `IsIntElem (vRank κ) q` with `CriticalAt q c`, `c ∈ κ`, there exist `t₀` and `x₀ ∈ κ`
   such that for `r₀ := app p t₀` and `u := trace p κ κ`:
   - `Elementary (vRank κ) t₀`, `app t₀ x₀ ≠ x₀`,
   - `app r₀ κ = κ`,
   - `u ∈ KW κ κ ∧ app r₀ u ∈ KW κ κ`,
   - `KRel κ κ u (app r₀ u)` (strict Ketonen-order ascent), and
   - `app (kRank κ κ) u ∈ app (kRank κ κ) (app r₀ u)` (strict Ketonen-rank ascent).
3. **`oneExtendible_intI3_forces_second_crit_above_kappa`**: Under the same hypotheses plus
   `hρH : app (kRank κ κ) (trace p κ κ) ∈ H`, proves that `r₀ := app p t₀` strictly moves
   `ρ_p := app (kRank κ κ) (trace p κ κ)` (`ρ_p ∈ app r₀ ρ_p`) and therefore has a second
   critical point `γ ∈ H` strictly above `κ`:
   `κ ∈ γ ∧ γ ⊆ ρ_p ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧ ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α`.
4. **`no_1extendible_intI3_with_fixed_trace_kRank`** (`⊢ False`): Under `1-ext(κ, H, p)` and
   `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), if `app (kRank κ κ) (trace p κ κ) ∈ H`
   and every `r` (`Elementary (vRank H) r`, `app r κ = κ`) fixes `app (kRank κ κ) (trace p κ κ)`,
   then `False`.
5. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleKetonenRigidityAndSecondCritCliff

variable {V : Type} [ZF V]

private theorem isVM_tr173 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem UP_emb2 {p : V → V → V → Prop}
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

private theorem UP_emb4 {p : V → V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {M N j x y z w : V} (hM : IsVModel M) (hN : IsVModel N) (ej : ElemEmb M N j)
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (hw : w ∈ M) :
    p M x y z w ↔ p N (app j x) (app j y) (app j z) (app j w) := by
  let v : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
    match k with | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more.more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, h1, rfl⟩)
    · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
    · rcases h1 with rfl | ⟨_, h2, rfl⟩
      · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
      · rcases h2 with rfl | ⟨_, h3, rfl⟩
        · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
        · rcases h3 with rfl | ⟨_, h4, _⟩
          · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
          · exact h4.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more.more) (((((), x), y), z), w) :=
    ((((InM.nil M ()).more hx).more hy).more hz).more hw
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more.more) (((((), app j x), app j y), app j z), app j w) :=
    ((((InM.nil N ()).more (ej.1.app hx)).more (ej.1.app hy)).more (ej.1.app hz)).more (ej.1.app hw)
  have h1 := hφ M hM (((((), x), y), z), w) hiM
  have h2 := hφ N hN (((((), app j x), app j y), app j z), app j w) hiN
  have hvM : ∀ k, v (((((), x), y), z), w) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz | ⟨3, _⟩ => hw
  have h3 := ej.2 φ (v (((((), x), y), z), w)) hvM
  have hfun : (fun k => app j (v (((((), x), y), z), w) k)) = v (((((), app j x), app j y), app j z), app j w) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

/-! ## Section 1: Basic `UP IsVModel` Combinators for Ketonen Predicates -/

def IsSubM (M A B : V) : Prop :=
  ∀ z, z ∈ M → z ∈ A → z ∈ B

def IsCapRelM (M A B C : V) : Prop :=
  ∀ z, z ∈ M → (z ∈ C ↔ z ∈ A ∧ z ∈ B)

def IsDiffRelM (M A B C : V) : Prop :=
  ∀ z, z ∈ M → (z ∈ C ↔ z ∈ A ∧ z ∉ B)

def IsOrdM (M x : V) : Prop :=
  (∀ y, y ∈ M → y ∈ x → ∀ z, z ∈ M → z ∈ y → z ∈ x) ∧
  (∀ y, y ∈ M → y ∈ x → ∀ z, z ∈ M → z ∈ y → ∀ w, w ∈ M → w ∈ z → w ∈ y)

def IsPowRelM (M A P : V) : Prop :=
  ∀ z, z ∈ M → (z ∈ P ↔ IsSubM M z A)

def IsFRelM173 (M a D f g : V) : Prop :=
  ∃ L, L ∈ M ∧ (∀ x, x ∈ M → (x ∈ L ↔ x ∈ a ∧ ∃ y, y ∈ M ∧ ∃ z, z ∈ M ∧
    op x y ∈ f ∧ op x z ∈ g ∧ y ∈ z)) ∧ L ∈ D

def IsLessRelM (M a f g L : V) : Prop :=
  ∀ x, x ∈ M → (x ∈ L ↔ x ∈ a ∧ ∃ y, y ∈ M ∧ ∃ z, z ∈ M ∧
    op x y ∈ f ∧ op x z ∈ g ∧ y ∈ z)

def IsUltraM_v (M a D : V) : Prop :=
  (∀ A, A ∈ M → A ∈ D → IsSubM M A a) ∧
  a ∈ D ∧
  (∀ A, A ∈ M → IsSubM M A a → ∀ B, B ∈ M → IsSubM M B a →
    ((∃ C, C ∈ M ∧ IsCapRelM M A B C ∧ C ∈ D) ↔ A ∈ D ∧ B ∈ D)) ∧
  (∀ A, A ∈ M → IsSubM M A a →
    ((∃ C, C ∈ M ∧ IsDiffRelM M a A C ∧ C ∈ D) ↔ A ∉ D))

def IsWFOnFuncsM_v (M F a D : V) : Prop :=
  ∀ s, s ∈ M → IsSubM M s F → (∃ x, x ∈ M ∧ x ∈ s) →
    ∃ f, f ∈ M ∧ f ∈ s ∧ ∀ g, g ∈ M → g ∈ s → ¬ IsFRelM173 M a D g f

def IsFRankFunM (M h F a D rf : V) : Prop :=
  IsFunM M rf F h ∧
  ∀ f, f ∈ M → f ∈ F → ∀ y, y ∈ M → op f y ∈ rf →
    ∀ b, b ∈ M → (b ∈ y ↔ ∃ g, g ∈ M ∧ g ∈ F ∧ IsFRelM173 M a D g f ∧
      ∃ z, z ∈ M ∧ op g z ∈ rf ∧ (b = z ∨ b ∈ z))

def IsKWM_v (M h a K : V) : Prop :=
  ∃ Pa, Pa ∈ M ∧ IsPowRelM M a Pa ∧
  ∃ PPa, PPa ∈ M ∧ IsPowRelM M Pa PPa ∧
  ∃ F, F ∈ M ∧ IsFuncsRel M a h F ∧
  (∀ D, D ∈ M → D ∈ K → D ∈ PPa) ∧
  (∀ D, D ∈ M → D ∈ PPa →
    (D ∈ K ↔ IsUltraM_v M a D ∧ IsWFOnFuncsM_v M F a D ∧
      (a ∈ h → ∃ rf, rf ∈ M ∧ IsFRankFunM M h F a D rf)))

/-! ### `UP IsVModel` compilations -/

theorem UP.isSubM {Γ : Ctx V} {A B : V → Γ.I → V}
    (dA : UT IsVModel Γ A) (dB : UT IsVModel Γ B) :
    UP IsVModel Γ (fun M i => IsSubM M (A M i) (B M i)) :=
  UP.all (.imp (.mem .last dA.old) (.mem .last dB.old))

theorem UP.isCapRelM {Γ : Ctx V} {A B C : V → Γ.I → V}
    (dA : UT IsVModel Γ A) (dB : UT IsVModel Γ B) (dC : UT IsVModel Γ C) :
    UP IsVModel Γ (fun M i => IsCapRelM M (A M i) (B M i) (C M i)) :=
  UP.all (.iff (.mem .last dC.old) (.and (.mem .last dA.old) (.mem .last dB.old)))

theorem UP.isDiffRelM {Γ : Ctx V} {A B C : V → Γ.I → V}
    (dA : UT IsVModel Γ A) (dB : UT IsVModel Γ B) (dC : UT IsVModel Γ C) :
    UP IsVModel Γ (fun M i => IsDiffRelM M (A M i) (B M i) (C M i)) :=
  UP.all (.iff (.mem .last dC.old) (.and (.mem .last dA.old) (.neg (.mem .last dB.old))))

theorem UP.isOrdM {Γ : Ctx V} {x : V → Γ.I → V} (dx : UT IsVModel Γ x) :
    UP IsVModel Γ (fun M i => IsOrdM M (x M i)) :=
  .and
    (UP.all (.imp (.mem .last dx.old)
      (UP.all (.imp (.mem .last UT.last.old) (.mem .last dx.old.old)))))
    (UP.all (.imp (.mem .last dx.old)
      (UP.all (.imp (.mem .last UT.last.old)
        (UP.all (.imp (.mem .last UT.last.old) (.mem .last UT.last.old.old)))))))

theorem UP.isPowRelM {Γ : Ctx V} {A P : V → Γ.I → V}
    (dA : UT IsVModel Γ A) (dP : UT IsVModel Γ P) :
    UP IsVModel Γ (fun M i => IsPowRelM M (A M i) (P M i)) :=
  UP.all (.iff (.mem .last dP.old) (UP.isSubM .last dA.old))

theorem UP.isLessRelM {Γ : Ctx V} {a f g L : V → Γ.I → V}
    (da : UT IsVModel Γ a) (df : UT IsVModel Γ f) (dg : UT IsVModel Γ g) (dL : UT IsVModel Γ L) :
    UP IsVModel Γ (fun M i => IsLessRelM M (a M i) (f M i) (g M i) (L M i)) :=
  UP.all
    (.iff (.mem .last dL.old)
      (.and (.mem .last da.old)
        (.ex (.ex (.and (UP.opMem isVM_tr173 UT.last.old.old UT.last.old df.old.old.old)
          (.and (UP.opMem isVM_tr173 UT.last.old.old .last dg.old.old.old)
            (.mem UT.last.old .last)))))))

theorem UP.isFRelM173 {Γ : Ctx V} {a D f g : V → Γ.I → V}
    (da : UT IsVModel Γ a) (dD : UT IsVModel Γ D) (df : UT IsVModel Γ f) (dg : UT IsVModel Γ g) :
    UP IsVModel Γ (fun M i => IsFRelM173 M (a M i) (D M i) (f M i) (g M i)) :=
  .ex (.and (UP.isLessRelM da.old df.old dg.old .last) (.mem .last dD.old))

theorem UP.isUltraM_v {Γ : Ctx V} {a D : V → Γ.I → V}
    (da : UT IsVModel Γ a) (dD : UT IsVModel Γ D) :
    UP IsVModel Γ (fun M i => IsUltraM_v M (a M i) (D M i)) :=
  .and (UP.all (.imp (.mem .last dD.old) (UP.isSubM .last da.old)))
    (.and (.mem da dD)
      (.and
        (UP.all (.imp (UP.isSubM .last da.old)
          (UP.all (.imp (UP.isSubM .last da.old.old)
            (.iff (.ex (.and (UP.isCapRelM UT.last.old.old UT.last.old .last) (.mem .last dD.old.old.old)))
                  (.and (.mem UT.last.old dD.old.old) (.mem .last dD.old.old)))))))
        (UP.all (.imp (UP.isSubM .last da.old)
          (.iff (.ex (.and (UP.isDiffRelM da.old.old UT.last.old .last) (.mem .last dD.old.old)))
                (.neg (.mem .last dD.old)))))))

theorem UP.isWFOnFuncsM_v {Γ : Ctx V} {F a D : V → Γ.I → V}
    (dF : UT IsVModel Γ F) (da : UT IsVModel Γ a) (dD : UT IsVModel Γ D) :
    UP IsVModel Γ (fun M i => IsWFOnFuncsM_v M (F M i) (a M i) (D M i)) :=
  UP.all
    (.imp (UP.isSubM .last dF.old)
      (.imp (.ex (.mem .last UT.last.old))
        (.ex (.and (.mem .last UT.last.old)
          (UP.all (.imp (.mem .last UT.last.old.old)
            (.neg (UP.isFRelM173 da.old.old.old dD.old.old.old .last UT.last.old))))))))

theorem UP.isFRankFunM {Γ : Ctx V} {h F a D rf : V → Γ.I → V}
    (dh : UT IsVModel Γ h) (dF : UT IsVModel Γ F) (da : UT IsVModel Γ a)
    (dD : UT IsVModel Γ D) (drf : UT IsVModel Γ rf) :
    UP IsVModel Γ (fun M i => IsFRankFunM M (h M i) (F M i) (a M i) (D M i) (rf M i)) :=
  .and (UP.isFunM drf dF dh)
    (UP.all (.imp (.mem .last dF.old)
      (UP.all (.imp (UP.opMem isVM_tr173 UT.last.old .last drf.old.old)
        (UP.all (.iff (.mem .last UT.last.old)
          (.ex (.and (.mem .last dF.old.old.old.old)
            (.and (UP.isFRelM173 da.old.old.old.old dD.old.old.old.old .last UT.last.old.old.old)
              (.ex (.and (UP.opMem isVM_tr173 UT.last.old .last drf.old.old.old.old.old)
                (.or (.eq UT.last.old.old .last) (.mem UT.last.old.old .last)))))))))))))

theorem UP.isKWM_v {Γ : Ctx V} {h a K : V → Γ.I → V}
    (dh : UT IsVModel Γ h) (da : UT IsVModel Γ a) (dK : UT IsVModel Γ K) :
    UP IsVModel Γ (fun M i => IsKWM_v M (h M i) (a M i) (K M i)) :=
  .ex (.and (UP.isPowRelM da.old .last)
    (.ex (.and (UP.isPowRelM UT.last.old .last)
      (.ex (.and (UP.isFuncsRel isVM_tr173 da.old.old.old dh.old.old.old .last)
        (.and (UP.all (.imp (.mem .last dK.old.old.old.old) (.mem .last UT.last.old.old)))
          (UP.all (.imp (.mem .last UT.last.old.old)
            (.iff (.mem .last dK.old.old.old.old)
              (.and (UP.isUltraM_v da.old.old.old.old .last)
                (.and (UP.isWFOnFuncsM_v UT.last.old da.old.old.old.old .last)
                  (.imp (.mem da.old.old.old.old dh.old.old.old.old)
                    (.ex (UP.isFRankFunM dh.old.old.old.old.old UT.last.old.old
                      da.old.old.old.old.old UT.last.old .last))))))))))))))

/-! ### Exact `iff` theorems for `Is*M` inside transitive `V`-models -/

theorem isSubM_iff {M A B : V} (hM : TransSet M) (hAM : A ∈ M) :
    IsSubM M A B ↔ A ⊆ B :=
  ⟨fun h z hz => h z (hM A hAM z hz) hz, fun h z _ hz => h z hz⟩

theorem isCapRelM_iff {M A B C : V} (hM : TransSet M) (hAM : A ∈ M) (hCM : C ∈ M) :
    IsCapRelM M A B C ↔ C = cap A B := by
  constructor
  · intro h
    refine ext fun z => ?_
    rw [mem_cap]
    exact ⟨fun hz => (h z (hM C hCM z hz)).mp hz, fun hz => (h z (hM A hAM z hz.1)).mpr hz⟩
  · rintro rfl z _
    exact mem_cap

theorem isDiffRelM_iff {M A B C : V} (hM : TransSet M) (hAM : A ∈ M) (hCM : C ∈ M) :
    IsDiffRelM M A B C ↔ C = diff A B := by
  constructor
  · intro h
    refine ext fun z => ?_
    rw [mem_diff]
    exact ⟨fun hz => (h z (hM C hCM z hz)).mp hz, fun hz => (h z (hM A hAM z hz.1)).mpr hz⟩
  · rintro rfl z _
    exact mem_diff

theorem isPowRelM_iff {M A P : V} (hM : TransSet M) (hPA : pow A ∈ M) (hPM : P ∈ M) :
    IsPowRelM M A P ↔ P = pow A := by
  constructor
  · intro h
    refine ext fun z => ?_
    rw [mem_pow]
    constructor
    · intro hz
      have hzM := hM P hPM z hz
      exact (isSubM_iff hM hzM).mp ((h z hzM).mp hz)
    · intro hz
      have hzM := hM _ hPA z (mem_pow.mpr hz)
      exact (h z hzM).mpr ((isSubM_iff hM hzM).mpr hz)
  · rintro rfl z hzM
    rw [mem_pow, isSubM_iff hM hzM]

theorem isOrdM_iff {M x : V} (hM : TransSet M) (hxM : x ∈ M) :
    IsOrdM M x ↔ Ord x := by
  constructor
  · rintro ⟨htr, hall⟩
    refine ⟨fun y hy z hz => htr y (hM x hxM y hy) hy z (hM y (hM x hxM y hy) z hz) hz,
      fun y hy z hz w hw =>
        hall y (hM x hxM y hy) hy z (hM y (hM x hxM y hy) z hz) hz
          w (hM z (hM y (hM x hxM y hy) z hz) w hw) hw⟩
  · intro ox
    exact ⟨fun y _ hy z _ hz => ox.1 y hy z hz,
      fun y _ hy z _ hz w _ hw => (ox.2 y hy) z hz w hw⟩

theorem isFunM_iff_isFun {M f A B : V} :
    IsFunM M f A B ↔ IsFun f A B := by
  rw [isFunM_iff]
  constructor
  · rintro ⟨hmem, htot⟩
    have hval : ∀ a, a ∈ A → app f a ∈ B ∧ op a (app f a) ∈ f := by
      intro a ha
      obtain ⟨b, hb, hab, huniq⟩ := htot a ha
      have hdesc : app f a = b := by
        apply desc_eq (p := fun y => op a y ∈ f) hab
        intro y hy
        obtain ⟨a', _, b', hb', heq⟩ := hmem _ hy
        obtain ⟨rfl, rfl⟩ := op_inj heq
        exact huniq y hb' hy
      rw [hdesc]; exact ⟨hb, hab⟩
    have hgr : f = graph A (app f) := by
      apply ext; intro z; rw [mem_graph (by definable)]
      constructor
      · intro hz
        obtain ⟨a, ha, b, hb, rfl⟩ := hmem z hz
        have hdesc : app f a = b := by
          obtain ⟨b₀, hb₀, hab₀, huniq₀⟩ := htot a ha
          have hbb₀ : b = b₀ := huniq₀ b hb hz
          subst hbb₀
          apply desc_eq (p := fun y => op a y ∈ f) hz
          intro y hy
          obtain ⟨a', _, b', hb', heq⟩ := hmem _ hy
          obtain ⟨rfl, rfl⟩ := op_inj heq
          exact huniq₀ y hb' hy
        exact ⟨a, ha, by rw [hdesc]⟩
      · rintro ⟨a, ha, rfl⟩
        exact (hval a ha).2
    exact ⟨hgr, fun a ha => (hval a ha).1⟩
  · intro hf
    refine ⟨fun z hz => ?_, fun a ha => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := hf.mem.mp hz
      exact ⟨a, ha, app f a, hf.app ha, rfl⟩
    · exact ⟨app f a, hf.app ha, hf.op_mem.mpr ⟨ha, rfl⟩,
        fun b' _ hab' => ((hf.op_mem.mp hab').2).symm.symm⟩

theorem isLessRelM_iff {M h a f g L : V} (hM : TransSet M) (haM : a ∈ M) (hhM : h ∈ M)
    (hLM : L ∈ M) (hf : IsFun f a h) (hg : IsFun g a h) :
    IsLessRelM M a f g L ↔ L = less a f g := by
  have hiff : ∀ x, x ∈ less a f g ↔ x ∈ a ∧ ∃ y, y ∈ M ∧ ∃ z, z ∈ M ∧
      op x y ∈ f ∧ op x z ∈ g ∧ y ∈ z := by
    intro x; rw [mem_less]
    exact ⟨fun ⟨hx, hlt⟩ => ⟨hx, app f x, hM h hhM _ (hf.app hx), app g x, hM h hhM _ (hg.app hx),
      hf.op_mem.mpr ⟨hx, rfl⟩, hg.op_mem.mpr ⟨hx, rfl⟩, hlt⟩,
      fun ⟨hx, y, _, z, _, hy, hz, hyz⟩ => ⟨hx, (hf.op_mem.mp hy).2 ▸ (hg.op_mem.mp hz).2 ▸ hyz⟩⟩
  constructor
  · intro hL
    exact ext fun x =>
      ⟨fun hxL => (hiff x).mpr ((hL x (hM L hLM x hxL)).mp hxL),
       fun hxl => (hL x (hM a haM x (mem_less.mp hxl).1)).mpr ((hiff x).mp hxl)⟩
  · rintro rfl x _
    exact hiff x

theorem isFRelM173_iff {M h a D f g : V} (hM : TransSet M) (haM : a ∈ M) (hhM : h ∈ M)
    (hPa : pow a ∈ M) (hf : IsFun f a h) (hg : IsFun g a h) :
    IsFRelM173 M a D f g ↔ fRel a D f g := by
  have hLM : less a f g ∈ M := hM _ hPa _ (mem_pow.mpr fun _ hx => (mem_less.mp hx).1)
  constructor
  · rintro ⟨L, hLin, hL, hLD⟩
    have heq := (isLessRelM_iff hM haM hhM hLin hf hg).mp hL
    unfold fRel; rw [← heq]; exact hLD
  · intro hLD
    exact ⟨less a f g, hLM, (isLessRelM_iff hM haM hhM hLM hf hg).mpr rfl, hLD⟩

theorem isUltraM_v_iff {M a D : V} (hM : TransSet M) (hPa : pow a ∈ M) (hDM : D ∈ M) :
    IsUltraM_v M a D ↔ Ultra a D := by
  have hsubM : ∀ A, A ⊆ a → A ∈ M := fun A hA => hM _ hPa _ (mem_pow.mpr hA)
  have haM : a ∈ M := hsubM a (fun _ z => z)
  constructor
  · rintro ⟨hsub, hfull, hcap, hdiff⟩
    refine ⟨fun A hA => mem_pow.mpr ((isSubM_iff hM (hM D hDM A hA)).mp (hsub A (hM D hDM A hA) hA)),
      hfull, ?_, ?_⟩
    · intro A B hA hB
      have hAM := hsubM A hA
      have hBM := hsubM B hB
      have hCM := hsubM (cap A B) (fun _ hz => hA _ (mem_cap.mp hz).1)
      have h := hcap A hAM ((isSubM_iff hM hAM).mpr hA) B hBM ((isSubM_iff hM hBM).mpr hB)
      exact ⟨fun hc => h.mp ⟨cap A B, hCM, (isCapRelM_iff hM hAM hCM).mpr rfl, hc⟩,
        fun ⟨hAD, hBD⟩ => by
          obtain ⟨C, hCin, hCeq, hCD⟩ := h.mpr ⟨hAD, hBD⟩
          rwa [(isCapRelM_iff hM hAM hCin).mp hCeq] at hCD⟩
    · intro A hA
      have hAM := hsubM A hA
      have hDM' := hsubM (diff a A) (fun _ hz => (mem_diff.mp hz).1)
      have h := hdiff A hAM ((isSubM_iff hM hAM).mpr hA)
      exact ⟨fun hd => h.mp ⟨diff a A, hDM', (isDiffRelM_iff hM haM hDM').mpr rfl, hd⟩,
        fun hnot => by
          obtain ⟨C, hCin, hCeq, hCD⟩ := h.mpr hnot
          rwa [(isDiffRelM_iff hM haM hCin).mp hCeq] at hCD⟩
  · rintro ⟨hsub, hfull, hcap, hdiff⟩
    refine ⟨fun A hAM hA => (isSubM_iff hM hAM).mpr (mem_pow.mp (hsub A hA)), hfull, ?_, ?_⟩
    · intro A hAM hAs B hBM hBs
      have hA := (isSubM_iff hM hAM).mp hAs
      have hB := (isSubM_iff hM hBM).mp hBs
      have hCM := hsubM (cap A B) (fun _ hz => hA _ (mem_cap.mp hz).1)
      exact ⟨fun ⟨C, hCin, hCeq, hCD⟩ => (hcap A B hA hB).mp ((isCapRelM_iff hM hAM hCin).mp hCeq ▸ hCD),
        fun hAB => ⟨cap A B, hCM, (isCapRelM_iff hM hAM hCM).mpr rfl, (hcap A B hA hB).mpr hAB⟩⟩
    · intro A hAM hAs
      have hA := (isSubM_iff hM hAM).mp hAs
      have hDM' := hsubM (diff a A) (fun _ hz => (mem_diff.mp hz).1)
      exact ⟨fun ⟨C, hCin, hCeq, hCD⟩ => (hdiff A hA).mp ((isDiffRelM_iff hM haM hCin).mp hCeq ▸ hCD),
        fun hnot => ⟨diff a A, hDM', (isDiffRelM_iff hM haM hDM').mpr rfl, (hdiff A hA).mpr hnot⟩⟩

theorem isWFOnFuncsM_v_iff {M h a D : V} (hM : TransSet M) (haM : a ∈ M) (hhM : h ∈ M)
    (hPa : pow a ∈ M) (hPF : pow (funcs a h) ∈ M) :
    IsWFOnFuncsM_v M (funcs a h) a D ↔ WFOn (funcs a h) (fRel a D) := by
  have hssM : ∀ s, s ⊆ funcs a h → s ∈ M := fun s hs => hM _ hPF _ (mem_pow.mpr hs)
  constructor
  · intro hw s hs hne
    obtain ⟨x₀, hx₀⟩ := exists_mem hne
    have hsM : s ∈ M := hssM s hs
    obtain ⟨f, _, hfs, hmin⟩ := hw s hsM ((isSubM_iff hM hsM).mpr hs) ⟨x₀, hM s hsM x₀ hx₀, hx₀⟩
    refine ⟨f, hfs, fun g hgs hrel => hmin g (hM s hsM g hgs) hgs ?_⟩
    exact (isFRelM173_iff hM haM hhM hPa (mem_funcs.mp (hs g hgs)) (mem_funcs.mp (hs f hfs))).mpr hrel
  · intro hw s hsM hsS ⟨x₀, _, hx₀⟩
    have hs := (isSubM_iff hM hsM).mp hsS
    obtain ⟨f, hfs, hmin⟩ := hw s hs (neEmpty_of_mem hx₀)
    refine ⟨f, hM s hsM f hfs, hfs, fun g _ hgs hrel => hmin g hgs ?_⟩
    exact (isFRelM173_iff hM haM hhM hPa (mem_funcs.mp (hs g hgs)) (mem_funcs.mp (hs f hfs))).mp hrel

theorem isFRankFunM_iff_bound {M h a D : V}
    (hM : TransSet M) (haM : a ∈ M) (hhM : h ∈ M)
    (hPa : pow a ∈ M) (hFM : funcs a h ∈ M) (hFFM : funcs (funcs a h) h ∈ M)
    (hwf : WFOn (funcs a h) (fRel a D)) :
    (∃ rf, rf ∈ M ∧ IsFRankFunM M h (funcs a h) a D rf) ↔
    (∀ f, f ∈ funcs a h → fRank h a D f ∈ h) := by
  constructor
  · rintro ⟨rf, _, hrf_fun, hrf_rec⟩
    have hrf : IsFun rf (funcs a h) h := isFunM_iff_isFun.mp hrf_fun
    have heq : ∀ f, f ∈ funcs a h → app rf f = fRank h a D f :=
      hwf.induction (fun f => app rf f = fRank h a D f) (by definable) (by
        intro f hf ih
        apply ext; intro b
        have hfM : f ∈ M := hM _ hFM f hf
        have hyM : app rf f ∈ M := hM h hhM _ (hrf.app hf)
        unfold fRank
        rw [hwf.rank_mem_iff (fRel_def a D) hf]
        constructor
        · intro hb
          obtain ⟨g, _, hgF, hgf, z, _, hgz, hbz⟩ :=
            (hrf_rec f hfM hf (app rf f) hyM (hrf.op_mem.mpr ⟨hf, rfl⟩) b (hM _ hyM b hb)).mp hb
          have hgf' := (isFRelM173_iff hM haM hhM hPa (mem_funcs.mp hgF) (mem_funcs.mp hf)).mp hgf
          have hz_eq : z = app (rank (funcs a h) (fRel a D)) g := ((hrf.op_mem.mp hgz).2).trans (ih g hgF hgf')
          exact ⟨g, hgF, hgf', hz_eq ▸ hbz⟩
        · rintro ⟨g, hgF, hgf, hbg⟩
          have hgM : g ∈ M := hM _ hFM g hgF
          have hzg_eq : app rf g = app (rank (funcs a h) (fRel a D)) g := ih g hgF hgf
          have hrgM : app rf g ∈ M := hM h hhM _ (hrf.app hgF)
          have hbM : b ∈ M := by
            rcases hbg with rfl | hb'
            · exact hzg_eq ▸ hrgM
            · exact hM _ hrgM b (hzg_eq.symm ▸ hb')
          exact (hrf_rec f hfM hf (app rf f) hyM (hrf.op_mem.mpr ⟨hf, rfl⟩) b hbM).mpr
            ⟨g, hgM, hgF,
              (isFRelM173_iff hM haM hhM hPa (mem_funcs.mp hgF) (mem_funcs.mp hf)).mpr hgf,
              app rf g, hrgM, hrf.op_mem.mpr ⟨hgF, rfl⟩,
              hzg_eq.symm ▸ hbg⟩)
    intro f hf
    rw [← heq f hf]
    exact hrf.app hf
  · intro hbd
    let rf := graph (funcs a h) (fRank h a D)
    have hrf : IsFun rf (funcs a h) h := isFun_graph (by definable) hbd
    have hrfM : rf ∈ M := hM _ hFFM rf (mem_funcs.mpr hrf)
    refine ⟨rf, hrfM, isFunM_iff_isFun.mpr hrf, ?_⟩
    intro f _ hf y _ hfy b _
    have hy_eq : y = fRank h a D f := ((hrf.op_mem.mp hfy).2).trans (app_graph (by definable) hf)
    rw [hy_eq]; unfold fRank
    rw [hwf.rank_mem_iff (fRel_def a D) hf]
    constructor
    · rintro ⟨g, hgF, hgf, hbg⟩
      have hgz : op g (fRank h a D g) ∈ rf :=
        hrf.op_mem.mpr ⟨hgF, (app_graph (by definable) hgF).symm⟩
      exact ⟨g, hM _ hFM g hgF, hgF,
        (isFRelM173_iff hM haM hhM hPa (mem_funcs.mp hgF) (mem_funcs.mp hf)).mpr hgf,
        fRank h a D g, hM h hhM _ (hbd g hgF), hgz, hbg⟩
    · rintro ⟨g, _, hgF, hgf, z, _, hgz, hbz⟩
      have hz_eq : z = app (rank (funcs a h) (fRel a D)) g := ((hrf.op_mem.mp hgz).2).trans (app_graph (by definable) hgF)
      exact ⟨g, hgF,
        (isFRelM173_iff hM haM hhM hPa (mem_funcs.mp hgF) (mem_funcs.mp hf)).mp hgf,
        hz_eq ▸ hbz⟩

theorem isKWM_v_iff {M h a K : V} (hM : TransSet M)
    (haM : a ∈ M) (hhM : h ∈ M)
    (hPa : pow a ∈ M) (hPPa : pow (pow a) ∈ M)
    (hFM : funcs a h ∈ M) (hPF : pow (funcs a h) ∈ M)
    (hFFM : funcs (funcs a h) h ∈ M)
    (hKM : K ∈ M) :
    IsKWM_v M h a K ↔ K = KW h a := by
  constructor
  · rintro ⟨Pa, hPaM, hPa_r, PPa, hPPaM, hPPa_r, F, hFM', hF_r, hsub, hiff⟩
    have h1 := (isPowRelM_iff hM hPa hPaM).mp hPa_r
    subst h1
    have h2 := (isPowRelM_iff hM hPPa hPPaM).mp hPPa_r
    subst h2
    have h3 := (isFuncsRel_iff hM hFM' (fun f hf => hM _ hFM f hf)).mp hF_r
    subst h3
    apply ext; intro D
    constructor
    · intro hDK
      have hDM := hM K hKM D hDK
      obtain ⟨huM, hwM, hbdM⟩ := (hiff D hDM (hsub D hDM hDK)).mp hDK
      have hw := (isWFOnFuncsM_v_iff hM haM hhM hPa hPF).mp hwM
      refine mem_KW.mpr ⟨(isUltraM_v_iff hM hPa hDM).mp huM, hw, fun hah => ?_⟩
      exact (isFRankFunM_iff_bound hM haM hhM hPa hFM hFFM hw).mp (hbdM hah)
    · intro hDK
      obtain ⟨hu, hw, hbd⟩ := mem_KW.mp hDK
      have hDP : D ∈ pow (pow a) := mem_pow.mpr hu.subset
      have hDM := hM _ hPPa D hDP
      refine (hiff D hDM hDP).mpr ⟨(isUltraM_v_iff hM hPa hDM).mpr hu,
        (isWFOnFuncsM_v_iff hM haM hhM hPa hPF).mpr hw, fun hah => ?_⟩
      exact (isFRankFunM_iff_bound hM haM hhM hPa hFM hFFM hw).mpr (hbd hah)
  · rintro rfl
    refine ⟨pow a, hPa, (isPowRelM_iff hM hPa hPa).mpr rfl,
      pow (pow a), hPPa, (isPowRelM_iff hM hPPa hPPa).mpr rfl,
      funcs a h, hFM, (isFuncsRel_iff hM hFM (fun f hf => hM _ hFM f hf)).mpr rfl,
      fun D _ hD => KW_sub h a D hD, fun D hDM _ => ?_⟩
    rw [mem_KW]
    constructor
    · rintro ⟨hu, hw, hbd⟩
      exact ⟨(isUltraM_v_iff hM hPa hDM).mpr hu,
        (isWFOnFuncsM_v_iff hM haM hhM hPa hPF).mpr hw,
        fun hah => (isFRankFunM_iff_bound hM haM hhM hPa hFM hFFM hw).mpr (hbd hah)⟩
    · rintro ⟨huM, hwM, hbdM⟩
      have hw := (isWFOnFuncsM_v_iff hM haM hhM hPa hPF).mp hwM
      exact ⟨(isUltraM_v_iff hM hPa hDM).mp huM, hw,
        fun hah => (isFRankFunM_iff_bound hM haM hhM hPa hFM hFFM hw).mp (hbdM hah)⟩

/-! ## Section 2: `UP IsVModel` for `KRel` and Partial `kRank` Certificates -/

def IsKValidM (M h a w Vd : V) : Prop :=
  ∀ x, x ∈ M → (x ∈ Vd ↔ x ∈ a ∧ ∃ D, D ∈ M ∧ op x D ∈ w ∧
    ∃ Kx, Kx ∈ M ∧ IsKWM_v M h x Kx ∧ D ∈ Kx)

def IsKPullM (M a w A P : V) : Prop :=
  ∀ x, x ∈ M → (x ∈ P ↔ x ∈ a ∧ ∃ Ax, Ax ∈ M ∧ IsCapRelM M A x Ax ∧
    ∃ D, D ∈ M ∧ op x D ∈ w ∧ Ax ∈ D)

def IsKSumM (M a E w D : V) : Prop :=
  (∀ A, A ∈ M → A ∈ D → IsSubM M A a) ∧
  ∀ A, A ∈ M → IsSubM M A a → (A ∈ D ↔ ∃ P, P ∈ M ∧ IsKPullM M a w A P ∧ P ∈ E)

def IsSingleOnM (M a w : V) : Prop :=
  (∀ x, x ∈ M → x ∈ a → ∃ y, y ∈ M ∧ op x y ∈ w) ∧
  (∀ x, x ∈ M → x ∈ a → ∀ y₁, y₁ ∈ M → ∀ y₂, y₂ ∈ M → op x y₁ ∈ w → op x y₂ ∈ w → y₁ = y₂)

def IsKRelM (M h a D E : V) : Prop :=
  ∃ w, w ∈ M ∧ IsSingleOnM M a w ∧
    ∃ Vd, Vd ∈ M ∧ IsKValidM M h a w Vd ∧ Vd ∈ E ∧ IsKSumM M a E w D

def IsPartialKRankM (M h a K g : V) : Prop :=
  (∀ z, z ∈ M → z ∈ g → ∃ E, E ∈ M ∧ E ∈ K ∧ ∃ β, β ∈ M ∧ IsOrdM M β ∧ z = op E β) ∧
  (∀ E, E ∈ M → ∀ β₁, β₁ ∈ M → ∀ β₂, β₂ ∈ M → op E β₁ ∈ g → op E β₂ ∈ g → β₁ = β₂) ∧
  (∀ E, E ∈ M → ∀ β, β ∈ M → op E β ∈ g →
    ∀ C, C ∈ M → C ∈ K → IsKRelM M h a C E → ∃ γ, γ ∈ M ∧ op C γ ∈ g) ∧
  (∀ E, E ∈ M → ∀ β, β ∈ M → op E β ∈ g →
    ∀ α, α ∈ M → (α ∈ β ↔ ∃ C, C ∈ M ∧ C ∈ K ∧ IsKRelM M h a C E ∧
      ∃ γ, γ ∈ M ∧ op C γ ∈ g ∧ (α = γ ∨ α ∈ γ)))

theorem UP.isKValidM {Γ : Ctx V} {h a w Vd : V → Γ.I → V}
    (dh : UT IsVModel Γ h) (da : UT IsVModel Γ a) (dw : UT IsVModel Γ w) (dVd : UT IsVModel Γ Vd) :
    UP IsVModel Γ (fun M i => IsKValidM M (h M i) (a M i) (w M i) (Vd M i)) :=
  UP.all
    (.iff (.mem .last dVd.old)
      (.and (.mem .last da.old)
        (.ex (.and (UP.opMem isVM_tr173 UT.last.old .last dw.old.old)
          (.ex (.and (UP.isKWM_v dh.old.old.old UT.last.old.old .last)
            (.mem UT.last.old .last)))))))

theorem UP.isKPullM {Γ : Ctx V} {a w A P : V → Γ.I → V}
    (da : UT IsVModel Γ a) (dw : UT IsVModel Γ w) (dA : UT IsVModel Γ A) (dP : UT IsVModel Γ P) :
    UP IsVModel Γ (fun M i => IsKPullM M (a M i) (w M i) (A M i) (P M i)) :=
  UP.all
    (.iff (.mem .last dP.old)
      (.and (.mem .last da.old)
        (.ex (.and (UP.isCapRelM dA.old.old UT.last.old .last)
          (.ex (.and (UP.opMem isVM_tr173 UT.last.old.old .last dw.old.old.old)
            (.mem UT.last.old .last)))))))

theorem UP.isKSumM {Γ : Ctx V} {a E w D : V → Γ.I → V}
    (da : UT IsVModel Γ a) (dE : UT IsVModel Γ E) (dw : UT IsVModel Γ w) (dD : UT IsVModel Γ D) :
    UP IsVModel Γ (fun M i => IsKSumM M (a M i) (E M i) (w M i) (D M i)) :=
  .and (UP.all (.imp (.mem .last dD.old) (UP.isSubM .last da.old)))
    (UP.all (.imp (UP.isSubM .last da.old)
      (.iff (.mem .last dD.old)
        (.ex (.and (UP.isKPullM da.old.old dw.old.old UT.last.old .last) (.mem .last dE.old.old))))))

theorem UP.isSingleOnM {Γ : Ctx V} {a w : V → Γ.I → V}
    (da : UT IsVModel Γ a) (dw : UT IsVModel Γ w) :
    UP IsVModel Γ (fun M i => IsSingleOnM M (a M i) (w M i)) :=
  .and
    (UP.all (.imp (.mem .last da.old)
      (.ex (UP.opMem isVM_tr173 UT.last.old .last dw.old.old))))
    (UP.all (.imp (.mem .last da.old)
      (UP.all (UP.all
        (.imp (UP.opMem isVM_tr173 UT.last.old.old UT.last.old dw.old.old.old)
          (.imp (UP.opMem isVM_tr173 UT.last.old.old .last dw.old.old.old)
            (.eq UT.last.old .last)))))))

theorem UP.isKRelM {Γ : Ctx V} {h a D E : V → Γ.I → V}
    (dh : UT IsVModel Γ h) (da : UT IsVModel Γ a) (dD : UT IsVModel Γ D) (dE : UT IsVModel Γ E) :
    UP IsVModel Γ (fun M i => IsKRelM M (h M i) (a M i) (D M i) (E M i)) :=
  .ex (.and (UP.isSingleOnM da.old .last)
    (.ex (.and (UP.isKValidM dh.old.old da.old.old UT.last.old .last)
      (.and (.mem .last dE.old.old)
        (UP.isKSumM da.old.old dE.old.old UT.last.old dD.old.old)))))

theorem UP.isPartialKRankM {Γ : Ctx V} {h a K g : V → Γ.I → V}
    (dh : UT IsVModel Γ h) (da : UT IsVModel Γ a) (dK : UT IsVModel Γ K) (dg : UT IsVModel Γ g) :
    UP IsVModel Γ (fun M i => IsPartialKRankM M (h M i) (a M i) (K M i) (g M i)) :=
  .and
    (UP.all (.imp (.mem .last dg.old)
      (.ex (.and (.mem .last dK.old.old)
        (.ex (.and (UP.isOrdM .last) (UP.isOp isVM_tr173 UT.last.old .last UT.last.old.old)))))))
    (.and
      (UP.all (UP.all (UP.all
        (.imp (UP.opMem isVM_tr173 UT.last.old.old UT.last.old dg.old.old.old)
          (.imp (UP.opMem isVM_tr173 UT.last.old.old .last dg.old.old.old)
            (.eq UT.last.old .last))))))
      (.and
        (UP.all (UP.all
          (.imp (UP.opMem isVM_tr173 UT.last.old .last dg.old.old)
            (UP.all (.imp (.mem .last dK.old.old.old)
              (.imp (UP.isKRelM dh.old.old.old da.old.old.old .last UT.last.old.old)
                (.ex (UP.opMem isVM_tr173 UT.last.old .last dg.old.old.old.old))))))))
        (UP.all (UP.all
          (.imp (UP.opMem isVM_tr173 UT.last.old .last dg.old.old)
            (UP.all (.iff (.mem .last UT.last.old)
              (.ex (.and (.mem .last dK.old.old.old.old)
                (.and (UP.isKRelM dh.old.old.old.old da.old.old.old.old .last UT.last.old.old.old)
                  (.ex (.and (UP.opMem isVM_tr173 UT.last.old .last dg.old.old.old.old.old)
                    (.or (.eq UT.last.old.old .last) (.mem UT.last.old.old .last))))))))))))))

private theorem kw_bounds_in_vRankH {H κ x : V} (cH : ClosedRank H) (hκH : κ ∈ H)
    (hx_sub : x ⊆ κ) :
    x ∈ vRank H ∧ pow x ∈ vRank H ∧ pow (pow x) ∈ vRank H ∧
    funcs x κ ∈ vRank H ∧ pow (funcs x κ) ∈ vRank H ∧
    funcs (funcs x κ) κ ∈ vRank H ∧ KW κ x ∈ vRank H := by
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  have hκM : κ ∈ vRank H := ord_mem_vRank cH.ord hκH
  have hPκM : pow κ ∈ vRank H := hcl.2.2.2.1 hκM
  have hxM : x ∈ vRank H := trans_vRank cH.ord _ hPκM x (mem_pow.mpr hx_sub)
  have hPxM : pow x ∈ vRank H := hcl.2.2.2.1 hxM
  have hPPxM : pow (pow x) ∈ vRank H := hcl.2.2.2.1 hPxM
  have hFM : funcs x κ ∈ vRank H := vRank_limit_funcs cH.ord cH.omega_mem cH.limit hxM hκM
  have hPFM : pow (funcs x κ) ∈ vRank H := hcl.2.2.2.1 hFM
  have hFFM : funcs (funcs x κ) κ ∈ vRank H := vRank_limit_funcs cH.ord cH.omega_mem cH.limit hFM hκM
  have hKWM : KW κ x ∈ vRank H := hcl.2.2.2.2 hPPxM (KW_sub κ x)
  exact ⟨hxM, hPxM, hPPxM, hFM, hPFM, hFFM, hKWM⟩

private theorem app_eq_of_single_op {M a w x y : V} (hM : TransSet M) (hwM : w ∈ M)
    (hsing : IsSingleOnM M a w) (hx : x ∈ a) (hxM : x ∈ M) (hyM : y ∈ M) (hop : op x y ∈ w) :
    app w x = y := by
  apply desc_eq (p := fun z => op x z ∈ w) hop
  intro z hz
  have hzM : z ∈ M := hM _ (hM _ (hM _ hwM _ hz) _ (mem_up.mpr (.inr rfl))) z (mem_up.mpr (.inr rfl))
  exact hsing.2 x hxM hx z hzM y hyM hz hop

private theorem op_app_of_single {M a w x : V} (hM : TransSet M) (hwM : w ∈ M)
    (hsing : IsSingleOnM M a w) (hx : x ∈ a) (hxM : x ∈ M) :
    app w x ∈ M ∧ op x (app w x) ∈ w := by
  obtain ⟨y, hyM, hyop⟩ := hsing.1 x hxM hx
  have heq := app_eq_of_single_op hM hwM hsing hx hxM hyM hyop
  exact ⟨heq.symm ▸ hyM, heq.symm ▸ hyop⟩

theorem isKRelM_iff {H κ D E : V} (cH : ClosedRank H) (hκH : κ ∈ H)
    (huE : Ultra κ E) (hDM : D ∈ vRank H) (_hEM : E ∈ vRank H) :
    IsKRelM (vRank H) κ κ D E ↔ KRel κ κ D E := by
  have oH : Ord H := cH.ord
  have oκ : Ord κ := oH.mem hκH
  have hM : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hPκM : pow κ ∈ vRank H := hcl.2.2.2.1 hκM
  constructor
  · rintro ⟨w, hwM, hsing, Vd, hVdM, hVd_r, hVdE, hsum⟩
    have hD_sub : D ⊆ pow κ := fun A hA =>
      mem_pow.mpr ((isSubM_iff hM (hM D hDM A hA)).mp (hsum.1 A (hM D hDM A hA) hA))
    have hVd_eq : Vd = kValid κ κ w := by
      apply ext; intro x; rw [mem_kValid]
      constructor
      · intro hxV
        have hxM := hM Vd hVdM x hxV
        obtain ⟨hxκ, Dw, hDwM, hop, Kx, hKxM, hKx_r, hDwK⟩ := (hVd_r x hxM).mp hxV
        have hb := kw_bounds_in_vRankH cH hκH (oκ.mem_subset hxκ)
        have hKx_eq := (isKWM_v_iff hM hb.1 hκM hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hKxM).mp hKx_r
        subst hKx_eq
        have happ : app w x = Dw := app_eq_of_single_op hM hwM hsing hxκ hxM hDwM hop
        exact ⟨hxκ, happ.symm ▸ hDwK⟩
      · rintro ⟨hxκ, hwx⟩
        have hxM := hM κ hκM x hxκ
        have hb := kw_bounds_in_vRankH cH hκH (oκ.mem_subset hxκ)
        obtain ⟨hDwM, hop⟩ := op_app_of_single hM hwM hsing hxκ hxM
        exact (hVd_r x hxM).mpr ⟨hxκ, app w x, hDwM, hop, KW κ x, hb.2.2.2.2.2.2,
          (isKWM_v_iff hM hb.1 hκM hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2).mpr rfl, hwx⟩
    have hD_eq : D = kSum κ E w := by
      apply ext; intro A; rw [mem_kSum]
      constructor
      · intro hAD
        have hAsub := mem_pow.mp (hD_sub A hAD)
        have hAM := hM _ hPκM A (mem_pow.mpr hAsub)
        obtain ⟨P, hPM, hP_r, hPE⟩ := (hsum.2 A hAM ((isSubM_iff hM hAM).mpr hAsub)).mp hAD
        have hP_eq : P = kPull κ w A := by
          apply ext; intro x; rw [mem_kPull]
          constructor
          · intro hxP
            have hxM := hM P hPM x hxP
            obtain ⟨hxκ, Ax, hAxM, hAx_r, Dw, hDwM, hop, hAxD⟩ := (hP_r x hxM).mp hxP
            have hAx_eq := (isCapRelM_iff hM hAM hAxM).mp hAx_r
            subst hAx_eq
            have happ := app_eq_of_single_op hM hwM hsing hxκ hxM hDwM hop
            exact ⟨hxκ, happ.symm ▸ hAxD⟩
          · rintro ⟨hxκ, hAxw⟩
            have hxM := hM κ hκM x hxκ
            have hAxM : cap A x ∈ vRank H := hM _ hPκM _ (mem_pow.mpr fun _ hz => hAsub _ (mem_cap.mp hz).1)
            obtain ⟨hDwM, hop⟩ := op_app_of_single hM hwM hsing hxκ hxM
            exact (hP_r x hxM).mpr ⟨hxκ, cap A x, hAxM, (isCapRelM_iff hM hAM hAxM).mpr rfl,
              app w x, hDwM, hop, hAxw⟩
        exact ⟨hAsub, hP_eq ▸ hPE⟩
      · rintro ⟨hAsub, hPE⟩
        have hAM := hM _ hPκM A (mem_pow.mpr hAsub)
        have hPM : kPull κ w A ∈ vRank H := hM _ hPκM _ (mem_pow.mpr (kPull_sub κ w A))
        refine (hsum.2 A hAM ((isSubM_iff hM hAM).mpr hAsub)).mpr ⟨kPull κ w A, hPM, ?_, hPE⟩
        intro x hxM; rw [mem_kPull]
        constructor
        · rintro ⟨hxκ, hAxw⟩
          have hAxM : cap A x ∈ vRank H := hM _ hPκM _ (mem_pow.mpr fun _ hz => hAsub _ (mem_cap.mp hz).1)
          obtain ⟨hDwM, hop⟩ := op_app_of_single hM hwM hsing hxκ hxM
          exact ⟨hxκ, cap A x, hAxM, (isCapRelM_iff hM hAM hAxM).mpr rfl, app w x, hDwM, hop, hAxw⟩
        · rintro ⟨hxκ, Ax, hAxM, hAx_r, Dw, hDwM, hop, hAxD⟩
          have hAx_eq := (isCapRelM_iff hM hAM hAxM).mp hAx_r
          subst hAx_eq
          exact ⟨hxκ, (app_eq_of_single_op hM hwM hsing hxκ hxM hDwM hop).symm ▸ hAxD⟩
    exact ⟨w, hVd_eq ▸ hVdE, hD_eq⟩
  · rintro ⟨w, hvwE, rfl⟩
    let w' := graph κ (fun x => ifSet (x ∈ kValid κ κ w) (app w x) ∅)
    have hw'_fun : IsFun w' κ (vRank H) := by
      refine isFun_graph (by definable) fun x hx => ?_
      by_cases hxV : x ∈ kValid κ κ w
      · rw [ifSet_pos hxV]
        have hb := kw_bounds_in_vRankH cH hκH (oκ.mem_subset hx)
        exact hM _ hb.2.2.2.2.2.2 _ (mem_kValid.mp hxV).2
      · rw [ifSet_neg hxV]
        exact ord_mem_vRank oH (oH.mem_trans cH.omega_mem empty_mem_omega)
    have hw'_vκ : IsFun w' κ (pow (pow κ)) := by
      refine isFun_graph (by definable) fun x hx => ?_
      by_cases hxV : x ∈ kValid κ κ w
      · rw [ifSet_pos hxV]
        refine mem_pow.mpr fun A hA => ?_
        have hsub : A ⊆ x := (ultra_of_mem_KW (mem_kValid.mp hxV).2).sub_of_mem hA
        exact mem_pow.mpr fun z hz => oκ.1 x hx z (hsub z hz)
      · rw [ifSet_neg hxV]
        exact mem_pow.mpr fun _ h => (not_mem_empty _ h).elim
    have hw'M : w' ∈ vRank H :=
      hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hκM (hcl.2.2.2.1 hPκM)) w' (mem_funcs.mpr hw'_vκ)
    have hw'_app_eq : ∀ x, x ∈ kValid κ κ w → app w' x = app w x := by
      intro x hxV
      rw [app_graph (by definable) (mem_kValid.mp hxV).1, ifSet_pos hxV]
    have hvalid_eq : kValid κ κ w' = kValid κ κ w := by
      apply ext; intro x; rw [mem_kValid, mem_kValid]
      constructor
      · rintro ⟨hxκ, hwx'⟩
        rw [app_graph (by definable) hxκ] at hwx'
        by_cases hxV : x ∈ kValid κ κ w
        · exact mem_kValid.mp hxV
        · rw [ifSet_neg hxV] at hwx'
          exact (not_mem_empty x (ultra_of_mem_KW hwx').full).elim
      · intro hxV
        exact ⟨hxV.1, (hw'_app_eq x (mem_kValid.mpr hxV)).symm ▸ hxV.2⟩
    have hVdM : kValid κ κ w' ∈ vRank H := hM _ hPκM _ (mem_pow.mpr (kValid_sub κ κ w'))
    refine ⟨w', hw'M,
      ⟨fun x _ hx => ⟨app w' x, hw'_fun.app hx, hw'_fun.op_mem.mpr ⟨hx, rfl⟩⟩,
       fun x _ hx y₁ _ y₂ _ h1 h2 => (hw'_fun.op_mem.mp h1).2.trans (hw'_fun.op_mem.mp h2).2.symm⟩,
      kValid κ κ w', hVdM, ?_, hvalid_eq.symm ▸ hvwE, ?_, ?_⟩
    · intro x _; rw [mem_kValid]
      constructor
      · rintro ⟨hxκ, hwx'⟩
        have hb := kw_bounds_in_vRankH cH hκH (oκ.mem_subset hxκ)
        exact ⟨hxκ, app w' x, hM _ hb.2.2.2.2.2.2 _ hwx', hw'_fun.op_mem.mpr ⟨hxκ, rfl⟩,
          KW κ x, hb.2.2.2.2.2.2,
          (isKWM_v_iff hM hb.1 hκM hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2).mpr rfl, hwx'⟩
      · rintro ⟨hxκ, Dw, _, hop, Kx, hKxM, hKx_r, hDwK⟩
        have hb := kw_bounds_in_vRankH cH hκH (oκ.mem_subset hxκ)
        have hKx_eq := (isKWM_v_iff hM hb.1 hκM hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hKxM).mp hKx_r
        subst hKx_eq
        exact ⟨hxκ, (hw'_fun.op_mem.mp hop).2 ▸ hDwK⟩
    · intro A hAM hAD
      exact (isSubM_iff hM hAM).mpr (mem_kSum.mp hAD).1
    · intro A hAM hAs
      have hAsub := (isSubM_iff hM hAM).mp hAs
      rw [mem_kSum]
      have hagree : kPull κ w' A ∈ E ↔ kPull κ w A ∈ E := by
        refine huE.iff_of_agree hvwE (kPull_sub κ w' A) (kPull_sub κ w A) ?_
        intro x hxV
        rw [mem_kPull, mem_kPull, hw'_app_eq x hxV]
      constructor
      · intro ⟨_, hPE⟩
        have hPM : kPull κ w' A ∈ vRank H := hM _ hPκM _ (mem_pow.mpr (kPull_sub κ w' A))
        refine ⟨kPull κ w' A, hPM, ?_, hagree.mpr hPE⟩
        intro x _; rw [mem_kPull]
        constructor
        · rintro ⟨hxκ, hAx⟩
          have hAxM : cap A x ∈ vRank H := hM _ hPκM _ (mem_pow.mpr fun _ hz => hAsub _ (mem_cap.mp hz).1)
          exact ⟨hxκ, cap A x, hAxM, (isCapRelM_iff hM hAM hAxM).mpr rfl,
            app w' x, hw'_fun.app hxκ, hw'_fun.op_mem.mpr ⟨hxκ, rfl⟩, hAx⟩
        · rintro ⟨hxκ, Ax, hAxM, hAx_r, Dw, _, hop, hAxD⟩
          have hAx_eq := (isCapRelM_iff hM hAM hAxM).mp hAx_r
          subst hAx_eq
          exact ⟨hxκ, (hw'_fun.op_mem.mp hop).2 ▸ hAxD⟩
      · rintro ⟨P, hPM, hP_r, hPE⟩
        have hP_eq : P = kPull κ w' A := by
          apply ext; intro x; rw [mem_kPull]
          constructor
          · intro hxP
            obtain ⟨hxκ, Ax, hAxM, hAx_r, Dw, _, hop, hAxD⟩ := (hP_r x (hM P hPM x hxP)).mp hxP
            have hAx_eq := (isCapRelM_iff hM hAM hAxM).mp hAx_r
            subst hAx_eq
            exact ⟨hxκ, (hw'_fun.op_mem.mp hop).2 ▸ hAxD⟩
          · rintro ⟨hxκ, hAx⟩
            have hAxM : cap A x ∈ vRank H := hM _ hPκM _ (mem_pow.mpr fun _ hz => hAsub _ (mem_cap.mp hz).1)
            exact (hP_r x (hM κ hκM x hxκ)).mpr ⟨hxκ, cap A x, hAxM, (isCapRelM_iff hM hAM hAxM).mpr rfl,
              app w' x, hw'_fun.app hxκ, hw'_fun.op_mem.mpr ⟨hxκ, rfl⟩, hAx⟩
        exact ⟨hAsub, hagree.mp (hP_eq ▸ hPE)⟩

/-! ## Section 3: Theorem 1 — `elementary_moveLaws_of_fix_kappa` -/

/-- **Theorem 1 (`elementary_moveLaws_of_fix_kappa`)**:
    For any `r` with `Elementary (vRank H) r`, `app r κ = κ`, `cκ : ClosedRank κ`,
    `cH : ClosedRank H`, `hκH : κ ∈ H`, and `D ∈ KW κ κ`, we have
    `MoveLaws r κ D ∧ app r D ∈ KW κ κ`. -/
theorem elementary_moveLaws_of_fix_kappa {κ H r D : V}
    (cκ : ClosedRank κ) (cH : ClosedRank H) (hκH : κ ∈ H)
    (er : Elementary (vRank H) r) (hfixκ : app r κ = κ)
    (hD : D ∈ KW κ κ) :
    MoveLaws r κ D ∧ app r D ∈ KW κ κ := by
  have oκ : Ord κ := cκ.ord
  have oH : Ord H := cH.ord
  have hM : TransSet (vRank H) := trans_vRank oH
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hPκM : pow κ ∈ vRank H := hcl.2.2.2.1 hκM
  have hPPκM : pow (pow κ) ∈ vRank H := hcl.2.2.2.1 hPκM
  have hFκM : funcs κ κ ∈ vRank H := vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM
  have hPFκM : pow (funcs κ κ) ∈ vRank H := hcl.2.2.2.1 hFκM
  have hFFκM : funcs (funcs κ κ) κ ∈ vRank H := vRank_limit_funcs oH cH.omega_mem cH.limit hFκM hκM
  have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 hPPκM (KW_sub κ κ)
  have hDM : D ∈ vRank H := hM _ hKWκM D hD
  have hsubM : ∀ A, A ⊆ κ → A ∈ vRank H := fun A hA => hM _ hPκM A (mem_pow.mpr hA)
  have hcap_pres : ∀ A B, A ⊆ κ → B ⊆ κ → app r (cap A B) = cap (app r A) (app r B) := by
    intro A B hA hB
    have hAM := hsubM A hA
    have hBM := hsubM B hB
    have hCM := hsubM (cap A B) (fun _ hz => hA _ (mem_cap.mp hz).1)
    have h := (UP.emb3 (UP.isCapRelM UT.last.old.old UT.last.old .last)
      hMH hMH er.toElemEmb hAM hBM hCM).mp ((isCapRelM_iff hM hAM hCM).mpr rfl)
    exact (isCapRelM_iff hM (er.1.app hAM) (er.1.app hCM)).mp h
  have hdiff_pres : ∀ a A, a ⊆ κ → A ⊆ a → app r (diff a A) = diff (app r a) (app r A) := by
    intro a A ha hA
    have haM := hsubM a ha
    have hAM := hsubM A (fun _ hz => ha _ (hA _ hz))
    have hDM' := hsubM (diff a A) (fun _ hz => ha _ (mem_diff.mp hz).1)
    have h := (UP.emb3 (UP.isDiffRelM UT.last.old.old UT.last.old .last)
      hMH hMH er.toElemEmb haM hAM hDM').mp ((isDiffRelM_iff hM haM hDM').mpr rfl)
    exact (isDiffRelM_iff hM (er.1.app haM) (er.1.app hDM')).mp h
  have hsub_pres : ∀ A B, A ⊆ κ → B ⊆ κ → (A ⊆ B ↔ app r A ⊆ app r B) := by
    intro A B hA hB
    have hAM := hsubM A hA
    have hBM := hsubM B hB
    have h := UP_emb2 (UP.isSubM UT.last.old .last) hMH hMH er.toElemEmb hAM hBM
    rwa [isSubM_iff hM hAM, isSubM_iff hM (er.1.app hAM)] at h
  have hfun_pres : ∀ x f, x ∈ κ → IsFun f x κ → IsFun (app r f) (app r x) κ := by
    intro x f hx hf
    have hxM : x ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hκH hx)
    have hfM : f ∈ vRank H :=
      hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hxM hκM) f (mem_funcs.mpr hf)
    have h := (UP.emb3 (UP.isFunM UT.last.old.old UT.last.old .last)
      hMH hMH er.toElemEmb hfM hxM hκM).mp (isFunM_iff_isFun.mpr hf)
    rw [hfixκ] at h
    exact isFunM_iff_isFun.mp h
  have hless_pres : ∀ x f g, x ∈ κ → IsFun f x κ → IsFun g x κ →
      app r (less x f g) = less (app r x) (app r f) (app r g) := by
    intro x f g hx hf hg
    have hxM : x ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hκH hx)
    have hFxM : funcs x κ ∈ vRank H := vRank_limit_funcs oH cH.omega_mem cH.limit hxM hκM
    have hfM : f ∈ vRank H := hM _ hFxM f (mem_funcs.mpr hf)
    have hgM : g ∈ vRank H := hM _ hFxM g (mem_funcs.mpr hg)
    have hLM : less x f g ∈ vRank H :=
      hsubM (less x f g) (fun _ hz => oκ.1 x hx _ (mem_less.mp hz).1)
    have h := (UP_emb4 (UP.isLessRelM UT.last.old.old.old UT.last.old.old UT.last.old .last)
      hMH hMH er.toElemEmb hxM hfM hgM hLM).mp
      ((isLessRelM_iff hM hxM hκM hLM hf hg).mpr rfl)
    have hrf := hfun_pres x f hx hf
    have hrg := hfun_pres x g hx hg
    exact (isLessRelM_iff hM (er.1.app hxM) hκM (er.1.app hLM) hrf hrg).mp h
  have hlaws : MoveLaws r κ D := by
    refine ⟨hfixκ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact ((er.vRank_props cH).1 x (oH.mem_trans hκH hx)).2
    · intro A hA x hx
      exact UP_emb2 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) hMH hMH er.toElemEmb
        (ord_mem_vRank oH (oH.mem_trans hκH hx)) (hsubM A hA)
    · intro A hA
      have h := (hsub_pres A κ hA (fun _ z => z)).mp hA
      rwa [hfixκ] at h
    · intro x hx
      have hxk : x ⊆ κ := oκ.mem_subset hx
      refine ⟨hfixκ.symm ▸ oκ, ?_, ?_, ?_, ?_⟩
      · intro A B hA hB
        exact hcap_pres A B (fun _ z => hxk _ (hA _ z)) (fun _ z => hxk _ (hB _ z))
      · intro A hA
        exact hdiff_pres x A hxk hA
      · intro f hf
        have h := hfun_pres x f hx hf
        rwa [hfixκ]
      · intro f g hf hg
        exact hless_pres x f g hx hf hg
    · intro A hA x hx
      exact hcap_pres A x hA (oκ.mem_subset hx)
    · intro A hA
      exact UP_emb2 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) hMH hMH er.toElemEmb
        (hsubM A hA) hDM
  have hrD_kw : app r D ∈ KW κ κ := by
    have hKW_r := (UP.emb3 (UP.isKWM_v UT.last.old.old UT.last.old .last)
      hMH hMH er.toElemEmb hκM hκM hKWκM).mp
      ((isKWM_v_iff hM hκM hκM hPκM hPPκM hFκM hPFκM hFFκM hKWκM).mpr rfl)
    rw [hfixκ] at hKW_r
    have hKW_eq := (isKWM_v_iff hM hκM hκM hPκM hPPκM hFκM hPFκM hFFκM (er.1.app hKWκM)).mp hKW_r
    have hm := (UP_emb2 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) hMH hMH er.toElemEmb hDM hKWκM).mp hD
    rwa [hKW_eq] at hm
  exact ⟨hlaws, hrD_kw⟩

/-! ## Section 4: `κ ⊆ app (kRank κ κ) (trace p κ κ)` in Pure `ZF` -/

theorem prin_mem_KW_diag {κ α : V} (oκ : Ord κ) (hα : α ∈ κ) :
    prin κ α ∈ KW κ κ :=
  mem_KW_of_measure (prin_ultra hα) (fun f => app f α) (by definable)
    (fun f hf => oκ.mem ((mem_funcs.mp hf).app hα))
    (fun f _ g _ hlt => (mem_less.mp (mem_prin.mp hlt).2).2)
    (fun _ => oκ)
    (fun h => (mem_not_self κ h).elim)

theorem kRel_prin_of_lt {κ α β : V} (oκ : Ord κ) (hα : α ∈ κ) (hβ : β ∈ α) :
    KRel κ κ (prin κ β) (prin κ α) := by
  let w : V := graph κ (fun x => prin x β)
  have hw_app : ∀ x, x ∈ κ → app w x = prin x β := fun _ hx => app_graph (by definable) hx
  have hv : kValid κ κ w ∈ prin κ α := by
    refine mem_prin.mpr ⟨kValid_sub _ _ _, ?_⟩
    rw [mem_kValid, hw_app α hα]
    exact ⟨hα, prin_mem_KW oκ hα hβ⟩
  refine ⟨w, hv, ?_⟩
  apply (prin_ultra (oκ.mem_trans hα hβ)).ext_iff (kSum_ultra oκ (prin_ultra hα) hv)
  intro A hA
  rw [mem_kSum, mem_prin, mem_prin, mem_kPull, hw_app α hα, mem_prin, mem_cap]
  constructor
  · rintro ⟨_, hβA⟩
    exact ⟨hA, kPull_sub _ _ _, hα, fun _ hz => (mem_cap.mp hz).2, hβA, hβ⟩
  · rintro ⟨_, _, _, _, hβA, _⟩
    exact ⟨hA, hβA⟩

theorem kRel_prin_trace {κ H p α : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hα : α ∈ κ) :
    KRel κ κ (prin κ α) (trace p κ κ) := by
  obtain ⟨hpκ, hκH, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  have hsα : succ α ∈ κ := cκ.limit α hα
  have hfix_sα : app p (succ α) = succ α := cp.2.2 (succ α) hsα
  have hu : Ultra κ (trace p κ κ) := ultra_of_mem_KW (oneExtendible_trace_mem_KW oκ oH ep cp hκH)
  let w : V := graph κ (fun x => prin x α)
  have hw_app : ∀ x, x ∈ κ → app w x = prin x α := fun _ hx => app_graph (by definable) hx
  have htail_mem : diff κ (succ α) ∈ trace p κ κ := by
    refine mem_trace.mpr ⟨fun _ hz => (mem_diff.mp hz).1, ?_⟩
    have hdiff_eq : app p (diff κ (succ α)) = diff (app p κ) (app p (succ α)) :=
      (oneExtendible_traceLaws oκ oH ep cp).2.2.1 (succ α) (oκ.mem_subset hsα)
    rw [hdiff_eq, hfix_sα]
    have hκ_lt_pκ : κ ∈ app p κ := by
      have o_pκ : Ord (app p κ) := (oneExtendible_traceLaws oκ oH ep cp).1
      have hsub : κ ⊆ app p κ := fun β hβ => by
        rw [← cp.2.2 β hβ]
        have h1 := UP_emb2 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last)
          (Or.inr ⟨κ, cκ, rfl⟩) (Or.inr ⟨H, (OneExtendible.props oκ oH ep cp).2.2.2.2, rfl⟩) ep
          (ord_mem_vRank oκ.succ (mem_succ.mpr (.inl hβ)))
          (ord_mem_vRank oκ.succ (self_mem_succ κ))
        exact h1.mp hβ
      exact ((oκ.subset_iff o_pκ).mp hsub).resolve_right (Ne.symm cp.2.1)
    exact mem_diff.mpr ⟨hκ_lt_pκ, fun h => mem_not_self _ (oκ.1 (succ α) hsα κ h)⟩
  have hv : kValid κ κ w ∈ trace p κ κ := by
    refine hu.mono htail_mem ?_ (kValid_sub _ _ _)
    intro x hx
    obtain ⟨hxκ, hnot⟩ := mem_diff.mp hx
    have hαx : α ∈ x := by
      rcases (oκ.mem hα).trichotomy (oκ.mem hxκ) with hlt | heq | hgt
      · exact hlt
      · exact (hnot (mem_succ.mpr (.inr heq.symm))).elim
      · exact (hnot (mem_succ.mpr (.inl hgt))).elim
    rw [mem_kValid, hw_app x hxκ]
    exact ⟨hxκ, prin_mem_KW oκ hxκ hαx⟩
  refine ⟨w, hv, ?_⟩
  apply (prin_ultra hα).ext_iff (kSum_ultra oκ hu hv)
  intro A hA
  have he : kPull κ w A ∈ trace p κ κ ↔ α ∈ A := by
    by_cases hαA : α ∈ A
    · constructor
      · intro _; exact hαA
      · intro _
        refine hu.mono htail_mem ?_ (kPull_sub _ _ _)
        intro x hx
        obtain ⟨hxκ, hnot⟩ := mem_diff.mp hx
        have hαx : α ∈ x := by
          rcases (oκ.mem hα).trichotomy (oκ.mem hxκ) with hlt | heq | hgt
          · exact hlt
          · exact (hnot (mem_succ.mpr (.inr heq.symm))).elim
          · exact (hnot (mem_succ.mpr (.inl hgt))).elim
        rw [mem_kPull, hw_app x hxκ]
        exact ⟨hxκ, mem_prin.mpr ⟨fun _ hz => (mem_cap.mp hz).2, mem_cap.mpr ⟨hαA, hαx⟩⟩⟩
    · constructor
      · intro hp
        have hdisj : cap (kPull κ w A) (diff κ (succ α)) = ∅ := by
          apply ext; intro x; simp only [mem_cap, mem_kPull, mem_diff, not_mem_empty, iff_false]
          rintro ⟨⟨hxκ, hpx⟩, _⟩
          rw [hw_app x hxκ] at hpx
          exact hαA (mem_cap.mp (mem_prin.mp hpx).2).1
        have hm := hu.cap_mem hp htail_mem
        rw [hdisj] at hm
        exact (empty_not_mem_ultra hu hm).elim
      · intro h; exact (hαA h).elim
  rw [mem_kSum, mem_prin, he]

theorem oneExtendible_kappa_sub_kRank_trace {κ H p : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    κ ⊆ app (kRank κ κ) (trace p κ κ) := by
  obtain ⟨_, hκH, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  have hu_kw : trace p κ κ ∈ KW κ κ := oneExtendible_trace_mem_KW oκ oH ep cp hκH
  have hprin_sub : ∀ α, α ∈ κ → α ⊆ app (kRank κ κ) (prin κ α) :=
    oκ.induction (fun α => α ⊆ app (kRank κ κ) (prin κ α)) (by definable) (by
      intro α hα ih β hβα
      have hβκ := oκ.mem_trans hα hβα
      have hlt : app (kRank κ κ) (prin κ β) ∈ app (kRank κ κ) (prin κ α) :=
        kRank_lt hwf (prin_mem_KW_diag oκ hβκ) (prin_mem_KW_diag oκ hα) (kRel_prin_of_lt oκ hα hβα)
      have ho := hwf.rankOrd (KRel_def κ κ) (prin_mem_KW_diag oκ hα)
      have oβ : Ord β := oκ.mem hβκ
      have o_rb : Ord (app (kRank κ κ) (prin κ β)) := hwf.rankOrd (KRel_def κ κ) (prin_mem_KW_diag oκ hβκ)
      rcases (oβ.subset_iff o_rb).mp (ih β hβα) with h | heq
      · exact ho.1 _ hlt β h
      · rw [heq]; exact hlt)
  intro α hα
  have hPα_kw : prin κ α ∈ KW κ κ := prin_mem_KW_diag oκ hα
  have hlt := kRank_lt hwf hPα_kw hu_kw (kRel_prin_trace oκ oH ep cp hα)
  have ho_u := hwf.rankOrd (KRel_def κ κ) hu_kw
  have oα : Ord α := oκ.mem hα
  have o_rα : Ord (app (kRank κ κ) (prin κ α)) := hwf.rankOrd (KRel_def κ κ) hPα_kw
  rcases (oα.subset_iff o_rα).mp (hprin_sub α hα) with h | heq
  · exact ho_u.1 _ hlt α h
  · rw [heq]; exact hlt

/-! ## Section 5: Theorems 2, 3, and 4 -/

/-- **Theorem 2 (`oneExtendible_intI3_forces_strict_ketonen_ascent`)**:
    Unconditional pure-`ZF` theorem killing Escape Door B of Gen-172. -/
theorem oneExtendible_intI3_forces_strict_ketonen_ascent {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      trace p κ κ ∈ KW κ κ ∧
      app (app p t₀) (trace p κ κ) ∈ KW κ κ ∧
      KRel κ κ (trace p κ κ) (app (app p t₀) (trace p κ κ)) ∧
      app (kRank κ κ) (trace p κ κ) ∈ app (kRank κ κ) (app (app p t₀) (trace p κ κ)) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hshift, _⟩ :=
    oneExtendible_intI3_forces_trace_shift_and_twin_ultrafilter oκ oH ep cp hq cqc hcκ
  have er₀ : Elementary (vRank H) (app p t₀) := oneExtendible_push_elementary oκ oH ep cp et₀
  have hu_kw : trace p κ κ ∈ KW κ κ := oneExtendible_trace_mem_KW oκ oH ep cp hκH
  obtain ⟨hlaws, hru_kw⟩ := elementary_moveLaws_of_fix_kappa cκ cH hκH er₀ hfixκ hu_kw
  have hKRel : KRel κ κ (trace p κ κ) (app (app p t₀) (trace p κ κ)) :=
    moved_KRel oκ hlaws hu_kw hru_kw hshift
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  have hrk_lt : app (kRank κ κ) (trace p κ κ) ∈ app (kRank κ κ) (app (app p t₀) (trace p κ κ)) :=
    kRank_lt hwf hu_kw hru_kw hKRel
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hu_kw, hru_kw, hKRel, hrk_lt⟩

/-- **Theorem 3 (`oneExtendible_intI3_forces_second_crit_above_kappa`)**:
    Under `1-ext(κ, H, p) + IsIntElem (vRank κ) q` and `ρ_p := app (kRank κ κ) (trace p κ κ) ∈ H`,
    `r₀ := app p t₀` strictly moves `ρ_p` and has a second critical point `γ ∈ (κ, ρ_p] ∩ H`. -/
theorem oneExtendible_intI3_forces_second_crit_above_kappa {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hρH : app (kRank κ κ) (trace p κ κ) ∈ H) :
    let ρ := app (kRank κ κ) (trace p κ κ)
    ∃ t₀ γ,
      Elementary (vRank κ) t₀ ∧
      app (app p t₀) κ = κ ∧
      ρ ∈ app (app p t₀) ρ ∧
      κ ∈ γ ∧ γ ⊆ ρ ∧ γ ∈ H ∧
      γ ∈ app (app p t₀) γ ∧
      ∀ α, κ ∈ α → α ∈ γ → app (app p t₀) α = α := by
  intro ρ
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, _, et₀, _, _, hfixκ, hu_kw, hru_kw, _, hrk_lt⟩ :=
    oneExtendible_intI3_forces_strict_ketonen_ascent oκ oH ep cp hq cqc hcκ
  have er₀ : Elementary (vRank H) (app p t₀) := oneExtendible_push_elementary oκ oH ep cp et₀
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  have oρ : Ord ρ := oH.mem hρH
  have hρ_comm : app (app p t₀) ρ = app (kRank κ κ) (app (app p t₀) (trace p κ κ)) := by
    let Kρ := sep (KW κ κ) (fun E => app (kRank κ κ) E ∈ succ ρ)
    let gρ := graph Kρ (app (kRank κ κ))
    have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
    have hM : TransSet (vRank H) := trans_vRank oH
    have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
    have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
    have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hκM)) (KW_sub κ κ)
    have hKρM : Kρ ∈ vRank H := hcl.2.2.2.2 hKWκM (fun _ hz => ((mem_sep (by definable)).mp hz).1)
    have hgρ_fun : IsFun gρ Kρ (succ ρ) :=
      isFun_graph (by definable) (fun E hE => ((mem_sep (by definable)).mp hE).2)
    have hsρM : succ ρ ∈ vRank H := ord_mem_vRank oH (cH.limit ρ hρH)
    have hgρM : gρ ∈ vRank H :=
      hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKρM hsρM) gρ (mem_funcs.mpr hgρ_fun)
    have hρM : ρ ∈ vRank H := ord_mem_vRank oH hρH
    have hDM : trace p κ κ ∈ vRank H := hM _ hKWκM _ hu_kw
    have hcert_src : IsPartialKRankM (vRank H) κ κ (KW κ κ) gρ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro z _ hz
        obtain ⟨E, hEK, rfl⟩ := (mem_graph (by definable)).mp hz
        have hEkw := ((mem_sep (by definable)).mp hEK).1
        have hβ_ord : Ord (app (kRank κ κ) E) := hwf.rankOrd (KRel_def κ κ) hEkw
        have hβM : app (kRank κ κ) E ∈ vRank H := hM _ hsρM _ ((mem_sep (by definable)).mp hEK).2
        exact ⟨E, hM _ hKWκM E hEkw, hEkw, app (kRank κ κ) E, hβM,
          (isOrdM_iff hM hβM).mpr hβ_ord, rfl⟩
      · intro E _ β₁ _ β₂ _ h1 h2
        exact (hgρ_fun.op_mem.mp h1).2.trans (hgρ_fun.op_mem.mp h2).2.symm
      · intro E _ β _ hEβ C _ hCK hCE
        have hE_mem : E ∈ Kρ := (hgρ_fun.op_mem.mp hEβ).1
        have hE_lt : app (kRank κ κ) E ∈ succ ρ := ((mem_sep (by definable)).mp hE_mem).2
        have hEkw := ((mem_sep (by definable)).mp hE_mem).1
        have hCE' : KRel κ κ C E :=
          (isKRelM_iff cH hκH (ultra_of_mem_KW hEkw) (hM _ hKWκM C hCK) (hM _ hKWκM E hEkw)).mp hCE
        have hlt := kRank_lt hwf hCK hEkw hCE'
        have hC_mem : C ∈ Kρ := (mem_sep (by definable)).mpr ⟨hCK, oρ.succ.1 _ hE_lt _ hlt⟩
        exact ⟨app (kRank κ κ) C, hM _ hsρM _ ((mem_sep (by definable)).mp hC_mem).2,
          hgρ_fun.op_mem.mpr ⟨hC_mem, (app_graph (by definable) hC_mem).symm⟩⟩
      · intro E _ β _ hEβ α _
        have hE_mem : E ∈ Kρ := (hgρ_fun.op_mem.mp hEβ).1
        have hEkw := ((mem_sep (by definable)).mp hE_mem).1
        have hE_lt : app (kRank κ κ) E ∈ succ ρ := ((mem_sep (by definable)).mp hE_mem).2
        have hβ_eq : β = app (kRank κ κ) E := ((hgρ_fun.op_mem.mp hEβ).2).trans (app_graph (by definable) hE_mem)
        rw [hβ_eq]; unfold kRank
        rw [hwf.rank_mem_iff (KRel_def κ κ) hEkw]
        constructor
        · rintro ⟨C, hCK, hCE, hαC⟩
          have hlt := kRank_lt hwf hCK hEkw hCE
          have hC_mem : C ∈ Kρ := (mem_sep (by definable)).mpr ⟨hCK, oρ.succ.1 _ hE_lt _ hlt⟩
          exact ⟨C, hM _ hKWκM C hCK, hCK,
            (isKRelM_iff cH hκH (ultra_of_mem_KW hEkw) (hM _ hKWκM C hCK) (hM _ hKWκM E hEkw)).mpr hCE,
            app (kRank κ κ) C, hM _ hsρM _ ((mem_sep (by definable)).mp hC_mem).2,
            hgρ_fun.op_mem.mpr ⟨hC_mem, (app_graph (by definable) hC_mem).symm⟩, hαC⟩
        · rintro ⟨C, _, hCK, hCE, γ, _, hCγ, hαγ⟩
          have hC_mem := (hgρ_fun.op_mem.mp hCγ).1
          have hγ_eq : γ = app (kRank κ κ) C := ((hgρ_fun.op_mem.mp hCγ).2).trans (app_graph (by definable) hC_mem)
          exact ⟨C, hCK, (isKRelM_iff cH hκH (ultra_of_mem_KW hEkw) (hM _ hKWκM C hCK) (hM _ hKWκM E hEkw)).mp hCE, hγ_eq ▸ hαγ⟩
    have hcert_img : IsPartialKRankM (vRank H) κ κ (KW κ κ) (app (app p t₀) gρ) := by
      have h := (UP_emb4 (UP.isPartialKRankM UT.last.old.old.old UT.last.old.old UT.last.old .last)
        hMH hMH er₀.toElemEmb hκM hκM hKWκM hgρM).mp hcert_src
      have hKW_fix : app (app p t₀) (KW κ κ) = KW κ κ := by
        have h1 := (UP.emb3 (UP.isKWM_v UT.last.old.old UT.last.old .last)
          hMH hMH er₀.toElemEmb hκM hκM hKWκM).mp
          ((isKWM_v_iff hM hκM hκM (hcl.2.2.2.1 hκM) (hcl.2.2.2.1 (hcl.2.2.2.1 hκM))
            (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM)
            (hcl.2.2.2.1 (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM))
            (vRank_limit_funcs oH cH.omega_mem cH.limit (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM) hκM)
            hKWκM).mpr rfl)
        rw [hfixκ] at h1
        exact (isKWM_v_iff hM hκM hκM (hcl.2.2.2.1 hκM) (hcl.2.2.2.1 (hcl.2.2.2.1 hκM))
          (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM)
          (hcl.2.2.2.1 (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM))
          (vRank_limit_funcs oH cH.omega_mem cH.limit (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM) hκM)
          (er₀.1.app hKWκM)).mp h1
      rwa [hfixκ, hKW_fix] at h
    have huniq : ∀ E, E ∈ KW κ κ → ∀ β, op E β ∈ app (app p t₀) gρ → β = app (kRank κ κ) E :=
      hwf.induction (fun E => ∀ β, op E β ∈ app (app p t₀) gρ → β = app (kRank κ κ) E) (by definable) (by
        intro E hEK ih β hEβ
        have hg'M := er₀.1.app hgρM
        have hEM := hM _ hKWκM E hEK
        have hβM : β ∈ vRank H := by
          obtain ⟨_, _, _, β', hβ'M, _, heq⟩ := hcert_img.1 _ (hM _ hg'M _ hEβ) hEβ
          exact (op_inj heq).2 ▸ hβ'M
        apply ext; intro α
        unfold kRank
        rw [hwf.rank_mem_iff (KRel_def κ κ) hEK]
        constructor
        · intro hα
          have hαM := hM _ hβM α hα
          obtain ⟨C, hCM, hCK, hCE, γ, _, hCγ, hαγ⟩ := (hcert_img.2.2.2 E hEM β hβM hEβ α hαM).mp hα
          have hCE' := (isKRelM_iff cH hκH (ultra_of_mem_KW hEK) hCM hEM).mp hCE
          have hγ_eq := ih C hCK hCE' γ hCγ
          exact ⟨C, hCK, hCE', hγ_eq ▸ hαγ⟩
        · rintro ⟨C, hCK, hCE, hαC⟩
          have hCM := hM _ hKWκM C hCK
          have hCE' := (isKRelM_iff cH hκH (ultra_of_mem_KW hEK) hCM hEM).mpr hCE
          obtain ⟨γ, hγM, hCγ⟩ := hcert_img.2.2.1 E hEM β hβM hEβ C hCM hCK hCE'
          have hγ_eq := ih C hCK hCE γ hCγ
          have hαM : α ∈ vRank H := by
            rcases hαC with rfl | hα'
            · exact hγ_eq ▸ hγM
            · exact hM _ hγM α (hγ_eq.symm ▸ hα')
          exact (hcert_img.2.2.2 E hEM β hβM hEβ α hαM).mpr ⟨C, hCM, hCK, hCE', γ, hγM, hCγ, hγ_eq.symm ▸ hαC⟩)
    have hD_in_Kρ : trace p κ κ ∈ Kρ :=
      (mem_sep (by definable : D₁ (fun E => app (kRank κ κ) E ∈ succ ρ))).mpr ⟨hu_kw, self_mem_succ ρ⟩
    have hop_src : op (trace p κ κ) ρ ∈ gρ :=
      hgρ_fun.op_mem.mpr ⟨hD_in_Kρ, (app_graph (f := fun E => app (kRank κ κ) E) (by definable) hD_in_Kρ).symm⟩
    have hop_img : op (app (app p t₀) (trace p κ κ)) (app (app p t₀) ρ) ∈ app (app p t₀) gρ :=
      (UP.emb3 (p := fun _ a b c => op a b ∈ c)
        (UP.opMem isVM_tr173 UT.last.old.old UT.last.old .last)
        hMH hMH er₀.toElemEmb hDM hρM hgρM).mp hop_src
    exact huniq _ hru_kw _ hop_img
  have hρ_lt : ρ ∈ app (app p t₀) ρ := hρ_comm.symm ▸ hrk_lt
  have hκ_sub_ρ : κ ⊆ ρ := oneExtendible_kappa_sub_kRank_trace oκ oH ep cp
  have hκ_lt_ρ : κ ∈ ρ := by
    rcases (oκ.subset_iff oρ).mp hκ_sub_ρ with hlt | heq
    · exact hlt
    · rw [← heq, hfixκ] at hρ_lt
      exact (mem_not_self κ hρ_lt).elim
  let S := sep (succ ρ) (fun α => κ ∈ α ∧ app (app p t₀) α ≠ α)
  have dS : D₁ (fun α => κ ∈ α ∧ app (app p t₀) α ≠ α) := by definable
  have hρ_mem_S : ρ ∈ S := (mem_sep dS).mpr ⟨self_mem_succ ρ, hκ_lt_ρ, fun h => by
    rw [h] at hρ_lt
    exact mem_not_self ρ hρ_lt⟩
  obtain ⟨γ, hγ_mem, hγ_min⟩ := oρ.succ.minimal (fun _ h => ((mem_sep dS).mp h).1) (neEmpty_of_mem hρ_mem_S)
  obtain ⟨hγ_le, hκ_lt_γ, hγ_ne⟩ := (mem_sep dS).mp hγ_mem
  have hγ_sub_ρ : γ ⊆ ρ := fun z hz => by
    rcases mem_succ.mp hγ_le with hlt | rfl
    · exact oρ.1 γ hlt z hz
    · exact hz
  have hγH : γ ∈ H := by
    rcases mem_succ.mp hγ_le with hlt | rfl
    · exact oH.1 ρ hρH γ hlt
    · exact hρH
  have hγ_lt : γ ∈ app (app p t₀) γ := by
    rcases ((er₀.vRank_props cH).1 γ hγH).2 with heq | hlt
    · exact (hγ_ne heq.symm).elim
    · exact hlt
  have hγ_first : ∀ α, κ ∈ α → α ∈ γ → app (app p t₀) α = α := by
    intro α hκα hαγ
    apply Classical.byContradiction; intro hne
    have hα_S : α ∈ S := (mem_sep dS).mpr ⟨oρ.succ.1 γ hγ_le α hαγ, hκα, hne⟩
    exact mem_not_self α (hγ_min α hα_S α hαγ)
  exact ⟨t₀, γ, et₀, hfixκ, hρ_lt, hκ_lt_γ, hγ_sub_ρ, hγH, hγ_lt, hγ_first⟩

/-- **Theorem 4 (`no_1extendible_intI3_with_fixed_trace_kRank`)**:
    Pure-`ZF` refutation (`⊢ False`): under `1-ext(κ, H, p)` and `IsIntElem (vRank κ) q`
    (`CriticalAt q c`, `c ∈ κ`), if `app (kRank κ κ) (trace p κ κ) ∈ H` and every
    `r` (`Elementary (vRank H) r`, `app r κ = κ`) fixes `app (kRank κ κ) (trace p κ κ)`,
    then `False`. -/
theorem no_1extendible_intI3_with_fixed_trace_kRank {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hρH : app (kRank κ κ) (trace p κ κ) ∈ H)
    (hfixed : ∀ r, Elementary (vRank H) r → app r κ = κ →
      app r (app (kRank κ κ) (trace p κ κ)) = app (kRank κ κ) (trace p κ κ)) :
    False := by
  obtain ⟨t₀, _, et₀, hfixκ, hρ_lt, _⟩ :=
    oneExtendible_intI3_forces_second_crit_above_kappa oκ oH ep cp hq cqc hcκ hρH
  have er₀ : Elementary (vRank H) (app p t₀) := oneExtendible_push_elementary oκ oH ep cp et₀
  rw [hfixed (app p t₀) er₀ hfixκ] at hρ_lt
  exact mem_not_self _ hρ_lt

/-! ## Section 6: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.elementary_moveLaws_of_fix_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H r D : V, ClosedRank κ → ClosedRank H → κ ∈ H →
      Elementary (vRank H) r → app r κ = κ → D ∈ KW κ κ →
      MoveLaws r κ D ∧ app r D ∈ KW κ κ :=
  letI := m.modelsZF.interface
  fun _ _ _ _ cκ cH hκH er hfixκ hD =>
    Bk.elementary_moveLaws_of_fix_kappa cκ cH hκH er hfixκ hD

theorem ModelsZFAxioms.oneExtendible_intI3_forces_strict_ketonen_ascent
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        trace p κ κ ∈ KW κ κ ∧
        app (app p t₀) (trace p κ κ) ∈ KW κ κ ∧
        KRel κ κ (trace p κ κ) (app (app p t₀) (trace p κ κ)) ∧
        app (kRank κ κ) (trace p κ κ) ∈ app (kRank κ κ) (app (app p t₀) (trace p κ κ)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_strict_ketonen_ascent oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_forces_second_crit_above_kappa
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      app (kRank κ κ) (trace p κ κ) ∈ H →
      let ρ := app (kRank κ κ) (trace p κ κ)
      ∃ t₀ γ,
        Elementary (vRank κ) t₀ ∧
        app (app p t₀) κ = κ ∧
        ρ ∈ app (app p t₀) ρ ∧
        κ ∈ γ ∧ γ ⊆ ρ ∧ γ ∈ H ∧
        γ ∈ app (app p t₀) γ ∧
        ∀ α, κ ∈ α → α ∈ γ → app (app p t₀) α = α :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ hρH =>
    Bk.oneExtendible_intI3_forces_second_crit_above_kappa oκ oH ep cp hq cqc hcκ hρH

theorem ModelsZFAxioms.no_1extendible_intI3_with_fixed_trace_kRank
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      app (kRank κ κ) (trace p κ κ) ∈ H →
      (∀ r, Elementary (vRank H) r → app r κ = κ →
        app r (app (kRank κ κ) (trace p κ κ)) = app (kRank κ κ) (trace p κ κ)) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ hρH hfixed =>
    Bk.no_1extendible_intI3_with_fixed_trace_kRank oκ oH ep cp hq cqc hcκ hρH hfixed

end OneExtendibleKetonenRigidityAndSecondCritCliff
end
end Bk
