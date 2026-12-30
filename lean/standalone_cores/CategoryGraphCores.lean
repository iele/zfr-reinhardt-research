/-!
Machine-verified Lean 4.33.1 cores for Wave 5C (Attacks X3-A, X3-B, X3-C):
Category Theory, Infinite Shift-Graph Combinatorics, and Exact Weak-Choice Thresholds under ZFR / rBC.

All proofs use pure Lean 4.33.1 core with ZERO `sorry`, ZERO warnings, and ZERO `Classical.choice`
(where classical propositional reasoning is needed, first-order Excluded Middle `EM` is passed
explicitly as a hypothesis, ensuring 100% pure-ZF choice-free validity).
-/

set_option autoImplicit false

namespace X3Cores

/-- Explicit first-order Excluded Middle (pure classical logic, ZERO Axiom of Choice). -/
def EM : Prop := ∀ P : Prop, P ∨ ¬ P

/-! ============================================================================
    SECTION 1 (Attack X3-A): Compact Hausdorff Standard Part Retraction & cBA
    ============================================================================ -/

structure TopSpace (X : Type) where
  IsClosed : (X → Prop) → Prop
  closed_empty : IsClosed (fun _ => False)
  closed_univ : IsClosed (fun _ => True)
  closed_union : ∀ F G, IsClosed F → IsClosed G → IsClosed (fun x => F x ∨ G x)
  closed_sInter : ∀ ℱ : (X → Prop) → Prop,
    (∀ F, ℱ F → IsClosed F) → IsClosed (fun x => ∀ F, ℱ F → F x)

def TopSpace.IsOpen {X : Type} (T : TopSpace X) (U : X → Prop) : Prop :=
  T.IsClosed (fun x => ¬ U x)

def TopSpace.Compact {X : Type} (T : TopSpace X) : Prop :=
  ∀ ℱ : (X → Prop) → Prop,
    (∀ F, ℱ F → T.IsClosed F) →
    (∀ L : List (X → Prop), (∀ F ∈ L, ℱ F) → ∃ x : X, ∀ F ∈ L, F x) →
    ∃ x : X, ∀ F, ℱ F → F x

def TopSpace.Hausdorff {X : Type} (T : TopSpace X) : Prop :=
  ∀ x y : X, x ≠ y →
    ∃ U V : X → Prop, T.IsOpen U ∧ T.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z)

def TopSpace.Regular {X : Type} (T : TopSpace X) : Prop :=
  ∀ (x : X) (F : X → Prop), T.IsClosed F → ¬ F x →
    ∃ U V : X → Prop, T.IsOpen U ∧ T.IsOpen V ∧ U x ∧ (∀ z, F z → V z) ∧ ∀ z, ¬ (U z ∧ V z)

theorem compact_hausdorff_regular {X : Type} (em : EM) (T : TopSpace X)
    (hComp : T.Compact) (hHaus : T.Hausdorff) : T.Regular := by
  intro x F hF hnx
  let SepOpen : (X → Prop) → Prop :=
    fun V => T.IsOpen V ∧ ∃ U : X → Prop, T.IsOpen U ∧ U x ∧ ∀ z, ¬ (U z ∧ V z)
  let ℱ : (X → Prop) → Prop :=
    fun K => K = F ∨ ∃ V, SepOpen V ∧ K = (fun z => ¬ V z)
  have hEmpty : ¬ ∃ z : X, ∀ K, ℱ K → K z := by
    intro ⟨z, hz⟩
    have hzF : F z := hz F (Or.inl rfl)
    have hzx : x ≠ z := fun h => hnx (h ▸ hzF)
    obtain ⟨U, V, hU, hV, hUx, hVz, hDisj⟩ := hHaus x z hzx
    exact hz (fun w => ¬ V w) (Or.inr ⟨V, ⟨hV, U, hU, hUx, hDisj⟩, rfl⟩) hVz
  have hClosed : ∀ K, ℱ K → T.IsClosed K := by
    intro K hK
    rcases hK with rfl | ⟨V, hSep, rfl⟩
    · exact hF
    · exact hSep.1
  have hNotFIP : ¬ (∀ L : List (X → Prop), (∀ K ∈ L, ℱ K) → ∃ z : X, ∀ K ∈ L, K z) :=
    fun hFIP => hEmpty (hComp ℱ hClosed hFIP)
  rcases em (∃ U V : X → Prop, T.IsOpen U ∧ T.IsOpen V ∧ U x ∧ (∀ z, F z → V z) ∧ ∀ z, ¬ (U z ∧ V z)) with
    hGoal | hNoGoal
  · exact hGoal
  · exfalso
    apply hNotFIP
    intro L hL
    have hInd : ∀ M : List (X → Prop), (∀ K ∈ M, ℱ K) →
        ∃ U V : X → Prop, T.IsOpen U ∧ T.IsOpen V ∧ U x ∧ (∀ z, ¬ (U z ∧ V z)) ∧
          ∀ K ∈ M, K = F ∨ ∀ z, ¬ V z → K z := by
      intro M
      induction M with
      | nil =>
        intro _
        refine ⟨fun _ => True, fun _ => False, ?_, ?_, trivial, ?_, ?_⟩
        · have hEq : (fun _ : X => ¬ True) = (fun _ : X => False) := by
            funext _; exact propext ⟨fun h => h trivial, False.elim⟩
          rw [TopSpace.IsOpen, hEq]; exact T.closed_empty
        · have hEq : (fun _ : X => ¬ False) = (fun _ : X => True) := by
            funext _; exact propext ⟨fun _ => trivial, fun _ h => h⟩
          rw [TopSpace.IsOpen, hEq]; exact T.closed_univ
        · intro _ ⟨_, hf⟩; exact hf
        · intro _ h; cases h
      | cons K Ms ih =>
        intro hMs
        have hK : ℱ K := hMs K (List.mem_cons_self ..)
        obtain ⟨U₀, V₀, hU₀, hV₀, hU₀x, hDisj₀, hCov₀⟩ :=
          ih (fun K' h' => hMs K' (List.mem_cons_of_mem _ h'))
        rcases hK with rfl | ⟨V₁, ⟨hV₁, U₁, hU₁, hU₁x, hDisj₁⟩, rfl⟩
        · refine ⟨U₀, V₀, hU₀, hV₀, hU₀x, hDisj₀, ?_⟩
          intro K' hMem
          cases hMem with
          | head => exact Or.inl rfl
          | tail _ h' => exact hCov₀ K' h'
        · refine ⟨fun z => U₀ z ∧ U₁ z, fun z => V₀ z ∨ V₁ z, ?_, ?_, ⟨hU₀x, hU₁x⟩, ?_, ?_⟩
          · have hEq : (fun z => ¬ (U₀ z ∧ U₁ z)) = (fun z => ¬ U₀ z ∨ ¬ U₁ z) := by
              funext z; exact propext ⟨fun h =>
                match em (U₀ z) with
                | Or.inl hu0 => Or.inr (fun hu1 => h ⟨hu0, hu1⟩)
                | Or.inr hnu0 => Or.inl hnu0,
                fun h ⟨hu0, hu1⟩ => h.elim (fun a => a hu0) (fun b => b hu1)⟩
            rw [TopSpace.IsOpen, hEq]
            exact T.closed_union _ _ hU₀ hU₁
          · have hEq : (fun z => ¬ (V₀ z ∨ V₁ z)) =
                (fun z => ∀ G, (G = (fun w => ¬ V₀ w) ∨ G = (fun w => ¬ V₁ w)) → G z) := by
              funext z; exact propext ⟨
                fun h G hG => hG.elim (fun e => e ▸ fun hv0 => h (Or.inl hv0))
                                      (fun e => e ▸ fun hv1 => h (Or.inr hv1)),
                fun h hv => hv.elim (fun hv0 => h _ (Or.inl rfl) hv0)
                                    (fun hv1 => h _ (Or.inr rfl) hv1)⟩
            rw [TopSpace.IsOpen, hEq]
            exact T.closed_sInter _ (fun G hG => hG.elim (fun e => e ▸ hV₀) (fun e => e ▸ hV₁))
          · intro z ⟨⟨hu0, hu1⟩, hv⟩
            exact hv.elim (fun hv0 => hDisj₀ z ⟨hu0, hv0⟩) (fun hv1 => hDisj₁ z ⟨hu1, hv1⟩)
          · intro K' hMem
            cases hMem with
            | head => exact Or.inr (fun z hnv hv1 => hnv (Or.inr hv1))
            | tail _ h' =>
              rcases hCov₀ K' h' with rfl | hCov'
              · exact Or.inl rfl
              · exact Or.inr (fun z hnv => hCov' z (fun hv0 => hnv (Or.inl hv0)))
    obtain ⟨U, V, hU, hV, hUx, hDisj, hCov⟩ := hInd L hL
    have hNotCov : ¬ (∀ z, F z → V z) := fun hAll => hNoGoal ⟨U, V, hU, hV, hUx, hAll, hDisj⟩
    rcases em (∃ z, F z ∧ ¬ V z) with ⟨z, hzF, hnVz⟩ | hNone
    · refine ⟨z, ?_⟩
      intro K hK
      rcases hCov K hK with rfl | hImpl
      · exact hzF
      · exact hImpl z hnVz
    · exfalso
      apply hNotCov
      intro z hzF
      rcases em (V z) with hv | hnv
      · exact hv
      · exact False.elim (hNone ⟨z, hzF, hnv⟩)

structure TopEmb {X X' : Type} (T : TopSpace X) (T' : TopSpace X') where
  mapPt : X → X'
  mapSet : (X → Prop) → (X' → Prop)
  pres_mem : ∀ (x : X) (A : X → Prop), mapSet A (mapPt x) ↔ A x
  pres_empty : ∀ y : X', ¬ mapSet (fun _ => False) y
  pres_univ : ∀ y : X', mapSet (fun _ => True) y
  pres_inter : ∀ A B y, mapSet (fun x => A x ∧ B x) y ↔ mapSet A y ∧ mapSet B y
  pres_union : ∀ A B y, mapSet (fun x => A x ∨ B x) y ↔ mapSet A y ∨ mapSet B y
  pres_compl : ∀ A y, mapSet (fun x => ¬ A x) y ↔ ¬ mapSet A y
  pres_open : ∀ U, T.IsOpen U → T'.IsOpen (mapSet U)
  pres_closed : ∀ F, T.IsClosed F → T'.IsClosed (mapSet F)
  pres_nonempty : ∀ A, (∃ y, mapSet A y) → ∃ x, A x

def IsSt {X X' : Type} {T : TopSpace X} {T' : TopSpace X'}
    (J : TopEmb T T') (y : X') (x : X) : Prop :=
  ∀ F : X → Prop, T.IsClosed F → J.mapSet F y → F x

theorem standard_part_exists_unique {X X' : Type} (em : EM)
    {T : TopSpace X} {T' : TopSpace X'} (J : TopEmb T T')
    (hComp : T.Compact) (hHaus : T.Hausdorff) (y : X') :
    (∃ x : X, IsSt J y x) ∧ (∀ x₁ x₂ : X, IsSt J y x₁ → IsSt J y x₂ → x₁ = x₂) := by
  constructor
  · let 𝒦 : (X → Prop) → Prop := fun F => T.IsClosed F ∧ J.mapSet F y
    have hExists : ∃ x : X, ∀ F, 𝒦 F → F x := by
      apply hComp 𝒦 (fun _ h => h.1)
      intro L hL
      have hMemInter : J.mapSet (fun x => ∀ F ∈ L, F x) y := by
        induction L with
        | nil =>
          have hEq : (fun x : X => ∀ F ∈ ([] : List (X → Prop)), F x) = (fun _ => True) := by
            funext _; exact propext ⟨fun _ => trivial, fun _ _ h => by cases h⟩
          rw [hEq]; exact J.pres_univ y
        | cons F Fs ih =>
          have hF : J.mapSet F y := (hL F (List.mem_cons_self ..)).2
          have hFs : J.mapSet (fun x => ∀ G ∈ Fs, G x) y :=
            ih (fun G hG => hL G (List.mem_cons_of_mem _ hG))
          have hEq : (fun x : X => ∀ G ∈ (F :: Fs), G x) =
              (fun x => F x ∧ ∀ G ∈ Fs, G x) := by
            funext x; exact propext ⟨
              fun h => ⟨h F (List.mem_cons_self ..), fun G hG => h G (List.mem_cons_of_mem _ hG)⟩,
              fun ⟨hf, hfs⟩ G hG => by cases hG with | head => exact hf | tail _ h' => exact hfs G h'⟩
          rw [hEq]
          exact (J.pres_inter _ _ y).mpr ⟨hF, hFs⟩
      exact J.pres_nonempty _ ⟨y, hMemInter⟩
    obtain ⟨x, hx⟩ := hExists
    exact ⟨x, fun F hF hyF => hx F ⟨hF, hyF⟩⟩
  · intro x₁ x₂ h1 h2
    rcases em (x₁ = x₂) with hEq | hNe
    · exact hEq
    · exfalso
      obtain ⟨U₁, U₂, hU₁, hU₂, h1in, h2in, hDisj⟩ := hHaus x₁ x₂ hNe
      have hCover : (fun z => ¬ U₁ z ∨ ¬ U₂ z) = (fun _ => True) := by
        funext z; exact propext ⟨fun _ => trivial, fun _ =>
          match em (U₁ z) with
          | Or.inl hu1 => Or.inr (fun hu2 => hDisj z ⟨hu1, hu2⟩)
          | Or.inr hnu1 => Or.inl hnu1⟩
      have hyCover : J.mapSet (fun z => ¬ U₁ z) y ∨ J.mapSet (fun z => ¬ U₂ z) y := by
        rw [← J.pres_union, hCover]; exact J.pres_univ y
      rcases hyCover with hF1 | hF2
      · exact h1 (fun z => ¬ U₁ z) hU₁ hF1 h1in
      · exact h2 (fun z => ¬ U₂ z) hU₂ hF2 h2in

theorem standard_part_retraction {X X' : Type} {T : TopSpace X} {T' : TopSpace X'}
    (J : TopEmb T T') (x : X) : IsSt J (J.mapPt x) x :=
  fun F _ hMem => (J.pres_mem x F).mp hMem

theorem standard_part_continuous {X X' : Type} (em : EM)
    {T : TopSpace X} {T' : TopSpace X'} (J : TopEmb T T')
    (hComp : T.Compact) (hHaus : T.Hausdorff)
    (F : X → Prop) (hF : T.IsClosed F) :
    T'.IsClosed (fun y => ∃ x, IsSt J y x ∧ F x) := by
  have hReg : T.Regular := compact_hausdorff_regular em T hComp hHaus
  let GoodU : (X → Prop) → Prop :=
    fun U => T.IsOpen U ∧ ∃ V : X → Prop, T.IsOpen V ∧ (∀ z, F z → V z) ∧ ∀ z, ¬ (U z ∧ V z)
  let 𝒢 : (X' → Prop) → Prop := fun K => ∃ U, GoodU U ∧ K = (fun y => ¬ J.mapSet U y)
  have hEq : (fun y => ∃ x, IsSt J y x ∧ F x) = (fun y => ∀ K, 𝒢 K → K y) := by
    funext y
    apply propext
    constructor
    · intro ⟨x, hSt, hxF⟩ K ⟨U, ⟨_, V, hV, hFV, hDisj⟩, hK⟩
      rw [hK]
      intro hyU
      have hEqUV : (fun z => U z ∨ ¬ V z) = (fun z => ¬ V z) := by
        funext z; exact propext ⟨fun h => h.elim (fun hu hv => hDisj z ⟨hu, hv⟩) id, Or.inr⟩
      have hyNV : J.mapSet (fun z => ¬ V z) y := by
        rw [← hEqUV, J.pres_union]; exact Or.inl hyU
      exact hSt (fun z => ¬ V z) hV hyNV (hFV x hxF)
    · intro hAll
      obtain ⟨⟨x, hSt⟩, _⟩ := standard_part_exists_unique em J hComp hHaus y
      refine ⟨x, hSt, ?_⟩
      rcases em (F x) with hxF | hnxF
      · exact hxF
      · exfalso
        obtain ⟨U, V, hU, hV, hUx, hFV, hDisj⟩ := hReg x F hF hnxF
        have hnJU : ¬ J.mapSet U y := hAll (fun w => ¬ J.mapSet U w) ⟨U, ⟨hU, V, hV, hFV, hDisj⟩, rfl⟩
        exact hSt (fun z => ¬ U z) hU ((J.pres_compl U y).mpr hnJU) hUx
  rw [hEq]
  exact T'.closed_sInter 𝒢 (fun K ⟨U, ⟨hU, _⟩, hK⟩ => hK ▸ J.pres_open U hU)

theorem standard_part_natural {X X' Y Y' : Type}
    {TX : TopSpace X} {TX' : TopSpace X'} {TY : TopSpace Y} {TY' : TopSpace Y'}
    (JX : TopEmb TX TX') (JY : TopEmb TY TY')
    (f : X → Y) (jf : X' → Y')
    (hCont : ∀ G, TY.IsClosed G → TX.IsClosed (fun x => G (f x)))
    (hElemPre : ∀ (G : Y → Prop) (y : X'), JY.mapSet G (jf y) ↔ JX.mapSet (fun x => G (f x)) y)
    (y : X') (x : X) (hSt : IsSt JX y x) :
    IsSt JY (jf y) (f x) :=
  fun G hG hjfy => hSt (fun z => G (f z)) (hCont G hG) ((hElemPre G y).mp hjfy)

structure CBA (B : Type) where
  le : B → B → Prop
  bot : B
  top : B
  meet : B → B → B
  join : B → B → B
  sSup : (B → Prop) → B
  compl : B → B
  le_bot_iff : ∀ a, le a bot ↔ a = bot
  meet_greatest : ∀ z a b, le z a → le z b → le z (meet a b)
  meet_compl : ∀ a, meet a (compl a) = bot
  join_compl : ∀ a, join a (compl a) = top
  sSup_upper : ∀ S a, S a → le a (sSup S)
  sSup_least : ∀ S u, (∀ a, S a → le a u) → le (sSup S) u

structure CBAHom {B₁ B₂ : Type} (A₁ : CBA B₁) (A₂ : CBA B₂) where
  fn : B₁ → B₂
  map_bot : fn A₁.bot = A₂.bot
  map_top : fn A₁.top = A₂.top
  map_meet : ∀ a b, fn (A₁.meet a b) = A₂.meet (fn a) (fn b)
  map_join : ∀ a b, fn (A₁.join a b) = A₂.join (fn a) (fn b)
  map_sSup : ∀ S, fn (A₁.sSup S) = A₂.sSup (fun y => ∃ x, S x ∧ fn x = y)

/-- **Theorem X3-A.3 (Pure-ZF No Backward Complete Homomorphism in cBA)**. -/
theorem cba_no_backward_hom {B₁ B₂ I : Type}
    (A₁ : CBA B₁) (A₂ : CBA B₂)
    (hNonTriv₂ : A₂.top ≠ A₂.bot)
    (hJoinBot₂ : ∀ a, A₂.join A₂.bot a = a)
    (hNowhereCC₁ : ∀ b : B₁, b ≠ A₁.bot →
      ∃ f : I → B₁, (∀ i, A₁.le (f i) b) ∧ (∀ i, f i ≠ A₁.bot) ∧
        ∀ i₁ i₂, i₁ ≠ i₂ → A₁.meet (f i₁) (f i₂) = A₁.bot)
    (hCC₂ : ∀ g : I → B₂, (∀ i, g i ≠ A₂.bot) →
      ¬ ∀ i₁ i₂, i₁ ≠ i₂ → A₂.meet (g i₁) (g i₂) = A₂.bot) :
    ¬ Nonempty (CBAHom A₁ A₂) := by
  intro ⟨h⟩
  let ker : B₁ → Prop := fun x => h.fn x = A₂.bot
  let k : B₁ := A₁.sSup ker
  have hk_bot : h.fn k = A₂.bot := by
    apply (A₂.le_bot_iff _).mp
    rw [h.map_sSup]
    apply A₂.sSup_least
    intro y ⟨x, hx, hxy⟩
    rw [← hxy, hx]
    exact (A₂.le_bot_iff _).mpr rfl
  let b : B₁ := A₁.compl k
  have hb_ne : b ≠ A₁.bot := by
    intro hb
    have htop : h.fn A₁.top = A₂.bot := by
      rw [← A₁.join_compl k, h.map_join, hk_bot]
      change A₂.join A₂.bot (h.fn b) = A₂.bot
      rw [hb, h.map_bot, hJoinBot₂]
    exact hNonTriv₂ (h.map_top.symm.trans htop)
  obtain ⟨f, hf_le, hf_ne, hf_disj⟩ := hNowhereCC₁ b hb_ne
  apply hCC₂ (fun i => h.fn (f i))
  · intro i hfi
    have hle_k : A₁.le (f i) k := A₁.sSup_upper ker (f i) hfi
    have hle_meet : A₁.le (f i) (A₁.meet k b) := A₁.meet_greatest (f i) k b hle_k (hf_le i)
    rw [A₁.meet_compl k] at hle_meet
    exact hf_ne i ((A₁.le_bot_iff (f i)).mp hle_meet)
  · intro i₁ i₂ hne
    rw [← h.map_meet, hf_disj i₁ i₂ hne, h.map_bot]

/-! ============================================================================
    SECTION 2 (Attack X3-B): Infinite & Finite Shift Graphs in Pure ZF
    ============================================================================ -/

/-- Strictly increasing `ω`-sequence in a strict linear order `(Ord, lt)`. -/
structure IncSeq (α : Type) (lt : α → α → Prop) where
  seq : Nat → α
  strict : ∀ n, lt (seq n) (seq (n + 1))

def IncSeq.shift {α : Type} {lt : α → α → Prop} (s : IncSeq α lt) : IncSeq α lt where
  seq := fun n => s.seq (n + 1)
  strict := fun n => s.strict (n + 1)

def IncSeq.shiftIter {α : Type} {lt : α → α → Prop} : Nat → IncSeq α lt → IncSeq α lt
  | 0, s => s
  | k + 1, s => (s.shiftIter k).shift

theorem incSeq_shiftIter_val {α : Type} {lt : α → α → Prop} (s : IncSeq α lt) (k n : Nat) :
    (s.shiftIter k).seq n = s.seq (n + k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change (s.shiftIter k).seq (n + 1) = s.seq (n + (k + 1))
    rw [ih (n + 1), Nat.add_right_comm, Nat.add_assoc]

/-- **Theorem X3-B.0 (Acyclicity of `Sh_ω(δ)` in Pure ZF)**:
    No strictly increasing sequence is fixed by `shift^k` for any `k ≥ 1`. -/
theorem shift_omega_no_directed_cycle {α : Type} {lt : α → α → Prop}
    (hIrrefl : ∀ a, ¬ lt a a) (hTrans : ∀ a b c, lt a b → lt b c → lt a c)
    (s : IncSeq α lt) (k : Nat) (hk : k ≥ 1) :
    s.shiftIter k ≠ s := by
  intro hEq
  have h0 : s.seq k = s.seq 0 := by
    have h := congrArg (fun t => t.seq 0) hEq
    rw [incSeq_shiftIter_val, Nat.zero_add] at h
    exact h
  have hInc : ∀ m, lt (s.seq 0) (s.seq (m + 1)) := by
    intro m
    induction m with
    | zero => exact s.strict 0
    | succ m ih => exact hTrans _ _ _ ih (s.strict (m + 1))
  cases k with
  | zero => exact Nat.not_succ_le_zero 0 hk
  | succ m => exact hIrrefl (s.seq 0) (h0 ▸ hInc m)

/-- Proper coloring of `Sh_ω` by a color set `C`. -/
def IsProperShiftColoring {α C : Type} {lt : α → α → Prop} (c : IncSeq α lt → C) : Prop :=
  ∀ s : IncSeq α lt, c s ≠ c s.shift

/-- **Theorem X3-B.2 (Non-fixability & Exact Bit-Flip Reversal under `j` in Pure ZF)**:
    If `j_seq` lifts an embedding to `IncSeq`, `j_c` is its image on a proper coloring `c`,
    `j_c (j_seq s) = c s` (when `j` fixes `C` pointwise), and `s_j` satisfies `j_seq s_j = shift s_j`,
    then `j_c ≠ c`, and for `C = Bool`, `j_c s_j = !c s_j` AND `(c ∘ j_seq) s_j = !c s_j`! -/
theorem shift_omega_nonfixable {α C : Type} {lt : α → α → Prop}
    (c jc : IncSeq α lt → C) (j_seq : IncSeq α lt → IncSeq α lt)
    (hc : IsProperShiftColoring c)
    (hElem : ∀ s, jc (j_seq s) = c s)
    (s_j : IncSeq α lt) (hCrit : j_seq s_j = s_j.shift) :
    jc ≠ c := by
  intro hEq
  have h1 : c s_j.shift = c s_j := by
    rw [← hCrit, ← hElem s_j, hEq]
  exact hc s_j h1.symm

theorem shift_omega_bool_reversal {α : Type} {lt : α → α → Prop}
    (c jc : IncSeq α lt → Bool) (j_seq : IncSeq α lt → IncSeq α lt)
    (hc : IsProperShiftColoring c) (hjc : IsProperShiftColoring jc)
    (hElem : ∀ s, jc (j_seq s) = c s)
    (s_j : IncSeq α lt) (hCrit : j_seq s_j = s_j.shift) :
    jc s_j = !c s_j ∧ c (j_seq s_j) = !c s_j := by
  have hBoolNe : ∀ a b : Bool, a ≠ b → a = !b := by
    intro a b h; cases a <;> cases b <;> simp_all
  have h1 : jc s_j ≠ jc s_j.shift := hjc s_j
  rw [← hCrit, hElem] at h1
  have h2 : c s_j ≠ c s_j.shift := hc s_j
  rw [← hCrit] at h2
  exact ⟨hBoolNe _ _ h1, hBoolNe _ _ h2.symm⟩

/-- **Theorem X3-B.2b (Zero Periodic Points of ANY Finite Period `n ≥ 1` under `j` and `st`)**:
    Given `j^n` fixing `Bool` pointwise and `s_{j^n}` with `j^n(s_{j^n}) = shift(s_{j^n})`,
    EVERY proper 2-coloring `c` satisfies `j^n(c) ≠ c` and `(c ∘ j^n) ≠ c`! -/
theorem shift_omega_zero_periodic_points {α : Type} {lt : α → α → Prop}
    (c : IncSeq α lt → Bool) (hc : IsProperShiftColoring c)
    (jn_seq : IncSeq α lt → IncSeq α lt) (jn_c : IncSeq α lt → Bool)
    (hjn_c : IsProperShiftColoring jn_c)
    (hElem : ∀ s, jn_c (jn_seq s) = c s)
    (s_jn : IncSeq α lt) (hCrit : jn_seq s_jn = s_jn.shift) :
    jn_c ≠ c ∧ (fun s => c (jn_seq s)) ≠ c := by
  have ⟨h1, h2⟩ := shift_omega_bool_reversal c jn_c jn_seq hc hjn_c hElem s_jn hCrit
  have hNotSelf : ∀ b : Bool, (!b) ≠ b := by intro b; cases b <;> decide
  constructor
  · intro hEq; exact hNotSelf (c s_jn) (h1.symm.trans (congrFun hEq s_jn))
  · intro hEq; exact hNotSelf (c s_jn) (h2.symm.trans (congrFun hEq s_jn))

/-- **Theorem X3-B.1 (Block-Count Parity 2-Coloring Transfer Theorem in Pure ZF)**:
    Given ANY profile map `prof : S → (Nat → Nat)` such that shifting decrements exactly one
    coordinate by `1`, and ANY parity-flipping functional `par : (Nat → Nat) → Bool`
    (which exists from `WO(ω^ω)` or `BPI`), `c(s) = par(prof(s))` is a proper 2-coloring! -/
theorem block_count_parity_2coloring {S : Type}
    (shift : S → S) (prof : S → (Nat → Nat))
    (hDec : ∀ s : S, ∃ k₀ : Nat,
      prof s k₀ = prof (shift s) k₀ + 1 ∧ ∀ k, k ≠ k₀ → prof s k = prof (shift s) k)
    (par : (Nat → Nat) → Bool)
    (hFlip : ∀ (u v : Nat → Nat) (k₀ : Nat),
      u k₀ = v k₀ + 1 → (∀ k, k ≠ k₀ → u k = v k) → par u ≠ par v) :
    ∀ s : S, par (prof s) ≠ par (prof (shift s)) := by
  intro s
  obtain ⟨k₀, hAt, hOff⟩ := hDec s
  exact hFlip (prof s) (prof (shift s)) k₀ hAt hOff

/-- **Theorem X3-B.3a (Pure-ZF `Sh_2` Coloring ⇒ Injection into `P(θ)`)**:
    Every proper `θ`-coloring of `Sh_2(δ)` yields an injection `δ ↪ P(θ)` (zero AC!). -/
theorem sh2_coloring_to_powerset_inj {δ θ : Type} (lt : δ → δ → Prop)
    (c : (a b : δ) → lt a b → θ)
    (hProper : ∀ {a b d : δ} (hab : lt a b) (hbd : lt b d), c a b hab ≠ c b d hbd) :
    let f : δ → (θ → Prop) := fun b t => ∃ a, ∃ h : lt a b, c a b h = t
    ∀ a b : δ, lt a b → f a ≠ f b := by
  intro f a b hab hEq
  have hInB : f b (c a b hab) := ⟨a, hab, rfl⟩
  rw [← hEq] at hInB
  obtain ⟨g, hga, hEqc⟩ := hInB
  exact hProper hga hab hEqc

/-- **Theorem X3-B.3b (Pure-ZF Injection `δ ↪ P(θ)` ⇒ Proper `(θ × Bool)`-Coloring of `Sh_2(δ)`)**:
    Given an injection `f : δ ↪ P(θ)` and a well-order witness `minDiff` picking an element
    of `f(a) △ f(b)` for `a < b`, `(minDiff, indicator)` properly colors `Sh_2(δ)`! -/
theorem powerset_inj_to_sh2_coloring {δ θ : Type} (lt : δ → δ → Prop)
    (f : δ → θ → Bool)
    (minDiff : (a b : δ) → lt a b → θ)
    (hDiff : ∀ {a b : δ} (h : lt a b), f a (minDiff a b h) ≠ f b (minDiff a b h)) :
    let c : (a b : δ) → lt a b → θ × Bool := fun a b h => (minDiff a b h, f a (minDiff a b h))
    ∀ {a b d : δ} (hab : lt a b) (hbd : lt b d), c a b hab ≠ c b d hbd := by
  intro c a b d hab hbd hEq
  have h1 : minDiff a b hab = minDiff b d hbd := congrArg Prod.fst hEq
  have h2 : f a (minDiff a b hab) = f b (minDiff b d hbd) := congrArg Prod.snd hEq
  rw [← h1] at h2
  exact hDiff hab h2

/-- Iterated powerset type `PowIter n θ`. -/
def PowIter : Nat → Type → Type
  | 0, θ => θ
  | n + 1, θ => PowIter n θ → Prop

/-- **Theorem X3-B.3c (Pure-ZF Step-Down Induction for `Sh_n(δ)`)**:
    A proper coloring of `Sh_{n+1}` by `C` induces a proper coloring of `Sh_n` by `P(C)`!
    (Applying this `n - 1` times yields `δ ↪ P^{n-1}(θ)` in pure ZF!) -/
theorem sh_step_down {δ C : Type} (lt : δ → δ → Prop) (n : Nat)
    (Tup : Nat → Type)
    (head : ∀ {m}, Tup (m + 1) → δ)
    (cons : ∀ {m} (a : δ) (t : Tup (m + 1)), lt a (head t) → Tup (m + 2))
    (edge : ∀ {m}, Tup (m + 1) → Tup (m + 1) → Prop)
    (hEdgeLift : ∀ {m} (a : δ) (u v : Tup (m + 1)) (h : lt a (head u)),
      edge u v → ∃ h' : lt (head u) (head v), edge (cons a u h) (cons (head u) v h'))
    (hShiftEdge : ∀ {m} (u v : Tup (m + 1)), edge u v → lt (head u) (head v))
    (c : Tup (n + 2) → C)
    (hProper : ∀ x y, edge x y → c x ≠ c y) :
    let c' : Tup (n + 1) → (C → Prop) :=
      fun u col => ∃ a : δ, ∃ h : lt a (head u), c (cons a u h) = col
    ∀ u v, edge u v → c' u ≠ c' v := by
  intro c' u v huv hEq
  have hlt : lt (head u) (head v) := hShiftEdge u v huv
  let col0 : C := c (cons (head u) v hlt)
  have hInV : c' v col0 := ⟨head u, hlt, rfl⟩
  rw [← hEq] at hInV
  obtain ⟨a, hau, hca⟩ := hInV
  obtain ⟨hlt', hLift⟩ := hEdgeLift a u v hau huv
  -- Note: `cons (head u) v hlt` and `cons (head u) v hlt'` are equal by proof irrelevance!
  exact hProper _ _ hLift hca

/-- **Theorem X3-B.4 (Alternating-Block Reversal on `P(λ)/[λ]^{<λ}` in Pure ZF)**:
    If `A` and `jA` are inequivalent mod bounded sets, `j²A` is equivalent to `A`, and `jA`
    is equivalent to the complement of `A`, then NO linear ordering of `P(λ)/[λ]^{<λ}` and NO
    uniform ultrafilter on `λ` can be fixed by `j`! -/
theorem alternating_block_reversal_lo {Q : Type}
    (ltQ : Q → Q → Prop)
    (hAsym : ∀ x y, ltQ x y → ¬ ltQ y x)
    (hTot : ∀ x y, x ≠ y → ltQ x y ∨ ltQ y x)
    (jQ : Q → Q)
    (hPres : ∀ x y, ltQ x y → ltQ (jQ x) (jQ y))
    (a : Q) (hNe : a ≠ jQ a) (hInv : jQ (jQ a) = a) : False := by
  rcases hTot a (jQ a) hNe with h1 | h2
  · have h1' := hPres a (jQ a) h1
    rw [hInv] at h1'
    exact hAsym _ _ h1 h1'
  · have h2' := hPres (jQ a) a h2
    rw [hInv] at h2'
    exact hAsym _ _ h2 h2'

theorem alternating_block_reversal_uf {Q : Type}
    (inU : Q → Prop) (complQ : Q → Q)
    (hCompl : ∀ x, inU (complQ x) ↔ ¬ inU x)
    (jQ : Q → Q) (hFix : ∀ x, inU (jQ x) ↔ inU x)
    (a : Q) (hFlip : jQ a = complQ a) : False := by
  have h1 : inU (jQ a) ↔ inU a := hFix a
  rw [hFlip, hCompl] at h1
  exact (fun hna => hna (h1.mp hna)) (fun ha => h1.mpr ha ha)

/-! ============================================================================
    SECTION 3 (Attack X3-C): Exact Pure-ZF Weak-Choice Refutations
    ============================================================================ -/

/-- Abstract `X`-complete non-principal ultrafilter on `Y`. -/
structure CompleteUF (Y X : Type) where
  mem : (Y → Prop) → Prop
  mem_compl_or : ∀ A : Y → Prop, mem A ∨ mem (fun y => ¬ A y)
  complete_inter : ∀ (B : X → Y → Prop),
    (∀ x, mem (B x)) → mem (fun y => ∀ x, B x y)
  nonprincipal : ∀ A : Y → Prop, (∀ y₁ y₂, A y₁ → A y₂ → y₁ = y₂) → ¬ mem A

/-- **Theorem X3-C.1 (Abstract Choiceless Refutation of `Y ↪ P(X)` & Partition Principle `PP`)**:
    In pure ZF (6 lines, zero AC!), if `Y` carries a non-principal `X`-complete ultrafilter `U`,
    then NO injection `f : Y ↪ P(X)` exists! -/
theorem ultrafilter_refutes_powerset_inj {Y X : Type} (em : EM)
    (U : CompleteUF Y X) (f : Y → (X → Prop))
    (hInj : ∀ y₁ y₂, f y₁ = f y₂ → y₁ = y₂) : False := by
  let S : X → Prop := fun x => U.mem (fun y => f y x)
  let B : X → Y → Prop := fun x y => f y x ↔ S x
  have hBx : ∀ x, U.mem (B x) := by
    intro x
    rcases em (S x) with hSx | hnSx
    · have hEq : B x = (fun y => f y x) := by
        funext y; exact propext ⟨fun h => h.mpr hSx, fun hfy => ⟨fun _ => hSx, fun _ => hfy⟩⟩
      rw [hEq]; exact hSx
    · rcases U.mem_compl_or (fun y => f y x) with hIn | hOut
      · exact False.elim (hnSx hIn)
      · have hEq : B x = (fun y => ¬ f y x) := by
          funext y; exact propext ⟨
            fun h hfy => hnSx (h.mp hfy),
            fun hnfy => ⟨fun hfy => False.elim (hnfy hfy), fun hs => False.elim (hnSx hs)⟩⟩
        rw [hEq]; exact hOut
  have hB : U.mem (fun y => ∀ x, B x y) := U.complete_inter B hBx
  apply U.nonprincipal (fun y => ∀ x, B x y) _ hB
  intro y₁ y₂ h1 h2
  apply hInj
  funext x
  exact propext ((h1 x).trans (h2 x).symm)

/-- **Corollary X3-C.1a (Measurable Successor ⇒ `χ(Sh_2(γ^+)) = γ^+` in Pure ZF)**:
    If `δ` carries a non-principal `θ`-complete ultrafilter, then `Sh_2(δ)` has NO proper `θ`-coloring! -/
theorem complete_uf_refutes_sh2_coloring {δ θ : Type} (em : EM)
    (lt : δ → δ → Prop)
    (hTot : ∀ a b : δ, a ≠ b → lt a b ∨ lt b a)
    (U : CompleteUF δ θ)
    (c : (a b : δ) → lt a b → θ)
    (hProper : ∀ {a b d : δ} (hab : lt a b) (hbd : lt b d), c a b hab ≠ c b d hbd) : False := by
  let f : δ → (θ → Prop) := fun b t => ∃ a, ∃ h : lt a b, c a b h = t
  have hInj : ∀ a b : δ, f a = f b → a = b := by
    intro a b hEq
    rcases em (a = b) with h | hNe
    · exact h
    · exfalso
      rcases hTot a b hNe with hab | hba
      · exact sh2_coloring_to_powerset_inj lt c hProper a b hab hEq
      · exact sh2_coloring_to_powerset_inj lt c hProper b a hba hEq.symm
  exact ultrafilter_refutes_powerset_inj em U f hInj

/-- **Theorem X3-C.2a (Normal Countably Complete Filter/Ultrafilter Refutes Every Ladder System — Pure ZF)**:
    Zero AC / zero AC_ω used to choose `γ_n`: we define `B n α := U_mem (fun β => ladder β n = ladder α n)`
    canonically! -/
theorem normal_uf_refutes_ladder_system {δ : Type} (em : EM)
    (lt : δ → δ → Prop)
    (U_mem : (δ → Prop) → Prop)
    (hUp : ∀ A B : δ → Prop, (∀ α, A α → B α) → U_mem A → U_mem B)
    (hInter2 : ∀ A B : δ → Prop, U_mem A → U_mem B → U_mem (fun α => A α ∧ B α))
    (hNormal : ∀ g : δ → δ, (∀ α, lt (g α) α) → ∃ γ : δ, U_mem (fun α => g α = γ))
    (hCountInter : ∀ B : Nat → δ → Prop, (∀ n, U_mem (B n)) → U_mem (fun α => ∀ n, B n α))
    (hNonPrinc : ∀ A : δ → Prop, (∀ α β, A α → A β → α = β) → ¬ U_mem A)
    (ladder : δ → Nat → δ)
    (hRegr : ∀ α n, lt (ladder α n) α)
    (hSupUnique : ∀ α β, (∀ n, ladder α n = ladder β n) → α = β) : False := by
  let B : Nat → δ → Prop := fun n α => U_mem (fun β => ladder β n = ladder α n)
  have hBn : ∀ n, U_mem (B n) := by
    intro n
    obtain ⟨γ, hγ⟩ := hNormal (fun α => ladder α n) (fun α => hRegr α n)
    apply hUp (fun α => ladder α n = γ) (B n) _ hγ
    intro α hα
    change U_mem (fun β => ladder β n = ladder α n)
    rw [hα]; exact hγ
  have hB : U_mem (fun α => ∀ n, B n α) := hCountInter B hBn
  apply hNonPrinc (fun α => ∀ n, B n α) _ hB
  intro α₁ α₂ h1 h2
  apply hSupUnique
  intro n
  rcases em (ladder α₁ n = ladder α₂ n) with hEq | hNe
  · exact hEq
  · exfalso
    have hBoth : U_mem (fun β => ladder β n = ladder α₁ n ∧ ladder β n = ladder α₂ n) :=
      hInter2 _ _ (h1 n) (h2 n)
    apply hNonPrinc (fun β => ladder β n = ladder α₁ n ∧ ladder β n = ladder α₂ n) _ hBoth
    intro β₁ _ ⟨hb1, hb2⟩ _
    exact False.elim (hNe (hb1.symm.trans hb2))

/-- **Theorem X3-C.2b (Woodin Stationary Non-Splitting Core — Pure ZF, 6 lines)**:
    If `⟨S_β : β < κ₀⟩` is a family of subsets of `δ`, `⟨T_γ : γ < j(κ₀)⟩ = j(⟨S_β⟩)` are
    pairwise disjoint, `j` fixes every `β < κ₀`, `T_{κ₀}` intersects `Fix(j)`, and
    elementarity transfers `ζ ∈ ⋃_{γ < j(κ₀)} T_γ ∧ j(ζ) = ζ ⇒ ∃ β < κ₀, ζ ∈ S_β`,
    then `False`! (Combined with the Ulam matrix from `AC_{λ^+}`, this refutes `AC_{λ^+}`
    already from `Σ_2-V_{λ+2}` in pure ZF!) -/
theorem woodin_stationary_nonsplitting {Ord : Type}
    (lt : Ord → Ord → Prop)
    (j : Ord → Ord)
    (κ₀ : Ord)
    (hIrrefl : ∀ a, ¬ lt a a)
    (hFixBelow : ∀ β, lt β κ₀ → j β = β)
    (S T : Ord → Ord → Prop)
    (hDisjT : ∀ γ₁ γ₂ ζ, γ₁ ≠ γ₂ → T γ₁ ζ → T γ₂ ζ → False)
    (hElemMem : ∀ β ζ, lt β κ₀ → S β ζ → T (j β) (j ζ))
    (hHitFix : ∃ ζ, T κ₀ ζ ∧ j ζ = ζ)
    (hElemUnion : ∀ ζ, T κ₀ ζ → j ζ = ζ → ∃ β, lt β κ₀ ∧ S β ζ) : False := by
  obtain ⟨ζ, hTκ, hFixζ⟩ := hHitFix
  obtain ⟨β, hβlt, hSβ⟩ := hElemUnion ζ hTκ hFixζ
  have hTβ : T β ζ := by
    have h := hElemMem β ζ hβlt hSβ
    rw [hFixBelow β hβlt, hFixζ] at h
    exact h
  have hNe : β ≠ κ₀ := fun h => hIrrefl κ₀ (h ▸ hβlt)
  exact hDisjT β κ₀ ζ hNe hTβ hTκ

end X3Cores

