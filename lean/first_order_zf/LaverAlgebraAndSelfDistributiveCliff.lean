import VLambdaPlusThreeDirectLimitIterabilityCliff

/-!
# Pure-`ZF` Laver Left-Distributive Algebra at `I_3(λ)`
# (`Wave 68 Gen-178`, `LW-542`, Track V)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`, zero `sorry`**):

Given `cL : ClosedRank lam` (`Ord lam`, `omega V ∈ lam`, limit ordinal) and elementary embeddings
`Elementary (vRank lam) j`, `Elementary (vRank lam) k`, `Elementary (vRank lam) m`:

1. **Section 1 — First-Order `vRank` Preservation & Exact `laverApp` Definition**:
   - `elem_vRank_eq`: `app j (vRank α) = vRank (app j α)` for every `α ∈ lam`.
   - `elem_graph_mem_vRank`: `graph (vRank α) (app k) ∈ vRank lam` for every `α ∈ lam`.
   - `laverApp lam j k := un (repl lam (fun α => app j (graph (vRank α) (app k))))`.
   - `laverApp_isFun_and_commute`: `IsFun (laverApp lam j k) (vRank lam) (vRank lam)`,
     restriction agreement `app (laverApp lam j k) x = app (app j (graph (vRank α) (app k))) x`
     for all `α ∈ lam` and `x ∈ vRank (app j α)`, and the **exact Laver application equation**
     `∀ x ∈ vRank lam, app (laverApp lam j k) (app j x) = app j (app k x)`.
2. **Section 2 — Full Elementarity Closure `Elementary (vRank lam) (laverApp lam j k)`**:
   - `laverApp_elementary`: proved directly via finite-support pullback + `UP.opMem` +
     elementarity of `j` and `k` (zero `AC`, zero `DC`).
3. **Section 3 — Critical-Point Pushforward, Strict Irreflexivity, Left-Distributivity, &
   Non-Associativity Cliff**:
   - `laverApp_crit`: `CriticalAt k c` (`c ∈ lam`) `→ CriticalAt (laverApp lam j k) (app j c)`.
   - `laverApp_self_strict_crit_increase`: `CriticalAt j c` (`c ∈ lam`) `→`
     `CriticalAt (laverApp lam j j) (app j c) ∧ c ∈ app j c ∧ laverApp lam j j ≠ j`.
   - `laverApp_left_distributive`:
     `laverApp lam j (laverApp lam k m) = laverApp lam (laverApp lam j k) (laverApp lam j m)`.
   - `laverApp_non_associative`: `CriticalAt j c` (`c ∈ lam`) `→`
     `laverApp lam (laverApp lam j j) j ≠ laverApp lam j (laverApp lam j j)`.
4. **Section 4 — End-to-End `Bk.ModelsZFAxioms.*` First-Order `ZF` Lifts**.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section LaverAlgebraAndSelfDistributiveCliff

variable {V : Type} [ZF V]

/-! ## Section 0: First-Order Preservation & Ordinal Helpers -/

private theorem app_t1 (g : V) : T₁ (fun x : V => app g x) := by
  definable

private theorem vRank_t1 : T₁ (vRank (V := V)) := by
  intro Γ x dx; exact vRank_df dx

private theorem mem_vRank_lam_iff {lam x : V} (cL : ClosedRank lam) :
    x ∈ vRank lam ↔ ∃ α, α ∈ lam ∧ x ∈ vRank α := by
  rw [mem_vRank_iff cL.ord]
  exact ⟨fun ⟨α, hα, hsub⟩ =>
      ⟨succ α, cL.limit α hα, (mem_vRank_succ_iff (cL.ord.mem hα)).mpr hsub⟩,
    fun ⟨α, hα, hx⟩ =>
      ⟨α, hα, fun z hz => trans_vRank (cL.ord.mem hα) _ hx z hz⟩⟩

private theorem isFun_of_rel {g a b : V}
    (hsub : ∀ z, z ∈ g → ∃ x, x ∈ a ∧ ∃ y, y ∈ b ∧ z = op x y)
    (htot : ∀ x, x ∈ a → ∃ y, y ∈ b ∧ op x y ∈ g)
    (huniq : ∀ x, x ∈ a → ∀ y₁ y₂, op x y₁ ∈ g → op x y₂ ∈ g → y₁ = y₂) :
    IsFun g a b := by
  have happ : ∀ x, x ∈ a → ∀ y, op x y ∈ g → app g x = y := fun x hx y hy =>
    desc_eq hy fun y' hy' => huniq x hx y' y hy' hy
  refine ⟨ext fun z => ?_, fun x hx => ?_⟩
  · constructor
    · intro hz
      obtain ⟨x, hxa, y, _, rfl⟩ := hsub z hz
      rw [mem_graph (app_t1 g)]
      exact ⟨x, hxa, by rw [happ x hxa y hz]⟩
    · intro hz
      obtain ⟨x, hxa, rfl⟩ := (mem_graph (app_t1 g)).mp hz
      obtain ⟨y, _, hxy⟩ := htot x hxa
      rwa [happ x hxa y hxy]
  · obtain ⟨y, hyb, hxy⟩ := htot x hx
    rwa [happ x hx y hxy]

private theorem ord_max_eq_left {α β : V} (h : β ⊆ α) :
    bin α β = α :=
  ext fun z => by
    rw [mem_bin]
    exact ⟨fun hz => hz.elim id (fun hzb => h z hzb), Or.inl⟩

private theorem ord_max_eq_right {α β : V} (h : α ⊆ β) :
    bin α β = β :=
  ext fun z => by
    rw [mem_bin]
    exact ⟨fun hz => hz.elim (fun hza => h z hza) id, Or.inr⟩

private theorem ord_bin_laver {α β : V} (oα : Ord α) (oβ : Ord β) : Ord (bin α β) := by
  rcases oα.trichotomy oβ with h | rfl | h
  · rw [ord_max_eq_right (oβ.1 _ h)]; exact oβ
  · rw [ord_max_eq_left (fun _ hz => hz)]; exact oα
  · rw [ord_max_eq_left (oα.1 _ h)]; exact oα

private theorem mem_bin_ord_laver {α β γ : V} (oγ : Ord γ) (hα : α ∈ γ) (hβ : β ∈ γ) :
    bin α β ∈ γ := by
  have oα := oγ.mem hα
  have oβ := oγ.mem hβ
  rcases oα.trichotomy oβ with h | rfl | h
  · rw [ord_max_eq_right (oβ.1 _ h)]; exact hβ
  · rw [ord_max_eq_left (fun _ hz => hz)]; exact hα
  · rw [ord_max_eq_left (oα.1 _ h)]; exact hα

private theorem elem_op_mem_iff_laver {M j x y f : V} (hM : TransSet M) (ej : Elementary M j)
    (hx : x ∈ M) (hy : y ∈ M) (hf : f ∈ M) :
    op x y ∈ f ↔ op (app j x) (app j y) ∈ app j f := by
  have hup := UP.opMem (fun (_ : V) (h : TransSet _) => h)
    (Γ := (Ctx.nil V).more.more.more)
    (x := fun _ i => i.1.1.2) (y := fun _ i => i.1.2) (g := fun _ i => i.2)
    UT.last.old.old UT.last.old UT.last
  let vU : (Ctx.nil V).more.more.more.I → Option Bool → V := fun i o =>
    match o with
    | none => i.2
    | some true => i.1.1.2
    | some false => i.1.2
  have hnU : NamesU vU := ⟨fun w hw => by
    rcases hw with rfl | ⟨w', hw', rfl⟩
    · exact ⟨none, fun _ => rfl⟩
    · rcases hw' with rfl | ⟨w'', hw'', rfl⟩
      · exact ⟨some false, fun _ => rfl⟩
      · rcases hw'' with rfl | ⟨_, hfalse, _⟩
        · exact ⟨some true, fun _ => rfl⟩
        · exact False.elim hfalse⟩
  obtain ⟨φ, hφ⟩ := hup.compile hnU
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more) ((((), x), y), f) :=
    (((InM.nil M ()).more hx).more hy).more hf
  have hiN : InM M (Γ := (Ctx.nil V).more.more.more) ((((), app j x), app j y), app j f) :=
    (((InM.nil M ()).more (ej.1.app hx)).more (ej.1.app hy)).more (ej.1.app hf)
  have hvM : ∀ o : Option Bool, vU ((((), x), y), f) o ∈ M
    | none => hf
    | some true => hx
    | some false => hy
  have hfun : (fun o => app j (vU ((((), x), y), f) o)) =
      vU ((((), app j x), app j y), app j f) := by
    funext o; cases o with | none => rfl | some b => cases b <;> rfl
  rw [← hφ M hM _ hiM, ← hφ M hM _ hiN, ← hfun]
  exact ej.2 φ _ hvM

private theorem elem_ord_le_app_laver {M j β : V} (hM : TransSet M) (ej : Elementary M j)
    (hβM : β ∈ M) (oβ : Ord β) : β ⊆ app j β := by
  have h := oβ.succ.induction (fun γ => γ ∈ M → γ ⊆ app j γ) (by definable)
    (fun γ hγ ih hγM => by
      have oγ : Ord γ := oβ.succ.mem hγ
      intro δ hδ
      have oδ : Ord δ := oγ.mem hδ
      have hδM : δ ∈ M := hM γ hγM δ hδ
      have h1 : δ ⊆ app j δ := ih δ hδ hδM
      have h2 : app j δ ∈ app j γ := (ej.toElemEmb.preserves hδM hγM).mp hδ
      have ojγ : Ord (app j γ) := (ej.toElemEmb.ord_iff hM hM hγM).mp oγ
      have ojδ : Ord (app j δ) := ojγ.mem h2
      rcases oδ.trichotomy ojδ with hlt | heq | hgt
      · exact ojγ.mem_trans h2 hlt
      · exact heq ▸ h2
      · exact (mem_not_self _ (h1 _ hgt)).elim)
  exact h β (self_mem_succ β) hβM

private theorem elem_succ_map_laver {M j x : V} (hM : TransSet M) (ej : Elementary M j)
    (hsx : succ x ∈ M) : app j (succ x) = succ (app j x) := by
  have hx : x ∈ M := hM _ hsx x (self_mem_succ x)
  let φ : Formula Bool :=
    Formula.all ((Formula.mem none (some false)).equiv
      ((Formula.mem none (some true)).or (Formula.eq none (some true))))
  have hsat : φ.sat M (env2 x (succ x)) := by
    simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, env2]
    intro z _; exact mem_succ
  have hjsat := (ej.2 φ (env2 x (succ x)) (env2_in hx hsx)).mp hsat
  simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, env2] at hjsat
  apply ext; intro z; rw [mem_succ]
  by_cases hz : z ∈ M
  · exact hjsat z hz
  · constructor
    · intro hmem; exact (hz (hM _ (ej.1.app hsx) z hmem)).elim
    · rintro (hmem | rfl)
      · exact (hz (hM _ (ej.1.app hx) z hmem)).elim
      · exact (hz (ej.1.app hx)).elim

private theorem elem_ord_mem_lam {lam j α : V} (cL : ClosedRank lam)
    (ej : Elementary (vRank lam) j) (hα : α ∈ lam) : app j α ∈ lam := by
  have hM := trans_vRank cL.ord
  have hαM : α ∈ vRank lam := ord_mem_vRank cL.ord hα
  have oα : Ord α := cL.ord.mem hα
  have ojα : Ord (app j α) := (ej.toElemEmb.ord_iff hM hM hαM).mp oα
  exact ord_of_mem_vRank cL.ord ojα (ej.1.app hαM)

private theorem elem_isFun_iff_laver {M j f A B : V} (hM : TransSet M) (ej : Elementary M j)
    (hf : f ∈ M) (hA : A ∈ M) (hB : B ∈ M) :
    IsFun f A B ↔ IsFun (app j f) (app j A) (app j B) := by
  let P : V → V → V → V → Prop := fun _ g a b =>
    (∀ z, z ∈ g → ∃ x, x ∈ a ∧ ∃ y, y ∈ b ∧ z = op x y) ∧
    (∀ x, x ∈ a → ∃ y, y ∈ b ∧ op x y ∈ g) ∧
    (∀ x, x ∈ a → ∀ y₁, y₁ ∈ b → ∀ y₂, y₂ ∈ b → op x y₁ ∈ g → op x y₂ ∈ g → y₁ = y₂)
  have hP_iff : ∀ g a b, P M g a b ↔ IsFun g a b := by
    intro g a b
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine isFun_of_rel h1 h2 fun x hx y₁ y₂ hy₁ hy₂ => ?_
      obtain ⟨x₁, _, y₁', hy₁'b, heq1⟩ := h1 _ hy₁
      obtain ⟨x₂, _, y₂', hy₂'b, heq2⟩ := h1 _ hy₂
      have hy₁eq : y₁ = y₁' := (op_inj heq1).2
      have hy₂eq : y₂ = y₂' := (op_inj heq2).2
      rw [hy₁eq] at hy₁ ⊢
      rw [hy₂eq] at hy₂ ⊢
      exact h3 x hx y₁' hy₁'b y₂' hy₂'b hy₁ hy₂
    · intro hfun
      refine ⟨fun z hz => ?_, fun x hx => ?_, fun x hx y₁ _ y₂ _ h1 h2 => ?_⟩
      · obtain ⟨x, hxa, rfl⟩ := hfun.mem.mp hz
        exact ⟨x, hxa, app g x, hfun.app hxa, rfl⟩
      · exact ⟨app g x, hfun.app hx, hfun.op_mem.mpr ⟨hx, rfl⟩⟩
      · rw [(hfun.op_mem.mp h1).2, (hfun.op_mem.mp h2).2]
  have hC : ∀ K, TransSet (V := V) K → TransSet (V := V) K := fun _ h => h
  have hUP1 : UP (TransSet (V := V)) (Ctx.nil V).more.more.more
      (fun _ i => ∀ z, z ∈ i.1.1.2 → ∃ x, x ∈ i.1.2 ∧ ∃ y, y ∈ i.2 ∧ z = op x y) :=
    UP.ball hC UT.last.old.old
      (UP.bex hC UT.last.old.old
        (UP.bex hC UT.last.old.old
          (UP.isOp hC UT.last.old UT.last UT.last.old.old)))
  have hUP2 : UP (TransSet (V := V)) (Ctx.nil V).more.more.more
      (fun _ i => ∀ x, x ∈ i.1.2 → ∃ y, y ∈ i.2 ∧ op x y ∈ i.1.1.2) :=
    UP.ball hC UT.last.old
      (UP.bex hC UT.last.old
        (UP.opMem hC UT.last.old UT.last UT.last.old.old.old.old))
  have hUP3 : UP (TransSet (V := V)) (Ctx.nil V).more.more.more
      (fun _ i =>
        ∀ x, x ∈ i.1.2 → ∀ y₁, y₁ ∈ i.2 → ∀ y₂, y₂ ∈ i.2 →
          op x y₁ ∈ i.1.1.2 → op x y₂ ∈ i.1.1.2 → y₁ = y₂) :=
    UP.ball hC UT.last.old
      (UP.ball hC UT.last.old
        (UP.ball hC UT.last.old.old
          (UP.imp (UP.opMem hC UT.last.old.old UT.last.old UT.last.old.old.old.old.old)
            (UP.imp (UP.opMem hC UT.last.old.old UT.last UT.last.old.old.old.old.old)
              (UP.eq UT.last.old UT.last)))))
  have hUP : UP (TransSet (V := V)) (Ctx.nil V).more.more.more
      (fun K i => P K i.1.1.2 i.1.2 i.2) :=
    UP.and hUP1 (UP.and hUP2 hUP3)
  let vU : (Ctx.nil V).more.more.more.I → Option Bool → V := fun i o =>
    match o with
    | none => i.2
    | some true => i.1.1.2
    | some false => i.1.2
  have hnU : NamesU vU := ⟨fun w hw => by
    rcases hw with rfl | ⟨w', hw', rfl⟩
    · exact ⟨none, fun _ => rfl⟩
    · rcases hw' with rfl | ⟨w'', hw'', rfl⟩
      · exact ⟨some false, fun _ => rfl⟩
      · rcases hw'' with rfl | ⟨_, hfalse, _⟩
        · exact ⟨some true, fun _ => rfl⟩
        · exact False.elim hfalse⟩
  obtain ⟨φ, hφ⟩ := hUP.compile hnU
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more) ((((), f), A), B) :=
    (((InM.nil M ()).more hf).more hA).more hB
  have hiN : InM M (Γ := (Ctx.nil V).more.more.more) ((((), app j f), app j A), app j B) :=
    (((InM.nil M ()).more (ej.1.app hf)).more (ej.1.app hA)).more (ej.1.app hB)
  have hvM : ∀ o : Option Bool, vU ((((), f), A), B) o ∈ M
    | none => hB
    | some true => hf
    | some false => hA
  have hfun : (fun o => app j (vU ((((), f), A), B) o)) =
      vU ((((), app j f), app j A), app j B) := by
    funext o; cases o with | none => rfl | some b => cases b <;> rfl
  rw [← hP_iff f A B, ← hP_iff _ _ _, ← hφ M hM _ hiM, ← hφ M hM _ hiN, ← hfun]
  exact ej.2 φ _ hvM

/-! ## Section 1: `vRank` Preservation, Graph Closure, & Exact `laverApp` -/

private theorem vRank_graph_mem_lam {lam α : V} (cL : ClosedRank lam) (hα : α ∈ lam) :
    graph (succ α) vRank ∈ vRank lam := by
  have hcl := vRank_limit_closed cL.ord cL.omega_mem cL.limit
  have hsα : succ α ∈ lam := cL.limit α hα
  have hsub : graph (succ α) vRank ⊆ vRank (succ (succ (succ α))) := by
    intro z hz
    obtain ⟨β, hβ, rfl⟩ := (mem_graph vRank_t1).mp hz
    have hβ_in : β ∈ vRank (succ α) := ord_mem_vRank (cL.ord.mem hsα) hβ
    have hvβ_in : vRank β ∈ vRank (succ α) := vRank_mem_vRank (cL.ord.mem hsα) hβ
    have hup1 : up β β ∈ vRank (succ (succ α)) := by
      rw [vRank_succ (cL.ord.mem hsα)]
      exact mem_pow.mpr fun w hw => by rcases mem_up.mp hw with rfl | rfl <;> exact hβ_in
    have hup2 : up β (vRank β) ∈ vRank (succ (succ α)) := by
      rw [vRank_succ (cL.ord.mem hsα)]
      exact mem_pow.mpr fun w hw => by
        rcases mem_up.mp hw with rfl | rfl
        · exact hβ_in
        · exact hvβ_in
    rw [vRank_succ (cL.ord.mem (cL.limit _ hsα))]
    exact mem_pow.mpr fun w hw => by rcases mem_up.mp hw with rfl | rfl <;> assumption
  have hs3α : succ (succ (succ α)) ∈ lam := cL.limit _ (cL.limit _ hsα)
  exact hcl.2.2.2.2 (vRank_mem_vRank cL.ord hs3α) hsub

/-- For any `Elementary (vRank lam) j` and `α ∈ lam`, `app j (vRank α) = vRank (app j α)`. -/
theorem elem_vRank_eq {lam j α : V} (cL : ClosedRank lam)
    (ej : Elementary (vRank lam) j) (hα : α ∈ lam) :
    app j (vRank α) = vRank (app j α) := by
  have hM := trans_vRank cL.ord
  have hcl := vRank_limit_closed cL.ord cL.omega_mem cL.limit
  have hsα : succ α ∈ lam := cL.limit α hα
  have hαM : α ∈ vRank lam := ord_mem_vRank cL.ord hα
  have hsαM : succ α ∈ vRank lam := ord_mem_vRank cL.ord hsα
  let G := graph (succ α) vRank
  have hGM : G ∈ vRank lam := vRank_graph_mem_lam cL hα
  have hC : ∀ K, TransSet (V := V) K → TransSet (V := V) K := fun _ h => h
  let P : V → V → V → Prop := fun K a g =>
    (∀ β, β ∈ a → ∃ y, y ∈ K ∧ op β y ∈ g) ∧
    (∀ β, β ∈ a → ∀ y, y ∈ K → op β y ∈ g →
      ∀ z, z ∈ K → (z ∈ y ↔ ∃ γ, γ ∈ β ∧ ∃ w, w ∈ K ∧ op γ w ∈ g ∧ z ⊆ w))
  have hP_G : P (vRank lam) (succ α) G := by
    refine ⟨fun β hβ => ?_, fun β hβ y _ hβy z _ => ?_⟩
    · have hvβ : vRank β ∈ vRank lam := vRank_mem_vRank cL.ord (cL.ord.mem_trans hsα hβ)
      exact ⟨vRank β, hvβ, (op_mem_graph vRank_t1).mpr ⟨hβ, rfl⟩⟩
    · have hy_eq : y = vRank β := ((op_mem_graph vRank_t1).mp hβy).2
      subst hy_eq
      rw [mem_vRank_iff (cL.ord.mem (cL.ord.mem_trans hsα hβ))]
      constructor
      · rintro ⟨γ, hγ, hzw⟩
        have hγ_sα : γ ∈ succ α := (cL.ord.mem hsα).mem_trans hβ hγ
        have hγ_lam : γ ∈ lam := cL.ord.mem_trans hsα hγ_sα
        exact ⟨γ, hγ, vRank γ, vRank_mem_vRank cL.ord hγ_lam,
          (op_mem_graph vRank_t1).mpr ⟨hγ_sα, rfl⟩, hzw⟩
      · rintro ⟨γ, hγ, w, _, hγw, hzw⟩
        have hw_eq : w = vRank γ := ((op_mem_graph vRank_t1).mp hγw).2
        subst hw_eq
        exact ⟨γ, hγ, hzw⟩
  have hUP : UP (TransSet (V := V)) (Ctx.nil V).more.more
      (fun K i => P K i.1.2 i.2) :=
    UP.and
      (UP.ball hC UT.last.old
        (UP.ex (UP.opMem hC UT.last.old UT.last UT.last.old.old)))
      (UP.ball hC UT.last.old
        (UP.all
          (UP.imp (UP.opMem hC UT.last.old UT.last UT.last.old.old)
            (UP.all (UP.iff (UP.mem UT.last UT.last.old)
              (UP.bex hC UT.last.old.old
                (UP.ex (UP.and (UP.opMem hC UT.last.old UT.last UT.last.old.old.old.old.old)
                  (UT.sub hC UT.last.old.old UT.last)))))))))
  let vU : (Ctx.nil V).more.more.I → Bool → V := fun i o => if o then i.1.2 else i.2
  have hnU : NamesU vU := ⟨fun w hw => by
    rcases hw with rfl | ⟨w', hw', rfl⟩
    · exact ⟨false, fun _ => rfl⟩
    · rcases hw' with rfl | ⟨_, hfalse, _⟩
      · exact ⟨true, fun _ => rfl⟩
      · exact False.elim hfalse⟩
  obtain ⟨φ, hφ⟩ := hUP.compile hnU
  have hiM : InM (vRank lam) (Γ := (Ctx.nil V).more.more) (((), succ α), G) :=
    ((InM.nil _ ()).more hsαM).more hGM
  have hiN : InM (vRank lam) (Γ := (Ctx.nil V).more.more) (((), app j (succ α)), app j G) :=
    ((InM.nil _ ()).more (ej.1.app hsαM)).more (ej.1.app hGM)
  have hvM : ∀ o : Bool, vU (((), succ α), G) o ∈ vRank lam
    | true => hsαM
    | false => hGM
  have hfun : (fun o => app j (vU (((), succ α), G) o)) =
      vU (((), app j (succ α)), app j G) := by
    funext o; cases o <;> rfl
  have hP_jG : P (vRank lam) (app j (succ α)) (app j G) := by
    have h := (ej.2 φ _ hvM).mp ((hφ _ hM _ hiM).mpr hP_G)
    rw [hfun] at h
    exact (hφ _ hM _ hiN).mp h
  have hsjα : app j (succ α) = succ (app j α) := elem_succ_map_laver hM ej hsαM
  have hjα_lam : app j α ∈ lam := elem_ord_mem_lam cL ej hα
  have ojα : Ord (app j α) := cL.ord.mem hjα_lam
  have hG_isFun : IsFun G (succ α) (vRank (succ α)) :=
    isFun_graph vRank_t1 fun β hβ => vRank_mem_vRank (cL.ord.mem hsα) hβ
  have hvsαM : vRank (succ α) ∈ vRank lam := vRank_mem_vRank cL.ord hsα
  have hjG_isFun : IsFun (app j G) (succ (app j α)) (app j (vRank (succ α))) := by
    rw [← hsjα]
    exact (elem_isFun_iff_laver hM ej hGM hsαM hvsαM).mp hG_isFun
  have hind : ∀ β, β ∈ succ (app j α) → app (app j G) β = vRank β :=
    ojα.succ.induction (fun β => app (app j G) β = vRank β) (by definable)
      (fun β hβ ih => by
        have oβ : Ord β := ojα.succ.mem hβ
        have hβ' : β ∈ app j (succ α) := hsjα ▸ hβ
        obtain ⟨y, hyM, hβy⟩ := hP_jG.1 β hβ'
        have happ_eq : app (app j G) β = y := (hjG_isFun.op_mem.mp hβy).2.symm
        rw [happ_eq]
        apply ext; intro z
        rw [mem_vRank_iff oβ]
        constructor
        · intro hzy
          have hzM : z ∈ vRank lam := hM y hyM z hzy
          obtain ⟨γ, hγ, w, _, hγw, hzw⟩ := (hP_jG.2 β hβ' y hyM hβy z hzM).mp hzy
          have hw_eq : w = app (app j G) γ := (hjG_isFun.op_mem.mp hγw).2
          rw [hw_eq, ih γ hγ] at hzw
          exact ⟨γ, hγ, hzw⟩
        · rintro ⟨γ, hγ, hzw⟩
          have hγ_s : γ ∈ succ (app j α) := ojα.succ.mem_trans hβ hγ
          have hγ_lam : γ ∈ lam := cL.ord.mem_trans (cL.limit _ hjα_lam) hγ_s
          have hvγM : vRank γ ∈ vRank lam := vRank_mem_vRank cL.ord hγ_lam
          have hzM : z ∈ vRank lam := hcl.2.2.2.2 hvγM hzw
          have hγ_op : op γ (vRank γ) ∈ app j G :=
            hjG_isFun.op_mem.mpr ⟨hγ_s, (ih γ hγ).symm⟩
          exact (hP_jG.2 β hβ' y hyM hβy z hzM).mpr ⟨γ, hγ, vRank γ, hvγM, hγ_op, hzw⟩)
  have hmem_G : op α (vRank α) ∈ G := (op_mem_graph vRank_t1).mpr ⟨self_mem_succ α, rfl⟩
  have hmem_jG : op (app j α) (app j (vRank α)) ∈ app j G :=
    (elem_op_mem_iff_laver hM ej hαM (vRank_mem_vRank cL.ord hα) hGM).mp hmem_G
  have heq1 : app j (vRank α) = app (app j G) (app j α) := (hjG_isFun.op_mem.mp hmem_jG).2
  exact heq1.trans (hind (app j α) (self_mem_succ (app j α)))

/-- For any `Elementary (vRank lam) k` and `α ∈ lam`, `graph (vRank α) (app k) ∈ vRank lam`. -/
theorem elem_graph_mem_vRank {lam k α : V} (cL : ClosedRank lam)
    (ek : Elementary (vRank lam) k) (hα : α ∈ lam) :
    graph (vRank α) (app k) ∈ vRank lam := by
  have hcl := vRank_limit_closed cL.ord cL.omega_mem cL.limit
  have hM := trans_vRank cL.ord
  have hkα_lam : app k α ∈ lam := elem_ord_mem_lam cL ek hα
  let γ := bin α (app k α)
  have oγ : Ord γ := ord_bin_laver (cL.ord.mem hα) (cL.ord.mem hkα_lam)
  have hγ_lam : γ ∈ lam := mem_bin_ord_laver cL.ord hα hkα_lam
  have hsub : graph (vRank α) (app k) ⊆ vRank (succ (succ γ)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_graph (app_t1 k)).mp hz
    have hxM : x ∈ vRank lam := hM _ (vRank_mem_vRank cL.ord hα) x hx
    have hkx_in : app k x ∈ vRank (app k α) := by
      rw [← elem_vRank_eq cL ek hα]
      exact (ek.toElemEmb.preserves hxM (vRank_mem_vRank cL.ord hα)).mp hx
    have hxγ : x ∈ vRank γ :=
      vRank_mono_sub (cL.ord.mem hα) oγ (fun _ h => mem_bin.mpr (.inl h)) x hx
    have hkxγ : app k x ∈ vRank γ :=
      vRank_mono_sub (cL.ord.mem hkα_lam) oγ (fun _ h => mem_bin.mpr (.inr h)) _ hkx_in
    have hup1 : up x x ∈ vRank (succ γ) := by
      rw [vRank_succ oγ]
      exact mem_pow.mpr fun w hw => by rcases mem_up.mp hw with rfl | rfl <;> exact hxγ
    have hup2 : up x (app k x) ∈ vRank (succ γ) := by
      rw [vRank_succ oγ]
      exact mem_pow.mpr fun w hw => by
        rcases mem_up.mp hw with rfl | rfl
        · exact hxγ
        · exact hkxγ
    rw [vRank_succ oγ.succ]
    exact mem_pow.mpr fun w hw => by rcases mem_up.mp hw with rfl | rfl <;> assumption
  have hs2γ : succ (succ γ) ∈ lam := cL.limit _ (cL.limit γ hγ_lam)
  exact hcl.2.2.2.2 (vRank_mem_vRank cL.ord hs2γ) hsub

/-- **Exact Laver Application** `laverApp lam j k := ⋃_{α ∈ λ} j(k ↾ V_α)` in pure `ZF`. -/
def laverApp (lam j k : V) : V :=
  un (repl lam (fun α => app j (graph (vRank α) (app k))))

theorem laverApp_df {Γ : Ctx V} {lam j k : Γ.I → V}
    (dlam : DT Γ lam) (dj : DT Γ j) (dk : DT Γ k) :
    DT Γ (fun i => laverApp (lam i) (j i) (k i)) := by
  unfold laverApp; definable

private theorem elem_graph_isFun {lam k α : V} (cL : ClosedRank lam)
    (ek : Elementary (vRank lam) k) (hα : α ∈ lam) :
    IsFun (graph (vRank α) (app k)) (vRank α) (vRank (app k α)) := by
  have hM := trans_vRank cL.ord
  exact isFun_graph (app_t1 k) fun x hx => by
    have hxM : x ∈ vRank lam := hM _ (vRank_mem_vRank cL.ord hα) x hx
    rw [← elem_vRank_eq cL ek hα]
    exact (ek.toElemEmb.preserves hxM (vRank_mem_vRank cL.ord hα)).mp hx

private theorem elem_app_graph_isFun {lam j k α : V} (cL : ClosedRank lam)
    (ej : Elementary (vRank lam) j) (ek : Elementary (vRank lam) k) (hα : α ∈ lam) :
    IsFun (app j (graph (vRank α) (app k))) (vRank (app j α)) (vRank (app j (app k α))) := by
  have hM := trans_vRank cL.ord
  have hkα_lam : app k α ∈ lam := elem_ord_mem_lam cL ek hα
  have hG_mem : graph (vRank α) (app k) ∈ vRank lam := elem_graph_mem_vRank cL ek hα
  have h1 := (elem_isFun_iff_laver hM ej hG_mem
    (vRank_mem_vRank cL.ord hα) (vRank_mem_vRank cL.ord hkα_lam)).mp (elem_graph_isFun cL ek hα)
  rwa [elem_vRank_eq cL ej hα, elem_vRank_eq cL ej hkα_lam] at h1

private theorem elem_app_graph_mono {lam j k α β : V} (cL : ClosedRank lam)
    (ej : Elementary (vRank lam) j) (ek : Elementary (vRank lam) k)
    (hα : α ∈ lam) (hβ : β ∈ lam) (hsub : α ⊆ β) :
    app j (graph (vRank α) (app k)) ⊆ app j (graph (vRank β) (app k)) := by
  have hM := trans_vRank cL.ord
  have hsub_G : graph (vRank α) (app k) ⊆ graph (vRank β) (app k) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_graph (app_t1 k)).mp hz
    exact (op_mem_graph (app_t1 k)).mpr
      ⟨vRank_mono_sub (cL.ord.mem hα) (cL.ord.mem hβ) hsub x hx, rfl⟩
  exact (ej.toElemEmb.sub_iff hM hM
    (elem_graph_mem_vRank cL ek hα) (elem_graph_mem_vRank cL ek hβ)).mp hsub_G

/-- **Theorem 1 (`laverApp_isFun_and_commute`)**:
`laverApp lam j k` is a total function `vRank lam → vRank lam` that agrees with
`app j (graph (vRank α) (app k))` on every `vRank (app j α)` (`α ∈ lam`), and satisfies the
exact Laver application identity `app (laverApp lam j k) (app j x) = app j (app k x)` for all
`x ∈ vRank lam`. -/
theorem laverApp_isFun_and_commute {lam j k : V} (cL : ClosedRank lam)
    (ej : Elementary (vRank lam) j) (ek : Elementary (vRank lam) k) :
    IsFun (laverApp lam j k) (vRank lam) (vRank lam) ∧
    (∀ α, α ∈ lam → ∀ x, x ∈ vRank (app j α) →
      app (laverApp lam j k) x = app (app j (graph (vRank α) (app k))) x) ∧
    (∀ x, x ∈ vRank lam → app (laverApp lam j k) (app j x) = app j (app k x)) := by
  have hM := trans_vRank cL.ord
  have dterm : T₁ (fun α : V => app j (graph (vRank α) (app k))) := by definable
  have hfun : IsFun (laverApp lam j k) (vRank lam) (vRank lam) :=
    isFun_of_rel
      (fun z hz => by
        obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
        obtain ⟨α, hα, rfl⟩ := (mem_repl dterm).mp hu
        have hf := elem_app_graph_isFun cL ej ek hα
        obtain ⟨a, ha, rfl⟩ := hf.mem.mp hzu
        have hjα_lam : app j α ∈ lam := elem_ord_mem_lam cL ej hα
        have hjkα_lam : app j (app k α) ∈ lam := elem_ord_mem_lam cL ej (elem_ord_mem_lam cL ek hα)
        exact ⟨a, vRank_mono_mem cL.ord hjα_lam a ha,
          _, vRank_mono_mem cL.ord hjkα_lam _ (hf.app ha), rfl⟩)
      (fun x hx => by
        obtain ⟨α, hα, hxα⟩ := (mem_vRank_lam_iff cL).mp hx
        have hjα_lam : app j α ∈ lam := elem_ord_mem_lam cL ej hα
        have hjkα_lam : app j (app k α) ∈ lam := elem_ord_mem_lam cL ej (elem_ord_mem_lam cL ek hα)
        have hle : α ⊆ app j α :=
          elem_ord_le_app_laver hM ej (ord_mem_vRank cL.ord hα) (cL.ord.mem hα)
        have hxjα : x ∈ vRank (app j α) :=
          vRank_mono_sub (cL.ord.mem hα) (cL.ord.mem hjα_lam) hle x hxα
        have hf := elem_app_graph_isFun cL ej ek hα
        exact ⟨_, vRank_mono_mem cL.ord hjkα_lam _ (hf.app hxjα),
          mem_un.mpr ⟨app j (graph (vRank α) (app k)), (mem_repl dterm).mpr ⟨α, hα, rfl⟩,
            hf.op_mem.mpr ⟨hxjα, rfl⟩⟩⟩)
      (fun x _ y₁ y₂ hy₁ hy₂ => by
        obtain ⟨u₁, hu₁, hzu₁⟩ := mem_un.mp hy₁
        obtain ⟨α, hα, rfl⟩ := (mem_repl dterm).mp hu₁
        obtain ⟨u₂, hu₂, hzu₂⟩ := mem_un.mp hy₂
        obtain ⟨β, hβ, rfl⟩ := (mem_repl dterm).mp hu₂
        let γ := bin α β
        have hγ : γ ∈ lam := mem_bin_ord_laver cL.ord hα hβ
        have h1 : op x y₁ ∈ app j (graph (vRank γ) (app k)) :=
          elem_app_graph_mono cL ej ek hα hγ (fun _ hz => mem_bin.mpr (.inl hz)) _ hzu₁
        have h2 : op x y₂ ∈ app j (graph (vRank γ) (app k)) :=
          elem_app_graph_mono cL ej ek hβ hγ (fun _ hz => mem_bin.mpr (.inr hz)) _ hzu₂
        have hfγ := elem_app_graph_isFun cL ej ek hγ
        rw [(hfγ.op_mem.mp h1).2, (hfγ.op_mem.mp h2).2])
  have hagree : ∀ α, α ∈ lam → ∀ x, x ∈ vRank (app j α) →
      app (laverApp lam j k) x = app (app j (graph (vRank α) (app k))) x := by
    intro α hα x hx
    have hf := elem_app_graph_isFun cL ej ek hα
    have h1 : op x (app (app j (graph (vRank α) (app k))) x) ∈ laverApp lam j k :=
      mem_un.mpr ⟨app j (graph (vRank α) (app k)), (mem_repl dterm).mpr ⟨α, hα, rfl⟩,
        hf.op_mem.mpr ⟨hx, rfl⟩⟩
    exact (hfun.op_mem.mp h1).2.symm
  have hcomm : ∀ x, x ∈ vRank lam → app (laverApp lam j k) (app j x) = app j (app k x) := by
    intro x hx
    obtain ⟨α, hα, hxα⟩ := (mem_vRank_lam_iff cL).mp hx
    have hkxM : app k x ∈ vRank lam := ek.1.app hx
    have hG_mem : graph (vRank α) (app k) ∈ vRank lam := elem_graph_mem_vRank cL ek hα
    have hmem_G : op x (app k x) ∈ graph (vRank α) (app k) :=
      (op_mem_graph (app_t1 k)).mpr ⟨hxα, rfl⟩
    have hmem_jG : op (app j x) (app j (app k x)) ∈ app j (graph (vRank α) (app k)) :=
      (elem_op_mem_iff_laver hM ej hx hkxM hG_mem).mp hmem_G
    have hmem_L : op (app j x) (app j (app k x)) ∈ laverApp lam j k :=
      mem_un.mpr ⟨app j (graph (vRank α) (app k)), (mem_repl dterm).mpr ⟨α, hα, rfl⟩, hmem_jG⟩
    exact (hfun.op_mem.mp hmem_L).2.symm
  exact ⟨hfun, hagree, hcomm⟩

/-! ## Section 2: Full Elementarity Closure `Elementary (vRank lam) (laverApp lam j k)` -/

private def extractSome {ι : Type} :
    (k : Nat) → (Fin k → Option ι) → Σ m : Nat, (Fin m → ι) × (Fin k → Option (Fin m))
  | 0, _ => ⟨0, Fin.elim0, Fin.elim0⟩
  | k + 1, g =>
      let ⟨m', iv, mp⟩ := extractSome k (fun i => g ⟨i.val, by omega⟩)
      match g ⟨k, Nat.lt_succ_self k⟩ with
      | none =>
          ⟨m', iv, fun i => if hi : i.val < k then mp ⟨i.val, hi⟩ else none⟩
      | some x =>
          ⟨m' + 1,
           fun j => if hj : j.val < m' then iv ⟨j.val, hj⟩ else x,
           fun i =>
             if hi : i.val < k then (mp ⟨i.val, hi⟩).map (fun j => ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
             else some ⟨m', Nat.lt_succ_self m'⟩⟩

private theorem extractSome_spec {ι : Type} :
    ∀ (k : Nat) (g : Fin k → Option ι) (i : Fin k),
      ((extractSome k g).2.2 i).map (extractSome k g).2.1 = g i
  | 0, _, i => Fin.elim0 i
  | k + 1, g, i => by
      have ih := extractSome_spec k (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      dsimp only [extractSome]
      generalize hlast : g ⟨k, Nat.lt_succ_self k⟩ = last
      cases last with
      | none =>
          dsimp only
          by_cases hi : i.val < k
          · rw [dif_pos hi]; exact ih ⟨i.val, hi⟩
          · rw [dif_neg hi]
            have heq : i = ⟨k, Nat.lt_succ_self k⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
            rw [heq]; exact hlast.symm
      | some x =>
          dsimp only
          by_cases hi : i.val < k
          · rw [dif_pos hi]
            have h1 := ih ⟨i.val, hi⟩
            cases hm : (extractSome k (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).2.2 ⟨i.val, hi⟩ with
            | none => rw [hm] at h1; exact h1
            | some j =>
                rw [hm] at h1
                dsimp only [Option.map] at h1 ⊢
                rw [dif_pos j.isLt]; exact h1
          · rw [dif_neg hi]
            dsimp only [Option.map]
            rw [dif_neg (Nat.lt_irrefl _)]
            have heq : i = ⟨k, Nat.lt_succ_self k⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
            rw [heq]; exact hlast.symm

private def mapVarFormula {α β : Type} (r : α → β) : Formula α → Formula β
  | .eq x y => .eq (r x) (r y)
  | .mem x y => .mem (r x) (r y)
  | .neg p => .neg (mapVarFormula r p)
  | .and p q => .and (mapVarFormula r p) (mapVarFormula r q)
  | .all p => .all (mapVarFormula (Option.map r) p)

private theorem mapVarFormula_sat {α β : Type} (r : α → β) (f : Formula α) :
    ∀ (M : V) (w : β → V), (mapVarFormula r f).sat M w ↔ f.sat M (w ∘ r) := by
  induction f generalizing β with
  | eq x y => intro M w; rfl
  | mem x y => intro M w; rfl
  | neg p ih => intro M w; exact not_congr (ih r M w)
  | and p q ihp ihq => intro M w; exact and_congr (ihp r M w) (ihq r M w)
  | all p ih =>
      intro M w
      apply forall_congr'; intro x; apply forall_congr'; intro _
      have hcmp : extendEnv w x ∘ Option.map r = extendEnv (w ∘ r) x := by
        funext o; cases o <;> rfl
      rw [ih (Option.map r) M (extendEnv w x), hcmp]

private theorem formula_sat_pullback_fin {ι : Type} :
    ∀ (φ : Formula ι), ∃ (n : Nat) (ψ : Formula (Fin n)) (idx : Fin n → ι),
      ∀ (M : V) (v : ι → V), φ.sat M v ↔ ψ.sat M (fun i => v (idx i))
  | .eq i j =>
      ⟨2, .eq ⟨0, by omega⟩ ⟨1, by omega⟩, fun k => if k.val = 0 then i else j,
       fun _ _ => Iff.rfl⟩
  | .mem i j =>
      ⟨2, .mem ⟨0, by omega⟩ ⟨1, by omega⟩, fun k => if k.val = 0 then i else j,
       fun _ _ => Iff.rfl⟩
  | .neg a => by
      obtain ⟨n, ψ, idx, h⟩ := formula_sat_pullback_fin a
      exact ⟨n, .neg ψ, idx, fun M v => not_congr (h M v)⟩
  | .and a b => by
      obtain ⟨n1, ψ1, idx1, h1⟩ := formula_sat_pullback_fin a
      obtain ⟨n2, ψ2, idx2, h2⟩ := formula_sat_pullback_fin b
      let r1 : Fin n1 → Fin (n1 + n2) := fun i => ⟨i.val, by omega⟩
      let r2 : Fin n2 → Fin (n1 + n2) := fun j => ⟨n1 + j.val, by omega⟩
      let idx : Fin (n1 + n2) → ι := fun k =>
        if h : k.val < n1 then idx1 ⟨k.val, h⟩ else idx2 ⟨k.val - n1, by omega⟩
      refine ⟨n1 + n2, .and (mapVarFormula r1 ψ1) (mapVarFormula r2 ψ2), idx, fun M v => ?_⟩
      change (a.sat M v ∧ b.sat M v) ↔
        ((mapVarFormula r1 ψ1).sat M (fun i => v (idx i)) ∧
         (mapVarFormula r2 ψ2).sat M (fun i => v (idx i)))
      rw [h1 M v, h2 M v, mapVarFormula_sat r1 ψ1 M, mapVarFormula_sat r2 ψ2 M]
      have c1 : ((fun i => v (idx i)) ∘ r1) = fun i => v (idx1 i) := by
        funext i; dsimp only [Function.comp, r1, idx]; simp [i.isLt]
      have c2 : ((fun i => v (idx i)) ∘ r2) = fun j => v (idx2 j) := by
        funext j; dsimp only [Function.comp, r2, idx]
        have hlt : ¬ (n1 + j.val < n1) := by omega
        simp [hlt]
      rw [c1, c2]
  | .all a => by
      obtain ⟨n, ψ, idx, h⟩ := formula_sat_pullback_fin a
      let ex := extractSome n idx
      refine ⟨ex.1, .all (mapVarFormula ex.2.2 ψ), ex.2.1, fun M v => ?_⟩
      change (∀ x, x ∈ M → a.sat M (extendEnv v x)) ↔
        (∀ x, x ∈ M → (mapVarFormula ex.2.2 ψ).sat M (extendEnv (fun j => v (ex.2.1 j)) x))
      apply forall_congr'; intro x; apply forall_congr'; intro _
      rw [h M (extendEnv v x), mapVarFormula_sat ex.2.2 ψ M]
      have hcmp : extendEnv (fun j => v (ex.2.1 j)) x ∘ ex.2.2 =
          fun i => extendEnv v x (idx i) := by
        funext i
        have hi := extractSome_spec n idx i
        cases hmp : ex.2.2 i with
        | none =>
            rw [hmp] at hi
            dsimp only [Option.map] at hi
            dsimp only [Function.comp]; rw [hmp, ← hi]; rfl
        | some j =>
            rw [hmp] at hi
            dsimp only [Option.map] at hi
            dsimp only [Function.comp]; rw [hmp, ← hi]; rfl
      rw [hcmp]

private theorem exists_ord_covering_fin {lam : V} (cL : ClosedRank lam) :
    ∀ (n : Nat) (u : Fin n → V), (∀ i, u i ∈ vRank lam) →
      ∃ α, α ∈ lam ∧ ∀ i, u i ∈ vRank α
  | 0, _, _ => ⟨∅, cL.ord.mem_trans cL.omega_mem empty_mem_omega, fun i => Fin.elim0 i⟩
  | n + 1, u, hu => by
      obtain ⟨α, hα, hcover⟩ :=
        exists_ord_covering_fin cL n (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hu _)
      obtain ⟨β, hβ, hlast⟩ := (mem_vRank_lam_iff cL).mp (hu ⟨n, Nat.lt_succ_self n⟩)
      let γ := bin α β
      have hγ : γ ∈ lam := mem_bin_ord_laver cL.ord hα hβ
      refine ⟨γ, hγ, fun i => ?_⟩
      by_cases hi : i.val < n
      · exact vRank_mono_sub (cL.ord.mem hα) (cL.ord.mem hγ)
          (fun _ hz => mem_bin.mpr (.inl hz)) _ (hcover ⟨i.val, hi⟩)
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
        subst heq
        exact vRank_mono_sub (cL.ord.mem hβ) (cL.ord.mem hγ)
          (fun _ hz => mem_bin.mpr (.inr hz)) _ hlast

private theorem formula_sat_up {α : Type} :
    ∀ (p : Formula α) {Γ : Ctx V}
      (vs : α → V → Γ.I → V) (_dvs : ∀ a, UT (TransSet (V := V)) Γ (vs a)),
      UP (TransSet (V := V)) Γ (fun M i => p.sat M (fun a => vs a M i))
  | .eq a b, _, _, dvs => UP.eq (dvs a) (dvs b)
  | .mem a b, _, _, dvs => UP.mem (dvs a) (dvs b)
  | .neg q, _, vs, dvs => UP.neg (formula_sat_up q vs dvs)
  | .and q1 q2, _, vs, dvs => UP.and (formula_sat_up q1 vs dvs) (formula_sat_up q2 vs dvs)
  | .all q, Γ, vs, dvs =>
      UP.all (formula_sat_up q (Γ := Γ.more)
        (fun o M i => match o with
          | none => i.2
          | some a => vs a M i.1)
        (fun o => match o with
          | none => UT.last
          | some a => (dvs a).old))

private theorem wrap_xy_up {n : Nat} (ψ : Formula (Fin n)) :
    ∀ (rem : Nat) {Γ : Ctx V}
      (g a : V → Γ.I → V)
      (_dg : UT (TransSet (V := V)) Γ g)
      (_da : UT (TransSet (V := V)) Γ a)
      (xs ys : Fin n → V → Γ.I → V)
      (_dxs : ∀ k, UT (TransSet (V := V)) Γ (xs k))
      (_dys : ∀ k, UT (TransSet (V := V)) Γ (ys k)),
      UP (TransSet (V := V)) Γ (fun M i =>
        ∀ (x : Fin rem → V), (∀ k, x k ∈ a M i) →
        ∀ (y : Fin rem → V), (∀ k, op (x k) (y k) ∈ g M i) →
          (ψ.sat M (fun j => if h : j.val < rem then x ⟨j.val, h⟩ else xs j M i) ↔
           ψ.sat M (fun j => if h : j.val < rem then y ⟨j.val, h⟩ else ys j M i)))
  | 0, _, _, _, _, _, xs, ys, dxs, dys => by
      refine UP.congr (UP.iff (formula_sat_up ψ xs dxs) (formula_sat_up ψ ys dys)) ?_
      intro M _ i _
      constructor
      · intro h x _ y _
        have hx : (fun j : Fin n => if h : j.val < 0 then x ⟨j.val, h⟩ else xs j M i) =
            fun j => xs j M i := by funext j; simp
        have hy : (fun j : Fin n => if h : j.val < 0 then y ⟨j.val, h⟩ else ys j M i) =
            fun j => ys j M i := by funext j; simp
        rw [hx, hy]; exact h
      · intro h
        have h' := h Fin.elim0 (fun k => Fin.elim0 k) Fin.elim0 (fun k => Fin.elim0 k)
        have hx : (fun j : Fin n => if h : j.val < 0 then Fin.elim0 ⟨j.val, h⟩ else xs j M i) =
            fun j => xs j M i := by funext j; simp
        have hy : (fun j : Fin n => if h : j.val < 0 then Fin.elim0 ⟨j.val, h⟩ else ys j M i) =
            fun j => ys j M i := by funext j; simp
        rwa [hx, hy] at h'
  | rem + 1, Γ, g, a, dg, da, xs, ys, dxs, dys => by
      have hC : ∀ K, TransSet (V := V) K → TransSet (V := V) K := fun _ h => h
      let xs1 : Fin n → V → (Γ.I × V) × V → V := fun j M p =>
        if j.val = rem then p.1.2 else xs j M p.1.1
      let ys1 : Fin n → V → (Γ.I × V) × V → V := fun j M p =>
        if j.val = rem then p.2 else ys j M p.1.1
      have dxs1 : ∀ j, UT (TransSet (V := V)) Γ.more.more (xs1 j) := fun j => by
        dsimp only [xs1]
        by_cases hj : j.val = rem
        · simp only [hj, ↓reduceIte]; exact UT.last.old
        · simp only [hj, ↓reduceIte]; exact (dxs j).old.old
      have dys1 : ∀ j, UT (TransSet (V := V)) Γ.more.more (ys1 j) := fun j => by
        dsimp only [ys1]
        by_cases hj : j.val = rem
        · simp only [hj, ↓reduceIte]; exact UT.last
        · simp only [hj, ↓reduceIte]; exact (dys j).old.old
      have hinner := wrap_xy_up ψ rem (Γ := Γ.more.more)
        (fun M p => g M p.1.1) (fun M p => a M p.1.1)
        dg.old.old da.old.old xs1 ys1 dxs1 dys1
      have hop : UP (TransSet (V := V)) Γ.more.more
          (fun M (p : (Γ.I × V) × V) => op p.1.2 p.2 ∈ g M p.1.1) :=
        UP.opMem hC UT.last.old UT.last dg.old.old
      have hmid : UP (TransSet (V := V)) Γ.more
          (fun M (p : Γ.I × V) => ∀ y, y ∈ M → op p.2 y ∈ g M p.1 →
            ∀ (x : Fin rem → V), (∀ k, x k ∈ a M p.1) →
              ∀ (y' : Fin rem → V), (∀ k, op (x k) (y' k) ∈ g M p.1) →
                ((ψ.sat M fun j => if h : j.val < rem then x ⟨j.val, h⟩ else xs1 j M (p, y)) ↔
                  ψ.sat M fun j => if h : j.val < rem then y' ⟨j.val, h⟩ else ys1 j M (p, y))) :=
        UP.all (UP.imp hop hinner)
      have houter : UP (TransSet (V := V)) Γ
          (fun M i => ∀ x, x ∈ M → x ∈ a M i → ∀ y, y ∈ M → op x y ∈ g M i →
            ∀ (xs' : Fin rem → V), (∀ k, xs' k ∈ a M i) →
              ∀ (ys' : Fin rem → V), (∀ k, op (xs' k) (ys' k) ∈ g M i) →
                ((ψ.sat M fun j => if h : j.val < rem then xs' ⟨j.val, h⟩ else xs1 j M ((i, x), y)) ↔
                  ψ.sat M fun j => if h : j.val < rem then ys' ⟨j.val, h⟩ else ys1 j M ((i, x), y))) :=
        UP.all (UP.imp (UP.mem UT.last da.old) hmid)
      refine UP.congr houter ?_
      intro M hM i hi
      constructor
      · intro h x hx y hy
        have hxM : x ⟨rem, Nat.lt_succ_self rem⟩ ∈ M :=
          hM _ (da.inM hM hi) _ (hx ⟨rem, Nat.lt_succ_self rem⟩)
        have hstep := h (x ⟨rem, Nat.lt_succ_self rem⟩) hxM (hx ⟨rem, Nat.lt_succ_self rem⟩)
          (y ⟨rem, Nat.lt_succ_self rem⟩) (by
            have hpair := hy ⟨rem, Nat.lt_succ_self rem⟩
            have hopM := hM _ (dg.inM hM hi) _ hpair
            have hup2 : up (x ⟨rem, Nat.lt_succ_self rem⟩) (y ⟨rem, Nat.lt_succ_self rem⟩) ∈ M :=
              hM _ hopM _ (mem_up.mpr (.inr rfl))
            exact hM _ hup2 _ (mem_up.mpr (.inr rfl)))
          (hy ⟨rem, Nat.lt_succ_self rem⟩)
          (fun k => x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
          (fun k => hx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
          (fun k => y ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
          (fun k => hy ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        have hxe : (fun j : Fin n =>
            if h : j.val < rem then x ⟨j.val, Nat.lt_succ_of_lt h⟩
            else xs1 j M ((i, x ⟨rem, Nat.lt_succ_self rem⟩), y ⟨rem, Nat.lt_succ_self rem⟩)) =
            fun j : Fin n => if h : j.val < rem + 1 then x ⟨j.val, h⟩ else xs j M i := by
          funext j; dsimp only [xs1]
          by_cases hlt : j.val < rem
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · by_cases heq : j.val = rem
            · simp [heq]
            · simp [hlt, heq, show ¬ (j.val < rem + 1) by omega]
        have hye : (fun j : Fin n =>
            if h : j.val < rem then y ⟨j.val, Nat.lt_succ_of_lt h⟩
            else ys1 j M ((i, x ⟨rem, Nat.lt_succ_self rem⟩), y ⟨rem, Nat.lt_succ_self rem⟩)) =
            fun j : Fin n => if h : j.val < rem + 1 then y ⟨j.val, h⟩ else ys j M i := by
          funext j; dsimp only [ys1]
          by_cases hlt : j.val < rem
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · by_cases heq : j.val = rem
            · simp [heq]
            · simp [hlt, heq, show ¬ (j.val < rem + 1) by omega]
        rwa [hxe, hye] at hstep
      · intro h xr _ hxr yr _ hpair x' hx' y' hy'
        let xext : Fin (rem + 1) → V := fun k =>
          if hk : k.val < rem then x' ⟨k.val, hk⟩ else xr
        let yext : Fin (rem + 1) → V := fun k =>
          if hk : k.val < rem then y' ⟨k.val, hk⟩ else yr
        have hxext : ∀ k, xext k ∈ a M i := fun k => by
          dsimp only [xext]; by_cases hk : k.val < rem
          · rw [dif_pos hk]; exact hx' ⟨k.val, hk⟩
          · rw [dif_neg hk]; exact hxr
        have hyext : ∀ k, op (xext k) (yext k) ∈ g M i := fun k => by
          dsimp only [xext, yext]; by_cases hk : k.val < rem
          · rw [dif_pos hk, dif_pos hk]; exact hy' ⟨k.val, hk⟩
          · rw [dif_neg hk, dif_neg hk]; exact hpair
        have hstep := h xext hxext yext hyext
        have hxe : (fun j : Fin n => if h : j.val < rem + 1 then xext ⟨j.val, h⟩ else xs j M i) =
            fun j : Fin n => if h : j.val < rem then x' ⟨j.val, h⟩
              else xs1 j M ((i, xr), yr) := by
          funext j; dsimp only [xext, xs1]
          by_cases hlt : j.val < rem
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · by_cases heq : j.val = rem
            · simp [heq]
            · simp [hlt, heq, show ¬ (j.val < rem + 1) by omega]
        have hye : (fun j : Fin n => if h : j.val < rem + 1 then yext ⟨j.val, h⟩ else ys j M i) =
            fun j : Fin n => if h : j.val < rem then y' ⟨j.val, h⟩
              else ys1 j M ((i, xr), yr) := by
          funext j; dsimp only [yext, ys1]
          by_cases hlt : j.val < rem
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · by_cases heq : j.val = rem
            · simp [heq]
            · simp [hlt, heq, show ¬ (j.val < rem + 1) by omega]
        rwa [hxe, hye] at hstep

private theorem formula_to_wrapped_equiv {n : Nat} (ψ : Formula (Fin n)) :
    ∃ (Φ : Formula Bool), ∀ (M f A : V), TransSet M → f ∈ M → A ∈ M →
      (Φ.sat M (env2 f A) ↔
        ∀ (x : Fin n → V), (∀ i, x i ∈ A) →
          ∀ (y : Fin n → V), (∀ i, op (x i) (y i) ∈ f) →
            (ψ.sat M x ↔ ψ.sat M y)) := by
  have hUP := wrap_xy_up ψ n
    (Γ := (Ctx.nil V).more.more)
    (fun _ i => i.1.2) (fun _ i => i.2) UT.last.old UT.last
    (fun _ _ i => i.2) (fun _ _ i => i.2)
    (fun _ => UT.last) (fun _ => UT.last)
  let vU : (Ctx.nil V).more.more.I → Bool → V := fun i o => if o then i.1.2 else i.2
  have hnU : NamesU vU := ⟨fun w hw => by
    rcases hw with rfl | ⟨w', hw', rfl⟩
    · exact ⟨false, fun _ => rfl⟩
    · rcases hw' with rfl | ⟨_, hfalse, _⟩
      · exact ⟨true, fun _ => rfl⟩
      · exact False.elim hfalse⟩
  obtain ⟨Φ, hΦ⟩ := hUP.compile hnU
  refine ⟨Φ, fun M f A hM hf hA => ?_⟩
  have hiM : InM M (Γ := (Ctx.nil V).more.more) (((), f), A) :=
    ((InM.nil M ()).more hf).more hA
  have hv_eq : vU (((), f), A) = env2 f A := by funext o; cases o <;> rfl
  rw [← hv_eq, hΦ M hM (((), f), A) hiM]
  constructor
  · intro h x hx y hy
    have h' := h x hx y hy
    have hxe : (fun j : Fin n => if h : j.val < n then x ⟨j.val, h⟩ else A) = x := by
      funext j; simp [j.isLt]
    have hye : (fun j : Fin n => if h : j.val < n then y ⟨j.val, h⟩ else A) = y := by
      funext j; simp [j.isLt]
    rwa [hxe, hye] at h'
  · intro h x hx y hy
    have hxe : (fun j : Fin n => if h : j.val < n then x ⟨j.val, h⟩ else A) = x := by
      funext j; simp [j.isLt]
    have hye : (fun j : Fin n => if h : j.val < n then y ⟨j.val, h⟩ else A) = y := by
      funext j; simp [j.isLt]
    rw [hxe, hye]; exact h x hx y hy

/-- **Theorem 2 (`laverApp_elementary`)**:
For any `ClosedRank lam` and `Elementary (vRank lam)` embeddings `j, k`, the Laver application
`laverApp lam j k` is itself an elementary embedding `Elementary (vRank lam) (laverApp lam j k)`. -/
theorem laverApp_elementary {lam j k : V} (cL : ClosedRank lam)
    (ej : Elementary (vRank lam) j) (ek : Elementary (vRank lam) k) :
    Elementary (vRank lam) (laverApp lam j k) := by
  have hM := trans_vRank cL.ord
  obtain ⟨hfun, hagree, _⟩ := laverApp_isFun_and_commute cL ej ek
  refine ⟨hfun, fun {ι} φ v hv => ?_⟩
  obtain ⟨n, ψ, idx, hpb⟩ := formula_sat_pullback_fin (V := V) φ
  let u : Fin n → V := fun i => v (idx i)
  have huM : ∀ i, u i ∈ vRank lam := fun i => hv (idx i)
  obtain ⟨α, hα, huα⟩ := exists_ord_covering_fin cL n u huM
  have hG_mem : graph (vRank α) (app k) ∈ vRank lam := elem_graph_mem_vRank cL ek hα
  have hvα_mem : vRank α ∈ vRank lam := vRank_mem_vRank cL.ord hα
  obtain ⟨Φ, hΦ⟩ := formula_to_wrapped_equiv (V := V) ψ
  have hsat_src : Φ.sat (vRank lam) (env2 (graph (vRank α) (app k)) (vRank α)) := by
    refine (hΦ (vRank lam) _ _ hM hG_mem hvα_mem).mpr fun x hx y hy => ?_
    have hy_eq : y = fun i => app k (x i) := by
      funext i; exact ((op_mem_graph (app_t1 k)).mp (hy i)).2
    subst hy_eq
    exact ek.2 ψ x (fun i => hM _ hvα_mem _ (hx i))
  have hsat_dst : Φ.sat (vRank lam) (env2 (app j (graph (vRank α) (app k))) (app j (vRank α))) := by
    have h := (ej.2 Φ (env2 (graph (vRank α) (app k)) (vRank α)) (env2_in hG_mem hvα_mem)).mp hsat_src
    have heq : (fun i => app j (env2 (graph (vRank α) (app k)) (vRank α) i)) =
        env2 (app j (graph (vRank α) (app k))) (app j (vRank α)) := by
      funext b; cases b <;> rfl
    rwa [heq] at h
  have hdst_iff := (hΦ (vRank lam) _ _ hM (ej.1.app hG_mem) (ej.1.app hvα_mem)).mp hsat_dst
  have hjα_lam : app j α ∈ lam := elem_ord_mem_lam cL ej hα
  have hle : α ⊆ app j α :=
    elem_ord_le_app_laver hM ej (ord_mem_vRank cL.ord hα) (cL.ord.mem hα)
  have hu_jα : ∀ i, u i ∈ app j (vRank α) := by
    intro i; rw [elem_vRank_eq cL ej hα]
    exact vRank_mono_sub (cL.ord.mem hα) (cL.ord.mem hjα_lam) hle _ (huα i)
  have hpair : ∀ i, op (u i) (app (laverApp lam j k) (u i)) ∈ app j (graph (vRank α) (app k)) := by
    intro i
    have h1 := hu_jα i; rw [elem_vRank_eq cL ej hα] at h1
    have heq := hagree α hα (u i) h1
    have hf := elem_app_graph_isFun cL ej ek hα
    exact hf.op_mem.mpr ⟨h1, heq⟩
  have hres := hdst_iff u hu_jα (fun i => app (laverApp lam j k) (u i)) hpair
  rw [hpb (vRank lam) v, hpb (vRank lam) (fun i => app (laverApp lam j k) (v i))]
  exact hres

/-! ## Section 3: Critical-Point Pushforward, Strict Irreflexivity, Left-Distributivity, &
    Non-Associativity Cliff -/

/-- **Theorem 3 (`laverApp_crit`)**:
If `CriticalAt k c` (`c ∈ lam`), then `CriticalAt (laverApp lam j k) (app j c)`. -/
theorem laverApp_crit {lam j k c : V} (cL : ClosedRank lam)
    (ej : Elementary (vRank lam) j) (ek : Elementary (vRank lam) k)
    (hc : CriticalAt k c) (hc_lam : c ∈ lam) :
    CriticalAt (laverApp lam j k) (app j c) := by
  have hM := trans_vRank cL.ord
  obtain ⟨hfun, _, hcomm⟩ := laverApp_isFun_and_commute cL ej ek
  have hcM : c ∈ vRank lam := ord_mem_vRank cL.ord hc_lam
  have hojc : Ord (app j c) := (ej.toElemEmb.ord_iff hM hM hcM).mp hc.1
  have hne : app (laverApp lam j k) (app j c) ≠ app j c := by
    rw [hcomm c hcM]
    intro heq
    have hkcM : app k c ∈ vRank lam := ek.1.app hcM
    exact hc.2.1 ((ej.toElemEmb.injective hkcM hcM).mpr heq)
  have hfix : ∀ x, x ∈ app j c → app (laverApp lam j k) x = x := by
    have hsc_lam : succ c ∈ lam := cL.limit c hc_lam
    have hG_mem : graph (vRank (succ c)) (app k) ∈ vRank lam := elem_graph_mem_vRank cL ek hsc_lam
    have hC : ∀ K, TransSet (V := V) K → TransSet (V := V) K := fun _ h => h
    have hUP : UP (TransSet (V := V)) (Ctx.nil V).more.more
        (fun _ i => ∀ x, x ∈ i.1.2 → op x x ∈ i.2) :=
      UP.ball hC UT.last.old (UP.opMem hC UT.last UT.last UT.last.old)
    let vU : (Ctx.nil V).more.more.I → Bool → V := fun i o => if o then i.1.2 else i.2
    have hnU : NamesU vU := ⟨fun w hw => by
      rcases hw with rfl | ⟨w', hw', rfl⟩
      · exact ⟨false, fun _ => rfl⟩
      · rcases hw' with rfl | ⟨_, hfalse, _⟩
        · exact ⟨true, fun _ => rfl⟩
        · exact False.elim hfalse⟩
    obtain ⟨φ, hφ⟩ := hUP.compile hnU
    have hsat_src : ∀ x, x ∈ c → op x x ∈ graph (vRank (succ c)) (app k) := by
      intro x hx
      have hx_in : x ∈ vRank (succ c) :=
        ord_mem_vRank (cL.ord.mem hsc_lam) (mem_succ.mpr (.inl hx))
      exact (op_mem_graph (app_t1 k)).mpr ⟨hx_in, (hc.2.2 x hx).symm⟩
    have hiM : InM (vRank lam) (Γ := (Ctx.nil V).more.more)
        (((), c), graph (vRank (succ c)) (app k)) :=
      ((InM.nil _ ()).more hcM).more hG_mem
    have hiN : InM (vRank lam) (Γ := (Ctx.nil V).more.more)
        (((), app j c), app j (graph (vRank (succ c)) (app k))) :=
      ((InM.nil _ ()).more (ej.1.app hcM)).more (ej.1.app hG_mem)
    have hvM : ∀ o : Bool, vU (((), c), graph (vRank (succ c)) (app k)) o ∈ vRank lam
      | true => hcM
      | false => hG_mem
    have hfun_eq : (fun o => app j (vU (((), c), graph (vRank (succ c)) (app k)) o)) =
        vU (((), app j c), app j (graph (vRank (succ c)) (app k))) := by
      funext o; cases o <;> rfl
    have hsat_dst : ∀ x, x ∈ app j c → op x x ∈ app j (graph (vRank (succ c)) (app k)) := by
      have h := (ej.2 φ _ hvM).mp ((hφ _ hM _ hiM).mpr hsat_src)
      rw [hfun_eq] at h
      exact (hφ _ hM _ hiN).mp h
    have dterm : T₁ (fun α : V => app j (graph (vRank α) (app k))) := by definable
    intro x hx
    have hmem : op x x ∈ laverApp lam j k :=
      mem_un.mpr ⟨app j (graph (vRank (succ c)) (app k)), (mem_repl dterm).mpr ⟨succ c, hsc_lam, rfl⟩,
        hsat_dst x hx⟩
    exact (hfun.op_mem.mp hmem).2.symm
  exact ⟨hojc, hne, hfix⟩

/-- **Theorem 4 (`laverApp_self_strict_crit_increase`)**:
For any `Elementary (vRank lam) j` with `CriticalAt j c` (`c ∈ lam`),
`laverApp lam j j` has strictly larger critical point `app j c ∋ c`, hence `laverApp lam j j ≠ j`. -/
theorem laverApp_self_strict_crit_increase {lam j c : V} (cL : ClosedRank lam)
    (ej : Elementary (vRank lam) j) (hc : CriticalAt j c) (hc_lam : c ∈ lam) :
    CriticalAt (laverApp lam j j) (app j c) ∧ c ∈ app j c ∧ laverApp lam j j ≠ j := by
  have hM := trans_vRank cL.ord
  have hcrit := laverApp_crit cL ej ej hc hc_lam
  have hlt : c ∈ app j c := elemEmb_ord_crit_lt_app hM hM ej.toElemEmb (ord_mem_vRank cL.ord hc_lam) hc
  have hne : laverApp lam j j ≠ j := by
    intro heq
    have h1 : app (laverApp lam j j) c = c := hcrit.2.2 c hlt
    rw [heq] at h1
    exact hc.2.1 h1
  exact ⟨hcrit, hlt, hne⟩

private theorem graph_laverApp_eq {lam j k α : V} (cL : ClosedRank lam)
    (ej : Elementary (vRank lam) j) (ek : Elementary (vRank lam) k) (hα : α ∈ lam) :
    graph (vRank (app j α)) (app (laverApp lam j k)) = app j (graph (vRank α) (app k)) := by
  obtain ⟨_, hagree, _⟩ := laverApp_isFun_and_commute cL ej ek
  have hf := elem_app_graph_isFun cL ej ek hα
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := (mem_graph (app_t1 (laverApp lam j k))).mp hz
    rw [hagree α hα x hx]
    exact hf.op_mem.mpr ⟨hx, rfl⟩
  · intro hz
    obtain ⟨x, hx, rfl⟩ := hf.mem.mp hz
    have heq : app (laverApp lam j k) x = app (app j (graph (vRank α) (app k))) x :=
      hagree α hα x hx
    exact (op_mem_graph (app_t1 (laverApp lam j k))).mpr ⟨hx, heq.symm⟩

/-- **Theorem 5 (`laverApp_left_distributive`) — EXACT LAVER LEFT-DISTRIBUTIVITY**:
For any three `Elementary (vRank lam)` embeddings `j, k, m`,
`laverApp lam j (laverApp lam k m) = laverApp lam (laverApp lam j k) (laverApp lam j m)`. -/
theorem laverApp_left_distributive {lam j k m : V} (cL : ClosedRank lam)
    (ej : Elementary (vRank lam) j)
    (ek : Elementary (vRank lam) k)
    (em : Elementary (vRank lam) m) :
    laverApp lam j (laverApp lam k m) = laverApp lam (laverApp lam j k) (laverApp lam j m) := by
  have hM := trans_vRank cL.ord
  have ek_m : Elementary (vRank lam) (laverApp lam k m) := laverApp_elementary cL ek em
  have ej_k : Elementary (vRank lam) (laverApp lam j k) := laverApp_elementary cL ej ek
  have ej_m : Elementary (vRank lam) (laverApp lam j m) := laverApp_elementary cL ej em
  obtain ⟨_, _, hcomm_jk⟩ := laverApp_isFun_and_commute cL ej ek
  have dL : T₁ (fun α : V => app j (graph (vRank α) (app (laverApp lam k m)))) := by definable
  have dR : T₁ (fun α : V => app (laverApp lam j k) (graph (vRank α) (app (laverApp lam j m)))) := by
    definable
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
    obtain ⟨β, hβ, rfl⟩ := (mem_repl dL).mp hu
    have hle_k : β ⊆ app k β :=
      elem_ord_le_app_laver hM ek (ord_mem_vRank cL.ord hβ) (cL.ord.mem hβ)
    have hG_sub : graph (vRank β) (app (laverApp lam k m)) ⊆
        graph (vRank (app k β)) (app (laverApp lam k m)) := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := (mem_graph (app_t1 (laverApp lam k m))).mp hw
      exact (op_mem_graph (app_t1 (laverApp lam k m))).mpr
        ⟨vRank_mono_sub (cL.ord.mem hβ)
          (cL.ord.mem (elem_ord_mem_lam cL ek hβ)) hle_k x hx, rfl⟩
    have hz1 : z ∈ app j (graph (vRank (app k β)) (app (laverApp lam k m))) :=
      (ej.toElemEmb.sub_iff hM hM
        (elem_graph_mem_vRank cL ek_m hβ)
        (elem_graph_mem_vRank cL ek_m (elem_ord_mem_lam cL ek hβ))).mp hG_sub z hzu
    rw [graph_laverApp_eq cL ek em hβ] at hz1
    have hm_mem : graph (vRank β) (app m) ∈ vRank lam := elem_graph_mem_vRank cL em hβ
    rw [← hcomm_jk _ hm_mem, ← graph_laverApp_eq cL ej em hβ] at hz1
    exact mem_un.mpr ⟨app (laverApp lam j k) (graph (vRank (app j β)) (app (laverApp lam j m))),
      (mem_repl dR).mpr ⟨app j β, elem_ord_mem_lam cL ej hβ, rfl⟩, hz1⟩
  · intro hz
    obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
    obtain ⟨β, hβ, rfl⟩ := (mem_repl dR).mp hu
    have hle_j : β ⊆ app j β :=
      elem_ord_le_app_laver hM ej (ord_mem_vRank cL.ord hβ) (cL.ord.mem hβ)
    have hG_sub : graph (vRank β) (app (laverApp lam j m)) ⊆
        graph (vRank (app j β)) (app (laverApp lam j m)) := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := (mem_graph (app_t1 (laverApp lam j m))).mp hw
      exact (op_mem_graph (app_t1 (laverApp lam j m))).mpr
        ⟨vRank_mono_sub (cL.ord.mem hβ)
          (cL.ord.mem (elem_ord_mem_lam cL ej hβ)) hle_j x hx, rfl⟩
    have hz1 : z ∈ app (laverApp lam j k) (graph (vRank (app j β)) (app (laverApp lam j m))) :=
      (ej_k.toElemEmb.sub_iff hM hM
        (elem_graph_mem_vRank cL ej_m hβ)
        (elem_graph_mem_vRank cL ej_m (elem_ord_mem_lam cL ej hβ))).mp hG_sub z hzu
    rw [graph_laverApp_eq cL ej em hβ] at hz1
    have hm_mem : graph (vRank β) (app m) ∈ vRank lam := elem_graph_mem_vRank cL em hβ
    rw [hcomm_jk _ hm_mem, ← graph_laverApp_eq cL ek em hβ] at hz1
    exact mem_un.mpr ⟨app j (graph (vRank (app k β)) (app (laverApp lam k m))),
      (mem_repl dL).mpr ⟨app k β, elem_ord_mem_lam cL ek hβ, rfl⟩, hz1⟩

/-- **Theorem 6 (`laverApp_non_associative`) — Pure-`ZF` Non-Associativity Cliff**:
For any `Elementary (vRank lam) j` with `CriticalAt j c` (`c ∈ lam`),
`laverApp lam (laverApp lam j j) j ≠ laverApp lam j (laverApp lam j j)`. -/
theorem laverApp_non_associative {lam j c : V} (cL : ClosedRank lam)
    (ej : Elementary (vRank lam) j) (hc : CriticalAt j c) (hc_lam : c ∈ lam) :
    laverApp lam (laverApp lam j j) j ≠ laverApp lam j (laverApp lam j j) := by
  have hM := trans_vRank cL.ord
  let j1 := laverApp lam j j
  have ej1 : Elementary (vRank lam) j1 := laverApp_elementary cL ej ej
  have hcrit1 : CriticalAt j1 (app j c) := laverApp_crit cL ej ej hc hc_lam
  have hcrit_rhs : CriticalAt (laverApp lam j j1) (app j (app j c)) :=
    laverApp_crit cL ej ej1 hcrit1 (elem_ord_mem_lam cL ej hc_lam)
  have hc_lt_jc : c ∈ app j c :=
    elemEmb_ord_crit_lt_app hM hM ej.toElemEmb (ord_mem_vRank cL.ord hc_lam) hc
  have hjc_lt_jjc : app j c ∈ app j (app j c) :=
    (ej.toElemEmb.preserves (ord_mem_vRank cL.ord hc_lam)
      (ord_mem_vRank cL.ord (elem_ord_mem_lam cL ej hc_lam))).mp hc_lt_jc
  have hc_lt_jjc : c ∈ app j (app j c) := hcrit_rhs.1.mem_trans hjc_lt_jjc hc_lt_jc
  have hrhs_c : app (laverApp lam j j1) c = c := hcrit_rhs.2.2 c hc_lt_jjc
  have hj1_c : app j1 c = c := hcrit1.2.2 c hc_lt_jc
  have hlhs_c : app (laverApp lam j1 j) c = app j (app j c) := by
    have hcomm1 := (laverApp_isFun_and_commute cL ej1 ej).2.2 c (ord_mem_vRank cL.ord hc_lam)
    rw [hj1_c] at hcomm1
    have hcomm0 := (laverApp_isFun_and_commute cL ej ej).2.2 c (ord_mem_vRank cL.ord hc_lam)
    exact hcomm1.trans hcomm0
  intro heq
  have h1 : app (laverApp lam j1 j) c = app (laverApp lam j j1) c := congrArg (fun f => app f c) heq
  rw [hlhs_c, hrhs_c] at h1
  rw [h1] at hc_lt_jjc
  exact mem_not_self c hc_lt_jjc

/-! ## Section 4: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.laverApp_isFun_and_commute
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j k : V, ClosedRank lam →
      Elementary (vRank lam) j → Elementary (vRank lam) k →
      IsFun (laverApp lam j k) (vRank lam) (vRank lam) ∧
      (∀ α, α ∈ lam → ∀ x, x ∈ vRank (app j α) →
        app (laverApp lam j k) x = app (app j (graph (vRank α) (app k))) x) ∧
      (∀ x, x ∈ vRank lam → app (laverApp lam j k) (app j x) = app j (app k x)) := by
  letI := m.modelsZF.interface
  intro lam j k cL ej ek
  exact _root_.Bk.laverApp_isFun_and_commute cL ej ek

theorem ModelsZFAxioms.laverApp_elementary
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j k : V, ClosedRank lam →
      Elementary (vRank lam) j → Elementary (vRank lam) k →
      Elementary (vRank lam) (laverApp lam j k) := by
  letI := m.modelsZF.interface
  intro lam j k cL ej ek
  exact _root_.Bk.laverApp_elementary cL ej ek

theorem ModelsZFAxioms.laverApp_crit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j k c : V, ClosedRank lam →
      Elementary (vRank lam) j → Elementary (vRank lam) k →
      CriticalAt k c → c ∈ lam →
      CriticalAt (laverApp lam j k) (app j c) := by
  letI := m.modelsZF.interface
  intro lam j k c cL ej ek hc hc_lam
  exact _root_.Bk.laverApp_crit cL ej ek hc hc_lam

theorem ModelsZFAxioms.laverApp_self_strict_crit_increase
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j c : V, ClosedRank lam →
      Elementary (vRank lam) j → CriticalAt j c → c ∈ lam →
      CriticalAt (laverApp lam j j) (app j c) ∧ c ∈ app j c ∧ laverApp lam j j ≠ j := by
  letI := m.modelsZF.interface
  intro lam j c cL ej hc hc_lam
  exact _root_.Bk.laverApp_self_strict_crit_increase cL ej hc hc_lam

theorem ModelsZFAxioms.laverApp_left_distributive
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j k m' : V, ClosedRank lam →
      Elementary (vRank lam) j → Elementary (vRank lam) k → Elementary (vRank lam) m' →
      laverApp lam j (laverApp lam k m') = laverApp lam (laverApp lam j k) (laverApp lam j m') := by
  letI := m.modelsZF.interface
  intro lam j k m' cL ej ek em
  exact _root_.Bk.laverApp_left_distributive cL ej ek em

theorem ModelsZFAxioms.laverApp_non_associative
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j c : V, ClosedRank lam →
      Elementary (vRank lam) j → CriticalAt j c → c ∈ lam →
      laverApp lam (laverApp lam j j) j ≠ laverApp lam j (laverApp lam j j) := by
  letI := m.modelsZF.interface
  intro lam j c cL ej hc hc_lam
  exact _root_.Bk.laverApp_non_associative cL ej hc hc_lam

end LaverAlgebraAndSelfDistributiveCliff
end
end Bk
