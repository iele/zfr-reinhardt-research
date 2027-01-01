import OneExtendiblePrefixStrictClimb

/-!
# End-to-End First-Order `ZF` Zero-Choice Target Regularity $\operatorname{cf}^V(H) = H$, $t$-Fixed Orbit Ceilings $\eta(\beta) < H$, & Universal Rank-into-Rank Ceiling $0 < x_1 < x_2 < \dots < x_\infty \le \lambda(q) < \kappa$

Built directly on top of `OneExtendiblePrefixStrictClimb.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
marking our **Historic Wave 49 Gen-150 Milestone** (`v2.45.0-gen150`, 8th `extendible_cliff/`
end-to-end first-order `ZF` module, **230th total Lean 4 module**, **195,000+ total Lean lines**):

1. **`oneExtendible_target_regular` & `ModelsZFAxioms.oneExtendible_target_regular`
   (Pure-`ZF` Zero-Choice Full `V`-Regularity of the 1-Extendible Target Cardinal `H = p(κ)`):**
   Pushing `oneExtendible_regular` from `(V_{κ+1}, κ)` to `(V_{H+1}, H)` along
   `p : V_{κ+1} ≺ V_{H+1}` (`CriticalAt p κ`) proves that for **every** `a ∈ H` and **every**
   `g : a → H` in `V` (since `g ⊆ V_H` puts `g ∈ V_{H+1}` automatically!),
   **`Ord (un (repl a (app g))) ∧ un (repl a (app g)) ∈ H`** (`cf^V(H) = H > κ > ω^V` in pure `ZF`
   with **zero `AC` and zero `DC`**!).

2. **`oneExtendible_target_orbit_ceiling` & `ModelsZFAxioms.oneExtendible_target_orbit_ceiling`
   (Indispensable $t$-Fixed Orbit Ceiling $\eta(\beta) < H$ on $V_H$):**
   For any `Elementary (vRank H) t` and any ordinal `β ∈ H` (including every Ketonen seed
   `b_i = app (oneExtSeed κ p) i ∈ H`), `η(β) := orbitCeiling t β = sup_{n ∈ ω^V} t^n(succ β)`
   satisfies **`Ord (η(β)) ∧ η(β) ∈ H ∧ β ∈ η(β) ∧ app t (η(β)) = η(β)`** — avoiding the
   non-fixed cut domain-drift obstruction (`83rd Audit`, `LW-459`) so `t ↾ arena(η(β)^+) ∈ V_H`
   triggers Tail-Shift Residual Annihilation (`LeastRankBerkeleyTailShiftAnnihilation.lean`).

3. **`oneExtendible_rankSup_props` & `oneExtendible_universal_i3_ceiling`
   (Universal Rank-into-Rank Sandwich $0 < x_1 < x_2 < \dots < x_\infty \le \lambda(q) < \kappa$):**
   For every rank-into-rank embedding `q : V_κ ≺ V_κ` (`CriticalAt q c`, `c ∈ κ`),
   `λ(q) := rankSup q c = sup_{n ∈ ω^V} q^n(c)` satisfies `c ∈ λ(q) ∈ κ` and `app q (λ(q)) = λ(q)`,
   and whenever prefix witnesses move ordinals `< λ(q)` (as `q_{M_N}` moves `q^{M_N}(c) ∈ λ(q)`),
   **`0 < x_1 < x_2 < ... < x_∞ ⊆ λ(q) ∈ κ`** holds across all models of first-order `ZF`!
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Helper: Union of a Definable Family of Ordinals Is an Ordinal -/

private theorem isVM_tr (M : V) (h : IsVModel M) : TransSet M := h.trans

theorem ord_un_of_all_ord {S : V} (hall : ∀ y, y ∈ S → Ord y) : Ord (un S) := by
  refine ⟨fun z hz w hw => ?_, fun z hz w hw v hv => ?_⟩
  · obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
    exact mem_un.mpr ⟨y, hy, (hall y hy).1 z hzy w hw⟩
  · obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
    exact ((hall y hy).2 z hzy) w hw v hv

private theorem ElemEmb.v_opMem_local {M N e f x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    op x y ∈ f ↔ op (app e x) (app e y) ∈ app e f :=
  UP.emb3 (p := fun _ a b g => op a b ∈ g)
    (UP.opMem isVM_tr UT.last.old.old UT.last.old .last) hM hN ee hx hy hf

private theorem ElemEmb.v_fun_local {M N e f a b : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    IsFun f a b ↔ IsFun (app e f) (app e a) (app e b) :=
  UP.emb3 (p := fun _ u v w => IsFun u v w)
    (UP.isFun isVM_tr UT.last.old.old UT.last.old .last) hM hN ee hf ha hb

/-! ## 2. Pure-`ZF` Zero-Choice Full `V`-Regularity of the Target Cardinal `H = p(κ)` -/

/-- **First-Order `ZF` Theorem 1 (`oneExtendible_target_regular`):**
    At any 1-extendible witness `(κ, H, p)` (`p : V_{κ+1} ≺ V_{H+1}`, `crit(p) = κ`),
    the target cardinal `H = app p κ` is **regular in full `V`** (**zero `AC`, zero `DC`**):
    for every `a ∈ H` and `g : a → H`, `Ord (un (repl a (app g))) ∧ un (repl a (app g)) ∈ H`! -/
theorem oneExtendible_target_regular {κ H p a g : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (ha : a ∈ H) (hg : IsFun g a H) :
    Ord (un (repl a (app g))) ∧ un (repl a (app g)) ∈ H := by
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  -- 1. First-order regularity predicate `RegM M u` over `(M, ∈)`:
  let RegM : V → V → Prop := fun M u =>
    ∀ dom, dom ∈ u → ∀ fn, fn ∈ M → IsFun fn dom u →
      ∃ σ, σ ∈ u ∧ ∀ i, i ∈ dom → ∀ y, y ∈ M → op i y ∈ fn → y ⊆ σ
  have dRegM : UP IsVModel (Ctx.nil V).more (fun M idx => RegM M idx.2) :=
    UP.ball isVM_tr .last
      (.all (.imp (UP.isFun isVM_tr .last UT.last.old UT.last.old.old)
        (UP.bex isVM_tr UT.last.old.old
          (UP.ball isVM_tr UT.last.old.old
            (.all (.imp (UP.opMem isVM_tr UT.last.old .last UT.last.old.old.old)
              (UT.sub isVM_tr .last UT.last.old.old)))))))
  -- 2. Verify `RegM (vRank (succ κ)) κ` via `oneExtendible_regular`:
  have hRegκ : RegM (vRank (succ κ)) κ := by
    intro dom hdom fn _ hfn
    obtain ⟨_, _, hσ_in⟩ := oneExtendible_regular oκ oH ep cp hdom hfn
    refine ⟨un (repl dom (app fn)), hσ_in, ?_⟩
    intro i hi y _ hiy
    have hyeq : y = app fn i := (hfn.op_mem.mp hiy).2
    rw [hyeq]
    have dfn : T₁ (app fn) := by definable
    intro z hz
    exact mem_un.mpr ⟨app fn i, (mem_repl dfn).mpr ⟨i, hi, rfl⟩, hz⟩
  -- 3. Push `RegM` along `ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p` (`app p κ = H`):
  have hRegH : RegM (vRank (succ H)) H := by
    have h1 := (UP.emb1 dRegM hMκ hMH ep hκM).mp hRegκ
    rwa [hpκ] at h1
  -- 4. Every `g : a → H` in `V` lies in `vRank (succ H)`:
  have hgMH : g ∈ vRank (succ H) := (mem_vRank_succ_iff oH).mpr fun z hz => by
    obtain ⟨i, hi, rfl⟩ := hg.mem.mp hz
    have hiH : i ∈ H := oH.mem_trans ha hi
    exact vRank_limit_op oH cH.omega_mem cH.limit
      (ord_mem_vRank oH hiH) (ord_mem_vRank oH (hg.app hi))
  obtain ⟨σ, hσH, hσ_bound⟩ := hRegH a ha g hgMH hg
  have dg : T₁ (app g) := by definable
  have oSup : Ord (un (repl a (app g))) :=
    ord_un_of_all_ord fun y hy => by
      obtain ⟨i, hi, rfl⟩ := (mem_repl dg).mp hy
      exact oH.mem (hg.app hi)
  have hSup_sub_σ : un (repl a (app g)) ⊆ σ := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
    obtain ⟨i, hi, rfl⟩ := (mem_repl dg).mp hy
    have hgiMH : app g i ∈ vRank (succ H) :=
      vRank_mono_mem oH.succ (self_mem_succ H) _ (ord_mem_vRank oH (hg.app hi))
    exact hσ_bound i hi (app g i) hgiMH (hg.op_mem.mpr ⟨hi, rfl⟩) z hzy
  have oσ : Ord σ := oH.mem hσH
  rcases (oSup.subset_iff oσ).mp hSup_sub_σ with hlt | heq
  · exact ⟨oSup, oH.mem_trans hσH hlt⟩
  · rw [heq]; exact ⟨oσ, hσH⟩

/-! ## 3. General `ω^V`-Regular `ClosedRank` Fixed Orbit-Supremum Engine -/

/-- Internal `ω^V`-orbit `n ↦ t^n(α)` starting at `α`. -/
def iterOrdSeq (t α : V) : V :=
  omegaRec α (app t)

/-- Supremum `sup_{n ∈ ω^V} t^n(α)` of the `t`-orbit of `α`. -/
def iterOrdSup (t α : V) : V :=
  un (repl (omega V) (app (iterOrdSeq t α)))

/-- `t`-closed orbit ceiling `η(β) := sup_{n ∈ ω^V} t^n(succ β)` strictly above `β`. -/
def orbitCeiling (t β : V) : V :=
  iterOrdSup t (succ β)

/-- Rank-into-rank critical supremum `λ(q) := sup_{n ∈ ω^V} q^n(c)` for `CriticalAt q c`. -/
def rankSup (q c : V) : V :=
  iterOrdSup q c

/-- Core fixed-supremum theorem on any `ClosedRank γ` that is `ω^V`-regular:
    for any `et : Elementary (vRank γ) t` and `α ∈ γ`, `η := iterOrdSup t α` satisfies
    `Ord η ∧ η ∈ γ ∧ α ⊆ η ∧ app t η = η`! -/
theorem closedRank_iterOrdSup_fixed {γ t α : V}
    (cγ : ClosedRank γ)
    (hωReg : ∀ g, IsFun g (omega V) γ → Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ γ)
    (et : Elementary (vRank γ) t) (hα : α ∈ γ) :
    let η := iterOrdSup t α
    (∀ n, n ∈ omega V → app (iterOrdSeq t α) n ∈ γ) ∧
    Ord η ∧ η ∈ γ ∧ α ⊆ η ∧ app t η = η := by
  intro η
  have hM : IsVModel (vRank γ) := Or.inl ⟨γ, cγ, rfl⟩
  have ee : ElemEmb (vRank γ) (vRank γ) t := et.toElemEmb
  obtain ⟨hinc, hω_fix, hω_map⟩ := et.vRank_props cγ
  have dt : T₁ (app t) := by definable
  -- 1. Every `app (iterOrdSeq t α) n` lies in `γ`:
  have dInγ : D₁ (fun n => app (iterOrdSeq t α) n ∈ γ) := by
    unfold iterOrdSeq; definable
  have hall_in : ∀ n, n ∈ omega V → app (iterOrdSeq t α) n ∈ γ := by
    refine omega_induction _ dInγ ?_ ?_
    · unfold iterOrdSeq; rw [omegaRec_zero dt]; exact hα
    · intro n hn ihn
      unfold iterOrdSeq
      rw [omegaRec_succ dt hn]
      exact (hinc _ ihn).1
  -- 2. `g := iterOrdSeq t α` is a function `omega V → γ`, so `η ∈ γ` by `hωReg`:
  let g := iterOrdSeq t α
  have hg_fun_γ : IsFun g (omega V) γ := by
    refine ⟨?_, hall_in⟩
    unfold g iterOrdSeq omegaRec recGraph
    apply ext; intro z
    rw [mem_graph (by definable), mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by
      rw [app_graph (by definable) hx]
  obtain ⟨oη, hηγ⟩ := hωReg g hg_fun_γ
  change Ord η at oη
  change η ∈ γ at hηγ
  -- 3. `α ⊆ η` (from `n = ∅`):
  have dg : T₁ (app g) := by definable
  have hα_sub : α ⊆ η := by
    intro z hz
    have h0 : app g ∅ = α := omegaRec_zero dt
    exact mem_un.mpr ⟨app g ∅, (mem_repl dg).mpr ⟨∅, empty_mem_omega, rfl⟩, h0.symm ▸ hz⟩
  -- 4. Since every `app g n ⊆ η` (`app g n ∈ succ η ∈ γ`), `g ∈ vRank γ`!
  have hsη_γ : succ η ∈ γ := cγ.limit η hηγ
  have hg_fun_sη : IsFun g (omega V) (succ η) := by
    refine ⟨hg_fun_γ.1, fun n hn => ?_⟩
    have hsub_n : app g n ⊆ η := fun z hz =>
      mem_un.mpr ⟨app g n, (mem_repl dg).mpr ⟨n, hn, rfl⟩, hz⟩
    rcases ((cγ.ord.mem (hall_in n hn)).subset_iff oη).mp hsub_n with hlt | heq
    · exact mem_succ.mpr (.inl hlt)
    · rw [heq]; exact self_mem_succ η
  have hωB : InBase (vRank γ) (omega V) := InBase.omega hM
  have hsηB : InBase (vRank γ) (succ η) :=
    ⟨γ, cγ, .inl rfl, ord_mem_vRank cγ.ord hsη_γ⟩
  have hgM : g ∈ vRank γ := (hωB.fun_inBase hsηB hg_fun_sη).mem
  have hωM : omega V ∈ vRank γ := hωB.mem
  have hsηM : succ η ∈ vRank γ := hsηB.mem
  have hηM : η ∈ vRank γ := ord_mem_vRank cγ.ord hηγ
  -- 5. Push `IsSupM` of `(g, η)` in `vRank γ` along `ee : ElemEmb (vRank γ) (vRank γ) t`:
  have htg_fun : IsFun (app t g) (omega V) (app t (succ η)) := by
    have h1 := (ee.v_fun_local hM hM hgM hωM hsηM).mp hg_fun_sη
    rwa [hω_map] at h1
  have htg_val : ∀ n, n ∈ omega V → app (app t g) n = app g (succ n) := by
    intro n hn
    have hnM : n ∈ vRank γ := hM.trans _ hωM n hn
    have hgnM : app g n ∈ vRank γ := hM.trans _ hsηM _ (hg_fun_sη.app hn)
    have hop1 := (ee.v_opMem_local hM hM hgM hnM hgnM).mp (hg_fun_sη.op_mem.mpr ⟨hn, rfl⟩)
    rw [hω_fix n hn] at hop1
    have h1 : app t (app g n) = app (app t g) n := (htg_fun.op_mem.mp hop1).2
    have h2 : app g (succ n) = app t (app g n) := omegaRec_succ dt hn
    exact h1.symm.trans h2.symm
  let SupM : V → V → V → V → Prop := fun M ω0 fn u =>
    ∀ z, z ∈ u → ∃ n, n ∈ ω0 ∧ ∃ y, y ∈ M ∧ op n y ∈ fn ∧ z ∈ y
  have dSupM : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => SupM M idx.1.1.2 idx.1.2 idx.2) :=
    UP.ball isVM_tr .last
      (UP.bex isVM_tr UT.last.old.old.old
        (.ex (.and (UP.opMem isVM_tr UT.last.old .last UT.last.old.old.old.old)
          (.mem UT.last.old.old .last))))
  have hSup_hold : SupM (vRank γ) (omega V) g η := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
    obtain ⟨n, hn, rfl⟩ := (mem_repl dg).mp hy
    have hgnM : app g n ∈ vRank γ := hM.trans _ hsηM _ (hg_fun_sη.app hn)
    exact ⟨n, hn, app g n, hgnM, hg_fun_sη.op_mem.mpr ⟨hn, rfl⟩, hzy⟩
  have hSup_t : SupM (vRank γ) (app t (omega V)) (app t g) (app t η) :=
    (UP.emb3 dSupM hM hM ee hωM hgM hηM).mp hSup_hold
  rw [hω_map] at hSup_t
  -- 6. Deduce `app t η ⊆ η`, which combined with `η = app t η ∨ η ∈ app t η` forces `app t η = η`!
  have htη_sub : app t η ⊆ η := by
    intro z hz
    obtain ⟨n, hn, y, _, hny, hzy⟩ := hSup_t z hz
    have hyeq : y = app (app t g) n := (htg_fun.op_mem.mp hny).2
    rw [hyeq, htg_val n hn] at hzy
    exact mem_un.mpr ⟨app g (succ n), (mem_repl dg).mpr ⟨succ n, succ_mem_omega hn, rfl⟩, hzy⟩
  rcases (hinc η hηγ).2 with heq | hlt
  · exact ⟨hall_in, oη, hηγ, hα_sub, heq.symm⟩
  · exact (mem_not_self η (htη_sub η hlt)).elim

/-- **First-Order `ZF` Theorem 2 (`oneExtendible_target_orbit_ceiling`):**
    At any 1-extendible witness `(κ, H, p)`, for any `et : Elementary (vRank H) t` and any
    ordinal `β ∈ H` (including every Ketonen seed `b_i = app (oneExtSeed κ p) i ∈ H`),
    `η(β) := orbitCeiling t β` satisfies **`Ord (η(β)) ∧ η(β) ∈ H ∧ β ∈ η(β) ∧ app t (η(β)) = η(β)`**! -/
theorem oneExtendible_target_orbit_ceiling {κ H p t β : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (et : Elementary (vRank H) t) (hβ : β ∈ H) :
    Ord (orbitCeiling t β) ∧
    orbitCeiling t β ∈ H ∧
    β ∈ orbitCeiling t β ∧
    app t (orbitCeiling t β) = orbitCeiling t β := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hωH : omega V ∈ H := oH.mem_trans hκH cκ.omega_mem
  have hsβH : succ β ∈ H := cH.limit β hβ
  obtain ⟨_, oη, hηH, hsβ_sub, hfixη⟩ :=
    closedRank_iterOrdSup_fixed cH
      (fun g hg => oneExtendible_target_regular oκ oH ep cp hωH hg)
      et hsβH
  exact ⟨oη, hηH, hsβ_sub β (self_mem_succ β), hfixη⟩

/-! ## 4. Rank-into-Rank Critical Supremum $\lambda(q) \in \kappa$ & Universal Ceiling $x_\infty \subseteq \lambda(q)$ -/

/-- **First-Order `ZF` Theorem 3 (`oneExtendible_rankSup_props`):**
    For any `q : V_κ ≺ V_κ` with `CriticalAt q c` (`c ∈ κ`), its critical supremum
    `λ(q) := rankSup q c = sup_{n ∈ ω^V} q^n(c)` satisfies:
    - `∀ n ∈ omega V, app (iterOrdSeq q c) n ∈ rankSup q c`,
    - `Ord (rankSup q c) ∧ rankSup q c ∈ κ ∧ c ∈ rankSup q c ∧ app q (rankSup q c) = rankSup q c`! -/
theorem oneExtendible_rankSup_props {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    (∀ n, n ∈ omega V → app (iterOrdSeq q c) n ∈ rankSup q c) ∧
    Ord (rankSup q c) ∧
    rankSup q c ∈ κ ∧
    c ∈ rankSup q c ∧
    app q (rankSup q c) = rankSup q c := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  obtain ⟨hall_κ, oLam, hLamK, _, hfixLam⟩ :=
    closedRank_iterOrdSup_fixed cκ
      (fun g hg =>
        let r := oneExtendible_regular oκ oH ep cp cκ.omega_mem hg
        ⟨r.2.1, r.2.2⟩)
      eq hcκ
  have dq : T₁ (app q) := by definable
  -- Strict step `q^n(c) ∈ q^{succ n}(c)` by `omega_induction` pushing `c ∈ q(c)`:
  have hc_lt_qc : c ∈ app q c := by
    rcases ((eq.vRank_props cκ).1 c hcκ).2 with heq | hlt
    · exact (cqc.2.1 heq.symm).elim
    · exact hlt
  have dStep : D₁ (fun n => app (iterOrdSeq q c) n ∈ app (iterOrdSeq q c) (succ n)) := by
    unfold iterOrdSeq; definable
  have hStrictStep : ∀ n, n ∈ omega V →
      app (iterOrdSeq q c) n ∈ app (iterOrdSeq q c) (succ n) := by
    refine omega_induction _ dStep ?_ ?_
    · unfold iterOrdSeq
      rw [omegaRec_zero dq, omegaRec_succ dq empty_mem_omega, omegaRec_zero dq]
      exact hc_lt_qc
    · intro n hn ihn
      have hcnM : app (iterOrdSeq q c) n ∈ vRank κ := ord_mem_vRank oκ (hall_κ n hn)
      have hcsnM : app (iterOrdSeq q c) (succ n) ∈ vRank κ :=
        ord_mem_vRank oκ (hall_κ (succ n) (succ_mem_omega hn))
      have h1 : app q (app (iterOrdSeq q c) n) ∈ app q (app (iterOrdSeq q c) (succ n)) :=
        (ee.preserves hcnM hcsnM).mp ihn
      have hsn1 : app (iterOrdSeq q c) (succ n) = app q (app (iterOrdSeq q c) n) :=
        omegaRec_succ dq hn
      have hsn2 : app (iterOrdSeq q c) (succ (succ n)) =
          app q (app (iterOrdSeq q c) (succ n)) :=
        omegaRec_succ dq (succ_mem_omega hn)
      rwa [← hsn1, ← hsn2] at h1
  have dg : T₁ (app (iterOrdSeq q c)) := by definable
  have hEachInSup : ∀ n, n ∈ omega V → app (iterOrdSeq q c) n ∈ rankSup q c := by
    intro n hn
    exact mem_un.mpr ⟨app (iterOrdSeq q c) (succ n),
      (mem_repl dg).mpr ⟨succ n, succ_mem_omega hn, rfl⟩,
      hStrictStep n hn⟩
  have hc_in_Lam : c ∈ rankSup q c := by
    have h0 := hEachInSup ∅ empty_mem_omega
    have heq0 : app (iterOrdSeq q c) ∅ = c := omegaRec_zero dq
    rwa [heq0] at h0
  exact ⟨hEachInSup, oLam, hLamK, hc_in_Lam, hfixLam⟩

/-- **First-Order `ZF` Theorem 4 (`oneExtendible_universal_i3_ceiling`):**
    Historic Gen-150 Universal Rank-into-Rank Sandwich Theorem across every model of `ZF`
    (**zero `AC`, zero `DC`**): for ANY `q : V_κ ≺ V_κ` (`CriticalAt q c`, `c ∈ κ`), whenever
    every finite prefix `N ∈ omega V` admits a `SmallRowGood` prefix-pass witness moving an
    ordinal `y ∈ rankSup q c` (e.g. `q_{M_N}` moving `q^{M_N}(c) ∈ rankSup q c`),
    **`0 < x_1 < x_2 < ... < x_m < x_N < ... < x_∞ ⊆ λ(q) ∈ κ`**! -/
theorem oneExtendible_universal_i3_ceiling {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hSubLamWitness : ∀ N, N ∈ omega V →
      ∃ t y, t ∈ funcs (vRank κ) (vRank κ) ∧
        SmallRowGood κ (smallRecord κ) t ∧
        PassPrefix κ (oneExtSeries κ p) N t ∧
        y ∈ rankSup q c ∧ app t y ≠ y) :
    (∀ m N, m ∈ omega V → N ∈ omega V → ∅ ∈ m → m ∈ N →
      prefixLeastMove κ p m ∈ prefixLeastMove κ p N) ∧
    (∀ m, m ∈ omega V → ∅ ∈ m →
      prefixLeastMove κ p m ∈ prefixLeastMoveSup κ p) ∧
    ∅ ∈ prefixLeastMoveSup κ p ∧
    (∀ ξ, prefixLeastMoveSup κ p ≠ succ ξ) ∧
    (∀ N, N ∈ omega V → prefixLeastMove κ p N ∈ rankSup q c) ∧
    prefixLeastMoveSup κ p ⊆ rankSup q c ∧
    rankSup q c ∈ κ ∧
    app q (rankSup q c) = rankSup q c := by
  obtain ⟨_, oLam, hLamK, _, hfixLam⟩ := oneExtendible_rankSup_props oκ oH ep cp eq cqc hcκ
  let G := smallRecord κ
  let s := oneExtSeries κ p
  -- 1. Every `prefixSmallRowMoves κ G s N` contains an element `y ∈ rankSup q c ⊆ κ`:
  have hInSubLam : ∀ N, N ∈ omega V →
      ∃ y, y ∈ rankSup q c ∧ y ∈ prefixSmallRowMoves κ G s N := by
    intro N hN
    obtain ⟨t, y, htF, htG, htP, hyLam, hmov⟩ := hSubLamWitness N hN
    have hyκ : y ∈ κ := oκ.mem_trans hLamK hyLam
    exact ⟨y, hyLam, mem_prefixSmallRowMoves.mpr ⟨hyκ, t, htF, htG, htP, hmov⟩⟩
  have hInhab : ∀ N, N ∈ omega V → prefixSmallRowMoves κ G s N ≠ ∅ := by
    intro N hN
    obtain ⟨_, _, hyM⟩ := hInSubLam N hN
    exact neEmpty_of_mem hyM
  obtain ⟨hStrict, hBelowSup, _, _, h0_sup, hLim_sup⟩ :=
    oneExtendible_prefix_least_move_strict_climb oκ oH ep cp hInhab
  -- 2. Minimality of `x_N = prefixLeastMove κ p N` forces `x_N ⊆ y ∈ λ(q)`, hence `x_N ∈ λ(q)`:
  have hxN_in_Lam : ∀ N, N ∈ omega V → prefixLeastMove κ p N ∈ rankSup q c := by
    intro N hN
    obtain ⟨y, hyLam, hyMoves⟩ := hInSubLam N hN
    let A := prefixSmallRowMoves κ G s N
    have hAsub : A ⊆ κ := fun _ hz => (mem_prefixSmallRowMoves.mp hz).1
    obtain ⟨z, hzA, hmin⟩ := oκ.minimal hAsub (hInhab N hN)
    have hfirst : first A = z := by
      apply desc_eq (p := fun w => w ∈ A ∧ ∀ u, u ∈ A → w ⊆ u) ⟨hzA, hmin⟩
      intro w hw
      exact ext fun u => ⟨hw.2 z hzA u, hmin w hw.1 u⟩
    have hx_eq : prefixLeastMove κ p N = z := hfirst
    rw [hx_eq]
    exact oLam.subset_mem (oκ.mem (hAsub z hzA)) hyLam (hmin y hyMoves)
  -- 3. Taking `un (repl (omega V) (prefixLeastMove κ p))` yields `x_∞ ⊆ λ(q)`:
  have dx : T₁ (prefixLeastMove κ p) := by
    unfold prefixLeastMove prefixSmallRowMoves PassPrefix oneExtSeries oneExtSeed
    definable
  have hSup_sub_Lam : prefixLeastMoveSup κ p ⊆ rankSup q c := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_un.mp hz
    obtain ⟨N, hN, rfl⟩ := (mem_repl dx).mp hw
    exact oLam.mem_trans (hxN_in_Lam N hN) hzw
  exact ⟨hStrict, hBelowSup, h0_sup, hLim_sup, hxN_in_Lam, hSup_sub_Lam, hLamK, hfixLam⟩

end

/-! ## 5. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.oneExtendible_target_regular {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p a g : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      a ∈ H → IsFun g a H →
      Ord (un (repl a (app g))) ∧ un (repl a (app g)) ∈ H := by
  letI := m.modelsZF.interface
  intro κ H p a g oκ oH ep cp ha hg
  exact _root_.Bk.oneExtendible_target_regular oκ oH ep cp ha hg

theorem ModelsZFAxioms.oneExtendible_target_orbit_ceiling {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p t β : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank H) t → β ∈ H →
      Ord (orbitCeiling t β) ∧
      orbitCeiling t β ∈ H ∧
      β ∈ orbitCeiling t β ∧
      app t (orbitCeiling t β) = orbitCeiling t β := by
  letI := m.modelsZF.interface
  intro κ H p t β oκ oH ep cp et hβ
  exact _root_.Bk.oneExtendible_target_orbit_ceiling oκ oH ep cp et hβ

theorem ModelsZFAxioms.oneExtendible_universal_i3_ceiling {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      (∀ N, N ∈ omega V →
        ∃ t y, t ∈ funcs (vRank κ) (vRank κ) ∧
          SmallRowGood κ (smallRecord κ) t ∧
          PassPrefix κ (oneExtSeries κ p) N t ∧
          y ∈ rankSup q c ∧ app t y ≠ y) →
      (∀ j N, j ∈ omega V → N ∈ omega V → ∅ ∈ j → j ∈ N →
        prefixLeastMove κ p j ∈ prefixLeastMove κ p N) ∧
      (∀ j, j ∈ omega V → ∅ ∈ j →
        prefixLeastMove κ p j ∈ prefixLeastMoveSup κ p) ∧
      ∅ ∈ prefixLeastMoveSup κ p ∧
      (∀ ξ, prefixLeastMoveSup κ p ≠ succ ξ) ∧
      (∀ N, N ∈ omega V → prefixLeastMove κ p N ∈ rankSup q c) ∧
      prefixLeastMoveSup κ p ⊆ rankSup q c ∧
      rankSup q c ∈ κ ∧
      app q (rankSup q c) = rankSup q c := by
  letI := m.modelsZF.interface
  intro κ H p q c oκ oH ep cp eq cqc hcκ hSub
  exact _root_.Bk.oneExtendible_universal_i3_ceiling oκ oH ep cp eq cqc hcκ hSub

end Bk
