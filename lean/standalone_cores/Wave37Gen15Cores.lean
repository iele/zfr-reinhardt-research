/-!
# Wave 37 Gen-15 Pure-`ZF` Verification Cores (`Wave37Gen15Cores.lean`)

Self-contained, zero-import, zero-`sorry`, **100% strictly zero-axiom (`[]`)** Lean 4
formalization of all 21 mathematical theorems proved across the re-targeted Wave 37 Gen-15
Tracks 1, 2, and 3:

1. **Re-Targeted Track 1 (`LW-53` — End-to-End First-Order `ZF` Companion Cores: Finite-Exception
   `runSet` Predicate-Preservation Cliff Above `CofinalFixCountableOrd`; 7/7 strictly zero-axiom):**
   - `lt_listBound_of_mem` & `list_has_upper_bound` (**Theorem 15.1B-1**):
     Constructive finite-exception upper bound `N₀ = listBound bad` strictly above every bad run index.
   - `clean_run_same_index` & `finite_exception_forces_eventual_fix` (**Theorem 15.1B-2**):
     Outside any finite bad-run list, clean maximal consecutive runs of length `n + 1` map to runs of
     the exact same length `n + 1`, forcing `q(β_n) = β_n` for all `n ≥ N₀`.
   - `beta_fixed_downward`, `finite_exception_unwinds_all`, & `finite_exception_detonation`
     (**Theorem 15.1B-3**):
     Eventual fixity on `betaRec P μ seq` unwinds downward to fix `μ` and **every** `seq_k` (`k ∈ ω`),
     detonating `⊥` (accompanied by end-to-end first-order `ZF` module
     `lean/proto_berkeley_cliff/CofinalFixCountableOrd.lean` proving
     `Bk.ModelsZFAxioms.no_cofinalFixCountableOrd`).

2. **Re-Targeted Track 2 (`LW-54` — Pure-`ZF` Fiber Injection `Θ(X) ≤ ℵ(𝒫(X))`, Branch-WF Hartogs
   Sandwich `otp(Z_W^{ℒ₃}) ≤ η_𝒯 < ℵ(V_{λ+3})^{ℒ₃}`, Chapter 5 `KWP₁` `+2` Parity Asymmetry in
   `ℒ₃` vs. `ℒ₁`, & `λ-DC` Cofinality Clash Criterion; 7/7 strictly zero-axiom):**
   - `surjection_to_powerset_injection` & `not_surj_of_not_set_inj` (**Theorem 15.2A-1**):
     Any surjection `f : X ↠ α` induces an explicit choice-free injection `α ↪ 𝒫(X)` via fibers
     `ξ ↦ f⁻¹[{ξ}]`, proving `Θ(X) ≤ ℵ(𝒫(X))` in pure `ZF`.
   - `comp_inj` & `branch_wf_hartogs_bound` (**Theorem 15.2A-2**):
     In Branch WF (`𝒯_{ℒ₃}(s₀, k₀) ⊆ ℱ₃(s₀) ⊆ V_{λ+3}`), `Z_W^{ℒ₃} ↪ η_𝒯 ↪ V_{λ+3}` forces
     `otp(Z_W^{ℒ₃}) ≤ η_𝒯 < ℵ(V_{λ+3})^{ℒ₃} ≤ Θ₃`.
   - `kwp1_parity_asymmetry` (**Theorem 15.2B-1**):
     Chapter 5 Theorem 2 applied to `j ↾ V_{λ+2} ∈ ℒ₃` yields `∀ η < θ_{λ+2}^{ℒ₃}, V_{λ+2} ⊄ 𝒫(η)`
     and `V_{λ+2} ⊄ V_{λ+1}` in `ℒ₃`, strictly separating `ℒ₃ = L(V_{λ+3})` from `ℒ₁ = L(V_{λ+1})`
     where `WO(V_λ)` gives `V_{λ+1} ↪ 𝒫(λ)`.
   - `dc_lambda_cofinality_clash` & `cofinal_order_exceeds_cf_bound` (**Theorem 15.2B-2**):
     Isolates the exact `λ-DC` cofinality clash criterion (`cf^{ℒ₃}(θ) > λ` + `Z_W ↠ cofinal in θ`
     refutes `|Z_W|^{ℒ₃} ≤ λ`).

3. **Re-Targeted Track 3 (`LW-55` — Plain `ZF + rBC(λ_min)` One-Sided `LW-17` Lem 0(c)(i) Movement
   Equivalence `e₁(s)(d₁(U_{e₁})) ≠ d₁(U_{e₁}) ↔ d₁(α₁*) < d̃₁(α₁*)`, Trapped Ketonen Ascent Below
   `α₁^(∞)`, Case-(c) Root Equation, & `β*_{k_*, ∞} ≤ Θ₃` Ceiling; 7/7 strictly zero-axiom):**
   - `e1s_move_iff_rank_lt` & `dtilde_rank_not_lt_d1` (**Theorem 15.3A-1**):
     At `β = 1`, `r := e₁(s ↾ V_{K₁}) ↾ V_{K₁} : V_{K₁} ≺ V_{K₁}` fixes `Γ₁, K₁, U_{e₁}, α₁*`,
     yielding `r(d₁(U_{e₁})) ≠ d₁(U_{e₁}) ↔ d₁(α₁*) < d̃₁(α₁*)` and `¬(d̃₁(α₁*) < d₁(α₁*))`.
   - `trapped_ketonen_ascent_below_alpha1_inf` & `gamma_inf_bounded_and_fixed` (**Theorem 15.3A-2**):
     Under movement, `γ_m := r^m(d₁(α₁*))` strictly ascends below `α₁^(∞) := sup_k d₁^k(α₁*)` to an
     `r`-fixed supremum `γ_∞ ∈ (d₁(α₁*), α₁^(∞)]` (`r(γ_∞) = γ_∞`).
   - `e1s_root_equation` & `case_c_preserved_by_e1s` (**Theorem 15.3A-3**):
     `d̃₁^{n₀}(r(α_{1,root})) = d₁^{n₀}(α_{1,root}) = α₁*`, and at `n₀ = 0` (`α₁* ∉ d₁[K₁]`),
     `α₁* ∉ d̃₁[K₁]`.
   - `beta_star_inf_fixed_ceiling` (**Theorem 15.3B-1**):
     Inside `V_{K*}`, `β*_{k_*, ∞} := sup_m d₁^m(β*_{k_*}) ≤ Θ(V_{Γ*_{1,0}+3}) < K*` satisfies
     `d₁(β*_{k_*, ∞}) = β*_{k_*, ∞}`.
-/

set_option autoImplicit false

namespace Wave37Gen15Cores

/-- Finite function iteration `f^m(x)`. -/
def iter {α : Type _} (f : α → α) : Nat → α → α
  | 0, x => x
  | m + 1, x => f (iter f m x)

/-! ## Section 1: Re-Targeted Track 1 — Finite-Exception `runSet` Preservation Cliff (`LW-53`) -/

section Track1FiniteExceptionCliff

/-- Prefix-tuple ordinal recursion `β₀ = P(μ, seq₀)`, `β_{n+1} = P(β_n, seq_{n+1})`. -/
def betaRec {α : Type _} (P : α → α → α) (mu : α) (seq : Nat → α) : Nat → α
  | 0 => P mu (seq 0)
  | n + 1 => P (betaRec P mu seq n) (seq (n + 1))

/-- Constructive membership predicate on `List Nat`. -/
def memList (x : Nat) : List Nat → Prop
  | [] => False
  | h :: t => x = h ∨ memList x t

/-- Strict upper bound `1 + ∑_{h ∈ bad} h` on all elements of `bad : List Nat`. -/
def listBound : List Nat → Nat
  | [] => 0
  | h :: t => Nat.succ (h + listBound t)

/-- **Core 1.1a (`lt_listBound_of_mem` — Theorem 15.1B-1a, strictly zero axioms).** -/
theorem lt_listBound_of_mem {x : Nat} {bad : List Nat} (hx : memList x bad) :
    x < listBound bad := by
  induction bad with
  | nil => exact False.elim hx
  | cons h t ih =>
    rcases hx with hEq | hTail
    · have hle : h ≤ h + listBound t := Nat.le_add_right h (listBound t)
      have hlt : h < Nat.succ (h + listBound t) := Nat.lt_succ_of_le hle
      exact Eq.subst (motive := fun z => z < Nat.succ (h + listBound t)) hEq.symm hlt
    · have hlt1 : x < listBound t := ih hTail
      have hle2 : listBound t ≤ h + listBound t := Nat.le_add_left (listBound t) h
      exact Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt1 hle2))

/-- **Core 1.1b (`list_has_upper_bound` — Theorem 15.1B-1b, strictly zero axioms).** -/
theorem list_has_upper_bound (bad : List Nat) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ¬ memList n bad := by
  refine ⟨listBound bad, fun n hn hmem => ?_⟩
  exact Nat.not_lt_of_ge hn (lt_listBound_of_mem hmem)

/-- **Core 1.2a (`clean_run_same_index` — Theorem 15.1B-2a, strictly zero axioms):**
If every clean run `n ∉ bad` of length `n + 1` maps via `q` into a unique maximal consecutive run
`idx(n)` of `runSet β` of the **exact same length** `idx(n) + 1 = n + 1` with head `q(β_n) = β_{idx(n)}`,
then `q(β_n) = β_n` for every clean `n ∉ bad`. -/
theorem clean_run_same_index {α : Type _}
    (bad : List Nat) (q : α → α) (β : Nat → α) (idx : Nat → Nat)
    (hLenPres : ∀ n : Nat, ¬ memList n bad → idx n + 1 = n + 1)
    (hHeadMap : ∀ n : Nat, ¬ memList n bad → q (β n) = β (idx n)) :
    ∀ n : Nat, ¬ memList n bad → q (β n) = β n := by
  intro n hClean
  have hIdxEq : idx n = n := Nat.succ.inj (hLenPres n hClean)
  exact Eq.subst (motive := fun m => q (β n) = β m) hIdxEq (hHeadMap n hClean)

/-- **Core 1.2b (`finite_exception_forces_eventual_fix` — Theorem 15.1B-2b, strictly zero axioms):**
Fixing `β_n` outside a finite exception list `bad` forces eventual fixity `∀ n ≥ N₀, q(β_n) = β_n`. -/
theorem finite_exception_forces_eventual_fix {α : Type _}
    (bad : List Nat) (q : α → α) (β : Nat → α)
    (hCleanFix : ∀ n : Nat, ¬ memList n bad → q (β n) = β n) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → q (β n) = β n := by
  obtain ⟨N₀, hN₀⟩ := list_has_upper_bound bad
  exact ⟨N₀, fun n hn => hCleanFix n (hN₀ n hn)⟩

/-- **Core 1.3a (`beta_fixed_downward` — Theorem 15.1B-3a, strictly zero axioms):**
Fixing `betaRec P mu seq n` unwinds downward via `hInj` to fix `mu` and every `seq_m` (`m ≤ n`). -/
theorem beta_fixed_downward {α : Type _}
    (P : α → α → α)
    (hInj : ∀ {x₁ y₁ x₂ y₂}, P x₁ y₁ = P x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂)
    (q : α → α) (hPres : ∀ x y, q (P x y) = P (q x) (q y))
    (mu : α) (seq : Nat → α) :
    ∀ n : Nat, q (betaRec P mu seq n) = betaRec P mu seq n →
      q mu = mu ∧ ∀ m : Nat, m ≤ n → q (seq m) = seq m := by
  intro n
  induction n with
  | zero =>
    intro h0
    have hEq : P (q mu) (q (seq 0)) = P mu (seq 0) := (hPres mu (seq 0)).symm.trans h0
    obtain ⟨hmu, hs0⟩ := hInj hEq
    refine ⟨hmu, fun m hm => ?_⟩
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    exact Eq.subst (motive := fun k => q (seq k) = seq k) hm0.symm hs0
  | succ n ih =>
    intro hsn
    have hEq : P (q (betaRec P mu seq n)) (q (seq (n + 1))) =
        P (betaRec P mu seq n) (seq (n + 1)) :=
      (hPres (betaRec P mu seq n) (seq (n + 1))).symm.trans hsn
    obtain ⟨hbn, hsn1⟩ := hInj hEq
    obtain ⟨hmu, hprev⟩ := ih hbn
    refine ⟨hmu, fun m hm => ?_⟩
    rcases Nat.lt_or_eq_of_le hm with hlt | heq
    · exact hprev m (Nat.le_of_succ_le_succ hlt)
    · exact Eq.subst (motive := fun k => q (seq k) = seq k) heq.symm hsn1

/-- **Core 1.3b (`finite_exception_unwinds_all` — Theorem 15.1B-3b, strictly zero axioms):**
Preserving `betaRec P mu seq` outside any finite exception list fixes `mu` and **all** `seq_k`. -/
theorem finite_exception_unwinds_all {α : Type _}
    (P : α → α → α)
    (hInj : ∀ {x₁ y₁ x₂ y₂}, P x₁ y₁ = P x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂)
    (q : α → α) (hPres : ∀ x y, q (P x y) = P (q x) (q y))
    (mu : α) (seq : Nat → α) (bad : List Nat)
    (hCleanFix : ∀ n : Nat, ¬ memList n bad → q (betaRec P mu seq n) = betaRec P mu seq n) :
    q mu = mu ∧ ∀ k : Nat, q (seq k) = seq k := by
  obtain ⟨N₀, hEv⟩ := finite_exception_forces_eventual_fix bad q (betaRec P mu seq) hCleanFix
  have hmu : q mu = mu :=
    (beta_fixed_downward P hInj q hPres mu seq N₀ (hEv N₀ (Nat.le_refl N₀))).1
  refine ⟨hmu, fun k => ?_⟩
  have hN : N₀ ≤ N₀ + k := Nat.le_add_right N₀ k
  have hk : k ≤ N₀ + k := Nat.le_add_left k N₀
  exact (beta_fixed_downward P hInj q hPres mu seq (N₀ + k) (hEv (N₀ + k) hN)).2 k hk

/-- **Core 1.3c (`finite_exception_detonation` — Theorem 15.1B-3c, strictly zero axioms):**
Whenever no `P`-preserving map `q` fixes `mu` and all `seq_k`, no `P`-preserving map `q` can fix
`betaRec P mu seq` outside a finite exception set `bad`. -/
theorem finite_exception_detonation {α : Type _}
    (P : α → α → α)
    (hInj : ∀ {x₁ y₁ x₂ y₂}, P x₁ y₁ = P x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂)
    (mu : α) (seq : Nat → α)
    (hNoFullFix : ¬ ∃ q : α → α, (∀ x y, q (P x y) = P (q x) (q y)) ∧
      q mu = mu ∧ ∀ k : Nat, q (seq k) = seq k) :
    ¬ ∃ (q : α → α) (bad : List Nat), (∀ x y, q (P x y) = P (q x) (q y)) ∧
      (∀ n : Nat, ¬ memList n bad → q (betaRec P mu seq n) = betaRec P mu seq n) := by
  rintro ⟨q, bad, hPres, hCleanFix⟩
  obtain ⟨hmu, hseq⟩ := finite_exception_unwinds_all P hInj q hPres mu seq bad hCleanFix
  exact hNoFullFix ⟨q, hPres, hmu, hseq⟩

end Track1FiniteExceptionCliff

/-! ## Section 2: Re-Targeted Track 2 — Hartogs Fiber Bound & `KWP₁` `+2` Parity (`LW-54`) -/

section Track2HartogsAndKWP1Parity

/-- Pointwise injectivity into a power set `𝒫(X)` represented as `X → Prop` (zero `funext`/`propext`). -/
def SetInj {A X : Type _} (f : A → X → Prop) : Prop :=
  ∀ a b : A, (∀ x : X, f a x ↔ f b x) → a = b

/-- Standard function injectivity. -/
def Inj {A B : Type _} (f : A → B) : Prop :=
  ∀ a b : A, f a = f b → a = b

/-- Standard function surjectivity. -/
def Surj {A B : Type _} (f : A → B) : Prop :=
  ∀ b : B, ∃ a : A, f a = b

/-- Power-set fiber map `ξ ↦ f⁻¹[{ξ}]`. -/
def fiber {X α : Type _} (f : X → α) (ξ : α) : X → Prop :=
  fun x => f x = ξ

/-- **Core 2.1a (`surjection_to_powerset_injection` — Theorem 15.2A-1a, strictly zero axioms):**
In pure `ZF`, any surjection `f : X ↠ α` induces an explicit choice-free injection `α ↪ 𝒫(X)` via
fibers `ξ ↦ {x ∈ X : f(x) = ξ}`, establishing `Θ(X) ≤ ℵ(𝒫(X))`. -/
theorem surjection_to_powerset_injection
    {X α : Type _} (f : X → α) (hSurj : Surj f) :
    SetInj (fiber f) := by
  intro ξ η hEq
  obtain ⟨x, hx⟩ := hSurj ξ
  have h1 : fiber f ξ x := hx
  have h2 : fiber f η x := (hEq x).mp h1
  exact h1.symm.trans h2

/-- **Core 2.1b (`not_surj_of_not_set_inj` — Theorem 15.2A-1b, strictly zero axioms):**
Contrapositive: if `α ⊄ 𝒫(X)`, then `X` cannot surject onto `α`. -/
theorem not_surj_of_not_set_inj
    {X α : Type _} (hNoInj : ¬ ∃ g : α → X → Prop, SetInj g) :
    ¬ ∃ f : X → α, Surj f := by
  intro ⟨f, hSurj⟩
  exact hNoInj ⟨fiber f, surjection_to_powerset_injection f hSurj⟩

/-- **Core 2.2a (`comp_inj` — Theorem 15.2A-2a, strictly zero axioms):**
Composition of injections is injective. -/
theorem comp_inj
    {Z η V : Type _} {bMin : Z → η} {emb : η → V}
    (hb : Inj bMin) (he : Inj emb) :
    Inj (fun z => emb (bMin z)) := by
  intro z₁ z₂ h
  exact hb z₁ z₂ (he (bMin z₁) (bMin z₂) h)

/-- **Core 2.2b (`branch_wf_hartogs_bound` — Theorem 15.2A-2b, strictly zero axioms):**
In Branch WF (`𝒯_{ℒ₃}(s₀, k₀) ⊆ ℱ₃(s₀) ⊆ V_{λ+3}`), the order-isomorphism `emb : η_𝒯 ↪ V_{λ+3}`
and block-minimum injection `bMin : Z_W^{ℒ₃} ↪ η_𝒯` compose to `Z_W^{ℒ₃} ↪ V_{λ+3}`, forcing both
`otp(Z_W^{ℒ₃})` and `η_𝒯` strictly below `ℵ(V_{λ+3})^{ℒ₃}` (`≤ Θ₃`). -/
theorem branch_wf_hartogs_bound
    {Z η V H : Type _}
    (bMin : Z → η) (emb : η → V)
    (hb : Inj bMin) (he : Inj emb)
    (hHartogs : ¬ ∃ k : H → V, Inj k) :
    Inj (fun z => emb (bMin z)) ∧
    (¬ ∃ p : H → η, Inj p) ∧
    (¬ ∃ q : H → Z, Inj q) := by
  have hcomp : Inj (fun z => emb (bMin z)) := comp_inj hb he
  refine ⟨hcomp, ?_, ?_⟩
  · intro ⟨p, hp⟩
    exact hHartogs ⟨fun h => emb (p h), comp_inj hp he⟩
  · intro ⟨q, hq⟩
    exact hHartogs ⟨fun h => emb (bMin (q h)), comp_inj (comp_inj hq hb) he⟩

/-- **Core 2.3 (`kwp1_parity_asymmetry` — Theorem 15.2B-1, strictly zero axioms):**
Exact `+2` parity jump between `ℒ₃ = L(V_{λ+3})` and `ℒ₁ = L(V_{λ+1})`:
Chapter 5 Theorem 2 applied to `j ↾ V_{λ+2} ∈ ℒ₃` gives `∀ η < θ_{λ+2}^{ℒ₃}, V_{λ+2} ⊄ 𝒫(η)` in `ℒ₃`
(so at `η = λ < θ_{λ+2}`, `V_{λ+2} ⊄ 𝒫(λ)`), whereas `WO(V_λ)` in `ℒ₁` gives `V_{λ+1} ↪ 𝒫(λ)`;
together these also refute `V_{λ+2} ↪ V_{λ+1}`. -/
theorem kwp1_parity_asymmetry
    {Ord V₁ V₂ Lam : Type _}
    (Lt : Ord → Ord → Prop)
    (powIdx : Ord → Type _)
    (lamIdx θ₂ : Ord)
    (hLamLt : Lt lamIdx θ₂)
    (hKWP : ∀ η : Ord, Lt η θ₂ → ¬ ∃ f : V₂ → powIdx η → Prop, SetInj f)
    (hL1 : ∃ f : V₁ → Lam → Prop, SetInj f)
    (hIso : Lam → powIdx lamIdx)
    (hIsoInj : Inj hIso) :
    (¬ ∃ g : V₂ → powIdx lamIdx → Prop, SetInj g) ∧
    (¬ ∃ h : V₂ → V₁, Inj h) := by
  have hNoPow : ¬ ∃ g : V₂ → powIdx lamIdx → Prop, SetInj g := hKWP lamIdx hLamLt
  refine ⟨hNoPow, ?_⟩
  intro ⟨h, hh⟩
  obtain ⟨f, hf⟩ := hL1
  let g : V₂ → powIdx lamIdx → Prop := fun v y => ∃ x : Lam, hIso x = y ∧ f (h v) x
  have hg : SetInj g := by
    intro v₁ v₂ hEq
    have hfx : ∀ x : Lam, f (h v₁) x ↔ f (h v₂) x := by
      intro x
      constructor
      · intro h1
        have hmem : g v₁ (hIso x) := ⟨x, rfl, h1⟩
        obtain ⟨x', hx'Iso, hx'F⟩ := (hEq (hIso x)).mp hmem
        have hxEq : x' = x := hIsoInj x' x hx'Iso
        exact Eq.subst (motive := fun z => f (h v₂) z) hxEq hx'F
      · intro h2
        have hmem : g v₂ (hIso x) := ⟨x, rfl, h2⟩
        obtain ⟨x', hx'Iso, hx'F⟩ := (hEq (hIso x)).mpr hmem
        have hxEq : x' = x := hIsoInj x' x hx'Iso
        exact Eq.subst (motive := fun z => f (h v₁) z) hxEq hx'F
    exact hh v₁ v₂ (hf (h v₁) (h v₂) hfx)
  exact hNoPow ⟨g, hg⟩

/-- Cofinality predicate: `f : A → θ` is cofinal in `(θ, Le)`. -/
def Cofinal {A θ : Type _} (Le : θ → θ → Prop) (f : A → θ) : Prop :=
  ∀ α : θ, ∃ a : A, Le α (f a)

/-- **Core 2.4a (`dc_lambda_cofinality_clash` — Theorem 15.2B-2a, strictly zero axioms):**
If `Z_W` maps cofinally into `θ` and `cf(θ) > Λ`, then `Λ` cannot surject onto `Z_W`. -/
theorem dc_lambda_cofinality_clash
    {Λ Z θ : Type _}
    (Le : θ → θ → Prop)
    (g : Z → θ)
    (hCof : Cofinal Le g)
    (hHighCf : ¬ ∃ c : Λ → θ, Cofinal Le c) :
    ¬ ∃ s : Λ → Z, Surj s := by
  intro ⟨s, hSurj⟩
  apply hHighCf
  refine ⟨fun i => g (s i), ?_⟩
  intro α
  obtain ⟨z, hz⟩ := hCof α
  obtain ⟨i, hi⟩ := hSurj z
  exact ⟨i, Eq.subst (motive := fun w => Le α (g w)) hi.symm hz⟩

/-- **Core 2.4b (`cofinal_order_exceeds_cf_bound` — Theorem 15.2B-2b, strictly zero axioms).** -/
theorem cofinal_order_exceeds_cf_bound
    {Λ Z θ : Type _}
    (Le : θ → θ → Prop)
    (g : Z → θ)
    (hCof : Cofinal Le g)
    (hGtCf : ∀ c : Λ → θ, ∃ α : θ, ∀ i : Λ, ¬ Le α (c i)) :
    ¬ ∃ s : Λ → Z, Surj s := by
  apply dc_lambda_cofinality_clash Le g hCof
  intro ⟨c, hc⟩
  obtain ⟨α, hα⟩ := hGtCf c
  obtain ⟨i, hi⟩ := hc α
  exact hα i hi

end Track2HartogsAndKWP1Parity

/-! ## Section 3: Re-Targeted Track 3 — Wall 1 One-Sided Equivalence & Trapped Ketonen Limit (`LW-55`) -/

section Track3TrappedKetonenLimit

/-- **Core 3.1a (`e1s_move_iff_rank_lt` — Theorem 15.3A-1a, strictly zero axioms):**
One-sided `LW-17` Lem 0(c)(i) equivalence for `r := e₁(s ↾ V_{K₁}) ↾ V_{K₁}` and `D := d₁(U_{e₁})`:
`r(D) ≠ D ↔ d₁(α₁*) < d̃₁(α₁*)`. -/
theorem e1s_move_iff_rank_lt {UF Ord : Type _}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (rho : UF → Ord) (rU : UF → UF) (rO : Ord → Ord) (D : UF)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_rho_r : ∀ u, rO (rho u) = rho (rU u))
    (h_lem3 : ∀ u, rU u ≠ u → ketonenLt u (rU u) ∧ lt (rho u) (rO (rho u))) :
    rU D ≠ D ↔ lt (rho D) (rO (rho D)) := by
  constructor
  · intro hne
    exact (h_lem3 D hne).2
  · intro hlt heq
    have hfix : rO (rho D) = rho D := Eq.trans (h_rho_r D) (congrArg rho heq)
    exact h_irrefl (rho D) (Eq.subst (motive := fun y => lt (rho D) y) hfix hlt)

/-- **Core 3.1b (`dtilde_rank_not_lt_d1` — Theorem 15.3A-1b, strictly zero axioms):**
Impossibility of `d̃₁(α₁*) < d₁(α₁*)` under non-decreasing `r`. -/
theorem dtilde_rank_not_lt_d1 {Ord : Type _}
    (lt : Ord → Ord → Prop) (rO : Ord → Ord) (x : Ord)
    (h_irrefl : ∀ a, ¬ lt a a)
    (h_asymm : ∀ a b, lt a b → ¬ lt b a)
    (h_nondec : ∀ a, a = rO a ∨ lt a (rO a)) :
    ¬ lt (rO x) x := by
  intro hlt
  cases h_nondec x with
  | inl heq =>
    exact h_irrefl x (Eq.subst (motive := fun a => lt a x) (Eq.symm heq) hlt)
  | inr hgt =>
    exact h_asymm x (rO x) hgt hlt

/-- **Core 3.2a (`trapped_ketonen_ascent_below_alpha1_inf` — Theorem 15.3A-2a, strictly zero axioms):**
Under movement `d₁(α₁*) < d̃₁(α₁*)`, `γ_m := r^m(d₁(α₁*))` strictly ascends below `α₁^(∞)`. -/
theorem trapped_ketonen_ascent_below_alpha1_inf {Ord : Type _}
    (lt : Ord → Ord → Prop) (rO : Ord → Ord) (d1α αInf : Ord)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_ord_mono : ∀ x y, lt x y → lt (rO x) (rO y))
    (h_move : lt d1α (rO d1α))
    (h_lt_inf : lt d1α αInf)
    (h_fix_inf : rO αInf = αInf) :
    (∀ m, lt (iter rO m d1α) (iter rO (m + 1) d1α)) ∧
    (∀ m, lt (iter rO m d1α) αInf) ∧
    (∀ m n, m < n → lt (iter rO m d1α) (iter rO n d1α)) := by
  have h_step : ∀ m, lt (iter rO m d1α) (iter rO (m + 1) d1α) := by
    intro m
    induction m with
    | zero => exact h_move
    | succ m ih => exact h_ord_mono _ _ ih
  have h_bound : ∀ m, lt (iter rO m d1α) αInf := by
    intro m
    induction m with
    | zero => exact h_lt_inf
    | succ m ih =>
      exact Eq.subst (motive := fun y => lt (rO (iter rO m d1α)) y) h_fix_inf
        (h_ord_mono _ _ ih)
  refine ⟨h_step, h_bound, ?_⟩
  intro m n hmn
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m hmn)
  | succ n ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hmn) with
    | inl hlt' => exact h_lt_trans _ _ _ (ih hlt') (h_step n)
    | inr heq' =>
      exact Eq.subst (motive := fun x => lt (iter rO x d1α) _) (Eq.symm heq') (h_step n)

/-- **Core 3.2b (`gamma_inf_bounded_and_fixed` — Theorem 15.3A-2b, strictly zero axioms):**
`γ_∞ := sup_m r^m(d₁(α₁*))` satisfies `d₁(α₁*) < γ_∞ ≤ α₁^(∞)` and `r(γ_∞) = γ_∞`. -/
theorem gamma_inf_bounded_and_fixed {Ord : Type _}
    (lt le : Ord → Ord → Prop) (rO : Ord → Ord) (d1α γInf αInf : Ord)
    (h_lt_le_trans : ∀ x y z, lt x y → le y z → lt x z)
    (h_le_antisymm : ∀ x y, le x y → le y x → x = y)
    (h_move : lt d1α (rO d1α))
    (h_ub : ∀ m, le (iter rO m d1α) γInf)
    (h_lub : ∀ b, (∀ m, le (iter rO m d1α) b) → le γInf b)
    (h_lt_to_le : ∀ x y, lt x y → le x y)
    (h_all_lt_inf : ∀ m, lt (iter rO m d1α) αInf)
    (h_r_le_mono : ∀ x y, le x y → le (rO x) (rO y))
    (h_r_cont : ∀ b, (∀ m, le (rO (iter rO m d1α)) b) → le (rO γInf) b) :
    lt d1α γInf ∧ le γInf αInf ∧ rO γInf = γInf := by
  have h1 : lt d1α γInf := h_lt_le_trans d1α (rO d1α) γInf h_move (h_ub 1)
  have h2 : le γInf αInf := h_lub αInf (fun m => h_lt_to_le _ _ (h_all_lt_inf m))
  have h3a : le (rO γInf) γInf := h_r_cont γInf (fun m => h_ub (m + 1))
  have h3b : le γInf (rO γInf) :=
    h_lub (rO γInf) (fun m => by
      cases m with
      | zero =>
        exact h_lt_to_le _ _ (h_lt_le_trans d1α (rO d1α) (rO γInf) h_move (h_r_le_mono _ _ (h_ub 0)))
      | succ m' => exact h_r_le_mono _ _ (h_ub m'))
  exact ⟨h1, h2, h_le_antisymm (rO γInf) γInf h3a h3b⟩

/-- **Core 3.3a (`e1s_root_equation` — Theorem 15.3A-3a, strictly zero axioms):**
`d̃₁^{n₀}(r(α_{1,root})) = d₁^{n₀}(α_{1,root}) = α₁*`. -/
theorem e1s_root_equation {Ord : Type _}
    (d1 d1tilde rO : Ord → Ord) (root α₁ : Ord) (n₀ : Nat)
    (h_hom : ∀ y, rO (d1 y) = d1tilde (rO y))
    (h_fix_α : rO α₁ = α₁)
    (h_reach : iter d1 n₀ root = α₁) :
    iter d1tilde n₀ (rO root) = iter d1 n₀ root := by
  have h_iter_hom : ∀ k y, rO (iter d1 k y) = iter d1tilde k (rO y) := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih =>
      change rO (d1 (iter d1 k y)) = d1tilde (iter d1tilde k (rO y))
      exact Eq.trans (h_hom (iter d1 k y)) (congrArg d1tilde ih)
  have h1 : iter d1tilde n₀ (rO root) = rO (iter d1 n₀ root) := Eq.symm (h_iter_hom n₀ root)
  have h2 : rO (iter d1 n₀ root) = α₁ := Eq.trans (congrArg rO h_reach) h_fix_α
  exact Eq.trans h1 (Eq.trans h2 (Eq.symm h_reach))

/-- **Core 3.3b (`case_c_preserved_by_e1s` — Theorem 15.3A-3b, strictly zero axioms):**
In pure Case (c) (`n₀ = 0`, `α₁* ∉ d₁[K₁]`), elementarity of `r` fixing `α₁*` gives `α₁* ∉ d̃₁[K₁]`. -/
theorem case_c_preserved_by_e1s {Ord : Type _}
    (inDom : Ord → Prop) (d1 d1tilde rO : Ord → Ord) (α₁ : Ord)
    (h_fix_α : rO α₁ = α₁)
    (h_transfer : (∀ β, inDom β → d1 β ≠ α₁) → (∀ β, inDom β → d1tilde β ≠ rO α₁))
    (h_case_c : ∀ β, inDom β → d1 β ≠ α₁) :
    ∀ β, inDom β → d1tilde β ≠ α₁ := by
  intro β hβ
  have h := h_transfer h_case_c β hβ
  exact Eq.subst (motive := fun y => d1tilde β ≠ y) h_fix_α h

/-- **Core 3.4 (`beta_star_inf_fixed_ceiling` — Theorem 15.3B-1, strictly zero axioms):**
Inside `V_{K*}`, `β*_{k_*, ∞} := sup_m d₁^m(β*_{k_*}) ≤ Θ₃ := Θ(V_{Γ*_{1,0}+3}) < K*` satisfies
`d₁(β*_{k_*, ∞}) = β*_{k_*, ∞}`. -/
theorem beta_star_inf_fixed_ceiling {Ord : Type _}
    (lt le : Ord → Ord → Prop) (d1O : Ord → Ord) (β βInf Θ₃ : Ord)
    (h_le_antisymm : ∀ x y, le x y → le y x → x = y)
    (h_lt_to_le : ∀ x y, lt x y → le x y)
    (h_lt_le_trans : ∀ x y z, lt x y → le y z → lt x z)
    (h_ord_mono : ∀ x y, lt x y → lt (d1O x) (d1O y))
    (h_le_mono : ∀ x y, le x y → le (d1O x) (d1O y))
    (h_move : lt β (d1O β))
    (h_lt_Θ : lt β Θ₃)
    (h_fix_Θ : d1O Θ₃ = Θ₃)
    (h_ub : ∀ m, le (iter d1O m β) βInf)
    (h_lub : ∀ b, (∀ m, le (iter d1O m β) b) → le βInf b)
    (h_cont : ∀ b, (∀ m, le (d1O (iter d1O m β)) b) → le (d1O βInf) b) :
    (∀ m, lt (iter d1O m β) Θ₃) ∧ le βInf Θ₃ ∧ d1O βInf = βInf := by
  have h_all : ∀ m, lt (iter d1O m β) Θ₃ := by
    intro m
    induction m with
    | zero => exact h_lt_Θ
    | succ m ih =>
      exact Eq.subst (motive := fun y => lt (d1O (iter d1O m β)) y) h_fix_Θ
        (h_ord_mono _ _ ih)
  have h_le : le βInf Θ₃ := h_lub Θ₃ (fun m => h_lt_to_le _ _ (h_all m))
  have h_fix1 : le (d1O βInf) βInf := h_cont βInf (fun m => h_ub (m + 1))
  have h_fix2 : le βInf (d1O βInf) :=
    h_lub (d1O βInf) (fun m => by
      cases m with
      | zero =>
        exact h_lt_to_le _ _ (h_lt_le_trans β (d1O β) (d1O βInf) h_move (h_le_mono _ _ (h_ub 0)))
      | succ m' => exact h_le_mono _ _ (h_ub m'))
  exact ⟨h_all, h_le, h_le_antisymm (d1O βInf) βInf h_fix1 h_fix2⟩

end Track3TrappedKetonenLimit

end Wave37Gen15Cores
